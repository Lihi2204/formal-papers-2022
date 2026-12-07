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
import Papers.arxiv_2201_07504.ElemAbelianTwoOrderEightAux

/-!
# Odd-Parity Congruence for Elementary Abelian Subgroups of Order `8` (`p = 2, k = 3`)

This module proves `elemAbelian_two_card_eight_modEq_one_of_bound`: whenever a finite `2`-group
`G` of order `2 ^ n` and exponent `2 ^ e` satisfies Laffey's rank-`3` inequality `12 + 3 * e ≤ n`,
the number of elementary abelian subgroups of order `8` in `G` is odd (`≡ 1 [MOD 2]`).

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

private lemma exponent_subgroup_dvd {G : Type u} [Group G] (H : Subgroup G) :
    Monoid.exponent ↥H ∣ Monoid.exponent G :=
  Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun x ↦
    Subtype.ext (Monoid.pow_exponent_eq_one x.1)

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

private lemma normal_inf {G : Type u} [Group G] {H K : Subgroup G}
    (hH : H.Normal) (hK : K.Normal) : (H ⊓ K).Normal :=
  ⟨fun n ⟨hnH, hnK⟩ g ↦ ⟨hH.conj_mem n hnH g, hK.conj_mem n hnK g⟩⟩

private lemma normal_sup {G : Type u} [Group G] {H K : Subgroup G}
    (hH : H.Normal) (hK : K.Normal) : (H ⊔ K).Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  have hle : H ⊔ K ≤
      { carrier := {w : G | ∀ g : G, g * w * g⁻¹ ∈ H ⊔ K}
        one_mem' := fun _ ↦ by simp
        mul_mem' := fun {a b} ha hb g ↦ by
          have heq : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
          rw [heq]
          exact (H ⊔ K).mul_mem (ha g) (hb g)
        inv_mem' := fun {a} ha g ↦ by
          have heq : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
          rw [heq]
          exact (H ⊔ K).inv_mem (ha g) } :=
    sup_le (fun a ha g ↦ (le_sup_left : H ≤ H ⊔ K) (hH.conj_mem a ha g))
      (fun b hb g ↦ (le_sup_right : K ≤ H ⊔ K) (hK.conj_mem b hb g))
  exact hle hn g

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

private lemma even_of_fiber_dvd {α β : Type*} [Finite α] [Finite β] (f : α → β)
    (hf : ∀ b : β, 2 ∣ Nat.card {a : α // f a = b}) :
    2 ∣ Nat.card α := by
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

/-! ### Subcase `r = 4, c = 1` (`|Z₁| = 2`, `|C_A(K)| = 8`) -/

private lemma elemAbelian_two_order_eight_of_central_card_two {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup 2 G) {n e : ℕ} (hcard : Nat.card G = 2 ^ n)
    (hexp : Monoid.exponent G = 2 ^ e) (he2 : 2 ≤ e) {A : Subgroup G}
    (hmax : Maximal (fun H : Subgroup G ↦ H.Normal ∧ H.IsElemAbelian 2) A)
    (hAcard : Nat.card ↥A = 2 ^ 4)
    (hZ₁card : Nat.card ↥((Subgroup.center G).ohm 2 1) = 2)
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
  have hZ₁_norm : Z₁.Normal := Subgroup.ohm_normal
  have hZ₁_le_A : Z₁ ≤ A := by
    have hsup_norm : (A ⊔ Z₁).Normal := normal_sup hAnorm hZ₁_norm
    have hsup_ea : (A ⊔ Z₁).IsElemAbelian 2 :=
      isElemAbelian_two_sup_of_central hAelem hZ₁_ea hZ₁_cent
    have hsup_eq : A ⊔ Z₁ = A := le_antisymm (hmax.le_of_ge ⟨hsup_norm, hsup_ea⟩ le_sup_left)
      le_sup_left
    exact hsup_eq ▸ le_sup_right
  set C : Subgroup G := Subgroup.centralizer (A : Set G)
  have hCnorm : C.Normal := normal_centralizer_of_normal A
  have hAC : A ≤ C := fun a ha b hb ↦
    (congrArg Subtype.val (hAelem.1.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)).symm
  let E := {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 8}
  have hE_inv : ∀ (g : G) (K : Subgroup G), K ∈ E → K.map (MulAut.conj g).toMonoidHom ∈ E :=
    fun g K ⟨hKea, hKcard⟩ ↦ ⟨hKea.map _, by
      rw [(Nat.card_congr
        (Subgroup.equivMapOfInjective K _ (MulAut.conj g).injective).toEquiv).symm]
      exact hKcard⟩
  have hmodE := hG.card_eq_card_normal_modEq E hE_inv
  have hNormC_odd :
      Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 8 ∧ K.Normal ∧ K ≤ C} ≡
        1 [MOD 2] := by
    simpa using normal_elemAbelian_le_centralizer_count_modEq_one hG hAnorm hAelem (k := 3)
      (by rw [hAcard]; decide)
  let N_norm := {K : Subgroup G | K ∈ E ∧ K.Normal}
  let N_out := {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 8 ∧ K.Normal ∧ ¬ K ≤ C}
  have hN_out_even : 2 ∣ Nat.card N_out → Nat.card E ≡ 1 [MOD 2] := fun hout ↦ by
    refine hmodE.trans ?_
    refine modEq_two_of_partition (fun K : N_norm ↦ K.1 ≤ C) ?_ ?_
    · let eIn : {K : N_norm // K.1 ≤ C} ≃
          {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 8 ∧ K.Normal ∧ K ≤ C} :=
        { toFun := fun ⟨⟨K, ⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨K, h1, h2, h3, h4⟩
          invFun := fun ⟨K, h1, h2, h3, h4⟩ ↦ ⟨⟨K, ⟨h1, h2⟩, h3⟩, h4⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr eIn]
      exact hNormC_odd
    · let eOut : {K : N_norm // ¬ K.1 ≤ C} ≃ N_out :=
        { toFun := fun ⟨⟨K, ⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨K, h1, h2, h3, h4⟩
          invFun := fun ⟨K, h1, h2, h3, h4⟩ ↦ ⟨⟨K, ⟨h1, h2⟩, h3⟩, h4⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr eOut]
      exact hout
  apply hN_out_even
  have hZ₁_le_K : ∀ {K : Subgroup G}, K.Normal → K.IsElemAbelian 2 → Nat.card ↥K = 8 →
      Z₁ ≤ K := by
    intro K hKnorm hKea hKcard
    have hKne : K ≠ ⊥ := fun hbot ↦ by
      rw [hbot, Subgroup.card_bot] at hKcard
      omega
    obtain ⟨z, hz, hz_ord⟩ := hG.exists_mem_inf_center_orderOf_eq_prime hKne
    have hzZ₁ : z ∈ Z₁ := Subgroup.mem_ohm_of_pow_eq_one hz.2 (by
      rw [pow_one, ← hz_ord]; exact pow_orderOf_eq_one z)
    have hzp : Subgroup.zpowers z = Z₁ := by
      have hle : Subgroup.zpowers z ≤ Z₁ := Subgroup.zpowers_le.mpr hzZ₁
      have hzp_card : Nat.card ↥(Subgroup.zpowers z) = 2 := by
        rw [Nat.card_zpowers, hz_ord]
      let _ : Fintype ↥(Subgroup.zpowers z) := Fintype.ofFinite _
      let _ : Fintype ↥Z₁ := Fintype.ofFinite _
      by_contra hne
      have hlt := natCard_lt_of_lt (lt_of_le_of_ne hle hne)
      rw [hzp_card, hZ₁card] at hlt
      omega
    rw [← hzp, Subgroup.zpowers_le]
    exact hz.1
  have hCAK_eq_8 : ∀ {K : Subgroup G}, K ∈ N_out →
      Nat.card ↥(A ⊓ Subgroup.centralizer (K : Set G)) = 8 := by
    rintro K ⟨hKea, hKcard, hKnorm, hKnC⟩
    let CAK : Subgroup G := A ⊓ Subgroup.centralizer (K : Set G)
    have hCAK_lt : CAK < A := lt_of_le_of_ne inf_le_left fun heq ↦ hKnC fun k hk a ha ↦ by
      have haCAK : a ∈ CAK := heq ▸ ha
      exact (haCAK.2 k hk).symm
    have hCAK_lt_16 : Nat.card ↥CAK < 16 := by
      have hlt := natCard_lt_of_lt hCAK_lt
      rwa [hAcard] at hlt
    have hCAK_gt_4 : 4 < Nat.card ↥CAK := by
      by_contra hle4
      push Not at hle4
      have hZ₁_le_KA : Z₁ ≤ K ⊓ A := le_inf (hZ₁_le_K hKnorm hKea hKcard) hZ₁_le_A
      have hKC_le_A : K ⊓ C ≤ A := by
        have hKA_le_KC : K ⊓ A ≤ K ⊓ C := le_inf inf_le_left (inf_le_right.trans hAC)
        have hKC_lt_K : K ⊓ C < K := lt_of_le_of_ne inf_le_left fun heq ↦
          hKnC (heq ▸ inf_le_right)
        have hKA_card_ge2 : 2 ≤ Nat.card ↥(K ⊓ A) := by
          rw [← hZ₁card]
          exact Nat.card_le_card_of_injective (Subgroup.inclusion hZ₁_le_KA)
            (Subgroup.inclusion_injective hZ₁_le_KA)
        have hKC_card_lt8 : Nat.card ↥(K ⊓ C) < 8 := by
          have hlt := natCard_lt_of_lt hKC_lt_K
          rwa [hKcard] at hlt
        by_contra hnle
        have hKA_lt_KC : K ⊓ A < K ⊓ C := lt_of_le_of_ne hKA_le_KC fun heq ↦
          hnle (heq ▸ inf_le_right)
        have hKA_lt_KC_card := natCard_lt_of_lt hKA_lt_KC
        have hKA2 : Nat.card ↥(K ⊓ A) = 2 := by
          rcases IsPGroup.iff_card.mp (hG.to_subgroup (K ⊓ C)) with ⟨c1, hc1⟩
          rcases IsPGroup.iff_card.mp (hG.to_subgroup (K ⊓ A)) with ⟨c0, hc0⟩
          rw [hc1] at hKC_card_lt8 hKA_lt_KC_card
          rw [hc0] at hKA_card_ge2 hKA_lt_KC_card
          have : c0 < c1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hKA_lt_KC_card
          have : c1 ≤ 2 := by
            by_contra hc1_3
            have : 2 ^ 3 ≤ 2 ^ c1 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            omega
          have : 1 ≤ c0 := by
            by_contra hc0_0
            have : 2 ^ c0 ≤ 2 ^ 0 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            omega
          have hc0_1 : c0 = 1 := by omega
          rw [hc0, hc0_1, pow_one]
        have hKC4 : Nat.card ↥(K ⊓ C) = 4 := by
          rcases IsPGroup.iff_card.mp (hG.to_subgroup (K ⊓ C)) with ⟨c1, hc1⟩
          rw [hc1, hKA2] at hKA_lt_KC_card
          rw [hc1] at hKC_card_lt8
          have hc1_eq : c1 = 2 := by
            have h1 : 1 < c1 :=
              (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by simpa using hKA_lt_KC_card)
            have h2 : c1 < 3 :=
              (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by simpa using hKC_card_lt8)
            omega
          rw [hc1, hc1_eq]
          norm_num
        have hk₁_ex : ∃ k₁ ∈ K, k₁ ∉ C := by
          by_contra h; push Not at h; exact hKnC h
        obtain ⟨k₁, hk₁K, hk₁nC⟩ := hk₁_ex
        let _ : CommGroup ↥(K ⊓ A) := (hKea.mono inf_le_left).commGroup
        let ψk : ↥A →* ↥(K ⊓ A) :=
          { toFun := fun a ↦ ⟨k₁ * a.1 * k₁⁻¹ * a.1⁻¹,
              ⟨by simpa [mul_assoc] using
                  K.mul_mem hk₁K (hKnorm.conj_mem k₁⁻¹ (K.inv_mem hk₁K) a.1),
                A.mul_mem (hAnorm.conj_mem a.1 a.2 k₁) (A.inv_mem a.2)⟩⟩
            map_one' := Subtype.ext (by simp)
            map_mul' := fun a₁ a₂ ↦ Subtype.ext (by
              have hc₂ : k₁ * a₂.1 * k₁⁻¹ ∈ A := hAnorm.conj_mem a₂.1 a₂.2 k₁
              have h2 : (k₁ * a₂.1 * k₁⁻¹ * a₂.1⁻¹) * a₁.1⁻¹ =
                  a₁.1⁻¹ * (k₁ * a₂.1 * k₁⁻¹ * a₂.1⁻¹) :=
                congrArg Subtype.val (hAelem.1.is_comm.comm
                  ⟨_, A.mul_mem hc₂ (A.inv_mem a₂.2)⟩ ⟨_, A.inv_mem a₁.2⟩)
              calc k₁ * (a₁.1 * a₂.1) * k₁⁻¹ * (a₁.1 * a₂.1)⁻¹
                  = (k₁ * a₁.1 * k₁⁻¹) * ((k₁ * a₂.1 * k₁⁻¹ * a₂.1⁻¹) * a₁.1⁻¹) := by group
                _ = (k₁ * a₁.1 * k₁⁻¹) * (a₁.1⁻¹ * (k₁ * a₂.1 * k₁⁻¹ * a₂.1⁻¹)) := by rw [h2]
                _ = (k₁ * a₁.1 * k₁⁻¹ * a₁.1⁻¹) * (k₁ * a₂.1 * k₁⁻¹ * a₂.1⁻¹) := by group) }
        have hψ_ker_le : ψk.ker.map A.subtype ≤ CAK := by
          rintro _ ⟨⟨a, haA⟩, ha_ker, rfl⟩
          refine ⟨haA, fun k hkK ↦ ?_⟩
          have hmem_k₁ : k₁ * a * k₁⁻¹ * a⁻¹ = 1 :=
            congrArg Subtype.val (MonoidHom.mem_ker.mp ha_ker)
          have hk_in : k ∈ (K ⊓ C) ⊔ Subgroup.zpowers k₁ := by
            have hsup_eq : (K ⊓ C) ⊔ Subgroup.zpowers k₁ = K := by
              have hle : (K ⊓ C) ⊔ Subgroup.zpowers k₁ ≤ K :=
                sup_le inf_le_left (Subgroup.zpowers_le.mpr hk₁K)
              let _ : Fintype ↥((K ⊓ C) ⊔ Subgroup.zpowers k₁) := Fintype.ofFinite _
              let _ : Fintype ↥K := Fintype.ofFinite _
              by_contra hne
              have hlt := natCard_lt_of_lt (lt_of_le_of_ne hle hne)
              have hlt1 : K ⊓ C < (K ⊓ C) ⊔ Subgroup.zpowers k₁ :=
                lt_of_le_of_ne le_sup_left fun heq ↦ hk₁nC (by
                  have : k₁ ∈ K ⊓ C := heq ▸
                    (le_sup_right : Subgroup.zpowers k₁ ≤ (K ⊓ C) ⊔ Subgroup.zpowers k₁)
                      (Subgroup.mem_zpowers k₁)
                  exact this.2)
              have hlt1_c := natCard_lt_of_lt hlt1
              rw [hKC4] at hlt1_c
              rw [hKcard] at hlt
              rcases IsPGroup.iff_card.mp (hG.to_subgroup ((K ⊓ C) ⊔ Subgroup.zpowers k₁)) with
                ⟨c2, hc2⟩
              rw [hc2] at hlt1_c hlt
              have : 2 < c2 :=
                (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by simpa using hlt1_c)
              have : c2 < 3 :=
                (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by simpa using hlt)
              omega
            rw [hsup_eq]; exact hkK
          have hk_gen : ∀ u ∈ (K ⊓ C) ⊔ Subgroup.zpowers k₁, u * a = a * u := by
            intro u hu
            have hle : (K ⊓ C) ⊔ Subgroup.zpowers k₁ ≤
                { carrier := {w | w * a = a * w}
                  one_mem' := by simp
                  mul_mem' := fun {x y} hx hy ↦ by
                    calc (x * y) * a = x * (y * a) := by group
                      _ = x * (a * y) := by rw [hy]
                      _ = (x * a) * y := by group
                      _ = a * (x * y) := by rw [hx]; group
                  inv_mem' := fun {x} hx ↦ by
                    calc x⁻¹ * a = x⁻¹ * (a * x) * x⁻¹ := by group
                      _ = x⁻¹ * (x * a) * x⁻¹ := by rw [hx]
                      _ = a * x⁻¹ := by group } := by
              refine sup_le (fun c hcC ↦ (hcC.2 a haA).symm) fun z hz ↦ ?_
              obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
              have hk₁a : k₁ * a = a * k₁ := by
                calc k₁ * a = (k₁ * a * k₁⁻¹ * a⁻¹) * (a * k₁) := by group
                  _ = 1 * (a * k₁) := by rw [hmem_k₁]
                  _ = a * k₁ := by simp
              exact Commute.zpow_left hk₁a m
            exact hle hu
          exact hk_gen k hk_in
        have hker_card_ge8 : 8 ≤ Nat.card ↥ψk.ker := by
          have heq := Nat.card_congr (QuotientGroup.quotientKerEquivRange ψk).toEquiv
          have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup ψk.ker
          have hrange_le : Nat.card ↥ψk.range ≤ 2 := by
            rw [← hKA2]
            exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
          rw [heq, hAcard] at hmul
          have hpos : 0 < Nat.card ↥ψk.ker := Nat.card_pos
          nlinarith
        have hle_CAK : Nat.card ↥ψk.ker ≤ Nat.card ↥CAK := by
          rw [← natCard_map_subtype ψk.ker]
          exact Nat.card_le_card_of_injective (Subgroup.inclusion hψ_ker_le)
            (Subgroup.inclusion_injective hψ_ker_le)
        omega
      let P : Subgroup G → Prop := fun H ↦
        H.Normal ∧ IsMulCommutative ↥H ∧ Monoid.exponent ↥H ∣ 2 ^ 2 ∧ A ≤ H
      have hAP : P A := by
        refine ⟨hAnorm, hAelem.1, ?_, le_rfl⟩
        rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
        intro x
        have hx2 : x ^ 2 = 1 := Subtype.ext (hAelem.2 x.1 x.2)
        calc x ^ (2 ^ 2) = (x ^ 2) ^ 2 := by rw [← pow_mul]; rfl
          _ = 1 := by rw [hx2, one_pow]
      rcases Set.Finite.exists_le_maximal (Set.toFinite {H : Subgroup G | P H}) hAP with
        ⟨B, hAB, hBmaxP⟩
      have hBnorm : B.Normal := hBmaxP.prop.1
      have hBcomm : IsMulCommutative ↥B := hBmaxP.prop.2.1
      have hBexp : Monoid.exponent ↥B ∣ 2 ^ 2 := hBmaxP.prop.2.2.1
      have hBmax : Maximal
          (fun H : Subgroup G ↦ H.Normal ∧ IsMulCommutative ↥H ∧ Monoid.exponent ↥H ∣ 2 ^ 2) B :=
        ⟨⟨hBnorm, hBcomm, hBexp⟩, fun H hH hBH ↦
          hBmaxP.le_of_ge ⟨hH.1, hH.2.1, hH.2.2, hAB.trans hBH⟩ hBH⟩
      have hBcomm_val : ∀ {x y : G}, x ∈ B → y ∈ B → x * y = y * x := fun {x y} hx hy ↦
        congrArg Subtype.val (hBcomm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
      have hBpow4 : ∀ {x : G}, x ∈ B → x ^ 4 = 1 := fun {x} hx ↦ by
        have := (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hBexp) ⟨x, hx⟩
        simpa using congrArg Subtype.val this
      have hBohm1 : B.ohm 2 1 = A := by
        have hAle : A ≤ B.ohm 2 1 := fun a ha ↦
          Subgroup.mem_ohm_of_pow_eq_one (hAB ha) (by simpa using hAelem.2 a ha)
        have hElem : (B.ohm 2 1).IsElemAbelian 2 := by
          refine ⟨⟨⟨fun a b ↦ Subtype.ext (hBcomm_val (Subgroup.ohm_le_self a.2)
            (Subgroup.ohm_le_self b.2))⟩⟩, fun x hx ↦ ?_⟩
          rw [Subgroup.ohm_def] at hx
          refine Subgroup.closure_induction (p := fun y _ ↦ y ^ 2 = 1)
            (fun y hy ↦ by simpa using hy.2) (one_pow 2)
            (fun a b ha hb ha2 hb2 ↦ ?_)
            (fun a _ ha2 ↦ by rw [inv_pow, ha2, inv_one]) hx
          have haB : a ∈ B := Subgroup.ohm_le_self (by rw [Subgroup.ohm_def]; exact ha)
          have hbB : b ∈ B := Subgroup.ohm_le_self (by rw [Subgroup.ohm_def]; exact hb)
          rw [Commute.mul_pow (hBcomm_val haB hbB) 2, ha2, hb2, one_mul]
        exact le_antisymm (hmax.le_of_ge ⟨Subgroup.ohm_normal, hElem⟩ hAle) hAle
      have hsq_mem_A : ∀ {x : G}, x ∈ B → x ^ 2 ∈ A := fun {x} hx ↦ by
        rw [← hBohm1]
        refine Subgroup.mem_ohm_of_pow_eq_one (B.pow_mem hx 2) ?_
        rw [pow_one, ← pow_mul]
        exact hBpow4 hx
      let sqHom : ↥B →* ↥B :=
        { toFun := fun b ↦ b ^ 2
          map_one' := one_pow 2
          map_mul' := fun x y ↦ Commute.mul_pow (hBcomm.is_comm.comm x y) 2 }
      have hsq_ker : sqHom.ker = A.subgroupOf B := by
        ext b
        simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, sqHom, MonoidHom.coe_mk,
          OneHom.coe_mk]
        constructor
        · intro hb
          rw [← hBohm1]
          exact Subgroup.mem_ohm_of_pow_eq_one b.2 (by simpa using congrArg Subtype.val hb)
        · intro hb
          exact Subtype.ext (by simpa using hAelem.2 b.1 hb)
      have hsq_range : sqHom.range ≤ CAK.subgroupOf B := by
        rintro _ ⟨⟨b, hbB⟩, rfl⟩
        refine ⟨hsq_mem_A hbB, fun k hkK ↦ ?_⟩
        set c₀ : G := k * b * k⁻¹ * b⁻¹
        have hcK : c₀ ∈ K := by
          have hkb : b * k⁻¹ * b⁻¹ ∈ K := hKnorm.conj_mem k⁻¹ (K.inv_mem hkK) b
          simpa [c₀, mul_assoc] using K.mul_mem hkK hkb
        have hc2 : c₀ ^ 2 = 1 := hKea.2 c₀ hcK
        have hcB : c₀ ∈ B := B.mul_mem (hBnorm.conj_mem b hbB k) (B.inv_mem hbB)
        have hcA : c₀ ∈ A := hBohm1 ▸ Subgroup.mem_ohm_of_pow_eq_one hcB (by simpa using hc2)
        have hkb_eq : k * b * k⁻¹ = c₀ * b := by simp [c₀]
        have hkb_sq : k * b ^ 2 * k⁻¹ = b ^ 2 := by
          calc k * b ^ 2 * k⁻¹ = (k * b * k⁻¹) ^ 2 := by rw [conj_pow]
            _ = (c₀ * b) ^ 2 := by rw [hkb_eq]
            _ = c₀ ^ 2 * b ^ 2 := Commute.mul_pow (hBcomm_val (hAB hcA) hbB) 2
            _ = b ^ 2 := by rw [hc2, one_mul]
        change k * b ^ 2 = b ^ 2 * k
        calc k * b ^ 2 = (k * b ^ 2 * k⁻¹) * k := by group
          _ = b ^ 2 * k := by rw [hkb_sq]
      rcases IsPGroup.iff_card.mp ((hG.to_subgroup B).to_quotient (A.subgroupOf B)) with ⟨t, ht⟩
      have ht_le : t ≤ 2 := by
        have heq' := Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
        have hle_c : Nat.card ↥sqHom.range ≤ Nat.card ↥CAK := by
          rw [← natCard_subgroupOf_eq (inf_le_left.trans hAB)]
          exact Nat.card_le_card_of_injective (Subgroup.inclusion hsq_range)
            (Subgroup.inclusion_injective hsq_range)
        rw [hsq_ker, ht] at heq'
        have h2t_4 : 2 ^ t ≤ 2 ^ 2 := by nlinarith
        exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2t_4
      have hBcard : Nat.card ↥B = 2 ^ (t + 4) := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (A.subgroupOf B)
        rw [ht, natCard_subgroupOf_eq hAB, hAcard, ← pow_add] at hmul
        exact hmul
      set D : Subgroup G := Subgroup.centralizer (B : Set G)
      have hDC : D ≤ C := Subgroup.centralizer_le hAB
      have hBD : B ≤ D := fun b hb a ha ↦ hBcomm_val ha hb
      have hcomm_CAK : ∀ {g b : G}, g ∈ C → b ∈ B → g * b * g⁻¹ * b⁻¹ ∈ CAK := fun {g b} hg hb ↦ by
        have hmemA : g * b * g⁻¹ * b⁻¹ ∈ A := by
          have hconjB : g * b * g⁻¹ ∈ B := hBnorm.conj_mem b hb g
          have hmemB : g * b * g⁻¹ * b⁻¹ ∈ B := B.mul_mem hconjB (B.inv_mem hb)
          rw [← hBohm1]
          refine Subgroup.mem_ohm_of_pow_eq_one hmemB ?_
          rw [pow_one]
          have hc : Commute (g * b * g⁻¹) b⁻¹ := hBcomm_val hconjB (B.inv_mem hb)
          rw [hc.mul_pow, conj_pow, inv_pow]
          have hg_b2 : g * b ^ 2 * g⁻¹ = b ^ 2 := by
            calc g * b ^ 2 * g⁻¹ = b ^ 2 * g * g⁻¹ := by rw [hg (b ^ 2) (hsq_mem_A hb)]
              _ = b ^ 2 := by group
          rw [hg_b2, mul_inv_cancel]
        refine ⟨hmemA, fun k hkK ↦ ?_⟩
        set u : G := k * g * k⁻¹ * g⁻¹
        set v : G := k * b * k⁻¹ * b⁻¹
        have huKC : u ∈ K ⊓ C :=
          ⟨by simpa [u, mul_assoc] using K.mul_mem hkK (hKnorm.conj_mem k⁻¹ (K.inv_mem hkK) g),
            C.mul_mem (hCnorm.conj_mem g hg k) (C.inv_mem hg)⟩
        have huA : u ∈ A := hKC_le_A huKC
        have hvB : v ∈ B := B.mul_mem (hBnorm.conj_mem b hb k) (B.inv_mem hb)
        have hv2 : v ^ 2 = 1 := by
          refine hKea.2 v ?_
          have hbk : b * k⁻¹ * b⁻¹ ∈ K := hKnorm.conj_mem k⁻¹ (K.inv_mem hkK) b
          simpa [v, mul_assoc] using K.mul_mem hkK hbk
        have hvA : v ∈ A := hBohm1 ▸ Subgroup.mem_ohm_of_pow_eq_one hvB (by simpa using hv2)
        have hgu : g * u = u * g := (hg u huA).symm
        have hgv : g * v = v * g := (hg v hvA).symm
        have hbu : b * u = u * b := hBcomm_val hb (hAB huA)
        have hbv : b * v = v * b := hBcomm_val hb (hAB hvA)
        have hkg : k * g * k⁻¹ = u * g := by simp [u]
        have hkb : k * b * k⁻¹ = v * b := by simp [v]
        have hkg_inv : k * g⁻¹ * k⁻¹ = g⁻¹ * u⁻¹ := by
          have := congrArg (·⁻¹) hkg
          simpa [mul_inv_rev, mul_assoc] using this
        have hkb_inv : k * b⁻¹ * k⁻¹ = b⁻¹ * v⁻¹ := by
          have := congrArg (·⁻¹) hkb
          simpa [mul_inv_rev, mul_assoc] using this
        have hgu_inv : g⁻¹ * u⁻¹ = u⁻¹ * g⁻¹ := by
          calc g⁻¹ * u⁻¹ = (u * g)⁻¹ := (mul_inv_rev u g).symm
            _ = (g * u)⁻¹ := by rw [← hgu]
            _ = u⁻¹ * g⁻¹ := mul_inv_rev g u
        have hbu' : b * u⁻¹ = u⁻¹ * b := by
          calc b * u⁻¹ = u⁻¹ * (u * b) * u⁻¹ := by group
            _ = u⁻¹ * (b * u) * u⁻¹ := by rw [← hbu]
            _ = u⁻¹ * b := by group
        have hbv_inv : b⁻¹ * v⁻¹ = v⁻¹ * b⁻¹ := by
          calc b⁻¹ * v⁻¹ = (v * b)⁻¹ := (mul_inv_rev v b).symm
            _ = (b * v)⁻¹ := by rw [← hbv]
            _ = v⁻¹ * b⁻¹ := mul_inv_rev b v
        have hconj_eq : k * (g * b * g⁻¹ * b⁻¹) * k⁻¹ = g * b * g⁻¹ * b⁻¹ := by
          calc k * (g * b * g⁻¹ * b⁻¹) * k⁻¹
              = (k * g * k⁻¹) * (k * b * k⁻¹) * (k * g⁻¹ * k⁻¹) * (k * b⁻¹ * k⁻¹) := by group
            _ = (u * g) * (v * b) * (g⁻¹ * u⁻¹) * (b⁻¹ * v⁻¹) := by
                  rw [hkg, hkb, hkg_inv, hkb_inv]
            _ = u * (g * v) * b * (u⁻¹ * g⁻¹) * (v⁻¹ * b⁻¹) := by
                  rw [hgu_inv, hbv_inv]; group
            _ = u * (v * g) * b * (u⁻¹ * g⁻¹) * (v⁻¹ * b⁻¹) := by rw [hgv]
            _ = u * v * g * (b * u⁻¹) * g⁻¹ * (v⁻¹ * b⁻¹) := by group
            _ = u * v * g * (u⁻¹ * b) * g⁻¹ * (v⁻¹ * b⁻¹) := by rw [hbu']
            _ = u * v * (g * u⁻¹) * b * g⁻¹ * (v⁻¹ * b⁻¹) := by group
            _ = u * v * (u⁻¹ * g) * b * g⁻¹ * (v⁻¹ * b⁻¹) := by
                  have hgu' : g * u⁻¹ = u⁻¹ * g := by
                    calc g * u⁻¹ = u⁻¹ * (u * g) * u⁻¹ := by group
                      _ = u⁻¹ * (g * u) * u⁻¹ := by rw [← hgu]
                      _ = u⁻¹ * g := by group
                  rw [hgu']
            _ = (u * u⁻¹) * v * (g * b * g⁻¹ * v⁻¹) * b⁻¹ := by
                  have huv : v * u⁻¹ = u⁻¹ * v := hBcomm_val (hAB hvA) (B.inv_mem (hAB huA))
                  calc u * v * (u⁻¹ * g) * b * g⁻¹ * (v⁻¹ * b⁻¹)
                      = u * (v * u⁻¹) * (g * b * g⁻¹ * v⁻¹) * b⁻¹ := by group
                    _ = u * (u⁻¹ * v) * (g * b * g⁻¹ * v⁻¹) * b⁻¹ := by rw [huv]
                    _ = (u * u⁻¹) * v * (g * b * g⁻¹ * v⁻¹) * b⁻¹ := by group
            _ = v * (g * b * g⁻¹ * v⁻¹) * b⁻¹ := by simp
            _ = v * (g * b * (v⁻¹ * g⁻¹)) * b⁻¹ := by
                  have hgv' : g⁻¹ * v⁻¹ = v⁻¹ * g⁻¹ := by
                    calc g⁻¹ * v⁻¹ = (v * g)⁻¹ := (mul_inv_rev v g).symm
                      _ = (g * v)⁻¹ := by rw [← hgv]
                      _ = v⁻¹ * g⁻¹ := mul_inv_rev g v
                  rw [mul_assoc (g * b) g⁻¹ v⁻¹, hgv']
            _ = v * (g * (v⁻¹ * b) * g⁻¹) * b⁻¹ := by
                  have hbv' : b * v⁻¹ = v⁻¹ * b := by
                    calc b * v⁻¹ = v⁻¹ * (v * b) * v⁻¹ := by group
                      _ = v⁻¹ * (b * v) * v⁻¹ := by rw [← hbv]
                      _ = v⁻¹ * b := by group
                  calc v * (g * b * (v⁻¹ * g⁻¹)) * b⁻¹
                      = v * (g * (b * v⁻¹) * g⁻¹) * b⁻¹ := by group
                    _ = v * (g * (v⁻¹ * b) * g⁻¹) * b⁻¹ := by rw [hbv']
            _ = (v * v⁻¹) * (g * b * g⁻¹ * b⁻¹) := by
                  have hgv'' : g * v⁻¹ = v⁻¹ * g := by
                    calc g * v⁻¹ = v⁻¹ * (v * g) * v⁻¹ := by group
                      _ = v⁻¹ * (g * v) * v⁻¹ := by rw [← hgv]
                      _ = v⁻¹ * g := by group
                  calc v * (g * (v⁻¹ * b) * g⁻¹) * b⁻¹
                      = v * ((g * v⁻¹) * b * g⁻¹) * b⁻¹ := by group
                    _ = v * ((v⁻¹ * g) * b * g⁻¹) * b⁻¹ := by rw [hgv'']
                    _ = (v * v⁻¹) * (g * b * g⁻¹ * b⁻¹) := by group
            _ = g * b * g⁻¹ * b⁻¹ := by simp
        calc k * (g * b * g⁻¹ * b⁻¹) = (k * (g * b * g⁻¹ * b⁻¹) * k⁻¹) * k := by group
          _ = g * b * g⁻¹ * b⁻¹ * k := by rw [hconj_eq]
      have hCD_bound : Nat.card (↥C ⧸ D.subgroupOf C) ≤ 4 ^ t := by
        have h1 := natCard_quotient_centralizer_le_of_comm_le hG hAB inf_le_left hBnorm
          (hAelem.mono inf_le_left) hsq_mem_A hcomm_CAK ht
        exact h1.trans (Nat.pow_le_pow_left hle4 t)
      have hDohm2 : D.ohm 2 2 = B :=
        hG.ohm_centralizer_eq_of_maximal_normal_abelian_exponent_dvd (s := 2) (by decide) hBmax
      have hDohm2_map : ((⊤ : Subgroup ↥D).ohm 2 2).map D.subtype = B := by
        rw [Subgroup.map_ohm_of_injective D.subtype_injective, Subgroup.map_top,
          Subgroup.range_subtype, hDohm2]
      have hDohm2_cent : (⊤ : Subgroup ↥D).ohm 2 2 ≤ Subgroup.center ↥D := by
        intro x hx
        rw [Subgroup.mem_center_iff]
        intro y
        apply Subtype.ext
        have hxB : x.1 ∈ B := by
          have hmap : ((⊤ : Subgroup ↥D).ohm 2 2).map D.subtype = B := hDohm2_map
          rw [← hmap]
          exact ⟨x, hx, rfl⟩
        exact (y.2 x.1 hxB).symm
      have hDohm1_map : ((⊤ : Subgroup ↥D).ohm 2 1).map D.subtype = A := by
        rw [Subgroup.map_ohm_of_injective D.subtype_injective, Subgroup.map_top,
          Subgroup.range_subtype, ← hBohm1]
        refine le_antisymm ?_ (Subgroup.ohm_mono hBD)
        rw [Subgroup.ohm_le_iff]
        intro x hx hx2
        have hx2' : x ^ 2 = 1 := by simpa using hx2
        have hx4 : x ^ (2 ^ 2) = 1 := by
          calc x ^ (2 ^ 2) = (x ^ 2) ^ 2 := by rw [← pow_mul]; rfl
            _ = 1 := by rw [hx2', one_pow]
        have hxB : x ∈ B := hDohm2 ▸ Subgroup.mem_ohm_of_pow_eq_one hx hx4
        exact Subgroup.mem_ohm_of_pow_eq_one hxB hx2
      have hD_bound : Nat.card ↥D ≤ 2 ^ (t + 4 + t * (e - 2)) := by
        have h1 := natCard_le_ohm_two_mul_index_pow (hG.to_subgroup D)
          (dvd_trans (exponent_subgroup_dvd D) (by rw [hexp])) he2 hDohm2_cent
        have h2card : Nat.card ↥((⊤ : Subgroup ↥D).ohm 2 2) = 2 ^ (t + 4) := by
          rw [← natCard_map_subtype, hDohm2_map, hBcard]
        have h1card : Nat.card ↥((⊤ : Subgroup ↥D).ohm 2 1) = 2 ^ 4 := by
          rw [← natCard_map_subtype, hDohm1_map, hAcard]
        have hidx_card : Nat.card (↥((⊤ : Subgroup ↥D).ohm 2 2) ⧸
            ((⊤ : Subgroup ↥D).ohm 2 1).subgroupOf ((⊤ : Subgroup ↥D).ohm 2 2)) = 2 ^ t := by
          have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup
            (((⊤ : Subgroup ↥D).ohm 2 1).subgroupOf ((⊤ : Subgroup ↥D).ohm 2 2))
          rw [natCard_subgroupOf_eq (Subgroup.ohm_le_succ 1), h2card, h1card] at hmul
          have hpow : 2 ^ (t + 4) = 2 ^ t * 2 ^ 4 := pow_add 2 t 4
          exact mul_right_cancel₀ (by decide) (hmul.symm.trans hpow)
        rw [h2card, hidx_card, ← pow_mul, ← pow_add] at h1
        exact h1
      rcases IsPGroup.iff_card.mp (hG.to_quotient C) with ⟨m, hm⟩
      rcases IsPGroup.iff_card.mp ((hG.to_subgroup C).to_quotient (D.subgroupOf C)) with ⟨c, hc⟩
      rcases IsPGroup.iff_card.mp (hG.to_subgroup D) with ⟨d, hd⟩
      have hnmcd : n = m + c + d := by
        have hmul₁ := Subgroup.card_eq_card_quotient_mul_card_subgroup C
        have hmul₂ := Subgroup.card_eq_card_quotient_mul_card_subgroup (D.subgroupOf C)
        rw [natCard_subgroupOf_eq hDC, hc, hd, ← pow_add] at hmul₂
        rw [hcard, hm, hmul₂, ← pow_add, ← add_assoc] at hmul₁
        exact Nat.pow_right_injective (by decide) hmul₁
      have hm_bound : 2 * m ≤ 4 * (4 - 1) :=
        two_mul_natCard_quotient_centralizer_le hG hAelem hAcard hm
      have hc_bound : c ≤ 2 * t := by
        rw [hc, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul] at hCD_bound
        exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hCD_bound
      have hd_bound : d ≤ t + 4 + t * (e - 2) := by
        rw [hd] at hD_bound
        exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hD_bound
      have ht_mul_le : t * (e - 2) ≤ 2 * (e - 2) := Nat.mul_le_mul_right _ ht_le
      omega
    rcases IsPGroup.iff_card.mp (hG.to_subgroup CAK) with ⟨c0, hc0⟩
    rw [hc0] at hCAK_gt_4 hCAK_lt_16
    have hc0_gt2 : 2 < c0 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by simpa using hCAK_gt_4)
    have hc0_lt4 : c0 < 4 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by simpa using hCAK_lt_16)
    have hc0_3 : c0 = 3 := by omega
    rw [hc0, hc0_3]
    norm_num
  have hKA_vals : ∀ {K : Subgroup G}, K ∈ N_out →
      Nat.card ↥(K ⊓ A) = 4 ∨ Nat.card ↥(K ⊓ A) = 2 := by
    rintro K ⟨hKea, hKcard, hKnorm, hKnC⟩
    have hZ₁_le_KA : Z₁ ≤ K ⊓ A := le_inf (hZ₁_le_K hKnorm hKea hKcard) hZ₁_le_A
    have hKA_ge2 : 2 ≤ Nat.card ↥(K ⊓ A) := by
      rw [← hZ₁card]
      exact Nat.card_le_card_of_injective (Subgroup.inclusion hZ₁_le_KA)
        (Subgroup.inclusion_injective hZ₁_le_KA)
    have hKA_lt_K : K ⊓ A < K := lt_of_le_of_ne inf_le_left fun heq ↦
      hKnC ((heq ▸ inf_le_right).trans hAC)
    have hKA_lt8 : Nat.card ↥(K ⊓ A) < 8 := by
      have hlt := natCard_lt_of_lt hKA_lt_K
      rwa [hKcard] at hlt
    rcases IsPGroup.iff_card.mp (hG.to_subgroup (K ⊓ A)) with ⟨k0, hk0⟩
    rw [hk0] at hKA_ge2 hKA_lt8
    have hk0_ge1 : 1 ≤ k0 := by
      by_contra h
      have : 2 ^ k0 ≤ 2 ^ 0 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    have hk0_lt3 : k0 < 3 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by simpa using hKA_lt8)
    rcases show k0 = 2 ∨ k0 = 1 by omega with rfl | rfl <;> [left; right] <;> rw [hk0] <;> norm_num
  let N4 := {K : N_out // Nat.card ↥(K.1 ⊓ A) = 4}
  let N2 := {K : N_out // Nat.card ↥(K.1 ⊓ A) = 2}
  have hN4_even : 2 ∣ Nat.card N4 := by
    let f4 : N4 → Subgroup G × Subgroup G :=
      fun K ↦ (K.1.1 ⊓ A, A ⊓ Subgroup.centralizer (K.1.1 : Set G))
    refine even_of_fiber_dvd f4 fun ⟨I, J⟩ ↦ ?_
    by_cases hne : Nonempty {K : N4 // f4 K = (I, J)}
    swap
    · rw [Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp hne))]; exact dvd_zero 2
    obtain ⟨⟨⟨K₁, hK₁_mem⟩, hK₁A⟩, hK₁f⟩ := hne
    have hI_eq : K₁ ⊓ A = I := congrArg Prod.fst hK₁f
    have hJ_eq : A ⊓ Subgroup.centralizer (K₁ : Set G) = J := congrArg Prod.snd hK₁f
    have hIcard : Nat.card ↥I = 4 := hI_eq ▸ hK₁A
    have hJcard : Nat.card ↥J = 8 := hJ_eq ▸ hCAK_eq_8 hK₁_mem
    have hIJ : I ≤ J := by
      rw [← hI_eq, ← hJ_eq]
      exact le_inf inf_le_right fun a ha k hk ↦
        congrArg Subtype.val (hK₁_mem.1.1.is_comm.comm ⟨k, hk⟩ ⟨a, ha.1⟩)
    have hInorm : I.Normal := hI_eq ▸ normal_inf hK₁_mem.2.2.1 hAnorm
    have hJnorm : J.Normal := by
      have : (Subgroup.centralizer (K₁ : Set G)).Normal :=
        have _ := hK₁_mem.2.2.1; normal_centralizer_of_normal K₁
      rw [← hJ_eq]
      exact normal_inf hAnorm this
    have ha₀_ex : ∃ a₀ ∈ J, a₀ ∉ I := by
      by_contra h; push Not at h
      have hJI : J ≤ I := h
      have hlt := Nat.card_le_card_of_injective (Subgroup.inclusion hJI)
        (Subgroup.inclusion_injective hJI)
      omega
    obtain ⟨a₀, ha₀J, ha₀nI⟩ := ha₀_ex
    have ha₀A : a₀ ∈ A := hJ_eq ▸ ha₀J |>.1
    have ha₀_sq : a₀ ^ 2 = 1 := hAelem.2 a₀ ha₀A
    have ha₀_comm_I : ∀ g : G, g * a₀ * g⁻¹ * a₀⁻¹ ∈ I := fun g ↦ by
      have hgJ : g * a₀ * g⁻¹ ∈ J := hJnorm.conj_mem a₀ ha₀J g
      have hgnI : g * a₀ * g⁻¹ ∉ I := fun h ↦ ha₀nI (by
        have := hInorm.conj_mem _ h g⁻¹
        simpa [mul_assoc] using this)
      let q₁ : ↥J ⧸ I.subgroupOf J := QuotientGroup.mk ⟨a₀, ha₀J⟩
      let q₂ : ↥J ⧸ I.subgroupOf J := QuotientGroup.mk ⟨g * a₀ * g⁻¹, hgJ⟩
      have hq₁ : q₁ ≠ 1 := fun h ↦ ha₀nI ((QuotientGroup.eq_one_iff (⟨a₀, ha₀J⟩ : ↥J)).mp h)
      have hq₂ : q₂ ≠ 1 := fun h ↦
        hgnI ((QuotientGroup.eq_one_iff (⟨g * a₀ * g⁻¹, hgJ⟩ : ↥J)).mp h)
      have hidx : Nat.card (↥J ⧸ I.subgroupOf J) = 2 := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (I.subgroupOf J)
        rw [natCard_subgroupOf_eq hIJ, hJcard, hIcard] at hmul
        omega
      have hq_eq : q₁ = q₂ := by
        let _ : Fintype (↥J ⧸ I.subgroupOf J) := Fintype.ofFinite _
        have hfc : Fintype.card (↥J ⧸ I.subgroupOf J) = 2 := by
          rw [← Nat.card_eq_fintype_card, hidx]
        have hle : ({1, q₁, q₂} : Finset (↥J ⧸ I.subgroupOf J)).card ≤ 2 := by
          rw [← hfc]; exact Finset.card_le_univ _
        by_contra hne_q
        have h3 : ({1, q₁, q₂} : Finset (↥J ⧸ I.subgroupOf J)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hne_q]
          simp [hq₁.symm, hq₂.symm]
        omega
      have hmem : (⟨(g * a₀ * g⁻¹) * a₀⁻¹, J.mul_mem hgJ (J.inv_mem ha₀J)⟩ : ↥J) ∈
          I.subgroupOf J := by
        have hJI_norm : (I.subgroupOf J).Normal := ⟨fun n hn g ↦ hInorm.conj_mem n hn g.1⟩
        have h1 : q₂ * q₁⁻¹ = 1 := by rw [← hq_eq, mul_inv_cancel]
        have hmk : QuotientGroup.mk
            (⟨(g * a₀ * g⁻¹) * a₀⁻¹, J.mul_mem hgJ (J.inv_mem ha₀J)⟩ : ↥J) =
            q₂ * q₁⁻¹ := rfl
        exact (QuotientGroup.eq_one_iff _).mp (hmk.trans h1)
      exact hmem
    let inv4 : {K : N4 // f4 K = (I, J)} → {K : N4 // f4 K = (I, J)} :=
      fun ⟨⟨⟨K, hKea, hKcard, hKnorm, hKnC⟩, hKA4⟩, hKf⟩ ↦
        have hKI : K ⊓ A = I := congrArg Prod.fst hKf
        have hKJ : A ⊓ Subgroup.centralizer (K : Set G) = J := congrArg Prod.snd hKf
        have hIK : I ≤ K := hKI ▸ inf_le_left
        have ha₀C_K : a₀ ∈ Subgroup.centralizer (K : Set G) := (hKJ ▸ ha₀J).2
        have ha₀nK : a₀ ∉ K := fun h ↦ ha₀nI (hKI ▸ ⟨h, ha₀A⟩)
        let K' := twistSubgroup hG hIK hIcard hKea hKcard ha₀_sq ha₀C_K
        have hK'I : K' ⊓ A = I := by
          ext y
          simp only [Subgroup.mem_inf]
          refine ⟨fun ⟨hyK', hyA⟩ ↦ ?_,
            fun hyI ↦ ⟨twistSubgroup_le hG hIK hIcard hKea hKcard ha₀_sq ha₀C_K hyI,
              hI_eq ▸ inf_le_right <| hI_eq.symm ▸ hyI⟩⟩
          rcases (twistSubgroup_iff ..).mp hyK' with hyI | ⟨x, hxK, hxI, rfl⟩
          · exact hyI
          · exfalso
            have hxA : x ∈ A := by
              have : x * a₀ * a₀⁻¹ ∈ A := A.mul_mem hyA (A.inv_mem ha₀A)
              simpa using this
            exact hxI (hKI ▸ ⟨hxK, hxA⟩)
        have hK'J : A ⊓ Subgroup.centralizer (K' : Set G) = J := by
          rw [← hKJ]
          ext a
          simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
          refine and_congr_right fun haA ↦ ⟨fun hC' k hkK ↦ ?_, fun hC k hkK' ↦ ?_⟩
          · by_cases hkI : k ∈ I
            · exact hC' k (twistSubgroup_le hG hIK hIcard hKea hKcard ha₀_sq ha₀C_K hkI)
            · have h1 := hC' (k * a₀) ((twistSubgroup_iff ..).mpr (Or.inr ⟨k, hkK, hkI, rfl⟩))
              have ha_a₀ : a * a₀ = a₀ * a :=
                congrArg Subtype.val (hAelem.1.is_comm.comm ⟨a, haA⟩ ⟨a₀, ha₀A⟩)
              calc k * a = k * (a * a₀) * a₀⁻¹ := by group
                _ = k * (a₀ * a) * a₀⁻¹ := by rw [ha_a₀]
                _ = (k * a₀) * a * a₀⁻¹ := by group
                _ = a * (k * a₀) * a₀⁻¹ := by rw [h1]
                _ = a * k := by group
          · rcases (twistSubgroup_iff ..).mp hkK' with hkI | ⟨x, hxK, _, rfl⟩
            · exact hC k (hIK hkI)
            · have ha_a₀ : a * a₀ = a₀ * a :=
                congrArg Subtype.val (hAelem.1.is_comm.comm ⟨a, haA⟩ ⟨a₀, ha₀A⟩)
              calc (x * a₀) * a = x * (a₀ * a) := by group
                _ = x * (a * a₀) := by rw [← ha_a₀]
                _ = (x * a) * a₀ := by group
                _ = (a * x) * a₀ := by rw [hC x hxK]
                _ = a * (x * a₀) := by group
        have hK'norm : K'.Normal := ⟨fun y hyK' g ↦ by
          rcases (twistSubgroup_iff ..).mp hyK' with hyI | ⟨x, hxK, hxI, rfl⟩
          · exact (twistSubgroup_iff ..).mpr (Or.inl (hInorm.conj_mem y hyI g))
          · have hgxK : g * x * g⁻¹ ∈ K := hKnorm.conj_mem x hxK g
            have hgxI : g * x * g⁻¹ ∉ I := fun h ↦ hxI (by
              have := hInorm.conj_mem _ h g⁻¹; simpa [mul_assoc] using this)
            have hga₀ : g * a₀ * g⁻¹ * a₀⁻¹ ∈ I := ha₀_comm_I g
            refine (twistSubgroup_iff ..).mpr (Or.inr ⟨(g * x * g⁻¹) * (g * a₀ * g⁻¹ * a₀⁻¹),
              K.mul_mem hgxK (hIK hga₀), fun h ↦ hgxI (by
                simpa [mul_assoc] using I.mul_mem h (I.inv_mem hga₀)), by group⟩)⟩
        have hK'nC : ¬ K' ≤ C := fun hle ↦ by
          have : A ⊓ Subgroup.centralizer (K' : Set G) = A := by
            refine le_antisymm inf_le_left fun a ha ↦ ⟨ha, fun k hk ↦ (hle hk a ha).symm⟩
          rw [this, ← hKJ] at hK'J
          have := hCAK_eq_8 ⟨hKea, hKcard, hKnorm, hKnC⟩
          have hc_eq := congrArg (fun S : Subgroup G ↦ Nat.card ↥S) hK'J
          rw [hAcard, this] at hc_eq
          omega
        ⟨⟨⟨K', twistSubgroup_ea hG hIK hIcard hKea hKcard ha₀_sq ha₀C_K,
          twistSubgroup_card hG hIK hIcard hKea hKcard ha₀_sq ha₀C_K ha₀nK,
          hK'norm, hK'nC⟩, hK'I.symm ▸ hIcard⟩, Prod.ext hK'I hK'J⟩
    refine even_of_invol_fpf inv4 (fun K ↦ ?_) (fun K hK ↦ ?_)
    · rcases K with ⟨⟨⟨K, hKea, hKcard, hKnorm, hKnC⟩, hKA4⟩, hKf⟩
      refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
      have hKI : K ⊓ A = I := congrArg Prod.fst hKf
      have hKJ : A ⊓ Subgroup.centralizer (K : Set G) = J := congrArg Prod.snd hKf
      have hIK : I ≤ K := hKI ▸ inf_le_left
      have ha₀C_K : a₀ ∈ Subgroup.centralizer (K : Set G) := (hKJ ▸ ha₀J).2
      have ha₀nK : a₀ ∉ K := fun h ↦ ha₀nI (hKI ▸ ⟨h, ha₀A⟩)
      exact twistSubgroup_invol hG hIK hIcard hKea hKcard ha₀_sq ha₀C_K ha₀nK
    · rcases K with ⟨⟨⟨K, hKea, hKcard, hKnorm, hKnC⟩, hKA4⟩, hKf⟩
      have heq := congrArg (fun z : {K : N4 // f4 K = (I, J)} ↦ z.1.1.1) hK
      have hKI : K ⊓ A = I := congrArg Prod.fst hKf
      have hKJ : A ⊓ Subgroup.centralizer (K : Set G) = J := congrArg Prod.snd hKf
      have hIK : I ≤ K := hKI ▸ inf_le_left
      have ha₀C_K : a₀ ∈ Subgroup.centralizer (K : Set G) := (hKJ ▸ ha₀J).2
      have ha₀nK : a₀ ∉ K := fun h ↦ ha₀nI (hKI ▸ ⟨h, ha₀A⟩)
      exact twistSubgroup_ne hG hIK hIcard hKea hKcard ha₀_sq ha₀C_K ha₀nK heq
  have hN2_even : 2 ∣ Nat.card N2 := by
    have hKC_card_4 : ∀ K : N2, Nat.card ↥(K.1.1 ⊓ C) = 4 := by
      rintro ⟨⟨K, hKea, hKcard, hKnorm, hKnC⟩, hKA2⟩
      have hZ₁_le_KA : Z₁ ≤ K ⊓ A := le_inf (hZ₁_le_K hKnorm hKea hKcard) hZ₁_le_A
      have hKA_eq_Z₁ : K ⊓ A = Z₁ := by
        let _ : Fintype ↥Z₁ := Fintype.ofFinite _
        let _ : Fintype ↥(K ⊓ A) := Fintype.ofFinite _
        by_contra hne
        have hlt := natCard_lt_of_lt (lt_of_le_of_ne hZ₁_le_KA (Ne.symm hne))
        rw [hZ₁card, hKA2] at hlt
        omega
      let _ : CommGroup ↥Z₁ := hZ₁_ea.commGroup
      let φ : ↥K →* (↥A →* ↥Z₁) :=
        { toFun := fun k ↦
            { toFun := fun a ↦ ⟨k.1 * a.1 * k.1⁻¹ * a.1⁻¹, hKA_eq_Z₁ ▸
                ⟨by simpa [mul_assoc] using
                    K.mul_mem k.2 (hKnorm.conj_mem k.1⁻¹ (K.inv_mem k.2) a.1),
                  A.mul_mem (hAnorm.conj_mem a.1 a.2 k.1) (A.inv_mem a.2)⟩⟩
              map_one' := Subtype.ext (by simp)
              map_mul' := fun a₁ a₂ ↦ Subtype.ext (by
                have hc₂ : k.1 * a₂.1 * k.1⁻¹ ∈ A := hAnorm.conj_mem a₂.1 a₂.2 k.1
                have h2 : (k.1 * a₂.1 * k.1⁻¹ * a₂.1⁻¹) * a₁.1⁻¹ =
                    a₁.1⁻¹ * (k.1 * a₂.1 * k.1⁻¹ * a₂.1⁻¹) :=
                  congrArg Subtype.val (hAelem.1.is_comm.comm
                    ⟨_, A.mul_mem hc₂ (A.inv_mem a₂.2)⟩ ⟨_, A.inv_mem a₁.2⟩)
                calc k.1 * (a₁.1 * a₂.1) * k.1⁻¹ * (a₁.1 * a₂.1)⁻¹
                    = (k.1 * a₁.1 * k.1⁻¹) * ((k.1 * a₂.1 * k.1⁻¹ * a₂.1⁻¹) * a₁.1⁻¹) := by group
                  _ = (k.1 * a₁.1 * k.1⁻¹) * (a₁.1⁻¹ * (k.1 * a₂.1 * k.1⁻¹ * a₂.1⁻¹)) := by rw [h2]
                  _ = (k.1 * a₁.1 * k.1⁻¹ * a₁.1⁻¹) * (k.1 * a₂.1 * k.1⁻¹ * a₂.1⁻¹) := by group) }
          map_one' := by ext a; simp
          map_mul' := fun k₁ k₂ ↦ by
            ext a
            change (k₁.1 * k₂.1) * a.1 * (k₁.1 * k₂.1)⁻¹ * a.1⁻¹ =
              (k₁.1 * a.1 * k₁.1⁻¹ * a.1⁻¹) * (k₂.1 * a.1 * k₂.1⁻¹ * a.1⁻¹)
            have h2Z : k₂.1 * a.1 * k₂.1⁻¹ * a.1⁻¹ ∈ Z₁ := hKA_eq_Z₁ ▸
              ⟨by simpa [mul_assoc] using
                  K.mul_mem k₂.2 (hKnorm.conj_mem k₂.1⁻¹ (K.inv_mem k₂.2) a.1),
                A.mul_mem (hAnorm.conj_mem a.1 a.2 k₂.1) (A.inv_mem a.2)⟩
            have hconj : k₁.1 * (k₂.1 * a.1 * k₂.1⁻¹ * a.1⁻¹) * k₁.1⁻¹ =
                k₂.1 * a.1 * k₂.1⁻¹ * a.1⁻¹ := by
              calc k₁.1 * (k₂.1 * a.1 * k₂.1⁻¹ * a.1⁻¹) * k₁.1⁻¹
                  = (k₂.1 * a.1 * k₂.1⁻¹ * a.1⁻¹) * k₁.1 * k₁.1⁻¹ := by
                    rw [(hZ₁_cent h2Z).comm k₁.1]
                _ = k₂.1 * a.1 * k₂.1⁻¹ * a.1⁻¹ := by group
            have hcomm : (k₂.1 * a.1 * k₂.1⁻¹ * a.1⁻¹) * (k₁.1 * a.1 * k₁.1⁻¹ * a.1⁻¹) =
                (k₁.1 * a.1 * k₁.1⁻¹ * a.1⁻¹) * (k₂.1 * a.1 * k₂.1⁻¹ * a.1⁻¹) :=
              (hZ₁_cent h2Z).comm _
            calc (k₁.1 * k₂.1) * a.1 * (k₁.1 * k₂.1)⁻¹ * a.1⁻¹
                = (k₁.1 * (k₂.1 * a.1 * k₂.1⁻¹ * a.1⁻¹) * k₁.1⁻¹) *
                    (k₁.1 * a.1 * k₁.1⁻¹ * a.1⁻¹) := by group
              _ = (k₂.1 * a.1 * k₂.1⁻¹ * a.1⁻¹) * (k₁.1 * a.1 * k₁.1⁻¹ * a.1⁻¹) := by rw [hconj]
              _ = (k₁.1 * a.1 * k₁.1⁻¹ * a.1⁻¹) * (k₂.1 * a.1 * k₂.1⁻¹ * a.1⁻¹) := hcomm }
      have hφ_ker : φ.ker = (K ⊓ C).subgroupOf K := by
        ext k
        simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_inf,
          Subgroup.mem_centralizer_iff, C]
        constructor
        · intro hk
          refine ⟨k.2, fun a ha ↦ ?_⟩
          have h1 : k.1 * a * k.1⁻¹ * a⁻¹ = 1 :=
            congrArg (fun f : ↥A →* ↥Z₁ ↦ (f ⟨a, ha⟩).1) hk
          calc a * k.1 = (k.1 * a * k.1⁻¹ * a⁻¹)⁻¹ * (k.1 * a) := by group
            _ = 1⁻¹ * (k.1 * a) := by rw [h1]
            _ = k.1 * a := by simp
        · rintro ⟨_, hkC⟩
          ext a
          change k.1 * a.1 * k.1⁻¹ * a.1⁻¹ = 1
          calc k.1 * a.1 * k.1⁻¹ * a.1⁻¹ = a.1 * k.1 * k.1⁻¹ * a.1⁻¹ := by rw [hkC a.1 a.2]
            _ = 1 := by group
      have hCAK8 := hCAK_eq_8 ⟨hKea, hKcard, hKnorm, hKnC⟩
      set CAK := A ⊓ Subgroup.centralizer (K : Set G)
      have ha₁_ex : ∃ a₁ ∈ A, a₁ ∉ CAK := by
        by_contra h; push Not at h
        have hlt := Nat.card_le_card_of_injective (Subgroup.inclusion h)
          (Subgroup.inclusion_injective h)
        rw [hAcard, hCAK8] at hlt
        omega
      obtain ⟨a₁, ha₁A, ha₁n⟩ := ha₁_ex
      have hsup : CAK ⊔ Subgroup.zpowers a₁ = A := by
        have hle : CAK ⊔ Subgroup.zpowers a₁ ≤ A :=
          sup_le inf_le_left (Subgroup.zpowers_le.mpr ha₁A)
        have hlt1 : CAK < CAK ⊔ Subgroup.zpowers a₁ :=
          lt_of_le_of_ne le_sup_left fun heq ↦
            ha₁n (heq ▸ (le_sup_right : Subgroup.zpowers a₁ ≤ CAK ⊔ Subgroup.zpowers a₁)
              (Subgroup.mem_zpowers a₁))
        let _ : Fintype ↥(CAK ⊔ Subgroup.zpowers a₁) := Fintype.ofFinite _
        let _ : Fintype ↥A := Fintype.ofFinite _
        by_contra hne
        have hlt2 := natCard_lt_of_lt (lt_of_le_of_ne hle hne)
        have hlt1_c := natCard_lt_of_lt hlt1
        rw [hCAK8] at hlt1_c
        rw [hAcard] at hlt2
        rcases IsPGroup.iff_card.mp (hG.to_subgroup (CAK ⊔ Subgroup.zpowers a₁)) with ⟨c2, hc2⟩
        rw [hc2] at hlt1_c hlt2
        have : 3 < c2 :=
          (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by simpa using hlt1_c)
        have : c2 < 4 :=
          (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by simpa using hlt2)
        omega
      have hφ_range_le_2 : Nat.card ↥φ.range ≤ 2 := by
        have hinj : Function.Injective (fun f : ↥φ.range ↦ f.1 ⟨a₁, ha₁A⟩) := by
          rintro ⟨_, k₁, rfl⟩ ⟨_, k₂, rfl⟩ h12
          apply Subtype.ext
          ext ⟨a, haA⟩
          let _ : CommGroup ↥A := hAelem.commGroup
          let eqSub : Subgroup ↥A :=
            { carrier := {u : ↥A | φ k₁ u = φ k₂ u}
              one_mem' := by simp
              mul_mem' := fun {x y} hx hy ↦ by
                change φ k₁ (x * y) = φ k₂ (x * y)
                simp only [map_mul]
                rw [show φ k₁ x = φ k₂ x from hx, show φ k₁ y = φ k₂ y from hy]
              inv_mem' := fun {x} hx ↦ by
                change φ k₁ x⁻¹ = φ k₂ x⁻¹
                simp only [map_inv]
                rw [show φ k₁ x = φ k₂ x from hx] }
          have hCAK_sub : CAK.subgroupOf A ≤ eqSub := by
            rintro ⟨u, huA⟩ huCAK
            change φ k₁ ⟨u, huA⟩ = φ k₂ ⟨u, huA⟩
            apply Subtype.ext
            have h1 : k₁.1 * u * k₁.1⁻¹ * u⁻¹ = 1 := by
              have hc : k₁.1 * u = u * k₁.1 := huCAK.2 k₁.1 k₁.2
              rw [hc]
              group
            have h2 : k₂.1 * u * k₂.1⁻¹ * u⁻¹ = 1 := by
              have hc : k₂.1 * u = u * k₂.1 := huCAK.2 k₂.1 k₂.2
              rw [hc]
              group
            exact h1.trans h2.symm
          have hzp_sub : Subgroup.zpowers (⟨a₁, ha₁A⟩ : ↥A) ≤ eqSub :=
            Subgroup.zpowers_le.mpr h12
          have htop : eqSub = ⊤ := by
            rw [eq_top_iff]
            intro ⟨u, huA⟩ _
            have hu_mem : u ∈ CAK ⊔ Subgroup.zpowers a₁ := hsup ▸ huA
            have hu_sub : (⟨u, huA⟩ : ↥A) ∈ (CAK.subgroupOf A) ⊔ Subgroup.zpowers ⟨a₁, ha₁A⟩ := by
              have hzp_map :
                  (Subgroup.zpowers (⟨a₁, ha₁A⟩ : ↥A)).map A.subtype = Subgroup.zpowers a₁ :=
                le_antisymm
                  (Subgroup.map_le_iff_le_comap.mpr
                    (Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers a₁)))
                  (Subgroup.zpowers_le.mpr ⟨⟨a₁, ha₁A⟩, Subgroup.mem_zpowers _, rfl⟩)
              have hmap : (((CAK.subgroupOf A) ⊔ Subgroup.zpowers ⟨a₁, ha₁A⟩).map A.subtype) =
                  CAK ⊔ Subgroup.zpowers a₁ := by
                rw [Subgroup.map_sup, map_subgroupOf_eq_self inf_le_left, hzp_map]
              have : u ∈ (((CAK.subgroupOf A) ⊔ Subgroup.zpowers ⟨a₁, ha₁A⟩).map A.subtype) :=
                hmap.symm ▸ hu_mem
              obtain ⟨⟨v, hvA⟩, hv_mem, hv_eq⟩ := this
              have : (⟨u, huA⟩ : ↥A) = ⟨v, hvA⟩ := Subtype.ext hv_eq.symm
              exact this ▸ hv_mem
            exact (sup_le hCAK_sub hzp_sub) hu_sub
          have ha_eq : (⟨a, haA⟩ : ↥A) ∈ eqSub := htop ▸ trivial
          exact congrArg Subtype.val ha_eq
        exact (Nat.card_le_card_of_injective _ hinj).trans (by rw [hZ₁card])
      have hrange_gt1 : 1 < Nat.card ↥φ.range := by
        have hlt : (K ⊓ C).subgroupOf K < ⊤ := lt_of_le_of_ne le_top fun htop ↦ hKnC (by
          have heq := congrArg (Subgroup.map K.subtype) htop
          rw [map_subgroupOf_eq_self inf_le_left, Subgroup.map_top, Subgroup.range_subtype] at heq
          exact heq.symm.le.trans inf_le_right)
        rw [← hφ_ker] at hlt
        have heq := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
        have hnt : Nontrivial (↥K ⧸ φ.ker) := QuotientGroup.nontrivial_iff.mpr hlt.ne
        have h1lt : 1 < Nat.card (↥K ⧸ φ.ker) := Finite.one_lt_card_iff_nontrivial.mpr hnt
        exact heq ▸ h1lt
      have hrange2 : Nat.card ↥φ.range = 2 := by omega
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
      have heq := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
      rw [heq, hrange2, hφ_ker, natCard_subgroupOf_eq inf_le_left, hKcard] at hmul
      dsimp only [C] at hmul ⊢
      omega
    let f2 : N2 → Subgroup G × Subgroup G :=
      fun K ↦ (K.1.1 ⊓ C, A ⊓ Subgroup.centralizer (K.1.1 : Set G))
    refine even_of_fiber_dvd f2 fun ⟨M, J⟩ ↦ ?_
    by_cases hne : Nonempty {K : N2 // f2 K = (M, J)}
    swap
    · rw [Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp hne))]; exact dvd_zero 2
    obtain ⟨⟨⟨K₁, hK₁_mem⟩, hK₁A⟩, hK₁f⟩ := hne
    have hM_eq : K₁ ⊓ C = M := congrArg Prod.fst hK₁f
    have hJ_eq : A ⊓ Subgroup.centralizer (K₁ : Set G) = J := congrArg Prod.snd hK₁f
    have hMcard : Nat.card ↥M = 4 := hM_eq ▸ hKC_card_4 ⟨⟨K₁, hK₁_mem⟩, hK₁A⟩
    have hJcard : Nat.card ↥J = 8 := hJ_eq ▸ hCAK_eq_8 hK₁_mem
    have hMnorm : M.Normal := by
      have := hK₁_mem.2.2.1; rw [← hM_eq]; exact normal_inf this hCnorm
    have hJnorm : J.Normal := by
      have : (Subgroup.centralizer (K₁ : Set G)).Normal :=
        have _ := hK₁_mem.2.2.1; normal_centralizer_of_normal K₁
      rw [← hJ_eq]
      exact normal_inf hAnorm this
    have hZ₁_le_M : Z₁ ≤ M := by
      rw [← hM_eq]
      exact le_inf (hZ₁_le_K hK₁_mem.2.2.1 hK₁_mem.1 hK₁_mem.2.1) (hZ₁_le_A.trans hAC)
    have hZ₁_le_J : Z₁ ≤ J := by
      rw [← hJ_eq]
      exact le_inf hZ₁_le_A fun z hz k _ ↦ ((hZ₁_cent hz).comm k).symm
    let π := QuotientGroup.mk' Z₁
    let Jbar : Subgroup (G ⧸ Z₁) := J.map π
    have hJbar_norm : Jbar.Normal := Subgroup.Normal.map hJnorm π (QuotientGroup.mk'_surjective Z₁)
    have hJbar_ne : Jbar ≠ ⊥ := fun hbot ↦ by
      have hJZ : J ≤ Z₁ := fun x hx ↦ by
        have hx1 : π x ∈ (⊥ : Subgroup (G ⧸ Z₁)) := hbot ▸ ⟨x, hx, rfl⟩
        exact (QuotientGroup.eq_one_iff x).mp hx1
      have hle := Nat.card_le_card_of_injective (Subgroup.inclusion hJZ)
        (Subgroup.inclusion_injective hJZ)
      rw [hJcard, hZ₁card] at hle
      omega
    obtain ⟨q₀, hq₀_mem, hq₀_ord⟩ :=
      (hG.to_quotient Z₁).exists_mem_inf_center_orderOf_eq_prime hJbar_ne
    obtain ⟨a₀, ha₀J, ha₀_q⟩ := hq₀_mem.1
    have ha₀nZ : a₀ ∉ Z₁ := fun h ↦ by
      have h1 : q₀ = 1 := by rw [← ha₀_q]; exact (QuotientGroup.eq_one_iff a₀).mpr h
      rw [h1, orderOf_one] at hq₀_ord
      omega
    have ha₀A : a₀ ∈ A := (hJ_eq ▸ ha₀J).1
    have ha₀_sq : a₀ ^ 2 = 1 := hAelem.2 a₀ ha₀A
    have ha₀_comm_Z₁ : ∀ g : G, g * a₀ * g⁻¹ * a₀⁻¹ ∈ Z₁ := fun g ↦ by
      have hcomm : (g : G ⧸ Z₁) * q₀ = q₀ * (g : G ⧸ Z₁) :=
        Subgroup.mem_center_iff.mp hq₀_mem.2 _
      rw [← QuotientGroup.eq_one_iff]
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, QuotientGroup.mk_inv]
      have hqa : (a₀ : G ⧸ Z₁) = q₀ := ha₀_q
      rw [hqa, hcomm, mul_inv_cancel_right, mul_inv_cancel]
    let inv2 : {K : N2 // f2 K = (M, J)} → {K : N2 // f2 K = (M, J)} :=
      fun ⟨⟨⟨K, hKea, hKcard, hKnorm, hKnC⟩, hKA2⟩, hKf⟩ ↦
        have hKM : K ⊓ C = M := congrArg Prod.fst hKf
        have hKJ : A ⊓ Subgroup.centralizer (K : Set G) = J := congrArg Prod.snd hKf
        have hMK : M ≤ K := hKM ▸ inf_le_left
        have ha₀C_K : a₀ ∈ Subgroup.centralizer (K : Set G) := (hKJ ▸ ha₀J).2
        have hZ₁_le_KA : Z₁ ≤ K ⊓ A := le_inf (hZ₁_le_K hKnorm hKea hKcard) hZ₁_le_A
        have hKA_eq_Z₁ : K ⊓ A = Z₁ := by
          let _ : Fintype ↥Z₁ := Fintype.ofFinite _
          let _ : Fintype ↥(K ⊓ A) := Fintype.ofFinite _
          by_contra hne
          have hlt := natCard_lt_of_lt (lt_of_le_of_ne hZ₁_le_KA (Ne.symm hne))
          rw [hZ₁card, hKA2] at hlt
          omega
        have ha₀nK : a₀ ∉ K := fun h ↦ ha₀nZ (hKA_eq_Z₁ ▸ ⟨h, ha₀A⟩)
        let K' := twistSubgroup hG hMK hMcard hKea hKcard ha₀_sq ha₀C_K
        have hK'M : K' ⊓ C = M := by
          ext y
          simp only [Subgroup.mem_inf]
          refine ⟨fun ⟨hyK', hyC⟩ ↦ ?_,
            fun hyM ↦ ⟨twistSubgroup_le hG hMK hMcard hKea hKcard ha₀_sq ha₀C_K hyM,
              (hM_eq ▸ hyM).2⟩⟩
          rcases (twistSubgroup_iff ..).mp hyK' with hyM | ⟨x, hxK, hxM, rfl⟩
          · exact hyM
          · exfalso
            have hxC : x ∈ C := by
              have : x * a₀ * a₀⁻¹ ∈ C := C.mul_mem hyC (C.inv_mem (hAC ha₀A))
              simpa using this
            exact hxM (hKM ▸ ⟨hxK, hxC⟩)
        have hK'A : K' ⊓ A = Z₁ := by
          ext y
          simp only [Subgroup.mem_inf]
          refine ⟨fun ⟨hyK', hyA⟩ ↦ ?_,
            fun hyZ ↦ ⟨twistSubgroup_le hG hMK hMcard hKea hKcard ha₀_sq ha₀C_K (hZ₁_le_M hyZ),
              hZ₁_le_A hyZ⟩⟩
          rcases (twistSubgroup_iff ..).mp hyK' with hyM | ⟨x, hxK, hxM, rfl⟩
          · have hyC : y ∈ C := (hM_eq ▸ hyM).2
            have hyK : y ∈ K := hMK hyM
            exact hKA_eq_Z₁ ▸ ⟨hyK, hyA⟩
          · exfalso
            have hxA : x ∈ A := by
              have : x * a₀ * a₀⁻¹ ∈ A := A.mul_mem hyA (A.inv_mem ha₀A)
              simpa using this
            have hxZ : x ∈ Z₁ := hKA_eq_Z₁ ▸ ⟨hxK, hxA⟩
            exact hxM (hZ₁_le_M hxZ)
        have hK'J : A ⊓ Subgroup.centralizer (K' : Set G) = J := by
          rw [← hKJ]
          ext a
          simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
          refine and_congr_right fun haA ↦ ⟨fun hC' k hkK ↦ ?_, fun hC k hkK' ↦ ?_⟩
          · by_cases hkM : k ∈ M
            · exact hC' k (twistSubgroup_le hG hMK hMcard hKea hKcard ha₀_sq ha₀C_K hkM)
            · have h1 := hC' (k * a₀) ((twistSubgroup_iff ..).mpr (Or.inr ⟨k, hkK, hkM, rfl⟩))
              have ha_a₀ : a * a₀ = a₀ * a :=
                congrArg Subtype.val (hAelem.1.is_comm.comm ⟨a, haA⟩ ⟨a₀, ha₀A⟩)
              calc k * a = k * (a * a₀) * a₀⁻¹ := by group
                _ = k * (a₀ * a) * a₀⁻¹ := by rw [ha_a₀]
                _ = (k * a₀) * a * a₀⁻¹ := by group
                _ = a * (k * a₀) * a₀⁻¹ := by rw [h1]
                _ = a * k := by group
          · rcases (twistSubgroup_iff ..).mp hkK' with hkM | ⟨x, hxK, _, rfl⟩
            · exact hC k (hMK hkM)
            · have ha_a₀ : a * a₀ = a₀ * a :=
                congrArg Subtype.val (hAelem.1.is_comm.comm ⟨a, haA⟩ ⟨a₀, ha₀A⟩)
              calc (x * a₀) * a = x * (a₀ * a) := by group
                _ = x * (a * a₀) := by rw [← ha_a₀]
                _ = (x * a) * a₀ := by group
                _ = (a * x) * a₀ := by rw [hC x hxK]
                _ = a * (x * a₀) := by group
        have hK'norm : K'.Normal := ⟨fun y hyK' g ↦ by
          rcases (twistSubgroup_iff ..).mp hyK' with hyM | ⟨x, hxK, hxM, rfl⟩
          · exact (twistSubgroup_iff ..).mpr (Or.inl (hMnorm.conj_mem y hyM g))
          · have hgxK : g * x * g⁻¹ ∈ K := hKnorm.conj_mem x hxK g
            have hgxM : g * x * g⁻¹ ∉ M := fun h ↦ hxM (by
              have := hMnorm.conj_mem _ h g⁻¹; simpa [mul_assoc] using this)
            have hga₀ : g * a₀ * g⁻¹ * a₀⁻¹ ∈ M := hZ₁_le_M (ha₀_comm_Z₁ g)
            refine (twistSubgroup_iff ..).mpr (Or.inr ⟨(g * x * g⁻¹) * (g * a₀ * g⁻¹ * a₀⁻¹),
              K.mul_mem hgxK (hMK hga₀), fun h ↦ hgxM (by
                simpa [mul_assoc] using M.mul_mem h (M.inv_mem hga₀)), by group⟩)⟩
        have hK'nC : ¬ K' ≤ C := fun hle ↦ by
          have : A ⊓ Subgroup.centralizer (K' : Set G) = A := by
            refine le_antisymm inf_le_left fun a ha ↦ ⟨ha, fun k hk ↦ (hle hk a ha).symm⟩
          rw [this, ← hKJ] at hK'J
          have := hCAK_eq_8 ⟨hKea, hKcard, hKnorm, hKnC⟩
          have hc_eq := congrArg (fun S : Subgroup G ↦ Nat.card ↥S) hK'J
          rw [hAcard, this] at hc_eq
          omega
        ⟨⟨⟨K', twistSubgroup_ea hG hMK hMcard hKea hKcard ha₀_sq ha₀C_K,
          twistSubgroup_card hG hMK hMcard hKea hKcard ha₀_sq ha₀C_K ha₀nK,
          hK'norm, hK'nC⟩, hK'A.symm ▸ hZ₁card⟩, Prod.ext hK'M hK'J⟩
    refine even_of_invol_fpf inv2 (fun K ↦ ?_) (fun K hK ↦ ?_)
    · rcases K with ⟨⟨⟨K, hKea, hKcard, hKnorm, hKnC⟩, hKA2⟩, hKf⟩
      refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
      have hKM : K ⊓ C = M := congrArg Prod.fst hKf
      have hKJ : A ⊓ Subgroup.centralizer (K : Set G) = J := congrArg Prod.snd hKf
      have hMK : M ≤ K := hKM ▸ inf_le_left
      have ha₀C_K : a₀ ∈ Subgroup.centralizer (K : Set G) := (hKJ ▸ ha₀J).2
      have hZ₁_le_KA : Z₁ ≤ K ⊓ A := le_inf (hZ₁_le_K hKnorm hKea hKcard) hZ₁_le_A
      have hKA_eq_Z₁ : K ⊓ A = Z₁ := by
        let _ : Fintype ↥Z₁ := Fintype.ofFinite _
        let _ : Fintype ↥(K ⊓ A) := Fintype.ofFinite _
        by_contra hne
        have hlt := natCard_lt_of_lt (lt_of_le_of_ne hZ₁_le_KA (Ne.symm hne))
        rw [hZ₁card, hKA2] at hlt
        omega
      have ha₀nK : a₀ ∉ K := fun h ↦ ha₀nZ (hKA_eq_Z₁ ▸ ⟨h, ha₀A⟩)
      exact twistSubgroup_invol hG hMK hMcard hKea hKcard ha₀_sq ha₀C_K ha₀nK
    · rcases K with ⟨⟨⟨K, hKea, hKcard, hKnorm, hKnC⟩, hKA2⟩, hKf⟩
      have heq := congrArg (fun z : {K : N2 // f2 K = (M, J)} ↦ z.1.1.1) hK
      have hKM : K ⊓ C = M := congrArg Prod.fst hKf
      have hKJ : A ⊓ Subgroup.centralizer (K : Set G) = J := congrArg Prod.snd hKf
      have hMK : M ≤ K := hKM ▸ inf_le_left
      have ha₀C_K : a₀ ∈ Subgroup.centralizer (K : Set G) := (hKJ ▸ ha₀J).2
      have hZ₁_le_KA : Z₁ ≤ K ⊓ A := le_inf (hZ₁_le_K hKnorm hKea hKcard) hZ₁_le_A
      have hKA_eq_Z₁ : K ⊓ A = Z₁ := by
        let _ : Fintype ↥Z₁ := Fintype.ofFinite _
        let _ : Fintype ↥(K ⊓ A) := Fintype.ofFinite _
        by_contra hne
        have hlt := natCard_lt_of_lt (lt_of_le_of_ne hZ₁_le_KA (Ne.symm hne))
        rw [hZ₁card, hKA2] at hlt
        omega
      have ha₀nK : a₀ ∉ K := fun h ↦ ha₀nZ (hKA_eq_Z₁ ▸ ⟨h, ha₀A⟩)
      exact twistSubgroup_ne hG hMK hMcard hKea hKcard ha₀_sq ha₀C_K ha₀nK heq
  let eN : N_out ≃ N4 ⊕ N2 :=
    { toFun := fun K ↦ if h4 : Nat.card ↥(K.1 ⊓ A) = 4 then Sum.inl ⟨K, h4⟩
        else Sum.inr ⟨K, (hKA_vals K.2).resolve_left h4⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun K ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨K, h4⟩ | ⟨K, h2⟩ <;> dsimp only
        · split_ifs with h
          · rfl
          · change ¬ Nat.card ↥(K.1 ⊓ A) = 4 at h
            exact False.elim (h h4)
        · split_ifs with h
          · change Nat.card ↥(K.1 ⊓ A) = 4 at h
            omega
          · rfl }
  rw [Nat.card_congr eN, Nat.card_sum]
  exact dvd_add hN4_even hN2_even

/-! ### Result 4: Complete Odd-Parity Congruence for Order `8` (`p = 2, k = 3`) -/

/-- Whenever a finite `2`-group `G` of order `2 ^ n` and exponent `2 ^ e` satisfies Laffey's
rank-`3` inequality `12 + 3 * e ≤ n`, the number of elementary abelian subgroups of order `8` in `G`
is odd (`≡ 1 [MOD 2]`). -/
theorem elemAbelian_two_card_eight_modEq_one_of_bound {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup 2 G) {n e : ℕ} (hcard : Nat.card G = 2 ^ n)
    (hexp : Monoid.exponent G = 2 ^ e) (hn : 12 + 3 * e ≤ n) :
    Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 8} ≡ 1 [MOD 2] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases he2 : e ≤ 1
  · have htop_ea : (⊤ : Subgroup G).IsElemAbelian 2 := by
      have hG2 : ∀ x : G, x ^ 2 = 1 := fun x ↦ by
        have hx := Monoid.pow_exponent_eq_one x
        rw [hexp] at hx
        rcases show e = 0 ∨ e = 1 by omega with rfl | rfl
        · simp only [pow_zero, pow_one] at hx
          rw [hx, one_pow]
        · simpa [pow_one] using hx
      have hcomm : ∀ x y : G, x * y = y * x := fun x y ↦ by
        have hxy : (x * y) * (x * y) = 1 := by simpa [sq] using hG2 (x * y)
        have hxi : x⁻¹ = x := inv_eq_of_mul_eq_one_left (by simpa [sq] using hG2 x)
        have hyi : y⁻¹ = y := inv_eq_of_mul_eq_one_left (by simpa [sq] using hG2 y)
        calc x * y = (x * y)⁻¹ := (inv_eq_of_mul_eq_one_left hxy).symm
          _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
          _ = y * x := by rw [hyi, hxi]
      exact ⟨⟨⟨fun a b ↦ Subtype.ext (hcomm a.1 b.1)⟩⟩, fun x _ ↦ hG2 x⟩
    have hcard_ge : 2 ^ 3 ≤ Nat.card ↥(⊤ : Subgroup G) := by
      rw [Subgroup.card_top, hcard]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    simpa using elemAbelian_two_card_modEq_one_of_central_le hG (k := 3) (Z₁ := ⊤)
      (fun x _ ↦ Subgroup.mem_center_iff.mpr fun y ↦
        congrArg Subtype.val (htop_ea.1.is_comm.comm ⟨y, trivial⟩ ⟨x, trivial⟩))
      htop_ea hcard_ge
  · push Not at he2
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
    rcases IsPGroup.iff_card.mp (hG.to_subgroup Z₁) with ⟨c, hc⟩
    by_cases hc3 : 3 ≤ c
    · have hZcard : 2 ^ 3 ≤ Nat.card ↥Z₁ := by
        rw [hc]; exact Nat.pow_le_pow_right (by decide) hc3
      simpa using elemAbelian_two_card_modEq_one_of_central_le hG hZ₁_cent hZ₁_ea hZcard
    · push Not at hc3
      have hc1 : 1 ≤ c := by
        have hnt : (⊤ : Subgroup G) ≠ ⊥ := by
          intro hbot
          have hc1 : Nat.card (⊤ : Subgroup G) = 1 := by rw [hbot, Subgroup.card_bot]
          rw [Subgroup.card_top, hcard] at hc1
          have h2e : 2 ^ 18 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        obtain ⟨z, hz, hz_ord⟩ := hG.exists_mem_inf_center_orderOf_eq_prime hnt
        have hzZ₁ : z ∈ Z₁ := Subgroup.mem_ohm_of_pow_eq_one hz.2 (by
          rw [pow_one, ← hz_ord]; exact pow_orderOf_eq_one z)
        have hle : Nat.card ↥(Subgroup.zpowers z) ≤ Nat.card ↥Z₁ :=
          Nat.card_le_card_of_injective (Subgroup.inclusion (Subgroup.zpowers_le.mpr hzZ₁))
            (Subgroup.inclusion_injective _)
        rw [Nat.card_zpowers, hz_ord, hc] at hle
        by_contra hc0
        have : 2 ^ c ≤ 2 ^ 0 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
      let P : Subgroup G → Prop := fun H ↦ H.Normal ∧ H.IsElemAbelian 2
      have hbotP : P ⊥ := ⟨Subgroup.normal_bot, Subgroup.isElemAbelian_bot 2 G⟩
      rcases Set.Finite.exists_le_maximal (Set.toFinite {H : Subgroup G | P H}) hbotP with
        ⟨A, -, hmax⟩
      rcases IsPGroup.iff_card.mp (hG.to_subgroup A) with ⟨r, hAcard⟩
      have hLaffey : 2 * n ≤ r * (3 * r - 1) + 2 * e * r :=
        hG.two_mul_le_of_maximal_normal_elemAbelian_two hcard (by rw [hexp]) hmax hAcard
      have hr3 : 3 ≤ r := by
        by_contra hr_lt
        rcases show r = 0 ∨ r = 1 ∨ r = 2 by omega with rfl | rfl | rfl <;> omega
      by_cases hr3_eq : r = 3
      · subst hr3_eq
        have heq_n : 2 * n = 3 * (3 * 3 - 1) + 2 * e * 3 := by omega
        simpa using elemAbelian_two_card_modEq_one_of_equality_bound hG hcard hexp he2 hmax
          hAcard heq_n
      · by_cases hr5 : 5 ≤ r
        · have hbound : (3 + 1) ^ 2 < 4 * r := by omega
          simpa using elemAbelian_two_card_modEq_one_of_normal_rank_gt hG hmax.prop.1
            hmax.prop.2 hAcard hbound
        · have hr4 : r = 4 := by omega
          subst hr4
          rcases show c = 1 ∨ c = 2 by omega with rfl | rfl
          · exact elemAbelian_two_order_eight_of_central_card_two hG hcard hexp he2 hmax
              hAcard (by rw [hc]; norm_num) hn
          · exact elemAbelian_two_order_eight_of_central_card_four hG hcard he2 hmax
              hAcard (by rw [hc]; norm_num) hn

end Papers.arxiv_2201_07504
