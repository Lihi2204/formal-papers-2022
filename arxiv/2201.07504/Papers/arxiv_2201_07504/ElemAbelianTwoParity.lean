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

/-!
# Odd-Parity Congruence Theorems for Elementary Abelian `2`-Subgroups

This module proves self-contained modulo-`2` counting theorems for elementary abelian subgroups of
order `2 ^ k` in finite `2`-groups, supporting the `p = 2` cases of Corollary III in
`ElemAbelianCorollaries`:

1. `elemAbelian_two_card_modEq_one_of_central_le`: if `G` contains a central elementary abelian
   `2`-subgroup `Z₁ ≤ Z(G)` of order at least `2 ^ k`, then the number of elementary abelian
   subgroups of order `2 ^ k` in `G` is odd.
2. `elemAbelian_two_card_modEq_one_of_normal_rank_gt_sharp`,
   `elemAbelian_two_card_modEq_one_of_normal_rank_gt_eight`, and
   `elemAbelian_two_card_modEq_one_of_normal_rank_gt`: if `G` contains a normal elementary
   abelian `2`-subgroup `V ◁ G` of order `2 ^ m` with `(k - d + 3) * d < 2 * m` for all `d < k`
   (in particular `(k + 3) ^ 2 < 8 * m` or `(k + 1) ^ 2 < 4 * m`), then the number of elementary
   abelian subgroups of order `2 ^ k` in `G` is odd.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2201_07504

universe u

/-! ### Private Algebraic and Counting Helpers -/

private lemma zmod2_mul_self (c : Multiplicative (ZMod 2)) : c * c = 1 := by
  revert c; decide

private lemma zmod2_eq_ofAdd_one {c : Multiplicative (ZMod 2)} (hc : c ≠ 1) :
    c = Multiplicative.ofAdd (1 : ZMod 2) := by
  revert c hc; decide

private lemma zmod2_ofAdd_one_ne_one : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by
  decide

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

private lemma exists_nontrivial_hom_zmod_two_of_ne_bot {H : Type*} [Group H] [Finite H]
    (hH : IsPGroup 2 H) (hnt : Nontrivial H) :
    ∃ ψ : H →* Multiplicative (ZMod 2), ψ ≠ 1 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hH
  have hn1 : 1 ≤ n := by
    by_contra hn0
    have hn0' : n = 0 := by omega
    rw [hn0', pow_zero] at hn
    let _ : Fintype H := Fintype.ofFinite H
    rw [Nat.card_eq_fintype_card] at hn
    have : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact false_of_nontrivial_of_subsingleton H
  have hbot : Nat.card (⊥ : Subgroup H) = 2 ^ 0 := by rw [Subgroup.card_bot, pow_zero]
  have htop : Nat.card (⊤ : Subgroup H) = 2 ^ n := by
    rw [Subgroup.card_top, hn]
  obtain ⟨M, hMnorm, -, -, hMcard⟩ := IsPGroup.exists_normal_between_card_eq_pow hH
    (bot_le (a := ⊤)) hbot htop (Nat.zero_le (n - 1)) (by omega)
  have hQcard : Nat.card (H ⧸ M) = 2 := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup M
    rw [hn, hMcard] at hmul
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
    have hpos : 0 < 2 ^ (n - 1) := Nat.pow_pos (by decide)
    exact mul_right_cancel₀ hpos.ne' (hmul.symm.trans hpow)
  have hQ2 : ∀ x y : H ⧸ M, x ≠ 1 → y ≠ 1 → x = y := by
    intro x y hx hy
    let _ : Fintype (H ⧸ M) := Fintype.ofFinite (H ⧸ M)
    have hfc : Fintype.card (H ⧸ M) = 2 := by rw [← Nat.card_eq_fintype_card, hQcard]
    have huniv : (Finset.univ : Finset (H ⧸ M)).card = 2 := hfc
    have hsub : ({1, x, y} : Finset (H ⧸ M)).card ≤ 2 := by
      rw [← huniv]; exact Finset.card_le_univ _
    by_contra hxy
    have h3 : ({1, x, y} : Finset (H ⧸ M)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
      simp [hx.symm, hy.symm]
    omega
  have hQsq : ∀ x : H ⧸ M, x ^ 2 = 1 := fun x ↦ by
    let _ : Fintype (H ⧸ M) := Fintype.ofFinite (H ⧸ M)
    simpa [← Nat.card_eq_fintype_card, hQcard] using pow_card_eq_one (x := x)
  let f : (H ⧸ M) →* Multiplicative (ZMod 2) :=
    { toFun := fun x ↦ if x = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        by_cases hx : x = 1 <;> by_cases hy : y = 1
        · simp [hx, hy]
        · simp [hx, hy]
        · simp [hx, hy]
        · have hxy : x = y := hQ2 x y hx hy
          have hmul1 : x * y = 1 := by rw [hxy, ← sq]; exact hQsq y
          simp only [hx, hy, hmul1, ↓reduceIte]
          exact (zmod2_mul_self _).symm }
  refine ⟨f.comp (QuotientGroup.mk' M), fun h1 ↦ ?_⟩
  have hQnt : Nontrivial (H ⧸ M) := by
    let _ : Fintype (H ⧸ M) := Fintype.ofFinite (H ⧸ M)
    refine Fintype.one_lt_card_iff_nontrivial.mp ?_
    rw [← Nat.card_eq_fintype_card, hQcard]
    omega
  obtain ⟨q, hq1⟩ := exists_ne (1 : H ⧸ M)
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
  have hval := DFunLike.congr_fun h1 h
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, MonoidHom.one_apply,
    MonoidHom.coe_mk, OneHom.coe_mk, f, hq1, ↓reduceIte] at hval
  exact zmod2_ofAdd_one_ne_one hval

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
            rw [mul_inv_rev, (hZC (Z₁.inv_mem hz)).comm k⁻¹] } := by
      refine sup_le ?_ ?_
      · intro k hk; exact ⟨k, hk, 1, Z₁.one_mem, (mul_one k).symm⟩
      · intro z hz; exact ⟨1, K.one_mem, z, hz, (one_mul z).symm⟩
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

/-! ### Result 1: Central Elementary Abelian `2`-Subgroup Parity Lemmas -/

/-- For any finite `2`-group `G` and central elementary abelian `2`-subgroup `Z₁ ≤ Z(G)`, the
number of elementary abelian `2`-subgroups `K` of order `2 ^ k` that are incomparable with `Z₁`
(`¬ K ≤ Z₁ ∧ ¬ Z₁ ≤ K`) is even. -/
theorem elemAbelian_two_card_disjoint_both_even {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (k : ℕ) {Z₁ : Subgroup G} (hZC : Z₁ ≤ Subgroup.center G)
    (hZea : Z₁.IsElemAbelian 2) :
    2 ∣ Nat.card {K : Subgroup G |
      K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k ∧ ¬ K ≤ Z₁ ∧ ¬ Z₁ ≤ K} := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S := {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k ∧ ¬ K ≤ Z₁ ∧ ¬ Z₁ ≤ K}
  let f : S → Subgroup G × Subgroup G := fun K ↦ (K.1 ⊔ Z₁, K.1 ⊓ Z₁)
  refine even_of_fiber_dvd f fun ⟨M, I⟩ ↦ ?_
  by_cases hne : Nonempty {K : S // f K = (M, I)}
  swap
  · rw [Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp hne))]
    exact dvd_zero 2
  obtain ⟨⟨K₁, hK₁ea, hK₁card, hK₁nZ, hZnK₁⟩, hK₁f⟩ := hne
  have hM_eq : K₁ ⊔ Z₁ = M := congrArg Prod.fst hK₁f
  have hI_eq : K₁ ⊓ Z₁ = I := congrArg Prod.snd hK₁f
  have hMea : M.IsElemAbelian 2 := hM_eq ▸ isElemAbelian_two_sup_of_central hK₁ea hZea hZC
  have hZM_le : Z₁ ≤ M := hM_eq ▸ le_sup_right
  have hZM_lt : Z₁ < M := lt_of_le_of_ne hZM_le fun h ↦ by
    apply hK₁nZ
    rw [h, ← hM_eq]
    exact le_sup_left
  have hIZ_lt : I < Z₁ := lt_of_le_of_ne (hI_eq ▸ inf_le_right) fun h ↦ by
    apply hZnK₁
    rw [← h, ← hI_eq]
    exact inf_le_left
  have hz_ex : ∃ z₀ ∈ Z₁, z₀ ∉ I := by
    by_contra h
    push Not at h
    exact hIZ_lt.ne' (le_antisymm h hIZ_lt.le)
  obtain ⟨z₀, hz₀Z, hz₀nI⟩ := hz_ex
  have hz₀M : z₀ ∈ M := hZM_le hz₀Z
  have hz₀sq : z₀ ^ 2 = 1 := hZea.2 z₀ hz₀Z
  let Zsub : Subgroup ↥M := Z₁.subgroupOf M
  have hZsub_lt : Zsub < ⊤ := by
    refine lt_of_le_of_ne le_top fun h ↦ hZM_lt.ne ?_
    have := congrArg (Subgroup.map M.subtype) h
    rw [map_subgroupOf_eq_self hZM_le, Subgroup.map_top, Subgroup.range_subtype] at this
    exact this
  let _ : CommGroup ↥M := hMea.commGroup
  have : Zsub.Normal := ⟨fun n hn g ↦ by
    rw [mul_comm g n, mul_assoc, mul_inv_cancel, mul_one]
    exact hn⟩
  have hQnt : Nontrivial (↥M ⧸ Zsub) :=
    QuotientGroup.nontrivial_iff.mpr hZsub_lt.ne
  obtain ⟨ψ₀, hψ₀⟩ := exists_nontrivial_hom_zmod_two_of_ne_bot
    ((hG.to_subgroup M).to_quotient Zsub) hQnt
  let ψ : ↥M →* Multiplicative (ZMod 2) := ψ₀.comp (QuotientGroup.mk' Zsub)
  have hψ_ker : Zsub ≤ ψ.ker := fun z hz ↦ by
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, ψ]
    rw [(QuotientGroup.eq_one_iff z).mpr hz, map_one]
  have hψ_ne : ψ ≠ 1 := fun h ↦ hψ₀ (MonoidHom.ext fun q ↦ by
    obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective q
    exact DFunLike.congr_fun h m)
  let z₀M : ↥M := ⟨z₀, hz₀M⟩
  have hz₀M_sq : z₀M ^ 2 = 1 := Subtype.ext hz₀sq
  let η : Multiplicative (ZMod 2) →* ↥M :=
    { toFun := fun c ↦ if c = 1 then 1 else z₀M
      map_one' := by simp
      map_mul' := fun a b ↦ by
        by_cases ha : a = 1 <;> by_cases hb : b = 1
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb]
        · rw [zmod2_eq_ofAdd_one ha, zmod2_eq_ofAdd_one hb, zmod2_mul_self]
          simp [← sq, hz₀M_sq] }
  let φ : ↥M →* ↥M :=
    { toFun := fun x ↦ x * η (ψ x)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        rw [map_mul, map_mul]
        ac_rfl }
  have hη_ker : ∀ c : Multiplicative (ZMod 2), ψ (η c) = 1 := fun c ↦ by
    by_cases hc : c = 1
    · rw [hc, map_one, map_one]
    · simpa [η, hc] using hψ_ker hz₀Z
  have hφ_inv : ∀ x : ↥M, φ (φ x) = x := fun x ↦ by
    have hψφ : ψ (φ x) = ψ x := by
      change ψ (x * η (ψ x)) = ψ x
      rw [map_mul, hη_ker, mul_one]
    change (x * η (ψ x)) * η (ψ (φ x)) = x
    rw [hψφ, mul_assoc, ← map_mul, zmod2_mul_self (ψ x), map_one, mul_one]
  have hφ_inj : Function.Injective φ := fun x y h ↦ by
    have := congrArg φ h
    rwa [hφ_inv, hφ_inv] at this
  let invFun : {K : S // f K = (M, I)} → {K : S // f K = (M, I)} :=
    fun ⟨⟨K, hKea, hKcard, _, _⟩, hKf⟩ ↦
      have hKsup : K ⊔ Z₁ = M := congrArg Prod.fst hKf
      have hKinf : K ⊓ Z₁ = I := congrArg Prod.snd hKf
      have hKM : K ≤ M := hKsup ▸ le_sup_left
      let K' : Subgroup G := ((K.subgroupOf M).map φ).map M.subtype
      have hK'M : K' ≤ M := by rintro _ ⟨_, _, rfl⟩; exact Subtype.coe_prop _
      have hK'card : Nat.card ↥K' = 2 ^ k := by
        change Nat.card ↥(((K.subgroupOf M).map φ).map M.subtype) = 2 ^ k
        rw [natCard_map_subtype,
          (Nat.card_congr (Subgroup.equivMapOfInjective _ φ hφ_inj).toEquiv).symm,
          natCard_subgroupOf_eq hKM, hKcard]
      have hK'ea : K'.IsElemAbelian 2 := hMea.mono hK'M
      have hK'sup : K' ⊔ Z₁ = M := by
        refine le_antisymm (sup_le hK'M hZM_le) ?_
        intro x hxM
        have hx_orig : (φ ⟨x, hxM⟩ : G) ∈ M := Subtype.coe_prop _
        have hmem : (φ ⟨x, hxM⟩ : G) ∈ K ⊔ Z₁ := hKsup ▸ hx_orig
        have hle_sup : K ⊔ Z₁ ≤
            { carrier := {y | ∃ a ∈ K, ∃ z ∈ Z₁, y = a * z}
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
          sup_le (fun a ha ↦ ⟨a, ha, 1, Z₁.one_mem, (mul_one a).symm⟩)
            (fun z hz ↦ ⟨1, K.one_mem, z, hz, (one_mul z).symm⟩)
        obtain ⟨a, haK, z, hzZ, heq⟩ := hle_sup hmem
        have hx_eq : (⟨x, hxM⟩ : ↥M) = φ (φ ⟨x, hxM⟩) := (hφ_inv ⟨x, hxM⟩).symm
        have hφ_z : φ ⟨z, hZM_le hzZ⟩ = ⟨z, hZM_le hzZ⟩ := by
          have h1 : ψ ⟨z, hZM_le hzZ⟩ = 1 := hψ_ker hzZ
          change (⟨z, hZM_le hzZ⟩ : ↥M) * η (ψ ⟨z, hZM_le hzZ⟩) = ⟨z, hZM_le hzZ⟩
          rw [h1, map_one, mul_one]
        have haM : a ∈ M := hKM haK
        have hφ_prod : φ (φ ⟨x, hxM⟩) = φ ⟨a, haM⟩ * ⟨z, hZM_le hzZ⟩ := by
          have heqM : φ ⟨x, hxM⟩ = ⟨a, haM⟩ * ⟨z, hZM_le hzZ⟩ := Subtype.ext heq
          rw [heqM, map_mul, hφ_z]
        have hx_val : x = (φ ⟨a, haM⟩ : G) * z := congrArg Subtype.val (hx_eq.trans hφ_prod)
        rw [hx_val]
        refine Subgroup.mul_mem _ (Subgroup.mem_sup_left ?_) (Subgroup.mem_sup_right hzZ)
        exact ⟨φ ⟨a, haM⟩, ⟨⟨a, haM⟩, haK, rfl⟩, rfl⟩
      have hK'inf : K' ⊓ Z₁ = I := by
        ext z
        simp only [Subgroup.mem_inf]
        constructor
        · rintro ⟨⟨⟨z', hz'M⟩, ⟨⟨a, haM⟩, haK, hφa⟩, hz'⟩, hzZ⟩
          dsimp only [Subgroup.coe_subtype] at hz'
          subst hz'
          have hφz : φ ⟨z', hz'M⟩ = ⟨z', hz'M⟩ := by
            change (⟨z', hz'M⟩ : ↥M) * η (ψ ⟨z', hz'M⟩) = ⟨z', hz'M⟩
            rw [hψ_ker hzZ, map_one, mul_one]
          have ha_eq : (⟨a, haM⟩ : ↥M) = ⟨z', hz'M⟩ := by
            have h1 := congrArg φ hφa
            rw [hφ_inv, hφz] at h1
            exact h1
          have haz : a = z' := congrArg Subtype.val ha_eq
          rw [← hKinf, Subgroup.mem_inf]
          exact ⟨haz ▸ haK, hzZ⟩
        · intro hzI
          have hzKI : z ∈ K ⊓ Z₁ := hKinf.symm ▸ hzI
          have hzK : z ∈ K := hzKI.1
          have hzZ : z ∈ Z₁ := hzKI.2
          refine ⟨⟨⟨z, hZM_le hzZ⟩, ⟨⟨z, hZM_le hzZ⟩, hzK, ?_⟩, rfl⟩, hzZ⟩
          change (⟨z, hZM_le hzZ⟩ : ↥M) * η (ψ ⟨z, hZM_le hzZ⟩) = ⟨z, hZM_le hzZ⟩
          rw [hψ_ker hzZ, map_one, mul_one]
      have hK'nZ : ¬ K' ≤ Z₁ := fun hle ↦ by
        have : K' ⊔ Z₁ = Z₁ := sup_eq_right.mpr hle
        rw [hK'sup] at this
        exact hZM_lt.ne this.symm
      have hZnK' : ¬ Z₁ ≤ K' := fun hle ↦ by
        have : K' ⊓ Z₁ = Z₁ := inf_eq_right.mpr hle
        rw [hK'inf] at this
        exact hIZ_lt.ne this
      ⟨⟨K', hK'ea, hK'card, hK'nZ, hZnK'⟩, Prod.ext hK'sup hK'inf⟩
  refine even_of_invol_fpf invFun (fun x ↦ ?_) (fun x hxeq ↦ ?_)
  · rcases x with ⟨⟨K, hKea, hKcard, hKnZ, hZnK⟩, hKf⟩
    refine Subtype.ext (Subtype.ext ?_)
    ext y
    have hKsup : K ⊔ Z₁ = M := congrArg Prod.fst hKf
    have hKM : K ≤ M := hKsup ▸ le_sup_left
    change y ∈ (((((K.subgroupOf M).map φ).map M.subtype).subgroupOf M).map φ).map M.subtype ↔
      y ∈ K
    constructor
    · rintro ⟨⟨y', hy'M⟩, ⟨⟨a, haM⟩, ha, hφa⟩, hy'⟩
      dsimp only [Subgroup.coe_subtype] at hy'
      subst hy'
      rw [SetLike.mem_coe, Subgroup.mem_subgroupOf] at ha
      obtain ⟨⟨b, hbM⟩, hb, hφb⟩ := ha
      obtain ⟨⟨c, hcM⟩, hcK, hφc⟩ := hb
      have h1 : φ ⟨c, hcM⟩ = ⟨b, hbM⟩ := Subtype.ext (congrArg Subtype.val hφc)
      have h2 : (⟨b, hbM⟩ : ↥M) = ⟨a, haM⟩ := Subtype.ext hφb
      have h3 : φ (φ ⟨c, hcM⟩) = ⟨y', hy'M⟩ := by
        rw [h1, h2]
        exact hφa
      rw [hφ_inv] at h3
      have hcy : c = y' := congrArg Subtype.val h3
      exact hcy ▸ hcK
    · intro hyK
      have hyM : y ∈ M := hKM hyK
      have hφyM : (φ ⟨y, hyM⟩ : G) ∈ M := Subtype.coe_prop _
      refine ⟨φ (φ ⟨y, hyM⟩), ⟨φ ⟨y, hyM⟩, ?_, rfl⟩, congrArg Subtype.val (hφ_inv ⟨y, hyM⟩)⟩
      rw [SetLike.mem_coe, Subgroup.mem_subgroupOf]
      exact ⟨φ ⟨y, hyM⟩, ⟨⟨y, hyM⟩, hyK, rfl⟩, rfl⟩
  · rcases x with ⟨⟨K, hKea, hKcard, hKnZ, hZnK⟩, hKf⟩
    have hKsup : K ⊔ Z₁ = M := congrArg Prod.fst hKf
    have hKinf : K ⊓ Z₁ = I := congrArg Prod.snd hKf
    have hKM : K ≤ M := hKsup ▸ le_sup_left
    have hex : ∃ (a : G) (ha : a ∈ K), ψ ⟨a, hKM ha⟩ ≠ 1 := by
      by_contra h
      push Not at h
      have hMker : (⊤ : Subgroup ↥M) ≤ ψ.ker := by
        have hsup_sub : (K.subgroupOf M) ⊔ (Z₁.subgroupOf M) = ⊤ := by
          apply Subgroup.map_injective M.subtype_injective
          rw [Subgroup.map_sup, map_subgroupOf_eq_self hKM,
            map_subgroupOf_eq_self hZM_le, Subgroup.map_top, Subgroup.range_subtype, hKsup]
        rw [← hsup_sub]
        refine sup_le ?_ hψ_ker
        intro ⟨a, haM⟩ haK
        exact h a haK
      apply hψ_ne
      ext m
      exact hMker trivial
    obtain ⟨a, haK, haψ⟩ := hex
    have haM : a ∈ M := hKM haK
    have hmem_inv : (φ ⟨a, haM⟩ : G) ∈ (invFun ⟨⟨K, hKea, hKcard, hKnZ, hZnK⟩, hKf⟩).1.1 := by
      change (φ ⟨a, haM⟩ : G) ∈ ((K.subgroupOf M).map φ).map M.subtype
      exact ⟨φ ⟨a, haM⟩, ⟨⟨a, haM⟩, haK, rfl⟩, rfl⟩
    have heq_sub : (invFun ⟨⟨K, hKea, hKcard, hKnZ, hZnK⟩, hKf⟩).1.1 = K :=
      congrArg (fun x : {K : S // f K = (M, I)} ↦ x.1.1) hxeq
    have hmem_K : (φ ⟨a, haM⟩ : G) ∈ K := by
      rw [← heq_sub]
      exact hmem_inv
    have hval : (φ ⟨a, haM⟩ : G) = a * z₀ := by
      change a * (η (ψ ⟨a, haM⟩) : G) = a * z₀
      simp [η, haψ, z₀M]
    rw [hval] at hmem_K
    have hz₀K : z₀ ∈ K := by
      have := K.mul_mem (K.inv_mem haK) hmem_K
      simpa using this
    have hz₀I : z₀ ∈ I := by rw [← hKinf]; exact ⟨hz₀K, hz₀Z⟩
    exact hz₀nI hz₀I

/-- If a finite `2`-group `G` contains a central elementary abelian `2`-subgroup `Z₁ ≤ Z(G)` of
order at least `2 ^ k`, then the number of elementary abelian subgroups of order `2 ^ k` in `G` is
odd (`≡ 1 [MOD 2]`). -/
theorem elemAbelian_two_card_modEq_one_of_central_le {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup 2 G) {k : ℕ} {Z₁ : Subgroup G} (hZC : Z₁ ≤ Subgroup.center G)
    (hZea : Z₁.IsElemAbelian 2) (hZcard : 2 ^ k ≤ Nat.card ↥Z₁) :
    Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k} ≡ 1 [MOD 2] := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let E := {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k}
  refine modEq_two_of_partition (fun K : E ↦ K.1 ≤ Z₁) ?_ ?_
  · let eIn : {K : E // K.1 ≤ Z₁} ≃ {H : Subgroup ↥Z₁ | Nat.card ↥H = 2 ^ k} :=
      { toFun := fun ⟨⟨K, _, hKcard⟩, hKZ⟩ ↦
          ⟨K.subgroupOf Z₁, by
            change Nat.card ↥(K.subgroupOf Z₁) = 2 ^ k
            rw [natCard_subgroupOf_eq hKZ, hKcard]⟩
        invFun := fun ⟨H, hHcard⟩ ↦
          ⟨⟨H.map Z₁.subtype, hZea.mono (by
              rintro _ ⟨x, _, rfl⟩; exact x.2),
            by rw [natCard_map_subtype, hHcard]⟩,
            by rintro _ ⟨x, _, rfl⟩; exact x.2⟩
        left_inv := fun ⟨⟨K, _, _⟩, hKZ⟩ ↦
          Subtype.ext (Subtype.ext (map_subgroupOf_eq_self hKZ))
        right_inv := fun ⟨H, _⟩ ↦
          Subtype.ext (by
            ext x
            simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype]
            exact ⟨fun ⟨x', hx', heq⟩ ↦ Subtype.ext heq ▸ hx', fun hx ↦ ⟨x, hx, rfl⟩⟩) }
    rw [Nat.card_congr eIn]
    exact IsPGroup.card_subgroups_card_eq_pow_modEq_one (hG.to_subgroup Z₁) hZcard
  · let S := {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k ∧ ¬ K ≤ Z₁ ∧ ¬ Z₁ ≤ K}
    let eOut : {K : E // ¬ K.1 ≤ Z₁} ≃ S :=
      { toFun := fun ⟨⟨K, hKea, hKcard⟩, hKnZ⟩ ↦
          ⟨K, hKea, hKcard, hKnZ, fun hZK ↦ by
            by_cases hlt : Z₁ < K
            · have hltCard := natCard_lt_of_lt hlt
              omega
            · exact hKnZ ((lt_or_eq_of_le hZK).resolve_left hlt).symm.le⟩
        invFun := fun ⟨K, hKea, hKcard, hKnZ, _⟩ ↦ ⟨⟨K, hKea, hKcard⟩, hKnZ⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eOut]
    exact elemAbelian_two_card_disjoint_both_even hG k hZC hZea

/-! ### Result 2: High-Rank Normal Elementary Abelian `2`-Subgroup -/

/-- If a finite `2`-group `G` contains a normal elementary abelian `2`-subgroup `V ◁ G` of order
`2 ^ m` satisfying `(k - d + 3) * d < 2 * m` for all `d < k` (in particular whenever
`(k + 3) ^ 2 < 8 * m` or `(k + 1) ^ 2 < 4 * m`), then the number of elementary abelian subgroups of
order `2 ^ k` in `G` is odd (`≡ 1 [MOD 2]`). -/
theorem elemAbelian_two_card_modEq_one_of_normal_rank_gt_sharp {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup 2 G) {k m : ℕ} {V : Subgroup G} (hVnorm : V.Normal)
    (hVea : V.IsElemAbelian 2) (hVcard : Nat.card ↥V = 2 ^ m)
    (hbound : ∀ d < k, (k - d + 3) * d < 2 * m) :
    Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k} ≡ 1 [MOD 2] := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hk_le_m : k ≤ m := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · omega
    · have hk1 := hbound (k - 1) (by omega)
      have heq : k - (k - 1) + 3 = 4 := by omega
      rw [heq] at hk1
      omega
  have hVk : 2 ^ k ≤ Nat.card ↥V := by
    rw [hVcard]
    exact Nat.pow_le_pow_right (by decide) hk_le_m
  let E := {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k}
  refine modEq_two_of_partition (fun K : E ↦ K.1 ≤ V) ?_ ?_
  · let eIn : {K : E // K.1 ≤ V} ≃ {H : Subgroup ↥V | Nat.card ↥H = 2 ^ k} :=
      { toFun := fun ⟨⟨K, _, hKcard⟩, hKV⟩ ↦
          ⟨K.subgroupOf V, by
            change Nat.card ↥(K.subgroupOf V) = 2 ^ k
            rw [natCard_subgroupOf_eq hKV, hKcard]⟩
        invFun := fun ⟨H, hHcard⟩ ↦
          ⟨⟨H.map V.subtype, hVea.mono (by rintro _ ⟨x, _, rfl⟩; exact x.2),
            by rw [natCard_map_subtype, hHcard]⟩,
            by rintro _ ⟨x, _, rfl⟩; exact x.2⟩
        left_inv := fun ⟨⟨K, _, _⟩, hKV⟩ ↦
          Subtype.ext (Subtype.ext (map_subgroupOf_eq_self hKV))
        right_inv := fun ⟨H, _⟩ ↦
          Subtype.ext (by
            ext x
            simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype]
            exact ⟨fun ⟨x', hx', heq⟩ ↦ Subtype.ext heq ▸ hx', fun hx ↦ ⟨x, hx, rfl⟩⟩) }
    rw [Nat.card_congr eIn]
    exact IsPGroup.card_subgroups_card_eq_pow_modEq_one (hG.to_subgroup V) hVk
  · let f : {K : E // ¬ K.1 ≤ V} → Subgroup G × Subgroup (G ⧸ V) :=
      fun K ↦ (K.1.1 ⊓ V, K.1.1.map (QuotientGroup.mk' V))
    refine even_of_fiber_dvd f fun ⟨I, Q⟩ ↦ ?_
    by_cases hne : Nonempty {K : {K : E // ¬ K.1 ≤ V} // f K = (I, Q)}
    swap
    · rw [Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp hne))]
      exact dvd_zero 2
    obtain ⟨⟨⟨K₁, hK₁ea, hK₁card⟩, hK₁nV⟩, hK₁f⟩ := hne
    have hI_eq : K₁ ⊓ V = I := congrArg Prod.fst hK₁f
    have hQ_eq : K₁.map (QuotientGroup.mk' V) = Q := congrArg Prod.snd hK₁f
    have hIV : I ≤ V := hI_eq ▸ inf_le_right
    have hIK₁ : I ≤ K₁ := hI_eq ▸ inf_le_left
    have hIea : I.IsElemAbelian 2 := hVea.mono hIV
    have hVcomm : ∀ {u v : G}, u ∈ V → v ∈ V → u * v = v * u := fun {u v} hu hv ↦
      congrArg Subtype.val (hVea.1.is_comm.comm ⟨u, hu⟩ ⟨v, hv⟩)
    have hQ_ne_bot : Q ≠ ⊥ := fun hbot ↦ by
      apply hK₁nV
      intro x hxK₁
      have hmk : QuotientGroup.mk' V x ∈ Q := hQ_eq ▸ ⟨x, hxK₁, rfl⟩
      rw [hbot, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmk
      exact hmk
    have hQ_p : IsPGroup 2 ↥Q := (hG.to_quotient V).to_subgroup Q
    have hQ_ea : Q.IsElemAbelian 2 := hQ_eq ▸ hK₁ea.map (QuotientGroup.mk' V)
    have hQ_nt : Nontrivial ↥Q := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      apply hQ_ne_bot
      rw [eq_bot_iff]
      intro q hq
      exact congrArg Subtype.val (Subsingleton.elim (⟨q, hq⟩ : ↥Q) 1)
    obtain ⟨d, hd⟩ := IsPGroup.iff_card.mp (hG.to_subgroup I)
    obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp hQ_p
    have hj_pos : 1 ≤ j := by
      by_contra hj0
      have hj0' : j = 0 := by omega
      rw [hj0', pow_zero] at hj
      let _ : Fintype ↥Q := Fintype.ofFinite ↥Q
      rw [Nat.card_eq_fintype_card] at hj
      have : Subsingleton ↥Q := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact false_of_nontrivial_of_subsingleton ↥Q
    have hkj : k = j + d := by
      let π₁ : ↥K₁ →* ↥Q :=
        { toFun := fun x ↦ ⟨QuotientGroup.mk' V x.1, hQ_eq ▸ ⟨x.1, x.2, rfl⟩⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.1 y.1) }
      have hπ₁_surj : Function.Surjective π₁ := by
        rintro ⟨q, hq⟩
        rw [← hQ_eq, Subgroup.mem_map] at hq
        obtain ⟨x, hxK₁, rfl⟩ := hq
        exact ⟨⟨x, hxK₁⟩, rfl⟩
      have hπ₁_ker : π₁.ker = I.subgroupOf K₁ := by
        ext ⟨x, hxK₁⟩
        simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff,
          OneMemClass.coe_one, QuotientGroup.mk'_apply, π₁]
        rw [← hI_eq, Subgroup.mem_inf]
        exact ⟨fun h ↦ ⟨hxK₁, (QuotientGroup.eq_one_iff x).mp h⟩,
          fun h ↦ (QuotientGroup.eq_one_iff x).mpr h.2⟩
      have heq_quot : Nat.card (↥K₁ ⧸ π₁.ker) = Nat.card ↥Q :=
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π₁ hπ₁_surj).toEquiv
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup π₁.ker
      rw [heq_quot, hπ₁_ker, natCard_subgroupOf_eq hIK₁, hK₁card, hd, hj, ← pow_add] at hmul
      exact Nat.pow_right_injective (by decide) hmul
    by_cases hnoncomm : ∃ v ∈ V, ∃ x ∈ K₁, v * x * v⁻¹ * x⁻¹ ∉ I
    · -- Case 2a: `V` acts by conjugation on the fiber without fixed points.
      let F := {K : {K : E // ¬ K.1 ≤ V} // f K = (I, Q)}
      have hconj_mem : ∀ (v : ↥V) (K : {K : E // ¬ K.1 ≤ V}), f K = (I, Q) →
          f ⟨⟨K.1.1.map (MulAut.conj v.1).toMonoidHom,
            K.1.2.1.map (MulAut.conj v.1).toMonoidHom, by
              rw [(Nat.card_congr
                (Subgroup.equivMapOfInjective _ _ (MulAut.conj v.1).injective).toEquiv).symm]
              exact K.1.2.2⟩,
            fun hle ↦ by
              apply K.2
              intro x hx
              have hx' : v.1 * x * v.1⁻¹ ∈ K.1.1.map (MulAut.conj v.1).toMonoidHom :=
                ⟨x, hx, rfl⟩
              have hvx : v.1 * x * v.1⁻¹ ∈ V := hle hx'
              have := V.mul_mem (V.mul_mem (V.inv_mem v.2) hvx) v.2
              simpa [mul_assoc] using this⟩ = (I, Q) := by
        rintro ⟨v, hvV⟩ ⟨⟨K, hKea, hKcard⟩, hKnV⟩ hKf
        have hKI : K ⊓ V = I := congrArg Prod.fst hKf
        have hKQ : K.map (QuotientGroup.mk' V) = Q := congrArg Prod.snd hKf
        refine Prod.ext ?_ ?_
        · ext x
          rw [← hKI]
          simp only [Subgroup.mem_inf]
          constructor
          · rintro ⟨⟨y, hyK, hy⟩, hvyV⟩
            simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hy
            subst hy
            have hyV : y ∈ V := by
              have := V.mul_mem (V.mul_mem (V.inv_mem hvV) hvyV) hvV
              simpa [mul_assoc] using this
            rw [hVcomm hvV hyV]
            simpa [mul_assoc] using ⟨hyK, hyV⟩
          · rintro ⟨hxK, hxV⟩
            refine ⟨⟨x, hxK, ?_⟩, hxV⟩
            simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
            rw [hVcomm hvV hxV]
            group
        · ext q
          rw [← hKQ]
          constructor
          · rintro ⟨_, ⟨y, hyK, hy⟩, rfl⟩
            simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hy
            subst hy
            refine ⟨y, hyK, ?_⟩
            rw [map_mul, map_mul, map_inv]
            have hv1 : QuotientGroup.mk' V v = 1 :=
              (QuotientGroup.eq_one_iff v).mpr hvV
            simp [hv1]
          · rintro ⟨y, hyK, rfl⟩
            refine ⟨v * y * v⁻¹, ⟨y, hyK, rfl⟩, ?_⟩
            rw [map_mul, map_mul, map_inv]
            have hv1 : QuotientGroup.mk' V v = 1 :=
              (QuotientGroup.eq_one_iff v).mpr hvV
            simp [hv1]
      let : MulAction ↥V F :=
        { smul := fun v K ↦ ⟨_, hconj_mem v K.1 K.2⟩
          one_smul := fun K ↦ Subtype.ext (Subtype.ext (Subtype.ext (by
            change K.1.1.1.map (MulAut.conj (1 : G)).toMonoidHom = K.1.1.1
            rw [map_one]
            exact Subgroup.map_id _)))
          mul_smul := fun v₁ v₂ K ↦ Subtype.ext (Subtype.ext (Subtype.ext (by
            change K.1.1.1.map (MulAut.conj (v₁.1 * v₂.1)).toMonoidHom =
              (K.1.1.1.map (MulAut.conj v₂.1).toMonoidHom).map (MulAut.conj v₁.1).toMonoidHom
            rw [map_mul, Subgroup.map_map]
            rfl))) }
      have hmod := (hG.to_subgroup V).card_modEq_card_fixedPoints (α := F)
      have hempty : IsEmpty (MulAction.fixedPoints ↥V F) := by
        refine ⟨fun ⟨⟨⟨⟨K, hKea, hKcard⟩, hKnV⟩, hKf⟩, hfix⟩ ↦ ?_⟩
        obtain ⟨v, hvV, x₁, hx₁K₁, hcomm_nI⟩ := hnoncomm
        have hKI : K ⊓ V = I := congrArg Prod.fst hKf
        have hKQ : K.map (QuotientGroup.mk' V) = Q := congrArg Prod.snd hKf
        have hmk : QuotientGroup.mk' V x₁ ∈ K.map (QuotientGroup.mk' V) := by
          rw [hKQ, ← hQ_eq]
          exact ⟨x₁, hx₁K₁, rfl⟩
        obtain ⟨x, hxK, hmk_eq⟩ := hmk
        have hxV : x⁻¹ * x₁ ∈ V := by
          have hq_eq' : (x : G ⧸ V) = (x₁ : G ⧸ V) := hmk_eq
          rw [← QuotientGroup.eq_one_iff]
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hq_eq', inv_mul_cancel]
        set u : G := x⁻¹ * x₁
        have hx₁_eq : x₁ = x * u := by simp [u]
        have hfixv : ((⟨v, hvV⟩ : ↥V) • (⟨⟨⟨K, hKea, hKcard⟩, hKnV⟩, hKf⟩ : F)).1.1.1 = K :=
          congrArg (fun z : F ↦ z.1.1.1) (hfix ⟨v, hvV⟩)
        have hvx_in : v * x * v⁻¹ ∈ K := by
          rw [← hfixv]
          exact ⟨x, hxK, rfl⟩
        have hcomm_in_K : v * x * v⁻¹ * x⁻¹ ∈ K := K.mul_mem hvx_in (K.inv_mem hxK)
        have hcomm_in_V : v * x * v⁻¹ * x⁻¹ ∈ V := by
          have : v * (x * v⁻¹ * x⁻¹) ∈ V := V.mul_mem hvV (hVnorm.conj_mem v⁻¹ (V.inv_mem hvV) x)
          simpa [mul_assoc] using this
        have hcomm_eq : v * x₁ * v⁻¹ * x₁⁻¹ = v * x * v⁻¹ * x⁻¹ := by
          rw [hx₁_eq]
          have huv : u * v⁻¹ = v⁻¹ * u := hVcomm hxV (V.inv_mem hvV)
          calc v * (x * u) * v⁻¹ * (x * u)⁻¹
              = v * x * (u * v⁻¹) * u⁻¹ * x⁻¹ := by group
            _ = v * x * (v⁻¹ * u) * u⁻¹ * x⁻¹ := by rw [huv]
            _ = v * x * v⁻¹ * x⁻¹ := by group
        apply hcomm_nI
        rw [hcomm_eq, ← hKI]
        exact ⟨hcomm_in_K, hcomm_in_V⟩
      rw [@Nat.card_of_isEmpty (MulAction.fixedPoints ↥V F) hempty] at hmod
      exact Nat.modEq_zero_iff_dvd.mp hmod
    · -- Case 2b: `[V, K₁] ≤ I`; biject the fiber with `ker L` for
      -- `L : (V / I)^j → I^j × I^{j choose 2}`.
      push Not at hnoncomm
      let _ : CommGroup ↥I := hIea.commGroup
      have hcomm_in_I : ∀ x ∈ K₁, ∀ v ∈ V, x * v * x⁻¹ * v⁻¹ ∈ I := fun x hx v hv ↦ by
        have h1 : v * x * v⁻¹ * x⁻¹ ∈ I := hnoncomm v hv x hx
        have hinv : (v * x * v⁻¹ * x⁻¹)⁻¹ ∈ I := I.inv_mem h1
        simpa [mul_assoc] using hinv
      let eQ : ↥Q ≃* Multiplicative (Fin j → ZMod 2) :=
        have hQfratt : frattini ↥Q = ⊥ := (hQ_p.frattini_eq_bot_iff).mpr
          ⟨hQ_ea.1, fun q ↦ Subtype.ext (hQ_ea.2 q.1 q.2)⟩
        have hQrank : Group.rank ↥Q = j := by
          have h1 := hQ_p.natCard_quotient_frattini_eq_pow_rank
          have hq : Nat.card (↥Q ⧸ frattini ↥Q) = Nat.card ↥Q := by
            rw [hQfratt]; exact Nat.card_congr QuotientGroup.quotientBot.toEquiv
          rw [hq, hj] at h1
          exact (Nat.pow_right_injective (by decide) h1).symm
        let e₁ := Classical.choice hQ_p.nonempty_quotient_frattini_mulEquiv
        let e₀ : ↥Q ⧸ frattini ↥Q ≃* ↥Q :=
          (QuotientGroup.quotientMulEquivOfEq hQfratt).trans QuotientGroup.quotientBot
        e₀.symm.trans (hQrank ▸ e₁)
      have hx_gen : ∀ i : Fin j, ∃ x ∈ K₁,
          QuotientGroup.mk' V x = (eQ.symm (Multiplicative.ofAdd (Pi.single i (1 : ZMod 2)))).1 :=
        fun i ↦ by
          have hmem : (eQ.symm (Multiplicative.ofAdd (Pi.single i (1 : ZMod 2)))).1 ∈
              K₁.map (QuotientGroup.mk' V) := by
            rw [hQ_eq]
            exact Subtype.coe_prop _
          exact hmem
      choose xgen hxgen_mem hxgen_mk using hx_gen
      have hI_sq : ∀ z : ↥I, z.1 ^ 2 = 1 := fun z ↦ hIea.2 z.1 z.2
      have hI_inv_eq : ∀ z : ↥I, z⁻¹ = z := fun z ↦
        inv_eq_of_mul_eq_one_left (Subtype.ext (by simpa [sq] using hI_sq z))
      have hI_comm_V : ∀ z ∈ I, ∀ v ∈ V, z * v = v * z := fun z hz v hv ↦
        hVcomm (hIV hz) hv
      have hI_comm_K₁ : ∀ z ∈ I, ∀ x ∈ K₁, z * x = x * z := fun z hz x hx ↦
        congrArg Subtype.val (hK₁ea.1.is_comm.comm ⟨z, hIK₁ hz⟩ ⟨x, hx⟩)
      have hx_sq : ∀ i : Fin j, xgen i ^ 2 = 1 := fun i ↦ hK₁ea.2 _ (hxgen_mem i)
      have hx_comm : ∀ i₁ i₂ : Fin j, xgen i₁ * xgen i₂ = xgen i₂ * xgen i₁ := fun i₁ i₂ ↦
        congrArg Subtype.val (hK₁ea.1.is_comm.comm ⟨xgen i₁, hxgen_mem i₁⟩ ⟨xgen i₂, hxgen_mem i₂⟩)
      let _ : IsMulCommutative ↥V := hVea.1
      have hIV_norm : (I.subgroupOf V).Normal :=
        ⟨fun n hn g ↦ by
          change (g * n * g⁻¹).1 ∈ I
          rw [Subgroup.mem_subgroupOf] at hn
          have hgn : g.1 * n.1 = n.1 * g.1 := hVcomm g.2 (hIV hn)
          simpa [hgn] using hn⟩
      let qV := ↥V ⧸ I.subgroupOf V
      let πV : ↥V →* qV := QuotientGroup.mk' (I.subgroupOf V)
      have hdm : d ≤ m := by
        have hle := Nat.card_le_card_of_injective (Subgroup.inclusion hIV)
          (Subgroup.inclusion_injective hIV)
        rw [hd, hVcard] at hle
        exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
      have hqV_card : Nat.card qV = 2 ^ (m - d) := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (I.subgroupOf V)
        rw [natCard_subgroupOf_eq hIV, hVcard, hd] at hmul
        have hpow : 2 ^ m = 2 ^ (m - d) * 2 ^ d := by
          rw [← pow_add, Nat.sub_add_cancel hdm]
        exact mul_right_cancel₀ (pow_ne_zero d (by decide)) (hmul.symm.trans hpow)
      let commHom : Fin j → (↥V →* ↥I) := fun i ↦
        { toFun := fun v ↦ ⟨xgen i * v.1 * (xgen i)⁻¹ * v.1⁻¹,
            hcomm_in_I (xgen i) (hxgen_mem i) v.1 v.2⟩
          map_one' := Subtype.ext (by simp)
          map_mul' := fun v₁ v₂ ↦ Subtype.ext (by
            have hc₂ : xgen i * v₂.1 * (xgen i)⁻¹ ∈ V := hVnorm.conj_mem v₂.1 v₂.2 (xgen i)
            have h2 : (xgen i * v₂.1 * (xgen i)⁻¹ * v₂.1⁻¹) * v₁.1⁻¹ =
                v₁.1⁻¹ * (xgen i * v₂.1 * (xgen i)⁻¹ * v₂.1⁻¹) :=
              hVcomm (V.mul_mem hc₂ (V.inv_mem v₂.2)) (V.inv_mem v₁.2)
            calc xgen i * (v₁.1 * v₂.1) * (xgen i)⁻¹ * (v₁.1 * v₂.1)⁻¹
                = (xgen i * v₁.1 * (xgen i)⁻¹) *
                    ((xgen i * v₂.1 * (xgen i)⁻¹ * v₂.1⁻¹) * v₁.1⁻¹) := by group
              _ = (xgen i * v₁.1 * (xgen i)⁻¹) *
                    (v₁.1⁻¹ * (xgen i * v₂.1 * (xgen i)⁻¹ * v₂.1⁻¹)) := by rw [h2]
              _ = (xgen i * v₁.1 * (xgen i)⁻¹ * v₁.1⁻¹) *
                    (xgen i * v₂.1 * (xgen i)⁻¹ * v₂.1⁻¹) := by group) }
      let cBar : Fin j → (qV →* ↥I) := fun i ↦
        QuotientGroup.lift (I.subgroupOf V) (commHom i) fun v hv ↦ by
          apply Subtype.ext
          change xgen i * v.1 * (xgen i)⁻¹ * v.1⁻¹ = 1
          rw [← hI_comm_K₁ v.1 hv (xgen i) (hxgen_mem i)]
          group
      have hcBar_mk : ∀ (i : Fin j) (v : ↥V), cBar i (πV v) = commHom i v := fun i v ↦ rfl
      let P := {p : Fin j × Fin j // p.1 < p.2}
      let L : (Fin j → qV) →* (Fin j → ↥I) × (P → ↥I) :=
        { toFun := fun w ↦
            (fun i ↦ cBar i (w i), fun p ↦ cBar p.1.1 (w p.1.2) * cBar p.1.2 (w p.1.1))
          map_one' := Prod.ext (funext fun i ↦ map_one (cBar i))
            (funext fun p ↦ by simp [map_one])
          map_mul' := fun w₁ w₂ ↦ Prod.ext
            (funext fun i ↦ map_mul (cBar i) (w₁ i) (w₂ i))
            (funext fun p ↦ by
              simp only [Pi.mul_apply, Prod.mk_mul_mk, map_mul]
              rw [mul_mul_mul_comm]) }
      have hP_card : 2 * Nat.card P = j * (j - 1) := by
        let eSplit : Fin j × Fin j ≃ (P ⊕ P) ⊕ Fin j :=
          { toFun := fun p ↦
              if h1 : p.1 < p.2 then Sum.inl (Sum.inl ⟨p, h1⟩)
              else if h2 : p.2 < p.1 then Sum.inl (Sum.inr ⟨(p.2, p.1), h2⟩)
              else Sum.inr p.1
            invFun := fun s ↦ match s with
              | Sum.inl (Sum.inl p) => p.1
              | Sum.inl (Sum.inr p) => (p.1.2, p.1.1)
              | Sum.inr i => (i, i)
            left_inv := fun ⟨a, b⟩ ↦ by
              by_cases h1 : a < b
              · simp [h1]
              · by_cases h2 : b < a
                · simp [h1, h2]
                · have hab : a = b := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
                  simp [hab]
            right_inv := fun s ↦ by
              rcases s with (⟨⟨a, b⟩, h1⟩ | ⟨⟨a, b⟩, h2⟩) | i
              · simp [h1]
              · have h1 : ¬ b < a := not_lt_of_gt h2
                simp [h1, h2]
              · simp }
        have hcs := Nat.card_congr eSplit
        simp only [Nat.card_prod, Nat.card_fin, Nat.card_sum] at hcs
        have hjj : j * j = j + j * (j - 1) := by
          calc j * j = j * (1 + (j - 1)) := by rw [Nat.add_sub_cancel' hj_pos]
            _ = j + j * (j - 1) := by ring
        omega
      have hLker_dvd : 2 ∣ Nat.card ↥L.ker := by
        have hbound_d := hbound d (by omega)
        have hkd_eq : k - d = j := by omega
        rw [hkd_eq] at hbound_d
        have hlt_exp : d * j + d * Nat.card P < (m - d) * j := by
          have h2 : 2 * (d * j + d * Nat.card P) = d * j * (j + 1) := by
            calc 2 * (d * j + d * Nat.card P) = 2 * d * j + d * (2 * Nat.card P) := by ring
              _ = 2 * d * j + d * (j * (j - 1)) := by rw [hP_card]
              _ = d * (2 * j + j * (j - 1)) := by ring
              _ = d * (j * (2 + (j - 1))) := by ring
              _ = d * (j * (j + 1)) := by rw [show 2 + (j - 1) = j + 1 by omega]
              _ = d * j * (j + 1) := by ring
          have h2m : (j + 1) * d < 2 * (m - d) := by
            zify [hdm] at hbound_d ⊢
            linarith
          have hlt2 : d * j * (j + 1) < 2 * ((m - d) * j) := by
            calc d * j * (j + 1) = ((j + 1) * d) * j := by ring
              _ < (2 * (m - d)) * j := Nat.mul_lt_mul_of_pos_right h2m (by omega)
              _ = 2 * ((m - d) * j) := by ring
          omega
        have hcod_card : Nat.card ((Fin j → ↥I) × (P → ↥I)) = 2 ^ (d * j + d * Nat.card P) := by
          rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, hd, ← pow_mul, ← pow_mul,
            ← pow_add]
        have hdom_card : Nat.card (Fin j → qV) = 2 ^ ((m - d) * j) := by
          rw [Nat.card_fun, Nat.card_fin, hqV_card, ← pow_mul]
        have hlt_card : Nat.card ((Fin j → ↥I) × (P → ↥I)) < Nat.card (Fin j → qV) := by
          rw [hcod_card, hdom_card]
          exact Nat.pow_lt_pow_right (by decide) hlt_exp
        have hrange_le : Nat.card ↥L.range ≤ Nat.card ((Fin j → ↥I) × (P → ↥I)) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
        have hquot_eq := Nat.card_congr (QuotientGroup.quotientKerEquivRange L).toEquiv
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup L.ker
        rw [hquot_eq] at hmul
        have hker_gt1 : 1 < Nat.card ↥L.ker := by nlinarith [Nat.card_pos (α := ↥L.range)]
        have hdom_p : IsPGroup 2 (Fin j → qV) := IsPGroup.of_card hdom_card
        rcases IsPGroup.iff_card.mp (hdom_p.to_subgroup L.ker) with ⟨t, ht⟩
        have ht_pos : 1 ≤ t := by
          by_contra ht0
          have ht0' : t = 0 := by omega
          rw [ht0', pow_zero] at ht
          omega
        rw [ht, ← Nat.add_sub_cancel' ht_pos, pow_add, pow_one]
        exact dvd_mul_right 2 _
      -- Helpers for `List.finRange j` products of commuting involutions.
      let vlist : (Fin j → G) → (Fin j → ZMod 2) → G := fun u c ↦
        ((List.finRange j).map fun i ↦ u i ^ (c i).val).prod
      have hvlist_mul_aux : ∀ (u : Fin j → G), (∀ i, u i ^ 2 = 1) →
          (∀ i₁ i₂, u i₁ * u i₂ = u i₂ * u i₁) → ∀ (l : List (Fin j)) (c₁ c₂ : Fin j → ZMod 2),
          (l.map fun i ↦ u i ^ (c₁ i).val).prod * (l.map fun i ↦ u i ^ (c₂ i).val).prod =
            (l.map fun i ↦ u i ^ ((c₁ i + c₂ i : ZMod 2).val)).prod := by
        intro u husq hucomm l
        induction l with
        | nil => intro c₁ c₂; simp
        | cons a t ih =>
          intro c₁ c₂
          simp only [List.map_cons, List.prod_cons]
          have hcomm_t : ∀ (x : G) (l' : List (Fin j)), (∀ i ∈ l', x * u i = u i * x) →
              x * (l'.map fun i ↦ u i ^ (c₂ i).val).prod =
                (l'.map fun i ↦ u i ^ (c₂ i).val).prod * x := by
            intro x l' hx
            induction l' with
            | nil => simp
            | cons b t' ih' =>
              simp only [List.map_cons, List.prod_cons]
              have hxb : x * u b ^ (c₂ b).val = u b ^ (c₂ b).val * x :=
                Commute.pow_right (hx b List.mem_cons_self) _
              rw [← mul_assoc, hxb, mul_assoc, ih' (fun i hi ↦ hx i (List.mem_cons_of_mem b hi)),
                ← mul_assoc]
          have hcomm_p : (t.map fun i ↦ u i ^ (c₁ i).val).prod * u a ^ (c₂ a).val =
              u a ^ (c₂ a).val * (t.map fun i ↦ u i ^ (c₁ i).val).prod := by
            symm
            have : ∀ l' : List (Fin j),
                u a ^ (c₂ a).val * (l'.map fun i ↦ u i ^ (c₁ i).val).prod =
                  (l'.map fun i ↦ u i ^ (c₁ i).val).prod * u a ^ (c₂ a).val := by
              intro l'
              induction l' with
              | nil => simp
              | cons b t' ih' =>
                simp only [List.map_cons, List.prod_cons]
                have hab : u a ^ (c₂ a).val * u b ^ (c₁ b).val =
                    u b ^ (c₁ b).val * u a ^ (c₂ a).val :=
                  Commute.pow_pow (hucomm a b) _ _
                rw [← mul_assoc, hab, mul_assoc, ih', ← mul_assoc]
            exact this t
          have hpow_a : u a ^ (c₁ a).val * u a ^ (c₂ a).val =
              u a ^ ((c₁ a + c₂ a : ZMod 2).val) := by
            rw [← pow_add]
            have ha1 : (c₁ a).val < 2 := ZMod.val_lt (c₁ a)
            have ha2 : (c₂ a).val < 2 := ZMod.val_lt (c₂ a)
            have hval : ((c₁ a + c₂ a : ZMod 2).val) = ((c₁ a).val + (c₂ a).val) % 2 :=
              ZMod.val_add (c₁ a) (c₂ a)
            rw [hval]
            rcases Nat.lt_or_ge ((c₁ a).val + (c₂ a).val) 2 with hlt | hge
            · rw [Nat.mod_eq_of_lt hlt]
            · have hsum : (c₁ a).val + (c₂ a).val = 2 := by omega
              rw [hsum, Nat.mod_self, pow_zero, husq a]
          calc (u a ^ (c₁ a).val * (t.map fun i ↦ u i ^ (c₁ i).val).prod) *
                (u a ^ (c₂ a).val * (t.map fun i ↦ u i ^ (c₂ i).val).prod)
              = u a ^ (c₁ a).val * ((t.map fun i ↦ u i ^ (c₁ i).val).prod * u a ^ (c₂ a).val) *
                  (t.map fun i ↦ u i ^ (c₂ i).val).prod := by group
            _ = u a ^ (c₁ a).val * (u a ^ (c₂ a).val * (t.map fun i ↦ u i ^ (c₁ i).val).prod) *
                  (t.map fun i ↦ u i ^ (c₂ i).val).prod := by rw [hcomm_p]
            _ = (u a ^ (c₁ a).val * u a ^ (c₂ a).val) *
                  ((t.map fun i ↦ u i ^ (c₁ i).val).prod *
                    (t.map fun i ↦ u i ^ (c₂ i).val).prod) := by group
            _ = u a ^ ((c₁ a + c₂ a : ZMod 2).val) *
                  (t.map fun i ↦ u i ^ ((c₁ i + c₂ i : ZMod 2).val)).prod := by
                rw [hpow_a, ih c₁ c₂]
      have hvlist_mul : ∀ (u : Fin j → G), (∀ i, u i ^ 2 = 1) →
          (∀ i₁ i₂, u i₁ * u i₂ = u i₂ * u i₁) → ∀ c₁ c₂ : Fin j → ZMod 2,
          vlist u c₁ * vlist u c₂ = vlist u (c₁ + c₂) :=
        fun u h1 h2 c₁ c₂ ↦ hvlist_mul_aux u h1 h2 (List.finRange j) c₁ c₂
      have hvlist_zero : ∀ u : Fin j → G, vlist u 0 = 1 := fun u ↦ by
        change ((List.finRange j).map fun i ↦ u i ^ ((0 : ZMod 2).val)).prod = 1
        have : ∀ l : List (Fin j), (l.map fun i ↦ u i ^ (0 : ZMod 2).val).prod = 1 := by
          intro l
          induction l with
          | nil => simp
          | cons a t ih => simp
        exact this (List.finRange j)
      have hvlist_comm_elem : ∀ (u : Fin j → G) (z : G), (∀ i, u i * z = z * u i) →
          ∀ c : Fin j → ZMod 2, vlist u c * z = z * vlist u c := by
        intro u z huz c
        change ((List.finRange j).map fun i ↦ u i ^ (c i).val).prod * z =
          z * ((List.finRange j).map fun i ↦ u i ^ (c i).val).prod
        have : ∀ l : List (Fin j),
            (l.map fun i ↦ u i ^ (c i).val).prod * z =
              z * (l.map fun i ↦ u i ^ (c i).val).prod := by
          intro l
          induction l with
          | nil => simp
          | cons a t ih =>
            simp only [List.map_cons, List.prod_cons]
            have haz : u a ^ (c a).val * z = z * u a ^ (c a).val :=
              Commute.pow_left (huz a) _
            rw [mul_assoc, ih, ← mul_assoc, haz, mul_assoc]
        exact this (List.finRange j)
      have hvlist_single : ∀ (u : Fin j → G) (i : Fin j),
          vlist u (Pi.single i (1 : ZMod 2)) = u i := fun u i ↦ by
        change ((List.finRange j).map fun l ↦
          u l ^ ((Pi.single i (1 : ZMod 2) : Fin j → ZMod 2) l).val).prod = u i
        have hlem : ∀ (l : List (Fin j)), l.Nodup →
            (l.map fun a ↦
              u a ^ ((Pi.single i (1 : ZMod 2) : Fin j → ZMod 2) a).val).prod =
              if i ∈ l then u i else 1 := by
          intro l hl
          induction l with
          | nil => simp
          | cons a t ih =>
            rw [List.nodup_cons] at hl
            simp only [List.map_cons, List.prod_cons, List.mem_cons]
            rw [ih hl.2]
            by_cases hia : i = a
            · subst hia
              simp [hl.1, ZMod.val_one]
            · have hpi : (Pi.single i (1 : ZMod 2) : Fin j → ZMod 2) a = 0 :=
                Pi.single_eq_of_ne (Ne.symm hia) _
              simp [hia]
        simpa using hlem (List.finRange j) (List.nodup_finRange j)
      have hcoe_list_prod : ∀ l : List ↥Q, (l.prod : G ⧸ V) = (l.map Subtype.val).prod := fun l ↦ by
        induction l with
        | nil => rfl
        | cons a t ih => rw [List.prod_cons, Subgroup.coe_mul, ih, List.map_cons, List.prod_cons]
      have hmk_vlist : ∀ (u : Fin j → G),
          (∀ i, QuotientGroup.mk' V (u i) =
            (eQ.symm (Multiplicative.ofAdd (Pi.single i (1 : ZMod 2)))).1) →
          ∀ c : Fin j → ZMod 2,
          QuotientGroup.mk' V (vlist u c) = (eQ.symm (Multiplicative.ofAdd c)).1 := by
        intro u humk c
        have hc_list : ∀ i : Fin j,
            ((List.finRange j).map (fun l ↦
              if l = i then (c l).val • (1 : ZMod 2) else 0)).sum = (c i).val • (1 : ZMod 2) := by
          intro i
          have hsum : ((List.finRange j).map (fun l ↦
              if l = i then (c l).val • (1 : ZMod 2) else 0)).sum =
              ∑ l ∈ (List.finRange j).toFinset,
                if l = i then (c l).val • (1 : ZMod 2) else 0 := by
            rw [← List.sum_toFinset _ (List.nodup_finRange j)]
          rw [hsum, List.toFinset_finRange, Finset.sum_ite_eq']
          simp
        have hof_list : ∀ l : List (Fin j),
            Multiplicative.ofAdd ((l.map fun i : Fin j ↦
              (c i).val • Pi.single i (1 : ZMod 2)).sum) =
            (l.map fun i : Fin j ↦
              Multiplicative.ofAdd (Pi.single i (1 : ZMod 2)) ^ (c i).val).prod := fun l ↦ by
          induction l with
          | nil => simp
          | cons a t ih =>
            simp only [List.map_cons, List.sum_cons, List.prod_cons, ofAdd_add, ofAdd_nsmul, ih]
        have hsum_c : c = ((List.finRange j).map fun i : Fin j ↦
            (c i).val • Pi.single i (1 : ZMod 2)).sum := by
          ext l
          have hv_eq : ∀ L : List (Fin j),
              (L.map fun i : Fin j ↦
                (c i).val • (Pi.single i (1 : ZMod 2) : Fin j → ZMod 2)).sum l =
              (L.map fun i : Fin j ↦
                if i = l then (c i).val • (1 : ZMod 2) else 0).sum := by
            intro L
            induction L with
            | nil => simp
            | cons a t ih =>
              simp only [List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
              rw [ih]
              by_cases hal : l = a
              · simp [hal]
              · simp [hal, Ne.symm hal]
          rw [hv_eq (List.finRange j), hc_list l, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
        have hof : Multiplicative.ofAdd c =
            ((List.finRange j).map fun i : Fin j ↦
              Multiplicative.ofAdd (Pi.single i (1 : ZMod 2)) ^ (c i).val).prod := by
          conv_lhs => rw [hsum_c]
          exact hof_list (List.finRange j)
        have hq_prod : eQ.symm (Multiplicative.ofAdd c) =
            ((List.finRange j).map fun i : Fin j ↦
              eQ.symm (Multiplicative.ofAdd (Pi.single i (1 : ZMod 2))) ^ (c i).val).prod := by
          rw [hof, map_list_prod, List.map_map]
          congr 1
          exact List.map_congr_left fun i _ ↦ map_pow _ _ _
        change QuotientGroup.mk' V ((List.finRange j).map fun i ↦ u i ^ (c i).val).prod = _
        rw [map_list_prod, List.map_map]
        have hq1 : (eQ.symm (Multiplicative.ofAdd c)).1 =
            (((List.finRange j).map fun i : Fin j ↦
              eQ.symm (Multiplicative.ofAdd (Pi.single i (1 : ZMod 2))) ^ (c i).val).prod).1 :=
          congrArg Subtype.val hq_prod
        rw [hq1, hcoe_list_prod, List.map_map]
        congr 1
        refine List.map_congr_left fun i _ ↦ ?_
        simp only [Function.comp_apply, map_pow, Subgroup.coe_pow, humk i]
      have hpair_factor : ∀ (a b : Fin j) (va vb : ↥V),
          (xgen a * va.1) * (xgen b * vb.1) =
            (commHom b va).1 * (xgen a * xgen b * (va.1 * vb.1)) := by
        intro a b va vb
        have hc_eq : va.1 * xgen b * va.1⁻¹ * (xgen b)⁻¹ = (commHom b va).1 := by
          have := congrArg Subtype.val (hI_inv_eq (commHom b va))
          simpa [commHom, mul_inv_rev, mul_assoc] using this
        have hswap : va.1 * xgen b = (commHom b va).1 * (xgen b * va.1) := by
          rw [← hc_eq]; group
        have hcomm_z : xgen a * (commHom b va).1 = (commHom b va).1 * xgen a :=
          (hI_comm_K₁ (commHom b va).1 (commHom b va).2 (xgen a) (hxgen_mem a)).symm
        calc (xgen a * va.1) * (xgen b * vb.1)
            = xgen a * (va.1 * xgen b) * vb.1 := by group
          _ = xgen a * ((commHom b va).1 * (xgen b * va.1)) * vb.1 := by rw [hswap]
          _ = (xgen a * (commHom b va).1) * xgen b * va.1 * vb.1 := by group
          _ = ((commHom b va).1 * xgen a) * xgen b * va.1 * vb.1 := by rw [hcomm_z]
          _ = (commHom b va).1 * (xgen a * xgen b * (va.1 * vb.1)) := by group
      let F := {K : {K : E // ¬ K.1 ≤ V} // f K = (I, Q)}
      have htoKer : ∀ K : F, ∃ w : ↥L.ker,
          ∀ i : Fin j, ∃ v : ↥V, xgen i * v.1 ∈ K.1.1.1 ∧ πV v = w.1 i := by
        rintro ⟨⟨⟨K, hKea, hKcard⟩, hKnV⟩, hKf⟩
        have hKI : K ⊓ V = I := congrArg Prod.fst hKf
        have hKQ : K.map (QuotientGroup.mk' V) = Q := congrArg Prod.snd hKf
        have hex_v : ∀ i : Fin j, ∃ v : ↥V, xgen i * v.1 ∈ K := fun i ↦ by
          have hmem : QuotientGroup.mk' V (xgen i) ∈ K.map (QuotientGroup.mk' V) := by
            rw [hKQ, hxgen_mk i]
            exact Subtype.coe_prop _
          obtain ⟨y, hyK, hy_mk⟩ := hmem
          have hvV : (xgen i)⁻¹ * y ∈ V := by
            rw [← QuotientGroup.eq_one_iff]
            have hq : (xgen i : G ⧸ V) = (y : G ⧸ V) := hy_mk.symm
            rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hq, inv_mul_cancel]
          exact ⟨⟨(xgen i)⁻¹ * y, hvV⟩, by simpa using hyK⟩
        choose v hvK using hex_v
        let w : Fin j → qV := fun i ↦ πV (v i)
        have hw_mem : w ∈ L.ker := by
          rw [MonoidHom.mem_ker]
          refine Prod.ext (funext fun i ↦ ?_) (funext fun p ↦ ?_)
          · change cBar i (πV (v i)) = 1
            rw [hcBar_mk]
            apply Subtype.ext
            change xgen i * (v i).1 * (xgen i)⁻¹ * (v i).1⁻¹ = 1
            have hxi_inv : (xgen i)⁻¹ = xgen i :=
              inv_eq_of_mul_eq_one_left (by simpa [sq] using hx_sq i)
            have hvi_inv : (v i).1⁻¹ = (v i).1 :=
              inv_eq_of_mul_eq_one_left (by simpa [sq] using hVea.2 _ (v i).2)
            have hsq : (xgen i * (v i).1) ^ 2 = 1 := hKea.2 _ (hvK i)
            calc xgen i * (v i).1 * (xgen i)⁻¹ * (v i).1⁻¹
                = (xgen i * (v i).1) * (xgen i * (v i).1) := by
                  rw [hxi_inv, hvi_inv, mul_assoc]
              _ = (xgen i * (v i).1) ^ 2 := (sq _).symm
              _ = 1 := hsq
          · change cBar p.1.1 (πV (v p.1.2)) * cBar p.1.2 (πV (v p.1.1)) = 1
            rw [hcBar_mk, hcBar_mk]
            apply Subtype.ext
            set i₁ := p.1.1
            set i₂ := p.1.2
            have hcomm_y : (xgen i₁ * (v i₁).1) * (xgen i₂ * (v i₂).1) =
                (xgen i₂ * (v i₂).1) * (xgen i₁ * (v i₁).1) :=
              congrArg Subtype.val (hKea.1.is_comm.comm ⟨_, hvK i₁⟩ ⟨_, hvK i₂⟩)
            rw [hpair_factor i₁ i₂ (v i₁) (v i₂), hpair_factor i₂ i₁ (v i₂) (v i₁),
              hx_comm i₂ i₁, hVcomm (v i₂).2 (v i₁).2] at hcomm_y
            have hceI : commHom i₁ (v i₂) = commHom i₂ (v i₁) :=
              Subtype.ext (mul_right_cancel hcomm_y).symm
            change (commHom i₁ (v i₂) * commHom i₂ (v i₁)).1 = 1
            rw [hceI]
            simpa [← sq] using hI_sq (commHom i₂ (v i₁))
        exact ⟨⟨w, hw_mem⟩, fun i ↦ ⟨v i, hvK i, rfl⟩⟩
      let toKer : F → ↥L.ker := fun K ↦ Classical.choose (htoKer K)
      let vOf : ↥L.ker → Fin j → ↥V := fun w i ↦
        Classical.choose (QuotientGroup.mk_surjective (w.1 i))
      have hv_mk : ∀ (w : ↥L.ker) (i : Fin j), πV (vOf w i) = w.1 i := fun w i ↦
        Classical.choose_spec (QuotientGroup.mk_surjective (w.1 i))
      let uOf : ↥L.ker → Fin j → G := fun w i ↦ xgen i * (vOf w i).1
      have hmk_V : ∀ v : ↥V, QuotientGroup.mk' V v.1 = 1 := fun v ↦
        (QuotientGroup.eq_one_iff v.1).mpr v.2
      have hmk_I : ∀ z : ↥I, QuotientGroup.mk' V z.1 = 1 := fun z ↦
        hmk_V ⟨z.1, hIV z.2⟩
      have hu_sq : ∀ (w : ↥L.ker) (i : Fin j), uOf w i ^ 2 = 1 := fun w i ↦ by
        have hw1 := congrArg (fun p : (Fin j → ↥I) × (P → ↥I) ↦ (p.1 i).1)
          (MonoidHom.mem_ker.mp w.2)
        change (cBar i (w.1 i)).1 = 1 at hw1
        rw [← hv_mk w i, hcBar_mk] at hw1
        change xgen i * (vOf w i).1 * (xgen i)⁻¹ * (vOf w i).1⁻¹ = 1 at hw1
        have hxi : (xgen i)⁻¹ = xgen i :=
          inv_eq_of_mul_eq_one_left (by simpa [sq] using hx_sq i)
        have hvi : (vOf w i).1⁻¹ = (vOf w i).1 :=
          inv_eq_of_mul_eq_one_left (by simpa [sq] using hVea.2 _ (vOf w i).2)
        calc uOf w i ^ 2 = (xgen i * (vOf w i).1) * (xgen i * (vOf w i).1) := sq _
          _ = xgen i * (vOf w i).1 * (xgen i)⁻¹ * (vOf w i).1⁻¹ := by rw [hxi, hvi]; group
          _ = 1 := hw1
      have hu_comm : ∀ (w : ↥L.ker) (i₁ i₂ : Fin j), uOf w i₁ * uOf w i₂ = uOf w i₂ * uOf w i₁ :=
        fun w i₁ i₂ ↦ by
          have hpair : ∀ {a b : Fin j}, a < b → uOf w a * uOf w b = uOf w b * uOf w a :=
            fun {a b} hab ↦ by
              have hw2 := congrArg (fun p : (Fin j → ↥I) × (P → ↥I) ↦ (p.2 ⟨(a, b), hab⟩).1)
                (MonoidHom.mem_ker.mp w.2)
              change (cBar a (w.1 b) * cBar b (w.1 a)).1 = 1 at hw2
              rw [← hv_mk w b, ← hv_mk w a, hcBar_mk, hcBar_mk] at hw2
              have hceI : commHom a (vOf w b) = commHom b (vOf w a) := by
                rw [← hI_inv_eq (commHom b (vOf w a))]
                exact eq_inv_of_mul_eq_one_left (Subtype.ext hw2)
              change (xgen a * (vOf w a).1) * (xgen b * (vOf w b).1) =
                (xgen b * (vOf w b).1) * (xgen a * (vOf w a).1)
              rw [hpair_factor a b (vOf w a) (vOf w b), hpair_factor b a (vOf w b) (vOf w a),
                hx_comm b a, hVcomm (vOf w b).2 (vOf w a).2, hceI]
          rcases lt_trichotomy i₁ i₂ with h1 | rfl | h2
          · exact hpair h1
          · rfl
          · exact (hpair h2).symm
      have hu_comm_I : ∀ (w : ↥L.ker) (i : Fin j) (z : ↥I), uOf w i * z.1 = z.1 * uOf w i :=
        fun w i z ↦ by
          have h1 : xgen i * z.1 = z.1 * xgen i := (hI_comm_K₁ z.1 z.2 (xgen i) (hxgen_mem i)).symm
          have h2 : (vOf w i).1 * z.1 = z.1 * (vOf w i).1 :=
            (hI_comm_V z.1 z.2 (vOf w i).1 (vOf w i).2).symm
          calc (xgen i * (vOf w i).1) * z.1 = xgen i * ((vOf w i).1 * z.1) := by group
            _ = xgen i * (z.1 * (vOf w i).1) := by rw [h2]
            _ = (xgen i * z.1) * (vOf w i).1 := by group
            _ = (z.1 * xgen i) * (vOf w i).1 := by rw [h1]
            _ = z.1 * (xgen i * (vOf w i).1) := by group
      have humk : ∀ (w : ↥L.ker) (i : Fin j), QuotientGroup.mk' V (uOf w i) =
          (eQ.symm (Multiplicative.ofAdd (Pi.single i (1 : ZMod 2)))).1 := fun w i ↦ by
        change QuotientGroup.mk' V (xgen i * (vOf w i).1) = _
        rw [map_mul, hmk_V (vOf w i), mul_one, hxgen_mk i]
      let KOf : ↥L.ker → Subgroup G := fun w ↦
        { carrier := {g : G | ∃ (c : Fin j → ZMod 2) (z : ↥I), g = vlist (uOf w) c * z.1}
          one_mem' := ⟨0, 1, by rw [hvlist_zero, OneMemClass.coe_one, mul_one]⟩
          mul_mem' := by
            rintro _ _ ⟨c₁, z₁, rfl⟩ ⟨c₂, z₂, rfl⟩
            refine ⟨c₁ + c₂, z₁ * z₂, ?_⟩
            have hc : vlist (uOf w) c₂ * z₁.1 = z₁.1 * vlist (uOf w) c₂ :=
              hvlist_comm_elem (uOf w) z₁.1 (fun i ↦ hu_comm_I w i z₁) c₂
            calc (vlist (uOf w) c₁ * z₁.1) * (vlist (uOf w) c₂ * z₂.1)
                = vlist (uOf w) c₁ * (z₁.1 * vlist (uOf w) c₂) * z₂.1 := by group
              _ = vlist (uOf w) c₁ * (vlist (uOf w) c₂ * z₁.1) * z₂.1 := by rw [← hc]
              _ = (vlist (uOf w) c₁ * vlist (uOf w) c₂) * (z₁.1 * z₂.1) := by group
              _ = vlist (uOf w) (c₁ + c₂) * (z₁ * z₂).1 := by
                  rw [hvlist_mul (uOf w) (hu_sq w) (hu_comm w) c₁ c₂, Subgroup.coe_mul]
          inv_mem' := by
            rintro _ ⟨c, z, rfl⟩
            refine ⟨c, z⁻¹, ?_⟩
            have hsq : vlist (uOf w) c * vlist (uOf w) c = 1 := by
              rw [hvlist_mul (uOf w) (hu_sq w) (hu_comm w) c c]
              have hc2 : c + c = 0 := by ext i; exact CharTwo.add_self_eq_zero (c i)
              rw [hc2, hvlist_zero]
            have hinv_v : (vlist (uOf w) c)⁻¹ = vlist (uOf w) c := inv_eq_of_mul_eq_one_left hsq
            have hc : vlist (uOf w) c * (z⁻¹).1 = (z⁻¹).1 * vlist (uOf w) c :=
              hvlist_comm_elem (uOf w) (z⁻¹).1 (fun i ↦ hu_comm_I w i z⁻¹) c
            calc (vlist (uOf w) c * z.1)⁻¹ = (z⁻¹).1 * (vlist (uOf w) c)⁻¹ := mul_inv_rev _ _
              _ = (z⁻¹).1 * vlist (uOf w) c := by rw [hinv_v]
              _ = vlist (uOf w) c * (z⁻¹).1 := hc.symm }
      have hKOf_ea : ∀ w : ↥L.ker, (KOf w).IsElemAbelian 2 := fun w ↦ by
        refine ⟨⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩, fun x hx ↦ ?_⟩
        · obtain ⟨c₁, z₁, ha⟩ := a.2
          obtain ⟨c₂, z₂, hb⟩ := b.2
          rw [Subgroup.coe_mul, Subgroup.coe_mul, ha, hb]
          have h1 : vlist (uOf w) c₂ * z₁.1 = z₁.1 * vlist (uOf w) c₂ :=
            hvlist_comm_elem (uOf w) z₁.1 (fun i ↦ hu_comm_I w i z₁) c₂
          have h2 : vlist (uOf w) c₁ * z₂.1 = z₂.1 * vlist (uOf w) c₁ :=
            hvlist_comm_elem (uOf w) z₂.1 (fun i ↦ hu_comm_I w i z₂) c₁
          have hz12 : z₁.1 * z₂.1 = z₂.1 * z₁.1 := congrArg Subtype.val (mul_comm z₁ z₂)
          have hv12 : vlist (uOf w) c₁ * vlist (uOf w) c₂ =
              vlist (uOf w) c₂ * vlist (uOf w) c₁ := by
            rw [hvlist_mul (uOf w) (hu_sq w) (hu_comm w) c₁ c₂, add_comm,
              ← hvlist_mul (uOf w) (hu_sq w) (hu_comm w) c₂ c₁]
          calc (vlist (uOf w) c₁ * z₁.1) * (vlist (uOf w) c₂ * z₂.1)
              = vlist (uOf w) c₁ * (z₁.1 * vlist (uOf w) c₂) * z₂.1 := by group
            _ = vlist (uOf w) c₁ * (vlist (uOf w) c₂ * z₁.1) * z₂.1 := by rw [← h1]
            _ = (vlist (uOf w) c₁ * vlist (uOf w) c₂) * (z₁.1 * z₂.1) := by group
            _ = (vlist (uOf w) c₂ * vlist (uOf w) c₁) * (z₂.1 * z₁.1) := by rw [hv12, hz12]
            _ = vlist (uOf w) c₂ * (vlist (uOf w) c₁ * z₂.1) * z₁.1 := by group
            _ = vlist (uOf w) c₂ * (z₂.1 * vlist (uOf w) c₁) * z₁.1 := by rw [← h2]
            _ = (vlist (uOf w) c₂ * z₂.1) * (vlist (uOf w) c₁ * z₁.1) := by group
        · obtain ⟨c, z, rfl⟩ := hx
          have hc : vlist (uOf w) c * z.1 = z.1 * vlist (uOf w) c :=
            hvlist_comm_elem (uOf w) z.1 (fun i ↦ hu_comm_I w i z) c
          have hsq : vlist (uOf w) c * vlist (uOf w) c = 1 := by
            rw [hvlist_mul (uOf w) (hu_sq w) (hu_comm w) c c]
            have hc2 : c + c = 0 := by ext i; exact CharTwo.add_self_eq_zero (c i)
            rw [hc2, hvlist_zero]
          calc (vlist (uOf w) c * z.1) ^ 2
              = (vlist (uOf w) c * z.1) * (vlist (uOf w) c * z.1) := sq _
            _ = vlist (uOf w) c * (z.1 * vlist (uOf w) c) * z.1 := by group
            _ = vlist (uOf w) c * (vlist (uOf w) c * z.1) * z.1 := by rw [← hc]
            _ = (vlist (uOf w) c * vlist (uOf w) c) * z.1 ^ 2 := by rw [sq]; group
            _ = 1 := by rw [hsq, hI_sq z, mul_one]
      have hKOf_inj : ∀ w : ↥L.ker, Function.Injective (fun p : (Fin j → ZMod 2) × ↥I ↦
          (⟨vlist (uOf w) p.1 * p.2.1, ⟨p.1, p.2, rfl⟩⟩ : ↥(KOf w))) := by
        intro w
        rintro ⟨c₁, z₁⟩ ⟨c₂, z₂⟩ heq
        have heqG : vlist (uOf w) c₁ * z₁.1 = vlist (uOf w) c₂ * z₂.1 := congrArg Subtype.val heq
        have hmk_eq := congrArg (QuotientGroup.mk' V) heqG
        rw [map_mul, map_mul, hmk_I z₁, hmk_I z₂, mul_one, mul_one,
          hmk_vlist (uOf w) (humk w) c₁, hmk_vlist (uOf w) (humk w) c₂] at hmk_eq
        have hc_eq : c₁ = c₂ := by
          have := congrArg (fun q : G ⧸ V ↦
            if h : q ∈ Q then Multiplicative.toAdd (eQ ⟨q, h⟩) else 0) hmk_eq
          have h1 : (eQ.symm (Multiplicative.ofAdd c₁)).1 ∈ Q := Subtype.coe_prop _
          have h2 : (eQ.symm (Multiplicative.ofAdd c₂)).1 ∈ Q := Subtype.coe_prop _
          simpa [h1, h2] using this
        subst hc_eq
        have hz_eq : z₁ = z₂ := Subtype.ext (mul_left_cancel heqG)
        rw [hz_eq]
      have hKOf_card : ∀ w : ↥L.ker, Nat.card ↥(KOf w) = 2 ^ k := fun w ↦ by
        let eK' : (Fin j → ZMod 2) × ↥I ≃ ↥(KOf w) :=
          Equiv.ofBijective (fun p ↦ ⟨vlist (uOf w) p.1 * p.2.1, ⟨p.1, p.2, rfl⟩⟩)
            ⟨hKOf_inj w, fun ⟨g, c, z, hg⟩ ↦ ⟨(c, z), Subtype.ext hg.symm⟩⟩
        rw [← Nat.card_congr eK', Nat.card_prod, Nat.card_fun, Nat.card_fin,
          Nat.card_eq_fintype_card, ZMod.card, hd, ← pow_add, hkj]
      have hKOf_inf : ∀ w : ↥L.ker, KOf w ⊓ V = I := fun w ↦ by
        ext g
        simp only [Subgroup.mem_inf]
        constructor
        · rintro ⟨⟨c, z, rfl⟩, hgV⟩
          have hmk : QuotientGroup.mk' V (vlist (uOf w) c * z.1) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr hgV
          rw [map_mul, hmk_I z, mul_one, hmk_vlist (uOf w) (humk w) c] at hmk
          have hc0 : c = 0 := by
            have h1 : (eQ.symm (Multiplicative.ofAdd c)).1 ∈ Q := Subtype.coe_prop _
            have h2 : (eQ.symm (Multiplicative.ofAdd c)) = 1 := Subtype.ext hmk
            have := congrArg (fun q ↦ Multiplicative.toAdd (eQ q)) h2
            simpa using this
          rw [hc0, hvlist_zero, one_mul]
          exact z.2
        · intro hgI
          exact ⟨⟨0, ⟨g, hgI⟩, by rw [hvlist_zero, one_mul]⟩, hIV hgI⟩
      have hKOf_map : ∀ w : ↥L.ker, (KOf w).map (QuotientGroup.mk' V) = Q := fun w ↦ by
        ext q
        simp only [Subgroup.mem_map]
        constructor
        · rintro ⟨_, ⟨c, z, rfl⟩, rfl⟩
          rw [map_mul, hmk_I z, mul_one, hmk_vlist (uOf w) (humk w) c]
          exact Subtype.coe_prop _
        · intro hqQ
          let c := Multiplicative.toAdd (eQ ⟨q, hqQ⟩)
          refine ⟨vlist (uOf w) c, ⟨c, 1, by simp⟩, ?_⟩
          rw [hmk_vlist (uOf w) (humk w) c]
          simp [c]
      have hKOf_nV : ∀ w : ↥L.ker, ¬ KOf w ≤ V := fun w hle ↦ by
        apply hQ_ne_bot
        rw [← hKOf_map w, eq_bot_iff]
        rintro _ ⟨x, hxK', rfl⟩
        rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact hle hxK'
      let fromKer : ↥L.ker → F := fun w ↦
        ⟨⟨⟨KOf w, hKOf_ea w, hKOf_card w⟩, hKOf_nV w⟩, Prod.ext (hKOf_inf w) (hKOf_map w)⟩
      have hF_equiv : F ≃ ↥L.ker :=
        { toFun := toKer
          invFun := fromKer
          left_inv := fun ⟨⟨⟨K, hKea, hKcard⟩, hKnV⟩, hKf⟩ ↦ by
            refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
            let K₀ : F := ⟨⟨⟨K, hKea, hKcard⟩, hKnV⟩, hKf⟩
            let w₀ := toKer K₀
            have hIK : I ≤ K := by
              have h1 : K ⊓ V = I := congrArg Prod.fst hKf
              rw [← h1]
              exact inf_le_left
            have hK_le : KOf w₀ ≤ K := by
              rintro _ ⟨c, z, rfl⟩
              have hw := Classical.choose_spec (htoKer K₀)
              have huK : ∀ i : Fin j, uOf w₀ i ∈ K := fun i ↦ by
                obtain ⟨v₀, hv₀K, hv₀_eq⟩ := hw i
                have hquot : πV (vOf w₀ i) = πV v₀ := (hv_mk w₀ i).trans hv₀_eq.symm
                have hdiff : v₀⁻¹ * vOf w₀ i ∈ I.subgroupOf V :=
                  QuotientGroup.eq.mp hquot.symm
                have hdiffK : v₀.1⁻¹ * (vOf w₀ i).1 ∈ K := hIK hdiff
                have heq : uOf w₀ i = (xgen i * v₀.1) * (v₀.1⁻¹ * (vOf w₀ i).1) := by
                  dsimp only [uOf]; group
                rw [heq]
                exact K.mul_mem hv₀K hdiffK
              have hvlistK : ∀ l : List (Fin j),
                  (l.map fun i ↦ uOf w₀ i ^ (c i).val).prod ∈ K := fun l ↦ by
                induction l with
                | nil => exact K.one_mem
                | cons a t ih =>
                  simp only [List.map_cons, List.prod_cons]
                  exact K.mul_mem (K.pow_mem (huK a) _) ih
              exact K.mul_mem (hvlistK (List.finRange j)) (hIK z.2)
            exact Subgroup.eq_of_le_of_card_ge hK_le (by rw [hKOf_card w₀, hKcard])
          right_inv := fun w ↦ by
            apply Subtype.ext
            ext i
            have hw := Classical.choose_spec (htoKer (fromKer w))
            obtain ⟨v₀, hv₀K', hv₀_eq⟩ := hw i
            obtain ⟨c, z, hcz⟩ := hv₀K'
            have hmk_eq := congrArg (QuotientGroup.mk' V) hcz
            rw [map_mul, map_mul, hmk_V v₀, hmk_I z, mul_one, mul_one,
              hxgen_mk i, hmk_vlist (uOf w) (humk w) c] at hmk_eq
            have hc_eq : Pi.single i (1 : ZMod 2) = c := by
              have h1 : (eQ.symm (Multiplicative.ofAdd (Pi.single i (1 : ZMod 2)))).1 ∈ Q :=
                Subtype.coe_prop _
              have h2 : (eQ.symm (Multiplicative.ofAdd c)).1 ∈ Q := Subtype.coe_prop _
              have := congrArg (fun q : G ⧸ V ↦
                if h : q ∈ Q then Multiplicative.toAdd (eQ ⟨q, h⟩) else 0) hmk_eq
              simpa [h1, h2] using this
            rw [← hc_eq, hvlist_single] at hcz
            have hcz_assoc : xgen i * ((vOf w i).1 * z.1) = xgen i * v₀.1 := by
              calc xgen i * ((vOf w i).1 * z.1)
                  = uOf w i * z.1 := by dsimp only [uOf]; group
                _ = xgen i * v₀.1 := hcz.symm
            have hv_eq : (vOf w i).1 * z.1 = v₀.1 := mul_left_cancel hcz_assoc
            have hdiff : v₀⁻¹ * vOf w i ∈ I.subgroupOf V := by
              rw [Subgroup.mem_subgroupOf]
              have : v₀.1⁻¹ * (vOf w i).1 = z.1⁻¹ := by
                calc v₀.1⁻¹ * (vOf w i).1
                    = ((vOf w i).1 * z.1)⁻¹ * (vOf w i).1 := by rw [hv_eq]
                  _ = z.1⁻¹ := by group
              rw [Subgroup.coe_mul, Subgroup.coe_inv, this]
              exact I.inv_mem z.2
            change (Classical.choose (htoKer (fromKer w))).1 i = w.1 i
            rw [← hv₀_eq, ← hv_mk w i, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply]
            exact QuotientGroup.eq.mpr hdiff }
      rw [Nat.card_congr hF_equiv]
      exact hLker_dvd

/-- If a finite `2`-group `G` contains a normal elementary abelian `2`-subgroup `V ◁ G` of order
`2 ^ m` with `(k + 3) ^ 2 < 8 * m`, then the number of elementary abelian subgroups of order
`2 ^ k` in `G` is odd (`≡ 1 [MOD 2]`). -/
theorem elemAbelian_two_card_modEq_one_of_normal_rank_gt_eight {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup 2 G) {k m : ℕ} {V : Subgroup G} (hVnorm : V.Normal)
    (hVea : V.IsElemAbelian 2) (hVcard : Nat.card ↥V = 2 ^ m)
    (hbound : (k + 3) ^ 2 < 8 * m) :
    Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k} ≡ 1 [MOD 2] := by
  refine elemAbelian_two_card_modEq_one_of_normal_rank_gt_sharp hG hVnorm hVea hVcard fun d hd ↦ ?_
  have h4 : 4 * ((k - d + 3) * d) ≤ (k + 3) ^ 2 := by
    zify [hd.le]
    nlinarith [sq_nonneg ((k : ℤ) + 3 - 2 * (d : ℤ))]
  omega

/-- If a finite `2`-group `G` contains a normal elementary abelian `2`-subgroup `V ◁ G` of order
`2 ^ m` with `(k + 1) ^ 2 < 4 * m`, then the number of elementary abelian subgroups of order
`2 ^ k` in `G` is odd (`≡ 1 [MOD 2]`). -/
theorem elemAbelian_two_card_modEq_one_of_normal_rank_gt {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup 2 G) {k m : ℕ} {V : Subgroup G} (hVnorm : V.Normal)
    (hVea : V.IsElemAbelian 2) (hVcard : Nat.card ↥V = 2 ^ m)
    (hbound : (k + 1) ^ 2 < 4 * m) :
    Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k} ≡ 1 [MOD 2] := by
  refine elemAbelian_two_card_modEq_one_of_normal_rank_gt_sharp hG hVnorm hVea hVcard fun d hd ↦ ?_
  by_cases hk4 : k ≤ 3
  · interval_cases k <;> interval_cases d <;> omega
  · have hk_ge4 : 4 ≤ k := by omega
    have h4 : 4 * ((k - d + 3) * d) ≤ (k + 3) ^ 2 := by
      zify [hd.le]
      nlinarith [sq_nonneg ((k : ℤ) + 3 - 2 * (d : ℤ))]
    have hsq : (k + 3) ^ 2 ≤ 2 * (k + 1) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((k : ℤ) - 4)]
    omega

end Papers.arxiv_2201_07504
