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
# Auxiliary Structural Lemmas for Order-`16` Elementary Abelian `2`-Subgroups

This module provides:

1. `exists_normal_elemAbelian_not_le_centralizer_eq`: normal-twist parity selection yielding a
   normal `E_{2^k}` subgroup `K ◁ G` outside `C_G(A)` with `A ⊓ C_G(K) = K ⊓ A = K ⊓ C_G(A)`.
2. `exists_sq_notMem_centralizer_of_card_eight`: when `|I| = 8` and `|G : C_G(I)| = 8`, some
   `g₀ ∈ G` has `g₀ ^ 2 ∉ C_G(I)`.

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

private lemma quotient_subgroup_card_eq_map {G : Type u} [Group G] {N H : Subgroup G}
    [N.Normal] :
    Nat.card (↥H ⧸ (N.subgroupOf H)) = Nat.card ↥(H.map (QuotientGroup.mk' N)) := by
  have _ : (N.subgroupOf H).Normal := Subgroup.normal_subgroupOf
  let π := QuotientGroup.mk' N
  let f : ↥H →* ↥(H.map π) :=
    { toFun := fun x ↦ ⟨π x.1, ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun x y ↦ Subtype.ext (map_mul π x.1 y.1) }
  have hf_surj : Function.Surjective f := by
    rintro ⟨_, ⟨x, hx, rfl⟩⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hf_ker : f.ker = N.subgroupOf H := by
    ext x
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff, OneMemClass.coe_one]
    exact QuotientGroup.eq_one_iff x.1
  rw [← hf_ker]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv

/-! ### Normal-Twist Parity Selection -/

/-- If the count of elementary abelian `2`-subgroups of order `2 ^ k` in a finite `2`-group `G`
is even (`2 ∣ Nat.card ...`), and `A ◁ G` is a maximal normal elementary abelian `2`-subgroup
of order at least `2 ^ k`, then there exists a normal elementary abelian subgroup `K ◁ G` of
order `2 ^ k` outside `C_G(A)` satisfying `A ⊓ C_G(K) = K ⊓ A` and `K ⊓ C_G(A) = K ⊓ A`. -/
theorem exists_normal_elemAbelian_not_le_centralizer_eq {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup 2 G) {k : ℕ} {A : Subgroup G}
    (hAmax : Maximal (fun H : Subgroup G ↦ H.Normal ∧ H.IsElemAbelian 2) A)
    (hAcard : 2 ^ k ≤ Nat.card ↥A)
    (hEven : 2 ∣ Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k}) :
    ∃ K : Subgroup G, K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k ∧ K.Normal ∧
      ¬ K ≤ Subgroup.centralizer (A : Set G) ∧
      A ⊓ Subgroup.centralizer (K : Set G) = K ⊓ A ∧
      K ⊓ Subgroup.centralizer (A : Set G) = K ⊓ A := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hAnorm : A.Normal := hAmax.prop.1
  have hAea : A.IsElemAbelian 2 := hAmax.prop.2
  have hAcomm : ∀ {a₁ a₂ : G}, a₁ ∈ A → a₂ ∈ A → a₁ * a₂ = a₂ * a₁ := fun {a₁ a₂} ha₁ ha₂ ↦
    congrArg Subtype.val (hAea.1.is_comm.comm ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩)
  set C : Subgroup G := Subgroup.centralizer (A : Set G)
  have hCnorm : C.Normal := normal_centralizer_of_normal A
  have hAC : A ≤ C := fun a ha b hb ↦ (hAcomm ha hb).symm
  let E := {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k}
  let N := {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k ∧ K.Normal}
  have hE_inv : ∀ (g : G) (K : Subgroup G), K ∈ E →
      K.map (MulAut.conj g).toMonoidHom ∈ E := fun g K ⟨hKea, hKcard⟩ ↦
    ⟨hKea.map _, by
      rw [(Nat.card_congr
        (Subgroup.equivMapOfInjective K _ (MulAut.conj g).injective).toEquiv).symm]
      exact hKcard⟩
  have hEN_eq : {K : Subgroup G | K ∈ E ∧ K.Normal} = N := by
    ext K
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
  have hN_even : 2 ∣ Nat.card N := by
    have hmod := hG.card_eq_card_normal_modEq E hE_inv
    rw [hEN_eq] at hmod
    have hEmod : Nat.card E % 2 = 0 := Nat.mod_eq_zero_of_dvd hEven
    change Nat.card E % 2 = Nat.card N % 2 at hmod
    omega
  have hNin_odd :
      Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k ∧
        K.Normal ∧ K ≤ C} ≡ 1 [MOD 2] :=
    normal_elemAbelian_le_centralizer_count_modEq_one hG hAnorm hAea hAcard
  let N_out := {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k ∧
    K.Normal ∧ ¬ K ≤ C}
  have hNout_odd : Nat.card N_out % 2 = 1 := by
    let ePart : N ≃
        {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ k ∧ K.Normal ∧ K ≤ C} ⊕
          N_out :=
      { toFun := fun ⟨K, h1, h2, h3⟩ ↦
          if hKC : K ≤ C then Sum.inl ⟨K, h1, h2, h3, hKC⟩
          else Sum.inr ⟨K, h1, h2, h3, hKC⟩
        invFun := Sum.elim (fun ⟨K, h1, h2, h3, _⟩ ↦ ⟨K, h1, h2, h3⟩)
          (fun ⟨K, h1, h2, h3, _⟩ ↦ ⟨K, h1, h2, h3⟩)
        left_inv := fun ⟨K, h1, h2, h3⟩ ↦ by by_cases hKC : K ≤ C <;> simp [hKC]
        right_inv := fun x ↦ by
          rcases x with ⟨K, h1, h2, h3, hKC⟩ | ⟨K, h1, h2, h3, hKC⟩ <;> simp [hKC] }
    rw [Nat.card_congr ePart, Nat.card_sum] at hN_even
    obtain ⟨m, hm⟩ := hN_even
    change Nat.card _ % 2 = 1 % 2 at hNin_odd
    omega
  let πA := QuotientGroup.mk' A
  let f : N_out → Subgroup G × Subgroup (G ⧸ A) :=
    fun K ↦ (K.1 ⊓ A, K.1.map πA)
  have hex_fiber : ∃ p : Subgroup G × Subgroup (G ⧸ A),
      Nat.card {K : N_out // f K = p} % 2 = 1 := by
    by_contra h
    push Not at h
    have hdvd : ∀ p : Subgroup G × Subgroup (G ⧸ A),
        2 ∣ Nat.card {K : N_out // f K = p} := fun p ↦ by
      have hp0 : Nat.card {K : N_out // f K = p} % 2 = 0 := by
        have := h p
        omega
      exact Nat.dvd_of_mod_eq_zero hp0
    have h2N := even_of_fiber_dvd f hdvd
    omega
  obtain ⟨⟨I, Q⟩, hFodd⟩ := hex_fiber
  let F := {K : N_out // f K = (I, Q)}
  have hFne : Nonempty F := by
    by_contra hEmpty
    rw [not_nonempty_iff] at hEmpty
    have hF0 : Nat.card F = 0 := Nat.card_eq_zero.mpr (Or.inl hEmpty)
    rw [hF0] at hFodd
    omega
  obtain ⟨⟨K₁, hK₁ea, hK₁card, hK₁norm, hK₁nC⟩, hK₁f⟩ := hFne
  have hI_eq : K₁ ⊓ A = I := congrArg Prod.fst hK₁f
  have hQ_eq : K₁.map πA = Q := congrArg Prod.snd hK₁f
  have hInorm : I.Normal := hI_eq ▸ normal_inf hK₁norm hAnorm
  have hIA : I ≤ A := hI_eq ▸ inf_le_right
  have hQnorm : Q.Normal := hQ_eq ▸ Subgroup.Normal.map hK₁norm πA QuotientGroup.mk_surjective
  have hKC_eq_I : ∀ K : F, K.1.1 ⊓ C = I := fun ⟨⟨K, hKea, _, hKnorm, _⟩, hKf⟩ ↦ by
    have hKA : K ⊓ A = I := congrArg Prod.fst hKf
    have hKCA : K ⊓ C ≤ A := by
      let M := (K ⊓ C) ⊔ A
      have hMnorm : M.Normal := normal_sup (normal_inf hKnorm hCnorm) hAnorm
      have hMmem : ∀ x ∈ M, ∃ u ∈ K ⊓ C, ∃ a ∈ A, x = u * a := fun x hx ↦ by
        have hle : M ≤
            { carrier := {y | ∃ u ∈ K ⊓ C, ∃ a ∈ A, y = u * a}
              one_mem' := ⟨1, (K ⊓ C).one_mem, 1, A.one_mem, (mul_one 1).symm⟩
              mul_mem' := by
                rintro y₁ y₂ ⟨u₁, hu₁, a₁, ha₁, rfl⟩ ⟨u₂, hu₂, a₂, ha₂, rfl⟩
                refine ⟨u₁ * u₂, (K ⊓ C).mul_mem hu₁ hu₂, a₁ * a₂, A.mul_mem ha₁ ha₂, ?_⟩
                have hcomm : a₁ * u₂ = u₂ * a₁ := hu₂.2 a₁ ha₁
                calc (u₁ * a₁) * (u₂ * a₂) = u₁ * (a₁ * u₂) * a₂ := by group
                  _ = u₁ * (u₂ * a₁) * a₂ := by rw [hcomm]
                  _ = (u₁ * u₂) * (a₁ * a₂) := by group
              inv_mem' := by
                rintro y ⟨u, hu, a, ha, rfl⟩
                refine ⟨u⁻¹, (K ⊓ C).inv_mem hu, a⁻¹, A.inv_mem ha, ?_⟩
                have hcomm : u⁻¹ * a⁻¹ = a⁻¹ * u⁻¹ :=
                  (((K ⊓ C).inv_mem hu).2 a⁻¹ (A.inv_mem ha)).symm
                rw [mul_inv_rev, hcomm] } :=
          sup_le (fun u hu ↦ ⟨u, hu, 1, A.one_mem, (mul_one u).symm⟩)
            (fun a ha ↦ ⟨1, (K ⊓ C).one_mem, a, ha, (one_mul a).symm⟩)
        exact hle hx
      have hMea : M.IsElemAbelian 2 := by
        refine ⟨⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩⟩, fun x hx ↦ ?_⟩
        · obtain ⟨u₁, hu₁, a₁, ha₁, rfl⟩ := hMmem x hx
          obtain ⟨u₂, hu₂, a₂, ha₂, rfl⟩ := hMmem y hy
          have hu : u₁ * u₂ = u₂ * u₁ :=
            congrArg Subtype.val (hKea.1.is_comm.comm ⟨u₁, hu₁.1⟩ ⟨u₂, hu₂.1⟩)
          have ha : a₁ * a₂ = a₂ * a₁ := hAcomm ha₁ ha₂
          have ha₁u₂ : a₁ * u₂ = u₂ * a₁ := hu₂.2 a₁ ha₁
          have hu₁a₂ : u₁ * a₂ = a₂ * u₁ := (hu₁.2 a₂ ha₂).symm
          calc (u₁ * a₁) * (u₂ * a₂) = u₁ * (a₁ * u₂) * a₂ := by group
            _ = u₁ * (u₂ * a₁) * a₂ := by rw [ha₁u₂]
            _ = (u₁ * u₂) * (a₁ * a₂) := by group
            _ = (u₂ * u₁) * (a₂ * a₁) := by rw [hu, ha]
            _ = u₂ * (u₁ * a₂) * a₁ := by group
            _ = u₂ * (a₂ * u₁) * a₁ := by rw [hu₁a₂]
            _ = (u₂ * a₂) * (u₁ * a₁) := by group
        · obtain ⟨u, hu, a, ha, rfl⟩ := hMmem x hx
          have hua : Commute u a := (hu.2 a ha).symm
          rw [hua.mul_pow, hKea.2 u hu.1, hAea.2 a ha, mul_one]
      have hMA : M = A := (hAmax.eq_of_le ⟨hMnorm, hMea⟩ le_sup_right).symm
      exact hMA ▸ le_sup_left
    change K ⊓ C = I
    rw [← hKA]
    exact le_antisymm (le_inf inf_le_left hKCA) (le_inf inf_le_left (inf_le_right.trans hAC))
  let J : Subgroup G := A ⊓ Subgroup.centralizer (K₁ : Set G)
  have hAC_fiber : ∀ K : F, A ⊓ Subgroup.centralizer (K.1.1 : Set G) = J := by
    intro ⟨⟨K, _, _, _, _⟩, hKf⟩
    have hQK : K.map πA = Q := congrArg Prod.snd hKf
    ext a
    simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
    constructor
    · rintro ⟨haA, haK⟩
      refine ⟨haA, fun k₁ hk₁ ↦ ?_⟩
      have hq : πA k₁ ∈ K.map πA := by
        rw [hQK, ← hQ_eq]
        exact ⟨k₁, hk₁, rfl⟩
      rcases hq with ⟨k, hk, hmk⟩
      have hdiff : k⁻¹ * k₁ ∈ A := (QuotientGroup.eq_one_iff _).mp (by
        change πA (k⁻¹ * k₁) = 1
        rw [map_mul, map_inv, hmk, inv_mul_cancel])
      have hcomm_diff : a * (k⁻¹ * k₁) = (k⁻¹ * k₁) * a := hAcomm haA hdiff
      have hk1_eq : k₁ = k * (k⁻¹ * k₁) := by group
      calc k₁ * a = (k * (k⁻¹ * k₁)) * a := by rw [← hk1_eq]
        _ = k * ((k⁻¹ * k₁) * a) := by group
        _ = k * (a * (k⁻¹ * k₁)) := by rw [← hcomm_diff]
        _ = (k * a) * (k⁻¹ * k₁) := by group
        _ = (a * k) * (k⁻¹ * k₁) := by rw [haK k hk]
        _ = a * (k * (k⁻¹ * k₁)) := by group
        _ = a * k₁ := by rw [← hk1_eq]
    · rintro ⟨haA, haK₁⟩
      refine ⟨haA, fun k hk ↦ ?_⟩
      have hq : πA k ∈ K₁.map πA := by
        rw [hQ_eq, ← hQK]
        exact ⟨k, hk, rfl⟩
      rcases hq with ⟨k₁, hk₁, hmk⟩
      have hdiff : k₁⁻¹ * k ∈ A := (QuotientGroup.eq_one_iff _).mp (by
        change πA (k₁⁻¹ * k) = 1
        rw [map_mul, map_inv, hmk, inv_mul_cancel])
      have hcomm_diff : a * (k₁⁻¹ * k) = (k₁⁻¹ * k) * a := hAcomm haA hdiff
      have hk_eq : k = k₁ * (k₁⁻¹ * k) := by group
      calc k * a = (k₁ * (k₁⁻¹ * k)) * a := by rw [← hk_eq]
        _ = k₁ * ((k₁⁻¹ * k) * a) := by group
        _ = k₁ * (a * (k₁⁻¹ * k)) := by rw [← hcomm_diff]
        _ = (k₁ * a) * (k₁⁻¹ * k) := by group
        _ = (a * k₁) * (k₁⁻¹ * k) := by rw [haK₁ k₁ hk₁]
        _ = a * (k₁ * (k₁⁻¹ * k)) := by group
        _ = a * k := by rw [← hk_eq]
  have hIJ : I ≤ J := hI_eq ▸ le_inf inf_le_right fun a ha k₁ hk₁ ↦
    (congrArg Subtype.val (hK₁ea.1.is_comm.comm ⟨a, ha.1⟩ ⟨k₁, hk₁⟩)).symm
  by_cases hIJ_lt : I < J
  · exfalso
    have hJnorm : J.Normal := normal_inf hAnorm (normal_centralizer_of_normal K₁)
    have hQ_ne_bot : Q ≠ ⊥ := fun hbot ↦ by
      apply hK₁nC
      intro x hx
      have hxQ : πA x ∈ Q := hQ_eq ▸ ⟨x, hx, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hxQ
      exact hAC ((QuotientGroup.eq_one_iff x).mp hxQ)
    let πI := QuotientGroup.mk' I
    have hJI_nt : (J.map πI) ≠ ⊥ := fun hbot ↦ by
      apply ne_of_lt hIJ_lt
      apply le_antisymm hIJ
      intro x hxJ
      have hx_mem : πI x ∈ J.map πI := ⟨x, hxJ, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hx_mem
      exact (QuotientGroup.eq_one_iff x).mp hx_mem
    have hJI_norm : (J.map πI).Normal := Subgroup.Normal.map hJnorm πI QuotientGroup.mk_surjective
    obtain ⟨vbar, hvbar, hvbar_ord⟩ :=
      IsPGroup.exists_mem_inf_center_orderOf_eq_prime (hG.to_quotient I) hJI_nt
    rcases hvbar.1 with ⟨v₀, hv₀J, hv₀_mk⟩
    have hv₀A : v₀ ∈ A := hv₀J.1
    have hv₀nI : v₀ ∉ I := fun hv₀I ↦ by
      have hv1 : vbar = 1 := by
        rw [← hv₀_mk]
        exact (QuotientGroup.eq_one_iff v₀).mpr hv₀I
      rw [hv1, orderOf_one] at hvbar_ord
      omega
    have hv₀_sq : v₀ ^ 2 = 1 := hAea.2 v₀ hv₀A
    have hv₀_conj : ∀ g : G, g * v₀ * g⁻¹ * v₀⁻¹ ∈ I := fun g ↦ by
      rw [← QuotientGroup.eq_one_iff]
      change πI (g * v₀ * g⁻¹ * v₀⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hv₀_mk]
      have hcomm := (Subgroup.mem_center_iff.mp hvbar.2 (πI g)).symm
      calc πI g * vbar * (πI g)⁻¹ * vbar⁻¹ = vbar * πI g * (πI g)⁻¹ * vbar⁻¹ := by rw [hcomm]
        _ = 1 := by group
    let S : Set (Subgroup (G ⧸ A)) := {M : Subgroup (G ⧸ A) | M.Normal ∧ M < Q}
    have hbotS : (⊥ : Subgroup (G ⧸ A)) ∈ S := ⟨inferInstance, bot_lt_iff_ne_bot.mpr hQ_ne_bot⟩
    rcases Set.Finite.exists_le_maximal (Set.toFinite S) hbotS with ⟨Q₀, -, hQ₀max⟩
    have hQ₀norm : Q₀.Normal := hQ₀max.prop.1
    have hQ₀lt : Q₀ < Q := hQ₀max.prop.2
    let πQ₀ := QuotientGroup.mk' Q₀
    have hQQ₀_nt : (Q.map πQ₀) ≠ ⊥ := fun hbot ↦ by
      apply ne_of_lt hQ₀lt
      apply le_antisymm hQ₀lt.le
      intro q hqQ
      have hq' : πQ₀ q ∈ Q.map πQ₀ := ⟨q, hqQ, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hq'
      exact (QuotientGroup.eq_one_iff q).mp hq'
    have hQQ₀_norm : (Q.map πQ₀).Normal :=
      Subgroup.Normal.map hQnorm πQ₀ QuotientGroup.mk_surjective
    obtain ⟨Z₀, hZ₀le, hZ₀card⟩ :=
      IsPGroup.exists_le_inf_center_card_eq_prime ((hG.to_quotient A).to_quotient Q₀) hQQ₀_nt
    have hZ₀_norm : Z₀.Normal := hZ₀card.1
    have hZ₀_leQ : Z₀ ≤ Q.map πQ₀ := hZ₀le.trans inf_le_left
    let Q₁ : Subgroup (G ⧸ A) := Z₀.comap πQ₀
    have hQ₁_norm : Q₁.Normal := Subgroup.Normal.comap hZ₀_norm πQ₀
    have hQ₀_le_Q₁ : Q₀ ≤ Q₁ := fun q hq ↦ by
      change πQ₀ q ∈ Z₀
      rw [show πQ₀ q = 1 from (QuotientGroup.eq_one_iff q).mpr hq]
      exact Z₀.one_mem
    have hQ₀_lt_Q₁ : Q₀ < Q₁ := lt_of_le_of_ne hQ₀_le_Q₁ fun heq ↦ by
      have hZ1 : Nat.card ↥Z₀ = 1 := by
        have hbot : Z₀ = ⊥ := eq_bot_iff.mpr fun z hzZ ↦ by
          rcases QuotientGroup.mk_surjective z with ⟨q, rfl⟩
          change πQ₀ q ∈ Z₀ at hzZ
          have hqQ₁ : q ∈ Q₁ := hzZ
          rw [← heq] at hqQ₁
          exact (QuotientGroup.eq_one_iff q).mpr hqQ₁
        rw [hbot, Subgroup.card_bot]
      omega
    have hQ₁_le_Q : Q₁ ≤ Q := fun q hq ↦ by
      have hmem : πQ₀ q ∈ Q.map πQ₀ := hZ₀_leQ hq
      rcases hmem with ⟨q', hq'Q, hmq⟩
      have hdiff : q'⁻¹ * q ∈ Q₀ := (QuotientGroup.eq_one_iff _).mp (by
        change πQ₀ (q'⁻¹ * q) = 1
        rw [map_mul, map_inv, hmq, inv_mul_cancel])
      have hqeq : q = q' * (q'⁻¹ * q) := by group
      rw [hqeq]
      exact Q.mul_mem hq'Q (hQ₀lt.le hdiff)
    have hQ₁_eq_Q : Q₁ = Q := by
      by_contra hne
      have hQ₁lt : Q₁ < Q := lt_of_le_of_ne hQ₁_le_Q hne
      have hle : Q₁ ≤ Q₀ := hQ₀max.le_of_ge ⟨hQ₁_norm, hQ₁lt⟩ hQ₀_le_Q₁
      exact (not_le_of_gt hQ₀_lt_Q₁) hle
    have hQQ₀_eq : Q.map πQ₀ = Z₀ := by
      rw [← hQ₁_eq_Q]
      ext z
      rcases QuotientGroup.mk_surjective z with ⟨q, rfl⟩
      constructor
      · rintro ⟨q', hq', hmq⟩
        change πQ₀ q' ∈ Z₀ at hq'
        change πQ₀ q ∈ Z₀
        simpa [πQ₀, hmq] using hq'
      · intro hz
        exact ⟨q, hz, rfl⟩
    have hQ_quot_card : Nat.card (↥Q ⧸ (Q₀.subgroupOf Q)) = 2 := by
      rw [quotient_subgroup_card_eq_map, hQQ₀_eq, hZ₀card.2]
    have hQ_quot_sq : ∀ x y : ↥Q, (x.1 ∈ Q₀ ↔ y.1 ∈ Q₀) ↔ (x * y).1 ∈ Q₀ := by
      have _ : (Q₀.subgroupOf Q).Normal := Subgroup.normal_subgroupOf
      have hq2 : ∀ q : ↥Q ⧸ Q₀.subgroupOf Q, q ^ 2 = 1 := fun q ↦ by
        have _ : Fintype (↥Q ⧸ Q₀.subgroupOf Q) := Fintype.ofFinite _
        have hpow : q ^ Fintype.card (↥Q ⧸ Q₀.subgroupOf Q) = 1 := pow_card_eq_one
        rwa [← Nat.card_eq_fintype_card, hQ_quot_card] at hpow
      have hquniq : ∀ q₁ q₂ : ↥Q ⧸ Q₀.subgroupOf Q, q₁ ≠ 1 → q₂ ≠ 1 → q₁ = q₂ :=
        fun q₁ q₂ h1 h2 ↦ by
          by_contra h12
          have _ : Fintype (↥Q ⧸ Q₀.subgroupOf Q) := Fintype.ofFinite _
          have hcard3 : 3 ≤ Fintype.card (↥Q ⧸ Q₀.subgroupOf Q) := by
            have hs : ({1, q₁, q₂} : Finset (↥Q ⧸ Q₀.subgroupOf Q)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair h12]
              simp [h1.symm, h2.symm]
            exact hs ▸ Finset.card_le_univ _
          rw [← Nat.card_eq_fintype_card, hQ_quot_card] at hcard3
          omega
      intro x y
      by_cases hx : x.1 ∈ Q₀ <;> by_cases hy : y.1 ∈ Q₀
      · simp [hx, hy, Q₀.mul_mem hx hy]
      · have hnot : (x * y).1 ∉ Q₀ := fun hxy ↦ hy (by
          have heq : y.1 = x.1⁻¹ * (x.1 * y.1) := by group
          rw [heq]
          exact Q₀.mul_mem (Q₀.inv_mem hx) hxy)
        simpa [hx, hy] using hnot
      · have hnot : (x * y).1 ∉ Q₀ := fun hxy ↦ hx (by
          have heq : x.1 = (x.1 * y.1) * y.1⁻¹ := by group
          rw [heq]
          exact Q₀.mul_mem hxy (Q₀.inv_mem hy))
        simpa [hx, hy] using hnot
      · have hx1 : (QuotientGroup.mk x : ↥Q ⧸ Q₀.subgroupOf Q) ≠ 1 := by
          rw [ne_eq, QuotientGroup.eq_one_iff]
          exact hx
        have hy1 : (QuotientGroup.mk y : ↥Q ⧸ Q₀.subgroupOf Q) ≠ 1 := by
          rw [ne_eq, QuotientGroup.eq_one_iff]
          exact hy
        have hxy1 : (QuotientGroup.mk (x * y) : ↥Q ⧸ Q₀.subgroupOf Q) = 1 := by
          rw [QuotientGroup.mk_mul, hquniq _ _ hx1 hy1, ← sq]
          exact hq2 _
        have hxy' : (x * y).1 ∈ Q₀ := (QuotientGroup.eq_one_iff (x * y)).mp hxy1
        simpa [hx, hy] using hxy'
    let δ : G → G := fun x ↦ if πA x ∈ Q₀ then 1 else v₀
    have hδ_mul : ∀ {x y : G}, πA x ∈ Q → πA y ∈ Q → δ (x * y) = δ x * δ y := by
      intro x y hx hy
      dsimp only [δ]
      have hxy := hQ_quot_sq ⟨πA x, hx⟩ ⟨πA y, hy⟩
      by_cases hx0 : πA x ∈ Q₀ <;> by_cases hy0 : πA y ∈ Q₀
      · have hxy0 : πA x * πA y ∈ Q₀ := by
          simpa [map_mul] using hxy.mp (iff_of_true hx0 hy0)
        simp only [map_mul, hx0, hy0, hxy0, ↓reduceIte, mul_one]
      · have hxy0 : πA x * πA y ∉ Q₀ := by
          intro h
          apply hy0
          rw [← map_mul] at h
          exact (hxy.mpr h).mp hx0
        simp only [map_mul, hx0, hy0, hxy0, ↓reduceIte, one_mul]
      · have hxy0 : πA x * πA y ∉ Q₀ := by
          intro h
          apply hx0
          rw [← map_mul] at h
          exact (hxy.mpr h).mpr hy0
        simp only [map_mul, hx0, hy0, hxy0, ↓reduceIte, mul_one]
      · have hxy0 : πA x * πA y ∈ Q₀ := by
          simpa [map_mul] using hxy.mp (iff_of_false hx0 hy0)
        have hv2 : v₀ * v₀ = 1 := by simpa [sq] using hv₀_sq
        simp only [map_mul, hx0, hy0, hxy0, ↓reduceIte, hv2]
    let twistFun : F → F := fun K ↦
      have hKQ : K.1.1.map πA = Q := congrArg Prod.snd K.2
      have hKA : K.1.1 ⊓ A = I := congrArg Prod.fst K.2
      have hv₀_comm : ∀ x ∈ K.1.1, x * v₀ = v₀ * x := fun x hx ↦ by
        have hv₀_mem : v₀ ∈ A ⊓ Subgroup.centralizer (K.1.1 : Set G) := by
          rw [hAC_fiber K]
          exact hv₀J
        exact hv₀_mem.2 x hx
      let φ : ↥K.1.1 →* G :=
        { toFun := fun x ↦ x.1 * δ x.1
          map_one' := by
            have h1 : πA 1 ∈ Q₀ := by rw [map_one]; exact Q₀.one_mem
            simp [δ]
          map_mul' := fun x y ↦ by
            have hxQ : πA x.1 ∈ Q := (SetLike.ext_iff.mp hKQ (πA x.1)).mp ⟨x.1, x.2, rfl⟩
            have hyQ : πA y.1 ∈ Q := (SetLike.ext_iff.mp hKQ (πA y.1)).mp ⟨y.1, y.2, rfl⟩
            rw [Subgroup.coe_mul, hδ_mul hxQ hyQ]
            have hcomm : δ x.1 * y.1 = y.1 * δ x.1 := by
              dsimp only [δ]
              by_cases hx0 : πA x.1 ∈ Q₀
              · simp [hx0]
              · simp only [hx0, ↓reduceIte]
                exact (hv₀_comm y.1 y.2).symm
            calc (x.1 * y.1) * (δ x.1 * δ y.1)
                = x.1 * (y.1 * δ x.1) * δ y.1 := by group
              _ = x.1 * (δ x.1 * y.1) * δ y.1 := by rw [← hcomm]
              _ = (x.1 * δ x.1) * (y.1 * δ y.1) := by group }
      have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
        have hxy' : x.1 * δ x.1 = y.1 * δ y.1 := hxy
        have hdiff_eq : x.1⁻¹ * y.1 = δ x.1 * (δ y.1)⁻¹ := by
          have hcx : x.1 * δ x.1 = δ x.1 * x.1 := by
            dsimp only [δ]
            split_ifs <;> [simp; exact hv₀_comm x.1 x.2]
          calc x.1⁻¹ * y.1 = x.1⁻¹ * (y.1 * δ y.1) * (δ y.1)⁻¹ := by group
            _ = x.1⁻¹ * (x.1 * δ x.1) * (δ y.1)⁻¹ := by rw [hxy']
            _ = δ x.1 * (δ y.1)⁻¹ := by group
        have hδ_in_A : ∀ g : G, δ g ∈ A := fun g ↦ by
          dsimp only [δ]
          split_ifs
          · exact A.one_mem
          · exact hv₀A
        have hmem_I : x.1⁻¹ * y.1 ∈ I := by
          refine (SetLike.ext_iff.mp hKA _).mp ⟨K.1.1.mul_mem (K.1.1.inv_mem x.2) y.2, ?_⟩
          rw [hdiff_eq]
          exact A.mul_mem (hδ_in_A x.1) (A.inv_mem (hδ_in_A y.1))
        have hδ_eq : δ x.1 = δ y.1 := by
          by_cases hx0 : πA x.1 ∈ Q₀ <;> by_cases hy0 : πA y.1 ∈ Q₀
          · simp [δ, hx0, hy0]
          · exfalso
            have hv0_mem : δ x.1 * (δ y.1)⁻¹ = v₀⁻¹ := by simp [δ, hx0, hy0]
            have hv0_inv : v₀⁻¹ ∈ I := hv0_mem ▸ hdiff_eq ▸ hmem_I
            exact hv₀nI (by simpa using I.inv_mem hv0_inv)
          · exfalso
            have hv0_mem : δ x.1 * (δ y.1)⁻¹ = v₀ := by simp [δ, hx0, hy0]
            exact hv₀nI (hv0_mem ▸ hdiff_eq ▸ hmem_I)
          · simp [δ, hx0, hy0]
        rw [hδ_eq] at hxy'
        exact Subtype.ext (mul_right_cancel hxy')
      let K' := φ.range
      have hK'ea : K'.IsElemAbelian 2 := by
        rw [show K' = (⊤ : Subgroup ↥K.1.1).map φ from MonoidHom.range_eq_map φ]
        have htop : (⊤ : Subgroup ↥K.1.1).IsElemAbelian 2 :=
          ⟨{ is_comm := ⟨fun a b ↦
              Subtype.ext (Subtype.ext (congrArg Subtype.val (K.1.2.1.1.is_comm.comm a.1 b.1)))⟩ },
            fun x _ ↦ Subtype.ext (K.1.2.1.2 x.1 x.2)⟩
        exact htop.map φ
      have hK'card : Nat.card ↥K' = 2 ^ k := by
        rw [← Nat.card_congr (Equiv.ofBijective φ.rangeRestrict
          ⟨fun _ _ h ↦ hφ_inj (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩)]
        exact K.1.2.2.1
      have hK'norm : K'.Normal := by
        refine ⟨?_⟩
        rintro _ ⟨x, rfl⟩ g
        have hgx : g * x.1 * g⁻¹ ∈ K.1.1 := K.1.2.2.2.1.conj_mem x.1 x.2 g
        have hmk_conj : πA (g * x.1 * g⁻¹) ∈ Q₀ ↔ πA x.1 ∈ Q₀ := by
          rw [map_mul, map_mul, map_inv]
          constructor
          · intro h
            have hconj := hQ₀norm.conj_mem (πA g * πA x.1 * (πA g)⁻¹) h (πA g)⁻¹
            simpa [mul_assoc] using hconj
          · intro h
            exact hQ₀norm.conj_mem (πA x.1) h (πA g)
        by_cases hx0 : πA x.1 ∈ Q₀
        · have hgx0 : πA (g * x.1 * g⁻¹) ∈ Q₀ := hmk_conj.mpr hx0
          refine ⟨⟨g * x.1 * g⁻¹, hgx⟩, ?_⟩
          change (g * x.1 * g⁻¹) * δ (g * x.1 * g⁻¹) = g * (x.1 * δ x.1) * g⁻¹
          simp only [δ, hx0, hgx0, ↓reduceIte]
          group
        · have hgx0 : πA (g * x.1 * g⁻¹) ∉ Q₀ := fun h ↦ hx0 (hmk_conj.mp h)
          let c : G := g * v₀ * g⁻¹ * v₀⁻¹
          have hcI : c ∈ I := hv₀_conj g
          have hcK : c ∈ K.1.1 := hKA ▸ hcI |> fun h ↦ h.1
          have hgx_c : g * x.1 * g⁻¹ * c ∈ K.1.1 := K.1.2.2.2.1.conj_mem x.1 x.2 g |> fun h ↦
            K.1.1.mul_mem h hcK
          have hmk_c : πA c = 1 := (QuotientGroup.eq_one_iff c).mpr (hIA hcI)
          have hgxc0 : πA (g * x.1 * g⁻¹ * c) ∉ Q₀ := by
            rw [map_mul, hmk_c, mul_one]
            exact hgx0
          refine ⟨⟨g * x.1 * g⁻¹ * c, hgx_c⟩, ?_⟩
          change (g * x.1 * g⁻¹ * c) * δ (g * x.1 * g⁻¹ * c) = g * (x.1 * δ x.1) * g⁻¹
          simp only [δ, hx0, hgxc0, ↓reduceIte, c]
          group
      have hK'nC : ¬ K' ≤ C := by
        intro hle
        apply K.1.2.2.2.2
        intro x hx
        have hx' : x * δ x ∈ K' := ⟨⟨x, hx⟩, rfl⟩
        have hxC : x * δ x ∈ C := hle hx'
        have hδC : δ x ∈ C := by
          dsimp only [δ]
          split_ifs
          · exact C.one_mem
          · exact hAC hv₀A
        have hx1 : x = (x * δ x) * (δ x)⁻¹ := by group
        rw [hx1]
        exact C.mul_mem hxC (C.inv_mem hδC)
      have hK'inf : K' ⊓ A = I := by
        ext y
        simp only [Subgroup.mem_inf]
        constructor
        · rintro ⟨⟨x, hxy⟩, hyA⟩
          have hδA : δ x.1 ∈ A := by dsimp only [δ]; split_ifs <;> [exact A.one_mem; exact hv₀A]
          have hx_eq : x.1 = y * (δ x.1)⁻¹ := by
            change x.1 * δ x.1 = y at hxy
            rw [← hxy]
            group
          have hxA : x.1 ∈ A := hx_eq ▸ A.mul_mem hyA (A.inv_mem hδA)
          have hxI : x.1 ∈ I := (SetLike.ext_iff.mp hKA x.1).mp ⟨x.2, hxA⟩
          have hx0 : πA x.1 ∈ Q₀ := by
            rw [show πA x.1 = 1 from (QuotientGroup.eq_one_iff x.1).mpr (hIA hxI)]
            exact Q₀.one_mem
          have hxy' : x.1 = y := by
            change x.1 * δ x.1 = y at hxy
            simpa [δ, hx0] using hxy
          exact hxy' ▸ hxI
        · intro hyI
          have hyK : y ∈ K.1.1 := hKA ▸ hyI |> fun h ↦ h.1
          have hyA : y ∈ A := hIA hyI
          have hy0 : πA y ∈ Q₀ := by
            rw [show πA y = 1 from (QuotientGroup.eq_one_iff y).mpr hyA]
            exact Q₀.one_mem
          refine ⟨⟨⟨y, hyK⟩, ?_⟩, hyA⟩
          change y * δ y = y
          simp [δ, hy0]
      have hK'map : K'.map πA = Q := by
        rw [← hKQ]
        ext q
        simp only [Subgroup.mem_map]
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          have hδ1 : πA (δ x.1) = 1 := (QuotientGroup.eq_one_iff _).mpr (by
            dsimp only [δ]; split_ifs <;> [exact A.one_mem; exact hv₀A])
          refine ⟨x.1, x.2, ?_⟩
          symm
          change πA (x.1 * δ x.1) = πA x.1
          rw [map_mul, hδ1, mul_one]
        · rintro ⟨x, hx, rfl⟩
          have hδ1 : πA (δ x) = 1 := (QuotientGroup.eq_one_iff _).mpr (by
            dsimp only [δ]; split_ifs <;> [exact A.one_mem; exact hv₀A])
          refine ⟨x * δ x, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
          rw [map_mul, hδ1, mul_one]
      ⟨⟨K', hK'ea, hK'card, hK'norm, hK'nC⟩, Prod.ext hK'inf hK'map⟩
    have htwist_inv : ∀ K : F, twistFun (twistFun K) = K := fun K ↦ by
      refine Subtype.ext (Subtype.ext ?_)
      have hKA : K.1.1 ⊓ A = I := congrArg Prod.fst K.2
      have hv₀_comm : ∀ x ∈ K.1.1, x * v₀ = v₀ * x := fun x hx ↦ by
        have hv₀_mem : v₀ ∈ A ⊓ Subgroup.centralizer (K.1.1 : Set G) := by
          rw [hAC_fiber K]
          exact hv₀J
        exact hv₀_mem.2 x hx
      have hle : K.1.1 ≤ (twistFun (twistFun K)).1.1 := by
        intro x hx
        have h1 : x * δ x ∈ (twistFun K).1.1 := by
          dsimp only [twistFun]
          exact ⟨⟨x, hx⟩, rfl⟩
        have hmk : πA (x * δ x) = πA x := by
          have hδ1 : πA (δ x) = 1 := (QuotientGroup.eq_one_iff _).mpr (by
            dsimp only [δ]; split_ifs <;> [exact A.one_mem; exact hv₀A])
          rw [map_mul, hδ1, mul_one]
        have h2 : (x * δ x) * δ (x * δ x) ∈ (twistFun (twistFun K)).1.1 := by
          dsimp only [twistFun]
          exact ⟨⟨x * δ x, h1⟩, rfl⟩
        have hδ_sq : δ x * δ (x * δ x) = 1 := by
          dsimp only [δ]
          rw [hmk]
          split_ifs with h
          · simp
          · simpa [sq] using hv₀_sq
        rwa [mul_assoc, hδ_sq, mul_one] at h2
      exact (Subgroup.eq_of_le_of_card_ge hle
        (by rw [K.1.2.2.1, (twistFun (twistFun K)).1.2.2.1])).symm
    have htwist_ne : ∀ K : F, twistFun K ≠ K := fun K heq ↦ by
      have hKQ : K.1.1.map πA = Q := congrArg Prod.snd K.2
      have hKA : K.1.1 ⊓ A = I := congrArg Prod.fst K.2
      obtain ⟨q, hqQ, hqQ₀⟩ := Set.exists_of_ssubset hQ₀lt
      rcases hKQ ▸ hqQ with ⟨x₀, hx₀K, hx₀mk⟩
      have hx₀nQ₀ : πA x₀ ∉ Q₀ := hx₀mk ▸ hqQ₀
      have hmem : x₀ * δ x₀ ∈ (twistFun K).1.1 := by
        dsimp only [twistFun]
        exact ⟨⟨x₀, hx₀K⟩, rfl⟩
      rw [heq] at hmem
      have hmem' : x₀ * v₀ ∈ K.1.1 := by simpa [δ, hx₀nQ₀] using hmem
      have hv₀K : v₀ ∈ K.1.1 := by
        have hv_eq : v₀ = x₀⁻¹ * (x₀ * v₀) := by group
        rw [hv_eq]
        exact K.1.1.mul_mem (K.1.1.inv_mem hx₀K) hmem'
      exact hv₀nI (hKA ▸ ⟨hv₀K, hv₀A⟩)
    have h2F := even_of_invol_fpf twistFun htwist_inv htwist_ne
    obtain ⟨m, hm⟩ := h2F
    change Nat.card { K // f K = (I, Q) } = 2 * m at hm
    omega
  · have hJI : J = I := ((eq_or_lt_of_le hIJ).resolve_right hIJ_lt).symm
    exact ⟨K₁, hK₁ea, hK₁card, hK₁norm, hK₁nC,
      by rw [hI_eq]; exact hJI,
      (hKC_eq_I ⟨⟨K₁, hK₁ea, hK₁card, hK₁norm, hK₁nC⟩, hK₁f⟩).trans hI_eq.symm⟩

/-! ### Conjugation of Order-`8` Elementary Abelian Subgroups -/

/-- If `I ◁ G` is an elementary abelian `2`-subgroup of order `8` in a finite `2`-group `G` and
`Nat.card (G ⧸ C_G(I)) = 8`, then `G ⧸ C_G(I)` cannot have exponent `2`: there exists `g₀ : G`
with `g₀ ^ 2 ∉ C_G(I)`. -/
theorem exists_sq_notMem_centralizer_of_card_eight {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup 2 G) {I : Subgroup G} [I.Normal] (hIea : I.IsElemAbelian 2)
    (hIcard : Nat.card ↥I = 8)
    (hCcard : Nat.card (G ⧸ Subgroup.centralizer (I : Set G)) = 8) :
    ∃ g₀ : G, g₀ ^ 2 ∉ Subgroup.centralizer (I : Set G) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hI_nt : I ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Subgroup.card_bot] at hIcard
    omega
  obtain ⟨z₁, hz₁, hz₁_ord⟩ := IsPGroup.exists_mem_inf_center_orderOf_eq_prime hG hI_nt
  have hz₁I : z₁ ∈ I := hz₁.1
  have hz₁C : z₁ ∈ Subgroup.center G := hz₁.2
  have hz₁_ne : z₁ ≠ 1 := fun h ↦ by
    rw [h, orderOf_one] at hz₁_ord
    omega
  have hz₁_sq : z₁ * z₁ = 1 := by simpa [sq] using hIea.2 z₁ hz₁I
  let Z₁ : Subgroup G := Subgroup.zpowers z₁
  have hZ₁_le_I : Z₁ ≤ I := Subgroup.zpowers_le.mpr hz₁I
  have hZ₁_norm : Z₁.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hz₁C)
  have hZ₁_card : Nat.card ↥Z₁ = 2 := by rw [Nat.card_zpowers, hz₁_ord]
  have hZ₁_mem_iff : ∀ x : G, x ∈ Z₁ ↔ x = 1 ∨ x = z₁ := fun x ↦ by
    constructor
    · rintro ⟨n, rfl⟩
      dsimp only
      rw [← Int.mul_ediv_add_emod n 2, zpow_add, zpow_mul]
      have h2 : z₁ ^ (2 : ℤ) = 1 := by simpa [sq] using hz₁_sq
      rw [h2, one_zpow, one_mul]
      have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · left; simp [h0]
      · right; simp [h1]
    · rintro (rfl | hx)
      · exact Z₁.one_mem
      · rw [hx]; exact Subgroup.mem_zpowers z₁
  let π₁ := QuotientGroup.mk' Z₁
  have hIZ₁_nt : I.map π₁ ≠ ⊥ := fun hbot ↦ by
    have hle : I ≤ Z₁ := fun x hx ↦ by
      have hm : π₁ x ∈ I.map π₁ := ⟨x, hx, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hm
      exact (QuotientGroup.eq_one_iff x).mp hm
    have hle_card := Nat.card_le_card_of_injective (Subgroup.inclusion hle)
      (Subgroup.inclusion_injective hle)
    rw [hIcard, hZ₁_card] at hle_card
    omega
  have hIZ₁_norm : (I.map π₁).Normal :=
    Subgroup.Normal.map ‹I.Normal› π₁ QuotientGroup.mk_surjective
  obtain ⟨zbar, hzbar, hzbar_ord⟩ :=
    IsPGroup.exists_mem_inf_center_orderOf_eq_prime (hG.to_quotient Z₁) hIZ₁_nt
  rcases hzbar.1 with ⟨z₂, hz₂I_coe, hz₂_mk⟩
  have hz₂I : z₂ ∈ I := hz₂I_coe
  have hz₂_nZ₁ : z₂ ∉ Z₁ := fun hz₂Z ↦ by
    have h1 : zbar = 1 := by
      rw [← hz₂_mk]
      exact (QuotientGroup.eq_one_iff z₂).mpr hz₂Z
    rw [h1, orderOf_one] at hzbar_ord
    omega
  have hz₂_ne_one : z₂ ≠ 1 := fun h ↦ hz₂_nZ₁ (h ▸ Z₁.one_mem)
  have hz₂_ne_z₁ : z₂ ≠ z₁ := fun h ↦ hz₂_nZ₁ (h ▸ Subgroup.mem_zpowers z₁)
  have hz₂_sq : z₂ * z₂ = 1 := by simpa [sq] using hIea.2 z₂ hz₂I
  have hz₁z₂_comm : z₁ * z₂ = z₂ * z₁ := (Subgroup.mem_center_iff.mp hz₁C z₂).symm
  have hz₂_conj : ∀ g : G, ∃ a : Bool, g * z₂ * g⁻¹ = z₂ * (if a then z₁ else 1) := by
    intro g
    have hdiff : (g * z₂ * g⁻¹) * z₂⁻¹ ∈ Z₁ := by
      rw [← QuotientGroup.eq_one_iff]
      change π₁ ((g * z₂ * g⁻¹) * z₂⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hz₂_mk]
      have hcomm := (Subgroup.mem_center_iff.mp hzbar.2 (π₁ g)).symm
      calc π₁ g * zbar * (π₁ g)⁻¹ * zbar⁻¹ = zbar * π₁ g * (π₁ g)⁻¹ * zbar⁻¹ := by rw [hcomm]
        _ = 1 := by group
    rcases (hZ₁_mem_iff _).mp hdiff with h1 | hz1
    · refine ⟨false, ?_⟩
      simpa using eq_of_mul_inv_eq_one h1
    · refine ⟨true, ?_⟩
      simp only [↓reduceIte]
      calc g * z₂ * g⁻¹ = ((g * z₂ * g⁻¹) * z₂⁻¹) * z₂ := by group
        _ = z₁ * z₂ := by rw [hz1]
        _ = z₂ * z₁ := hz₁z₂_comm
  let I₂ : Subgroup G :=
    { carrier := {z | ∃ a b : Bool, z = (if a then z₁ else 1) * (if b then z₂ else 1)}
      one_mem' := ⟨false, false, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨xor a₁ a₂, xor b₁ b₂, ?_⟩
        have h1 : ∀ a : Bool, (if a then z₁ else 1) * (if a then z₁ else 1) = 1 := fun a ↦ by
          cases a <;> simp [hz₁_sq]
        have h2 : ∀ b : Bool, (if b then z₂ else 1) * (if b then z₂ else 1) = 1 := fun b ↦ by
          cases b <;> simp [hz₂_sq]
        have hc : ∀ b a : Bool, (if b then z₂ else 1) * (if a then z₁ else 1) =
            (if a then z₁ else 1) * (if b then z₂ else 1) := fun b a ↦ by
          cases a <;> cases b <;> simp [hz₁z₂_comm]
        have hmul1 : ∀ x₁ x₂ : Bool,
            (if x₁ then z₁ else 1) * (if x₂ then z₁ else 1) = if xor x₁ x₂ then z₁ else 1 :=
          fun x₁ x₂ ↦ by cases x₁ <;> cases x₂ <;> simp [hz₁_sq]
        have hmul2 : ∀ y₁ y₂ : Bool,
            (if y₁ then z₂ else 1) * (if y₂ then z₂ else 1) = if xor y₁ y₂ then z₂ else 1 :=
          fun y₁ y₂ ↦ by cases y₁ <;> cases y₂ <;> simp [hz₂_sq]
        calc ((if a₁ then z₁ else 1) * (if b₁ then z₂ else 1)) *
              ((if a₂ then z₁ else 1) * (if b₂ then z₂ else 1))
            = (if a₁ then z₁ else 1) * ((if b₁ then z₂ else 1) * (if a₂ then z₁ else 1)) *
                (if b₂ then z₂ else 1) := by group
          _ = (if a₁ then z₁ else 1) * ((if a₂ then z₁ else 1) * (if b₁ then z₂ else 1)) *
                (if b₂ then z₂ else 1) := by rw [hc b₁ a₂]
          _ = ((if a₁ then z₁ else 1) * (if a₂ then z₁ else 1)) *
                ((if b₁ then z₂ else 1) * (if b₂ then z₂ else 1)) := by group
          _ = (if xor a₁ a₂ then z₁ else 1) * (if xor b₁ b₂ then z₂ else 1) := by
                rw [hmul1, hmul2]
      inv_mem' := by
        rintro _ ⟨a, b, rfl⟩
        refine ⟨a, b, ?_⟩
        cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one,
          inv_one, mul_inv_rev]
        · exact inv_eq_of_mul_eq_one_left hz₂_sq
        · exact inv_eq_of_mul_eq_one_left hz₁_sq
        · rw [inv_eq_of_mul_eq_one_left hz₁_sq, inv_eq_of_mul_eq_one_left hz₂_sq,
            hz₁z₂_comm] }
  have hI₂_le_I : I₂ ≤ I := by
    rintro _ ⟨a, b, rfl⟩
    cases a <;> cases b
    · simp
    · simp [hz₂I]
    · simp [hz₁I]
    · simp [I.mul_mem hz₁I hz₂I]
  have hI₂_card : Nat.card ↥I₂ = 4 := by
    let g₂ : Bool × Bool → ↥I₂ :=
      fun p ↦ ⟨(if p.1 then z₁ else 1) * (if p.2 then z₂ else 1), p.1, p.2, rfl⟩
    have hg₂_bij : Function.Bijective g₂ := by
      refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ ?_, fun ⟨_, a, b, rfl⟩ ↦ ⟨(a, b), rfl⟩⟩
      have h' : (if a₁ then z₁ else 1) * (if b₁ then z₂ else 1) =
          (if a₂ then z₁ else 1) * (if b₂ then z₂ else 1) := congrArg Subtype.val h
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp only [↓reduceIte,
        Bool.false_eq_true, one_mul, mul_one] at h'
      · rfl
      · exact absurd h'.symm hz₂_ne_one
      · exact absurd h'.symm hz₁_ne
      · exfalso
        apply hz₂_nZ₁
        have heq : z₂ = z₁⁻¹ := eq_inv_of_mul_eq_one_right h'.symm
        rw [heq]
        exact Z₁.inv_mem (Subgroup.mem_zpowers z₁)
      · exact absurd h' hz₂_ne_one
      · rfl
      · exact absurd h' hz₂_ne_z₁
      · exfalso
        have h'': z₂ = z₁ * z₂ := by simpa [hz₁_sq, mul_assoc] using congrArg (z₁ * ·) h'
        have hz1' : z₁ = 1 := by
          calc z₁ = (z₁ * z₂) * z₂⁻¹ := by group
            _ = z₂ * z₂⁻¹ := by rw [← h'']
            _ = 1 := mul_inv_cancel z₂
        exact hz₁_ne hz1'
      · exact absurd h' hz₁_ne
      · exact absurd h'.symm hz₂_ne_z₁
      · rfl
      · exfalso
        have hz2' : z₂ = 1 := mul_left_cancel (a := z₁) (by simpa using h'.symm)
        exact hz₂_ne_one hz2'
      · exfalso
        apply hz₂_nZ₁
        have heq : z₂ = z₁⁻¹ := eq_inv_of_mul_eq_one_right h'
        rw [heq]
        exact Z₁.inv_mem (Subgroup.mem_zpowers z₁)
      · exfalso
        have h'': z₂ = z₁ * z₂ := by simpa [hz₁_sq, mul_assoc] using congrArg (z₁ * ·) h'.symm
        have hz1' : z₁ = 1 := by
          calc z₁ = (z₁ * z₂) * z₂⁻¹ := by group
            _ = z₂ * z₂⁻¹ := by rw [← h'']
            _ = 1 := mul_inv_cancel z₂
        exact hz₁_ne hz1'
      · exfalso
        have hz2' : z₂ = 1 := mul_left_cancel (a := z₁) (by simpa using h')
        exact hz₂_ne_one hz2'
      · rfl
    rw [← Nat.card_congr (Equiv.ofBijective g₂ hg₂_bij), Nat.card_prod,
      Nat.card_eq_fintype_card, Fintype.card_bool]
  have hI₂_norm : I₂.Normal := by
    refine ⟨?_⟩
    rintro _ ⟨a, b, rfl⟩ g
    obtain ⟨c, hc⟩ := hz₂_conj g
    have hg1 : g * (if a then z₁ else 1) * g⁻¹ = if a then z₁ else 1 := by
      cases a
      · simp
      · simp only [↓reduceIte]
        rw [Subgroup.mem_center_iff.mp hz₁C g]
        group
    have hg2 : g * (if b then z₂ else 1) * g⁻¹ ∈ I₂ := by
      cases b
      · simp [I₂.one_mem]
      · simp only [↓reduceIte, hc]
        exact ⟨c, true, by simp [hz₁z₂_comm]⟩
    have hmul : g * ((if a then z₁ else 1) * (if b then z₂ else 1)) * g⁻¹ =
        (g * (if a then z₁ else 1) * g⁻¹) * (g * (if b then z₂ else 1) * g⁻¹) := by group
    rw [hmul, hg1]
    exact I₂.mul_mem (⟨a, false, by simp⟩) hg2
  have hI₂_lt_I : I₂ < I := lt_of_le_of_ne hI₂_le_I fun heq ↦ by
    rw [heq, hIcard] at hI₂_card
    omega
  obtain ⟨z₃, hz₃I_coe, hz₃_nI₂⟩ := Set.exists_of_ssubset hI₂_lt_I
  have hz₃I : z₃ ∈ I := hz₃I_coe
  have hz₃_sq : z₃ * z₃ = 1 := by simpa [sq] using hIea.2 z₃ hz₃I
  have hcommI : ∀ x y : G, x ∈ I → y ∈ I → x * y = y * x := fun x y hx hy ↦
    congrArg Subtype.val (hIea.1.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  let g₃ : Bool × Bool × Bool → ↥I := fun ⟨a, b, c⟩ ↦
    ⟨(if a then z₁ else 1) * (if b then z₂ else 1) * (if c then z₃ else 1), by
      refine I.mul_mem (I.mul_mem ?_ ?_) ?_
      · cases a <;> simp [hz₁I]
      · cases b <;> simp [hz₂I]
      · cases c <;> simp [hz₃I]⟩
  have hg₃_inj : Function.Injective g₃ := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    have h' := congrArg Subtype.val h
    change (if a₁ then z₁ else 1) * (if b₁ then z₂ else 1) * (if c₁ then z₃ else 1) =
      (if a₂ then z₁ else 1) * (if b₂ then z₂ else 1) * (if c₂ then z₃ else 1) at h'
    have hc_eq : c₁ = c₂ := by
      cases c₁ <;> cases c₂
      · rfl
      · exfalso
        simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at h'
        have hmem : z₃ ∈ I₂ := by
          have heq : z₃ = ((if a₂ then z₁ else 1) * (if b₂ then z₂ else 1))⁻¹ *
              ((if a₁ then z₁ else 1) * (if b₁ then z₂ else 1)) := by
            calc z₃ = ((if a₂ then z₁ else 1) * (if b₂ then z₂ else 1))⁻¹ *
                  (((if a₂ then z₁ else 1) * (if b₂ then z₂ else 1)) * z₃) := by group
              _ = _ := by rw [← h']
          rw [heq]
          exact I₂.mul_mem (I₂.inv_mem ⟨a₂, b₂, rfl⟩) ⟨a₁, b₁, rfl⟩
        exact hz₃_nI₂ hmem
      · exfalso
        simp only [↓reduceIte, Bool.false_eq_true, mul_one] at h'
        have hmem : z₃ ∈ I₂ := by
          have heq : z₃ = ((if a₁ then z₁ else 1) * (if b₁ then z₂ else 1))⁻¹ *
              ((if a₂ then z₁ else 1) * (if b₂ then z₂ else 1)) := by
            calc z₃ = ((if a₁ then z₁ else 1) * (if b₁ then z₂ else 1))⁻¹ *
                  (((if a₁ then z₁ else 1) * (if b₁ then z₂ else 1)) * z₃) := by group
              _ = _ := by rw [h']
          rw [heq]
          exact I₂.mul_mem (I₂.inv_mem ⟨a₁, b₁, rfl⟩) ⟨a₂, b₂, rfl⟩
        exact hz₃_nI₂ hmem
      · rfl
    subst hc_eq
    have hab : (if a₁ then z₁ else 1) * (if b₁ then z₂ else 1) =
        (if a₂ then z₁ else 1) * (if b₂ then z₂ else 1) := mul_right_cancel h'
    have hI₂_inj : ∀ x₁ y₁ x₂ y₂ : Bool,
        (if x₁ then z₁ else 1) * (if y₁ then z₂ else 1) =
        (if x₂ then z₁ else 1) * (if y₂ then z₂ else 1) → x₁ = x₂ ∧ y₁ = y₂ := by
      intro x₁ y₁ x₂ y₂ hxy
      cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> simp only [↓reduceIte,
        Bool.false_eq_true, one_mul, mul_one] at hxy
      · exact ⟨rfl, rfl⟩
      · exact absurd hxy.symm hz₂_ne_one
      · exact absurd hxy.symm hz₁_ne
      · exfalso; apply hz₂_nZ₁
        have heq : z₂ = z₁⁻¹ := eq_inv_of_mul_eq_one_right hxy.symm
        exact heq ▸ Z₁.inv_mem (Subgroup.mem_zpowers z₁)
      · exact absurd hxy hz₂_ne_one
      · exact ⟨rfl, rfl⟩
      · exact absurd hxy hz₂_ne_z₁
      · exfalso
        have h'' : z₂ = z₁ * z₂ := by simpa [hz₁_sq, mul_assoc] using congrArg (z₁ * ·) hxy
        exact hz₁_ne (by calc z₁ = (z₁ * z₂) * z₂⁻¹ := by group
          _ = z₂ * z₂⁻¹ := by rw [← h'']
          _ = 1 := mul_inv_cancel z₂)
      · exact absurd hxy hz₁_ne
      · exact absurd hxy.symm hz₂_ne_z₁
      · exact ⟨rfl, rfl⟩
      · exact absurd (mul_left_cancel (a := z₁) (by simpa using hxy.symm)) hz₂_ne_one.symm
      · exfalso; apply hz₂_nZ₁
        have heq : z₂ = z₁⁻¹ := eq_inv_of_mul_eq_one_right hxy
        exact heq ▸ Z₁.inv_mem (Subgroup.mem_zpowers z₁)
      · exfalso
        have h'' : z₂ = z₁ * z₂ := by simpa [hz₁_sq, mul_assoc] using congrArg (z₁ * ·) hxy.symm
        exact hz₁_ne (by calc z₁ = (z₁ * z₂) * z₂⁻¹ := by group
          _ = z₂ * z₂⁻¹ := by rw [← h'']
          _ = 1 := mul_inv_cancel z₂)
      · exact absurd (mul_left_cancel (a := z₁) (by simpa using hxy)) hz₂_ne_one.symm
      · exact ⟨rfl, rfl⟩
    obtain ⟨ha, hb⟩ := hI₂_inj a₁ b₁ a₂ b₂ hab
    subst ha hb
    rfl
  have hg₃_surj : Function.Surjective g₃ := by
    have _ : Fintype (Bool × Bool × Bool) := inferInstance
    have _ : Fintype ↥I := Fintype.ofFinite ↥I
    apply (Fintype.bijective_iff_injective_and_card g₃).mpr ⟨hg₃_inj, ?_⟩ |>.2
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hIcard]
    rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hz₃_conj : ∀ g : G, ∃ b d : Bool,
      g * z₃ * g⁻¹ = z₃ * (if b then z₁ else 1) * (if d then z₂ else 1) := by
    intro g
    have hconj : g * z₃ * g⁻¹ ∈ I := ‹I.Normal›.conj_mem z₃ hz₃I g
    obtain ⟨⟨b, d, e⟩, he⟩ := hg₃_surj ⟨g * z₃ * g⁻¹, hconj⟩
    have hval := congrArg Subtype.val he
    change (if b then z₁ else 1) * (if d then z₂ else 1) * (if e then z₃ else 1) =
      g * z₃ * g⁻¹ at hval
    have he_true : e = true := by
      cases e
      · exfalso
        have hmem : g * z₃ * g⁻¹ ∈ I₂ := hval ▸ ⟨b, d, by simp⟩
        have hz₃_mem : z₃ ∈ I₂ := by
          have hz_eq : z₃ = g⁻¹ * (g * z₃ * g⁻¹) * (g⁻¹)⁻¹ := by group
          rw [hz_eq]
          exact hI₂_norm.conj_mem _ hmem g⁻¹
        exact hz₃_nI₂ hz₃_mem
      · rfl
    subst he_true
    refine ⟨b, d, ?_⟩
    rw [← hval]
    simp only [↓reduceIte]
    have hc13 : (if b then z₁ else 1) * z₃ = z₃ * (if b then z₁ else 1) := by
      cases b <;> simp [(Subgroup.mem_center_iff.mp hz₁C z₃).symm]
    have hc23 : (if d then z₂ else 1) * z₃ = z₃ * (if d then z₂ else 1) := by
      cases d <;> simp [hcommI z₂ z₃ hz₂I hz₃I]
    calc (if b then z₁ else 1) * (if d then z₂ else 1) * z₃
        = (if b then z₁ else 1) * ((if d then z₂ else 1) * z₃) := by group
      _ = (if b then z₁ else 1) * (z₃ * (if d then z₂ else 1)) := by rw [hc23]
      _ = ((if b then z₁ else 1) * z₃) * (if d then z₂ else 1) := by group
      _ = z₃ * (if b then z₁ else 1) * (if d then z₂ else 1) := by rw [hc13]
  let act : G → Bool × Bool × Bool := fun g ↦
    (Classical.choose (hz₂_conj g),
     Classical.choose (hz₃_conj g),
     Classical.choose (Classical.choose_spec (hz₃_conj g)))
  have hact_spec : ∀ g : G,
      g * z₁ * g⁻¹ = z₁ ∧
      g * z₂ * g⁻¹ = z₂ * (if (act g).1 then z₁ else 1) ∧
      g * z₃ * g⁻¹ = z₃ * (if (act g).2.1 then z₁ else 1) * (if (act g).2.2 then z₂ else 1) :=
    fun g ↦ ⟨by calc g * z₁ * g⁻¹ = z₁ * g * g⁻¹ := by rw [(Subgroup.mem_center_iff.mp hz₁C g).symm]
        _ = z₁ := by group,
      Classical.choose_spec (hz₂_conj g),
      Classical.choose_spec (Classical.choose_spec (hz₃_conj g))⟩
  let actQ : (G ⧸ Subgroup.centralizer (I : Set G)) → Bool × Bool × Bool := fun q ↦
    act (Quotient.out q)
  have hact_eq_conj : ∀ g₁ g₂ : G, act g₁ = act g₂ →
      ∀ z ∈ I, g₁ * z * g₁⁻¹ = g₂ * z * g₂⁻¹ := by
    intro g₁ g₂ h12 z hzI
    obtain ⟨⟨a, b, c⟩, habc⟩ := hg₃_surj ⟨z, hzI⟩
    have hz_eq : z = (if a then z₁ else 1) * (if b then z₂ else 1) * (if c then z₃ else 1) :=
      (congrArg Subtype.val habc).symm
    have h₁ := hact_spec g₁
    have h₂ := hact_spec g₂
    have ha1 : (act g₁).1 = (act g₂).1 := congrArg Prod.fst h12
    have hb1 : (act g₁).2.1 = (act g₂).2.1 := congrArg (fun p ↦ p.2.1) h12
    have hc1 : (act g₁).2.2 = (act g₂).2.2 := congrArg (fun p ↦ p.2.2) h12
    have hz1 : g₁ * (if a then z₁ else 1) * g₁⁻¹ = g₂ * (if a then z₁ else 1) * g₂⁻¹ := by
      cases a <;> simp [h₁.1, h₂.1]
    have hz2 : g₁ * (if b then z₂ else 1) * g₁⁻¹ = g₂ * (if b then z₂ else 1) * g₂⁻¹ := by
      cases b <;> simp [h₁.2.1, h₂.2.1, ha1]
    have hz3 : g₁ * (if c then z₃ else 1) * g₁⁻¹ = g₂ * (if c then z₃ else 1) * g₂⁻¹ := by
      cases c <;> simp [h₁.2.2, h₂.2.2, hb1, hc1]
    rw [hz_eq]
    calc g₁ * ((if a then z₁ else 1) * (if b then z₂ else 1) * (if c then z₃ else 1)) * g₁⁻¹
        = (g₁ * (if a then z₁ else 1) * g₁⁻¹) * (g₁ * (if b then z₂ else 1) * g₁⁻¹) *
            (g₁ * (if c then z₃ else 1) * g₁⁻¹) := by group
      _ = (g₂ * (if a then z₁ else 1) * g₂⁻¹) * (g₂ * (if b then z₂ else 1) * g₂⁻¹) *
            (g₂ * (if c then z₃ else 1) * g₂⁻¹) := by rw [hz1, hz2, hz3]
      _ = g₂ * ((if a then z₁ else 1) * (if b then z₂ else 1) * (if c then z₃ else 1)) * g₂⁻¹ := by
            group
  have hactQ_inj : Function.Injective actQ := by
    intro q₁ q₂ hq
    have hconj := hact_eq_conj (Quotient.out q₁) (Quotient.out q₂) hq
    have hC : (Quotient.out q₂)⁻¹ * (Quotient.out q₁) ∈ Subgroup.centralizer (I : Set G) := by
      intro z hzI
      have h := hconj z hzI
      calc z * ((Quotient.out q₂)⁻¹ * Quotient.out q₁)
          = (Quotient.out q₂)⁻¹ * (Quotient.out q₂ * z * (Quotient.out q₂)⁻¹) *
              Quotient.out q₁ := by group
        _ = (Quotient.out q₂)⁻¹ * (Quotient.out q₁ * z * (Quotient.out q₁)⁻¹) *
              Quotient.out q₁ := by rw [h]
        _ = (Quotient.out q₂)⁻¹ * Quotient.out q₁ * z := by group
    have hmk_eq : (QuotientGroup.mk (Quotient.out q₁) :
        G ⧸ Subgroup.centralizer (I : Set G)) = QuotientGroup.mk (Quotient.out q₂) :=
      (QuotientGroup.eq.mpr hC).symm
    simpa [Quotient.out_eq] using hmk_eq
  have hactQ_surj : Function.Surjective actQ := by
    have _ : Fintype (G ⧸ Subgroup.centralizer (I : Set G)) := Fintype.ofFinite _
    have _ : Fintype (Bool × Bool × Bool) := inferInstance
    apply (Fintype.bijective_iff_injective_and_card actQ).mpr ⟨hactQ_inj, ?_⟩ |>.2
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hCcard]
    rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool]
  obtain ⟨q₁, hq₁⟩ := hactQ_surj (true, false, false)
  obtain ⟨q₂, hq₂⟩ := hactQ_surj (false, false, true)
  let g₁ := Quotient.out q₁
  let g₂ := Quotient.out q₂
  have h1 := hact_spec g₁
  have h2 := hact_spec g₂
  have ha1 : (act g₁).1 = true := congrArg Prod.fst hq₁
  have hb1 : (act g₁).2.1 = false := congrArg (fun p ↦ p.2.1) hq₁
  have hc1 : (act g₁).2.2 = false := congrArg (fun p ↦ p.2.2) hq₁
  have ha2 : (act g₂).1 = false := congrArg Prod.fst hq₂
  have hb2 : (act g₂).2.1 = false := congrArg (fun p ↦ p.2.1) hq₂
  have hc2 : (act g₂).2.2 = true := congrArg (fun p ↦ p.2.2) hq₂
  have hg₁_z₁ : g₁ * z₁ * g₁⁻¹ = z₁ := h1.1
  have hg₁_z₂ : g₁ * z₂ * g₁⁻¹ = z₂ * z₁ := by simpa [ha1] using h1.2.1
  have hg₁_z₃ : g₁ * z₃ * g₁⁻¹ = z₃ := by simpa [hb1, hc1] using h1.2.2
  have hg₂_z₁ : g₂ * z₁ * g₂⁻¹ = z₁ := h2.1
  have hg₂_z₂ : g₂ * z₂ * g₂⁻¹ = z₂ := by simpa [ha2] using h2.2.1
  have hg₂_z₃ : g₂ * z₃ * g₂⁻¹ = z₃ * z₂ := by simpa [hb2, hc2] using h2.2.2
  refine ⟨g₁ * g₂, fun hC ↦ ?_⟩
  have hconj12 : (g₁ * g₂) * z₃ * (g₁ * g₂)⁻¹ = z₃ * (z₂ * z₁) := by
    calc (g₁ * g₂) * z₃ * (g₁ * g₂)⁻¹
        = g₁ * (g₂ * z₃ * g₂⁻¹) * g₁⁻¹ := by group
      _ = g₁ * (z₃ * z₂) * g₁⁻¹ := by rw [hg₂_z₃]
      _ = (g₁ * z₃ * g₁⁻¹) * (g₁ * z₂ * g₁⁻¹) := by group
      _ = z₃ * (z₂ * z₁) := by rw [hg₁_z₃, hg₁_z₂]
  have hconj_sq : (g₁ * g₂) ^ 2 * z₃ * ((g₁ * g₂) ^ 2)⁻¹ = z₃ * z₁ := by
    have hmul : (g₁ * g₂) * (z₂ * z₁) * (g₁ * g₂)⁻¹ = z₂ := by
      calc (g₁ * g₂) * (z₂ * z₁) * (g₁ * g₂)⁻¹
          = g₁ * ((g₂ * z₂ * g₂⁻¹) * (g₂ * z₁ * g₂⁻¹)) * g₁⁻¹ := by group
        _ = (g₁ * z₂ * g₁⁻¹) * (g₁ * z₁ * g₁⁻¹) := by rw [hg₂_z₂, hg₂_z₁]; group
        _ = (z₂ * z₁) * z₁ := by rw [hg₁_z₂, hg₁_z₁]
        _ = z₂ * (z₁ * z₁) := by group
        _ = z₂ := by rw [hz₁_sq, mul_one]
    calc (g₁ * g₂) ^ 2 * z₃ * ((g₁ * g₂) ^ 2)⁻¹
        = (g₁ * g₂) * ((g₁ * g₂) * z₃ * (g₁ * g₂)⁻¹) * (g₁ * g₂)⁻¹ := by rw [sq]; group
      _ = (g₁ * g₂) * (z₃ * (z₂ * z₁)) * (g₁ * g₂)⁻¹ := by rw [hconj12]
      _ = ((g₁ * g₂) * z₃ * (g₁ * g₂)⁻¹) * ((g₁ * g₂) * (z₂ * z₁) * (g₁ * g₂)⁻¹) := by group
      _ = (z₃ * (z₂ * z₁)) * z₂ := by rw [hconj12, hmul]
      _ = z₃ * (z₂ * (z₁ * z₂)) := by group
      _ = z₃ * (z₂ * (z₂ * z₁)) := by rw [hz₁z₂_comm]
      _ = z₃ * ((z₂ * z₂) * z₁) := by group
      _ = z₃ * z₁ := by rw [hz₂_sq, one_mul]
  have heq : z₃ * z₁ = z₃ := by
    calc z₃ * z₁ = (g₁ * g₂) ^ 2 * z₃ * ((g₁ * g₂) ^ 2)⁻¹ := hconj_sq.symm
      _ = z₃ * (g₁ * g₂) ^ 2 * ((g₁ * g₂) ^ 2)⁻¹ := by rw [hC z₃ hz₃I]
      _ = z₃ := by group
  exact hz₁_ne (mul_left_cancel (heq.trans (mul_one z₃).symm))


end Papers.arxiv_2201_07504
