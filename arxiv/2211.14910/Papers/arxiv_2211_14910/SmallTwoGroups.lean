module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Burrell, William Cocke, Ryan
   McCulloch, "On groups with few subgroups not in the Chermak-Delgado lattice",
   arXiv:2211.14910, https://arxiv.org/abs/2211.14910, DOI:
   https://doi.org/10.1007/s40598-023-00237-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.ChermakDelgado.Basic
public import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import PaperLib.GroupTheory.Finite.ChermakDelgado.ProductHeight
import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.NormalAbelian
import Mathlib.GroupTheory.Perm.Cycle.Type
import Papers.arxiv_2211_14910.NilpotentReduction
import Papers.arxiv_2211_14910.Preliminaries
import Papers.arxiv_2211_14910.Recognition
import TauCeti.GroupTheory.Commutator

/-!
# Structural Classifications of Groups of Orders $8$ and $16$

This module proves elementary structural classifications of finite $2$-groups of orders $8$ and
$16$ satisfying the subgroup conditions of `lem: lt5_conds` in Burrell–Cocke–McCulloch
(`arXiv:2211.14910v1`), purely under standard Lean axioms without SmallGroups tables:

1. **Order $8$**: every group of order $8$ with at most $4$ subgroups of order $2$ is isomorphic
   to $C_8$, $C_4 \times C_2$, or $Q_8$ (`order_8_cond_classification`).
2. **Order $16$**: every finite group $K$ of order $16$ with at most $4$ subgroups of order $2$,
   a central order-$2$ subgroup $Z \le Z(K)$ missed by at most $1$ subgroup of order $\ge 4$, and
   $\top \in \mathcal{CD}(K)$ is isomorphic to $C_{16}$, $C_8 \times C_2$, $\mathrm{Mod}_{2, 1}$,
   or $Q_8 \times C_2$ (`order_16_cond_classification`).

## Main declarations

- `Papers.arxiv_2211_14910.order_8_cond_classification`: classification at order $8$.
- `Papers.arxiv_2211_14910.order_16_cond_classification`: classification at order $16$.

## Source correspondence

- `computation_conditions.tex` (`lem: lt5_conds`,
  `arXiv:2211.14910v1`) and `alternative_proofs.tex` (base cases
  of the $2$-group classification): `order_8_cond_classification`, `order_16_cond_classification`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_14910

open scoped commutatorElement

/-! ### 1. Common Structural Helpers for Small $2$-Groups -/

section Helpers

/-- Commutativity is preserved across group isomorphisms. -/
theorem isMulCommutative_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsMulCommutative G ↔ IsMulCommutative H :=
  ⟨fun _ ↦ ⟨⟨fun a b ↦ e.symm.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩,
   fun _ ↦ ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩⟩

private lemma isMulCommutative_of_forall_sq_eq_one {G : Type*} [Group G]
    (hsq : ∀ g : G, g ^ 2 = 1) : IsMulCommutative G := by
  have hinv : ∀ g : G, g⁻¹ = g := fun g ↦ inv_eq_of_mul_eq_one_right (sq g ▸ hsq g)
  exact ⟨⟨fun a b ↦ by
    calc a * b = (a * b)⁻¹ := (hinv _).symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
      _ = b * a := by rw [hinv, hinv]⟩⟩

private lemma even_natCard_sq_eq_one {G : Type*} [Group G] [Finite G]
    (heven : 2 ∣ Nat.card G) : 2 ∣ Nat.card {g : G // g ^ 2 = 1} := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ := Fintype.ofFinite G
  let f : Function.End G := (·⁻¹)
  have hf2 : f ^ 2 ^ 1 = 1 := by
    funext g
    change g⁻¹⁻¹ = g
    exact inv_inv g
  have hmod := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hf2
  have hfix : Fintype.card f.fixedPoints = Nat.card {g : G // g ^ 2 = 1} := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun ⟨g, hg⟩ ↦ ⟨g, by
          change g⁻¹ = g at hg
          rw [sq, ← inv_eq_iff_mul_eq_one]; exact hg⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨g, inv_eq_of_mul_eq_one_right (sq g ▸ hg)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [← Nat.card_eq_fintype_card, hfix] at hmod
  exact Nat.dvd_of_mod_eq_zero (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr heven))

/-- In an even-order finite group with at most $4$ subgroups of order $2$, there are at most $4$
solutions to $g^2 = 1$. -/
theorem natCard_sq_eq_one_le_four {G : Type*} [Group G] [Finite G]
    (heven : 2 ∣ Nat.card G)
    (hord2 : Nat.card {H : Subgroup G // Nat.card H = 2} ≤ 4) :
    Nat.card {g : G // g ^ 2 = 1} ≤ 4 := by
  have h1 := natCard_sq_eq_one_eq G
  have h2 := even_natCard_sq_eq_one heven
  omega

/-- Every element of a non-cyclic finite group of order $4$ satisfies $g^2 = 1$. -/
theorem sq_eq_one_of_not_isCyclic_card_four {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 4) (hnc : ¬ IsCyclic G) (g : G) : g ^ 2 = 1 := by
  have h4 : Nat.card G = 2 ^ 2 := by omega
  obtain ⟨r, hr_le, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (h4 ▸ orderOf_dvd_natCard g)
  have hr1 : r ≤ 1 := by
    by_contra hgt
    have hr2 : r = 2 := by omega
    exact hnc (isCyclic_of_orderOf_eq_card g (by rw [hr, hr2, hcard]; decide))
  exact orderOf_dvd_iff_pow_eq_one.mp (hr ▸ by simpa using Nat.pow_dvd_pow 2 hr1)

private lemma eq_sq_of_mem_zpowers_orderOf_four {G : Type*} [Group G] {u z : G}
    (hu : orderOf u = 4) (hz : z ∈ Subgroup.zpowers u) (hz1 : z ≠ 1) (hz2 : z ^ 2 = 1) :
    z = u ^ 2 := by
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  have hz2' : u ^ (m * 2) = 1 := by rwa [zpow_mul, zpow_ofNat]
  have hdvd : (4 : ℤ) ∣ m * 2 := by
    rw [show (4 : ℤ) = (orderOf u : ℕ) by rw [hu]; rfl]
    exact orderOf_dvd_iff_zpow_eq_one.mpr hz2'
  have hnot4 : ¬ (4 : ℤ) ∣ m := fun h4 ↦ hz1 <| by
    rw [show (4 : ℤ) = (orderOf u : ℕ) by rw [hu]; rfl] at h4
    exact orderOf_dvd_iff_zpow_eq_one.mp h4
  obtain ⟨k, hk⟩ := hdvd
  have hm_even : (2 : ℤ) ∣ m := ⟨k, by omega⟩
  obtain ⟨t, rfl⟩ := hm_even
  have ht_odd : ∃ q : ℤ, t = 2 * q + 1 := ⟨t / 2, by omega⟩
  obtain ⟨q, rfl⟩ := ht_odd
  have hu4 : u ^ (4 : ℤ) = 1 := by rw [zpow_ofNat, ← hu, pow_orderOf_eq_one]
  calc u ^ (2 * (2 * q + 1)) = u ^ (4 * q + 2) := by ring_nf
    _ = (u ^ (4 : ℤ)) ^ q * u ^ (2 : ℤ) := by rw [zpow_add, zpow_mul]
    _ = u ^ 2 := by rw [hu4, one_zpow, one_mul, zpow_ofNat]

/-- An abelian group of order $2^n$ ($n \ge 2$) with at most $4$ subgroups of order $2$ is cyclic
or isomorphic to $C_{2^a} \times C_{2^b}$ with $1 \le b \le a$ and $b + a = n$. -/
theorem comm_rank_le_two_two_pow {K : Type*} [Group K] [IsMulCommutative K] {n : ℕ}
    (hn : 2 ≤ n) (hcard : Nat.card K = 2 ^ n)
    (hord2 : Nat.card {H : Subgroup K // Nat.card H = 2} ≤ 4) :
    Nonempty (K ≃* Multiplicative (ZMod (2 ^ n))) ∨
      ∃ b a : ℕ, 1 ≤ b ∧ b ≤ a ∧ b + a = n ∧
        Nonempty (K ≃* Multiplicative (ZMod (2 ^ a)) × Multiplicative (ZMod (2 ^ b))) := by
  let _ : CommGroup K := { mul_comm := mul_comm' }
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hcard]; exact one_lt_pow₀ (by decide : 1 < 2) (by omega))
  by_cases hcyc : IsCyclic K
  · left
    have hinvK : CommGroup.invariantFactors K = [2 ^ n] := by
      rw [CommGroup.invariantFactors_eq_singleton_card_of_isCyclic, hcard]
    have : NeZero (2 ^ n) := ⟨pow_ne_zero _ two_ne_zero⟩
    have : Nontrivial (Multiplicative (ZMod (2 ^ n))) :=
      Finite.one_lt_card_iff_nontrivial.mp (by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
        exact one_lt_pow₀ (by decide : 1 < 2) (by omega))
    have hinvZ : CommGroup.invariantFactors (Multiplicative (ZMod (2 ^ n))) = [2 ^ n] := by
      rw [CommGroup.invariantFactors_eq_singleton_card_of_isCyclic,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact CommGroup.nonempty_mulEquiv_iff_invariantFactors_eq.mpr (hinvK.trans hinvZ.symm)
  · right
    set d := CommGroup.invariantFactors K
    have hd := CommGroup.isInvariantFactorChain_invariantFactors K
    have hlen2 : 2 ≤ d.length := by
      by_contra hlt; dsimp only [d] at hlt
      exact hcyc (CommGroup.isCyclic_iff_length_invariantFactors_le_one.mpr (by omega))
    have hd_prod : d.prod = 2 ^ n := (CommGroup.prod_invariantFactors K).trans hcard
    have he_ex : ∀ i : Fin d.length, ∃ e : ℕ, 1 ≤ e ∧ d[i] = 2 ^ e := fun i ↦ by
      obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (hd_prod ▸ List.dvd_prod (List.getElem_mem i.2))
      have hgt1 := hd.one_lt (List.getElem_mem i.2)
      have he1 : 1 ≤ e := by
        by_contra he0
        have : e = 0 := by omega
        subst this; rw [pow_zero] at he; rw [he] at hgt1; omega
      exact ⟨e, he1, he⟩
    let e : Fin d.length → ℕ := fun i ↦ (he_ex i).choose
    have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (he_ex i).choose_spec.1
    have he_eq : ∀ i, d[i] = 2 ^ e i := fun i ↦ (he_ex i).choose_spec.2
    obtain ⟨eInv⟩ := CommGroup.nonempty_mulEquiv_invariantFactors K
    let eK : K ≃* ∀ i : Fin d.length, Multiplicative (ZMod (2 ^ e i)) := eInv.trans
      { toFun := fun f i ↦ Multiplicative.ofAdd (ZMod.ringEquivCongr (he_eq i)
          (Multiplicative.toAdd (f i)))
        invFun := fun f i ↦ Multiplicative.ofAdd ((ZMod.ringEquivCongr (he_eq i)).symm
          (Multiplicative.toAdd (f i)))
        left_inv := fun f ↦ funext fun i ↦ Multiplicative.toAdd.injective (by simp)
        right_inv := fun f ↦ funext fun i ↦ Multiplicative.toAdd.injective (by simp)
        map_mul' := fun f g ↦ funext fun i ↦ Multiplicative.toAdd.injective (by simp) }
    have hlen_le : d.length ≤ 2 := by
      by_contra hgt
      have hpow_card : Nat.card {g : K // g ^ 2 = 1} = 2 ^ d.length := by
        rw [natCard_pow_eq_one_congr eK 2]
        exact natCard_pow_prime_eq_one_pi_zmod Nat.prime_two e he_pos
      have hsq := natCard_sq_eq_one_eq K
      rw [hpow_card] at hsq
      have h8 : 8 ≤ 2 ^ d.length := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ d.length := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hlen_eq : (CommGroup.invariantFactors K).length = 2 := by
      dsimp only [d] at hlen2 hlen_le; omega
    rcases hd_list : CommGroup.invariantFactors K with _ | ⟨u, _ | ⟨v, _ | _⟩⟩
    · simp [hd_list] at hlen_eq
    · simp [hd_list] at hlen_eq
    · obtain ⟨hu1, huv, hv_chain⟩ := AddCommGroup.isInvariantFactorChain_cons_cons_iff.mp
        (hd_list ▸ CommGroup.isInvariantFactorChain_invariantFactors K)
      have hv1 : 1 < v := AddCommGroup.isInvariantFactorChain_singleton_iff.mp hv_chain
      have hprod_uv : u * v = 2 ^ n := by
        simpa [hd_list] using (CommGroup.prod_invariantFactors K).trans hcard
      obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨v, hprod_uv.symm⟩
      obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        ⟨2 ^ b, by rw [mul_comm]; exact hprod_uv.symm⟩
      have hb1 : 1 ≤ b := by
        by_contra hb0; have : b = 0 := by omega
        subst this; omega
      have ha1 : 1 ≤ a := by
        by_contra ha0; have : a = 0 := by omega
        subst this; omega
      have hba : b ≤ a := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp huv
      have hsum : b + a = n :=
        Nat.pow_right_injective (by decide : 2 ≤ 2)
          (show 2 ^ (b + a) = 2 ^ n by rw [pow_add]; exact hprod_uv)
      obtain ⟨eUV⟩ := (CommGroup.invariantFactors_eq_iff.mp hd_list).2
      let eProd : (∀ i : Fin [2 ^ b, 2 ^ a].length, Multiplicative (ZMod [2 ^ b, 2 ^ a][i])) ≃*
          Multiplicative (ZMod (2 ^ a)) × Multiplicative (ZMod (2 ^ b)) :=
        { toFun := fun f ↦ (f ⟨1, by simp⟩, f ⟨0, by simp⟩)
          invFun := fun p i ↦ match i with | ⟨0, _⟩ => p.2 | ⟨1, _⟩ => p.1
          left_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by
            rcases i with _ | _ | i <;> [rfl; rfl; simp at hi]
          right_inv := fun ⟨_, _⟩ ↦ rfl
          map_mul' := fun _ _ ↦ rfl }
      exact ⟨b, a, hb1, hba, hsum, ⟨eUV.trans eProd⟩⟩
    · simp [hd_list] at hlen_eq

/-- Condition 2) of `lem: lt5_conds` at $p = 2$ transfers across group isomorphisms. -/
theorem cond2_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (h : ∃ Z : Subgroup G, Z ≤ Subgroup.center G ∧ Nat.card Z = 2 ∧
      Nat.card {L : Subgroup G // 4 ≤ Nat.card L ∧ ¬ Z < L} ≤ 1) :
    ∃ Z : Subgroup H, Z ≤ Subgroup.center H ∧ Nat.card Z = 2 ∧
      Nat.card {L : Subgroup H // 4 ≤ Nat.card L ∧ ¬ Z < L} ≤ 1 := by
  obtain ⟨Z, hZc, hZ2, hcard⟩ := h
  refine ⟨Z.map e.toMonoidHom, fun y hy ↦ ?_, ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hy
    exact Subgroup.mem_center_iff.mpr fun g ↦ by
      have hc := Subgroup.mem_center_iff.mp (hZc hx) (e.symm g)
      simpa using congrArg e hc
  · rw [Nat.card_congr (Z.equivMapOfInjective e.toMonoidHom e.injective).toEquiv.symm, hZ2]
  · let eqv : {L : Subgroup G // 4 ≤ Nat.card L ∧ ¬ Z < L} ≃
        {L : Subgroup H // 4 ≤ Nat.card L ∧ ¬ Z.map e.toMonoidHom < L} :=
      Equiv.subtypeEquiv e.mapSubgroup.toEquiv fun L ↦ by
        change (4 ≤ Nat.card L ∧ ¬ Z < L) ↔
          (4 ≤ Nat.card (L.map e.toMonoidHom) ∧ ¬ Z.map e.toMonoidHom < L.map e.toMonoidHom)
        rw [Nat.card_congr (L.equivMapOfInjective e.toMonoidHom e.injective).toEquiv]
        exact and_congr_right fun _ ↦ not_congr e.mapSubgroup.lt_iff_lt.symm
    rwa [← Nat.card_congr eqv]

/-- No product $C_{2^a} \times C_{2^b}$ with $a, b \ge 2$ satisfies condition 2) of
`lem: lt5_conds` at $p = 2$. -/
theorem not_cond2_prod_two_pow {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hcond2 : ∃ Z : Subgroup (Multiplicative (ZMod (2 ^ a)) × Multiplicative (ZMod (2 ^ b))),
      Z ≤ Subgroup.center _ ∧ Nat.card Z = 2 ∧
      Nat.card {H : Subgroup (Multiplicative (ZMod (2 ^ a)) × Multiplicative (ZMod (2 ^ b))) //
        4 ≤ Nat.card H ∧ ¬ Z < H} ≤ 1) : False := by
  let G := Multiplicative (ZMod (2 ^ a)) × Multiplicative (ZMod (2 ^ b))
  have : NeZero (2 ^ a) := ⟨pow_ne_zero _ two_ne_zero⟩
  have : NeZero (2 ^ b) := ⟨pow_ne_zero _ two_ne_zero⟩
  have hfinSub : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  obtain ⟨Z, -, hZ2, hZ_le1⟩ := hcond2
  have hZ_nt : Nontrivial Z := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨z, hzZ⟩, hz1'⟩ := exists_ne (1 : Z)
  have hz1 : z ≠ 1 := fun h ↦ hz1' (Subtype.ext h)
  have hz2 : z ^ 2 = 1 := by
    have hp := pow_card_eq_one' (x := (⟨z, hzZ⟩ : Z))
    rw [hZ2] at hp; exact congrArg Subtype.val hp
  let x₁ : G := (Multiplicative.ofAdd ((2 ^ (a - 2) : ℕ) : ZMod (2 ^ a)), 1)
  let x₂ : G := (1, Multiplicative.ofAdd ((2 ^ (b - 2) : ℕ) : ZMod (2 ^ b)))
  let x₃ : G := x₁ * x₂
  have hpow_ne : ∀ {k : ℕ}, 2 ≤ k →
      ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) ≠ 0 := fun {k} hk h0 ↦ by
    have hd := (ZMod.natCast_eq_zero_iff (2 ^ (k - 1)) (2 ^ k)).mp h0
    have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hd
    omega
  have hpow_eq : ∀ {k : ℕ}, 2 ≤ k →
      (Multiplicative.ofAdd ((2 ^ (k - 2) : ℕ) : ZMod (2 ^ k))) ^ 2 =
        Multiplicative.ofAdd ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) := fun {k} hk ↦
    Multiplicative.toAdd.injective (by
      simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, Nat.cast_ofNat]
      rw [show (2 : ZMod (2 ^ k)) * ((2 ^ (k - 2) : ℕ) : ZMod (2 ^ k)) =
        ((2 * 2 ^ (k - 2) : ℕ) : ZMod (2 ^ k)) by push_cast; rfl,
        ← pow_succ', show k - 2 + 1 = k - 1 by omega])
  have hpow4 : ∀ {k : ℕ}, 2 ≤ k →
      (Multiplicative.ofAdd ((2 ^ (k - 2) : ℕ) : ZMod (2 ^ k))) ^ 4 = 1 := fun {k} hk ↦
    Multiplicative.toAdd.injective (by
      simp only [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, Nat.cast_ofNat]
      rw [show (4 : ZMod (2 ^ k)) * ((2 ^ (k - 2) : ℕ) : ZMod (2 ^ k)) =
        ((2 ^ 2 * 2 ^ (k - 2) : ℕ) : ZMod (2 ^ k)) by push_cast; ring,
        ← pow_add, show 2 + (k - 2) = k by omega, ZMod.natCast_self])
  have hx1_sq : x₁ ^ 2 = (Multiplicative.ofAdd ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)), 1) :=
    Prod.ext (hpow_eq ha) (one_pow 2)
  have hx2_sq : x₂ ^ 2 = (1, Multiplicative.ofAdd ((2 ^ (b - 1) : ℕ) : ZMod (2 ^ b))) :=
    Prod.ext (one_pow 2) (hpow_eq hb)
  have hx3_sq : x₃ ^ 2 = x₁ ^ 2 * x₂ ^ 2 := mul_pow x₁ x₂ 2
  have hx1_ord : orderOf x₁ = 4 := by
    have h4 : x₁ ^ (2 ^ 2) = 1 := Prod.ext (hpow4 ha) (one_pow 4)
    have h2 : x₁ ^ 2 ≠ 1 := fun h ↦ hpow_ne ha (Multiplicative.ofAdd.injective
      (by simpa [hx1_sq] using congrArg Prod.fst h))
    obtain ⟨r, hr, hreq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h4)
    have hr2 : r = 2 := by
      by_contra hne
      exact h2 (orderOf_dvd_iff_pow_eq_one.mp
        (hreq ▸ by simpa using Nat.pow_dvd_pow 2 (by omega : r ≤ 1)))
    rw [hreq, hr2]; decide
  have hx2_ord : orderOf x₂ = 4 := by
    have h4 : x₂ ^ (2 ^ 2) = 1 := Prod.ext (one_pow 4) (hpow4 hb)
    have h2 : x₂ ^ 2 ≠ 1 := fun h ↦ hpow_ne hb (Multiplicative.ofAdd.injective
      (by simpa [hx2_sq] using congrArg Prod.snd h))
    obtain ⟨r, hr, hreq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h4)
    have hr2 : r = 2 := by
      by_contra hne
      exact h2 (orderOf_dvd_iff_pow_eq_one.mp
        (hreq ▸ by simpa using Nat.pow_dvd_pow 2 (by omega : r ≤ 1)))
    rw [hreq, hr2]; decide
  have hx3_ord : orderOf x₃ = 4 := by
    have hx1_4 : x₁ ^ (2 ^ 2) = 1 := Prod.ext (hpow4 ha) (one_pow 4)
    have hx2_4 : x₂ ^ (2 ^ 2) = 1 := Prod.ext (one_pow 4) (hpow4 hb)
    have h4 : x₃ ^ (2 ^ 2) = 1 := by rw [mul_pow, hx1_4, hx2_4, one_mul]
    have hx3_sq' : x₃ ^ 2 = (Multiplicative.ofAdd ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)),
        Multiplicative.ofAdd ((2 ^ (b - 1) : ℕ) : ZMod (2 ^ b))) := by
      rw [hx3_sq, hx1_sq, hx2_sq]
      exact Prod.ext (mul_one _) (one_mul _)
    have h2 : x₃ ^ 2 ≠ 1 := fun h ↦ hpow_ne ha <| Multiplicative.ofAdd.injective <| by
      rw [hx3_sq'] at h
      exact congrArg Prod.fst h
    obtain ⟨r, hr, hreq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h4)
    have hr2 : r = 2 := by
      by_contra hne
      exact h2 (orderOf_dvd_iff_pow_eq_one.mp
        (hreq ▸ by simpa using Nat.pow_dvd_pow 2 (by omega : r ≤ 1)))
    rw [hreq, hr2]; decide
  have hx3_sq' : x₃ ^ 2 = (Multiplicative.ofAdd ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)),
      Multiplicative.ofAdd ((2 ^ (b - 1) : ℕ) : ZMod (2 ^ b))) := by
    rw [hx3_sq, hx1_sq, hx2_sq]
    exact Prod.ext (mul_one _) (one_mul _)
  let xs : Fin 3 → G
    | 0 => x₁
    | 1 => x₂
    | 2 => x₃
  have hxs_ord : ∀ i, orderOf (xs i) = 4 := fun i ↦ by fin_cases i <;> assumption
  have hxs_sq_inj : Function.Injective (fun i : Fin 3 ↦ (xs i) ^ 2) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso
      dsimp only [xs] at hij
      have hfst := congrArg Prod.fst hij
      have hsnd := congrArg Prod.snd hij
      simp only [hx3_sq', hx1_sq, hx2_sq] at hfst hsnd
      first
        | exact hpow_ne ha (Multiplicative.ofAdd.injective hfst)
        | exact hpow_ne ha (Multiplicative.ofAdd.injective hfst.symm)
        | exact hpow_ne hb (Multiplicative.ofAdd.injective hsnd)
        | exact hpow_ne hb (Multiplicative.ofAdd.injective hsnd.symm)
  have hH_inj : Function.Injective (fun i : Fin 3 ↦ Subgroup.zpowers (xs i)) := by
    intro i j hij
    have hmem : (xs i) ^ 2 ∈ Subgroup.zpowers (xs j) := by
      dsimp only at hij
      rw [← hij]
      exact pow_mem (Subgroup.mem_zpowers _) 2
    have hne1 : (xs i) ^ 2 ≠ 1 := fun h0 ↦ by
      have hdvd := orderOf_dvd_of_pow_eq_one h0
      rw [hxs_ord i] at hdvd; omega
    have hsq1 : ((xs i) ^ 2) ^ 2 = 1 := by
      rw [← pow_mul, show 2 * 2 = 4 by decide, ← hxs_ord i, pow_orderOf_eq_one]
    exact hxs_sq_inj (eq_sq_of_mem_zpowers_orderOf_four (hxs_ord j) hmem hne1 hsq1)
  have hsub_le1 : Subsingleton {H : Subgroup G // 4 ≤ Nat.card H ∧ ¬ Z < H} :=
    Finite.card_le_one_iff_subsingleton.mp hZ_le1
  have hmiss : ∀ i j : Fin 3, i ≠ j → ¬ Z < Subgroup.zpowers (xs i) →
      ¬ Z < Subgroup.zpowers (xs j) → False := fun i j hij hi hj ↦ by
    have hc : ∀ k : Fin 3, 4 ≤ Nat.card (Subgroup.zpowers (xs k)) := fun k ↦ by
      rw [Nat.card_zpowers, hxs_ord k]
    have heq := congrArg Subtype.val
      (hsub_le1.elim ⟨Subgroup.zpowers (xs i), hc i, hi⟩ ⟨Subgroup.zpowers (xs j), hc j, hj⟩)
    exact hij (hH_inj heq)
  have hhit : ∀ i j : Fin 3, i ≠ j → Z < Subgroup.zpowers (xs i) →
      Z < Subgroup.zpowers (xs j) → False := fun i j hij hi hj ↦ by
    have h1 := eq_sq_of_mem_zpowers_orderOf_four (hxs_ord i) (hi.le hzZ) hz1 hz2
    have h2 := eq_sq_of_mem_zpowers_orderOf_four (hxs_ord j) (hj.le hzZ) hz1 hz2
    exact hij (hxs_sq_inj (h1.symm.trans h2))
  by_cases h0 : Z < Subgroup.zpowers (xs 0)
  · by_cases h1 : Z < Subgroup.zpowers (xs 1)
    · exact hhit 0 1 (by decide) h0 h1
    · by_cases h2 : Z < Subgroup.zpowers (xs 2)
      · exact hhit 0 2 (by decide) h0 h2
      · exact hmiss 1 2 (by decide) h1 h2
  · by_cases h1 : Z < Subgroup.zpowers (xs 1)
    · by_cases h2 : Z < Subgroup.zpowers (xs 2)
      · exact hhit 1 2 (by decide) h1 h2
      · exact hmiss 0 2 (by decide) h0 h2
    · exact hmiss 0 1 (by decide) h0 h1

/-- A nonabelian $2$-group of order $2^n$ ($n \ge 3$) with at most $4$ subgroups of order $2$ and a
cyclic maximal subgroup is isomorphic to $\mathrm{Mod}_{2, n-3}$ (with $n \ge 4$) or
$Q_{2^n}$. -/
theorem nonabelian_cyclic_maximal_two_pow {K : Type*} [Group K] {n : ℕ} (hn : 3 ≤ n)
    (hcard : Nat.card K = 2 ^ n) (hnc : ¬ IsMulCommutative K)
    (hord2 : Nat.card {H : Subgroup K // Nat.card H = 2} ≤ 4)
    (hcyc : ∃ A : Subgroup K, IsCyclic A ∧ A.index = 2) :
    (4 ≤ n ∧ Nonempty (K ≃* ModularMaximalCyclicGroup 2 (n - 3))) ∨
      Nonempty (K ≃* QuaternionGroup (2 ^ (n - 2))) := by
  obtain ⟨A, hAcyc, hAidx⟩ := hcyc
  have hncyc : ¬ IsCyclic K := fun hc ↦ hnc IsCyclic.isMulCommutative
  rcases IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two hcard hncyc hAidx with
    hAb | ⟨hn4, hMod⟩ | ⟨_, hD⟩ | ⟨_, hQ⟩ | ⟨hn4, hSD⟩
  · obtain ⟨e⟩ := hAb
    exact absurd ((isMulCommutative_congr e).mpr inferInstance) hnc
  · exact Or.inl ⟨hn4, hMod⟩
  · exfalso
    obtain ⟨eD⟩ := hD
    have hD_eq : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
    have hD_ord2 := dihedral_natCard_order_two_subgroups_even
      (m := 2 ^ (n - 2)) (pow_ne_zero _ two_ne_zero)
    rw [← hD_eq, ← natCard_order_prime_subgroups_congr eD 2] at hD_ord2
    have h4 : 4 ≤ 2 * 2 ^ (n - 2) := by
      have : 2 ≤ 2 ^ (n - 2) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    omega
  · exact Or.inr hQ
  · exfalso
    obtain ⟨eSD⟩ := hSD
    have hSD_ord2 := semidihedral_natCard_order_two_subgroups (n - 4)
    rw [← natCard_order_prime_subgroups_congr eSD 2] at hSD_ord2
    have h4 : 4 ≤ 2 ^ (n - 4 + 2) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (n - 4 + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- In a generalized quaternion group of order $2^n$ with $n \ge 4$, the top subgroup is not in
the Chermak–Delgado lattice. -/
theorem not_top_isChermakDelgado_quaternion_two_pow {K : Type*} [Group K] [Finite K]
    {n : ℕ} (hn : 4 ≤ n) (htop : (⊤ : Subgroup K).IsChermakDelgado)
    (e : K ≃* QuaternionGroup (2 ^ (n - 2))) : False := by
  have htopQ : (⊤ : Subgroup (QuaternionGroup (2 ^ (n - 2)))).IsChermakDelgado := by
    have h := htop.map_equiv e
    rwa [Subgroup.map_top_of_surjective _ e.surjective] at h
  have heq := (isChermakDelgado_quaternionGroup_two_pow_iff (k := n) (by omega)).mp htopQ
  exact TauCeti.xa_notMem_quaternionRotations (n := 2 ^ (n - 2)) 0
    (heq ▸ Subgroup.mem_top (QuaternionGroup.xa 0))

/-- In a finite nonabelian group $K$ with $[K : Z(K)] = 4$, squares and commutators are central,
commutators have square $1$, and $(x y)^2 = x^2 y^2 [y, x]$. -/
theorem quotient_center_card_four_props {K : Type*} [Group K] [Finite K]
    (hnc : ¬ IsMulCommutative K) (hQcard : Nat.card (K ⧸ Subgroup.center K) = 4) :
    (∀ g : K, g ^ 2 ∈ Subgroup.center K) ∧
      (∀ x y : K, ⁅x, y⁆ ∈ Subgroup.center K) ∧
      (∀ x y : K, ⁅x, y⁆ ^ 2 = 1) ∧
      (∀ x y : K, (x * y) ^ 2 = x ^ 2 * y ^ 2 * ⁅y, x⁆) := by
  have hQ4 : Nat.card (K ⧸ Subgroup.center K) = 2 ^ 2 := by omega
  have hQ_comm : IsMulCommutative (K ⧸ Subgroup.center K) :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq hQ4
  have hcomm_le : commutator K ≤ Subgroup.center K :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hQ_comm
  have hQ_ncyc : ¬ IsCyclic (K ⧸ Subgroup.center K) := fun _ ↦
    hnc (isMulCommutative_of_isCyclic_quotient_center_self K)
  have hsqZ : ∀ g : K, g ^ 2 ∈ Subgroup.center K := fun g ↦ by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact sq_eq_one_of_not_isCyclic_card_four hQcard hQ_ncyc _
  have hcommZ : ∀ x y : K, ⁅x, y⁆ ∈ Subgroup.center K := fun x y ↦
    hcomm_le (_root_.commutator_def K ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
  have hcommSq : ∀ x y : K, ⁅x, y⁆ ^ 2 = 1 := fun x y ↦ by
    have hc : Commute x ⁅x, y⁆ := Subgroup.mem_center_iff.mp (hcommZ x y) x
    rw [hc.commutatorElement_pow_left 2]
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp (hsqZ x) y).symm
  have hmulSq : ∀ x y : K, (x * y) ^ 2 = x ^ 2 * y ^ 2 * ⁅y, x⁆ := fun x y ↦ by
    have hxc : Commute x ⁅y, x⁆ := Subgroup.mem_center_iff.mp (hcommZ y x) x
    have hyc : Commute y ⁅y, x⁆ := Subgroup.mem_center_iff.mp (hcommZ y x) y
    simpa using hxc.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two hyc 2
  exact ⟨hsqZ, hcommZ, hcommSq, hmulSq⟩

/-- In a finite nonabelian group $K$ with $[K : Z(K)] = 4$, there exist non-central elements $x, y$
whose product $x y$ is also non-central. -/
theorem exists_pair_noncentral_mul {K : Type*} [Group K] [Finite K]
    (hnc : ¬ IsMulCommutative K) (hQcard : Nat.card (K ⧸ Subgroup.center K) = 4) :
    ∃ x y : K, x ∉ Subgroup.center K ∧ y ∉ Subgroup.center K ∧
      x * y ∉ Subgroup.center K := by
  classical
  let Q := K ⧸ Subgroup.center K
  have hQ_ncyc : ¬ IsCyclic Q := fun _ ↦
    hnc (isMulCommutative_of_isCyclic_quotient_center_self K)
  have hQ_nt : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by
    change 1 < Nat.card (K ⧸ Subgroup.center K); omega)
  obtain ⟨q₁, hq1⟩ := exists_ne (1 : Q)
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective q₁
  have hq2_ex : ∃ q₂ : Q, q₂ ≠ 1 ∧ q₂ ≠ q₁ := by
    by_contra hall; push Not at hall
    have hle : Nat.card Q ≤ 2 := by
      let f : Q → Bool := fun q ↦ decide (q = 1)
      have hinj : Function.Injective f := fun a b hab ↦ by
        simp only [f] at hab
        have hab' : a = 1 ↔ b = 1 := decide_eq_decide.mp hab
        by_cases ha : a = 1
        · exact ha.trans (hab'.mp ha).symm
        · exact (hall a ha).trans (hall b (mt hab'.mpr ha)).symm
      exact (Nat.card_le_card_of_injective f hinj).trans (by simp)
    change Nat.card (K ⧸ Subgroup.center K) ≤ 2 at hle
    omega
  obtain ⟨q₂, hq2_1, hq2_q1⟩ := hq2_ex
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective q₂
  have hxZ : x ∉ Subgroup.center K := fun h ↦ hq1 (hx ▸ (QuotientGroup.eq_one_iff x).mpr h)
  have hyZ : y ∉ Subgroup.center K := fun h ↦ hq2_1 (hy ▸ (QuotientGroup.eq_one_iff y).mpr h)
  have hxyZ : x * y ∉ Subgroup.center K := fun h ↦ by
    have hm : q₁ * q₂ = 1 := by
      rw [← hx, ← hy, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]; exact h
    have hq1_sq : q₁ ^ 2 = 1 := sq_eq_one_of_not_isCyclic_card_four hQcard hQ_ncyc q₁
    have hq2_eq : q₂ = q₁ := by
      have : q₁⁻¹ = q₁ := inv_eq_of_mul_eq_one_right (sq q₁ ▸ hq1_sq)
      calc q₂ = q₁⁻¹ * (q₁ * q₂) := by group
        _ = q₁ := by rw [hm, mul_one, this]
    exact hq2_q1 hq2_eq
  exact ⟨x, y, hxZ, hyZ, hxyZ⟩

end Helpers

/-! ### 2. Classification at Order $8$ -/

section OrderEight

/-- Every group $K$ of cardinality $8$ possessing at most $4$ subgroups of order $2$ is isomorphic
to $C_8$, $C_4 \times C_2$, or $Q_8$. -/
theorem order_8_cond_classification {K : Type*} [Group K] (hcard : Nat.card K = 8)
    (hord2 : Nat.card {H : Subgroup K // Nat.card H = 2} ≤ 4) :
    Nonempty (K ≃* Multiplicative (ZMod 8)) ∨
      Nonempty (K ≃* Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) ∨
      Nonempty (K ≃* QuaternionGroup 2) := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have hcard3 : Nat.card K = 2 ^ 3 := by omega
  by_cases hcomm : IsMulCommutative K
  · rcases comm_rank_le_two_two_pow (by decide : 2 ≤ 3) hcard3 hord2 with
      hC | ⟨b, a, hb1, hba, hsum, ⟨e⟩⟩
    · exact Or.inl hC
    · obtain ⟨rfl, rfl⟩ : b = 1 ∧ a = 2 := by omega
      exact Or.inr (Or.inl ⟨e⟩)
  · have hex4 : ∃ g : K, orderOf g = 4 := by
      have hnot_sq : ¬ ∀ g : K, g ^ 2 = 1 := fun hsq ↦
        hcomm (isMulCommutative_of_forall_sq_eq_one hsq)
      push Not at hnot_sq
      obtain ⟨g, hg2⟩ := hnot_sq
      obtain ⟨r, hr_le, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (hcard3 ▸ orderOf_dvd_natCard g)
      have hr_ge2 : 2 ≤ r := by
        by_contra hlt
        exact hg2 (orderOf_dvd_iff_pow_eq_one.mp
          (hr ▸ by simpa using Nat.pow_dvd_pow 2 (by omega : r ≤ 1)))
      rcases (show r = 2 ∨ r = 3 by omega) with rfl | rfl
      · exact ⟨g, hr⟩
      · exact absurd (isCyclic_of_orderOf_eq_card g (hr.trans hcard3.symm)).isMulCommutative hcomm
    obtain ⟨g, hg4⟩ := hex4
    have hAidx : (Subgroup.zpowers g).index = 2 := by
      have hmul := (Subgroup.zpowers g).card_mul_index
      rw [Nat.card_zpowers, hg4, hcard] at hmul; omega
    rcases nonabelian_cyclic_maximal_two_pow (by decide : 3 ≤ 3) hcard3 hcomm hord2
        ⟨Subgroup.zpowers g, inferInstance, hAidx⟩ with ⟨h4, -⟩ | hQ
    · omega
    · exact Or.inr (Or.inr hQ)

end OrderEight

/-! ### 3. Classification at Order $16$ -/

section OrderSixteen

private lemma order_16_no_cyclic_maximal {K : Type*} [Group K] [Finite K]
    (hcard : Nat.card K = 16) (hnc : ¬ IsMulCommutative K)
    (hord2 : Nat.card {H : Subgroup K // Nat.card H = 2} ≤ 4)
    (hcond2 : ∃ Z : Subgroup K, Z ≤ Subgroup.center K ∧ Nat.card Z = 2 ∧
      Nat.card {H : Subgroup K // 4 ≤ Nat.card H ∧ ¬ Z < H} ≤ 1)
    (htop : (⊤ : Subgroup K).IsChermakDelgado)
    (hno_cyc : ¬ ∃ A : Subgroup K, IsCyclic A ∧ A.index = 2) :
    Nonempty (K ≃* QuaternionGroup 2 × Multiplicative (ZMod 2)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hK4 : Nat.card K = 2 ^ 4 := by omega
  have hsq_le4 : Nat.card {g : K // g ^ 2 = 1} ≤ 4 :=
    natCard_sq_eq_one_le_four (by rw [hcard]; decide) hord2
  obtain ⟨A, k, _, _, hAC, hAk, h2n⟩ :=
    IsPGroup.exists_normal_isMulCommutative_natCard_eq_pow_two_mul_le (p := 2) (n := 4) hK4
  have hk3 : 3 ≤ k := by by_contra hlt; interval_cases k <;> omega
  have hA8 : 8 ≤ Nat.card A := by
    rw [hAk]
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk3
  have htop_ge : A.chermakDelgadoMeasure ≤ (⊤ : Subgroup K).chermakDelgadoMeasure :=
    Subgroup.isChermakDelgado_iff_forall_le.mp htop A
  rw [Subgroup.chermakDelgadoMeasure_def, hAC, Subgroup.chermakDelgadoMeasure_top, hcard] at htop_ge
  have hZ_ge4 : 4 ≤ Nat.card ↥(Subgroup.center K) := by nlinarith
  obtain ⟨c, hc_le, hc_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (hK4 ▸ (Subgroup.center K).card_subgroup_dvd_card)
  have hc_ge2 : 2 ≤ c := by by_contra hlt; interval_cases c <;> omega
  have hq_mul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center K)
  have hc_eq2 : c = 2 := by
    by_contra hc_ne
    rcases (show c = 3 ∨ c = 4 by omega) with rfl | rfl
    · have hq2 : Nat.card (K ⧸ Subgroup.center K) = 2 := by rw [hcard, hc_eq] at hq_mul; omega
      have : IsCyclic (K ⧸ Subgroup.center K) := isCyclic_of_prime_card hq2
      exact hnc (isMulCommutative_of_isCyclic_quotient_center_self K)
    · have hZ_top : Subgroup.center K = ⊤ :=
        (Subgroup.center K).card_eq_iff_eq_top.mp (by rw [hc_eq, hcard]; decide)
      exact hnc ⟨⟨fun x y ↦ Subgroup.mem_center_iff.mp (hZ_top ▸ Subgroup.mem_top y) x⟩⟩
  have hZ_card : Nat.card ↥(Subgroup.center K) = 4 := by rw [hc_eq, hc_eq2]; decide
  have hQ_card : Nat.card (K ⧸ Subgroup.center K) = 4 := by rw [hcard, hZ_card] at hq_mul; omega
  obtain ⟨hsqZ, hcommZ, hcommSq, hmulSq⟩ := quotient_center_card_four_props hnc hQ_card
  have hpow4 : ∀ g : K, g ^ 4 = 1 := fun g ↦ by
    obtain ⟨r, hr_le, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hK4 ▸ orderOf_dvd_natCard g)
    have hr2 : r ≤ 2 := by
      by_contra hgt
      rcases (show r = 3 ∨ r = 4 by omega) with rfl | rfl
      · have hidx : (Subgroup.zpowers g).index = 2 := by
          have hmul := (Subgroup.zpowers g).card_mul_index
          rw [Nat.card_zpowers, hr, hcard] at hmul; omega
        exact hno_cyc ⟨Subgroup.zpowers g, inferInstance, hidx⟩
      · exact hnc (isCyclic_of_orderOf_eq_card g (hr.trans hK4.symm)).isMulCommutative
    exact orderOf_dvd_iff_pow_eq_one.mp (hr ▸ Nat.pow_dvd_pow 2 hr2)
  by_cases hZ_cyc : IsCyclic (Subgroup.center K)
  · exfalso
    obtain ⟨w₀, hw₀⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hZ_cyc
    let w : K := w₀.1
    have hZ_eq : Subgroup.center K = Subgroup.zpowers w := by
      ext g; refine ⟨fun hg ↦ ?_, fun hg ↦ Subgroup.zpowers_le.mpr w₀.2 hg⟩
      obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp
        (hw₀.symm ▸ Subgroup.mem_top (⟨g, hg⟩ : Subgroup.center K))
      exact Subgroup.mem_zpowers_iff.mpr ⟨t, congrArg Subtype.val ht⟩
    have hord_w : orderOf w = 4 := by rw [← Nat.card_zpowers, ← hZ_eq, hZ_card]
    let z : K := w ^ 2
    have hz1 : z ≠ 1 := fun h0 ↦ by
      have hdvd := orderOf_dvd_of_pow_eq_one h0
      rw [hord_w] at hdvd; omega
    have hz2 : z ^ 2 = 1 := by
      dsimp only [z]
      rw [← pow_mul, show 2 * 2 = 4 by decide, ← hord_w, pow_orderOf_eq_one]
    have hzZ : z ∈ Subgroup.center K := pow_mem w₀.2 2
    have hcoset : ∀ q : K ⧸ Subgroup.center K,
        ∃ v : K, (v : K ⧸ Subgroup.center K) = q ∧ v ^ 2 = 1 := fun q ↦ by
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
      by_cases hu2 : u ^ 2 = 1
      · exact ⟨u, rfl, hu2⟩
      · have hu2_eq : u ^ 2 = z :=
          eq_sq_of_mem_zpowers_orderOf_four hord_w (hZ_eq ▸ hsqZ u) hu2
            (by rw [← pow_mul]; exact hpow4 u)
        refine ⟨u * w, ?_, ?_⟩
        · rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff w).mpr w₀.2, mul_one]
        · have hcuw : Commute u w := Subgroup.mem_center_iff.mp w₀.2 u
          rw [hcuw.mul_pow, hu2_eq, ← sq, hz2]
    let rep : K ⧸ Subgroup.center K → K := fun q ↦ (hcoset q).choose
    have hrep_mk : ∀ q, (rep q : K ⧸ Subgroup.center K) = q := fun q ↦ (hcoset q).choose_spec.1
    have hrep_sq : ∀ q, (rep q) ^ 2 = 1 := fun q ↦ (hcoset q).choose_spec.2
    let φ : (K ⧸ Subgroup.center K) × Bool → {g : K // g ^ 2 = 1} := fun ⟨q, b⟩ ↦
      if b then ⟨rep q * z, by
        have hc : Commute (rep q) z := Subgroup.mem_center_iff.mp hzZ (rep q)
        rw [hc.mul_pow, hrep_sq q, hz2, one_mul]⟩
      else ⟨rep q, hrep_sq q⟩
    have hφ_inj : Function.Injective φ := fun ⟨q₁, b₁⟩ ⟨q₂, b₂⟩ h ↦ by
      have hv : (φ (q₁, b₁)).1 = (φ (q₂, b₂)).1 := congrArg Subtype.val h
      have hq : q₁ = q₂ := by
        have hmk := congrArg (QuotientGroup.mk (s := Subgroup.center K)) hv
        cases b₁ <;> cases b₂ <;>
          simp only [φ, Bool.false_eq_true, ↓reduceIte, QuotientGroup.mk_mul,
            (QuotientGroup.eq_one_iff z).mpr hzZ, mul_one, hrep_mk] at hmk <;>
          exact hmk
      subst hq
      cases b₁ <;> cases b₂
      · rfl
      · simp only [φ, Bool.false_eq_true, ↓reduceIte] at hv
        exact absurd (mul_left_cancel (a := rep q₁) (by simpa using hv.symm)) hz1
      · simp only [φ, Bool.false_eq_true, ↓reduceIte] at hv
        exact absurd (mul_left_cancel (a := rep q₁) (by simpa using hv)) hz1
      · rfl
    have hle := Nat.card_le_card_of_injective φ hφ_inj
    have hbool : Nat.card Bool = 2 := by simp
    rw [Nat.card_prod, hQ_card, hbool] at hle
    omega
  · have hZ_sq : ∀ a ∈ Subgroup.center K, a ^ 2 = 1 := fun a ha ↦ by
      have h := sq_eq_one_of_not_isCyclic_card_four hZ_card hZ_cyc ⟨a, ha⟩
      exact congrArg Subtype.val h
    have hsq_mem_Z : ∀ g : K, g ^ 2 = 1 → g ∈ Subgroup.center K := by
      let ι : Subgroup.center K → {g : K // g ^ 2 = 1} := fun a ↦ ⟨a.1, hZ_sq a.1 a.2⟩
      have hι_inj : Function.Injective ι := fun a b h ↦
        Subtype.ext (congrArg (fun x : {g : K // g ^ 2 = 1} ↦ x.1) h)
      have hcard_eq : Nat.card (Subgroup.center K) = Nat.card {g : K // g ^ 2 = 1} :=
        le_antisymm (Nat.card_le_card_of_injective ι hι_inj) (by omega)
      let _ := Fintype.ofFinite K
      have hι_bij : Function.Bijective ι :=
        (Fintype.bijective_iff_injective_and_card ι).mpr
          ⟨hι_inj, by simpa only [Nat.card_eq_fintype_card] using hcard_eq⟩
      intro g hg
      obtain ⟨a, ha⟩ := hι_bij.2 ⟨g, hg⟩
      have ha' : a.1 = g := congrArg (fun x : {g : K // g ^ 2 = 1} ↦ x.1) ha
      exact ha' ▸ a.2
    obtain ⟨Z, hZc, hZ2, hZ_le1⟩ := hcond2
    have hZ_nt : Nontrivial Z := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨⟨z, hzZ⟩, hz1'⟩ := exists_ne (1 : Z)
    have hz1 : z ≠ 1 := fun h ↦ hz1' (Subtype.ext h)
    have hz_cent : z ∈ Subgroup.center K := hZc hzZ
    have hfinSub : Finite (Subgroup K) :=
      Finite.of_injective (fun H : Subgroup K ↦ (H : Set K)) SetLike.coe_injective
    have hsub_le1 : Subsingleton {H : Subgroup K // 4 ≤ Nat.card H ∧ ¬ Z < H} :=
      Finite.card_le_one_iff_subsingleton.mp hZ_le1
    have hall_sq_eq_z : ∀ u : K, u ∉ Subgroup.center K → u ^ 2 = z := fun u huZ ↦ by
      by_contra hne
      have hu2_ne1 : u ^ 2 ≠ 1 := fun h1 ↦ huZ (hsq_mem_Z u h1)
      have hu2_Z : u ^ 2 ∈ Subgroup.center K := hsqZ u
      have hb_ex : ∃ b ∈ Subgroup.center K, b ≠ 1 ∧ b ≠ u ^ 2 := by
        by_contra hall; push Not at hall
        have hle2 : Nat.card (Subgroup.center K) ≤ 2 := by
          let f : Subgroup.center K → Bool := fun a ↦ decide (a.1 = 1)
          have hinj : Function.Injective f := fun a b hab ↦ by
            simp only [f] at hab
            have hab' : a.1 = 1 ↔ b.1 = 1 := decide_eq_decide.mp hab
            apply Subtype.ext
            by_cases ha1 : a.1 = 1
            · exact ha1.trans (hab'.mp ha1).symm
            · exact (hall a.1 a.2 ha1).trans (hall b.1 b.2 (mt hab'.mpr ha1)).symm
          exact (Nat.card_le_card_of_injective f hinj).trans (by simp)
        omega
      obtain ⟨b, hbZ, hb1, hb_ne⟩ := hb_ex
      have hord_u : orderOf u = 4 := by
        obtain ⟨r, hr, hreq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
          (orderOf_dvd_of_pow_eq_one (show u ^ (2 ^ 2) = 1 from hpow4 u))
        have hr2 : r = 2 := by
          by_contra hnr
          exact hu2_ne1 (orderOf_dvd_iff_pow_eq_one.mp
            (hreq ▸ by simpa using Nat.pow_dvd_pow 2 (by omega : r ≤ 1)))
        rw [hreq, hr2]; decide
      have hub_sq : (u * b) ^ 2 = u ^ 2 := by
        have hcub : Commute u b := Subgroup.mem_center_iff.mp hbZ u
        rw [hcub.mul_pow, hZ_sq b hbZ, mul_one]
      have hord_ub : orderOf (u * b) = 4 := by
        obtain ⟨r, hr, hreq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
          (orderOf_dvd_of_pow_eq_one (show (u * b) ^ (2 ^ 2) = 1 from hpow4 (u * b)))
        have hr2 : r = 2 := by
          by_contra hnr
          exact hu2_ne1 (hub_sq ▸ orderOf_dvd_iff_pow_eq_one.mp
            (hreq ▸ by simpa using Nat.pow_dvd_pow 2 (by omega : r ≤ 1)))
        rw [hreq, hr2]; decide
      have hnot1 : ¬ Z < Subgroup.zpowers u := fun hlt ↦
        hne (eq_sq_of_mem_zpowers_orderOf_four hord_u (hlt.le hzZ) hz1 (hZ_sq z hz_cent)).symm
      have hnot2 : ¬ Z < Subgroup.zpowers (u * b) := fun hlt ↦
        hne (hub_sq ▸ eq_sq_of_mem_zpowers_orderOf_four hord_ub (hlt.le hzZ) hz1
          (hZ_sq z hz_cent)).symm
      have heq : Subgroup.zpowers u = Subgroup.zpowers (u * b) := congrArg Subtype.val <|
        hsub_le1.elim
          ⟨Subgroup.zpowers u, by rw [Nat.card_zpowers, hord_u], hnot1⟩
          ⟨Subgroup.zpowers (u * b), by rw [Nat.card_zpowers, hord_ub], hnot2⟩
      have hmem : u * b ∈ Subgroup.zpowers u := heq ▸ Subgroup.mem_zpowers (u * b)
      have hb_mem : b ∈ Subgroup.zpowers u := by
        have h := mul_mem (inv_mem (Subgroup.mem_zpowers u)) hmem
        simpa using h
      exact hb_ne (eq_sq_of_mem_zpowers_orderOf_four hord_u hb_mem hb1 (hZ_sq b hbZ))
    obtain ⟨x, y, hxZ, hyZ, hxyZ⟩ := exists_pair_noncentral_mul hnc hQ_card
    have hx_sq : x ^ 2 = z := hall_sq_eq_z x hxZ
    have hy_sq : y ^ 2 = z := hall_sq_eq_z y hyZ
    have hxy_sq : (x * y) ^ 2 = z := hall_sq_eq_z (x * y) hxyZ
    have hcomm_yx : ⁅y, x⁆ = z := by
      have h := hmulSq x y
      rw [hx_sq, hy_sq, hxy_sq, ← sq, hZ_sq z hz_cent, one_mul] at h
      exact h.symm
    have hx_ord : orderOf x = 4 := by
      obtain ⟨r, hr, hreq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (orderOf_dvd_of_pow_eq_one (show x ^ (2 ^ 2) = 1 from hpow4 x))
      have hr2 : r = 2 := by
        by_contra hnr
        exact hxZ (hsq_mem_Z x (orderOf_dvd_iff_pow_eq_one.mp
          (hreq ▸ by simpa using Nat.pow_dvd_pow 2 (by omega : r ≤ 1))))
      rw [hreq, hr2]; decide
    have hconj : y * x * y⁻¹ = x⁻¹ := by
      have h1 : y * x * y⁻¹ = ⁅y, x⁆ * x := by rw [commutatorElement_def]; group
      rw [h1, hcomm_yx, ← hx_sq]
      calc x ^ 2 * x = x ^ 4 * x⁻¹ := by group
        _ = x⁻¹ := by rw [hpow4 x, one_mul]
    have hy_not_zpx : y ∉ Subgroup.zpowers x := fun hy_mem ↦ by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy_mem
      have hmk : (y : K ⧸ Subgroup.center K) = (x : K ⧸ Subgroup.center K) ^ k := by
        rw [← hk, QuotientGroup.mk_zpow]
      have hxmk_sq : ((x : K ⧸ Subgroup.center K)) ^ 2 = 1 := by
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hsqZ x
      have hk_cases : (x : K ⧸ Subgroup.center K) ^ k = 1 ∨
          (x : K ⧸ Subgroup.center K) ^ k = (x : K ⧸ Subgroup.center K) := by
        rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · left; rw [← two_mul, zpow_mul, zpow_ofNat, hxmk_sq, one_zpow]
        · right; rw [zpow_add, zpow_mul, zpow_ofNat, hxmk_sq, one_zpow, one_mul, zpow_one]
      rcases hk_cases with h1 | h2
      · exact hyZ ((QuotientGroup.eq_one_iff y).mp (hmk.trans h1))
      · rw [← hmk] at h2
        have hxy1 : ((x * y : K) : K ⧸ Subgroup.center K) = 1 := by
          rw [QuotientGroup.mk_mul, h2, ← sq]; exact hxmk_sq
        exact hxyZ ((QuotientGroup.eq_one_iff (x * y)).mp hxy1)
    let φQ : QuaternionGroup 2 →* K :=
      QuaternionGroup.liftHom (show x ^ (2 * 2) = 1 from hpow4 x)
        (hy_sq.trans hx_sq.symm) hconj
    have hφQ_inj : Function.Injective φQ :=
      QuaternionGroup.liftHom_injective hx_ord (hy_sq.trans hx_sq.symm) hconj hy_not_zpx
    have hb_ex : ∃ b ∈ Subgroup.center K, b ≠ 1 ∧ b ≠ z := by
      by_contra hall; push Not at hall
      have hle2 : Nat.card (Subgroup.center K) ≤ 2 := by
        let f : Subgroup.center K → Bool := fun a ↦ decide (a.1 = 1)
        have hinj : Function.Injective f := fun a b hab ↦ by
          simp only [f] at hab
          have hab' : a.1 = 1 ↔ b.1 = 1 := decide_eq_decide.mp hab
          apply Subtype.ext
          by_cases ha1 : a.1 = 1
          · exact ha1.trans (hab'.mp ha1).symm
          · exact (hall a.1 a.2 ha1).trans (hall b.1 b.2 (mt hab'.mpr ha1)).symm
        exact (Nat.card_le_card_of_injective f hinj).trans (by simp)
      omega
    obtain ⟨b, hbZ, hb1, hb_nez⟩ := hb_ex
    have hzmod2_cases : ∀ u : ZMod 2, u = 0 ∨ u = 1 := fun u ↦ by
      fin_cases u
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    let ψ : Multiplicative (ZMod 2) →* K :=
      { toFun := fun t ↦ if Multiplicative.toAdd t = 0 then 1 else b
        map_one' := by simp
        map_mul' := fun s t ↦ by
          rcases hzmod2_cases (Multiplicative.toAdd s) with hs | hs <;>
            rcases hzmod2_cases (Multiplicative.toAdd t) with ht | ht <;>
            simp [hs, ht, h11, ← sq, hZ_sq b hbZ] }
    let φ : QuaternionGroup 2 × Multiplicative (ZMod 2) →* K :=
      { toFun := fun p ↦ φQ p.1 * ψ p.2
        map_one' := by simp
        map_mul' := fun p q ↦ by
          have hcomm_ψ : Commute (ψ p.2) (φQ q.1) := by
            change (if Multiplicative.toAdd p.2 = 0 then 1 else b) * φQ q.1 =
              φQ q.1 * (if Multiplicative.toAdd p.2 = 0 then 1 else b)
            split_ifs
            · rw [one_mul, mul_one]
            · exact (Subgroup.mem_center_iff.mp hbZ (φQ q.1)).symm
          simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
          calc φQ p.1 * φQ q.1 * (ψ p.2 * ψ q.2)
              = φQ p.1 * (φQ q.1 * ψ p.2) * ψ q.2 := by group
            _ = φQ p.1 * (ψ p.2 * φQ q.1) * ψ q.2 := by rw [hcomm_ψ.eq]
            _ = φQ p.1 * ψ p.2 * (φQ q.1 * ψ q.2) := by group }
    have hb_nmem : b ∉ φQ.range := by
      rintro ⟨q, hq⟩
      have hqZ : φQ q ∈ Subgroup.center K := hq.symm ▸ hbZ
      have hmk_q : (φQ q : K ⧸ Subgroup.center K) = 1 := (QuotientGroup.eq_one_iff _).mpr hqZ
      have hxmk_sq : ((x : K ⧸ Subgroup.center K)) ^ 2 = 1 := by
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hsqZ x
      have hymk_ne : (y : K ⧸ Subgroup.center K) ≠ 1 := fun h ↦
        hyZ ((QuotientGroup.eq_one_iff y).mp h)
      have hxmk_ne : (x : K ⧸ Subgroup.center K) ≠ 1 := fun h ↦
        hxZ ((QuotientGroup.eq_one_iff x).mp h)
      have hxymk_ne : (x : K ⧸ Subgroup.center K) * (y : K ⧸ Subgroup.center K) ≠ 1 := fun h ↦
        hxyZ ((QuotientGroup.eq_one_iff (x * y)).mp (by rwa [QuotientGroup.mk_mul]))
      have hzmod4_cases : ∀ j : ZMod (2 * 2), j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := fun j ↦ by
        fin_cases j
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      have hc0 : (ZMod.cast (0 : ZMod (2 * 2)) : ℤ) = 0 := by decide
      have hc1 : (ZMod.cast (1 : ZMod (2 * 2)) : ℤ) = 1 := by decide
      have hc2 : (ZMod.cast (2 : ZMod (2 * 2)) : ℤ) = 2 := by decide
      have hc3 : (ZMod.cast (3 : ZMod (2 * 2)) : ℤ) = 3 := by decide
      have hcomm_q : (y : K ⧸ Subgroup.center K) * (x : K ⧸ Subgroup.center K) =
          (x : K ⧸ Subgroup.center K) * (y : K ⧸ Subgroup.center K) := by
        have : IsMulCommutative (K ⧸ Subgroup.center K) :=
          IsPGroup.isMulCommutative_of_card_eq_prime_sq (show Nat.card _ = 2 ^ 2 by omega)
        exact mul_comm' _ _
      cases q with
      | a i =>
        rw [QuaternionGroup.liftHom_a] at hq
        rcases hzmod4_cases i with rfl | rfl | rfl | rfl
        · rw [hc0, zpow_zero] at hq; exact hb1 hq.symm
        · rw [hc1, zpow_one] at hq; exact hxZ (hq ▸ hbZ)
        · rw [hc2, zpow_ofNat, hx_sq] at hq; exact hb_nez hq.symm
        · have h3 : (x ^ (3 : ℤ) : K) = x⁻¹ := by
            calc x ^ (3 : ℤ) = x ^ 4 * x⁻¹ := by group
              _ = x⁻¹ := by rw [hpow4 x, one_mul]
          rw [hc3, h3] at hq
          exact hxZ (inv_mem_iff.mp (hq ▸ hbZ))
      | xa i =>
        rw [QuaternionGroup.liftHom_xa] at hmk_q
        rcases hzmod4_cases i with rfl | rfl | rfl | rfl
        · rw [hc0, zpow_zero, mul_one] at hmk_q; exact hymk_ne hmk_q
        · rw [hc1, zpow_one, QuotientGroup.mk_mul] at hmk_q
          exact hxymk_ne (hcomm_q.symm.trans hmk_q)
        · rw [hc2, zpow_ofNat, QuotientGroup.mk_mul, QuotientGroup.mk_pow, hxmk_sq, mul_one]
            at hmk_q
          exact hymk_ne hmk_q
        · rw [hc3, QuotientGroup.mk_mul, QuotientGroup.mk_zpow] at hmk_q
          have h3 : (x : K ⧸ Subgroup.center K) ^ (3 : ℤ) = (x : K ⧸ Subgroup.center K) := by
            rw [show (3 : ℤ) = 2 + 1 by rfl, zpow_add, zpow_ofNat, hxmk_sq, one_mul, zpow_one]
          rw [h3] at hmk_q
          exact hxymk_ne (hcomm_q.symm.trans hmk_q)
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_one]
      rintro ⟨q, t⟩ hqt
      change φQ q * ψ t = 1 at hqt
      rcases hzmod2_cases (Multiplicative.toAdd t) with ht0 | ht1
      · have ht_eq : t = 1 := Multiplicative.toAdd.injective ht0
        have hψ : ψ t = 1 := by
          change (if Multiplicative.toAdd t = 0 then 1 else b) = 1
          exact ite_eq_left_iff.mpr fun h ↦ absurd ht0 h
        rw [hψ, mul_one] at hqt
        exact Prod.ext (hφQ_inj (hqt.trans (map_one φQ).symm)) ht_eq
      · exfalso
        have hψ : ψ t = b := by
          change (if Multiplicative.toAdd t = 0 then 1 else b) = b
          exact ite_eq_right_iff.mpr fun h ↦ absurd (ht1.symm.trans h) one_ne_zero
        rw [hψ] at hqt
        have hb_eq : b = φQ q⁻¹ := by
          rw [map_inv]; exact eq_inv_of_mul_eq_one_right hqt
        exact hb_nmem ⟨q⁻¹, hb_eq.symm⟩
    have hcard_eq : Nat.card (QuaternionGroup 2 × Multiplicative (ZMod 2)) = Nat.card K := by
      rw [Nat.card_prod, QuaternionGroup.nat_card, Nat.card_congr Multiplicative.toAdd,
        Nat.card_zmod, hcard]
    let _ := Fintype.ofFinite K
    have hφ_bij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr
        ⟨hφ_inj, by simpa only [Nat.card_eq_fintype_card] using hcard_eq⟩
    exact ⟨(MulEquiv.ofBijective φ hφ_bij).symm⟩

/-- Every finite group $K$ of cardinality $16$ possessing at most $4$ subgroups of order $2$, a
central subgroup $Z \le Z(K)$ of order $2$ missed by at most $1$ subgroup of order $\ge 4$, and
$\top \in \mathcal{CD}(K)$ is isomorphic to $C_{16}$, $C_8 \times C_2$, $\mathrm{Mod}_{2, 1}$, or
$Q_8 \times C_2$. -/
theorem order_16_cond_classification {K : Type*} [Group K] [Finite K] (hcard : Nat.card K = 16)
    (hord2 : Nat.card {H : Subgroup K // Nat.card H = 2} ≤ 4)
    (hcond2 : ∃ Z : Subgroup K, Z ≤ Subgroup.center K ∧ Nat.card Z = 2 ∧
      Nat.card {H : Subgroup K // 4 ≤ Nat.card H ∧ ¬ Z < H} ≤ 1)
    (htop : (⊤ : Subgroup K).IsChermakDelgado) :
    Nonempty (K ≃* Multiplicative (ZMod 16)) ∨
      Nonempty (K ≃* Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) ∨
      Nonempty (K ≃* ModularMaximalCyclicGroup 2 1) ∨
      Nonempty (K ≃* QuaternionGroup 2 × Multiplicative (ZMod 2)) := by
  have hcard4 : Nat.card K = 2 ^ 4 := by omega
  by_cases hcomm : IsMulCommutative K
  · rcases comm_rank_le_two_two_pow (by decide : 2 ≤ 4) hcard4 hord2 with
      hC | ⟨b, a, hb1, hba, hsum, ⟨e⟩⟩
    · exact Or.inl hC
    · rcases (show (b = 1 ∧ a = 3) ∨ (b = 2 ∧ a = 2) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨e⟩)
      · exact False.elim (not_cond2_prod_two_pow (by decide) (by decide) (cond2_congr e hcond2))
  · by_cases hcyc : ∃ A : Subgroup K, IsCyclic A ∧ A.index = 2
    · rcases nonabelian_cyclic_maximal_two_pow (by decide : 3 ≤ 4) hcard4 hcomm hord2 hcyc with
        ⟨_, hMod⟩ | hQ
      · exact Or.inr (Or.inr (Or.inl hMod))
      · obtain ⟨eQ⟩ := hQ
        exact False.elim (not_top_isChermakDelgado_quaternion_two_pow (n := 4) le_rfl htop eQ)
    · exact Or.inr (Or.inr (Or.inr (order_16_no_cyclic_maximal hcard hcomm hord2 hcond2 htop hcyc)))

end OrderSixteen

end Papers.arxiv_2211_14910
