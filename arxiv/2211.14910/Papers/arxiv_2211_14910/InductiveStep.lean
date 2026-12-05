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

public import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
public import Papers.arxiv_2211_14910.Recognition

import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
import PaperLib.GroupTheory.PGroup.AgemoOhm
import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.NormalAbelian
import TauCeti.Data.ZMod.Torsion
import TauCeti.GroupTheory.Commutator
import TauCeti.GroupTheory.PGroup

/-!
# The Inductive Step (`thm: up`)

This module proves the pure $p$-group inductive classification theorems of Burrell–Cocke–McCulloch
(`arXiv:2211.14910v1`), without external classification citations:

- `Papers.arxiv_2211_14910.nonempty_mulEquiv_cyclic_or_prod_or_modular_of_coatom_of_odd`: if $G$
  has order $p^{k+1}$ ($p$ odd prime, $k \ge 4$), has at most $p + 1$ subgroups of order $p$, and
  every maximal subgroup of $G$ is isomorphic to $C_{p^k}$, $C_{p^{k-1}} \times C_p$, or
  $\mathrm{Mod}_{p, k-3}$, then $G$ is isomorphic to $C_{p^{k+1}}$, $C_{p^k} \times C_p$, or
  $\mathrm{Mod}_{p, k-2}$.
- `nonempty_mulEquiv_cyclic_or_prod_or_modular_of_coatom`: the same inductive classification for
  any prime $p$ and $k > 4$.

## Main declarations

* `Papers.arxiv_2211_14910.nonempty_mulEquiv_cyclic_or_prod_or_modular_of_coatom_of_odd`:
  inductive step for odd primes ($k \ge 4$).
* `Papers.arxiv_2211_14910.nonempty_mulEquiv_cyclic_or_prod_or_modular_of_coatom`: inductive step
  for arbitrary primes ($k > 4$).

## Source correspondence

* `alternative_proofs.tex` (line 48, ,
  `arXiv:2211.14910v1`):
  `nonempty_mulEquiv_cyclic_or_prod_or_modular_of_coatom`,
  `nonempty_mulEquiv_cyclic_or_prod_or_modular_of_coatom_of_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_14910

open scoped commutatorElement

section InductiveStepHelpers

private abbrev AllowedMaximal (p k : ℕ) (M : Type*) [Group M] : Prop :=
  Nonempty (M ≃* Multiplicative (ZMod (p ^ k))) ∨
    Nonempty (M ≃* Multiplicative (ZMod (p ^ (k - 1))) × Multiplicative (ZMod p)) ∨
    Nonempty (M ≃* ModularMaximalCyclicGroup p (k - 3))

private lemma isMulCommutative_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsMulCommutative G ↔ IsMulCommutative H :=
  ⟨fun _ ↦ ⟨⟨fun a b ↦ e.symm.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩,
   fun _ ↦ ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩⟩

private lemma card_of_index_prime {G : Type*} [Group G] {p k : ℕ} (hp : p.Prime)
    (hG : Nat.card G = p ^ (k + 1)) {M : Subgroup G} (hM : M.index = p) :
    Nat.card M = p ^ k := by
  have hmul := M.card_mul_index; rw [hM, hG, pow_succ] at hmul
  exact Nat.mul_right_cancel hp.pos hmul

private lemma index_of_card_eq {G : Type*} [Group G] {p k a : ℕ} (hp : p.Prime) (hak : a ≤ k + 1)
    (hG : Nat.card G = p ^ (k + 1)) {M : Subgroup G} (hM : Nat.card M = p ^ a) :
    M.index = p ^ (k + 1 - a) := by
  have hmul := M.card_mul_index
  rw [hM, hG, show p ^ (k + 1) = p ^ a * p ^ (k + 1 - a) by rw [← pow_add]; congr 1; omega] at hmul
  exact Nat.mul_left_cancel (pow_pos hp.pos a) hmul

private lemma exists_pow_ne_one_of_allowed {p k : ℕ} (hp : p.Prime) (hk : 4 ≤ k)
    {M : Type*} [Group M] (hM : AllowedMaximal p k M) :
    ∃ x : M, x ^ (p ^ (k - 2)) ≠ 1 := by
  dsimp only [AllowedMaximal] at hM
  rcases hM with h1 | h2 | h3
  · obtain ⟨e⟩ := h1
    have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
    refine ⟨e.symm (Multiplicative.ofAdd 1), fun h1 ↦ ?_⟩
    have h2 : (Multiplicative.ofAdd (1 : ZMod (p ^ k))) ^ (p ^ (k - 2)) = 1 := by
      simpa using congrArg e h1
    have hadd : ((p ^ (k - 2) : ℕ) : ZMod (p ^ k)) = 0 := by
      simpa [nsmul_eq_mul] using congrArg Multiplicative.toAdd h2
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp ((ZMod.natCast_eq_zero_iff _ _).mp hadd)
    omega
  · obtain ⟨e⟩ := h2
    have : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    refine ⟨e.symm (Multiplicative.ofAdd 1, 1), fun h1 ↦ ?_⟩
    have h2 : ((Multiplicative.ofAdd (1 : ZMod (p ^ (k - 1))),
        (1 : Multiplicative (ZMod p)))) ^ (p ^ (k - 2)) = 1 := by
      simpa using congrArg e h1
    have hfst := congrArg (fun x ↦ Multiplicative.toAdd x.1) h2
    simp only [Prod.pow_fst, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one,
      Prod.fst_one, toAdd_one] at hfst
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp ((ZMod.natCast_eq_zero_iff _ _).mp hfst)
    omega
  · obtain ⟨e⟩ := h3
    have : NeZero (p ^ (k - 3 + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    let a₀ := SplitMetacyclicGroup.a (p ^ (k - 3 + 2)) p
      (ModularMaximalCyclicGroup.scaleUnit p (k - 3))
      (ModularMaximalCyclicGroup.scaleUnit_pow p (k - 3))
    refine ⟨e.symm a₀, fun h1 ↦ ?_⟩
    have h2 : a₀ ^ (p ^ (k - 2)) = 1 := by simpa using congrArg e h1
    have hleft := congrArg (fun g : ModularMaximalCyclicGroup p (k - 3) ↦
      Multiplicative.toAdd g.left) h2
    have ha₀_pow : a₀ ^ (p ^ (k - 2)) =
        SemidirectProduct.inl (Multiplicative.ofAdd ((p ^ (k - 2) : ℕ) :
          ZMod (p ^ (k - 3 + 2)))) := by
      dsimp only [a₀]; rw [SplitMetacyclicGroup.a_def, ← map_pow]; congr 1
      exact Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])
    rw [ha₀_pow, SemidirectProduct.left_inl, toAdd_ofAdd, SemidirectProduct.one_left,
      toAdd_one] at hleft
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp hleft)
    omega

private lemma natCard_sup_zpowers_eq_prime_mul {G : Type*} [Group G]
    {N : Subgroup G} [N.Normal] {p : ℕ} (hp : p.Prime) {u : G}
    (hu_nmem : u ∉ N) (hup : u ^ p ∈ N) :
    Nat.card (N ⊔ Subgroup.zpowers u : Subgroup G) = p * Nat.card N := by
  have : Fact p.Prime := ⟨hp⟩
  let M₂ := N ⊔ Subgroup.zpowers u
  let q : M₂ →* G ⧸ N := (QuotientGroup.mk' N).comp M₂.subtype
  have hker : q.ker = N.subgroupOf M₂ := by ext ⟨x, hx⟩; simp [q, Subgroup.mem_subgroupOf]
  have hq_u : (QuotientGroup.mk u : G ⧸ N) ≠ 1 := fun h ↦
    hu_nmem ((QuotientGroup.eq_one_iff u).mp h)
  have hq_up : (QuotientGroup.mk u : G ⧸ N) ^ p = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hup
  have hq_range : q.range = Subgroup.zpowers (QuotientGroup.mk u : G ⧸ N) := by
    refine le_antisymm ?_ (Subgroup.zpowers_le.mpr
      ⟨⟨u, Subgroup.mem_sup_right (Subgroup.mem_zpowers u)⟩, rfl⟩)
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    have hx_mem : x ∈ N ⊔ Subgroup.zpowers u := hx
    rw [Subgroup.mem_sup_of_normal_left] at hx_mem
    obtain ⟨n, hn, _, ⟨z, rfl⟩, rfl⟩ := hx_mem
    change QuotientGroup.mk (n * u ^ z) ∈ _
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).mpr hn, one_mul, QuotientGroup.mk_zpow]
    exact Subgroup.zpow_mem_zpowers _ z
  have hmul := q.ker.card_mul_index
  rw [Subgroup.index_ker, hq_range, Nat.card_zpowers, orderOf_eq_prime hq_up hq_u, hker,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv, mul_comm] at hmul
  exact hmul.symm

private lemma card_sup_mul_card_inf_of_normal {G : Type*} [Group G] (N H : Subgroup G) [N.Normal] :
    Nat.card (N ⊔ H : Subgroup G) * Nat.card (N ⊓ H : Subgroup G) = Nat.card N * Nat.card H := by
  have hrel := QuotientGroup.quotientInfEquivProdNormalQuotient H N
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf (H ⊔ N))
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf H)
  have hc1 : Nat.card (N.subgroupOf (H ⊔ N)) = Nat.card N :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv
  have hc2 : Nat.card (N.subgroupOf H) = Nat.card (N ⊓ H : Subgroup G) := by
    have heq : N.subgroupOf H = (N ⊓ H).subgroupOf H := by ext x; simp
    rw [heq]; exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv
  have hq : Nat.card (H ⧸ N.subgroupOf H) =
      Nat.card ((H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N)) := Nat.card_congr hrel.toEquiv
  rw [hc1] at h1; rw [hc2, hq] at h2
  rw [sup_comm N H, h1, mul_assoc, mul_comm (Nat.card N), ← mul_assoc, ← h2, mul_comm]

private lemma zpowers_sup_zpowers_mulEquiv {G : Type*} [Group G] {m n : ℕ} [NeZero m] [NeZero n]
    {z s : G} (hcomm : Commute z s) (hzm : orderOf z = m) (hsn : orderOf s = n)
    (hdisj : Subgroup.zpowers z ⊓ Subgroup.zpowers s = ⊥) :
    Nonempty ((Multiplicative (ZMod m) × Multiplicative (ZMod n)) ≃*
      ↥(Subgroup.zpowers z ⊔ Subgroup.zpowers s)) := by
  have hz_pow : z ^ m = 1 := hzm ▸ pow_orderOf_eq_one z
  have hs_pow : s ^ n = 1 := hsn ▸ pow_orderOf_eq_one s
  have hmod_z : ∀ a : ℕ, z ^ (a % m) = z ^ a := fun a ↦ by
    conv_rhs => rw [← Nat.div_add_mod a m]; rw [pow_add, pow_mul, hz_pow, one_pow, one_mul]
  have hmod_s : ∀ a : ℕ, s ^ (a % n) = s ^ a := fun a ↦ by
    conv_rhs => rw [← Nat.div_add_mod a n]; rw [pow_add, pow_mul, hs_pow, one_pow, one_mul]
  let ψ : Multiplicative (ZMod m) × Multiplicative (ZMod n) →* G :=
    { toFun := fun ⟨x, y⟩ ↦ z ^ (Multiplicative.toAdd x).val * s ^ (Multiplicative.toAdd y).val
      map_one' := by simp
      map_mul' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ by
        simp only [toAdd_mul, ZMod.val_add, hmod_z, hmod_s, pow_add]
        have hc := (hcomm.symm.pow_left (Multiplicative.toAdd y₁).val).pow_right
          (Multiplicative.toAdd x₂).val
        calc z ^ (Multiplicative.toAdd x₁).val * z ^ (Multiplicative.toAdd x₂).val *
              (s ^ (Multiplicative.toAdd y₁).val * s ^ (Multiplicative.toAdd y₂).val)
            = z ^ (Multiplicative.toAdd x₁).val * (z ^ (Multiplicative.toAdd x₂).val *
                s ^ (Multiplicative.toAdd y₁).val) * s ^ (Multiplicative.toAdd y₂).val := by
                simp only [mul_assoc]
          _ = z ^ (Multiplicative.toAdd x₁).val * (s ^ (Multiplicative.toAdd y₁).val *
                z ^ (Multiplicative.toAdd x₂).val) * s ^ (Multiplicative.toAdd y₂).val := by
                rw [hc.symm.eq]
          _ = _ := by simp only [mul_assoc] }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨x, y⟩ hxy
    have hmem : z ^ (Multiplicative.toAdd x).val ∈ Subgroup.zpowers z ⊓ Subgroup.zpowers s :=
      ⟨pow_mem (Subgroup.mem_zpowers z) _, Subgroup.mem_zpowers_iff.mpr
        ⟨-(Multiplicative.toAdd y).val, by
          rw [zpow_neg, zpow_natCast]; exact (eq_inv_of_mul_eq_one_left hxy).symm⟩⟩
    rw [hdisj, Subgroup.mem_bot] at hmem
    have hsy : s ^ (Multiplicative.toAdd y).val = 1 := by simpa [ψ, hmem] using hxy
    have hx_dvd : m ∣ (Multiplicative.toAdd x).val := by
      convert orderOf_dvd_of_pow_eq_one hmem; exact hzm.symm
    have hy_dvd : n ∣ (Multiplicative.toAdd y).val := by
      convert orderOf_dvd_of_pow_eq_one hsy; exact hsn.symm
    exact Prod.ext
      (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp
        (Nat.eq_zero_of_dvd_of_lt hx_dvd (Multiplicative.toAdd x).val_lt)))
      (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp
        (Nat.eq_zero_of_dvd_of_lt hy_dvd (Multiplicative.toAdd y).val_lt)))
  have hψ_range : ψ.range = Subgroup.zpowers z ⊔ Subgroup.zpowers s := by
    refine le_antisymm ?_ (sup_le (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_))
    · rintro _ ⟨⟨x, y⟩, rfl⟩
      exact mul_mem (Subgroup.mem_sup_left (pow_mem (Subgroup.mem_zpowers z) _))
        (Subgroup.mem_sup_right (pow_mem (Subgroup.mem_zpowers s) _))
    · refine ⟨(Multiplicative.ofAdd 1, 1), ?_⟩
      by_cases hm1 : m = 1
      · subst hm1; simp only [pow_one] at hz_pow; simp [ψ, hz_pow]
      · simp [ψ, ZMod.val_one'' hm1]
    · refine ⟨(1, Multiplicative.ofAdd 1), ?_⟩
      by_cases hn1 : n = 1
      · subst hn1; simp only [pow_one] at hs_pow; simp [ψ, hs_pow]
      · simp [ψ, ZMod.val_one'' hn1]
  exact ⟨(MulEquiv.ofBijective ψ.rangeRestrict
    ⟨fun a b h ↦ hψ_inj (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr hψ_range)⟩

private lemma inductiveStep_abelian {p k : ℕ} (hp : p.Prime) (hk : 4 ≤ k)
    {G : Type*} [Group G] (hcard : Nat.card G = p ^ (k + 1))
    (hordp : Nat.card {H : Subgroup G // Nat.card H = p} ≤ p + 1)
    (hmax : ∀ M : Subgroup G, IsCoatom M → AllowedMaximal p k M)
    (hcomm : IsMulCommutative G) :
    Nonempty (G ≃* Multiplicative (ZMod (p ^ (k + 1)))) ∨
      Nonempty (G ≃* Multiplicative (ZMod (p ^ k)) × Multiplicative (ZMod p)) := by
  let _ : CommGroup G := { mul_comm := have := hcomm; mul_comm' }
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hcard]; exact one_lt_pow₀ hp.one_lt (by omega))
  by_cases hcyc : IsCyclic G
  · left
    have hinvG : CommGroup.invariantFactors G = [p ^ (k + 1)] := by
      rw [CommGroup.invariantFactors_eq_singleton_card_of_isCyclic, hcard]
    have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have : Nontrivial (Multiplicative (ZMod (p ^ (k + 1)))) :=
      Finite.one_lt_card_iff_nontrivial.mp (by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
        exact one_lt_pow₀ hp.one_lt (by omega))
    have hinvZ : CommGroup.invariantFactors (Multiplicative (ZMod (p ^ (k + 1)))) =
        [p ^ (k + 1)] := by
      rw [CommGroup.invariantFactors_eq_singleton_card_of_isCyclic,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact CommGroup.nonempty_mulEquiv_iff_invariantFactors_eq.mpr (hinvG.trans hinvZ.symm)
  · right
    set d := CommGroup.invariantFactors G
    have hd := CommGroup.isInvariantFactorChain_invariantFactors G
    have hlen2 : 2 ≤ d.length := by
      by_contra hlt; dsimp only [d] at hlt
      exact hcyc (CommGroup.isCyclic_iff_length_invariantFactors_le_one.mpr (by omega))
    have hd_prod : d.prod = p ^ (k + 1) := (CommGroup.prod_invariantFactors G).trans hcard
    have he_ex : ∀ i : Fin d.length, ∃ e : ℕ, 1 ≤ e ∧ d[i] = p ^ e := fun i ↦ by
      obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow hp).mp
        (hd_prod ▸ List.dvd_prod (List.getElem_mem i.2))
      have hgt1 := hd.one_lt (List.getElem_mem i.2)
      have he1 : 1 ≤ e := by
        by_contra he0; have : e = 0 := by omega
        subst this; rw [pow_zero] at he; rw [he] at hgt1; exact absurd hgt1 (by decide)
      exact ⟨e, he1, he⟩
    let e : Fin d.length → ℕ := fun i ↦ (he_ex i).choose
    have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (he_ex i).choose_spec.1
    have he_eq : ∀ i, d[i] = p ^ e i := fun i ↦ (he_ex i).choose_spec.2
    obtain ⟨eInv⟩ := CommGroup.nonempty_mulEquiv_invariantFactors G
    let eG : G ≃* ∀ i : Fin d.length, Multiplicative (ZMod (p ^ e i)) := eInv.trans
      { toFun := fun f i ↦ Multiplicative.ofAdd (ZMod.ringEquivCongr (he_eq i)
          (Multiplicative.toAdd (f i)))
        invFun := fun f i ↦ Multiplicative.ofAdd ((ZMod.ringEquivCongr (he_eq i)).symm
          (Multiplicative.toAdd (f i)))
        left_inv := fun f ↦ funext fun i ↦ Multiplicative.toAdd.injective (by simp)
        right_inv := fun f ↦ funext fun i ↦ Multiplicative.toAdd.injective (by simp)
        map_mul' := fun f g ↦ funext fun i ↦ Multiplicative.toAdd.injective (by simp) }
    have hlen_le : d.length ≤ 2 := by
      by_contra hgt
      have hlt := prime_add_one_lt_natCard_order_prime_subgroups_pi hp (by omega) e he_pos
      rw [← natCard_order_prime_subgroups_congr eG p] at hlt
      omega
    have hlen' : (CommGroup.invariantFactors G).length = 2 := by
      dsimp only [d] at hlen2 hlen_le; omega
    have hlen : d.length = 2 := hlen'
    let i0 : Fin d.length := ⟨0, by rw [hlen]; decide⟩
    let i1 : Fin d.length := ⟨1, by rw [hlen]; decide⟩
    let b := e i0
    let a := e i1
    have hb_pos : 1 ≤ b := he_pos i0
    have ha_pos : 1 ≤ a := he_pos i1
    have hb_le_a : b ≤ a := by
      have hdvd : d[i0] ∣ d[i1] := hd.dvd_of_le (i := i0) (j := i1) (Nat.zero_le 1)
      rw [he_eq, he_eq] at hdvd
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
    have : ∀ i, NeZero (p ^ e i) := fun i ↦ ⟨pow_ne_zero _ hp.ne_zero⟩
    have hba_sum : b + a = k + 1 := by
      have hcard_pi : Nat.card (∀ i : Fin d.length, Multiplicative (ZMod (p ^ e i))) =
          p ^ (k + 1) := by rw [← Nat.card_congr eG.toEquiv, hcard]
      rw [Nat.card_pi] at hcard_pi
      simp only [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hcard_pi
      have hfin : (Finset.univ : Finset (Fin d.length)) = {i0, i1} := by
        ext ⟨j, hj⟩
        have hj2 : j < 2 := hlen' ▸ hj
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
          i0, i1, true_iff]
        omega
      have hprod2 : (∏ i : Fin d.length, p ^ e i) = p ^ b * p ^ a := by
        rw [hfin, Finset.prod_pair (fun h ↦ zero_ne_one (congrArg Fin.val h))]
      rw [hprod2, ← pow_add] at hcard_pi
      exact Nat.pow_right_injective hp.two_le hcard_pi
    let eBA : G ≃* Multiplicative (ZMod (p ^ b)) × Multiplicative (ZMod (p ^ a)) := eG.trans
      { toFun := fun f ↦ (f i0, f i1)
        invFun := fun xy i ↦ if hi : i.1 = 0 then
            Multiplicative.ofAdd (ZMod.ringEquivCongr (by rw [show i = i0 from Fin.ext hi])
              (Multiplicative.toAdd xy.1))
          else
            Multiplicative.ofAdd (ZMod.ringEquivCongr (by
              have hi2 : i.1 < 2 := hlen' ▸ i.2
              have hi1 : i.1 = 1 := by omega
              rw [show i = i1 from Fin.ext hi1])
              (Multiplicative.toAdd xy.2))
        left_inv := fun f ↦ funext fun i ↦ by
          by_cases hi : i.1 = 0
          · rw [show i = i0 from Fin.ext hi]; simp [i0]
          · have hi2 : i.1 < 2 := hlen' ▸ i.2
            have hi1 : i.1 = 1 := by omega
            rw [show i = i1 from Fin.ext hi1]; simp [i1]
        right_inv := fun ⟨x, y⟩ ↦ Prod.ext (by simp [i0]) (by simp [i1])
        map_mul' := fun _ _ ↦ rfl }
    by_cases hb1 : b = 1
    · have ha_eq : a = k := by omega
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
      let eb : Multiplicative (ZMod (p ^ b)) ≃* Multiplicative (ZMod p) :=
        (ZMod.ringEquivCongr (by rw [hb1, pow_one])).toAddEquiv.toMultiplicative
      let ea : Multiplicative (ZMod (p ^ a)) ≃* Multiplicative (ZMod (p ^ k)) :=
        (ZMod.ringEquivCongr (by rw [ha_eq])).toAddEquiv.toMultiplicative
      exact ⟨eBA.trans ((eb.prodCongr ea).trans MulEquiv.prodComm)⟩
    · exfalso
      have hb2 : 2 ≤ b := by omega
      have hb_le_k2 : b ≤ k - 2 := by rcases eq_or_lt_of_le hk with rfl | hgt <;> omega
      have ha_sub_le : a - 1 ≤ k - 2 := by omega
      have : NeZero p := ⟨hp.ne_zero⟩
      have hpa : p ∣ p ^ a := dvd_pow_self p (by omega)
      let φ : Multiplicative (ZMod (p ^ b)) × Multiplicative (ZMod (p ^ a)) →*
          Multiplicative (ZMod p) :=
        { toFun := fun xy ↦ Multiplicative.ofAdd
            (ZMod.castHom hpa (ZMod p) (Multiplicative.toAdd xy.2))
          map_one' := by simp
          map_mul' := fun x y ↦ by simp [map_add, ← ofAdd_add] }
      have hφ_surj : Function.Surjective φ := fun z ↦
        ⟨(1, Multiplicative.ofAdd ((Multiplicative.toAdd z).val : ZMod (p ^ a))), by
          apply Multiplicative.toAdd.injective
          change ZMod.castHom hpa (ZMod p) ((Multiplicative.toAdd z).val : ZMod (p ^ a)) =
            Multiplicative.toAdd z
          rw [ZMod.castHom_apply, ZMod.cast_natCast hpa, ZMod.natCast_zmod_val]⟩
      have hker_idx : φ.ker.index = p := by
        rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hφ_surj, Subgroup.card_top,
          Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      let M := φ.ker.comap eBA.toMonoidHom
      have hM_co : IsCoatom M := Subgroup.isCoatom_of_index_prime (by
        rw [Subgroup.index_comap_of_surjective _ eBA.surjective, hker_idx]; exact hp)
      obtain ⟨x, hx⟩ := exists_pow_ne_one_of_allowed hp hk (hmax M hM_co)
      apply hx
      have hxp : (eBA x.1) ^ (p ^ (k - 2)) = 1 := by
        have h1 : (eBA x.1).1 ^ (p ^ (k - 2)) = 1 := by
          obtain ⟨q, hq⟩ := Nat.pow_dvd_pow p hb_le_k2; rw [hq, pow_mul]
          have hpow_b : (eBA x.1).1 ^ (p ^ b) = 1 :=
            Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])
          rw [hpow_b, one_pow]
        have h2 : (eBA x.1).2 ^ (p ^ (k - 2)) = 1 := by
          have ha_eq : p ^ (a - 1) * p = p ^ a := by rw [← pow_succ, Nat.sub_add_cancel ha_pos]
          have hcast0 : ZMod.castHom (ha_eq ▸ dvd_mul_left p (p ^ (a - 1))) (ZMod p)
              (Multiplicative.toAdd (eBA x.1).2) = 0 := Multiplicative.ofAdd.injective x.2
          have hpmul : ((p ^ (a - 1) : ℕ) : ZMod (p ^ a)) * Multiplicative.toAdd (eBA x.1).2 = 0 :=
            (ZMod.natCast_mul_eq_zero_iff p ha_eq (pow_ne_zero _ hp.ne_zero) _).mpr hcast0
          obtain ⟨q, hq⟩ := Nat.pow_dvd_pow p ha_sub_le; rw [hq, pow_mul]
          have hpow_a : (eBA x.1).2 ^ (p ^ (a - 1)) = 1 :=
            Multiplicative.toAdd.injective (by simpa [nsmul_eq_mul] using hpmul)
          rw [hpow_a, one_pow]
        exact Prod.ext h1 h2
      exact Subtype.ext (eBA.injective (by simpa using hxp))

private lemma inductiveStep_cyclic_maximal {p k : ℕ} (hp : p.Prime)
    (hk : (p ≠ 2 ∧ 4 ≤ k) ∨ 4 < k) {G : Type*} [Group G]
    (hcard : Nat.card G = p ^ (k + 1)) (hnc : ¬ IsMulCommutative G)
    (hordp : Nat.card {H : Subgroup G // Nat.card H = p} ≤ p + 1)
    (hmax : ∀ M : Subgroup G, IsCoatom M → AllowedMaximal p k M)
    (hcyc : ∃ M : Subgroup G, IsCoatom M ∧ IsCyclic M) :
    Nonempty (G ≃* ModularMaximalCyclicGroup p (k - 2)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨M, hMco, hMcyc⟩ := hcyc
  have hMidx : M.index = p := (hG.normal_and_index_eq_prime_of_isCoatom hMco).2
  rcases eq_or_ne p 2 with rfl | hp2
  · have hk4 : 4 < k := hk.resolve_left (fun h ↦ h.1 rfl)
    have hncycG : ¬ IsCyclic G := fun _ ↦ hnc inferInstance
    rcases IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two hcard hncycG hMidx with
      h1 | ⟨-, ⟨e⟩⟩ | ⟨-, ⟨e⟩⟩ | ⟨-, ⟨e⟩⟩ | ⟨-, ⟨e⟩⟩
    · obtain ⟨e⟩ := h1; exact absurd ((isMulCommutative_congr e).mpr inferInstance) hnc
    · rw [show k + 1 - 3 = k - 2 by omega] at e; exact ⟨e⟩
    · exfalso
      have hm_ne : 2 ^ (k - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
      have h2eq : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
      have h2 := dihedral_natCard_order_two_subgroups_even hm_ne
      rw [← h2eq, ← natCard_order_prime_subgroups_congr e 2] at h2
      have hpow5 : 2 ^ 5 ≤ 2 ^ (k - 1) * 2 := by
        calc 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 2 ^ (k - 1) * 2 := by rw [← pow_succ]; congr 1; omega
      omega
    · exfalso
      have hk1 : 1 ≤ k - 1 := by omega
      rw [show k + 1 - 2 = k - 1 by omega] at e
      obtain ⟨M₀, hM₀co, ⟨eM₀⟩⟩ := quaternion_exists_isCoatom_mulEquiv_pred hk1
      have hk_eq : k - 1 - 1 = k - 2 := by omega
      rw [hk_eq] at eM₀
      let M' := M₀.comap e.toMonoidHom
      have hM'co : IsCoatom M' := by
        have hidx : M'.index = 2 := by
          rw [Subgroup.index_comap_of_surjective _ e.surjective]
          have : Group.IsNilpotent (QuaternionGroup (2 ^ (k - 1))) :=
            (IsPGroup.of_card (QuaternionGroup.nat_card_two_pow (k - 1))).isNilpotent
          exact ((IsPGroup.of_card (QuaternionGroup.nat_card_two_pow
            (k - 1))).normal_and_index_eq_prime_of_isCoatom hM₀co).2
        exact Subgroup.isCoatom_of_index_prime (by rw [hidx]; exact Nat.prime_two)
      have hM'iso : M' ≃* QuaternionGroup (2 ^ (k - 2)) :=
        (MulEquiv.ofBijective ((e.toMonoidHom.domRestrict M').codRestrict M₀ (fun x ↦ x.2))
          ⟨fun a b h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)), fun ⟨y, hy⟩ ↦
            ⟨⟨e.symm y, by simp [M', hy]⟩, Subtype.ext (e.apply_symm_apply y)⟩⟩).trans eM₀
      have hnotcomm : ¬ IsMulCommutative M' := by
        rw [isMulCommutative_congr hM'iso, QuaternionGroup.commutative_iff]
        have : 2 ^ 3 ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hM'max := hmax M' hM'co; dsimp only [AllowedMaximal] at hM'max
      rcases hM'max with h1 | h2 | h3
      · obtain ⟨eC⟩ := h1; exact hnotcomm ((isMulCommutative_congr eC).mpr inferInstance)
      · obtain ⟨eP⟩ := h2; exact hnotcomm ((isMulCommutative_congr eP).mpr inferInstance)
      · obtain ⟨eMod⟩ := h3
        have hc1 := natCard_order_prime_subgroups_congr hM'iso 2
        have hc2 := natCard_order_prime_subgroups_congr eMod 2
        rw [quaternion_natCard_order_two_subgroups (pow_ne_zero _ two_ne_zero)] at hc1
        rw [modular_natCard_order_prime_subgroups Nat.prime_two
          (Or.inr (by omega : 0 < k - 3))] at hc2
        omega
    · exfalso
      have h2 := semidihedral_natCard_order_two_subgroups (k + 1 - 4)
      rw [← natCard_order_prime_subgroups_congr e 2] at h2
      have hpow3 : 2 ^ 3 ≤ 2 ^ (k + 1 - 4 + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  · exact nonempty_mulEquiv_modular_of_isCoatom_isCyclic_odd hp hp2 (by omega) hcard hnc
      ⟨M, hMcyc, hMidx⟩

private lemma sub_structure_of_zpowers {p k : ℕ} (hp : p.Prime) (hk : 4 ≤ k)
    {X : Type*} [Group X] (hX_card : Nat.card X = p ^ k) {z₀ s₀ : X}
    (hfrat : frattini X = Subgroup.zpowers z₀) (hord_z₀ : orderOf z₀ = p ^ (k - 2))
    (hs₀_pow : s₀ ^ p = 1) (hord_s₀ : orderOf s₀ = p) (hcomm : Commute z₀ s₀)
    (hdisj : Subgroup.zpowers z₀ ⊓ Subgroup.zpowers s₀ = ⊥)
    (Φ : Subgroup X) (hΦ_idx : Φ.index = p) (hΦ_tor : ∀ x : X, x ^ p = 1 → x ∈ Φ) :
    Φ = Subgroup.zpowers z₀ ⊔ Subgroup.zpowers s₀ ∧
      Nonempty (↥Φ ≃* Multiplicative (ZMod (p ^ (k - 2))) × Multiplicative (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (k - 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Finite X := Nat.finite_of_card_ne_zero (by rw [hX_card]; exact pow_ne_zero _ hp.ne_zero)
  have hnorm_z₀ : (Subgroup.zpowers z₀).Normal := by
    rw [← hfrat]; infer_instance
  let H := Subgroup.zpowers z₀ ⊔ Subgroup.zpowers s₀
  have hH_le : H ≤ Φ := sup_le
    (hfrat ▸ frattini_le_coatom (Subgroup.isCoatom_of_index_prime (hΦ_idx ▸ hp)))
    (Subgroup.zpowers_le.mpr (hΦ_tor s₀ hs₀_pow))
  have hH_card : Nat.card H = p ^ (k - 1) := by
    have hcm := card_sup_mul_card_inf_of_normal (Subgroup.zpowers z₀) (Subgroup.zpowers s₀)
    rw [hdisj, Subgroup.card_bot, mul_one, Nat.card_zpowers, Nat.card_zpowers, hord_z₀,
      hord_s₀, ← pow_succ, show k - 2 + 1 = k - 1 by omega] at hcm
    exact hcm
  have hH_eq : H = Φ := Subgroup.eq_of_le_of_card_ge hH_le (by
    rw [hH_card, card_of_index_prime hp (by rw [hX_card, show k - 1 + 1 = k by omega]) hΦ_idx])
  obtain ⟨eH⟩ := zpowers_sup_zpowers_mulEquiv hcomm hord_z₀ hord_s₀ hdisj
  exact ⟨hH_eq.symm, ⟨(MulEquiv.subgroupCongr hH_eq.symm).trans eH.symm⟩⟩

private lemma prod_zmod_sub_structure {p k : ℕ} (hp : p.Prime) (hk : 4 ≤ k) :
    let A := Multiplicative (ZMod (p ^ (k - 1))) × Multiplicative (ZMod p)
    IsCyclic (frattini A) ∧ Nat.card (frattini A) = p ^ (k - 2) ∧
      ∀ Φ : Subgroup A, Φ.index = p → (∀ x : A, x ^ p = 1 → x ∈ Φ) →
        Nonempty (↥Φ ≃* Multiplicative (ZMod (p ^ (k - 2))) × Multiplicative (ZMod p)) ∧
        ∀ g : A, g ∉ Φ → (g ^ p) ^ p ≠ 1 ∧ (p = 2 → 5 ≤ k → (g ^ 4) ^ 2 ≠ 1) := by
  intro A
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hA_card : Nat.card A = p ^ k := by
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod, ← pow_succ, show k - 1 + 1 = k by omega]
  let z₀ : A := (Multiplicative.ofAdd (p : ZMod (p ^ (k - 1))), 1)
  have hfrat : frattini A = Subgroup.zpowers z₀ := by
    rw [(IsPGroup.of_card hA_card).frattini_eq_top_agemo_one]
    refine le_antisymm (Subgroup.agemo_le_iff.mpr fun ⟨x, y⟩ _ ↦ ?_) (Subgroup.zpowers_le.mpr ?_)
    · rw [pow_one]
      refine Subgroup.mem_zpowers_iff.mpr ⟨((Multiplicative.toAdd x).val : ℤ), ?_⟩
      rw [Prod.ext_iff]; constructor
      · apply Multiplicative.toAdd.injective
        change Multiplicative.toAdd ((Multiplicative.ofAdd (p : ZMod (p ^ (k - 1)))) ^
          ((Multiplicative.toAdd x).val : ℤ)) = Multiplicative.toAdd (x ^ p)
        rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
          toAdd_pow, nsmul_eq_mul, mul_comm]
      · change (1 : Multiplicative (ZMod p)) ^ ((Multiplicative.toAdd x).val : ℤ) = y ^ p
        rw [one_zpow]
        exact (Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])).symm
    · have h1 : ((Multiplicative.ofAdd (1 : ZMod (p ^ (k - 1))),
          (1 : Multiplicative (ZMod p)))) ^ p = z₀ :=
        Prod.ext (Multiplicative.toAdd.injective (by simp [z₀])) (by simp [z₀])
      have hmem : ((Multiplicative.ofAdd (1 : ZMod (p ^ (k - 1))),
          (1 : Multiplicative (ZMod p)))) ^ (p ^ 1) ∈ Subgroup.agemo p 1 (⊤ : Subgroup A) :=
        Subgroup.pow_mem_agemo (Subgroup.mem_top _)
      rw [pow_one, h1] at hmem; exact hmem
  have hord_z₀ : orderOf z₀ = p ^ (k - 2) := by
    rw [Prod.orderOf, orderOf_one, Nat.lcm_one_right]
    change addOrderOf (p : ZMod (p ^ (k - 1))) = p ^ (k - 2)
    rw [ZMod.addOrderOf_coe p (pow_ne_zero _ hp.ne_zero),
      Nat.gcd_eq_right (dvd_pow_self p (by omega)),
      show p ^ (k - 1) = p * p ^ (k - 2) by rw [← pow_succ']; congr 1; omega,
      Nat.mul_div_cancel_left _ hp.pos]
  let s₀ : A := (1, Multiplicative.ofAdd 1)
  have hs₀_pow : s₀ ^ p = 1 :=
    Prod.ext (one_pow p) (Multiplicative.toAdd.injective (by
      change Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ZMod p)) ^ p) = 0
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_self]))
  have hord_s₀ : orderOf s₀ = p := orderOf_eq_prime hs₀_pow fun h ↦
    one_ne_zero (Multiplicative.ofAdd.injective (congrArg Prod.snd h))
  have hdisj : Subgroup.zpowers z₀ ⊓ Subgroup.zpowers s₀ = ⊥ := by
    rw [eq_bot_iff]; rintro ⟨u, v⟩ ⟨hu, hv⟩
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hu
    obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp hv
    rw [Prod.ext_iff] at ha hb
    have hb1 : (1 : Multiplicative (ZMod (p ^ (k - 1)))) ^ b = u := hb.1
    have ha2 : (1 : Multiplicative (ZMod p)) ^ a = v := ha.2
    rw [one_zpow] at hb1 ha2
    exact Prod.ext hb1.symm ha2.symm
  refine ⟨hfrat ▸ inferInstance, by rw [hfrat, Nat.card_zpowers, hord_z₀],
    fun Φ hΦ_idx hΦ_tor ↦ ?_⟩
  obtain ⟨hΦ_eq, hΦ_iso⟩ := sub_structure_of_zpowers hp hk hA_card hfrat hord_z₀ hs₀_pow hord_s₀
    (Commute.all z₀ s₀) hdisj Φ hΦ_idx hΦ_tor
  refine ⟨hΦ_iso, fun ⟨x, y⟩ hg ↦ ?_⟩
  have hndvd : ¬ p ∣ (Multiplicative.toAdd x).val := fun hdvd ↦ hg (hΦ_eq ▸ by
    obtain ⟨q, hq⟩ := hdvd
    have hx_mem : (x, (1 : Multiplicative (ZMod p))) ∈ Subgroup.zpowers z₀ := by
      refine Subgroup.mem_zpowers_iff.mpr ⟨(q : ℤ), Prod.ext (Multiplicative.toAdd.injective ?_)
        (by simp [z₀])⟩
      simp only [z₀, Prod.pow_fst, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, Int.cast_natCast]
      rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x), hq, Nat.cast_mul, mul_comm]
    have hy_mem : ((1 : Multiplicative (ZMod (p ^ (k - 1)))), y) ∈ Subgroup.zpowers s₀ := by
      refine Subgroup.mem_zpowers_iff.mpr ⟨(Multiplicative.toAdd y).val, Prod.ext (by simp [s₀]) ?_⟩
      apply Multiplicative.toAdd.injective; simp [s₀]
    simpa using mul_mem (Subgroup.mem_sup_left hx_mem) (Subgroup.mem_sup_right hy_mem))
  have hcop : Nat.Coprime (Multiplicative.toAdd x).val (p ^ (k - 1)) :=
    (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right (k - 1)
  have hpow_ne : ∀ r : ℕ, r < k - 1 → ((x, y) ^ (p ^ r)) ≠ 1 := fun r hr h1 ↦ by
    have hfst := congrArg (fun z : A ↦ Multiplicative.toAdd z.1) h1
    simp only [Prod.pow_fst, toAdd_pow, nsmul_eq_mul, Prod.fst_one, toAdd_one] at hfst
    rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x), ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff] at hfst
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hcop.symm.dvd_of_dvd_mul_right hfst)
    omega
  exact ⟨by rw [← pow_mul, ← sq]; exact hpow_ne 2 (by omega), fun hp2 hk5 ↦ by
    subst hp2; rw [show ((x, y) ^ 4) ^ 2 = (x, y) ^ (2 ^ 3) by rw [← pow_mul]; rfl]
    exact hpow_ne 3 (by omega)⟩

private lemma modular_sub_structure {p k : ℕ} (hp : p.Prime) (hk : 4 ≤ k) :
    let m := k - 3
    let B := ModularMaximalCyclicGroup p m
    IsCyclic (frattini B) ∧ Nat.card (frattini B) = p ^ (k - 2) ∧
      (∀ c ∈ commutator B, c ^ p = 1) ∧
      ∀ Φ : Subgroup B, Φ.index = p → (∀ x : B, x ^ p = 1 → x ∈ Φ) →
        Nonempty (↥Φ ≃* Multiplicative (ZMod (p ^ (k - 2))) × Multiplicative (ZMod p)) ∧
        ∀ g : B, g ∉ Φ → (g ^ p) ^ p ≠ 1 ∧ (p = 2 → 5 ≤ k → (g ^ 4) ^ 2 ≠ 1) := by
  intro m B
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hm1 : 1 ≤ m := by omega
  have : NeZero (p ^ (m + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Finite B := ModularMaximalCyclicGroup.finite hp m
  have hB_card : Nat.card B = p ^ k := by rw [ModularMaximalCyclicGroup.nat_card]; congr 1; omega
  let a₀ := SplitMetacyclicGroup.a (p ^ (m + 2)) p
    (ModularMaximalCyclicGroup.scaleUnit p m) (ModularMaximalCyclicGroup.scaleUnit_pow p m)
  have ha₀_p : a₀ ^ p =
      SemidirectProduct.inl (Multiplicative.ofAdd (p : ZMod (p ^ (m + 2)))) := by
    dsimp only [a₀]; rw [SplitMetacyclicGroup.a_def, ← map_pow]
    congr 1; apply Multiplicative.toAdd.injective; simp [nsmul_eq_mul]
  have hfrat : frattini B = Subgroup.zpowers (a₀ ^ p) := by
    rw [ha₀_p, (ModularMaximalCyclicGroup.isPGroup p m).frattini_eq_top_agemo_sup_commutator]
    refine le_antisymm (sup_le (Subgroup.agemo_le_iff.mpr fun g _ ↦ ?_) ?_) ?_
    · rw [pow_one, SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]
      rcases eq_or_ne p 2 with rfl | hp2
      · rw [ModularMaximalCyclicGroup.sq_two m g]
        exact ⟨Multiplicative.toAdd g.left * (1 + ((Multiplicative.toAdd g.right).val :
          ZMod (2 ^ (m + 2))) * (2 : ZMod (2 ^ (m + 2))) ^ m), by
          congr 1; apply Multiplicative.toAdd.injective; simp [mul_assoc]⟩
      · rw [ModularMaximalCyclicGroup.pow_of_odd (hp.odd_of_ne_two hp2) g]
        exact ⟨Multiplicative.toAdd g.left, rfl⟩
    · rw [ModularMaximalCyclicGroup.commutator_eq_zpowers, Subgroup.zpowers_le,
        SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]
      exact ⟨(p : ZMod (p ^ (m + 2))) ^ m, by
        congr 1; apply Multiplicative.toAdd.injective; simp [pow_succ']⟩
    · rw [Subgroup.zpowers_le, ← ha₀_p]
      have hmem : a₀ ^ (p ^ 1) ∈ Subgroup.agemo p 1 (⊤ : Subgroup B) :=
        Subgroup.pow_mem_agemo (Subgroup.mem_top a₀)
      rw [pow_one] at hmem
      exact Subgroup.mem_sup_left hmem
  have hord_ap : orderOf (a₀ ^ p) = p ^ (k - 2) := by
    rw [ha₀_p, orderOf_injective (SemidirectProduct.inl : Multiplicative (ZMod (p ^ (m + 2))) →* B)
      SemidirectProduct.inl_injective]
    change addOrderOf (p : ZMod (p ^ (m + 2))) = p ^ (k - 2)
    rw [ZMod.addOrderOf_coe p (pow_ne_zero _ hp.ne_zero),
      Nat.gcd_eq_right (dvd_pow_self p (by omega)),
      show p ^ (m + 2) = p * p ^ (k - 2) by rw [← pow_succ']; congr 1; omega,
      Nat.mul_div_cancel_left _ hp.pos]
  have hcomm_pow : ∀ c ∈ commutator B, c ^ p = 1 := fun c hc ↦ by
    have hcard_c := ModularMaximalCyclicGroup.natCard_commutator hp m
    have hpow := pow_card_eq_one' (x := (⟨c, hc⟩ : commutator B))
    have hc_pow : c ^ Nat.card (commutator B) = 1 := congrArg Subtype.val hpow
    rwa [hcard_c] at hc_pow
  let s₀ := SplitMetacyclicGroup.s (p ^ (m + 2)) p
    (ModularMaximalCyclicGroup.scaleUnit p m) (ModularMaximalCyclicGroup.scaleUnit_pow p m)
  have hs₀_pow : s₀ ^ p = 1 := by
    have h1 : (Multiplicative.ofAdd (1 : ZMod p)) ^ p = 1 :=
      Multiplicative.toAdd.injective (by
        rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_self, toAdd_one])
    dsimp only [s₀]; rw [SplitMetacyclicGroup.s_def, ← SemidirectProduct.inr.map_pow, h1, map_one]
  have hord_s₀ : orderOf s₀ = p := orderOf_eq_prime hs₀_pow fun h ↦ by
    have := congrArg (fun g : B ↦ Multiplicative.toAdd g.right) h; simp [s₀] at this
  have hap_center : a₀ ^ p ∈ Subgroup.center B := by
    rw [ha₀_p, ModularMaximalCyclicGroup.center_eq_zpowers hp m]; exact Subgroup.mem_zpowers _
  have hdisj : Subgroup.zpowers (a₀ ^ p) ⊓ Subgroup.zpowers s₀ = ⊥ := by
    rw [eq_bot_iff]; rintro g ⟨hg1, hg2⟩
    obtain ⟨_, ht₁⟩ := Subgroup.mem_zpowers_iff.mp (ha₀_p ▸ hg1)
    obtain ⟨_, ht₂⟩ := Subgroup.mem_zpowers_iff.mp hg2
    have hgl : g.left = 1 := by
      rw [← ht₂]; dsimp only [s₀]; rw [SplitMetacyclicGroup.s_def, ← map_zpow,
        SemidirectProduct.left_inr]
    have hgr : g.right = 1 := by rw [← ht₁, ← map_zpow, SemidirectProduct.right_inl]
    exact SemidirectProduct.ext hgl hgr
  refine ⟨hfrat ▸ inferInstance, by rw [hfrat, Nat.card_zpowers, hord_ap], hcomm_pow,
    fun Φ hΦ_idx hΦ_tor ↦ ?_⟩
  obtain ⟨hΦ_eq, hΦ_iso⟩ := sub_structure_of_zpowers hp hk hB_card hfrat hord_ap hs₀_pow hord_s₀
    ((Subgroup.mem_center_iff.mp hap_center s₀).symm) hdisj Φ hΦ_idx hΦ_tor
  refine ⟨hΦ_iso, fun g hg ↦ ?_⟩
  have hndvd : ¬ p ∣ (Multiplicative.toAdd g.left).val := fun hdvd ↦ hg (hΦ_eq ▸ by
    obtain ⟨q, hq⟩ := hdvd
    have hg_eq : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right :=
      (SemidirectProduct.inl_left_mul_inr_right g).symm
    have h1 : (SemidirectProduct.inl g.left : B) ∈ Subgroup.zpowers (a₀ ^ p) := by
      refine Subgroup.mem_zpowers_iff.mpr ⟨(q : ℤ), ?_⟩
      rw [ha₀_p, ← map_zpow]; congr 1; apply Multiplicative.toAdd.injective
      simp only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, Int.cast_natCast]
      rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd g.left), hq, Nat.cast_mul, mul_comm]
    have h2 : (SemidirectProduct.inr g.right : B) ∈ Subgroup.zpowers s₀ := by
      refine Subgroup.mem_zpowers_iff.mpr ⟨(Multiplicative.toAdd g.right).val, ?_⟩
      dsimp only [s₀]; rw [SplitMetacyclicGroup.s_def, ← map_zpow]
      congr 1; apply Multiplicative.toAdd.injective; simp [zsmul_eq_mul]
    exact hg_eq ▸ mul_mem (Subgroup.mem_sup_left h1) (Subgroup.mem_sup_right h2))
  have hcop : Nat.Coprime (Multiplicative.toAdd g.left).val (p ^ (m + 2)) :=
    (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right (m + 2)
  have hpow2 : p = 2 → ∀ t : ℕ, t + 1 < m + 2 → (g ^ 2) ^ (2 ^ t) ≠ 1 := fun hp2 t ht h1 ↦ by
    subst hp2
    rw [ModularMaximalCyclicGroup.sq_two m g, ← map_pow] at h1
    have h2 := congrArg Multiplicative.toAdd (SemidirectProduct.inl_injective h1)
    simp only [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul] at h2
    have hu := ModularMaximalCyclicGroup.isUnit_one_add_val_mul_two_pow hm1
      (Multiplicative.toAdd g.right)
    rw [show ((2 ^ t : ℕ) : ZMod (2 ^ (m + 2))) * (2 * Multiplicative.toAdd g.left *
        (1 + ((Multiplicative.toAdd g.right).val : ZMod (2 ^ (m + 2))) *
          (2 : ZMod (2 ^ (m + 2))) ^ m)) =
        (((2 ^ (t + 1) : ℕ) : ZMod (2 ^ (m + 2))) * Multiplicative.toAdd g.left) *
          (1 + ((Multiplicative.toAdd g.right).val : ZMod (2 ^ (m + 2))) *
            (2 : ZMod (2 ^ (m + 2))) ^ m) by push_cast; rw [pow_succ' 2 t]; ring,
      hu.mul_left_eq_zero, ← ZMod.natCast_zmod_val (Multiplicative.toAdd g.left), ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff] at h2
    have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (hcop.symm.dvd_of_dvd_mul_right h2)
    omega
  refine ⟨fun h1 ↦ ?_, fun hp2 hk5 h8 ↦ hpow2 hp2 2 (by omega) (by
    rw [← pow_mul]; rw [← pow_mul] at h8; exact h8)⟩
  rcases eq_or_ne p 2 with rfl | hp2
  · exact hpow2 rfl 1 (by omega) (by simpa using h1)
  · have h1' : (SemidirectProduct.inl (Multiplicative.ofAdd
        ((p : ZMod (p ^ (m + 2))) * Multiplicative.toAdd g.left)) : B) ^ p = 1 := by
      rw [← ModularMaximalCyclicGroup.pow_of_odd (hp.odd_of_ne_two hp2) g]; exact h1
    rw [← map_pow] at h1'
    have h2 := congrArg Multiplicative.toAdd (SemidirectProduct.inl_injective h1')
    simp only [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul] at h2
    rw [← mul_assoc, ← Nat.cast_mul, ← sq p,
      ← ZMod.natCast_zmod_val (Multiplicative.toAdd g.left), ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff] at h2
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hcop.symm.dvd_of_dvd_mul_right h2)
    omega

private lemma sub_structure_transport {p k : ℕ} (hp : p.Prime) {M N : Type*} [Group M] [Group N]
    (hM_card : Nat.card M = p ^ k) (e : M ≃* N)
    (hN : IsCyclic (frattini N) ∧ Nat.card (frattini N) = p ^ (k - 2) ∧
      (∀ c ∈ commutator N, c ^ p = 1) ∧
      ∀ Ψ : Subgroup N, Ψ.index = p → (∀ x : N, x ^ p = 1 → x ∈ Ψ) →
        Nonempty (↥Ψ ≃* Multiplicative (ZMod (p ^ (k - 2))) × Multiplicative (ZMod p)) ∧
        ∀ g : N, g ∉ Ψ → (g ^ p) ^ p ≠ 1 ∧ (p = 2 → 5 ≤ k → (g ^ 4) ^ 2 ≠ 1)) :
    IsCyclic (frattini M) ∧ Nat.card (frattini M) = p ^ (k - 2) ∧
      (∀ c ∈ commutator M, c ^ p = 1) ∧
      ∀ Ψ : Subgroup M, Ψ.index = p → (∀ x : M, x ^ p = 1 → x ∈ Ψ) →
        Nonempty (↥Ψ ≃* Multiplicative (ZMod (p ^ (k - 2))) × Multiplicative (ZMod p)) ∧
        ∀ g : M, g ∉ Ψ → (g ^ p) ^ p ≠ 1 ∧ (p = 2 → 5 ≤ k → (g ^ 4) ^ 2 ≠ 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite M := Nat.finite_of_card_ne_zero (by rw [hM_card]; exact pow_ne_zero _ hp.ne_zero)
  obtain ⟨hcycN, hcardN, hcommN, hΨN⟩ := hN
  have hmap : (frattini M).map e.toMonoidHom = frattini N :=
    (IsPGroup.of_card hM_card).map_frattini_eq_of_surjective e.surjective
  let eFrat := (Subgroup.equivMapOfInjective _ e.toMonoidHom e.injective).trans
    (MulEquiv.subgroupCongr hmap)
  refine ⟨isCyclic_of_surjective eFrat.symm eFrat.symm.surjective,
    (Nat.card_congr eFrat.toEquiv).trans hcardN, fun c hc ↦ ?_, fun Ψ hΨ_idx hΨ_tor ↦ ?_⟩
  · have hmc : e c ∈ commutator N := by
      rw [_root_.commutator_def, ← Subgroup.map_top_of_surjective e.toMonoidHom e.surjective,
        ← Subgroup.map_commutator]
      exact Subgroup.mem_map_of_mem _ (_root_.commutator_def M ▸ hc)
    exact e.injective (by rw [map_pow, map_one]; exact hcommN _ hmc)
  · let ΨN := Ψ.map e.toMonoidHom
    have hΨN_idx : ΨN.index = p := by
      rw [← Subgroup.index_comap_of_surjective (f := e.toMonoidHom) ΨN e.surjective,
        Subgroup.comap_map_eq_self_of_injective e.injective, hΨ_idx]
    obtain ⟨⟨eΨN⟩, hg_pow⟩ := hΨN ΨN hΨN_idx fun x hx ↦
      ⟨e.symm x, hΨ_tor _ (e.injective (by rw [map_pow, e.apply_symm_apply, hx, map_one])),
        e.apply_symm_apply x⟩
    refine ⟨⟨(Subgroup.equivMapOfInjective Ψ e.toMonoidHom e.injective).trans eΨN⟩, fun g hg ↦ ?_⟩
    have hgN : e g ∉ ΨN := fun ⟨y, hy, hy_eq⟩ ↦ hg ((e.injective hy_eq) ▸ hy)
    have hpow := hg_pow (e g) hgN
    exact ⟨fun h1 ↦ hpow.1 (by rw [← map_pow, ← map_pow, h1, map_one]),
      fun hp2 hk5 h1 ↦ hpow.2 hp2 hk5 (by rw [← map_pow, ← map_pow, h1, map_one])⟩

private lemma inductiveStep_no_cyclic_coatom {p k : ℕ} (hp : p.Prime)
    (hk : (p ≠ 2 ∧ 4 ≤ k) ∨ 4 < k) {G : Type*} [Group G]
    (hcard : Nat.card G = p ^ (k + 1)) (hnc : ¬ IsMulCommutative G)
    (hordp : Nat.card {H : Subgroup G // Nat.card H = p} ≤ p + 1)
    (hmax : ∀ M : Subgroup G, IsCoatom M → AllowedMaximal p k M)
    (hno_cyc : ¬ ∃ M : Subgroup G, IsCoatom M ∧ IsCyclic M) :
    False := by
  classical
  have hk4 : 4 ≤ k := by rcases hk with ⟨_, h⟩ | h <;> omega
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have : Group.IsNilpotent G := hG.isNilpotent
  have hncycG : ¬ IsCyclic G := fun _ ↦ hnc inferInstance
  have hrank2 : 2 ≤ Group.rank G := by
    by_contra hlt
    exact hncycG (Group.isCyclic_iff_rank_le_one.mpr (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hlt)))
  have hM_noncyclic : ∀ M : Subgroup G, IsCoatom M →
      Nonempty (M ≃* Multiplicative (ZMod (p ^ (k - 1))) × Multiplicative (ZMod p)) ∨
        Nonempty (M ≃* ModularMaximalCyclicGroup p (k - 3)) := fun M hM ↦ by
    have hm := hmax M hM; dsimp only [AllowedMaximal] at hm
    rcases hm with h1 | h2 | h3
    · obtain ⟨eC⟩ := h1
      exact False.elim (hno_cyc ⟨M, hM, isCyclic_of_surjective eC.symm eC.symm.surjective⟩)
    · exact Or.inl h2
    · exact Or.inr h3
  have hM_ordp : ∀ M : Subgroup G, IsCoatom M →
      Nat.card {K : Subgroup M // Nat.card K = p} = p + 1 := fun M hM ↦ by
    rcases hM_noncyclic M hM with hP | hMod
    · obtain ⟨eP⟩ := hP
      let ep1 : Multiplicative (ZMod p) ≃* Multiplicative (ZMod (p ^ 1)) :=
        (ZMod.ringEquivCongr (pow_one p).symm).toAddEquiv.toMultiplicative
      rw [natCard_order_prime_subgroups_congr
        (eP.trans ((MulEquiv.refl _).prodCongr ep1)) p]
      exact natCard_order_prime_subgroups_prod_zmod hp (by omega) le_rfl
    · obtain ⟨eMod⟩ := hMod
      rw [natCard_order_prime_subgroups_congr eMod p]
      exact modular_natCard_order_prime_subgroups hp (Or.inr (by omega))
  have hP_le_frat : ∀ P₁ : Subgroup G, Nat.card P₁ = p → P₁ ≤ frattini G := by
    intro P₁ hP₁; by_contra hnot
    have hex : ∃ M₂ : Subgroup G, IsCoatom M₂ ∧ ¬ P₁ ≤ M₂ := by
      by_contra hall; push Not at hall
      exact hnot (by rw [frattini, Order.radical]; exact le_iInf₂ hall)
    obtain ⟨M₂, hM₂_co, hP₁_nle⟩ := hex
    let F := {H : Subgroup G // Nat.card H = p}
    let _ : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
    let _ := Fintype.ofFinite F
    let f : {K : Subgroup M₂ // Nat.card K = p} → {H : F // H ≠ ⟨P₁, hP₁⟩} :=
      fun K ↦ ⟨⟨K.1.map M₂.subtype, by
        rw [Nat.card_congr (Subgroup.equivMapOfInjective K.1 M₂.subtype
          M₂.subtype_injective).toEquiv.symm, K.2]⟩,
        fun heq ↦ hP₁_nle (by
          have hsub : K.1.map M₂.subtype = P₁ := congrArg (fun x : F ↦ x.1) heq
          exact hsub ▸ Subgroup.map_subtype_le K.1)⟩
    have hf_inj : Function.Injective f := fun K₁ K₂ h ↦ Subtype.ext <|
      Subgroup.map_injective M₂.subtype_injective (congrArg (fun x : {H : F // _} ↦ x.1.1) h)
    have hle1 : p + 1 ≤ Nat.card {H : F // H ≠ ⟨P₁, hP₁⟩} := by
      rw [← hM_ordp M₂ hM₂_co]; exact Nat.card_le_card_of_injective f hf_inj
    have hadd1 : Nat.card {H : F // H ≠ ⟨P₁, hP₁⟩} + 1 = Nat.card F := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_option,
        Fintype.card_congr (Equiv.optionSubtypeNe (⟨P₁, hP₁⟩ : F)), ← Nat.card_eq_fintype_card]
    have hle2 : Nat.card F ≤ p + 1 := hordp
    omega
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : Subgroup G, IsCoatom M₀ := by
    have hpos : 0 < Nat.card {M : Subgroup G | IsCoatom M} := by
      rw [hG.natCard_isCoatom_eq_geom_sum]
      exact Finset.sum_pos (fun i _ ↦ pow_pos hp.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
    obtain ⟨M₀, hM₀⟩ := (Nat.card_pos_iff.mp hpos).1; exact ⟨M₀, hM₀⟩
  let Φ := frattini G
  have hΦ_norm : Φ.Normal := inferInstance
  have hM_frat_cyc_card : ∀ (M : Subgroup G) (hM : IsCoatom M),
      IsCyclic (frattini M) ∧ Nat.card (frattini M) = p ^ (k - 2) ∧
        (∀ c ∈ commutator M, c ^ p = 1) ∧
        ∀ Ψ : Subgroup M, Ψ.index = p → (∀ x : M, x ^ p = 1 → x ∈ Ψ) →
          Nonempty (↥Ψ ≃* Multiplicative (ZMod (p ^ (k - 2))) × Multiplicative (ZMod p)) ∧
          ∀ g : M, g ∉ Ψ → (g ^ p) ^ p ≠ 1 ∧ (p = 2 → 5 ≤ k → (g ^ 4) ^ 2 ≠ 1) := fun M hM ↦ by
    have hM_card := card_of_index_prime hp hcard (hG.normal_and_index_eq_prime_of_isCoatom hM).2
    rcases hM_noncyclic M hM with hP | hMod
    · obtain ⟨eP⟩ := hP
      obtain ⟨hcycA, hcardA, hΦ_A⟩ := prod_zmod_sub_structure hp hk4
      refine sub_structure_transport hp hM_card eP ⟨hcycA, hcardA, fun c hc ↦ ?_, hΦ_A⟩
      have hbot : commutator (Multiplicative (ZMod (p ^ (k - 1))) × Multiplicative (ZMod p)) =
          ⊥ := le_bot_iff.mp (Group.Abelianization.commutator_le_ker (MonoidHom.id _))
      rw [hbot, Subgroup.mem_bot] at hc; rw [hc, one_pow]
    · obtain ⟨eMod⟩ := hMod
      exact sub_structure_transport hp hM_card eMod (modular_sub_structure hp hk4)
  have hΦ_le_M : ∀ M : Subgroup G, IsCoatom M → Φ ≤ M := fun _ hM ↦ frattini_le_coatom hM
  have hΦ_card : Nat.card Φ = p ^ (k - 1) := by
    have hM₀_card := card_of_index_prime hp hcard (hG.normal_and_index_eq_prime_of_isCoatom hM₀).2
    obtain ⟨hfrat_cyc, hfrat_card, _, _⟩ := hM_frat_cyc_card M₀ hM₀
    have hfrat_le_Φ : (frattini M₀).map M₀.subtype ≤ Φ := by
      dsimp only [Φ]
      rw [(IsPGroup.of_card hM₀_card).frattini_eq_top_agemo_sup_commutator,
        hG.frattini_eq_top_agemo_sup_commutator, Subgroup.map_sup, Subgroup.map_agemo,
        _root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
        ← MonoidHom.range_eq_map, M₀.range_subtype]
      exact sup_le ((Subgroup.agemo_mono le_top).trans le_sup_left)
        ((Subgroup.commutator_mono le_top le_top).trans le_sup_right)
    have hΦ_le := hΦ_le_M M₀ hM₀
    have hlt_left : (frattini M₀).map M₀.subtype < Φ := by
      refine lt_of_le_of_ne hfrat_le_Φ fun heq ↦ ?_
      have hΦ_cyc : IsCyclic Φ := by
        have he := Subgroup.equivMapOfInjective (frattini M₀) M₀.subtype M₀.subtype_injective
        rw [heq] at he; exact isCyclic_of_surjective he he.surjective
      have hM_le_Φ : ∀ K : Subgroup M₀, Nat.card K = p → K.map M₀.subtype ≤ Φ := fun K hK ↦
        hP_le_frat (K.map M₀.subtype) (by
          rw [Nat.card_congr (Subgroup.equivMapOfInjective K M₀.subtype
            M₀.subtype_injective).toEquiv.symm, hK])
      have hcard_le1 : Nat.card {K : Subgroup M₀ // Nat.card K = p} ≤ 1 := by
        let _ : Finite (Subgroup M₀) := Finite.of_injective _ SetLike.coe_injective
        let _ := Fintype.ofFinite {K : Subgroup M₀ // Nat.card K = p}
        rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton]
        refine ⟨fun K₁ K₂ ↦ Subtype.ext ?_⟩
        have h1 : (K₁.1.map M₀.subtype).subgroupOf Φ = (K₂.1.map M₀.subtype).subgroupOf Φ :=
          IsCyclic.subgroup_eq_iff_card_eq.mpr (by
            rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hM_le_Φ K₁.1 K₁.2)).toEquiv,
              Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hM_le_Φ K₂.1 K₂.2)).toEquiv,
              Nat.card_congr (Subgroup.equivMapOfInjective K₁.1 M₀.subtype
                M₀.subtype_injective).toEquiv.symm,
              Nat.card_congr (Subgroup.equivMapOfInjective K₂.1 M₀.subtype
                M₀.subtype_injective).toEquiv.symm, K₁.2, K₂.2])
        exact Subgroup.map_injective M₀.subtype_injective (by
          rw [← Subgroup.map_subgroupOf_eq_of_le (hM_le_Φ K₁.1 K₁.2), h1,
            Subgroup.map_subgroupOf_eq_of_le (hM_le_Φ K₂.1 K₂.2)])
      rw [hM_ordp M₀ hM₀] at hcard_le1; have := hp.two_le; omega
    have hΦ_lt_M : Φ < M₀ := lt_of_le_of_ne hΦ_le fun heq ↦ by
      have hidx_Φ : Φ.index = p ^ Group.rank G := hG.index_frattini_eq_pow_rank
      rw [heq, (hG.normal_and_index_eq_prime_of_isCoatom hM₀).2] at hidx_Φ
      have hrank1 := Nat.pow_right_injective hp.two_le (hidx_Φ.symm.trans (pow_one p).symm)
      omega
    obtain ⟨r, hr_le, hr_eq⟩ := (Nat.dvd_prime_pow hp).mp
      (hM₀_card ▸ Subgroup.card_dvd_of_le hΦ_le)
    have hr_gt : k - 2 < r := by
      by_contra hle
      have hmap_card : Nat.card ((frattini M₀).map M₀.subtype) = p ^ (k - 2) := by
        rw [Nat.card_congr (Subgroup.equivMapOfInjective (frattini M₀) M₀.subtype
          M₀.subtype_injective).toEquiv.symm, hfrat_card]
      exact hlt_left.ne (Subgroup.eq_of_le_of_card_ge hfrat_le_Φ (by
        rw [hr_eq, hmap_card]; exact Nat.pow_le_pow_right hp.pos (by omega)))
    have hr_lt : r < k := by
      by_contra hge
      exact hΦ_lt_M.ne (Subgroup.eq_of_le_of_card_ge hΦ_le (by
        rw [hM₀_card, hr_eq]; exact Nat.pow_le_pow_right hp.pos (by omega)))
    rw [hr_eq, show r = k - 1 by omega]
  have hΦ_idx_M : ∀ M : Subgroup G, IsCoatom M → (Φ.subgroupOf M).index = p := fun M hM ↦ by
    have hM_card := card_of_index_prime hp hcard (hG.normal_and_index_eq_prime_of_isCoatom hM).2
    have hmul := (Φ.subgroupOf M).card_mul_index
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hΦ_le_M M hM)).toEquiv, hΦ_card, hM_card,
      show p ^ k = p ^ (k - 1) * p by rw [← pow_succ]; congr 1; omega] at hmul
    exact Nat.mul_left_cancel (pow_pos hp.pos (k - 1)) hmul
  have hΦ_tor : ∀ M : Subgroup G, IsCoatom M →
      ∀ x : M, x ^ p = 1 → x ∈ Φ.subgroupOf M := fun M _ x hx ↦ by
    rw [Subgroup.mem_subgroupOf]
    by_cases hx1 : (x : G) = 1
    · rw [hx1]; exact one_mem Φ
    · exact (hP_le_frat (Subgroup.zpowers (x : G)) (by
        rw [Nat.card_zpowers, orderOf_eq_prime (Subtype.ext_iff.mp hx) hx1]))
        (Subgroup.mem_zpowers (x : G))
  obtain ⟨⟨eΦ₀⟩, _⟩ := (hM_frat_cyc_card M₀ hM₀).2.2.2 (Φ.subgroupOf M₀) (hΦ_idx_M M₀ hM₀)
    (hΦ_tor M₀ hM₀)
  let eΦ : Φ ≃* Multiplicative (ZMod (p ^ (k - 2))) × Multiplicative (ZMod p) :=
    (MulEquiv.subgroupCongr (Subgroup.map_subgroupOf_eq_of_le (hΦ_le_M M₀ hM₀))).symm.trans
      ((Subgroup.equivMapOfInjective (Φ.subgroupOf M₀) M₀.subtype M₀.subtype_injective).symm.trans
        eΦ₀)
  have hΦ_comm : IsMulCommutative Φ := (isMulCommutative_congr eΦ).mpr inferInstance
  let Ω := Φ.ohm p 1
  have hΩ_norm : Ω.Normal := inferInstance
  have hΩ_mem : ∀ w : G, w ∈ Ω ↔ w ∈ Φ ∧ w ^ p = 1 := fun w ↦ by
    have : IsMulCommutative Φ := hΦ_comm
    have hmap : ((⊤ : Subgroup Φ).ohm p 1).map Φ.subtype = Ω := by
      rw [Subgroup.map_ohm_of_injective Φ.subtype_injective, ← MonoidHom.range_eq_map,
        Φ.range_subtype]
    refine ⟨fun hw ↦ ?_, fun ⟨hwΦ, hwp⟩ ↦ ?_⟩
    · rw [← hmap, Subgroup.mem_map] at hw
      obtain ⟨y, hy, rfl⟩ := hw
      have hy' : (y ^ p : Φ) = 1 := by
        simpa only [pow_one] using (Subgroup.mem_top_ohm_iff_pow_eq_one (G := Φ)).mp hy
      exact ⟨y.2, by change (y.1 : G) ^ p = 1; simpa only [Subgroup.coe_pow,
        OneMemClass.coe_one] using congrArg Subtype.val hy'⟩
    · rw [← hmap, Subgroup.mem_map]
      refine ⟨⟨w, hwΦ⟩, (Subgroup.mem_top_ohm_iff_pow_eq_one (G := Φ)).mpr ?_, rfl⟩
      rw [pow_one]; exact Subtype.ext hwp
  have hsup_coatom : ∀ g : G, g ∉ Φ →
      IsCoatom (Φ ⊔ Subgroup.zpowers g) ∧
        Nat.card (Φ ⊔ Subgroup.zpowers g : Subgroup G) = p ^ k := by
    intro g hgΦ
    have hgp : g ^ p ∈ Φ := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
      exact hG.mk_quotient_frattini_pow_eq_one g
    have hM_card : Nat.card (Φ ⊔ Subgroup.zpowers g : Subgroup G) = p ^ k := by
      rw [natCard_sup_zpowers_eq_prime_mul hp hgΦ hgp, hΦ_card, ← pow_succ',
        show k - 1 + 1 = k by omega]
    have hM_idx : (Φ ⊔ Subgroup.zpowers g : Subgroup G).index = p := by
      have h := index_of_card_eq hp (by omega) hcard hM_card
      rwa [show k + 1 - k = 1 by omega, pow_one] at h
    exact ⟨Subgroup.isCoatom_of_index_prime (hM_idx ▸ hp), hM_card⟩
  have hg_pow_nmem : ∀ g : G, g ∉ Φ →
      (g ^ p) ^ p ≠ 1 ∧ (p = 2 → 5 ≤ k → (g ^ 4) ^ 2 ≠ 1) := fun g hgΦ ↦ by
    let M := Φ ⊔ Subgroup.zpowers g
    obtain ⟨hM_co, _⟩ := hsup_coatom g hgΦ
    obtain ⟨_, _, _, hM_pow⟩ := hM_frat_cyc_card M hM_co
    have hgM : g ∈ M := Subgroup.mem_sup_right (Subgroup.mem_zpowers g)
    have hp12 := (hM_pow (Φ.subgroupOf M) (hΦ_idx_M M hM_co) (hΦ_tor M hM_co)).2 ⟨g, hgM⟩
      (by simpa [Subgroup.mem_subgroupOf] using hgΦ)
    exact ⟨fun h ↦ hp12.1 (Subtype.ext h), fun hp2 hk5 h ↦ hp12.2 hp2 hk5 (Subtype.ext h)⟩
  have hcomm_Φ_Ω : ∀ g : G, ∀ f ∈ Φ, ⁅g, f⁆ ∈ Ω := fun g f hfΦ ↦ (hΩ_mem ⁅g, f⁆).mpr ⟨
    hG.commutator_le_frattini (_root_.commutator_def G ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top f)), by
    by_cases hgΦ : g ∈ Φ
    · have h2 : g * f = f * g := congrArg Subtype.val (hΦ_comm.is_comm.comm ⟨g, hgΦ⟩ ⟨f, hfΦ⟩)
      rw [commutatorElement_eq_one_iff_mul_comm.mpr h2, one_pow]
    · let M := Φ ⊔ Subgroup.zpowers g
      obtain ⟨hM_co, _⟩ := hsup_coatom g hgΦ
      have hcomm_mem : ⁅(⟨g, Subgroup.mem_sup_right (Subgroup.mem_zpowers g)⟩ : M),
          ⟨f, Subgroup.mem_sup_left hfΦ⟩⁆ ∈ commutator M :=
        _root_.commutator_def M ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
          (Subgroup.mem_top _)
      exact congrArg Subtype.val ((hM_frat_cyc_card M hM_co).2.2.1 _ hcomm_mem)⟩
  let π : G →* G ⧸ Ω := QuotientGroup.mk' Ω
  let Φhat := Φ.map π
  have hΦhat_le_Z : Φhat ≤ Subgroup.center (G ⧸ Ω) := by
    rintro _ ⟨f, hfΦ, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change π g * π f = π f * π g
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hcomm_Φ_Ω g f hfΦ
  have hΦhat_cyc : IsCyclic Φhat := by
    let ψ : Φ →* G ⧸ Ω := π.comp Φ.subtype
    have hψ_ker : ψ.ker = (⊤ : Subgroup Φ).ohm p 1 := by
      ext ⟨f, hfΦ⟩
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, Subgroup.coe_subtype,
        QuotientGroup.eq_one_iff, hΩ_mem, Subgroup.mem_top_ohm_iff_pow_eq_one]
      exact ⟨fun h ↦ Subtype.ext (by
        have h1 : (f ^ p : G) = 1 := h.2
        simpa only [pow_one, Subgroup.coe_pow, OneMemClass.coe_one] using h1), fun h ↦ ⟨hfΦ, by
        have h1 : (⟨f, hfΦ⟩ : Φ) ^ (p ^ 1) = 1 := h
        rw [pow_one] at h1
        exact congrArg Subtype.val h1⟩⟩
    have hψ_range : ψ.range = Φhat := by
      ext q; simp only [ψ, Φhat, MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.coe_subtype,
        Subgroup.mem_map]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, hx⟩, fun ⟨x, hx, hx2⟩ ↦ ⟨⟨x, hx⟩, hx2⟩⟩
    have h1 : Φhat ≃* (Φ ⧸ (⊤ : Subgroup Φ).ohm p 1) :=
      ((MulEquiv.subgroupCongr hψ_range.symm).trans
        (QuotientGroup.quotientKerEquivRange ψ).symm).trans
        (QuotientGroup.quotientMulEquivOfEq hψ_ker)
    have _ : IsMulCommutative Φ := hΦ_comm
    have h2 := Subgroup.quotientTopOhmMulEquivTopAgemo (G := Φ) p 1
    let eAg : (⊤ : Subgroup Φ).agemo p 1 ≃*
        (⊤ : Subgroup (Multiplicative (ZMod (p ^ (k - 2))) ×
          Multiplicative (ZMod p))).agemo p 1 :=
      (Subgroup.equivMapOfInjective _ eΦ.toMonoidHom eΦ.injective).trans
        (MulEquiv.subgroupCongr (by rw [Subgroup.map_agemo eΦ.toMonoidHom,
          Subgroup.map_top_of_surjective _ eΦ.surjective]))
    have hAg_cyc : IsCyclic ((⊤ : Subgroup (Multiplicative (ZMod (p ^ (k - 2))) ×
        Multiplicative (ZMod p))).agemo p 1) := by
      let H₀ : Subgroup (Multiplicative (ZMod (p ^ (k - 2))) × Multiplicative (ZMod p)) :=
        (MonoidHom.snd (Multiplicative (ZMod (p ^ (k - 2)))) (Multiplicative (ZMod p))).ker
      have hle : (⊤ : Subgroup (Multiplicative (ZMod (p ^ (k - 2))) ×
          Multiplicative (ZMod p))).agemo p 1 ≤ H₀ := by
        rw [Subgroup.agemo_le_iff]; rintro ⟨u, v⟩ _
        rw [pow_one, MonoidHom.mem_ker, MonoidHom.coe_snd, Prod.pow_snd]
        apply Multiplicative.toAdd.injective; simp [nsmul_eq_mul]
      have hH₀_cyc : IsCyclic H₀ := by
        let eH₀ : Multiplicative (ZMod (p ^ (k - 2))) ≃* H₀ :=
          { toFun := fun u ↦ ⟨(u, 1), rfl⟩, invFun := fun x ↦ x.1.1
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨⟨_, _⟩, hx⟩ ↦ Subtype.ext (Prod.ext rfl hx.symm)
            map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (mul_one 1).symm) }
        exact isCyclic_of_surjective eH₀ eH₀.surjective
      exact Subgroup.isCyclic_of_le hle
    exact isCyclic_of_surjective (h1.trans (h2.trans eAg)).symm
      (h1.trans (h2.trans eAg)).symm.surjective
  obtain ⟨x, hxΦ⟩ : ∃ x : G, x ∉ Φ := by
    by_contra hall; push Not at hall
    have hidx : Φ.index = p ^ Group.rank G := hG.index_frattini_eq_pow_rank
    have htop : Φ = ⊤ := eq_top_iff.mpr fun g _ ↦ hall g
    rw [htop, Subgroup.index_top] at hidx
    have h0 := (Nat.pow_eq_one.mp hidx.symm).resolve_left hp.ne_one
    omega
  let Mx := Φ ⊔ Subgroup.zpowers x
  have hxp : x ^ p ∈ Φ := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact hG.mk_quotient_frattini_pow_eq_one x
  have hMx_card : Nat.card Mx = p ^ k := (hsup_coatom x hxΦ).2
  have hMx_ne_top : Mx ≠ ⊤ := fun htop ↦ by
    have h := congrArg (fun S : Subgroup G ↦ Nat.card S) htop
    rw [hMx_card, Subgroup.card_top, hcard] at h
    exact (by omega : k ≠ k + 1) (Nat.pow_right_injective hp.two_le h)
  obtain ⟨y, hyMx⟩ : ∃ y : G, y ∉ Mx := by
    by_contra hall; push Not at hall; exact hMx_ne_top (eq_top_iff.mpr fun g _ ↦ hall g)
  have hyΦ : y ∉ Φ := fun h ↦ hyMx (Subgroup.mem_sup_left h)
  have hyp : y ^ p ∈ Φ := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact hG.mk_quotient_frattini_pow_eq_one y
  have hxy_nmem : ∀ n : ℤ, x * y ^ n ∉ Φ := fun n h ↦ by
    let My := Φ ⊔ Subgroup.zpowers y
    have hMy_card : Nat.card My = p ^ k := (hsup_coatom y hyΦ).2
    have hx_My : x ∈ My := by
      rw [show x = (x * y ^ n) * y ^ (-n) by
        rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]]
      exact mul_mem (Subgroup.mem_sup_left h) (Subgroup.mem_sup_right (zpow_mem
        (Subgroup.mem_zpowers y) (-n)))
    have hMx_eq_My : Mx = My := Subgroup.eq_of_le_of_card_ge
      (sup_le le_sup_left (Subgroup.zpowers_le.mpr hx_My)) (by rw [hMx_card, hMy_card])
    exact hyMx (hMx_eq_My ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers y))
  have hyx_nmem : ∀ n : ℤ, y * x ^ n ∉ Φ := fun n h ↦ hyMx <| by
    rw [show y = (y * x ^ n) * x ^ (-n) by
      rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]]
    exact mul_mem (Subgroup.mem_sup_left h) (Subgroup.mem_sup_right (zpow_mem
      (Subgroup.mem_zpowers x) (-n)))
  have hΦhat_pg : IsPGroup p Φhat := (hG.to_quotient Ω).to_subgroup Φhat
  have htotal := IsPGroup.le_total_of_isCyclic hΦhat_pg
    (Subgroup.zpowers (⟨π (x ^ p), Subgroup.mem_map_of_mem π hxp⟩ : Φhat))
    (Subgroup.zpowers (⟨π (y ^ p), Subgroup.mem_map_of_mem π hyp⟩ : Φhat))
  have hcontra_pair : ∀ (u v : G), (∀ n : ℤ, u * v ^ n ∉ Φ) →
      ∀ (hupΦ : u ^ p ∈ Φ) (hvpΦ : v ^ p ∈ Φ),
      Subgroup.zpowers (⟨π (u ^ p), Subgroup.mem_map_of_mem π hupΦ⟩ : Φhat) ≤
        Subgroup.zpowers (⟨π (v ^ p), Subgroup.mem_map_of_mem π hvpΦ⟩ : Φhat) → False := by
    intro u v huv_nmem hupΦ hvpΦ hle
    obtain ⟨m₀, hm₀⟩ := Subgroup.mem_zpowers_iff.mp (hle (Subgroup.mem_zpowers _))
    have hm₀' : (π (v ^ p)) ^ m₀ = π (u ^ p) := congrArg Subtype.val hm₀
    have hord_vp : 0 < orderOf (π (v ^ p)) := orderOf_pos _
    let m₁ : ℤ := (-m₀) % (orderOf (π (v ^ p)) : ℤ)
    let n₀ : ℕ := m₁.toNat
    have hn₀_cast : (n₀ : ℤ) = m₁ := Int.toNat_of_nonneg (Int.emod_nonneg _
      (by exact_mod_cast hord_vp.ne'))
    have hpow_prod : (π u) ^ p * (π (v ^ n₀)) ^ p = 1 := by
      have h1 : (π (v ^ p)) ^ (n₀ : ℤ) = (π (u ^ p))⁻¹ := by
        rw [hn₀_cast, show (π (v ^ p)) ^ m₁ = (π (v ^ p)) ^ (-m₀) from
          zpow_eq_zpow_iff_modEq.mpr (Int.mod_modEq (-m₀) _), zpow_neg, hm₀']
      calc (π u) ^ p * (π (v ^ n₀)) ^ p
          = π (u ^ p) * π ((v ^ n₀) ^ p) := by rw [← map_pow, ← map_pow]
        _ = π (u ^ p) * π ((v ^ p) ^ n₀) := by rw [← pow_mul, mul_comm n₀ p, pow_mul]
        _ = π (u ^ p) * (π (v ^ p)) ^ (n₀ : ℤ) := by rw [map_pow π (v ^ p) n₀, zpow_natCast]
        _ = 1 := by rw [h1, mul_inv_cancel]
    let g : G := u * v ^ n₀
    have hg_nmem : g ∉ Φ := by simpa only [g, zpow_natCast] using huv_nmem (n₀ : ℤ)
    have hcomm_Z : ⁅π (v ^ n₀), π u⁆ ∈ Subgroup.center (G ⧸ Ω) := hΦhat_le_Z <| by
      rw [← map_commutatorElement]
      exact Subgroup.mem_map_of_mem π (hG.commutator_le_frattini (_root_.commutator_def G ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)))
    have hcomm_u : Commute (π u) ⁅π (v ^ n₀), π u⁆ := Subgroup.mem_center_iff.mp hcomm_Z (π u)
    have hcomm_v : Commute (π (v ^ n₀)) ⁅π (v ^ n₀), π u⁆ :=
      Subgroup.mem_center_iff.mp hcomm_Z (π (v ^ n₀))
    have hcomm_p1 : ⁅π (v ^ n₀), π u⁆ ^ p = 1 := by
      have hu_Z : (π u) ^ p ∈ Subgroup.center (G ⧸ Ω) :=
        hΦhat_le_Z (by rw [← map_pow]; exact Subgroup.mem_map_of_mem π hupΦ)
      have h1 : ⁅π (v ^ n₀), (π u) ^ p⁆ = 1 :=
        commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hu_Z (π (v ^ n₀)))
      rw [← h1]
      exact hcomm_u.commutatorElement_pow_right p
    rcases eq_or_ne p 2 with rfl | hp2
    · have hk5 : 5 ≤ k := hk.resolve_left (fun h ↦ h.1 rfl)
      have h2_eq : (π g) ^ 2 = ⁅π (v ^ n₀), π u⁆ := by
        dsimp only [g]
        rw [map_mul, hcomm_u.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two hcomm_v 2,
          hpow_prod, one_mul, Nat.choose_self, pow_one]
      have h4_eq : π (g ^ 4) = 1 := by
        rw [map_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2_eq, hcomm_p1]
      exact (hg_pow_nmem g hg_nmem).2 rfl hk5
        ((hΩ_mem (g ^ 4)).mp ((QuotientGroup.eq_one_iff (g ^ 4)).mp h4_eq)).2
    · obtain ⟨q, hq⟩ := show p ∣ p.choose 2 by
        rw [Nat.choose_two_right, Nat.mul_div_assoc _ (Nat.Odd.sub_odd (hp.odd_of_ne_two hp2)
          odd_one).two_dvd]
        exact dvd_mul_right p _
      have hp_eq : π (g ^ p) = 1 := by
        dsimp only [g]
        rw [map_pow, map_mul,
          hcomm_u.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two hcomm_v p,
          hpow_prod, one_mul, hq, pow_mul, hcomm_p1, one_pow]
      exact (hg_pow_nmem g hg_nmem).1
        ((hΩ_mem (g ^ p)).mp ((QuotientGroup.eq_one_iff (g ^ p)).mp hp_eq)).2
  rcases htotal with hxy | hyx
  · exact hcontra_pair x y hxy_nmem hxp hyp hxy
  · exact hcontra_pair y x hyx_nmem hyp hxp hyx

private lemma inductiveStep_core {p k : ℕ} (hp : p.Prime)
    (hk : (p ≠ 2 ∧ 4 ≤ k) ∨ 4 < k) {G : Type*} [Group G]
    (hcard : Nat.card G = p ^ (k + 1))
    (hordp : Nat.card {H : Subgroup G // Nat.card H = p} ≤ p + 1)
    (hmax : ∀ M : Subgroup G, IsCoatom M → AllowedMaximal p k M) :
    Nonempty (G ≃* Multiplicative (ZMod (p ^ (k + 1)))) ∨
      Nonempty (G ≃* Multiplicative (ZMod (p ^ k)) × Multiplicative (ZMod p)) ∨
      Nonempty (G ≃* ModularMaximalCyclicGroup p (k - 2)) := by
  have hk4 : 4 ≤ k := by rcases hk with ⟨_, h⟩ | h <;> omega
  by_cases hcomm : IsMulCommutative G
  · rcases inductiveStep_abelian hp hk4 hcard hordp hmax hcomm with hC | hP
    · exact Or.inl hC
    · exact Or.inr (Or.inl hP)
  · by_cases hcyc : ∃ M : Subgroup G, IsCoatom M ∧ IsCyclic M
    · exact Or.inr (Or.inr (inductiveStep_cyclic_maximal hp hk hcard hcomm hordp hmax hcyc))
    · exact False.elim (inductiveStep_no_cyclic_coatom hp hk hcard hcomm hordp hmax hcyc)

end InductiveStepHelpers

section MainTheorems

/-- **Inductive step for odd primes ($k \ge 4$)**: if $G$ has order $p^{k+1}$ ($p$ odd prime,
$k \ge 4$), has at most $p + 1$ subgroups of order $p$, and every maximal subgroup of $G$ is
isomorphic to $C_{p^k}$, $C_{p^{k-1}} \times C_p$, or $\mathrm{Mod}_{p, k-3}$, then $G$ is
isomorphic to $C_{p^{k+1}}$, $C_{p^k} \times C_p$, or $\mathrm{Mod}_{p, k-2}$. -/
theorem nonempty_mulEquiv_cyclic_or_prod_or_modular_of_coatom_of_odd {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {k : ℕ} (hk : 4 ≤ k) {G : Type*} [Group G]
    (hcard : Nat.card G = p ^ (k + 1))
    (hordp : Nat.card {H : Subgroup G // Nat.card H = p} ≤ p + 1)
    (hmax : ∀ M : Subgroup G, IsCoatom M →
      Nonempty (M ≃* Multiplicative (ZMod (p ^ k))) ∨
        Nonempty (M ≃* Multiplicative (ZMod (p ^ (k - 1))) × Multiplicative (ZMod p)) ∨
        Nonempty (M ≃* ModularMaximalCyclicGroup p (k - 3))) :
    Nonempty (G ≃* Multiplicative (ZMod (p ^ (k + 1)))) ∨
      Nonempty (G ≃* Multiplicative (ZMod (p ^ k)) × Multiplicative (ZMod p)) ∨
      Nonempty (G ≃* ModularMaximalCyclicGroup p (k - 2)) :=
  inductiveStep_core hp (Or.inl ⟨hp2, hk⟩) hcard hordp hmax

/-- **Inductive step (`thm: up`, arbitrary prime $p$, $k > 4$)**: if $G$ has order $p^{k+1}$
($p$ prime, $k > 4$), has at most $p + 1$ subgroups of order $p$, and every maximal subgroup of $G$
is isomorphic to $C_{p^k}$, $C_{p^{k-1}} \times C_p$, or $\mathrm{Mod}_{p, k-3}$, then $G$ is
isomorphic to $C_{p^{k+1}}$, $C_{p^k} \times C_p$, or $\mathrm{Mod}_{p, k-2}$. -/
theorem nonempty_mulEquiv_cyclic_or_prod_or_modular_of_coatom {p : ℕ} (hp : p.Prime)
    {k : ℕ} (hk : 4 < k) {G : Type*} [Group G]
    (hcard : Nat.card G = p ^ (k + 1))
    (hordp : Nat.card {H : Subgroup G // Nat.card H = p} ≤ p + 1)
    (hmax : ∀ M : Subgroup G, IsCoatom M →
      Nonempty (M ≃* Multiplicative (ZMod (p ^ k))) ∨
        Nonempty (M ≃* Multiplicative (ZMod (p ^ (k - 1))) × Multiplicative (ZMod p)) ∨
        Nonempty (M ≃* ModularMaximalCyclicGroup p (k - 3))) :
    Nonempty (G ≃* Multiplicative (ZMod (p ^ (k + 1)))) ∨
      Nonempty (G ≃* Multiplicative (ZMod (p ^ k)) × Multiplicative (ZMod p)) ∨
      Nonempty (G ≃* ModularMaximalCyclicGroup p (k - 2)) :=
  inductiveStep_core hp (Or.inr hk) hcard hordp hmax

end MainTheorems

end Papers.arxiv_2211_14910
