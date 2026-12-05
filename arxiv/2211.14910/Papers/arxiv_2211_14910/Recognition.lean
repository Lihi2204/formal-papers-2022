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

public import PaperLib.GroupTheory.SpecificGroups.Dihedral
public import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import PaperLib.GroupTheory.SpecificGroups.Semidihedral

import PaperLib.GroupTheory.PGroup.Frattini
import TauCeti.Data.ZMod.Torsion
import TauCeti.GroupTheory.Commutator

/-!
# Universal Recognition, Prime-Order Subgroup Counts, and Odd-$p$ Cyclic-Maximal Groups

This module proves the recognition, prime-order counting, and odd-$p$ cyclic-maximal theorems
supporting the inductive step of Burrell–Cocke–McCulloch (`arXiv:2211.14910v1`):

1. **Universal recognition for `ModularMaximalCyclicGroup p m`**: universal homomorphism
   `Papers.arxiv_2211_14910.modularLiftHom`, injectivity criterion, and recognition isomorphism
   `Papers.arxiv_2211_14910.nonempty_mulEquiv_modular_of_relations` for all primes $p$ and
   $m \in \mathbb{N}$.
2. **Odd-$p$ cyclic-maximal classification**: every non-abelian group of prime-power order
   $p^{k+1}$ ($p$ odd prime, $k \ge 2$) possessing a cyclic subgroup of index $p$ is isomorphic to
   `ModularMaximalCyclicGroup p (k - 2)`
   (`Papers.arxiv_2211_14910.nonempty_mulEquiv_modular_of_isCoatom_isCyclic_odd`).
3. **Prime-order subgroup and involution counts**: the general partition identity
   $\lvert \{g \in G \mid g^p = 1\} \rvert =
   1 + (p - 1) \lvert \{H \le G \mid \lvert H \rvert = p\} \rvert$,
   exact evaluations on $D_{2m}$, $SD_m$, $Q_n$, $\mathrm{Mod}_{p, m}$, and finite abelian
   $p$-groups, and the maximal quaternion subgroup $Q_{2^{m-1}} \le Q_{2^m}$ ($m \ge 1$).

## Main declarations

* `Papers.arxiv_2211_14910.modularLiftHom`,
  `Papers.arxiv_2211_14910.modularLiftHom_apply`,
  `Papers.arxiv_2211_14910.modularLiftHom_def`,
  `Papers.arxiv_2211_14910.modularLiftHom_inl_ofAdd`,
  `Papers.arxiv_2211_14910.modularLiftHom_a`,
  `Papers.arxiv_2211_14910.modularLiftHom_s`,
  `Papers.arxiv_2211_14910.modularLiftHom_injective`,
  `Papers.arxiv_2211_14910.modularLiftMulEquiv`,
  `Papers.arxiv_2211_14910.modularLiftMulEquiv_apply`,
  `Papers.arxiv_2211_14910.nonempty_mulEquiv_modular_of_relations`: universal recognition for
  $\mathrm{Mod}_{p, m}$.
* `Papers.arxiv_2211_14910.nonempty_mulEquiv_modular_of_isCoatom_isCyclic_odd`: classification of
  odd-$p$ non-abelian $p$-groups with a cyclic maximal subgroup.
* `Papers.arxiv_2211_14910.natCard_pow_eq_one_congr`,
  `Papers.arxiv_2211_14910.natCard_order_prime_subgroups_congr`,
  `Papers.arxiv_2211_14910.natCard_pow_prime_eq_one_eq`,
  `Papers.arxiv_2211_14910.natCard_sq_eq_one_eq`,
  `Papers.arxiv_2211_14910.dihedral_natCard_order_two_subgroups_even`,
  `Papers.arxiv_2211_14910.semidihedral_natCard_order_two_subgroups`,
  `Papers.arxiv_2211_14910.quaternion_natCard_order_two_subgroups`,
  `Papers.arxiv_2211_14910.quaternion_exists_isCoatom_mulEquiv_pred`,
  `Papers.arxiv_2211_14910.modular_pow_prime_eq_one_iff`,
  `Papers.arxiv_2211_14910.modular_natCard_pow_prime_eq_one`,
  `Papers.arxiv_2211_14910.modular_natCard_order_prime_subgroups`,
  `Papers.arxiv_2211_14910.natCard_pow_prime_eq_one_pi_zmod`,
  `Papers.arxiv_2211_14910.natCard_order_prime_subgroups_prod_zmod`,
  `Papers.arxiv_2211_14910.prime_add_one_lt_natCard_order_prime_subgroups_pi`: prime-order
  subgroup counts and maximal quaternion subgroups.

## Source correspondence

* `alternative_proofs.tex` (line 27, `arXiv:2211.14910v1`):
  `nonempty_mulEquiv_modular_of_isCoatom_isCyclic_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_14910

open scoped commutatorElement

/-! ### 1. Universal Homomorphism and Recognition for `ModularMaximalCyclicGroup p m` -/

section LiftHom

/-- Universal homomorphism out of `ModularMaximalCyclicGroup p m`: given elements $u, v \in G$
with $u^{p^{m+2}} = 1$, $v^p = 1$, and $v u v^{-1} = u^{1 + p^{m+1}}$, sends
$(i, 0) \mapsto u^{\tilde{\imath}}$ and $(0, 1) \mapsto v$. -/
def modularLiftHom (p m : ℕ) [NeZero p] {G : Type*} [Group G] (u v : G)
    (hu : u ^ (p ^ (m + 2)) = 1) (hv : v ^ p = 1)
    (hconj : v * u * v⁻¹ = u ^ (1 + p ^ (m + 1))) :
    ModularMaximalCyclicGroup p m →* G :=
  have : NeZero (p ^ (m + 2)) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
  have hmod : ∀ {x : G} {k : ℕ}, x ^ k = 1 → ∀ n : ℕ, x ^ (n % k) = x ^ n :=
    fun {x} {k} hx n ↦ by
      conv_rhs => rw [← Nat.div_add_mod n k]
      rw [pow_add, pow_mul, hx, one_pow, one_mul]
  SemidirectProduct.lift
    { toFun := fun a ↦ u ^ (Multiplicative.toAdd a).val
      map_one' := by simp
      map_mul' := fun a b ↦ by
        rw [toAdd_mul, ZMod.val_add, hmod hu, pow_add] }
    { toFun := fun b ↦ v ^ (Multiplicative.toAdd b).val
      map_one' := by simp
      map_mul' := fun a b ↦ by
        rw [toAdd_mul, ZMod.val_add, hmod hv, pow_add] }
    fun y ↦ MonoidHom.ext fun x ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        MonoidHom.coe_mk, OneHom.coe_mk, SplitMetacyclicGroup.action_apply_toAdd, ZMod.cast_eq_val,
        zpow_natCast, ModularMaximalCyclicGroup.val_scaleUnit_pow]
      set j : ℕ := (Multiplicative.toAdd y).val
      set i : ℕ := (Multiplicative.toAdd x).val
      have hmul : (1 + (j : ZMod (p ^ (m + 2))) * (p : ZMod (p ^ (m + 2))) ^ (m + 1)) *
          Multiplicative.toAdd x = (((1 + j * p ^ (m + 1)) * i : ℕ) : ZMod (p ^ (m + 2))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      have hscale : v ^ j * u * (v ^ j)⁻¹ = u ^ (1 + j * p ^ (m + 1)) := by
        have hp_sq : p ^ (m + 2) ∣ p ^ (m + 1) * p ^ (m + 1) :=
          (pow_add p (m + 1) (m + 1)) ▸ Nat.pow_dvd_pow p (by omega)
        induction j with
        | zero => simp
        | succ j ih =>
          obtain ⟨q, hq⟩ := hp_sq
          calc v ^ (j + 1) * u * (v ^ (j + 1))⁻¹
              = v * (v ^ j * u * (v ^ j)⁻¹) * v⁻¹ := by rw [pow_succ', mul_inv_rev]; group
            _ = u ^ ((1 + p ^ (m + 1)) * (1 + j * p ^ (m + 1))) := by
                rw [ih, ← conj_pow, hconj, ← pow_mul]
            _ = u ^ (1 + (j + 1) * p ^ (m + 1) + j * q * p ^ (m + 2)) := by
                congr 1
                calc (1 + p ^ (m + 1)) * (1 + j * p ^ (m + 1))
                    = 1 + (j + 1) * p ^ (m + 1) + j * (p ^ (m + 1) * p ^ (m + 1)) := by ring
                  _ = 1 + (j + 1) * p ^ (m + 1) + j * q * p ^ (m + 2) := by rw [hq]; ring
            _ = u ^ (1 + (j + 1) * p ^ (m + 1)) := by
                rw [pow_add, mul_comm (j * q), pow_mul, hu, one_pow, mul_one]
      rw [hmul, ZMod.val_natCast, hmod hu, ← conj_pow, hscale, ← pow_mul]

/-- Explicit normal-form evaluation of `modularLiftHom`. -/
theorem modularLiftHom_apply (p m : ℕ) [NeZero p] {G : Type*} [Group G] (u v : G)
    (hu : u ^ (p ^ (m + 2)) = 1) (hv : v ^ p = 1)
    (hconj : v * u * v⁻¹ = u ^ (1 + p ^ (m + 1))) (g : ModularMaximalCyclicGroup p m) :
    modularLiftHom p m u v hu hv hconj g =
      u ^ (Multiplicative.toAdd g.left).val * v ^ (Multiplicative.toAdd g.right).val := by
  have hg : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right :=
    SemidirectProduct.ext (by simp) (by simp)
  conv_lhs => rw [hg]
  rw [map_mul, modularLiftHom, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr]
  rfl

/-- Function-level unfolding of `modularLiftHom`. -/
theorem modularLiftHom_def (p m : ℕ) [NeZero p] {G : Type*} [Group G] (u v : G)
    (hu : u ^ (p ^ (m + 2)) = 1) (hv : v ^ p = 1)
    (hconj : v * u * v⁻¹ = u ^ (1 + p ^ (m + 1))) :
    (modularLiftHom p m u v hu hv hconj : ModularMaximalCyclicGroup p m → G) =
      fun g ↦ u ^ (Multiplicative.toAdd g.left).val *
        v ^ (Multiplicative.toAdd g.right).val := by
  exact funext (modularLiftHom_apply p m u v hu hv hconj)

/-- Evaluation of `modularLiftHom` on `(i, 0)`. -/
@[simp, grind =]
theorem modularLiftHom_inl_ofAdd (p m : ℕ) [NeZero p] {G : Type*} [Group G] (u v : G)
    (hu : u ^ (p ^ (m + 2)) = 1) (hv : v ^ p = 1)
    (hconj : v * u * v⁻¹ = u ^ (1 + p ^ (m + 1))) (i : ZMod (p ^ (m + 2))) :
    modularLiftHom p m u v hu hv hconj
      (SemidirectProduct.inl (Multiplicative.ofAdd i)) = u ^ i.val := by
  rw [modularLiftHom_apply]; simp

/-- `modularLiftHom` sends the canonical base generator `a` to `u`. -/
@[simp, grind =]
theorem modularLiftHom_a (p m : ℕ) [NeZero p] {G : Type*} [Group G] (u v : G)
    (hu : u ^ (p ^ (m + 2)) = 1) (hv : v ^ p = 1)
    (hconj : v * u * v⁻¹ = u ^ (1 + p ^ (m + 1))) :
    modularLiftHom p m u v hu hv hconj
      (SplitMetacyclicGroup.a (p ^ (m + 2)) p
        (ModularMaximalCyclicGroup.scaleUnit p m)
        (ModularMaximalCyclicGroup.scaleUnit_pow p m)) = u := by
  have : NeZero (p ^ (m + 2)) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
  rw [modularLiftHom_apply, SplitMetacyclicGroup.left_a, SplitMetacyclicGroup.right_a, toAdd_one,
    ZMod.val_zero, pow_zero, mul_one, toAdd_ofAdd]
  by_cases hp1 : p = 1
  · subst hp1; simp only [one_pow, pow_one] at hu; simp [hu]
  · rw [ZMod.val_one'' (one_lt_pow₀ (by have := NeZero.ne p; omega) (by omega)).ne', pow_one]

/-- `modularLiftHom` sends the canonical acting generator `s` to `v`. -/
@[simp, grind =]
theorem modularLiftHom_s (p m : ℕ) [NeZero p] {G : Type*} [Group G] (u v : G)
    (hu : u ^ (p ^ (m + 2)) = 1) (hv : v ^ p = 1)
    (hconj : v * u * v⁻¹ = u ^ (1 + p ^ (m + 1))) :
    modularLiftHom p m u v hu hv hconj
      (SplitMetacyclicGroup.s (p ^ (m + 2)) p
        (ModularMaximalCyclicGroup.scaleUnit p m)
        (ModularMaximalCyclicGroup.scaleUnit_pow p m)) = v := by
  rw [modularLiftHom_apply, SplitMetacyclicGroup.left_s, SplitMetacyclicGroup.right_s, toAdd_one,
    ZMod.val_zero, pow_zero, one_mul, toAdd_ofAdd]
  by_cases hp1 : p = 1
  · subst hp1; simp only [pow_one] at hv; simp [hv]
  · rw [ZMod.val_one'' (by have := NeZero.ne p; omega), pow_one]

end LiftHom

section Recognition

private lemma orderOf_eq_prime_pow_add {p n : ℕ} (hp : p.Prime) {G : Type*} [Group G] {u : G}
    (hu : u ^ (p ^ (n + 1)) = 1) (hup : u ^ (p ^ n) ≠ 1) :
    orderOf u = p ^ (n + 1) := by
  obtain ⟨r, hr_le, hr_eq⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hu)
  have hr_eq' : r = n + 1 := by
    by_contra hr_ne
    exact hup (orderOf_dvd_iff_pow_eq_one.mp (hr_eq ▸ Nat.pow_dvd_pow p (by omega)))
  rw [hr_eq, hr_eq']

/-- For a prime $p$, `modularLiftHom` is injective whenever $u^{p^{m+1}} \neq 1$. -/
theorem modularLiftHom_injective {p : ℕ} (hp : p.Prime) (m : ℕ) {G : Type*} [Group G] {u v : G}
    (hu : u ^ (p ^ (m + 2)) = 1) (hup : u ^ (p ^ (m + 1)) ≠ 1) (hv : v ^ p = 1)
    (hconj : v * u * v⁻¹ = u ^ (1 + p ^ (m + 1))) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    Function.Injective (modularLiftHom p m u v hu hv hconj) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hord : orderOf u = p ^ (m + 2) := orderOf_eq_prime_pow_add hp hu hup
  have hv_nmem : v ∉ Subgroup.zpowers u := by
    rintro ⟨k, rfl⟩
    have hcomm : u ^ k * u * (u ^ k)⁻¹ = u := by
      calc u ^ k * u * (u ^ k)⁻¹ = u ^ k * u ^ (1 : ℤ) * u ^ (-k) := by rw [zpow_one, zpow_neg]
        _ = u ^ (k + 1 + -k) := by rw [← zpow_add, ← zpow_add]
        _ = u := by rw [show k + 1 + -k = 1 by ring, zpow_one]
    rw [hconj, pow_add, pow_one] at hcomm
    exact hup (mul_left_cancel (a := u) (by simpa using hcomm))
  rw [injective_iff_map_eq_one]
  intro ⟨x, y⟩ hxy
  rw [modularLiftHom_apply] at hxy
  dsimp only at hxy
  set i : ℕ := (Multiplicative.toAdd x).val
  set j : ℕ := (Multiplicative.toAdd y).val
  have hvy_mem : v ^ j ∈ Subgroup.zpowers u :=
    Subgroup.mem_zpowers_iff.mpr ⟨-(i : ℤ), by
      rw [zpow_neg, zpow_natCast]; exact (eq_inv_of_mul_eq_one_right hxy).symm⟩
  have hj0 : j = 0 := by
    by_contra hj_ne
    have hcop : Nat.Coprime j p := (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj_ne) (Multiplicative.toAdd y).val_lt)).symm
    have hab := Nat.gcd_eq_gcd_ab j p
    rw [hcop, Nat.cast_one] at hab
    have hv_pow : v = (v ^ (j : ℤ)) ^ Nat.gcdA j p * (v ^ (p : ℤ)) ^ Nat.gcdB j p := by
      rw [← zpow_mul, ← zpow_mul, ← zpow_add, show (j : ℤ) * Nat.gcdA j p + p * Nat.gcdB j p = 1
        by linarith, zpow_one]
    rw [zpow_natCast, zpow_natCast, hv, one_zpow, mul_one] at hv_pow
    exact hv_nmem (hv_pow ▸ zpow_mem hvy_mem _)
  have hui : u ^ i = 1 := by simpa [j, hj0] using hxy
  have hi0 : i = 0 := Nat.eq_zero_of_dvd_of_lt
    (hord ▸ orderOf_dvd_of_pow_eq_one hui) (Multiplicative.toAdd x).val_lt
  exact SemidirectProduct.ext (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hi0))
    (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hj0))

/-- Recognition isomorphism `ModularMaximalCyclicGroup p m ≃* G` from the presentation
relations in a group of cardinality $p^{m+3}$. -/
noncomputable def modularLiftMulEquiv {p : ℕ} (hp : p.Prime) (m : ℕ) {G : Type*} [Group G]
    (hcard : Nat.card G = p ^ (m + 3)) {u v : G} (hu : u ^ (p ^ (m + 2)) = 1)
    (hup : u ^ (p ^ (m + 1)) ≠ 1) (hv : v ^ p = 1)
    (hconj : v * u * v⁻¹ = u ^ (1 + p ^ (m + 1))) :
    ModularMaximalCyclicGroup p m ≃* G :=
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  have : Finite (ModularMaximalCyclicGroup p m) := ModularMaximalCyclicGroup.finite hp m
  let _ := Fintype.ofFinite (ModularMaximalCyclicGroup p m)
  let _ := Fintype.ofFinite G
  MulEquiv.ofBijective (modularLiftHom p m u v hu hv hconj) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨modularLiftHom_injective hp m hu hup hv hconj, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          ModularMaximalCyclicGroup.nat_card, hcard]⟩

/-- Evaluation of `modularLiftMulEquiv`. -/
@[simp, grind =]
theorem modularLiftMulEquiv_apply {p : ℕ} (hp : p.Prime) (m : ℕ) {G : Type*} [Group G]
    (hcard : Nat.card G = p ^ (m + 3)) {u v : G} (hu : u ^ (p ^ (m + 2)) = 1)
    (hup : u ^ (p ^ (m + 1)) ≠ 1) (hv : v ^ p = 1)
    (hconj : v * u * v⁻¹ = u ^ (1 + p ^ (m + 1))) (g : ModularMaximalCyclicGroup p m) :
    modularLiftMulEquiv hp m hcard hu hup hv hconj g =
      let _ : NeZero p := ⟨hp.ne_zero⟩
      modularLiftHom p m u v hu hv hconj g := by
  rfl

/-- Universal recognition for `ModularMaximalCyclicGroup p m`: for prime $p$, $m \in \mathbb{N}$,
a group $G$ of cardinality $p^{m+3}$, and elements $u, v \in G$ satisfying $u^{p^{m+2}} = 1$,
$u^{p^{m+1}} \neq 1$, $v^p = 1$, and $v u v^{-1} = u^{1 + p^{m+1}}$, there exists an isomorphism
`ModularMaximalCyclicGroup p m ≃* G`. -/
theorem nonempty_mulEquiv_modular_of_relations {p : ℕ} (hp : p.Prime) (m : ℕ) {G : Type*} [Group G]
    (hcard : Nat.card G = p ^ (m + 3)) {u v : G} (hu : u ^ (p ^ (m + 2)) = 1)
    (hup : u ^ (p ^ (m + 1)) ≠ 1) (hv : v ^ p = 1)
    (hconj : v * u * v⁻¹ = u ^ (1 + p ^ (m + 1))) :
    Nonempty (ModularMaximalCyclicGroup p m ≃* G) :=
  ⟨modularLiftMulEquiv hp m hcard hu hup hv hconj⟩

end Recognition

/-! ### 2. Odd-$p$ Cyclic-Maximal Classification -/

section OddCyclicMaximal

private lemma dvd_choose_two_of_odd {p : ℕ} (hp : Odd p) : p ∣ p.choose 2 := by
  rw [Nat.choose_two_right, Nat.mul_div_assoc _ (Nat.Odd.sub_odd hp odd_one).two_dvd]
  exact dvd_mul_right p _

private lemma pow_prime_eq_one_mod_odd {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) {r₀ : ℤ} (hr : ((p ^ k : ℕ) : ℤ) ∣ r₀ ^ p - 1) :
    ((p ^ (k - 1) : ℕ) : ℤ) ∣ r₀ - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hbase : (p : ℤ) ∣ r₀ - 1 := by
    have hdvd1 := dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega))) hr
    have hz : ((r₀ ^ p - 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd1
    push_cast at hz; rw [ZMod.pow_card] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by push_cast; exact hz)
  have hstep : ∀ m : ℕ, 1 ≤ m → m ≤ k - 1 → ((p ^ m : ℕ) : ℤ) ∣ r₀ - 1 := by
    intro m hm1 hmk
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm1 with h1 | hgt1
      · obtain rfl : m = 0 := by omega
        rw [zero_add, pow_one]; exact hbase
      · obtain ⟨y, hy⟩ := ih (by omega) (by omega)
        have hr0 : r₀ = 1 + ((p ^ m : ℕ) : ℤ) * y := by linear_combination hy
        have hdvd_m2 : ((p ^ (m + 2) : ℕ) : ℤ) ∣ r₀ ^ p - 1 :=
          dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p (by omega))) hr
        have hexp : r₀ ^ p - 1 = ((p ^ (m + 1) : ℕ) : ℤ) * y +
            ∑ i ∈ Finset.range (p - 1),
              (((p ^ m : ℕ) : ℤ) * y) ^ (i + 2) * (p.choose (i + 2) : ℤ) := by
          rw [hr0, add_comm 1, add_pow]
          have hp_ge2 : 2 ≤ p := hp.two_le
          rw [show p + 1 = (p - 1) + 1 + 1 by omega, Finset.sum_range_succ',
            Finset.sum_range_succ']
          simp only [Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one,
            Nat.cast_one, mul_one, one_pow, zero_add]
          rw [show ((p ^ m : ℕ) : ℤ) * y * (p : ℤ) = ((p ^ (m + 1) : ℕ) : ℤ) * y by
            rw [pow_succ]; push_cast; ring]
          ring_nf
        have hdvd_sum : ((p ^ (m + 2) : ℕ) : ℤ) ∣
            ∑ i ∈ Finset.range (p - 1),
              (((p ^ m : ℕ) : ℤ) * y) ^ (i + 2) * (p.choose (i + 2) : ℤ) := by
          refine Finset.dvd_sum fun i _ ↦ ?_
          rw [mul_pow, mul_right_comm]
          refine dvd_mul_of_dvd_left ?_ _
          rcases eq_or_ne i 0 with rfl | hi0
          · obtain ⟨q, hq⟩ := dvd_choose_two_of_odd (hp.odd_of_ne_two hp2)
            rw [zero_add, hq, ← Nat.cast_pow (p ^ m) 2, ← Nat.cast_mul]
            refine Int.natCast_dvd_natCast.mpr ?_
            rw [← pow_mul, mul_comm p q, mul_comm m 2, mul_left_comm, ← pow_succ]
            exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow p (by omega)) q
          · refine dvd_mul_of_dvd_left (by
              rw [← Nat.cast_pow (p ^ m) (i + 2)]
              refine Int.natCast_dvd_natCast.mpr ?_
              rw [← pow_mul]; have hm_pos : 1 ≤ m := by omega
              have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
              exact Nat.pow_dvd_pow p (by nlinarith)) _
        have hdvd_lin : ((p ^ (m + 2) : ℕ) : ℤ) ∣ ((p ^ (m + 1) : ℕ) : ℤ) * y := by
          have := dvd_sub hdvd_m2 hdvd_sum; rwa [hexp, add_sub_cancel_right] at this
        have hpy : (p : ℤ) ∣ y := by
          rw [pow_succ, Nat.cast_mul] at hdvd_lin
          exact (mul_dvd_mul_iff_left
            (by exact_mod_cast (pow_pos hp.pos (m + 1)).ne' :
              ((p ^ (m + 1) : ℕ) : ℤ) ≠ 0)).mp hdvd_lin
        obtain ⟨z, rfl⟩ := hpy
        refine ⟨z, ?_⟩; rw [hr0, pow_succ]; push_cast; ring
  rcases eq_or_lt_of_le hk with rfl | _
  · simp
  · exact hstep (k - 1) (by omega) le_rfl

private lemma zpow_conj_iter {G : Type*} [Group G] {a b : G} {r₀ : ℤ}
    (hconj : b * a * b⁻¹ = a ^ r₀) :
    ∀ n : ℕ, b ^ n * a * (b ^ n)⁻¹ = a ^ (r₀ ^ n) := fun n ↦ by
  induction n with
  | zero => simp
  | succ n ih =>
    calc b ^ (n + 1) * a * (b ^ (n + 1))⁻¹
        = b * (b ^ n * a * (b ^ n)⁻¹) * b⁻¹ := by rw [pow_succ', mul_inv_rev]; group
      _ = (b * a * b⁻¹) ^ (r₀ ^ n) := by
          rw [ih]; simpa only [MulAut.conj_apply] using map_zpow (MulAut.conj b) a (r₀ ^ n)
      _ = a ^ (r₀ ^ (n + 1)) := by rw [hconj, ← zpow_mul, pow_succ']

/-- **Odd-$p$ cyclic-maximal classification**: every non-abelian finite $p$-group of order
$p^{k+1}$ ($p$ odd prime, $k \ge 2$) possessing a cyclic subgroup $A$ of index $p$ is isomorphic to
`ModularMaximalCyclicGroup p (k - 2)`. -/
theorem nonempty_mulEquiv_modular_of_isCoatom_isCyclic_odd {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {k : ℕ} (hk : 2 ≤ k) {G : Type*} [Group G]
    (hcard : Nat.card G = p ^ (k + 1)) (hnc : ¬ IsMulCommutative G)
    (hcyc : ∃ A : Subgroup G, IsCyclic A ∧ A.index = p) :
    Nonempty (G ≃* ModularMaximalCyclicGroup p (k - 2)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨A, hAcyc, hAidx⟩ := hcyc
  have hAco : IsCoatom A := Subgroup.isCoatom_of_index_prime (hAidx ▸ hp)
  have : A.Normal := (hG.normal_and_index_eq_prime_of_isCoatom hAco).1
  have hcardA : Nat.card A = p ^ k := by
    have hmul := A.card_mul_index; rw [hAidx, hcard, pow_succ] at hmul
    exact Nat.mul_right_cancel hp.pos hmul
  obtain ⟨a₀, ha₀⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hAcyc
  let a : G := a₀.1
  have hA_eq : A = Subgroup.zpowers a := by
    ext g; refine ⟨fun hg ↦ ?_, fun hg ↦ Subgroup.zpowers_le.mpr a₀.2 hg⟩
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp (ha₀.symm ▸ Subgroup.mem_top (⟨g, hg⟩ : A))
    exact Subgroup.mem_zpowers_iff.mpr ⟨t, congrArg Subtype.val ht⟩
  have hord_a : orderOf a = p ^ k := by rw [← Nat.card_zpowers, ← hA_eq, hcardA]
  have ha_pow : a ^ (p ^ k) = 1 := hord_a ▸ pow_orderOf_eq_one a
  have ha_ne : a ^ (p ^ (k - 1)) ≠ 1 := fun h1 ↦ by
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hord_a ▸ orderOf_dvd_of_pow_eq_one h1)
    omega
  obtain ⟨b, hb_notA⟩ : ∃ b : G, b ∉ A := by
    by_contra hall; push Not at hall
    have htop : A = ⊤ := eq_top_iff.mpr fun x _ ↦ hall x
    rw [htop, Subgroup.index_top] at hAidx; exact hp.ne_one hAidx.symm
  have hb_pow_mem : b ^ p ∈ Subgroup.zpowers a := by
    rw [← hA_eq, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    rw [← show Nat.card (G ⧸ A) = p by rw [← Subgroup.index_eq_card, hAidx]]
    exact pow_card_eq_one'
  obtain ⟨r₀, hr₀⟩ := Subgroup.mem_zpowers_iff.mp
    (hA_eq ▸ (inferInstance : A.Normal).conj_mem a (hA_eq ▸ Subgroup.mem_zpowers a) b)
  have hr₀_pow : ((p ^ k : ℕ) : ℤ) ∣ r₀ ^ p - 1 := by
    have hcomm_bp : b ^ p * a * (b ^ p)⁻¹ = a := by
      obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp hb_pow_mem; rw [← hs]; group
    have hmod := (zpow_conj_iter hr₀.symm p).symm.trans hcomm_bp
    conv_rhs at hmod => rw [← zpow_one a]
    rw [zpow_eq_zpow_iff_modEq, hord_a, Int.modEq_iff_dvd] at hmod
    simpa [neg_sub] using dvd_neg.mpr hmod
  obtain ⟨c, hc⟩ := pow_prime_eq_one_mod_odd hp hp2 (by omega : 1 ≤ k) hr₀_pow
  have hr₀_eq : r₀ = 1 + ((p ^ (k - 1) : ℕ) : ℤ) * c := by linear_combination hc
  have hndvd_c : ¬ (p : ℤ) ∣ c := by
    rintro ⟨d, rfl⟩
    have ha_comm : b * a = a * b := by
      rw [mul_inv_eq_iff_eq_mul.mp hr₀.symm, hr₀_eq,
        show 1 + ((p ^ (k - 1) : ℕ) : ℤ) * ((p : ℤ) * d) = 1 + ((p ^ k : ℕ) : ℤ) * d by
          rw [← mul_assoc, ← Nat.cast_mul, ← pow_succ, show k - 1 + 1 = k by omega],
        zpow_add, zpow_one, zpow_mul, zpow_natCast, ha_pow, one_zpow, mul_one]
    have hG_eq : A ⊔ Subgroup.zpowers b = ⊤ := hAco.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦
      hb_notA (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers b)))
    have hZ_top : Subgroup.center G = ⊤ := eq_top_iff.mpr fun g _ ↦ by
      have ha_cent : A ⊔ Subgroup.zpowers b ≤ Subgroup.centralizer {a} := sup_le
        (by rw [hA_eq, Subgroup.zpowers_le]; exact Subgroup.mem_centralizer_singleton_iff.mpr rfl)
        (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr ha_comm))
      have hb_cent : A ⊔ Subgroup.zpowers b ≤ Subgroup.centralizer {b} := sup_le
        (by rw [hA_eq, Subgroup.zpowers_le]
            exact Subgroup.mem_centralizer_singleton_iff.mpr ha_comm.symm)
        (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
      have haZ : a ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun x ↦
        Subgroup.mem_centralizer_singleton_iff.mp (ha_cent (hG_eq ▸ Subgroup.mem_top x))
      have hbZ : b ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun x ↦
        Subgroup.mem_centralizer_singleton_iff.mp (hb_cent (hG_eq ▸ Subgroup.mem_top x))
      have hg : g ∈ A ⊔ Subgroup.zpowers b := hG_eq ▸ Subgroup.mem_top g
      exact sup_le (hA_eq ▸ Subgroup.zpowers_le.mpr haZ) (Subgroup.zpowers_le.mpr hbZ) hg
    exact hnc ⟨⟨fun x y ↦ Subgroup.mem_center_iff.mp (hZ_top ▸ Subgroup.mem_top y) x⟩⟩
  have hc_ne : (c : ZMod p) ≠ 0 := fun h0 ↦
    hndvd_c ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp (by simpa using h0))
  let u₀ : ZMod p := (c : ZMod p)⁻¹
  let u : ℕ := u₀.val
  let b₁ : G := b ^ u
  have hb₁_conj : b₁ * a * b₁⁻¹ = a ^ (1 + p ^ (k - 1)) := by
    rw [show b₁ = b ^ u from rfl, zpow_conj_iter hr₀.symm u]
    have hpow_u : ((p ^ k : ℕ) : ℤ) ∣ r₀ ^ u - (1 + (u : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) * c) := by
      have hsq0 : (((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) * (c : ZMod (p ^ k))) ^ 2 = 0 := by
        rw [mul_pow, ← Nat.cast_pow (p ^ (k - 1)) 2, ← pow_mul,
          (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow p (by omega)), zero_mul]
      have h1 : (r₀ : ZMod (p ^ k)) ^ u =
          1 + (u : ZMod (p ^ k)) * ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) * c := by
        rw [hr₀_eq, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast]
        clear * - hsq0
        induction u with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, ih, Nat.cast_add, Nat.cast_one]
          calc (1 + (n : ZMod (p ^ k)) * ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) * c) *
                (1 + ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) * c)
              = 1 + ((n : ZMod (p ^ k)) + 1) * ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) * c +
                  (n : ZMod (p ^ k)) * (((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) * c) ^ 2 := by ring
            _ = _ := by rw [hsq0, mul_zero, add_zero]
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub, Int.cast_pow, h1, Int.cast_add, Int.cast_one, Int.cast_mul,
        Int.cast_natCast]; ring
    obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((u : ℤ) * c - 1) p).mp (by
      push_cast; rw [show (u : ZMod p) = u₀ from ZMod.natCast_zmod_val u₀]; simp [u₀, hc_ne])
    have hdiff : ((p ^ k : ℕ) : ℤ) ∣
        (1 + (u : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) * c) - ((1 + p ^ (k - 1) : ℕ) : ℤ) :=
      ⟨w, by calc (1 + (u : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) * c) - ((1 + p ^ (k - 1) : ℕ) : ℤ)
          = ((p ^ (k - 1) : ℕ) : ℤ) * ((u : ℤ) * c - 1) := by push_cast; ring
        _ = ((p ^ k : ℕ) : ℤ) * w := by
            rw [hw, ← mul_assoc, ← Nat.cast_mul, ← pow_succ, show k - 1 + 1 = k by omega]⟩
    have hr₀u := dvd_add hpow_u hdiff; rw [sub_add_sub_cancel] at hr₀u
    rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hord_a, Int.modEq_iff_dvd]
    exact dvd_neg.mp (by simpa [neg_sub] using hr₀u)
  obtain ⟨s₁, hs₁⟩ := Subgroup.mem_zpowers_iff.mp (show b₁ ^ p ∈ Subgroup.zpowers a by
    rw [show b₁ = b ^ u from rfl, ← pow_mul, mul_comm u p, pow_mul]; exact pow_mem hb_pow_mem u)
  have hps₁ : (p : ℤ) ∣ s₁ := by
    have hconj_s₁ : b₁ * a ^ s₁ * b₁⁻¹ = a ^ s₁ := by
      rw [hs₁, ← pow_succ', pow_succ, mul_inv_cancel_right]
    have hconj_s₁' : b₁ * a ^ s₁ * b₁⁻¹ = a ^ (s₁ * (1 + p ^ (k - 1))) := by
      have h := (map_zpow (MulAut.conj b₁) a s₁).symm; simp only [MulAut.conj_apply] at h
      rw [← h, hb₁_conj, ← zpow_natCast, ← zpow_mul, mul_comm s₁]; push_cast; rfl
    have hmod := hconj_s₁'.symm.trans hconj_s₁
    rw [zpow_eq_zpow_iff_modEq, hord_a, Int.modEq_iff_dvd, mul_one_add, sub_add_cancel_left] at hmod
    have hdvd_prod : ((p ^ k : ℕ) : ℤ) ∣ ((p ^ (k - 1) : ℕ) : ℤ) * s₁ :=
      dvd_neg.mp (by simpa [mul_comm] using hmod)
    rw [show k = (k - 1) + 1 by omega, pow_succ, Nat.cast_mul] at hdvd_prod
    exact (mul_dvd_mul_iff_left (by exact_mod_cast (pow_pos hp.pos (k - 1)).ne' :
      ((p ^ (k - 1) : ℕ) : ℤ) ≠ 0)).mp hdvd_prod
  obtain ⟨t, rfl⟩ := hps₁
  let w : G := a ^ (p ^ (k - 1))
  have hw_pow : w ^ p = 1 := by
    dsimp only [w]; rw [← pow_mul, ← pow_succ, show k - 1 + 1 = k by omega, ha_pow]
  have hw_comm_a : Commute a w := (Commute.refl a).pow_right _
  have hw_comm_b₁ : Commute b₁ w := mul_inv_eq_iff_eq_mul.mp <| by
    dsimp only [w]
    calc b₁ * a ^ (p ^ (k - 1)) * b₁⁻¹
        = (MulAut.conj b₁) (a ^ (p ^ (k - 1))) := rfl
      _ = (b₁ * a * b₁⁻¹) ^ (p ^ (k - 1)) := map_pow (MulAut.conj b₁) a _
      _ = a ^ ((1 + p ^ (k - 1)) * p ^ (k - 1)) := by rw [hb₁_conj, ← pow_mul]
      _ = a ^ (p ^ (k - 1) + p ^ (k - 1) * p ^ (k - 1)) := by congr 1; ring
      _ = a ^ (p ^ (k - 1)) := by
            obtain ⟨q, hq⟩ := Nat.pow_dvd_pow p (by omega : k ≤ (k - 1) + (k - 1))
            rw [← pow_add, pow_add _ (p ^ (k - 1)), hq, pow_mul, ha_pow, one_pow, mul_one]
  let v : G := b₁ * a ^ (-t)
  have hv_pow : v ^ p = 1 := by
    have hcomm_y_b₁ : ⁅a ^ (-t), b₁⁆ = w ^ t := by
      have hba_conj : b₁ * a ^ t * b₁⁻¹ = (a * w) ^ t := by
        have h1 : b₁ * a * b₁⁻¹ = a * w := by rw [hb₁_conj, pow_add, pow_one]
        simpa only [MulAut.conj_apply, h1] using map_zpow (MulAut.conj b₁) a t
      rw [commutatorElement_def, ← zpow_neg, neg_neg]
      calc a ^ (-t) * b₁ * a ^ t * b₁⁻¹ = a ^ (-t) * (b₁ * a ^ t * b₁⁻¹) := by group
        _ = a ^ (-t) * (a * w) ^ t := by rw [hba_conj]
        _ = w ^ t := by
          rw [hw_comm_a.mul_zpow, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
    have hcomm1 : Commute b₁ ⁅a ^ (-t), b₁⁆ := by rw [hcomm_y_b₁]; exact hw_comm_b₁.zpow_right t
    have hcomm2 : Commute (a ^ (-t)) ⁅a ^ (-t), b₁⁆ := by
      rw [hcomm_y_b₁]; exact (hw_comm_a.zpow_left (-t)).zpow_right t
    dsimp only [v]
    rw [Commute.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two hcomm1 hcomm2 p,
      ← hs₁, ← zpow_natCast, ← zpow_mul, ← zpow_add, show (p : ℤ) * t + -t * p = 0 by ring,
      zpow_zero, one_mul, hcomm_y_b₁, ← zpow_natCast, ← zpow_mul]
    obtain ⟨q, hq⟩ := dvd_choose_two_of_odd (hp.odd_of_ne_two hp2)
    rw [hq, Nat.cast_mul, show t * (p * q) = p * (t * q) by ring, zpow_mul, zpow_natCast,
      hw_pow, one_zpow]
  have hv_conj : v * a * v⁻¹ = a ^ (1 + p ^ ((k - 2) + 1)) := by
    dsimp only [v]; rw [show k - 2 + 1 = k - 1 by omega]
    calc (b₁ * a ^ (-t)) * a * (b₁ * a ^ (-t))⁻¹
        = b₁ * (a ^ (-t) * a * (a ^ (-t))⁻¹) * b₁⁻¹ := by group
      _ = b₁ * a * b₁⁻¹ := by
          rw [← zpow_add_one, ← zpow_neg, ← zpow_add, show -t + 1 + - -t = 1 by ring, zpow_one]
      _ = a ^ (1 + p ^ (k - 1)) := hb₁_conj
  obtain ⟨e⟩ := nonempty_mulEquiv_modular_of_relations hp (k - 2)
    (by rw [hcard]; congr 1; omega) (by rw [show k - 2 + 2 = k by omega]; exact ha_pow)
    (by rw [show k - 2 + 1 = k - 1 by omega]; exact ha_ne) hv_pow hv_conj
  exact ⟨e.symm⟩

end OddCyclicMaximal

/-! ### 3. Prime-Order Subgroup Counts, Involution Counts, and Quaternion Maximal Subgroups -/

section PrimeOrderCounts

/-- Isomorphic groups have the same number of elements satisfying $g^p = 1$. -/
theorem natCard_pow_eq_one_congr {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') (p : ℕ) :
    Nat.card {g : G // g ^ p = 1} = Nat.card {g : G' // g ^ p = 1} :=
  Nat.card_congr
    { toFun := fun g ↦ ⟨e g.1, by rw [← map_pow, g.2, map_one]⟩
      invFun := fun g ↦ ⟨e.symm g.1, by rw [← map_pow, g.2, map_one]⟩
      left_inv := fun g ↦ Subtype.ext (e.symm_apply_apply g.1)
      right_inv := fun g ↦ Subtype.ext (e.apply_symm_apply g.1) }

/-- Isomorphic groups have the same number of subgroups of cardinality $p$. -/
theorem natCard_order_prime_subgroups_congr {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (p : ℕ) :
    Nat.card {H : Subgroup G // Nat.card H = p} =
      Nat.card {H : Subgroup G' // Nat.card H = p} :=
  Nat.card_congr (Equiv.subtypeEquiv e.mapSubgroup.toEquiv fun H ↦ by
    change Nat.card H = p ↔ Nat.card (H.map e.toMonoidHom) = p
    rw [Nat.card_congr (Subgroup.equivMapOfInjective H e.toMonoidHom e.injective).toEquiv])

/-- In any finite group $G$ and prime $p$,
$|\{g \in G \mid g^p = 1\}| = 1 + (p - 1) \cdot |\{H \le G \mid |H| = p\}|$. -/
theorem natCard_pow_prime_eq_one_eq (G : Type*) [Group G] [Finite G] {p : ℕ} (hp : p.Prime) :
    Nat.card {g : G // g ^ p = 1} =
      1 + (p - 1) * Nat.card {H : Subgroup G // Nat.card H = p} := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite G
  let _ : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  let _ := Fintype.ofFinite (Subgroup G)
  let S := {g : G // g ^ p = 1}
  let X := {g : G // g ≠ 1 ∧ g ^ p = 1}
  let Y := {H : Subgroup G // Nat.card H = p}
  let eOpt : Option X ≃ S :=
    { toFun := fun o ↦ match o with | none => ⟨1, one_pow p⟩ | some g => ⟨g.1, g.2.2⟩
      invFun := fun g ↦ if h1 : g.1 = 1 then none else some ⟨g.1, h1, g.2⟩
      left_inv := by rintro (_ | ⟨g, hg1, hg⟩) <;> simp [*]
      right_inv := by
        rintro ⟨g, hg⟩
        by_cases h1 : g = 1
        · subst h1; simp
        · simp [h1] }
  have hS : Nat.card S = 1 + Nat.card X := by
    rw [← Nat.card_congr eOpt, Nat.card_eq_fintype_card, Fintype.card_option,
      ← Nat.card_eq_fintype_card, add_comm]
  let κ : X → Y := fun g ↦
    ⟨Subgroup.zpowers g.1, by rw [Nat.card_zpowers, orderOf_eq_prime g.2.2 g.2.1]⟩
  have hfiber : ∀ H : Y, Fintype.card {g : X // κ g = H} = p - 1 := by
    rintro ⟨H, hH⟩
    let _ := Fintype.ofFinite H
    have hH_card : Fintype.card H = p := (Nat.card_eq_fintype_card).symm.trans hH
    let eH : {g : X // κ g = ⟨H, hH⟩} ≃ {x : H // x ≠ 1} :=
      { toFun := fun ⟨⟨g, hg1, _⟩, hgκ⟩ ↦
          have hzp : Subgroup.zpowers g = H := congrArg Subtype.val hgκ
          ⟨⟨g, hzp ▸ Subgroup.mem_zpowers g⟩, fun hx ↦ hg1 (congrArg Subtype.val hx)⟩
        invFun := fun ⟨⟨x, hxH⟩, hx1⟩ ↦
          have hx_ne : x ≠ 1 := fun h ↦ hx1 (Subtype.ext h)
          have hxp : x ^ p = 1 := by
            have hpow := pow_card_eq_one (x := (⟨x, hxH⟩ : H))
            rw [hH_card] at hpow
            exact congrArg Subtype.val hpow
          have hzp_eq : Subgroup.zpowers x = H := by
            refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxH) ?_
            rw [hH, Nat.card_zpowers, orderOf_eq_prime hxp hx_ne]
          ⟨⟨x, hx_ne, hxp⟩, Subtype.ext hzp_eq⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    have heq : Fintype.card {x : H // x ≠ 1} + 1 = p := by
      simpa only [Fintype.card_option, hH_card] using
        Fintype.card_congr (Equiv.optionSubtypeNe (1 : H))
    rw [Fintype.card_congr eH]
    omega
  have hX : Nat.card X = (p - 1) * Nat.card Y := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (Equiv.sigmaFiberEquiv κ),
      Fintype.card_sigma, Nat.card_eq_fintype_card]
    simp [hfiber, mul_comm]
  rw [hS, hX]

/-- In any finite group $G$, $|\{g \in G \mid g^2 = 1\}| = 1 + |\{H \le G \mid |H| = 2\}|$. -/
theorem natCard_sq_eq_one_eq (G : Type*) [Group G] [Finite G] :
    Nat.card {g : G // g ^ 2 = 1} = 1 + Nat.card {H : Subgroup G // Nat.card H = 2} := by
  simpa using natCard_pow_prime_eq_one_eq G Nat.prime_two

/-- For $m \neq 0$, `DihedralGroup (2 * m)` has exactly $2m + 1$ subgroups of order $2$. -/
theorem dihedral_natCard_order_two_subgroups_even {m : ℕ} (hm : m ≠ 0) :
    Nat.card {H : Subgroup (DihedralGroup (2 * m)) // Nat.card H = 2} = 2 * m + 1 := by
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero hm⟩
  have h := natCard_sq_eq_one_eq (DihedralGroup (2 * m))
  rw [DihedralGroup.natCard_sq_eq_one_even hm] at h
  omega

/-- For every $m \in \mathbb{N}$, `SemidihedralGroup m` has exactly $2^{m+2} + 1$ subgroups of
order $2$. -/
theorem semidihedral_natCard_order_two_subgroups (m : ℕ) :
    Nat.card {H : Subgroup (SemidihedralGroup m) // Nat.card H = 2} = 2 ^ (m + 2) + 1 := by
  have : Finite (SemidihedralGroup m) :=
    Nat.finite_of_card_ne_zero (by rw [SemidihedralGroup.nat_card]; positivity)
  have h := natCard_sq_eq_one_eq (SemidihedralGroup m)
  rw [SemidihedralGroup.natCard_sq_eq_one m] at h
  omega

/-- For $n \neq 0$, `QuaternionGroup n` has a unique subgroup of order $2$. -/
theorem quaternion_natCard_order_two_subgroups {n : ℕ} (hn : n ≠ 0) :
    Nat.card {H : Subgroup (QuaternionGroup n) // Nat.card H = 2} = 1 := by
  have : NeZero n := ⟨hn⟩
  have h := natCard_sq_eq_one_eq (QuaternionGroup n)
  rw [QuaternionGroup.natCard_sq_eq_one hn] at h
  omega

private lemma q_a_one_pow {n : ℕ} (k : ℕ) :
    (QuaternionGroup.a 1 : QuaternionGroup n) ^ k = QuaternionGroup.a (k : ZMod (2 * n)) := by
  have hk := map_pow (TauCeti.quaternionRotationsMulEquiv n)
    (⟨QuaternionGroup.a 1, TauCeti.a_mem_quaternionRotations 1⟩ :
      TauCeti.quaternionRotations n) k
  rw [TauCeti.quaternionRotationsMulEquiv_a] at hk
  have hpow : (Multiplicative.ofAdd (1 : ZMod (2 * n))) ^ k =
      Multiplicative.ofAdd (k : ZMod (2 * n)) :=
    Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])
  rw [hpow] at hk
  have h2 := congrArg (fun x ↦ ((TauCeti.quaternionRotationsMulEquiv n).symm x :
    QuaternionGroup n)) hk
  simp only [MulEquiv.symm_apply_apply, Subgroup.coe_pow,
    TauCeti.coe_quaternionRotationsMulEquiv_symm, toAdd_ofAdd] at h2
  exact h2

/-- For $m \ge 1$, `QuaternionGroup (2 ^ m)` contains a maximal subgroup (of index $2$)
isomorphic to `QuaternionGroup (2 ^ (m - 1))`, namely $\langle a_2, xa_0 \rangle$. -/
theorem quaternion_exists_isCoatom_mulEquiv_pred {m : ℕ} (hm : 1 ≤ m) :
    ∃ M : Subgroup (QuaternionGroup (2 ^ m)),
      IsCoatom M ∧ Nonempty (M ≃* QuaternionGroup (2 ^ (m - 1))) := by
  let c : QuaternionGroup (2 ^ m) := QuaternionGroup.a 2
  let x : QuaternionGroup (2 ^ m) := QuaternionGroup.xa 0
  have ha1_ord : orderOf (QuaternionGroup.a 1 : QuaternionGroup (2 ^ m)) = 2 * 2 ^ m := by
    have : NeZero (2 * 2 ^ m) := ⟨mul_ne_zero two_ne_zero (pow_ne_zero m two_ne_zero)⟩
    have h1 : orderOf (⟨QuaternionGroup.a 1, TauCeti.a_mem_quaternionRotations 1⟩ :
        TauCeti.quaternionRotations (2 ^ m)) = 2 * 2 ^ m := by
      rw [← MulEquiv.orderOf_eq (TauCeti.quaternionRotationsMulEquiv (2 ^ m)),
        TauCeti.quaternionRotationsMulEquiv_a]
      change addOrderOf (1 : ZMod (2 * 2 ^ m)) = 2 * 2 ^ m
      exact ZMod.addOrderOf_one _
    exact (Subgroup.orderOf_coe (⟨QuaternionGroup.a 1, TauCeti.a_mem_quaternionRotations 1⟩ :
      TauCeti.quaternionRotations (2 ^ m))).trans h1
  have hc_eq : c = (QuaternionGroup.a 1 : QuaternionGroup (2 ^ m)) ^ 2 := by
    dsimp only [c]; rw [q_a_one_pow]; simp
  have hord_c : orderOf c = 2 * 2 ^ (m - 1) := by
    rw [hc_eq, orderOf_pow, ha1_ord, Nat.gcd_eq_right (dvd_mul_right 2 _),
      Nat.mul_div_cancel_left _ two_pos, show 2 ^ m = 2 * 2 ^ (m - 1) by
        rw [← pow_succ']; congr 1; omega]
  have hx2 : x ^ 2 = c ^ (2 ^ (m - 1)) := by
    dsimp only [x]
    rw [sq, QuaternionGroup.xa_mul_xa, sub_zero, add_zero, hc_eq, ← pow_mul, q_a_one_pow]
    congr 2
    rw [← pow_succ', Nat.sub_add_cancel hm]
  have hconj : x * c * x⁻¹ = c⁻¹ :=
    TauCeti.conj_eq_inv_of_notMem_quaternionRotations
      (TauCeti.xa_notMem_quaternionRotations 0) (TauCeti.a_mem_quaternionRotations 2)
  have hx_nmem : x ∉ Subgroup.zpowers c := fun hx_mem ↦
    TauCeti.xa_notMem_quaternionRotations (0 : ZMod (2 * 2 ^ m))
      ((Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations 2)) hx_mem)
  let φ : QuaternionGroup (2 ^ (m - 1)) →* QuaternionGroup (2 ^ m) :=
    QuaternionGroup.liftHom (hord_c ▸ pow_orderOf_eq_one c) hx2 hconj
  have hφ_inj : Function.Injective φ :=
    QuaternionGroup.liftHom_injective hord_c hx2 hconj hx_nmem
  let e : QuaternionGroup (2 ^ (m - 1)) ≃* φ.range :=
    MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun a b h ↦ hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  have hcard_range : Nat.card φ.range = 2 ^ (m + 1) := by
    rw [← Nat.card_congr e.toEquiv, QuaternionGroup.nat_card_two_pow,
      show m - 1 + 2 = m + 1 by omega]
  have hidx : φ.range.index = 2 := by
    have hmul := φ.range.card_mul_index
    rw [hcard_range, QuaternionGroup.nat_card_two_pow, show 2 ^ (m + 2) = 2 ^ (m + 1) * 2 by
      rw [← pow_succ]] at hmul
    exact Nat.mul_left_cancel (pow_pos two_pos (m + 1)) hmul
  exact ⟨φ.range, Subgroup.isCoatom_of_index_prime (by rw [hidx]; exact Nat.prime_two), ⟨e.symm⟩⟩

private lemma torsion_zmod_pow_equiv {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    Nonempty (ZMod p ≃ {x : Multiplicative (ZMod (p ^ e)) // x ^ p = 1}) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (e - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hmul_eq : p * p ^ (e - 1) = p ^ e := by rw [← pow_succ', Nat.sub_add_cancel he]
  let τ := TauCeti.zmodTorsionByEquiv p (p ^ (e - 1))
  let ρ := ZMod.ringEquivCongr hmul_eq
  refine ⟨{
    toFun := fun v ↦ ⟨Multiplicative.ofAdd (ρ (τ v).1), by
      have h0 := AddSubgroup.torsionBy.nsmul_iff.mp (τ v).2
      have hm := congrArg ρ h0
      rw [map_nsmul, map_zero] at hm
      exact Multiplicative.toAdd.injective (by simpa using hm)⟩
    invFun := fun x ↦ τ.symm ⟨ρ.symm (Multiplicative.toAdd x.1),
      AddSubgroup.torsionBy.nsmul_iff.mpr (by
        have hadd : p • Multiplicative.toAdd x.1 = 0 := by
          rw [← toAdd_pow, x.2, toAdd_one]
        rw [← map_nsmul, hadd, map_zero])⟩
    left_inv := fun v ↦ by
      apply τ.injective
      rw [τ.apply_symm_apply]
      exact Subtype.ext (by simp [ρ])
    right_inv := fun x ↦ by
      refine Subtype.ext (Multiplicative.toAdd.injective ?_)
      dsimp only
      rw [toAdd_ofAdd, AddEquiv.apply_symm_apply, ρ.apply_symm_apply] }⟩

/-- Characterization of $g^p = 1$ in `ModularMaximalCyclicGroup p m` when $p \neq 2$ or
$0 < m$. -/
theorem modular_pow_prime_eq_one_iff {p : ℕ} (hp : p.Prime) {m : ℕ} (h : p ≠ 2 ∨ 0 < m)
    (g : ModularMaximalCyclicGroup p m) :
    g ^ p = 1 ↔ (p : ZMod (p ^ (m + 2))) * Multiplicative.toAdd g.left = 0 := by
  rcases eq_or_ne p 2 with rfl | hp2
  · have hm : 0 < m := h.resolve_left (by decide)
    rw [ModularMaximalCyclicGroup.sq_two m g, ← SemidirectProduct.inl.map_one,
      SemidirectProduct.inl_injective.eq_iff, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
      (ModularMaximalCyclicGroup.isUnit_one_add_val_mul_two_pow hm
        (Multiplicative.toAdd g.right)).mul_left_eq_zero,
      Nat.cast_ofNat]
  · rw [ModularMaximalCyclicGroup.pow_of_odd (hp.odd_of_ne_two hp2) g,
      ← SemidirectProduct.inl.map_one, SemidirectProduct.inl_injective.eq_iff, ← ofAdd_zero,
      Multiplicative.ofAdd.injective.eq_iff]

/-- When $p \neq 2$ or $0 < m$, `ModularMaximalCyclicGroup p m` has exactly $p^2$ elements
satisfying $g^p = 1$. -/
theorem modular_natCard_pow_prime_eq_one {p : ℕ} (hp : p.Prime) {m : ℕ} (h : p ≠ 2 ∨ 0 < m) :
    Nat.card {g : ModularMaximalCyclicGroup p m // g ^ p = 1} = p ^ 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨φ⟩ := torsion_zmod_pow_equiv hp (by omega : 1 ≤ m + 2)
  have hmul_iff : ∀ x : Multiplicative (ZMod (p ^ (m + 2))),
      x ^ p = 1 ↔ (p : ZMod (p ^ (m + 2))) * Multiplicative.toAdd x = 0 := fun x ↦ by
    rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_pow, toAdd_one, nsmul_eq_mul]
  let e : ZMod p × ZMod p ≃ {g : ModularMaximalCyclicGroup p m // g ^ p = 1} :=
    { toFun := fun ⟨t, j⟩ ↦ ⟨⟨(φ t).1, Multiplicative.ofAdd j⟩,
        (modular_pow_prime_eq_one_iff hp h _).mpr ((hmul_iff _).mp (φ t).2)⟩
      invFun := fun ⟨g, hg⟩ ↦
        ⟨φ.symm ⟨g.left, (hmul_iff g.left).mpr ((modular_pow_prime_eq_one_iff hp h g).mp hg)⟩,
          Multiplicative.toAdd g.right⟩
      left_inv := fun ⟨t, j⟩ ↦ Prod.ext (by simp) rfl
      right_inv := fun ⟨⟨l, r⟩, hg⟩ ↦ Subtype.ext (SemidirectProduct.ext (by
        exact congrArg Subtype.val (φ.apply_symm_apply _)) rfl) }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_zmod, sq]

private lemma natCard_order_prime_subgroups_of_pow_eq_sq {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (h : Nat.card {g : G // g ^ p = 1} = p ^ 2) :
    Nat.card {H : Subgroup G // Nat.card H = p} = p + 1 := by
  have h1 := natCard_pow_prime_eq_one_eq G hp
  rw [h] at h1
  have hsq : p ^ 2 = 1 + (p - 1) * (p + 1) := by have : 1 ≤ p := hp.pos; zify [this]; ring
  rw [hsq] at h1
  exact Nat.mul_left_cancel (Nat.sub_pos_of_lt hp.one_lt) (Nat.add_left_cancel h1).symm

/-- When $p \neq 2$ or $0 < m$, `ModularMaximalCyclicGroup p m` has exactly $p + 1$ subgroups of
order $p$. -/
theorem modular_natCard_order_prime_subgroups {p : ℕ} (hp : p.Prime) {m : ℕ} (h : p ≠ 2 ∨ 0 < m) :
    Nat.card {H : Subgroup (ModularMaximalCyclicGroup p m) // Nat.card H = p} = p + 1 :=
  have : Finite (ModularMaximalCyclicGroup p m) := ModularMaximalCyclicGroup.finite hp m
  natCard_order_prime_subgroups_of_pow_eq_sq hp (modular_natCard_pow_prime_eq_one hp h)

/-- In a nontrivial finite product $\prod_{i : \mathrm{Fin}\, r} \mathbb{Z}/p^{e_i}\mathbb{Z}$
($p$ prime, $e_i \ge 1$), the number of elements satisfying $g^p = 1$ equals $p^r$. -/
theorem natCard_pow_prime_eq_one_pi_zmod {p r : ℕ} (hp : p.Prime) (e : Fin r → ℕ)
    (he : ∀ i, 1 ≤ e i) :
    Nat.card {g : (∀ i : Fin r, Multiplicative (ZMod (p ^ e i))) // g ^ p = 1} = p ^ r := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let φ : (i : Fin r) → ZMod p ≃ {x : Multiplicative (ZMod (p ^ e i)) // x ^ p = 1} :=
    fun i ↦ Classical.choice (torsion_zmod_pow_equiv hp (he i))
  let eIso : (∀ i : Fin r, ZMod p) ≃
      {g : (∀ i : Fin r, Multiplicative (ZMod (p ^ e i))) // g ^ p = 1} :=
    { toFun := fun v ↦ ⟨fun i ↦ (φ i (v i)).1, funext fun i ↦ (φ i (v i)).2⟩
      invFun := fun g i ↦ (φ i).symm ⟨g.1 i, congrFun g.2 i⟩
      left_inv := fun v ↦ funext fun i ↦ (φ i).left_inv (v i)
      right_inv := fun g ↦ Subtype.ext (funext fun i ↦ congrArg Subtype.val ((φ i).right_inv _)) }
  rw [← Nat.card_congr eIso, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- For prime $p$ and $a, b \ge 1$, the product
$\mathrm{Multiplicative}(\mathbb{Z}/p^a\mathbb{Z}) \times
\mathrm{Multiplicative}(\mathbb{Z}/p^b\mathbb{Z})$ has exactly $p + 1$ subgroups of order $p$. -/
theorem natCard_order_prime_subgroups_prod_zmod {p a b : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nat.card {H : Subgroup (Multiplicative (ZMod (p ^ a)) × Multiplicative (ZMod (p ^ b))) //
      Nat.card H = p} = p + 1 := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ b) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let e2 : (Multiplicative (ZMod (p ^ a)) × Multiplicative (ZMod (p ^ b))) ≃*
      (∀ i : Fin 2, Multiplicative (ZMod (p ^ ![a, b] i))) :=
    { toFun := fun ⟨x, y⟩ i ↦ match i with | ⟨0, _⟩ => x | ⟨1, _⟩ => y
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by rcases i with _ | _ | i <;> [rfl; rfl; omega]
      map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ funext fun ⟨i, hi⟩ ↦ by
        rcases i with _ | _ | i <;> [rfl; rfl; omega] }
  refine natCard_order_prime_subgroups_of_pow_eq_sq hp ?_
  rw [natCard_pow_eq_one_congr e2 p]
  exact natCard_pow_prime_eq_one_pi_zmod hp ![a, b] fun i ↦ by fin_cases i <;> assumption

/-- For prime $p$, $r \ge 3$, and $e_i \ge 1$, the product
$\prod_{i : \mathrm{Fin}\, r} \mathrm{Multiplicative}(\mathbb{Z}/p^{e_i}\mathbb{Z})$ has
strictly more than $p + 1$ subgroups of order $p$. -/
theorem prime_add_one_lt_natCard_order_prime_subgroups_pi {p r : ℕ} (hp : p.Prime)
    (hr : 3 ≤ r) (e : Fin r → ℕ) (he : ∀ i, 1 ≤ e i) :
    p + 1 < Nat.card {H : Subgroup (∀ i : Fin r, Multiplicative (ZMod (p ^ e i))) //
      Nat.card H = p} := by
  have : ∀ i, NeZero (p ^ e i) := fun i ↦ ⟨pow_ne_zero _ hp.ne_zero⟩
  have h1 := natCard_pow_prime_eq_one_eq (∀ i : Fin r, Multiplicative (ZMod (p ^ e i))) hp
  rw [natCard_pow_prime_eq_one_pi_zmod hp e he] at h1
  have hlt : 1 + (p - 1) * (p + 1) < p ^ r := by
    have : p ^ 2 = 1 + (p - 1) * (p + 1) := by have : 1 ≤ p := hp.pos; zify [this]; ring
    rw [← this]; exact Nat.pow_lt_pow_right hp.one_lt (by omega)
  rw [h1] at hlt
  exact (Nat.mul_lt_mul_left (Nat.sub_pos_of_lt hp.one_lt)).mp (Nat.add_lt_add_iff_left.mp hlt)

end PrimeOrderCounts

end Papers.arxiv_2211_14910
