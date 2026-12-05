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
public import Papers.arxiv_2211_14910.Preliminaries

import PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.SpecificGroups.TwoGroupCommutativity
import PaperLib.GroupTheory.Subgroup.Interval

/-!
# Burnside's Order-$p$ Witness Bound and Nilpotent Prime-Power Reduction

Formalization of Burnside's unique-order-$p$ subgroup theorem, the $\ge p + 1$ order-$p$ witness
bound, the nilpotent prime-power reduction (`lem: lt5->p-group`), and its sharpness witnesses from
Burrell–Cocke–McCulloch (`arXiv:2211.14910v1`):

1. **Burnside's unique-order-$p$ subgroup theorem and $\ge p + 1$ witness bound**:
   a finite $p$-group with at most one subgroup of order $p$ is cyclic or (when $p = 2$)
   generalized quaternion (`QuaternionGroup (2 ^ (k - 2))` for $k \ge 3$); contrapositively,
   any finite $p$-group with $> 1$ subgroups of order $p$ contains a copy of $C_p \times C_p$
   and hence at least $p + 1$ subgroups of order $p$.
2. **Prime-power reduction (`lem: lt5->p-group`) and sharpness witnesses**:
   nonabelian nilpotent groups with $\delta_{\mathcal{CD}}(G) < 7$ are $p$-groups, and those with
   $\delta_{\mathcal{CD}}(G) < 6$ are $2$-groups or $3$-groups; sharpness witnesses
   $Q_8 \times C_p$ ($\delta_{\mathcal{CD}} = 7$) and $\mathrm{Mod}_{p, 0}$
   ($\delta_{\mathcal{CD}} = p + 1$, giving $\delta_{\mathcal{CD}}(\mathrm{Mod}_{5, 0}) = 6$ and
   $\delta_{\mathcal{CD}}(\mathrm{Mod}_{3, 0}) = 4$).

## Main declarations

All declarations live in `namespace Papers.arxiv_2211_14910`:

- `natCard_order_prime_subgroups_le_of_injective`: monotonicity of the count of order-$p$
  subgroups along an injective group homomorphism.
- `isCyclic_or_nonempty_mulEquiv_quaternion_of_natCard_order_prime_subgroups_le_one`,
  `add_one_le_natCard_order_prime_of_one_lt`: Burnside's theorem and the $p + 1$ order-$p$ lower
  bound.
- `exists_isPGroup_of_isNilpotent_deltaCD_lt_seven`,
  `isPGroup_two_or_three_of_isNilpotent_deltaCD_lt_six`: nilpotent prime-power reduction.
- `deltaCD_quaternionGroup_two_prod_zmod`, `modular_deltaCD_zero`: sharpness witnesses for
  $\delta_{\mathcal{CD}}(Q_8 \times C_p) = 7$ and
  $\delta_{\mathcal{CD}}(\mathrm{Mod}_{p, 0}) = p + 1$.

## Source correspondence

- `main.tex` (line 130, `arXiv:2211.14910v1`):
  `isCyclic_or_nonempty_mulEquiv_quaternion_of_natCard_order_prime_subgroups_le_one`.
- `alternative_proofs.tex` (lines 5–21, `arXiv:2211.14910v1`):
  - `lem: lt5->p-group` and sharpness witnesses:
    `exists_isPGroup_of_isNilpotent_deltaCD_lt_seven`,
    `isPGroup_two_or_three_of_isNilpotent_deltaCD_lt_six`,
    `deltaCD_quaternionGroup_two_prod_zmod`, `modular_deltaCD_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_14910

open scoped Pointwise

/-! ### 1. Burnside's Unique-Order-$p$ Subgroup Theorem and the $p + 1$ Witness Bound -/

section BurnsideUniquePrimeSubgroup

/-- An injective group homomorphism $f : K \to G$ into a finite group $G$ maps order-$p$ subgroups
injectively into order-$p$ subgroups, so the number of order-$p$ subgroups of $K$ is at most that
of $G$. -/
theorem natCard_order_prime_subgroups_le_of_injective {K G : Type*} [Group K] [Group G]
    [Finite G] (f : K →* G) (hf : Function.Injective f) (p : ℕ) :
    Nat.card {H : Subgroup K // Nat.card H = p} ≤
      Nat.card {H : Subgroup G // Nat.card H = p} := by
  have : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G ↦ (H : Set G))
    SetLike.coe_injective
  refine Nat.card_le_card_of_injective
    (fun H ↦ ⟨H.1.map f, ?_⟩) (fun H₁ H₂ heq ↦ Subtype.ext ?_)
  · rw [Nat.card_congr (H.1.equivMapOfInjective f hf).symm.toEquiv, H.2]
  · exact Subgroup.map_injective hf (congrArg Subtype.val heq)

private lemma natCard_order_prime_elemAbelian_sq {p : ℕ} (hp : p.Prime) :
    p + 1 ≤ Nat.card {H : Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p)) //
      Nat.card H = p} := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let V := Multiplicative (ZMod p) × Multiplicative (ZMod p)
  have hfin : Finite (Subgroup V) :=
    Finite.of_injective (fun H : Subgroup V ↦ (H : Set V)) SetLike.coe_injective
  let _ := Fintype.ofFinite {H : Subgroup V // Nat.card H = p}
  let Hinf : {H : Subgroup V // Nat.card H = p} :=
    ⟨Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod p), 1), by
      rw [Nat.card_zpowers]
      refine orderOf_eq_prime ?_ ?_
      · rw [Prod.pow_mk, one_pow]
        refine Prod.ext (Multiplicative.toAdd.injective ?_) rfl
        rw [toAdd_pow, toAdd_ofAdd, nsmul_one, ZMod.natCast_self]
        rfl
      · intro h1
        have hv := congrArg (fun u : V ↦ Multiplicative.toAdd u.1) h1
        simp only [toAdd_ofAdd, Prod.fst_one, toAdd_one] at hv
        exact one_ne_zero hv⟩
  let Hi : ZMod p → {H : Subgroup V // Nat.card H = p} :=
    fun i ↦ ⟨Subgroup.zpowers (Multiplicative.ofAdd i, Multiplicative.ofAdd (1 : ZMod p)), by
      rw [Nat.card_zpowers]
      refine orderOf_eq_prime ?_ ?_
      · rw [Prod.pow_mk]
        refine Prod.ext (Multiplicative.toAdd.injective ?_) (Multiplicative.toAdd.injective ?_)
        · rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
          rfl
        · rw [toAdd_pow, toAdd_ofAdd, nsmul_one, ZMod.natCast_self]
          rfl
      · intro h1
        have hv := congrArg (fun u : V ↦ Multiplicative.toAdd u.2) h1
        simp only [toAdd_ofAdd, Prod.snd_one, toAdd_one] at hv
        exact one_ne_zero hv⟩
  have hHi_inj : Function.Injective Hi := fun i j hij ↦ by
    have hsub : Subgroup.zpowers (Multiplicative.ofAdd i, Multiplicative.ofAdd (1 : ZMod p)) =
        Subgroup.zpowers (Multiplicative.ofAdd j, Multiplicative.ofAdd (1 : ZMod p)) :=
      congrArg Subtype.val hij
    have hmem : (Multiplicative.ofAdd i, Multiplicative.ofAdd (1 : ZMod p)) ∈
        Subgroup.zpowers (Multiplicative.ofAdd j, Multiplicative.ofAdd (1 : ZMod p)) :=
      hsub ▸ Subgroup.mem_zpowers _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have h1 : (k : ZMod p) * j = i := by
      simpa [zsmul_eq_mul] using congrArg (fun u : V ↦ Multiplicative.toAdd u.1) hk
    have h2 : (k : ZMod p) * 1 = 1 := by
      simpa [zsmul_eq_mul] using congrArg (fun u : V ↦ Multiplicative.toAdd u.2) hk
    rw [mul_one] at h2
    rw [← h1, h2, one_mul]
  have hnot : Hinf ∉ Finset.univ.image Hi := by
    rw [Finset.mem_image]
    rintro ⟨i, -, hhi⟩
    have hsub : (Hinf : Subgroup V) = (Hi i : Subgroup V) := (congrArg Subtype.val hhi).symm
    have hmem : (Multiplicative.ofAdd i, Multiplicative.ofAdd (1 : ZMod p)) ∈
        (Hinf : Subgroup V) := hsub ▸ Subgroup.mem_zpowers _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hk2 : Multiplicative.toAdd ((1 : Multiplicative (ZMod p)) ^ k) =
        Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod p)) :=
      congrArg (fun u : V ↦ Multiplicative.toAdd u.2) hk
    rw [one_zpow, toAdd_one, toAdd_ofAdd] at hk2
    exact zero_ne_one hk2
  let S : Finset {H : Subgroup V // Nat.card H = p} := insert Hinf (Finset.univ.image Hi)
  have hS_card : S.card = p + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hHi_inj,
      Finset.card_univ, ZMod.card, add_comm]
  rw [← hS_card, Nat.card_eq_fintype_card]
  exact S.card_le_univ

/-- **Burnside's Unique-Order-$p$ Subgroup Theorem**: a finite $p$-group ($p$ prime) with at most
one subgroup of order $p$ is cyclic or (when $p = 2$) isomorphic to a generalized quaternion
$2$-group `QuaternionGroup (2 ^ (k - 2))` with $k \ge 3$. -/
theorem isCyclic_or_nonempty_mulEquiv_quaternion_of_natCard_order_prime_subgroups_le_one
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hP : IsPGroup p G)
    (hle : Nat.card {H : Subgroup G // Nat.card H = p} ≤ 1) :
    IsCyclic G ∨ (p = 2 ∧ ∃ k : ℕ, 3 ≤ k ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (k - 2)))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hno : ∀ H : Subgroup G,
      ¬ Nonempty (H ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := fun H ⟨e⟩ ↦ by
    have hge := (natCard_order_prime_elemAbelian_sq hp).trans
      ((natCard_order_prime_subgroups_le_of_injective e.symm.toMonoidHom e.symm.injective p).trans
        (natCard_order_prime_subgroups_le_of_injective H.subtype H.subtype_injective p))
    have := hp.two_le
    omega
  by_cases hp2 : p = 2
  · subst hp2
    rcases hP.isCyclic_or_quaternion_of_two_of_no_elemAbelian_sq hno with hcyc | ⟨k, hk1, ⟨e⟩⟩
    · exact Or.inl hcyc
    · exact Or.inr ⟨rfl, k + 2, by omega, ⟨e⟩⟩
  · exact Or.inl (hP.isCyclic_of_odd_of_no_elemAbelian_sq hp2 hno)

/-- Every finite $p$-group ($p$ prime) possessing more than one subgroup of order $p$ contains a
subgroup isomorphic to $C_p \times C_p$ and hence at least $p + 1$ subgroups of order $p$. -/
theorem add_one_le_natCard_order_prime_of_one_lt {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hP : IsPGroup p G)
    (hlt : 1 < Nat.card {H : Subgroup G // Nat.card H = p}) :
    p + 1 ≤ Nat.card {H : Subgroup G // Nat.card H = p} := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let instFinSub : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G ↦ (H : Set G))
    SetLike.coe_injective
  let instFinOrd : Finite {H : Subgroup G // Nat.card H = p} := @Subtype.finite _ instFinSub _
  have hne : Nonempty {H : Subgroup G // Nat.card H = p} := by
    let _ := @Fintype.ofFinite _ instFinOrd
    rw [← Fintype.card_pos_iff, ← Nat.card_eq_fintype_card]
    omega
  have hnt : Nontrivial G := by
    obtain ⟨⟨H, hH⟩⟩ := hne
    have hHnt : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (hH ▸ hp.one_lt)
    obtain ⟨x, hx⟩ := exists_ne (1 : H)
    exact ⟨⟨x.1, 1, fun h ↦ hx (Subtype.ext h)⟩⟩
  obtain ⟨Z₀, hZ₀_le, _, hZ₀_card⟩ := hP.exists_le_inf_center_card_eq_prime top_ne_bot
  have hZ₀_center : Z₀ ≤ Subgroup.center G := hZ₀_le.trans inf_le_right
  have hex : ∃ X : Subgroup G, Nat.card X = p ∧ X ≠ Z₀ := by
    by_contra hall
    push Not at hall
    have hsub : Subsingleton {H : Subgroup G // Nat.card H = p} :=
      ⟨fun ⟨H₁, h₁⟩ ⟨H₂, h₂⟩ ↦ Subtype.ext ((hall H₁ h₁).trans (hall H₂ h₂).symm)⟩
    have hcard1 : Nat.card {H : Subgroup G // Nat.card H = p} ≤ 1 :=
      @Finite.card_le_one_iff_subsingleton _ instFinOrd |>.mpr hsub
    omega
  obtain ⟨X, hX_card, hX_ne⟩ := hex
  have hZ₀_cyc : IsCyclic Z₀ := isCyclic_of_prime_card hZ₀_card
  have hX_cyc : IsCyclic X := isCyclic_of_prime_card hX_card
  obtain ⟨z₀, hz₀⟩ := IsCyclic.exists_generator (α := Z₀)
  obtain ⟨x₀, hx₀⟩ := IsCyclic.exists_generator (α := X)
  let z : G := z₀.1
  let x : G := x₀.1
  have hord_z : orderOf z = p := by
    rw [← hZ₀_card, ← Subgroup.card_top (G := Z₀),
      ← (Subgroup.eq_top_iff' _).mpr hz₀, Nat.card_zpowers, Subgroup.orderOf_coe]
  have hord_x : orderOf x = p := by
    rw [← hX_card, ← Subgroup.card_top (G := X),
      ← (Subgroup.eq_top_iff' _).mpr hx₀, Nat.card_zpowers, Subgroup.orderOf_coe]
  have hinf : Z₀ ⊓ X = ⊥ := by
    have hdvd : Nat.card ↥(Z₀ ⊓ X) ∣ Nat.card Z₀ := Subgroup.card_dvd_of_le inf_le_left
    rw [hZ₀_card] at hdvd
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · exact Subgroup.eq_bot_of_card_eq _ h1
    · exfalso
      have hcard_inf : Nat.card Z₀ ≤ Nat.card ↥(Z₀ ⊓ X) := by rw [hZ₀_card, hp']
      have hle1 : Z₀ ≤ X := (Subgroup.eq_of_le_of_card_ge inf_le_left hcard_inf) ▸ inf_le_right
      exact hX_ne (Subgroup.eq_of_le_of_card_ge hle1 (by rw [hX_card, hZ₀_card])).symm
  have hcomm_zx : z * x = x * z := (Subgroup.mem_center_iff.mp (hZ₀_center z₀.2) x).symm
  have pow_val_add {w : G} (hw : w ^ p = 1) (u v : ZMod p) :
      w ^ (u + v).val = w ^ u.val * w ^ v.val := by
    rw [ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.div_add_mod (u.val + v.val) p]
    rw [pow_add, pow_mul, hw, one_pow, one_mul]
  let f : Multiplicative (ZMod p) × Multiplicative (ZMod p) →* G :=
    { toFun := fun uv ↦ z ^ (Multiplicative.toAdd uv.1).val * x ^ (Multiplicative.toAdd uv.2).val
      map_one' := by simp
      map_mul' := fun u v ↦ by
        obtain ⟨u₁, u₂⟩ := u
        obtain ⟨v₁, v₂⟩ := v
        have hz_pow : z ^ p = 1 := hord_z ▸ pow_orderOf_eq_one z
        have hx_pow : x ^ p = 1 := hord_x ▸ pow_orderOf_eq_one x
        simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul]
        rw [pow_val_add hz_pow, pow_val_add hx_pow]
        have hcomm_pow : x ^ (Multiplicative.toAdd u₂).val * z ^ (Multiplicative.toAdd v₁).val =
            z ^ (Multiplicative.toAdd v₁).val * x ^ (Multiplicative.toAdd u₂).val :=
          ((Commute.pow_left (show Commute z x from hcomm_zx) _).pow_right _).eq.symm
        calc z ^ (Multiplicative.toAdd u₁).val * z ^ (Multiplicative.toAdd v₁).val *
              (x ^ (Multiplicative.toAdd u₂).val * x ^ (Multiplicative.toAdd v₂).val)
            = z ^ (Multiplicative.toAdd u₁).val *
                (z ^ (Multiplicative.toAdd v₁).val * x ^ (Multiplicative.toAdd u₂).val) *
                x ^ (Multiplicative.toAdd v₂).val := by simp [mul_assoc]
          _ = z ^ (Multiplicative.toAdd u₁).val *
                (x ^ (Multiplicative.toAdd u₂).val * z ^ (Multiplicative.toAdd v₁).val) *
                x ^ (Multiplicative.toAdd v₂).val := by rw [← hcomm_pow]
          _ = _ := by simp [mul_assoc] }
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro ⟨u₁, u₂⟩ huv
    let a := Multiplicative.toAdd u₁
    let b := Multiplicative.toAdd u₂
    change z ^ a.val * x ^ b.val = 1 at huv
    have hz_in : z ^ a.val ∈ Z₀ := Z₀.pow_mem z₀.2 a.val
    have hx_in : x ^ b.val ∈ X := X.pow_mem x₀.2 b.val
    have hzx_eq : x ^ b.val = (z ^ a.val)⁻¹ := eq_inv_of_mul_eq_one_right huv
    have hbot : x ^ b.val = 1 := Subgroup.mem_bot.mp (hinf ▸ ⟨hzx_eq ▸ Z₀.inv_mem hz_in, hx_in⟩)
    have hbotz : z ^ a.val = 1 := by simpa [hbot] using huv
    have ha_dvd : p ∣ a.val :=
      Nat.dvd_trans (dvd_of_eq hord_z.symm) (orderOf_dvd_of_pow_eq_one hbotz)
    have hb_dvd : p ∣ b.val :=
      Nat.dvd_trans (dvd_of_eq hord_x.symm) (orderOf_dvd_of_pow_eq_one hbot)
    have ha0 : a = 0 := (ZMod.val_eq_zero a).mp (Nat.eq_zero_of_dvd_of_lt ha_dvd a.val_lt)
    have hb0 : b = 0 := (ZMod.val_eq_zero b).mp (Nat.eq_zero_of_dvd_of_lt hb_dvd b.val_lt)
    exact Prod.ext (Multiplicative.toAdd.injective ha0) (Multiplicative.toAdd.injective hb0)
  exact (natCard_order_prime_elemAbelian_sq hp).trans
    (natCard_order_prime_subgroups_le_of_injective f hf_inj p)

end BurnsideUniquePrimeSubgroup

/-! ### 2. Nilpotent Prime-Power Reduction and Sharpness Witnesses -/

section PrimePowerReduction

private noncomputable def subgroupProdEquivOfCoprime {A B : Type*} [Group A] [Group B]
    (hcop : (Nat.card A).Coprime (Nat.card B)) :
    Subgroup A × Subgroup B ≃ Subgroup (A × B) where
  toFun p := p.1.prod p.2
  invFun K := (K.map (MonoidHom.fst A B), K.map (MonoidHom.snd A B))
  left_inv p := Prod.ext
    (by
      ext a
      exact ⟨fun ⟨_, ⟨ha, _⟩, h⟩ ↦ h ▸ ha, fun ha ↦ ⟨(a, 1), ⟨ha, p.2.one_mem⟩, rfl⟩⟩)
    (by
      ext b
      exact ⟨fun ⟨_, ⟨_, hb⟩, h⟩ ↦ h ▸ hb, fun hb ↦ ⟨(1, b), ⟨p.1.one_mem, hb⟩, rfl⟩⟩)
  right_inv K := by
    change (K.map (MonoidHom.fst A B)).prod (K.map (MonoidHom.snd A B)) = K
    refine le_antisymm ?_ (Subgroup.le_prod_iff.mpr ⟨le_rfl, le_rfl⟩)
    rintro ⟨a, b⟩ ⟨⟨⟨a₁, b₁⟩, h₁, ha₁⟩, ⟨⟨a₂, b₂⟩, h₂, hb₂⟩⟩
    dsimp only [MonoidHom.coe_fst, MonoidHom.coe_snd] at ha₁ hb₂
    subst ha₁ hb₂
    let u : ℤ := (Nat.card B : ℤ).gcdA (Nat.card A : ℤ)
    let v : ℤ := (Nat.card A : ℤ).gcdA (Nat.card B : ℤ)
    have hbez1 : (Nat.card B : ℤ) * u + (Nat.card A : ℤ) *
        (Nat.card B : ℤ).gcdB (Nat.card A : ℤ) = 1 := by
      have hg := Int.gcd_eq_gcd_ab (Nat.card B : ℤ) (Nat.card A : ℤ)
      have h1 : Int.gcd (Nat.card B : ℤ) (Nat.card A : ℤ) = 1 := by
        rw [Int.gcd_natCast_natCast]; exact hcop.symm
      rw [h1, Nat.cast_one] at hg
      exact hg.symm
    have hbez2 : (Nat.card A : ℤ) * v + (Nat.card B : ℤ) *
        (Nat.card A : ℤ).gcdB (Nat.card B : ℤ) = 1 := by
      have hg := Int.gcd_eq_gcd_ab (Nat.card A : ℤ) (Nat.card B : ℤ)
      have h1 : Int.gcd (Nat.card A : ℤ) (Nat.card B : ℤ) = 1 := by
        rw [Int.gcd_natCast_natCast]; exact hcop
      rw [h1, Nat.cast_one] at hg
      exact hg.symm
    have ha1_eq : (a₁, b₁) ^ ((Nat.card B : ℤ) * u) = (a₁, 1) := by
      refine Prod.ext ?_ ?_
      · change a₁ ^ ((Nat.card B : ℤ) * u) = a₁
        conv_rhs => rw [← zpow_one a₁, ← hbez1]
        rw [zpow_add, zpow_mul (a₁) (Nat.card A : ℤ), zpow_natCast a₁ (Nat.card A),
          pow_card_eq_one', one_zpow, mul_one]
      · change b₁ ^ ((Nat.card B : ℤ) * u) = 1
        rw [zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow]
    have hb2_eq : (a₂, b₂) ^ ((Nat.card A : ℤ) * v) = (1, b₂) := by
      refine Prod.ext ?_ ?_
      · change a₂ ^ ((Nat.card A : ℤ) * v) = 1
        rw [zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow]
      · change b₂ ^ ((Nat.card A : ℤ) * v) = b₂
        conv_rhs => rw [← zpow_one b₂, ← hbez2]
        rw [zpow_add, zpow_mul (b₂) (Nat.card B : ℤ), zpow_natCast b₂ (Nat.card B),
          pow_card_eq_one', one_zpow, mul_one]
    have hm1 : (a₁, 1) ∈ K := ha1_eq ▸ K.zpow_mem h₁ _
    have hm2 : (1, b₂) ∈ K := hb2_eq ▸ K.zpow_mem h₂ _
    simpa using K.mul_mem hm1 hm2

private lemma natCard_subgroups_prod_of_coprime {A B : Type*} [Group A] [Group B]
    (hcop : (Nat.card A).Coprime (Nat.card B)) :
    Nat.card (Subgroup (A × B)) = Nat.card (Subgroup A) * Nat.card (Subgroup B) := by
  rw [← Nat.card_prod]
  exact (Nat.card_congr (subgroupProdEquivOfCoprime hcop)).symm

private lemma mulEquiv_prod_of_normal_disjoint_sup_eq_top {G : Type*} [Group G]
    {N K : Subgroup G} [hN : N.Normal] [hK : K.Normal] (hdisj : Disjoint N K)
    (hsup : N ⊔ K = ⊤) : Nonempty ((N × K) ≃* G) := by
  have hcomm : ∀ (n : N) (k : K), (n : G) * k = k * n := fun n k ↦ by
    have hc : (n : G) * k * (n : G)⁻¹ * (k : G)⁻¹ ∈ N ⊓ K := by
      refine ⟨?_, ?_⟩
      · have h1 : (n : G) * k * (n : G)⁻¹ * (k : G)⁻¹ =
            (n : G) * ((k : G) * (n : G)⁻¹ * (k : G)⁻¹) := by group
        rw [h1]
        exact N.mul_mem n.2 (hN.conj_mem _ (N.inv_mem n.2) k.1)
      · exact K.mul_mem (hK.conj_mem _ k.2 n.1) (K.inv_mem k.2)
    have h1 : (n : G) * k * (n : G)⁻¹ * (k : G)⁻¹ = 1 :=
      Subgroup.mem_bot.mp (hdisj.eq_bot ▸ hc)
    exact commutatorElement_eq_one_iff_mul_comm.mp h1
  let φ : N × K →* G :=
    { toFun := fun p ↦ (p.1 : G) * p.2
      map_one' := by simp
      map_mul' := fun p q ↦ by
        change ((p.1 : G) * q.1) * ((p.2 : G) * q.2) =
          ((p.1 : G) * p.2) * ((q.1 : G) * q.2)
        calc ((p.1 : G) * q.1) * ((p.2 : G) * q.2)
            = (p.1 : G) * ((q.1 : G) * p.2) * q.2 := by group
          _ = (p.1 : G) * ((p.2 : G) * q.1) * q.2 := by rw [hcomm q.1 p.2]
          _ = ((p.1 : G) * p.2) * ((q.1 : G) * q.2) := by group }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨n, k⟩ hnk
    change (n : G) * k = 1 at hnk
    have hk_eq : (k : G) = (n : G)⁻¹ := eq_inv_of_mul_eq_one_right hnk
    have hmem : (k : G) ∈ N ⊓ K := ⟨hk_eq ▸ N.inv_mem n.2, k.2⟩
    have hk1 : (k : G) = 1 := Subgroup.mem_bot.mp (hdisj.eq_bot ▸ hmem)
    have hn1 : (n : G) = 1 := by simpa [hk1] using hnk
    exact Prod.ext (Subtype.ext hn1) (Subtype.ext hk1)
  have hφ_surj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hsup, sup_le_iff]
    refine ⟨fun n hn ↦ ⟨(⟨n, hn⟩, 1), by simp [φ]⟩, fun k hk ↦ ⟨(1, ⟨k, hk⟩), by simp [φ]⟩⟩
  exact ⟨MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩⟩

private lemma six_le_subgroups_of_isPGroup_not_comm {P : Type*} [Group P] [Finite P]
    {p : ℕ} (hp : p.Prime) (hP : IsPGroup p P) (hnc : ¬ IsMulCommutative P) :
    6 ≤ Nat.card (Subgroup P) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent P := hP.isNilpotent
  have hfinSub : Finite (Subgroup P) := Finite.of_injective (fun H : Subgroup P ↦ (H : Set P))
    SetLike.coe_injective
  by_cases hle1 : Nat.card {H : Subgroup P // Nat.card H = p} ≤ 1
  · rcases isCyclic_or_nonempty_mulEquiv_quaternion_of_natCard_order_prime_subgroups_le_one
      hp hP hle1 with hcyc | ⟨rfl, k, hk3, ⟨e⟩⟩
    · exact absurd IsCyclic.isMulCommutative hnc
    · rw [Nat.card_congr e.mapSubgroup.toEquiv, QuaternionGroup.card_subgroups_two_pow]
      have h4 : 4 ≤ 2 ^ (k - 2 + 1) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (k - 2 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  · push Not at hle1
    have hp1 := add_one_le_natCard_order_prime_of_one_lt hp hP hle1
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hP
    have hn3 : 3 ≤ n := by
      by_contra hlt3
      interval_cases n
      · rw [pow_zero] at hn
        have : Subsingleton P := Finite.card_le_one_iff_subsingleton.mp hn.le
        exact hnc inferInstance
      · rw [pow_one] at hn
        have : IsCyclic P := isCyclic_of_prime_card hn
        exact hnc IsCyclic.isMulCommutative
      · exact hnc (IsPGroup.isMulCommutative_of_card_eq_prime_sq hn)
    have hp2 : 2 ≤ p := hp.two_le
    obtain ⟨M, hM_card, _⟩ := Group.IsNilpotent.exists_normal_card_eq_of_dvd_card
      (G := P) (n := p ^ 2) (by rw [hn]; exact Nat.pow_dvd_pow p (by omega))
    let g : Fin 3 → Subgroup P | 0 => ⊥ | 1 => M | 2 => ⊤
    have hc0 : Nat.card (g 0) = 1 := Subgroup.card_bot
    have hc1 : Nat.card (g 1) = p ^ 2 := hM_card
    have hc2 : Nat.card (g 2) = p ^ n := Subgroup.card_top.trans hn
    have hp_lt_p2 : p < p ^ 2 := by nlinarith
    have hp2_lt_pn : p ^ 2 < p ^ n := (Nat.pow_lt_pow_iff_right hp.one_lt).mpr (by omega)
    have hg_card : ∀ i, Nat.card (g i) ≠ p := fun i ↦ by
      fin_cases i
      · rw [hc0]; exact hp.ne_one.symm
      · rw [hc1]; omega
      · rw [hc2]; omega
    have hg_inj : Function.Injective g := fun i₁ i₂ heq ↦ by
      have hc := congrArg (fun K : Subgroup P ↦ Nat.card K) heq
      fin_cases i₁ <;> fin_cases i₂ <;> try rfl
      all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hc0, hc1, hc2] at hc; omega
    let f : {H : Subgroup P // Nat.card H = p} ⊕ Fin 3 → Subgroup P := Sum.elim Subtype.val g
    have hf : Function.Injective f := by
      rintro (⟨H₁, h₁⟩ | i₁) (⟨H₂, h₂⟩ | i₂) heq
      · exact congrArg Sum.inl (Subtype.ext heq)
      · exact absurd ((congrArg (fun K : Subgroup P ↦ Nat.card K) heq.symm).trans h₁)
          (hg_card i₂)
      · exact absurd ((congrArg (fun K : Subgroup P ↦ Nat.card K) heq).trans h₂) (hg_card i₁)
      · exact congrArg Sum.inr (hg_inj heq)
    have hle_sum := Nat.card_le_card_of_injective f hf
    rw [Nat.card_sum, Nat.card_fin] at hle_sum
    omega

/-- Every finite nonabelian nilpotent group $G$ with $\delta_{\mathcal{CD}}(G) < 7$ is a $p$-group
for some prime $p$. -/
theorem exists_isPGroup_of_isNilpotent_deltaCD_lt_seven {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] (hnc : ¬ IsMulCommutative G) (hδ : deltaCD G < 7) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p G := by
  have hex_nc : ∃ p : ℕ, p.Prime ∧ ∃ P : Sylow p G, ¬ IsMulCommutative P := by
    by_contra hall
    push Not at hall
    have : ∀ (p : (Nat.card G).primeFactors) (P : Sylow p G),
        IsMulCommutative (P : Subgroup G) :=
      fun p P ↦ hall p.1 (Nat.prime_of_mem_primeFactors p.2) P
    let e := Sylow.directProductOfNormal (G := G) fun {p hp P} ↦ inferInstance
    exact hnc ⟨⟨fun x y ↦ e.symm.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩
  obtain ⟨p, hp, P, hPnc⟩ := hex_nc
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, ?_⟩
  by_contra hnotP
  have hidx_ne1 : (P : Subgroup G).index ≠ 1 := fun h1 ↦ by
    have htop : (P : Subgroup G) = ⊤ := Subgroup.index_eq_one.mp h1
    exact hnotP (P.isPGroup.of_equiv ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv))
  obtain ⟨q, hq, hq_dvd_idx⟩ := (P : Subgroup G).index.exists_prime_and_dvd hidx_ne1
  have hpq : p ≠ q := fun heq ↦ P.not_dvd_index (heq ▸ hq_dvd_idx)
  let N : Subgroup G :=
    Finset.sup ((Nat.card G).primeFactors.erase p) fun r ↦
      (Classical.arbitrary (Sylow r G) : Subgroup G)
  have hP_norm : (P : Subgroup G).Normal := inferInstance
  have hsup_norm : ∀ s : Finset ℕ, s ⊆ (Nat.card G).primeFactors.erase p →
      (s.sup fun r ↦ (Classical.arbitrary (Sylow r G) : Subgroup G)).Normal := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => rw [Finset.sup_empty]; exact Subgroup.normal_bot
    | cons r s' hr' ih =>
      rw [Finset.sup_cons]
      have hr_mem : r ∈ (Nat.card G).primeFactors.erase p := hs (Finset.mem_cons_self r s')
      have : Fact r.Prime := ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr_mem)⟩
      have : (Classical.arbitrary (Sylow r G) : Subgroup G).Normal := inferInstance
      have : (s'.sup fun t ↦ (Classical.arbitrary (Sylow t G) : Subgroup G)).Normal :=
        ih (fun x hx ↦ hs (Finset.mem_cons_of_mem hx))
      exact Subgroup.sup_normal _ _
  have hN_norm : N.Normal := hsup_norm _ fun _ h ↦ h
  have hN_cop : (Nat.card P).Coprime (Nat.card N) := by
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp P.isPGroup
    rw [ha]
    refine Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr fun hpN ↦ ?_)
    have hN_dvd : ∀ s : Finset ℕ, s ⊆ (Nat.card G).primeFactors.erase p →
        ¬ p ∣ Nat.card ↥(s.sup fun r ↦ (Classical.arbitrary (Sylow r G) : Subgroup G)) := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty => rw [Finset.sup_empty, Subgroup.card_bot]; exact hp.not_dvd_one
      | cons r s' hr' ih =>
        rw [Finset.sup_cons]
        have hr_mem : r ∈ (Nat.card G).primeFactors.erase p := hs (Finset.mem_cons_self r s')
        have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr_mem)
        have hr_ne : r ≠ p := (Finset.mem_erase.mp hr_mem).1
        have : Fact r.Prime := ⟨hr_prime⟩
        let Qr := Classical.arbitrary (Sylow r G)
        have : (Qr : Subgroup G).Normal := inferInstance
        let Ks := s'.sup fun t ↦ (Classical.arbitrary (Sylow t G) : Subgroup G)
        have hKs_norm : Ks.Normal := hsup_norm s' (fun x hx ↦ hs (Finset.mem_cons_of_mem hx))
        have hperm : ((Qr : Subgroup G) : Set G) * (Ks : Set G) =
            (((Qr : Subgroup G) ⊔ Ks : Subgroup G) : Set G) :=
          (Subgroup.coe_mul_of_left_le_normalizer_right (Qr : Subgroup G) Ks
            (le_top.trans_eq (Subgroup.normalizer_eq_top_iff.mpr hKs_norm).symm)).symm
        have hprod := (Subgroup.card_mul_card_eq_card_sup_mul_card_inf_iff
          (Qr : Subgroup G) Ks).mpr hperm
        intro hpdvd
        have hpdvd_mul : p ∣ Nat.card Qr * Nat.card Ks :=
          hpdvd.trans (Dvd.intro _ hprod.symm)
        rcases hp.dvd_mul.mp hpdvd_mul with hpQr | hpKs
        · obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp Qr.isPGroup
          exact hr_ne.symm (Nat.prime_eq_prime_of_dvd_pow hp hr_prime (hb ▸ hpQr))
        · exact ih (fun x hx ↦ hs (Finset.mem_cons_of_mem hx)) hpKs
    exact hN_dvd _ (fun _ h ↦ h) hpN
  have hdisj : Disjoint (P : Subgroup G) N := Subgroup.disjoint_of_coprime_natCard hN_cop
  have hsup : (P : Subgroup G) ⊔ N = ⊤ := by
    refine Subgroup.eq_top_of_card_eq _ (Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card _) ?_)
    rw [← Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne', Finsupp.le_def]
    intro r
    by_cases hrG : r ∣ Nat.card G
    · by_cases hr_prime : r.Prime
      · have hr_pf : r ∈ (Nat.card G).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hr_prime, hrG, Nat.card_pos.ne'⟩
        by_cases hrp : r = p
        · subst hrp
          have hPr_dvd : Nat.card P ∣ Nat.card ↥((P : Subgroup G) ⊔ N) :=
            Subgroup.card_dvd_of_le le_sup_left
          rw [P.card_eq_multiplicity] at hPr_dvd
          exact (hr_prime.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hPr_dvd
        · have hr_er : r ∈ (Nat.card G).primeFactors.erase p := Finset.mem_erase.mpr ⟨hrp, hr_pf⟩
          have : Fact r.Prime := ⟨hr_prime⟩
          let Qr := Classical.arbitrary (Sylow r G)
          have hQr_le : (Qr : Subgroup G) ≤ (P : Subgroup G) ⊔ N :=
            (Finset.le_sup (f := fun t ↦ (Classical.arbitrary (Sylow t G) : Subgroup G))
              hr_er).trans le_sup_right
          have hQr_dvd : Nat.card Qr ∣ Nat.card ↥((P : Subgroup G) ⊔ N) :=
            Subgroup.card_dvd_of_le hQr_le
          rw [Qr.card_eq_multiplicity] at hQr_dvd
          exact (hr_prime.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hQr_dvd
      · rw [Nat.factorization_eq_zero_of_not_prime _ hr_prime]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_dvd hrG]; exact Nat.zero_le _
  obtain ⟨e⟩ := mulEquiv_prod_of_normal_disjoint_sup_eq_top hdisj hsup
  have hN_nt : Nontrivial N := by
    have hq_dvd_G : q ∣ Nat.card G :=
      (P : Subgroup G).card_mul_index ▸ dvd_mul_of_dvd_right hq_dvd_idx _
    have hq_er : q ∈ (Nat.card G).primeFactors.erase p :=
      Finset.mem_erase.mpr ⟨hpq.symm, Nat.mem_primeFactors.mpr ⟨hq, hq_dvd_G, Nat.card_pos.ne'⟩⟩
    have : Fact q.Prime := ⟨hq⟩
    let Qq := Classical.arbitrary (Sylow q G)
    have hQq_le : (Qq : Subgroup G) ≤ N :=
      Finset.le_sup (f := fun t ↦ (Classical.arbitrary (Sylow t G) : Subgroup G)) hq_er
    have hle_fac : 1 ≤ (Nat.card G).factorization q :=
      (hq.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp (by rwa [pow_one])
    have hq_dvd_N : q ∣ Nat.card N :=
      (Qq.card_eq_multiplicity ▸ dvd_pow_self q (by omega)).trans (Subgroup.card_dvd_of_le hQq_le)
    exact Finite.one_lt_card_iff_nontrivial.mp
      (lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd Nat.card_pos hq_dvd_N))
  have hsubN : 2 ≤ Nat.card (Subgroup N) := by
    let f : Bool → Subgroup N := fun b ↦ if b then ⊥ else ⊤
    have hf : Function.Injective f := by
      rintro (_ | _) (_ | _) h
      · rfl
      · exact absurd h.symm bot_ne_top
      · exact absurd h bot_ne_top
      · rfl
    have : Finite (Subgroup N) := Finite.of_injective (fun H : Subgroup N ↦ (H : Set N))
      SetLike.coe_injective
    simpa using Nat.card_le_card_of_injective f hf
  have hsubP : 6 ≤ Nat.card (Subgroup P) :=
    six_le_subgroups_of_isPGroup_not_comm hp P.isPGroup hPnc
  have hCD_P : Nat.card (ChermakDelgado P) + 1 ≤ Nat.card (Subgroup P) := by
    have : Nontrivial P := by
      by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub; exact hPnc inferInstance
    have hposP : 1 ≤ deltaCD P := (deltaCD_pos_iff P).mpr
      ⟨⊥, not_isChermakDelgado_bot_of_isPGroup hp P.isPGroup⟩
    linarith [deltaCD_add_natCard_chermakDelgado P]
  have hCD_N : Nat.card (ChermakDelgado N) + 1 ≤ Nat.card (Subgroup N) := by
    obtain ⟨r, hr, hr_dvd⟩ := (Nat.card N).exists_prime_and_dvd (Finite.one_lt_card.ne')
    have : Group.IsNilpotent N := Subgroup.isNilpotent N
    have hposN : 1 ≤ deltaCD N := (deltaCD_pos_iff N).mpr ⟨⊥, fun hbot ↦ by
      have hdvd1 := prime_dvd_natCard_of_isNilpotent_isChermakDelgado hr hr_dvd hbot
      rw [Subgroup.card_bot] at hdvd1
      exact hr.not_dvd_one hdvd1⟩
    linarith [deltaCD_add_natCard_chermakDelgado N]
  have hCD_prod : Nat.card (ChermakDelgado (P × N)) =
      Nat.card (ChermakDelgado P) * Nat.card (ChermakDelgado N) := by
    rw [Nat.card_congr (ChermakDelgado.prodOrderIso P N).toEquiv, Nat.card_prod]
  have hpart_prod := deltaCD_add_natCard_chermakDelgado (P × N)
  rw [deltaCD_congr e, hCD_prod, natCard_subgroups_prod_of_coprime hN_cop] at hpart_prod
  nlinarith

/-- Every finite nonabelian nilpotent group $G$ with $\delta_{\mathcal{CD}}(G) < 6$ is either a
$2$-group or a $3$-group. -/
theorem isPGroup_two_or_three_of_isNilpotent_deltaCD_lt_six {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] (hnc : ¬ IsMulCommutative G) (hδ : deltaCD G < 6) :
    IsPGroup 2 G ∨ IsPGroup 3 G := by
  obtain ⟨p, hp, hP⟩ := exists_isPGroup_of_isNilpotent_deltaCD_lt_seven hnc (by omega)
  by_cases hp2 : p = 2
  · subst hp2; exact Or.inl hP
  · by_cases hp3 : p = 3
    · subst hp3; exact Or.inr hP
    · exfalso
      have hp5 : 5 ≤ p := by
        have h2 := hp.two_le
        rcases eq_or_ne p 4 with rfl | hp4
        · exact absurd hp (by decide)
        · omega
      have hgt1 : 1 < Nat.card {H : Subgroup G // Nat.card H = p} := by
        by_contra hle1
        push Not at hle1
        rcases isCyclic_or_nonempty_mulEquiv_quaternion_of_natCard_order_prime_subgroups_le_one
            hp hP hle1 with hcyc | ⟨rfl, -⟩
        · exact hnc IsCyclic.isMulCommutative
        · exact hp2 rfl
      have hp1 := add_one_le_natCard_order_prime_of_one_lt hp hP hgt1
      have hle_prime : Nat.card {H : Subgroup G // Nat.card H = p} ≤
          Nat.card {H : Subgroup G // (Nat.card H).Prime} := by
        have : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G ↦ (H : Set G))
          SetLike.coe_injective
        exact Nat.card_le_card_of_injective
          (fun H : {H : Subgroup G // Nat.card H = p} ↦
            (⟨H.1, by rw [H.2]; exact hp⟩ : {H : Subgroup G // (Nat.card H).Prime}))
          (fun H₁ H₂ h ↦ Subtype.ext (Subtype.mk.inj h))
      have hle_δ := natCard_prime_order_le_deltaCD G
      omega

/-- For every odd prime $p$, the nonabelian nilpotent group $Q_8 \times C_p$ satisfies
$\delta_{\mathcal{CD}}(Q_8 \times C_p) = 7$, showing the threshold $\delta_{\mathcal{CD}}(G) < 7$
in the prime-power reduction is sharp. -/
theorem deltaCD_quaternionGroup_two_prod_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    deltaCD (QuaternionGroup 2 × Multiplicative (ZMod p)) = 7 := by
  have hp : p.Prime := Fact.out
  have hcop : (Nat.card (QuaternionGroup 2)).Coprime (Nat.card (Multiplicative (ZMod p))) := by
    rw [QuaternionGroup.nat_card, show 4 * 2 = 2 ^ 3 by decide,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hndvd : ¬ p ∣ 2 := fun hdvd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
    exact (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_left 3
  have hsub : Nat.card (Subgroup (QuaternionGroup 2 × Multiplicative (ZMod p))) = 12 := by
    rw [natCard_subgroups_prod_of_coprime hcop,
      show Nat.card (Subgroup (QuaternionGroup 2)) = 6 by
        simpa using QuaternionGroup.card_subgroups_two_pow 1,
      Subgroup.natCard_subgroup_eq_two_of_prime_card
        (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; exact hp)]
  have hCD : Nat.card (ChermakDelgado (QuaternionGroup 2 × Multiplicative (ZMod p))) = 5 := by
    rw [Nat.card_congr (ChermakDelgado.prodOrderIso _ _).toEquiv, Nat.card_prod,
      natCard_quaternionGroup_two]
    have huniq : Unique (ChermakDelgado (Multiplicative (ZMod p))) :=
      { default := ⟨⊤, Subgroup.isChermakDelgado_iff_eq_top_of_isMulCommutative.mpr rfl⟩
        uniq := fun H ↦ ChermakDelgado.ext
          (Subgroup.isChermakDelgado_iff_eq_top_of_isMulCommutative.mp H.isChermakDelgado) }
    rw [Nat.card_unique, mul_one]
  have hpart := deltaCD_add_natCard_chermakDelgado
    (QuaternionGroup 2 × Multiplicative (ZMod p))
  rw [hsub, hCD] at hpart
  omega

private lemma maxChermakDelgadoMeasure_of_card_prime_cube_center_prime {G : Type*} [Group G]
    [Finite G] {p : ℕ} (hp : p.Prime) (hG_card : Nat.card G = p ^ 3)
    (hZ_card : Nat.card ↥(Subgroup.center G) = p) :
    Group.maxChermakDelgadoMeasure G = p ^ 4 := by
  have htop_meas : (⊤ : Subgroup G).chermakDelgadoMeasure = p ^ 4 := by
    rw [Subgroup.chermakDelgadoMeasure_top, hG_card, hZ_card, ← pow_succ]
  refine le_antisymm ?_ (htop_meas ▸ Group.chermakDelgadoMeasure_le_max ⊤)
  obtain ⟨H, hH⟩ := Group.exists_chermakDelgadoMeasure_eq_max G
  rw [← hH]
  have hdvdH : Nat.card H ∣ p ^ 3 := hG_card ▸ H.card_subgroup_dvd_card
  have hdvdC : Nat.card ↥(Subgroup.centralizer (H : Set G)) ∣ p ^ 3 :=
    hG_card ▸ (Subgroup.centralizer (H : Set G)).card_subgroup_dvd_card
  obtain ⟨a, ha_le, ha⟩ := (Nat.dvd_prime_pow hp).mp hdvdH
  obtain ⟨b, hb_le, hb⟩ := (Nat.dvd_prime_pow hp).mp hdvdC
  rw [Subgroup.chermakDelgadoMeasure_def, ha, hb, ← pow_add]
  refine Nat.pow_le_pow_right hp.pos ?_
  by_contra hgt
  by_cases ha3 : a = 3
  · have hH_top : H = ⊤ := H.card_eq_iff_eq_top.mp (ha.trans (ha3 ▸ hG_card.symm))
    have hC_eq : Subgroup.centralizer (H : Set G) = Subgroup.center G := by
      rw [hH_top, Subgroup.coe_top, Subgroup.centralizer_univ]
    rw [hC_eq, hZ_card] at hb
    have hb1 : b = 1 := (Nat.pow_right_injective hp.two_le) (hb.symm.trans (pow_one p).symm)
    omega
  · by_cases hb3 : b = 3
    · have hC_top : Subgroup.centralizer (H : Set G) = ⊤ :=
        (Subgroup.centralizer (H : Set G)).card_eq_iff_eq_top.mp
          (hb.trans (hb3 ▸ hG_card.symm))
      have hH_le_Z : H ≤ Subgroup.center G := Subgroup.centralizer_eq_top_iff_subset.mp hC_top
      have hdvdZ : Nat.card H ∣ Nat.card ↥(Subgroup.center G) := Subgroup.card_dvd_of_le hH_le_Z
      rw [ha, hZ_card] at hdvdZ
      have ha1 : a ≤ 1 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (by simpa using hdvdZ)
      omega
    · omega

private lemma not_isChermakDelgado_of_card_prime_cube_center_prime {G : Type*} [Group G]
    [Finite G] {p : ℕ} (hp : p.Prime) (hG_card : Nat.card G = p ^ 3)
    (hZ_card : Nat.card ↥(Subgroup.center G) = p) (H : Subgroup G) :
    ¬ H.IsChermakDelgado ↔ H = ⊥ ∨ (Nat.card H = p ∧ H ≠ Subgroup.center G) := by
  have : Fact p.Prime := ⟨hp⟩
  have hmax := maxChermakDelgadoMeasure_of_card_prime_cube_center_prime hp hG_card hZ_card
  have hdvdH : Nat.card H ∣ p ^ 3 := hG_card ▸ H.card_subgroup_dvd_card
  obtain ⟨a, ha_le, ha⟩ := (Nat.dvd_prime_pow hp).mp hdvdH
  rw [Subgroup.isChermakDelgado_iff, hmax]
  interval_cases a
  · rw [pow_zero] at ha
    have hH_bot : H = ⊥ := Subgroup.eq_bot_of_card_eq H ha
    subst hH_bot
    rw [Subgroup.chermakDelgadoMeasure_bot, hG_card]
    have hne_pow : p ^ 3 ≠ p ^ 4 := fun h ↦ by
      have := (Nat.pow_right_injective hp.two_le) h; omega
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hne_pow⟩
  · rw [pow_one] at ha
    have hne_bot : H ≠ ⊥ := fun hbot ↦ hp.ne_one (ha.symm.trans (hbot ▸ Subgroup.card_bot))
    have hCD_iff : H.chermakDelgadoMeasure = p ^ 4 ↔ H = Subgroup.center G := by
      rw [Subgroup.chermakDelgadoMeasure_def, ha, show p ^ 4 = p * p ^ 3 by rw [pow_succ'],
        Nat.mul_right_inj hp.ne_zero, ← hG_card, Subgroup.card_eq_iff_eq_top,
        Subgroup.centralizer_eq_top_iff_subset, SetLike.coe_subset_coe]
      exact ⟨fun hle ↦ Subgroup.eq_of_le_of_card_ge hle (by rw [ha, hZ_card]), fun heq ↦ heq.le⟩
    rw [hCD_iff]
    exact ⟨fun hneZ ↦ Or.inr ⟨ha, hneZ⟩, fun h ↦ h.elim (fun hb ↦ absurd hb hne_bot) And.right⟩
  · have hcommH : IsMulCommutative H := IsPGroup.isMulCommutative_of_card_eq_prime_sq ha
    have hC_ge : p ^ 2 ≤ Nat.card ↥(Subgroup.centralizer (H : Set G)) :=
      ha ▸ Subgroup.card_le_of_le (Subgroup.le_centralizer H)
    have hm_ge : p ^ 4 ≤ H.chermakDelgadoMeasure := by
      rw [Subgroup.chermakDelgadoMeasure_def, ha, show p ^ 4 = p ^ 2 * p ^ 2 by ring]
      exact Nat.mul_le_mul_left (p ^ 2) hC_ge
    have hm_eq : H.chermakDelgadoMeasure = p ^ 4 :=
      le_antisymm (hmax ▸ Group.chermakDelgadoMeasure_le_max H) hm_ge
    refine ⟨fun hne ↦ absurd hm_eq hne, ?_⟩
    rintro (rfl | ⟨hc, -⟩)
    · rw [Subgroup.card_bot] at ha
      have : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
      omega
    · have : 2 = 1 :=
        (Nat.pow_right_injective hp.two_le) (ha.symm.trans (hc.trans (pow_one p).symm))
      omega
  · have hH_top : H = ⊤ := H.card_eq_iff_eq_top.mp (ha.trans hG_card.symm)
    subst hH_top
    rw [Subgroup.chermakDelgadoMeasure_top, hG_card, hZ_card, ← pow_succ]
    refine ⟨fun hne ↦ absurd rfl hne, ?_⟩
    rintro (hbot | ⟨hc, -⟩)
    · have h1 := Subgroup.card_top (G := G)
      rw [hbot, Subgroup.card_bot, hG_card] at h1
      have : 1 < p ^ 3 := one_lt_pow₀ hp.one_lt (by decide)
      omega
    · rw [Subgroup.card_top, hG_card] at hc
      have : 3 = 1 := (Nat.pow_right_injective hp.two_le) (hc.trans (pow_one p).symm)
      omega

private lemma natCard_ne_one {X : Type*} [Group X] [Finite X] :
    Nat.card {x : X // x ≠ 1} = Nat.card X - 1 := by
  classical
  let eOpt : Option {x : X // x ≠ 1} ≃ X :=
    { toFun | none => 1 | some x => x.1
      invFun := fun x ↦ if h : x = 1 then none else some ⟨x, h⟩
      left_inv := fun | none => by simp | some ⟨x, hx⟩ => by simp [hx]
      right_inv := fun x ↦ by by_cases h : x = 1 <;> simp [h] }
  have h := Nat.card_congr eOpt
  rw [Nat.card_congr (Equiv.optionEquivSumPUnit.{0} _), Nat.card_sum,
    @Nat.card_unique PUnit.{1} _] at h
  omega

private lemma natCard_order_prime_of_card_prime_sq {E : Type*} [Group E] {p : ℕ} (hp : p.Prime)
    (hE_card : Nat.card E = p ^ 2) (hncyc : ¬ IsCyclic E) :
    Nat.card {H : Subgroup E // Nat.card H = p} = p + 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Finite E := Nat.finite_of_card_ne_zero (hE_card ▸ pow_ne_zero 2 hp.ne_zero)
  have hgt1 : 1 < Nat.card {H : Subgroup E // Nat.card H = p} := by
    by_contra hle1
    push Not at hle1
    have hE_p : IsPGroup p E := IsPGroup.of_card hE_card
    rcases isCyclic_or_nonempty_mulEquiv_quaternion_of_natCard_order_prime_subgroups_le_one
        hp hE_p hle1 with hcyc | ⟨rfl, k, hk3, ⟨e⟩⟩
    · exact hncyc hcyc
    · have hc := (Nat.card_congr e.toEquiv).symm.trans hE_card
      rw [QuaternionGroup.nat_card_two_pow, show k - 2 + 2 = k by omega] at hc
      have hk2 : k = 2 := (Nat.pow_right_injective (by decide : 2 ≤ 2)) hc
      omega
  have hge := add_one_le_natCard_order_prime_of_one_lt hp (IsPGroup.of_card hE_card) hgt1
  let instFinSubE : Finite (Subgroup E) := Finite.of_injective (fun H : Subgroup E ↦ (H : Set E))
    SetLike.coe_injective
  let _ : Fintype {H : Subgroup E // Nat.card H = p} :=
    @Fintype.ofFinite _ (@Subtype.finite _ instFinSubE _)
  have hdisj_union : Nat.card {H : Subgroup E // Nat.card H = p} * (p - 1) ≤ p ^ 2 - 1 := by
    let fElem : (Σ H : {H : Subgroup E // Nat.card H = p}, {x : E // x ∈ H.1 ∧ x ≠ 1}) →
        {x : E // x ≠ 1} :=
      fun ⟨_, ⟨x, _, hx1⟩⟩ ↦ ⟨x, hx1⟩
    have hfElem_inj : Function.Injective fElem := by
      rintro ⟨⟨H₁, h₁⟩, ⟨x₁, hx₁, hx₁_ne⟩⟩ ⟨⟨H₂, h₂⟩, ⟨x₂, hx₂, hx₂_ne⟩⟩ heq
      have hx_eq : x₁ = x₂ := congrArg Subtype.val heq
      subst hx_eq
      have hH_eq : (⟨H₁, h₁⟩ : {H : Subgroup E // Nat.card H = p}) = ⟨H₂, h₂⟩ := by
        apply Subtype.ext
        have hz_le1 : Subgroup.zpowers x₁ ≤ H₁ := Subgroup.zpowers_le.mpr hx₁
        have hz_le2 : Subgroup.zpowers x₁ ≤ H₂ := Subgroup.zpowers_le.mpr hx₂
        have hx_pow : x₁ ^ p = 1 := by
          have hsub_pow : (⟨x₁, hx₁⟩ : H₁) ^ p = 1 := h₁ ▸ pow_card_eq_one'
          exact congrArg Subtype.val hsub_pow
        have hord1 : orderOf x₁ = p := orderOf_eq_prime hx_pow hx₁_ne
        have hcard_z : Nat.card (Subgroup.zpowers x₁) = p := by rw [Nat.card_zpowers, hord1]
        exact (Subgroup.eq_of_le_of_card_ge hz_le1 (by rw [hcard_z, h₁])).symm.trans
          (Subgroup.eq_of_le_of_card_ge hz_le2 (by rw [hcard_z, h₂]))
      cases hH_eq
      rfl
    have hle_card := Nat.card_le_card_of_injective fElem hfElem_inj
    have hcard_rhs : Nat.card {x : E // x ≠ 1} = p ^ 2 - 1 := by
      rw [natCard_ne_one, hE_card]
    have hcard_fiber : ∀ H : {H : Subgroup E // Nat.card H = p},
        Nat.card {x : E // x ∈ H.1 ∧ x ≠ 1} = p - 1 := fun H ↦ by
      let eFib : {y : H.1 // y ≠ 1} ≃ {x : E // x ∈ H.1 ∧ x ≠ 1} :=
        { toFun := fun ⟨y, hy⟩ ↦ ⟨y.1, y.2, fun h ↦ hy (Subtype.ext h)⟩
          invFun := fun ⟨x, hx, hx1⟩ ↦ ⟨⟨x, hx⟩, fun h ↦ hx1 (congrArg Subtype.val h)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Nat.card_congr eFib, natCard_ne_one, H.2]
    rw [Nat.card_sigma, Finset.sum_congr rfl fun H _ ↦ hcard_fiber H, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, hcard_rhs] at hle_card
    exact hle_card
  have hp_sub_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hprod_eq : (p + 1) * (p - 1) = p ^ 2 - 1 := by
    have := hp.two_le
    zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]
    ring
  rw [← hprod_eq] at hdisj_union
  have hle_p1 : Nat.card {H : Subgroup E // Nat.card H = p} ≤ p + 1 :=
    Nat.le_of_mul_le_mul_right hdisj_union hp_sub_pos
  omega

/-- For every odd prime $p$, the extraspecial group `ModularMaximalCyclicGroup p 0` of order $p^3$
and exponent $p^2$ satisfies $\delta_{\mathcal{CD}}(\mathrm{Mod}_{p, 0}) = p + 1$ (giving
$\delta_{\mathcal{CD}}(\mathrm{Mod}_{5, 0}) = 6$ at $p = 5$ and
$\delta_{\mathcal{CD}}(\mathrm{Mod}_{3, 0}) = 4$ at $p = 3$). -/
theorem modular_deltaCD_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    deltaCD (ModularMaximalCyclicGroup p 0) = p + 1 := by
  classical
  have hp : p.Prime := Fact.out
  let G := ModularMaximalCyclicGroup p 0
  have hG_card : Nat.card G = p ^ 3 := ModularMaximalCyclicGroup.nat_card p 0
  have hZ_card : Nat.card ↥(Subgroup.center G) = p := by
    simpa using ModularMaximalCyclicGroup.natCard_center hp 0
  have hnot_CD_iff :=
    not_isChermakDelgado_of_card_prime_cube_center_prime hp hG_card hZ_card
  let S : Subgroup G :=
    Subgroup.zpowers (SplitMetacyclicGroup.s _ _
      (ModularMaximalCyclicGroup.scaleUnit p 0) (ModularMaximalCyclicGroup.scaleUnit_pow p 0))
  let E : Subgroup G := Subgroup.center G ⊔ S
  have hS_card : Nat.card S = p := by
    rw [Nat.card_zpowers]
    refine orderOf_eq_prime ?_ ?_
    · rw [SplitMetacyclicGroup.s_def, ← map_pow]
      have h0 : (Multiplicative.ofAdd (1 : ZMod p)) ^ p = 1 := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_ofAdd, nsmul_one, ZMod.natCast_self]
        rfl
      rw [h0, map_one]
    · intro h1
      have hr := congrArg SemidirectProduct.right h1
      simp only [SplitMetacyclicGroup.right_s, SemidirectProduct.one_right] at hr
      exact one_ne_zero (Multiplicative.ofAdd.injective hr)
  have hZS_disj : Subgroup.center G ⊓ S = ⊥ := by
    rw [eq_bot_iff]
    intro g ⟨hgZ, hgS⟩
    have hgZ' : g ∈ Subgroup.center (ModularMaximalCyclicGroup p 0) := hgZ
    rw [ModularMaximalCyclicGroup.center_eq_zpowers hp 0] at hgZ'
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hgZ'
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hgS
    have hl := congrArg SemidirectProduct.left hn
    rw [SplitMetacyclicGroup.s_def, ← map_zpow] at hl
    simp only [SemidirectProduct.left_inr] at hl
    have h1 : (SemidirectProduct.inl (Multiplicative.ofAdd (p : ZMod (p ^ 2))) : G) ^ m = 1 :=
      SemidirectProduct.ext hl.symm (by rw [← map_zpow]; rfl)
    rw [h1]
    exact Subgroup.one_mem ⊥
  have hE_card : Nat.card E = p ^ 2 := by
    have hperm : ((Subgroup.center G : Subgroup G) : Set G) * (S : Set G) =
        ((Subgroup.center G ⊔ S : Subgroup G) : Set G) :=
      (Subgroup.coe_mul_of_left_le_normalizer_right (Subgroup.center G) S
        (Subgroup.center_le_normalizer (S : Set G))).symm
    have hmul := (Subgroup.card_mul_card_eq_card_sup_mul_card_inf_iff (Subgroup.center G) S).mpr
      hperm
    rw [hZS_disj, Subgroup.card_bot, mul_one, hZ_card, hS_card, ← sq] at hmul
    exact hmul.symm
  have hE_mem : ∀ g : G, g ^ p = 1 → g ∈ E := fun g hgp ↦ by
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    rw [ModularMaximalCyclicGroup.pow_of_odd (hp.odd_of_ne_two hp2)] at hgp
    have hl := congrArg (fun w : G ↦ Multiplicative.toAdd w.left) hgp
    simp only [SemidirectProduct.left_inl, SemidirectProduct.one_left, toAdd_ofAdd,
      toAdd_one] at hl
    have hdvd_p2 : p * p ∣ p * (Multiplicative.toAdd g.left).val := by
      rw [← sq, ← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact hl
    have hp_dvd : p ∣ (Multiplicative.toAdd g.left).val :=
      (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd_p2
    obtain ⟨q, hq⟩ := hp_dvd
    have hg_split : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right :=
      (SemidirectProduct.inl_left_mul_inr_right g).symm
    rw [hg_split]
    have h1_in : SemidirectProduct.inl g.left ∈ Subgroup.center G := by
      change SemidirectProduct.inl g.left ∈ Subgroup.center (ModularMaximalCyclicGroup p 0)
      rw [ModularMaximalCyclicGroup.center_eq_zpowers hp 0,
        SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]
      refine ⟨(q : ZMod (p ^ 2)), SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) rfl⟩
      simp only [SemidirectProduct.left_inl, toAdd_ofAdd]
      rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd g.left), hq, Nat.cast_mul]
    have h2_in : SemidirectProduct.inr g.right ∈ S := by
      refine Subgroup.mem_zpowers_iff.mpr ⟨(Multiplicative.toAdd g.right).val, ?_⟩
      rw [SplitMetacyclicGroup.s_def, ← map_zpow, zpow_natCast, ← ofAdd_nsmul, nsmul_one,
        ZMod.natCast_zmod_val, ofAdd_toAdd]
    exact E.mul_mem ((le_sup_left : Subgroup.center G ≤ E) h1_in) ((le_sup_right : S ≤ E) h2_in)
  have hE_ncyc : ¬ IsCyclic E := fun hcyc ↦ by
    obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := E)
    have hZ_pow : ∀ z ∈ Subgroup.center G, z ^ p = 1 := by
      intro z hz
      have hz' : z ∈ Subgroup.center (ModularMaximalCyclicGroup p 0) := hz
      rw [ModularMaximalCyclicGroup.center_eq_zpowers hp 0] at hz'
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz'
      rw [← zpow_natCast, ← zpow_mul, mul_comm m (p : ℤ), zpow_mul, zpow_natCast,
        ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, ← Nat.cast_mul, ← sq, ZMod.natCast_self,
        ofAdd_zero, map_one, one_zpow]
    have hS_pow : ∀ y ∈ S, y ^ p = 1 := fun y hy ↦ by
      have hsub : (⟨y, hy⟩ : S) ^ Nat.card S = 1 := pow_card_eq_one'
      rw [hS_card] at hsub
      exact congrArg Subtype.val hsub
    have hE_exp : (x : G) ^ p = 1 := by
      have hperm : ((Subgroup.center G ⊔ S : Subgroup G) : Set G) =
          ((Subgroup.center G : Subgroup G) : Set G) * (S : Set G) :=
        Subgroup.coe_mul_of_left_le_normalizer_right (Subgroup.center G) S
          (Subgroup.center_le_normalizer (S : Set G))
      have hx_mem : (x : G) ∈ ((Subgroup.center G ⊔ S : Subgroup G) : Set G) := x.2
      rw [hperm] at hx_mem
      rcases Set.mem_mul.mp hx_mem with ⟨z, hz, y, hy, hzy⟩
      have hcomm : Commute z y := (Subgroup.mem_center_iff.mp hz y).symm
      rw [← hzy, hcomm.mul_pow, hZ_pow z hz, hS_pow y hy, one_mul]
    have hx_pow : x ^ p = 1 := Subtype.ext hE_exp
    have hdvd := orderOf_dvd_of_pow_eq_one hx_pow
    rw [hx, hE_card, sq] at hdvd
    have := hp.two_le
    have hle_p : p * p ≤ p := Nat.le_of_dvd hp.pos hdvd
    nlinarith
  have hle_E : ∀ H : Subgroup G, Nat.card H = p → H ≤ E := fun H hHp x hx ↦ hE_mem x <| by
    have hpow : (⟨x, hx⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
    rw [hHp] at hpow; exact congrArg Subtype.val hpow
  have hbij_ord : {H : Subgroup E // Nat.card H = p} ≃ {H : Subgroup G // Nat.card H = p} :=
    { toFun := fun H ↦ ⟨H.1.map E.subtype, by rw [Subgroup.card_subtype, H.2]⟩
      invFun := fun H ↦ ⟨H.1.subgroupOf E, by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hle_E H.1 H.2)).toEquiv, H.2]⟩
      left_inv := fun H ↦ Subtype.ext
        (Subgroup.comap_map_eq_self_of_injective E.subtype_injective _)
      right_inv := fun H ↦ Subtype.ext (Subgroup.map_subgroupOf_eq_of_le (hle_E H.1 H.2)) }
  let e_delta : {H : Subgroup G // ¬ H.IsChermakDelgado} ≃ {H : Subgroup G // Nat.card H = p} :=
    { toFun := fun ⟨H, hH⟩ ↦ if hb : H = ⊥ then ⟨Subgroup.center G, hZ_card⟩
        else ⟨H, ((hnot_CD_iff H).mp hH).resolve_left hb |>.1⟩
      invFun := fun ⟨H, hHp⟩ ↦ if hZ : H = Subgroup.center G
        then ⟨⊥, (hnot_CD_iff ⊥).mpr (.inl rfl)⟩
        else ⟨H, (hnot_CD_iff H).mpr (.inr ⟨hHp, hZ⟩)⟩
      left_inv := fun ⟨H, hH⟩ ↦ by
        rcases (hnot_CD_iff H).mp hH with rfl | ⟨hHp, hneZ⟩
        · simp
        · have hne_bot : H ≠ ⊥ := fun hb ↦ hp.ne_one (hHp.symm.trans (hb ▸ Subgroup.card_bot))
          simp [hne_bot, hneZ]
      right_inv := fun ⟨H, hHp⟩ ↦ by
        by_cases hZ : H = Subgroup.center G
        · subst hZ; simp
        · have hne_bot : H ≠ ⊥ := fun hb ↦ hp.ne_one (hHp.symm.trans (hb ▸ Subgroup.card_bot))
          simp [hZ, hne_bot] }
  rw [deltaCD_def, Nat.card_congr e_delta, ← Nat.card_congr hbij_ord,
    natCard_order_prime_of_card_prime_sq hp hE_card hE_ncyc]

end PrimePowerReduction

end Papers.arxiv_2211_14910
