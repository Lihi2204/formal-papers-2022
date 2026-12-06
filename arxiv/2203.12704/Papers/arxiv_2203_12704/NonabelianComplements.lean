module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramadan Elsharif, Mark L. Lewis, "The
   Average of Some Irreducible Character Degrees", arXiv:2203.12704 (v1),
   https://arxiv.org/abs/2203.12704. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12704.SemidirectOrbits

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow

/-!
# Nonabelian Complements in Semidirect Products (Section 4)

This module formalizes Lemmas 4.1 and 4.3 of Elsharif and Lewis (`arXiv:2203.12704` v1):
when $G = HV$ has odd order with $V$ an elementary abelian $p$-group and $H$ a nonabelian
complement acting faithfully and irreducibly on $V$, every nontrivial $H$-orbit on
$\mathrm{Irr}(V) \setminus \{1_V\}$ has length at least $7$, at least one nontrivial orbit has
length coprime to $p$, and for any subfield $k \le \mathbb{C}$ containing a primitive $p$-th
root of unity, $\mathrm{acd}_{k, p'}(G) \ge 3$ if $p \ne 3$ and
$\mathrm{acd}_{k, 3'}(G) \ge 81 / 17$ if $p = 3$.

## Main declarations

* `Papers.arxiv_2203_12704.nonabelian_complement_orbit_bounds`: Lemma 4.1 of `arXiv:2203.12704`.
* `Papers.arxiv_2203_12704.nonabelian_complement_acdSubfieldPPrime_ge`: Lemma 4.3 of
  `arXiv:2203.12704`.

## Source correspondence

* Section 4, Lemma 4.1 (`\label{lem4.1}`, lines 295–332): `nonabelian_complement_orbit_bounds`.
* Section 4, Lemma 4.3 (`\label{lem4.3}`, lines 365–523):
  `nonabelian_complement_acdSubfieldPPrime_ge`.
-/

public section

namespace Papers.arxiv_2203_12704

/-! ### Section 4: Nonabelian complements (Lemmas 4.1 and 4.3) -/

section NonabelianComplement

private lemma isMulCommutative_of_odd_card_le_15 {K : Type*} [Group K] [Finite K]
    (hodd : Odd (Nat.card K)) (hle : Nat.card K ≤ 15) : IsMulCommutative K := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  obtain ⟨m₀, hm₀⟩ := hodd
  have hpos : 1 ≤ Nat.card K := Nat.card_pos
  interval_cases h : Nat.card K <;> try omega
  · have hsub : Subsingleton K := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨⟨fun a b ↦ @Subsingleton.elim K hsub (a * b) (b * a)⟩⟩
  · exact @IsCyclic.isMulCommutative K _ (isCyclic_of_prime_card h)
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact @IsCyclic.isMulCommutative K _ (isCyclic_of_prime_card h)
  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact @IsCyclic.isMulCommutative K _ (isCyclic_of_prime_card h)
  · -- Order 9 = 3^2
    let Z := Subgroup.center K
    have hp3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hK_nt : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have hpg : IsPGroup 3 K := IsPGroup.of_card (by omega : Nat.card K = 3 ^ 2)
    have hZ_nt : Nontrivial Z := hpg.center_nontrivial
    have hZ_dvd : Nat.card Z ∣ 9 := h ▸ Subgroup.card_subgroup_dvd_card Z
    have hZ_gt1 : 1 < Nat.card Z := Finite.one_lt_card_iff_nontrivial.mpr hZ_nt
    have hZ_le : Nat.card Z ≤ 9 := Nat.le_of_dvd (by norm_num) hZ_dvd
    interval_cases hZ : Nat.card Z <;> try omega
    · have hQ_card : Nat.card (K ⧸ Z) = 3 := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
        rw [h, hZ] at hmul
        omega
      obtain ⟨q₀, hq₀⟩ := (isCyclic_of_prime_card hQ_card).exists_generator
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q₀
      refine ⟨⟨fun a b ↦ ?_⟩⟩
      obtain ⟨ka, hka⟩ := Subgroup.mem_zpowers_iff.mp (hq₀ (QuotientGroup.mk a))
      obtain ⟨kb, hkb⟩ := Subgroup.mem_zpowers_iff.mp (hq₀ (QuotientGroup.mk b))
      rw [← QuotientGroup.mk_zpow, QuotientGroup.eq] at hka hkb
      have ha_eq : a = g ^ ka * ((g ^ ka)⁻¹ * a) := (mul_inv_cancel_left (g ^ ka) a).symm
      have hb_eq : b = g ^ kb * ((g ^ kb)⁻¹ * b) := (mul_inv_cancel_left (g ^ kb) b).symm
      have hcomm1 : ((g ^ ka)⁻¹ * a) * g ^ kb = g ^ kb * ((g ^ ka)⁻¹ * a) :=
        (Subgroup.mem_center_iff.mp hka (g ^ kb)).symm
      have hcomm2 : ((g ^ kb)⁻¹ * b) * g ^ ka = g ^ ka * ((g ^ kb)⁻¹ * b) :=
        (Subgroup.mem_center_iff.mp hkb (g ^ ka)).symm
      have hcomm3 : ((g ^ ka)⁻¹ * a) * ((g ^ kb)⁻¹ * b) =
          ((g ^ kb)⁻¹ * b) * ((g ^ ka)⁻¹ * a) :=
        (Subgroup.mem_center_iff.mp hka ((g ^ kb)⁻¹ * b)).symm
      have hzpow : g ^ ka * g ^ kb = g ^ kb * g ^ ka := zpow_mul_comm g ka kb
      calc
        a * b = (g ^ ka * ((g ^ ka)⁻¹ * a)) * (g ^ kb * ((g ^ kb)⁻¹ * b)) := by
          rw [← ha_eq, ← hb_eq]
        _ = g ^ ka * (((g ^ ka)⁻¹ * a) * g ^ kb) * ((g ^ kb)⁻¹ * b) := by group
        _ = g ^ ka * (g ^ kb * ((g ^ ka)⁻¹ * a)) * ((g ^ kb)⁻¹ * b) := by rw [hcomm1]
        _ = (g ^ ka * g ^ kb) * (((g ^ ka)⁻¹ * a) * ((g ^ kb)⁻¹ * b)) := by group
        _ = (g ^ kb * g ^ ka) * (((g ^ kb)⁻¹ * b) * ((g ^ ka)⁻¹ * a)) := by rw [hzpow, hcomm3]
        _ = g ^ kb * (g ^ ka * ((g ^ kb)⁻¹ * b)) * ((g ^ ka)⁻¹ * a) := by group
        _ = g ^ kb * (((g ^ kb)⁻¹ * b) * g ^ ka) * ((g ^ ka)⁻¹ * a) := by rw [hcomm2]
        _ = (g ^ kb * ((g ^ kb)⁻¹ * b)) * (g ^ ka * ((g ^ ka)⁻¹ * a)) := by group
        _ = b * a := by rw [← ha_eq, ← hb_eq]
    · have hZ_top : Z = ⊤ := Subgroup.eq_top_of_card_eq Z (hZ.trans h.symm)
      have ha_mem : ∀ a : K, a ∈ Z := fun a ↦ hZ_top ▸ Subgroup.mem_top a
      refine ⟨⟨fun a b ↦ ?_⟩⟩
      exact (Subgroup.mem_center_iff.mp (ha_mem a) b).symm
  · have : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact @IsCyclic.isMulCommutative K _ (isCyclic_of_prime_card h)
  · have : Fact (Nat.Prime 13) := ⟨by decide⟩
    exact @IsCyclic.isMulCommutative K _ (isCyclic_of_prime_card h)
  · -- Order 15 = 3 * 5
    have hp3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
    let P₃ : Sylow 3 K := default
    let P₅ : Sylow 5 K := default
    have h15_3 : (15 : ℕ).factorization 3 = 1 := by
      rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
        Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_three,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 5)]
    have h15_5 : (15 : ℕ).factorization 5 = 1 := by
      rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 3),
        Nat.Prime.factorization_self (by decide : Nat.Prime 5)]
    have hP3_card : Nat.card P₃ = 3 := by
      rw [P₃.card_eq_multiplicity, h, h15_3, pow_one]
    have hP5_card : Nat.card P₅ = 5 := by
      rw [P₅.card_eq_multiplicity, h, h15_5, pow_one]
    have hP3_card' : Nat.card ↥(P₃ : Subgroup K) = 3 := hP3_card
    have hP5_card' : Nat.card ↥(P₅ : Subgroup K) = 5 := hP5_card
    have hP3_sub : Subsingleton (Sylow 3 K) := by
      rw [← Finite.card_le_one_iff_subsingleton]
      have hdvd : Nat.card (Sylow 3 K) ∣ P₃.index := Sylow.card_dvd_index P₃
      have hmod : Nat.card (Sylow 3 K) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 K
      have hidx : P₃.index = 5 := by
        have hmul := Subgroup.card_mul_index (P₃ : Subgroup K)
        rw [hP3_card', h] at hmul
        omega
      rw [hidx] at hdvd
      have hle5 : Nat.card (Sylow 3 K) ≤ 5 := Nat.le_of_dvd (by norm_num) hdvd
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by norm_num : 1 < 3)] at hmod
      interval_cases n3 : Nat.card (Sylow 3 K) <;> omega
    have hP5_sub : Subsingleton (Sylow 5 K) := by
      rw [← Finite.card_le_one_iff_subsingleton]
      have hdvd : Nat.card (Sylow 5 K) ∣ P₅.index := Sylow.card_dvd_index P₅
      have hmod : Nat.card (Sylow 5 K) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 K
      have hidx : P₅.index = 3 := by
        have hmul := Subgroup.card_mul_index (P₅ : Subgroup K)
        rw [hP5_card', h] at hmul
        omega
      rw [hidx] at hdvd
      have hle3 : Nat.card (Sylow 5 K) ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by norm_num : 1 < 5)] at hmod
      interval_cases n5 : Nat.card (Sylow 5 K) <;> omega
    have hP3_norm : (P₃ : Subgroup K).Normal :=
      ⟨fun x hx g ↦ by
        have hconj : g • P₃ = P₃ := Subsingleton.elim _ _
        have hmem : g * x * g⁻¹ ∈ g • P₃ := ⟨x, hx, rfl⟩
        rwa [hconj] at hmem⟩
    have hP5_norm : (P₅ : Subgroup K).Normal :=
      ⟨fun x hx g ↦ by
        have hconj : g • P₅ = P₅ := Subsingleton.elim _ _
        have hmem : g * x * g⁻¹ ∈ g • P₅ := ⟨x, hx, rfl⟩
        rwa [hconj] at hmem⟩
    have hdisj : Disjoint (P₃ : Subgroup K) (P₅ : Subgroup K) :=
      disjoint_iff.mpr
        (Subgroup.eq_bot_of_card_le _ (by
          have hd3 : Nat.card ((P₃ : Subgroup K) ⊓ P₅ : Subgroup K) ∣ 3 := by
            have hd := Subgroup.card_dvd_of_le (inf_le_left : (P₃ : Subgroup K) ⊓ P₅ ≤ P₃)
            rwa [hP3_card'] at hd
          have hd5 : Nat.card ((P₃ : Subgroup K) ⊓ P₅ : Subgroup K) ∣ 5 := by
            have hd := Subgroup.card_dvd_of_le (inf_le_right : (P₃ : Subgroup K) ⊓ P₅ ≤ P₅)
            rwa [hP5_card'] at hd
          have hle3 := Nat.le_of_dvd (by norm_num) hd3
          interval_cases n : Nat.card ((P₃ : Subgroup K) ⊓ P₅ : Subgroup K) <;> omega))
    have hcomm35 : ∀ x ∈ (P₃ : Subgroup K), ∀ y ∈ (P₅ : Subgroup K), x * y = y * x := by
      intro x hx y hy
      have h1 : x * y * x⁻¹ * y⁻¹ ∈ (P₃ : Subgroup K) := by
        have hconj : y * x⁻¹ * y⁻¹ ∈ (P₃ : Subgroup K) := by
          have := (P₃ : Subgroup K).inv_mem (hP3_norm.conj_mem _ hx y)
          convert this using 1
          group
        have hmul := (P₃ : Subgroup K).mul_mem hx hconj
        convert hmul using 1
        group
      have h2 : x * y * x⁻¹ * y⁻¹ ∈ (P₅ : Subgroup K) :=
        (P₅ : Subgroup K).mul_mem (hP5_norm.conj_mem _ hy x) ((P₅ : Subgroup K).inv_mem hy)
      have hbot : x * y * x⁻¹ * y⁻¹ = 1 :=
        Subgroup.mem_bot.mp (disjoint_iff.mp hdisj ▸ ⟨h1, h2⟩)
      calc
        x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
        _ = 1 * (y * x) := by rw [hbot]
        _ = y * x := one_mul _
    have hsup_top : (P₃ : Subgroup K) ⊔ (P₅ : Subgroup K) = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      have hdvd : Nat.card ↥((P₃ : Subgroup K) ⊔ (P₅ : Subgroup K)) ∣ 15 := by
        rw [← h]
        exact Subgroup.card_subgroup_dvd_card _
      have hd3 : 3 ∣ Nat.card ↥((P₃ : Subgroup K) ⊔ (P₅ : Subgroup K)) := by
        have hd := Subgroup.card_dvd_of_le (le_sup_left : (P₃ : Subgroup K) ≤ ↑P₃ ⊔ ↑P₅)
        rwa [hP3_card'] at hd
      have hd5 : 5 ∣ Nat.card ↥((P₃ : Subgroup K) ⊔ (P₅ : Subgroup K)) := by
        have hd := Subgroup.card_dvd_of_le (le_sup_right : (P₅ : Subgroup K) ≤ ↑P₃ ⊔ ↑P₅)
        rwa [hP5_card'] at hd
      have hd15 : 15 ∣ Nat.card ↥((P₃ : Subgroup K) ⊔ (P₅ : Subgroup K)) :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 3 5) hd3 hd5
      rw [h]
      exact Nat.dvd_antisymm hdvd hd15
    have hP3_comm : IsMulCommutative P₃ :=
      @IsCyclic.isMulCommutative _ _ (isCyclic_of_prime_card hP3_card)
    have hP5_comm : IsMulCommutative P₅ :=
      @IsCyclic.isMulCommutative _ _ (isCyclic_of_prime_card hP5_card)
    refine ⟨⟨fun a b ↦ ?_⟩⟩
    have hgen_comm : ∀ x ∈ (P₃ : Set K) ∪ (P₅ : Set K),
        ∀ y ∈ (P₃ : Set K) ∪ (P₅ : Set K), x * y = y * x := by
      rintro x (hx3 | hx5) y (hy3 | hy5)
      · exact congrArg Subtype.val (hP3_comm.is_comm.comm ⟨x, hx3⟩ ⟨y, hy3⟩)
      · exact hcomm35 x hx3 y hy5
      · exact (hcomm35 y hy3 x hx5).symm
      · exact congrArg Subtype.val (hP5_comm.is_comm.comm ⟨x, hx5⟩ ⟨y, hy5⟩)
    have ha_mem : a ∈ Subgroup.closure ((P₃ : Set K) ∪ (P₅ : Set K)) := by
      have ha : a ∈ (P₃ : Subgroup K) ⊔ (P₅ : Subgroup K) := hsup_top ▸ Subgroup.mem_top a
      rwa [Subgroup.sup_eq_closure] at ha
    have hb_mem : b ∈ Subgroup.closure ((P₃ : Set K) ∪ (P₅ : Set K)) := by
      have hb : b ∈ (P₃ : Subgroup K) ⊔ (P₅ : Subgroup K) := hsup_top ▸ Subgroup.mem_top b
      rwa [Subgroup.sup_eq_closure] at hb
    have hcomm_left : ∀ x ∈ (P₃ : Set K) ∪ (P₅ : Set K), x * b = b * x := by
      intro x hx
      refine Subgroup.closure_induction (fun y hy ↦ hgen_comm x hx y hy) (by group)
        (fun y z _ _ hy hz ↦ by
          calc
            x * (y * z) = (x * y) * z := by group
            _ = (y * x) * z := by rw [hy]
            _ = y * (x * z) := by group
            _ = y * (z * x) := by rw [hz]
            _ = (y * z) * x := by group)
        (fun y _ hy ↦ by
          calc
            x * y⁻¹ = y⁻¹ * (y * x) * y⁻¹ := by group
            _ = y⁻¹ * (x * y) * y⁻¹ := by rw [hy]
            _ = y⁻¹ * x := by group)
        hb_mem
    refine Subgroup.closure_induction (fun x hx ↦ hcomm_left x hx) (by group)
      (fun x z _ _ hx hz ↦ by
        calc
          (x * z) * b = x * (z * b) := by group
          _ = x * (b * z) := by rw [hz]
          _ = (x * b) * z := by group
          _ = (b * x) * z := by rw [hx]
          _ = b * (x * z) := by group)
      (fun x _ hx ↦ by
        calc
          x⁻¹ * b = x⁻¹ * (b * x) * x⁻¹ := by group
          _ = x⁻¹ * (x * b) * x⁻¹ := by rw [hx]
          _ = b * x⁻¹ := by group)
      ha_mem

private lemma stabilizer_normal_le_bot {G : Type*} [Group G]
    (V H : Subgroup G) [V.Normal]
    (hfaith : IsFaithfulConjAction V H) (hirr : IsIrredConjModule V H)
    {α : V →* ℂˣ} (hα : α ≠ 1) (N : Subgroup H) [N.Normal]
    (hN_le : N ≤ let _ := conjLinearCharMulAction V H; MulAction.stabilizer H α) :
    N = ⊥ := by
  let _ := conjLinearCharMulAction V H
  let K : Subgroup V := ⨅ k : H, (k • α).ker
  have hK_inv : ∀ (h : H) (w : V), w ∈ K → conjSubgroupAct V H h w ∈ K := by
    intro h w hw
    rw [Subgroup.mem_iInf] at hw ⊢
    intro k
    rw [MonoidHom.mem_ker]
    have heq : (k • α) (conjSubgroupAct V H h w) = ((h⁻¹ * k) • α) w := by
      have h1 : (k • α) (conjSubgroupAct V H h w) =
          α ⟨(k : G)⁻¹ * ((h : G) * (w : G) * (h : G)⁻¹) * (k : G), by
            have hrw : (k : G)⁻¹ * ((h : G) * (w : G) * (h : G)⁻¹) * (k : G) =
                (k : G)⁻¹ * ((h : G) * (w : G) * (h : G)⁻¹) * ((k : G)⁻¹)⁻¹ := by group
            rw [hrw]
            exact ‹V.Normal›.conj_mem _ (‹V.Normal›.conj_mem _ w.2 _) _⟩ := rfl
      have h2 : ((h⁻¹ * k) • α) w =
          α ⟨((h⁻¹ * k : H) : G)⁻¹ * (w : G) * ((h⁻¹ * k : H) : G), by
            have hrw : ((h⁻¹ * k : H) : G)⁻¹ * (w : G) * ((h⁻¹ * k : H) : G) =
                ((h⁻¹ * k : H) : G)⁻¹ * (w : G) * (((h⁻¹ * k : H) : G)⁻¹)⁻¹ := by group
            rw [hrw]
            exact ‹V.Normal›.conj_mem _ w.2 _⟩ := rfl
      rw [h1, h2]
      exact congrArg α (Subtype.ext (by simp [Subgroup.coe_mul, mul_assoc]))
    rw [heq]
    exact MonoidHom.mem_ker.mp (hw (h⁻¹ * k))
  have hK_bot : K = ⊥ := by
    have hirr' : ∀ W : Subgroup V,
        (∀ (h : H) (w : V), w ∈ W → conjSubgroupAct V H h w ∈ W) → W = ⊥ ∨ W = ⊤ := hirr
    rcases hirr' K hK_inv with hbot | htop
    · exact hbot
    · exfalso
      apply hα
      ext v
      have hv : v ∈ ((1 : H) • α).ker := (Subgroup.mem_iInf.mp (htop ▸ Subgroup.mem_top v)) 1
      rw [one_smul, MonoidHom.mem_ker] at hv
      exact congrArg Units.val hv
  rw [Subgroup.eq_bot_iff_forall]
  intro h hh
  have hfaith' : ∀ h : H, (∀ v : V, (h : G) * (v : G) * (h : G)⁻¹ = (v : G)) → h = 1 := hfaith
  refine hfaith' h fun v ↦ ?_
  have hdiff : conjSubgroupAct V H h v * v⁻¹ ∈ K := by
    rw [Subgroup.mem_iInf]
    intro k
    rw [MonoidHom.mem_ker, map_mul, map_inv]
    have hmem_stab : k⁻¹ * h⁻¹ * k ∈ MulAction.stabilizer H α := by
      have hconj := ‹N.Normal›.conj_mem _ (N.inv_mem hh) k⁻¹
      simpa [mul_assoc] using hN_le hconj
    have hact : (k⁻¹ * h⁻¹ * k) • α = α := MulAction.mem_stabilizer_iff.mp hmem_stab
    have hval : (k • α) (conjSubgroupAct V H h v) = (k • α) v := by
      have heq1 : (k • α) (conjSubgroupAct V H h v) = ((h⁻¹ * k) • α) v := by
        have h1 : (k • α) (conjSubgroupAct V H h v) =
            α ⟨(k : G)⁻¹ * ((h : G) * (v : G) * (h : G)⁻¹) * (k : G), by
              have hrw : (k : G)⁻¹ * ((h : G) * (v : G) * (h : G)⁻¹) * (k : G) =
                  (k : G)⁻¹ * ((h : G) * (v : G) * (h : G)⁻¹) * ((k : G)⁻¹)⁻¹ := by group
              rw [hrw]
              exact ‹V.Normal›.conj_mem _ (‹V.Normal›.conj_mem _ v.2 _) _⟩ := rfl
        have h2 : ((h⁻¹ * k) • α) v =
            α ⟨((h⁻¹ * k : H) : G)⁻¹ * (v : G) * ((h⁻¹ * k : H) : G), by
              have hrw : ((h⁻¹ * k : H) : G)⁻¹ * (v : G) * ((h⁻¹ * k : H) : G) =
                  ((h⁻¹ * k : H) : G)⁻¹ * (v : G) * (((h⁻¹ * k : H) : G)⁻¹)⁻¹ := by group
              rw [hrw]
              exact ‹V.Normal›.conj_mem _ v.2 _⟩ := rfl
        rw [h1, h2]
        exact congrArg α (Subtype.ext (by simp [Subgroup.coe_mul, mul_assoc]))
      calc
        (k • α) (conjSubgroupAct V H h v) = ((h⁻¹ * k) • α) v := heq1
        _ = ((k * (k⁻¹ * h⁻¹ * k)) • α) v := by
          have : h⁻¹ * k = k * (k⁻¹ * h⁻¹ * k) := by group
          rw [this]
        _ = (k • ((k⁻¹ * h⁻¹ * k) • α)) v := by rw [mul_smul]
        _ = (k • α) v := by rw [hact]
    rw [hval, mul_inv_cancel]
  rw [hK_bot, Subgroup.mem_bot] at hdiff
  exact congrArg Subtype.val (mul_inv_eq_one.mp hdiff)

private lemma stabilizer_core_eq_bot_of_ne_one {G : Type*} [Group G]
    (V H : Subgroup G) [V.Normal]
    (hfaith : IsFaithfulConjAction V H) (hirr : IsIrredConjModule V H)
    {α : V →* ℂˣ} (hα : α ≠ 1) :
    let _ := conjLinearCharMulAction V H
    (⨅ k : H, (MulAction.stabilizer H α).map (MulAut.conj k).toMonoidHom) = ⊥ := by
  let _ := conjLinearCharMulAction V H
  let C : Subgroup H := ⨅ k : H, (MulAction.stabilizer H α).map (MulAut.conj k).toMonoidHom
  have hC_norm : C.Normal :=
    ⟨fun x hx g ↦ by
      rw [Subgroup.mem_iInf] at hx ⊢
      intro k
      have hk := hx (g⁻¹ * k)
      rw [Subgroup.mem_map] at hk ⊢
      obtain ⟨t, ht, hteq⟩ := hk
      refine ⟨t, ht, ?_⟩
      have hval := congrArg (fun z : H ↦ g * z * g⁻¹) hteq
      simpa [MulAut.conj_apply, mul_assoc] using hval⟩
  have hC_le : C ≤ MulAction.stabilizer H α := by
    intro x hx
    have h1 := Subgroup.mem_iInf.mp hx 1
    simpa [MulAut.conj_apply] using h1
  exact stabilizer_normal_le_bot V H hfaith hirr hα C hC_le

private lemma relIndex_inf_dvd_index_of_normal {H : Type*} [Group H] [Finite H]
    (A T : Subgroup H) [A.Normal] :
    (A ⊓ T).relIndex A ∣ T.index := by
  have hdiam : A.relIndex T = A.relIndex (T ⊔ A) := by
    rw [Subgroup.relIndex, Subgroup.relIndex, Subgroup.index_eq_card, Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalQuotient T A).toEquiv
  have h1 : (A ⊓ T).relIndex A * Nat.card ↥(A ⊓ T) = Nat.card ↥A := by
    have h := Subgroup.relIndex_mul_card (A ⊓ T) A
    rwa [inf_of_le_left inf_le_left] at h
  have h2 : A.relIndex T * Nat.card ↥(A ⊓ T) = Nat.card ↥T := Subgroup.relIndex_mul_card A T
  have h3 : A.relIndex (T ⊔ A) * Nat.card ↥A = Nat.card ↥(T ⊔ A) := by
    have h := Subgroup.relIndex_mul_card A (T ⊔ A)
    rwa [inf_of_le_left (le_sup_right : A ≤ T ⊔ A)] at h
  have h4 : T.relIndex (T ⊔ A) * Nat.card ↥T = Nat.card ↥(T ⊔ A) := by
    have h := Subgroup.relIndex_mul_card T (T ⊔ A)
    rwa [inf_of_le_left (le_sup_left : T ≤ T ⊔ A)] at h
  have hprod : Nat.card ↥T * ((A ⊓ T).relIndex A * Nat.card ↥(A ⊓ T)) =
      Nat.card ↥T * (T.relIndex (T ⊔ A) * Nat.card ↥(A ⊓ T)) := by
    calc
      Nat.card ↥T * ((A ⊓ T).relIndex A * Nat.card ↥(A ⊓ T)) =
          (A.relIndex T * Nat.card ↥(A ⊓ T)) * Nat.card ↥A := by rw [h1, h2]
      _ = (A.relIndex (T ⊔ A) * Nat.card ↥A) * Nat.card ↥(A ⊓ T) := by rw [hdiam]; ring
      _ = (T.relIndex (T ⊔ A) * Nat.card ↥T) * Nat.card ↥(A ⊓ T) := by rw [h3, ← h4]
      _ = Nat.card ↥T * (T.relIndex (T ⊔ A) * Nat.card ↥(A ⊓ T)) := by ring
  have hmul_eq : (A ⊓ T).relIndex A * Nat.card ↥(A ⊓ T) =
      T.relIndex (T ⊔ A) * Nat.card ↥(A ⊓ T) :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos hprod
  have hrel_eq : (A ⊓ T).relIndex A = T.relIndex (T ⊔ A) :=
    Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul_eq
  rw [hrel_eq]
  exact Subgroup.relIndex_dvd_index_of_le (le_sup_left : T ≤ T ⊔ A)

/-- **Lemma 4.1** of Elsharif–Lewis (`arXiv:2203.12704` v1):
When $G = HV$ has odd order with $V$ an elementary abelian $p$-group and $H$ nonabelian acting
faithfully and irreducibly on $V$:
1. Every nontrivial $H$-orbit on $\mathrm{Irr}(V) \setminus \{1_V\}$ has length at least $7$.
2. At least one nontrivial $H$-orbit has length not divisible by $p$.
3. Among the $H$-orbits whose length is not divisible by $p$, either there are at least two
   orbits of length $7$ (in fact at least two $p'$-orbits), or there is at least one orbit of
   length at least $9$ (and at least $11$ when $p = 3$). -/
theorem nonabelian_complement_orbit_bounds {G : Type*} [Group G] [Finite G]
    (hodd : Odd (Nat.card G))
    (V H : Subgroup G) [V.Normal] (_hVH : V.IsComplement' H)
    {p : ℕ} (hp : p.Prime) (hV : IsElemAbelianPGroup p V)
    (hH_noncomm : ¬ IsMulCommutative H)
    (hfaith : IsFaithfulConjAction V H) (hirr : IsIrredConjModule V H) :
    let _ : MulAction H (V →* ℂˣ) := conjLinearCharMulAction V H
    let Ω := Quotient (MulAction.orbitRel H (V →* ℂˣ))
    let _ : Fintype Ω := @Fintype.ofFinite _ (Finite.of_surjective _ Quotient.mk_surjective)
    let _ : DecidableEq Ω := Classical.decEq Ω
    let ω₀ : Ω := Quotient.mk'' 1
    let _ : DecidablePred
        (fun ω : Ω ↦ ω ≠ ω₀ ∧ ¬ p ∣ (MulAction.stabilizer H (Quotient.out ω)).index) :=
      Classical.decPred _
    (∀ ω : Ω, ω ≠ ω₀ → 7 ≤ (MulAction.stabilizer H (Quotient.out ω)).index) ∧
      (∃ ω : Ω, ω ≠ ω₀ ∧ ¬ p ∣ (MulAction.stabilizer H (Quotient.out ω)).index) ∧
      (2 ≤ (Finset.univ.filter (fun ω : Ω ↦
          ω ≠ ω₀ ∧ ¬ p ∣ (MulAction.stabilizer H (Quotient.out ω)).index)).card ∨
        ∃ ω : Ω, ω ≠ ω₀ ∧ ¬ p ∣ (MulAction.stabilizer H (Quotient.out ω)).index ∧
          (if p = 3 then 11 else 9) ≤ (MulAction.stabilizer H (Quotient.out ω)).index) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (V →* ℂˣ) := Fintype.ofFinite (V →* ℂˣ)
  let _ : MulAction H (V →* ℂˣ) := conjLinearCharMulAction V H
  let Ω := Quotient (MulAction.orbitRel H (V →* ℂˣ))
  let _ : Fintype Ω := @Fintype.ofFinite _ (Finite.of_surjective _ Quotient.mk_surjective)
  let ω₀ : Ω := Quotient.mk'' (1 : V →* ℂˣ)
  have hV' : Nontrivial V ∧ IsMulCommutative V ∧ ∀ v : V, v ^ p = 1 := hV
  rcases hV' with ⟨hV_nt, hV_comm, hV_exp⟩
  have hoddH : Odd (Nat.card H) := hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card H)
  have hoddV : Odd (Nat.card V) := hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card V)
  obtain ⟨a, ha_pos, ha_card⟩ := card_eq_prime_pow_of_isElemAbelianPGroup hp V hV
  have hp_odd : Odd p := hoddV.of_dvd_nat (ha_card ▸ dvd_pow_self p (by omega))
  have hsmul_one : ∀ h : H, h • (1 : V →* ℂˣ) = (1 : V →* ℂˣ) := by
    intro h
    ext v
    simp [conjLinearCharMulAction_smul_apply]
  have hout_ω₀ : Quotient.out ω₀ = (1 : V →* ℂˣ) := by
    obtain ⟨h, hh⟩ := Quotient.exact' (Quotient.out_eq' ω₀)
    exact hh.symm.trans (hsmul_one h)
  have hge7 : ∀ ω : Ω, ω ≠ ω₀ → 7 ≤ (MulAction.stabilizer H (Quotient.out ω)).index := by
    intro ω hne
    set α := Quotient.out ω
    set T := MulAction.stabilizer H α
    have hα_ne1 : α ≠ 1 :=
      fun h1 ↦ hne ((Quotient.out_eq' ω).symm.trans (congrArg Quotient.mk'' h1))
    have hcore := stabilizer_core_eq_bot_of_ne_one V H hfaith hirr hα_ne1
    have hperm_inj : Function.Injective (MulAction.toPermHom H (MulAction.orbit H α)) := by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro h hh
      have hmem_core :
          h ∈ ⨅ k : H, (MulAction.stabilizer H α).map (MulAut.conj k).toMonoidHom := by
        rw [Subgroup.mem_iInf]
        intro k
        rw [Subgroup.mem_map]
        have hact := MulAction.toPermHom_apply H (MulAction.orbit H α) h
        rw [MonoidHom.mem_ker] at hh
        have hfix : h • (⟨k • α, MulAction.mem_orbit α k⟩ : MulAction.orbit H α) =
            ⟨k • α, MulAction.mem_orbit α k⟩ := by
          have := DFunLike.congr_fun hh ⟨k • α, MulAction.mem_orbit α k⟩
          simpa [hact] using this
        have hsub : h • (k • α) = k • α := congrArg Subtype.val hfix
        have hsmul : (k⁻¹ * h * k) • α = α := by
          calc
            (k⁻¹ * h * k) • α = (k⁻¹ * (h * k)) • α := by rw [mul_assoc]
            _ = k⁻¹ • (h • (k • α)) := by rw [mul_smul, mul_smul]
            _ = k⁻¹ • (k • α) := by rw [hsub]
            _ = α := inv_smul_smul k α
        refine ⟨k⁻¹ * h * k, MulAction.mem_stabilizer_iff.mpr hsmul, ?_⟩
        simp [MulAut.conj_apply, mul_assoc]
      rwa [hcore, Subgroup.mem_bot] at hmem_core
    have horb_card : Fintype.card (MulAction.orbit H α) = T.index := by
      rw [Subgroup.index_eq_card, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H α)
    have hH_dvd : Nat.card H ∣ T.index.factorial := by
      have hdvd1 : Nat.card H ∣ Nat.card (Equiv.Perm (MulAction.orbit H α)) :=
        Subgroup.card_dvd_of_injective _ hperm_inj
      rwa [@Nat.card_eq_fintype_card (Equiv.Perm (MulAction.orbit H α)) _,
        Fintype.card_perm, horb_card] at hdvd1
    have hidx_odd : Odd T.index := hoddH.of_dvd_nat (Subgroup.index_dvd_card T)
    have hidx_pos : 1 ≤ T.index := Subgroup.index_pos
    by_contra hlt7
    interval_cases hidx : T.index
    · have h1 : (1 : ℕ).factorial = 1 := rfl
      rw [h1] at hH_dvd
      have hH_le : Nat.card H ≤ 1 := Nat.le_of_dvd (by norm_num) hH_dvd
      exact hH_noncomm (isMulCommutative_of_odd_card_le_15 hoddH (by omega))
    · obtain ⟨m, hm⟩ := hidx_odd; omega
    · have h3 : (3 : ℕ).factorial = 6 := rfl
      rw [h3] at hH_dvd
      have hH_le : Nat.card H ≤ 6 := Nat.le_of_dvd (by norm_num) hH_dvd
      exact hH_noncomm (isMulCommutative_of_odd_card_le_15 hoddH (by omega))
    · obtain ⟨m, hm⟩ := hidx_odd; omega
    · have h5 : (5 : ℕ).factorial = 120 := rfl
      rw [h5] at hH_dvd
      have hcop : Nat.Coprime (Nat.card H) 8 :=
        (Nat.coprime_two_right.mpr hoddH).pow_right 3
      have h120 : Nat.card H ∣ 8 * 15 := by simpa using hH_dvd
      have hH_dvd15 : Nat.card H ∣ 15 := hcop.dvd_of_dvd_mul_left h120
      have hH_le15 : Nat.card H ≤ 15 := Nat.le_of_dvd (by norm_num) hH_dvd15
      exact hH_noncomm (isMulCommutative_of_odd_card_le_15 hoddH hH_le15)
    · obtain ⟨m, hm⟩ := hidx_odd; omega
  have horb_sum : ∑ ω : Ω, (MulAction.stabilizer H (Quotient.out ω)).index =
      Nat.card (V →* ℂˣ) := by
    have hbij : (Σ ω : Ω, MulAction.orbit H (Quotient.out ω)) ≃ (V →* ℂˣ) :=
      { toFun p := p.2.1
        invFun φ := ⟨Quotient.mk'' φ, ⟨φ, by
          obtain ⟨h, hh⟩ := Quotient.exact' (Quotient.out_eq' (Quotient.mk'' φ : Ω))
          refine ⟨h⁻¹, ?_⟩
          dsimp only
          rw [← hh, inv_smul_smul]⟩⟩
        left_inv := by
          rintro ⟨ω, φ, hφ⟩
          have hq : (Quotient.mk'' φ : Ω) = ω :=
            (Quotient.sound' hφ).trans (Quotient.out_eq' ω)
          subst hq
          rfl
        right_inv _ := rfl }
    have hc := Nat.card_congr hbij
    rw [Nat.card_sigma] at hc
    refine Eq.trans ?_ hc
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H (Quotient.out ω)).symm
  have hsum_orbits :
      1 + ∑ ω ∈ Finset.univ.erase ω₀, (MulAction.stabilizer H (Quotient.out ω)).index = p ^ a := by
    have htot := horb_sum
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ω₀)] at htot
    have hidx0 : (MulAction.stabilizer H (Quotient.out ω₀)).index = 1 := by
      have hT₀_top : MulAction.stabilizer H (Quotient.out ω₀) = ⊤ := by
        ext h
        simp only [Subgroup.mem_top, iff_true]
        change h • Quotient.out ω₀ = Quotient.out ω₀
        rw [hout_ω₀]
        exact hsmul_one h
      rw [hT₀_top]
      exact Subgroup.index_top
    rw [hidx0, card_mulHom_units_eq_card V, ha_card] at htot
    exact htot
  let Sp' := Finset.univ.filter (fun ω : Ω ↦
    ω ≠ ω₀ ∧ ¬ p ∣ (MulAction.stabilizer H (Quotient.out ω)).index)
  have hSp'_ne : Sp'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hp_sum : p ∣ ∑ ω ∈ Finset.univ.erase ω₀,
        (MulAction.stabilizer H (Quotient.out ω)).index := by
      refine Finset.dvd_sum fun ω hω ↦ ?_
      by_contra hndvd
      have hmem : ω ∈ Sp' := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.ne_of_mem_erase hω, hndvd⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty ω hmem
    have hp_pa : p ∣ p ^ a := dvd_pow_self p (by omega)
    have hp_1 : p ∣ 1 := by
      have : p ∣ 1 + ∑ ω ∈ Finset.univ.erase ω₀,
          (MulAction.stabilizer H (Quotient.out ω)).index := hsum_orbits ▸ hp_pa
      exact (Nat.dvd_add_iff_left hp_sum).mpr this
    exact hp.not_dvd_one hp_1
  refine ⟨hge7, ?_, ?_⟩
  · obtain ⟨ω, hω⟩ := hSp'_ne
    rw [Finset.mem_filter] at hω
    exact ⟨ω, hω.2.1, hω.2.2⟩
  · by_cases hcard2 : 2 ≤ Sp'.card
    · convert Or.inl hcard2
    · right
      have hcard1 : Sp'.card = 1 := by
        have hpos' := hSp'_ne.card_pos
        omega
      obtain ⟨ω₁, hω₁_eq⟩ := Finset.card_eq_one.mp hcard1
      have hω₁_mem : ω₁ ∈ Sp' := by rw [hω₁_eq]; exact Finset.mem_singleton_self ω₁
      rw [Finset.mem_filter] at hω₁_mem
      refine ⟨ω₁, hω₁_mem.2.1, hω₁_mem.2.2, ?_⟩
      set n₁ := (MulAction.stabilizer H (Quotient.out ω₁)).index
      have hn₁_ge7 : 7 ≤ n₁ := hge7 ω₁ hω₁_mem.2.1
      have hn₁_odd : Odd n₁ := hoddH.of_dvd_nat (Subgroup.index_dvd_card _)
      by_contra hlt_bound
      have hn₁_eq7 : n₁ = 7 := by
        split_ifs at hlt_bound with hp3
        · subst hp3
          have hndvd3 := hω₁_mem.2.2
          obtain ⟨m, hm⟩ := hn₁_odd
          omega
        · obtain ⟨m, hm⟩ := hn₁_odd
          omega
      have hp_rest : p ∣ ∑ ω ∈ (Finset.univ.erase ω₀).erase ω₁,
          (MulAction.stabilizer H (Quotient.out ω)).index := by
        refine Finset.dvd_sum fun ω hω ↦ ?_
        by_contra hndvd
        have hmem : ω ∈ Sp' := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hω), hndvd⟩
        rw [hω₁_eq, Finset.mem_singleton] at hmem
        exact Finset.ne_of_mem_erase hω hmem
      have hsplit := Finset.add_sum_erase (Finset.univ.erase ω₀)
        (fun ω : Ω ↦ (MulAction.stabilizer H (Quotient.out ω)).index)
        (Finset.mem_erase.mpr ⟨hω₁_mem.2.1, Finset.mem_univ _⟩)
      have hsum' : 1 + (n₁ + ∑ ω ∈ (Finset.univ.erase ω₀).erase ω₁,
          (MulAction.stabilizer H (Quotient.out ω)).index) = p ^ a := by
        dsimp [n₁]
        rw [hsplit]
        exact hsum_orbits
      rw [hn₁_eq7] at hsum'
      have hp_pa : p ∣ p ^ a := dvd_pow_self p (by omega)
      have hp_8 : p ∣ 8 := by
        have : p ∣ 8 + ∑ ω ∈ (Finset.univ.erase ω₀).erase ω₁,
            (MulAction.stabilizer H (Quotient.out ω)).index := by
          have : 1 + (7 + ∑ ω ∈ (Finset.univ.erase ω₀).erase ω₁,
              (MulAction.stabilizer H (Quotient.out ω)).index) =
              8 + ∑ ω ∈ (Finset.univ.erase ω₀).erase ω₁,
              (MulAction.stabilizer H (Quotient.out ω)).index := by ring
          rw [← this]
          exact hsum' ▸ hp_pa
        exact (Nat.dvd_add_iff_left hp_rest).mpr this
      obtain ⟨m, hm⟩ := hp_odd
      have hp2 := hp.two_le
      have hp_le8 : p ≤ 8 := Nat.le_of_dvd (by norm_num) hp_8
      interval_cases p <;> omega

/-- **Lemma 4.3** of Elsharif–Lewis (`arXiv:2203.12704` v1):
When $G = HV$ has odd order with $V$ an elementary abelian $p$-group and $H$ nonabelian acting
faithfully and irreducibly on $V$, and $k \le \mathbb{C}$ contains a primitive $p$-th root of
unity:
1. If $p \ne 3$, then $\mathrm{acd}_{k, p'}(G) \ge 3$.
2. If $p = 3$, then $\mathrm{acd}_{k, 3'}(G) \ge 81 / 17$. -/
theorem nonabelian_complement_acdSubfieldPPrime_ge {G : Type*} [Group G] [Finite G]
    (hodd : Odd (Nat.card G))
    (V H : Subgroup G) [V.Normal] (hVH : V.IsComplement' H)
    {p : ℕ} (hp : p.Prime) (hV : IsElemAbelianPGroup p V)
    (hH_noncomm : ¬ IsMulCommutative H)
    (hfaith : IsFaithfulConjAction V H) (hirr : IsIrredConjModule V H)
    (k : Subfield ℂ) (hk : ∃ ζ : ℂ, IsPrimitiveRoot ζ p ∧ ζ ∈ k) :
    (p ≠ 3 → (3 : ℝ) ≤ acdSubfieldPPrime k p G) ∧
      (p = 3 → (81 : ℝ) / 17 ≤ acdSubfieldPPrime k 3 G) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (V →* ℂˣ) := Fintype.ofFinite (V →* ℂˣ)
  let _ : MulAction H (V →* ℂˣ) := conjLinearCharMulAction V H
  let Ω := Quotient (MulAction.orbitRel H (V →* ℂˣ))
  let _ : Fintype Ω := @Fintype.ofFinite _ (Finite.of_surjective _ Quotient.mk_surjective)
  let ω₀ : Ω := Quotient.mk'' (1 : V →* ℂˣ)
  have hV' : Nontrivial V ∧ IsMulCommutative V ∧ ∀ v : V, v ^ p = 1 := hV
  rcases hV' with ⟨hV_nt, hV_comm, hV_exp⟩
  have hoddH : Odd (Nat.card H) := hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card H)
  obtain ⟨hge7, _, horb_dich⟩ :=
    nonabelian_complement_orbit_bounds hodd V H hVH hp hV hH_noncomm hfaith hirr
  obtain ⟨hcard_eq, hsum_ne3, hsum_eq3⟩ :=
    semidirect_irrSubfieldPPrime_card_and_sum hodd V H hVH hp hV k hk
  let Sp' := Finset.univ.filter (fun ω : Ω ↦
    ω ≠ ω₀ ∧ ¬ p ∣ (MulAction.stabilizer H (Quotient.out ω)).index)
  set l := (charKernelSubfield k H).index
  set nl := (nlSubfieldPPrime k p H).card
  let T : Ω → Subgroup H := fun ω ↦ MulAction.stabilizer H (Quotient.out ω)
  let n : Ω → ℕ := fun ω ↦ (T ω).index
  let c : Ω → ℕ := fun ω ↦ (irrSubfieldPPrime k p (T ω)).card
  have hc_ge_ind : ∀ ω : Ω, (charKernelSubfield k (T ω)).index ≤ c ω := by
    intro ω
    dsimp [c]
    rw [← card_irrSubfield_linear_eq_index k (T ω)]
    refine Finset.card_le_card fun χ hχ ↦ ?_
    rw [Finset.mem_filter, mem_irrSubfield_iff] at hχ
    rw [mem_irrSubfieldPPrime_iff, hχ.2]
    exact ⟨hχ.1.1, hχ.1.2, hp.not_dvd_one⟩
  have hT_normal_bot : ∀ ω ∈ Sp', ∀ N : Subgroup H, N.Normal → N ≤ T ω → N = ⊥ := by
    intro ω hω N hN_norm hN_le
    have hα_ne1 : Quotient.out ω ≠ 1 :=
      fun h1 ↦ (Finset.mem_filter.mp hω).2.1 (by rw [← Quotient.out_eq' ω, h1])
    exact stabilizer_normal_le_bot V H hfaith hirr hα_ne1 N hN_le
  have hstrict_sub : ∀ ω ∈ Sp',
      (charKernelSubfield k (T ω)).map (T ω).subtype < charKernelSubfield k H := by
    intro ω hω
    refine lt_of_le_of_ne (map_charKernelSubfield_le k (T ω)) fun heq ↦ ?_
    have hle_T : charKernelSubfield k H ≤ T ω := by
      rw [← heq]
      exact Subgroup.map_subtype_le _
    have hnorm : (charKernelSubfield k H).Normal := inferInstance
    have hbot : charKernelSubfield k H = ⊥ := hT_normal_bot ω hω _ hnorm hle_T
    have hcomm_bot : commutator H = ⊥ :=
      eq_bot_iff.mpr (hbot ▸ commutator_le_charKernelSubfield k H)
    refine hH_noncomm ⟨⟨fun a b ↦ ?_⟩⟩
    have hmem : a * b * a⁻¹ * b⁻¹ ∈ commutator H :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [hcomm_bot, Subgroup.mem_bot] at hmem
    calc
      a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
      _ = 1 * (b * a) := by rw [hmem]
      _ = b * a := one_mul _
  have hAT_idx : ∀ ω : Ω,
      ((charKernelSubfield k (T ω)).map (T ω).subtype).index =
        n ω * (charKernelSubfield k (T ω)).index := by
    intro ω
    let AT := (charKernelSubfield k (T ω)).map (T ω).subtype
    have hsub := Subgroup.relIndex_mul_index
      (Subgroup.map_subtype_le (charKernelSubfield k (T ω)))
    have hrel_eq : AT.relIndex (T ω) = (charKernelSubfield k (T ω)).index := by
      have hmap := Subgroup.relIndex_map_map_of_injective
        (charKernelSubfield k (T ω)) (⊤ : Subgroup (T ω)) (T ω).subtype_injective
      rw [Subgroup.map_top, Subgroup.range_subtype, Subgroup.relIndex_top_right] at hmap
      exact hmap
    rw [hrel_eq, mul_comm] at hsub
    exact hsub.symm
  have h3l_le : ∀ ω ∈ Sp', 3 * l ≤ n ω * (charKernelSubfield k (T ω)).index := by
    intro ω hω
    let AT := (charKernelSubfield k (T ω)).map (T ω).subtype
    let AH := charKernelSubfield k H
    have hlt := hstrict_sub ω hω
    have hrel_ne1 : AT.relIndex AH ≠ 1 := fun h1 ↦
      ne_of_lt hlt (le_antisymm (le_of_lt hlt) (Subgroup.relIndex_eq_one.mp h1))
    have hrel_pos : 1 ≤ AT.relIndex AH := by
      refine Nat.pos_of_ne_zero fun h0 ↦ ?_
      have hsub := Subgroup.relIndex_mul_index (le_of_lt hlt)
      rw [h0, zero_mul] at hsub
      exact Nat.ne_of_gt Subgroup.index_pos hsub.symm
    have hrel_dvd : AT.relIndex AH ∣ Nat.card H :=
      dvd_trans (Subgroup.relIndex_dvd_index_of_le (le_of_lt hlt))
        (Subgroup.index_dvd_card AT)
    have hrel_odd : Odd (AT.relIndex AH) := hoddH.of_dvd_nat hrel_dvd
    have hrel_ge3 : 3 ≤ AT.relIndex AH := by
      obtain ⟨m, hm⟩ := hrel_odd
      omega
    have hidx1 : AT.index = l * AT.relIndex AH := by
      rw [mul_comm]
      exact (Subgroup.relIndex_mul_index (le_of_lt hlt)).symm
    have hidx2 := hAT_idx ω
    have : 3 * l ≤ l * AT.relIndex AH := by nlinarith
    have hprod_eq : l * AT.relIndex AH = n ω * (charKernelSubfield k (T ω)).index :=
      hidx1.symm.trans hidx2
    omega
  have hl_dvd_nc : ∀ ω ∈ Sp', l ∣ n ω * (charKernelSubfield k (T ω)).index := by
    intro ω hω
    let AT := (charKernelSubfield k (T ω)).map (T ω).subtype
    have hlt := hstrict_sub ω hω
    have hidx1 : AT.index = l * AT.relIndex (charKernelSubfield k H) := by
      rw [mul_comm]
      exact (Subgroup.relIndex_mul_index (le_of_lt hlt)).symm
    rw [← hAT_idx ω, hidx1]
    exact dvd_mul_right l _
  have hden_pos : (0 : ℝ) < ((irrSubfieldPPrime k p G).card : ℝ) := by
    rw [hcard_eq]
    have hl_pos : 1 ≤ l := Subgroup.index_pos
    exact_mod_cast (by omega : 0 < l + nl + ∑ ω ∈ Sp', c ω)
  refine ⟨?_, ?_⟩
  · -- Part 1: p ≠ 3 → 3 ≤ acd_{k, p'}(G)
    intro hp3
    have hcard_sp : (irrSubfieldPPrime k p G).card = l + nl + ∑ ω ∈ Sp', c ω := by
      convert hcard_eq
    rw [acdSubfieldPPrime_def, le_div_iff₀ hden_pos, hcard_sp]
    have hsum := hsum_ne3 hp3
    suffices hkey : 2 * l + 3 * ∑ ω ∈ Sp', c ω ≤ ∑ ω ∈ Sp', n ω * c ω by
      have hsum_real : ((l + 3 * nl + ∑ ω ∈ Sp', n ω * c ω : ℕ) : ℝ) ≤
          ∑ χ ∈ irrSubfieldPPrime k p G, (charDeg χ : ℝ) := by
        exact_mod_cast hsum
      have hkey_real : (3 : ℝ) * ((l + nl + ∑ ω ∈ Sp', c ω : ℕ) : ℝ) ≤
          ((l + 3 * nl + ∑ ω ∈ Sp', n ω * c ω : ℕ) : ℝ) := by
        push_cast
        have hkey' : 2 * (l : ℝ) + 3 * ∑ ω ∈ Sp', (c ω : ℝ) ≤
            ∑ ω ∈ Sp', (n ω : ℝ) * (c ω : ℝ) := by exact_mod_cast hkey
        linarith
      linarith
    rcases horb_dich with hcard2 | ⟨ω₁, hω₁_ne, hω₁_ndvd, hn₁_ge⟩
    · -- Case 1: at least two p'-orbits
      have hcard2' : 2 ≤ Sp'.card := by convert hcard2
      obtain ⟨ωa, hωa, ωb, hωb, hne_ab⟩ := Finset.one_lt_card.mp hcard2'
      obtain ⟨ω₁, hω₁, ω₂, hω₂, hne12, hc12⟩ :
          ∃ ω₁ ∈ Sp', ∃ ω₂ ∈ Sp', ω₁ ≠ ω₂ ∧ c ω₁ ≤ c ω₂ := by
        by_cases hle : c ωa ≤ c ωb
        · exact ⟨ωa, hωa, ωb, hωb, hne_ab, hle⟩
        · exact ⟨ωb, hωb, ωa, hωa, hne_ab.symm, by omega⟩
      have hn₁ : 7 ≤ n ω₁ := hge7 ω₁ (Finset.mem_filter.mp hω₁).2.1
      have hn₂ : 7 ≤ n ω₂ := hge7 ω₂ (Finset.mem_filter.mp hω₂).2.1
      have h3l₁ : 3 * l ≤ n ω₁ * c ω₁ :=
        le_trans (h3l_le ω₁ hω₁) (Nat.mul_le_mul_left _ (hc_ge_ind ω₁))
      have hpair : 2 * l + 3 * (c ω₁ + c ω₂) ≤ n ω₁ * c ω₁ + n ω₂ * c ω₂ := by
        have h1 : 3 * (n ω₁ * c ω₁) ≥ 7 * (3 * c ω₁) := by nlinarith
        have h2 : n ω₂ * c ω₂ ≥ 7 * c ω₂ := Nat.mul_le_mul_right _ hn₂
        omega
      have hrest : 3 * ∑ ω ∈ (Sp'.erase ω₁).erase ω₂, c ω ≤
          ∑ ω ∈ (Sp'.erase ω₁).erase ω₂, n ω * c ω := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ω hω ↦ ?_
        have hω_mem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hω)
        have hn : 7 ≤ n ω := hge7 ω (Finset.mem_filter.mp hω_mem).2.1
        exact Nat.mul_le_mul_right _ (by omega)
      have hs1 := Finset.add_sum_erase Sp' c hω₁
      have hs2 := Finset.add_sum_erase (Sp'.erase ω₁) c
        (Finset.mem_erase.mpr ⟨hne12.symm, hω₂⟩)
      have hs1' := Finset.add_sum_erase Sp' (fun ω ↦ n ω * c ω) hω₁
      have hs2' := Finset.add_sum_erase (Sp'.erase ω₁) (fun ω ↦ n ω * c ω)
        (Finset.mem_erase.mpr ⟨hne12.symm, hω₂⟩)
      omega
    · -- Case 2: at least one p'-orbit ω₁ of length ≥ 9
      have hω₁ : ω₁ ∈ Sp' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω₁_ne, hω₁_ndvd⟩
      have hn₁ : 9 ≤ n ω₁ := by
        split_ifs at hn₁_ge with hp3'
        · exact absurd hp3' hp3
        · exact hn₁_ge
      have h3l₁ : 3 * l ≤ n ω₁ * c ω₁ :=
        le_trans (h3l_le ω₁ hω₁) (Nat.mul_le_mul_left _ (hc_ge_ind ω₁))
      have hsingle : 2 * l + 3 * c ω₁ ≤ n ω₁ * c ω₁ := by
        have : 3 * (n ω₁ * c ω₁) ≥ 9 * (3 * c ω₁) := by nlinarith
        omega
      have hrest : 3 * ∑ ω ∈ Sp'.erase ω₁, c ω ≤ ∑ ω ∈ Sp'.erase ω₁, n ω * c ω := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ω hω ↦ ?_
        have hω_mem := Finset.mem_of_mem_erase hω
        have hn : 7 ≤ n ω := hge7 ω (Finset.mem_filter.mp hω_mem).2.1
        exact Nat.mul_le_mul_right _ (by omega)
      have hs1 := Finset.add_sum_erase Sp' c hω₁
      have hs1' := Finset.add_sum_erase Sp' (fun ω ↦ n ω * c ω) hω₁
      omega
  · -- Part 2: p = 3 → 81 / 17 ≤ acd_{k, 3'}(G)
    rintro rfl
    have hcard_sp : (irrSubfieldPPrime k 3 G).card = l + nl + ∑ ω ∈ Sp', c ω := by
      convert hcard_eq
    rw [acdSubfieldPPrime_def, le_div_iff₀ hden_pos, hcard_sp]
    have hsum := hsum_eq3 rfl
    suffices hkey : 64 * l + 81 * ∑ ω ∈ Sp', c ω ≤ 17 * ∑ ω ∈ Sp', n ω * c ω by
      have hsum_real : ((l + 5 * nl + ∑ ω ∈ Sp', n ω * c ω : ℕ) : ℝ) ≤
          ∑ χ ∈ irrSubfieldPPrime k 3 G, (charDeg χ : ℝ) := by
        exact_mod_cast hsum
      have hkey_real : (81 : ℝ) * ((l + nl + ∑ ω ∈ Sp', c ω : ℕ) : ℝ) ≤
          (17 : ℝ) * ((l + 5 * nl + ∑ ω ∈ Sp', n ω * c ω : ℕ) : ℝ) := by
        push_cast
        have hkey' : 64 * (l : ℝ) + 81 * ∑ ω ∈ Sp', (c ω : ℝ) ≤
            17 * ∑ ω ∈ Sp', (n ω : ℝ) * (c ω : ℝ) := by exact_mod_cast hkey
        have hnl_nonneg : (0 : ℝ) ≤ (nl : ℝ) := Nat.cast_nonneg nl
        linarith
      linarith
    have hrest_ge : ∀ S : Finset Ω, S ⊆ Sp' →
        81 * ∑ ω ∈ S, c ω ≤ 17 * ∑ ω ∈ S, n ω * c ω := by
      intro S hS
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun ω hω ↦ ?_
      have hn : 7 ≤ n ω := hge7 ω (Finset.mem_filter.mp (hS hω)).2.1
      have : 119 * c ω ≤ 17 * (n ω * c ω) := by
        calc
          119 * c ω = 17 * (7 * c ω) := by ring
          _ ≤ 17 * (n ω * c ω) := Nat.mul_le_mul_left 17 (Nat.mul_le_mul_right _ hn)
      omega
    -- Case split on whether some 3'-orbit has length ≥ 11; otherwise all have length 7.
    by_cases hex11 : ∃ ω₁ ∈ Sp', 11 ≤ n ω₁
    · obtain ⟨ω₁, hω₁, hn₁⟩ := hex11
      have hrest := hrest_ge (Sp'.erase ω₁) (Finset.erase_subset _ _)
      have hs1 := Finset.add_sum_erase Sp' c hω₁
      have hs1' := Finset.add_sum_erase Sp' (fun ω ↦ n ω * c ω) hω₁
      suffices hsingle : 64 * l + 81 * c ω₁ ≤ 17 * (n ω₁ * c ω₁) by
        omega
      set c₀ := (charKernelSubfield k (T ω₁)).index
      have hc₀_le : c₀ ≤ c ω₁ := hc_ge_ind ω₁
      have hc₀_pos : 1 ≤ c₀ := Subgroup.index_pos
      have h3l₁ : 3 * l ≤ n ω₁ * c₀ := h3l_le ω₁ hω₁
      have hl_dvd : l ∣ n ω₁ * c₀ := hl_dvd_nc ω₁ hω₁
      suffices hsingle0 : 64 * l + 81 * c₀ ≤ 17 * (n ω₁ * c₀) by
        have hstep : (17 * n ω₁ - 81) * c₀ ≤ (17 * n ω₁ - 81) * c ω₁ :=
          Nat.mul_le_mul_left _ hc₀_le
        have h17n : 81 ≤ 17 * n ω₁ := by omega
        have hexp : (17 * n ω₁ - 81) * c₀ + 81 * c₀ = 17 * (n ω₁ * c₀) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel h17n]
          ring
        have hexp' : (17 * n ω₁ - 81) * c ω₁ + 81 * c ω₁ = 17 * (n ω₁ * c ω₁) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel h17n]
          ring
        omega
      by_cases hl_le_c₀ : l ≤ c₀
      · have h17n : 145 ≤ 17 * n ω₁ := by omega
        nlinarith
      · -- Here `c₀ < l`, so `n ω₁ * c₀ = l * m` with `m ≥ 3` odd.
        obtain ⟨m, hm⟩ := hl_dvd
        have hm_ge3 : 3 ≤ m := by
          have h3l' : l * 3 ≤ l * m := by linarith
          exact Nat.le_of_mul_le_mul_left h3l' Subgroup.index_pos
        have hm_odd : Odd m := by
          have hnc_dvd : n ω₁ * c₀ ∣ Nat.card H := by
            rw [← hAT_idx ω₁]
            exact Subgroup.index_dvd_card _
          exact (hoddH.of_dvd_nat hnc_dvd).of_dvd_nat ⟨l, by linarith⟩
        by_cases hm_ge7 : 7 ≤ m
        · have h11c₀ : 11 * c₀ ≤ m * l := by
            calc
              11 * c₀ ≤ n ω₁ * c₀ := Nat.mul_le_mul_right c₀ hn₁
              _ = m * l := by linarith
          nlinarith
        · -- Remaining odd `m` with `3 ≤ m < 7` are `m = 3` or `m = 5`, and `m ∣ n ω₁`.
          have hm35 : m = 3 ∨ m = 5 := by
            obtain ⟨r, hr⟩ := hm_odd
            omega
          let AT := (charKernelSubfield k (T ω₁)).map (T ω₁).subtype
          let AH := charKernelSubfield k H
          have hlt := hstrict_sub ω₁ hω₁
          have hidx1 : AT.index = l * AT.relIndex AH := by
            rw [mul_comm]
            exact (Subgroup.relIndex_mul_index (le_of_lt hlt)).symm
          have hrel_eq_m : AT.relIndex AH = m :=
            Nat.eq_of_mul_eq_mul_left Subgroup.index_pos
              (hidx1.symm.trans ((hAT_idx ω₁).trans hm))
          let I := AH ⊓ T ω₁
          have hAT_le_I : AT ≤ I :=
            le_inf (map_charKernelSubfield_le k (T ω₁)) (Subgroup.map_subtype_le _)
          have hI_dvd_m : I.relIndex AH ∣ m :=
            hrel_eq_m ▸ Subgroup.relIndex_dvd_of_le_left AH hAT_le_I
          have hI_dvd_n : I.relIndex AH ∣ n ω₁ :=
            relIndex_inf_dvd_index_of_normal AH (T ω₁)
          have hI_ne1 : I.relIndex AH ≠ 1 := by
            intro h1
            have hAH_le_T : AH ≤ T ω₁ := le_trans (Subgroup.relIndex_eq_one.mp h1) inf_le_right
            have hnorm : AH.Normal := inferInstance
            have hbot : AH = ⊥ := hT_normal_bot ω₁ hω₁ _ hnorm hAH_le_T
            have hcomm_bot : commutator H = ⊥ :=
              eq_bot_iff.mpr (hbot ▸ commutator_le_charKernelSubfield k H)
            refine hH_noncomm ⟨⟨fun a b ↦ ?_⟩⟩
            have hmem : a * b * a⁻¹ * b⁻¹ ∈ commutator H :=
              Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
            rw [hcomm_bot, Subgroup.mem_bot] at hmem
            calc
              a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
              _ = 1 * (b * a) := by rw [hmem]
              _ = b * a := one_mul _
          have hm_dvd_n : m ∣ n ω₁ := by
            have hpos' : 1 ≤ I.relIndex AH := by
              refine Nat.pos_of_ne_zero fun h0 ↦ ?_
              have hsub := Subgroup.relIndex_mul_index (inf_le_left : I ≤ AH)
              rw [h0, zero_mul] at hsub
              exact Nat.ne_of_gt Subgroup.index_pos hsub.symm
            rcases hm35 with rfl | rfl
            · have hle := Nat.le_of_dvd (by norm_num) hI_dvd_m
              have : I.relIndex AH = 3 := by interval_cases h : I.relIndex AH <;> omega
              rwa [← this]
            · have hle := Nat.le_of_dvd (by norm_num) hI_dvd_m
              have : I.relIndex AH = 5 := by interval_cases h : I.relIndex AH <;> omega
              rwa [← this]
          rcases hm35 with rfl | rfl
          · exact absurd hm_dvd_n (Finset.mem_filter.mp hω₁).2.2
          · obtain ⟨q, hq⟩ := hm_dvd_n
            have hndvd3 : ¬ 3 ∣ n ω₁ := (Finset.mem_filter.mp hω₁).2.2
            have hq_ge4 : 4 ≤ q := by
              by_contra hlt4
              interval_cases q <;> omega
            have hl_eq : l = q * c₀ := by
              have : 5 * l = 5 * (q * c₀) := by
                calc
                  5 * l = l * 5 := by ring
                  _ = n ω₁ * c₀ := hm.symm
                  _ = 5 * q * c₀ := by rw [hq]
                  _ = 5 * (q * c₀) := by ring
              exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) this
            have h1 : 64 * (q * c₀) ≤ 85 * (q * c₀) - 21 * (q * c₀) := by omega
            have h2 : 81 * c₀ ≤ 21 * (q * c₀) := by
              calc
                81 * c₀ ≤ 84 * c₀ := by omega
                _ = 21 * (4 * c₀) := by ring
                _ ≤ 21 * (q * c₀) := Nat.mul_le_mul_left 21 (Nat.mul_le_mul_right c₀ hq_ge4)
            have h3 : 85 * (q * c₀) = 17 * (n ω₁ * c₀) := by
              rw [hq]
              ring
            omega
    · -- Otherwise every 3'-orbit has length 7, and by Lemma 4.1 there are at least two.
      push Not at hex11
      have hall7 : ∀ ω ∈ Sp', n ω = 7 := by
        intro ω hω
        have hω' := Finset.mem_filter.mp hω
        have hn_ge7 : 7 ≤ n ω := hge7 ω hω'.2.1
        have hn_lt11 : n ω < 11 := hex11 ω hω
        have hn_odd : Odd (n ω) := hoddH.of_dvd_nat (Subgroup.index_dvd_card (T ω))
        have hn_ndvd3 : ¬ 3 ∣ n ω := hω'.2.2
        obtain ⟨m, hm⟩ := hn_odd
        omega
      have hcard2 : 2 ≤ Sp'.card := by
        rcases horb_dich with h2 | ⟨ω₁, hω₁_ne, hω₁_ndvd, hn₁_ge⟩
        · convert h2
        · exfalso
          have hω₁ : ω₁ ∈ Sp' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω₁_ne, hω₁_ndvd⟩
          have hlt := hex11 ω₁ hω₁
          simp only [↓reduceIte] at hn₁_ge
          change 11 ≤ n ω₁ at hn₁_ge
          omega
      obtain ⟨ω₁, hω₁, ω₂, hω₂, hne12⟩ := Finset.one_lt_card.mp hcard2
      have hn₁ : n ω₁ = 7 := hall7 ω₁ hω₁
      have hn₂ : n ω₂ = 7 := hall7 ω₂ hω₂
      -- For `n ω = 7`, `[A^k(H) : A^k(H) ⊓ T ω]` divides `[H : T ω] = 7` and is `≠ 1`, so `= 7`.
      have h7l_le : ∀ ω ∈ Sp', n ω = 7 → 7 * l ≤ 7 * c ω := by
        intro ω hω hn7
        let AT := (charKernelSubfield k (T ω)).map (T ω).subtype
        let AH := charKernelSubfield k H
        have hAT_le_AH : AT ≤ AH := map_charKernelSubfield_le k (T ω)
        have hAT_le_T : AT ≤ T ω := Subgroup.map_subtype_le _
        have hAT_le_inf : AT ≤ AH ⊓ T ω := le_inf hAT_le_AH hAT_le_T
        have hinf_rel_dvd : (AH ⊓ T ω).relIndex AH ∣ 7 := by
          have hdvd : (AH ⊓ T ω).relIndex AH ∣ (T ω).index :=
            relIndex_inf_dvd_index_of_normal AH (T ω)
          change (T ω).index = 7 at hn7
          rwa [hn7] at hdvd
        have hinf_rel_ne1 : (AH ⊓ T ω).relIndex AH ≠ 1 := by
          intro h1
          have hAH_le_T : AH ≤ T ω := le_trans (Subgroup.relIndex_eq_one.mp h1) inf_le_right
          have hnorm : AH.Normal := inferInstance
          have hbot : AH = ⊥ := hT_normal_bot ω hω _ hnorm hAH_le_T
          have hcomm_bot : commutator H = ⊥ :=
            eq_bot_iff.mpr (hbot ▸ commutator_le_charKernelSubfield k H)
          refine hH_noncomm ⟨⟨fun a b ↦ ?_⟩⟩
          have hmem : a * b * a⁻¹ * b⁻¹ ∈ commutator H :=
            Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
          rw [hcomm_bot, Subgroup.mem_bot] at hmem
          calc
            a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
            _ = 1 * (b * a) := by rw [hmem]
            _ = b * a := one_mul _
        have hinf_rel_eq7 : (AH ⊓ T ω).relIndex AH = 7 := by
          have hle7 := Nat.le_of_dvd (by norm_num) hinf_rel_dvd
          have hpos' : 1 ≤ (AH ⊓ T ω).relIndex AH := by
            refine Nat.pos_of_ne_zero fun h0 ↦ ?_
            have hsub := Subgroup.relIndex_mul_index (inf_le_left : AH ⊓ T ω ≤ AH)
            rw [h0, zero_mul] at hsub
            exact Nat.ne_of_gt Subgroup.index_pos hsub.symm
          interval_cases h : (AH ⊓ T ω).relIndex AH <;> omega
        have h7_dvd_rel : 7 ∣ AT.relIndex AH := by
          rw [← hinf_rel_eq7]
          exact Subgroup.relIndex_dvd_of_le_left AH hAT_le_inf
        have hrel_pos : 0 < AT.relIndex AH := by
          refine Nat.pos_of_ne_zero fun h0 ↦ ?_
          have hsub := Subgroup.relIndex_mul_index (le_of_lt (hstrict_sub ω hω))
          rw [h0, zero_mul] at hsub
          exact Nat.ne_of_gt Subgroup.index_pos hsub.symm
        have h7_le_rel : 7 ≤ AT.relIndex AH := Nat.le_of_dvd hrel_pos h7_dvd_rel
        have hidx1 : AT.index = l * AT.relIndex AH := by
          rw [mul_comm]
          exact (Subgroup.relIndex_mul_index (le_of_lt (hstrict_sub ω hω))).symm
        have hidx2 : AT.index = 7 * (charKernelSubfield k (T ω)).index := by
          have h1 := hAT_idx ω
          dsimp [n] at h1
          change (T ω).index = 7 at hn7
          rwa [hn7] at h1
        have hle_c0 : 7 * l ≤ 7 * (charKernelSubfield k (T ω)).index := by
          have : 7 * l ≤ l * AT.relIndex AH := by nlinarith
          omega
        exact le_trans hle_c0 (Nat.mul_le_mul_left 7 (hc_ge_ind ω))
      have h7₁ : 7 * l ≤ 7 * c ω₁ := h7l_le ω₁ hω₁ hn₁
      have h7₂ : 7 * l ≤ 7 * c ω₂ := h7l_le ω₂ hω₂ hn₂
      have hrest := hrest_ge ((Sp'.erase ω₁).erase ω₂)
        (subset_trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))
      have hs1 := Finset.add_sum_erase Sp' c hω₁
      have hs2 := Finset.add_sum_erase (Sp'.erase ω₁) c
        (Finset.mem_erase.mpr ⟨hne12.symm, hω₂⟩)
      have hs1' := Finset.add_sum_erase Sp' (fun ω ↦ n ω * c ω) hω₁
      have hs2' := Finset.add_sum_erase (Sp'.erase ω₁) (fun ω ↦ n ω * c ω)
        (Finset.mem_erase.mpr ⟨hne12.symm, hω₂⟩)
      have hn₁_mul : n ω₁ * c ω₁ = 7 * c ω₁ := by rw [hn₁]
      have hn₂_mul : n ω₂ * c ω₂ = 7 * c ω₂ := by rw [hn₂]
      omega

end NonabelianComplement

end Papers.arxiv_2203_12704

end
