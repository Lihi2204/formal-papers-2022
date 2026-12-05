module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Chen, Qing Ren, "Notes on finite
   totally $2$-closed permutation groups", arXiv:2202.09765, https://arxiv.org/abs/2202.09765.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Nilpotent
public import Papers.arxiv_2202_09765.Defs

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Nilpotency of $2$-Closures on Finite Sets

Formalization of Lemma 2.9 of Gang Chen and Qing Ren, *Notes on finite
totally $2$-closed permutation groups* (`arXiv:2202.09765v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_09765.isNilpotent_iff_isNilpotent_twoClosure`,
  `Papers.arxiv_2202_09765.isNilpotent_twoClosure_iff_of_faithful`: a permutation group on a
  finite set $\Omega$ is nilpotent if and only if its $2$-closure $G^{(2),\Omega}$ is nilpotent.

## Source correspondence

- Section 2, Lemma 2.9 (, `main.tex`, line 370):
  `isNilpotent_iff_isNilpotent_twoClosure`, `isNilpotent_twoClosure_iff_of_faithful`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_09765

private lemma orbitRel_preserved_of_mem_twoClosure {Ω : Type*} {G N : Subgroup (Equiv.Perm Ω)}
    (hNorm : ∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) {x : Equiv.Perm Ω} (hx : x ∈ twoClosure G Ω)
    {α β : Ω} (hαβ : MulAction.orbitRel N Ω α β) :
    MulAction.orbitRel N Ω (x α) (x β) := by
  obtain ⟨n, rfl⟩ := hαβ
  obtain ⟨g, h₁, h₂⟩ := (mem_twoClosure_iff.mp hx) β (n • β)
  refine ⟨⟨g.1 * n.1 * g.1⁻¹, hNorm g.1 g.2 n.1 n.2⟩, ?_⟩
  change (g.1 * n.1 * g.1⁻¹) (x β) = x (n.1 β)
  rw [h₁]
  change g.1 (n.1 (g.1⁻¹ (g.1 β))) = x (n.1 β)
  have hinv : g.1⁻¹ (g.1 β) = β := g.1.symm_apply_apply β
  rw [hinv]
  exact h₂.symm

private def orbitQuotientHom {Ω : Type*} (G N : Subgroup (Equiv.Perm Ω))
    (hNorm : ∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) :
    twoClosure G Ω →* Equiv.Perm (MulAction.orbitRel.Quotient N Ω) where
  toFun x :=
    { toFun := Quotient.map' x.1 fun _ _ h ↦ orbitRel_preserved_of_mem_twoClosure hNorm x.2 h
      invFun := Quotient.map' (x.1⁻¹ : Equiv.Perm Ω) fun _ _ h ↦
        orbitRel_preserved_of_mem_twoClosure hNorm (inv_mem x.2) h
      left_inv := Quotient.ind fun α ↦ Quotient.sound' ⟨1, by simp⟩
      right_inv := Quotient.ind fun α ↦ Quotient.sound' ⟨1, by simp⟩ }
  map_one' := Equiv.ext (Quotient.ind fun _ ↦ rfl)
  map_mul' _ _ := Equiv.ext (Quotient.ind fun _ ↦ rfl)

private def orbitQuotientSubgroup {Ω : Type*} (G N : Subgroup (Equiv.Perm Ω))
    (hNorm : ∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) :
    Subgroup (Equiv.Perm (MulAction.orbitRel.Quotient N Ω)) :=
  ((orbitQuotientHom G N hNorm).comp (Subgroup.inclusion (subgroup_le_twoClosure G))).range

private lemma range_orbitQuotientHom_le_twoClosure {Ω : Type*} (G N : Subgroup (Equiv.Perm Ω))
    (hNorm : ∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) :
    (orbitQuotientHom G N hNorm).range ≤
      twoClosure (orbitQuotientSubgroup G N hNorm) (MulAction.orbitRel.Quotient N Ω) := by
  rintro _ ⟨x, rfl⟩
  rw [mem_twoClosure_iff]
  intro q₁ q₂
  obtain ⟨α₁, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨α₂, rfl⟩ := Quotient.exists_rep q₂
  obtain ⟨g, h₁, h₂⟩ := (mem_twoClosure_iff.mp x.2) α₁ α₂
  let gQ : orbitQuotientSubgroup G N hNorm :=
    ⟨orbitQuotientHom G N hNorm ⟨g.1, subgroup_le_twoClosure G g.2⟩, ⟨g, rfl⟩⟩
  refine ⟨gQ, ?_, ?_⟩
  · change Quotient.mk'' (x.1 α₁) = Quotient.mk'' (g.1 α₁); rw [h₁]; rfl
  · change Quotient.mk'' (x.1 α₂) = Quotient.mk'' (g.1 α₂); rw [h₂]; rfl

private lemma card_orbitQuotientSubgroup_mul_dvd {Ω : Type*}
    (G N : Subgroup (Equiv.Perm Ω)) (hNG : N ≤ G)
    (hNorm : ∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) :
    Nat.card (orbitQuotientSubgroup G N hNorm) * Nat.card N ∣ Nat.card G := by
  let f := (orbitQuotientHom G N hNorm).comp (Subgroup.inclusion (subgroup_le_twoClosure G))
  have hle_ker : N.subgroupOf G ≤ f.ker := by
    intro g hg; rw [MonoidHom.mem_ker]; ext q
    obtain ⟨α, rfl⟩ := Quotient.exists_rep q
    change Quotient.mk'' (g.1 α) = Quotient.mk'' α
    exact Quotient.sound' ⟨⟨g.1, hg⟩, rfl⟩
  have hN_dvd : Nat.card N ∣ Nat.card f.ker := by
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNG).toEquiv]
    exact Subgroup.card_dvd_of_le hle_ker
  have hG_eq : Nat.card G = Nat.card f.range * Nat.card f.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
  rw [hG_eq]
  exact mul_dvd_mul_left (Nat.card (orbitQuotientSubgroup G N hNorm)) hN_dvd

private lemma twoClosure_bot_eq_bot (Ω : Type*) :
    twoClosure (⊥ : Subgroup (Equiv.Perm Ω)) Ω = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Subgroup.mem_bot]; ext α
  obtain ⟨g, hα, -⟩ := (mem_twoClosure_iff.mp hx) α α
  have hg1 : g.1 = 1 := Subgroup.mem_bot.mp g.2
  rw [hα]; change g.1 α = α; rw [hg1, Equiv.Perm.one_apply]

private theorem isPGroup_twoClosure_type {p : ℕ} [hp : Fact p.Prime] :
    ∀ n : ℕ, ∀ {Δ : Type} [Finite Δ] (H : Subgroup (Equiv.Perm Δ)),
      Nat.card Δ = n → IsPGroup p H → IsPGroup p (twoClosure H Δ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Δ _ H hn hH
    by_cases hH_bot : H = ⊥
    · rw [hH_bot, twoClosure_bot_eq_bot]
      exact IsPGroup.of_card (n := 0) (by simp)
    · have : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).mpr hH_bot
      have hZ0_ne : Subgroup.center H ≠ ⊥ := (hH.bot_lt_center).ne'
      let Z : Subgroup (Equiv.Perm Δ) := (Subgroup.center H).map H.subtype
      have hZH : Z ≤ H := Subgroup.map_subtype_le _
      have hZnorm : ∀ h ∈ H, ∀ z ∈ Z, h * z * h⁻¹ ∈ Z := by
        rintro h hh _ ⟨z₀, hz₀, rfl⟩
        have hcomm : (⟨h, hh⟩ : H) * z₀ = z₀ * ⟨h, hh⟩ := Subgroup.mem_center_iff.mp hz₀ ⟨h, hh⟩
        have hcomm_val : h * z₀.1 = z₀.1 * h := congrArg (fun u : H ↦ u.1) hcomm
        refine ⟨z₀, hz₀, ?_⟩
        calc z₀.1 = z₀.1 * h * h⁻¹ := (mul_inv_cancel_right z₀.1 h).symm
          _ = h * z₀.1 * h⁻¹ := by rw [← hcomm_val]
      have hcomm_two : ∀ x ∈ twoClosure H Δ, ∀ z ∈ Z, ∀ α : Δ, x (z α) = z (x α) := by
        rintro x hx _ ⟨z₀, hz₀, rfl⟩ α
        obtain ⟨h, h₁, h₂⟩ := (mem_twoClosure_iff.mp hx) α (z₀.1 α)
        have hhz : h * z₀ = z₀ * h := Subgroup.mem_center_iff.mp hz₀ h
        have hhz_val : h.1 * z₀.1 = z₀.1 * h.1 := congrArg (fun u : H ↦ u.1) hhz
        have h₁' : x α = h.1 α := h₁
        have h₂' : x (z₀.1 α) = h.1 (z₀.1 α) := h₂
        calc x (z₀.1 α) = h.1 (z₀.1 α) := h₂'
          _ = (h.1 * z₀.1) α := rfl
          _ = (z₀.1 * h.1) α := by rw [hhz_val]
          _ = z₀.1 (x α) := by change z₀.1 (h.1 α) = z₀.1 (x α); rw [h₁']
      obtain ⟨z₀, hz₀_ne1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hZ0_ne
      have hz_val_ne1 : (z₀ : H).1 ≠ (1 : Equiv.Perm Δ) := fun h1 ↦
        hz₀_ne1 (Subtype.ext (Subtype.ext h1))
      have hex_move : ∃ α₀ : Δ, (z₀ : H).1 α₀ ≠ α₀ := by
        by_contra hall; push Not at hall; exact hz_val_ne1 (Equiv.ext hall)
      obtain ⟨α₀, hα₀⟩ := hex_move
      let Q := MulAction.orbitRel.Quotient Z Δ
      have hQ_lt : Nat.card Q < n := by
        let _ := Fintype.ofFinite Δ
        let _ := Fintype.ofFinite Q
        rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have hsurj : Function.Surjective (Quotient.mk'' : Δ → Q) := Quotient.exists_rep
        refine lt_of_le_of_ne (Fintype.card_le_of_surjective _ hsurj) fun heq ↦ ?_
        have hbij : Function.Bijective (Quotient.mk'' : Δ → Q) :=
          (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, heq.symm⟩
        exact hα₀ (hbij.1 (Quotient.sound' ⟨⟨(z₀ : H).1, ⟨z₀, z₀.2, rfl⟩⟩, rfl⟩))
      let πZ := orbitQuotientHom H Z hZnorm
      let HZ := orbitQuotientSubgroup H Z hZnorm
      have hHZ_p : IsPGroup p HZ :=
        hH.of_surjective _
          ((πZ.comp (Subgroup.inclusion (subgroup_le_twoClosure H))).rangeRestrict_surjective)
      have htwoQ_p : IsPGroup p (twoClosure HZ Q) := ih (Nat.card Q) hQ_lt HZ rfl hHZ_p
      have hrange_p : IsPGroup p πZ.range :=
        htwoQ_p.to_le (range_orbitQuotientHom_le_twoClosure H Z hZnorm)
      obtain ⟨e, he⟩ := (hH.to_le hZH).exists_card_eq
      have hker_pow : ∀ k : πZ.ker, k ^ (p ^ e) = 1 := by
        intro k; apply Subtype.ext; apply Subtype.ext; ext α
        have hmk : πZ k.1 (Quotient.mk'' α) = Quotient.mk'' α := by
          rw [MonoidHom.mem_ker.mp k.2, Equiv.Perm.one_apply]
        obtain ⟨z, hzα⟩ : MulAction.orbitRel Z Δ (k.1.1 α) α := Quotient.exact' hmk
        have hpow_eq : ∀ m : ℕ, (k.1.1 ^ m) α = (z.1 ^ m) α := fun m ↦ by
          induction m with
          | zero => rfl
          | succ m ihm =>
            calc (k.1.1 ^ (m + 1)) α = k.1.1 ((k.1.1 ^ m) α) := by rw [pow_succ']; rfl
              _ = k.1.1 ((z.1 ^ m) α) := by rw [ihm]
              _ = (z.1 ^ m) (k.1.1 α) := hcomm_two k.1.1 k.1.2 (z.1 ^ m) (Z.pow_mem z.2 m) α
              _ = (z.1 ^ m) (z.1 α) := by rw [← hzα]; rfl
              _ = (z.1 ^ (m + 1)) α := by rw [pow_succ]; rfl
        have hz_pe : (z ^ (p ^ e) : Z) = 1 := by rw [← he]; exact pow_card_eq_one'
        have hz1_pe : z.1 ^ (p ^ e) = 1 := congrArg Subtype.val hz_pe
        change (k.1.1 ^ (p ^ e)) α = α
        rw [hpow_eq (p ^ e), hz1_pe, Equiv.Perm.one_apply]
      intro y
      obtain ⟨a, ha⟩ := hrange_p (πZ.rangeRestrict y)
      have hy_ker : y ^ (p ^ a) ∈ πZ.ker := by
        rw [MonoidHom.mem_ker, map_pow]; exact congrArg Subtype.val ha
      refine ⟨a + e, ?_⟩
      rw [pow_add, pow_mul]
      exact congrArg Subtype.val (hker_pow ⟨y ^ (p ^ a), hy_ker⟩)

private noncomputable def twoClosurePermEquivOfEquiv {Δ Γ : Type*} (H : Subgroup (Equiv.Perm Δ))
    (e : Δ ≃ Γ) :
    twoClosure H Δ ≃* twoClosure (H.map e.permCongrHom.toMonoidHom) Γ :=
  let φ : PermIso H Δ (H.map e.permCongrHom.toMonoidHom) Γ :=
    { mulEquiv := MulEquiv.subgroupMap e.permCongrHom H
      equiv := e
      map_smul' := fun g δ ↦ by
        change e (g.1 δ) = (e.permCongr g.1) (e δ)
        simp [Equiv.permCongr_apply] }
  φ.twoClosureMulEquiv

private theorem isPGroup_twoClosure {p : ℕ} [hp : Fact p.Prime] {Ω : Type*} [Finite Ω]
    (G : Subgroup (Equiv.Perm Ω)) (hG : IsPGroup p G) : IsPGroup p (twoClosure G Ω) := by
  let _ := Fintype.ofFinite Ω
  let eFin : Ω ≃ Fin (Nat.card Ω) := (Fintype.equivFin Ω).trans
    (finCongr (Nat.card_eq_fintype_card (α := Ω)).symm)
  let eClosure := twoClosurePermEquivOfEquiv G eFin
  let G' : Subgroup (Equiv.Perm (Fin (Nat.card Ω))) := G.map eFin.permCongrHom.toMonoidHom
  have hG'_p : IsPGroup p G' :=
    hG.of_surjective _ (eFin.permCongrHom.toMonoidHom.subgroupMap_surjective G)
  have htwo_p : IsPGroup p (twoClosure G' (Fin (Nat.card Ω))) :=
    isPGroup_twoClosure_type (Nat.card (Fin (Nat.card Ω))) G' rfl hG'_p
  exact htwo_p.of_injective eClosure.toMonoidHom eClosure.injective

private theorem isNilpotent_twoClosure_type :
    ∀ c : ℕ, ∀ {Δ : Type} [Finite Δ] (H : Subgroup (Equiv.Perm Δ)),
      Nat.card H = c → Group.IsNilpotent H → Group.IsNilpotent (twoClosure H Δ) := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro Δ _ H hc hHnil
    have hc_pos : 0 < c := hc ▸ Nat.card_pos
    by_cases hc1 : c ≤ 1
    · have hH_bot : H = ⊥ := Subgroup.card_eq_one.mp (by omega)
      rw [hH_bot, twoClosure_bot_eq_bot]
      infer_instance
    · have hc2 : 2 ≤ c := by omega
      let p : ℕ := c.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have : Fact p.Prime := ⟨hp⟩
      let v : ℕ := c.factorization p
      have hv_pos : 1 ≤ v := by
        rw [← hp.pow_dvd_iff_le_factorization (by omega), pow_one]
        exact c.minFac_dvd
      have hpv_dvd : p ^ v ∣ c := Nat.ordProj_dvd c p
      let m : ℕ := c / p ^ v
      have hcm : p ^ v * m = c := Nat.mul_div_cancel' hpv_dvd
      have hcop : Nat.Coprime (p ^ v) m := (Nat.coprime_ordCompl hp (by omega)).pow_left v
      have hpv_gt1 : 1 < p ^ v := one_lt_pow₀ hp.one_lt (by omega)
      by_cases hm1 : m ≤ 1
      · have hm_eq1 : m = 1 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with hm0 | hm1'
          · rw [hm0, mul_zero] at hcm; omega
          · exact hm1'
        have hcard_pv : Nat.card H = p ^ v := by rw [hc, ← hcm, hm_eq1, mul_one]
        exact (isPGroup_twoClosure H (IsPGroup.of_card hcard_pv)).isNilpotent
      · have hm_gt1 : 1 < m := by omega
        obtain ⟨A₀, hA₀_card, hA₀_norm⟩ :=
          Group.IsNilpotent.exists_normal_card_eq_of_dvd_card (G := H) (hc.symm ▸ hpv_dvd)
        obtain ⟨B₀, hB₀_card, hB₀_norm⟩ :=
          Group.IsNilpotent.exists_normal_card_eq_of_dvd_card (G := H)
            ⟨p ^ v, by rw [hc, ← hcm, mul_comm]⟩
        let A : Subgroup (Equiv.Perm Δ) := A₀.map H.subtype
        let B : Subgroup (Equiv.Perm Δ) := B₀.map H.subtype
        have hAH : A ≤ H := Subgroup.map_subtype_le _
        have hBH : B ≤ H := Subgroup.map_subtype_le _
        have hA_card : Nat.card A = p ^ v := by
          rw [← hA₀_card]
          exact (Nat.card_congr (Equiv.ofBijective (H.subtype.subgroupMap A₀)
            ⟨fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun u : A ↦ u.1) h)),
              H.subtype.subgroupMap_surjective A₀⟩)).symm
        have hB_card : Nat.card B = m := by
          rw [← hB₀_card]
          exact (Nat.card_congr (Equiv.ofBijective (H.subtype.subgroupMap B₀)
            ⟨fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun u : B ↦ u.1) h)),
              H.subtype.subgroupMap_surjective B₀⟩)).symm
        have hAnorm : ∀ h ∈ H, ∀ a ∈ A, h * a * h⁻¹ ∈ A := by
          rintro h hh _ ⟨a₀, ha₀, rfl⟩
          exact ⟨⟨h, hh⟩ * a₀ * ⟨h, hh⟩⁻¹, hA₀_norm.conj_mem a₀ ha₀ ⟨h, hh⟩, rfl⟩
        have hBnorm : ∀ h ∈ H, ∀ b ∈ B, h * b * h⁻¹ ∈ B := by
          rintro h hh _ ⟨b₀, hb₀, rfl⟩
          exact ⟨⟨h, hh⟩ * b₀ * ⟨h, hh⟩⁻¹, hB₀_norm.conj_mem b₀ hb₀ ⟨h, hh⟩, rfl⟩
        have hAB_bot : A ⊓ B = ⊥ := by
          have hdvdA : Nat.card ↥(A ⊓ B) ∣ p ^ v := hA_card ▸ Subgroup.card_dvd_of_le inf_le_left
          have hdvdB : Nat.card ↥(A ⊓ B) ∣ m := hB_card ▸ Subgroup.card_dvd_of_le inf_le_right
          exact Subgroup.card_eq_one.mp (Nat.eq_one_of_dvd_coprimes hcop hdvdA hdvdB)
        have hAB_comm : ∀ a ∈ A, ∀ b ∈ B, Commute a b := fun a ha b hb ↦ by
          have hcA : a * b * a⁻¹ * b⁻¹ ∈ A := by
            have hab : a * (b * a⁻¹ * b⁻¹) ∈ A :=
              mul_mem ha (hAnorm b (hBH hb) a⁻¹ (inv_mem ha))
            simpa [mul_assoc] using hab
          have hcB : a * b * a⁻¹ * b⁻¹ ∈ B := mul_mem (hBnorm a (hAH ha) b hb) (inv_mem hb)
          have hc1 : a * b * a⁻¹ * b⁻¹ = 1 :=
            Subgroup.mem_bot.mp (hAB_bot ▸ (⟨hcA, hcB⟩ : a * b * a⁻¹ * b⁻¹ ∈ A ⊓ B))
          exact eq_of_mul_inv_eq_one (by simpa [mul_inv_rev, mul_assoc] using hc1)
        let QB := MulAction.orbitRel.Quotient B Δ
        let QA := MulAction.orbitRel.Quotient A Δ
        let πB := orbitQuotientHom H B hBnorm
        let πA := orbitQuotientHom H A hAnorm
        let HB := orbitQuotientSubgroup H B hBnorm
        let HA := orbitQuotientSubgroup H A hAnorm
        have hHB_nil : Group.IsNilpotent HB :=
          Group.nilpotent_of_surjective _
            ((πB.comp (Subgroup.inclusion (subgroup_le_twoClosure H))).rangeRestrict_surjective)
        have hHA_nil : Group.IsNilpotent HA :=
          Group.nilpotent_of_surjective _
            ((πA.comp (Subgroup.inclusion (subgroup_le_twoClosure H))).rangeRestrict_surjective)
        have hHB_lt : Nat.card HB < c := by
          have hdvd := card_orbitQuotientSubgroup_mul_dvd H B hBH hBnorm
          rw [hB_card, hc] at hdvd
          have hle := Nat.le_of_dvd hc_pos hdvd
          nlinarith [Nat.card_pos (α := HB)]
        have hHA_lt : Nat.card HA < c := by
          have hdvd := card_orbitQuotientSubgroup_mul_dvd H A hAH hAnorm
          rw [hA_card, hc] at hdvd
          have hle := Nat.le_of_dvd hc_pos hdvd
          nlinarith [Nat.card_pos (α := HA)]
        have htwoB_nil : Group.IsNilpotent (twoClosure HB QB) :=
          ih (Nat.card HB) hHB_lt HB rfl hHB_nil
        have htwoA_nil : Group.IsNilpotent (twoClosure HA QA) :=
          ih (Nat.card HA) hHA_lt HA rfl hHA_nil
        let πB' : twoClosure H Δ →* twoClosure HB QB :=
          πB.codRestrict (twoClosure HB QB) fun x ↦
            range_orbitQuotientHom_le_twoClosure H B hBnorm ⟨x, rfl⟩
        let πA' : twoClosure H Δ →* twoClosure HA QA :=
          πA.codRestrict (twoClosure HA QA) fun x ↦
            range_orbitQuotientHom_le_twoClosure H A hAnorm ⟨x, rfl⟩
        let Φ : twoClosure H Δ →* twoClosure HB QB × twoClosure HA QA := πB'.prod πA'
        have hΦ_inj : Function.Injective Φ := by
          rw [injective_iff_map_eq_one]
          intro x hx; apply Subtype.ext; ext ω₁
          have hB_eq : πB x (Quotient.mk'' ω₁) = Quotient.mk'' ω₁ :=
            DFunLike.congr_fun (congrArg Subtype.val (Prod.mk_eq_one.mp hx).1) (Quotient.mk'' ω₁)
          have hA_eq : πA x (Quotient.mk'' ω₁) = Quotient.mk'' ω₁ :=
            DFunLike.congr_fun (congrArg Subtype.val (Prod.mk_eq_one.mp hx).2) (Quotient.mk'' ω₁)
          obtain ⟨b, hb⟩ : MulAction.orbitRel B Δ (x.1 ω₁) ω₁ := Quotient.exact' hB_eq
          obtain ⟨a, ha⟩ : MulAction.orbitRel A Δ (x.1 ω₁) ω₁ := Quotient.exact' hA_eq
          let S := MulAction.stabilizer (Equiv.Perm Δ) ω₁
          have hu_mem : a.1⁻¹ * b.1 ∈ S := by
            rw [MulAction.mem_stabilizer_iff]
            change a.1⁻¹ (b.1 ω₁) = ω₁
            have hb' : b.1 ω₁ = x.1 ω₁ := hb
            have ha' : a.1 ω₁ = x.1 ω₁ := ha
            have hinv : a.1⁻¹ (a.1 ω₁) = ω₁ := a.1.symm_apply_apply ω₁
            rw [hb', ← ha', hinv]
          have hcomm_ab : Commute a.1⁻¹ b.1 := hAB_comm a.1⁻¹ (inv_mem a.2) b.1 b.2
          have ha_pv : (a⁻¹ : A) ^ (p ^ v) = 1 := by rw [← hA_card]; exact pow_card_eq_one'
          have ha1_pv : (a.1⁻¹) ^ (p ^ v) = 1 := congrArg Subtype.val ha_pv
          have hb_pv_mem : b.1 ^ (p ^ v) ∈ S := by
            have h1 : (a.1⁻¹ * b.1) ^ (p ^ v) ∈ S := S.pow_mem hu_mem (p ^ v)
            rwa [hcomm_ab.mul_pow, ha1_pv, one_mul] at h1
          have hb_m : (b : B) ^ m = 1 := by rw [← hB_card]; exact pow_card_eq_one'
          have hb1_m : b.1 ^ m = 1 := congrArg Subtype.val hb_m
          have hb_mem_S : b.1 ∈ S := by
            have hbez := Nat.gcd_eq_gcd_ab (p ^ v) m
            rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
            have hb_zpow : b.1 = (b.1 ^ (p ^ v)) ^ Nat.gcdA (p ^ v) m *
                (b.1 ^ m) ^ Nat.gcdB (p ^ v) m := by
              conv_lhs => rw [← zpow_one b.1, hbez, zpow_add, zpow_mul, zpow_natCast,
                zpow_mul, zpow_natCast]
            rw [hb_zpow, hb1_m, one_zpow, mul_one]
            exact S.zpow_mem hb_pv_mem _
          exact hb.symm.trans (MulAction.mem_stabilizer_iff.mp hb_mem_S)
        exact (Group.isNilpotent_congr (MonoidHom.ofInjective hΦ_inj)).mpr (Subgroup.isNilpotent _)

/-- A concrete permutation subgroup $G \le \mathrm{Sym}(\Omega)$ on a finite set $\Omega$ is
nilpotent if and only if its $2$-closure `twoClosure G Ω` is nilpotent. -/
theorem isNilpotent_iff_isNilpotent_twoClosure {Ω : Type*} [Finite Ω]
    (G : Subgroup (Equiv.Perm Ω)) :
    Group.IsNilpotent G ↔ Group.IsNilpotent (twoClosure G Ω) := by
  refine ⟨fun hnil ↦ ?_, fun h ↦
    (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe (subgroup_le_twoClosure G))).mp
      (Subgroup.isNilpotent _)⟩
  let _ := Fintype.ofFinite Ω
  let eFin : Ω ≃ Fin (Nat.card Ω) := (Fintype.equivFin Ω).trans
    (finCongr (Nat.card_eq_fintype_card (α := Ω)).symm)
  let eClosure := twoClosurePermEquivOfEquiv G eFin
  let G' : Subgroup (Equiv.Perm (Fin (Nat.card Ω))) := G.map eFin.permCongrHom.toMonoidHom
  have hG'_nil : Group.IsNilpotent G' :=
    Group.nilpotent_of_surjective _ (eFin.permCongrHom.toMonoidHom.subgroupMap_surjective G)
  have htwo_nil : Group.IsNilpotent (twoClosure G' (Fin (Nat.card Ω))) :=
    isNilpotent_twoClosure_type (Nat.card G') G' rfl hG'_nil
  exact (Group.isNilpotent_congr eClosure).mpr htwo_nil

/-- For any group $G$ acting faithfully on a finite set $\Omega$, $G$ is nilpotent if and only if
its $2$-closure `twoClosure G Ω` is nilpotent. -/
theorem isNilpotent_twoClosure_iff_of_faithful {G Ω : Type*} [Group G] [Finite Ω]
    [MulAction G Ω] [FaithfulSMul G Ω] :
    Group.IsNilpotent G ↔ Group.IsNilpotent (twoClosure G Ω) := by
  let G' : Subgroup (Equiv.Perm Ω) := (MulAction.toPermHom G Ω).range
  let e : G ≃* G' := MonoidHom.ofInjective (MulAction.toPerm_injective (α := G) (β := Ω))
  have htwo : twoClosure G Ω = twoClosure G' Ω := by
    ext x
    simp only [mem_twoClosure_iff]
    constructor
    · intro hx α β
      obtain ⟨g, h₁, h₂⟩ := hx α β
      exact ⟨⟨MulAction.toPerm g, ⟨g, rfl⟩⟩, h₁, h₂⟩
    · intro hx α β
      obtain ⟨⟨_, g, rfl⟩, h₁, h₂⟩ := hx α β
      exact ⟨g, h₁, h₂⟩
  rw [Group.isNilpotent_congr e, htwo]
  exact isNilpotent_iff_isNilpotent_twoClosure G'

end Papers.arxiv_2202_09765
