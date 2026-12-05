module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ammu E. Antony, Sathasivam K, Viji Z.
   Thomas, "Invariance of Schur multiplier, Bogomolov multiplier and the minimal number of
   generators under a variant of isoclinism", arXiv:2207.06005v1,
   https://arxiv.org/abs/2207.06005v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06005.Defs

/-!
# Invariance of the $q$-Bogomolov and $\widehat{q}$-Bogomolov Multipliers

Formalization of Antony, Sathasivam, and Thomas (`arXiv:2207.06005`, `AKTQBogo9.tex`, Section 4)
under standard Lean axioms: equivalence properties, quotient-lift and exact-sequence diagram,
invariance of $B_0^q(G)$ and $\widehat{B_0^q(G)}$, and separation witnesses.

## Main declarations

- `Papers.«arxiv-2207.06005».qCenter_le_hatQCenter`, `isQIsoclinic_{refl,symm,trans}`,
  `isHatQIsoclinic_{refl,symm,trans}`
- `Papers.«arxiv-2207.06005».bogomolovMultiplierMod_exact`,
  `Papers.«arxiv-2207.06005».hatBogomolovMultiplierMod_exact`
- `Papers.«arxiv-2207.06005».bogomolovMultiplierModMulEquivOfIsQIsoclinic`,
  `Papers.«arxiv-2207.06005».hatBogomolovMultiplierModMulEquivOfIsHatQIsoclinic`,
  `Papers.«arxiv-2207.06005».bogomolovMultiplierModMulEquivOfRelativeQIsoclinic`,
  `Papers.«arxiv-2207.06005».hatBogomolovMultiplierModMulEquivOfRelativeHatQIsoclinic`,
  `Papers.«arxiv-2207.06005».bogomolovMultiplierModMulEquivOfIsQExteriorIsoclinic`,
  `Papers.«arxiv-2207.06005».hatBogomolovMultiplierModMulEquivOfIsQExteriorIsoclinic`

## Source correspondence

- `AKTQBogo9.tex`, Section 4, lines 268–350.
-/

public section

namespace Papers.arxiv_2207_06005

open Subgroup Group.NonabelianTensorMod
open scoped commutatorElement

universe u v w

/-! ## 1. Equivalence Properties and $q = 0$ Identifications -/

section Equivalence

/-- Every element of $Z_q(G)$ lies in $\widehat{Z_q(G)}$. -/
theorem qCenter_le_hatQCenter (q : ℕ) (G : Type*) [Group G] : qCenter q G ≤ hatQCenter q G :=
  fun _ hg ↦ let ⟨hc, hd⟩ := mem_qCenter_iff.mp hg; mem_hatQCenter_iff.mpr ⟨hc, by
    have hm := commutingWedgeSubgroup_le_schurMultiplierMod q G hd
    rwa [mem_schurMultiplierMod_iff, etaHom_diagWedgeMod] at hm⟩

/-- At $q = 0$, `qCenter 0 G` coincides with `Subgroup.center G`. -/
@[simp] theorem qCenter_zero (G : Type*) [Group G] : qCenter 0 G = Subgroup.center G := by
  ext g; simp [mem_qCenter_iff, diagWedgeMod_zero_eq_one]

/-- At $q = 0$, `hatQCenter 0 G` coincides with `Subgroup.center G`. -/
@[simp] theorem hatQCenter_zero (G : Type*) [Group G] : hatQCenter 0 G = Subgroup.center G := by
  ext g; simp [mem_hatQCenter_iff, pow_zero]

/-- At $q = 0$, `commutingWedgePowSubgroup 0 G = commutingWedgeSubgroup 0 G`. -/
@[simp] theorem commutingWedgePowSubgroup_zero (G : Type*) [Group G] :
    commutingWedgePowSubgroup 0 G = commutingWedgeSubgroup 0 G := by
  refine le_antisymm ?_ (commutingWedgeSubgroup_le_commutingWedgePowSubgroup 0 G)
  rw [commutingWedgePowSubgroup_def, Subgroup.closure_le]; rintro _ (⟨_, _, h, rfl⟩ | ⟨_, -, rfl⟩)
  · exact wedgeMod_mem_commutingWedgeSubgroup h
  · rw [diagWedgeMod_zero_eq_one]; exact Subgroup.one_mem _

private abbrev RelCompat {q : ℕ} {G : Type u} {H : Type v} [Group G] [Group H]
    {A : Subgroup G} {B : Subgroup H} [A.Normal] [B.Normal] (α : (G ⧸ A) ≃* (H ⧸ B))
    (β : ↥(powCommutatorSubgroup q G) ≃* ↥(powCommutatorSubgroup q H)) : Prop :=
  ∀ (g₁ g₂ : G) (h₁ h₂ : H), α (g₁ : G ⧸ A) = (h₁ : H ⧸ B) → α (g₂ : G ⧸ A) = (h₂ : H ⧸ B) →
    (β ⟨⁅g₁, g₂⁆, commutatorElement_mem_powCommutatorSubgroup g₁ g₂⟩ : H) = ⁅h₁, h₂⁆ ∧
    (β ⟨g₁ ^ q, pow_mem_powCommutatorSubgroup g₁⟩ : H) = h₁ ^ q
private lemma compat_symm {q : ℕ} {G : Type u} {H : Type v} [Group G] [Group H]
    {A : Subgroup G} {B : Subgroup H} [A.Normal] [B.Normal] {α : (G ⧸ A) ≃* (H ⧸ B)}
    {β : ↥(powCommutatorSubgroup q G) ≃* ↥(powCommutatorSubgroup q H)} (hc : RelCompat α β) :
    RelCompat α.symm β.symm := fun h₁ h₂ g₁ g₂ ha₁ ha₂ ↦
  let ⟨c1, c2⟩ := hc g₁ g₂ h₁ h₂ (α.symm_apply_eq.mp ha₁).symm (α.symm_apply_eq.mp ha₂).symm
  ⟨congrArg Subtype.val (β.symm_apply_eq.mpr (Subtype.ext c1 : β ⟨⁅g₁, g₂⁆, _⟩ = _).symm),
   congrArg Subtype.val (β.symm_apply_eq.mpr (Subtype.ext c2 : β ⟨g₁ ^ q, _⟩ = _).symm)⟩
private lemma compat_trans {q : ℕ} {G : Type u} {H : Type v} {K : Type w} [Group G] [Group H]
    [Group K] {A : Subgroup G} {B : Subgroup H} {C : Subgroup K} [A.Normal] [B.Normal] [C.Normal]
    {α₁ : (G ⧸ A) ≃* (H ⧸ B)} {α₂ : (H ⧸ B) ≃* (K ⧸ C)}
    {β₁ : ↥(powCommutatorSubgroup q G) ≃* ↥(powCommutatorSubgroup q H)}
    {β₂ : ↥(powCommutatorSubgroup q H) ≃* ↥(powCommutatorSubgroup q K)}
    (hc₁ : RelCompat α₁ β₁) (hc₂ : RelCompat α₂ β₂) :
    RelCompat (α₁.trans α₂) (β₁.trans β₂) := fun g₁ g₂ k₁ k₂ ha₁ ha₂ ↦ by
  obtain ⟨h₁, hh₁⟩ := QuotientGroup.mk_surjective (α₁ (g₁ : G ⧸ A))
  obtain ⟨h₂, hh₂⟩ := QuotientGroup.mk_surjective (α₁ (g₂ : G ⧸ A))
  rw [MulEquiv.trans_apply, ← hh₁] at ha₁; rw [MulEquiv.trans_apply, ← hh₂] at ha₂
  obtain ⟨c1, p1⟩ := hc₁ g₁ g₂ h₁ h₂ hh₁.symm hh₂.symm; obtain ⟨c2, p2⟩ := hc₂ h₁ h₂ k₁ k₂ ha₁ ha₂
  exact ⟨by rw [MulEquiv.trans_apply, show β₁ ⟨⁅g₁, g₂⁆, _⟩ = ⟨⁅h₁, h₂⁆,
      commutatorElement_mem_powCommutatorSubgroup h₁ h₂⟩ from Subtype.ext c1, c2],
    by rw [MulEquiv.trans_apply, show β₁ ⟨g₁ ^ q, _⟩ = ⟨h₁ ^ q,
      pow_mem_powCommutatorSubgroup h₁⟩ from Subtype.ext p1, p2]⟩
private lemma compat_refl {q : ℕ} {G : Type u} [Group G] {A : Subgroup G} [A.Normal]
    (hA : A ≤ hatQCenter q G) : RelCompat (MulEquiv.refl (G ⧸ A))
      (MulEquiv.refl ↥(powCommutatorSubgroup q G)) := fun g₁ g₂ h₁ h₂ ha₁ ha₂ ↦ by
  obtain ⟨a, ha, rfl⟩ : ∃ a ∈ A, h₁ = g₁ * a := ⟨g₁⁻¹ * h₁, QuotientGroup.eq.mp ha₁, by group⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b ∈ A, h₂ = g₂ * b := ⟨g₂⁻¹ * h₂, QuotientGroup.eq.mp ha₂, by group⟩
  obtain ⟨hca, hpa⟩ := mem_hatQCenter_iff.mp (hA ha); have hac := Subgroup.mem_center_iff.mp hca
  have hbc := Subgroup.mem_center_iff.mp (mem_hatQCenter_iff.mp (hA hb)).1
  refine ⟨?_, by rw [Commute.mul_pow (hac g₁), hpa, mul_one]; rfl⟩
  calc ⁅g₁, g₂⁆ = g₁ * g₂ * (a * (a⁻¹ * g₁⁻¹)) * g₂⁻¹ := by group
    _ = g₁ * (a * g₂) * (b * (a⁻¹ * g₁⁻¹) * b⁻¹) * g₂⁻¹ := by rw [← hac g₂, ← hbc]; group
    _ = ⁅g₁ * a, g₂ * b⁆ := by simp only [commutatorElement_def, mul_inv_rev]; group

/-- Symmetry of relative $q$-isoclinism. -/
theorem IsRelativeQIsoclinic.symm {q : ℕ} {G : Type u} {H : Type v} [Group G] [Group H]
    {A : Subgroup G} {B : Subgroup H} (h : IsRelativeQIsoclinic q A B) :
    IsRelativeQIsoclinic q B A :=
  let ⟨hA, hB, hAn, hBn, α, β, hc⟩ := isRelativeQIsoclinic_iff.mp h
  isRelativeQIsoclinic_iff.mpr ⟨hB, hA, hBn, hAn, α.symm, β.symm, compat_symm hc⟩
/-- Symmetry of relative $\widehat{q}$-isoclinism. -/
theorem IsRelativeHatQIsoclinic.symm {q : ℕ} {G : Type u} {H : Type v} [Group G] [Group H]
    {A : Subgroup G} {B : Subgroup H} (h : IsRelativeHatQIsoclinic q A B) :
    IsRelativeHatQIsoclinic q B A :=
  let ⟨hA, hB, hAn, hBn, α, β, hc⟩ := isRelativeHatQIsoclinic_iff.mp h
  isRelativeHatQIsoclinic_iff.mpr ⟨hB, hA, hBn, hAn, α.symm, β.symm, compat_symm hc⟩
/-- Reflexivity of $q$-isoclinism. -/
theorem IsQIsoclinic.refl (q : ℕ) (G : Type u) [Group G] : IsQIsoclinic q G G :=
  isQIsoclinic_iff.mpr ⟨MulEquiv.refl _, MulEquiv.refl _, compat_refl (qCenter_le_hatQCenter q G)⟩
/-- Symmetry of $q$-isoclinism. -/
theorem IsQIsoclinic.symm {q : ℕ} {G : Type u} {H : Type v} [Group G] [Group H]
    (h : IsQIsoclinic q G H) : IsQIsoclinic q H G :=
  let ⟨α, β, hc⟩ := isQIsoclinic_iff.mp h; isQIsoclinic_iff.mpr ⟨α.symm, β.symm, compat_symm hc⟩
/-- Transitivity of $q$-isoclinism. -/
theorem IsQIsoclinic.trans {q : ℕ} {G : Type u} {H : Type v} {K : Type w} [Group G] [Group H]
    [Group K] (h₁ : IsQIsoclinic q G H) (h₂ : IsQIsoclinic q H K) : IsQIsoclinic q G K :=
  let ⟨α₁, β₁, hc₁⟩ := isQIsoclinic_iff.mp h₁; let ⟨α₂, β₂, hc₂⟩ := isQIsoclinic_iff.mp h₂
  isQIsoclinic_iff.mpr ⟨α₁.trans α₂, β₁.trans β₂, compat_trans hc₁ hc₂⟩
/-- Reflexivity of $\widehat{q}$-isoclinism. -/
theorem IsHatQIsoclinic.refl (q : ℕ) (G : Type u) [Group G] : IsHatQIsoclinic q G G :=
  isHatQIsoclinic_iff.mpr ⟨MulEquiv.refl _, MulEquiv.refl _, compat_refl le_rfl⟩
/-- Symmetry of $\widehat{q}$-isoclinism. -/
theorem IsHatQIsoclinic.symm {q : ℕ} {G : Type u} {H : Type v} [Group G] [Group H]
    (h : IsHatQIsoclinic q G H) : IsHatQIsoclinic q H G :=
  let ⟨α, β, hc⟩ := isHatQIsoclinic_iff.mp h
  isHatQIsoclinic_iff.mpr ⟨α.symm, β.symm, compat_symm hc⟩
/-- Transitivity of $\widehat{q}$-isoclinism. -/
theorem IsHatQIsoclinic.trans {q : ℕ} {G : Type u} {H : Type v} {K : Type w} [Group G] [Group H]
    [Group K] (h₁ : IsHatQIsoclinic q G H) (h₂ : IsHatQIsoclinic q H K) : IsHatQIsoclinic q G K :=
  let ⟨α₁, β₁, hc₁⟩ := isHatQIsoclinic_iff.mp h₁; let ⟨α₂, β₂, hc₂⟩ := isHatQIsoclinic_iff.mp h₂
  isHatQIsoclinic_iff.mpr ⟨α₁.trans α₂, β₁.trans β₂, compat_trans hc₁ hc₂⟩

end Equivalence

/-! ## 2. Unifying Quotient-Lift Construction -/

section QuotientLift
variable {q : ℕ} {G : Type u} {H : Type v} [Group G] [Group H]

private lemma mk'_wedge_one {N : Subgroup (NonabelianExteriorSquareMod q H)} [N.Normal]
    (hN : commutingWedgeSubgroup q H ≤ N) {x y : H} (hxy : ⁅x, y⁆ = 1) :
    QuotientGroup.mk' N (wedgeMod q x y) = 1 :=
  (QuotientGroup.mk'_apply N _).symm ▸
    (QuotientGroup.eq_one_iff _).mpr (hN (wedgeMod_mem_commutingWedgeSubgroup hxy))

section LiftHelpers
variable {A : Subgroup G} {B : Subgroup H}
private lemma mk'_wedge_eq {N : Subgroup (NonabelianExteriorSquareMod q H)} [N.Normal]
    (hN : commutingWedgeSubgroup q H ≤ N) (hBc : B ≤ Subgroup.center H) {h₁ h₂ k₁ k₂ : H}
    (hh : (h₁ : H ⧸ B) = h₂) (hk : (k₁ : H ⧸ B) = k₂) :
    QuotientGroup.mk' N (wedgeMod q h₁ k₁) = QuotientGroup.mk' N (wedgeMod q h₂ k₂) := by
  obtain ⟨a, ha, rfl⟩ : ∃ a ∈ B, h₁ = h₂ * a := ⟨h₂⁻¹ * h₁, QuotientGroup.eq.mp hh.symm, by group⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b ∈ B, k₁ = k₂ * b := ⟨k₂⁻¹ * k₁, QuotientGroup.eq.mp hk.symm, by group⟩
  have hac := Subgroup.mem_center_iff.mp (hBc ha); have hbc := Subgroup.mem_center_iff.mp (hBc hb)
  rw [hac h₂, wedgeMod_mul_left, ← hac h₂, mul_inv_cancel_right, ← hac _, mul_inv_cancel_right,
    map_mul, mk'_wedge_one hN (commutatorElement_eq_one_iff_mul_comm.mpr (hac _).symm), mul_one,
    hbc k₂, wedgeMod_mul_right, ← hbc k₂, mul_inv_cancel_right, ← hbc h₂, mul_inv_cancel_right,
    map_mul, mk'_wedge_one hN (commutatorElement_eq_one_iff_mul_comm.mpr (hbc h₂)), one_mul]
private lemma mk'_diag_eq {N : Subgroup (NonabelianExteriorSquareMod q H)} [N.Normal]
    (hN : commutingWedgeSubgroup q H ≤ N) (hBc : B ≤ Subgroup.center H)
    (hBd : ∀ b ∈ B, diagWedgeMod q b ∈ N) {h₁ h₂ : H} (hh : (h₁ : H ⧸ B) = h₂) :
    QuotientGroup.mk' N (diagWedgeMod q h₁) = QuotientGroup.mk' N (diagWedgeMod q h₂) := by
  obtain ⟨a, ha, rfl⟩ : ∃ a ∈ B, h₁ = h₂ * a := ⟨h₂⁻¹ * h₁, QuotientGroup.eq.mp hh.symm, by group⟩
  have hac := Subgroup.mem_center_iff.mp (hBc ha)
  have hci := Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (hBc ha))
  have hd : QuotientGroup.mk' N (diagWedgeMod q a) = 1 :=
    (QuotientGroup.mk'_apply N _).symm ▸ (QuotientGroup.eq_one_iff _).mpr (hBd a ha)
  rw [hac h₂, diagWedgeMod_mul, map_mul, map_mul, map_list_prod, hd, List.prod_eq_one fun _ hx ↦
    by rcases List.mem_map.mp hx with ⟨_, hx', rfl⟩; rcases List.mem_map.mp hx' with ⟨_, _, rfl⟩
       exact mk'_wedge_one hN (commutatorElement_eq_one_iff_mul_comm.mpr (hci _).symm),
    mul_one, one_mul]
variable [A.Normal] [B.Normal]
private noncomputable def liftToQuot (N : Subgroup (NonabelianExteriorSquareMod q H)) [N.Normal]
    (hN : commutingWedgeSubgroup q H ≤ N) (hBc : B ≤ Subgroup.center H)
    (hBd : ∀ b ∈ B, diagWedgeMod q b ∈ N) (α : (G ⧸ A) ≃* (H ⧸ B)) :
    NonabelianExteriorSquareMod q G →* (NonabelianExteriorSquareMod q H ⧸ N) :=
  liftExteriorMod q
    (fun g₁ g₂ : G ↦ QuotientGroup.mk' N
      (wedgeMod q (Quotient.out (α (g₁ : G ⧸ A))) (Quotient.out (α (g₂ : G ⧸ A)))))
    (fun g : G ↦ QuotientGroup.mk' N (diagWedgeMod q (Quotient.out (α (g : G ⧸ A))))) <| by
    let f : G → H := fun g ↦ Quotient.out (α (g : G ⧸ A))
    have hw : ∀ {x y : G} {h₁ h₂ : H}, (h₁ : H ⧸ B) = α (x : G ⧸ A) →
        (h₂ : H ⧸ B) = α (y : G ⧸ A) →
        QuotientGroup.mk' N (wedgeMod q (f x) (f y)) = QuotientGroup.mk' N (wedgeMod q h₁ h₂) :=
      fun hx hy ↦ mk'_wedge_eq hN hBc (by simp [f, hx]) (by simp [f, hy])
    have hd : ∀ {x : G} {h : H}, (h : H ⧸ B) = α (x : G ⧸ A) →
        QuotientGroup.mk' N (diagWedgeMod q (f x)) = QuotientGroup.mk' N (diagWedgeMod q h) :=
      fun hx ↦ mk'_diag_eq hN hBc hBd (by simp [f, hx])
    refine ⟨⟨fun g g₁ h ↦ ?_, fun g h h₁ ↦ ?_, fun g g₁ h₁ ↦ ?_, fun g g₁ ↦ ?_,
      fun g g₁ ↦ ?_, fun g h ↦ ?_, fun h0 g ↦ ?_⟩, fun g ↦ ?_⟩ <;> dsimp only
    · rw [hw (h₁ := f g * f g₁) (h₂ := f h) (by simp [f]) (by simp [f]), wedgeMod_mul_left,
        map_mul]; congr 1; exact (hw (by simp [f]) (by simp [f])).symm
    · rw [hw (h₁ := f g) (h₂ := f h * f h₁) (by simp [f]) (by simp [f]), wedgeMod_mul_right,
        map_mul]; congr 1; exact (hw (by simp [f]) (by simp [f])).symm
    · rw [← map_inv, ← map_mul, ← map_mul, diagWedgeMod_conj_wedgeMod]
      exact (hw (by simp) (by simp)).symm
    · rw [hd (h := f g * f g₁) (by simp [f]), diagWedgeMod_mul, map_mul, map_mul, map_list_prod,
        List.map_map]; congr 2
      exact congrArg List.prod
        (List.map_congr_left fun _ _ ↦ (hw (by simp [f]) (by simp [f])).symm)
    · rw [← map_commutatorElement, commutatorElement_diagWedgeMod]
      exact (hw (by simp) (by simp)).symm
    · rw [← map_pow, ← diagWedgeMod_commutator]; exact hd (by simp [commutatorElement_def])
    · subst h0; rw [diagWedgeMod_zero_eq_one, map_one]
    · rw [wedgeMod_self, map_one]
private lemma liftToQuot_wedge {N : Subgroup (NonabelianExteriorSquareMod q H)} [N.Normal]
    {hN : commutingWedgeSubgroup q H ≤ N} {hBc : B ≤ Subgroup.center H}
    {hBd : ∀ b ∈ B, diagWedgeMod q b ∈ N} {α : (G ⧸ A) ≃* (H ⧸ B)} {g₁ g₂ : G} {h₁ h₂ : H}
    (ha₁ : α (g₁ : G ⧸ A) = h₁) (ha₂ : α (g₂ : G ⧸ A) = h₂) :
    liftToQuot N hN hBc hBd α (wedgeMod q g₁ g₂) = QuotientGroup.mk' N (wedgeMod q h₁ h₂) :=
  (liftExteriorMod_wedgeMod ..).trans <| mk'_wedge_eq hN hBc
    ((Quotient.out_eq (α (g₁ : G ⧸ A))).trans ha₁) ((Quotient.out_eq (α (g₂ : G ⧸ A))).trans ha₂)
private lemma liftToQuot_diag {N : Subgroup (NonabelianExteriorSquareMod q H)} [N.Normal]
    {hN : commutingWedgeSubgroup q H ≤ N} {hBc : B ≤ Subgroup.center H}
    {hBd : ∀ b ∈ B, diagWedgeMod q b ∈ N} {α : (G ⧸ A) ≃* (H ⧸ B)} {g : G} {h : H}
    (ha : α (g : G ⧸ A) = h) :
    liftToQuot N hN hBc hBd α (diagWedgeMod q g) = QuotientGroup.mk' N (diagWedgeMod q h) :=
  (liftExteriorMod_diagWedgeMod ..).trans <|
    mk'_diag_eq hN hBc hBd ((Quotient.out_eq (α (g : G ⧸ A))).trans ha)
private lemma commutingWedge_le_ker {N : Subgroup (NonabelianExteriorSquareMod q H)} [N.Normal]
    {hN : commutingWedgeSubgroup q H ≤ N} {hBc : B ≤ Subgroup.center H}
    {hBd : ∀ b ∈ B, diagWedgeMod q b ∈ N} {α : (G ⧸ A) ≃* (H ⧸ B)}
    {β : ↥(powCommutatorSubgroup q G) ≃* ↥(powCommutatorSubgroup q H)} (hc : RelCompat α β) :
    commutingWedgeSubgroup q G ≤ (liftToQuot N hN hBc hBd α).ker := by
  rw [commutingWedgeSubgroup_def, Subgroup.closure_le]; rintro _ ⟨g₁, g₂, hg, rfl⟩
  have h₁ := (Quotient.out_eq (α (g₁ : G ⧸ A))).symm
  have h₂ := (Quotient.out_eq (α (g₂ : G ⧸ A))).symm
  have h1 := (hc g₁ g₂ _ _ h₁ h₂).1
  rw [show (⟨⁅g₁, g₂⁆, _⟩ : ↥(powCommutatorSubgroup q G)) = 1 from Subtype.ext hg, map_one,
    OneMemClass.coe_one] at h1
  rw [SetLike.mem_coe, MonoidHom.mem_ker, liftToQuot_wedge h₁ h₂]; exact mk'_wedge_one hN h1.symm
private lemma commutingWedgePow_le_ker {N : Subgroup (NonabelianExteriorSquareMod q H)} [N.Normal]
    {hN : commutingWedgeSubgroup q H ≤ N} {hBc : B ≤ Subgroup.center H}
    {hBd : ∀ b ∈ B, diagWedgeMod q b ∈ N} (hNp : ∀ h : H, h ^ q = 1 → diagWedgeMod q h ∈ N)
    {α : (G ⧸ A) ≃* (H ⧸ B)} {β : ↥(powCommutatorSubgroup q G) ≃* ↥(powCommutatorSubgroup q H)}
    (hc : RelCompat α β) : commutingWedgePowSubgroup q G ≤ (liftToQuot N hN hBc hBd α).ker := by
  rw [commutingWedgePowSubgroup_def, Subgroup.closure_le]
  rintro _ (⟨g₁, g₂, hg, rfl⟩ | ⟨g, hg, rfl⟩)
  · exact commutingWedge_le_ker hc (wedgeMod_mem_commutingWedgeSubgroup hg)
  · have ha := (Quotient.out_eq (α (g : G ⧸ A))).symm; have h2 := (hc g g _ _ ha ha).2
    rw [show (⟨g ^ q, _⟩ : ↥(powCommutatorSubgroup q G)) = 1 from Subtype.ext hg, map_one,
      OneMemClass.coe_one] at h2
    rw [SetLike.mem_coe, MonoidHom.mem_ker, liftToQuot_diag ha, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]; exact hNp _ h2.symm
end LiftHelpers
section QuotEquiv
variable {A : Subgroup G} {B : Subgroup H} [A.Normal] [B.Normal]
  (M : Subgroup (NonabelianExteriorSquareMod q G)) [M.Normal]
  (N : Subgroup (NonabelianExteriorSquareMod q H)) [N.Normal]
  (hMG : commutingWedgeSubgroup q G ≤ M) (hAc : A ≤ Subgroup.center G)
  (hAd : ∀ a ∈ A, diagWedgeMod q a ∈ M) (hNH : commutingWedgeSubgroup q H ≤ N)
  (hBc : B ≤ Subgroup.center H) (hBd : ∀ b ∈ B, diagWedgeMod q b ∈ N) (α : (G ⧸ A) ≃* (H ⧸ B))
private lemma quotientExteriorMod_comp_id (hNk : N ≤ (liftToQuot M hMG hAc hAd α.symm).ker) :
    (QuotientGroup.lift N (liftToQuot M hMG hAc hAd α.symm) hNk).comp
      (liftToQuot N hNH hBc hBd α) = QuotientGroup.mk' M := by
  refine exteriorMod_hom_ext (fun g₁ g₂ ↦ ?_) (fun g ↦ ?_)
  · have h₁ := (Quotient.out_eq (α (g₁ : G ⧸ A))).symm
    have h₂ := (Quotient.out_eq (α (g₂ : G ⧸ A))).symm
    rw [MonoidHom.comp_apply, liftToQuot_wedge h₁ h₂, QuotientGroup.mk'_apply,
      QuotientGroup.lift_mk', liftToQuot_wedge (α.symm_apply_eq.mpr h₁.symm)
        (α.symm_apply_eq.mpr h₂.symm)]
  · have h := (Quotient.out_eq (α (g : G ⧸ A))).symm
    rw [MonoidHom.comp_apply, liftToQuot_diag h, QuotientGroup.mk'_apply, QuotientGroup.lift_mk',
      liftToQuot_diag (α.symm_apply_eq.mpr h.symm)]
private noncomputable def quotientExteriorModMulEquiv
    (hMk : M ≤ (liftToQuot N hNH hBc hBd α).ker)
    (hNk : N ≤ (liftToQuot M hMG hAc hAd α.symm).ker) :
    (NonabelianExteriorSquareMod q G ⧸ M) ≃* (NonabelianExteriorSquareMod q H ⧸ N) where
  toFun := QuotientGroup.lift M (liftToQuot N hNH hBc hBd α) hMk
  invFun := QuotientGroup.lift N (liftToQuot M hMG hAc hAd α.symm) hNk
  left_inv x := let ⟨t, ht⟩ := QuotientGroup.mk'_surjective M x; ht ▸ DFunLike.congr_fun
    (quotientExteriorMod_comp_id M N hMG hAc hAd hNH hBc hBd α hNk) t
  right_inv y := let ⟨s, hs⟩ := QuotientGroup.mk'_surjective N y; hs ▸ DFunLike.congr_fun
    (quotientExteriorMod_comp_id N M hNH hBc hBd hMG hAc hAd α.symm hMk) s
  map_mul' := map_mul _
private lemma quotientExteriorMod_mk' (hMk : M ≤ (liftToQuot N hNH hBc hBd α).ker)
    (hNk : N ≤ (liftToQuot M hMG hAc hAd α.symm).ker) (x : NonabelianExteriorSquareMod q G) :
    quotientExteriorModMulEquiv M N hMG hAc hAd hNH hBc hBd α hMk hNk (QuotientGroup.mk' M x) =
      liftToQuot N hNH hBc hBd α x := by
  dsimp only [quotientExteriorModMulEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  exact QuotientGroup.lift_mk' M hMk x
end QuotEquiv
end QuotientLift
/-! ## 3. Exact Sequence, Commutative Diagram, and Kernel Identification -/

section ExactSequence
/-- Descended boundary map `(G ∧^q G) / M →* G^q [G, G]` for `M ≤ schurMultiplierMod q G`. -/
def etaBar (q : ℕ) {G : Type u} [Group G] (M : Subgroup (NonabelianExteriorSquareMod q G))
    [M.Normal] (hM : M ≤ schurMultiplierMod q G) :
    (NonabelianExteriorSquareMod q G ⧸ M) →* ↥(powCommutatorSubgroup q G) :=
  QuotientGroup.lift M (etaHomToPowCommutator q G) fun _ hx ↦
    (ker_etaHomToPowCommutator (q := q) (G := G)).symm ▸ hM hx
/-- Evaluation of `etaBar` on quotient cosets. -/
@[simp, grind =] theorem etaBar_mk {q : ℕ} {G : Type u} [Group G]
    (M : Subgroup (NonabelianExteriorSquareMod q G)) [M.Normal]
    (hM : M ≤ schurMultiplierMod q G) (x : NonabelianExteriorSquareMod q G) :
    etaBar q M hM (x : NonabelianExteriorSquareMod q G ⧸ M) = etaHomToPowCommutator q G x := by
  rfl
/-- Surjectivity of `etaBar`. -/
theorem etaBar_surjective {q : ℕ} {G : Type u} [Group G]
    (M : Subgroup (NonabelianExteriorSquareMod q G)) [M.Normal]
    (hM : M ≤ schurMultiplierMod q G) : Function.Surjective (etaBar q M hM) := fun y ↦
  let ⟨x, hx⟩ := etaHomToPowCommutator_surjective y
  ⟨(x : NonabelianExteriorSquareMod q G ⧸ M), (etaBar_mk M hM x).trans hx⟩
/-- Canonical inclusion `M^q(G) / M →* (G ∧^q G) / M`. -/
def inclSchurQuot (q : ℕ) {G : Type u} [Group G]
    (M : Subgroup (NonabelianExteriorSquareMod q G)) [M.Normal] :
    (↥(schurMultiplierMod q G) ⧸ M.subgroupOf (schurMultiplierMod q G)) →*
      (NonabelianExteriorSquareMod q G ⧸ M) :=
  QuotientGroup.lift (M.subgroupOf (schurMultiplierMod q G))
    ((QuotientGroup.mk' M).comp (schurMultiplierMod q G).subtype) fun _ hx ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hx
/-- Evaluation of `inclSchurQuot` on cosets of `M^q(G)`. -/
@[simp, grind =] theorem inclSchurQuot_mk {q : ℕ} {G : Type u} [Group G]
    (M : Subgroup (NonabelianExteriorSquareMod q G)) [M.Normal] (x : ↥(schurMultiplierMod q G)) :
    inclSchurQuot q M (x : ↥(schurMultiplierMod q G) ⧸ M.subgroupOf (schurMultiplierMod q G)) =
      (x.1 : NonabelianExteriorSquareMod q G ⧸ M) := by rfl
/-- Injectivity of `inclSchurQuot`. -/
theorem inclSchurQuot_injective {q : ℕ} {G : Type u} [Group G]
    (M : Subgroup (NonabelianExteriorSquareMod q G)) [M.Normal] :
    Function.Injective (inclSchurQuot q M) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro y hy
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  rw [MonoidHom.mem_ker, inclSchurQuot_mk, QuotientGroup.eq_one_iff] at hy
  rwa [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
/-- Exactness at the middle term: `range (inclSchurQuot q M) = ker (etaBar q M hM)`. -/
theorem range_inclSchurQuot_eq_ker_etaBar {q : ℕ} {G : Type u} [Group G]
    (M : Subgroup (NonabelianExteriorSquareMod q G)) [M.Normal]
    (hM : M ≤ schurMultiplierMod q G) : (inclSchurQuot q M).range = (etaBar q M hM).ker := by
  ext z; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
  rw [MonoidHom.mem_range, MonoidHom.mem_ker, etaBar_mk]; constructor
  · rintro ⟨w, hw⟩; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective w
    rw [inclSchurQuot_mk, QuotientGroup.eq] at hw
    have hx : x ∈ schurMultiplierMod q G := by simpa using Subgroup.mul_mem _ u.2 (hM hw)
    rwa [← ker_etaHomToPowCommutator] at hx
  · intro hx; have hx' : x ∈ schurMultiplierMod q G :=
      (ker_etaHomToPowCommutator (q := q) (G := G)).symm ▸ hx
    exact ⟨((⟨x, hx'⟩ : ↥(schurMultiplierMod q G)) : _ ⧸ _), inclSchurQuot_mk M ⟨x, hx'⟩⟩
private noncomputable def schurQuotMulEquivKerEtaBar {q : ℕ} {G : Type u} [Group G]
    (M : Subgroup (NonabelianExteriorSquareMod q G)) [M.Normal]
    (hM : M ≤ schurMultiplierMod q G) :
    (↥(schurMultiplierMod q G) ⧸ M.subgroupOf (schurMultiplierMod q G)) ≃* ↥(etaBar q M hM).ker :=
  MulEquiv.ofBijective ((inclSchurQuot q M).codRestrict (etaBar q M hM).ker fun y ↦
      (range_inclSchurQuot_eq_ker_etaBar M hM).symm ▸ ⟨y, rfl⟩)
    ⟨fun _ _ h ↦ inclSchurQuot_injective M (congrArg Subtype.val h), fun ⟨_, hz⟩ ↦
      let ⟨y, hy⟩ := ((range_inclSchurQuot_eq_ker_etaBar M hM).symm ▸ hz :
        _ ∈ (inclSchurQuot q M).range); ⟨y, Subtype.ext hy⟩⟩
/-- Descended boundary map `(G ∧^q G) / M_0^q(G) →* G^q [G, G]`. -/
def etaBarCommuting (q : ℕ) (G : Type u) [Group G] :
    (NonabelianExteriorSquareMod q G ⧸ commutingWedgeSubgroup q G) →*
      ↥(powCommutatorSubgroup q G) :=
  etaBar q _ (commutingWedgeSubgroup_le_schurMultiplierMod q G)
/-- Evaluation of `etaBarCommuting`. -/
@[simp] theorem etaBarCommuting_apply (q : ℕ) (G : Type u) [Group G]
    (x : NonabelianExteriorSquareMod q G ⧸ commutingWedgeSubgroup q G) :
    etaBarCommuting q G x =
      etaBar q _ (commutingWedgeSubgroup_le_schurMultiplierMod q G) x := by rfl
/-- Descended boundary map `(G ∧^q G) / \widehat{M_0^q(G)} →* G^q [G, G]`. -/
def etaBarCommutingPow (q : ℕ) (G : Type u) [Group G] :
    (NonabelianExteriorSquareMod q G ⧸ commutingWedgePowSubgroup q G) →*
      ↥(powCommutatorSubgroup q G) :=
  etaBar q _ (commutingWedgePowSubgroup_le_schurMultiplierMod q G)
/-- Evaluation of `etaBarCommutingPow`. -/
@[simp] theorem etaBarCommutingPow_apply (q : ℕ) (G : Type u) [Group G]
    (x : NonabelianExteriorSquareMod q G ⧸ commutingWedgePowSubgroup q G) :
    etaBarCommutingPow q G x =
      etaBar q _ (commutingWedgePowSubgroup_le_schurMultiplierMod q G) x := by rfl
/-- Canonical inclusion `B_0^q(G) →* (G ∧^q G) / M_0^q(G)`. -/
def inclBogomolovMultiplierMod (q : ℕ) (G : Type u) [Group G] :
    bogomolovMultiplierMod q G →*
      (NonabelianExteriorSquareMod q G ⧸ commutingWedgeSubgroup q G) := inclSchurQuot q _
/-- Evaluation of `inclBogomolovMultiplierMod`. -/
@[simp] theorem inclBogomolovMultiplierMod_apply (q : ℕ) (G : Type u) [Group G]
    (x : bogomolovMultiplierMod q G) :
    inclBogomolovMultiplierMod q G x = inclSchurQuot q (commutingWedgeSubgroup q G) x := by rfl
/-- Canonical inclusion `\widehat{B_0^q(G)} →* (G ∧^q G) / \widehat{M_0^q(G)}`. -/
def inclHatBogomolovMultiplierMod (q : ℕ) (G : Type u) [Group G] :
    hatBogomolovMultiplierMod q G →*
      (NonabelianExteriorSquareMod q G ⧸ commutingWedgePowSubgroup q G) := inclSchurQuot q _
/-- Evaluation of `inclHatBogomolovMultiplierMod`. -/
@[simp] theorem inclHatBogomolovMultiplierMod_apply (q : ℕ) (G : Type u) [Group G]
    (x : hatBogomolovMultiplierMod q G) :
    inclHatBogomolovMultiplierMod q G x =
      inclSchurQuot q (commutingWedgePowSubgroup q G) x := by rfl
/-- Short exact sequence `1 → B_0^q(G) → (G ∧^q G) / M_0^q(G) → G^q [G, G] → 1`. -/
theorem bogomolovMultiplierMod_exact (q : ℕ) (G : Type u) [Group G] :
    Function.Injective (inclBogomolovMultiplierMod q G) ∧
      (inclBogomolovMultiplierMod q G).range = (etaBarCommuting q G).ker ∧
      Function.Surjective (etaBarCommuting q G) :=
  ⟨inclSchurQuot_injective _, range_inclSchurQuot_eq_ker_etaBar _ _, etaBar_surjective _ _⟩
/-- Short exact sequence
`1 → \widehat{B_0^q(G)} → (G ∧^q G) / \widehat{M_0^q(G)} → G^q [G, G] → 1`. -/
theorem hatBogomolovMultiplierMod_exact (q : ℕ) (G : Type u) [Group G] :
    Function.Injective (inclHatBogomolovMultiplierMod q G) ∧
      (inclHatBogomolovMultiplierMod q G).range = (etaBarCommutingPow q G).ker ∧
      Function.Surjective (etaBarCommutingPow q G) :=
  ⟨inclSchurQuot_injective _, range_inclSchurQuot_eq_ker_etaBar _ _, etaBar_surjective _ _⟩
section DiagramInternal
private lemma etaHomToPowCommutator_wedge {q : ℕ} {G : Type*} [Group G] (g₁ g₂ : G) :
    etaHomToPowCommutator q G (wedgeMod q g₁ g₂) =
      ⟨⁅g₁, g₂⁆, commutatorElement_mem_powCommutatorSubgroup g₁ g₂⟩ :=
  Subtype.ext ((coe_etaHomToPowCommutator_apply _).trans (etaHom_wedgeMod g₁ g₂))
private lemma etaHomToPowCommutator_diag {q : ℕ} {G : Type*} [Group G] (g : G) :
    etaHomToPowCommutator q G (diagWedgeMod q g) = ⟨g ^ q, pow_mem_powCommutatorSubgroup g⟩ :=
  Subtype.ext ((coe_etaHomToPowCommutator_apply _).trans (etaHom_diagWedgeMod g))
variable {q : ℕ} {G : Type u} {H : Type v} [Group G] [Group H] {A : Subgroup G} {B : Subgroup H}
  [A.Normal] [B.Normal]
private lemma etaBar_comp_quotientExteriorModMulEquiv
    {M : Subgroup (NonabelianExteriorSquareMod q G)} [M.Normal]
    {N : Subgroup (NonabelianExteriorSquareMod q H)} [N.Normal]
    {hMl : M ≤ schurMultiplierMod q G} {hNl : N ≤ schurMultiplierMod q H}
    {hMG : commutingWedgeSubgroup q G ≤ M} {hAc : A ≤ Subgroup.center G}
    {hAd : ∀ a ∈ A, diagWedgeMod q a ∈ M} {hNH : commutingWedgeSubgroup q H ≤ N}
    {hBc : B ≤ Subgroup.center H} {hBd : ∀ b ∈ B, diagWedgeMod q b ∈ N} {α : (G ⧸ A) ≃* (H ⧸ B)}
    {β : ↥(powCommutatorSubgroup q G) ≃* ↥(powCommutatorSubgroup q H)} (hc : RelCompat α β)
    {hMk : M ≤ (liftToQuot N hNH hBc hBd α).ker}
    {hNk : N ≤ (liftToQuot M hMG hAc hAd α.symm).ker} :
    (etaBar q N hNl).comp (quotientExteriorModMulEquiv M N hMG hAc hAd hNH hBc hBd α
        hMk hNk).toMonoidHom = β.toMonoidHom.comp (etaBar q M hMl) := by
  refine MonoidHom.ext fun z ↦ ?_; obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective M z
  change (((etaBar q N hNl).comp _).comp (QuotientGroup.mk' M)) t =
    ((β.toMonoidHom.comp (etaBar q M hMl)).comp (QuotientGroup.mk' M)) t
  refine DFunLike.congr_fun (exteriorMod_hom_ext (fun g₁ g₂ ↦ ?_) (fun g ↦ ?_)) t <;>
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, quotientExteriorMod_mk']
  · have h₁ := (Quotient.out_eq (α (g₁ : G ⧸ A))).symm
    have h₂ := (Quotient.out_eq (α (g₂ : G ⧸ A))).symm; rw [liftToQuot_wedge h₁ h₂]
    simp only [QuotientGroup.mk'_apply, etaBar_mk, etaHomToPowCommutator_wedge (G := G)]
    exact Subtype.ext <| by
      rw [coe_etaHomToPowCommutator_apply, etaHom_wedgeMod]; exact (hc g₁ g₂ _ _ h₁ h₂).1.symm
  · have h := (Quotient.out_eq (α (g : G ⧸ A))).symm; rw [liftToQuot_diag h]
    simp only [QuotientGroup.mk'_apply, etaBar_mk, etaHomToPowCommutator_diag (G := G)]
    exact Subtype.ext <| by
      rw [coe_etaHomToPowCommutator_apply, etaHom_diagWedgeMod]; exact (hc g g _ _ h h).2.symm
private noncomputable def quotientSchurMulEquivOfCompat
    (M : Subgroup (NonabelianExteriorSquareMod q G)) [M.Normal]
    (N : Subgroup (NonabelianExteriorSquareMod q H)) [N.Normal]
    (hMl : M ≤ schurMultiplierMod q G) (hNl : N ≤ schurMultiplierMod q H)
    (hMG : commutingWedgeSubgroup q G ≤ M) (hAc : A ≤ Subgroup.center G)
    (hAd : ∀ a ∈ A, diagWedgeMod q a ∈ M) (hNH : commutingWedgeSubgroup q H ≤ N)
    (hBc : B ≤ Subgroup.center H) (hBd : ∀ b ∈ B, diagWedgeMod q b ∈ N) (α : (G ⧸ A) ≃* (H ⧸ B))
    {β : ↥(powCommutatorSubgroup q G) ≃* ↥(powCommutatorSubgroup q H)} (hc : RelCompat α β)
    (hMk : M ≤ (liftToQuot N hNH hBc hBd α).ker)
    (hNk : N ≤ (liftToQuot M hMG hAc hAd α.symm).ker) :
    (↥(schurMultiplierMod q G) ⧸ M.subgroupOf (schurMultiplierMod q G)) ≃*
      (↥(schurMultiplierMod q H) ⧸ N.subgroupOf (schurMultiplierMod q H)) :=
  let eQ := quotientExteriorModMulEquiv M N hMG hAc hAd hNH hBc hBd α hMk hNk
  have hsq : (etaBar q N hNl).comp eQ.toMonoidHom = β.toMonoidHom.comp (etaBar q M hMl) :=
    etaBar_comp_quotientExteriorModMulEquiv hc
  let eK : ↥(etaBar q M hMl).ker ≃* ↥(etaBar q N hNl).ker :=
    { toFun := fun x ↦ ⟨eQ x.1, by
        change ((etaBar q N hNl).comp eQ.toMonoidHom) x.1 = 1
        rw [hsq, MonoidHom.comp_apply, x.2, map_one]⟩
      invFun := fun y ↦ ⟨eQ.symm y.1, by
        rw [MonoidHom.mem_ker]; apply β.injective
        change (β.toMonoidHom.comp (etaBar q M hMl)) (eQ.symm y.1) = β 1
        rw [← hsq, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, eQ.apply_symm_apply,
          y.2, map_one]⟩
      left_inv := fun x ↦ Subtype.ext (eQ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eQ.apply_symm_apply y.1)
      map_mul' := fun x₁ x₂ ↦ Subtype.ext (map_mul eQ x₁.1 x₂.1) }
  (schurQuotMulEquivKerEtaBar M hMl).trans (eK.trans (schurQuotMulEquivKerEtaBar N hNl).symm)
private lemma inclSchurQuot_comp_quotientSchurMulEquivOfCompat
    {M : Subgroup (NonabelianExteriorSquareMod q G)} [M.Normal]
    {N : Subgroup (NonabelianExteriorSquareMod q H)} [N.Normal]
    {hMl : M ≤ schurMultiplierMod q G} {hNl : N ≤ schurMultiplierMod q H}
    {hMG : commutingWedgeSubgroup q G ≤ M} {hAc : A ≤ Subgroup.center G}
    {hAd : ∀ a ∈ A, diagWedgeMod q a ∈ M} {hNH : commutingWedgeSubgroup q H ≤ N}
    {hBc : B ≤ Subgroup.center H} {hBd : ∀ b ∈ B, diagWedgeMod q b ∈ N} {α : (G ⧸ A) ≃* (H ⧸ B)}
    {β : ↥(powCommutatorSubgroup q G) ≃* ↥(powCommutatorSubgroup q H)} (hc : RelCompat α β)
    {hMk : M ≤ (liftToQuot N hNH hBc hBd α).ker}
    {hNk : N ≤ (liftToQuot M hMG hAc hAd α.symm).ker} :
    (quotientExteriorModMulEquiv M N hMG hAc hAd hNH hBc hBd α hMk hNk).toMonoidHom.comp
        (inclSchurQuot q M) = (inclSchurQuot q N).comp (quotientSchurMulEquivOfCompat M N hMl hNl
        hMG hAc hAd hNH hBc hBd α hc hMk hNk).toMonoidHom := by
  refine MonoidHom.ext fun y ↦ ?_
  dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, quotientSchurMulEquivOfCompat,
    MulEquiv.trans_apply]
  rw [show ∀ z : ↥(etaBar q N hNl).ker, inclSchurQuot q N
      ((schurQuotMulEquivKerEtaBar N hNl).symm z) = z.1 from
    fun z ↦ congrArg Subtype.val ((schurQuotMulEquivKerEtaBar N hNl).apply_symm_apply z)]; rfl
end DiagramInternal
end ExactSequence

/-! ## 4. Invariance of $B_0^q(G)$ and $\widehat{B_0^q(G)}$ -/

section MainTheorems
private lemma diag_mem_pow {q : ℕ} {G : Type*} [Group G] {A : Subgroup G}
    (hA : A ≤ hatQCenter q G) {a : G} (ha : a ∈ A) :
    diagWedgeMod q a ∈ commutingWedgePowSubgroup q G :=
  diagWedgeMod_mem_commutingWedgePowSubgroup (mem_hatQCenter_iff.mp (hA ha)).2
variable {q : ℕ} {G : Type u} {H : Type v} [Group G] [Group H]
private lemma commutingWedgePow_le_ker_hat {A : Subgroup G} {B : Subgroup H} [A.Normal] [B.Normal]
    {hBc : B ≤ Subgroup.center H}
    {hBd : ∀ b ∈ B, diagWedgeMod q b ∈ commutingWedgePowSubgroup q H}
    {α : (G ⧸ A) ≃* (H ⧸ B)} {β : ↥(powCommutatorSubgroup q G) ≃* ↥(powCommutatorSubgroup q H)}
    (hc : RelCompat α β) : commutingWedgePowSubgroup q G ≤ (liftToQuot
      (commutingWedgePowSubgroup q H) (commutingWedgeSubgroup_le_commutingWedgePowSubgroup q H)
      hBc hBd α).ker :=
  commutingWedgePow_le_ker (fun _ ↦ diagWedgeMod_mem_commutingWedgePowSubgroup) hc
section SubgroupsQ
variable {A : Subgroup G} {B : Subgroup H} [A.Normal] [B.Normal]
  (hA : A ≤ qCenter q G) (hB : B ≤ qCenter q H)
  (α : (G ⧸ A) ≃* (H ⧸ B)) (β : ↥(powCommutatorSubgroup q G) ≃* ↥(powCommutatorSubgroup q H))
  (hcompat : ∀ (g₁ g₂ : G) (h₁ h₂ : H), α (g₁ : G ⧸ A) = (h₁ : H ⧸ B) →
    α (g₂ : G ⧸ A) = (h₂ : H ⧸ B) →
    (β ⟨⁅g₁, g₂⁆, commutatorElement_mem_powCommutatorSubgroup g₁ g₂⟩ : H) = ⁅h₁, h₂⁆ ∧
    (β ⟨g₁ ^ q, pow_mem_powCommutatorSubgroup g₁⟩ : H) = h₁ ^ q)
/-- Induced isomorphism `(G ∧^q G) / M_0^q(G) ≃* (H ∧^q H) / M_0^q(H)`. -/
noncomputable def exteriorModQuotCommutingMulEquiv :
    (NonabelianExteriorSquareMod q G ⧸ commutingWedgeSubgroup q G) ≃*
      (NonabelianExteriorSquareMod q H ⧸ commutingWedgeSubgroup q H) :=
  quotientExteriorModMulEquiv _ _ le_rfl (hA.trans (qCenter_le_center q G))
    (fun _ ha ↦ (mem_qCenter_iff.mp (hA ha)).2) le_rfl (hB.trans (qCenter_le_center q H))
    (fun _ hb ↦ (mem_qCenter_iff.mp (hB hb)).2) α (commutingWedge_le_ker hcompat)
    (commutingWedge_le_ker (compat_symm hcompat))
/-- Constructive isomorphism $B_0^q(G) \simeq_* B_0^q(H)$ from subgroups of $Z_q$. -/
noncomputable def bogomolovMultiplierModMulEquivOfSubgroups :
    bogomolovMultiplierMod q G ≃* bogomolovMultiplierMod q H :=
  quotientSchurMulEquivOfCompat _ _ (commutingWedgeSubgroup_le_schurMultiplierMod q G)
    (commutingWedgeSubgroup_le_schurMultiplierMod q H) le_rfl (hA.trans (qCenter_le_center q G))
    (fun _ ha ↦ (mem_qCenter_iff.mp (hA ha)).2) le_rfl (hB.trans (qCenter_le_center q H))
    (fun _ hb ↦ (mem_qCenter_iff.mp (hB hb)).2) α hcompat (commutingWedge_le_ker hcompat)
    (commutingWedge_le_ker (compat_symm hcompat))
/-- Commutativity of the exact-sequence diagram for
`bogomolovMultiplierModMulEquivOfSubgroups`. -/
theorem bogomolovMultiplierModMulEquivOfSubgroups_comm :
    (exteriorModQuotCommutingMulEquiv hA hB α β hcompat).toMonoidHom.comp
        (inclBogomolovMultiplierMod q G) = (inclBogomolovMultiplierMod q H).comp
        (bogomolovMultiplierModMulEquivOfSubgroups hA hB α β hcompat).toMonoidHom ∧
    (etaBarCommuting q H).comp (exteriorModQuotCommutingMulEquiv hA hB α β hcompat).toMonoidHom =
      β.toMonoidHom.comp (etaBarCommuting q G) :=
  ⟨inclSchurQuot_comp_quotientSchurMulEquivOfCompat hcompat,
   etaBar_comp_quotientExteriorModMulEquiv hcompat⟩
end SubgroupsQ
section SubgroupsHatQ
variable {A : Subgroup G} {B : Subgroup H} [A.Normal] [B.Normal]
  (hA : A ≤ hatQCenter q G) (hB : B ≤ hatQCenter q H)
  (α : (G ⧸ A) ≃* (H ⧸ B)) (β : ↥(powCommutatorSubgroup q G) ≃* ↥(powCommutatorSubgroup q H))
  (hcompat : ∀ (g₁ g₂ : G) (h₁ h₂ : H), α (g₁ : G ⧸ A) = (h₁ : H ⧸ B) →
    α (g₂ : G ⧸ A) = (h₂ : H ⧸ B) →
    (β ⟨⁅g₁, g₂⁆, commutatorElement_mem_powCommutatorSubgroup g₁ g₂⟩ : H) = ⁅h₁, h₂⁆ ∧
    (β ⟨g₁ ^ q, pow_mem_powCommutatorSubgroup g₁⟩ : H) = h₁ ^ q)
/-- Induced isomorphism `(G ∧^q G) / \widehat{M_0^q(G)} ≃* (H ∧^q H) / \widehat{M_0^q(H)}`. -/
noncomputable def exteriorModQuotCommutingPowMulEquiv :
    (NonabelianExteriorSquareMod q G ⧸ commutingWedgePowSubgroup q G) ≃*
      (NonabelianExteriorSquareMod q H ⧸ commutingWedgePowSubgroup q H) :=
  quotientExteriorModMulEquiv _ _ (commutingWedgeSubgroup_le_commutingWedgePowSubgroup q G)
    (hA.trans (hatQCenter_le_center q G)) (fun _ ↦ diag_mem_pow hA)
    (commutingWedgeSubgroup_le_commutingWedgePowSubgroup q H)
    (hB.trans (hatQCenter_le_center q H)) (fun _ ↦ diag_mem_pow hB) α
    (commutingWedgePow_le_ker_hat hcompat) (commutingWedgePow_le_ker_hat (compat_symm hcompat))
/-- Constructive isomorphism $\widehat{B_0^q(G)} \simeq_* \widehat{B_0^q(H)}$ from subgroups of
$\widehat{Z_q}$. -/
noncomputable def hatBogomolovMultiplierModMulEquivOfSubgroups :
    hatBogomolovMultiplierMod q G ≃* hatBogomolovMultiplierMod q H :=
  quotientSchurMulEquivOfCompat _ _ (commutingWedgePowSubgroup_le_schurMultiplierMod q G)
    (commutingWedgePowSubgroup_le_schurMultiplierMod q H)
    (commutingWedgeSubgroup_le_commutingWedgePowSubgroup q G)
    (hA.trans (hatQCenter_le_center q G)) (fun _ ↦ diag_mem_pow hA)
    (commutingWedgeSubgroup_le_commutingWedgePowSubgroup q H)
    (hB.trans (hatQCenter_le_center q H)) (fun _ ↦ diag_mem_pow hB) α hcompat
    (commutingWedgePow_le_ker_hat hcompat) (commutingWedgePow_le_ker_hat (compat_symm hcompat))
/-- Commutativity of the exact-sequence diagram for
`hatBogomolovMultiplierModMulEquivOfSubgroups`. -/
theorem hatBogomolovMultiplierModMulEquivOfSubgroups_comm :
    (exteriorModQuotCommutingPowMulEquiv hA hB α β hcompat).toMonoidHom.comp
        (inclHatBogomolovMultiplierMod q G) = (inclHatBogomolovMultiplierMod q H).comp
        (hatBogomolovMultiplierModMulEquivOfSubgroups hA hB α β hcompat).toMonoidHom ∧
    (etaBarCommutingPow q H).comp
        (exteriorModQuotCommutingPowMulEquiv hA hB α β hcompat).toMonoidHom =
      β.toMonoidHom.comp (etaBarCommutingPow q G) :=
  ⟨inclSchurQuot_comp_quotientSchurMulEquivOfCompat hcompat,
   etaBar_comp_quotientExteriorModMulEquiv hcompat⟩
end SubgroupsHatQ
/-- Invariance of $B_0^q(G)$ under relative $q$-isoclinism. -/
theorem bogomolovMultiplierModMulEquivOfRelativeQIsoclinic {A : Subgroup G} {B : Subgroup H}
    (h : IsRelativeQIsoclinic q A B) :
    Nonempty (bogomolovMultiplierMod q G ≃* bogomolovMultiplierMod q H) :=
  let ⟨hA, hB, _, _, α, β, hc⟩ := isRelativeQIsoclinic_iff.mp h
  ⟨bogomolovMultiplierModMulEquivOfSubgroups hA hB α β hc⟩
/-- Invariance of $\widehat{B_0^q(G)}$ under relative $\widehat{q}$-isoclinism. -/
theorem hatBogomolovMultiplierModMulEquivOfRelativeHatQIsoclinic {A : Subgroup G} {B : Subgroup H}
    (h : IsRelativeHatQIsoclinic q A B) :
    Nonempty (hatBogomolovMultiplierMod q G ≃* hatBogomolovMultiplierMod q H) :=
  let ⟨hA, hB, _, _, α, β, hc⟩ := isRelativeHatQIsoclinic_iff.mp h
  ⟨hatBogomolovMultiplierModMulEquivOfSubgroups hA hB α β hc⟩
/-- Invariance of $B_0^q(G)$ under $q$-isoclinism. -/
theorem bogomolovMultiplierModMulEquivOfIsQIsoclinic (h : IsQIsoclinic q G H) :
    Nonempty (bogomolovMultiplierMod q G ≃* bogomolovMultiplierMod q H) :=
  bogomolovMultiplierModMulEquivOfRelativeQIsoclinic h.to_relative
/-- Invariance of $\widehat{B_0^q(G)}$ under $\widehat{q}$-isoclinism. -/
theorem hatBogomolovMultiplierModMulEquivOfIsHatQIsoclinic (h : IsHatQIsoclinic q G H) :
    Nonempty (hatBogomolovMultiplierMod q G ≃* hatBogomolovMultiplierMod q H) :=
  hatBogomolovMultiplierModMulEquivOfRelativeHatQIsoclinic h.to_relative
/-- Invariance of $B_0^q(G)$ under weak $q$-exterior isoclinism. -/
theorem bogomolovMultiplierModMulEquivOfIsWeakQExteriorIsoclinic
    (h : IsWeakQExteriorIsoclinic q G H) :
    Nonempty (bogomolovMultiplierMod q G ≃* bogomolovMultiplierMod q H) :=
  let ⟨_, _, hrel, _⟩ := h.to_relative; bogomolovMultiplierModMulEquivOfRelativeQIsoclinic hrel
/-- Invariance of $\widehat{B_0^q(G)}$ under weak $q$-exterior isoclinism. -/
theorem hatBogomolovMultiplierModMulEquivOfIsWeakQExteriorIsoclinic
    (h : IsWeakQExteriorIsoclinic q G H) :
    Nonempty (hatBogomolovMultiplierMod q G ≃* hatBogomolovMultiplierMod q H) :=
  let ⟨_, _, _, hrel⟩ := h.to_relative
  hatBogomolovMultiplierModMulEquivOfRelativeHatQIsoclinic hrel
/-- Invariance of $B_0^q(G)$ under $q$-exterior isoclinism. -/
theorem bogomolovMultiplierModMulEquivOfIsQExteriorIsoclinic (h : IsQExteriorIsoclinic q G H) :
    Nonempty (bogomolovMultiplierMod q G ≃* bogomolovMultiplierMod q H) :=
  bogomolovMultiplierModMulEquivOfIsWeakQExteriorIsoclinic h.to_weak
/-- Invariance of $\widehat{B_0^q(G)}$ under $q$-exterior isoclinism. -/
theorem hatBogomolovMultiplierModMulEquivOfIsQExteriorIsoclinic (h : IsQExteriorIsoclinic q G H) :
    Nonempty (hatBogomolovMultiplierMod q G ≃* hatBogomolovMultiplierMod q H) :=
  hatBogomolovMultiplierModMulEquivOfIsWeakQExteriorIsoclinic h.to_weak
end MainTheorems

/-! ## 5. Non-Vacuity and Separation Witnesses -/

section Witnesses
private lemma isExteriorModHom_const_one {q : ℕ} (hq : q ≠ 0) {G A : Type*} [Group G]
    [CommGroup A] (π : G →* A) : IsExteriorModHom q (fun _ _ : G ↦ (1 : A)) π :=
  ⟨⟨fun _ _ _ ↦ (mul_one 1).symm, fun _ _ _ ↦ (mul_one 1).symm, fun _ _ _ ↦ by simp,
    fun _ _ ↦ by rw [List.prod_eq_one fun _ h ↦ (List.mem_map.mp h).choose_spec.2.symm, mul_one,
      map_mul], fun _ _ ↦ by simp [commutatorElement_def],
    fun _ _ ↦ by simp [commutatorElement_def], fun h0 ↦ absurd h0 hq⟩, fun _ ↦ rfl⟩
private lemma commutingWedgeSubgroup_eq_bot_of_isCyclic {q : ℕ} {G : Type*} [Group G]
    [IsCyclic G] : commutingWedgeSubgroup q G = ⊥ := by
  rw [eq_bot_iff, commutingWedgeSubgroup_def, Subgroup.closure_le]; rintro _ ⟨x, y, _, rfl⟩
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (ha x)
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (ha y)
  simp [wedgeMod_zpow_left_of_commute ((Commute.refl a).zpow_right n),
    wedgeMod_zpow_right_of_commute (Commute.refl a)]

/-- On `Multiplicative (ZMod 4)` at `q = 2`, $B_0^2$ is nontrivial while $\widehat{B_0^2}$ is
trivial, and $Z_2 = \bot < \widehat{Z_2} < \top$. -/
theorem bogomolovMultiplierMod_and_hatBogomolov_two_zmod4_separation :
    Nontrivial (bogomolovMultiplierMod 2 (Multiplicative (ZMod 4))) ∧
      Subsingleton (hatBogomolovMultiplierMod 2 (Multiplicative (ZMod 4))) ∧
      qCenter 2 (Multiplicative (ZMod 4)) = ⊥ ∧ hatQCenter 2 (Multiplicative (ZMod 4)) ≠ ⊥ ∧
      hatQCenter 2 (Multiplicative (ZMod 4)) ≠ ⊤ := by
  let a2 : Multiplicative (ZMod 4) := Multiplicative.ofAdd 2
  let a1 : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  let φ := liftExteriorMod 2 (fun _ _ : Multiplicative (ZMod 4) ↦ (1 : Multiplicative (ZMod 4)))
    id (isExteriorModHom_const_one (by decide) (MonoidHom.id _))
  have ha2 : a2 ^ 2 = 1 := Multiplicative.toAdd.injective (by decide)
  have hmem : diagWedgeMod 2 a2 ∈ schurMultiplierMod 2 (Multiplicative (ZMod 4)) := by
    rw [mem_schurMultiplierMod_iff, etaHom_diagWedgeMod, ha2]
  refine ⟨⟨⟨QuotientGroup.mk ⟨diagWedgeMod 2 a2, hmem⟩, QuotientGroup.mk 1, fun h ↦ ?_⟩⟩,
    ⟨fun x y ↦ ?_⟩, ?_, ?_, ?_⟩
  · change QuotientGroup.mk (⟨diagWedgeMod 2 a2, hmem⟩ :
      ↥(schurMultiplierMod 2 (Multiplicative (ZMod 4)))) = QuotientGroup.mk 1 at h
    rw [QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff, Subgroup.mem_subgroupOf,
      commutingWedgeSubgroup_eq_bot_of_isCyclic, Subgroup.mem_bot] at h
    have hv := congrArg φ h; rw [liftExteriorMod_diagWedgeMod, map_one] at hv
    exact absurd (congrArg Multiplicative.toAdd hv) (by decide)
  · have hgen : Subgroup.zpowers (diagWedgeMod 2 a1) = ⊤ :=
      exteriorSquareMod_subgroup_eq_top (S := Subgroup.zpowers (diagWedgeMod 2 a1))
        (fun g h ↦ (commutingWedgeSubgroup_eq_bot_of_isCyclic (G := Multiplicative (ZMod 4)) ▸
          wedgeMod_mem_commutingWedgeSubgroup (q := 2) (commutatorElement_eq_one_iff_mul_comm.mpr
            (mul_comm g h)) : wedgeMod 2 g h ∈ (⊥ : Subgroup _)) ▸ Subgroup.one_mem _)
        (fun g ↦ by
          rw [show g = a1 ^ ((Multiplicative.toAdd g).val : ℤ) from
            Multiplicative.toAdd.injective (by simp [a1]), diagWedgeMod_zpow]
          exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _)
    have hle : schurMultiplierMod 2 (Multiplicative (ZMod 4)) ≤
        commutingWedgePowSubgroup 2 (Multiplicative (ZMod 4)) := fun t ht ↦ by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top t)
      rw [mem_schurMultiplierMod_iff, map_zpow, etaHom_diagWedgeMod] at ht
      obtain ⟨m, rfl⟩ : (2 : ℤ) ∣ k := Int.dvd_of_mul_dvd_mul_right (by decide)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd (k * 2) 4).mp <| by
          simpa [a1] using congrArg Multiplicative.toAdd ht)
      rw [zpow_mul, ← diagWedgeMod_zpow, show a1 ^ (2 : ℤ) = a2 from rfl]
      exact Subgroup.zpow_mem _ (diagWedgeMod_mem_commutingWedgePowSubgroup ha2) m
    exact Quotient.inductionOn₂ x y fun u v ↦ QuotientGroup.eq.mpr (hle (u⁻¹ * v).2)
  · rw [eq_bot_iff]; intro g hg
    rw [mem_qCenter_iff, commutingWedgeSubgroup_eq_bot_of_isCyclic, Subgroup.mem_bot] at hg
    exact Subgroup.mem_bot.mpr <| by
      have hv := congrArg φ hg.2; rwa [liftExteriorMod_diagWedgeMod, map_one] at hv
  · intro hb; have ha := mem_hatQCenter_iff.mpr
      ⟨Subgroup.mem_center_iff.mpr fun z ↦ mul_comm z a2, ha2⟩
    rw [hb, Subgroup.mem_bot] at ha; exact absurd (congrArg Multiplicative.toAdd ha) (by decide)
  · intro ht; have h2 := congrArg Multiplicative.toAdd (mem_hatQCenter_iff.mp (ht ▸ mem_top a1)).2
    simp only [a1, toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul] at h2; revert h2; decide
/-- On `DihedralGroup 4`, `qCenter 0` strictly contains `exteriorQPowerCenter 0 = ⊥`. -/
theorem qCenter_zero_dihedral4_ne_exteriorQPowerCenter :
    qCenter 0 (DihedralGroup 4) ≠ exteriorQPowerCenter 0 (DihedralGroup 4) := by
  intro heq
  have hr2 : DihedralGroup.r (2 : ZMod 4) ∈ Subgroup.center (DihedralGroup 4) := by
    rw [Subgroup.mem_center_iff]; rintro (i | i)
    · rw [DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_comm]
    · rw [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr,
        show i - (2 : ZMod 4) = 2 + i by revert i; decide, add_comm]
  have hmem := heq ▸ qCenter_zero (DihedralGroup 4) ▸ hr2
  rw [exteriorQPowerCenter_zero_eq_exteriorCenter, Group.exteriorCenter_dihedralGroup_four,
    Subgroup.mem_bot] at hmem; cases hmem
private lemma prod_compat_of_hatQCenter {q : ℕ} {G : Type u} {C : Type v} [Group G] [CommGroup C]
    {A : Subgroup G} {B : Subgroup (G × C)} [A.Normal] [B.Normal]
    (hA : A ≤ hatQCenter q G) (hB : B = A.prod (⊤ : Subgroup C)) (hcq : ∀ c : C, c ^ q = 1) :
    ∃ (α : (G ⧸ A) ≃* ((G × C) ⧸ B))
      (β : ↥(powCommutatorSubgroup q G) ≃* ↥(powCommutatorSubgroup q (G × C))),
      RelCompat α β := by
  let α : (G ⧸ A) ≃* ((G × C) ⧸ B) :=
    { toFun := QuotientGroup.lift A ((QuotientGroup.mk' B).comp (MonoidHom.inl G C)) fun _ ha ↦ by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.inl_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff, hB]; exact ⟨ha, mem_top 1⟩
      invFun := QuotientGroup.lift B ((QuotientGroup.mk' A).comp (MonoidHom.fst G C)) fun _ h ↦ by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.coe_fst, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff]; exact (hB ▸ h).1
      left_inv := Quotient.ind fun _ ↦ rfl
      right_inv := Quotient.ind fun ⟨_, _⟩ ↦ QuotientGroup.eq.mpr <| hB ▸ ⟨by simp, mem_top _⟩
      map_mul' := map_mul _ }
  have hpow : powCommutatorSubgroup q (G × C) =
      (powCommutatorSubgroup q G).prod (⊥ : Subgroup C) := by
    refine le_antisymm (powCommutatorSubgroup_def q (G × C) ▸ sup_le
      (Subgroup.agemo_le_iff.mpr fun ⟨g, c⟩ _ ↦ by
        rw [pow_one, Prod.pow_mk, hcq c]; exact ⟨pow_mem_powCommutatorSubgroup g, rfl⟩)
      (by rw [_root_.commutator_def, Subgroup.commutator_le]; rintro ⟨g₁, c₁⟩ - ⟨g₂, c₂⟩ -
          exact ⟨commutatorElement_mem_powCommutatorSubgroup g₁ g₂,
            commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm c₁ c₂)⟩)) fun ⟨x, c⟩ ⟨hx, hc⟩ ↦ ?_
    rcases Subgroup.mem_bot.mp hc with rfl
    exact (powCommutatorSubgroup_def q G ▸ sup_le (Subgroup.agemo_le_iff.mpr fun g _ ↦ by
        rw [pow_one, Subgroup.mem_comap, MonoidHom.inl_apply, ← one_pow q, ← Prod.pow_mk]
        exact pow_mem_powCommutatorSubgroup (g, 1))
      (by rw [_root_.commutator_def, Subgroup.commutator_le]; intro g₁ _ g₂ _
          simpa [commutatorElement_def] using
            commutatorElement_mem_powCommutatorSubgroup (q := q) (g₁, (1 : C)) (g₂, (1 : C))) :
      powCommutatorSubgroup q G ≤ (powCommutatorSubgroup q (G × C)).comap (MonoidHom.inl G C)) hx
  let β : ↥(powCommutatorSubgroup q G) ≃* ↥(powCommutatorSubgroup q (G × C)) :=
    { toFun := fun x ↦ ⟨(x.1, 1), hpow ▸ ⟨x.2, Subgroup.mem_bot.mpr rfl⟩⟩
      invFun := fun y ↦ ⟨y.1.1, (by rw [← hpow]; exact y.2 :
        y.1 ∈ (powCommutatorSubgroup q G).prod (⊥ : Subgroup C)).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ Subtype.ext (Prod.ext rfl (Subgroup.mem_bot.mp (by
        rw [← hpow]; exact y.2 : y.1 ∈ (powCommutatorSubgroup q G).prod (⊥ : Subgroup C)).2).symm)
      map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (mul_one 1).symm) }
  refine ⟨α, β, fun g₁ g₂ ⟨h₁, c₁⟩ ⟨h₂, c₂⟩ ha₁ ha₂ ↦ ?_⟩
  have hc := compat_refl hA g₁ g₂ h₁ h₂
    ((α.symm_apply_apply (g₁ : G ⧸ A)).symm.trans (congrArg α.symm ha₁))
    ((α.symm_apply_apply (g₂ : G ⧸ A)).symm.trans (congrArg α.symm ha₂))
  dsimp only [MulEquiv.refl_apply] at hc; exact ⟨by
    change (⁅g₁, g₂⁆, (1 : C)) = _; rw [hc.1]; simp [commutatorElement_def, mul_comm c₁ c₂],
    by change (g₁ ^ q, (1 : C)) = _; rw [hc.2, Prod.pow_mk, hcq c₁]⟩
/-- Non-isomorphic $0$-isoclinic pair `D_8` and `D_8 × C_2`, and $\widehat{2}$-isoclinic pair
`D_8` and `D_8 × C_2` with isomorphic $\widehat{B_0^2}$ and
`(1, ofAdd 1) ∈ \widehat{Z_2} \setminus Z_2`. -/
theorem isoclinism_dihedral4_prod_zmod2_witness :
    (IsQIsoclinic 0 (DihedralGroup 4) (DihedralGroup 4 × Multiplicative (ZMod 2)) ∧
      ¬ Nonempty (DihedralGroup 4 ≃* (DihedralGroup 4 × Multiplicative (ZMod 2)))) ∧
    (IsHatQIsoclinic 2 (DihedralGroup 4) (DihedralGroup 4 × Multiplicative (ZMod 2)) ∧
      Nonempty (hatBogomolovMultiplierMod 2 (DihedralGroup 4) ≃*
        hatBogomolovMultiplierMod 2 (DihedralGroup 4 × Multiplicative (ZMod 2))) ∧
      (1, Multiplicative.ofAdd (1 : ZMod 2)) ∈
        hatQCenter 2 (DihedralGroup 4 × Multiplicative (ZMod 2)) ∧
      (1, Multiplicative.ofAdd (1 : ZMod 2)) ∉
        qCenter 2 (DihedralGroup 4 × Multiplicative (ZMod 2))) := by
  have hz2 : ∀ z : Multiplicative (ZMod 2), z ^ 2 = 1 := fun z ↦ Multiplicative.toAdd.injective
    (by simp only [toAdd_pow, toAdd_one, nsmul_eq_mul]; revert z; decide)
  have hcen0 : qCenter 0 (DihedralGroup 4 × Multiplicative (ZMod 2)) =
      (qCenter 0 (DihedralGroup 4)).prod (⊤ : Subgroup (Multiplicative (ZMod 2))) := by
    rw [qCenter_zero, qCenter_zero]; ext ⟨g, c⟩
    simp only [Subgroup.mem_center_iff, mem_prod, mem_top, and_true]
    exact ⟨fun h a ↦ congrArg Prod.fst (h (a, 1)), fun hg ⟨a, d⟩ ↦ Prod.ext (hg a) (mul_comm d c)⟩
  have hcen2 : hatQCenter 2 (DihedralGroup 4 × Multiplicative (ZMod 2)) =
      (hatQCenter 2 (DihedralGroup 4)).prod (⊤ : Subgroup (Multiplicative (ZMod 2))) := by
    ext ⟨g, z⟩; rw [mem_hatQCenter_iff, mem_prod, mem_hatQCenter_iff]
    exact ⟨fun ⟨hc, hp⟩ ↦ ⟨⟨Subgroup.mem_center_iff.mpr fun a ↦ congrArg Prod.fst
        (Subgroup.mem_center_iff.mp hc (a, 1)), congrArg Prod.fst hp⟩, mem_top _⟩,
      fun ⟨⟨hg, hp⟩, _⟩ ↦ ⟨Subgroup.mem_center_iff.mpr fun ⟨a, d⟩ ↦
        Prod.ext (Subgroup.mem_center_iff.mp hg a) (mul_comm d z), Prod.ext hp (hz2 z)⟩⟩
  have hiso0 := isQIsoclinic_iff.mpr
    (prod_compat_of_hatQCenter (qCenter_le_hatQCenter 0 _) hcen0 fun _ ↦ pow_zero _)
  have hiso2 := isHatQIsoclinic_iff.mpr (prod_compat_of_hatQCenter le_rfl hcen2 hz2)
  refine ⟨⟨hiso0, ?_⟩, ⟨hiso2, hatBogomolovMultiplierModMulEquivOfIsHatQIsoclinic hiso2, ?_, ?_⟩⟩
  · rintro ⟨e⟩; have hc := Fintype.card_congr e.toEquiv; simp at hc
  · exact mem_hatQCenter_iff.mpr ⟨Subgroup.mem_center_iff.mpr fun ⟨_, z⟩ ↦ by
      simp [mul_comm z], Prod.ext (one_pow 2) (hz2 _)⟩
  · intro hmem; let φ := liftExteriorMod 2
      (fun _ _ : DihedralGroup 4 × Multiplicative (ZMod 2) ↦ (1 : Multiplicative (ZMod 2)))
      (MonoidHom.snd _ _) (isExteriorModHom_const_one (by decide) _)
    have hkill : commutingWedgeSubgroup 2 (DihedralGroup 4 × Multiplicative (ZMod 2)) ≤
        φ.ker := by
      rw [commutingWedgeSubgroup_def, Subgroup.closure_le]
      rintro _ ⟨x, y, _, rfl⟩; exact liftExteriorMod_wedgeMod _ _ _ x y
    have h1 : φ (diagWedgeMod 2 (1, Multiplicative.ofAdd (1 : ZMod 2))) = 1 :=
      hkill (mem_qCenter_iff.mp hmem).2; rw [liftExteriorMod_diagWedgeMod] at h1
    exact absurd (congrArg Multiplicative.toAdd h1) (by decide)
end Witnesses
end Papers.arxiv_2207_06005
