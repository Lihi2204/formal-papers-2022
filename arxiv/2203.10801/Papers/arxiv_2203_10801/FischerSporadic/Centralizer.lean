module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Gevorgyan, "Towards the standard
   Majorana representations of 3-transposition groups", arXiv:2203.10801,
   https://arxiv.org/abs/2203.10801. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteSimpleGroup.FischerTransposition.Defs
public import Papers.arxiv_2203_10801.Basic

import Mathlib.Tactic.FinCases

/-!
# Local Centralizer Chain Lifting and Projection Lemmas

This module proves the general 3-transposition local centralizer chain-lifting and projection
lemmas used in the proofs of Propositions 9, 10, 11, and Lemma 5 of `arXiv:2203.10801v1`.

## Main declarations

- `Papers.arxiv_2203_10801.isThreeTranspositionGroup_generatedDoubleCentralizer`
- `Papers.arxiv_2203_10801.not_mul_mem_of_not_commute`
- `Papers.arxiv_2203_10801.unique_centralizer_lift_of_not_commute`
- `Papers.arxiv_2203_10801.isTranspositionChain_doubleToSingleCentralizerQuot_iff`
- `Papers.arxiv_2203_10801.isTranspositionChain_centralizerQuot_init`
- `Papers.arxiv_2203_10801.prepend_two_to_centralizer_chain`
- `Papers.arxiv_2203_10801.lift_prepended_doubleCentralizer_chain`
- `Papers.arxiv_2203_10801.exists_cons_generatedDoubleCentralizer_of_commute`
-/

public section

namespace Papers.arxiv_2203_10801

section LocalCentralizerLemmas

/-- In any 3-transposition group `(G, D)`, the transposition-generated double centralizer
`generatedDoubleCentralizer G D d₁ d₂` is itself a 3-transposition group. -/
theorem isThreeTranspositionGroup_generatedDoubleCentralizer {G : Type*} [Group G] {D : Set G}
    (hG : IsThreeTranspositionGroup G D) (d₁ d₂ : G) :
    IsThreeTranspositionGroup (Group.generatedDoubleCentralizer G D d₁ d₂)
      (Group.generatedDoubleCentralizerSet D d₁ d₂) := by
  change PaperLib.Group.IsThreeTranspositionGroup _ _
  rw [PaperLib.Group.isThreeTranspositionGroup_iff, PaperLib.Group.isNTranspositionGroup_iff]
  refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Group.mem_generatedDoubleCentralizerSet_iff] at hx
    rw [← Subgroup.orderOf_coe]
    exact hG.orderOf_eq_two hx
  · intro g x hx
    rw [Group.mem_generatedDoubleCentralizerSet_iff] at hx ⊢
    exact hG.conj_mem g.1 hx
  · rw [eq_top_iff]
    intro x _
    have hx_cl : (x : G) ∈ Subgroup.closure
        {y : G | y ∈ D ∧ y ∈ Subgroup.centralizer ({d₁, d₂} : Set G)} :=
      Group.generatedDoubleCentralizer_def G D d₁ d₂ ▸ x.2
    exact Subgroup.closure_induction
      (p := fun y hy ↦ (⟨y, Group.generatedDoubleCentralizer_def G D d₁ d₂ ▸ hy⟩ :
        Group.generatedDoubleCentralizer G D d₁ d₂) ∈
        Subgroup.closure (Group.generatedDoubleCentralizerSet D d₁ d₂))
      (fun y hy ↦ Subgroup.subset_closure hy.1)
      (one_mem _)
      (fun _ _ _ _ ha hb ↦ mul_mem ha hb)
      (fun _ _ ha ↦ inv_mem ha) hx_cl
  · intro x₁ hx₁ x₂ hx₂
    rw [Group.mem_generatedDoubleCentralizerSet_iff] at hx₁ hx₂
    rw [← Subgroup.orderOf_coe]
    exact ⟨hG.orderOf_mul_pos hx₁ hx₂, hG.orderOf_mul_le hx₁ hx₂⟩

/-- In any 3-transposition group `(G, D)`, if `x₁, a, b ∈ D`, `x₁` commutes with both `a` and `b`,
and `¬ Commute a b`, then `x₁ * a ∉ D`. -/
theorem not_mul_mem_of_not_commute {G : Type*} [Group G] {D : Set G}
    (hG : IsThreeTranspositionGroup G D) {x₁ a b : G}
    (hx₁ : x₁ ∈ D) (ha : a ∈ D) (hb : b ∈ D)
    (hxa : Commute x₁ a) (hxb : Commute x₁ b) (hab : ¬ Commute a b) :
    x₁ * a ∉ D := by
  intro hxa_D
  have hnc : ¬ Commute (x₁ * a) b := fun hcomm ↦ hab (by
    have h1 : x₁ * (a * b) = x₁ * (b * a) := by
      calc x₁ * (a * b) = (x₁ * a) * b := (mul_assoc _ _ _).symm
        _ = b * (x₁ * a) := hcomm.eq
        _ = (b * x₁) * a := (mul_assoc _ _ _).symm
        _ = (x₁ * b) * a := by rw [hxb.symm.eq]
        _ = x₁ * (b * a) := mul_assoc _ _ _
    exact mul_left_cancel h1)
  have hpow3 : ((x₁ * a) * b) ^ 3 = 1 :=
    hG.pow_three_eq_one_of_not_commute hxa_D hb hnc
  have hab3 : (a * b) ^ 3 = 1 :=
    hG.pow_three_eq_one_of_not_commute ha hb hab
  have hx1_comm_ab : Commute x₁ (a * b) := hxa.mul_right hxb
  have hx1_eq1 : x₁ = 1 := by
    calc x₁ = x₁ * (x₁ ^ 2) * (a * b) ^ 3 := by
          rw [hG.sq_eq_one hx₁, hab3, mul_one, mul_one]
      _ = x₁ ^ 3 * (a * b) ^ 3 := by rw [← pow_succ']
      _ = (x₁ * (a * b)) ^ 3 := (hx1_comm_ab.mul_pow 3).symm
      _ = ((x₁ * a) * b) ^ 3 := by rw [mul_assoc]
      _ = 1 := hpow3
  exact hG.ne_one hx₁ hx1_eq1

/-- Unique lift in `D ∩ C_G(x₁)` of any coset in `C_G(x₁) ⧸ ⟨x₁⟩` having a non-commuting partner
in `D ∩ C_G(x₁)`. -/
theorem unique_centralizer_lift_of_not_commute {G : Type*} [Group G] {D : Set G}
    (hG : IsThreeTranspositionGroup G D) {x₁ : G} (hx₁ : x₁ ∈ D)
    {a a' b : Subgroup.centralizer ({x₁} : Set G)}
    (ha : (a : G) ∈ D) (ha' : (a' : G) ∈ D) (hb : (b : G) ∈ D)
    (hab : ¬ Commute (a : G) (b : G))
    (hmk : (QuotientGroup.mk' _ a : Group.transpositionCentralizerQuot G x₁) =
      QuotientGroup.mk' _ a') :
    a = a' := by
  let C := Subgroup.centralizer ({x₁} : Set G)
  let x₁C : C := ⟨x₁, Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
    rw [Set.mem_singleton_iff] at hy; subst y; rfl⟩
  have hx1_sq : x₁C ^ 2 = 1 := Subtype.ext (hG.sq_eq_one hx₁)
  have hmem : a⁻¹ * a' ∈ Subgroup.zpowers x₁C :=
    QuotientGroup.eq.mp hmk
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hpow : x₁C ^ n = x₁C ^ (n % 2) := by
    calc x₁C ^ n = x₁C ^ (2 * (n / 2) + n % 2) := by rw [Int.mul_ediv_add_emod]
      _ = (x₁C ^ 2) ^ (n / 2) * x₁C ^ (n % 2) := by rw [zpow_add, zpow_mul, zpow_ofNat]
      _ = x₁C ^ (n % 2) := by rw [hx1_sq, one_zpow, one_mul]
  rw [hpow] at hn
  rcases Int.emod_two_eq n with h0 | h1
  · rw [h0, zpow_zero] at hn
    exact inv_mul_eq_one.mp hn.symm
  · exfalso
    rw [h1, zpow_one] at hn
    have hcomm_x1a : Commute x₁ (a : G) := Subgroup.mem_centralizer_iff.mp a.2 x₁ rfl
    have hcomm_x1b : Commute x₁ (b : G) := Subgroup.mem_centralizer_iff.mp b.2 x₁ rfl
    have ha'_val : (a' : G) = x₁ * (a : G) := by
      have hval : (a : G)⁻¹ * (a' : G) = x₁ := congrArg Subtype.val hn.symm
      calc (a' : G) = (a : G) * ((a : G)⁻¹ * (a' : G)) := (mul_inv_cancel_left _ _).symm
        _ = (a : G) * x₁ := by rw [hval]
        _ = x₁ * (a : G) := hcomm_x1a.symm.eq
    exact not_mul_mem_of_not_commute hG hx₁ ha hb hcomm_x1a hcomm_x1b hab
      (by rw [← ha'_val]; exact ha')

/-- Equivalence form of `Group.isTranspositionChain_doubleToSingleCentralizerQuot` when all entries
already lie in `generatedDoubleCentralizerSet D d₁ d₂`. -/
theorem isTranspositionChain_doubleToSingleCentralizerQuot_iff {G : Type*} [Group G] {D : Set G}
    (hG : IsThreeTranspositionGroup G D) {d₁ d₂ : G} (hd₁ : d₁ ∈ D)
    (hnc : ¬ Commute d₁ d₂) {m : ℕ}
    {c : Fin m → Group.generatedDoubleCentralizer G D d₁ d₂}
    (hcD : ∀ i, c i ∈ Group.generatedDoubleCentralizerSet D d₁ d₂) :
    IsTranspositionChain (Group.transpositionCentralizerQuotSet D d₁)
        (fun i ↦ Group.doubleToSingleCentralizerQuot D d₁ d₂ (c i)) ↔
      IsTranspositionChain (Group.generatedDoubleCentralizerSet D d₁ d₂) c := by
  refine ⟨fun hq ↦ ⟨hcD, ?_, ?_⟩,
    Group.isTranspositionChain_doubleToSingleCentralizerQuot hG hd₁ hnc⟩
  · intro i j hij
    have hq_eq : (fun k ↦ Group.doubleToSingleCentralizerQuot D d₁ d₂ (c k)) i =
        (fun k ↦ Group.doubleToSingleCentralizerQuot D d₁ d₂ (c k)) j :=
      congrArg (Group.doubleToSingleCentralizerQuot D d₁ d₂) hij
    exact hq.2.1 hq_eq
  · intro i j hij
    refine ⟨fun hcomm ↦ (hq.2.2 i j hij).mp
        (hcomm.map (Group.doubleToSingleCentralizerQuot D d₁ d₂)),
      fun hnonadj ↦ ?_⟩
    have hcommQ : Commute (Group.doubleToSingleCentralizerQuot D d₁ d₂ (c i))
        (Group.doubleToSingleCentralizerQuot D d₁ d₂ (c j)) :=
      (hq.2.2 i j hij).mpr hnonadj
    by_contra hnc_ij
    have hnc_G : ¬ Commute (c i : G) (c j : G) := fun hG_comm ↦
      hnc_ij (Subtype.ext hG_comm.eq)
    have ho3 := (hG.orderOf_mul_eq_three_iff
      ((Group.mem_generatedDoubleCentralizerSet_iff D d₁ d₂ (c i)).mp (hcD i))
      ((Group.mem_generatedDoubleCentralizerSet_iff D d₁ d₂ (c j)).mp (hcD j))).mpr hnc_G
    set C := Subgroup.centralizer ({d₁} : Set G)
    set d₁C : C := ⟨d₁, Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff] at hy; subst y; rfl⟩
    have hd1_sq : d₁C ^ 2 = 1 := Subtype.ext (hG.sq_eq_one hd₁)
    let cC (k : Fin m) : C := ⟨(c k : G), Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff] at hy; subst y
      exact Subgroup.mem_centralizer_iff.mp
        (Group.generatedDoubleCentralizer_le_centralizer D d₁ d₂ (c k).2) d₁ (Or.inl rfl)⟩
    have hsq_c : ∀ k : Fin m,
        (Group.doubleToSingleCentralizerQuot D d₁ d₂ (c k)) ^ 2 = 1 := fun k ↦ by
      rw [← map_pow, show c k ^ 2 = 1 from Subtype.ext
        (hG.sq_eq_one ((Group.mem_generatedDoubleCentralizerSet_iff D d₁ d₂ _).mp (hcD k))),
        map_one]
    have hsq_q : (Group.doubleToSingleCentralizerQuot D d₁ d₂ (c i) *
        Group.doubleToSingleCentralizerQuot D d₁ d₂ (c j)) ^ 2 = 1 := by
      rw [hcommQ.mul_pow 2, hsq_c i, hsq_c j, mul_one]
    have hmemZ : (cC i * cC j) ^ 2 ∈ Subgroup.zpowers d₁C :=
      (QuotientGroup.eq_one_iff _).mp (by
        change QuotientGroup.mk' (Subgroup.zpowers d₁C) ((cC i * cC j) ^ 2) = 1
        rw [map_pow, map_mul]; exact hsq_q)
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmemZ
    have hpow4 : ((c i : G) * (c j : G)) ^ 4 = 1 := by
      have hz4 : ((cC i * cC j) ^ 2) ^ 2 = 1 := by
        rw [← hn]
        calc (d₁C ^ n) ^ 2 = (d₁C ^ 2) ^ n := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
              zpow_natCast]
          _ = 1 := by rw [hd1_sq, one_zpow]
      simpa [cC, ← pow_mul] using congrArg Subtype.val hz4
    have hdvd : 3 ∣ 4 := ho3 ▸ orderOf_dvd_of_pow_eq_one hpow4
    omega

/-- **Upper-bound chain projection (`main.tex:247, 253`)**: in any 3-transposition group `(G, D)`,
if `c : Fin (m + 2) → G` is a transposition chain, then projecting `c 0, ..., c (m - 1)` into
`C_G(c (m + 1)) ⧸ ⟨c (m + 1)⟩` yields a transposition chain of length `m`. -/
theorem isTranspositionChain_centralizerQuot_init {G : Type*} [Group G] {D : Set G}
    (hG : IsThreeTranspositionGroup G D) {m : ℕ} {c : Fin (m + 2) → G}
    (hc : IsTranspositionChain D c) :
    ∃ cQ : Fin m → Group.transpositionCentralizerQuot G (c (Fin.last (m + 1))),
      IsTranspositionChain
        (Group.transpositionCentralizerQuotSet D (c (Fin.last (m + 1)))) cQ := by
  let l := c (Fin.last (m + 1))
  have hl : l ∈ D := hc.1 (Fin.last (m + 1))
  set C := Subgroup.centralizer ({l} : Set G)
  set lC : C := ⟨l, Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
    rw [Set.mem_singleton_iff] at hy; subst y; rfl⟩
  have hl_sq : lC ^ 2 = 1 := Subtype.ext (hG.sq_eq_one hl)
  have hZ_mem : ∀ x : C, x ∈ Subgroup.zpowers lC ↔ x = 1 ∨ x = lC := fun x ↦ by
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, ?_⟩
    · subst hn
      have hpow : lC ^ n = lC ^ (n % 2) := by
        calc lC ^ n = lC ^ (2 * (n / 2) + n % 2) := by rw [Int.mul_ediv_add_emod]
          _ = (lC ^ 2) ^ (n / 2) * lC ^ (n % 2) := by rw [zpow_add, zpow_mul, zpow_ofNat]
          _ = lC ^ (n % 2) := by rw [hl_sq, one_zpow, one_mul]
      rcases Int.emod_two_eq n with h0 | h1
      · left; rw [hpow, h0, zpow_zero]
      · right; rw [hpow, h1, zpow_one]
    · rintro (rfl | rfl); exacts [⟨0, zpow_zero _⟩, ⟨1, zpow_one _⟩]
  let idx (i : Fin m) : Fin (m + 2) := ⟨i.1, by omega⟩
  have hcomm_l : ∀ i : Fin m, Commute l (c (idx i)) := fun i ↦
    (hc.2.2 (Fin.last (m + 1)) (idx i) (Fin.ne_of_val_ne (by dsimp [idx, Fin.last]; omega))).mpr
      ⟨by dsimp [idx, Fin.last]; omega, by dsimp [idx, Fin.last]; omega⟩
  let cC (i : Fin m) : C := ⟨c (idx i), Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
    rw [Set.mem_singleton_iff] at hy; subst y; exact hcomm_l i⟩
  let cQ (i : Fin m) : Group.transpositionCentralizerQuot G l :=
    QuotientGroup.mk' (Subgroup.zpowers lC) (cC i)
  have hmid_nc_l : ¬ Commute l (c ⟨m, by omega⟩) := fun hcomm ↦
    ((hc.2.2 (Fin.last (m + 1)) ⟨m, by omega⟩
      (Fin.ne_of_val_ne (by dsimp [Fin.last]; omega))).mp hcomm).2 (by dsimp [Fin.last])
  refine ⟨cQ, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · refine ⟨⟨cC i, hc.1 (idx i), rfl⟩, fun h1 ↦ ?_⟩
    rw [Set.mem_singleton_iff] at h1
    change QuotientGroup.mk (cC i) = 1 at h1
    rw [QuotientGroup.eq_one_iff, hZ_mem] at h1
    rcases h1 with h1' | hl'
    · exact hG.ne_one (hc.1 (idx i)) (congrArg Subtype.val h1')
    · have heq_idx := hc.2.1 (congrArg Subtype.val hl')
      have := congrArg Fin.val heq_idx
      dsimp [idx, Fin.last] at this; omega
  · dsimp only [cQ] at hij
    change QuotientGroup.mk (cC i) = QuotientGroup.mk (cC j) at hij
    have hmem : (cC i)⁻¹ * cC j ∈ Subgroup.zpowers lC := QuotientGroup.eq.mp hij
    rw [hZ_mem] at hmem
    rcases hmem with h1 | hl'
    · have heq_c : c (idx i) = c (idx j) := by
        simpa [cC, inv_mul_eq_one] using congrArg Subtype.val h1
      exact Fin.ext (Fin.mk.inj (hc.2.1 heq_c))
    · exfalso
      have hprod : c (idx i) * c (idx j) = l := by
        simpa [cC, hG.inv_eq_self (hc.1 (idx i))] using congrArg Subtype.val hl'
      have hij_ne : i ≠ j := fun h ↦ by
        subst h
        rw [hG.mul_self_eq_one (hc.1 (idx i))] at hprod
        exact hG.ne_one hl hprod.symm
      have hcomm_ij : Commute (c (idx i)) (c (idx j)) := by
        by_contra hnc_ij
        have ho3 := (hG.orderOf_mul_eq_three_iff (hc.1 (idx i)) (hc.1 (idx j))).mpr hnc_ij
        rw [hprod, hG.orderOf_eq_two hl] at ho3; omega
      have hnonadj := (hc.2.2 (idx i) (idx j)
        (fun h ↦ hij_ne (Fin.ext (congrArg (Fin.val : Fin (m + 2) → ℕ) h)))).mp hcomm_ij
      dsimp [idx] at hnonadj
      by_cases hi_last : i.1 + 1 = m
      · have hcomm_jm : Commute (c (idx j)) (c ⟨m, by omega⟩) :=
          (hc.2.2 (idx j) ⟨m, by omega⟩ (Fin.ne_of_val_ne (by dsimp [idx]; omega))).mpr
            ⟨by dsimp [idx]; omega, by dsimp [idx]; omega⟩
        have hci_eq : c (idx i) = l * c (idx j) := by
          calc c (idx i) = c (idx i) * (c (idx j) * c (idx j)) := by
                rw [hG.mul_self_eq_one (hc.1 (idx j)), mul_one]
            _ = (c (idx i) * c (idx j)) * c (idx j) := (mul_assoc _ _ _).symm
            _ = l * c (idx j) := by rw [hprod]
        exact not_mul_mem_of_not_commute hG (hc.1 (idx j)) hl (hc.1 ⟨m, by omega⟩)
          (hcomm_l j).symm hcomm_jm hmid_nc_l
          (by rw [show c (idx j) * l = l * c (idx j) from (hcomm_l j).symm.eq, ← hci_eq]
              exact hc.1 (idx i))
      · by_cases hj_last : j.1 + 1 = m
        · have hcomm_im : Commute (c (idx i)) (c ⟨m, by omega⟩) :=
            (hc.2.2 (idx i) ⟨m, by omega⟩ (Fin.ne_of_val_ne (by dsimp [idx]; omega))).mpr
              ⟨by dsimp [idx]; omega, by dsimp [idx]; omega⟩
          have hcj_eq : c (idx j) = c (idx i) * l := by
            calc c (idx j) = (c (idx i) * c (idx i)) * c (idx j) := by
                  rw [hG.mul_self_eq_one (hc.1 (idx i)), one_mul]
              _ = c (idx i) * (c (idx i) * c (idx j)) := mul_assoc _ _ _
              _ = c (idx i) * l := by rw [hprod]
          exact not_mul_mem_of_not_commute hG (hc.1 (idx i)) hl (hc.1 ⟨m, by omega⟩)
            (hcomm_l i).symm hcomm_im hmid_nc_l (hcj_eq ▸ hc.1 (idx j))
        · have hcomm_im : Commute (c (idx i)) (c ⟨m, by omega⟩) :=
            (hc.2.2 (idx i) ⟨m, by omega⟩ (Fin.ne_of_val_ne (by dsimp [idx]; omega))).mpr
              ⟨by dsimp [idx]; omega, by dsimp [idx]; omega⟩
          have hcomm_jm : Commute (c (idx j)) (c ⟨m, by omega⟩) :=
            (hc.2.2 (idx j) ⟨m, by omega⟩ (Fin.ne_of_val_ne (by dsimp [idx]; omega))).mpr
              ⟨by dsimp [idx]; omega, by dsimp [idx]; omega⟩
          exact hmid_nc_l (hprod ▸ hcomm_im.mul_left hcomm_jm)
  · refine ⟨fun hcommQ ↦ ?_, fun hnonadj ↦ ?_⟩
    · by_contra hbad
      have hnc_ij : ¬ Commute (c (idx i)) (c (idx j)) := fun hcommG ↦
        hbad ((hc.2.2 (idx i) (idx j)
          (fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin (m + 2) → ℕ) h)))).mp hcommG)
      have ho3 := (hG.orderOf_mul_eq_three_iff (hc.1 (idx i)) (hc.1 (idx j))).mpr hnc_ij
      have hsq_q : (cQ i * cQ j) ^ 2 = 1 := by
        have hci2 : (cQ i) ^ 2 = 1 := by
          change (QuotientGroup.mk' (Subgroup.zpowers lC) (cC i)) ^ 2 = 1
          rw [← map_pow, show cC i ^ 2 = 1 from Subtype.ext (hG.sq_eq_one (hc.1 (idx i))), map_one]
        have hcj2 : (cQ j) ^ 2 = 1 := by
          change (QuotientGroup.mk' (Subgroup.zpowers lC) (cC j)) ^ 2 = 1
          rw [← map_pow, show cC j ^ 2 = 1 from Subtype.ext (hG.sq_eq_one (hc.1 (idx j))), map_one]
        rw [hcommQ.mul_pow 2, hci2, hcj2, mul_one]
      have hmemZ : (cC i * cC j) ^ 2 ∈ Subgroup.zpowers lC :=
        (QuotientGroup.eq_one_iff _).mp (by
          change QuotientGroup.mk' (Subgroup.zpowers lC) ((cC i * cC j) ^ 2) = 1
          rw [map_pow, map_mul]; exact hsq_q)
      have hpow4 : (c (idx i) * c (idx j)) ^ 4 = 1 := by
        have hz4 : ((cC i * cC j) ^ 2) ^ 2 = 1 := by
          rcases (hZ_mem _).mp hmemZ with h1 | hl'
          · rw [h1, one_pow]
          · rw [hl', hl_sq]
        simpa [cC, ← pow_mul] using congrArg Subtype.val hz4
      have hdvd : 3 ∣ 4 := ho3 ▸ orderOf_dvd_of_pow_eq_one hpow4
      omega
    · have hcomm_c : Commute (cC i) (cC j) := Subtype.ext
        ((hc.2.2 (idx i) (idx j)
          (fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin (m + 2) → ℕ) h)))).mpr hnonadj).eq
      exact hcomm_c.map (QuotientGroup.mk' (Subgroup.zpowers lC))

/-- Assembling an `(m + 3)`-chain `(x₁, x₂, x₃, c 0, ..., c (m - 1))` in `(G, D)` from
non-commuting `x₁, x₂ ∈ D`, `x₃ ∈ D` commuting with `x₁` and not `x₂`, and an `(m + 1)`-chain
`Fin.cons x₃ (fun i ↦ (c i : G))` where `c : Fin m → generatedDoubleCentralizer G D x₁ x₂`. -/
theorem prepend_two_to_centralizer_chain {G : Type*} [Group G] {D : Set G}
    {x₁ x₂ x₃ : G} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D)
    (hnc12 : ¬ Commute x₁ x₂) (hcomm13 : Commute x₁ x₃) (hnc23 : ¬ Commute x₂ x₃)
    (hx1_ne_x3 : x₁ ≠ x₃) {m : ℕ}
    (c : Fin m → Group.generatedDoubleCentralizer G D x₁ x₂)
    (hch3 : IsTranspositionChain D (Fin.cons (α := fun _ ↦ G) x₃ (fun i ↦ (c i : G)))) :
    IsTranspositionChain D
      (Fin.cons (α := fun _ ↦ G) x₁
        (Fin.cons (α := fun _ ↦ G) x₂
          (Fin.cons (α := fun _ ↦ G) x₃ (fun i ↦ (c i : G))))) := by
  let f1 := Fin.cons (α := fun _ ↦ G) x₃ (fun i ↦ (c i : G))
  let f2 := Fin.cons (α := fun _ ↦ G) x₂ f1
  have hcomm_c : ∀ i : Fin m, Commute x₁ (c i : G) ∧ Commute x₂ (c i : G) := fun i ↦
    ⟨Subgroup.mem_centralizer_iff.mp
        (Group.generatedDoubleCentralizer_le_centralizer D x₁ x₂ (c i).2) x₁ (Or.inl rfl),
     Subgroup.mem_centralizer_iff.mp
        (Group.generatedDoubleCentralizer_le_centralizer D x₁ x₂ (c i).2) x₂ (Or.inr rfl)⟩
  have hf2 : IsTranspositionChain D f2 := by
    refine ⟨Fin.cases hx₂ hch3.1, ?_, ?_⟩
    · refine Fin.cases (Fin.cases (fun _ ↦ rfl) (fun j h ↦ ?_))
        (fun i ↦ Fin.cases (fun h ↦ ?_) (fun j h ↦ congrArg Fin.succ (hch3.2.1 h)))
      · exfalso
        refine Fin.cases (fun (h23 : x₂ = x₃) ↦ hnc12 (h23 ▸ hcomm13))
          (fun k (hk : x₂ = (c k : G)) ↦ hnc12 (hk ▸ (hcomm_c k).1)) j h
      · exfalso
        refine Fin.cases (fun (h32 : x₃ = x₂) ↦ hnc12 (h32.symm ▸ hcomm13))
          (fun k (hk : (c k : G) = x₂) ↦ hnc12 (hk.symm ▸ (hcomm_c k).1)) i h
    · refine Fin.cases (Fin.cases (fun h ↦ absurd rfl h) (fun j _ ↦ ?_))
        (fun i ↦ Fin.cases (fun _ ↦ ?_) (fun j hij ↦ ?_))
      · refine Fin.cases ⟨fun h ↦ absurd h hnc23, fun h ↦ absurd rfl h.1⟩
          (fun k ↦ ⟨fun _ ↦ ⟨by simp, by simp⟩, fun _ ↦ (hcomm_c k).2⟩) j
      · refine Fin.cases ⟨fun h ↦ absurd h.symm hnc23, fun h ↦ absurd rfl h.2⟩
          (fun k ↦ ⟨fun _ ↦ ⟨by simp, by simp⟩, fun _ ↦ (hcomm_c k).2.symm⟩) i
      · simpa [f2, f1] using hch3.2.2 i j (fun h ↦ hij (congrArg Fin.succ h))
  refine ⟨Fin.cases hx₁ hf2.1, ?_, ?_⟩
  · refine Fin.cases (Fin.cases (fun _ ↦ rfl) (fun j h ↦ ?_))
      (fun i ↦ Fin.cases (fun h ↦ ?_) (fun j h ↦ congrArg Fin.succ (hf2.2.1 h)))
    · exfalso
      refine Fin.cases (fun (h12 : x₁ = x₂) ↦ hnc12 (h12 ▸ Commute.refl x₁))
        (Fin.cases (fun (h13 : x₁ = x₃) ↦ hx1_ne_x3 h13)
          (fun k (hk : x₁ = (c k : G)) ↦ hnc12 (hk ▸ (hcomm_c k).2.symm))) j h
    · exfalso
      refine Fin.cases (fun (h21 : x₂ = x₁) ↦ hnc12 (h21.symm ▸ Commute.refl x₁))
        (Fin.cases (fun (h31 : x₃ = x₁) ↦ hx1_ne_x3 h31.symm)
          (fun k (hk : (c k : G) = x₁) ↦ hnc12 (hk.symm ▸ (hcomm_c k).2.symm))) i h
  · refine Fin.cases (Fin.cases (fun h ↦ absurd rfl h) (fun j _ ↦ ?_))
      (fun i ↦ Fin.cases (fun _ ↦ ?_) (fun j hij ↦ ?_))
    · refine Fin.cases ⟨fun h ↦ absurd h hnc12, fun h ↦ absurd rfl h.1⟩ (fun j' ↦ ?_) j
      refine Fin.cases ?_ (fun k ↦ ⟨fun _ ↦ ⟨by simp, by simp⟩, fun _ ↦ (hcomm_c k).1⟩) j'
      exact ⟨fun _ ↦ ⟨by simp only [Fin.val_succ, Fin.val_zero]; omega,
        by simp only [Fin.val_succ, Fin.val_zero]; omega⟩, fun _ ↦ hcomm13⟩
    · refine Fin.cases ⟨fun h ↦ absurd h.symm hnc12, fun h ↦ absurd rfl h.2⟩ (fun i' ↦ ?_) i
      refine Fin.cases ?_ (fun k ↦ ⟨fun _ ↦ ⟨by simp, by simp⟩, fun _ ↦ (hcomm_c k).1.symm⟩) i'
      exact ⟨fun _ ↦ ⟨by simp only [Fin.val_succ, Fin.val_zero]; omega,
        by simp only [Fin.val_succ, Fin.val_zero]; omega⟩, fun _ ↦ hcomm13.symm⟩
    · simpa [f2, f1] using hf2.2.2 i j (fun h ↦ hij (congrArg Fin.succ h))

/-- Lifting a left-extended centralizer-quotient chain `Fin.cons q₀ (doubleToSingle ∘ c)` (`1 ≤ m`)
produces `x₃ ∈ D ∩ C_G(x₁)` (`x₃ ≠ x₁`) whose tail agrees on the nose with `(c i : G)`. -/
theorem lift_prepended_doubleCentralizer_chain {G : Type*} [Group G] {D : Set G}
    (hG : IsThreeTranspositionGroup G D) {x₁ x₂ : G} (hx₁ : x₁ ∈ D)
    {m : ℕ} (_hm : 1 ≤ m)
    (c : Fin m → Group.generatedDoubleCentralizer G D x₁ x₂)
    (hc : IsTranspositionChain (Group.generatedDoubleCentralizerSet D x₁ x₂) c)
    (q₀ : Group.transpositionCentralizerQuot G x₁)
    (hq : IsTranspositionChain (Group.transpositionCentralizerQuotSet D x₁)
      (Fin.cons (α := fun _ ↦ Group.transpositionCentralizerQuot G x₁) q₀
        (fun i ↦ Group.doubleToSingleCentralizerQuot D x₁ x₂ (c i)))) :
    ∃ (x₃ : G) (hcomm13 : Commute x₁ x₃), x₃ ≠ x₁ ∧
      QuotientGroup.mk' _ (⟨x₃, Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
        rw [Set.mem_singleton_iff] at hy; subst y; exact hcomm13.eq⟩ :
        Subgroup.centralizer ({x₁} : Set G)) = q₀ ∧
      IsTranspositionChain D (Fin.cons (α := fun _ ↦ G) x₃ (fun i ↦ (c i : G))) := by
  obtain ⟨cL, hl_comm, hcL_ch, hcL_ne, hcL_mk⟩ :=
    Group.exists_lift_chain_of_centralizerQuot hG hx₁ hq
  have htail_eq : ∀ i : Fin m, cL i.succ = (c i : G) := by
    intro i
    let C := Subgroup.centralizer ({x₁} : Set G)
    let a : C := ⟨cL i.succ, Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff] at hy; subst y; exact hl_comm i.succ⟩
    let a' : C := ⟨(c i : G), Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff] at hy; subst y
      exact Subgroup.mem_centralizer_iff.mp
        (Group.generatedDoubleCentralizer_le_centralizer D x₁ x₂ (c i).2) x₁ (Or.inl rfl)⟩
    have hmk_eq : (QuotientGroup.mk' _ a : Group.transpositionCentralizerQuot G x₁) =
        QuotientGroup.mk' _ a' := by
      have h1 := hcL_mk i.succ
      simp only [Fin.cons_succ] at h1
      exact h1
    by_cases hi0 : i.1 = 0
    · let b : C := ⟨cL 0, Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
        rw [Set.mem_singleton_iff] at hy; subst y; exact hl_comm 0⟩
      have hab : ¬ Commute (a : G) (b : G) := fun hcomm ↦
        ((hcL_ch.2.2 i.succ 0 (Fin.succ_ne_zero i)).mp hcomm).2 (by simp [hi0])
      exact congrArg Subtype.val
        (unique_centralizer_lift_of_not_commute hG hx₁ (hcL_ch.1 i.succ)
          ((Group.mem_generatedDoubleCentralizerSet_iff D x₁ x₂ (c i)).mp (hc.1 i))
          (hcL_ch.1 0) hab hmk_eq)
    · let prev : Fin m := ⟨i.1 - 1, by omega⟩
      let b : C := ⟨cL prev.succ, Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
        rw [Set.mem_singleton_iff] at hy; subst y; exact hl_comm prev.succ⟩
      have hab : ¬ Commute (a : G) (b : G) := fun hcomm ↦
        ((hcL_ch.2.2 i.succ prev.succ
          (Fin.ne_of_val_ne (by dsimp [prev]; omega))).mp hcomm).2 (by dsimp [prev]; omega)
      exact congrArg Subtype.val
        (unique_centralizer_lift_of_not_commute hG hx₁ (hcL_ch.1 i.succ)
          ((Group.mem_generatedDoubleCentralizerSet_iff D x₁ x₂ (c i)).mp (hc.1 i))
          (hcL_ch.1 prev.succ) hab hmk_eq)
  have hcL_eq : cL = Fin.cons (α := fun _ ↦ G) (cL 0) (fun i ↦ (c i : G)) :=
    funext <| Fin.cases rfl htail_eq
  refine ⟨cL 0, hl_comm 0, hcL_ne 0, ?_, hcL_eq ▸ hcL_ch⟩
  simpa using hcL_mk 0

/-- If `Fin.cons x₃ (fun i ↦ (c i : G))` is an `(m + 1)`-chain in `(G, D)` with `Commute x₁ x₃`
and `Commute x₂ x₃`, then `x₃` lifts to a left chain extension in
`generatedDoubleCentralizer G D x₁ x₂`. -/
theorem exists_cons_generatedDoubleCentralizer_of_commute {G : Type*} [Group G] {D : Set G}
    {x₁ x₂ x₃ : G} (hcomm13 : Commute x₁ x₃) (hcomm23 : Commute x₂ x₃) {m : ℕ}
    (c : Fin m → Group.generatedDoubleCentralizer G D x₁ x₂)
    (hc : IsTranspositionChain (Group.generatedDoubleCentralizerSet D x₁ x₂) c)
    (hch3 : IsTranspositionChain D (Fin.cons (α := fun _ ↦ G) x₃ (fun i ↦ (c i : G)))) :
    ∃ x₃D : Group.generatedDoubleCentralizer G D x₁ x₂,
      (x₃D : G) = x₃ ∧
      IsTranspositionChain (Group.generatedDoubleCentralizerSet D x₁ x₂)
        (Fin.cons (α := fun _ ↦ Group.generatedDoubleCentralizer G D x₁ x₂) x₃D c) := by
  let x₃D : Group.generatedDoubleCentralizer G D x₁ x₂ :=
    ⟨x₃, Group.generatedDoubleCentralizer_def G D x₁ x₂ ▸ Subgroup.subset_closure ⟨hch3.1 0,
      Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
        rcases hy with rfl | rfl
        · exact hcomm13.eq
        · exact hcomm23.eq⟩⟩
  let f := Fin.cons (α := fun _ ↦ Group.generatedDoubleCentralizer G D x₁ x₂) x₃D c
  have hval_eq : ∀ k : Fin (m + 1), (f k : G) =
      Fin.cons (α := fun _ ↦ G) x₃ (fun r ↦ (c r : G)) k :=
    Fin.cases rfl fun _ ↦ rfl
  refine ⟨x₃D, rfl, Fin.cases (hch3.1 0) hc.1,
    fun i j hij ↦ hch3.2.1 ((hval_eq i).symm.trans ((congrArg Subtype.val hij).trans (hval_eq j))),
    fun i j hij ↦ ⟨fun hcomm ↦ (hch3.2.2 i j hij).mp
        (by rw [← hval_eq i, ← hval_eq j]; exact congrArg Subtype.val hcomm.eq),
      fun hidx ↦ Subtype.ext (by
        change (f i : G) * (f j : G) = (f j : G) * (f i : G)
        rw [hval_eq i, hval_eq j]
        exact ((hch3.2.2 i j hij).mpr hidx).eq)⟩⟩

end LocalCentralizerLemmas

end Papers.arxiv_2203_10801
