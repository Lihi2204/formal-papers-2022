module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Hannah E. Burson,
   Amanda Folsom, Chi-Yun Hsu, Isabella Negrini, Boya Wen, "Mock theta functions and related
   combinatorics", arXiv:2202.03329, https://arxiv.org/abs/2202.03329. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03329.PhiAuxSeries

/-!
# The 2-to-1 Map $\psi : A(n) \to U(n)$ and Exceptional Image Classification

This module formalizes in Lean under standard Lean axioms the two-step map `phiPsi` from
Section 5.2 of `arXiv:2202.03329v2`, its fiber bound `card_filter_phiPsi_eq_le_two`, and the
classification `bad_classification` of image elements outside $B(n)$.

## Formalization Notes

None (see `Papers/arxiv_2202_03329/PhiPropAs.lean`).
-/

public section

open scoped BigOperators Finset
namespace Papers.arxiv_2202_03329
open Finset (card_bij card_filter_add_card_filter_not card_le_card_of_injOn card_le_one
  disjoint_left eq_empty_iff_forall_notMem filter_eq_empty_iff filter_subset mem_coe
  mem_filter mem_sdiff mem_union mem_univ nonempty_iff_ne_empty sdiff_disjoint)
open Multiset (add_cons card_cons card_erase_of_mem coe_sort cons_add cons_coe cons_erase
  cons_swap count_eq_zero count_pos erase_cons_head erase_cons_tail mem_add mem_cons_of_mem
  mem_cons_self mem_erase_of_ne mem_of_mem_erase mem_sort nodup_iff_count_le_one nodup_zero
  pairwise_sort singleton_add sort_eq sum_singleton sum_zero)
private abbrev Ap := Σ k : ℕ, k.Partition × ℕ
private abbrev Ut := Σ m : ℕ, m.Partition × ℕ × ℕ
private abbrev iteL := @ite_eq_left
private abbrev iteR := @ite_eq_right
private abbrev dOP := distinctOddPartitions


/-- Internal helper `pa_two_cons` for the $\psi : A(n) \to U(n)$ fiber analysis. -/
theorem pa_two_cons {a b : ℕ} {s : Multiset ℕ} (hab : b ≤ a) (hbs : ∀ x ∈ s, x ≤ b) :
    PA (a ::ₘ b ::ₘ s) 0 = a ∧ PA (a ::ₘ b ::ₘ s) 1 = b ∧ PA (a ::ₘ b ::ₘ s) 2 = PA s 0 := by
  have has : ∀ x ∈ b ::ₘ s, x ≤ a := fun x hx ↦ by
    rcases Multiset.mem_cons.mp hx with rfl | hxs <;> [exact hab; exact (hbs x hxs).trans hab]
  exact ⟨pa_cons0 has, (pa_consS has 0).trans (pa_cons0 hbs),
    (pa_consS has 1).trans (pa_consS hbs 0)⟩
/-- Internal helper `mkDescTwo_props` for the $\psi : A(n) \to U(n)$ fiber analysis. -/
theorem mkDescTwo_props {a b c d n : ℕ} {rest : Multiset ℕ} (hc_ev : Even c) (hc2 : 2 ≤ c)
    (hd_odd : Odd d) (ha_odd : Odd a) (hb_odd : Odd b) (hba : b < a) (hdiff : a - b ≤ c)
    (hr_nd : rest.Nodup) (hr_odd : ∀ x ∈ rest, Odd x) (hr_pos : ∀ x ∈ rest, 0 < x)
    (hr_lt : ∀ x ∈ rest, x < b) (hsum : a + b + rest.sum + c * d = n)
    (hnmu : a + b ≠ c ∨ rest ≠ 0) :
    ∃ hs_pos : ∀ x ∈ a ::ₘ b ::ₘ rest, 0 < x,
      mkU (a ::ₘ b ::ₘ rest) hs_pos c d ∈ phiBSet n ∧
      PA (a ::ₘ b ::ₘ rest) 0 = a ∧ PA (a ::ₘ b ::ₘ rest) 1 = b := by
  have hs_pos : ∀ x ∈ a ::ₘ b ::ₘ rest, 0 < x := fun x hx ↦ by
    rcases Multiset.mem_cons.mp hx with rfl | hx1
    · omega
    · rcases Multiset.mem_cons.mp hx1 with rfl | hxr <;> [exact hb_odd.pos; exact hr_pos x hxr]
  have hms := pa_two_cons hba.le (fun x hx ↦ (hr_lt x hx).le)
  have hdiff_p : PA (a ::ₘ b ::ₘ rest) 0 - PA (a ::ₘ b ::ₘ rest) 1 ≤ c := by
    rw [hms.1, hms.2.1]; exact hdiff
  refine ⟨hs_pos, ?_, hms.1, hms.2.1⟩; rw [mem_phiBSet]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_phiUSet]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [mkU_c]
    · rwa [mkU_c]
    · rwa [mkU_d]
    · rw [mkU_c, mkU_d, mkU_fst, Multiset.sum_cons, Multiset.sum_cons]; omega
    · rw [mkU_parts]; intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx1
      · exact ha_odd
      · rcases Multiset.mem_cons.mp hx1 with rfl | hxr <;> [exact hb_odd; exact hr_odd x hxr]
    · rw [partAt_eq_pa, partAt_eq_pa, mkU_parts, mkU_c]; exact hdiff_p
  · rw [mkU_parts, Multiset.nodup_cons, Multiset.nodup_cons]
    refine ⟨fun hab_mem ↦ ?_, fun hbr ↦ (lt_irrefl b) (hr_lt b hbr), hr_nd⟩
    rcases Multiset.mem_cons.mp hab_mem with rfl | har <;>
      [exact (lt_irrefl a) hba; exact absurd (hr_lt a har) (not_lt.mpr hba.le)]
  · rw [mkU_c, mkU_parts]; rintro ⟨hc4, heq⟩
    have hcard := congrArg Multiset.card heq
    rw [muP_cons, card_cons, card_cons, card_cons, Multiset.card_singleton] at hcard
    have hr0 : rest = 0 := Multiset.card_eq_zero.mp (by omega)
    have hsum_eq := congrArg Multiset.sum heq
    rw [hr0, muP_cons, Multiset.sum_cons, Multiset.sum_cons, sum_zero,
      Multiset.sum_cons, sum_singleton, (mu_props hc_ev hc4).2.2.2.2.1] at hsum_eq
    rcases hnmu with hne | hne <;> [exact hne (by omega); exact hne hr0]
private lemma pa_cons_diff_le {u c : ℕ} {s : Multiset ℕ} (hs : s ≠ 0) (hs0 : 1 ≤ PA s 0)
    (hu : u ≤ c + 1) (hdiff : PA s 0 - PA s 1 ≤ c) :
    PA (u ::ₘ s) 0 - PA (u ::ₘ s) 1 ≤ c ∧ 1 ≤ PA (u ::ₘ s) 0 := by
  by_cases hle : PA s 0 ≤ u
  · have hall : ∀ x ∈ s, x ≤ u := fun x hx ↦ (le_pa0 hx).trans hle
    rw [pa_cons0 hall, pa_consS hall 0]; exact ⟨by omega, by omega⟩
  · push Not at hle; set M := PA s 0
    have hswap : u ::ₘ s = M ::ₘ u ::ₘ s.erase M := by rw [cons_swap, cons_erase (pa0_mem hs)]
    have hall : ∀ x ∈ u ::ₘ s.erase M, x ≤ M := fun x hx ↦ by
      rcases Multiset.mem_cons.mp hx with rfl | hxe <;>
        [exact hle.le; exact le_pa0 (mem_of_mem_erase hxe)]
    rw [hswap, pa_cons0 hall, pa_consS hall 0]; by_cases he0 : s.erase M = 0
    · have hs1 : PA s 1 = 0 := by rw [← pa_er0 hs 0, he0]; simp [pa_def]
      exact ⟨by omega, hs0⟩
    · have hs1_le : PA s 1 ≤ PA (u ::ₘ s.erase M) 0 :=
        le_pa0 (by rw [← pa_er0 hs 0]; exact mem_cons_of_mem (pa0_mem he0))
      exact ⟨by omega, hs0⟩
private def phiStep1 (s : Multiset ℕ) (a : ℕ) : Multiset ℕ × ℕ :=
  if 1 ∈ s then (s.erase 1, a + 1)
  else if a ≠ 1 then (1 ::ₘ s, a - 1) else (s.erase (PA s 0), PA s 0 + 1)
private lemma phiStep1_spec {n : ℕ} (hn : 2 ≤ n) {x : Ap} (hx : x ∈ phiASet n) :
    let η := (phiStep1 x.2.1.parts x.2.2).1; let c := (phiStep1 x.2.1.parts x.2.2).2
    η.Nodup ∧ (∀ y ∈ η, Odd y) ∧ (∀ y ∈ η, 0 < y) ∧ Even c ∧ 2 ≤ c ∧ η.sum + c = n ∧
      (1 ∈ η → c + 1 ∉ η) ∧ (1 ∉ η → 4 ≤ c ∧ c - 1 ∉ η) ∧
      ((1 ∈ η ∧ x.2.1.parts = η.erase 1 ∧ x.2.2 = c + 1) ∨
       (1 ∉ η ∧ ((x.2.1.parts = 1 ::ₘ η ∧ x.2.2 = c - 1) ∨
         (x.2.1.parts = (c - 1) ::ₘ η ∧ x.2.2 = 1 ∧ PA η 0 ≤ c - 3)))) := by
  rcases x with ⟨k, p, a⟩; obtain ⟨hpQ, ha_odd, hanot, hsum⟩ := mem_phiASet.mp hx
  obtain ⟨hnd, ho⟩ := mem_distinctOddPartitions_iff.mp hpQ
  dsimp at hpQ ha_odd hanot hsum hnd ho ⊢; obtain ⟨ma, rfl⟩ := ha_odd
  by_cases h1 : 1 ∈ p.parts
  · simp only [phiStep1, h1, ↓reduceIte]; have hc := cons_erase h1
    have hnd' := Multiset.nodup_cons.mp (hc ▸ hnd)
    have hsc := congrArg Multiset.sum hc; rw [Multiset.sum_cons, p.parts_sum] at hsc
    have ha_ne1 : 2 * ma + 1 ≠ 1 := fun heq ↦ hanot (by rw [heq]; exact h1)
    exact ⟨hnd'.2, fun y hy ↦ ho y (mem_of_mem_erase hy),
      fun y hy ↦ p.parts_pos (mem_of_mem_erase hy), ⟨ma + 1, by omega⟩, by omega, by omega,
      fun hm ↦ absurd hm hnd'.1, fun _ ↦ ⟨by omega, fun hm ↦ hanot (by
        simpa using mem_of_mem_erase hm)⟩, Or.inr ⟨hnd'.1, Or.inl ⟨hc.symm, by omega⟩⟩⟩
  · by_cases ha1 : 2 * ma + 1 ≠ 1
    · rw [phiStep1, iteR h1, iteL ha1]; have h1m : 1 ∈ (1 ::ₘ p.parts) := mem_cons_self 1 _
      refine ⟨Multiset.nodup_cons.mpr ⟨h1, hnd⟩, ?_, ?_, ⟨ma, by omega⟩, by omega,
        by rw [Multiset.sum_cons, p.parts_sum]; omega, fun _ hm ↦ ?_, fun hno ↦ absurd h1m hno,
        Or.inl ⟨h1m, (erase_cons_head 1 p.parts).symm, by omega⟩⟩
      · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyp <;> [exact ⟨0, rfl⟩;
          exact ho y hyp]
      · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyp <;> [omega;
          exact p.parts_pos hyp]
      · rcases Multiset.mem_cons.mp hm with heq | hyp
        · omega
        · exact hanot (by simpa [show 2 * ma + 1 - 1 + 1 = 2 * ma + 1 by omega] using hyp)
    · push Not at ha1; have hma0 : ma = 0 := by omega
      subst hma0; rw [phiStep1, iteR h1, iteR (by omega)]
      have hs_ne : p.parts ≠ 0 := fun h0 ↦ by
        have := p.parts_sum; rw [h0, sum_zero] at this; omega
      have hm0_mem := pa0_mem hs_ne; obtain ⟨m0, hm0⟩ := ho _ hm0_mem
      have hm0_ge3 : 3 ≤ PA p.parts 0 := by
        by_contra hlt; apply h1; convert hm0_mem using 1; omega
      have hc := cons_erase hm0_mem; have hnd' := Multiset.nodup_cons.mp (hc ▸ hnd)
      have hsc := congrArg Multiset.sum hc; rw [Multiset.sum_cons, p.parts_sum] at hsc
      have h1not : 1 ∉ p.parts.erase (PA p.parts 0) := fun hm ↦ h1 (mem_of_mem_erase hm)
      refine ⟨hnd'.2, fun y hy ↦ ho y (mem_of_mem_erase hy),
        fun y hy ↦ p.parts_pos (mem_of_mem_erase hy), ⟨m0 + 1, by dsimp; omega⟩, by dsimp; omega,
        by dsimp; omega, fun hm ↦ absurd hm h1not, fun _ ↦ ⟨by dsimp; omega, ?_⟩,
        Or.inr ⟨h1not, Or.inr ⟨by simpa using hc.symm, rfl, ?_⟩⟩⟩
      · rw [Nat.add_sub_cancel]; exact hnd'.1
      · by_cases he : p.parts.erase (PA p.parts 0) = 0
        · rw [he]; simp [pa_def]
        · have hz_mem := pa0_mem he; have hz_lt := lt_pa0_nd hnd hz_mem
          obtain ⟨mz, hmz⟩ := ho _ (mem_of_mem_erase hz_mem); rw [hmz, hm0] at hz_lt ⊢; omega
private lemma step1_inj_cases {n : ℕ} (hn : 2 ≤ n) {x₁ x₂ : {x // x ∈ phiASet n}}
    {η : Multiset ℕ} {c : ℕ} (h1 : phiStep1 x₁.1.2.1.parts x₁.1.2.2 = (η, c))
    (h2 : phiStep1 x₂.1.2.1.parts x₂.1.2.2 = (η, c))
    (hn1 : (x₁.1.2.2 = 1) = (x₂.1.2.2 = 1)) : x₁ = x₂ := by
  have p1 := phiStep1_spec hn x₁.2; have p2 := phiStep1_spec hn x₂.2
  rw [h1] at p1; rw [h2] at p2; dsimp only at p1 p2
  obtain ⟨_, _, _, _, _, _, _, hno1a, hca⟩ := p1; obtain ⟨_, _, _, _, _, _, _, hno1b, hcb⟩ := p2
  rcases hca with ⟨h1η, hp₁, hv₁⟩ | ⟨hno1, ⟨hp₁, hv₁⟩ | ⟨hp₁, hv₁, _⟩⟩
  · rcases hcb with ⟨_, hp₂, hv₂⟩ | ⟨hno2, _⟩
    · exact Subtype.ext (aPair_ext (hp₁.trans hp₂.symm) (hv₁.trans hv₂.symm))
    · exact absurd h1η hno2
  · rcases hcb with ⟨h1η, _⟩ | ⟨_, ⟨hp₂, hv₂⟩ | ⟨_, hv₂, _⟩⟩
    · exact absurd h1η hno1
    · exact Subtype.ext (aPair_ext (hp₁.trans hp₂.symm) (hv₁.trans hv₂.symm))
    · exfalso; have hc4 := (hno1a hno1).1; rw [hv₁, hv₂] at hn1
      simp [show c - 1 ≠ 1 by omega] at hn1
  · rcases hcb with ⟨h1η, _⟩ | ⟨_, ⟨_, hv₂⟩ | ⟨hp₂, hv₂, _⟩⟩
    · exact absurd h1η hno1
    · exfalso; have hc4 := (hno1b hno1).1; rw [hv₁, hv₂] at hn1
      simp [show c - 1 ≠ 1 by omega] at hn1
    · exact Subtype.ext (aPair_ext (hp₁.trans hp₂.symm) (hv₁.trans hv₂.symm))
private lemma card_phiStep1_fiber_le_two (n : ℕ) (hn : 2 ≤ n) (η : Multiset ℕ) (c : ℕ) :
    ((phiASet n).filter (fun x ↦ phiStep1 x.2.1.parts x.2.2 = (η, c))).card ≤ 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, ← card_filter_add_card_filter_not (p := fun x ↦ x.2.2 = 1)]
  refine add_le_add (card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_)
    (card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_) <;>
  · obtain ⟨hx₁F, ha₁⟩ := mem_filter.mp hx₁; obtain ⟨hx₂F, ha₂⟩ := mem_filter.mp hx₂
    obtain ⟨hx₁A, hsc₁⟩ := mem_filter.mp hx₁F; obtain ⟨hx₂A, hsc₂⟩ := mem_filter.mp hx₂F
    exact congrArg Subtype.val (step1_inj_cases hn hsc₁ hsc₂ (by simp [ha₁, ha₂])
      (x₁ := ⟨x₁, hx₁A⟩) (x₂ := ⟨x₂, hx₂A⟩))
private lemma card_phiStep1_fiber_le_one (n : ℕ) (hn : 2 ≤ n) (η : Multiset ℕ) (c : ℕ)
    (h1_or_gt : 1 ∈ η ∨ c - 3 < PA η 0) :
    ((phiASet n).filter (fun x ↦ phiStep1 x.2.1.parts x.2.2 = (η, c))).card ≤ 1 := by
  refine card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
  obtain ⟨hx₁A, hsc₁⟩ := mem_filter.mp hx₁; obtain ⟨hx₂A, hsc₂⟩ := mem_filter.mp hx₂
  have hn1 : ∀ x ∈ phiASet n, phiStep1 x.2.1.parts x.2.2 = (η, c) → x.2.2 ≠ 1 :=
    fun x hxA hsc ↦ by
      have hpx := phiStep1_spec hn hxA; rw [hsc] at hpx; dsimp only at hpx
      rcases h1_or_gt with h1 | hgt
      · rcases hpx.2.2.2.2.2.2.2.2 with ⟨_, _, hv⟩ | ⟨hno1, _⟩ <;>
          [have := hpx.2.2.2.2.1; exact absurd h1 hno1]; omega
      · rcases hpx.2.2.2.2.2.2.2.2 with ⟨_, _, hv⟩ | ⟨hno1, ⟨_, hv⟩ | ⟨_, _, hle⟩⟩
        · have := hpx.2.2.2.2.1; omega
        · have := (hpx.2.2.2.2.2.2.2.1 hno1).1; omega
        · omega
  exact congrArg Subtype.val (step1_inj_cases hn hsc₁ hsc₂
    (by simp [hn1 x₁ hx₁A hsc₁, hn1 x₂ hx₂A hsc₂]) (x₁ := ⟨x₁, hx₁A⟩) (x₂ := ⟨x₂, hx₂A⟩))
/-- Internal helper `DupShape` for the $\psi : A(n) \to U(n)$ fiber analysis. -/
def DupShape (a b : ℕ) (ξ : Multiset ℕ) : Prop :=
  ¬ ξ.Nodup ∧ PA ξ 0 = a ∧ PA ξ 1 = a ∧ (ξ.erase a).Nodup ∧ ∀ z ∈ (ξ.erase a).erase a, z ≤ b
private lemma dupShape_cons {a b : ℕ} {r : Multiset ℕ} (hba : b ≤
    a) (hnd : r.Nodup) (hanot : a ∉ r)
    (hr : ∀ z ∈ r, z ≤ b) : DupShape a b (a ::ₘ a ::ₘ r) := by
  have hms := pa_two_cons (le_refl a) (fun z hz ↦ (hr z hz).trans hba)
  refine ⟨fun h ↦ (Multiset.nodup_cons.mp h).1 (mem_cons_self a r), hms.1, hms.2.1, ?_, ?_⟩
  · rw [erase_cons_head, Multiset.nodup_cons]; exact ⟨hanot, hnd⟩
  · rw [erase_cons_head, erase_cons_head]; exact hr
private def phiStep2 (η : Multiset ℕ) (c : ℕ) : Multiset ℕ × ℕ × ℕ :=
  if η = 0 then (0, c, 1)
  else let q := (PA η 0 - PA η 1 - 1) / c; let ηSub := shP η (PA η 0 - q * c)
    if Even q then (ηSub, c, q + 1)
    else if 1 ∉ η then ((c - 1) ::ₘ 1 ::ₘ ηSub, c, q) else ((c + 1) ::ₘ ηSub.erase 1, c, q)
private lemma phiStep2_shift {c : ℕ} {η : Multiset ℕ} (hη0 : η ≠ 0) (hnd : η.Nodup)
    (ho : ∀ y ∈ η, Odd y) (hpos : ∀ y ∈ η, 0 < y) (hc_ev : Even c) (hc2 : 2 ≤ c) :
    let q := (PA η 0 - PA η 1 - 1) / c; let ηSub := shP η (PA η 0 - q * c)
    PA η 0 - PA η 1 - q * c ≤ c ∧ 1 ≤ PA η 0 - PA η 1 - q * c ∧ PA η 1 < PA η 0 - q * c ∧
      (∀ x ∈ ηSub, 0 < x) ∧ ηSub.Nodup ∧ (∀ x ∈ ηSub, Odd x) ∧
      ηSub.sum + PA η 0 = η.sum + (PA η 0 - q * c) ∧ PA ηSub 0 = PA η 0 - q * c ∧
      PA ηSub 1 = PA η 1 ∧ ηSub ≠ 0 ∧ ηSub = (PA η 0 - q * c) ::ₘ η.erase (PA η 0) ∧
      PA ηSub 0 - PA ηSub 1 ≤ c ∧ shP ηSub (PA ηSub 0 + q * c) = η := by
  have hgt := pa1_lt_pa0 hη0 hnd hpos; have hdiv := Nat.div_add_mod (PA η 0 - PA η 1 - 1) c
  have hmod : (PA η 0 - PA η 1 - 1) % c < c := Nat.mod_lt _ (by omega)
  set diff := PA η 0 - PA η 1; set q := (diff - 1) / c; have hcq : c * q = q * c := mul_comm c q
  have hv_odd : Odd (PA η 0 - q * c) := by
    obtain ⟨a, ha⟩ := ho _ (pa0_mem hη0); obtain ⟨b, rfl⟩ := hc_ev
    have : q * (b + b) = 2 * (q * b) := by ring
    exact ⟨a - q * b, by omega⟩
  obtain ⟨hsub_pos, hsub_nd, hsub_odd, hsub_sum, hsub0, hsub1⟩ :=
    shP_props hη0 hnd hpos ho (by omega) hv_odd (by omega)
  set ηSub := shP η (PA η 0 - q * c)
  have hsub_ne : ηSub ≠ 0 := fun h0 ↦ by rw [h0, pa_zero] at hsub0; omega
  exact ⟨by omega, by omega, by omega, hsub_pos, hsub_nd, hsub_odd, hsub_sum, hsub0, hsub1,
    hsub_ne, shP_of_pos (by omega), by rw [hsub0, hsub1]; omega,
    shP_back hη0 (by omega) (by rw [hsub0]; omega) (by rw [hsub0]; omega) hsub0⟩
private lemma mkU_mem_phiUSet {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) {c d n : ℕ}
    (hc : Even c) (hc2 : 2 ≤ c) (hd : Odd d) (hsum : s.sum + c * d = n)
    (hodd : ∀ x ∈ s, Odd x) (hdiff : PA s 0 - PA s 1 ≤ c) :
    mkU s hs c d ∈ phiUSet n := by
  rw [mem_phiUSet]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [mkU_c]
  · rwa [mkU_c]
  · rwa [mkU_d]
  · rwa [mkU_c, mkU_d, mkU_fst]
  · rwa [mkU_parts]
  · rw [partAt_eq_pa, partAt_eq_pa, mkU_parts, mkU_c]; exact hdiff
private lemma phiStep2_props {n c : ℕ} {η : Multiset ℕ} (hnd : η.Nodup) (ho : ∀ y ∈ η, Odd y)
    (hpos : ∀ y ∈ η, 0 < y) (hc_ev : Even c) (hc2 : 2 ≤ c) (hsum : η.sum + c = n)
    (h1c : 1 ∈ η → c + 1 ∉ η) (hno1c : 1 ∉ η → 4 ≤ c ∧ c - 1 ∉ η) :
    ∃ ht_pos : ∀ y ∈ (phiStep2 η c).1, 0 < y,
      mkU (phiStep2 η c).1 ht_pos (phiStep2 η c).2.1 (phiStep2 η c).2.2 ∈ phiUSet n := by
  by_cases hη0 : η = 0
  · subst hη0; simp only [phiStep2, ↓reduceIte]
    exact ⟨by simp, mkU_mem_phiUSet _ hc_ev hc2 ⟨0, rfl⟩
      (by simp at hsum; simp; omega) (by simp) (by simp [pa_def])⟩
  · obtain ⟨hr_le, hr_pos, _, hsub_pos, _, hsub_odd, hsub_sum, hsub0, hsub1, hsub_ne, hsub_def,
      hsub_diff, _⟩ := phiStep2_shift hη0 hnd ho hpos hc_ev hc2
    set q := (PA η 0 - PA η 1 - 1) / c; set ηSub := shP η (PA η 0 - q * c)
    have hcq : c * q = q * c := mul_comm c q; by_cases hq_ev : Even q
    · rw [show phiStep2 η c = (ηSub, c, q + 1) by rw [phiStep2, iteR hη0, iteL hq_ev]]
      exact ⟨hsub_pos, mkU_mem_phiUSet _ hc_ev hc2
        (by obtain ⟨t, ht⟩ := hq_ev; exact ⟨t, by dsimp; omega⟩)
        (by dsimp; rw [mul_add, mul_one, hcq]; omega) hsub_odd hsub_diff⟩
    · have hq_odd : Odd q := Nat.not_even_iff_odd.mp hq_ev
      have hq1 : 1 ≤ q := by obtain ⟨t, ht⟩ := hq_odd; omega
      have hqc1 : c * 1 ≤ q * c := by nlinarith
      by_cases h1 : 1 ∉ η
      · obtain ⟨hc4, _⟩ := hno1c h1
        rw [show phiStep2 η c = ((c - 1) ::ₘ 1 ::ₘ ηSub, c, q) by
          rw [phiStep2, iteR hη0, iteR hq_ev, iteL h1]]
        have hd1 := pa_cons_diff_le hsub_ne (by omega) (u := 1) (by omega) hsub_diff
        have hd2 := pa_cons_diff_le (by simp : (1 ::ₘ ηSub) ≠ 0) hd1.2 (u := c -
            1) (by omega) hd1.1
        refine ⟨fun y hy ↦ by
            rcases Multiset.mem_cons.mp hy with rfl | hy1 <;>
              [omega; rcases Multiset.mem_cons.mp hy1 with rfl | hy2 <;> [omega;
                exact hsub_pos y hy2]], ?_⟩
        exact mkU_mem_phiUSet _ hc_ev hc2 hq_odd
          (by dsimp; rw [Multiset.sum_cons, Multiset.sum_cons]; omega) (fun y hy ↦ by
            rcases Multiset.mem_cons.mp hy with rfl | hy1
            · obtain ⟨b, rfl⟩ := hc_ev; exact ⟨b - 1, by omega⟩
            · rcases Multiset.mem_cons.mp hy1 with rfl | hy2 <;> [exact ⟨0, rfl⟩;
                exact hsub_odd y hy2])
          hd2.1
      · have hnot1 := h1; push Not at h1
        rw [show phiStep2 η c = ((c + 1) ::ₘ ηSub.erase 1, c, q) by
          rw [phiStep2, iteR hη0, iteR hq_ev, iteR hnot1]]
        have h1_er : 1 ∈ η.erase (PA η 0) := mem_erase_of_ne (by omega) |>.mpr h1
        have hη1_ge1 : 1 ≤ PA η 1 := by rw [← pa_er0 hη0 0]; exact le_pa0 h1_er
        have h1_sub : 1 ∈ ηSub := hsub_def ▸ mem_cons_of_mem h1_er
        refine ⟨fun y hy ↦ by rcases Multiset.mem_cons.mp hy with rfl | hy1 <;>
              [omega; exact hsub_pos y (mem_of_mem_erase hy1)], ?_⟩
        refine mkU_mem_phiUSet _ hc_ev hc2 hq_odd ?_ ?_ ?_
        · dsimp; rw [Multiset.sum_cons]; have hs := congrArg Multiset.sum (cons_erase h1_sub)
          rw [Multiset.sum_cons] at hs; omega
        · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy1 <;>
            [(obtain ⟨b, rfl⟩ := hc_ev; exact ⟨b, by omega⟩);
              exact hsub_odd y (mem_of_mem_erase hy1)]
        · dsimp; set s' := ηSub.erase 1
          have hs'_eq : s' = (PA η 0 - q * c) ::ₘ (η.erase (PA η 0)).erase 1 := by
            dsimp [s']; rw [hsub_def, erase_cons_tail _ (by omega)]
          have hs'_ne : s' ≠ 0 := by rw [hs'_eq]; simp
          have hs'0 : PA s' 0 = PA η 0 - q * c := by
            rw [hs'_eq]; refine pa_cons0 fun z hz ↦ ?_
            have hle1 := le_pa0 (mem_of_mem_erase hz); rw [pa_er0 hη0 0, zero_add] at hle1; omega
          by_cases hle : PA s' 0 ≤ c + 1
          · have hall : ∀ z ∈ s', z ≤ c + 1 := fun z hz ↦ (le_pa0 hz).trans hle
            change PA ((c + 1) ::ₘ s') 0 - PA ((c + 1) ::ₘ s') 1 ≤ c
            rw [pa_cons0 hall, pa_consS hall 0, hs'0]; omega
          · push Not at hle; rw [hs'0] at hle
            have hη1_ne1 : PA η 1 ≠ 1 := fun heq ↦ by
              have hle' : PA η 0 - PA η 1 - q * c ≤ c := hr_le; rw [heq] at hle'; omega
            have hη1_mem : PA η 1 ∈ (η.erase (PA η 0)).erase 1 :=
              (mem_erase_of_ne hη1_ne1).mpr
                (by rw [← pa_er0 hη0 0]; exact pa0_mem fun h0 ↦ by simp [h0] at h1_er)
            have hs'1_ge : PA η 1 ≤ PA s' 1 := by
              rw [← pa_er0 hs'_ne 0, hs'0, hs'_eq, erase_cons_head]; exact le_pa0 hη1_mem
            have hdiff_s' : PA s' 0 - PA s' 1 ≤ c := by
              rw [hs'0]
              exact (Nat.sub_le_sub_left hs'1_ge _).trans (by
                rw [← hsub0, ← hsub1]; exact hsub_diff)
            exact (pa_cons_diff_le hs'_ne (by rw [hs'0]; omega) le_rfl hdiff_s').1

/-- The map $\psi : A(n) \to U(n)$ from Section 5.2 of the paper. -/
def phiPsi {n : ℕ} (hn : 2 ≤ n) (x : phiASet n) : phiUSet n :=
  let sc := phiStep1 x.1.2.1.parts x.1.2.2; let t := phiStep2 sc.1 sc.2
  have h1 := phiStep1_spec hn x.2
  have h2 := phiStep2_props h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1
    h1.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.1
  ⟨mkU t.1 h2.choose t.2.1 t.2.2, h2.choose_spec⟩

private lemma phiPsi_def {n : ℕ} (hn : 2 ≤ n) (x : phiASet n) :
    ((phiPsi hn x).1.2.1.parts, (phiPsi hn x).1.2.2.1, (phiPsi hn x).1.2.2.2) =
      phiStep2 (phiStep1 x.1.2.1.parts x.1.2.2).1 (phiStep1 x.1.2.1.parts x.1.2.2).2 := by
  simp [phiPsi]
private lemma phiStep2_snd (η : Multiset ℕ) (c : ℕ) : (phiStep2 η c).2.1 = c := by
  by_cases h0 : η = 0 <;> simp [phiStep2, h0]; split_ifs <;> rfl
private def Step2Inv (c d : ℕ) (η ξ : Multiset ℕ) : Prop :=
  (ξ = 0 ∧ η = 0 ∧ d = 1) ∨
  (ξ ≠ 0 ∧ Even (d - 1) ∧ ξ.Nodup ∧ (1 ∈ η → 1 ∈ ξ) ∧ (∀ z ∈ ξ.erase (PA ξ 0), z ∈ η) ∧
    PA ξ 0 ≤ PA η 0 ∧ η = shP ξ (PA ξ 0 + (d - 1) * c)) ∨
  (ξ ≠ 0 ∧ Odd d ∧ 4 ≤ c ∧ 1 ∉ η ∧ 1 ∈ ξ ∧ c - 1 ∈ ξ ∧ c + 1 ≤ PA η 0 ∧
    (ξ = {c - 1, 1, 1} ∨ DupShape (c - 1) (c - 3) ξ ∨ ξ.Nodup) ∧
    let sub := (ξ.erase (c - 1)).erase 1; η = shP sub (PA sub 0 + d * c)) ∨
  (ξ ≠ 0 ∧ Odd d ∧ 1 ∈ η ∧ 1 ∉ ξ ∧ c + 1 ∈ ξ ∧ (ξ.Nodup ∨ DupShape (c + 1) (c - 1) ξ) ∧
    let sub := 1 ::ₘ ξ.erase (c + 1); PA sub 0 - PA sub 1 ≤ c ∧ η = shP sub (PA sub 0 + d * c))
private lemma phiStep2_inv {c d : ℕ} {η ξ : Multiset ℕ} (hnd : η.Nodup) (ho : ∀ y ∈ η, Odd y)
    (hpos : ∀ y ∈ η, 0 < y) (hc_ev : Even c) (hc2 : 2 ≤ c) (h1c : 1 ∈ η → c + 1 ∉ η)
    (hno1c : 1 ∉ η → 4 ≤ c ∧ c - 1 ∉ η) (hstep2 : phiStep2 η c = (ξ, c, d)) :
    Step2Inv c d η ξ := by
  by_cases hη0 : η = 0
  · subst hη0; simp only [phiStep2, ↓reduceIte, Prod.mk.injEq] at hstep2
    exact Or.inl ⟨hstep2.1.symm, rfl, hstep2.2.2.symm⟩
  · obtain ⟨_, hr_pos, _, _, hsub_nd, _, _, hsub0, hsub1, hsub_ne, hsub_def, _, hback_sub⟩ :=
      phiStep2_shift hη0 hnd ho hpos hc_ev hc2
    set q := (PA η 0 - PA η 1 - 1) / c; set ηSub := shP η (PA η 0 - q * c)
    rw [phiStep2, iteR hη0] at hstep2
    change (if Even q then (ηSub, c, q + 1)
      else if 1 ∉ η then ((c - 1) ::ₘ 1 ::ₘ ηSub, c, q) else ((c + 1) ::ₘ ηSub.erase 1, c, q)) =
        (ξ, c, d) at hstep2
    by_cases hq_ev : Even q
    · rw [iteL hq_ev, Prod.mk.injEq] at hstep2; obtain ⟨hξ, hcd⟩ := hstep2
      obtain ⟨_, hd_eq⟩ := Prod.mk.inj hcd; subst hξ; rw [← hd_eq]
      refine Or.inr (Or.inl ⟨hsub_ne, by simpa using hq_ev, hsub_nd, ?_, ?_, ?_, ?_⟩)
      · intro h1; by_cases hm0 : PA η 0 = 1
        · have hq0 : q = 0 := by dsimp [q]; rw [hm0, show PA η 1 = 0 by omega]; simp
          rw [hsub_def, hm0, hq0]; simp
        · exact hsub_def ▸ mem_cons_of_mem (mem_erase_of_ne (Ne.symm hm0) |>.mpr h1)
      · intro z hz; rw [hsub0, hsub_def, erase_cons_head] at hz; exact mem_of_mem_erase hz
      · rw [hsub0]; omega
      · simpa using hback_sub.symm
    · have hq_odd : Odd q := Nat.not_even_iff_odd.mp hq_ev
      have hq1 : 1 ≤ q := by obtain ⟨t, ht⟩ := hq_odd; omega
      have hqc1 : c * 1 ≤ q * c := by nlinarith
      have hη0_ge : c + 1 ≤ PA η 0 := by omega
      rw [iteR hq_ev] at hstep2; by_cases h1 : 1 ∉ η
      · obtain ⟨hc4, hnot_cm1⟩ := hno1c h1; rw [iteL h1, Prod.mk.injEq] at hstep2
        obtain ⟨hξ, hcd⟩ := hstep2; obtain ⟨_, rfl⟩ := Prod.mk.inj hcd
        have hsub_rec : (ξ.erase (c - 1)).erase 1 = ηSub := by rw [← hξ]; simp
        refine Or.inr (Or.inr (Or.inl ⟨by rw [← hξ]; simp, hq_odd, hc4, h1,
          by rw [← hξ]; exact mem_cons_of_mem (mem_cons_self 1 _),
          by rw [← hξ]; exact mem_cons_self _ _, hη0_ge, ?_,
          by dsimp only; rw [hsub_rec]; exact hback_sub.symm⟩))
        by_cases hnd_ξ : ξ.Nodup
        · exact Or.inr (Or.inr hnd_ξ)
        · have hnd_or : 1 ∈ ηSub ∨ c - 1 ∈ ηSub := by
            by_contra hnor; push Not at hnor; apply hnd_ξ
            rw [← hξ, Multiset.nodup_cons, Multiset.nodup_cons]; refine ⟨?_, hnor.1, hsub_nd⟩
            rw [Multiset.mem_cons]; rintro (heq | hm) <;> [omega; exact hnor.2 hm]
          rcases hnd_or with h1_sub | hcm1_sub
          · rw [hsub_def] at h1_sub; rcases Multiset.mem_cons.mp h1_sub with hv1 | h1_er
            · have her0 : η.erase (PA η 0) = 0 := by
                by_contra hne
                have hpos_m := hpos _ (mem_of_mem_erase (pa0_mem hne))
                have her_eq := pa_er0 hη0 0; rw [zero_add] at her_eq; omega
              left; rw [← hξ, hsub_def, hv1, her0]; rfl
            · exact absurd (mem_of_mem_erase h1_er) h1
          · rw [hsub_def] at hcm1_sub
            rcases Multiset.mem_cons.mp hcm1_sub with hv_cm1 | hcm1_er
            · have hv_eq : PA η 0 - q * c = c - 1 := hv_cm1.symm
              right; left
              have hξ_form : ξ = (c - 1) ::ₘ (c - 1) ::ₘ (1 ::ₘ η.erase (PA η 0)) := by
                rw [← hξ, hsub_def, hv_eq, cons_swap 1 (c - 1)]
              have hall_lt : ∀ z ∈ 1 ::ₘ η.erase (PA η 0), z ≤ c - 3 := fun z hz ↦ by
                rcases Multiset.mem_cons.mp hz with rfl | hze
                · omega
                · have hz_le : z ≤ PA η 1 := by rw [← pa_er0 hη0 0]; exact le_pa0 hze
                  obtain ⟨mz, hmz⟩ := ho z (mem_of_mem_erase hze)
                  obtain ⟨mc, hmc⟩ := hc_ev; omega
              have hnd_r : (1 ::ₘ η.erase (PA η 0)).Nodup :=
                Multiset.nodup_cons.mpr ⟨fun hm ↦ h1 (mem_of_mem_erase hm),
                  (Multiset.nodup_cons.mp (cons_erase (pa0_mem hη0) ▸ hnd)).2⟩
              have hnot_r : c - 1 ∉ 1 ::ₘ η.erase (PA η 0) := by
                rw [Multiset.mem_cons]; rintro (heq | hm) <;> [omega;
                  exact hnot_cm1 (mem_of_mem_erase hm)]
              exact hξ_form ▸ dupShape_cons (by omega) hnd_r hnot_r hall_lt
            · exact absurd (mem_of_mem_erase hcm1_er) hnot_cm1
      · have hnot1 := h1; push Not at h1; have hnot_cp1 := h1c h1
        rw [iteR hnot1, Prod.mk.injEq] at hstep2; obtain ⟨hξ, hcd⟩ := hstep2
        obtain ⟨_, rfl⟩ := Prod.mk.inj hcd
        have h1_er : 1 ∈ η.erase (PA η 0) := mem_erase_of_ne (by omega) |>.mpr h1
        have h1_sub : 1 ∈ ηSub := hsub_def ▸ mem_cons_of_mem h1_er
        have hnd_er := Multiset.nodup_cons.mp (by rw [cons_erase h1_sub]; exact hsub_nd)
        have h1_not_ξ : 1 ∉ ξ := fun hm ↦ by
          rw [← hξ] at hm; rcases Multiset.mem_cons.mp hm with heq | her <;> [omega;
            exact hnd_er.1 her]
        have hsub_rec : 1 ::ₘ ξ.erase (c + 1) = ηSub := by
          rw [← hξ, erase_cons_head, cons_erase h1_sub]
        refine Or.inr (Or.inr (Or.inr ⟨by rw [← hξ]; simp, hq_odd, h1, h1_not_ξ,
          by rw [← hξ]; exact mem_cons_self _ _, ?_, by rw [hsub_rec, hsub0, hsub1]; omega,
          by rw [hsub_rec]; exact hback_sub.symm⟩))
        by_cases hnd_ξ : ξ.Nodup
        · exact Or.inl hnd_ξ
        · right; have hcp1_sub : c + 1 ∈ ηSub.erase 1 := by
            by_contra hnot; exact hnd_ξ (hξ ▸ Multiset.nodup_cons.mpr ⟨hnot, hnd_er.2⟩)
          have hcp1_in := mem_of_mem_erase hcp1_sub; rw [hsub_def] at hcp1_in
          rcases Multiset.mem_cons.mp hcp1_in with hv_cp1 | hcp1_er
          · have hv_eq : PA η 0 - q * c = c + 1 := hv_cp1.symm
            have hξ_form : ξ = (c + 1) ::ₘ (c + 1) ::ₘ (η.erase (PA η 0)).erase 1 := by
              rw [← hξ, hsub_def, hv_eq, erase_cons_tail _ (by omega)]
            have hall_lt : ∀ z ∈ (η.erase (PA η 0)).erase 1, z ≤ c - 1 := fun z hz ↦ by
              have hze := mem_of_mem_erase hz
              have hz_le : z ≤ PA η 1 := by rw [← pa_er0 hη0 0]; exact le_pa0 hze
              obtain ⟨mz, hmz⟩ := ho z (mem_of_mem_erase hze); obtain ⟨mc, hmc⟩ := hc_ev; omega
            have hnd_r : ((η.erase (PA η 0)).erase 1).Nodup :=
              (Multiset.nodup_cons.mp (cons_erase h1_er ▸
                (Multiset.nodup_cons.mp (cons_erase (pa0_mem hη0) ▸ hnd)).2)).2
            have hnot_r : c + 1 ∉ (η.erase (PA η 0)).erase 1 := fun hm ↦
              hnot_cp1 (mem_of_mem_erase (mem_of_mem_erase hm))
            exact hξ_form ▸ dupShape_cons (by omega) hnd_r hnot_r hall_lt
          · exact absurd (mem_of_mem_erase hcp1_er) hnot_cp1
/-- Internal helper `fib` for the $\psi : A(n) \to U(n)$ fiber analysis. -/
def fib {n : ℕ} (hn : 2 ≤ n) (y : Σ m : ℕ, m.Partition × ℕ × ℕ) :
    Finset {x // x ∈ phiASet n} :=
  (phiASet n).attach.filter fun x ↦ (phiPsi hn x).1 = y
private lemma step12_of_mem_fiber {n m c d : ℕ} (hn : 2 ≤ n) {p : m.Partition}
    {x : {x // x ∈ phiASet n}} (hx : x ∈ fib hn ⟨m, p, c, d⟩) :
    (phiStep1 x.1.2.1.parts x.1.2.2).2 = c ∧
      phiStep2 (phiStep1 x.1.2.1.parts x.1.2.2).1 c = (p.parts, c, d) := by
  have heq : (phiPsi hn x).1 = ⟨m, p, c, d⟩ := (mem_filter.mp hx).2
  have hdef := phiPsi_def hn x; rw [heq] at hdef
  have hc : (phiStep1 x.1.2.1.parts x.1.2.2).2 = c := by
    simpa [phiStep2_snd] using congrArg (fun t ↦ t.2.1) hdef.symm
  exact ⟨hc, hc ▸ hdef.symm⟩
private lemma mem_fiber_inv {n m c d : ℕ} (hn : 2 ≤ n) {p : m.Partition}
    {x : {x // x ∈ phiASet n}} (hx : x ∈ fib hn ⟨m, p, c, d⟩) :
    let η := (phiStep1 x.1.2.1.parts x.1.2.2).1
    (phiStep1 x.1.2.1.parts x.1.2.2).2 = c ∧ (1 ∈ η → c + 1 ∉ η) ∧
      (1 ∉ η → 4 ≤ c ∧ c - 1 ∉ η) ∧ (∀ y ∈ η, Odd y) ∧ Step2Inv c d η p.parts := by
  obtain ⟨hc, hs2⟩ := step12_of_mem_fiber hn hx; have hp := phiStep1_spec hn x.2; rw [hc] at hp
  exact ⟨hc, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.1,
    phiStep2_inv hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
      hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 hs2⟩
private lemma card_subset_le_one_of_step1 {n : ℕ} (hn : 2 ≤ n)
    {S : Finset {x // x ∈ phiASet n}} {η : Multiset ℕ} {c : ℕ}
    (hmap : ∀ x ∈ S, phiStep1 x.1.2.1.parts x.1.2.2 = (η, c)) (h1_or_gt : 1 ∈ η ∨ c - 3 <
      PA η 0) :
    S.card ≤ 1 :=
  (card_le_card_of_injOn Subtype.val
    (fun x hx ↦ mem_coe.mpr (mem_filter.mpr ⟨x.2, hmap x (mem_coe.mp hx)⟩))
    (fun _ _ _ _ h ↦ Subtype.ext h)).trans (card_phiStep1_fiber_le_one n hn η c h1_or_gt)
private lemma card_subset_le_two_of_step1 {n : ℕ} (hn : 2 ≤ n)
    {S : Finset {x // x ∈ phiASet n}} {η : Multiset ℕ} {c : ℕ}
    (hmap : ∀ x ∈ S, phiStep1 x.1.2.1.parts x.1.2.2 = (η, c)) : S.card ≤ 2 :=
  (card_le_card_of_injOn Subtype.val
    (fun x hx ↦ mem_coe.mpr (mem_filter.mpr ⟨x.2, hmap x (mem_coe.mp hx)⟩))
    (fun _ _ _ _ h ↦ Subtype.ext h)).trans (card_phiStep1_fiber_le_two n hn η c)
private lemma card_filter_not_isEv_le_one {n m c d : ℕ} (hn : 2 ≤ n) {p : m.Partition}
    (hp0 : p.parts ≠ 0) :
    let ηEv := shP p.parts (PA p.parts 0 + (d - 1) * c)
    ((fib hn ⟨m, p, c, d⟩).filter fun x ↦ (phiStep1 x.1.2.1.parts x.1.2.2).1 ≠ ηEv).card ≤ 1 := by
  intro ηEv
  let subOdd := if 1 ∈ p.parts then (p.parts.erase (c - 1)).erase 1 else 1 ::ₘ p.parts.erase (c +
    1)
  let ηOdd := shP subOdd (PA subOdd 0 + d * c)
  have hmap : ∀ x ∈ (fib hn ⟨m, p, c, d⟩).filter
      (fun x ↦ (phiStep1 x.1.2.1.parts x.1.2.2).1 ≠ ηEv),
      phiStep1 x.1.2.1.parts x.1.2.2 = (ηOdd, c) ∧ (1 ∈ ηOdd ∨ c - 3 < PA ηOdd 0) :=
    fun x hx ↦ by
      obtain ⟨hxF, hnotE⟩ := mem_filter.mp hx; obtain ⟨hc_x, _, _, _, hinv⟩ :=
        mem_fiber_inv hn hxF
      rcases hinv with ⟨h0, _⟩ | ⟨_, _, _, _, _, _, hη⟩ | ⟨_, _, _, _, h1ξ, _, hle, _, hη⟩ |
          ⟨_, _, h1η, hno1ξ, _, _, _, hη⟩
      · exact absurd h0 hp0
      · exact absurd hη hnotE
      · have hη_eq : (phiStep1 x.1.2.1.parts x.1.2.2).1 = ηOdd := by
          dsimp [ηOdd, subOdd]; rw [iteL h1ξ]; exact hη
        exact ⟨Prod.ext hη_eq hc_x, Or.inr (by rw [← hη_eq]; omega)⟩
      · have hη_eq : (phiStep1 x.1.2.1.parts x.1.2.2).1 = ηOdd := by
          dsimp [ηOdd, subOdd]; rw [iteR hno1ξ]; exact hη
        exact ⟨Prod.ext hη_eq hc_x, Or.inl (hη_eq ▸ h1η)⟩
  by_cases hemp : ((fib hn ⟨m, p, c, d⟩).filter
      fun x ↦ (phiStep1 x.1.2.1.parts x.1.2.2).1 ≠ ηEv) = ∅
  · simp [hemp]
  · obtain ⟨x₂, hx₂⟩ := nonempty_iff_ne_empty.mpr hemp
    exact card_subset_le_one_of_step1 hn (fun x hx ↦ (hmap x hx).1) (hmap x₂ hx₂).2

/-- Every fiber of `phiPsi hn` has cardinality at most `2`. -/
theorem card_filter_phiPsi_eq_le_two {n : ℕ} (hn : 2 ≤ n) (y : phiUSet n) :
    ((phiASet n).attach.filter (fun x ↦ phiPsi hn x = y)).card ≤ 2 := by
  have hfib_eq : ((phiASet n).attach.filter (fun x ↦ phiPsi hn x = y)) = fib hn y.1 := by
    ext x; simp only [fib, mem_filter]; exact and_congr_right' Subtype.ext_iff
  rw [hfib_eq]; rcases y with ⟨⟨m, p, c, d⟩, hyU⟩; dsimp only at hyU ⊢
  by_cases hξ0 : p.parts = 0
  · refine card_subset_le_two_of_step1 hn (η := 0) (c := c) fun x hx ↦ ?_
    obtain ⟨hc_eq, _, _, _, hinv⟩ := mem_fiber_inv hn hx
    rcases hinv with ⟨_, hη0, _⟩ | ⟨hne, _⟩ | ⟨hne, _⟩ | ⟨hne, _⟩ <;>
      [exact Prod.ext hη0 hc_eq; exact absurd hξ0 hne; exact absurd hξ0 hne; exact absurd hξ0 hne]
  · let ηEv := shP p.parts (PA p.parts 0 + (d - 1) * c)
    let isEv : {x // x ∈ phiASet n} → Prop := fun x ↦ (phiStep1 x.1.2.1.parts x.1.2.2).1 = ηEv
    by_cases hall_ev : ∀ x ∈ fib hn ⟨m, p, c, d⟩, isEv x
    · exact card_subset_le_two_of_step1 hn (η := ηEv) (c := c) fun x hx ↦
        Prod.ext (hall_ev x hx) (step12_of_mem_fiber hn hx).1
    · push Not at hall_ev; obtain ⟨x₀, hx₀, hnot_ev₀⟩ := hall_ev
      obtain ⟨_, _, _, _, hinv₀⟩ := mem_fiber_inv hn hx₀
      have hξ0_big : c - 1 ≤ PA p.parts 0 := by
        rcases hinv₀ with ⟨h0, _⟩ | ⟨_, _, _, _, _, _, hη⟩ | ⟨_, _, _, _, _, hcm1, _, _, _⟩ |
            ⟨_, _, _, _, hcp1, _, _, _⟩
        · exact absurd h0 hξ0
        · exact absurd hη hnot_ev₀
        · exact le_pa0 hcm1
        · exact (by omega : c - 1 ≤ c + 1).trans (le_pa0 hcp1)
      rw [show (2 : ℕ) = 1 + 1 from rfl,
        ← card_filter_add_card_filter_not (s := fib hn ⟨m, p, c, d⟩) (p := isEv)]
      refine add_le_add ?_ (card_filter_not_isEv_le_one hn hξ0)
      by_cases hemp : (fib hn ⟨m, p, c, d⟩).filter isEv = ∅
      · simp [hemp]
      · obtain ⟨x₁, hx₁⟩ := nonempty_iff_ne_empty.mpr hemp
        obtain ⟨hx₁F, hx₁E⟩ := mem_filter.mp hx₁; obtain ⟨hc₁, _, _, _, hinv₁⟩ :=
          mem_fiber_inv hn hx₁F
        have h1gt : 1 ∈ ηEv ∨ c - 3 < PA ηEv 0 := by
          rw [← hx₁E]; rcases hinv₁ with ⟨h0, _⟩ | ⟨_, _, _, _, _, hle, _⟩ |
              ⟨_, _, _, _, _, _, hle, _, _⟩ | ⟨_, _, h1, _⟩
          · exact absurd h0 hξ0
          · have hc2 := (mem_phiUSet.mp hyU).2.1; dsimp only at hc2; exact Or.inr (by omega)
          · exact Or.inr (by omega)
          · exact Or.inl h1
        exact card_subset_le_one_of_step1 hn (fun x hx ↦
          Prod.ext (mem_filter.mp hx).2 (step12_of_mem_fiber hn (mem_filter.mp hx).1).1) h1gt

/-- Internal helper `card_fiber_le_one_of_no_odd` for the $\psi : A(n) \to U(n)$ fiber analysis. -/
theorem card_fiber_le_one_of_no_odd {n : ℕ} (hn : 2 ≤ n)
    {y : Σ m : ℕ, m.Partition × ℕ × ℕ} (h0_pos : 0 < PA y.2.1.parts 0)
    (h0_gt : y.2.2.1 - 3 < PA y.2.1.parts 0)
    (hno_odd1 : 1 ∈ y.2.1.parts → y.2.2.1 < 4 ∨ y.2.2.1 - 1 ∉ y.2.1.parts)
    (hno_odd2 : 1 ∉ y.2.1.parts → y.2.2.1 + 1 ∉ y.2.1.parts ∨
      y.2.2.1 < PA (1 ::ₘ y.2.1.parts.erase (y.2.2.1 + 1)) 0 -
        PA (1 ::ₘ y.2.1.parts.erase (y.2.2.1 + 1)) 1) : (fib hn y).card ≤ 1 := by
  rcases y with ⟨m, p, c, d⟩; dsimp only at *
  by_cases hemp : fib hn ⟨m, p, c, d⟩ = ∅
  · simp [hemp]
  · obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.mpr hemp
    let ηEv := shP p.parts (PA p.parts 0 + (d - 1) * c)
    have hmap : ∀ x ∈ fib hn ⟨m, p, c, d⟩,
        phiStep1 x.1.2.1.parts x.1.2.2 = (ηEv, c) ∧ c - 3 < PA ηEv 0 := fun x hx ↦ by
      obtain ⟨hc_x, _, _, _, hinv⟩ := mem_fiber_inv hn hx
      rcases hinv with ⟨h0, _⟩ | ⟨_, _, _, _, _, hle, hη⟩ | ⟨_, _, hc4, _, h1ξ, hcm1, _, _, _⟩ |
          ⟨_, _, _, hno1ξ, hcp1, _, hdiff, _⟩
      · exfalso; rw [h0, pa_zero] at h0_pos; omega
      · exact ⟨Prod.ext hη hc_x, by
          have hη' : (phiStep1 x.1.2.1.parts x.1.2.2).1 = ηEv := hη; rw [← hη']; omega⟩
      · exfalso; rcases hno_odd1 h1ξ with hlt4 | hnot <;> [omega; exact hnot hcm1]
      · exfalso; rcases hno_odd2 hno1ξ with hnot | hgt <;> [exact hnot hcp1; omega]
    exact card_subset_le_one_of_step1 hn (fun x hx ↦ (hmap x hx).1) (Or.inr (hmap x₀ hx₀).2)
/-- Internal helper `card_fiber_eq_zero_of_forbidden` for the $\psi : A(n) \to U(n)$ fiber
  analysis. -/
theorem card_fiber_eq_zero_of_forbidden {n : ℕ} (hn : 2 ≤ n)
    {y : Σ m : ℕ, m.Partition × ℕ × ℕ}
    (h0_pos : 0 < PA y.2.1.parts 0)
    (hno_odd1 : 1 ∈ y.2.1.parts → y.2.2.1 < 4 ∨ y.2.2.1 - 1 ∉ y.2.1.parts)
    (hno_odd2 : 1 ∉ y.2.1.parts → y.2.2.1 + 1 ∉ y.2.1.parts)
    (hno_ev : (1 ∈ y.2.1.parts ∧ y.2.2.1 + 1 ∈ y.2.1.parts ∧ y.2.2.1 + 1 < PA y.2.1.parts 0) ∨
      (1 ∉ y.2.1.parts ∧ y.2.2.1 - 1 ∈ y.2.1.parts ∧ y.2.2.1 - 1 < PA y.2.1.parts 0)) :
    (fib hn y).card = 0 := by
  rcases y with ⟨m, p, c, d⟩; dsimp only at *
  rw [Finset.card_eq_zero, eq_empty_iff_forall_notMem]; intro x hx
  obtain ⟨_, h1c, hno1c, _, hinv⟩ := mem_fiber_inv hn hx
  rcases hinv with ⟨h0, _⟩ | ⟨_, _, _, h1_imp, her_sub, _, _⟩ |
      ⟨_, _, hc4, _, h1ξ, hcm1, _, _, _⟩ | ⟨_, _, _, hno1ξ, hcp1, _, _, _⟩
  · rw [h0, pa_zero] at h0_pos; omega
  · rcases hno_ev with ⟨h1ξ, hcp1ξ, hlt⟩ | ⟨hno1ξ, hcm1ξ, hlt⟩
    · exact h1c (her_sub 1 (mem_erase_of_ne (by omega) |>.mpr h1ξ))
        (her_sub _ (mem_erase_of_ne (by omega) |>.mpr hcp1ξ))
    · exact (hno1c fun h1η ↦ hno1ξ (h1_imp h1η)).2
        (her_sub _ (mem_erase_of_ne (by omega) |>.mpr hcm1ξ))
  · rcases hno_odd1 h1ξ with hlt4 | hnot <;> [omega; exact hnot hcm1]
  · exact hno_odd2 hno1ξ hcp1
/-- Internal helper `phiBadSet` for the $\psi : A(n) \to U(n)$ fiber analysis. -/
def phiBadSet {n : ℕ} (hn : 2 ≤ n) : Finset (Σ m : ℕ, m.Partition × ℕ × ℕ) :=
  (phiUSet n \ phiBSet n).filter fun y ↦ 0 < (fib hn y).card
/-- Internal helper `bad_classification` for the $\psi : A(n) \to U(n)$ fiber analysis. -/
theorem bad_classification {n : ℕ} (hn : 2 ≤ n)
    {y : Σ m : ℕ, m.Partition × ℕ × ℕ} (hy : y ∈ phiBadSet hn) :
    let ξ := y.2.1.parts; let c := y.2.2.1; let d := y.2.2.2
    (4 ≤ c ∧ ξ = phiMuParts c ∧ ξ.Nodup ∧ (d ≠ 1 → (fib hn y).card = 1)) ∨
    (4 ≤ c ∧ ξ = {c - 1, 1, 1} ∧ ¬ ξ.Nodup ∧ (fib hn y).card = 1) ∨
    (4 ≤ c ∧ 1 ∈ ξ ∧ ¬ ξ.Nodup ∧ ξ ≠ {c - 1, 1, 1} ∧ DupShape (c - 1) (c - 3) ξ ∧
      (fib hn y).card = 1) ∨
    (2 ≤ c ∧ 1 ∉ ξ ∧ ¬ ξ.Nodup ∧ DupShape (c + 1) (c - 1) ξ ∧ (fib hn y).card = 1) := by
  rcases y with ⟨m, p, c, d⟩; obtain ⟨hy_sdiff, hpos_fib⟩ := mem_filter.mp hy
  obtain ⟨hyU, hy_notB⟩ := mem_sdiff.mp hy_sdiff
  obtain ⟨hc_ev, hc2, hd_odd, _, hodd_y, _⟩ := mem_phiUSet.mp hyU; dsimp only at *
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hpos_fib
  obtain ⟨_, _, _, _, hinv₀⟩ := mem_fiber_inv hn hx₀; by_cases hnd_ξ : p.parts.Nodup
  · have ⟨hc4, hmu⟩ : 4 ≤ c ∧ p.parts = phiMuParts c := by
      by_contra hnot; exact hy_notB (mem_phiBSet.mpr ⟨hyU, hnd_ξ, hnot⟩)
    refine Or.inl ⟨hc4, hmu, hnd_ξ, fun hd1 ↦ le_antisymm ?_ hpos_fib⟩
    have hd3 : 3 ≤ d := by obtain ⟨t, ht⟩ := hd_odd; omega
    have hmu_ms := pa_muP hc_ev hc4; have hmu_pr := mu_props hc_ev hc4
    have hmap : ∀ x ∈ fib hn ⟨m, p, c, d⟩,
        phiStep1 x.1.2.1.parts x.1.2.2 = (shP p.parts (PA p.parts 0 + (d - 1) * c), c) ∧
          c - 3 < PA (shP p.parts (PA p.parts 0 + (d - 1) * c)) 0 := fun x hx ↦ by
      obtain ⟨hc_x, _, _, hodd_x, hinv⟩ := mem_fiber_inv hn hx
      rcases hinv with ⟨h0, _⟩ | ⟨_, _, _, _, _, _, hη⟩ | ⟨_, _, _, _, h1ξ, hcm1, _, _, hη⟩ |
          ⟨_, _, _, _, hcp1, _⟩
      · exfalso; have := congrArg Multiset.card (h0.symm.trans hmu); rw [muP_cons] at this;
          simp at this
      · have hgt : c - 3 < PA (phiStep1 x.1.2.1.parts x.1.2.2).1 0 := by
          have hpos_v : 0 < PA p.parts 0 + (d - 1) * c := by rw [hmu, hmu_ms.1]; omega
          rw [hη, shP_of_pos (by omega), pa_cons0 fun z hz ↦
            (le_pa0 (mem_of_mem_erase hz)).trans (by omega)]
          have : 2 * c ≤ (d - 1) * c := Nat.mul_le_mul_right c (by omega)
          rw [hmu, hmu_ms.1]; omega
        exact ⟨Prod.ext hη hc_x, hη ▸ hgt⟩
      · exfalso; have hc_card : p.parts.card = 2 := by rw [hmu, muP_cons]; simp
        have h1_er : 1 ∈ p.parts.erase (c - 1) := mem_erase_of_ne (by omega) |>.mpr h1ξ
        have hcard1 := card_erase_of_mem hcm1; have hcard2 := card_erase_of_mem h1_er
        simp only [Nat.pred_eq_sub_one] at hcard1 hcard2
        have hsub0 : (p.parts.erase (c - 1)).erase 1 = 0 := Multiset.card_eq_zero.mp (by omega)
        have hdc_mem : d * c ∈ (phiStep1 x.1.2.1.parts x.1.2.2).1 := by
          dsimp only at hη; rw [hη, hsub0, pa_zero, zero_add,
            shP_of_pos (Nat.mul_pos (by omega) (by omega)).ne']; simp
        obtain ⟨mc, hmc⟩ := hc_ev; obtain ⟨md, hmd⟩ := hodd_x (d * c) hdc_mem
        have hdc_ev : d * c = 2 * (d * mc) := by rw [hmc]; ring
        omega
      · exfalso; rw [hmu, muP_cons] at hcp1
        have htop := hmu_pr.2.2.2.2.1; have hdiff := hmu_pr.2.2.2.2.2; have hlt := hmu_pr.2.2.2.1
        rcases Multiset.mem_cons.mp hcp1 with heq | hmem <;> [omega;
          (rw [Multiset.mem_singleton] at hmem; omega)]
    exact card_subset_le_one_of_step1 hn (fun x hx ↦ (hmap x hx).1) (Or.inr (hmap x₀ hx₀).2)
  · have hp_ne0 : p.parts ≠ 0 := fun h0 ↦ hnd_ξ (h0 ▸ nodup_zero)
    have hfib1 : (fib hn ⟨m, p, c, d⟩).card = 1 := by
      refine le_antisymm ?_ hpos_fib
      convert card_filter_not_isEv_le_one hn (m := m) (p := p) (c := c) (d := d) hp_ne0 using 2
      ext x; simp only [mem_filter]; refine ⟨fun hxF ↦ ⟨hxF, fun hEq ↦ ?_⟩, And.left⟩
      obtain ⟨_, _, _, _, hinv⟩ := mem_fiber_inv hn hxF
      rcases hinv with ⟨h0, _⟩ | ⟨_, _, hnd, _⟩ | ⟨_, _, _, hno1η, h1ξ, _, _, hcases, _⟩ |
          ⟨_, _, h1η, hno1ξ, _, _, _, _⟩
      · exact absurd h0 hp_ne0
      · exact absurd hnd hnd_ξ
      · have hm0_gt : 1 < PA p.parts 0 := by
          rcases hcases with h3 | ⟨_, hm0, _⟩ | hnd
          · have h0 := (pa_two_cons (by omega : 1 ≤ c - 1)
              (fun z hz ↦ by rw [Multiset.mem_singleton.mp hz]) (s := {1})).1
            change PA ({c - 1, 1, 1} : Multiset ℕ) 0 = c - 1 at h0; rw [h3, h0]; omega
          · omega
          · exact absurd hnd hnd_ξ
        have h1_ev : 1 ∈ shP p.parts (PA p.parts 0 + (d - 1) * c) := by
          rw [shP_of_pos (by omega)]
          exact mem_cons_of_mem ((mem_erase_of_ne (by omega)).mpr h1ξ)
        exact hno1η (hEq ▸ h1_ev)
      · have h1_not_ev : 1 ∉ shP p.parts (PA p.parts 0 + (d - 1) * c) := by
          have hp0_pos := (hodd_y _ (pa0_mem hp_ne0)).pos
          have hne0 : PA p.parts 0 + (d - 1) * c ≠ 0 := by omega
          rw [shP_of_pos hne0, Multiset.mem_cons]; rintro (heq | her)
          · have : PA p.parts 0 = 1 := by omega
            exact hno1ξ (this ▸ pa0_mem hp_ne0)
          · exact hno1ξ (mem_of_mem_erase her)
        exact h1_not_ev (hEq ▸ h1η)
    rcases hinv₀ with ⟨h0, _⟩ | ⟨_, _, hnd, _⟩ | ⟨_, _, hc4, _, h1ξ, _, _, hcases, _⟩ |
        ⟨_, _, _, hno1ξ, _, hcases, _, _⟩
    · exact absurd h0 hp_ne0
    · exact absurd hnd hnd_ξ
    · rcases hcases with h3 | hdup | hnd
      · exact Or.inr (Or.inl ⟨hc4, h3, hnd_ξ, hfib1⟩)
      · have hne3 : p.parts ≠ {c - 1, 1, 1} := fun heq ↦ by
          have hnd_er := hdup.2.2.2.1
          rw [heq, show ({c - 1, 1, 1} : Multiset ℕ).erase (c - 1) = {1, 1} from
            erase_cons_head (c - 1) {1, 1}] at hnd_er; simp at hnd_er
        exact Or.inr (Or.inr (Or.inl ⟨hc4, h1ξ, hnd_ξ, hne3, hdup, hfib1⟩))
      · exact absurd hnd hnd_ξ
    rcases hcases with hnd | hdup
    · exact absurd hnd hnd_ξ
    · exact Or.inr (Or.inr (Or.inr ⟨hc2, hno1ξ, hnd_ξ, hdup, hfib1⟩))


/-- Definitional unfolding of `DupShape`. -/
theorem dupShape_def (a b : ℕ) (ξ : Multiset ℕ) :
    DupShape a b ξ ↔ ¬ ξ.Nodup ∧ PA ξ 0 = a ∧ PA ξ 1 = a ∧
      (ξ.erase a).Nodup ∧ ∀ z ∈ (ξ.erase a).erase a, z ≤ b := by rfl

/-- Definitional unfolding of `fib`. -/
theorem fib_def {n : ℕ} (hn : 2 ≤ n) (y : Σ m : ℕ, m.Partition × ℕ × ℕ) :
    fib hn y = (phiASet n).attach.filter fun x ↦ (phiPsi hn x).1 = y := by rfl

/-- Definitional unfolding of `phiBadSet`. -/
theorem phiBadSet_def {n : ℕ} (hn : 2 ≤ n) :
    phiBadSet hn = (phiUSet n \ phiBSet n).filter fun y ↦ 0 < (fib hn y).card := by rfl

end Papers.arxiv_2202_03329
