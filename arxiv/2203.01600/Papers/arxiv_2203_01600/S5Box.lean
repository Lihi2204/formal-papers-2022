module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agata Ciabattoni, Timo Lang, Revantha
   Ramanayake, "A theory of cut-restriction: first steps", arXiv:2203.01600,
   https://arxiv.org/abs/2203.01600. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2203_01600.S5Subst

import Mathlib.Tactic.Ring

/-!
# Modal `□` Trace Lemmas for `S5` Cut-Restriction (Section 4.1)

This module proves `transformLeftBox` and `transformRightBox`, tracing a non-analytic boxed cut
formula `□A` upward through the left and right premises of a cut in `S5` via right-compatibility of
`□` (Section 4.1, lines 1202–1283 of `arXiv:2203.01600`).
-/

public section

namespace Papers.arxiv_2203_01600

namespace S5

universe u

variable {α : Type u}

/-- Left-premise trace for a boxed cut formula `□A` under a boxed cover `(L, R)`. -/
theorem transformLeftBox {s : Sequent α} {A : Formula α}
    {L R : Multiset (Formula α)} (hL : Formula.AllBox L) (hR : Formula.AllBox R)
    (hcov : ∀ F : Formula α, F.IsBox → F ≠ .box A →
      (s.HasSubformula F ∨ F.IsSubformula (.box A)) → F ∈ L ∨ F ∈ R)
    {Γ' Ω : Multiset (Formula α)} (d : Proof Γ' Ω) (hla : d.IsLocallyAnalytic)
    {U : Multiset (Formula α)} {k : ℕ} (hΩ : Ω = U + Multiset.replicate k (.box A))
    (hsubΓ : ∀ F ∈ Γ', s.HasSubformula F ∨ F.IsSubformula (.box A))
    (hsubU : ∀ F ∈ U, s.HasSubformula F ∨ F.IsSubformula (.box A))
    (hno : k > 0 → (∀ F ∈ Γ', ¬ (Formula.box A).IsSubformula F) ∧
      (∀ F ∈ U, ¬ (Formula.box A).IsSubformula F)) :
    (∃ q : Proof (Γ' + L) (U + R), q.AllNonAnalyticLt (Formula.box A).size) ∨
    (∃ p : Proof L (A ::ₘ R), p.AllNonAnalyticLt (Formula.box A).size) := by
  induction d generalizing U k with
  | init p =>
    by_cases hk : k = 0
    · subst hk
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      left
      refine ⟨(Proof.w L R (Proof.init p)).cast rfl (by rw [hΩ]), ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_w]
      exact Proof.allNonAnalyticLt_init _ _
    · have hmem : Formula.box A ∈ ({Formula.atom p} : Multiset (Formula α)) := by
        rw [hΩ]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hk, rfl⟩))
      rw [Multiset.mem_singleton] at hmem; cases hmem
  | topR =>
    by_cases hk : k = 0
    · subst hk
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      left
      refine ⟨(Proof.w L R Proof.topR).cast rfl (by rw [hΩ]), ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_w]
      exact Proof.allNonAnalyticLt_topR _
    · have hmem : Formula.box A ∈ ({Formula.top} : Multiset (Formula α)) := by
        rw [hΩ]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hk, rfl⟩))
      rw [Multiset.mem_singleton] at hmem; cases hmem
  | botL =>
    by_cases hk : k = 0
    · subst hk
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      left
      refine ⟨(Proof.w L R Proof.botL).cast rfl (by rw [hΩ]), ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_w]
      exact Proof.allNonAnalyticLt_botL _
    · have hmem : Formula.box A ∈ (0 : Multiset (Formula α)) := by
        rw [hΩ]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hk, rfl⟩))
      exact (Multiset.notMem_zero _ hmem).elim
  | @cut Γ₀ Δ₀ B d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_cut_iff] at hla
    rcases hla with ⟨hanal, hla₁, hla₂⟩
    by_cases hk : k = 0
    · subst hk
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      left
      refine ⟨(Proof.w L R (Proof.cut B d₁ d₂)).cast rfl (by rw [hΩ]), ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_w]
      exact ((Proof.isLocallyAnalytic_cut_iff B d₁ d₂).mpr ⟨hanal, hla₁, hla₂⟩).allNonAnalyticLt
    · have hkpos : k > 0 := Nat.pos_of_ne_zero hk
      rcases hno hkpos with ⟨hnoΓ, hnoU⟩
      by_cases hBC : B = .box A
      · subst hBC
        have hΩ₁ : Formula.box A ::ₘ Δ₀ = U + Multiset.replicate (k + 1) (.box A) := by
          rw [hΩ, Multiset.replicate_succ, Multiset.add_cons]
        exact ih₁ hla₁ hΩ₁ hsubΓ hsubU (fun _ ↦ ⟨hnoΓ, hnoU⟩)
      · have hnoB : ¬ (Formula.box A).IsSubformula B := by
          intro hCB
          rw [isAnalyticCut_iff, Sequent.hasSubformula_iff] at hanal
          rcases hanal with ⟨E, hE, hBE⟩ | ⟨E, hE, hBE⟩
          · exact hnoΓ E hE (hCB.trans hBE)
          · rw [hΩ] at hE
            rcases Multiset.mem_add.mp hE with hEU | hErep
            · exact hnoU E hEU (hCB.trans hBE)
            · rw [(Multiset.mem_replicate.mp hErep).2] at hBE
              exact hBC (Formula.IsSubformula.antisymm hBE hCB)
        have hsubB : s.HasSubformula B ∨ B.IsSubformula (.box A) := by
          rw [isAnalyticCut_iff, Sequent.hasSubformula_iff] at hanal
          rcases hanal with ⟨E, hE, hBE⟩ | ⟨E, hE, hBE⟩
          · rcases hsubΓ E hE with hsE | hEC
            · exact Or.inl (Sequent.HasSubformula.trans hBE hsE)
            · exact Or.inr (hBE.trans hEC)
          · rw [hΩ] at hE
            rcases Multiset.mem_add.mp hE with hEU | hErep
            · rcases hsubU E hEU with hsE | hEC
              · exact Or.inl (Sequent.HasSubformula.trans hBE hsE)
              · exact Or.inr (hBE.trans hEC)
            · rw [(Multiset.mem_replicate.mp hErep).2] at hBE
              exact Or.inr hBE
        have hBok : IsAnalyticCut B (Γ₀ + L) (U + R) ∨ B.size < (Formula.box A).size := by
          rw [isAnalyticCut_iff, Sequent.hasSubformula_iff] at hanal
          rcases hanal with ⟨E, hE, hBE⟩ | ⟨E, hE, hBE⟩
          · exact Or.inl (isAnalyticCut_iff.mpr (Sequent.hasSubformula_iff.mpr
                (Or.inl ⟨E, Multiset.mem_add.mpr (Or.inl hE), hBE⟩)))
          · rw [hΩ] at hE
            rcases Multiset.mem_add.mp hE with hEU | hErep
            · exact Or.inl (isAnalyticCut_iff.mpr (Sequent.hasSubformula_iff.mpr
                (Or.inr ⟨E, Multiset.mem_add.mpr (Or.inl hEU), hBE⟩)))
            · rw [(Multiset.mem_replicate.mp hErep).2] at hBE
              exact Or.inr (Formula.IsProperSubformula.size_lt
                (Formula.isProperSubformula_iff.mpr ⟨hBE, hBC⟩))
        rcases ih₁ hla₁ (by rw [hΩ, Multiset.cons_add]) hsubΓ (fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact hsubB
          · exact hsubU F hF') (fun _ ↦ ⟨hnoΓ, fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact hnoB
          · exact hnoU F hF'⟩) with ⟨q₁, hq₁⟩ | hcrit
        · rcases ih₂ hla₂ hΩ (fun F hF ↦ by
            rcases Multiset.mem_cons.mp hF with rfl | hF'
            · exact hsubB
            · exact hsubΓ F hF') hsubU (fun _ ↦ ⟨fun F hF ↦ by
            rcases Multiset.mem_cons.mp hF with rfl | hF'
            · exact hnoB
            · exact hnoΓ F hF', hnoU⟩) with ⟨q₂, hq₂⟩ | hcrit
          · left
            refine ⟨Proof.cut B
              (q₁.cast rfl (Multiset.cons_add B U R))
              (q₂.cast (Multiset.cons_add B Γ₀ L) rfl), ?_⟩
            rw [Proof.allNonAnalyticLt_cut_iff, Proof.allNonAnalyticLt_cast,
              Proof.allNonAnalyticLt_cast]
            exact ⟨hBok, hq₁, hq₂⟩
          · exact Or.inr hcrit
        · exact Or.inr hcrit
  | @w Γ₀ Δ₀ Φ Ψ d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_w] at hla
    obtain ⟨U₀, Ψ₀, k₁, k₂, hΔ₀, hΨ, hU, hk⟩ := multiset_riesz_replicate hΩ
    rcases ih₀ hla hΔ₀
      (fun F hF ↦ hsubΓ F (Multiset.mem_add.mpr (Or.inl hF)))
      (fun F hF ↦ hsubU F (by rw [hU]; exact Multiset.mem_add.mpr (Or.inl hF)))
      (fun hk₁ ↦ by
        have hkpos : k > 0 := by omega
        rcases hno hkpos with ⟨hnoΓ, hnoU⟩
        exact ⟨fun F hF ↦ hnoΓ F (Multiset.mem_add.mpr (Or.inl hF)),
          fun F hF ↦ hnoU F (by rw [hU]; exact Multiset.mem_add.mpr (Or.inl hF))⟩) with
      ⟨q, hq⟩ | hcrit
    · left
      have hLcast : Γ₀ + L + Φ = Γ₀ + Φ + L := by
        rw [Multiset.add_assoc, Multiset.add_comm L Φ, ← Multiset.add_assoc]
      have hRcast : U₀ + R + Ψ₀ = U + R := by
        rw [hU, Multiset.add_assoc, Multiset.add_comm R Ψ₀, ← Multiset.add_assoc]
      refine ⟨(Proof.w Φ Ψ₀ q).cast hLcast hRcast, ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_w]; exact hq
    · exact Or.inr hcrit
  | @contr Γ₀ Φ₀ Δ₀ Ψ₀ d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_contr] at hla
    obtain ⟨Δ₁, Ψ₁, k₁, k₂, hΔ₀, hΨ₀, hU, hk⟩ := multiset_riesz_replicate hΩ
    have hprem : Δ₀ + Δ₀ + Ψ₀ = (Δ₁ + Δ₁ + Ψ₁) + Multiset.replicate (k₁ + k₁ + k₂) (.box A) := by
      rw [hΔ₀, hΨ₀]
      classical
      ext x
      simp only [Multiset.count_add, Multiset.count_replicate]
      split_ifs <;> ring
    rcases ih₀ hla hprem
      (fun F hF ↦ hsubΓ F (by
        rcases Multiset.mem_add.mp hF with h12 | h2
        · exact h12
        · exact Multiset.mem_add.mpr (Or.inr h2)))
      (fun F hF ↦ hsubU F (by
        rw [hU]
        rcases Multiset.mem_add.mp hF with h12 | h3
        · rcases Multiset.mem_add.mp h12 with h1 | h1
          · exact Multiset.mem_add.mpr (Or.inl h1)
          · exact Multiset.mem_add.mpr (Or.inl h1)
        · exact Multiset.mem_add.mpr (Or.inr h3)))
      (fun hk' ↦ by
        have hkpos : k > 0 := by omega
        rcases hno hkpos with ⟨hnoΓ, hnoU⟩
        exact ⟨fun F hF ↦ hnoΓ F (by
          rcases Multiset.mem_add.mp hF with h12 | h2
          · exact h12
          · exact Multiset.mem_add.mpr (Or.inr h2)), fun F hF ↦ hnoU F (by
          rw [hU]
          rcases Multiset.mem_add.mp hF with h12 | h3
          · rcases Multiset.mem_add.mp h12 with h1 | h1
            · exact Multiset.mem_add.mpr (Or.inl h1)
            · exact Multiset.mem_add.mpr (Or.inl h1)
          · exact Multiset.mem_add.mpr (Or.inr h3))⟩) with
      ⟨q, hq⟩ | hcrit
    · left
      have hL₁ : Γ₀ + Φ₀ + Φ₀ + L = (Γ₀ + L) + Φ₀ + Φ₀ := by
        classical
        ext x
        simp only [Multiset.count_add]
        ring
      have hR₁ : Δ₁ + Δ₁ + Ψ₁ + R = Δ₁ + Δ₁ + (Ψ₁ + R) := by
        rw [Multiset.add_assoc]
      have hL₂ : (Γ₀ + L) + Φ₀ = Γ₀ + Φ₀ + L := by
        rw [Multiset.add_assoc, Multiset.add_comm L Φ₀, ← Multiset.add_assoc]
      have hR₂ : Δ₁ + (Ψ₁ + R) = U + R := by
        rw [hU, Multiset.add_assoc]
      refine ⟨(Proof.contr (q.cast hL₁ hR₁)).cast hL₂ hR₂, ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_contr, Proof.allNonAnalyticLt_cast]
      exact hq
    · exact Or.inr hcrit
  | @negL Γ₀ Δ₀ B d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_negL] at hla
    have hsubNeg := hsubΓ (.neg B) (Multiset.mem_cons_self _ _)
    have hsubB : s.HasSubformula B ∨ B.IsSubformula (.box A) :=
      hsubNeg.elim
        (fun h ↦ Or.inl (Sequent.HasSubformula.trans (Formula.IsSubformula.neg (.refl B)) h))
        (fun h ↦ Or.inr ((Formula.IsSubformula.neg (.refl B)).trans h))
    rcases ih₀ hla (by rw [hΩ, Multiset.cons_add])
      (fun F hF ↦ hsubΓ F (Multiset.mem_cons_of_mem hF))
      (fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact hsubB
        · exact hsubU F hF')
      (fun hkpos ↦ by
        rcases hno hkpos with ⟨hnoΓ, hnoU⟩
        have hnoNeg := hnoΓ (.neg B) (Multiset.mem_cons_self _ _)
        exact ⟨fun F hF ↦ hnoΓ F (Multiset.mem_cons_of_mem hF), fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact fun h ↦ hnoNeg (.neg h)
          · exact hnoU F hF'⟩) with ⟨q, hq⟩ | hcrit
    · left
      refine ⟨(Proof.negL (q.cast rfl (Multiset.cons_add B U R))).cast
        (Multiset.cons_add (.neg B) Γ₀ L).symm rfl, ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_negL, Proof.allNonAnalyticLt_cast]
      exact hq
    · exact Or.inr hcrit
  | @negR Γ₀ Δ₀ B d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_negR] at hla
    obtain ⟨U₀, rfl, hΔ₀⟩ := multiset_cons_eq_add_replicate_of_ne (by intro h; cases h) hΩ
    have hsubNeg := hsubU (.neg B) (Multiset.mem_cons_self _ _)
    have hsubB : s.HasSubformula B ∨ B.IsSubformula (.box A) :=
      hsubNeg.elim
        (fun h ↦ Or.inl (Sequent.HasSubformula.trans (Formula.IsSubformula.neg (.refl B)) h))
        (fun h ↦ Or.inr ((Formula.IsSubformula.neg (.refl B)).trans h))
    rcases ih₀ hla hΔ₀
      (fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact hsubB
        · exact hsubΓ F hF')
      (fun F hF ↦ hsubU F (Multiset.mem_cons_of_mem hF))
      (fun hkpos ↦ by
        rcases hno hkpos with ⟨hnoΓ, hnoU⟩
        have hnoNeg := hnoU (.neg B) (Multiset.mem_cons_self _ _)
        exact ⟨fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact fun h ↦ hnoNeg (.neg h)
          · exact hnoΓ F hF', fun F hF ↦ hnoU F (Multiset.mem_cons_of_mem hF)⟩) with
      ⟨q, hq⟩ | hcrit
    · left
      refine ⟨(Proof.negR (q.cast (Multiset.cons_add B Γ₀ L) rfl)).cast
        rfl (Multiset.cons_add (.neg B) U₀ R).symm, ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_negR, Proof.allNonAnalyticLt_cast]
      exact hq
    · exact Or.inr hcrit
  | @andL Γ₀ Δ₀ B D d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_andL] at hla
    have hsubAnd := hsubΓ (.and B D) (Multiset.mem_cons_self _ _)
    have hsubB : s.HasSubformula B ∨ B.IsSubformula (.box A) :=
      hsubAnd.elim
        (fun h ↦ Or.inl (Sequent.HasSubformula.trans (Formula.IsSubformula.andLeft (.refl B)) h))
        (fun h ↦ Or.inr ((Formula.IsSubformula.andLeft (.refl B)).trans h))
    have hsubD : s.HasSubformula D ∨ D.IsSubformula (.box A) :=
      hsubAnd.elim
        (fun h ↦ Or.inl (Sequent.HasSubformula.trans (Formula.IsSubformula.andRight (.refl D)) h))
        (fun h ↦ Or.inr ((Formula.IsSubformula.andRight (.refl D)).trans h))
    rcases ih₀ hla hΩ
      (fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact hsubB
        · rcases Multiset.mem_cons.mp hF' with rfl | hF''
          · exact hsubD
          · exact hsubΓ F (Multiset.mem_cons_of_mem hF''))
      hsubU
      (fun hkpos ↦ by
        rcases hno hkpos with ⟨hnoΓ, hnoU⟩
        have hnoAnd := hnoΓ (.and B D) (Multiset.mem_cons_self _ _)
        exact ⟨fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact fun h ↦ hnoAnd (.andLeft h)
          · rcases Multiset.mem_cons.mp hF' with rfl | hF''
            · exact fun h ↦ hnoAnd (.andRight h)
            · exact hnoΓ F (Multiset.mem_cons_of_mem hF''), hnoU⟩) with
      ⟨q, hq⟩ | hcrit
    · left
      refine ⟨(Proof.andL (q.cast (by rw [Multiset.cons_add, Multiset.cons_add]) rfl)).cast
        (Multiset.cons_add (.and B D) Γ₀ L).symm rfl, ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_andL, Proof.allNonAnalyticLt_cast]
      exact hq
    · exact Or.inr hcrit
  | @andR Γ₀ Δ₀ B D d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_andR] at hla
    obtain ⟨U₀, rfl, hΔ₀⟩ := multiset_cons_eq_add_replicate_of_ne (by intro h; cases h) hΩ
    have hsubAnd := hsubU (.and B D) (Multiset.mem_cons_self _ _)
    have hsubB : s.HasSubformula B ∨ B.IsSubformula (.box A) :=
      hsubAnd.elim
        (fun h ↦ Or.inl (Sequent.HasSubformula.trans (Formula.IsSubformula.andLeft (.refl B)) h))
        (fun h ↦ Or.inr ((Formula.IsSubformula.andLeft (.refl B)).trans h))
    have hsubD : s.HasSubformula D ∨ D.IsSubformula (.box A) :=
      hsubAnd.elim
        (fun h ↦ Or.inl (Sequent.HasSubformula.trans (Formula.IsSubformula.andRight (.refl D)) h))
        (fun h ↦ Or.inr ((Formula.IsSubformula.andRight (.refl D)).trans h))
    rcases ih₁ hla.1 (by rw [hΔ₀, Multiset.cons_add]) hsubΓ
      (fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact hsubB
        · exact hsubU F (Multiset.mem_cons_of_mem hF'))
      (fun hkpos ↦ by
        rcases hno hkpos with ⟨hnoΓ, hnoU⟩
        have hnoAnd := hnoU (.and B D) (Multiset.mem_cons_self _ _)
        exact ⟨hnoΓ, fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact fun h ↦ hnoAnd (.andLeft h)
          · exact hnoU F (Multiset.mem_cons_of_mem hF')⟩) with ⟨q₁, hq₁⟩ | hcrit
    · rcases ih₂ hla.2 (by rw [hΔ₀, Multiset.cons_add]) hsubΓ
        (fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact hsubD
          · exact hsubU F (Multiset.mem_cons_of_mem hF'))
        (fun hkpos ↦ by
          rcases hno hkpos with ⟨hnoΓ, hnoU⟩
          have hnoAnd := hnoU (.and B D) (Multiset.mem_cons_self _ _)
          exact ⟨hnoΓ, fun F hF ↦ by
            rcases Multiset.mem_cons.mp hF with rfl | hF'
            · exact fun h ↦ hnoAnd (.andRight h)
            · exact hnoU F (Multiset.mem_cons_of_mem hF')⟩) with ⟨q₂, hq₂⟩ | hcrit
      · left
        refine ⟨(Proof.andR
          (q₁.cast rfl (Multiset.cons_add B U₀ R))
          (q₂.cast rfl (Multiset.cons_add D U₀ R))).cast
          rfl (Multiset.cons_add (.and B D) U₀ R).symm, ?_⟩
        rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_andR,
          Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_cast]
        exact ⟨hq₁, hq₂⟩
      · exact Or.inr hcrit
    · exact Or.inr hcrit
  | @orL Γ₀ Δ₀ B D d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_orL] at hla
    have hsubOr := hsubΓ (.or B D) (Multiset.mem_cons_self _ _)
    have hsubB : s.HasSubformula B ∨ B.IsSubformula (.box A) :=
      hsubOr.elim
        (fun h ↦ Or.inl (Sequent.HasSubformula.trans (Formula.IsSubformula.orLeft (.refl B)) h))
        (fun h ↦ Or.inr ((Formula.IsSubformula.orLeft (.refl B)).trans h))
    have hsubD : s.HasSubformula D ∨ D.IsSubformula (.box A) :=
      hsubOr.elim
        (fun h ↦ Or.inl (Sequent.HasSubformula.trans (Formula.IsSubformula.orRight (.refl D)) h))
        (fun h ↦ Or.inr ((Formula.IsSubformula.orRight (.refl D)).trans h))
    rcases ih₁ hla.1 hΩ
      (fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact hsubB
        · exact hsubΓ F (Multiset.mem_cons_of_mem hF'))
      hsubU
      (fun hkpos ↦ by
        rcases hno hkpos with ⟨hnoΓ, hnoU⟩
        have hnoOr := hnoΓ (.or B D) (Multiset.mem_cons_self _ _)
        exact ⟨fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact fun h ↦ hnoOr (.orLeft h)
          · exact hnoΓ F (Multiset.mem_cons_of_mem hF'), hnoU⟩) with ⟨q₁, hq₁⟩ | hcrit
    · rcases ih₂ hla.2 hΩ
        (fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact hsubD
          · exact hsubΓ F (Multiset.mem_cons_of_mem hF'))
        hsubU
        (fun hkpos ↦ by
          rcases hno hkpos with ⟨hnoΓ, hnoU⟩
          have hnoOr := hnoΓ (.or B D) (Multiset.mem_cons_self _ _)
          exact ⟨fun F hF ↦ by
            rcases Multiset.mem_cons.mp hF with rfl | hF'
            · exact fun h ↦ hnoOr (.orRight h)
            · exact hnoΓ F (Multiset.mem_cons_of_mem hF'), hnoU⟩) with ⟨q₂, hq₂⟩ | hcrit
      · left
        refine ⟨(Proof.orL
          (q₁.cast (Multiset.cons_add B Γ₀ L) rfl)
          (q₂.cast (Multiset.cons_add D Γ₀ L) rfl)).cast
          (Multiset.cons_add (.or B D) Γ₀ L).symm rfl, ?_⟩
        rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_orL,
          Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_cast]
        exact ⟨hq₁, hq₂⟩
      · exact Or.inr hcrit
    · exact Or.inr hcrit
  | @orR Γ₀ Δ₀ B D d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_orR] at hla
    obtain ⟨U₀, rfl, hΔ₀⟩ := multiset_cons_eq_add_replicate_of_ne (by intro h; cases h) hΩ
    have hsubOr := hsubU (.or B D) (Multiset.mem_cons_self _ _)
    have hsubB : s.HasSubformula B ∨ B.IsSubformula (.box A) :=
      hsubOr.elim
        (fun h ↦ Or.inl (Sequent.HasSubformula.trans (Formula.IsSubformula.orLeft (.refl B)) h))
        (fun h ↦ Or.inr ((Formula.IsSubformula.orLeft (.refl B)).trans h))
    have hsubD : s.HasSubformula D ∨ D.IsSubformula (.box A) :=
      hsubOr.elim
        (fun h ↦ Or.inl (Sequent.HasSubformula.trans (Formula.IsSubformula.orRight (.refl D)) h))
        (fun h ↦ Or.inr ((Formula.IsSubformula.orRight (.refl D)).trans h))
    have hprem : B ::ₘ D ::ₘ Δ₀ = (B ::ₘ D ::ₘ U₀) + Multiset.replicate k (.box A) := by
      rw [hΔ₀, Multiset.cons_add, Multiset.cons_add]
    rcases ih₀ hla hprem hsubΓ
      (fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact hsubB
        · rcases Multiset.mem_cons.mp hF' with rfl | hF''
          · exact hsubD
          · exact hsubU F (Multiset.mem_cons_of_mem hF''))
      (fun hkpos ↦ by
        rcases hno hkpos with ⟨hnoΓ, hnoU⟩
        have hnoOr := hnoU (.or B D) (Multiset.mem_cons_self _ _)
        exact ⟨hnoΓ, fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact fun h ↦ hnoOr (.orLeft h)
          · rcases Multiset.mem_cons.mp hF' with rfl | hF''
            · exact fun h ↦ hnoOr (.orRight h)
            · exact hnoU F (Multiset.mem_cons_of_mem hF'')⟩) with
      ⟨q, hq⟩ | hcrit
    · left
      refine ⟨(Proof.orR (q.cast rfl (by rw [Multiset.cons_add, Multiset.cons_add]))).cast
        rfl (Multiset.cons_add (.or B D) U₀ R).symm, ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_orR, Proof.allNonAnalyticLt_cast]
      exact hq
    · exact Or.inr hcrit
  | @impL Γ₀ Δ₀ B D d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_impL] at hla
    have hsubImp := hsubΓ (.imp B D) (Multiset.mem_cons_self _ _)
    have hsubB : s.HasSubformula B ∨ B.IsSubformula (.box A) :=
      hsubImp.elim
        (fun h ↦ Or.inl (Sequent.HasSubformula.trans (Formula.IsSubformula.impLeft (.refl B)) h))
        (fun h ↦ Or.inr ((Formula.IsSubformula.impLeft (.refl B)).trans h))
    have hsubD : s.HasSubformula D ∨ D.IsSubformula (.box A) :=
      hsubImp.elim
        (fun h ↦ Or.inl (Sequent.HasSubformula.trans (Formula.IsSubformula.impRight (.refl D)) h))
        (fun h ↦ Or.inr ((Formula.IsSubformula.impRight (.refl D)).trans h))
    rcases ih₁ hla.1 (by rw [hΩ, Multiset.cons_add])
      (fun F hF ↦ hsubΓ F (Multiset.mem_cons_of_mem hF))
      (fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact hsubB
        · exact hsubU F hF')
      (fun hkpos ↦ by
        rcases hno hkpos with ⟨hnoΓ, hnoU⟩
        have hnoImp := hnoΓ (.imp B D) (Multiset.mem_cons_self _ _)
        exact ⟨fun F hF ↦ hnoΓ F (Multiset.mem_cons_of_mem hF), fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact fun h ↦ hnoImp (.impLeft h)
          · exact hnoU F hF'⟩) with ⟨q₁, hq₁⟩ | hcrit
    · rcases ih₂ hla.2 hΩ
        (fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact hsubD
          · exact hsubΓ F (Multiset.mem_cons_of_mem hF'))
        hsubU
        (fun hkpos ↦ by
          rcases hno hkpos with ⟨hnoΓ, hnoU⟩
          have hnoImp := hnoΓ (.imp B D) (Multiset.mem_cons_self _ _)
          exact ⟨fun F hF ↦ by
            rcases Multiset.mem_cons.mp hF with rfl | hF'
            · exact fun h ↦ hnoImp (.impRight h)
            · exact hnoΓ F (Multiset.mem_cons_of_mem hF'), hnoU⟩) with ⟨q₂, hq₂⟩ | hcrit
      · left
        refine ⟨(Proof.impL
          (q₁.cast rfl (Multiset.cons_add B U R))
          (q₂.cast (Multiset.cons_add D Γ₀ L) rfl)).cast
          (Multiset.cons_add (.imp B D) Γ₀ L).symm rfl, ?_⟩
        rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_impL,
          Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_cast]
        exact ⟨hq₁, hq₂⟩
      · exact Or.inr hcrit
    · exact Or.inr hcrit
  | @impR Γ₀ Δ₀ B D d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_impR] at hla
    obtain ⟨U₀, rfl, hΔ₀⟩ := multiset_cons_eq_add_replicate_of_ne (by intro h; cases h) hΩ
    have hsubImp := hsubU (.imp B D) (Multiset.mem_cons_self _ _)
    have hsubB : s.HasSubformula B ∨ B.IsSubformula (.box A) :=
      hsubImp.elim
        (fun h ↦ Or.inl (Sequent.HasSubformula.trans (Formula.IsSubformula.impLeft (.refl B)) h))
        (fun h ↦ Or.inr ((Formula.IsSubformula.impLeft (.refl B)).trans h))
    have hsubD : s.HasSubformula D ∨ D.IsSubformula (.box A) :=
      hsubImp.elim
        (fun h ↦ Or.inl (Sequent.HasSubformula.trans (Formula.IsSubformula.impRight (.refl D)) h))
        (fun h ↦ Or.inr ((Formula.IsSubformula.impRight (.refl D)).trans h))
    rcases ih₀ hla (by rw [hΔ₀, Multiset.cons_add])
      (fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact hsubB
        · exact hsubΓ F hF')
      (fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact hsubD
        · exact hsubU F (Multiset.mem_cons_of_mem hF'))
      (fun hkpos ↦ by
        rcases hno hkpos with ⟨hnoΓ, hnoU⟩
        have hnoImp := hnoU (.imp B D) (Multiset.mem_cons_self _ _)
        exact ⟨fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact fun h ↦ hnoImp (.impLeft h)
          · exact hnoΓ F hF', fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact fun h ↦ hnoImp (.impRight h)
          · exact hnoU F (Multiset.mem_cons_of_mem hF')⟩) with ⟨q, hq⟩ | hcrit
    · left
      refine ⟨(Proof.impR
        (q.cast (Multiset.cons_add B Γ₀ L) (Multiset.cons_add D U₀ R))).cast
        rfl (Multiset.cons_add (.imp B D) U₀ R).symm, ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_impR, Proof.allNonAnalyticLt_cast]
      exact hq
    · exact Or.inr hcrit
  | @boxL Γ₀ Δ₀ B d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_boxL] at hla
    have hsubBox := hsubΓ (.box B) (Multiset.mem_cons_self _ _)
    have hsubB : s.HasSubformula B ∨ B.IsSubformula (.box A) :=
      hsubBox.elim
        (fun h ↦ Or.inl (Sequent.HasSubformula.trans (Formula.IsSubformula.box (.refl B)) h))
        (fun h ↦ Or.inr ((Formula.IsSubformula.box (.refl B)).trans h))
    rcases ih₀ hla hΩ
      (fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact hsubB
        · exact hsubΓ F (Multiset.mem_cons_of_mem hF'))
      hsubU
      (fun hkpos ↦ by
        rcases hno hkpos with ⟨hnoΓ, hnoU⟩
        have hnoBox := hnoΓ (.box B) (Multiset.mem_cons_self _ _)
        exact ⟨fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact fun h ↦ hnoBox (.box h)
          · exact hnoΓ F (Multiset.mem_cons_of_mem hF'), hnoU⟩) with ⟨q, hq⟩ | hcrit
    · left
      refine ⟨(Proof.boxL (q.cast (Multiset.cons_add B Γ₀ L) rfl)).cast
        (Multiset.cons_add (.box B) Γ₀ L).symm rfl, ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_boxL, Proof.allNonAnalyticLt_cast]
      exact hq
    · exact Or.inr hcrit
  | @boxR Γ₀ Θ₀ B d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_boxR] at hla
    by_cases hk : k = 0
    · subst hk
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      left
      refine ⟨(Proof.w L R (Proof.boxR d₀)).cast rfl (by rw [hΩ]), ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_w, Proof.allNonAnalyticLt_boxR]
      exact hla.allNonAnalyticLt
    · by_cases hBA : Formula.box B = Formula.box A
      · cases hBA
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        have hΘ₀ := multiset_cons_eq_add_replicate_of_pos (Nat.succ_pos k') hΩ
        simp only [Nat.succ_sub_one] at hΘ₀
        rcases hno (Nat.succ_pos k') with ⟨hnoΓ, hnoU⟩
        have hΓcov : ∀ F ∈ Γ₀.map Formula.box, F ∈ L ∨ F ∈ R := fun F hF ↦ by
          obtain ⟨E, _, rfl⟩ := Multiset.mem_map.mp hF
          exact hcov (.box E) (Formula.isBox_box E)
            (fun h ↦ hnoΓ (.box E) hF (h ▸ .refl _)) (hsubΓ (.box E) hF)
        have hUcov : ∀ G ∈ U, G ∈ L ∨ G ∈ R := fun G hG ↦ by
          have hGΘ : G ∈ Θ₀.map Formula.box := by
            rw [hΘ₀]; exact Multiset.mem_add.mpr (Or.inl hG)
          obtain ⟨E, _, rfl⟩ := Multiset.mem_map.mp hGΘ
          exact hcov (.box E) (Formula.isBox_box E)
            (fun h ↦ hnoU (.box E) hG (h ▸ .refl _)) (hsubU (.box E) hG)
        by_cases hΓR : ∃ F ∈ Γ₀.map Formula.box, F ∈ R
        · rcases hΓR with ⟨F, hFΓ, hFR⟩
          obtain ⟨q, hq⟩ := Proof.exists_cutFree_of_mem_both
            (Multiset.mem_add.mpr (Or.inl hFΓ)) (Multiset.mem_add.mpr (Or.inr hFR))
          exact Or.inl ⟨q, hq.isLocallyAnalytic.allNonAnalyticLt⟩
        · by_cases hUL : ∃ G ∈ U, G ∈ L
          · rcases hUL with ⟨G, hGU, hGL⟩
            obtain ⟨q, hq⟩ := Proof.exists_cutFree_of_mem_both
              (Multiset.mem_add.mpr (Or.inr hGL)) (Multiset.mem_add.mpr (Or.inl hGU))
            exact Or.inl ⟨q, hq.isLocallyAnalytic.allNonAnalyticLt⟩
          · push Not at hΓR hUL
            have hΓL : ∀ F ∈ Γ₀.map Formula.box, F ∈ L := fun F hF ↦
              (hΓcov F hF).resolve_right (hΓR F hF)
            have hUR : ∀ G ∈ U, G ∈ R := fun G hG ↦
              (hUcov G hG).resolve_left (hUL G hG)
            have hnoA : ¬ (Formula.box A).IsSubformula A :=
              not_isSubformula_of_size_lt (by simp only [Formula.size_box]; omega)
            rcases ih₀ hla (by rw [hΘ₀, Multiset.cons_add]) hsubΓ
              (fun F hF ↦ by
                rcases Multiset.mem_cons.mp hF with rfl | hF'
                · exact Or.inr (.box (.refl _))
                · exact hsubU F hF')
              (fun _ ↦ ⟨hnoΓ, fun F hF ↦ by
                rcases Multiset.mem_cons.mp hF with rfl | hF'
                · exact hnoA
                · exact hnoU F hF'⟩) with ⟨q, hq⟩ | hcrit
            · right
              let q₀ : Proof (Γ₀.map Formula.box + L) (A ::ₘ (U + R)) :=
                q.cast rfl (Multiset.cons_add A U R)
              have hq₀ : q₀.AllNonAnalyticLt (Formula.box A).size := by
                dsimp only [q₀]; rw [Proof.allNonAnalyticLt_cast]; exact hq
              obtain ⟨q₁, hq₁⟩ := Proof.exists_contrSubsetLeft hΓL q₀ hq₀
              exact Proof.exists_contrSubsetRightCons hUR q₁ hq₁
            · exact Or.inr hcrit
      · obtain ⟨U₀, rfl, hΘ₀⟩ := multiset_cons_eq_add_replicate_of_ne hBA hΩ
        have hsubBox := hsubU (.box B) (Multiset.mem_cons_self _ _)
        have hsubB : s.HasSubformula B ∨ B.IsSubformula (.box A) :=
          hsubBox.elim
            (fun h ↦ Or.inl (Sequent.HasSubformula.trans (Formula.IsSubformula.box (.refl B)) h))
            (fun h ↦ Or.inr ((Formula.IsSubformula.box (.refl B)).trans h))
        rcases ih₀ hla (by rw [hΘ₀, Multiset.cons_add]) hsubΓ
          (fun F hF ↦ by
            rcases Multiset.mem_cons.mp hF with rfl | hF'
            · exact hsubB
            · exact hsubU F (Multiset.mem_cons_of_mem hF'))
          (fun hkpos ↦ by
            rcases hno hkpos with ⟨hnoΓ, hnoU⟩
            have hnoBox := hnoU (.box B) (Multiset.mem_cons_self _ _)
            exact ⟨hnoΓ, fun F hF ↦ by
              rcases Multiset.mem_cons.mp hF with rfl | hF'
              · exact fun h ↦ hnoBox (.box h)
              · exact hnoU F (Multiset.mem_cons_of_mem hF')⟩) with ⟨q, hq⟩ | hcrit
        · left
          obtain ⟨L₀, hL₀⟩ := Formula.allBox_iff_exists_map.mp hL
          obtain ⟨R₀, hR₀⟩ := Formula.allBox_iff_exists_map.mp hR
          have hAllU₀ : Formula.AllBox U₀ := by
            rw [Formula.allBox_iff]
            intro F hF
            have hFΘ : F ∈ Θ₀.map Formula.box := by
              rw [hΘ₀]; exact Multiset.mem_add.mpr (Or.inl hF)
            obtain ⟨E, _, rfl⟩ := Multiset.mem_map.mp hFΘ
            exact Formula.isBox_box E
          obtain ⟨U₁, hU₁⟩ := Formula.allBox_iff_exists_map.mp hAllU₀
          have hLmap : Γ₀.map Formula.box + L = (Γ₀ + L₀).map Formula.box := by
            rw [hL₀, Multiset.map_add]
          have hRmap : (B ::ₘ U₀) + R = B ::ₘ (U₁ + R₀).map Formula.box := by
            rw [hU₁, hR₀, Multiset.cons_add, Multiset.map_add]
          have hRmap' : Formula.box B ::ₘ (U₁ + R₀).map Formula.box =
              (Formula.box B ::ₘ U₀) + R := by
            rw [hU₁, hR₀, Multiset.cons_add, Multiset.map_add]
          refine ⟨(Proof.boxR (q.cast hLmap hRmap)).cast hLmap.symm hRmap', ?_⟩
          rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_boxR,
            Proof.allNonAnalyticLt_cast]
          exact hq
        · exact Or.inr hcrit

/-- Right-premise trace for a boxed cut formula `□A` given a critical premise `L ⇒ A, R`. -/
theorem transformRightBox {A : Formula α}
    {L R : Multiset (Formula α)} (hL : Formula.AllBox L) (hR : Formula.AllBox R)
    (pA : Proof L (A ::ₘ R)) (hpA : pA.AllNonAnalyticLt (Formula.box A).size)
    {Λ Δ' : Multiset (Formula α)} (d : Proof Λ Δ') (hla : d.IsLocallyAnalytic)
    {U : Multiset (Formula α)} {k : ℕ} (hΛ : Λ = U + Multiset.replicate k (.box A))
    (hno : k > 0 → (∀ F ∈ U, ¬ (Formula.box A).IsSubformula F) ∧
      (∀ F ∈ Δ', ¬ (Formula.box A).IsSubformula F)) :
    ∃ q : Proof (U + L) (Δ' + R), q.AllNonAnalyticLt (Formula.box A).size := by
  induction d generalizing U k with
  | init p =>
    by_cases hk : k = 0
    · subst hk
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      refine ⟨(Proof.w L R (Proof.init p)).cast (by rw [hΛ]) rfl, ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_w]
      exact Proof.allNonAnalyticLt_init _ _
    · have hmem : Formula.box A ∈ ({Formula.atom p} : Multiset (Formula α)) := by
        rw [hΛ]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hk, rfl⟩))
      rw [Multiset.mem_singleton] at hmem; cases hmem
  | topR =>
    by_cases hk : k = 0
    · subst hk
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      refine ⟨(Proof.w L R Proof.topR).cast (by rw [hΛ]) rfl, ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_w]
      exact Proof.allNonAnalyticLt_topR _
    · have hmem : Formula.box A ∈ (0 : Multiset (Formula α)) := by
        rw [hΛ]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hk, rfl⟩))
      exact (Multiset.notMem_zero _ hmem).elim
  | botL =>
    by_cases hk : k = 0
    · subst hk
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      refine ⟨(Proof.w L R Proof.botL).cast (by rw [hΛ]) rfl, ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_w]
      exact Proof.allNonAnalyticLt_botL _
    · have hmem : Formula.box A ∈ ({Formula.bot} : Multiset (Formula α)) := by
        rw [hΛ]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hk, rfl⟩))
      rw [Multiset.mem_singleton] at hmem; cases hmem
  | @cut Γ₀ Δ₀ B d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_cut_iff] at hla
    rcases hla with ⟨hanal, hla₁, hla₂⟩
    by_cases hk : k = 0
    · subst hk
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      refine ⟨(Proof.w L R (Proof.cut B d₁ d₂)).cast (by rw [hΛ]) rfl, ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_w]
      exact ((Proof.isLocallyAnalytic_cut_iff B d₁ d₂).mpr ⟨hanal, hla₁, hla₂⟩).allNonAnalyticLt
    · have hkpos : k > 0 := Nat.pos_of_ne_zero hk
      rcases hno hkpos with ⟨hnoU, hnoΔ⟩
      by_cases hBC : B = .box A
      · subst hBC
        have hΛ₂ : Formula.box A ::ₘ Γ₀ = U + Multiset.replicate (k + 1) (.box A) := by
          rw [hΛ, Multiset.replicate_succ, Multiset.add_cons]
        exact ih₂ hla₂ hΛ₂ (fun _ ↦ ⟨hnoU, hnoΔ⟩)
      · have hnoB : ¬ (Formula.box A).IsSubformula B := by
          intro hCB
          rw [isAnalyticCut_iff, Sequent.hasSubformula_iff] at hanal
          rcases hanal with ⟨E, hE, hBE⟩ | ⟨E, hE, hBE⟩
          · rw [hΛ] at hE
            rcases Multiset.mem_add.mp hE with hEU | hErep
            · exact hnoU E hEU (hCB.trans hBE)
            · rw [(Multiset.mem_replicate.mp hErep).2] at hBE
              exact hBC (Formula.IsSubformula.antisymm hBE hCB)
          · exact hnoΔ E hE (hCB.trans hBE)
        have hBok : IsAnalyticCut B (U + L) (Δ₀ + R) ∨ B.size < (Formula.box A).size := by
          rw [isAnalyticCut_iff, Sequent.hasSubformula_iff] at hanal
          rcases hanal with ⟨E, hE, hBE⟩ | ⟨E, hE, hBE⟩
          · rw [hΛ] at hE
            rcases Multiset.mem_add.mp hE with hEU | hErep
            · exact Or.inl (isAnalyticCut_iff.mpr (Sequent.hasSubformula_iff.mpr
                (Or.inl ⟨E, Multiset.mem_add.mpr (Or.inl hEU), hBE⟩)))
            · rw [(Multiset.mem_replicate.mp hErep).2] at hBE
              exact Or.inr (Formula.IsProperSubformula.size_lt
                (Formula.isProperSubformula_iff.mpr ⟨hBE, hBC⟩))
          · exact Or.inl (isAnalyticCut_iff.mpr (Sequent.hasSubformula_iff.mpr
                (Or.inr ⟨E, Multiset.mem_add.mpr (Or.inl hE), hBE⟩)))
        obtain ⟨q₁, hq₁⟩ := ih₁ hla₁ hΛ (fun _ ↦ ⟨hnoU, fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact hnoB
          · exact hnoΔ F hF'⟩)
        obtain ⟨q₂, hq₂⟩ := ih₂ hla₂ (by rw [hΛ, Multiset.cons_add]) (fun _ ↦ ⟨fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact hnoB
          · exact hnoU F hF', hnoΔ⟩)
        refine ⟨Proof.cut B
          (q₁.cast rfl (Multiset.cons_add B Δ₀ R))
          (q₂.cast (Multiset.cons_add B U L) rfl), ?_⟩
        rw [Proof.allNonAnalyticLt_cut_iff, Proof.allNonAnalyticLt_cast,
          Proof.allNonAnalyticLt_cast]
        exact ⟨hBok, hq₁, hq₂⟩
  | @w Γ₀ Δ₀ Φ Ψ d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_w] at hla
    obtain ⟨U₀, Φ₀, k₁, k₂, hΓ₀, hΦ, hU, hk⟩ := multiset_riesz_replicate hΛ
    obtain ⟨q, hq⟩ := ih₀ hla hΓ₀ (fun hk₁ ↦ by
      have hkpos : k > 0 := by omega
      rcases hno hkpos with ⟨hnoU, hnoΔ⟩
      exact ⟨fun F hF ↦ hnoU F (by rw [hU]; exact Multiset.mem_add.mpr (Or.inl hF)),
        fun F hF ↦ hnoΔ F (Multiset.mem_add.mpr (Or.inl hF))⟩)
    have hLcast : U₀ + L + Φ₀ = U + L := by
      rw [hU, Multiset.add_assoc, Multiset.add_comm L Φ₀, ← Multiset.add_assoc]
    have hRcast : Δ₀ + R + Ψ = Δ₀ + Ψ + R := by
      rw [Multiset.add_assoc, Multiset.add_comm R Ψ, ← Multiset.add_assoc]
    refine ⟨(Proof.w Φ₀ Ψ q).cast hLcast hRcast, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_w]; exact hq
  | @contr Γ₀ Φ₀ Δ₀ Ψ₀ d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_contr] at hla
    obtain ⟨Γ₁, Φ₁, k₁, k₂, hΓ₀, hΦ₀, hU, hk⟩ := multiset_riesz_replicate hΛ
    have hprem : Γ₀ + Φ₀ + Φ₀ = (Γ₁ + Φ₁ + Φ₁) + Multiset.replicate (k₁ + k₂ + k₂) (.box A) := by
      rw [hΓ₀, hΦ₀]
      classical
      ext x
      simp only [Multiset.count_add, Multiset.count_replicate]
      split_ifs <;> ring
    obtain ⟨q, hq⟩ := ih₀ hla hprem (fun hk' ↦ by
      have hkpos : k > 0 := by omega
      rcases hno hkpos with ⟨hnoU, hnoΔ⟩
      exact ⟨fun F hF ↦ hnoU F (by
        rw [hU]
        rcases Multiset.mem_add.mp hF with h12 | h2
        · exact h12
        · exact Multiset.mem_add.mpr (Or.inr h2)), fun F hF ↦ hnoΔ F (by
        rcases Multiset.mem_add.mp hF with h12 | h3
        · rcases Multiset.mem_add.mp h12 with h1 | h1
          · exact Multiset.mem_add.mpr (Or.inl h1)
          · exact Multiset.mem_add.mpr (Or.inl h1)
        · exact Multiset.mem_add.mpr (Or.inr h3))⟩)
    have hL₁ : Γ₁ + Φ₁ + Φ₁ + L = (Γ₁ + L) + Φ₁ + Φ₁ := by
      classical
      ext x
      simp only [Multiset.count_add]
      ring
    have hR₁ : Δ₀ + Δ₀ + Ψ₀ + R = Δ₀ + Δ₀ + (Ψ₀ + R) := by rw [Multiset.add_assoc]
    have hL₂ : (Γ₁ + L) + Φ₁ = U + L := by
      rw [hU, Multiset.add_assoc, Multiset.add_comm L Φ₁, ← Multiset.add_assoc]
    have hR₂ : Δ₀ + (Ψ₀ + R) = Δ₀ + Ψ₀ + R := by rw [Multiset.add_assoc]
    refine ⟨(Proof.contr (q.cast hL₁ hR₁)).cast hL₂ hR₂, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_contr, Proof.allNonAnalyticLt_cast]
    exact hq
  | @negL Γ₀ Δ₀ B d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_negL] at hla
    obtain ⟨U₀, rfl, hΓ₀⟩ := multiset_cons_eq_add_replicate_of_ne (by intro h; cases h) hΛ
    obtain ⟨q, hq⟩ := ih₀ hla hΓ₀ (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoU, hnoΔ⟩
      have hnoNeg := hnoU (.neg B) (Multiset.mem_cons_self _ _)
      exact ⟨fun F hF ↦ hnoU F (Multiset.mem_cons_of_mem hF), fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoNeg (.neg h)
        · exact hnoΔ F hF'⟩)
    refine ⟨(Proof.negL (q.cast rfl (Multiset.cons_add B Δ₀ R))).cast
      (Multiset.cons_add (.neg B) U₀ L).symm rfl, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_negL, Proof.allNonAnalyticLt_cast]
    exact hq
  | @negR Γ₀ Δ₀ B d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_negR] at hla
    obtain ⟨q, hq⟩ := ih₀ hla (by rw [hΛ, Multiset.cons_add]) (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoU, hnoΔ⟩
      have hnoNeg := hnoΔ (.neg B) (Multiset.mem_cons_self _ _)
      exact ⟨fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoNeg (.neg h)
        · exact hnoU F hF', fun F hF ↦ hnoΔ F (Multiset.mem_cons_of_mem hF)⟩)
    refine ⟨(Proof.negR (q.cast (Multiset.cons_add B U L) rfl)).cast
      rfl (Multiset.cons_add (.neg B) Δ₀ R).symm, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_negR, Proof.allNonAnalyticLt_cast]
    exact hq
  | @andL Γ₀ Δ₀ B D d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_andL] at hla
    obtain ⟨U₀, rfl, hΓ₀⟩ := multiset_cons_eq_add_replicate_of_ne (by intro h; cases h) hΛ
    have hprem : B ::ₘ D ::ₘ Γ₀ = (B ::ₘ D ::ₘ U₀) + Multiset.replicate k (.box A) := by
      rw [hΓ₀, Multiset.cons_add, Multiset.cons_add]
    obtain ⟨q, hq⟩ := ih₀ hla hprem (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoU, hnoΔ⟩
      have hnoAnd := hnoU (.and B D) (Multiset.mem_cons_self _ _)
      exact ⟨fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoAnd (.andLeft h)
        · rcases Multiset.mem_cons.mp hF' with rfl | hF''
          · exact fun h ↦ hnoAnd (.andRight h)
          · exact hnoU F (Multiset.mem_cons_of_mem hF''), hnoΔ⟩)
    refine ⟨(Proof.andL (q.cast (by rw [Multiset.cons_add, Multiset.cons_add]) rfl)).cast
      (Multiset.cons_add (.and B D) U₀ L).symm rfl, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_andL, Proof.allNonAnalyticLt_cast]
    exact hq
  | @andR Γ₀ Δ₀ B D d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_andR] at hla
    obtain ⟨q₁, hq₁⟩ := ih₁ hla.1 hΛ (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoU, hnoΔ⟩
      have hnoAnd := hnoΔ (.and B D) (Multiset.mem_cons_self _ _)
      exact ⟨hnoU, fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoAnd (.andLeft h)
        · exact hnoΔ F (Multiset.mem_cons_of_mem hF')⟩)
    obtain ⟨q₂, hq₂⟩ := ih₂ hla.2 hΛ (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoU, hnoΔ⟩
      have hnoAnd := hnoΔ (.and B D) (Multiset.mem_cons_self _ _)
      exact ⟨hnoU, fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoAnd (.andRight h)
        · exact hnoΔ F (Multiset.mem_cons_of_mem hF')⟩)
    refine ⟨(Proof.andR
      (q₁.cast rfl (Multiset.cons_add B Δ₀ R))
      (q₂.cast rfl (Multiset.cons_add D Δ₀ R))).cast
      rfl (Multiset.cons_add (.and B D) Δ₀ R).symm, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_andR,
      Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_cast]
    exact ⟨hq₁, hq₂⟩
  | @orL Γ₀ Δ₀ B D d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_orL] at hla
    obtain ⟨U₀, rfl, hΓ₀⟩ := multiset_cons_eq_add_replicate_of_ne (by intro h; cases h) hΛ
    obtain ⟨q₁, hq₁⟩ := ih₁ hla.1 (by rw [hΓ₀, Multiset.cons_add]) (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoU, hnoΔ⟩
      have hnoOr := hnoU (.or B D) (Multiset.mem_cons_self _ _)
      exact ⟨fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoOr (.orLeft h)
        · exact hnoU F (Multiset.mem_cons_of_mem hF'), hnoΔ⟩)
    obtain ⟨q₂, hq₂⟩ := ih₂ hla.2 (by rw [hΓ₀, Multiset.cons_add]) (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoU, hnoΔ⟩
      have hnoOr := hnoU (.or B D) (Multiset.mem_cons_self _ _)
      exact ⟨fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoOr (.orRight h)
        · exact hnoU F (Multiset.mem_cons_of_mem hF'), hnoΔ⟩)
    refine ⟨(Proof.orL
      (q₁.cast (Multiset.cons_add B U₀ L) rfl)
      (q₂.cast (Multiset.cons_add D U₀ L) rfl)).cast
      (Multiset.cons_add (.or B D) U₀ L).symm rfl, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_orL,
      Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_cast]
    exact ⟨hq₁, hq₂⟩
  | @orR Γ₀ Δ₀ B D d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_orR] at hla
    obtain ⟨q, hq⟩ := ih₀ hla hΛ (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoU, hnoΔ⟩
      have hnoOr := hnoΔ (.or B D) (Multiset.mem_cons_self _ _)
      exact ⟨hnoU, fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoOr (.orLeft h)
        · rcases Multiset.mem_cons.mp hF' with rfl | hF''
          · exact fun h ↦ hnoOr (.orRight h)
          · exact hnoΔ F (Multiset.mem_cons_of_mem hF'')⟩)
    refine ⟨(Proof.orR (q.cast rfl (by rw [Multiset.cons_add, Multiset.cons_add]))).cast
      rfl (Multiset.cons_add (.or B D) Δ₀ R).symm, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_orR, Proof.allNonAnalyticLt_cast]
    exact hq
  | @impL Γ₀ Δ₀ B D d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_impL] at hla
    obtain ⟨U₀, rfl, hΓ₀⟩ := multiset_cons_eq_add_replicate_of_ne (by intro h; cases h) hΛ
    obtain ⟨q₁, hq₁⟩ := ih₁ hla.1 hΓ₀ (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoU, hnoΔ⟩
      have hnoImp := hnoU (.imp B D) (Multiset.mem_cons_self _ _)
      exact ⟨fun F hF ↦ hnoU F (Multiset.mem_cons_of_mem hF), fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoImp (.impLeft h)
        · exact hnoΔ F hF'⟩)
    obtain ⟨q₂, hq₂⟩ := ih₂ hla.2 (by rw [hΓ₀, Multiset.cons_add]) (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoU, hnoΔ⟩
      have hnoImp := hnoU (.imp B D) (Multiset.mem_cons_self _ _)
      exact ⟨fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoImp (.impRight h)
        · exact hnoU F (Multiset.mem_cons_of_mem hF'), hnoΔ⟩)
    refine ⟨(Proof.impL
      (q₁.cast rfl (Multiset.cons_add B Δ₀ R))
      (q₂.cast (Multiset.cons_add D U₀ L) rfl)).cast
      (Multiset.cons_add (.imp B D) U₀ L).symm rfl, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_impL,
      Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_cast]
    exact ⟨hq₁, hq₂⟩
  | @impR Γ₀ Δ₀ B D d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_impR] at hla
    obtain ⟨q, hq⟩ := ih₀ hla (by rw [hΛ, Multiset.cons_add]) (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoU, hnoΔ⟩
      have hnoImp := hnoΔ (.imp B D) (Multiset.mem_cons_self _ _)
      exact ⟨fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoImp (.impLeft h)
        · exact hnoU F hF', fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoImp (.impRight h)
        · exact hnoΔ F (Multiset.mem_cons_of_mem hF')⟩)
    refine ⟨(Proof.impR
      (q.cast (Multiset.cons_add B U L) (Multiset.cons_add D Δ₀ R))).cast
      rfl (Multiset.cons_add (.imp B D) Δ₀ R).symm, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_impR, Proof.allNonAnalyticLt_cast]
    exact hq
  | @boxL Γ₀ Δ₀ B d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_boxL] at hla
    by_cases hk : k = 0
    · subst hk
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      refine ⟨(Proof.w L R (Proof.boxL d₀)).cast (by rw [hΛ]) rfl, ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_w, Proof.allNonAnalyticLt_boxL]
      exact hla.allNonAnalyticLt
    · by_cases hBA : Formula.box B = Formula.box A
      · cases hBA
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        have hΓ₀ := multiset_cons_eq_add_replicate_of_pos (Nat.succ_pos k') hΛ
        simp only [Nat.succ_sub_one] at hΓ₀
        have hnoA : ¬ (Formula.box A).IsSubformula A :=
          not_isSubformula_of_size_lt (by simp only [Formula.size_box]; omega)
        obtain ⟨q₀, hq₀⟩ := ih₀ hla (by rw [hΓ₀, Multiset.cons_add]) (fun _ ↦ by
          rcases hno (Nat.succ_pos k') with ⟨hnoU, hnoΔ⟩
          exact ⟨fun F hF ↦ by
            rcases Multiset.mem_cons.mp hF with rfl | hF'
            · exact hnoA
            · exact hnoU F hF', hnoΔ⟩)
        let pAw : Proof (U + L) (A ::ₘ (Δ₀ + R)) :=
          (Proof.w U Δ₀ pA).cast (Multiset.add_comm L U)
            (by rw [Multiset.cons_add, Multiset.add_comm R Δ₀])
        have hpAw : pAw.AllNonAnalyticLt (Formula.box A).size := by
          dsimp only [pAw]
          rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_w]; exact hpA
        refine ⟨Proof.cut A pAw (q₀.cast (Multiset.cons_add A U L) rfl), ?_⟩
        rw [Proof.allNonAnalyticLt_cut_iff]
        exact ⟨Or.inr (by simp only [Formula.size_box]; omega), hpAw,
          by rw [Proof.allNonAnalyticLt_cast]; exact hq₀⟩
      · obtain ⟨U₀, rfl, hΓ₀⟩ := multiset_cons_eq_add_replicate_of_ne hBA hΛ
        obtain ⟨q, hq⟩ := ih₀ hla (by rw [hΓ₀, Multiset.cons_add]) (fun hkpos ↦ by
          rcases hno hkpos with ⟨hnoU, hnoΔ⟩
          have hnoBox := hnoU (.box B) (Multiset.mem_cons_self _ _)
          exact ⟨fun F hF ↦ by
            rcases Multiset.mem_cons.mp hF with rfl | hF'
            · exact fun h ↦ hnoBox (.box h)
            · exact hnoU F (Multiset.mem_cons_of_mem hF'), hnoΔ⟩)
        refine ⟨(Proof.boxL (q.cast (Multiset.cons_add B U₀ L) rfl)).cast
          (Multiset.cons_add (.box B) U₀ L).symm rfl, ?_⟩
        rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_boxL, Proof.allNonAnalyticLt_cast]
        exact hq
  | @boxR Γ₀ Θ₀ B d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_boxR] at hla
    obtain ⟨q, hq⟩ := ih₀ hla hΛ (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoU, hnoΔ⟩
      have hnoBox := hnoΔ (.box B) (Multiset.mem_cons_self _ _)
      exact ⟨hnoU, fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoBox (.box h)
        · exact hnoΔ F (Multiset.mem_cons_of_mem hF')⟩)
    obtain ⟨L₀, hL₀⟩ := Formula.allBox_iff_exists_map.mp hL
    obtain ⟨R₀, hR₀⟩ := Formula.allBox_iff_exists_map.mp hR
    have hAllU : Formula.AllBox U := by
      rw [Formula.allBox_iff]
      intro F hF
      have hFΓ : F ∈ Γ₀.map Formula.box := by
        rw [hΛ]; exact Multiset.mem_add.mpr (Or.inl hF)
      obtain ⟨E, _, rfl⟩ := Multiset.mem_map.mp hFΓ
      exact Formula.isBox_box E
    obtain ⟨U₁, hU₁⟩ := Formula.allBox_iff_exists_map.mp hAllU
    have hLmap : U + L = (U₁ + L₀).map Formula.box := by
      rw [hU₁, hL₀, Multiset.map_add]
    have hRmap : (B ::ₘ Θ₀.map Formula.box) + R = B ::ₘ (Θ₀ + R₀).map Formula.box := by
      rw [hR₀, Multiset.cons_add, Multiset.map_add]
    have hRmap' : Formula.box B ::ₘ (Θ₀ + R₀).map Formula.box =
        (Formula.box B ::ₘ Θ₀.map Formula.box) + R := by
      rw [hR₀, Multiset.cons_add, Multiset.map_add]
    refine ⟨(Proof.boxR (q.cast hLmap hRmap)).cast hLmap.symm hRmap', ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_boxR, Proof.allNonAnalyticLt_cast]
    exact hq


end S5

end Papers.arxiv_2203_01600
