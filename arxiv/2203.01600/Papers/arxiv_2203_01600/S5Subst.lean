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


public import Papers.arxiv_2203_01600.S5Defs

import Mathlib.Tactic.Ring

/-!
# Classical Non-Boxed Substitution Lemmas for `S5` (Section 4.1)

This module proves the unified antecedent and succedent substitution lemmas (`substAntNonBox` and
`substSucNonBox`) used in the cut-restriction proof for `S5` (Section 4.1 of `arXiv:2203.01600`) to
eliminate non-analytic cuts on non-boxed classical connectives (`⊤`, `⊥`, `¬`, `∧`, `∨`, `⊃`).
-/

public section

namespace Papers.arxiv_2203_01600

namespace S5

universe u

variable {α : Type u}

/-- Repeat a multiset `n` times by iterated addition. -/
def repM {β : Type u} : ℕ → Multiset β → Multiset β
  | 0, _ => 0
  | n + 1, M => repM n M + M

/-- Repeating zero times yields `0`. -/
theorem repM_zero {β : Type u} (M : Multiset β) : repM 0 M = 0 := by rfl

/-- Repeating `n + 1` times appends one copy. -/
theorem repM_succ {β : Type u} (n : ℕ) (M : Multiset β) :
    repM (n + 1) M = repM n M + M := by rfl

/-- Repeating the empty multiset yields `0`. -/
theorem repM_zero_right {β : Type u} (n : ℕ) : repM n (0 : Multiset β) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repM_succ, ih, Multiset.add_zero]

/-- Repeating `m + n` times is the sum of repeating `m` and `n` times. -/
theorem repM_add {β : Type u} (m n : ℕ) (M : Multiset β) :
    repM (m + n) M = repM m M + repM n M := by
  induction n with
  | zero => simp only [Nat.add_zero, repM_zero, Multiset.add_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, repM_succ, repM_succ, ih, Multiset.add_assoc]

/-- The multiplicity of `x` in `repM n M` is `n * M.count x`. -/
theorem count_repM {β : Type u} [DecidableEq β] (n : ℕ) (M : Multiset β) (x : β) :
    Multiset.count x (repM n M) = n * Multiset.count x M := by
  induction n with
  | zero => simp only [repM_zero, Multiset.count_zero, zero_mul]
  | succ n ih =>
    rw [repM_succ, Multiset.count_add, ih, Nat.succ_mul]

namespace Proof

/-- The multiset of all cut-formulas appearing in an `S5` proof. -/
def cutFormulas {Γ Δ : Multiset (Formula α)} : Proof Γ Δ → Multiset (Formula α)
  | .init _ | .topR | .botL => 0
  | .cut A d₁ d₂ => A ::ₘ (d₁.cutFormulas + d₂.cutFormulas)
  | .w _ _ d | .contr d | .negL d | .negR d | .andL d | .orR d
  | .impR d | .boxL d | .boxR d => d.cutFormulas
  | .andR d₁ d₂ | .orL d₁ d₂ | .impL d₁ d₂ => d₁.cutFormulas + d₂.cutFormulas

@[simp] theorem cutFormulas_init (p : α) : (Proof.init p).cutFormulas = 0 := by rfl
@[simp] theorem cutFormulas_topR : (Proof.topR (α := α)).cutFormulas = 0 := by rfl
@[simp] theorem cutFormulas_botL : (Proof.botL (α := α)).cutFormulas = 0 := by rfl
@[simp] theorem cutFormulas_cut {Γ Δ : Multiset (Formula α)} (A : Formula α)
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof (A ::ₘ Γ) Δ) :
    (Proof.cut A d₁ d₂).cutFormulas = A ::ₘ (d₁.cutFormulas + d₂.cutFormulas) := by rfl
@[simp] theorem cutFormulas_w {Γ Δ : Multiset (Formula α)} (Φ Ψ : Multiset (Formula α))
    (d : Proof Γ Δ) : (Proof.w Φ Ψ d).cutFormulas = d.cutFormulas := by rfl
@[simp] theorem cutFormulas_contr {Γ Φ Δ Ψ : Multiset (Formula α)}
    (d : Proof (Γ + Φ + Φ) (Δ + Δ + Ψ)) : (Proof.contr d).cutFormulas = d.cutFormulas := by rfl
@[simp] theorem cutFormulas_negL {Γ Δ : Multiset (Formula α)} {A : Formula α}
    (d : Proof Γ (A ::ₘ Δ)) : (Proof.negL d).cutFormulas = d.cutFormulas := by rfl
@[simp] theorem cutFormulas_negR {Γ Δ : Multiset (Formula α)} {A : Formula α}
    (d : Proof (A ::ₘ Γ) Δ) : (Proof.negR d).cutFormulas = d.cutFormulas := by rfl
@[simp] theorem cutFormulas_andL {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof (A ::ₘ B ::ₘ Γ) Δ) : (Proof.andL d).cutFormulas = d.cutFormulas := by rfl
@[simp] theorem cutFormulas_andR {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof Γ (B ::ₘ Δ)) :
    (Proof.andR d₁ d₂).cutFormulas = d₁.cutFormulas + d₂.cutFormulas := by rfl
@[simp] theorem cutFormulas_orL {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof (A ::ₘ Γ) Δ) (d₂ : Proof (B ::ₘ Γ) Δ) :
    (Proof.orL d₁ d₂).cutFormulas = d₁.cutFormulas + d₂.cutFormulas := by rfl
@[simp] theorem cutFormulas_orR {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof Γ (A ::ₘ B ::ₘ Δ)) : (Proof.orR d).cutFormulas = d.cutFormulas := by rfl
@[simp] theorem cutFormulas_impL {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof (B ::ₘ Γ) Δ) :
    (Proof.impL d₁ d₂).cutFormulas = d₁.cutFormulas + d₂.cutFormulas := by rfl
@[simp] theorem cutFormulas_impR {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof (A ::ₘ Γ) (B ::ₘ Δ)) : (Proof.impR d).cutFormulas = d.cutFormulas := by rfl
@[simp] theorem cutFormulas_boxL {Γ Δ : Multiset (Formula α)} {A : Formula α}
    (d : Proof (A ::ₘ Γ) Δ) : (Proof.boxL d).cutFormulas = d.cutFormulas := by rfl
@[simp] theorem cutFormulas_boxR {Γ Θ : Multiset (Formula α)} {A : Formula α}
    (d : Proof (Γ.map Formula.box) (A ::ₘ Θ.map Formula.box)) :
    (Proof.boxR d).cutFormulas = d.cutFormulas := by rfl

@[simp]
theorem cutFormulas_cast {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Formula α)} (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂)
    (d : Proof Γ₁ Δ₁) : (d.cast hΓ hΔ).cutFormulas = d.cutFormulas := by
  subst hΓ; subst hΔ; rw [Proof.cast_rfl]

/-- An `S5` proof is cut-free iff its multiset of cut-formulas is empty. -/
theorem isCutFree_iff_cutFormulas_eq_zero {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) :
    d.IsCutFree ↔ d.cutFormulas = 0 := by
  induction d with
  | init _ => simp only [isCutFree_init, cutFormulas_init]
  | topR => simp only [isCutFree_topR, cutFormulas_topR]
  | botL => simp only [isCutFree_botL, cutFormulas_botL]
  | cut _ _ _ _ _ => simp only [isCutFree_cut, cutFormulas_cut, Multiset.cons_ne_zero]
  | w _ _ _ ih | contr _ ih | negL _ ih | negR _ ih | andL _ ih | orR _ ih
  | impR _ ih | boxL _ ih | boxR _ ih =>
    simp only [isCutFree_w, isCutFree_contr, isCutFree_negL, isCutFree_negR, isCutFree_andL,
      isCutFree_orR, isCutFree_impR, isCutFree_boxL, isCutFree_boxR, cutFormulas_w,
      cutFormulas_contr, cutFormulas_negL, cutFormulas_negR, cutFormulas_andL, cutFormulas_orR,
      cutFormulas_impR, cutFormulas_boxL, cutFormulas_boxR]
    exact ih
  | andR _ _ ih₁ ih₂ =>
    rw [isCutFree_andR, cutFormulas_andR, ih₁, ih₂]
    simp only [← Multiset.card_eq_zero, Multiset.card_add]
    omega
  | orL _ _ ih₁ ih₂ =>
    rw [isCutFree_orL, cutFormulas_orL, ih₁, ih₂]
    simp only [← Multiset.card_eq_zero, Multiset.card_add]
    omega
  | impL _ _ ih₁ ih₂ =>
    rw [isCutFree_impL, cutFormulas_impL, ih₁, ih₂]
    simp only [← Multiset.card_eq_zero, Multiset.card_add]
    omega

end Proof

/-! ### Unified non-boxed substitution lemmas for classical connectives -/

/-- Non-boxed antecedent substitution specification for classical connectives in `S5`. -/
inductive NonBoxAntMode :
    Formula α → Multiset (Formula α) → Multiset (Formula α) → Prop
  | top : NonBoxAntMode .top 0 0
  | neg (A : Formula α) : NonBoxAntMode (.neg A) 0 {A}
  | and (A B : Formula α) : NonBoxAntMode (.and A B) (A ::ₘ {B}) 0
  | orLeft (A B : Formula α) : NonBoxAntMode (.or A B) {A} 0
  | orRight (A B : Formula α) : NonBoxAntMode (.or A B) {B} 0
  | impLeft (A B : Formula α) : NonBoxAntMode (.imp A B) 0 {A}
  | impRight (A B : Formula α) : NonBoxAntMode (.imp A B) {B} 0

/-- Non-boxed succedent substitution specification for classical connectives in `S5`. -/
inductive NonBoxSucMode :
    Formula α → Multiset (Formula α) → Multiset (Formula α) → Prop
  | bot : NonBoxSucMode .bot 0 0
  | neg (A : Formula α) : NonBoxSucMode (.neg A) {A} 0
  | andLeft (A B : Formula α) : NonBoxSucMode (.and A B) 0 {A}
  | andRight (A B : Formula α) : NonBoxSucMode (.and A B) 0 {B}
  | or (A B : Formula α) : NonBoxSucMode (.or A B) 0 (A ::ₘ {B})
  | imp (A B : Formula α) : NonBoxSucMode (.imp A B) {A} {B}

/-- A strictly smaller formula cannot contain a strictly larger formula as a subformula. -/
theorem not_isSubformula_of_size_lt {A B : Formula α} (h : B.size < A.size) :
    ¬ A.IsSubformula B := fun hsub ↦ by
  have := hsub.size_le; omega

/-- Unified antecedent substitution for non-boxed classical connectives in `S5`. -/
theorem substAntNonBox {C : Formula α} {ΨL ΨR : Multiset (Formula α)}
    (hmode : NonBoxAntMode C ΨL ΨR)
    {Λ Δ : Multiset (Formula α)} (d : Proof Λ Δ) (hla : d.IsLocallyAnalytic)
    {U : Multiset (Formula α)} {k : ℕ} (hΛ : Λ = U + Multiset.replicate k C)
    (hno : k > 0 → (∀ F ∈ U, ¬ C.IsSubformula F) ∧ (∀ F ∈ Δ, ¬ C.IsSubformula F)) :
    ∃ q : Proof (U + repM k ΨL) (Δ + repM k ΨR), q.AllNonAnalyticLt C.size := by
  induction d generalizing U k with
  | init p =>
    by_cases hk : k = 0
    · subst hk
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      refine ⟨(Proof.init p).cast (by rw [hΛ, repM_zero, Multiset.add_zero])
        (by rw [repM_zero, Multiset.add_zero]), ?_⟩
      rw [Proof.allNonAnalyticLt_cast]; exact Proof.allNonAnalyticLt_init _ _
    · have hmem : C ∈ ({Formula.atom p} : Multiset (Formula α)) := by
        rw [hΛ]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hk, rfl⟩))
      rw [Multiset.mem_singleton] at hmem
      subst hmem; cases hmode
  | topR =>
    by_cases hk : k = 0
    · subst hk
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      refine ⟨Proof.topR.cast (by rw [hΛ, repM_zero, Multiset.add_zero])
        (by rw [repM_zero, Multiset.add_zero]), ?_⟩
      rw [Proof.allNonAnalyticLt_cast]; exact Proof.allNonAnalyticLt_topR _
    · have hmem : C ∈ (0 : Multiset (Formula α)) := by
        rw [hΛ]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hk, rfl⟩))
      exact (Multiset.notMem_zero C hmem).elim
  | botL =>
    by_cases hk : k = 0
    · subst hk
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      refine ⟨Proof.botL.cast (by rw [hΛ, repM_zero, Multiset.add_zero])
        (by rw [repM_zero, Multiset.add_zero]), ?_⟩
      rw [Proof.allNonAnalyticLt_cast]; exact Proof.allNonAnalyticLt_botL _
    · have hmem : C ∈ ({Formula.bot} : Multiset (Formula α)) := by
        rw [hΛ]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hk, rfl⟩))
      rw [Multiset.mem_singleton] at hmem
      subst hmem; cases hmode
  | @cut Γ' Δ' A d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_cut_iff] at hla
    rcases hla with ⟨hanal, hla₁, hla₂⟩
    by_cases hk : k = 0
    · subst hk
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      refine ⟨(Proof.cut A d₁ d₂).cast (by rw [hΛ, repM_zero, Multiset.add_zero])
        (by rw [repM_zero, Multiset.add_zero]), ?_⟩
      rw [Proof.allNonAnalyticLt_cast]
      exact ((Proof.isLocallyAnalytic_cut_iff A d₁ d₂).mpr ⟨hanal, hla₁, hla₂⟩).allNonAnalyticLt
    · have hkpos : k > 0 := Nat.pos_of_ne_zero hk
      rcases hno hkpos with ⟨hnoU, hnoΔ⟩
      by_cases hAC : A = C
      · subst hAC
        have hΛ₂ : A ::ₘ Γ' = U + Multiset.replicate (k + 1) A := by
          rw [hΛ, Multiset.replicate_succ, Multiset.add_cons]
        obtain ⟨q, hq⟩ := ih₂ hla₂ hΛ₂ (fun _ ↦ ⟨hnoU, hnoΔ⟩)
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        have hL : U + repM (k' + 1 + 1) ΨL = (U + repM k' ΨL) + ΨL + ΨL := by
          rw [repM_succ, repM_succ, ← Multiset.add_assoc, ← Multiset.add_assoc]
        have hR : Δ' + repM (k' + 1 + 1) ΨR = ΨR + ΨR + (Δ' + repM k' ΨR) := by
          classical
          ext x
          simp only [Multiset.count_add, count_repM]
          ring
        have hL' : (U + repM k' ΨL) + ΨL = U + repM (k' + 1) ΨL := by
          rw [repM_succ, ← Multiset.add_assoc]
        have hR' : ΨR + (Δ' + repM k' ΨR) = Δ' + repM (k' + 1) ΨR := by
          classical
          ext x
          simp only [Multiset.count_add, count_repM]
          ring
        let q' : Proof (U + repM (k' + 1) ΨL) (Δ' + repM (k' + 1) ΨR) :=
          (Proof.contr (q.cast hL hR)).cast hL' hR'
        refine ⟨q', ?_⟩
        dsimp only [q']
        rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_contr,
          Proof.allNonAnalyticLt_cast]
        exact hq
      · have hnoA : ¬ C.IsSubformula A := by
          intro hCA
          rw [isAnalyticCut_iff, Sequent.hasSubformula_iff] at hanal
          rcases hanal with ⟨B, hB, hAB⟩ | ⟨B, hB, hAB⟩
          · rw [hΛ] at hB
            rcases Multiset.mem_add.mp hB with hBU | hBrep
            · exact hnoU B hBU (hCA.trans hAB)
            · rw [(Multiset.mem_replicate.mp hBrep).2] at hAB
              exact hAC (Formula.IsSubformula.antisymm hAB hCA)
          · exact hnoΔ B hB (hCA.trans hAB)
        have hAok : IsAnalyticCut A (U + repM k ΨL) (Δ' + repM k ΨR) ∨ A.size < C.size := by
          rw [isAnalyticCut_iff, Sequent.hasSubformula_iff] at hanal
          rcases hanal with ⟨B, hB, hAB⟩ | ⟨B, hB, hAB⟩
          · rw [hΛ] at hB
            rcases Multiset.mem_add.mp hB with hBU | hBrep
            · exact Or.inl (isAnalyticCut_iff.mpr (Sequent.hasSubformula_iff.mpr
                (Or.inl ⟨B, Multiset.mem_add.mpr (Or.inl hBU), hAB⟩)))
            · rw [(Multiset.mem_replicate.mp hBrep).2] at hAB
              exact Or.inr (Formula.IsProperSubformula.size_lt
                (Formula.isProperSubformula_iff.mpr ⟨hAB, hAC⟩))
          · exact Or.inl (isAnalyticCut_iff.mpr (Sequent.hasSubformula_iff.mpr
                (Or.inr ⟨B, Multiset.mem_add.mpr (Or.inl hB), hAB⟩)))
        obtain ⟨q₁, hq₁⟩ := ih₁ hla₁ hΛ (fun _ ↦ ⟨hnoU, fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact hnoA
          · exact hnoΔ F hF'⟩)
        obtain ⟨q₂, hq₂⟩ := ih₂ hla₂ (by rw [hΛ, Multiset.cons_add]) (fun _ ↦ ⟨fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact hnoA
          · exact hnoU F hF', hnoΔ⟩)
        refine ⟨Proof.cut A
          (q₁.cast rfl (Multiset.cons_add A Δ' (repM k ΨR)))
          (q₂.cast (Multiset.cons_add A U (repM k ΨL)) rfl), ?_⟩
        rw [Proof.allNonAnalyticLt_cut_iff, Proof.allNonAnalyticLt_cast,
          Proof.allNonAnalyticLt_cast]
        exact ⟨hAok, hq₁, hq₂⟩
  | @w Γ₀ Δ₀ Φ Ψ d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_w] at hla
    obtain ⟨Γ₁, Φ₁, k₁, k₂, hΓ₀, hΦ, hU, hk⟩ := multiset_riesz_replicate hΛ
    obtain ⟨q, hq⟩ := ih₀ hla hΓ₀ (fun hk₁ ↦ by
      have hkpos : k > 0 := by omega
      rcases hno hkpos with ⟨hnoU, hnoΔ⟩
      refine ⟨fun F hF ↦ hnoU F (by rw [hU]; exact Multiset.mem_add.mpr (Or.inl hF)),
        fun F hF ↦ hnoΔ F (Multiset.mem_add.mpr (Or.inl hF))⟩)
    have hL : (Γ₁ + repM k₁ ΨL) + (Φ₁ + repM k₂ ΨL) = U + repM k ΨL := by
      rw [hU, hk, repM_add]
      classical
      ext x
      simp only [Multiset.count_add]
      ring
    have hR : (Δ₀ + repM k₁ ΨR) + (Ψ + repM k₂ ΨR) = (Δ₀ + Ψ) + repM k ΨR := by
      rw [hk, repM_add]
      classical
      ext x
      simp only [Multiset.count_add]
      ring
    refine ⟨(Proof.w (Φ₁ + repM k₂ ΨL) (Ψ + repM k₂ ΨR) q).cast hL hR, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_w]; exact hq
  | @contr Γ₀ Φ₀ Δ₀ Ψ₀ d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_contr] at hla
    obtain ⟨Γ₁, Φ₁, k₁, k₂, hΓ₀, hΦ₀, hU, hk⟩ := multiset_riesz_replicate hΛ
    have hprem : Γ₀ + Φ₀ + Φ₀ = (Γ₁ + Φ₁ + Φ₁) + Multiset.replicate (k₁ + k₂ + k₂) C := by
      rw [hΓ₀, hΦ₀]
      classical
      ext x
      simp only [Multiset.count_add, Multiset.count_replicate]
      split_ifs <;> ring
    obtain ⟨q, hq⟩ := ih₀ hla hprem (fun hk' ↦ by
      have hkpos : k > 0 := by omega
      rcases hno hkpos with ⟨hnoU, hnoΔ⟩
      refine ⟨fun F hF ↦ hnoU F (by
        rw [hU]
        rcases Multiset.mem_add.mp hF with h12 | h2
        · exact h12
        · exact Multiset.mem_add.mpr (Or.inr h2)), fun F hF ↦ hnoΔ F (by
        rcases Multiset.mem_add.mp hF with h12 | h3
        · rcases Multiset.mem_add.mp h12 with h1 | h1
          · exact Multiset.mem_add.mpr (Or.inl h1)
          · exact Multiset.mem_add.mpr (Or.inl h1)
        · exact Multiset.mem_add.mpr (Or.inr h3))⟩)
    have hL₁ : (Γ₁ + Φ₁ + Φ₁) + repM (k₁ + k₂ + k₂) ΨL =
        (Γ₁ + repM k₁ ΨL) + (Φ₁ + repM k₂ ΨL) + (Φ₁ + repM k₂ ΨL) := by
      classical
      ext x
      simp only [Multiset.count_add, count_repM]
      ring
    have hR₁ : (Δ₀ + Δ₀ + Ψ₀) + repM (k₁ + k₂ + k₂) ΨR =
        (Δ₀ + repM k₂ ΨR) + (Δ₀ + repM k₂ ΨR) + (Ψ₀ + repM k₁ ΨR) := by
      classical
      ext x
      simp only [Multiset.count_add, count_repM]
      ring
    have hL₂ : (Γ₁ + repM k₁ ΨL) + (Φ₁ + repM k₂ ΨL) = U + repM k ΨL := by
      rw [hU, hk]
      classical
      ext x
      simp only [Multiset.count_add, count_repM]
      ring
    have hR₂ : (Δ₀ + repM k₂ ΨR) + (Ψ₀ + repM k₁ ΨR) = (Δ₀ + Ψ₀) + repM k ΨR := by
      rw [hk]
      classical
      ext x
      simp only [Multiset.count_add, count_repM]
      ring
    refine ⟨(Proof.contr (q.cast hL₁ hR₁)).cast hL₂ hR₂, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_contr, Proof.allNonAnalyticLt_cast]
    exact hq
  | @negL Γ' Δ' A d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_negL] at hla
    by_cases hC : Formula.neg A = C
    · subst hC
      cases hmode with
      | neg =>
        by_cases hk : k = 0
        · subst hk
          simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
          refine ⟨(Proof.negL d₀).cast (by rw [hΛ, repM_zero, Multiset.add_zero])
            (by rw [repM_zero, Multiset.add_zero]), ?_⟩
          rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_negL]
          exact hla.allNonAnalyticLt
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
          have hΓ' := multiset_cons_eq_add_replicate_of_pos (Nat.succ_pos k') hΛ
          simp only [Nat.succ_sub_one] at hΓ'
          have hnoA : ¬ (Formula.neg A).IsSubformula A :=
            not_isSubformula_of_size_lt (by simp only [Formula.size_neg]; omega)
          obtain ⟨q, hq⟩ := ih₀ hla hΓ' (fun _ ↦ by
            rcases hno (Nat.succ_pos k') with ⟨hnoU, hnoΔ⟩
            exact ⟨hnoU, fun F hF ↦ by
              rcases Multiset.mem_cons.mp hF with rfl | hF'
              · exact hnoA
              · exact hnoΔ F hF'⟩)
          have hL : U + repM k' 0 = U + repM (k' + 1) 0 := by
            simp only [repM_zero_right]
          have hR : (A ::ₘ Δ') + repM k' {A} = Δ' + repM (k' + 1) {A} := by
            rw [repM_succ, Multiset.cons_add, ← Multiset.singleton_add A,
              Multiset.add_comm {A} (Δ' + repM k' {A}), Multiset.add_assoc]
          refine ⟨q.cast hL hR, ?_⟩
          rw [Proof.allNonAnalyticLt_cast]; exact hq
    · obtain ⟨U₀, rfl, hΓ'⟩ := multiset_cons_eq_add_replicate_of_ne hC hΛ
      obtain ⟨q, hq⟩ := ih₀ hla hΓ' (fun hkpos ↦ by
        rcases hno hkpos with ⟨hnoU, hnoΔ⟩
        have hnoNeg := hnoU (.neg A) (Multiset.mem_cons_self _ _)
        exact ⟨fun F hF ↦ hnoU F (Multiset.mem_cons_of_mem hF), fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact fun h ↦ hnoNeg (.neg h)
          · exact hnoΔ F hF'⟩)
      refine ⟨(Proof.negL (q.cast rfl (Multiset.cons_add A Δ' (repM k ΨR)))).cast
        (Multiset.cons_add (.neg A) U₀ (repM k ΨL)).symm rfl, ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_negL, Proof.allNonAnalyticLt_cast]
      exact hq
  | @negR Γ' Δ' A d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_negR] at hla
    obtain ⟨q, hq⟩ := ih₀ hla (by rw [hΛ, Multiset.cons_add]) (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoU, hnoΔ⟩
      have hnoNeg := hnoΔ (.neg A) (Multiset.mem_cons_self _ _)
      exact ⟨fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoNeg (.neg h)
        · exact hnoU F hF', fun F hF ↦ hnoΔ F (Multiset.mem_cons_of_mem hF)⟩)
    refine ⟨(Proof.negR (q.cast (Multiset.cons_add A U (repM k ΨL)) rfl)).cast
      rfl (Multiset.cons_add (.neg A) Δ' (repM k ΨR)).symm, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_negR, Proof.allNonAnalyticLt_cast]
    exact hq
  | @andL Γ' Δ' A B d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_andL] at hla
    by_cases hC : Formula.and A B = C
    · subst hC
      cases hmode with
      | and =>
        by_cases hk : k = 0
        · subst hk
          simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
          refine ⟨(Proof.andL d₀).cast (by rw [hΛ, repM_zero, Multiset.add_zero])
            (by rw [repM_zero, Multiset.add_zero]), ?_⟩
          rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_andL]
          exact hla.allNonAnalyticLt
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
          have hΓ' := multiset_cons_eq_add_replicate_of_pos (Nat.succ_pos k') hΛ
          simp only [Nat.succ_sub_one] at hΓ'
          have hnoA : ¬ (Formula.and A B).IsSubformula A :=
            not_isSubformula_of_size_lt (by simp only [Formula.size_and]; omega)
          have hnoB : ¬ (Formula.and A B).IsSubformula B :=
            not_isSubformula_of_size_lt (by simp only [Formula.size_and]; omega)
          have hprem : A ::ₘ B ::ₘ Γ' = (A ::ₘ B ::ₘ U) + Multiset.replicate k' (.and A B) := by
            rw [hΓ', Multiset.cons_add, Multiset.cons_add]
          obtain ⟨q, hq⟩ := ih₀ hla hprem (fun _ ↦ by
            rcases hno (Nat.succ_pos k') with ⟨hnoU, hnoΔ⟩
            exact ⟨fun F hF ↦ by
              rcases Multiset.mem_cons.mp hF with rfl | hF'
              · exact hnoA
              · rcases Multiset.mem_cons.mp hF' with rfl | hF''
                · exact hnoB
                · exact hnoU F hF'', hnoΔ⟩)
          have hL : (A ::ₘ B ::ₘ U) + repM k' (A ::ₘ {B}) = U + repM (k' + 1) (A ::ₘ {B}) := by
            rw [repM_succ, Multiset.cons_add, Multiset.cons_add,
              ← Multiset.singleton_add B, ← Multiset.cons_add A {B} (U + repM k' (A ::ₘ {B})),
              Multiset.add_comm (A ::ₘ {B}) (U + repM k' (A ::ₘ {B})), Multiset.add_assoc]
          have hR : Δ' + repM k' 0 = Δ' + repM (k' + 1) 0 := by
            simp only [repM_zero_right]
          refine ⟨q.cast hL hR, ?_⟩
          rw [Proof.allNonAnalyticLt_cast]; exact hq
    · obtain ⟨U₀, rfl, hΓ'⟩ := multiset_cons_eq_add_replicate_of_ne hC hΛ
      have hprem : A ::ₘ B ::ₘ Γ' = (A ::ₘ B ::ₘ U₀) + Multiset.replicate k C := by
        rw [hΓ', Multiset.cons_add, Multiset.cons_add]
      obtain ⟨q, hq⟩ := ih₀ hla hprem (fun hkpos ↦ by
        rcases hno hkpos with ⟨hnoU, hnoΔ⟩
        have hnoAnd := hnoU (.and A B) (Multiset.mem_cons_self _ _)
        exact ⟨fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact fun h ↦ hnoAnd (.andLeft h)
          · rcases Multiset.mem_cons.mp hF' with rfl | hF''
            · exact fun h ↦ hnoAnd (.andRight h)
            · exact hnoU F (Multiset.mem_cons_of_mem hF''), hnoΔ⟩)
      refine ⟨(Proof.andL (q.cast (by rw [Multiset.cons_add, Multiset.cons_add]) rfl)).cast
        (Multiset.cons_add (.and A B) U₀ (repM k ΨL)).symm rfl, ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_andL, Proof.allNonAnalyticLt_cast]
      exact hq
  | @andR Γ' Δ' A B d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_andR] at hla
    obtain ⟨q₁, hq₁⟩ := ih₁ hla.1 hΛ (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoU, hnoΔ⟩
      have hnoAnd := hnoΔ (.and A B) (Multiset.mem_cons_self _ _)
      exact ⟨hnoU, fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoAnd (.andLeft h)
        · exact hnoΔ F (Multiset.mem_cons_of_mem hF')⟩)
    obtain ⟨q₂, hq₂⟩ := ih₂ hla.2 hΛ (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoU, hnoΔ⟩
      have hnoAnd := hnoΔ (.and A B) (Multiset.mem_cons_self _ _)
      exact ⟨hnoU, fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoAnd (.andRight h)
        · exact hnoΔ F (Multiset.mem_cons_of_mem hF')⟩)
    refine ⟨(Proof.andR
      (q₁.cast rfl (Multiset.cons_add A Δ' (repM k ΨR)))
      (q₂.cast rfl (Multiset.cons_add B Δ' (repM k ΨR)))).cast
      rfl (Multiset.cons_add (.and A B) Δ' (repM k ΨR)).symm, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_andR,
      Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_cast]
    exact ⟨hq₁, hq₂⟩
  | @orL Γ' Δ' A B d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_orL] at hla
    by_cases hC : Formula.or A B = C
    · subst hC
      cases hmode with
      | orLeft =>
        by_cases hk : k = 0
        · subst hk
          simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
          refine ⟨(Proof.orL d₁ d₂).cast (by rw [hΛ, repM_zero, Multiset.add_zero])
            (by rw [repM_zero, Multiset.add_zero]), ?_⟩
          rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_orL]
          exact ⟨hla.1.allNonAnalyticLt, hla.2.allNonAnalyticLt⟩
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
          have hΓ' := multiset_cons_eq_add_replicate_of_pos (Nat.succ_pos k') hΛ
          simp only [Nat.succ_sub_one] at hΓ'
          have hnoA : ¬ (Formula.or A B).IsSubformula A :=
            not_isSubformula_of_size_lt (by simp only [Formula.size_or]; omega)
          obtain ⟨q, hq⟩ := ih₁ hla.1 (by rw [hΓ', Multiset.cons_add]) (fun _ ↦ by
            rcases hno (Nat.succ_pos k') with ⟨hnoU, hnoΔ⟩
            exact ⟨fun F hF ↦ by
              rcases Multiset.mem_cons.mp hF with rfl | hF'
              · exact hnoA
              · exact hnoU F hF', hnoΔ⟩)
          have hL : (A ::ₘ U) + repM k' {A} = U + repM (k' + 1) {A} := by
            rw [repM_succ, Multiset.cons_add, ← Multiset.singleton_add A,
              Multiset.add_comm {A} (U + repM k' {A}), Multiset.add_assoc]
          have hR : Δ' + repM k' 0 = Δ' + repM (k' + 1) 0 := by simp only [repM_zero_right]
          refine ⟨q.cast hL hR, ?_⟩
          rw [Proof.allNonAnalyticLt_cast]; exact hq
      | orRight =>
        by_cases hk : k = 0
        · subst hk
          simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
          refine ⟨(Proof.orL d₁ d₂).cast (by rw [hΛ, repM_zero, Multiset.add_zero])
            (by rw [repM_zero, Multiset.add_zero]), ?_⟩
          rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_orL]
          exact ⟨hla.1.allNonAnalyticLt, hla.2.allNonAnalyticLt⟩
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
          have hΓ' := multiset_cons_eq_add_replicate_of_pos (Nat.succ_pos k') hΛ
          simp only [Nat.succ_sub_one] at hΓ'
          have hnoB : ¬ (Formula.or A B).IsSubformula B :=
            not_isSubformula_of_size_lt (by simp only [Formula.size_or]; omega)
          obtain ⟨q, hq⟩ := ih₂ hla.2 (by rw [hΓ', Multiset.cons_add]) (fun _ ↦ by
            rcases hno (Nat.succ_pos k') with ⟨hnoU, hnoΔ⟩
            exact ⟨fun F hF ↦ by
              rcases Multiset.mem_cons.mp hF with rfl | hF'
              · exact hnoB
              · exact hnoU F hF', hnoΔ⟩)
          have hL : (B ::ₘ U) + repM k' {B} = U + repM (k' + 1) {B} := by
            rw [repM_succ, Multiset.cons_add, ← Multiset.singleton_add B,
              Multiset.add_comm {B} (U + repM k' {B}), Multiset.add_assoc]
          have hR : Δ' + repM k' 0 = Δ' + repM (k' + 1) 0 := by simp only [repM_zero_right]
          refine ⟨q.cast hL hR, ?_⟩
          rw [Proof.allNonAnalyticLt_cast]; exact hq
    · obtain ⟨U₀, rfl, hΓ'⟩ := multiset_cons_eq_add_replicate_of_ne hC hΛ
      obtain ⟨q₁, hq₁⟩ := ih₁ hla.1 (by rw [hΓ', Multiset.cons_add]) (fun hkpos ↦ by
        rcases hno hkpos with ⟨hnoU, hnoΔ⟩
        have hnoOr := hnoU (.or A B) (Multiset.mem_cons_self _ _)
        exact ⟨fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact fun h ↦ hnoOr (.orLeft h)
          · exact hnoU F (Multiset.mem_cons_of_mem hF'), hnoΔ⟩)
      obtain ⟨q₂, hq₂⟩ := ih₂ hla.2 (by rw [hΓ', Multiset.cons_add]) (fun hkpos ↦ by
        rcases hno hkpos with ⟨hnoU, hnoΔ⟩
        have hnoOr := hnoU (.or A B) (Multiset.mem_cons_self _ _)
        exact ⟨fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact fun h ↦ hnoOr (.orRight h)
          · exact hnoU F (Multiset.mem_cons_of_mem hF'), hnoΔ⟩)
      refine ⟨(Proof.orL
        (q₁.cast (Multiset.cons_add A U₀ (repM k ΨL)) rfl)
        (q₂.cast (Multiset.cons_add B U₀ (repM k ΨL)) rfl)).cast
        (Multiset.cons_add (.or A B) U₀ (repM k ΨL)).symm rfl, ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_orL,
        Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_cast]
      exact ⟨hq₁, hq₂⟩
  | @orR Γ' Δ' A B d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_orR] at hla
    obtain ⟨q, hq⟩ := ih₀ hla hΛ (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoU, hnoΔ⟩
      have hnoOr := hnoΔ (.or A B) (Multiset.mem_cons_self _ _)
      exact ⟨hnoU, fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoOr (.orLeft h)
        · rcases Multiset.mem_cons.mp hF' with rfl | hF''
          · exact fun h ↦ hnoOr (.orRight h)
          · exact hnoΔ F (Multiset.mem_cons_of_mem hF'')⟩)
    refine ⟨(Proof.orR (q.cast rfl (by rw [Multiset.cons_add, Multiset.cons_add]))).cast
      rfl (Multiset.cons_add (.or A B) Δ' (repM k ΨR)).symm, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_orR, Proof.allNonAnalyticLt_cast]
    exact hq
  | @impL Γ' Δ' A B d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_impL] at hla
    by_cases hC : Formula.imp A B = C
    · subst hC
      cases hmode with
      | impLeft =>
        by_cases hk : k = 0
        · subst hk
          simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
          refine ⟨(Proof.impL d₁ d₂).cast (by rw [hΛ, repM_zero, Multiset.add_zero])
            (by rw [repM_zero, Multiset.add_zero]), ?_⟩
          rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_impL]
          exact ⟨hla.1.allNonAnalyticLt, hla.2.allNonAnalyticLt⟩
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
          have hΓ' := multiset_cons_eq_add_replicate_of_pos (Nat.succ_pos k') hΛ
          simp only [Nat.succ_sub_one] at hΓ'
          have hnoA : ¬ (Formula.imp A B).IsSubformula A :=
            not_isSubformula_of_size_lt (by simp only [Formula.size_imp]; omega)
          obtain ⟨q, hq⟩ := ih₁ hla.1 hΓ' (fun _ ↦ by
            rcases hno (Nat.succ_pos k') with ⟨hnoU, hnoΔ⟩
            exact ⟨hnoU, fun F hF ↦ by
              rcases Multiset.mem_cons.mp hF with rfl | hF'
              · exact hnoA
              · exact hnoΔ F hF'⟩)
          have hL : U + repM k' 0 = U + repM (k' + 1) 0 := by simp only [repM_zero_right]
          have hR : (A ::ₘ Δ') + repM k' {A} = Δ' + repM (k' + 1) {A} := by
            rw [repM_succ, Multiset.cons_add, ← Multiset.singleton_add A,
              Multiset.add_comm {A} (Δ' + repM k' {A}), Multiset.add_assoc]
          refine ⟨q.cast hL hR, ?_⟩
          rw [Proof.allNonAnalyticLt_cast]; exact hq
      | impRight =>
        by_cases hk : k = 0
        · subst hk
          simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
          refine ⟨(Proof.impL d₁ d₂).cast (by rw [hΛ, repM_zero, Multiset.add_zero])
            (by rw [repM_zero, Multiset.add_zero]), ?_⟩
          rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_impL]
          exact ⟨hla.1.allNonAnalyticLt, hla.2.allNonAnalyticLt⟩
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
          have hΓ' := multiset_cons_eq_add_replicate_of_pos (Nat.succ_pos k') hΛ
          simp only [Nat.succ_sub_one] at hΓ'
          have hnoB : ¬ (Formula.imp A B).IsSubformula B :=
            not_isSubformula_of_size_lt (by simp only [Formula.size_imp]; omega)
          obtain ⟨q, hq⟩ := ih₂ hla.2 (by rw [hΓ', Multiset.cons_add]) (fun _ ↦ by
            rcases hno (Nat.succ_pos k') with ⟨hnoU, hnoΔ⟩
            exact ⟨fun F hF ↦ by
              rcases Multiset.mem_cons.mp hF with rfl | hF'
              · exact hnoB
              · exact hnoU F hF', hnoΔ⟩)
          have hL : (B ::ₘ U) + repM k' {B} = U + repM (k' + 1) {B} := by
            rw [repM_succ, Multiset.cons_add, ← Multiset.singleton_add B,
              Multiset.add_comm {B} (U + repM k' {B}), Multiset.add_assoc]
          have hR : Δ' + repM k' 0 = Δ' + repM (k' + 1) 0 := by simp only [repM_zero_right]
          refine ⟨q.cast hL hR, ?_⟩
          rw [Proof.allNonAnalyticLt_cast]; exact hq
    · obtain ⟨U₀, rfl, hΓ'⟩ := multiset_cons_eq_add_replicate_of_ne hC hΛ
      obtain ⟨q₁, hq₁⟩ := ih₁ hla.1 hΓ' (fun hkpos ↦ by
        rcases hno hkpos with ⟨hnoU, hnoΔ⟩
        have hnoImp := hnoU (.imp A B) (Multiset.mem_cons_self _ _)
        exact ⟨fun F hF ↦ hnoU F (Multiset.mem_cons_of_mem hF), fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact fun h ↦ hnoImp (.impLeft h)
          · exact hnoΔ F hF'⟩)
      obtain ⟨q₂, hq₂⟩ := ih₂ hla.2 (by rw [hΓ', Multiset.cons_add]) (fun hkpos ↦ by
        rcases hno hkpos with ⟨hnoU, hnoΔ⟩
        have hnoImp := hnoU (.imp A B) (Multiset.mem_cons_self _ _)
        exact ⟨fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact fun h ↦ hnoImp (.impRight h)
          · exact hnoU F (Multiset.mem_cons_of_mem hF'), hnoΔ⟩)
      refine ⟨(Proof.impL
        (q₁.cast rfl (Multiset.cons_add A Δ' (repM k ΨR)))
        (q₂.cast (Multiset.cons_add B U₀ (repM k ΨL)) rfl)).cast
        (Multiset.cons_add (.imp A B) U₀ (repM k ΨL)).symm rfl, ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_impL,
        Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_cast]
      exact ⟨hq₁, hq₂⟩
  | @impR Γ' Δ' A B d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_impR] at hla
    obtain ⟨q, hq⟩ := ih₀ hla (by rw [hΛ, Multiset.cons_add]) (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoU, hnoΔ⟩
      have hnoImp := hnoΔ (.imp A B) (Multiset.mem_cons_self _ _)
      exact ⟨fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoImp (.impLeft h)
        · exact hnoU F hF', fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoImp (.impRight h)
        · exact hnoΔ F (Multiset.mem_cons_of_mem hF')⟩)
    refine ⟨(Proof.impR
      (q.cast (Multiset.cons_add A U (repM k ΨL)) (Multiset.cons_add B Δ' (repM k ΨR)))).cast
      rfl (Multiset.cons_add (.imp A B) Δ' (repM k ΨR)).symm, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_impR, Proof.allNonAnalyticLt_cast]
    exact hq
  | @boxL Γ' Δ' A d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_boxL] at hla
    have hC : Formula.box A ≠ C := by intro h; subst h; cases hmode
    obtain ⟨U₀, rfl, hΓ'⟩ := multiset_cons_eq_add_replicate_of_ne hC hΛ
    obtain ⟨q, hq⟩ := ih₀ hla (by rw [hΓ', Multiset.cons_add]) (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoU, hnoΔ⟩
      have hnoBox := hnoU (.box A) (Multiset.mem_cons_self _ _)
      exact ⟨fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoBox (.box h)
        · exact hnoU F (Multiset.mem_cons_of_mem hF'), hnoΔ⟩)
    refine ⟨(Proof.boxL (q.cast (Multiset.cons_add A U₀ (repM k ΨL)) rfl)).cast
      (Multiset.cons_add (.box A) U₀ (repM k ΨL)).symm rfl, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_boxL, Proof.allNonAnalyticLt_cast]
    exact hq
  | @boxR Γ₀ Θ₀ A d₀ _ =>
    rw [Proof.isLocallyAnalytic_boxR] at hla
    by_cases hk : k = 0
    · subst hk
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      refine ⟨(Proof.boxR d₀).cast (by rw [hΛ, repM_zero, Multiset.add_zero])
        (by rw [repM_zero, Multiset.add_zero]), ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_boxR]
      exact hla.allNonAnalyticLt
    · have hmem : C ∈ Γ₀.map Formula.box := by
        rw [hΛ]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hk, rfl⟩))
      obtain ⟨B, _, rfl⟩ := Multiset.mem_map.mp hmem
      cases hmode

/-- Unified succedent substitution for non-boxed classical connectives in `S5`. -/
theorem substSucNonBox {C : Formula α} {ΨL ΨR : Multiset (Formula α)}
    (hmode : NonBoxSucMode C ΨL ΨR)
    {Γ Ω : Multiset (Formula α)} (d : Proof Γ Ω) (hla : d.IsLocallyAnalytic)
    {U : Multiset (Formula α)} {k : ℕ} (hΩ : Ω = U + Multiset.replicate k C)
    (hno : k > 0 → (∀ F ∈ Γ, ¬ C.IsSubformula F) ∧ (∀ F ∈ U, ¬ C.IsSubformula F)) :
    ∃ q : Proof (Γ + repM k ΨL) (U + repM k ΨR), q.AllNonAnalyticLt C.size := by
  induction d generalizing U k with
  | init p =>
    by_cases hk : k = 0
    · subst hk
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      refine ⟨(Proof.init p).cast (by rw [repM_zero, Multiset.add_zero])
        (by rw [hΩ, repM_zero, Multiset.add_zero]), ?_⟩
      rw [Proof.allNonAnalyticLt_cast]; exact Proof.allNonAnalyticLt_init _ _
    · have hmem : C ∈ ({Formula.atom p} : Multiset (Formula α)) := by
        rw [hΩ]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hk, rfl⟩))
      rw [Multiset.mem_singleton] at hmem
      subst hmem; cases hmode
  | topR =>
    by_cases hk : k = 0
    · subst hk
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      refine ⟨Proof.topR.cast (by rw [repM_zero, Multiset.add_zero])
        (by rw [hΩ, repM_zero, Multiset.add_zero]), ?_⟩
      rw [Proof.allNonAnalyticLt_cast]; exact Proof.allNonAnalyticLt_topR _
    · have hmem : C ∈ ({Formula.top} : Multiset (Formula α)) := by
        rw [hΩ]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hk, rfl⟩))
      rw [Multiset.mem_singleton] at hmem
      subst hmem; cases hmode
  | botL =>
    by_cases hk : k = 0
    · subst hk
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      refine ⟨Proof.botL.cast (by rw [repM_zero, Multiset.add_zero])
        (by rw [hΩ, repM_zero, Multiset.add_zero]), ?_⟩
      rw [Proof.allNonAnalyticLt_cast]; exact Proof.allNonAnalyticLt_botL _
    · have hmem : C ∈ (0 : Multiset (Formula α)) := by
        rw [hΩ]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hk, rfl⟩))
      exact (Multiset.notMem_zero C hmem).elim
  | @cut Γ' Δ' A d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_cut_iff] at hla
    rcases hla with ⟨hanal, hla₁, hla₂⟩
    by_cases hk : k = 0
    · subst hk
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      refine ⟨(Proof.cut A d₁ d₂).cast (by rw [repM_zero, Multiset.add_zero])
        (by rw [hΩ, repM_zero, Multiset.add_zero]), ?_⟩
      rw [Proof.allNonAnalyticLt_cast]
      exact ((Proof.isLocallyAnalytic_cut_iff A d₁ d₂).mpr ⟨hanal, hla₁, hla₂⟩).allNonAnalyticLt
    · have hkpos : k > 0 := Nat.pos_of_ne_zero hk
      rcases hno hkpos with ⟨hnoΓ, hnoU⟩
      by_cases hAC : A = C
      · subst hAC
        have hΩ₁ : A ::ₘ Δ' = U + Multiset.replicate (k + 1) A := by
          rw [hΩ, Multiset.replicate_succ, Multiset.add_cons]
        obtain ⟨q, hq⟩ := ih₁ hla₁ hΩ₁ (fun _ ↦ ⟨hnoΓ, hnoU⟩)
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        have hL : Γ' + repM (k' + 1 + 1) ΨL = (Γ' + repM k' ΨL) + ΨL + ΨL := by
          rw [repM_succ, repM_succ, ← Multiset.add_assoc, ← Multiset.add_assoc]
        have hR : U + repM (k' + 1 + 1) ΨR = ΨR + ΨR + (U + repM k' ΨR) := by
          classical
          ext x
          simp only [Multiset.count_add, count_repM]
          ring
        have hL' : (Γ' + repM k' ΨL) + ΨL = Γ' + repM (k' + 1) ΨL := by
          rw [repM_succ, ← Multiset.add_assoc]
        have hR' : ΨR + (U + repM k' ΨR) = U + repM (k' + 1) ΨR := by
          classical
          ext x
          simp only [Multiset.count_add, count_repM]
          ring
        let q' : Proof (Γ' + repM (k' + 1) ΨL) (U + repM (k' + 1) ΨR) :=
          (Proof.contr (q.cast hL hR)).cast hL' hR'
        refine ⟨q', ?_⟩
        dsimp only [q']
        rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_contr,
          Proof.allNonAnalyticLt_cast]
        exact hq
      · have hnoA : ¬ C.IsSubformula A := by
          intro hCA
          rw [isAnalyticCut_iff, Sequent.hasSubformula_iff] at hanal
          rcases hanal with ⟨B, hB, hAB⟩ | ⟨B, hB, hAB⟩
          · exact hnoΓ B hB (hCA.trans hAB)
          · rw [hΩ] at hB
            rcases Multiset.mem_add.mp hB with hBU | hBrep
            · exact hnoU B hBU (hCA.trans hAB)
            · rw [(Multiset.mem_replicate.mp hBrep).2] at hAB
              exact hAC (Formula.IsSubformula.antisymm hAB hCA)
        have hAok : IsAnalyticCut A (Γ' + repM k ΨL) (U + repM k ΨR) ∨ A.size < C.size := by
          rw [isAnalyticCut_iff, Sequent.hasSubformula_iff] at hanal
          rcases hanal with ⟨B, hB, hAB⟩ | ⟨B, hB, hAB⟩
          · exact Or.inl (isAnalyticCut_iff.mpr (Sequent.hasSubformula_iff.mpr
                (Or.inl ⟨B, Multiset.mem_add.mpr (Or.inl hB), hAB⟩)))
          · rw [hΩ] at hB
            rcases Multiset.mem_add.mp hB with hBU | hBrep
            · exact Or.inl (isAnalyticCut_iff.mpr (Sequent.hasSubformula_iff.mpr
                (Or.inr ⟨B, Multiset.mem_add.mpr (Or.inl hBU), hAB⟩)))
            · rw [(Multiset.mem_replicate.mp hBrep).2] at hAB
              exact Or.inr (Formula.IsProperSubformula.size_lt
                (Formula.isProperSubformula_iff.mpr ⟨hAB, hAC⟩))
        obtain ⟨q₁, hq₁⟩ := ih₁ hla₁ (by rw [hΩ, Multiset.cons_add]) (fun _ ↦ ⟨hnoΓ, fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact hnoA
          · exact hnoU F hF'⟩)
        obtain ⟨q₂, hq₂⟩ := ih₂ hla₂ hΩ (fun _ ↦ ⟨fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact hnoA
          · exact hnoΓ F hF', hnoU⟩)
        refine ⟨Proof.cut A
          (q₁.cast rfl (Multiset.cons_add A U (repM k ΨR)))
          (q₂.cast (Multiset.cons_add A Γ' (repM k ΨL)) rfl), ?_⟩
        rw [Proof.allNonAnalyticLt_cut_iff, Proof.allNonAnalyticLt_cast,
          Proof.allNonAnalyticLt_cast]
        exact ⟨hAok, hq₁, hq₂⟩
  | @w Γ₀ Δ₀ Φ Ψ d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_w] at hla
    obtain ⟨Δ₁, Ψ₁, k₁, k₂, hΔ₀, hΨ, hU, hk⟩ := multiset_riesz_replicate hΩ
    obtain ⟨q, hq⟩ := ih₀ hla hΔ₀ (fun hk₁ ↦ by
      have hkpos : k > 0 := by omega
      rcases hno hkpos with ⟨hnoΓ, hnoU⟩
      refine ⟨fun F hF ↦ hnoΓ F (Multiset.mem_add.mpr (Or.inl hF)),
        fun F hF ↦ hnoU F (by rw [hU]; exact Multiset.mem_add.mpr (Or.inl hF))⟩)
    have hL : (Γ₀ + repM k₁ ΨL) + (Φ + repM k₂ ΨL) = (Γ₀ + Φ) + repM k ΨL := by
      rw [hk, repM_add]
      classical
      ext x
      simp only [Multiset.count_add]
      ring
    have hR : (Δ₁ + repM k₁ ΨR) + (Ψ₁ + repM k₂ ΨR) = U + repM k ΨR := by
      rw [hU, hk, repM_add]
      classical
      ext x
      simp only [Multiset.count_add]
      ring
    refine ⟨(Proof.w (Φ + repM k₂ ΨL) (Ψ₁ + repM k₂ ΨR) q).cast hL hR, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_w]; exact hq
  | @contr Γ₀ Φ₀ Δ₀ Ψ₀ d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_contr] at hla
    obtain ⟨Δ₁, Ψ₁, k₁, k₂, hΔ₀, hΨ₀, hU, hk⟩ := multiset_riesz_replicate hΩ
    have hprem : Δ₀ + Δ₀ + Ψ₀ = (Δ₁ + Δ₁ + Ψ₁) + Multiset.replicate (k₁ + k₁ + k₂) C := by
      rw [hΔ₀, hΨ₀]
      classical
      ext x
      simp only [Multiset.count_add, Multiset.count_replicate]
      split_ifs <;> ring
    obtain ⟨q, hq⟩ := ih₀ hla hprem (fun hk' ↦ by
      have hkpos : k > 0 := by omega
      rcases hno hkpos with ⟨hnoΓ, hnoU⟩
      refine ⟨fun F hF ↦ hnoΓ F (by
        rcases Multiset.mem_add.mp hF with h12 | h2
        · exact h12
        · exact Multiset.mem_add.mpr (Or.inr h2)), fun F hF ↦ hnoU F (by
        rw [hU]
        rcases Multiset.mem_add.mp hF with h12 | h3
        · rcases Multiset.mem_add.mp h12 with h1 | h1
          · exact Multiset.mem_add.mpr (Or.inl h1)
          · exact Multiset.mem_add.mpr (Or.inl h1)
        · exact Multiset.mem_add.mpr (Or.inr h3))⟩)
    have hL₁ : (Γ₀ + Φ₀ + Φ₀) + repM (k₁ + k₁ + k₂) ΨL =
        (Γ₀ + repM k₂ ΨL) + (Φ₀ + repM k₁ ΨL) + (Φ₀ + repM k₁ ΨL) := by
      classical
      ext x
      simp only [Multiset.count_add, count_repM]
      ring
    have hR₁ : (Δ₁ + Δ₁ + Ψ₁) + repM (k₁ + k₁ + k₂) ΨR =
        (Δ₁ + repM k₁ ΨR) + (Δ₁ + repM k₁ ΨR) + (Ψ₁ + repM k₂ ΨR) := by
      classical
      ext x
      simp only [Multiset.count_add, count_repM]
      ring
    have hL₂ : (Γ₀ + repM k₂ ΨL) + (Φ₀ + repM k₁ ΨL) = (Γ₀ + Φ₀) + repM k ΨL := by
      rw [hk]
      classical
      ext x
      simp only [Multiset.count_add, count_repM]
      ring
    have hR₂ : (Δ₁ + repM k₁ ΨR) + (Ψ₁ + repM k₂ ΨR) = U + repM k ΨR := by
      rw [hU, hk]
      classical
      ext x
      simp only [Multiset.count_add, count_repM]
      ring
    refine ⟨(Proof.contr (q.cast hL₁ hR₁)).cast hL₂ hR₂, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_contr, Proof.allNonAnalyticLt_cast]
    exact hq
  | @negL Γ' Δ' A d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_negL] at hla
    obtain ⟨q, hq⟩ := ih₀ hla (by rw [hΩ, Multiset.cons_add]) (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoΓ, hnoU⟩
      have hnoNeg := hnoΓ (.neg A) (Multiset.mem_cons_self _ _)
      exact ⟨fun F hF ↦ hnoΓ F (Multiset.mem_cons_of_mem hF), fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoNeg (.neg h)
        · exact hnoU F hF'⟩)
    refine ⟨(Proof.negL (q.cast rfl (Multiset.cons_add A U (repM k ΨR)))).cast
      (Multiset.cons_add (.neg A) Γ' (repM k ΨL)).symm rfl, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_negL, Proof.allNonAnalyticLt_cast]
    exact hq
  | @negR Γ' Δ' A d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_negR] at hla
    by_cases hC : Formula.neg A = C
    · subst hC
      cases hmode with
      | neg =>
        by_cases hk : k = 0
        · subst hk
          simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
          refine ⟨(Proof.negR d₀).cast (by rw [repM_zero, Multiset.add_zero])
            (by rw [hΩ, repM_zero, Multiset.add_zero]), ?_⟩
          rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_negR]
          exact hla.allNonAnalyticLt
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
          have hΔ' := multiset_cons_eq_add_replicate_of_pos (Nat.succ_pos k') hΩ
          simp only [Nat.succ_sub_one] at hΔ'
          have hnoA : ¬ (Formula.neg A).IsSubformula A :=
            not_isSubformula_of_size_lt (by simp only [Formula.size_neg]; omega)
          obtain ⟨q, hq⟩ := ih₀ hla hΔ' (fun _ ↦ by
            rcases hno (Nat.succ_pos k') with ⟨hnoΓ, hnoU⟩
            exact ⟨fun F hF ↦ by
              rcases Multiset.mem_cons.mp hF with rfl | hF'
              · exact hnoA
              · exact hnoΓ F hF', hnoU⟩)
          have hL : (A ::ₘ Γ') + repM k' {A} = Γ' + repM (k' + 1) {A} := by
            rw [repM_succ, Multiset.cons_add, ← Multiset.singleton_add A,
              Multiset.add_comm {A} (Γ' + repM k' {A}), Multiset.add_assoc]
          have hR : U + repM k' 0 = U + repM (k' + 1) 0 := by simp only [repM_zero_right]
          refine ⟨q.cast hL hR, ?_⟩
          rw [Proof.allNonAnalyticLt_cast]; exact hq
    · obtain ⟨U₀, rfl, hΔ'⟩ := multiset_cons_eq_add_replicate_of_ne hC hΩ
      obtain ⟨q, hq⟩ := ih₀ hla hΔ' (fun hkpos ↦ by
        rcases hno hkpos with ⟨hnoΓ, hnoU⟩
        have hnoNeg := hnoU (.neg A) (Multiset.mem_cons_self _ _)
        exact ⟨fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact fun h ↦ hnoNeg (.neg h)
          · exact hnoΓ F hF', fun F hF ↦ hnoU F (Multiset.mem_cons_of_mem hF)⟩)
      refine ⟨(Proof.negR (q.cast (Multiset.cons_add A Γ' (repM k ΨL)) rfl)).cast
        rfl (Multiset.cons_add (.neg A) U₀ (repM k ΨR)).symm, ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_negR, Proof.allNonAnalyticLt_cast]
      exact hq
  | @andL Γ' Δ' A B d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_andL] at hla
    obtain ⟨q, hq⟩ := ih₀ hla hΩ (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoΓ, hnoU⟩
      have hnoAnd := hnoΓ (.and A B) (Multiset.mem_cons_self _ _)
      exact ⟨fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoAnd (.andLeft h)
        · rcases Multiset.mem_cons.mp hF' with rfl | hF''
          · exact fun h ↦ hnoAnd (.andRight h)
          · exact hnoΓ F (Multiset.mem_cons_of_mem hF''), hnoU⟩)
    refine ⟨(Proof.andL (q.cast (by rw [Multiset.cons_add, Multiset.cons_add]) rfl)).cast
      (Multiset.cons_add (.and A B) Γ' (repM k ΨL)).symm rfl, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_andL, Proof.allNonAnalyticLt_cast]
    exact hq
  | @andR Γ' Δ' A B d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_andR] at hla
    by_cases hC : Formula.and A B = C
    · subst hC
      cases hmode with
      | andLeft =>
        by_cases hk : k = 0
        · subst hk
          simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
          refine ⟨(Proof.andR d₁ d₂).cast (by rw [repM_zero, Multiset.add_zero])
            (by rw [hΩ, repM_zero, Multiset.add_zero]), ?_⟩
          rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_andR]
          exact ⟨hla.1.allNonAnalyticLt, hla.2.allNonAnalyticLt⟩
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
          have hΔ' := multiset_cons_eq_add_replicate_of_pos (Nat.succ_pos k') hΩ
          simp only [Nat.succ_sub_one] at hΔ'
          have hnoA : ¬ (Formula.and A B).IsSubformula A :=
            not_isSubformula_of_size_lt (by simp only [Formula.size_and]; omega)
          obtain ⟨q, hq⟩ := ih₁ hla.1 (by rw [hΔ', Multiset.cons_add]) (fun _ ↦ by
            rcases hno (Nat.succ_pos k') with ⟨hnoΓ, hnoU⟩
            exact ⟨hnoΓ, fun F hF ↦ by
              rcases Multiset.mem_cons.mp hF with rfl | hF'
              · exact hnoA
              · exact hnoU F hF'⟩)
          have hL : Γ' + repM k' 0 = Γ' + repM (k' + 1) 0 := by simp only [repM_zero_right]
          have hR : (A ::ₘ U) + repM k' {A} = U + repM (k' + 1) {A} := by
            rw [repM_succ, Multiset.cons_add, ← Multiset.singleton_add A,
              Multiset.add_comm {A} (U + repM k' {A}), Multiset.add_assoc]
          refine ⟨q.cast hL hR, ?_⟩
          rw [Proof.allNonAnalyticLt_cast]; exact hq
      | andRight =>
        by_cases hk : k = 0
        · subst hk
          simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
          refine ⟨(Proof.andR d₁ d₂).cast (by rw [repM_zero, Multiset.add_zero])
            (by rw [hΩ, repM_zero, Multiset.add_zero]), ?_⟩
          rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_andR]
          exact ⟨hla.1.allNonAnalyticLt, hla.2.allNonAnalyticLt⟩
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
          have hΔ' := multiset_cons_eq_add_replicate_of_pos (Nat.succ_pos k') hΩ
          simp only [Nat.succ_sub_one] at hΔ'
          have hnoB : ¬ (Formula.and A B).IsSubformula B :=
            not_isSubformula_of_size_lt (by simp only [Formula.size_and]; omega)
          obtain ⟨q, hq⟩ := ih₂ hla.2 (by rw [hΔ', Multiset.cons_add]) (fun _ ↦ by
            rcases hno (Nat.succ_pos k') with ⟨hnoΓ, hnoU⟩
            exact ⟨hnoΓ, fun F hF ↦ by
              rcases Multiset.mem_cons.mp hF with rfl | hF'
              · exact hnoB
              · exact hnoU F hF'⟩)
          have hL : Γ' + repM k' 0 = Γ' + repM (k' + 1) 0 := by simp only [repM_zero_right]
          have hR : (B ::ₘ U) + repM k' {B} = U + repM (k' + 1) {B} := by
            rw [repM_succ, Multiset.cons_add, ← Multiset.singleton_add B,
              Multiset.add_comm {B} (U + repM k' {B}), Multiset.add_assoc]
          refine ⟨q.cast hL hR, ?_⟩
          rw [Proof.allNonAnalyticLt_cast]; exact hq
    · obtain ⟨U₀, rfl, hΔ'⟩ := multiset_cons_eq_add_replicate_of_ne hC hΩ
      obtain ⟨q₁, hq₁⟩ := ih₁ hla.1 (by rw [hΔ', Multiset.cons_add]) (fun hkpos ↦ by
        rcases hno hkpos with ⟨hnoΓ, hnoU⟩
        have hnoAnd := hnoU (.and A B) (Multiset.mem_cons_self _ _)
        exact ⟨hnoΓ, fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact fun h ↦ hnoAnd (.andLeft h)
          · exact hnoU F (Multiset.mem_cons_of_mem hF')⟩)
      obtain ⟨q₂, hq₂⟩ := ih₂ hla.2 (by rw [hΔ', Multiset.cons_add]) (fun hkpos ↦ by
        rcases hno hkpos with ⟨hnoΓ, hnoU⟩
        have hnoAnd := hnoU (.and A B) (Multiset.mem_cons_self _ _)
        exact ⟨hnoΓ, fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact fun h ↦ hnoAnd (.andRight h)
          · exact hnoU F (Multiset.mem_cons_of_mem hF')⟩)
      refine ⟨(Proof.andR
        (q₁.cast rfl (Multiset.cons_add A U₀ (repM k ΨR)))
        (q₂.cast rfl (Multiset.cons_add B U₀ (repM k ΨR)))).cast
        rfl (Multiset.cons_add (.and A B) U₀ (repM k ΨR)).symm, ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_andR,
        Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_cast]
      exact ⟨hq₁, hq₂⟩
  | @orL Γ' Δ' A B d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_orL] at hla
    obtain ⟨q₁, hq₁⟩ := ih₁ hla.1 hΩ (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoΓ, hnoU⟩
      have hnoOr := hnoΓ (.or A B) (Multiset.mem_cons_self _ _)
      exact ⟨fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoOr (.orLeft h)
        · exact hnoΓ F (Multiset.mem_cons_of_mem hF'), hnoU⟩)
    obtain ⟨q₂, hq₂⟩ := ih₂ hla.2 hΩ (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoΓ, hnoU⟩
      have hnoOr := hnoΓ (.or A B) (Multiset.mem_cons_self _ _)
      exact ⟨fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoOr (.orRight h)
        · exact hnoΓ F (Multiset.mem_cons_of_mem hF'), hnoU⟩)
    refine ⟨(Proof.orL
      (q₁.cast (Multiset.cons_add A Γ' (repM k ΨL)) rfl)
      (q₂.cast (Multiset.cons_add B Γ' (repM k ΨL)) rfl)).cast
      (Multiset.cons_add (.or A B) Γ' (repM k ΨL)).symm rfl, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_orL,
      Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_cast]
    exact ⟨hq₁, hq₂⟩
  | @orR Γ' Δ' A B d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_orR] at hla
    by_cases hC : Formula.or A B = C
    · subst hC
      cases hmode with
      | or =>
        by_cases hk : k = 0
        · subst hk
          simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
          refine ⟨(Proof.orR d₀).cast (by rw [repM_zero, Multiset.add_zero])
            (by rw [hΩ, repM_zero, Multiset.add_zero]), ?_⟩
          rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_orR]
          exact hla.allNonAnalyticLt
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
          have hΔ' := multiset_cons_eq_add_replicate_of_pos (Nat.succ_pos k') hΩ
          simp only [Nat.succ_sub_one] at hΔ'
          have hnoA : ¬ (Formula.or A B).IsSubformula A :=
            not_isSubformula_of_size_lt (by simp only [Formula.size_or]; omega)
          have hnoB : ¬ (Formula.or A B).IsSubformula B :=
            not_isSubformula_of_size_lt (by simp only [Formula.size_or]; omega)
          have hprem : A ::ₘ B ::ₘ Δ' = (A ::ₘ B ::ₘ U) + Multiset.replicate k' (.or A B) := by
            rw [hΔ', Multiset.cons_add, Multiset.cons_add]
          obtain ⟨q, hq⟩ := ih₀ hla hprem (fun _ ↦ by
            rcases hno (Nat.succ_pos k') with ⟨hnoΓ, hnoU⟩
            exact ⟨hnoΓ, fun F hF ↦ by
              rcases Multiset.mem_cons.mp hF with rfl | hF'
              · exact hnoA
              · rcases Multiset.mem_cons.mp hF' with rfl | hF''
                · exact hnoB
                · exact hnoU F hF''⟩)
          have hL : Γ' + repM k' 0 = Γ' + repM (k' + 1) 0 := by simp only [repM_zero_right]
          have hR : (A ::ₘ B ::ₘ U) + repM k' (A ::ₘ {B}) = U + repM (k' + 1) (A ::ₘ {B}) := by
            rw [repM_succ, Multiset.cons_add, Multiset.cons_add,
              ← Multiset.singleton_add B, ← Multiset.cons_add A {B} (U + repM k' (A ::ₘ {B})),
              Multiset.add_comm (A ::ₘ {B}) (U + repM k' (A ::ₘ {B})), Multiset.add_assoc]
          refine ⟨q.cast hL hR, ?_⟩
          rw [Proof.allNonAnalyticLt_cast]; exact hq
    · obtain ⟨U₀, rfl, hΔ'⟩ := multiset_cons_eq_add_replicate_of_ne hC hΩ
      have hprem : A ::ₘ B ::ₘ Δ' = (A ::ₘ B ::ₘ U₀) + Multiset.replicate k C := by
        rw [hΔ', Multiset.cons_add, Multiset.cons_add]
      obtain ⟨q, hq⟩ := ih₀ hla hprem (fun hkpos ↦ by
        rcases hno hkpos with ⟨hnoΓ, hnoU⟩
        have hnoOr := hnoU (.or A B) (Multiset.mem_cons_self _ _)
        exact ⟨hnoΓ, fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact fun h ↦ hnoOr (.orLeft h)
          · rcases Multiset.mem_cons.mp hF' with rfl | hF''
            · exact fun h ↦ hnoOr (.orRight h)
            · exact hnoU F (Multiset.mem_cons_of_mem hF'')⟩)
      refine ⟨(Proof.orR (q.cast rfl (by rw [Multiset.cons_add, Multiset.cons_add]))).cast
        rfl (Multiset.cons_add (.or A B) U₀ (repM k ΨR)).symm, ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_orR, Proof.allNonAnalyticLt_cast]
      exact hq
  | @impL Γ' Δ' A B d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_impL] at hla
    obtain ⟨q₁, hq₁⟩ := ih₁ hla.1 (by rw [hΩ, Multiset.cons_add]) (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoΓ, hnoU⟩
      have hnoImp := hnoΓ (.imp A B) (Multiset.mem_cons_self _ _)
      exact ⟨fun F hF ↦ hnoΓ F (Multiset.mem_cons_of_mem hF), fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoImp (.impLeft h)
        · exact hnoU F hF'⟩)
    obtain ⟨q₂, hq₂⟩ := ih₂ hla.2 hΩ (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoΓ, hnoU⟩
      have hnoImp := hnoΓ (.imp A B) (Multiset.mem_cons_self _ _)
      exact ⟨fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoImp (.impRight h)
        · exact hnoΓ F (Multiset.mem_cons_of_mem hF'), hnoU⟩)
    refine ⟨(Proof.impL
      (q₁.cast rfl (Multiset.cons_add A U (repM k ΨR)))
      (q₂.cast (Multiset.cons_add B Γ' (repM k ΨL)) rfl)).cast
      (Multiset.cons_add (.imp A B) Γ' (repM k ΨL)).symm rfl, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_impL,
      Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_cast]
    exact ⟨hq₁, hq₂⟩
  | @impR Γ' Δ' A B d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_impR] at hla
    by_cases hC : Formula.imp A B = C
    · subst hC
      cases hmode with
      | imp =>
        by_cases hk : k = 0
        · subst hk
          simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
          refine ⟨(Proof.impR d₀).cast (by rw [repM_zero, Multiset.add_zero])
            (by rw [hΩ, repM_zero, Multiset.add_zero]), ?_⟩
          rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_impR]
          exact hla.allNonAnalyticLt
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
          have hΔ' := multiset_cons_eq_add_replicate_of_pos (Nat.succ_pos k') hΩ
          simp only [Nat.succ_sub_one] at hΔ'
          have hnoA : ¬ (Formula.imp A B).IsSubformula A :=
            not_isSubformula_of_size_lt (by simp only [Formula.size_imp]; omega)
          have hnoB : ¬ (Formula.imp A B).IsSubformula B :=
            not_isSubformula_of_size_lt (by simp only [Formula.size_imp]; omega)
          obtain ⟨q, hq⟩ := ih₀ hla (by rw [hΔ', Multiset.cons_add]) (fun _ ↦ by
            rcases hno (Nat.succ_pos k') with ⟨hnoΓ, hnoU⟩
            exact ⟨fun F hF ↦ by
              rcases Multiset.mem_cons.mp hF with rfl | hF'
              · exact hnoA
              · exact hnoΓ F hF', fun F hF ↦ by
              rcases Multiset.mem_cons.mp hF with rfl | hF'
              · exact hnoB
              · exact hnoU F hF'⟩)
          have hL : (A ::ₘ Γ') + repM k' {A} = Γ' + repM (k' + 1) {A} := by
            rw [repM_succ, Multiset.cons_add, ← Multiset.singleton_add A,
              Multiset.add_comm {A} (Γ' + repM k' {A}), Multiset.add_assoc]
          have hR : (B ::ₘ U) + repM k' {B} = U + repM (k' + 1) {B} := by
            rw [repM_succ, Multiset.cons_add, ← Multiset.singleton_add B,
              Multiset.add_comm {B} (U + repM k' {B}), Multiset.add_assoc]
          refine ⟨q.cast hL hR, ?_⟩
          rw [Proof.allNonAnalyticLt_cast]; exact hq
    · obtain ⟨U₀, rfl, hΔ'⟩ := multiset_cons_eq_add_replicate_of_ne hC hΩ
      obtain ⟨q, hq⟩ := ih₀ hla (by rw [hΔ', Multiset.cons_add]) (fun hkpos ↦ by
        rcases hno hkpos with ⟨hnoΓ, hnoU⟩
        have hnoImp := hnoU (.imp A B) (Multiset.mem_cons_self _ _)
        exact ⟨fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact fun h ↦ hnoImp (.impLeft h)
          · exact hnoΓ F hF', fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact fun h ↦ hnoImp (.impRight h)
          · exact hnoU F (Multiset.mem_cons_of_mem hF')⟩)
      refine ⟨(Proof.impR
        (q.cast (Multiset.cons_add A Γ' (repM k ΨL)) (Multiset.cons_add B U₀ (repM k ΨR)))).cast
        rfl (Multiset.cons_add (.imp A B) U₀ (repM k ΨR)).symm, ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_impR, Proof.allNonAnalyticLt_cast]
      exact hq
  | @boxL Γ' Δ' A d₀ ih₀ =>
    rw [Proof.isLocallyAnalytic_boxL] at hla
    obtain ⟨q, hq⟩ := ih₀ hla hΩ (fun hkpos ↦ by
      rcases hno hkpos with ⟨hnoΓ, hnoU⟩
      have hnoBox := hnoΓ (.box A) (Multiset.mem_cons_self _ _)
      exact ⟨fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnoBox (.box h)
        · exact hnoΓ F (Multiset.mem_cons_of_mem hF'), hnoU⟩)
    refine ⟨(Proof.boxL (q.cast (Multiset.cons_add A Γ' (repM k ΨL)) rfl)).cast
      (Multiset.cons_add (.box A) Γ' (repM k ΨL)).symm rfl, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_boxL, Proof.allNonAnalyticLt_cast]
    exact hq
  | @boxR Γ₀ Θ₀ A d₀ _ =>
    rw [Proof.isLocallyAnalytic_boxR] at hla
    by_cases hk : k = 0
    · subst hk
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      refine ⟨(Proof.boxR d₀).cast (by rw [repM_zero, Multiset.add_zero])
        (by rw [hΩ, repM_zero, Multiset.add_zero]), ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_boxR]
      exact hla.allNonAnalyticLt
    · have hmem : C ∈ Formula.box A ::ₘ Θ₀.map Formula.box := by
        rw [hΩ]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hk, rfl⟩))
      rcases Multiset.mem_cons.mp hmem with rfl | hmem'
      · cases hmode
      · obtain ⟨B, _, rfl⟩ := Multiset.mem_map.mp hmem'
        cases hmode


end S5

end Papers.arxiv_2203_01600
