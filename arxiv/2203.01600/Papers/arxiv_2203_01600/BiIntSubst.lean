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

public import Papers.arxiv_2203_01600.BiIntBasic

import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Replicate
import Mathlib.Tactic.Ring

/-!
# Predecessor Substitution, Irredundance, Reductivity & Tameness for `BiInt`

This module formalizes the core proof-transformation engines used in Section 3.1 (`Sec:main`)
of Ciabattoni, Lang, and Ramanayake (`arXiv:2203.01600`):

* `BiInt.repeatMultiset`: `k`-fold multiset addition `Ψ + ... + Ψ` representing substitution of
  `k` predecessors by a multiset `Ψ`.
* `BiInt.elim_nonanalytic_lt`: lifts single cut-restriction below size `n` to arbitrary proofs
  whose non-analytic cuts all have cut-formula size `< n`.
* `BiInt.substAnt`: generic antecedent predecessor substitution `δ₂[Ψ]` embodying irredundance,
  pre-soundness, and reductivity for `⊤`, `∧`, and `⊃`.
* `BiInt.invertAndRightAux`: succedent predecessor substitution `δ₁[A]` / `δ₁[B]` for `∧`.
* `BiInt.analyzeImpLeft`: combined predecessor analysis for `δ₁` when `C = A ⊃ B`, establishing
  irredundance, tameness of critical antecedents, local analyticity of critical subderivations,
  and Step 2 predecessor substitution `δ₁[Ψ]`.
-/

public section

namespace Papers.arxiv_2203_01600

universe u

namespace BiInt

variable {α : Type u}

/-- `repeatMultiset k M` is the `k`-fold multiset sum `M + ... + M`. -/
def repeatMultiset {β : Type u} : ℕ → Multiset β → Multiset β
  | 0, _ => 0
  | k + 1, M => M + repeatMultiset k M

@[simp]
theorem repeatMultiset_zero {β : Type u} (M : Multiset β) :
    repeatMultiset 0 M = 0 := by rfl

@[simp]
theorem repeatMultiset_succ {β : Type u} (k : ℕ) (M : Multiset β) :
    repeatMultiset (k + 1) M = M + repeatMultiset k M := by rfl

/-- Repeating a multiset once yields the multiset itself. -/
theorem repeatMultiset_one {β : Type u} (M : Multiset β) :
    repeatMultiset 1 M = M := by
  rw [repeatMultiset_succ, repeatMultiset_zero, Multiset.add_zero]

/-- Adding `repeatMultiset 0 Ψ` on the right is the identity. -/
theorem add_repeatMultiset_zero {β : Type u} (U Ψ : Multiset β) :
    U + repeatMultiset 0 Ψ = U := by
  rw [repeatMultiset_zero, Multiset.add_zero]

/-- Multiplicity of an element in `repeatMultiset k M`. -/
theorem count_repeatMultiset {β : Type u} [DecidableEq β] (k : ℕ) (M : Multiset β) (x : β) :
    (repeatMultiset k M).count x = k * M.count x := by
  induction k with
  | zero => simp only [repeatMultiset_zero, Multiset.count_zero, Nat.zero_mul]
  | succ k ih =>
    rw [repeatMultiset_succ, Multiset.count_add, ih, Nat.succ_mul]
    omega

/-- `repeatMultiset` is additive in the repetition count. -/
theorem repeatMultiset_add {β : Type u} (k₁ k₂ : ℕ) (M : Multiset β) :
    repeatMultiset (k₁ + k₂) M = repeatMultiset k₁ M + repeatMultiset k₂ M := by
  classical
  ext x
  simp only [Multiset.count_add, count_repeatMultiset]
  ring

/-- Because every formula has size `≥ 1`, `AllNonAnalyticLt 1` coincides with local analyticity. -/
theorem allNonAnalyticLt_one_iff {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) :
    d.AllNonAnalyticLt 1 ↔ d.IsLocallyAnalytic := by
  induction d with
  | init _ | topR | botL =>
    simp only [Proof.allNonAnalyticLt_init, Proof.allNonAnalyticLt_topR,
      Proof.allNonAnalyticLt_botL, Proof.isLocallyAnalytic_init,
      Proof.isLocallyAnalytic_topR, Proof.isLocallyAnalytic_botL]
  | cut A _ _ ih₁ ih₂ =>
    rw [Proof.allNonAnalyticLt_cut_iff, Proof.isLocallyAnalytic_cut_iff, ih₁, ih₂]
    have hpos := A.size_pos
    constructor
    · rintro ⟨hA | hlt, h₁, h₂⟩
      · exact ⟨hA, h₁, h₂⟩
      · omega
    · rintro ⟨hA, h₁, h₂⟩
      exact ⟨Or.inl hA, h₁, h₂⟩
  | w _ _ _ ih | contr _ ih | andL _ ih | orR _ ih | impR _ ih | coimpL _ ih =>
    simpa only [Proof.allNonAnalyticLt_w, Proof.isLocallyAnalytic_w,
      Proof.allNonAnalyticLt_contr, Proof.isLocallyAnalytic_contr,
      Proof.allNonAnalyticLt_andL, Proof.isLocallyAnalytic_andL,
      Proof.allNonAnalyticLt_orR, Proof.isLocallyAnalytic_orR,
      Proof.allNonAnalyticLt_impR, Proof.isLocallyAnalytic_impR,
      Proof.allNonAnalyticLt_coimpL, Proof.isLocallyAnalytic_coimpL] using ih
  | andR _ _ ih₁ ih₂ =>
    rw [Proof.allNonAnalyticLt_andR, Proof.isLocallyAnalytic_andR, ih₁, ih₂]
  | orL _ _ ih₁ ih₂ =>
    rw [Proof.allNonAnalyticLt_orL, Proof.isLocallyAnalytic_orL, ih₁, ih₂]
  | impL _ _ ih₁ ih₂ =>
    rw [Proof.allNonAnalyticLt_impL, Proof.isLocallyAnalytic_impL, ih₁, ih₂]
  | coimpR _ _ ih₁ ih₂ =>
    rw [Proof.allNonAnalyticLt_coimpR, Proof.isLocallyAnalytic_coimpR, ih₁, ih₂]

/-- Assuming single non-analytic cut elimination for all cut-formulas of size `< n`,
every proof satisfying `AllNonAnalyticLt n` can be turned into a locally analytic proof. -/
theorem elim_nonanalytic_lt {n : ℕ}
    (ih_cut : ∀ {Γ Δ : Multiset (Formula α)} {C : Formula α}
      (d₁ : Proof Γ (C ::ₘ Δ)) (d₂ : Proof (C ::ₘ Γ) Δ),
      C.size < n → d₁.IsLocallyAnalytic → d₂.IsLocallyAnalytic →
      ∃ d' : Proof Γ Δ, d'.IsLocallyAnalytic)
    {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) (hd : d.AllNonAnalyticLt n) :
    ∃ d' : Proof Γ Δ, d'.IsLocallyAnalytic := by
  induction d with
  | init p => exact ⟨Proof.init p, Proof.isLocallyAnalytic_init p⟩
  | topR => exact ⟨Proof.topR, Proof.isLocallyAnalytic_topR⟩
  | botL => exact ⟨Proof.botL, Proof.isLocallyAnalytic_botL⟩
  | cut A _ _ ih₁ ih₂ =>
    rw [Proof.allNonAnalyticLt_cut_iff] at hd
    rcases hd with ⟨hA, hd₁, hd₂⟩
    obtain ⟨d₁', hd₁'⟩ := ih₁ hd₁
    obtain ⟨d₂', hd₂'⟩ := ih₂ hd₂
    rcases hA with hanal | hlt
    · exact ⟨Proof.cut A d₁' d₂',
        Proof.isLocallyAnalytic_cut_iff A d₁' d₂' |>.mpr ⟨hanal, hd₁', hd₂'⟩⟩
    · exact ih_cut d₁' d₂' hlt hd₁' hd₂'
  | w Φ Ψ _ ih =>
    obtain ⟨d', hd'⟩ := ih (Proof.allNonAnalyticLt_w Φ Ψ _ |>.mp hd)
    exact ⟨Proof.w Φ Ψ d', Proof.isLocallyAnalytic_w Φ Ψ d' |>.mpr hd'⟩
  | contr _ ih =>
    obtain ⟨d', hd'⟩ := ih (Proof.allNonAnalyticLt_contr _ |>.mp hd)
    exact ⟨Proof.contr d', Proof.isLocallyAnalytic_contr d' |>.mpr hd'⟩
  | andL _ ih =>
    obtain ⟨d', hd'⟩ := ih (Proof.allNonAnalyticLt_andL _ |>.mp hd)
    exact ⟨Proof.andL d', Proof.isLocallyAnalytic_andL d' |>.mpr hd'⟩
  | andR _ _ ih₁ ih₂ =>
    rw [Proof.allNonAnalyticLt_andR] at hd
    obtain ⟨d₁', hd₁'⟩ := ih₁ hd.1
    obtain ⟨d₂', hd₂'⟩ := ih₂ hd.2
    exact ⟨Proof.andR d₁' d₂', (Proof.isLocallyAnalytic_andR d₁' d₂').mpr ⟨hd₁', hd₂'⟩⟩
  | orL _ _ ih₁ ih₂ =>
    rw [Proof.allNonAnalyticLt_orL] at hd
    obtain ⟨d₁', hd₁'⟩ := ih₁ hd.1
    obtain ⟨d₂', hd₂'⟩ := ih₂ hd.2
    exact ⟨Proof.orL d₁' d₂', (Proof.isLocallyAnalytic_orL d₁' d₂').mpr ⟨hd₁', hd₂'⟩⟩
  | orR _ ih =>
    obtain ⟨d', hd'⟩ := ih (Proof.allNonAnalyticLt_orR _ |>.mp hd)
    exact ⟨Proof.orR d', Proof.isLocallyAnalytic_orR d' |>.mpr hd'⟩
  | impL _ _ ih₁ ih₂ =>
    rw [Proof.allNonAnalyticLt_impL] at hd
    obtain ⟨d₁', hd₁'⟩ := ih₁ hd.1
    obtain ⟨d₂', hd₂'⟩ := ih₂ hd.2
    exact ⟨Proof.impL d₁' d₂', (Proof.isLocallyAnalytic_impL d₁' d₂').mpr ⟨hd₁', hd₂'⟩⟩
  | impR _ ih =>
    obtain ⟨d', hd'⟩ := ih (Proof.allNonAnalyticLt_impR _ |>.mp hd)
    exact ⟨Proof.impR d', Proof.isLocallyAnalytic_impR d' |>.mpr hd'⟩
  | coimpL _ ih =>
    obtain ⟨d', hd'⟩ := ih (Proof.allNonAnalyticLt_coimpL _ |>.mp hd)
    exact ⟨Proof.coimpL d', Proof.isLocallyAnalytic_coimpL d' |>.mpr hd'⟩
  | coimpR _ _ ih₁ ih₂ =>
    rw [Proof.allNonAnalyticLt_coimpR] at hd
    obtain ⟨d₁', hd₁'⟩ := ih₁ hd.1
    obtain ⟨d₂', hd₂'⟩ := ih₂ hd.2
    exact ⟨Proof.coimpR d₁' d₂', (Proof.isLocallyAnalytic_coimpR d₁' d₂').mpr ⟨hd₁', hd₂'⟩⟩

private theorem reductivity_ant {C E : Formula α} {U Δ Ψ : Multiset (Formula α)} {k : ℕ}
    (hne : E ≠ C) (hanal : IsAnalyticCut E (U + Multiset.replicate k C) Δ) :
    IsAnalyticCut E (U + repeatMultiset k Ψ) Δ ∨ E.size < C.size := by
  rw [isAnalyticCut_iff, Sequent.hasSubformula_iff] at hanal ⊢
  rcases hanal with ⟨B, hB, hEB⟩ | ⟨B, hB, hEB⟩
  · rcases Multiset.mem_add.mp hB with hBU | hBrep
    · exact Or.inl (Or.inl ⟨B, Multiset.mem_add.mpr (Or.inl hBU), hEB⟩)
    · have hBC : B = C := Multiset.eq_of_mem_replicate hBrep
      subst hBC
      exact Or.inr (Formula.IsProperSubformula.size_lt
        (Formula.isProperSubformula_iff.mpr ⟨hEB, hne⟩))
  · exact Or.inl (Or.inr ⟨B, hB, hEB⟩)

private theorem reductivity_suc {C E : Formula α} {Γ U Ψ : Multiset (Formula α)} {k : ℕ}
    (hne : E ≠ C) (hanal : IsAnalyticCut E Γ (U + Multiset.replicate k C)) :
    IsAnalyticCut E Γ (U + repeatMultiset k Ψ) ∨ E.size < C.size := by
  rw [isAnalyticCut_iff, Sequent.hasSubformula_iff] at hanal ⊢
  rcases hanal with ⟨B, hB, hEB⟩ | ⟨B, hB, hEB⟩
  · exact Or.inl (Or.inl ⟨B, hB, hEB⟩)
  · rcases Multiset.mem_add.mp hB with hBU | hBrep
    · exact Or.inl (Or.inr ⟨B, Multiset.mem_add.mpr (Or.inl hBU), hEB⟩)
    · have hBC : B = C := Multiset.eq_of_mem_replicate hBrep
      subst hBC
      exact Or.inr (Formula.IsProperSubformula.size_lt
        (Formula.isProperSubformula_iff.mpr ⟨hEB, hne⟩))

private theorem repeat_contr_ant {β : Type u} (U Ψ : Multiset β) (k : ℕ) :
    U + repeatMultiset (k + 2) Ψ = (U + repeatMultiset k Ψ) + Ψ + Ψ := by
  classical
  ext x; simp only [Multiset.count_add, count_repeatMultiset]; ring

private theorem repeat_contr_ant_concl {β : Type u} (U Ψ : Multiset β) (k : ℕ) :
    (U + repeatMultiset k Ψ) + Ψ = U + repeatMultiset (k + 1) Ψ := by
  classical
  ext x; simp only [Multiset.count_add, count_repeatMultiset]; ring

private theorem repeat_contr_suc {β : Type u} (U Ψ : Multiset β) (k : ℕ) :
    U + repeatMultiset (k + 2) Ψ = Ψ + Ψ + (U + repeatMultiset k Ψ) := by
  classical
  ext x; simp only [Multiset.count_add, count_repeatMultiset]; ring

private theorem repeat_contr_suc_concl {β : Type u} (U Ψ : Multiset β) (k : ℕ) :
    Ψ + (U + repeatMultiset k Ψ) = U + repeatMultiset (k + 1) Ψ := by
  classical
  ext x; simp only [Multiset.count_add, count_repeatMultiset]; ring

private theorem repeat_riesz_add {β : Type u} (U₁ U₂ Ψ : Multiset β) (k₁ k₂ : ℕ) :
    (U₁ + repeatMultiset k₁ Ψ) + (U₂ + repeatMultiset k₂ Ψ) =
      (U₁ + U₂) + repeatMultiset (k₁ + k₂) Ψ := by
  classical
  ext x; simp only [Multiset.count_add, count_repeatMultiset]; ring

private theorem repeat_riesz_contr_left {β : Type u} (U₁ U₂ Ψ : Multiset β) (k₁ k₂ : ℕ) :
    (U₁ + U₂ + U₂) + repeatMultiset (k₁ + k₂ + k₂) Ψ =
      (U₁ + repeatMultiset k₁ Ψ) + (U₂ + repeatMultiset k₂ Ψ) + (U₂ + repeatMultiset k₂ Ψ) := by
  classical
  ext x; simp only [Multiset.count_add, count_repeatMultiset]; ring

private theorem repeat_riesz_contr_right {β : Type u} (U₁ U₂ Ψ : Multiset β) (k₁ k₂ : ℕ) :
    (U₁ + U₁ + U₂) + repeatMultiset (k₁ + k₁ + k₂) Ψ =
      (U₁ + repeatMultiset k₁ Ψ) + (U₁ + repeatMultiset k₁ Ψ) + (U₂ + repeatMultiset k₂ Ψ) := by
  classical
  ext x; simp only [Multiset.count_add, count_repeatMultiset]; ring

private theorem replicate_riesz_contr_left {β : Type u} (U₁ U₂ : Multiset β) (k₁ k₂ : ℕ) (c : β) :
    (U₁ + Multiset.replicate k₁ c) + (U₂ + Multiset.replicate k₂ c) +
        (U₂ + Multiset.replicate k₂ c) =
      (U₁ + U₂ + U₂) + Multiset.replicate (k₁ + k₂ + k₂) c := by
  classical
  ext x; simp only [Multiset.count_add, Multiset.count_replicate]
  split_ifs <;> ring

private theorem replicate_riesz_contr_right {β : Type u} (U₁ U₂ : Multiset β) (k₁ k₂ : ℕ)
    (c : β) :
    (U₁ + Multiset.replicate k₁ c) + (U₁ + Multiset.replicate k₁ c) +
        (U₂ + Multiset.replicate k₂ c) =
      (U₁ + U₁ + U₂) + Multiset.replicate (k₁ + k₁ + k₂) c := by
  classical
  ext x; simp only [Multiset.count_add, Multiset.count_replicate]
  split_ifs <;> ring

/-- Generic antecedent predecessor substitution `δ₂[Ψ]` embodying irredundance, pre-soundness,
and reductivity for `C ∈ {⊤, A ∧ B, A ⊃ B}` (Section 3.1). -/
theorem substAnt {C : Formula α} {Ψ : Multiset (Formula α)}
    {extraCut : Formula α → Prop}
    (hC_atom : ∀ p, C ≠ .atom p) (hC_bot : C ≠ .bot)
    (hC_or : ∀ A B, C ≠ .or A B) (hC_coimp : ∀ A B, C ≠ .coimp A B)
    (hAndL : ∀ {A B : Formula α} {U Δ : Multiset (Formula α)} {k : ℕ}
      (p : Proof (A ::ₘ B ::ₘ U + repeatMultiset k Ψ) Δ),
      C = .and A B → p.AllNonAnalyticLt C.size →
      ∃ q : Proof (U + repeatMultiset (k + 1) Ψ) Δ,
        q.AllNonAnalyticLt C.size ∧
        ∀ F ∈ q.cutFormulas, F ∈ p.cutFormulas ∨ extraCut F)
    (hImpL : ∀ {A B : Formula α} {U Δ : Multiset (Formula α)} {k : ℕ}
      (p₁ : Proof (U + repeatMultiset k Ψ) (A ::ₘ Δ))
      (p₂ : Proof (B ::ₘ U + repeatMultiset k Ψ) Δ),
      C = .imp A B → p₁.AllNonAnalyticLt C.size → p₂.AllNonAnalyticLt C.size →
      ∃ q : Proof (U + repeatMultiset (k + 1) Ψ) Δ,
        q.AllNonAnalyticLt C.size ∧
        ∀ F ∈ q.cutFormulas, F ∈ p₁.cutFormulas ∨ F ∈ p₂.cutFormulas ∨ extraCut F)
    {Λ Δ : Multiset (Formula α)} (d : Proof Λ Δ) (hla : d.IsLocallyAnalytic)
    {U : Multiset (Formula α)} {k : ℕ} (hΛ : Λ = U + Multiset.replicate k C) :
    ∃ q : Proof (U + repeatMultiset k Ψ) Δ,
      q.AllNonAnalyticLt C.size ∧
      ∀ F ∈ q.cutFormulas, F ∈ d.cutFormulas ∨ extraCut F := by
  classical
  induction d generalizing U k with
  | init p =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      subst hΛ
      refine ⟨(Proof.init p).cast (add_repeatMultiset_zero _ Ψ).symm rfl, ?_, ?_⟩
      · rw [Proof.allNonAnalyticLt_cast]; exact Proof.allNonAnalyticLt_init _ _
      · intro F hF; rw [Proof.cutFormulas_cast] at hF; exact Or.inl hF
    | succ k' =>
      have ⟨heq, _, _⟩ := multiset_singleton_eq_add_replicate_of_pos (Nat.succ_pos k') hΛ
      exact (hC_atom p heq.symm).elim
  | topR =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      have hU : U = 0 := hΛ.symm
      subst hU
      refine ⟨Proof.topR.cast (add_repeatMultiset_zero 0 Ψ).symm rfl, ?_, ?_⟩
      · rw [Proof.allNonAnalyticLt_cast]; exact Proof.allNonAnalyticLt_topR _
      · intro F hF; rw [Proof.cutFormulas_cast] at hF; exact Or.inl hF
    | succ k' =>
      have hmem : C ∈ (0 : Multiset (Formula α)) := by
        rw [hΛ]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
      exact (Multiset.notMem_zero C hmem).elim
  | botL =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      subst hΛ
      refine ⟨Proof.botL.cast (add_repeatMultiset_zero _ Ψ).symm rfl, ?_, ?_⟩
      · rw [Proof.allNonAnalyticLt_cast]; exact Proof.allNonAnalyticLt_botL _
      · intro F hF; rw [Proof.cutFormulas_cast] at hF; exact Or.inl hF
    | succ k' =>
      have ⟨heq, _, _⟩ := multiset_singleton_eq_add_replicate_of_pos (Nat.succ_pos k') hΛ
      exact (hC_bot heq.symm).elim
  | @cut Γ' Δ' E d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_cut_iff] at hla
    rcases hla with ⟨hanal, hla₁, hla₂⟩
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      subst hΛ
      refine ⟨(Proof.cut E d₁ d₂).cast (add_repeatMultiset_zero _ Ψ).symm rfl, ?_, ?_⟩
      · rw [Proof.allNonAnalyticLt_cast]
        exact ((Proof.isLocallyAnalytic_cut_iff E d₁ d₂).mpr ⟨hanal, hla₁, hla₂⟩).allNonAnalyticLt
      · intro F hF; rw [Proof.cutFormulas_cast] at hF; exact Or.inl hF
    | succ k' =>
      by_cases hEC : E = C
      · subst E
        have hprem : C ::ₘ Γ' = U + Multiset.replicate (k' + 2) C := by
          rw [hΛ, ← Multiset.add_cons, ← Multiset.replicate_succ]
        obtain ⟨q, hq_lt, hq_cuts⟩ := ih₂ hla₂ hprem
        refine ⟨(Proof.contr (Γ := U + repeatMultiset k' Ψ) (Φ := Ψ) (Δ := 0) (Ψ := Δ')
          (q.cast (repeat_contr_ant U Ψ k')
            (show Δ' = 0 + 0 + Δ' by simp only [Multiset.zero_add]))).cast
          (repeat_contr_ant_concl U Ψ k') (Multiset.zero_add _), ?_, ?_⟩
        · rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_contr,
            Proof.allNonAnalyticLt_cast]
          exact hq_lt
        · intro F hF
          rw [Proof.cutFormulas_cast, Proof.cutFormulas_contr, Proof.cutFormulas_cast] at hF
          rcases hq_cuts F hF with hF₂ | hFex
          · exact Or.inl (by
              rw [Proof.cutFormulas_cut]
              exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hF₂)))
          · exact Or.inr hFex
      · obtain ⟨q₁, hq₁_lt, hq₁_cuts⟩ := ih₁ hla₁ hΛ
        have hprem₂ : E ::ₘ Γ' = (E ::ₘ U) + Multiset.replicate (k' + 1) C := by
          rw [hΛ, Multiset.cons_add]
        obtain ⟨q₂, hq₂_lt, hq₂_cuts⟩ := ih₂ hla₂ hprem₂
        have hE_red : IsAnalyticCut E (U + repeatMultiset (k' + 1) Ψ) Δ' ∨ E.size < C.size :=
          reductivity_ant hEC (hΛ ▸ hanal)
        refine ⟨Proof.cut E q₁ (q₂.cast (Multiset.cons_add E U _) rfl), ?_, ?_⟩
        · rw [Proof.allNonAnalyticLt_cut_iff]
          exact ⟨hE_red, hq₁_lt, by rw [Proof.allNonAnalyticLt_cast]; exact hq₂_lt⟩
        · intro F hF
          rw [Proof.cutFormulas_cut] at hF
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact Or.inl (by rw [Proof.cutFormulas_cut]; exact Multiset.mem_cons_self _ _)
          · rw [Proof.cutFormulas_cast] at hF'
            rcases Multiset.mem_add.mp hF' with hF₁ | hF₂
            · rcases hq₁_cuts F hF₁ with h1 | hex
              · exact Or.inl (by
                  rw [Proof.cutFormulas_cut]
                  exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h1)))
              · exact Or.inr hex
            · rcases hq₂_cuts F hF₂ with h2 | hex
              · exact Or.inl (by
                  rw [Proof.cutFormulas_cut]
                  exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h2)))
              · exact Or.inr hex
  | @w Γ' Δ' Φ₁ Ψ₁ d' ih =>
    rw [Proof.isLocallyAnalytic_w] at hla
    obtain ⟨U₁, U₂, k₁, k₂, hΓ', hΦ₁, hU, hk⟩ := multiset_riesz_replicate hΛ
    obtain ⟨q, hq_lt, hq_cuts⟩ := ih hla hΓ'
    have hcast : (U₁ + repeatMultiset k₁ Ψ) + (U₂ + repeatMultiset k₂ Ψ) =
        U + repeatMultiset k Ψ := by
      rw [hU, hk]; exact repeat_riesz_add U₁ U₂ Ψ k₁ k₂
    refine ⟨(Proof.w (U₂ + repeatMultiset k₂ Ψ) Ψ₁ q).cast hcast rfl, ?_, ?_⟩
    · rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_w]; exact hq_lt
    · intro F hF
      rw [Proof.cutFormulas_cast, Proof.cutFormulas_w] at hF
      simpa only [Proof.cutFormulas_w] using hq_cuts F hF
  | @contr Γ₁ Φ₁ Δ₁ Ψ₁ d' ih =>
    rw [Proof.isLocallyAnalytic_contr] at hla
    obtain ⟨U₁, U₂, k₁, k₂, hΓ₁, hΦ₁, hU, hk⟩ := multiset_riesz_replicate hΛ
    have hprem : Γ₁ + Φ₁ + Φ₁ =
        (U₁ + U₂ + U₂) + Multiset.replicate (k₁ + k₂ + k₂) C := by
      rw [hΓ₁, hΦ₁]; exact replicate_riesz_contr_left U₁ U₂ k₁ k₂ C
    obtain ⟨q, hq_lt, hq_cuts⟩ := ih hla hprem
    have hcast₂ : (U₁ + repeatMultiset k₁ Ψ) + (U₂ + repeatMultiset k₂ Ψ) =
        U + repeatMultiset k Ψ := by
      rw [hU, hk]; exact repeat_riesz_add U₁ U₂ Ψ k₁ k₂
    refine ⟨(Proof.contr (q.cast (repeat_riesz_contr_left U₁ U₂ Ψ k₁ k₂) rfl)).cast hcast₂ rfl,
      ?_, ?_⟩
    · rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_contr, Proof.allNonAnalyticLt_cast]
      exact hq_lt
    · intro F hF
      rw [Proof.cutFormulas_cast, Proof.cutFormulas_contr, Proof.cutFormulas_cast] at hF
      simpa only [Proof.cutFormulas_contr] using hq_cuts F hF
  | @andL Γ' Δ' A B d' ih =>
    rw [Proof.isLocallyAnalytic_andL] at hla
    by_cases hAB : Formula.and A B = C
    · cases k with
      | zero =>
        simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
        subst hΛ
        refine ⟨(Proof.andL d').cast (add_repeatMultiset_zero _ Ψ).symm rfl, ?_, ?_⟩
        · rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_andL]; exact hla.allNonAnalyticLt
        · intro F hF; rw [Proof.cutFormulas_cast] at hF; exact Or.inl hF
      | succ k' =>
        have hΓ' : Γ' = U + Multiset.replicate k' C :=
          multiset_cons_eq_add_replicate_of_pos (Nat.succ_pos k') (hAB ▸ hΛ)
        have hprem : A ::ₘ B ::ₘ Γ' = (A ::ₘ B ::ₘ U) + Multiset.replicate k' C := by
          rw [hΓ', Multiset.cons_add, Multiset.cons_add]
        obtain ⟨p, hp_lt, hp_cuts⟩ := ih hla hprem
        obtain ⟨q, hq_lt, hq_cuts⟩ := hAndL p hAB.symm hp_lt
        refine ⟨q, hq_lt, ?_⟩
        intro F hF
        rcases hq_cuts F hF with hFp | hFex
        · simpa only [Proof.cutFormulas_andL] using hp_cuts F hFp
        · exact Or.inr hFex
    · obtain ⟨U', hU, hΓ'⟩ := multiset_cons_eq_add_replicate_of_ne hAB hΛ
      have hprem : A ::ₘ B ::ₘ Γ' = (A ::ₘ B ::ₘ U') + Multiset.replicate k C := by
        rw [hΓ', Multiset.cons_add, Multiset.cons_add]
      obtain ⟨q, hq_lt, hq_cuts⟩ := ih hla hprem
      have hcast : Formula.and A B ::ₘ (U' + repeatMultiset k Ψ) = U + repeatMultiset k Ψ := by
        rw [hU, Multiset.cons_add]
      refine ⟨(Proof.andL (q.cast (by rw [Multiset.cons_add, Multiset.cons_add]) rfl)).cast
        hcast rfl, ?_, ?_⟩
      · rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_andL, Proof.allNonAnalyticLt_cast]
        exact hq_lt
      · intro F hF
        rw [Proof.cutFormulas_cast, Proof.cutFormulas_andL, Proof.cutFormulas_cast] at hF
        simpa only [Proof.cutFormulas_andL] using hq_cuts F hF
  | @andR Γ' Δ' A B d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_andR] at hla
    obtain ⟨q₁, hq₁_lt, hq₁_cuts⟩ := ih₁ hla.1 hΛ
    obtain ⟨q₂, hq₂_lt, hq₂_cuts⟩ := ih₂ hla.2 hΛ
    refine ⟨Proof.andR q₁ q₂, (Proof.allNonAnalyticLt_andR q₁ q₂).mpr ⟨hq₁_lt, hq₂_lt⟩, ?_⟩
    intro F hF
    rw [Proof.cutFormulas_andR] at hF ⊢
    rcases Multiset.mem_add.mp hF with h1 | h2
    · rcases hq₁_cuts F h1 with hd1 | hex
      · exact Or.inl (Multiset.mem_add.mpr (Or.inl hd1))
      · exact Or.inr hex
    · rcases hq₂_cuts F h2 with hd2 | hex
      · exact Or.inl (Multiset.mem_add.mpr (Or.inr hd2))
      · exact Or.inr hex
  | @orL Γ' Δ' A B d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_orL] at hla
    have hAB : Formula.or A B ≠ C := fun h ↦ hC_or A B h.symm
    obtain ⟨U', hU, hΓ'⟩ := multiset_cons_eq_add_replicate_of_ne hAB hΛ
    obtain ⟨q₁, hq₁_lt, hq₁_cuts⟩ := ih₁ hla.1 (by rw [hΓ', Multiset.cons_add])
    obtain ⟨q₂, hq₂_lt, hq₂_cuts⟩ := ih₂ hla.2 (by rw [hΓ', Multiset.cons_add])
    have hcast : Formula.or A B ::ₘ (U' + repeatMultiset k Ψ) = U + repeatMultiset k Ψ := by
      rw [hU, Multiset.cons_add]
    refine ⟨(Proof.orL (q₁.cast (Multiset.cons_add A U' _) rfl)
      (q₂.cast (Multiset.cons_add B U' _) rfl)).cast hcast rfl, ?_, ?_⟩
    · rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_orL,
        Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_cast]
      exact ⟨hq₁_lt, hq₂_lt⟩
    · intro F hF
      rw [Proof.cutFormulas_cast, Proof.cutFormulas_orL, Proof.cutFormulas_cast,
        Proof.cutFormulas_cast] at hF
      rw [Proof.cutFormulas_orL]
      rcases Multiset.mem_add.mp hF with h1 | h2
      · rcases hq₁_cuts F h1 with hd1 | hex
        · exact Or.inl (Multiset.mem_add.mpr (Or.inl hd1))
        · exact Or.inr hex
      · rcases hq₂_cuts F h2 with hd2 | hex
        · exact Or.inl (Multiset.mem_add.mpr (Or.inr hd2))
        · exact Or.inr hex
  | @orR Γ' Δ' A B d' ih =>
    rw [Proof.isLocallyAnalytic_orR] at hla
    obtain ⟨q, hq_lt, hq_cuts⟩ := ih hla hΛ
    refine ⟨Proof.orR q, (Proof.allNonAnalyticLt_orR q).mpr hq_lt, ?_⟩
    intro F hF
    rw [Proof.cutFormulas_orR] at hF ⊢
    exact hq_cuts F hF
  | @impL Γ' Δ' A B d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_impL] at hla
    by_cases hAB : Formula.imp A B = C
    · cases k with
      | zero =>
        simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
        subst hΛ
        refine ⟨(Proof.impL d₁ d₂).cast (add_repeatMultiset_zero _ Ψ).symm rfl, ?_, ?_⟩
        · rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_impL]
          exact ⟨hla.1.allNonAnalyticLt, hla.2.allNonAnalyticLt⟩
        · intro F hF; rw [Proof.cutFormulas_cast] at hF; exact Or.inl hF
      | succ k' =>
        have hΓ' : Γ' = U + Multiset.replicate k' C :=
          multiset_cons_eq_add_replicate_of_pos (Nat.succ_pos k') (hAB ▸ hΛ)
        obtain ⟨p₁, hp₁_lt, hp₁_cuts⟩ := ih₁ hla.1 hΓ'
        obtain ⟨p₂, hp₂_lt, hp₂_cuts⟩ := ih₂ hla.2 (by rw [hΓ', Multiset.cons_add])
        obtain ⟨q, hq_lt, hq_cuts⟩ := hImpL p₁ p₂ hAB.symm hp₁_lt hp₂_lt
        refine ⟨q, hq_lt, ?_⟩
        intro F hF
        rw [Proof.cutFormulas_impL]
        rcases hq_cuts F hF with h1 | h2 | hex
        · rcases hp₁_cuts F h1 with hd1 | hex1
          · exact Or.inl (Multiset.mem_add.mpr (Or.inl hd1))
          · exact Or.inr hex1
        · rcases hp₂_cuts F h2 with hd2 | hex2
          · exact Or.inl (Multiset.mem_add.mpr (Or.inr hd2))
          · exact Or.inr hex2
        · exact Or.inr hex
    · obtain ⟨U', hU, hΓ'⟩ := multiset_cons_eq_add_replicate_of_ne hAB hΛ
      obtain ⟨q₁, hq₁_lt, hq₁_cuts⟩ := ih₁ hla.1 hΓ'
      obtain ⟨q₂, hq₂_lt, hq₂_cuts⟩ := ih₂ hla.2 (by rw [hΓ', Multiset.cons_add])
      have hcast : Formula.imp A B ::ₘ (U' + repeatMultiset k Ψ) = U + repeatMultiset k Ψ := by
        rw [hU, Multiset.cons_add]
      refine ⟨(Proof.impL q₁ (q₂.cast (Multiset.cons_add B U' _) rfl)).cast hcast rfl, ?_, ?_⟩
      · rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_impL, Proof.allNonAnalyticLt_cast]
        exact ⟨hq₁_lt, hq₂_lt⟩
      · intro F hF
        rw [Proof.cutFormulas_cast, Proof.cutFormulas_impL, Proof.cutFormulas_cast] at hF
        rw [Proof.cutFormulas_impL]
        rcases Multiset.mem_add.mp hF with h1 | h2
        · rcases hq₁_cuts F h1 with hd1 | hex
          · exact Or.inl (Multiset.mem_add.mpr (Or.inl hd1))
          · exact Or.inr hex
        · rcases hq₂_cuts F h2 with hd2 | hex
          · exact Or.inl (Multiset.mem_add.mpr (Or.inr hd2))
          · exact Or.inr hex
  | @impR Γ' A B d' ih =>
    rw [Proof.isLocallyAnalytic_impR] at hla
    obtain ⟨q, hq_lt, hq_cuts⟩ := ih hla (by rw [hΛ, Multiset.cons_add])
    refine ⟨Proof.impR (q.cast (Multiset.cons_add A U _) rfl), ?_, ?_⟩
    · rw [Proof.allNonAnalyticLt_impR, Proof.allNonAnalyticLt_cast]; exact hq_lt
    · intro F hF
      rw [Proof.cutFormulas_impR, Proof.cutFormulas_cast] at hF
      simpa only [Proof.cutFormulas_impR] using hq_cuts F hF
  | @coimpL Δ' A B d' _ =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      subst hΛ
      refine ⟨(Proof.coimpL d').cast (add_repeatMultiset_zero _ Ψ).symm rfl, ?_, ?_⟩
      · rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_coimpL]
        exact (Proof.isLocallyAnalytic_coimpL d' |>.mp hla).allNonAnalyticLt
      · intro F hF; rw [Proof.cutFormulas_cast] at hF; exact Or.inl hF
    | succ k' =>
      have ⟨heq, _, _⟩ := multiset_singleton_eq_add_replicate_of_pos (Nat.succ_pos k') hΛ
      exact (hC_coimp A B heq.symm).elim
  | @coimpR Γ' Δ' A B d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_coimpR] at hla
    obtain ⟨q₁, hq₁_lt, hq₁_cuts⟩ := ih₁ hla.1 hΛ
    obtain ⟨q₂, hq₂_lt, hq₂_cuts⟩ := ih₂ hla.2 (by rw [hΛ, Multiset.cons_add])
    refine ⟨Proof.coimpR q₁ (q₂.cast (Multiset.cons_add B U _) rfl), ?_, ?_⟩
    · rw [Proof.allNonAnalyticLt_coimpR, Proof.allNonAnalyticLt_cast]
      exact ⟨hq₁_lt, hq₂_lt⟩
    · intro F hF
      rw [Proof.cutFormulas_coimpR, Proof.cutFormulas_cast] at hF
      rw [Proof.cutFormulas_coimpR]
      rcases Multiset.mem_add.mp hF with h1 | h2
      · rcases hq₁_cuts F h1 with hd1 | hex
        · exact Or.inl (Multiset.mem_add.mpr (Or.inl hd1))
        · exact Or.inr hex
      · rcases hq₂_cuts F h2 with hd2 | hex
        · exact Or.inl (Multiset.mem_add.mpr (Or.inr hd2))
        · exact Or.inr hex

/-- Succedent predecessor substitution `δ₁[A]` (`pickLeft = true`) or `δ₁[B]` (`pickLeft = false`)
for `C = A ∧ B`. Introduces zero new cuts and satisfies reductivity. -/
theorem invertAndRightAux (A B : Formula α) (pickLeft : Bool)
    {Γ Ω : Multiset (Formula α)} (d : Proof Γ Ω) (hla : d.IsLocallyAnalytic)
    {U : Multiset (Formula α)} {k : ℕ} (hΩ : Ω = U + Multiset.replicate k (.and A B)) :
    ∃ q : Proof Γ (U + repeatMultiset k {if pickLeft then A else B}),
      q.AllNonAnalyticLt (Formula.and A B).size ∧
      ∀ F ∈ q.cutFormulas, F ∈ d.cutFormulas := by
  classical
  let X : Formula α := if pickLeft then A else B
  let C : Formula α := .and A B
  change ∃ q : Proof Γ (U + repeatMultiset k {X}),
    q.AllNonAnalyticLt C.size ∧ ∀ F ∈ q.cutFormulas, F ∈ d.cutFormulas
  induction d generalizing U k with
  | init p =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      subst hΩ
      refine ⟨(Proof.init p).cast rfl (add_repeatMultiset_zero _ {X}).symm, ?_, ?_⟩
      · rw [Proof.allNonAnalyticLt_cast]; exact Proof.allNonAnalyticLt_init _ _
      · intro F hF; rw [Proof.cutFormulas_cast] at hF; exact hF
    | succ k' =>
      have ⟨heq, _, _⟩ := multiset_singleton_eq_add_replicate_of_pos (Nat.succ_pos k') hΩ
      exact nomatch heq
  | topR =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      subst hΩ
      refine ⟨Proof.topR.cast rfl (add_repeatMultiset_zero _ {X}).symm, ?_, ?_⟩
      · rw [Proof.allNonAnalyticLt_cast]; exact Proof.allNonAnalyticLt_topR _
      · intro F hF; rw [Proof.cutFormulas_cast] at hF; exact hF
    | succ k' =>
      have ⟨heq, _, _⟩ := multiset_singleton_eq_add_replicate_of_pos (Nat.succ_pos k') hΩ
      exact nomatch heq
  | botL =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      have hU : U = 0 := hΩ.symm
      subst hU
      refine ⟨Proof.botL.cast rfl (add_repeatMultiset_zero 0 {X}).symm, ?_, ?_⟩
      · rw [Proof.allNonAnalyticLt_cast]; exact Proof.allNonAnalyticLt_botL _
      · intro F hF; rw [Proof.cutFormulas_cast] at hF; exact hF
    | succ k' =>
      have hmem : C ∈ (0 : Multiset (Formula α)) := by
        rw [hΩ]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
      exact (Multiset.notMem_zero C hmem).elim
  | @cut Γ' Δ' E d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_cut_iff] at hla
    rcases hla with ⟨hanal, hla₁, hla₂⟩
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      subst hΩ
      refine ⟨(Proof.cut E d₁ d₂).cast rfl (add_repeatMultiset_zero _ {X}).symm, ?_, ?_⟩
      · rw [Proof.allNonAnalyticLt_cast]
        exact ((Proof.isLocallyAnalytic_cut_iff E d₁ d₂).mpr ⟨hanal, hla₁, hla₂⟩).allNonAnalyticLt
      · intro F hF; rw [Proof.cutFormulas_cast] at hF; exact hF
    | succ k' =>
      by_cases hEC : E = C
      · subst E
        have hprem : C ::ₘ Δ' = U + Multiset.replicate (k' + 2) C := by
          rw [hΩ, ← Multiset.add_cons, ← Multiset.replicate_succ]
        obtain ⟨q, hq_lt, hq_cuts⟩ := ih₁ hla₁ hprem
        refine ⟨(Proof.contr (Γ := Γ') (Φ := 0) (Δ := {X}) (Ψ := U + repeatMultiset k' {X})
          (q.cast (show Γ' = Γ' + 0 + 0 by simp only [Multiset.add_zero])
            (repeat_contr_suc U {X} k'))).cast
          (show Γ' + 0 = Γ' by simp only [Multiset.add_zero])
          (repeat_contr_suc_concl U {X} k'), ?_, ?_⟩
        · rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_contr,
            Proof.allNonAnalyticLt_cast]
          exact hq_lt
        · intro F hF
          rw [Proof.cutFormulas_cast, Proof.cutFormulas_contr, Proof.cutFormulas_cast] at hF
          rw [Proof.cutFormulas_cut]
          exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (hq_cuts F hF)))
      · obtain ⟨q₁, hq₁_lt, hq₁_cuts⟩ := ih₁ hla₁ (by rw [hΩ, Multiset.cons_add])
        obtain ⟨q₂, hq₂_lt, hq₂_cuts⟩ := ih₂ hla₂ hΩ
        have hE_red : IsAnalyticCut E Γ' (U + repeatMultiset (k' + 1) {X}) ∨ E.size < C.size :=
          reductivity_suc hEC (hΩ ▸ hanal)
        refine ⟨Proof.cut E (q₁.cast rfl (Multiset.cons_add E U _)) q₂, ?_, ?_⟩
        · rw [Proof.allNonAnalyticLt_cut_iff]
          exact ⟨hE_red, by rw [Proof.allNonAnalyticLt_cast]; exact hq₁_lt, hq₂_lt⟩
        · intro F hF
          rw [Proof.cutFormulas_cut, Proof.cutFormulas_cast] at hF
          rw [Proof.cutFormulas_cut]
          rcases Multiset.mem_cons.mp hF with rfl | hF'
          · exact Multiset.mem_cons_self _ _
          · rcases Multiset.mem_add.mp hF' with h1 | h2
            · exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (hq₁_cuts F h1)))
            · exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (hq₂_cuts F h2)))
  | @w Γ' Δ' Φ₁ Ψ₁ d' ih =>
    rw [Proof.isLocallyAnalytic_w] at hla
    obtain ⟨U₁, U₂, k₁, k₂, hΔ', hΨ₁, hU, hk⟩ := multiset_riesz_replicate hΩ
    obtain ⟨q, hq_lt, hq_cuts⟩ := ih hla hΔ'
    have hcast : (U₁ + repeatMultiset k₁ {X}) + (U₂ + repeatMultiset k₂ {X}) =
        U + repeatMultiset k {X} := by
      rw [hU, hk]; exact repeat_riesz_add U₁ U₂ {X} k₁ k₂
    refine ⟨(Proof.w Φ₁ (U₂ + repeatMultiset k₂ {X}) q).cast rfl hcast, ?_, ?_⟩
    · rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_w]; exact hq_lt
    · intro F hF
      rw [Proof.cutFormulas_cast, Proof.cutFormulas_w] at hF
      simpa only [Proof.cutFormulas_w] using hq_cuts F hF
  | @contr Γ₁ Φ₁ Δ₁ Ψ₁ d' ih =>
    rw [Proof.isLocallyAnalytic_contr] at hla
    obtain ⟨U₁, U₂, k₁, k₂, hΔ₁, hΨ₁, hU, hk⟩ := multiset_riesz_replicate hΩ
    have hprem : Δ₁ + Δ₁ + Ψ₁ =
        (U₁ + U₁ + U₂) + Multiset.replicate (k₁ + k₁ + k₂) C := by
      rw [hΔ₁, hΨ₁]; exact replicate_riesz_contr_right U₁ U₂ k₁ k₂ C
    obtain ⟨q, hq_lt, hq_cuts⟩ := ih hla hprem
    have hcast₂ : (U₁ + repeatMultiset k₁ {X}) + (U₂ + repeatMultiset k₂ {X}) =
        U + repeatMultiset k {X} := by
      rw [hU, hk]; exact repeat_riesz_add U₁ U₂ {X} k₁ k₂
    refine ⟨(Proof.contr (q.cast rfl (repeat_riesz_contr_right U₁ U₂ {X} k₁ k₂))).cast rfl hcast₂,
      ?_, ?_⟩
    · rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_contr, Proof.allNonAnalyticLt_cast]
      exact hq_lt
    · intro F hF
      rw [Proof.cutFormulas_cast, Proof.cutFormulas_contr, Proof.cutFormulas_cast] at hF
      simpa only [Proof.cutFormulas_contr] using hq_cuts F hF
  | @andL Γ' Δ' A' B' d' ih =>
    rw [Proof.isLocallyAnalytic_andL] at hla
    obtain ⟨q, hq_lt, hq_cuts⟩ := ih hla hΩ
    refine ⟨Proof.andL q, (Proof.allNonAnalyticLt_andL q).mpr hq_lt, ?_⟩
    intro F hF; rw [Proof.cutFormulas_andL] at hF ⊢; exact hq_cuts F hF
  | @andR Γ' Δ' A' B' d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_andR] at hla
    by_cases hAB : Formula.and A' B' = C
    · cases k with
      | zero =>
        simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
        subst hΩ
        refine ⟨(Proof.andR d₁ d₂).cast rfl (add_repeatMultiset_zero _ {X}).symm, ?_, ?_⟩
        · rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_andR]
          exact ⟨hla.1.allNonAnalyticLt, hla.2.allNonAnalyticLt⟩
        · intro F hF; rw [Proof.cutFormulas_cast] at hF; exact hF
      | succ k' =>
        have ⟨hAeq, hBeq⟩ : A' = A ∧ B' = B := Formula.and.inj hAB
        subst A'; subst B'
        have hΔ' : Δ' = U + Multiset.replicate k' C :=
          multiset_cons_eq_add_replicate_of_pos (Nat.succ_pos k') hΩ
        cases pickLeft with
        | true =>
          obtain ⟨q, hq_lt, hq_cuts⟩ := ih₁ hla.1 (by rw [hΔ', Multiset.cons_add])
          have hcast : (A ::ₘ U) + repeatMultiset k' {X} = U + repeatMultiset (k' + 1) {X} := by
            ext F
            simp only [X, ↓reduceIte, Multiset.count_add, Multiset.count_cons,
              count_repeatMultiset, Multiset.count_singleton]
            split_ifs <;> ring
          refine ⟨q.cast rfl hcast, ?_, ?_⟩
          · rw [Proof.allNonAnalyticLt_cast]; exact hq_lt
          · intro F hF
            rw [Proof.cutFormulas_cast] at hF
            rw [Proof.cutFormulas_andR]
            exact Multiset.mem_add.mpr (Or.inl (hq_cuts F hF))
        | false =>
          obtain ⟨q, hq_lt, hq_cuts⟩ := ih₂ hla.2 (by rw [hΔ', Multiset.cons_add])
          have hcast : (B ::ₘ U) + repeatMultiset k' {X} = U + repeatMultiset (k' + 1) {X} := by
            ext F
            simp only [X, Bool.false_eq_true, ↓reduceIte, Multiset.count_add, Multiset.count_cons,
              count_repeatMultiset, Multiset.count_singleton]
            split_ifs <;> ring
          refine ⟨q.cast rfl hcast, ?_, ?_⟩
          · rw [Proof.allNonAnalyticLt_cast]; exact hq_lt
          · intro F hF
            rw [Proof.cutFormulas_cast] at hF
            rw [Proof.cutFormulas_andR]
            exact Multiset.mem_add.mpr (Or.inr (hq_cuts F hF))
    · obtain ⟨U', hU, hΔ'⟩ := multiset_cons_eq_add_replicate_of_ne hAB hΩ
      obtain ⟨q₁, hq₁_lt, hq₁_cuts⟩ := ih₁ hla.1 (by rw [hΔ', Multiset.cons_add])
      obtain ⟨q₂, hq₂_lt, hq₂_cuts⟩ := ih₂ hla.2 (by rw [hΔ', Multiset.cons_add])
      have hcast : Formula.and A' B' ::ₘ (U' + repeatMultiset k {X}) =
          U + repeatMultiset k {X} := by
        rw [hU, Multiset.cons_add]
      refine ⟨(Proof.andR (q₁.cast rfl (Multiset.cons_add A' U' _))
        (q₂.cast rfl (Multiset.cons_add B' U' _))).cast rfl hcast, ?_, ?_⟩
      · rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_andR,
          Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_cast]
        exact ⟨hq₁_lt, hq₂_lt⟩
      · intro F hF
        rw [Proof.cutFormulas_cast, Proof.cutFormulas_andR,
          Proof.cutFormulas_cast, Proof.cutFormulas_cast] at hF
        rw [Proof.cutFormulas_andR]
        rcases Multiset.mem_add.mp hF with h1 | h2
        · exact Multiset.mem_add.mpr (Or.inl (hq₁_cuts F h1))
        · exact Multiset.mem_add.mpr (Or.inr (hq₂_cuts F h2))
  | @orL Γ' Δ' A' B' d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_orL] at hla
    obtain ⟨q₁, hq₁_lt, hq₁_cuts⟩ := ih₁ hla.1 hΩ
    obtain ⟨q₂, hq₂_lt, hq₂_cuts⟩ := ih₂ hla.2 hΩ
    refine ⟨Proof.orL q₁ q₂, (Proof.allNonAnalyticLt_orL q₁ q₂).mpr ⟨hq₁_lt, hq₂_lt⟩, ?_⟩
    intro F hF
    rw [Proof.cutFormulas_orL] at hF ⊢
    rcases Multiset.mem_add.mp hF with h1 | h2
    · exact Multiset.mem_add.mpr (Or.inl (hq₁_cuts F h1))
    · exact Multiset.mem_add.mpr (Or.inr (hq₂_cuts F h2))
  | @orR Γ' Δ' A' B' d' ih =>
    rw [Proof.isLocallyAnalytic_orR] at hla
    have hAB : Formula.or A' B' ≠ C := fun h ↦ nomatch h
    obtain ⟨U', hU, hΔ'⟩ := multiset_cons_eq_add_replicate_of_ne hAB hΩ
    obtain ⟨q, hq_lt, hq_cuts⟩ := ih hla (by rw [hΔ', Multiset.cons_add, Multiset.cons_add])
    have hcast : Formula.or A' B' ::ₘ (U' + repeatMultiset k {X}) =
        U + repeatMultiset k {X} := by
      rw [hU, Multiset.cons_add]
    refine ⟨(Proof.orR (q.cast rfl (by rw [Multiset.cons_add, Multiset.cons_add]))).cast
      rfl hcast, ?_, ?_⟩
    · rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_orR, Proof.allNonAnalyticLt_cast]
      exact hq_lt
    · intro F hF
      rw [Proof.cutFormulas_cast, Proof.cutFormulas_orR, Proof.cutFormulas_cast] at hF
      simpa only [Proof.cutFormulas_orR] using hq_cuts F hF
  | @impL Γ' Δ' A' B' d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_impL] at hla
    obtain ⟨q₁, hq₁_lt, hq₁_cuts⟩ := ih₁ hla.1 (by rw [hΩ, Multiset.cons_add])
    obtain ⟨q₂, hq₂_lt, hq₂_cuts⟩ := ih₂ hla.2 hΩ
    refine ⟨Proof.impL (q₁.cast rfl (Multiset.cons_add A' U _)) q₂, ?_, ?_⟩
    · rw [Proof.allNonAnalyticLt_impL, Proof.allNonAnalyticLt_cast]; exact ⟨hq₁_lt, hq₂_lt⟩
    · intro F hF
      rw [Proof.cutFormulas_impL, Proof.cutFormulas_cast] at hF
      rw [Proof.cutFormulas_impL]
      rcases Multiset.mem_add.mp hF with h1 | h2
      · exact Multiset.mem_add.mpr (Or.inl (hq₁_cuts F h1))
      · exact Multiset.mem_add.mpr (Or.inr (hq₂_cuts F h2))
  | @impR Γ' A' B' d' _ =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      subst hΩ
      refine ⟨(Proof.impR d').cast rfl (add_repeatMultiset_zero _ {X}).symm, ?_, ?_⟩
      · rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_impR]
        exact (Proof.isLocallyAnalytic_impR d' |>.mp hla).allNonAnalyticLt
      · intro F hF; rw [Proof.cutFormulas_cast] at hF; exact hF
    | succ k' =>
      have ⟨heq, _, _⟩ := multiset_singleton_eq_add_replicate_of_pos (Nat.succ_pos k') hΩ
      exact nomatch heq
  | @coimpL Δ' A' B' d' ih =>
    rw [Proof.isLocallyAnalytic_coimpL] at hla
    obtain ⟨q, hq_lt, hq_cuts⟩ := ih hla (by rw [hΩ, Multiset.cons_add])
    refine ⟨Proof.coimpL (q.cast rfl (Multiset.cons_add B' U _)), ?_, ?_⟩
    · rw [Proof.allNonAnalyticLt_coimpL, Proof.allNonAnalyticLt_cast]; exact hq_lt
    · intro F hF
      rw [Proof.cutFormulas_coimpL, Proof.cutFormulas_cast] at hF
      simpa only [Proof.cutFormulas_coimpL] using hq_cuts F hF
  | @coimpR Γ' Δ' A' B' d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_coimpR] at hla
    have hAB : Formula.coimp A' B' ≠ C := fun h ↦ nomatch h
    obtain ⟨U', hU, hΔ'⟩ := multiset_cons_eq_add_replicate_of_ne hAB hΩ
    obtain ⟨q₁, hq₁_lt, hq₁_cuts⟩ := ih₁ hla.1 (by rw [hΔ', Multiset.cons_add])
    obtain ⟨q₂, hq₂_lt, hq₂_cuts⟩ := ih₂ hla.2 hΔ'
    have hcast : Formula.coimp A' B' ::ₘ (U' + repeatMultiset k {X}) =
        U + repeatMultiset k {X} := by
      rw [hU, Multiset.cons_add]
    refine ⟨(Proof.coimpR (q₁.cast rfl (Multiset.cons_add A' U' _)) q₂).cast rfl hcast, ?_, ?_⟩
    · rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_coimpR, Proof.allNonAnalyticLt_cast]
      exact ⟨hq₁_lt, hq₂_lt⟩
    · intro F hF
      rw [Proof.cutFormulas_cast, Proof.cutFormulas_coimpR, Proof.cutFormulas_cast] at hF
      rw [Proof.cutFormulas_coimpR]
      rcases Multiset.mem_add.mp hF with h1 | h2
      · exact Multiset.mem_add.mpr (Or.inl (hq₁_cuts F h1))
      · exact Multiset.mem_add.mpr (Or.inr (hq₂_cuts F h2))

/-- Combined analysis of the left premise `δ₁` for `C = A ⊃ B` (Section 3.1):
collects all critical antecedents `L` while simultaneously proving irredundance, tameness,
local analyticity of critical subderivations, and Step 2 predecessor substitution `δ₁[Ψ]`. -/
theorem analyzeImpLeft {A B : Formula α} {s : Sequent α}
    (hs : ¬ s.HasSubformula (.imp A B))
    {Γ Ω : Multiset (Formula α)} (d : Proof Γ Ω) (hla : d.IsLocallyAnalytic)
    {U : Multiset (Formula α)} {k : ℕ} (hΩ : Ω = U + Multiset.replicate k (.imp A B))
    (hNoSub : 0 < k →
      (∀ F ∈ Γ, ¬ (Formula.imp A B).IsSubformula F) ∧
      (∀ F ∈ U, ¬ (Formula.imp A B).IsSubformula F))
    (hSub : (∀ F ∈ Γ, s.HasSubformula F ∨ F.IsSubformula (.imp A B)) ∧
      (∀ F ∈ U, s.HasSubformula F ∨ F.IsSubformula (.imp A B))) :
    ∃ L : List (Multiset (Formula α)),
      (∀ Φ ∈ L, ∀ D ∈ Φ, s.HasSubformula D ∨ D.IsProperSubformula (.imp A B)) ∧
      (∀ Φ ∈ L, ∃ p : Proof (A ::ₘ Φ) {B}, p.IsLocallyAnalytic) ∧
      (∀ Ψ : Multiset (Formula α), (∀ Φ ∈ L, ∃ D ∈ Φ, D ∈ Ψ) →
        ∃ q : Proof Γ (U + repeatMultiset k Ψ), q.AllNonAnalyticLt (Formula.imp A B).size) := by
  classical
  let C : Formula α := .imp A B
  induction d generalizing U k with
  | init p =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      subst hΩ
      refine ⟨[], by simp, by simp, fun Ψ _ ↦
        ⟨(Proof.init p).cast rfl (add_repeatMultiset_zero _ Ψ).symm,
          by rw [Proof.allNonAnalyticLt_cast]; exact Proof.allNonAnalyticLt_init _ _⟩⟩
    | succ k' =>
      have ⟨heq, _, _⟩ := multiset_singleton_eq_add_replicate_of_pos (Nat.succ_pos k') hΩ
      exact nomatch heq
  | topR =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      subst hΩ
      refine ⟨[], by simp, by simp, fun Ψ _ ↦
        ⟨Proof.topR.cast rfl (add_repeatMultiset_zero _ Ψ).symm,
          by rw [Proof.allNonAnalyticLt_cast]; exact Proof.allNonAnalyticLt_topR _⟩⟩
    | succ k' =>
      have ⟨heq, _, _⟩ := multiset_singleton_eq_add_replicate_of_pos (Nat.succ_pos k') hΩ
      exact nomatch heq
  | botL =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      have hU : U = 0 := hΩ.symm
      subst hU
      refine ⟨[], by simp, by simp, fun Ψ _ ↦
        ⟨Proof.botL.cast rfl (add_repeatMultiset_zero 0 Ψ).symm,
          by rw [Proof.allNonAnalyticLt_cast]; exact Proof.allNonAnalyticLt_botL _⟩⟩
    | succ k' =>
      have hmem : C ∈ (0 : Multiset (Formula α)) := by
        rw [hΩ]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
      exact (Multiset.notMem_zero C hmem).elim
  | @cut Γ' Δ' E d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_cut_iff] at hla
    rcases hla with ⟨hanal, hla₁, hla₂⟩
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      subst hΩ
      refine ⟨[], by simp, by simp, fun Ψ _ ↦
        ⟨(Proof.cut E d₁ d₂).cast rfl (add_repeatMultiset_zero _ Ψ).symm, ?_⟩⟩
      rw [Proof.allNonAnalyticLt_cast]
      exact ((Proof.isLocallyAnalytic_cut_iff E d₁ d₂).mpr ⟨hanal, hla₁, hla₂⟩).allNonAnalyticLt
    | succ k' =>
      by_cases hEC : E = C
      · subst E
        have hprem : C ::ₘ Δ' = U + Multiset.replicate (k' + 2) C := by
          rw [hΩ, ← Multiset.add_cons, ← Multiset.replicate_succ]
        obtain ⟨L, hL_tame, hL_sub, hL_step2⟩ :=
          ih₁ hla₁ hprem (fun _ ↦ hNoSub (Nat.succ_pos k')) hSub
        refine ⟨L, hL_tame, hL_sub, fun Ψ hΨ ↦ ?_⟩
        obtain ⟨q, hq_lt⟩ := hL_step2 Ψ hΨ
        refine ⟨(Proof.contr (Γ := Γ') (Φ := 0) (Δ := Ψ) (Ψ := U + repeatMultiset k' Ψ)
          (q.cast (show Γ' = Γ' + 0 + 0 by simp only [Multiset.add_zero])
            (repeat_contr_suc U Ψ k'))).cast
          (show Γ' + 0 = Γ' by simp only [Multiset.add_zero])
          (repeat_contr_suc_concl U Ψ k'), ?_⟩
        rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_contr, Proof.allNonAnalyticLt_cast]
        exact hq_lt
      · have hE_sub : s.HasSubformula E ∨ E.IsSubformula C := by
          rw [isAnalyticCut_iff, Sequent.hasSubformula_iff] at hanal
          rcases hanal with ⟨F, hF, hEF⟩ | ⟨F, hF, hEF⟩
          · rcases hSub.1 F hF with hFs | hFC
            · exact Or.inl (hFs.trans hEF)
            · exact Or.inr (hEF.trans hFC)
          · rw [hΩ] at hF
            rcases Multiset.mem_add.mp hF with hFU | hFrep
            · rcases hSub.2 F hFU with hFs | hFC
              · exact Or.inl (hFs.trans hEF)
              · exact Or.inr (hEF.trans hFC)
            · have hFC : F = C := Multiset.eq_of_mem_replicate hFrep
              subst hFC; exact Or.inr hEF
        have hE_noSub : ¬ C.IsSubformula E := by
          intro hCE
          rcases hE_sub with hEs | hECsub
          · exact hs (hEs.trans hCE)
          · exact hEC (Formula.IsSubformula.antisymm hECsub hCE)
        have hNoSub0 := hNoSub (Nat.succ_pos k')
        obtain ⟨L₁, hL₁_tame, hL₁_sub, hL₁_step2⟩ := ih₁ hla₁ (by rw [hΩ, Multiset.cons_add])
          (fun _ ↦ ⟨hNoSub0.1, fun F hF ↦ by
            rcases Multiset.mem_cons.mp hF with rfl | hFU
            · exact hE_noSub
            · exact hNoSub0.2 F hFU⟩)
          ⟨hSub.1, fun F hF ↦ by
            rcases Multiset.mem_cons.mp hF with rfl | hFU
            · exact hE_sub
            · exact hSub.2 F hFU⟩
        obtain ⟨L₂, hL₂_tame, hL₂_sub, hL₂_step2⟩ := ih₂ hla₂ hΩ
          (fun _ ↦ ⟨fun F hF ↦ by
            rcases Multiset.mem_cons.mp hF with rfl | hFΓ
            · exact hE_noSub
            · exact hNoSub0.1 F hFΓ, hNoSub0.2⟩)
          ⟨fun F hF ↦ by
            rcases Multiset.mem_cons.mp hF with rfl | hFΓ
            · exact hE_sub
            · exact hSub.1 F hFΓ, hSub.2⟩
        refine ⟨L₁ ++ L₂, ?_, ?_, fun Ψ hΨ ↦ ?_⟩
        · intro Φ hΦ
          rcases List.mem_append.mp hΦ with h1 | h2
          · exact hL₁_tame Φ h1
          · exact hL₂_tame Φ h2
        · intro Φ hΦ
          rcases List.mem_append.mp hΦ with h1 | h2
          · exact hL₁_sub Φ h1
          · exact hL₂_sub Φ h2
        · obtain ⟨q₁, hq₁_lt⟩ := hL₁_step2 Ψ (fun Φ hΦ ↦ hΨ Φ (List.mem_append_left L₂ hΦ))
          obtain ⟨q₂, hq₂_lt⟩ := hL₂_step2 Ψ (fun Φ hΦ ↦ hΨ Φ (List.mem_append_right L₁ hΦ))
          have hE_red : IsAnalyticCut E Γ' (U + repeatMultiset (k' + 1) Ψ) ∨ E.size < C.size :=
            reductivity_suc hEC (hΩ ▸ hanal)
          refine ⟨Proof.cut E (q₁.cast rfl (Multiset.cons_add E U _)) q₂, ?_⟩
          rw [Proof.allNonAnalyticLt_cut_iff]
          exact ⟨hE_red, by rw [Proof.allNonAnalyticLt_cast]; exact hq₁_lt, hq₂_lt⟩
  | @w Γ' Δ' Φ₁ Ψ₁ d' ih =>
    rw [Proof.isLocallyAnalytic_w] at hla
    obtain ⟨U₁, U₂, k₁, k₂, hΔ', hΨ₁, hU, hk⟩ := multiset_riesz_replicate hΩ
    have hNoSub' : 0 < k₁ →
        (∀ F ∈ Γ', ¬ C.IsSubformula F) ∧ (∀ F ∈ U₁, ¬ C.IsSubformula F) := by
      intro hk₁
      have hkpos : 0 < k := by omega
      have hns := hNoSub hkpos
      exact ⟨fun F hF ↦ hns.1 F (Multiset.mem_add.mpr (Or.inl hF)),
        fun F hF ↦ hns.2 F (hU ▸ Multiset.mem_add.mpr (Or.inl hF))⟩
    have hSub' : (∀ F ∈ Γ', s.HasSubformula F ∨ F.IsSubformula C) ∧
        (∀ F ∈ U₁, s.HasSubformula F ∨ F.IsSubformula C) :=
      ⟨fun F hF ↦ hSub.1 F (Multiset.mem_add.mpr (Or.inl hF)),
        fun F hF ↦ hSub.2 F (hU ▸ Multiset.mem_add.mpr (Or.inl hF))⟩
    obtain ⟨L, hL_tame, hL_sub, hL_step2⟩ := ih hla hΔ' hNoSub' hSub'
    refine ⟨L, hL_tame, hL_sub, fun Ψ hΨ ↦ ?_⟩
    obtain ⟨q, hq_lt⟩ := hL_step2 Ψ hΨ
    have hcast : (U₁ + repeatMultiset k₁ Ψ) + (U₂ + repeatMultiset k₂ Ψ) =
        U + repeatMultiset k Ψ := by
      rw [hU, hk]; exact repeat_riesz_add U₁ U₂ Ψ k₁ k₂
    refine ⟨(Proof.w Φ₁ (U₂ + repeatMultiset k₂ Ψ) q).cast rfl hcast, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_w]
    exact hq_lt
  | @contr Γ₁ Φ₁ Δ₁ Ψ₁ d' ih =>
    rw [Proof.isLocallyAnalytic_contr] at hla
    obtain ⟨U₁, U₂, k₁, k₂, hΔ₁, hΨ₁, hU, hk⟩ := multiset_riesz_replicate hΩ
    have hprem : Δ₁ + Δ₁ + Ψ₁ =
        (U₁ + U₁ + U₂) + Multiset.replicate (k₁ + k₁ + k₂) C := by
      rw [hΔ₁, hΨ₁]; exact replicate_riesz_contr_right U₁ U₂ k₁ k₂ C
    have hNoSub' : 0 < k₁ + k₁ + k₂ →
        (∀ F ∈ Γ₁ + Φ₁ + Φ₁, ¬ C.IsSubformula F) ∧
        (∀ F ∈ U₁ + U₁ + U₂, ¬ C.IsSubformula F) := by
      intro hk'
      have hkpos : 0 < k := by omega
      have hns := hNoSub hkpos
      refine ⟨fun F hF ↦ ?_, fun F hF ↦ ?_⟩
      · rcases Multiset.mem_add.mp hF with h12 | h2
        · exact hns.1 F h12
        · exact hns.1 F (Multiset.mem_add.mpr (Or.inr h2))
      · rcases Multiset.mem_add.mp hF with h11 | h2
        · rcases Multiset.mem_add.mp h11 with h1 | h1
          · exact hns.2 F (hU ▸ Multiset.mem_add.mpr (Or.inl h1))
          · exact hns.2 F (hU ▸ Multiset.mem_add.mpr (Or.inl h1))
        · exact hns.2 F (hU ▸ Multiset.mem_add.mpr (Or.inr h2))
    have hSub' : (∀ F ∈ Γ₁ + Φ₁ + Φ₁, s.HasSubformula F ∨ F.IsSubformula C) ∧
        (∀ F ∈ U₁ + U₁ + U₂, s.HasSubformula F ∨ F.IsSubformula C) := by
      refine ⟨fun F hF ↦ ?_, fun F hF ↦ ?_⟩
      · rcases Multiset.mem_add.mp hF with h12 | h2
        · exact hSub.1 F h12
        · exact hSub.1 F (Multiset.mem_add.mpr (Or.inr h2))
      · rcases Multiset.mem_add.mp hF with h11 | h2
        · rcases Multiset.mem_add.mp h11 with h1 | h1
          · exact hSub.2 F (hU ▸ Multiset.mem_add.mpr (Or.inl h1))
          · exact hSub.2 F (hU ▸ Multiset.mem_add.mpr (Or.inl h1))
        · exact hSub.2 F (hU ▸ Multiset.mem_add.mpr (Or.inr h2))
    obtain ⟨L, hL_tame, hL_sub, hL_step2⟩ := ih hla hprem hNoSub' hSub'
    refine ⟨L, hL_tame, hL_sub, fun Ψ hΨ ↦ ?_⟩
    obtain ⟨q, hq_lt⟩ := hL_step2 Ψ hΨ
    have hcast₂ : (U₁ + repeatMultiset k₁ Ψ) + (U₂ + repeatMultiset k₂ Ψ) =
        U + repeatMultiset k Ψ := by
      rw [hU, hk]; exact repeat_riesz_add U₁ U₂ Ψ k₁ k₂
    refine ⟨(Proof.contr (q.cast rfl (repeat_riesz_contr_right U₁ U₂ Ψ k₁ k₂))).cast rfl hcast₂,
      ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_contr, Proof.allNonAnalyticLt_cast]
    exact hq_lt
  | @andL Γ' Δ' A' B' d' ih =>
    rw [Proof.isLocallyAnalytic_andL] at hla
    have hNoSub' : 0 < k →
        (∀ F ∈ A' ::ₘ B' ::ₘ Γ', ¬ C.IsSubformula F) ∧ (∀ F ∈ U, ¬ C.IsSubformula F) := by
      intro hk
      have hns := hNoSub hk
      have hAB := hns.1 (.and A' B') (Multiset.mem_cons_self _ _)
      refine ⟨fun F hF ↦ ?_, hns.2⟩
      rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact fun h ↦ hAB (.andLeft h)
      · rcases Multiset.mem_cons.mp hF' with rfl | hFΓ
        · exact fun h ↦ hAB (.andRight h)
        · exact hns.1 F (Multiset.mem_cons_of_mem hFΓ)
    have hSub' : (∀ F ∈ A' ::ₘ B' ::ₘ Γ', s.HasSubformula F ∨ F.IsSubformula C) ∧
        (∀ F ∈ U, s.HasSubformula F ∨ F.IsSubformula C) := by
      have hAB := hSub.1 (.and A' B') (Multiset.mem_cons_self _ _)
      refine ⟨fun F hF ↦ ?_, hSub.2⟩
      rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact hAB.imp (fun h ↦ h.trans (.andLeft (.refl _)))
          (fun h ↦ (Formula.IsSubformula.andLeft (.refl _)).trans h)
      · rcases Multiset.mem_cons.mp hF' with rfl | hFΓ
        · exact hAB.imp (fun h ↦ h.trans (.andRight (.refl _)))
            (fun h ↦ (Formula.IsSubformula.andRight (.refl _)).trans h)
        · exact hSub.1 F (Multiset.mem_cons_of_mem hFΓ)
    obtain ⟨L, hL_tame, hL_sub, hL_step2⟩ := ih hla hΩ hNoSub' hSub'
    refine ⟨L, hL_tame, hL_sub, fun Ψ hΨ ↦ ?_⟩
    obtain ⟨q, hq_lt⟩ := hL_step2 Ψ hΨ
    exact ⟨Proof.andL q, (Proof.allNonAnalyticLt_andL q).mpr hq_lt⟩
  | @andR Γ' Δ' A' B' d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_andR] at hla
    have hAB : Formula.and A' B' ≠ C := fun h ↦ nomatch h
    obtain ⟨U', hU, hΔ'⟩ := multiset_cons_eq_add_replicate_of_ne hAB hΩ
    have hSubAB := hSub.2 (.and A' B') (hU ▸ Multiset.mem_cons_self _ _)
    obtain ⟨L₁, hL₁_tame, hL₁_sub, hL₁_step2⟩ := ih₁ hla.1 (by rw [hΔ', Multiset.cons_add])
      (fun hk ↦ ⟨(hNoSub hk).1, fun F hF ↦ by
        have hns := (hNoSub hk).2
        have hnsAB := hns (.and A' B') (hU ▸ Multiset.mem_cons_self _ _)
        rcases Multiset.mem_cons.mp hF with rfl | hFU
        · exact fun h ↦ hnsAB (.andLeft h)
        · exact hns F (hU ▸ Multiset.mem_cons_of_mem hFU)⟩)
      ⟨hSub.1, fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hFU
        · exact hSubAB.imp (fun h ↦ h.trans (.andLeft (.refl _)))
            (fun h ↦ (Formula.IsSubformula.andLeft (.refl _)).trans h)
        · exact hSub.2 F (hU ▸ Multiset.mem_cons_of_mem hFU)⟩
    obtain ⟨L₂, hL₂_tame, hL₂_sub, hL₂_step2⟩ := ih₂ hla.2 (by rw [hΔ', Multiset.cons_add])
      (fun hk ↦ ⟨(hNoSub hk).1, fun F hF ↦ by
        have hns := (hNoSub hk).2
        have hnsAB := hns (.and A' B') (hU ▸ Multiset.mem_cons_self _ _)
        rcases Multiset.mem_cons.mp hF with rfl | hFU
        · exact fun h ↦ hnsAB (.andRight h)
        · exact hns F (hU ▸ Multiset.mem_cons_of_mem hFU)⟩)
      ⟨hSub.1, fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hFU
        · exact hSubAB.imp (fun h ↦ h.trans (.andRight (.refl _)))
            (fun h ↦ (Formula.IsSubformula.andRight (.refl _)).trans h)
        · exact hSub.2 F (hU ▸ Multiset.mem_cons_of_mem hFU)⟩
    refine ⟨L₁ ++ L₂, ?_, ?_, fun Ψ hΨ ↦ ?_⟩
    · intro Φ hΦ; rcases List.mem_append.mp hΦ with h1 | h2
      · exact hL₁_tame Φ h1
      · exact hL₂_tame Φ h2
    · intro Φ hΦ; rcases List.mem_append.mp hΦ with h1 | h2
      · exact hL₁_sub Φ h1
      · exact hL₂_sub Φ h2
    · obtain ⟨q₁, hq₁_lt⟩ := hL₁_step2 Ψ (fun Φ hΦ ↦ hΨ Φ (List.mem_append_left L₂ hΦ))
      obtain ⟨q₂, hq₂_lt⟩ := hL₂_step2 Ψ (fun Φ hΦ ↦ hΨ Φ (List.mem_append_right L₁ hΦ))
      have hcast : Formula.and A' B' ::ₘ (U' + repeatMultiset k Ψ) = U + repeatMultiset k Ψ := by
        rw [hU, Multiset.cons_add]
      refine ⟨(Proof.andR (q₁.cast rfl (Multiset.cons_add A' U' _))
        (q₂.cast rfl (Multiset.cons_add B' U' _))).cast rfl hcast, ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_andR,
        Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_cast]
      exact ⟨hq₁_lt, hq₂_lt⟩
  | @orL Γ' Δ' A' B' d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_orL] at hla
    have hSubAB := hSub.1 (.or A' B') (Multiset.mem_cons_self _ _)
    obtain ⟨L₁, hL₁_tame, hL₁_sub, hL₁_step2⟩ := ih₁ hla.1 hΩ
      (fun hk ↦ ⟨fun F hF ↦ by
        have hns := (hNoSub hk).1
        have hnsAB := hns (.or A' B') (Multiset.mem_cons_self _ _)
        rcases Multiset.mem_cons.mp hF with rfl | hFΓ
        · exact fun h ↦ hnsAB (.orLeft h)
        · exact hns F (Multiset.mem_cons_of_mem hFΓ), (hNoSub hk).2⟩)
      ⟨fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hFΓ
        · exact hSubAB.imp (fun h ↦ h.trans (.orLeft (.refl _)))
            (fun h ↦ (Formula.IsSubformula.orLeft (.refl _)).trans h)
        · exact hSub.1 F (Multiset.mem_cons_of_mem hFΓ), hSub.2⟩
    obtain ⟨L₂, hL₂_tame, hL₂_sub, hL₂_step2⟩ := ih₂ hla.2 hΩ
      (fun hk ↦ ⟨fun F hF ↦ by
        have hns := (hNoSub hk).1
        have hnsAB := hns (.or A' B') (Multiset.mem_cons_self _ _)
        rcases Multiset.mem_cons.mp hF with rfl | hFΓ
        · exact fun h ↦ hnsAB (.orRight h)
        · exact hns F (Multiset.mem_cons_of_mem hFΓ), (hNoSub hk).2⟩)
      ⟨fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hFΓ
        · exact hSubAB.imp (fun h ↦ h.trans (.orRight (.refl _)))
            (fun h ↦ (Formula.IsSubformula.orRight (.refl _)).trans h)
        · exact hSub.1 F (Multiset.mem_cons_of_mem hFΓ), hSub.2⟩
    refine ⟨L₁ ++ L₂, ?_, ?_, fun Ψ hΨ ↦ ?_⟩
    · intro Φ hΦ; rcases List.mem_append.mp hΦ with h1 | h2
      · exact hL₁_tame Φ h1
      · exact hL₂_tame Φ h2
    · intro Φ hΦ; rcases List.mem_append.mp hΦ with h1 | h2
      · exact hL₁_sub Φ h1
      · exact hL₂_sub Φ h2
    · obtain ⟨q₁, hq₁_lt⟩ := hL₁_step2 Ψ (fun Φ hΦ ↦ hΨ Φ (List.mem_append_left L₂ hΦ))
      obtain ⟨q₂, hq₂_lt⟩ := hL₂_step2 Ψ (fun Φ hΦ ↦ hΨ Φ (List.mem_append_right L₁ hΦ))
      exact ⟨Proof.orL q₁ q₂, (Proof.allNonAnalyticLt_orL q₁ q₂).mpr ⟨hq₁_lt, hq₂_lt⟩⟩
  | @orR Γ' Δ' A' B' d' ih =>
    rw [Proof.isLocallyAnalytic_orR] at hla
    have hAB : Formula.or A' B' ≠ C := fun h ↦ nomatch h
    obtain ⟨U', hU, hΔ'⟩ := multiset_cons_eq_add_replicate_of_ne hAB hΩ
    have hSubAB := hSub.2 (.or A' B') (hU ▸ Multiset.mem_cons_self _ _)
    obtain ⟨L, hL_tame, hL_sub, hL_step2⟩ := ih hla
      (by rw [hΔ', Multiset.cons_add, Multiset.cons_add])
      (fun hk ↦ ⟨(hNoSub hk).1, fun F hF ↦ by
        have hns := (hNoSub hk).2
        have hnsAB := hns (.or A' B') (hU ▸ Multiset.mem_cons_self _ _)
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact fun h ↦ hnsAB (.orLeft h)
        · rcases Multiset.mem_cons.mp hF' with rfl | hFU
          · exact fun h ↦ hnsAB (.orRight h)
          · exact hns F (hU ▸ Multiset.mem_cons_of_mem hFU)⟩)
      ⟨hSub.1, fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hF'
        · exact hSubAB.imp (fun h ↦ h.trans (.orLeft (.refl _)))
            (fun h ↦ (Formula.IsSubformula.orLeft (.refl _)).trans h)
        · rcases Multiset.mem_cons.mp hF' with rfl | hFU
          · exact hSubAB.imp (fun h ↦ h.trans (.orRight (.refl _)))
              (fun h ↦ (Formula.IsSubformula.orRight (.refl _)).trans h)
          · exact hSub.2 F (hU ▸ Multiset.mem_cons_of_mem hFU)⟩
    refine ⟨L, hL_tame, hL_sub, fun Ψ hΨ ↦ ?_⟩
    obtain ⟨q, hq_lt⟩ := hL_step2 Ψ hΨ
    have hcast : Formula.or A' B' ::ₘ (U' + repeatMultiset k Ψ) = U + repeatMultiset k Ψ := by
      rw [hU, Multiset.cons_add]
    refine ⟨(Proof.orR (q.cast rfl (by rw [Multiset.cons_add, Multiset.cons_add]))).cast
      rfl hcast, ?_⟩
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_orR, Proof.allNonAnalyticLt_cast]
    exact hq_lt
  | @impL Γ' Δ' A' B' d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_impL] at hla
    have hSubAB := hSub.1 (.imp A' B') (Multiset.mem_cons_self _ _)
    obtain ⟨L₁, hL₁_tame, hL₁_sub, hL₁_step2⟩ := ih₁ hla.1 (by rw [hΩ, Multiset.cons_add])
      (fun hk ↦ ⟨fun F hF ↦ (hNoSub hk).1 F (Multiset.mem_cons_of_mem hF), fun F hF ↦ by
        have hnsAB := (hNoSub hk).1 (.imp A' B') (Multiset.mem_cons_self _ _)
        rcases Multiset.mem_cons.mp hF with rfl | hFU
        · exact fun h ↦ hnsAB (.impLeft h)
        · exact (hNoSub hk).2 F hFU⟩)
      ⟨fun F hF ↦ hSub.1 F (Multiset.mem_cons_of_mem hF), fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hFU
        · exact hSubAB.imp (fun h ↦ h.trans (.impLeft (.refl _)))
            (fun h ↦ (Formula.IsSubformula.impLeft (.refl _)).trans h)
        · exact hSub.2 F hFU⟩
    obtain ⟨L₂, hL₂_tame, hL₂_sub, hL₂_step2⟩ := ih₂ hla.2 hΩ
      (fun hk ↦ ⟨fun F hF ↦ by
        have hnsAB := (hNoSub hk).1 (.imp A' B') (Multiset.mem_cons_self _ _)
        rcases Multiset.mem_cons.mp hF with rfl | hFΓ
        · exact fun h ↦ hnsAB (.impRight h)
        · exact (hNoSub hk).1 F (Multiset.mem_cons_of_mem hFΓ), (hNoSub hk).2⟩)
      ⟨fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hFΓ
        · exact hSubAB.imp (fun h ↦ h.trans (.impRight (.refl _)))
            (fun h ↦ (Formula.IsSubformula.impRight (.refl _)).trans h)
        · exact hSub.1 F (Multiset.mem_cons_of_mem hFΓ), hSub.2⟩
    refine ⟨L₁ ++ L₂, ?_, ?_, fun Ψ hΨ ↦ ?_⟩
    · intro Φ hΦ; rcases List.mem_append.mp hΦ with h1 | h2
      · exact hL₁_tame Φ h1
      · exact hL₂_tame Φ h2
    · intro Φ hΦ; rcases List.mem_append.mp hΦ with h1 | h2
      · exact hL₁_sub Φ h1
      · exact hL₂_sub Φ h2
    · obtain ⟨q₁, hq₁_lt⟩ := hL₁_step2 Ψ (fun Φ hΦ ↦ hΨ Φ (List.mem_append_left L₂ hΦ))
      obtain ⟨q₂, hq₂_lt⟩ := hL₂_step2 Ψ (fun Φ hΦ ↦ hΨ Φ (List.mem_append_right L₁ hΦ))
      refine ⟨Proof.impL (q₁.cast rfl (Multiset.cons_add A' U _)) q₂, ?_⟩
      rw [Proof.allNonAnalyticLt_impL, Proof.allNonAnalyticLt_cast]
      exact ⟨hq₁_lt, hq₂_lt⟩
  | @impR Γ' A' B' d' _ =>
    rw [Proof.isLocallyAnalytic_impR] at hla
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      subst hΩ
      refine ⟨[], by simp, by simp, fun Ψ _ ↦
        ⟨(Proof.impR d').cast rfl (add_repeatMultiset_zero _ Ψ).symm, ?_⟩⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_impR]
      exact hla.allNonAnalyticLt
    | succ k' =>
      have ⟨heq, hU, hk⟩ := multiset_singleton_eq_add_replicate_of_pos (Nat.succ_pos k') hΩ
      have ⟨hAeq, hBeq⟩ : A' = A ∧ B' = B := Formula.imp.inj heq
      subst A'; subst B'; subst hU
      have hk0 : k' = 0 := by omega
      subst hk0
      have hns := (hNoSub (Nat.succ_pos 0)).1
      refine ⟨[Γ'], ?_, ?_, fun Ψ hΨ ↦ ?_⟩
      · intro Φ hΦ D hD
        rw [List.mem_singleton.mp hΦ] at hD
        rcases hSub.1 D hD with hDs | hDC
        · exact Or.inl hDs
        · exact Or.inr (Formula.isProperSubformula_iff.mpr
            ⟨hDC, fun hEq ↦ hns D hD (hEq.symm ▸ .refl C)⟩)
      · intro Φ hΦ
        rw [List.mem_singleton.mp hΦ]
        exact ⟨d', hla⟩
      · obtain ⟨D, hDΓ, hDΨ⟩ := hΨ Γ' (List.mem_singleton_self _)
        obtain ⟨q, hq_cf⟩ := Proof.exists_cutFree_of_mem_both hDΓ hDΨ
        refine ⟨q.cast rfl (by
          simp only [Multiset.zero_add, repeatMultiset_succ, repeatMultiset_zero,
            Multiset.add_zero]), ?_⟩
        rw [Proof.allNonAnalyticLt_cast]
        exact hq_cf.isLocallyAnalytic.allNonAnalyticLt
  | @coimpL Δ' A' B' d' ih =>
    rw [Proof.isLocallyAnalytic_coimpL] at hla
    have hSubAB := hSub.1 (.coimp A' B') (Multiset.mem_singleton_self _)
    obtain ⟨L, hL_tame, hL_sub, hL_step2⟩ := ih hla (by rw [hΩ, Multiset.cons_add])
      (fun hk ↦ ⟨fun F hF ↦ by
        rw [Multiset.mem_singleton.mp hF]
        exact fun h ↦ (hNoSub hk).1 (.coimp A' B') (Multiset.mem_singleton_self _) (.coimpLeft h),
        fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with hFB' | hFU
        · subst F
          exact fun h ↦
            (hNoSub hk).1 (.coimp A' B') (Multiset.mem_singleton_self _) (.coimpRight h)
        · exact (hNoSub hk).2 F hFU⟩)
      ⟨fun F hF ↦ by
        rw [Multiset.mem_singleton.mp hF]
        exact hSubAB.imp (fun h ↦ h.trans (.coimpLeft (.refl _)))
          (fun h ↦ (Formula.IsSubformula.coimpLeft (.refl _)).trans h),
        fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with hFB' | hFU
        · subst F
          exact hSubAB.imp (fun h ↦ h.trans (.coimpRight (.refl _)))
            (fun h ↦ (Formula.IsSubformula.coimpRight (.refl _)).trans h)
        · exact hSub.2 F hFU⟩
    refine ⟨L, hL_tame, hL_sub, fun Ψ hΨ ↦ ?_⟩
    obtain ⟨q, hq_lt⟩ := hL_step2 Ψ hΨ
    refine ⟨Proof.coimpL (q.cast rfl (Multiset.cons_add B' U _)), ?_⟩
    rw [Proof.allNonAnalyticLt_coimpL, Proof.allNonAnalyticLt_cast]
    exact hq_lt
  | @coimpR Γ' Δ' A' B' d₁ d₂ ih₁ ih₂ =>
    rw [Proof.isLocallyAnalytic_coimpR] at hla
    have hAB : Formula.coimp A' B' ≠ C := fun h ↦ nomatch h
    obtain ⟨U', hU, hΔ'⟩ := multiset_cons_eq_add_replicate_of_ne hAB hΩ
    have hSubAB := hSub.2 (.coimp A' B') (hU ▸ Multiset.mem_cons_self _ _)
    obtain ⟨L₁, hL₁_tame, hL₁_sub, hL₁_step2⟩ := ih₁ hla.1 (by rw [hΔ', Multiset.cons_add])
      (fun hk ↦ ⟨(hNoSub hk).1, fun F hF ↦ by
        have hns := (hNoSub hk).2
        have hnsAB := hns (.coimp A' B') (hU ▸ Multiset.mem_cons_self _ _)
        rcases Multiset.mem_cons.mp hF with rfl | hFU
        · exact fun h ↦ hnsAB (.coimpLeft h)
        · exact hns F (hU ▸ Multiset.mem_cons_of_mem hFU)⟩)
      ⟨hSub.1, fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hFU
        · exact hSubAB.imp (fun h ↦ h.trans (.coimpLeft (.refl _)))
            (fun h ↦ (Formula.IsSubformula.coimpLeft (.refl _)).trans h)
        · exact hSub.2 F (hU ▸ Multiset.mem_cons_of_mem hFU)⟩
    obtain ⟨L₂, hL₂_tame, hL₂_sub, hL₂_step2⟩ := ih₂ hla.2 hΔ'
      (fun hk ↦ ⟨fun F hF ↦ by
        have hnsAB := (hNoSub hk).2 (.coimp A' B') (hU ▸ Multiset.mem_cons_self _ _)
        rcases Multiset.mem_cons.mp hF with rfl | hFΓ
        · exact fun h ↦ hnsAB (.coimpRight h)
        · exact (hNoSub hk).1 F hFΓ,
        fun F hF ↦ (hNoSub hk).2 F (hU ▸ Multiset.mem_cons_of_mem hF)⟩)
      ⟨fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hFΓ
        · exact hSubAB.imp (fun h ↦ h.trans (.coimpRight (.refl _)))
            (fun h ↦ (Formula.IsSubformula.coimpRight (.refl _)).trans h)
        · exact hSub.1 F hFΓ,
        fun F hF ↦ hSub.2 F (hU ▸ Multiset.mem_cons_of_mem hF)⟩
    refine ⟨L₁ ++ L₂, ?_, ?_, fun Ψ hΨ ↦ ?_⟩
    · intro Φ hΦ; rcases List.mem_append.mp hΦ with h1 | h2
      · exact hL₁_tame Φ h1
      · exact hL₂_tame Φ h2
    · intro Φ hΦ; rcases List.mem_append.mp hΦ with h1 | h2
      · exact hL₁_sub Φ h1
      · exact hL₂_sub Φ h2
    · obtain ⟨q₁, hq₁_lt⟩ := hL₁_step2 Ψ (fun Φ hΦ ↦ hΨ Φ (List.mem_append_left L₂ hΦ))
      obtain ⟨q₂, hq₂_lt⟩ := hL₂_step2 Ψ (fun Φ hΦ ↦ hΨ Φ (List.mem_append_right L₁ hΦ))
      have hcast : Formula.coimp A' B' ::ₘ (U' + repeatMultiset k Ψ) =
          U + repeatMultiset k Ψ := by
        rw [hU, Multiset.cons_add]
      refine ⟨(Proof.coimpR (q₁.cast rfl (Multiset.cons_add A' U' _)) q₂).cast rfl hcast, ?_⟩
      rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_coimpR, Proof.allNonAnalyticLt_cast]
      exact ⟨hq₁_lt, hq₂_lt⟩

end BiInt

end Papers.arxiv_2203_01600
