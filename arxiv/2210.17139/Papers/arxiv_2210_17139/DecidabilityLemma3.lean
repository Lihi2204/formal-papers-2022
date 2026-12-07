module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "Nested Sequents for
   Intuitionistic Grammar Logics via Structural Refinement", arXiv:2210.17139 (v2),
   https://arxiv.org/abs/2210.17139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17139.DecidabilityInvert

/-!
# Appendix Lemma 3(1): Monotonicity of Bounded Derivability

This module formalizes Appendix Lemma 3(1) (`app-decid-proof.tex:80-83`) from Tim S. Lyon,
*"Nested Sequents for Intuitionistic Grammar Logics via Structural Refinement"*
(`arXiv:2210.17139v2`), proving that bounded derivability relative to $\Lambda_0$ is monotone along
the sequent pre-order $\Lambda_1 \preceq \Lambda_2$ without increasing derivation size, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_17139.boundedDerivAt_of_boundedLe`: Appendix Lemma 3(1)
  (`app-decid-proof.tex:83`): if $\Lambda_1 \preceq \Lambda_2$ (with $\Lambda_2$ bounded relative
  to $\Lambda_0$) and $\Lambda_1$ has a bounded derivation of size $n$ relative to $\Lambda_0$,
  then $\Lambda_2$ has a bounded derivation of size $k \leq n$ relative to $\Lambda_0$.

## Source correspondence

* Appendix Lemma 3(1) (`app-decid-proof.tex:83`) -> `boundedDerivAt_of_boundedLe`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17139

/-! ### Appendix Lemma 3(1): Monotonicity of Bounded Derivability Along $\preceq$ -/

/-- Monotonicity of bounded derivability along $\preceq$: if $\Lambda_1 \preceq \Lambda_2$ (with
$\Lambda_2$ bounded relative to $\Lambda_0$) and $\Lambda_1$ has a bounded derivation of size $n$
relative to $\Lambda_0$, then $\Lambda_2$ has a bounded derivation of size $k \leq n$ relative to
$\Lambda_0$. -/
theorem boundedDerivAt_of_boundedLe {L P α : Type*} [Infinite L] [DecidableEq L]
    {𝒜 : Set (AxiomSchema α)} {Λ₀ : LabeledSequent L P α} :
    ∀ (n : ℕ) {Λ₁ Λ₂ : LabeledSequent L P α},
      BoundedLe Λ₀ Λ₁ Λ₂ → IsBoundedSeq Λ₀ Λ₂ →
      BoundedDerivAt 𝒜 Λ₀ n Λ₁ →
      ∃ k ≤ n, BoundedDerivAt 𝒜 Λ₀ k Λ₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hctr_lt : ∀ {m : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
        {v : L} {A : Formula P α} {lf : LabeledFormula L P α},
        m < n → BoundedDerivAt 𝒜 Λ₀ m ⟨R, lf ::ₘ lf ::ₘ Γ, v, A⟩ →
        ∃ k ≤ m, BoundedDerivAt 𝒜 Λ₀ k ⟨R, lf ::ₘ Γ, v, A⟩ := by
      intro m R Γ v A lf hm hd
      have hle_ctr : BoundedLe Λ₀ ⟨R, lf ::ₘ lf ::ₘ Γ, v, A⟩ ⟨R, lf ::ₘ Γ, v, A⟩ := by
        refine ⟨rfl, id, fun _ _ => rfl, fun z B hz => ?_, rfl, fun r hr => by cases r; exact hr⟩
        rcases Multiset.mem_cons.mp hz with h1 | hz'
        · exact h1 ▸ Multiset.mem_cons_self _ _
        · exact hz'
      exact ih m hm hle_ctr (isBoundedSeq_erase_ctx (isBoundedSeq_of_boundedDerivAt hd)) hd
    intro Λ₁ Λ₂ hle hb₂ hd₁
    rcases hle with ⟨hAeq, f, hf⟩
    have hpath_map : ∀ {R₁ R₂ : Multiset (RelAtom L α)} {x : ModalChar α} {a b : L},
        (∀ r ∈ R₁, r.mapLabel f ∈ R₂) →
        HasPropPath 𝒜 R₁ x a b → HasPropPath 𝒜 R₂ x (f a) (f b) :=
      fun hR hp => hp.mapLabel_of_mem f hR
    cases hd₁ with
    | leaf _ hfalse => exact False.elim hfalse
    | @id R₁ Γ₁ w₁ p _ =>
      rcases Λ₂ with ⟨R₂, Γ₂, v₂, A₂⟩
      dsimp only at hAeq; subst hAeq
      have hconcl : f w₁ = v₂ := hf.2.2.1
      have hmem : (⟨v₂, .atom p⟩ : LabeledFormula L P α) ∈ Γ₂ :=
        hconcl ▸ hf.2.1 w₁ (.atom p) (Multiset.mem_cons_self _ _)
      rcases Multiset.exists_cons_of_mem hmem with ⟨Γ₂', rfl⟩
      exact ⟨0, Nat.zero_le _, .id R₂ Γ₂' v₂ p hb₂⟩
    | @botL R₁ Γ₁ w₁ u₁ A₁ _ =>
      rcases Λ₂ with ⟨R₂, Γ₂, v₂, A₂⟩
      have hmem : (⟨f w₁, .bot⟩ : LabeledFormula L P α) ∈ Γ₂ :=
        hf.2.1 w₁ .bot (Multiset.mem_cons_self _ _)
      rcases Multiset.exists_cons_of_mem hmem with ⟨Γ₂', rfl⟩
      exact ⟨0, Nat.zero_le _, .botL R₂ Γ₂' (f w₁) v₂ A₂ hb₂⟩
    | @serD n' R₁ Γ₁ w₁ u₁ v₁ x A₁ hb₁ hser hfresh d' =>
      rcases hb₁ with ⟨E₁, hrels₁, _, _, _⟩
      rcases isBoundedSeq_of_boundedDerivAt d' with ⟨E₁', hrels₁', hdep₁', _, _⟩
      have hfacts := bounded_snoc_facts hrels₁ hrels₁' hdep₁' hfresh
      rcases hb₂ with ⟨E₂, hrels₂, hdep₂, hlbl₂, hforms₂⟩
      have hb₂' : IsBoundedSeq Λ₀ Λ₂ := ⟨E₂, hrels₂, hdep₂, hlbl₂, hforms₂⟩
      have hfw₁ := depth_map_le_of_isSeqMorphism hrels₁ hrels₂ hf w₁ hfacts.2.2.1
      rcases E₂.labels_finite.exists_notMem with ⟨u', hu'E₂⟩
      have hu'Λ₂ : u' ∉ Λ₂.labels := fun h => hu'E₂ (hlbl₂ h)
      let f' : L → L := Function.update f u₁ u'
      let Λ₂' : LabeledSequent L P α :=
        ⟨⟨f w₁, x, u'⟩ ::ₘ Λ₂.rels, Λ₂.ctx, Λ₂.conclLabel, Λ₂.conclForm⟩
      have hb₂_ext : IsBoundedSeq Λ₀ Λ₂' := by
        refine isBoundedSeq_snoc hb₂' fun E₂a hE₂a => ?_
        rcases E₂.depth_eq_of_rels_eq E₂a (hrels₂.trans hE₂a.symm) with ⟨hl_eq, hd_eq⟩
        exact ⟨hl_eq ▸ hfw₁.1, hl_eq ▸ hu'E₂,
          by rw [← hd_eq]; have := hfw₁.2; have := hfacts.2.2.2.2; omega⟩
      have hle' : BoundedLe Λ₀ ⟨⟨w₁, x, u₁⟩ ::ₘ R₁, Γ₁, v₁, A₁⟩ Λ₂' := by
        refine ⟨hAeq, f', ?_, ?_, ?_, ?_⟩
        · intro z hz; have hne : z ≠ u₁ := fun h => hfacts.2.1 (h ▸ hz); simp [f', hne, hf.1 z hz]
        · intro z B hmem
          have hne : z ≠ u₁ := fun h => hfresh (Or.inl (Or.inr ⟨⟨z, B⟩, hmem, h.symm⟩))
          simpa [f', hne] using hf.2.1 z B hmem
        · have hne : v₁ ≠ u₁ := fun h => hfresh (Or.inr (by simp [h]))
          simpa [f', hne] using hf.2.2.1
        · intro r hr
          rcases Multiset.mem_cons.mp hr with rfl | hr'
          · simp [relAtom_mapLabel_def, f', hfacts.2.2.2.1, Λ₂']
          · have hne_s : r.src ≠ u₁ := fun h => hfresh (Or.inl (Or.inl ⟨r, hr', Or.inl h.symm⟩))
            have hne_t : r.tgt ≠ u₁ := fun h => hfresh (Or.inl (Or.inl ⟨r, hr', Or.inr h.symm⟩))
            have hmap : r.mapLabel f' = r.mapLabel f := by
              cases r; simp [relAtom_mapLabel_def, f', hne_s, hne_t]
            rw [hmap]; exact Multiset.mem_cons_of_mem (hf.2.2.2 r hr')
      rcases ih n' (Nat.lt_succ_self _) hle' hb₂_ext d' with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .serD hb₂' hser hu'Λ₂ dk⟩
    | @orL n₁ n₂ R₁ Γ₁ w₁ u₁ B₁ B₂ C₁ _ d₁ d₂ =>
      rcases Λ₂ with ⟨R₂, Γ₂, v₂, A₂⟩
      have hmem : (⟨f w₁, B₁.or B₂⟩ : LabeledFormula L P α) ∈ Γ₂ :=
        hf.2.1 w₁ (B₁.or B₂) (Multiset.mem_cons_self _ _)
      rcases Multiset.exists_cons_of_mem hmem with ⟨Γ₂', rfl⟩
      have hbf := bounded_form_facts hb₂ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      have hb_ext₁ : IsBoundedSeq Λ₀ ⟨R₂, ⟨f w₁, B₁⟩ ::ₘ ⟨f w₁, B₁.or B₂⟩ ::ₘ Γ₂', v₂, A₂⟩ := by
        refine isBoundedSeq_cons_ctx hb₂ fun E₂ hE₂ => ?_
        have h := hbf E₂ hE₂; simp only [Formula.modalDepth_or] at h
        exact ⟨h.1,
          sufo_sub h.2.1 (by simp [Formula.self_mem_subformulaList]),
          by omega⟩
      have hb_ext₂ : IsBoundedSeq Λ₀ ⟨R₂, ⟨f w₁, B₂⟩ ::ₘ ⟨f w₁, B₁.or B₂⟩ ::ₘ Γ₂', v₂, A₂⟩ := by
        refine isBoundedSeq_cons_ctx hb₂ fun E₂ hE₂ => ?_
        have h := hbf E₂ hE₂; simp only [Formula.modalDepth_or] at h
        exact ⟨h.1,
          sufo_sub h.2.1 (by simp [Formula.self_mem_subformulaList]),
          by omega⟩
      have hle₁ : BoundedLe Λ₀ ⟨R₁, ⟨w₁, B₁⟩ ::ₘ Γ₁, u₁, C₁⟩
          ⟨R₂, ⟨f w₁, B₁⟩ ::ₘ ⟨f w₁, B₁.or B₂⟩ ::ₘ Γ₂', v₂, A₂⟩ := by
        refine ⟨hAeq, f, hf.1, fun z D hz => ?_, hf.2.2.1, hf.2.2.2⟩
        rcases Multiset.mem_cons.mp hz with h1 | hz'
        · cases h1; exact Multiset.mem_cons_self _ _
        · exact Multiset.mem_cons_of_mem (hf.2.1 z D (Multiset.mem_cons_of_mem hz'))
      have hle₂ : BoundedLe Λ₀ ⟨R₁, ⟨w₁, B₂⟩ ::ₘ Γ₁, u₁, C₁⟩
          ⟨R₂, ⟨f w₁, B₂⟩ ::ₘ ⟨f w₁, B₁.or B₂⟩ ::ₘ Γ₂', v₂, A₂⟩ := by
        refine ⟨hAeq, f, hf.1, fun z D hz => ?_, hf.2.2.1, hf.2.2.2⟩
        rcases Multiset.mem_cons.mp hz with h1 | hz'
        · cases h1; exact Multiset.mem_cons_self _ _
        · exact Multiset.mem_cons_of_mem (hf.2.1 z D (Multiset.mem_cons_of_mem hz'))
      rcases ih n₁ (by omega) hle₁ hb_ext₁ d₁ with ⟨k₁, hk₁, dk₁⟩
      rw [Multiset.cons_swap] at dk₁
      rcases bounded_left_invert_lt ih (.orLeft (f w₁) B₁ B₂) k₁ (by omega) trivial dk₁ with
        ⟨k₁', hk₁', dk₁'⟩
      rcases hctr_lt (m := k₁') (by omega) (by simpa using dk₁') with
        ⟨m₁, hm₁, dm₁⟩
      rcases ih n₂ (by omega) hle₂ hb_ext₂ d₂ with ⟨k₂, hk₂, dk₂⟩
      rw [Multiset.cons_swap] at dk₂
      rcases bounded_left_invert_lt ih (.orRight (f w₁) B₁ B₂) k₂ (by omega) trivial dk₂ with
        ⟨k₂', hk₂', dk₂'⟩
      rcases hctr_lt (m := k₂') (by omega) (by simpa using dk₂') with
        ⟨m₂, hm₂, dm₂⟩
      exact ⟨m₁ + m₂ + 1, by omega, .orL hb₂ dm₁ dm₂⟩
    | @orR₁ n' R₁ Γ₁ w₁ A₁ A₂ _ d' =>
      rcases Λ₂ with ⟨R₂, Γ₂, v₂, C₂⟩
      dsimp only at hAeq; subst hAeq
      have hbf := bounded_form_facts hb₂ (Multiset.mem_cons_self _ _)
      have hb_p : IsBoundedSeq Λ₀ ⟨R₂, Γ₂, v₂, A₁⟩ := by
        refine isBoundedSeq_replace_concl hb₂ fun E₂ hE₂ => ?_
        have h := hbf E₂ hE₂; simp only [Formula.modalDepth_or] at h
        exact ⟨h.1,
          sufo_sub h.2.1 (by simp [Formula.self_mem_subformulaList]),
          by omega⟩
      have hle' : BoundedLe Λ₀ ⟨R₁, Γ₁, w₁, A₁⟩ ⟨R₂, Γ₂, v₂, A₁⟩ :=
        ⟨rfl, f, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2⟩
      rcases ih n' (Nat.lt_succ_self _) hle' hb_p d' with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .orR₁ A₂ hb₂ dk⟩
    | @orR₂ n' R₁ Γ₁ w₁ A₁ A₂ _ d' =>
      rcases Λ₂ with ⟨R₂, Γ₂, v₂, C₂⟩
      dsimp only at hAeq; subst hAeq
      have hbf := bounded_form_facts hb₂ (Multiset.mem_cons_self _ _)
      have hb_p : IsBoundedSeq Λ₀ ⟨R₂, Γ₂, v₂, A₂⟩ := by
        refine isBoundedSeq_replace_concl hb₂ fun E₂ hE₂ => ?_
        have h := hbf E₂ hE₂; simp only [Formula.modalDepth_or] at h
        exact ⟨h.1,
          sufo_sub h.2.1 (by simp [Formula.self_mem_subformulaList]),
          by omega⟩
      have hle' : BoundedLe Λ₀ ⟨R₁, Γ₁, w₁, A₂⟩ ⟨R₂, Γ₂, v₂, A₂⟩ :=
        ⟨rfl, f, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2⟩
      rcases ih n' (Nat.lt_succ_self _) hle' hb_p d' with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .orR₂ A₁ hb₂ dk⟩
    | @andL n' R₁ Γ₁ w₁ u₁ B₁ B₂ C₁ _ d' =>
      rcases Λ₂ with ⟨R₂, Γ₂, v₂, A₂⟩
      have hmem : (⟨f w₁, B₁.and B₂⟩ : LabeledFormula L P α) ∈ Γ₂ :=
        hf.2.1 w₁ (B₁.and B₂) (Multiset.mem_cons_self _ _)
      rcases Multiset.exists_cons_of_mem hmem with ⟨Γ₂', rfl⟩
      have hbf := bounded_form_facts hb₂ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      have hb_ext₁ : IsBoundedSeq Λ₀ ⟨R₂, ⟨f w₁, B₂⟩ ::ₘ ⟨f w₁, B₁.and B₂⟩ ::ₘ Γ₂', v₂, A₂⟩ := by
        refine isBoundedSeq_cons_ctx hb₂ fun E₂ hE₂ => ?_
        have h := hbf E₂ hE₂; simp only [Formula.modalDepth_and] at h
        exact ⟨h.1,
          sufo_sub h.2.1 (by simp [Formula.self_mem_subformulaList]),
          by omega⟩
      have hb_ext : IsBoundedSeq Λ₀
          ⟨R₂, ⟨f w₁, B₁⟩ ::ₘ ⟨f w₁, B₂⟩ ::ₘ ⟨f w₁, B₁.and B₂⟩ ::ₘ Γ₂', v₂, A₂⟩ := by
        refine isBoundedSeq_cons_ctx hb_ext₁ fun E₂ hE₂ => ?_
        have h := hbf E₂ hE₂; simp only [Formula.modalDepth_and] at h
        exact ⟨h.1,
          sufo_sub h.2.1 (by simp [Formula.self_mem_subformulaList]),
          by omega⟩
      have hle' : BoundedLe Λ₀ ⟨R₁, ⟨w₁, B₁⟩ ::ₘ ⟨w₁, B₂⟩ ::ₘ Γ₁, u₁, C₁⟩
          ⟨R₂, ⟨f w₁, B₁⟩ ::ₘ ⟨f w₁, B₂⟩ ::ₘ ⟨f w₁, B₁.and B₂⟩ ::ₘ Γ₂', v₂, A₂⟩ := by
        refine ⟨hAeq, f, hf.1, fun z D hz => ?_, hf.2.2.1, hf.2.2.2⟩
        rcases Multiset.mem_cons.mp hz with h1 | hz'
        · cases h1; exact Multiset.mem_cons_self _ _
        · rcases Multiset.mem_cons.mp hz' with h2 | hz''
          · cases h2; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
          · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
              (hf.2.1 z D (Multiset.mem_cons_of_mem hz'')))
      rcases ih n' (Nat.lt_succ_self _) hle' hb_ext d' with ⟨k, hk, dk⟩
      have hperm : (⟨f w₁, B₁⟩ : LabeledFormula L P α) ::ₘ ⟨f w₁, B₂⟩ ::ₘ
          ⟨f w₁, B₁.and B₂⟩ ::ₘ Γ₂' =
          ⟨f w₁, B₁.and B₂⟩ ::ₘ ⟨f w₁, B₁⟩ ::ₘ ⟨f w₁, B₂⟩ ::ₘ Γ₂' := by
        rw [Multiset.cons_swap (⟨f w₁, B₂⟩ : LabeledFormula L P α) ⟨f w₁, B₁.and B₂⟩,
          Multiset.cons_swap (⟨f w₁, B₁⟩ : LabeledFormula L P α) ⟨f w₁, B₁.and B₂⟩]
      rw [hperm] at dk
      rcases bounded_left_invert_lt ih (.andBoth (f w₁) B₁ B₂) k (by omega) trivial dk with
        ⟨k', hk', dk'⟩
      have hle_ctr : BoundedLe Λ₀
          ⟨R₂, (⟨f w₁, B₁⟩ ::ₘ {⟨f w₁, B₂⟩}) + (⟨f w₁, B₁⟩ ::ₘ ⟨f w₁, B₂⟩ ::ₘ Γ₂'), v₂, A₂⟩
          ⟨R₂, ⟨f w₁, B₁⟩ ::ₘ ⟨f w₁, B₂⟩ ::ₘ Γ₂', v₂, A₂⟩ := by
        refine ⟨rfl, id, fun _ _ => rfl, fun z D hz => ?_, rfl, fun r hr => by cases r; exact hr⟩
        rcases Multiset.mem_add.mp hz with h1 | h2
        · rcases Multiset.mem_cons.mp h1 with h1' | h1''
          · cases h1'; exact Multiset.mem_cons_self _ _
          · rcases Multiset.mem_singleton.mp h1'' with h1'''
            cases h1'''; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
        · exact h2
      have hb_prem : IsBoundedSeq Λ₀ ⟨R₂, ⟨f w₁, B₁⟩ ::ₘ ⟨f w₁, B₂⟩ ::ₘ Γ₂', v₂, A₂⟩ := by
        rw [hperm] at hb_ext; exact isBoundedSeq_erase_ctx hb_ext
      rcases ih k' (by omega) hle_ctr hb_prem (by simpa using dk') with
        ⟨m, hm, dm⟩
      exact ⟨m + 1, by omega, .andL hb₂ dm⟩
    | @andR n₁ n₂ R₁ Γ₁ w₁ A₁ A₂ _ d₁ d₂ =>
      rcases Λ₂ with ⟨R₂, Γ₂, v₂, C₂⟩
      dsimp only at hAeq; subst hAeq
      have hbf := bounded_form_facts hb₂ (Multiset.mem_cons_self _ _)
      have hb_p₁ : IsBoundedSeq Λ₀ ⟨R₂, Γ₂, v₂, A₁⟩ := by
        refine isBoundedSeq_replace_concl hb₂ fun E₂ hE₂ => ?_
        have h := hbf E₂ hE₂; simp only [Formula.modalDepth_and] at h
        exact ⟨h.1,
          sufo_sub h.2.1 (by simp [Formula.self_mem_subformulaList]),
          by omega⟩
      have hb_p₂ : IsBoundedSeq Λ₀ ⟨R₂, Γ₂, v₂, A₂⟩ := by
        refine isBoundedSeq_replace_concl hb₂ fun E₂ hE₂ => ?_
        have h := hbf E₂ hE₂; simp only [Formula.modalDepth_and] at h
        exact ⟨h.1,
          sufo_sub h.2.1 (by simp [Formula.self_mem_subformulaList]),
          by omega⟩
      have hle₁ : BoundedLe Λ₀ ⟨R₁, Γ₁, w₁, A₁⟩ ⟨R₂, Γ₂, v₂, A₁⟩ :=
        ⟨rfl, f, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2⟩
      have hle₂ : BoundedLe Λ₀ ⟨R₁, Γ₁, w₁, A₂⟩ ⟨R₂, Γ₂, v₂, A₂⟩ :=
        ⟨rfl, f, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2⟩
      rcases ih n₁ (by omega) hle₁ hb_p₁ d₁ with ⟨k₁, hk₁, dk₁⟩
      rcases ih n₂ (by omega) hle₂ hb_p₂ d₂ with ⟨k₂, hk₂, dk₂⟩
      exact ⟨k₁ + k₂ + 1, by omega, .andR hb₂ dk₁ dk₂⟩
    | @impL n₁ n₂ R₁ Γ₁ w₁ u₁ B₁ B₂ C₁ _ d₁ d₂ =>
      rcases Λ₂ with ⟨R₂, Γ₂, v₂, A₂⟩
      have hmem : (⟨f w₁, B₁.imp B₂⟩ : LabeledFormula L P α) ∈ Γ₂ :=
        hf.2.1 w₁ (B₁.imp B₂) (Multiset.mem_cons_self _ _)
      rcases Multiset.exists_cons_of_mem hmem with ⟨Γ₂', rfl⟩
      have hbf := bounded_form_facts hb₂ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      have hb_p₁ : IsBoundedSeq Λ₀ ⟨R₂, ⟨f w₁, B₁.imp B₂⟩ ::ₘ Γ₂', f w₁, B₁⟩ := by
        refine isBoundedSeq_replace_concl hb₂ fun E₂ hE₂ => ?_
        have h := hbf E₂ hE₂; simp only [Formula.modalDepth_imp] at h
        exact ⟨h.1,
          sufo_sub h.2.1 (by simp [Formula.self_mem_subformulaList]),
          by omega⟩
      have hb_ext₂ : IsBoundedSeq Λ₀ ⟨R₂, ⟨f w₁, B₂⟩ ::ₘ ⟨f w₁, B₁.imp B₂⟩ ::ₘ Γ₂', v₂, A₂⟩ := by
        refine isBoundedSeq_cons_ctx hb₂ fun E₂ hE₂ => ?_
        have h := hbf E₂ hE₂; simp only [Formula.modalDepth_imp] at h
        exact ⟨h.1,
          sufo_sub h.2.1 (by simp [Formula.self_mem_subformulaList]),
          by omega⟩
      have hle₁ : BoundedLe Λ₀ ⟨R₁, ⟨w₁, B₁.imp B₂⟩ ::ₘ Γ₁, w₁, B₁⟩
          ⟨R₂, ⟨f w₁, B₁.imp B₂⟩ ::ₘ Γ₂', f w₁, B₁⟩ :=
        ⟨rfl, f, hf.1, hf.2.1, rfl, hf.2.2.2⟩
      have hle₂ : BoundedLe Λ₀ ⟨R₁, ⟨w₁, B₂⟩ ::ₘ Γ₁, u₁, C₁⟩
          ⟨R₂, ⟨f w₁, B₂⟩ ::ₘ ⟨f w₁, B₁.imp B₂⟩ ::ₘ Γ₂', v₂, A₂⟩ := by
        refine ⟨hAeq, f, hf.1, fun z D hz => ?_, hf.2.2.1, hf.2.2.2⟩
        rcases Multiset.mem_cons.mp hz with h1 | hz'
        · cases h1; exact Multiset.mem_cons_self _ _
        · exact Multiset.mem_cons_of_mem (hf.2.1 z D (Multiset.mem_cons_of_mem hz'))
      rcases ih n₁ (by omega) hle₁ hb_p₁ d₁ with ⟨k₁, hk₁, dk₁⟩
      rcases ih n₂ (by omega) hle₂ hb_ext₂ d₂ with ⟨k₂, hk₂, dk₂⟩
      rw [Multiset.cons_swap] at dk₂
      rcases bounded_left_invert_lt ih (.impRight (f w₁) B₁ B₂) k₂ (by omega) trivial dk₂ with
        ⟨k₂', hk₂', dk₂'⟩
      rcases hctr_lt (m := k₂') (by omega) (by simpa using dk₂') with
        ⟨m₂, hm₂, dm₂⟩
      exact ⟨k₁ + m₂ + 1, by omega, .impL hb₂ dk₁ dm₂⟩
    | @impR n' R₁ Γ₁ w₁ A₁ A₂ _ d' =>
      rcases Λ₂ with ⟨R₂, Γ₂, v₂, C₂⟩
      dsimp only at hAeq; subst hAeq
      have hbf := bounded_form_facts hb₂ (Multiset.mem_cons_self _ _)
      have hb_p₁ : IsBoundedSeq Λ₀ ⟨R₂, ⟨v₂, A₁⟩ ::ₘ Γ₂, v₂, A₁.imp A₂⟩ := by
        refine isBoundedSeq_cons_ctx hb₂ fun E₂ hE₂ => ?_
        have h := hbf E₂ hE₂; simp only [Formula.modalDepth_imp] at h
        exact ⟨h.1,
          sufo_sub h.2.1 (by simp [Formula.self_mem_subformulaList]),
          by omega⟩
      have hb_p : IsBoundedSeq Λ₀ ⟨R₂, ⟨v₂, A₁⟩ ::ₘ Γ₂, v₂, A₂⟩ := by
        refine isBoundedSeq_replace_concl hb_p₁ fun E₂ hE₂ => ?_
        have h := hbf E₂ hE₂; simp only [Formula.modalDepth_imp] at h
        exact ⟨h.1,
          sufo_sub h.2.1 (by simp [Formula.self_mem_subformulaList]),
          by omega⟩
      have hle' : BoundedLe Λ₀ ⟨R₁, ⟨w₁, A₁⟩ ::ₘ Γ₁, w₁, A₂⟩ ⟨R₂, ⟨v₂, A₁⟩ ::ₘ Γ₂, v₂, A₂⟩ := by
        refine ⟨rfl, f, hf.1, fun z D hz => ?_, hf.2.2.1, hf.2.2.2⟩
        rcases Multiset.mem_cons.mp hz with h1 | hz'
        · cases h1; exact hf.2.2.1 ▸ Multiset.mem_cons_self _ _
        · exact Multiset.mem_cons_of_mem (hf.2.1 z D hz')
      rcases ih n' (Nat.lt_succ_self _) hle' hb_p d' with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .impR hb₂ dk⟩
    | @diaL n' R₁ Γ₁ w₁ u₁ v₁ x B₀ C₁ hb₁ hfresh d' =>
      rcases Λ₂ with ⟨R₂, Γ₂, v₂, A₂⟩
      have hmem : (⟨f w₁, B₀.dia x⟩ : LabeledFormula L P α) ∈ Γ₂ :=
        hf.2.1 w₁ (B₀.dia x) (Multiset.mem_cons_self _ _)
      rcases Multiset.exists_cons_of_mem hmem with ⟨Γ₂', rfl⟩
      rcases hb₁ with ⟨E₁, hrels₁, _, _, _⟩
      rcases isBoundedSeq_of_boundedDerivAt d' with ⟨E₁', hrels₁', hdep₁', _, _⟩
      have hfacts := bounded_snoc_facts hrels₁ hrels₁' hdep₁' hfresh
      rcases hb₂ with ⟨E₂, hrels₂, hdep₂, hlbl₂, hforms₂⟩
      have hb₂' : IsBoundedSeq Λ₀ ⟨R₂, ⟨f w₁, B₀.dia x⟩ ::ₘ Γ₂', v₂, A₂⟩ :=
        ⟨E₂, hrels₂, hdep₂, hlbl₂, hforms₂⟩
      have hfw₁ := depth_map_le_of_isSeqMorphism hrels₁ hrels₂ hf w₁ hfacts.2.2.1
      rcases E₂.labels_finite.exists_notMem with ⟨u', hu'E₂⟩
      have hu'Λ₂ : u' ∉ (LabeledSequent.mk R₂ (⟨f w₁, B₀.dia x⟩ ::ₘ Γ₂') v₂ A₂).labels :=
        fun h => hu'E₂ (hlbl₂ h)
      have hb₂_snoc : IsBoundedSeq Λ₀
          ⟨⟨f w₁, x, u'⟩ ::ₘ R₂, ⟨f w₁, B₀.dia x⟩ ::ₘ Γ₂', v₂, A₂⟩ := by
        refine isBoundedSeq_snoc hb₂' fun E₂a hE₂a => ?_
        rcases E₂.depth_eq_of_rels_eq E₂a (hrels₂.trans hE₂a.symm) with ⟨hl_eq, hd_eq⟩
        exact ⟨hl_eq ▸ hfw₁.1, hl_eq ▸ hu'E₂,
          by rw [← hd_eq]; have := hfw₁.2; have := hfacts.2.2.2.2; omega⟩
      have hbf := hforms₂ ⟨f w₁, B₀.dia x⟩ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      simp only [Formula.modalDepth_dia] at hbf
      have hb₂_ext : IsBoundedSeq Λ₀
          ⟨⟨f w₁, x, u'⟩ ::ₘ R₂, ⟨u', B₀⟩ ::ₘ ⟨f w₁, B₀.dia x⟩ ::ₘ Γ₂', v₂, A₂⟩ := by
        refine isBoundedSeq_cons_ctx hb₂_snoc fun E₂a hE₂a => ?_
        let E₂s := E₂.snoc (f w₁) x u' hfw₁.1 hu'E₂
        have hrels_eq : E₂s.rels = E₂a.rels := by
          change ⟨f w₁, x, u'⟩ ::ₘ E₂.rels = E₂a.rels; rw [hrels₂, hE₂a]
        rcases E₂s.depth_eq_of_rels_eq E₂a hrels_eq with ⟨hl_eq, hd_eq⟩
        refine ⟨hl_eq ▸ Set.mem_insert u' _,
          sufo_sub hbf.1 (by simp [Formula.self_mem_subformulaList]), ?_⟩
        rw [← hd_eq, E₂.depth_snoc_self]
        omega
      let f' : L → L := Function.update f u₁ u'
      have hle' : BoundedLe Λ₀ ⟨⟨w₁, x, u₁⟩ ::ₘ R₁, ⟨u₁, B₀⟩ ::ₘ Γ₁, v₁, C₁⟩
          ⟨⟨f w₁, x, u'⟩ ::ₘ R₂, ⟨u', B₀⟩ ::ₘ ⟨f w₁, B₀.dia x⟩ ::ₘ Γ₂', v₂, A₂⟩ := by
        refine ⟨hAeq, f', ?_, ?_, ?_, ?_⟩
        · intro z hz; have hne : z ≠ u₁ := fun h => hfacts.2.1 (h ▸ hz); simp [f', hne, hf.1 z hz]
        · intro z D hmem'
          rcases Multiset.mem_cons.mp hmem' with h1 | hmem''
          · cases h1; simp [f']
          · have hne : z ≠ u₁ := fun h =>
              hfresh (Or.inl (Or.inr ⟨⟨z, D⟩, Multiset.mem_cons_of_mem hmem'', h.symm⟩))
            simp only [f', Function.update_of_ne hne]
            exact Multiset.mem_cons_of_mem (hf.2.1 z D (Multiset.mem_cons_of_mem hmem''))
        · have hne : v₁ ≠ u₁ := fun h => hfresh (Or.inr (by simp [h]))
          simpa [f', hne] using hf.2.2.1
        · intro r hr
          rcases Multiset.mem_cons.mp hr with rfl | hr'
          · simp [relAtom_mapLabel_def, f', hfacts.2.2.2.1]
          · have hne_s : r.src ≠ u₁ := fun h => hfresh (Or.inl (Or.inl ⟨r, hr', Or.inl h.symm⟩))
            have hne_t : r.tgt ≠ u₁ := fun h => hfresh (Or.inl (Or.inl ⟨r, hr', Or.inr h.symm⟩))
            have hmap : r.mapLabel f' = r.mapLabel f := by
              cases r; simp [relAtom_mapLabel_def, f', hne_s, hne_t]
            rw [hmap]; exact Multiset.mem_cons_of_mem (hf.2.2.2 r hr')
      rcases ih n' (Nat.lt_succ_self _) hle' hb₂_ext d' with ⟨k, hk, dk⟩
      rw [Multiset.cons_swap] at dk
      rcases bounded_left_invert_lt ih (.diaInto (f w₁) u' x B₀) k (by omega)
          (Multiset.mem_cons_self _ _) dk with ⟨k', hk', dk'⟩
      rcases hctr_lt (m := k') (by omega) (by simpa using dk') with
        ⟨m, hm, dm⟩
      exact ⟨m + 1, by omega, .diaL hb₂' hu'Λ₂ dm⟩
    | @boxR n' R₁ Γ₁ w₁ u₁ x B₀ hb₁ hfresh d' =>
      rcases Λ₂ with ⟨R₂, Γ₂, v₂, C₂⟩
      dsimp only at hAeq; subst hAeq
      have hconcl : f w₁ = v₂ := hf.2.2.1
      rcases hb₁ with ⟨E₁, hrels₁, _, _, _⟩
      rcases isBoundedSeq_of_boundedDerivAt d' with ⟨E₁', hrels₁', hdep₁', _, _⟩
      have hfacts := bounded_snoc_facts hrels₁ hrels₁' hdep₁' hfresh
      rcases hb₂ with ⟨E₂, hrels₂, hdep₂, hlbl₂, hforms₂⟩
      have hb₂' : IsBoundedSeq Λ₀ ⟨R₂, Γ₂, v₂, B₀.box x⟩ :=
        ⟨E₂, hrels₂, hdep₂, hlbl₂, hforms₂⟩
      have hfv₂ : v₂ ∈ E₂.labels ∧ E₂.depth v₂ ≤ E₁.depth w₁ := by
        rw [← hconcl]; exact depth_map_le_of_isSeqMorphism hrels₁ hrels₂ hf w₁ hfacts.2.2.1
      rcases E₂.labels_finite.exists_notMem with ⟨u', hu'E₂⟩
      have hu'Λ₂ : u' ∉ (LabeledSequent.mk R₂ Γ₂ v₂ (B₀.box x)).labels := fun h => hu'E₂ (hlbl₂ h)
      have hb₂_snoc : IsBoundedSeq Λ₀ ⟨⟨v₂, x, u'⟩ ::ₘ R₂, Γ₂, v₂, B₀.box x⟩ := by
        refine isBoundedSeq_snoc hb₂' fun E₂a hE₂a => ?_
        rcases E₂.depth_eq_of_rels_eq E₂a (hrels₂.trans hE₂a.symm) with ⟨hl_eq, hd_eq⟩
        exact ⟨hl_eq ▸ hfv₂.1, hl_eq ▸ hu'E₂,
          by rw [← hd_eq]; have := hfv₂.2; have := hfacts.2.2.2.2; omega⟩
      have hbf := hforms₂ ⟨v₂, B₀.box x⟩ (Multiset.mem_cons_self _ _)
      simp only [Formula.modalDepth_box] at hbf
      have hb₂_p : IsBoundedSeq Λ₀ ⟨⟨v₂, x, u'⟩ ::ₘ R₂, Γ₂, u', B₀⟩ := by
        refine isBoundedSeq_replace_concl hb₂_snoc fun E₂a hE₂a => ?_
        let E₂s := E₂.snoc v₂ x u' hfv₂.1 hu'E₂
        have hrels_eq : E₂s.rels = E₂a.rels := by
          change ⟨v₂, x, u'⟩ ::ₘ E₂.rels = E₂a.rels; rw [hrels₂, hE₂a]
        rcases E₂s.depth_eq_of_rels_eq E₂a hrels_eq with ⟨hl_eq, hd_eq⟩
        refine ⟨hl_eq ▸ Set.mem_insert u' _,
          sufo_sub hbf.1 (by simp [Formula.self_mem_subformulaList]), ?_⟩
        rw [← hd_eq, E₂.depth_snoc_self]
        omega
      let f' : L → L := Function.update f u₁ u'
      have hle' : BoundedLe Λ₀ ⟨⟨w₁, x, u₁⟩ ::ₘ R₁, Γ₁, u₁, B₀⟩
          ⟨⟨v₂, x, u'⟩ ::ₘ R₂, Γ₂, u', B₀⟩ := by
        refine ⟨rfl, f', ?_, ?_, by simp [f'], ?_⟩
        · intro z hz; have hne : z ≠ u₁ := fun h => hfacts.2.1 (h ▸ hz); simp [f', hne, hf.1 z hz]
        · intro z D hmem
          have hne : z ≠ u₁ := fun h => hfresh (Or.inl (Or.inr ⟨⟨z, D⟩, hmem, h.symm⟩))
          simpa [f', hne] using hf.2.1 z D hmem
        · intro r hr
          rcases Multiset.mem_cons.mp hr with rfl | hr'
          · simp only [relAtom_mapLabel_def, f', Function.update_of_ne hfacts.2.2.2.1,
              Function.update_self, hconcl]
            exact Multiset.mem_cons_self _ _
          · have hne_s : r.src ≠ u₁ := fun h => hfresh (Or.inl (Or.inl ⟨r, hr', Or.inl h.symm⟩))
            have hne_t : r.tgt ≠ u₁ := fun h => hfresh (Or.inl (Or.inl ⟨r, hr', Or.inr h.symm⟩))
            have hmap : r.mapLabel f' = r.mapLabel f := by
              cases r; simp [relAtom_mapLabel_def, f', hne_s, hne_t]
            rw [hmap]; exact Multiset.mem_cons_of_mem (hf.2.2.2 r hr')
      rcases ih n' (Nat.lt_succ_self _) hle' hb₂_p d' with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .boxR hb₂' hu'Λ₂ dk⟩
    | @propDia n' R₁ Γ₁ w₁ u₁ x B₀ hb₁ hp d' =>
      rcases Λ₂ with ⟨R₂, Γ₂, v₂, C₂⟩
      dsimp only at hAeq; subst hAeq
      have hconcl : f w₁ = v₂ := hf.2.2.1
      have hp₂ : HasPropPath 𝒜 R₂ x v₂ (f u₁) := hconcl ▸ hpath_map hf.2.2.2 hp
      rcases hb₁ with ⟨E₁, hrels₁, _, _, _⟩
      rcases isBoundedSeq_of_boundedDerivAt d' with ⟨E₁', hrels₁', _, hlbl₁', hforms₁'⟩
      rcases E₁.depth_eq_of_rels_eq E₁' (hrels₁.trans hrels₁'.symm) with ⟨hl_eq₁, hd_eq₁⟩
      have hu₁E₁ : u₁ ∈ E₁.labels := hl_eq₁ ▸ hlbl₁' (Or.inr rfl)
      have hbf₁' := hforms₁' ⟨u₁, B₀⟩ (Multiset.mem_cons_self _ _)
      dsimp only at hbf₁'
      have hb_p : IsBoundedSeq Λ₀ ⟨R₂, Γ₂, f u₁, B₀⟩ := by
        refine isBoundedSeq_replace_concl hb₂ fun E₂ hE₂ => ?_
        have hfu₁ := depth_map_le_of_isSeqMorphism hrels₁ hE₂ hf u₁ hu₁E₁
        exact ⟨hfu₁.1, hbf₁'.1, by have := hfu₁.2; have := hd_eq₁ u₁; have := hbf₁'.2; omega⟩
      have hle' : BoundedLe Λ₀ ⟨R₁, Γ₁, u₁, B₀⟩ ⟨R₂, Γ₂, f u₁, B₀⟩ :=
        ⟨rfl, f, hf.1, hf.2.1, rfl, hf.2.2.2⟩
      rcases ih n' (Nat.lt_succ_self _) hle' hb_p d' with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .propDia hb₂ hp₂ dk⟩
    | @propBox n' R₁ Γ₁ w₁ u₁ v₁ x B₀ C₁ hb₁ hp d' =>
      rcases Λ₂ with ⟨R₂, Γ₂, v₂, A₂⟩
      have hmem : (⟨f w₁, B₀.box x⟩ : LabeledFormula L P α) ∈ Γ₂ :=
        hf.2.1 w₁ (B₀.box x) (Multiset.mem_cons_self _ _)
      rcases Multiset.exists_cons_of_mem hmem with ⟨Γ₂', rfl⟩
      have hp₂ : HasPropPath 𝒜 R₂ x (f w₁) (f u₁) := hpath_map hf.2.2.2 hp
      rcases hb₁ with ⟨E₁, hrels₁, _, _, _⟩
      rcases isBoundedSeq_of_boundedDerivAt d' with ⟨E₁', hrels₁', _, hlbl₁', hforms₁'⟩
      rcases E₁.depth_eq_of_rels_eq E₁' (hrels₁.trans hrels₁'.symm) with ⟨hl_eq₁, hd_eq₁⟩
      have hu₁E₁ : u₁ ∈ E₁.labels := hl_eq₁ ▸ hlbl₁' (Or.inl (Or.inr
        ⟨⟨u₁, B₀⟩, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), rfl⟩))
      have hbf₁' := hforms₁' ⟨u₁, B₀⟩
        (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
      dsimp only at hbf₁'
      have hb_p : IsBoundedSeq Λ₀ ⟨R₂, ⟨f w₁, B₀.box x⟩ ::ₘ ⟨f u₁, B₀⟩ ::ₘ Γ₂', v₂, A₂⟩ := by
        rw [Multiset.cons_swap]
        refine isBoundedSeq_cons_ctx hb₂ fun E₂ hE₂ => ?_
        have hfu₁ := depth_map_le_of_isSeqMorphism hrels₁ hE₂ hf u₁ hu₁E₁
        exact ⟨hfu₁.1, hbf₁'.1, by have := hfu₁.2; have := hd_eq₁ u₁; have := hbf₁'.2; omega⟩
      have hle' : BoundedLe Λ₀ ⟨R₁, ⟨w₁, B₀.box x⟩ ::ₘ ⟨u₁, B₀⟩ ::ₘ Γ₁, v₁, C₁⟩
          ⟨R₂, ⟨f w₁, B₀.box x⟩ ::ₘ ⟨f u₁, B₀⟩ ::ₘ Γ₂', v₂, A₂⟩ := by
        refine ⟨hAeq, f, hf.1, fun z D hz => ?_, hf.2.2.1, hf.2.2.2⟩
        rcases Multiset.mem_cons.mp hz with h1 | hz'
        · cases h1; exact Multiset.mem_cons_self _ _
        · rcases Multiset.mem_cons.mp hz' with h2 | hz''
          · cases h2; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
          · have h3 := hf.2.1 z D (Multiset.mem_cons_of_mem hz'')
            rcases Multiset.mem_cons.mp h3 with h3' | h3''
            · exact h3' ▸ Multiset.mem_cons_self _ _
            · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h3'')
      rcases ih n' (Nat.lt_succ_self _) hle' hb_p d' with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .propBox hb₂ hp₂ dk⟩

end Papers.arxiv_2210_17139
