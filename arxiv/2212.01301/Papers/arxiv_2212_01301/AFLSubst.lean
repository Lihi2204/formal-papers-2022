module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar H. Ibarra, Ian McQuillan,
   "Semilinearity of Families of Languages", arXiv:2212.01301, https://arxiv.org/abs/2212.01301,
   DOI: https://doi.org/10.1142/S0129054120420095. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01301.AFL

/-!
# Regular Substitutions and Semilinearity of Full AFL Closures (Lemma 2)

This module proves Ginsburg's characterization (Corollary 2, Section 3.4 of Ginsburg 1975) that
for any full trio `ℱ`, the full AFL closure `F̂(ℱ)` is contained in regular substitutions of
`ℱ ⊔ Reg`, and deduces **Lemma 2** (`main.tex:425`): if `ℱ` is a semilinear full
trio, then `F̂(ℱ)` is semilinear.

## Main definitions

- `regSubstFamily`: substitution of languages from `ℱ` into regular languages (`Sub(Reg, ℱ)`).

## Main results

- `isFullAFL_regSubstFamily_sup_reg`: `Sub(Reg, ℱ ⊔ Reg)` is a full AFL for any full trio `ℱ`.
- `aflClosure_le_regSubstFamily`: `F̂(ℱ) ≤ Sub(Reg, ℱ ⊔ Reg)` (Ginsburg 1975, Cor. 2, §3.4).
- `lemma2_aflClosure_semilinear`: **Lemma 2** (`main.tex:425`).
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata

/-- Substitution of languages from `ℱ` into regular languages (`Sub(Reg, ℱ)`). -/
def regSubstFamily (ℱ : LanguageFamily) : LanguageFamily :=
  ⟨fun β _ =>
    { L | ∃ (α : Type) (_ : Finite α) (R : Language α) (τ : α → Language β),
      R.IsRegular ∧ (∀ a, τ a ∈ ℱ.mem β) ∧ L = langSubst τ R }⟩

theorem mem_regSubstFamily_iff {ℱ : LanguageFamily} {β : Type} [Finite β] {L : Language β} :
    L ∈ (regSubstFamily ℱ).mem β ↔
      ∃ (α : Type) (_ : Finite α) (R : Language α) (τ : α → Language β),
        R.IsRegular ∧ (∀ a, τ a ∈ ℱ.mem β) ∧ L = langSubst τ R := Iff.rfl

/-- For any full trio `ℱ`, `Sub(Reg, ℱ ⊔ Reg)` is a full AFL containing `ℱ`
(Ginsburg 1975, Cor. 2, §3.4). -/
theorem isFullAFL_regSubstFamily_sup_reg {ℱ : LanguageFamily} (hℱ : IsFullTrio ℱ) :
    IsFullAFL (regSubstFamily (ℱ ⊔ regFamily)) := by
  have hsup_trio : IsFullTrio (ℱ ⊔ regFamily) :=
    { hom := isHomClosed_iff.mpr fun hL h => LanguageFamily.mem_sup.mpr <|
        (LanguageFamily.mem_sup.mp hL).elim
          (fun h1 => Or.inl (isHomClosed_iff.mp hℱ.hom h1 h))
          (fun h2 => Or.inr (mem_regFamily_iff.mpr
            (isRegular_image_hom (mem_regFamily_iff.mp h2) h)))
      invHom := fun hL h => LanguageFamily.mem_sup.mpr <|
        (LanguageFamily.mem_sup.mp hL).elim (fun h1 => Or.inl (hℱ.invHom h1 h))
          (fun h2 => Or.inr (mem_regFamily_iff.mpr
            (IsRegular.preimage h (mem_regFamily_iff.mp h2))))
      interReg := fun hL hR => LanguageFamily.mem_sup.mpr <|
        (LanguageFamily.mem_sup.mp hL).elim (fun h1 => Or.inl (hℱ.interReg h1 hR))
          (fun h2 => Or.inr (mem_regFamily_iff.mpr
            (IsRegular.inf (mem_regFamily_iff.mp h2) hR))) }
  have hsubst_map : ∀ {α₁ α₂ β : Type} (f : α₁ → α₂) (τ : α₂ → Language β) (R : Language α₁),
      langSubst τ (R.image (Language.Hom.lift fun a => [f a])) = langSubst (τ ∘ f) R := by
    intro α₁ α₂ β f τ R
    let fH : Language.Hom α₁ α₂ := Language.Hom.lift fun a => [f a]
    have hw : ∀ u : List α₁, wordSubst τ (fH u) = wordSubst (τ ∘ f) u := by
      intro u; induction u with
      | nil => simp [wordSubst_nil]
      | cons a u ih =>
        rw [Language.Hom.map_cons, wordSubst_cons, ← ih]
        simp [fH, Language.Hom.lift_eq_flatMap, wordSubst_cons]
    ext y; simp only [mem_langSubst, Language.mem_image]
    exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, hy⟩ => ⟨u, hu, by rwa [← hw u]⟩,
      fun ⟨u, hu, hy⟩ => ⟨fH u, ⟨u, hu, rfl⟩, by rwa [hw u]⟩⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- Homomorphism
    rw [isHomClosed_iff]
    rintro β γ _ _ L ⟨α, hα, R, τ, hR, hτ, rfl⟩ h
    refine ⟨α, hα, R, fun a => (τ a).image h, hR,
      fun a => isHomClosed_iff.mp hsup_trio.hom (hτ a) h, ?_⟩
    exact langSubst_image_hom τ h R
  · -- Inverse homomorphism (2-mode NFA construction)
    rintro γ β _ _ L ⟨α, hα, R, τ, hR, hτ, rfl⟩ h
    classical
    obtain ⟨Q, hQfin, na, hna⟩ := IsRegular.iff_nfa.mp hR
    have : Fintype γ := Fintype.ofFinite γ
    -- Finite set of all contiguous factors (substrings) of `h [c]` for `c : γ`.
    let Fset : Finset (List β) :=
      Finset.univ.biUnion fun c : γ =>
        (Finset.range ((h [c]).length + 1)).biUnion fun i =>
          (Finset.range ((h [c]).length + 1)).image fun j => ((h [c]).drop i).take j
    let Fset' : Finset (List β) := insert [] Fset
    let F : Type := { w : List β // w ∈ Fset' }
    have : Finite F := inferInstance
    let fNil : F := ⟨[], Finset.mem_insert_self _ _⟩
    let α' : Type := (F × α × F) ⊕ γ
    have : Finite α' := inferInstance
    let τ' : α' → Language γ := fun
      | Sum.inl (p, a, s) => (wordRQuot (wordLQuot p.1 (τ a)) s.1).preimage h
      | Sum.inr c => {[c]}
    have hτ' : ∀ x : α', τ' x ∈ (ℱ ⊔ regFamily).mem γ := by
      rintro (⟨p, a, s⟩ | c)
      · exact hsup_trio.invHom (hsup_trio.mem_wordRQuot (hsup_trio.mem_wordLQuot (hτ a) p.1) s.1) h
      · exact LanguageFamily.mem_sup.mpr (Or.inr (mem_regFamily_iff.mpr (IsRegular.char c)))
    -- Two-mode NFA over `α'` with states `Q × (F ⊕ F)` (`inl p` = ready with suffix `p`,
    -- `inr s` = expecting next `letter c` starting with prefix `s`).
    let na' : NA.FinAcc (Q × (F ⊕ F)) α' :=
      { Tr := fun st x st' =>
          match st.2, x with
          | Sum.inl p, Sum.inl (p', a, s) =>
              p' = p ∧ na.Tr st.1 a st'.1 ∧
              (st'.2 = Sum.inr s ∨ (s.1 = [] ∧ st'.2 = Sum.inl fNil))
          | Sum.inl p, Sum.inr c =>
              p.1 = [] ∧
              ∃ (p' : F), st'.2 = Sum.inl p' ∧
                ∃ (u : List α), na.MTr st.1 u st'.1 ∧ ∃ mid ∈ wordSubst τ u, mid ++ p'.1 = h [c]
          | Sum.inr s, Sum.inr c =>
              ∃ (p' : F), st'.2 = Sum.inl p' ∧
                ∃ (u : List α), na.MTr st.1 u st'.1 ∧
                  ∃ mid ∈ wordSubst τ u, s.1 ++ mid ++ p'.1 = h [c]
          | Sum.inr _, Sum.inl _ => False
        start := { st | st.1 ∈ na.start ∧ st.2 = Sum.inl fNil }
        accept := { st | st.1 ∈ na.accept ∧ st.2 = Sum.inl fNil } }
    have hR'_reg : (Acceptor.language na').IsRegular :=
      IsRegular.iff_nfa.mpr ⟨Q × (F ⊕ F), inferInstance, na', rfl⟩
    refine ⟨α', inferInstance, Acceptor.language na', τ', hR'_reg, hτ', ?_⟩
    -- Soundness & Completeness of the 2-mode NFA!
    have hsound : ∀ (z : List α') (st₁ st₂ : Q × (F ⊕ F)) (w : List γ),
        na'.MTr st₁ z st₂ → w ∈ wordSubst τ' z →
        match st₁.2, st₂.2 with
        | Sum.inl p₁, Sum.inl p₂ =>
            ∃ u : List α, na.MTr st₁.1 u st₂.1 ∧ ∃ x ∈ wordSubst τ u, p₁.1 ++ h w = x ++ p₂.1
        | Sum.inl p₁, Sum.inr s₂ =>
            ∃ u : List α, na.MTr st₁.1 u st₂.1 ∧ ∃ x ∈ wordSubst τ u, p₁.1 ++ h w ++ s₂.1 = x
        | Sum.inr s₁, Sum.inl p₂ =>
            ∃ u : List α, na.MTr st₁.1 u st₂.1 ∧ ∃ x ∈ wordSubst τ u, s₁.1 ++ x ++ p₂.1 = h w
        | Sum.inr s₁, Sum.inr s₂ =>
            ∃ u : List α, na.MTr st₁.1 u st₂.1 ∧ ∃ x ∈ wordSubst τ u, s₁.1 ++ x = h w ++ s₂.1 := by
      intro z
      induction z with
      | nil =>
        intro st₁ st₂ w hm hw
        have hst := hm.nil_eq
        subst hst
        rw [wordSubst_nil, Language.mem_one] at hw
        subst hw
        cases st₁.2 with
        | inl p =>
          exact ⟨[], (LTS.MTr.nil_iff _ _ _).mpr rfl, [],
            by rw [wordSubst_nil, Language.mem_one], by simp⟩
        | inr s =>
          exact ⟨[], (LTS.MTr.nil_iff _ _ _).mpr rfl, [],
            by rw [wordSubst_nil, Language.mem_one], by simp⟩
      | cons a z ih =>
        intro st₁ st₂ w hm hw
        rcases LTS.MTr.cons_iff.mp hm with ⟨st_mid, htr, hm'⟩
        rw [wordSubst_cons, Language.mem_mul] at hw
        rcases hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
        have hih := ih st_mid st₂ w₂ hm' hw₂
        rcases hst1 : st₁.2 with p₁ | s₁ <;> rcases a with ⟨p', d, s⟩ | c
        · -- `ready p₁`, `cross (p', d, s)`
          simp only [na', hst1] at htr
          rcases htr with ⟨hp'eq, htr_na, hmid | ⟨hs0, hmid⟩⟩
          · subst p'
            simp only [hmid] at hih
            have hw₁' : p₁.1 ++ h w₁ ++ s.1 ∈ τ d := by
              rw [Language.mem_preimage] at hw₁
              rw [List.append_assoc]
              exact mem_wordLQuot_iff.mp (mem_wordRQuot_iff.mp hw₁)
            rcases hst2 : st₂.2 with p₂ | s₂
            · simp only [hst2] at hih
              rcases hih with ⟨u, hmu, x, hxu, heq⟩
              refine ⟨d :: u, LTS.MTr.cons_iff.mpr ⟨st_mid.1, htr_na, hmu⟩,
                (p₁.1 ++ h w₁ ++ s.1) ++ x, ?_, ?_⟩
              · rw [wordSubst_cons, Language.mem_mul]; exact ⟨_, hw₁', x, hxu, rfl⟩
              · rw [Language.Hom.map_append]; simp only [List.append_assoc] at heq ⊢
                rw [← heq]
            · simp only [hst2] at hih
              rcases hih with ⟨u, hmu, x, hxu, heq⟩
              refine ⟨d :: u, LTS.MTr.cons_iff.mpr ⟨st_mid.1, htr_na, hmu⟩,
                (p₁.1 ++ h w₁ ++ s.1) ++ x, ?_, ?_⟩
              · rw [wordSubst_cons, Language.mem_mul]; exact ⟨_, hw₁', x, hxu, rfl⟩
              · rw [Language.Hom.map_append]; simp only [List.append_assoc] at heq ⊢
                rw [heq]
          · subst p'
            simp only [hmid] at hih
            have hw₁' : p₁.1 ++ h w₁ ∈ τ d := by
              have : p₁.1 ++ h w₁ ++ s.1 ∈ τ d := by
                rw [Language.mem_preimage] at hw₁
                rw [List.append_assoc]
                exact mem_wordLQuot_iff.mp (mem_wordRQuot_iff.mp hw₁)
              simpa [hs0] using this
            rcases hst2 : st₂.2 with p₂ | s₂
            · simp only [hst2, fNil] at hih
              rcases hih with ⟨u, hmu, x, hxu, heq⟩
              refine ⟨d :: u, LTS.MTr.cons_iff.mpr ⟨st_mid.1, htr_na, hmu⟩,
                (p₁.1 ++ h w₁) ++ x, ?_, ?_⟩
              · rw [wordSubst_cons, Language.mem_mul]; exact ⟨_, hw₁', x, hxu, rfl⟩
              · rw [List.nil_append] at heq
                rw [Language.Hom.map_append, heq]; simp [List.append_assoc]
            · simp only [hst2, fNil] at hih
              rcases hih with ⟨u, hmu, x, hxu, heq⟩
              refine ⟨d :: u, LTS.MTr.cons_iff.mpr ⟨st_mid.1, htr_na, hmu⟩,
                (p₁.1 ++ h w₁) ++ x, ?_, ?_⟩
              · rw [wordSubst_cons, Language.mem_mul]; exact ⟨_, hw₁', x, hxu, rfl⟩
              · rw [List.nil_append] at heq
                rw [Language.Hom.map_append, ← heq]; simp [List.append_assoc]
        · -- `ready p₁`, `letter c`
          simp only [na', hst1] at htr
          rcases htr with ⟨hp0, p', hmid, u₁, hmu₁, mid, hmid_mem, hmid_eq⟩
          have hw₁' : w₁ = [c] := hw₁
          subst hw₁'
          simp only [hmid] at hih
          rcases hst2 : st₂.2 with p₂ | s₂
          · simp only [hst2] at hih
            rcases hih with ⟨u₂, hmu₂, x₂, hx₂, heq⟩
            refine ⟨u₁ ++ u₂, LTS.MTr.comp na.toLTS hmu₁ hmu₂, mid ++ x₂, ?_, ?_⟩
            · rw [wordSubst_append, Language.mem_mul]; exact ⟨mid, hmid_mem, x₂, hx₂, rfl⟩
            · rw [hp0, List.nil_append, Language.Hom.map_append, ← hmid_eq, List.append_assoc,
                heq, List.append_assoc]
          · simp only [hst2] at hih
            rcases hih with ⟨u₂, hmu₂, x₂, hx₂, heq⟩
            refine ⟨u₁ ++ u₂, LTS.MTr.comp na.toLTS hmu₁ hmu₂, mid ++ x₂, ?_, ?_⟩
            · rw [wordSubst_append, Language.mem_mul]; exact ⟨mid, hmid_mem, x₂, hx₂, rfl⟩
            · rw [hp0, List.nil_append, Language.Hom.map_append, ← hmid_eq, ← heq]
              simp [List.append_assoc]
        · -- `expect s₁`, `cross` — impossible
          simp only [na', hst1] at htr
        · -- `expect s₁`, `letter c`
          simp only [na', hst1] at htr
          rcases htr with ⟨p', hmid, u₁, hmu₁, mid, hmid_mem, hmid_eq⟩
          have hw₁' : w₁ = [c] := hw₁
          subst hw₁'
          simp only [hmid] at hih
          rcases hst2 : st₂.2 with p₂ | s₂
          · simp only [hst2] at hih
            rcases hih with ⟨u₂, hmu₂, x₂, hx₂, heq⟩
            refine ⟨u₁ ++ u₂, LTS.MTr.comp na.toLTS hmu₁ hmu₂, mid ++ x₂, ?_, ?_⟩
            · rw [wordSubst_append, Language.mem_mul]; exact ⟨mid, hmid_mem, x₂, hx₂, rfl⟩
            · rw [Language.Hom.map_append, ← hmid_eq]
              simp only [List.append_assoc]; rw [heq]
          · simp only [hst2] at hih
            rcases hih with ⟨u₂, hmu₂, x₂, hx₂, heq⟩
            refine ⟨u₁ ++ u₂, LTS.MTr.comp na.toLTS hmu₁ hmu₂, mid ++ x₂, ?_, ?_⟩
            · rw [wordSubst_append, Language.mem_mul]; exact ⟨mid, hmid_mem, x₂, hx₂, rfl⟩
            · rw [Language.Hom.map_append, ← hmid_eq, ← heq]
              simp [List.append_assoc]
    -- Helper: every factor of `h [c]` belongs to `F`.
    have hmem_F : ∀ (c : γ) (pre mid suf : List β), pre ++ mid ++ suf = h [c] →
        mid ∈ Fset' := by
      intro c pre mid suf hsplit
      apply Finset.mem_insert_of_mem
      simp only [Fset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range,
        Finset.mem_image]
      have hlen : pre.length + mid.length + suf.length = (h [c]).length := by
        rw [← hsplit]; simp; omega
      refine ⟨c, pre.length, by omega, mid.length, by omega, ?_⟩
      rw [← hsplit, List.append_assoc, List.drop_left, List.take_left]
    -- Helper: split `w` at the largest prefix `w₁` with `(h w₁).length ≤ n`.
    have hsplit_word : ∀ (w : List γ) (x : List β) (rest : List β),
        h w = x ++ rest →
        (∃ w₁ w₂ : List γ, w = w₁ ++ w₂ ∧ h w₁ = x ∧ h w₂ = rest) ∨
        (∃ (w₁ : List γ) (c : γ) (w₃ : List γ) (s rem : List β),
          w = w₁ ++ c :: w₃ ∧ s ≠ [] ∧ rem ≠ [] ∧ h [c] = s ++ rem ∧
          x = h w₁ ++ s ∧ rem ++ h w₃ = rest) := by
      intro w
      induction w with
      | nil =>
        intro x rest heq
        left
        have h1 : x = [] ∧ rest = [] := List.append_eq_nil_iff.mp (by simpa using heq.symm)
        exact ⟨[], [], rfl, by simpa using h1.1.symm, by simpa using h1.2.symm⟩
      | cons c w ih =>
        intro x rest heq
        rw [Language.Hom.map_cons h c w] at heq
        by_cases hle : (h [c]).length ≤ x.length
        · have hpref : ∃ x', x = h [c] ++ x' := by
            have := List.append_eq_append_iff.mp heq
            rcases this with ⟨t, ht1, _⟩ | ⟨t, ht1, _⟩
            · exact ⟨t, ht1⟩
            · have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
                have := congrArg List.length ht1; simp at this; omega)
              subst ht0; exact ⟨[], by simpa using ht1.symm⟩
          rcases hpref with ⟨x', rfl⟩
          rw [List.append_assoc] at heq
          have hrest := List.append_cancel_left heq
          rcases ih x' rest hrest with ⟨w₁, w₂, rfl, hw₁, hw₂⟩ | ⟨w₁, c', w₃, s, rem, rfl, hs, hrem,
            hc', hx', hrem_eq⟩
          · left; exact ⟨c :: w₁, w₂, rfl, by rw [Language.Hom.map_cons h c w₁, hw₁], hw₂⟩
          · right
            exact ⟨c :: w₁, c', w₃, s, rem, rfl, hs, hrem, hc',
              by rw [Language.Hom.map_cons h c w₁, hx', List.append_assoc], hrem_eq⟩
        · have hlt : x.length < (h [c]).length := lt_of_not_ge hle
          by_cases hx0 : x = []
          · subst hx0
            left
            exact ⟨[], c :: w, rfl, by simp,
              by rw [Language.Hom.map_cons h c w]; simpa using heq⟩
          · right
            have hsplit_c : ∃ rem : List β, h [c] = x ++ rem := by
              have := List.append_eq_append_iff.mp heq
              rcases this with ⟨t, ht1, _⟩ | ⟨t, ht1, _⟩
              · have := congrArg List.length ht1; simp at this; omega
              · exact ⟨t, ht1⟩
            rcases hsplit_c with ⟨rem, hrem_eq⟩
            have hrem_ne : rem ≠ [] := by
              intro h0; subst h0; simp only [List.append_nil] at hrem_eq
              rw [hrem_eq] at hlt; exact lt_irrefl _ hlt
            rw [hrem_eq, List.append_assoc] at heq
            have hrest := List.append_cancel_left heq
            exact ⟨[], c, w, x, rem, rfl, hx0, hrem_ne, hrem_eq, by simp, hrest⟩
    -- Helper: split a derivation `na.MTr q₁ u q₂` with `y ∈ wordSubst τ u` and `y = rem ++ tail`
    -- at the maximal prefix `v` whose realization fits inside `rem`.
    have hsplit_subst : ∀ (u : List α) (q₁ q₂ : Q) (rem tail : List β),
        na.MTr q₁ u q₂ → rem ++ tail ∈ wordSubst τ u →
        (∃ mid : List β, mid ∈ wordSubst τ u ∧ mid = rem ∧ tail = []) ∨
        (∃ (v : List α) (d : α) (u' : List α) (q_m q_n : Q)
          (mid p' x' y' : List β),
          u = v ++ d :: u' ∧ na.MTr q₁ v q_m ∧ na.Tr q_m d q_n ∧ na.MTr q_n u' q₂ ∧
          mid ∈ wordSubst τ v ∧ rem = mid ++ p' ∧
          p' ++ x' ∈ τ d ∧ y' ∈ wordSubst τ u' ∧ tail = x' ++ y') := by
      intro u
      induction u with
      | nil =>
        intro q₁ q₂ rem tail hm hy
        rw [wordSubst_nil, Language.mem_one] at hy
        have hnil := List.append_eq_nil_iff.mp hy
        left
        exact ⟨[], by rw [wordSubst_nil, Language.mem_one], hnil.1.symm, hnil.2⟩
      | cons d u ih =>
        intro q₁ q₂ rem tail hm hy
        rcases LTS.MTr.cons_iff.mp hm with ⟨q_m, htr, hm'⟩
        rw [wordSubst_cons, Language.mem_mul] at hy
        rcases hy with ⟨xd, hxd, yu, hyu, heq⟩
        by_cases hle : xd.length ≤ rem.length
        · have hsplit_rem : ∃ rem', rem = xd ++ rem' := by
            rcases List.append_eq_append_iff.mp heq with ⟨t, ht1, _⟩ | ⟨t, ht1, _⟩
            · exact ⟨t, ht1⟩
            · have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
                have := congrArg List.length ht1; simp at this; omega)
              subst ht0; exact ⟨[], by simpa using ht1.symm⟩
          rcases hsplit_rem with ⟨rem', rfl⟩
          rw [List.append_assoc] at heq
          have hyu_eq := List.append_cancel_left heq
          rcases ih q_m q₂ rem' tail hm' (hyu_eq ▸ hyu) with
            ⟨mid, hmid, rfl, htail⟩ |
            ⟨v, d', u', q_a, q_b, mid, p', x', y', rfl, hmv, htr', hmu', hmid, hrem', hpx, hy',
              htail⟩
          · left
            exact ⟨xd ++ mid, by rw [wordSubst_cons, Language.mem_mul]; exact ⟨xd, hxd, mid, hmid,
              rfl⟩,
              rfl, htail⟩
          · right
            exact ⟨d :: v, d', u', q_a, q_b, xd ++ mid, p', x', y', rfl,
              LTS.MTr.cons_iff.mpr ⟨q_m, htr, hmv⟩, htr', hmu',
              by rw [wordSubst_cons, Language.mem_mul]; exact ⟨xd, hxd, mid, hmid, rfl⟩,
              by rw [hrem', List.append_assoc], hpx, hy', htail⟩
        · -- `rem` is a strict prefix of `xd`!
          have hsplit_xd : ∃ x', xd = rem ++ x' := by
            rcases List.append_eq_append_iff.mp heq with ⟨t, ht1, _⟩ | ⟨t, ht1, _⟩
            · have := congrArg List.length ht1; simp at this; omega
            · exact ⟨t, ht1⟩
          rcases hsplit_xd with ⟨x', rfl⟩
          rw [List.append_assoc] at heq
          have htail_eq := List.append_cancel_left heq
          right
          exact ⟨[], d, u, q₁, q_m, [], rem, x', yu, rfl, (LTS.MTr.nil_iff _ _ _).mpr rfl, htr,
            hm', by rw [wordSubst_nil, Language.mem_one], by simp, hxd, hyu, htail_eq.symm⟩
    -- Completeness by strong induction on `w.length + u.length`.
    have hcomp : ∀ (N : ℕ) (q₁ q₂ : Q) (p : F) (w : List γ) (u : List α),
        w.length + u.length ≤ N →
        na.MTr q₁ u q₂ →
        (u = [] ∧ p.1 = [] ∧ h w = []) ∨
        (∃ (d : α) (u' : List α) (q_m : Q) (x' y : List β),
          u = d :: u' ∧ na.Tr q₁ d q_m ∧ na.MTr q_m u' q₂ ∧
          p.1 ++ x' ∈ τ d ∧ y ∈ wordSubst τ u' ∧ h w = x' ++ y) →
        ∃ z : List α', na'.MTr (q₁, Sum.inl p) z (q₂, Sum.inl fNil) ∧ w ∈ wordSubst τ' z := by
      intro N
      induction N with
      | zero =>
        intro q₁ q₂ p w u hN hm hcase
        have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hw0; subst hu0
        rcases hcase with ⟨_, hp0, _⟩ | ⟨_, _, _, _, _, hne, _⟩
        · have hq := hm.nil_eq; subst hq
          have hp : p = fNil := Subtype.ext hp0
          subst hp
          exact ⟨[], (LTS.MTr.nil_iff _ _ _).mpr rfl, by rw [wordSubst_nil, Language.mem_one]⟩
        · nomatch hne
      | succ N ih =>
        intro q₁ q₂ p w u hN hm hcase
        rcases hcase with ⟨rfl, hp0, hhw⟩ | ⟨d, u', q_m, x', y, rfl, htr_d, hmu', hpx, hy, hhw⟩
        · have hq := hm.nil_eq; subst hq
          cases w with
          | nil =>
            have hp : p = fNil := Subtype.ext hp0
            subst hp
            exact ⟨[], (LTS.MTr.nil_iff _ _ _).mpr rfl, by rw [wordSubst_nil, Language.mem_one]⟩
          | cons c w' =>
            rw [Language.Hom.map_cons h c w'] at hhw
            have hhc := List.append_eq_nil_iff.mp hhw
            obtain ⟨z, hzm, hzw⟩ := ih q₁ q₁ fNil w' [] (by simp at hN; omega)
              ((LTS.MTr.nil_iff _ _ _).mpr rfl) (Or.inl ⟨rfl, rfl, hhc.2⟩)
            refine ⟨Sum.inr c :: z,
              LTS.MTr.cons_iff.mpr ⟨(q₁, Sum.inl fNil), ?_, hzm⟩, ?_⟩
            · exact ⟨hp0, fNil, rfl, [], (LTS.MTr.nil_iff _ _ _).mpr rfl, [],
                by rw [wordSubst_nil, Language.mem_one], by simp [fNil, hhc.1]⟩
            · rw [wordSubst_cons, Language.mem_mul]
              exact ⟨[c], rfl, w', hzw, rfl⟩
        · rcases hsplit_word w x' y hhw with
            ⟨w₁, w₂, rfl, hw₁, hw₂⟩ |
            ⟨w₁, c, w₃, s, rem, rfl, hs_ne, hrem_ne, hc_eq, hx'_eq, hrem_y⟩
          · -- Case 1: `h w₁ = x'`, `h w₂ = y`.
            have hcross : w₁ ∈ τ' (Sum.inl (p, d, fNil)) := by
              rw [Language.mem_preimage, mem_wordRQuot_iff, mem_wordLQuot_iff]
              simpa [fNil, hw₁] using hpx
            have hnext_case : (u' = [] ∧ fNil.1 = [] ∧ h w₂ = []) ∨
                (∃ (d' : α) (u'' : List α) (q_m' : Q) (x'' y' : List β),
                  u' = d' :: u'' ∧ na.Tr q_m d' q_m' ∧ na.MTr q_m' u'' q₂ ∧
                  fNil.1 ++ x'' ∈ τ d' ∧ y' ∈ wordSubst τ u'' ∧ h w₂ = x'' ++ y') := by
              cases u' with
              | nil =>
                rw [wordSubst_nil, Language.mem_one] at hy
                exact Or.inl ⟨rfl, rfl, hw₂.trans hy⟩
              | cons d' u'' =>
                rcases LTS.MTr.cons_iff.mp hmu' with ⟨q_m', htr', hmu''⟩
                rw [wordSubst_cons, Language.mem_mul] at hy
                rcases hy with ⟨x'', hx'', y', hy', rfl⟩
                exact Or.inr ⟨d', u'', q_m', x'', y', rfl, htr', hmu'', by simpa [fNil], hy', hw₂⟩
            obtain ⟨z, hzm, hzw⟩ := ih q_m q₂ fNil w₂ u' (by simp at hN; omega) hmu' hnext_case
            refine ⟨Sum.inl (p, d, fNil) :: z,
              LTS.MTr.cons_iff.mpr ⟨(q_m, Sum.inl fNil), ⟨rfl, htr_d, Or.inr ⟨rfl, rfl⟩⟩, hzm⟩,
              ?_⟩
            rw [wordSubst_cons, Language.mem_mul]
            exact ⟨w₁, hcross, w₂, hzw, rfl⟩
          · -- Case 2: `x' = h w₁ ++ s`, `h [c] = s ++ rem`, `rem ++ h w₃ = y`.
            let sF : F := ⟨s, hmem_F c [] s rem (by simpa using hc_eq.symm)⟩
            have hcross : w₁ ∈ τ' (Sum.inl (p, d, sF)) := by
              rw [Language.mem_preimage, mem_wordRQuot_iff, mem_wordLQuot_iff]
              simpa [sF, hx'_eq, List.append_assoc] using hpx
            rcases hsplit_subst u' q_m q₂ rem (h w₃) hmu' (hrem_y ▸ hy) with
              ⟨mid, hmid, hmid_eq, hhw3⟩ |
              ⟨v, d', u'', q_a, q_b, mid, p', x'', y', rfl, hmv, htr', hmu'', hmid, hrem_eq, hpx',
                hy', hhw3⟩
            · -- All of `u'` fits inside `rem` and `h w₃ = []`.
              obtain ⟨z, hzm, hzw⟩ := ih q₂ q₂ fNil w₃ [] (by simp at hN ⊢; omega)
                ((LTS.MTr.nil_iff _ _ _).mpr rfl) (Or.inl ⟨rfl, rfl, hhw3⟩)
              refine ⟨Sum.inl (p, d, sF) :: Sum.inr c :: z,
                LTS.MTr.cons_iff.mpr ⟨(q_m, Sum.inr sF), ⟨rfl, htr_d, Or.inl rfl⟩,
                  LTS.MTr.cons_iff.mpr ⟨(q₂, Sum.inl fNil),
                    ⟨fNil, rfl, u', hmu', mid, hmid, by simp [sF, fNil, hmid_eq, hc_eq]⟩, hzm⟩⟩,
                ?_⟩
              rw [wordSubst_cons, wordSubst_cons, Language.mem_mul]
              exact ⟨w₁, hcross, c :: w₃, Language.mem_mul.mpr ⟨[c], rfl, w₃, hzw, rfl⟩, rfl⟩
            · -- `v` fits inside `rem = mid ++ p'` and `p'` starts `τ d'`.
              let p'F : F := ⟨p', hmem_F c (s ++ mid) p' [] (by
                simp [hrem_eq, hc_eq, List.append_assoc])⟩
              have hlen_dec : w₃.length + (d' :: u'').length ≤ N := by
                simp at hN ⊢; omega
              obtain ⟨z, hzm, hzw⟩ := ih q_a q₂ p'F w₃ (d' :: u'') hlen_dec
                (LTS.MTr.cons_iff.mpr ⟨q_b, htr', hmu''⟩)
                (Or.inr ⟨d', u'', q_b, x'', y', rfl, htr', hmu'', hpx', hy', hhw3⟩)
              refine ⟨Sum.inl (p, d, sF) :: Sum.inr c :: z,
                LTS.MTr.cons_iff.mpr ⟨(q_m, Sum.inr sF), ⟨rfl, htr_d, Or.inl rfl⟩,
                  LTS.MTr.cons_iff.mpr ⟨(q_a, Sum.inl p'F),
                    ⟨p'F, rfl, v, hmv, mid, hmid, by
                      simp [sF, p'F, List.append_assoc, ← hrem_eq, hc_eq]⟩, hzm⟩⟩,
                ?_⟩
              rw [wordSubst_cons, wordSubst_cons, Language.mem_mul]
              exact ⟨w₁, hcross, c :: w₃, Language.mem_mul.mpr ⟨[c], rfl, w₃, hzw, rfl⟩, rfl⟩
    ext w
    simp only [Language.mem_preimage, mem_langSubst]
    constructor
    · rintro ⟨u, huR, hwu⟩
      rw [← hna] at huR
      rcases huR with ⟨q₁, hq₁, q₂, hq₂, hm⟩
      have hcase : (u = [] ∧ fNil.1 = [] ∧ h w = []) ∨
          (∃ (d : α) (u' : List α) (q_m : Q) (x' y : List β),
            u = d :: u' ∧ na.Tr q₁ d q_m ∧ na.MTr q_m u' q₂ ∧
            fNil.1 ++ x' ∈ τ d ∧ y ∈ wordSubst τ u' ∧ h w = x' ++ y) := by
        cases u with
        | nil =>
          rw [wordSubst_nil, Language.mem_one] at hwu
          exact Or.inl ⟨rfl, rfl, hwu⟩
        | cons d u' =>
          rcases LTS.MTr.cons_iff.mp hm with ⟨q_m, htr, hmu'⟩
          rw [wordSubst_cons, Language.mem_mul] at hwu
          rcases hwu with ⟨x', hx', y, hy, heq⟩
          exact Or.inr ⟨d, u', q_m, x', y, rfl, htr, hmu', by simpa [fNil], hy, heq.symm⟩
      obtain ⟨z, hzm, hzw⟩ := hcomp (w.length + u.length) q₁ q₂ fNil w u le_rfl hm hcase
      exact ⟨z, ⟨(q₁, Sum.inl fNil), ⟨hq₁, rfl⟩, (q₂, Sum.inl fNil), ⟨hq₂, rfl⟩, hzm⟩, hzw⟩
    · rintro ⟨z, ⟨st₁, ⟨hq₁, hst₁⟩, st₂, ⟨hq₂, hst₂⟩, hzm⟩, hzw⟩
      have hs := hsound z st₁ st₂ w hzm hzw
      rw [hst₁, hst₂] at hs
      rcases hs with ⟨u, hmu, x, hxu, heq⟩
      simp only [fNil, List.nil_append, List.append_nil] at heq
      rw [heq]
      exact ⟨u, hna ▸ ⟨st₁.1, hq₁, st₂.1, hq₂, hmu⟩, hxu⟩
  · -- Intersection with regular language `R'` (product triple construction).
    rintro β _ L R' ⟨α, hα, R, τ, hR, hτ, rfl⟩ hR'
    obtain ⟨Q, hQfin, dfa, hdfa⟩ := IsRegular.iff_dfa.mp hR'
    obtain ⟨S, hSfin, na, hna⟩ := IsRegular.iff_nfa.mp hR
    let α' : Type := Q × α × Q
    have : Finite α' := inferInstance
    let langBetween : Q → Q → Language β := fun q₁ q₂ =>
      Acceptor.language (DA.FinAcc.mk { toFLTS := dfa.toFLTS, start := q₁ } {q₂})
    have hlangBetween_reg : ∀ q₁ q₂ : Q, (langBetween q₁ q₂).IsRegular :=
      fun q₁ q₂ => IsRegular.iff_dfa.mpr ⟨Q, hQfin, _, rfl⟩
    let τ' : α' → Language β := fun (q₁, a, q₂) => τ a ⊓ langBetween q₁ q₂
    have hτ' : ∀ x : α', τ' x ∈ (ℱ ⊔ regFamily).mem β :=
      fun ⟨q₁, a, q₂⟩ => hsup_trio.interReg (hτ a) (hlangBetween_reg q₁ q₂)
    let na' : NA.FinAcc (S × Q) α' :=
      { Tr := fun st x st' => na.Tr st.1 x.2.1 st'.1 ∧ st.2 = x.1 ∧ st'.2 = x.2.2
        start := { st | st.1 ∈ na.start ∧ st.2 = dfa.start }
        accept := { st | st.1 ∈ na.accept ∧ st.2 ∈ dfa.accept } }
    have hR''_reg : (Acceptor.language na').IsRegular :=
      IsRegular.iff_nfa.mpr ⟨S × Q, inferInstance, na', rfl⟩
    refine ⟨α', inferInstance, Acceptor.language na', τ', hR''_reg, hτ', ?_⟩
    -- Prove `langSubst τ' (language na') = langSubst τ R ⊓ R'`.
    have hrun : ∀ (u : List α) (s₁ s₂ : S) (q₁ q₂ : Q) (w : List β),
        na.MTr s₁ u s₂ → w ∈ wordSubst τ u → dfa.mtr q₁ w = q₂ →
        ∃ z : List α', na'.MTr (s₁, q₁) z (s₂, q₂) ∧ w ∈ wordSubst τ' z := by
      intro u
      induction u with
      | nil =>
        intro s₁ s₂ q₁ q₂ w hm hw hdfa_w
        have hs := hm.nil_eq; subst hs
        rw [wordSubst_nil, Language.mem_one] at hw
        subst hw
        simp only [FLTS.mtr_nil_eq] at hdfa_w
        subst hdfa_w
        exact ⟨[], (LTS.MTr.nil_iff _ _ _).mpr rfl, by rw [wordSubst_nil, Language.mem_one]⟩
      | cons a u ih =>
        intro s₁ s₂ q₁ q₂ w hm hw hdfa_w
        rcases LTS.MTr.cons_iff.mp hm with ⟨s_m, htr, hm'⟩
        rw [wordSubst_cons, Language.mem_mul] at hw
        rcases hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
        rw [FLTS.mtr_append_eq] at hdfa_w
        let q_m := dfa.mtr q₁ w₁
        obtain ⟨z, hzm, hzw⟩ := ih s_m s₂ q_m q₂ w₂ hm' hw₂ hdfa_w
        refine ⟨(q₁, a, q_m) :: z,
          LTS.MTr.cons_iff.mpr ⟨(s_m, q_m), ⟨htr, rfl, rfl⟩, hzm⟩, ?_⟩
        rw [wordSubst_cons, Language.mem_mul]
        exact ⟨w₁, ⟨hw₁, rfl⟩, w₂, hzw, rfl⟩
    have hsound : ∀ (z : List α') (st₁ st₂ : S × Q) (w : List β),
        na'.MTr st₁ z st₂ → w ∈ wordSubst τ' z →
        ∃ u : List α, na.MTr st₁.1 u st₂.1 ∧ w ∈ wordSubst τ u ∧ dfa.mtr st₁.2 w = st₂.2 := by
      intro z
      induction z with
      | nil =>
        intro st₁ st₂ w hm hw
        have hs := hm.nil_eq; subst hs
        rw [wordSubst_nil, Language.mem_one] at hw
        subst hw
        exact ⟨[], (LTS.MTr.nil_iff _ _ _).mpr rfl,
          by rw [wordSubst_nil, Language.mem_one], FLTS.mtr_nil_eq⟩
      | cons x z ih =>
        intro st₁ st₂ w hm hw
        rcases LTS.MTr.cons_iff.mp hm with ⟨st_m, htr, hm'⟩
        rw [wordSubst_cons, Language.mem_mul] at hw
        rcases hw with ⟨w₁, ⟨hw₁τ, hw₁d⟩, w₂, hw₂, rfl⟩
        obtain ⟨u, hmu, hwu, hdu⟩ := ih st_m st₂ w₂ hm' hw₂
        rcases x with ⟨q₁, a, q₂⟩
        rcases htr with ⟨htr_na, rfl, hq₂⟩
        refine ⟨a :: u, LTS.MTr.cons_iff.mpr ⟨st_m.1, htr_na, hmu⟩, ?_, ?_⟩
        · rw [wordSubst_cons, Language.mem_mul]; exact ⟨w₁, hw₁τ, w₂, hwu, rfl⟩
        · rw [FLTS.mtr_append_eq]
          have h1 : dfa.mtr st₁.2 w₁ = q₂ := hw₁d
          dsimp only at hq₂
          rw [h1, ← hq₂, hdu]
    ext w
    simp only [Language.mem_inf, mem_langSubst]
    constructor
    · rintro ⟨⟨u, huR, hwu⟩, hwR'⟩
      rw [← hna] at huR
      rcases huR with ⟨s₁, hs₁, s₂, hs₂, hm⟩
      rw [← hdfa] at hwR'
      obtain ⟨z, hzm, hzw⟩ := hrun u s₁ s₂ dfa.start (dfa.mtr dfa.start w) w hm hwu rfl
      exact ⟨z, ⟨(s₁, dfa.start), ⟨hs₁, rfl⟩, (s₂, dfa.mtr dfa.start w), ⟨hs₂, hwR'⟩, hzm⟩, hzw⟩
    · rintro ⟨z, ⟨st₁, ⟨hs₁, hq₁⟩, st₂, ⟨hs₂, hq₂⟩, hzm⟩, hzw⟩
      obtain ⟨u, hmu, hwu, hdu⟩ := hsound z st₁ st₂ w hzm hzw
      refine ⟨⟨u, hna ▸ ⟨st₁.1, hs₁, st₂.1, hs₂, hmu⟩, hwu⟩, ?_⟩
      rw [← hdfa]
      change dfa.mtr dfa.start w ∈ dfa.accept
      rw [← hq₁, hdu]
      exact hq₂
  · -- Union
    rintro β _ L₁ L₂ ⟨α₁, _, R₁, τ₁, hR₁, hτ₁, rfl⟩ ⟨α₂, _, R₂, τ₂, hR₂, hτ₂, rfl⟩
    let inlH : Language.Hom α₁ (α₁ ⊕ α₂) := Language.Hom.lift fun a => [Sum.inl a]
    let inrH : Language.Hom α₂ (α₁ ⊕ α₂) := Language.Hom.lift fun a => [Sum.inr a]
    refine ⟨α₁ ⊕ α₂, inferInstance, R₁.image inlH + R₂.image inrH, Sum.elim τ₁ τ₂,
      IsRegular.add (isRegular_image_hom hR₁ inlH) (isRegular_image_hom hR₂ inrH),
      fun x => by cases x with | inl a => exact hτ₁ a | inr b => exact hτ₂ b, ?_⟩
    rw [langSubst_add, hsubst_map Sum.inl, hsubst_map Sum.inr]; rfl
  · -- Concatenation
    rintro β _ L₁ L₂ ⟨α₁, _, R₁, τ₁, hR₁, hτ₁, rfl⟩ ⟨α₂, _, R₂, τ₂, hR₂, hτ₂, rfl⟩
    let inlH : Language.Hom α₁ (α₁ ⊕ α₂) := Language.Hom.lift fun a => [Sum.inl a]
    let inrH : Language.Hom α₂ (α₁ ⊕ α₂) := Language.Hom.lift fun a => [Sum.inr a]
    refine ⟨α₁ ⊕ α₂, inferInstance, R₁.image inlH * R₂.image inrH, Sum.elim τ₁ τ₂,
      Cslib.Language.IsRegular.mul (isRegular_image_hom hR₁ inlH) (isRegular_image_hom hR₂ inrH),
      fun x => by cases x with | inl a => exact hτ₁ a | inr b => exact hτ₂ b, ?_⟩
    rw [langSubst_mul, hsubst_map Sum.inl, hsubst_map Sum.inr]; rfl
  · -- Kleene star
    rintro β _ L ⟨α, hα, R, τ, hR, hτ, rfl⟩
    refine ⟨α, hα, R∗, τ, IsRegular.kstar hR, hτ, ?_⟩
    exact (langSubst_kstar τ R).symm

theorem le_regSubstFamily_sup_reg (ℱ : LanguageFamily) :
    ℱ ≤ regSubstFamily (ℱ ⊔ regFamily) := by
  rw [LanguageFamily.le_def]
  intro β _ L hL
  refine ⟨Unit, inferInstance, {[()]}, fun _ => L, IsRegular.char (),
    fun _ => LanguageFamily.mem_sup.mpr (Or.inl hL), ?_⟩
  ext w
  simp only [mem_langSubst]
  constructor
  · intro hw
    exact ⟨[()], rfl, by rw [wordSubst_cons, wordSubst_nil, mul_one]; exact hw⟩
  · rintro ⟨_, rfl, hw⟩
    rwa [wordSubst_cons, wordSubst_nil, mul_one] at hw

/-- Ginsburg (1975) Corollary 2, Section 3.4: for any full trio `ℱ`, `F̂(ℱ)` is contained in
regular substitutions of `ℱ ⊔ Reg`. -/
theorem aflClosure_le_regSubstFamily {ℱ : LanguageFamily} (hℱ : IsFullTrio ℱ) :
    aflClosure ℱ ≤ regSubstFamily (ℱ ⊔ regFamily) :=
  aflClosure_le (le_regSubstFamily_sup_reg ℱ) (isFullAFL_regSubstFamily_sup_reg hℱ)

/-- **Lemma 2** (`main.tex:425`): If `ℱ` is a semilinear full trio, then
`F̂(ℱ)` is semilinear. -/
theorem lemma2_aflClosure_semilinear {ℱ : LanguageFamily}
    (hsemi : IsSemilinearFamily ℱ) (htrio : IsFullTrio ℱ) :
    IsSemilinearFamily (aflClosure ℱ) := by
  rw [isSemilinearFamily_iff]
  intro β _ L hL
  rcases LanguageFamily.le_def.mp (aflClosure_le_regSubstFamily htrio) β hL with
    ⟨α, _, R, τ, hR, hτ, rfl⟩
  refine isSemilinear_subst (isSemilinear_of_isRegular hR) fun a => ?_
  rcases LanguageFamily.mem_sup.mp (hτ a) with h1 | h2
  · exact isSemilinearFamily_iff.mp hsemi β (τ a) h1
  · exact isSemilinear_of_isRegular (mem_regFamily_iff.mp h2)

end Papers.arxiv_2212_01301
