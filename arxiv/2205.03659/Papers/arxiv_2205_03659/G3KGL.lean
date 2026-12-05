module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Maggesi and Cosimo Perini Brogi, "Mechanising Gödel-Löb provability logic in HOL Light",
arXiv:2205.03659v2, https://arxiv.org/abs/2205.03659, DOI: 10.1007/s10817-023-09677-z
(Journal of Automated Reasoning 67.3 (2023): 29). Original paper copyright (c) 2022–2023 Marco
Maggesi and Cosimo Perini Brogi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_03659.SequentCalculi

/-!
# $\mathsf{G3KGL}$ Structural Meta-Theory and Finite Tree Countermodels

Meta-theory of Negri's labelled sequent calculus $\mathsf{G3KGL}$ and finite tree countermodel
semantics from Sections 6.1–6.2 of Maggesi and Perini Brogi (*Mechanising Gödel-Löb provability
logic in HOL Light*, `arXiv:2205.03659v2`), under standard Lean axioms:
- Structural weakening (`G3KGLDeriv.weaken`) via height-indexed label renaming and weakening.
- Embedding of $\mathsf{G3K4}$ into $\mathsf{G3KGL}$ (`G3K4Deriv.toG3KGLDeriv`).
- Admissibility of K4 ancestor-box propagation (`G3KGLDeriv.elimBoxAnc`) and child-branch lifting
  (`liftChildDeriv`) for root-first proof search.
- Concrete finite `IsITF` tree countermodels (`FiniteTree`, `TreeWorld`, `TreeWorld.Rel`,
  `FiniteTree.isITF`, `FiniteTree.HoldsAtRoot`, `G3KGLCountermodel`,
  `G3KGLCountermodel.not_glProves`).

## Main declarations

- `Papers.arxiv_2205_03659.GLForm.G3KGLDeriv.weaken`: structural weakening for `G3KGLDeriv`.
- `Papers.arxiv_2205_03659.GLForm.G3K4Deriv.toG3KGLDeriv`: embedding of `G3K4Deriv` into
  `G3KGLDeriv`.
- `Papers.arxiv_2205_03659.GLForm.G3KGLDeriv.elimBoxAnc`,
  `Papers.arxiv_2205_03659.GLForm.liftChildDeriv`: ancestor-box propagation and child lifting.
- `Papers.arxiv_2205_03659.GLForm.FiniteTree`, `TreeWorld`, `TreeWorld.depth`, `TreeWorld.val`,
  `TreeWorld.Rel`, `FiniteTree.rootWorld`, `FiniteTree.isITF`, `FiniteTree.HoldsAtRoot`,
  `G3KGLCountermodel`, `G3KGLCountermodel.not_glProves`: finite rooted `IsITF` tree countermodels.

## Source correspondence

- `GL2.tex`, Section 6.1 (Labelled sequent calculus $\mathsf{G3KGL}$):
  `G3KGLDeriv.weaken`, `G3K4Deriv.toG3KGLDeriv`, `G3KGLDeriv.elimBoxAnc`, `liftChildDeriv`.
- `GL2.tex`, Section 6.2 (Proof search and decision algorithm):
  `FiniteTree`, `TreeWorld`, `FiniteTree.isITF`, `FiniteTree.HoldsAtRoot`, `G3KGLCountermodel`,
  `G3KGLCountermodel.not_glProves`.
-/

public section

namespace Papers.arxiv_2205_03659.GLForm

/-! ### Structural Weakening, K4 Embedding, and Ancestor-Box Admissibility -/

private def mapLF (f : ℕ → ℕ) (lf : LabelledForm) : LabelledForm := ⟨f lf.label, lf.form⟩

private def mapItem (f : ℕ → ℕ) : LabelledItem → LabelledItem
  | .lform lf => .lform (mapLF f lf)
  | .rel x y => .rel (f x) (f y)

private lemma mapLF_id (lf : LabelledForm) : mapLF id lf = lf := rfl
private lemma mapItem_id (it : LabelledItem) : mapItem id it = it := by cases it <;> rfl

private lemma labelOccurs_lform {Γ Δ} {x : ℕ} {A : GLForm}
    (h : LabelledItem.lform ⟨x, A⟩ ∈ Γ) : labelOccurs x Γ Δ := labelOccurs_iff.mpr (Or.inl ⟨A, h⟩)
private lemma labelOccurs_rel_left {Γ Δ} {x y : ℕ}
    (h : LabelledItem.rel x y ∈ Γ) : labelOccurs x Γ Δ :=
  labelOccurs_iff.mpr (Or.inr (Or.inl ⟨y, Or.inl h⟩))
private lemma labelOccurs_rel_right {Γ Δ} {x y : ℕ}
    (h : LabelledItem.rel x y ∈ Γ) : labelOccurs y Γ Δ :=
  labelOccurs_iff.mpr (Or.inr (Or.inl ⟨x, Or.inr h⟩))
private lemma labelOccurs_rform {Γ Δ} {x : ℕ} {A : GLForm}
    (h : ⟨x, A⟩ ∈ Δ) : labelOccurs x Γ Δ := labelOccurs_iff.mpr (Or.inr (Or.inr ⟨A, h⟩))

private lemma update_eq_of_fresh {f : ℕ → ℕ} {y y' : ℕ} {Γ : List LabelledItem}
    {Δ : List LabelledForm} (hfresh : LabelFresh y Γ Δ) :
    ∀ z, labelOccurs z Γ Δ → Function.update f y y' z = f z := fun z hz ↦
  Function.update_of_ne (fun (heq : z = y) ↦ (labelFresh_iff.mp hfresh) (heq ▸ hz)) y' f

private lemma mapItem_update_of_fresh {f : ℕ → ℕ} {y y' : ℕ} {Γ : List LabelledItem}
    {Δ : List LabelledForm} (hfresh : LabelFresh y Γ Δ) {it : LabelledItem} (hit : it ∈ Γ) :
    mapItem (Function.update f y y') it = mapItem f it := by
  have heq := update_eq_of_fresh (f := f) (y' := y') hfresh
  cases it with
  | lform lf => simp only [mapItem, mapLF, heq lf.label (labelOccurs_lform hit)]
  | rel a b =>
    simp only [mapItem, heq a (labelOccurs_rel_left hit), heq b (labelOccurs_rel_right hit)]

private lemma mapLF_update_of_fresh {f : ℕ → ℕ} {y y' : ℕ} {Γ : List LabelledItem}
    {Δ : List LabelledForm} (hfresh : LabelFresh y Γ Δ) {lf : LabelledForm} (hlf : lf ∈ Δ) :
    mapLF (Function.update f y y') lf = mapLF f lf := by
  simp only [mapLF, update_eq_of_fresh (f := f) (y' := y') hfresh lf.label
    (labelOccurs_rform hlf)]

private lemma mapMem_append {α β : Type*} (f : α → β) (pfx : List α) {l₁ : List α} {l₂ : List β}
    (h : ∀ x ∈ l₁, f x ∈ l₂) : ∀ x ∈ pfx ++ l₁, f x ∈ pfx.map f ++ l₂ := fun _ hx ↦
  (List.mem_append.mp hx).elim
    (fun hx' ↦ List.mem_append_left l₂ (List.mem_map.mpr ⟨_, hx', rfl⟩))
    (fun hx' ↦ List.mem_append_right _ (h _ hx'))

private lemma mem_append_mono {α : Type*} (pfx : List α) {l₁ l₂ : List α}
    (h : ∀ x ∈ l₁, x ∈ l₂) : ∀ x ∈ pfx ++ l₁, x ∈ pfx ++ l₂ := fun _ hx ↦
  (List.mem_append.mp hx).elim (List.mem_append_left l₂)
    (fun hx' ↦ List.mem_append_right pfx (h _ hx'))

private lemma memOr_append {α : Type*} (pfx : List α) {t : α} {l₁ l₂ : List α}
    (h : ∀ x ∈ l₁, x = t ∨ x ∈ l₂) : ∀ x ∈ pfx ++ l₁, x = t ∨ x ∈ pfx ++ l₂ := fun _ hx ↦
  (List.mem_append.mp hx).elim (fun hx' ↦ Or.inr (List.mem_append_left l₂ hx'))
    (fun hx' ↦ (h _ hx').imp id (List.mem_append_right pfx))

private inductive G3KGLDerivN : ℕ → List LabelledItem → List LabelledForm → Prop
  | initAtom {n Γ Δ x s} (hl : .lform ⟨x, .atom s⟩ ∈ Γ) (hr : ⟨x, .atom s⟩ ∈ Δ) :
      G3KGLDerivN n Γ Δ
  | falseL {n Γ Δ x} (hl : .lform ⟨x, .false⟩ ∈ Γ) : G3KGLDerivN n Γ Δ
  | trueR {n Γ Δ x} (hr : ⟨x, .true⟩ ∈ Δ) : G3KGLDerivN n Γ Δ
  | andL {n Γ Δ x A B} (hl : .lform ⟨x, .and A B⟩ ∈ Γ)
      (h : G3KGLDerivN n (.lform ⟨x, A⟩ :: .lform ⟨x, B⟩ :: Γ) Δ) : G3KGLDerivN (n + 1) Γ Δ
  | andR {n Γ Δ x A B} (hr : ⟨x, .and A B⟩ ∈ Δ) (h1 : G3KGLDerivN n Γ (⟨x, A⟩ :: Δ))
      (h2 : G3KGLDerivN n Γ (⟨x, B⟩ :: Δ)) : G3KGLDerivN (n + 1) Γ Δ
  | orL {n Γ Δ x A B} (hl : .lform ⟨x, .or A B⟩ ∈ Γ) (h1 : G3KGLDerivN n (.lform ⟨x, A⟩ :: Γ) Δ)
      (h2 : G3KGLDerivN n (.lform ⟨x, B⟩ :: Γ) Δ) : G3KGLDerivN (n + 1) Γ Δ
  | orR {n Γ Δ x A B} (hr : ⟨x, .or A B⟩ ∈ Δ)
      (h : G3KGLDerivN n Γ (⟨x, A⟩ :: ⟨x, B⟩ :: Δ)) : G3KGLDerivN (n + 1) Γ Δ
  | notL {n Γ Δ x A} (hl : .lform ⟨x, .not A⟩ ∈ Γ) (h : G3KGLDerivN n Γ (⟨x, A⟩ :: Δ)) :
      G3KGLDerivN (n + 1) Γ Δ
  | notR {n Γ Δ x A} (hr : ⟨x, .not A⟩ ∈ Δ) (h : G3KGLDerivN n (.lform ⟨x, A⟩ :: Γ) Δ) :
      G3KGLDerivN (n + 1) Γ Δ
  | impL {n Γ Δ x A B} (hl : .lform ⟨x, .imp A B⟩ ∈ Γ) (h1 : G3KGLDerivN n Γ (⟨x, A⟩ :: Δ))
      (h2 : G3KGLDerivN n (.lform ⟨x, B⟩ :: Γ) Δ) : G3KGLDerivN (n + 1) Γ Δ
  | impR {n Γ Δ x A B} (hr : ⟨x, .imp A B⟩ ∈ Δ)
      (h : G3KGLDerivN n (.lform ⟨x, A⟩ :: Γ) (⟨x, B⟩ :: Δ)) : G3KGLDerivN (n + 1) Γ Δ
  | iffL {n Γ Δ x A B} (hl : .lform ⟨x, .iff A B⟩ ∈ Γ)
      (h1 : G3KGLDerivN n (.lform ⟨x, A⟩ :: .lform ⟨x, B⟩ :: Γ) Δ)
      (h2 : G3KGLDerivN n Γ (⟨x, A⟩ :: ⟨x, B⟩ :: Δ)) : G3KGLDerivN (n + 1) Γ Δ
  | iffR {n Γ Δ x A B} (hr : ⟨x, .iff A B⟩ ∈ Δ)
      (h1 : G3KGLDerivN n (.lform ⟨x, A⟩ :: Γ) (⟨x, B⟩ :: Δ))
      (h2 : G3KGLDerivN n (.lform ⟨x, B⟩ :: Γ) (⟨x, A⟩ :: Δ)) : G3KGLDerivN (n + 1) Γ Δ
  | boxL {n Γ Δ x y A} (hrel : .rel x y ∈ Γ) (hbox : .lform ⟨x, .box A⟩ ∈ Γ)
      (h : G3KGLDerivN n (.lform ⟨y, A⟩ :: Γ) Δ) : G3KGLDerivN (n + 1) Γ Δ
  | boxR {n Γ Δ x y A} (hr : ⟨x, .box A⟩ ∈ Δ) (hfresh : LabelFresh y Γ Δ)
      (h : G3KGLDerivN n (.rel x y :: .lform ⟨y, .box A⟩ :: Γ) (⟨y, A⟩ :: Δ)) :
      G3KGLDerivN (n + 1) Γ Δ
  | irref {n Γ Δ x} (hrel : .rel x x ∈ Γ) : G3KGLDerivN n Γ Δ
  | trans {n Γ Δ x y z} (h1 : .rel x y ∈ Γ) (h2 : .rel y z ∈ Γ)
      (h : G3KGLDerivN n (.rel x z :: Γ) Δ) : G3KGLDerivN (n + 1) Γ Δ

private lemma G3KGLDerivN.succ {n Γ Δ} (h : G3KGLDerivN n Γ Δ) : G3KGLDerivN (n + 1) Γ Δ := by
  induction h with
  | initAtom hl hr => exact .initAtom hl hr | falseL hl => exact .falseL hl
  | trueR hr => exact .trueR hr | irref hr => exact .irref hr
  | andL hl _ ih => exact .andL hl ih | andR hr _ _ ih1 ih2 => exact .andR hr ih1 ih2
  | orL hl _ _ ih1 ih2 => exact .orL hl ih1 ih2 | orR hr _ ih => exact .orR hr ih
  | notL hl _ ih => exact .notL hl ih | notR hr _ ih => exact .notR hr ih
  | impL hl _ _ ih1 ih2 => exact .impL hl ih1 ih2 | impR hr _ ih => exact .impR hr ih
  | iffL hl _ _ ih1 ih2 => exact .iffL hl ih1 ih2
  | iffR hr _ _ ih1 ih2 => exact .iffR hr ih1 ih2
  | boxL hr hb _ ih => exact .boxL hr hb ih | boxR hr hf _ ih => exact .boxR hr hf ih
  | trans h1 h2 _ ih => exact .trans h1 h2 ih

private lemma G3KGLDerivN.mono {n m : ℕ} (hnm : n ≤ m) {Γ Δ} (h : G3KGLDerivN n Γ Δ) :
    G3KGLDerivN m Γ Δ := by
  induction hnm with | refl => exact h | step _ ih => exact ih.succ

private lemma G3KGLDeriv.exists_height {Γ Δ} (h : G3KGLDeriv Γ Δ) : ∃ n, G3KGLDerivN n Γ Δ := by
  induction h with
  | initAtom hl hr => exact ⟨0, .initAtom hl hr⟩
  | falseL hl => exact ⟨0, .falseL hl⟩ | trueR hr => exact ⟨0, .trueR hr⟩
  | irref hr => exact ⟨0, .irref hr⟩
  | andL hl _ ih => let ⟨n, hn⟩ := ih; exact ⟨n + 1, .andL hl hn⟩
  | andR hr _ _ ih1 ih2 =>
    obtain ⟨n1, hn1⟩ := ih1; obtain ⟨n2, hn2⟩ := ih2
    exact ⟨max n1 n2 + 1, .andR hr (hn1.mono (le_max_left _ _)) (hn2.mono (le_max_right _ _))⟩
  | orL hl _ _ ih1 ih2 =>
    obtain ⟨n1, hn1⟩ := ih1; obtain ⟨n2, hn2⟩ := ih2
    exact ⟨max n1 n2 + 1, .orL hl (hn1.mono (le_max_left _ _)) (hn2.mono (le_max_right _ _))⟩
  | orR hr _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .orR hr hn⟩
  | notL hl _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .notL hl hn⟩
  | notR hr _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .notR hr hn⟩
  | impL hl _ _ ih1 ih2 =>
    obtain ⟨n1, hn1⟩ := ih1; obtain ⟨n2, hn2⟩ := ih2
    exact ⟨max n1 n2 + 1, .impL hl (hn1.mono (le_max_left _ _)) (hn2.mono (le_max_right _ _))⟩
  | impR hr _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .impR hr hn⟩
  | iffL hl _ _ ih1 ih2 =>
    obtain ⟨n1, hn1⟩ := ih1; obtain ⟨n2, hn2⟩ := ih2
    exact ⟨max n1 n2 + 1, .iffL hl (hn1.mono (le_max_left _ _)) (hn2.mono (le_max_right _ _))⟩
  | iffR hr _ _ ih1 ih2 =>
    obtain ⟨n1, hn1⟩ := ih1; obtain ⟨n2, hn2⟩ := ih2
    exact ⟨max n1 n2 + 1, .iffR hr (hn1.mono (le_max_left _ _)) (hn2.mono (le_max_right _ _))⟩
  | boxL hr hb _ ih => let ⟨n, hn⟩ := ih; exact ⟨n + 1, .boxL hr hb hn⟩
  | boxR hr hf _ ih => let ⟨n, hn⟩ := ih; exact ⟨n + 1, .boxR hr hf hn⟩
  | trans h1 h2 _ ih => let ⟨n, hn⟩ := ih; exact ⟨n + 1, .trans h1 h2 hn⟩

private lemma G3KGLDerivN.to_deriv {n Γ Δ} (h : G3KGLDerivN n Γ Δ) : G3KGLDeriv Γ Δ := by
  induction h with
  | initAtom hl hr => exact .initAtom hl hr | falseL hl => exact .falseL hl
  | trueR hr => exact .trueR hr | irref hr => exact .irref hr
  | andL hl _ ih => exact .andL hl ih | andR hr _ _ ih1 ih2 => exact .andR hr ih1 ih2
  | orL hl _ _ ih1 ih2 => exact .orL hl ih1 ih2 | orR hr _ ih => exact .orR hr ih
  | notL hl _ ih => exact .notL hl ih | notR hr _ ih => exact .notR hr ih
  | impL hl _ _ ih1 ih2 => exact .impL hl ih1 ih2 | impR hr _ ih => exact .impR hr ih
  | iffL hl _ _ ih1 ih2 => exact .iffL hl ih1 ih2
  | iffR hr _ _ ih1 ih2 => exact .iffR hr ih1 ih2
  | boxL hr hb _ ih => exact .boxL hr hb ih | boxR hr hf _ ih => exact .boxR hr hf ih
  | trans h1 h2 _ ih => exact .trans h1 h2 ih

private lemma G3KGLDerivN.rename_and_weaken {n : ℕ} {Γ₁ : List LabelledItem}
    {Δ₁ : List LabelledForm} (h : G3KGLDerivN n Γ₁ Δ₁) (f : ℕ → ℕ)
    {Γ₂ : List LabelledItem} {Δ₂ : List LabelledForm}
    (hΓ : ∀ it ∈ Γ₁, mapItem f it ∈ Γ₂) (hΔ : ∀ lf ∈ Δ₁, mapLF f lf ∈ Δ₂) :
    G3KGLDerivN n Γ₂ Δ₂ := by
  induction h generalizing f Γ₂ Δ₂ with
  | initAtom hl hr => exact .initAtom (hΓ _ hl) (hΔ _ hr)
  | falseL hl => exact .falseL (hΓ _ hl)
  | trueR hr => exact .trueR (hΔ _ hr)
  | andL hl _ ih => exact .andL (hΓ _ hl) (ih f (mapMem_append _ [_, _] hΓ) hΔ)
  | andR hr _ _ ih1 ih2 =>
    exact .andR (hΔ _ hr) (ih1 f hΓ (mapMem_append _ [_] hΔ)) (ih2 f hΓ (mapMem_append _ [_] hΔ))
  | orL hl _ _ ih1 ih2 =>
    exact .orL (hΓ _ hl) (ih1 f (mapMem_append _ [_] hΓ) hΔ) (ih2 f (mapMem_append _ [_] hΓ) hΔ)
  | orR hr _ ih => exact .orR (hΔ _ hr) (ih f hΓ (mapMem_append _ [_, _] hΔ))
  | notL hl _ ih => exact .notL (hΓ _ hl) (ih f hΓ (mapMem_append _ [_] hΔ))
  | notR hr _ ih => exact .notR (hΔ _ hr) (ih f (mapMem_append _ [_] hΓ) hΔ)
  | impL hl _ _ ih1 ih2 =>
    exact .impL (hΓ _ hl) (ih1 f hΓ (mapMem_append _ [_] hΔ)) (ih2 f (mapMem_append _ [_] hΓ) hΔ)
  | impR hr _ ih =>
    exact .impR (hΔ _ hr) (ih f (mapMem_append _ [_] hΓ) (mapMem_append _ [_] hΔ))
  | iffL hl _ _ ih1 ih2 =>
    exact .iffL (hΓ _ hl) (ih1 f (mapMem_append _ [_, _] hΓ) hΔ)
      (ih2 f hΓ (mapMem_append _ [_, _] hΔ))
  | iffR hr _ _ ih1 ih2 =>
    exact .iffR (hΔ _ hr) (ih1 f (mapMem_append _ [_] hΓ) (mapMem_append _ [_] hΔ))
      (ih2 f (mapMem_append _ [_] hΓ) (mapMem_append _ [_] hΔ))
  | boxL hrel hbox _ ih => exact .boxL (hΓ _ hrel) (hΓ _ hbox) (ih f (mapMem_append _ [_] hΓ) hΔ)
  | @boxR _ Γ₁ Δ₁ u y A hr hfresh _ ih =>
    let y' : ℕ := freshLabel Γ₂ Δ₂
    let f' : ℕ → ℕ := Function.update f y y'
    have hf'_u : f' u = f u := update_eq_of_fresh hfresh u (labelOccurs_rform hr)
    refine .boxR (hΔ _ hr) (labelFresh_freshLabel Γ₂ Δ₂) (ih f' ?_ ?_)
    · intro it hit
      rcases List.mem_cons.mp hit with rfl | h1
      · simp only [mapItem, f', hf'_u, Function.update_self]; exact List.mem_cons_self
      · rcases List.mem_cons.mp h1 with rfl | h2
        · simp only [mapItem, mapLF, f', Function.update_self]
          exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [mapItem_update_of_fresh hfresh h2]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΓ it h2))
    · intro lf hlf
      rcases List.mem_cons.mp hlf with rfl | h1
      · simp only [mapLF, f', Function.update_self]; exact List.mem_cons_self
      · rw [mapLF_update_of_fresh hfresh h1]; exact List.mem_cons_of_mem _ (hΔ lf h1)
  | irref hrel => exact .irref (hΓ _ hrel)
  | trans h1 h2 _ ih => exact .trans (hΓ _ h1) (hΓ _ h2) (ih f (mapMem_append _ [_] hΓ) hΔ)

private lemma G3KGLDeriv.rename_and_weaken {Γ₁ : List LabelledItem} {Δ₁ : List LabelledForm}
    (h : G3KGLDeriv Γ₁ Δ₁) (f : ℕ → ℕ) (Γ₂ : List LabelledItem) (Δ₂ : List LabelledForm)
    (hΓ : ∀ it ∈ Γ₁, mapItem f it ∈ Γ₂) (hΔ : ∀ lf ∈ Δ₁, mapLF f lf ∈ Δ₂) :
    G3KGLDeriv Γ₂ Δ₂ :=
  let ⟨_, hn⟩ := h.exists_height; (hn.rename_and_weaken f hΓ hΔ).to_deriv

/-- Structural weakening of `G3KGLDeriv` under antecedent and consequent list inclusion. -/
theorem G3KGLDeriv.weaken {Γ₁ Γ₂ : List LabelledItem} {Δ₁ Δ₂ : List LabelledForm}
    (h : G3KGLDeriv Γ₁ Δ₁) (hΓ : ∀ it ∈ Γ₁, it ∈ Γ₂) (hΔ : ∀ lf ∈ Δ₁, lf ∈ Δ₂) :
    G3KGLDeriv Γ₂ Δ₂ :=
  h.rename_and_weaken id Γ₂ Δ₂ (fun it hit ↦ by rw [mapItem_id]; exact hΓ it hit) hΔ

/-- Canonical embedding of $\mathsf{G3K4}$ derivations into $\mathsf{G3KGL}$, weakening the
right-box premise by the diagonal Löb assumption $y : \Box A$. -/
theorem G3K4Deriv.toG3KGLDeriv {Γ : List LabelledItem} {Δ : List LabelledForm}
    (hd : G3K4Deriv Γ Δ) : G3KGLDeriv Γ Δ := by
  induction hd with
  | initAtom hl hr => exact .initAtom hl hr | falseL hl => exact .falseL hl
  | trueR hr => exact .trueR hr
  | andL hl _ ih => exact .andL hl ih | andR hr _ _ ih1 ih2 => exact .andR hr ih1 ih2
  | orL hl _ _ ih1 ih2 => exact .orL hl ih1 ih2 | orR hr _ ih => exact .orR hr ih
  | notL hl _ ih => exact .notL hl ih | notR hr _ ih => exact .notR hr ih
  | impL hl _ _ ih1 ih2 => exact .impL hl ih1 ih2 | impR hr _ ih => exact .impR hr ih
  | iffL hl _ _ ih1 ih2 => exact .iffL hl ih1 ih2
  | iffR hr _ _ ih1 ih2 => exact .iffR hr ih1 ih2
  | boxL hrel hbox _ ih => exact .boxL hrel hbox ih
  | boxR hr hf _ ih =>
    refine .boxR hr hf (ih.weaken (fun it hit ↦ ?_) (fun _ h ↦ h))
    exact (List.mem_cons.mp hit).elim (· ▸ List.mem_cons_self)
      (fun hm ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  | trans h1 h2 _ ih => exact .trans h1 h2 ih

private lemma G3KGLDeriv.boxL_list {x y : ℕ} {Γ : List LabelledItem} {Δ : List LabelledForm}
    (hrel : LabelledItem.rel x y ∈ Γ) :
    ∀ (bs : List GLForm), (∀ B ∈ bs, LabelledItem.lform ⟨x, .box B⟩ ∈ Γ) →
      G3KGLDeriv (bs.map (fun B ↦ .lform ⟨y, B⟩) ++ Γ) Δ → G3KGLDeriv Γ Δ
  | [], _, h => h
  | B :: rest, hboxes, h => by
    refine .boxL hrel (hboxes B List.mem_cons_self)
      (G3KGLDeriv.boxL_list (List.mem_cons_of_mem _ hrel) rest
        (fun C hC ↦ List.mem_cons_of_mem _ (hboxes C (List.mem_cons_of_mem B hC)))
        (h.weaken (fun it hit ↦ ?_) (fun _ hlf ↦ hlf)))
    rcases List.mem_cons.mp hit with rfl | h1
    · exact List.mem_append_right _ List.mem_cons_self
    · exact (List.mem_append.mp h1).elim (List.mem_append_left _)
        (fun h3 ↦ List.mem_append_right _ (List.mem_cons_of_mem _ h3))

private theorem G3KGLDerivN.elimBoxAnc :
    ∀ (n : ℕ) {Γ₁ : List LabelledItem} {Δ₁ : List LabelledForm}, G3KGLDerivN n Γ₁ Δ₁ →
      ∀ {x y : ℕ} {B : GLForm} {Γ : List LabelledItem} {Δ : List LabelledForm},
        LabelledItem.rel x y ∈ Γ → LabelledItem.lform ⟨x, .box B⟩ ∈ Γ →
        (∀ it ∈ Γ₁, it = .lform ⟨y, .box B⟩ ∨ it ∈ Γ) → (∀ lf ∈ Δ₁, lf ∈ Δ) →
        G3KGLDeriv Γ Δ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Γ₁ Δ₁ hderiv x y B Γ Δ hxy hbox hΓ hΔ
    have hmem : ∀ {it}, it ∈ Γ₁ → it ≠ .lform ⟨y, .box B⟩ → it ∈ Γ := fun hi hn ↦
      (hΓ _ hi).resolve_left hn
    have go : ∀ {k} (pfx : List LabelledItem) (dpfx : List LabelledForm),
        G3KGLDerivN k (pfx ++ Γ₁) (dpfx ++ Δ₁) → (hk : k < n := by exact Nat.lt_succ_self _) →
        G3KGLDeriv (pfx ++ Γ) (dpfx ++ Δ) :=
      fun {k} pfx dpfx hsub hk ↦ ih k hk hsub (List.mem_append_right pfx hxy)
        (List.mem_append_right pfx hbox) (memOr_append pfx hΓ) (mem_append_mono dpfx hΔ)
    cases hderiv with
    | initAtom hl hr => exact .initAtom (hmem hl (by rintro ⟨⟩)) (hΔ _ hr)
    | falseL hl => exact .falseL (hmem hl (by rintro ⟨⟩))
    | trueR hr => exact .trueR (hΔ _ hr)
    | andL hl hsub => exact .andL (hmem hl (by rintro ⟨⟩)) (go [_, _] [] hsub)
    | andR hr hsub1 hsub2 => exact .andR (hΔ _ hr) (go [] [_] hsub1) (go [] [_] hsub2)
    | orL hl hsub1 hsub2 =>
      exact .orL (hmem hl (by rintro ⟨⟩)) (go [_] [] hsub1) (go [_] [] hsub2)
    | orR hr hsub => exact .orR (hΔ _ hr) (go [] [_, _] hsub)
    | notL hl hsub => exact .notL (hmem hl (by rintro ⟨⟩)) (go [] [_] hsub)
    | notR hr hsub => exact .notR (hΔ _ hr) (go [_] [] hsub)
    | impL hl hsub1 hsub2 =>
      exact .impL (hmem hl (by rintro ⟨⟩)) (go [] [_] hsub1) (go [_] [] hsub2)
    | impR hr hsub => exact .impR (hΔ _ hr) (go [_] [_] hsub)
    | iffL hl hsub1 hsub2 =>
      exact .iffL (hmem hl (by rintro ⟨⟩)) (go [_, _] [] hsub1) (go [] [_, _] hsub2)
    | iffR hr hsub1 hsub2 => exact .iffR (hΔ _ hr) (go [_] [_] hsub1) (go [_] [_] hsub2)
    | boxL hrel hboxC hsub =>
      have hrel' : LabelledItem.rel _ _ ∈ Γ := hmem hrel (by rintro ⟨⟩)
      rcases hΓ _ hboxC with heq | hm
      · cases heq
        refine .trans hxy hrel' (.boxL List.mem_cons_self (List.mem_cons_of_mem _ hbox) ?_)
        exact ih _ (Nat.lt_succ_self _) hsub
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxy))
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbox))
          (memOr_append [_] (fun it h ↦ (hΓ it h).imp id (List.mem_cons_of_mem _))) hΔ
      · exact .boxL hrel' hm (go [_] [] hsub)
    | @boxR k _ _ u z C hr hfresh hsub =>
      let z' : ℕ := freshLabel Γ Δ
      have hsub_ren : G3KGLDerivN k
          ((.rel u z :: .lform ⟨z, .box C⟩ :: Γ₁).map (mapItem (Function.update id z z')))
          ((⟨z, C⟩ :: Δ₁).map (mapLF (Function.update id z z'))) :=
        hsub.rename_and_weaken (Function.update id z z')
          (fun _ hm ↦ List.mem_map.mpr ⟨_, hm, rfl⟩) (fun _ hm ↦ List.mem_map.mpr ⟨_, hm, rfl⟩)
      refine .boxR (hΔ _ hr) (labelFresh_freshLabel Γ Δ) ?_
      refine ih k (Nat.lt_succ_self k) hsub_ren
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxy))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbox)) ?_ ?_
      · intro it hit
        rcases List.mem_map.mp hit with ⟨orig, horig, rfl⟩
        rcases List.mem_cons.mp horig with rfl | h1
        · have hu_ne : u ≠ z := fun heq ↦ (labelFresh_iff.mp hfresh) (heq ▸ labelOccurs_rform hr)
          simp only [mapItem, Function.update_of_ne hu_ne, Function.update_self, id_eq]
          exact Or.inr List.mem_cons_self
        · rcases List.mem_cons.mp h1 with rfl | h2
          · simp only [mapItem, mapLF, Function.update_self]
            exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
          · rw [mapItem_update_of_fresh hfresh h2, mapItem_id]
            exact (hΓ orig h2).imp id
              (fun hm ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
      · intro lf hlf
        rcases List.mem_map.mp hlf with ⟨orig, horig, rfl⟩
        rcases List.mem_cons.mp horig with rfl | h1
        · simp only [mapLF, Function.update_self]; exact List.mem_cons_self
        · rw [mapLF_update_of_fresh hfresh h1, mapLF_id]
          exact List.mem_cons_of_mem _ (hΔ orig h1)
    | irref hrel => exact .irref (hmem hrel (by rintro ⟨⟩))
    | trans h1 h2 hsub =>
      exact .trans (hmem h1 (by rintro ⟨⟩)) (hmem h2 (by rintro ⟨⟩)) (go [_] [] hsub)

/-- Admissibility of K4 ancestor-box propagation in $\mathsf{G3KGL}$: if `x R y ∈ Γ` and
`x : Box B ∈ Γ`, then any derivation using `y : Box B` in the antecedent can be eliminated
into `Γ ⇒ Δ`. -/
theorem G3KGLDeriv.elimBoxAnc {Γ₁ : List LabelledItem} {Δ₁ : List LabelledForm}
    (h : G3KGLDeriv Γ₁ Δ₁) {x y : ℕ} {B : GLForm} {Γ : List LabelledItem}
    {Δ : List LabelledForm} (hxy : LabelledItem.rel x y ∈ Γ)
    (hbox : LabelledItem.lform ⟨x, .box B⟩ ∈ Γ)
    (hΓ : ∀ it ∈ Γ₁, it = .lform ⟨y, .box B⟩ ∨ it ∈ Γ) (hΔ : ∀ lf ∈ Δ₁, lf ∈ Δ) :
    G3KGLDeriv Γ Δ :=
  let ⟨n, hn⟩ := h.exists_height; G3KGLDerivN.elimBoxAnc n hn hxy hbox hΓ hΔ

private lemma G3KGLDeriv.elim_boxes_left {y : ℕ} {Δ : List LabelledForm} :
    ∀ (bs : List GLForm) (Γ : List LabelledItem),
      (∀ B ∈ bs, LabelledItem.lform ⟨0, .box B⟩ ∈ Γ) → LabelledItem.rel 0 y ∈ Γ →
      G3KGLDeriv (bs.map (fun B ↦ .lform ⟨y, .box B⟩) ++ Γ) Δ → G3KGLDeriv Γ Δ
  | [], _, _, _, h => h
  | B :: rest, Γ, hacc, hrel, hderiv => by
    have hsub : G3KGLDeriv (.lform ⟨y, .box B⟩ :: Γ) Δ := by
      refine G3KGLDeriv.elim_boxes_left rest (.lform ⟨y, .box B⟩ :: Γ)
        (fun C hC ↦ List.mem_cons_of_mem _ (hacc C (List.mem_cons_of_mem B hC)))
        (List.mem_cons_of_mem _ hrel) (hderiv.weaken (fun it hit ↦ ?_) (fun _ h ↦ h))
      rcases List.mem_append.mp hit with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨C, hC, rfl⟩
        exact (List.mem_cons.mp hC).elim (· ▸ List.mem_append_right _ List.mem_cons_self)
          fun hCr ↦ List.mem_append_left _ (List.mem_map.mpr ⟨C, hCr, rfl⟩)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
    exact hsub.elimBoxAnc hrel (hacc B List.mem_cons_self)
      (fun it hit ↦ (List.mem_cons.mp hit).elim Or.inl Or.inr) (fun _ h ↦ h)

/-- Lift a `G3KGLDeriv` for a child branch (with `B` and `Box B` for each `B ∈ boxesPos`, plus
`Box A` on the left and `A` on the right at world `0`) back to a parent sequent having
`0 : Box B` for each `B ∈ boxesPos` on the left and `0 : Box A` on the right. -/
theorem liftChildDeriv {boxesPos : List GLForm} {A : GLForm}
    {Γ : List LabelledItem} {Δ : List LabelledForm}
    (hboxes : ∀ B ∈ boxesPos, LabelledItem.lform ⟨0, .box B⟩ ∈ Γ) (hA : ⟨0, .box A⟩ ∈ Δ)
    (hchild : G3KGLDeriv
      ((boxesPos.map (fun B ↦ .lform ⟨0, B⟩)) ++
        ((A :: boxesPos).map (fun B ↦ .lform ⟨0, .box B⟩))) [⟨0, A⟩]) :
    G3KGLDeriv Γ Δ := by
  let y : ℕ := freshLabel Γ Δ
  refine .boxR hA (labelFresh_freshLabel Γ Δ) ?_
  let Γ₁ : List LabelledItem := .rel 0 y :: .lform ⟨y, .box A⟩ :: Γ
  have hboxes₁ : ∀ B ∈ boxesPos, LabelledItem.lform ⟨0, .box B⟩ ∈ Γ₁ :=
    fun B hB ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hboxes B hB))
  refine G3KGLDeriv.boxL_list List.mem_cons_self boxesPos hboxes₁ ?_
  refine G3KGLDeriv.elim_boxes_left boxesPos _
    (fun B hB ↦ List.mem_append_right _ (hboxes₁ B hB))
    (List.mem_append_right _ List.mem_cons_self) ?_
  refine hchild.rename_and_weaken (fun _ ↦ y) _ _ (fun it hit ↦ ?_) (fun lf hlf ↦ ?_)
  · rcases List.mem_append.mp hit with h1 | h2
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp h1
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨B, hB, rfl⟩))
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp h2
      exact (List.mem_cons.mp hB).elim
        (· ▸ List.mem_append_right _ (List.mem_append_right _
          (List.mem_cons_of_mem _ List.mem_cons_self)))
        fun hBp ↦ List.mem_append_left _ (List.mem_map.mpr ⟨B, hBp, rfl⟩)
  · rcases List.mem_singleton.mp hlf with rfl; exact List.mem_cons_self

/-! ### Finite `IsITF` Tree Countermodels -/

/-- A concrete finite rooted tree carrying a Boolean atomic valuation at each node; its strict
descendant relation is automatically finite, irreflexive, and transitive (`IsITF`). -/
inductive FiniteTree : Type
  /-- Tree node with Boolean valuation `val` and finite list of immediate child subtrees. -/
  | node (val : String → Bool) (children : List FiniteTree) : FiniteTree

/-- Worlds of a `FiniteTree`. -/
inductive TreeWorld : FiniteTree → Type
  /-- The root world of the tree. -/
  | root {v cs} : TreeWorld (.node v cs)
  /-- A world inside the `i`-th child subtree. -/
  | child {v cs} (i : Fin cs.length) (w : TreeWorld cs[i]) : TreeWorld (.node v cs)

/-- Depth of a `TreeWorld` (`0` at the root, strictly increasing along child edges). -/
def TreeWorld.depth : {t : FiniteTree} → TreeWorld t → ℕ
  | _, .root => 0
  | _, .child _ w => w.depth + 1

lemma TreeWorld.depth_def {t : FiniteTree} (w : TreeWorld t) :
    w.depth = match t, w with
      | .node _ _, .root => 0 | .node _ _, .child _ u => u.depth + 1 := by cases w <;> rfl
@[simp, grind =] lemma TreeWorld.depth_root {v : String → Bool} {cs : List FiniteTree} :
    (TreeWorld.root (v := v) (cs := cs)).depth = 0 := by rfl
@[simp, grind =] lemma TreeWorld.depth_child {v : String → Bool} {cs : List FiniteTree}
    (i : Fin cs.length) (w : TreeWorld cs[i]) :
    (TreeWorld.child (v := v) (cs := cs) i w).depth = w.depth + 1 := by rfl

/-- Atomic valuation at a `TreeWorld`. -/
def TreeWorld.val : {t : FiniteTree} → String → TreeWorld t → Bool
  | .node v _, s, .root => v s
  | _, s, .child _ w => w.val s

lemma TreeWorld.val_def {t : FiniteTree} (s : String) (w : TreeWorld t) :
    w.val s = match t, w with
      | .node v _, .root => v s | .node _ _, .child _ u => u.val s := by cases w <;> rfl
@[simp, grind =] lemma TreeWorld.val_root {v : String → Bool} {cs : List FiniteTree}
    (s : String) : (TreeWorld.root (v := v) (cs := cs)).val s = v s := by rfl
@[simp, grind =] lemma TreeWorld.val_child {v : String → Bool} {cs : List FiniteTree}
    (i : Fin cs.length) (w : TreeWorld cs[i]) (s : String) :
    (TreeWorld.child (v := v) (cs := cs) i w).val s = w.val s := by rfl

/-- Strict descendant accessibility relation on `TreeWorld t`. -/
inductive TreeWorld.Rel : {t : FiniteTree} → TreeWorld t → TreeWorld t → Prop
  /-- The root accesses every world in every child subtree. -/
  | fromRoot {v cs} (i : Fin cs.length) (w : TreeWorld cs[i]) :
      TreeWorld.Rel (t := .node v cs) .root (.child i w)
  /-- Accessibility inside the same child subtree. -/
  | inChild {v cs} (i : Fin cs.length) {w₁ w₂ : TreeWorld cs[i]}
      (h : TreeWorld.Rel w₁ w₂) : TreeWorld.Rel (t := .node v cs) (.child i w₁) (.child i w₂)

/-- `TreeWorld.Rel` strictly increases `TreeWorld.depth`. -/
theorem TreeWorld.depth_lt_of_rel {t : FiniteTree} {w₁ w₂ : TreeWorld t}
    (h : TreeWorld.Rel w₁ w₂) : w₁.depth < w₂.depth := by
  induction h with | fromRoot _ _ => simp | inChild _ _ ih => simp [ih]

/-- `TreeWorld.Rel` is irreflexive. -/
theorem TreeWorld.rel_irrefl {t : FiniteTree} (w : TreeWorld t) : ¬ TreeWorld.Rel w w :=
  fun h ↦ Nat.lt_irrefl _ (depth_lt_of_rel h)

/-- `TreeWorld.Rel` is transitive. -/
theorem TreeWorld.rel_trans {t : FiniteTree} {w₁ w₂ w₃ : TreeWorld t}
    (h₁₂ : TreeWorld.Rel w₁ w₂) (h₂₃ : TreeWorld.Rel w₂ w₃) : TreeWorld.Rel w₁ w₃ := by
  induction h₁₂ with
  | fromRoot i _ => cases h₂₃ with | inChild _ _ => exact .fromRoot i _
  | inChild i _ ih => cases h₂₃ with | inChild _ h₂₃' => exact .inChild i (ih h₂₃')

private def TreeWorld.all : (t : FiniteTree) → List (TreeWorld t)
  | .node _ cs =>
    .root :: (List.finRange cs.length).flatMap (fun i ↦ (all cs[i]).map (.child i))
termination_by t => sizeOf t
decreasing_by
  have hle : sizeOf cs[i] < sizeOf cs := List.sizeOf_lt_of_mem (List.getElem_mem i.2)
  simp only [FiniteTree.node.sizeOf_spec]; omega

private theorem TreeWorld.mem_all : ∀ {t : FiniteTree} (w : TreeWorld t), w ∈ TreeWorld.all t
  | .node _ _, .root => by rw [TreeWorld.all]; exact List.mem_cons_self
  | .node _ cs, .child i w => by
    rw [TreeWorld.all]
    exact List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨w, mem_all w, rfl⟩⟩)
termination_by t _ => sizeOf t
decreasing_by
  have hle : sizeOf cs[i] < sizeOf cs := List.sizeOf_lt_of_mem (List.getElem_mem i.2)
  simp only [FiniteTree.node.sizeOf_spec]; omega

/-- Root world of any `FiniteTree`. -/
def FiniteTree.rootWorld : (t : FiniteTree) → TreeWorld t
  | .node _ _ => .root

lemma FiniteTree.rootWorld_def (t : FiniteTree) :
    t.rootWorld = match t with | .node _ _ => .root := by cases t; rfl

/-- The root world of `FiniteTree.node v cs` is `TreeWorld.root`. -/
@[simp] theorem FiniteTree.rootWorld_node (v : String → Bool) (cs : List FiniteTree) :
    (FiniteTree.node v cs).rootWorld = .root := by rfl

/-- `(Set.univ, TreeWorld.Rel)` on any `FiniteTree` is a genuine `IsITF` Kripke frame. -/
theorem FiniteTree.isITF (t : FiniteTree) : IsITF (Set.univ, @TreeWorld.Rel t) := by
  rw [isITF_iff]
  refine ⟨⟨t.rootWorld, trivial⟩, fun _ _ _ ↦ ⟨trivial, trivial⟩, ?_,
    fun w _ ↦ TreeWorld.rel_irrefl w, fun _ _ _ _ _ _ h₁ h₂ ↦ TreeWorld.rel_trans h₁ h₂⟩
  have huniv : (Set.univ : Set (TreeWorld t)) = {w | w ∈ TreeWorld.all t} := by
    ext w; simp [TreeWorld.mem_all]
  rw [huniv]; exact (TreeWorld.all t).finite_toSet

/-- Generated-subframe invariance for child subtrees of a `FiniteTree`. -/
theorem TreeWorld.holds_child_iff {v : String → Bool} {cs : List FiniteTree}
    (i : Fin cs.length) (p : GLForm) (w : TreeWorld cs[i]) :
    Holds (Set.univ, @TreeWorld.Rel (.node v cs)) (fun a u ↦ u.val a = Bool.true) p (.child i w) ↔
      Holds (Set.univ, @TreeWorld.Rel cs[i]) (fun a u ↦ u.val a = Bool.true) p w := by
  induction p generalizing w with
  | false => simp | true => simp | atom _ => simp
  | not _ ih => simp [ih w]
  | and _ _ ihq ihr => simp [ihq w, ihr w]
  | or _ _ ihq ihr => simp [ihq w, ihr w]
  | imp _ _ ihq ihr => simp [ihq w, ihr w]
  | iff _ _ ihq ihr => simp [ihq w, ihr w]
  | box _ ih =>
    simp only [holds_box, Set.mem_univ, true_and]
    exact ⟨fun h u hwu ↦ (ih u).mp (h (.child i u) (.inChild i hwu)),
      fun h u hrel ↦ by cases hrel with | inChild _ hwu => exact (ih _).mpr (h _ hwu)⟩

/-- Root-forcing shorthand `t.HoldsAtRoot p` on the canonical `IsITF` frame of `t`. -/
def FiniteTree.HoldsAtRoot (t : FiniteTree) (p : GLForm) : Prop :=
  Holds (Set.univ, @TreeWorld.Rel t) (fun a u ↦ u.val a = Bool.true) p t.rootWorld

lemma FiniteTree.holdsAtRoot_def (t : FiniteTree) (p : GLForm) :
    t.HoldsAtRoot p =
      Holds (Set.univ, @TreeWorld.Rel t) (fun a u ↦ u.val a = Bool.true) p t.rootWorld := by rfl
@[simp] lemma FiniteTree.holdsAtRoot_false (t : FiniteTree) : ¬ t.HoldsAtRoot .false := by
  simp [FiniteTree.holdsAtRoot_def]
@[simp] lemma FiniteTree.holdsAtRoot_true (t : FiniteTree) : t.HoldsAtRoot .true := by
  simp [FiniteTree.holdsAtRoot_def]
@[simp, grind =] lemma FiniteTree.holdsAtRoot_atom (v : String → Bool) (cs : List FiniteTree)
    (s : String) : (FiniteTree.node v cs).HoldsAtRoot (.atom s) ↔ v s = Bool.true := by
  simp [FiniteTree.holdsAtRoot_def]
@[simp, grind =] lemma FiniteTree.holdsAtRoot_not (t : FiniteTree) (p : GLForm) :
    t.HoldsAtRoot (.not p) ↔ ¬ t.HoldsAtRoot p := by simp [FiniteTree.holdsAtRoot_def]
@[simp, grind =] lemma FiniteTree.holdsAtRoot_and (t : FiniteTree) (p q : GLForm) :
    t.HoldsAtRoot (.and p q) ↔ t.HoldsAtRoot p ∧ t.HoldsAtRoot q := by
  simp [FiniteTree.holdsAtRoot_def]
@[simp, grind =] lemma FiniteTree.holdsAtRoot_or (t : FiniteTree) (p q : GLForm) :
    t.HoldsAtRoot (.or p q) ↔ t.HoldsAtRoot p ∨ t.HoldsAtRoot q := by
  simp [FiniteTree.holdsAtRoot_def]
@[simp, grind =] lemma FiniteTree.holdsAtRoot_imp (t : FiniteTree) (p q : GLForm) :
    t.HoldsAtRoot (.imp p q) ↔ (t.HoldsAtRoot p → t.HoldsAtRoot q) := by
  simp [FiniteTree.holdsAtRoot_def]
@[simp, grind =] lemma FiniteTree.holdsAtRoot_iff (t : FiniteTree) (p q : GLForm) :
    t.HoldsAtRoot (.iff p q) ↔ (t.HoldsAtRoot p ↔ t.HoldsAtRoot q) := by
  simp [FiniteTree.holdsAtRoot_def]

private lemma FiniteTree.holds_box_of_root {t : FiniteTree} {p : GLForm}
    (hroot : t.HoldsAtRoot p) (hbox : t.HoldsAtRoot (.box p)) :
    ∀ u : TreeWorld t,
      Holds (Set.univ, @TreeWorld.Rel t) (fun a w ↦ w.val a = Bool.true) p u := by
  rw [FiniteTree.holdsAtRoot_def] at hroot hbox; rw [holds_box] at hbox
  cases t with | node _ _ =>
    intro u; cases u with
    | root => exact hroot
    | child j u' => exact hbox (.child j u') ⟨trivial, .fromRoot j u'⟩

/-- Exact root characterization for $\Box p$ on a `FiniteTree`:
`(.node v cs).HoldsAtRoot (.box p)` holds iff every child `c ∈ cs` forces both `p` and $\Box p$
at its root. -/
theorem FiniteTree.holdsAtRoot_box_iff (v : String → Bool) (cs : List FiniteTree) (p : GLForm) :
    (FiniteTree.node v cs).HoldsAtRoot (.box p) ↔
      ∀ c ∈ cs, c.HoldsAtRoot p ∧ c.HoldsAtRoot (.box p) := by
  rw [FiniteTree.holdsAtRoot_def, holds_box]
  constructor
  · intro h c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    let idx : Fin cs.length := ⟨i, hi⟩
    refine ⟨?_, ?_⟩
    · rw [FiniteTree.holdsAtRoot_def]
      exact (TreeWorld.holds_child_iff idx p cs[idx].rootWorld).mp
        (h (.child idx cs[idx].rootWorld) ⟨trivial, .fromRoot idx cs[idx].rootWorld⟩)
    · rw [FiniteTree.holdsAtRoot_def, holds_box]
      intro u ⟨_, hrel⟩
      exact (TreeWorld.holds_child_iff idx p u).mp (h (.child idx u) ⟨trivial, .fromRoot idx u⟩)
  · intro h u ⟨_, hrel⟩
    cases hrel with
    | fromRoot idx u' =>
      obtain ⟨hroot, hbox⟩ := h cs[idx] (List.getElem_mem idx.2)
      rw [TreeWorld.holds_child_iff idx p u']; exact FiniteTree.holds_box_of_root hroot hbox u'

/-- A certified finite `IsITF` countermodel for `p` extracted from a failed $\mathsf{G3KGL}$ proof
search: a `FiniteTree` whose root world falsifies `p`. -/
structure G3KGLCountermodel (p : GLForm) : Type where
  /-- Underlying finite rooted tree (whose strict descendant frame is `IsITF`). -/
  tree : FiniteTree
  /-- Falsification of `p` at the root world of `tree`. -/
  falsifies : ¬ tree.HoldsAtRoot p

/-- Every `G3KGLCountermodel p` refutes `GLProves p` via `gl_itf_valid`. -/
theorem G3KGLCountermodel.not_glProves {p : GLForm} (M : G3KGLCountermodel p) : ¬ GLProves p := by
  intro hprov; apply M.falsifies; rw [FiniteTree.holdsAtRoot_def]
  exact holdsIn_iff.mp
    (valid_iff.mp (gl_itf_valid hprov) _ (mem_itfClass_iff.mpr M.tree.isITF))
    (fun a u ↦ u.val a = Bool.true) M.tree.rootWorld trivial

end Papers.arxiv_2205_03659.GLForm
