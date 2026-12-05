module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: G. A. Kavvos and Daniel Gratzer,
"Under Lock and Key: A Proof System for a Multimodal Logic", arXiv:2211.06217 (v2),
https://arxiv.org/abs/2211.06217 (DOI: 10.1017/bsl.2023.14). Original paper copyright (c) 2022
G. A. Kavvos and Daniel Gratzer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2211_06217.CurryHoward

/-!
# Nominal Alpha-Equivalence and Metatheorem Recovery via Term Erasure

Formalization of capture-respecting free-variable renaming (`PreTerm.renameFree`), nominal
α-equivalence (`AlphaEq`), bound-variable refreshment (`HasType.exists_alphaEq_fresh`),
capture-free variable weakening and modal cut up to α-equivalence (`HasType.varWk_alpha` and
`HasType.cut_alpha` with zero syntactic bound-variable hypotheses under `[Infinite TermVar]`), a
sharp raw-syntax counterexample when capture avoidance is omitted, and direct recovery of the
Section 3.5 logical metatheorems from the Section 5.1 lambda-calculus metatheorems via Curry–Howard
erasure (`smtt.tex` lines 1004–1005 and 1568–1583) in G. A. Kavvos and Daniel Gratzer, *Under Lock
and Key: A Proof System for a Multimodal Logic* (arXiv:2211.06217v2).

## Main declarations

- **Nominal α-equivalence**: `PreTerm.renameFree`, `PreTerm.boundVar_renameFree`, and
  `MultimodalLogic.AlphaEq`.
- **Capture-free structural and cut rules**: `HasType.exists_alphaEq_fresh`, `HasType.varWk_alpha`,
  `HasType.cut_alpha`, and `MultimodalLogic.not_hasType_cut_without_capture_avoidance`.
- **Erasure recovery of Section 3.5 metatheorems**: `Derives.weakening_via_terms`,
  `Derives.exchange_via_terms`, `Derives.lock_weakening_via_terms`, and `Derives.cut_via_terms`.

## Source correspondence

- `smtt.tex` (Section 3.5, lines 1004–1005; Section 5 and
  Subsection 5.1, lines 1568–1583).
-/

public section

namespace Papers.arxiv_2211_06217

universe w v u u' u''

namespace MultimodalLogic

open CategoryTheory Bicategory

/-! ### Capture-respecting renaming and nominal α-equivalence -/

section AlphaEquivalence

variable {M : Type u} [Bicategory.{w, v} M] {PropVar : Type u'} {TermVar : Type u''}

private theorem exists_fresh_var [Infinite TermVar] (S : Finset TermVar) (L : List TermVar) :
    ∃ x : TermVar, x ∉ S ∧ x ∉ L := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (S ∪ L.toFinset)
  exact ⟨x, fun hS ↦ hx (Finset.mem_union_left _ hS),
    fun hL ↦ hx (Finset.mem_union_right _ (List.mem_toFinset.mpr hL))⟩

/-- Capture-respecting renaming of free occurrences of `x` to `x'` inside a proof pre-term. -/
noncomputable def PreTerm.renameFree (x x' : TermVar) :
    PreTerm M PropVar TermVar → PreTerm M PropVar TermVar
  | .var z α => by classical exact (if z = x then .var x' α else .var z α)
  | .unit => .unit
  | .absurd A M₀ => .absurd A (M₀.renameFree x x')
  | .pair M₁ M₂ => .pair (M₁.renameFree x x') (M₂.renameFree x x')
  | .fst P => .fst (P.renameFree x x')
  | .snd P => .snd (P.renameFree x x')
  | .lam y ξ A M₀ => by
      classical exact (if y = x then .lam y ξ A M₀ else .lam y ξ A (M₀.renameFree x x'))
  | .app ξ M₁ M₂ => .app ξ (M₁.renameFree x x') (M₂.renameFree x x')
  | .inl M₀ => .inl (M₀.renameFree x x')
  | .inr M₀ => .inr (M₀.renameFree x x')
  | .case m₀ M₀ y₁ A P y₂ B Q => by
      classical exact (.case m₀ (M₀.renameFree x x')
        y₁ A (if y₁ = x then P else P.renameFree x x')
        y₂ B (if y₂ = x then Q else Q.renameFree x x'))
  | .mod ξ M₀ => .mod ξ (M₀.renameFree x x')
  | .letMod ρ ξ y A M₀ N₀ => by
      classical exact (.letMod ρ ξ y A (M₀.renameFree x x')
        (if y = x then N₀ else N₀.renameFree x x'))

/-- Free-variable renaming leaves the bound variables of a pre-term unchanged. -/
@[simp] theorem PreTerm.boundVar_renameFree (x x' : TermVar)
    (M₀ : PreTerm M PropVar TermVar) (z : TermVar) :
    (M₀.renameFree x x').BoundVar z ↔ M₀.BoundVar z := by
  classical
  induction M₀ with
  | var _ _ =>
    dsimp [PreTerm.renameFree]
    split_ifs <;> simp
  | unit => rfl
  | absurd _ _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | mod _ _ ih =>
    simp [PreTerm.renameFree, ih]
  | pair _ _ ih₁ ih₂ | app _ _ _ ih₁ ih₂ =>
    simp [PreTerm.renameFree, ih₁, ih₂]
  | lam _ _ _ _ ih =>
    dsimp [PreTerm.renameFree]
    split_ifs <;> simp [ih]
  | case _ _ y₁ _ P y₂ _ Q ihM ihP ihQ =>
    dsimp [PreTerm.renameFree]
    have hP : (if y₁ = x then P else P.renameFree x x').BoundVar z ↔ P.BoundVar z := by
      split_ifs <;> simp [ihP]
    have hQ : (if y₂ = x then Q else Q.renameFree x x').BoundVar z ↔ Q.BoundVar z := by
      split_ifs <;> simp [ihQ]
    simp [ihM, hP, hQ]
  | letMod _ _ y _ _ N₀ ihM ihN =>
    dsimp [PreTerm.renameFree]
    have hN : (if y = x then N₀ else N₀.renameFree x x').BoundVar z ↔ N₀.BoundVar z := by
      split_ifs <;> simp [ihN]
    simp [ihM, hN]

/-- Equivalence relation `AlphaEq M₁ M₂` generated by congruent α-renaming of bound variables in
`lam`, `case`, and `letMod` to variables not occurring in the binder body. -/
inductive AlphaEq : PreTerm M PropVar TermVar → PreTerm M PropVar TermVar → Prop where
  /-- Reflexivity of α-equivalence. -/
  | refl (M₀ : PreTerm M PropVar TermVar) : AlphaEq M₀ M₀
  /-- Symmetry of α-equivalence. -/
  | symm {M₁ M₂ : PreTerm M PropVar TermVar} : AlphaEq M₁ M₂ → AlphaEq M₂ M₁
  /-- Transitivity of α-equivalence. -/
  | trans {M₁ M₂ M₃ : PreTerm M PropVar TermVar} :
      AlphaEq M₁ M₂ → AlphaEq M₂ M₃ → AlphaEq M₁ M₃
  /-- Congruence under `absurd`. -/
  | absurd (A : PreFormula M PropVar) {M₁ M₂ : PreTerm M PropVar TermVar} :
      AlphaEq M₁ M₂ → AlphaEq (.absurd A M₁) (.absurd A M₂)
  /-- Congruence under `pair`. -/
  | pair {M₁ M₂ N₁ N₂ : PreTerm M PropVar TermVar} :
      AlphaEq M₁ M₂ → AlphaEq N₁ N₂ → AlphaEq (.pair M₁ N₁) (.pair M₂ N₂)
  /-- Congruence under `fst`. -/
  | fst {P₁ P₂ : PreTerm M PropVar TermVar} : AlphaEq P₁ P₂ → AlphaEq (.fst P₁) (.fst P₂)
  /-- Congruence under `snd`. -/
  | snd {P₁ P₂ : PreTerm M PropVar TermVar} : AlphaEq P₁ P₂ → AlphaEq (.snd P₁) (.snd P₂)
  /-- Congruence under `lam`. -/
  | lam (x : TermVar) {n m : M} (μ : n ⟶ m) (A : PreFormula M PropVar)
      {M₁ M₂ : PreTerm M PropVar TermVar} :
      AlphaEq M₁ M₂ → AlphaEq (.lam x μ A M₁) (.lam x μ A M₂)
  /-- Congruence under `app`. -/
  | app {n m : M} (μ : n ⟶ m) {M₁ M₂ N₁ N₂ : PreTerm M PropVar TermVar} :
      AlphaEq M₁ M₂ → AlphaEq N₁ N₂ → AlphaEq (.app μ M₁ N₁) (.app μ M₂ N₂)
  /-- Congruence under `inl`. -/
  | inl {M₁ M₂ : PreTerm M PropVar TermVar} : AlphaEq M₁ M₂ → AlphaEq (.inl M₁) (.inl M₂)
  /-- Congruence under `inr`. -/
  | inr {M₁ M₂ : PreTerm M PropVar TermVar} : AlphaEq M₁ M₂ → AlphaEq (.inr M₁) (.inr M₂)
  /-- Congruence under `case`. -/
  | case (m : M) {M₁ M₂ P₁ P₂ Q₁ Q₂ : PreTerm M PropVar TermVar}
      (x : TermVar) (A : PreFormula M PropVar) (y : TermVar) (B : PreFormula M PropVar) :
      AlphaEq M₁ M₂ → AlphaEq P₁ P₂ → AlphaEq Q₁ Q₂ →
      AlphaEq (.case m M₁ x A P₁ y B Q₁) (.case m M₂ x A P₂ y B Q₂)
  /-- Congruence under `mod`. -/
  | mod {n m : M} (μ : n ⟶ m) {M₁ M₂ : PreTerm M PropVar TermVar} :
      AlphaEq M₁ M₂ → AlphaEq (.mod μ M₁) (.mod μ M₂)
  /-- Congruence under `letMod`. -/
  | letMod {o n m : M} (μ : n ⟶ m) (ν : o ⟶ n) (x : TermVar) (A : PreFormula M PropVar)
      {M₁ M₂ N₁ N₂ : PreTerm M PropVar TermVar} :
      AlphaEq M₁ M₂ → AlphaEq N₁ N₂ →
      AlphaEq (.letMod μ ν x A M₁ N₁) (.letMod μ ν x A M₂ N₂)
  /-- α-conversion of `lam` to a fresh variable `x' ∉ M₀.allVars`. -/
  | alphaLam (x x' : TermVar) {n m : M} (μ : n ⟶ m) (A : PreFormula M PropVar)
      (M₀ : PreTerm M PropVar TermVar) (hx' : x' ∉ M₀.allVars) :
      AlphaEq (.lam x μ A M₀) (.lam x' μ A (M₀.renameFree x x'))
  /-- α-conversion of the left branch binder in `case` to `x' ∉ P.allVars`. -/
  | alphaCaseLeft (m : M) (M₀ : PreTerm M PropVar TermVar) (x x' : TermVar)
      (A : PreFormula M PropVar) (P : PreTerm M PropVar TermVar) (y : TermVar)
      (B : PreFormula M PropVar) (Q : PreTerm M PropVar TermVar) (hx' : x' ∉ P.allVars) :
      AlphaEq (.case m M₀ x A P y B Q) (.case m M₀ x' A (P.renameFree x x') y B Q)
  /-- α-conversion of the right branch binder in `case` to `y' ∉ Q.allVars`. -/
  | alphaCaseRight (m : M) (M₀ : PreTerm M PropVar TermVar) (x : TermVar)
      (A : PreFormula M PropVar) (P : PreTerm M PropVar TermVar) (y y' : TermVar)
      (B : PreFormula M PropVar) (Q : PreTerm M PropVar TermVar) (hy' : y' ∉ Q.allVars) :
      AlphaEq (.case m M₀ x A P y B Q) (.case m M₀ x A P y' B (Q.renameFree y y'))
  /-- α-conversion of the binder in `letMod` to `x' ∉ N₀.allVars`. -/
  | alphaLetMod {o n m : M} (μ : n ⟶ m) (ν : o ⟶ n) (x x' : TermVar)
      (A : PreFormula M PropVar) (M₀ N₀ : PreTerm M PropVar TermVar)
      (hx' : x' ∉ N₀.allVars) :
      AlphaEq (.letMod μ ν x A M₀ N₀) (.letMod μ ν x' A M₀ (N₀.renameFree x x'))

end AlphaEquivalence

/-! ### Bound-variable refreshment and capture-free structural / cut rules -/

section StrictAlpha

variable {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M]
  {PropVar : Type u'} {TermVar : Type u''}

private theorem renameFree_aux {Ξ : TermPreContext M PropVar TermVar}
    {M₀ : PreTerm M PropVar TermVar} {C : PreFormula M PropVar} {p : M}
    (hM : HasType Ξ M₀ C p)
    {Γ Θ : TermPreContext M PropVar TermVar} {x x' : TermVar} {n₀ m₀ : M}
    {μ₀ : n₀ ⟶ m₀} {A₁ : PreFormula M PropVar}
    (hEq : EqTermCx ((Γ.ext x μ₀ A₁).append Θ) Ξ p)
    (hCx' : ((Γ.ext x' μ₀ A₁).append Θ).IsCx p)
    (hFresh : ¬ M₀.BoundVar x') :
    HasType ((Γ.ext x' μ₀ A₁).append Θ) (M₀.renameFree x x') C p := by
  classical
  induction hM generalizing Θ with
  | conv hEq' _ ih => exact ih (hEq.trans hEq'.symm) hCx' hFresh
  | @var Γ₀ Θ₀ z n_var d_var _ _ ρ A₀ _ hΘ₀ hdisj₀ α =>
    rcases TermPreContext.isCx_append_iff.mp hEq.left_isCx with ⟨hdisj, m₁, hΓx, hΘ⟩
    rcases TermPreContext.isCx_ext_iff.mp hΓx with ⟨hm₁, _, _, _⟩; subst m₁
    rcases (TermPreContext.disjointVars_ext_left_iff _ _ _ _ _).mp hdisj with ⟨hxΘ, _⟩
    rcases TermPreContext.isCx_append_iff.mp hCx' with ⟨hdisj', m₂, hΓx', _⟩
    rcases TermPreContext.isCx_ext_iff.mp hΓx' with ⟨hm₂, _, hx'Γ, _⟩; subst m₂
    rcases (TermPreContext.disjointVars_ext_left_iff _ _ _ _ _).mp hdisj' with ⟨hx'Θ, _⟩
    have hzΘ₀ := hdisj₀.not_mem_right ((TermPreContext.memVar_ext_iff _ _ _ _ _).mpr (Or.inl rfl))
    have hV := hEq.symm.varIn_iff.mp (TermPreContext.VarIn.of_append_ext hzΘ₀ hΘ₀)
    dsimp [PreTerm.renameFree]
    split_ifs with hzx
    · subst z
      rcases (TermPreContext.varIn_append_iff hΘ).mp hV with hVΘ | ⟨_, L_Γ, hVΓ, hL⟩
      · exact absurd hVΘ.memVar hxΘ
      · injection hVΓ.unique (.here μ₀ A₁) with hn' h₁'
        subst n_var
        injection h₁' with hd' h₂'
        subst d_var
        injection h₂' with hρ h₃'
        injection h₃' with hA₀ hL₀
        subst ρ A₀ L_Γ
        exact .of_varIn hCx' ((TermPreContext.varIn_append_iff hΘ).mpr
          (Or.inr ⟨hx'Θ, 𝟙 m₀, .here μ₀ A₁, hL⟩)) α
    · rcases (TermPreContext.varIn_append_iff hΘ).mp hV with hVΘ | ⟨hzΘ, L_Γ, hVΓ, hL⟩
      · exact .of_varIn hCx' ((TermPreContext.varIn_append_iff hΘ).mpr (Or.inl hVΘ)) α
      · cases hVΓ with
        | here => exact absurd rfl hzx
        | ext hVΓ₀ _ =>
          have hzx' : z ≠ x' := fun h ↦ hx'Γ (h ▸ hVΓ₀.memVar)
          have hV' := (TermPreContext.varIn_append_iff hΘ).mpr
            (Or.inr ⟨hzΘ, L_Γ, hVΓ₀.ext hzx' μ₀ A₁, hL⟩)
          exact .of_varIn hCx' hV' α
  | unit _ => exact .unit hCx'
  | absurd _ hC ih =>
    simp only [PreTerm.boundVar_absurd] at hFresh
    exact .absurd (ih hEq hCx' hFresh) hC
  | pair _ _ ih₁ ih₂ =>
    simp only [PreTerm.boundVar_pair, not_or] at hFresh
    exact .pair (ih₁ hEq hCx' hFresh.1) (ih₂ hEq hCx' hFresh.2)
  | fst _ ih =>
    simp only [PreTerm.boundVar_fst] at hFresh
    exact .fst (ih hEq hCx' hFresh)
  | snd _ ih =>
    simp only [PreTerm.boundVar_snd] at hFresh
    exact .snd (ih hEq hCx' hFresh)
  | @lam Ξ₀ w _ p₀ ξ D _ _ hBody ih =>
    simp only [PreTerm.boundVar_lam, not_or] at hFresh
    rcases TermPreContext.isCx_ext_iff.mp hBody.isCx with ⟨_, _, hwΞ, hD⟩
    have hw_old : ¬ ((Γ.ext x μ₀ A₁).append Θ).MemVar w :=
      fun hm ↦ hwΞ ((hEq.memVar_iff w).mp hm)
    have hwx : w ≠ x := fun h ↦ hw_old (by simp [h])
    have hw_new : ¬ ((Γ.ext x' μ₀ A₁).append Θ).MemVar w := by
      simp only [TermPreContext.memVar_append_iff, TermPreContext.memVar_ext_iff] at hw_old ⊢
      exact fun h ↦ h.elim (fun h₁ ↦ h₁.elim (fun h' ↦ hFresh.1 h'.symm)
        (fun hΓ ↦ hw_old (Or.inl (Or.inr hΓ)))) (fun hΘ ↦ hw_old (Or.inr hΘ))
    have hEq_ext : EqTermCx ((Γ.ext x μ₀ A₁).append (Θ.ext w ξ D)) (Ξ₀.ext w ξ D) p₀ := by
      rw [TermPreContext.append_ext]; exact hEq.ext hw_old ξ hD
    have hCx_ext : ((Γ.ext x' μ₀ A₁).append (Θ.ext w ξ D)).IsCx p₀ := by
      rw [TermPreContext.append_ext]; exact hCx'.ext hw_new ξ hD
    have hBody' := ih hEq_ext hCx_ext hFresh.2
    rw [TermPreContext.append_ext] at hBody'
    simp only [PreTerm.renameFree, hwx, ↓reduceIte]
    exact .lam ξ hBody'
  | @app Ξ₀ q₀ p₀ ξ _ _ _ _ _ _ ih₁ ih₂ =>
    simp only [PreTerm.boundVar_app, not_or] at hFresh
    have hEq_l : EqTermCx ((Γ.ext x μ₀ A₁).append (Θ.lock ξ)) (Ξ₀.lock ξ) q₀ := by
      rw [TermPreContext.append_lock]; exact hEq.lock ξ
    have hCx_l : ((Γ.ext x' μ₀ A₁).append (Θ.lock ξ)).IsCx q₀ := by
      rw [TermPreContext.append_lock]; exact hCx'.lock ξ
    have h₂ := ih₂ hEq_l hCx_l hFresh.2
    rw [TermPreContext.append_lock] at h₂
    exact .app ξ (ih₁ hEq hCx' hFresh.1) h₂
  | inl _ hB ih =>
    simp only [PreTerm.boundVar_inl] at hFresh
    exact .inl (ih hEq hCx' hFresh) hB
  | inr _ hA ih =>
    simp only [PreTerm.boundVar_inr] at hFresh
    exact .inr (ih hEq hCx' hFresh) hA
  | @case Ξ₀ _ _ _ y₁ y₂ D₁ D₂ _ p₀ _ hP hQ ihM ihP ihQ =>
    simp only [PreTerm.boundVar_case, not_or] at hFresh
    rcases hFresh with ⟨hfM, hfy₁, hfP, hfy₂, hfQ⟩
    rcases TermPreContext.isCx_ext_iff.mp hP.isCx with ⟨_, _, hy₁Ξ, hD₁⟩
    rcases TermPreContext.isCx_ext_iff.mp hQ.isCx with ⟨_, _, hy₂Ξ, hD₂⟩
    have hy₁_old : ¬ ((Γ.ext x μ₀ A₁).append Θ).MemVar y₁ :=
      fun hm ↦ hy₁Ξ ((hEq.memVar_iff y₁).mp hm)
    have hy₂_old : ¬ ((Γ.ext x μ₀ A₁).append Θ).MemVar y₂ :=
      fun hm ↦ hy₂Ξ ((hEq.memVar_iff y₂).mp hm)
    have hy₁x : y₁ ≠ x := fun h ↦ hy₁_old (by simp [h])
    have hy₂x : y₂ ≠ x := fun h ↦ hy₂_old (by simp [h])
    have hy₁_new : ¬ ((Γ.ext x' μ₀ A₁).append Θ).MemVar y₁ := by
      simp only [TermPreContext.memVar_append_iff, TermPreContext.memVar_ext_iff] at hy₁_old ⊢
      exact fun h ↦ h.elim (fun h₁ ↦ h₁.elim (fun h' ↦ hfy₁ h'.symm)
        (fun hΓ ↦ hy₁_old (Or.inl (Or.inr hΓ)))) (fun hΘ ↦ hy₁_old (Or.inr hΘ))
    have hy₂_new : ¬ ((Γ.ext x' μ₀ A₁).append Θ).MemVar y₂ := by
      simp only [TermPreContext.memVar_append_iff, TermPreContext.memVar_ext_iff] at hy₂_old ⊢
      exact fun h ↦ h.elim (fun h₁ ↦ h₁.elim (fun h' ↦ hfy₂ h'.symm)
        (fun hΓ ↦ hy₂_old (Or.inl (Or.inr hΓ)))) (fun hΘ ↦ hy₂_old (Or.inr hΘ))
    have hEqP : EqTermCx ((Γ.ext x μ₀ A₁).append (Θ.ext y₁ (𝟙 p₀) D₁))
        (Ξ₀.ext y₁ (𝟙 p₀) D₁) p₀ := by
      rw [TermPreContext.append_ext]; exact hEq.ext hy₁_old (𝟙 p₀) hD₁
    have hEqQ : EqTermCx ((Γ.ext x μ₀ A₁).append (Θ.ext y₂ (𝟙 p₀) D₂))
        (Ξ₀.ext y₂ (𝟙 p₀) D₂) p₀ := by
      rw [TermPreContext.append_ext]; exact hEq.ext hy₂_old (𝟙 p₀) hD₂
    have hCxP : ((Γ.ext x' μ₀ A₁).append (Θ.ext y₁ (𝟙 p₀) D₁)).IsCx p₀ := by
      rw [TermPreContext.append_ext]; exact hCx'.ext hy₁_new (𝟙 p₀) hD₁
    have hCxQ : ((Γ.ext x' μ₀ A₁).append (Θ.ext y₂ (𝟙 p₀) D₂)).IsCx p₀ := by
      rw [TermPreContext.append_ext]; exact hCx'.ext hy₂_new (𝟙 p₀) hD₂
    have hP' := ihP hEqP hCxP hfP; have hQ' := ihQ hEqQ hCxQ hfQ
    rw [TermPreContext.append_ext] at hP' hQ'
    simp only [PreTerm.renameFree, hy₁x, hy₂x, ↓reduceIte]
    exact .case (ihM hEq hCx' hfM) hP' hQ'
  | @mod Ξ₀ q₀ _ ξ _ _ _ ih =>
    simp only [PreTerm.boundVar_mod] at hFresh
    have hEq_l : EqTermCx ((Γ.ext x μ₀ A₁).append (Θ.lock ξ)) (Ξ₀.lock ξ) q₀ := by
      rw [TermPreContext.append_lock]; exact hEq.lock ξ
    have hCx_l : ((Γ.ext x' μ₀ A₁).append (Θ.lock ξ)).IsCx q₀ := by
      rw [TermPreContext.append_lock]; exact hCx'.lock ξ
    have h' := ih hEq_l hCx_l hFresh
    rw [TermPreContext.append_lock] at h'
    exact .mod ξ h'
  | @letMod Ξ₀ _ q₀ p₀ ρ ξ w D _ _ _ _ hN ihM ihN =>
    simp only [PreTerm.boundVar_letMod, not_or] at hFresh
    rcases hFresh with ⟨hfM, hfw, hfN⟩
    rcases TermPreContext.isCx_ext_iff.mp hN.isCx with ⟨_, _, hwΞ, hD⟩
    have hw_old : ¬ ((Γ.ext x μ₀ A₁).append Θ).MemVar w :=
      fun hm ↦ hwΞ ((hEq.memVar_iff w).mp hm)
    have hwx : w ≠ x := fun h ↦ hw_old (by simp [h])
    have hw_new : ¬ ((Γ.ext x' μ₀ A₁).append Θ).MemVar w := by
      simp only [TermPreContext.memVar_append_iff, TermPreContext.memVar_ext_iff] at hw_old ⊢
      exact fun h ↦ h.elim (fun h₁ ↦ h₁.elim (fun h' ↦ hfw h'.symm)
        (fun hΓ ↦ hw_old (Or.inl (Or.inr hΓ)))) (fun hΘ ↦ hw_old (Or.inr hΘ))
    have hEq_l : EqTermCx ((Γ.ext x μ₀ A₁).append (Θ.lock ρ)) (Ξ₀.lock ρ) q₀ := by
      rw [TermPreContext.append_lock]; exact hEq.lock ρ
    have hCx_l : ((Γ.ext x' μ₀ A₁).append (Θ.lock ρ)).IsCx q₀ := by
      rw [TermPreContext.append_lock]; exact hCx'.lock ρ
    have hEq_e : EqTermCx ((Γ.ext x μ₀ A₁).append (Θ.ext w (ξ ≫ ρ) D))
        (Ξ₀.ext w (ξ ≫ ρ) D) p₀ := by
      rw [TermPreContext.append_ext]; exact hEq.ext hw_old (ξ ≫ ρ) hD
    have hCx_e : ((Γ.ext x' μ₀ A₁).append (Θ.ext w (ξ ≫ ρ) D)).IsCx p₀ := by
      rw [TermPreContext.append_ext]; exact hCx'.ext hw_new (ξ ≫ ρ) hD
    have hM' := ihM hEq_l hCx_l hfM; have hN' := ihN hEq_e hCx_e hfN
    rw [TermPreContext.append_lock] at hM'; rw [TermPreContext.append_ext] at hN'
    simp only [PreTerm.renameFree, hwx, ↓reduceIte]
    exact .letMod ρ ξ hM' hN'

private theorem HasType.renameFree_top {Γ : TermPreContext M PropVar TermVar} {x x' : TermVar}
    {n m : M} {μ : n ⟶ m} {A B : PreFormula M PropVar} {M₀ : PreTerm M PropVar TermVar}
    (hM : HasType (Γ.ext x μ A) M₀ B m) (hx' : ¬ Γ.MemVar x') (hFresh : ¬ M₀.BoundVar x') :
    HasType (Γ.ext x' μ A) (M₀.renameFree x x') B m := by
  rcases TermPreContext.isCx_ext_iff.mp hM.isCx with ⟨_, hΓ, _, hA⟩
  have hM_emp : HasType ((Γ.ext x μ A).append .emp) M₀ B m := by simpa using hM
  have hCx' : ((Γ.ext x' μ A).append .emp).IsCx m := by simpa using hΓ.ext hx' μ hA
  simpa using renameFree_aux hM_emp (.refl hM_emp.isCx) hCx' hFresh

/-- Every well-typed term `Γ ⊢ M₀ : C @ m` admits an α-equivalent well-typed representative `M'`
whose bound variables are disjoint from any finite set `S` (`[Infinite TermVar]`). -/
theorem HasType.exists_alphaEq_fresh [Infinite TermVar] {Γ : TermPreContext M PropVar TermVar}
    {M₀ : PreTerm M PropVar TermVar} {C : PreFormula M PropVar} {m : M}
    (hM : HasType Γ M₀ C m) (S : Finset TermVar) :
    ∃ M' : PreTerm M PropVar TermVar,
      AlphaEq M₀ M' ∧ (∀ z ∈ S, ¬ M'.BoundVar z) ∧ HasType Γ M' C m := by
  induction hM with
  | conv hEq _ ih =>
    obtain ⟨M', hα, hF, hT⟩ := ih
    exact ⟨M', hα, hF, .conv hEq hT⟩
  | var hΓ hx μ hA hΘ hdisj α =>
    exact ⟨_, .refl _, fun _ _ ↦ by simp, .var hΓ hx μ hA hΘ hdisj α⟩
  | unit hΓ => exact ⟨.unit, .refl _, fun _ _ ↦ by simp, .unit hΓ⟩
  | absurd _ hA ih =>
    obtain ⟨M', hα, hF, hT⟩ := ih
    exact ⟨.absurd _ M', .absurd _ hα, fun z hz ↦ by simpa using hF z hz, .absurd hT hA⟩
  | pair _ _ ih₁ ih₂ =>
    obtain ⟨M₁', hα₁, hF₁, hT₁⟩ := ih₁; obtain ⟨M₂', hα₂, hF₂, hT₂⟩ := ih₂
    exact ⟨.pair M₁' M₂', .pair hα₁ hα₂,
      fun z hz h ↦ ((PreTerm.boundVar_pair _ _ _).mp h).elim (hF₁ z hz) (hF₂ z hz), .pair hT₁ hT₂⟩
  | fst _ ih =>
    obtain ⟨P', hα, hF, hT⟩ := ih
    exact ⟨.fst P', .fst hα, fun z hz ↦ by simpa using hF z hz, .fst hT⟩
  | snd _ ih =>
    obtain ⟨P', hα, hF, hT⟩ := ih
    exact ⟨.snd P', .snd hα, fun z hz ↦ by simpa using hF z hz, .snd hT⟩
  | @lam Γ₀ x _ _ μ A _ _ _ ih =>
    obtain ⟨body₁, hα₁, hF₁, hT₁⟩ := ih
    obtain ⟨x', hx'S, hx'L⟩ := exists_fresh_var S (Γ₀.varList ++ body₁.allVars)
    have hx'Γ : ¬ Γ₀.MemVar x' :=
      fun hm ↦ hx'L (List.mem_append_left _ (TermPreContext.mem_varList_iff.mpr hm))
    have hx'All : x' ∉ body₁.allVars := fun hm ↦ hx'L (List.mem_append_right _ hm)
    have hx'B : ¬ body₁.BoundVar x' := fun hb ↦ hx'All (PreTerm.boundVar_mem_allVars hb)
    refine ⟨.lam x' μ A (body₁.renameFree x x'),
      (AlphaEq.lam x μ A hα₁).trans (.alphaLam x x' μ A body₁ hx'All), ?_,
      .lam μ (hT₁.renameFree_top hx'Γ hx'B)⟩
    intro z hz hb
    rcases (PreTerm.boundVar_lam _ _ _ _ _).mp hb with rfl | hb'
    · exact hx'S hz
    · exact hF₁ z hz ((PreTerm.boundVar_renameFree _ _ _ _).mp hb')
  | app μ _ _ ih₁ ih₂ =>
    obtain ⟨M₁', hα₁, hF₁, hT₁⟩ := ih₁; obtain ⟨M₂', hα₂, hF₂, hT₂⟩ := ih₂
    exact ⟨.app μ M₁' M₂', .app μ hα₁ hα₂,
      fun z hz h ↦ ((PreTerm.boundVar_app _ _ _ _).mp h).elim (hF₁ z hz) (hF₂ z hz),
      .app μ hT₁ hT₂⟩
  | inl _ hB ih =>
    obtain ⟨M', hα, hF, hT⟩ := ih
    exact ⟨.inl M', .inl hα, fun z hz ↦ by simpa using hF z hz, .inl hT hB⟩
  | inr _ hA ih =>
    obtain ⟨M', hα, hF, hT⟩ := ih
    exact ⟨.inr M', .inr hα, fun z hz ↦ by simpa using hF z hz, .inr hT hA⟩
  | @case Γ₀ _ _ _ x y A B _ m₀ _ _ _ ihM ihP ihQ =>
    obtain ⟨M₁', hαM, hFM, hTM⟩ := ihM
    obtain ⟨P₁, hαP, hFP, hTP⟩ := ihP
    obtain ⟨Q₁, hαQ, hFQ, hTQ⟩ := ihQ
    obtain ⟨x', hx'S, hx'L⟩ := exists_fresh_var S (Γ₀.varList ++ P₁.allVars)
    obtain ⟨y', hy'S, hy'L⟩ := exists_fresh_var S (Γ₀.varList ++ Q₁.allVars)
    have hx'Γ : ¬ Γ₀.MemVar x' :=
      fun hm ↦ hx'L (List.mem_append_left _ (TermPreContext.mem_varList_iff.mpr hm))
    have hy'Γ : ¬ Γ₀.MemVar y' :=
      fun hm ↦ hy'L (List.mem_append_left _ (TermPreContext.mem_varList_iff.mpr hm))
    have hx'All : x' ∉ P₁.allVars := fun hm ↦ hx'L (List.mem_append_right _ hm)
    have hy'All : y' ∉ Q₁.allVars := fun hm ↦ hy'L (List.mem_append_right _ hm)
    have hx'B : ¬ P₁.BoundVar x' := fun hb ↦ hx'All (PreTerm.boundVar_mem_allVars hb)
    have hy'B : ¬ Q₁.BoundVar y' := fun hb ↦ hy'All (PreTerm.boundVar_mem_allVars hb)
    have hα : AlphaEq (.case m₀ _ x A _ y B _)
        (.case m₀ M₁' x' A (P₁.renameFree x x') y' B (Q₁.renameFree y y')) :=
      ((AlphaEq.case m₀ x A y B hαM hαP hαQ).trans
        (.alphaCaseLeft m₀ M₁' x x' A P₁ y B Q₁ hx'All)).trans
        (.alphaCaseRight m₀ M₁' x' A (P₁.renameFree x x') y y' B Q₁ hy'All)
    refine ⟨_, hα, ?_, .case hTM (hTP.renameFree_top hx'Γ hx'B) (hTQ.renameFree_top hy'Γ hy'B)⟩
    intro z hz hb
    rcases (PreTerm.boundVar_case _ _ _ _ _ _ _ _ _).mp hb with hM' | rfl | hP' | rfl | hQ'
    · exact hFM z hz hM'
    · exact hx'S hz
    · exact hFP z hz ((PreTerm.boundVar_renameFree _ _ _ _).mp hP')
    · exact hy'S hz
    · exact hFQ z hz ((PreTerm.boundVar_renameFree _ _ _ _).mp hQ')
  | mod μ _ ih =>
    obtain ⟨M', hα, hF, hT⟩ := ih
    exact ⟨.mod μ M', .mod μ hα, fun z hz ↦ by simpa using hF z hz, .mod μ hT⟩
  | @letMod Γ₀ _ _ _ μ ν x A _ _ _ _ _ ihM ihN =>
    obtain ⟨M₁', hαM, hFM, hTM⟩ := ihM
    obtain ⟨N₁, hαN, hFN, hTN⟩ := ihN
    obtain ⟨x', hx'S, hx'L⟩ := exists_fresh_var S (Γ₀.varList ++ N₁.allVars)
    have hx'Γ : ¬ Γ₀.MemVar x' :=
      fun hm ↦ hx'L (List.mem_append_left _ (TermPreContext.mem_varList_iff.mpr hm))
    have hx'All : x' ∉ N₁.allVars := fun hm ↦ hx'L (List.mem_append_right _ hm)
    have hx'B : ¬ N₁.BoundVar x' := fun hb ↦ hx'All (PreTerm.boundVar_mem_allVars hb)
    refine ⟨.letMod μ ν x' A M₁' (N₁.renameFree x x'),
      (AlphaEq.letMod μ ν x A hαM hαN).trans (.alphaLetMod μ ν x x' A M₁' N₁ hx'All), ?_,
      .letMod μ ν hTM (hTN.renameFree_top hx'Γ hx'B)⟩
    intro z hz hb
    rcases (PreTerm.boundVar_letMod _ _ _ _ _ _ _).mp hb with hM' | rfl | hN'
    · exact hFM z hz hM'
    · exact hx'S hz
    · exact hFN z hz ((PreTerm.boundVar_renameFree _ _ _ _).mp hN')

/-- Capture-avoiding variable weakening up to `AlphaEq` (`[Infinite TermVar]`), with no syntactic
bound-variable hypothesis on `M₀`. -/
theorem HasType.varWk_alpha [Infinite TermVar] {Γ Θ : TermPreContext M PropVar TermVar}
    {x : TermVar} {n m p : M} {μ : n ⟶ m} {A C : PreFormula M PropVar}
    {M₀ : PreTerm M PropVar TermVar}
    (hCx : ((Γ.ext x μ A).append Θ).IsCx p) (hM : HasType (Γ.append Θ) M₀ C p) :
    ∃ M' : PreTerm M PropVar TermVar, AlphaEq M₀ M' ∧ HasType ((Γ.ext x μ A).append Θ) M' C p := by
  obtain ⟨M', hα, hFresh, hT⟩ := hM.exists_alphaEq_fresh {x}
  exact ⟨M', hα, hT.varWk hCx (hFresh x (Finset.mem_singleton_self x))⟩

/-- Capture-avoiding modal cut up to `AlphaEq` (`[Infinite TermVar]`), with no syntactic
bound-variable hypothesis on `M₀` or `N`. -/
theorem HasType.cut_alpha [Infinite TermVar] {n m b : M}
    {Γ Θ : TermPreContext M PropVar TermVar} {x : TermVar} {μ : n ⟶ m}
    {M₀ N : PreTerm M PropVar TermVar} {A B : PreFormula M PropVar}
    (hM : HasType (Γ.lock μ) M₀ A n)
    (hN : HasType ((Γ.ext x μ A).append Θ) N B b) :
    ∃ M₀' N' : PreTerm M PropVar TermVar,
      AlphaEq M₀ M₀' ∧ substOpt Γ M₀' x N = some N' ∧ HasType (Γ.append Θ) N' B b := by
  classical
  let S : Finset TermVar := (Θ.varList ++ N.allVars).toFinset
  obtain ⟨M₀', hα, hFreshS, hM'⟩ := hM.exists_alphaEq_fresh S
  have hFresh : ∀ z, M₀'.BoundVar z → ¬ Θ.MemVar z ∧ ¬ N.BoundVar z := by
    intro z hz
    refine ⟨fun hΘ ↦ hFreshS z ?_ hz, fun hNB ↦ hFreshS z ?_ hz⟩
    · exact List.mem_toFinset.mpr (List.mem_append_left _ (TermPreContext.mem_varList_iff.mpr hΘ))
    · exact List.mem_toFinset.mpr (List.mem_append_right _ (PreTerm.boundVar_mem_allVars hNB))
  obtain ⟨N', hSub, hT⟩ := hM'.cut hN hFresh
  exact ⟨M₀', N', hα, hSub, hT⟩

/-- Implicational `β`-equality up to `AlphaEq` (`[Infinite TermVar]`), refreshing bound variables of
`N₀` to avoid capture in `M₀` without syntactic freshness assumptions. -/
theorem EqTm.exists_betaApp_alpha [Infinite TermVar] {Γ : TermPreContext M PropVar TermVar}
    {n m : M} (μ : n ⟶ m) {x : TermVar} {A B : PreFormula M PropVar}
    {M₀ N₀ : PreTerm M PropVar TermVar}
    (hM : HasType (Γ.ext x μ A) M₀ B m) (hN : HasType (Γ.lock μ) N₀ A n) :
    ∃ N₀' M' : PreTerm M PropVar TermVar,
      AlphaEq N₀ N₀' ∧ substOpt Γ N₀' x M₀ = some M' ∧
        EqTm Γ (.app μ (.lam x μ A M₀) N₀') M' B m := by
  classical
  obtain ⟨N₀', hα, hFreshS, hN'⟩ := hN.exists_alphaEq_fresh M₀.allVars.toFinset
  have hFresh : ∀ z, N₀'.BoundVar z → ¬ M₀.BoundVar z := fun z hz hMB ↦
    hFreshS z (List.mem_toFinset.mpr (PreTerm.boundVar_mem_allVars hMB)) hz
  exact ⟨N₀', _, hα, subst_spec _ _ _, EqTm.betaApp_subst μ hM hN' hFresh⟩

/-- Modal `let`/`mod` `β`-equality up to `AlphaEq` (`[Infinite TermVar]`), refreshing bound
variables of `M₀` to avoid capture in `N₀` without syntactic freshness assumptions. -/
theorem EqTm.exists_betaLet_alpha [Infinite TermVar] {Γ : TermPreContext M PropVar TermVar}
    {o n m : M} (μ : n ⟶ m) (ν : o ⟶ n) {x : TermVar} {A B : PreFormula M PropVar}
    {M₀ N₀ : PreTerm M PropVar TermVar}
    (hM : HasType ((Γ.lock μ).lock ν) M₀ A o) (hN : HasType (Γ.ext x (ν ≫ μ) A) N₀ B m) :
    ∃ M₀' N' : PreTerm M PropVar TermVar,
      AlphaEq M₀ M₀' ∧ substOpt Γ M₀' x N₀ = some N' ∧
        EqTm Γ (.letMod μ ν x A (.mod ν M₀') N₀) N' B m := by
  classical
  obtain ⟨M₀', hα, hFreshS, hM'⟩ := hM.exists_alphaEq_fresh N₀.allVars.toFinset
  have hFresh : ∀ z, M₀'.BoundVar z → ¬ N₀.BoundVar z := fun z hz hNB ↦
    hFreshS z (List.mem_toFinset.mpr (PreTerm.boundVar_mem_allVars hNB)) hz
  exact ⟨M₀', _, hα, subst_spec _ _ _, EqTm.betaLet_subst μ ν hM' hN hFresh⟩

end StrictAlpha

section RawCutSharpness

variable {M : Type u} [Bicategory.{w, v} M] {PropVar : Type u'} {TermVar : Type u''}

/-- Sharpness of capture avoidance in `HasType.cut` on raw named pre-terms: without α-renaming
`M₀ = λ z : (1_m | A). z^1`, substituting `M₀` for `x` across suffix `Θ = ·, z : (1_m | A)` yields
a raw term `M₀` whose bound variable `z` clashes with `Θ` and hence fails `HasType`. -/
theorem not_hasType_cut_without_capture_avoidance (m : M) {x z : TermVar} (hne : x ≠ z)
    {A : PreFormula M PropVar} (hA : A.IsWff m) :
    let idZ : PreTerm M PropVar TermVar := .lam z (𝟙 m) A (.var z (𝟙 (𝟙 m)))
    let Θ : TermPreContext M PropVar TermVar := TermPreContext.emp.ext z (𝟙 m) A
    HasType (TermPreContext.emp.lock (𝟙 m)) idZ (.imp (𝟙 m) A A) m ∧
      HasType ((TermPreContext.emp.ext x (𝟙 m) (.imp (𝟙 m) A A)).append Θ)
        (.var x (𝟙 (𝟙 m))) (.imp (𝟙 m) A A) m ∧
      substOpt .emp idZ x (.var x (𝟙 (𝟙 m))) = some idZ ∧
      ¬ HasType (TermPreContext.emp.append Θ) idZ (.imp (𝟙 m) A A) m := by
  let idZ : PreTerm M PropVar TermVar := .lam z (𝟙 m) A (.var z (𝟙 (𝟙 m)))
  let Θ : TermPreContext M PropVar TermVar := TermPreContext.emp.ext z (𝟙 m) A
  have hIdEmp := (not_hasType_varWk_self_lam m z hA).2.1
  have hIdLock : HasType (TermPreContext.emp.lock (𝟙 m)) idZ (.imp (𝟙 m) A A) m :=
    .conv (EqTermCx.lockId .emp).symm hIdEmp
  have hΓx : (TermPreContext.emp.ext x (𝟙 m) (.imp (𝟙 m) A A) :
      TermPreContext M PropVar TermVar).IsCx m :=
    TermPreContext.IsCx.emp.ext (TermPreContext.memVar_emp x) (𝟙 m) (hA.imp hA)
  have hΘ : TermPreContext.IsExt m Θ m :=
    (TermPreContext.IsExt.emp m).ext (TermPreContext.memVar_emp z) (𝟙 m) hA
  have hdisj : (TermPreContext.emp.ext x (𝟙 m) (.imp (𝟙 m) A A)).DisjointVars Θ := by
    simp [Θ, hne.symm]
  have hLocks : Θ.locks hΘ = 𝟙 m :=
    (TermPreContext.locks_ext (.emp m) (TermPreContext.memVar_emp z) (𝟙 m) hA).trans
      (TermPreContext.locks_emp m)
  have hN : HasType ((TermPreContext.emp.ext x (𝟙 m) (.imp (𝟙 m) A A)).append Θ)
      (.var x (𝟙 (𝟙 m))) (.imp (𝟙 m) A A) m := by
    have hxΘ : ¬ Θ.MemVar x := by simp [Θ, hne]
    have hV := TermPreContext.VarIn.of_append_ext
      (Γ₀ := .emp) (ρ := 𝟙 m) (C := .imp (𝟙 m) A A) hxΘ hΘ
    rw [hLocks] at hV
    exact .of_varIn (hΓx.append hΘ hdisj) hV (𝟙 (𝟙 m))
  have hKeyZ : tmKeyOpt .emp (𝟙 (𝟙 m)) Θ (.var z (𝟙 (𝟙 m))) = some (.var z (𝟙 (𝟙 m))) := by
    simpa [Θ] using tmKeyOpt_var_right (Γ := .emp) (Δ₀ := .emp) (Δ' := .emp) (x := z)
      (ρ₀ := 𝟙 m) (A := A) (𝟙 (𝟙 m)) (𝟙 (𝟙 m)) (TermPreContext.memVar_emp z)
  have hSub : substOpt .emp idZ x (.var x (𝟙 (𝟙 m))) = some idZ := by
    simpa [idZ, Θ] using hKeyZ
  have hBad : ¬ HasType (TermPreContext.emp.append Θ) idZ (.imp (𝟙 m) A A) m := by
    rw [TermPreContext.emp_append]
    exact (not_hasType_varWk_self_lam m z hA).2.2
  exact ⟨hIdLock, hN, hSub, hBad⟩

end RawCutSharpness

/-! ### Recovery of logical metatheorems directly from term metatheorems via erasure -/

section MetatheoremRecovery

variable {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M] {PropVar : Type u'}

/-- Logical weakening (`Derives.weakening`) recovered directly as a corollary of
`HasType.varWk_alpha` via Curry–Howard lifting and term erasure. -/
theorem Derives.weakening_via_terms {Γ₀ Θ₀ : PreContext M PropVar} {n m p : M} {μ : n ⟶ m}
    {φ C : PreFormula M PropVar} (hCx : ((Γ₀.ext μ φ).append Θ₀).IsCx p)
    (hD : Derives (Γ₀.append Θ₀) C p) : Derives ((Γ₀.ext μ φ).append Θ₀) C p := by
  rcases PreContext.isCx_append_iff.mp hCx with ⟨m', hΓ₀ext, hΘ₀⟩
  rcases PreContext.isCx_ext_iff.mp hΓ₀ext with ⟨rfl, hΓ₀, hφ⟩
  obtain ⟨Γ, heΓ, hΓ, _⟩ := hΓ₀.exists_lift_disjoint (TermVar := ℕ) ∅
  obtain ⟨x, _, hxL⟩ := exists_fresh_var (∅ : Finset ℕ) Γ.varList
  have hxΓ : ¬ Γ.MemVar x := fun hm ↦ hxL (TermPreContext.mem_varList_iff.mpr hm)
  obtain ⟨Θ, heΘ, hΘ, hdisjΘ⟩ :=
    hΘ₀.exists_lift_disjoint (TermVar := ℕ) (x :: Γ.varList).toFinset
  have hdisj₀ : Γ.DisjointVars Θ := (TermPreContext.disjointVars_def _ _).mpr fun z ⟨hzΓ, hzΘ⟩ ↦
    hdisjΘ z (List.mem_toFinset.mpr
      (List.mem_cons_of_mem _ (TermPreContext.mem_varList_iff.mpr hzΓ))) hzΘ
  have hdisj : (Γ.ext x μ φ).DisjointVars Θ :=
    (TermPreContext.disjointVars_ext_left_iff _ _ _ _ _).mpr
      ⟨hdisjΘ x (List.mem_toFinset.mpr List.mem_cons_self), hdisj₀⟩
  have hCx₀ : (Γ.append Θ).IsCx p := hΓ.append hΘ hdisj₀
  have hCx₁ : ((Γ.ext x μ φ).append Θ).IsCx p := (hΓ.ext hxΓ μ hφ).append hΘ hdisj
  have hErase₀ : (Γ.append Θ).erase = Γ₀.append Θ₀ := by simp [heΓ, heΘ]
  obtain ⟨M₀, hM₀⟩ := (curry_howard_iff hCx₀).mp (hErase₀.symm ▸ hD)
  obtain ⟨M', _, hM'⟩ := hM₀.varWk_alpha hCx₁
  simpa [heΓ, heΘ] using hM'.erase_derives

/-- Logical exchange (`Derives.exchange`) recovered directly as a corollary of `HasType.exch` via
Curry–Howard lifting and term erasure. -/
theorem Derives.exchange_via_terms {Γ₀ Θ₀ : PreContext M PropVar} {n₁ n₂ m p : M}
    {μ : n₁ ⟶ m} {ν : n₂ ⟶ m} {φ ψ C : PreFormula M PropVar}
    (hD : Derives (((Γ₀.ext μ φ).ext ν ψ).append Θ₀) C p) :
    Derives (((Γ₀.ext ν ψ).ext μ φ).append Θ₀) C p := by
  rcases PreContext.isCx_append_iff.mp hD.isCx with ⟨m', hΓ₂, hΘ₀⟩
  rcases PreContext.isCx_ext_iff.mp hΓ₂ with ⟨rfl, hΓ₁, hψ⟩
  rcases PreContext.isCx_ext_iff.mp hΓ₁ with ⟨_, hΓ₀, hφ⟩
  obtain ⟨Γ, heΓ, hΓ, _⟩ := hΓ₀.exists_lift_disjoint (TermVar := ℕ) ∅
  obtain ⟨x, _, hxL⟩ := exists_fresh_var (∅ : Finset ℕ) Γ.varList
  obtain ⟨y, _, hyL⟩ := exists_fresh_var (∅ : Finset ℕ) (x :: Γ.varList)
  have hxΓ : ¬ Γ.MemVar x := fun hm ↦ hxL (TermPreContext.mem_varList_iff.mpr hm)
  have hyx : y ≠ x := fun h ↦ hyL (h ▸ List.mem_cons_self)
  have hyΓ : ¬ Γ.MemVar y :=
    fun hm ↦ hyL (List.mem_cons_of_mem _ (TermPreContext.mem_varList_iff.mpr hm))
  obtain ⟨Θ, heΘ, hΘ, hdisjΘ⟩ :=
    hΘ₀.exists_lift_disjoint (TermVar := ℕ) (y :: x :: Γ.varList).toFinset
  have hdisj₀ : Γ.DisjointVars Θ := (TermPreContext.disjointVars_def _ _).mpr fun z ⟨hzΓ, hzΘ⟩ ↦
    hdisjΘ z (List.mem_toFinset.mpr
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (TermPreContext.mem_varList_iff.mpr hzΓ))))
      hzΘ
  have hdisj₁ : (Γ.ext x μ φ).DisjointVars Θ :=
    (TermPreContext.disjointVars_ext_left_iff _ _ _ _ _).mpr
      ⟨hdisjΘ x (List.mem_toFinset.mpr (List.mem_cons_of_mem _ List.mem_cons_self)), hdisj₀⟩
  have hdisj : ((Γ.ext x μ φ).ext y ν ψ).DisjointVars Θ :=
    (TermPreContext.disjointVars_ext_left_iff _ _ _ _ _).mpr
      ⟨hdisjΘ y (List.mem_toFinset.mpr List.mem_cons_self), hdisj₁⟩
  have hCx : (((Γ.ext x μ φ).ext y ν ψ).append Θ).IsCx p :=
    ((hΓ.ext hxΓ μ hφ).ext (by simp [hyx, hyΓ]) ν hψ).append hΘ hdisj
  have hErase : (((Γ.ext x μ φ).ext y ν ψ).append Θ).erase =
      (((Γ₀.ext μ φ).ext ν ψ).append Θ₀) := by simp [heΓ, heΘ]
  obtain ⟨M₀, hM₀⟩ := (curry_howard_iff hCx).mp (hErase.symm ▸ hD)
  simpa [heΓ, heΘ] using hM₀.exch.erase_derives

/-- Logical lock weakening (`Derives.lock_weakening`) recovered directly as a corollary of
`HasType.lockWk` via Curry–Howard lifting and term erasure. -/
theorem Derives.lock_weakening_via_terms {Γ₀ Θ₀ : PreContext M PropVar} {n m p : M}
    {μ ν : n ⟶ m} {φ : PreFormula M PropVar}
    (hD : Derives ((Γ₀.lock μ).append Θ₀) φ p) (α : μ ⟶ ν) :
    Derives ((Γ₀.lock ν).append Θ₀) φ p := by
  rcases PreContext.isCx_append_iff.mp hD.isCx with ⟨n', hΓμ, hΘ₀⟩
  rcases PreContext.isCx_lock_iff.mp hΓμ with ⟨rfl, hΓ₀⟩
  obtain ⟨Γ, heΓ, hΓ, _⟩ := hΓ₀.exists_lift_disjoint (TermVar := ℕ) ∅
  obtain ⟨Θ, heΘ, hΘ, hdisjΘ⟩ :=
    hΘ₀.exists_lift_disjoint (TermVar := ℕ) Γ.varList.toFinset
  have hdisj₀ : Γ.DisjointVars Θ := (TermPreContext.disjointVars_def _ _).mpr fun z ⟨hzΓ, hzΘ⟩ ↦
    hdisjΘ z (List.mem_toFinset.mpr (TermPreContext.mem_varList_iff.mpr hzΓ)) hzΘ
  have hdisj : (Γ.lock μ).DisjointVars Θ :=
    (TermPreContext.disjointVars_lock_left_iff _ _ _).mpr hdisj₀
  have hCx : ((Γ.lock μ).append Θ).IsCx p := (hΓ.lock μ).append hΘ hdisj
  have hErase : ((Γ.lock μ).append Θ).erase = (Γ₀.lock μ).append Θ₀ := by simp [heΓ, heΘ]
  obtain ⟨M₀, hM₀⟩ := (curry_howard_iff hCx).mp (hErase.symm ▸ hD)
  obtain ⟨M', _, hM'⟩ := hM₀.lockWk α
  simpa [heΓ, heΘ] using hM'.erase_derives

/-- Logical modal cut (`Derives.cut`) recovered directly as a corollary of `HasType.cut_alpha` via
Curry–Howard lifting and term erasure. -/
theorem Derives.cut_via_terms {Γ₀ Θ₀ : PreContext M PropVar} {n m b : M} {μ : n ⟶ m}
    {φ ψ : PreFormula M PropVar}
    (hφ : Derives (Γ₀.lock μ) φ n) (hψ : Derives ((Γ₀.ext μ φ).append Θ₀) ψ b) :
    Derives (Γ₀.append Θ₀) ψ b := by
  rcases PreContext.isCx_append_iff.mp hψ.isCx with ⟨m', hΓ₀ext, hΘ₀⟩
  rcases PreContext.isCx_ext_iff.mp hΓ₀ext with ⟨rfl, hΓ₀, hφWff⟩
  obtain ⟨Γ, heΓ, hΓ, _⟩ := hΓ₀.exists_lift_disjoint (TermVar := ℕ) ∅
  obtain ⟨x, _, hxL⟩ := exists_fresh_var (∅ : Finset ℕ) Γ.varList
  have hxΓ : ¬ Γ.MemVar x := fun hm ↦ hxL (TermPreContext.mem_varList_iff.mpr hm)
  obtain ⟨Θ, heΘ, hΘ, hdisjΘ⟩ :=
    hΘ₀.exists_lift_disjoint (TermVar := ℕ) (x :: Γ.varList).toFinset
  have hdisj₀ : Γ.DisjointVars Θ := (TermPreContext.disjointVars_def _ _).mpr fun z ⟨hzΓ, hzΘ⟩ ↦
    hdisjΘ z (List.mem_toFinset.mpr
      (List.mem_cons_of_mem _ (TermPreContext.mem_varList_iff.mpr hzΓ))) hzΘ
  have hdisj : (Γ.ext x μ φ).DisjointVars Θ :=
    (TermPreContext.disjointVars_ext_left_iff _ _ _ _ _).mpr
      ⟨hdisjΘ x (List.mem_toFinset.mpr List.mem_cons_self), hdisj₀⟩
  have hCxM : (Γ.lock μ).IsCx n := hΓ.lock μ
  have hCxN : ((Γ.ext x μ φ).append Θ).IsCx b := (hΓ.ext hxΓ μ hφWff).append hΘ hdisj
  have heM : (Γ.lock μ).erase = Γ₀.lock μ := by simp [heΓ]
  have heN : ((Γ.ext x μ φ).append Θ).erase = (Γ₀.ext μ φ).append Θ₀ := by simp [heΓ, heΘ]
  obtain ⟨M₀, hM₀⟩ := (curry_howard_iff hCxM).mp (heM.symm ▸ hφ)
  obtain ⟨N, hN⟩ := (curry_howard_iff hCxN).mp (heN.symm ▸ hψ)
  obtain ⟨_, N', _, _, hT⟩ := hM₀.cut_alpha hN
  simpa [heΓ, heΘ] using hT.erase_derives

end MetatheoremRecovery

end MultimodalLogic

end Papers.arxiv_2211_06217

end
