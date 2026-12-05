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

public import Mathlib.Data.Fintype.EquivFin
public import Papers.arxiv_2211_06217.Examples
public import Papers.arxiv_2211_06217.SubstitutionAndBeta

/-!
# Curry–Howard Correspondence and Heyting Consistency / Independence

Formalization of the Curry–Howard bridge between the natural deduction system (`Derives`) and the
multimodal lambda calculus (`HasType`), together with a 3-element Heyting valuation establishing
universal consistency and intuitionistic non-provability of Excluded Middle across all mode
theories and in the combined intuitionistic–classical system (`DerivesIntCl`), from G. A. Kavvos
and Daniel Gratzer, *Under Lock and Key: A Proof System for a Multimodal Logic*
(arXiv:2211.06217v2, `smtt.tex`).

## Main declarations

- **Variable inventories**: `TermPreContext.varList`, `TermPreContext.mem_varList_iff`,
  `PreTerm.allVars`, and `PreTerm.boundVar_mem_allVars`.
- **Curry–Howard erasure and lifting**: `HasType.erase_derives`,
  `PreContext.IsExt.exists_lift_disjoint`, `PreContext.IsCx.exists_lift_disjoint`,
  `Derives.exists_hasType`, and `MultimodalLogic.curry_howard_iff`.
- **Consistency and Heyting independence**: `MultimodalLogic.not_derives_bot`,
  `MultimodalLogic.not_hasType_bot`, `MultimodalLogic.not_derives_lem`,
  `DerivesIntCl.not_bot`, `DerivesIntCl.not_lem_intMode`, and
  `DerivesIntCl.not_mod_prov_lem_clMode`.

## Source correspondence

- `smtt.tex` (Section 4.4, lines 1419–1444; Section 5 and
  Subsection 5.1, lines 1558–1583).
-/

public section

namespace Papers.arxiv_2211_06217

universe w v u u' u''

namespace MultimodalLogic

open CategoryTheory Bicategory

/-! ### Variable inventories and Curry–Howard erasure / term-assignment lifting -/

section CurryHoward

variable {M : Type u} [Bicategory.{w, v} M] {PropVar : Type u'} {TermVar : Type u''}

/-- Ordered list of variable names declared in a named-variable pre-context `Γ`. -/
def TermPreContext.varList : TermPreContext M PropVar TermVar → List TermVar
  | .emp => []
  | .ext Γ x _ _ => x :: Γ.varList
  | .lock Γ _ => Γ.varList

/-- Membership in `Γ.varList` coincides with `Γ.MemVar`. -/
@[simp] theorem TermPreContext.mem_varList_iff {Γ : TermPreContext M PropVar TermVar}
    {x : TermVar} : x ∈ Γ.varList ↔ Γ.MemVar x := by
  induction Γ with
  | emp => simp [TermPreContext.varList]
  | ext _ _ _ _ ih => simp [TermPreContext.varList, ih]
  | lock _ _ ih => simp [TermPreContext.varList, ih]

/-- List of all free and bound variable occurrences inside a proof pre-term. -/
def PreTerm.allVars : PreTerm M PropVar TermVar → List TermVar
  | .var x _ => [x]
  | .unit => []
  | .absurd _ M₀ => M₀.allVars
  | .pair M₁ M₂ => M₁.allVars ++ M₂.allVars
  | .fst P => P.allVars
  | .snd P => P.allVars
  | .lam x _ _ M₀ => x :: M₀.allVars
  | .app _ M₁ M₂ => M₁.allVars ++ M₂.allVars
  | .inl M₀ => M₀.allVars
  | .inr M₀ => M₀.allVars
  | .case _ M₀ x _ P y _ Q => x :: y :: (M₀.allVars ++ P.allVars ++ Q.allVars)
  | .mod _ M₀ => M₀.allVars
  | .letMod _ _ x _ M₀ N₀ => x :: (M₀.allVars ++ N₀.allVars)

/-- Every bound variable of `M₀` belongs to `M₀.allVars`. -/
theorem PreTerm.boundVar_mem_allVars {M₀ : PreTerm M PropVar TermVar} {z : TermVar}
    (h : M₀.BoundVar z) : z ∈ M₀.allVars := by
  induction M₀ with
  | var _ _ => simp at h
  | unit => simp at h
  | absurd _ _ ih => simp at h; simpa [PreTerm.allVars] using ih h
  | pair _ _ ih₁ ih₂ =>
    simp only [PreTerm.boundVar_pair] at h
    simpa [PreTerm.allVars] using h.imp ih₁ ih₂
  | fst _ ih => simp at h; simpa [PreTerm.allVars] using ih h
  | snd _ ih => simp at h; simpa [PreTerm.allVars] using ih h
  | lam _ _ _ _ ih =>
    simp only [PreTerm.boundVar_lam] at h
    simpa [PreTerm.allVars] using h.imp id ih
  | app _ _ _ ih₁ ih₂ =>
    simp only [PreTerm.boundVar_app] at h
    simpa [PreTerm.allVars] using h.imp ih₁ ih₂
  | inl _ ih => simp at h; simpa [PreTerm.allVars] using ih h
  | inr _ ih => simp at h; simpa [PreTerm.allVars] using ih h
  | case _ _ _ _ _ _ _ _ ihM ihP ihQ =>
    simp only [PreTerm.boundVar_case] at h
    simp only [PreTerm.allVars, List.mem_cons, List.mem_append]
    rcases h with hM | rfl | hP | rfl | hQ
    · exact Or.inr (Or.inr (Or.inl (Or.inl (ihM hM))))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl (Or.inr (ihP hP))))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (ihQ hQ)))
  | mod _ _ ih => simp at h; simpa [PreTerm.allVars] using ih h
  | letMod _ _ _ _ _ _ ihM ihN =>
    simp only [PreTerm.boundVar_letMod] at h
    simp only [PreTerm.allVars, List.mem_cons, List.mem_append]
    rcases h with hM | rfl | hN
    · exact Or.inr (Or.inl (ihM hM))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (ihN hN))

private theorem exists_fresh [Infinite TermVar] (S : Finset TermVar) (L : List TermVar) :
    ∃ x : TermVar, x ∉ S ∧ x ∉ L := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (S ∪ L.toFinset)
  exact ⟨x, fun hS ↦ hx (Finset.mem_union_left _ hS),
    fun hL ↦ hx (Finset.mem_union_right _ (List.mem_toFinset.mpr hL))⟩

/-- Erasing proof terms and variable names maps any well-typed lambda term `Γ ⊢ M : A @ m` to a
logical natural deduction derivation `Γ.erase ⊢ A @ m`. -/
theorem HasType.erase_derives {Γ : TermPreContext M PropVar TermVar}
    {M₀ : PreTerm M PropVar TermVar} {A : PreFormula M PropVar} {m : M}
    (h : HasType Γ M₀ A m) : Derives Γ.erase A m := by
  induction h with
  | conv hEq _ ih => exact .conv hEq.erase ih
  | var hΓ _ μ hA hΘ _ α =>
    rw [TermPreContext.erase_append, TermPreContext.erase_ext]
    exact .var hΓ.erase μ hA hΘ.erase (α ≫ eqToHom (TermPreContext.locks_erase hΘ))
  | unit hΓ => exact .top hΓ.erase
  | absurd _ hA ih => exact .botElim ih hA
  | pair _ _ ih₁ ih₂ => exact .conjIntro ih₁ ih₂
  | fst _ ih => exact .conjElimLeft ih
  | snd _ ih => exact .conjElimRight ih
  | lam _ _ ih => exact .impIntro (by simpa using ih)
  | app _ _ _ ihM ihN => exact .impElim ihM (by simpa using ihN)
  | inl _ hB ih => exact .disjIntroLeft ih hB
  | inr _ hA ih => exact .disjIntroRight hA ih
  | case _ _ _ ihM ihP ihQ => exact .disjElim ihM (by simpa using ihP) (by simpa using ihQ)
  | mod _ _ ih => exact .modIntro (by simpa using ih)
  | letMod _ _ _ _ ihM ihN => exact .modElim (by simpa using ihM) (by simpa using ihN)

/-- Every logical context suffix `PreContext.IsExt r Θ₀ p` lifts to a named-variable suffix
`TermPreContext.IsExt r Θ p` avoiding any prescribed finite variable set `S`. -/
theorem PreContext.IsExt.exists_lift_disjoint [Infinite TermVar] {r p : M}
    {Θ₀ : PreContext M PropVar} (hΘ₀ : PreContext.IsExt r Θ₀ p) (S : Finset TermVar) :
    ∃ Θ : TermPreContext M PropVar TermVar,
      Θ.erase = Θ₀ ∧ TermPreContext.IsExt r Θ p ∧ ∀ z ∈ S, ¬ Θ.MemVar z := by
  induction hΘ₀ with
  | emp => exact ⟨.emp, TermPreContext.erase_emp, .emp _, fun _ _ ↦ TermPreContext.memVar_emp _⟩
  | ext _ μ hA ih =>
    obtain ⟨Θ, he, hΘ, hdisj⟩ := ih
    obtain ⟨x, hxS, hxΘ⟩ := exists_fresh S Θ.varList
    have hxMem : ¬ Θ.MemVar x := fun hm ↦ hxΘ (TermPreContext.mem_varList_iff.mpr hm)
    refine ⟨Θ.ext x μ _, by simp [he], hΘ.ext hxMem μ hA, fun z hz hm ↦ ?_⟩
    rcases (TermPreContext.memVar_ext_iff _ _ _ _ _).mp hm with rfl | hm'
    · exact hxS hz
    · exact hdisj z hz hm'
  | lock _ μ ih =>
    obtain ⟨Θ, he, hΘ, hdisj⟩ := ih
    exact ⟨Θ.lock μ, by simp [he], hΘ.lock μ, fun z hz hm ↦ hdisj z hz (by simpa using hm)⟩

/-- Every well-formed logical context `Γ₀.IsCx m` lifts to a well-formed named-variable context
`Γ.IsCx m` avoiding any prescribed finite variable set `S`. -/
theorem PreContext.IsCx.exists_lift_disjoint [Infinite TermVar] {m : M}
    {Γ₀ : PreContext M PropVar} (hΓ₀ : Γ₀.IsCx m) (S : Finset TermVar) :
    ∃ Γ : TermPreContext M PropVar TermVar,
      Γ.erase = Γ₀ ∧ Γ.IsCx m ∧ ∀ z ∈ S, ¬ Γ.MemVar z := by
  obtain ⟨r, hr⟩ := PreContext.isCx_iff_exists_isExt.mp hΓ₀
  obtain ⟨Γ, he, hExt, hdisj⟩ := hr.exists_lift_disjoint (TermVar := TermVar) S
  exact ⟨Γ, he, hExt.toIsCx, hdisj⟩

private theorem eqCx_lift_both {Ξ₁ Ξ₂ : PreContext M PropVar} {m : M} (h : EqCx Ξ₁ Ξ₂ m) :
    (∀ {Γ₁ : TermPreContext M PropVar TermVar}, Γ₁.IsCx m → Γ₁.erase = Ξ₁ →
      ∃ Γ₂ : TermPreContext M PropVar TermVar, Γ₂.erase = Ξ₂ ∧ EqTermCx Γ₁ Γ₂ m) ∧
    (∀ {Γ₂ : TermPreContext M PropVar TermVar}, Γ₂.IsCx m → Γ₂.erase = Ξ₂ →
      ∃ Γ₁ : TermPreContext M PropVar TermVar, Γ₁.erase = Ξ₁ ∧ EqTermCx Γ₁ Γ₂ m) := by
  induction h with
  | refl _ => exact ⟨fun hΓ₁ he₁ ↦ ⟨_, he₁, .refl hΓ₁⟩, fun hΓ₂ he₂ ↦ ⟨_, he₂, .refl hΓ₂⟩⟩
  | symm _ ih =>
    exact ⟨fun hΓ₂ he₂ ↦ let ⟨Γ₁, he₁, hEq⟩ := ih.2 hΓ₂ he₂; ⟨Γ₁, he₁, hEq.symm⟩,
      fun hΓ₁ he₁ ↦ let ⟨Γ₂, he₂, hEq⟩ := ih.1 hΓ₁ he₁; ⟨Γ₂, he₂, hEq.symm⟩⟩
  | trans _ _ ih₁ ih₂ =>
    refine ⟨fun hΓ₁ he₁ ↦ ?_, fun hΓ₃ he₃ ↦ ?_⟩
    · obtain ⟨Γ₂, he₂, h₁₂⟩ := ih₁.1 hΓ₁ he₁
      obtain ⟨Γ₃, he₃, h₂₃⟩ := ih₂.1 h₁₂.right_isCx he₂
      exact ⟨Γ₃, he₃, h₁₂.trans h₂₃⟩
    · obtain ⟨Γ₂, he₂, h₂₃⟩ := ih₂.2 hΓ₃ he₃
      obtain ⟨Γ₁, he₁, h₁₂⟩ := ih₁.2 h₂₃.left_isCx he₂
      exact ⟨Γ₁, he₁, h₁₂.trans h₂₃⟩
  | ext _ μ hA ih =>
    refine ⟨fun {Γ₁} hΓ₁ he₁ ↦ ?_, fun {Γ₂} hΓ₂ he₂ ↦ ?_⟩
    · cases Γ₁ with
      | emp | lock _ _ => simp at he₁
      | ext Γ₁' x μ' A' =>
        rw [TermPreContext.erase_ext] at he₁
        injection he₁ with he₁' hn' hm' hμ' hA'
        subst hn' hm'; cases eq_of_heq hμ'; subst hA'
        rcases TermPreContext.isCx_ext_iff.mp hΓ₁ with ⟨_, hΓ₁', hx, _⟩
        obtain ⟨Γ₂', he₂', hEq'⟩ := ih.1 hΓ₁' he₁'
        exact ⟨Γ₂'.ext x μ' _, by simp [he₂'], hEq'.ext hx μ' hA⟩
    · cases Γ₂ with
      | emp | lock _ _ => simp at he₂
      | ext Γ₂' x μ' A' =>
        rw [TermPreContext.erase_ext] at he₂
        injection he₂ with he₂' hn' hm' hμ' hA'
        subst hn' hm'; cases eq_of_heq hμ'; subst hA'
        rcases TermPreContext.isCx_ext_iff.mp hΓ₂ with ⟨_, hΓ₂', hx₂, _⟩
        obtain ⟨Γ₁', he₁', hEq'⟩ := ih.2 hΓ₂' he₂'
        have hx₁ : ¬ Γ₁'.MemVar x := fun hm ↦ hx₂ ((hEq'.memVar_iff x).mp hm)
        exact ⟨Γ₁'.ext x μ' _, by simp [he₁'], hEq'.ext hx₁ μ' hA⟩
  | lock _ μ ih =>
    refine ⟨fun {Γ₁} hΓ₁ he₁ ↦ ?_, fun {Γ₂} hΓ₂ he₂ ↦ ?_⟩
    · cases Γ₁ with
      | emp | ext _ _ _ _ => simp at he₁
      | lock Γ₁' μ' =>
        rw [TermPreContext.erase_lock] at he₁
        injection he₁ with he₁' hn' hm' hμ'
        subst hn' hm'; cases eq_of_heq hμ'
        rcases TermPreContext.isCx_lock_iff.mp hΓ₁ with ⟨_, hΓ₁'⟩
        obtain ⟨Γ₂', he₂', hEq'⟩ := ih.1 hΓ₁' he₁'
        exact ⟨Γ₂'.lock μ', by simp [he₂'], hEq'.lock μ'⟩
    · cases Γ₂ with
      | emp | ext _ _ _ _ => simp at he₂
      | lock Γ₂' μ' =>
        rw [TermPreContext.erase_lock] at he₂
        injection he₂ with he₂' hn' hm' hμ'
        subst hn' hm'; cases eq_of_heq hμ'
        rcases TermPreContext.isCx_lock_iff.mp hΓ₂ with ⟨_, hΓ₂'⟩
        obtain ⟨Γ₁', he₁', hEq'⟩ := ih.2 hΓ₂' he₂'
        exact ⟨Γ₁'.lock μ', by simp [he₁'], hEq'.lock μ'⟩
  | lockId _ =>
    refine ⟨fun {Γ₁} hΓ₁ he₁ ↦ ?_, fun {Γ₂} hΓ₂ he₂ ↦ ⟨Γ₂.lock (𝟙 _), by simp [he₂], .lockId hΓ₂⟩⟩
    cases Γ₁ with
    | emp | ext _ _ _ _ => simp at he₁
    | lock Γ₀ μ' =>
      rw [TermPreContext.erase_lock] at he₁
      injection he₁ with he₀ hn' hm' hμ'
      subst hn' hm'; cases eq_of_heq hμ'
      rcases TermPreContext.isCx_lock_iff.mp hΓ₁ with ⟨_, hΓ₀⟩
      exact ⟨Γ₀, he₀, .lockId hΓ₀⟩
  | lockComp _ μ ν =>
    refine ⟨fun {Γ₁} hΓ₁ he₁ ↦ ?_, fun {Γ₂} hΓ₂ he₂ ↦ ?_⟩
    · cases Γ₁ with
      | emp | ext _ _ _ _ => simp at he₁
      | lock Γ₁' ν' =>
        rw [TermPreContext.erase_lock] at he₁
        injection he₁ with he₁' ho' hn' hν'
        subst ho' hn'; cases eq_of_heq hν'
        cases Γ₁' with
        | emp | ext _ _ _ _ => simp at he₁'
        | lock Γ₀ μ' =>
          rw [TermPreContext.erase_lock] at he₁'
          injection he₁' with he₀ hn'' hm' hμ'
          subst hn'' hm'; cases eq_of_heq hμ'
          rcases TermPreContext.isCx_lock_iff.mp hΓ₁ with ⟨_, hΓ₁'⟩
          rcases TermPreContext.isCx_lock_iff.mp hΓ₁' with ⟨_, hΓ₀⟩
          exact ⟨Γ₀.lock (ν' ≫ μ'), by simp [he₀], .lockComp hΓ₀ μ' ν'⟩
    · cases Γ₂ with
      | emp | ext _ _ _ _ => simp at he₂
      | lock Γ₀ ρ' =>
        rw [TermPreContext.erase_lock] at he₂
        injection he₂ with he₀ ho' hm' hρ'
        subst ho' hm'; cases eq_of_heq hρ'
        rcases TermPreContext.isCx_lock_iff.mp hΓ₂ with ⟨_, hΓ₀⟩
        exact ⟨(Γ₀.lock μ).lock ν, by simp [he₀], .lockComp hΓ₀ μ ν⟩

private theorem erase_eq_append_inv {Γ : TermPreContext M PropVar TermVar}
    {Ξ₁ Ξ₂ : PreContext M PropVar} (he : Γ.erase = Ξ₁.append Ξ₂) :
    ∃ Γ₁ Γ₂ : TermPreContext M PropVar TermVar,
      Γ = Γ₁.append Γ₂ ∧ Γ₁.erase = Ξ₁ ∧ Γ₂.erase = Ξ₂ := by
  induction Ξ₂ generalizing Γ with
  | emp =>
    exact ⟨Γ, .emp, (TermPreContext.append_emp Γ).symm,
      by simpa using he, TermPreContext.erase_emp⟩
  | ext Ξ₂' μ A ih =>
    cases Γ with
    | emp | lock _ _ => simp at he
    | ext Γ' x μ' A' =>
      rw [TermPreContext.erase_ext, PreContext.append_ext] at he
      injection he with he' hn' hm' hμ' hA'
      subst hn' hm'; cases eq_of_heq hμ'; subst hA'
      obtain ⟨Γ₁, Γ₂', rfl, he₁, he₂'⟩ := ih he'
      exact ⟨Γ₁, Γ₂'.ext x μ' A', (TermPreContext.append_ext _ _ _ _ _).symm, he₁, by simp [he₂']⟩
  | lock Ξ₂' μ ih =>
    cases Γ with
    | emp | ext _ _ _ _ => simp at he
    | lock Γ' μ' =>
      rw [TermPreContext.erase_lock, PreContext.append_lock] at he
      injection he with he' hn' hm' hμ'
      subst hn' hm'; cases eq_of_heq hμ'
      obtain ⟨Γ₁, Γ₂', rfl, he₁, he₂'⟩ := ih he'
      exact ⟨Γ₁, Γ₂'.lock μ', (TermPreContext.append_lock _ _ _).symm, he₁, by simp [he₂']⟩

/-- Curry–Howard term assignment: every natural deduction derivation `Γ.erase ⊢ A @ m` lifts to a
well-typed lambda term `Γ ⊢ M₀ : A @ m` over any well-formed term context `Γ` with infinite
variable supply `[Infinite TermVar]`. -/
theorem Derives.exists_hasType [Infinite TermVar] {Ξ : PreContext M PropVar}
    {A : PreFormula M PropVar} {m : M} (hD : Derives Ξ A m)
    {Γ : TermPreContext M PropVar TermVar} (hΓ : Γ.IsCx m) (he : Γ.erase = Ξ) :
    ∃ M₀ : PreTerm M PropVar TermVar, HasType Γ M₀ A m := by
  induction hD generalizing Γ with
  | conv heq _ ih =>
    obtain ⟨Γ₁, he₁, hEq⟩ := (eqCx_lift_both heq).2 hΓ he
    obtain ⟨M₀, hM₀⟩ := ih hEq.left_isCx he₁
    exact ⟨M₀, .conv hEq hM₀⟩
  | @var _ _ _ _ μ _ hφ Θ₀ hΘ₀ α =>
    obtain ⟨Γ₁, Θ, rfl, he₁, heΘ⟩ := erase_eq_append_inv he
    cases Γ₁ with
    | emp | lock _ _ => simp at he₁
    | ext Γ₀ x μ' φ' =>
      rw [TermPreContext.erase_ext] at he₁
      injection he₁ with he₀ hn' hm' hμ' hφ'
      subst hn' hm'; cases eq_of_heq hμ'; subst hφ'
      rcases TermPreContext.isCx_append_iff.mp hΓ with ⟨hdisj, m'', hΓ₀ext, hΘ⟩
      rcases TermPreContext.isCx_ext_iff.mp hΓ₀ext with ⟨rfl, hΓ₀, hx, _⟩
      have hLocks : Θ.locks hΘ = Θ₀.locks hΘ₀ := by
        rw [TermPreContext.locks_erase hΘ]
        cases heΘ
        rfl
      exact ⟨.var x (α ≫ eqToHom hLocks.symm), .var hΓ₀ hx μ' hφ hΘ hdisj _⟩
  | top _ => exact ⟨.unit, .unit hΓ⟩
  | botElim _ hφ ih =>
    obtain ⟨M₀, hM₀⟩ := ih hΓ he
    exact ⟨.absurd _ M₀, .absurd hM₀ hφ⟩
  | conjIntro _ _ ih₁ ih₂ =>
    obtain ⟨M₁, h₁⟩ := ih₁ hΓ he; obtain ⟨M₂, h₂⟩ := ih₂ hΓ he
    exact ⟨.pair M₁ M₂, .pair h₁ h₂⟩
  | conjElimLeft _ ih =>
    obtain ⟨P, hP⟩ := ih hΓ he; exact ⟨.fst P, .fst hP⟩
  | conjElimRight _ ih =>
    obtain ⟨P, hP⟩ := ih hΓ he; exact ⟨.snd P, .snd hP⟩
  | disjIntroLeft _ hψ ih =>
    obtain ⟨M₀, hM₀⟩ := ih hΓ he; exact ⟨.inl M₀, .inl hM₀ hψ⟩
  | disjIntroRight hφ _ ih =>
    obtain ⟨M₀, hM₀⟩ := ih hΓ he; exact ⟨.inr M₀, .inr hM₀ hφ⟩
  | disjElim hdisj _ _ ihd ihl ihr =>
    rcases (PreFormula.isWff_disj_iff _ _ _).mp hdisj.isWff with ⟨hφ, hψ⟩
    obtain ⟨M₀, hM₀⟩ := ihd hΓ he
    obtain ⟨x, _, hxL⟩ := exists_fresh (∅ : Finset TermVar) Γ.varList
    obtain ⟨y, _, hyL⟩ := exists_fresh (∅ : Finset TermVar) Γ.varList
    have hx : ¬ Γ.MemVar x := fun hm ↦ hxL (TermPreContext.mem_varList_iff.mpr hm)
    have hy : ¬ Γ.MemVar y := fun hm ↦ hyL (TermPreContext.mem_varList_iff.mpr hm)
    obtain ⟨P, hP⟩ := ihl (hΓ.ext hx (𝟙 _) hφ) (by simp [he])
    obtain ⟨Q, hQ⟩ := ihr (hΓ.ext hy (𝟙 _) hψ) (by simp [he])
    exact ⟨.case _ M₀ x _ P y _ Q, .case hM₀ hP hQ⟩
  | @impIntro _ _ _ μ _ _ hBody ih =>
    rcases PreContext.isCx_ext_iff.mp hBody.isCx with ⟨_, _, hφ⟩
    obtain ⟨x, _, hxL⟩ := exists_fresh (∅ : Finset TermVar) Γ.varList
    have hx : ¬ Γ.MemVar x := fun hm ↦ hxL (TermPreContext.mem_varList_iff.mpr hm)
    obtain ⟨M₀, hM₀⟩ := ih (hΓ.ext hx μ hφ) (by simp [he])
    exact ⟨.lam x μ _ M₀, .lam μ hM₀⟩
  | @impElim _ _ _ μ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨M₁, h₁⟩ := ih₁ hΓ he
    obtain ⟨M₂, h₂⟩ := ih₂ (hΓ.lock μ) (by simp [he])
    exact ⟨.app μ M₁ M₂, .app μ h₁ h₂⟩
  | @modIntro _ _ _ μ _ _ ih =>
    obtain ⟨M₀, hM₀⟩ := ih (hΓ.lock μ) (by simp [he])
    exact ⟨.mod μ M₀, .mod μ hM₀⟩
  | @modElim _ _ _ _ ν μ _ _ _ hmin ih₁ ih₂ =>
    rcases PreContext.isCx_ext_iff.mp hmin.isCx with ⟨_, _, hφ⟩
    obtain ⟨M₀, hM₀⟩ := ih₁ (hΓ.lock μ) (by simp [he])
    obtain ⟨x, _, hxL⟩ := exists_fresh (∅ : Finset TermVar) Γ.varList
    have hx : ¬ Γ.MemVar x := fun hm ↦ hxL (TermPreContext.mem_varList_iff.mpr hm)
    obtain ⟨N₀, hN₀⟩ := ih₂ (hΓ.ext hx (ν ≫ μ) hφ) (by simp [he])
    exact ⟨.letMod μ ν x _ M₀ N₀, .letMod μ ν hM₀ hN₀⟩

/-- Exact Curry–Howard equivalence between logical derivability `Γ.erase ⊢ A @ m` and
inhabitation `∃ M₀, Γ ⊢ M₀ : A @ m` for any well-formed term context `Γ`. -/
theorem curry_howard_iff [Infinite TermVar] {Γ : TermPreContext M PropVar TermVar}
    {A : PreFormula M PropVar} {m : M} (hΓ : Γ.IsCx m) :
    Derives Γ.erase A m ↔ ∃ M₀ : PreTerm M PropVar TermVar, HasType Γ M₀ A m :=
  ⟨fun hD ↦ hD.exists_hasType hΓ rfl, fun ⟨_, hM⟩ ↦ hM.erase_derives⟩

end CurryHoward

/-! ### Universal consistency and 3-element Heyting independence of Excluded Middle -/

private def heytingImp (a b : Fin 3) : Fin 3 := if a ≤ b then 2 else b

private theorem not_two_le_zero_fin3 : ¬ ((2 : Fin 3) ≤ 0) := by decide
private theorem not_two_le_lem_fin3 : ¬ ((2 : Fin 3) ≤ max 1 (heytingImp 1 0)) := by decide

section HeytingConsistency

variable {M : Type u} [Bicategory.{w, v} M] {PropVar : Type u'} {TermVar : Type u''}

private def heytingVal (v : PropVar → Fin 3) : PreFormula M PropVar → Fin 3
  | .var p => v p
  | .top => 2
  | .bot => 0
  | .conj φ ψ => min (heytingVal v φ) (heytingVal v ψ)
  | .disj φ ψ => max (heytingVal v φ) (heytingVal v ψ)
  | .imp _ φ ψ => heytingImp (heytingVal v φ) (heytingVal v ψ)
  | .mod _ φ => heytingVal v φ

private def heytingCtx (v : PropVar → Fin 3) : PreContext M PropVar → Fin 3
  | .emp => 2
  | .ext Γ _ φ => min (heytingCtx v Γ) (heytingVal v φ)
  | .lock Γ _ => heytingCtx v Γ

private theorem heytingCtx_append (v : PropVar → Fin 3) (Γ Θ : PreContext M PropVar) :
    heytingCtx v (Γ.append Θ) = min (heytingCtx v Γ) (heytingCtx v Θ) := by
  induction Θ with
  | emp =>
    have h2 : ∀ a : Fin 3, a = min a 2 := by decide
    rw [PreContext.append_emp, heytingCtx]
    exact h2 (heytingCtx v Γ)
  | ext _ _ _ ih =>
    have hassoc : ∀ a b c : Fin 3, min (min a b) c = min a (min b c) := by decide
    simpa [PreContext.append_ext, heytingCtx, ih] using hassoc _ _ _
  | lock _ _ ih => simpa [PreContext.append_lock, heytingCtx] using ih

private theorem heytingCtx_eqCx (v : PropVar → Fin 3) {Γ₁ Γ₂ : PreContext M PropVar} {m : M}
    (h : EqCx Γ₁ Γ₂ m) : heytingCtx v Γ₁ = heytingCtx v Γ₂ := by
  induction h with
  | refl _ | lockId _ | lockComp _ _ _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | ext _ _ _ ih => simp [heytingCtx, ih]
  | lock _ _ ih => exact ih

private theorem heyting_sound (v : PropVar → Fin 3) {Γ : PreContext M PropVar}
    {φ : PreFormula M PropVar} {m : M} (h : Derives Γ φ m) :
    heytingCtx v Γ ≤ heytingVal v φ := by
  induction h with
  | conv heq _ ih => rwa [← heytingCtx_eqCx v heq]
  | var _ _ _ _ _ =>
    rw [heytingCtx_append, heytingCtx]
    exact (by decide : ∀ a b c : Fin 3, min (min a b) c ≤ b) _ _ _
  | top _ => exact (by decide : ∀ c : Fin 3, c ≤ 2) _
  | botElim _ _ ih => exact (by decide : ∀ c d : Fin 3, c ≤ 0 → c ≤ d) _ _ ih
  | conjIntro _ _ ih₁ ih₂ =>
    exact (by decide : ∀ c a b : Fin 3, c ≤ a → c ≤ b → c ≤ min a b) _ _ _ ih₁ ih₂
  | conjElimLeft _ ih =>
    exact (by decide : ∀ c a b : Fin 3, c ≤ min a b → c ≤ a) _ _ _ ih
  | conjElimRight _ ih =>
    exact (by decide : ∀ c a b : Fin 3, c ≤ min a b → c ≤ b) _ _ _ ih
  | disjIntroLeft _ _ ih =>
    exact (by decide : ∀ c a b : Fin 3, c ≤ a → c ≤ max a b) _ _ _ ih
  | disjIntroRight _ _ ih =>
    exact (by decide : ∀ c a b : Fin 3, c ≤ b → c ≤ max a b) _ _ _ ih
  | disjElim _ _ _ ihd ihl ihr =>
    exact (by decide : ∀ c a b d : Fin 3,
      c ≤ max a b → min c a ≤ d → min c b ≤ d → c ≤ d) _ _ _ _ ihd ihl ihr
  | impIntro _ ih =>
    exact (by decide : ∀ c a b : Fin 3, min c a ≤ b → c ≤ heytingImp a b) _ _ _ ih
  | impElim _ _ ih₁ ih₂ =>
    exact (by decide : ∀ c a b : Fin 3, c ≤ heytingImp a b → c ≤ a → c ≤ b) _ _ _ ih₁ ih₂
  | modIntro _ ih => exact ih
  | modElim _ _ ih₁ ih₂ =>
    exact (by decide : ∀ c a b : Fin 3, c ≤ a → min c a ≤ b → c ≤ b) _ _ _ ih₁ ih₂

/-- Universal logical consistency: `· ⊢ ⊥ @ m` is underivable at every mode `m` of every mode
theory `M`. -/
theorem not_derives_bot (m : M) : ¬ Derives (.emp : PreContext M PropVar) .bot m := by
  intro h
  have hle := heyting_sound (fun _ ↦ (0 : Fin 3)) h
  simp only [heytingCtx, heytingVal] at hle
  exact not_two_le_zero_fin3 hle

/-- Universal type-theoretic consistency: no closed lambda term inhabits `⊥` at any mode `m`. -/
theorem not_hasType_bot (m : M) (M₀ : PreTerm M PropVar TermVar) :
    ¬ HasType (.emp : TermPreContext M PropVar TermVar) M₀ .bot m := by
  intro h
  have hd := h.erase_derives
  rw [TermPreContext.erase_emp] at hd
  exact not_derives_bot m hd

/-- Intuitionistic independence of Excluded Middle: `· ⊢ p ∨ ¬p @ m` is underivable for every
propositional variable `p` and mode `m` in pure multimodal natural deduction. -/
theorem not_derives_lem (m : M) (p : PropVar) :
    ¬ Derives (.emp : PreContext M PropVar) (.disj (.var p) ((PreFormula.var p).neg m)) m := by
  intro h
  have hle := heyting_sound (fun _ ↦ (1 : Fin 3)) h
  simp only [heytingCtx, heytingVal, PreFormula.neg_def, PreFormula.plainImp_def] at hle
  exact not_two_le_lem_fin3 hle

/-- Consistency of the combined intuitionistic–classical system `DerivesIntCl` at every mode
`m : IntClMode`. -/
theorem DerivesIntCl.not_bot (m : IntClMode) :
    ¬ DerivesIntCl (.emp : PreContext IntClMode PropVar) .bot m := by
  rcases m with ⟨_ | _⟩
  · intro h
    exact not_derives_bot IntClMode.intMode (DerivesIntCl.iff_derives_at_intMode.mp h)
  · intro h
    have hMod : DerivesIntCl (.emp : PreContext IntClMode PropVar)
        (.mod IntClMode.prov .bot) IntClMode.clMode :=
      .botElim h PreFormula.IsWff.bot.mod
    exact not_derives_bot IntClMode.intMode (DerivesIntCl.mod_prov_iff_derives.mp hMod)

/-- Over `IntClMode`, Excluded Middle `p ∨ ¬p` is unprovable at the intuitionistic mode
`intMode`, even though it holds at the classical mode `clMode`. -/
theorem DerivesIntCl.not_lem_intMode (p : PropVar) :
    ¬ DerivesIntCl .emp (.disj (.var p) ((PreFormula.var p).neg IntClMode.intMode))
        IntClMode.intMode :=
  fun h ↦ not_derives_lem IntClMode.intMode p (DerivesIntCl.iff_derives_at_intMode.mp h)

/-- Over `IntClMode`, `· ⊢ ⟨P | p ∨ ¬p⟩ @ clMode` is unprovable, sharply separating internal
intuitionistic Excluded Middle `⟨P | p ∨ ¬p⟩` from the classical decidability law
`⟨P | p⟩ ∨ ¬⟨P | p⟩` (`DerivesIntCl.prov_lem_cl`). -/
theorem DerivesIntCl.not_mod_prov_lem_clMode (p : PropVar) :
    ¬ DerivesIntCl .emp
        (.mod IntClMode.prov (.disj (.var p) ((PreFormula.var p).neg IntClMode.intMode)))
        IntClMode.clMode :=
  fun h ↦ not_derives_lem IntClMode.intMode p (DerivesIntCl.mod_prov_iff_derives.mp h)

end HeytingConsistency

end MultimodalLogic

end Papers.arxiv_2211_06217

end
