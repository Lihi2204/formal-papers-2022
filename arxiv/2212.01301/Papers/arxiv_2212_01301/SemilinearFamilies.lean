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

import Mathlib.Tactic.Linarith

/-!
# Section 5: Closure Operations on Semilinear Families and Well-Behaved Languages

This module formalizes Section 5 of Ibarra and McQuillan, "Semilinearity of Families of Languages"
(`arXiv:2212.01301`, `main.tex:725-858`): positive and negative semilinearity preservation under
standard language operations, the family `LL_WB` of well-behaved semilinear languages, bounded
Ginsburg semilinearity of bounded languages in `LL_WB`, and the weak-coding characterization of
well-behaved languages.

## Main definitions

- `langRQuot`, `langLQuot`: right and left quotients of languages.
- `complFamily`, `diffFamily`, `unionFamily`, `interSelfFamily`, `concatFamily`, `starFamily`,
  `rquotFamily`, `lquotFamily`, `homFamily`, `invHomFamily`, `invWeakCodingFamily`.
- `IsWellBehaved`, `wellBehavedFamily` (`LL_WB`).
- `boundedWord`, `IsBoundedBy`, `IsBoundedGinsburgSemilinear`.

## Main results

- `isSemilinearFamily_starFamily`, `isSemilinearFamily_unionFamily`,
  `isSemilinearFamily_concatFamily`, `isSemilinearFamily_homFamily`,
  `isSemilinearFamily_invWeakCodingFamily`: positive semilinearity preservation
  (`main.tex:748,779`).
- `prop_non_semilinear_closures`: Section 5 Proposition (`main.tex:752`) showing that complement,
  difference, right quotient, left quotient, intersection, and inverse homomorphism need not
  preserve semilinearity.
- `prop_wellBehaved_basic` (`main.tex:793`), `prop_wellBehavedFamily_largest` (`main.tex:816`),
  `prop_bounded_wellBehaved_ginsburg` (`main.tex:836`), and
  `prop_wellBehaved_iff_weakCoding_inter_reg` (`main.tex:846`).
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata

/-! ### Closure Operations on Language Families (`main.tex:730-742`) -/

/-- Right quotient of two languages: `L₁ L₂⁻¹ = { u | ∃ v ∈ L₂, u ++ v ∈ L₁ }`. -/
def langRQuot {α : Type*} (L₁ L₂ : Language α) : Language α :=
  { u | ∃ v ∈ L₂, u ++ v ∈ L₁ }

/-- Left quotient of two languages: `L₁⁻¹ L₂ = { v | ∃ u ∈ L₁, u ++ v ∈ L₂ }`. -/
def langLQuot {α : Type*} (L₁ L₂ : Language α) : Language α :=
  { v | ∃ u ∈ L₁, u ++ v ∈ L₂ }

/-- Family of complements `overline(ℱ)` (`main.tex:732`). -/
def complFamily (ℱ : LanguageFamily) : LanguageFamily :=
  ⟨fun α _ => { L | ∃ L₀ ∈ ℱ.mem α, L = L₀ᶜ }⟩

/-- Family of differences `ℱ_D` (`main.tex:733`). -/
def diffFamily (ℱ : LanguageFamily) : LanguageFamily :=
  ⟨fun α _ => { L | ∃ L₁ ∈ ℱ.mem α, ∃ L₂ ∈ ℱ.mem α, L = L₁ - L₂ }⟩

/-- Family of unions `ℱ_∪` (`main.tex:734`). -/
def unionFamily (ℱ : LanguageFamily) : LanguageFamily :=
  ⟨fun α _ => { L | ∃ L₁ ∈ ℱ.mem α, ∃ L₂ ∈ ℱ.mem α, L = L₁ + L₂ }⟩

/-- Family of intersections `ℱ_∩` (`main.tex:735`). -/
def interSelfFamily (ℱ : LanguageFamily) : LanguageFamily :=
  ⟨fun α _ => { L | ∃ L₁ ∈ ℱ.mem α, ∃ L₂ ∈ ℱ.mem α, L = L₁ ⊓ L₂ }⟩

/-- Family of concatenations `ℱℱ` (`main.tex:736`). -/
def concatFamily (ℱ : LanguageFamily) : LanguageFamily :=
  ⟨fun α _ => { L | ∃ L₁ ∈ ℱ.mem α, ∃ L₂ ∈ ℱ.mem α, L = L₁ * L₂ }⟩

/-- Family of Kleene stars `ℱ^*` (`main.tex:737`). -/
def starFamily (ℱ : LanguageFamily) : LanguageFamily :=
  ⟨fun α _ => { L | ∃ L₀ ∈ ℱ.mem α, L = L₀∗ }⟩

/-- Family of right quotients `ℱ_{RQ}` (`main.tex:738`). -/
def rquotFamily (ℱ : LanguageFamily) : LanguageFamily :=
  ⟨fun α _ => { L | ∃ L₁ ∈ ℱ.mem α, ∃ L₂ ∈ ℱ.mem α, L = langRQuot L₁ L₂ }⟩

/-- Family of left quotients `ℱ_{LQ}` (`main.tex:739`). -/
def lquotFamily (ℱ : LanguageFamily) : LanguageFamily :=
  ⟨fun α _ => { L | ∃ L₁ ∈ ℱ.mem α, ∃ L₂ ∈ ℱ.mem α, L = langLQuot L₁ L₂ }⟩

/-- Family of homomorphic images `H(ℱ)` (`main.tex:740`). -/
def homFamily (ℱ : LanguageFamily) : LanguageFamily :=
  ⟨fun β _ => { L | ∃ (α : Type) (_ : Finite α) (L₀ : Language α) (h : Language.Hom α β),
    L₀ ∈ ℱ.mem α ∧ L = L₀.image h }⟩

/-- Family of inverse homomorphic images `H⁻¹(ℱ)` (`main.tex:741`). -/
def invHomFamily (ℱ : LanguageFamily) : LanguageFamily :=
  ⟨fun α _ => { L | ∃ (β : Type) (_ : Finite β) (L₀ : Language β) (h : Language.Hom α β),
    L₀ ∈ ℱ.mem β ∧ L = L₀.preimage h }⟩

/-- Family of inverse weak-coding images (`main.tex:779`). -/
def invWeakCodingFamily (ℱ : LanguageFamily) : LanguageFamily :=
  ⟨fun α _ => { L | ∃ (β : Type) (_ : Finite β) (L₀ : Language β) (h : Language.Hom α β),
    L₀ ∈ ℱ.mem β ∧ IsWeakCoding h ∧ L = L₀.preimage h }⟩

/-! ### Positive Semilinearity Closures (`main.tex:748-749, 779`) -/

theorem isSemilinearFamily_starFamily {ℱ : LanguageFamily} (h : IsSemilinearFamily ℱ) :
    IsSemilinearFamily (starFamily ℱ) := by
  rw [isSemilinearFamily_iff] at h ⊢
  rintro α _ L ⟨L₀, hL₀, rfl⟩; exact (h α L₀ hL₀).kstar

theorem isSemilinearFamily_unionFamily {ℱ : LanguageFamily} (h : IsSemilinearFamily ℱ) :
    IsSemilinearFamily (unionFamily ℱ) := by
  rw [isSemilinearFamily_iff] at h ⊢
  rintro α _ L ⟨L₁, h₁, L₂, h₂, rfl⟩; exact (h α L₁ h₁).add (h α L₂ h₂)

theorem isSemilinearFamily_concatFamily {ℱ : LanguageFamily} (h : IsSemilinearFamily ℱ) :
    IsSemilinearFamily (concatFamily ℱ) := by
  rw [isSemilinearFamily_iff] at h ⊢
  rintro α _ L ⟨L₁, h₁, L₂, h₂, rfl⟩; exact (h α L₁ h₁).mul (h α L₂ h₂)

theorem isSemilinearFamily_homFamily {ℱ : LanguageFamily} (h : IsSemilinearFamily ℱ) :
    IsSemilinearFamily (homFamily ℱ) := by
  rw [isSemilinearFamily_iff] at h ⊢
  rintro β _ L ⟨α, _, L₀, f, hL₀, rfl⟩; exact (h α L₀ hL₀).image_hom f

theorem isSemilinearFamily_invWeakCodingFamily {ℱ : LanguageFamily} (h : IsSemilinearFamily ℱ) :
    IsSemilinearFamily (invWeakCodingFamily ℱ) := by
  rw [isSemilinearFamily_iff] at h ⊢
  rintro α _ L ⟨β, _, L₀, f, hL₀, hf, rfl⟩
  exact isSemilinear_preimage_weakCoding (h β L₀ hL₀) hf

/-! ### Negative Semilinearity Closures (Proposition at `main.tex:752`) -/

/-- The triangular-block language `{ a^1 # a^2 # ... # a^k # | k ≥ 1 }` over `Bool`
(`false = a`, `true = #`), used in the proof of Proposition `main.tex:752`. -/
def triangularLang : Language Bool :=
  { w : List Bool |
      ∃ k ≥ 1, w = (List.range k).flatMap fun i => List.replicate (i + 1) false ++ [true] }

private theorem parikh_triangular_word (k : ℕ) :
    parikh ((List.range k).flatMap fun i => List.replicate (i + 1) false ++ [true]) false =
      k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, parikh_append, Pi.add_apply, ih, parikh_append, Pi.add_apply,
      parikh_replicate, Pi.smul_apply, smul_eq_mul, parikh_singleton_self,
      parikh_singleton_ne (by decide : false ≠ true)]
    have hev : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
    have hev2 : 2 ∣ (k + 1) * (k + 1 + 1) := Nat.even_mul_succ_self (k + 1) |>.two_dvd
    have hmul : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    have h1 : 2 * (k * (k + 1) / 2) = k * (k + 1) := Nat.mul_div_cancel' hev
    have h2 : 2 * ((k + 1) * (k + 1 + 1) / 2) = (k + 1) * (k + 1 + 1) := Nat.mul_div_cancel' hev2
    omega

theorem not_isSemilinear_triangularLang : ¬ IsSemilinear triangularLang := by
  intro h
  have hproj : IsSemilinearSet ((fun v : Bool → ℕ => v false) '' parikhImage triangularLang) :=
    IsSemilinearSet.image (isSemilinear_iff.mp h) (Pi.evalAddMonoidHom (fun _ : Bool => ℕ) false)
  have heq : (fun v : Bool → ℕ => v false) '' parikhImage triangularLang =
      { m : ℕ | ∃ k ≥ 1, m = k * (k + 1) / 2 } := by
    ext m
    change (∃ v ∈ parikhImage triangularLang, v false = m) ↔ ∃ k ≥ 1, m = k * (k + 1) / 2
    simp only [mem_parikhImage]
    constructor
    · rintro ⟨_, ⟨w, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
      exact ⟨k, hk, parikh_triangular_word k⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨parikh ((List.range k).flatMap fun i => List.replicate (i + 1) false ++ [true]),
        ⟨_, ⟨k, hk, rfl⟩, rfl⟩, parikh_triangular_word k⟩
  rw [heq] at hproj
  exact not_isSemilinearSet_triangular hproj

theorem isSemilinear_compl_triangularLang : IsSemilinear (triangularLangᶜ) := by
  rw [isSemilinear_iff]
  have huniv : parikhImage (triangularLangᶜ) = Set.univ := by
    ext v
    simp only [mem_parikhImage, Set.mem_univ, iff_true]
    refine ⟨List.replicate (v true) true ++ List.replicate (v false) false, ?_, ?_⟩
    · intro hmem
      rcases hmem with ⟨k, hk, heq⟩
      cases hvt : v true with
      | zero =>
        have hmem_t : true ∈ (List.range k).flatMap
            (fun i => List.replicate (i + 1) false ++ [true]) := by
          rw [List.mem_flatMap]
          exact ⟨0, List.mem_range.mpr (by omega), by simp⟩
        rw [← heq, hvt] at hmem_t
        simp at hmem_t
      | succ n =>
        have hhead : ((List.range k).flatMap
            (fun i => List.replicate (i + 1) false ++ [true])).head? = some false := by
          cases k with
          | zero => omega
          | succ k' =>
            rw [show List.range (k' + 1) = 0 :: (List.range k').map Nat.succ from
              List.range_succ_eq_map]
            simp
        rw [← heq, hvt, List.replicate_succ, List.cons_append] at hhead
        simp at hhead
    · ext b
      cases b <;> simp [parikh_count, List.count_replicate]
  rw [huniv]
  exact IsSemilinearSet.univ

/-- The three-letter alphabet `{a, c, d}` used in Section 5 (`main.tex:770`). -/
private inductive SymACD | a | c | d
  deriving DecidableEq

private instance : Fintype SymACD :=
  ⟨{.a, .c, .d}, fun x => by cases x <;> simp⟩

/-- The four-letter alphabet `{b, e, f, g}` used in Section 5 (`main.tex:774`). -/
private inductive SymBEFG | b | e | f | g
  deriving DecidableEq

private instance : Fintype SymBEFG :=
  ⟨{.b, .e, .f, .g}, fun x => by cases x <;> simp⟩

/-- `L' = c L d ∪ d a* c` over `{a, c, d}` where `L = { a^(n^2) }` (`main.tex:770`). -/
private def witnessL' : Language SymACD :=
  { w | (∃ n : ℕ, w = SymACD.c :: List.replicate (n * n) SymACD.a ++ [SymACD.d]) ∨
        (∃ m : ℕ, w = SymACD.d :: List.replicate m SymACD.a ++ [SymACD.c]) }

private theorem isSemilinear_witnessL' : IsSemilinear witnessL' := by
  let R : Language SymACD :=
    { w | ∃ m : ℕ, w = SymACD.d :: List.replicate m SymACD.a ++ [SymACD.c] }
  have hR_reg : R.IsRegular := by
    have hEq : R = ({[SymACD.d]} : Language SymACD) * ({[SymACD.a]} : Language SymACD)∗ *
        ({[SymACD.c]} : Language SymACD) := by
      ext w
      change (∃ m : ℕ, w = SymACD.d :: List.replicate m SymACD.a ++ [SymACD.c]) ↔
        w ∈ ({[SymACD.d]} : Language SymACD) * ({[SymACD.a]} : Language SymACD)∗ *
          ({[SymACD.c]} : Language SymACD)
      simp only [Language.mem_mul, Language.mem_kstar]
      constructor
      · rintro ⟨m, rfl⟩
        refine ⟨SymACD.d :: List.replicate m SymACD.a,
          ⟨[SymACD.d], rfl, List.replicate m SymACD.a,
            ⟨List.replicate m [SymACD.a], by simp, fun x hx => by
              rw [List.mem_replicate] at hx; exact hx.2⟩, rfl⟩,
          [SymACD.c], rfl, rfl⟩
      · rintro ⟨_, ⟨u₁, hu₁, u₂, ⟨S, rfl, hS⟩, rfl⟩, u₃, hu₃, rfl⟩
        have hu₁' : u₁ = [SymACD.d] := hu₁
        have hu₃' : u₃ = [SymACD.c] := hu₃
        subst hu₁'; subst hu₃'
        have hflat : S.flatten = List.replicate S.length SymACD.a := by
          induction S with
          | nil => rfl
          | cons s S ih =>
            have hs : s = [SymACD.a] := hS s List.mem_cons_self
            subst hs
            simp [ih (fun x hx => hS x (List.mem_cons_of_mem _ hx)), List.replicate_succ]
        exact ⟨S.length, by simp [hflat]⟩
    rw [hEq]
    exact Cslib.Language.IsRegular.mul
      (Cslib.Language.IsRegular.mul (IsRegular.char SymACD.d)
        (IsRegular.kstar (IsRegular.char SymACD.a)))
      (IsRegular.char SymACD.c)
  have hle : LetterEquivalent witnessL' R := by
    rw [letterEquivalent_iff]
    ext v
    simp only [mem_parikhImage]
    constructor
    · rintro ⟨w, ⟨n, rfl⟩ | ⟨m, rfl⟩, rfl⟩
      · refine ⟨SymACD.d :: List.replicate (n * n) SymACD.a ++ [SymACD.c], ⟨n * n, rfl⟩, ?_⟩
        ext x
        cases x <;> simp [parikh_count]
      · exact ⟨_, ⟨m, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨m, rfl⟩, rfl⟩
      exact ⟨_, Or.inr ⟨m, rfl⟩, rfl⟩
  exact (isSemilinear_of_isRegular hR_reg).of_letterEquivalent hle

/-- **Section 5 Proposition (`main.tex:752`)**: If `ℱ` is a semilinear family, then none of
`complFamily ℱ`, `diffFamily ℱ`, `rquotFamily ℱ`, `lquotFamily ℱ`, `interSelfFamily ℱ`, or
`invHomFamily ℱ` need be semilinear. -/
theorem prop_non_semilinear_closures :
    (∃ ℱ : LanguageFamily, IsSemilinearFamily ℱ ∧ ¬ IsSemilinearFamily (complFamily ℱ)) ∧
    (∃ ℱ : LanguageFamily, IsSemilinearFamily ℱ ∧ ¬ IsSemilinearFamily (diffFamily ℱ)) ∧
    (∃ ℱ : LanguageFamily, IsSemilinearFamily ℱ ∧ ¬ IsSemilinearFamily (rquotFamily ℱ)) ∧
    (∃ ℱ : LanguageFamily, IsSemilinearFamily ℱ ∧ ¬ IsSemilinearFamily (lquotFamily ℱ)) ∧
    (∃ ℱ : LanguageFamily, IsSemilinearFamily ℱ ∧ ¬ IsSemilinearFamily (interSelfFamily ℱ)) ∧
    (∃ ℱ : LanguageFamily, IsSemilinearFamily ℱ ∧ ¬ IsSemilinearFamily (invHomFamily ℱ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Complement: `ℱ = { triangularLangᶜ }`.
    refine ⟨singletonFamily (triangularLangᶜ), ?_, ?_⟩
    · rw [isSemilinearFamily_iff]
      intro α _ L hL
      rcases mem_singletonFamily_iff.mp hL with ⟨rfl, rfl⟩
      exact isSemilinear_compl_triangularLang
    · intro h
      have hmem : triangularLang ∈ (complFamily (singletonFamily (triangularLangᶜ))).mem Bool :=
        ⟨triangularLangᶜ, mem_singletonFamily_self _, (compl_compl _).symm⟩
      exact not_isSemilinear_triangularLang (isSemilinearFamily_iff.mp h Bool triangularLang hmem)
  · -- 2. Difference: `ℱ = { ⊤, triangularLangᶜ }`.
    let ℱ : LanguageFamily :=
      singletonFamily (⊤ : Language Bool) ⊔ singletonFamily (triangularLangᶜ)
    refine ⟨ℱ, ?_, ?_⟩
    · rw [isSemilinearFamily_iff]
      intro α _ L hL
      rcases LanguageFamily.mem_sup.mp hL with h1 | h2
      · rcases mem_singletonFamily_iff.mp h1 with ⟨rfl, rfl⟩; exact isSemilinear_univ
      · rcases mem_singletonFamily_iff.mp h2 with ⟨rfl, rfl⟩
        exact isSemilinear_compl_triangularLang
    · intro h
      have hmem : triangularLang ∈ (diffFamily ℱ).mem Bool := by
        refine ⟨⊤, LanguageFamily.mem_sup.mpr (Or.inl (mem_singletonFamily_self _)),
          triangularLangᶜ, LanguageFamily.mem_sup.mpr (Or.inr (mem_singletonFamily_self _)), ?_⟩
        ext w
        exact ⟨fun hw => ⟨trivial, not_not.mpr hw⟩, fun ⟨_, hw⟩ => not_not.mp hw⟩
      exact not_isSemilinear_triangularLang (isSemilinearFamily_iff.mp h Bool triangularLang hmem)
  · -- 3. Right quotient: `witnessL' {d}⁻¹ = c { a^(n^2) }`.
    let ℱ : LanguageFamily :=
      singletonFamily witnessL' ⊔ singletonFamily ({[SymACD.d]} : Language SymACD)
    refine ⟨ℱ, ?_, ?_⟩
    · rw [isSemilinearFamily_iff]
      intro α _ L hL
      rcases LanguageFamily.mem_sup.mp hL with h1 | h2
      · rcases mem_singletonFamily_iff.mp h1 with ⟨rfl, rfl⟩; exact isSemilinear_witnessL'
      · rcases mem_singletonFamily_iff.mp h2 with ⟨rfl, rfl⟩; exact isSemilinear_singleton _
    · intro h
      have hq : IsSemilinear (langRQuot witnessL' {[SymACD.d]}) :=
        isSemilinearFamily_iff.mp h SymACD _
          ⟨witnessL', LanguageFamily.mem_sup.mpr (Or.inl (mem_singletonFamily_self _)),
            {[SymACD.d]}, LanguageFamily.mem_sup.mpr (Or.inr (mem_singletonFamily_self _)), rfl⟩
      have hproj : IsSemilinearSet ((fun v : SymACD → ℕ => v SymACD.a) ''
          parikhImage (langRQuot witnessL' {[SymACD.d]})) :=
        IsSemilinearSet.image (isSemilinear_iff.mp hq)
          (Pi.evalAddMonoidHom (fun _ : SymACD => ℕ) SymACD.a)
      have heq : (fun v : SymACD → ℕ => v SymACD.a) ''
          parikhImage (langRQuot witnessL' {[SymACD.d]}) = { m : ℕ | ∃ n : ℕ, m = n * n } := by
        ext m
        change (∃ v ∈ parikhImage (langRQuot witnessL' {[SymACD.d]}), v SymACD.a = m) ↔
          ∃ n : ℕ, m = n * n
        simp only [mem_parikhImage]
        constructor
        · rintro ⟨_, ⟨u, ⟨v, hv, hmem⟩, rfl⟩, rfl⟩
          have hv' : v = [SymACD.d] := hv
          subst hv'
          rcases hmem with ⟨n, heq⟩ | ⟨k, heq⟩
          · have hu : u = SymACD.c :: List.replicate (n * n) SymACD.a :=
              List.append_inj_left' heq rfl
            subst hu
            exact ⟨n, by simp [parikh_count]⟩
          · have hlast := congrArg List.getLast? heq
            rw [List.getLast?_append_of_ne_nil _ (by simp),
              List.getLast?_append_of_ne_nil _ (by simp)] at hlast
            simp at hlast
        · rintro ⟨n, rfl⟩
          refine ⟨parikh (SymACD.c :: List.replicate (n * n) SymACD.a),
            ⟨_, ⟨[SymACD.d], rfl, Or.inl ⟨n, rfl⟩⟩, rfl⟩, ?_⟩
          simp [parikh_count]
      rw [heq] at hproj
      exact not_isSemilinearSet_squares hproj
  · -- 4. Left quotient: `{c}⁻¹ witnessL' = { a^(n^2) } d`.
    let ℱ : LanguageFamily :=
      singletonFamily witnessL' ⊔ singletonFamily ({[SymACD.c]} : Language SymACD)
    refine ⟨ℱ, ?_, ?_⟩
    · rw [isSemilinearFamily_iff]
      intro α _ L hL
      rcases LanguageFamily.mem_sup.mp hL with h1 | h2
      · rcases mem_singletonFamily_iff.mp h1 with ⟨rfl, rfl⟩; exact isSemilinear_witnessL'
      · rcases mem_singletonFamily_iff.mp h2 with ⟨rfl, rfl⟩; exact isSemilinear_singleton _
    · intro h
      have hq : IsSemilinear (langLQuot {[SymACD.c]} witnessL') :=
        isSemilinearFamily_iff.mp h SymACD _
          ⟨{[SymACD.c]}, LanguageFamily.mem_sup.mpr (Or.inr (mem_singletonFamily_self _)),
            witnessL', LanguageFamily.mem_sup.mpr (Or.inl (mem_singletonFamily_self _)), rfl⟩
      have hproj : IsSemilinearSet ((fun v : SymACD → ℕ => v SymACD.a) ''
          parikhImage (langLQuot {[SymACD.c]} witnessL')) :=
        IsSemilinearSet.image (isSemilinear_iff.mp hq)
          (Pi.evalAddMonoidHom (fun _ : SymACD => ℕ) SymACD.a)
      have heq : (fun v : SymACD → ℕ => v SymACD.a) ''
          parikhImage (langLQuot {[SymACD.c]} witnessL') = { m : ℕ | ∃ n : ℕ, m = n * n } := by
        ext m
        change (∃ v ∈ parikhImage (langLQuot {[SymACD.c]} witnessL'), v SymACD.a = m) ↔
          ∃ n : ℕ, m = n * n
        simp only [mem_parikhImage]
        constructor
        · rintro ⟨_, ⟨v, ⟨u, hu, hmem⟩, rfl⟩, rfl⟩
          have hu' : u = [SymACD.c] := hu
          subst hu'
          rcases hmem with ⟨n, heq⟩ | ⟨k, heq⟩
          · injection heq with _ hv
            subst hv
            exact ⟨n, by simp [parikh_count]⟩
          · simp at heq
        · rintro ⟨n, rfl⟩
          refine ⟨parikh (List.replicate (n * n) SymACD.a ++ [SymACD.d]),
            ⟨_, ⟨[SymACD.c], rfl, Or.inl ⟨n, rfl⟩⟩, rfl⟩, ?_⟩
          simp [parikh_count]
      rw [heq] at hproj
      exact not_isSemilinearSet_squares hproj
  · -- 5. Intersection: `witnessL' ∩ c a* d = c { a^(n^2) } d`.
    let R : Language SymACD :=
      ({[SymACD.c]} : Language SymACD) * ({[SymACD.a]} : Language SymACD)∗ *
        ({[SymACD.d]} : Language SymACD)
    have hR_reg : R.IsRegular :=
      Cslib.Language.IsRegular.mul
        (Cslib.Language.IsRegular.mul (IsRegular.char SymACD.c)
          (IsRegular.kstar (IsRegular.char SymACD.a)))
        (IsRegular.char SymACD.d)
    let ℱ : LanguageFamily := singletonFamily witnessL' ⊔ singletonFamily R
    refine ⟨ℱ, ?_, ?_⟩
    · rw [isSemilinearFamily_iff]
      intro α _ L hL
      rcases LanguageFamily.mem_sup.mp hL with h1 | h2
      · rcases mem_singletonFamily_iff.mp h1 with ⟨rfl, rfl⟩; exact isSemilinear_witnessL'
      · rcases mem_singletonFamily_iff.mp h2 with ⟨rfl, rfl⟩; exact isSemilinear_of_isRegular hR_reg
    · intro h
      have hint : IsSemilinear (witnessL' ⊓ R) :=
        isSemilinearFamily_iff.mp h SymACD _
          ⟨witnessL', LanguageFamily.mem_sup.mpr (Or.inl (mem_singletonFamily_self _)),
            R, LanguageFamily.mem_sup.mpr (Or.inr (mem_singletonFamily_self _)), rfl⟩
      have hproj : IsSemilinearSet ((fun v : SymACD → ℕ => v SymACD.a) ''
          parikhImage (witnessL' ⊓ R)) :=
        IsSemilinearSet.image (isSemilinear_iff.mp hint)
          (Pi.evalAddMonoidHom (fun _ : SymACD => ℕ) SymACD.a)
      have heq : (fun v : SymACD → ℕ => v SymACD.a) ''
          parikhImage (witnessL' ⊓ R) = { m : ℕ | ∃ n : ℕ, m = n * n } := by
        ext m
        change (∃ v ∈ parikhImage (witnessL' ⊓ R), v SymACD.a = m) ↔ ∃ n : ℕ, m = n * n
        simp only [mem_parikhImage]
        constructor
        · rintro ⟨_, ⟨w, ⟨⟨n, rfl⟩ | ⟨k, rfl⟩, hwR⟩, rfl⟩, rfl⟩
          · exact ⟨n, by simp [parikh_count]⟩
          · rcases hwR with ⟨_, ⟨u₁, hu₁, _, _, rfl⟩, _, _, heq⟩
            have hu₁' : u₁ = [SymACD.c] := hu₁
            subst hu₁'
            simp at heq
        · rintro ⟨n, rfl⟩
          refine ⟨parikh (SymACD.c :: List.replicate (n * n) SymACD.a ++ [SymACD.d]),
            ⟨_, ⟨Or.inl ⟨n, rfl⟩, ?_⟩, rfl⟩,
            by simp [parikh_count]⟩
          exact ⟨SymACD.c :: List.replicate (n * n) SymACD.a,
            ⟨[SymACD.c], rfl, List.replicate (n * n) SymACD.a,
              ⟨List.replicate (n * n) [SymACD.a], by simp, fun x hx => by
                rw [List.mem_replicate] at hx; exact hx.2⟩, rfl⟩,
            [SymACD.d], rfl, rfl⟩
      rw [heq] at hproj
      exact not_isSemilinearSet_squares hproj
  · -- 6. Inverse homomorphism: `h(b) = ca, h(e) = a, h(f) = d, h(g) = ac` (`main.tex:774`).
    let h : Language.Hom SymBEFG SymACD := Language.Hom.lift fun
      | .b => [SymACD.c, SymACD.a]
      | .e => [SymACD.a]
      | .f => [SymACD.d]
      | .g => [SymACD.a, SymACD.c]
    refine ⟨singletonFamily witnessL', ?_, ?_⟩
    · rw [isSemilinearFamily_iff]
      intro α _ L hL
      rcases mem_singletonFamily_iff.mp hL with ⟨rfl, rfl⟩
      exact isSemilinear_witnessL'
    · intro hsemi
      have hpre : IsSemilinear (witnessL'.preimage h) :=
        isSemilinearFamily_iff.mp hsemi SymBEFG _
          ⟨SymACD, inferInstance, witnessL', h, mem_singletonFamily_self _, rfl⟩
      have hfilt : IsSemilinearSet (parikhImage (witnessL'.preimage h) ∩
          { v : SymBEFG → ℕ | v SymBEFG.b = 1 }) := by
        refine IsSemilinearSet.inter (isSemilinear_iff.mp hpre) ?_
        have := isSemilinearSet_setOfPred_eq (M := SymBEFG → ℕ) (N := ℕ)
          0 1 (Pi.evalAddMonoidHom (fun _ : SymBEFG => ℕ) SymBEFG.b) (0 : (SymBEFG → ℕ) →+ ℕ)
        simpa using this
      have hproj : IsSemilinearSet ((fun v : SymBEFG → ℕ => v SymBEFG.e) ''
          (parikhImage (witnessL'.preimage h) ∩ { v : SymBEFG → ℕ | v SymBEFG.b = 1 })) :=
        hfilt.image (Pi.evalAddMonoidHom (fun _ : SymBEFG => ℕ) SymBEFG.e)
      have heq : (fun v : SymBEFG → ℕ => v SymBEFG.e) ''
          (parikhImage (witnessL'.preimage h) ∩ { v : SymBEFG → ℕ | v SymBEFG.b = 1 }) =
          { m : ℕ | ∃ n ≥ 1, m = n * n - 1 } := by
        ext m
        change (∃ v, (v ∈ parikhImage (witnessL'.preimage h) ∧ v SymBEFG.b = 1) ∧
          v SymBEFG.e = m) ↔ ∃ n ≥ 1, m = n * n - 1
        simp only [mem_parikhImage, Language.mem_preimage]
        constructor
        · rintro ⟨_, ⟨⟨w, hhw, rfl⟩, hwb⟩, rfl⟩
          have hb_mem : SymBEFG.b ∈ w := by
            have : w.count SymBEFG.b = 1 := by simpa [parikh_count] using hwb
            exact List.count_pos_iff.mp (by omega)
          rcases hhw with ⟨n, heq⟩ | ⟨k, heq⟩
          · have ha_count : parikh (h w) SymACD.a = n * n := by
              rw [heq]; simp [parikh_count]
            have hc_count : parikh (h w) SymACD.c = 1 := by
              rw [heq]; simp [parikh_count, List.count_replicate]
            have hpar_c : parikh (h w) SymACD.c = parikh w SymBEFG.b + parikh w SymBEFG.g := by
              rw [parikh_hom_eq, parikhHom_apply]
              have hall : (Finset.univ : Finset SymBEFG) = {.b, .e, .f, .g} := by decide
              rw [hall]
              simp [h, Language.Hom.lift_eq_flatMap, parikh_count]
            have hpar_a : parikh (h w) SymACD.a =
                parikh w SymBEFG.b + parikh w SymBEFG.e + parikh w SymBEFG.g := by
              rw [parikh_hom_eq, parikhHom_apply]
              have hall : (Finset.univ : Finset SymBEFG) = {.b, .e, .f, .g} := by decide
              rw [hall]
              simp [h, Language.Hom.lift_eq_flatMap, parikh_count, add_assoc]
            have hwg : parikh w SymBEFG.g = 0 := by omega
            have hn1 : n ≥ 1 := by
              by_contra h0; push Not at h0
              have hn0 : n = 0 := by omega
              subst hn0; omega
            exact ⟨n, hn1, by omega⟩
          · rcases List.append_of_mem hb_mem with ⟨w₁, w₂, rfl⟩
            rw [Language.Hom.map_append, Language.Hom.map_cons] at heq
            have hhb : h [SymBEFG.b] = [SymACD.c, SymACD.a] := by
              simp [h, Language.Hom.lift_eq_flatMap]
            rw [hhb] at heq
            have hsub : [SymACD.c, SymACD.a] <:+:
                (SymACD.d :: List.replicate k SymACD.a ++ [SymACD.c]) := by
              rw [← heq]
              exact ⟨h w₁, h w₂, by simp [List.append_assoc]⟩
            rcases hsub with ⟨p, q, hpq⟩
            have hidx : (p ++ [SymACD.c, SymACD.a] ++ q)[p.length]? = some SymACD.c := by
              simp
            rw [hpq] at hidx
            have hp_lt : p.length < k + 1 := by
              have hlen := congrArg List.length hpq
              simp at hlen; omega
            cases hp0 : p.length with
            | zero =>
              simp [hp0] at hidx
            | succ m =>
              have hm : m < k := by omega
              rw [hp0, List.cons_append, List.getElem?_cons_succ,
                List.getElem?_append_left (by simpa using hm),
                List.getElem?_replicate] at hidx
              simp [hm] at hidx
        · rintro ⟨n, hn1, rfl⟩
          let w : List SymBEFG := SymBEFG.b :: List.replicate (n * n - 1) SymBEFG.e ++ [SymBEFG.f]
          refine ⟨parikh w, ⟨⟨w, ?_, rfl⟩, ?_⟩, ?_⟩
          · left
            refine ⟨n, ?_⟩
            have he_rep : ∀ m : ℕ, h (List.replicate m SymBEFG.e) = List.replicate m SymACD.a := by
              intro m; induction m with
              | zero => simp
              | succ m ih =>
                rw [List.replicate_succ, Language.Hom.map_cons h, ih, List.replicate_succ]
                simp [h, Language.Hom.lift_eq_flatMap]
            dsimp only [w]
            rw [List.cons_append, Language.Hom.map_cons h, Language.Hom.map_append, he_rep]
            have hhb : h [SymBEFG.b] = [SymACD.c, SymACD.a] := by
              simp [h, Language.Hom.lift_eq_flatMap]
            have hhf : h [SymBEFG.f] = [SymACD.d] := by
              simp [h, Language.Hom.lift_eq_flatMap]
            rw [hhb, hhf]
            have hpos : 1 ≤ n * n := Nat.mul_le_mul hn1 hn1
            have hrep : SymACD.a :: List.replicate (n * n - 1) SymACD.a =
                List.replicate (n * n) SymACD.a := by
              rw [← List.replicate_succ, Nat.sub_add_cancel hpos]
            simp [← hrep]
          · simp [w, parikh_count, List.count_replicate]
          · simp [w, parikh_count]
      rw [heq] at hproj
      refine not_isSemilinearSet_nat_of_unbounded_gaps ?_ ?_ hproj
      · intro N
        refine ⟨(N + 1) * (N + 1) - 1, ?_, N + 1, by omega, rfl⟩
        have : (N + 1) * (N + 1) = N * N + 2 * N + 1 := by ring
        omega
      · intro p hp
        refine ⟨(p + 1) * (p + 1) - 1, fun m hm ⟨n, hn1, hnm⟩ ⟨k, hk1, hkm⟩ => ?_⟩
        subst hnm
        have h1 : 1 ≤ n * n := Nat.mul_le_mul hn1 hn1
        have h2 : 1 ≤ k * k := Nat.mul_le_mul hk1 hk1
        have h3 : 1 ≤ (p + 1) * (p + 1) := by nlinarith
        have hge_sq : (p + 1) * (p + 1) ≤ n * n := by omega
        have hn_ge : p + 1 ≤ n := by nlinarith
        have hlt_sq : n * n < k * k := by omega
        have hkn : n + 1 ≤ k := by nlinarith
        have hsq : (n + 1) * (n + 1) ≤ k * k := Nat.mul_le_mul hkn hkn
        have hkm' : n * n + p = k * k := by omega
        nlinarith

/-! ### Well-Behaved Semilinear Languages (`main.tex:786-856`) -/

/-- Definition (`main.tex:786`): a language `L` is well-behaved if `T̂(L)` is semilinear. -/
def IsWellBehaved {α : Type} (L : Language α) : Prop :=
  IsSemilinearFamily (trioClosure (singletonFamily L))

/-- The family `LL_WB` of all well-behaved semilinear languages (`main.tex:814`). -/
def wellBehavedFamily : LanguageFamily :=
  ⟨fun _ _ => { L | IsWellBehaved L }⟩

theorem IsWellBehaved.isSemilinear {α : Type} [Finite α] {L : Language α}
    (h : IsWellBehaved L) : IsSemilinear L :=
  isSemilinearFamily_iff.mp h α L
    (LanguageFamily.le_def.mp (le_trioClosure _) α (mem_singletonFamily_self L))

/-- **Section 5 Proposition (`main.tex:793`)**:
1. Every language in a semilinear full trio is well-behaved.
2. Not all semilinear languages are well-behaved. -/
theorem prop_wellBehaved_basic :
    (∀ (ℱ : LanguageFamily), IsSemilinearFamily ℱ → IsFullTrio ℱ →
      ∀ (α : Type) [Finite α] (L : Language α), L ∈ ℱ.mem α → IsWellBehaved L) ∧
    (∃ (α : Type) (_ : Finite α) (L : Language α), IsSemilinear L ∧ ¬ IsWellBehaved L) := by
  constructor
  · intro ℱ hsemi htrio α _ L hL
    have hle : trioClosure (singletonFamily L) ≤ ℱ :=
      trioClosure_le (singletonFamily_le_iff.mpr hL) htrio
    exact isSemilinearFamily_mono hle hsemi
  · refine ⟨SymACD, inferInstance, witnessL', isSemilinear_witnessL', ?_⟩
    intro hwb
    let R : Language SymACD :=
      ({[SymACD.c]} : Language SymACD) * ({[SymACD.a]} : Language SymACD)∗ *
        ({[SymACD.d]} : Language SymACD)
    have hR_reg : R.IsRegular :=
      Cslib.Language.IsRegular.mul
        (Cslib.Language.IsRegular.mul (IsRegular.char SymACD.c)
          (IsRegular.kstar (IsRegular.char SymACD.a)))
        (IsRegular.char SymACD.d)
    have hint : IsSemilinear (witnessL' ⊓ R) :=
      isSemilinearFamily_iff.mp hwb SymACD _ ((isFullTrio_trioClosure _).interReg
        (LanguageFamily.le_def.mp (le_trioClosure _) SymACD (mem_singletonFamily_self witnessL'))
        hR_reg)
    have hproj : IsSemilinearSet ((fun v : SymACD → ℕ => v SymACD.a) ''
        parikhImage (witnessL' ⊓ R)) :=
      IsSemilinearSet.image (isSemilinear_iff.mp hint)
        (Pi.evalAddMonoidHom (fun _ : SymACD => ℕ) SymACD.a)
    have heq : (fun v : SymACD → ℕ => v SymACD.a) ''
        parikhImage (witnessL' ⊓ R) = { m : ℕ | ∃ n : ℕ, m = n * n } := by
      ext m
      change (∃ v ∈ parikhImage (witnessL' ⊓ R), v SymACD.a = m) ↔ ∃ n : ℕ, m = n * n
      simp only [mem_parikhImage]
      constructor
      · rintro ⟨_, ⟨w, ⟨⟨n, rfl⟩ | ⟨k, rfl⟩, hwR⟩, rfl⟩, rfl⟩
        · exact ⟨n, by simp [parikh_count]⟩
        · rcases hwR with ⟨_, ⟨u₁, hu₁, _, _, rfl⟩, _, _, heq⟩
          have hu₁' : u₁ = [SymACD.c] := hu₁
          subst hu₁'
          simp at heq
      · rintro ⟨n, rfl⟩
        refine ⟨parikh (SymACD.c :: List.replicate (n * n) SymACD.a ++ [SymACD.d]),
          ⟨_, ⟨Or.inl ⟨n, rfl⟩, ?_⟩, rfl⟩,
          by simp [parikh_count]⟩
        exact ⟨SymACD.c :: List.replicate (n * n) SymACD.a,
          ⟨[SymACD.c], rfl, List.replicate (n * n) SymACD.a,
            ⟨List.replicate (n * n) [SymACD.a], by simp, fun x hx => by
              rw [List.mem_replicate] at hx; exact hx.2⟩, rfl⟩,
          [SymACD.d], rfl, rfl⟩
    rw [heq] at hproj
    exact not_isSemilinearSet_squares hproj

/-- **Section 5 Proposition (`main.tex:816`)**: `LL_WB` is the largest semilinear full trio. -/
theorem prop_wellBehavedFamily_largest :
    IsSemilinearFamily wellBehavedFamily ∧
    IsFullTrio wellBehavedFamily ∧
    (∀ ℱ : LanguageFamily, IsSemilinearFamily ℱ → IsFullTrio ℱ → ℱ ≤ wellBehavedFamily) := by
  refine ⟨isSemilinearFamily_iff.mpr fun α _ L hL => IsWellBehaved.isSemilinear hL, ?_,
    fun ℱ hs ht => LanguageFamily.le_def.mpr fun α _ L hL =>
      prop_wellBehaved_basic.1 ℱ hs ht α L hL⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [isHomClosed_iff]
    intro α β _ _ L hL h
    have hmem : L.image h ∈ (trioClosure (singletonFamily L)).mem β :=
      isHomClosed_iff.mp (isFullTrio_trioClosure _).hom
        (LanguageFamily.le_def.mp (le_trioClosure _) α (mem_singletonFamily_self L)) h
    exact isSemilinearFamily_mono
      (trioClosure_le (singletonFamily_le_iff.mpr hmem) (isFullTrio_trioClosure _)) hL
  · intro α β _ _ L hL h
    have hmem : L.preimage h ∈ (trioClosure (singletonFamily L)).mem α :=
      (isFullTrio_trioClosure _).invHom
        (LanguageFamily.le_def.mp (le_trioClosure _) β (mem_singletonFamily_self L)) h
    exact isSemilinearFamily_mono
      (trioClosure_le (singletonFamily_le_iff.mpr hmem) (isFullTrio_trioClosure _)) hL
  · intro α _ L R hL hR
    have hmem : L ⊓ R ∈ (trioClosure (singletonFamily L)).mem α :=
      (isFullTrio_trioClosure _).interReg
        (LanguageFamily.le_def.mp (le_trioClosure _) α (mem_singletonFamily_self L)) hR
    exact isSemilinearFamily_mono
      (trioClosure_le (singletonFamily_le_iff.mpr hmem) (isFullTrio_trioClosure _)) hL

/-! ### Bounded Languages in `LL_WB` (`main.tex:832-838`) -/

/-- Concatenation `w₀^{e 0} ++ w₁^{e 1} ++ ... ++ w_{k-1}^{e (k-1)}` of powers of words. -/
def boundedWord {α : Type*} {k : ℕ} (ws : Fin k → List α) (e : Fin k → ℕ) : List α :=
  (List.finRange k).flatMap fun i => (List.replicate (e i) (ws i)).flatten

/-- A language `L` is bounded by words `ws : Fin k → List α` if `L ⊆ w₁* ⋯ w_k*`. -/
def IsBoundedBy {α : Type*} {k : ℕ} (ws : Fin k → List α) (L : Language α) : Prop :=
  ∀ u ∈ L, ∃ e : Fin k → ℕ, u = boundedWord ws e

/-- A bounded language `L ⊆ w₁* ⋯ w_k*` is bounded Ginsburg semilinear if
`{ (i₁, ..., i_k) | w₁^{i₁} ⋯ w_k^{i_k} ∈ L }` is a semilinear set (`main.tex:832-834`). -/
def IsBoundedGinsburgSemilinear {α : Type*} {k : ℕ} (ws : Fin k → List α) (L : Language α) :
    Prop :=
  IsBoundedBy ws L ∧ IsSemilinearSet { e : Fin k → ℕ | boundedWord ws e ∈ L }

/-- **Section 5 Proposition (`main.tex:836`)**: All bounded languages in `LL_WB` are bounded
Ginsburg semilinear languages. -/
theorem prop_bounded_wellBehaved_ginsburg {α : Type} [Finite α] {k : ℕ}
    (ws : Fin k → List α) {L : Language α}
    (hL : L ∈ wellBehavedFamily.mem α) (hb : IsBoundedBy ws L) :
    IsBoundedGinsburgSemilinear ws L := by
  let h : Language.Hom (Fin k) α := Language.Hom.lift ws
  let na : NA.FinAcc (Fin (k + 1)) (Fin k) :=
    { Tr := fun q i q' => q.1 ≤ i.1 ∧ q'.1 = i.1
      start := {0}
      accept := Set.univ }
  let R : Language (Fin k) := Acceptor.language na
  have hR_reg : R.IsRegular := IsRegular.iff_nfa.mpr ⟨Fin (k + 1), inferInstance, na, rfl⟩
  have hL'_semi : IsSemilinear (L.preimage h ⊓ R) :=
    (prop_wellBehavedFamily_largest.2.1.interReg
      (prop_wellBehavedFamily_largest.2.1.invHom hL h) hR_reg).isSemilinear
  have hsorted_word : ∀ e : Fin k → ℕ,
      let w := (List.finRange k).flatMap fun i => List.replicate (e i) i
      h w = boundedWord ws e ∧ parikh w = e ∧ w ∈ R := by
    intro e
    let w := (List.finRange k).flatMap fun i => List.replicate (e i) i
    have hhw : h w = boundedWord ws e := by
      have aux : ∀ l : List (Fin k),
          h (l.flatMap fun i => List.replicate (e i) i) =
            l.flatMap fun i => (List.replicate (e i) (ws i)).flatten := by
        intro l
        induction l with
        | nil => simp
        | cons i l ih =>
          rw [List.flatMap_cons, List.flatMap_cons, Language.Hom.map_append, ih]
          congr 1
          induction e i with
          | zero => simp
          | succ m ihm =>
            rw [List.replicate_succ, Language.Hom.map_cons h i, ihm, List.replicate_succ,
              List.flatten_cons]
            simp [h, Language.Hom.lift_eq_flatMap]
      exact aux (List.finRange k)
    have hpw : parikh w = e := by
      have aux : ∀ (l : List (Fin k)), l.Nodup →
          parikh (l.flatMap fun i => List.replicate (e i) i) =
            fun j => if j ∈ l then e j else 0 := by
        intro l hl
        induction l with
        | nil => ext j; simp
        | cons i l ih =>
          rw [List.nodup_cons] at hl
          rw [List.flatMap_cons, parikh_append, parikh_replicate, ih hl.2]
          ext j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, List.mem_cons]
          by_cases hji : j = i
          · subst hji; simp [hl.1]
          · simp [hji, parikh_singleton_ne hji]
      rw [aux (List.finRange k) (List.nodup_finRange k)]
      ext j; simp
    have hwR : w ∈ R := by
      have hmtr : ∀ (l : List (Fin k)) (q : Fin (k + 1)),
          l.Pairwise (· < ·) → (∀ i ∈ l, q.1 ≤ i.1) →
          ∃ q' : Fin (k + 1), na.MTr q (l.flatMap fun i => List.replicate (e i) i) q' := by
        intro l
        induction l with
        | nil => intro q _ _; exact ⟨q, (LTS.MTr.nil_iff _ _ _).mpr rfl⟩
        | cons i l ih =>
          intro q hpw_l hle_l
          rw [List.pairwise_cons] at hpw_l
          have hrep : ∀ (m : ℕ) (q₀ : Fin (k + 1)), q₀.1 ≤ i.1 →
              na.MTr q₀ (List.replicate m i)
                (if m = 0 then q₀ else ⟨i.1, Nat.lt_succ_of_lt i.2⟩) := by
            intro m
            induction m with
            | zero => intro q₀ _; exact (LTS.MTr.nil_iff _ _ _).mpr rfl
            | succ m ihm =>
              intro q₀ hq₀
              rw [List.replicate_succ]
              have hstep : na.Tr q₀ i ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := ⟨hq₀, rfl⟩
              have htail := ihm ⟨i.1, Nat.lt_succ_of_lt i.2⟩ le_rfl
              cases m with
              | zero => simpa using LTS.MTr.cons_iff.mpr ⟨_, hstep, htail⟩
              | succ m' => simpa using LTS.MTr.cons_iff.mpr ⟨_, hstep, htail⟩
          let q₁ : Fin (k + 1) := if e i = 0 then q else ⟨i.1, Nat.lt_succ_of_lt i.2⟩
          have hq₁_le : ∀ j ∈ l, q₁.1 ≤ j.1 := by
            intro j hj
            simp only [q₁]
            split_ifs
            · exact hle_l j (List.mem_cons_of_mem _ hj)
            · exact le_of_lt (hpw_l.1 j hj)
          obtain ⟨q₂, hq₂⟩ := ih q₁ hpw_l.2 hq₁_le
          refine ⟨q₂, LTS.MTr.comp na.toLTS (hrep (e i) q (hle_l i List.mem_cons_self)) hq₂⟩
      obtain ⟨q', hq'⟩ :=
        hmtr (List.finRange k) 0 (List.pairwise_lt_finRange k) (fun _ _ => Nat.zero_le _)
      exact ⟨0, rfl, q', trivial, hq'⟩
    exact ⟨hhw, hpw, hwR⟩
  have hR_eq : ∀ w ∈ R, w = (List.finRange k).flatMap fun i => List.replicate (parikh w i) i := by
    intro w hw
    rcases hw with ⟨q₀, hq₀, qf, _, hm⟩
    have hchain : ∀ (u : List (Fin k)) (q₁ q₂ : Fin (k + 1)),
        na.MTr q₁ u q₂ → u.Pairwise (· ≤ ·) ∧ ∀ i ∈ u, q₁.1 ≤ i.1 := by
      intro u
      induction u with
      | nil => intro _ _ _; exact ⟨List.Pairwise.nil, by simp⟩
      | cons a u ih =>
        intro q₁ q₂ hm'
        rcases LTS.MTr.cons_iff.mp hm' with ⟨q_m, htr, hm''⟩
        obtain ⟨hpw, hall⟩ := ih q_m q₂ hm''
        refine ⟨List.pairwise_cons.mpr ⟨fun b hb => ?_, hpw⟩, fun b hb => ?_⟩
        · have h1 := hall b hb
          rw [htr.2] at h1; exact h1
        · rcases List.mem_cons.mp hb with rfl | hb
          · exact htr.1
          · exact le_trans htr.1 (htr.2 ▸ hall b hb)
    have hsorted : w.Pairwise (· ≤ ·) := (hchain w q₀ qf hm).1
    have haux : ∀ (l : List (Fin k)) (u : List (Fin k)),
        l.Pairwise (· < ·) → u.Pairwise (· ≤ ·) → (∀ a ∈ u, a ∈ l) →
        u = l.flatMap fun i => List.replicate (parikh u i) i := by
      intro l
      induction l with
      | nil =>
        intro u _ _ hu
        cases u with
        | nil => rfl
        | cons a u => exact False.elim (List.not_mem_nil (hu a List.mem_cons_self))
      | cons i l ih =>
        intro u hl hu hsub
        rw [List.pairwise_cons] at hl
        have hpeel : ∀ (v : List (Fin k)), v.Pairwise (· ≤ ·) →
            (∀ a ∈ v, a = i ∨ a ∈ l) →
            v = List.replicate (parikh v i) i ++ v.filter (· ≠ i) ∧
            ∀ a ∈ v.filter (· ≠ i), a ∈ l := by
          intro v
          induction v with
          | nil => intro _ _; simp
          | cons a v ihv =>
            intro hv hvsub
            rw [List.pairwise_cons] at hv
            rcases hvsub a List.mem_cons_self with rfl | hal
            · obtain ⟨heqv, hfv⟩ := ihv hv.2 (fun b hb => hvsub b (List.mem_cons_of_mem _ hb))
              refine ⟨?_, ?_⟩
              · have hpi : parikh (a :: v) a = parikh v a + 1 := by
                  rw [parikh_cons, Pi.add_apply, parikh_singleton_self, Nat.add_comm]
                rw [hpi, List.replicate_succ]
                simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
                  Bool.false_eq_true, ↓reduceIte, List.cons_append]
                exact congrArg (a :: ·) heqv
              · simpa [List.filter_cons] using hfv
            · have hia : i < a := hl.1 a hal
              have hno : ∀ b ∈ a :: v, b ≠ i := by
                intro b hb
                rcases List.mem_cons.mp hb with rfl | hb
                · exact ne_of_gt hia
                · exact ne_of_gt (lt_of_lt_of_le hia (hv.1 b hb))
              have hpi0 : parikh (a :: v) i = 0 := by
                rw [parikh_count, List.count_eq_zero]
                intro hmem; exact hno i hmem rfl
              have hfilt : (a :: v).filter (· ≠ i) = a :: v :=
                List.filter_eq_self.mpr fun b hb => decide_eq_true (hno b hb)
              refine ⟨by rw [hpi0, List.replicate_zero, List.nil_append, hfilt], fun b hb => ?_⟩
              rw [hfilt] at hb
              rcases hvsub b hb with rfl | hbl
              · exact absurd rfl (hno b hb)
              · exact hbl
        obtain ⟨hsplit_u, hrest_mem⟩ := hpeel u hu fun a ha => List.mem_cons.mp (hsub a ha)
        have hrest_pw : (u.filter (· ≠ i)).Pairwise (· ≤ ·) := hu.filter _
        have hih := ih (u.filter (· ≠ i)) hl.2 hrest_pw hrest_mem
        rw [List.flatMap_cons]
        conv_lhs => rw [hsplit_u]
        congr 1
        rw [hih]
        refine List.flatMap_congr fun j hj => ?_
        have hji : j ≠ i := ne_of_gt (hl.1 j hj)
        have hcnt : parikh (u.filter (· ≠ i)) j = parikh u j := by
          rw [parikh_count, parikh_count, List.count_filter]
          simp [hji]
        rw [hcnt]
    exact haux (List.finRange k) w (List.pairwise_lt_finRange k) hsorted
      (fun a _ => List.mem_finRange a)
  have hpar_eq : parikhImage (L.preimage h ⊓ R) = { e : Fin k → ℕ | boundedWord ws e ∈ L } := by
    ext e
    change e ∈ parikhImage (L.preimage h ⊓ R) ↔ boundedWord ws e ∈ L
    simp only [mem_parikhImage, Language.mem_inf, Language.mem_preimage]
    constructor
    · rintro ⟨w, ⟨hwL, hwR⟩, rfl⟩
      have hw_eq := hR_eq w hwR
      have := (hsorted_word (parikh w)).1
      rw [← hw_eq] at this
      rwa [← this]
    · intro he
      obtain ⟨hhw, hpw, hwR⟩ := hsorted_word e
      exact ⟨(List.finRange k).flatMap fun i => List.replicate (e i) i, ⟨hhw.symm ▸ he, hwR⟩, hpw⟩
  refine ⟨hb, ?_⟩
  rw [← hpar_eq]
  exact isSemilinear_iff.mp hL'_semi

/-! ### Weak-Coding Characterization of Well-Behaved Languages (`main.tex:846`) -/

/-- **Section 5 Proposition (`main.tex:846`)**: `L` is well-behaved if and only if
`h⁻¹(L) ∩ R` is semilinear for every weak coding `h` and regular language `R`. -/
theorem prop_wellBehaved_iff_weakCoding_inter_reg {α : Type} [Finite α] (L : Language α) :
    IsWellBehaved L ↔
      ∀ (β : Type) [Finite β] (h : Language.Hom β α) (R : Language β),
        IsWeakCoding h → R.IsRegular → IsSemilinear (L.preimage h ⊓ R) := by
  constructor
  · intro hwb β _ h R _ hR
    have hmem : L.preimage h ⊓ R ∈ (trioClosure (singletonFamily L)).mem β :=
      (isFullTrio_trioClosure _).interReg
        ((isFullTrio_trioClosure _).invHom
          (LanguageFamily.le_def.mp (le_trioClosure _) α (mem_singletonFamily_self L)) h) hR
    exact isSemilinearFamily_iff.mp hwb β _ hmem
  · intro hall
    rw [IsWellBehaved, isSemilinearFamily_iff]
    intro γ _ M hM
    rw [trioClosure_eq_nivatFamily, mem_nivatFamily_iff] at hM
    rcases hM with ⟨α', β, _, _, L₀, R, g₁, g₂, hL₀, hR, hg₁, _, rfl⟩
    rcases mem_singletonFamily_iff.mp hL₀ with ⟨rfl, rfl⟩
    exact (hall β g₁ R hg₁ hR).image_hom g₂

end Papers.arxiv_2212_01301
