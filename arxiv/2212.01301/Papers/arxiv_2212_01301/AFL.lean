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

public import Papers.arxiv_2212_01301.Semilinear

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Abstract Families of Languages, Full Trios, Full AFLs, and Lemma 2

This module formalizes AFL theory (Section 2) and Lemma 2 (Section 3, via Nivat's weak-coding trio
characterization and Ginsburg's regular substitution characterization of `F̂(L)`) from Ibarra and
McQuillan, "Semilinearity of Families of Languages" (`arXiv:2212.01301`).

## Main definitions

- `LanguageFamily`: families of languages over arbitrary finite alphabets (`Type`), equipped with
  a `CompleteLattice` structure.
- `IsSemilinearFamily`, `IsHomClosed`, `IsFullTrio`, `IsFullAFL`.
- `homClosure` (`Ĥ`), `trioClosure` (`T̂`), `aflClosure` (`F̂`), `interFamily` (`∧`),
  `singletonFamily`, `regFamily`, `semilinearFamily`.
- `wordLQuot`, `wordRQuot`, `nivatFamily`, `regSubstFamily`.

## Main results

- `trioClosure_eq_nivatFamily`: Nivat's theorem / Ginsburg Theorem 3.2.3 characterizing `T̂(ℱ)`
  via weak codings and regular intersections.
- `aflClosure_le_regSubstFamily`: Ginsburg (1975) Cor. 2, §3.4 bounding `F̂(ℱ)` by regular
  substitutions of `ℱ ⊔ Reg`.
- `lemma2_aflClosure_semilinear`: Lemma 2 (`main.tex:425`) — if `ℱ` is a semilinear full trio,
  then `F̂(ℱ)` is semilinear.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata

/-! ### Language Families, Full Trios, and Full AFLs -/

/-- A family of languages assigns to every finite alphabet `α : Type` a set of languages
over `α`. -/
@[ext]
structure LanguageFamily where
  /-- The set of languages over finite alphabet `α` belonging to the family. -/
  mem : ∀ (α : Type) [Finite α], Set (Language α)

instance : CompleteLattice LanguageFamily where
  le ℱ 𝒢 := ∀ (α : Type) [Finite α], ℱ.mem α ⊆ 𝒢.mem α
  le_refl _ _ _ := Set.Subset.rfl
  le_trans _ _ _ h₁₂ h₂₃ α _ := (h₁₂ α).trans (h₂₃ α)
  le_antisymm _ _ h₁₂ h₂₁ := LanguageFamily.ext <| by
    funext α; funext _; exact Set.Subset.antisymm (h₁₂ α) (h₂₁ α)
  sup ℱ 𝒢 := ⟨fun α _ => ℱ.mem α ∪ 𝒢.mem α⟩
  le_sup_left _ _ _ _ := Set.subset_union_left
  le_sup_right _ _ _ _ := Set.subset_union_right
  sup_le _ _ _ h₁ h₂ α _ := Set.union_subset (h₁ α) (h₂ α)
  inf ℱ 𝒢 := ⟨fun α _ => ℱ.mem α ∩ 𝒢.mem α⟩
  inf_le_left _ _ _ _ := Set.inter_subset_left
  inf_le_right _ _ _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ α _ := Set.subset_inter (h₁ α) (h₂ α)
  top := ⟨fun _ _ => Set.univ⟩
  le_top _ _ _ := Set.subset_univ _
  bot := ⟨fun _ _ => ∅⟩
  bot_le _ _ _ := Set.empty_subset _
  sSup S := ⟨fun α _ => ⋃ 𝒢 ∈ S, 𝒢.mem α⟩
  isLUB_sSup S :=
    ⟨fun 𝒢 h𝒢 α _ => Set.subset_biUnion_of_mem (u := fun ℋ : LanguageFamily => ℋ.mem α) h𝒢,
     fun _ h α _ => Set.iUnion₂_subset fun 𝒢 h𝒢 => h h𝒢 α⟩
  sInf S := ⟨fun α _ => ⋂ 𝒢 ∈ S, 𝒢.mem α⟩
  isGLB_sInf S :=
    ⟨fun 𝒢 h𝒢 α _ => Set.biInter_subset_of_mem (t := fun ℋ : LanguageFamily => ℋ.mem α) h𝒢,
     fun _ h α _ => Set.subset_iInter₂ fun 𝒢 h𝒢 => h h𝒢 α⟩

theorem LanguageFamily.le_def {ℱ 𝒢 : LanguageFamily} :
    ℱ ≤ 𝒢 ↔ ∀ (α : Type) [Finite α], ℱ.mem α ⊆ 𝒢.mem α :=
  Iff.rfl

theorem LanguageFamily.mem_sup {ℱ 𝒢 : LanguageFamily} {α : Type} [Finite α] {L : Language α} :
    L ∈ (ℱ ⊔ 𝒢).mem α ↔ L ∈ ℱ.mem α ∨ L ∈ 𝒢.mem α :=
  Iff.rfl

theorem LanguageFamily.mem_sInf {S : Set LanguageFamily} {α : Type} [Finite α] {L : Language α} :
    L ∈ (sInf S).mem α ↔ ∀ 𝒢 ∈ S, L ∈ 𝒢.mem α :=
  Set.mem_iInter₂

/-- A family of languages is semilinear if every language in it is semilinear. -/
def IsSemilinearFamily (ℱ : LanguageFamily) : Prop :=
  ∀ (α : Type) [Finite α] (L : Language α), L ∈ ℱ.mem α → IsSemilinear L

/-- Closure of a language family under arbitrary language homomorphisms. -/
def IsHomClosed (ℱ : LanguageFamily) : Prop :=
  ∀ {α β : Type} [Finite α] [Finite β] {L : Language α},
    L ∈ ℱ.mem α → ∀ h : Language.Hom α β, L.image h ∈ ℱ.mem β

theorem isSemilinearFamily_iff {ℱ : LanguageFamily} :
    IsSemilinearFamily ℱ ↔ ∀ (α : Type) [Finite α] (L : Language α), L ∈ ℱ.mem α → IsSemilinear L :=
  Iff.rfl

theorem isHomClosed_iff {ℱ : LanguageFamily} :
    IsHomClosed ℱ ↔ ∀ {α β : Type} [Finite α] [Finite β] {L : Language α},
      L ∈ ℱ.mem α → ∀ h : Language.Hom α β, L.image h ∈ ℱ.mem β :=
  Iff.rfl

/-- A full trio is a family of languages closed under homomorphism, inverse homomorphism, and
intersection with regular languages (Section 2, `main.tex:318`). -/
structure IsFullTrio (ℱ : LanguageFamily) : Prop where
  /-- Closure under arbitrary language homomorphisms. -/
  hom : IsHomClosed ℱ
  /-- Closure under inverse language homomorphisms. -/
  invHom : ∀ {α β : Type} [Finite α] [Finite β] {L : Language β},
    L ∈ ℱ.mem β → ∀ h : Language.Hom α β, L.preimage h ∈ ℱ.mem α
  /-- Closure under intersection with regular languages. -/
  interReg : ∀ {α : Type} [Finite α] {L R : Language α},
    L ∈ ℱ.mem α → R.IsRegular → L ⊓ R ∈ ℱ.mem α

/-- A full AFL is a full trio closed under union, concatenation, and Kleene star
(Section 2, `main.tex:319`). -/
structure IsFullAFL (ℱ : LanguageFamily) : Prop extends IsFullTrio ℱ where
  /-- Closure under finite union. -/
  union : ∀ {α : Type} [Finite α] {L₁ L₂ : Language α},
    L₁ ∈ ℱ.mem α → L₂ ∈ ℱ.mem α → L₁ + L₂ ∈ ℱ.mem α
  /-- Closure under concatenation. -/
  concat : ∀ {α : Type} [Finite α] {L₁ L₂ : Language α},
    L₁ ∈ ℱ.mem α → L₂ ∈ ℱ.mem α → L₁ * L₂ ∈ ℱ.mem α
  /-- Closure under Kleene star. -/
  kstar : ∀ {α : Type} [Finite α] {L : Language α},
    L ∈ ℱ.mem α → L∗ ∈ ℱ.mem α

/-- The family of regular languages. -/
def regFamily : LanguageFamily := ⟨fun _ _ => { L | L.IsRegular }⟩

theorem mem_regFamily_iff {α : Type} [Finite α] {L : Language α} :
    L ∈ regFamily.mem α ↔ L.IsRegular := Iff.rfl

/-- The family of all semilinear languages. -/
def semilinearFamily : LanguageFamily := ⟨fun _ _ => { L | IsSemilinear L }⟩

theorem mem_semilinearFamily_iff {α : Type} [Finite α] {L : Language α} :
    L ∈ semilinearFamily.mem α ↔ IsSemilinear L := Iff.rfl

/-- The singleton family containing a single language `L₀ : Language α₀`. -/
def singletonFamily {α₀ : Type} (L₀ : Language α₀) : LanguageFamily :=
  ⟨fun α _ => { L | ∃ h : α₀ = α, h ▸ L₀ = L }⟩

theorem mem_singletonFamily_iff {α₀ α : Type} [Finite α] {L₀ : Language α₀}
    {L : Language α} : L ∈ (singletonFamily L₀).mem α ↔ ∃ h : α₀ = α, h ▸ L₀ = L := Iff.rfl

theorem mem_singletonFamily_self {α₀ : Type} [Finite α₀] (L₀ : Language α₀) :
    L₀ ∈ (singletonFamily L₀).mem α₀ :=
  ⟨rfl, rfl⟩

theorem singletonFamily_le_iff {α₀ : Type} [Finite α₀] {L₀ : Language α₀} {𝒢 : LanguageFamily} :
    singletonFamily L₀ ≤ 𝒢 ↔ L₀ ∈ 𝒢.mem α₀ := by
  constructor
  · intro h; exact h α₀ (mem_singletonFamily_self L₀)
  · rintro hL₀ α _ L ⟨rfl, rfl⟩; exact hL₀

/-- Pairwise intersection of two language families `ℱ₁ ∧ ℱ₂` (`main.tex:326`). -/
def interFamily (ℱ₁ ℱ₂ : LanguageFamily) : LanguageFamily :=
  ⟨fun α _ => { L | ∃ L₁ ∈ ℱ₁.mem α, ∃ L₂ ∈ ℱ₂.mem α, L = L₁ ⊓ L₂ }⟩

theorem mem_interFamily_iff {ℱ₁ ℱ₂ : LanguageFamily} {α : Type} [Finite α] {L : Language α} :
    L ∈ (interFamily ℱ₁ ℱ₂).mem α ↔ ∃ L₁ ∈ ℱ₁.mem α, ∃ L₂ ∈ ℱ₂.mem α, L = L₁ ⊓ L₂ := Iff.rfl

/-- The smallest family containing `ℱ` closed under arbitrary homomorphism (`Ĥ(ℱ)`). -/
def homClosure (ℱ : LanguageFamily) : LanguageFamily :=
  sInf { 𝒢 : LanguageFamily | ℱ ≤ 𝒢 ∧ IsHomClosed 𝒢 }

/-- The smallest full trio containing `ℱ` (`T̂(ℱ)`). -/
def trioClosure (ℱ : LanguageFamily) : LanguageFamily :=
  sInf { 𝒢 : LanguageFamily | ℱ ≤ 𝒢 ∧ IsFullTrio 𝒢 }

/-- The smallest full AFL containing `ℱ` (`F̂(ℱ)`). -/
def aflClosure (ℱ : LanguageFamily) : LanguageFamily :=
  sInf { 𝒢 : LanguageFamily | ℱ ≤ 𝒢 ∧ IsFullAFL 𝒢 }

/-! ### Basic Closure Lattice Properties -/

theorem le_homClosure (ℱ : LanguageFamily) : ℱ ≤ homClosure ℱ :=
  le_sInf fun _ h => h.1

theorem isHomClosed_homClosure (ℱ : LanguageFamily) : IsHomClosed (homClosure ℱ) := by
  intro α β _ _ L hL h
  rw [homClosure, LanguageFamily.mem_sInf] at hL ⊢
  intro 𝒢 h𝒢
  exact h𝒢.2 (hL 𝒢 h𝒢) h

theorem homClosure_le {ℱ 𝒢 : LanguageFamily} (hsub : ℱ ≤ 𝒢) (hclo : IsHomClosed 𝒢) :
    homClosure ℱ ≤ 𝒢 :=
  sInf_le ⟨hsub, hclo⟩

theorem mem_homClosure_iff {ℱ : LanguageFamily} {β : Type} [Finite β] {L : Language β} :
    L ∈ (homClosure ℱ).mem β ↔
      ∃ (α : Type) (_ : Finite α) (L₀ : Language α) (h : Language.Hom α β),
        L₀ ∈ ℱ.mem α ∧ L = L₀.image h := by
  let ℋ : LanguageFamily := ⟨fun γ _ =>
    { M | ∃ (α : Type) (_ : Finite α) (L₀ : Language α) (h : Language.Hom α γ),
      L₀ ∈ ℱ.mem α ∧ M = L₀.image h }⟩
  have hle : ℱ ≤ ℋ := by
    intro α _ M hM
    refine ⟨α, ‹Finite α›, M, Language.Hom.lift (fun a => [a]), hM, ?_⟩
    ext w
    simp [Language.mem_image, Language.Hom.lift_eq_flatMap]
  have hclo : IsHomClosed ℋ := by
    rintro γ δ _ _ M ⟨α, hα, L₀, h₁, hL₀, rfl⟩ h₂
    let h₁₂ : Language.Hom α δ :=
      { toFun := fun w => h₂ (h₁ w)
        map_nil' := by simp
        map_append' := fun u v => by simp }
    refine ⟨α, hα, L₀, h₁₂, hL₀, ?_⟩
    ext w
    simp only [Language.mem_image, h₁₂, DFunLike.coe]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨h₁ u, ⟨u, hu, rfl⟩, rfl⟩
  constructor
  · intro hL; exact homClosure_le hle hclo β hL
  · rintro ⟨α, _, L₀, h, hL₀, rfl⟩
    exact isHomClosed_homClosure ℱ (le_homClosure ℱ α hL₀) h

theorem le_trioClosure (ℱ : LanguageFamily) : ℱ ≤ trioClosure ℱ :=
  le_sInf fun _ h => h.1

theorem isFullTrio_trioClosure (ℱ : LanguageFamily) : IsFullTrio (trioClosure ℱ) where
  hom := by
    intro α β _ _ L hL h
    rw [trioClosure, LanguageFamily.mem_sInf] at hL ⊢
    intro 𝒢 h𝒢
    exact h𝒢.2.hom (hL 𝒢 h𝒢) h
  invHom := by
    intro α β _ _ L hL h
    rw [trioClosure, LanguageFamily.mem_sInf] at hL ⊢
    intro 𝒢 h𝒢
    exact h𝒢.2.invHom (hL 𝒢 h𝒢) h
  interReg := by
    intro α _ L R hL hR
    rw [trioClosure, LanguageFamily.mem_sInf] at hL ⊢
    intro 𝒢 h𝒢
    exact h𝒢.2.interReg (hL 𝒢 h𝒢) hR

theorem trioClosure_le {ℱ 𝒢 : LanguageFamily} (hsub : ℱ ≤ 𝒢) (hclo : IsFullTrio 𝒢) :
    trioClosure ℱ ≤ 𝒢 :=
  sInf_le ⟨hsub, hclo⟩

theorem trioClosure_mono {ℱ₁ ℱ₂ : LanguageFamily} (h : ℱ₁ ≤ ℱ₂) :
    trioClosure ℱ₁ ≤ trioClosure ℱ₂ :=
  trioClosure_le (h.trans (le_trioClosure ℱ₂)) (isFullTrio_trioClosure ℱ₂)

theorem homClosure_le_trioClosure (ℱ : LanguageFamily) : homClosure ℱ ≤ trioClosure ℱ :=
  homClosure_le (le_trioClosure ℱ) (isFullTrio_trioClosure ℱ).hom

theorem le_aflClosure (ℱ : LanguageFamily) : ℱ ≤ aflClosure ℱ :=
  le_sInf fun _ h => h.1

theorem isFullAFL_aflClosure (ℱ : LanguageFamily) : IsFullAFL (aflClosure ℱ) where
  hom := by
    intro α β _ _ L hL h
    rw [aflClosure, LanguageFamily.mem_sInf] at hL ⊢
    intro 𝒢 h𝒢; exact h𝒢.2.hom (hL 𝒢 h𝒢) h
  invHom := by
    intro α β _ _ L hL h
    rw [aflClosure, LanguageFamily.mem_sInf] at hL ⊢
    intro 𝒢 h𝒢; exact h𝒢.2.invHom (hL 𝒢 h𝒢) h
  interReg := by
    intro α _ L R hL hR
    rw [aflClosure, LanguageFamily.mem_sInf] at hL ⊢
    intro 𝒢 h𝒢; exact h𝒢.2.interReg (hL 𝒢 h𝒢) hR
  union := by
    intro α _ L₁ L₂ hL₁ hL₂
    rw [aflClosure, LanguageFamily.mem_sInf] at hL₁ hL₂ ⊢
    intro 𝒢 h𝒢; exact h𝒢.2.union (hL₁ 𝒢 h𝒢) (hL₂ 𝒢 h𝒢)
  concat := by
    intro α _ L₁ L₂ hL₁ hL₂
    rw [aflClosure, LanguageFamily.mem_sInf] at hL₁ hL₂ ⊢
    intro 𝒢 h𝒢; exact h𝒢.2.concat (hL₁ 𝒢 h𝒢) (hL₂ 𝒢 h𝒢)
  kstar := by
    intro α _ L hL
    rw [aflClosure, LanguageFamily.mem_sInf] at hL ⊢
    intro 𝒢 h𝒢; exact h𝒢.2.kstar (hL 𝒢 h𝒢)

theorem aflClosure_le {ℱ 𝒢 : LanguageFamily} (hsub : ℱ ≤ 𝒢) (hclo : IsFullAFL 𝒢) :
    aflClosure ℱ ≤ 𝒢 :=
  sInf_le ⟨hsub, hclo⟩

theorem aflClosure_mono {ℱ₁ ℱ₂ : LanguageFamily} (h : ℱ₁ ≤ ℱ₂) :
    aflClosure ℱ₁ ≤ aflClosure ℱ₂ :=
  aflClosure_le (h.trans (le_aflClosure ℱ₂)) (isFullAFL_aflClosure ℱ₂)

theorem trioClosure_le_aflClosure (ℱ : LanguageFamily) : trioClosure ℱ ≤ aflClosure ℱ :=
  trioClosure_le (le_aflClosure ℱ) (isFullAFL_aflClosure ℱ).toIsFullTrio

theorem isSemilinearFamily_iff_le {ℱ : LanguageFamily} :
    IsSemilinearFamily ℱ ↔ ℱ ≤ semilinearFamily :=
  Iff.rfl

theorem isSemilinearFamily_mono {ℱ₁ ℱ₂ : LanguageFamily} (h : ℱ₁ ≤ ℱ₂)
    (h₂ : IsSemilinearFamily ℱ₂) : IsSemilinearFamily ℱ₁ :=
  fun α _ L hL => h₂ α L (h α hL)

theorem isFullAFL_regFamily : IsFullAFL regFamily where
  hom := fun hL h => isRegular_image_hom hL h
  invHom := fun hL h => IsRegular.preimage h hL
  interReg := fun hL hR => IsRegular.inf hL hR
  union := fun h₁ h₂ => IsRegular.add h₁ h₂
  concat := fun h₁ h₂ => Cslib.Language.IsRegular.mul h₁ h₂
  kstar := fun h => IsRegular.kstar h

theorem isSemilinearFamily_regFamily : IsSemilinearFamily regFamily :=
  fun _ _ _ hL => isSemilinear_of_isRegular hL

/-! ### Left and Right Word Quotients Inside Any Full Trio -/

/-- Left quotient of a language by a single word `p`: `p⁻¹ L = { w | p ++ w ∈ L }`. -/
def wordLQuot {α : Type*} (p : List α) (L : Language α) : Language α :=
  { w | p ++ w ∈ L }

theorem mem_wordLQuot_iff {α : Type*} {p w : List α} {L : Language α} :
    w ∈ wordLQuot p L ↔ p ++ w ∈ L := Iff.rfl

/-- Right quotient of a language by a single word `s`: `L s⁻¹ = { w | w ++ s ∈ L }`. -/
def wordRQuot {α : Type*} (L : Language α) (s : List α) : Language α :=
  { w | w ++ s ∈ L }

theorem mem_wordRQuot_iff {α : Type*} {s w : List α} {L : Language α} :
    w ∈ wordRQuot L s ↔ w ++ s ∈ L := Iff.rfl

private theorem reduceOption_map_some {α : Type*} (v : List α) :
    (v.map some).reduceOption = v := by
  induction v <;> simp [*]

private theorem flatten_ofFn_head {α : Type*} {n : ℕ} (f : Fin n → List α) (hn : 0 < n)
    (htail : ∀ k : Fin n, k.1 ≠ 0 → f k = []) :
    (List.ofFn f).flatten = f ⟨0, hn⟩ := by
  cases n with
  | zero => omega
  | succ m =>
    rw [List.ofFn_succ, List.flatten_cons]
    have hnil : (List.ofFn fun k : Fin m => f k.succ).flatten = [] := by
      rw [List.flatten_eq_nil_iff]
      intro l hl
      rcases List.mem_ofFn.mp hl with ⟨k, rfl⟩
      exact htail k.succ (Nat.succ_ne_zero _)
    rw [hnil, List.append_nil]; rfl

private theorem flatten_ofFn_singleton {α : Type*} (w : List α) :
    (List.ofFn fun j : Fin w.length => [w[j]]).flatten = w := by
  induction w with
  | nil => simp
  | cons c w ih => simpa [List.ofFn_succ] using ih

private theorem isRegular_allSome (α : Type) :
    Language.IsRegular ({ w : List (Option α) | ∀ x ∈ w, x.isSome = true } :
      Language (Option α)) := by
  let na : NA.FinAcc Unit (Option α) :=
    { Tr := fun _ x _ => x.isSome = true, start := {()}, accept := {()} }
  have hna : ∀ w : List (Option α), na.MTr () w () ↔ ∀ x ∈ w, x.isSome = true := by
    intro w
    induction w with
    | nil => simp [LTS.MTr.nil_iff]
    | cons x w ih =>
      rw [LTS.MTr.cons_iff]
      constructor
      · rintro ⟨_, htr, hm⟩ y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact htr
        · exact ih.mp hm y hy
      · intro hall
        exact ⟨(), hall x List.mem_cons_self,
          ih.mpr fun y hy => hall y (List.mem_cons_of_mem _ hy)⟩
  refine IsRegular.iff_nfa.mpr ⟨Unit, inferInstance, na, ?_⟩
  ext w
  change (∃ s ∈ na.start, ∃ t ∈ na.accept, na.MTr s w t) ↔ ∀ x ∈ w, x.isSome = true
  exact ⟨fun ⟨_, _, _, _, hm⟩ => (hna w).mp hm,
    fun hall => ⟨(), rfl, (), rfl, (hna w).mpr hall⟩⟩

theorem IsFullTrio.mem_wordLQuot {ℱ : LanguageFamily} (hℱ : IsFullTrio ℱ)
    {α : Type} [Finite α] {L : Language α} (hL : L ∈ ℱ.mem α) (p : List α) :
    wordLQuot p L ∈ ℱ.mem α := by
  let g : Language.Hom (Option α) α := Language.Hom.lift fun
    | none => p
    | some a => [a]
  let e : Language.Hom (Option α) α := Language.Hom.reduceOption
  let R₂ : Language (Option α) := { w : List (Option α) | ∀ x ∈ w, x.isSome = true }
  let R : Language (Option α) := ({[none]} : Language (Option α)) * R₂
  have hR_reg : R.IsRegular :=
    Cslib.Language.IsRegular.mul (IsRegular.char none) (isRegular_allSome α)
  have hmem : (L.preimage g ⊓ R).image e ∈ ℱ.mem α :=
    hℱ.hom (hℱ.interReg (hℱ.invHom hL g) hR_reg) e
  have hg_some : ∀ v : List α, g (v.map some) = v := by
    intro v; induction v with
    | nil => simp
    | cons a v ih =>
      rw [List.map_cons, Language.Hom.map_cons g, ih]
      simp [g, Language.Hom.lift_eq_flatMap]
  have hall_some : ∀ u : List (Option α), (∀ x ∈ u, x.isSome = true) →
      ∃ v : List α, u = v.map some := by
    intro u; induction u with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons x xs ih =>
      intro hu
      rcases x with _ | a
      · have := hu none List.mem_cons_self; simp at this
      · obtain ⟨v, hv⟩ := ih fun y hy => hu y (List.mem_cons_of_mem _ hy)
        exact ⟨a :: v, by simp [hv]⟩
  have heq : (L.preimage g ⊓ R).image e = wordLQuot p L := by
    ext w
    change (∃ u, (g u ∈ L ∧ u ∈ R) ∧ e u = w) ↔ p ++ w ∈ L
    constructor
    · rintro ⟨u, ⟨hgu, huR⟩, rfl⟩
      rcases huR with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      have hu₁' : u₁ = [none] := hu₁
      subst hu₁'
      obtain ⟨v, rfl⟩ := hall_some u₂ hu₂
      have hev : e ([none] ++ v.map some) = v := by
        simp [e, reduceOption_map_some]
      have hgv : g ([none] ++ v.map some) = p ++ v := by
        rw [Language.Hom.map_append, hg_some]
        simp [g, Language.Hom.lift_eq_flatMap]
      rw [hev, ← hgv]
      exact hgu
    · intro hw
      refine ⟨none :: w.map some, ⟨?_, ?_⟩, ?_⟩
      · rw [Language.Hom.map_cons g, hg_some]
        have ha : g [none] = p := by simp [g, Language.Hom.lift_eq_flatMap]
        rw [ha]; exact hw
      · exact ⟨[none], rfl, w.map some, fun x hx => by
          rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; rfl, rfl⟩
      · simp [e, reduceOption_map_some]
  rwa [← heq]

theorem IsFullTrio.mem_wordRQuot {ℱ : LanguageFamily} (hℱ : IsFullTrio ℱ)
    {α : Type} [Finite α] {L : Language α} (hL : L ∈ ℱ.mem α) (s : List α) :
    wordRQuot L s ∈ ℱ.mem α := by
  let g : Language.Hom (Option α) α := Language.Hom.lift fun
    | none => s
    | some a => [a]
  let e : Language.Hom (Option α) α := Language.Hom.reduceOption
  let R₁ : Language (Option α) := { w : List (Option α) | ∀ x ∈ w, x.isSome = true }
  let R : Language (Option α) := R₁ * ({[none]} : Language (Option α))
  have hR_reg : R.IsRegular :=
    Cslib.Language.IsRegular.mul (isRegular_allSome α) (IsRegular.char none)
  have hmem : (L.preimage g ⊓ R).image e ∈ ℱ.mem α :=
    hℱ.hom (hℱ.interReg (hℱ.invHom hL g) hR_reg) e
  have hg_some : ∀ v : List α, g (v.map some) = v := by
    intro v; induction v with
    | nil => simp
    | cons a v ih =>
      rw [List.map_cons, Language.Hom.map_cons g, ih]
      simp [g, Language.Hom.lift_eq_flatMap]
  have hall_some : ∀ u : List (Option α), (∀ x ∈ u, x.isSome = true) →
      ∃ v : List α, u = v.map some := by
    intro u; induction u with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons x xs ih =>
      intro hu
      rcases x with _ | a
      · have := hu none List.mem_cons_self; simp at this
      · obtain ⟨v, hv⟩ := ih fun y hy => hu y (List.mem_cons_of_mem _ hy)
        exact ⟨a :: v, by simp [hv]⟩
  have heq : (L.preimage g ⊓ R).image e = wordRQuot L s := by
    ext w
    change (∃ u, (g u ∈ L ∧ u ∈ R) ∧ e u = w) ↔ w ++ s ∈ L
    constructor
    · rintro ⟨u, ⟨hgu, huR⟩, rfl⟩
      rcases huR with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      have hu₂' : u₂ = [none] := hu₂
      subst hu₂'
      obtain ⟨v, rfl⟩ := hall_some u₁ hu₁
      have hev : e (v.map some ++ [none]) = v := by
        simp [e, reduceOption_map_some]
      have hgv : g (v.map some ++ [none]) = v ++ s := by
        rw [Language.Hom.map_append, hg_some]
        simp [g, Language.Hom.lift_eq_flatMap]
      rw [hev, ← hgv]
      exact hgu
    · intro hw
      refine ⟨w.map some ++ [none], ⟨?_, ?_⟩, ?_⟩
      · rw [Language.Hom.map_append, hg_some]
        have h1 : g [none] = s := by simp [g, Language.Hom.lift_eq_flatMap]
        rw [h1]; exact hw
      · exact ⟨w.map some, fun x hx => by
          rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; rfl, [none], rfl, rfl⟩
      · simp [e, reduceOption_map_some]
  rwa [← heq]

/-! ### Nivat's Theorem / Ginsburg Theorem 3.2.3 -/

/-- The family `{ g₂(g₁⁻¹(L₀) ∩ R) | L₀ ∈ ℱ, R regular, g₁, g₂ weak codings }`. -/
def nivatFamily (ℱ : LanguageFamily) : LanguageFamily :=
  ⟨fun γ _ =>
    { L | ∃ (α β : Type) (_ : Finite α) (_ : Finite β) (L₀ : Language α) (R : Language β)
      (g₁ : Language.Hom β α) (g₂ : Language.Hom β γ),
      L₀ ∈ ℱ.mem α ∧ R.IsRegular ∧ IsWeakCoding g₁ ∧ IsWeakCoding g₂ ∧
      L = (L₀.preimage g₁ ⊓ R).image g₂ }⟩

theorem mem_nivatFamily_iff {ℱ : LanguageFamily} {γ : Type} [Finite γ] {L : Language γ} :
    L ∈ (nivatFamily ℱ).mem γ ↔
      ∃ (α β : Type) (_ : Finite α) (_ : Finite β) (L₀ : Language α) (R : Language β)
        (g₁ : Language.Hom β α) (g₂ : Language.Hom β γ),
        L₀ ∈ ℱ.mem α ∧ R.IsRegular ∧ IsWeakCoding g₁ ∧ IsWeakCoding g₂ ∧
        L = (L₀.preimage g₁ ⊓ R).image g₂ := Iff.rfl

/-- Nivat's theorem / Ginsburg Theorem 3.2.3: for every language family `ℱ`, `T̂(ℱ)` equals
`{ g₂(g₁⁻¹(L₀) ∩ R) | L₀ ∈ ℱ, R regular, g₁, g₂ weak codings }`. -/
theorem trioClosure_eq_nivatFamily (ℱ : LanguageFamily) :
    trioClosure ℱ = nivatFamily ℱ := by
  apply le_antisymm
  · refine trioClosure_le ?_ ?_
    · -- `ℱ ≤ nivatFamily ℱ` via identity homomorphisms and `R = ⊤`.
      intro α _ L hL
      let idH : Language.Hom α α := Language.Hom.lift fun a => [a]
      have hid_apply : ∀ w : List α, idH w = w := fun w => by
        simp [idH, Language.Hom.lift_eq_flatMap]
      refine ⟨α, α, ‹Finite α›, ‹Finite α›, L, ⊤, idH, idH, hL, IsRegular.top,
        isWeakCoding_iff.mpr fun a => by simp [idH, Language.Hom.lift_eq_flatMap],
        isWeakCoding_iff.mpr fun a => by simp [idH, Language.Hom.lift_eq_flatMap], ?_⟩
      ext w
      simp [Language.mem_image, Language.mem_preimage, hid_apply]
    · refine ⟨?_, ?_, ?_⟩
      · -- Closed under arbitrary homomorphism `h : Language.Hom γ δ`.
        rintro γ δ _ _ L ⟨α, β, hα, hβ, L₀, R, g₁, g₂, hL₀, hR, hg₁, hg₂, rfl⟩ h
        classical
        let β' : Type := β ⊕ (a : β) × Fin (h (g₂ [a])).length
        have : Finite β' := inferInstance
        let φ : Language.Hom β β' := Language.Hom.lift fun a =>
          if (h (g₂ [a])).length = 0 then [Sum.inl a]
          else List.ofFn fun j : Fin (h (g₂ [a])).length => Sum.inr ⟨a, j⟩
        let g₁' : Language.Hom β' α := Language.Hom.lift fun
          | Sum.inl a => g₁ [a]
          | Sum.inr ⟨a, j⟩ => if j.1 = 0 then g₁ [a] else []
        let g₂' : Language.Hom β' δ := Language.Hom.lift fun
          | Sum.inl _ => []
          | Sum.inr ⟨a, j⟩ => [(h (g₂ [a]))[j]]
        have hg₁' : IsWeakCoding g₁' := by
          rw [isWeakCoding_iff]
          rintro (a | ⟨a, j⟩)
          · simpa [g₁', Language.Hom.lift_eq_flatMap] using isWeakCoding_iff.mp hg₁ a
          · simp only [g₁', Language.Hom.lift_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
              List.append_nil]
            split_ifs
            · exact isWeakCoding_iff.mp hg₁ a
            · simp
        have hg₂' : IsWeakCoding g₂' := by
          rw [isWeakCoding_iff]
          rintro (a | ⟨a, j⟩) <;> simp [g₂', Language.Hom.lift_eq_flatMap]
        have hcomp1 : ∀ y : List β, g₁' (φ y) = g₁ y := by
          intro y
          induction y with
          | nil => simp
          | cons a y ih =>
            rw [Language.Hom.map_cons φ a y, Language.Hom.map_append, ih,
              Language.Hom.map_cons g₁ a y]
            congr 1
            simp only [φ, Language.Hom.lift_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
              List.append_nil]
            split_ifs with h0
            · simp [g₁', Language.Hom.lift_eq_flatMap]
            · have hpos : 0 < (h (g₂ [a])).length := Nat.pos_of_ne_zero h0
              have hlen_ofFn :
                  (List.ofFn fun j : Fin (h (g₂ [a])).length => Sum.inr (α := β) ⟨a, j⟩).flatMap
                    (fun x => g₁' [x]) = g₁ [a] := by
                rw [List.flatMap_def, List.map_ofFn]
                have hres := flatten_ofFn_head
                  (fun j : Fin (h (g₂ [a])).length => g₁' [Sum.inr ⟨a, j⟩]) hpos
                  (fun k hk => by simp [g₁', Language.Hom.lift_eq_flatMap, hk])
                simpa [Function.comp_def, g₁', Language.Hom.lift_eq_flatMap] using hres
              simpa [g₁', Language.Hom.lift_eq_flatMap] using hlen_ofFn
        have hcomp2 : ∀ y : List β, g₂' (φ y) = h (g₂ y) := by
          intro y
          induction y with
          | nil => simp
          | cons a y ih =>
            rw [Language.Hom.map_cons φ a y, Language.Hom.map_append, ih,
              Language.Hom.map_cons g₂ a y, Language.Hom.map_append]
            congr 1
            simp only [φ, Language.Hom.lift_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
              List.append_nil]
            split_ifs with h0
            · have hnil : h (g₂ [a]) = [] := List.eq_nil_of_length_eq_zero h0
              simp [g₂', Language.Hom.lift_eq_flatMap, hnil]
            · simp only [g₂', Language.Hom.lift_eq_flatMap]
              have hflat : (List.ofFn fun j : Fin (h (g₂ [a])).length =>
                  (Sum.inr ⟨a, j⟩ : β')).flatMap
                  (fun x : β' => match x with
                    | Sum.inl _ => []
                    | Sum.inr ⟨a', j'⟩ => [(h (g₂ [a']))[j']]) =
                  h (g₂ [a]) := by
                rw [List.flatMap_def, List.map_ofFn]
                simpa [Function.comp_def] using flatten_ofFn_singleton (h (g₂ [a]))
              exact hflat
        refine ⟨α, β', hα, inferInstance, L₀, R.image φ, g₁', g₂', hL₀,
          isRegular_image_hom hR φ, hg₁', hg₂', ?_⟩
        ext w
        simp only [Language.mem_image, Language.mem_inf, Language.mem_preimage]
        constructor
        · rintro ⟨_, ⟨y, ⟨hyL, hyR⟩, rfl⟩, rfl⟩
          exact ⟨φ y, ⟨by rwa [hcomp1], ⟨y, hyR, rfl⟩⟩, hcomp2 y⟩
        · rintro ⟨_, ⟨hxL, ⟨y, hyR, rfl⟩⟩, rfl⟩
          rw [hcomp1] at hxL
          exact ⟨g₂ y, ⟨y, ⟨hxL, hyR⟩, rfl⟩, (hcomp2 y).symm⟩
      · -- Closed under arbitrary inverse homomorphism `h : Language.Hom δ γ`.
        rintro δ γ _ _ L ⟨α, β, hα, hβ, L₀, R, g₁, g₂, hL₀, hR, hg₁, hg₂, rfl⟩ h
        classical
        obtain ⟨Q, hQfin, na, hna⟩ := IsRegular.iff_nfa.mp hR
        let β' : Type :=
          { a : β // g₂ [a] = [] } ⊕
          { d : δ // h [d] = [] } ⊕
          { t : β × (d : δ) × Fin (h [d]).length // g₂ [t.1] = [(h [t.2.1])[t.2.2]] }
        have : Finite β' := inferInstance
        let g₁' : Language.Hom β' α := Language.Hom.lift fun
          | Sum.inl a => g₁ [a.1]
          | Sum.inr (Sum.inl _) => []
          | Sum.inr (Sum.inr t) => g₁ [t.1.1]
        let g₂' : Language.Hom β' δ := Language.Hom.lift fun
          | Sum.inl _ => []
          | Sum.inr (Sum.inl d) => [d.1]
          | Sum.inr (Sum.inr t) => if t.1.2.2.1 = 0 then [t.1.2.1] else []
        let projX : Language.Hom β' β := Language.Hom.lift fun
          | Sum.inl a => [a.1]
          | Sum.inr (Sum.inl _) => []
          | Sum.inr (Sum.inr t) => [t.1.1]
        have hg₁' : IsWeakCoding g₁' := by
          rw [isWeakCoding_iff]
          rintro (a | d | t)
          · simpa [g₁', Language.Hom.lift_eq_flatMap] using isWeakCoding_iff.mp hg₁ a.1
          · simp [g₁', Language.Hom.lift_eq_flatMap]
          · simpa [g₁', Language.Hom.lift_eq_flatMap] using isWeakCoding_iff.mp hg₁ t.1.1
        have hg₂' : IsWeakCoding g₂' := by
          rw [isWeakCoding_iff]
          rintro (a | d | t)
          · simp [g₂', Language.Hom.lift_eq_flatMap]
          · simp [g₂', Language.Hom.lift_eq_flatMap]
          · simp only [g₂', Language.Hom.lift_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
              List.append_nil]
            split_ifs <;> simp
        have hg₁_eq : ∀ z : List β', g₁' z = g₁ (projX z) := by
          intro z
          induction z with
          | nil => simp
          | cons b z ih =>
            rw [Language.Hom.map_cons g₁' b z, Language.Hom.map_cons projX b z,
              Language.Hom.map_append, ih]
            congr 1
            rcases b with a | d | t <;> simp [g₁', projX, Language.Hom.lift_eq_flatMap]
        let Buf : Type := Option ((d : δ) × Fin (h [d]).length)
        let nextBuf : (d : δ) → (j : Fin (h [d]).length) → Buf := fun d j =>
          if hlt : j.1 + 1 < (h [d]).length then some ⟨d, ⟨j.1 + 1, hlt⟩⟩ else none
        let remBuf : Buf → List γ
          | none => []
          | some ⟨d, j⟩ => (h [d]).drop j.1
        let na' : NA.FinAcc (Q × Buf) β' :=
          { Tr := fun s b s' =>
              match b with
              | Sum.inl a => na.Tr s.1 a.1 s'.1 ∧ s'.2 = s.2
              | Sum.inr (Sum.inl _) => s'.1 = s.1 ∧ s.2 = none ∧ s'.2 = none
              | Sum.inr (Sum.inr ⟨⟨a, d, j⟩, _⟩) =>
                  na.Tr s.1 a s'.1 ∧
                  (if j.1 = 0 then s.2 = none else s.2 = some ⟨d, j⟩) ∧
                  s'.2 = nextBuf d j
            start := { s | s.1 ∈ na.start ∧ s.2 = none }
            accept := { s | s.1 ∈ na.accept ∧ s.2 = none } }
        have hR'_reg : (Acceptor.language na').IsRegular :=
          IsRegular.iff_nfa.mpr ⟨Q × Buf, inferInstance, na', rfl⟩
        -- Soundness of `na'`.
        have hsound : ∀ (z : List β') (s₁ s₂ : Q × Buf),
            na'.MTr s₁ z s₂ →
            na.MTr s₁.1 (projX z) s₂.1 ∧
            g₂ (projX z) ++ remBuf s₂.2 = remBuf s₁.2 ++ h (g₂' z) := by
          intro z
          induction z with
          | nil =>
            intro s₁ s₂ hm
            have heq := hm.nil_eq
            subst heq
            exact ⟨(LTS.MTr.nil_iff _ _ _).mpr rfl, by simp⟩
          | cons b z ih =>
            intro s₁ s₂ hm
            rcases LTS.MTr.cons_iff.mp hm with ⟨s_mid, htr, hm'⟩
            obtain ⟨hm_na, hword⟩ := ih s_mid s₂ hm'
            rw [Language.Hom.map_cons projX b z, Language.Hom.map_cons g₂' b z,
              Language.Hom.map_append, Language.Hom.map_append]
            rcases b with ⟨a, ha⟩ | ⟨d, hd⟩ | ⟨⟨a, d, j⟩, hmatch⟩
            · rcases htr with ⟨htr_na, hbuf⟩
              refine ⟨?_, ?_⟩
              · simpa [projX, Language.Hom.lift_eq_flatMap] using
                  LTS.MTr.cons_iff.mpr ⟨s_mid.1, htr_na, hm_na⟩
              · simp only [projX, g₂', Language.Hom.lift_eq_flatMap, List.flatMap_cons,
                  List.flatMap_nil, List.append_nil, ha, List.nil_append, Language.Hom.map_nil]
                rwa [← hbuf]
            · rcases htr with ⟨hqeq, hs1, hsmid⟩
              refine ⟨?_, ?_⟩
              · simpa [projX, Language.Hom.lift_eq_flatMap, hqeq] using hm_na
              · rw [hsmid] at hword; rw [hs1]
                simp only [projX, g₂', Language.Hom.lift_eq_flatMap, List.flatMap_cons,
                  List.flatMap_nil, List.append_nil, Language.Hom.map_nil, List.nil_append,
                  hd] at hword ⊢
                exact hword
            · rcases htr with ⟨htr_na, hs1, hsmid⟩
              refine ⟨?_, ?_⟩
              · simpa [projX, Language.Hom.lift_eq_flatMap] using
                  LTS.MTr.cons_iff.mpr ⟨s_mid.1, htr_na, hm_na⟩
              · simp only [projX, g₂', Language.Hom.lift_eq_flatMap, List.flatMap_cons,
                  List.flatMap_nil, List.append_nil, hmatch]
                have hstep_drop : [(h [d])[j]] ++ remBuf (nextBuf d j) = (h [d]).drop j.1 := by
                  simp only [nextBuf, remBuf]
                  split_ifs with hlt
                  · exact List.cons_getElem_drop_succ
                  · have hdrop : (h [d]).drop j.1 = [(h [d])[j]] := by
                      rw [← List.cons_getElem_drop_succ (h := j.2),
                        List.drop_eq_nil_of_le (by omega)]
                      rfl
                    simpa using hdrop.symm
                by_cases hj0 : j.1 = 0
                · simp only [hj0, ↓reduceIte] at hs1 ⊢
                  rw [hsmid] at hword; rw [hs1]
                  change [(h [d])[j]] ++ g₂ (projX z) ++ remBuf s₂.2 = [] ++ (h [d] ++ h (g₂' z))
                  rw [List.nil_append, List.append_assoc, hword, ← List.append_assoc, hstep_drop,
                    hj0, List.drop_zero]
                · simp only [hj0, ↓reduceIte] at hs1 ⊢
                  rw [hsmid] at hword; rw [hs1]
                  change [(h [d])[j]] ++ g₂ (projX z) ++ remBuf s₂.2 =
                    (h [d]).drop j.1 ++ (h [] ++ h (g₂' z))
                  rw [Language.Hom.map_nil, List.nil_append, List.append_assoc, hword,
                    ← List.append_assoc, hstep_drop]
        -- Completeness of `na'`.
        have hcomp : ∀ (n : ℕ) (q₁ q₂ : Q) (x : List β) (y : List δ) (st : Buf),
            (∀ dj, st = some dj → dj.2.1 ≠ 0) →
            x.length + y.length ≤ n →
            na.MTr q₁ x q₂ →
            g₂ x = remBuf st ++ h y →
            ∃ z : List β', na'.MTr (q₁, st) z (q₂, none) ∧ projX z = x ∧ g₂' z = y := by
          intro n
          induction n with
          | zero =>
            intro q₁ q₂ x y st _ hlen hm heq
            have hx0 : x = [] := List.eq_nil_of_length_eq_zero (by omega)
            have hy0 : y = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hx0; subst hy0
            have hq := hm.nil_eq
            subst hq
            cases st with
            | none => exact ⟨[], (LTS.MTr.nil_iff _ _ _).mpr rfl, rfl, rfl⟩
            | some dj =>
              rcases dj with ⟨d, j⟩
              simp only [Language.Hom.map_nil, remBuf, List.append_nil] at heq
              have hne : ((h [d]).drop j.1).length > 0 := by simp
              rw [← heq] at hne
              simp at hne
          | succ n ih =>
            intro q₁ q₂ x y st hst_valid hlen hm heq
            -- First check if `x` begins with an erased letter `g₂ [a] = []`.
            by_cases hx_erase : ∃ a x', x = a :: x' ∧ g₂ [a] = []
            · rcases hx_erase with ⟨a, x', rfl, ha0⟩
              rcases LTS.MTr.cons_iff.mp hm with ⟨q_mid, htr, hm'⟩
              rw [Language.Hom.map_cons g₂ a x', ha0, List.nil_append] at heq
              obtain ⟨z, hz_m, hz_x, hz_y⟩ :=
                ih q_mid q₂ x' y st hst_valid (by simp at hlen; omega) hm' heq
              refine ⟨Sum.inl ⟨a, ha0⟩ :: z,
                LTS.MTr.cons_iff.mpr ⟨(q_mid, st), ⟨htr, rfl⟩, hz_m⟩, ?_, ?_⟩
              · rw [Language.Hom.map_cons projX, hz_x]; simp [projX, Language.Hom.lift_eq_flatMap]
              · rw [Language.Hom.map_cons g₂', hz_y]; simp [g₂', Language.Hom.lift_eq_flatMap]
            · -- Otherwise, either `st = some ⟨d, j⟩` or `st = none`.
              cases st with
              | some dj =>
                rcases dj with ⟨d, j⟩
                have hj_ne0 : j.1 ≠ 0 := hst_valid ⟨d, j⟩ rfl
                have hrem : remBuf (some ⟨d, j⟩) = (h [d])[j] :: (h [d]).drop (j.1 + 1) := by
                  simp only [remBuf]
                  exact (List.cons_getElem_drop_succ (h := j.2)).symm
                rw [hrem, List.cons_append] at heq
                cases x with
                | nil => simp at heq
                | cons a x' =>
                  have ha_ne : g₂ [a] ≠ [] := fun h0 => hx_erase ⟨a, x', rfl, h0⟩
                  have hlen_a := isWeakCoding_iff.mp hg₂ a
                  rcases hga : g₂ [a] with _ | ⟨c, _ | ⟨_, _⟩⟩
                  · exact absurd hga ha_ne
                  · rw [Language.Hom.map_cons g₂ a x', hga, List.singleton_append] at heq
                    injection heq with hc hrest
                    subst hc
                    rcases LTS.MTr.cons_iff.mp hm with ⟨q_mid, htr, hm'⟩
                    have hrem_next : remBuf (nextBuf d j) = (h [d]).drop (j.1 + 1) := by
                      simp only [nextBuf, remBuf]
                      split_ifs with hlt
                      · rfl
                      · exact (List.drop_eq_nil_of_le (by omega)).symm
                    rw [← hrem_next] at hrest
                    have hnext_valid : ∀ dj', nextBuf d j = some dj' → dj'.2.1 ≠ 0 := by
                      intro dj' hdj'
                      simp only [nextBuf] at hdj'
                      by_cases hlt : j.1 + 1 < (h [d]).length
                      · simp only [hlt, ↓reduceDIte] at hdj'
                        injection hdj' with hdj'; subst hdj'; exact Nat.succ_ne_zero _
                      · simp [hlt] at hdj'
                    obtain ⟨z, hz_m, hz_x, hz_y⟩ :=
                      ih q_mid q₂ x' y (nextBuf d j) hnext_valid
                        (by simp at hlen; omega) hm' hrest
                    refine ⟨Sum.inr (Sum.inr ⟨⟨a, d, j⟩, hga⟩) :: z,
                      LTS.MTr.cons_iff.mpr ⟨(q_mid, nextBuf d j),
                        ⟨htr, by simp [hj_ne0], rfl⟩, hz_m⟩, ?_, ?_⟩
                    · rw [Language.Hom.map_cons projX, hz_x]
                      simp [projX, Language.Hom.lift_eq_flatMap]
                    · rw [Language.Hom.map_cons g₂', hz_y]
                      simp [g₂', Language.Hom.lift_eq_flatMap, hj_ne0]
                  · simp [hga] at hlen_a
              | none =>
                simp only [remBuf, List.nil_append] at heq
                cases y with
                | nil =>
                  cases x with
                  | nil =>
                    have hq := hm.nil_eq
                    subst hq
                    exact ⟨[], (LTS.MTr.nil_iff _ _ _).mpr rfl, rfl, rfl⟩
                  | cons a x' =>
                    have ha_ne : g₂ [a] ≠ [] := fun h0 => hx_erase ⟨a, x', rfl, h0⟩
                    rw [Language.Hom.map_cons g₂ a x', Language.Hom.map_nil] at heq
                    exact absurd (List.append_eq_nil_iff.mp heq).1 ha_ne
                | cons d y' =>
                  by_cases hd0 : h [d] = []
                  · rw [Language.Hom.map_cons h d y', hd0, List.nil_append] at heq
                    obtain ⟨z, hz_m, hz_x, hz_y⟩ :=
                      ih q₁ q₂ x y' none (by simp) (by simp at hlen; omega) hm heq
                    refine ⟨Sum.inr (Sum.inl ⟨d, hd0⟩) :: z,
                      LTS.MTr.cons_iff.mpr ⟨(q₁, none), ⟨rfl, rfl, rfl⟩, hz_m⟩, ?_, ?_⟩
                    · rw [Language.Hom.map_cons projX, hz_x]
                      simp [projX, Language.Hom.lift_eq_flatMap]
                    · rw [Language.Hom.map_cons g₂', hz_y]
                      simp [g₂', Language.Hom.lift_eq_flatMap]
                  · have hpos : 0 < (h [d]).length := List.length_pos_of_ne_nil hd0
                    let j0 : Fin (h [d]).length := ⟨0, hpos⟩
                    have hhd : h [d] = (h [d])[j0] :: (h [d]).drop 1 := by
                      simpa [j0] using (List.cons_getElem_drop_succ (h := hpos)).symm
                    rw [Language.Hom.map_cons h d y', hhd, List.cons_append] at heq
                    cases x with
                    | nil => simp at heq
                    | cons a x' =>
                      have ha_ne : g₂ [a] ≠ [] := fun h0 => hx_erase ⟨a, x', rfl, h0⟩
                      have hlen_a := isWeakCoding_iff.mp hg₂ a
                      rcases hga : g₂ [a] with _ | ⟨c, _ | ⟨_, _⟩⟩
                      · exact absurd hga ha_ne
                      · rw [Language.Hom.map_cons g₂ a x', hga, List.singleton_append] at heq
                        injection heq with hc hrest
                        subst hc
                        rcases LTS.MTr.cons_iff.mp hm with ⟨q_mid, htr, hm'⟩
                        have hrem_next : remBuf (nextBuf d j0) = (h [d]).drop 1 := by
                          simp only [nextBuf, remBuf, j0, zero_add]
                          split_ifs with hlt
                          · rfl
                          · exact (List.drop_eq_nil_of_le (by omega)).symm
                        rw [← hrem_next] at hrest
                        have hnext_valid : ∀ dj', nextBuf d j0 = some dj' → dj'.2.1 ≠ 0 := by
                          intro dj' hdj'
                          simp only [nextBuf] at hdj'
                          by_cases hlt : j0.1 + 1 < (h [d]).length
                          · simp only [hlt, ↓reduceDIte] at hdj'
                            injection hdj' with hdj'; subst hdj'; exact Nat.succ_ne_zero _
                          · simp [hlt] at hdj'
                        obtain ⟨z, hz_m, hz_x, hz_y⟩ :=
                          ih q_mid q₂ x' y' (nextBuf d j0) hnext_valid
                            (by simp at hlen; omega) hm' hrest
                        refine ⟨Sum.inr (Sum.inr ⟨⟨a, d, j0⟩, hga⟩) :: z,
                          LTS.MTr.cons_iff.mpr ⟨(q_mid, nextBuf d j0),
                            ⟨htr, by simp [j0], rfl⟩, hz_m⟩, ?_, ?_⟩
                        · rw [Language.Hom.map_cons projX, hz_x]
                          simp [projX, Language.Hom.lift_eq_flatMap]
                        · rw [Language.Hom.map_cons g₂', hz_y]
                          simp [g₂', Language.Hom.lift_eq_flatMap, j0]
                      · simp [hga] at hlen_a
        refine ⟨α, β', hα, inferInstance, L₀, Acceptor.language na', g₁', g₂', hL₀, hR'_reg,
          hg₁', hg₂', ?_⟩
        ext y
        simp only [Language.mem_preimage, Language.mem_image, Language.mem_inf]
        constructor
        · rintro ⟨x, ⟨hxL, hxR⟩, hxy⟩
          rw [← hna] at hxR
          rcases hxR with ⟨q₁, hq₁, q₂, hq₂, hm⟩
          obtain ⟨z, hz_m, hz_x, hz_y⟩ := hcomp (x.length + y.length) q₁ q₂ x y none
            (by simp) le_rfl hm (by simpa [remBuf] using hxy)
          refine ⟨z, ⟨by rw [hg₁_eq, hz_x]; exact hxL,
            ⟨(q₁, none), ⟨hq₁, rfl⟩, (q₂, none), ⟨hq₂, rfl⟩, hz_m⟩⟩, hz_y⟩
        · rintro ⟨z, ⟨hzL, ⟨s₁, ⟨hq₁, hs₁⟩, s₂, ⟨hq₂, hs₂⟩, hm⟩⟩, rfl⟩
          obtain ⟨hm_na, hword⟩ := hsound z s₁ s₂ hm
          rw [hs₁, hs₂] at hword
          simp only [remBuf, List.append_nil, List.nil_append] at hword
          refine ⟨projX z, ⟨by rwa [← hg₁_eq], ?_⟩, hword⟩
          rw [← hna]
          exact ⟨s₁.1, hq₁, s₂.1, hq₂, hm_na⟩
      · -- Closed under intersection with regular language `R'`.
        rintro γ _ L R' ⟨α, β, hα, hβ, L₀, R, g₁, g₂, hL₀, hR, hg₁, hg₂, rfl⟩ hR'
        refine ⟨α, β, hα, hβ, L₀, R ⊓ R'.preimage g₂, g₁, g₂, hL₀,
          IsRegular.inf hR (IsRegular.preimage g₂ hR'), hg₁, hg₂, ?_⟩
        ext w
        simp only [Language.mem_inf, Language.mem_image, Language.mem_preimage]
        constructor
        · rintro ⟨⟨x, ⟨hxL, hxR⟩, rfl⟩, hwR'⟩
          exact ⟨x, ⟨hxL, hxR, hwR'⟩, rfl⟩
        · rintro ⟨x, ⟨hxL, hxR, hxR'⟩, rfl⟩
          exact ⟨⟨x, ⟨hxL, hxR⟩, rfl⟩, hxR'⟩
  · -- `nivatFamily ℱ ≤ trioClosure ℱ`.
    rintro γ _ L ⟨α, β, _, _, L₀, R, g₁, g₂, hL₀, hR, _, _, rfl⟩
    have hT := isFullTrio_trioClosure ℱ
    exact hT.hom (hT.interReg (hT.invHom (le_trioClosure ℱ α hL₀) g₁) hR) g₂

end Papers.arxiv_2212_01301
