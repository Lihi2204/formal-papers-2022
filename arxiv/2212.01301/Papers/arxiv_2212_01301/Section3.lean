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

public import Papers.arxiv_2212_01301.AFLSubst
public import Papers.arxiv_2212_01301.ItoDecomp
public import Papers.arxiv_2212_01301.NCMClosures
public import Papers.arxiv_2212_01301.NCMTrace
public import Papers.arxiv_2212_01301.NCMTrio

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Section 3: Full AFLs Containing Counter Languages

This module formalizes the core Section 3 theorems of Ibarra and McQuillan,
"Semilinearity of Families of Languages" (`arXiv:2212.01301`):

## Main definitions

- `aflNcmClosure`: `F̂_NCM(ℱ)`, the smallest full AFL containing `ℱ` that is closed under
  intersection with `ncmFamily` (`main.tex:327`).
- `iterAFLNcm`: the iterative hierarchy `ℱ_0 = ℱ`, `ℱ_{n+1} = F̂(ℱ_n ∧ NCM)` (`main.tex:449`).

## Main results

- `prop1_trioClosure_inter_ncm`: **Proposition `prop1`** (`main.tex:333`) — if `ℱ` is a
  semilinear full trio, then `T̂(ℱ ∧ NCM) = Ĥ(ℱ ∧ NCM)` is a semilinear full trio.
- `prop_fullAFL_inter_ncm`: **Proposition `fullAFL`** (`main.tex:434`) — if `ℱ` is a semilinear
  full trio, then `F̂(ℱ ∧ NCM)` is semilinear.
- `prop_fullAFLClosed`: **Proposition `fullAFLClosed`** (`main.tex:443`) — if `ℱ` is a
  semilinear full trio, then `F̂_NCM(ℱ)` is a semilinear full AFL.
- `prop_disjoint_simple_decomp`: **Proposition (`main.tex:532`)** — decomposition of any
  `L ∈ ℱ` into pairwise disjoint languages `L_r = { w ∈ L | parikh w ∈ r.eval } ∈ F̂_NCM(ℱ)`
  indexed by disjoint proper (simple) linear sets `r`.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata

/-! ### `F̂_NCM(ℱ)`: Smallest Full AFL Containing `ℱ` Closed under Intersection with `NCM` -/

/-- The smallest full AFL containing `ℱ` that is closed under intersection with `ncmFamily`
(`main.tex:327`, denoted `\hat{\cal F}_{\NCM}(\LL)`). -/
def aflNcmClosure (ℱ : LanguageFamily) : LanguageFamily :=
  sInf { 𝒢 : LanguageFamily | ℱ ≤ 𝒢 ∧ IsFullAFL 𝒢 ∧ interFamily 𝒢 ncmFamily ≤ 𝒢 }

theorem le_aflNcmClosure (ℱ : LanguageFamily) : ℱ ≤ aflNcmClosure ℱ :=
  le_sInf fun _ h => h.1

theorem isFullAFL_aflNcmClosure (ℱ : LanguageFamily) : IsFullAFL (aflNcmClosure ℱ) where
  hom := by
    rw [isHomClosed_iff]
    intro α β _ _ L hL h
    rw [aflNcmClosure, LanguageFamily.mem_sInf] at hL ⊢
    intro 𝒢 h𝒢
    exact isHomClosed_iff.mp h𝒢.2.1.hom (hL 𝒢 h𝒢) h
  invHom := by
    intro α β _ _ L hL h
    rw [aflNcmClosure, LanguageFamily.mem_sInf] at hL ⊢
    intro 𝒢 h𝒢
    exact h𝒢.2.1.invHom (hL 𝒢 h𝒢) h
  interReg := by
    intro α _ L R hL hR
    rw [aflNcmClosure, LanguageFamily.mem_sInf] at hL ⊢
    intro 𝒢 h𝒢
    exact h𝒢.2.1.interReg (hL 𝒢 h𝒢) hR
  union := by
    intro α _ L₁ L₂ h₁ h₂
    rw [aflNcmClosure, LanguageFamily.mem_sInf] at h₁ h₂ ⊢
    intro 𝒢 h𝒢
    exact h𝒢.2.1.union (h₁ 𝒢 h𝒢) (h₂ 𝒢 h𝒢)
  concat := by
    intro α _ L₁ L₂ h₁ h₂
    rw [aflNcmClosure, LanguageFamily.mem_sInf] at h₁ h₂ ⊢
    intro 𝒢 h𝒢
    exact h𝒢.2.1.concat (h₁ 𝒢 h𝒢) (h₂ 𝒢 h𝒢)
  kstar := by
    intro α _ L hL
    rw [aflNcmClosure, LanguageFamily.mem_sInf] at hL ⊢
    intro 𝒢 h𝒢
    exact h𝒢.2.1.kstar (hL 𝒢 h𝒢)

theorem interFamily_aflNcmClosure_ncm_le (ℱ : LanguageFamily) :
    interFamily (aflNcmClosure ℱ) ncmFamily ≤ aflNcmClosure ℱ := by
  intro α _ L hL
  rcases mem_interFamily_iff.mp hL with ⟨L₁, h₁, L₂, h₂, rfl⟩
  rw [aflNcmClosure, LanguageFamily.mem_sInf] at h₁ ⊢
  intro 𝒢 h𝒢
  exact h𝒢.2.2 α (mem_interFamily_iff.mpr ⟨L₁, h₁ 𝒢 h𝒢, L₂, h₂, rfl⟩)

theorem aflNcmClosure_inter_ncm {ℱ : LanguageFamily} {α : Type} [Finite α] {L₁ L₂ : Language α}
    (h₁ : L₁ ∈ (aflNcmClosure ℱ).mem α) (h₂ : L₂ ∈ ncmFamily.mem α) :
    L₁ ⊓ L₂ ∈ (aflNcmClosure ℱ).mem α :=
  interFamily_aflNcmClosure_ncm_le ℱ α (mem_interFamily_iff.mpr ⟨L₁, h₁, L₂, h₂, rfl⟩)

theorem aflNcmClosure_le {ℱ 𝒢 : LanguageFamily} (hsub : ℱ ≤ 𝒢) (hafl : IsFullAFL 𝒢)
    (hncm : interFamily 𝒢 ncmFamily ≤ 𝒢) : aflNcmClosure ℱ ≤ 𝒢 :=
  sInf_le ⟨hsub, hafl, hncm⟩

theorem aflNcmClosure_mono {ℱ₁ ℱ₂ : LanguageFamily} (h : ℱ₁ ≤ ℱ₂) :
    aflNcmClosure ℱ₁ ≤ aflNcmClosure ℱ₂ :=
  aflNcmClosure_le (h.trans (le_aflNcmClosure ℱ₂)) (isFullAFL_aflNcmClosure ℱ₂)
    (interFamily_aflNcmClosure_ncm_le ℱ₂)

theorem aflClosure_le_aflNcmClosure (ℱ : LanguageFamily) :
    aflClosure ℱ ≤ aflNcmClosure ℱ :=
  aflClosure_le (le_aflNcmClosure ℱ) (isFullAFL_aflNcmClosure ℱ)

theorem aflClosure_inter_ncm_le_aflNcmClosure (ℱ : LanguageFamily) :
    aflClosure (interFamily ℱ ncmFamily) ≤ aflNcmClosure ℱ := by
  refine aflClosure_le ?_ (isFullAFL_aflNcmClosure ℱ)
  intro α _ L hL
  rcases mem_interFamily_iff.mp hL with ⟨L₁, h₁, L₂, h₂, rfl⟩
  exact aflNcmClosure_inter_ncm (le_aflNcmClosure ℱ α h₁) h₂

/-! ### Weak-Coding Lifting Helper for Proposition `prop1` -/

/-- Extending a homomorphism `g : Language.Hom α β` by the identity on an auxiliary alphabet `Δ`. -/
private def liftSumHom {α β Δ : Type} (g : Language.Hom α β) : Language.Hom (α ⊕ Δ) (β ⊕ Δ) :=
  Language.Hom.lift fun
    | Sum.inl a => (g [a]).map Sum.inl
    | Sum.inr d => [Sum.inr d]

private theorem liftSumHom_inl {α β Δ : Type} (g : Language.Hom α β) (a : α) :
    liftSumHom (Δ := Δ) g [Sum.inl a] = (g [a]).map Sum.inl := by
  simp [liftSumHom, Language.Hom.lift_eq_flatMap]

private theorem liftSumHom_inr {α β Δ : Type} (g : Language.Hom α β) (d : Δ) :
    liftSumHom (Δ := Δ) g [Sum.inr d] = [Sum.inr d] := by
  simp [liftSumHom, Language.Hom.lift_eq_flatMap]

private theorem eraseRightHom_liftSumHom {α β Δ : Type} (g : Language.Hom α β)
    (w : List (α ⊕ Δ)) :
    eraseRightHom β Δ (liftSumHom (Δ := Δ) g w) = g (eraseRightHom α Δ w) := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [Language.Hom.map_cons (liftSumHom g), Language.Hom.map_append, ih]
    rw [Language.Hom.map_cons (eraseRightHom α Δ), Language.Hom.map_append]
    congr 1
    rcases x with a | d
    · rw [liftSumHom_inl, eraseRightHom_inl]
      clear ih w
      induction g [a] with
      | nil => simp
      | cons b bs ihb =>
        rw [List.map_cons, Language.Hom.map_cons, eraseRightHom_inl, ihb]; rfl
    · rw [liftSumHom_inr, eraseRightHom_inr, eraseRightHom_inr, Language.Hom.map_nil]

private theorem parikh_liftSumHom_inr {α β Δ : Type} (g : Language.Hom α β)
    (w : List (α ⊕ Δ)) (d : Δ) :
    parikh (liftSumHom (Δ := Δ) g w) (Sum.inr d) = parikh w (Sum.inr d) := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [Language.Hom.map_cons (liftSumHom g), parikh_append, Pi.add_apply, ih]
    rw [parikh_cons, Pi.add_apply]
    congr 1
    rcases x with a | d'
    · rw [liftSumHom_inl, parikh_singleton_ne (by simp)]
      clear ih w
      induction g [a] with
      | nil => simp
      | cons b bs ihb =>
        rw [List.map_cons, parikh_cons, Pi.add_apply, parikh_singleton_ne (by simp), zero_add, ihb]
    · rw [liftSumHom_inr]
      by_cases hdd : d = d'
      · subst hdd; rw [parikh_singleton_self, parikh_singleton_self]
      · rw [parikh_singleton_ne (by simp [hdd]), parikh_singleton_ne (by simp [hdd])]

/-- Lifting lemma (`main.tex:393-395`): because `g₁ : Language.Hom γ β` is a weak coding
(`|(g₁ [c])| ≤ 1`), for any `z : List γ` and any `y : List (β ⊕ Δ)` whose projection
`eraseRightHom β Δ y` equals `g₁ z`, there exists `z' : List (γ ⊕ Δ)` lifting both `z` and `y`
simultaneously (`eraseRightHom γ Δ z' = z` and `liftSumHom g₁ z' = y`). -/
private theorem exists_lift_weakCoding_eraseRightHom {γ β Δ : Type}
    {g₁ : Language.Hom γ β} (hg₁ : IsWeakCoding g₁) :
    ∀ (z : List γ) (y : List (β ⊕ Δ)), eraseRightHom β Δ y = g₁ z →
      ∃ z' : List (γ ⊕ Δ), eraseRightHom γ Δ z' = z ∧ liftSumHom g₁ z' = y := by
  intro z y h
  induction y generalizing z with
  | nil =>
    rw [Language.Hom.map_nil] at h
    -- All symbols of `z` are erased by `g₁`.
    refine ⟨z.map Sum.inl, ?_, ?_⟩
    · clear h
      induction z with
      | nil => simp
      | cons c z ihz =>
        rw [List.map_cons, Language.Hom.map_cons, eraseRightHom_inl, ihz]; rfl
    · induction z with
      | nil => simp
      | cons c z ihz =>
        rw [Language.Hom.map_cons] at h
        have hc : g₁ [c] = [] := (List.append_eq_nil_iff.mp h.symm).1
        have hz : g₁ z = [] := (List.append_eq_nil_iff.mp h.symm).2
        rw [List.map_cons, Language.Hom.map_cons (liftSumHom g₁), liftSumHom_inl, hc,
          List.map_nil, List.nil_append]
        exact ihz hz.symm
  | cons x y ihy =>
    rw [Language.Hom.map_cons (eraseRightHom β Δ)] at h
    rcases x with b | d
    · rw [eraseRightHom_inl, List.singleton_append] at h
      -- Strip leading symbols of `z` erased by `g₁`, then match the first non-erased symbol.
      induction z with
      | nil => simp at h
      | cons c z ihz =>
        rw [Language.Hom.map_cons g₁] at h
        have hlen := isWeakCoding_iff.mp hg₁ c
        rcases hgc : g₁ [c] with _ | ⟨b', _ | ⟨_, _⟩⟩
        · rw [hgc, List.nil_append] at h
          obtain ⟨z', hz'1, hz'2⟩ := ihz h
          refine ⟨Sum.inl c :: z', ?_, ?_⟩
          · rw [Language.Hom.map_cons (eraseRightHom γ Δ), eraseRightHom_inl, hz'1]; rfl
          · rw [Language.Hom.map_cons (liftSumHom g₁), liftSumHom_inl, hgc, List.map_nil,
              List.nil_append, hz'2]
        · rw [hgc, List.singleton_append] at h
          injection h with hbb' hrest
          subst b'
          obtain ⟨z', hz'1, hz'2⟩ := ihy z hrest
          refine ⟨Sum.inl c :: z', ?_, ?_⟩
          · rw [Language.Hom.map_cons (eraseRightHom γ Δ), eraseRightHom_inl, hz'1]; rfl
          · rw [Language.Hom.map_cons (liftSumHom g₁), liftSumHom_inl, hgc, List.map_singleton,
              List.singleton_append, hz'2]
        · simp [hgc] at hlen
    · rw [eraseRightHom_inr, List.nil_append] at h
      obtain ⟨z', hz'1, hz'2⟩ := ihy z h
      refine ⟨Sum.inr d :: z', ?_, ?_⟩
      · rw [Language.Hom.map_cons (eraseRightHom γ Δ), eraseRightHom_inr, List.nil_append, hz'1]
      · rw [Language.Hom.map_cons (liftSumHom g₁), liftSumHom_inr, List.singleton_append, hz'2]

/-! ### Proposition `prop1` (`main.tex:333`) -/

/-- Structural core of **Proposition `prop1`** (`main.tex:333-415`): for any full trio `ℱ`, every
language `L̂ ∈ T̂(ℱ ∧ NCM)` can be written as
`eraseRightHom (L''' ∩ { w | ∀ j, parikh w (inr (j, false)) = parikh w (inr (j, true)) })`
for some `m : ℕ` and some `L''' ∈ ℱ.mem (α ⊕ (Fin m × Bool))`. -/
theorem prop1_normal_form {ℱ : LanguageFamily} (hℱ : IsFullTrio ℱ)
    {α : Type} [Finite α] {L : Language α}
    (hL : L ∈ (trioClosure (interFamily ℱ ncmFamily)).mem α) :
    ∃ (m : ℕ) (L''' : Language (α ⊕ (Fin m × Bool))),
      L''' ∈ ℱ.mem (α ⊕ (Fin m × Bool)) ∧
      L = ({ w ∈ L''' | ∀ j : Fin m,
            parikh w (Sum.inr (j, false)) = parikh w (Sum.inr (j, true)) } :
          Language (α ⊕ (Fin m × Bool))).image (eraseRightHom α (Fin m × Bool)) := by
  rw [trioClosure_eq_nivatFamily, mem_nivatFamily_iff] at hL
  rcases hL with ⟨β, γ, hβ, hγ, L₀, R₁, g₁, g₂, hL₀, hR₁, hg₁, _, rfl⟩
  rcases mem_interFamily_iff.mp hL₀ with ⟨L₁, hL₁, L₂, hL₂, rfl⟩
  obtain ⟨m, R₂, hR₂, hL₂_eq⟩ := ncm_trace_char hL₂
  let Δ := Fin m × Bool
  let hβ_er : Language.Hom (β ⊕ Δ) β := eraseRightHom β Δ
  let hγ_er : Language.Hom (γ ⊕ Δ) γ := eraseRightHom γ Δ
  let hα_er : Language.Hom (α ⊕ Δ) α := eraseRightHom α Δ
  let g₁' : Language.Hom (γ ⊕ Δ) (β ⊕ Δ) := liftSumHom g₁
  let g₂' : Language.Hom (γ ⊕ Δ) (α ⊕ Δ) := liftSumHom g₂
  let L' : Language (β ⊕ Δ) := L₁.preimage hβ_er ⊓ R₂
  have hL'_mem : L' ∈ ℱ.mem (β ⊕ Δ) := hℱ.interReg (hℱ.invHom hL₁ hβ_er) hR₂
  let R₁' : Language (γ ⊕ Δ) := R₁.preimage hγ_er
  have hR₁'_reg : R₁'.IsRegular := IsRegular.preimage hγ_er hR₁
  let L''' : Language (α ⊕ Δ) := (L'.preimage g₁' ⊓ R₁').image g₂'
  have hL'''_mem : L''' ∈ ℱ.mem (α ⊕ Δ) :=
    isHomClosed_iff.mp hℱ.hom (hℱ.interReg (hℱ.invHom hL'_mem g₁') hR₁'_reg) g₂'
  refine ⟨m, L''', hL'''_mem, ?_⟩
  ext w
  simp only [Language.mem_image, Language.mem_inf, Language.mem_preimage]
  constructor
  · rintro ⟨z, ⟨⟨hzL₁, hzL₂⟩, hzR₁⟩, rfl⟩
    rw [hL₂_eq] at hzL₂
    rcases hzL₂ with ⟨y, ⟨hyR₂, hyBal⟩, hy_er⟩
    obtain ⟨z', hz'_er, hz'_lift⟩ := exists_lift_weakCoding_eraseRightHom hg₁ z y hy_er
    refine ⟨g₂' z', ⟨⟨z', ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩, ?_⟩, ?_⟩
    · change hβ_er (g₁' z') ∈ L₁
      rw [eraseRightHom_liftSumHom, hz'_er]
      exact hzL₁
    · change g₁' z' ∈ R₂
      rw [hz'_lift]; exact hyR₂
    · change hγ_er z' ∈ R₁
      rw [hz'_er]; exact hzR₁
    · intro j
      have h1 := parikh_liftSumHom_inr g₂ z' (j, false)
      have h2 := parikh_liftSumHom_inr g₂ z' (j, true)
      have h3 := parikh_liftSumHom_inr g₁ z' (j, false)
      have h4 := parikh_liftSumHom_inr g₁ z' (j, true)
      dsimp only [g₁', g₂'] at h1 h2 h3 h4 ⊢
      rw [h1, h2, ← h3, ← h4, hz'_lift]
      exact hyBal j
    · exact eraseRightHom_liftSumHom g₂ z' |>.trans (congrArg g₂ hz'_er)
  · rintro ⟨u, ⟨⟨z', ⟨⟨hz'L₁, hz'R₂⟩, hz'R₁⟩, rfl⟩, huBal⟩, rfl⟩
    refine ⟨hγ_er z', ⟨⟨?_, ?_⟩, hz'R₁⟩, (eraseRightHom_liftSumHom g₂ z').symm⟩
    · rw [← eraseRightHom_liftSumHom g₁ z']
      exact hz'L₁
    · rw [hL₂_eq]
      refine ⟨g₁' z', ⟨hz'R₂, fun j => ?_⟩, eraseRightHom_liftSumHom g₁ z'⟩
      have h1 := parikh_liftSumHom_inr g₁ z' (j, false)
      have h2 := parikh_liftSumHom_inr g₁ z' (j, true)
      have h3 := parikh_liftSumHom_inr g₂ z' (j, false)
      have h4 := parikh_liftSumHom_inr g₂ z' (j, true)
      dsimp only [g₁', g₂'] at h1 h2 h3 h4 huBal ⊢
      rw [h1, h2, ← h3, ← h4]
      exact huBal j

/-- **Proposition `prop1`** (`main.tex:333`): If `ℱ` is a semilinear full trio,
then `T̂(ℱ ∧ NCM) = Ĥ(ℱ ∧ NCM)` and this family is a semilinear full trio. -/
theorem prop1_trioClosure_inter_ncm {ℱ : LanguageFamily}
    (hsemi : IsSemilinearFamily ℱ) (htrio : IsFullTrio ℱ) :
    trioClosure (interFamily ℱ ncmFamily) = homClosure (interFamily ℱ ncmFamily) ∧
    IsFullTrio (trioClosure (interFamily ℱ ncmFamily)) ∧
    IsSemilinearFamily (trioClosure (interFamily ℱ ncmFamily)) := by
  have hTrio : IsFullTrio (trioClosure (interFamily ℱ ncmFamily)) :=
    isFullTrio_trioClosure (interFamily ℱ ncmFamily)
  have heq : trioClosure (interFamily ℱ ncmFamily) = homClosure (interFamily ℱ ncmFamily) := by
    refine le_antisymm ?_ (homClosure_le (le_trioClosure _) hTrio.hom)
    intro α _ L hL
    obtain ⟨m, L''', hL''', rfl⟩ := prop1_normal_form htrio hL
    let E : Language (α ⊕ (Fin m × Bool)) :=
      { w | ∀ j : Fin m, parikh w (Sum.inr (j, false)) = parikh w (Sum.inr (j, true)) }
    have hE_ncm : E ∈ ncmFamily.mem (α ⊕ (Fin m × Bool)) := eqPairCounts_mem_ncmFamily α m
    have hinter : L''' ⊓ E ∈ (interFamily ℱ ncmFamily).mem (α ⊕ (Fin m × Bool)) :=
      mem_interFamily_iff.mpr ⟨L''', hL''', E, hE_ncm, rfl⟩
    exact mem_homClosure_iff.mpr ⟨α ⊕ (Fin m × Bool), inferInstance, L''' ⊓ E,
      eraseRightHom α (Fin m × Bool), hinter, rfl⟩
  have hSemi : IsSemilinearFamily (trioClosure (interFamily ℱ ncmFamily)) := by
    rw [isSemilinearFamily_iff]
    intro α _ L hL
    obtain ⟨m, L''', hL''', rfl⟩ := prop1_normal_form htrio hL
    have hL'''_semi : IsSemilinearSet (parikhImage L''') :=
      isSemilinear_iff.mp (isSemilinearFamily_iff.mp hsemi _ L''' hL''')
    have hbal_semi : IsSemilinearSet
        { v : α ⊕ (Fin m × Bool) → ℕ |
            ∀ j : Fin m, v (Sum.inr (j, false)) = v (Sum.inr (j, true)) } := by
      have heqS : { v : α ⊕ (Fin m × Bool) → ℕ |
            ∀ j : Fin m, v (Sum.inr (j, false)) = v (Sum.inr (j, true)) } =
          ⋂ j ∈ (Finset.univ : Finset (Fin m)),
            { v : α ⊕ (Fin m × Bool) → ℕ |
                v (Sum.inr (j, false)) = v (Sum.inr (j, true)) } := by
        ext v; simp
      rw [heqS]
      refine IsSemilinearSet.biInter (Finset.finite_toSet _) fun j _ => ?_
      have := isSemilinearSet_setOfPred_eq
        (M := α ⊕ (Fin m × Bool) → ℕ) (N := ℕ) 0 0
        (Pi.evalAddMonoidHom (fun _ : α ⊕ (Fin m × Bool) => ℕ) (Sum.inr (j, false)))
        (Pi.evalAddMonoidHom (fun _ : α ⊕ (Fin m × Bool) => ℕ) (Sum.inr (j, true)))
      simpa using this
    let L4 : Language (α ⊕ (Fin m × Bool)) :=
      { w ∈ L''' | ∀ j : Fin m, parikh w (Sum.inr (j, false)) = parikh w (Sum.inr (j, true)) }
    have hL4_semi : IsSemilinear L4 := by
      refine isSemilinear_iff.mpr ?_
      have hpar : parikhImage L4 =
          parikhImage L''' ∩
            { v | ∀ j : Fin m, v (Sum.inr (j, false)) = v (Sum.inr (j, true)) } := by
        rw [Set.ext_iff]; intro v
        rw [mem_parikhImage, Set.mem_inter_iff, mem_parikhImage, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩; exact ⟨⟨w, hw1, rfl⟩, hw2⟩
        · rintro ⟨⟨w, hw1, rfl⟩, hw2⟩; exact ⟨w, ⟨hw1, hw2⟩, rfl⟩
      rw [hpar]
      exact hL'''_semi.inter hbal_semi
    exact hL4_semi.image_hom (eraseRightHom α (Fin m × Bool))
  exact ⟨heq, hTrio, hSemi⟩

/-! ### Proposition `fullAFL` (`main.tex:434`) & Proposition `fullAFLClosed` (`main.tex:443`) -/

/-- **Proposition `fullAFL`** (`main.tex:434`): If `ℱ` is a semilinear full
trio, then `F̂(ℱ ∧ NCM)` is semilinear (and a full AFL). -/
theorem prop_fullAFL_inter_ncm {ℱ : LanguageFamily}
    (hsemi : IsSemilinearFamily ℱ) (htrio : IsFullTrio ℱ) :
    IsSemilinearFamily (aflClosure (interFamily ℱ ncmFamily)) := by
  have h1 := prop1_trioClosure_inter_ncm hsemi htrio
  have h2 : IsSemilinearFamily (aflClosure (trioClosure (interFamily ℱ ncmFamily))) :=
    lemma2_aflClosure_semilinear h1.2.2 h1.2.1
  have hle : aflClosure (interFamily ℱ ncmFamily) ≤
      aflClosure (trioClosure (interFamily ℱ ncmFamily)) :=
    aflClosure_le ((le_trioClosure _).trans (le_aflClosure _)) (isFullAFL_aflClosure _)
  rw [isSemilinearFamily_iff] at h2 ⊢
  intro α _ L hL
  exact h2 α L (hle α hL)

/-- Iterative hierarchy `ℱ_0 = ℱ`, `ℱ_{n+1} = F̂(ℱ_n ∧ NCM)` (`main.tex:449`). -/
def iterAFLNcm (ℱ : LanguageFamily) : ℕ → LanguageFamily
  | 0 => ℱ
  | n + 1 => aflClosure (interFamily (iterAFLNcm ℱ n) ncmFamily)

theorem iterAFLNcm_le_succ (ℱ : LanguageFamily) (n : ℕ) :
    iterAFLNcm ℱ n ≤ iterAFLNcm ℱ (n + 1) := by
  intro α _ L hL
  have huniv : (⊤ : Language α) ∈ ncmFamily.mem α :=
    regFamily_le_ncmFamily α (mem_regFamily_iff.mpr IsRegular.top)
  have hinter : L ∈ (interFamily (iterAFLNcm ℱ n) ncmFamily).mem α :=
    mem_interFamily_iff.mpr ⟨L, hL, ⊤, huniv, by ext w; simp⟩
  exact le_aflClosure _ α hinter

theorem iterAFLNcm_mono (ℱ : LanguageFamily) {m n : ℕ} (h : m ≤ n) :
    iterAFLNcm ℱ m ≤ iterAFLNcm ℱ n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (iterAFLNcm_le_succ ℱ _)

theorem iterAFLNcm_isFullTrio {ℱ : LanguageFamily} (htrio : IsFullTrio ℱ) :
    ∀ n, IsFullTrio (iterAFLNcm ℱ n)
  | 0 => htrio
  | _ + 1 => (isFullAFL_aflClosure _).toIsFullTrio

theorem iterAFLNcm_isSemilinear {ℱ : LanguageFamily}
    (hsemi : IsSemilinearFamily ℱ) (htrio : IsFullTrio ℱ) :
    ∀ n, IsSemilinearFamily (iterAFLNcm ℱ n)
  | 0 => hsemi
  | n + 1 => prop_fullAFL_inter_ncm (iterAFLNcm_isSemilinear hsemi htrio n)
      (iterAFLNcm_isFullTrio htrio n)

/-- `F̂_NCM(ℱ)` equals the directed union `⨆ n, iterAFLNcm ℱ n` (`main.tex:448-450`). -/
theorem aflNcmClosure_eq_iSup_iterAFLNcm (ℱ : LanguageFamily) :
    aflNcmClosure ℱ = ⨆ n : ℕ, iterAFLNcm ℱ n := by
  let 𝒰 : LanguageFamily := ⨆ n : ℕ, iterAFLNcm ℱ n
  have hmem_U : ∀ {α : Type} [Finite α] {L : Language α},
      L ∈ 𝒰.mem α ↔ ∃ n : ℕ, L ∈ (iterAFLNcm ℱ n).mem α := by
    intro α _ L
    change L ∈ (sSup (Set.range (iterAFLNcm ℱ))).mem α ↔ _
    simp only [sSup, Set.mem_iUnion, Set.mem_range, exists_prop]
    exact ⟨fun ⟨_, ⟨n, rfl⟩, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨iterAFLNcm ℱ n, ⟨n, rfl⟩, h⟩⟩
  have hle_U : ℱ ≤ 𝒰 := fun α _ L hL => hmem_U.mpr ⟨0, hL⟩
  have hU_afl : IsFullAFL 𝒰 := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [isHomClosed_iff]
      intro α β _ _ L hL h
      rcases hmem_U.mp hL with ⟨n, hn⟩
      exact hmem_U.mpr ⟨n + 1,
        isHomClosed_iff.mp (isFullAFL_aflClosure _).hom (iterAFLNcm_le_succ ℱ n α hn) h⟩
    · intro α β _ _ L hL h
      rcases hmem_U.mp hL with ⟨n, hn⟩
      exact hmem_U.mpr ⟨n + 1, (isFullAFL_aflClosure _).invHom (iterAFLNcm_le_succ ℱ n β hn) h⟩
    · intro α _ L R hL hR
      rcases hmem_U.mp hL with ⟨n, hn⟩
      exact hmem_U.mpr ⟨n + 1, (isFullAFL_aflClosure _).interReg (iterAFLNcm_le_succ ℱ n α hn) hR⟩
    · intro α _ L₁ L₂ h₁ h₂
      rcases hmem_U.mp h₁ with ⟨n₁, hn₁⟩
      rcases hmem_U.mp h₂ with ⟨n₂, hn₂⟩
      let m := max n₁ n₂
      exact hmem_U.mpr ⟨m + 1, (isFullAFL_aflClosure _).union
        (iterAFLNcm_mono ℱ (Nat.le_succ_of_le (le_max_left n₁ n₂)) α hn₁)
        (iterAFLNcm_mono ℱ (Nat.le_succ_of_le (le_max_right n₁ n₂)) α hn₂)⟩
    · intro α _ L₁ L₂ h₁ h₂
      rcases hmem_U.mp h₁ with ⟨n₁, hn₁⟩
      rcases hmem_U.mp h₂ with ⟨n₂, hn₂⟩
      let m := max n₁ n₂
      exact hmem_U.mpr ⟨m + 1, (isFullAFL_aflClosure _).concat
        (iterAFLNcm_mono ℱ (Nat.le_succ_of_le (le_max_left n₁ n₂)) α hn₁)
        (iterAFLNcm_mono ℱ (Nat.le_succ_of_le (le_max_right n₁ n₂)) α hn₂)⟩
    · intro α _ L hL
      rcases hmem_U.mp hL with ⟨n, hn⟩
      exact hmem_U.mpr ⟨n + 1, (isFullAFL_aflClosure _).kstar (iterAFLNcm_le_succ ℱ n α hn)⟩
  have hU_ncm : interFamily 𝒰 ncmFamily ≤ 𝒰 := by
    intro α _ L hL
    rcases mem_interFamily_iff.mp hL with ⟨L₁, h₁, L₂, h₂, rfl⟩
    rcases hmem_U.mp h₁ with ⟨n, hn⟩
    exact hmem_U.mpr ⟨n + 1, le_aflClosure _ α (mem_interFamily_iff.mpr ⟨L₁, hn, L₂, h₂, rfl⟩)⟩
  refine le_antisymm (aflNcmClosure_le hle_U hU_afl hU_ncm) (iSup_le fun n => ?_)
  induction n with
  | zero => exact le_aflNcmClosure ℱ
  | succ n ih =>
    refine aflClosure_le ?_ (isFullAFL_aflNcmClosure ℱ)
    intro α _ L hL
    rcases mem_interFamily_iff.mp hL with ⟨L₁, h₁, L₂, h₂, rfl⟩
    exact aflNcmClosure_inter_ncm (ih α h₁) h₂

/-- **Proposition `fullAFLClosed`** (`main.tex:443`): If `ℱ` is a
semilinear full trio, then `F̂_NCM(ℱ)` is a semilinear full AFL. -/
theorem prop_fullAFLClosed {ℱ : LanguageFamily}
    (hsemi : IsSemilinearFamily ℱ) (htrio : IsFullTrio ℱ) :
    IsSemilinearFamily (aflNcmClosure ℱ) ∧ IsFullAFL (aflNcmClosure ℱ) := by
  refine ⟨?_, isFullAFL_aflNcmClosure ℱ⟩
  rw [isSemilinearFamily_iff, aflNcmClosure_eq_iSup_iterAFLNcm]
  intro α _ L hL
  change L ∈ (sSup (Set.range (iterAFLNcm ℱ))).mem α at hL
  simp only [sSup, Set.mem_iUnion, Set.mem_range, exists_prop] at hL
  rcases hL with ⟨_, ⟨n, rfl⟩, hn⟩
  exact isSemilinearFamily_iff.mp (iterAFLNcm_isSemilinear hsemi htrio n) α L hn

/-! ### Proposition (`main.tex:532`): Disjoint Proper Simple-Set Decomposition -/

/-- **Proposition (`main.tex:532`)**: Let `ℱ` be a semilinear full trio and `L ∈ ℱ.mem α` (with
alphabet enumeration `e : α ≃ Fin d`). There exists a finite representation `rs : SemilinearRep d`
of pairwise disjoint proper (simple) linear sets whose union is the Parikh image of `L`, such that
for every component `r ∈ rs`, the language `L_r = { w ∈ L | parikh w ∘ e.symm ∈ r.eval }` belongs
to `F̂_NCM(ℱ)` (and the languages `L_r` partition `L` into pairwise disjoint pieces). -/
theorem prop_disjoint_simple_decomp {ℱ : LanguageFamily}
    (hsemi : IsSemilinearFamily ℱ)
    {α : Type} [Finite α] {d : ℕ} (e : α ≃ Fin d) {L : Language α} (hL : L ∈ ℱ.mem α) :
    ∃ rs : SemilinearRep d,
      SemilinearRep.eval rs = { v : Fin d → ℕ | ∃ w ∈ L, v = fun j => parikh w (e.symm j) } ∧
      (∀ r ∈ rs, r.IsProper) ∧
      SemilinearRep.IsPairwiseDisjoint rs ∧
      (∀ r ∈ rs,
        ({ w ∈ L | (fun j => parikh w (e.symm j)) ∈ r.eval } : Language α) ∈
          (aflNcmClosure ℱ).mem α) ∧
      (rs.Pairwise fun r₁ r₂ =>
        Disjoint ({ w ∈ L | (fun j => parikh w (e.symm j)) ∈ r₁.eval } : Set (List α))
          ({ w ∈ L | (fun j => parikh w (e.symm j)) ∈ r₂.eval } : Set (List α))) ∧
      (∀ w : List α, w ∈ L ↔ ∃ r ∈ rs, w ∈ L ∧ (fun j => parikh w (e.symm j)) ∈ r.eval) := by
  let S : Set (Fin d → ℕ) := { v | ∃ w ∈ L, v = fun j => parikh w (e.symm j) }
  have hS_semi : IsSemilinearSet S := by
    have hL_semi : IsSemilinearSet (parikhImage L) :=
      isSemilinear_iff.mp (isSemilinearFamily_iff.mp hsemi α L hL)
    let φ : (α → ℕ) →+ (Fin d → ℕ) :=
      { toFun := fun v j => v (e.symm j)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hS_eq : S = φ '' parikhImage L := by
      ext v
      simp only [S, Set.mem_image, mem_parikhImage, Set.mem_ofPred_eq, φ, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk]
      exact ⟨fun ⟨w, hw, hv⟩ => ⟨parikh w, ⟨w, hw, rfl⟩, hv.symm⟩,
        fun ⟨_, ⟨w, hw, rfl⟩, hv⟩ => ⟨w, hw, hv.symm⟩⟩
    rw [hS_eq]
    exact hL_semi.image φ
  obtain ⟨rs, hrs_eval, hrs_prop, hrs_disj⟩ := isSemilinearSet_exists_disjoint_proper hS_semi
  refine ⟨rs, hrs_eval, hrs_prop, hrs_disj, ?_, ?_, ?_⟩
  · intro r _
    have hL_mem : L ∈ (aflNcmClosure ℱ).mem α := le_aflNcmClosure ℱ α hL
    have hpre_ncm : ({ w : List α | (fun j => parikh w (e.symm j)) ∈ r.eval } : Language α) ∈
        ncmFamily.mem α := preimage_parikh_linearRep_mem_ncmFamily e r
    exact aflNcmClosure_inter_ncm hL_mem hpre_ncm
  · exact (SemilinearRep.isPairwiseDisjoint_iff.mp hrs_disj).imp fun hdisj =>
      Set.disjoint_left.mpr fun w hw₁ hw₂ => by
        rw [Set.mem_ofPred_eq] at hw₁ hw₂
        exact Set.disjoint_left.mp hdisj hw₁.2 hw₂.2
  · intro w
    constructor
    · intro hw
      have hv : (fun j => parikh w (e.symm j)) ∈ S := ⟨w, hw, rfl⟩
      rw [← hrs_eval, SemilinearRep.mem_eval] at hv
      rcases hv with ⟨r, hr, hvr⟩
      exact ⟨r, hr, hw, hvr⟩
    · rintro ⟨_, _, hw, _⟩; exact hw

end Papers.arxiv_2212_01301
