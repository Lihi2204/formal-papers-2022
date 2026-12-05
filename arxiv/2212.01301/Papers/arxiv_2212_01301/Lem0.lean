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

public import Papers.arxiv_2212_01301.NCMTrace

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-!
# Lemma `lem0` (`main.tex:984`) and `NPCM` / `NPDA` Reductions

This module proves **Lemma `lem0`** (`main.tex:984`) for both reversal-bounded multicounter
machines (`lemma_lem0_ncm`) and pushdown automata with reversal-bounded counters
(`lemma_lem0_npcm`), together with the `NPCM` closure constructions (`npda_inter_ncm_mem_npcmFamily`
and `npcm_image_weakCoding`) used in Section 6 (`Proposition thm2`).
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata

/-! ### Prefix Padding Construction for Lemma `lem0` (`NCM`) -/

private def pairLang (α : Type) (m : ℕ) (j : Fin (m + 1)) : Language (α ⊕ Fin (2 * m + 2)) :=
  ({[Sum.inr ⟨2 * j.1, by omega⟩, Sum.inr ⟨2 * j.1 + 1, by omega⟩]} :
    Language (α ⊕ Fin (2 * m + 2)))∗

private theorem isRegular_pairLang (α : Type) (m : ℕ) (j : Fin (m + 1)) :
    (pairLang α m j).IsRegular := by
  have hmul : ({[Sum.inr ⟨2 * j.1, by omega⟩, Sum.inr ⟨2 * j.1 + 1, by omega⟩]} :
      Language (α ⊕ Fin (2 * m + 2))) =
      ({[Sum.inr ⟨2 * j.1, by omega⟩]} : Language (α ⊕ Fin (2 * m + 2))) *
      ({[Sum.inr ⟨2 * j.1 + 1, by omega⟩]} : Language (α ⊕ Fin (2 * m + 2))) := by
    ext w
    simp only [Language.mem_mul]
    constructor
    · rintro rfl; exact ⟨_, rfl, _, rfl, rfl⟩
    · rintro ⟨_, rfl, _, rfl, rfl⟩; rfl
  change ({[Sum.inr ⟨2 * j.1, by omega⟩, Sum.inr ⟨2 * j.1 + 1, by omega⟩]} :
    Language (α ⊕ Fin (2 * m + 2)))∗.IsRegular
  rw [hmul]
  exact IsRegular.kstar (Cslib.Language.IsRegular.mul (IsRegular.char _) (IsRegular.char _))

private def prefixLang (α : Type) (m : ℕ) : ℕ → Language (α ⊕ Fin (2 * m + 2))
  | 0 => 1
  | n + 1 => if h : n < m + 1 then pairLang α m ⟨n, h⟩ * prefixLang α m n else prefixLang α m n

private theorem isRegular_prefixLang (α : Type) (m : ℕ) (n : ℕ) :
    (prefixLang α m n).IsRegular := by
  induction n with
  | zero => exact IsRegular.one
  | succ n ih =>
    dsimp only [prefixLang]
    split_ifs with h
    · exact Cslib.Language.IsRegular.mul (isRegular_pairLang α m ⟨n, h⟩) ih
    · exact ih

/-- **Lemma `lem0` (`main.tex:984`) for `NCM`**: every `L ∈ ncmFamily` has `k ≥ 1` and a regular
language `R` over `α ⊕ Fin k` such that
`L = h_c({ w ∈ R | |w|_{c_1} = ⋯ = |w|_{c_k} })`. -/
theorem lemma_lem0_ncm {α : Type} [Finite α] {L : Language α} (hL : L ∈ ncmFamily.mem α) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (R : Language (α ⊕ Fin k)),
      R.IsRegular ∧
      L = ({ w ∈ R | ∀ i j : Fin k, parikh w (Sum.inr i) = parikh w (Sum.inr j) }).image
        (eraseRightHom α (Fin k)) := by
  obtain ⟨m, R₀, hR₀, rfl⟩ := ncm_trace_char hL
  let k : ℕ := 2 * m + 2
  let enc : Fin m × Bool → Fin k := fun ⟨j, b⟩ =>
    ⟨2 * j.1 + if b then 1 else 0, by have := j.2; cases b <;> simp <;> omega⟩
  have henc_inj : Function.Injective enc := by
    rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h
    have hv := congrArg Fin.val h
    simp only [enc] at hv
    cases b₁ <;> cases b₂ <;> simp at hv
    · exact Prod.ext (Fin.ext (by omega)) rfl
    · omega
    · omega
    · exact Prod.ext (Fin.ext (by omega)) rfl
  let emb : Language.Hom (α ⊕ (Fin m × Bool)) (α ⊕ Fin k) := Language.Hom.lift fun
    | Sum.inl a => [Sum.inl a]
    | Sum.inr p => [Sum.inr (enc p)]
  let R : Language (α ⊕ Fin k) := prefixLang α m (m + 1) * R₀.image emb
  have hR_reg : R.IsRegular :=
    Cslib.Language.IsRegular.mul (isRegular_prefixLang α m (m + 1)) (isRegular_image_hom hR₀ emb)
  have hemb_erase : ∀ w : List (α ⊕ (Fin m × Bool)),
      eraseRightHom α (Fin k) (emb w) = eraseRightHom α (Fin m × Bool) w := by
    intro w; induction w with
    | nil => simp
    | cons x w ih =>
      rw [Language.Hom.map_cons emb, Language.Hom.map_append, ih,
        Language.Hom.map_cons (eraseRightHom α (Fin m × Bool))]
      congr 1
      rcases x with a | p <;>
        simp [emb, Language.Hom.lift_eq_flatMap, eraseRightHom_inl, eraseRightHom_inr]
  have hemb_parikh : ∀ (w : List (α ⊕ (Fin m × Bool))) (p : Fin m × Bool),
      parikh (emb w) (Sum.inr (enc p)) = parikh w (Sum.inr p) := by
    intro w p; induction w with
    | nil => simp
    | cons x w ih =>
      rw [Language.Hom.map_cons emb, parikh_append, Pi.add_apply, ih, parikh_cons, Pi.add_apply]
      congr 1
      rcases x with a | p'
      · have h1 : (Sum.inr (enc p) : α ⊕ Fin k) ≠ Sum.inl a := by intro h; cases h
        have h2 : (Sum.inr p : α ⊕ (Fin m × Bool)) ≠ Sum.inl a := by intro h; cases h
        simp only [emb, Language.Hom.lift_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        rw [parikh_singleton_ne h1, parikh_singleton_ne h2]
      · simp only [emb, Language.Hom.lift_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        by_cases h : p' = p
        · subst h; rw [parikh_singleton_self, parikh_singleton_self]
        · have hne1 : (Sum.inr (enc p) : α ⊕ Fin k) ≠ Sum.inr (enc p') :=
            fun heq => h (henc_inj (Sum.inr.inj heq)).symm
          have hne2 : (Sum.inr p : α ⊕ (Fin m × Bool)) ≠ Sum.inr p' :=
            fun heq => h (Sum.inr.inj heq).symm
          rw [parikh_singleton_ne hne1, parikh_singleton_ne hne2]
  have hemb_dummy : ∀ (w : List (α ⊕ (Fin m × Bool))) (i : Fin k),
      2 * m ≤ i.1 → parikh (emb w) (Sum.inr i) = 0 := by
    intro w i hi; induction w with
    | nil => simp
    | cons x w ih =>
      rw [Language.Hom.map_cons emb, parikh_append, Pi.add_apply, ih, add_zero]
      rcases x with a | ⟨j, b⟩
      · have h1 : (Sum.inr i : α ⊕ Fin k) ≠ Sum.inl a := by intro h; cases h
        simp only [emb, Language.Hom.lift_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        exact parikh_singleton_ne h1
      · have hne : (Sum.inr i : α ⊕ Fin k) ≠ Sum.inr (enc (j, b)) := by
          intro h; have hv := congrArg Fin.val (Sum.inr.inj h)
          simp only [enc] at hv; cases b <;> simp at hv <;> omega
        simp only [emb, Language.Hom.lift_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        exact parikh_singleton_ne hne
  have hpref_props : ∀ (n : ℕ) (p : List (α ⊕ Fin k)), p ∈ prefixLang α m n →
      eraseRightHom α (Fin k) p = [] ∧
      ∀ j : Fin (m + 1),
        parikh p (Sum.inr ⟨2 * j.1, by omega⟩) = parikh p (Sum.inr ⟨2 * j.1 + 1, by omega⟩) := by
    intro n
    induction n with
    | zero =>
      intro p hp
      rw [show prefixLang α m 0 = 1 from rfl, Language.mem_one] at hp
      subst hp; exact ⟨by simp, fun _ => by simp⟩
    | succ n ih =>
      intro p hp
      dsimp only [prefixLang] at hp
      split_ifs at hp with hlt
      · rcases hp with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
        obtain ⟨her₂, heq₂⟩ := ih p₂ hp₂
        rcases Language.mem_kstar.mp hp₁ with ⟨S, rfl, hS⟩
        have hS_props : ∀ S : List (List (α ⊕ Fin k)),
            (∀ s ∈ S, s = [Sum.inr ⟨2 * n, by omega⟩, Sum.inr ⟨2 * n + 1, by omega⟩]) →
            eraseRightHom α (Fin k) S.flatten = [] ∧
            ∀ j : Fin (m + 1),
              parikh S.flatten (Sum.inr ⟨2 * j.1, by omega⟩) =
              parikh S.flatten (Sum.inr ⟨2 * j.1 + 1, by omega⟩) := by
          intro S
          induction S with
          | nil => intro _; exact ⟨by simp, fun _ => by simp⟩
          | cons s S ihS =>
            intro hS'
            have hs := hS' s List.mem_cons_self
            obtain ⟨h1, h2⟩ := ihS (fun x hx => hS' x (List.mem_cons_of_mem _ hx))
            subst hs
            refine ⟨?_, fun j => ?_⟩
            · rw [List.flatten_cons, Language.Hom.map_append, h1, List.append_nil]
              rw [Language.Hom.map_cons, eraseRightHom_inr, List.nil_append, eraseRightHom_inr]
            · rw [List.flatten_cons, parikh_append, Pi.add_apply, Pi.add_apply, h2 j]
              congr 1
              rw [parikh_cons, Pi.add_apply, Pi.add_apply]
              by_cases hjn : j.1 = n
              · have h0 : (Sum.inr ⟨2 * j.1, by omega⟩ : α ⊕ Fin k) =
                    Sum.inr ⟨2 * n, by omega⟩ := by congr 1; ext; dsimp only; omega
                have h1' : (Sum.inr ⟨2 * j.1 + 1, by omega⟩ : α ⊕ Fin k) =
                    Sum.inr ⟨2 * n + 1, by omega⟩ := by congr 1; ext; dsimp only; omega
                have hneA : (Sum.inr ⟨2 * n, by omega⟩ : α ⊕ Fin k) ≠
                    Sum.inr ⟨2 * n + 1, by omega⟩ := by
                  intro h; have := congrArg Fin.val (Sum.inr.inj h); simp at this
                rw [h0, h1', parikh_singleton_self, parikh_singleton_ne hneA,
                  parikh_singleton_ne hneA.symm, parikh_singleton_self]
              · have hne1 : (Sum.inr ⟨2 * j.1, by omega⟩ : α ⊕ Fin k) ≠
                    Sum.inr ⟨2 * n, by omega⟩ := by
                  intro h; have := congrArg Fin.val (Sum.inr.inj h); simp at this; omega
                have hne2 : (Sum.inr ⟨2 * j.1, by omega⟩ : α ⊕ Fin k) ≠
                    Sum.inr ⟨2 * n + 1, by omega⟩ := by
                  intro h; have := congrArg Fin.val (Sum.inr.inj h); simp at this; omega
                have hne3 : (Sum.inr ⟨2 * j.1 + 1, by omega⟩ : α ⊕ Fin k) ≠
                    Sum.inr ⟨2 * n, by omega⟩ := by
                  intro h; have := congrArg Fin.val (Sum.inr.inj h); simp at this; omega
                have hne4 : (Sum.inr ⟨2 * j.1 + 1, by omega⟩ : α ⊕ Fin k) ≠
                    Sum.inr ⟨2 * n + 1, by omega⟩ := by
                  intro h; have := congrArg Fin.val (Sum.inr.inj h); simp at this; omega
                rw [parikh_singleton_ne hne1, parikh_singleton_ne hne2,
                  parikh_singleton_ne hne3, parikh_singleton_ne hne4]
        obtain ⟨hS1, hS2⟩ := hS_props S fun s hs => Set.mem_singleton_iff.mp (hS s hs)
        refine ⟨by dsimp only; rw [Language.Hom.map_append, hS1, her₂, List.nil_append],
          fun j => ?_⟩
        dsimp only
        rw [parikh_append, Pi.add_apply, Pi.add_apply, hS2 j, heq₂ j]
      · exact ih p hp
  have hpref_build : ∀ (n : ℕ) (f : Fin (m + 1) → ℕ),
      ∃ p : List (α ⊕ Fin k), p ∈ prefixLang α m n ∧
        ∀ j : Fin (m + 1), ∀ b : Bool,
          parikh p (Sum.inr ⟨2 * j.1 + if b then 1 else 0,
              by have := j.2; cases b <;> simp <;> omega⟩) =
            if j.1 < n then f j else 0 := by
    intro n f
    induction n with
    | zero => exact ⟨[], by simp [prefixLang, Language.mem_one], fun _ _ => by simp⟩
    | succ n ih =>
      obtain ⟨p₂, hp₂, hpar₂⟩ := ih
      by_cases hlt : n < m + 1
      · simp only [prefixLang, hlt, ↓reduceDIte]
        let jn : Fin (m + 1) := ⟨n, hlt⟩
        let blk : List (α ⊕ Fin k) :=
          [Sum.inr ⟨2 * n, by omega⟩, Sum.inr ⟨2 * n + 1, by omega⟩]
        let p₁ : List (α ⊕ Fin k) := (List.replicate (f jn) blk).flatten
        have hp₁ : p₁ ∈ pairLang α m jn :=
          Language.mem_kstar.mpr ⟨List.replicate (f jn) blk, rfl, fun s hs => by
            rw [List.mem_replicate] at hs; exact hs.2⟩
        have hpar₁ : ∀ (j : Fin (m + 1)) (b : Bool),
            parikh p₁ (Sum.inr ⟨2 * j.1 + if b then 1 else 0,
              by have := j.2; cases b <;> simp <;> omega⟩) =
              if j.1 = n then f jn else 0 := by
          intro j b
          have hrep : ∀ t : ℕ, parikh (List.replicate t blk).flatten
              (Sum.inr ⟨2 * j.1 + if b then 1 else 0,
                by have := j.2; cases b <;> simp <;> omega⟩) =
              t * (if j.1 = n then 1 else 0) := by
            intro t; induction t with
            | zero => simp
            | succ t iht =>
              rw [List.replicate_succ, List.flatten_cons, parikh_append, Pi.add_apply, iht,
                Nat.succ_mul t]
              rw [Nat.add_comm (t * _)]
              congr 1
              dsimp only [blk]
              rw [parikh_cons, Pi.add_apply]
              by_cases hjn : j.1 = n
              · simp only [hjn, ↓reduceIte]
                cases b
                · have h0 : (Sum.inr ⟨2 * n + if false then 1 else 0,
                      by simp; omega⟩ : α ⊕ Fin k) = Sum.inr ⟨2 * n, by omega⟩ :=
                    congrArg Sum.inr (Fin.ext (by simp))
                  have hne : (Sum.inr ⟨2 * n, by omega⟩ : α ⊕ Fin k) ≠
                      Sum.inr ⟨2 * n + 1, by omega⟩ := by
                    intro h; have := congrArg Fin.val (Sum.inr.inj h); simp at this
                  rw [h0, parikh_singleton_self, parikh_singleton_ne hne]
                · have h1 : (Sum.inr ⟨2 * n + if true then 1 else 0,
                      by simp; omega⟩ : α ⊕ Fin k) =
                      Sum.inr ⟨2 * n + 1, by omega⟩ :=
                    congrArg Sum.inr (Fin.ext (by simp))
                  have hne : (Sum.inr ⟨2 * n + 1, by omega⟩ : α ⊕ Fin k) ≠
                      Sum.inr ⟨2 * n, by omega⟩ := by
                    intro h; have := congrArg Fin.val (Sum.inr.inj h); simp at this
                  rw [h1, parikh_singleton_ne hne, parikh_singleton_self]
              · simp only [hjn, ↓reduceIte]
                have hne1 : (Sum.inr ⟨2 * j.1 + if b then 1 else 0,
                      by have := j.2; cases b <;> simp <;> omega⟩ : α ⊕ Fin k) ≠
                    Sum.inr ⟨2 * n, by omega⟩ := by
                  intro h; have := congrArg Fin.val (Sum.inr.inj h)
                  cases b <;> simp at this <;> omega
                have hne2 : (Sum.inr ⟨2 * j.1 + if b then 1 else 0,
                      by have := j.2; cases b <;> simp <;> omega⟩ : α ⊕ Fin k) ≠
                    Sum.inr ⟨2 * n + 1, by omega⟩ := by
                  intro h; have := congrArg Fin.val (Sum.inr.inj h)
                  cases b <;> simp at this <;> omega
                rw [parikh_singleton_ne hne1, parikh_singleton_ne hne2]
          simpa [p₁] using hrep (f jn)
        refine ⟨p₁ ++ p₂, ⟨p₁, hp₁, p₂, hp₂, rfl⟩, fun j b => ?_⟩
        rw [parikh_append, Pi.add_apply, hpar₁ j b, hpar₂ j b]
        by_cases hjn : j.1 = n
        · have hj_eq : j = jn := Fin.ext hjn
          subst hj_eq; simp [jn]
        · have hiff : j.1 < n + 1 ↔ j.1 < n := by omega
          simp [hjn, hiff]
      · simp only [prefixLang, hlt, ↓reduceDIte]
        refine ⟨p₂, hp₂, fun j b => ?_⟩
        have hlt1 : j.1 < n := by have := j.2; omega
        have hlt2 : j.1 < n + 1 := by have := j.2; omega
        simp [hpar₂ j b, hlt1, hlt2]
  refine ⟨k, by omega, R, hR_reg, ?_⟩
  ext w
  change (∃ y, (y ∈ R₀ ∧ ∀ j : Fin m,
      parikh y (Sum.inr (j, false)) = parikh y (Sum.inr (j, true))) ∧
      eraseRightHom α (Fin m × Bool) y = w) ↔
    ∃ z, (z ∈ R ∧ ∀ i₁ i₂ : Fin k, parikh z (Sum.inr i₁) = parikh z (Sum.inr i₂)) ∧
      eraseRightHom α (Fin k) z = w
  constructor
  · rintro ⟨y, ⟨hyR₀, hbal⟩, rfl⟩
    let Mmax : ℕ := (Finset.univ : Finset (Fin m)).sup fun j => parikh y (Sum.inr (j, false))
    let f : Fin (m + 1) → ℕ := fun j =>
      if h : j.1 < m then Mmax - parikh y (Sum.inr (⟨j.1, h⟩, false)) else Mmax
    obtain ⟨p, hp, hpar_p⟩ := hpref_build (m + 1) f
    have hmemR : p ++ emb y ∈ R := Language.mem_mul.mpr ⟨p, hp, emb y, ⟨y, hyR₀, rfl⟩, rfl⟩
    refine ⟨p ++ emb y, ⟨hmemR, ?_⟩, ?_⟩
    · have hval : ∀ i : Fin k, parikh (p ++ emb y) (Sum.inr i) = Mmax := by
        intro i
        let j : Fin (m + 1) := ⟨i.1 / 2, by omega⟩
        let b : Bool := decide (i.1 % 2 = 1)
        have hjb_lt : 2 * j.1 + (if b then 1 else 0) < k := by
          have := j.2; cases b <;> simp <;> omega
        have hi_eq : i = ⟨2 * j.1 + if b then 1 else 0, hjb_lt⟩ := by
          ext; dsimp only [j, b]; split_ifs with h
          · have : i.1 % 2 = 1 := of_decide_eq_true h; omega
          · have : i.1 % 2 ≠ 1 := of_decide_eq_false (Bool.eq_false_iff.mpr h); omega
        rw [hi_eq, parikh_append, Pi.add_apply, hpar_p j b]
        simp only [j.2, ↓reduceIte]
        by_cases hjm : j.1 < m
        · have hsub : parikh (emb y) (Sum.inr ⟨2 * j.1 + if b then 1 else 0, hjb_lt⟩) =
              parikh y (Sum.inr (⟨j.1, hjm⟩, b)) := hemb_parikh y (⟨j.1, hjm⟩, b)
          rw [hsub]
          have hle : parikh y (Sum.inr (⟨j.1, hjm⟩, false)) ≤ Mmax :=
            Finset.le_sup (f := fun t : Fin m => parikh y (Sum.inr (t, false)))
              (Finset.mem_univ (⟨j.1, hjm⟩ : Fin m))
          have hcnt_b : parikh y (Sum.inr (⟨j.1, hjm⟩, b)) =
              parikh y (Sum.inr (⟨j.1, hjm⟩, false)) := by
            cases b
            · rfl
            · exact (hbal ⟨j.1, hjm⟩).symm
          simp only [f, hjm, ↓reduceDIte, hcnt_b]
          omega
        · have hge : 2 * m ≤ (⟨2 * j.1 + if b then 1 else 0, hjb_lt⟩ : Fin k).1 := by
            dsimp only; cases b <;> simp <;> omega
          rw [hemb_dummy y _ hge]
          simp [f, hjm]
      intro i₁ i₂; rw [hval i₁, hval i₂]
    · rw [Language.Hom.map_append, (hpref_props (m + 1) p hp).1, List.nil_append, hemb_erase]
  · rintro ⟨_, ⟨⟨p, hp, _, ⟨y, hyR₀, rfl⟩, rfl⟩, hall⟩, rfl⟩
    refine ⟨y, ⟨hyR₀, fun j => ?_⟩, ?_⟩
    · have hpeq := (hpref_props (m + 1) p hp).2 ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      have heq := hall ⟨2 * j.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩
      dsimp only at heq
      rw [parikh_append, Pi.add_apply, Pi.add_apply, hpeq] at heq
      have h0 : parikh (emb y) (Sum.inr ⟨2 * j.1, by omega⟩) = parikh y (Sum.inr (j, false)) :=
        hemb_parikh y (j, false)
      have h1 : parikh (emb y) (Sum.inr ⟨2 * j.1 + 1, by omega⟩) = parikh y (Sum.inr (j, true)) :=
        hemb_parikh y (j, true)
      rw [h0, h1] at heq
      exact Nat.add_left_cancel heq
    · dsimp only
      rw [Language.Hom.map_append, (hpref_props (m + 1) p hp).1, List.nil_append, hemb_erase]

/-! ### Elementary `NPDA` and `NPCM` Constructions -/

/-- `npcmFamily` (and in particular `npdaFamily`) is closed under weak codings `a ↦ (f a).toList`
via direct input relabeling of transition rules. -/
theorem npcm_image_weakCoding {α β : Type} {k : ℕ}
    {Q Γ : Type} (M : NPCM Q α Γ k) (f : α → Option β) :
    let h : Language.Hom α β := Language.Hom.lift fun a => (f a).toList
    ∃ M' : NPCM Q β Γ k, M'.language = M.language.image h := by
  intro h
  let mapRule (r : NPCMRule Q α Γ k) : NPCMRule Q β Γ k :=
    ⟨r.src, r.input.bind f, r.top, r.zeroTest, r.dst, r.push, r.ops⟩
  let M' : NPCM Q β Γ k :=
    { revBound := M.revBound
      initStack := M.initStack
      start := M.start
      accept := M.accept
      rules := M.rules.map mapRule }
  have hcomp : ∀ {c₁ c₂ : NPCMConfig Q Γ k} {w : List α},
      M.Steps c₁ w c₂ → M'.Steps c₁ (h w) c₂ := by
    intro c₁ c₂ w hst
    induction hst with
    | refl _ => rw [Language.Hom.map_nil]; exact .refl _
    | @step c₁ c_m c₂ inp w' h1 _ ih =>
      rcases h1 with ⟨r, hr, rest, hsrc, hinp, hstk, hz, hdst, hpush, hops⟩
      have hstep' : M'.Step c₁ (inp.bind f) c_m :=
        ⟨mapRule r, List.mem_map_of_mem hr, rest, hsrc, hinp ▸ rfl, hstk, hz, hdst, hpush, hops⟩
      have hmap : h (inp.toList ++ w') = (inp.bind f).toList ++ h w' := by
        cases inp with
        | none => simp
        | some a =>
          rw [Option.toList_some, List.singleton_append, Language.Hom.map_cons]
          simp [h, Language.Hom.lift_eq_flatMap]
      rw [hmap]
      exact .step hstep' ih
  have hsound : ∀ {c₁ c₂ : NPCMConfig Q Γ k} {u : List β},
      M'.Steps c₁ u c₂ → ∃ w : List α, h w = u ∧ M.Steps c₁ w c₂ := by
    intro c₁ c₂ u hst
    induction hst with
    | refl _ => exact ⟨[], by simp, .refl _⟩
    | @step c₁ c_m c₂ inp u' h1 _ ih =>
      rcases h1 with ⟨r', hr', rest, hsrc, hinp, hstk, hz, hdst, hpush, hops⟩
      rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
      rcases ih with ⟨w, rfl, hw⟩
      have hstepM : M.Step c₁ r.input c_m :=
        ⟨r, hr, rest, hsrc, rfl, hstk, hz, hdst, hpush, hops⟩
      refine ⟨r.input.toList ++ w, ?_, .step hstepM hw⟩
      rw [← hinp]
      cases hr_in : r.input with
      | none => simp [mapRule, hr_in]
      | some a =>
        rw [Option.toList_some, List.singleton_append, Language.Hom.map_cons]
        simp [h, Language.Hom.lift_eq_flatMap, mapRule, hr_in]
  refine ⟨M', ?_⟩
  ext u
  rw [NPCM.mem_language_iff]
  change (∃ c, M'.Steps M'.initConfig u c ∧ c.state ∈ M'.accept) ↔
    ∃ w ∈ M.language, h w = u
  constructor
  · rintro ⟨c, hst, hacc⟩
    obtain ⟨w, rfl, hw⟩ := hsound hst
    exact ⟨w, NPCM.mem_language_iff.mpr ⟨c, hw, hacc⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    rcases NPCM.mem_language_iff.mp hw with ⟨c, hst, hacc⟩
    exact ⟨c, hcomp hst, hacc⟩

/-- In particular, `npcmFamily` is closed under erasing auxiliary symbols via `eraseRightHom`. -/
theorem npcm_image_eraseRightHom {α β : Type} [Finite α] [Finite β] {L : Language (α ⊕ β)}
    (hL : L ∈ npcmFamily.mem (α ⊕ β)) :
    L.image (eraseRightHom α β) ∈ npcmFamily.mem α := by
  rcases mem_npcmFamily_iff.mp hL with ⟨Q, Γ, hQ, hΓ, k, M, rfl⟩
  let f : α ⊕ β → Option α := fun
    | Sum.inl a => some a
    | Sum.inr _ => none
  obtain ⟨M', hM'⟩ := npcm_image_weakCoding M f
  have hhom : ∀ w, (Language.Hom.lift fun x => (f x).toList) w = eraseRightHom α β w := by
    intro w
    induction w with
    | nil => simp
    | cons x w ih =>
      rw [Language.Hom.map_cons (Language.Hom.lift fun x => (f x).toList),
        Language.Hom.map_cons (eraseRightHom α β), ih]
      congr 1
      rcases x with a | b
      · simp [f, Language.Hom.lift_eq_flatMap, eraseRightHom_inl]
      · simp [f, Language.Hom.lift_eq_flatMap, eraseRightHom_inr]
  have heq : M'.language = M.language.image (eraseRightHom α β) := by
    rw [hM']
    ext w
    simp only [Language.mem_image, hhom]
  exact mem_npcmFamily_iff.mpr ⟨Q, Γ, hQ, hΓ, k, M', heq.symm⟩

/-- Product of an `NPDA` and an `NCM` is an `NPCM` (with a bottom-of-stack sentinel `none` so
the `NCM` can still execute `λ`-transitions after the `NPDA` empties its stack). -/
theorem npda_inter_ncm_mem_npcmFamily {α : Type} [Finite α] {L₁ L₂ : Language α}
    (h₁ : L₁ ∈ npdaFamily.mem α) (h₂ : L₂ ∈ ncmFamily.mem α) :
    L₁ ⊓ L₂ ∈ npcmFamily.mem α := by
  rcases mem_npdaFamily_iff.mp h₁ with ⟨Q₁, Γ₁, hQ₁, hΓ₁, P, rfl⟩
  rcases mem_ncmFamily_iff.mp h₂ with ⟨Q₂, hQ₂, k, M, rfl⟩
  classical
  have : Fintype Q₁ := Fintype.ofFinite Q₁
  have : Fintype Γ₁ := Fintype.ofFinite Γ₁
  have : Fintype Q₂ := Fintype.ofFinite Q₂
  have : Fintype α := Fintype.ofFinite α
  let Q := Option (Q₁ × Q₂)
  let Γ := Option Γ₁
  let bootRule : NPCMRule Q α Γ k :=
    ⟨none, none, none, fun _ => false, some (P.start, M.start), [some P.initStack, none],
      fun _ => .stay⟩
  let pdaEpsRules : List (NPCMRule Q α Γ k) :=
    P.rules.flatMap fun r =>
      if r.input = none then
        (Finset.univ : Finset (Q₂ × (Fin k → Bool))).toList.map fun ⟨q₂, z⟩ =>
          ⟨some (r.src, q₂), none, some r.top, z, some (r.dst, q₂), r.push.map some,
            fun _ => .stay⟩
      else []
  let ncmEpsRules : List (NPCMRule Q α Γ k) :=
    (Finset.univ : Finset (Q₁ × Γ × Q₂ × (Fin k → Bool) × Q₂ × (Fin k →
      CounterOp))).toList.filterMap
      fun ⟨q₁, g, q₂, z, q₂', ops⟩ =>
        if M.Tr q₂ none z q₂' ops then
          some ⟨some (q₁, q₂), none, g, z, some (q₁, q₂'), [g], ops⟩
        else none
  let syncRules : List (NPCMRule Q α Γ k) :=
    P.rules.flatMap fun r =>
      match r.input with
      | none => []
      | some a =>
        (Finset.univ : Finset (Q₂ × (Fin k → Bool) × Q₂ × (Fin k → CounterOp))).toList.filterMap
          fun ⟨q₂, z, q₂', ops⟩ =>
            if M.Tr q₂ (some a) z q₂' ops then
              some ⟨some (r.src, q₂), some a, some r.top, z, some (r.dst, q₂'), r.push.map some,
                ops⟩
            else none
  let C : NPCM Q α Γ k :=
    { revBound := M.revBound
      initStack := none
      start := none
      accept := { s | ∃ q₁ q₂, s = some (q₁, q₂) ∧ q₁ ∈ P.accept ∧ q₂ ∈ M.accept }
      rules := bootRule :: (pdaEpsRules ++ ncmEpsRules ++ syncRules) }
  have hmem_pda : ∀ r ∈ P.rules, r.input = none → ∀ q₂ z,
      (⟨some (r.src, q₂), none, some r.top, z, some (r.dst, q₂), r.push.map some,
        fun _ => .stay⟩ : NPCMRule Q α Γ k) ∈ C.rules := by
    intro r hr hinp q₂ z
    refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    rw [List.mem_flatMap]
    refine ⟨r, hr, ?_⟩
    simp only [hinp, ↓reduceIte, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
      Prod.exists]
    exact ⟨q₂, z, rfl⟩
  have hmem_ncm : ∀ q₁ g q₂ z q₂' ops, M.Tr q₂ none z q₂' ops →
      (⟨some (q₁, q₂), none, g, z, some (q₁, q₂'), [g], ops⟩ : NPCMRule Q α Γ k) ∈ C.rules := by
    intro q₁ g q₂ z q₂' ops htr
    refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    simp only [ncmEpsRules, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and,
      Prod.exists]
    exact ⟨q₁, g, q₂, z, q₂', ops, by simp [htr]⟩
  have hmem_sync : ∀ r ∈ P.rules, ∀ a, r.input = some a → ∀ q₂ z q₂' ops,
      M.Tr q₂ (some a) z q₂' ops →
      (⟨some (r.src, q₂), some a, some r.top, z, some (r.dst, q₂'), r.push.map some, ops⟩ :
        NPCMRule Q α Γ k) ∈ C.rules := by
    intro r hr a hinp q₂ z q₂' ops htr
    refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
    rw [List.mem_flatMap]
    refine ⟨r, hr, ?_⟩
    simp only [hinp, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and, Prod.exists]
    exact ⟨q₂, z, q₂', ops, by simp [htr]⟩
  -- Completeness: interleave `P.Steps` and `M.Steps` on equal word `w`.
  have hcomp : ∀ (w : List α) (cp₁ cp₂ : NPCMConfig Q₁ Γ₁ 0) (cm₁ cm₂ : NCMConfig Q₂ k),
      (∀ i, cm₁.rev i ≤ M.revBound) → P.Steps cp₁ w cp₂ → M.Steps cm₁ w cm₂ →
      C.Steps ⟨some (cp₁.state, cm₁.state), cp₁.stack.map some ++ [none], cm₁.cnt, cm₁.dir, cm₁.rev⟩
        w ⟨some (cp₂.state, cm₂.state), cp₂.stack.map some ++ [none], cm₂.cnt, cm₂.dir,
          cm₂.rev⟩ := by
    intro w cp₁ cp₂ cm₁ cm₂ hrev hP hM
    -- Induction on `hP`, inner induction on `hM` when `P` is waiting for `some a` or `[]`.
    have hM_eps : ∀ (cp : NPCMConfig Q₁ Γ₁ 0) {x₁ x₂ : NCMConfig Q₂ k} {z : List α},
        M.Steps x₁ z x₂ → z = [] →
        C.Steps ⟨some (cp.state, x₁.state), cp.stack.map some ++ [none], x₁.cnt, x₁.dir, x₁.rev⟩ []
          ⟨some (cp.state, x₂.state), cp.stack.map some ++ [none], x₂.cnt, x₂.dir, x₂.rev⟩ := by
      intro cp x₁ x₂ z hst
      induction hst with
      | refl _ => intro _; exact .refl _
      | @step x₁ x_m x₂ inpx zx hx1 _ ihx =>
        intro hzx
        cases inpx with
        | some _ => simp at hzx
        | none =>
          rcases hx1 with ⟨ops, htr, hops⟩
          have hne : cp.stack.map some ++ [none] ≠ [] := by simp
          rcases List.exists_cons_of_ne_nil hne with ⟨g, rest, hstk⟩
          have hstepC : C.Step ⟨some (cp.state, x₁.state), cp.stack.map some ++ [none],
              x₁.cnt, x₁.dir, x₁.rev⟩ none
              ⟨some (cp.state, x_m.state), cp.stack.map some ++ [none],
                x_m.cnt, x_m.dir, x_m.rev⟩ :=
            ⟨_, hmem_ncm cp.state g x₁.state _ x_m.state ops htr, rest, rfl, rfl, hstk, rfl,
              rfl, by rw [hstk]; rfl, hops⟩
          simpa only [Option.toList_none, List.nil_append] using
            NPCM.Steps.step hstepC (ihx (by simpa using hzx))
    induction hP generalizing cm₁ with
    | refl cp => exact hM_eps cp hM rfl
    | @step cp₁ cp_m cp₂ inpp wp hP1 _ ihP =>
      rcases hP1 with ⟨r, hr, rest, hsrc, hinp, hstk, _, hdst, hpush, _⟩
      cases inpp with
      | none =>
        have hstepC : C.Step ⟨some (cp₁.state, cm₁.state), cp₁.stack.map some ++ [none],
            cm₁.cnt, cm₁.dir, cm₁.rev⟩ none
            ⟨some (cp_m.state, cm₁.state), cp_m.stack.map some ++ [none],
              cm₁.cnt, cm₁.dir, cm₁.rev⟩ :=
          ⟨_, hmem_pda r hr hinp cm₁.state _, rest.map some ++ [none], by simp [hsrc], rfl,
            by rw [hstk]; simp, rfl, by simp [hdst],
            by rw [hpush, List.map_append, List.append_assoc], fun i => ⟨rfl, rfl, hrev i⟩⟩
        exact .step hstepC (ihP cm₁ hrev (by simpa using hM))
      | some a =>
        -- Advance `M` through leading `none`-steps until it consumes `some a`.
        have hM_to_a : ∀ {x₁ x₂ : NCMConfig Q₂ k} {z : List α},
            M.Steps x₁ z x₂ → z = a :: wp →
            ∃ x_pre x_post : NCMConfig Q₂ k,
              M.Steps x₁ [] x_pre ∧ M.Step x_pre (some a) x_post ∧ M.Steps x_post wp x₂ := by
          intro x₁ x₂ z hst
          induction hst with
          | refl _ => intro h; cases h
          | @step x₁ x_m x₂ inpx zx hx1 hx2 ihx =>
            intro hzx
            cases inpx with
            | none =>
              obtain ⟨xp, xq, h1, h2, h3⟩ := ihx (by simpa using hzx)
              exact ⟨xp, xq, by simpa using NCM.Steps.step hx1 h1, h2, h3⟩
            | some b =>
              simp only [Option.toList_some, List.singleton_append] at hzx
              injection hzx with hb hwp; subst hb; subst hwp
              exact ⟨x₁, x_m, .refl _, hx1, hx2⟩
        obtain ⟨cm_pre, cm_post, hM_pre, hM_a, hM_rest⟩ := hM_to_a hM rfl
        have hC_pre := hM_eps cp₁ hM_pre rfl
        rcases hM_a with ⟨ops, htrM, hops⟩
        have hstep_sync : C.Step ⟨some (cp₁.state, cm_pre.state), cp₁.stack.map some ++ [none],
            cm_pre.cnt, cm_pre.dir, cm_pre.rev⟩ (some a)
            ⟨some (cp_m.state, cm_post.state), cp_m.stack.map some ++ [none],
              cm_post.cnt, cm_post.dir, cm_post.rev⟩ :=
          ⟨_, hmem_sync r hr a hinp cm_pre.state _ cm_post.state ops htrM,
            rest.map some ++ [none], by simp [hsrc], rfl, by rw [hstk]; simp, rfl,
            by simp [hdst], by rw [hpush, List.map_append, List.append_assoc], hops⟩
        have hC_rest := ihP cm_post (fun i => (hops i).2.2) hM_rest
        simpa using hC_pre.trans (.step hstep_sync hC_rest)
  -- Soundness: project any run from `some (q₁, q₂)` with stack `stk.map some ++ [none]`.
  have hsound : ∀ {c₁ c₂ : NPCMConfig Q Γ k} {w : List α},
      C.Steps c₁ w c₂ →
      ∀ (q₁ : Q₁) (q₂ : Q₂) (stk : List Γ₁),
        c₁.state = some (q₁, q₂) → c₁.stack = stk.map some ++ [none] →
        ∃ (q₁' : Q₁) (q₂' : Q₂) (stk' : List Γ₁),
          c₂.state = some (q₁', q₂') ∧ c₂.stack = stk'.map some ++ [none] ∧
          P.Steps ⟨q₁, stk, 0, fun _ => .init, 0⟩ w ⟨q₁', stk', 0, fun _ => .init, 0⟩ ∧
          M.Steps ⟨q₂, c₁.cnt, c₁.dir, c₁.rev⟩ w ⟨q₂', c₂.cnt, c₂.dir, c₂.rev⟩ := by
    intro c₁ c₂ w hst
    induction hst with
    | refl c =>
      intro q₁ q₂ stk hs hstk
      exact ⟨q₁, q₂, stk, hs, hstk, .refl _, .refl _⟩
    | @step c₁ c_m c₂ inp w' h1 _ ih =>
      intro q₁ q₂ stk hs hstk
      rcases h1 with ⟨r, hr, rest, hsrc, hinp, hstk1, hz, hdst, hpush, hops⟩
      simp only [C, List.mem_cons, List.mem_append] at hr
      rcases hr with rfl | ((hr_pda | hr_ncm) | hr_sync)
      · rw [hs] at hsrc; cases hsrc
      · -- `pdaEpsRules`
        rw [List.mem_flatMap] at hr_pda
        rcases hr_pda with ⟨rp, hrp, hrp'⟩
        split_ifs at hrp' with hrp_in
        · simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
            Prod.exists] at hrp'
          rcases hrp' with ⟨q₂₀, z₀, rfl⟩
          rw [hs] at hsrc; injection hsrc with hq; rcases Prod.mk.inj hq with ⟨hsrcP, hq2⟩
          subst q₂₀
          rw [hstk] at hstk1
          cases stk with
          | nil => simp at hstk1
          | cons g₀ stk_rest =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at hstk1
            rcases hstk1 with ⟨htop, rfl⟩
            have hstk_m : c_m.stack = (rp.push ++ stk_rest).map some ++ [none] := by
              rw [hpush, List.map_append, List.append_assoc]
            obtain ⟨q₁', q₂', stk', hs2, hstk2, hP_rest, hM_rest⟩ :=
              ih rp.dst q₂ (rp.push ++ stk_rest) hdst hstk_m
            have hcm_eq : (⟨q₂, c_m.cnt, c_m.dir, c_m.rev⟩ : NCMConfig Q₂ k) =
                ⟨q₂, c₁.cnt, c₁.dir, c₁.rev⟩ := by
              ext i
              · rfl
              · exact (hops i).1
              · exact (Prod.mk.inj (hops i).2.1).1
              · exact (Prod.mk.inj (hops i).2.1).2
            have hstepP : P.Step ⟨q₁, g₀ :: stk_rest, 0, fun _ => .init, 0⟩ none
                ⟨rp.dst, rp.push ++ stk_rest, 0, fun _ => .init, 0⟩ :=
              ⟨rp, hrp, stk_rest, hsrcP, hrp_in, by rw [htop], funext fun i => i.elim0, rfl, rfl,
                fun i => i.elim0⟩
            rw [← hinp]
            exact ⟨q₁', q₂', stk', hs2, hstk2, .step hstepP hP_rest, hcm_eq ▸ hM_rest⟩
        · simp at hrp'
      · -- `ncmEpsRules`
        simp only [ncmEpsRules, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and,
          Prod.exists] at hr_ncm
        rcases hr_ncm with ⟨q₁₀, g₀, q₂₀, z₀, q₂', ops₀, h⟩
        split_ifs at h with htrM
        injection h with hr_eq; subst hr_eq
        rw [hs] at hsrc; injection hsrc with hq; rcases Prod.mk.inj hq with ⟨hq1, hq2⟩
        subst q₁₀; subst q₂₀
        have hstk_m : c_m.stack = stk.map some ++ [none] := by
          rw [hpush, List.singleton_append, ← hstk1, hstk]
        obtain ⟨q₁', q₂'', stk', hs2, hstk2, hP_rest, hM_rest⟩ := ih q₁ q₂' stk hdst hstk_m
        have hstepM : M.Step ⟨q₂, c₁.cnt, c₁.dir, c₁.rev⟩ none ⟨q₂', c_m.cnt, c_m.dir, c_m.rev⟩ :=
          ⟨ops₀, hz ▸ htrM, hops⟩
        rw [← hinp]
        exact ⟨q₁', q₂'', stk', hs2, hstk2, hP_rest, .step hstepM hM_rest⟩
      · -- `syncRules`
        rw [List.mem_flatMap] at hr_sync
        rcases hr_sync with ⟨rp, hrp, hrp'⟩
        cases hrp_in : rp.input with
        | none => simp [hrp_in] at hrp'
        | some a =>
          simp only [hrp_in, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and,
            Prod.exists] at hrp'
          rcases hrp' with ⟨q₂₀, z₀, q₂', ops₀, h⟩
          split_ifs at h with htrM
          injection h with hr_eq; subst hr_eq
          rw [hs] at hsrc; injection hsrc with hq; rcases Prod.mk.inj hq with ⟨hsrcP, hq2⟩
          subst q₂₀
          rw [hstk] at hstk1
          cases stk with
          | nil => simp at hstk1
          | cons g₀ stk_rest =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at hstk1
            rcases hstk1 with ⟨htop, rfl⟩
            have hstk_m : c_m.stack = (rp.push ++ stk_rest).map some ++ [none] := by
              rw [hpush, List.map_append, List.append_assoc]
            obtain ⟨q₁', q₂'', stk', hs2, hstk2, hP_rest, hM_rest⟩ :=
              ih rp.dst q₂' (rp.push ++ stk_rest) hdst hstk_m
            have hstepP : P.Step ⟨q₁, g₀ :: stk_rest, 0, fun _ => .init, 0⟩ (some a)
                ⟨rp.dst, rp.push ++ stk_rest, 0, fun _ => .init, 0⟩ :=
              ⟨rp, hrp, stk_rest, hsrcP, hrp_in, by rw [htop], funext fun i => i.elim0, rfl, rfl,
                fun i => i.elim0⟩
            have hstepM : M.Step ⟨q₂, c₁.cnt, c₁.dir, c₁.rev⟩ (some a)
                ⟨q₂', c_m.cnt, c_m.dir, c_m.rev⟩ :=
              ⟨ops₀, hz ▸ htrM, hops⟩
            rw [← hinp]
            exact ⟨q₁', q₂'', stk', hs2, hstk2, .step hstepP hP_rest, .step hstepM hM_rest⟩
  refine mem_npcmFamily_iff.mpr ⟨Q, Γ, inferInstance, inferInstance, k, C, ?_⟩
  ext w
  change (w ∈ P.language ∧ w ∈ M.language) ↔ w ∈ C.language
  rw [NPCM.mem_language_iff, NCM.mem_language_iff, NPCM.mem_language_iff]
  constructor
  · rintro ⟨⟨cp, hP, haccP⟩, ⟨cm, hM, haccM⟩⟩
    have hboot : C.Step C.initConfig none
        ⟨some (P.start, M.start), [some P.initStack, none], 0, fun _ => .init, 0⟩ :=
      ⟨bootRule, List.mem_cons_self, [], rfl, rfl, rfl, funext fun _ => rfl, rfl, rfl,
        fun _ => ⟨rfl, rfl, Nat.zero_le _⟩⟩
    have hrun := hcomp w P.initConfig cp M.initConfig cm (fun _ => Nat.zero_le _) hP hM
    exact ⟨⟨some (cp.state, cm.state), cp.stack.map some ++ [none], cm.cnt, cm.dir, cm.rev⟩,
      by simpa using .step hboot hrun, cp.state, cm.state, rfl, haccP, haccM⟩
  · rintro ⟨cEnd, hst, q₁', q₂', hacc_st, haccP, haccM⟩
    cases hst with
    | refl _ => cases hacc_st
    | @step _ c_m _ inp w' h1 h2 =>
      rcases h1 with ⟨r, hr, rest, hsrc, hinp, hstk1, _, hdst, hpush, hops⟩
      simp only [C, List.mem_cons, List.mem_append] at hr
      rcases hr with rfl | ((hr_pda | hr_ncm) | hr_sync)
      · injection hstk1 with _ hrest; subst hrest
        have hstk_m : c_m.stack = [P.initStack].map some ++ [none] := by rw [hpush]; rfl
        have hcm_init : (⟨M.start, c_m.cnt, c_m.dir, c_m.rev⟩ : NCMConfig Q₂ k) = M.initConfig := by
          ext i
          · rfl
          · exact (hops i).1
          · exact (Prod.mk.inj (hops i).2.1).1
          · exact (Prod.mk.inj (hops i).2.1).2
        obtain ⟨q₁'', q₂'', stk'', hs2, _, hP, hM⟩ := hsound h2 P.start M.start [P.initStack]
          hdst hstk_m
        rw [hacc_st] at hs2; injection hs2 with hq; rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
        rw [← hinp]
        exact ⟨⟨_, hP, haccP⟩, ⟨_, hcm_init ▸ hM, haccM⟩⟩
      · rw [List.mem_flatMap] at hr_pda
        rcases hr_pda with ⟨rp, _, hrp'⟩
        split_ifs at hrp'
        · simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
            Prod.exists] at hrp'
          rcases hrp' with ⟨_, _, rfl⟩; cases hsrc
        · simp at hrp'
      · simp only [ncmEpsRules, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and,
          Prod.exists] at hr_ncm
        rcases hr_ncm with ⟨_, _, _, _, _, _, h⟩
        split_ifs at h; injection h with hr_eq; subst hr_eq; cases hsrc
      · rw [List.mem_flatMap] at hr_sync
        rcases hr_sync with ⟨rp, _, hrp'⟩
        cases hrp_in : rp.input with
        | none => simp [hrp_in] at hrp'
        | some a =>
          simp only [hrp_in, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and,
            Prod.exists] at hrp'
          rcases hrp' with ⟨_, _, _, _, h⟩
          split_ifs at h; injection h with hr_eq; subst hr_eq; cases hsrc

/-- Pulling back an `NPDA` language along `eraseRightHom` yields an `NPDA` language (inserting
self-loops on `Sum.inr b` using a bottom-of-stack sentinel `none`). -/
private theorem npda_preimage_eraseRightHom {α β : Type} [Finite α] [Finite β]
    {L : Language α} (hL : L ∈ npdaFamily.mem α) :
    L.preimage (eraseRightHom α β) ∈ npdaFamily.mem (α ⊕ β) := by
  rcases mem_npdaFamily_iff.mp hL with ⟨Q, Γ, hQ, hΓ, P, rfl⟩
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have : Fintype Γ := Fintype.ofFinite Γ
  have : Fintype β := Fintype.ofFinite β
  let bootRule : NPCMRule (Option Q) (α ⊕ β) (Option Γ) 0 :=
    ⟨none, none, none, Fin.elim0, some P.start, [some P.initStack, none], Fin.elim0⟩
  let liftedRules : List (NPCMRule (Option Q) (α ⊕ β) (Option Γ) 0) :=
    P.rules.map fun r =>
      ⟨some r.src, r.input.map Sum.inl, some r.top, Fin.elim0, some r.dst, r.push.map some,
        Fin.elim0⟩
  let loopRules : List (NPCMRule (Option Q) (α ⊕ β) (Option Γ) 0) :=
    (Finset.univ : Finset (Q × β × Option Γ)).toList.map fun ⟨q, b, g⟩ =>
      ⟨some q, some (Sum.inr b), g, Fin.elim0, some q, [g], Fin.elim0⟩
  let P' : NPDA (Option Q) (α ⊕ β) (Option Γ) :=
    { revBound := 0
      initStack := none
      start := none
      accept := { s | ∃ q, s = some q ∧ q ∈ P.accept }
      rules := bootRule :: (liftedRules ++ loopRules) }
  have hcomp : ∀ (u : List (α ⊕ β)) (c₁ c₂ : NPCMConfig Q Γ 0),
      P.Steps c₁ (eraseRightHom α β u) c₂ →
      P'.Steps ⟨some c₁.state, c₁.stack.map some ++ [none], 0, fun _ => .init, 0⟩ u
        ⟨some c₂.state, c₂.stack.map some ++ [none], 0, fun _ => .init, 0⟩ := by
    intro u c₁ c₂ hP
    generalize hw : eraseRightHom α β u = w at hP
    induction hP generalizing u with
    | refl c =>
      induction u with
      | nil => exact .refl _
      | cons x u ihu =>
        rw [Language.Hom.map_cons] at hw
        rcases x with a | b
        · rw [eraseRightHom_inl] at hw; cases hw
        · rw [eraseRightHom_inr, List.nil_append] at hw
          have hne : c.stack.map some ++ [none] ≠ [] := by simp
          rcases List.exists_cons_of_ne_nil hne with ⟨g, rest, hstk⟩
          have hmem : (⟨some c.state, some (Sum.inr b), g, Fin.elim0, some c.state, [g],
              Fin.elim0⟩ : NPCMRule (Option Q) (α ⊕ β) (Option Γ) 0) ∈ P'.rules := by
            refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
            simp only [loopRules, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
              Prod.exists]
            exact ⟨c.state, b, g, rfl⟩
          have hstep' : P'.Step ⟨some c.state, c.stack.map some ++ [none], 0, fun _ => .init, 0⟩
              (some (Sum.inr b))
              ⟨some c.state, c.stack.map some ++ [none], 0, fun _ => .init, 0⟩ :=
            ⟨_, hmem, rest, rfl, rfl, hstk, funext fun i => i.elim0, rfl, by rw [hstk]; rfl,
              fun i => i.elim0⟩
          simpa only [Option.toList_some, List.singleton_append] using
            NPCM.Steps.step hstep' (ihu hw)
    | @step c₁ c_m c₂ inp w' h1 _ ih =>
      rcases h1 with ⟨r, hr, rest, hsrc, hinp, hstk, _, hdst, hpush, _⟩
      have hmem_lift : (⟨some r.src, r.input.map Sum.inl, some r.top, Fin.elim0, some r.dst,
          r.push.map some, Fin.elim0⟩ : NPCMRule (Option Q) (α ⊕ β) (Option Γ) 0) ∈ P'.rules :=
        List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hr))
      cases inp with
      | none =>
        have hstep' : P'.Step ⟨some c₁.state, c₁.stack.map some ++ [none], 0, fun _ => .init, 0⟩
            none ⟨some c_m.state, c_m.stack.map some ++ [none], 0, fun _ => .init, 0⟩ :=
          ⟨_, hmem_lift, rest.map some ++ [none], by simp [hsrc], by simp [hinp],
            by rw [hstk]; simp, funext fun i => i.elim0, by simp [hdst],
            by rw [hpush, List.map_append, List.append_assoc], fun i => i.elim0⟩
        exact .step hstep' (ih u (by simpa using hw))
      | some a =>
        -- Consume leading `Sum.inr b` symbols in `u`, then match `Sum.inl a`.
        induction u with
        | nil => simp at hw
        | cons x u ihu =>
          rw [Language.Hom.map_cons] at hw
          rcases x with a' | b
          · rw [eraseRightHom_inl] at hw
            simp only [Option.toList_some, List.singleton_append] at hw
            injection hw with ha hw'; subst a'
            have hstep' : P'.Step ⟨some c₁.state, c₁.stack.map some ++ [none], 0, fun _ => .init, 0⟩
                (some (Sum.inl a))
                ⟨some c_m.state, c_m.stack.map some ++ [none], 0, fun _ => .init, 0⟩ :=
              ⟨_, hmem_lift, rest.map some ++ [none], by simp [hsrc], by simp [hinp],
                by rw [hstk]; simp, funext fun i => i.elim0, by simp [hdst],
                by rw [hpush, List.map_append, List.append_assoc], fun i => i.elim0⟩
            simpa using NPCM.Steps.step hstep' (ih u hw')
          · rw [eraseRightHom_inr, List.nil_append] at hw
            have hne : c₁.stack.map some ++ [none] ≠ [] := by simp
            rcases List.exists_cons_of_ne_nil hne with ⟨g, rest', hstk'⟩
            have hmem : (⟨some c₁.state, some (Sum.inr b), g, Fin.elim0, some c₁.state, [g],
                Fin.elim0⟩ : NPCMRule (Option Q) (α ⊕ β) (Option Γ) 0) ∈ P'.rules := by
              refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
              simp only [loopRules, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
                Prod.exists]
              exact ⟨c₁.state, b, g, rfl⟩
            have hstep' : P'.Step ⟨some c₁.state, c₁.stack.map some ++ [none], 0, fun _ => .init,
              0⟩
                (some (Sum.inr b))
                ⟨some c₁.state, c₁.stack.map some ++ [none], 0, fun _ => .init, 0⟩ :=
              ⟨_, hmem, rest', rfl, rfl, hstk', funext fun i => i.elim0, rfl, by rw [hstk']; rfl,
                fun i => i.elim0⟩
            simpa only [Option.toList_some, List.singleton_append] using
              NPCM.Steps.step hstep' (ihu hw)
  have hsound : ∀ {c₁ c₂ : NPCMConfig (Option Q) (Option Γ) 0} {u : List (α ⊕ β)},
      P'.Steps c₁ u c₂ →
      ∀ (q : Q) (stk : List Γ),
        c₁.state = some q → c₁.stack = stk.map some ++ [none] →
        ∃ (q' : Q) (stk' : List Γ),
          c₂.state = some q' ∧
          P.Steps ⟨q, stk, 0, fun _ => .init, 0⟩ (eraseRightHom α β u)
            ⟨q', stk', 0, fun _ => .init, 0⟩ := by
    intro c₁ c₂ u hst
    induction hst with
    | refl _ => intro q stk hs _; exact ⟨q, stk, hs, by rw [Language.Hom.map_nil]; exact .refl _⟩
    | @step c₁ c_m c₂ inp u' h1 _ ih =>
      intro q stk hs hstk
      rcases h1 with ⟨r, hr, rest, hsrc, hinp, hstk1, _, hdst, hpush, _⟩
      simp only [P', List.mem_cons, List.mem_append] at hr
      rcases hr with rfl | (hr_lift | hr_loop)
      · rw [hs] at hsrc; cases hsrc
      · rcases List.mem_map.mp hr_lift with ⟨rp, hrp, rfl⟩
        rw [hs] at hsrc; injection hsrc with hsrcP
        rw [hstk] at hstk1
        cases stk with
        | nil => simp at hstk1
        | cons g₀ stk_rest =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at hstk1
          rcases hstk1 with ⟨htop, rfl⟩
          have hstk_m : c_m.stack = (rp.push ++ stk_rest).map some ++ [none] := by
            rw [hpush, List.map_append, List.append_assoc]
          obtain ⟨q', stk', hs2, hP_rest⟩ := ih rp.dst (rp.push ++ stk_rest) hdst hstk_m
          have hstepP : P.Step ⟨q, g₀ :: stk_rest, 0, fun _ => .init, 0⟩ rp.input
              ⟨rp.dst, rp.push ++ stk_rest, 0, fun _ => .init, 0⟩ :=
            ⟨rp, hrp, stk_rest, hsrcP, rfl, by rw [htop], funext fun i => i.elim0, rfl, rfl,
              fun i => i.elim0⟩
          rw [← hinp]
          have hmap : eraseRightHom α β ((rp.input.map Sum.inl).toList ++ u') =
              rp.input.toList ++ eraseRightHom α β u' := by
            cases rp.input with
            | none => simp
            | some a =>
              rw [Option.map_some, Option.toList_some, Option.toList_some,
                List.singleton_append, List.singleton_append, Language.Hom.map_cons,
                eraseRightHom_inl]
              rfl
          rw [hmap]
          exact ⟨q', stk', hs2, .step hstepP hP_rest⟩
      · simp only [loopRules, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
          Prod.exists] at hr_loop
        rcases hr_loop with ⟨q₀, b, g₀, rfl⟩
        rw [hs] at hsrc; injection hsrc with hq0; subst q₀
        have hstk_m : c_m.stack = stk.map some ++ [none] := by
          rw [hpush, List.singleton_append, ← hstk1, hstk]
        obtain ⟨q', stk', hs2, hP_rest⟩ := ih q stk hdst hstk_m
        rw [← hinp, Option.toList_some, List.singleton_append, Language.Hom.map_cons,
          eraseRightHom_inr, List.nil_append]
        exact ⟨q', stk', hs2, hP_rest⟩
  refine mem_npdaFamily_iff.mpr ⟨Option Q, Option Γ, inferInstance, inferInstance, P', ?_⟩
  ext u
  rw [Language.mem_preimage, NPCM.mem_language_iff, NPCM.mem_language_iff]
  constructor
  · rintro ⟨c, hst, hacc⟩
    have hboot : P'.Step P'.initConfig none
        ⟨some P.start, [some P.initStack, none], 0, fun _ => .init, 0⟩ :=
      ⟨bootRule, List.mem_cons_self, [], rfl, rfl, rfl, funext fun i => i.elim0, rfl, rfl,
        fun i => i.elim0⟩
    exact ⟨⟨some c.state, c.stack.map some ++ [none], 0, fun _ => .init, 0⟩,
      by simpa using NPCM.Steps.step hboot (hcomp u P.initConfig c hst), c.state, rfl, hacc⟩
  · rintro ⟨cEnd, hst, q', hq', hacc⟩
    cases hst with
    | refl _ => cases hq'
    | @step _ c_m _ inp u' h1 h2 =>
      rcases h1 with ⟨r, hr, rest, hsrc, hinp, hstk1, _, hdst, hpush, _⟩
      simp only [P', List.mem_cons, List.mem_append] at hr
      rcases hr with rfl | (hr_lift | hr_loop)
      · injection hstk1 with _ hrest; subst hrest
        have hstk_m : c_m.stack = [P.initStack].map some ++ [none] := by rw [hpush]; rfl
        obtain ⟨q'', stk'', hs2, hP⟩ := hsound h2 P.start [P.initStack] hdst hstk_m
        rw [hq'] at hs2; injection hs2 with hqq; subst q''
        rw [← hinp]
        have hinit : P.initConfig = ⟨P.start, [P.initStack], 0, fun _ => .init, 0⟩ := by
          ext <;> simp
        exact ⟨⟨q', stk'', 0, fun _ => .init, 0⟩, by simpa [bootRule, hinit] using hP, hacc⟩
      · rcases List.mem_map.mp hr_lift with ⟨_, _, rfl⟩; cases hsrc
      · simp only [loopRules, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
          Prod.exists] at hr_loop
        rcases hr_loop with ⟨_, _, _, rfl⟩; cases hsrc

/-- `npdaFamily` is closed under intersection with regular languages (DFA product). -/
theorem npda_interReg {α : Type} [Finite α] {L R : Language α}
    (hL : L ∈ npdaFamily.mem α) (hR : R.IsRegular) :
    L ⊓ R ∈ npdaFamily.mem α := by
  rcases mem_npdaFamily_iff.mp hL with ⟨Q, Γ, hQ, hΓ, P, rfl⟩
  obtain ⟨S, hS, dfa, hdfa⟩ := IsRegular.iff_dfa.mp hR
  classical
  have : Fintype S := Fintype.ofFinite S
  let rules' : List (NPCMRule (Q × S) α Γ 0) :=
    P.rules.flatMap fun r =>
      (Finset.univ : Finset S).toList.map fun s =>
        let s' := match r.input with | none => s | some a => dfa.tr s a
        ⟨(r.src, s), r.input, r.top, Fin.elim0, (r.dst, s'), r.push, Fin.elim0⟩
  let P' : NPDA (Q × S) α Γ :=
    { revBound := 0
      initStack := P.initStack
      start := (P.start, dfa.start)
      accept := { qs | qs.1 ∈ P.accept ∧ qs.2 ∈ dfa.accept }
      rules := rules' }
  have hiff : ∀ (w : List α) (c₁ c₂ : NPCMConfig Q Γ 0) (s₁ s₂ : S),
      P'.Steps ⟨(c₁.state, s₁), c₁.stack, 0, fun _ => .init, 0⟩ w
          ⟨(c₂.state, s₂), c₂.stack, 0, fun _ => .init, 0⟩ ↔
        P.Steps c₁ w c₂ ∧ dfa.mtr s₁ w = s₂ := by
    intro w c₁ c₂ s₁ s₂
    constructor
    · intro h
      generalize he1 :
        (⟨(c₁.state, s₁), c₁.stack, 0, fun _ => .init, 0⟩ : NPCMConfig (Q × S) Γ 0) = cfg₁ at h
      generalize he2 :
        (⟨(c₂.state, s₂), c₂.stack, 0, fun _ => .init, 0⟩ : NPCMConfig (Q × S) Γ 0) = cfg₂ at h
      induction h generalizing c₁ c₂ s₁ s₂ with
      | refl _ =>
        have hEq := he1.trans he2.symm
        rcases c₁ with ⟨q₁, stk₁, cnt₁, dir₁, rev₁⟩
        rcases c₂ with ⟨q₂, stk₂, cnt₂, dir₂, rev₂⟩
        simp only [NPCMConfig.mk.injEq, Prod.mk.injEq] at hEq
        obtain ⟨⟨rfl, rfl⟩, rfl, _, _, _⟩ := hEq
        have h0 : (⟨q₁, stk₁, cnt₁, dir₁, rev₁⟩ : NPCMConfig Q Γ 0) =
            ⟨q₁, stk₁, cnt₂, dir₂, rev₂⟩ :=
          NPCMConfig.ext rfl rfl (funext fun i => i.elim0) (funext fun i => i.elim0)
            (funext fun i => i.elim0)
        rw [h0]
        exact ⟨.refl _, FLTS.mtr_nil_eq⟩
      | @step cfg₁' cmid cend inp w' h1 _ ih =>
        subst he1; subst he2
        rcases h1 with ⟨r', hr', rest, hsrc, hinp, hstk, _, hdst, hpush, _⟩
        rw [List.mem_flatMap] at hr'
        rcases hr' with ⟨r, hr, hr_s⟩
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hr_s
        rcases hr_s with ⟨s₀, rfl⟩
        rcases Prod.mk.inj hsrc with ⟨hsrcP, hs0⟩
        subst s₀
        let cm : NPCMConfig Q Γ 0 := ⟨r.dst, cmid.stack, 0, fun _ => .init, 0⟩
        let sm := match r.input with | none => s₁ | some a => dfa.tr s₁ a
        have hcm : (⟨(cm.state, sm), cm.stack, 0, fun _ => .init, 0⟩ : NPCMConfig (Q × S) Γ 0) =
            cmid :=
          NPCMConfig.ext hdst.symm rfl (funext fun i => i.elim0) (funext fun i => i.elim0)
            (funext fun i => i.elim0)
        obtain ⟨hP, hS⟩ := ih cm c₂ sm s₂ hcm rfl
        have hstepP : P.Step c₁ inp cm :=
          ⟨r, hr, rest, hsrcP, hinp, hstk, funext fun i => i.elim0, rfl, hpush, fun i => i.elim0⟩
        refine ⟨.step hstepP hP, ?_⟩
        rw [← hinp]
        cases hr_in : r.input with
        | none => simpa [sm, hr_in] using hS
        | some a =>
          rw [Option.toList_some, FLTS.mtr_append_eq]
          have h1' : dfa.mtr s₁ [a] = dfa.tr s₁ a := by simp [FLTS.mtr]
          rw [h1']; simpa [sm, hr_in] using hS
    · rintro ⟨hP, hS⟩
      induction hP generalizing s₁ with
      | refl _ => rw [FLTS.mtr_nil_eq] at hS; subst hS; exact .refl _
      | @step c₁ c_m c₂ inp w' h1 _ ih =>
        rcases h1 with ⟨r, hr, rest, hsrc, hinp, hstk, _, hdst, hpush, _⟩
        let s_m := match r.input with | none => s₁ | some a => dfa.tr s₁ a
        have hmem : (⟨(r.src, s₁), r.input, r.top, Fin.elim0, (r.dst, s_m), r.push, Fin.elim0⟩ :
            NPCMRule (Q × S) α Γ 0) ∈ P'.rules := by
          rw [List.mem_flatMap]
          refine ⟨r, hr, ?_⟩
          simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
          exact ⟨s₁, rfl⟩
        have hstep' : P'.Step ⟨(c₁.state, s₁), c₁.stack, 0, fun _ => .init, 0⟩ inp
            ⟨(c_m.state, s_m), c_m.stack, 0, fun _ => .init, 0⟩ :=
          ⟨_, hmem, rest, by simp [hsrc], hinp, hstk, funext fun i => i.elim0, by simp [hdst],
            hpush, fun i => i.elim0⟩
        have hS' : dfa.mtr s_m w' = s₂ := by
          rw [← hinp] at hS
          cases hr_in : r.input with
          | none => simpa [s_m, hr_in] using hS
          | some a =>
            rw [hr_in, Option.toList_some, FLTS.mtr_append_eq] at hS
            have h1' : dfa.mtr s₁ [a] = dfa.tr s₁ a := by simp [FLTS.mtr]
            rw [h1'] at hS; simpa [s_m, hr_in] using hS
        exact .step hstep' (ih s_m hS')
  refine mem_npdaFamily_iff.mpr ⟨Q × S, Γ, inferInstance, hΓ, P', ?_⟩
  ext w
  rw [← hdfa]
  change (w ∈ P.language ∧ dfa.mtr dfa.start w ∈ dfa.accept) ↔ w ∈ P'.language
  rw [NPCM.mem_language_iff, NPCM.mem_language_iff]
  constructor
  · rintro ⟨⟨c, hst, hacc⟩, haccS⟩
    have hc : (⟨(c.state, dfa.mtr dfa.start w), c.stack, 0, fun _ => .init, 0⟩ :
        NPCMConfig (Q × S) Γ 0).state ∈ P'.accept := ⟨hacc, haccS⟩
    have hrun := (hiff w P.initConfig c dfa.start (dfa.mtr dfa.start w)).mpr ⟨hst, rfl⟩
    exact ⟨_, hrun, hc⟩
  · rintro ⟨c, hst, haccP, haccS⟩
    let c₀ : NPCMConfig Q Γ 0 := ⟨c.state.1, c.stack, 0, fun _ => .init, 0⟩
    have hc : (⟨(c₀.state, c.state.2), c₀.stack, 0, fun _ => .init, 0⟩ :
        NPCMConfig (Q × S) Γ 0) = c :=
      NPCMConfig.ext (Prod.ext rfl rfl) rfl (funext fun i => i.elim0) (funext fun i => i.elim0)
        (funext fun i => i.elim0)
    obtain ⟨hP, hS⟩ := (hiff w P.initConfig c₀ dfa.start c.state.2).mp (hc.symm ▸ hst)
    exact ⟨⟨c₀, hP, haccP⟩, hS ▸ haccS⟩

/-! ### Lemma `lem0` (`main.tex:984`) for `NPCM` -/

/-- **Lemma `lem0` (`main.tex:984`) for `NPCM`**: every `L ∈ npcmFamily` has `k ≥ 1` and an
`NPDA` language `R` over `α ⊕ Fin k` such that
`L = h_c({ w ∈ R | |w|_{c_1} = ⋯ = |w|_{c_k} })`. -/
theorem lemma_lem0_npcm {α : Type} [Finite α] {L : Language α} (hL : L ∈ npcmFamily.mem α) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (R : Language (α ⊕ Fin k)),
      R ∈ npdaFamily.mem (α ⊕ Fin k) ∧
      L = ({ w ∈ R | ∀ i j : Fin k, parikh w (Sum.inr i) = parikh w (Sum.inr j) }).image
        (eraseRightHom α (Fin k)) := by
  rcases mem_npcmFamily_iff.mp hL with ⟨Q, Γ, hQ, hΓ, kc, M, rfl⟩
  let m := M.rules.length
  let I := Fin m
  let h_in : Language.Hom I α := Language.Hom.lift fun idx => (M.rules[idx]).input.toList
  -- 1. Pure pushdown projection `P_idx` over rule-index alphabet `I`.
  let P_idx : NPDA Q I Γ :=
    { revBound := 0
      initStack := M.initStack
      start := M.start
      accept := M.accept
      rules := (List.finRange m).map fun idx =>
        let r := M.rules[idx]
        ⟨r.src, some idx, r.top, Fin.elim0, r.dst, r.push, Fin.elim0⟩ }
  -- 2. Pure counter projection `C_idx` over rule-index alphabet `I`.
  let C_idx : NCM Unit I kc :=
    { revBound := M.revBound
      start := ()
      accept := Set.univ
      Tr := fun _ inp z _ ops =>
        ∃ idx : I, inp = some idx ∧ (M.rules[idx]).zeroTest = z ∧ (M.rules[idx]).ops = ops }
  -- Step A: `M.language = (P_idx.language ⊓ C_idx.language).image h_in`.
  have hfactor : M.language = (P_idx.language ⊓ C_idx.language).image h_in := by
    have hcomp : ∀ {c₁ c₂ : NPCMConfig Q Γ kc} {w : List α},
        M.Steps c₁ w c₂ →
        ∃ σ : List I, h_in σ = w ∧
          P_idx.Steps ⟨c₁.state, c₁.stack, 0, fun _ => .init, 0⟩ σ
            ⟨c₂.state, c₂.stack, 0, fun _ => .init, 0⟩ ∧
          C_idx.Steps ⟨(), c₁.cnt, c₁.dir, c₁.rev⟩ σ ⟨(), c₂.cnt, c₂.dir, c₂.rev⟩ := by
      intro c₁ c₂ w hst
      induction hst with
      | refl _ => exact ⟨[], by simp, .refl _, .refl _⟩
      | @step c₁ c_m c₂ inp w' h1 _ ih =>
        rcases h1 with ⟨r, hr, rest, hsrc, hinp, hstk, hz, hdst, hpush, hops⟩
        obtain ⟨idx, hidx⟩ : ∃ idx : I, M.rules[idx] = r := by
          rcases List.getElem_of_mem hr with ⟨n, hn, hEq⟩
          exact ⟨⟨n, hn⟩, hEq⟩
        obtain ⟨σ, rfl, hP, hC⟩ := ih
        have hmemP : (⟨r.src, some idx, r.top, Fin.elim0, r.dst, r.push, Fin.elim0⟩ :
            NPCMRule Q I Γ 0) ∈ P_idx.rules :=
          List.mem_map.mpr ⟨idx, List.mem_finRange idx, by rw [hidx]⟩
        have hstepP : P_idx.Step ⟨c₁.state, c₁.stack, 0, fun _ => .init, 0⟩ (some idx)
            ⟨c_m.state, c_m.stack, 0, fun _ => .init, 0⟩ :=
          ⟨_, hmemP, rest, hsrc, rfl, hstk, funext fun i => i.elim0, hdst, hpush, fun i => i.elim0⟩
        have hstepC : C_idx.Step ⟨(), c₁.cnt, c₁.dir, c₁.rev⟩ (some idx)
            ⟨(), c_m.cnt, c_m.dir, c_m.rev⟩ :=
          ⟨r.ops, ⟨idx, rfl, hidx.symm ▸ hz, hidx.symm ▸ rfl⟩, hops⟩
        refine ⟨idx :: σ, ?_, .step hstepP hP, .step hstepC hC⟩
        rw [Language.Hom.map_cons]
        simp [h_in, Language.Hom.lift_eq_flatMap, hidx, hinp]
    have hsound : ∀ (σ : List I) (cp₁ cp₂ : NPCMConfig Q Γ 0) (cc₁ cc₂ : NCMConfig Unit kc),
        P_idx.Steps cp₁ σ cp₂ → C_idx.Steps cc₁ σ cc₂ →
        M.Steps ⟨cp₁.state, cp₁.stack, cc₁.cnt, cc₁.dir, cc₁.rev⟩ (h_in σ)
          ⟨cp₂.state, cp₂.stack, cc₂.cnt, cc₂.dir, cc₂.rev⟩ := by
      intro σ
      induction σ with
      | nil =>
        intro cp₁ cp₂ cc₁ cc₂ hP hC
        generalize hwP : ([] : List I) = wP at hP
        cases hP with
        | refl _ =>
          generalize hwC : ([] : List I) = wC at hC
          cases hC with
          | refl _ => rw [Language.Hom.map_nil]; exact .refl _
          | @step _ _ _ inp _ h1 _ =>
            rcases h1 with ⟨_, ⟨idx₀, hinp, _, _⟩, _⟩; subst hinp; simp at hwC
        | @step _ _ _ inp _ h1 _ =>
          rcases h1 with ⟨r, hr, _, _, hinp, _, _, _, _, _⟩
          rcases List.mem_map.mp hr with ⟨idx₀, _, rfl⟩; subst hinp; simp at hwP
      | cons idx σ ih =>
        intro cp₁ cp₂ cc₁ cc₂ hP hC
        generalize hwP : idx :: σ = wP at hP
        cases hP with
        | refl _ => cases hwP
        | @step _ cp_m _ inpp wp hP1 hP2 =>
          rcases hP1 with ⟨rp, hrp, rest, hsrc, hinpp, hstk, _, hdst, hpush, _⟩
          rcases List.mem_map.mp hrp with ⟨idx₁, _, rfl⟩
          subst hinpp
          simp only [Option.toList_some, List.singleton_append] at hwP
          injection hwP with hidx1 hwp; subst idx₁; subst wp
          generalize hwC : idx :: σ = wC at hC
          cases hC with
          | refl _ => cases hwC
          | @step _ cc_m _ inpc wc hC1 hC2 =>
            rcases hC1 with ⟨ops, ⟨idx₂, hinpc, hz, hops_eq⟩, hops⟩
            subst hinpc
            simp only [Option.toList_some, List.singleton_append] at hwC
            injection hwC with hidx2 hwc; subst idx₂; subst wc
            have hstepM : M.Step ⟨cp₁.state, cp₁.stack, cc₁.cnt, cc₁.dir, cc₁.rev⟩
                (M.rules[idx]).input ⟨cp_m.state, cp_m.stack, cc_m.cnt, cc_m.dir, cc_m.rev⟩ :=
              ⟨M.rules[idx], List.getElem_mem idx.2, rest, hsrc, rfl, hstk, hz, hdst, hpush,
                hops_eq ▸ hops⟩
            dsimp only
            simp only [Option.toList_some, List.singleton_append]
            rw [Language.Hom.map_cons]
            have hhead : h_in [idx] = (M.rules[idx]).input.toList := by
              simp [h_in, Language.Hom.lift_eq_flatMap]
            rw [hhead]
            exact .step hstepM (ih cp_m cp₂ cc_m cc₂ hP2 hC2)
    ext w
    change w ∈ M.language ↔ ∃ σ, (σ ∈ P_idx.language ∧ σ ∈ C_idx.language) ∧ h_in σ = w
    simp only [NPCM.mem_language_iff, NCM.mem_language_iff]
    constructor
    · rintro ⟨c, hst, hacc⟩
      obtain ⟨σ, rfl, hP, hC⟩ := hcomp hst
      exact ⟨σ, ⟨⟨_, hP, hacc⟩, ⟨_, hC, trivial⟩⟩, rfl⟩
    · rintro ⟨σ, ⟨⟨cp, hP, hacc⟩, ⟨cc, hC, _⟩⟩, rfl⟩
      exact ⟨⟨cp.state, cp.stack, cc.cnt, cc.dir, cc.rev⟩, hsound σ P_idx.initConfig cp
        C_idx.initConfig cc hP hC, hacc⟩
  -- Step B: Apply `lemma_lem0_ncm` to `C_idx.language`.
  have hC_ncm : C_idx.language ∈ ncmFamily.mem I :=
    mem_ncmFamily_iff.mpr ⟨Unit, inferInstance, kc, C_idx, rfl⟩
  obtain ⟨k, hk, R_reg, hR_reg, hC_eq⟩ := lemma_lem0_ncm hC_ncm
  -- Step C: Pull back `P_idx.language`, intersect with `R_reg`, and apply weak coding `g`.
  have hP_npda : P_idx.language ∈ npdaFamily.mem I :=
    mem_npdaFamily_iff.mpr ⟨Q, Γ, hQ, hΓ, P_idx, rfl⟩
  have hL₁ : P_idx.language.preimage (eraseRightHom I (Fin k)) ∈ npdaFamily.mem (I ⊕ Fin k) :=
    npda_preimage_eraseRightHom hP_npda
  have hL₂ : P_idx.language.preimage (eraseRightHom I (Fin k)) ⊓ R_reg ∈
      npdaFamily.mem (I ⊕ Fin k) := npda_interReg hL₁ hR_reg
  rcases mem_npdaFamily_iff.mp hL₂ with ⟨Q₂, Γ₂, hQ₂, hΓ₂, P₂, hP₂⟩
  let g_opt : I ⊕ Fin k → Option (α ⊕ Fin k)
    | Sum.inl idx => (M.rules[idx]).input.map Sum.inl
    | Sum.inr j => some (Sum.inr j)
  let g : Language.Hom (I ⊕ Fin k) (α ⊕ Fin k) := Language.Hom.lift fun x => (g_opt x).toList
  obtain ⟨P₃, hP₃⟩ := npcm_image_weakCoding P₂ g_opt
  have hP₃_mem : P₃.language ∈ npdaFamily.mem (α ⊕ Fin k) :=
    mem_npdaFamily_iff.mpr ⟨Q₂, Γ₂, hQ₂, hΓ₂, P₃, rfl⟩
  have hg_parikh : ∀ (y : List (I ⊕ Fin k)) (j : Fin k),
      parikh (g y) (Sum.inr j) = parikh y (Sum.inr j) := by
    intro y j; induction y with
    | nil => simp
    | cons x y ih =>
      rw [Language.Hom.map_cons g, parikh_append, Pi.add_apply, ih, parikh_cons, Pi.add_apply]
      congr 1
      rcases x with idx | j'
      · simp only [g, g_opt, Language.Hom.lift_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        have hne_rhs : (Sum.inr j : I ⊕ Fin k) ≠ Sum.inl idx := by intro h; cases h
        rw [parikh_singleton_ne hne_rhs]
        cases (M.rules[idx]).input with
        | none => simp
        | some a =>
          have hne_lhs : (Sum.inr j : α ⊕ Fin k) ≠ Sum.inl a := by intro h; cases h
          exact parikh_singleton_ne hne_lhs
      · simp only [g, g_opt, Language.Hom.lift_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, Option.toList_some]
        by_cases hj : j = j'
        · subst hj; rw [parikh_singleton_self, parikh_singleton_self]
        · have hne1 : (Sum.inr j : α ⊕ Fin k) ≠ Sum.inr j' := fun h => hj (Sum.inr.inj h)
          have hne2 : (Sum.inr j : I ⊕ Fin k) ≠ Sum.inr j' := fun h => hj (Sum.inr.inj h)
          rw [parikh_singleton_ne hne1, parikh_singleton_ne hne2]
  have hg_erase : ∀ y : List (I ⊕ Fin k),
      eraseRightHom α (Fin k) (g y) = h_in (eraseRightHom I (Fin k) y) := by
    intro y; induction y with
    | nil => simp
    | cons x y ih =>
      rw [Language.Hom.map_cons g, Language.Hom.map_append, ih,
        Language.Hom.map_cons (eraseRightHom I (Fin k)), Language.Hom.map_append]
      congr 1
      rcases x with idx | j
      · simp only [g, g_opt, h_in, Language.Hom.lift_eq_flatMap, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, eraseRightHom_inl]
        cases (M.rules[idx]).input with
        | none => simp
        | some a => simp [eraseRightHom_inl]
      · simp [g, g_opt, Language.Hom.lift_eq_flatMap, eraseRightHom_inr]
  refine ⟨k, hk, P₃.language, hP₃_mem, ?_⟩
  rw [hfactor, hP₃, ← hP₂]
  ext w
  change (∃ σ, (σ ∈ P_idx.language ∧ σ ∈ C_idx.language) ∧ h_in σ = w) ↔
    ∃ z, ((∃ y, (y ∈ P_idx.language.preimage (eraseRightHom I (Fin k)) ∧ y ∈ R_reg) ∧ g y = z) ∧
      ∀ i₁ i₂ : Fin k, parikh z (Sum.inr i₁) = parikh z (Sum.inr i₂)) ∧
      eraseRightHom α (Fin k) z = w
  constructor
  · rintro ⟨σ, ⟨hσP, hσC⟩, rfl⟩
    rw [hC_eq] at hσC
    rcases hσC with ⟨y, ⟨hyR, hybal⟩, rfl⟩
    refine ⟨g y, ⟨⟨y, ⟨?_, hyR⟩, rfl⟩, fun i₁ i₂ => ?_⟩, hg_erase y⟩
    · rw [Language.mem_preimage]; exact hσP
    · rw [hg_parikh, hg_parikh]; exact hybal i₁ i₂
  · rintro ⟨_, ⟨⟨y, ⟨hyP, hyR⟩, rfl⟩, hbal⟩, rfl⟩
    rw [Language.mem_preimage] at hyP
    refine ⟨eraseRightHom I (Fin k) y, ⟨hyP, ?_⟩, (hg_erase y).symm⟩
    rw [hC_eq]
    refine ⟨y, ⟨hyR, fun i₁ i₂ => ?_⟩, rfl⟩
    have := hbal i₁ i₂
    rwa [hg_parikh, hg_parikh] at this

end Papers.arxiv_2212_01301
