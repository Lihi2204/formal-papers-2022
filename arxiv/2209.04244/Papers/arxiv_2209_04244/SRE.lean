module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S Hitarth, M. Praveen, "WEX: Formal
   Specifications for Windows in Stream Processing", arXiv:2209.04244,
   https://arxiv.org/abs/2209.04244. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04244.KSLAClosure
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum

/-!
# Symbolic Regular Expressions (`SRE`) and Equivalence with `k`-SLA

This module formalizes Definition 3 (Symbolic Regular Expressions) and the expressive
equivalence between Symbolic Regular Expressions and `k`-Symbolic Lookback Automata from
Section 2 (`main.tex:416-434`) of arXiv:2209.04244.

## Main definitions

* `Papers.arxiv_2209_04244.SRE`: Syntax of symbolic regular expressions
  `R ::= φ | R + R | R ·_k R | R⁺`.
* `Papers.arxiv_2209_04244.SRE.language`: Semantics `L(R) ⊆ α*` over words of length
  `≥ k + 1` (with `star` interpreted as nonempty `k`-concatenation iteration `kPlusLang` so
  that every SRE language is a `k`-SLA language; see `README.md` `## Formalization Notes`).
* `Papers.arxiv_2209_04244.SRE.toKSLA`: Inductive translation from `SRE` to finite `k`-SLA.
* `Papers.arxiv_2209_04244.KSLA.toSRE`: State-elimination (McNaughton–Yamada) translation
  from finite `k`-SLA to `SRE`.

## Main results

* `Papers.arxiv_2209_04244.SRE.language_toKSLA`: `L(r.toKSLA) = L(r)`.
* `Papers.arxiv_2209_04244.KSLA.language_toSRE`: `L(S.toSRE) = L(S)`.
* `Papers.arxiv_2209_04244.sre_iff_ksla_expressive`: A language is definable by a finite
  `k`-SLA if and only if it is definable by a symbolic regular expression.
-/

public section

namespace Papers.arxiv_2209_04244

/-- Symbolic Regular Expressions (SRE) over a formula type `Ψ` (Definition 3,
`main.tex:418-423`). -/
inductive SRE (Ψ : Type*) where
  /-- Atomic guard formula `φ ∈ Ψ`. -/
  | atom : Ψ → SRE Ψ
  /-- Disjunction / union `R₁ + R₂`. -/
  | add : SRE Ψ → SRE Ψ → SRE Ψ
  /-- `k`-concatenation `R₁ ·_k R₂`. -/
  | kConcat : SRE Ψ → SRE Ψ → SRE Ψ
  /-- Nonempty iterated `k`-concatenation `R⁺` (Kleene iteration over `ℕ₊`). -/
  | star : SRE Ψ → SRE Ψ

namespace SRE

variable {α Ψ : Type*} {k : ℕ}

/-- Semantics `L(R)` of a symbolic regular expression over an alphabet theory `𝒜`
(`main.tex:424-429`, with `star` taking positive iterations `kPlusLang`). -/
def language (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) : SRE Ψ → Set (List α)
  | .atom φ => { w : List α | ∃ h : w.length = k + 1,
      𝒜.models (fun j : Fin (k + 1) ↦ w[j.val]'(by omega)) φ }
  | .add r₁ r₂ => r₁.language 𝒜 ∪ r₂.language 𝒜
  | .kConcat r₁ r₂ => kConcatLang k (r₁.language 𝒜) (r₂.language 𝒜)
  | .star r => kPlusLang k (r.language 𝒜)

/-- Every word in `r.language 𝒜` has length at least `k + 1`. -/
theorem length_ge_of_mem_language (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (r : SRE Ψ)
    {w : List α} (hw : w ∈ r.language 𝒜) : k + 1 ≤ w.length := by
  induction r generalizing w with
  | atom φ =>
    rcases hw with ⟨hlen, _⟩
    omega
  | add r₁ r₂ ih₁ ih₂ =>
    rcases hw with h₁ | h₂
    · exact ih₁ h₁
    · exact ih₂ h₂
  | kConcat r₁ r₂ _ _ =>
    rw [language, mem_kConcatLang_iff] at hw
    rcases hw with ⟨u, v, u', rfl, hu, _, hv, _, _⟩
    simp only [List.length_append, hv]
    have := List.length_pos_iff.mpr hu
    omega
  | star r ih =>
    rw [language, mem_kPlusLang_iff] at hw
    rcases hw with ⟨n, hn⟩
    cases n with
    | zero =>
      rw [kPowLang_zero] at hn
      exact ih hn
    | succ n =>
      rw [kPowLang_succ, mem_kConcatLang_iff] at hn
      rcases hn with ⟨u, v, u', rfl, hu, _, hv, _, _⟩
      simp only [List.length_append, hv]
      have := List.length_pos_iff.mpr hu
      omega

/-- State type of the `k`-SLA inductively constructed from an SRE `r`. -/
@[expose] def State : SRE Ψ → Type
  | .atom _ => Bool
  | .add r₁ r₂ => Option (State r₁ ⊕ State r₂)
  | .kConcat r₁ r₂ => Option (State r₁ ⊕ State r₂)
  | .star r => Option (State r)

/-- Every `SRE.State r` is finite. -/
noncomputable instance instFintypeState : ∀ r : SRE Ψ, Fintype (State r)
  | .atom _ => inferInstanceAs (Fintype Bool)
  | .add r₁ r₂ =>
    let _ := instFintypeState r₁
    let _ := instFintypeState r₂
    inferInstanceAs (Fintype (Option (State r₁ ⊕ State r₂)))
  | .kConcat r₁ r₂ =>
    let _ := instFintypeState r₁
    let _ := instFintypeState r₂
    inferInstanceAs (Fintype (Option (State r₁ ⊕ State r₂)))
  | .star r =>
    let _ := instFintypeState r
    inferInstanceAs (Fintype (Option (State r)))

/-- Translation from a symbolic regular expression `r` to an equivalent finite `k`-SLA
(`main.tex:431-433`). -/
noncomputable def toKSLA (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) :
    (r : SRE Ψ) → KSLA k 𝒜 (State r)
  | .atom φ => KSLA.ofGuard φ
  | .add r₁ r₂ => (r₁.toKSLA 𝒜).union (r₂.toKSLA 𝒜)
  | .kConcat r₁ r₂ => (r₁.toKSLA 𝒜).concat (r₂.toKSLA 𝒜)
  | .star r => (r.toKSLA 𝒜).kPlus

/-- `r.toKSLA 𝒜` accepts the exact same language as `r`. -/
theorem language_toKSLA (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (r : SRE Ψ) :
    (r.toKSLA 𝒜).language = r.language 𝒜 := by
  induction r with
  | atom φ => exact KSLA.language_ofGuard φ
  | add r₁ r₂ ih₁ ih₂ =>
    change ((r₁.toKSLA 𝒜).union (r₂.toKSLA 𝒜)).language = r₁.language 𝒜 ∪ r₂.language 𝒜
    rw [KSLA.language_union, ih₁, ih₂]
  | kConcat r₁ r₂ ih₁ ih₂ =>
    change ((r₁.toKSLA 𝒜).concat (r₂.toKSLA 𝒜)).language =
      kConcatLang k (r₁.language 𝒜) (r₂.language 𝒜)
    rw [KSLA.language_concat, ih₁, ih₂]
  | star r ih =>
    change (r.toKSLA 𝒜).kPlus.language = kPlusLang k (r.language 𝒜)
    rw [KSLA.language_kPlus, ih]

/-- Finite disjunction of a list of SREs. -/
def bigAdd (bot : Ψ) : List (SRE Ψ) → SRE Ψ
  | [] => .atom bot
  | r :: rs => .add r (bigAdd bot rs)

/-- Semantics of `bigAdd 𝒜.bot rs`. -/
theorem language_bigAdd (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (rs : List (SRE Ψ)) :
    (bigAdd 𝒜.bot rs).language 𝒜 = ⋃ r ∈ rs, r.language 𝒜 := by
  induction rs with
  | nil =>
    ext w
    simp [bigAdd, language, 𝒜.models_bot]
  | cons r rs ih =>
    ext w
    simp [bigAdd, language, ih]

end SRE

/-! ### State Elimination: `k`-SLA to `SRE` -/

namespace KSLA

variable {α Ψ Q : Type*} {k : ℕ} {𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ}

/-- Nonempty run from `p` to `q` along block list `bs` whose strictly intermediate states
(all states strictly between the endpoints `p` and `q`) belong to `I`. -/
def ReachableVia (S : KSLA k 𝒜 Q) (I : Set Q) :
    Q → List (Fin (k + 1) → α) → Q → Prop
  | _, [], _ => False
  | p, [b], q => 𝒜.models b (S.delta p q)
  | p, b :: b' :: bs, q =>
      ∃ r ∈ I, 𝒜.models b (S.delta p r) ∧ S.ReachableVia I r (b' :: bs) q

private lemma reachableVia_mono (S : KSLA k 𝒜 Q) {I J : Set Q} (hIJ : I ⊆ J)
    {p q : Q} {bs : List (Fin (k + 1) → α)} (h : S.ReachableVia I p bs q) :
    S.ReachableVia J p bs q := by
  induction bs generalizing p with
  | nil => exact h
  | cons b bs ih =>
    cases bs with
    | nil => exact h
    | cons b' bs' =>
      rcases h with ⟨r, hrI, hb, hrest⟩
      exact ⟨r, hIJ hrI, hb, ih hrest⟩

private lemma reachableVia_append (S : KSLA k 𝒜 Q) {I : Set Q} {p r q : Q}
    (hr : r ∈ I) {bs₁ bs₂ : List (Fin (k + 1) → α)}
    (h₁ : S.ReachableVia I p bs₁ r) (h₂ : S.ReachableVia I r bs₂ q) :
    S.ReachableVia I p (bs₁ ++ bs₂) q := by
  induction bs₁ generalizing p with
  | nil => exact False.elim h₁
  | cons b₁ bs₁ ih =>
    cases bs₁ with
    | nil =>
      cases bs₂ with
      | nil => exact False.elim h₂
      | cons b₂ bs₂ =>
        exact ⟨r, hr, h₁, h₂⟩
    | cons b₁' bs₁' =>
      rcases h₁ with ⟨m, hmI, hb₁, hrest⟩
      exact ⟨m, hmI, hb₁, ih hrest⟩

private lemma reachableVia_univ_iff (S : KSLA k 𝒜 Q) (p q : Q)
    (bs : List (Fin (k + 1) → α)) :
    S.ReachableVia Set.univ p bs q ↔ bs ≠ [] ∧ S.Reachable p bs q := by
  induction bs generalizing p with
  | nil => simp [ReachableVia]
  | cons b bs ih =>
    cases bs with
    | nil => simp [ReachableVia]
    | cons b' bs' =>
      rw [ReachableVia, reachable_cons]
      constructor
      · rintro ⟨r, _, hb, hrest⟩
        exact ⟨List.cons_ne_nil _ _, r, hb, ((ih r).mp hrest).2⟩
      · rintro ⟨_, r, hb, hrest⟩
        exact ⟨r, Set.mem_univ _, hb, (ih r).mpr ⟨List.cons_ne_nil _ _, hrest⟩⟩

private lemma reachableVia_insert_split (S : KSLA k 𝒜 Q) (I : Set Q) (r : Q) :
    ∀ (bs : List (Fin (k + 1) → α)) (p q : Q),
      S.ReachableVia (insert r I) p bs q →
      S.ReachableVia I p bs q ∨
        ∃ bs₁ bs₂, bs = bs₁ ++ bs₂ ∧
          S.ReachableVia I p bs₁ r ∧
          (S.ReachableVia I r bs₂ q ∨
            ∃ bsMid bs₃, bs₂ = bsMid ++ bs₃ ∧
              S.ReachableVia (insert r I) r bsMid r ∧ S.ReachableVia I r bs₃ q) := by
  intro bs
  induction bs with
  | nil => intro _ _ h; exact False.elim h
  | cons b bs ih =>
    intro p q h
    cases bs with
    | nil => exact Or.inl h
    | cons b' bs' =>
      rcases h with ⟨m, hm, hb, hrest⟩
      rcases hm with rfl | hmI
      · rcases ih m q hrest with hI | ⟨bs₁, bs₂, hEq, h1, h2⟩
        · exact Or.inr ⟨[b], b' :: bs', rfl, hb, Or.inl hI⟩
        · refine Or.inr ⟨[b], bs₁ ++ bs₂, by rw [← hEq]; rfl, hb, ?_⟩
          rcases h2 with h2I | ⟨bsMid, bs₃, rfl, hMid, h3⟩
          · exact Or.inr ⟨bs₁, bs₂, rfl,
              S.reachableVia_mono (Set.subset_insert m I) h1, h2I⟩
          · exact Or.inr ⟨bs₁ ++ bsMid, bs₃, (List.append_assoc _ _ _).symm,
              S.reachableVia_append (Set.mem_insert m I)
                (S.reachableVia_mono (Set.subset_insert m I) h1) hMid, h3⟩
      · rcases ih m q hrest with hI | ⟨bs₁, bs₂, hEq, h1, h2⟩
        · exact Or.inl ⟨m, hmI, hb, hI⟩
        · cases bs₁ with
          | nil => exact False.elim h1
          | cons b₁ bs₁' =>
            exact Or.inr ⟨b :: b₁ :: bs₁', bs₂, by simp [hEq], ⟨m, hmI, hb, h1⟩, h2⟩

private lemma reachableVia_ne_nil (S : KSLA k 𝒜 Q) {I : Set Q} {p q : Q}
    {bs : List (Fin (k + 1) → α)} (h : S.ReachableVia I p bs q) : bs ≠ [] := by
  cases bs with
  | nil => exact False.elim h
  | cons _ _ => exact List.cons_ne_nil _ _

/-- McNaughton–Yamada state elimination SRE for nonempty paths from `p` to `q` whose strictly
intermediate states lie in the list `l` (`main.tex:431-433`). -/
def pathSRE (S : KSLA k 𝒜 Q) : List Q → Q → Q → SRE Ψ
  | [], p, q => .atom (S.delta p q)
  | r :: rest, p, q =>
      let rpq := S.pathSRE rest p q
      let rpr := S.pathSRE rest p r
      let rrr := S.pathSRE rest r r
      let rrq := S.pathSRE rest r q
      .add rpq (.add (.kConcat rpr rrq) (.kConcat (.kConcat rpr (.star rrr)) rrq))

private lemma mem_language_pathSRE_iff (S : KSLA k 𝒜 Q) (l : List Q) (p q : Q) (w : List α) :
    w ∈ (S.pathSRE l p q).language 𝒜 ↔
      k + 1 ≤ w.length ∧ S.ReachableVia { x | x ∈ l } p (blockList k w) q := by
  induction l generalizing p q w with
  | nil =>
    simp only [pathSRE, SRE.language, List.not_mem_nil, Set.ofPred_false, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hlen, hmod⟩
      refine ⟨by omega, ?_⟩
      rw [blockList_of_length_eq hlen]
      exact hmod
    · rintro ⟨hlen, hr⟩
      have hne : blockList k w ≠ [] := (blockList_ne_nil_iff k w).mpr hlen
      rcases List.exists_cons_of_ne_nil hne with ⟨b, bs, hbs⟩
      rw [hbs] at hr
      cases bs with
      | nil =>
        have hwlen : w.length = k + 1 := by
          have := congr_arg List.length hbs
          simp only [length_blockList, List.length_singleton] at this
          omega
        refine ⟨hwlen, ?_⟩
        rw [blockList_of_length_eq hwlen] at hbs
        have hb_eq : b = fun j : Fin (k + 1) ↦ w[j.val]'(by omega) :=
          (List.cons.inj hbs).1.symm
        simpa [ReachableVia, hb_eq] using hr
      | cons b' bs' =>
        rcases hr with ⟨_, hm, _, _⟩
        exact False.elim hm
  | cons r rest ih =>
    let I : Set Q := { x | x ∈ rest }
    have hset : { x | x ∈ r :: rest } = insert r I := by
      ext x; simp [I]
    rw [hset]
    have hstar_to_reach : ∀ w' : List α,
        w' ∈ (SRE.star (S.pathSRE rest r r)).language 𝒜 →
        S.ReachableVia (insert r I) r (blockList k w') r := by
      intro w' hw'
      rw [SRE.language, mem_kPlusLang_iff] at hw'
      rcases hw' with ⟨n, hn⟩
      induction n generalizing w' with
      | zero =>
        rw [kPowLang_zero] at hn
        exact S.reachableVia_mono (Set.subset_insert r I) ((ih r r w').mp hn).2
      | succ n ihn =>
        rw [kPowLang_succ, mem_kConcatLang_iff] at hn
        rcases hn with ⟨u, v, u', rfl, _, _, hv, h1, h2⟩
        rw [blockList_kConcat u v u' hv]
        exact S.reachableVia_append (Set.mem_insert r I) (ihn _ h1)
          (S.reachableVia_mono (Set.subset_insert r I) ((ih r r _).mp h2).2)
    have hreach_to_star : ∀ n (w' : List α), w'.length = n → k + 1 ≤ w'.length →
        S.ReachableVia (insert r I) r (blockList k w') r →
        w' ∈ (SRE.star (S.pathSRE rest r r)).language 𝒜 := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ihn =>
        intro w' rfl hlen hr
        rcases reachableVia_insert_split S I r (blockList k w') r r hr with
          hI | ⟨bs₁, bs₂, hsplit, h1, h2⟩
        · exact subset_kPlusLang k _ ((ih r r w').mpr ⟨hlen, hI⟩)
        · have hbs₁ : bs₁ ≠ [] := S.reachableVia_ne_nil h1
          have hbs₂ : bs₂ ≠ [] := by
            rcases h2 with h2I | ⟨bsMid, bs₃, rfl, hMid, _⟩
            · exact S.reachableVia_ne_nil h2I
            · intro h0
              exact S.reachableVia_ne_nil hMid (List.append_eq_nil_iff.mp h0).1
          obtain ⟨u, v, u', hw_eq, hu, hu', hv, hbuv, hbvu'⟩ :=
            exists_kConcat_split_of_blockList_eq hbs₁ hbs₂ hsplit
          have hmem1 : u ++ v ∈ (S.pathSRE rest r r).language 𝒜 := (ih r r (u ++ v)).mpr
            ⟨by simp only [List.length_append, hv]; have := List.length_pos_iff.mpr hu; omega,
              hbuv ▸ h1⟩
          have hlt : (v ++ u').length < w'.length := by
            rw [hw_eq]; simp only [List.length_append]
            have := List.length_pos_iff.mpr hu; omega
          have hlen2 : k + 1 ≤ (v ++ u').length := by
            simp only [List.length_append, hv]; have := List.length_pos_iff.mpr hu'; omega
          have hreach2 : S.ReachableVia (insert r I) r (blockList k (v ++ u')) r := by
            rw [hbvu']
            rcases h2 with h2I | ⟨bsMid, bs₃, rfl, hMid, h3⟩
            · exact S.reachableVia_mono (Set.subset_insert r I) h2I
            · exact S.reachableVia_append (Set.mem_insert r I) hMid
                (S.reachableVia_mono (Set.subset_insert r I) h3)
          have hmem2 := ihn (v ++ u').length hlt (v ++ u') rfl hlen2 hreach2
          exact kConcatLang_kPlus_left (mem_kConcatLang_iff.mpr ⟨u, v, u', hw_eq, hu, hu', hv,
            hmem1, hmem2⟩)
    constructor
    · intro hw
      simp only [pathSRE, SRE.language, Set.mem_union] at hw
      rcases hw with h1 | h2 | h3
      · obtain ⟨hlen, hr⟩ := (ih p q w).mp h1
        exact ⟨hlen, S.reachableVia_mono (Set.subset_insert r I) hr⟩
      · rw [mem_kConcatLang_iff] at h2
        rcases h2 with ⟨u, v, u', rfl, hu, _, hv, hpr, hrq⟩
        refine ⟨?_, ?_⟩
        · simp only [List.length_append, hv]; have := List.length_pos_iff.mpr hu; omega
        · rw [blockList_kConcat u v u' hv]
          exact S.reachableVia_append (Set.mem_insert r I)
            (S.reachableVia_mono (Set.subset_insert r I) ((ih p r _).mp hpr).2)
            (S.reachableVia_mono (Set.subset_insert r I) ((ih r q _).mp hrq).2)
      · rw [mem_kConcatLang_iff] at h3
        rcases h3 with ⟨u₁, v₁, u₂, rfl, hu₁, _, hv₁, h12, hrq⟩
        rw [mem_kConcatLang_iff] at h12
        rcases h12 with ⟨a, b, c, habc, _, _, hb, hpr, hstar⟩
        refine ⟨by simp only [List.length_append, hv₁]; have := List.length_pos_iff.mpr hu₁; omega,
          ?_⟩
        rw [blockList_kConcat u₁ v₁ u₂ hv₁, habc, blockList_kConcat a b c hb]
        exact S.reachableVia_append (Set.mem_insert r I)
          (S.reachableVia_append (Set.mem_insert r I)
            (S.reachableVia_mono (Set.subset_insert r I) ((ih p r _).mp hpr).2)
            (hstar_to_reach _ hstar))
          (S.reachableVia_mono (Set.subset_insert r I) ((ih r q _).mp hrq).2)
    · rintro ⟨hlen, hr⟩
      simp only [pathSRE, SRE.language, Set.mem_union]
      rcases reachableVia_insert_split S I r (blockList k w) p q hr with
        hI | ⟨bs₁, bs₂, hsplit, h1, h2⟩
      · exact Or.inl ((ih p q w).mpr ⟨hlen, hI⟩)
      · rcases h2 with h2I | ⟨bsMid, bs₃, rfl, hMid, h3⟩
        · obtain ⟨u, v, u', hw_eq, hu, hu', hv, hbuv, hbvu'⟩ :=
            exists_kConcat_split_of_blockList_eq
              (S.reachableVia_ne_nil h1) (S.reachableVia_ne_nil h2I) hsplit
          refine Or.inr (Or.inl (mem_kConcatLang_iff.mpr ⟨u, v, u', hw_eq, hu, hu', hv, ?_, ?_⟩))
          · exact (ih p r _).mpr
              ⟨by simp only [List.length_append, hv]; have := List.length_pos_iff.mpr hu; omega,
                hbuv ▸ h1⟩
          · exact (ih r q _).mpr
              ⟨by simp only [List.length_append, hv]; have := List.length_pos_iff.mpr hu'; omega,
                hbvu' ▸ h2I⟩
        · have hbs12 : bs₁ ++ bsMid ≠ [] := fun h0 ↦
            S.reachableVia_ne_nil h1 (List.append_eq_nil_iff.mp h0).1
          rw [← List.append_assoc] at hsplit
          obtain ⟨u₁, v₁, u₂, hw_eq, hu₁, hu₂, hv₁, hb12, hb3⟩ :=
            exists_kConcat_split_of_blockList_eq hbs12 (S.reachableVia_ne_nil h3) hsplit
          obtain ⟨a, b, c, habc, ha, hc, hb, hba, hbc⟩ :=
            exists_kConcat_split_of_blockList_eq
              (S.reachableVia_ne_nil h1) (S.reachableVia_ne_nil hMid) hb12
          have hpr : a ++ b ∈ (S.pathSRE rest p r).language 𝒜 := (ih p r _).mpr
            ⟨by simp only [List.length_append, hb]; have := List.length_pos_iff.mpr ha; omega,
              hba ▸ h1⟩
          have hstar : b ++ c ∈ (SRE.star (S.pathSRE rest r r)).language 𝒜 :=
            hreach_to_star (b ++ c).length (b ++ c) rfl
              (by simp only [List.length_append, hb]; have := List.length_pos_iff.mpr hc; omega)
              (hbc ▸ hMid)
          have hrq : v₁ ++ u₂ ∈ (S.pathSRE rest r q).language 𝒜 := (ih r q _).mpr
            ⟨by simp only [List.length_append, hv₁]; have := List.length_pos_iff.mpr hu₂; omega,
              hb3 ▸ h3⟩
          exact Or.inr (Or.inr (mem_kConcatLang_iff.mpr ⟨u₁, v₁, u₂, hw_eq, hu₁, hu₂, hv₁,
            mem_kConcatLang_iff.mpr ⟨a, b, c, habc, ha, hc, hb, hpr, hstar⟩, hrq⟩))

/-- Symbolic regular expression `toSRE S` equivalent to a finite `k`-SLA `S`
(`main.tex:431-433`). -/
noncomputable def toSRE [Fintype Q] (S : KSLA k 𝒜 Q) : SRE Ψ := by
  classical
  exact SRE.bigAdd 𝒜.bot
    ((Finset.univ.filter (fun q ↦ q ∈ S.final)).toList.map
      (fun qf ↦ S.pathSRE Finset.univ.toList S.init qf))

/-- `S.toSRE` accepts the exact same language as `S`. -/
theorem language_toSRE [Fintype Q] (S : KSLA k 𝒜 Q) :
    S.toSRE.language 𝒜 = S.language := by
  classical
  ext w
  rw [toSRE, SRE.language_bigAdd, mem_language_iff]
  simp only [Set.mem_iUnion, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨qf, hqf, rfl⟩, hw⟩
    rw [mem_language_pathSRE_iff] at hw
    have huniv : { x : Q | x ∈ Finset.univ.toList } = Set.univ := by ext x; simp
    rw [huniv, reachableVia_univ_iff] at hw
    exact ⟨qf, hqf, hw.1, hw.2.2⟩
  · rintro ⟨qf, hqf, hlen, hr⟩
    refine ⟨S.pathSRE Finset.univ.toList S.init qf, ⟨qf, hqf, rfl⟩, ?_⟩
    rw [mem_language_pathSRE_iff]
    have huniv : { x : Q | x ∈ Finset.univ.toList } = Set.univ := by ext x; simp
    rw [huniv, reachableVia_univ_iff]
    exact ⟨hlen, (blockList_ne_nil_iff k w).mpr hlen, hr⟩

end KSLA

/-- Expressive equivalence between Symbolic Regular Expressions and finite `k`-SLAs
(`main.tex:431-433`). -/
theorem sre_iff_ksla_expressive {α Ψ : Type*} {k : ℕ}
    (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (L : Set (List α)) :
    (∃ r : SRE Ψ, r.language 𝒜 = L) ↔
      ∃ (Q : Type) (_ : Fintype Q) (S : KSLA k 𝒜 Q), S.language = L := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r.State, inferInstance, r.toKSLA 𝒜, r.language_toKSLA 𝒜⟩
  · rintro ⟨Q, _, S, rfl⟩
    exact ⟨S.toSRE, S.language_toSRE⟩

end Papers.arxiv_2209_04244
