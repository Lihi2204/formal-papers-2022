module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Lyon, Jonas Karge, "Uniform and Modular
   Sequent Systems for Description Logics", arXiv:2206.09020 (v1),
   https://arxiv.org/abs/2206.09020v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09020.Calculus
public import Papers.arxiv_2206_09020.InvertibilityTarget

import Papers.arxiv_2206_09020.StructuralBasic
import Papers.arxiv_2206_09020.StructuralSubst
import Papers.arxiv_2206_09020.InvertibilitySteps

/-!
# Unified Height-Preserving Inversion Engine (`invertEngine`)

Strong-height induction engine proving height-preserving invertibility for all deleting rules of
`G3ALC*` parameterized by an `InvertSpec`.

## Main declarations

- `invertEngine`: generic height-preserving inversion lemma discharging all axioms, passive rules,
  eigenvariable-renaming steps, and principal deleting steps via `InvertSpec`.

## Source correspondence

- `body-2.tex` (`thm:admissible-rules` (ii)) and
  `appendix.tex` (lines 278–280).

## Formalization Notes

None in this module; all proofs operate on the repaired `Deriv` calculus in
`Papers/arxiv_2206_09020/Calculus.lean` (see
`Papers/arxiv_2206_09020/README.md#formalization-notes`).
-/

namespace Papers.arxiv_2206_09020

public section

universe u₁ u₂ u₃ u₄

section Engine

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind] [DecidableEq RelSym]
variable {cfg : CalcSpec RelSym}

private lemma inert_antIF (spec : InvertSpec (CName := CName) (RName := RName)
    (Ind := Ind) (RelSym := RelSym) cfg)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {X : IntFormula CName RName Ind}
    (hbad : (match X.concept with
      | .neg _ | .dis _ _ | .con _ _ | .ex _ _ | .atLeast _ _ _ | .self _ => True
      | _ => False) → False)
    (hS : X ∈ S) :
    X ∈ spec.addS + (spec.t.erase ⟨R, S, P, Q⟩).antIF := by
  have h := antIF_ok (R := R) (Q := Q) (P := P) spec hS fun X₀ ht heq => hbad (by
    have hok := spec.okAntIF X₀ ht; rw [← heq] at hok; exact hok)
  rwa [applyTarget_def] at h

private lemma inert_conIF (spec : InvertSpec (CName := CName) (RName := RName)
    (Ind := Ind) (RelSym := RelSym) cfg)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {X : IntFormula CName RName Ind}
    (hbad : (match X.concept with
      | .neg _ | .dis _ _ | .con _ _ | .all _ _ | .atMost _ _ _ | .self _ => True
      | _ => False) → False)
    (hP : X ∈ P) :
    X ∈ spec.addP + (spec.t.erase ⟨R, S, P, Q⟩).conIF := by
  have h := conIF_ok (R := R) (Q := Q) (S := S) spec hP fun X₀ ht heq => hbad (by
    have hok := spec.okConIF X₀ ht; rw [← heq] at hok; exact hok)
  rwa [applyTarget_def] at h

private lemma inert_antEF (spec : InvertSpec (CName := CName) (RName := RName)
    (Ind := Ind) (RelSym := RelSym) cfg)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {F : ExtFormula CName RName Ind RelSym}
    (hbad : (match F with
      | .comp _ _ _ _ | .ineq _ _ | .negRole _ _ _ => True
      | _ => False) → False)
    (hR : F ∈ R) :
    F ∈ spec.addR + (spec.t.erase ⟨R, S, P, Q⟩).antEF := by
  have h := mem_erase_antEF (Q := Q) (S := S) (P := P) spec hR fun F₀ ht heq => hbad (by
    have hok := spec.okAntEF F₀ ht; rw [← heq] at hok; exact hok)
  rwa [applyTarget_def] at h

private lemma inert_conEF (spec : InvertSpec (CName := CName) (RName := RName)
    (Ind := Ind) (RelSym := RelSym) cfg)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {F : ExtFormula CName RName Ind RelSym}
    (hbad : (match F with
      | .gci _ _ | .rra _ _ | .cria _ _ | .ineq _ _ | .negRole _ _ _ => True
      | _ => False) → False)
    (hQ : F ∈ Q) :
    F ∈ spec.addQ + (spec.t.erase ⟨R, S, P, Q⟩).conEF := by
  have h := mem_erase_conEF (R := R) (S := S) (P := P) spec hQ fun F₀ ht heq => hbad (by
    have hok := spec.okConEF F₀ ht; rw [← heq] at hok; exact hok)
  rwa [applyTarget_def] at h

private lemma ddAtom_antEF (spec : InvertSpec (CName := CName) (RName := RName)
    (Ind := Ind) (RelSym := RelSym) cfg)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {l m : ℕ}
    {roles : List (Role RName)} {f : Fin m → Ind} {x : DDAtom l m}
    (hmem : x.evalSyntax roles f ∈ R) :
    x.evalSyntax roles f ∈ spec.addR + (spec.t.erase ⟨R, S, P, Q⟩).antEF := by
  have h := antEF_of_ddAtom (Q := Q) (S := S) (P := P) spec hmem
  rwa [applyTarget_def] at h

private lemma replaceAtomic_antEF (spec : InvertSpec (CName := CName) (RName := RName)
    (Ind := Ind) (RelSym := RelSym) cfg)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {a b : Ind}
    {F F' : ExtFormula CName RName Ind RelSym} (hrep : ReplaceAtomicEF a b F F')
    (hmem : F ∈ R) :
    F ∈ spec.addR + (spec.t.erase ⟨R, S, P, Q⟩).antEF := by
  have h := antEF_of_replaceAtomic (Q := Q) (S := S) (P := P) spec hrep hmem
  rwa [applyTarget_def] at h

/-- Unified height-preserving inversion engine for all deleting `G3ALC*` rules. -/
lemma invertEngine [Infinite Ind]
    (spec : InvertSpec (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym) cfg)
    {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h
      (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩) := by
  refine Nat.strong_induction_on
    (motive := fun k => ∀ {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)},
      DerivableLe cfg k ⟨R, S, P, Q⟩ →
      DerivableLe cfg k
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩))
    h (fun h ih R Q S P hd => ?_) hd
  by_cases hmem : spec.t.mem ⟨R, S, P, Q⟩
  swap
  · simp only [applyTarget_def, erase_eq_self_of_notMem hmem]
    exact derivableLe_wk hd
  rw [derivableLe_def] at hd; rcases hd with ⟨d, hd⟩
  cases d with
  | idc hL hR =>
    rw [applyTarget_def]
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.idc (inert_antIF spec id hL) (inert_conIF spec id hR), by simp⟩
  | idrRole hL hR =>
    rw [applyTarget_def]
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.idrRole (inert_antEF spec id hL) (inert_conEF spec id hR), by simp⟩
  | idrEq heq hL hR =>
    rw [applyTarget_def]
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.idrEq heq (inert_antEF spec id hL) (inert_conEF spec id hR), by simp⟩
  | botl hS =>
    rw [applyTarget_def]
    exact (derivableLe_def _ _ _).mpr ⟨Deriv.botl (inert_antIF spec id hS), by simp⟩
  | topr hP =>
    rw [applyTarget_def]
    exact (derivableLe_def _ _ _).mpr ⟨Deriv.topr (inert_conIF spec id hP), by simp⟩
  | nomrii hnom hP =>
    rw [applyTarget_def]
    exact (derivableLe_def _ _ _).mpr ⟨Deriv.nomrii hnom (inert_conIF spec id hP), by simp⟩
  | eqr heq hQ =>
    rw [applyTarget_def]
    exact (derivableLe_def _ _ _).mpr ⟨Deriv.eqr heq (inert_conEF spec id hQ), by simp⟩
  | univr huniv hQ =>
    rw [applyTarget_def]
    exact (derivableLe_def _ _ _).mpr ⟨Deriv.univr huniv (inert_conEF spec id hQ), by simp⟩
  | botr d₀ =>
    rw [height_botr] at hd
    have hs := ih d₀.height (by omega) d₀.toDerivableLe
    rw [applyTarget_cons_conIF hmem, applyTarget_def] at hs
    rw [applyTarget_def]
    exact derivableLe_step₁ hs Deriv.botr height_botr hd
  | topl d₀ =>
    rw [height_topl] at hd
    have hs := ih d₀.height (by omega) d₀.toDerivableLe
    rw [applyTarget_cons_antIF hmem, applyTarget_def] at hs
    rw [applyTarget_def]
    exact derivableLe_step₁ hs Deriv.topl height_topl hd
  | @negl _ _ S₀ _ a A d₀ =>
    rw [height_negl] at hd
    let p := PrincipalRule.negl (cfg := cfg) d₀
    by_cases hm : p.target = spec.t
    · exact spec.onPrincipal p hm hd
    · have hs := ih d₀.height (by omega) d₀.toDerivableLe
      rw [applyTarget_cons_conIF (mem_of_ne_antIF hm hmem)] at hs
      rw [applyTarget_cons_antIF_of_ne hm, applyTarget_def]
      rw [applyTarget_def] at hs
      exact derivableLe_step₁ hs Deriv.negl height_negl hd
  | @negr _ _ _ P₀ a A d₀ =>
    rw [height_negr] at hd
    let p := PrincipalRule.negr (cfg := cfg) d₀
    by_cases hm : p.target = spec.t
    · exact spec.onPrincipal p hm hd
    · have hs := ih d₀.height (by omega) d₀.toDerivableLe
      rw [applyTarget_cons_antIF (mem_of_ne_conIF hm hmem)] at hs
      rw [applyTarget_cons_conIF_of_ne hm, applyTarget_def]
      rw [applyTarget_def] at hs
      exact derivableLe_step₁ hs Deriv.negr height_negr hd
  | @disl _ _ S₀ _ a A B d₁ d₂ =>
    rw [height_disl] at hd
    let p := PrincipalRule.disl (cfg := cfg) d₁ d₂
    by_cases hm : p.target = spec.t
    · exact spec.onPrincipal p hm hd
    · have hmem' := mem_of_ne_antIF hm hmem
      have hs₁ := ih d₁.height (by omega) d₁.toDerivableLe
      have hs₂ := ih d₂.height (by omega) d₂.toDerivableLe
      rw [applyTarget_cons_antIF hmem', applyTarget_def] at hs₁ hs₂
      rw [applyTarget_cons_antIF_of_ne hm, applyTarget_def]
      exact derivableLe_step₂ hs₁ hs₂ Deriv.disl height_disl hd
  | @disr _ _ _ P₀ a A B d₀ =>
    rw [height_disr] at hd
    let p := PrincipalRule.disr (cfg := cfg) d₀
    by_cases hm : p.target = spec.t
    · exact spec.onPrincipal p hm hd
    · have hmem' := mem_of_ne_conIF hm hmem
      have hs := ih d₀.height (by omega) d₀.toDerivableLe
      rw [applyTarget_cons_conIF (mem_cons_conIF hmem' _), applyTarget_cons_conIF hmem',
        applyTarget_def] at hs
      rw [applyTarget_cons_conIF_of_ne hm, applyTarget_def]
      exact derivableLe_step₁ hs Deriv.disr height_disr hd
  | @conl _ _ S₀ _ a A B d₀ =>
    rw [height_conl] at hd
    let p := PrincipalRule.conl (cfg := cfg) d₀
    by_cases hm : p.target = spec.t
    · exact spec.onPrincipal p hm hd
    · have hmem' := mem_of_ne_antIF hm hmem
      have hs := ih d₀.height (by omega) d₀.toDerivableLe
      rw [applyTarget_cons_antIF (mem_cons_antIF hmem' _), applyTarget_cons_antIF hmem',
        applyTarget_def] at hs
      rw [applyTarget_cons_antIF_of_ne hm, applyTarget_def]
      exact derivableLe_step₁ hs Deriv.conl height_conl hd
  | @conr _ _ _ P₀ a A B d₁ d₂ =>
    rw [height_conr] at hd
    let p := PrincipalRule.conr (cfg := cfg) d₁ d₂
    by_cases hm : p.target = spec.t
    · exact spec.onPrincipal p hm hd
    · have hmem' := mem_of_ne_conIF hm hmem
      have hs₁ := ih d₁.height (by omega) d₁.toDerivableLe
      have hs₂ := ih d₂.height (by omega) d₂.toDerivableLe
      rw [applyTarget_cons_conIF hmem', applyTarget_def] at hs₁ hs₂
      rw [applyTarget_cons_conIF_of_ne hm, applyTarget_def]
      exact derivableLe_step₂ hs₁ hs₂ Deriv.conr height_conr hd
  | gcil hgci d₁ d₂ =>
    rw [height_gcil] at hd
    have hs₁ := ih d₁.height (by omega) d₁.toDerivableLe
    have hs₂ := ih d₂.height (by omega) d₂.toDerivableLe
    rw [applyTarget_cons_conIF hmem, applyTarget_def] at hs₁
    rw [applyTarget_cons_antIF hmem, applyTarget_def] at hs₂
    rw [applyTarget_def]
    exact derivableLe_step₂ hs₁ hs₂ (Deriv.gcil (inert_antEF spec id hgci))
      (height_gcil (inert_antEF spec id hgci)) hd
  | gcir hb d₀ =>
    rw [height_gcir] at hd
    let p := PrincipalRule.gcir (cfg := cfg) hb d₀
    by_cases hm : p.target = spec.t
    · exact spec.onPrincipal p hm hd
    · exact step_gcir spec ih hb d₀ hm hmem (by omega) hd
  | exl hb d₀ =>
    rw [height_exl] at hd
    let p := PrincipalRule.exl (cfg := cfg) hb d₀
    by_cases hm : p.target = spec.t
    · exact spec.onPrincipal p hm hd
    · exact step_exl spec ih hb d₀ hm hmem (by omega) hd
  | exr hr hA d₀ =>
    rw [height_exr] at hd
    have hs := ih d₀.height (by omega) d₀.toDerivableLe
    rw [applyTarget_cons_conIF hmem, applyTarget_def] at hs
    rw [applyTarget_def]
    exact derivableLe_step₁ hs (Deriv.exr (inert_antEF spec id hr) (inert_conIF spec id hA))
      (height_exr (inert_antEF spec id hr) (inert_conIF spec id hA)) hd
  | alll hr hA d₀ =>
    rw [height_alll] at hd
    have hs := ih d₀.height (by omega) d₀.toDerivableLe
    rw [applyTarget_cons_antIF hmem, applyTarget_def] at hs
    rw [applyTarget_def]
    exact derivableLe_step₁ hs (Deriv.alll (inert_antEF spec id hr) (inert_antIF spec id hA))
      (height_alll (inert_antEF spec id hr) (inert_antIF spec id hA)) hd
  | allr hb d₀ =>
    rw [height_allr] at hd
    let p := PrincipalRule.allr (cfg := cfg) hb d₀
    by_cases hm : p.target = spec.t
    · exact spec.onPrincipal p hm hd
    · exact step_allr spec ih hb d₀ hm hmem (by omega) hd
  | ddrl hsch hlen hrra hant d₀ =>
    obtain ⟨d', hm⟩ := fam_le_sup (d_h := fun i => (d₀ i).height) fun i => by
      have hs := ih (d₀ i).height
        (lt_of_lt_of_le (height_ddrl_lt hsch hlen hrra hant d₀ i) hd) (d₀ i).toDerivableLe
      rwa [applyTarget_cons_antEF hmem, applyTarget_def] at hs
    rw [height_ddrl] at hd
    have hant' := fun x hx => ddAtom_antEF (Q := Q) (S := S) (P := P) spec (hant x hx)
    rw [applyTarget_def]
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.ddrl hsch hlen (inert_antEF spec id hrra) hant' d',
        le_trans (height_ddrl_le hsch hlen (inert_antEF spec id hrra) hant' d' hm) hd⟩
  | ddrr hsch hlen hinj hf d₀ =>
    rw [height_ddrr] at hd
    let p := PrincipalRule.ddrr (cfg := cfg) hsch hlen hinj hf d₀
    by_cases hm : p.target = spec.t
    · exact spec.onPrincipal p hm hd
    · exact step_ddrr spec ih hsch hlen hinj hf d₀ hm hmem (by omega) hd
  | compl hcomp hb d₀ =>
    rw [height_compl] at hd
    let p := PrincipalRule.compl (cfg := cfg) hcomp hb d₀
    by_cases hm : p.target = spec.t
    · exact spec.onPrincipal p hm hd
    · exact step_compl spec ih hcomp hb d₀ hm hmem (by omega) hd
  | compr hcomp hr d₁ d₂ =>
    rw [height_compr] at hd
    have hs₁ := ih d₁.height (by omega) d₁.toDerivableLe
    have hs₂ := ih d₂.height (by omega) d₂.toDerivableLe
    rw [applyTarget_cons_conEF hmem, applyTarget_def] at hs₁ hs₂
    rw [applyTarget_def]
    exact derivableLe_step₂ hs₁ hs₂ (Deriv.compr hcomp (inert_conEF spec id hr))
      (height_compr hcomp (inert_conEF spec id hr)) hd
  | crial hcria hloc d₁ d₂ =>
    rw [height_crial] at hd
    have hs₁ := ih d₁.height (by omega) d₁.toDerivableLe
    have hs₂ := ih d₂.height (by omega) d₂.toDerivableLe
    rw [applyTarget_cons_conEF hmem, applyTarget_def] at hs₁
    rw [applyTarget_cons_antEF hmem, applyTarget_def] at hs₂
    rw [applyTarget_def]
    exact derivableLe_step₂ hs₁ hs₂ (Deriv.crial hcria (inert_antEF spec id hloc))
      (height_crial hcria (inert_antEF spec id hloc)) hd
  | criar hcria hne ha hb d₀ =>
    rw [height_criar] at hd
    let p := PrincipalRule.criar (cfg := cfg) hcria hne ha hb d₀
    by_cases hm : p.target = spec.t
    · exact spec.onPrincipal p hm hd
    · exact step_criar spec ih hcria hne ha hb d₀ hm hmem (by omega) hd
  | noml hnom ha d₀ =>
    rw [height_noml] at hd
    have hs := ih d₀.height (by omega) d₀.toDerivableLe
    rw [applyTarget_cons_antEF hmem, applyTarget_def] at hs
    rw [applyTarget_def]
    exact derivableLe_step₁ hs (Deriv.noml hnom (inert_antIF spec id ha))
      (height_noml hnom (inert_antIF spec id ha)) hd
  | nomr hnom ha d₀ =>
    rw [height_nomr] at hd
    have hs := ih d₀.height (by omega) d₀.toDerivableLe
    rw [applyTarget_cons_conEF hmem, applyTarget_def] at hs
    rw [applyTarget_def]
    exact derivableLe_step₁ hs (Deriv.nomr hnom (inert_conIF spec id ha))
      (height_nomr hnom (inert_conIF spec id ha)) hd
  | nomlii hnom d₀ =>
    rw [height_nomlii] at hd
    have hs := ih d₀.height (by omega) d₀.toDerivableLe
    rw [applyTarget_cons_antIF hmem, applyTarget_def] at hs
    rw [applyTarget_def]
    exact derivableLe_step₁ hs (Deriv.nomlii hnom) (height_nomlii hnom) hd
  | invi hinv hr d₀ =>
    rw [height_invi] at hd
    have hs := ih d₀.height (by omega) d₀.toDerivableLe
    rw [applyTarget_cons_antEF hmem, applyTarget_def] at hs
    rw [applyTarget_def]
    exact derivableLe_step₁ hs (Deriv.invi hinv (inert_antEF spec id hr))
      (height_invi hinv (inert_antEF spec id hr)) hd
  | invii hinv hr d₀ =>
    rw [height_invii] at hd
    have hs := ih d₀.height (by omega) d₀.toDerivableLe
    rw [applyTarget_cons_antEF hmem, applyTarget_def] at hs
    rw [applyTarget_def]
    exact derivableLe_step₁ hs (Deriv.invii hinv (inert_antEF spec id hr))
      (height_invii hinv (inert_antEF spec id hr)) hd
  | inviii hinv hr d₀ =>
    rw [height_inviii] at hd
    have hs := ih d₀.height (by omega) d₀.toDerivableLe
    rw [applyTarget_cons_conEF hmem, applyTarget_def] at hs
    rw [applyTarget_def]
    exact derivableLe_step₁ hs (Deriv.inviii hinv (inert_conEF spec id hr))
      (height_inviii hinv (inert_conEF spec id hr)) hd
  | inviv hinv hr d₀ =>
    rw [height_inviv] at hd
    have hs := ih d₀.height (by omega) d₀.toDerivableLe
    rw [applyTarget_cons_conEF hmem, applyTarget_def] at hs
    rw [applyTarget_def]
    exact derivableLe_step₁ hs (Deriv.inviv hinv (inert_conEF spec id hr))
      (height_inviv hinv (inert_conEF spec id hr)) hd
  | qAtMostL hqual hr hA d₁ d₂ =>
    obtain ⟨d₁', hm₁⟩ := fam_le_sup (d_h := fun i => (d₁ i).height) fun i => by
      have hs := ih (d₁ i).height
        (lt_of_lt_of_le (height_qAtMostL_lt_left hqual hr hA d₁ d₂ i) hd) (d₁ i).toDerivableLe
      rwa [applyTarget_cons_conIF hmem, applyTarget_def] at hs
    obtain ⟨d₂', hm₂⟩ := pair_le_sup (d_h := fun i j hij => (d₂ i j hij).height) fun i j hij => by
      have hs := ih (d₂ i j hij).height
        (lt_of_lt_of_le (height_qAtMostL_lt_eq hqual hr hA d₁ d₂ hij) hd)
        (d₂ i j hij).toDerivableLe
      rwa [applyTarget_cons_antEF hmem, applyTarget_def] at hs
    rw [height_qAtMostL] at hd
    have hr' := fun i => inert_antEF (Q := Q) (S := S) (P := P) spec id (hr i)
    rw [applyTarget_def]
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.qAtMostL hqual hr' (inert_antIF spec id hA) d₁' d₂',
        le_trans (height_qAtMostL_le hqual hr' (inert_antIF spec id hA) d₁' d₂'
          (fun i => le_trans (hm₁ i) (le_max_left _ _))
          (fun i j hij => le_trans (hm₂ i j hij) (le_max_right _ _))) hd⟩
  | qAtMostR hqual hinj hb d₀ =>
    rw [height_qAtMostR] at hd
    let p := PrincipalRule.qAtMostR (cfg := cfg) hqual hinj hb d₀
    by_cases hm : p.target = spec.t
    · exact spec.onPrincipal p hm hd
    · exact step_qAtMostR spec ih hqual hinj hb d₀ hm hmem (by omega) hd
  | qAtLeastL hqual hinj hb d₀ =>
    rw [height_qAtLeastL] at hd
    let p := PrincipalRule.qAtLeastL (cfg := cfg) hqual hinj hb d₀
    by_cases hm : p.target = spec.t
    · exact spec.onPrincipal p hm hd
    · exact step_qAtLeastL spec ih hqual hinj hb d₀ hm hmem (by omega) hd
  | qAtLeastR hqual hr hA d₁ d₂ =>
    obtain ⟨d₁', hm₁⟩ := fam_le_sup (d_h := fun i => (d₁ i).height) fun i => by
      have hs := ih (d₁ i).height
        (lt_of_lt_of_le (height_qAtLeastR_lt_left hqual hr hA d₁ d₂ i) hd) (d₁ i).toDerivableLe
      rwa [applyTarget_cons_conIF hmem, applyTarget_def] at hs
    obtain ⟨d₂', hm₂⟩ := pair_le_sup (d_h := fun i j hij => (d₂ i j hij).height) fun i j hij => by
      have hs := ih (d₂ i j hij).height
        (lt_of_lt_of_le (height_qAtLeastR_lt_eq hqual hr hA d₁ d₂ hij) hd)
        (d₂ i j hij).toDerivableLe
      rwa [applyTarget_cons_antEF hmem, applyTarget_def] at hs
    rw [height_qAtLeastR] at hd
    have hr' := fun i => inert_antEF (Q := Q) (S := S) (P := P) spec id (hr i)
    rw [applyTarget_def]
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.qAtLeastR hqual hr' (inert_conIF spec id hA) d₁' d₂',
        le_trans (height_qAtLeastR_le hqual hr' (inert_conIF spec id hA) d₁' d₂'
          (fun i => le_trans (hm₁ i) (le_max_left _ _))
          (fun i j hij => le_trans (hm₂ i j hij) (le_max_right _ _))) hd⟩
  | uAtMostL hunqual hr hA d₀ =>
    obtain ⟨d', hm⟩ := pair_le_sup (d_h := fun i j hij => (d₀ i j hij).height) fun i j hij => by
      have hs := ih (d₀ i j hij).height
        (lt_of_lt_of_le (height_uAtMostL_lt hunqual hr hA d₀ hij) hd) (d₀ i j hij).toDerivableLe
      rwa [applyTarget_cons_antEF hmem, applyTarget_def] at hs
    rw [height_uAtMostL] at hd
    have hr' := fun i => inert_antEF (Q := Q) (S := S) (P := P) spec id (hr i)
    rw [applyTarget_def]
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.uAtMostL hunqual hr' (inert_antIF spec id hA) d',
        le_trans (height_uAtMostL_le hunqual hr' (inert_antIF spec id hA) d' hm) hd⟩
  | uAtMostR hunqual hinj hb d₀ =>
    rw [height_uAtMostR] at hd
    let p := PrincipalRule.uAtMostR (cfg := cfg) hunqual hinj hb d₀
    by_cases hm : p.target = spec.t
    · exact spec.onPrincipal p hm hd
    · exact step_uAtMostR spec ih hunqual hinj hb d₀ hm hmem (by omega) hd
  | uAtLeastL hunqual hinj hb d₀ =>
    rw [height_uAtLeastL] at hd
    let p := PrincipalRule.uAtLeastL (cfg := cfg) hunqual hinj hb d₀
    by_cases hm : p.target = spec.t
    · exact spec.onPrincipal p hm hd
    · exact step_uAtLeastL spec ih hunqual hinj hb d₀ hm hmem (by omega) hd
  | uAtLeastR hunqual hr hA d₀ =>
    obtain ⟨d', hm⟩ := pair_le_sup (d_h := fun i j hij => (d₀ i j hij).height) fun i j hij => by
      have hs := ih (d₀ i j hij).height
        (lt_of_lt_of_le (height_uAtLeastR_lt hunqual hr hA d₀ hij) hd) (d₀ i j hij).toDerivableLe
      rwa [applyTarget_cons_antEF hmem, applyTarget_def] at hs
    rw [height_uAtLeastR] at hd
    have hr' := fun i => inert_antEF (Q := Q) (S := S) (P := P) spec id (hr i)
    rw [applyTarget_def]
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.uAtLeastR hunqual hr' (inert_conIF spec id hA) d',
        le_trans (height_uAtLeastR_le hunqual hr' (inert_conIF spec id hA) d' hm) hd⟩
  | eql heq d₀ =>
    rw [height_eql] at hd
    have hs := ih d₀.height (by omega) d₀.toDerivableLe
    rw [applyTarget_cons_antEF hmem, applyTarget_def] at hs
    rw [applyTarget_def]
    exact derivableLe_step₁ hs (Deriv.eql heq) (height_eql heq) hd
  | eqeucl heq hab hac d₀ =>
    rw [height_eqeucl] at hd
    have hs := ih d₀.height (by omega) d₀.toDerivableLe
    rw [applyTarget_cons_antEF hmem, applyTarget_def] at hs
    rw [applyTarget_def]
    exact derivableLe_step₁ hs
      (Deriv.eqeucl heq (inert_antEF spec id hab) (inert_antEF spec id hac))
      (height_eqeucl heq (inert_antEF spec id hab) (inert_antEF spec id hac)) hd
  | eqrepli heq hab ha d₀ =>
    rw [height_eqrepli] at hd
    have hs := ih d₀.height (by omega) d₀.toDerivableLe
    rw [applyTarget_cons_antIF hmem, applyTarget_def] at hs
    rw [applyTarget_def]
    exact derivableLe_step₁ hs
      (Deriv.eqrepli heq (inert_antEF spec id hab) (inert_antIF spec id ha))
      (height_eqrepli heq (inert_antEF spec id hab) (inert_antIF spec id ha)) hd
  | eqreplii heq hab hF hrep d₀ =>
    rw [height_eqreplii] at hd
    have hs := ih d₀.height (by omega) d₀.toDerivableLe
    rw [applyTarget_cons_antEF hmem, applyTarget_def] at hs
    rw [applyTarget_def]
    exact derivableLe_step₁ hs
      (Deriv.eqreplii heq (inert_antEF spec id hab) (replaceAtomic_antEF spec hrep hF) hrep)
      (height_eqreplii heq (inert_antEF spec id hab) (replaceAtomic_antEF spec hrep hF) hrep) hd
  | ineql hineq d₀ =>
    rw [height_ineql] at hd
    let p := PrincipalRule.ineql (cfg := cfg) hineq d₀
    by_cases hm : p.target = spec.t
    · exact spec.onPrincipal p hm hd
    · have hs := ih d₀.height (by omega) d₀.toDerivableLe
      rw [applyTarget_cons_conEF (mem_of_ne_antEF hm hmem), applyTarget_def] at hs
      rw [applyTarget_cons_antEF_of_ne hm, applyTarget_def]
      exact derivableLe_step₁ hs (Deriv.ineql hineq) (height_ineql hineq) hd
  | ineqr hineq d₀ =>
    rw [height_ineqr] at hd
    let p := PrincipalRule.ineqr (cfg := cfg) hineq d₀
    by_cases hm : p.target = spec.t
    · exact spec.onPrincipal p hm hd
    · have hs := ih d₀.height (by omega) d₀.toDerivableLe
      rw [applyTarget_cons_antEF (mem_of_ne_conEF hm hmem), applyTarget_def] at hs
      rw [applyTarget_cons_conEF_of_ne hm, applyTarget_def]
      exact derivableLe_step₁ hs (Deriv.ineqr hineq) (height_ineqr hineq) hd
  | rnegl hneg d₀ =>
    rw [height_rnegl] at hd
    let p := PrincipalRule.rnegl (cfg := cfg) hneg d₀
    by_cases hm : p.target = spec.t
    · exact spec.onPrincipal p hm hd
    · have hs := ih d₀.height (by omega) d₀.toDerivableLe
      rw [applyTarget_cons_conEF (mem_of_ne_antEF hm hmem), applyTarget_def] at hs
      rw [applyTarget_cons_antEF_of_ne hm, applyTarget_def]
      exact derivableLe_step₁ hs (Deriv.rnegl hneg) (height_rnegl hneg) hd
  | rnegr hneg d₀ =>
    rw [height_rnegr] at hd
    let p := PrincipalRule.rnegr (cfg := cfg) hneg d₀
    by_cases hm : p.target = spec.t
    · exact spec.onPrincipal p hm hd
    · have hs := ih d₀.height (by omega) d₀.toDerivableLe
      rw [applyTarget_cons_antEF (mem_of_ne_conEF hm hmem), applyTarget_def] at hs
      rw [applyTarget_cons_conEF_of_ne hm, applyTarget_def]
      exact derivableLe_step₁ hs (Deriv.rnegr hneg) (height_rnegr hneg) hd
  | univl huniv d₀ =>
    rw [height_univl] at hd
    have hs := ih d₀.height (by omega) d₀.toDerivableLe
    rw [applyTarget_cons_antEF hmem, applyTarget_def] at hs
    rw [applyTarget_def]
    exact derivableLe_step₁ hs (Deriv.univl huniv) (height_univl huniv) hd
  | selfl hself d₀ =>
    rw [height_selfl] at hd
    let p := PrincipalRule.selfl (cfg := cfg) hself d₀
    by_cases hm : p.target = spec.t
    · exact spec.onPrincipal p hm hd
    · have hs := ih d₀.height (by omega) d₀.toDerivableLe
      rw [applyTarget_cons_antEF (mem_of_ne_antIF hm hmem), applyTarget_def] at hs
      rw [applyTarget_cons_antIF_of_ne hm, applyTarget_def]
      exact derivableLe_step₁ hs (Deriv.selfl hself) (height_selfl hself) hd
  | selfr hself d₀ =>
    rw [height_selfr] at hd
    let p := PrincipalRule.selfr (cfg := cfg) hself d₀
    by_cases hm : p.target = spec.t
    · exact spec.onPrincipal p hm hd
    · have hs := ih d₀.height (by omega) d₀.toDerivableLe
      rw [applyTarget_cons_conEF (mem_of_ne_conIF hm hmem), applyTarget_def] at hs
      rw [applyTarget_cons_conIF_of_ne hm, applyTarget_def]
      exact derivableLe_step₁ hs (Deriv.selfr hself) (height_selfr hself) hd

end Engine

end

end Papers.arxiv_2206_09020
