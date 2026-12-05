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

import Papers.arxiv_2206_09020.StructuralBasic
import Papers.arxiv_2206_09020.StructuralSubst
import Papers.arxiv_2206_09020.InvertibilityTarget
import Papers.arxiv_2206_09020.InvertibilityEngine

/-!
# Height-Preserving Invertibility of Deleting Extension Rules

Height-preserving invertibility (`DerivableLe cfg h concl → DerivableLe cfg h prem`) for the
deleting extension rules (`∘_l`, `cria_r`, `≤ n r. A_r`, `≥ n r. A_l`, `≤ n r_r`, `≥ n r_l`,
`≉_l`, `≉_r`, `¬R_l`, `¬R_r`, `Self_l`, `Self_r`) of `G3ALC*` (`thm:admissible-rules` (ii)),
derived via `invertEngine`.

## Main declarations

- `invertLe_compl`, `invertLe_criar`, `invertLe_qAtMostR`, `invertLe_qAtLeastL`,
  `invertLe_uAtMostR`, `invertLe_uAtLeastL`, `invertLe_ineql`, `invertLe_ineqr`,
  `invertLe_rnegl`, `invertLe_rnegr`, `invertLe_selfl`, `invertLe_selfr`.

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

section DeletingExt

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq Ind] [Infinite Ind] {cfg : CalcSpec RelSym} {h : ℕ}
variable {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
variable {S P : Multiset (IntFormula CName RName Ind)}

private lemma run_antEF [DecidableEq CName] [DecidableEq RName] [DecidableEq RelSym]
    (F : ExtFormula CName RName Ind RelSym)
    (addR addQ : Multiset (ExtFormula CName RName Ind RelSym))
    (addS addP : Multiset (IntFormula CName RName Ind))
    (hok : match F with
      | .comp _ _ _ _ | .ineq _ _ | .negRole _ _ _ => True
      | _ => False)
    (hon : ∀ {h' : ℕ} {R' Q' : Multiset (ExtFormula CName RName Ind RelSym)}
      {S' P' : Multiset (IntFormula CName RName Ind)} (p : PrincipalRule cfg R' S' P' Q'),
      p.target = .antEF F → p.height ≤ h' →
      DerivableLe cfg h' ⟨addR + R'.erase F, addS + S', addP + P', addQ + Q'⟩)
    (hd : DerivableLe cfg h ⟨F ::ₘ R, S, P, Q⟩) :
    DerivableLe cfg h ⟨addR + R, addS + S, addP + P, addQ + Q⟩ := by
  classical
  have res := invertEngine (cfg := cfg)
    { t := .antEF F
      addR := addR, addS := addS, addP := addP, addQ := addQ
      okAntIF := fun X₀ hX => by cases hX
      okConIF := fun X₀ hX => by cases hX
      okAntEF := fun F₀ hF => by cases hF; exact hok
      okConEF := fun F₀ hF => by cases hF
      onPrincipal := fun p hm hh => by
        rw [applyTarget_def, EraseTarget.erase_antEF]
        exact hon p hm hh } hd
  simpa only [applyTarget_def, EraseTarget.erase_antEF, Multiset.erase_cons_head] using res

private lemma run_conEF [DecidableEq CName] [DecidableEq RName] [DecidableEq RelSym]
    (F : ExtFormula CName RName Ind RelSym)
    (addR addQ : Multiset (ExtFormula CName RName Ind RelSym))
    (addS addP : Multiset (IntFormula CName RName Ind))
    (hok : match F with
      | .gci _ _ | .rra _ _ | .cria _ _ | .ineq _ _ | .negRole _ _ _ => True
      | _ => False)
    (hon : ∀ {h' : ℕ} {R' Q' : Multiset (ExtFormula CName RName Ind RelSym)}
      {S' P' : Multiset (IntFormula CName RName Ind)} (p : PrincipalRule cfg R' S' P' Q'),
      p.target = .conEF F → p.height ≤ h' →
      DerivableLe cfg h' ⟨addR + R', addS + S', addP + P', addQ + Q'.erase F⟩)
    (hd : DerivableLe cfg h ⟨R, S, P, F ::ₘ Q⟩) :
    DerivableLe cfg h ⟨addR + R, addS + S, addP + P, addQ + Q⟩ := by
  classical
  have res := invertEngine (cfg := cfg)
    { t := .conEF F
      addR := addR, addS := addS, addP := addP, addQ := addQ
      okAntIF := fun X₀ hX => by cases hX
      okConIF := fun X₀ hX => by cases hX
      okAntEF := fun F₀ hF => by cases hF
      okConEF := fun F₀ hF => by cases hF; exact hok
      onPrincipal := fun p hm hh => by
        rw [applyTarget_def, EraseTarget.erase_conEF]
        exact hon p hm hh } hd
  simpa only [applyTarget_def, EraseTarget.erase_conEF, Multiset.erase_cons_head] using res

private lemma run_antIF [DecidableEq CName] [DecidableEq RName]
    (X : IntFormula CName RName Ind)
    (addR addQ : Multiset (ExtFormula CName RName Ind RelSym))
    (addS addP : Multiset (IntFormula CName RName Ind))
    (hok : match X.concept with
      | .neg _ | .dis _ _ | .con _ _ | .ex _ _ | .atLeast _ _ _ | .self _ => True
      | _ => False)
    (hon : ∀ {h' : ℕ} {R' Q' : Multiset (ExtFormula CName RName Ind RelSym)}
      {S' P' : Multiset (IntFormula CName RName Ind)} (p : PrincipalRule cfg R' S' P' Q'),
      p.target = .antIF X → p.height ≤ h' →
      DerivableLe cfg h' ⟨addR + R', addS + S'.erase X, addP + P', addQ + Q'⟩)
    (hd : DerivableLe cfg h ⟨R, X ::ₘ S, P, Q⟩) :
    DerivableLe cfg h ⟨addR + R, addS + S, addP + P, addQ + Q⟩ := by
  classical
  have res := invertEngine (cfg := cfg)
    { t := .antIF X
      addR := addR, addS := addS, addP := addP, addQ := addQ
      okAntIF := fun X₀ hX => by cases hX; exact hok
      okConIF := fun X₀ hX => by cases hX
      okAntEF := fun F hF => by cases hF
      okConEF := fun F hF => by cases hF
      onPrincipal := fun p hm hh => by
        rw [applyTarget_def, EraseTarget.erase_antIF]
        exact hon p hm hh } hd
  simpa only [applyTarget_def, EraseTarget.erase_antIF, Multiset.erase_cons_head] using res

private lemma run_conIF [DecidableEq CName] [DecidableEq RName]
    (X : IntFormula CName RName Ind)
    (addR addQ : Multiset (ExtFormula CName RName Ind RelSym))
    (addS addP : Multiset (IntFormula CName RName Ind))
    (hok : match X.concept with
      | .neg _ | .dis _ _ | .con _ _ | .all _ _ | .atMost _ _ _ | .self _ => True
      | _ => False)
    (hon : ∀ {h' : ℕ} {R' Q' : Multiset (ExtFormula CName RName Ind RelSym)}
      {S' P' : Multiset (IntFormula CName RName Ind)} (p : PrincipalRule cfg R' S' P' Q'),
      p.target = .conIF X → p.height ≤ h' →
      DerivableLe cfg h' ⟨addR + R', addS + S', addP + P'.erase X, addQ + Q'⟩)
    (hd : DerivableLe cfg h ⟨R, S, X ::ₘ P, Q⟩) :
    DerivableLe cfg h ⟨addR + R, addS + S, addP + P, addQ + Q⟩ := by
  classical
  have res := invertEngine (cfg := cfg)
    { t := .conIF X
      addR := addR, addS := addS, addP := addP, addQ := addQ
      okAntIF := fun X₀ hX => by cases hX
      okConIF := fun X₀ hX => by cases hX; exact hok
      okAntEF := fun F hF => by cases hF
      okConEF := fun F hF => by cases hF
      onPrincipal := fun p hm hh => by
        rw [applyTarget_def, EraseTarget.erase_conIF]
        exact hon p hm hh } hd
  simpa only [applyTarget_def, EraseTarget.erase_conIF, Multiset.erase_cons_head] using res

private lemma rename_qualNum_to {k : ℕ}
    {R' Q' : Multiset (ExtFormula CName RName Ind RelSym)}
    {S' P' : Multiset (IntFormula CName RName Ind)}
    {r : Role RName} {a : Ind} {A : Concept CName RName Ind} (b : Fin k → Ind) {b₀ : Fin k → Ind}
    (hinj₀ : Function.Injective b₀) (ha₀ : ∀ i, a ≠ b₀ i) (hA₀ : ∀ i, b₀ i ∉ indsConcept A)
    (hb₀_base : ∀ i, b₀ i ∉ indsSequent ⟨R', S', P', Q'⟩)
    (d₀ : Deriv cfg
      ⟨Multiset.ofList (List.ofFn fun i : Fin k => .role r a (b₀ i)) + R',
        Multiset.ofList (List.ofFn fun i : Fin k => ⟨b₀ i, A⟩) + S',
        P', Multiset.ofList (ltEqList b₀) + Q'⟩) :
    DerivableLe cfg d₀.height
      ⟨Multiset.ofList (List.ofFn fun i : Fin k => .role r a (b i)) + R',
        Multiset.ofList (List.ofFn fun i : Fin k => ⟨b i, A⟩) + S',
        P', Multiset.ofList (ltEqList b) + Q'⟩ := by
  classical
  obtain ⟨b', hinj', hb', h1⟩ := rename_qualNum_premise (d := d₀)
    (fun {s'} b' a' hs' => derivableLe_sub hs')
    (indsSequent ⟨R', S', P', Q'⟩ ∪ insert a (indsConcept A) ∪ Finset.univ.image b)
    hinj₀ ha₀ hA₀ hb₀_base le_rfl
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    not_or, not_exists] at hb'
  have ha' : ∀ i, a ≠ b' i := fun i h => (hb' i).1.2.1 h.symm
  have hA' : ∀ i, b' i ∉ indsConcept A := fun i => (hb' i).1.2.2
  have hdisj : ∀ i j, b i ≠ b' j := fun i j h => (hb' j).2 i h
  obtain ⟨hR, hS, hP, hQ⟩ := substSequentList_base_parts b b' (fun i => (hb' i).1.1)
  have h2 := derivableLe_sub_list (fun {s'} b' a' hs' => derivableLe_sub hs')
    (List.ofFn fun i => (b i, b' i)) h1
  rw [substSequentList_mk] at h2
  simpa only [Multiset.map_add, Multiset.map_coe, hR, hS, hP, hQ,
    map_substEFList_ofFn_role b b' hinj' hdisj r a ha',
    map_substIFList_ofFn_mk b b' hinj' hdisj A hA',
    map_substEFList_ltEqList b b' hinj' hdisj] using h2

private lemma rename_unqualNum_to {k : ℕ}
    {R' Q' : Multiset (ExtFormula CName RName Ind RelSym)}
    {S' P' : Multiset (IntFormula CName RName Ind)}
    {r : Role RName} {a : Ind} (b : Fin k → Ind) {b₀ : Fin k → Ind}
    (hinj₀ : Function.Injective b₀) (ha₀ : ∀ i, a ≠ b₀ i)
    (hb₀_base : ∀ i, b₀ i ∉ indsSequent ⟨R', S', P', Q'⟩)
    (d₀ : Deriv cfg
      ⟨Multiset.ofList (List.ofFn fun i : Fin k => .role r a (b₀ i)) + R',
        S', P', Multiset.ofList (ltEqList b₀) + Q'⟩) :
    DerivableLe cfg d₀.height
      ⟨Multiset.ofList (List.ofFn fun i : Fin k => .role r a (b i)) + R',
        S', P', Multiset.ofList (ltEqList b) + Q'⟩ := by
  classical
  obtain ⟨b', hinj', hb', h1⟩ := rename_unqualNum_premise (d := d₀)
    (fun {s'} b' a' hs' => derivableLe_sub hs')
    (indsSequent ⟨R', S', P', Q'⟩ ∪ {a} ∪ Finset.univ.image b)
    hinj₀ ha₀ hb₀_base le_rfl
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and,
    not_or, not_exists] at hb'
  have ha' : ∀ i, a ≠ b' i := fun i h => (hb' i).1.2 h.symm
  have hdisj : ∀ i j, b i ≠ b' j := fun i j h => (hb' j).2 i h
  obtain ⟨hR, hS, hP, hQ⟩ := substSequentList_base_parts b b' (fun i => (hb' i).1.1)
  have h2 := derivableLe_sub_list (fun {s'} b' a' hs' => derivableLe_sub hs')
    (List.ofFn fun i => (b i, b' i)) h1
  rw [substSequentList_mk] at h2
  simpa only [Multiset.map_add, Multiset.map_coe, hR, hS, hP, hQ,
    map_substEFList_ofFn_role b b' hinj' hdisj r a ha',
    map_substEFList_ltEqList b b' hinj' hdisj] using h2

/-- Height-preserving invertibility of left role composition (`∘_l`) for arbitrary `b`. -/
theorem invertLe_compl (_hcomp : cfg.hasComp = true) (r s : RoleExpr RName) (a b c : Ind)
    (hd : DerivableLe cfg h ⟨.comp r s a c ::ₘ R, S, P, Q⟩) :
    DerivableLe cfg h ⟨mkRoleAtom r a b ::ₘ mkRoleAtom s b c ::ₘ R, S, P, Q⟩ := by
  classical
  simpa only [zero_add, Multiset.cons_add, Multiset.singleton_add] using
    run_antEF (.comp r s a c) (mkRoleAtom r a b ::ₘ {mkRoleAtom s b c}) 0 0 0 trivial
      (fun {h'} {_ Q' S' P'} p hm hh => by
      cases p with
      | @compl _ R₀ _ _ _ r₀ s₀ a₀ b₀ c₀ hb₀ d₀ =>
        have hle : d₀.height ≤ h' := by simp at hh; omega
        simp only [PrincipalRule.target_compl, EraseTarget.antEF.injEq,
          ExtFormula.comp.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨hb_ef, hb_base⟩ := notMem_indsSequent_cons_antEF hb₀
        simp only [indsEF_comp, Finset.mem_insert, Finset.mem_singleton, not_or] at hb_ef
        obtain ⟨hR, hS, hP, hQ⟩ := substEF_of_notMem_indsSequent (b' := b) hb_base
        have hsub := derivableLe_sub (b := b) (a := b₀) d₀.toDerivableLe
        rw [substSequent_mk, Multiset.map_cons, Multiset.map_cons, substEF_mkRoleAtom,
          substEF_mkRoleAtom, substInd_self, substInd_of_ne (Ne.symm hb_ef.1),
          substInd_of_ne (Ne.symm hb_ef.2), hR, hS, hP, hQ] at hsub
        simpa only [Multiset.erase_cons_head, zero_add, Multiset.cons_add,
          Multiset.singleton_add] using derivableLe_mono hle hsub
      | _ => simp at hm) hd

/-- Height-preserving invertibility of right complex role inclusion (`cria_r`) for arbitrary
`a`, `b`. -/
theorem invertLe_criar (_hcria : cfg.hasCRIA = true) (lhs : RoleExpr RName) (rhs : Role RName)
    (a b : Ind) (hd : DerivableLe cfg h ⟨R, S, P, .cria lhs rhs ::ₘ Q⟩) :
    DerivableLe cfg h ⟨mkRoleAtom lhs a b ::ₘ R, S, P, .role rhs a b ::ₘ Q⟩ := by
  classical
  simpa only [zero_add, Multiset.singleton_add] using
    run_conEF (.cria lhs rhs) {mkRoleAtom lhs a b} {.role rhs a b} 0 0 trivial
      (fun {h'} {R' _ S' P'} p hm hh => by
      cases p with
      | @criar _ _ Q₀ _ _ lhs₀ rhs₀ a₀ b₀ hne₀ ha₀ hb₀ d₀ =>
        have hle : d₀.height ≤ h' := by simp at hh; omega
        simp only [PrincipalRule.target_criar, EraseTarget.conEF.injEq,
          ExtFormula.cria.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        obtain ⟨a', b', hne', ha', hb', h1⟩ := rename_criar_premise
          (fun {s'} b' a' hs' => derivableLe_sub hs')
          (indsSequent ⟨R', S', P', Q₀⟩ ∪ {a, b}) hne₀ ha₀ hb₀ le_rfl
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at ha' hb'
        obtain ⟨hRa, hSa, hPa, hQa⟩ := substEF_of_notMem_indsSequent (b' := a) ha'.1
        obtain ⟨hRb, hSb, hPb, hQb⟩ := substEF_of_notMem_indsSequent (b' := b) hb'.1
        have h2 := derivableLe_sub (b := a) (a := a') h1
        rw [substSequent_mk, Multiset.map_cons, Multiset.map_cons, substEF_mkRoleAtom,
          substEF_role, substInd_self, substInd_of_ne hne'.symm, hRa, hSa, hPa, hQa] at h2
        have h3 := derivableLe_sub (b := b) (a := b') h2
        rw [substSequent_mk, Multiset.map_cons, Multiset.map_cons, substEF_mkRoleAtom,
          substEF_role, substInd_self, substInd_of_ne (Ne.symm hb'.2.1),
          hRb, hSb, hPb, hQb] at h3
        simpa only [Multiset.erase_cons_head, zero_add, Multiset.singleton_add] using
          derivableLe_mono hle h3
      | _ => simp at hm) hd

/-- Height-preserving invertibility of right qualified at-most restriction (`≤ n r. A_r`) for
arbitrary tuple `b`. -/
theorem invertLe_qAtMostR (_hqual : cfg.hasQualNum = true) {n : ℕ} (r : Role RName) (a : Ind)
    (A : Concept CName RName Ind) (b : Fin (n + 1) → Ind)
    (hd : DerivableLe cfg h ⟨R, S, ⟨a, .atMost n r A⟩ ::ₘ P, Q⟩) :
    DerivableLe cfg h
      ⟨Multiset.ofList (List.ofFn fun i : Fin (n + 1) => .role r a (b i)) + R,
        Multiset.ofList (List.ofFn fun i : Fin (n + 1) => ⟨b i, A⟩) + S,
        P, Multiset.ofList (ltEqList b) + Q⟩ := by
  classical
  simpa only [zero_add] using
    run_conIF ⟨a, .atMost n r A⟩
      (Multiset.ofList (List.ofFn fun i : Fin (n + 1) => .role r a (b i)))
      (Multiset.ofList (ltEqList b))
      (Multiset.ofList (List.ofFn fun i : Fin (n + 1) => ⟨b i, A⟩))
      0 trivial (fun {h'} {R' Q' S' _} p hm hh => by
      cases p with
      | @qAtMostR _ _ _ _ P₀ n₀ r₀ a₀ A₀ b₀ hinj₀ hb₀ d₀ =>
        have hle : d₀.height ≤ h' := by simp at hh; omega
        simp only [PrincipalRule.target_qAtMostR, EraseTarget.conIF.injEq, IntFormula.mk.injEq,
          Concept.atMost.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl⟩
        have hb₀_if := fun i => (notMem_indsSequent_cons_conIF (hb₀ i)).1
        have h2 := rename_qualNum_to b hinj₀
          (fun i h => hb₀_if i (by rw [indsIF_def, Finset.mem_insert]; exact .inl h.symm))
          (fun i h => hb₀_if i (by
            rw [indsIF_def, Finset.mem_insert, indsConcept_atMost]; exact .inr h))
          (fun i => (notMem_indsSequent_cons_conIF (hb₀ i)).2) d₀
        simpa only [Multiset.erase_cons_head, zero_add] using derivableLe_mono hle h2
      | @uAtMostR _ _ _ _ P₀ n₀ r₀ a₀ b₀ hinj₀ hb₀ d₀ =>
        have hle : d₀.height ≤ h' := by simp at hh; omega
        simp only [PrincipalRule.target_uAtMostR, EraseTarget.conIF.injEq, IntFormula.mk.injEq,
          Concept.atMost.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl⟩
        have hb₀_if := fun i => (notMem_indsSequent_cons_conIF (hb₀ i)).1
        have h2 := rename_unqualNum_to b hinj₀
          (fun i h => hb₀_if i (by rw [indsIF_def, Finset.mem_insert]; exact .inl h.symm))
          (fun i => (notMem_indsSequent_cons_conIF (hb₀ i)).2) d₀
        have h3 := derivableLe_wkl (R' := 0)
          (S' := Multiset.ofList (List.ofFn fun i : Fin (n₀ + 1) => ⟨b i, .top⟩)) h2
        simpa only [Multiset.erase_cons_head, zero_add] using derivableLe_mono hle h3
      | _ => simp at hm) hd

/-- Height-preserving invertibility of left qualified at-least restriction (`≥ n r. A_l`) for
arbitrary tuple `b`. -/
theorem invertLe_qAtLeastL (_hqual : cfg.hasQualNum = true) {n : ℕ} (r : Role RName) (a : Ind)
    (A : Concept CName RName Ind) (b : Fin n → Ind)
    (hd : DerivableLe cfg h ⟨R, ⟨a, .atLeast n r A⟩ ::ₘ S, P, Q⟩) :
    DerivableLe cfg h
      ⟨Multiset.ofList (List.ofFn fun i : Fin n => .role r a (b i)) + R,
        Multiset.ofList (List.ofFn fun i : Fin n => ⟨b i, A⟩) + S,
        P, Multiset.ofList (ltEqList b) + Q⟩ := by
  classical
  simpa only [zero_add] using
    run_antIF ⟨a, .atLeast n r A⟩
      (Multiset.ofList (List.ofFn fun i : Fin n => .role r a (b i)))
      (Multiset.ofList (ltEqList b))
      (Multiset.ofList (List.ofFn fun i : Fin n => ⟨b i, A⟩))
      0 trivial (fun {h'} {R' Q' _ P'} p hm hh => by
      cases p with
      | @qAtLeastL _ _ _ S₀ _ n₀ r₀ a₀ A₀ b₀ hinj₀ hb₀ d₀ =>
        have hle : d₀.height ≤ h' := by simp at hh; omega
        simp only [PrincipalRule.target_qAtLeastL, EraseTarget.antIF.injEq, IntFormula.mk.injEq,
          Concept.atLeast.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl⟩
        have hb₀_if := fun i => (notMem_indsSequent_cons_antIF (hb₀ i)).1
        have h2 := rename_qualNum_to b hinj₀
          (fun i h => hb₀_if i (by rw [indsIF_def, Finset.mem_insert]; exact .inl h.symm))
          (fun i h => hb₀_if i (by
            rw [indsIF_def, Finset.mem_insert, indsConcept_atLeast]; exact .inr h))
          (fun i => (notMem_indsSequent_cons_antIF (hb₀ i)).2) d₀
        simpa only [Multiset.erase_cons_head, zero_add] using derivableLe_mono hle h2
      | @uAtLeastL _ _ _ S₀ _ n₀ r₀ a₀ b₀ hinj₀ hb₀ d₀ =>
        have hle : d₀.height ≤ h' := by simp at hh; omega
        simp only [PrincipalRule.target_uAtLeastL, EraseTarget.antIF.injEq, IntFormula.mk.injEq,
          Concept.atLeast.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl⟩
        have hb₀_if := fun i => (notMem_indsSequent_cons_antIF (hb₀ i)).1
        have h2 := rename_unqualNum_to b hinj₀
          (fun i h => hb₀_if i (by rw [indsIF_def, Finset.mem_insert]; exact .inl h.symm))
          (fun i => (notMem_indsSequent_cons_antIF (hb₀ i)).2) d₀
        have h3 := derivableLe_wkl (R' := 0)
          (S' := Multiset.ofList (List.ofFn fun i : Fin n₀ => ⟨b i, .top⟩)) h2
        simpa only [Multiset.erase_cons_head, zero_add] using derivableLe_mono hle h3
      | _ => simp at hm) hd

/-- Height-preserving invertibility of right unqualified at-most restriction (`≤ n r_r`) for
arbitrary tuple `b`. -/
theorem invertLe_uAtMostR (_hunqual : cfg.hasUnqualNum = true) {n : ℕ} (r : Role RName) (a : Ind)
    (b : Fin (n + 1) → Ind) (hd : DerivableLe cfg h ⟨R, S, ⟨a, .atMost n r .top⟩ ::ₘ P, Q⟩) :
    DerivableLe cfg h
      ⟨Multiset.ofList (List.ofFn fun i : Fin (n + 1) => .role r a (b i)) + R,
        S, P, Multiset.ofList (ltEqList b) + Q⟩ := by
  classical
  simpa only [zero_add] using
    run_conIF ⟨a, .atMost n r .top⟩
      (Multiset.ofList (List.ofFn fun i : Fin (n + 1) => .role r a (b i)))
      (Multiset.ofList (ltEqList b)) 0 0 trivial (fun {h'} {R' Q' S' _} p hm hh => by
      cases p with
      | @uAtMostR _ _ _ _ P₀ n₀ r₀ a₀ b₀ hinj₀ hb₀ d₀ =>
        have hle : d₀.height ≤ h' := by simp at hh; omega
        simp only [PrincipalRule.target_uAtMostR, EraseTarget.conIF.injEq, IntFormula.mk.injEq,
          Concept.atMost.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl, _⟩
        have hb₀_if := fun i => (notMem_indsSequent_cons_conIF (hb₀ i)).1
        have h2 := rename_unqualNum_to b hinj₀
          (fun i h => hb₀_if i (by rw [indsIF_def, Finset.mem_insert]; exact .inl h.symm))
          (fun i => (notMem_indsSequent_cons_conIF (hb₀ i)).2) d₀
        simpa only [Multiset.erase_cons_head, zero_add] using derivableLe_mono hle h2
      | @qAtMostR _ _ _ _ P₀ n₀ r₀ a₀ A₀ b₀ hinj₀ hb₀ d₀ =>
        have hle : d₀.height ≤ h' := by simp at hh; omega
        simp only [PrincipalRule.target_qAtMostR, EraseTarget.conIF.injEq, IntFormula.mk.injEq,
          Concept.atMost.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl⟩
        have hb₀_if := fun i => (notMem_indsSequent_cons_conIF (hb₀ i)).1
        have h2 := rename_qualNum_to b hinj₀
          (fun i h => hb₀_if i (by rw [indsIF_def, Finset.mem_insert]; exact .inl h.symm))
          (fun i h => by simp at h)
          (fun i => (notMem_indsSequent_cons_conIF (hb₀ i)).2) d₀
        have h3 := derivableLe_dropTopL_ofFn b h2
        simpa only [Multiset.erase_cons_head, zero_add] using derivableLe_mono hle h3
      | _ => simp at hm) hd

/-- Height-preserving invertibility of left unqualified at-least restriction (`≥ n r_l`) for
arbitrary tuple `b`. -/
theorem invertLe_uAtLeastL (_hunqual : cfg.hasUnqualNum = true) {n : ℕ} (r : Role RName) (a : Ind)
    (b : Fin n → Ind) (hd : DerivableLe cfg h ⟨R, ⟨a, .atLeast n r .top⟩ ::ₘ S, P, Q⟩) :
    DerivableLe cfg h
      ⟨Multiset.ofList (List.ofFn fun i : Fin n => .role r a (b i)) + R,
        S, P, Multiset.ofList (ltEqList b) + Q⟩ := by
  classical
  simpa only [zero_add] using
    run_antIF ⟨a, .atLeast n r .top⟩
      (Multiset.ofList (List.ofFn fun i : Fin n => .role r a (b i)))
      (Multiset.ofList (ltEqList b)) 0 0 trivial (fun {h'} {R' Q' _ P'} p hm hh => by
      cases p with
      | @uAtLeastL _ _ _ S₀ _ n₀ r₀ a₀ b₀ hinj₀ hb₀ d₀ =>
        have hle : d₀.height ≤ h' := by simp at hh; omega
        simp only [PrincipalRule.target_uAtLeastL, EraseTarget.antIF.injEq, IntFormula.mk.injEq,
          Concept.atLeast.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl, _⟩
        have hb₀_if := fun i => (notMem_indsSequent_cons_antIF (hb₀ i)).1
        have h2 := rename_unqualNum_to b hinj₀
          (fun i h => hb₀_if i (by rw [indsIF_def, Finset.mem_insert]; exact .inl h.symm))
          (fun i => (notMem_indsSequent_cons_antIF (hb₀ i)).2) d₀
        simpa only [Multiset.erase_cons_head, zero_add] using derivableLe_mono hle h2
      | @qAtLeastL _ _ _ S₀ _ n₀ r₀ a₀ A₀ b₀ hinj₀ hb₀ d₀ =>
        have hle : d₀.height ≤ h' := by simp at hh; omega
        simp only [PrincipalRule.target_qAtLeastL, EraseTarget.antIF.injEq, IntFormula.mk.injEq,
          Concept.atLeast.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl⟩
        have hb₀_if := fun i => (notMem_indsSequent_cons_antIF (hb₀ i)).1
        have h2 := rename_qualNum_to b hinj₀
          (fun i h => hb₀_if i (by rw [indsIF_def, Finset.mem_insert]; exact .inl h.symm))
          (fun i h => by simp at h)
          (fun i => (notMem_indsSequent_cons_antIF (hb₀ i)).2) d₀
        have h3 := derivableLe_dropTopL_ofFn b h2
        simpa only [Multiset.erase_cons_head, zero_add] using derivableLe_mono hle h3
      | _ => simp at hm) hd

/-- Height-preserving invertibility of left inequality (`≉_l`). -/
theorem invertLe_ineql (a b : Ind) (hd : DerivableLe cfg h ⟨.ineq a b ::ₘ R, S, P, Q⟩) :
    DerivableLe cfg h ⟨R, S, P, .eq a b ::ₘ Q⟩ := by
  classical
  simpa only [zero_add, Multiset.singleton_add] using
    run_antEF (.ineq a b) 0 {.eq a b} 0 0 trivial (fun p hm hh => by
      cases p with
      | ineql _ d₀ =>
        simp only [PrincipalRule.target_ineql, EraseTarget.antEF.injEq,
          ExtFormula.ineq.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        simpa only [Multiset.erase_cons_head, zero_add, Multiset.singleton_add] using
          derivableLe_mono (by simp at hh; omega) d₀.toDerivableLe
      | _ => simp at hm) hd

/-- Height-preserving invertibility of right inequality (`≉_r`). -/
theorem invertLe_ineqr (a b : Ind) (hd : DerivableLe cfg h ⟨R, S, P, .ineq a b ::ₘ Q⟩) :
    DerivableLe cfg h ⟨.eq a b ::ₘ R, S, P, Q⟩ := by
  classical
  simpa only [zero_add, Multiset.singleton_add] using
    run_conEF (.ineq a b) {.eq a b} 0 0 0 trivial (fun p hm hh => by
      cases p with
      | ineqr _ d₀ =>
        simp only [PrincipalRule.target_ineqr, EraseTarget.conEF.injEq,
          ExtFormula.ineq.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        simpa only [Multiset.erase_cons_head, zero_add, Multiset.singleton_add] using
          derivableLe_mono (by simp at hh; omega) d₀.toDerivableLe
      | _ => simp at hm) hd

/-- Height-preserving invertibility of left negated role (`¬R_l`). -/
theorem invertLe_rnegl (r : Role RName) (a b : Ind)
    (hd : DerivableLe cfg h ⟨.negRole r a b ::ₘ R, S, P, Q⟩) :
    DerivableLe cfg h ⟨R, S, P, .role r a b ::ₘ Q⟩ := by
  classical
  simpa only [zero_add, Multiset.singleton_add] using
    run_antEF (.negRole r a b) 0 {.role r a b} 0 0 trivial (fun p hm hh => by
      cases p with
      | rnegl _ d₀ =>
        simp only [PrincipalRule.target_rnegl, EraseTarget.antEF.injEq,
          ExtFormula.negRole.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩
        simpa only [Multiset.erase_cons_head, zero_add, Multiset.singleton_add] using
          derivableLe_mono (by simp at hh; omega) d₀.toDerivableLe
      | _ => simp at hm) hd

/-- Height-preserving invertibility of right negated role (`¬R_r`). -/
theorem invertLe_rnegr (r : Role RName) (a b : Ind)
    (hd : DerivableLe cfg h ⟨R, S, P, .negRole r a b ::ₘ Q⟩) :
    DerivableLe cfg h ⟨.role r a b ::ₘ R, S, P, Q⟩ := by
  classical
  simpa only [zero_add, Multiset.singleton_add] using
    run_conEF (.negRole r a b) {.role r a b} 0 0 0 trivial (fun p hm hh => by
      cases p with
      | rnegr _ d₀ =>
        simp only [PrincipalRule.target_rnegr, EraseTarget.conEF.injEq,
          ExtFormula.negRole.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩
        simpa only [Multiset.erase_cons_head, zero_add, Multiset.singleton_add] using
          derivableLe_mono (by simp at hh; omega) d₀.toDerivableLe
      | _ => simp at hm) hd

/-- Height-preserving invertibility of left local reflexivity (`Self_l`). -/
theorem invertLe_selfl (r : Role RName) (a : Ind)
    (hd : DerivableLe cfg h ⟨R, ⟨a, .self r⟩ ::ₘ S, P, Q⟩) :
    DerivableLe cfg h ⟨.role r a a ::ₘ R, S, P, Q⟩ := by
  classical
  simpa only [zero_add, Multiset.singleton_add] using
    run_antIF ⟨a, .self r⟩ {.role r a a} 0 0 0 trivial (fun p hm hh => by
      cases p with
      | selfl _ d₀ =>
        simp only [PrincipalRule.target_selfl, EraseTarget.antIF.injEq, IntFormula.mk.injEq,
          Concept.self.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        simpa only [Multiset.erase_cons_head, zero_add, Multiset.singleton_add] using
          derivableLe_mono (by simp at hh; omega) d₀.toDerivableLe
      | _ => simp at hm) hd

/-- Height-preserving invertibility of right local reflexivity (`Self_r`). -/
theorem invertLe_selfr (r : Role RName) (a : Ind)
    (hd : DerivableLe cfg h ⟨R, S, ⟨a, .self r⟩ ::ₘ P, Q⟩) :
    DerivableLe cfg h ⟨R, S, P, .role r a a ::ₘ Q⟩ := by
  classical
  simpa only [zero_add, Multiset.singleton_add] using
    run_conIF ⟨a, .self r⟩ 0 {.role r a a} 0 0 trivial (fun p hm hh => by
      cases p with
      | selfr _ d₀ =>
        simp only [PrincipalRule.target_selfr, EraseTarget.conIF.injEq, IntFormula.mk.injEq,
          Concept.self.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        simpa only [Multiset.erase_cons_head, zero_add, Multiset.singleton_add] using
          derivableLe_mono (by simp at hh; omega) d₀.toDerivableLe
      | _ => simp at hm) hd

end DeletingExt

end

end Papers.arxiv_2206_09020
