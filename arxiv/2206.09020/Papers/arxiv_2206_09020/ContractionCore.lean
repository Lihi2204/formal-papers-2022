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

import Papers.arxiv_2206_09020.ContractionBase
import Papers.arxiv_2206_09020.StructuralBasic
import Papers.arxiv_2206_09020.StructuralSubst
import Papers.arxiv_2206_09020.InvertibilityTarget
import Papers.arxiv_2206_09020.InvertibilityDelProp
import Papers.arxiv_2206_09020.InvertibilityDelExt

/-!
# Height-Preserving Single-Formula Contraction Core for `G3ALC*`

Simultaneous height-preserving single-formula contraction across all four sequent components
(`antEF`, `antIF`, `conIF`, `conEF`) proved by strong induction on derivation height using
`EraseTarget`, `Deriv.ddrl`'s closure condition, and `invertLe_*`.

## Main declarations

- `derivableLe_ctr_antEF`, `derivableLe_ctr_antIF`, `derivableLe_ctr_conIF`,
  `derivableLe_ctr_conEF`: height-preserving single-formula contraction in each sequent component.

## Source correspondence

- `body-2.tex` (`thm:admissible-rules` (iii)) and
  `appendix.tex` (lines 186–288).

## Formalization Notes

None in this module; contraction holds uniformly on the repaired `Deriv` calculus in
`Papers/arxiv_2206_09020/Calculus.lean` (see
`Papers/arxiv_2206_09020/README.md#formalization-notes`).
-/

namespace Papers.arxiv_2206_09020

public section

universe u₁ u₂ u₃ u₄

section ContractionCore

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}

private lemma add_cons_ms {α : Type*} (s t : Multiset α) (x : α) :
    s + (x ::ₘ t) = x ::ₘ (s + t) := by
  rw [add_comm, Multiset.cons_add, add_comm]

private lemma cons_cons_swap {α : Type*} (x y z : α) (M : Multiset α) :
    x ::ₘ y ::ₘ z ::ₘ M = z ::ₘ x ::ₘ y ::ₘ M := by
  rw [Multiset.cons_swap y z, Multiset.cons_swap x z]

section EqLemmas

variable [DecidableEq Ind]

private lemma derivableLe_antEF_eq {cfg : CalcSpec RelSym} {h : ℕ}
    {R₁ R₂ Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (hR : R₁ = R₂) (hd : DerivableLe cfg h ⟨R₁, S, P, Q⟩) :
    DerivableLe cfg h ⟨R₂, S, P, Q⟩ := hR ▸ hd

private lemma derivableLe_antIF_eq {cfg : CalcSpec RelSym} {h : ℕ}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S₁ S₂ P : Multiset (IntFormula CName RName Ind)}
    (hS : S₁ = S₂) (hd : DerivableLe cfg h ⟨R, S₁, P, Q⟩) :
    DerivableLe cfg h ⟨R, S₂, P, Q⟩ := hS ▸ hd

private lemma derivableLe_conIF_eq {cfg : CalcSpec RelSym} {h : ℕ}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P₁ P₂ : Multiset (IntFormula CName RName Ind)}
    (hP : P₁ = P₂) (hd : DerivableLe cfg h ⟨R, S, P₁, Q⟩) :
    DerivableLe cfg h ⟨R, S, P₂, Q⟩ := hP ▸ hd

private lemma derivableLe_conEF_eq {cfg : CalcSpec RelSym} {h : ℕ}
    {R Q₁ Q₂ : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (hQ : Q₁ = Q₂) (hd : DerivableLe cfg h ⟨R, S, P, Q₁⟩) :
    DerivableLe cfg h ⟨R, S, P, Q₂⟩ := hQ ▸ hd

end EqLemmas

variable [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind] [DecidableEq RelSym]

private lemma derivableLe_ctr_dupMem [Infinite Ind] {cfg : CalcSpec RelSym} {h : ℕ}
    {t : EraseTarget CName RName Ind RelSym}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (hdup : DupMem t ⟨R, S, P, Q⟩) (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h (t.erase ⟨R, S, P, Q⟩) := by
  refine Nat.strong_induction_on
    (motive := fun k => CtrProp CName RName Ind RelSym cfg k)
    h (fun h ih t R Q S P hdup hd => ?_) t hdup hd
  rw [derivableLe_def] at hd; rcases hd with ⟨d, hd⟩
  cases d with
  | idc hL hR =>
    exact axiom_le (Deriv.idc (mem_erase_antIF_of_dup hdup hL) (mem_erase_conIF_of_dup hdup hR))
      (by simp)
  | idrRole hL hR =>
    exact axiom_le
      (Deriv.idrRole (mem_erase_antEF_of_dup hdup hL) (mem_erase_conEF_of_dup hdup hR)) (by simp)
  | idrEq heq hL hR =>
    exact axiom_le
      (Deriv.idrEq heq (mem_erase_antEF_of_dup hdup hL) (mem_erase_conEF_of_dup hdup hR))
      (by simp)
  | botl hmem => exact axiom_le (Deriv.botl (mem_erase_antIF_of_dup hdup hmem)) (by simp)
  | topr hmem => exact axiom_le (Deriv.topr (mem_erase_conIF_of_dup hdup hmem)) (by simp)
  | nomrii hnom hmem =>
    exact axiom_le (Deriv.nomrii hnom (mem_erase_conIF_of_dup hdup hmem)) (by simp)
  | eqr heq hmem => exact axiom_le (Deriv.eqr heq (mem_erase_conEF_of_dup hdup hmem)) (by simp)
  | univr huniv hmem =>
    exact axiom_le (Deriv.univr huniv (mem_erase_conEF_of_dup hdup hmem)) (by simp)
  | botr d₀ =>
    rw [height_botr] at hd
    exact derivableLe_step₁ (nonDel_conIF ih hdup d₀ (by omega)) Deriv.botr height_botr hd
  | topl d₀ =>
    rw [height_topl] at hd
    exact derivableLe_step₁ (nonDel_antIF ih hdup d₀ (by omega)) Deriv.topl height_topl hd
  | @negl _ _ S₀ _ a A d₀ =>
    rw [height_negl] at hd; by_cases hm : .antIF ⟨a, .neg A⟩ = t
    · subst hm; rcases dup_head_antIF hdup with ⟨S₁, rfl⟩
      simp only [EraseTarget.erase_antIF, Multiset.erase_cons_head]
      exact derivableLe_step₁
        (ctr_conIF_at ih ⟨a, A⟩ (invertLe_negl a A d₀.toDerivableLe) (by omega))
        Deriv.negl height_negl hd
    · rw [erase_cons_antIF_of_ne hm]
      exact derivableLe_step₁ (nonDel_conIF ih (dupMem_of_ne_antIF hm hdup) d₀ (by omega))
        Deriv.negl height_negl hd
  | @negr _ _ _ P₀ a A d₀ =>
    rw [height_negr] at hd; by_cases hm : .conIF ⟨a, .neg A⟩ = t
    · subst hm; rcases dup_head_conIF hdup with ⟨P₁, rfl⟩
      simp only [EraseTarget.erase_conIF, Multiset.erase_cons_head]
      exact derivableLe_step₁
        (ctr_antIF_at ih ⟨a, A⟩ (invertLe_negr a A d₀.toDerivableLe) (by omega))
        Deriv.negr height_negr hd
    · rw [erase_cons_conIF_of_ne hm]
      exact derivableLe_step₁ (nonDel_antIF ih (dupMem_of_ne_conIF hm hdup) d₀ (by omega))
        Deriv.negr height_negr hd
  | @disl _ _ S₀ _ a A B d₁ d₂ =>
    rw [height_disl] at hd; by_cases hm : .antIF ⟨a, .dis A B⟩ = t
    · subst hm; rcases dup_head_antIF hdup with ⟨S₁, rfl⟩
      simp only [EraseTarget.erase_antIF, Multiset.erase_cons_head]
      have hd₁ := derivableLe_antIF_eq (Multiset.cons_swap _ _ _) d₁.toDerivableLe
      have hd₂ := derivableLe_antIF_eq (Multiset.cons_swap _ _ _) d₂.toDerivableLe
      exact derivableLe_step₂ (ctr_antIF_at ih ⟨a, A⟩ (invertLe_disl_left a A B hd₁) (by omega))
        (ctr_antIF_at ih ⟨a, B⟩ (invertLe_disl_right a A B hd₂) (by omega))
        Deriv.disl height_disl hd
    · have hdup₀ := dupMem_of_ne_antIF hm hdup; rw [erase_cons_antIF_of_ne hm]
      exact derivableLe_step₂ (nonDel_antIF ih hdup₀ d₁ (by omega))
        (nonDel_antIF ih hdup₀ d₂ (by omega)) Deriv.disl height_disl hd
  | @disr _ _ _ P₀ a A B d₀ =>
    rw [height_disr] at hd; by_cases hm : .conIF ⟨a, .dis A B⟩ = t
    · subst hm; rcases dup_head_conIF hdup with ⟨P₁, rfl⟩
      simp only [EraseTarget.erase_conIF, Multiset.erase_cons_head]
      have hd₀ := derivableLe_conIF_eq (cons_cons_swap _ _ _ _) d₀.toDerivableLe
      have h2 := ctr_ms_conIF_ih ih (⟨a, A⟩ ::ₘ {⟨a, B⟩}) P₁
        (by simpa only [Multiset.cons_add, Multiset.singleton_add] using invertLe_disr a A B hd₀)
        (by omega)
      simp only [Multiset.cons_add, Multiset.singleton_add] at h2
      exact derivableLe_step₁ h2 Deriv.disr height_disr hd
    · rw [erase_cons_conIF_of_ne hm]
      have h1 := nonDel_add4 ih (dupMem_of_ne_conIF hm hdup) (L₁ := 0) (L₂ := 0)
        (L₃ := ⟨a, A⟩ ::ₘ {⟨a, B⟩}) (L₄ := 0)
        (by simpa only [Multiset.cons_add, Multiset.singleton_add, zero_add] using d₀.toDerivableLe)
        (by omega)
      simp only [Multiset.cons_add, Multiset.singleton_add, zero_add] at h1
      exact derivableLe_step₁ h1 Deriv.disr height_disr hd
  | @conl _ _ S₀ _ a A B d₀ =>
    rw [height_conl] at hd; by_cases hm : .antIF ⟨a, .con A B⟩ = t
    · subst hm; rcases dup_head_antIF hdup with ⟨S₁, rfl⟩
      simp only [EraseTarget.erase_antIF, Multiset.erase_cons_head]
      have hd₀ := derivableLe_antIF_eq (cons_cons_swap _ _ _ _) d₀.toDerivableLe
      have h2 := ctr_ms_antIF_ih ih (⟨a, A⟩ ::ₘ {⟨a, B⟩}) S₁
        (by simpa only [Multiset.cons_add, Multiset.singleton_add] using invertLe_conl a A B hd₀)
        (by omega)
      simp only [Multiset.cons_add, Multiset.singleton_add] at h2
      exact derivableLe_step₁ h2 Deriv.conl height_conl hd
    · rw [erase_cons_antIF_of_ne hm]
      have h1 := nonDel_add4 ih (dupMem_of_ne_antIF hm hdup) (L₁ := 0)
        (L₂ := ⟨a, A⟩ ::ₘ {⟨a, B⟩}) (L₃ := 0) (L₄ := 0)
        (by simpa only [Multiset.cons_add, Multiset.singleton_add, zero_add] using d₀.toDerivableLe)
        (by omega)
      simp only [Multiset.cons_add, Multiset.singleton_add, zero_add] at h1
      exact derivableLe_step₁ h1 Deriv.conl height_conl hd
  | @conr _ _ _ P₀ a A B d₁ d₂ =>
    rw [height_conr] at hd; by_cases hm : .conIF ⟨a, .con A B⟩ = t
    · subst hm; rcases dup_head_conIF hdup with ⟨P₁, rfl⟩
      simp only [EraseTarget.erase_conIF, Multiset.erase_cons_head]
      have hd₁ := derivableLe_conIF_eq (Multiset.cons_swap _ _ _) d₁.toDerivableLe
      have hd₂ := derivableLe_conIF_eq (Multiset.cons_swap _ _ _) d₂.toDerivableLe
      exact derivableLe_step₂ (ctr_conIF_at ih ⟨a, A⟩ (invertLe_conr_left a A B hd₁) (by omega))
        (ctr_conIF_at ih ⟨a, B⟩ (invertLe_conr_right a A B hd₂) (by omega))
        Deriv.conr height_conr hd
    · have hdup₀ := dupMem_of_ne_conIF hm hdup; rw [erase_cons_conIF_of_ne hm]
      exact derivableLe_step₂ (nonDel_conIF ih hdup₀ d₁ (by omega))
        (nonDel_conIF ih hdup₀ d₂ (by omega)) Deriv.conr height_conr hd
  | gcil hgci d₁ d₂ =>
    rw [height_gcil] at hd
    exact derivableLe_step₂ (nonDel_conIF ih hdup d₁ (by omega))
      (nonDel_antIF ih hdup d₂ (by omega))
      (Deriv.gcil (mem_erase_antEF_of_dup hdup hgci)) (height_gcil _) hd
  | @gcir _ Q₀ _ _ b A B hb d₀ =>
    rw [height_gcir] at hd; by_cases hm : .conEF (.gci A B) = t
    · subst hm; rcases dup_head_conEF hdup with ⟨Q₁, rfl⟩
      simp only [EraseTarget.erase_conEF, Multiset.erase_cons_head]
      have h1 := invertLe_gcir b A B d₀.toDerivableLe
      have h2 := ctr_conIF_at ih ⟨b, B⟩ (ctr_antIF_at ih ⟨b, A⟩ h1 (by omega)) (by omega)
      exact derivableLe_step₁ h2 (Deriv.gcir (notMem_indsSequent_cons_conEF hb).2)
        (height_gcir _) hd
    · rw [erase_cons_conEF_of_ne hm]
      have h1 := nonDel_add4 ih (dupMem_of_ne_conEF hm hdup) (L₁ := 0) (L₂ := {⟨b, A⟩})
        (L₃ := {⟨b, B⟩}) (L₄ := 0)
        (by simpa only [Multiset.singleton_add, zero_add] using d₀.toDerivableLe) (by omega)
      simp only [Multiset.singleton_add, zero_add] at h1
      exact derivableLe_step₁ h1 (Deriv.gcir (notMem_erase_cons_conEF hm hb)) (height_gcir _) hd
  | @exl _ _ S₀ _ r a b A hb d₀ =>
    rw [height_exl] at hd; by_cases hm : .antIF ⟨a, .ex r A⟩ = t
    · subst hm; rcases dup_head_antIF hdup with ⟨S₁, rfl⟩
      simp only [EraseTarget.erase_antIF, Multiset.erase_cons_head]
      have hd₀ := derivableLe_antIF_eq (Multiset.cons_swap _ _ _) d₀.toDerivableLe
      have h2 := ctr_antIF_at ih ⟨b, A⟩
        (ctr_antEF_at ih (.role r a b) (invertLe_exl r a b A hd₀) (by omega)) (by omega)
      exact derivableLe_step₁ h2 (Deriv.exl (notMem_indsSequent_cons_antIF hb).2)
        (height_exl _) hd
    · rw [erase_cons_antIF_of_ne hm]
      have h1 := nonDel_add4 ih (dupMem_of_ne_antIF hm hdup) (L₁ := {.role r a b})
        (L₂ := {⟨b, A⟩}) (L₃ := 0) (L₄ := 0)
        (by simpa only [Multiset.singleton_add, zero_add] using d₀.toDerivableLe) (by omega)
      simp only [Multiset.singleton_add, zero_add] at h1
      exact derivableLe_step₁ h1 (Deriv.exl (notMem_erase_cons_antIF hm hb)) (height_exl _) hd
  | exr hr hA d₀ =>
    rw [height_exr] at hd
    exact derivableLe_step₁ (nonDel_conIF ih hdup d₀ (by omega))
      (Deriv.exr (mem_erase_antEF_of_dup hdup hr) (mem_erase_conIF_of_dup hdup hA))
      (height_exr _ _) hd
  | alll hr hA d₀ =>
    rw [height_alll] at hd
    exact derivableLe_step₁ (nonDel_antIF ih hdup d₀ (by omega))
      (Deriv.alll (mem_erase_antEF_of_dup hdup hr) (mem_erase_antIF_of_dup hdup hA))
      (height_alll _ _) hd
  | @allr _ _ _ P₀ r a b A hb d₀ =>
    rw [height_allr] at hd; by_cases hm : .conIF ⟨a, .all r A⟩ = t
    · subst hm; rcases dup_head_conIF hdup with ⟨P₁, rfl⟩
      simp only [EraseTarget.erase_conIF, Multiset.erase_cons_head]
      have hd₀ := derivableLe_conIF_eq (Multiset.cons_swap _ _ _) d₀.toDerivableLe
      have h2 := ctr_conIF_at ih ⟨b, A⟩
        (ctr_antEF_at ih (.role r a b) (invertLe_allr r a b A hd₀) (by omega)) (by omega)
      exact derivableLe_step₁ h2 (Deriv.allr (notMem_indsSequent_cons_conIF hb).2)
        (height_allr _) hd
    · rw [erase_cons_conIF_of_ne hm]
      have h1 := nonDel_add4 ih (dupMem_of_ne_conIF hm hdup) (L₁ := {.role r a b}) (L₂ := 0)
        (L₃ := {⟨b, A⟩}) (L₄ := 0)
        (by simpa only [Multiset.singleton_add, zero_add] using d₀.toDerivableLe) (by omega)
      simp only [Multiset.singleton_add, zero_add] at h1
      exact derivableLe_step₁ h1 (Deriv.allr (notMem_erase_cons_conIF hm hb)) (height_allr _) hd
  | @ddrl _ _ _ _ rel roles sch f hsch hlen hrra hant d₀ =>
    obtain ⟨d', hm⟩ := fam_le_sup (d_h := fun i => (d₀ i).height) fun i =>
      nonDel_antEF ih hdup (d₀ i) (lt_of_lt_of_le (height_ddrl_lt hsch hlen hrra hant d₀ i) hd)
    rw [height_ddrl] at hd
    have hrra' := mem_erase_antEF_of_dup hdup hrra
    have hant' := fun x hx => mem_erase_antEF_of_dup hdup (hant x hx)
    exact (derivableLe_def _ _ _).mpr ⟨Deriv.ddrl hsch hlen hrra' hant' d',
      le_trans (height_ddrl_le hsch hlen hrra' hant' d' hm) hd⟩
  | @ddrr _ Q₀ _ _ rel roles sch f hsch hlen hinj hf d₀ =>
    rw [height_ddrr] at hd; by_cases hm : .conEF (.rra rel roles) = t
    · subst hm; rcases dup_head_conEF hdup with ⟨Q₁, rfl⟩
      simp only [EraseTarget.erase_conEF, Multiset.erase_cons_head]
      have hd₀ := derivableLe_conEF_eq (add_cons_ms _ _ _) d₀.toDerivableLe
      have h2 := ctr_ms_conEF_ih ih _ _
        (ctr_ms_antEF_ih ih _ _ (invertLe_ddrr hsch hlen f hd₀) (by omega)) (by omega)
      have hf' := fun i => (notMem_indsSequent_cons_conEF (hf i)).2
      exact derivableLe_step₁ h2 (Deriv.ddrr hsch hlen hinj hf') (height_ddrr hsch hlen hinj hf') hd
    · have hf' := fun i => notMem_erase_cons_conEF hm (hf i); rw [erase_cons_conEF_of_ne hm]
      have h1 := nonDel_add4 ih (dupMem_of_ne_conEF hm hdup) (L₂ := 0) (L₃ := 0)
        (by simpa only [zero_add] using d₀.toDerivableLe) (by omega)
      simp only [zero_add] at h1
      exact derivableLe_step₁ h1 (Deriv.ddrr hsch hlen hinj hf') (height_ddrr hsch hlen hinj hf') hd
  | @compl hcomp R₀ _ _ _ r s a b c hb d₀ =>
    rw [height_compl] at hd; by_cases hm : .antEF (.comp r s a c) = t
    · subst hm; rcases dup_head_antEF hdup with ⟨R₁, rfl⟩
      simp only [EraseTarget.erase_antEF, Multiset.erase_cons_head]
      have hd₀ := derivableLe_antEF_eq (cons_cons_swap _ _ _ _) d₀.toDerivableLe
      have h2 := ctr_ms_antEF_ih ih (mkRoleAtom r a b ::ₘ {mkRoleAtom s b c}) R₁
        (by simpa only [Multiset.cons_add, Multiset.singleton_add] using
          invertLe_compl hcomp r s a b c hd₀) (by omega)
      simp only [Multiset.cons_add, Multiset.singleton_add] at h2
      exact derivableLe_step₁ h2 (Deriv.compl hcomp (notMem_indsSequent_cons_antEF hb).2)
        (height_compl hcomp _) hd
    · rw [erase_cons_antEF_of_ne hm]
      have h1 := nonDel_add4 ih (dupMem_of_ne_antEF hm hdup)
        (L₁ := mkRoleAtom r a b ::ₘ {mkRoleAtom s b c}) (L₂ := 0) (L₃ := 0) (L₄ := 0)
        (by simpa only [Multiset.cons_add, Multiset.singleton_add, zero_add] using d₀.toDerivableLe)
        (by omega)
      simp only [Multiset.cons_add, Multiset.singleton_add, zero_add] at h1
      exact derivableLe_step₁ h1 (Deriv.compl hcomp (notMem_erase_cons_antEF hm hb))
        (height_compl hcomp _) hd
  | compr hcomp hr d₁ d₂ =>
    rw [height_compr] at hd
    exact derivableLe_step₂ (nonDel_conEF ih hdup d₁ (by omega))
      (nonDel_conEF ih hdup d₂ (by omega))
      (Deriv.compr hcomp (mem_erase_conEF_of_dup hdup hr)) (height_compr hcomp _) hd
  | crial hcria hloc d₁ d₂ =>
    rw [height_crial] at hd
    exact derivableLe_step₂ (nonDel_conEF ih hdup d₁ (by omega))
      (nonDel_antEF ih hdup d₂ (by omega))
      (Deriv.crial hcria (mem_erase_antEF_of_dup hdup hloc)) (height_crial hcria _) hd
  | @criar hcria _ Q₀ _ _ lhs rhs a b hne ha hb d₀ =>
    rw [height_criar] at hd; by_cases hm : .conEF (.cria lhs rhs) = t
    · subst hm; rcases dup_head_conEF hdup with ⟨Q₁, rfl⟩
      simp only [EraseTarget.erase_conEF, Multiset.erase_cons_head]
      have hd₀ := derivableLe_conEF_eq (Multiset.cons_swap _ _ _) d₀.toDerivableLe
      have h1 := invertLe_criar hcria lhs rhs a b hd₀
      have h2 := ctr_conEF_at ih (.role rhs a b)
        (ctr_antEF_at ih (mkRoleAtom lhs a b) h1 (by omega)) (by omega)
      exact derivableLe_step₁ h2 (Deriv.criar hcria hne (notMem_indsSequent_cons_conEF ha).2
        (notMem_indsSequent_cons_conEF hb).2) (height_criar hcria hne _ _) hd
    · rw [erase_cons_conEF_of_ne hm]
      have h1 := nonDel_add4 ih (dupMem_of_ne_conEF hm hdup) (L₁ := {mkRoleAtom lhs a b})
        (L₂ := 0) (L₃ := 0) (L₄ := {.role rhs a b})
        (by simpa only [Multiset.singleton_add, zero_add] using d₀.toDerivableLe) (by omega)
      simp only [Multiset.singleton_add, zero_add] at h1
      exact derivableLe_step₁ h1 (Deriv.criar hcria hne (notMem_erase_cons_conEF hm ha)
        (notMem_erase_cons_conEF hm hb)) (height_criar hcria hne _ _) hd
  | noml hnom ha d₀ =>
    rw [height_noml] at hd
    exact derivableLe_step₁ (nonDel_antEF ih hdup d₀ (by omega))
      (Deriv.noml hnom (mem_erase_antIF_of_dup hdup ha)) (height_noml hnom _) hd
  | nomr hnom ha d₀ =>
    rw [height_nomr] at hd
    exact derivableLe_step₁ (nonDel_conEF ih hdup d₀ (by omega))
      (Deriv.nomr hnom (mem_erase_conIF_of_dup hdup ha)) (height_nomr hnom _) hd
  | nomlii hnom d₀ =>
    rw [height_nomlii] at hd
    exact derivableLe_step₁ (nonDel_antIF ih hdup d₀ (by omega))
      (Deriv.nomlii hnom) (height_nomlii hnom) hd
  | invi hinv hr d₀ =>
    rw [height_invi] at hd
    exact derivableLe_step₁ (nonDel_antEF ih hdup d₀ (by omega))
      (Deriv.invi hinv (mem_erase_antEF_of_dup hdup hr)) (height_invi hinv _) hd
  | invii hinv hr d₀ =>
    rw [height_invii] at hd
    exact derivableLe_step₁ (nonDel_antEF ih hdup d₀ (by omega))
      (Deriv.invii hinv (mem_erase_antEF_of_dup hdup hr)) (height_invii hinv _) hd
  | inviii hinv hr d₀ =>
    rw [height_inviii] at hd
    exact derivableLe_step₁ (nonDel_conEF ih hdup d₀ (by omega))
      (Deriv.inviii hinv (mem_erase_conEF_of_dup hdup hr)) (height_inviii hinv _) hd
  | inviv hinv hr d₀ =>
    rw [height_inviv] at hd
    exact derivableLe_step₁ (nonDel_conEF ih hdup d₀ (by omega))
      (Deriv.inviv hinv (mem_erase_conEF_of_dup hdup hr)) (height_inviv hinv _) hd
  | @qAtMostL hqual _ _ _ _ n r a A b hr hA d₁ d₂ =>
    obtain ⟨d₁', hm₁⟩ := fam_le_sup (d_h := fun i => (d₁ i).height) fun i =>
      nonDel_conIF ih hdup (d₁ i)
        (lt_of_lt_of_le (height_qAtMostL_lt_left hqual hr hA d₁ d₂ i) hd)
    obtain ⟨d₂', hm₂⟩ := pair_le_sup (d_h := fun i j hij => (d₂ i j hij).height) fun i j hij =>
      nonDel_antEF ih hdup (d₂ i j hij)
        (lt_of_lt_of_le (height_qAtMostL_lt_eq hqual hr hA d₁ d₂ hij) hd)
    rw [height_qAtMostL] at hd
    have hr' := fun i => mem_erase_antEF_of_dup hdup (hr i)
    have hA' := mem_erase_antIF_of_dup hdup hA
    exact (derivableLe_def _ _ _).mpr ⟨Deriv.qAtMostL hqual hr' hA' d₁' d₂',
      le_trans (height_qAtMostL_le hqual hr' hA' d₁' d₂' (fun i => le_trans (hm₁ i)
        (le_max_left _ _)) (fun i j hij => le_trans (hm₂ i j hij) (le_max_right _ _))) hd⟩
  | @qAtMostR hqual _ _ _ P₀ n r a A b hinj hb d₀ =>
    rw [height_qAtMostR] at hd; by_cases hm : .conIF ⟨a, .atMost n r A⟩ = t
    · subst hm; rcases dup_head_conIF hdup with ⟨P₁, rfl⟩
      simp only [EraseTarget.erase_conIF, Multiset.erase_cons_head]
      have h1 := invertLe_qAtMostR hqual r a A b d₀.toDerivableLe
      have h2 := ctr_ms_conEF_ih ih _ _
        (ctr_ms_antIF_ih ih _ _ (ctr_ms_antEF_ih ih _ _ h1 (by omega)) (by omega)) (by omega)
      have hb' := fun i => (notMem_indsSequent_cons_conIF (hb i)).2
      exact derivableLe_step₁ h2 (Deriv.qAtMostR hqual hinj hb') (height_qAtMostR hqual hinj hb') hd
    · have hb' := fun i => notMem_erase_cons_conIF hm (hb i); rw [erase_cons_conIF_of_ne hm]
      have h1 := nonDel_add4 ih (dupMem_of_ne_conIF hm hdup) (L₃ := 0)
        (by simpa only [zero_add] using d₀.toDerivableLe) (by omega)
      simp only [zero_add] at h1
      exact derivableLe_step₁ h1 (Deriv.qAtMostR hqual hinj hb')
        (height_qAtMostR hqual hinj hb') hd
  | @qAtLeastL hqual _ _ S₀ _ n r a A b hinj hb d₀ =>
    rw [height_qAtLeastL] at hd; by_cases hm : .antIF ⟨a, .atLeast n r A⟩ = t
    · subst hm; rcases dup_head_antIF hdup with ⟨S₁, rfl⟩
      simp only [EraseTarget.erase_antIF, Multiset.erase_cons_head]
      have hd₀ := derivableLe_antIF_eq (add_cons_ms _ _ _) d₀.toDerivableLe
      have h2 := ctr_ms_conEF_ih ih _ _
        (ctr_ms_antIF_ih ih _ _ (ctr_ms_antEF_ih ih _ _ (invertLe_qAtLeastL hqual r a A b hd₀)
          (by omega)) (by omega)) (by omega)
      have hb' := fun i => (notMem_indsSequent_cons_antIF (hb i)).2
      exact derivableLe_step₁ h2 (Deriv.qAtLeastL hqual hinj hb')
        (height_qAtLeastL hqual hinj hb') hd
    · have hb' := fun i => notMem_erase_cons_antIF hm (hb i); rw [erase_cons_antIF_of_ne hm]
      have h1 := nonDel_add4 ih (dupMem_of_ne_antIF hm hdup) (L₃ := 0)
        (by simpa only [zero_add] using d₀.toDerivableLe) (by omega)
      simp only [zero_add] at h1
      exact derivableLe_step₁ h1 (Deriv.qAtLeastL hqual hinj hb')
        (height_qAtLeastL hqual hinj hb') hd
  | @qAtLeastR hqual _ _ _ _ n r a A b hr hA d₁ d₂ =>
    obtain ⟨d₁', hm₁⟩ := fam_le_sup (d_h := fun i => (d₁ i).height) fun i =>
      nonDel_conIF ih hdup (d₁ i)
        (lt_of_lt_of_le (height_qAtLeastR_lt_left hqual hr hA d₁ d₂ i) hd)
    obtain ⟨d₂', hm₂⟩ := pair_le_sup (d_h := fun i j hij => (d₂ i j hij).height) fun i j hij =>
      nonDel_antEF ih hdup (d₂ i j hij)
        (lt_of_lt_of_le (height_qAtLeastR_lt_eq hqual hr hA d₁ d₂ hij) hd)
    rw [height_qAtLeastR] at hd
    have hr' := fun i => mem_erase_antEF_of_dup hdup (hr i)
    have hA' := mem_erase_conIF_of_dup hdup hA
    exact (derivableLe_def _ _ _).mpr ⟨Deriv.qAtLeastR hqual hr' hA' d₁' d₂',
      le_trans (height_qAtLeastR_le hqual hr' hA' d₁' d₂' (fun i => le_trans (hm₁ i)
        (le_max_left _ _)) (fun i j hij => le_trans (hm₂ i j hij) (le_max_right _ _))) hd⟩
  | @uAtMostL hunqual _ _ _ _ n r a b hr hA d₀ =>
    obtain ⟨d', hm⟩ := pair_le_sup (d_h := fun i j hij => (d₀ i j hij).height) fun i j hij =>
      nonDel_antEF ih hdup (d₀ i j hij)
        (lt_of_lt_of_le (height_uAtMostL_lt hunqual hr hA d₀ hij) hd)
    rw [height_uAtMostL] at hd
    have hr' := fun i => mem_erase_antEF_of_dup hdup (hr i)
    have hA' := mem_erase_antIF_of_dup hdup hA
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.uAtMostL hunqual hr' hA' d', le_trans (height_uAtMostL_le hunqual hr' hA' d' hm) hd⟩
  | @uAtMostR hunqual _ _ _ P₀ n r a b hinj hb d₀ =>
    rw [height_uAtMostR] at hd; by_cases hm : .conIF ⟨a, .atMost n r .top⟩ = t
    · subst hm; rcases dup_head_conIF hdup with ⟨P₁, rfl⟩
      simp only [EraseTarget.erase_conIF, Multiset.erase_cons_head]
      have h1 := invertLe_uAtMostR hunqual r a b d₀.toDerivableLe
      have h2 := ctr_ms_conEF_ih ih _ _ (ctr_ms_antEF_ih ih _ _ h1 (by omega)) (by omega)
      have hb' := fun i => (notMem_indsSequent_cons_conIF (hb i)).2
      exact derivableLe_step₁ h2 (Deriv.uAtMostR hunqual hinj hb')
        (height_uAtMostR hunqual hinj hb') hd
    · have hb' := fun i => notMem_erase_cons_conIF hm (hb i); rw [erase_cons_conIF_of_ne hm]
      have h1 := nonDel_add4 ih (dupMem_of_ne_conIF hm hdup) (L₂ := 0) (L₃ := 0)
        (by simpa only [zero_add] using d₀.toDerivableLe) (by omega)
      simp only [zero_add] at h1
      exact derivableLe_step₁ h1 (Deriv.uAtMostR hunqual hinj hb')
        (height_uAtMostR hunqual hinj hb') hd
  | @uAtLeastL hunqual _ _ S₀ _ n r a b hinj hb d₀ =>
    rw [height_uAtLeastL] at hd; by_cases hm : .antIF ⟨a, .atLeast n r .top⟩ = t
    · subst hm; rcases dup_head_antIF hdup with ⟨S₁, rfl⟩
      simp only [EraseTarget.erase_antIF, Multiset.erase_cons_head]
      have h1 := invertLe_uAtLeastL hunqual r a b d₀.toDerivableLe
      have h2 := ctr_ms_conEF_ih ih _ _ (ctr_ms_antEF_ih ih _ _ h1 (by omega)) (by omega)
      have hb' := fun i => (notMem_indsSequent_cons_antIF (hb i)).2
      exact derivableLe_step₁ h2 (Deriv.uAtLeastL hunqual hinj hb')
        (height_uAtLeastL hunqual hinj hb') hd
    · have hb' := fun i => notMem_erase_cons_antIF hm (hb i); rw [erase_cons_antIF_of_ne hm]
      have h1 := nonDel_add4 ih (dupMem_of_ne_antIF hm hdup) (L₂ := 0) (L₃ := 0)
        (by simpa only [zero_add] using d₀.toDerivableLe) (by omega)
      simp only [zero_add] at h1
      exact derivableLe_step₁ h1 (Deriv.uAtLeastL hunqual hinj hb')
        (height_uAtLeastL hunqual hinj hb') hd
  | @uAtLeastR hunqual _ _ _ _ n r a b hr hA d₀ =>
    obtain ⟨d', hm⟩ := pair_le_sup (d_h := fun i j hij => (d₀ i j hij).height) fun i j hij =>
      nonDel_antEF ih hdup (d₀ i j hij)
        (lt_of_lt_of_le (height_uAtLeastR_lt hunqual hr hA d₀ hij) hd)
    rw [height_uAtLeastR] at hd
    have hr' := fun i => mem_erase_antEF_of_dup hdup (hr i)
    have hA' := mem_erase_conIF_of_dup hdup hA
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.uAtLeastR hunqual hr' hA' d', le_trans (height_uAtLeastR_le hunqual hr' hA' d' hm) hd⟩
  | eql heq d₀ =>
    rw [height_eql] at hd
    exact derivableLe_step₁ (nonDel_antEF ih hdup d₀ (by omega)) (Deriv.eql heq) (height_eql heq) hd
  | eqeucl heq hab hac d₀ =>
    rw [height_eqeucl] at hd
    exact derivableLe_step₁ (nonDel_antEF ih hdup d₀ (by omega))
      (Deriv.eqeucl heq (mem_erase_antEF_of_dup hdup hab) (mem_erase_antEF_of_dup hdup hac))
      (height_eqeucl heq _ _) hd
  | eqrepli heq hab ha d₀ =>
    rw [height_eqrepli] at hd
    exact derivableLe_step₁ (nonDel_antIF ih hdup d₀ (by omega))
      (Deriv.eqrepli heq (mem_erase_antEF_of_dup hdup hab) (mem_erase_antIF_of_dup hdup ha))
      (height_eqrepli heq _ _) hd
  | eqreplii heq hab hF hrep d₀ =>
    rw [height_eqreplii] at hd
    exact derivableLe_step₁ (nonDel_antEF ih hdup d₀ (by omega))
      (Deriv.eqreplii heq (mem_erase_antEF_of_dup hdup hab) (mem_erase_antEF_of_dup hdup hF) hrep)
      (height_eqreplii heq _ _ hrep) hd
  | @ineql hineq R₀ _ _ _ a b d₀ =>
    rw [height_ineql] at hd; by_cases hm : .antEF (.ineq a b) = t
    · subst hm; rcases dup_head_antEF hdup with ⟨R₁, rfl⟩
      simp only [EraseTarget.erase_antEF, Multiset.erase_cons_head]
      exact derivableLe_step₁
        (ctr_conEF_at ih (.eq a b) (invertLe_ineql a b d₀.toDerivableLe) (by omega))
        (Deriv.ineql hineq) (height_ineql hineq) hd
    · rw [erase_cons_antEF_of_ne hm]
      exact derivableLe_step₁ (nonDel_conEF ih (dupMem_of_ne_antEF hm hdup) d₀ (by omega))
        (Deriv.ineql hineq) (height_ineql hineq) hd
  | @ineqr hineq _ Q₀ _ _ a b d₀ =>
    rw [height_ineqr] at hd; by_cases hm : .conEF (.ineq a b) = t
    · subst hm; rcases dup_head_conEF hdup with ⟨Q₁, rfl⟩
      simp only [EraseTarget.erase_conEF, Multiset.erase_cons_head]
      exact derivableLe_step₁
        (ctr_antEF_at ih (.eq a b) (invertLe_ineqr a b d₀.toDerivableLe) (by omega))
        (Deriv.ineqr hineq) (height_ineqr hineq) hd
    · rw [erase_cons_conEF_of_ne hm]
      exact derivableLe_step₁ (nonDel_antEF ih (dupMem_of_ne_conEF hm hdup) d₀ (by omega))
        (Deriv.ineqr hineq) (height_ineqr hineq) hd
  | @rnegl hneg R₀ _ _ _ r a b d₀ =>
    rw [height_rnegl] at hd; by_cases hm : .antEF (.negRole r a b) = t
    · subst hm; rcases dup_head_antEF hdup with ⟨R₁, rfl⟩
      simp only [EraseTarget.erase_antEF, Multiset.erase_cons_head]
      exact derivableLe_step₁
        (ctr_conEF_at ih (.role r a b) (invertLe_rnegl r a b d₀.toDerivableLe) (by omega))
        (Deriv.rnegl hneg) (height_rnegl hneg) hd
    · rw [erase_cons_antEF_of_ne hm]
      exact derivableLe_step₁ (nonDel_conEF ih (dupMem_of_ne_antEF hm hdup) d₀ (by omega))
        (Deriv.rnegl hneg) (height_rnegl hneg) hd
  | @rnegr hneg _ Q₀ _ _ r a b d₀ =>
    rw [height_rnegr] at hd; by_cases hm : .conEF (.negRole r a b) = t
    · subst hm; rcases dup_head_conEF hdup with ⟨Q₁, rfl⟩
      simp only [EraseTarget.erase_conEF, Multiset.erase_cons_head]
      exact derivableLe_step₁
        (ctr_antEF_at ih (.role r a b) (invertLe_rnegr r a b d₀.toDerivableLe) (by omega))
        (Deriv.rnegr hneg) (height_rnegr hneg) hd
    · rw [erase_cons_conEF_of_ne hm]
      exact derivableLe_step₁ (nonDel_antEF ih (dupMem_of_ne_conEF hm hdup) d₀ (by omega))
        (Deriv.rnegr hneg) (height_rnegr hneg) hd
  | univl huniv d₀ =>
    rw [height_univl] at hd
    exact derivableLe_step₁ (nonDel_antEF ih hdup d₀ (by omega))
      (Deriv.univl huniv) (height_univl huniv) hd
  | @selfl hself _ _ S₀ _ r a d₀ =>
    rw [height_selfl] at hd; by_cases hm : .antIF ⟨a, .self r⟩ = t
    · subst hm; rcases dup_head_antIF hdup with ⟨S₁, rfl⟩
      simp only [EraseTarget.erase_antIF, Multiset.erase_cons_head]
      exact derivableLe_step₁
        (ctr_antEF_at ih (.role r a a) (invertLe_selfl r a d₀.toDerivableLe) (by omega))
        (Deriv.selfl hself) (height_selfl hself) hd
    · rw [erase_cons_antIF_of_ne hm]
      exact derivableLe_step₁ (nonDel_antEF ih (dupMem_of_ne_antIF hm hdup) d₀ (by omega))
        (Deriv.selfl hself) (height_selfl hself) hd
  | @selfr hself _ _ _ P₀ r a d₀ =>
    rw [height_selfr] at hd; by_cases hm : .conIF ⟨a, .self r⟩ = t
    · subst hm; rcases dup_head_conIF hdup with ⟨P₁, rfl⟩
      simp only [EraseTarget.erase_conIF, Multiset.erase_cons_head]
      exact derivableLe_step₁
        (ctr_conEF_at ih (.role r a a) (invertLe_selfr r a d₀.toDerivableLe) (by omega))
        (Deriv.selfr hself) (height_selfr hself) hd
    · rw [erase_cons_conIF_of_ne hm]
      exact derivableLe_step₁ (nonDel_conEF ih (dupMem_of_ne_conIF hm hdup) d₀ (by omega))
        (Deriv.selfr hself) (height_selfr hself) hd

end ContractionCore

section PublicSingleContraction

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq Ind] [Infinite Ind] {cfg : CalcSpec RelSym} {h : ℕ}
variable {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
variable {S P : Multiset (IntFormula CName RName Ind)}

/-- Height-preserving single-formula contraction on antecedent external formulae (`antEF`). -/
theorem derivableLe_ctr_antEF (F : ExtFormula CName RName Ind RelSym)
    (hd : DerivableLe cfg h ⟨F ::ₘ F ::ₘ R, S, P, Q⟩) : DerivableLe cfg h ⟨F ::ₘ R, S, P, Q⟩ := by
  classical
  simpa only [EraseTarget.erase_antEF, Multiset.erase_cons_head] using
    derivableLe_ctr_dupMem (t := .antEF F) (by simp) hd

/-- Height-preserving single-formula contraction on antecedent internal formulae (`antIF`). -/
theorem derivableLe_ctr_antIF (X : IntFormula CName RName Ind)
    (hd : DerivableLe cfg h ⟨R, X ::ₘ X ::ₘ S, P, Q⟩) : DerivableLe cfg h ⟨R, X ::ₘ S, P, Q⟩ := by
  classical
  simpa only [EraseTarget.erase_antIF, Multiset.erase_cons_head] using
    derivableLe_ctr_dupMem (t := .antIF X) (by simp) hd

/-- Height-preserving single-formula contraction on consequent internal formulae (`conIF`). -/
theorem derivableLe_ctr_conIF (X : IntFormula CName RName Ind)
    (hd : DerivableLe cfg h ⟨R, S, X ::ₘ X ::ₘ P, Q⟩) : DerivableLe cfg h ⟨R, S, X ::ₘ P, Q⟩ := by
  classical
  simpa only [EraseTarget.erase_conIF, Multiset.erase_cons_head] using
    derivableLe_ctr_dupMem (t := .conIF X) (by simp) hd

/-- Height-preserving single-formula contraction on consequent external formulae (`conEF`). -/
theorem derivableLe_ctr_conEF (F : ExtFormula CName RName Ind RelSym)
    (hd : DerivableLe cfg h ⟨R, S, P, F ::ₘ F ::ₘ Q⟩) : DerivableLe cfg h ⟨R, S, P, F ::ₘ Q⟩ := by
  classical
  simpa only [EraseTarget.erase_conEF, Multiset.erase_cons_head] using
    derivableLe_ctr_dupMem (t := .conEF F) (by simp) hd

end PublicSingleContraction

end

end Papers.arxiv_2206_09020
