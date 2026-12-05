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
public import Mathlib.Basic.Finite.Defs

import Papers.arxiv_2206_09020.StructuralSubst

/-!
# Weakening, Inert Formula Dropping, and General Identity for `G3ALC*`

Height-preserving admissibility of left, right, and combined weakening (`wkl`, `wkr`, `wk`),
height-preserving elimination of inert `⊤` on the left (`dropTopL`) and `⊥` on the right
(`dropBotR`), and general identity axioms for all complex concepts (IFs) and external formulae
(EFs) in `G3ALC*`.

## Main declarations

- `derivableLe_wk`, `derivableLe_wkl`, `derivableLe_wkr`, `derivable_wk`, `derivable_wkl`,
  `derivable_wkr`: height-preserving admissibility of weakening (`thm:admissible-rules` (iii)).
- `derivableLe_dropTopL`, `derivable_dropTopL`, `derivableLe_dropTopL_list`,
  `derivableLe_dropTopL_ofFn`: height-preserving elimination of antecedent `⟨a, .top⟩`.
- `derivableLe_dropBotR`, `derivable_dropBotR`, `derivableLe_dropBotR_list`,
  `derivableLe_dropBotR_ofFn`: height-preserving elimination of consequent `⟨a, .bot⟩`.
- `derivable_id_if`, `derivable_id_ef`: general identity axioms for all well-formed concepts and
  external formulae (`thm:admissible-rules` (i)).

## Source correspondence

- `body-2.tex` (Section 3.3, `fig:structural-rules`,
  `thm:admissible-rules`): general identity and height-preserving admissibility of `wkl` and `wkr`.
- `appendix.tex`: formula-weight induction for general identity and
  height induction for structural rules.

## Formalization Notes

None in this module; all proofs operate directly on the repaired `Deriv` inductive in
`Papers/arxiv_2206_09020/Calculus.lean`.
-/

namespace Papers.arxiv_2206_09020

public section

universe u₁ u₂ u₃ u₄

/-! ### Height-Preserving Admissibility of Weakening (`wk`, `wkl`, `wkr`) -/

section Weakening

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq Ind] {cfg : CalcSpec RelSym}

private lemma add_cons_multiset {α : Type*} (s t : Multiset α) (x : α) :
    s + (x ::ₘ t) = x ::ₘ (s + t) := by
  rw [add_comm, Multiset.cons_add, add_comm]

private lemma wkMem {α : Type*} {s t : Multiset α} {x : α} (h : x ∈ t) : x ∈ s + t :=
  Multiset.mem_add.mpr (.inr h)

private lemma wk_ih {h : ℕ} {R' Q' : Multiset (ExtFormula CName RName Ind RelSym)}
    {S' P' : Multiset (IntFormula CName RName Ind)}
    (ih : ∀ m < h, ∀ {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)},
      DerivableLe cfg m ⟨R, S, P, Q⟩ → DerivableLe cfg m ⟨R' + R, S' + S, P' + P, Q' + Q⟩)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (d₀ : Deriv cfg ⟨R, S, P, Q⟩) (hlt : d₀.height < h) :
    DerivableLe cfg d₀.height ⟨R' + R, S' + S, P' + P, Q' + Q⟩ :=
  ih d₀.height hlt d₀.toDerivableLe

variable [Infinite Ind]

private lemma wk_qualNum_step {h m₀ k : ℕ} (hm₀ : m₀ < h)
    {R₀ Q₀ R' Q' : Multiset (ExtFormula CName RName Ind RelSym)}
    {S₀ P₀ S' P' : Multiset (IntFormula CName RName Ind)}
    (ih : ∀ m < h, ∀ {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)},
      DerivableLe cfg m ⟨R, S, P, Q⟩ → DerivableLe cfg m ⟨R' + R, S' + S, P' + P, Q' + Q⟩)
    {r : Role RName} {x : Ind} {A : Concept CName RName Ind} {f : Fin k → Ind}
    (used : Finset Ind) (hinj : Function.Injective f) (hx : ∀ i, x ≠ f i)
    (hA : ∀ i, f i ∉ indsConcept A) (hf_base : ∀ i, f i ∉ indsSequent ⟨R₀, S₀, P₀, Q₀⟩)
    {d₀ : Deriv cfg ⟨Multiset.ofList (List.ofFn fun i : Fin k => .role r x (f i)) + R₀,
      Multiset.ofList (List.ofFn fun i : Fin k => ⟨f i, A⟩) + S₀, P₀,
      Multiset.ofList (ltEqList f) + Q₀⟩} (hd₀ : d₀.height ≤ m₀) :
    ∃ f' : Fin k → Ind, Function.Injective f' ∧
      (∀ i, f' i ∉ indsSequent ⟨R', S', P', Q'⟩ ∧ f' i ∉ used) ∧
      DerivableLe cfg m₀
        ⟨Multiset.ofList (List.ofFn fun i : Fin k => .role r x (f' i)) + (R' + R₀),
          Multiset.ofList (List.ofFn fun i : Fin k => ⟨f' i, A⟩) + (S' + S₀),
          P' + P₀,
          Multiset.ofList (ltEqList f') + (Q' + Q₀)⟩ := by
  obtain ⟨f', hinj', hf', h1⟩ := rename_qualNum_premise
    (fun {s'} b' a' hs' => derivableLe_sub hs')
    (indsSequent ⟨R', S', P', Q'⟩ ∪ used) hinj hx hA hf_base hd₀
  simp only [Finset.mem_union, not_or] at hf'
  have h2 := ih m₀ hm₀ h1
  rw [add_left_comm R', add_left_comm S', add_left_comm Q'] at h2
  exact ⟨f', hinj', hf', h2⟩

private lemma wk_unqualNum_step {h m₀ k : ℕ} (hm₀ : m₀ < h)
    {R₀ Q₀ R' Q' : Multiset (ExtFormula CName RName Ind RelSym)}
    {S₀ P₀ S' P' : Multiset (IntFormula CName RName Ind)}
    (ih : ∀ m < h, ∀ {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)},
      DerivableLe cfg m ⟨R, S, P, Q⟩ → DerivableLe cfg m ⟨R' + R, S' + S, P' + P, Q' + Q⟩)
    {r : Role RName} {x : Ind} {f : Fin k → Ind}
    (used : Finset Ind) (hinj : Function.Injective f) (hx : ∀ i, x ≠ f i)
    (hf_base : ∀ i, f i ∉ indsSequent ⟨R₀, S₀, P₀, Q₀⟩)
    {d₀ : Deriv cfg ⟨Multiset.ofList (List.ofFn fun i : Fin k => .role r x (f i)) + R₀, S₀, P₀,
      Multiset.ofList (ltEqList f) + Q₀⟩} (hd₀ : d₀.height ≤ m₀) :
    ∃ f' : Fin k → Ind, Function.Injective f' ∧
      (∀ i, f' i ∉ indsSequent ⟨R', S', P', Q'⟩ ∧ f' i ∉ used) ∧
      DerivableLe cfg m₀
        ⟨Multiset.ofList (List.ofFn fun i : Fin k => .role r x (f' i)) + (R' + R₀),
          S' + S₀, P' + P₀,
          Multiset.ofList (ltEqList f') + (Q' + Q₀)⟩ := by
  obtain ⟨f', hinj', hf', h1⟩ := rename_unqualNum_premise
    (fun {s'} b' a' hs' => derivableLe_sub hs')
    (indsSequent ⟨R', S', P', Q'⟩ ∪ used) hinj hx hf_base hd₀
  simp only [Finset.mem_union, not_or] at hf'
  have h2 := ih m₀ hm₀ h1
  rw [add_left_comm R', add_left_comm Q'] at h2
  exact ⟨f', hinj', hf', h2⟩

private lemma derivableLe_wk_aux {h : ℕ}
    {R Q R' Q' : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P S' P' : Multiset (IntFormula CName RName Ind)}
    (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨R' + R, S' + S, P' + P, Q' + Q⟩ := by
  refine Nat.strong_induction_on
    (motive := fun k => ∀ {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)},
      DerivableLe cfg k ⟨R, S, P, Q⟩ → DerivableLe cfg k ⟨R' + R, S' + S, P' + P, Q' + Q⟩)
    h (fun h ih R Q S P hd => ?_) hd
  rw [derivableLe_def] at hd; rcases hd with ⟨d, hd⟩
  cases d with
  | idc hL hR => exact (derivableLe_def _ _ _).mpr ⟨Deriv.idc (wkMem hL) (wkMem hR), by simp⟩
  | idrRole hL hR =>
    exact (derivableLe_def _ _ _).mpr ⟨Deriv.idrRole (wkMem hL) (wkMem hR), by simp⟩
  | idrEq heq hL hR =>
    exact (derivableLe_def _ _ _).mpr ⟨Deriv.idrEq heq (wkMem hL) (wkMem hR), by simp⟩
  | botl hmem => exact (derivableLe_def _ _ _).mpr ⟨Deriv.botl (wkMem hmem), by simp⟩
  | topr hmem => exact (derivableLe_def _ _ _).mpr ⟨Deriv.topr (wkMem hmem), by simp⟩
  | nomrii hnom hmem =>
    exact (derivableLe_def _ _ _).mpr ⟨Deriv.nomrii hnom (wkMem hmem), by simp⟩
  | eqr heq hmem => exact (derivableLe_def _ _ _).mpr ⟨Deriv.eqr heq (wkMem hmem), by simp⟩
  | univr huniv hmem =>
    exact (derivableLe_def _ _ _).mpr ⟨Deriv.univr huniv (wkMem hmem), by simp⟩
  | botr d₀ =>
    rw [height_botr] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset] at hs; exact derivableLe_step₁ hs Deriv.botr height_botr hd
  | topl d₀ =>
    rw [height_topl] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset] at hs; exact derivableLe_step₁ hs Deriv.topl height_topl hd
  | negl d₀ =>
    rw [height_negl] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset] at hs ⊢; exact derivableLe_step₁ hs Deriv.negl height_negl hd
  | negr d₀ =>
    rw [height_negr] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset] at hs ⊢; exact derivableLe_step₁ hs Deriv.negr height_negr hd
  | disl d₁ d₂ =>
    rw [height_disl] at hd
    have hs₁ := wk_ih ih d₁ (by omega); have hs₂ := wk_ih ih d₂ (by omega)
    rw [add_cons_multiset] at hs₁ hs₂ ⊢; exact derivableLe_step₂ hs₁ hs₂ Deriv.disl height_disl hd
  | disr d₀ =>
    rw [height_disr] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset, add_cons_multiset] at hs; rw [add_cons_multiset]
    exact derivableLe_step₁ hs Deriv.disr height_disr hd
  | conl d₀ =>
    rw [height_conl] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset, add_cons_multiset] at hs; rw [add_cons_multiset]
    exact derivableLe_step₁ hs Deriv.conl height_conl hd
  | conr d₁ d₂ =>
    rw [height_conr] at hd
    have hs₁ := wk_ih ih d₁ (by omega); have hs₂ := wk_ih ih d₂ (by omega)
    rw [add_cons_multiset] at hs₁ hs₂ ⊢; exact derivableLe_step₂ hs₁ hs₂ Deriv.conr height_conr hd
  | gcil hgci d₁ d₂ =>
    rw [height_gcil] at hd
    have hs₁ := wk_ih ih d₁ (by omega); have hs₂ := wk_ih ih d₂ (by omega)
    rw [add_cons_multiset] at hs₁ hs₂
    exact derivableLe_step₂ hs₁ hs₂ (Deriv.gcil (wkMem hgci)) (height_gcil (wkMem hgci)) hd
  | @gcir _ Q₀ _ _ c A B hc d₀ =>
    rw [height_gcir] at hd
    let s_concl : Sequent CName RName Ind RelSym := ⟨R, S, P, .gci A B ::ₘ Q₀⟩
    obtain ⟨c', hc', h₁⟩ := rename_gcir_premise (fun {s'} b' a' hs' => derivableLe_sub hs')
      (indsSequent ⟨R', S', P', Q'⟩ ∪ indsSequent s_concl) hc le_rfl
    simp only [Finset.mem_union, not_or] at hc'
    have h₂ := ih d₀.height (by omega) h₁
    rw [add_cons_multiset, add_cons_multiset] at h₂
    have hc'_wk : c' ∉ indsSequent ⟨R' + R, S' + S, P' + P, .gci A B ::ₘ (Q' + Q₀)⟩ := by
      rw [← add_cons_multiset]; exact notMem_indsSequent_add hc'.1 hc'.2
    rw [add_cons_multiset]
    exact derivableLe_step₁ h₂ (Deriv.gcir hc'_wk) (height_gcir hc'_wk) hd
  | @exl _ _ S₀ _ r x c A hc d₀ =>
    rw [height_exl] at hd
    let s_concl : Sequent CName RName Ind RelSym := ⟨R, ⟨x, .ex r A⟩ ::ₘ S₀, P, Q⟩
    obtain ⟨c', hc', h₁⟩ := rename_exl_premise (fun {s'} b' a' hs' => derivableLe_sub hs')
      (indsSequent ⟨R', S', P', Q'⟩ ∪ indsSequent s_concl) hc le_rfl
    simp only [Finset.mem_union, not_or] at hc'
    have h₂ := ih d₀.height (by omega) h₁
    rw [add_cons_multiset, add_cons_multiset] at h₂
    have hc'_wk : c' ∉ indsSequent ⟨R' + R, ⟨x, .ex r A⟩ ::ₘ (S' + S₀), P' + P, Q' + Q⟩ := by
      rw [← add_cons_multiset]; exact notMem_indsSequent_add hc'.1 hc'.2
    rw [add_cons_multiset]
    exact derivableLe_step₁ h₂ (Deriv.exl hc'_wk) (height_exl hc'_wk) hd
  | exr hr hA d₀ =>
    rw [height_exr] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset] at hs
    exact derivableLe_step₁ hs (Deriv.exr (wkMem hr) (wkMem hA))
      (height_exr (wkMem hr) (wkMem hA)) hd
  | alll hr hA d₀ =>
    rw [height_alll] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset] at hs
    exact derivableLe_step₁ hs (Deriv.alll (wkMem hr) (wkMem hA))
      (height_alll (wkMem hr) (wkMem hA)) hd
  | @allr _ _ _ P₀ r x c A hc d₀ =>
    rw [height_allr] at hd
    let s_concl : Sequent CName RName Ind RelSym := ⟨R, S, ⟨x, .all r A⟩ ::ₘ P₀, Q⟩
    obtain ⟨c', hc', h₁⟩ := rename_allr_premise (fun {s'} b' a' hs' => derivableLe_sub hs')
      (indsSequent ⟨R', S', P', Q'⟩ ∪ indsSequent s_concl) hc le_rfl
    simp only [Finset.mem_union, not_or] at hc'
    have h₂ := ih d₀.height (by omega) h₁
    rw [add_cons_multiset, add_cons_multiset] at h₂
    have hc'_wk : c' ∉ indsSequent ⟨R' + R, S' + S, ⟨x, .all r A⟩ ::ₘ (P' + P₀), Q' + Q⟩ := by
      rw [← add_cons_multiset]; exact notMem_indsSequent_add hc'.1 hc'.2
    rw [add_cons_multiset]
    exact derivableLe_step₁ h₂ (Deriv.allr hc'_wk) (height_allr hc'_wk) hd
  | @ddrl _ _ _ _ rel roles sch f hsch hlen hrra hant d₀ =>
    obtain ⟨d', hm⟩ := fam_le_sup (d_h := fun i => (d₀ i).height) fun i => by
      have hs := wk_ih ih (d₀ i)
        (lt_of_lt_of_le (height_ddrl_lt hsch hlen hrra hant d₀ i) hd)
      rwa [add_cons_multiset] at hs
    rw [height_ddrl] at hd
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.ddrl hsch hlen (wkMem hrra) (fun x hx => wkMem (hant x hx)) d',
        le_trans (height_ddrl_le hsch hlen _ _ d' hm) hd⟩
  | @ddrr _ Q₀ _ _ rel roles sch f hsch hlen hinj hf d₀ =>
    rw [height_ddrr] at hd
    let s_concl : Sequent CName RName Ind RelSym := ⟨R, S, P, .rra rel roles ::ₘ Q₀⟩
    obtain ⟨f', hinj', hf', h1⟩ := rename_ddrr_step
      (fun {s'} b' a' hs' => derivableLe_sub hs')
      (indsSequent ⟨R', S', P', Q'⟩ ∪ indsSequent s_concl) hinj
      (fun i => (notMem_indsSequent_cons_conEF (hf i)).2) le_rfl
    simp only [Finset.mem_union, not_or] at hf'
    have h₂ := ih d₀.height (by omega) h1
    rw [add_left_comm R', add_left_comm Q'] at h₂
    have hf'_wk : ∀ i, f' i ∉ indsSequent ⟨R' + R, S' + S, P' + P,
        .rra rel roles ::ₘ (Q' + Q₀)⟩ := fun i => by
      rw [← add_cons_multiset]; exact notMem_indsSequent_add (hf' i).1 (hf' i).2
    rw [add_cons_multiset]
    exact derivableLe_step₁ h₂ (Deriv.ddrr hsch hlen hinj' hf'_wk)
      (height_ddrr hsch hlen hinj' hf'_wk) hd
  | @compl hcomp R₀ _ _ _ r s₀ x c z hc d₀ =>
    rw [height_compl] at hd
    let s_concl : Sequent CName RName Ind RelSym := ⟨.comp r s₀ x z ::ₘ R₀, S, P, Q⟩
    obtain ⟨c', hc', h₁⟩ := rename_compl_premise (fun {s'} b' a' hs' => derivableLe_sub hs')
      (indsSequent ⟨R', S', P', Q'⟩ ∪ indsSequent s_concl) hc le_rfl
    simp only [Finset.mem_union, not_or] at hc'
    have h₂ := ih d₀.height (by omega) h₁
    rw [add_cons_multiset, add_cons_multiset] at h₂
    have hc'_wk : c' ∉ indsSequent ⟨.comp r s₀ x z ::ₘ (R' + R₀), S' + S, P' + P, Q' + Q⟩ := by
      rw [← add_cons_multiset]; exact notMem_indsSequent_add hc'.1 hc'.2
    rw [add_cons_multiset]
    exact derivableLe_step₁ h₂ (Deriv.compl hcomp hc'_wk) (height_compl hcomp hc'_wk) hd
  | compr hcomp hr d₁ d₂ =>
    rw [height_compr] at hd
    have hs₁ := wk_ih ih d₁ (by omega); have hs₂ := wk_ih ih d₂ (by omega)
    rw [add_cons_multiset] at hs₁ hs₂
    exact derivableLe_step₂ hs₁ hs₂ (Deriv.compr hcomp (wkMem hr))
      (height_compr hcomp (wkMem hr)) hd
  | crial hcria hloc d₁ d₂ =>
    rw [height_crial] at hd
    have hs₁ := wk_ih ih d₁ (by omega); have hs₂ := wk_ih ih d₂ (by omega)
    rw [add_cons_multiset] at hs₁ hs₂
    exact derivableLe_step₂ hs₁ hs₂ (Deriv.crial hcria (wkMem hloc))
      (height_crial hcria (wkMem hloc)) hd
  | @criar hcria _ Q₀ _ _ lhs rhs x y hne hx hy d₀ =>
    rw [height_criar] at hd
    let s_concl : Sequent CName RName Ind RelSym := ⟨R, S, P, .cria lhs rhs ::ₘ Q₀⟩
    obtain ⟨x', y', hne', hx', hy', h₁⟩ := rename_criar_premise
      (fun {s'} b' a' hs' => derivableLe_sub hs')
      (indsSequent ⟨R', S', P', Q'⟩ ∪ indsSequent s_concl) hne hx hy le_rfl
    simp only [Finset.mem_union, not_or] at hx' hy'
    have h₃ := ih d₀.height (by omega) h₁
    rw [add_cons_multiset, add_cons_multiset] at h₃
    have hx'_wk : x' ∉ indsSequent ⟨R' + R, S' + S, P' + P, .cria lhs rhs ::ₘ (Q' + Q₀)⟩ := by
      rw [← add_cons_multiset]; exact notMem_indsSequent_add hx'.1 hx'.2
    have hy'_wk : y' ∉ indsSequent ⟨R' + R, S' + S, P' + P, .cria lhs rhs ::ₘ (Q' + Q₀)⟩ := by
      rw [← add_cons_multiset]; exact notMem_indsSequent_add hy'.1 hy'.2
    rw [add_cons_multiset]
    exact derivableLe_step₁ h₃ (Deriv.criar hcria hne' hx'_wk hy'_wk)
      (height_criar hcria hne' hx'_wk hy'_wk) hd
  | noml hnom ha d₀ =>
    rw [height_noml] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset] at hs
    exact derivableLe_step₁ hs (Deriv.noml hnom (wkMem ha)) (height_noml hnom (wkMem ha)) hd
  | nomr hnom ha d₀ =>
    rw [height_nomr] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset] at hs
    exact derivableLe_step₁ hs (Deriv.nomr hnom (wkMem ha)) (height_nomr hnom (wkMem ha)) hd
  | nomlii hnom d₀ =>
    rw [height_nomlii] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset] at hs
    exact derivableLe_step₁ hs (Deriv.nomlii hnom) (height_nomlii hnom) hd
  | invi hinv hr d₀ =>
    rw [height_invi] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset] at hs
    exact derivableLe_step₁ hs (Deriv.invi hinv (wkMem hr)) (height_invi hinv (wkMem hr)) hd
  | invii hinv hr d₀ =>
    rw [height_invii] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset] at hs
    exact derivableLe_step₁ hs (Deriv.invii hinv (wkMem hr)) (height_invii hinv (wkMem hr)) hd
  | inviii hinv hr d₀ =>
    rw [height_inviii] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset] at hs
    exact derivableLe_step₁ hs (Deriv.inviii hinv (wkMem hr)) (height_inviii hinv (wkMem hr)) hd
  | inviv hinv hr d₀ =>
    rw [height_inviv] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset] at hs
    exact derivableLe_step₁ hs (Deriv.inviv hinv (wkMem hr)) (height_inviv hinv (wkMem hr)) hd
  | @qAtMostL hqual _ _ _ _ n r x A f hr hA d₁ d₂ =>
    obtain ⟨d₁', hm₁⟩ := fam_le_sup (d_h := fun i => (d₁ i).height) fun i => by
      have hs := wk_ih ih (d₁ i) (lt_of_lt_of_le (height_qAtMostL_lt_left hqual hr hA d₁ d₂ i) hd)
      rwa [add_cons_multiset] at hs
    obtain ⟨d₂', hm₂⟩ := pair_le_sup (d_h := fun i j hij => (d₂ i j hij).height) fun i j hij => by
      have hs := wk_ih ih (d₂ i j hij)
        (lt_of_lt_of_le (height_qAtMostL_lt_eq hqual hr hA d₁ d₂ hij) hd)
      rwa [add_cons_multiset] at hs
    rw [height_qAtMostL] at hd
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.qAtMostL hqual (fun i => wkMem (hr i)) (wkMem hA) d₁' d₂',
        le_trans (height_qAtMostL_le hqual _ _ _ _ (fun i => le_trans (hm₁ i) (le_max_left _ _))
          (fun i j hij => le_trans (hm₂ i j hij) (le_max_right _ _))) hd⟩
  | @qAtMostR hqual _ _ _ P₀ n r x A f hinj hf d₀ =>
    rw [height_qAtMostR] at hd
    let s_concl : Sequent CName RName Ind RelSym := ⟨R, S, ⟨x, .atMost n r A⟩ ::ₘ P₀, Q⟩
    have hf_if := fun i => (notMem_indsSequent_cons_conIF (hf i)).1
    obtain ⟨f', hinj', hf', h₂⟩ := wk_qualNum_step (m₀ := d₀.height) (by omega) ih
      (indsSequent s_concl) hinj
      (fun i h => hf_if i (by rw [indsIF_def, Finset.mem_insert]; exact .inl h.symm))
      (fun i h => hf_if i (by rw [indsIF_def, Finset.mem_insert, indsConcept_atMost]; exact .inr h))
      (fun i => (notMem_indsSequent_cons_conIF (hf i)).2) le_rfl
    have hf'_wk : ∀ i, f' i ∉ indsSequent ⟨R' + R, S' + S,
        ⟨x, .atMost n r A⟩ ::ₘ (P' + P₀), Q' + Q⟩ := fun i => by
      rw [← add_cons_multiset]; exact notMem_indsSequent_add (hf' i).1 (hf' i).2
    rw [add_cons_multiset]
    exact derivableLe_step₁ h₂ (Deriv.qAtMostR hqual hinj' hf'_wk)
      (height_qAtMostR hqual hinj' hf'_wk) hd
  | @qAtLeastL hqual _ _ S₀ _ n r x A f hinj hf d₀ =>
    rw [height_qAtLeastL] at hd
    let s_concl : Sequent CName RName Ind RelSym := ⟨R, ⟨x, .atLeast n r A⟩ ::ₘ S₀, P, Q⟩
    have hf_if := fun i => (notMem_indsSequent_cons_antIF (hf i)).1
    obtain ⟨f', hinj', hf', h₂⟩ := wk_qualNum_step (m₀ := d₀.height) (by omega) ih
      (indsSequent s_concl) hinj
      (fun i h => hf_if i (by rw [indsIF_def, Finset.mem_insert]; exact .inl h.symm))
      (fun i h => hf_if i (by
        rw [indsIF_def, Finset.mem_insert, indsConcept_atLeast]; exact .inr h))
      (fun i => (notMem_indsSequent_cons_antIF (hf i)).2) le_rfl
    have hf'_wk : ∀ i, f' i ∉ indsSequent ⟨R' + R,
        ⟨x, .atLeast n r A⟩ ::ₘ (S' + S₀), P' + P, Q' + Q⟩ := fun i => by
      rw [← add_cons_multiset]; exact notMem_indsSequent_add (hf' i).1 (hf' i).2
    rw [add_cons_multiset]
    exact derivableLe_step₁ h₂ (Deriv.qAtLeastL hqual hinj' hf'_wk)
      (height_qAtLeastL hqual hinj' hf'_wk) hd
  | @qAtLeastR hqual _ _ _ _ n r x A f hr hA d₁ d₂ =>
    obtain ⟨d₁', hm₁⟩ := fam_le_sup (d_h := fun i => (d₁ i).height) fun i => by
      have hs := wk_ih ih (d₁ i)
        (lt_of_lt_of_le (height_qAtLeastR_lt_left hqual hr hA d₁ d₂ i) hd)
      rwa [add_cons_multiset] at hs
    obtain ⟨d₂', hm₂⟩ := pair_le_sup (d_h := fun i j hij => (d₂ i j hij).height) fun i j hij => by
      have hs := wk_ih ih (d₂ i j hij)
        (lt_of_lt_of_le (height_qAtLeastR_lt_eq hqual hr hA d₁ d₂ hij) hd)
      rwa [add_cons_multiset] at hs
    rw [height_qAtLeastR] at hd
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.qAtLeastR hqual (fun i => wkMem (hr i)) (wkMem hA) d₁' d₂',
        le_trans (height_qAtLeastR_le hqual _ _ _ _ (fun i => le_trans (hm₁ i) (le_max_left _ _))
          (fun i j hij => le_trans (hm₂ i j hij) (le_max_right _ _))) hd⟩
  | @uAtMostL hunqual _ _ _ _ n r x f hr hA d₀ =>
    obtain ⟨d', hm⟩ := pair_le_sup (d_h := fun i j hij => (d₀ i j hij).height) fun i j hij => by
      have hs := wk_ih ih (d₀ i j hij)
        (lt_of_lt_of_le (height_uAtMostL_lt hunqual hr hA d₀ hij) hd)
      rwa [add_cons_multiset] at hs
    rw [height_uAtMostL] at hd
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.uAtMostL hunqual (fun i => wkMem (hr i)) (wkMem hA) d',
        le_trans (height_uAtMostL_le hunqual _ _ _ hm) hd⟩
  | @uAtMostR hunqual _ _ _ P₀ n r x f hinj hf d₀ =>
    rw [height_uAtMostR] at hd
    let s_concl : Sequent CName RName Ind RelSym := ⟨R, S, ⟨x, .atMost n r .top⟩ ::ₘ P₀, Q⟩
    have hf_if := fun i => (notMem_indsSequent_cons_conIF (hf i)).1
    obtain ⟨f', hinj', hf', h₂⟩ := wk_unqualNum_step (m₀ := d₀.height) (by omega) ih
      (indsSequent s_concl) hinj
      (fun i h => hf_if i (by rw [indsIF_def, Finset.mem_insert]; exact .inl h.symm))
      (fun i => (notMem_indsSequent_cons_conIF (hf i)).2) le_rfl
    have hf'_wk : ∀ i, f' i ∉ indsSequent ⟨R' + R, S' + S,
        ⟨x, .atMost n r .top⟩ ::ₘ (P' + P₀), Q' + Q⟩ := fun i => by
      rw [← add_cons_multiset]; exact notMem_indsSequent_add (hf' i).1 (hf' i).2
    rw [add_cons_multiset]
    exact derivableLe_step₁ h₂ (Deriv.uAtMostR hunqual hinj' hf'_wk)
      (height_uAtMostR hunqual hinj' hf'_wk) hd
  | @uAtLeastL hunqual _ _ S₀ _ n r x f hinj hf d₀ =>
    rw [height_uAtLeastL] at hd
    let s_concl : Sequent CName RName Ind RelSym := ⟨R, ⟨x, .atLeast n r .top⟩ ::ₘ S₀, P, Q⟩
    have hf_if := fun i => (notMem_indsSequent_cons_antIF (hf i)).1
    obtain ⟨f', hinj', hf', h₂⟩ := wk_unqualNum_step (m₀ := d₀.height) (by omega) ih
      (indsSequent s_concl) hinj
      (fun i h => hf_if i (by rw [indsIF_def, Finset.mem_insert]; exact .inl h.symm))
      (fun i => (notMem_indsSequent_cons_antIF (hf i)).2) le_rfl
    have hf'_wk : ∀ i, f' i ∉ indsSequent ⟨R' + R,
        ⟨x, .atLeast n r .top⟩ ::ₘ (S' + S₀), P' + P, Q' + Q⟩ := fun i => by
      rw [← add_cons_multiset]; exact notMem_indsSequent_add (hf' i).1 (hf' i).2
    rw [add_cons_multiset]
    exact derivableLe_step₁ h₂ (Deriv.uAtLeastL hunqual hinj' hf'_wk)
      (height_uAtLeastL hunqual hinj' hf'_wk) hd
  | @uAtLeastR hunqual _ _ _ _ n r x f hr hA d₀ =>
    obtain ⟨d', hm⟩ := pair_le_sup (d_h := fun i j hij => (d₀ i j hij).height) fun i j hij => by
      have hs := wk_ih ih (d₀ i j hij)
        (lt_of_lt_of_le (height_uAtLeastR_lt hunqual hr hA d₀ hij) hd)
      rwa [add_cons_multiset] at hs
    rw [height_uAtLeastR] at hd
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.uAtLeastR hunqual (fun i => wkMem (hr i)) (wkMem hA) d',
        le_trans (height_uAtLeastR_le hunqual _ _ _ hm) hd⟩
  | eql heq d₀ =>
    rw [height_eql] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset] at hs; exact derivableLe_step₁ hs (Deriv.eql heq) (height_eql heq) hd
  | eqeucl heq hab hac d₀ =>
    rw [height_eqeucl] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset] at hs
    exact derivableLe_step₁ hs (Deriv.eqeucl heq (wkMem hab) (wkMem hac))
      (height_eqeucl heq (wkMem hab) (wkMem hac)) hd
  | eqrepli heq hab ha d₀ =>
    rw [height_eqrepli] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset] at hs
    exact derivableLe_step₁ hs (Deriv.eqrepli heq (wkMem hab) (wkMem ha))
      (height_eqrepli heq (wkMem hab) (wkMem ha)) hd
  | eqreplii heq hab hF hrep d₀ =>
    rw [height_eqreplii] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset] at hs
    exact derivableLe_step₁ hs (Deriv.eqreplii heq (wkMem hab) (wkMem hF) hrep)
      (height_eqreplii heq (wkMem hab) (wkMem hF) hrep) hd
  | ineql hineq d₀ =>
    rw [height_ineql] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset] at hs ⊢
    exact derivableLe_step₁ hs (Deriv.ineql hineq) (height_ineql hineq) hd
  | ineqr hineq d₀ =>
    rw [height_ineqr] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset] at hs ⊢
    exact derivableLe_step₁ hs (Deriv.ineqr hineq) (height_ineqr hineq) hd
  | rnegl hneg d₀ =>
    rw [height_rnegl] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset] at hs ⊢
    exact derivableLe_step₁ hs (Deriv.rnegl hneg) (height_rnegl hneg) hd
  | rnegr hneg d₀ =>
    rw [height_rnegr] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset] at hs ⊢
    exact derivableLe_step₁ hs (Deriv.rnegr hneg) (height_rnegr hneg) hd
  | univl huniv d₀ =>
    rw [height_univl] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset] at hs
    exact derivableLe_step₁ hs (Deriv.univl huniv) (height_univl huniv) hd
  | selfl hself d₀ =>
    rw [height_selfl] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset] at hs ⊢
    exact derivableLe_step₁ hs (Deriv.selfl hself) (height_selfl hself) hd
  | selfr hself d₀ =>
    rw [height_selfr] at hd; have hs := wk_ih ih d₀ (by omega)
    rw [add_cons_multiset] at hs ⊢
    exact derivableLe_step₁ hs (Deriv.selfr hself) (height_selfr hself) hd

/-- Height-preserving admissibility of combined left and right weakening (`wk`). -/
theorem derivableLe_wk {h : ℕ}
    {R Q R' Q' : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P S' P' : Multiset (IntFormula CName RName Ind)}
    (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨R' + R, S' + S, P' + P, Q' + Q⟩ :=
  derivableLe_wk_aux hd

/-- Height-preserving admissibility of left weakening (`wkl`, `thm:admissible-rules` (iii)). -/
theorem derivableLe_wkl {h : ℕ}
    {R Q R' : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P S' : Multiset (IntFormula CName RName Ind)}
    (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨R' + R, S' + S, P, Q⟩ := by
  simpa using derivableLe_wk (R' := R') (S' := S') (P' := 0) (Q' := 0) hd

/-- Height-preserving admissibility of right weakening (`wkr`, `thm:admissible-rules` (iii)). -/
theorem derivableLe_wkr {h : ℕ}
    {R Q Q' : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P P' : Multiset (IntFormula CName RName Ind)}
    (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨R, S, P' + P, Q' + Q⟩ := by
  simpa using derivableLe_wk (R' := 0) (S' := 0) (P' := P') (Q' := Q') hd

/-- Admissibility of combined left and right weakening (`wk`). -/
theorem derivable_wk {R Q R' Q' : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P S' P' : Multiset (IntFormula CName RName Ind)}
    (hd : Derivable cfg ⟨R, S, P, Q⟩) :
    Derivable cfg ⟨R' + R, S' + S, P' + P, Q' + Q⟩ := by
  rw [derivable_iff_exists_derivableLe] at hd ⊢
  rcases hd with ⟨h, hd⟩
  exact ⟨h, derivableLe_wk hd⟩

/-- Admissibility of left weakening (`wkl`). -/
theorem derivable_wkl {R Q R' : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P S' : Multiset (IntFormula CName RName Ind)}
    (hd : Derivable cfg ⟨R, S, P, Q⟩) :
    Derivable cfg ⟨R' + R, S' + S, P, Q⟩ := by
  simpa using derivable_wk (R' := R') (S' := S') (P' := 0) (Q' := 0) hd

/-- Admissibility of right weakening (`wkr`). -/
theorem derivable_wkr {R Q Q' : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P P' : Multiset (IntFormula CName RName Ind)}
    (hd : Derivable cfg ⟨R, S, P, Q⟩) :
    Derivable cfg ⟨R, S, P' + P, Q' + Q⟩ := by
  simpa using derivable_wk (R' := 0) (S' := 0) (P' := P') (Q' := Q') hd

end Weakening

/-! ### Height-Preserving Dropping of Inert `⊤_l` and `⊥_r` -/

section DropInert

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq Ind] {cfg : CalcSpec RelSym}

private lemma notMem_indsSequent_erase_antIF [DecidableEq CName] [DecidableEq RName]
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {X : IntFormula CName RName Ind} {b : Ind}
    (hb : b ∉ indsSequent ⟨R, S, P, Q⟩) : b ∉ indsSequent ⟨R, S.erase X, P, Q⟩ := by
  rw [mem_indsSequent_iff] at hb ⊢; push Not at hb ⊢
  exact ⟨hb.1, fun Y hY => hb.2.1 Y (Multiset.mem_of_mem_erase hY), hb.2.2.1, hb.2.2.2⟩

private lemma notMem_indsSequent_erase_conIF [DecidableEq CName] [DecidableEq RName]
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {X : IntFormula CName RName Ind} {b : Ind}
    (hb : b ∉ indsSequent ⟨R, S, P, Q⟩) : b ∉ indsSequent ⟨R, S, P.erase X, Q⟩ := by
  rw [mem_indsSequent_iff] at hb ⊢; push Not at hb ⊢
  exact ⟨hb.1, hb.2.1, fun Y hY => hb.2.2.1 Y (Multiset.mem_of_mem_erase hY), hb.2.2.2⟩

private lemma derivableLe_antIF_eq {cfg : CalcSpec RelSym} {h : ℕ}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S₁ S₂ P : Multiset (IntFormula CName RName Ind)}
    (hS : S₁ = S₂) (hd : DerivableLe cfg h ⟨R, S₁, P, Q⟩) :
    DerivableLe cfg h ⟨R, S₂, P, Q⟩ := hS ▸ hd

private lemma dropTopL_cons_ih [DecidableEq CName] [DecidableEq RName] {h : ℕ} {a : Ind}
    (ih : ∀ m < h, ∀ {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)},
      DerivableLe cfg m ⟨R, S, P, Q⟩ → DerivableLe cfg m ⟨R, S.erase ⟨a, .top⟩, P, Q⟩)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S₀ P : Multiset (IntFormula CName RName Ind)} (X : IntFormula CName RName Ind)
    (d₀ : Deriv cfg ⟨R, X ::ₘ S₀, P, Q⟩) (hlt : d₀.height < h) :
    DerivableLe cfg d₀.height ⟨R, X ::ₘ (S₀.erase ⟨a, .top⟩), P, Q⟩ := by
  by_cases hX : X = ⟨a, .top⟩
  · subst hX
    by_cases hmem : ⟨a, .top⟩ ∈ S₀
    · have h1 := ih d₀.height hlt d₀.toDerivableLe
      rw [Multiset.erase_cons_head] at h1
      exact derivableLe_antIF_eq (Multiset.cons_erase hmem).symm h1
    · rw [Multiset.erase_of_notMem hmem]; exact d₀.toDerivableLe
  · have h1 := ih d₀.height hlt d₀.toDerivableLe
    exact derivableLe_antIF_eq (Multiset.erase_cons_tail S₀ hX) h1

private lemma dropTopL_cons2_ih [DecidableEq CName] [DecidableEq RName] {h : ℕ} {a : Ind}
    (ih : ∀ m < h, ∀ {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)},
      DerivableLe cfg m ⟨R, S, P, Q⟩ → DerivableLe cfg m ⟨R, S.erase ⟨a, .top⟩, P, Q⟩)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S₀ P : Multiset (IntFormula CName RName Ind)} (X Y : IntFormula CName RName Ind)
    (d₀ : Deriv cfg ⟨R, X ::ₘ Y ::ₘ S₀, P, Q⟩) (hlt : d₀.height < h) :
    DerivableLe cfg d₀.height ⟨R, X ::ₘ Y ::ₘ (S₀.erase ⟨a, .top⟩), P, Q⟩ := by
  by_cases hmem : ⟨a, .top⟩ ∈ S₀
  · by_cases hX : X = ⟨a, .top⟩
    · subst hX
      have h1 := ih d₀.height hlt d₀.toDerivableLe
      rw [Multiset.erase_cons_head] at h1
      exact derivableLe_antIF_eq (by rw [Multiset.cons_swap, Multiset.cons_erase hmem]) h1
    · by_cases hY : Y = ⟨a, .top⟩
      · subst hY
        have h1 := ih d₀.height hlt d₀.toDerivableLe
        rw [Multiset.erase_cons_tail _ hX, Multiset.erase_cons_head] at h1
        exact derivableLe_antIF_eq (congrArg (X ::ₘ ·) (Multiset.cons_erase hmem).symm) h1
      · have h1 := ih d₀.height hlt d₀.toDerivableLe
        exact derivableLe_antIF_eq
          (by rw [Multiset.erase_cons_tail _ hX, Multiset.erase_cons_tail S₀ hY]) h1
  · rw [Multiset.erase_of_notMem hmem]; exact d₀.toDerivableLe

private lemma derivableLe_dropTopL_erase [DecidableEq CName] [DecidableEq RName]
    {h : ℕ} {a : Ind} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨R, S.erase ⟨a, .top⟩, P, Q⟩ := by
  refine Nat.strong_induction_on
    (motive := fun k => ∀ {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)},
      DerivableLe cfg k ⟨R, S, P, Q⟩ → DerivableLe cfg k ⟨R, S.erase ⟨a, .top⟩, P, Q⟩)
    h (fun h ih R Q S P hd => ?_) hd
  rw [derivableLe_def] at hd; rcases hd with ⟨d, hd⟩
  by_cases ha : ⟨a, .top⟩ ∈ S
  swap
  · rw [Multiset.erase_of_notMem ha]; exact (derivableLe_def _ _ _).mpr ⟨d, hd⟩
  let go {R₁ Q₁ R₂ Q₂ : Multiset (ExtFormula CName RName Ind RelSym)}
      {S₁ P₁ S₂ P₂ : Multiset (IntFormula CName RName Ind)}
      (ctor : Deriv cfg ⟨R₁, S₁.erase ⟨a, .top⟩, P₁, Q₁⟩ → Deriv cfg ⟨R₂, S₂, P₂, Q₂⟩)
      (hht : ∀ d', (ctor d').height = d'.height + 1)
      (d₀ : Deriv cfg ⟨R₁, S₁, P₁, Q₁⟩) (hlt : d₀.height + 1 ≤ h) :
      DerivableLe cfg h ⟨R₂, S₂, P₂, Q₂⟩ :=
    derivableLe_step₁ (ih d₀.height (by omega) d₀.toDerivableLe) ctor hht hlt
  cases d with
  | idc hL hR =>
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.idc ((Multiset.mem_erase_of_ne (by simp)).mpr hL) hR, by simp⟩
  | idrRole hL hR => exact (derivableLe_def _ _ _).mpr ⟨Deriv.idrRole hL hR, by simp⟩
  | idrEq heq hL hR => exact (derivableLe_def _ _ _).mpr ⟨Deriv.idrEq heq hL hR, by simp⟩
  | botl hmem =>
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.botl ((Multiset.mem_erase_of_ne (by simp)).mpr hmem), by simp⟩
  | topr hmem => exact (derivableLe_def _ _ _).mpr ⟨Deriv.topr hmem, by simp⟩
  | nomrii hnom hmem => exact (derivableLe_def _ _ _).mpr ⟨Deriv.nomrii hnom hmem, by simp⟩
  | eqr heq hmem => exact (derivableLe_def _ _ _).mpr ⟨Deriv.eqr heq hmem, by simp⟩
  | univr huniv hmem => exact (derivableLe_def _ _ _).mpr ⟨Deriv.univr huniv hmem, by simp⟩
  | botr d₀ => rw [height_botr] at hd; exact go Deriv.botr height_botr d₀ hd
  | @topl _ _ _ _ x d₀ =>
    rw [height_topl] at hd
    by_cases hxa : x = a
    · subst hxa
      have h1 := ih d₀.height (by omega) d₀.toDerivableLe
      rw [Multiset.erase_cons_head] at h1
      exact derivableLe_mono (by omega) (ih d₀.height (by omega) h1)
    · have h1 := ih d₀.height (by omega) d₀.toDerivableLe
      rw [Multiset.erase_cons_tail S (by simp [hxa])] at h1
      exact derivableLe_step₁ h1 Deriv.topl height_topl hd
  | @negl _ _ S₀ _ x A d₀ =>
    rw [height_negl] at hd; rw [Multiset.erase_cons_tail S₀ (by simp)]
    exact go Deriv.negl height_negl d₀ hd
  | negr d₀ =>
    rw [height_negr] at hd
    exact derivableLe_step₁ (dropTopL_cons_ih ih _ d₀ (by omega)) Deriv.negr height_negr hd
  | @disl _ _ S₀ _ x A B d₁ d₂ =>
    rw [height_disl] at hd; rw [Multiset.erase_cons_tail S₀ (by simp)]
    exact derivableLe_step₂ (dropTopL_cons_ih ih _ d₁ (by omega))
      (dropTopL_cons_ih ih _ d₂ (by omega)) Deriv.disl height_disl hd
  | disr d₀ => rw [height_disr] at hd; exact go Deriv.disr height_disr d₀ hd
  | @conl _ _ S₀ _ x A B d₀ =>
    rw [height_conl] at hd; rw [Multiset.erase_cons_tail S₀ (by simp)]
    exact derivableLe_step₁ (dropTopL_cons2_ih ih _ _ d₀ (by omega)) Deriv.conl height_conl hd
  | conr d₁ d₂ =>
    rw [height_conr] at hd
    exact derivableLe_step₂ (ih d₁.height (by omega) d₁.toDerivableLe)
      (ih d₂.height (by omega) d₂.toDerivableLe) Deriv.conr height_conr hd
  | gcil hgci d₁ d₂ =>
    rw [height_gcil] at hd
    exact derivableLe_step₂ (ih d₁.height (by omega) d₁.toDerivableLe)
      (dropTopL_cons_ih ih _ d₂ (by omega)) (Deriv.gcil hgci) (height_gcil hgci) hd
  | gcir hc d₀ =>
    rw [height_gcir] at hd
    have hc' := notMem_indsSequent_erase_antIF (X := ⟨a, .top⟩) hc
    exact derivableLe_step₁ (dropTopL_cons_ih ih _ d₀ (by omega))
      (Deriv.gcir hc') (height_gcir hc') hd
  | @exl _ _ S₀ _ r x c A hc d₀ =>
    rw [height_exl] at hd; rw [Multiset.erase_cons_tail S₀ (by simp)]
    have hc' : c ∉ indsSequent ⟨R, ⟨x, .ex r A⟩ ::ₘ (S₀.erase ⟨a, .top⟩), P, Q⟩ := by
      have h' := notMem_indsSequent_erase_antIF (X := ⟨a, .top⟩) hc
      rwa [Multiset.erase_cons_tail S₀ (by simp)] at h'
    exact derivableLe_step₁ (dropTopL_cons_ih ih _ d₀ (by omega))
      (Deriv.exl hc') (height_exl hc') hd
  | exr hr hA d₀ =>
    rw [height_exr] at hd; exact go (Deriv.exr hr hA) (height_exr hr hA) d₀ hd
  | alll hr hA d₀ =>
    rw [height_alll] at hd
    have hA' := (Multiset.mem_erase_of_ne (b := ⟨a, .top⟩) (by simp)).mpr hA
    exact derivableLe_step₁ (dropTopL_cons_ih ih _ d₀ (by omega))
      (Deriv.alll hr hA') (height_alll hr hA') hd
  | allr hc d₀ =>
    rw [height_allr] at hd; have hc' := notMem_indsSequent_erase_antIF (X := ⟨a, .top⟩) hc
    exact go (Deriv.allr hc') (height_allr hc') d₀ hd
  | ddrl hsch hlen hrra hant d₀ =>
    obtain ⟨d', hm⟩ := fam_le_sup (d_h := fun i => (d₀ i).height) fun i =>
      ih (d₀ i).height (lt_of_lt_of_le (height_ddrl_lt hsch hlen hrra hant d₀ i) hd)
        (d₀ i).toDerivableLe
    rw [height_ddrl] at hd
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.ddrl hsch hlen hrra hant d', le_trans (height_ddrl_le hsch hlen hrra hant d' hm) hd⟩
  | ddrr hsch hlen hinj hf d₀ =>
    rw [height_ddrr] at hd
    have hf' : ∀ i, _ ∉ indsSequent ⟨R, S.erase ⟨a, .top⟩, P, _ ::ₘ _⟩ :=
      fun i => notMem_indsSequent_erase_antIF (hf i)
    exact go (Deriv.ddrr hsch hlen hinj hf') (height_ddrr hsch hlen hinj hf') d₀ hd
  | compl hcomp hc d₀ =>
    rw [height_compl] at hd; have hc' := notMem_indsSequent_erase_antIF (X := ⟨a, .top⟩) hc
    exact go (Deriv.compl hcomp hc') (height_compl hcomp hc') d₀ hd
  | compr hcomp hr d₁ d₂ =>
    rw [height_compr] at hd
    exact derivableLe_step₂ (ih d₁.height (by omega) d₁.toDerivableLe)
      (ih d₂.height (by omega) d₂.toDerivableLe) (Deriv.compr hcomp hr) (height_compr hcomp hr) hd
  | crial hcria hloc d₁ d₂ =>
    rw [height_crial] at hd
    exact derivableLe_step₂ (ih d₁.height (by omega) d₁.toDerivableLe)
      (ih d₂.height (by omega) d₂.toDerivableLe)
      (Deriv.crial hcria hloc) (height_crial hcria hloc) hd
  | criar hcria hne hx hy d₀ =>
    rw [height_criar] at hd
    have hx' := notMem_indsSequent_erase_antIF (X := ⟨a, .top⟩) hx
    have hy' := notMem_indsSequent_erase_antIF (X := ⟨a, .top⟩) hy
    exact go (Deriv.criar hcria hne hx' hy') (height_criar hcria hne hx' hy') d₀ hd
  | noml hnom haN d₀ =>
    rw [height_noml] at hd
    have haN' := (Multiset.mem_erase_of_ne (b := ⟨a, .top⟩) (by simp)).mpr haN
    exact go (Deriv.noml hnom haN') (height_noml hnom haN') d₀ hd
  | nomr hnom haN d₀ =>
    rw [height_nomr] at hd; exact go (Deriv.nomr hnom haN) (height_nomr hnom haN) d₀ hd
  | nomlii hnom d₀ =>
    rw [height_nomlii] at hd
    exact derivableLe_step₁ (dropTopL_cons_ih ih _ d₀ (by omega))
      (Deriv.nomlii hnom) (height_nomlii hnom) hd
  | invi hinv hr d₀ =>
    rw [height_invi] at hd; exact go (Deriv.invi hinv hr) (height_invi hinv hr) d₀ hd
  | invii hinv hr d₀ =>
    rw [height_invii] at hd; exact go (Deriv.invii hinv hr) (height_invii hinv hr) d₀ hd
  | inviii hinv hr d₀ =>
    rw [height_inviii] at hd; exact go (Deriv.inviii hinv hr) (height_inviii hinv hr) d₀ hd
  | inviv hinv hr d₀ =>
    rw [height_inviv] at hd; exact go (Deriv.inviv hinv hr) (height_inviv hinv hr) d₀ hd
  | qAtMostL hqual hr hA d₁ d₂ =>
    obtain ⟨d₁', hm₁⟩ := fam_le_sup (d_h := fun i => (d₁ i).height) fun i =>
      ih (d₁ i).height (lt_of_lt_of_le (height_qAtMostL_lt_left hqual hr hA d₁ d₂ i) hd)
        (d₁ i).toDerivableLe
    obtain ⟨d₂', hm₂⟩ := pair_le_sup (d_h := fun i j hij => (d₂ i j hij).height) fun i j hij =>
      ih (d₂ i j hij).height (lt_of_lt_of_le (height_qAtMostL_lt_eq hqual hr hA d₁ d₂ hij) hd)
        (d₂ i j hij).toDerivableLe
    rw [height_qAtMostL] at hd
    have hA' := (Multiset.mem_erase_of_ne (b := ⟨a, .top⟩) (by simp)).mpr hA
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.qAtMostL hqual hr hA' d₁' d₂',
        le_trans (height_qAtMostL_le hqual hr hA' d₁' d₂'
          (fun i => le_trans (hm₁ i) (le_max_left _ _))
          (fun i j hij => le_trans (hm₂ i j hij) (le_max_right _ _))) hd⟩
  | qAtMostR hqual hinj hf d₀ =>
    rw [height_qAtMostR] at hd; have hs := ih d₀.height (by omega) d₀.toDerivableLe
    rw [Multiset.erase_add_right_pos _ ha] at hs
    have hf' : ∀ i, _ ∉ indsSequent ⟨R, S.erase ⟨a, .top⟩, _ ::ₘ _, Q⟩ :=
      fun i => notMem_indsSequent_erase_antIF (hf i)
    exact derivableLe_step₁ hs (Deriv.qAtMostR hqual hinj hf')
      (height_qAtMostR hqual hinj hf') hd
  | @qAtLeastL hqual _ _ S₀ _ n r x A f hinj hf d₀ =>
    rw [height_qAtLeastL] at hd; rw [Multiset.erase_cons_tail S₀ (by simp)]
    have ha₀ : ⟨a, .top⟩ ∈ S₀ := by simpa using ha
    have hs := ih d₀.height (by omega) d₀.toDerivableLe
    rw [Multiset.erase_add_right_pos _ ha₀] at hs
    have hf' : ∀ i, f i ∉ indsSequent
        ⟨R, ⟨x, .atLeast n r A⟩ ::ₘ (S₀.erase ⟨a, .top⟩), P, Q⟩ := fun i => by
      have h' := notMem_indsSequent_erase_antIF (X := ⟨a, .top⟩) (hf i)
      rwa [Multiset.erase_cons_tail S₀ (by simp)] at h'
    exact derivableLe_step₁ hs (Deriv.qAtLeastL hqual hinj hf')
      (height_qAtLeastL hqual hinj hf') hd
  | qAtLeastR hqual hr hA d₁ d₂ =>
    obtain ⟨d₁', hm₁⟩ := fam_le_sup (d_h := fun i => (d₁ i).height) fun i =>
      ih (d₁ i).height (lt_of_lt_of_le (height_qAtLeastR_lt_left hqual hr hA d₁ d₂ i) hd)
        (d₁ i).toDerivableLe
    obtain ⟨d₂', hm₂⟩ := pair_le_sup (d_h := fun i j hij => (d₂ i j hij).height) fun i j hij =>
      ih (d₂ i j hij).height (lt_of_lt_of_le (height_qAtLeastR_lt_eq hqual hr hA d₁ d₂ hij) hd)
        (d₂ i j hij).toDerivableLe
    rw [height_qAtLeastR] at hd
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.qAtLeastR hqual hr hA d₁' d₂',
        le_trans (height_qAtLeastR_le hqual hr hA d₁' d₂'
          (fun i => le_trans (hm₁ i) (le_max_left _ _))
          (fun i j hij => le_trans (hm₂ i j hij) (le_max_right _ _))) hd⟩
  | uAtMostL hunqual hr hA d₀ =>
    obtain ⟨d', hm⟩ := pair_le_sup (d_h := fun i j hij => (d₀ i j hij).height) fun i j hij =>
      ih (d₀ i j hij).height (lt_of_lt_of_le (height_uAtMostL_lt hunqual hr hA d₀ hij) hd)
        (d₀ i j hij).toDerivableLe
    rw [height_uAtMostL] at hd
    have hA' := (Multiset.mem_erase_of_ne (b := ⟨a, .top⟩) (by simp)).mpr hA
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.uAtMostL hunqual hr hA' d', le_trans (height_uAtMostL_le hunqual hr hA' d' hm) hd⟩
  | uAtMostR hunqual hinj hf d₀ =>
    rw [height_uAtMostR] at hd
    have hf' : ∀ i, _ ∉ indsSequent ⟨R, S.erase ⟨a, .top⟩, _ ::ₘ _, Q⟩ :=
      fun i => notMem_indsSequent_erase_antIF (hf i)
    exact go (Deriv.uAtMostR hunqual hinj hf') (height_uAtMostR hunqual hinj hf') d₀ hd
  | @uAtLeastL hunqual _ _ S₀ _ n r x f hinj hf d₀ =>
    rw [height_uAtLeastL] at hd; rw [Multiset.erase_cons_tail S₀ (by simp)]
    have hf' : ∀ i, f i ∉ indsSequent
        ⟨R, ⟨x, .atLeast n r .top⟩ ::ₘ (S₀.erase ⟨a, .top⟩), P, Q⟩ := fun i => by
      have h' := notMem_indsSequent_erase_antIF (X := ⟨a, .top⟩) (hf i)
      rwa [Multiset.erase_cons_tail S₀ (by simp)] at h'
    exact go (Deriv.uAtLeastL hunqual hinj hf') (height_uAtLeastL hunqual hinj hf') d₀ hd
  | uAtLeastR hunqual hr hA d₀ =>
    obtain ⟨d', hm⟩ := pair_le_sup (d_h := fun i j hij => (d₀ i j hij).height) fun i j hij =>
      ih (d₀ i j hij).height (lt_of_lt_of_le (height_uAtLeastR_lt hunqual hr hA d₀ hij) hd)
        (d₀ i j hij).toDerivableLe
    rw [height_uAtLeastR] at hd
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.uAtLeastR hunqual hr hA d', le_trans (height_uAtLeastR_le hunqual hr hA d' hm) hd⟩
  | eql heq d₀ => rw [height_eql] at hd; exact go (Deriv.eql heq) (height_eql heq) d₀ hd
  | eqeucl heq hab hac d₀ =>
    rw [height_eqeucl] at hd
    exact go (Deriv.eqeucl heq hab hac) (height_eqeucl heq hab hac) d₀ hd
  | eqrepli heq hab haC d₀ =>
    rw [height_eqrepli] at hd
    have haC' := (Multiset.mem_erase_of_ne (b := ⟨a, .top⟩) (by simp)).mpr haC
    exact derivableLe_step₁ (dropTopL_cons_ih ih _ d₀ (by omega))
      (Deriv.eqrepli heq hab haC') (height_eqrepli heq hab haC') hd
  | eqreplii heq hab hF hrep d₀ =>
    rw [height_eqreplii] at hd
    exact go (Deriv.eqreplii heq hab hF hrep) (height_eqreplii heq hab hF hrep) d₀ hd
  | ineql hineq d₀ =>
    rw [height_ineql] at hd; exact go (Deriv.ineql hineq) (height_ineql hineq) d₀ hd
  | ineqr hineq d₀ =>
    rw [height_ineqr] at hd; exact go (Deriv.ineqr hineq) (height_ineqr hineq) d₀ hd
  | rnegl hneg d₀ =>
    rw [height_rnegl] at hd; exact go (Deriv.rnegl hneg) (height_rnegl hneg) d₀ hd
  | rnegr hneg d₀ =>
    rw [height_rnegr] at hd; exact go (Deriv.rnegr hneg) (height_rnegr hneg) d₀ hd
  | univl huniv d₀ =>
    rw [height_univl] at hd; exact go (Deriv.univl huniv) (height_univl huniv) d₀ hd
  | @selfl hself _ _ S₀ _ _ _ d₀ =>
    rw [height_selfl] at hd; rw [Multiset.erase_cons_tail S₀ (by simp)]
    exact go (Deriv.selfl hself) (height_selfl hself) d₀ hd
  | selfr hself d₀ =>
    rw [height_selfr] at hd; exact go (Deriv.selfr hself) (height_selfr hself) d₀ hd

/-- Height-preserving elimination of an inert antecedent formula `a : ⊤`. -/
theorem derivableLe_dropTopL {h : ℕ} {a : Ind}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (hd : DerivableLe cfg h ⟨R, ⟨a, .top⟩ ::ₘ S, P, Q⟩) :
    DerivableLe cfg h ⟨R, S, P, Q⟩ := by
  classical
  simpa [Multiset.erase_cons_head] using derivableLe_dropTopL_erase (a := a) hd

/-- Elimination of an inert antecedent formula `a : ⊤`. -/
theorem derivable_dropTopL {a : Ind}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (hd : Derivable cfg ⟨R, ⟨a, .top⟩ ::ₘ S, P, Q⟩) :
    Derivable cfg ⟨R, S, P, Q⟩ := by
  rw [derivable_iff_exists_derivableLe] at hd ⊢
  rcases hd with ⟨h, hd⟩
  exact ⟨h, derivableLe_dropTopL hd⟩

/-- Height-preserving elimination of a list of inert antecedent formulae `a : ⊤`. -/
theorem derivableLe_dropTopL_list {h : ℕ} :
    ∀ (as : List Ind) {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)},
      DerivableLe cfg h ⟨R, Multiset.ofList (as.map (⟨·, .top⟩)) + S, P, Q⟩ →
        DerivableLe cfg h ⟨R, S, P, Q⟩
  | [], _, _, _, _, hd => by simpa using hd
  | a :: as, _, _, _, _, hd => by
    simp only [List.map_cons, ← Multiset.cons_coe, Multiset.cons_add] at hd
    exact derivableLe_dropTopL_list as (derivableLe_dropTopL hd)

/-- Height-preserving elimination of a `Fin k`-indexed list of inert antecedent formulae
`b i : ⊤`. -/
theorem derivableLe_dropTopL_ofFn {h k : ℕ} (b : Fin k → Ind)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (hd : DerivableLe cfg h
      ⟨R, Multiset.ofList (List.ofFn fun i : Fin k => ⟨b i, .top⟩) + S, P, Q⟩) :
    DerivableLe cfg h ⟨R, S, P, Q⟩ := by
  have hmap : (List.ofFn fun i : Fin k => (⟨b i, .top⟩ : IntFormula CName RName Ind)) =
      (List.ofFn b).map (⟨·, .top⟩) := by
    rw [List.map_ofFn]; rfl
  rw [hmap] at hd
  exact derivableLe_dropTopL_list (List.ofFn b) hd

private lemma derivableLe_conIF_eq {cfg : CalcSpec RelSym} {h : ℕ}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P₁ P₂ : Multiset (IntFormula CName RName Ind)}
    (hP : P₁ = P₂) (hd : DerivableLe cfg h ⟨R, S, P₁, Q⟩) :
    DerivableLe cfg h ⟨R, S, P₂, Q⟩ := hP ▸ hd

private lemma dropBotR_cons_ih [DecidableEq CName] [DecidableEq RName] {h : ℕ} {a : Ind}
    (ih : ∀ m < h, ∀ {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)},
      DerivableLe cfg m ⟨R, S, P, Q⟩ → DerivableLe cfg m ⟨R, S, P.erase ⟨a, .bot⟩, Q⟩)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P₀ : Multiset (IntFormula CName RName Ind)} (X : IntFormula CName RName Ind)
    (d₀ : Deriv cfg ⟨R, S, X ::ₘ P₀, Q⟩) (hlt : d₀.height < h) :
    DerivableLe cfg d₀.height ⟨R, S, X ::ₘ (P₀.erase ⟨a, .bot⟩), Q⟩ := by
  by_cases hX : X = ⟨a, .bot⟩
  · subst hX
    by_cases hmem : ⟨a, .bot⟩ ∈ P₀
    · have h1 := ih d₀.height hlt d₀.toDerivableLe
      rw [Multiset.erase_cons_head] at h1
      exact derivableLe_conIF_eq (Multiset.cons_erase hmem).symm h1
    · rw [Multiset.erase_of_notMem hmem]; exact d₀.toDerivableLe
  · have h1 := ih d₀.height hlt d₀.toDerivableLe
    exact derivableLe_conIF_eq (Multiset.erase_cons_tail P₀ hX) h1

private lemma dropBotR_cons2_ih [DecidableEq CName] [DecidableEq RName] {h : ℕ} {a : Ind}
    (ih : ∀ m < h, ∀ {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)},
      DerivableLe cfg m ⟨R, S, P, Q⟩ → DerivableLe cfg m ⟨R, S, P.erase ⟨a, .bot⟩, Q⟩)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P₀ : Multiset (IntFormula CName RName Ind)} (X Y : IntFormula CName RName Ind)
    (d₀ : Deriv cfg ⟨R, S, X ::ₘ Y ::ₘ P₀, Q⟩) (hlt : d₀.height < h) :
    DerivableLe cfg d₀.height ⟨R, S, X ::ₘ Y ::ₘ (P₀.erase ⟨a, .bot⟩), Q⟩ := by
  by_cases hmem : ⟨a, .bot⟩ ∈ P₀
  · by_cases hX : X = ⟨a, .bot⟩
    · subst hX
      have h1 := ih d₀.height hlt d₀.toDerivableLe
      rw [Multiset.erase_cons_head] at h1
      exact derivableLe_conIF_eq (by rw [Multiset.cons_swap, Multiset.cons_erase hmem]) h1
    · by_cases hY : Y = ⟨a, .bot⟩
      · subst hY
        have h1 := ih d₀.height hlt d₀.toDerivableLe
        rw [Multiset.erase_cons_tail _ hX, Multiset.erase_cons_head] at h1
        exact derivableLe_conIF_eq (congrArg (X ::ₘ ·) (Multiset.cons_erase hmem).symm) h1
      · have h1 := ih d₀.height hlt d₀.toDerivableLe
        exact derivableLe_conIF_eq
          (by rw [Multiset.erase_cons_tail _ hX, Multiset.erase_cons_tail P₀ hY]) h1
  · rw [Multiset.erase_of_notMem hmem]; exact d₀.toDerivableLe

private lemma derivableLe_dropBotR_erase [DecidableEq CName] [DecidableEq RName]
    {h : ℕ} {a : Ind} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} (hd : DerivableLe cfg h ⟨R, S, P, Q⟩) :
    DerivableLe cfg h ⟨R, S, P.erase ⟨a, .bot⟩, Q⟩ := by
  refine Nat.strong_induction_on
    (motive := fun k => ∀ {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)},
      DerivableLe cfg k ⟨R, S, P, Q⟩ → DerivableLe cfg k ⟨R, S, P.erase ⟨a, .bot⟩, Q⟩)
    h (fun h ih R Q S P hd => ?_) hd
  rw [derivableLe_def] at hd; rcases hd with ⟨d, hd⟩
  by_cases ha : ⟨a, .bot⟩ ∈ P
  swap
  · rw [Multiset.erase_of_notMem ha]; exact (derivableLe_def _ _ _).mpr ⟨d, hd⟩
  let go {R₁ Q₁ R₂ Q₂ : Multiset (ExtFormula CName RName Ind RelSym)}
      {S₁ P₁ S₂ P₂ : Multiset (IntFormula CName RName Ind)}
      (ctor : Deriv cfg ⟨R₁, S₁, P₁.erase ⟨a, .bot⟩, Q₁⟩ → Deriv cfg ⟨R₂, S₂, P₂, Q₂⟩)
      (hht : ∀ d', (ctor d').height = d'.height + 1)
      (d₀ : Deriv cfg ⟨R₁, S₁, P₁, Q₁⟩) (hlt : d₀.height + 1 ≤ h) :
      DerivableLe cfg h ⟨R₂, S₂, P₂, Q₂⟩ :=
    derivableLe_step₁ (ih d₀.height (by omega) d₀.toDerivableLe) ctor hht hlt
  cases d with
  | idc hL hR =>
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.idc hL ((Multiset.mem_erase_of_ne (by simp)).mpr hR), by simp⟩
  | idrRole hL hR => exact (derivableLe_def _ _ _).mpr ⟨Deriv.idrRole hL hR, by simp⟩
  | idrEq heq hL hR => exact (derivableLe_def _ _ _).mpr ⟨Deriv.idrEq heq hL hR, by simp⟩
  | botl hmem => exact (derivableLe_def _ _ _).mpr ⟨Deriv.botl hmem, by simp⟩
  | topr hmem =>
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.topr ((Multiset.mem_erase_of_ne (by simp)).mpr hmem), by simp⟩
  | nomrii hnom hmem =>
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.nomrii hnom ((Multiset.mem_erase_of_ne (by simp)).mpr hmem), by simp⟩
  | eqr heq hmem => exact (derivableLe_def _ _ _).mpr ⟨Deriv.eqr heq hmem, by simp⟩
  | univr huniv hmem => exact (derivableLe_def _ _ _).mpr ⟨Deriv.univr huniv hmem, by simp⟩
  | @botr _ _ _ _ x d₀ =>
    rw [height_botr] at hd
    by_cases hxa : x = a
    · subst hxa
      have h1 := ih d₀.height (by omega) d₀.toDerivableLe
      rw [Multiset.erase_cons_head] at h1
      exact derivableLe_mono (by omega) (ih d₀.height (by omega) h1)
    · have h1 := ih d₀.height (by omega) d₀.toDerivableLe
      rw [Multiset.erase_cons_tail P (by simp [hxa])] at h1
      exact derivableLe_step₁ h1 Deriv.botr height_botr hd
  | topl d₀ => rw [height_topl] at hd; exact go Deriv.topl height_topl d₀ hd
  | negl d₀ =>
    rw [height_negl] at hd
    exact derivableLe_step₁ (dropBotR_cons_ih ih _ d₀ (by omega)) Deriv.negl height_negl hd
  | @negr _ _ _ P₀ x A d₀ =>
    rw [height_negr] at hd; rw [Multiset.erase_cons_tail P₀ (by simp)]
    exact go Deriv.negr height_negr d₀ hd
  | disl d₁ d₂ =>
    rw [height_disl] at hd
    exact derivableLe_step₂ (ih d₁.height (by omega) d₁.toDerivableLe)
      (ih d₂.height (by omega) d₂.toDerivableLe) Deriv.disl height_disl hd
  | @disr _ _ _ P₀ x A B d₀ =>
    rw [height_disr] at hd; rw [Multiset.erase_cons_tail P₀ (by simp)]
    exact derivableLe_step₁ (dropBotR_cons2_ih ih _ _ d₀ (by omega)) Deriv.disr height_disr hd
  | conl d₀ => rw [height_conl] at hd; exact go Deriv.conl height_conl d₀ hd
  | @conr _ _ _ P₀ x A B d₁ d₂ =>
    rw [height_conr] at hd; rw [Multiset.erase_cons_tail P₀ (by simp)]
    exact derivableLe_step₂ (dropBotR_cons_ih ih _ d₁ (by omega))
      (dropBotR_cons_ih ih _ d₂ (by omega)) Deriv.conr height_conr hd
  | gcil hgci d₁ d₂ =>
    rw [height_gcil] at hd
    exact derivableLe_step₂ (dropBotR_cons_ih ih _ d₁ (by omega))
      (ih d₂.height (by omega) d₂.toDerivableLe) (Deriv.gcil hgci) (height_gcil hgci) hd
  | gcir hc d₀ =>
    rw [height_gcir] at hd
    have hc' := notMem_indsSequent_erase_conIF (X := ⟨a, .bot⟩) hc
    exact derivableLe_step₁ (dropBotR_cons_ih ih _ d₀ (by omega))
      (Deriv.gcir hc') (height_gcir hc') hd
  | exl hc d₀ =>
    rw [height_exl] at hd; have hc' := notMem_indsSequent_erase_conIF (X := ⟨a, .bot⟩) hc
    exact go (Deriv.exl hc') (height_exl hc') d₀ hd
  | exr hr hA d₀ =>
    rw [height_exr] at hd
    have hA' := (Multiset.mem_erase_of_ne (b := ⟨a, .bot⟩) (by simp)).mpr hA
    exact derivableLe_step₁ (dropBotR_cons_ih ih _ d₀ (by omega))
      (Deriv.exr hr hA') (height_exr hr hA') hd
  | alll hr hA d₀ =>
    rw [height_alll] at hd; exact go (Deriv.alll hr hA) (height_alll hr hA) d₀ hd
  | @allr _ _ _ P₀ r x c A hc d₀ =>
    rw [height_allr] at hd; rw [Multiset.erase_cons_tail P₀ (by simp)]
    have hc' : c ∉ indsSequent ⟨R, S, ⟨x, .all r A⟩ ::ₘ (P₀.erase ⟨a, .bot⟩), Q⟩ := by
      have h' := notMem_indsSequent_erase_conIF (X := ⟨a, .bot⟩) hc
      rwa [Multiset.erase_cons_tail P₀ (by simp)] at h'
    exact derivableLe_step₁ (dropBotR_cons_ih ih _ d₀ (by omega))
      (Deriv.allr hc') (height_allr hc') hd
  | ddrl hsch hlen hrra hant d₀ =>
    obtain ⟨d', hm⟩ := fam_le_sup (d_h := fun i => (d₀ i).height) fun i =>
      ih (d₀ i).height (lt_of_lt_of_le (height_ddrl_lt hsch hlen hrra hant d₀ i) hd)
        (d₀ i).toDerivableLe
    rw [height_ddrl] at hd
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.ddrl hsch hlen hrra hant d', le_trans (height_ddrl_le hsch hlen hrra hant d' hm) hd⟩
  | ddrr hsch hlen hinj hf d₀ =>
    rw [height_ddrr] at hd
    have hf' : ∀ i, _ ∉ indsSequent ⟨R, S, P.erase ⟨a, .bot⟩, _ ::ₘ _⟩ :=
      fun i => notMem_indsSequent_erase_conIF (hf i)
    exact go (Deriv.ddrr hsch hlen hinj hf') (height_ddrr hsch hlen hinj hf') d₀ hd
  | compl hcomp hc d₀ =>
    rw [height_compl] at hd; have hc' := notMem_indsSequent_erase_conIF (X := ⟨a, .bot⟩) hc
    exact go (Deriv.compl hcomp hc') (height_compl hcomp hc') d₀ hd
  | compr hcomp hr d₁ d₂ =>
    rw [height_compr] at hd
    exact derivableLe_step₂ (ih d₁.height (by omega) d₁.toDerivableLe)
      (ih d₂.height (by omega) d₂.toDerivableLe) (Deriv.compr hcomp hr) (height_compr hcomp hr) hd
  | crial hcria hloc d₁ d₂ =>
    rw [height_crial] at hd
    exact derivableLe_step₂ (ih d₁.height (by omega) d₁.toDerivableLe)
      (ih d₂.height (by omega) d₂.toDerivableLe)
      (Deriv.crial hcria hloc) (height_crial hcria hloc) hd
  | criar hcria hne hx hy d₀ =>
    rw [height_criar] at hd
    have hx' := notMem_indsSequent_erase_conIF (X := ⟨a, .bot⟩) hx
    have hy' := notMem_indsSequent_erase_conIF (X := ⟨a, .bot⟩) hy
    exact go (Deriv.criar hcria hne hx' hy') (height_criar hcria hne hx' hy') d₀ hd
  | noml hnom haN d₀ =>
    rw [height_noml] at hd; exact go (Deriv.noml hnom haN) (height_noml hnom haN) d₀ hd
  | nomr hnom haN d₀ =>
    rw [height_nomr] at hd
    have haN' := (Multiset.mem_erase_of_ne (b := ⟨a, .bot⟩) (by simp)).mpr haN
    exact go (Deriv.nomr hnom haN') (height_nomr hnom haN') d₀ hd
  | nomlii hnom d₀ =>
    rw [height_nomlii] at hd; exact go (Deriv.nomlii hnom) (height_nomlii hnom) d₀ hd
  | invi hinv hr d₀ =>
    rw [height_invi] at hd; exact go (Deriv.invi hinv hr) (height_invi hinv hr) d₀ hd
  | invii hinv hr d₀ =>
    rw [height_invii] at hd; exact go (Deriv.invii hinv hr) (height_invii hinv hr) d₀ hd
  | inviii hinv hr d₀ =>
    rw [height_inviii] at hd; exact go (Deriv.inviii hinv hr) (height_inviii hinv hr) d₀ hd
  | inviv hinv hr d₀ =>
    rw [height_inviv] at hd; exact go (Deriv.inviv hinv hr) (height_inviv hinv hr) d₀ hd
  | qAtMostL hqual hr hA d₁ d₂ =>
    obtain ⟨d₁', hm₁⟩ := fam_le_sup (d_h := fun i => (d₁ i).height) fun i =>
      dropBotR_cons_ih ih _ (d₁ i)
        (lt_of_lt_of_le (height_qAtMostL_lt_left hqual hr hA d₁ d₂ i) hd)
    obtain ⟨d₂', hm₂⟩ := pair_le_sup (d_h := fun i j hij => (d₂ i j hij).height) fun i j hij =>
      ih (d₂ i j hij).height (lt_of_lt_of_le (height_qAtMostL_lt_eq hqual hr hA d₁ d₂ hij) hd)
        (d₂ i j hij).toDerivableLe
    rw [height_qAtMostL] at hd
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.qAtMostL hqual hr hA d₁' d₂',
        le_trans (height_qAtMostL_le hqual hr hA d₁' d₂'
          (fun i => le_trans (hm₁ i) (le_max_left _ _))
          (fun i j hij => le_trans (hm₂ i j hij) (le_max_right _ _))) hd⟩
  | @qAtMostR hqual _ _ _ P₀ n r x A f hinj hf d₀ =>
    rw [height_qAtMostR] at hd; rw [Multiset.erase_cons_tail P₀ (by simp)]
    have hf' : ∀ i, f i ∉ indsSequent
        ⟨R, S, ⟨x, .atMost n r A⟩ ::ₘ (P₀.erase ⟨a, .bot⟩), Q⟩ := fun i => by
      have h' := notMem_indsSequent_erase_conIF (X := ⟨a, .bot⟩) (hf i)
      rwa [Multiset.erase_cons_tail P₀ (by simp)] at h'
    exact go (Deriv.qAtMostR hqual hinj hf') (height_qAtMostR hqual hinj hf') d₀ hd
  | qAtLeastL hqual hinj hf d₀ =>
    rw [height_qAtLeastL] at hd
    have hf' : ∀ i, _ ∉ indsSequent ⟨R, _ ::ₘ _, P.erase ⟨a, .bot⟩, Q⟩ :=
      fun i => notMem_indsSequent_erase_conIF (hf i)
    exact go (Deriv.qAtLeastL hqual hinj hf') (height_qAtLeastL hqual hinj hf') d₀ hd
  | qAtLeastR hqual hr hA d₁ d₂ =>
    obtain ⟨d₁', hm₁⟩ := fam_le_sup (d_h := fun i => (d₁ i).height) fun i =>
      dropBotR_cons_ih ih _ (d₁ i)
        (lt_of_lt_of_le (height_qAtLeastR_lt_left hqual hr hA d₁ d₂ i) hd)
    obtain ⟨d₂', hm₂⟩ := pair_le_sup (d_h := fun i j hij => (d₂ i j hij).height) fun i j hij =>
      ih (d₂ i j hij).height (lt_of_lt_of_le (height_qAtLeastR_lt_eq hqual hr hA d₁ d₂ hij) hd)
        (d₂ i j hij).toDerivableLe
    rw [height_qAtLeastR] at hd
    have hA' := (Multiset.mem_erase_of_ne (b := ⟨a, .bot⟩) (by simp)).mpr hA
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.qAtLeastR hqual hr hA' d₁' d₂',
        le_trans (height_qAtLeastR_le hqual hr hA' d₁' d₂'
          (fun i => le_trans (hm₁ i) (le_max_left _ _))
          (fun i j hij => le_trans (hm₂ i j hij) (le_max_right _ _))) hd⟩
  | uAtMostL hunqual hr hA d₀ =>
    obtain ⟨d', hm⟩ := pair_le_sup (d_h := fun i j hij => (d₀ i j hij).height) fun i j hij =>
      ih (d₀ i j hij).height (lt_of_lt_of_le (height_uAtMostL_lt hunqual hr hA d₀ hij) hd)
        (d₀ i j hij).toDerivableLe
    rw [height_uAtMostL] at hd
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.uAtMostL hunqual hr hA d', le_trans (height_uAtMostL_le hunqual hr hA d' hm) hd⟩
  | @uAtMostR hunqual _ _ _ P₀ n r x f hinj hf d₀ =>
    rw [height_uAtMostR] at hd; rw [Multiset.erase_cons_tail P₀ (by simp)]
    have hf' : ∀ i, f i ∉ indsSequent
        ⟨R, S, ⟨x, .atMost n r .top⟩ ::ₘ (P₀.erase ⟨a, .bot⟩), Q⟩ := fun i => by
      have h' := notMem_indsSequent_erase_conIF (X := ⟨a, .bot⟩) (hf i)
      rwa [Multiset.erase_cons_tail P₀ (by simp)] at h'
    exact go (Deriv.uAtMostR hunqual hinj hf') (height_uAtMostR hunqual hinj hf') d₀ hd
  | uAtLeastL hunqual hinj hf d₀ =>
    rw [height_uAtLeastL] at hd
    have hf' : ∀ i, _ ∉ indsSequent ⟨R, _ ::ₘ _, P.erase ⟨a, .bot⟩, Q⟩ :=
      fun i => notMem_indsSequent_erase_conIF (hf i)
    exact go (Deriv.uAtLeastL hunqual hinj hf') (height_uAtLeastL hunqual hinj hf') d₀ hd
  | uAtLeastR hunqual hr hA d₀ =>
    obtain ⟨d', hm⟩ := pair_le_sup (d_h := fun i j hij => (d₀ i j hij).height) fun i j hij =>
      ih (d₀ i j hij).height (lt_of_lt_of_le (height_uAtLeastR_lt hunqual hr hA d₀ hij) hd)
        (d₀ i j hij).toDerivableLe
    rw [height_uAtLeastR] at hd
    have hA' := (Multiset.mem_erase_of_ne (b := ⟨a, .bot⟩) (by simp)).mpr hA
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.uAtLeastR hunqual hr hA' d', le_trans (height_uAtLeastR_le hunqual hr hA' d' hm) hd⟩
  | eql heq d₀ => rw [height_eql] at hd; exact go (Deriv.eql heq) (height_eql heq) d₀ hd
  | eqeucl heq hab hac d₀ =>
    rw [height_eqeucl] at hd
    exact go (Deriv.eqeucl heq hab hac) (height_eqeucl heq hab hac) d₀ hd
  | eqrepli heq hab haC d₀ =>
    rw [height_eqrepli] at hd
    exact go (Deriv.eqrepli heq hab haC) (height_eqrepli heq hab haC) d₀ hd
  | eqreplii heq hab hF hrep d₀ =>
    rw [height_eqreplii] at hd
    exact go (Deriv.eqreplii heq hab hF hrep) (height_eqreplii heq hab hF hrep) d₀ hd
  | ineql hineq d₀ =>
    rw [height_ineql] at hd; exact go (Deriv.ineql hineq) (height_ineql hineq) d₀ hd
  | ineqr hineq d₀ =>
    rw [height_ineqr] at hd; exact go (Deriv.ineqr hineq) (height_ineqr hineq) d₀ hd
  | rnegl hneg d₀ =>
    rw [height_rnegl] at hd; exact go (Deriv.rnegl hneg) (height_rnegl hneg) d₀ hd
  | rnegr hneg d₀ =>
    rw [height_rnegr] at hd; exact go (Deriv.rnegr hneg) (height_rnegr hneg) d₀ hd
  | univl huniv d₀ =>
    rw [height_univl] at hd; exact go (Deriv.univl huniv) (height_univl huniv) d₀ hd
  | selfl hself d₀ =>
    rw [height_selfl] at hd; exact go (Deriv.selfl hself) (height_selfl hself) d₀ hd
  | @selfr hself _ _ _ P₀ _ _ d₀ =>
    rw [height_selfr] at hd; rw [Multiset.erase_cons_tail P₀ (by simp)]
    exact go (Deriv.selfr hself) (height_selfr hself) d₀ hd

/-- Height-preserving elimination of an inert consequent formula `a : ⊥`. -/
theorem derivableLe_dropBotR {h : ℕ} {a : Ind}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (hd : DerivableLe cfg h ⟨R, S, ⟨a, .bot⟩ ::ₘ P, Q⟩) :
    DerivableLe cfg h ⟨R, S, P, Q⟩ := by
  classical
  simpa [Multiset.erase_cons_head] using derivableLe_dropBotR_erase (a := a) hd

/-- Elimination of an inert consequent formula `a : ⊥`. -/
theorem derivable_dropBotR {a : Ind}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (hd : Derivable cfg ⟨R, S, ⟨a, .bot⟩ ::ₘ P, Q⟩) :
    Derivable cfg ⟨R, S, P, Q⟩ := by
  rw [derivable_iff_exists_derivableLe] at hd ⊢
  rcases hd with ⟨h, hd⟩
  exact ⟨h, derivableLe_dropBotR hd⟩

/-- Height-preserving elimination of a list of inert consequent formulae `a : ⊥`. -/
theorem derivableLe_dropBotR_list {h : ℕ} :
    ∀ (as : List Ind) {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)},
      DerivableLe cfg h ⟨R, S, Multiset.ofList (as.map (⟨·, .bot⟩)) + P, Q⟩ →
        DerivableLe cfg h ⟨R, S, P, Q⟩
  | [], _, _, _, _, hd => by simpa using hd
  | a :: as, _, _, _, _, hd => by
    simp only [List.map_cons, ← Multiset.cons_coe, Multiset.cons_add] at hd
    exact derivableLe_dropBotR_list as (derivableLe_dropBotR hd)

/-- Height-preserving elimination of a `Fin k`-indexed list of inert consequent formulae
`b i : ⊥`. -/
theorem derivableLe_dropBotR_ofFn {h k : ℕ} (b : Fin k → Ind)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (hd : DerivableLe cfg h
      ⟨R, S, Multiset.ofList (List.ofFn fun i : Fin k => ⟨b i, .bot⟩) + P, Q⟩) :
    DerivableLe cfg h ⟨R, S, P, Q⟩ := by
  have hmap : (List.ofFn fun i : Fin k => (⟨b i, .bot⟩ : IntFormula CName RName Ind)) =
      (List.ofFn b).map (⟨·, .bot⟩) := by
    rw [List.map_ofFn]; rfl
  rw [hmap] at hd
  exact derivableLe_dropBotR_list (List.ofFn b) hd

end DropInert

/-! ### General Identity (`thm:admissible-rules` (i)) -/

section GeneralIdentity

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}

private lemma mem_ofFn_add {α : Type*} {k : ℕ} (g : Fin k → α) (M : Multiset α) (i : Fin k) :
    g i ∈ Multiset.ofList (List.ofFn g) + M :=
  Multiset.mem_add.mpr (.inl (Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)))

private lemma mem_ltEq_add {k : ℕ} (b : Fin k → Ind)
    (Q : Multiset (ExtFormula CName RName Ind RelSym)) {i j : Fin k} (hij : i < j) :
    .eq (b i) (b j) ∈ Multiset.ofList (ltEqList (CName := CName) (RName := RName)
      (RelSym := RelSym) b) + Q :=
  Multiset.mem_add.mpr (.inl (Multiset.mem_coe.mpr (mem_ltEqList_iff.mpr ⟨i, j, hij, rfl⟩)))

variable [DecidableEq Ind] [Infinite Ind]

private lemma derivable_id_if_aux {cfg : CalcSpec RelSym} (hwf : cfg.IsWellFormed)
    {w : ℕ} {a : Ind} {P : Concept CName RName Ind}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P' : Multiset (IntFormula CName RName Ind)}
    (hw : weightConcept P ≤ w) (hP : P.AllowedIn cfg) :
    Derivable cfg ⟨R, ⟨a, P⟩ ::ₘ S, ⟨a, P⟩ ::ₘ P', Q⟩ := by
  classical
  refine Nat.strong_induction_on
    (motive := fun w => ∀ (a : Ind) (P : Concept CName RName Ind)
      (R Q : Multiset (ExtFormula CName RName Ind RelSym))
      (S P' : Multiset (IntFormula CName RName Ind)),
      weightConcept P ≤ w → P.AllowedIn cfg →
      Derivable cfg ⟨R, ⟨a, P⟩ ::ₘ S, ⟨a, P⟩ ::ₘ P', Q⟩)
    w (fun w ih a P R Q S P' hw hP => ?_) a P R Q S P' hw hP
  cases P with
  | atom C =>
    exact (Deriv.idc (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _)).toDerivable
  | bot => exact (Deriv.botl (Multiset.mem_cons_self _ _)).toDerivable
  | top => exact (Deriv.topr (Multiset.mem_cons_self _ _)).toDerivable
  | neg A =>
    simp only [weightConcept_neg] at hw; simp only [Concept.allowedIn_neg] at hP
    have ⟨d⟩ := (derivable_def _ _).mp (ih (weightConcept A) (by omega) a A R Q S P' le_rfl hP)
    exact (Deriv.negl (by rw [Multiset.cons_swap]; exact Deriv.negr d)).toDerivable
  | dis A B =>
    simp only [weightConcept_dis] at hw; simp only [Concept.allowedIn_dis] at hP
    have ⟨d₁⟩ := (derivable_def _ _).mp
      (ih (weightConcept A) (by omega) a A R Q S (⟨a, B⟩ ::ₘ P') le_rfl hP.1)
    have ⟨d₂⟩ := (derivable_def _ _).mp
      (ih (weightConcept B) (by omega) a B R Q S (⟨a, A⟩ ::ₘ P') le_rfl hP.2)
    rw [Multiset.cons_swap] at d₂
    exact (Deriv.disl (Deriv.disr d₁) (Deriv.disr d₂)).toDerivable
  | con A B =>
    simp only [weightConcept_con] at hw; simp only [Concept.allowedIn_con] at hP
    have ⟨d₁⟩ := (derivable_def _ _).mp
      (ih (weightConcept A) (by omega) a A R Q (⟨a, B⟩ ::ₘ S) P' le_rfl hP.1)
    have ⟨d₂⟩ := (derivable_def _ _).mp
      (ih (weightConcept B) (by omega) a B R Q (⟨a, A⟩ ::ₘ S) P' le_rfl hP.2)
    rw [Multiset.cons_swap] at d₂
    exact (Deriv.conr (Deriv.conl d₁) (Deriv.conl d₂)).toDerivable
  | ex r A =>
    simp only [weightConcept_ex] at hw; simp only [Concept.allowedIn_ex] at hP
    obtain ⟨b, hb⟩ := exists_freshInd (indsSequent ⟨R, ⟨a, .ex r A⟩ ::ₘ S, ⟨a, .ex r A⟩ ::ₘ P', Q⟩)
    have ⟨d⟩ := (derivable_def _ _).mp
      (ih (weightConcept A) (by omega) b A (.role r a b ::ₘ R) Q S (⟨a, .ex r A⟩ ::ₘ P')
        le_rfl hP.2)
    exact (Deriv.exl hb (Deriv.exr (Multiset.mem_cons_self _ _)
      (Multiset.mem_cons_self _ _) d)).toDerivable
  | all r A =>
    simp only [weightConcept_all] at hw; simp only [Concept.allowedIn_all] at hP
    obtain ⟨b, hb⟩ := exists_freshInd
      (indsSequent ⟨R, ⟨a, .all r A⟩ ::ₘ S, ⟨a, .all r A⟩ ::ₘ P', Q⟩)
    have ⟨d⟩ := (derivable_def _ _).mp
      (ih (weightConcept A) (by omega) b A (.role r a b ::ₘ R) Q (⟨a, .all r A⟩ ::ₘ S) P'
        le_rfl hP.2)
    exact (Deriv.allr hb (Deriv.alll (Multiset.mem_cons_self _ _)
      (Multiset.mem_cons_self _ _) d)).toDerivable
  | nominal b =>
    simp only [Concept.allowedIn_nominal] at hP
    exact (Deriv.noml hP (Multiset.mem_cons_self _ _) (Deriv.nomr hP (Multiset.mem_cons_self _ _)
      (Deriv.idrEq (hwf.nom_eq hP) (Multiset.mem_cons_self _ _)
        (Multiset.mem_cons_self _ _)))).toDerivable
  | atMost n r A =>
    simp only [weightConcept_atMost] at hw; simp only [Concept.allowedIn_atMost] at hP
    rcases hP.2 with ⟨hqual, hA⟩ | ⟨hunqual, rfl⟩
    · have heq := hwf.qualNum_eq hqual
      obtain ⟨b, hinj, hb⟩ := exists_freshTuple
        (indsSequent ⟨R, ⟨a, .atMost n r A⟩ ::ₘ S, ⟨a, .atMost n r A⟩ ::ₘ P', Q⟩) (n + 1)
      let R' := Multiset.ofList (List.ofFn fun i : Fin (n + 1) => .role r a (b i)) + R
      let S' := Multiset.ofList (List.ofFn fun i : Fin (n + 1) => ⟨b i, A⟩) +
        (⟨a, .atMost n r A⟩ ::ₘ S)
      let Q' := Multiset.ofList (ltEqList (CName := CName) (RName := RName)
        (RelSym := RelSym) b) + Q
      have d₁ : (i : Fin (n + 1)) → Deriv cfg ⟨R', S', ⟨b i, A⟩ ::ₘ P', Q'⟩ := fun i => by
        have hid := ih (weightConcept A) (by omega) (b i) A R' Q' (S'.erase ⟨b i, A⟩) P' le_rfl hA
        have hmem : ⟨b i, A⟩ ∈ S' := mem_ofFn_add _ (⟨a, .atMost n r A⟩ ::ₘ S) i
        rw [Multiset.cons_erase hmem] at hid
        exact Classical.choice ((derivable_def _ _).mp hid)
      exact (Deriv.qAtMostR hqual hinj hb (Deriv.qAtMostL hqual
        (fun i => mem_ofFn_add (fun i => .role r a (b i)) R i)
        (Multiset.mem_add.mpr (.inr (Multiset.mem_cons_self _ _))) d₁
        (fun i j hij => Deriv.idrEq heq (Multiset.mem_cons_self _ _)
          (mem_ltEq_add b Q hij)))).toDerivable
    · obtain ⟨b, hinj, hb⟩ := exists_freshTuple
        (indsSequent ⟨R, ⟨a, .atMost n r .top⟩ ::ₘ S, ⟨a, .atMost n r .top⟩ ::ₘ P', Q⟩) (n + 1)
      exact (Deriv.uAtMostR hunqual hinj hb (Deriv.uAtMostL hunqual
        (fun i => mem_ofFn_add (fun i => .role r a (b i)) R i) (Multiset.mem_cons_self _ _)
        (fun i j hij => Deriv.idrEq (hwf.unqualNum_eq hunqual) (Multiset.mem_cons_self _ _)
          (mem_ltEq_add b Q hij)))).toDerivable
  | atLeast n r A =>
    simp only [weightConcept_atLeast] at hw; simp only [Concept.allowedIn_atLeast] at hP
    rcases hP.2 with ⟨hqual, hA⟩ | ⟨hunqual, rfl⟩
    · have heq := hwf.qualNum_eq hqual
      obtain ⟨b, hinj, hb⟩ := exists_freshTuple
        (indsSequent ⟨R, ⟨a, .atLeast n r A⟩ ::ₘ S, ⟨a, .atLeast n r A⟩ ::ₘ P', Q⟩) n
      let R' := Multiset.ofList (List.ofFn fun i : Fin n => .role r a (b i)) + R
      let S' := Multiset.ofList (List.ofFn fun i : Fin n => ⟨b i, A⟩) + S
      let Q' := Multiset.ofList (ltEqList (CName := CName) (RName := RName)
        (RelSym := RelSym) b) + Q
      have d₁ : (i : Fin n) →
          Deriv cfg ⟨R', S', ⟨b i, A⟩ ::ₘ (⟨a, .atLeast n r A⟩ ::ₘ P'), Q'⟩ := fun i => by
        have hid := ih (weightConcept A) (by omega) (b i) A R' Q' (S'.erase ⟨b i, A⟩)
          (⟨a, .atLeast n r A⟩ ::ₘ P') le_rfl hA
        have hmem : ⟨b i, A⟩ ∈ S' := mem_ofFn_add (fun i => ⟨b i, A⟩) S i
        rw [Multiset.cons_erase hmem] at hid
        exact Classical.choice ((derivable_def _ _).mp hid)
      exact (Deriv.qAtLeastL hqual hinj hb (Deriv.qAtLeastR hqual
        (fun i => mem_ofFn_add (fun i => .role r a (b i)) R i) (Multiset.mem_cons_self _ _) d₁
        (fun i j hij => Deriv.idrEq heq (Multiset.mem_cons_self _ _)
          (mem_ltEq_add b Q hij)))).toDerivable
    · obtain ⟨b, hinj, hb⟩ := exists_freshTuple
        (indsSequent ⟨R, ⟨a, .atLeast n r .top⟩ ::ₘ S, ⟨a, .atLeast n r .top⟩ ::ₘ P', Q⟩) n
      exact (Deriv.uAtLeastL hunqual hinj hb (Deriv.uAtLeastR hunqual
        (fun i => mem_ofFn_add (fun i => .role r a (b i)) R i) (Multiset.mem_cons_self _ _)
        (fun i j hij => Deriv.idrEq (hwf.unqualNum_eq hunqual) (Multiset.mem_cons_self _ _)
          (mem_ltEq_add b Q hij)))).toDerivable
  | self r =>
    simp only [Concept.allowedIn_self] at hP
    exact (Deriv.selfl hP.1 (Deriv.selfr hP.1
      (Deriv.idrRole (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _)))).toDerivable

/-- General identity axiom for all well-formed concepts / internal formulae (`thm:admissible-rules`
(i)). -/
theorem derivable_id_if {cfg : CalcSpec RelSym} (hwf : cfg.IsWellFormed)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P' : Multiset (IntFormula CName RName Ind)}
    {a : Ind} {P : Concept CName RName Ind} (hP : P.AllowedIn cfg) :
    Derivable cfg ⟨R, ⟨a, P⟩ ::ₘ S, ⟨a, P⟩ ::ₘ P', Q⟩ :=
  derivable_id_if_aux hwf le_rfl hP

private lemma derivable_id_ef_aux {cfg : CalcSpec RelSym} (hwf : cfg.IsWellFormed)
    {w : ℕ} {F : ExtFormula CName RName Ind RelSym}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (hw : weightEF cfg.ddrSchema F ≤ w) (hF : F.AllowedIn cfg) :
    Derivable cfg ⟨F ::ₘ R, S, P, F ::ₘ Q⟩ := by
  refine Nat.strong_induction_on
    (motive := fun w => ∀ (F : ExtFormula CName RName Ind RelSym)
      (R Q : Multiset (ExtFormula CName RName Ind RelSym))
      (S P : Multiset (IntFormula CName RName Ind)),
      weightEF cfg.ddrSchema F ≤ w → F.AllowedIn cfg →
      Derivable cfg ⟨F ::ₘ R, S, P, F ::ₘ Q⟩)
    w (fun w ih F R Q S P hw hF => ?_) F R Q S P hw hF
  cases F with
  | gci A B =>
    simp only [ExtFormula.allowedIn_gci] at hF
    obtain ⟨b, hb⟩ := exists_freshInd (indsSequent ⟨.gci A B ::ₘ R, S, P, .gci A B ::ₘ Q⟩)
    have ⟨d₁⟩ := (derivable_def _ _).mp (derivable_id_if hwf (R := .gci A B ::ₘ R)
      (Q := Q) (S := S) (P' := ⟨b, B⟩ ::ₘ P) (a := b) hF.1)
    have ⟨d₂⟩ := (derivable_def _ _).mp (derivable_id_if hwf (R := .gci A B ::ₘ R)
      (Q := Q) (S := ⟨b, A⟩ ::ₘ S) (P' := P) (a := b) hF.2)
    exact (Deriv.gcir hb (Deriv.gcil (Multiset.mem_cons_self _ _) d₁ d₂)).toDerivable
  | role r a b =>
    exact (Deriv.idrRole (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _)).toDerivable
  | negRole r a b =>
    simp only [ExtFormula.allowedIn_negRole] at hF
    refine (Deriv.rnegl hF.1 ?_).toDerivable
    rw [Multiset.cons_swap]
    exact Deriv.rnegr hF.1 (Deriv.idrRole (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _))
  | comp r s a b =>
    simp only [weightEF_comp] at hw; simp only [ExtFormula.allowedIn_comp] at hF
    obtain ⟨c, hc⟩ := exists_freshInd
      (indsSequent ⟨.comp r s a b ::ₘ R, S, P, .comp r s a b ::ₘ Q⟩)
    have hr_pos := weightRoleExpr_pos r; have hs_pos := weightRoleExpr_pos s
    have ⟨d₁⟩ := (derivable_def _ _).mp
      (ih (weightRoleExpr r) (by omega) (mkRoleAtom r a c) (mkRoleAtom s c b ::ₘ R)
        (.comp r s a b ::ₘ Q) S P (by rw [weightEF_mkRoleAtom])
        ((ExtFormula.allowedIn_mkRoleAtom cfg r a c).mpr hF.2.1))
    have ⟨d₂⟩ := (derivable_def _ _).mp
      (ih (weightRoleExpr s) (by omega) (mkRoleAtom s c b) (mkRoleAtom r a c ::ₘ R)
        (.comp r s a b ::ₘ Q) S P (by rw [weightEF_mkRoleAtom])
        ((ExtFormula.allowedIn_mkRoleAtom cfg s c b).mpr hF.2.2))
    rw [Multiset.cons_swap] at d₂
    exact (Deriv.compl hF.1 hc (Deriv.compr hF.1 (Multiset.mem_cons_self _ _) d₁ d₂)).toDerivable
  | rra rel roles =>
    simp only [ExtFormula.allowedIn_rra] at hF
    rcases hF with ⟨sch, hsch, hlen, _⟩
    obtain ⟨f, hinj, hf⟩ := exists_freshTuple
      (indsSequent ⟨.rra rel roles ::ₘ R, S, P, .rra rel roles ::ₘ Q⟩) sch.varCount
    let R' := Multiset.ofList (sch.ant.map (DDAtom.evalSyntax roles f)) + (.rra rel roles ::ₘ R)
    let Q' := Multiset.ofList (sch.con.map (DDAtom.evalSyntax roles f)) + Q
    have hrra : .rra rel roles ∈ R' := Multiset.mem_add.mpr (.inr (Multiset.mem_cons_self _ _))
    have hant : ∀ x ∈ sch.ant, x.evalSyntax roles f ∈ R' := fun x hx =>
      Multiset.mem_add.mpr (.inl (Multiset.mem_coe.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)))
    have d₀ : (i : Fin sch.con.length) →
        Deriv cfg ⟨(sch.con[i].evalSyntax roles f) ::ₘ R', S, P, Q'⟩ := fun i => by
      have hmem_con : sch.con[i] ∈ sch.con := List.getElem_mem i.2
      have hmem_Q : sch.con[i].evalSyntax (CName := CName) (RelSym := RelSym) roles f ∈ Q' :=
        Multiset.mem_add.mpr (.inl (Multiset.mem_coe.mpr
          (List.mem_map.mpr ⟨sch.con[i], hmem_con, rfl⟩)))
      cases hatom : sch.con[i] with
      | role idx u v =>
        rw [hatom, DDAtom.evalSyntax_role] at hmem_Q; rw [DDAtom.evalSyntax_role]
        exact Deriv.idrRole (Multiset.mem_cons_self _ _) hmem_Q
      | eq u v =>
        have husesEq : sch.usesEq = true := by
          rw [DDRSchema.usesEq_def]
          exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
            ⟨sch.con[i], hmem_con, by simp [hatom]⟩))
        have heq := hwf.ddr_eq rel sch hsch husesEq
        rw [hatom, DDAtom.evalSyntax_eq] at hmem_Q; rw [DDAtom.evalSyntax_eq]
        exact Deriv.idrEq heq (Multiset.mem_cons_self _ _) hmem_Q
    exact (Deriv.ddrr hsch hlen hinj hf (Deriv.ddrl hsch hlen hrra hant d₀)).toDerivable
  | cria lhs rhs =>
    simp only [weightEF_cria] at hw; simp only [ExtFormula.allowedIn_cria] at hF
    obtain ⟨a, b, hne, ha, hb⟩ := exists_freshPair
      (indsSequent ⟨.cria lhs rhs ::ₘ R, S, P, .cria lhs rhs ::ₘ Q⟩)
    have ⟨d₁⟩ := (derivable_def _ _).mp
      (ih (weightRoleExpr lhs) (by omega) (mkRoleAtom lhs a b) (.cria lhs rhs ::ₘ R)
        (.role rhs a b ::ₘ Q) S P (by rw [weightEF_mkRoleAtom])
        ((ExtFormula.allowedIn_mkRoleAtom cfg lhs a b).mpr hF.2.1))
    have d₂ : Deriv cfg ⟨.role rhs a b ::ₘ mkRoleAtom lhs a b ::ₘ (.cria lhs rhs ::ₘ R),
        S, P, .role rhs a b ::ₘ Q⟩ :=
      Deriv.idrRole (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _)
    exact (Deriv.criar hF.1 hne ha hb
      (Deriv.crial hF.1 (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) d₁ d₂)).toDerivable
  | eq a b =>
    simp only [ExtFormula.allowedIn_eq] at hF
    exact (Deriv.idrEq hF (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _)).toDerivable
  | ineq a b =>
    simp only [ExtFormula.allowedIn_ineq] at hF
    refine (Deriv.ineql hF ?_).toDerivable
    rw [Multiset.cons_swap]
    exact Deriv.ineqr hF (Deriv.idrEq (hwf.ineq_eq hF)
      (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _))

/-- General identity axiom for all well-formed external formulae (`thm:admissible-rules` (i)). -/
theorem derivable_id_ef {cfg : CalcSpec RelSym} (hwf : cfg.IsWellFormed)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    {F : ExtFormula CName RName Ind RelSym} (hF : F.AllowedIn cfg) :
    Derivable cfg ⟨F ::ₘ R, S, P, F ::ₘ Q⟩ :=
  derivable_id_ef_aux hwf le_rfl hF

end GeneralIdentity

end

end Papers.arxiv_2206_09020
