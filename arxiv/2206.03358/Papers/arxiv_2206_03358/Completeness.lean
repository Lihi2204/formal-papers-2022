module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana de Almeida Borges, "Towards a Coq
   formalization of a quantified modal logic", arXiv:2206.03358 (v1),
   https://arxiv.org/abs/2206.03358v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03358.ProofSystem
public import Papers.arxiv_2206_03358.Semantics
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat

/-!
# Finite Constant-Domain Kripke Completeness of $\mathsf{QRC}_1$

This module proves completeness of the Quantified Reflection Calculus with one modality
($\mathsf{QRC}_1$) with respect to adequate, finite, constant-domain, irreflexive Kripke models in
standard Lean axioms, together with explicit computable upper bounds on the world and domain
cardinalities of countermodels.

Given any unprovable sequent $\varphi_0 \not\leadsto \psi_0$, the construction proceeds in five
stages:

1. **Bound-variable freshening (`Model.satisfies_cleanBound_iff`)**: recursively alpha-rename all
   quantifier-bound variables of $\varphi_0$ and $\psi_0$ via `Formula.cleanBound` into a disjoint
   middle interval $[N_0, N_2)$ strictly above all original variables of $\varphi_0$ and $\psi_0$,
   preserving both $\mathsf{QRC}_1$-derivability and Kripke satisfaction at every world and
   assignment.
2. **Three-interval variable partition and finite term domain**: form the finite constant domain of
   terms `D_set` from all constants of the signature together with the free variables of the cleaned
   formulas (lying in $[0, N_0)$) and a fresh variable pool $[N_2, N_2 + 2K + 2)$ strictly above
   all bound variables, where $K$ bounds the free-variable count of every subformula of the cleaned
   pair. Every domain term is thereby automatically capture-free for every subformula.
3. **Finite subformula-instance closure**: collect all simultaneous `D_set`-substitutions of
   subformulas of the cleaned pair into a finite formula set `S_D`, bounding both free-variable
   cardinalities and quantifier-bound variables across `S_D`.
4. **Bounded-depth strict-prefix canonical tree**: take worlds to be finite diamond chains rooted at
   the cleaned antecedent $\varphi_1$ with entries in `S_D`, ordered by strict list-prefix
   extension. Strict modal-depth decrease along $\Diamond$-derivations bounds chain lengths by
   $\mathrm{modalDepth}(\varphi_0)$, yielding a finite, transitive, irreflexive, rooted,
   constant-domain adequate Kripke model.
5. **Truth lemma and root evaluation**: prove by induction on subformulas that satisfaction at world
   $w$ under assignment $g$ is equivalent to $\mathsf{QRC}_1$-derivability from the chain tip of $w$
   to the $g$-substituted subformula, using fresh witness variables from $[N_2, N_2 + 2K + 2)$ and
   `QRC1Proof.var_all_intro_right` for universal quantifiers. Evaluating at the singleton root chain
   $[\varphi_1]$ yields a finite constant-domain irreflexive countermodel satisfying $\varphi_0$ and
   refuting $\psi_0$.

## Main declarations

* `Papers.arxiv_2206_03358.Model.satisfies_cleanBound_iff`: semantic invariance of recursive
  bound-variable freshening `Formula.cleanBound` across all adequate Kripke models.
* `Papers.arxiv_2206_03358.cleanPairSubformulas`, `domBound`, `worldBound`: computable subformula
  closure and explicit finite cardinality upper bounds on countermodel domains and worlds.
* `Papers.arxiv_2206_03358.QRC1Proof.exists_bounded_countermodel`: existence of an adequate,
  finite, constant-domain, irreflexive countermodel satisfying explicit `worldBound` and `domBound`
  cardinality bounds whenever $\varphi \not\leadsto \psi$.
* `Papers.arxiv_2206_03358.QRC1Proof.completeness_constant_domain`: constant-domain finite
  irreflexive Kripke completeness of $\mathsf{QRC}_1$.
* `Papers.arxiv_2206_03358.QRC1Proof.of_constant_domain_irrefl_valid`,
  `QRC1Proof.of_bounded_constant_domain_irrefl_valid`: contrapositive semantic completeness
  criteria.
* `Papers.arxiv_2206_03358.binaryPred_diam_irrefl_multiworld_countermodel`: concrete benchmark
  exhibiting a multi-world constant-domain irreflexive countermodel for
  $\Diamond S(x, x) \not\leadsto \Diamond \Diamond S(x, x)$.

## Source correspondence

* Section 4 (`\label{sec:semantics}`, Theorem 4.5 `\label{thm:constant_domain}`, lines 460–469):
  `QRC1Proof.completeness_constant_domain`, `QRC1Proof.exists_bounded_countermodel`,
  `QRC1Proof.of_constant_domain_irrefl_valid`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_03358

/-! ### Fresh-variable bounds and semantic equivalence of `Formula.cleanBound` -/

/-- Every variable belonging to a finite set `S` is strictly smaller than `freshVar S`. -/
theorem lt_freshVar_of_mem {S : Finset VarName} {v : VarName} (hv : v ∈ S) :
    v < freshVar S := by
  rw [freshVar_def]
  exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hv)

/-- Every term has at most one free variable (`1` for a variable, `0` for a constant). -/
theorem Term.card_fv_le_one {sig : Signature} (t : Term sig) : t.fv.card ≤ 1 := by
  cases t <;> simp

/-- Simultaneous variable substitution never increases the number of free variables of a formula. -/
theorem Formula.card_fv_substVars_le {sig : Signature} (χ : Formula sig)
    (σ : VarName → Term sig) :
    (χ.substVars σ).fv.card ≤ χ.fv.card := by
  calc
    (χ.substVars σ).fv.card
      ≤ (χ.fv.biUnion fun x ↦ (σ x).fv).card :=
        Finset.card_le_card (χ.fv_substVars_subset σ)
    _ ≤ χ.fv.card * 1 :=
        Finset.card_biUnion_le_card_mul χ.fv (fun x ↦ (σ x).fv) 1 fun x _ ↦ (σ x).card_fv_le_one
    _ = χ.fv.card := Nat.mul_one χ.fv.card

/-- Every modal diamond chain starting from `α` has length at most `α.modalDepth`. -/
theorem IsDiamChain.length_le_modalDepth {sig : Signature} {α : Formula sig}
    {l : List (Formula sig)} (hc : IsDiamChain α l) :
    l.length ≤ α.modalDepth := by
  induction hc with
  | nil _ => exact Nat.zero_le _
  | cons h _ ih =>
    have hlt := QRC1Proof.diam_step_modalDepth_lt h
    simp only [List.length_cons]
    omega

/-- Semantic invariance of `Formula.cleanBound`: when `B` strictly exceeds every variable occurring
in `χ`, `(χ.cleanBound B).1` is satisfied at `(w, g)` in an adequate Kripke model `M` if and only if
`χ` is satisfied at `(w, g)`. -/
theorem Model.satisfies_cleanBound_iff {sig : Signature} (M : Model sig) (w : M.World)
    (g : M.Assignment w) {B : VarName} {χ : Formula sig} (hB : ∀ v ∈ χ.allVars, v < B) :
    M.Satisfies w g (χ.cleanBound B).1 ↔ M.Satisfies w g χ := by
  induction χ generalizing w B with
  | top => simp
  | atom _ _ => simp
  | conj χ₁ χ₂ ih₁ ih₂ =>
    have hB₁ : ∀ v ∈ χ₁.allVars, v < B := fun v hv ↦
      hB v (by rw [Formula.allVars_conj]; exact Finset.mem_union_left _ hv)
    have hB₂ : ∀ v ∈ χ₂.allVars, v < (χ₁.cleanBound B).2 := fun v hv ↦
      Nat.lt_of_lt_of_le
        (hB v (by rw [Formula.allVars_conj]; exact Finset.mem_union_right _ hv))
        (Formula.le_cleanBound_snd B χ₁)
    simp only [Formula.cleanBound_conj, RawModel.satisfies_conj]
    exact and_congr (ih₁ w g hB₁) (ih₂ w g hB₂)
  | diam χ₁ ih =>
    have hB₁ : ∀ v ∈ χ₁.allVars, v < B := fun v hv ↦
      hB v (by rwa [Formula.allVars_diam])
    simp only [Formula.cleanBound_diam, RawModel.satisfies_diam]
    exact exists_congr fun u ↦ and_congr_right fun _ ↦ ih u (M.eta w u ∘ g) hB₁
  | all x χ₁ ih =>
    have hB₁ : ∀ v ∈ χ₁.allVars, v < B := fun v hv ↦
      hB v (by rw [Formula.allVars_all]; exact Finset.mem_insert_of_mem hv)
    have hfresh : (χ₁.cleanBound B).2 ∉ (χ₁.cleanBound B).1.allVars := fun hmem ↦
      Nat.lt_irrefl _ (Formula.cleanBound_allVars_lt hB₁ _ hmem)
    simp only [Formula.cleanBound_all]
    rw [M.satisfies_all_sub_fresh_iff w g x hfresh,
      M.satisfies_all_iff_forall_update, M.satisfies_all_iff_forall_update]
    exact forall_congr' fun d ↦ ih w (Function.update g x d) hB₁

/-! ### Explicit countermodel cardinality bounds -/

/-- Finite set of syntactic subformulas of the bound-variable cleaned pair associated with `φ` and
`ψ`. -/
def cleanPairSubformulas {sig : Signature} (φ ψ : Formula sig) : Finset (Formula sig) :=
  let N₀ := freshVar (φ.allVars ∪ ψ.allVars)
  let c₁ := φ.cleanBound N₀
  let c₂ := ψ.cleanBound c₁.2
  c₁.1.subformulas ∪ c₂.1.subformulas

theorem cleanPairSubformulas_def {sig : Signature} (φ ψ : Formula sig) :
    cleanPairSubformulas φ ψ =
      let N₀ := freshVar (φ.allVars ∪ ψ.allVars)
      let c₁ := φ.cleanBound N₀
      let c₂ := ψ.cleanBound c₁.2
      c₁.1.subformulas ∪ c₂.1.subformulas := rfl

/-- Explicit computable upper bound on the domain cardinality `Fintype.card (M.Dom w)` of the
canonical constant-domain countermodel for `φ` and `ψ`. -/
def domBound {sig : Signature} (φ ψ : Formula sig) : ℕ :=
  let subf := cleanPairSubformulas φ ψ
  let K := subf.sup fun χ ↦ χ.fv.card
  (φ.fv ∪ ψ.fv).card + 2 * K + 2 + Fintype.card sig.Consts

theorem domBound_def {sig : Signature} (φ ψ : Formula sig) :
    domBound φ ψ =
      let subf := cleanPairSubformulas φ ψ
      let K := subf.sup fun χ ↦ χ.fv.card
      (φ.fv ∪ ψ.fv).card + 2 * K + 2 + Fintype.card sig.Consts := rfl

/-- The domain cardinality upper bound `domBound φ ψ` is always positive. -/
theorem domBound_pos {sig : Signature} (φ ψ : Formula sig) : 0 < domBound φ ψ := by
  rw [domBound_def]
  dsimp only
  omega

/-- Explicit computable upper bound on the world cardinality `Fintype.card M.World` of the canonical
constant-domain countermodel for `φ` and `ψ`. -/
def worldBound {sig : Signature} (φ ψ : Formula sig) : ℕ :=
  let subf := cleanPairSubformulas φ ψ
  let K := subf.sup fun χ ↦ χ.fv.card
  (subf.card * domBound φ ψ ^ K + 1) ^ φ.modalDepth

theorem worldBound_def {sig : Signature} (φ ψ : Formula sig) :
    worldBound φ ψ =
      let subf := cleanPairSubformulas φ ψ
      let K := subf.sup fun χ ↦ χ.fv.card
      (subf.card * domBound φ ψ ^ K + 1) ^ φ.modalDepth := rfl

/-- The world cardinality upper bound `worldBound φ ψ` is always positive. -/
theorem worldBound_pos {sig : Signature} (φ ψ : Formula sig) : 0 < worldBound φ ψ := by
  rw [worldBound_def]
  dsimp only
  exact Nat.one_le_pow _ _ (Nat.succ_pos _)

/-! ### Bounded-length formula lists and diamond-chain tips -/

section ChainHelpers

variable {sig : Signature}

private def formulaListsUpTo (S : Finset (Formula sig)) : ℕ → Finset (List (Formula sig))
  | 0 => {[]}
  | n + 1 => insert [] ((S ×ˢ formulaListsUpTo S n).image fun p ↦ p.1 :: p.2)

private lemma mem_formulaListsUpTo {S : Finset (Formula sig)} {n : ℕ}
    {l : List (Formula sig)} :
    l ∈ formulaListsUpTo S n ↔ l.length ≤ n ∧ ∀ α ∈ l, α ∈ S := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp [formulaListsUpTo]
    | cons a tl => simp [formulaListsUpTo]
  | succ n ih =>
    cases l with
    | nil => simp [formulaListsUpTo]
    | cons a tl =>
      simp only [formulaListsUpTo, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image,
        Finset.mem_product, Prod.exists, List.length_cons, Nat.add_le_add_iff_right,
        List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨b, rest, ⟨hb, hrest⟩, hcons⟩
        injection hcons with hb_eq hrest_eq
        subst hb_eq hrest_eq
        rcases ih.mp hrest with ⟨hlen, hmem⟩
        exact ⟨hlen, hb, hmem⟩
      · rintro ⟨hlen, ha, htl⟩
        exact ⟨a, tl, ⟨ha, ih.mpr ⟨hlen, htl⟩⟩, rfl⟩

private lemma card_formulaListsUpTo_le (S : Finset (Formula sig)) (n : ℕ) :
    (formulaListsUpTo S n).card ≤ (S.card + 1) ^ n := by
  induction n with
  | zero => simp [formulaListsUpTo]
  | succ n ih =>
    have hone : 1 ≤ (S.card + 1) ^ n := Nat.one_le_pow n (S.card + 1) (Nat.succ_pos S.card)
    calc
      (formulaListsUpTo S (n + 1)).card
        ≤ ((S ×ˢ formulaListsUpTo S n).image fun p ↦ p.1 :: p.2).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (S ×ˢ formulaListsUpTo S n).card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
      _ = S.card * (formulaListsUpTo S n).card + 1 := by rw [Finset.card_product]
      _ ≤ S.card * (S.card + 1) ^ n + (S.card + 1) ^ n :=
          Nat.add_le_add (Nat.mul_le_mul_left S.card ih) hone
      _ = (S.card + 1) ^ (n + 1) := by rw [Nat.pow_succ', Nat.add_mul, Nat.one_mul]

private def chainTip (φ₁ : Formula sig) (tail : List (Formula sig)) : Formula sig :=
  (φ₁ :: tail).getLast (List.cons_ne_nil φ₁ tail)

private lemma chainTip_nil (φ₁ : Formula sig) : chainTip φ₁ [] = φ₁ := rfl

private lemma chainTip_append_of_ne_nil (φ₁ : Formula sig) (tail : List (Formula sig))
    {l : List (Formula sig)} (hl : l ≠ []) :
    chainTip φ₁ (tail ++ l) = l.getLast hl := by
  induction tail generalizing φ₁ with
  | nil => exact List.getLast_cons hl
  | cons β tail' ih =>
    change (φ₁ :: β :: (tail' ++ l)).getLast _ = l.getLast hl
    rw [List.getLast_cons (List.cons_ne_nil β (tail' ++ l))]
    exact ih β

private lemma chainTip_snoc (φ₁ : Formula sig) (tail : List (Formula sig)) (γ : Formula sig) :
    chainTip φ₁ (tail ++ [γ]) = γ := by
  rw [chainTip_append_of_ne_nil φ₁ tail (List.cons_ne_nil γ [])]
  rfl

private lemma chainTip_mem {S : Finset (Formula sig)} {φ₁ : Formula sig}
    {tail : List (Formula sig)} (hφ₁ : φ₁ ∈ S) (htail : ∀ α ∈ tail, α ∈ S) :
    chainTip φ₁ tail ∈ S := by
  have hmem : chainTip φ₁ tail ∈ φ₁ :: tail := List.getLast_mem (List.cons_ne_nil φ₁ tail)
  rcases List.mem_cons.mp hmem with heq | htail_mem
  · rw [heq]
    exact hφ₁
  · exact htail _ htail_mem

private lemma isDiamChain_suffix {φ₁ : Formula sig} {tail l : List (Formula sig)}
    (hc : IsDiamChain φ₁ (tail ++ l)) :
    IsDiamChain (chainTip φ₁ tail) l := by
  induction tail generalizing φ₁ with
  | nil =>
    rw [chainTip_nil]
    exact hc
  | cons β tail' ih =>
    cases hc with
    | cons _ hc' =>
      change IsDiamChain ((φ₁ :: β :: tail').getLast _) l
      rw [List.getLast_cons (List.cons_ne_nil β tail')]
      exact ih hc'

private lemma isDiamChain_snoc_tip {φ₁ γ : Formula sig} {tail : List (Formula sig)}
    (hc : IsDiamChain φ₁ tail) (hstep : QRC1Proof (chainTip φ₁ tail) (.diam γ)) :
    IsDiamChain φ₁ (tail ++ [γ]) := by
  cases tail with
  | nil =>
    rw [chainTip_nil] at hstep
    exact IsDiamChain.singleton hstep
  | cons β tail' =>
    have hne : β :: tail' ≠ [] := List.cons_ne_nil β tail'
    change QRC1Proof ((φ₁ :: β :: tail').getLast _) (.diam γ) at hstep
    rw [List.getLast_cons hne] at hstep
    exact hc.snoc hne hstep

end ChainHelpers

/-! ### Three-interval variable partition, finite domain, and subformula instances -/

section CanonicalModel

variable {sig : Signature} (φ₀ ψ₀ : Formula sig)

private def baseFresh : VarName := freshVar (φ₀.allVars ∪ ψ₀.allVars)

private def cleanLeft : Formula sig := (φ₀.cleanBound (baseFresh φ₀ ψ₀)).1

private def midFresh : VarName := (φ₀.cleanBound (baseFresh φ₀ ψ₀)).2

private def cleanRight : Formula sig := (ψ₀.cleanBound (midFresh φ₀ ψ₀)).1

private def topFresh : VarName := (ψ₀.cleanBound (midFresh φ₀ ψ₀)).2

private def maxFvCard : ℕ := (cleanPairSubformulas φ₀ ψ₀).sup fun χ ↦ χ.fv.card

private def freshPool : Finset VarName :=
  Finset.Ico (topFresh φ₀ ψ₀) (topFresh φ₀ ψ₀ + 2 * maxFvCard φ₀ ψ₀ + 2)

private def domVars : Finset VarName :=
  ((cleanLeft φ₀ ψ₀).fv ∪ (cleanRight φ₀ ψ₀).fv) ∪ freshPool φ₀ ψ₀

private def domTerms : Finset (Term sig) :=
  (domVars φ₀ ψ₀).image Term.var ∪ Finset.univ.image Term.const

private abbrev CanonDom : Type := { t : Term sig // t ∈ domTerms φ₀ ψ₀ }

private lemma allVars_lt_baseFresh_left : ∀ v ∈ φ₀.allVars, v < baseFresh φ₀ ψ₀ :=
  fun _ hv ↦ lt_freshVar_of_mem (Finset.mem_union_left _ hv)

private lemma allVars_lt_baseFresh_right : ∀ v ∈ ψ₀.allVars, v < baseFresh φ₀ ψ₀ :=
  fun _ hv ↦ lt_freshVar_of_mem (Finset.mem_union_right _ hv)

private lemma baseFresh_le_midFresh : baseFresh φ₀ ψ₀ ≤ midFresh φ₀ ψ₀ :=
  Formula.le_cleanBound_snd (baseFresh φ₀ ψ₀) φ₀

private lemma midFresh_le_topFresh : midFresh φ₀ ψ₀ ≤ topFresh φ₀ ψ₀ :=
  Formula.le_cleanBound_snd (midFresh φ₀ ψ₀) ψ₀

private lemma allVars_lt_midFresh_right : ∀ v ∈ ψ₀.allVars, v < midFresh φ₀ ψ₀ :=
  fun v hv ↦ Nat.lt_of_lt_of_le (allVars_lt_baseFresh_right φ₀ ψ₀ v hv)
    (baseFresh_le_midFresh φ₀ ψ₀)

private lemma cleanLeft_fv : (cleanLeft φ₀ ψ₀).fv = φ₀.fv :=
  Formula.cleanBound_fv (allVars_lt_baseFresh_left φ₀ ψ₀)

private lemma cleanRight_fv : (cleanRight φ₀ ψ₀).fv = ψ₀.fv :=
  Formula.cleanBound_fv (allVars_lt_midFresh_right φ₀ ψ₀)

private lemma cleanPairSubformulas_eq :
    cleanPairSubformulas φ₀ ψ₀ =
      (cleanLeft φ₀ ψ₀).subformulas ∪ (cleanRight φ₀ ψ₀).subformulas := rfl

private lemma cleanLeft_mem_subformulas :
    cleanLeft φ₀ ψ₀ ∈ cleanPairSubformulas φ₀ ψ₀ :=
  Finset.mem_union_left _ (Formula.self_mem_subformulas _)

private lemma cleanRight_mem_subformulas :
    cleanRight φ₀ ψ₀ ∈ cleanPairSubformulas φ₀ ψ₀ :=
  Finset.mem_union_right _ (Formula.self_mem_subformulas _)

private lemma subformulas_closed {χ θ : Formula sig}
    (hχ : χ ∈ cleanPairSubformulas φ₀ ψ₀) (hθ : θ ∈ χ.subformulas) :
    θ ∈ cleanPairSubformulas φ₀ ψ₀ := by
  rw [cleanPairSubformulas_eq] at hχ ⊢
  rcases Finset.mem_union.mp hχ with h₁ | h₂
  · exact Finset.mem_union_left _ (Formula.subformulas_trans h₁ hθ)
  · exact Finset.mem_union_right _ (Formula.subformulas_trans h₂ hθ)

private lemma boundVars_mem_interval {χ : Formula sig}
    (hχ : χ ∈ cleanPairSubformulas φ₀ ψ₀) {b : VarName} (hb : b ∈ χ.boundVars) :
    baseFresh φ₀ ψ₀ ≤ b ∧ b < topFresh φ₀ ψ₀ := by
  rw [cleanPairSubformulas_eq] at hχ
  rcases Finset.mem_union.mp hχ with h₁ | h₂
  · have hb₁ := Formula.boundVars_subset_of_mem_subformulas h₁ hb
    have hbounds := Formula.cleanBound_boundVars_mem (allVars_lt_baseFresh_left φ₀ ψ₀) hb₁
    exact ⟨hbounds.1, Nat.lt_of_lt_of_le hbounds.2 (midFresh_le_topFresh φ₀ ψ₀)⟩
  · have hb₂ := Formula.boundVars_subset_of_mem_subformulas h₂ hb
    have hbounds := Formula.cleanBound_boundVars_mem (allVars_lt_midFresh_right φ₀ ψ₀) hb₂
    exact ⟨(baseFresh_le_midFresh φ₀ ψ₀).trans hbounds.1, hbounds.2⟩

private lemma mem_domVars_range {v : VarName} (hv : v ∈ domVars φ₀ ψ₀) :
    v < baseFresh φ₀ ψ₀ ∨ topFresh φ₀ ψ₀ ≤ v := by
  rcases Finset.mem_union.mp hv with hfv | hpool
  · left
    rcases Finset.mem_union.mp hfv with h₁ | h₂
    · rw [cleanLeft_fv] at h₁
      exact allVars_lt_baseFresh_left φ₀ ψ₀ v (Formula.fv_subset_allVars φ₀ h₁)
    · rw [cleanRight_fv] at h₂
      exact allVars_lt_baseFresh_right φ₀ ψ₀ v (Formula.fv_subset_allVars ψ₀ h₂)
  · exact Or.inr (Finset.mem_Ico.mp hpool).1

private lemma not_mem_domVars_of_bound {χ : Formula sig}
    (hχ : χ ∈ cleanPairSubformulas φ₀ ψ₀) {b : VarName} (hb : b ∈ χ.boundVars) :
    b ∉ domVars φ₀ ψ₀ := by
  intro hmem
  have hbound := boundVars_mem_interval φ₀ ψ₀ hχ hb
  rcases mem_domVars_range φ₀ ψ₀ hmem with hlt | hge
  · exact Nat.not_lt_of_ge hbound.1 hlt
  · exact Nat.not_lt_of_ge hge hbound.2

private lemma topFresh_mem_domVars : topFresh φ₀ ψ₀ ∈ domVars φ₀ ψ₀ := by
  refine Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨Nat.le_refl _, ?_⟩)
  rw [Nat.add_assoc]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

private lemma var_mem_domTerms {v : VarName} (hv : v ∈ domVars φ₀ ψ₀) :
    (Term.var v : Term sig) ∈ domTerms φ₀ ψ₀ :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem Term.var hv)

private lemma const_mem_domTerms (c : sig.Consts) :
    (Term.const c : Term sig) ∈ domTerms φ₀ ψ₀ :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem Term.const (Finset.mem_univ c))

private lemma fv_subset_domVars_of_mem_domTerms {t : Term sig} (ht : t ∈ domTerms φ₀ ψ₀) :
    t.fv ⊆ domVars φ₀ ψ₀ := by
  rcases Finset.mem_union.mp ht with hvar | hconst
  · rcases Finset.mem_image.mp hvar with ⟨v, hv, rfl⟩
    simpa using hv
  · rcases Finset.mem_image.mp hconst with ⟨c, _, rfl⟩
    simp

private lemma disjoint_fv_boundVars_of_mem_domTerms {t : Term sig} (ht : t ∈ domTerms φ₀ ψ₀)
    {χ : Formula sig} (hχ : χ ∈ cleanPairSubformulas φ₀ ψ₀) :
    Disjoint t.fv χ.boundVars := by
  rw [Finset.disjoint_left]
  intro v hvt hvb
  exact not_mem_domVars_of_bound φ₀ ψ₀ hχ hvb (fv_subset_domVars_of_mem_domTerms φ₀ ψ₀ ht hvt)

private lemma card_freshPool : (freshPool φ₀ ψ₀).card = 2 * maxFvCard φ₀ ψ₀ + 2 := by
  dsimp [freshPool]
  rw [Nat.card_Ico]
  omega

private lemma domTerms_card_pos : 0 < (domTerms φ₀ ψ₀).card :=
  Finset.card_pos.mpr ⟨.var (topFresh φ₀ ψ₀), var_mem_domTerms φ₀ ψ₀ (topFresh_mem_domVars φ₀ ψ₀)⟩

private lemma card_domTerms_le : (domTerms φ₀ ψ₀).card ≤ domBound φ₀ ψ₀ := by
  rw [domBound_def]
  dsimp only
  have hvars : (domVars φ₀ ψ₀).card ≤ (φ₀.fv ∪ ψ₀.fv).card + (2 * maxFvCard φ₀ ψ₀ + 2) := by
    calc
      (domVars φ₀ ψ₀).card
        ≤ ((cleanLeft φ₀ ψ₀).fv ∪ (cleanRight φ₀ ψ₀).fv).card + (freshPool φ₀ ψ₀).card :=
          Finset.card_union_le _ _
      _ = (φ₀.fv ∪ ψ₀.fv).card + (2 * maxFvCard φ₀ ψ₀ + 2) := by
          rw [cleanLeft_fv, cleanRight_fv, card_freshPool]
  have hconsts : (Finset.univ.image (Term.const : sig.Consts → Term sig)).card ≤
      Fintype.card sig.Consts := by
    simpa [Finset.card_univ] using Finset.card_image_le (s := (Finset.univ : Finset sig.Consts))
      (f := (Term.const : sig.Consts → Term sig))
  calc
    (domTerms φ₀ ψ₀).card
      ≤ ((domVars φ₀ ψ₀).image Term.var).card +
          (Finset.univ.image (Term.const : sig.Consts → Term sig)).card :=
        Finset.card_union_le _ _
    _ ≤ (domVars φ₀ ψ₀).card + Fintype.card sig.Consts :=
        Nat.add_le_add Finset.card_image_le hconsts
    _ ≤ (φ₀.fv ∪ ψ₀.fv).card + 2 * maxFvCard φ₀ ψ₀ + 2 + Fintype.card sig.Consts := by
        have hmax : maxFvCard φ₀ ψ₀ = (cleanPairSubformulas φ₀ ψ₀).sup fun χ ↦ χ.fv.card := rfl
        omega

/-- Finite set of `domTerms`-instances of a formula `χ`, formed by ranging over all functions from
`χ.fv` into `CanonDom`. -/
private def instancesOf (χ : Formula sig) : Finset (Formula sig) :=
  (Finset.univ : Finset ({ v : VarName // v ∈ χ.fv } → CanonDom φ₀ ψ₀)).image fun f ↦
    χ.substVars fun v ↦ if hv : v ∈ χ.fv then (f ⟨v, hv⟩).1 else .var v

/-- Finite closure of all `domTerms`-instances of subformulas in `cleanPairSubformulas`. -/
private def canonInstances : Finset (Formula sig) :=
  (cleanPairSubformulas φ₀ ψ₀).biUnion (instancesOf φ₀ ψ₀)

private lemma substVars_mem_instancesOf {χ : Formula sig} {σ : VarName → Term sig}
    (hσ : ∀ v ∈ χ.fv, σ v ∈ domTerms φ₀ ψ₀) :
    χ.substVars σ ∈ instancesOf φ₀ ψ₀ χ := by
  refine Finset.mem_image.mpr ⟨fun v ↦ ⟨σ v.1, hσ v.1 v.2⟩, Finset.mem_univ _, ?_⟩
  exact Formula.substVars_congr_fv fun v hv ↦ by simp [hv]

private lemma substVars_mem_canonInstances {χ : Formula sig}
    (hχ : χ ∈ cleanPairSubformulas φ₀ ψ₀) {σ : VarName → Term sig}
    (hσ : ∀ v ∈ χ.fv, σ v ∈ domTerms φ₀ ψ₀) :
    χ.substVars σ ∈ canonInstances φ₀ ψ₀ :=
  Finset.mem_biUnion.mpr ⟨χ, hχ, substVars_mem_instancesOf φ₀ ψ₀ hσ⟩

private lemma cleanLeft_mem_canonInstances : cleanLeft φ₀ ψ₀ ∈ canonInstances φ₀ ψ₀ := by
  have hmem := substVars_mem_canonInstances φ₀ ψ₀ (cleanLeft_mem_subformulas φ₀ ψ₀)
    (σ := Term.var) fun v hv ↦
      var_mem_domTerms φ₀ ψ₀ (Finset.mem_union_left _ (Finset.mem_union_left _ hv))
  rwa [Formula.substVars_var] at hmem

private lemma card_fv_le_maxFvCard_of_mem_canonInstances {α : Formula sig}
    (hα : α ∈ canonInstances φ₀ ψ₀) :
    α.fv.card ≤ maxFvCard φ₀ ψ₀ := by
  rcases Finset.mem_biUnion.mp hα with ⟨χ, hχ, hinst⟩
  rcases Finset.mem_image.mp hinst with ⟨f, _, rfl⟩
  exact (χ.card_fv_substVars_le _).trans (Finset.le_sup (f := fun θ : Formula sig ↦ θ.fv.card) hχ)

private lemma card_instancesOf_le {χ : Formula sig} (hχ : χ ∈ cleanPairSubformulas φ₀ ψ₀) :
    (instancesOf φ₀ ψ₀ χ).card ≤ domBound φ₀ ψ₀ ^ maxFvCard φ₀ ψ₀ := by
  have hfv_le : χ.fv.card ≤ maxFvCard φ₀ ψ₀ :=
    Finset.le_sup (f := fun θ : Formula sig ↦ θ.fv.card) hχ
  calc
    (instancesOf φ₀ ψ₀ χ).card
      ≤ (Finset.univ : Finset ({ v : VarName // v ∈ χ.fv } → CanonDom φ₀ ψ₀)).card :=
        Finset.card_image_le
    _ = (domTerms φ₀ ψ₀).card ^ χ.fv.card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe]
    _ ≤ (domTerms φ₀ ψ₀).card ^ maxFvCard φ₀ ψ₀ :=
        Nat.pow_le_pow_right (domTerms_card_pos φ₀ ψ₀) hfv_le
    _ ≤ domBound φ₀ ψ₀ ^ maxFvCard φ₀ ψ₀ :=
        Nat.pow_le_pow_left (card_domTerms_le φ₀ ψ₀) (maxFvCard φ₀ ψ₀)

private lemma card_canonInstances_le :
    (canonInstances φ₀ ψ₀).card ≤
      (cleanPairSubformulas φ₀ ψ₀).card * domBound φ₀ ψ₀ ^ maxFvCard φ₀ ψ₀ :=
  Finset.card_biUnion_le_card_mul _ _ _ fun _ hχ ↦ card_instancesOf_le φ₀ ψ₀ hχ

/-! ### Finite strict-prefix tree of worlds and canonical constant-domain model -/

/-- A world of the canonical countermodel is a finite list `tail` of formulas in `canonInstances`
forming a modal diamond chain starting from `cleanLeft φ₀ ψ₀` (representing the path
`cleanLeft φ₀ ψ₀ :: tail`). -/
private structure CanonWorld : Type where
  /-- Non-root suffix of the modal diamond chain. -/
  tail : List (Formula sig)
  /-- Every formula along `tail` belongs to `canonInstances`. -/
  mem_instances : ∀ α ∈ tail, α ∈ canonInstances φ₀ ψ₀
  /-- `tail` is a valid modal diamond chain from `cleanLeft φ₀ ψ₀`. -/
  isDiamChain : IsDiamChain (cleanLeft φ₀ ψ₀) tail

private lemma CanonWorld.ext {w₁ w₂ : CanonWorld φ₀ ψ₀} (h : w₁.tail = w₂.tail) : w₁ = w₂ := by
  cases w₁
  cases w₂
  cases h
  rfl

private def canonWorldToBoundedList (w : CanonWorld φ₀ ψ₀) :
    { l : List (Formula sig) //
      l ∈ formulaListsUpTo (canonInstances φ₀ ψ₀) (cleanLeft φ₀ ψ₀).modalDepth } :=
  ⟨w.tail, mem_formulaListsUpTo.mpr ⟨w.isDiamChain.length_le_modalDepth, w.mem_instances⟩⟩

private lemma canonWorldToBoundedList_injective :
    Function.Injective (canonWorldToBoundedList φ₀ ψ₀) :=
  fun _ _ h ↦ CanonWorld.ext φ₀ ψ₀ (congrArg Subtype.val h)

private noncomputable instance instFintypeCanonWorld : Fintype (CanonWorld φ₀ ψ₀) :=
  Fintype.ofInjective (canonWorldToBoundedList φ₀ ψ₀) (canonWorldToBoundedList_injective φ₀ ψ₀)

private lemma card_canonWorld_le : Fintype.card (CanonWorld φ₀ ψ₀) ≤ worldBound φ₀ ψ₀ := by
  rw [worldBound_def]
  dsimp only
  have hdepth : (cleanLeft φ₀ ψ₀).modalDepth = φ₀.modalDepth :=
    Formula.cleanBound_modalDepth (baseFresh φ₀ ψ₀) φ₀
  calc
    Fintype.card (CanonWorld φ₀ ψ₀)
      ≤ Fintype.card { l : List (Formula sig) //
          l ∈ formulaListsUpTo (canonInstances φ₀ ψ₀) (cleanLeft φ₀ ψ₀).modalDepth } :=
        Fintype.card_le_of_injective _ (canonWorldToBoundedList_injective φ₀ ψ₀)
    _ = (formulaListsUpTo (canonInstances φ₀ ψ₀) (cleanLeft φ₀ ψ₀).modalDepth).card :=
        Fintype.card_coe _
    _ ≤ ((canonInstances φ₀ ψ₀).card + 1) ^ (cleanLeft φ₀ ψ₀).modalDepth :=
        card_formulaListsUpTo_le _ _
    _ ≤ ((cleanPairSubformulas φ₀ ψ₀).card * domBound φ₀ ψ₀ ^ maxFvCard φ₀ ψ₀ + 1) ^
          φ₀.modalDepth := by
        rw [hdepth]
        exact Nat.pow_le_pow_left (Nat.add_le_add_right (card_canonInstances_le φ₀ ψ₀) 1) _

/-- Strict list-prefix accessibility relation on `CanonWorld`. -/
private def canonRel : SetRel (CanonWorld φ₀ ψ₀) (CanonWorld φ₀ ψ₀) :=
  { p | p.1.tail <+: p.2.tail ∧ p.1.tail ≠ p.2.tail }

private lemma mem_canonRel_iff {w u : CanonWorld φ₀ ψ₀} :
    (w, u) ∈ canonRel φ₀ ψ₀ ↔ ∃ l : List (Formula sig), l ≠ [] ∧ u.tail = w.tail ++ l := by
  constructor
  · rintro ⟨⟨l, hl⟩, hne⟩
    refine ⟨l, ?_, hl.symm⟩
    rintro rfl
    simp only [List.append_nil] at hl
    exact hne hl
  · rintro ⟨l, hl_ne, hu⟩
    refine ⟨⟨l, hu.symm⟩, fun heq ↦ ?_⟩
    have hlen : w.tail.length = (w.tail ++ l).length := by rw [← hu, heq]
    rw [List.length_append] at hlen
    exact hl_ne (List.eq_nil_of_length_eq_zero (by omega))

private lemma canonRel_length_lt {w u : CanonWorld φ₀ ψ₀} (h : (w, u) ∈ canonRel φ₀ ψ₀) :
    w.tail.length < u.tail.length := by
  rcases (mem_canonRel_iff φ₀ ψ₀).mp h with ⟨l, hl_ne, hu⟩
  have hl_pos : 0 < l.length := List.length_pos_iff.mpr hl_ne
  rw [hu, List.length_append]
  omega

private lemma canonRel_isTrans : (canonRel φ₀ ψ₀).IsTrans := by
  refine ⟨fun w u v hwu huv ↦ ⟨hwu.1.trans huv.1, fun heq ↦ ?_⟩⟩
  change w.tail = v.tail at heq
  have h₁ := canonRel_length_lt φ₀ ψ₀ hwu
  have h₂ := canonRel_length_lt φ₀ ψ₀ huv
  rw [heq] at h₁
  omega

private lemma canonRel_isIrrefl : (canonRel φ₀ ψ₀).IsIrrefl :=
  ⟨fun _ h ↦ h.2 rfl⟩

/-- Tip formula at world `w` in the canonical model (`cleanLeft φ₀ ψ₀` at the root, and the last
element of `w.tail` otherwise). -/
private def worldTip (w : CanonWorld φ₀ ψ₀) : Formula sig :=
  chainTip (cleanLeft φ₀ ψ₀) w.tail

private lemma worldTip_mem_canonInstances (w : CanonWorld φ₀ ψ₀) :
    worldTip φ₀ ψ₀ w ∈ canonInstances φ₀ ψ₀ :=
  chainTip_mem (cleanLeft_mem_canonInstances φ₀ ψ₀) w.mem_instances

/-- Canonical adequate, finite, constant-domain, irreflexive Kripke model for `(φ₀, ψ₀)`. -/
@[reducible]
private noncomputable def canonModel : Model sig :=
  Model.ofConstantDomain
    (CanonWorld φ₀ ψ₀)
    (canonRel φ₀ ψ₀)
    (canonRel_isTrans φ₀ ψ₀)
    (CanonDom φ₀ ψ₀)
    (fun c ↦ ⟨.const c, const_mem_domTerms φ₀ ψ₀ c⟩)
    (fun w P ↦ { tup | QRC1Proof (worldTip φ₀ ψ₀ w) (.atom P fun i ↦ (tup i).1) })

private lemma canonModel_isConstantDomain : (canonModel φ₀ ψ₀).IsConstantDomain :=
  Model.ofConstantDomain_isConstantDomain _ _ _ _ _ _

private lemma canonModel_isIrrefl : (canonModel φ₀ ψ₀).IsIrrefl := by
  rw [Model.isIrrefl_iff_toRawFrame, canonModel, Model.ofConstantDomain_toRawFrame,
    RawFrame.isIrrefl_iff]
  exact (canonRel_isIrrefl φ₀ ψ₀).irrefl

/-! ### Truth lemma and evaluation at the root world -/

/-- Underlying term substitution `VarName → Term sig` induced by a `CanonDom`-valued assignment. -/
private def assignSubst (g : VarName → CanonDom φ₀ ψ₀) (v : VarName) : Term sig := (g v).1

private lemma assignSubst_mem_domTerms (g : VarName → CanonDom φ₀ ψ₀) (v : VarName) :
    assignSubst φ₀ ψ₀ g v ∈ domTerms φ₀ ψ₀ :=
  (g v).2

private lemma assignSubst_update (g : VarName → CanonDom φ₀ ψ₀) (x : VarName)
    (d : CanonDom φ₀ ψ₀) :
    assignSubst φ₀ ψ₀ (Function.update g x d) = Function.update (assignSubst φ₀ ψ₀ g) x d.1 := by
  funext v
  by_cases hvx : v = x
  · subst hvx
    simp [assignSubst]
  · simp [assignSubst, Function.update_of_ne hvx]

private lemma val_evalTerm_canonModel (w : CanonWorld φ₀ ψ₀)
    (g : VarName → CanonDom φ₀ ψ₀) (t : Term sig) :
    ((canonModel φ₀ ψ₀).toRawModel.evalTerm (w := w) g t).1 =
      t.substVars (assignSubst φ₀ ψ₀ g) := by
  cases t with
  | var x => rfl
  | const c => rfl

private lemma canonModel_satisfies_top (w : CanonWorld φ₀ ψ₀) (g : VarName → CanonDom φ₀ ψ₀) :
    (canonModel φ₀ ψ₀).Satisfies w g .top ↔ True := Iff.rfl

private lemma canonModel_satisfies_atom (w : CanonWorld φ₀ ψ₀) (g : VarName → CanonDom φ₀ ψ₀)
    (P : sig.Preds) (ts : Fin (sig.arity P) → Term sig) :
    (canonModel φ₀ ψ₀).Satisfies w g (.atom P ts) ↔
      QRC1Proof (worldTip φ₀ ψ₀ w) (.atom P fun i ↦ (ts i).substVars (assignSubst φ₀ ψ₀ g)) := by
  change (fun i ↦ (canonModel φ₀ ψ₀).toRawModel.evalTerm (w := w) g (ts i)) ∈
      { tup | QRC1Proof (worldTip φ₀ ψ₀ w) (.atom P fun i ↦ (tup i).1) } ↔ _
  simp only [Set.mem_ofPred_eq, val_evalTerm_canonModel]

private lemma canonModel_satisfies_conj (w : CanonWorld φ₀ ψ₀) (g : VarName → CanonDom φ₀ ψ₀)
    (χ₁ χ₂ : Formula sig) :
    (canonModel φ₀ ψ₀).Satisfies w g (.conj χ₁ χ₂) ↔
      (canonModel φ₀ ψ₀).Satisfies w g χ₁ ∧ (canonModel φ₀ ψ₀).Satisfies w g χ₂ := Iff.rfl

private lemma canonModel_satisfies_diam (w : CanonWorld φ₀ ψ₀) (g : VarName → CanonDom φ₀ ψ₀)
    (β : Formula sig) :
    (canonModel φ₀ ψ₀).Satisfies w g (.diam β) ↔
      ∃ u : CanonWorld φ₀ ψ₀, (w, u) ∈ canonRel φ₀ ψ₀ ∧ (canonModel φ₀ ψ₀).Satisfies u g β :=
  Iff.rfl

private lemma canonModel_satisfies_all (w : CanonWorld φ₀ ψ₀) (g : VarName → CanonDom φ₀ ψ₀)
    (x : VarName) (β : Formula sig) :
    (canonModel φ₀ ψ₀).Satisfies w g (.all x β) ↔
      ∀ d : CanonDom φ₀ ψ₀, (canonModel φ₀ ψ₀).Satisfies w (Function.update g x d) β :=
  (canonModel φ₀ ψ₀).satisfies_all_iff_forall_update w g x β

/-- Truth lemma for `canonModel`: for every world `w`, every subformula `χ` in
`cleanPairSubformulas φ₀ ψ₀`, and every assignment `g`, `canonModel` satisfies `χ` at `(w, g)` if
and only if `worldTip w` proves `χ.substVars (assignSubst g)` in $\mathsf{QRC}_1$. -/
private lemma canonModel_truth_lemma (w : CanonWorld φ₀ ψ₀) (g : VarName → CanonDom φ₀ ψ₀)
    {χ : Formula sig} (hχ : χ ∈ cleanPairSubformulas φ₀ ψ₀) :
    (canonModel φ₀ ψ₀).Satisfies w g χ ↔
      QRC1Proof (worldTip φ₀ ψ₀ w) (χ.substVars (assignSubst φ₀ ψ₀ g)) := by
  induction χ generalizing w g with
  | top =>
    rw [canonModel_satisfies_top, Formula.substVars_top, true_iff]
    exact QRC1Proof.top_right _
  | atom P ts =>
    rw [canonModel_satisfies_atom, Formula.substVars_atom]
  | conj χ₁ χ₂ ih₁ ih₂ =>
    have hχ₁ := subformulas_closed φ₀ ψ₀ hχ (Formula.conj_left_mem_subformulas χ₁ χ₂)
    have hχ₂ := subformulas_closed φ₀ ψ₀ hχ (Formula.conj_right_mem_subformulas χ₁ χ₂)
    rw [canonModel_satisfies_conj, Formula.substVars_conj, QRC1Proof.conj_iff]
    exact and_congr (ih₁ w g hχ₁) (ih₂ w g hχ₂)
  | diam β ih =>
    have hβ := subformulas_closed φ₀ ψ₀ hχ (Formula.mem_subformulas_diam β)
    rw [canonModel_satisfies_diam, Formula.substVars_diam]
    constructor
    · rintro ⟨u, hwu, hsat_u⟩
      have hproof_u : QRC1Proof (worldTip φ₀ ψ₀ u) (β.substVars (assignSubst φ₀ ψ₀ g)) :=
        (ih u g hβ).mp hsat_u
      rcases (mem_canonRel_iff φ₀ ψ₀).mp hwu with ⟨l, hl_ne, hu_tail⟩
      have hchain_u : IsDiamChain (cleanLeft φ₀ ψ₀) (w.tail ++ l) := by
        rw [← hu_tail]
        exact u.isDiamChain
      have hsuf : IsDiamChain (worldTip φ₀ ψ₀ w) l := isDiamChain_suffix hchain_u
      have htip_u : worldTip φ₀ ψ₀ u = l.getLast hl_ne := by
        change chainTip (cleanLeft φ₀ ψ₀) u.tail = l.getLast hl_ne
        rw [hu_tail]
        exact chainTip_append_of_ne_nil (cleanLeft φ₀ ψ₀) w.tail hl_ne
      have hdiam_tip : QRC1Proof (worldTip φ₀ ψ₀ w) (.diam (worldTip φ₀ ψ₀ u)) := by
        rw [htip_u]
        exact hsuf.qrc1Proof_diam_getLast hl_ne
      exact hdiam_tip.cut (QRC1Proof.diam_mono hproof_u)
    · intro hproof
      let γ := β.substVars (assignSubst φ₀ ψ₀ g)
      have hγ_mem : γ ∈ canonInstances φ₀ ψ₀ :=
        substVars_mem_canonInstances φ₀ ψ₀ hβ fun v _ ↦ assignSubst_mem_domTerms φ₀ ψ₀ g v
      let u : CanonWorld φ₀ ψ₀ :=
        { tail := w.tail ++ [γ]
          mem_instances := fun α hα ↦ by
            rcases List.mem_append.mp hα with hw | hsingle
            · exact w.mem_instances α hw
            · rcases List.mem_singleton.mp hsingle with rfl
              exact hγ_mem
          isDiamChain := isDiamChain_snoc_tip w.isDiamChain hproof }
      have hwu : (w, u) ∈ canonRel φ₀ ψ₀ :=
        (mem_canonRel_iff φ₀ ψ₀).mpr ⟨[γ], List.cons_ne_nil γ [], rfl⟩
      have htip_u : worldTip φ₀ ψ₀ u = γ :=
        chainTip_snoc (cleanLeft φ₀ ψ₀) w.tail γ
      refine ⟨u, hwu, ?_⟩
      rw [ih u g hβ, htip_u]
      exact QRC1Proof.refl γ
  | all x β ih =>
    have hβ := subformulas_closed φ₀ ψ₀ hχ (Formula.mem_subformulas_all x β)
    have hx_bound : x ∈ (Formula.all x β).boundVars := by
      rw [Formula.boundVars_all]
      exact Finset.mem_insert_self x β.boundVars
    have hx_not_domVars : x ∉ domVars φ₀ ψ₀ :=
      not_mem_domVars_of_bound φ₀ ψ₀ hχ hx_bound
    let σ_g := assignSubst φ₀ ψ₀ g
    let β₀ := β.substVars (Function.update σ_g x (.var x))
    have hsub_update : ∀ d : CanonDom φ₀ ψ₀,
        β₀.sub (.var x) d.1 = β.substVars (assignSubst φ₀ ψ₀ (Function.update g x d)) := by
      intro d
      rw [assignSubst_update φ₀ ψ₀ g x d]
      refine Formula.sub_substVars_update_var d.1 fun v _ _ hx_fv ↦ hx_not_domVars ?_
      exact fv_subset_domVars_of_mem_domTerms φ₀ ψ₀ (assignSubst_mem_domTerms φ₀ ψ₀ g v) hx_fv
    have hfree_dom : ∀ d : CanonDom φ₀ ψ₀, β₀.FreeFor x d.1 := by
      intro d
      refine Formula.freeFor_of_disjoint_fv_boundVars ?_ x
      rw [Formula.boundVars_substVars]
      exact disjoint_fv_boundVars_of_mem_domTerms φ₀ ψ₀ d.2 hβ
    rw [canonModel_satisfies_all, Formula.substVars_all]
    change (∀ d : CanonDom φ₀ ψ₀, (canonModel φ₀ ψ₀).Satisfies w (Function.update g x d) β) ↔
      QRC1Proof (worldTip φ₀ ψ₀ w) (.all x β₀)
    constructor
    · intro hall
      let badVars : Finset VarName := (worldTip φ₀ ψ₀ w).fv ∪ β₀.fv
      have htip_card : (worldTip φ₀ ψ₀ w).fv.card ≤ maxFvCard φ₀ ψ₀ :=
        card_fv_le_maxFvCard_of_mem_canonInstances φ₀ ψ₀ (worldTip_mem_canonInstances φ₀ ψ₀ w)
      have hβ₀_card : β₀.fv.card ≤ maxFvCard φ₀ ψ₀ :=
        (β.card_fv_substVars_le _).trans
          (Finset.le_sup (f := fun θ : Formula sig ↦ θ.fv.card) hβ)
      have hbad_lt : badVars.card < (freshPool φ₀ ψ₀).card := by
        have hbad_le : badVars.card ≤ (worldTip φ₀ ψ₀ w).fv.card + β₀.fv.card :=
          Finset.card_union_le _ _
        rw [card_freshPool]
        omega
      have hexists_z : ∃ z ∈ freshPool φ₀ ψ₀, z ∉ badVars := by
        by_contra hno
        push Not at hno
        exact Nat.not_le_of_lt hbad_lt (Finset.card_le_card hno)
      rcases hexists_z with ⟨z, hz_pool, hz_not_bad⟩
      have hz_ge : topFresh φ₀ ψ₀ ≤ z := (Finset.mem_Ico.mp hz_pool).1
      have hz_dom : (Term.var z : Term sig) ∈ domTerms φ₀ ψ₀ :=
        var_mem_domTerms φ₀ ψ₀ (Finset.mem_union_right _ hz_pool)
      let d_z : CanonDom φ₀ ψ₀ := ⟨.var z, hz_dom⟩
      have hz_not_tip : z ∉ (worldTip φ₀ ψ₀ w).fv :=
        fun hmem ↦ hz_not_bad (Finset.mem_union_left _ hmem)
      have hz_not_β₀_fv : z ∉ β₀.fv :=
        fun hmem ↦ hz_not_bad (Finset.mem_union_right _ hmem)
      have hz_not_β₀_bv : z ∉ β₀.boundVars := by
        rw [Formula.boundVars_substVars]
        intro hmem
        exact Nat.not_le_of_lt (boundVars_mem_interval φ₀ ψ₀ hβ hmem).2 hz_ge
      have hz_not_β₀_all : z ∉ β₀.allVars := by
        rw [Formula.allVars_def, Finset.mem_union]
        rintro (hfv | hbv)
        · exact hz_not_β₀_fv hfv
        · exact hz_not_β₀_bv hbv
      have hproof_z : QRC1Proof (worldTip φ₀ ψ₀ w) (β₀.sub (.var x) (.var z)) := by
        have hstep := (ih w (Function.update g x d_z) hβ).mp (hall d_z)
        rwa [← hsub_update d_z] at hstep
      exact QRC1Proof.var_all_intro_right hz_not_tip hz_not_β₀_all hproof_z
    · intro hproof d
      have hinst : QRC1Proof (worldTip φ₀ ψ₀ w)
          (β.substVars (assignSubst φ₀ ψ₀ (Function.update g x d))) := by
        rw [← hsub_update d]
        exact hproof.cut (QRC1Proof.all_sub (hfree_dom d))
      exact (ih w (Function.update g x d) hβ).mpr hinst

/-- Root world `[]` of `canonModel`, representing the singleton chain `[cleanLeft φ₀ ψ₀]`. -/
private def rootWorld : CanonWorld φ₀ ψ₀ where
  tail := []
  mem_instances := fun _ h ↦ by cases h
  isDiamChain := IsDiamChain.nil (cleanLeft φ₀ ψ₀)

private lemma worldTip_rootWorld : worldTip φ₀ ψ₀ (rootWorld φ₀ ψ₀) = cleanLeft φ₀ ψ₀ :=
  chainTip_nil (cleanLeft φ₀ ψ₀)

/-- Default individual in `CanonDom`, given by `.var (topFresh φ₀ ψ₀)`. -/
private def defaultDomElem : CanonDom φ₀ ψ₀ :=
  ⟨.var (topFresh φ₀ ψ₀), var_mem_domTerms φ₀ ψ₀ (topFresh_mem_domVars φ₀ ψ₀)⟩

/-- Canonical root variable assignment mapping each variable in `domVars` to itself and all other
variables to `defaultDomElem`. -/
private def rootAssignment (v : VarName) : CanonDom φ₀ ψ₀ :=
  if hv : v ∈ domVars φ₀ ψ₀ then ⟨.var v, var_mem_domTerms φ₀ ψ₀ hv⟩ else defaultDomElem φ₀ ψ₀

private lemma cleanLeft_substVars_rootAssignment :
    (cleanLeft φ₀ ψ₀).substVars (assignSubst φ₀ ψ₀ (rootAssignment φ₀ ψ₀)) =
      cleanLeft φ₀ ψ₀ := by
  have hcongr : (cleanLeft φ₀ ψ₀).substVars (assignSubst φ₀ ψ₀ (rootAssignment φ₀ ψ₀)) =
      (cleanLeft φ₀ ψ₀).substVars Term.var := by
    refine Formula.substVars_congr_fv fun v hv ↦ ?_
    have hv_dom : v ∈ domVars φ₀ ψ₀ :=
      Finset.mem_union_left _ (Finset.mem_union_left _ hv)
    simp [assignSubst, rootAssignment, hv_dom]
  rw [hcongr, Formula.substVars_var]

private lemma cleanRight_substVars_rootAssignment :
    (cleanRight φ₀ ψ₀).substVars (assignSubst φ₀ ψ₀ (rootAssignment φ₀ ψ₀)) =
      cleanRight φ₀ ψ₀ := by
  have hcongr : (cleanRight φ₀ ψ₀).substVars (assignSubst φ₀ ψ₀ (rootAssignment φ₀ ψ₀)) =
      (cleanRight φ₀ ψ₀).substVars Term.var := by
    refine Formula.substVars_congr_fv fun v hv ↦ ?_
    have hv_dom : v ∈ domVars φ₀ ψ₀ :=
      Finset.mem_union_left _ (Finset.mem_union_right _ hv)
    simp [assignSubst, rootAssignment, hv_dom]
  rw [hcongr, Formula.substVars_var]

private lemma canonModel_satisfies_left :
    (canonModel φ₀ ψ₀).Satisfies (rootWorld φ₀ ψ₀) (rootAssignment φ₀ ψ₀) φ₀ := by
  rw [← (canonModel φ₀ ψ₀).satisfies_cleanBound_iff (rootWorld φ₀ ψ₀) (rootAssignment φ₀ ψ₀)
    (allVars_lt_baseFresh_left φ₀ ψ₀)]
  change (canonModel φ₀ ψ₀).Satisfies (rootWorld φ₀ ψ₀) (rootAssignment φ₀ ψ₀) (cleanLeft φ₀ ψ₀)
  rw [canonModel_truth_lemma φ₀ ψ₀ (rootWorld φ₀ ψ₀) (rootAssignment φ₀ ψ₀)
      (cleanLeft_mem_subformulas φ₀ ψ₀),
    worldTip_rootWorld, cleanLeft_substVars_rootAssignment]
  exact QRC1Proof.refl _

private lemma canonModel_satisfies_right_iff :
    (canonModel φ₀ ψ₀).Satisfies (rootWorld φ₀ ψ₀) (rootAssignment φ₀ ψ₀) ψ₀ ↔
      QRC1Proof φ₀ ψ₀ := by
  rw [← (canonModel φ₀ ψ₀).satisfies_cleanBound_iff (rootWorld φ₀ ψ₀) (rootAssignment φ₀ ψ₀)
    (allVars_lt_midFresh_right φ₀ ψ₀)]
  change (canonModel φ₀ ψ₀).Satisfies (rootWorld φ₀ ψ₀) (rootAssignment φ₀ ψ₀) (cleanRight φ₀ ψ₀) ↔
    QRC1Proof φ₀ ψ₀
  rw [canonModel_truth_lemma φ₀ ψ₀ (rootWorld φ₀ ψ₀) (rootAssignment φ₀ ψ₀)
      (cleanRight_mem_subformulas φ₀ ψ₀),
    worldTip_rootWorld, cleanRight_substVars_rootAssignment]
  exact (QRC1Equiv.qrc1Proof_congr
    (Formula.qrc1Equiv_cleanBound (allVars_lt_baseFresh_left φ₀ ψ₀))
    (Formula.qrc1Equiv_cleanBound (allVars_lt_midFresh_right φ₀ ψ₀))).symm

private lemma canonModel_isRoot :
    (canonModel φ₀ ψ₀).toRawFrame.IsRoot (rootWorld φ₀ ψ₀) := by
  refine ((canonModel φ₀ ψ₀).toRawFrame.isRoot_iff (rootWorld φ₀ ψ₀)).mpr fun u ↦ ?_
  cases hu : u.tail with
  | nil =>
    exact Or.inl (CanonWorld.ext φ₀ ψ₀ hu)
  | cons α rest =>
    exact Or.inr ((mem_canonRel_iff φ₀ ψ₀).mpr ⟨α :: rest, List.cons_ne_nil α rest, hu⟩)

end CanonicalModel

/-! ### Main completeness theorems and benchmarks -/

/-- Strengthened bounded countermodel theorem for $\mathsf{QRC}_1$ recording that the canonical
finite constant-domain irreflexive countermodel is also rooted at the refuting world `w`
(`M.toRawFrame.IsRoot w`). -/
theorem QRC1Proof.exists_rooted_bounded_countermodel {sig : Signature} {φ ψ : Formula sig}
    (h : ¬ QRC1Proof φ ψ) :
    ∃ (M : Model sig) (w : M.World) (g : M.Assignment w),
      M.IsConstantDomain ∧ M.IsIrrefl ∧ M.toRawFrame.IsRoot w ∧
        Fintype.card M.World ≤ worldBound φ ψ ∧
        Fintype.card (M.Dom w) ≤ domBound φ ψ ∧
        M.Satisfies w g φ ∧ ¬ M.Satisfies w g ψ := by
  refine ⟨canonModel φ ψ, rootWorld φ ψ, rootAssignment φ ψ,
    canonModel_isConstantDomain φ ψ, canonModel_isIrrefl φ ψ, canonModel_isRoot φ ψ,
    card_canonWorld_le φ ψ, ?_,
    canonModel_satisfies_left φ ψ,
    fun hsat ↦ h ((canonModel_satisfies_right_iff φ ψ).mp hsat)⟩
  change Fintype.card (CanonDom φ ψ) ≤ domBound φ ψ
  rw [Fintype.card_coe]
  exact card_domTerms_le φ ψ

/-- Bounded finite constant-domain countermodel theorem for $\mathsf{QRC}_1$: if
`¬ QRC1Proof φ ψ`, there exist an adequate finite Kripke model `M : Model sig`, a world
`w : M.World`, and a `w`-assignment `g : M.Assignment w` such that `M` has constant domain and
irreflexive accessibility, `Fintype.card M.World ≤ worldBound φ ψ`,
`Fintype.card (M.Dom w) ≤ domBound φ ψ`, `M` satisfies `φ` at `(w, g)`, and `M` refutes `ψ` at
`(w, g)`. -/
theorem QRC1Proof.exists_bounded_countermodel {sig : Signature} {φ ψ : Formula sig}
    (h : ¬ QRC1Proof φ ψ) :
    ∃ (M : Model sig) (w : M.World) (g : M.Assignment w),
      M.IsConstantDomain ∧ M.IsIrrefl ∧
        Fintype.card M.World ≤ worldBound φ ψ ∧
        Fintype.card (M.Dom w) ≤ domBound φ ψ ∧
        M.Satisfies w g φ ∧ ¬ M.Satisfies w g ψ := by
  rcases exists_rooted_bounded_countermodel h with
    ⟨M, w, g, hcd, hirr, _, hwB, hdB, hφ, hψ⟩
  exact ⟨M, w, g, hcd, hirr, hwB, hdB, hφ, hψ⟩

/-- Completeness of $\mathsf{QRC}_1$ with respect to adequate, finite, constant-domain, irreflexive
Kripke models: if `¬ QRC1Proof φ ψ`, there exist an adequate finite model `M : Model sig` that has
constant domain (`M.IsConstantDomain`) and irreflexive accessibility (`M.IsIrrefl`), a world
`w : M.World`, and a `w`-assignment `g : M.Assignment w` satisfying `φ` while refuting `ψ`. -/
theorem QRC1Proof.completeness_constant_domain {sig : Signature} {φ ψ : Formula sig}
    (h : ¬ QRC1Proof φ ψ) :
    ∃ (M : Model sig) (w : M.World) (g : M.Assignment w),
      M.IsConstantDomain ∧ M.IsIrrefl ∧ M.Satisfies w g φ ∧ ¬ M.Satisfies w g ψ := by
  rcases exists_bounded_countermodel h with ⟨M, w, g, hcd, hirr, _, _, hφ, hψ⟩
  exact ⟨M, w, g, hcd, hirr, hφ, hψ⟩

/-- Contrapositive completeness of $\mathsf{QRC}_1$: if `ψ` holds at `(w, g)` whenever `φ` holds at
`(w, g)` across all adequate, finite, constant-domain, irreflexive Kripke models, then
`QRC1Proof φ ψ` is derivable. -/
theorem QRC1Proof.of_constant_domain_irrefl_valid {sig : Signature} {φ ψ : Formula sig}
    (h : ∀ (M : Model sig) (w : M.World) (g : M.Assignment w),
      M.IsConstantDomain → M.IsIrrefl → M.Satisfies w g φ → M.Satisfies w g ψ) :
    QRC1Proof φ ψ := by
  by_contra hnot
  rcases completeness_constant_domain hnot with ⟨M, w, g, hcd, hirr, hφ, hψ⟩
  exact hψ (h M w g hcd hirr hφ)

/-- Bounded contrapositive completeness of $\mathsf{QRC}_1$: derivability `QRC1Proof φ ψ` follows
once semantic consequence holds across all adequate, finite, constant-domain, irreflexive Kripke
models of world size at most `worldBound φ ψ` and domain size at most `domBound φ ψ`. -/
theorem QRC1Proof.of_bounded_constant_domain_irrefl_valid {sig : Signature} {φ ψ : Formula sig}
    (h : ∀ (M : Model sig) (w : M.World) (g : M.Assignment w),
      M.IsConstantDomain → M.IsIrrefl →
        Fintype.card M.World ≤ worldBound φ ψ →
        Fintype.card (M.Dom w) ≤ domBound φ ψ →
        M.Satisfies w g φ → M.Satisfies w g ψ) :
    QRC1Proof φ ψ := by
  by_contra hnot
  rcases exists_bounded_countermodel hnot with ⟨M, w, g, hcd, hirr, hwB, hdB, hφ, hψ⟩
  exact hψ (h M w g hcd hirr hwB hdB hφ)

/-- Concrete benchmark on `binaryPredSig`: for any modal-depth-`0` atomic formula $S(x, y)$,
`worldBound` equals `1`, and `exists_bounded_countermodel` produces a single-world constant-domain
irreflexive countermodel refuting $S(x, y) \leadsto \Diamond S(x, y)$. -/
theorem binaryPred_atom_not_diam_singleworld_countermodel (x y : VarName) :
    ∃ (M : Model binaryPredSig) (w : M.World) (g : M.Assignment w),
      M.IsConstantDomain ∧ M.IsIrrefl ∧ Fintype.card M.World = 1 ∧
        M.Satisfies w g (.atom () ![.var x, .var y]) ∧
        ¬ M.Satisfies w g (.diam (.atom () ![.var x, .var y])) := by
  let φ : Formula binaryPredSig := .atom () ![.var x, .var y]
  rcases QRC1Proof.exists_bounded_countermodel (binaryPred_atom_not_diam x y) with
    ⟨M, w, g, hcd, hirr, hw_le, _, hφ, hψ⟩
  change Fintype.card M.World ≤ worldBound φ (.diam φ) at hw_le
  have hw_bound : worldBound φ (.diam φ) = 1 := by
    rw [worldBound_def]
    simp [φ]
  rw [hw_bound] at hw_le
  have hw_pos : 0 < Fintype.card M.World := Fintype.card_pos_iff.mpr ⟨w⟩
  refine ⟨M, w, g, hcd, hirr, ?_, hφ, hψ⟩
  omega

/-- Concrete multi-world benchmark on `binaryPredSig`: applying `completeness_constant_domain` to
the unprovable modal sequent $\Diamond S(x, x) \not\leadsto \Diamond \Diamond S(x, x)$ yields an
adequate, constant-domain, irreflexive Kripke model with at least two distinct worlds. -/
theorem binaryPred_diam_irrefl_multiworld_countermodel (x : VarName) :
    ∃ (M : Model binaryPredSig) (w u : M.World) (g : M.Assignment w),
      w ≠ u ∧ (w, u) ∈ M.rel ∧ M.IsConstantDomain ∧ M.IsIrrefl ∧
        M.Satisfies w g (.diam (.atom () ![.var x, .var x])) ∧
        ¬ M.Satisfies w g (.diam (.diam (.atom () ![.var x, .var x]))) := by
  let φ : Formula binaryPredSig := .diam (.atom () ![.var x, .var x])
  rcases QRC1Proof.completeness_constant_domain (QRC1Proof.diam_irreflexive φ) with
    ⟨M, w, g, hcd, hirr, hφ, hψ⟩
  rcases (RawModel.satisfies_diam M.toRawModel w g (.atom () ![.var x, .var x])).mp hφ with
    ⟨u, hwu, _⟩
  have hne : w ≠ u := fun heq ↦ by
    subst heq
    exact M.isIrrefl_iff.mp hirr w hwu
  exact ⟨M, w, u, g, hne, hwu, hcd, hirr, hφ, hψ⟩

end Papers.arxiv_2206_03358
