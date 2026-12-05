module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukihiro Oda, Daisuke Kimura, "A study for
   recovering the cut-elimination property in cyclic proof systems by restricting the arity of
   inductive predicates", arXiv:2203.05791 (v2), https://arxiv.org/abs/2203.05791. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05791.CLKIDBridge
public import Papers.arxiv_2203_05791.CycleNormalization
public import Papers.arxiv_2203_05791.CyclicProofExample
public import Papers.arxiv_2203_05791.UnfinishedPath

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Main Theorem and Corollaries: Cut-Elimination Failure in `Cℬ^ω` and `CLKID`

This file formalizes Theorem 17 (`thm:main`), Corollary 30 (`cor:main`), and Corollary 31
(`cor:cut-elimination-and-arity`) of Oda & Kimura (`arXiv:2203.05791v2`, §4 / §4.3):
1. `TeF(s) ⊢ FsT(e)` is provable in `Cℬ^ω`, but not cut-free provable in `Cℬ^ω`.
2. `TeF(s) ⊢ FsT(e)` is provable in `CLKID`, but not cut-free provable in `CLKID`.
3. Cut-elimination fails in `CLKID` even when all predicates in the signature are restricted to
   unary predicates.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2203.05791».not_cutFree_provable_tef_s_fst_e`: Theorem `thm:main` item 2.
- `Papers.«arxiv-2203.05791».thm_main`: Theorem `thm:main` (items 1 and 2).
- `Papers.«arxiv-2203.05791».not_cutFree_provable_clkid_tef_s_fst_e`: Corollary `cor:main` item 2.
- `Papers.«arxiv-2203.05791».cor_main`: Corollary `cor:main` (items 1 and 2).
- `Papers.«arxiv-2203.05791».cor_cut_elimination_and_arity`:
  Corollary `cor:cut-elimination-and-arity`.

## Source correspondence

- `unary_counter_example.tex` (`sec:main`, `thm:main`, `cor:main`,
  `cor:cut-elimination-and-arity`), `fig_idea.tex`,
  `arXiv:2203.05791v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_05791

/-! ### Prefix, Rightmost Bud, and Periodic Unfolding Path Helpers -/

private theorem root_mem_dom {S : InductiveSignature} {Φ : IndDefSet S} (D : DerivationTree S Φ) :
    [] ∈ D.dom :=
  D.mem_dom.mpr D.root_mem

private theorem take_mem_dom_of_mem_dom {S : InductiveSignature} {Φ : IndDefSet S}
    {D : DerivationTree S Φ} {μ : Node} (hμ : μ ∈ D.dom) (k : ℕ) :
    μ.take k ∈ D.dom := by
  rw [D.mem_dom] at hμ ⊢
  rw [← List.take_append_drop k μ] at hμ
  exact D.prefix_closed (μ.take k) (μ.drop k) hμ

private theorem take_mem_inner_of_lt_length {S : InductiveSignature} {Φ : IndDefSet S}
    {D : DerivationTree S Φ} {μ : Node} (hμ : μ ∈ D.dom) {k : ℕ} (hk : k < μ.length) :
    μ.take k ∈ D.innerNodes := by
  rw [D.innerNodes_eq_dom_diff_buds]
  refine ⟨take_mem_dom_of_mem_dom hμ k, fun hbud ↦ ?_⟩
  have hne : μ.drop k ≠ [] := by
    intro hnil
    have hlen : (μ.drop k).length = 0 := by rw [hnil, List.length_nil]
    rw [List.length_drop] at hlen
    omega
  have hdom' : μ.take k ++ μ.drop k ∈ D.dom := by
    rw [List.take_append_drop]; exact hμ
  exact D.bud_not_strict_prefix_dom hbud hne hdom'

private theorem take_succ_eq_append {μ : Node} {k : ℕ} (hk : k < μ.length) :
    μ.take (k + 1) = μ.take k ++ [μ[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]

private theorem isSwitchingPoint_iff_of_tree_eq
    {D₁ D₂ : DerivationTree counterexSig counterexIndDefs} {σ₁ σ₂ : Node}
    (ht : D₁.tree σ₁ = D₂.tree σ₂) :
    IsSwitchingPoint D₁ σ₁ ↔ IsSwitchingPoint D₂ σ₂ := by
  rw [isSwitchingPoint_def, isSwitchingPoint_def]
  constructor <;> rintro ⟨seq, args, fresh, h, hidx⟩
  · exact ⟨seq, args, fresh, ht ▸ h, hidx⟩
  · exact ⟨seq, args, fresh, ht.symm ▸ h, hidx⟩

private theorem isLeftCaseTeFStep_iff_of_tree_eq
    {D₁ D₂ : DerivationTree counterexSig counterexIndDefs} {σ₁ σ₂ : Node} {c : ℕ}
    (ht : D₁.tree σ₁ = D₂.tree σ₂) :
    IsLeftCaseTeFStep D₁ σ₁ (σ₁ ++ [c]) ↔ IsLeftCaseTeFStep D₂ σ₂ (σ₂ ++ [c]) := by
  rw [isLeftCaseTeFStep_def, isLeftCaseTeFStep_def]
  constructor <;> rintro ⟨seq, args, fresh, h, hstep⟩
  · have hc : c = 0 := List.append_inj_right' hstep rfl |> List.cons.inj |>.1
    exact ⟨seq, args, fresh, ht ▸ h, by rw [hc]⟩
  · have hc : c = 0 := List.append_inj_right' hstep rfl |> List.cons.inj |>.1
    exact ⟨seq, args, fresh, ht.symm ▸ h, by rw [hc]⟩

private theorem isRightCaseTeFStep_iff_of_tree_eq
    {D₁ D₂ : DerivationTree counterexSig counterexIndDefs} {σ₁ σ₂ : Node} {c : ℕ}
    (ht : D₁.tree σ₁ = D₂.tree σ₂) :
    IsRightCaseTeFStep D₁ σ₁ (σ₁ ++ [c]) ↔ IsRightCaseTeFStep D₂ σ₂ (σ₂ ++ [c]) := by
  rw [isRightCaseTeFStep_def, isRightCaseTeFStep_def]
  constructor <;> rintro ⟨seq, args, fresh, h, hstep⟩
  · have hc : c = 1 := List.append_inj_right' hstep rfl |> List.cons.inj |>.1
    exact ⟨seq, args, fresh, ht ▸ h, by rw [hc]⟩
  · have hc : c = 1 := List.append_inj_right' hstep rfl |> List.cons.inj |>.1
    exact ⟨seq, args, fresh, ht.symm ▸ h, by rw [hc]⟩

private theorem not_isLeftCaseTeFStep_of_rightmost
    {D : DerivationTree counterexSig counterexIndDefs} {σ σ' : Node}
    (hr : IsRightmostStep D σ σ') : ¬IsLeftCaseTeFStep D σ σ' := by
  rw [isRightmostStep_def, isRightCaseTeFStep_def] at hr
  rw [isLeftCaseTeFStep_def]
  rintro ⟨_, args₁, fresh₁, ht₁, hs₁⟩
  rcases hr with ⟨_, _, _, _, hs₂⟩ | ⟨_, r₂, ht₂, hr₂, _⟩
  · have h := List.append_inj_right' (hs₁.symm.trans hs₂) rfl |> List.cons.inj |>.1
    omega
  · have hrule : RuleApp.caseRule (n := 1) CounterexIndPred.tef args₁ fresh₁ = r₂ :=
      NodeRule.rule.inj (Prod.mk.inj (Option.some.inj (ht₁.symm.trans ht₂))).2
    rcases hr₂ with rfl | ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp at hrule

private theorem isRightCaseTeFStep_of_switching_and_rightmost
    {D : DerivationTree counterexSig counterexIndDefs} {σ σ' : Node}
    (hsw : IsSwitchingPoint D σ) (hr : IsRightmostStep D σ σ') :
    IsRightCaseTeFStep D σ σ' := by
  rw [isRightmostStep_def] at hr
  rcases hr with hright | ⟨_, r₂, ht₂, hr₂, _⟩
  · exact hright
  · rw [isSwitchingPoint_def] at hsw
    rcases hsw with ⟨_, args₁, fresh₁, ht₁, _⟩
    have hrule : RuleApp.caseRule (n := 1) CounterexIndPred.tef args₁ fresh₁ = r₂ :=
      NodeRule.rule.inj (Prod.mk.inj (Option.some.inj (ht₁.symm.trans ht₂))).2
    rcases hr₂ with rfl | ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp at hrule

private theorem not_left_and_right_caseTeF
    {D : DerivationTree counterexSig counterexIndDefs} {σ σ' : Node}
    (hl : IsLeftCaseTeFStep D σ σ') (hr : IsRightCaseTeFStep D σ σ') : False := by
  rw [isLeftCaseTeFStep_def] at hl
  rw [isRightCaseTeFStep_def] at hr
  rcases hl with ⟨_, _, _, _, hs₁⟩
  rcases hr with ⟨_, _, _, _, hs₂⟩
  have h := List.append_inj_right' (hs₁.symm.trans hs₂) rfl |> List.cons.inj |>.1
  omega

/-- Starting from any root-like node `α ∈ P.D.dom` of a cut-free `Cℬ^ω` pre-proof `P` with root
`TeF(s) ⊢ FsT(e)`, following rightmost steps in `P.D` reaches a bud `μ ∈ P.D.buds` extending `α`
such that every step between `α` and `μ` is a rightmost step. (If `α` is already a bud, `μ = α`.) -/
private theorem exists_bud_rightmost_from
    (P : CBaseOmPreProof counterexSig counterexIndDefs)
    (hcf : P.D.IsCutFree) (hroot : P.D.rootSeq = rootSequent)
    {α : Node} (hα : α ∈ P.D.dom) (hrl : IsRootLike (P.D.seqOf hα)) :
    ∃ (μ : Node), μ ∈ P.D.buds ∧ α <+: μ ∧
      ∀ k, α.length ≤ k → k < μ.length →
        IsRightmostStep P.D (μ.take k) (μ.take (k + 1)) := by
  have hlen_bdd : ∃ B : ℕ, ∀ u ∈ P.D.dom, u.length ≤ B := by
    rcases (P.dom_finite.image List.length).bddAbove with ⟨B, hB⟩
    exact ⟨B, fun u hu ↦ hB ⟨u, hu, rfl⟩⟩
  rcases hlen_bdd with ⟨B, hB⟩
  have aux : ∀ d : ℕ, ∀ u : Node, (hu : u ∈ P.D.dom) → IsRootLike (P.D.seqOf hu) →
      B - u.length ≤ d →
      ∃ μ : Node, μ ∈ P.D.buds ∧ u <+: μ ∧
        ∀ k, u.length ≤ k → k < μ.length →
          IsRightmostStep P.D (μ.take k) (μ.take (k + 1)) := by
    intro d
    induction d with
    | zero =>
      intro u hu hurl hd
      by_cases hbud : u ∈ P.D.buds
      · exact ⟨u, hbud, List.prefix_refl u, fun k hk₁ hk₂ ↦ by omega⟩
      · have hinner : u ∈ P.D.innerNodes := by
          rw [P.D.innerNodes_eq_dom_diff_buds]; exact ⟨hu, hbud⟩
        rcases (rightmostStep_exists hcf hroot hinner hurl).exists with
          ⟨c, hdom', _, _, _⟩
        have h1 := hB (u ++ [c]) hdom'
        simp only [List.length_append, List.length_singleton] at h1
        omega
    | succ d ih =>
      intro u hu hurl hd
      by_cases hbud : u ∈ P.D.buds
      · exact ⟨u, hbud, List.prefix_refl u, fun k hk₁ hk₂ ↦ by omega⟩
      · have hinner : u ∈ P.D.innerNodes := by
          rw [P.D.innerNodes_eq_dom_diff_buds]; exact ⟨hu, hbud⟩
        rcases (rightmostStep_exists hcf hroot hinner hurl).exists with
          ⟨c, hdom', hrm, _, hrl'⟩
        have hd' : B - (u ++ [c]).length ≤ d := by
          have h1 := hB u hu
          simp only [List.length_append, List.length_singleton]
          omega
        rcases ih (u ++ [c]) hdom' hrl' hd' with ⟨μ, hμbud, hpre', hsteps'⟩
        refine ⟨μ, hμbud, (List.prefix_append u [c]).trans hpre', ?_⟩
        intro k hk₁ hk₂
        rcases hpre' with ⟨suf, rfl⟩
        by_cases hk_eq : k = u.length
        · subst hk_eq
          have htake1 : (u ++ [c] ++ suf).take u.length = u := by
            rw [List.append_assoc, List.take_left]
          have htake2 : (u ++ [c] ++ suf).take (u.length + 1) = u ++ [c] := by
            have hlen_uc : (u ++ [c]).length = u.length + 1 := by simp
            rw [← hlen_uc, List.take_left]
          rw [htake1, htake2]
          exact hrm
        · have hk_ge : (u ++ [c]).length ≤ k := by
            simp only [List.length_append, List.length_singleton]; omega
          exact hsteps' k hk_ge hk₂
  exact aux (B - α.length) α hα hrl (le_refl _)

/-- Given a bud `μ ∈ P.D.buds` in a cycle-normal `Cℬ^ω` pre-proof `P`, construct the periodic
infinite path `π = π₁ π₂^ω` in `P.treeUnfolding` (following `[] → ... → μ`, then repeating the
cycle `companion(μ) → ... → μ`) together with its projection `proj : ℕ → ℕ` into `{0, ..., |μ|-1}`.
-/
private theorem periodic_path_of_bud
    (P : CBaseOmPreProof counterexSig counterexIndDefs)
    (hcn : P.IsCycleNormal) {μ : Node} (hμ : μ ∈ P.D.buds) :
    ∃ (π : InfPath P.treeUnfolding) (proj : ℕ → ℕ) (hproj : ∀ i, proj i < μ.length),
      π.nodes 0 = [] ∧
      (∀ i, P.treeUnfolding.tree (π.nodes i) = P.D.tree (μ.take (proj i))) ∧
      (∀ i, π.nodes (i + 1) = π.nodes i ++ [μ[proj i]'(hproj i)]) := by
  let ν : Node := P.companion μ hμ
  have hpre : ν <+: μ := (P.isCycleNormal_def.mp hcn) μ hμ
  rcases hpre with ⟨w, hw⟩
  have hν_lt : ν.length < μ.length := P.companion_length_lt_of_isCycleNormal hcn hμ
  have hw_len : w.length = μ.length - ν.length := by
    have := congr_arg List.length hw
    simp only [List.length_append] at this
    omega
  have hw_pos : 0 < w.length := by omega
  let proj : ℕ → ℕ := fun i ↦
    if i < μ.length then i else ν.length + (i - μ.length) % w.length
  have hproj_lt : ∀ i, proj i < μ.length := by
    intro i
    dsimp only [proj]
    split_ifs with h
    · exact h
    · have hmod := Nat.mod_lt (i - μ.length) hw_pos
      omega
  let nodes : ℕ → Node := fun i ↦
    if i < μ.length then μ.take i
    else μ ++ (List.replicate ((i - μ.length) / w.length) w).flatten ++
      w.take ((i - μ.length) % w.length)
  have hunfold_rep : ∀ (q : ℕ) (r : ℕ), r < w.length →
      P.unfoldNode (μ ++ (List.replicate q w).flatten ++ w.take r) =
        some (μ.take (ν.length + r)) := by
    intro q
    induction q with
    | zero =>
      intro r hr
      simp only [List.replicate_zero, List.flatten_nil, List.append_nil]
      rw [P.unfoldNode_bud_append hμ]
      have hEq : ν ++ w.take r = μ.take (ν.length + r) := by
        rw [← hw, List.take_append, List.take_of_length_le (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left]
      rw [hEq]
      have hinner : μ.take (ν.length + r) ∈ P.D.innerNodes :=
        take_mem_inner_of_lt_length (P.D.buds_subset_dom hμ) (by omega)
      exact P.unfoldNode_eq_self_of_inner hinner
    | succ q ih =>
      intro r hr
      have hflat : (List.replicate (q + 1) w).flatten = w ++ (List.replicate q w).flatten := by
        rw [List.replicate_succ, List.flatten_cons]
      rw [hflat, List.append_assoc, List.append_assoc, P.unfoldNode_bud_append hμ,
        ← List.append_assoc ν w, hw, ← List.append_assoc]
      exact ih r hr
  have hunfold_nodes : ∀ i, P.unfoldNode (nodes i) = some (μ.take (proj i)) := by
    intro i
    dsimp only [nodes, proj]
    split_ifs with h
    · exact P.unfoldNode_eq_self_of_inner (take_mem_inner_of_lt_length (P.D.buds_subset_dom hμ) h)
    · exact hunfold_rep ((i - μ.length) / w.length) ((i - μ.length) % w.length)
        (Nat.mod_lt _ hw_pos)
  have hmem : ∀ i, nodes i ∈ P.treeUnfolding.dom := by
    intro i
    rw [← P.unfoldNode_isSome_iff_mem_treeUnfolding_dom, hunfold_nodes i]
    rfl
  have hstep_eq : ∀ i, nodes (i + 1) = nodes i ++ [μ[proj i]'(hproj_lt i)] := by
    intro i
    by_cases h1 : i + 1 < μ.length
    · have h0 : i < μ.length := by omega
      have hp_eq : proj i = i := by simp only [proj, h0, ↓reduceIte]
      have hget : μ[proj i]'(hproj_lt i) = μ[i]'h0 := by simp only [hp_eq]
      rw [hget]
      simp only [nodes, h1, h0, ↓reduceIte]
      exact take_succ_eq_append h0
    · by_cases h0 : i < μ.length
      · have hi_eq : i + 1 = μ.length := by omega
        have hp_eq : proj i = i := by simp only [proj, h0, ↓reduceIte]
        have hget : μ[proj i]'(hproj_lt i) = μ[i]'h0 := by simp only [hp_eq]
        rw [hget]
        simp only [nodes, h0, ↓reduceIte, hi_eq, Nat.lt_irrefl, Nat.sub_self, Nat.zero_div,
          List.replicate_zero, List.flatten_nil, List.append_nil, Nat.zero_mod, List.take_zero]
        have htake := take_succ_eq_append h0
        rw [hi_eq, List.take_length] at htake
        exact htake
      · let m := i - μ.length
        have hm1 : i + 1 - μ.length = m + 1 := by omega
        have hp_eq : proj i = ν.length + m % w.length := by simp only [proj, h0, ↓reduceIte, m]
        have hμ_get : μ[proj i]'(hproj_lt i) = w[m % w.length]'(Nat.mod_lt m hw_pos) := by
          have hget1 : μ[proj i]'(hproj_lt i) =
              μ[ν.length + m % w.length]'(by have := Nat.mod_lt m hw_pos; omega) := by
            simp only [hp_eq]
          rw [hget1]
          have hget2 : (ν ++ w)[ν.length + m % w.length]'(by
              rw [hw]; have := Nat.mod_lt m hw_pos; omega) =
              w[m % w.length]'(Nat.mod_lt m hw_pos) := by
            rw [List.getElem_append_right (Nat.le_add_right _ _)]
            simp only [Nat.add_sub_cancel_left]
          simpa only [hw] using hget2
        rw [hμ_get]
        simp only [nodes, h1, h0, ↓reduceIte, hm1]
        change μ ++ (List.replicate ((m + 1) / w.length) w).flatten ++
            w.take ((m + 1) % w.length) =
          μ ++ (List.replicate (m / w.length) w).flatten ++ w.take (m % w.length) ++
            [w[m % w.length]'(Nat.mod_lt m hw_pos)]
        by_cases hwrap : m % w.length + 1 < w.length
        · have hdiv : (m + 1) / w.length = m / w.length := by
            have h1' : (m + 1) = w.length * (m / w.length) + (m % w.length + 1) := by
              have := Nat.div_add_mod m w.length; omega
            conv_lhs => rw [h1']
            rw [Nat.mul_add_div hw_pos, Nat.div_eq_of_lt hwrap, Nat.add_zero]
          have hmod : (m + 1) % w.length = m % w.length + 1 := by
            have h1' : (m + 1) = w.length * (m / w.length) + (m % w.length + 1) := by
              have := Nat.div_add_mod m w.length; omega
            conv_lhs => rw [h1']
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
          rw [hdiv, hmod, take_succ_eq_append (Nat.mod_lt m hw_pos)]
          simp only [List.append_assoc]
        · have hmod_eq : m % w.length + 1 = w.length := by
            have := Nat.mod_lt m hw_pos; omega
          have hdiv : (m + 1) / w.length = m / w.length + 1 := by
            have h1' : m + 1 = w.length * (m / w.length + 1) := by
              have := Nat.div_add_mod m w.length
              calc m + 1 = w.length * (m / w.length) + (m % w.length + 1) := by omega
                _ = w.length * (m / w.length) + w.length := by rw [hmod_eq]
                _ = w.length * (m / w.length + 1) := by rw [Nat.mul_succ]
            rw [h1', Nat.mul_div_cancel_left _ hw_pos]
          have hmod : (m + 1) % w.length = 0 := by
            have h1' : m + 1 = w.length * (m / w.length + 1) := by
              have := Nat.div_add_mod m w.length
              calc m + 1 = w.length * (m / w.length) + (m % w.length + 1) := by omega
                _ = w.length * (m / w.length) + w.length := by rw [hmod_eq]
                _ = w.length * (m / w.length + 1) := by rw [Nat.mul_succ]
            rw [h1', Nat.mul_mod_right]
          rw [hdiv, hmod, List.take_zero, List.append_nil, List.replicate_succ',
            List.flatten_append, List.flatten_singleton, ← List.append_assoc,
            List.append_assoc (μ ++ (List.replicate (m / w.length) w).flatten)]
          have htake_w := take_succ_eq_append (Nat.mod_lt m hw_pos)
          rw [hmod_eq, List.take_length] at htake_w
          rw [← htake_w, List.append_assoc]
  let π : InfPath P.treeUnfolding :=
    { nodes := nodes
      mem := hmem
      step := fun i ↦ ⟨μ[proj i]'(hproj_lt i), hstep_eq i⟩ }
  refine ⟨π, proj, hproj_lt, ?_, ?_, hstep_eq⟩
  · have h0 : 0 < μ.length := by omega
    simp only [π, nodes, h0, ↓reduceIte, List.take_zero]
  · intro i
    rw [P.treeUnfolding_tree, hunfold_nodes i, Option.bind_some]

/-! ### Construction of an Infinite Strictly Increasing Sequence of Switching Points -/

private def GoodSwitch (P : CBaseOmProof counterexSig counterexIndDefs) (σ : Node) : Prop :=
  σ ∈ P.D.innerNodes ∧
  IsSwitchingPoint P.D σ ∧
  ∀ k, k < σ.length →
    (IsSwitchingPoint P.D (σ.take k) ↔ IsLeftCaseTeFStep P.D (σ.take k) (σ.take (k + 1)))

private theorem exists_goodSwitch_base
    (P : CBaseOmProof counterexSig counterexIndDefs)
    (hcf : P.D.IsCutFree) (hroot : P.D.rootSeq = rootSequent) (hcn : P.IsCycleNormal) :
    ∃ σ : Node, GoodSwitch P σ := by
  have hrl0 : IsRootLike (P.D.seqOf (root_mem_dom P.D)) := by
    rw [P.D.seqOf_nil, hroot]; exact rootSequent_isRootLike
  rcases exists_bud_rightmost_from P.toCBaseOmPreProof hcf hroot (root_mem_dom P.D) hrl0 with
    ⟨μ, hμ, _, hrm⟩
  rcases periodic_path_of_bud P.toCBaseOmPreProof hcn hμ with
    ⟨π, proj, hproj_lt, hπ0, htree_eq, hstep_eq⟩
  have hunf : IsUnfinishedInfPath π := by
    rw [isUnfinishedInfPath_def]
    refine ⟨?_, ?_⟩
    · have hrootT : P.treeUnfolding.rootSeq = rootSequent := P.treeUnfolding_rootSeq.trans hroot
      have hseq0 : P.treeUnfolding.seqOf (π.mem 0) = rootSequent := by
        rw [← hrootT, ← P.treeUnfolding.seqOf_nil (root_mem_dom P.treeUnfolding)]
        congr 1
      rw [hseq0]; exact rootSequent_isRootLike
    · intro i hleft
      rw [hstep_eq i] at hleft
      have hleftD := (isLeftCaseTeFStep_iff_of_tree_eq (htree_eq i)).mp hleft
      rw [← take_succ_eq_append (hproj_lt i)] at hleftD
      exact (not_isLeftCaseTeFStep_of_rightmost (hrm (proj i) (Nat.zero_le _) (hproj_lt i))
        hleftD).elim
  rcases lemma_key_lemma P hcf hroot hunf with ⟨l, hsw_l, hright_l⟩
  have hex : ∃ j : ℕ, j < μ.length ∧ IsSwitchingPoint P.D (μ.take j) ∧
      IsRightCaseTeFStep P.D (μ.take j) (μ.take (j + 1)) := by
    refine ⟨proj l, hproj_lt l, (isSwitchingPoint_iff_of_tree_eq (htree_eq l)).mp hsw_l, ?_⟩
    rw [hstep_eq l] at hright_l
    have hrightD := (isRightCaseTeFStep_iff_of_tree_eq (htree_eq l)).mp hright_l
    rwa [← take_succ_eq_append (hproj_lt l)] at hrightD
  classical
  let j₀ := Nat.find hex
  have hj₀ : j₀ < μ.length ∧ IsSwitchingPoint P.D (μ.take j₀) ∧
      IsRightCaseTeFStep P.D (μ.take j₀) (μ.take (j₀ + 1)) := Nat.find_spec hex
  have hj₀_min : ∀ k < j₀, ¬(k < μ.length ∧ IsSwitchingPoint P.D (μ.take k) ∧
      IsRightCaseTeFStep P.D (μ.take k) (μ.take (k + 1))) := fun k hk ↦ Nat.find_min hex hk
  refine ⟨μ.take j₀, take_mem_inner_of_lt_length (P.D.buds_subset_dom hμ) hj₀.1, hj₀.2.1, ?_⟩
  intro k hk
  have hlen : (μ.take j₀).length = j₀ := by rw [List.length_take]; omega
  rw [hlen] at hk
  have hk_lt : k < μ.length := lt_trans hk hj₀.1
  have ht1 : (μ.take j₀).take k = μ.take k := by rw [List.take_take, Nat.min_eq_left (le_of_lt hk)]
  have ht2 : (μ.take j₀).take (k + 1) = μ.take (k + 1) := by
    rw [List.take_take, Nat.min_eq_left hk]
  rw [ht1, ht2]
  constructor
  · intro hsw_k
    have hright_k := isRightCaseTeFStep_of_switching_and_rightmost hsw_k
      (hrm k (Nat.zero_le _) hk_lt)
    exact (hj₀_min k hk ⟨hk_lt, hsw_k, hright_k⟩).elim
  · intro hleft_k
    exact (not_isLeftCaseTeFStep_of_rightmost (hrm k (Nat.zero_le _) hk_lt) hleft_k).elim

private theorem exists_goodSwitch_step
    (P : CBaseOmProof counterexSig counterexIndDefs)
    (hcf : P.D.IsCutFree) (hroot : P.D.rootSeq = rootSequent) (hcn : P.IsCycleNormal)
    {σ : Node} (hσ : GoodSwitch P σ) :
    ∃ σ' : Node, GoodSwitch P σ' ∧ σ.length < σ'.length := by
  rcases hσ with ⟨hσ_in, hσ_sw, hσ_iff⟩
  -- Extract the left assumption `α = σ ++ [0] ∈ P.D.dom` of `(Case TeF)` at `σ`.
  rw [isSwitchingPoint_def] at hσ_sw
  rcases hσ_sw with ⟨seqσ, argsσ, freshσ, htσ, hidxσ⟩
  rcases P.D.rule_valid σ seqσ _ htσ with ⟨premsσ, hpremsσ, _, hinstσ⟩
  have hprems_len : premsσ.length = 2 := by
    rw [ruleInstance_caseRule] at hinstσ
    rcases hinstσ with ⟨_, _, hlen_p, _⟩
    simpa [counterexIndDefs_prods_tef] using hlen_p
  rcases hpremsσ ⟨0, by omega⟩ with ⟨_, htα⟩
  let α : Node := σ ++ [0]
  have hα_dom : α ∈ P.D.dom := by
    rw [P.D.mem_dom]; simp only [α, htα, Option.isSome_some]
  have hα_len : α.length = σ.length + 1 := by simp [α]
  have hα_take_le : ∀ k ≤ σ.length, α.take k = σ.take k := by
    intro k hk; simp only [α, List.take_append_of_le_length hk]
  have hα_take_full : α.take (σ.length + 1) = α := by rw [← hα_len, List.take_length]
  -- Show `α` is root-like by applying `lemma_invariant_fin` to `[] → ... → σ → α` in `T(P)`.
  have hα_mem_T : α ∈ P.treeUnfolding.dom := by
    rw [← P.unfoldNode_isSome_iff_mem_treeUnfolding_dom, P.unfoldNode_append,
      P.unfoldNode_eq_self_of_inner hσ_in, Option.bind_some, P.unfoldNodeFrom_cons]
    have hs : (P.unfoldStep σ 0).isSome := (P.unfoldStep_isSome_iff σ 0).mpr hα_dom
    rcases Option.isSome_iff_exists.mp hs with ⟨nxt, hnxt⟩
    rw [hnxt, Option.bind_some, P.unfoldNodeFrom_nil]; rfl
  have hα_seq_eq : P.treeUnfolding.seqOf hα_mem_T = P.D.seqOf hα_dom := by
    have hs : (P.unfoldStep σ 0).isSome := (P.unfoldStep_isSome_iff σ 0).mpr hα_dom
    rcases Option.isSome_iff_exists.mp hs with ⟨nxt, hnxt⟩
    rcases P.unfoldStep_seq hnxt with ⟨_, hseq_eq⟩
    have hunf_α : P.unfoldNode α = some nxt := by
      rw [P.unfoldNode_append, P.unfoldNode_eq_self_of_inner hσ_in, Option.bind_some,
        P.unfoldNodeFrom_cons, hnxt, Option.bind_some, P.unfoldNodeFrom_nil]
    have hnxt_dom := P.D.innerNodes_subset_dom (P.unfoldStep_inner hnxt)
    have htT : P.treeUnfolding.tree α = some (P.D.seqOf hnxt_dom, P.D.ruleOf hnxt_dom) := by
      rw [P.treeUnfolding_tree, hunf_α, Option.bind_some, P.D.tree_eq_some_seqOf_ruleOf hnxt_dom]
    rw [P.treeUnfolding.seqOf_eq_of_tree_eq htT, hseq_eq]
  have hα_rl_D : IsRootLike (P.D.seqOf hα_dom) := by
    let pathα : FinPath P.treeUnfolding :=
      { len := σ.length + 2
        len_pos := by omega
        nodes := fun i ↦ α.take i.1
        mem := fun i ↦ by
          by_cases hi : i.1 ≤ σ.length
          · rw [hα_take_le i.1 hi]
            have hin : σ.take i.1 ∈ P.D.innerNodes := by
              by_cases hlt : i.1 < σ.length
              · exact take_mem_inner_of_lt_length (P.D.innerNodes_subset_dom hσ_in) hlt
              · have heq : i.1 = σ.length := by omega
                rw [heq, List.take_length]; exact hσ_in
            rw [← P.unfoldNode_isSome_iff_mem_treeUnfolding_dom, P.unfoldNode_eq_self_of_inner hin]
            rfl
          · have heq : i.1 = σ.length + 1 := by omega
            rw [heq, hα_take_full]; exact hα_mem_T
        step := fun i hi ↦ ⟨α[i]'(by omega), take_succ_eq_append (by omega)⟩ }
    have hcfT : P.treeUnfolding.IsCutFree := P.treeUnfolding_isCutFree_iff.mpr hcf
    have hrootT : P.treeUnfolding.rootSeq = rootSequent := P.treeUnfolding_rootSeq.trans hroot
    have hunf_α : IsUnfinishedFinPath pathα := by
      rw [isUnfinishedFinPath_def]
      refine ⟨?_, ?_⟩
      · have hseq0 : P.treeUnfolding.seqOf (pathα.mem ⟨0, pathα.len_pos⟩) = rootSequent := by
          have h0 : pathα.nodes ⟨0, pathα.len_pos⟩ = [] := by simp [pathα]
          rw [← hrootT, ← P.treeUnfolding.seqOf_nil (root_mem_dom P.treeUnfolding)]
          congr 1
        rw [hseq0]; exact rootSequent_isRootLike
      · intro i hi hleft
        by_cases hlt : i < σ.length
        · have hin : σ.take i ∈ P.D.innerNodes :=
            take_mem_inner_of_lt_length (P.D.innerNodes_subset_dom hσ_in) hlt
          have hteq : P.treeUnfolding.tree (σ.take i) = P.D.tree (σ.take i) :=
            P.treeUnfolding_eq_inner hin
          have hn1 : pathα.nodes ⟨i, Nat.lt_of_succ_lt hi⟩ = σ.take i :=
            hα_take_le i (le_of_lt hlt)
          have hn2 : pathα.nodes ⟨i + 1, hi⟩ = σ.take (i + 1) := hα_take_le (i + 1) hlt
          rw [hn1, hn2] at hleft
          rw [hn1, isSwitchingPoint_iff_of_tree_eq hteq, hσ_iff i hlt]
          rw [take_succ_eq_append hlt] at hleft ⊢
          exact (isLeftCaseTeFStep_iff_of_tree_eq hteq).mp hleft
        · have hi_eq : i = σ.length := by
            have : i + 1 < σ.length + 2 := hi
            omega
          have hn1 : pathα.nodes ⟨i, Nat.lt_of_succ_lt hi⟩ = σ := by
            change α.take i = σ
            rw [hi_eq, hα_take_le _ (le_refl _), List.take_length]
          rw [hn1, isSwitchingPoint_iff_of_tree_eq (P.treeUnfolding_eq_inner hσ_in),
            isSwitchingPoint_def]
          exact ⟨seqσ, argsσ, freshσ, htσ, hidxσ⟩
    have hrl_end := lemma_invariant_fin hcfT hrootT hunf_α ⟨σ.length + 1, by dsimp [pathα]; omega⟩
    have hlast_eq : pathα.nodes ⟨σ.length + 1, by dsimp [pathα]; omega⟩ = α := hα_take_full
    have hseq_last : P.treeUnfolding.seqOf (pathα.mem ⟨σ.length + 1, by dsimp [pathα]; omega⟩) =
        P.treeUnfolding.seqOf hα_mem_T := by
      congr 1
    rw [hseq_last, hα_seq_eq] at hrl_end
    exact hrl_end
  -- Follow rightmost steps from `α` in `P.D` to reach a bud `μ ∈ P.D.buds`.
  rcases exists_bud_rightmost_from P.toCBaseOmPreProof hcf hroot hα_dom hα_rl_D with
    ⟨μ, hμ, hα_pre, hrm⟩
  have hμ_take_α : ∀ k ≤ α.length, μ.take k = α.take k := by
    intro k hk
    rcases hα_pre with ⟨suf, rfl⟩
    exact List.take_append_of_le_length hk
  have hμ_take_σ : ∀ k ≤ σ.length, μ.take k = σ.take k := by
    intro k hk
    rw [hμ_take_α k (by omega), hα_take_le k hk]
  have hσ_lt_μ : σ.length < μ.length := by
    have := hα_pre.length_le; omega
  -- Form the periodic infinite path `π = π₁ π₂^ω` from `μ` in `T(P)`.
  rcases periodic_path_of_bud P.toCBaseOmPreProof hcn hμ with
    ⟨π, proj, hproj_lt, hπ0, htree_eq, hstep_eq⟩
  have hunf : IsUnfinishedInfPath π := by
    rw [isUnfinishedInfPath_def]
    refine ⟨?_, ?_⟩
    · have hrootT : P.treeUnfolding.rootSeq = rootSequent := P.treeUnfolding_rootSeq.trans hroot
      have hseq0 : P.treeUnfolding.seqOf (π.mem 0) = rootSequent := by
        rw [← hrootT, ← P.treeUnfolding.seqOf_nil (root_mem_dom P.treeUnfolding)]
        congr 1
      rw [hseq0]; exact rootSequent_isRootLike
    · intro i hleft
      rw [hstep_eq i] at hleft
      have hleftD := (isLeftCaseTeFStep_iff_of_tree_eq (htree_eq i)).mp hleft
      rw [← take_succ_eq_append (hproj_lt i)] at hleftD
      rw [isSwitchingPoint_iff_of_tree_eq (htree_eq i)]
      by_cases hp1 : proj i < σ.length
      · rw [hμ_take_σ (proj i) (le_of_lt hp1), hμ_take_σ (proj i + 1) hp1] at hleftD
        rw [hμ_take_σ (proj i) (le_of_lt hp1)]
        exact (hσ_iff (proj i) hp1).mpr hleftD
      · by_cases hp2 : proj i = σ.length
        · rw [hp2, hμ_take_σ σ.length (le_refl _), List.take_length, isSwitchingPoint_def]
          exact ⟨seqσ, argsσ, freshσ, htσ, hidxσ⟩
        · have hge : α.length ≤ proj i := by omega
          exact (not_isLeftCaseTeFStep_of_rightmost (hrm (proj i) hge (hproj_lt i)) hleftD).elim
  rcases lemma_key_lemma P hcf hroot hunf with ⟨l, hsw_l, hright_l⟩
  have hex : ∃ j : ℕ, j < μ.length ∧ IsSwitchingPoint P.D (μ.take j) ∧
      IsRightCaseTeFStep P.D (μ.take j) (μ.take (j + 1)) := by
    refine ⟨proj l, hproj_lt l, (isSwitchingPoint_iff_of_tree_eq (htree_eq l)).mp hsw_l, ?_⟩
    rw [hstep_eq l] at hright_l
    have hrightD := (isRightCaseTeFStep_iff_of_tree_eq (htree_eq l)).mp hright_l
    rwa [← take_succ_eq_append (hproj_lt l)] at hrightD
  classical
  let j₀ := Nat.find hex
  have hj₀ : j₀ < μ.length ∧ IsSwitchingPoint P.D (μ.take j₀) ∧
      IsRightCaseTeFStep P.D (μ.take j₀) (μ.take (j₀ + 1)) := Nat.find_spec hex
  have hj₀_min : ∀ k < j₀, ¬(k < μ.length ∧ IsSwitchingPoint P.D (μ.take k) ∧
      IsRightCaseTeFStep P.D (μ.take k) (μ.take (k + 1))) := fun k hk ↦ Nat.find_min hex hk
  have hj₀_gt : σ.length < j₀ := by
    by_contra hle
    push Not at hle
    by_cases hlt : j₀ < σ.length
    · have hsw := hj₀.2.1
      have hrt := hj₀.2.2
      rw [hμ_take_σ j₀ (le_of_lt hlt)] at hsw hrt
      rw [hμ_take_σ (j₀ + 1) hlt] at hrt
      exact not_left_and_right_caseTeF ((hσ_iff j₀ hlt).mp hsw) hrt
    · have heq : j₀ = σ.length := by omega
      have hrt := hj₀.2.2
      rw [heq, hμ_take_σ σ.length (le_refl _), List.take_length,
        hμ_take_α (σ.length + 1) (by omega), hα_take_full] at hrt
      have hleftσ : IsLeftCaseTeFStep P.D σ α :=
        (isLeftCaseTeFStep_def _ _ _).mpr ⟨seqσ, argsσ, freshσ, htσ, rfl⟩
      exact not_left_and_right_caseTeF hleftσ hrt
  have hlen' : (μ.take j₀).length = j₀ := by rw [List.length_take]; omega
  refine ⟨μ.take j₀, ⟨take_mem_inner_of_lt_length (P.D.buds_subset_dom hμ) hj₀.1, hj₀.2.1, ?_⟩,
    by omega⟩
  intro k hk
  rw [hlen'] at hk
  have hk_lt : k < μ.length := lt_trans hk hj₀.1
  have ht1 : (μ.take j₀).take k = μ.take k := by rw [List.take_take, Nat.min_eq_left (le_of_lt hk)]
  have ht2 : (μ.take j₀).take (k + 1) = μ.take (k + 1) := by
    rw [List.take_take, Nat.min_eq_left hk]
  rw [ht1, ht2]
  by_cases hk1 : k < σ.length
  · rw [hμ_take_σ k (le_of_lt hk1), hμ_take_σ (k + 1) hk1]
    exact hσ_iff k hk1
  · by_cases hk2 : k = σ.length
    · rw [hk2, hμ_take_σ σ.length (le_refl _), List.take_length,
        hμ_take_α (σ.length + 1) (by omega), hα_take_full]
      exact ⟨fun _ ↦ (isLeftCaseTeFStep_def _ _ _).mpr ⟨seqσ, argsσ, freshσ, htσ, rfl⟩,
        fun _ ↦ (isSwitchingPoint_def _ _).mpr ⟨seqσ, argsσ, freshσ, htσ, hidxσ⟩⟩
    · have hge : α.length ≤ k := by omega
      constructor
      · intro hsw_k
        have hright_k := isRightCaseTeFStep_of_switching_and_rightmost hsw_k (hrm k hge hk_lt)
        exact (hj₀_min k hk ⟨hk_lt, hsw_k, hright_k⟩).elim
      · intro hleft_k
        exact (not_isLeftCaseTeFStep_of_rightmost (hrm k hge hk_lt) hleft_k).elim

/-! ### Theorem `thm:main` -/

/-- Theorem `thm:main` (item 2): `TeF(s) ⊢ FsT(e)` is not cut-free provable in `Cℬ^ω`. -/
theorem not_cutFree_provable_tef_s_fst_e :
    ¬CutFreeProvableCBaseOm counterexSig counterexIndDefs rootSequent := by
  intro hcf_prov
  rcases (cutFreeProvableCBaseOm_def _ _ _).mp hcf_prov with ⟨P₀, hroot₀, hcf₀⟩
  rcases cycle_normalization_proof P₀ with ⟨P, hcn, _, hroot_eq, hcf_imp⟩
  have hroot : P.D.rootSeq = rootSequent := hroot_eq.trans hroot₀
  have hcf : P.D.IsCutFree := hcf_imp hcf₀
  let State := { σ : Node // GoodSwitch P σ }
  have hbase := exists_goodSwitch_base P hcf hroot hcn
  let s₀ : State := ⟨Classical.choose hbase, Classical.choose_spec hbase⟩
  let next (st : State) : State :=
    let hstep := exists_goodSwitch_step P hcf hroot hcn st.2
    ⟨Classical.choose hstep, (Classical.choose_spec hstep).1⟩
  let seq : ℕ → State := Nat.rec s₀ fun _ st ↦ next st
  have hlen_step : ∀ i : ℕ, (seq i).1.length < (seq (i + 1)).1.length := by
    intro i
    exact (Classical.choose_spec (exists_goodSwitch_step P hcf hroot hcn (seq i).2)).2
  have hlen_strict : StrictMono fun i ↦ (seq i).1.length := strictMono_nat_of_lt_succ hlen_step
  have hseq_inj : Function.Injective fun i ↦ (seq i).1 := fun i j hij ↦
    hlen_strict.injective (congr_arg List.length hij)
  have hrange_sub : Set.range (fun i ↦ (seq i).1) ⊆ P.D.dom := by
    rintro _ ⟨i, rfl⟩
    exact P.D.innerNodes_subset_dom (seq i).2.1
  have hrange_fin : (Set.range (fun i ↦ (seq i).1)).Finite := P.dom_finite.subset hrange_sub
  exact Set.infinite_range_of_injective hseq_inj hrange_fin

/-- Theorem `thm:main`: `TeF(s) ⊢ FsT(e)` is provable in `Cℬ^ω`, but not cut-free provable in
`Cℬ^ω`. -/
theorem thm_main :
    ProvableCBaseOm counterexSig counterexIndDefs rootSequent ∧
    ¬CutFreeProvableCBaseOm counterexSig counterexIndDefs rootSequent :=
  ⟨provable_tef_s_fst_e, not_cutFree_provable_tef_s_fst_e⟩

/-! ### Corollaries `cor:main` and `cor:cut-elimination-and-arity` -/

/-- Corollary `cor:main` (item 2): `TeF(s) ⊢ FsT(e)` is not cut-free provable in `CLKID`. -/
theorem not_cutFree_provable_clkid_tef_s_fst_e :
    ¬CutFreeProvableCLKID counterexSig counterexIndDefs clkidRootSequent := by
  intro hcf
  rw [clkidRootSequent_def] at hcf
  exact not_cutFree_provable_tef_s_fst_e (clkid_cutFree_to_cbaseom_cutFree hcf)

/-- Corollary `cor:main`: `TeF(s) ⊢ FsT(e)` is provable in `CLKID`, but not cut-free provable in
`CLKID`. -/
theorem cor_main :
    ProvableCLKID counterexSig counterexIndDefs clkidRootSequent ∧
    ¬CutFreeProvableCLKID counterexSig counterexIndDefs clkidRootSequent :=
  ⟨provable_clkid_tef_s_fst_e, not_cutFree_provable_clkid_tef_s_fst_e⟩

/-- Corollary `cor:cut-elimination-and-arity`: cut-elimination does not hold in `CLKID` even when
all predicate symbols in the signature are finite and restricted to unary predicates. -/
theorem cor_cut_elimination_and_arity :
    ¬∀ (S : InductiveSignature) (Φ : IndDefSet S) (seq : Sequent (CLKIDFormula S)),
      S.HasFinitePredicates → S.IsUnaryPredicates →
      ProvableCLKID S Φ seq → CutFreeProvableCLKID S Φ seq := by
  intro hce
  exact not_cutFree_provable_clkid_tef_s_fst_e
    (hce counterexSig counterexIndDefs clkidRootSequent
      counterexSig_hasFinitePredicates counterexSig_isUnaryPredicates provable_clkid_tef_s_fst_e)

end Papers.arxiv_2203_05791
