module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Břetislav Šopík, Tomáš Strenáčik, "Tree
   edit distance for hierarchical data compatible with HMIL paradigm", arXiv:2208.00782,
   https://arxiv.org/abs/2208.00782. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00782.Algorithm
public import Papers.arxiv_2208_00782.JsonHmil
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith

/-!
# Metric Space Properties and JSON Edit Distance (Sections 2.1.3, 3.3, and 5)

Proves that the tree edit distance `editDist` satisfies all metric axioms (`main.tex:393`),
descends cleanly to the HMIL-equivalence quotients `HMILTree` and `OptHMILTree`, and induces a
genuine Mathlib `MetricSpace` on `HMILTree`, `OptHMILTree`, and `HMILCompatJson` whenever the
underlying node cost function `γ` is strict (`CostFunction.IsStrict`, eq. (1)).

## Main definitions

- `hmilTreeDist`, `optHMILTreeDist`: edit distance on HMIL-equivalent tree quotients.
- `hmilTreePseudoMetricSpace`, `hmilTreeMetricSpace`: Mathlib `PseudoMetricSpace` and
  `MetricSpace` structures on `HMILTree Num`.
- `optHMILTreePseudoMetricSpace`, `optHMILTreeMetricSpace`: Mathlib `PseudoMetricSpace` and
  `MetricSpace` structures on `OptHMILTree Num`.
- `jsonEditDist`: edit distance between concrete JSON samples via `ψ ∘ φ` (`main.tex:249, 489`).
- `hmilCompatJsonDist`, `hmilCompatJsonPseudoMetricSpace`, `hmilCompatJsonMetricSpace`: quotient
  distance and Mathlib `MetricSpace` structure on `HMILCompatJson Num`.

## Main results

- `editDist_self`, `editDist_symm`, `editDist_triangle`: pseudometric axioms on `Option (RLT Num)`.
- `editDist_congr_optRLTEquiv`: invariance of `editDist` under HMIL equivalence.
- `editDist_eq_zero_iff_optRLTEquiv`, `editDist_eq_zero_iff_rltEquiv`: under `γ.IsStrict`, zero
  edit distance characterizes HMIL equivalence.
- `jsonEditDist_eq_zero_iff_jsonHmilEquiv`: under `γ.IsStrict`, two JSON samples have zero edit
  distance iff they are HMIL-equivalent (unordered JSON Arrays and Object keys).
-/

public section

namespace Papers.arxiv_2208_00782

universe u

section MetricAxioms

variable {Num : Type u}

/-- Identity of indiscernibles (direction 1): `d(T, T) = 0`. -/
@[simp] theorem editDist_self (γ : CostFunction Num) (T : Option (RLT Num)) :
    editDist γ T T = 0 := by
  refine le_antisymm ?_ (editDist_nonneg γ T T)
  have h := editDist_le_mappingCost γ (EditMapping.id T)
  rwa [EditMapping.cost_id] at h

/-- Symmetry of tree edit distance: `d(T₁, T₂) = d(T₂, T₁)` (`main.tex:393`). -/
theorem editDist_symm (γ : CostFunction Num) (T₁ T₂ : Option (RLT Num)) :
    editDist γ T₁ T₂ = editDist γ T₂ T₁ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM⟩ := exists_optimal_mapping γ T₂ T₁
    rw [← hM, ← M.cost_symm γ]
    exact editDist_le_mappingCost γ M.symm
  · obtain ⟨M, hM⟩ := exists_optimal_mapping γ T₁ T₂
    rw [← hM, ← M.cost_symm γ]
    exact editDist_le_mappingCost γ M.symm

/-- Triangle inequality for tree edit distance: `d(T₁, T₃) ≤ d(T₁, T₂) + d(T₂, T₃)`
(`main.tex:393`). -/
theorem editDist_triangle (γ : CostFunction Num) (T₁ T₂ T₃ : Option (RLT Num)) :
    editDist γ T₁ T₃ ≤ editDist γ T₁ T₂ + editDist γ T₂ T₃ := by
  obtain ⟨M₁, hM₁⟩ := exists_optimal_mapping γ T₁ T₂
  obtain ⟨M₂, hM₂⟩ := exists_optimal_mapping γ T₂ T₃
  rw [← hM₁, ← hM₂]
  exact le_trans (editDist_le_mappingCost γ (M₁.comp M₂)) (EditMapping.cost_comp_le γ M₁ M₂)

/-- HMIL-equivalent optional trees have edit distance `0`. -/
theorem editDist_eq_zero_of_optRLTEquiv (γ : CostFunction Num) {T₁ T₂ : Option (RLT Num)}
    (h : OptRLTEquiv T₁ T₂) : editDist γ T₁ T₂ = 0 := by
  refine le_antisymm ?_ (editDist_nonneg γ T₁ T₂)
  have hle := editDist_le_mappingCost γ (EditMapping.ofOptRLTEquiv h)
  rwa [EditMapping.cost_ofOptRLTEquiv] at hle

/-- Edit distance depends only on the HMIL equivalence classes of its arguments. -/
theorem editDist_congr_optRLTEquiv (γ : CostFunction Num) {T₁ T₁' T₂ T₂' : Option (RLT Num)}
    (h₁ : OptRLTEquiv T₁ T₁') (h₂ : OptRLTEquiv T₂ T₂') :
    editDist γ T₁ T₂ = editDist γ T₁' T₂' := by
  have heq1 : editDist γ T₁ T₁' = 0 := editDist_eq_zero_of_optRLTEquiv γ h₁
  have heq1' : editDist γ T₁' T₁ = 0 := by rw [editDist_symm, heq1]
  have heq2 : editDist γ T₂ T₂' = 0 := editDist_eq_zero_of_optRLTEquiv γ h₂
  have heq2' : editDist γ T₂' T₂ = 0 := by rw [editDist_symm, heq2]
  have hle1 : editDist γ T₁ T₂ ≤ editDist γ T₁' T₂' := by
    have a := editDist_triangle γ T₁ T₁' T₂
    have b := editDist_triangle γ T₁' T₂' T₂
    linarith
  have hle2 : editDist γ T₁' T₂' ≤ editDist γ T₁ T₂ := by
    have a := editDist_triangle γ T₁' T₁ T₂'
    have b := editDist_triangle γ T₁ T₂ T₂'
    linarith
  exact le_antisymm hle1 hle2

/-- Helper size for strong induction in `optRLTEquiv_of_editDist_eq_zero`. -/
private def optTreeSize : Option (RLT Num) → ℕ
  | none => 0
  | some A => A.raw.size

/-- Under a strict cost function (`CostFunction.IsStrict`, eq. (1)), zero edit distance implies
HMIL equivalence (`OptRLTEquiv`). -/
theorem optRLTEquiv_of_editDist_eq_zero (γ : CostFunction Num) (hγ : γ.IsStrict) :
    ∀ {T₁ T₂ : Option (RLT Num)}, editDist γ T₁ T₂ = 0 → OptRLTEquiv T₁ T₂ := by
  intro T₁ T₂
  induction hsz : optTreeSize T₁ + optTreeSize T₂ using Nat.strong_induction_on
      generalizing T₁ T₂ with
  | _ n ih =>
    intro h0
    cases T₁ with
    | none =>
      cases T₂ with
      | none => trivial
      | some B =>
        rw [editDist_none_some] at h0
        linarith [insTreeCost_pos_of_strict hγ B.raw]
    | some A =>
      cases T₂ with
      | none =>
        rw [editDist_some_none] at h0
        linarith [delTreeCost_pos_of_strict hγ A.raw]
      | some B =>
        by_cases hrt : A.rootType ≠ B.rootType
        · rw [editDist_nodes_neq γ hrt, editDist_some_none, editDist_none_some] at h0
          linarith [delTreeCost_pos_of_strict hγ A.raw, insTreeCost_pos_of_strict hγ B.raw]
        · push Not at hrt
          rcases A with ⟨r₁, hr₁⟩
          rcases B with ⟨r₂, hr₂⟩
          cases r₁ with
          | value v₁ =>
            cases r₂ with
            | value v₂ =>
              cases hr₁; cases hr₂
              rw [show (⟨.value v₁, .value v₁⟩ : RLT Num) = RLT.value v₁ from rfl,
                show (⟨.value v₂, .value v₂⟩ : RLT Num) = RLT.value v₂ from rfl,
                editDist_nodes_value] at h0
              by_cases hτ : v₁.dataType = v₂.dataType
              · simp only [hτ, ite_true] at h0
                have hcompat : Compatible (some (.value v₁)) (some (.value v₂)) :=
                  (compatible_value_value_iff v₁ v₂).mpr hτ
                have hveq : some (NodeLabel.value v₁) = some (NodeLabel.value v₂) :=
                  hγ _ _ hcompat h0
                injection hveq with hnl
                injection hnl with hv
                subst hv
                exact RawRLT.Equiv.value v₁
              · simp only [hτ, ite_false] at h0
                linarith [hγ.delCost_pos (.value v₁), hγ.insCost_pos (.value v₂)]
            | object _ => simp at hrt
            | bag _ => simp at hrt
          | object cs₁ =>
            cases r₂ with
            | value _ => simp at hrt
            | bag _ => simp at hrt
            | object cs₂ =>
              have hcs₁ : ∀ p ∈ cs₁, p.2.IsValid := by cases hr₁ with | object _ _ h => exact h
              have hcs₂ : ∀ p ∈ cs₂, p.2.IsValid := by cases hr₂ with | object _ _ h => exact h
              have hnd₁ : (cs₁.map Prod.fst).Nodup := by cases hr₁ with | object _ h _ => exact h
              have hnd₂ : (cs₂.map Prod.fst).Nodup := by cases hr₂ with | object _ h _ => exact h
              rw [editDist_nodes_object_pairs γ hr₁ hr₂] at h0
              set P : Finset (Fin cs₁.length × Fin cs₂.length) :=
                Finset.univ.filter fun p ↦ (cs₁[p.1.val]).1 = (cs₂[p.2.val]).1
              have hs1 : 0 ≤ ∑ p ∈ P, editDist γ
                  (some ⟨(cs₁[p.1.val]).2, hcs₁ _ (List.getElem_mem p.1.isLt)⟩)
                  (some ⟨(cs₂[p.2.val]).2, hcs₂ _ (List.getElem_mem p.2.isLt)⟩) :=
                Finset.sum_nonneg fun _ _ ↦ editDist_nonneg γ _ _
              have hs2 : 0 ≤ ∑ i ∈ Finset.univ \ P.image Prod.fst, editDist γ
                  (some ⟨(cs₁[i.val]).2, hcs₁ _ (List.getElem_mem i.isLt)⟩) none :=
                Finset.sum_nonneg fun _ _ ↦ editDist_nonneg γ _ _
              have hs3 : 0 ≤ ∑ j ∈ Finset.univ \ P.image Prod.snd, editDist γ none
                  (some ⟨(cs₂[j.val]).2, hcs₂ _ (List.getElem_mem j.isLt)⟩) :=
                Finset.sum_nonneg fun _ _ ↦ editDist_nonneg γ _ _
              have hzero1 : ∑ p ∈ P, editDist γ
                  (some ⟨(cs₁[p.1.val]).2, hcs₁ _ (List.getElem_mem p.1.isLt)⟩)
                  (some ⟨(cs₂[p.2.val]).2, hcs₂ _ (List.getElem_mem p.2.isLt)⟩) = 0 := by linarith
              have hzero2 : ∑ i ∈ Finset.univ \ P.image Prod.fst, editDist γ
                  (some ⟨(cs₁[i.val]).2, hcs₁ _ (List.getElem_mem i.isLt)⟩) none = 0 := by linarith
              have hzero3 : ∑ j ∈ Finset.univ \ P.image Prod.snd, editDist γ none
                  (some ⟨(cs₂[j.val]).2, hcs₂ _ (List.getElem_mem j.isLt)⟩) = 0 := by linarith
              have hmemL : ∀ i : Fin cs₁.length, ∃ j : Fin cs₂.length, (i, j) ∈ P := by
                intro i
                by_contra hnot
                have hi : i ∈ Finset.univ \ P.image Prod.fst :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ by
                    obtain ⟨⟨i', j⟩, hij, rfl⟩ := Finset.mem_image.mp hmem
                    exact hnot ⟨j, hij⟩⟩
                have hdi := (Finset.sum_eq_zero_iff_of_nonneg
                  (fun _ _ ↦ editDist_nonneg γ _ _)).mp hzero2 i hi
                rw [editDist_some_none] at hdi
                linarith [delTreeCost_pos_of_strict hγ (cs₁[i.val]).2]
              have hmemR : ∀ j : Fin cs₂.length, ∃ i : Fin cs₁.length, (i, j) ∈ P := by
                intro j
                by_contra hnot
                have hj : j ∈ Finset.univ \ P.image Prod.snd :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ by
                    obtain ⟨⟨i, j'⟩, hij, rfl⟩ := Finset.mem_image.mp hmem
                    exact hnot ⟨i, hij⟩⟩
                have hdj := (Finset.sum_eq_zero_iff_of_nonneg
                  (fun _ _ ↦ editDist_nonneg γ _ _)).mp hzero3 j hj
                rw [editDist_none_some] at hdj
                linarith [insTreeCost_pos_of_strict hγ (cs₂[j.val]).2]
              have h11 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁.1 = p₂.1 ↔ p₁.2 = p₂.2 := by
                intro p₁ hp₁ p₂ hp₂
                have hk1 := (Finset.mem_filter.mp hp₁).2
                have hk2 := (Finset.mem_filter.mp hp₂).2
                constructor
                · intro hfst
                  have hkey : (cs₂[p₁.2.val]).1 = (cs₂[p₂.2.val]).1 :=
                    hk1.symm.trans ((congrArg (fun i : Fin cs₁.length ↦ (cs₁[i.val]).1) hfst).trans
                      hk2)
                  have hinj := List.nodup_iff_injective_getElem.mp hnd₂
                  have heq : (⟨p₁.2.val, by simp⟩ : Fin (cs₂.map Prod.fst).length) =
                      ⟨p₂.2.val, by simp⟩ := hinj (by simpa [List.getElem_map] using hkey)
                  exact Fin.ext (congrArg (fun x : Fin (cs₂.map Prod.fst).length ↦ x.val) heq)
                · intro hsnd
                  have hkey : (cs₁[p₁.1.val]).1 = (cs₁[p₂.1.val]).1 :=
                    hk1.trans ((congrArg (fun j : Fin cs₂.length ↦ (cs₂[j.val]).1) hsnd).trans
                      hk2.symm)
                  have hinj := List.nodup_iff_injective_getElem.mp hnd₁
                  have heq : (⟨p₁.1.val, by simp⟩ : Fin (cs₁.map Prod.fst).length) =
                      ⟨p₂.1.val, by simp⟩ := hinj (by simpa [List.getElem_map] using hkey)
                  exact Fin.ext (congrArg (fun x : Fin (cs₁.map Prod.fst).length ↦ x.val) heq)
              let toFun : Fin cs₁.length → Fin cs₂.length := fun i ↦ Classical.choose (hmemL i)
              let invFun : Fin cs₂.length → Fin cs₁.length := fun j ↦ Classical.choose (hmemR j)
              have hleft : Function.LeftInverse invFun toFun := fun i ↦
                (h11 (invFun (toFun i), toFun i) (Classical.choose_spec (hmemR (toFun i)))
                  (i, toFun i) (Classical.choose_spec (hmemL i))).mpr rfl
              have hright : Function.RightInverse invFun toFun := fun j ↦
                (h11 (invFun j, toFun (invFun j)) (Classical.choose_spec (hmemL (invFun j)))
                  (invFun j, j) (Classical.choose_spec (hmemR j))).mp rfl
              let σ : Fin cs₁.length ≃ Fin cs₂.length := ⟨toFun, invFun, hleft, hright⟩
              refine RawRLT.Equiv.object σ ?_ ?_
              · intro i
                exact (Finset.mem_filter.mp (Classical.choose_spec (hmemL i))).2
              · intro i
                have hij : (i, σ i) ∈ P := Classical.choose_spec (hmemL i)
                have hd0 := (Finset.sum_eq_zero_iff_of_nonneg
                  (fun _ _ ↦ editDist_nonneg γ _ _)).mp hzero1 (i, σ i) hij
                have hlt : optTreeSize (some ⟨(cs₁[i.val]).2, hcs₁ _ (List.getElem_mem i.isLt)⟩) +
                    optTreeSize (some ⟨(cs₂[(σ i).val]).2,
                      hcs₂ _ (List.getElem_mem (σ i).isLt)⟩) < n := by
                  have h1' := RawRLT.size_lt_object (List.getElem_mem i.isLt)
                  have h2' := RawRLT.size_lt_object (List.getElem_mem (σ i).isLt)
                  simp only [optTreeSize] at hsz ⊢; omega
                exact ih _ hlt rfl hd0
          | bag cs₁ =>
            cases r₂ with
            | value _ => simp at hrt
            | object _ => simp at hrt
            | bag cs₂ =>
              have hcs₁ : ∀ c ∈ cs₁, c.IsValid := by cases hr₁ with | bag _ h => exact h
              have hcs₂ : ∀ c ∈ cs₂, c.IsValid := by cases hr₂ with | bag _ h => exact h
              obtain ⟨M, hM⟩ := exists_minCostPerfectMatching_real (bagCostMatrix γ hr₁ hr₂)
              rw [editDist_nodes_bag_matchingCost γ hr₁ hr₂ hM] at h0
              obtain ⟨σ, rfl⟩ := Cslib.Algorithms.Lean.MaxFlow.exists_eq_permMatching hM.1
              rw [Cslib.Algorithms.Lean.MaxFlow.matchingCost_permMatching] at h0
              have hall : ∀ r : Fin (max cs₁.length cs₂.length),
                  bagCostMatrix γ hr₁ hr₂ (r, σ r) = 0 := fun r ↦
                (Finset.sum_eq_zero_iff_of_nonneg
                  (fun x _ ↦ bagCostMatrix_nonneg γ hr₁ hr₂ (x, σ x))).mp h0 r (Finset.mem_univ _)
              have hlen : cs₁.length = cs₂.length := by
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · let r : Fin (max cs₁.length cs₂.length) := ⟨cs₁.length, by omega⟩
                  have hnr : ¬r.val < cs₁.length := by simp [r]
                  have hc : (σ r).val < cs₂.length := by
                    have := (σ r).isLt; omega
                  have hr0 := hall r
                  rw [bagCostMatrix_ge_lt γ hr₁ hr₂ hnr hc, editDist_none_some] at hr0
                  linarith [insTreeCost_pos_of_strict hγ cs₂[(σ r).val]]
                · let c : Fin (max cs₁.length cs₂.length) := ⟨cs₂.length, by omega⟩
                  let r := σ.symm c
                  have hr : r.val < cs₁.length := by
                    have := r.isLt; omega
                  have hnc : ¬(σ r).val < cs₂.length := by
                    simp [r, c]
                  have hr0 := hall r
                  rw [bagCostMatrix_lt_ge γ hr₁ hr₂ hr hnc, editDist_some_none] at hr0
                  linarith [delTreeCost_pos_of_strict hγ cs₁[r.val]]
              have hk1 : cs₁.length = max cs₁.length cs₂.length := by omega
              have hk2 : max cs₁.length cs₂.length = cs₂.length := by omega
              let τ : Fin cs₁.length ≃ Fin cs₂.length :=
                ((finCongr hk1).trans σ).trans (finCongr hk2)
              refine RawRLT.Equiv.bag τ fun i ↦ ?_
              let r : Fin (max cs₁.length cs₂.length) := finCongr hk1 i
              have hr0 := hall r
              have hr_lt : r.val < cs₁.length := i.isLt
              have hc_lt : (σ r).val < cs₂.length := (τ i).isLt
              rw [bagCostMatrix_lt_lt γ hr₁ hr₂ hr_lt hc_lt] at hr0
              have hlt : optTreeSize (some ⟨cs₁[i.val], hcs₁ _ (List.getElem_mem i.isLt)⟩) +
                  optTreeSize (some ⟨cs₂[(τ i).val],
                    hcs₂ _ (List.getElem_mem (τ i).isLt)⟩) < n := by
                have h1' := RawRLT.size_lt_bag (List.getElem_mem i.isLt)
                have h2' := RawRLT.size_lt_bag (List.getElem_mem (τ i).isLt)
                simp only [optTreeSize] at hsz ⊢; omega
              exact ih _ hlt rfl hr0

/-- Under a strict cost function, `d(T₁, T₂) = 0 ↔ OptRLTEquiv T₁ T₂`. -/
theorem editDist_eq_zero_iff_optRLTEquiv (γ : CostFunction Num) (hγ : γ.IsStrict)
    (T₁ T₂ : Option (RLT Num)) : editDist γ T₁ T₂ = 0 ↔ OptRLTEquiv T₁ T₂ :=
  ⟨optRLTEquiv_of_editDist_eq_zero γ hγ, editDist_eq_zero_of_optRLTEquiv γ⟩

/-- Under a strict cost function, `d(A, B) = 0 ↔ RLTEquiv A B` for non-empty valid RLTs. -/
theorem editDist_eq_zero_iff_rltEquiv (γ : CostFunction Num) (hγ : γ.IsStrict)
    (A B : RLT Num) : editDist γ (some A) (some B) = 0 ↔ RLTEquiv A B :=
  editDist_eq_zero_iff_optRLTEquiv γ hγ (some A) (some B)

end MetricAxioms

section QuotientMetricSpaces

variable {Num : Type u}

/-- Tree edit distance descended to HMIL-equivalent non-empty RLTs (`HMILTree Num`). -/
noncomputable def hmilTreeDist (γ : CostFunction Num) : HMILTree Num → HMILTree Num → ℝ :=
  Quotient.lift₂ (fun A B ↦ editDist γ (some A) (some B)) fun _ _ _ _ h₁ h₂ ↦
    editDist_congr_optRLTEquiv γ h₁ h₂

@[simp] theorem hmilTreeDist_mk (γ : CostFunction Num) (A B : RLT Num) :
    hmilTreeDist γ (Quotient.mk (rltSetoid Num) A) (Quotient.mk (rltSetoid Num) B) =
      editDist γ (some A) (some B) := by rfl

/-- Tree edit distance descended to HMIL-equivalent optional RLTs (`OptHMILTree Num`). -/
noncomputable def optHMILTreeDist (γ : CostFunction Num) :
    OptHMILTree Num → OptHMILTree Num → ℝ :=
  Quotient.lift₂ (editDist γ) fun _ _ _ _ h₁ h₂ ↦ editDist_congr_optRLTEquiv γ h₁ h₂

@[simp] theorem optHMILTreeDist_mk (γ : CostFunction Num) (T₁ T₂ : Option (RLT Num)) :
    optHMILTreeDist γ (Quotient.mk (optRLTSetoid Num) T₁) (Quotient.mk (optRLTSetoid Num) T₂) =
      editDist γ T₁ T₂ := by rfl

/-- Mathlib `PseudoMetricSpace` on `HMILTree Num` induced by any `CostFunction Num`. -/
@[instance_reducible]
noncomputable def hmilTreePseudoMetricSpace (γ : CostFunction Num) :
    PseudoMetricSpace (HMILTree Num) where
  dist := hmilTreeDist γ
  dist_self x := Quotient.inductionOn x fun A ↦ editDist_self γ (some A)
  dist_comm x y := Quotient.inductionOn₂ x y fun A B ↦ editDist_symm γ (some A) (some B)
  dist_triangle x y z := Quotient.inductionOn₃ x y z fun A B C ↦
    editDist_triangle γ (some A) (some B) (some C)

/-- Mathlib `MetricSpace` on `HMILTree Num` induced by any strict `CostFunction Num`
(`main.tex:393`). -/
@[instance_reducible]
noncomputable def hmilTreeMetricSpace {γ : CostFunction Num} (hγ : γ.IsStrict) :
    MetricSpace (HMILTree Num) where
  __ := hmilTreePseudoMetricSpace γ
  eq_of_dist_eq_zero {x y} h := Quotient.inductionOn₂ x y (fun A B h0 ↦
    Quotient.sound ((editDist_eq_zero_iff_rltEquiv γ hγ A B).mp h0)) h

/-- Mathlib `PseudoMetricSpace` on `OptHMILTree Num` induced by any `CostFunction Num`. -/
@[instance_reducible]
noncomputable def optHMILTreePseudoMetricSpace (γ : CostFunction Num) :
    PseudoMetricSpace (OptHMILTree Num) where
  dist := optHMILTreeDist γ
  dist_self x := Quotient.inductionOn x fun T ↦ editDist_self γ T
  dist_comm x y := Quotient.inductionOn₂ x y fun T₁ T₂ ↦ editDist_symm γ T₁ T₂
  dist_triangle x y z := Quotient.inductionOn₃ x y z fun T₁ T₂ T₃ ↦
    editDist_triangle γ T₁ T₂ T₃

/-- Mathlib `MetricSpace` on `OptHMILTree Num` induced by any strict `CostFunction Num`
(`main.tex:393`). -/
@[instance_reducible]
noncomputable def optHMILTreeMetricSpace {γ : CostFunction Num} (hγ : γ.IsStrict) :
    MetricSpace (OptHMILTree Num) where
  __ := optHMILTreePseudoMetricSpace γ
  eq_of_dist_eq_zero {x y} h := Quotient.inductionOn₂ x y (fun T₁ T₂ h0 ↦
    Quotient.sound ((editDist_eq_zero_iff_optRLTEquiv γ hγ T₁ T₂).mp h0)) h

/-- Edit distance between two concrete JSON samples computed via `ψ ∘ φ`
(`main.tex:249, 489`). -/
@[expose] noncomputable def jsonEditDist (γ : CostFunction Num) (J₁ J₂ : JsonSample Num) : ℝ :=
  editDist γ (some (psi (phi J₁))) (some (psi (phi J₂)))

/-- Expresses `jsonEditDist` directly as `editDist` on the mapped RLTs `ψ(φ(J₁))` and
`ψ(φ(J₂))`. -/
theorem jsonEditDist_eq_editDist (γ : CostFunction Num) (J₁ J₂ : JsonSample Num) :
    jsonEditDist γ J₁ J₂ = editDist γ (some (psi (phi J₁))) (some (psi (phi J₂))) := rfl

theorem jsonEditDist_nonneg (γ : CostFunction Num) (J₁ J₂ : JsonSample Num) :
    0 ≤ jsonEditDist γ J₁ J₂ :=
  editDist_nonneg γ _ _

@[simp] theorem jsonEditDist_self (γ : CostFunction Num) (J : JsonSample Num) :
    jsonEditDist γ J J = 0 :=
  editDist_self γ _

theorem jsonEditDist_symm (γ : CostFunction Num) (J₁ J₂ : JsonSample Num) :
    jsonEditDist γ J₁ J₂ = jsonEditDist γ J₂ J₁ :=
  editDist_symm γ _ _

theorem jsonEditDist_triangle (γ : CostFunction Num) (J₁ J₂ J₃ : JsonSample Num) :
    jsonEditDist γ J₁ J₃ ≤ jsonEditDist γ J₁ J₂ + jsonEditDist γ J₂ J₃ :=
  editDist_triangle γ _ _ _

/-- Under a strict cost function, two JSON samples have edit distance `0` iff they are
HMIL-equivalent (invariant under permutations of JSON Arrays and Object keys; Section 2.1.3). -/
theorem jsonEditDist_eq_zero_iff_jsonHmilEquiv (γ : CostFunction Num) (hγ : γ.IsStrict)
    (J₁ J₂ : JsonSample Num) :
    jsonEditDist γ J₁ J₂ = 0 ↔ JsonHmilEquiv J₁ J₂ := by
  rw [jsonEditDist, editDist_eq_zero_iff_rltEquiv γ hγ, psi_equiv_iff, phi_equiv_iff]

/-- Quotient edit distance on HMIL-compatible JSON samples (`HMILCompatJson Num`). -/
noncomputable def hmilCompatJsonDist (γ : CostFunction Num)
    (J₁ J₂ : HMILCompatJson Num) : ℝ :=
  hmilTreeDist γ (psiCompPhiEquiv Num J₁) (psiCompPhiEquiv Num J₂)

@[simp] theorem hmilCompatJsonDist_mk (γ : CostFunction Num) (J₁ J₂ : JsonSample Num) :
    hmilCompatJsonDist γ (Quotient.mk (jsonHmilSetoid Num) J₁)
      (Quotient.mk (jsonHmilSetoid Num) J₂) = jsonEditDist γ J₁ J₂ := by
  rw [hmilCompatJsonDist, psiCompPhiEquiv_mk, psiCompPhiEquiv_mk, hmilTreeDist_mk, jsonEditDist]

/-- Mathlib `PseudoMetricSpace` on `HMILCompatJson Num` induced by any `CostFunction Num`. -/
@[instance_reducible]
noncomputable def hmilCompatJsonPseudoMetricSpace (γ : CostFunction Num) :
    PseudoMetricSpace (HMILCompatJson Num) where
  dist := hmilCompatJsonDist γ
  dist_self x := (hmilTreePseudoMetricSpace γ).dist_self (psiCompPhiEquiv Num x)
  dist_comm x y :=
    (hmilTreePseudoMetricSpace γ).dist_comm (psiCompPhiEquiv Num x) (psiCompPhiEquiv Num y)
  dist_triangle x y z :=
    (hmilTreePseudoMetricSpace γ).dist_triangle
      (psiCompPhiEquiv Num x) (psiCompPhiEquiv Num y) (psiCompPhiEquiv Num z)

/-- Mathlib `MetricSpace` on `HMILCompatJson Num` induced by any strict `CostFunction Num`
(`main.tex:249, 393, 489`). -/
@[instance_reducible]
noncomputable def hmilCompatJsonMetricSpace {γ : CostFunction Num} (hγ : γ.IsStrict) :
    MetricSpace (HMILCompatJson Num) where
  __ := hmilCompatJsonPseudoMetricSpace γ
  eq_of_dist_eq_zero h :=
    (psiCompPhiEquiv Num).injective
      ((hmilTreeMetricSpace hγ).eq_of_dist_eq_zero h)

end QuotientMetricSpaces

end Papers.arxiv_2208_00782
