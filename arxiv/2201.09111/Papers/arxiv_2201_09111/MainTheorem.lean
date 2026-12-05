module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sviatlana Kniahnitskaya, Michele Ortiz,
   Olivia Ramirez, Katharine Shultis, Hays Whitlatch, "Counting Power Domination Sets in
   Complete m-ary Trees", arXiv:2201.09111, https://arxiv.org/abs/2201.09111. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09111.Recurrence
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.UniformOn

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Main Counting Theorem, Balanced-Tree Transfer, and Uniform Probability Corollary

Proves the main recursive counting formula for the number $N(m, h, k)$ of power dominating sets
of cardinality $k$ in the complete $m$-ary tree $T_{m,h}$ (Theorem 1), transfers it across graph
isomorphisms to arbitrary balanced $m$-ary trees (`SimpleGraph.IsTree.IsBalancedTree`), relates
$N(m,h,k)$ to $E_{m,h}^k$ and $H_{m,h}^k$, and derives the uniform random $k$-subset probability
formula $p(m, h, k) = N(m, h, k) / \binom{|V(T_{m,h})|}{k}$ with $|V(T_{m,h})| = (m^{h+1} - 1) /
(m - 1)$ (Probability Corollary).

## Main declarations

- **Main counting formula (Theorem 1)**:
  `Papers.arxiv_2201_09111.powerDomCount_completeMaryTree_even`,
  `Papers.arxiv_2201_09111.powerDomCount_completeMaryTree_odd`,
  `Papers.arxiv_2201_09111.powerDomCount_completeMaryTree`,
  `Papers.arxiv_2201_09111.powerDomCount_completeMaryTree_even_eq_exitCount`,
  `Papers.arxiv_2201_09111.powerDomCount_completeMaryTree_odd_eq_exitCount_add_helpCount`.
- **Balanced-tree isomorphism transfer**:
  `Papers.arxiv_2201_09111.powerDomCount_of_isBalancedTree`,
  `Papers.arxiv_2201_09111.powerDomCount_balancedTree`.
- **Probability corollary**:
  `Papers.arxiv_2201_09111.card_completeMaryVert_eq_div`,
  `Papers.arxiv_2201_09111.pred_dvd_pow_succ_sub_one`,
  `Papers.arxiv_2201_09111.isProbabilityMeasure_uniformOfFinset_powersetCard_completeMaryVert`,
  `Papers.arxiv_2201_09111.uniformOfFinset_isPowerDominatingSet_completeMaryTree`,
  `Papers.arxiv_2201_09111.uniformOn_isPowerDominatingSet_completeMaryTree`,
  `Papers.arxiv_2201_09111.uniformOfFinset_isPowerDominatingSet_completeMaryTree_real`,
  `Papers.arxiv_2201_09111.uniformOfFinset_isPowerDominatingSet_completeMaryTree_recurrence`,
  `Papers.arxiv_2201_09111.uniformOfFinset_isPowerDominatingSet_completeMaryTree_prob`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2201.09111`, Section 2,
lines 433–468):
- Theorem 1 (, lines 433–464):
  `powerDomCount_completeMaryTree_even`, `powerDomCount_completeMaryTree_odd`,
  `powerDomCount_completeMaryTree`, together with `powerDomCount_of_isBalancedTree`. Note that the
  theorem holds for all `1 ≤ h`, strictly generalizing `2 ≤ h`.
- Probability Corollary (lines 466–468):
  `card_completeMaryVert_eq_div`, `uniformOfFinset_isPowerDominatingSet_completeMaryTree`,
  `uniformOn_isPowerDominatingSet_completeMaryTree`,
  `uniformOfFinset_isPowerDominatingSet_completeMaryTree_real`,
  `uniformOfFinset_isPowerDominatingSet_completeMaryTree_recurrence`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2201_09111

open SimpleGraph MeasureTheory ProbabilityTheory

/-! ### 1. Main Counting Theorem on $T_{m,h}$ (Theorem 1) -/

section MainCounting

private noncomputable def maryTypeIIBranches {m h : ℕ}
    (S : Finset (CompleteMaryVert m (h + 1))) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun i ↦ IsTypeII m h
    ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
      Set (Option (CompleteMaryVert m h)))) (Classical.decPred _) Finset.univ

private lemma mem_maryTypeIIBranches {m h : ℕ} {S : Finset (CompleteMaryVert m (h + 1))}
    {i : Fin m} :
    i ∈ maryTypeIIBranches S ↔ IsTypeII m h
      ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
        Set (Option (CompleteMaryVert m h))) := by
  simp [maryTypeIIBranches]

private lemma maryBranch_coe_eq_preimage_of_root_notMem {m h : ℕ}
    {S : Finset (CompleteMaryVert m (h + 1))} (hroot : completeMaryRoot m (h + 1) ∉ S)
    (i : Fin m) :
    ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
        Set (Option (CompleteMaryVert m h))) =
      (marySubtreeEmbed m h i) ⁻¹' (S : Set (CompleteMaryVert m (h + 1))) := by
  rw [coe_finsetOptionSomeEquiv_finsetCompleteMarySuccEquiv_snd]
  ext x
  cases x with
  | none => simp [hroot]
  | some v => simp

private lemma insert_none_maryBranch_coe_eq {m h : ℕ}
    (S : Finset (CompleteMaryVert m (h + 1))) (i : Fin m) :
    insert none ((marySubtreeEmbed m h i) ⁻¹' (S : Set (CompleteMaryVert m (h + 1)))) =
      insert none ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
        Set (Option (CompleteMaryVert m h))) := by
  rw [coe_finsetOptionSomeEquiv_finsetCompleteMarySuccEquiv_snd]
  ext x
  cases x <;> simp

/-- Even-height case of Theorem 1: for `2 ≤ m`, `1 ≤ h` even (generalizing `2 ≤ h`), and `k : ℕ`,
the number of power dominating sets of size `k` in `completeMaryTree m h` equals
`∑ l < m, bracketSum m (h - 1) l k + ∑ l ≤ m, bracketSum m (h - 1) l (k - 1)`. -/
theorem powerDomCount_completeMaryTree_even (m : ℕ) (hm : 2 ≤ m) {h : ℕ} (hh : 1 ≤ h)
    (heven : Even h) (k : ℕ) :
    (completeMaryTree m h).powerDomCount k =
      (∑ l ∈ Finset.range m, bracketSum m (h - 1) l (k : ℤ)) +
        ∑ l ∈ Finset.range (m + 1), bracketSum m (h - 1) l ((k : ℤ) - 1) := by
  classical
  cases h with
  | zero => omega
  | succ h' =>
    have hodd : Odd h' := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
    rw [Nat.add_sub_cancel, powerDomCount_def]
    have hfin : (completeMaryTree m (h' + 1)).powerDominatingSetsOfCard k =
        ((Finset.range m).biUnion fun l ↦ maryNoRootBracketFinsets m h' l (k : ℤ)) ∪
          ((Finset.range (m + 1)).biUnion fun l ↦ maryRootBracketFinsets m h' l (k : ℤ)) := by
      ext S
      simp only [mem_powerDominatingSetsOfCard, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_range, Nat.lt_succ_iff, mem_maryNoRootBracketFinsets,
        mem_maryRootBracketFinsets]
      constructor
      · rintro ⟨hS, hc⟩
        have hbr := isTypeI_or_isTypeII_branch_of_complete m h' hS
        have hcZ : (S.card : ℤ) = (k : ℤ) := congrArg Nat.cast hc
        by_cases hroot : completeMaryRoot m (h' + 1) ∈ S
        · exact Or.inr ⟨(maryTypeIIBranches S).card,
            (Finset.card_filter_le _ _).trans_eq (by simp), hroot, hcZ, hbr, rfl⟩
        · have hle : (maryTypeIIBranches S).card ≤ m :=
            (Finset.card_filter_le _ _).trans_eq (by simp)
          have hlt : (maryTypeIIBranches S).card < m := lt_of_le_of_ne hle fun heq ↦ by
            have hfilt := Finset.eq_univ_of_card (maryTypeIIBranches S) (by simpa using heq)
            have hallII : ∀ i : Fin m, IsTypeII m h' ((marySubtreeEmbed m h' i) ⁻¹' (S : Set _)) :=
              fun i ↦ by
                rw [← maryBranch_coe_eq_preimage_of_root_notMem hroot i]
                exact mem_maryTypeIIBranches.mp (hfilt ▸ Finset.mem_univ i)
            exact not_isPowerDominatingSet_completeSucc_of_forall_isTypeII hroot hallII hS
          exact Or.inl ⟨(maryTypeIIBranches S).card, hlt, hroot, hcZ, hbr, rfl⟩
      · rintro (⟨l, hl, hroot, hcZ, hbr, hcard⟩ | ⟨l, _, hroot, hcZ, hbr, _⟩)
        · have hc : S.card = k := Int.ofNat.inj hcZ
          have hne_univ : maryTypeIIBranches S ≠ Finset.univ := fun heq ↦ by
            have hcard' : (maryTypeIIBranches S).card = l := hcard
            rw [heq, Finset.card_fin] at hcard'; omega
          obtain ⟨k₀, _, hk₀⟩ := Finset.not_subset.mp fun hsub ↦
            hne_univ (Finset.eq_univ_iff_forall.mpr fun i ↦ hsub (Finset.mem_univ i))
          have hk₀_I : IsTypeI m h' ((marySubtreeEmbed m h' k₀) ⁻¹' (S : Set _)) := by
            rw [← maryBranch_coe_eq_preimage_of_root_notMem hroot k₀]
            exact (hbr k₀).resolve_right fun hII ↦ hk₀ (mem_maryTypeIIBranches.mpr hII)
          refine ⟨isPowerDominatingSet_completeSucc_of_root_notMem_of_exists_typeI hk₀_I
            fun i ↦ ?_, hc⟩
          rcases hbr i with hiI | hiII
          · exact Or.inl ((maryBranch_coe_eq_preimage_of_root_notMem hroot i) ▸ hiI)
          · have hiII' : IsTypeII m h' ((marySubtreeEmbed m h' i) ⁻¹' (S : Set _)) :=
              (maryBranch_coe_eq_preimage_of_root_notMem hroot i) ▸ hiII
            exact Or.inr ⟨hiII', mem_powerDomClosure_root_of_isTypeII_odd hm hodd hiII'⟩
        · have hc : S.card = k := Int.ofNat.inj hcZ
          refine ⟨isPowerDominatingSet_completeSucc_of_root_mem hroot fun i ↦ ?_, hc⟩
          rw [insert_none_maryBranch_coe_eq S i]
          exact (hbr i).elim IsTypeI.isPowerDominatingSet_insert
            IsTypeII.isPowerDominatingSet_insert
    have hdisj : Disjoint ((Finset.range m).biUnion fun l ↦ maryNoRootBracketFinsets m h' l (k : ℤ))
        ((Finset.range (m + 1)).biUnion fun l ↦ maryRootBracketFinsets m h' l (k : ℤ)) :=
      Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ by
        obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hS₁
        obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hS₂
        exact Finset.disjoint_left.mp
          (disjoint_maryNoRoot_maryRootBracketFinsets m h' a b (k : ℤ) (k : ℤ)) ha hb
    rw [hfin, Finset.card_union_of_disjoint hdisj,
      Finset.card_biUnion fun a _ b _ hab ↦
        pairwiseDisjoint_maryNoRootBracketFinsets m h' (k : ℤ)
          (Set.mem_univ a) (Set.mem_univ b) hab,
      Finset.card_biUnion fun a _ b _ hab ↦
        pairwiseDisjoint_maryRootBracketFinsets m h' (k : ℤ)
          (Set.mem_univ a) (Set.mem_univ b) hab]
    congr 1
    · exact Finset.sum_congr rfl fun l _ ↦ card_maryNoRootBracketFinsets m h' l (k : ℤ)
    · exact Finset.sum_congr rfl fun l _ ↦ card_maryRootBracketFinsets m h' l (k : ℤ)

/-- Odd-height case of Theorem 1: for `2 ≤ m`, `1 ≤ h` odd (generalizing `2 ≤ h`), and `k : ℕ`,
the number of power dominating sets of size `k` in `completeMaryTree m h` equals
`∑ l < 2, bracketSum m (h - 1) l k + ∑ l ≤ m, bracketSum m (h - 1) l (k - 1)`. -/
theorem powerDomCount_completeMaryTree_odd (m : ℕ) (hm : 2 ≤ m) {h : ℕ} (hh : 1 ≤ h)
    (hodd : Odd h) (k : ℕ) :
    (completeMaryTree m h).powerDomCount k =
      (∑ l ∈ Finset.range 2, bracketSum m (h - 1) l (k : ℤ)) +
        ∑ l ∈ Finset.range (m + 1), bracketSum m (h - 1) l ((k : ℤ) - 1) := by
  classical
  cases h with
  | zero => omega
  | succ h' =>
    have heven : Even h' := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
    rw [Nat.add_sub_cancel, powerDomCount_def]
    have hfin : (completeMaryTree m (h' + 1)).powerDominatingSetsOfCard k =
        ((Finset.range 2).biUnion fun l ↦ maryNoRootBracketFinsets m h' l (k : ℤ)) ∪
          ((Finset.range (m + 1)).biUnion fun l ↦ maryRootBracketFinsets m h' l (k : ℤ)) := by
      ext S
      simp only [mem_powerDominatingSetsOfCard, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_range, Nat.lt_succ_iff, mem_maryNoRootBracketFinsets,
        mem_maryRootBracketFinsets]
      constructor
      · rintro ⟨hS, hc⟩
        have hbr := isTypeI_or_isTypeII_branch_of_complete m h' hS
        have hcZ : (S.card : ℤ) = (k : ℤ) := congrArg Nat.cast hc
        by_cases hroot : completeMaryRoot m (h' + 1) ∈ S
        · exact Or.inr ⟨(maryTypeIIBranches S).card,
            (Finset.card_filter_le _ _).trans_eq (by simp), hroot, hcZ, hbr, rfl⟩
        · have hnot2 : ¬ 2 ≤ (maryTypeIIBranches S).card := fun h2 ↦
            not_isPowerDominatingSet_completeSucc_of_two_root_unobserved hroot _ h2
              (fun i hi ↦ notMem_powerDomClosure_root_of_isTypeII_even hm heven
                (by rw [← maryBranch_coe_eq_preimage_of_root_notMem hroot i]
                    exact mem_maryTypeIIBranches.mp hi)) hS
          have hle1 : (maryTypeIIBranches S).card ≤ 1 := by omega
          exact Or.inl ⟨(maryTypeIIBranches S).card, hle1, hroot, hcZ, hbr, rfl⟩
      · rintro (⟨l, hl, hroot, hcZ, hbr, hcard⟩ | ⟨l, _, hroot, hcZ, hbr, _⟩)
        · have hc : S.card = k := Int.ofNat.inj hcZ
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl with rfl | rfl
          · have h0 : (maryTypeIIBranches S).card = 0 := hcard
            have hIemp := Finset.card_eq_zero.mp h0
            have hallI : ∀ i : Fin m, IsTypeI m h' ((marySubtreeEmbed m h' i) ⁻¹' (S : Set _)) :=
              fun i ↦ by
                rw [← maryBranch_coe_eq_preimage_of_root_notMem hroot i]
                exact (hbr i).resolve_right fun hiII ↦
                  Finset.notMem_empty i (hIemp ▸ mem_maryTypeIIBranches.mpr hiII)
            exact ⟨isPowerDominatingSet_completeSucc_of_root_notMem_of_exists_typeI
              (hallI ⟨0, by omega⟩) fun j ↦ Or.inl (hallI j), hc⟩
          · have hcard' : (maryTypeIIBranches S).card = 1 := hcard
            obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard'
            have hi₀_type : IsTypeII m h' ((marySubtreeEmbed m h' i₀) ⁻¹' (S : Set _)) := by
              rw [← maryBranch_coe_eq_preimage_of_root_notMem hroot i₀]
              exact mem_maryTypeIIBranches.mp (hi₀ ▸ Finset.mem_singleton_self i₀)
            have hother : ∀ j : Fin m, j ≠ i₀ →
                IsTypeI m h' ((marySubtreeEmbed m h' j) ⁻¹' (S : Set _)) := fun j hj ↦ by
              rw [← maryBranch_coe_eq_preimage_of_root_notMem hroot j]
              exact (hbr j).resolve_right fun hjII ↦
                hj (Finset.mem_singleton.mp (hi₀ ▸ mem_maryTypeIIBranches.mpr hjII))
            exact ⟨isPowerDominatingSet_completeSucc_of_unique_unobserved hm i₀ hi₀_type hother, hc⟩
        · have hc : S.card = k := Int.ofNat.inj hcZ
          refine ⟨isPowerDominatingSet_completeSucc_of_root_mem hroot fun i ↦ ?_, hc⟩
          rw [insert_none_maryBranch_coe_eq S i]
          exact (hbr i).elim IsTypeI.isPowerDominatingSet_insert
            IsTypeII.isPowerDominatingSet_insert
    have hdisj : Disjoint ((Finset.range 2).biUnion fun l ↦ maryNoRootBracketFinsets m h' l (k : ℤ))
        ((Finset.range (m + 1)).biUnion fun l ↦ maryRootBracketFinsets m h' l (k : ℤ)) :=
      Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ by
        obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hS₁
        obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hS₂
        exact Finset.disjoint_left.mp
          (disjoint_maryNoRoot_maryRootBracketFinsets m h' a b (k : ℤ) (k : ℤ)) ha hb
    rw [hfin, Finset.card_union_of_disjoint hdisj,
      Finset.card_biUnion fun a _ b _ hab ↦
        pairwiseDisjoint_maryNoRootBracketFinsets m h' (k : ℤ)
          (Set.mem_univ a) (Set.mem_univ b) hab,
      Finset.card_biUnion fun a _ b _ hab ↦
        pairwiseDisjoint_maryRootBracketFinsets m h' (k : ℤ)
          (Set.mem_univ a) (Set.mem_univ b) hab]
    congr 1
    · exact Finset.sum_congr rfl fun l _ ↦ card_maryNoRootBracketFinsets m h' l (k : ℤ)
    · exact Finset.sum_congr rfl fun l _ ↦ card_maryRootBracketFinsets m h' l (k : ℤ)

/-- Theorem 1: for `2 ≤ m`, `1 ≤ h` (generalizing `2 ≤ h`), and `k : ℕ`,
gives the recursive bracket formula for the number $N(m,h,k)$ of power dominating sets of size `k`
in `completeMaryTree m h`. -/
theorem powerDomCount_completeMaryTree (m : ℕ) (hm : 2 ≤ m) {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    (completeMaryTree m h).powerDomCount k =
      if Even h then
        (∑ l ∈ Finset.range m, bracketSum m (h - 1) l (k : ℤ)) +
          ∑ l ∈ Finset.range (m + 1), bracketSum m (h - 1) l ((k : ℤ) - 1)
      else
        (∑ l ∈ Finset.range 2, bracketSum m (h - 1) l (k : ℤ)) +
          ∑ l ∈ Finset.range (m + 1), bracketSum m (h - 1) l ((k : ℤ) - 1) := by
  split_ifs with heven
  · exact powerDomCount_completeMaryTree_even m hm hh heven k
  · exact powerDomCount_completeMaryTree_odd m hm hh (Nat.not_even_iff_odd.mp heven) k

/-- At even positive height `h`, $N(m, h, k) = E_{m,h}^k$. -/
theorem powerDomCount_completeMaryTree_even_eq_exitCount (m : ℕ) (hm : 2 ≤ m) {h : ℕ}
    (hh : 1 ≤ h) (heven : Even h) (k : ℕ) :
    (completeMaryTree m h).powerDomCount k = exitCount m h (k : ℤ) := by
  rw [powerDomCount_completeMaryTree_even m hm hh heven k, exitCount_even m hm hh heven (k : ℤ)]

/-- At odd positive height `h`, $N(m, h, k) = E_{m,h}^k + H_{m,h}^k$. -/
theorem powerDomCount_completeMaryTree_odd_eq_exitCount_add_helpCount (m : ℕ) (hm : 2 ≤ m) {h : ℕ}
    (hh : 1 ≤ h) (hodd : Odd h) (k : ℕ) :
    (completeMaryTree m h).powerDomCount k = exitCount m h (k : ℤ) + helpCount m h (k : ℤ) := by
  rw [powerDomCount_completeMaryTree_odd m hm hh hodd k, exitCount_odd m hm hh hodd (k : ℤ),
    helpCount_odd m hm hh hodd (k : ℤ)]
  have hsum : ∑ l ∈ Finset.range 2, bracketSum m (h - 1) l (k : ℤ) =
      bracketSum m (h - 1) 0 (k : ℤ) + bracketSum m (h - 1) 1 (k : ℤ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [hsum]
  omega

end MainCounting

/-! ### 2. Isomorphism-Invariant Transfer to Balanced Trees -/

section BalancedTreeTransfer

/-- Isomorphism-invariant counting formula for any finite tree `G` balanced of height `h` (`1 ≤ h`)
with constant branching `m ≥ 2` (`SimpleGraph.IsTree.IsBalancedTree`). -/
theorem powerDomCount_of_isBalancedTree {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) {o : V} {m h : ℕ} (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hbal : hG.IsBalancedTree o h (fun _ ↦ ⟨m, by omega⟩)) (k : ℕ) :
    G.powerDomCount k =
      if Even h then
        (∑ l ∈ Finset.range m, bracketSum m (h - 1) l (k : ℤ)) +
          ∑ l ∈ Finset.range (m + 1), bracketSum m (h - 1) l ((k : ℤ) - 1)
      else
        (∑ l ∈ Finset.range 2, bracketSum m (h - 1) l (k : ℤ)) +
          ∑ l ∈ Finset.range (m + 1), bracketSum m (h - 1) l ((k : ℤ) - 1) := by
  obtain ⟨e₁⟩ := hbal.nonempty_iso_balancedTree
  obtain ⟨e₂⟩ := nonempty_iso_balancedTree_completeMaryTree m h (by omega)
  rw [SimpleGraph.Iso.powerDomCount_eq (e₁.trans e₂.symm) k,
    powerDomCount_completeMaryTree m hm hh k]

/-- Counting formula specialized to the canonical balanced tree
`SimpleGraph.balancedTree h (Function.const (Fin h) ⟨m, by omega⟩)` for `2 ≤ m`, `1 ≤ h`. -/
theorem powerDomCount_balancedTree (m : ℕ) (hm : 2 ≤ m) {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    (balancedTree h (Function.const (Fin h) ⟨m, by omega⟩)).powerDomCount k =
      if Even h then
        (∑ l ∈ Finset.range m, bracketSum m (h - 1) l (k : ℤ)) +
          ∑ l ∈ Finset.range (m + 1), bracketSum m (h - 1) l ((k : ℤ) - 1)
      else
        (∑ l ∈ Finset.range 2, bracketSum m (h - 1) l (k : ℤ)) +
          ∑ l ∈ Finset.range (m + 1), bracketSum m (h - 1) l ((k : ℤ) - 1) :=
  powerDomCount_of_isBalancedTree
    (balancedTree_isTree h (Function.const (Fin h) ⟨m, by omega⟩))
    hm hh (IsTree.isBalancedTree_balancedTree h (Function.const (Fin h) ⟨m, by omega⟩)) k

end BalancedTreeTransfer

/-! ### 3. Uniform Random Subset Probability Corollary -/

section ProbabilityCorollary

/-- Exact closed-form vertex count $|V(T_{m,h})| = (m^{h+1} - 1) / (m - 1)$ for `2 ≤ m`
(with exact divisibility `(m - 1) ∣ (m ^ (h + 1) - 1)`). -/
theorem card_completeMaryVert_eq_div {m : ℕ} (hm : 2 ≤ m) (h : ℕ) :
    Fintype.card (CompleteMaryVert m h) = (m ^ (h + 1) - 1) / (m - 1) := by
  have hm1 : 0 < m - 1 := by omega
  have hmul := mul_card_completeMaryVert m h (by omega)
  exact (Nat.div_eq_of_eq_mul_right hm1 hmul.symm).symm

/-- Exact divisibility `(m - 1) ∣ (m ^ (h + 1) - 1)` for `2 ≤ m`. -/
theorem pred_dvd_pow_succ_sub_one {m : ℕ} (hm : 2 ≤ m) (h : ℕ) :
    m - 1 ∣ m ^ (h + 1) - 1 :=
  ⟨Fintype.card (CompleteMaryVert m h), (mul_card_completeMaryVert m h (by omega)).symm⟩

private lemma filter_powersetCard_isPowerDominatingSet_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    @Finset.filter (Finset V) (fun S ↦ G.IsPowerDominatingSet (S : Set V)) (Classical.decPred _)
        ((Finset.univ : Finset V).powersetCard k) =
      G.powerDominatingSetsOfCard k := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    SimpleGraph.mem_powerDominatingSetsOfCard]
  exact and_comm

/-- When `k ≤ (m ^ (h + 1) - 1) / (m - 1)`, the uniform distribution on $k$-element vertex subsets
of `completeMaryTree m h` is a genuine probability measure. -/
theorem isProbabilityMeasure_uniformOfFinset_powersetCard_completeMaryVert {m : ℕ} (hm : 2 ≤ m)
    (h k : ℕ) (hk : k ≤ (m ^ (h + 1) - 1) / (m - 1))
    [MeasurableSpace (Finset (CompleteMaryVert m h))]
    [MeasurableSingletonClass (Finset (CompleteMaryVert m h))] :
    IsProbabilityMeasure
      (Measure.uniformOfFinset ((Finset.univ : Finset (CompleteMaryVert m h)).powersetCard k)) := by
  have hne : ((Finset.univ : Finset (CompleteMaryVert m h)).powersetCard k).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ,
      card_completeMaryVert_eq_div hm h]
    exact Nat.choose_pos hk
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  have hpos : (((Finset.univ : Finset (CompleteMaryVert m h)).powersetCard k).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hne.card_pos.ne'
  exact ENNReal.div_self hpos (ENNReal.natCast_ne_top _)

/-- Probability Corollary (`ℝ≥0∞` form): under `Measure.uniformOfFinset` on $k$-element subsets of
`completeMaryTree m h` (`2 ≤ m`), the measure of power dominating sets equals
`N(m, h, k) / ((m ^ (h + 1) - 1) / (m - 1)).choose k`. -/
theorem uniformOfFinset_isPowerDominatingSet_completeMaryTree {m : ℕ} (hm : 2 ≤ m) (h k : ℕ)
    [MeasurableSpace (Finset (CompleteMaryVert m h))]
    [MeasurableSingletonClass (Finset (CompleteMaryVert m h))] :
    Measure.uniformOfFinset ((Finset.univ : Finset (CompleteMaryVert m h)).powersetCard k)
        {S : Finset (CompleteMaryVert m h) |
          (completeMaryTree m h).IsPowerDominatingSet (S : Set (CompleteMaryVert m h))} =
      ((completeMaryTree m h).powerDomCount k : ℝ≥0∞) /
        ((((m ^ (h + 1) - 1) / (m - 1)).choose k : ℕ) : ℝ≥0∞) := by
  classical
  rw [Measure.uniformOfFinset_apply, Finset.card_powersetCard, Finset.card_univ,
    card_completeMaryVert_eq_div hm h]
  congr 2
  rw [powerDomCount_def, ← filter_powersetCard_isPowerDominatingSet_eq]
  congr 1

/-- Probability Corollary in conditional-counting `ProbabilityTheory.uniformOn` form (bridged via
`Finset.uniformOn_coe_finset_eq_uniformOfFinset`). -/
theorem uniformOn_isPowerDominatingSet_completeMaryTree {m : ℕ} (hm : 2 ≤ m) (h k : ℕ)
    [MeasurableSpace (Finset (CompleteMaryVert m h))]
    [MeasurableSingletonClass (Finset (CompleteMaryVert m h))] :
    uniformOn
        (((Finset.univ : Finset (CompleteMaryVert m h)).powersetCard k :
          Finset (Finset (CompleteMaryVert m h))) : Set (Finset (CompleteMaryVert m h)))
        {S : Finset (CompleteMaryVert m h) |
          (completeMaryTree m h).IsPowerDominatingSet (S : Set (CompleteMaryVert m h))} =
      ((completeMaryTree m h).powerDomCount k : ℝ≥0∞) /
        ((((m ^ (h + 1) - 1) / (m - 1)).choose k : ℕ) : ℝ≥0∞) := by
  rw [Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  exact uniformOfFinset_isPowerDominatingSet_completeMaryTree hm h k

/-- Probability Corollary (`ℝ`-valued `.real` form): the real-valued `Measure.uniformOfFinset`
measure of power dominating sets of size `k` in `completeMaryTree m h` equals
`N(m, h, k) / ((m ^ (h + 1) - 1) / (m - 1)).choose k`. -/
theorem uniformOfFinset_isPowerDominatingSet_completeMaryTree_real {m : ℕ} (hm : 2 ≤ m)
    (h k : ℕ)
    [MeasurableSpace (Finset (CompleteMaryVert m h))]
    [MeasurableSingletonClass (Finset (CompleteMaryVert m h))] :
    (Measure.uniformOfFinset ((Finset.univ : Finset (CompleteMaryVert m h)).powersetCard k)).real
        {S : Finset (CompleteMaryVert m h) |
          (completeMaryTree m h).IsPowerDominatingSet (S : Set (CompleteMaryVert m h))} =
      ((completeMaryTree m h).powerDomCount k : ℝ) /
        ((((m ^ (h + 1) - 1) / (m - 1)).choose k : ℕ) : ℝ) := by
  rw [measureReal_def, uniformOfFinset_isPowerDominatingSet_completeMaryTree hm h k,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Combined recursive form of the Probability Corollary for `2 ≤ m` and `1 ≤ h`, substituting
Theorem 1 directly into the real-valued probability formula. -/
theorem uniformOfFinset_isPowerDominatingSet_completeMaryTree_recurrence {m : ℕ} (hm : 2 ≤ m)
    {h : ℕ} (hh : 1 ≤ h) (k : ℕ)
    [MeasurableSpace (Finset (CompleteMaryVert m h))]
    [MeasurableSingletonClass (Finset (CompleteMaryVert m h))] :
    (Measure.uniformOfFinset ((Finset.univ : Finset (CompleteMaryVert m h)).powersetCard k)).real
        {S : Finset (CompleteMaryVert m h) |
          (completeMaryTree m h).IsPowerDominatingSet (S : Set (CompleteMaryVert m h))} =
      ((if Even h then
          (∑ l ∈ Finset.range m, bracketSum m (h - 1) l (k : ℤ)) +
            ∑ l ∈ Finset.range (m + 1), bracketSum m (h - 1) l ((k : ℤ) - 1)
        else
          (∑ l ∈ Finset.range 2, bracketSum m (h - 1) l (k : ℤ)) +
            ∑ l ∈ Finset.range (m + 1), bracketSum m (h - 1) l ((k : ℤ) - 1) : ℕ) : ℝ) /
        ((((m ^ (h + 1) - 1) / (m - 1)).choose k : ℕ) : ℝ) := by
  rw [uniformOfFinset_isPowerDominatingSet_completeMaryTree_real hm h k,
    powerDomCount_completeMaryTree m hm hh k]

/-- Non-degenerate domain certificate for the Probability Corollary (`2 ≤ m`, `1 ≤ h`, and
`k ≤ (m ^ (h + 1) - 1) / (m - 1)`): the uniform distribution on `k`-subsets is a genuine
probability measure, the binomial denominator is strictly positive, and the event probability equals
the recursive formula. -/
theorem uniformOfFinset_isPowerDominatingSet_completeMaryTree_prob {m : ℕ} (hm : 2 ≤ m)
    {h : ℕ} (hh : 1 ≤ h) (k : ℕ) (hk : k ≤ (m ^ (h + 1) - 1) / (m - 1))
    [MeasurableSpace (Finset (CompleteMaryVert m h))]
    [MeasurableSingletonClass (Finset (CompleteMaryVert m h))] :
    IsProbabilityMeasure
        (Measure.uniformOfFinset
          ((Finset.univ : Finset (CompleteMaryVert m h)).powersetCard k)) ∧
      (0 : ℝ) < ((((m ^ (h + 1) - 1) / (m - 1)).choose k : ℕ) : ℝ) ∧
      (Measure.uniformOfFinset
          ((Finset.univ : Finset (CompleteMaryVert m h)).powersetCard k)).real
        {S : Finset (CompleteMaryVert m h) |
          (completeMaryTree m h).IsPowerDominatingSet (S : Set (CompleteMaryVert m h))} =
      ((if Even h then
          (∑ l ∈ Finset.range m, bracketSum m (h - 1) l (k : ℤ)) +
            ∑ l ∈ Finset.range (m + 1), bracketSum m (h - 1) l ((k : ℤ) - 1)
        else
          (∑ l ∈ Finset.range 2, bracketSum m (h - 1) l (k : ℤ)) +
            ∑ l ∈ Finset.range (m + 1), bracketSum m (h - 1) l ((k : ℤ) - 1) : ℕ) : ℝ) /
        ((((m ^ (h + 1) - 1) / (m - 1)).choose k : ℕ) : ℝ) :=
  ⟨isProbabilityMeasure_uniformOfFinset_powersetCard_completeMaryVert hm h k hk,
    Nat.cast_pos.mpr (Nat.choose_pos hk),
    uniformOfFinset_isPowerDominatingSet_completeMaryTree_recurrence hm hh k⟩

end ProbabilityCorollary

end Papers.arxiv_2201_09111
