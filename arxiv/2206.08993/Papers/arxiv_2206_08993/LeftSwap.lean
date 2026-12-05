module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianping Pan, Tianyi Yu, "A Bijection
   Between K-Kohnert Diagrams and Reverse Set-Valued Tableaux", arXiv:2206.08993,
   https://arxiv.org/abs/2206.08993, DOI: https://doi.org/10.37236/11434. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08993.BruhatOrder
public import Papers.arxiv_2206_08993.DiagramPairEmbedding
import PaperLib.Combinatorics.KeyPolynomial.DiagramOfTableau
import PaperLib.Combinatorics.KeyPolynomial.KohnertThread
import PaperLib.Combinatorics.KeyPolynomial.QuasiKeyBijection

/-!
# Left-Swap Order and Equivalence with the Bruhat Order

This module formalizes Subsection 4.2 (*Left swap order*,
`main.tex`, lines 1371–1569) of Jianping Pan and Tianyi Yu,
*A bijection between $K$-Kohnert diagrams and reverse set-valued tableaux* (`arXiv:2206.08993`).

Using upstream `KeyPolynomial.IsLeftSwap`, we establish Assaf's skyline inclusion characterization,
the single-element drop/lift behavior of $m(\alpha, S)$ and $M(\alpha, S)$,
left-swap reachability $M(\alpha, S) \preceq \alpha$, column-`0`
peel invariance on equal-support pairs, equivalence of the left-swap and
Bruhat orders, and the five-way inclusion characterization across
$\mathrm{KD}$, $\mathrm{KKD}$, $\mathrm{RSSYT}$, and $\mathrm{RSVT}$.

## Main declarations

- `kohnertDiagrams_subset_of_isLeftSwap`, `skylineDiagram_mem_kohnertDiagrams_iff_isLeftSwap`:
  left-swap inclusion and skyline criterion.
- `compMinAboveOpt_drop`, `compMaxBelowOpt_lift`, `compMaxBelow_lift`: single-element drop/lift
  formulas for $m(\alpha, S)$ and $M(\alpha, S)$.
- `isLeftSwap_compMaxBelow`: $M(\alpha, S) \preceq \alpha$.
- `compBruhatLe_peelComp_iff`, `isLeftSwap_peelComp_iff`: peel invariance on equal-support pairs.
- `isLeftSwap_iff_compBruhatLe`: `IsLeftSwap α γ ↔ CompBruhatLe γ α`.
- `compBruhatLe_tfae`: five-way equivalence between `CompBruhatLe γ α` and inclusions of
  `kohnertDiagrams`, `kKohnertDiagrams`, `rssytOfComp`, and `rsvtOfComp`.

## Source correspondence

Complete coverage of Subsection 4.2 (`\label{subsection.left.swap}`, lines 1371–1569) of
`main.tex` inside `namespace Papers.arxiv_2206_08993`:
- `\label{left_swap_inclusion}` (lines 1380–1388): `KeyPolynomial.IsLeftSwap`,
  `kohnertDiagrams_subset_of_isLeftSwap`, `skylineDiagram_mem_kohnertDiagrams_iff_isLeftSwap`.
- `\label{L: Lift M}` (lines 1397–1440): `compMinAboveOpt_drop`, `compMaxBelowOpt_lift`,
  `compMaxBelow_lift`.
- `\label{L: M and left swap}` (lines 1447–1473): `isLeftSwap_compMaxBelow`.
- `\label{L: bar order}` (lines 1478–1492): `compBruhatLe_peelComp_iff`, `isLeftSwap_peelComp_iff`.
- `\label{left_swap_equiv}` (lines 1497–1543): `isLeftSwap_iff_compBruhatLe`.
- `\label{C: KD RSVT order}` (lines 1549–1569): `compBruhatLe_tfae`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_08993

open KeyPolynomial

/-! ### Left-Swap Inclusion of Kohnert Diagrams -/

section LeftSwapInclusion

variable {n : ℕ}

/-- If `IsLeftSwap α γ`, then `kohnertDiagrams γ ⊆ kohnertDiagrams α`. -/
theorem kohnertDiagrams_subset_of_isLeftSwap {α γ : Fin n → ℕ} (h : IsLeftSwap α γ) :
    kohnertDiagrams γ ⊆ kohnertDiagrams α := fun _ hD ↦
  mem_kohnertDiagrams_iff.mpr
    ((kohnertReach_skylineDiagram_of_isLeftSwap h).trans (mem_kohnertDiagrams_iff.mp hD))

/-- Left-swap characterization of skyline diagrams belonging to `kohnertDiagrams α`. -/
theorem skylineDiagram_mem_kohnertDiagrams_iff_isLeftSwap {α γ : Fin n → ℕ} :
    skylineDiagram γ ∈ kohnertDiagrams α ↔ IsLeftSwap α γ := by
  constructor
  · intro hmem
    have htl := mem_lswap_iff.mp (threadLenAt_mem_lswap hmem)
    have hreach := mem_kohnertDiagrams_iff.mp hmem
    have hsup : Finset.univ.sup γ ≤ Finset.univ.sup α := by
      refine Finset.sup_le fun r _ ↦ ?_
      by_cases hγ : γ r = 0
      · simp [hγ]
      · have hp : (r, γ r - 1) ∈ skylineDiagram γ := mem_skylineDiagram_iff.mpr (by omega)
        have hlt := hreach.maxCol_le (fun _ hq ↦ mem_skylineDiagram_col_lt_sup hq) _ hp
        dsimp only at hlt; omega
    have hsky : threadLenAt (skylineDiagram γ) (Finset.univ.sup α) 0 = γ := by
      rw [threadLenAt_skylineDiagram γ hsup 0]
      ext r; split_ifs with hr <;> omega
    rwa [hsky] at htl
  · intro h
    exact kohnertDiagrams_subset_of_isLeftSwap h (skylineDiagram_mem_kohnertDiagrams γ)

end LeftSwapInclusion

/-! ### Dropping $m(\alpha, S)$ and Lifting $M(\alpha, S)$ -/

section DropLift

variable {n : ℕ}

private lemma minAboveState_second_eq_after {α : Fin n → ℕ} {S : Finset (Fin n)} {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) {j : Fin n} (hj : j.1 < m₁) :
    (minAboveState α S m₂).2 j = (minAboveState α S m₁).2 j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simp
  | succ d ih =>
    have hrec := ih (Nat.le_add_right m₁ d)
    by_cases hlt : m₁ + d < n
    · rw [← Nat.add_assoc, minAboveState_succ α S hlt]
      set i : Fin n := ⟨m₁ + d, hlt⟩
      have hne : j ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp only [i] at this; omega
      by_cases hiS : i ∈ S
      · rw [minAboveStep_mem hiS]
        cases (if 0 < α i then bagInsert (α i) (minAboveState α S (m₁ + d)).1
          else (minAboveState α S (m₁ + d)).1) with
        | nil => exact hrec
        | cons _ _ => dsimp only; rw [Function.update_of_ne hne]; exact hrec
      · rw [minAboveStep_notMem hiS]; exact hrec
    · rw [← Nat.add_assoc, minAboveState_succ_of_not_lt _ _ hlt]; exact hrec

private lemma minAboveState_eq_of_eq_prefix {α : Fin n → ℕ} {S S' : Finset (Fin n)} {m : ℕ}
    (hpre : ∀ j : Fin n, j.1 < m → (j ∈ S ↔ j ∈ S')) :
    minAboveState α S' m = minAboveState α S m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases hm : m < n
    · rw [minAboveState_succ α S' hm, minAboveState_succ α S hm,
        ih (fun j hj ↦ hpre j (lt_trans hj (Nat.lt_succ_self m)))]
      have hmS : (⟨m, hm⟩ : Fin n) ∈ S' ↔ (⟨m, hm⟩ : Fin n) ∈ S :=
        (hpre ⟨m, hm⟩ (Nat.lt_succ_self m)).symm
      by_cases hS : (⟨m, hm⟩ : Fin n) ∈ S
      · rw [minAboveStep_mem hS, minAboveStep_mem (hmS.mpr hS)]
      · rw [minAboveStep_notMem hS, minAboveStep_notMem (mt hmS.mp hS)]
    · rw [minAboveState_succ_of_not_lt _ _ hm, minAboveState_succ_of_not_lt _ _ hm]
      exact ih (fun j hj ↦ hpre j (lt_trans hj (Nat.lt_succ_self m)))

private lemma minAboveState_bag_nonempty_of_prefix_lt {α : Fin n → ℕ} {S : Finset (Fin n)}
    {g : Fin n} (hcnt : (S.filter (· ≤ g)).card < ((compSupport α).filter (· ≤ g)).card) :
    (minAboveState α S (g.1 + 1)).1 ≠ [] := by
  intro hemp
  have hdebt := (minAboveState_invariants α S (g.1 + 1)).2.2.1 0
  rw [hemp, List.countP_nil] at hdebt
  have hadd := greedyMatchDebt_add_card_lt (compSupport α) S (Nat.succ_le_of_lt g.2)
  have hcomp_eq : (Finset.univ.filter fun r : Fin n ↦ 0 < α r) = compSupport α := rfl
  rw [hcomp_eq] at hdebt
  rw [← hdebt, Nat.zero_add] at hadd
  have hlt1 : (S.filter fun x : Fin n ↦ x.1 < g.1 + 1) = S.filter (· ≤ g) :=
    Finset.filter_congr fun x _ ↦ by simp only [Fin.le_iff_val_le_val]; omega
  have hlt2 : ((compSupport α).filter fun x : Fin n ↦ x.1 < g.1 + 1) =
      (compSupport α).filter (· ≤ g) :=
    Finset.filter_congr fun x _ ↦ by simp only [Fin.le_iff_val_le_val]; omega
  have hsub := Finset.card_le_card (Finset.filter_subset_filter (fun x : Fin n ↦ x.1 < g.1 + 1)
    (greedyMatch_subset (compSupport α) S))
  change ((greedyMatch (compSupport α) S).filter fun x : Fin n ↦ x.1 < g.1 + 1).card =
      ((compSupport α).filter fun x : Fin n ↦ x.1 < g.1 + 1).card at hadd
  have hc1 := congrArg Finset.card hlt1
  have hc2 := congrArg Finset.card hlt2
  omega

/-- Dual dropping theorem for `compMinAboveOpt` ($m(\alpha, S)$): if `compMinAboveOpt α S = some σ`,
`g ∉ S`, and `|(S).filter (· ≤ g)| < |(compSupport α).filter (· ≤ g)|`, then there exists `s ∈ S`
with `g < s` and `0 < σ s` such that
`compMinAboveOpt α (insert g (S.erase s)) = some (σ ∘ Equiv.swap g s)`. -/
theorem compMinAboveOpt_drop {α σ : Fin n → ℕ} {S : Finset (Fin n)} {g : Fin n}
    (hg : g ∉ S) (hcnt : (S.filter (· ≤ g)).card < ((compSupport α).filter (· ≤ g)).card)
    (hσ : compMinAboveOpt α S = some σ) :
    ∃ s ∈ S, g < s ∧ 0 < σ s ∧
      compMinAboveOpt α (insert g (S.erase s)) = some (σ ∘ Equiv.swap g s) := by
  classical
  have ⟨hbag_end, hσ_end⟩ := compMinAboveOpt_eq_some_iff.mp hσ
  have hne_g : (minAboveState α S (g.1 + 1)).1 ≠ [] :=
    minAboveState_bag_nonempty_of_prefix_lt hcnt
  cases hbag_g : (minAboveState α S (g.1 + 1)).1 with
  | nil => exact absurd hbag_g hne_g
  | cons x rest =>
    have hx_pos : 0 < x :=
      (minAboveState_invariants α S (g.1 + 1)).2.1 x (hbag_g ▸ List.mem_cons_self)
    have hpre_g : ∀ j : Fin n, j.1 < g.1 → (j ∈ S ↔ j ∈ insert g S) := fun j hj ↦ by
      simp only [Finset.mem_insert]
      exact ⟨Or.inr, fun h ↦ h.elim (fun heq ↦ absurd (congrArg Fin.val heq) (by omega)) id⟩
    have hst_g : minAboveState α (insert g S) g.1 = minAboveState α S g.1 :=
      minAboveState_eq_of_eq_prefix hpre_g
    have hst_g_succ : minAboveState α (insert g S) (g.1 + 1) =
        (rest, Function.update (minAboveState α S g.1).2 g x) := by
      rw [minAboveState_succ α (insert g S) g.2, hst_g,
        minAboveStep_mem (Finset.mem_insert_self g S)]
      have hS_step : (minAboveState α S (g.1 + 1)).1 =
          if 0 < α g then bagInsert (α g) (minAboveState α S g.1).1
          else (minAboveState α S g.1).1 := by
        rw [minAboveState_succ α S g.2, minAboveStep_notMem hg]
      rw [← hS_step, hbag_g]
    have hst_g_2 : (minAboveState α S (g.1 + 1)).2 = (minAboveState α S g.1).2 := by
      rw [minAboveState_succ α S g.2, minAboveStep_notMem hg]
    let B : Finset ℕ := (Finset.Icc (g.1 + 1) n).filter fun k ↦
      ¬ ((minAboveState α S k).1.Perm (x :: (minAboveState α (insert g S) k).1) ∧
        (minAboveState α (insert g S) k).2 = Function.update (minAboveState α S k).2 g x)
    have hBn : n ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, fun h ↦ by
      have h1 := h.1; rw [hbag_end] at h1; cases List.Perm.nil_eq h1⟩
    let k₀ := B.min' ⟨n, hBn⟩
    have hk₀_mem := Finset.mem_filter.mp (Finset.min'_mem B ⟨n, hBn⟩)
    have hk₀_ge : g.1 + 1 ≤ k₀ := (Finset.mem_Icc.mp hk₀_mem.1).1
    have hk₀_le : k₀ ≤ n := (Finset.mem_Icc.mp hk₀_mem.1).2
    have hk₀_not : ¬ ((minAboveState α S k₀).1.Perm (x :: (minAboveState α (insert g S) k₀).1) ∧
        (minAboveState α (insert g S) k₀).2 = Function.update (minAboveState α S k₀).2 g x) :=
      hk₀_mem.2
    have hk₀_gt : g.1 + 1 < k₀ := by
      rcases hk₀_ge.eq_or_lt with heq | hlt
      · exfalso; apply hk₀_not; rw [← heq, hbag_g, hst_g_succ, hst_g_2]
        exact ⟨List.Perm.refl _, rfl⟩
      · exact hlt
    let m := k₀ - 1
    have hm_ge : g.1 + 1 ≤ m := by omega
    have hm_lt : m < n := by omega
    have hm_not_B : m ∉ B := fun hmem ↦ not_le_of_gt (by omega : m < k₀) (Finset.min'_le B m hmem)
    have hm_inv : (minAboveState α S m).1.Perm (x :: (minAboveState α (insert g S) m).1) ∧
        (minAboveState α (insert g S) m).2 = Function.update (minAboveState α S m).2 g x := by
      by_contra hnot
      exact hm_not_B (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_ge, hm_lt.le⟩, hnot⟩)
    let s : Fin n := ⟨m, hm_lt⟩
    have hgs : g < s := Fin.lt_def.mpr (by dsimp only [s]; omega)
    have hk₀_eq : k₀ = m + 1 := by omega
    have hm1_not : ¬ ((minAboveState α S (m + 1)).1.Perm
          (x :: (minAboveState α (insert g S) (m + 1)).1) ∧
        (minAboveState α (insert g S) (m + 1)).2 =
          Function.update (minAboveState α S (m + 1)).2 g x) :=
      hk₀_eq ▸ hk₀_not
    have hsS : s ∈ S := by
      by_contra hs_not
      have hs_not' : s ∉ insert g S := by simp [hs_not, hgs.ne']
      apply hm1_not
      rw [minAboveState_succ α S hm_lt, minAboveState_succ α (insert g S) hm_lt,
        minAboveStep_notMem hs_not, minAboveStep_notMem hs_not']
      refine ⟨?_, hm_inv.2⟩
      by_cases hα : 0 < α s
      · simp only [hα, ↓reduceIte]
        exact (perm_bagInsert _ _).trans ((List.Perm.cons _ hm_inv.1).trans
          ((List.Perm.swap _ _ _).trans (List.Perm.cons x (perm_bagInsert _ _).symm)))
      · simp only [hα, ↓reduceIte]; exact hm_inv.1
    let bag₁ := if 0 < α s then bagInsert (α s) (minAboveState α S m).1
      else (minAboveState α S m).1
    let bag₁' := if 0 < α s then bagInsert (α s) (minAboveState α (insert g S) m).1
      else (minAboveState α (insert g S) m).1
    have hsort₁ : bag₁.SortedGE := by
      dsimp only [bag₁]; split_ifs
      · exact sortedGE_bagInsert (minAboveState_invariants α S m).1
      · exact (minAboveState_invariants α S m).1
    have hsort₁' : bag₁'.SortedGE := by
      dsimp only [bag₁']; split_ifs
      · exact sortedGE_bagInsert (minAboveState_invariants α (insert g S) m).1
      · exact (minAboveState_invariants α (insert g S) m).1
    have hperm₁ : bag₁.Perm (x :: bag₁') := by
      dsimp only [bag₁, bag₁']; split_ifs
      · exact (perm_bagInsert _ _).trans ((List.Perm.cons _ hm_inv.1).trans
          ((List.Perm.swap _ _ _).trans (List.Perm.cons x (perm_bagInsert _ _).symm)))
      · exact hm_inv.1
    have hbag₁_le_x : ∀ y ∈ bag₁', y ≤ x := by
      by_contra hnot_le; push Not at hnot_le
      cases hbag₁'_c : bag₁' with
      | nil => rw [hbag₁'_c] at hnot_le; simp at hnot_le
      | cons y ys =>
        rw [hbag₁'_c] at hnot_le hsort₁'
        have hy_gt : x < y := by
          rcases hnot_le with ⟨z, hz, hxz⟩
          rcases List.mem_cons.mp hz with rfl | hzs
          · exact hxz
          · exact lt_of_lt_of_le hxz ((List.sortedGE_cons.mp hsort₁').1 z hzs)
        have hbag₁_eq : bag₁ = bagInsert x (y :: ys) :=
          (hperm₁.trans (by rw [hbag₁'_c]; exact (perm_bagInsert x (y :: ys)).symm)).eq_of_sortedGE
            hsort₁ (sortedGE_bagInsert hsort₁')
        have hbag₁_cons : bag₁ = y :: bagInsert x ys := by
          rw [hbag₁_eq, bagInsert_cons, ite_eq_right (by omega)]
        apply hm1_not
        have hstep_S : minAboveState α S (m + 1) =
            (bagInsert x ys, Function.update (minAboveState α S m).2 s y) := by
          rw [minAboveState_succ α S hm_lt, minAboveStep_mem hsS]
          have hb : (if 0 < α s then bagInsert (α s) (minAboveState α S m).1
              else (minAboveState α S m).1) = y :: bagInsert x ys := hbag₁_cons
          simp [hb]
        have hstep_S' : minAboveState α (insert g S) (m + 1) =
            (ys, Function.update (minAboveState α (insert g S) m).2 s y) := by
          rw [minAboveState_succ α (insert g S) hm_lt,
            minAboveStep_mem (Finset.mem_insert_of_mem hsS)]
          have hb : (if 0 < α s then bagInsert (α s) (minAboveState α (insert g S) m).1
              else (minAboveState α (insert g S) m).1) = y :: ys := hbag₁'_c
          simp [hb]
        rw [hstep_S, hstep_S']
        refine ⟨perm_bagInsert x ys, ?_⟩
        rw [hm_inv.2]; ext j
        by_cases hjg : j = g
        · subst hjg; simp [Function.update_of_ne hgs.ne]
        · by_cases hjs : j = s
          · subst hjs; simp [Function.update_of_ne hgs.ne']
          · simp [hjg, hjs]
    have hbag₁_eq : bag₁ = x :: bag₁' := by
      refine hperm₁.eq_of_sortedGE hsort₁ ?_
      rw [List.sortedGE_cons]; exact ⟨hbag₁_le_x, hsort₁'⟩
    let S' := insert g (S.erase s)
    have hS'_eq_pre : minAboveState α S' m = minAboveState α (insert g S) m := by
      refine minAboveState_eq_of_eq_prefix fun j hj ↦ ?_
      simp only [S', Finset.mem_insert, Finset.mem_erase]
      have hjs : j ≠ s := fun h ↦ by subst h; dsimp only [s] at hj; omega
      by_cases hjg : j = g <;> simp [hjg, hjs]
    have hS_succ : minAboveState α S (m + 1) =
        (bag₁', Function.update (minAboveState α S m).2 s x) := by
      rw [minAboveState_succ α S hm_lt, minAboveStep_mem hsS]
      have hb : (if 0 < α s then bagInsert (α s) (minAboveState α S m).1
          else (minAboveState α S m).1) = x :: bag₁' := hbag₁_eq
      simp [hb]
    have hs_not_S' : s ∉ S' := by simp [S', hgs.ne']
    have hS'_succ : minAboveState α S' (m + 1) =
        (bag₁', Function.update (minAboveState α S m).2 g x) := by
      rw [minAboveState_succ α S' hm_lt, minAboveStep_notMem hs_not_S', hS'_eq_pre, hm_inv.2]
    have htail : ∀ k : ℕ, m + 1 ≤ k →
        (minAboveState α S' k).1 = (minAboveState α S k).1 ∧
        (minAboveState α S' k).2 = (minAboveState α S k).2 ∘ Equiv.swap g s := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction d with
      | zero =>
        rw [Nat.add_zero, hS'_succ, hS_succ]
        refine ⟨rfl, ?_⟩
        have hg_zero : (minAboveState α S m).2 g = 0 := by
          rw [minAboveState_second_eq_after (by omega : g.1 + 1 ≤ m) (Nat.lt_succ_self g.1),
            hst_g_2]
          exact (minAboveState_invariants α S g.1).2.2.2.1 g le_rfl
        have hs_zero : (minAboveState α S m).2 s = 0 :=
          (minAboveState_invariants α S m).2.2.2.1 s (by dsimp only [s]; exact le_rfl)
        ext j
        by_cases hjg : j = g
        · subst hjg
          simp only [Function.comp_apply, Equiv.swap_apply_left, Function.update_self]
        · by_cases hjs : j = s
          · subst hjs
            simp only [Function.comp_apply, Equiv.swap_apply_right]
            rw [Function.update_of_ne hgs.ne', Function.update_of_ne hgs.ne, hg_zero, hs_zero]
          · simp [hjg, hjs, Equiv.swap_apply_of_ne_of_ne hjg hjs]
      | succ d ih =>
        obtain ⟨ih_bag, ih_fn⟩ := ih (Nat.le_add_right (m + 1) d)
        by_cases hkn : m + 1 + d < n
        · let i : Fin n := ⟨m + 1 + d, hkn⟩
          have his : s < i := Fin.lt_def.mpr (by dsimp only [s, i]; omega)
          have hig : g < i := lt_trans hgs his
          have hiS'_iff : i ∈ S' ↔ i ∈ S := by
            simp [S', Finset.mem_insert, Finset.mem_erase, hig.ne', his.ne']
          rw [← Nat.add_assoc, minAboveState_succ α S' hkn, minAboveState_succ α S hkn]
          by_cases hiS : i ∈ S
          · rw [minAboveStep_mem (hiS'_iff.mpr hiS), minAboveStep_mem hiS, ih_bag, ih_fn]
            cases (if 0 < α i then bagInsert (α i) (minAboveState α S (m + 1 + d)).1
              else (minAboveState α S (m + 1 + d)).1) with
            | nil => exact ⟨rfl, rfl⟩
            | cons v rest' =>
              refine ⟨rfl, ?_⟩
              ext j
              by_cases hji : j = i
              · subst hji; simp [Equiv.swap_apply_of_ne_of_ne hig.ne' his.ne']
              · by_cases hjg : j = g
                · subst hjg
                  simp [Function.update_of_ne hig.ne, Function.update_of_ne his.ne]
                · by_cases hjs : j = s
                  · subst hjs
                    simp [Function.update_of_ne his.ne, Function.update_of_ne hig.ne]
                  · simp [hji, Function.update_of_ne, Equiv.swap_apply_of_ne_of_ne hjg hjs]
          · rw [minAboveStep_notMem (mt hiS'_iff.mp hiS), minAboveStep_notMem hiS, ih_bag, ih_fn]
            exact ⟨rfl, rfl⟩
        · rw [← Nat.add_assoc, minAboveState_succ_of_not_lt _ _ hkn,
            minAboveState_succ_of_not_lt _ _ hkn]
          exact ⟨ih_bag, ih_fn⟩
    obtain ⟨hbag'_end, hfn'_end⟩ := htail n (by omega)
    refine ⟨s, hsS, hgs, ?_, compMinAboveOpt_eq_some_iff.mpr
      ⟨hbag'_end.trans hbag_end, hfn'_end.trans (congrArg (· ∘ Equiv.swap g s) hσ_end)⟩⟩
    rw [← hσ_end, minAboveState_second_eq_after (by omega : m + 1 ≤ n)
      (by dsimp only [s]; omega)]
    have hS_at_s : (minAboveState α S (m + 1)).2 s = x := by
      rw [hS_succ]; exact Function.update_self s x (minAboveState α S m).2
    rw [hS_at_s]; exact hx_pos

/-- Single-element lifting property for `compMaxBelowOpt`: if `compMaxBelowOpt α S = some M`,
`g ∉ S`, and `(S.filter (g ≤ ·)).card < ((compSupport α).filter (g ≤ ·)).card`, then there
exists `s ∈ S` with `s < g` and `M g < M s` such that
`compMaxBelowOpt α (insert g (S.erase s)) = some (M ∘ Equiv.swap s g)`. -/
theorem compMaxBelowOpt_lift {α M : Fin n → ℕ} {S : Finset (Fin n)} {g : Fin n}
    (hM : compMaxBelowOpt α S = some M)
    (hg : g ∉ S) (hcnt : (S.filter (g ≤ ·)).card < ((compSupport α).filter (g ≤ ·)).card) :
    ∃ s ∈ S, s < g ∧ M g < M s ∧
      compMaxBelowOpt α (insert g (S.erase s)) = some (M ∘ Equiv.swap s g) := by
  have hg_not_rev : Fin.rev g ∉ S.image Fin.rev := fun h ↦ by
    rcases Finset.mem_image.mp h with ⟨a, ha, ha_eq⟩; exact hg ((Fin.rev_injective ha_eq) ▸ ha)
  have hcnt_rev : ((S.image Fin.rev).filter (· ≤ Fin.rev g)).card <
      ((compSupport (α ∘ Fin.rev)).filter (· ≤ Fin.rev g)).card := by
    have hmap : ∀ A : Finset (Fin n),
        ((A.image Fin.rev).filter (· ≤ Fin.rev g)).card = (A.filter (g ≤ ·)).card := fun A ↦ by
      have h1 : (A.image Fin.rev).filter (· ≤ Fin.rev g) = (A.filter (g ≤ ·)).image Fin.rev := by
        ext x; simp only [Finset.mem_filter, Finset.mem_image]
        exact ⟨by rintro ⟨⟨a, ha, rfl⟩, hle⟩; exact ⟨a, ⟨ha, Fin.rev_le_rev.mp hle⟩, rfl⟩,
          by rintro ⟨a, ⟨ha, hle⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, Fin.rev_le_rev.mpr hle⟩⟩
      rw [h1, Finset.card_image_of_injective _ Fin.rev_injective]
    rw [compSupport_comp_rev, hmap S, hmap (compSupport α)]
    exact hcnt
  obtain ⟨s', hs'_img, hgs', hpos', hdrop⟩ :=
    compMinAboveOpt_drop hg_not_rev hcnt_rev (compMaxBelowOpt_eq_some_iff.mp hM)
  rcases Finset.mem_image.mp hs'_img with ⟨s, hsS, rfl⟩
  have hsg : s < g := Fin.rev_lt_rev.mp hgs'
  have hMg : M g = 0 := by
    by_contra hne
    exact hg ((compMaxBelowOpt_spec hM).2.1 (mem_compSupport_iff.mpr (Nat.pos_of_ne_zero hne)))
  have hMs : 0 < M s := by simpa only [Function.comp_apply, Fin.rev_rev] using hpos'
  have hswap_img : (insert g (S.erase s)).image Fin.rev =
      insert (Fin.rev g) ((S.image Fin.rev).erase (Fin.rev s)) := by
    ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨a, rfl | ⟨has, haS⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨Fin.rev_injective.ne has, a, haS, rfl⟩
    · rintro (rfl | ⟨hne, a, haS, rfl⟩)
      · exact ⟨g, Or.inl rfl, rfl⟩
      · exact ⟨a, Or.inr ⟨fun heq ↦ hne (congrArg Fin.rev heq), haS⟩, rfl⟩
  have hswap_fn : (M ∘ Fin.rev) ∘ Equiv.swap (Fin.rev g) (Fin.rev s) =
      (M ∘ Equiv.swap s g) ∘ Fin.rev := by
    ext x; simp only [Function.comp_apply]
    by_cases h1 : x = Fin.rev g
    · subst h1; simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
    · by_cases h2 : x = Fin.rev s
      · subst h2; simp [Equiv.swap_apply_right, Equiv.swap_apply_left]
      · have hx1 : Fin.rev x ≠ s := fun h ↦ h2 (by rw [← h, Fin.rev_rev])
        have hx2 : Fin.rev x ≠ g := fun h ↦ h1 (by rw [← h, Fin.rev_rev])
        simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
  rw [hswap_fn] at hdrop
  exact ⟨s, hsS, hsg, hMg ▸ hMs, compMaxBelowOpt_eq_some_iff.mpr (hswap_img ▸ hdrop)⟩

/-- Single-element lifting property for $M(\alpha, S)$ under `SubsetBruhatLe S (compSupport α)`: if
`g ∉ S` and `(S.filter (g ≤ ·)).card < ((compSupport α).filter (g ≤ ·)).card`, then there
exists `s ∈ S` with `s < g` and `compMaxBelow α S g < compMaxBelow α S s` such that
`compMaxBelowOpt α (insert g (S.erase s)) = some (compMaxBelow α S ∘ Equiv.swap s g)`. -/
theorem compMaxBelow_lift {α : Fin n → ℕ} {S : Finset (Fin n)} {g : Fin n}
    (hS : SubsetBruhatLe S (compSupport α)) (hg : g ∉ S)
    (hcnt : (S.filter (g ≤ ·)).card < ((compSupport α).filter (g ≤ ·)).card) :
    ∃ s ∈ S, s < g ∧ compMaxBelow α S g < compMaxBelow α S s ∧
      compMaxBelowOpt α (insert g (S.erase s)) =
        some (compMaxBelow α S ∘ Equiv.swap s g) := by
  have hcard : S.card = (compSupport α).card := (subsetBruhatLe_iff_galeSetLe.mp hS).1
  have hbot : botSubset S (compSupport α).card = S := by
    rw [← hcard, botSubset_def]
    exact Finset.filter_true_of_mem fun _ _ ↦ Finset.card_filter_le S _
  obtain ⟨M, hM⟩ := Option.isSome_iff_exists.mp
    ((compMaxBelowOpt_isSome_iff α S).mpr ⟨hcard.ge, hbot.symm ▸ hS⟩)
  have hget : compMaxBelow α S = M := by rw [compMaxBelow_def, hM, Option.getD_some]
  rw [hget]
  exact compMaxBelowOpt_lift hM hg hcnt

end DropLift

/-! ### $M(\alpha, S) \preceq \alpha$, Peel Invariance, and Partial-Order Equivalence -/

section EquivalenceProofs

variable {n : ℕ}

/-- Every `compMaxBelowOpt α S` output for `SubsetBruhatLe S (compSupport α)` is a left-swap of
`α`. -/
theorem isLeftSwap_compMaxBelow {α M : Fin n → ℕ} {S : Finset (Fin n)}
    (hS : SubsetBruhatLe S (compSupport α)) (hM : compMaxBelowOpt α S = some M) :
    IsLeftSwap α M := by
  classical
  suffices hmain : ∀ m : ℕ, ∀ S : Finset (Fin n), ∀ M : Fin n → ℕ,
      SubsetBruhatLe S (compSupport α) → compMaxBelowOpt α S = some M →
      (∀ i : Fin n, m ≤ i.1 → (i ∈ S ↔ i ∈ compSupport α)) → IsLeftSwap α M by
    exact hmain n S M hS hM fun i hi ↦ absurd i.2 (not_lt_of_ge hi)
  intro m
  induction m with
  | zero =>
    intro S M hS hM hagree
    have hEq : S = compSupport α := by ext i; exact hagree i (Nat.zero_le _)
    have hMα : M = α := compBruhatLe_antisymm (compMaxBelowOpt_spec hM).1
      ((compMaxBelowOpt_spec hM).2.2 α (compBruhatLe_refl α) (hEq ▸ Finset.Subset.rfl))
    rw [hMα]; exact isLeftSwap_refl α
  | succ m ih =>
    intro S M hS hM hagree
    by_cases hm : m < n
    · by_cases heq_m : (⟨m, hm⟩ : Fin n) ∈ S ↔ (⟨m, hm⟩ : Fin n) ∈ compSupport α
      · refine ih S M hS hM fun i hi ↦ ?_
        rcases hi.eq_or_lt with hEq | hLt
        · exact (Fin.ext hEq : (⟨m, hm⟩ : Fin n) = i) ▸ heq_m
        · exact hagree i hLt
      · set g : Fin n := ⟨m, hm⟩
        have hg_above : ∀ i : Fin n, g < i → (i ∈ S ↔ i ∈ compSupport α) := fun i hi ↦
          hagree i (Fin.lt_def.mp hi)
        have hgt_ext : S.filter (g < ·) = (compSupport α).filter (g < ·) := by
          ext i; simp only [Finset.mem_filter]; exact and_congr_left fun hgi ↦ hg_above i hgi
        have hg_gale := (subsetBruhatLe_iff_galeSetLe.mp hS).2 g
        change (S.filter (g ≤ ·)).card ≤ ((compSupport α).filter (g ≤ ·)).card at hg_gale
        have hsplit : ∀ A : Finset (Fin n),
            (A.filter (g ≤ ·)).card = (A.filter (g < ·)).card + if g ∈ A then 1 else 0 := by
          intro A
          have hd : Disjoint (A.filter (g < ·)) (A.filter (· = g)) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.ne' h2
          have hu : A.filter (g ≤ ·) = A.filter (g < ·) ∪ A.filter (· = g) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_union]
            exact ⟨fun ⟨hx, hle⟩ ↦ hle.eq_or_lt.elim (fun h ↦ Or.inr ⟨hx, h.symm⟩)
                fun h ↦ Or.inl ⟨hx, h⟩,
              fun h ↦ h.elim (fun ⟨hx, hlt⟩ ↦ ⟨hx, hlt.le⟩) fun ⟨hx, hEq⟩ ↦ ⟨hx, hEq ▸ le_rfl⟩⟩
          rw [hu, Finset.card_union_of_disjoint hd]
          by_cases hgA : g ∈ A
          · have hfg : A.filter (· = g) = {g} := by
              ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
              exact ⟨And.right, fun h ↦ ⟨h ▸ hgA, h⟩⟩
            rw [hfg, Finset.card_singleton, ite_eq_left hgA]
          · have hfg : A.filter (· = g) = ∅ := by
              ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨hxA, rfl⟩; exact hgA hxA
            rw [hfg, Finset.card_empty, ite_eq_right hgA]
        rw [hsplit S, hsplit (compSupport α), hgt_ext] at hg_gale
        have hg_not_S : g ∉ S := fun hgS ↦ by
          by_cases hgα : g ∈ compSupport α
          · exact heq_m ⟨fun _ ↦ hgα, fun _ ↦ hgS⟩
          · simp [hgS, hgα] at hg_gale
        have hg_mem_α : g ∈ compSupport α := by
          by_contra hgα; exact heq_m ⟨fun hgS ↦ absurd hgS hg_not_S, fun h ↦ absurd h hgα⟩
        have hcnt : (S.filter (g ≤ ·)).card < ((compSupport α).filter (g ≤ ·)).card := by
          rw [hsplit S, hsplit (compSupport α), hgt_ext]; simp [hg_not_S, hg_mem_α]
        obtain ⟨s, hsS, hsg, hM_lt, hM'⟩ := compMaxBelowOpt_lift hM hg_not_S hcnt
        let S' := insert g (S.erase s)
        let M' := M ∘ Equiv.swap s g
        have hM'α : CompBruhatLe M' α := (compMaxBelowOpt_spec hM').1
        have hM'_supp_eq : compSupport M' = S' := by
          have hsub : compSupport M' ⊆ S' := (compMaxBelowOpt_spec hM').2.1
          have hcard_eq : (compSupport M').card = S'.card := by
            have h1 : (compSupport M').card = (compSupport α).card :=
              (subsetBruhatLe_iff_galeSetLe.mp hM'α.subsetBruhatLe_support).1
            have h2 : S.card = (compSupport α).card :=
              (subsetBruhatLe_iff_galeSetLe.mp hS).1
            have h3 : S'.card = S.card := by
              rw [Finset.card_insert_of_notMem (by simp [hg_not_S]),
                Finset.card_erase_of_mem hsS]
              have := Finset.card_pos.mpr ⟨s, hsS⟩; omega
            omega
          exact Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
        have hS'_bruhat : SubsetBruhatLe S' (compSupport α) :=
          hM'_supp_eq ▸ hM'α.subsetBruhatLe_support
        have hagree' : ∀ i : Fin n, m ≤ i.1 → (i ∈ S' ↔ i ∈ compSupport α) := fun i hi ↦ by
          rcases hi.eq_or_lt with hEq | hLt
          · have hi_g : i = g := Fin.ext hEq.symm
            rw [hi_g]; exact ⟨fun _ ↦ hg_mem_α, fun _ ↦ Finset.mem_insert_self g _⟩
          · have hi_gt : g < i := Fin.lt_def.mpr hLt
            have hi_ne_g : i ≠ g := hi_gt.ne'
            have hi_ne_s : i ≠ s := (lt_trans hsg hi_gt).ne'
            have hmem' : i ∈ S' ↔ i ∈ S := by
              simp only [S', Finset.mem_insert, Finset.mem_erase, hi_ne_g, hi_ne_s, false_or,
                ne_eq, not_false_eq_true, true_and]
            exact hmem'.trans (hagree i (Nat.succ_le_of_lt hLt))
        have his_lswap : IsLeftSwap α M' := ih S' M' hS'_bruhat hM' hagree'
        have hstep : IsLeftSwapStep M' M := by
          refine ⟨s, g, hsg, ?_, ?_⟩
          · simp only [M', Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
            exact hM_lt
          · ext i; simp only [M', Function.comp_apply, Equiv.swap_apply_self]
        exact his_lswap.trans hstep.isLeftSwap
    · exact ih S M hS hM fun i hi ↦ absurd i.2 (not_lt_of_ge (le_trans (Nat.le_of_not_lt hm) hi))

/-- `CompBruhatLe` invariance under `peelComp` for compositions of equal support. -/
theorem compBruhatLe_peelComp_iff {α γ : Fin n → ℕ}
    (hsupp : compSupport α = compSupport γ) :
    CompBruhatLe (peelComp γ) (peelComp α) ↔ CompBruhatLe γ α := by
  rw [compBruhatLe_iff_support_and_peelComp (α := γ) (γ := α), hsupp,
    and_iff_right (subsetBruhatLe_refl _)]

private lemma perm_iff_peelComp_perm {α γ : Fin n → ℕ}
    (hsupp : compSupport α = compSupport γ) :
    (∃ w : Equiv.Perm (Fin n), γ = α ∘ w) ↔
      (∃ u : Equiv.Perm (Fin n), peelComp γ = peelComp α ∘ u) := by
  classical
  have hfib_eq : ∀ (β δ : Fin n → ℕ),
      (∃ w : Equiv.Perm (Fin n), δ = β ∘ w) ↔
        ∀ k : ℕ, (Finset.univ.filter fun i : Fin n ↦ δ i = k).card =
          (Finset.univ.filter fun i : Fin n ↦ β i = k).card := by
    intro β δ; constructor
    · rintro ⟨w, rfl⟩ k
      refine Finset.card_bij (fun i _ ↦ w i) ?_ (fun _ _ _ _ h ↦ w.injective h) ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro j hj
        exact ⟨w.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [Function.comp_apply] using (Finset.mem_filter.mp hj).2⟩, w.apply_symm_apply j⟩
    · intro hcard
      have hex_equiv : ∀ k : ℕ, ∃ e : {i : Fin n // δ i = k} ≃ {i : Fin n // β i = k}, True :=
        fun k ↦ by
          have hc : Fintype.card {i : Fin n // δ i = k} = Fintype.card {i : Fin n // β i = k} := by
            simp only [Fintype.card_subtype]; exact hcard k
          exact ⟨Fintype.equivOfCardEq hc, trivial⟩
      choose f _ using hex_equiv
      let e₁ : Fin n ≃ Σ k : ℕ, {i : Fin n // δ i = k} :=
        { toFun := fun i ↦ ⟨δ i, i, rfl⟩
          invFun := fun p ↦ p.2.1
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨_, _, rfl⟩ ↦ rfl }
      let e₂ : (Σ k : ℕ, {i : Fin n // β i = k}) ≃ Fin n :=
        { toFun := fun p ↦ p.2.1
          invFun := fun j ↦ ⟨β j, j, rfl⟩
          left_inv := fun ⟨_, _, rfl⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let w : Equiv.Perm (Fin n) := (e₁.trans (Equiv.sigmaCongrRight f)).trans e₂
      refine ⟨w, funext fun i ↦ ?_⟩
      change δ i = β (f (δ i) ⟨i, rfl⟩).1
      exact (f (δ i) ⟨i, rfl⟩).2.symm
  rw [hfib_eq α γ, hfib_eq (peelComp α) (peelComp γ)]
  have hzero : (Finset.univ.filter fun i : Fin n ↦ γ i = 0) =
      Finset.univ.filter fun i : Fin n ↦ α i = 0 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hmem : i ∈ compSupport α ↔ i ∈ compSupport γ := by rw [hsupp]
    simp only [mem_compSupport_iff] at hmem; omega
  have h01 : ∀ β : Fin n → ℕ, (Finset.univ.filter fun i : Fin n ↦ peelComp β i = 0) =
      (Finset.univ.filter fun i : Fin n ↦ β i = 0) ∪
        (Finset.univ.filter fun i : Fin n ↦ β i = 1) := fun β ↦ by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rw [peelComp_apply]; constructor <;> intro h
    · omega
    · rcases h with h0 | h1 <;> omega
  have hd : ∀ β : Fin n → ℕ, Disjoint (Finset.univ.filter fun i : Fin n ↦ β i = 0)
      (Finset.univ.filter fun i : Fin n ↦ β i = 1) := fun β ↦
    Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
  have hsucc : ∀ (β : Fin n → ℕ) (k : ℕ),
      (Finset.univ.filter fun i : Fin n ↦ peelComp β i = k + 1) =
        Finset.univ.filter fun i : Fin n ↦ β i = k + 2 := fun β k ↦ by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [peelComp_apply]; constructor <;> intro h <;> omega
  constructor
  · intro h k
    cases k with
    | zero =>
      rw [h01 γ, h01 α, Finset.card_union_of_disjoint (hd γ),
        Finset.card_union_of_disjoint (hd α), h 0, h 1]
    | succ k => rw [hsucc γ k, hsucc α k, h (k + 2)]
  · intro h k
    rcases k with _ | _ | k
    · rw [hzero]
    · have h0 := h 0
      rw [h01 γ, h01 α, Finset.card_union_of_disjoint (hd γ),
        Finset.card_union_of_disjoint (hd α), hzero] at h0
      exact Nat.add_left_cancel h0
    · rw [← hsucc γ k, ← hsucc α k, h (k + 1)]

/-- `IsLeftSwap` invariance under `peelComp` for compositions of equal support. -/
theorem isLeftSwap_peelComp_iff {α γ : Fin n → ℕ}
    (hsupp : compSupport α = compSupport γ) :
    IsLeftSwap (peelComp α) (peelComp γ) ↔ IsLeftSwap α γ := by
  rw [isLeftSwap_iff_compGeCount, isLeftSwap_iff_compGeCount, perm_iff_peelComp_perm hsupp]
  refine and_congr_right fun _ ↦ ⟨fun h v m ↦ ?_, fun h v m ↦ ?_⟩
  · rcases v with _ | _ | v
    · simp [compGeCount_def]
    · simp only [compGeCount_def]
      refine le_of_eq (congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_))
      have hmem : i ∈ compSupport α ↔ i ∈ compSupport γ := by rw [hsupp]
      simp only [mem_compSupport_iff] at hmem; omega
    · have h' := h (v + 1) m
      simp only [compGeCount_def] at h' ⊢
      have heq : ∀ (β : Fin n → ℕ), ((Finset.Iic m).filter fun i ↦ v + 1 + 1 ≤ β i).card =
          ((Finset.Iic m).filter fun i ↦ v + 1 ≤ peelComp β i).card := fun β ↦
        congrArg Finset.card (Finset.filter_congr fun i _ ↦ by simp only [peelComp_apply]; omega)
      rw [heq α, heq γ]; exact h'
  · cases v with
    | zero => simp [compGeCount_def]
    | succ v =>
      have h' := h (v + 2) m
      simp only [compGeCount_def] at h' ⊢
      have heq : ∀ (β : Fin n → ℕ), ((Finset.Iic m).filter fun i ↦ v + 1 ≤ peelComp β i).card =
          ((Finset.Iic m).filter fun i ↦ v + 2 ≤ β i).card := fun β ↦
        congrArg Finset.card (Finset.filter_congr fun i _ ↦ by simp only [peelComp_apply]; omega)
      rw [heq α, heq γ]; exact h'

/-- Equivalence between the left-swap order and the composition Bruhat order:
`IsLeftSwap α γ ↔ CompBruhatLe γ α`. -/
theorem isLeftSwap_iff_compBruhatLe {α γ : Fin n → ℕ} :
    IsLeftSwap α γ ↔ CompBruhatLe γ α := by
  constructor
  · intro h
    induction h with
    | refl => exact compBruhatLe_refl _
    | @tail β δ _ hstep ih =>
      refine compBruhatLe_trans ?_ ih
      rcases hstep with ⟨i, j, hij, hβ_lt, rfl⟩
      rw [compBruhatLe_iff_galeNatLe]; intro c
      rw [colSet_keyTableau, colSet_keyTableau]
      have hcard : (Finset.univ.filter fun r : Fin n ↦ c < (β ∘ Equiv.swap i j) r).card =
          (Finset.univ.filter fun r : Fin n ↦ c < β r).card :=
        Finset.card_equiv (Equiv.swap i j) fun r ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      rw [Finset.card_map, Finset.card_map]
      refine ⟨hcard, fun m ↦ ?_⟩
      have hmap : ∀ (A : Finset (Fin n)), ((A.map Fin.valEmbedding).filter (m ≤ ·)).card =
          (A.filter fun x : Fin n ↦ m ≤ x.1).card := fun A ↦ by
        rw [Finset.filter_map, Finset.card_map]; rfl
      rw [hmap, hmap, Finset.filter_filter, Finset.filter_filter]
      by_cases hic : c < β i
      · have hjc : c < β j := lt_trans hic hβ_lt
        have heq : (Finset.univ.filter fun r : Fin n ↦ c < (β ∘ Equiv.swap i j) r ∧ m ≤ r.1) =
            Finset.univ.filter fun r : Fin n ↦ c < β r ∧ m ≤ r.1 := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
          by_cases hri : r = i
          · subst hri; simp [hic, hjc]
          · by_cases hrj : r = j
            · subst hrj; simp [hic, hjc]
            · simp [Equiv.swap_apply_of_ne_of_ne hri hrj]
        rw [heq]
      · by_cases hjc : c < β j
        · have hA : (Finset.univ.filter fun r : Fin n ↦ c < (β ∘ Equiv.swap i j) r ∧ m ≤ r.1) =
              (Finset.univ.filter fun r : Fin n ↦
                  r ≠ i ∧ r ≠ j ∧ c < β r ∧ m ≤ r.1) ∪
                (if m ≤ i.1 then {i} else ∅) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
              Finset.mem_union]
            by_cases hri : r = i
            · subst hri; simp only [Equiv.swap_apply_left, hjc, true_and, ne_eq, not_true_eq_false,
                false_and, false_or]
              split_ifs with hm <;> simp [hm]
            · by_cases hrj : r = j
              · subst hrj; simp only [Equiv.swap_apply_right, hic, false_and, ne_eq,
                  not_true_eq_false, and_false, false_or, false_iff]
                split_ifs <;> simp [hij.ne']
              · simp only [Equiv.swap_apply_of_ne_of_ne hri hrj, hri, ne_eq, not_false_eq_true,
                  hrj, true_and]
                exact ⟨Or.inl, fun h ↦ h.elim id fun hmem ↦ by split_ifs at hmem <;> simp_all⟩
          have hB : (Finset.univ.filter fun r : Fin n ↦ c < β r ∧ m ≤ r.1) =
              (Finset.univ.filter fun r : Fin n ↦
                  r ≠ i ∧ r ≠ j ∧ c < β r ∧ m ≤ r.1) ∪
                (if m ≤ j.1 then {j} else ∅) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            by_cases hri : r = i
            · subst hri; simp only [hic, false_and, ne_eq, not_true_eq_false, false_or, false_iff]
              split_ifs <;> simp [hij.ne]
            · by_cases hrj : r = j
              · subst hrj; simp only [hjc, true_and, ne_eq, not_true_eq_false, false_and]
                split_ifs with hm <;> simp [hm]
              · simp only [hri, ne_eq, not_false_eq_true, hrj, true_and]
                exact ⟨Or.inl, fun h ↦ h.elim id fun hmem ↦ by split_ifs at hmem <;> simp_all⟩
          have hdA : Disjoint (Finset.univ.filter fun r : Fin n ↦
                r ≠ i ∧ r ≠ j ∧ c < β r ∧ m ≤ r.1) (if m ≤ i.1 then {i} else ∅) := by
            refine Finset.disjoint_left.mpr fun r hr hmem ↦ ?_
            have hr_ne := (Finset.mem_filter.mp hr).2.1
            split_ifs at hmem <;> simp_all
          have hdB : Disjoint (Finset.univ.filter fun r : Fin n ↦
                r ≠ i ∧ r ≠ j ∧ c < β r ∧ m ≤ r.1) (if m ≤ j.1 then {j} else ∅) := by
            refine Finset.disjoint_left.mpr fun r hr hmem ↦ ?_
            have hr_ne := (Finset.mem_filter.mp hr).2.2.1
            split_ifs at hmem <;> simp_all
          rw [hA, hB, Finset.card_union_of_disjoint hdA, Finset.card_union_of_disjoint hdB]
          refine Nat.add_le_add_left ?_ _
          by_cases hmi : m ≤ i.1
          · simp [hmi, hmi.trans hij.le]
          · simp [hmi]
        · have heq : (Finset.univ.filter fun r : Fin n ↦ c < (β ∘ Equiv.swap i j) r ∧ m ≤ r.1) =
              Finset.univ.filter fun r : Fin n ↦ c < β r ∧ m ≤ r.1 := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
            by_cases hri : r = i
            · subst hri; simp [hic, hjc]
            · by_cases hrj : r = j
              · subst hrj; simp [hic, hjc]
              · simp [Equiv.swap_apply_of_ne_of_ne hri hrj]
          rw [heq]
  · suffices hmain : ∀ M : ℕ, ∀ α γ : Fin n → ℕ,
        (∀ i : Fin n, α i ≤ M) → CompBruhatLe γ α → IsLeftSwap α γ by
      intro h; exact hmain (Finset.univ.sup α) α γ
        (fun i ↦ Finset.le_sup (f := α) (Finset.mem_univ i)) h
    intro M
    induction M with
    | zero =>
      intro α γ hM hle
      have hα0 : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero (hM i)
      have hsum := hle.sum_eq
      rw [hα0] at hsum; simp only [Pi.zero_apply, Finset.sum_const_zero] at hsum
      have hγ0 : γ = 0 := funext fun i ↦
        (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      rw [hα0, hγ0]; exact isLeftSwap_refl _
    | succ M ih =>
      intro α γ hM hle
      let S := compSupport γ
      have hS_bruhat : SubsetBruhatLe S (compSupport α) := hle.subsetBruhatLe_support
      have hM_exists : ∃ maxComp : Fin n → ℕ, compMaxBelowOpt α S = some maxComp := by
        by_contra hnone
        have hnone' : compMaxBelowOpt α S = none := by
          cases hc : compMaxBelowOpt α S
          · rfl
          · exfalso; exact hnone ⟨_, hc⟩
        exact (compMaxBelowOpt_eq_none_iff α S).mp hnone' ⟨γ, hle, Finset.Subset.rfl⟩
      rcases hM_exists with ⟨maxComp, hmax⟩
      have hmax_spec := compMaxBelowOpt_spec hmax
      have hγ_le_max : CompBruhatLe γ maxComp := hmax_spec.2.2 γ hle Finset.Subset.rfl
      have hsupp_eq : compSupport maxComp = compSupport γ := by
        have hsub : compSupport maxComp ⊆ compSupport γ := hmax_spec.2.1
        have hcard : (compSupport maxComp).card = (compSupport γ).card :=
          (subsetBruhatLe_iff_galeSetLe.mp hγ_le_max.subsetBruhatLe_support).1.symm
        exact Finset.eq_of_subset_of_card_le hsub hcard.ge
      have hpeel_bd : ∀ i : Fin n, peelComp maxComp i ≤ M := fun i ↦ by
        have hi_le : maxComp i ≤ M + 1 := by
          have hsh : compShape maxComp = compShape α := hmax_spec.1.compShape_eq
          have hmax_le : maxComp i ≤ Finset.univ.sup (sortDesc maxComp) := by
            have heq : maxComp i = sortDesc maxComp ((Tuple.sortDesc maxComp).symm i) := by
              rw [sortDesc_def, Function.comp_apply, Equiv.apply_symm_apply]
            rw [heq]; exact Finset.le_sup (f := sortDesc maxComp) (Finset.mem_univ _)
          have hsup_eq : Finset.univ.sup (sortDesc maxComp) ≤ M + 1 := by
            refine Finset.sup_le fun j _ ↦ ?_
            have hrow : sortDesc maxComp j = (compShape maxComp).rowLen j.1 :=
              (rowLen_compShape maxComp j).symm
            rw [hrow, hsh, rowLen_compShape, sortDesc_def]; exact hM _
          exact hmax_le.trans hsup_eq
        rw [peelComp_apply]; omega
      have his_peel : IsLeftSwap (peelComp maxComp) (peelComp γ) :=
        ih (peelComp maxComp) (peelComp γ) hpeel_bd hγ_le_max.peelComp
      have his_max_γ : IsLeftSwap maxComp γ := (isLeftSwap_peelComp_iff hsupp_eq).mp his_peel
      exact (isLeftSwap_compMaxBelow hS_bruhat hmax).trans his_max_γ

/-- Five-way equivalence between `CompBruhatLe γ α` and inclusions of `kohnertDiagrams`,
`kKohnertDiagrams`, `rssytOfComp`, and `rsvtOfComp`. -/
theorem compBruhatLe_tfae (α γ : Fin n → ℕ) :
    List.TFAE
      [CompBruhatLe γ α,
       kohnertDiagrams γ ⊆ kohnertDiagrams α,
       kKohnertDiagrams γ ⊆ kKohnertDiagrams α,
       rssytOfComp γ ⊆ rssytOfComp α,
       rsvtOfComp γ ⊆ rsvtOfComp α] := by
  tfae_have 1 → 2 := fun h ↦
    kohnertDiagrams_subset_of_isLeftSwap (isLeftSwap_iff_compBruhatLe.mpr h)
  tfae_have 2 → 1 := fun hsub ↦
    isLeftSwap_iff_compBruhatLe.mp
      (skylineDiagram_mem_kohnertDiagrams_iff_isLeftSwap.mp
        (hsub (skylineDiagram_mem_kohnertDiagrams γ)))
  tfae_have 1 ↔ 4 := ⟨fun h T hT ↦ mem_rssytOfComp_iff.mpr
    ((mem_rssytOfComp_iff.mp hT).trans h), fun h ↦ mem_rssytOfComp_iff.mp
      (h (keyTableau_mem_rssytOfComp γ)) |>.trans' (leftKey_keyTableau γ).symm.le⟩
  tfae_have 1 ↔ 5 := ⟨fun h T hT ↦ mem_rsvtOfComp_iff.mpr
    ((mem_rsvtOfComp_iff.mp hT).trans h), fun h ↦ by
      have hkey := h (toSetValued_mem_rsvtOfComp_iff.mpr (keyTableau_mem_rssytOfComp γ))
      rw [mem_rsvtOfComp_iff, ReverseSetValuedTableau.leftKey_toSetValued,
        leftKey_keyTableau] at hkey
      exact hkey⟩
  tfae_have 2 → 3 := fun hsub D hD ↦ by
    have hreach : KKohnertReach (keyDiagramPair α) (keyDiagramPair γ) := by
      rw [keyDiagramPair_def, keyDiagramPair_def, kKohnertReach_ofDiagram_iff]
      exact mem_kohnertDiagrams_iff.mp (hsub (skylineDiagram_mem_kohnertDiagrams γ))
    exact mem_kKohnertDiagrams_iff.mpr (hreach.trans (mem_kKohnertDiagrams_iff.mp hD))
  tfae_have 3 → 2 := fun hsub K hK ↦
    ofDiagram_mem_kKohnertDiagrams_iff.mp (hsub (ofDiagram_mem_kKohnertDiagrams_iff.mpr hK))
  tfae_finish

end EquivalenceProofs

end Papers.arxiv_2206_08993
