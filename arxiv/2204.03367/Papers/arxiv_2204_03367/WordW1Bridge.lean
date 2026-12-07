module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, "A matrix for counting paths in
   acyclic colored digraphs", arXiv:2204.03367 (v2), https://arxiv.org/abs/2204.03367, DOI:
   https://doi.org/10.1007/s00373-024-02785-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03367.Defs
public import Papers.arxiv_2204_03367.ColoredDigraph
public import Papers.arxiv_2204_03367.LinearSubdigraph
public import Papers.arxiv_2204_03367.WordAlgebra

import Mathlib.Tactic

/-!
# Word-to-Linear-Subdigraph Bridge for $W_0$ and $W_1(r, s)$

This module bridges the inclusion–exclusion terms $W_0$ and $W_1$ of the free-monoid word algebra
(`Papers.arxiv_2204_03367.WordAlgebra`) with linear subdigraph weights in
$\det(A_{\Gamma_{k, R}})$ following Section 3 of Sudip Bera, *A matrix for counting paths in acyclic
colored digraphs* (`arXiv:2204.03367`):

- **$W_0$ and $W_1(r, s)$ matching**: Evaluates $W_1$ as the sum of `w1PairEval G x r s` over
  `r < s` (`wordEvalHom_pieTerm_one`), matches $W_0$ with the all-loops permutation
  (`permWeight_one_eq_wordEvalHom_pieTerm_zero`), constructs the $2^{c - 1}$ cycle permutations
  `cycleSubdigraphPerm r s T'`, proves `X = 1` (`prod_one_add_sub_sum_eq_one`,
  `sum_cycleSubdigraphPerm_eq_neg_w1PairEval`), and verifies both the concrete
  $n = 4, r = 1, s = 4$ example and the general $n + 4 \ge 4$ family
  (`example_r1_s4_four_subdigraphs`, `example_r1_s4_four_subdigraphs_general`).
-/

namespace Papers.arxiv_2204_03367

namespace ColoredDigraph

@[expose] public section

open Finset

section W1AndLinearSubdigraphs

variable {V C : Type*}

/-- The contribution $W_1(r, s)$ of all nice words containing a bad pair at consecutive vertex
positions `r` and `s`. -/
noncomputable def w1PairEval {R : Type*} [Fintype V] [LinearOrder V] [Fintype C]
    [CommSemiring R] (G : ColoredDigraph V C) (x : V → C → R) (r s : V) : R :=
  (∏ g ∈ Finset.univ.filter (fun g ↦ g < r), (1 + ∑ a : C, x g a)) *
    ((∑ i ∈ @Finset.filter C (fun i ↦ ¬ (G.ofColor i).Adj r s)
        (Classical.decPred _) Finset.univ, x r i) * ∑ j : C, x s j) *
    (∏ g ∈ Finset.univ.filter (fun g ↦ s < g), (1 + ∑ a : C, x g a))

/-- Definitional unfolding of `ColoredDigraph.w1PairEval`. -/
lemma w1PairEval_def {R : Type*} [Fintype V] [LinearOrder V] [Fintype C]
    [CommSemiring R] (G : ColoredDigraph V C) (x : V → C → R) (r s : V) :
    w1PairEval G x r s =
      (∏ g ∈ Finset.univ.filter (fun g ↦ g < r), (1 + ∑ a : C, x g a)) *
        ((∑ i ∈ @Finset.filter C (fun i ↦ ¬ (G.ofColor i).Adj r s)
            (Classical.decPred _) Finset.univ, x r i) * ∑ j : C, x s j) *
        (∏ g ∈ Finset.univ.filter (fun g ↦ s < g), (1 + ∑ a : C, x g a)) := rfl

private lemma prod_filter_split_lt [Fintype V] [LinearOrder V] {R : Type*} [CommMonoid R]
    (P : V → Prop) [DecidablePred P] {r s : V} (hrs : r < s) (hr : P r) (hs : P s)
    (f : V → R) :
    ∏ g ∈ Finset.univ.filter P, f g =
      (∏ g ∈ Finset.univ.filter (fun g ↦ P g ∧ g < r), f g) *
        (f r * (∏ g ∈ Finset.univ.filter (fun g ↦ P g ∧ r < g ∧ g < s), f g) * f s) *
        (∏ g ∈ Finset.univ.filter (fun g ↦ P g ∧ s < g), f g) := by
  let U := Finset.univ.filter P
  have h1 := (Finset.prod_filter_mul_prod_filter_not U (· < r) f).symm
  have h2 := (Finset.mul_prod_erase (U.filter (fun g ↦ ¬ g < r)) f
    (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, lt_irrefl r⟩)).symm
  have her1 : (U.filter (fun g ↦ ¬ g < r)).erase r = U.filter (r < ·) := by
    ext g; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, U]
    rcases lt_trichotomy g r with h | rfl | h
    · simp [h, h.ne, h.le]
    · simp
    · simp [h, h.ne', h.not_gt]
  have h3 := (Finset.prod_filter_mul_prod_filter_not (U.filter (r < ·)) (· < s) f).symm
  have h4 := (Finset.mul_prod_erase ((U.filter (r < ·)).filter (fun g ↦ ¬ g < s)) f
    (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, hrs⟩, lt_irrefl s⟩)).symm
  have her2 : ((U.filter (r < ·)).filter (fun g ↦ ¬ g < s)).erase s = U.filter (s < ·) := by
    ext g; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, U]
    rcases lt_trichotomy g s with h | rfl | h
    · by_cases hP : P g <;> by_cases hrg : r < g <;> simp [hP, hrg, h, h.ne, h.le]
    · simp
    · simp [h, h.ne', h.not_gt, hrs.trans h]
  have hf1 : U.filter (· < r) = Finset.univ.filter (fun g ↦ P g ∧ g < r) := by ext; simp [U]
  have hf2 : (U.filter (r < ·)).filter (· < s) =
      Finset.univ.filter (fun g ↦ P g ∧ r < g ∧ g < s) := by ext; simp [U, and_assoc]
  have hf3 : U.filter (s < ·) = Finset.univ.filter (fun g ↦ P g ∧ s < g) := by ext; simp [U]
  rw [h1, h2, her1, h3, h4, her2, hf1, hf2, hf3]; simp only [mul_assoc]

/-- Split a product over `Finset.univ` at two vertices `r < s`. -/
lemma prod_univ_split_lt [Fintype V] [LinearOrder V] {R : Type*} [CommMonoid R]
    {r s : V} (hrs : r < s) (f : V → R) :
    ∏ g : V, f g =
      (∏ g ∈ Finset.univ.filter (fun g ↦ g < r), f g) *
        (f r * (∏ g ∈ Finset.univ.filter (fun g ↦ r < g ∧ g < s), f g) * f s) *
        (∏ g ∈ Finset.univ.filter (fun g ↦ s < g), f g) := by
  have h := prod_filter_split_lt (fun _ : V ↦ True) hrs trivial trivial f
  rwa [Finset.filter_true,
    Finset.filter_congr (fun _ _ ↦ by simp : ∀ g ∈ Finset.univ, True ∧ g < r ↔ g < r),
    Finset.filter_congr (fun _ _ ↦ by simp : ∀ g ∈ Finset.univ, True ∧ r < g ∧ g < s ↔
      r < g ∧ g < s),
    Finset.filter_congr (fun _ _ ↦ by simp : ∀ g ∈ Finset.univ, True ∧ s < g ↔ s < g)] at h

/-- Split a product over `{g | q < g}` at two vertices `r < s` with `q < r`. -/
lemma prod_filter_gt_split_lt [Fintype V] [LinearOrder V] {R : Type*} [CommMonoid R]
    {q r s : V} (hqr : q < r) (hrs : r < s) (f : V → R) :
    ∏ g ∈ Finset.univ.filter (fun g ↦ q < g), f g =
      (∏ g ∈ Finset.univ.filter (fun g ↦ q < g ∧ g < r), f g) *
        (f r * (∏ g ∈ Finset.univ.filter (fun g ↦ r < g ∧ g < s), f g) * f s) *
        (∏ g ∈ Finset.univ.filter (fun g ↦ s < g), f g) := by
  have h := prod_filter_split_lt (fun g : V ↦ q < g) hrs hqr (hqr.trans hrs) f
  have hf2 : (Finset.univ.filter fun g : V ↦ q < g ∧ r < g ∧ g < s) =
      Finset.univ.filter fun g : V ↦ r < g ∧ g < s :=
    Finset.filter_congr fun _ _ ↦ ⟨fun ⟨_, h'⟩ ↦ h', fun ⟨h1, h2⟩ ↦ ⟨hqr.trans h1, h1, h2⟩⟩
  have hf3 : (Finset.univ.filter fun g : V ↦ q < g ∧ s < g) =
      Finset.univ.filter fun g : V ↦ s < g :=
    Finset.filter_congr fun _ _ ↦ ⟨fun ⟨_, h'⟩ ↦ h', fun h' ↦ ⟨(hqr.trans hrs).trans h', h'⟩⟩
  rwa [hf2, hf3] at h

/-- Distinct positions in `(wordOfOptionMap f).toList` with equal vertex coordinate coincide.
-/
lemma unique_getElem_fst_wordOfOptionMap [Fintype V] [LinearOrder V]
    (f : V → Option C) {i j : ℕ}
    (hi : i < (wordOfOptionMap f).toList.length)
    (hj : j < (wordOfOptionMap f).toList.length)
    (heq : (wordOfOptionMap f).toList[i].1 = (wordOfOptionMap f).toList[j].1) : i = j := by
  have hnd : ((wordOfOptionMap f).toList.map Prod.fst).Nodup :=
    (List.isChain_iff_pairwise.mp (isNiceWord_iff.mp (isNiceWord_wordOfOptionMap f))).nodup
  exact Fin.val_eq_of_eq ((List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨i, by simp [hi]⟩) (a₂ := ⟨j, by simp [hj]⟩) (by simpa using heq))

/-- Characterization of consecutive letters `(a, b)` occurring in `(wordOfOptionMap f).toList`. -/
lemma consecutive_toList_wordOfOptionMap_iff [Fintype V] [LinearOrder V]
    (f : V → Option C) (a b : V × C) :
    (∃ (i : ℕ) (hi : i + 1 < (wordOfOptionMap f).toList.length),
      (wordOfOptionMap f).toList[i] = a ∧ (wordOfOptionMap f).toList[i + 1] = b) ↔
      a.1 < b.1 ∧ f a.1 = some a.2 ∧ f b.1 = some b.2 ∧
        ∀ g : V, a.1 < g → g < b.1 → f g = none := by
  set l := (wordOfOptionMap f).toList
  have hpw : (l.map Prod.fst).Pairwise (· < ·) :=
    List.isChain_iff_pairwise.mp (isNiceWord_iff.mp (isNiceWord_wordOfOptionMap f))
  have hlt_idx : ∀ {u v : ℕ} (hu : u < l.length) (hv : v < l.length),
      u < v → l[u].1 < l[v].1 := fun {u v} hu hv huv ↦ by
    have h := (List.pairwise_iff_getElem.mp hpw) u v
      (by rw [List.length_map]; exact hu) (by rw [List.length_map]; exact hv) huv
    simpa only [List.getElem_map] using h
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩
    have hi0 : i < l.length := Nat.lt_of_succ_lt hi
    refine ⟨hlt_idx hi0 hi (Nat.lt_succ_self i),
      mem_toList_wordOfOptionMap_iff.mp (List.getElem_mem hi0),
      mem_toList_wordOfOptionMap_iff.mp (List.getElem_mem hi), fun g h1 h2 ↦ ?_⟩
    by_contra hne
    obtain ⟨cg, hfg⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (mem_toList_wordOfOptionMap_iff.mpr hfg)
    change j < l.length at hj
    rcases lt_trichotomy j i with hji | rfl | hij
    · have hlt := hlt_idx hj hi0 hji; dsimp only [l] at hlt
      rw [hj_eq] at hlt; exact lt_irrefl _ (h1.trans hlt)
    · exact h1.ne (congrArg Prod.fst hj_eq)
    · rcases Nat.lt_or_eq_of_le hij with hij' | rfl
      · have hlt := hlt_idx hi hj hij'; dsimp only [l] at hlt
        rw [hj_eq] at hlt; exact lt_irrefl _ (hlt.trans h2)
      · exact h2.ne (congrArg Prod.fst hj_eq.symm)
  · rintro ⟨hab, hfa, hfb, hgap⟩
    obtain ⟨i, hi, ha⟩ := List.getElem_of_mem (mem_toList_wordOfOptionMap_iff.mpr hfa)
    obtain ⟨j, hj, hb⟩ := List.getElem_of_mem (mem_toList_wordOfOptionMap_iff.mpr hfb)
    change i < l.length at hi; change j < l.length at hj
    have hij : i < j := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with hji | hji
      · subst hji; rw [ha] at hb; exact hab.ne (congrArg Prod.fst hb)
      · have hlt := hlt_idx hj hi hji; rw [ha, hb] at hlt; exact lt_irrefl _ (hab.trans hlt)
    have hji1 : j = i + 1 := by
      by_contra hne
      have hi1 : i + 1 < j := by omega
      have hi1_lt : i + 1 < l.length := hi1.trans hj
      have hfg : f l[i + 1].1 = some l[i + 1].2 :=
        mem_toList_wordOfOptionMap_iff.mp (List.getElem_mem hi1_lt)
      have h1 := hlt_idx hi hi1_lt (Nat.lt_succ_self i)
      have h2 := hlt_idx hi1_lt hj hi1
      rw [ha] at h1; rw [hb] at h2; rw [hgap l[i + 1].1 h1 h2] at hfg; simp at hfg
    exact ⟨i, hji1 ▸ hj, ha, hji1 ▸ hb⟩

/-- Chosen index `i` where `a` and `b` appear consecutively in `(wordOfOptionMap f).toList`. -/
noncomputable def chooseConsecutivePos [Fintype V] [LinearOrder V]
    (f : V → Option C) (a b : V × C) : ℕ := by
  classical
  exact if h : ∃ (i : ℕ) (_ : i + 1 < (wordOfOptionMap f).toList.length),
      (wordOfOptionMap f).toList[i] = a ∧ (wordOfOptionMap f).toList[i + 1] = b
    then h.choose else 0

/-- Specification of `chooseConsecutivePos`: `a` and `b` appear at `i` and `i + 1`. -/
lemma chooseConsecutivePos_spec [Fintype V] [LinearOrder V]
    {f : V → Option C} {a b : V × C} (hab : a.1 < b.1) (hfa : f a.1 = some a.2)
    (hfb : f b.1 = some b.2) (hgap : ∀ g : V, a.1 < g → g < b.1 → f g = none) :
    ∃ hi : chooseConsecutivePos f a b + 1 < (wordOfOptionMap f).toList.length,
      (wordOfOptionMap f).toList[chooseConsecutivePos f a b] = a ∧
      (wordOfOptionMap f).toList[chooseConsecutivePos f a b + 1] = b := by
  classical
  have hex := (consecutive_toList_wordOfOptionMap_iff f a b).mpr ⟨hab, hfa, hfb, hgap⟩
  have hpos : chooseConsecutivePos f a b = hex.choose := by
    rw [chooseConsecutivePos]
    split
    · rfl
    · exact absurd hex ‹_›
  simp only [hpos]
  exact hex.choose_spec

/-- Pointwise update of an option-valued map `m : V → Option C` at vertex `v` with color `c`. -/
def setOpt [DecidableEq V] (v : V) (c : C) (m : V → Option C) (g : V) : Option C :=
  if g = v then some c else m g

/-- Evaluating `setOpt v c m` at `v` yields `some c`. -/
@[simp]
lemma setOpt_self [DecidableEq V] (v : V) (c : C) (m : V → Option C) :
    setOpt v c m v = some c := by simp [setOpt]

/-- Evaluating `setOpt v c m` at `g ≠ v` yields `m g`. -/
@[simp]
lemma setOpt_of_ne [DecidableEq V] {v g : V} (h : g ≠ v) (c : C) (m : V → Option C) :
    setOpt v c m g = m g := by simp [setOpt, h]

/-- Allowed option values at vertex `g` given fixed color constraints and a gap predicate. -/
def constraintFinset [Fintype C] (fixed : V → Option C) (gap : V → Prop)
    [DecidablePred gap] (g : V) : Finset (Option C) :=
  match fixed g with
  | some c => {some c}
  | none => if gap g then {none} else Finset.univ

/-- Definitional characterization of `constraintFinset`. -/
lemma constraintFinset_def [Fintype C] (fixed : V → Option C) (gap : V → Prop)
    [DecidablePred gap] (g : V) :
    constraintFinset fixed gap g =
      match fixed g with
      | some c => {some c}
      | none => if gap g then {none} else Finset.univ :=
  rfl

/-- Evaluation of `constraintFinset fixed gap g` when `fixed g = none`. -/
lemma constraintFinset_of_none [Fintype C] (fixed : V → Option C) (gap : V → Prop)
    [DecidablePred gap] {g : V} (h : fixed g = none) :
    constraintFinset fixed gap g = if gap g then {none} else Finset.univ := by
  simp [constraintFinset, h]

/-- Membership characterization for `Fintype.piFinset (constraintFinset fixed gap)`. -/
lemma mem_piFinset_constraintFinset [Fintype V] [DecidableEq V] [Fintype C]
    (fixed : V → Option C) (gap : V → Prop) [DecidablePred gap]
    (hdisj : ∀ g c, fixed g = some c → ¬ gap g) (f : V → Option C) :
    f ∈ Fintype.piFinset (constraintFinset fixed gap) ↔
      (∀ g c, fixed g = some c → f g = some c) ∧ (∀ g, gap g → f g = none) := by
  rw [Fintype.mem_piFinset]
  refine ⟨fun h ↦ ⟨fun g c hfc ↦ by simpa [constraintFinset, hfc] using h g, fun g hg ↦ ?_⟩,
    fun ⟨hfix, hgap⟩ g ↦ ?_⟩
  · have hnone : fixed g = none := by
      cases hfg : fixed g with
      | none => rfl
      | some c => exact (hdisj g c hfg hg).elim
    simpa [constraintFinset, hnone, hg] using h g
  · cases hfg : fixed g with
    | some c => simp [constraintFinset, hfg, hfix g c hfg]
    | none => by_cases hg : gap g <;> simp [constraintFinset, hfg, hg, hgap g]

/-- Weight sum over `constraintFinset fixed gap g` at a fixed vertex `fixed g = some c`. -/
lemma sum_constraintFinset_some {R : Type*} [Fintype C] [CommSemiring R]
    (x : V → C → R) (fixed : V → Option C) (gap : V → Prop) [DecidablePred gap]
    {g : V} {c : C} (h : fixed g = some c) :
    ∑ o ∈ constraintFinset fixed gap g, optWeight x g o = x g c := by
  simp [constraintFinset, h]

/-- Product of weight sums over `constraintFinset` across gap vertices equals `1`. -/
lemma prod_constraintFinset_gap {R : Type*} [Fintype C] [CommSemiring R]
    (x : V → C → R) (fixed : V → Option C) (gap : V → Prop) [DecidablePred gap]
    (S : Finset V) (h1 : ∀ g ∈ S, fixed g = none) (h2 : ∀ g ∈ S, gap g) :
    ∏ g ∈ S, ∑ o ∈ constraintFinset fixed gap g, optWeight x g o = 1 :=
  Finset.prod_eq_one fun g hg ↦ by simp [constraintFinset, h1 g hg, h2 g hg]

/-- Product of weight sums over `constraintFinset` across unconstrained vertices. -/
lemma prod_constraintFinset_free {R : Type*} [Fintype C] [CommSemiring R]
    (x : V → C → R) (fixed : V → Option C) (gap : V → Prop) [DecidablePred gap]
    (S : Finset V) (h1 : ∀ g ∈ S, fixed g = none) (h2 : ∀ g ∈ S, ¬ gap g) :
    ∏ g ∈ S, ∑ o ∈ constraintFinset fixed gap g, optWeight x g o =
      ∏ g ∈ S, (1 + ∑ a : C, x g a) :=
  Finset.prod_congr rfl fun g hg ↦ by
    simp [constraintFinset, h1 g hg, h2 g hg, Fintype.sum_option]

/-- Reindexing a sum of word weights over a word fiber to a sum over constrained option maps. -/
lemma sum_wordFiber_eq_sum_sigma {R κ γ : Type*}
    [Fintype V] [LinearOrder V] [Fintype C] [CommRing R]
    (x : V → C → R) (W : Finset (Σ _ : FreeMonoid (V × C), κ)) (C_fin : Finset γ)
    (fixed : γ → V → Option C) (gap : V → Prop) [DecidablePred gap]
    (extract : ∀ u, u ∈ W → γ) (build : (V → Option C) → γ → κ)
    (h_nice : ∀ u ∈ W, IsNiceWord u.1)
    (h_mem : ∀ u (hu : u ∈ W), extract u hu ∈ C_fin)
    (h_pi : ∀ u (hu : u ∈ W),
      optionMapOfWord u.1 ∈ Fintype.piFinset (constraintFinset (fixed (extract u hu)) gap))
    (h_uniq : ∀ {u₁ u₂}, u₁ ∈ W → u₂ ∈ W → u₁.1 = u₂.1 → u₁.2 = u₂.2)
    (h_build : ∀ {c f}, c ∈ C_fin → f ∈ Fintype.piFinset (constraintFinset (fixed c) gap) →
      (⟨wordOfOptionMap f, build f c⟩ : Σ _ : FreeMonoid (V × C), κ) ∈ W)
    (h_ext : ∀ {c f} (hc : c ∈ C_fin)
      (hf : f ∈ Fintype.piFinset (constraintFinset (fixed c) gap)),
      extract ⟨wordOfOptionMap f, build f c⟩ (h_build hc hf) = c) :
    (∑ u ∈ W, (u.1.toList.map fun a ↦ x a.1 a.2).prod) =
      ∑ cf ∈ C_fin.sigma (fun c ↦ Fintype.piFinset (constraintFinset (fixed c) gap)),
        ∏ g : V, optWeight x g (cf.2 g) := by
  refine Finset.sum_bij (fun u hu ↦ ⟨extract u hu, optionMapOfWord u.1⟩)
    (fun u hu ↦ Finset.mem_sigma.mpr ⟨h_mem u hu, h_pi u hu⟩) ?_ ?_ ?_
  · intro u₁ hu₁ u₂ hu₂ heq
    have hopt : optionMapOfWord u₁.1 = optionMapOfWord u₂.1 :=
      eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have hw : u₁.1 = u₂.1 := by
      rw [← wordOfOptionMap_optionMapOfWord (h_nice u₁ hu₁),
        ← wordOfOptionMap_optionMapOfWord (h_nice u₂ hu₂), hopt]
    exact Sigma.ext hw (heq_of_eq (h_uniq hu₁ hu₂ hw))
  · rintro ⟨c, f⟩ hcf
    rw [Finset.mem_sigma] at hcf
    refine ⟨⟨wordOfOptionMap f, build f c⟩, h_build hcf.1 hcf.2, ?_⟩
    simp [h_ext hcf.1 hcf.2, optionMapOfWord_wordOfOptionMap f]
  · intro u hu
    rw [← prod_wordOfOptionMap x (optionMapOfWord u.1),
      wordOfOptionMap_optionMapOfWord (h_nice u hu)]

/-- Evaluating $W_1$ (`pieTerm G 1`) decomposes as the sum of `w1PairEval G x r s` over all
ordered pairs `r < s`. -/
theorem wordEvalHom_pieTerm_one {R : Type*} [Fintype V] [LinearOrder V] [Fintype C]
    [CommRing R] (G : ColoredDigraph V C) (x : V → C → R) :
    wordEvalHom x (pieTerm G 1) =
      ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 < p.2), w1PairEval G x p.1 p.2 := by
  have h1 : wordEvalHom x (pieTerm G 1) =
      ∑ q ∈ (niceWordsFinset V C).sigma (fun w ↦ badPositions G w),
        (q.1.toList.map fun p ↦ x p.1 p.2).prod := by
    trans (∑ w ∈ niceWordsFinset V C, ∑ _i ∈ badPositions G w,
      (w.toList.map fun p ↦ x p.1 p.2).prod)
    · rw [pieTerm_def, map_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [map_sum, Finset.powersetCard_one, Finset.sum_map]
      simp only [wordEvalHom_single_one]
    · symm; rw [Finset.sum_sigma']
  let T2 := Finset.univ.filter (fun p : V × V ↦ p.1 < p.2)
  let emb : V × V → Option V × Option V := fun p ↦ (some p.1, some p.2)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; simp only [emb, Prod.mk.injEq, Option.some.injEq] at h
    exact Prod.ext h.1 h.2
  let key : (Σ _ : FreeMonoid (V × C), ℕ) → Option V × Option V := fun q ↦
    ((q.1.toList[q.2]?).map Prod.fst, (q.1.toList[q.2 + 1]?).map Prod.fst)
  have hkey : ∀ {w : FreeMonoid (V × C)} {i : ℕ} (hi : i + 1 < w.toList.length),
      key ⟨w, i⟩ = emb (w.toList[i].1, w.toList[i + 1].1) := fun hi ↦ by
    simp only [key, emb]
    rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi), List.getElem?_eq_getElem hi]; rfl
  have hmaps : ∀ q ∈ (niceWordsFinset V C).sigma (fun w ↦ badPositions G w),
      key q ∈ T2.image emb := by
    intro ⟨w, i⟩ hq
    obtain ⟨hlt, hbad⟩ := mem_badPositions.mp (Finset.mem_sigma.mp hq).2
    rw [hkey hlt]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (isBadPair_iff.mp hbad).1⟩)
  rw [h1, (Finset.sum_fiberwise_of_maps_to hmaps _).symm,
    Finset.sum_image fun _ _ _ _ h ↦ hemb_inj h]
  refine Finset.sum_congr rfl fun ⟨r, s⟩ hrs_mem ↦ ?_
  have hrs : r < s := (Finset.mem_filter.mp hrs_mem).2
  let C2 := @Finset.filter (C × C) (fun c ↦ IsBadPair G (r, c.1) (s, c.2))
    (Classical.decPred _) Finset.univ
  let fixed : C × C → V → Option C := fun c ↦ setOpt r c.1 (setOpt s c.2 fun _ ↦ none)
  let gap : V → Prop := fun g ↦ r < g ∧ g < s
  have hdisj : ∀ c g a, fixed c g = some a → ¬ gap g := fun c g a hfa ⟨h1, h2⟩ ↦ by
    simp [fixed, h1.ne', h2.ne] at hfa
  have hprod : ∀ c : C × C,
      (∑ f ∈ Fintype.piFinset (constraintFinset (fixed c) gap),
        ∏ g : V, optWeight x g (f g)) =
      (∏ g ∈ Finset.univ.filter (fun g ↦ g < r), (1 + ∑ a : C, x g a)) *
        (x r c.1 * x s c.2) *
        (∏ g ∈ Finset.univ.filter (fun g ↦ s < g), (1 + ∑ a : C, x g a)) := by
    intro c
    rw [← Finset.prod_univ_sum, prod_univ_split_lt hrs,
      sum_constraintFinset_some x (fixed c) gap (g := r) (c := c.1) (by simp [fixed]),
      sum_constraintFinset_some x (fixed c) gap (g := s) (c := c.2)
        (by simp [fixed, hrs.ne']),
      prod_constraintFinset_free x (fixed c) gap _
        (fun g hg ↦ by have h := (Finset.mem_filter.mp hg).2
                       simp [fixed, h.ne, (h.trans hrs).ne])
        (fun g hg ⟨h', _⟩ ↦ (Finset.mem_filter.mp hg).2.not_gt h'),
      prod_constraintFinset_gap x (fixed c) gap _
        (fun g hg ↦ by have h := (Finset.mem_filter.mp hg).2; simp [fixed, h.1.ne', h.2.ne])
        (fun _ hg ↦ (Finset.mem_filter.mp hg).2),
      prod_constraintFinset_free x (fixed c) gap _
        (fun g hg ↦ by have h := (Finset.mem_filter.mp hg).2
                       simp [fixed, (hrs.trans h).ne', h.ne'])
        (fun g hg ⟨_, h'⟩ ↦ (Finset.mem_filter.mp hg).2.not_gt h')]
    ring
  have hw1 : w1PairEval G x r s =
      ∑ cf ∈ C2.sigma (fun c ↦ Fintype.piFinset (constraintFinset (fixed c) gap)),
        ∏ g : V, optWeight x g (cf.2 g) := by
    rw [Finset.sum_sigma]
    simp_rw [hprod]
    have hC2 : C2 = (@Finset.filter C (fun i ↦ ¬ (G.ofColor i).Adj r s)
        (Classical.decPred _) Finset.univ) ×ˢ (Finset.univ : Finset C) := by
      ext ⟨i, j⟩; simp [C2, isBadPair_iff, hrs]
    rw [hC2, Finset.sum_product, w1PairEval_def]
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hw1]
  refine sum_wordFiber_eq_sum_sigma x _ C2 fixed gap
    (fun u hu ↦
      have hlt : u.2 + 1 < u.1.toList.length :=
        (mem_badPositions.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hu).1).2).1
      (u.1.toList[u.2].2, u.1.toList[u.2 + 1].2))
    (fun f c ↦ chooseConsecutivePos f (r, c.1) (s, c.2)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro u hu; exact mem_niceWordsFinset.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hu).1).1
  · rintro ⟨w, i⟩ hu
    rw [Finset.mem_filter, Finset.mem_sigma, mem_badPositions] at hu
    dsimp only at hu
    obtain ⟨⟨_, ⟨hlt, hbad⟩⟩, hpair⟩ := hu
    have hr_eq : w.toList[i].1 = r := by simpa [emb, hkey hlt] using congrArg Prod.fst hpair
    have hs_eq : w.toList[i + 1].1 = s := by simpa [emb, hkey hlt] using congrArg Prod.snd hpair
    simpa [C2, isBadPair_iff, hrs, hr_eq, hs_eq] using (isBadPair_iff.mp hbad).2
  · rintro ⟨w, i⟩ hu
    rw [Finset.mem_filter, Finset.mem_sigma, mem_niceWordsFinset, mem_badPositions] at hu
    dsimp only at hu ⊢
    obtain ⟨⟨hw, ⟨hlt, _⟩⟩, hpair⟩ := hu
    have hr_eq : w.toList[i].1 = r := by simpa [emb, hkey hlt] using congrArg Prod.fst hpair
    have hs_eq : w.toList[i + 1].1 = s := by simpa [emb, hkey hlt] using congrArg Prod.snd hpair
    have hwo := wordOfOptionMap_optionMapOfWord hw
    have hcons := (consecutive_toList_wordOfOptionMap_iff (optionMapOfWord w)
      (r, w.toList[i].2) (s, w.toList[i + 1].2)).mp
      ⟨i, by rw [hwo]; exact hlt, by simp [hwo, ← hr_eq], by simp [hwo, ← hs_eq]⟩
    refine (mem_piFinset_constraintFinset _ gap (hdisj _) _).mpr ⟨fun g a hfa ↦ ?_, ?_⟩
    · by_cases hgr : g = r
      · subst hgr; simp only [fixed, setOpt_self, Option.some.injEq] at hfa
        subst hfa; exact hcons.2.1
      · have hgs : g = s := by by_contra h; simp [fixed, hgr, h] at hfa
        subst hgs; simp only [fixed, setOpt_of_ne hgr, setOpt_self, Option.some.injEq] at hfa
        subst hfa; exact hcons.2.2.1
    · exact fun g hg ↦ hcons.2.2.2 g hg.1 hg.2
  · rintro ⟨w₁, i₁⟩ ⟨w₂, i₂⟩ hu₁ hu₂ rfl
    rw [Finset.mem_filter, Finset.mem_sigma, mem_niceWordsFinset, mem_badPositions] at hu₁ hu₂
    dsimp only at hu₁ hu₂
    obtain ⟨⟨hw, ⟨hlt₁, _⟩⟩, hp₁⟩ := hu₁
    obtain ⟨⟨_, ⟨hlt₂, _⟩⟩, hp₂⟩ := hu₂
    have h1 : w₁.toList[i₁].1 = r := by simpa [emb, hkey hlt₁] using congrArg Prod.fst hp₁
    have h2 : w₁.toList[i₂].1 = r := by simpa [emb, hkey hlt₂] using congrArg Prod.fst hp₂
    have hwo := wordOfOptionMap_optionMapOfWord hw
    exact unique_getElem_fst_wordOfOptionMap (optionMapOfWord w₁)
      (by rw [hwo]; exact Nat.lt_of_succ_lt hlt₁) (by rw [hwo]; exact Nat.lt_of_succ_lt hlt₂)
      (by simp [hwo, h1, h2])
  · rintro ⟨c₁, c₂⟩ f hc hf
    rw [mem_piFinset_constraintFinset _ gap (hdisj _)] at hf
    set i := chooseConsecutivePos f (r, c₁) (s, c₂)
    obtain ⟨hi, h1, h2⟩ := chooseConsecutivePos_spec (a := (r, c₁)) (b := (s, c₂)) hrs
      (hf.1 r c₁ (by simp [fixed])) (hf.1 s c₂ (by simp [fixed, hrs.ne']))
      (fun g h1' h2' ↦ hf.2 g ⟨h1', h2'⟩)
    rw [Finset.mem_filter, Finset.mem_sigma, mem_niceWordsFinset, mem_badPositions]
    have hbad : IsBadPair G (wordOfOptionMap f).toList[i]
        (wordOfOptionMap f).toList[i + 1] := by rw [h1, h2]; simpa [C2] using hc
    exact ⟨⟨isNiceWord_wordOfOptionMap f, ⟨hi, hbad⟩⟩, by rw [hkey hi, h1, h2]⟩
  · rintro ⟨c₁, c₂⟩ f hc hf
    rw [mem_piFinset_constraintFinset _ gap (hdisj _)] at hf
    obtain ⟨_, h1, h2⟩ := chooseConsecutivePos_spec (a := (r, c₁)) (b := (s, c₂)) hrs
      (hf.1 r c₁ (by simp [fixed])) (hf.1 s c₂ (by simp [fixed, hrs.ne']))
      (fun g h1' h2' ↦ hf.2 g ⟨h1', h2'⟩)
    simp [h1, h2]

/-- Matching $W_0$ (`pieTerm G 0`) with the all-loops linear subdigraph `1 : Equiv.Perm V`. -/
theorem permWeight_one_eq_wordEvalHom_pieTerm_zero {R : Type*}
    [Fintype V] [LinearOrder V] [Fintype C] [CommRing R]
    (G : ColoredDigraph V C) (x : V → C → R) :
    (-1 : R) ^ (Fintype.card V - TauCeti.orbitCount (1 : Equiv.Perm V)) *
        LinearSubdigraph.permWeight (G.coloredPathMatrix x) 1 =
      wordEvalHom x (pieTerm G 0) := by
  rw [TauCeti.orbitCount_one, Nat.card_eq_fintype_card, Nat.sub_self, pow_zero, one_mul,
    LinearSubdigraph.permWeight_one, wordEvalHom_pieTerm_zero]
  exact Finset.prod_congr rfl fun v _ ↦ G.coloredPathMatrix_apply_diag x v

/-- The permutation on `V` forming the cycle `r → s → t_m → ... → t_1 → r` where `T'` has
increasing enumeration `t_1 < ... < t_m`, and fixing all other vertices. -/
def cycleSubdigraphPerm [LinearOrder V] (r s : V) (T' : Finset V) : Equiv.Perm V :=
  (r :: s :: (T'.sort (· ≤ ·)).reverse).formPerm

/-- Definitional unfolding of `ColoredDigraph.cycleSubdigraphPerm`. -/
lemma cycleSubdigraphPerm_def [LinearOrder V] (r s : V) (T' : Finset V) :
    cycleSubdigraphPerm r s T' = (r :: s :: (T'.sort (· ≤ ·)).reverse).formPerm := rfl

private lemma cycleList_nodup [LinearOrder V] {r s : V} (hrs : r < s) {T' : Finset V}
    (hT' : ∀ t ∈ T', r < t ∧ t < s) :
    (r :: s :: (T'.sort (· ≤ ·)).reverse).Nodup := by
  have hrev_nd : (T'.sort (· ≤ ·)).reverse.Nodup := List.nodup_reverse.mpr (T'.sort_nodup _)
  have hs_notMem : s ∉ (T'.sort (· ≤ ·)).reverse := by
    rw [List.mem_reverse, Finset.mem_sort]; exact fun hs ↦ (hT' s hs).2.ne rfl
  have hr_notMem : r ∉ s :: (T'.sort (· ≤ ·)).reverse := by
    rw [List.mem_cons, List.mem_reverse, Finset.mem_sort]
    rintro (rfl | hr)
    · exact hrs.ne rfl
    · exact (hT' r hr).1.ne rfl
  exact List.nodup_cons.mpr ⟨hr_notMem, List.nodup_cons.mpr ⟨hs_notMem, hrev_nd⟩⟩

/-- `cycleSubdigraphPerm r s T'` maps `r` to `s`. -/
lemma cycleSubdigraphPerm_apply_r [LinearOrder V] {r s : V} (hrs : r < s) {T' : Finset V}
    (hT' : ∀ t ∈ T', r < t ∧ t < s) :
    cycleSubdigraphPerm r s T' r = s :=
  List.formPerm_apply_head _ _ _ (cycleList_nodup hrs hT')

/-- `cycleSubdigraphPerm r s T'` maps `s` to a vertex strictly less than `s`. -/
lemma cycleSubdigraphPerm_apply_s_lt [LinearOrder V] {r s : V} (hrs : r < s)
    {T' : Finset V} (hT' : ∀ t ∈ T', r < t ∧ t < s) :
    cycleSubdigraphPerm r s T' s < s := by
  rw [cycleSubdigraphPerm_def]
  have hl_nd := cycleList_nodup hrs hT'
  cases hrev : (T'.sort (· ≤ ·)).reverse with
  | nil => rw [List.formPerm_pair, Equiv.swap_apply_right]; exact hrs
  | cons tm rest =>
    have htm_mem : tm ∈ T' := by
      have hm : tm ∈ (T'.sort (· ≤ ·)).reverse := by rw [hrev]; exact List.mem_cons_self
      rwa [List.mem_reverse, Finset.mem_sort] at hm
    have hnd : (r :: s :: tm :: rest).Nodup := by simpa [hrev] using hl_nd
    have hstep := List.formPerm_apply_lt_getElem (r :: s :: tm :: rest) hnd 1 (by simp)
    simpa [hrev] using hstep.symm ▸ (hT' tm htm_mem).2

/-- `cycleSubdigraphPerm r s T'` maps every `v ∈ T'` to a vertex strictly less than `v`. -/
lemma cycleSubdigraphPerm_apply_mem_lt [LinearOrder V] {r s : V} (hrs : r < s)
    {T' : Finset V} (hT' : ∀ t ∈ T', r < t ∧ t < s) {v : V} (hv : v ∈ T') :
    cycleSubdigraphPerm r s T' v < v := by
  rw [cycleSubdigraphPerm_def]
  set rev := (T'.sort (· ≤ ·)).reverse
  set l := r :: s :: rev
  have hl_nd := cycleList_nodup hrs hT'
  have hv_rev : v ∈ rev := by rwa [List.mem_reverse, Finset.mem_sort]
  obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem hv_rev
  by_cases hlast : k + 1 = rev.length
  · have hv_last : l.getLast (List.cons_ne_nil _ _) = v := by
      rw [List.getLast_cons (List.cons_ne_nil s rev), List.getLast_eq_getElem]
      change (s :: rev)[(s :: rev).length - 1] = v
      simp only [List.length_cons, Nat.add_sub_cancel, ← hlast, List.getElem_cons_succ]
      exact hvk
    have happly := List.formPerm_apply_getLast r (s :: rev)
    change l.formPerm (l.getLast (List.cons_ne_nil _ _)) = r at happly
    rw [hv_last] at happly; rw [happly]; exact (hT' v hv).1
  · have hk1_lt : k + 1 < rev.length := by omega
    have hidx_lt : k + 2 + 1 < l.length := by simp [l]; omega
    have happly := List.formPerm_apply_lt_getElem l hl_nd (k + 2) hidx_lt
    have h1 : l[k + 2] = v := by simp [l, hvk]
    have h2 : l[k + 2 + 1] = rev[k + 1] := by simp [l]
    rw [h1, h2] at happly; rw [happly]
    have hpw_rev : rev.Pairwise (· > ·) :=
      List.pairwise_reverse.mpr (Finset.sortedLT_sort T').pairwise
    have hgt := (List.pairwise_iff_getElem.mp hpw_rev) k (k + 1) hk hk1_lt (Nat.lt_succ_self k)
    rwa [hvk] at hgt

/-- `cycleSubdigraphPerm r s T'` fixes every vertex outside `{r, s} ∪ T'`. -/
lemma cycleSubdigraphPerm_apply_of_notMem [LinearOrder V] {r s : V} {T' : Finset V}
    {v : V} (hvr : v ≠ r) (hvs : v ≠ s) (hvT : v ∉ T') :
    cycleSubdigraphPerm r s T' v = v := by
  rw [cycleSubdigraphPerm_def]
  exact List.formPerm_apply_of_notMem (by simp [hvr, hvs, hvT])

/-- Orbit count of `cycleSubdigraphPerm r s T'` when every element of `T'` lies strictly between
`r` and `s`. -/
lemma orbitCount_cycleSubdigraphPerm_of_mem [Fintype V] [LinearOrder V]
    {r s : V} (hrs : r < s) {T' : Finset V} (hT' : ∀ t ∈ T', r < t ∧ t < s) :
    TauCeti.orbitCount (cycleSubdigraphPerm r s T') = Fintype.card V - (T'.card + 1) := by
  classical
  set σ := cycleSubdigraphPerm r s T'
  set S : Finset V := insert s T'
  set l := r :: s :: (T'.sort (· ≤ ·)).reverse
  have hl_nd := cycleList_nodup hrs hT'
  have hr_notS : r ∉ S := by
    simp only [S, Finset.mem_insert, not_or]; exact ⟨hrs.ne, fun hr ↦ (hT' r hr).1.ne rfl⟩
  have hs_notT : s ∉ T' := fun hs ↦ (hT' s hs).2.ne rfl
  have hl_mem : ∀ x ∈ S, x ∈ l := fun x hx ↦ by
    simp only [S, Finset.mem_insert] at hx
    simp only [l, List.mem_cons, List.mem_reverse, Finset.mem_sort]
    rcases hx with rfl | hxT
    exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr hxT)]
  let orb : V → { y : V // y ∉ S } := fun x ↦ if hx : x ∈ S then ⟨r, hr_notS⟩ else ⟨x, hx⟩
  have horb_apply : ∀ x : V, orb (σ x) = orb x := by
    intro x
    by_cases hxS : x ∈ S
    · have hσx_l : σ x ∈ l := List.formPerm_mem_iff_mem.mpr (hl_mem x hxS)
      simp only [orb, dite_eq_left hxS]
      by_cases hσx_S : σ x ∈ S
      · simp [hσx_S]
      · have hσx_r : σ x = r := by
          simp only [l, List.mem_cons, List.mem_reverse, Finset.mem_sort] at hσx_l
          rcases hσx_l with h | h | h
          · exact h
          · exact absurd (h ▸ Finset.mem_insert_self s T') hσx_S
          · exact absurd (Finset.mem_insert_of_mem h) hσx_S
        simp [hσx_r]
    · by_cases hxr : x = r
      · subst hxr; rw [cycleSubdigraphPerm_apply_r hrs hT']
        apply Subtype.ext; simp only [orb, dite_eq_right hxS]
        split_ifs with h
        · rfl
        · exact absurd (Finset.mem_insert_self s T') h
      · rw [cycleSubdigraphPerm_apply_of_notMem hxr (fun h ↦ hxS (h ▸ Finset.mem_insert_self s T'))
          (fun h ↦ hxS (Finset.mem_insert_of_mem h))]
  have hsame : ∀ x : V, σ.SameCycle (orb x).1 x := by
    intro x
    by_cases hxS : x ∈ S
    · obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem (hl_mem x hxS)
      simp only [orb, dite_eq_left hxS]; refine ⟨k, ?_⟩
      change (l.formPerm ^ (k : ℤ)) r = x; rw [zpow_natCast]
      have hpow := List.formPerm_pow_apply_head r (s :: (T'.sort (· ≤ ·)).reverse) hl_nd k
      change (l.formPerm ^ k) r = l[k % l.length]'(Nat.mod_lt _ (by simp [l])) at hpow
      simp only [Nat.mod_eq_of_lt hk] at hpow; exact hpow.trans hkx
    · simp only [orb, dite_eq_right hxS]; exact Equiv.Perm.SameCycle.refl σ x
  rw [TauCeti.orbitCount_def]
  let e : Quotient (Equiv.Perm.SameCycle.setoid σ) ≃ { y : V // y ∉ S } :=
    { toFun := Quotient.lift orb fun _ _ h ↦ h.apply_eq_of_apply_eq horb_apply
      invFun := fun y ↦ Quotient.mk _ y.1
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ Quotient.sound (hsame x)
      right_inv := fun y ↦ Subtype.ext (by simp [orb, y.2]) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_coe,
    Finset.card_insert_of_notMem hs_notT]

/-- The cycle permutation `cycleSubdigraphPerm r s T'` for `r < s` and `T' ⊆ Finset.Ioo r s`
has `Fintype.card V - (T'.card + 1)` orbits. -/
theorem orbitCount_cycleSubdigraphPerm [Fintype V] [LinearOrder V] [LocallyFiniteOrder V]
    {r s : V} (hrs : r < s) {T' : Finset V} (hT' : T' ⊆ Finset.Ioo r s) :
    TauCeti.orbitCount (cycleSubdigraphPerm r s T') = Fintype.card V - (T'.card + 1) :=
  orbitCount_cycleSubdigraphPerm_of_mem hrs fun _ ht ↦ Finset.mem_Ioo.mp (hT' ht)

/-- Inclusion–Exclusion identity `X = 1` over any finite set `s`. -/
theorem prod_one_add_sub_sum_eq_one {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (f : ι → R) :
    ∑ T' ∈ s.powerset,
        (-1 : R) ^ T'.card * (∏ v ∈ T', f v) * ∏ v ∈ s \ T', (1 + f v) = 1 := by
  calc
    ∑ T' ∈ s.powerset, (-1 : R) ^ T'.card * (∏ v ∈ T', f v) * ∏ v ∈ s \ T', (1 + f v)
      = ∑ t ∈ s.powerset, (-1 : R) ^ t.card * (∏ i ∈ s \ t, (1 + f i)) * ∏ i ∈ t, f i :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∏ i ∈ s, ((1 : R) + f i - f i) := (Finset.prod_sub (fun v ↦ (1 : R) + f v) f s).symm
    _ = 1 := Finset.prod_eq_one fun _ _ ↦ by ring

/-- Matrix weight of `cycleSubdigraphPerm r s T'` in `G.coloredPathMatrix x`. -/
lemma permWeight_cycleSubdigraphPerm [Fintype V] [LinearOrder V] [Fintype C]
    {R : Type*} [CommRing R] (G : ColoredDigraph V C) (x : V → C → R)
    {r s : V} (hrs : r < s) {T' : Finset V} (hT' : ∀ t ∈ T', r < t ∧ t < s) :
    LinearSubdigraph.permWeight (G.coloredPathMatrix x) (cycleSubdigraphPerm r s T') =
      w1PairEval G x r s *
        (∏ v ∈ T', ∑ a : C, x v a) *
        (∏ v ∈ (Finset.univ.filter fun g ↦ r < g ∧ g < s) \ T', (1 + ∑ a : C, x v a)) := by
  set σ := cycleSubdigraphPerm r s T'
  let mid := Finset.univ.filter fun g : V ↦ r < g ∧ g < s
  have hT'_sub : T' ⊆ mid := fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT' t ht⟩
  rw [LinearSubdigraph.permWeight_def, prod_univ_split_lt hrs fun g ↦ G.coloredPathMatrix x g (σ g)]
  have hlt :
      ∏ g ∈ Finset.univ.filter (fun g ↦ g < r), G.coloredPathMatrix x g (σ g) =
        ∏ g ∈ Finset.univ.filter (fun g ↦ g < r), (1 + ∑ a : C, x g a) := by
    refine Finset.prod_congr rfl fun g hg ↦ ?_
    rw [Finset.mem_filter] at hg
    rw [cycleSubdigraphPerm_apply_of_notMem hg.2.ne (hg.2.trans hrs).ne
      (fun ht ↦ (hg.2.trans (hT' g ht).1).ne rfl), G.coloredPathMatrix_apply_diag]
  have hgt :
      ∏ g ∈ Finset.univ.filter (fun g ↦ s < g), G.coloredPathMatrix x g (σ g) =
        ∏ g ∈ Finset.univ.filter (fun g ↦ s < g), (1 + ∑ a : C, x g a) := by
    refine Finset.prod_congr rfl fun g hg ↦ ?_
    rw [Finset.mem_filter] at hg
    rw [cycleSubdigraphPerm_apply_of_notMem (hrs.trans hg.2).ne' hg.2.ne'
      (fun ht ↦ ((hT' g ht).2.trans hg.2).ne' rfl), G.coloredPathMatrix_apply_diag]
  have hr_val : G.coloredPathMatrix x r (σ r) =
      ∑ i ∈ @Finset.filter C (fun i ↦ ¬ (G.ofColor i).Adj r s)
        (Classical.decPred _) Finset.univ, x r i := by
    rw [cycleSubdigraphPerm_apply_r hrs hT', G.coloredPathMatrix_apply_of_lt x hrs]
  have hs_val : G.coloredPathMatrix x s (σ s) = ∑ j : C, x s j :=
    G.coloredPathMatrix_apply_of_gt x (cycleSubdigraphPerm_apply_s_lt hrs hT')
  have hmid_split : ∏ v ∈ mid, G.coloredPathMatrix x v (σ v) =
      (∏ v ∈ T', ∑ a : C, x v a) * (∏ v ∈ mid \ T', (1 + ∑ a : C, x v a)) := by
    rw [← Finset.prod_sdiff hT'_sub]
    have h1 : ∏ v ∈ mid \ T', G.coloredPathMatrix x v (σ v) =
        ∏ v ∈ mid \ T', (1 + ∑ a : C, x v a) := by
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_filter] at hv
      rw [cycleSubdigraphPerm_apply_of_notMem hv.1.2.1.ne' hv.1.2.2.ne hv.2,
        G.coloredPathMatrix_apply_diag]
    have h2 : ∏ v ∈ T', G.coloredPathMatrix x v (σ v) = ∏ v ∈ T', ∑ a : C, x v a :=
      Finset.prod_congr rfl fun v hv ↦
        G.coloredPathMatrix_apply_of_gt x (cycleSubdigraphPerm_apply_mem_lt hrs hT' hv)
    rw [h1, h2, mul_comm]
  rw [hlt, hgt, hr_val, hs_val, hmid_split, w1PairEval_def]; ring

/-- Summing the signed weights of the `2^(c - 1)` linear subdigraphs `cycleSubdigraphPerm r s T'`
for `T' ⊆ Finset.Ioo r s` equals `- w1PairEval G x r s`. -/
theorem sum_cycleSubdigraphPerm_eq_neg_w1PairEval [Fintype V] [LinearOrder V]
    [LocallyFiniteOrder V] [Fintype C] {R : Type*} [CommRing R]
    (G : ColoredDigraph V C) (x : V → C → R) {r s : V} (hrs : r < s) :
    ∑ T' ∈ (Finset.Ioo r s).powerset,
        (-1 : R) ^ (Fintype.card V - TauCeti.orbitCount (cycleSubdigraphPerm r s T')) *
          LinearSubdigraph.permWeight (G.coloredPathMatrix x) (cycleSubdigraphPerm r s T') =
      - w1PairEval G x r s := by
  have hIoo : Finset.Ioo r s = Finset.univ.filter fun g : V ↦ r < g ∧ g < s := by ext g; simp
  have hterm : ∀ T' ∈ (Finset.Ioo r s).powerset,
      (-1 : R) ^ (Fintype.card V - TauCeti.orbitCount (cycleSubdigraphPerm r s T')) *
          LinearSubdigraph.permWeight (G.coloredPathMatrix x) (cycleSubdigraphPerm r s T') =
        - w1PairEval G x r s *
          ((-1 : R) ^ T'.card * (∏ v ∈ T', ∑ a : C, x v a) *
            ∏ v ∈ Finset.Ioo r s \ T', (1 + ∑ a : C, x v a)) := by
    intro T' hT'
    rw [Finset.mem_powerset] at hT'
    have hT'_mem : ∀ t ∈ T', r < t ∧ t < s := fun t ht ↦ Finset.mem_Ioo.mp (hT' ht)
    have hr_notMem : r ∉ insert s T' := by
      simp only [Finset.mem_insert, not_or]; exact ⟨hrs.ne, fun hr ↦ (hT'_mem r hr).1.ne rfl⟩
    have hs_notMem : s ∉ T' := fun hs ↦ (hT'_mem s hs).2.ne rfl
    have hcard_le : T'.card + 2 ≤ Fintype.card V := by
      have hc := Finset.card_le_card (Finset.subset_univ (insert r (insert s T')))
      rwa [Finset.card_insert_of_notMem hr_notMem, Finset.card_insert_of_notMem hs_notMem,
        Finset.card_univ] at hc
    have hdiff : Fintype.card V - TauCeti.orbitCount (cycleSubdigraphPerm r s T') =
        T'.card + 1 := by rw [orbitCount_cycleSubdigraphPerm hrs hT']; omega
    rw [hdiff, pow_succ, permWeight_cycleSubdigraphPerm G x hrs hT'_mem, ← hIoo]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    prod_one_add_sub_sum_eq_one (Finset.Ioo r s) (fun v ↦ ∑ a : C, x v a), mul_one]

/-- The orbit counts of the four permutations in the `n = 4, r = 0, s = 3` (`r = 1, s = 4`
1-based) example are `3, 2, 2, 1`. -/
theorem example_r1_s4_orbitCounts :
    TauCeti.orbitCount (cycleSubdigraphPerm (0 : Fin 4) 3 ∅) = 3 ∧
    TauCeti.orbitCount (cycleSubdigraphPerm (0 : Fin 4) 3 {1}) = 2 ∧
    TauCeti.orbitCount (cycleSubdigraphPerm (0 : Fin 4) 3 {2}) = 2 ∧
    TauCeti.orbitCount (cycleSubdigraphPerm (0 : Fin 4) 3 {1, 2}) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using orbitCount_cycleSubdigraphPerm (r := (0 : Fin 4)) (s := 3) (by decide)
      (by decide : (∅ : Finset (Fin 4)) ⊆ Finset.Ioo 0 3)
  · simpa using orbitCount_cycleSubdigraphPerm (r := (0 : Fin 4)) (s := 3) (by decide)
      (by decide : ({1} : Finset (Fin 4)) ⊆ Finset.Ioo 0 3)
  · simpa using orbitCount_cycleSubdigraphPerm (r := (0 : Fin 4)) (s := 3) (by decide)
      (by decide : ({2} : Finset (Fin 4)) ⊆ Finset.Ioo 0 3)
  · simpa using orbitCount_cycleSubdigraphPerm (r := (0 : Fin 4)) (s := 3) (by decide)
      (by decide : ({1, 2} : Finset (Fin 4)) ⊆ Finset.Ioo 0 3)

/-- General $n + 4 \ge 4$, $r = 0, s = 3$ ($r = 1, s = 4$ 1-based) four-subdigraph identity:
the signed weights of the four cycles `(0 3)`, `(0 3 1)`, `(0 3 2)`, and `(0 3 2 1)` on
`Fin (n + 4)` sum to `- w1PairEval G x 0 3`. -/
theorem example_r1_s4_four_subdigraphs_general (n : ℕ) {R : Type*} [Fintype C] [CommRing R]
    (G : ColoredDigraph (Fin (n + 4)) C) (x : Fin (n + 4) → C → R) :
    ((-1 : R) ^ ((n + 4) -
          TauCeti.orbitCount (cycleSubdigraphPerm (0 : Fin (n + 4)) 3 ∅)) *
        LinearSubdigraph.permWeight (G.coloredPathMatrix x)
          (cycleSubdigraphPerm (0 : Fin (n + 4)) 3 ∅)) +
      ((-1 : R) ^ ((n + 4) -
          TauCeti.orbitCount (cycleSubdigraphPerm (0 : Fin (n + 4)) 3 {1})) *
        LinearSubdigraph.permWeight (G.coloredPathMatrix x)
          (cycleSubdigraphPerm (0 : Fin (n + 4)) 3 {1})) +
      ((-1 : R) ^ ((n + 4) -
          TauCeti.orbitCount (cycleSubdigraphPerm (0 : Fin (n + 4)) 3 {2})) *
        LinearSubdigraph.permWeight (G.coloredPathMatrix x)
          (cycleSubdigraphPerm (0 : Fin (n + 4)) 3 {2})) +
      ((-1 : R) ^ ((n + 4) -
          TauCeti.orbitCount (cycleSubdigraphPerm (0 : Fin (n + 4)) 3 {1, 2})) *
        LinearSubdigraph.permWeight (G.coloredPathMatrix x)
          (cycleSubdigraphPerm (0 : Fin (n + 4)) 3 {1, 2})) =
      - w1PairEval G x 0 3 := by
  have hv0 : (0 : Fin (n + 4)).val = 0 := Fin.val_zero _
  have hv1 : (1 : Fin (n + 4)).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 4)]
  have hv2 : (2 : Fin (n + 4)).val = 2 := by simp [Nat.mod_eq_of_lt (by omega : 2 < n + 4)]
  have hv3 : (3 : Fin (n + 4)).val = 3 := by simp [Nat.mod_eq_of_lt (by omega : 3 < n + 4)]
  have h03 : (0 : Fin (n + 4)) < 3 := by rw [Fin.lt_def, hv0, hv3]; omega
  have h12 : (1 : Fin (n + 4)) ≠ 2 := fun h ↦ by have := congrArg Fin.val h; omega
  have hIoo : Finset.Ioo (0 : Fin (n + 4)) 3 = {1, 2} := by
    ext z
    simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.lt_def,
      hv0, hv1, hv2, hv3]
    omega
  have hs2 : ({(2 : Fin (n + 4))} : Finset (Fin (n + 4))).powerset = {∅, {2}} := by
    ext s; rw [Finset.mem_powerset, Finset.subset_singleton_iff]; simp
  have hdisj : Disjoint ({(∅ : Finset (Fin (n + 4))), {2}} : Finset (Finset (Fin (n + 4))))
      (({(∅ : Finset (Fin (n + 4))), {2}} : Finset (Finset (Fin (n + 4)))).image (insert 1)) := by
    rw [Finset.disjoint_left]
    rintro s hs1 hs2'
    rw [Finset.mem_image] at hs2'
    obtain ⟨t, _, rfl⟩ := hs2'
    rcases Finset.mem_insert.mp hs1 with h | h
    · exact Finset.insert_ne_empty 1 t h
    · rw [Finset.mem_singleton] at h
      exact h12 (Finset.mem_singleton.mp (h ▸ Finset.mem_insert_self 1 t))
  have hinj : Set.InjOn (insert (1 : Fin (n + 4)))
      ((({(∅ : Finset (Fin (n + 4))), {2}} : Finset (Finset (Fin (n + 4)))) :
        Set (Finset (Fin (n + 4))))) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    have ha1 : (1 : Fin (n + 4)) ∉ a := by rcases ha with rfl | rfl <;> simp [h12]
    have hb1 : (1 : Fin (n + 4)) ∉ b := by rcases hb with rfl | rfl <;> simp [h12]
    exact (Finset.erase_insert ha1).symm.trans (by rw [hab, Finset.erase_insert hb1])
  have hsum := sum_cycleSubdigraphPerm_eq_neg_w1PairEval G x h03
  rw [hIoo, Finset.powerset_insert, hs2, Finset.sum_union hdisj, Finset.sum_image hinj] at hsum
  have hne02 : (∅ : Finset (Fin (n + 4))) ≠ {2} := (Finset.singleton_ne_empty 2).symm
  rw [Finset.sum_pair hne02, Finset.sum_pair hne02] at hsum
  have h1s : insert (1 : Fin (n + 4)) (∅ : Finset (Fin (n + 4))) = {1} := by simp
  simp only [Fintype.card_fin] at hsum
  rw [h1s] at hsum
  rw [← hsum]
  abel

/-- Concrete `n = 4, r = 0, s = 3` (`r = 1, s = 4` 1-based) four-subdigraph identity: the signed
weights of the cycles `(0 3)`, `(0 3 1)`, `(0 3 2)`, and `(0 3 2 1)` sum to `- w1PairEval G x 0 3`.
-/
theorem example_r1_s4_four_subdigraphs {R : Type*} [Fintype C] [CommRing R]
    (G : ColoredDigraph (Fin 4) C) (x : Fin 4 → C → R) :
    ((-1 : R) ^ (4 - TauCeti.orbitCount (cycleSubdigraphPerm (0 : Fin 4) 3 ∅)) *
        LinearSubdigraph.permWeight (G.coloredPathMatrix x)
          (cycleSubdigraphPerm (0 : Fin 4) 3 ∅)) +
      ((-1 : R) ^ (4 - TauCeti.orbitCount (cycleSubdigraphPerm (0 : Fin 4) 3 {1})) *
        LinearSubdigraph.permWeight (G.coloredPathMatrix x)
          (cycleSubdigraphPerm (0 : Fin 4) 3 {1})) +
      ((-1 : R) ^ (4 - TauCeti.orbitCount (cycleSubdigraphPerm (0 : Fin 4) 3 {2})) *
        LinearSubdigraph.permWeight (G.coloredPathMatrix x)
          (cycleSubdigraphPerm (0 : Fin 4) 3 {2})) +
      ((-1 : R) ^ (4 - TauCeti.orbitCount (cycleSubdigraphPerm (0 : Fin 4) 3 {1, 2})) *
        LinearSubdigraph.permWeight (G.coloredPathMatrix x)
          (cycleSubdigraphPerm (0 : Fin 4) 3 {1, 2})) =
      - w1PairEval G x 0 3 :=
  example_r1_s4_four_subdigraphs_general 0 G x

end W1AndLinearSubdigraphs

end

end ColoredDigraph

end Papers.arxiv_2204_03367
