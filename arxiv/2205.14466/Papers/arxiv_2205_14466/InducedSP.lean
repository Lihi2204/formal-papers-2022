module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuya Chiba and Michitaka Furuya,
"Ramsey-type problems on induced covers and induced partitions toward the Gyárfás–Sumner
conjecture", arXiv:2205.14466 (v2; Journal of Graph Theory, 2024,
https://doi.org/10.1002/jgt.23124), https://arxiv.org/abs/2205.14466. Original paper copyright (c)
2022–2024 Shuya Chiba and Michitaka Furuya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2205_14466.LayerDecomp

import Mathlib.Data.Finset.Sort

/-!
# Induced SP-Covers/Partitions and Main Sufficiency Bounds (`arXiv:2205.14466`)

Formalization of Claim 3.2 (`\label{cl2-rev-1}`), Claims 3.6–3.8 (`\label{cl2.4}`, `\label{cl2.4+}`,
`\label{cl2.5}`), Propositions 3.1–3.2 (`\label{mainthm-2}`, `\label{remark-mainthm-2}`,
`\label{mainthm-star/path}`), and the isometric path sufficiency bounds for Theorem 5.2 in
Chiba–Furuya (`arXiv:2205.14466v2`, `main.tex`: L1641–1695, L3342–3630).

**Axiom scope**: All declarations in this module—including `cl2_rev_1_one`, `cl2_rev_1_two`,
`cInspc`, `cInsc`, `cInpc`, `cIspc`, `cl2_5_one`, `cl2_5_two`, `exists_isometricSPCover_le`,
`mainthm_2_i`, `mainthm_star_path_i`, `mainthm_star_path_iii`, and `mainthm_isometric_i` (via
`SimpleGraph.isChiBoundedFor_subdividedStar`), as well as `cInspp`, `cInsp`, `cInpp`, `cIspp`,
`cl2_4_*`, `cl2_4_plus_*`, `cl2_5_three`, `cl2_5_three_of_F4_F5`, `cl2_5_four`,
`exists_isometricSPPartition_le`, `mainthm_2_ii`, `mainthm_star_path_ii`,
`mainthm_star_path_iv`, and `mainthm_isometric_ii`—are proved strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

**Main declarations**: `Xli`, `cl2_4_partition`, `cl2_4_adj`, `cl2_4_subset_Q`,
`cl2_4_Xli_eq_singleton`, `cl2_4_ncard_bfsLayer_le_of_F4_F5`, `cl2_4_ncard_Xli_le`,
`cl2_4_ncard_bfsLayer_le`, `LayerDecomp.J'set`, `cl2_4_plus_cover`, `cl2_4_plus_partition`,
`cl2_rev_1_one`, `cl2_rev_1_two`, `LayerDecomp.Lset`, `LayerDecomp.pSeq`, `LayerDecomp.I'set`,
`cl2_5_one`–`cl2_5_four`, `cl2_5_three_of_F4_F5`, `cInspc`, `cInspp`, `cInsc`, `cInsp`, `cInpc`,
`cInpp`, `cIspc`, `cIspp`, `exists_isometricSPCover_le`, `exists_isometricSPPartition_le`,
`mainthm_2_i`–`ii`, `mainthm_star_path_i`–`iv`, `mainthm_isometric_i`–`ii`.
-/

@[expose] public section

namespace Papers.arxiv_2205_14466

open SimpleGraph

/-! ### 1. Claim 3.6 (`cl2.4`): Layer Partitioning, Adjacency, and Size Bounds -/

section Claim36

/-- For `4 ≤ n`, the off-diagonal Ramsey quantity `R(n - 1, n) - 1` is at least `1`. -/
lemma one_le_nu_sub {n : ℕ} (hn : 4 ≤ n) : 1 ≤ cliqueRamsey (n - 1) n - 1 := by
  have := three_le_cliqueRamsey_pred_self (by omega : 3 ≤ n); omega

private lemma adj_branch_iff_zero {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 1 ≤ n)
    {x : V} {u : Fin n → V} (hu0 : G.Adj x (u ⟨0, hn⟩))
    (hun : ∀ r : Fin n, 0 < r.val → ¬ G.Adj x (u r)) (r : Fin n) : G.Adj x (u r) ↔ r.val = 0 :=
  ⟨fun h ↦ by_contra fun hne ↦ hun r (Nat.pos_of_ne_zero hne) h,
    fun h ↦ (show r = ⟨0, hn⟩ from Fin.ext h) ▸ hu0⟩

private lemma false_of_graphF4_or_F5_parts {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hn : 1 ≤ n) (hF4 : G.IsInducedSubgraphFree (graphF4 n))
    (hF5 : G.IsInducedSubgraphFree (graphF5 n)) (x₁ x₂ : V) (y z : Fin n → V)
    (hx_ne : x₁ ≠ x₂) (hy_inj : Function.Injective y) (hz_inj : Function.Injective z)
    (hy_x : ∀ r, y r ≠ x₁ ∧ y r ≠ x₂) (hz_x : ∀ s, z s ≠ x₁ ∧ z s ≠ x₂) (hyz_ne : ∀ r s, y r ≠ z s)
    (hy_adj : ∀ r₁ r₂, G.Adj (y r₁) (y r₂) ↔ r₁.val + 1 = r₂.val ∨ r₂.val + 1 = r₁.val)
    (hz_adj : ∀ s₁ s₂, G.Adj (z s₁) (z s₂) ↔ s₁.val + 1 = s₂.val ∨ s₂.val + 1 = s₁.val)
    (hyz_nadj : ∀ r s, ¬ G.Adj (y r) (z s))
    (hx₁_y0 : G.Adj x₁ (y ⟨0, hn⟩)) (hx₁_z0 : G.Adj x₁ (z ⟨0, hn⟩))
    (hx₁_yn : ∀ r : Fin n, 0 < r.val → ¬ G.Adj x₁ (y r))
    (hx₁_zn : ∀ s : Fin n, 0 < s.val → ¬ G.Adj x₁ (z s))
    (hx₂_y0 : G.Adj x₂ (y ⟨0, hn⟩)) (hx₂_z0 : G.Adj x₂ (z ⟨0, hn⟩))
    (hx₂_yn : ∀ r : Fin n, 0 < r.val → ¬ G.Adj x₂ (y r))
    (hx₂_zn : ∀ s : Fin n, 0 < s.val → ¬ G.Adj x₂ (z s)) : False := by
  classical
  let f : FTwoAttachVert n → V
    | .inl false => x₁ | .inl true => x₂ | .inr (false, r) => y r | .inr (true, s) => z s
  have hinj : Function.Injective f := by
    rintro ((_ | _) | ⟨_ | _, r⟩) ((_ | _) | ⟨_ | _, s⟩) h <;> dsimp only [f] at h <;> first
      | rfl | exact absurd h hx_ne | exact absurd h hx_ne.symm
      | exact absurd h (hy_x r).1 | exact absurd h (hy_x r).2 | exact absurd h (hz_x r).1
      | exact absurd h (hz_x r).2 | exact absurd h.symm (hy_x s).1 | exact absurd h.symm (hy_x s).2
      | exact absurd h.symm (hz_x s).1 | exact absurd h.symm (hz_x s).2
      | exact absurd h (hyz_ne r s) | exact absurd h.symm (hyz_ne s r)
      | exact congrArg (fun k ↦ Sum.inr (false, k)) (hy_inj h)
      | exact congrArg (fun k ↦ Sum.inr (true, k)) (hz_inj h)
  let H : SimpleGraph (FTwoAttachVert n) := if G.Adj x₁ x₂ then graphF5 n else graphF4 n
  have b1 := adj_branch_iff_zero hn hx₁_y0 hx₁_yn; have b2 := adj_branch_iff_zero hn hx₁_z0 hx₁_zn
  have b3 := adj_branch_iff_zero hn hx₂_y0 hx₂_yn; have b4 := adj_branch_iff_zero hn hx₂_z0 hx₂_zn
  have hrel : ∀ a b : FTwoAttachVert n, G.Adj (f a) (f b) ↔ H.Adj a b := by
    rintro ((_ | _) | ⟨_ | _, r⟩) ((_ | _) | ⟨_ | _, s⟩) <;> dsimp only [f, H] <;>
      split_ifs with hxx <;> first
        | exact iff_of_false (G.loopless.irrefl _) (by simp) | exact iff_of_true hxx (by simp)
        | exact iff_of_true hxx.symm (by simp) | exact iff_of_false hxx (by simp)
        | exact iff_of_false (fun h ↦ hxx h.symm) (by simp)
        | simpa [Fin.ext_iff] using b1 s | simpa [Fin.ext_iff] using b2 s
        | simpa [Fin.ext_iff] using b3 s | simpa [Fin.ext_iff] using b4 s
        | (rw [adj_comm]; simpa [Fin.ext_iff] using b1 r)
        | (rw [adj_comm]; simpa [Fin.ext_iff] using b3 r)
        | (rw [adj_comm]; simpa [Fin.ext_iff] using b2 r)
        | (rw [adj_comm]; simpa [Fin.ext_iff] using b4 r)
        | simpa [graphF5_adj_inr_inr, graphF4_adj_inr_inr] using hy_adj r s
        | simpa [graphF5_adj_inr_inr, graphF4_adj_inr_inr] using hyz_nadj r s
        | (rw [adj_comm]; simpa [graphF5_adj_inr_inr, graphF4_adj_inr_inr] using hyz_nadj s r)
        | simpa [graphF5_adj_inr_inr, graphF4_adj_inr_inr] using hz_adj r s
  by_cases hxx : G.Adj x₁ x₂
  · exact ((isInducedSubgraphFree_iff _ _).mp hF5).false
      ⟨⟨f, hinj⟩, fun {a b} ↦ by simpa [H, hxx] using hrel a b⟩
  · exact ((isInducedSubgraphFree_iff _ _).mp hF4).false
      ⟨⟨f, hinj⟩, fun {a b} ↦ by simpa [H, hxx] using hrel a b⟩

private lemma false_of_graphF3_parts {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hn : 1 ≤ n) (hF3 : G.IsInducedSubgraphFree (graphF3 n)) (u y z : Fin n → V)
    (hu_inj : Function.Injective u) (hy_inj : Function.Injective y) (hz_inj : Function.Injective z)
    (hu_y : ∀ k r, u k ≠ y r) (hu_z : ∀ k s, u k ≠ z s) (hyz_ne : ∀ r s, y r ≠ z s)
    (hu_indep : ∀ k₁ k₂, ¬ G.Adj (u k₁) (u k₂))
    (hy_adj : ∀ r₁ r₂, G.Adj (y r₁) (y r₂) ↔ r₁.val + 1 = r₂.val ∨ r₂.val + 1 = r₁.val)
    (hz_adj : ∀ s₁ s₂, G.Adj (z s₁) (z s₂) ↔ s₁.val + 1 = s₂.val ∨ s₂.val + 1 = s₁.val)
    (hyz_nadj : ∀ r s, ¬ G.Adj (y r) (z s))
    (hu_y0 : ∀ k, G.Adj (u k) (y ⟨0, hn⟩)) (hu_z0 : ∀ k, G.Adj (u k) (z ⟨0, hn⟩))
    (hu_yn : ∀ k (r : Fin n), 0 < r.val → ¬ G.Adj (u k) (y r))
    (hu_zn : ∀ k (s : Fin n), 0 < s.val → ¬ G.Adj (u k) (z s)) : False := by
  let f : FNBranchVert n → V
    | .inl k => u k | .inr (false, r) => y r | .inr (true, s) => z s
  have hinj : Function.Injective f := by
    rintro (k₁ | ⟨_ | _, r⟩) (k₂ | ⟨_ | _, s⟩) h <;> dsimp only [f] at h <;> first
      | exact congrArg Sum.inl (hu_inj h) | exact absurd h (hu_y k₁ s)
      | exact absurd h (hu_z k₁ s) | exact absurd h.symm (hu_y k₂ r)
      | exact absurd h.symm (hu_z k₂ r) | exact absurd h (hyz_ne r s)
      | exact absurd h.symm (hyz_ne s r) | exact congrArg (fun m ↦ Sum.inr (false, m)) (hy_inj h)
      | exact congrArg (fun m ↦ Sum.inr (true, m)) (hz_inj h)
  have by' := fun k ↦ adj_branch_iff_zero hn (hu_y0 k) (hu_yn k)
  have bz' := fun k ↦ adj_branch_iff_zero hn (hu_z0 k) (hu_zn k)
  have hrel : ∀ {a b : FNBranchVert n}, G.Adj (f a) (f b) ↔ (graphF3 n).Adj a b := by
    rintro (k₁ | ⟨_ | _, r⟩) (k₂ | ⟨_ | _, s⟩) <;> dsimp only [f] <;> first
      | exact iff_of_false (hu_indep k₁ k₂) (by simp)
      | simpa [Fin.ext_iff] using by' k₁ s | simpa [Fin.ext_iff] using bz' k₁ s
      | (rw [adj_comm]; simpa [Fin.ext_iff] using by' k₂ r)
      | (rw [adj_comm]; simpa [Fin.ext_iff] using bz' k₂ r)
      | simpa [graphF3_adj_inr_inr] using hy_adj r s
      | simpa [graphF3_adj_inr_inr] using hyz_nadj r s
      | (rw [adj_comm]; simpa [graphF3_adj_inr_inr] using hyz_nadj s r)
      | simpa [graphF3_adj_inr_inr] using hz_adj r s
  exact (isInducedSubgraphFree_iff _ _).mp hF3 |>.false ⟨⟨f, hinj⟩, hrel⟩

section
variable {V : Type*} [Finite V] {G : SimpleGraph V} {x₀ : V} {n : ℕ}

/-- The subset `X^{(l)}_i` of `X_i` consisting of vertices adjacent to `Q_l`. -/
def Xli (d : LayerDecomp G x₀ n) (l i : ℕ) : Set V :=
  {y ∈ bfsLayer G x₀ i | (G.neighborSet y ∩ {z : V | z ∈ (d.Q l).support}).Nonempty}

lemma Xli_def (d : LayerDecomp G x₀ n) (l i : ℕ) : Xli d l i =
    {y ∈ bfsLayer G x₀ i | (G.neighborSet y ∩ {z : V | z ∈ (d.Q l).support}).Nonempty} := rfl

@[simp, grind =] lemma mem_Xli (d : LayerDecomp G x₀ n) (l i : ℕ) (y : V) : y ∈ Xli d l i ↔
    y ∈ bfsLayer G x₀ i ∧ (G.neighborSet y ∩ {z : V | z ∈ (d.Q l).support}).Nonempty := Iff.rfl

private lemma Jset_bounds {d : LayerDecomp G x₀ n} {h l i : ℕ} (hl1 : 1 ≤ l) (hlh : l ≤ h)
    (hh : h ≤ d.h₀) (hi : i ∈ d.Jset h) : 2 * n + 1 ≤ i ∧ i + n + 1 ≤ d.k l := by
  rw [d.Jset_of_mem (hl1.trans hlh) hh, Finset.mem_Icc] at hi
  have hk_low : 2 * n ≤ d.k (h + 1) := (lt_or_eq_of_le hh).elim
    (fun hlt ↦ by have := d.le_k (by omega : 1 ≤ h + 1) hlt; omega) (· ▸ d.k_last.ge)
  have := d.k_le_of_le hl1 hlh hh; have := d.le_k (hl1.trans hlh) hh; omega

lemma getVert_mem_Xli (d : LayerDecomp G x₀ n) {l i : ℕ} (hl1 : 1 ≤ l) (hl₀ : l ≤ d.h₀)
    (hi1 : 1 ≤ i) (hi : i ≤ d.k l) : (d.Q l).getVert i ∈ Xli d l i := by
  have hQl := d.Q_isGeodesic hl1 hl₀
  have hlen := Walk.IsGeodesic.length_eq_of_mem_bfsLayer hQl (d.w_mem_bfsLayer hl1 hl₀)
  have hadj := (d.Q l).adj_getVert_succ (i := i - 1) (by omega)
  rw [show i - 1 + 1 = i by omega] at hadj
  exact ⟨Walk.IsGeodesic.getVert_mem_bfsLayer hQl (hlen.symm ▸ hi),
    (d.Q l).getVert (i - 1), hadj.symm, (d.Q l).getVert_mem_support _⟩

/-- Claim 3.6(1) (`\label{cl2.4}` (1)): for `1 ≤ h ≤ d.h₀` and `i ∈ d.Jset h`, `bfsLayer G x₀ i`
is the pairwise disjoint union of `Xli d l i` over `1 ≤ l ≤ h`. -/
theorem cl2_4_partition (hF1 : G.IsInducedSubgraphFree (graphF1 n))
    (hF2 : G.IsInducedSubgraphFree (graphF2 n)) (d : LayerDecomp G x₀ n) {h i : ℕ}
    (hh1 : 1 ≤ h) (hh : h ≤ d.h₀) (hi : i ∈ d.Jset h) :
    bfsLayer G x₀ i = (⋃ l ∈ Finset.Icc 1 h, Xli d l i) ∧
      (Finset.Icc 1 h : Set ℕ).PairwiseDisjoint (fun l ↦ Xli d l i) := by
  have hn2 := d.two_le_n
  have haux : ∀ {l₁ l₂}, 1 ≤ l₁ → l₁ < l₂ → l₂ ≤ h → Disjoint (Xli d l₁ i) (Xli d l₂ i) :=
    fun {l₁ l₂} hl₁ hlt hl₂ ↦ Set.disjoint_left.mpr fun y ⟨hy_lay, hnbr₁⟩ ⟨_, y', hyy', hy'Q₂⟩ ↦ by
      obtain ⟨hi_low, hi_up₁⟩ := Jset_bounds hl₁ (hlt.le.trans hl₂) hh hi
      obtain ⟨_, hi_up₂⟩ := Jset_bounds (by omega : 1 ≤ l₂) hl₂ hh hi
      have hl₂₀ := hl₂.trans hh; have hl₁₀ := hlt.le.trans hl₂₀
      have hdisj := d.cl2_3_disjoint hl₁ hlt hl₂₀
      have := d.k_le_sub_of_lt hl₁ hlt hl₂₀; have := d.le_k (by omega : 1 ≤ l₂) hl₂₀
      have hy'_ne_x₀ : y' ≠ x₀ := fun heq ↦ not_adj_of_mem_bfsLayer hy_lay
        (self_mem_bfsLayer_zero G x₀) (Or.inr (by omega)) (heq ▸ hyy')
      have hnbr'_empty : G.neighborSet y' ∩ {z : V | z ∈ (d.Q l₁).support} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hy'z, hzQ₁⟩ ↦ by
          by_cases hzx₀ : z = x₀
          · rcases mem_bfsLayer_of_adj hy_lay hyy' with h' | h' | h' <;>
              exact not_adj_of_mem_bfsLayer h' (self_mem_bfsLayer_zero G x₀)
                (Or.inr (by rw [mem_bfsLayer] at h'; omega)) (hzx₀ ▸ hy'z)
          · exact hdisj.2 z hzQ₁ hzx₀ y' hy'Q₂ hy'_ne_x₀ hy'z.symm
      have hi'_band : i - 1 ≤ G.dist x₀ y' ∧ G.dist x₀ y' ≤ i + 1 := by
        rcases mem_bfsLayer_of_adj hy_lay hyy' with h' | h' | h' <;>
          · rw [mem_bfsLayer] at h'; omega
      exact cl2_1_nonadj (by omega) (by omega) hi_up₁ (by omega) (by omega) hF1 hF2
        (d.w_mem_bfsLayer hl₁ hl₁₀) (d.Q_isGeodesic hl₁ hl₁₀)
        hy_lay hnbr₁ (rfl : y' ∈ bfsLayer G x₀ (G.dist x₀ y')) hnbr'_empty hyy'
  refine ⟨Set.Subset.antisymm (fun y hy ↦ let ⟨l, hl, hnbr⟩ := d.cl2_3_minus hh1 hh hi hy
      Set.mem_biUnion hl ⟨hy, hnbr⟩) (fun y hy ↦ let ⟨_, _, hyl⟩ := Set.mem_iUnion₂.mp hy; hyl.1),
    fun l₁ hl₁ l₂ hl₂ hne ↦ by rw [Finset.coe_Icc, Set.mem_Icc] at hl₁ hl₂; exact
      (lt_or_gt_of_ne hne).elim (fun h ↦ haux hl₁.1 h hl₂.2) fun h ↦ (haux hl₂.1 h hl₁.2).symm⟩

/-- Claim 3.6(2) (`\label{cl2.4}` (2)): if `i, i + 1 ∈ d.Jset h` and `1 ≤ l ≤ h ≤ d.h₀`, then
every `y ∈ Xli d l i` is adjacent to every `y' ∈ Xli d l (i + 1)`. -/
theorem cl2_4_adj (hF1 : G.IsInducedSubgraphFree (graphF1 n))
    (hF2 : G.IsInducedSubgraphFree (graphF2 n)) (d : LayerDecomp G x₀ n) {h l i : ℕ}
    (hl1 : 1 ≤ l) (hlh : l ≤ h) (hh : h ≤ d.h₀) (hi : i ∈ d.Jset h) (hi1 : i + 1 ∈ d.Jset h)
    {y y' : V} (hy : y ∈ Xli d l i) (hy' : y' ∈ Xli d l (i + 1)) : G.Adj y y' := by
  have hn2 := d.two_le_n; have hl₀ := hlh.trans hh
  have hQl := d.Q_isGeodesic hl1 hl₀; have hwl := d.w_mem_bfsLayer hl1 hl₀
  have hQlen := Walk.IsGeodesic.length_eq_of_mem_bfsLayer hQl hwl
  obtain ⟨hi_low, hi_up⟩ := Jset_bounds hl1 hlh hh hi
  obtain ⟨_, hi1_up⟩ := Jset_bounds hl1 hlh hh hi1
  obtain ⟨hy_pred, hy_succ⟩ :=
    cl2_1_adj_getVert (by omega) (by omega) hi_up hF1 hF2 hwl hQl hy.1 hy.2
  obtain ⟨_, hy'_succ⟩ :=
    cl2_1_adj_getVert (by omega) (by omega) hi1_up hF1 hF2 hwl hQl hy'.1 hy'.2
  let Q' : G.Walk x₀ (d.w l) :=
    ((d.Q l).take (i - 1)).append (.cons hy_pred.symm (.cons hy_succ ((d.Q l).drop (i + 1))))
  have hQ'len : Q'.length = d.k l := by simp [Q', hQlen]; omega
  have hQ'_geo : Q'.IsGeodesic := by rw [Walk.isGeodesic_iff, hQ'len]; exact hwl.symm
  have hQ'_i2 : Q'.getVert (i + 2) = (d.Q l).getVert (i + 2) := by
    simp only [Q', Walk.getVert_append', Walk.take_length, hQlen,
      min_eq_left (by omega : i - 1 ≤ d.k l), show ¬ i + 2 ≤ i - 1 by omega, ↓reduceIte,
      show i + 2 - (i - 1) = 1 + 2 by omega, Walk.getVert_cons_succ, Walk.drop_getVert]
  have hQ'_i : Q'.getVert i = y := by
    simp [Q', Walk.getVert_append', hQlen, min_eq_left (by omega : i - 1 ≤ d.k l),
      show ¬ i ≤ i - 1 by omega, show i - (i - 1) = 1 by omega]
  obtain ⟨hy'_pred, _⟩ := cl2_1_adj_getVert (by omega) (by omega) hi1_up hF1 hF2 hwl hQ'_geo hy'.1
    ⟨Q'.getVert (i + 2), hQ'_i2 ▸ hy'_succ, Q'.getVert_mem_support _⟩
  rw [show i + 1 - 1 = i by omega, hQ'_i] at hy'_pred; exact hy'_pred.symm

private lemma Q_branches_adj_facts {d : LayerDecomp G x₀ n} {l i : ℕ} (hl1 : 1 ≤ l) (hl₀ : l ≤ d.h₀)
    (hi_low : n + 1 ≤ i) (hi_up : i + n + 1 ≤ d.k l) :
    let Q := d.Q l; let y : Fin n → V := fun r ↦ Q.getVert (i - 1 - r.val)
    let z : Fin n → V := fun s ↦ Q.getVert (i + 1 + s.val)
    Function.Injective y ∧ Function.Injective z ∧ (∀ r s, y r ≠ z s) ∧
    (∀ r₁ r₂, G.Adj (y r₁) (y r₂) ↔ r₁.val + 1 = r₂.val ∨ r₂.val + 1 = r₁.val) ∧
    (∀ s₁ s₂, G.Adj (z s₁) (z s₂) ↔ s₁.val + 1 = s₂.val ∨ s₂.val + 1 = s₁.val) ∧
    (∀ r s, ¬ G.Adj (y r) (z s)) ∧
    ∀ {w : V}, w ∈ bfsLayer G x₀ i → (∀ r, w ≠ y r) ∧ (∀ s, w ≠ z s) ∧
      (∀ r : Fin n, 0 < r.val → ¬ G.Adj w (y r)) ∧ (∀ s : Fin n, 0 < s.val → ¬ G.Adj w (z s)) := by
  intro Q y z; have hQl := d.Q_isGeodesic hl1 hl₀
  have hQlen := Walk.IsGeodesic.length_eq_of_mem_bfsLayer hQl (d.w_mem_bfsLayer hl1 hl₀)
  have hget : ∀ {a b}, a ≤ d.k l → b ≤ d.k l → Q.getVert a = Q.getVert b → a = b :=
    fun ha hb ↦ hQl.isPath.getVert_injOn (hQlen.symm ▸ ha) (hQlen.symm ▸ hb)
  have hadj_Q : ∀ {a b}, a ≤ d.k l → b ≤ d.k l →
      (G.Adj (Q.getVert a) (Q.getVert b) ↔ a + 1 = b ∨ b + 1 = a) := fun ha hb ↦
    Walk.IsGeodesic.adj_getVert_iff hQl (hQlen.symm ▸ ha) (hQlen.symm ▸ hb)
  have hlay_Q : ∀ {m}, m ≤ d.k l → Q.getVert m ∈ bfsLayer G x₀ m := fun hm ↦
    Walk.IsGeodesic.getVert_mem_bfsLayer hQl (hQlen.symm ▸ hm)
  refine ⟨fun _ _ h ↦ Fin.ext (by have := hget (by omega) (by omega) h; omega),
    fun _ _ h ↦ Fin.ext (by have := hget (by omega) (by omega) h; omega),
    fun _ _ h ↦ by have := hget (by omega) (by omega) h; omega,
    fun _ _ ↦ by rw [hadj_Q (by omega) (by omega)]; omega,
    fun _ _ ↦ by rw [hadj_Q (by omega) (by omega)]; omega,
    fun _ _ ↦ by rw [hadj_Q (by omega) (by omega)]; omega, fun {w} hw ↦ ⟨fun r h ↦ ?_,
      fun s h ↦ ?_, fun r hr ↦ not_adj_of_mem_bfsLayer hw (hlay_Q (by omega)) (Or.inr (by omega)),
      fun s hs ↦ not_adj_of_mem_bfsLayer hw (hlay_Q (by omega)) (Or.inl (by omega))⟩⟩
  · have hl := hlay_Q (m := i - 1 - r.val) (by omega); rw [h] at hw
    dsimp only [y] at hw; rw [mem_bfsLayer] at hw hl; omega
  · have hl := hlay_Q (m := i + 1 + s.val) (by omega); rw [h] at hw
    dsimp only [z] at hw; rw [mem_bfsLayer] at hw hl; omega

/-- Claim 3.6(5) (`\label{cl2.4}` (5)): under
`{F^{(1)}_n, F^{(2)}_n, F^{(4)}_n, F^{(5)}_n}`-freeness (without `K_n`- or `F^{(3)}_n`-freeness),
every vertex of `bfsLayer G x₀ i` (`i ∈ d.Jset h`) lies on some geodesic `d.Q l` (`1 ≤ l ≤ h`). -/
theorem cl2_4_subset_Q (hF1 : G.IsInducedSubgraphFree (graphF1 n))
    (hF2 : G.IsInducedSubgraphFree (graphF2 n)) (hF4 : G.IsInducedSubgraphFree (graphF4 n))
    (hF5 : G.IsInducedSubgraphFree (graphF5 n)) (d : LayerDecomp G x₀ n) {h i : ℕ}
    (hh1 : 1 ≤ h) (hh : h ≤ d.h₀) (hi : i ∈ d.Jset h) :
    bfsLayer G x₀ i ⊆ ⋃ l ∈ Finset.Icc 1 h, {z : V | z ∈ (d.Q l).support} := by
  have hn2 := d.two_le_n; intro y hy; by_contra hy_not
  obtain ⟨l, hl, hnbr⟩ := d.cl2_3_minus hh1 hh hi hy
  have hlI := Finset.mem_Icc.mp hl; have hl₀ := hlI.2.trans hh
  obtain ⟨hi_low, hi_up⟩ := Jset_bounds hlI.1 hlI.2 hh hi
  have hQl := d.Q_isGeodesic hlI.1 hl₀; have hwl := d.w_mem_bfsLayer hlI.1 hl₀
  have hQlen := Walk.IsGeodesic.length_eq_of_mem_bfsLayer hQl hwl
  obtain ⟨hy_pred, hy_succ⟩ := cl2_1_adj_getVert (by omega) (by omega) hi_up hF1 hF2 hwl hQl hy hnbr
  obtain ⟨hy_inj, hz_inj, hyz_ne, hy_adj, hz_adj, hyz_nadj, hQ_br⟩ :=
    Q_branches_adj_facts hlI.1 hl₀ (by omega) hi_up (d := d)
  have hiQ : i + 1 ≤ (d.Q l).length := by omega
  obtain ⟨hx₁_r, hx₁_s, hx₁_rn, hx₁_sn⟩ :=
    hQ_br (Walk.IsGeodesic.getVert_mem_bfsLayer hQl (by omega : i ≤ (d.Q l).length))
  obtain ⟨hx₂_r, hx₂_s, hx₂_rn, hx₂_sn⟩ := hQ_br hy
  exact false_of_graphF4_or_F5_parts (by omega : 1 ≤ n) hF4 hF5 ((d.Q l).getVert i) y
    (fun r ↦ (d.Q l).getVert (i - 1 - r.val)) (fun s ↦ (d.Q l).getVert (i + 1 + s.val))
    (fun h ↦ hy_not (Set.mem_biUnion hl (h ▸ (d.Q l).getVert_mem_support _)))
    hy_inj hz_inj (fun r ↦ ⟨(hx₁_r r).symm, (hx₂_r r).symm⟩)
    (fun s ↦ ⟨(hx₁_s s).symm, (hx₂_s s).symm⟩) hyz_ne hy_adj hz_adj hyz_nadj
    (by simpa using (Walk.IsGeodesic.adj_getVert_iff hQl (i := i) (j := i - 1)
      (by omega) (by omega)).mpr (Or.inr (by omega)))
    (by simpa using (Walk.IsGeodesic.adj_getVert_iff hQl (i := i) (j := i + 1)
      (by omega) hiQ).mpr (Or.inl rfl))
    hx₁_rn hx₁_sn (by simpa using hy_pred) (by simpa using hy_succ) hx₂_rn hx₂_sn

/-- Under `{F^{(1)}_n, F^{(2)}_n, F^{(4)}_n, F^{(5)}_n}`-freeness, each `Xli d l i`
(`1 ≤ l ≤ h ≤ d.h₀`, `i ∈ d.Jset h`) is the singleton `{(d.Q l).getVert i}`. -/
theorem cl2_4_Xli_eq_singleton (hF1 : G.IsInducedSubgraphFree (graphF1 n))
    (hF2 : G.IsInducedSubgraphFree (graphF2 n)) (hF4 : G.IsInducedSubgraphFree (graphF4 n))
    (hF5 : G.IsInducedSubgraphFree (graphF5 n)) (d : LayerDecomp G x₀ n) {h l i : ℕ}
    (hl1 : 1 ≤ l) (hlh : l ≤ h) (hh : h ≤ d.h₀) (hi : i ∈ d.Jset h) :
    Xli d l i = {(d.Q l).getVert i} := by
  have hn2 := d.two_le_n; obtain ⟨hi_low, hi_up⟩ := Jset_bounds hl1 hlh hh hi
  ext y; refine ⟨fun hy ↦ ?_,
    fun hy ↦ hy ▸ getVert_mem_Xli d hl1 (hlh.trans hh) (by omega) (by omega)⟩
  obtain ⟨l', hl', hyQ'⟩ := Set.mem_iUnion₂.mp
    (cl2_4_subset_Q hF1 hF2 hF4 hF5 d (hl1.trans hlh) hh hi hy.1)
  have hl'I := Finset.mem_Icc.mp hl'; obtain ⟨_, hi_up'⟩ := Jset_bounds hl'I.1 hl'I.2 hh hi
  obtain ⟨_, rfl⟩ := Walk.IsGeodesic.eq_getVert_of_mem_support_mem_bfsLayer
    (d.Q_isGeodesic hl'I.1 (hl'I.2.trans hh)) hyQ' hy.1
  have hmem' := getVert_mem_Xli d (l := l') (i := i) hl'I.1 (hl'I.2.trans hh) (by omega) (by omega)
  have hl_eq : l = l' := by_contra fun hne ↦ Set.disjoint_left.mp ((cl2_4_partition hF1 hF2 d
    (hl1.trans hlh) hh hi).2 (Finset.mem_Icc.mpr ⟨hl1, hlh⟩) hl' hne) hy hmem'; subst hl_eq; rfl

/-- Under `{F^{(1)}_n, F^{(2)}_n, F^{(4)}_n, F^{(5)}_n}`-freeness (without `K_n`- or
`F^{(3)}_n`-freeness), `(bfsLayer G x₀ i).ncard ≤ h` for `1 ≤ h ≤ d.h₀` and `i ∈ d.Jset h`. -/
theorem cl2_4_ncard_bfsLayer_le_of_F4_F5 (hF1 : G.IsInducedSubgraphFree (graphF1 n))
    (hF2 : G.IsInducedSubgraphFree (graphF2 n)) (hF4 : G.IsInducedSubgraphFree (graphF4 n))
    (hF5 : G.IsInducedSubgraphFree (graphF5 n)) (d : LayerDecomp G x₀ n) {h i : ℕ}
    (hh1 : 1 ≤ h) (hh : h ≤ d.h₀) (hi : i ∈ d.Jset h) : (bfsLayer G x₀ i).ncard ≤ h := by
  classical
  rw [(cl2_4_partition hF1 hF2 d hh1 hh hi).1]
  let S : Finset V := (Finset.Icc 1 h).image (fun l ↦ (d.Q l).getVert i)
  have hsub : (⋃ l ∈ Finset.Icc 1 h, Xli d l i) ⊆ (S : Set V) := fun y hy ↦ by
    obtain ⟨l, hl, hyl⟩ := Set.mem_iUnion₂.mp hy; have hlI := Finset.mem_Icc.mp hl
    rw [cl2_4_Xli_eq_singleton hF1 hF2 hF4 hF5 d hlI.1 hlI.2 hh hi] at hyl
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨l, hl, hyl.symm⟩)
  exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_coe_finset S)).trans
    (Finset.card_image_le.trans (by simp [Nat.card_Icc]))

private lemma three_le_n_of_cliqueFree (d : LayerDecomp G x₀ n) (hK : G.CliqueFree n) : 3 ≤ n := by
  by_contra! hlt; have hn2 : n = 2 := by have := d.two_le_n; omega
  subst hn2; have hlen := Walk.IsGeodesic.length_eq_of_mem_bfsLayer
    (d.Q_isGeodesic le_rfl d.one_le_h₀) (d.w_mem_bfsLayer le_rfl d.one_le_h₀)
  have hk1 : 5 ≤ (d.Q 1).length := by have := d.le_k le_rfl d.one_le_h₀; omega
  have hadj := (d.Q 1).adj_getVert_succ (i := 0) (by omega); classical
  exact hK {(d.Q 1).getVert 0, (d.Q 1).getVert 1} ⟨fun a ha b hb hab ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact (hab rfl).elim | exact hadj | exact hadj.symm, Finset.card_pair hadj.ne⟩

/-- Claim 3.6(3) (`\label{cl2.4}` (3)): under `{K_n, F^{(1)}_n, F^{(2)}_n, F^{(3)}_n}`-freeness,
`(Xli d l i).ncard ≤ cliqueRamsey (n - 1) n - 1` for `1 ≤ l ≤ h ≤ d.h₀` and `i ∈ d.Jset h`. -/
theorem cl2_4_ncard_Xli_le (hK : G.CliqueFree n) (hF1 : G.IsInducedSubgraphFree (graphF1 n))
    (hF2 : G.IsInducedSubgraphFree (graphF2 n)) (hF3 : G.IsInducedSubgraphFree (graphF3 n))
    (d : LayerDecomp G x₀ n) {h l i : ℕ} (hl1 : 1 ≤ l) (hlh : l ≤ h) (hh : h ≤ d.h₀)
    (hi : i ∈ d.Jset h) : (Xli d l i).ncard ≤ cliqueRamsey (n - 1) n - 1 := by
  have hn3 := three_le_n_of_cliqueFree d hK; have h3R := three_le_cliqueRamsey_pred_self hn3
  classical
  by_contra! hgt; set N := cliqueRamsey (n - 1) n
  let S₀ : Finset V := (Set.toFinite (Xli d l i)).toFinset
  have hS₀_card : N ≤ S₀.card := by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; omega
  obtain ⟨emb₀⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin N) ≤ Fintype.card S₀ by simpa using hS₀_card)
  let emb : Fin N ↪ V := emb₀.trans (Function.Embedding.subtype _)
  have hemb_mem : ∀ k, emb k ∈ Xli d l i := fun k ↦ (Set.Finite.mem_toFinset _).mp (emb₀ k).2
  have hl₀ := hlh.trans hh; obtain ⟨hi_low, hi_up⟩ := Jset_bounds hl1 hlh hh hi
  have hQl := d.Q_isGeodesic hl1 hl₀; have hwl := d.w_mem_bfsLayer hl1 hl₀
  have h_adj_nbr : ∀ y ∈ Xli d l i,
      G.Adj y ((d.Q l).getVert (i - 1)) ∧ G.Adj y ((d.Q l).getVert (i + 1)) := fun y hy ↦
    cl2_1_adj_getVert (by omega) (by omega) hi_up hF1 hF2 hwl hQl hy.1 hy.2
  let H : SimpleGraph (Fin N) := G.comap emb
  rcases isEdgeRamsey₂_iff.mp ((isEdgeRamsey₂_top_cliqueRamsey (n - 1) n).symm :
      (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey₂ _ _) H.toTopEdgeLabeling with h0 | h1
  · rw [H.toTopEdgeLabeling_labelGraph_compl] at h0; obtain ⟨f⟩ := h0
    let u : Fin n → V := fun k ↦ emb (f k); have hu := fun k ↦ hemb_mem (f k)
    obtain ⟨hy_inj, hz_inj, hyz_ne, hy_adj, hz_adj, hyz_nadj, hQ_br⟩ :=
      Q_branches_adj_facts hl1 hl₀ (by omega) hi_up (d := d)
    exact false_of_graphF3_parts (by omega : 1 ≤ n) hF3 u
      (fun r ↦ (d.Q l).getVert (i - 1 - r.val)) (fun s ↦ (d.Q l).getVert (i + 1 + s.val))
      (emb.injective.comp f.injective) hy_inj hz_inj (fun k ↦ (hQ_br (hu k).1).1)
      (fun k ↦ (hQ_br (hu k).1).2.1) hyz_ne (fun k₁ k₂ hadj ↦ ((compl_adj H (f k₁) (f k₂)).mp
        (f.toHom.map_adj (fun h ↦ G.loopless.irrefl _ (h ▸ hadj)))).2 hadj)
      hy_adj hz_adj hyz_nadj (fun k ↦ by simpa using (h_adj_nbr _ (hu k)).1)
      (fun k ↦ by simpa using (h_adj_nbr _ (hu k)).2)
      (fun k ↦ (hQ_br (hu k).1).2.2.1) (fun k ↦ (hQ_br (hu k).1).2.2.2)
  · rw [H.toTopEdgeLabeling_labelGraph] at h1; obtain ⟨g⟩ := h1
    let vpred := (d.Q l).getVert (i - 1)
    let K : Finset V := insert vpred (Finset.univ.image (fun k : Fin (n - 1) ↦ emb (g k)))
    have hinj_g : Function.Injective (fun k : Fin (n - 1) ↦ emb (g k)) :=
      fun _ _ h ↦ g.injective (emb.injective h)
    have hK_card : K.card = n := by
      rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun k hk ↦ G.ne_of_adj (h_adj_nbr _ (hemb_mem (g k))).1 hk),
        Finset.card_image_of_injective _ hinj_g, Finset.card_fin]; omega
    refine hK K ⟨fun a ha b hb hab ↦ ?_, hK_card⟩
    simp only [K, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range] at ha hb
    rcases ha with rfl | ⟨k₁, rfl⟩ <;> rcases hb with rfl | ⟨k₂, rfl⟩ <;> first
      | exact (hab rfl).elim | exact (h_adj_nbr _ (hemb_mem (g k₂))).1.symm
      | exact (h_adj_nbr _ (hemb_mem (g k₁))).1 | exact g.toHom.map_adj (fun h ↦ hab (h ▸ rfl))

/-- Claim 3.6(4) (`\label{cl2.4}` (4)): under `{K_n, F^{(1)}_n, F^{(2)}_n, F^{(3)}_n}`-freeness,
`(bfsLayer G x₀ i).ncard ≤ h * (cliqueRamsey (n - 1) n - 1)` for `1 ≤ h ≤ d.h₀` and
`i ∈ d.Jset h`. -/
theorem cl2_4_ncard_bfsLayer_le (hK : G.CliqueFree n) (hF1 : G.IsInducedSubgraphFree (graphF1 n))
    (hF2 : G.IsInducedSubgraphFree (graphF2 n)) (hF3 : G.IsInducedSubgraphFree (graphF3 n))
    (d : LayerDecomp G x₀ n) {h i : ℕ} (hh1 : 1 ≤ h) (hh : h ≤ d.h₀) (hi : i ∈ d.Jset h) :
    (bfsLayer G x₀ i).ncard ≤ h * (cliqueRamsey (n - 1) n - 1) := by
  classical
  let S (l : ℕ) : Finset V := (Set.toFinite (Xli d l i)).toFinset
  rw [(cl2_4_partition hF1 hF2 d hh1 hh hi).1, show (⋃ l ∈ Finset.Icc 1 h, Xli d l i) =
    ((Finset.Icc 1 h).biUnion S : Finset V) by ext; simp [S], Set.ncard_coe_finset]
  refine (Finset.card_biUnion_le.trans (Finset.sum_le_sum (g := fun _ ↦
    cliqueRamsey (n - 1) n - 1) fun l hl ↦ ?_)).trans (by simp [Nat.card_Icc])
  have hlI := Finset.mem_Icc.mp hl; rw [← Set.ncard_coe_finset (S l), Set.Finite.coe_toFinset]
  exact cl2_4_ncard_Xli_le hK hF1 hF2 hF3 d hlI.1 hlI.2 hh hi

end

end Claim36

/-! ### 2. Claim 3.7 (`cl2.4+`): Isometric Path Covers and Partitions of `J'_h` -/

section Claim37

variable {V : Type*} [Finite V] {G : SimpleGraph V} {x₀ : V} {n : ℕ}

namespace LayerDecomp

/-- Reduced gap interval `J'_h = J_h \ {m_h - 1}` for `1 ≤ h ≤ d.h₀`. -/
def J'set (d : LayerDecomp G x₀ n) (h : ℕ) : Finset ℕ := d.Jset h \ {d.mset h - 1}
lemma J'set_def (d : LayerDecomp G x₀ n) (h : ℕ) : d.J'set h = d.Jset h \ {d.mset h - 1} := rfl
lemma J'set_subset (d : LayerDecomp G x₀ n) (h : ℕ) : d.J'set h ⊆ d.Jset h := Finset.sdiff_subset

lemma J'set_eq_Icc (d : LayerDecomp G x₀ n) {h : ℕ} (hh1 : 1 ≤ h) (hh : h ≤ d.h₀) :
    d.J'set h = Finset.Icc (d.k (h + 1) + 1) (d.mset h - 2) := by
  rw [J'set_def, d.Jset_eq_Icc_mset hh1 hh]; have := d.two_mul_n_add_one_le_mset hh1 hh
  ext i; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]; omega

end LayerDecomp

private lemma isIsometricPathSet_walkOfStepSeq {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {x₀ : V} {a b : ℕ} (hab : a ≤ b)
    (vert : Fin (b - a + 1) → V) (hadj : ∀ r : Fin (b - a), G.Adj (vert r.castSucc) (vert r.succ))
    (h0 : vert 0 ∈ bfsLayer G x₀ a) (hlast : vert (Fin.last (b - a)) ∈ bfsLayer G x₀ b) :
    IsIsometricPathSet G (Set.range vert) := by
  refine ⟨_, _, walkOfStepSeq vert hadj, Walk.isGeodesic_of_bfsLayer_length_eq hconn hab h0
    hlast (length_walkOfStepSeq vert hadj), Set.ext fun v ↦ ⟨fun hv ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩⟩
  · obtain ⟨r, rfl, hlt⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    have hle : r ≤ b - a := (length_walkOfStepSeq vert hadj) ▸ hlt
    exact ⟨⟨r, Nat.lt_succ_of_le hle⟩, (getVert_walkOfStepSeq vert hadj r hle).symm⟩
  · change v ∈ (walkOfStepSeq vert hadj).support
    rw [← hr, ← getVert_walkOfStepSeq vert hadj r.val (Nat.le_of_lt_succ r.isLt)]
    exact (walkOfStepSeq vert hadj).getVert_mem_support _

/-- Claim 3.7(1) (`\label{cl2.4+}` (1)): under `{K_n, F^{(1)}_n, F^{(2)}_n, F^{(3)}_n}`-freeness,
`⋃ i ∈ d.J'set h, bfsLayer G x₀ i` is covered by at most `h * (R(n - 1, n) - 1)` isometric paths
in `G`. -/
theorem cl2_4_plus_cover (hconn : G.Connected) (hK : G.CliqueFree n)
    (hF1 : G.IsInducedSubgraphFree (graphF1 n)) (hF2 : G.IsInducedSubgraphFree (graphF2 n))
    (hF3 : G.IsInducedSubgraphFree (graphF3 n)) (d : LayerDecomp G x₀ n) {h : ℕ}
    (hh1 : 1 ≤ h) (hh : h ≤ d.h₀) :
    ∃ fam : Finset (Set V), fam.card ≤ h * (cliqueRamsey (n - 1) n - 1) ∧
      (∀ S ∈ fam, IsIsometricPathSet G S) ∧ (⋃ S ∈ fam, S) = ⋃ i ∈ d.J'set h, bfsLayer G x₀ i := by
  classical
  rcases (d.J'set h).eq_empty_or_nonempty with h_empty | h_ne
  · exact ⟨∅, by simp, by simp, by simp [h_empty]⟩
  · rw [d.J'set_eq_Icc hh1 hh] at h_ne ⊢
    let a := d.k (h + 1) + 1; let b := d.mset h - 2; let m := b - a
    let ν := cliqueRamsey (n - 1) n - 1
    have hab : a ≤ b := let ⟨_, hi⟩ := h_ne; (Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2
    have hhi : ∀ {i}, i ∈ Finset.Icc a b → i ∈ d.Jset h :=
      fun hi ↦ d.J'set_subset h (d.J'set_eq_Icc hh1 hh ▸ hi)
    let S (l i : ℕ) : Finset V := (Set.toFinite (Xli d l i)).toFinset
    have hS_pos : ∀ {l i}, l ∈ Finset.Icc 1 h → i ∈ Finset.Icc a b → 1 ≤ (S l i).card :=
      fun {l i} hl hi ↦ have hn2 := d.two_le_n; have hlI := Finset.mem_Icc.mp hl
        have := Jset_bounds hlI.1 hlI.2 hh (hhi hi); Finset.card_pos.mpr ⟨_,
          (Set.Finite.mem_toFinset _).mpr (getVert_mem_Xli d hlI.1 (hlI.2.trans hh)
            (by omega) (by omega))⟩
    have hS_le : ∀ {l i}, l ∈ Finset.Icc 1 h → i ∈ Finset.Icc a b → (S l i).card ≤ ν :=
      fun {l i} hl hi ↦ by have hlI := Finset.mem_Icc.mp hl; rw [← Set.ncard_coe_finset (S l i),
        Set.Finite.coe_toFinset]; exact cl2_4_ncard_Xli_le hK hF1 hF2 hF3 d hlI.1 hlI.2 hh (hhi hi)
    let e (l i : ℕ) : ↥(S l i) ≃ Fin (S l i).card :=
      (Fintype.equivFin ↥(S l i)).trans (finCongr (Fintype.card_coe (S l i)))
    let vert (l : ℕ) (hl : l ∈ Finset.Icc 1 h) (j : Fin ν) (r : Fin (m + 1)) : V :=
      have hrI : a + r.val ∈ Finset.Icc a b :=
        Finset.mem_Icc.mpr ⟨by omega, by have := r.isLt; dsimp only [m] at this; omega⟩
      ((e l (a + r.val)).symm ⟨min j.val ((S l (a + r.val)).card - 1),
        Nat.lt_of_le_of_lt (min_le_right _ _) (by have := hS_pos hl hrI; omega)⟩).1
    have hvert : ∀ l hl j r, vert l hl j r ∈ Xli d l (a + r.val) :=
      fun l hl j r ↦ (Set.Finite.mem_toFinset _).mp ((e l (a + r.val)).symm _).2
    let fam : Finset (Set V) := ((Finset.Icc 1 h).attach ×ˢ (Finset.univ : Finset (Fin ν))).image
      fun p ↦ Set.range (vert p.1.1 p.1.2 p.2)
    refine ⟨fam, Finset.card_image_le.trans (by simp [ν, Finset.card_product, Nat.card_Icc]),
      fun U hU ↦ ?_, Set.ext fun v ↦ ?_⟩
    · obtain ⟨⟨⟨l, hl⟩, j⟩, -, rfl⟩ := Finset.mem_image.mp hU; have hlI := Finset.mem_Icc.mp hl
      exact isIsometricPathSet_walkOfStepSeq hconn hab (vert l hl j) (fun r ↦ by
        have := r.isLt; have := Fin.val_castSucc r; have := Fin.val_succ r; dsimp only [m] at *
        exact cl2_4_adj hF1 hF2 d hlI.1 hlI.2 hh (hhi (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
          (hhi (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) (hvert l hl j _) (hvert l hl j _))
        (hvert l hl j 0).1 (by simpa [m, show a + (b - a) = b by omega] using
          (hvert l hl j (Fin.last m)).1)
    · simp only [Set.mem_iUnion, exists_prop, fam, Finset.mem_image, Finset.mem_product,
        Finset.mem_attach, Finset.mem_univ, and_self, true_and, Prod.exists, Subtype.exists]
      refine ⟨fun ⟨_, ⟨l, hl, j, rfl⟩, r, hr⟩ ↦ ⟨a + r.val, Finset.mem_Icc.mpr ⟨by omega, by
          have := r.isLt; dsimp only [m] at this; omega⟩, hr ▸ (hvert l hl j r).1⟩,
        fun ⟨i, hi, hvi⟩ ↦ ?_⟩
      obtain ⟨l, hl, hvX⟩ :=
        Set.mem_iUnion₂.mp ((cl2_4_partition hF1 hF2 d hh1 hh (hhi hi)).1 ▸ hvi)
      let k : Fin (S l i).card := e l i ⟨v, (Set.Finite.mem_toFinset _).mpr hvX⟩
      let j : Fin ν := ⟨k.val, lt_of_lt_of_le k.isLt (hS_le hl hi)⟩
      have hiI := Finset.mem_Icc.mp hi; let r : Fin (m + 1) := ⟨i - a, by dsimp only [m]; omega⟩
      have hi_eq : a + r.val = i := by dsimp only [r]; omega
      refine ⟨Set.range (vert l hl j), ⟨l, hl, j, rfl⟩, r, ?_⟩
      have haux : ∀ {i'}, i' = i → ∀ idx : Fin (S l i').card, idx.val = k.val →
          ((e l i').symm idx).1 = v := fun {i'} hi' idx hidx ↦ by
        subst i'; rw [Fin.ext hidx]; exact congrArg Subtype.val ((e l i).symm_apply_apply _)
      exact haux hi_eq _ (min_eq_left (Nat.le_pred_of_lt (hi_eq.symm ▸ k.isLt)))

/-- Claim 3.7(2) (`\label{cl2.4+}` (2)): under `{F^{(1)}_n, F^{(2)}_n, F^{(4)}_n, F^{(5)}_n}`-
freeness (without `K_n`- or `F^{(3)}_n`-freeness), `⋃ i ∈ d.J'set h, bfsLayer G x₀ i` is
partitioned by at most `h` isometric paths in `G`. -/
theorem cl2_4_plus_partition (hconn : G.Connected)
    (hF1 : G.IsInducedSubgraphFree (graphF1 n)) (hF2 : G.IsInducedSubgraphFree (graphF2 n))
    (hF4 : G.IsInducedSubgraphFree (graphF4 n)) (hF5 : G.IsInducedSubgraphFree (graphF5 n))
    (d : LayerDecomp G x₀ n) {h : ℕ} (hh1 : 1 ≤ h) (hh : h ≤ d.h₀) :
    ∃ fam : Finset (Set V), fam.card ≤ h ∧ (∀ S ∈ fam, IsIsometricPathSet G S) ∧
      (fam : Set (Set V)).PairwiseDisjoint id ∧
      (⋃ S ∈ fam, S) = ⋃ i ∈ d.J'set h, bfsLayer G x₀ i := by
  classical
  rcases (d.J'set h).eq_empty_or_nonempty with h_empty | h_ne
  · exact ⟨∅, by simp, by simp, by simp, by simp [h_empty]⟩
  · rw [d.J'set_eq_Icc hh1 hh] at h_ne ⊢
    let a := d.k (h + 1) + 1; let b := d.mset h - 2; let m := b - a
    have hab : a ≤ b := let ⟨_, hi⟩ := h_ne; (Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2
    have hhi : ∀ {i}, i ∈ Finset.Icc a b → i ∈ d.Jset h :=
      fun hi ↦ d.J'set_subset h (d.J'set_eq_Icc hh1 hh ▸ hi)
    have hQinfo : ∀ l ∈ Finset.Icc 1 h, (d.Q l).IsGeodesic ∧ (d.Q l).length = d.k l ∧
        b + n + 1 ≤ d.k l := fun l hl ↦
      have hlI := Finset.mem_Icc.mp hl; have hQl := d.Q_isGeodesic hlI.1 (hlI.2.trans hh)
      ⟨hQl, Walk.IsGeodesic.length_eq_of_mem_bfsLayer hQl (d.w_mem_bfsLayer hlI.1 (hlI.2.trans hh)),
       (Jset_bounds hlI.1 hlI.2 hh (hhi (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))).2⟩
    let f (l : ℕ) (r : Fin (m + 1)) : V := (d.Q l).getVert (a + r.val)
    have hR_sub_Q : ∀ l ∈ Finset.Icc 1 h, ∀ v ∈ Set.range (f l),
        v ∈ (d.Q l).support ∧ ∃ i ∈ Finset.Icc a b, v ∈ bfsLayer G x₀ i := by
      rintro l hl v ⟨r, rfl⟩; have hr := r.isLt; dsimp only [m] at hr
      obtain ⟨hQl, hlen, hup⟩ := hQinfo l hl
      exact ⟨(d.Q l).getVert_mem_support _, a + r.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Walk.IsGeodesic.getVert_mem_bfsLayer hQl (by omega)⟩
    let fam : Finset (Set V) := (Finset.Icc 1 h).image fun l ↦ Set.range (f l)
    refine ⟨fam, Finset.card_image_le.trans (by simp [Nat.card_Icc]), fun U hU ↦ ?_,
      fun U₁ hU₁ U₂ hU₂ hne ↦ ?_, Set.ext fun v ↦ ?_⟩
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hU; obtain ⟨hQl, hlen, hup⟩ := hQinfo l hl
      exact isIsometricPathSet_walkOfStepSeq hconn hab (f l) (fun r ↦ by
        have hr := r.isLt; have hrc : r.castSucc.val = r.val := rfl
        have hrs : r.succ.val = r.val + 1 := rfl; dsimp only [f]
        rw [show a + r.succ.val = a + r.castSucc.val + 1 by omega]
        exact (d.Q l).adj_getVert_succ (by omega))
        (Walk.IsGeodesic.getVert_mem_bfsLayer hQl (by omega)) (by
          have hba : a + (b - a) = b := by omega
          simpa [f, m, hba] using Walk.IsGeodesic.getVert_mem_bfsLayer hQl (by omega))
    · obtain ⟨l₁, hl₁, rfl⟩ := Finset.mem_image.mp hU₁
      obtain ⟨l₂, hl₂, rfl⟩ := Finset.mem_image.mp hU₂
      have hl₁I := Finset.mem_Icc.mp hl₁; have hl₂I := Finset.mem_Icc.mp hl₂
      refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
      obtain ⟨hvQ₁, i, hi, hvi⟩ := hR_sub_Q l₁ hl₁ v hv₁; obtain ⟨hvQ₂, _⟩ := hR_sub_Q l₂ hl₂ v hv₂
      have hvi_pos : 1 ≤ i := by have := Jset_bounds hl₁I.1 hl₁I.2 hh (hhi hi); omega
      have hv_ne_x₀ : v ≠ x₀ := by
        rintro rfl; rw [mem_bfsLayer, SimpleGraph.dist_self] at hvi; omega
      have hinter : {z : V | z ∈ (d.Q l₁).support} ∩ {z : V | z ∈ (d.Q l₂).support} = {x₀} :=
        (lt_or_gt_of_ne fun heq : l₁ = l₂ ↦ hne (congrArg (fun l ↦ Set.range (f l)) heq)).elim
          (fun hlt ↦ (d.cl2_3_disjoint hl₁I.1 hlt (hl₂I.2.trans hh)).1)
          (fun hlt ↦ Set.inter_comm _ _ ▸ (d.cl2_3_disjoint hl₂I.1 hlt (hl₁I.2.trans hh)).1)
      exact hv_ne_x₀ (Set.mem_singleton_iff.mp (hinter.subset ⟨hvQ₁, hvQ₂⟩))
    · simp only [Set.mem_iUnion, exists_prop, fam, Finset.mem_image]
      refine ⟨fun ⟨_, ⟨l, hl, rfl⟩, hv⟩ ↦ let ⟨_, i, hi, hvi⟩ := hR_sub_Q l hl v hv; ⟨i, hi, hvi⟩,
        fun ⟨i, hi, hvi⟩ ↦ ?_⟩
      obtain ⟨l, hl, hvQ⟩ :=
        Set.mem_iUnion₂.mp (cl2_4_subset_Q hF1 hF2 hF4 hF5 d hh1 hh (hhi hi) hvi)
      have hlI := Finset.mem_Icc.mp hl; have hiI := Finset.mem_Icc.mp hi
      obtain ⟨_, rfl⟩ := Walk.IsGeodesic.eq_getVert_of_mem_support_mem_bfsLayer
        (d.Q_isGeodesic hlI.1 (hlI.2.trans hh)) hvQ hvi
      have hia : a + (⟨i - a, by dsimp only [m]; omega⟩ : Fin (m + 1)).val = i := by dsimp; omega
      exact ⟨Set.range (f l), ⟨l, hl, rfl⟩, ⟨i - a, by dsimp only [m]; omega⟩,
        congrArg (d.Q l).getVert hia⟩

end Claim37

/-! ### 3. Claim 3.2 (`cl2-rev-1`) and Claim 3.8 (`cl2.5`): Induced Star Covers and Partitions -/

section Claim38

private lemma cliqueFree_induce {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hK : G.CliqueFree n) (A : Set V) : (G.induce A).CliqueFree n :=
  (isInducedSubgraphFree_top_iff_cliqueFree_fin n).mp
    (((isInducedSubgraphFree_top_iff_cliqueFree_fin n).mpr hK).induce A)

private lemma exists_bfsLayer_pred_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {x₀ x : V} {i : ℕ} (hi : 1 ≤ i) (hx : x ∈ bfsLayer G x₀ i) :
    ∃ y ∈ bfsLayer G x₀ (i - 1), G.Adj y x := by
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist x₀ x
  have hlen := Walk.IsGeodesic.length_eq_of_mem_bfsLayer hw hx
  have hadj := w.adj_getVert_succ (i := i - 1) (by rw [hlen]; omega)
  rw [show i - 1 + 1 = i by omega, show w.getVert i = x by rw [← hlen, Walk.getVert_length]] at hadj
  exact ⟨w.getVert (i - 1), Walk.IsGeodesic.getVert_mem_bfsLayer hw (by rw [hlen]; omega), hadj⟩

private noncomputable def bfsParent {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (x₀ x : V) : V :=
  if h : 1 ≤ G.dist x₀ x then
    (exists_bfsLayer_pred_adj hconn h (rfl : x ∈ bfsLayer G x₀ (G.dist x₀ x))).choose else x

private lemma bfsParent_spec {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {x₀ x : V} (hx : 1 ≤ G.dist x₀ x) :
    G.dist x₀ (bfsParent G hconn x₀ x) = G.dist x₀ x - 1 ∧ G.Adj (bfsParent G hconn x₀ x) x := by
  simp only [bfsParent, hx, ↓reduceDIte]
  exact (exists_bfsLayer_pred_adj hconn hx (rfl : x ∈ bfsLayer G x₀ (G.dist x₀ x))).choose_spec

private lemma bfsParent_iter_spec {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {x₀ : V} : ∀ (k : ℕ) {x : V}, k ≤ G.dist x₀ x →
      G.dist x₀ ((bfsParent G hconn x₀)^[k] x) = G.dist x₀ x - k ∧
      ∀ (A : Set V), (∀ m ≤ k, (bfsParent G hconn x₀)^[m] x ∈ A) →
        ∃ (hxA : x ∈ A) (hpkA : (bfsParent G hconn x₀)^[k] x ∈ A)
          (w : (G.induce A).Walk ⟨(bfsParent G hconn x₀)^[k] x, hpkA⟩ ⟨x, hxA⟩), w.length = k
  | 0, _, _ => ⟨by simp, fun _ hA ↦ ⟨hA 0 le_rfl, hA 0 le_rfl, .nil, rfl⟩⟩
  | k + 1, x, hdist => by
    obtain ⟨hdk, hwk⟩ := bfsParent_iter_spec hconn (x₀ := x₀) k (x := x) (by omega)
    obtain ⟨hd_next, hadj_next⟩ :=
      bfsParent_spec hconn (x₀ := x₀) (x := (bfsParent G hconn x₀)^[k] x) (by omega)
    refine ⟨by rw [Function.iterate_succ_apply', hd_next, hdk]; omega, fun A hA ↦ ?_⟩
    obtain ⟨hxA, _, wk, hlenk⟩ := hwk A fun m hm ↦ hA m (Nat.le_succ_of_le hm)
    have hadj' : G.Adj ((bfsParent G hconn x₀)^[k + 1] x) ((bfsParent G hconn x₀)^[k] x) := by
      rw [Function.iterate_succ_apply']; exact hadj_next
    exact ⟨hxA, hA (k + 1) le_rfl,
      Walk.cons (show (G.induce A).Adj _ ⟨_, hA k (Nat.le_succ k)⟩ from hadj') wk,
      by rw [Walk.length_cons, hlenk]⟩

private lemma cl2_rev_1_decomp {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (x₀ : V) {i i' : ℕ} (hii' : i ≤ i') :
    let A := ⋃ j ∈ Finset.Icc i i', bfsLayer G x₀ j
    ∃ (rootSet : Finset V) (comp : V → Set ↥A),
      (rootSet : Set V) = bfsLayer G x₀ i ∧ (∀ z : ↥A, ∃ u ∈ rootSet, z ∈ comp u) ∧
      (rootSet : Set V).PairwiseDisjoint comp ∧
      ∀ u ∈ rootSet, ∃ r : ↥(comp u), ((G.induce A).induce (comp u)).Connected ∧
        ∀ z : ↥(comp u), ((G.induce A).induce (comp u)).dist r z ≤ i' - i := by
  classical
  intro A; let p := bfsParent G hconn x₀
  let rootFn (x : V) : V := p^[G.dist x₀ x - i] x
  let rootSet : Finset V := (Set.toFinite (bfsLayer G x₀ i)).toFinset
  let comp (u : V) : Set ↥A := {z : ↥A | rootFn z.1 = u}
  have hroot_mem : ∀ z : ↥A, rootFn z.1 ∈ rootSet := fun ⟨z, hz⟩ ↦ by
    obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.mp hz; rw [Finset.mem_Icc] at hj
    rw [mem_bfsLayer] at hzj; rw [← Finset.mem_coe, Set.Finite.coe_toFinset, mem_bfsLayer]
    have hspec := (bfsParent_iter_spec hconn (x₀ := x₀) (j - i) (x := z) (by omega)).1
    change G.dist x₀ (p^[G.dist x₀ z - i] z) = i; rw [hzj, hspec]; omega
  refine ⟨rootSet, comp, Set.Finite.coe_toFinset _, fun z ↦ ⟨rootFn z.1, hroot_mem z, rfl⟩,
    fun u₁ _ u₂ _ hne ↦ Set.disjoint_left.mpr fun z h₁ h₂ ↦ hne (h₁.symm.trans h₂), fun u hu ↦ ?_⟩
  have hui : u ∈ bfsLayer G x₀ i := (Set.Finite.mem_toFinset _).mp hu
  let r : ↥(comp u) := ⟨⟨u, Set.mem_biUnion (Finset.mem_Icc.mpr ⟨le_rfl, hii'⟩) hui⟩, by
    change rootFn u = u; have hdu : G.dist x₀ u = i := hui; simp [rootFn, hdu]⟩
  have hreach : ∀ z : ↥(comp u),
      ∃ w : ((G.induce A).induce (comp u)).Walk r z, w.length ≤ i' - i := by
    rintro ⟨⟨z, hz⟩, hzu⟩; obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.mp hz
    rw [Finset.mem_Icc] at hj; rw [mem_bfsLayer] at hzj
    let T : Set V := {v : V | ∃ hv : v ∈ A, ⟨v, hv⟩ ∈ comp u}
    have hsub_inv : ∀ m ≤ j - i, p^[m] z ∈ T := fun m hm ↦ by
      have hdm := (bfsParent_iter_spec hconn (x₀ := x₀) m (x := z) (by omega)).1
      refine ⟨Set.mem_biUnion (x := j - m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (by rw [mem_bfsLayer, hdm, hzj]), ?_⟩
      have hEq : G.dist x₀ (p^[m] z) - i + m = G.dist x₀ z - i := by rw [hdm, hzj]; omega
      change p^[G.dist x₀ (p^[m] z) - i] (p^[m] z) = u; rwa [← Function.iterate_add_apply, hEq]
    obtain ⟨_, _, w, hwlen⟩ :=
      (bfsParent_iter_spec hconn (x₀ := x₀) (j - i) (x := z) (by omega)).2 T hsub_inv
    let eIso : G.induce T ≃g (G.induce A).induce (comp u) := ⟨⟨fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2.2⟩,
      fun v ↦ ⟨v.1.1, v.1.2, v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    have hpk_eq : p^[j - i] z = u := by dsimp only [comp] at hzu; simpa [rootFn, hzj] using hzu
    exact ⟨(w.map eIso.toHom).copy (Subtype.ext (Subtype.ext hpk_eq)) rfl,
      by simp [Walk.length_copy, Walk.length_map, hwlen]; omega⟩
  exact ⟨r, { preconnected := fun z₁ z₂ ↦ let ⟨w₁, _⟩ := hreach z₁; let ⟨w₂, _⟩ := hreach z₂
    Reachable.trans (.symm ⟨w₁⟩) ⟨w₂⟩, nonempty := ⟨r⟩ },
    fun z ↦ let ⟨w, hw⟩ := hreach z; (dist_le w).trans hw⟩

/-- Claim 3.2(1) (`\label{cl2-rev-1}` (1)): for `i ≤ i'`, the induced subgraph on BFS layers
`i` through `i'` satisfies `insc ≤ |X_i| * c_1(n, 2 * (i' - i))`. -/
theorem cl2_rev_1_one {V : Type*} [Finite V] {G : SimpleGraph V} {x₀ : V} {n i i' : ℕ}
    (hn : 3 ≤ n) (hconn : G.Connected) (hK : G.CliqueFree n)
    (hS : G.IsInducedSubgraphFree (subdividedStarOneGraph n))
    (hF1 : G.IsInducedSubgraphFree (graphF1 n)) (hii' : i ≤ i') :
    insc (G.induce (⋃ j ∈ Finset.Icc i i', bfsLayer G x₀ j)) ≤
      (bfsLayer G x₀ i).ncard * c1Bound n (2 * (i' - i)) := by
  obtain ⟨rootSet, comp, hrootSet, hcov, -, hcomp⟩ := cl2_rev_1_decomp hconn x₀ hii'
  refine (insc_le_sum_of_biUnion hcov).trans ((Finset.sum_le_sum (g := fun _ ↦
    c1Bound n (2 * (i' - i))) fun u hu ↦ let ⟨_, hconnu, heccu⟩ := hcomp u hu
    (prop_indstar_one_of_exists_ecc_le hn hconnu (cliqueFree_induce (cliqueFree_induce hK _) _)
      ((hS.induce _).induce _) ((hF1.induce _).induce _) heccu).trans
      (c1Bound_mono (by omega))).trans ?_)
  simp [← hrootSet]

/-- Claim 3.2(2) (`\label{cl2-rev-1}` (2)): for `i ≤ i'`, if `G` is `{K_n, S^*_n, \tilde{S}_n}`-free
then the induced subgraph on BFS layers `i` through `i'` satisfies
`insp ≤ |X_i| * c_2(n, 2 * (i' - i))`. -/
theorem cl2_rev_1_two {V : Type*} [Finite V] {G : SimpleGraph V} {x₀ : V} {n i i' : ℕ}
    (hn : 3 ≤ n) (hconn : G.Connected) (hK : G.CliqueFree n)
    (hS : G.IsInducedSubgraphFree (subdividedStarOneGraph n))
    (hStilde : G.IsInducedSubgraphFree (triangleStarGraph n)) (hii' : i ≤ i') :
    insp (G.induce (⋃ j ∈ Finset.Icc i i', bfsLayer G x₀ j)) ≤
      (bfsLayer G x₀ i).ncard * c2Bound n (2 * (i' - i)) := by
  obtain ⟨rootSet, comp, hrootSet, hcov, hdisj, hcomp⟩ := cl2_rev_1_decomp hconn x₀ hii'
  refine (insp_le_sum_of_disjoint_biUnion hcov hdisj).trans ((Finset.sum_le_sum (g := fun _ ↦
    c2Bound n (2 * (i' - i))) fun u hu ↦ let ⟨_, hconnu, heccu⟩ := hcomp u hu
    (prop_indstar_two_of_exists_ecc_le hn hconnu (cliqueFree_induce (cliqueFree_induce hK _) _)
      ((hS.induce _).induce _) ((hStilde.induce _).induce _) heccu).trans
      (c2Bound_mono (by omega))).trans ?_)
  simp [← hrootSet]

namespace LayerDecomp

section LAndIPrime

variable {V : Type*} [Finite V] {G : SimpleGraph V} {x₀ : V} {n : ℕ} (d : LayerDecomp G x₀ n)

/-- Indices `h ∈ {1, ..., d.h₀}` whose gap layer interval `d.Jset h` is nonempty. -/
def Lset : Finset ℕ := (Finset.Icc 1 d.h₀).filter fun h ↦ (d.Jset h).Nonempty
lemma Lset_def : d.Lset = (Finset.Icc 1 d.h₀).filter fun h ↦ (d.Jset h).Nonempty := rfl
lemma Lset_subset : d.Lset ⊆ Finset.Icc 1 d.h₀ := Finset.filter_subset _ _
lemma Lset_card_le : d.Lset.card ≤ 2 :=
  (Finset.card_le_card d.Lset_subset).trans (by simpa [Nat.card_Icc] using d.h₀_le)

lemma Lset_nonempty (hd : 4 * n + 3 ≤ bfsEcc G x₀) : d.Lset.Nonempty := by
  by_contra h_empty; rw [Finset.not_nonempty_iff_eq_empty] at h_empty
  have hJ_emp : (Finset.Icc 1 d.h₀).biUnion d.Jset = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ let ⟨h, hh, hih⟩ := Finset.mem_biUnion.mp hi
      Finset.notMem_empty h (h_empty ▸ Finset.mem_filter.mpr ⟨hh, ⟨i, hih⟩⟩)
  have hpart := d.cl2_3_partition.1; rw [hJ_emp, Finset.union_empty] at hpart
  have hcard : (Finset.Icc 0 (bfsEcc G x₀)).card ≤ ∑ h ∈ Finset.Icc 1 (d.h₀ + 1), (d.Iset h).card :=
    hpart ▸ Finset.card_biUnion_le
  have := d.sum_card_Iset_le; simp only [Nat.card_Icc, tsub_zero] at hcard; omega

/-- Monotone enumeration `p_1 < ... < p_r` of `d.Lset`, with `p_0 = 0`. -/
noncomputable def pSeq (j : ℕ) : ℕ :=
  if hj : 1 ≤ j ∧ j ≤ d.Lset.card then d.Lset.orderEmbOfFin rfl ⟨j - 1, by omega⟩ else 0
lemma pSeq_zero : d.pSeq 0 = 0 := by simp [pSeq]
lemma pSeq_mem_Lset {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ d.Lset.card) : d.pSeq j ∈ d.Lset := by
  simp only [pSeq, hj1, hj, and_self, ↓reduceDIte]; exact d.Lset.orderEmbOfFin_mem rfl _
lemma pSeq_bounds {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ d.Lset.card) :
    1 ≤ d.pSeq j ∧ d.pSeq j ≤ d.h₀ ∧ (d.Jset (d.pSeq j)).Nonempty :=
  let hm := Finset.mem_filter.mp (d.pSeq_mem_Lset hj1 hj)
  ⟨(Finset.mem_Icc.mp hm.1).1, (Finset.mem_Icc.mp hm.1).2, hm.2⟩
lemma pSeq_strictMono {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (h12 : j₁ < j₂) (hj₂ : j₂ ≤ d.Lset.card) :
    d.pSeq j₁ < d.pSeq j₂ := by
  simp only [pSeq, hj₁, show j₁ ≤ d.Lset.card by omega, show 1 ≤ j₂ by omega, hj₂,
    and_self, ↓reduceDIte]
  exact (d.Lset.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
lemma pSeq_succ_le {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ d.Lset.card) : d.pSeq (j - 1) + 1 ≤ d.pSeq j :=
  (eq_or_lt_of_le hj1).elim (fun h ↦ by simp [← h, pSeq_zero, (d.pSeq_bounds le_rfl (by omega)).1])
    fun _ ↦ d.pSeq_strictMono (by omega) (by omega) hj
lemma mem_Lset_iff_exists_pSeq (l : ℕ) :
    l ∈ d.Lset ↔ ∃ j ∈ Finset.Icc 1 d.Lset.card, d.pSeq j = l :=
  ⟨fun hl ↦ let ⟨⟨k, hk⟩, hEq⟩ := (Finset.range_orderEmbOfFin (s := d.Lset) rfl ▸ hl :
      l ∈ Set.range (d.Lset.orderEmbOfFin rfl))
    ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by
      simpa [pSeq, show 1 ≤ k + 1 ∧ k + 1 ≤ d.Lset.card by omega] using hEq⟩,
   fun ⟨j, hj, hEq⟩ ↦ hEq ▸ d.pSeq_mem_Lset (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2⟩

/-- Merged star-region layer interval `I'_h` for `1 ≤ h ≤ d.Lset.card + 1`. -/
noncomputable def I'set (h : ℕ) : Finset ℕ :=
  if 1 ≤ h ∧ h ≤ d.Lset.card then Finset.Icc (d.mset (d.pSeq h) - 1) (d.k (d.pSeq (h - 1) + 1))
  else if h = d.Lset.card + 1 then Finset.Icc 0 (d.k (d.pSeq d.Lset.card + 1)) else ∅
lemma I'set_eq_Icc {h : ℕ} (hh1 : 1 ≤ h) (hh : h ≤ d.Lset.card) :
    d.I'set h = Finset.Icc (d.mset (d.pSeq h) - 1) (d.k (d.pSeq (h - 1) + 1)) := by
  simp [I'set, hh1, hh]
lemma I'set_last_eq_Icc :
    d.I'set (d.Lset.card + 1) = Finset.Icc 0 (d.k (d.pSeq d.Lset.card + 1)) := by simp [I'set]

private lemma k_le_of_le_succ_h₀ {a b : ℕ} (ha1 : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ d.h₀ + 1) :
    d.k b ≤ d.k a :=
  (eq_or_lt_of_le hb).elim (fun hbEq ↦ (eq_or_lt_of_le hab).elim (· ▸ le_rfl) fun _ ↦ by
    rw [hbEq, d.k_last]; have := d.le_k ha1 (by omega); omega)
    fun _ ↦ d.k_le_of_le ha1 hab (by omega)

lemma I'set_partition (hL : d.Lset.Nonempty) :
    (Finset.Icc 0 (bfsEcc G x₀) = (Finset.Icc 1 (d.Lset.card + 1)).biUnion d.I'set ∪
        (Finset.Icc 1 d.Lset.card).biUnion (fun h ↦ d.J'set (d.pSeq h))) ∧
    ((Finset.Icc 1 (d.Lset.card + 1) : Set ℕ).PairwiseDisjoint d.I'set) ∧
    ((Finset.Icc 1 d.Lset.card : Set ℕ).PairwiseDisjoint (fun h ↦ d.J'set (d.pSeq h))) ∧
    (∀ h ∈ Finset.Icc 1 (d.Lset.card + 1), ∀ j ∈ Finset.Icc 1 d.Lset.card,
      Disjoint (d.I'set h) (d.J'set (d.pSeq j))) := by
  set r := d.Lset.card; have hr1 : 1 ≤ r := Finset.card_pos.mpr hL
  let B (h : ℕ) :=
    Finset.Icc (if h ≤ r then d.k (d.pSeq h + 1) + 1 else 0) (d.k (d.pSeq (h - 1) + 1))
  have hI'_B : ∀ {h}, 1 ≤ h → h ≤ r + 1 → d.I'set h ⊆ B h := fun {h} hh1 hh ↦
    (eq_or_lt_of_le hh).elim (fun hEq ↦ by rw [hEq, d.I'set_last_eq_Icc]; simp [B, r]) fun _ ↦ by
      have hpb := d.pSeq_bounds hh1 (by omega); have hmJ := Finset.mem_Icc.mp
        ((d.Jset_eq_Icc_mset hpb.1 hpb.2.1) ▸ d.mem_Jset_mset_sub_one hpb.1 hpb.2.1 hpb.2.2)
      rw [d.I'set_eq_Icc hh1 (by omega)]; simp only [B, show h ≤ r by omega, ↓reduceIte]
      exact Finset.Icc_subset_Icc hmJ.1 le_rfl
  have hJ'_B : ∀ {h}, 1 ≤ h → h ≤ r → d.J'set (d.pSeq h) ⊆ B h := fun {h} hh1 hh ↦ by
    have hpb := d.pSeq_bounds hh1 hh
    have := (d.mset_le_k _).trans (d.k_le_of_le (by omega) (d.pSeq_succ_le hh1 hh) hpb.2.1)
    rw [d.J'set_eq_Icc hpb.1 hpb.2.1]; simp only [B, hh, ↓reduceIte]
    exact Finset.Icc_subset_Icc le_rfl (by omega)
  have hdisj_B : ∀ {a b} {X Y : Finset ℕ}, 1 ≤ a → a ≤ r + 1 → 1 ≤ b → b ≤ r + 1 → a ≠ b →
      X ⊆ B a → Y ⊆ B b → Disjoint X Y := fun {a b X Y} ha1 ha hb1 hb hne hX hY ↦
    have hlt : ∀ {u v}, 1 ≤ u → u < v → v ≤ r + 1 → Disjoint (B u) (B v) :=
      fun {u v} hu1 huv hv ↦ Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        have hpb := d.pSeq_bounds (by omega : 1 ≤ v - 1) (by omega : v - 1 ≤ r)
        have hu_le : d.pSeq u ≤ d.pSeq (v - 1) := (eq_or_lt_of_le (by omega : u ≤ v - 1)).elim
          (· ▸ le_rfl) fun hlt' ↦ (d.pSeq_strictMono hu1 hlt' (by omega)).le
        have := d.k_le_of_le_succ_h₀ (by omega) (by omega : d.pSeq u + 1 ≤ d.pSeq (v - 1) + 1)
          (by omega)
        simp only [B, show u ≤ r by omega, ↓reduceIte, Finset.mem_Icc] at h1 h2; omega
    (lt_or_gt_of_ne hne).elim (fun h ↦ (hlt ha1 h hb).mono hX hY)
      fun h ↦ (hlt hb1 h ha).symm.mono hX hY
  have hB_sub : ∀ {h}, 1 ≤ h → h ≤ r + 1 → B h ⊆ Finset.Icc 0 (bfsEcc G x₀) := fun {h} hh1 hh _ hi ↦
    have h_le : d.pSeq (h - 1) + 1 ≤ d.h₀ + 1 := (eq_or_lt_of_le hh1).elim
      (fun h1 ↦ by rw [← h1, Nat.sub_self, d.pSeq_zero]; omega)
      fun _ ↦ Nat.succ_le_succ (d.pSeq_bounds (by omega) (by omega)).2.1
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hi).2.trans
      (d.k_one ▸ d.k_le_of_le_succ_h₀ le_rfl (by omega) h_le)⟩
  refine ⟨Finset.Subset.antisymm (fun i hi ↦ ?_) (Finset.union_subset
      (Finset.biUnion_subset.mpr fun h hh ↦ let m := Finset.mem_Icc.mp hh
        (hI'_B m.1 m.2).trans (hB_sub m.1 m.2))
      (Finset.biUnion_subset.mpr fun h hh ↦ let m := Finset.mem_Icc.mp hh
        (hJ'_B m.1 m.2).trans (hB_sub m.1 (by omega)))), ?_, ?_, ?_⟩
  · rw [Finset.mem_Icc] at hi; by_cases hle : i ≤ d.k (d.pSeq r + 1)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r + 1, Finset.mem_Icc.mpr
        ⟨by omega, le_rfl⟩, d.I'set_last_eq_Icc ▸ Finset.mem_Icc.mpr ⟨hi.1, hle⟩⟩)
    · let S := (Finset.Icc 1 r).filter fun j ↦ d.k (d.pSeq j + 1) + 1 ≤ i
      have hSne : S.Nonempty :=
        ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, le_rfl⟩, by omega⟩⟩
      set h := S.min' hSne; have hhmem := Finset.mem_filter.mp (S.min'_mem hSne)
      have h1 := (Finset.mem_Icc.mp hhmem.1).1; have hr := (Finset.mem_Icc.mp hhmem.1).2
      have hi_hi : i ≤ d.k (d.pSeq (h - 1) + 1) := (eq_or_lt_of_le h1).elim
        (fun hEq ↦ by rw [show h - 1 = 0 by omega, d.pSeq_zero, d.k_one]; exact hi.2)
        fun _ ↦ by by_contra! hgt; have := S.min'_le (h - 1) (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩); omega
      have hph := d.pSeq_bounds h1 hr; have := d.two_mul_n_add_one_le_mset hph.1 hph.2.1
      have hn2 := d.two_le_n; by_cases hm : d.mset (d.pSeq h) - 1 ≤ i
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨h, Finset.mem_Icc.mpr ⟨h1, by omega⟩,
          (d.I'set_eq_Icc h1 hr) ▸ Finset.mem_Icc.mpr ⟨hm, hi_hi⟩⟩)
      · have hm' : i ≤ d.mset (d.pSeq h) - 2 := by omega
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨h, Finset.mem_Icc.mpr ⟨h1, hr⟩,
          (d.J'set_eq_Icc hph.1 hph.2.1) ▸ Finset.mem_Icc.mpr ⟨hhmem.2, hm'⟩⟩)
  · intro a ha b hb hab; rw [Finset.coe_Icc, Set.mem_Icc] at ha hb
    exact hdisj_B ha.1 ha.2 hb.1 hb.2 hab (hI'_B ha.1 ha.2) (hI'_B hb.1 hb.2)
  · intro a ha b hb hab; rw [Finset.coe_Icc, Set.mem_Icc] at ha hb
    exact hdisj_B ha.1 (by omega) hb.1 (by omega) hab (hJ'_B ha.1 ha.2) (hJ'_B hb.1 hb.2)
  · intro h hh j hj; rw [Finset.mem_Icc] at hh hj
    rcases eq_or_ne h j with rfl | hne
    · have hpb := d.pSeq_bounds hj.1 hj.2
      rw [d.I'set_eq_Icc hj.1 hj.2, d.J'set_eq_Icc hpb.1 hpb.2.1]
      exact Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp at h1 h2; omega
    · exact hdisj_B hh.1 hh.2 hj.1 (by omega) hne (hI'_B hh.1 hh.2) (hJ'_B hj.1 hj.2)

private lemma mem_Iset_bounds {i l a b : ℕ} (hl1 : 1 ≤ l) (hl : l ≤ d.h₀ + 1)
    (hil : i ∈ d.Iset l) (ha : a ≤ d.h₀ + 1) (hia : i ≤ d.k a)
    (hb1 : 1 ≤ b) (hb : b ≤ d.h₀) (hbi : d.mset b ≤ i) : a ≤ l ∧ l ≤ b := by
  have hmb := d.two_mul_n_add_one_le_mset hb1 hb; rcases eq_or_lt_of_le hl with rfl | _
  · rw [d.Iset_h₀_succ, Finset.mem_Icc] at hil; omega
  · rw [d.Iset_eq_Icc_mset hl1 (by omega), Finset.mem_Icc] at hil
    refine ⟨by_contra fun hlt ↦ ?_, by_contra fun hgt ↦ ?_⟩
    · have := d.k_le_of_le_succ_h₀ (by omega) (by omega : l + 1 ≤ a) ha
      have := d.k_succ_lt_mset hl1 (by omega); omega
    · have := d.k_le_of_le (by omega) (by omega : b + 1 ≤ l) (by omega : l ≤ d.h₀)
      have := d.k_succ_lt_mset hb1 hb; omega

lemma I'set_sub_bound {h : ℕ} (hh1 : 1 ≤ h) (hh : h ≤ d.Lset.card) :
    d.k (d.pSeq (h - 1) + 1) - (d.mset (d.pSeq h) - 1) ≤ 2 * n + 2 := by
  have hpb := d.pSeq_bounds hh1 hh; have hab := d.pSeq_succ_le hh1 hh
  have hmb := d.two_mul_n_add_one_le_mset hpb.1 hpb.2.1
  have hmk : d.mset (d.pSeq h) - 1 ≤ d.k (d.pSeq (h - 1) + 1) :=
    (Nat.sub_le _ _).trans ((d.mset_le_k _).trans (d.k_le_of_le (by omega) hab hpb.2.1))
  have hsub : d.I'set h ⊆ (Finset.Icc (d.pSeq (h - 1) + 1) (d.pSeq h)).biUnion d.Iset ∪
      {d.mset (d.pSeq h) - 1} := fun i hi ↦ by
    rw [d.I'set_eq_Icc hh1 hh, Finset.mem_Icc] at hi; rcases eq_or_lt_of_le hi.1 with hEq | hlt
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hEq.symm)
    · have hi_ecc : i ∈ Finset.Icc 0 (bfsEcc G x₀) := Finset.mem_Icc.mpr ⟨Nat.zero_le _,
        hi.2.trans (d.k_one ▸ d.k_le_of_le le_rfl (by omega) (hab.trans hpb.2.1))⟩
      rw [d.cl2_3_partition.1, Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion] at hi_ecc
      rcases hi_ecc with ⟨l, hl, hil⟩ | ⟨l, hl, hil⟩
      · have hlI := Finset.mem_Icc.mp hl; exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨l, Finset.mem_Icc.mpr (d.mem_Iset_bounds hlI.1 hlI.2 hil (by omega) hi.2 hpb.1 hpb.2.1
            (by omega)), hil⟩)
      · exfalso; have hlI := Finset.mem_Icc.mp hl
        obtain ⟨j, hj, rfl⟩ :=
          (d.mem_Lset_iff_exists_pSeq l).mp (Finset.mem_filter.mpr ⟨hl, _, hil⟩)
        have hjI := Finset.mem_Icc.mp hj; rw [d.Jset_eq_Icc_mset hlI.1 hlI.2, Finset.mem_Icc] at hil
        rcases lt_trichotomy j h with hjh | rfl | hjh
        · have hj1 : d.pSeq j + 1 ≤ d.pSeq (h - 1) + 1 := Nat.succ_le_succ ((eq_or_lt_of_le
            (by omega : j ≤ h - 1)).elim (· ▸ le_rfl) fun hlt' ↦
            (d.pSeq_strictMono hjI.1 hlt' (by omega)).le)
          have := d.k_le_of_le (by omega : 1 ≤ d.pSeq j + 1) hj1 (hab.trans hpb.2.1); omega
        · omega
        · have := d.k_le_of_le (by omega : 1 ≤ d.pSeq h + 1) (d.pSeq_strictMono hh1 hjh hjI.2) hlI.2
          have := d.mset_le_k (d.pSeq j); have := d.k_succ_lt_mset hpb.1 hpb.2.1; omega
  have h1 : (d.I'set h).card = d.k (d.pSeq (h - 1) + 1) - (d.mset (d.pSeq h) - 1) + 1 := by
    rw [d.I'set_eq_Icc hh1 hh, Nat.card_Icc]; omega
  have := ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add ((Finset.card_biUnion_le.trans (Finset.sum_le_sum_of_subset
      (Finset.Icc_subset_Icc (by omega : 1 ≤ d.pSeq (h - 1) + 1) hpb.2.1))).trans
      d.sum_card_Iset_le_h₀) (Finset.card_singleton _).le); omega

lemma k_pSeq_last_add_one_le (hL : d.Lset.Nonempty) :
    d.k (d.pSeq d.Lset.card + 1) ≤ 4 * n + 2 := by
  have hpr := d.pSeq_bounds (Finset.card_pos.mpr hL) le_rfl
  have hsub : d.I'set (d.Lset.card + 1) ⊆
      (Finset.Icc (d.pSeq d.Lset.card + 1) (d.h₀ + 1)).biUnion d.Iset := fun i hi ↦ by
    rw [d.I'set_last_eq_Icc, Finset.mem_Icc] at hi
    have hi_ecc : i ∈ Finset.Icc 0 (bfsEcc G x₀) := Finset.mem_Icc.mpr ⟨hi.1, hi.2.trans
      (d.k_one ▸ d.k_le_of_le_succ_h₀ le_rfl (by omega) (by omega))⟩
    rw [d.cl2_3_partition.1, Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion] at hi_ecc
    rcases hi_ecc with ⟨l, hl, hil⟩ | ⟨l, hl, hil⟩
    · have hlI := Finset.mem_Icc.mp hl
      refine Finset.mem_biUnion.mpr ⟨l, Finset.mem_Icc.mpr ⟨by_contra fun hla ↦ ?_, hlI.2⟩, hil⟩
      rw [d.Iset_eq_Icc_mset hlI.1 (by omega : l ≤ d.h₀), Finset.mem_Icc] at hil
      have := d.k_succ_lt_mset hlI.1 (by omega : l ≤ d.h₀)
      have := d.k_le_of_le_succ_h₀ (by omega : 1 ≤ l + 1) (not_le.mp hla) (by omega); omega
    · exfalso; have hlI := Finset.mem_Icc.mp hl
      obtain ⟨j, hj, rfl⟩ :=
        (d.mem_Lset_iff_exists_pSeq l).mp (Finset.mem_filter.mpr ⟨hl, _, hil⟩)
      have hjI := Finset.mem_Icc.mp hj
      have hja : d.pSeq j + 1 ≤ d.pSeq d.Lset.card + 1 := (eq_or_lt_of_le hjI.2).elim
        (· ▸ le_rfl) fun hjlt ↦ Nat.succ_le_succ (d.pSeq_strictMono hjI.1 hjlt le_rfl).le
      rw [d.Jset_eq_Icc_mset hlI.1 hlI.2, Finset.mem_Icc] at hil
      have := d.k_le_of_le_succ_h₀ (by omega : 1 ≤ d.pSeq j + 1) hja (by omega); omega
  have h1 : (d.I'set (d.Lset.card + 1)).card = d.k (d.pSeq d.Lset.card + 1) + 1 := by
    rw [d.I'set_last_eq_Icc, Nat.card_Icc]; omega
  have := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc (by omega) le_rfl)).trans
      d.sum_card_Iset_le)); omega

end LAndIPrime

end LayerDecomp

section
variable {V : Type*} [Finite V] {G : SimpleGraph V} {x₀ : V} {n : ℕ}

omit [Finite V] in
private lemma ncard_bfsLayer_zero (hconn : G.Connected) : (bfsLayer G x₀ 0).ncard = 1 := by
  have h : bfsLayer G x₀ 0 = {x₀} :=
    Set.ext fun y ↦ by simp [mem_bfsLayer, hconn.dist_eq_zero_iff, eq_comm]
  rw [h, Set.ncard_singleton]

/-- Claim 3.8(2) (`\label{cl2.5}` (2)): induced star cover bound for `I'_{r+1}`. -/
theorem cl2_5_two (hn : 4 ≤ n) (hconn : G.Connected) (hK : G.CliqueFree n)
    (hS : G.IsInducedSubgraphFree (subdividedStarOneGraph n))
    (hF1 : G.IsInducedSubgraphFree (graphF1 n))
    (d : LayerDecomp G x₀ n) (hd : 4 * n + 3 ≤ bfsEcc G x₀) :
    insc (G.induce (⋃ i ∈ d.I'set (d.Lset.card + 1), bfsLayer G x₀ i)) ≤
      c1Bound n (8 * n + 4) := by
  rw [d.I'set_last_eq_Icc]
  refine (cl2_rev_1_one (by omega) hconn hK hS hF1 (Nat.zero_le _)).trans ?_
  rw [ncard_bfsLayer_zero hconn, one_mul]
  exact c1Bound_mono (by have := d.k_pSeq_last_add_one_le (d.Lset_nonempty hd); omega)

/-- Claim 3.8(4) (`\label{cl2.5}` (4)): induced star partition bound for `I'_{r+1}` under
`{K_n, S^*_n, \tilde{S}_n}`-freeness (standard Lean axioms). -/
theorem cl2_5_four (hn : 4 ≤ n) (hconn : G.Connected) (hK : G.CliqueFree n)
    (hS : G.IsInducedSubgraphFree (subdividedStarOneGraph n))
    (hStilde : G.IsInducedSubgraphFree (triangleStarGraph n))
    (d : LayerDecomp G x₀ n) (hd : 4 * n + 3 ≤ bfsEcc G x₀) :
    insp (G.induce (⋃ i ∈ d.I'set (d.Lset.card + 1), bfsLayer G x₀ i)) ≤
      c2Bound n (8 * n + 4) := by
  rw [d.I'set_last_eq_Icc]
  refine (cl2_rev_1_two (by omega) hconn hK hS hStilde (Nat.zero_le _)).trans ?_
  rw [ncard_bfsLayer_zero hconn, one_mul]
  exact c2Bound_mono (by have := d.k_pSeq_last_add_one_le (d.Lset_nonempty hd); omega)

/-- Claim 3.8(1) (`\label{cl2.5}` (1)): induced star cover bound for `I'_h` (`1 ≤ h ≤ r`). -/
theorem cl2_5_one (hn : 4 ≤ n) (hconn : G.Connected) (hK : G.CliqueFree n)
    (hS : G.IsInducedSubgraphFree (subdividedStarOneGraph n))
    (hF1 : G.IsInducedSubgraphFree (graphF1 n)) (hF2 : G.IsInducedSubgraphFree (graphF2 n))
    (hF3 : G.IsInducedSubgraphFree (graphF3 n))
    (d : LayerDecomp G x₀ n) {h : ℕ} (hh1 : 1 ≤ h) (hh : h ≤ d.Lset.card) :
    insc (G.induce (⋃ i ∈ d.I'set h, bfsLayer G x₀ i)) ≤
      2 * (cliqueRamsey (n - 1) n - 1) * c1Bound n (4 * n + 4) := by
  have hpb := d.pSeq_bounds hh1 hh; have hab := d.pSeq_succ_le hh1 hh
  have hle : d.mset (d.pSeq h) - 1 ≤ d.k (d.pSeq (h - 1) + 1) :=
    (Nat.sub_le _ _).trans ((d.mset_le_k _).trans (d.k_le_of_le (by omega) hab hpb.2.1))
  rw [d.I'set_eq_Icc hh1 hh]
  refine (cl2_rev_1_one (by omega) hconn hK hS hF1 hle).trans (Nat.mul_le_mul ?_ ?_)
  · exact (cl2_4_ncard_bfsLayer_le hK hF1 hF2 hF3 d hpb.1 hpb.2.1
      (d.mem_Jset_mset_sub_one hpb.1 hpb.2.1 hpb.2.2)).trans
      (Nat.mul_le_mul_right _ (hpb.2.1.trans d.h₀_le))
  · exact c1Bound_mono (by have := d.I'set_sub_bound hh1 hh; omega)

/-- Claim 3.8(3) (`\label{cl2.5}` (3)): induced star partition bound for `I'_h` (`1 ≤ h ≤ r`)
under `{K_n, S^*_n, \tilde{S}_n, F^{(1)}_n, F^{(2)}_n, F^{(3)}_n}`-freeness
(standard Lean axioms). -/
theorem cl2_5_three (hn : 4 ≤ n) (hconn : G.Connected) (hK : G.CliqueFree n)
    (hS : G.IsInducedSubgraphFree (subdividedStarOneGraph n))
    (hStilde : G.IsInducedSubgraphFree (triangleStarGraph n))
    (hF1 : G.IsInducedSubgraphFree (graphF1 n)) (hF2 : G.IsInducedSubgraphFree (graphF2 n))
    (hF3 : G.IsInducedSubgraphFree (graphF3 n))
    (d : LayerDecomp G x₀ n) {h : ℕ} (hh1 : 1 ≤ h) (hh : h ≤ d.Lset.card) :
    insp (G.induce (⋃ i ∈ d.I'set h, bfsLayer G x₀ i)) ≤
      2 * (cliqueRamsey (n - 1) n - 1) * c2Bound n (4 * n + 4) := by
  have hpb := d.pSeq_bounds hh1 hh; have hab := d.pSeq_succ_le hh1 hh
  have hle : d.mset (d.pSeq h) - 1 ≤ d.k (d.pSeq (h - 1) + 1) :=
    (Nat.sub_le _ _).trans ((d.mset_le_k _).trans (d.k_le_of_le (by omega) hab hpb.2.1))
  rw [d.I'set_eq_Icc hh1 hh]
  refine (cl2_rev_1_two (by omega) hconn hK hS hStilde hle).trans (Nat.mul_le_mul ?_ ?_)
  · exact (cl2_4_ncard_bfsLayer_le hK hF1 hF2 hF3 d hpb.1 hpb.2.1
      (d.mem_Jset_mset_sub_one hpb.1 hpb.2.1 hpb.2.2)).trans
      (Nat.mul_le_mul_right _ (hpb.2.1.trans d.h₀_le))
  · exact c2Bound_mono (by have := d.I'set_sub_bound hh1 hh; omega)

/-- Tightened Claim 3.8(3) (`\label{cl2.5}` (3)) for `I'_h` (`1 ≤ h ≤ r`) under
`{K_n, S^*_n, \tilde{S}_n, F^{(1)}_n, F^{(2)}_n, F^{(4)}_n, F^{(5)}_n}`-freeness
(without `F^{(3)}_n`-freeness, strictly under standard Lean axioms). -/
theorem cl2_5_three_of_F4_F5 (hn : 4 ≤ n) (hconn : G.Connected) (hK : G.CliqueFree n)
    (hS : G.IsInducedSubgraphFree (subdividedStarOneGraph n))
    (hStilde : G.IsInducedSubgraphFree (triangleStarGraph n))
    (hF1 : G.IsInducedSubgraphFree (graphF1 n)) (hF2 : G.IsInducedSubgraphFree (graphF2 n))
    (hF4 : G.IsInducedSubgraphFree (graphF4 n)) (hF5 : G.IsInducedSubgraphFree (graphF5 n))
    (d : LayerDecomp G x₀ n) {h : ℕ} (hh1 : 1 ≤ h) (hh : h ≤ d.Lset.card) :
    insp (G.induce (⋃ i ∈ d.I'set h, bfsLayer G x₀ i)) ≤ 2 * c2Bound n (4 * n + 4) := by
  have hpb := d.pSeq_bounds hh1 hh; have hab := d.pSeq_succ_le hh1 hh
  have hle : d.mset (d.pSeq h) - 1 ≤ d.k (d.pSeq (h - 1) + 1) :=
    (Nat.sub_le _ _).trans ((d.mset_le_k _).trans (d.k_le_of_le (by omega) hab hpb.2.1))
  rw [d.I'set_eq_Icc hh1 hh]
  refine (cl2_rev_1_two (by omega) hconn hK hS hStilde hle).trans (Nat.mul_le_mul ?_ ?_)
  · exact (cl2_4_ncard_bfsLayer_le_of_F4_F5 hF1 hF2 hF4 hF5 d hpb.1 hpb.2.1
      (d.mem_Jset_mset_sub_one hpb.1 hpb.2.1 hpb.2.2)).trans (hpb.2.1.trans d.h₀_le)
  · exact c2Bound_mono (by have := d.I'set_sub_bound hh1 hh; omega)

end

end Claim38

/-! ### 4. Propositions 3.1, 3.2, and Isometric Path Bounds -/

section Prop31AndProp32

/-- Upper bound constant $c_{\mathrm{inspc}}(n)$ in Proposition 3.1(i) (`\label{mainthm-2}`). -/
noncomputable def cInspc (n : ℕ) : ℕ := 3 * (cliqueRamsey (n - 1) n - 1) +
  4 * (cliqueRamsey (n - 1) n - 1) * c1Bound n (4 * n + 4) + c1Bound n (8 * n + 4)

/-- Upper bound constant $c_{\mathrm{inspp}}(n)$ in Proposition 3.1(ii) (`\label{mainthm-2}`),
defined without `c1Bound`/`cChi`. -/
noncomputable def cInspp (n : ℕ) : ℕ :=
  3 + 4 * c2Bound n (4 * n + 4) + c2Bound n (8 * n + 4)

/-- Upper bound constant $c_{\mathrm{insc}}(n)$ in Proposition 3.2(i). -/
noncomputable def cInsc (n : ℕ) : ℕ := n * cInspc n

/-- Upper bound constant $c_{\mathrm{insp}}(n)$ in Proposition 3.2(ii). -/
noncomputable def cInsp (n : ℕ) : ℕ := n * cInspp n

/-- Upper bound constant $c_{\mathrm{ispc}}(n)$ for isometric path covers (`\label{mainthm-3}`). -/
noncomputable def cIspc (n : ℕ) : ℕ := n * cInspc n

/-- Upper bound constant $c_{\mathrm{ispp}}(n)$ for isometric path partitions. -/
noncomputable def cIspp (n : ℕ) : ℕ := n * cInspp n

/-- Upper bound constant $c_{\mathrm{inpc}}(n)$ in Proposition 3.2(iii). -/
noncomputable def cInpc (n : ℕ) : ℕ := cIspc n

/-- Upper bound constant $c_{\mathrm{inpp}}(n)$ in Proposition 3.2(iv). -/
noncomputable def cInpp (n : ℕ) : ℕ := cIspp n

private lemma sum_pSeq_le {V : Type*} [Finite V] {G : SimpleGraph V} {x₀ : V} {n : ℕ}
    (d : LayerDecomp G x₀ n) : ∑ h ∈ Finset.Icc 1 d.Lset.card, d.pSeq h ≤ 3 := by
  have hle := d.Lset_card_le; have hh₀ := d.h₀_le
  interval_cases hcard : d.Lset.card
  · simp
  · have := (d.pSeq_bounds le_rfl (by omega)).2.1; simp; omega
  · have := d.pSeq_strictMono le_rfl (by omega : 1 < 2) (by omega)
    have := (d.pSeq_bounds (j := 2) (by omega) (by omega)).2.1
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by omega)]; omega

private lemma lift_star_cover {V : Type*} [Finite V] {G : SimpleGraph V} (A : Set V) :
    ∃ famS : Finset (Set V), famS.card ≤ insc (G.induce A) ∧
      (∀ S ∈ famS, IsInducedStarSet G S) ∧ A ⊆ ⋃ S ∈ famS, S := by
  obtain ⟨fam, hcard, hcov⟩ := exists_isInducedStarCover_card_eq_insc (G.induce A)
  rw [isInducedCover_familyStar_iff] at hcov
  classical exact ⟨fam.image (Subtype.val '' ·), Finset.card_image_le.trans hcard.le, fun S hS ↦
    let ⟨T, hT, hEq⟩ := Finset.mem_image.mp hS
    hEq ▸ (Embedding.isInducedStarSet_image_iff (Embedding.induce A) T).mpr (hcov.1 T hT),
    fun v hvA ↦ let ⟨T, hT, hvT⟩ := hcov.2 ⟨v, hvA⟩
    Set.mem_biUnion (Finset.mem_image_of_mem _ hT) ⟨⟨v, hvA⟩, hvT, rfl⟩⟩

private lemma lift_star_partition {V : Type*} [Finite V] {G : SimpleGraph V} (A : Set V) :
    ∃ famS : Finset (Set V), famS.card ≤ insp (G.induce A) ∧ (∀ S ∈ famS, IsInducedStarSet G S) ∧
      (∀ S ∈ famS, S ⊆ A) ∧ A ⊆ ⋃ S ∈ famS, S ∧ (famS : Set (Set V)).PairwiseDisjoint id := by
  obtain ⟨fam, hcard, hpart⟩ := exists_isInducedStarPartition_card_eq_insp (G.induce A)
  rw [isInducedPartition_familyStar_iff] at hpart
  classical refine ⟨fam.image (Subtype.val '' ·), Finset.card_image_le.trans hcard.le,
    fun S hS ↦ let ⟨T, hT, hEq⟩ := Finset.mem_image.mp hS
      hEq ▸ (Embedding.isInducedStarSet_image_iff (Embedding.induce A) T).mpr (hpart.1.1 T hT),
    fun S hS ↦ let ⟨T, _, hEq⟩ := Finset.mem_image.mp hS; hEq ▸ Subtype.coe_image_subset A T,
    fun v hvA ↦ let ⟨T, hT, hvT⟩ := hpart.1.2 ⟨v, hvA⟩
      Set.mem_biUnion (Finset.mem_image_of_mem _ hT) ⟨⟨v, hvA⟩, hvT, rfl⟩,
    fun S₁ hS₁ S₂ hS₂ hne ↦ ?_⟩
  obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp hS₁; obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp hS₂
  exact Set.disjoint_image_of_injective Subtype.val_injective
    (hpart.2 hT₁ hT₂ fun h ↦ hne (h ▸ rfl))

private lemma assemble_blocks {V : Type*} [Finite V] {G : SimpleGraph V} {x₀ : V} {n : ℕ}
    (d : LayerDecomp G x₀ n) (hL : d.Lset.Nonempty) (P : Set V → Prop) (mult cMid cLast : ℕ)
    (famS : ℕ → Finset (Set V)) (hS_prop : ∀ h ∈ Finset.Icc 1 (d.Lset.card + 1), ∀ S ∈ famS h, P S)
    (hS_cov : ∀ h ∈ Finset.Icc 1 (d.Lset.card + 1),
      (⋃ i ∈ d.I'set h, bfsLayer G x₀ i) ⊆ ⋃ S ∈ famS h, S)
    (hS_last : (famS (d.Lset.card + 1)).card ≤ cLast)
    (hS_mid : ∀ h ∈ Finset.Icc 1 d.Lset.card, (famS h).card ≤ cMid)
    (famR : ∀ h ∈ Finset.Icc 1 d.Lset.card, Finset (Set V))
    (hR_prop : ∀ (p : {h // h ∈ Finset.Icc 1 d.Lset.card}), ∀ S ∈ famR p.1 p.2, P S)
    (hR_eq : ∀ h (hh : h ∈ Finset.Icc 1 d.Lset.card),
      (⋃ S ∈ famR h hh, S) = ⋃ i ∈ d.J'set (d.pSeq h), bfsLayer G x₀ i)
    (hR_card : ∀ (p : {h // h ∈ Finset.Icc 1 d.Lset.card}),
      (famR p.1 p.2).card ≤ d.pSeq p.1 * mult) :
    let fam := (Finset.Icc 1 d.Lset.card).attach.biUnion (fun p ↦ famR p.1 p.2) ∪
      (Finset.Icc 1 (d.Lset.card + 1)).biUnion famS
    fam.card ≤ 3 * mult + 2 * cMid + cLast ∧ IsVertexCoverBy P fam ∧
      ((∀ h ∈ Finset.Icc 1 (d.Lset.card + 1), ∀ S ∈ famS h, S ⊆ ⋃ i ∈ d.I'set h, bfsLayer G x₀ i) →
       (∀ h ∈ Finset.Icc 1 (d.Lset.card + 1), (famS h : Set (Set V)).PairwiseDisjoint id) →
       (∀ p : {h // h ∈ Finset.Icc 1 d.Lset.card},
         (famR p.1 p.2 : Set (Set V)).PairwiseDisjoint id) →
       (fam : Set (Set V)).PairwiseDisjoint id) := by
  classical
  let famR_u := (Finset.Icc 1 d.Lset.card).attach.biUnion fun p ↦ famR p.1 p.2
  let famS_u := (Finset.Icc 1 (d.Lset.card + 1)).biUnion famS
  have hR_le : famR_u.card ≤ 3 * mult :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun p _ ↦ hR_card p).trans (by
      rw [Finset.sum_attach (Finset.Icc 1 d.Lset.card) (fun h ↦ d.pSeq h * mult),
        ← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (sum_pSeq_le d)))
  have hS_le : famS_u.card ≤ 2 * cMid + cLast := by
    have hIcc : Finset.Icc 1 (d.Lset.card + 1) =
        insert (d.Lset.card + 1) (Finset.Icc 1 d.Lset.card) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have := (Nat.add_le_add hS_last (Finset.sum_le_sum fun h hh ↦ hS_mid h hh)).trans (by
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_one_sub_one, smul_eq_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ d.Lset_card_le) _)
    have hle : famS_u.card ≤ ∑ h ∈ Finset.Icc 1 (d.Lset.card + 1), (famS h).card :=
      Finset.card_biUnion_le
    rw [hIcc, Finset.sum_insert (by simp)] at hle; omega
  refine ⟨(Finset.card_union_le famR_u famS_u).trans (by omega), ⟨fun S hS ↦
    (Finset.mem_union.mp hS).elim
      (fun hR ↦ let ⟨p, _, hpS⟩ := Finset.mem_biUnion.mp hR; hR_prop p S hpS)
      (fun hSt ↦ let ⟨h, hh, hhS⟩ := Finset.mem_biUnion.mp hSt; hS_prop h hh S hhS),
    fun v ↦ ?_⟩, fun hS_sub hS_disj hR_disj S₁ hS₁ S₂ hS₂ hne ↦ ?_⟩
  · have hmem := (mem_bfsLayer_dist G x₀ v).2
    rw [(d.I'set_partition hL).1, Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion] at hmem
    rcases hmem with ⟨h, hh, hih⟩ | ⟨h, hh, hih⟩
    · obtain ⟨S, hS, hvS⟩ := Set.mem_iUnion₂.mp (hS_cov h hh (Set.mem_biUnion hih rfl))
      exact ⟨S, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨h, hh, hS⟩), hvS⟩
    · obtain ⟨S, hSR, hvS⟩ := Set.mem_iUnion₂.mp (hR_eq h hh ▸ Set.mem_biUnion hih rfl)
      exact ⟨S, Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨⟨h, hh⟩, Finset.mem_attach _ _, hSR⟩), hvS⟩
  · have hpart := d.I'set_partition hL
    have disj_of : ∀ {F₁ F₂ : Finset ℕ}, Disjoint F₁ F₂ → Disjoint (⋃ i ∈ F₁, bfsLayer G x₀ i)
        (⋃ i ∈ F₂, bfsLayer G x₀ i) := fun hd ↦ Set.disjoint_left.mpr fun v h₁ h₂ ↦
      let ⟨i₁, hi₁, h1⟩ := Set.mem_iUnion₂.mp h₁; let ⟨i₂, hi₂, h2⟩ := Set.mem_iUnion₂.mp h₂
      Finset.disjoint_left.mp hd hi₁ ((h1.symm.trans h2 : i₁ = i₂) ▸ hi₂)
    have hR_sub : ∀ (p : {h // h ∈ Finset.Icc 1 d.Lset.card}) {S}, S ∈ famR p.1 p.2 →
        S ⊆ ⋃ i ∈ d.J'set (d.pSeq p.1), bfsLayer G x₀ i := fun p _ hSm ↦
      hR_eq p.1 p.2 ▸ fun _ hx ↦ Set.mem_biUnion hSm hx
    have hRS : ∀ {A B}, A ∈ famR_u → B ∈ famS_u → Disjoint A B := fun hA hB ↦
      let ⟨p₁, _, hp₁⟩ := Finset.mem_biUnion.mp hA; let ⟨h₂, hh₂, hhS₂⟩ := Finset.mem_biUnion.mp hB
      (disj_of (hpart.2.2.2 h₂ hh₂ p₁.1 p₁.2)).symm.mono (hR_sub p₁ hp₁) (hS_sub h₂ hh₂ _ hhS₂)
    rcases Finset.mem_union.mp hS₁ with h₁ | h₁ <;> rcases Finset.mem_union.mp hS₂ with h₂ | h₂
    · obtain ⟨p₁, _, hp₁⟩ := Finset.mem_biUnion.mp h₁
      obtain ⟨p₂, _, hp₂⟩ := Finset.mem_biUnion.mp h₂
      rcases eq_or_ne p₁.1 p₂.1 with heq | hne'
      · have hpeq : p₁ = p₂ := Subtype.ext heq; subst hpeq; exact hR_disj p₁ hp₁ hp₂ hne
      · exact (disj_of (hpart.2.2.1 p₁.2 p₂.2 hne')).mono (hR_sub p₁ hp₁) (hR_sub p₂ hp₂)
    · exact hRS h₁ h₂
    · exact (hRS h₂ h₁).symm
    · obtain ⟨h₁', hh₁, hhS₁⟩ := Finset.mem_biUnion.mp h₁
      obtain ⟨h₂', hh₂, hhS₂⟩ := Finset.mem_biUnion.mp h₂
      rcases eq_or_ne h₁' h₂' with rfl | hne'
      · exact hS_disj h₁' hh₁ hhS₁ hhS₂ hne
      · exact (disj_of (hpart.2.1 hh₁ hh₂ hne')).mono (hS_sub h₁' hh₁ S₁ hhS₁)
          (hS_sub h₂' hh₂ S₂ hhS₂)

private lemma pathGraph_isIndContained_of_le {m n : ℕ} (hmn : m ≤ n) :
    pathGraph m ⊴ pathGraph n := ⟨⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩, fun {i j} ↦ by
  change (pathGraph n).Adj (Fin.castLE hmn i) (Fin.castLE hmn j) ↔ (pathGraph m).Adj i j
  simp [pathGraph_adj]⟩⟩

private lemma optionStarGraph_isIndContained_of_le {m n : ℕ} (hmn : m ≤ n) :
    optionStarGraph m ⊴ optionStarGraph n := ⟨⟨⟨Option.map (Fin.castLE hmn), fun a b h ↦ by
    rcases a with _ | i <;> rcases b with _ | j <;> simp_all [Fin.ext_iff]⟩, fun {u v} ↦ by
  change (optionStarGraph n).Adj (Option.map _ u) (Option.map _ v) ↔ (optionStarGraph m).Adj u v
  rcases u with _ | i <;> rcases v with _ | j <;> simp [optionStarGraph_adj]⟩⟩

private lemma biUnion_split {V : Type*} {P Q : Set V → Prop}
    {fam : Finset (Set V)} {c n : ℕ} (hcard : fam.card ≤ c) (hcov : IsVertexCoverBy P fam)
    (hsplit : ∀ S ∈ fam, ∃ famS : Finset (Set V), famS.card ≤ n ∧ (∀ T ∈ famS, Q T) ∧
      (∀ T ∈ famS, T ⊆ S) ∧ (∀ v ∈ S, ∃ T ∈ famS, v ∈ T) ∧
      (famS : Set (Set V)).PairwiseDisjoint id) :
    ∃ fam' : Finset (Set V), fam'.card ≤ n * c ∧ IsVertexCoverBy Q fam' ∧
      ((fam : Set (Set V)).PairwiseDisjoint id → (fam' : Set (Set V)).PairwiseDisjoint id) := by
  classical
  let f (p : {S : Set V // S ∈ fam}) : Finset (Set V) := (hsplit p.1 p.2).choose
  refine ⟨fam.attach.biUnion f, Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun p _ ↦
      (hsplit p.1 p.2).choose_spec.1).trans (by
      simpa [Nat.mul_comm, Finset.sum_const, smul_eq_mul] using Nat.mul_le_mul_left n hcard)),
    ⟨fun T hT ↦ let ⟨p, _, hpT⟩ := Finset.mem_biUnion.mp hT; (hsplit p.1 p.2).choose_spec.2.1 T hpT,
     fun v ↦
       let ⟨S, hS, hvS⟩ := hcov.2 v
       let ⟨T, hTS, hvT⟩ := (hsplit S hS).choose_spec.2.2.2.1 v hvS
       ⟨T, Finset.mem_biUnion.mpr ⟨⟨S, hS⟩, Finset.mem_attach _ _, hTS⟩, hvT⟩⟩,
    fun hdisj T₁ hT₁ T₂ hT₂ hne ↦ ?_⟩
  obtain ⟨p₁, -, hp₁⟩ := Finset.mem_biUnion.mp hT₁; obtain ⟨p₂, -, hp₂⟩ := Finset.mem_biUnion.mp hT₂
  rcases eq_or_ne p₁.1 p₂.1 with heq | hne'
  · have hpeq : p₁ = p₂ := Subtype.ext heq; subst hpeq
    exact (hsplit p₁.1 p₁.2).choose_spec.2.2.2.2 hp₁ hp₂ hne
  · exact (hdisj p₁.2 p₂.2 hne').mono
      ((hsplit p₁.1 p₁.2).choose_spec.2.2.1 T₁ hp₁) ((hsplit p₂.1 p₂.2).choose_spec.2.2.1 T₂ hp₂)

section
variable {V : Type*} [Finite V] {G : SimpleGraph V} {n : ℕ}

/-- Isometric-path SP-cover form of Proposition 3.1(i) (`\label{mainthm-2}`,
`\label{remark-mainthm-2}`). -/
theorem exists_isometricSPCover_le (hn : 4 ≤ n) (hconn : G.Connected) (hK : G.CliqueFree n)
    (hS : G.IsInducedSubgraphFree (subdividedStarOneGraph n))
    (hF1 : G.IsInducedSubgraphFree (graphF1 n)) (hF2 : G.IsInducedSubgraphFree (graphF2 n))
    (hF3 : G.IsInducedSubgraphFree (graphF3 n)) : ∃ fam : Finset (Set V), fam.card ≤ cInspc n ∧
      IsVertexCoverBy (fun S ↦ IsInducedStarSet G S ∨ IsIsometricPathSet G S) fam := by
  obtain ⟨x₀⟩ := hconn.nonempty; by_cases hd : bfsEcc G x₀ ≤ 4 * n + 2
  · have hb := (prop_indstar_one_of_exists_ecc_le (by omega) hconn hK hS hF1
      fun y ↦ (dist_le_bfsEcc G x₀ y).trans hd).trans (c1Bound_mono (by omega : _ ≤ 8 * n + 4))
    obtain ⟨fam, hcard, hcov⟩ := exists_isInducedStarCover_card_eq_insc G
    rw [isInducedCover_familyStar_iff] at hcov
    exact ⟨fam, hcard.trans_le (hb.trans (by dsimp [cInspc]; omega)),
      fun S hS ↦ Or.inl (hcov.1 S hS), hcov.2⟩
  · obtain ⟨d⟩ := exists_layerDecomp hn hconn hF1 hF2 (by omega : 4 * n + 3 ≤ bfsEcc G x₀)
    let cS h := lift_star_cover (G := G) (⋃ i ∈ d.I'set h, bfsLayer G x₀ i)
    let cR h (hh : h ∈ Finset.Icc 1 d.Lset.card) := cl2_4_plus_cover hconn hK hF1 hF2 hF3 d
      (d.pSeq_bounds (Finset.mem_Icc.mp hh).1 (Finset.mem_Icc.mp hh).2).1
      (d.pSeq_bounds (Finset.mem_Icc.mp hh).1 (Finset.mem_Icc.mp hh).2).2.1
    obtain ⟨hcard, hcov, -⟩ := assemble_blocks d (d.Lset_nonempty (by omega))
      (fun S ↦ IsInducedStarSet G S ∨ IsIsometricPathSet G S) (cliqueRamsey (n - 1) n - 1)
      (2 * (cliqueRamsey (n - 1) n - 1) * c1Bound n (4 * n + 4))
      (c1Bound n (8 * n + 4)) (fun h ↦ (cS h).choose)
      (fun h _ S hS ↦ Or.inl ((cS h).choose_spec.2.1 S hS)) (fun h _ ↦ (cS h).choose_spec.2.2)
      ((cS _).choose_spec.1.trans (cl2_5_two hn hconn hK hS hF1 d (by omega)))
      (fun h hh ↦ (cS h).choose_spec.1.trans (cl2_5_one hn hconn hK hS hF1 hF2 hF3 d
        (Finset.mem_Icc.mp hh).1 (Finset.mem_Icc.mp hh).2))
      (fun h hh ↦ (cR h hh).choose) (fun p S hS ↦ Or.inr ((cR p.1 p.2).choose_spec.2.1 S hS))
      (fun h hh ↦ (cR h hh).choose_spec.2.2) (fun p ↦ (cR p.1 p.2).choose_spec.1)
    exact ⟨_, hcard.trans (by rw [cInspc]; nlinarith), hcov⟩

/-- Isometric-path SP-partition form of Proposition 3.1(ii) (`\label{mainthm-2}`,
`\label{remark-mainthm-2}`), strictly under standard Lean axioms. -/
theorem exists_isometricSPPartition_le (hn : 4 ≤ n) (hconn : G.Connected) (hK : G.CliqueFree n)
    (hS : G.IsInducedSubgraphFree (subdividedStarOneGraph n))
    (hStilde : G.IsInducedSubgraphFree (triangleStarGraph n))
    (hF1 : G.IsInducedSubgraphFree (graphF1 n)) (hF2 : G.IsInducedSubgraphFree (graphF2 n))
    (hF4 : G.IsInducedSubgraphFree (graphF4 n)) (hF5 : G.IsInducedSubgraphFree (graphF5 n)) :
    ∃ fam : Finset (Set V), fam.card ≤ cInspp n ∧
      IsVertexPartitionBy (fun S ↦ IsInducedStarSet G S ∨ IsIsometricPathSet G S) fam := by
  obtain ⟨x₀⟩ := hconn.nonempty; by_cases hd : bfsEcc G x₀ ≤ 4 * n + 2
  · have hb := (prop_indstar_two_of_exists_ecc_le (by omega) hconn hK hS hStilde
      fun y ↦ (dist_le_bfsEcc G x₀ y).trans hd).trans (c2Bound_mono (by omega : _ ≤ 8 * n + 4))
    obtain ⟨fam, hcard, hpart⟩ := exists_isInducedStarPartition_card_eq_insp G
    rw [isInducedPartition_familyStar_iff] at hpart
    exact ⟨fam, hcard.trans_le (hb.trans (by dsimp [cInspp]; omega)),
      ⟨fun S hS ↦ Or.inl (hpart.1.1 S hS), hpart.1.2⟩, hpart.2⟩
  · obtain ⟨d⟩ := exists_layerDecomp hn hconn hF1 hF2 (by omega : 4 * n + 3 ≤ bfsEcc G x₀)
    let pS h := lift_star_partition (G := G) (⋃ i ∈ d.I'set h, bfsLayer G x₀ i)
    let pR h (hh : h ∈ Finset.Icc 1 d.Lset.card) := cl2_4_plus_partition hconn hF1 hF2 hF4 hF5 d
      (d.pSeq_bounds (Finset.mem_Icc.mp hh).1 (Finset.mem_Icc.mp hh).2).1
      (d.pSeq_bounds (Finset.mem_Icc.mp hh).1 (Finset.mem_Icc.mp hh).2).2.1
    obtain ⟨hcard, hcov, hdisj⟩ := assemble_blocks d (d.Lset_nonempty (by omega))
      (fun S ↦ IsInducedStarSet G S ∨ IsIsometricPathSet G S) 1
      (2 * c2Bound n (4 * n + 4)) (c2Bound n (8 * n + 4))
      (fun h ↦ (pS h).choose) (fun h _ S hS ↦ Or.inl ((pS h).choose_spec.2.1 S hS))
      (fun h _ ↦ (pS h).choose_spec.2.2.2.1)
      ((pS _).choose_spec.1.trans (cl2_5_four hn hconn hK hS hStilde d (by omega)))
      (fun h hh ↦ (pS h).choose_spec.1.trans
        (cl2_5_three_of_F4_F5 hn hconn hK hS hStilde hF1 hF2 hF4 hF5 d
          (Finset.mem_Icc.mp hh).1 (Finset.mem_Icc.mp hh).2))
      (fun h hh ↦ (pR h hh).choose) (fun p S hS ↦ Or.inr ((pR p.1 p.2).choose_spec.2.1 S hS))
      (fun h hh ↦ (pR h hh).choose_spec.2.2.2) (fun p ↦ by simpa using (pR p.1 p.2).choose_spec.1)
    exact ⟨_, hcard.trans (by rw [cInspp]; omega), hcov, hdisj
      (fun h _ ↦ (pS h).choose_spec.2.2.1) (fun h _ ↦ (pS h).choose_spec.2.2.2.2)
      (fun p ↦ (pR p.1 p.2).choose_spec.2.2.1)⟩

/-- Proposition 3.1(i) (`\label{mainthm-2}` (i)): for `4 ≤ n`, every finite connected
`{K_n, S^*_n, F^{(1)}_n, F^{(2)}_n, F^{(3)}_n}`-free graph `G` satisfies `inspc G ≤ cInspc n`. -/
theorem mainthm_2_i (hn : 4 ≤ n) (hconn : G.Connected) (hK : G.CliqueFree n)
    (hS : G.IsInducedSubgraphFree (subdividedStarOneGraph n))
    (hF1 : G.IsInducedSubgraphFree (graphF1 n)) (hF2 : G.IsInducedSubgraphFree (graphF2 n))
    (hF3 : G.IsInducedSubgraphFree (graphF3 n)) : inspc G ≤ cInspc n := by
  obtain ⟨fam, hcard, hcov⟩ := exists_isometricSPCover_le hn hconn hK hS hF1 hF2 hF3
  exact (inspc_le_of_isInducedCover ((isInducedCover_familySP_iff G fam).mpr
    ⟨fun S hSm ↦ (hcov.1 S hSm).elim IsInducedStarSet.isInducedSPSet
      (fun h ↦ h.isInducedPathSet.isInducedSPSet), hcov.2⟩)).trans hcard

/-- Proposition 3.1(ii) (`\label{mainthm-2}` (ii)): for `4 ≤ n`, every finite connected
`{K_n, S^*_n, \tilde{S}_n, F^{(1)}_n, F^{(2)}_n, F^{(4)}_n, F^{(5)}_n}`-free graph `G`
satisfies `inspp G ≤ cInspp n` (strictly under standard Lean axioms). -/
theorem mainthm_2_ii (hn : 4 ≤ n) (hconn : G.Connected) (hK : G.CliqueFree n)
    (hS : G.IsInducedSubgraphFree (subdividedStarOneGraph n))
    (hStilde : G.IsInducedSubgraphFree (triangleStarGraph n))
    (hF1 : G.IsInducedSubgraphFree (graphF1 n)) (hF2 : G.IsInducedSubgraphFree (graphF2 n))
    (hF4 : G.IsInducedSubgraphFree (graphF4 n)) (hF5 : G.IsInducedSubgraphFree (graphF5 n)) :
    inspp G ≤ cInspp n := by
  obtain ⟨fam, hcard, hpart⟩ :=
    exists_isometricSPPartition_le hn hconn hK hS hStilde hF1 hF2 hF4 hF5
  exact (inspp_le_of_isInducedPartition ((isInducedPartition_familySP_iff G fam).mpr
    ⟨⟨fun S hSm ↦ (hpart.1.1 S hSm).elim IsInducedStarSet.isInducedSPSet
      (fun h ↦ h.isInducedPathSet.isInducedSPSet), hpart.1.2⟩, hpart.2⟩)).trans hcard

private lemma split_SP_to_stars (hn : 1 ≤ n) (hP : G.IsInducedSubgraphFree (pathGraph n))
    {S : Set V} (hS : IsInducedStarSet G S ∨ IsIsometricPathSet G S) :
    ∃ famS : Finset (Set V), famS.card ≤ n ∧ (∀ T ∈ famS, IsInducedStarSet G T) ∧
      (∀ T ∈ famS, T ⊆ S) ∧ (∀ v ∈ S, ∃ T ∈ famS, v ∈ T) ∧
      (famS : Set (Set V)).PairwiseDisjoint id := by
  classical
  by_cases hStar : IsInducedStarSet G S
  · exact ⟨{S}, by simpa using hn, by simpa using hStar,
      fun _ h ↦ (Finset.mem_singleton.mp h).subset,
      fun v hv ↦ ⟨S, Finset.mem_singleton_self S, hv⟩, by simp⟩
  · obtain ⟨k, _, ⟨e⟩⟩ := (hS.resolve_left hStar).isInducedPathSet
    have hkn : k < n := by_contra fun hnk ↦ hP.mono_right ((pathGraph_isIndContained_of_le
      (not_lt.mp hnk)).trans ⟨(Embedding.induce S).comp e.symm.toEmbedding⟩) ⟨RelEmbedding.refl _⟩
    let sf : Finset V := (Set.toFinite S).toFinset
    have hsf_card : sf.card = k := by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
      ← Nat.card_coe_set_eq, Nat.card_congr e.toEquiv, Nat.card_fin]
    exact ⟨sf.image ({·}), Finset.card_image_le.trans (by omega),
      fun T hT ↦ let ⟨v, _, hEq⟩ := Finset.mem_image.mp hT; hEq ▸ isInducedStarSet_singleton G v,
      fun T hT ↦ let ⟨v, hv, hEq⟩ := Finset.mem_image.mp hT
        hEq ▸ Set.singleton_subset_iff.mpr ((Set.Finite.mem_toFinset _).mp hv),
      fun v hv ↦ ⟨{v}, Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hv), rfl⟩,
      fun _ h₁ _ h₂ hne ↦ let ⟨_, _, a⟩ := Finset.mem_image.mp h₁
        let ⟨_, _, b⟩ := Finset.mem_image.mp h₂
        a ▸ b ▸ Set.disjoint_singleton.mpr fun h ↦ hne (a ▸ b ▸ congrArg _ h)⟩

/-- Proposition 3.2(i) (`\label{mainthm-star/path}` (i)): for `4 ≤ n`, every finite connected
`{K_n, S^*_n, P_n}`-free graph `G` satisfies `insc G ≤ cInsc n`. -/
theorem mainthm_star_path_i (hn : 4 ≤ n) (hconn : G.Connected) (hK : G.CliqueFree n)
    (hS : G.IsInducedSubgraphFree (subdividedStarOneGraph n))
    (hP : G.IsInducedSubgraphFree (pathGraph n)) : insc G ≤ cInsc n := by
  obtain ⟨fam, hcard, hcov⟩ := exists_isometricSPCover_le hn hconn hK hS
    (hP.mono_right (pathGraph_isIndContained_graphF1 n))
    (hP.mono_right (pathGraph_isIndContained_graphF2 n))
    (hP.mono_right (pathGraph_isIndContained_graphF3 n))
  obtain ⟨fam', hcard', hcov', -⟩ :=
    biUnion_split hcard hcov fun _ hS' ↦ split_SP_to_stars (by omega) hP (hcov.1 _ hS')
  exact (insc_le_of_isInducedCover ((isInducedCover_familyStar_iff G fam').mpr hcov')).trans hcard'

/-- Proposition 3.2(ii) (`\label{mainthm-star/path}` (ii)): for `4 ≤ n`, every finite connected
`{K_n, S^*_n, \tilde{S}_n, P_n}`-free graph `G` satisfies `insp G ≤ cInsp n` (strictly under
standard Lean axioms). -/
theorem mainthm_star_path_ii (hn : 4 ≤ n) (hconn : G.Connected) (hK : G.CliqueFree n)
    (hS : G.IsInducedSubgraphFree (subdividedStarOneGraph n))
    (hStilde : G.IsInducedSubgraphFree (triangleStarGraph n))
    (hP : G.IsInducedSubgraphFree (pathGraph n)) : insp G ≤ cInsp n := by
  obtain ⟨fam, hcard, hpart⟩ := exists_isometricSPPartition_le hn hconn hK hS hStilde
    (hP.mono_right (pathGraph_isIndContained_graphF1 n))
    (hP.mono_right (pathGraph_isIndContained_graphF2 n))
    (hP.mono_right (pathGraph_isIndContained_graphF4 n))
    (hP.mono_right (pathGraph_isIndContained_graphF5 n))
  obtain ⟨fam', hcard', hcov', hdisj'⟩ :=
    biUnion_split hcard hpart.1 fun _ hS' ↦ split_SP_to_stars (by omega) hP (hpart.1.1 _ hS')
  exact (insp_le_of_isInducedPartition
    ((isInducedPartition_familyStar_iff G fam').mpr ⟨hcov', hdisj' hpart.2⟩)).trans hcard'

omit [Finite V] in
private lemma split_SP_to_isometricPaths (hn : 4 ≤ n) (hconn : G.Connected)
    (hStar : G.IsInducedSubgraphFree (optionStarGraph n)) {S : Set V}
    (hS : IsInducedStarSet G S ∨ IsIsometricPathSet G S) :
    ∃ famS : Finset (Set V), famS.card ≤ n ∧ (∀ T ∈ famS, IsIsometricPathSet G T) ∧
      (∀ T ∈ famS, T ⊆ S) ∧ (∀ v ∈ S, ∃ T ∈ famS, v ∈ T) ∧
      (famS : Set (Set V)).PairwiseDisjoint id := by
  classical
  by_cases hIso : IsIsometricPathSet G S
  · exact ⟨{S}, by simpa using (by omega : 1 ≤ n), by simpa using hIso,
      fun _ h ↦ (Finset.mem_singleton.mp h).subset,
      fun v hv ↦ ⟨S, Finset.mem_singleton_self S, hv⟩, by simp⟩
  · obtain ⟨k, ⟨e⟩⟩ := hS.resolve_right hIso
    have hkn : k < n := by_contra fun hnk ↦ hStar.mono_right ((optionStarGraph_isIndContained_of_le
      (not_lt.mp hnk)).trans ⟨(Embedding.induce S).comp e.symm.toEmbedding⟩) ⟨RelEmbedding.refl _⟩
    let c : V := (e.symm none).1; let leaf (i : Fin k) : V := (e.symm (some i)).1
    have hcS : c ∈ S := (e.symm none).2; have hleafS : ∀ i, leaf i ∈ S := fun i ↦ (e.symm _).2
    have hadj : ∀ i, G.Adj c (leaf i) :=
      fun i ↦ e.symm.map_rel_iff.mpr (optionStarGraph_adj_none_some k i)
    have hleaf_inj : Function.Injective leaf :=
      fun _ _ h ↦ Option.some.inj (e.symm.injective (Subtype.ext h))
    have hS_mem : ∀ v ∈ S, v = c ∨ ∃ i : Fin k, v = leaf i := fun v hv ↦ by
      cases h : e ⟨v, hv⟩ with | none => exact .inl (congrArg Subtype.val
        (e.toEquiv.eq_symm_apply.mpr h)) | some i => exact .inr ⟨i, congrArg Subtype.val
        (e.toEquiv.eq_symm_apply.mpr h)⟩
    have hk2 : 2 ≤ k := by
      by_contra! hlt; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact hIso ((Set.ext fun v ↦ ⟨fun hv ↦ (hS_mem v hv).elim id fun ⟨i, _⟩ ↦ Fin.elim0 i,
          (· ▸ hcS)⟩ : S = {c}) ▸ isIsometricPathSet_singleton G c)
      · let i₀ : Fin 1 := 0; let w := Walk.cons (hadj i₀) .nil
        refine hIso ⟨c, leaf i₀, w, Walk.isGeodesic_cons_nil (hadj i₀), Set.ext fun v ↦
          ⟨fun hv ↦ (by simpa [w] using hv : v = c ∨ v = leaf i₀).elim (· ▸ hcS) (· ▸ hleafS i₀),
           fun hv ↦ (hS_mem v hv).elim (· ▸ w.start_mem_support)
             fun ⟨i, hi⟩ ↦ (Fin.eq_zero i ▸ hi) ▸ w.end_mem_support⟩⟩
    let i₀ : Fin k := ⟨0, by omega⟩; let i₁ : Fin k := ⟨1, by omega⟩
    let P₃ : Set V := {leaf i₀, c, leaf i₁}
    have hP₃_iso : IsIsometricPathSet G P₃ := by
      let w : G.Walk (leaf i₀) (leaf i₁) := Walk.cons (hadj i₀).symm (Walk.cons (hadj i₁) .nil)
      have : G.dist (leaf i₀) (leaf i₁) ≠ 0 := hconn.dist_eq_zero_iff.ne.mpr
        fun h ↦ by simpa [i₀, i₁, Fin.ext_iff] using hleaf_inj h
      have : G.dist (leaf i₀) (leaf i₁) ≠ 1 := fun h ↦ not_optionStarGraph_adj_some_some k i₀ i₁
        (e.symm.map_rel_iff.mp (show G.Adj (leaf i₀) (leaf i₁) from dist_eq_one_iff_adj.mp h))
      have : w.length = 2 := rfl
      exact ⟨_, _, w, by rw [Walk.isGeodesic_iff]; have := dist_le w; omega, by ext; simp [P₃, w]⟩
    let g (i : Fin k) : Set V := if i.val < 2 then P₃ else {leaf i}
    have hdisj_P₃ : ∀ i : Fin k, 2 ≤ i.val → Disjoint P₃ {leaf i} := fun i _ ↦
      Set.disjoint_singleton_right.mpr fun h ↦ h.elim
        (fun h ↦ by have := congrArg Fin.val (hleaf_inj h); simp [i₀] at this; omega)
        (·.elim (hadj i).symm.ne fun h ↦ by
          have := congrArg Fin.val (hleaf_inj h); simp [i₁] at this; omega)
    refine ⟨Finset.univ.image g, Finset.card_image_le.trans (by simp; omega), fun T hT ↦ ?_,
      fun T hT ↦ ?_, fun v hv ↦ ?_, fun _ h1 _ h2 hne ↦ ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hT; dsimp only [g]
      split_ifs <;> first | exact hP₃_iso | exact isIsometricPathSet_singleton G (leaf i)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hT; dsimp only [g]; split_ifs
      · exact fun _ hv ↦ by rcases hv with rfl | rfl | rfl <;> simp [hcS, hleafS]
      · exact Set.singleton_subset_iff.mpr (hleafS i)
    · exact (hS_mem v hv).elim
        (fun h ↦ ⟨g i₀, Finset.mem_image_of_mem _ (Finset.mem_univ _), by simp [g, i₀, P₃, h]⟩)
        fun ⟨i, h⟩ ↦ ⟨g i, Finset.mem_image_of_mem _ (Finset.mem_univ _), by
          dsimp only [g]; split_ifs with hi
          exacts [(by omega : i.val = 0 ∨ i.val = 1).elim
            (fun h0 ↦ .inl (h.trans (congrArg leaf (Fin.ext h0))))
            fun h1 ↦ .inr (.inr (h.trans (congrArg leaf (Fin.ext h1)))), h]⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h2
      dsimp only [g] at hne ⊢; split_ifs at hne ⊢ with hi hj hj
      exacts [(hne rfl).elim, hdisj_P₃ j (by omega), (hdisj_P₃ i (by omega)).symm,
        Set.disjoint_singleton.mpr fun h ↦ hne (congrArg _ h)]

/-- Isometric path cover bound (Remark 1 / Theorem 5.2 prerequisite): for `4 ≤ n`, every finite
connected `{K_n, K_{1,n}, F^{(1)}_n, F^{(2)}_n}`-free graph `G` satisfies `ispc G ≤ cIspc n`. -/
theorem mainthm_isometric_i (hn : 4 ≤ n) (hconn : G.Connected) (hK : G.CliqueFree n)
    (hStar : G.IsInducedSubgraphFree (optionStarGraph n))
    (hF1 : G.IsInducedSubgraphFree (graphF1 n)) (hF2 : G.IsInducedSubgraphFree (graphF2 n)) :
    ispc G ≤ cIspc n := by
  obtain ⟨fam, hcard, hcov⟩ := exists_isometricSPCover_le hn hconn hK
    (hStar.mono_right (starGraph_isIndContained_subdividedStarOneGraph n)) hF1 hF2
    (hStar.mono_right (optionStarGraph_isIndContained_graphF3 (by omega)))
  obtain ⟨fam', hcard', hcov', -⟩ := biUnion_split hcard hcov
    fun _ hS' ↦ split_SP_to_isometricPaths hn hconn hStar (hcov.1 _ hS')
  exact (ispc_le_of_isVertexCoverBy hcov').trans hcard'

/-- Isometric path partition bound (Remark 1 / Theorem 5.2 prerequisite): for `4 ≤ n`, every
finite connected `{K_n, K_{1,n}, F^{(1)}_n, F^{(2)}_n, F^{(4)}_n, F^{(5)}_n}`-free graph `G`
satisfies `ispp G ≤ cIspp n` (strictly under standard Lean axioms). -/
theorem mainthm_isometric_ii (hn : 4 ≤ n) (hconn : G.Connected) (hK : G.CliqueFree n)
    (hStar : G.IsInducedSubgraphFree (optionStarGraph n))
    (hF1 : G.IsInducedSubgraphFree (graphF1 n)) (hF2 : G.IsInducedSubgraphFree (graphF2 n))
    (hF4 : G.IsInducedSubgraphFree (graphF4 n)) (hF5 : G.IsInducedSubgraphFree (graphF5 n)) :
    ispp G ≤ cIspp n := by
  obtain ⟨fam, hcard, hpart⟩ := exists_isometricSPPartition_le hn hconn hK
    (hStar.mono_right (starGraph_isIndContained_subdividedStarOneGraph n))
    (hStar.mono_right (starGraph_isIndContained_triangleStarGraph n)) hF1 hF2 hF4 hF5
  obtain ⟨fam', hcard', hcov', hdisj'⟩ := biUnion_split hcard hpart.1
    fun _ hS' ↦ split_SP_to_isometricPaths hn hconn hStar (hpart.1.1 _ hS')
  exact (ispp_le_of_isVertexPartitionBy ⟨hcov', hdisj' hpart.2⟩).trans hcard'

/-- Proposition 3.2(iii) (`\label{mainthm-star/path}` (iii)): for `4 ≤ n`, every finite connected
`{K_n, K_{1,n}, F^{(1)}_n, F^{(2)}_n}`-free graph `G` satisfies `inpc G ≤ cInpc n`. -/
theorem mainthm_star_path_iii (hn : 4 ≤ n) (hconn : G.Connected) (hK : G.CliqueFree n)
    (hStar : G.IsInducedSubgraphFree (optionStarGraph n))
    (hF1 : G.IsInducedSubgraphFree (graphF1 n)) (hF2 : G.IsInducedSubgraphFree (graphF2 n)) :
    inpc G ≤ cInpc n := (inpc_le_ispc G).trans (mainthm_isometric_i hn hconn hK hStar hF1 hF2)

/-- Proposition 3.2(iv) (`\label{mainthm-star/path}` (iv)): for `4 ≤ n`, every finite connected
`{K_n, K_{1,n}, F^{(1)}_n, F^{(2)}_n, F^{(4)}_n, F^{(5)}_n}`-free graph `G` satisfies
`inpp G ≤ cInpp n` (strictly under standard Lean axioms). -/
theorem mainthm_star_path_iv (hn : 4 ≤ n) (hconn : G.Connected) (hK : G.CliqueFree n)
    (hStar : G.IsInducedSubgraphFree (optionStarGraph n))
    (hF1 : G.IsInducedSubgraphFree (graphF1 n)) (hF2 : G.IsInducedSubgraphFree (graphF2 n))
    (hF4 : G.IsInducedSubgraphFree (graphF4 n)) (hF5 : G.IsInducedSubgraphFree (graphF5 n)) :
    inpp G ≤ cInpp n :=
  (inpp_le_ispp G).trans (mainthm_isometric_ii hn hconn hK hStar hF1 hF2 hF4 hF5)

end

end Prop31AndProp32

end Papers.arxiv_2205_14466
