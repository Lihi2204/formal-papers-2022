module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Araujo, Kareem Benaissa, Richard Bi,
   Sean English, Shengan Wu, Pai Zheng, "Rainbow Connection for Complete Multipartite Graphs",
   arXiv:2210.12291, https://arxiv.org/abs/2210.12291, DOI:
   https://doi.org/10.2140/involve.2025.18.755. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.RainbowConnectivity
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Lower Bounds on the Rainbow $k$-Connection Number of Complete Multipartite Graphs

This module formalizes the pigeonhole lower bounds on the rainbow $k$-connection number
$\mathrm{rc}_k(G)$ (`SimpleGraph.rainbowKConnectionNumber`) for unbalanced complete bipartite and
complete multipartite graphs:

1. **Unbalanced complete bipartite graphs (`K_{s, m}`)**: when $s \le 2k - 1$ (with $1 \le k$,
   written `s + 1 ≤ 2 * k`) and $m \ge 4^s + 1$, every $4$-edge-coloring of $K_{s, m}$ assigns
   identical edge-color profiles across the $s$-part to at least two vertices in the $m$-part,
   forcing every rainbow path between them to have length at least $4$ and hence visit at least two
   vertices in the $s$-part; since $2k > s$, $\mathrm{rc}_k(K_{s, m}) \ge 5$
   (`Papers.arxiv_2210_12291.five_le_rainbowKConnectionNumber_completeBipartiteGraph` and its
   `completeMultipartiteGraph` form
   `Papers.arxiv_2210_12291.five_le_rainbowKConnectionNumber_completeMultipartiteGraph_fin_two`).
   The paper focuses on the $k$-connected regime $k \le s$, which is not needed for this coloring
   obstruction.
2. **Unbalanced complete $t$-partite graphs ($t \ge 3$)**: when $t \ge 3$,
   $s_i \le \lceil \frac{2k}{t-1} \rceil - 1$ for all $1 \le i \le t - 1$, and
   $m \ge 3^{s_1 + \dots + s_{t-1}} + 1$, every $3$-edge-coloring identifies the color profiles of
   two vertices in the $m$-part across the remaining parts, forcing every rainbow path between
   them to have length at least $3$ and visit at least two vertices outside the $m$-part; since
   $2k > \sum_{i=1}^{t-1} s_i$, $\mathrm{rc}_k(K_{m, s_1, \dots, s_{t-1}}) \ge 4$
   (`Papers.arxiv_2210_12291.four_le_rainbowKConnectionNumber_completeMultipartiteGraph` and its
   equal-small-parts specialization
   `Papers.arxiv_2210_12291.four_le_rainbowKConnectionNumber_completeMultipartiteGraph_sub_one`).
   Again, the paper's lower bound $\frac{k}{t-1} \le s_i$ is not needed for the coloring
   obstruction.

## Main declarations

- `Papers.arxiv_2210_12291.five_le_rainbowKConnectionNumber_completeBipartiteGraph`
- `Papers.arxiv_2210_12291.five_le_rainbowKConnectionNumber_completeMultipartiteGraph_fin_two`
- `Papers.arxiv_2210_12291.four_le_rainbowKConnectionNumber_completeMultipartiteGraph`
- `Papers.arxiv_2210_12291.four_le_rainbowKConnectionNumber_completeMultipartiteGraph_sub_one`

## Source correspondence

Formalizes Section 3 (Lemma 3.1 and Lemma 3.2) of Igor Araujo, Kareem Benaissa, Richard Bi,
Sean English, Shengan Wu, and Pai Zheng, *Rainbow Connection for Complete Multipartite Graphs*,
`arXiv:2210.12291`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_12291

open SimpleGraph
open Function

section Helpers

private lemma exists_adj_end_mem_support {V : Type*} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (hlen : 1 ≤ p.length) :
    ∃ w ∈ p.support, G.Adj w y := by
  induction p with
  | nil => simp at hlen
  | @cons u z v hadj q ih =>
    cases q with
    | nil => exact ⟨u, by simp, hadj⟩
    | @cons _ w' _ hadj' r =>
      obtain ⟨w, hw, hadjw⟩ := ih (by simp)
      exact ⟨w, List.mem_cons_of_mem u hw, hadjw⟩

private lemma exists_two_not_mem_of_isPath_of_three_le_length {V : Type*} {G : SimpleGraph V}
    {A : Set V} (hind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    {a₁ a₂ : V} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
    {p : G.Walk a₁ a₂} (hp : p.IsPath) (hlen : 3 ≤ p.length) :
    ∃ w₁ ∈ p.support, ∃ w₂ ∈ p.support, w₁ ≠ w₂ ∧ w₁ ∉ A ∧ w₂ ∉ A := by
  cases p with
  | nil => simp at hlen
  | @cons _ v₁ _ h₁ q =>
    cases q with
    | nil => simp at hlen
    | @cons _ v₂ _ h₂ r =>
      have hrlen : 1 ≤ r.length := by
        simp only [Walk.length_cons] at hlen
        omega
      obtain ⟨w₂, hw₂r, hadj₂⟩ := exists_adj_end_mem_support r hrlen
      have hv₁A : v₁ ∉ A := fun hv₁ ↦ hind a₁ ha₁ v₁ hv₁ h₁
      have hw₂A : w₂ ∉ A := fun hw₂ ↦ hind a₂ ha₂ w₂ hw₂ hadj₂.symm
      have hv₁_supp : v₁ ∈ (Walk.cons h₁ (Walk.cons h₂ r)).support := by simp
      have hw₂_supp : w₂ ∈ (Walk.cons h₁ (Walk.cons h₂ r)).support := by
        simp [hw₂r]
      have hnd := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      have hv₁w₂ : v₁ ≠ w₂ := fun heq ↦ hnd.2.1 (heq ▸ hw₂r)
      exact ⟨v₁, hv₁_supp, w₂, hw₂_supp, hv₁w₂, hv₁A, hw₂A⟩

private lemma two_mul_le_card_of_pairwise_disjoint {k : ℕ} {β : Type*} [Fintype β]
    {S : Fin k → Finset β} (hcard : ∀ i, 2 ≤ (S i).card)
    (hdisj : Pairwise (Disjoint on S)) :
    2 * k ≤ Fintype.card β := by
  classical
  have hsum_le : ∑ _i : Fin k, 2 ≤ ∑ i : Fin k, (S i).card :=
    Finset.sum_le_sum fun i _ ↦ hcard i
  have hbi : ∑ i : Fin k, (S i).card = (Finset.univ.biUnion S).card :=
    (Finset.card_biUnion fun i _ j _ hij ↦ hdisj hij).symm
  have hle_univ : (Finset.univ.biUnion S).card ≤ Fintype.card β :=
    Finset.card_le_univ _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hsum_le
  exact hsum_le.trans (hbi ▸ hle_univ)

private lemma four_le_length_completeBipartite_of_same_sig {s m : ℕ}
    {c : (completeBipartiteGraph (Fin s) (Fin m)).EdgeLabeling (Fin 4)}
    {a₁ a₂ : Fin m} (ha : a₁ ≠ a₂)
    (hadj : ∀ (a : Fin m) (b : Fin s),
      (completeBipartiteGraph (Fin s) (Fin m)).Adj (.inr a) (.inl b))
    (hsig : ∀ b : Fin s,
      c ⟨s(.inr a₁, .inl b), hadj a₁ b⟩ = c ⟨s(.inr a₂, .inl b), hadj a₂ b⟩)
    {p : (completeBipartiteGraph (Fin s) (Fin m)).Walk (.inr a₁) (.inr a₂)}
    (hrb : p.IsRainbow c) :
    4 ≤ p.length := by
  cases p with
  | nil => exact (ha rfl).elim
  | @cons _ v₁ _ h₁ q =>
    rcases v₁ with b₁ | a'
    · cases q with
      | @cons _ v₂ _ h₂ r =>
        rcases v₂ with b₂ | a''
        · simp [completeBipartiteGraph_adj] at h₂
        · cases r with
          | nil =>
            have hcol : c ⟨s(.inr a₁, .inl b₁), h₁⟩ = c ⟨s(.inl b₁, .inr a₂), h₂⟩ := by
              have h1 : (⟨s(.inr a₁, .inl b₁), h₁⟩ :
                  (completeBipartiteGraph (Fin s) (Fin m)).edgeSet) =
                  ⟨s(.inr a₁, .inl b₁), hadj a₁ b₁⟩ := Subtype.ext rfl
              have h2 : (⟨s(.inl b₁, .inr a₂), h₂⟩ :
                  (completeBipartiteGraph (Fin s) (Fin m)).edgeSet) =
                  ⟨s(.inr a₂, .inl b₁), hadj a₂ b₁⟩ := Subtype.ext Sym2.eq_swap
              rw [h1, h2, hsig b₁]
            have hnd := Walk.isRainbow_iff.mp hrb
            simp only [Walk.edgeList_cons, Walk.edgeList_nil, List.map_cons, List.map_nil,
              List.nodup_cons, List.mem_singleton] at hnd
            exact (hnd.1 hcol).elim
          | @cons _ v₃ _ h₃ s_walk =>
            rcases v₃ with b₂ | a'''
            · cases s_walk with
              | cons _ _ => simp
            · simp [completeBipartiteGraph_adj] at h₃
    · simp [completeBipartiteGraph_adj] at h₁

private def bipartiteFinTwoIso (s m : ℕ) :
    completeBipartiteGraph (Fin s) (Fin m) ≃g
      completeMultipartiteGraph (fun i : Fin 2 ↦ Fin (if i = 0 then s else m)) where
  toFun
    | .inl x => ⟨0, by simpa using x⟩
    | .inr y => ⟨1, by simpa using y⟩
  invFun
    | ⟨0, x⟩ => .inl (by simpa using x)
    | ⟨1, y⟩ => .inr (by simpa using y)
  left_inv x := by cases x <;> simp
  right_inv := by
    rintro ⟨i, x⟩
    fin_cases i <;> simp
  map_rel_iff' {a b} := by
    cases a <;> cases b <;> simp [completeBipartiteGraph_adj]

private lemma three_le_length_completeMultipartite_of_same_sig {ι : Type*} {V : ι → Type*}
    {c : (completeMultipartiteGraph V).EdgeLabeling (Fin 3)}
    {i₀ : ι} {a₁ a₂ : V i₀} (ha : a₁ ≠ a₂)
    (hsig : ∀ (w : Σ i : ι, V i) (hw : i₀ ≠ w.1),
      c ⟨s(⟨i₀, a₁⟩, w), hw⟩ = c ⟨s(⟨i₀, a₂⟩, w), hw⟩)
    {p : (completeMultipartiteGraph V).Walk ⟨i₀, a₁⟩ ⟨i₀, a₂⟩}
    (hrb : p.IsRainbow c) :
    3 ≤ p.length := by
  cases p with
  | nil => exact (ha rfl).elim
  | @cons _ w _ h₁ q =>
    cases q with
    | nil => exact (h₁ rfl).elim
    | @cons _ v₂ _ h₂ r =>
      cases r with
      | nil =>
        have hcol : c ⟨s(⟨i₀, a₁⟩, w), h₁⟩ = c ⟨s(w, ⟨i₀, a₂⟩), h₂⟩ := by
          have h2 : (⟨s(w, ⟨i₀, a₂⟩), h₂⟩ : (completeMultipartiteGraph V).edgeSet) =
              ⟨s(⟨i₀, a₂⟩, w), h₁⟩ := Subtype.ext Sym2.eq_swap
          rw [h2, hsig w h₁]
        have hnd := Walk.isRainbow_iff.mp hrb
        simp only [Walk.edgeList_cons, Walk.edgeList_nil, List.map_cons, List.map_nil,
          List.nodup_cons, List.mem_singleton] at hnd
        exact (hnd.1 hcol).elim
      | cons _ _ => simp

end Helpers

/-! ### Main Lower-Bound Theorems -/

/-- For any `k, s, m : ℕ` with `s + 1 ≤ 2 * k` (i.e. `s ≤ 2 * k - 1` and `1 ≤ k`) and
`4 ^ s + 1 ≤ m`, the rainbow `k`-connection number of the complete bipartite graph $K_{s, m}$
is at least `5`. The lower bound `k ≤ s` from the paper's `k`-connected regime is not required for
this coloring obstruction. -/
theorem five_le_rainbowKConnectionNumber_completeBipartiteGraph {k s m : ℕ}
    (hs : s + 1 ≤ 2 * k) (hm : 4 ^ s + 1 ≤ m) :
    (5 : ℕ∞) ≤ (completeBipartiteGraph (Fin s) (Fin m)).rainbowKConnectionNumber k := by
  rw [show (5 : ℕ∞) = ((4 : ℕ) : ℕ∞) + 1 by rfl, add_one_le_rainbowKConnectionNumber_iff]
  rintro ⟨c, hc⟩
  let G := completeBipartiteGraph (Fin s) (Fin m)
  have hadj : ∀ (a : Fin m) (b : Fin s), G.Adj (.inr a) (.inl b) := fun _ _ ↦ by
    simp [G, completeBipartiteGraph_adj]
  let sig : Fin m → (Fin s → Fin 4) := fun a b ↦ c ⟨s(.inr a, .inl b), hadj a b⟩
  have hlt : Fintype.card (Fin s → Fin 4) < Fintype.card (Fin m) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    omega
  obtain ⟨a₁, a₂, ha, hsig⟩ := Fintype.exists_ne_map_eq_of_card_lt sig hlt
  have ha_ne : (Sum.inr a₁ : Fin s ⊕ Fin m) ≠ .inr a₂ := fun h ↦ ha (Sum.inr.inj h)
  obtain ⟨P, _, hpath, hrb, hdisj⟩ := hc ha_ne
  classical
  let S : Fin k → Finset (Fin s) :=
    fun i ↦ Finset.univ.filter fun b : Fin s ↦ Sum.inl b ∈ (P i).support
  have hS_card : ∀ i, 2 ≤ (S i).card := by
    intro i
    have hlen4 := four_le_length_completeBipartite_of_same_sig ha hadj (congrFun hsig) (hrb i)
    obtain ⟨w₁, hw₁, w₂, hw₂, hwne, hw₁R, hw₂R⟩ :=
      exists_two_not_mem_of_isPath_of_three_le_length
        (A := {v : Fin s ⊕ Fin m | v.isRight})
        (fun u hu v hv hadj_uv ↦ by
          cases u <;> cases v <;> simp [completeBipartiteGraph_adj] at hu hv hadj_uv)
        (by simp) (by simp) (hpath i) (by omega)
    rcases w₁ with b₁ | _
    · rcases w₂ with b₂ | _
      · have hbne : b₁ ≠ b₂ := fun h ↦ hwne (congrArg Sum.inl h)
        have hsub : ({b₁, b₂} : Finset (Fin s)) ⊆ S i := by
          intro b hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl <;> simp [S, hw₁, hw₂]
        simpa [Finset.card_pair hbne] using Finset.card_le_card hsub
      · simp at hw₂R
    · simp at hw₁R
  have hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro b hbi hbj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hbi hbj
    rcases (Walk.internallyDisjoint_def.mp (hdisj hij)) (.inl b) hbi hbj with h | h <;>
      cases h
  have h2k : 2 * k ≤ Fintype.card (Fin s) := two_mul_le_card_of_pairwise_disjoint hS_card hS_disj
  simp only [Fintype.card_fin] at h2k
  omega

/-- Complete-multipartite formulation of
`Papers.arxiv_2210_12291.five_le_rainbowKConnectionNumber_completeBipartiteGraph` on `Fin 2`
parts. -/
theorem five_le_rainbowKConnectionNumber_completeMultipartiteGraph_fin_two {k s m : ℕ}
    (hs : s + 1 ≤ 2 * k) (hm : 4 ^ s + 1 ≤ m) :
    (5 : ℕ∞) ≤
      (completeMultipartiteGraph
        (fun i : Fin 2 ↦ Fin (if i = 0 then s else m))).rainbowKConnectionNumber k := by
  rw [← (bipartiteFinTwoIso s m).rainbowKConnectionNumber_eq k]
  exact five_le_rainbowKConnectionNumber_completeBipartiteGraph hs hm

/-- For `t ≥ 3`, `s i ≤ ⌈2 * k / (t - 1)⌉ - 1` for all `i : Fin (t - 1)`, and
`3 ^ (∑ i, s i) + 1 ≤ m`, the rainbow `k`-connection number of the complete `t`-partite graph with
part sizes `m, s 0, ..., s (t - 2)` is at least `4`. The paper's lower bound `k / (t - 1) ≤ s i`
is not required for this coloring obstruction. -/
theorem four_le_rainbowKConnectionNumber_completeMultipartiteGraph {k t m : ℕ}
    (ht : 3 ≤ t) {s : Fin (t - 1) → ℕ}
    (hs_hi : ∀ i, s i + 1 ≤ (2 * k + t - 2) / (t - 1))
    (hm : 3 ^ (∑ i, s i) + 1 ≤ m) :
    (4 : ℕ∞) ≤
      (completeMultipartiteGraph
        (fun i : Fin t ↦
          Fin (if i.val = 0 then m else s ⟨i.val - 1, by omega⟩))).rainbowKConnectionNumber k := by
  rw [show (4 : ℕ∞) = ((3 : ℕ) : ℕ∞) + 1 by rfl, add_one_le_rainbowKConnectionNumber_iff]
  rintro ⟨c, hc⟩
  let V_part : Fin t → Type := fun i ↦ Fin (if i.val = 0 then m else s ⟨i.val - 1, by omega⟩)
  let i₀ : Fin t := ⟨0, by omega⟩
  let mk₀ : Fin m → V_part i₀ := fun a ↦ ⟨a.val, by simp [i₀, a.isLt]⟩
  have hmk₀_inj : Injective mk₀ := fun _ _ h ↦ Fin.ext (congrArg Fin.val h)
  let B := Σ j : Fin (t - 1), Fin (s j)
  let toB : B → Σ i : Fin t, V_part i := fun ⟨j, x⟩ ↦
    ⟨⟨j.val + 1, by omega⟩, ⟨x.val, by simp [x.isLt]⟩⟩
  have htoB_ne : ∀ b : B, i₀ ≠ (toB b).1 := fun ⟨j, _⟩ h ↦ by
    have hval := congrArg Fin.val h
    dsimp only [i₀, toB] at hval
    omega
  have hexB : ∀ w : Σ i : Fin t, V_part i, w.1 ≠ i₀ → ∃ b : B, toB b = w := by
    rintro ⟨⟨_ | j, hj⟩, xw⟩ hiw
    · exact absurd rfl hiw
    · refine ⟨⟨⟨j, by omega⟩, ⟨xw.val, ?_⟩⟩, ?_⟩
      · have hlt := xw.isLt
        dsimp [V_part] at hlt
        exact hlt
      · exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
  let sig : Fin m → (B → Fin 3) := fun a b ↦
    c ⟨s(⟨i₀, mk₀ a⟩, toB b), htoB_ne b⟩
  have hlt : Fintype.card (B → Fin 3) < Fintype.card (Fin m) := by
    simp only [B, Fintype.card_fun, Fintype.card_sigma, Fintype.card_fin]
    omega
  obtain ⟨a₁, a₂, ha, hsig⟩ := Fintype.exists_ne_map_eq_of_card_lt sig hlt
  have hmk_ne : mk₀ a₁ ≠ mk₀ a₂ := fun h ↦ ha (hmk₀_inj h)
  let v₁ : Σ i : Fin t, V_part i := ⟨i₀, mk₀ a₁⟩
  let v₂ : Σ i : Fin t, V_part i := ⟨i₀, mk₀ a₂⟩
  have hv_ne : v₁ ≠ v₂ := fun heq ↦ hmk_ne (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
  have hsig_all : ∀ (w : Σ i : Fin t, V_part i) (hw : i₀ ≠ w.1),
      c ⟨s(v₁, w), hw⟩ = c ⟨s(v₂, w), hw⟩ := by
    intro w hw
    obtain ⟨b, rfl⟩ := hexB w hw.symm
    exact congrFun hsig b
  obtain ⟨P, _, hpath, hrb, hdisj⟩ := hc hv_ne
  classical
  let S : Fin k → Finset B :=
    fun r ↦ Finset.univ.filter fun b : B ↦ toB b ∈ (P r).support
  have hS_card : ∀ r, 2 ≤ (S r).card := by
    intro r
    have hlen3 := three_le_length_completeMultipartite_of_same_sig hmk_ne hsig_all (hrb r)
    obtain ⟨w₁, hw₁, w₂, hw₂, hwne, hw₁A, hw₂A⟩ :=
      exists_two_not_mem_of_isPath_of_three_le_length
        (A := {v : Σ i : Fin t, V_part i | v.1 = i₀})
        (fun u hu v hv hadj_uv ↦ by
          change u.1 ≠ v.1 at hadj_uv
          exact hadj_uv (hu.trans hv.symm))
        rfl rfl (hpath r) hlen3
    obtain ⟨b₁, hb₁⟩ := hexB w₁ hw₁A
    obtain ⟨b₂, hb₂⟩ := hexB w₂ hw₂A
    have hbne : b₁ ≠ b₂ := fun h ↦ hwne (hb₁.symm.trans ((congrArg toB h).trans hb₂))
    have hsub : ({b₁, b₂} : Finset B) ⊆ S r := by
      intro b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> simp [S, hb₁, hb₂, hw₁, hw₂]
    simpa [Finset.card_pair hbne] using Finset.card_le_card hsub
  have hS_disj : Pairwise fun r₁ r₂ ↦ Disjoint (S r₁) (S r₂) := by
    intro r₁ r₂ hr
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
    rcases (Walk.internallyDisjoint_def.mp (hdisj hr)) (toB b) hb₁ hb₂ with h | h
    · exact htoB_ne b (congrArg Sigma.fst h).symm
    · exact htoB_ne b (congrArg Sigma.fst h).symm
  have h2k : 2 * k ≤ Fintype.card B := two_mul_le_card_of_pairwise_disjoint hS_card hS_disj
  simp only [B, Fintype.card_sigma, Fintype.card_fin] at h2k
  have hsum_lt : (t - 1) * ∑ i : Fin (t - 1), s i < (t - 1) * (2 * k) := by
    rw [Finset.mul_sum]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (t - 1))), (t - 1) * s i < 2 * k := by
      intro i _
      have hdiv : (t - 1) * ((2 * k + t - 2) / (t - 1)) ≤ 2 * k + t - 2 :=
        Nat.mul_div_le _ _
      have hmul : (t - 1) * (s i + 1) ≤ (t - 1) * ((2 * k + t - 2) / (t - 1)) :=
        Nat.mul_le_mul_left _ (hs_hi i)
      rw [Nat.mul_add_one] at hmul
      omega
    have hlt_sum := Finset.sum_lt_sum_of_nonempty
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) hterm
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hlt_sum
  have hsum_lt' : ∑ i : Fin (t - 1), s i < 2 * k := Nat.lt_of_mul_lt_mul_left hsum_lt
  omega

/-- Equal-small-parts specialization of
`Papers.arxiv_2210_12291.four_le_rainbowKConnectionNumber_completeMultipartiteGraph` with small
part size `s₀ = ⌈2 * k / (t - 1)⌉ - 1` and large part size `3 ^ ((t - 1) * s₀) + 1`. -/
theorem four_le_rainbowKConnectionNumber_completeMultipartiteGraph_sub_one
    {k t : ℕ} (hk : 2 ≤ k) (ht : 3 ≤ t) :
    let s₀ := (2 * k + t - 2) / (t - 1) - 1
    (4 : ℕ∞) ≤
      (completeMultipartiteGraph fun i : Fin t ↦
        Fin (if i.val = 0 then 3 ^ ((t - 1) * s₀) + 1 else s₀)).rainbowKConnectionNumber k := by
  intro s₀
  have hq_pos : 1 ≤ (2 * k + t - 2) / (t - 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  exact four_le_rainbowKConnectionNumber_completeMultipartiteGraph ht
    (s := fun _ : Fin (t - 1) ↦ s₀)
    (fun _ ↦ by dsimp only [s₀]; omega)
    (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])

end Papers.arxiv_2210_12291
