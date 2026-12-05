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
public import Mathlib.Data.Rat.Floor

/-!
# Bipartite Upper Bound and Multipartite Construction for Section 2

This module formalizes Lemma 2.1 and Construction 2.2 (`\label{construction c_{t,K}}`) from
Section 2 of Igor Araujo, Kareem Benaissa, Richard Bi, Sean English, Shengan Wu, and Pai Zheng,
*Rainbow Connection for Complete Multipartite Graphs* (`arXiv:2210.12291`), together with
multipartite graph isomorphism and arithmetic ceiling-division helpers:

1. **Walk-family and arithmetic helpers**: finite-index path-family extraction
   (`exists_fin_witness_of_fintype`) and ceiling-division bounds for $\lceil 2k / (t - 1) \rceil$
   (`ceil_two_mul_div_pred_eq`, `two_mul_le_pred_mul_ceil_div`, `le_half_pred_mul_ceil_div`,
   `le_even_case1_count`, `le_half_mul_ceil_div`).
2. **Complete multipartite graph helpers**: part-permutation graph isomorphisms
   (`completeMultipartiteGraphPermIso`), the $2$-part specialization to `completeBipartiteGraph`
   (`completeMultipartiteGraphFinTwoIso`), and bipartiteness of $2$-part complete multipartite
   graphs (`isBipartite_completeMultipartiteGraph_fin_two`).
3. **Bipartite $4$-coloring upper bound (Lemma 2.1)**: defines the $4$-coloring
   `bipartiteFourColoring` and proves $\mathrm{rc}_k(K_{a, b}) \le 4$ whenever $a, b \ge 2k$
   (`isRainbowKConnectedColoring_bipartiteFourColoring`,
   `rainbowKConnectionNumber_completeBipartiteGraph_le_four`,
   `rainbowKConnectionNumber_completeMultipartiteGraph_fin_two_le_four`).
4. **Multipartite $3$-coloring construction (Construction 2.2)**: defines $c_{t, K}$
   (`multipartiteConstructionSym2`, `multipartiteConstructionColoring`) with parts
   $0, \dots, \lfloor t/2 \rfloor - 1$ as $A_i$, parts
   $\lfloor t/2 \rfloor, \dots, 2\lfloor t/2 \rfloor - 1$ as $B_i$, and part $2\lfloor t/2 \rfloor$
   (when $t$ is odd) as $X$, together with `@[simp]` evaluation, even $A \leftrightarrow B$ swap,
   and odd restriction lemmas.

## Main declarations

- `Papers.arxiv_2210_12291.exists_fin_witness_of_fintype`
- `Papers.arxiv_2210_12291.ceil_two_mul_div_pred_eq`,
  `Papers.arxiv_2210_12291.two_mul_le_pred_mul_ceil_div`,
  `Papers.arxiv_2210_12291.le_half_pred_mul_ceil_div`,
  `Papers.arxiv_2210_12291.le_even_case1_count`,
  `Papers.arxiv_2210_12291.le_half_mul_ceil_div`
- `Papers.arxiv_2210_12291.completeMultipartiteGraphPermIso`,
  `Papers.arxiv_2210_12291.completeMultipartiteGraphFinTwoIso`,
  `Papers.arxiv_2210_12291.isBipartite_completeMultipartiteGraph_fin_two`
- `Papers.arxiv_2210_12291.bipartiteFourColoring`,
  `Papers.arxiv_2210_12291.isRainbowKConnectedColoring_bipartiteFourColoring`,
  `Papers.arxiv_2210_12291.rainbowKConnectionNumber_completeBipartiteGraph_le_four`,
  `Papers.arxiv_2210_12291.rainbowKConnectionNumber_completeMultipartiteGraph_fin_two_le_four`
- `Papers.arxiv_2210_12291.multipartiteConstructionSym2`,
  `Papers.arxiv_2210_12291.multipartiteConstructionColoring`,
  `Papers.arxiv_2210_12291.multipartiteConstructionSym2_even_swapAB`,
  `Papers.arxiv_2210_12291.multipartiteConstructionSym2_odd_restrict`

## Source correspondence

Corresponds to `main.tex` lines 124–330:
- Lemma 2.1 and Figure 1: `isRainbowKConnectedColoring_bipartiteFourColoring`,
  `rainbowKConnectionNumber_completeBipartiteGraph_le_four`,
  `rainbowKConnectionNumber_completeMultipartiteGraph_fin_two_le_four`.
- Construction 2.2 (`\label{construction c_{t,K}}`) and Figure 2:
  `multipartiteConstructionSym2`, `multipartiteConstructionColoring`,
  `multipartiteConstructionSym2_even_swapAB`, `multipartiteConstructionSym2_odd_restrict`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_12291

open SimpleGraph Function

/-! ### Witness Extraction and Ceiling-Division Arithmetic -/

section Helpers

/-- Extract an injective, pairwise internally disjoint `Fin k`-indexed rainbow path family from
a `[Fintype ι]`-indexed family satisfying the internal-vertex-set criterion with
`k ≤ Fintype.card ι`. -/
theorem exists_fin_witness_of_fintype {V α ι : Type*} [Fintype ι] {G : SimpleGraph V}
    {c : G.EdgeLabeling α} {u v : V} {k : ℕ} (hk : k ≤ Fintype.card ι)
    {P : ι → G.Walk u v} {S : ι → Set V}
    (hvisit : ∀ i, ∃ w ∈ (P i).support, w ∈ S i)
    (hend : ∀ i, ∀ w ∈ S i, w ≠ u ∧ w ≠ v)
    (hsupp : ∀ i, ∀ w ∈ (P i).support, w = u ∨ w = v ∨ w ∈ S i)
    (hdisj : Pairwise (Disjoint on S))
    (hpath : ∀ i, (P i).IsPath)
    (hrb : ∀ i, (P i).IsRainbow c) :
    ∃ Q : Fin k → G.Walk u v, Function.Injective Q ∧ (∀ i, (Q i).IsPath) ∧
      (∀ i, (Q i).IsRainbow c) ∧ Pairwise fun i j ↦ (Q i).InternallyDisjoint (Q j) := by
  obtain ⟨hinj, hpdisj⟩ :=
    Walk.injective_and_pairwise_internallyDisjoint_of_sets hvisit hend hsupp hdisj
  let e := (Fintype.equivFin ι).symm
  exact exists_injective_isPath_isRainbow_internallyDisjoint_of_le hk
    ⟨P ∘ e, hinj.comp e.injective, fun i ↦ hpath (e i), fun i ↦ hrb (e i),
      fun i j hij ↦ hpdisj (e.injective.ne hij)⟩

/-- For `2 ≤ t`, the rational ceiling `⌈(2 * k : ℚ) / (t - 1)⌉₊` agrees with the integer ceiling
quotient `(2 * k + t - 2) / (t - 1)`. -/
theorem ceil_two_mul_div_pred_eq {k t : ℕ} (ht : 2 ≤ t) :
    ⌈(2 * k : ℚ) / ((t : ℚ) - 1)⌉₊ = (2 * k + t - 2) / (t - 1) := by
  set d := t - 1
  have hd_pos : 0 < d := by omega
  have hd_qpos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
  have ht_sub : (t : ℚ) - 1 = (d : ℚ) := by
    have ht1 : 1 ≤ t := by omega
    rw [← Nat.cast_one, ← Nat.cast_sub ht1]
  have hnum_eq : 2 * k + t - 2 = 2 * k + d - 1 := by omega
  rw [ht_sub, hnum_eq]
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le, div_le_iff₀ hd_qpos]
    have hmul : 2 * k ≤ ((2 * k + d - 1) / d) * d := by
      have hlt := Nat.lt_mul_div_succ (2 * k + d - 1) hd_pos
      rw [Nat.mul_add_one, Nat.mul_comm d] at hlt
      omega
    exact_mod_cast hmul
  · set q := ⌈(2 * k : ℚ) / (d : ℚ)⌉₊
    have hle_q : (2 * k : ℚ) / (d : ℚ) ≤ (q : ℚ) := Nat.le_ceil _
    rw [div_le_iff₀ hd_qpos] at hle_q
    have hle_nat : 2 * k ≤ q * d := by exact_mod_cast hle_q
    have hlt_mul : 2 * k + d - 1 < (q + 1) * d := by rw [Nat.add_one_mul q d]; omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd_pos).mpr hlt_mul)

/-- For `3 ≤ t`, `(t - 1) * ⌈2k / (t - 1)⌉ ≥ 2k`, where `⌈2k / (t - 1)⌉` is realized in `ℕ`
as `(2 * k + t - 2) / (t - 1)`. -/
theorem two_mul_le_pred_mul_ceil_div {k t : ℕ} (ht : 3 ≤ t) :
    2 * k ≤ (t - 1) * ((2 * k + t - 2) / (t - 1)) := by
  have hlt := Nat.lt_mul_div_succ (2 * k + t - 2) (by omega : 0 < t - 1)
  rw [Nat.mul_add_one] at hlt
  omega

/-- Path-count inequality for the same-part case of the even-`t` upper bound:
`k ≤ (t / 2 - 1) * s + s / 2` where `s = ⌈2k / (t - 1)⌉`. -/
theorem le_even_case1_count {k t : ℕ} (ht_even : Even t) (ht : 4 ≤ t) :
    k ≤ (t / 2 - 1) * ((2 * k + t - 2) / (t - 1)) + ((2 * k + t - 2) / (t - 1)) / 2 := by
  set s := (2 * k + t - 2) / (t - 1)
  have h1 : 2 * k ≤ (t - 1) * s := two_mul_le_pred_mul_ceil_div (by omega)
  have ht_eq : 2 * (t / 2 - 1) + 1 = t - 1 := by obtain ⟨m, rfl⟩ := ht_even; omega
  have hmul : (t - 1) * s = (2 * (t / 2 - 1)) * s + s := by rw [← ht_eq, Nat.succ_mul]
  rw [hmul, Nat.mul_assoc] at h1
  omega

/-- For `3 ≤ t` (both odd and even), `((t - 1) / 2) * ⌈2k / (t - 1)⌉ ≥ k` except when `t` is
even and `⌈2k / (t - 1)⌉` is odd; in particular, for odd `t ≥ 3`,
`k ≤ ((t - 1) / 2) * ((2 * k + t - 2) / (t - 1))`. -/
theorem le_half_pred_mul_ceil_div {k t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t) :
    k ≤ ((t - 1) / 2) * ((2 * k + t - 2) / (t - 1)) := by
  set s := (2 * k + t - 2) / (t - 1)
  have h1 : 2 * k ≤ (t - 1) * s := two_mul_le_pred_mul_ceil_div ht
  have h2 : 2 * ((t - 1) / 2) = t - 1 := by obtain ⟨m, rfl⟩ := ht_odd; omega
  rw [← h2, Nat.mul_assoc] at h1
  omega

/-- For even `t ≥ 4`, `(t / 2) * ⌈2k / (t - 1)⌉ ≥ k`. -/
theorem le_half_mul_ceil_div {k t : ℕ} (ht_even : Even t) (ht : 4 ≤ t) :
    k ≤ (t / 2) * ((2 * k + t - 2) / (t - 1)) := by
  set s := (2 * k + t - 2) / (t - 1)
  have h1 : k ≤ (t / 2 - 1) * s + s / 2 := le_even_case1_count (k := k) ht_even ht
  have h2 : (t / 2 - 1) * s + s = (t / 2) * s := by
    have hm : t / 2 - 1 + 1 = t / 2 := by omega
    conv_rhs => rw [← hm, Nat.succ_mul]
  calc
    k ≤ (t / 2 - 1) * s + s / 2 := h1
    _ ≤ (t / 2 - 1) * s + s := Nat.add_le_add_left (Nat.div_le_self s 2) _
    _ = (t / 2) * s := h2

end Helpers

/-! ### Complete Multipartite Graph Helpers -/

section CompleteMultipartiteHelpers

/-- Reindexing the parts of a `completeMultipartiteGraph` along an equivalence `e : ι' ≃ ι`
yields a graph isomorphism. -/
def completeMultipartiteGraphPermIso {ι ι' : Type*} (V : ι → Type*) (e : ι' ≃ ι) :
    completeMultipartiteGraph (fun i' ↦ V (e i')) ≃g completeMultipartiteGraph V where
  toEquiv := Equiv.sigmaCongrLeft e
  map_rel_iff' {x y} := by simp [e.injective.ne_iff]

/-- Application of `completeMultipartiteGraphPermIso` agrees with `Equiv.sigmaCongrLeft`. -/
@[simp]
theorem completeMultipartiteGraphPermIso_apply {ι ι' : Type*} (V : ι → Type*) (e : ι' ≃ ι)
    (x : Σ i', V (e i')) :
    completeMultipartiteGraphPermIso V e x = Equiv.sigmaCongrLeft e x := by rfl

/-- Inverse application of `completeMultipartiteGraphPermIso` agrees with
`(Equiv.sigmaCongrLeft e).symm`. -/
@[simp]
theorem completeMultipartiteGraphPermIso_symm_apply {ι ι' : Type*} (V : ι → Type*) (e : ι' ≃ ι)
    (x : Σ i, V i) :
    (completeMultipartiteGraphPermIso V e).symm x = (Equiv.sigmaCongrLeft e).symm x := by rfl

/-- A `2`-part `completeMultipartiteGraph` with parts `V` and `W` in the same universe is
canonically isomorphic to `completeBipartiteGraph V W`. -/
def completeMultipartiteGraphFinTwoIso.{u} (V W : Type u) :
    completeMultipartiteGraph (fun i : Fin 2 ↦ if i = 0 then V else W) ≃g
      completeBipartiteGraph V W where
  toFun | ⟨0, v⟩ => Sum.inl v | ⟨1, w⟩ => Sum.inr w
  invFun | Sum.inl v => ⟨0, v⟩ | Sum.inr w => ⟨1, w⟩
  left_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  right_inv | Sum.inl _ => rfl | Sum.inr _ => rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨i, x⟩; rcases y with ⟨j, y⟩
    fin_cases i <;> fin_cases j <;> simp

/-- `completeMultipartiteGraphFinTwoIso` maps `⟨0, v⟩` to `Sum.inl v`. -/
@[simp]
theorem completeMultipartiteGraphFinTwoIso_apply_zero.{u} (V W : Type u) (v : V) :
    completeMultipartiteGraphFinTwoIso V W ⟨0, v⟩ = Sum.inl v := by rfl

/-- `completeMultipartiteGraphFinTwoIso` maps `⟨1, w⟩` to `Sum.inr w`. -/
@[simp]
theorem completeMultipartiteGraphFinTwoIso_apply_one.{u} (V W : Type u) (w : W) :
    completeMultipartiteGraphFinTwoIso V W ⟨1, w⟩ = Sum.inr w := by rfl

/-- `(completeMultipartiteGraphFinTwoIso V W).symm` maps `Sum.inl v` to `⟨0, v⟩`. -/
@[simp]
theorem completeMultipartiteGraphFinTwoIso_symm_inl.{u} (V W : Type u) (v : V) :
    (completeMultipartiteGraphFinTwoIso V W).symm (Sum.inl v) = ⟨0, v⟩ := by rfl

/-- `(completeMultipartiteGraphFinTwoIso V W).symm` maps `Sum.inr w` to `⟨1, w⟩`. -/
@[simp]
theorem completeMultipartiteGraphFinTwoIso_symm_inr.{u} (V W : Type u) (w : W) :
    (completeMultipartiteGraphFinTwoIso V W).symm (Sum.inr w) = ⟨1, w⟩ := by rfl

/-- Every `2`-part `completeMultipartiteGraph` is bipartite. -/
theorem isBipartite_completeMultipartiteGraph_fin_two (V : Fin 2 → Type*) :
    (completeMultipartiteGraph V).IsBipartite :=
  ⟨Coloring.mk Sigma.fst fun h ↦ h⟩

end CompleteMultipartiteHelpers

/-! ### Bipartite Upper Bound (`k`-Connectivity with 4 Colors, Lemma 2.1) -/

section BipartiteUpperBound

private def bipartiteFourColorSym2 {a b : ℕ} (k : ℕ) : Sym2 (Fin a ⊕ Fin b) → Fin 4 :=
  Sym2.lift ⟨fun u v ↦ match u, v with
    | .inl i, .inr j | .inr j, .inl i =>
      if i.val < k then
        if j.val < k then 0 else 1
      else
        if j.val < k then 2 else 3
    | _, _ => 0,
    fun u v ↦ by cases u <;> cases v <;> rfl⟩

@[simp]
private lemma bipartiteFourColorSym2_inl_inr {a b k : ℕ} (i : Fin a) (j : Fin b) :
    bipartiteFourColorSym2 k s(.inl i, .inr j) =
      if i.val < k then (if j.val < k then 0 else 1) else (if j.val < k then 2 else 3) := by
  rfl

@[simp]
private lemma bipartiteFourColorSym2_inr_inl {a b k : ℕ} (j : Fin b) (i : Fin a) :
    bipartiteFourColorSym2 k s(.inr j, .inl i) =
      if i.val < k then (if j.val < k then 0 else 1) else (if j.val < k then 2 else 3) := by
  rfl

/-- Explicit `4`-edge-coloring of `completeBipartiteGraph (Fin a) (Fin b)` partitioning `Fin a`
into `{i | i < k}` and `{i | k ≤ i}` and `Fin b` into `{j | j < k}` and `{j | k ≤ j}`. -/
def bipartiteFourColoring (a b k : ℕ) :
    (completeBipartiteGraph (Fin a) (Fin b)).EdgeLabeling (Fin 4) :=
  EdgeLabeling.ofSym2 (completeBipartiteGraph (Fin a) (Fin b)) (bipartiteFourColorSym2 k)

@[simp]
private lemma bipartiteFourColoring_get {a b k : ℕ} {u v : Fin a ⊕ Fin b}
    (h : (completeBipartiteGraph (Fin a) (Fin b)).Adj u v) :
    (bipartiteFourColoring a b k).get u v h = bipartiteFourColorSym2 k s(u, v) := by
  rfl

private lemma bipartite_inl_inl_fourStep {a b k : ℕ} (hb : 2 * k ≤ b)
    {i₁ i₂ : Fin a} (huv : (Sum.inl i₁ : Fin a ⊕ Fin b) ≠ .inl i₂)
    (a' : Fin k → Fin a) (ha'_inj : Injective a')
    (ha'_prop : ∀ t, (a' t).val < k ↔ ¬ i₁.val < k)
    (hi_eq : i₁.val < k ↔ i₂.val < k) :
    ∃ Q : Fin k → (completeBipartiteGraph (Fin a) (Fin b)).Walk (.inl i₁) (.inl i₂),
      Injective Q ∧ (∀ t, (Q t).IsPath) ∧
      (∀ t, (Q t).IsRainbow (bipartiteFourColoring a b k)) ∧
      Pairwise fun s t ↦ (Q s).InternallyDisjoint (Q t) := by
  let G := completeBipartiteGraph (Fin a) (Fin b)
  let b1 : Fin k → Fin b := fun t ↦ ⟨t.val, by omega⟩
  let b2 : Fin k → Fin b := fun t ↦ ⟨k + t.val, by omega⟩
  have h1 : ∀ t : Fin k, G.Adj (.inl i₁) (.inr (b1 t)) := fun _ ↦ Or.inl ⟨rfl, rfl⟩
  have h2 : ∀ t : Fin k, G.Adj (.inr (b1 t)) (.inl (a' t)) := fun _ ↦ Or.inr ⟨rfl, rfl⟩
  have h3 : ∀ t : Fin k, G.Adj (.inl (a' t)) (.inr (b2 t)) := fun _ ↦ Or.inl ⟨rfl, rfl⟩
  have h4 : ∀ t : Fin k, G.Adj (.inr (b2 t)) (.inl i₂) := fun _ ↦ Or.inr ⟨rfl, rfl⟩
  let P : Fin k → G.Walk (.inl i₁) (.inl i₂) :=
    fun t ↦ Walk.fourStep (h1 t) (h2 t) (h3 t) (h4 t)
  let S : Fin k → Set (Fin a ⊕ Fin b) := fun t ↦ {.inr (b1 t), .inl (a' t), .inr (b2 t)}
  refine exists_fin_witness_of_fintype (P := P) (S := S) (by simp)
    (fun t ↦ ⟨.inr (b1 t), by simp [P], by simp [S]⟩)
    (fun t w hw ↦ by
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨by simp, by simp⟩
      · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have heq := congrArg Fin.val (Sum.inl.inj h)
          have hlt := ha'_prop t
          rw [heq] at hlt; tauto
        · have heq := congrArg Fin.val (Sum.inl.inj h)
          have hlt := ha'_prop t
          rw [heq, ← hi_eq] at hlt; tauto
      · exact ⟨by simp, by simp⟩)
    (fun t w hw ↦ by
      simp only [P, Walk.support_fourStep, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [S])
    (fun t₁ t₂ hne ↦ by
      dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro w hw₁ hw₂
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hw₁ hw₂
      rcases hw₁ with rfl | rfl | rfl <;> rcases hw₂ with h | h | h
      · exact hne (Fin.ext (by simpa [b1] using congrArg Fin.val (Sum.inr.inj h)))
      · nomatch h
      · have hv := congrArg Fin.val (Sum.inr.inj h); dsimp [b1, b2] at hv; omega
      · nomatch h
      · exact hne (ha'_inj (Sum.inl.inj h))
      · nomatch h
      · have hv := congrArg Fin.val (Sum.inr.inj h); dsimp [b1, b2] at hv; omega
      · nomatch h
      · exact hne (Fin.ext (by
          have hv := congrArg Fin.val (Sum.inr.inj h); dsimp [b2] at hv; omega)))
    (fun t ↦ by
      rw [Walk.isPath_fourStep]
      refine ⟨fun h ↦ ?_, by simp, huv, fun h ↦ ?_, by simp, fun h ↦ ?_⟩
      · have heq := congrArg Fin.val (Sum.inl.inj h)
        have hlt := ha'_prop t; rw [← heq] at hlt; tauto
      · have hv := congrArg Fin.val (Sum.inr.inj h); dsimp [b1, b2] at hv; omega
      · have heq := congrArg Fin.val (Sum.inl.inj h); have hlt := ha'_prop t
        rw [heq, ← hi_eq] at hlt; tauto)
    (fun t ↦ by
      rw [Walk.isRainbow_fourStep_get]
      have hb1 : (b1 t).val < k := t.isLt
      have hb2 : ¬ (b2 t).val < k := by dsimp [b2]; omega
      by_cases hi₁ : i₁.val < k
      · have hi₂ : i₂.val < k := hi_eq.mp hi₁
        have ha' : ¬ (a' t).val < k := by rw [ha'_prop t]; exact not_not.mpr hi₁
        simp only [bipartiteFourColoring_get, bipartiteFourColorSym2_inl_inr,
          bipartiteFourColorSym2_inr_inl, hi₁, hi₂, hb1, hb2, ha', ↓reduceIte]; decide
      · have hi₂ : ¬ i₂.val < k := by rwa [← hi_eq]
        have ha' : (a' t).val < k := (ha'_prop t).mpr hi₁
        simp only [bipartiteFourColoring_get, bipartiteFourColorSym2_inl_inr,
          bipartiteFourColorSym2_inr_inl, hi₁, hi₂, hb1, hb2, ha', ↓reduceIte]; decide)

private lemma bipartite_inl_inl_twoStep {a b k : ℕ} (hb : 2 * k ≤ b)
    {i₁ i₂ : Fin a} (huv : (Sum.inl i₁ : Fin a ⊕ Fin b) ≠ .inl i₂)
    (hi₁ : i₁.val < k) (hi₂ : ¬ i₂.val < k) :
    ∃ Q : Fin k → (completeBipartiteGraph (Fin a) (Fin b)).Walk (.inl i₁) (.inl i₂),
      Injective Q ∧ (∀ t, (Q t).IsPath) ∧
      (∀ t, (Q t).IsRainbow (bipartiteFourColoring a b k)) ∧
      Pairwise fun s t ↦ (Q s).InternallyDisjoint (Q t) := by
  let G := completeBipartiteGraph (Fin a) (Fin b)
  let b1 : Fin k → Fin b := fun t ↦ ⟨t.val, by omega⟩
  have h1 : ∀ t : Fin k, G.Adj (.inl i₁) (.inr (b1 t)) := fun _ ↦ Or.inl ⟨rfl, rfl⟩
  have h2 : ∀ t : Fin k, G.Adj (.inr (b1 t)) (.inl i₂) := fun _ ↦ Or.inr ⟨rfl, rfl⟩
  let P : Fin k → G.Walk (.inl i₁) (.inl i₂) := fun t ↦ Walk.twoStep (h1 t) (h2 t)
  let S : Fin k → Set (Fin a ⊕ Fin b) := fun t ↦ {.inr (b1 t)}
  refine exists_fin_witness_of_fintype (P := P) (S := S) (by simp)
    (fun t ↦ ⟨.inr (b1 t), by simp [P], by simp [S]⟩)
    (fun t w hw ↦ by rcases Set.mem_singleton_iff.mp hw with rfl; simp)
    (fun t w hw ↦ by
      simp only [P, Walk.support_twoStep, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> simp [S])
    (fun t₁ t₂ hne ↦ by
      dsimp only [Function.onFun, S]
      exact Set.disjoint_singleton.mpr fun h ↦
        hne (Fin.ext (by simpa [b1] using congrArg Fin.val (Sum.inr.inj h))))
    (fun t ↦ (Walk.isPath_twoStep (h1 t) (h2 t)).mpr huv)
    (fun t ↦ by
      rw [Walk.isRainbow_twoStep_get]
      have hb1 : (b1 t).val < k := t.isLt
      simp only [bipartiteFourColoring_get, bipartiteFourColorSym2_inl_inr,
        bipartiteFourColorSym2_inr_inl, hi₁, hi₂, hb1, ↓reduceIte]; decide)

private lemma bipartite_inl_inl_witness {a b k : ℕ} (ha : 2 * k ≤ a) (hb : 2 * k ≤ b)
    {i₁ i₂ : Fin a} (huv : (Sum.inl i₁ : Fin a ⊕ Fin b) ≠ .inl i₂) :
    ∃ Q : Fin k → (completeBipartiteGraph (Fin a) (Fin b)).Walk (.inl i₁) (.inl i₂),
      Injective Q ∧ (∀ t, (Q t).IsPath) ∧
      (∀ t, (Q t).IsRainbow (bipartiteFourColoring a b k)) ∧
      Pairwise fun s t ↦ (Q s).InternallyDisjoint (Q t) := by
  by_cases hi₁ : i₁.val < k <;> by_cases hi₂ : i₂.val < k
  · exact bipartite_inl_inl_fourStep hb huv (fun t ↦ ⟨k + t.val, by omega⟩)
      (fun s t h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      (fun t ↦ by dsimp; simp [hi₁]) (by simp [hi₁, hi₂])
  · exact bipartite_inl_inl_twoStep hb huv hi₁ hi₂
  · exact exists_injective_isPath_isRainbow_internallyDisjoint_symm
      (bipartite_inl_inl_twoStep hb huv.symm hi₂ hi₁)
  · exact bipartite_inl_inl_fourStep hb huv (fun t ↦ ⟨t.val, by omega⟩)
      (fun s t h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun t ↦ by dsimp; simp [hi₁, t.isLt]) (by simp [hi₁, hi₂])

private lemma bipartite_inl_inr_witness {a b k : ℕ} (ha : 2 * k ≤ a) (hb : 2 * k ≤ b)
    (i : Fin a) (j : Fin b) :
    ∃ Q : Fin k → (completeBipartiteGraph (Fin a) (Fin b)).Walk (.inl i) (.inr j),
      Injective Q ∧ (∀ t, (Q t).IsPath) ∧
      (∀ t, (Q t).IsRainbow (bipartiteFourColoring a b k)) ∧
      Pairwise fun s t ↦ (Q s).InternallyDisjoint (Q t) := by
  let G := completeBipartiteGraph (Fin a) (Fin b)
  let a' : Fin k → Fin a := fun t ↦ if i.val < k then ⟨k + t.val, by omega⟩ else ⟨t.val, by omega⟩
  let b' : Fin k → Fin b := fun t ↦ if j.val < k then ⟨k + t.val, by omega⟩ else ⟨t.val, by omega⟩
  have ha'_inj : Injective a' := fun s t h ↦ by
    dsimp [a'] at h
    split_ifs at h <;> exact Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)
  have hb'_inj : Injective b' := fun s t h ↦ by
    dsimp [b'] at h
    split_ifs at h <;> exact Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)
  have ha'_prop : ∀ t, (a' t).val < k ↔ ¬ i.val < k := fun t ↦ by
    dsimp [a']; split_ifs with hi
    · exact ⟨fun h ↦ by dsimp at h; omega, fun h ↦ absurd hi h⟩
    · exact ⟨fun _ ↦ hi, fun _ ↦ t.isLt⟩
  have hb'_prop : ∀ t, (b' t).val < k ↔ ¬ j.val < k := fun t ↦ by
    dsimp [b']; split_ifs with hj
    · exact ⟨fun h ↦ by dsimp at h; omega, fun h ↦ absurd hj h⟩
    · exact ⟨fun _ ↦ hj, fun _ ↦ t.isLt⟩
  have ha'_ne : ∀ t, a' t ≠ i := fun t h ↦ by have hlt := ha'_prop t; rw [h] at hlt; tauto
  have hb'_ne : ∀ t, b' t ≠ j := fun t h ↦ by have hlt := hb'_prop t; rw [h] at hlt; tauto
  have h1 : ∀ t : Fin k, G.Adj (.inl i) (.inr (b' t)) := fun _ ↦ Or.inl ⟨rfl, rfl⟩
  have h2 : ∀ t : Fin k, G.Adj (.inr (b' t)) (.inl (a' t)) := fun _ ↦ Or.inr ⟨rfl, rfl⟩
  have h3 : ∀ t : Fin k, G.Adj (.inl (a' t)) (.inr j) := fun _ ↦ Or.inl ⟨rfl, rfl⟩
  let P : Fin k → G.Walk (.inl i) (.inr j) := fun t ↦ Walk.threeStep (h1 t) (h2 t) (h3 t)
  let S : Fin k → Set (Fin a ⊕ Fin b) := fun t ↦ {.inr (b' t), .inl (a' t)}
  refine exists_fin_witness_of_fintype (P := P) (S := S) (by simp)
    (fun t ↦ ⟨.inr (b' t), by simp [P], by simp [S]⟩)
    (fun t w hw ↦ by
      rcases hw with rfl | rfl
      · exact ⟨by simp, by simpa using hb'_ne t⟩
      · exact ⟨by simpa using ha'_ne t, by simp⟩)
    (fun t w hw ↦ by
      simp only [P, Walk.support_threeStep, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> simp [S])
    (fun t₁ t₂ hne ↦ by
      dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro w hw₁ hw₂
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hw₁ hw₂
      rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h
      · exact hne (hb'_inj (Sum.inr.inj h))
      · nomatch h
      · nomatch h
      · exact hne (ha'_inj (Sum.inl.inj h)))
    (fun t ↦ by
      rw [Walk.isPath_threeStep]
      exact ⟨by simpa using (ha'_ne t).symm, by simpa using hb'_ne t, by simp⟩)
    (fun t ↦ by
      rw [Walk.isRainbow_threeStep_get]
      by_cases hi : i.val < k <;> by_cases hj : j.val < k <;>
        have ha' := ha'_prop t <;> have hb' := hb'_prop t <;>
        simp_all only [bipartiteFourColoring_get, bipartiteFourColorSym2_inl_inr,
          bipartiteFourColorSym2_inr_inl, not_true_eq_false, iff_false, not_false_eq_true,
          iff_true, ↓reduceIte] <;> decide)

private def swapBipartiteIso (a b : ℕ) :
    completeBipartiteGraph (Fin b) (Fin a) ≃g completeBipartiteGraph (Fin a) (Fin b) where
  toEquiv := Equiv.sumComm (Fin b) (Fin a)
  map_rel_iff' {x y} := by cases x <;> cases y <;> simp

private def swapFourColor (c : Fin 4) : Fin 4 := if c = 1 then 2 else if c = 2 then 1 else c

private lemma swapFourColor_injective : Injective swapFourColor := by decide

private lemma bipartiteFourColoring_pullback_swap (a b k : ℕ) :
    (bipartiteFourColoring a b k).pullback (swapBipartiteIso a b).toHom =
      (bipartiteFourColoring b a k).compRight swapFourColor := by
  dsimp only [bipartiteFourColoring]
  rw [EdgeLabeling.ofSym2_pullback, EdgeLabeling.ofSym2_compRight]
  funext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    cases x with
    | inl j =>
      cases y with
      | inl _ => simp at he
      | inr i =>
        change bipartiteFourColorSym2 k s(Sum.inr j, Sum.inl i) =
          swapFourColor (bipartiteFourColorSym2 k s(Sum.inl j, Sum.inr i))
        rw [bipartiteFourColorSym2_inr_inl, bipartiteFourColorSym2_inl_inr]; split_ifs <;> rfl
    | inr i =>
      cases y with
      | inl j =>
        change bipartiteFourColorSym2 k s(Sum.inl i, Sum.inr j) =
          swapFourColor (bipartiteFourColorSym2 k s(Sum.inr i, Sum.inl j))
        rw [bipartiteFourColorSym2_inl_inr, bipartiteFourColorSym2_inr_inl]; split_ifs <;> rfl
      | inr _ => simp at he

/-- The `4`-coloring `bipartiteFourColoring a b k` is rainbow `k`-connected whenever `2 * k ≤ a`
and `2 * k ≤ b`. -/
theorem isRainbowKConnectedColoring_bipartiteFourColoring {a b k : ℕ}
    (ha : 2 * k ≤ a) (hb : 2 * k ≤ b) :
    (completeBipartiteGraph (Fin a) (Fin b)).IsRainbowKConnectedColoring k
      (bipartiteFourColoring a b k) := by
  intro u v huv
  cases u with
  | inl i₁ =>
    cases v with
    | inl i₂ => exact bipartite_inl_inl_witness ha hb huv
    | inr j => exact bipartite_inl_inr_witness ha hb i₁ j
  | inr j₁ =>
    cases v with
    | inl i =>
      exact exists_injective_isPath_isRainbow_internallyDisjoint_symm
        (bipartite_inl_inr_witness ha hb i j₁)
    | inr j₂ =>
      have huv' : (Sum.inl j₁ : Fin b ⊕ Fin a) ≠ .inl j₂ := fun h ↦
        huv (congrArg Sum.inr (Sum.inl.inj h))
      obtain ⟨P, hinj, hpath, hrb, hdisj⟩ := bipartite_inl_inl_witness hb ha huv'
      let e := swapBipartiteIso a b
      refine ⟨fun t ↦ (P t).map e.toHom,
        fun _ _ hst ↦ hinj (Walk.map_injective_of_injective e.injective _ _ hst),
        fun t ↦ (Walk.isPath_map_iff_of_injective e.injective).mpr (hpath t), fun t ↦ ?_,
        fun _ _ hst ↦ (hdisj hst).map_of_injective e.injective⟩
      have hrb' : (P t).IsRainbow ((bipartiteFourColoring a b k).pullback e.toHom) := by
        rw [bipartiteFourColoring_pullback_swap]
        exact (hrb t).compRight_of_injective swapFourColor_injective
      exact hrb'.map

/-- For `2 * k ≤ a` and `2 * k ≤ b`, the rainbow `k`-connection number of
`completeBipartiteGraph (Fin a) (Fin b)` is at most `4`. -/
theorem rainbowKConnectionNumber_completeBipartiteGraph_le_four {a b k : ℕ}
    (ha : 2 * k ≤ a) (hb : 2 * k ≤ b) :
    (completeBipartiteGraph (Fin a) (Fin b)).rainbowKConnectionNumber k ≤ 4 :=
  HasRainbowKConnectedColoring.rainbowKConnectionNumber_le
    ⟨bipartiteFourColoring a b k, isRainbowKConnectedColoring_bipartiteFourColoring ha hb⟩

/-- For `a : Fin 2 → ℕ` with `2 * k ≤ a i` for every `i : Fin 2`, the rainbow `k`-connection
number of `completeMultipartiteGraph (fun i ↦ Fin (a i))` is at most `4`. -/
theorem rainbowKConnectionNumber_completeMultipartiteGraph_fin_two_le_four {k : ℕ}
    {a : Fin 2 → ℕ} (ha : ∀ i, 2 * k ≤ a i) :
    (completeMultipartiteGraph (fun i : Fin 2 ↦ Fin (a i))).rainbowKConnectionNumber k ≤ 4 := by
  have hfun : (fun i : Fin 2 ↦ Fin (a i)) =
      (fun i : Fin 2 ↦ if i = 0 then Fin (a 0) else Fin (a 1)) := by
    funext i; fin_cases i <;> rfl
  rw [hfun,
    (completeMultipartiteGraphFinTwoIso (Fin (a 0)) (Fin (a 1))).rainbowKConnectionNumber_eq k]
  exact rainbowKConnectionNumber_completeBipartiteGraph_le_four (ha 0) (ha 1)

end BipartiteUpperBound

/-! ### Multipartite `3`-Coloring Construction (Construction 2.2) -/

section MultipartiteConstruction

private def multipartiteConstructionRaw (t u v : ℕ) : Fin 3 :=
  let h := t / 2
  if (u < h ∧ v < h) ∨ (h ≤ u ∧ u < 2 * h ∧ h ≤ v ∧ v < 2 * h) ∨
      (u < h ∧ v = 2 * h) ∨ (v < h ∧ u = 2 * h) then 0
  else if (u < h ∧ v = h + u) ∨ (v < h ∧ u = h + v) then 1
  else 2

private lemma multipartiteConstructionRaw_comm (t u v : ℕ) :
    multipartiteConstructionRaw t u v = multipartiteConstructionRaw t v u := by
  dsimp only [multipartiteConstructionRaw]; split_ifs <;> omega

/-- `Sym2`-level $3$-coloring of `completeMultipartiteGraph (fun i : Fin t ↦ Fin (a i))`. With
`h := t / 2`, parts `0..h-1` form $A_0, \dots, A_{h-1}$, parts `h..2*h-1` form
$B_0, \dots, B_{h-1}$, and part `2*h` (present when `t` is odd) forms $X$:
- color `0`: both endpoints in $A$, both in $B$, or one in $A$ and one in $X$;
- color `1`: one endpoint in $A_i$ and the other in $B_i$ (`j = h + i`);
- color `2`: otherwise ($A_i$ to $B_j$ with $i \ne j$, or $B$ to $X$). -/
def multipartiteConstructionSym2 {t : ℕ} (a : Fin t → ℕ) :
    Sym2 (Σ i : Fin t, Fin (a i)) → Fin 3 :=
  Sym2.lift ⟨fun u v ↦ multipartiteConstructionRaw t u.1.val v.1.val,
    fun u v ↦ multipartiteConstructionRaw_comm t u.1.val v.1.val⟩

/-- Definitional expansion of `multipartiteConstructionSym2` on `s(u, v)`. -/
theorem multipartiteConstructionSym2_def {t : ℕ} (a : Fin t → ℕ)
    (u v : Σ i : Fin t, Fin (a i)) :
    multipartiteConstructionSym2 a s(u, v) =
      let h := t / 2
      if (u.1.val < h ∧ v.1.val < h) ∨
          (h ≤ u.1.val ∧ u.1.val < 2 * h ∧ h ≤ v.1.val ∧ v.1.val < 2 * h) ∨
          (u.1.val < h ∧ v.1.val = 2 * h) ∨
          (v.1.val < h ∧ u.1.val = 2 * h) then 0
      else if (u.1.val < h ∧ v.1.val = h + u.1.val) ∨
          (v.1.val < h ∧ u.1.val = h + v.1.val) then 1
      else 2 := by rfl

/-- Symmetry of `multipartiteConstructionSym2`. -/
theorem multipartiteConstructionSym2_symm {t : ℕ} (a : Fin t → ℕ)
    (u v : Σ i : Fin t, Fin (a i)) :
    multipartiteConstructionSym2 a s(v, u) = multipartiteConstructionSym2 a s(u, v) := by
  rw [Sym2.eq_swap]

/-- `multipartiteConstructionSym2` assigns `0` when both vertices lie in $A$. -/
@[simp]
theorem multipartiteConstructionSym2_AA {t : ℕ} (a : Fin t → ℕ) {u v : Σ i : Fin t, Fin (a i)}
    (hu : u.1.val < t / 2) (hv : v.1.val < t / 2) :
    multipartiteConstructionSym2 a s(u, v) = 0 := by
  rw [multipartiteConstructionSym2_def]; simp [hu, hv]

/-- `multipartiteConstructionSym2` assigns `0` when both vertices lie in $B$. -/
@[simp]
theorem multipartiteConstructionSym2_BB {t : ℕ} (a : Fin t → ℕ) {u v : Σ i : Fin t, Fin (a i)}
    (hu1 : t / 2 ≤ u.1.val) (hu2 : u.1.val < 2 * (t / 2))
    (hv1 : t / 2 ≤ v.1.val) (hv2 : v.1.val < 2 * (t / 2)) :
    multipartiteConstructionSym2 a s(u, v) = 0 := by
  rw [multipartiteConstructionSym2_def]; simp [hu1, hu2, hv1, hv2]

/-- `multipartiteConstructionSym2` assigns `0` when the first vertex is in $A$ and the second
is in $X$. -/
@[simp]
theorem multipartiteConstructionSym2_AX {t : ℕ} (a : Fin t → ℕ) {u v : Σ i : Fin t, Fin (a i)}
    (hu : u.1.val < t / 2) (hv : v.1.val = 2 * (t / 2)) :
    multipartiteConstructionSym2 a s(u, v) = 0 := by
  rw [multipartiteConstructionSym2_def]; simp [hu, hv]

/-- `multipartiteConstructionSym2` assigns `0` when the first vertex is in $X$ and the second
is in $A$. -/
@[simp]
theorem multipartiteConstructionSym2_XA {t : ℕ} (a : Fin t → ℕ) {u v : Σ i : Fin t, Fin (a i)}
    (hu : u.1.val = 2 * (t / 2)) (hv : v.1.val < t / 2) :
    multipartiteConstructionSym2 a s(u, v) = 0 := by
  rw [multipartiteConstructionSym2_symm, multipartiteConstructionSym2_AX a hv hu]

/-- `multipartiteConstructionSym2` assigns `1` when the first vertex is in $A_i$ and the second
is in the matching part $B_i$ (`v.1.val = t / 2 + u.1.val`). -/
@[simp]
theorem multipartiteConstructionSym2_AB_eq {t : ℕ} (a : Fin t → ℕ)
    {u v : Σ i : Fin t, Fin (a i)} (hu : u.1.val < t / 2) (hv : v.1.val = t / 2 + u.1.val) :
    multipartiteConstructionSym2 a s(u, v) = 1 := by
  rw [multipartiteConstructionSym2_def]; dsimp only; split_ifs <;> omega

/-- `multipartiteConstructionSym2` assigns `1` when the first vertex is in $B_i$ and the second
is in the matching part $A_i$ (`u.1.val = t / 2 + v.1.val`). -/
@[simp]
theorem multipartiteConstructionSym2_BA_eq {t : ℕ} (a : Fin t → ℕ)
    {u v : Σ i : Fin t, Fin (a i)} (hv : v.1.val < t / 2) (hu : u.1.val = t / 2 + v.1.val) :
    multipartiteConstructionSym2 a s(u, v) = 1 := by
  rw [multipartiteConstructionSym2_symm, multipartiteConstructionSym2_AB_eq a hv hu]

/-- `multipartiteConstructionSym2` assigns `2` when the first vertex is in $A_i$ and the second
is in $B_j$ with $j \ne i$. -/
@[simp]
theorem multipartiteConstructionSym2_AB_ne {t : ℕ} (a : Fin t → ℕ)
    {u v : Σ i : Fin t, Fin (a i)} (hu : u.1.val < t / 2)
    (hv1 : t / 2 ≤ v.1.val) (hv2 : v.1.val < 2 * (t / 2)) (hne : v.1.val ≠ t / 2 + u.1.val) :
    multipartiteConstructionSym2 a s(u, v) = 2 := by
  rw [multipartiteConstructionSym2_def]; dsimp only; split_ifs <;> omega

/-- `multipartiteConstructionSym2` assigns `2` when the first vertex is in $B_j$ and the second
is in $A_i$ with $j \ne i$. -/
@[simp]
theorem multipartiteConstructionSym2_BA_ne {t : ℕ} (a : Fin t → ℕ)
    {u v : Σ i : Fin t, Fin (a i)} (hv : v.1.val < t / 2)
    (hu1 : t / 2 ≤ u.1.val) (hu2 : u.1.val < 2 * (t / 2)) (hne : u.1.val ≠ t / 2 + v.1.val) :
    multipartiteConstructionSym2 a s(u, v) = 2 := by
  rw [multipartiteConstructionSym2_symm, multipartiteConstructionSym2_AB_ne a hv hu1 hu2 hne]

/-- `multipartiteConstructionSym2` assigns `2` when the first vertex has part index `≥ t / 2` and
the second is in $X$ (`2 * (t / 2)`). -/
@[simp]
theorem multipartiteConstructionSym2_BX {t : ℕ} (a : Fin t → ℕ)
    {u v : Σ i : Fin t, Fin (a i)} (hu : t / 2 ≤ u.1.val) (hv : v.1.val = 2 * (t / 2)) :
    multipartiteConstructionSym2 a s(u, v) = 2 := by
  rw [multipartiteConstructionSym2_def]; dsimp only; split_ifs <;> omega

/-- `multipartiteConstructionSym2` assigns `2` when the first vertex is in $X$ (`2 * (t / 2)`) and
the second has part index `≥ t / 2`. -/
@[simp]
theorem multipartiteConstructionSym2_XB {t : ℕ} (a : Fin t → ℕ)
    {u v : Σ i : Fin t, Fin (a i)} (hu : u.1.val = 2 * (t / 2)) (hv : t / 2 ≤ v.1.val) :
    multipartiteConstructionSym2 a s(u, v) = 2 := by
  rw [multipartiteConstructionSym2_symm, multipartiteConstructionSym2_BX a hv hu]

/-- Even-`t` specialization of `multipartiteConstructionSym2_BB` without `2 * (t / 2)` bounds. -/
theorem multipartiteConstructionSym2_BB_of_even {t : ℕ} (ht : Even t) (a : Fin t → ℕ)
    {u v : Σ i : Fin t, Fin (a i)} (hu : t / 2 ≤ u.1.val) (hv : t / 2 ≤ v.1.val) :
    multipartiteConstructionSym2 a s(u, v) = 0 := by
  obtain ⟨m, rfl⟩ := ht
  exact multipartiteConstructionSym2_BB a hu (by omega) hv (by omega)

/-- Even-`t` specialization of `multipartiteConstructionSym2_AB_ne` without `2 * (t / 2)`
bounds. -/
theorem multipartiteConstructionSym2_AB_ne_of_even {t : ℕ} (ht : Even t) (a : Fin t → ℕ)
    {u v : Σ i : Fin t, Fin (a i)} (hu : u.1.val < t / 2) (hv : t / 2 ≤ v.1.val)
    (hne : v.1.val ≠ t / 2 + u.1.val) :
    multipartiteConstructionSym2 a s(u, v) = 2 := by
  obtain ⟨m, rfl⟩ := ht
  exact multipartiteConstructionSym2_AB_ne a hu hv (by omega) hne

/-- Even-`t` specialization of `multipartiteConstructionSym2_BA_ne` without `2 * (t / 2)`
bounds. -/
theorem multipartiteConstructionSym2_BA_ne_of_even {t : ℕ} (ht : Even t) (a : Fin t → ℕ)
    {u v : Σ i : Fin t, Fin (a i)} (hv : v.1.val < t / 2) (hu : t / 2 ≤ u.1.val)
    (hne : u.1.val ≠ t / 2 + v.1.val) :
    multipartiteConstructionSym2 a s(u, v) = 2 := by
  rw [multipartiteConstructionSym2_symm, multipartiteConstructionSym2_AB_ne_of_even ht a hv hu hne]

/-- Explicit $3$-edge-coloring of `completeMultipartiteGraph (fun i : Fin t ↦ Fin (a i))` induced
by `multipartiteConstructionSym2 a`. -/
def multipartiteConstructionColoring {t : ℕ} (a : Fin t → ℕ) :
    (completeMultipartiteGraph (fun i : Fin t ↦ Fin (a i))).EdgeLabeling (Fin 3) :=
  EdgeLabeling.ofSym2 _ (multipartiteConstructionSym2 a)

/-- Definitional expansion of `multipartiteConstructionColoring`. -/
theorem multipartiteConstructionColoring_def {t : ℕ} (a : Fin t → ℕ) :
    multipartiteConstructionColoring a =
      EdgeLabeling.ofSym2 _ (multipartiteConstructionSym2 a) := by rfl

/-- Evaluation of `multipartiteConstructionColoring` on an edge subtype element. -/
@[simp]
theorem multipartiteConstructionColoring_apply {t : ℕ} (a : Fin t → ℕ)
    (e : (completeMultipartiteGraph (fun i : Fin t ↦ Fin (a i))).edgeSet) :
    multipartiteConstructionColoring a e = multipartiteConstructionSym2 a e.1 := by rfl

/-- Evaluation of `(multipartiteConstructionColoring a).get` via `multipartiteConstructionSym2`. -/
@[simp]
theorem multipartiteConstructionColoring_get {t : ℕ} (a : Fin t → ℕ)
    {u v : Σ i : Fin t, Fin (a i)}
    (hadj : (completeMultipartiteGraph (fun i : Fin t ↦ Fin (a i))).Adj u v) :
    (multipartiteConstructionColoring a).get u v hadj =
      multipartiteConstructionSym2 a s(u, v) := by rfl

/-- Involution on `Fin t` swapping parts $A_i$ (`i < t / 2`) with $B_i$ (`i + t / 2`) when
`t` is even. -/
def swapABEquiv {t : ℕ} (ht : Even t) : Fin t ≃ Fin t where
  toFun i := ⟨if i.val < t / 2 then i.val + t / 2 else i.val - t / 2, by
    obtain ⟨m, rfl⟩ := ht; have := i.isLt; split_ifs <;> omega⟩
  invFun i := ⟨if i.val < t / 2 then i.val + t / 2 else i.val - t / 2, by
    obtain ⟨m, rfl⟩ := ht; have := i.isLt; split_ifs <;> omega⟩
  left_inv i := by obtain ⟨m, rfl⟩ := ht; ext; dsimp only; split_ifs <;> omega
  right_inv i := by obtain ⟨m, rfl⟩ := ht; ext; dsimp only; split_ifs <;> omega

/-- Value of `swapABEquiv ht i` for `i.val < t / 2`. -/
@[simp]
theorem swapABEquiv_val_of_lt {t : ℕ} (ht : Even t) {i : Fin t} (hi : i.val < t / 2) :
    (swapABEquiv ht i).val = i.val + t / 2 := by
  change (if i.val < t / 2 then i.val + t / 2 else i.val - t / 2) = i.val + t / 2; simp [hi]

/-- Value of `swapABEquiv ht i` for `t / 2 ≤ i.val`. -/
@[simp]
theorem swapABEquiv_val_of_le {t : ℕ} (ht : Even t) {i : Fin t} (hi : t / 2 ≤ i.val) :
    (swapABEquiv ht i).val = i.val - t / 2 := by
  change (if i.val < t / 2 then i.val + t / 2 else i.val - t / 2) = i.val - t / 2
  simp [not_lt.mpr hi]

/-- `swapABEquiv` is self-inverse. -/
@[simp]
theorem swapABEquiv_symm {t : ℕ} (ht : Even t) : (swapABEquiv ht).symm = swapABEquiv ht := by rfl

/-- When `t` is even, swapping $A_i \leftrightarrow B_i$ preserves `multipartiteConstructionSym2`
on the nose. -/
theorem multipartiteConstructionSym2_even_swapAB {t : ℕ} (ht : Even t) (a : Fin t → ℕ)
    (u v : Σ i : Fin t, Fin (a (swapABEquiv ht i))) :
    multipartiteConstructionSym2 a
        s(⟨swapABEquiv ht u.1, u.2⟩, ⟨swapABEquiv ht v.1, v.2⟩) =
      multipartiteConstructionSym2 (a ∘ swapABEquiv ht) s(u, v) := by
  have heven := ht
  obtain ⟨m, rfl⟩ := ht
  rw [multipartiteConstructionSym2_def, multipartiteConstructionSym2_def]; dsimp only
  have hu_lt := u.1.isLt; have hv_lt := v.1.isLt
  by_cases hu : u.1.val < (m + m) / 2 <;> by_cases hv : v.1.val < (m + m) / 2
  · simp only [swapABEquiv_val_of_lt heven hu, swapABEquiv_val_of_lt heven hv]; split_ifs <;> omega
  · simp only [swapABEquiv_val_of_lt heven hu, swapABEquiv_val_of_le heven (not_lt.mp hv)]
    split_ifs <;> omega
  · simp only [swapABEquiv_val_of_le heven (not_lt.mp hu), swapABEquiv_val_of_lt heven hv]
    split_ifs <;> omega
  · simp only [swapABEquiv_val_of_le heven (not_lt.mp hu),
      swapABEquiv_val_of_le heven (not_lt.mp hv)]
    split_ifs <;> omega

/-- Pullback form of `multipartiteConstructionSym2_even_swapAB` along
`completeMultipartiteGraphPermIso`. -/
theorem multipartiteConstructionColoring_pullback_even_swapAB {t : ℕ} (ht : Even t)
    (a : Fin t → ℕ) :
    (multipartiteConstructionColoring a).pullback
        (completeMultipartiteGraphPermIso (fun i ↦ Fin (a i)) (swapABEquiv ht)).toHom =
      multipartiteConstructionColoring (a ∘ swapABEquiv ht) := by
  rw [multipartiteConstructionColoring_def, multipartiteConstructionColoring_def,
    EdgeLabeling.ofSym2_pullback]
  funext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    change multipartiteConstructionSym2 a
        s(completeMultipartiteGraphPermIso (fun i ↦ Fin (a i)) (swapABEquiv ht) u,
          completeMultipartiteGraphPermIso (fun i ↦ Fin (a i)) (swapABEquiv ht) v) =
      multipartiteConstructionSym2 (a ∘ swapABEquiv ht) s(u, v)
    rw [completeMultipartiteGraphPermIso_apply, completeMultipartiteGraphPermIso_apply]
    exact multipartiteConstructionSym2_even_swapAB ht a u v

/-- Odd-parity restriction identity: when `t` is odd, restricting `multipartiteConstructionSym2 a`
to $V(K) \setminus X$ (parts `0..t-2`) equals
`multipartiteConstructionSym2 (a ∘ Fin.castLE (Nat.sub_le t 1))`. -/
theorem multipartiteConstructionSym2_odd_restrict {t : ℕ} (ht : Odd t) (a : Fin t → ℕ)
    (u v : Σ i : Fin (t - 1), Fin (a (Fin.castLE (Nat.sub_le t 1) i))) :
    multipartiteConstructionSym2 a
        s(⟨Fin.castLE (Nat.sub_le t 1) u.1, u.2⟩,
          ⟨Fin.castLE (Nat.sub_le t 1) v.1, v.2⟩) =
      multipartiteConstructionSym2 (a ∘ Fin.castLE (Nat.sub_le t 1)) s(u, v) := by
  obtain ⟨m, rfl⟩ := ht
  have hhalf : (2 * m + 1 - 1) / 2 = (2 * m + 1) / 2 := by omega
  rw [multipartiteConstructionSym2_def, multipartiteConstructionSym2_def]
  dsimp only
  simp only [Fin.val_castLE, hhalf]

end MultipartiteConstruction

end Papers.arxiv_2210_12291
