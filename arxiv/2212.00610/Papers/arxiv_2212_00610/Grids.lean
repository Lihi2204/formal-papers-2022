module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Hudson LaFayette, "The
   $t$-Tone Chromatic Number of Classes of Sparse Graphs", arXiv:2212.00610v1,
   https://arxiv.org/abs/2212.00610. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00610.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# $3$-Tone, $4$-Tone, and $5$-Tone Colorings of Rectangular Grid Graphs

Formalization of the rectangular grid graph $t$-tone chromatic number results from
Cranston–LaFayette (`arXiv:2212.00610v1`), proved under standard Lean axioms:

1. **Grid subgraph monotonicity**: injective graph homomorphisms between rectangular grids
   `pathGraph m₁ □ pathGraph n₁` and `pathGraph m₂ □ pathGraph n₂` when `m₁ ≤ m₂` and `n₁ ≤ n₂`,
   giving monotonicity of `tToneChromaticNumber` in both dimensions.
2. **Double-counting lower bounds**: direct counting lower bounds
   `4 * t - 2 ≤ (pathGraph 2 □ pathGraph 2).tToneChromaticNumber t` and
   `6 * t - 10 ≤ (pathGraph 2 □ pathGraph 3).tToneChromaticNumber t`.
3. **Exact $3$-tone and $4$-tone chromatic numbers**: explicit modular $3$-tone $10$-colorings and
   $4$-tone $14$-colorings of `pathGraph m □ pathGraph n`, establishing
   `(pathGraph m □ pathGraph n).tToneChromaticNumber 3 = 10` and
   `(pathGraph m □ pathGraph n).tToneChromaticNumber 4 = 14` for `2 ≤ m ≤ n`.
4. **$5$-tone chromatic number bounds**: explicit modular $5$-tone $22$-colorings together with
   the `pathGraph 2 □ pathGraph 3` lower bound, establishing
   `20 ≤ (pathGraph m □ pathGraph n).tToneChromaticNumber 5 ≤ 22` for `2 ≤ m < n`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2212_00610

open SimpleGraph Combinatorics.Grid

/-! ### 1. Grid Subgraph Embedding and Monotonicity -/

/-- The canonical coordinate-inclusion graph homomorphism from `pathGraph m₁ □ pathGraph n₁` into
`pathGraph m₂ □ pathGraph n₂` for `m₁ ≤ m₂` and `n₁ ≤ n₂`. -/
def gridSubEmbedding {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    (pathGraph m₁ □ pathGraph n₁) →g (pathGraph m₂ □ pathGraph n₂) where
  toFun p := (Fin.castLE hm p.1, Fin.castLE hn p.2)
  map_rel' {u v} h := by
    rw [boxProd_adj] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨?_, congrArg (Fin.castLE hn) h2⟩
      rw [pathGraph_adj] at h1 ⊢
      simpa using h1
    · right
      refine ⟨?_, congrArg (Fin.castLE hm) h2⟩
      rw [pathGraph_adj] at h1 ⊢
      simpa using h1

/-- Evaluation of `gridSubEmbedding` on a vertex of `pathGraph m₁ □ pathGraph n₁`. -/
@[simp]
theorem gridSubEmbedding_apply {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂)
    (p : Fin m₁ × Fin n₁) :
    gridSubEmbedding hm hn p = (Fin.castLE hm p.1, Fin.castLE hn p.2) := by
  rfl

/-- `gridSubEmbedding` is injective on vertices. -/
theorem gridSubEmbedding_injective {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    Function.Injective (gridSubEmbedding hm hn) := by
  intro u v huv
  simp only [gridSubEmbedding_apply, Prod.mk.injEq] at huv
  exact Prod.ext (Fin.castLE_injective hm huv.1) (Fin.castLE_injective hn huv.2)

/-- The $t$-tone chromatic number of a rectangular grid is monotone in both side lengths. -/
theorem tToneChromaticNumber_grid_mono {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) (t : ℕ) :
    (pathGraph m₁ □ pathGraph n₁).tToneChromaticNumber t ≤
      (pathGraph m₂ □ pathGraph n₂).tToneChromaticNumber t :=
  tToneChromaticNumber_le_of_hom_injective (gridSubEmbedding hm hn)
    (gridSubEmbedding_injective hm hn) t

/-- The $t$-tone chromatic number of `pathGraph m □ pathGraph n` is symmetric in `m` and `n`. -/
theorem tToneChromaticNumber_grid_comm (m n t : ℕ) :
    (pathGraph m □ pathGraph n).tToneChromaticNumber t =
      (pathGraph n □ pathGraph m).tToneChromaticNumber t := by
  rw [← rectGridGraph_eq_boxProd, ← rectGridGraph_eq_boxProd]
  exact (rectGridSwapIso m n).tToneChromaticNumber_eq t

/-! ### 2. Double-Counting Lower Bounds for Small Grids -/

private lemma two_mul_le_two_add_mul_pred (a : ℕ) : 2 * a ≤ 2 + a * (a - 1) := by
  rcases a with _ | _ | a
  · omega
  · omega
  · have : (a + 2) * (a + 2 - 1) = (a + 2) * (a + 1) := rfl
    nlinarith

private lemma sum_color_mult {V : Type*} [Fintype V] {t k : ℕ}
    {f : V → Finset (Fin k)} (hcard : ∀ v, (f v).card = t) :
    ∑ c : Fin k, (Finset.univ.filter fun v : V ↦ c ∈ f v).card = Fintype.card V * t := by
  have h1 : ∀ c : Fin k,
      (Finset.univ.filter fun v : V ↦ c ∈ f v).card =
        ∑ v : V, if c ∈ f v then 1 else 0 := fun c ↦ by
    rw [Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc
    ∑ v : V, ∑ c : Fin k, (if c ∈ f v then 1 else 0)
        = ∑ v : V, (f v).card := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← Finset.card_filter]
          congr 1
          ext c
          simp
    _ = ∑ _v : V, t := Finset.sum_congr rfl fun v _ ↦ hcard v
    _ = Fintype.card V * t := by simp

private lemma sum_color_mult_pairs {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (f : V → Finset (Fin k)) :
    ∑ c : Fin k,
        (Finset.univ.filter fun v : V ↦ c ∈ f v).card *
          ((Finset.univ.filter fun v : V ↦ c ∈ f v).card - 1) =
      ∑ u : V, ∑ v : V, if u ≠ v then (f u ∩ f v).card else 0 := by
  have hstep : ∀ c : Fin k,
      (Finset.univ.filter fun v : V ↦ c ∈ f v).card *
          ((Finset.univ.filter fun v : V ↦ c ∈ f v).card - 1) =
        ∑ u : V, ∑ v : V, if u ≠ v ∧ c ∈ f u ∩ f v then 1 else 0 := by
    intro c
    set S := Finset.univ.filter fun v : V ↦ c ∈ f v
    have hinner : ∀ u : V,
        (∑ v : V, if u ≠ v ∧ c ∈ f u ∩ f v then 1 else 0) =
          if u ∈ S then S.card - 1 else 0 := by
      intro u
      by_cases hu : u ∈ S
      · have hcu : c ∈ f u := (Finset.mem_filter.mp hu).2
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h), ← Finset.card_filter]
        have hfilt : (Finset.univ.filter fun v : V ↦ u ≠ v ∧ c ∈ f u ∩ f v) = S.erase u := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
            Finset.mem_erase, S]
          constructor
          · rintro ⟨huv, _, hcv⟩
            exact ⟨huv.symm, hcv⟩
          · rintro ⟨hvu, hcv⟩
            exact ⟨hvu.symm, hcu, hcv⟩
        rw [hfilt, Finset.card_erase_of_mem hu]
      · have hcu : c ∉ f u := by simpa [S] using hu
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        have hnot : ¬ (u ≠ v ∧ c ∈ f u ∩ f v) := fun h ↦ hcu (Finset.mem_inter.mp h.2).1
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    simp_rw [hinner]
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, smul_eq_mul]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : u ≠ v
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd huv h)]
    have hsimp : (∑ c : Fin k, if u ≠ v ∧ c ∈ f u ∩ f v then 1 else 0) =
        ∑ c : Fin k, if c ∈ f u ∩ f v then 1 else 0 :=
      Finset.sum_congr rfl fun c _ ↦ by simp [huv]
    rw [hsimp, ← Finset.card_filter]
    congr 1
    ext c
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv)]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 huv

private lemma two_mul_card_mul_le_of_grid_coloring {m n t k : ℕ}
    {f : (Fin m × Fin n) → Finset (Fin k)}
    (hf : (pathGraph m □ pathGraph n).IsTToneColoring t f) :
    2 * (m * n * t) ≤
      2 * k + ∑ u : Fin m × Fin n, ∑ v : Fin m × Fin n, (rectGridDist u v - 1) := by
  have hbound :
      ∑ c : Fin k, 2 * (Finset.univ.filter fun v : Fin m × Fin n ↦ c ∈ f v).card ≤
        ∑ c : Fin k,
          (2 + (Finset.univ.filter fun v : Fin m × Fin n ↦ c ∈ f v).card *
            ((Finset.univ.filter fun v : Fin m × Fin n ↦ c ∈ f v).card - 1)) :=
    Finset.sum_le_sum fun c _ ↦ two_mul_le_two_add_mul_pred _
  rw [← Finset.mul_sum, sum_color_mult hf.1, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_comm k 2, sum_color_mult_pairs f] at hbound
  refine hbound.trans (Nat.add_le_add_left ?_ _)
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  by_cases huv : u ≠ v
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd huv h)]
    have hlt := hf.2 huv
    rw [boxProd_pathGraph_edist] at hlt
    have hlt' : (f u ∩ f v).card < rectGridDist u v := Nat.cast_lt.mp hlt
    omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv)]
    exact Nat.zero_le _

/-- Double-counting lower bound for the $2 \times 2$ grid (isomorphic to $C_4$):
`4 * t - 2 ≤ τ_t(P_2 □ P_2)` for all `t`. -/
theorem four_mul_sub_two_le_tToneChromaticNumber_grid_2_2 (t : ℕ) :
    4 * t - 2 ≤ (pathGraph 2 □ pathGraph 2).tToneChromaticNumber t := by
  obtain ⟨f, hf⟩ := (pathGraph 2 □ pathGraph 2).tToneChromaticNumber_spec t
  have h := two_mul_card_mul_le_of_grid_coloring hf
  have hsum :
      (∑ u : Fin 2 × Fin 2, ∑ v : Fin 2 × Fin 2, (rectGridDist u v - 1)) = 4 := by
    simp only [rectGridDist_def]
    decide
  rw [hsum] at h
  omega

/-- Double-counting lower bound for the $2 \times 3$ grid:
`6 * t - 10 ≤ τ_t(P_2 □ P_3)` for all `t`. -/
theorem six_mul_sub_ten_le_tToneChromaticNumber_grid_2_3 (t : ℕ) :
    6 * t - 10 ≤ (pathGraph 2 □ pathGraph 3).tToneChromaticNumber t := by
  obtain ⟨f, hf⟩ := (pathGraph 2 □ pathGraph 3).tToneChromaticNumber_spec t
  have h := two_mul_card_mul_le_of_grid_coloring hf
  have hsum :
      (∑ u : Fin 2 × Fin 3, ∑ v : Fin 2 × Fin 3, (rectGridDist u v - 1)) = 20 := by
    simp only [rectGridDist_def]
    decide
  rw [hsum] at h
  omega

/-! ### 3. Modular Color Coordinate Functions and Overlap Helpers -/

private lemma isTToneColorable_of_nat_coloring {V : Type*} {G : SimpleGraph V} {t k : ℕ}
    {f : V → Finset ℕ} (hf : G.IsTToneColoring t f) (hbound : ∀ v, ∀ c ∈ f v, c < k) :
    G.IsTToneColorable t k := by
  let g : V → Finset (Fin k) := fun v ↦ Finset.univ.filter fun c : Fin k ↦ c.val ∈ f v
  have hmap : ∀ v, (g v).map Fin.valEmbedding = f v := fun v ↦ by
    ext x
    simp only [g, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact hc
    · intro hx; exact ⟨⟨x, hbound v x hx⟩, hx, rfl⟩
  refine ⟨g, fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [← Finset.card_map Fin.valEmbedding, hmap v, hf.1 v]
  · rw [← Finset.card_map Fin.valEmbedding, Finset.map_inter, hmap u, hmap v]
    exact hf.2 huv

private lemma card_inter_insert_of_disjoint {α : Type*} [DecidableEq α]
    {a b : α} {s t : Finset α}
    (has : a ∉ s) (hat : a ∉ t) (hbs : b ∉ s) (hbt : b ∉ t) :
    (insert a s ∩ insert b t).card = (if a = b then 1 else 0) + (s ∩ t).card := by
  by_cases hab : a = b
  · subst hab
    have heq : insert a s ∩ insert a t = insert a (s ∩ t) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      tauto
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), heq, Finset.card_insert_of_notMem]
    · omega
    · intro h
      exact has (Finset.mem_inter.mp h).1
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab), zero_add]
    congr 1
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hxs, rfl | hxt⟩
      · exact absurd rfl hab
      · exact absurd hxt hat
      · exact absurd hxs hbs
      · exact ⟨hxs, hxt⟩
    · rintro ⟨hxs, hxt⟩
      exact ⟨Or.inr hxs, Or.inr hxt⟩

private lemma card_inter_singleton {α : Type*} [DecidableEq α] (a b : α) :
    ({a} ∩ {b} : Finset α).card = if a = b then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · have heq : ({a} ∩ {b} : Finset α) = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, rfl⟩
      exact h rfl
    simp [heq]

private def col1 (i j : ℤ) : ℕ := ((i - j) % 3).toNat
private def col2 (i j : ℤ) : ℕ := ((i + j) % 3).toNat + 3
private def col3 (i j : ℤ) : ℕ := ((2 * i + j) % 4).toNat + 6
private def col4 (i j : ℤ) : ℕ := ((i + 2 * j) % 4).toNat + 10
private def col5 (i j : ℤ) : ℕ := ((i + 3 * j) % 8).toNat + 14

private lemma col1_lt (i j : ℤ) : col1 i j < 3 := by dsimp [col1]; omega
private lemma col2_bounds (i j : ℤ) : 3 ≤ col2 i j ∧ col2 i j < 6 := by dsimp [col2]; omega
private lemma col3_bounds (i j : ℤ) : 6 ≤ col3 i j ∧ col3 i j < 10 := by dsimp [col3]; omega
private lemma col4_bounds (i j : ℤ) : 10 ≤ col4 i j ∧ col4 i j < 14 := by dsimp [col4]; omega
private lemma col5_bounds (i j : ℤ) : 14 ≤ col5 i j ∧ col5 i j < 22 := by dsimp [col5]; omega

private lemma col1_ne_col2 (i₁ j₁ i₂ j₂ : ℤ) : col1 i₁ j₁ ≠ col2 i₂ j₂ := by
  have := col1_lt i₁ j₁; have := col2_bounds i₂ j₂; omega

private lemma col1_ne_col3 (i₁ j₁ i₂ j₂ : ℤ) : col1 i₁ j₁ ≠ col3 i₂ j₂ := by
  have := col1_lt i₁ j₁; have := col3_bounds i₂ j₂; omega

private lemma col1_ne_col4 (i₁ j₁ i₂ j₂ : ℤ) : col1 i₁ j₁ ≠ col4 i₂ j₂ := by
  have := col1_lt i₁ j₁; have := col4_bounds i₂ j₂; omega

private lemma col1_ne_col5 (i₁ j₁ i₂ j₂ : ℤ) : col1 i₁ j₁ ≠ col5 i₂ j₂ := by
  have := col1_lt i₁ j₁; have := col5_bounds i₂ j₂; omega

private lemma col2_ne_col3 (i₁ j₁ i₂ j₂ : ℤ) : col2 i₁ j₁ ≠ col3 i₂ j₂ := by
  have := col2_bounds i₁ j₁; have := col3_bounds i₂ j₂; omega

private lemma col2_ne_col4 (i₁ j₁ i₂ j₂ : ℤ) : col2 i₁ j₁ ≠ col4 i₂ j₂ := by
  have := col2_bounds i₁ j₁; have := col4_bounds i₂ j₂; omega

private lemma col2_ne_col5 (i₁ j₁ i₂ j₂ : ℤ) : col2 i₁ j₁ ≠ col5 i₂ j₂ := by
  have := col2_bounds i₁ j₁; have := col5_bounds i₂ j₂; omega

private lemma col3_ne_col4 (i₁ j₁ i₂ j₂ : ℤ) : col3 i₁ j₁ ≠ col4 i₂ j₂ := by
  have := col3_bounds i₁ j₁; have := col4_bounds i₂ j₂; omega

private lemma col3_ne_col5 (i₁ j₁ i₂ j₂ : ℤ) : col3 i₁ j₁ ≠ col5 i₂ j₂ := by
  have := col3_bounds i₁ j₁; have := col5_bounds i₂ j₂; omega

private lemma col4_ne_col5 (i₁ j₁ i₂ j₂ : ℤ) : col4 i₁ j₁ ≠ col5 i₂ j₂ := by
  have := col4_bounds i₁ j₁; have := col5_bounds i₂ j₂; omega

private lemma col1_eq_iff_diff (i₁ j₁ i₂ j₂ : ℤ) :
    col1 i₁ j₁ = col1 i₂ j₂ ↔ ((i₁ - i₂) - (j₁ - j₂)) % 3 = 0 := by
  have h1 : col1 i₁ j₁ = col1 i₂ j₂ ↔ (i₁ - j₁) % 3 = (i₂ - j₂) % 3 := by dsimp [col1]; omega
  rw [h1, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  ring_nf

private lemma col2_eq_iff_diff (i₁ j₁ i₂ j₂ : ℤ) :
    col2 i₁ j₁ = col2 i₂ j₂ ↔ ((i₁ - i₂) + (j₁ - j₂)) % 3 = 0 := by
  have h1 : col2 i₁ j₁ = col2 i₂ j₂ ↔ (i₁ + j₁) % 3 = (i₂ + j₂) % 3 := by dsimp [col2]; omega
  rw [h1, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  ring_nf

private lemma col3_eq_iff_diff (i₁ j₁ i₂ j₂ : ℤ) :
    col3 i₁ j₁ = col3 i₂ j₂ ↔ (2 * (i₁ - i₂) + (j₁ - j₂)) % 4 = 0 := by
  have h1 : col3 i₁ j₁ = col3 i₂ j₂ ↔ (2 * i₁ + j₁) % 4 = (2 * i₂ + j₂) % 4 := by
    dsimp [col3]; omega
  rw [h1, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  ring_nf

private lemma col4_eq_iff_diff (i₁ j₁ i₂ j₂ : ℤ) :
    col4 i₁ j₁ = col4 i₂ j₂ ↔ ((i₁ - i₂) + 2 * (j₁ - j₂)) % 4 = 0 := by
  have h1 : col4 i₁ j₁ = col4 i₂ j₂ ↔ (i₁ + 2 * j₁) % 4 = (i₂ + 2 * j₂) % 4 := by
    dsimp [col4]; omega
  rw [h1, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  ring_nf

private lemma col5_eq_iff_diff (i₁ j₁ i₂ j₂ : ℤ) :
    col5 i₁ j₁ = col5 i₂ j₂ ↔ ((i₁ - i₂) + 3 * (j₁ - j₂)) % 8 = 0 := by
  have h1 : col5 i₁ j₁ = col5 i₂ j₂ ↔ (i₁ + 3 * j₁) % 8 = (i₂ + 3 * j₂) % 8 := by
    dsimp [col5]; omega
  rw [h1, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  ring_nf

private def diffOverlap3 (dx dy : ℤ) : ℕ :=
  (if (dx - dy) % 3 = 0 then 1 else 0) +
  (if (dx + dy) % 3 = 0 then 1 else 0) +
  (if (2 * dx + dy) % 4 = 0 then 1 else 0)

private def diffOverlap4 (dx dy : ℤ) : ℕ :=
  diffOverlap3 dx dy + (if (dx + 2 * dy) % 4 = 0 then 1 else 0)

private def diffOverlap5 (dx dy : ℤ) : ℕ :=
  diffOverlap4 dx dy + (if (dx + 3 * dy) % 8 = 0 then 1 else 0)

private lemma diffOverlap3_small :
    ∀ a b : Fin 7,
      let dx : ℤ := (a.val : ℤ) - 3
      let dy : ℤ := (b.val : ℤ) - 3
      (dx ≠ 0 ∨ dy ≠ 0) → diffOverlap3 dx dy < dx.natAbs + dy.natAbs := by
  decide

private lemma diffOverlap4_small :
    ∀ a b : Fin 9,
      let dx : ℤ := (a.val : ℤ) - 4
      let dy : ℤ := (b.val : ℤ) - 4
      (dx ≠ 0 ∨ dy ≠ 0) → diffOverlap4 dx dy < dx.natAbs + dy.natAbs := by
  decide

private lemma diffOverlap5_small :
    ∀ a b : Fin 11,
      let dx : ℤ := (a.val : ℤ) - 5
      let dy : ℤ := (b.val : ℤ) - 5
      (dx ≠ 0 ∨ dy ≠ 0) → diffOverlap5 dx dy < dx.natAbs + dy.natAbs := by
  decide

private lemma diffOverlap3_lt_dist {dx dy : ℤ} (hne : dx ≠ 0 ∨ dy ≠ 0) :
    diffOverlap3 dx dy < dx.natAbs + dy.natAbs := by
  by_cases hbig : 4 ≤ dx.natAbs + dy.natAbs
  · have hle : diffOverlap3 dx dy ≤ 3 := by dsimp only [diffOverlap3]; split_ifs <;> omega
    omega
  · let a : Fin 7 := ⟨(dx + 3).toNat, by omega⟩
    let b : Fin 7 := ⟨(dy + 3).toNat, by omega⟩
    have ha : (a.val : ℤ) - 3 = dx := by simp only [a]; omega
    have hb : (b.val : ℤ) - 3 = dy := by simp only [b]; omega
    have h := diffOverlap3_small a b
    dsimp only at h
    rw [ha, hb] at h
    exact h hne

private lemma diffOverlap4_lt_dist {dx dy : ℤ} (hne : dx ≠ 0 ∨ dy ≠ 0) :
    diffOverlap4 dx dy < dx.natAbs + dy.natAbs := by
  by_cases hbig : 5 ≤ dx.natAbs + dy.natAbs
  · have hle : diffOverlap4 dx dy ≤ 4 := by
      dsimp only [diffOverlap4, diffOverlap3]; split_ifs <;> omega
    omega
  · let a : Fin 9 := ⟨(dx + 4).toNat, by omega⟩
    let b : Fin 9 := ⟨(dy + 4).toNat, by omega⟩
    have ha : (a.val : ℤ) - 4 = dx := by simp only [a]; omega
    have hb : (b.val : ℤ) - 4 = dy := by simp only [b]; omega
    have h := diffOverlap4_small a b
    dsimp only at h
    rw [ha, hb] at h
    exact h hne

private lemma diffOverlap5_lt_dist {dx dy : ℤ} (hne : dx ≠ 0 ∨ dy ≠ 0) :
    diffOverlap5 dx dy < dx.natAbs + dy.natAbs := by
  by_cases hbig : 6 ≤ dx.natAbs + dy.natAbs
  · have hle : diffOverlap5 dx dy ≤ 5 := by
      dsimp only [diffOverlap5, diffOverlap4, diffOverlap3]; split_ifs <;> omega
    omega
  · let a : Fin 11 := ⟨(dx + 5).toNat, by omega⟩
    let b : Fin 11 := ⟨(dy + 5).toNat, by omega⟩
    have ha : (a.val : ℤ) - 5 = dx := by simp only [a]; omega
    have hb : (b.val : ℤ) - 5 = dy := by simp only [b]; omega
    have h := diffOverlap5_small a b
    dsimp only at h
    rw [ha, hb] at h
    exact h hne

/-! ### 4. $3$-Tone Coloring of Grid Graphs -/

/-- Explicit modular $3$-tone $10$-coloring of `pathGraph m □ pathGraph n`. -/
theorem isTToneColorable_grid_three_tone (m n : ℕ) :
    (pathGraph m □ pathGraph n).IsTToneColorable 3 10 := by
  let f : Fin m × Fin n → Finset ℕ := fun v ↦ {col1 v.1 v.2, col2 v.1 v.2, col3 v.1 v.2}
  refine isTToneColorable_of_nat_coloring (f := f) ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩ fun v c hc ↦ ?_
  · simp only [f]
    rw [Finset.card_insert_of_notMem (by simp [col1_ne_col2, col1_ne_col3]),
      Finset.card_insert_of_notMem (by simp [col2_ne_col3]), Finset.card_singleton]
  · rw [boxProd_pathGraph_edist, rectGridDist_def]
    have hcard : (f u ∩ f v).card = diffOverlap3 ((u.1 : ℤ) - v.1) ((u.2 : ℤ) - v.2) := by
      simp only [f]
      rw [card_inter_insert_of_disjoint
        (by simp [col1_ne_col2, col1_ne_col3]) (by simp [col1_ne_col2, col1_ne_col3])
        (by simp [col1_ne_col2, col1_ne_col3]) (by simp [col1_ne_col2, col1_ne_col3])]
      rw [card_inter_insert_of_disjoint
        (by simp [col2_ne_col3]) (by simp [col2_ne_col3])
        (by simp [col2_ne_col3]) (by simp [col2_ne_col3])]
      rw [card_inter_singleton]
      simp only [diffOverlap3, col1_eq_iff_diff, col2_eq_iff_diff, col3_eq_iff_diff]
      omega
    rw [hcard]
    have hne : (u.1 : ℤ) - v.1 ≠ 0 ∨ (u.2 : ℤ) - v.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact huv (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    exact_mod_cast diffOverlap3_lt_dist hne
  · simp only [f, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · have := col1_lt v.1 v.2; omega
    · have := col2_bounds v.1 v.2; omega
    · have := col3_bounds v.1 v.2; omega

/-- For all `2 ≤ m` and `2 ≤ n`, the $3$-tone chromatic number of `pathGraph m □ pathGraph n`
equals `10`. -/
theorem tToneChromaticNumber_grid_three_tone_of_ge_two {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (pathGraph m □ pathGraph n).tToneChromaticNumber 3 = 10 := by
  apply le_antisymm
  · exact tToneChromaticNumber_le (isTToneColorable_grid_three_tone m n)
  · calc
      10 = 4 * 3 - 2 := by norm_num
      _ ≤ (pathGraph 2 □ pathGraph 2).tToneChromaticNumber 3 :=
        four_mul_sub_two_le_tToneChromaticNumber_grid_2_2 3
      _ ≤ (pathGraph m □ pathGraph n).tToneChromaticNumber 3 :=
        tToneChromaticNumber_grid_mono hm hn 3

/-- The $3$-tone chromatic number of `pathGraph m □ pathGraph n` equals `10` for all `2 ≤ m ≤ n`.
-/
theorem thm5_1_grid_three_tone {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (pathGraph m □ pathGraph n).tToneChromaticNumber 3 = 10 :=
  tToneChromaticNumber_grid_three_tone_of_ge_two hm (hm.trans hmn)

/-! ### 5. $4$-Tone Coloring of Grid Graphs -/

/-- Explicit modular $4$-tone $14$-coloring of `pathGraph m □ pathGraph n`. -/
theorem isTToneColorable_grid_four_tone (m n : ℕ) :
    (pathGraph m □ pathGraph n).IsTToneColorable 4 14 := by
  let f : Fin m × Fin n → Finset ℕ :=
    fun v ↦ {col1 v.1 v.2, col2 v.1 v.2, col3 v.1 v.2, col4 v.1 v.2}
  refine isTToneColorable_of_nat_coloring (f := f) ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩ fun v c hc ↦ ?_
  · simp only [f]
    rw [Finset.card_insert_of_notMem (by simp [col1_ne_col2, col1_ne_col3, col1_ne_col4]),
      Finset.card_insert_of_notMem (by simp [col2_ne_col3, col2_ne_col4]),
      Finset.card_insert_of_notMem (by simp [col3_ne_col4]), Finset.card_singleton]
  · rw [boxProd_pathGraph_edist, rectGridDist_def]
    have hcard : (f u ∩ f v).card = diffOverlap4 ((u.1 : ℤ) - v.1) ((u.2 : ℤ) - v.2) := by
      simp only [f]
      rw [card_inter_insert_of_disjoint
        (by simp [col1_ne_col2, col1_ne_col3, col1_ne_col4])
        (by simp [col1_ne_col2, col1_ne_col3, col1_ne_col4])
        (by simp [col1_ne_col2, col1_ne_col3, col1_ne_col4])
        (by simp [col1_ne_col2, col1_ne_col3, col1_ne_col4])]
      rw [card_inter_insert_of_disjoint
        (by simp [col2_ne_col3, col2_ne_col4]) (by simp [col2_ne_col3, col2_ne_col4])
        (by simp [col2_ne_col3, col2_ne_col4]) (by simp [col2_ne_col3, col2_ne_col4])]
      rw [card_inter_insert_of_disjoint
        (by simp [col3_ne_col4]) (by simp [col3_ne_col4])
        (by simp [col3_ne_col4]) (by simp [col3_ne_col4])]
      rw [card_inter_singleton]
      simp only [diffOverlap4, diffOverlap3, col1_eq_iff_diff, col2_eq_iff_diff,
        col3_eq_iff_diff, col4_eq_iff_diff]
      omega
    rw [hcard]
    have hne : (u.1 : ℤ) - v.1 ≠ 0 ∨ (u.2 : ℤ) - v.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact huv (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    exact_mod_cast diffOverlap4_lt_dist hne
  · simp only [f, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · have := col1_lt v.1 v.2; omega
    · have := col2_bounds v.1 v.2; omega
    · have := col3_bounds v.1 v.2; omega
    · have := col4_bounds v.1 v.2; omega

/-- For all `2 ≤ m` and `2 ≤ n`, the $4$-tone chromatic number of `pathGraph m □ pathGraph n`
equals `14`. -/
theorem tToneChromaticNumber_grid_four_tone_of_ge_two {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (pathGraph m □ pathGraph n).tToneChromaticNumber 4 = 14 := by
  apply le_antisymm
  · exact tToneChromaticNumber_le (isTToneColorable_grid_four_tone m n)
  · calc
      14 = 4 * 4 - 2 := by norm_num
      _ ≤ (pathGraph 2 □ pathGraph 2).tToneChromaticNumber 4 :=
        four_mul_sub_two_le_tToneChromaticNumber_grid_2_2 4
      _ ≤ (pathGraph m □ pathGraph n).tToneChromaticNumber 4 :=
        tToneChromaticNumber_grid_mono hm hn 4

/-- The $4$-tone chromatic number of `pathGraph m □ pathGraph n` equals `14` for all `2 ≤ m ≤ n`.
-/
theorem thm5_2_grid_four_tone {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (pathGraph m □ pathGraph n).tToneChromaticNumber 4 = 14 :=
  tToneChromaticNumber_grid_four_tone_of_ge_two hm (hm.trans hmn)

/-! ### 6. $5$-Tone Coloring of Grid Graphs -/

/-- Explicit modular $5$-tone $22$-coloring of `pathGraph m □ pathGraph n`. -/
theorem isTToneColorable_grid_five_tone (m n : ℕ) :
    (pathGraph m □ pathGraph n).IsTToneColorable 5 22 := by
  let f : Fin m × Fin n → Finset ℕ :=
    fun v ↦ {col1 v.1 v.2, col2 v.1 v.2, col3 v.1 v.2, col4 v.1 v.2, col5 v.1 v.2}
  refine isTToneColorable_of_nat_coloring (f := f) ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩ fun v c hc ↦ ?_
  · simp only [f]
    rw [Finset.card_insert_of_notMem
        (by simp [col1_ne_col2, col1_ne_col3, col1_ne_col4, col1_ne_col5]),
      Finset.card_insert_of_notMem (by simp [col2_ne_col3, col2_ne_col4, col2_ne_col5]),
      Finset.card_insert_of_notMem (by simp [col3_ne_col4, col3_ne_col5]),
      Finset.card_insert_of_notMem (by simp [col4_ne_col5]), Finset.card_singleton]
  · rw [boxProd_pathGraph_edist, rectGridDist_def]
    have hcard : (f u ∩ f v).card = diffOverlap5 ((u.1 : ℤ) - v.1) ((u.2 : ℤ) - v.2) := by
      simp only [f]
      rw [card_inter_insert_of_disjoint
        (by simp [col1_ne_col2, col1_ne_col3, col1_ne_col4, col1_ne_col5])
        (by simp [col1_ne_col2, col1_ne_col3, col1_ne_col4, col1_ne_col5])
        (by simp [col1_ne_col2, col1_ne_col3, col1_ne_col4, col1_ne_col5])
        (by simp [col1_ne_col2, col1_ne_col3, col1_ne_col4, col1_ne_col5])]
      rw [card_inter_insert_of_disjoint
        (by simp [col2_ne_col3, col2_ne_col4, col2_ne_col5])
        (by simp [col2_ne_col3, col2_ne_col4, col2_ne_col5])
        (by simp [col2_ne_col3, col2_ne_col4, col2_ne_col5])
        (by simp [col2_ne_col3, col2_ne_col4, col2_ne_col5])]
      rw [card_inter_insert_of_disjoint
        (by simp [col3_ne_col4, col3_ne_col5]) (by simp [col3_ne_col4, col3_ne_col5])
        (by simp [col3_ne_col4, col3_ne_col5]) (by simp [col3_ne_col4, col3_ne_col5])]
      rw [card_inter_insert_of_disjoint
        (by simp [col4_ne_col5]) (by simp [col4_ne_col5])
        (by simp [col4_ne_col5]) (by simp [col4_ne_col5])]
      rw [card_inter_singleton]
      simp only [diffOverlap5, diffOverlap4, diffOverlap3, col1_eq_iff_diff, col2_eq_iff_diff,
        col3_eq_iff_diff, col4_eq_iff_diff, col5_eq_iff_diff]
      omega
    rw [hcard]
    have hne : (u.1 : ℤ) - v.1 ≠ 0 ∨ (u.2 : ℤ) - v.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact huv (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    exact_mod_cast diffOverlap5_lt_dist hne
  · simp only [f, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · have := col1_lt v.1 v.2; omega
    · have := col2_bounds v.1 v.2; omega
    · have := col3_bounds v.1 v.2; omega
    · have := col4_bounds v.1 v.2; omega
    · have := col5_bounds v.1 v.2; omega

/-- The $5$-tone chromatic number of `pathGraph m □ pathGraph n` lies between `20` and `22` for
all `2 ≤ m < n`. -/
theorem thm5_3_grid_five_tone {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    20 ≤ (pathGraph m □ pathGraph n).tToneChromaticNumber 5 ∧
      (pathGraph m □ pathGraph n).tToneChromaticNumber 5 ≤ 22 := by
  constructor
  · have hn : 3 ≤ n := by omega
    calc
      20 = 6 * 5 - 10 := by norm_num
      _ ≤ (pathGraph 2 □ pathGraph 3).tToneChromaticNumber 5 :=
        six_mul_sub_ten_le_tToneChromaticNumber_grid_2_3 5
      _ ≤ (pathGraph m □ pathGraph n).tToneChromaticNumber 5 :=
        tToneChromaticNumber_grid_mono hm hn 5
  · exact tToneChromaticNumber_le (isTToneColorable_grid_five_tone m n)

end Papers.arxiv_2212_00610
