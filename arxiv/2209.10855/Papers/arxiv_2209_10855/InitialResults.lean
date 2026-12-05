module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyao Charles Adefokun, Opeoluwa Lawrence
   Ogundipe, Deborah Olayide Ajayi, "On the Maximum Induced Matching Number of a Stacked-book
   graph", arXiv:2209.10855, https://arxiv.org/abs/2209.10855. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2209_10855.Defs

/-!
# Initial Induced Matching Results for Paths, Cycles, `3 × n` Grids, and Stars

Exact induced matching numbers of path graphs `P_n`, cycle graphs `C_n` (`3 ≤ n`), `3 × n` grid
graphs `P_3 □ P_n`, and star graphs `S_m` (`2 ≤ m`), together with the `n = 5` counterexample
witnessing the `+ 1` correction in the `n = 4k + 1` branch of `im(P_3 □ P_n)`.

## Main declarations

- Paths and cycles: `inducedMatchingNumber_pathGraph_nat`, `inducedMatchingNumber_pathGraph`,
  `inducedMatchingNumber_cycleGraph_nat`, `inducedMatchingNumber_cycleGraph`
  (in `namespace Papers.arxiv_2209_10855`).
- `3 × n` grids and stars: `thm3_unrepaired_counterexample`,
  `inducedMatchingNumber_pathGraph_three_boxProd_nat`,
  `inducedMatchingNumber_pathGraph_three_boxProd_even`,
  `inducedMatchingNumber_pathGraph_three_boxProd_mod_four_eq_one`,
  `inducedMatchingNumber_pathGraph_three_boxProd_mod_four_eq_three`,
  `inducedMatchingNumber_pathGraph_three_boxProd`, `inducedMatchingNumber_starGraph`,
  `inducedMatchingNumber_finStarGraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2209.10855v1`): `\label{thm1}`
(`main.tex:128-130`, path graph), `\label{thm2}` (`main.tex:132-134`, cycle graph), `\label{thm3}`
(`main.tex:135-152`, `3 × n` grid), and `\label{thm4}` (`main.tex:157-163`, star graph).

## Formalization Notes

In `\label{thm3}` (`main.tex:143`), the `n = 4k + 1` branch prints `3(n - 1) / 4` (`3` at `n = 5`),
whereas `(pathGraph 3 □ pathGraph 5).inducedMatchingNumber = 4` (`thm3_unrepaired_counterexample`);
its exact value is `3(n - 1) / 4 + 1` (`main.tex:251-257`; see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2209_10855

open SimpleGraph

/-! ### Shared Pullback and Arithmetic Helpers -/

private lemma ncard_le_inducedMatchingNumber_of_subset_range {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) {N : Set (Sym2 W)}
    (hN : H.IsInducedMatching N) (hrange : ∀ e ∈ N, ∀ w ∈ e, w ∈ Set.range f) :
    N.ncard ≤ G.inducedMatchingNumber := by
  let P : Set (Sym2 V) := Sym2.map f ⁻¹' N
  have hP : G.IsInducedMatching P := SimpleGraph.isInducedMatching_iff.mpr
    ⟨fun e ↦ Sym2.ind (fun u v he ↦ f.map_adj_iff.mp (hN.subset_edgeSet he)) e,
      fun e₁ he₁ e₂ he₂ hne u hu v hv ↦ by
        have hne' : Sym2.map f e₁ ≠ Sym2.map f e₂ := fun h ↦ hne (Sym2.map.injective f.injective h)
        have hu' : f u ∈ Sym2.map f e₁ := Sym2.mem_map.mpr ⟨u, hu, rfl⟩
        have hv' : f v ∈ Sym2.map f e₂ := Sym2.mem_map.mpr ⟨v, hv, rfl⟩
        exact ⟨fun hEq ↦ hN.not_mem_of_ne he₁ he₂ hne' hu' (hEq ▸ hv'),
          fun hadj ↦ hN.not_adj he₁ he₂ hne' hu' hv' (f.map_adj_iff.mpr hadj)⟩⟩
  have himg : Sym2.map f '' P = N := by
    ext e; simp only [Set.mem_image, P, Set.mem_preimage]
    refine ⟨by rintro ⟨e₀, he₀, rfl⟩; exact he₀, Sym2.ind (fun w₁ w₂ he ↦ ?_) e⟩
    obtain ⟨u₁, hu₁⟩ := hrange s(w₁, w₂) he w₁ (Sym2.mem_mk_left _ _)
    obtain ⟨u₂, hu₂⟩ := hrange s(w₁, w₂) he w₂ (Sym2.mem_mk_right _ _)
    have hmap : Sym2.map f s(u₁, u₂) = s(w₁, w₂) := by simp [hu₁, hu₂]
    exact ⟨s(u₁, u₂), hmap.symm ▸ he, hmap⟩
  rw [← himg, Set.ncard_image_of_injective P (Sym2.map.injective f.injective)]
  exact hP.ncard_le_inducedMatchingNumber

private lemma ncard_le_add_one_of_diff {α : Type*} [Finite α] {M : Set α} {e : α} (he : e ∈ M) :
    M.ncard ≤ (M \ {e}).ncard + 1 := by
  have hEq : insert e (M \ {e}) = M :=
    Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem he)
  rw [← Set.ncard_insert_of_notMem (fun h : e ∈ M \ {e} ↦ h.2 rfl) (Set.toFinite _), hEq]

private lemma natCeil_div_three (a : ℕ) : ⌈(a : ℚ) / 3⌉₊ = (a + 2) / 3 := by
  have hle : a ≤ ⌈(a : ℚ) / 3⌉₊ * 3 := Nat.cast_le (α := ℚ).mp
    (by push_cast; exact (div_le_iff₀ (by norm_num)).mp (Nat.le_ceil ((a : ℚ) / 3)))
  refine le_antisymm (Nat.ceil_le.mpr ((div_le_iff₀ (by norm_num)).mpr ?_)) (by omega)
  exact_mod_cast (by omega : a ≤ (a + 2) / 3 * 3)

private lemma natCeil_div_four (a : ℕ) : ⌈(a : ℚ) / 4⌉₊ = (a + 3) / 4 := by
  have hle : a ≤ ⌈(a : ℚ) / 4⌉₊ * 4 := Nat.cast_le (α := ℚ).mp
    (by push_cast; exact (div_le_iff₀ (by norm_num)).mp (Nat.le_ceil ((a : ℚ) / 4)))
  refine le_antisymm (Nat.ceil_le.mpr ((div_le_iff₀ (by norm_num)).mpr ?_)) (by omega)
  exact_mod_cast (by omega : a ≤ (a + 3) / 4 * 4)

/-! ### 1. Path Graph `P_n` -/

private def pathTwoSumEmb (n : ℕ) :
    SimpleGraph.pathGraph 2 ⊕g SimpleGraph.pathGraph n ↪g SimpleGraph.pathGraph (n + 3) where
  toFun | Sum.inl i => ⟨i.val, by omega⟩ | Sum.inr j => ⟨j.val + 3, by omega⟩
  inj' x y hEq := by
    rcases x with ⟨i₁, hi₁⟩ | ⟨j₁, hj₁⟩ <;> rcases y with ⟨i₂, hi₂⟩ | ⟨j₂, hj₂⟩ <;>
      simp only [Fin.ext_iff] at hEq
    case inl.inl => exact congrArg Sum.inl (Fin.ext hEq)
    case inr.inr => exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
    all_goals omega
  map_rel_iff' {x y} := by
    rcases x with ⟨i₁, hi₁⟩ | ⟨j₁, hj₁⟩ <;> rcases y with ⟨i₂, hi₂⟩ | ⟨j₂, hj₂⟩
    · change (SimpleGraph.pathGraph (n + 3)).Adj ⟨i₁, _⟩ ⟨i₂, _⟩ ↔ _
      simp only [SimpleGraph.sum_adj, SimpleGraph.pathGraph_adj]
    · change (pathGraph (n + 3)).Adj ⟨i₁, _⟩ ⟨j₂ + 3, _⟩ ↔ _; simp [pathGraph_adj]; omega
    · change (pathGraph (n + 3)).Adj ⟨j₁ + 3, _⟩ ⟨i₂, _⟩ ↔ _; simp [pathGraph_adj]; omega
    · change (SimpleGraph.pathGraph (n + 3)).Adj ⟨j₁ + 3, _⟩ ⟨j₂ + 3, _⟩ ↔ _
      simp only [SimpleGraph.sum_adj, SimpleGraph.pathGraph_adj]; omega

private lemma pathGraph_lower_bound (n : ℕ) :
    (n + 1) / 3 ≤ (SimpleGraph.pathGraph n).inducedMatchingNumber := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 => simp
    | 2 =>
      have hadj : (SimpleGraph.pathGraph 2).Adj 0 1 := by decide
      simpa using ((SimpleGraph.isInducedMatching_singleton_iff (G := SimpleGraph.pathGraph 2)
        (e := s(0, 1))).mpr hadj).ncard_le_inducedMatchingNumber
    | m + 3 =>
      have hsum := (pathTwoSumEmb m).inducedMatchingNumber_le
      rw [SimpleGraph.inducedMatchingNumber_sum] at hsum
      have h2 := ih 2 (by omega); have hm := ih m (by omega); omega

private lemma eq_edge01_of_val_zero {n : ℕ} (hn : 2 ≤ n) {u v : Fin n}
    (hadj : (SimpleGraph.pathGraph n).Adj u v) (h0 : u.val = 0 ∨ v.val = 0) :
    s(u, v) = s(⟨0, by omega⟩, ⟨1, by omega⟩) := by
  have huv := SimpleGraph.pathGraph_adj.mp hadj
  rcases h0 with hu0 | hv0
  · rw [show u = ⟨0, by omega⟩ from Fin.ext hu0,
      show v = ⟨1, by omega⟩ from Fin.ext (by dsimp; omega)]
  · rw [show v = ⟨0, by omega⟩ from Fin.ext hv0,
      show u = ⟨1, by omega⟩ from Fin.ext (by dsimp; omega), Sym2.eq_swap]

private lemma path_ncard_le_of_val_ge {n a : ℕ} (han : a ≤ n) {N : Set (Sym2 (Fin n))}
    (hN : (SimpleGraph.pathGraph n).IsInducedMatching N) (hge : ∀ e ∈ N, ∀ w ∈ e, a ≤ w.val) :
    N.ncard ≤ (SimpleGraph.pathGraph (n - a)).inducedMatchingNumber := by
  let f := pathSliceEmbedding (k := n - a) (n := n) a (by omega)
  refine ncard_le_inducedMatchingNumber_of_subset_range f hN fun e he w hw ↦ ?_
  have hw_ge := hge e he w hw; have hw_lt := w.isLt
  exact ⟨⟨w.val - a, by omega⟩, Fin.ext (by simp only [f, pathSliceEmbedding_apply]; omega)⟩

private lemma pathGraph_upper_bound (n : ℕ) :
    (SimpleGraph.pathGraph n).inducedMatchingNumber ≤ (n + 1) / 3 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 =>
      rw [Subsingleton.elim (SimpleGraph.pathGraph _) ⊥, SimpleGraph.inducedMatchingNumber_bot]
    | 2 =>
      have hcard := SimpleGraph.two_mul_inducedMatchingNumber_le_card (SimpleGraph.pathGraph 2)
      rw [Fintype.card_fin] at hcard; omega
    | m + 3 =>
      rw [SimpleGraph.inducedMatchingNumber_le_iff]; intro M hM
      let e₀ : Sym2 (Fin (m + 3)) := s(⟨0, by omega⟩, ⟨1, by omega⟩)
      by_cases he₀ : e₀ ∈ M
      · have hge : ∀ e ∈ M \ {e₀}, ∀ w ∈ e, 3 ≤ w.val := fun e ↦ Sym2.ind (fun u v he w hw ↦ by
          have hadj : (SimpleGraph.pathGraph (m + 3)).Adj u v := hM.subset_edgeSet he.1
          have hne : e₀ ≠ s(u, v) := fun h ↦ he.2 h.symm
          by_contra hlt
          have hw0 : w.val ≠ 0 := fun h0 ↦ he.2 (eq_edge01_of_val_zero (by omega) hadj
            (by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> omega))
          have hw1 : w.val ≠ 1 := fun h1 ↦ hM.not_mem_of_ne he₀ he.1 hne (Sym2.mem_mk_right _ _)
            ((show w = ⟨1, by omega⟩ from Fin.ext h1) ▸ hw)
          exact hM.not_adj he₀ he.1 hne (Sym2.mem_mk_right _ _) hw
            (SimpleGraph.pathGraph_adj.mpr (Or.inl (by omega : 1 + 1 = w.val)))) e
        have hdiff := (path_ncard_le_of_val_ge (by omega) (hM.mono_subset Set.sdiff_subset)
          hge).trans (ih (m + 3 - 3) (by omega))
        have hstep := ncard_le_add_one_of_diff he₀; omega
      · have hge : ∀ e ∈ M, ∀ w ∈ e, 1 ≤ w.val := fun e ↦ Sym2.ind (fun u v he w hw ↦ by
          have hadj : (SimpleGraph.pathGraph (m + 3)).Adj u v := hM.subset_edgeSet he
          have hw0 : w.val ≠ 0 := fun h0 ↦ he₀
            ((show s(u, v) = e₀ from eq_edge01_of_val_zero (by omega) hadj
              (by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> omega)) ▸ he)
          omega) e
        exact ((path_ncard_le_of_val_ge (by omega) hM hge).trans
          (ih (m + 3 - 1) (by omega))).trans (by omega)

/-- For every `n : ℕ`, `pathGraph n` has induced matching number `(n + 1) / 3`. -/
theorem inducedMatchingNumber_pathGraph_nat {n : ℕ} :
    (SimpleGraph.pathGraph n).inducedMatchingNumber = (n + 1) / 3 :=
  le_antisymm (pathGraph_upper_bound n) (pathGraph_lower_bound n)

/-- For every `n ≥ 1`, `pathGraph n` has induced matching number `⌈(n - 1) / 3⌉₊`. -/
theorem inducedMatchingNumber_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.pathGraph n).inducedMatchingNumber = ⌈((n : ℚ) - 1) / 3⌉₊ := by
  rw [inducedMatchingNumber_pathGraph_nat]
  have hcast : ((n : ℚ) - 1) / 3 = ((n - 1 : ℕ) : ℚ) / 3 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hcast, natCeil_div_three (n - 1)]; omega

/-! ### 2. Cycle Graph `C_n` -/

private def pathIntoCycleEmb {n : ℕ} (hn : 3 ≤ n) :
    SimpleGraph.pathGraph (n - 1) ↪g SimpleGraph.cycleGraph n where
  toFun i := ⟨i.val, by omega⟩
  inj' _ _ hEq := Fin.ext (Fin.mk.inj hEq)
  map_rel_iff' {i₁ i₂} := by
    change (SimpleGraph.cycleGraph n).Adj ⟨i₁.val, _⟩ ⟨i₂.val, _⟩ ↔ _
    rw [SimpleGraph.cycleGraph_adj', SimpleGraph.pathGraph_adj]
    have hi₁ := i₁.isLt; have hi₂ := i₂.isLt
    let a : Fin n := ⟨i₁.val, by omega⟩; let b : Fin n := ⟨i₂.val, by omega⟩
    change (a - b).val = 1 ∨ (b - a).val = 1 ↔ i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val
    rcases lt_trichotomy i₁.val i₂.val with hlt | hEq | hgt
    · rw [Fin.coe_sub_iff_lt.mpr (show a < b from hlt),
        Fin.sub_val_of_le (a := b) (b := a) (le_of_lt hlt)]; dsimp [a, b]; omega
    · rw [show a = b from Fin.ext hEq, Fin.sub_val_of_le (a := b) (b := b) (le_refl b)]; omega
    · rw [Fin.sub_val_of_le (a := a) (b := b) (le_of_lt hgt),
        Fin.coe_sub_iff_lt.mpr (show b < a from hgt)]; dsimp [a, b]; omega

private def cycleSubIso (m : ℕ) (c : Fin (m + 4)) :
    SimpleGraph.cycleGraph (m + 4) ≃g SimpleGraph.cycleGraph (m + 4) where
  toFun x := x - c
  invFun x := x + c
  left_inv x := sub_add_cancel x c
  right_inv x := add_sub_cancel_right x c
  map_rel_iff' := by simp [SimpleGraph.cycleGraph_adj, sub_sub_sub_cancel_right]

/-- For every `n ≥ 3`, `cycleGraph n` has induced matching number `n / 3`. -/
theorem inducedMatchingNumber_cycleGraph_nat {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).inducedMatchingNumber = n / 3 := by
  apply le_antisymm
  · by_cases hn3 : n = 3
    · subst hn3
      have hcard := SimpleGraph.two_mul_inducedMatchingNumber_le_card (SimpleGraph.cycleGraph 3)
      rw [Fintype.card_fin] at hcard; omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [SimpleGraph.inducedMatchingNumber_le_iff]; intro M hM
    rcases Set.eq_empty_or_nonempty M with rfl | ⟨e₀, he₀⟩
    · simp
    obtain ⟨a, ha_mem⟩ : ∃ a : Fin (m + 4), s(a, a + 1) ∈ M := Sym2.ind (fun u v he₀ ↦ by
      rcases SimpleGraph.cycleGraph_adj.mp (hM.subset_edgeSet he₀) with huv | hvu
      · have hu : u = v + 1 := (eq_add_of_sub_eq huv).trans (add_comm 1 v)
        rw [hu, Sym2.eq_swap] at he₀; exact ⟨v, he₀⟩
      · have hv : v = u + 1 := (eq_add_of_sub_eq hvu).trans (add_comm 1 u)
        rw [hv] at he₀; exact ⟨u, he₀⟩) e₀ he₀
    let u₀ : Fin (m + 4) := ⟨m + 2, by omega⟩; let v₀ : Fin (m + 4) := ⟨m + 3, by omega⟩
    let rot := cycleSubIso m (a - u₀); let M' : Set (Sym2 (Fin (m + 4))) := Sym2.map rot '' M
    have hM' : (SimpleGraph.cycleGraph (m + 4)).IsInducedMatching M' := hM.of_iso rot
    have hcard_eq : M.ncard = M'.ncard :=
      (Set.ncard_image_of_injective M (Sym2.map.injective rot.injective)).symm
    have hrot_a : rot a = u₀ := sub_sub_cancel a u₀
    have hrot_a1 : rot (a + 1) = v₀ := by
      change (a + 1) - (a - u₀) = v₀; rw [add_sub_right_comm a 1 (a - u₀), sub_sub_cancel a u₀]
      exact Fin.ext (by simp [u₀, v₀, Fin.val_add])
    have he₀' : s(u₀, v₀) ∈ M' := ⟨s(a, a + 1), ha_mem, by simp [hrot_a, hrot_a1]⟩
    have h1 : (v₀ + 1 : Fin (m + 4)) = 0 := Fin.ext (by simp [v₀, Fin.val_add])
    have hadj_v0_0 : (SimpleGraph.cycleGraph (m + 4)).Adj v₀ ⟨0, by omega⟩ :=
      SimpleGraph.cycleGraph_adj.mpr (Or.inr (sub_eq_of_eq_add (h1.symm.trans (add_comm v₀ 1))))
    have hadj_u0_m1 : (SimpleGraph.cycleGraph (m + 4)).Adj u₀ ⟨m + 1, by omega⟩ :=
      SimpleGraph.cycleGraph_adj'.mpr (Or.inl (by
        rw [Fin.sub_val_of_le (show (⟨m + 1, by omega⟩ : Fin (m + 4)) ≤ u₀ by
          change m + 1 ≤ m + 2; omega)]
        change m + 2 - (m + 1) = 1; omega))
    let f : SimpleGraph.pathGraph m ↪g SimpleGraph.cycleGraph (m + 4) :=
      (pathSliceEmbedding (k := m) (n := m + 3) 1 (by omega)).trans
        (pathIntoCycleEmb (n := m + 4) (by omega))
    have hrange : ∀ e ∈ M' \ {s(u₀, v₀)}, ∀ w ∈ e, w ∈ Set.range f := fun e he w hw ↦ by
      have hne : s(u₀, v₀) ≠ e := fun h ↦ he.2 h.symm
      have hw1 : w.val ≠ m + 2 := fun h ↦
        hM'.not_mem_of_ne he₀' he.1 hne (Sym2.mem_mk_left _ _) ((show w = u₀ from Fin.ext h) ▸ hw)
      have hw2 : w.val ≠ m + 3 := fun h ↦
        hM'.not_mem_of_ne he₀' he.1 hne (Sym2.mem_mk_right _ _) ((show w = v₀ from Fin.ext h) ▸ hw)
      have hw3 : w.val ≠ 0 := fun h ↦ hM'.not_adj he₀' he.1 hne (Sym2.mem_mk_right _ _) hw
        ((show w = ⟨0, by omega⟩ from Fin.ext h) ▸ hadj_v0_0)
      have hw4 : w.val ≠ m + 1 := fun h ↦ hM'.not_adj he₀' he.1 hne (Sym2.mem_mk_left _ _) hw
        ((show w = ⟨m + 1, by omega⟩ from Fin.ext h) ▸ hadj_u0_m1)
      have hw_lt := w.isLt; refine ⟨⟨w.val - 1, by omega⟩, ?_⟩
      dsimp only [f]; rw [RelEmbedding.trans_apply, pathSliceEmbedding_apply]
      exact Fin.ext (by change 1 + (w.val - 1) = w.val; omega)
    have hdiff_le := ncard_le_inducedMatchingNumber_of_subset_range f
      (hM'.mono_subset Set.sdiff_subset) hrange
    rw [inducedMatchingNumber_pathGraph_nat] at hdiff_le
    have hstep := ncard_le_add_one_of_diff he₀'; omega
  · have hle := (pathIntoCycleEmb hn).inducedMatchingNumber_le
    rw [inducedMatchingNumber_pathGraph_nat] at hle; omega

/-- For every `n ≥ 3`, `cycleGraph n` has induced matching number `⌊n / 3⌋₊`. -/
theorem inducedMatchingNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).inducedMatchingNumber = ⌊(n : ℚ) / 3⌋₊ :=
  (inducedMatchingNumber_cycleGraph_nat hn).trans (Rat.natFloor_natCast_div_natCast n 3).symm

/-! ### 3. Grid Graph `P_3 □ P_n` -/

private def otherLeaf (ℓ : Fin 3) : Fin 3 := if ℓ = 1 then 2 else 1

private lemma otherLeaf_spec {ℓ : Fin 3} (hℓ : ℓ ≠ 0) :
    otherLeaf ℓ ≠ 0 ∧ otherLeaf ℓ ≠ ℓ ∧ otherLeaf (otherLeaf ℓ) = ℓ ∧
      ∀ i : Fin 3, i = 0 ∨ i = ℓ ∨ i = otherLeaf ℓ := by
  fin_cases ℓ <;> first | exact absurd rfl hℓ | decide

private lemma mem_edge_at_min_col {n c : ℕ} {e : Sym2 (Fin 3 × Fin n)}
    (he : e ∈ (stackedBookGraph 3 n).edgeSet) (hmin : ∀ x ∈ e, c ≤ x.2.val)
    {i : Fin 3} {j : Fin n} (hj : j.val = c) (hij : (i, j) ∈ e) :
    (∃ ℓ : Fin 3, ℓ ≠ 0 ∧ e = s((0, j), (ℓ, j))) ∨
      ∃ hlt : c + 1 < n, e = s((i, j), (i, ⟨c + 1, hlt⟩)) := by
  suffices haux : ∀ v : Fin 3 × Fin n, (stackedBookGraph 3 n).Adj (i, j) v → c ≤ v.2.val →
      (∃ ℓ : Fin 3, ℓ ≠ 0 ∧ s((i, j), v) = s((0, j), (ℓ, j))) ∨
        ∃ hlt : c + 1 < n, s((i, j), v) = s((i, j), (i, ⟨c + 1, hlt⟩)) by
    refine Sym2.ind (fun u v hij he hmin ↦ ?_) e hij he hmin
    rcases Sym2.mem_iff.mp hij with rfl | rfl
    · exact haux v he (hmin v (Sym2.mem_mk_right _ _))
    · rw [Sym2.eq_swap]; exact haux u (SimpleGraph.adj_symm _ he) (hmin u (Sym2.mem_mk_left _ _))
  intro v hadj hv
  rcases stackedBookGraph_adj.mp hadj with ⟨⟨hne, h0⟩, hcol⟩ | ⟨hstep, hrow⟩
  · left; dsimp at hne h0 hcol
    rcases h0 with hi0 | hv0
    · have hi' : i = 0 := Fin.ext hi0; subst hi'
      exact ⟨v.1, fun h ↦ hne h.symm, by rw [show v = (v.1, j) from Prod.ext rfl hcol.symm]⟩
    · have hv_eq : v = (0, j) := Prod.ext (Fin.ext hv0) hcol.symm
      exact ⟨i, fun h ↦ hne (h.trans (Fin.ext hv0).symm), by rw [hv_eq, Sym2.eq_swap]⟩
  · right; dsimp at hstep hrow; have hv_lt := v.2.isLt; have hlt : c + 1 < n := by omega
    have hv_eq : v = (i, ⟨c + 1, hlt⟩) := Prod.ext hrow.symm (Fin.ext (by dsimp; omega))
    exact ⟨hlt, by rw [hv_eq]⟩

private lemma col_ge_succ_of_notMem {n c : ℕ} (hcn : c < n) {N : Set (Sym2 (Fin 3 × Fin n))}
    (hmin : ∀ e ∈ N, ∀ x ∈ e, c ≤ x.2.val) (hnot : ∀ i : Fin 3, ∀ e ∈ N, (i, ⟨c, hcn⟩) ∉ e) :
    ∀ e ∈ N, ∀ x ∈ e, c + 1 ≤ x.2.val := fun e he x hx ↦ by
  have hge := hmin e he x hx; by_contra hlt
  have hx_eq : x = (x.1, ⟨c, hcn⟩) := Prod.ext rfl (Fin.ext (by dsimp; omega))
  exact hnot x.1 e he (hx_eq ▸ hx)

private lemma col_ge_succ_of_leaves {n c : ℕ} (hcn : c < n) {N : Set (Sym2 (Fin 3 × Fin n))}
    (hmin : ∀ e ∈ N, ∀ x ∈ e, c ≤ x.2.val) {ℓ : Fin 3} (hℓ : ℓ ≠ 0)
    (h0 : ∀ e ∈ N, (0, ⟨c, hcn⟩) ∉ e) (hA : ∀ e ∈ N, (ℓ, ⟨c, hcn⟩) ∉ e)
    (hB : ∀ e ∈ N, (otherLeaf ℓ, ⟨c, hcn⟩) ∉ e) : ∀ e ∈ N, ∀ x ∈ e, c + 1 ≤ x.2.val :=
  col_ge_succ_of_notMem hcn hmin fun i ↦ by
    rcases (otherLeaf_spec hℓ).2.2.2 i with rfl | rfl | rfl <;> assumption

private lemma center_col_notMem {n : ℕ} {M N : Set (Sym2 (Fin 3 × Fin n))}
    (hM : (stackedBookGraph 3 n).IsInducedMatching M) (hsub : N ⊆ M)
    {e₀ : Sym2 (Fin 3 × Fin n)} (he₀ : e₀ ∈ M) (hne_N : e₀ ∉ N)
    {j : Fin n} (h0_mem : ((0 : Fin 3), j) ∈ e₀) : ∀ i : Fin 3, ∀ e ∈ N, (i, j) ∉ e :=
  fun i e he hmem ↦ by
    have hne : e₀ ≠ e := fun h ↦ hne_N (h ▸ he)
    by_cases hi : i = 0
    · subst hi; exact hM.not_mem_of_ne he₀ (hsub he) hne h0_mem hmem
    · exact hM.not_adj he₀ (hsub he) hne h0_mem hmem
        (stackedBookGraph_adj_left.mpr (finStarGraph_adj.mpr ⟨fun h ↦ hi h.symm, Or.inl rfl⟩))

private lemma horiz_next_notMem {n c : ℕ} {hc : c < n} (hc1 : c + 1 < n)
    {M : Set (Sym2 (Fin 3 × Fin n))} (N : Set (Sym2 (Fin 3 × Fin n)))
    (hM : (stackedBookGraph 3 n).IsInducedMatching M) (hsub : N ⊆ M) {e₀ : Sym2 (Fin 3 × Fin n)}
    (he₀ : e₀ ∈ M) (hne_N : e₀ ∉ N) {i : Fin 3} (hi_mem : (i, ⟨c, hc⟩) ∈ e₀)
    {e : Sym2 (Fin 3 × Fin n)} (he : e ∈ N) : (i, ⟨c + 1, hc1⟩) ∉ e := fun hmem ↦
  hM.not_adj he₀ (hsub he) (fun h ↦ hne_N (h ▸ he)) hi_mem hmem
    (stackedBookGraph_adj_right.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)))

private lemma singleLeafCol_step {n c : ℕ} (hcn : c < n) {M N : Set (Sym2 (Fin 3 × Fin n))}
    (hM : (stackedBookGraph 3 n).IsInducedMatching M) (hsub : N ⊆ M)
    (hmin : ∀ e ∈ N, ∀ x ∈ e, c ≤ x.2.val) {ℓ : Fin 3} (hℓ : ℓ ≠ 0)
    (h0_not : ∀ e ∈ N, (0, ⟨c, hcn⟩) ∉ e) (hℓ_not : ∀ e ∈ N, (ℓ, ⟨c, hcn⟩) ∉ e) :
    (∀ e ∈ N, ∀ x ∈ e, c + 1 ≤ x.2.val) ∨
      ∃ (hlt : c + 1 < n) (e : Sym2 (Fin 3 × Fin n)),
        e ∈ N ∧ e = s((otherLeaf ℓ, ⟨c, hcn⟩), (otherLeaf ℓ, ⟨c + 1, hlt⟩)) ∧
        (∀ e' ∈ N \ {e}, ∀ x ∈ e', c + 1 ≤ x.2.val) ∧
        (∀ e' ∈ N \ {e}, (0, ⟨c + 1, hlt⟩) ∉ e') ∧
        (∀ e' ∈ N \ {e}, (otherLeaf ℓ, ⟨c + 1, hlt⟩) ∉ e') := by
  have hN : (stackedBookGraph 3 n).IsInducedMatching N := hM.mono_subset hsub
  obtain ⟨hℓ'0, _, _, _⟩ := otherLeaf_spec hℓ
  by_cases htouch : ∃ e ∈ N, (otherLeaf ℓ, ⟨c, hcn⟩) ∈ e
  · right; obtain ⟨e, heN, hij⟩ := htouch
    rcases mem_edge_at_min_col (hN.subset_edgeSet heN) (hmin e heN) rfl hij with
      ⟨_, _, he_vert⟩ | ⟨hlt, he_horiz⟩
    · exact False.elim (h0_not e heN (he_vert ▸ Sym2.mem_mk_left _ _))
    · refine ⟨hlt, e, heN, he_horiz,
        col_ge_succ_of_leaves (N := N \ {e}) hcn (fun e' he' ↦ hmin e' he'.1) hℓ
          (fun e' he' ↦ h0_not e' he'.1) (fun e' he' ↦ hℓ_not e' he'.1)
          (fun e' he' ↦ hN.not_mem_of_ne heN he'.1 (fun h ↦ he'.2 h.symm)
            (he_horiz ▸ Sym2.mem_mk_left _ _)),
        fun e' he' hmem ↦ hN.not_adj heN he'.1 (fun h ↦ he'.2 h.symm)
          (he_horiz ▸ Sym2.mem_mk_right _ _) hmem
          (stackedBookGraph_adj_left.mpr (finStarGraph_adj.mpr ⟨hℓ'0, Or.inr rfl⟩)),
        fun e' he' ↦ hN.not_mem_of_ne heN he'.1 (fun h ↦ he'.2 h.symm)
          (he_horiz ▸ Sym2.mem_mk_right _ _)⟩
  · exact Or.inl (col_ge_succ_of_leaves hcn hmin hℓ h0_not hℓ_not fun e he hm ↦ htouch ⟨e, he, hm⟩)

private lemma four_mul_ncard_tail_le {n c : ℕ}
    (ih : ∀ m < n, 4 * (stackedBookGraph 3 m).inducedMatchingNumber ≤ 3 * m + 2)
    (hc_pos : 1 ≤ c) (hcn : c ≤ n) {N : Set (Sym2 (Fin 3 × Fin n))}
    (hN : (stackedBookGraph 3 n).IsInducedMatching N) (hcol : ∀ e ∈ N, ∀ x ∈ e, c ≤ x.2.val) :
    4 * N.ncard ≤ 3 * (n - c) + 2 := by
  let f := columnSliceEmbedding 3 (k := n - c) (n := n) c (by omega)
  have hrange : ∀ e ∈ N, ∀ x ∈ e, x ∈ Set.range f := fun e he x hx ↦ by
    have hxc := hcol e he x hx; have hxn := x.2.isLt
    refine ⟨(x.1, ⟨x.2.val - c, by omega⟩), ?_⟩
    rw [columnSliceEmbedding_apply]; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  have hle := ncard_le_inducedMatchingNumber_of_subset_range f hN hrange
  have hih := ih (n - c) (by omega); omega

private lemma close_step1 {n c : ℕ}
    (ih : ∀ m < n, 4 * (stackedBookGraph 3 m).inducedMatchingNumber ≤ 3 * m + 2)
    (hc : c = 1 ∧ n = 1 ∨ 2 ≤ c) (hcn : c ≤ n) {M : Set (Sym2 (Fin 3 × Fin n))}
    (hM : (stackedBookGraph 3 n).IsInducedMatching M) {e₀ : Sym2 (Fin 3 × Fin n)} (he₀ : e₀ ∈ M)
    (hcol : ∀ e ∈ M \ {e₀}, ∀ x ∈ e, c ≤ x.2.val) : 4 * M.ncard ≤ 3 * n + 2 := by
  have ht := four_mul_ncard_tail_le ih (by omega) hcn (hM.mono_subset Set.sdiff_subset) hcol
  have hs := ncard_le_add_one_of_diff he₀; omega

private lemma close_step2 {n c : ℕ}
    (ih : ∀ m < n, 4 * (stackedBookGraph 3 m).inducedMatchingNumber ≤ 3 * m + 2)
    (hc : c = 2 ∧ n = 2 ∨ 3 ≤ c) (hcn : c ≤ n) {M : Set (Sym2 (Fin 3 × Fin n))}
    (hM : (stackedBookGraph 3 n).IsInducedMatching M) {e₀ e₁ : Sym2 (Fin 3 × Fin n)}
    (he₀ : e₀ ∈ M) (he₁ : e₁ ∈ M \ {e₀}) (hcol : ∀ e ∈ (M \ {e₀}) \ {e₁}, ∀ x ∈ e, c ≤ x.2.val) :
    4 * M.ncard ≤ 3 * n + 2 := by
  have ht := four_mul_ncard_tail_le ih (by omega) hcn
    (hM.mono_subset (Set.sdiff_subset.trans Set.sdiff_subset)) hcol
  have hs1 := ncard_le_add_one_of_diff he₀; have hs2 := ncard_le_add_one_of_diff he₁; omega

private lemma close_step3 {n : ℕ}
    (ih : ∀ m < n, 4 * (stackedBookGraph 3 m).inducedMatchingNumber ≤ 3 * m + 2) (hn4 : 4 ≤ n)
    {M : Set (Sym2 (Fin 3 × Fin n))} (hM : (stackedBookGraph 3 n).IsInducedMatching M)
    {e₀ e₁ e₂ : Sym2 (Fin 3 × Fin n)} (he₀ : e₀ ∈ M) (he₁ : e₁ ∈ M \ {e₀})
    (he₂ : e₂ ∈ (M \ {e₀}) \ {e₁}) (hcol : ∀ e ∈ ((M \ {e₀}) \ {e₁}) \ {e₂}, ∀ x ∈ e, 4 ≤ x.2.val) :
    4 * M.ncard ≤ 3 * n + 2 := by
  have ht := four_mul_ncard_tail_le ih (by omega) hn4
    (hM.mono_subset (Set.sdiff_subset.trans (Set.sdiff_subset.trans Set.sdiff_subset))) hcol
  have hs1 := ncard_le_add_one_of_diff he₀; have hs2 := ncard_le_add_one_of_diff he₁
  have hs3 := ncard_le_add_one_of_diff he₂; omega

private lemma leaf_col0_horiz {n : ℕ} (hn1 : 1 ≤ n) {M : Set (Sym2 (Fin 3 × Fin n))}
    (hM : (stackedBookGraph 3 n).IsInducedMatching M)
    (h0_unsat : ∀ e ∈ M, ((0 : Fin 3), ⟨0, hn1⟩) ∉ e)
    {i : Fin 3} {e : Sym2 (Fin 3 × Fin n)} (he : e ∈ M) (hm : (i, ⟨0, hn1⟩) ∈ e) :
    ∃ hlt1 : 1 < n, e = s((i, ⟨0, hn1⟩), (i, ⟨1, hlt1⟩)) :=
  (mem_edge_at_min_col (hM.subset_edgeSet he) (fun _ _ ↦ Nat.zero_le _) rfl hm).resolve_left
    fun ⟨_, _, hv⟩ ↦ h0_unsat e he (hv ▸ Sym2.mem_mk_left _ _)

private lemma leaf_only_col0_bound {n : ℕ} (hn1 : 1 ≤ n)
    (ih : ∀ m < n, 4 * (stackedBookGraph 3 m).inducedMatchingNumber ≤ 3 * m + 2)
    {M : Set (Sym2 (Fin 3 × Fin n))} (hM : (stackedBookGraph 3 n).IsInducedMatching M)
    {ℓ : Fin 3} (hℓ : ℓ ≠ 0) {e₀ : Sym2 (Fin 3 × Fin n)} (he₀ : e₀ ∈ M)
    (hmℓ : (ℓ, ⟨0, hn1⟩) ∈ e₀) (h0_unsat : ∀ e ∈ M, ((0 : Fin 3), ⟨0, hn1⟩) ∉ e)
    (hℓ'_unsat : ∀ e ∈ M, (otherLeaf ℓ, ⟨0, hn1⟩) ∉ e) : 4 * M.ncard ≤ 3 * n + 2 := by
  obtain ⟨hlt1, he₀_eq⟩ := leaf_col0_horiz hn1 hM h0_unsat he₀ hmℓ
  have hM₁_min := col_ge_succ_of_leaves (N := M \ {e₀}) hn1 (fun _ _ _ _ ↦ Nat.zero_le _) hℓ
    (fun e he ↦ h0_unsat e he.1) (fun e he ↦ hM.not_mem_of_ne he₀ he.1 (fun h ↦ he.2 h.symm) hmℓ)
    (fun e he ↦ hℓ'_unsat e he.1)
  have h01_not : ∀ e ∈ M \ {e₀}, ((0 : Fin 3), ⟨1, hlt1⟩) ∉ e := fun e he hmem ↦
    hM.not_adj he₀ he.1 (fun h ↦ he.2 h.symm) (he₀_eq ▸ Sym2.mem_mk_right _ _) hmem
      (stackedBookGraph_adj_left.mpr (finStarGraph_adj.mpr ⟨hℓ, Or.inr rfl⟩))
  have hℓ1_not : ∀ e ∈ M \ {e₀}, (ℓ, ⟨1, hlt1⟩) ∉ e := fun e he ↦
    hM.not_mem_of_ne he₀ he.1 (fun h ↦ he.2 h.symm) (he₀_eq ▸ Sym2.mem_mk_right _ _)
  rcases singleLeafCol_step hlt1 hM Set.sdiff_subset hM₁_min hℓ h01_not hℓ1_not with
    hcol2 | ⟨hlt2, e₁, he₁, _, hM₂_min, h02_not, hℓ'2_not⟩
  · exact close_step1 ih (Or.inr (by omega)) (by omega) hM he₀ hcol2
  · have hsub2 : (M \ {e₀}) \ {e₁} ⊆ M := Set.sdiff_subset.trans Set.sdiff_subset
    exact close_step2 ih (Or.inr (by omega)) (by omega) hM he₀ he₁
      (col_ge_succ_of_leaves (N := (M \ {e₀}) \ {e₁}) hlt2 hM₂_min hℓ h02_not
        (fun _ ↦ horiz_next_notMem hlt2 _ hM hsub2 he₀ (fun h ↦ h.1.2 rfl)
          (he₀_eq ▸ Sym2.mem_mk_right _ _)) hℓ'2_not)

private lemma four_mul_inducedMatchingNumber_stackedBookThree_le (n : ℕ) :
    4 * (stackedBookGraph 3 n).inducedMatchingNumber ≤ 3 * n + 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      rw [show stackedBookGraph 3 0 = ⊥ from SimpleGraph.ext (funext fun x ↦ Fin.elim0 x.2),
        SimpleGraph.inducedMatchingNumber_bot]; omega
    have hn1 : 1 ≤ n := by omega
    obtain ⟨M, hcard, hM⟩ :=
      SimpleGraph.exists_isInducedMatching_ncard_eq_inducedMatchingNumber (stackedBookGraph 3 n)
    rw [← hcard]
    by_cases h0 : ∃ e₀ ∈ M, ((0 : Fin 3), ⟨0, hn1⟩) ∈ e₀
    · obtain ⟨e₀, he₀, h0_mem⟩ := h0
      let M₁ := M \ {e₀}
      have hM₁_min := col_ge_succ_of_notMem (N := M₁) hn1 (fun _ _ _ _ ↦ Nat.zero_le _)
        (center_col_notMem hM (Set.sdiff_subset (t := {e₀})) he₀ (fun h ↦ h.2 rfl) h0_mem)
      rcases mem_edge_at_min_col (hM.subset_edgeSet he₀) (fun _ _ ↦ Nat.zero_le _) rfl h0_mem with
        ⟨ℓ, hℓ, he₀_vert⟩ | ⟨hlt1, he₀_horiz⟩
      · by_cases hn2 : 2 ≤ n
        · rcases singleLeafCol_step (by omega) hM Set.sdiff_subset hM₁_min hℓ
            (fun _ ↦ horiz_next_notMem (by omega) M₁ hM Set.sdiff_subset he₀ (fun h ↦ h.2 rfl)
              h0_mem)
            (fun _ ↦ horiz_next_notMem (by omega) M₁ hM Set.sdiff_subset he₀ (fun h ↦ h.2 rfl)
              (he₀_vert ▸ Sym2.mem_mk_right _ _)) with
            hcol2 | ⟨hlt2, e₁, he₁, he₁_eq, hM₂_min, h02_not, hℓ'2_not⟩
          · exact close_step1 ih (Or.inr le_rfl) hn2 hM he₀ hcol2
          · obtain ⟨hℓ'0, _, hℓ''_eq, _⟩ := otherLeaf_spec hℓ
            let M₂ := M₁ \ {e₁}
            have hsub2 : M₂ ⊆ M := Set.sdiff_subset.trans Set.sdiff_subset
            rcases singleLeafCol_step hlt2 hM hsub2 hM₂_min hℓ'0 h02_not hℓ'2_not with
              hcol3 | ⟨hlt3, e₂, he₂, _, hM₃_min, h03_not, hℓ''3_not⟩
            · exact close_step2 ih (Or.inr le_rfl) (by omega) hM he₀ he₁ hcol3
            · rw [hℓ''_eq] at hℓ''3_not
              have hsub3 : M₂ \ {e₂} ⊆ M := Set.sdiff_subset.trans hsub2
              exact close_step3 ih (by omega) hM he₀ he₁ he₂
                (col_ge_succ_of_leaves (N := M₂ \ {e₂}) hlt3 hM₃_min hℓ h03_not hℓ''3_not
                  (fun _ ↦ horiz_next_notMem hlt3 _ hM hsub3 he₁.1 (fun h ↦ h.1.2 rfl)
                    (he₁_eq ▸ Sym2.mem_mk_right _ _)))
        · exact close_step1 ih (Or.inl ⟨rfl, by omega⟩) hn1 hM he₀ hM₁_min
      · exact close_step1 ih (Or.inr le_rfl) (by omega) hM he₀
          (col_ge_succ_of_notMem (N := M₁) hlt1 hM₁_min (center_col_notMem hM
            (Set.sdiff_subset (t := {e₀})) he₀ (fun h ↦ h.2 rfl)
            (he₀_horiz ▸ Sym2.mem_mk_right _ _)))
    · have h0_unsat : ∀ e ∈ M, ((0 : Fin 3), ⟨0, hn1⟩) ∉ e := fun e he hm ↦ h0 ⟨e, he, hm⟩
      by_cases h1 : ∃ e ∈ M, ((1 : Fin 3), ⟨0, hn1⟩) ∈ e <;>
        by_cases h2 : ∃ e ∈ M, ((2 : Fin 3), ⟨0, hn1⟩) ∈ e
      · obtain ⟨e₀, he₀, hm1⟩ := h1; obtain ⟨e₁, he₁, hm2⟩ := h2
        obtain ⟨hlt1, he₀_eq⟩ := leaf_col0_horiz hn1 hM h0_unsat he₀ hm1
        obtain ⟨_, he₁_eq⟩ := leaf_col0_horiz hn1 hM h0_unsat he₁ hm2
        have hne01 : e₀ ≠ e₁ := fun hEq ↦ by
          rcases Sym2.mem_iff.mp (he₁_eq ▸ hEq ▸ hm1) with h | h <;>
            (have hf := congrArg Prod.fst h; dsimp at hf; exact absurd hf (by decide))
        have he₁_diff : e₁ ∈ M \ {e₀} := ⟨he₁, fun h ↦ hne01 (Set.mem_singleton_iff.mp h).symm⟩
        let M₂ := (M \ {e₀}) \ {e₁}
        have hsub2 : M₂ ⊆ M := Set.sdiff_subset.trans Set.sdiff_subset
        have hM₂_col1 := col_ge_succ_of_leaves (N := M₂) hn1 (fun _ _ _ _ ↦ Nat.zero_le _)
          (ℓ := 1) (by decide) (fun e he ↦ h0_unsat e (hsub2 he))
          (fun e he ↦ hM.not_mem_of_ne he₀ (hsub2 he) (fun h ↦ he.1.2 h.symm) hm1)
          (fun e he ↦ hM.not_mem_of_ne he₁ (hsub2 he) (fun h ↦ he.2 h.symm) hm2)
        have hM₂_col2 := col_ge_succ_of_leaves (N := M₂) hlt1 hM₂_col1 (ℓ := 1) (by decide)
          (fun e he hmem ↦ hM.not_adj he₀ (hsub2 he) (fun h ↦ he.1.2 h.symm)
            (he₀_eq ▸ Sym2.mem_mk_right _ _) hmem
            (stackedBookGraph_adj_left.mpr (finStarGraph_adj.mpr ⟨by decide, Or.inr rfl⟩)))
          (fun e he ↦ hM.not_mem_of_ne he₀ (hsub2 he) (fun h ↦ he.1.2 h.symm)
            (he₀_eq ▸ Sym2.mem_mk_right _ _))
          (fun e he ↦ hM.not_mem_of_ne he₁ (hsub2 he) (fun h ↦ he.2 h.symm)
            (he₁_eq ▸ Sym2.mem_mk_right _ _))
        by_cases hn3 : 3 ≤ n
        · have h12_not : ∀ e ∈ M₂, ((1 : Fin 3), ⟨2, by omega⟩) ∉ e := fun _ ↦
            horiz_next_notMem (by omega) _ hM hsub2 he₀ (fun h ↦ h.1.2 rfl)
              (he₀_eq ▸ Sym2.mem_mk_right _ _)
          have h22_not : ∀ e ∈ M₂, ((2 : Fin 3), ⟨2, by omega⟩) ∉ e := fun _ ↦
            horiz_next_notMem (by omega) _ hM hsub2 he₁ (fun h ↦ h.2 rfl)
              (he₁_eq ▸ Sym2.mem_mk_right _ _)
          by_cases h02 : ∃ e₂ ∈ M₂, ((0 : Fin 3), ⟨2, by omega⟩) ∈ e₂
          · obtain ⟨e₂, he₂, hm02⟩ := h02
            rcases mem_edge_at_min_col ((hM.mono_subset hsub2).subset_edgeSet he₂)
                (hM₂_col2 e₂ he₂) rfl hm02 with ⟨ℓ₀, hℓ₀, he₂_vert⟩ | ⟨hlt3, he₂_horiz⟩
            · exfalso
              rcases (otherLeaf_spec (ℓ := 1) (by decide)).2.2.2 ℓ₀ with rfl | rfl | rfl
              · exact hℓ₀ rfl
              · exact h12_not e₂ he₂ (he₂_vert ▸ Sym2.mem_mk_right _ _)
              · exact h22_not e₂ he₂ (he₂_vert ▸ Sym2.mem_mk_right _ _)
            · have hsub3 : M₂ \ {e₂} ⊆ M := Set.sdiff_subset.trans hsub2
              have hM₃_col3 := col_ge_succ_of_notMem (N := M₂ \ {e₂}) (by omega)
                (fun e' he' ↦ hM₂_col2 e' he'.1)
                (center_col_notMem hM hsub3 (hsub2 he₂) (fun h ↦ h.2 rfl) hm02)
              exact close_step3 ih (by omega) hM he₀ he₁_diff he₂
                (col_ge_succ_of_notMem (N := M₂ \ {e₂}) hlt3 hM₃_col3 (center_col_notMem hM hsub3
                  (hsub2 he₂) (fun h ↦ h.2 rfl) (he₂_horiz ▸ Sym2.mem_mk_right _ _)))
          · exact close_step2 ih (Or.inr le_rfl) hn3 hM he₀ he₁_diff
              (col_ge_succ_of_leaves (by omega) hM₂_col2 (ℓ := 1) (by decide)
                (fun e he hm ↦ h02 ⟨e, he, hm⟩) h12_not h22_not)
        · exact close_step2 ih (Or.inl ⟨rfl, by omega⟩) (by omega) hM he₀ he₁_diff hM₂_col2
      · obtain ⟨e₀, he₀, hm1⟩ := h1
        exact leaf_only_col0_bound hn1 ih hM (by decide) he₀ hm1 h0_unsat
          fun e he hm ↦ h2 ⟨e, he, hm⟩
      · obtain ⟨e₀, he₀, hm2⟩ := h2
        exact leaf_only_col0_bound hn1 ih hM (by decide) he₀ hm2 h0_unsat
          fun e he hm ↦ h1 ⟨e, he, hm⟩
      · have hcol1 := col_ge_succ_of_leaves hn1 (fun _ _ _ _ ↦ Nat.zero_le _) (ℓ := 1) (by decide)
          h0_unsat (fun e he hm ↦ h1 ⟨e, he, hm⟩) (fun e he hm ↦ h2 ⟨e, he, hm⟩)
        exact (four_mul_ncard_tail_le ih (by omega) hn1 hM hcol1).trans (by omega)

private def stackedBookThreeModFourTwoEdge (k : ℕ) :
    (Fin (k + 1) ⊕ Fin (k + 1)) ⊕ Fin k → Sym2 (Fin 3 × Fin (4 * k + 2))
  | Sum.inl (Sum.inl t) => s((1, ⟨4 * t.val, by omega⟩), (1, ⟨4 * t.val + 1, by omega⟩))
  | Sum.inl (Sum.inr t) => s((2, ⟨4 * t.val, by omega⟩), (2, ⟨4 * t.val + 1, by omega⟩))
  | Sum.inr t => s((0, ⟨4 * t.val + 2, by omega⟩), (0, ⟨4 * t.val + 3, by omega⟩))

private lemma stackedBookThree_lower_mod_four_two (k : ℕ) :
    3 * k + 2 ≤ (stackedBookGraph 3 (4 * k + 2)).inducedMatchingNumber := by
  let φ := stackedBookThreeModFourTwoEdge k
  have hsep : ∀ x y : (Fin (k + 1) ⊕ Fin (k + 1)) ⊕ Fin k, x ≠ y →
      ∀ u ∈ φ x, ∀ v ∈ φ y, u ≠ v ∧ ¬ (stackedBookGraph 3 (4 * k + 2)).Adj u v := by
    intro x y hxy u hu v hv
    rcases x with (t₁ | t₁) | t₁ <;> rcases y with (t₂ | t₂) | t₂ <;>
      simp only [φ, stackedBookThreeModFourTwoEdge, Sym2.mem_iff] at hu hv
    case inl.inl.inl.inl =>
      have ht : t₁.val ≠ t₂.val := fun h ↦ hxy (congrArg (Sum.inl ∘ Sum.inl) (Fin.ext h))
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        simp only [ne_eq, Prod.mk.injEq, true_and, Fin.ext_iff, stackedBookGraph_adj] <;> omega
    case inl.inr.inl.inr =>
      have ht : t₁.val ≠ t₂.val := fun h ↦ hxy (congrArg (Sum.inl ∘ Sum.inr) (Fin.ext h))
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        simp only [ne_eq, Prod.mk.injEq, true_and, Fin.ext_iff, stackedBookGraph_adj] <;> omega
    case inr.inr =>
      have ht : t₁.val ≠ t₂.val := fun h ↦ hxy (congrArg Sum.inr (Fin.ext h))
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        simp only [ne_eq, Prod.mk.injEq, true_and, Fin.ext_iff, stackedBookGraph_adj] <;> omega
    all_goals
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | (simp [stackedBookGraph_adj]; done) | (simp [stackedBookGraph_adj]; omega)
  have hinj : Function.Injective φ := fun x y hEq ↦ by
    by_contra hne
    induction h : φ x using Sym2.ind with
    | _ u v =>
      exact (hsep x y hne u (h ▸ Sym2.mem_mk_left u v) u (hEq ▸ h ▸ Sym2.mem_mk_left u v)).1 rfl
  have hM : (stackedBookGraph 3 (4 * k + 2)).IsInducedMatching (Set.range φ) :=
    SimpleGraph.isInducedMatching_iff.mpr ⟨by
      rintro _ ⟨(t | t) | t, rfl⟩ <;> exact stackedBookGraph_adj.mpr (Or.inr ⟨Or.inl rfl, rfl⟩),
      by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne u hu v hv
         exact hsep x y (fun h ↦ hne (congrArg φ h)) u hu v hv⟩
  have hcard : (Set.range φ).ncard = 3 * k + 2 := by
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]; simp [Fintype.card_sum]; omega
  exact hcard ▸ hM.ncard_le_inducedMatchingNumber

private def stackedBookBufferSumEmb {a b n : ℕ} (h : a + 1 + b ≤ n) :
    stackedBookGraph 3 a ⊕g stackedBookGraph 3 b ↪g stackedBookGraph 3 n where
  toFun | Sum.inl x => (x.1, ⟨x.2.val, by omega⟩) | Sum.inr y => (y.1, ⟨a + 1 + y.2.val, by omega⟩)
  inj' u v hEq := by
    rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂ <;>
      simp only [Prod.mk.injEq, Fin.ext_iff] at hEq
    · exact congrArg Sum.inl (Prod.ext (Fin.ext hEq.1) (Fin.ext hEq.2))
    · have := x₁.2.isLt; omega
    · have := x₂.2.isLt; omega
    · exact congrArg Sum.inr (Prod.ext (Fin.ext hEq.1) (Fin.ext (by omega)))
  map_rel_iff' {u v} := by
    rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂
    · change (stackedBookGraph 3 n).Adj (x₁.1, ⟨x₁.2.val, _⟩) (x₂.1, ⟨x₂.2.val, _⟩) ↔ _
      simp only [SimpleGraph.sum_adj, stackedBookGraph_adj, Fin.ext_iff]
    · change (stackedBookGraph 3 n).Adj (x₁.1, ⟨x₁.2.val, _⟩) (y₂.1, ⟨a + 1 + y₂.2.val, _⟩) ↔ _
      simp only [SimpleGraph.sum_adj, iff_false, stackedBookGraph_adj, Fin.ext_iff]
      have := x₁.2.isLt; omega
    · change (stackedBookGraph 3 n).Adj (y₁.1, ⟨a + 1 + y₁.2.val, _⟩) (x₂.1, ⟨x₂.2.val, _⟩) ↔ _
      simp only [SimpleGraph.sum_adj, iff_false, stackedBookGraph_adj, Fin.ext_iff]
      have := x₂.2.isLt; omega
    · change (stackedBookGraph 3 n).Adj (y₁.1, ⟨a + 1 + y₁.2.val, _⟩)
        (y₂.1, ⟨a + 1 + y₂.2.val, _⟩) ↔ _
      simp only [SimpleGraph.sum_adj, stackedBookGraph_adj, Fin.ext_iff]
      refine ⟨?_, ?_⟩ <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
        first | exact Or.inl ⟨h1, by omega⟩ | exact Or.inr ⟨by omega, h2⟩

private lemma stackedBookThree_one_ge_one : 1 ≤ (stackedBookGraph 3 1).inducedMatchingNumber := by
  have hadj : (stackedBookGraph 3 1).Adj (0, 0) (1, 0) :=
    stackedBookGraph_adj_left.mpr (finStarGraph_adj.mpr ⟨by decide, Or.inl rfl⟩)
  simpa using ((SimpleGraph.isInducedMatching_singleton_iff (G := stackedBookGraph 3 1)
    (e := s((0, 0), (1, 0)))).mpr hadj).ncard_le_inducedMatchingNumber

private lemma stackedBookThree_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    (3 * n + 2) / 4 ≤ (stackedBookGraph 3 n).inducedMatchingNumber := by
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h0 | h1 | h2 | h3
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * (k + 1) := ⟨n / 4 - 1, by omega⟩
    have hsum := (stackedBookBufferSumEmb (a := 4 * k + 2) (b := 1) (n := 4 * (k + 1))
      (by omega)).inducedMatchingNumber_le
    rw [SimpleGraph.inducedMatchingNumber_sum] at hsum
    have ha := stackedBookThree_lower_mod_four_two k; have hb := stackedBookThree_one_ge_one; omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
    rcases k with _ | k'
    · simpa using stackedBookThree_one_ge_one
    · have hsum := (stackedBookBufferSumEmb (a := 2) (b := 4 * k' + 2) (n := 4 * (k' + 1) + 1)
        (by omega)).inducedMatchingNumber_le
      rw [SimpleGraph.inducedMatchingNumber_sum] at hsum
      have ha : 2 ≤ (stackedBookGraph 3 2).inducedMatchingNumber :=
        stackedBookThree_lower_mod_four_two 0
      have hb := stackedBookThree_lower_mod_four_two k'; omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
    have ha := stackedBookThree_lower_mod_four_two k; omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    have hslice := (columnSliceEmbedding 3 (k := 4 * k + 2) (n := 4 * k + 3) 0
      (by omega)).inducedMatchingNumber_le
    have ha := stackedBookThree_lower_mod_four_two k; omega

/-- For every `n ≥ 1`, `pathGraph 3 □ pathGraph n` has induced matching number `(3 * n + 2) / 4`. -/
theorem inducedMatchingNumber_pathGraph_three_boxProd_nat {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.pathGraph 3 □ SimpleGraph.pathGraph n).inducedMatchingNumber =
      (3 * n + 2) / 4 := by
  rw [← (stackedBookThreeIsoGrid n).inducedMatchingNumber_eq]
  refine le_antisymm ?_ (stackedBookThree_lower_bound hn)
  have h4 := four_mul_inducedMatchingNumber_stackedBookThree_le n; omega

/-- On `pathGraph 3 □ pathGraph 5`, the induced matching number is `4 ≠ 3 * (5 - 1) / 4`. -/
theorem thm3_unrepaired_counterexample :
    (SimpleGraph.pathGraph 3 □ SimpleGraph.pathGraph 5).inducedMatchingNumber = 4 ∧
      (SimpleGraph.pathGraph 3 □ SimpleGraph.pathGraph 5).inducedMatchingNumber ≠
        3 * (5 - 1) / 4 := by
  rw [inducedMatchingNumber_pathGraph_three_boxProd_nat (by omega)]; decide

/-- For every even `n`, `pathGraph 3 □ pathGraph n` has induced matching number `⌈3 * n / 4⌉₊`. -/
theorem inducedMatchingNumber_pathGraph_three_boxProd_even {n : ℕ} (heven : Even n) :
    (SimpleGraph.pathGraph 3 □ SimpleGraph.pathGraph n).inducedMatchingNumber =
      ⌈(3 * (n : ℚ)) / 4⌉₊ := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [show SimpleGraph.pathGraph 3 □ SimpleGraph.pathGraph 0 = ⊥ from
      SimpleGraph.ext (funext fun x ↦ Fin.elim0 x.2), SimpleGraph.inducedMatchingNumber_bot]; simp
  · rw [inducedMatchingNumber_pathGraph_three_boxProd_nat (by omega)]
    have hcast : (3 * (n : ℚ)) / 4 = ((3 * n : ℕ) : ℚ) / 4 := by push_cast; rfl
    rw [hcast, natCeil_div_four (3 * n)]; rcases heven with ⟨m, rfl⟩; omega

/-- For `n = 4 * k + 1`, `im(pathGraph 3 □ pathGraph n) = 3 * (n - 1) / 4 + 1`. -/
theorem inducedMatchingNumber_pathGraph_three_boxProd_mod_four_eq_one {n k : ℕ}
    (hn : n = 4 * k + 1) :
    (SimpleGraph.pathGraph 3 □ SimpleGraph.pathGraph n).inducedMatchingNumber =
      3 * (n - 1) / 4 + 1 := by
  rw [inducedMatchingNumber_pathGraph_three_boxProd_nat (by omega)]; omega

/-- For `n = 4 * k + 3`, `im(pathGraph 3 □ pathGraph n) = (3 * (n - 1) + 2) / 4`. -/
theorem inducedMatchingNumber_pathGraph_three_boxProd_mod_four_eq_three {n k : ℕ}
    (hn : n = 4 * k + 3) :
    (SimpleGraph.pathGraph 3 □ SimpleGraph.pathGraph n).inducedMatchingNumber =
      (3 * (n - 1) + 2) / 4 := by
  rw [inducedMatchingNumber_pathGraph_three_boxProd_nat (by omega)]; omega

/-- Complete residue-class evaluation of `im(pathGraph 3 □ pathGraph n)` for `n ≥ 1`. -/
theorem inducedMatchingNumber_pathGraph_three_boxProd {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.pathGraph 3 □ SimpleGraph.pathGraph n).inducedMatchingNumber =
      if Even n then ⌈(3 * (n : ℚ)) / 4⌉₊ else if n % 4 = 1 then 3 * (n - 1) / 4 + 1
      else (3 * (n - 1) + 2) / 4 := by
  rw [inducedMatchingNumber_pathGraph_three_boxProd_nat hn]
  split_ifs with heven hmod
  · have hcast : (3 * (n : ℚ)) / 4 = ((3 * n : ℕ) : ℚ) / 4 := by push_cast; rfl
    rw [hcast, natCeil_div_four (3 * n)]; rcases heven with ⟨m, rfl⟩; omega
  · omega
  · rw [Nat.even_iff] at heven; omega

/-! ### 4. Star Graph `S_m` -/

/-- On any finite vertex type `V` with `∃ v, v ≠ r`, `starGraph r` has induced matching number
`1`. -/
theorem inducedMatchingNumber_starGraph {V : Type*} [Finite V] (r : V) (h : ∃ v : V, v ≠ r) :
    (SimpleGraph.starGraph r).inducedMatchingNumber = 1 := by
  apply le_antisymm
  · rw [SimpleGraph.inducedMatchingNumber_le_iff]; intro M hM
    have hr : ∀ e ∈ M, r ∈ e := fun e ↦ Sym2.ind (fun u v he ↦ by
      rcases (SimpleGraph.starGraph_adj.mp (hM.subset_edgeSet he)).2 with rfl | rfl
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_right _ _) e
    by_contra! hgt
    obtain ⟨S, hSsub, hScard⟩ := Set.exists_subset_card_eq (by omega : 2 ≤ M.ncard)
    obtain ⟨e₁, e₂, hne, rfl⟩ := Set.ncard_eq_two.mp hScard
    have he₁ := hSsub (Set.mem_insert _ _)
    have he₂ := hSsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact hM.not_mem_of_ne he₁ he₂ hne (hr e₁ he₁) (hr e₂ he₂)
  · rcases h with ⟨v, hvr⟩
    simpa using ((SimpleGraph.isInducedMatching_singleton_iff (G := SimpleGraph.starGraph r)
      (e := s(r, v))).mpr
      (SimpleGraph.starGraph_center_adj hvr.symm)).ncard_le_inducedMatchingNumber

/-- For every `m ≥ 2`, `finStarGraph m` has induced matching number `1`. -/
theorem inducedMatchingNumber_finStarGraph {m : ℕ} (hm : 2 ≤ m) :
    (finStarGraph m).inducedMatchingNumber = 1 := by
  rw [finStarGraph_eq_starGraph_of_pos (by omega)]
  exact inducedMatchingNumber_starGraph (⟨0, by omega⟩ : Fin m)
    ⟨(⟨1, by omega⟩ : Fin m), by simp⟩

end Papers.arxiv_2209_10855
