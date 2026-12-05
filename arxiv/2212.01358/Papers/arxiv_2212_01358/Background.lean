module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani, "Regarding Equitable
   Colorability Defect of Hypergraphs", arXiv:2212.01358 (v1), https://arxiv.org/abs/2212.01358.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.GeneralizedKneser

import PaperLib.Combinatorics.Hypergraph.EquitableDefect

/-!
# Section 1 Background and the Azarpendar–Jafari Inequality (`arXiv:2212.01358v1`)

This module formalizes Section 1 (including Theorem 1) and the Section 3 monotonicity observation
of Saeed Shaebani's paper *Regarding Equitable Colorability Defect of Hypergraphs*
(`arXiv:2212.01358v1`, `Regard.tex`) under standard Lean axioms:

1. **Elementary Kneser upper bounds and classical chromatic evaluations**: direct coloring upper
   bounds for `KG^r(K_n^k, 0)` and `KG^2(K_{2n+k}^n, 0)` together with Lovász's theorem and the
   Alon–Frankl–Lovász formula via `Hypergraph.chromaticNumber_kneserHypergraph_completeUniform`.
2. **Classical and equitable defect lower bounds (`s = 0`)**: Dolnikov–Kříž's lower bound, the
   exact `0`-th `r`-colorability defect of complete uniform hypergraphs, and the Abyazi
   Sani–Alishahi equitable bound via `Hypergraph.ceil_colorabilityDefect_div_le_chromaticNumber`
   and `Hypergraph.ceil_equitableColorabilityDefect_div_le_chromaticNumber`.
3. **Defect comparisons and monotonicity chains**: `cd^r(H, x) ≤ ecd^r(H, x)` and monotonicity of
   both `cd^r(H, ·)` and `ecd^r(H, ·)` on `{0, ..., s}`.
4. **Unconditional proof of the Azarpendar–Jafari `⌊s / 2⌋` inequality**: proves Theorem 1 of the
   paper (`azarpendar_jafari_lower_bound`), the weaker `cd^r` `⌊s / 2⌋` inequality
   (`azarpendar_jafari_cd_lower_bound`), and their extensions to every threshold `x ≤ ⌊s / 2⌋`
   (`azarpendar_jafari_lower_bound_le_half`, `azarpendar_jafari_cd_lower_bound_le_half`) under
   standard Lean axioms by reducing `(H, s, ⌊s / 2⌋)` to Abyazi Sani–Alishahi at `s = 0` on the
   hypergraph of `(⌊s / 2⌋)`-codimension subedges of `H`.

## Main declarations

- `Papers.arxiv_2212_01358.completeUniform_kneserHypergraph_chromaticNumber_le`,
  `Papers.arxiv_2212_01358.completeKneser_chromaticNumber_le`,
  `Papers.arxiv_2212_01358.alon_frankl_lovasz_chromaticNumber`,
  `Papers.arxiv_2212_01358.lovasz_kneser_chromaticNumber`: Kneser upper bounds and exact formulas.
- `Papers.arxiv_2212_01358.dolnikov_kriz_lower_bound`,
  `Papers.arxiv_2212_01358.completeKneser_colorabilityDefect_two`,
  `Papers.arxiv_2212_01358.completeUniform_colorabilityDefect`,
  `Papers.arxiv_2212_01358.dolnikov_kriz_completeUniform_le`,
  `Papers.arxiv_2212_01358.abyazi_sani_alishahi_lower_bound`: `s = 0` defect bounds and complete
  hypergraph defect evaluations.
- `Papers.arxiv_2212_01358.genColorabilityDefect_le_equitable`,
  `Papers.arxiv_2212_01358.ceil_genColorabilityDefect_div_le_ceil_equitable`,
  `Papers.arxiv_2212_01358.genEquitableColorabilityDefect_monotone_chain`,
  `Papers.arxiv_2212_01358.genColorabilityDefect_monotone_chain`: defect comparison and
  monotonicity chains.
- `Papers.arxiv_2212_01358.azarpendar_jafari_lower_bound`,
  `Papers.arxiv_2212_01358.azarpendar_jafari_cd_lower_bound`,
  `Papers.arxiv_2212_01358.azarpendar_jafari_lower_bound_le_half`,
  `Papers.arxiv_2212_01358.azarpendar_jafari_cd_lower_bound_le_half`: unconditional
  Azarpendar–Jafari `⌊s / 2⌋` and `x ≤ ⌊s / 2⌋` lower bounds.

## Source correspondence

- `Regard.tex` lines 207–216: `completeKneser_chromaticNumber_le`,
  `completeUniform_kneserHypergraph_chromaticNumber_le`, `lovasz_kneser_chromaticNumber`,
  `alon_frankl_lovasz_chromaticNumber`.
- `Regard.tex` lines 227–248: `dolnikov_kriz_lower_bound`,
  `completeKneser_colorabilityDefect_two`, `completeUniform_colorabilityDefect`,
  `dolnikov_kriz_completeUniform_le`, `abyazi_sani_alishahi_lower_bound`.
- `Regard.tex` lines 176–177, 244, 250–254 (Theorem 1), 262–284, 400–413:
  `genColorabilityDefect_le_equitable`, `ceil_genColorabilityDefect_div_le_ceil_equitable`,
  `genEquitableColorabilityDefect_monotone_chain`, `genColorabilityDefect_monotone_chain`,
  `azarpendar_jafari_lower_bound`, `azarpendar_jafari_cd_lower_bound`,
  `azarpendar_jafari_lower_bound_le_half`, `azarpendar_jafari_cd_lower_bound_le_half`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_01358

open Hypergraph
open scoped Finset Function Hypergraph

private lemma ceil_div_sub_one_le_iff {d r k : ℕ} (hr : 2 ≤ r) :
    ⌈(d : ℚ) / ((r : ℚ) - 1)⌉₊ ≤ k ↔ d ≤ (r - 1) * k := by
  have hrpos : (0 : ℚ) < (r : ℚ) - 1 := by
    exact_mod_cast (show (0 : ℤ) < (r : ℤ) - 1 by omega)
  rw [Nat.ceil_le, div_le_iff₀ hrpos]
  have hcast : (((r - 1) * k : ℕ) : ℚ) = (k : ℚ) * ((r : ℚ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, mul_comm]
  rw [← hcast, Nat.cast_le]

/-! ### 1. Kneser Upper Bounds, Lovász's Theorem, and Alon–Frankl–Lovász -/

/-- Elementary coloring upper bound on the chromatic number of the `r`-uniform Kneser hypergraph
of the complete `k`-uniform hypergraph `K_n^k`. -/
theorem completeUniform_kneserHypergraph_chromaticNumber_le {n k r : ℕ}
    (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * (k - 1) + 1 ≤ n) :
    ((completeUniform (Fin n) k).kneserHypergraph r).chromaticNumber ≤
      (⌈((n - r * (k - 1) : ℕ) : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) := by
  classical
  let t := ⌈((n - r * (k - 1) : ℕ) : ℚ) / ((r : ℚ) - 1)⌉₊
  suffices hcol : ((completeUniform (Fin n) k).kneserHypergraph r).Colorable t from
    hcol.chromaticNumber_le
  have ht_pos : 1 ≤ t := by
    by_contra hlt
    have ht0 : t = 0 := by omega
    have h0 : n - r * (k - 1) ≤ (r - 1) * 0 := (ceil_div_sub_one_le_iff hr).mp ht0.le
    omega
  have hceil_add : n ≤ (r - 1) * t + r * (k - 1) :=
    Nat.le_add_of_sub_le ((ceil_div_sub_one_le_iff hr).mp le_rfl)
  have hn_bound : n ≤ (t - 1) * (r - 1) + (r * k - 1) := by
    obtain ⟨r₀, rfl⟩ := Nat.exists_eq_add_of_le' hr
    obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨t₀, ht₀⟩ : ∃ t₀, t = t₀ + 1 := ⟨t - 1, by omega⟩
    have h4 : (r₀ + 2) * (k₀ + 1) - 1 = (r₀ + 1) + (r₀ + 2) * k₀ := by
      have : (r₀ + 2) * (k₀ + 1) = (r₀ + 1) + (r₀ + 2) * k₀ + 1 := by ring
      omega
    rw [ht₀, show r₀ + 2 - 1 = r₀ + 1 by omega, show k₀ + 1 - 1 = k₀ by omega] at hceil_add
    rw [ht₀, show t₀ + 1 - 1 = t₀ by omega, show r₀ + 2 - 1 = r₀ + 1 by omega, h4]
    nlinarith
  let blk (x : Fin n) : Fin t := ⟨min (x.val / (r - 1)) (t - 1), by omega⟩
  let col (e : V((completeUniform (Fin n) k).kneserHypergraph r)) : Fin t :=
    let he_fin : e.1.Finite := (mem_completeUniform_edgeSet_iff.mp e.2).1
    let he_ne : he_fin.toFinset.Nonempty := he_fin.toFinset_nonempty.mpr
      ((Set.ncard_pos he_fin).mp (by rw [(mem_completeUniform_edgeSet_iff.mp e.2).2]; omega))
    (he_fin.toFinset.image blk).min' (he_ne.image _)
  rw [colorable_iff]
  refine ⟨col, fun F hF ↦ ?_⟩
  obtain ⟨hFE, hFfin, hFcard, hFdisj⟩ := mem_kneserHypergraph_edgeSet_iff.mp hF
  by_contra hmono; push Not at hmono
  obtain ⟨e₀, he₀F⟩ := (Set.ncard_pos hFfin).mp (by omega)
  let j : Fin t := col ⟨e₀, hFE he₀F⟩
  have hcol_eq : ∀ b : ↥F, col ⟨b.1, hFE b.2⟩ = j := fun b ↦
    hmono ⟨b.1, hFE b.2⟩ b.2 ⟨e₀, hFE he₀F⟩ he₀F
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt j.isLt) with hj_lt | hj_eq
  · have hex_v : ∀ b : ↥F, ∃ v ∈ b.1, v.val / (r - 1) = j.val := fun b ↦ by
      let hb_fin : b.1.Finite := (mem_completeUniform_edgeSet_iff.mp (hFE b.2)).1
      have hb_ne : hb_fin.toFinset.Nonempty := hb_fin.toFinset_nonempty.mpr
        ((Set.ncard_pos hb_fin).mp
          (by rw [(mem_completeUniform_edgeSet_iff.mp (hFE b.2)).2]; omega))
      have hmem_min : j ∈ hb_fin.toFinset.image blk := by
        rw [← hcol_eq b]
        exact Finset.min'_mem _ (hb_ne.image _)
      obtain ⟨v, hv_mem, hv_blk⟩ := Finset.mem_image.mp hmem_min
      have hmin_val : min (v.val / (r - 1)) (t - 1) = j.val := congrArg Fin.val hv_blk
      exact ⟨v, hb_fin.mem_toFinset.mp hv_mem, by omega⟩
    choose vB hvB_mem hvB_div using hex_v
    let ξ : ↥F → Fin (r - 1) := fun b ↦ ⟨(vB b).val % (r - 1), Nat.mod_lt _ (by omega)⟩
    have hξ_inj : Function.Injective ξ := fun b₁ b₂ hEq ↦ by
      have hmod : (vB b₁).val % (r - 1) = (vB b₂).val % (r - 1) := congrArg Fin.val hEq
      have hval_eq : (vB b₁).val = (vB b₂).val := by
        have hd1 := Nat.div_add_mod (vB b₁).val (r - 1)
        have hd2 := Nat.div_add_mod (vB b₂).val (r - 1)
        rw [hvB_div b₁, hmod, ← hvB_div b₂] at hd1
        exact hd1.symm.trans hd2
      have hv_eq : vB b₁ = vB b₂ := Fin.ext hval_eq
      by_contra hbne
      exact Set.disjoint_left.mp (hFdisj b₁.2 b₂.2 (fun h ↦ hbne (Subtype.ext h)))
        (hvB_mem b₁) (hv_eq ▸ hvB_mem b₂)
    let _ : Fintype ↥F := hFfin.fintype
    have hle := Fintype.card_le_of_injective ξ hξ_inj
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hFcard, Fintype.card_fin] at hle
    omega
  · have hall_tail : ∀ e ∈ F, ∀ v ∈ e, (t - 1) * (r - 1) ≤ v.val := fun e heF v hve ↦ by
      let he_fin : e.Finite := (mem_completeUniform_edgeSet_iff.mp (hFE heF)).1
      have hj_le : j ≤ blk v := by
        rw [← hcol_eq ⟨e, heF⟩]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (he_fin.mem_toFinset.mpr hve))
      have hval_le : j.val ≤ min (v.val / (r - 1)) (t - 1) := Fin.le_iff_val_le_val.mp hj_le
      exact (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
    let Afin : Finset (Fin n) := hFfin.toFinset.biUnion fun e ↦ (Set.toFinite e).toFinset
    have hdisj_fin : (hFfin.toFinset : Set (Set (Fin n))).Pairwise
        (Disjoint on fun e ↦ (Set.toFinite e).toFinset) := by
      intro e₁ he₁ e₂ he₂ hne_e
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      exact Set.disjoint_left.mp
        (hFdisj (hFfin.mem_toFinset.mp he₁) (hFfin.mem_toFinset.mp he₂) hne_e)
        ((Set.toFinite e₁).mem_toFinset.mp hx₁) ((Set.toFinite e₂).mem_toFinset.mp hx₂)
    have hcard_each (e : Set (Fin n)) (he : e ∈ hFfin.toFinset) :
        (Set.toFinite e).toFinset.card = k := by
      rw [← Set.ncard_eq_toFinset_card e (Set.toFinite e)]
      exact (mem_completeUniform_edgeSet_iff.mp (hFE (hFfin.mem_toFinset.mp he))).2
    have hcard_Afin : Afin.card = r * k := by
      rw [Finset.card_biUnion hdisj_fin, Finset.sum_congr rfl hcard_each, Finset.sum_const,
        ← Set.ncard_eq_toFinset_card F hFfin, hFcard, smul_eq_mul]
    have hAfin_tail (x : Fin n) (hx : x ∈ Afin) : (t - 1) * (r - 1) ≤ x.val := by
      obtain ⟨e, heF_fin, hx_mem⟩ := Finset.mem_biUnion.mp hx
      exact hall_tail e (hFfin.mem_toFinset.mp heF_fin) x
        ((Set.toFinite e).mem_toFinset.mp hx_mem)
    let η : ↥Afin → Fin (r * k - 1) := fun x ↦
      ⟨x.1.val - (t - 1) * (r - 1), by have := hAfin_tail x.1 x.2; have := x.1.isLt; omega⟩
    have hη_inj : Function.Injective η := fun x₁ x₂ hEq ↦ by
      have hsub : x₁.1.val - (t - 1) * (r - 1) = x₂.1.val - (t - 1) * (r - 1) :=
        congrArg Fin.val hEq
      have := hAfin_tail x₁.1 x₁.2
      have := hAfin_tail x₂.1 x₂.2
      exact Subtype.ext (Fin.ext (by omega))
    have hle := Fintype.card_le_of_injective η hη_inj
    rw [Fintype.card_coe, hcard_Afin, Fintype.card_fin] at hle
    have := Nat.mul_pos (by omega : 0 < r) hk
    omega

/-- Elementary coloring upper bound on the chromatic number of the Kneser graph
`KG^2(K_{2n+k}^n, 0)`. -/
theorem completeKneser_chromaticNumber_le {n k : ℕ} (hn : 1 ≤ n) :
    ((completeUniform (Fin (2 * n + k)) n).kneserHypergraph 2).chromaticNumber ≤
      ((k + 2 : ℕ) : ℕ∞) := by
  have hle := completeUniform_kneserHypergraph_chromaticNumber_le
    (n := 2 * n + k) (k := n) (r := 2) (by omega) hn (by omega)
  have hsub : 2 * n + k - 2 * (n - 1) = k + 2 := by omega
  rwa [hsub, show ((2 : ℕ) : ℚ) - 1 = 1 by norm_num, div_one, Nat.ceil_natCast] at hle

/-- **Alon–Frankl–Lovász theorem** for complete uniform hypergraphs `K_n^k`. -/
theorem alon_frankl_lovasz_chromaticNumber {n k r : ℕ}
    (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * (k - 1) + 1 ≤ n) :
    ((completeUniform (Fin n) k).kneserHypergraph r).chromaticNumber =
      (⌈((n - r * (k - 1) : ℕ) : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) := by
  simpa using chromaticNumber_kneserHypergraph_completeUniform (V := Fin n) hr hk
    (by simpa using hn)

/-- **Lovász's theorem** (Kneser's conjecture) for `KG^2(K_{2n+k}^n, 0)`. -/
theorem lovasz_kneser_chromaticNumber {n k : ℕ} (hn : 1 ≤ n) :
    ((completeUniform (Fin (2 * n + k)) n).kneserHypergraph 2).chromaticNumber =
      ((k + 2 : ℕ) : ℕ∞) := by
  have heq := alon_frankl_lovasz_chromaticNumber
    (n := 2 * n + k) (k := n) (r := 2) (by omega) hn (by omega)
  have hsub : 2 * n + k - 2 * (n - 1) = k + 2 := by omega
  rwa [hsub, show ((2 : ℕ) : ℚ) - 1 = 1 by norm_num, div_one, Nat.ceil_natCast] at heq

/-! ### 2. Dolnikov–Kříž, Complete Defect Evaluations, and Abyazi Sani–Alishahi -/

/-- **Dolnikov–Kříž colorability-defect lower bound** for `KG^r(H, 0)`. -/
theorem dolnikov_kriz_lower_bound {V : Type*} {H : Hypergraph V} {r : ℕ}
    (hV : V(H).Finite) (hne : H.HasNonemptyEdges) (hr : 2 ≤ r) :
    (⌈(H.genColorabilityDefect r 0 : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
      (H.genKneserHypergraph r 0).chromaticNumber := by
  rw [genColorabilityDefect_zero hne, genKneserHypergraph_zero]
  exact ceil_colorabilityDefect_div_le_chromaticNumber hr hV hne

/-- Exact `0`-th `2`-colorability defect of the complete `n`-uniform hypergraph `K_{2n+k}^n`. -/
theorem completeKneser_colorabilityDefect_two {n k : ℕ} (hn : 1 ≤ n) :
    (completeUniform (Fin (2 * n + k)) n).genColorabilityDefect 2 0 = k + 2 := by
  rw [genColorabilityDefect_zero (hasNonemptyEdges_completeUniform _ hn),
    colorabilityDefect_completeUniform hn (by omega), Fintype.card_fin]
  omega

/-- Exact `0`-th `r`-colorability defect of the complete `k`-uniform hypergraph `K_n^k`. -/
theorem completeUniform_colorabilityDefect {n k r : ℕ}
    (hk : 1 ≤ k) (hr : 2 ≤ r) (hn : r * (k - 1) + 1 ≤ n) :
    (completeUniform (Fin n) k).genColorabilityDefect r 0 = n - r * (k - 1) := by
  have hne := hasNonemptyEdges_completeUniform (Fin n) hk
  refine le_antisymm ?_ ?_
  · let S : Set (Fin n) := {x : Fin n | r * (k - 1) ≤ x.val}
    let f : Fin (r * (k - 1)) → Fin n := fun i ↦ ⟨i.val, by omega⟩
    have hf_inj : Function.Injective f := fun _ _ h ↦ Fin.ext (congrArg Fin.val h :)
    have hcompl : Sᶜ = Set.range f := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_range, S, f]
      exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
    have hcompl_card : Sᶜ.ncard = r * (k - 1) := by
      rw [hcompl, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hS_card : S.ncard = n - r * (k - 1) := by
      have hadd := Set.ncard_add_ncard_compl S
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, hcompl_card] at hadd
      omega
    rw [genColorabilityDefect_zero hne, ← hS_card]
    refine colorabilityDefect_le_ncard_of_colorable (Set.subset_univ S) ?_
    let H' := (completeUniform (Fin n) k).deleteVertices S
    let c : V(H') → Fin r := fun x ↦ ⟨x.1.val % r, Nat.mod_lt _ (by omega)⟩
    refine ⟨c, fun e he ↦ ?_⟩
    obtain ⟨⟨hefin, hecard⟩, hdisj⟩ := mem_deleteVertices_edgeSet_iff.mp he
    by_contra hmono; push Not at hmono
    obtain ⟨u₀, hu₀e⟩ := (Set.ncard_pos hefin).mp (by omega)
    let u : V(H') := ⟨u₀, H'.mem_vertexSet_of_mem_edgeSet he hu₀e⟩
    let ι : ↥e → Fin (k - 1) := fun x ↦ ⟨x.1.val / r, by
      have hxS : x.1 ∉ S := Set.disjoint_left.mp hdisj x.2
      have hxlt : x.1.val < r * (k - 1) := by simpa [S] using hxS
      exact Nat.div_lt_of_lt_mul hxlt⟩
    have hι_inj : Function.Injective ι := fun x₁ x₂ hEq ↦ by
      let v₁ : V(H') := ⟨x₁.1, H'.mem_vertexSet_of_mem_edgeSet he x₁.2⟩
      let v₂ : V(H') := ⟨x₂.1, H'.mem_vertexSet_of_mem_edgeSet he x₂.2⟩
      have hc_eq : c v₁ = c v₂ := (hmono v₁ x₁.2 u hu₀e).trans (hmono v₂ x₂.2 u hu₀e).symm
      have hmod : x₁.1.val % r = x₂.1.val % r := congrArg Fin.val hc_eq
      have hdiv : x₁.1.val / r = x₂.1.val / r := congrArg Fin.val hEq
      have hd1 := Nat.div_add_mod x₁.1.val r
      have hd2 := Nat.div_add_mod x₂.1.val r
      rw [hdiv, hmod] at hd1
      exact Subtype.ext (Fin.ext (hd1.symm.trans hd2))
    let _ : Fintype ↥e := hefin.fintype
    have hle := Fintype.card_le_of_injective ι hι_inj
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hecard, Fintype.card_fin] at hle
    omega
  · rw [genColorabilityDefect_zero hne, colorabilityDefect_completeUniform hk (by omega),
      Fintype.card_fin]

/-- Recovery of the Alon–Frankl–Lovász chromatic lower bound from `dolnikov_kriz_lower_bound` and
`completeUniform_colorabilityDefect`. -/
theorem dolnikov_kriz_completeUniform_le {n k r : ℕ}
    (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * (k - 1) + 1 ≤ n) :
    (⌈((n - r * (k - 1) : ℕ) : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
      ((completeUniform (Fin n) k).kneserHypergraph r).chromaticNumber := by
  have hdk := dolnikov_kriz_lower_bound (H := completeUniform (Fin n) k) (Set.toFinite _)
    (hasNonemptyEdges_completeUniform _ hk) hr
  rwa [completeUniform_colorabilityDefect hk hr hn, genKneserHypergraph_zero] at hdk

/-- **Abyazi Sani–Alishahi equitable colorability defect lower bound** for `KG^r(H, 0)`. -/
theorem abyazi_sani_alishahi_lower_bound {V : Type*} {H : Hypergraph V} {r : ℕ}
    (hV : V(H).Finite) (hne : H.HasNonemptyEdges) (hr : 2 ≤ r) :
    (⌈(H.genEquitableColorabilityDefect r 0 : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
      (H.genKneserHypergraph r 0).chromaticNumber := by
  rw [genEquitableColorabilityDefect_zero hne, genKneserHypergraph_zero]
  exact ceil_equitableColorabilityDefect_div_le_chromaticNumber hr hV hne

/-! ### 3. Comparison and Monotonicity Chains for `s`-Colorability Defects -/

/-- The `x`-th `r`-colorability defect is bounded above by the `x`-th equitable `r`-colorability
defect whenever every hyperedge has extended cardinality strictly greater than `x`. -/
theorem genColorabilityDefect_le_equitable {V : Type*} {H : Hypergraph V} {r x : ℕ}
    (hgt : H.HasEdgeEncardGt x) :
    H.genColorabilityDefect r x ≤ H.genEquitableColorabilityDefect r x :=
  H.genColorabilityDefect_le_genEquitableColorabilityDefect hgt

/-- Monotonicity of `⌈cd^r(H, x) / (r - 1)⌉₊ ≤ ⌈ecd^r(H, x) / (r - 1)⌉₊`, showing that the
classical defect lower bound is weaker than the equitable defect lower bound. -/
theorem ceil_genColorabilityDefect_div_le_ceil_equitable {V : Type*} {H : Hypergraph V}
    {r x : ℕ} (hr : 2 ≤ r) (hgt : H.HasEdgeEncardGt x) :
    (⌈(H.genColorabilityDefect r x : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
      (⌈(H.genEquitableColorabilityDefect r x : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) := by
  have hrpos : (0 : ℚ) ≤ (r : ℚ) - 1 := by
    exact_mod_cast (show (0 : ℤ) ≤ (r : ℤ) - 1 by omega)
  rw [Nat.cast_le]
  exact Nat.ceil_mono (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (genColorabilityDefect_le_equitable hgt)) hrpos)

/-- Monotonicity chain `ecd^r(H, 0) ≤ ecd^r(H, 1) ≤ ... ≤ ecd^r(H, s)` on `Set.Iic s`. -/
theorem genEquitableColorabilityDefect_monotone_chain {V : Type*} {H : Hypergraph V}
    {r s : ℕ} (hgt : H.HasEdgeEncardGt s) :
    MonotoneOn (H.genEquitableColorabilityDefect r) (Set.Iic s) :=
  fun _ _ _ hy hxy ↦ H.genEquitableColorabilityDefect_mono_right hxy (hgt.anti hy)

/-- Monotonicity chain `cd^r(H, 0) ≤ cd^r(H, 1) ≤ ... ≤ cd^r(H, s)` on `Set.Iic s`. -/
theorem genColorabilityDefect_monotone_chain {V : Type*} {H : Hypergraph V}
    {r s : ℕ} (hgt : H.HasEdgeEncardGt s) :
    MonotoneOn (H.genColorabilityDefect r) (Set.Iic s) :=
  fun _ _ _ hy hxy ↦ H.genColorabilityDefect_mono_right hxy (hgt.anti hy)

/-! ### 4. Unconditional Proof of the Azarpendar–Jafari `⌊s / 2⌋` Lower Bound -/

private def subedgeHypergraph {V : Type*} (H : Hypergraph V) (m : ℕ) : Hypergraph V where
  vertexSet := V(H)
  edgeSet := {e' : Set V | ∃ e ∈ E(H), e' ⊆ e ∧ e.AlmostSubset m e'}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro e' ⟨e, he, hsub, -⟩
    exact hsub.trans (H.subset_vertexSet_of_mem_edgeSet he)

private lemma subedgeHypergraph_hasNonemptyEdges {V : Type*} {H : Hypergraph V} {m s : ℕ}
    (hms : m ≤ s) (hgt : H.HasEdgeEncardGt s) :
    (subedgeHypergraph H m).HasNonemptyEdges := by
  rintro e' ⟨e, he, -, halm⟩
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  subst hempty
  rw [Set.almostSubset_empty_iff] at halm
  exact not_lt_of_ge (halm.trans (Nat.cast_le.mpr hms)) (hasEdgeEncardGt_iff.mp hgt e he)

private lemma subedgeHypergraph_genEquitablyColorableAfter_zero_iff {V : Type*}
    (H : Hypergraph V) (r m : ℕ) (S : Set V) :
    (subedgeHypergraph H m).GenEquitablyColorableAfter r 0 S ↔
      H.GenEquitablyColorableAfter r m S := by
  rw [genEquitablyColorableAfter_iff, genEquitablyColorableAfter_iff]
  refine exists_congr fun X ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h0 e he i hsub
    have he' : e ∩ X i ∈ E(subedgeHypergraph H m) := by
      refine ⟨e, he, Set.inter_subset_left, ?_⟩
      have hsdiff : e \ (e ∩ X i) = e \ X i := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_inter_iff]
        tauto
      rw [Set.almostSubset_iff, hsdiff]
      exact Set.almostSubset_iff.mp hsub
    exact h0 (e ∩ X i) he' i (Set.almostSubset_zero_iff.mpr Set.inter_subset_right)
  · rintro hm e' ⟨e, he, -, halm⟩ i hsub0
    exact hm e he i (halm.mono_right (Set.almostSubset_zero_iff.mp hsub0))

private lemma subedgeHypergraph_equitableColorabilityDefect_eq {V : Type*} {H : Hypergraph V}
    {r m s : ℕ} (hms : m ≤ s) (hgt : H.HasEdgeEncardGt s) :
    (subedgeHypergraph H m).equitableColorabilityDefect r =
      H.genEquitableColorabilityDefect r m := by
  rw [← genEquitableColorabilityDefect_zero (subedgeHypergraph_hasNonemptyEdges hms hgt) r,
    genEquitableColorabilityDefect_def, genEquitableColorabilityDefect_def]
  congr 1
  ext d
  exact exists_congr fun S ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    subedgeHypergraph_genEquitablyColorableAfter_zero_iff H r m S

private lemma chromaticNumber_kneser_subedgeHypergraph_le {V : Type*} {H : Hypergraph V}
    {r m s : ℕ} (h2m : 2 * m ≤ s) (hgt : H.HasEdgeEncardGt s) :
    ((subedgeHypergraph H m).kneserHypergraph r).chromaticNumber ≤
      (H.genKneserHypergraph r s).chromaticNumber := by
  classical
  let H₁ := (subedgeHypergraph H m).kneserHypergraph r
  let H₂ := H.genKneserHypergraph r s
  let φ : V(H₁) → V(H₂) := fun v ↦
    ⟨v.2.choose, (H.genKneserHypergraph_vertexSet r s).symm ▸ v.2.choose_spec.1⟩
  have hφ_mem : ∀ v : V(H₁), (φ v).1 ∈ E(H) := fun v ↦ v.2.choose_spec.1
  have hφ_alm : ∀ v : V(H₁), ((φ v).1).AlmostSubset m v.1 := fun v ↦ v.2.choose_spec.2.2
  refine chromaticNumber_le_of_pullback φ ?_
  intro F₁ hF₁
  obtain ⟨hF₁sub, hF₁fin, hF₁card, hF₁disj⟩ := mem_kneserHypergraph_edgeSet_iff.mp hF₁
  let P : Set V(H₁) := Subtype.val ⁻¹' F₁
  have hP_img : Subtype.val '' P = F₁ :=
    Set.image_preimage_eq_iff.mpr (by simpa [H₁] using hF₁sub)
  have hPfin : P.Finite := hF₁fin.preimage Subtype.val_injective.injOn
  have hPcard : P.ncard = r := by
    rw [← Subtype.val_injective.injOn.ncard_image, hP_img, hF₁card]
  have hpair : ∀ {u w : V(H₁)}, u ∈ P → w ∈ P → u ≠ w →
      ((φ u).1 ∩ (φ w).1).encard ≤ (s : ℕ∞) := by
    intro u w hu hw huw
    have hdisj_uw : Disjoint u.1 w.1 := hF₁disj hu hw (Subtype.coe_ne_coe.mpr huw)
    have hle := (hφ_alm u).encard_inter_le_of_disjoint hdisj_uw (hφ_alm w)
    exact hle.trans (Nat.cast_le.mpr (by omega))
  have hinj : Set.InjOn (fun v : V(H₁) ↦ (φ v).1) P := by
    intro u hu w hw hEq
    dsimp only at hEq
    by_contra huw
    have hle := hpair hu hw huw
    rw [← hEq, Set.inter_self] at hle
    exact not_lt_of_ge hle (hasEdgeEncardGt_iff.mp hgt (φ u).1 (hφ_mem u))
  refine ⟨(fun v : V(H₁) ↦ (φ v).1) '' P, ?_, ?_⟩
  · rw [mem_genKneserHypergraph_edgeSet_iff]
    refine ⟨?_, hPfin.image _, (hinj.ncard_image).trans hPcard, ?_⟩
    · rintro _ ⟨v, -, rfl⟩
      exact hφ_mem v
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ hne
      exact hpair hu hw fun h ↦ hne (congrArg (fun v : V(H₁) ↦ (φ v).1) h)
  · rintro y ⟨x, hxP, hxy⟩
    exact ⟨x, hxP, Subtype.ext hxy⟩

/-- **Azarpendar–Jafari equitable colorability defect lower bound**: for every hypergraph `H` with
finite vertex set `V(H)`, every `r ≥ 2`, and every `s` strictly smaller than the extended
cardinality of each hyperedge of `H`,
`⌈ecd^r(H, ⌊s / 2⌋) / (r - 1)⌉₊ ≤ χ(KG^r(H, s))`. -/
theorem azarpendar_jafari_lower_bound {V : Type*} {H : Hypergraph V} {r s : ℕ}
    (hV : V(H).Finite) (hr : 2 ≤ r) (hgt : H.HasEdgeEncardGt s) :
    (⌈(H.genEquitableColorabilityDefect r (s / 2) : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
      (H.genKneserHypergraph r s).chromaticNumber := by
  have hne := subedgeHypergraph_hasNonemptyEdges (Nat.div_le_self s 2) hgt
  have h0 := ceil_equitableColorabilityDefect_div_le_chromaticNumber
    (H := subedgeHypergraph H (s / 2)) hr hV hne
  rw [subedgeHypergraph_equitableColorabilityDefect_eq (Nat.div_le_self s 2) hgt] at h0
  exact h0.trans (chromaticNumber_kneser_subedgeHypergraph_le (Nat.mul_div_le s 2) hgt)

/-- Classical `⌊s / 2⌋`-th `r`-colorability defect lower bound
`⌈cd^r(H, ⌊s / 2⌋) / (r - 1)⌉₊ ≤ χ(KG^r(H, s))`. -/
theorem azarpendar_jafari_cd_lower_bound {V : Type*} {H : Hypergraph V} {r s : ℕ}
    (hV : V(H).Finite) (hr : 2 ≤ r) (hgt : H.HasEdgeEncardGt s) :
    (⌈(H.genColorabilityDefect r (s / 2) : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
      (H.genKneserHypergraph r s).chromaticNumber :=
  (ceil_genColorabilityDefect_div_le_ceil_equitable hr
    (hgt.anti (Nat.div_le_self s 2))).trans (azarpendar_jafari_lower_bound hV hr hgt)

/-- Monotonicity extension of the Azarpendar–Jafari equitable defect lower bound to every
threshold `x ≤ ⌊s / 2⌋`: `⌈ecd^r(H, x) / (r - 1)⌉₊ ≤ χ(KG^r(H, s))`. -/
theorem azarpendar_jafari_lower_bound_le_half {V : Type*} {H : Hypergraph V} {r s x : ℕ}
    (hV : V(H).Finite) (hr : 2 ≤ r) (hgt : H.HasEdgeEncardGt s) (hx : x ≤ s / 2) :
    (⌈(H.genEquitableColorabilityDefect r x : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
      (H.genKneserHypergraph r s).chromaticNumber := by
  have hmono : H.genEquitableColorabilityDefect r x ≤
      H.genEquitableColorabilityDefect r (s / 2) :=
    genEquitableColorabilityDefect_monotone_chain hgt
      (hx.trans (Nat.div_le_self s 2)) (Nat.div_le_self s 2) hx
  have hrpos : (0 : ℚ) ≤ (r : ℚ) - 1 := by
    exact_mod_cast (show (0 : ℤ) ≤ (r : ℤ) - 1 by omega)
  have hceil :
      (⌈(H.genEquitableColorabilityDefect r x : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
        (⌈(H.genEquitableColorabilityDefect r (s / 2) : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) := by
    rw [Nat.cast_le]
    exact Nat.ceil_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hmono) hrpos)
  exact hceil.trans (azarpendar_jafari_lower_bound hV hr hgt)

/-- Monotonicity extension of the classical defect lower bound to every threshold `x ≤ ⌊s / 2⌋`:
`⌈cd^r(H, x) / (r - 1)⌉₊ ≤ χ(KG^r(H, s))`. -/
theorem azarpendar_jafari_cd_lower_bound_le_half {V : Type*} {H : Hypergraph V} {r s x : ℕ}
    (hV : V(H).Finite) (hr : 2 ≤ r) (hgt : H.HasEdgeEncardGt s) (hx : x ≤ s / 2) :
    (⌈(H.genColorabilityDefect r x : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
      (H.genKneserHypergraph r s).chromaticNumber :=
  (ceil_genColorabilityDefect_div_le_ceil_equitable hr
    (hgt.anti (hx.trans (Nat.div_le_self s 2)))).trans
    (azarpendar_jafari_lower_bound_le_half hV hr hgt hx)

end Papers.arxiv_2212_01358
