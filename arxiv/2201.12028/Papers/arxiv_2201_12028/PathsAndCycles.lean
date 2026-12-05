module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Zhou, Xuding Zhu, "Multiple
   DP-coloring of planar graphs without 3-cycles and normally adjacent 4-cycles",
   arXiv:2201.12028, https://arxiv.org/abs/2201.12028, DOI:
   https://doi.org/10.1007/s00373-022-02575-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12028.PathTails
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Papers.arxiv_2201_12028.TreeGadgets

/-!
# `(3, 4)`-Paths and `(3, 4)`-Cycles (Lemmas 3.1–3.2)

Formalization of Lemma 3.1 and Lemma 3.2 of
Zhou–Zhu in unified `(a, b)` (`7 * b ≤ 2 * a`), `(3 * m, 5 * m)`, and induced-subgraph forms under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_12028.isMultiDpColorable_path_3_4`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_path_3m5m`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_induce_path_3_4`: Lemma 3.1.
* `Papers.arxiv_2201_12028.isMultiDpColorable_cycle_3_4`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_cycle_3m5m`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_induce_cycle_3_4`: Lemma 3.2.

## Source correspondence

Corresponds to `2021-10-16.tex`:
* Lemma 3.1: lines 447–488.
* Lemma 3.2: lines 491–509.

## Formalization Notes

The proof of Lemma 3.2 in `2021-10-16.tex` (lines 501–505) invokes
overstated strong extendability (`Lemma \ref{(3,4)-path}`) on arbitrary subpaths (including
even-length `P₄`s where strong extendability fails; see `AlternatingPaths.lean`) and cites
`\ref{lemB}` instead of `\ref{lemC}`. Lemma 3.2 itself holds unconditionally as proved here.
-/

public section

namespace Papers.arxiv_2201_12028

open SimpleGraph

/-! ### Lemma 3.1: `(3, 4)`-Paths -/

section Lemma31

/-- Lemma 3.1, unified `(a, b)` form: every `(a - 2b, a - b)`-path of
length `k ≥ 1` (`7 * b ≤ 2 * a`) is `(f, b)`-DP-colorable. -/
theorem isMultiDpColorable_path_3_4 :
    ∀ {k a b : ℕ} (_hk : 1 ≤ k), 7 * b ≤ 2 * a → ∀ f : Fin k → ℕ,
      (∀ i : Fin k, f i = a - 2 * b ∨ a - b ≤ f i) →
      (∀ (i : Fin k) (_hi : i.1 + 1 < k), 2 * a - 3 * b ≤ f i + f ⟨i.1 + 1, by omega⟩) →
      (pathGraph k).IsMultiDpColorable f (fun _ ↦ b) :=
  fun {k _a _b} hk hab f hf_val hf_sum ↦
    (isMultiDpColorable_path_3_4_and_tail_two k).1 hk hab f hf_val hf_sum

/-- Lemma 3.1, `(3 * m, 5 * m)` specialization. -/
theorem isMultiDpColorable_path_3m5m {k m : ℕ} (hk : 1 ≤ k) (f : Fin k → ℕ)
    (hf_val : ∀ i : Fin k, f i = 3 * m ∨ 5 * m ≤ f i)
    (hf_sum : ∀ (i : Fin k) (hi : i.1 + 1 < k), 8 * m ≤ f i + f ⟨i.1 + 1, hi⟩) :
    (pathGraph k).IsMultiDpColorable f (fun _ ↦ 2 * m) := by
  refine isMultiDpColorable_path_3_4 (a := 7 * m) (b := 2 * m) hk (by omega) f (fun i ↦ ?_)
    (fun i hi ↦ ?_)
  · rcases hf_val i with h | h <;> [left; right] <;> omega
  · have h := hf_sum i hi; omega

/-- Lemma 3.1, induced-subgraph transfer along
`pathGraph k ≃g G.induce S`. -/
theorem isMultiDpColorable_induce_path_3_4 {V : Type*} {G : SimpleGraph V} {S : Set V}
    {k a b : ℕ} (hk : 1 ≤ k) (hab : 7 * b ≤ 2 * a) (e : pathGraph k ≃g G.induce S)
    (f : V → ℕ) (hf_val : ∀ i : Fin k, f (e i).1 = a - 2 * b ∨ a - b ≤ f (e i).1)
    (hf_sum : ∀ (i : Fin k) (hi : i.1 + 1 < k),
      2 * a - 3 * b ≤ f (e i).1 + f (e ⟨i.1 + 1, hi⟩).1) :
    (G.induce S).IsMultiDpColorable (fun u ↦ f u.1) (fun _ ↦ b) :=
  (SimpleGraph.Iso.isMultiDpColorable_iff e).mp
    (isMultiDpColorable_path_3_4 hk hab (fun i ↦ f (e i).1) hf_val hf_sum)

end Lemma31

/-! ### Cycle Rotation, Arc Embedding, and Path-Cut Helpers -/

section CycleHelpers

private def cycleRotIso (k : ℕ) [NeZero k] (r : Fin k) : cycleGraph k ≃g cycleGraph k where
  toFun i := i + r
  invFun i := i - r
  left_inv i := add_sub_cancel_right i r
  right_inv i := sub_add_cancel i r
  map_rel_iff' {i j} := by
    simp only [Equiv.coe_fn_mk, cycleGraph_adj', add_sub_add_right_eq_sub]

private lemma cycleGraph_adj_iff_add {k : ℕ} (hk : 2 ≤ k) {u v : Fin k} :
    (cycleGraph k).Adj u v ↔ u = v + ⟨1, by omega⟩ ∨ v = u + ⟨1, by omega⟩ := by
  have : NeZero k := ⟨by omega⟩
  rw [cycleGraph_adj']
  constructor <;> rintro (h | h)
  · left; have h' : u - v = ⟨1, by omega⟩ := Fin.ext h; exact sub_eq_iff_eq_add'.mp h'
  · right; have h' : v - u = ⟨1, by omega⟩ := Fin.ext h; exact sub_eq_iff_eq_add'.mp h'
  · left; rw [h, add_sub_cancel_left]
  · right; rw [h, add_sub_cancel_left]

private def cycleArcIso {k m : ℕ} [NeZero k] (hmk : m < k) (start : Fin k) (S : Set (Fin k))
    (hS : ∀ u : Fin k, u ∈ S ↔ (u - start).1 < m) :
    pathGraph m ≃g (cycleGraph k).induce S where
  toFun j := ⟨start + ⟨j.1, lt_trans j.2 hmk⟩, by
    rw [hS, add_sub_cancel_left]; exact j.2⟩
  invFun u := ⟨(u.1 - start).1, (hS u.1).mp u.2⟩
  left_inv j := Fin.ext (by simp [add_sub_cancel_left])
  right_inv u := Subtype.ext (by simp [Fin.eta])
  map_rel_iff' {i j} := by
    simp only [induce_adj, Equiv.coe_fn_mk, pathGraph_adj, cycleGraph_adj',
      add_sub_add_left_eq_sub]
    have sub_eq_one : ∀ x y : Fin m,
        ((⟨x.1, lt_trans x.2 hmk⟩ - ⟨y.1, lt_trans y.2 hmk⟩ : Fin k)).1 = 1 ↔
          y.1 + 1 = x.1 := by
      intro x y
      by_cases hyx : y.1 ≤ x.1
      · rw [Fin.sub_val_of_le (a := (⟨x.1, lt_trans x.2 hmk⟩ : Fin k))
          (b := ⟨y.1, lt_trans y.2 hmk⟩) hyx]; dsimp only; omega
      · have hlt : (⟨x.1, lt_trans x.2 hmk⟩ : Fin k) < ⟨y.1, lt_trans y.2 hmk⟩ := by
          simp only [Fin.lt_def]; omega
        rw [Fin.coe_sub_iff_lt.mpr hlt]; dsimp only; have := x.2; have := y.2; omega
    simp only [sub_eq_one, or_comm]

private lemma isMultiDpColorable_of_disjoint_sep {V : Type*} [Finite V] {G : SimpleGraph V}
    {V₁ V₂ : Set V} (hsep : IsCutSeparation G ∅ V₁ V₂) {f g : V → ℕ}
    (h₁ : (G.induce V₁).IsMultiDpColorable (fun u ↦ f u.1) (fun u ↦ g u.1))
    (h₂ : (G.induce V₂).IsMultiDpColorable (fun u ↦ f u.1) (fun u ↦ g u.1)) :
    G.IsMultiDpColorable f g := by
  classical
  intro C ℋ hf
  obtain ⟨ψ₁, hψ₁⟩ := DpCover.isColorable_iff_exists_isVertexColoring.mp
    (h₁ (ℋ.induce V₁) (hf.induce V₁))
  obtain ⟨ψ₂, hψ₂⟩ := DpCover.isColorable_iff_exists_isVertexColoring.mp
    (h₂ (ℋ.induce V₂) (hf.induce V₂))
  exact (hsep.isVertexColoring_of_partial (IsPartialColoring.of_induce_isVertexColoring hψ₁)
    (IsPartialColoring.of_induce_isVertexColoring hψ₂) (fun _ h ↦ h.elim)).toIsColorable

private lemma isMultiDpColorable_path_greedy_2c (n : ℕ) (hn : 1 ≤ n) (c : ℕ) :
    (pathGraph n).IsMultiDpColorable (fun i : Fin n ↦ if i.1 + 1 = n then c else 2 * c)
      (fun _ ↦ c) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · exact absurd hn (by decide)
    · exact IsMultiDpColorable.of_subsingleton (pathGraph 1) fun i ↦ by
        have hi : i = 0 := Fin.ext (by omega)
        subst hi; simp
    · intro C ℋ hcov
      refine (isMultiDpColorable_path_reduce_last (s := m + 2) (by omega) _ (fun _ ↦ c)
        (by simp) ?_) ℋ hcov
      have hih : (pathGraph (m + 1)).IsMultiDpColorable
          (fun i : Fin (m + 1) ↦ if i.1 + 1 = m + 1 then c else 2 * c) (fun _ ↦ c) :=
        ih (m + 1) (by omega) (by omega)
      intro C' ℋ' hcov'
      refine (hih.mono_left (fun i ↦ ?_)) ℋ' hcov'
      dsimp only
      by_cases hi : i.1 + 2 = m + 2
      · have hi' : i.1 + 1 = m + 1 := by omega
        simp only [hi, ↓reduceIte, hi']; split_ifs <;> omega
      · have hi' : i.1 + 1 ≠ m + 1 := by omega
        simp only [hi, ↓reduceIte, hi']; split_ifs <;> omega

private def subEnds (s b : ℕ) (f₀ : Fin s → ℕ) (i : Fin s) : ℕ :=
  if i.1 ≤ 1 ∨ s - 2 ≤ i.1 then f₀ i - b / 2 else f₀ i

private def endTarget (s b : ℕ) (i : Fin s) : ℕ :=
  if i.1 = 0 ∨ i.1 + 1 = s then b - b / 2 else b

private lemma isMultiDpColorable_subcase4b_four {a b : ℕ} (hab : 7 * b ≤ 2 * a) :
    (pathGraph 4).IsMultiDpColorable
      ![a - 2 * b - b / 2, a - b - b / 2, a - b - b / 2, a - 2 * b - b / 2]
      ![b - b / 2, b, b, b - b / 2] := by
  let d := b / 2
  let c := b - d
  let f : Fin 4 → ℕ := ![a - 2 * b - d, a - b - d, a - b - d, a - 2 * b - d]
  let g : Fin 4 → ℕ := ![c, b, b, c]
  let f₁ : Fin 4 → ℕ := ![a - 2 * b - d, a - b - 2 * d, a - b - 2 * d, a - 2 * b - d]
  let g₁ : Fin 4 → ℕ := ![c, c, b, c]
  let f₂ : Fin 4 → ℕ := ![a - 2 * b - d, a - b - 3 * d, a - b - 3 * d, a - 2 * b - d]
  let g₂ : Fin 4 → ℕ := ![c, c, c, c]
  intro C ℋ hcov
  refine (isMultiDpColorable_of_choose_avoid_nbr (G := pathGraph 4) (u := 1) (w := 0)
    (by decide) (s := d) (f := f) (g := g) (f' := f₁) (g' := g₁)
    (by simp [g, d]; omega) (by simp [f, d]; omega)
    (fun v ↦ by fin_cases v <;> simp [f, f₁, pathGraph_adj] <;> omega)
    (fun v ↦ by fin_cases v <;> simp [g, g₁, c, d]) ?_) ℋ hcov
  intro C₁ ℋ₁ hcov₁
  refine (isMultiDpColorable_of_choose_avoid_nbr (G := pathGraph 4) (u := 2) (w := 3)
    (by decide) (s := d) (f := f₁) (g := g₁) (f' := f₂) (g' := g₂)
    (by simp [g₁, d]; omega) (by simp [f₁, d]; omega)
    (fun v ↦ by fin_cases v <;> simp [f₁, f₂, pathGraph_adj] <;> omega)
    (fun v ↦ by fin_cases v <;> simp [g₁, g₂, c, d]) ?_) ℋ₁ hcov₁
  have hbase : (pathGraph 4).IsMultiDpColorable
      (fun i : Fin 4 ↦ if i.1 + 1 = 4 then c else 2 * c) (fun _ ↦ c) :=
    isMultiDpColorable_path_greedy_2c 4 (by omega) c
  have hle_f : (fun i : Fin 4 ↦ if i.1 + 1 = 4 then c else 2 * c) ≤ f₂ := fun i ↦ by
    fin_cases i <;> simp [f₂, c, d] <;> omega
  have hle_g : g₂ ≤ fun _ : Fin 4 ↦ c := fun i ↦ by
    fin_cases i <;> simp [g₂, c]
  intro C₂ ℋ₂ hcov₂
  exact (IsMultiDpColorable.mono_right hle_g (IsMultiDpColorable.mono_left hle_f hbase)) ℋ₂ hcov₂

private lemma isMultiDpColorable_subcase4b_path :
    ∀ (s : ℕ) (_hs : 4 ≤ s) {a b : ℕ} (_hb : 0 < b) (_hab : 7 * b ≤ 2 * a) (f₀ : Fin s → ℕ),
      (∀ i : Fin s, f₀ i = a - 2 * b ∨ f₀ i = a - b) →
      f₀ ⟨0, by omega⟩ = a - 2 * b →
      f₀ ⟨1, by omega⟩ = a - b →
      f₀ ⟨s - 2, by omega⟩ = a - b →
      f₀ ⟨s - 1, by omega⟩ = a - 2 * b →
      (∀ (i : ℕ) (hi : i + 1 < s),
        ¬ (f₀ ⟨i, by omega⟩ = a - 2 * b ∧ f₀ ⟨i + 1, hi⟩ = a - 2 * b)) →
      (∀ (i : ℕ) (hi : i + 2 < s),
        ¬ (f₀ ⟨i, by omega⟩ = a - b ∧ f₀ ⟨i + 1, by omega⟩ = a - b ∧ f₀ ⟨i + 2, hi⟩ = a - b)) →
      (∀ (i : ℕ) (_hi1 : 2 ≤ i) (hi2 : i + 2 < s), f₀ ⟨i, by omega⟩ = a - 2 * b →
        f₀ ⟨i - 2, by omega⟩ = a - 2 * b ∨ f₀ ⟨i + 2, hi2⟩ = a - 2 * b) →
      (4 < s → f₀ ⟨2, by omega⟩ = a - b ∧ f₀ ⟨s - 3, by omega⟩ = a - b) →
      (pathGraph s).IsMultiDpColorable (subEnds s b f₀) (endTarget s b) := by
  classical
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs a b hb hab f₀ hf₀_val hf₀_0 hf₀_1 hf₀_s2 hf₀_s1 hno2 hno3 hno_iso h_ends2
    rcases eq_or_lt_of_le hs with rfl | hs4
    · have hf_eq : subEnds 4 b f₀ =
          ![a - 2 * b - b / 2, a - b - b / 2, a - b - b / 2, a - 2 * b - b / 2] := by
        funext i; fin_cases i
        · simpa [subEnds] using congrArg (· - b / 2) hf₀_0
        · simpa [subEnds] using congrArg (· - b / 2) hf₀_1
        · simpa [subEnds] using congrArg (· - b / 2) hf₀_s2
        · simpa [subEnds] using congrArg (· - b / 2) hf₀_s1
      have hg_eq : endTarget 4 b = ![b - b / 2, b, b, b - b / 2] := by
        funext i; fin_cases i <;> simp [endTarget]
      rw [hf_eq, hg_eq]
      intro C ℋ hcov
      exact isMultiDpColorable_subcase4b_four hab ℋ hcov
    · obtain ⟨hf2, hfs3⟩ := h_ends2 hs4
      have hs5 : s ≠ 5 := by
        rintro rfl
        exact hno3 1 (by decide) ⟨hf₀_1, hf2, hf₀_s2⟩
      have hf3 : f₀ ⟨3, by omega⟩ = a - 2 * b := by
        rcases hf₀_val ⟨3, by omega⟩ with h | h
        · exact h
        · exact absurd ⟨hf₀_1, hf2, h⟩ (hno3 1 (by omega))
      have hs6 : s ≠ 6 := by
        rintro rfl
        have : a - 2 * b = a - b := hf3.symm.trans hfs3
        omega
      have hf5 : f₀ ⟨5, by omega⟩ = a - 2 * b := by
        rcases hno_iso 3 (by decide) (by omega) hf3 with h | h
        · rw [hf₀_1] at h; omega
        · exact h
      have hs7 : s ≠ 7 := by
        rintro rfl
        have : a - 2 * b = a - b := hf5.symm.trans hf₀_s2
        omega
      have hs8 : s ≠ 8 := by
        rintro rfl
        have : a - 2 * b = a - b := hf5.symm.trans hfs3
        omega
      have hs9 : 9 ≤ s := by omega
      let T_alt : Finset ℕ := (Finset.range s).filter fun t ↦
        1 ≤ t ∧ ∃ (htm : 3 + 2 * t ≤ s - 4),
          ∀ (j : ℕ), ∀ (_hj : j ≤ 2 * t),
            f₀ ⟨3 + j, by have : 3 + 2 * t ≤ s - 4 := htm; omega⟩ =
              if Even j then a - 2 * b else a - b
      have hf4 : f₀ ⟨4, by omega⟩ = a - b := by
        rcases hf₀_val ⟨4, by omega⟩ with h | h
        · exact absurd ⟨hf3, h⟩ (hno2 3 (by omega))
        · exact h
      have hT_mem1 : 1 ∈ T_alt := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega, ?_⟩
        intro j hj
        have hj012 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hj012 with rfl | rfl | rfl <;> simp [hf3, hf4, hf5]
      let t := T_alt.max' ⟨1, hT_mem1⟩
      have ht_mem := Finset.mem_filter.mp (Finset.max'_mem T_alt ⟨1, hT_mem1⟩)
      obtain ⟨ht1, htm_le, halt⟩ := ht_mem.2
      let m := 3 + 2 * t
      have hm_ge : 5 ≤ m := by dsimp [m]; omega
      have hm_le : m ≤ s - 4 := htm_le
      let V₁ : Set (Fin s) := {i : Fin s | 3 ≤ i.1 ∧ i.1 ≤ m}
      let V₂ : Set (Fin s) := {i : Fin s | i.1 ≤ 3 ∨ m ≤ i.1}
      let X : Set (Fin s) := {⟨3, by omega⟩, ⟨m, by omega⟩}
      let hfun : Fin s → ℕ := fun i ↦ if i.1 = 3 ∨ i.1 = m then b / 2 else 0
      have hsep : IsCutSeparation (pathGraph s) X V₁ V₂ := by
        refine isCutSeparation_iff.mpr ⟨?_, ?_, fun u v huv ↦ ?_⟩
        · ext i; simp only [V₁, V₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          omega
        · ext i
          simp only [V₁, V₂, X, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
            Set.mem_singleton_iff, Fin.ext_iff]
          omega
        · rw [pathGraph_adj] at huv
          simp only [V₁, V₂, Set.mem_ofPred_eq] at *; omega
      let e₁ : pathGraph (2 * t + 1) ≃g (pathGraph s).induce V₁ :=
        { toFun := fun j ↦ ⟨⟨3 + j.1, by omega⟩, by simp only [V₁, Set.mem_ofPred_eq]; omega⟩
          invFun := fun u ↦ ⟨u.1.1 - 3, by
            have := u.2; simp only [V₁, Set.mem_ofPred_eq] at this; omega⟩
          left_inv := fun j ↦ Fin.ext (by simp)
          right_inv := fun u ↦ Subtype.ext (Fin.ext (by
            have := u.2; simp only [V₁, Set.mem_ofPred_eq] at this; simp only; omega))
          map_rel_iff' := fun {j₁ j₂} ↦ by
            simp only [induce_adj, pathGraph_adj, Equiv.coe_fn_mk]; omega }
      have hSE : StronglyExtendable ((pathGraph s).induce V₁) (Subtype.val ⁻¹' X)
          (fun u ↦ subEnds s b f₀ u.1) (fun u ↦ endTarget s b u.1) (fun u ↦ hfun u.1) := by
        have hraw := stronglyExtendable_induce_alternatingPath (s := t) hab e₁
          (f := subEnds s b f₀) (g := endTarget s b) (h := hfun)
          (fun j ↦ by
            have hj2 : ¬ ((e₁ j).1.1 ≤ 1 ∨ s - 2 ≤ (e₁ j).1.1) := by
              change ¬ (3 + j.1 ≤ 1 ∨ s - 2 ≤ 3 + j.1); omega
            simp only [subEnds, hj2, ↓reduceIte]
            exact halt j.1 (by omega))
          (fun j ↦ by
            have hj0 : ¬ ((e₁ j).1.1 = 0 ∨ (e₁ j).1.1 + 1 = s) := by
              change ¬ (3 + j.1 = 0 ∨ 3 + j.1 + 1 = s); omega
            simp only [endTarget, hj0, ↓reduceIte])
          (fun j ↦ by
            have h1 : (e₁ j).1.1 = 3 ↔ j = 0 :=
              ⟨fun h ↦ Fin.ext (by change 3 + j.1 = 3 at h; dsimp; omega), fun h ↦ by subst h; rfl⟩
            have h2 : (e₁ j).1.1 = m ↔ j.1 = 2 * t := by change 3 + j.1 = 3 + 2 * t ↔ _; omega
            simp only [hfun, h1, h2])
        have hXeq : ({(e₁ 0).1, (e₁ ⟨2 * t, by omega⟩).1} : Set (Fin s)) = X := by
          ext w; simp [e₁, X, m, Fin.ext_iff]
        rwa [hXeq] at hraw
      have hG₂ : ((pathGraph s).induce V₂).IsMultiDpColorable
          (fun u ↦ cutReducedListSize (pathGraph s) X V₂ (subEnds s b f₀) hfun u.1)
          (fun u ↦ cutReducedTargetSize X (endTarget s b) hfun u.1) := by
        let L : Set V₂ := {u : V₂ | u.1.1 ≤ 3}
        let R : Set V₂ := {u : V₂ | m ≤ u.1.1}
        have hsepLR : IsCutSeparation ((pathGraph s).induce V₂) ∅ L R := by
          refine isCutSeparation_iff.mpr ⟨?_, ?_, fun u v huv ↦ ?_⟩
          · ext u; have := u.2; simp only [L, R, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ,
              iff_true]; exact this
          · ext u; simp only [L, R, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false]; omega
          · rw [induce_adj, pathGraph_adj] at huv
            have hu := u.2; have hv := v.2
            simp only [L, R, V₂, Set.mem_ofPred_eq] at hu hv ⊢; omega
        intro C₂ ℋ₂ hcov₂
        refine (isMultiDpColorable_of_disjoint_sep hsepLR ?_ ?_) ℋ₂ hcov₂
        · let eL : pathGraph 4 ≃g ((pathGraph s).induce V₂).induce L :=
            { toFun := fun j ↦ ⟨⟨⟨j.1, by omega⟩, Or.inl (Nat.le_of_lt_succ j.2)⟩,
                by simp only [L, Set.mem_ofPred_eq]; exact Nat.le_of_lt_succ j.2⟩
              invFun := fun u ↦ ⟨u.1.1.1, by
                have := u.2; simp only [L, Set.mem_ofPred_eq] at this; omega⟩
              left_inv := fun j ↦ Fin.ext rfl
              right_inv := fun u ↦ Subtype.ext (Subtype.ext (Fin.ext rfl))
              map_rel_iff' := fun {j₁ j₂} ↦ by
                simp only [induce_adj, pathGraph_adj, Equiv.coe_fn_mk] }
          rw [← SimpleGraph.Iso.isMultiDpColorable_iff eL]
          have heL : ∀ j : Fin 4, (eL j).1.1 = ⟨j.1, by omega⟩ := fun _ ↦ Fin.ext rfl
          have h0X : (⟨0, by omega⟩ : Fin s) ∉ X := by
            simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
            omega
          have h1X : (⟨1, by omega⟩ : Fin s) ∉ X := by
            simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
            omega
          have h2X : (⟨2, by omega⟩ : Fin s) ∉ X := by
            simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
            omega
          have h3X : (⟨3, by omega⟩ : Fin s) ∈ X := Or.inl rfl
          have hL_f : (fun u : L ↦ cutReducedListSize (pathGraph s) X V₂ (subEnds s b f₀) hfun
              u.1.1) ∘ eL =
              ![a - 2 * b - b / 2, a - b - b / 2, a - b - b / 2, a - 2 * b - b / 2] := by
            funext j
            dsimp only [Function.comp_apply]
            rw [heL j, cutReducedListSize_of_mem (Or.inl (Nat.le_of_lt_succ j.2))]
            fin_cases j
            · dsimp only
              have hfil : ((pathGraph s).neighborFinset ⟨0, by omega⟩).filter (· ∈ X) = ∅ :=
                Finset.eq_empty_of_forall_notMem fun w hw ↦ by
                  rcases Finset.mem_filter.mp hw with ⟨hadj, rfl | rfl⟩ <;>
                    (rw [mem_neighborFinset, pathGraph_adj] at hadj; dsimp only at hadj; omega)
              simp only [h0X, ↓reduceIte, zero_add, hfil, Finset.sum_empty, Nat.sub_zero, subEnds]
              rw [hf₀_0]; simp
            · dsimp only
              have hfil : ((pathGraph s).neighborFinset ⟨1, by omega⟩).filter (· ∈ X) = ∅ :=
                Finset.eq_empty_of_forall_notMem fun w hw ↦ by
                  rcases Finset.mem_filter.mp hw with ⟨hadj, rfl | rfl⟩ <;>
                    (rw [mem_neighborFinset, pathGraph_adj] at hadj; dsimp only at hadj; omega)
              simp only [h1X, ↓reduceIte, zero_add, hfil, Finset.sum_empty, Nat.sub_zero, subEnds]
              rw [hf₀_1]; simp
            · dsimp only
              have hfil : ((pathGraph s).neighborFinset ⟨2, by omega⟩).filter (· ∈ X) =
                  {⟨3, by omega⟩} := by
                ext w
                simp only [Finset.mem_filter, mem_neighborFinset, pathGraph_adj, X,
                  Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, Finset.mem_singleton]
                omega
              simp only [h2X, ↓reduceIte, zero_add, hfil, Finset.sum_singleton, subEnds]
              rw [hf2]; simp [hfun]; split_ifs <;> omega
            · dsimp only
              have hfil : ((pathGraph s).neighborFinset ⟨3, by omega⟩).filter (· ∈ X) = ∅ :=
                Finset.eq_empty_of_forall_notMem fun w hw ↦ by
                  rcases Finset.mem_filter.mp hw with ⟨hadj, rfl | rfl⟩ <;>
                    (rw [mem_neighborFinset, pathGraph_adj] at hadj; dsimp only at hadj; omega)
              simp only [h3X, ↓reduceIte, hfil, Finset.sum_empty, add_zero, subEnds]
              rw [hf3]; simp [hfun]; split_ifs <;> omega
          have hL_g : (fun u : L ↦ cutReducedTargetSize X (endTarget s b) hfun u.1.1) ∘ eL =
              ![b - b / 2, b, b, b - b / 2] := by
            funext j
            dsimp only [Function.comp_apply]
            rw [heL j]
            fin_cases j
            · dsimp only; rw [cutReducedTargetSize_of_notMem h0X]; simp [endTarget]
            · dsimp only; rw [cutReducedTargetSize_of_notMem h1X]
              simp [endTarget, show 2 ≠ s by omega]
            · dsimp only; rw [cutReducedTargetSize_of_notMem h2X]
              simp [endTarget, show 3 ≠ s by omega]
            · dsimp only; rw [cutReducedTargetSize_of_mem h3X]
              simp [endTarget, hfun]; split_ifs <;> omega
          rw [hL_f, hL_g]
          intro C₃ ℋ₃ hcov₃
          exact isMultiDpColorable_subcase4b_four hab ℋ₃ hcov₃
        · let s' := s - m
          let eR : pathGraph s' ≃g ((pathGraph s).induce V₂).induce R :=
            { toFun := fun j ↦ ⟨⟨⟨m + j.1, by have := j.2; dsimp [s'] at this; omega⟩,
                Or.inr (Nat.le_add_right m j.1)⟩,
                by simp only [R, Set.mem_ofPred_eq]; exact Nat.le_add_right m j.1⟩
              invFun := fun u ↦ ⟨u.1.1.1 - m, by
                have := u.2; have := u.1.1.2; simp only [R, Set.mem_ofPred_eq] at this
                dsimp [s']; omega⟩
              left_inv := fun j ↦ Fin.ext (by simp)
              right_inv := fun u ↦ Subtype.ext (Subtype.ext (Fin.ext (by
                have := u.2; simp only [R, Set.mem_ofPred_eq] at this; simp only; omega)))
              map_rel_iff' := fun {j₁ j₂} ↦ by
                simp only [induce_adj, pathGraph_adj, Equiv.coe_fn_mk]; omega }
          have heR_val : ∀ j : Fin s',
              (eR j).1.1 = ⟨m + j.1, by have := j.2; dsimp [s'] at this; omega⟩ :=
            fun _ ↦ Fin.ext rfl
          rw [← SimpleGraph.Iso.isMultiDpColorable_iff eR]
          let f₀' : Fin s' → ℕ := fun j ↦ f₀ ⟨m + j.1, by have := j.2; dsimp [s'] at this; omega⟩
          have hR_f : (fun u : R ↦ cutReducedListSize (pathGraph s) X V₂ (subEnds s b f₀) hfun
              u.1.1) ∘ eR = subEnds s' b f₀' := by
            funext j
            dsimp only [Function.comp_apply]
            have hj_lt : m + j.1 < s := by have := j.2; dsimp [s'] at this; omega
            rw [heR_val j, cutReducedListSize_of_mem (Or.inr (Nat.le_add_right m j.1))]
            rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
            · have hmX : (⟨m + j.1, hj_lt⟩ : Fin s) ∈ X :=
                Or.inr (Fin.ext (by dsimp only; omega))
              have hfil : ((pathGraph s).neighborFinset ⟨m + j.1, hj_lt⟩).filter (· ∈ X) = ∅ :=
                Finset.eq_empty_of_forall_notMem fun w hw ↦ by
                  rcases Finset.mem_filter.mp hw with ⟨hadj, rfl | rfl⟩ <;>
                    (rw [mem_neighborFinset, pathGraph_adj] at hadj; dsimp only at hadj; omega)
              simp only [hmX, ↓reduceIte, hfil, Finset.sum_empty, add_zero]
              rw [subEnds, subEnds]; dsimp only [f₀', hfun]
              split_ifs <;> omega
            · have hjX : (⟨m + j.1, hj_lt⟩ : Fin s) ∉ X := by
                simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
                omega
              by_cases hj1 : j.1 = 1
              · have hfil : ((pathGraph s).neighborFinset ⟨m + j.1, hj_lt⟩).filter (· ∈ X) =
                    {⟨m, by omega⟩} := by
                  ext w
                  simp only [Finset.mem_filter, mem_neighborFinset, pathGraph_adj, X,
                    Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, Finset.mem_singleton]
                  omega
                simp only [hjX, ↓reduceIte, zero_add, hfil, Finset.sum_singleton]
                rw [subEnds, subEnds]; dsimp only [f₀', hfun, s']
                split_ifs <;> omega
              · have hfil : ((pathGraph s).neighborFinset ⟨m + j.1, hj_lt⟩).filter (· ∈ X) =
                    ∅ := Finset.eq_empty_of_forall_notMem fun w hw ↦ by
                  rcases Finset.mem_filter.mp hw with ⟨hadj, rfl | rfl⟩ <;>
                    (rw [mem_neighborFinset, pathGraph_adj] at hadj; dsimp only at hadj; omega)
                simp only [hjX, ↓reduceIte, zero_add, hfil, Finset.sum_empty, Nat.sub_zero]
                rw [subEnds, subEnds]; dsimp only [f₀', s']
                split_ifs <;> omega
          have hR_g : (fun u : R ↦ cutReducedTargetSize X (endTarget s b) hfun u.1.1) ∘ eR =
              endTarget s' b := by
            funext j
            dsimp only [Function.comp_apply]
            have hj_lt : m + j.1 < s := by have := j.2; dsimp [s'] at this; omega
            rw [heR_val j]
            rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
            · have hmX : (⟨m + j.1, hj_lt⟩ : Fin s) ∈ X :=
                Or.inr (Fin.ext (by dsimp only; omega))
              rw [cutReducedTargetSize_of_mem hmX]
              simp only [endTarget, hfun]; dsimp only [s']; split_ifs <;> omega
            · have hjX : (⟨m + j.1, hj_lt⟩ : Fin s) ∉ X := by
                simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
                omega
              have hiff : (m + j.1 = 0 ∨ m + j.1 + 1 = s) ↔ (j.1 = 0 ∨ j.1 + 1 = s') := by
                dsimp [s']; omega
              rw [cutReducedTargetSize_of_notMem hjX]
              simp only [endTarget, hiff]
          rw [hR_f, hR_g]
          have hm_even : Even (2 * t) := even_two_mul t
          have hf'_0 : f₀' ⟨0, by omega⟩ = a - 2 * b := by
            dsimp [f₀']; have h := halt (2 * t) le_rfl
            simpa [m, hm_even] using h
          have hf'_1 : f₀' ⟨1, by omega⟩ = a - b := by
            rcases hf₀_val ⟨m + 1, by omega⟩ with h | h
            · exact absurd ⟨hf'_0, h⟩ (hno2 m (by omega))
            · exact h
          have hf'_s2 : f₀' ⟨s' - 2, by omega⟩ = a - b := by
            have heq : (⟨m + (⟨s' - 2, by omega⟩ : Fin s').1, by
                have : s' - 2 < s' := by omega
                dsimp [s'] at *; omega⟩ : Fin s) = ⟨s - 2, by omega⟩ :=
              Fin.ext (by dsimp [s']; omega)
            dsimp [f₀']; rw [heq]; exact hf₀_s2
          have hf'_s1 : f₀' ⟨s' - 1, by omega⟩ = a - 2 * b := by
            have heq : (⟨m + (⟨s' - 1, by omega⟩ : Fin s').1, by
                have : s' - 1 < s' := by omega
                dsimp [s'] at *; omega⟩ : Fin s) = ⟨s - 1, by omega⟩ :=
              Fin.ext (by dsimp [s']; omega)
            dsimp [f₀']; rw [heq]; exact hf₀_s1
          have hih : (pathGraph s').IsMultiDpColorable (subEnds s' b f₀') (endTarget s' b) := by
            refine ih s' (by dsimp [s']; omega) (by dsimp [s']; omega) hb hab f₀'
              (fun j ↦ hf₀_val _) hf'_0 hf'_1 hf'_s2 hf'_s1 (fun j hj ↦ ?_) (fun j hj ↦ ?_)
              (fun j hj1 hj2 hj ↦ ?_) (fun hs'4 ↦ ?_)
            · exact hno2 (m + j) (by dsimp [s'] at hj; omega)
            · exact hno3 (m + j) (by dsimp [s'] at hj; omega)
            · rcases hno_iso (m + j) (by omega) (by dsimp [s'] at hj2; omega) hj with h | h
              · left; dsimp only [f₀']; convert h using 2; exact Fin.ext (by dsimp only; omega)
              · right; dsimp only [f₀']; convert h using 2
            · constructor
              · by_cases hm5 : m = s - 5
                · have heq : (⟨m + (⟨2, by omega⟩ : Fin s').1, by
                      dsimp [s'] at hs'4; omega⟩ : Fin s) = ⟨s - 3, by omega⟩ :=
                    Fin.ext (by dsimp only; omega)
                  dsimp [f₀']; rw [heq]; exact hfs3
                · rcases hf₀_val ⟨m + 2, by dsimp [s'] at hs'4; omega⟩ with h | h
                  · exfalso
                    have hm_le5 : 3 + 2 * (t + 1) ≤ s - 4 := by dsimp [s', m] at *; omega
                    have ht1_mem : t + 1 ∈ T_alt := by
                      refine Finset.mem_filter.mpr
                        ⟨Finset.mem_range.mpr (by omega), by omega, hm_le5, fun j hj ↦ ?_⟩
                      by_cases hj_le : j ≤ 2 * t
                      · exact halt j hj_le
                      · have hj_cases : j = 2 * t + 1 ∨ j = 2 * t + 2 := by omega
                        rcases hj_cases with rfl | rfl
                        · have heq : (⟨3 + (2 * t + 1), by omega⟩ : Fin s) =
                              ⟨m + 1, by omega⟩ := Fin.ext (by dsimp [m]; omega)
                          have hnot : ¬ Even (2 * t + 1) := by
                            intro ⟨r, hr⟩; omega
                          simp only [hnot, ↓reduceIte]; rw [heq]; exact hf'_1
                        · have heq : (⟨3 + (2 * t + 2), by omega⟩ : Fin s) =
                              ⟨m + 2, by dsimp [s'] at hs'4; omega⟩ := Fin.ext (by dsimp [m]; omega)
                          have hev : Even (2 * t + 2) := ⟨t + 1, by omega⟩
                          simp only [hev, ↓reduceIte]; rw [heq]; exact h
                    exact absurd (Finset.le_max' T_alt (t + 1) ht1_mem) (by dsimp [t]; omega)
                  · exact h
              · have heq : (⟨m + (⟨s' - 3, by omega⟩ : Fin s').1, by
                    dsimp [s'] at hs'4; omega⟩ : Fin s) = ⟨s - 3, by omega⟩ :=
                  Fin.ext (by dsimp [s'] at hs'4 ⊢; omega)
                dsimp [f₀']; rw [heq]; exact hfs3
          intro C₃ ℋ₃ hcov₃
          exact hih ℋ₃ hcov₃
      intro C ℋ hcov
      exact stronglyExtendable_cut_dpColorable hsep (fun v hv ↦ by
        rcases hv with rfl | rfl
        · simp only [endTarget, hfun]; split_ifs <;> omega
        · simp only [endTarget, hfun]; split_ifs <;> omega) hSE hG₂ ℋ hcov

private lemma cycleArcIso_val {k m : ℕ} [NeZero k] (hmk : m < k) (start : Fin k) (S : Set (Fin k))
    (hS : ∀ u : Fin k, u ∈ S ↔ (u - start).1 < m) (j : Fin m) :
    (cycleArcIso hmk start S hS j).1 = start + ⟨j.1, lt_trans j.2 hmk⟩ := rfl

private lemma cycleGraph_neighborFinset_eq {k : ℕ} [NeZero k] (hk : 2 ≤ k) (v : Fin k) :
    (cycleGraph k).neighborFinset v = {v - ⟨1, by omega⟩, v + ⟨1, by omega⟩} := by
  ext w; rw [mem_neighborFinset, cycleGraph_adj_iff_add hk]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor <;> rintro (h | h)
  · left; exact (sub_eq_iff_eq_add.mpr h).symm
  · right; exact h
  · left; rw [h, sub_add_cancel]
  · right; exact h

private lemma isMultiDpColorable_cycle_rot {k : ℕ} [NeZero k] (r : Fin k) {f g : Fin k → ℕ}
    (h : (cycleGraph k).IsMultiDpColorable (fun i ↦ f (i + r)) (fun i ↦ g (i + r))) :
    (cycleGraph k).IsMultiDpColorable f g :=
  (SimpleGraph.Iso.isMultiDpColorable_iff (cycleRotIso k r)).mp h

private lemma isMultiDpColorable_cycle_run3 {k a b : ℕ} [NeZero k] (hk : 4 ≤ k)
    (hab : 7 * b ≤ 2 * a) (f₁ : Fin k → ℕ)
    (hf₁_val : ∀ i : Fin k, f₁ i = a - 2 * b ∨ f₁ i = a - b)
    (hno2 : ∀ i : Fin k, ¬ (f₁ i = a - 2 * b ∧ f₁ (i + ⟨1, by omega⟩) = a - 2 * b))
    (hf0 : f₁ 0 = a - 2 * b) (hf1 : f₁ ⟨1, by omega⟩ = a - b)
    (hf2 : f₁ ⟨2, by omega⟩ = a - b) (hf3 : f₁ ⟨3, by omega⟩ = a - b) :
    (cycleGraph k).IsMultiDpColorable f₁ (fun _ ↦ b) := by
  let u₁ : Fin k := ⟨1, by omega⟩
  let u₂ : Fin k := ⟨2, by omega⟩
  let f' : Fin k → ℕ := fun v ↦ if v = u₁ ∨ v = u₂ then a - 2 * b else f₁ v
  let g' : Fin k → ℕ := fun v ↦ if v = u₁ then 0 else b
  have huw : u₁ ≠ 0 := by simp [u₁, Fin.ext_iff]
  have hs_f : b ≤ f₁ u₁ - f₁ 0 := by dsimp [u₁]; rw [hf1, hf0]; omega
  intro C ℋ hcov
  refine (isMultiDpColorable_of_choose_avoid_nbr (G := cycleGraph k) (u := u₁) (w := 0) huw
    (s := b) (f := f₁) (g := fun _ ↦ b) (f' := f') (g' := g') le_rfl hs_f
    (fun v ↦ by
      dsimp only [f']
      by_cases hv1 : v = u₁
      · subst hv1; simp only [true_or, ↓reduceIte]; dsimp [u₁]; rw [hf1]; omega
      · by_cases hv_nbr : v ≠ 0 ∧ (cycleGraph k).Adj u₁ v
        · have hv2 : v = u₂ := by
            rw [cycleGraph_adj_iff_add (by omega)] at hv_nbr
            rcases hv_nbr.2 with h | h
            · exact absurd ((eq_sub_of_add_eq h.symm).trans (sub_self _)) hv_nbr.1
            · exact h.trans (Fin.ext (by
                simp [u₁, u₂, Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < k)]))
          subst hv2; simp only [hv1, or_true, ↓reduceIte, hv_nbr]
          dsimp [u₂]; rw [hf2]; omega
        · simp only [hv1, false_or, hv_nbr, ↓reduceIte]
          split_ifs with hv2
          · subst hv2; dsimp [u₂]; rw [hf2]; omega
          · exact le_rfl)
    (fun v ↦ by dsimp only [g']; split_ifs <;> simp) ?_) ℋ hcov
  intro C₁ ℋ₁ hcov₁
  refine (isMultiDpColorable_of_target_zero (u := u₁) (f := f') (g := g') (by simp [g']) ?_)
    ℋ₁ hcov₁
  let S : Set (Fin k) := ({u₁}ᶜ : Set (Fin k))
  let e := cycleArcIso (k := k) (m := k - 1) (by omega) u₂ S (fun u ↦ by
    simp only [S, Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff, u₁, u₂]
    by_cases h2 : 2 ≤ u.1
    · rw [Fin.sub_val_of_le (a := u) (b := ⟨2, by omega⟩) h2]; dsimp only; have := u.isLt; omega
    · have hlt : u < ⟨2, by omega⟩ := by simp only [Fin.lt_def]; omega
      rw [Fin.coe_sub_iff_lt.mpr hlt]; dsimp only; omega)
  have hg' : (fun v : S ↦ g' v.1) = fun _ ↦ b :=
    funext fun v ↦ by simp [g', show v.1 ≠ u₁ from v.2]
  intro C₂ ℋ₂ hcov₂
  rw [hg']
  refine isMultiDpColorable_induce_path_3_4 (by omega) hab e f' (fun j ↦ ?_) (fun j hj ↦ ?_)
    ℋ₂ hcov₂
  · dsimp only [f']; split_ifs
    · left; rfl
    · rcases hf₁_val (e j).1 with h | h <;> [left; right] <;> omega
  · have hstep : (e ⟨j.1 + 1, hj⟩).1 = (e j).1 + ⟨1, by omega⟩ := by
      rw [cycleArcIso_val, cycleArcIso_val, add_assoc]; congr 1
      exact Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : j.1 + 1 < k)])
    have hj_ne1 : (e j).1 ≠ u₁ := (e j).2
    have hj1_ne1 : (e ⟨j.1 + 1, hj⟩).1 ≠ u₁ := (e ⟨j.1 + 1, hj⟩).2
    have hj1_ne2 : (e ⟨j.1 + 1, hj⟩).1 ≠ u₂ := fun h ↦ by
      rw [cycleArcIso_val] at h
      have h0 : (⟨j.1 + 1, by omega⟩ : Fin k) = 0 := add_eq_left.mp h
      have := congrArg Fin.val h0; simp at this
    by_cases hj2 : (e j).1 = u₂
    · have hj1_3 : (e ⟨j.1 + 1, hj⟩).1 = ⟨3, by omega⟩ := by
        rw [hstep, hj2]
        exact Fin.ext (by simp [u₂, Fin.val_add, Nat.mod_eq_of_lt (by omega : 3 < k)])
      dsimp only [f']
      simp only [hj1_ne1, hj2, hj1_ne2, or_true, or_self, ↓reduceIte]
      rw [hj1_3, hf3]; omega
    · dsimp only [f']
      simp only [hj_ne1, hj1_ne1, hj2, hj1_ne2, or_self, ↓reduceIte]
      rw [hstep]
      rcases hf₁_val (e j).1 with ha | ha <;> rcases hf₁_val ((e j).1 + ⟨1, by omega⟩) with hb | hb
      · exact absurd ⟨ha, hb⟩ (hno2 (e j).1)
      · omega
      · omega
      · omega

private lemma isMultiDpColorable_cycle_subcase4a {k a b : ℕ} [NeZero k] (hk : 4 ≤ k)
    (hab : 7 * b ≤ 2 * a) (f₁ : Fin k → ℕ)
    (hf₁_val : ∀ i : Fin k, f₁ i = a - 2 * b ∨ f₁ i = a - b)
    (hno2 : ∀ i : Fin k, ¬ (f₁ i = a - 2 * b ∧ f₁ (i + ⟨1, by omega⟩) = a - 2 * b))
    (hno_bb : ∀ i : Fin k, ¬ (f₁ i = a - b ∧ f₁ (i + ⟨1, by omega⟩) = a - b))
    (hf0 : f₁ 0 = a - 2 * b) :
    (cycleGraph k).IsMultiDpColorable f₁ (fun _ ↦ b) := by
  have halt : ∀ (j : ℕ) (hj : j < k), f₁ ⟨j, hj⟩ = if Even j then a - 2 * b else a - b := by
    intro j
    induction j with
    | zero => intro _; simpa using hf0
    | succ j ih =>
      intro hj
      have hj' : j < k := by omega
      have hstep : (⟨j + 1, hj⟩ : Fin k) = ⟨j, hj'⟩ + ⟨1, by omega⟩ :=
        Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hj])
      rw [hstep]; simp only [Nat.even_add_one]
      have hih := ih hj'
      by_cases hev : Even j
      · simp only [hev, ↓reduceIte, not_true_eq_false] at hih ⊢
        rcases hf₁_val (⟨j, hj'⟩ + ⟨1, by omega⟩) with h | h
        · exact absurd ⟨hih, h⟩ (hno2 ⟨j, hj'⟩)
        · exact h
      · simp only [hev, ↓reduceIte, not_false_eq_true] at hih ⊢
        rcases hf₁_val (⟨j, hj'⟩ + ⟨1, by omega⟩) with h | h
        · exact h
        · exact absurd ⟨hih, h⟩ (hno_bb ⟨j, hj'⟩)
  have hk_even : Even k := by
    have hk1 : (⟨k - 1, by omega⟩ : Fin k) + ⟨1, by omega⟩ = 0 :=
      Fin.ext (by simp [Fin.val_add, Nat.sub_add_cancel (by omega : 1 ≤ k)])
    rcases Nat.even_or_odd (k - 1) with hev_pred | ⟨r, hr⟩
    · have hprev := halt (k - 1) (by omega)
      simp only [hev_pred, ↓reduceIte] at hprev
      exact absurd ⟨hprev, by rw [hk1]; exact hf0⟩ (hno2 ⟨k - 1, by omega⟩)
    · exact ⟨r + 1, by omega⟩
  obtain ⟨s, hs_eq⟩ := even_iff_exists_two_mul.mp hk_even
  have hs2 : 2 ≤ s := by omega
  let V₁ : Set (Fin k) := {i : Fin k | i.1 ≤ 2}
  let V₂ : Set (Fin k) := {i : Fin k | i.1 = 0 ∨ 2 ≤ i.1}
  let X : Set (Fin k) := {0, ⟨2, by omega⟩}
  have hsep : IsCutSeparation (cycleGraph k) X V₁ V₂ := by
    refine isCutSeparation_iff.mpr ⟨?_, ?_, fun u v huv ↦ ?_⟩
    · ext i; simp only [V₁, V₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
    · ext i; simp only [V₁, V₂, X, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.ext_iff, Fin.val_zero]; omega
    · rw [cycleGraph_adj_iff_add (by omega)] at huv
      have hpair : ∀ w : Fin k,
          (w + ⟨1, by omega⟩ ∈ V₁ ∧ w ∈ V₁) ∨ (w + ⟨1, by omega⟩ ∈ V₂ ∧ w ∈ V₂) := fun w ↦ by
        by_cases hw1 : w.1 ≤ 1
        · left; simp only [V₁, Set.mem_ofPred_eq, Fin.val_add]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · right; simp only [V₂, Set.mem_ofPred_eq, Fin.val_add]
          have := w.isLt
          by_cases hwk : w.1 + 1 = k
          · rw [hwk, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
      rcases huv with rfl | rfl
      · exact hpair v
      · exact (hpair u).imp (fun h ↦ h.symm) (fun h ↦ h.symm)
  let hfun : Fin k → ℕ := fun i ↦ if i = 0 ∨ i = ⟨2, by omega⟩ then b / 2 else 0
  let e₁ := cycleArcIso (k := k) (m := 3) (by omega) 0 V₁ (fun u ↦ by
    simp only [V₁, Set.mem_ofPred_eq, sub_zero]; omega)
  have he₁_val : ∀ j : Fin 3, (e₁ j).1 = ⟨j.1, by omega⟩ := fun j ↦
    Fin.ext (by rw [cycleArcIso_val]; simp)
  have hSE₁ : StronglyExtendable ((cycleGraph k).induce V₁) (Subtype.val ⁻¹' X)
      (fun u ↦ f₁ u.1) (fun _ ↦ b) (fun u ↦ hfun u.1) := by
    have hraw := stronglyExtendable_induce_alternatingPath (s := 1) hab e₁ (f := f₁)
      (g := fun _ ↦ b) (h := hfun)
      (fun j ↦ by rw [he₁_val j]; exact halt j.1 (by omega))
      (fun _ ↦ rfl)
      (fun j ↦ by
        have h0 : (e₁ j).1 = 0 ↔ j = 0 := by
          rw [he₁_val j]; simp only [Fin.ext_iff, Fin.val_zero]
        have h2 : (e₁ j).1 = ⟨2, by omega⟩ ↔ j.1 = 2 := by
          rw [he₁_val j]; simp only [Fin.ext_iff]
        simp only [hfun, h0, h2])
    have hX : ({(e₁ 0).1, (e₁ ⟨2, by omega⟩).1} : Set (Fin k)) = X := by
      rw [he₁_val 0, he₁_val ⟨2, by omega⟩]; rfl
    rwa [hX] at hraw
  let e₂ := cycleArcIso (k := k) (m := 2 * (s - 1) + 1) (by omega) ⟨2, by omega⟩ V₂ (fun u ↦ by
    simp only [V₂, Set.mem_ofPred_eq]
    by_cases h2 : 2 ≤ u.1
    · rw [Fin.sub_val_of_le (a := u) (b := ⟨2, by omega⟩) h2]; dsimp only; have := u.isLt; omega
    · have hlt : u < ⟨2, by omega⟩ := by simp only [Fin.lt_def]; omega
      rw [Fin.coe_sub_iff_lt.mpr hlt]; dsimp only; omega)
  have he₂_0 : (e₂ 0).1 = ⟨2, by omega⟩ :=
    Fin.ext (by rw [cycleArcIso_val]; simp)
  have he₂_last : (e₂ ⟨2 * (s - 1), by omega⟩).1 = 0 := Fin.ext (by
    rw [cycleArcIso_val, Fin.val_add, Fin.val_zero]; dsimp only
    rw [show 2 + 2 * (s - 1) = k by omega, Nat.mod_self])
  have hSE₂ : StronglyExtendable ((cycleGraph k).induce V₂) (Subtype.val ⁻¹' X)
      (fun u ↦ f₁ u.1) (fun _ ↦ b) (fun u ↦ hfun u.1) := by
    have hraw := stronglyExtendable_induce_alternatingPath (s := s - 1) hab e₂ (f := f₁)
      (g := fun _ ↦ b) (h := hfun)
      (fun j ↦ by
        by_cases hj : 2 + j.1 < k
        · have heq : (e₂ j).1 = ⟨2 + j.1, hj⟩ :=
            Fin.ext (by rw [cycleArcIso_val]; simp [Fin.val_add, Nat.mod_eq_of_lt hj])
          rw [heq, halt (2 + j.1) hj]; simp only [Nat.even_add, even_two, true_iff]
        · have hj_last : j.1 = 2 * (s - 1) := by have := j.2; omega
          have heq : (e₂ j).1 = 0 := by
            rw [show j = ⟨2 * (s - 1), by omega⟩ from Fin.ext hj_last]; exact he₂_last
          have hev : Even j.1 := hj_last.symm ▸ even_two_mul (s - 1)
          rw [heq, hf0]; simp [hev])
      (fun _ ↦ rfl)
      (fun j ↦ by
        have h2 : (e₂ j).1 = ⟨2, by omega⟩ ↔ j = 0 := by
          rw [cycleArcIso_val]; constructor <;> intro h
          · have h' := congrArg Fin.val (add_eq_left.mp h)
            rw [Fin.val_zero] at h'; exact Fin.ext h'
          · subst h; simp
        have h0 : (e₂ j).1 = 0 ↔ j.1 = 2 * (s - 1) := by
          rw [cycleArcIso_val, Fin.ext_iff, Fin.val_add, Fin.val_zero]
          dsimp only; have := j.2
          by_cases hwrap : 2 + j.1 < k
          · rw [Nat.mod_eq_of_lt hwrap]; constructor <;> intro h <;> omega
          · have hj_eq : j.1 = 2 * (s - 1) := by omega
            rw [show 2 + j.1 = k by omega, Nat.mod_self]; simp [hj_eq]
        simp only [hfun, h0, h2, or_comm])
    have hX : ({(e₂ 0).1, (e₂ ⟨2 * (s - 1), by omega⟩).1} : Set (Fin k)) = X := by
      rw [he₂_0, he₂_last, Set.pair_comm]
    rwa [hX] at hraw
  have hind : (cycleGraph k).IsIndepSet (X ∪ X) := by
    rw [Set.union_self]
    rintro u (rfl | rfl) v (rfl | rfl) hne hadj
    · exact hne rfl
    · rw [cycleGraph_adj_iff_add (by omega)] at hadj
      rcases hadj with h | h <;>
        (have := congrArg Fin.val h; simp only [Fin.val_add, Fin.val_zero] at this
         rw [Nat.mod_eq_of_lt (by omega)] at this; omega)
    · rw [cycleGraph_adj_iff_add (by omega)] at hadj
      rcases hadj with h | h <;>
        (have := congrArg Fin.val h; simp only [Fin.val_add, Fin.val_zero] at this
         rw [Nat.mod_eq_of_lt (by omega)] at this; omega)
    · exact hne rfl
  have hSE := stronglyExtendable_cut_union_of_isIndepSet (f := f₁) (g := fun _ ↦ b)
    (h₁ := hfun) (h₂ := hfun)
    hsep hsep.subset_left hsep.subset_right le_rfl le_rfl
    (fun v hv ↦ by
      simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
      simp [hfun, hv.1, hv.2])
    (fun v hv ↦ by
      simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
      simp [hfun, hv.1, hv.2])
    (fun _ _ ↦ by dsimp only [hfun]; split_ifs <;> omega) hind hSE₁ hSE₂
  intro C ℋ hcov
  exact hSE.isMultiDpColorable ℋ hcov

private lemma isMultiDpColorable_cycle_subcase4b {k a b : ℕ} [NeZero k] (hk : 4 ≤ k) (hb : 0 < b)
    (hab : 7 * b ≤ 2 * a) (f₁ : Fin k → ℕ)
    (hf₁_val : ∀ i : Fin k, f₁ i = a - 2 * b ∨ f₁ i = a - b)
    (hno2 : ∀ i : Fin k, ¬ (f₁ i = a - 2 * b ∧ f₁ (i + ⟨1, by omega⟩) = a - 2 * b))
    (hno3 : ∀ i : Fin k,
      ¬ (f₁ i = a - b ∧ f₁ (i + ⟨1, by omega⟩) = a - b ∧ f₁ (i + ⟨2, by omega⟩) = a - b))
    (hno_iso : ∀ i : Fin k, f₁ i = a - 2 * b →
      f₁ (i - ⟨2, by omega⟩) = a - 2 * b ∨ f₁ (i + ⟨2, by omega⟩) = a - 2 * b)
    (hf0 : f₁ 0 = a - 2 * b) (hf1 : f₁ ⟨1, by omega⟩ = a - b)
    (hf2 : f₁ ⟨2, by omega⟩ = a - 2 * b) (hfk1 : f₁ ⟨k - 1, by omega⟩ = a - b)
    (hfk2 : f₁ ⟨k - 2, by omega⟩ = a - b) (hfk3 : f₁ ⟨k - 3, by omega⟩ = a - 2 * b) :
    (cycleGraph k).IsMultiDpColorable f₁ (fun _ ↦ b) := by
  have hk5 : 5 ≤ k := by
    by_contra hk4
    have hk_eq : k = 4 := by omega
    subst hk_eq
    have heq : (⟨2, by decide⟩ : Fin 4) = ⟨4 - 2, by decide⟩ := rfl
    have h1 := hf2; rw [heq, hfk2] at h1; omega
  let T_alt : Finset ℕ := (Finset.range k).filter fun t ↦
    1 ≤ t ∧ ∃ (htm : 2 * t ≤ k - 3), ∀ (j : ℕ) (_hj : j ≤ 2 * t),
      f₁ ⟨j, by have : 2 * t ≤ k - 3 := htm; omega⟩ = if Even j then a - 2 * b else a - b
  have hT1 : 1 ∈ T_alt := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl, by omega, fun j hj ↦ ?_⟩
    have hj012 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj012 with rfl | rfl | rfl
    · simpa using hf0
    · simpa using hf1
    · simpa using hf2
  let t := T_alt.max' ⟨1, hT1⟩
  have ht_mem := Finset.mem_filter.mp (Finset.max'_mem T_alt ⟨1, hT1⟩)
  obtain ⟨ht1, hm_le, halt⟩ := ht_mem.2
  let m := 2 * t
  have hm_ge : 2 ≤ m := by dsimp [m]; omega
  let s := k - m + 1
  have hs4 : 4 ≤ s := by dsimp [s, m]; omega
  have hsk : s < k := by dsimp [s, m]; omega
  let V₁ : Set (Fin k) := {i : Fin k | i.1 ≤ m}
  let V₂ : Set (Fin k) := {i : Fin k | i.1 = 0 ∨ m ≤ i.1}
  let X : Set (Fin k) := {0, ⟨m, by omega⟩}
  have hsep : IsCutSeparation (cycleGraph k) X V₁ V₂ := by
    refine isCutSeparation_iff.mpr ⟨?_, ?_, fun u v huv ↦ ?_⟩
    · ext i; simp only [V₁, V₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
    · ext i; simp only [V₁, V₂, X, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.ext_iff, Fin.val_zero]; omega
    · rw [cycleGraph_adj_iff_add (by omega)] at huv
      have hpair : ∀ w : Fin k,
          (w + ⟨1, by omega⟩ ∈ V₁ ∧ w ∈ V₁) ∨ (w + ⟨1, by omega⟩ ∈ V₂ ∧ w ∈ V₂) := fun w ↦ by
        by_cases hwm : w.1 < m
        · left; simp only [V₁, Set.mem_ofPred_eq, Fin.val_add]
          rw [Nat.mod_eq_of_lt (by dsimp [m] at *; omega)]; omega
        · right; simp only [V₂, Set.mem_ofPred_eq, Fin.val_add]
          by_cases hwk : w.1 = k - 1
          · rw [hwk, show k - 1 + 1 = k by omega, Nat.mod_self]; dsimp [m] at *; omega
          · have := w.isLt; rw [Nat.mod_eq_of_lt (by omega)]; omega
      rcases huv with rfl | rfl
      · exact hpair v
      · exact (hpair u).imp (fun h ↦ h.symm) (fun h ↦ h.symm)
  let hfun : Fin k → ℕ := fun i ↦ if i = 0 ∨ i = ⟨m, by omega⟩ then b / 2 else 0
  let e₁ := cycleArcIso (k := k) (m := 2 * t + 1) (by omega) 0 V₁ (fun u ↦ by
    simp only [V₁, Set.mem_ofPred_eq, sub_zero]; dsimp [m]; omega)
  have he₁_val : ∀ j : Fin (2 * t + 1), (e₁ j).1 = ⟨j.1, by omega⟩ := fun j ↦
    Fin.ext (by rw [cycleArcIso_val]; simp)
  have hSE : StronglyExtendable ((cycleGraph k).induce V₁) (Subtype.val ⁻¹' X)
      (fun u ↦ f₁ u.1) (fun _ ↦ b) (fun u ↦ hfun u.1) := by
    have hraw := stronglyExtendable_induce_alternatingPath (s := t) hab e₁ (f := f₁)
      (g := fun _ ↦ b) (h := hfun)
      (fun j ↦ by rw [he₁_val j]; exact halt j.1 (by omega))
      (fun _ ↦ rfl)
      (fun j ↦ by
        have h0 : (e₁ j).1 = 0 ↔ j = 0 := by
          rw [he₁_val j]; simp only [Fin.ext_iff, Fin.val_zero]
        have hm' : (e₁ j).1 = ⟨m, by omega⟩ ↔ j.1 = 2 * t := by
          rw [he₁_val j, Fin.ext_iff]
        simp only [hfun, h0, hm'])
    have hX : ({(e₁ 0).1, (e₁ ⟨2 * t, by omega⟩).1} : Set (Fin k)) = X := by
      rw [he₁_val 0, he₁_val ⟨2 * t, by omega⟩]; rfl
    rwa [hX] at hraw
  let e₂ := cycleArcIso (k := k) (m := s) hsk ⟨m, by omega⟩ V₂ (fun u ↦ by
    simp only [V₂, Set.mem_ofPred_eq]
    by_cases hm' : m ≤ u.1
    · rw [Fin.sub_val_of_le (a := u) (b := ⟨m, by omega⟩) hm']
      dsimp only [s]; have := u.isLt; omega
    · have hlt : u < ⟨m, by omega⟩ := by simp only [Fin.lt_def]; omega
      rw [Fin.coe_sub_iff_lt.mpr hlt]; dsimp only [s]; omega)
  let f₀' : Fin s → ℕ := fun j ↦ f₁ (e₂ j).1
  have he₂_val : ∀ j : Fin s, (e₂ j).1 =
      if h : j.1 + 1 = s then 0 else ⟨m + j.1, by dsimp [s] at *; have := j.2; omega⟩ := by
    intro j
    by_cases hjs : j.1 + 1 = s
    · simp only [hjs, ↓reduceDIte]
      refine Fin.ext (by
        rw [cycleArcIso_val, Fin.val_add, Fin.val_zero]; dsimp only
        rw [show m + j.1 = k by dsimp [s] at hjs; omega, Nat.mod_self])
    · simp only [hjs, ↓reduceDIte]
      have hlt : m + j.1 < k := by dsimp [s] at hjs; have := j.2; omega
      exact Fin.ext (by rw [cycleArcIso_val]; simp [Fin.val_add, Nat.mod_eq_of_lt hlt])
  have he₂_step : ∀ (j : ℕ) (hj : j + 1 < s),
      (e₂ ⟨j + 1, hj⟩).1 = (e₂ ⟨j, by omega⟩).1 + ⟨1, by omega⟩ := fun j hj ↦ by
    rw [cycleArcIso_val, cycleArcIso_val, add_assoc]; congr 1
    exact Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : j + 1 < k)])
  have hG₂ : ((cycleGraph k).induce V₂).IsMultiDpColorable
      (fun u ↦ cutReducedListSize (cycleGraph k) X V₂ f₁ hfun u.1)
      (fun u ↦ cutReducedTargetSize X (fun _ ↦ b) hfun u.1) := by
    rw [← SimpleGraph.Iso.isMultiDpColorable_iff e₂]
    have hX_mem : ∀ j : Fin s, (e₂ j).1 ∈ X ↔ j.1 = 0 ∨ j.1 + 1 = s := fun j ↦ by
      rw [he₂_val j]; split_ifs with hjs
      · simp [X, hjs]
      · simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_zero]
        dsimp [s] at *; omega
    have h0X : (0 : Fin k) ∈ X := Or.inl rfl
    have hmX : (⟨m, by omega⟩ : Fin k) ∈ X := Or.inr rfl
    have hsub0 : (0 : Fin k) - ⟨1, by omega⟩ = ⟨k - 1, by omega⟩ := by
      rw [sub_eq_iff_eq_add]
      exact Fin.ext (by simp [Fin.val_add, Nat.sub_add_cancel (by omega : 1 ≤ k)])
    have hf_eq : (fun u : V₂ ↦ cutReducedListSize (cycleGraph k) X V₂ f₁ hfun u.1) ∘ e₂ =
        subEnds s b f₀' := by
      funext j
      dsimp only [Function.comp_apply]
      rw [cutReducedListSize_of_mem (e₂ j).2,
        cycleGraph_neighborFinset_eq (by omega) (e₂ j).1,
        Finset.filter_insert, Finset.filter_singleton]
      have hv := he₂_val j
      have hx_iff : (e₂ j).1 ∈ X ↔ j.1 = 0 ∨ j.1 + 1 = s := hX_mem j
      by_cases hj0 : j.1 = 0
      · have hxm : (e₂ j).1 ∈ X := hx_iff.mpr (Or.inl hj0)
        have hv' : (e₂ j).1 = ⟨m, by omega⟩ := by
          rw [hv]; split_ifs with h <;> [omega; exact Fin.ext (by simp [hj0])]
        rw [hv'] at hxm ⊢
        have h1 : ((⟨m, by omega⟩ : Fin k) - ⟨1, by omega⟩) ∉ X := by
          have hle : (⟨1, by omega⟩ : Fin k) ≤ ⟨m, by omega⟩ :=
            Fin.le_def.mpr (by change 1 ≤ m; omega)
          simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_zero]
          rw [Fin.sub_val_of_le hle]; dsimp; omega
        have h2 : ((⟨m, by omega⟩ : Fin k) + ⟨1, by omega⟩) ∉ X := by
          simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_add,
            Fin.val_zero]
          rw [Nat.mod_eq_of_lt (by omega : m + 1 < k)]; omega
        simp only [hxm, h1, h2, ↓reduceIte, Finset.sum_empty, add_zero, hfun, subEnds,
          show j.1 ≤ 1 ∨ s - 2 ≤ j.1 from Or.inl (by omega)]
        simp [f₀', hv']
      · by_cases hjs : j.1 + 1 = s
        · have hxm : (e₂ j).1 ∈ X := hx_iff.mpr (Or.inr hjs)
          have hv' : (e₂ j).1 = 0 := by rw [hv]; simp [hjs]
          rw [hv'] at hxm ⊢
          have h1 : ((0 : Fin k) - ⟨1, by omega⟩) ∉ X := by
            rw [hsub0]; simp [X, Fin.ext_iff]; omega
          have h2 : ((0 : Fin k) + ⟨1, by omega⟩) ∉ X := by
            simp [X, Fin.ext_iff]; omega
          simp only [hxm, h1, h2, ↓reduceIte, Finset.sum_empty, add_zero, hfun, subEnds,
            show j.1 ≤ 1 ∨ s - 2 ≤ j.1 from Or.inr (by omega)]
          simp [f₀', hv']
        · have hxm : (e₂ j).1 ∉ X := by rw [hx_iff]; omega
          have hv' : (e₂ j).1 = ⟨m + j.1, by dsimp [s] at *; have := j.2; omega⟩ := by
            rw [hv]; simp [hjs]
          rw [hv'] at hxm ⊢
          by_cases hj1 : j.1 = 1
          · have h1 : (⟨m + j.1, by dsimp [s] at *; omega⟩ - ⟨1, by omega⟩ : Fin k) =
                ⟨m, by omega⟩ := by
              have hle : (⟨1, by omega⟩ : Fin k) ≤ ⟨m + j.1, by dsimp [s] at *; omega⟩ :=
                Fin.le_def.mpr (by change 1 ≤ m + j.1; omega)
              rw [Fin.ext_iff, Fin.sub_val_of_le hle]; dsimp; omega
            have h2 : (⟨m + j.1, by dsimp [s] at *; omega⟩ + ⟨1, by omega⟩ : Fin k) ∉ X := by
              simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_add,
                Fin.val_zero]
              rw [Nat.mod_eq_of_lt (by dsimp [s] at *; omega)]; omega
            simp only [hxm, h1, hmX, h2, ↓reduceIte, hfun, subEnds,
              show j.1 ≤ 1 ∨ s - 2 ≤ j.1 from Or.inl (by omega)]
            simp [f₀', hv']
          · by_cases hjs2 : j.1 + 2 = s
            · have h1 : (⟨m + j.1, by dsimp [s] at *; omega⟩ - ⟨1, by omega⟩ : Fin k) ∉ X := by
                have hle : (⟨1, by omega⟩ : Fin k) ≤ ⟨m + j.1, by dsimp [s] at *; omega⟩ :=
                  Fin.le_def.mpr (by change 1 ≤ m + j.1; omega)
                simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_zero]
                rw [Fin.sub_val_of_le hle]; dsimp [s] at *; omega
              have h2 : (⟨m + j.1, by dsimp [s] at *; omega⟩ + ⟨1, by omega⟩ : Fin k) = 0 :=
                Fin.ext (by
                  rw [Fin.val_add, Fin.val_zero]; dsimp only
                  rw [show m + j.1 + 1 = k by dsimp [s] at *; omega, Nat.mod_self])
              simp only [hxm, h1, h2, h0X, ↓reduceIte, Finset.sum_singleton, hfun, subEnds,
                show j.1 ≤ 1 ∨ s - 2 ≤ j.1 from Or.inr (by omega)]
              simp [f₀', hv']
            · have h1 : (⟨m + j.1, by dsimp [s] at *; omega⟩ - ⟨1, by omega⟩ : Fin k) ∉ X := by
                have hle : (⟨1, by omega⟩ : Fin k) ≤ ⟨m + j.1, by dsimp [s] at *; omega⟩ :=
                  Fin.le_def.mpr (by change 1 ≤ m + j.1; omega)
                simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_zero]
                rw [Fin.sub_val_of_le hle]; dsimp [s] at *; omega
              have h2 : (⟨m + j.1, by dsimp [s] at *; omega⟩ + ⟨1, by omega⟩ : Fin k) ∉ X := by
                simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_add,
                  Fin.val_zero]
                rw [Nat.mod_eq_of_lt (by dsimp [s] at *; omega)]; dsimp [s] at *; omega
              have hnot : ¬ (j.1 ≤ 1 ∨ s - 2 ≤ j.1) := by omega
              simp only [hxm, h1, h2, ↓reduceIte, Finset.sum_empty, add_zero, subEnds, hnot]
              simp [f₀', hv']
    have hg_eq : (fun u : V₂ ↦ cutReducedTargetSize X (fun _ ↦ b) hfun u.1) ∘ e₂ =
        endTarget s b := by
      funext j; dsimp only [Function.comp_apply]
      by_cases hX : (e₂ j).1 ∈ X
      · have hj : j.1 = 0 ∨ j.1 + 1 = s := (hX_mem j).mp hX
        have hor : (e₂ j).1 = 0 ∨ (e₂ j).1 = ⟨m, by omega⟩ := hX
        rw [cutReducedTargetSize_of_mem hX]
        dsimp only [hfun, endTarget]
        simp only [hor, hj, ↓reduceIte]
      · have hj : ¬ (j.1 = 0 ∨ j.1 + 1 = s) := fun h ↦ hX ((hX_mem j).mpr h)
        rw [cutReducedTargetSize_of_notMem hX]
        dsimp only [endTarget]
        simp only [hj, ↓reduceIte]
    rw [hf_eq, hg_eq]
    have hfm : f₁ ⟨m, by omega⟩ = a - 2 * b := by
      have hm_eq : (⟨m, by omega⟩ : Fin k) = ⟨2 * t, by omega⟩ := Fin.ext rfl
      rw [hm_eq]
      simpa [even_two_mul t] using halt (2 * t) le_rfl
    intro C' ℋ' hcov'
    refine isMultiDpColorable_subcase4b_path s hs4 hb hab f₀' (fun j ↦ hf₁_val _) ?_ ?_ ?_ ?_
      (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j hj1 hj2 hj ↦ ?_) (fun hs4' ↦ ?_) ℋ' hcov'
    · have he0 : (e₂ 0).1 = ⟨m, by omega⟩ := by
        rw [he₂_val]; simp [show 0 + 1 ≠ s by omega]
      dsimp [f₀']; rw [he0]; exact hfm
    · have he0 : (e₂ 0).1 = ⟨m, by omega⟩ := by
        rw [he₂_val]; simp [show 0 + 1 ≠ s by omega]
      have he1 : (e₂ ⟨1, by omega⟩).1 = ⟨m, by omega⟩ + ⟨1, by omega⟩ := by
        simpa [he0] using he₂_step 0 (by omega)
      dsimp [f₀']; rw [he1]
      rcases hf₁_val (⟨m, by omega⟩ + ⟨1, by omega⟩) with h | h
      · exact absurd ⟨hfm, h⟩ (hno2 ⟨m, by omega⟩)
      · exact h
    · have hes2 : (e₂ ⟨s - 2, by omega⟩).1 = ⟨k - 1, by omega⟩ := by
        rw [he₂_val]; simp [show s - 2 + 1 ≠ s by omega]
        dsimp [s]; have : m ≤ k - 3 := hm_le; omega
      dsimp [f₀']; rw [hes2]; exact hfk1
    · have hes1 : (e₂ ⟨s - 1, by omega⟩).1 = 0 := by
        rw [he₂_val]; simp [show s - 1 + 1 = s by omega]
      dsimp [f₀']; rw [hes1]; exact hf0
    · dsimp [f₀']; rw [he₂_step j hj]; exact hno2 _
    · have h1 := he₂_step j (by omega)
      have h2 := he₂_step (j + 1) hj
      have h2' : (e₂ ⟨j + 2, hj⟩).1 = (e₂ ⟨j, by omega⟩).1 + ⟨2, by omega⟩ := by
        rw [h2, h1, add_assoc]; congr 1
        exact Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < k)])
      dsimp [f₀']; rw [h1, h2']; exact hno3 _
    · have h1 : (e₂ ⟨j - 2, by omega⟩).1 = (e₂ ⟨j, by omega⟩).1 - ⟨2, by omega⟩ := by
        have hstep2 : (e₂ ⟨j, by omega⟩).1 = (e₂ ⟨j - 2, by omega⟩).1 + ⟨2, by omega⟩ := by
          have ha := he₂_step (j - 2) (by omega)
          have hb' := he₂_step (j - 1) (by omega)
          have heq1 : (⟨j - 2 + 1, by omega⟩ : Fin s) = ⟨j - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have heq2 : (⟨j - 1 + 1, by omega⟩ : Fin s) = ⟨j, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq2] at hb'; rw [heq1] at ha; rw [hb', ha, add_assoc]; congr 1
          exact Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < k)])
        exact eq_sub_of_add_eq hstep2.symm
      have h2 : (e₂ ⟨j + 2, hj2⟩).1 = (e₂ ⟨j, by omega⟩).1 + ⟨2, by omega⟩ := by
        have ha := he₂_step j (by omega)
        have hb' := he₂_step (j + 1) hj2
        rw [hb', ha, add_assoc]; congr 1
        exact Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < k)])
      dsimp [f₀'] at hj ⊢; rw [h1, h2]; exact hno_iso _ hj
    · have hes3 : (e₂ ⟨s - 3, by omega⟩).1 = ⟨k - 2, by omega⟩ := by
        rw [he₂_val]; simp [show s - 3 + 1 ≠ s by omega]
        dsimp [s]; have : m ≤ k - 3 := hm_le; omega
      constructor
      · by_cases hm4 : m = k - 4
        · have he2 : (e₂ ⟨2, by omega⟩).1 = ⟨k - 2, by omega⟩ := by
            rw [he₂_val]; simp [show 2 + 1 ≠ s by omega]; omega
          dsimp [f₀']; rw [he2]; exact hfk2
        · have he2 : (e₂ ⟨2, by omega⟩).1 = ⟨m + 2, by dsimp [s] at hs4'; omega⟩ := by
            rw [he₂_val]; simp [show 2 + 1 ≠ s by omega]
          dsimp [f₀']; rw [he2]
          rcases hf₁_val ⟨m + 2, by dsimp [s] at hs4'; omega⟩ with h | h
          · exfalso
            have ht1_mem : t + 1 ∈ T_alt := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [m] at *; omega),
                by omega, by dsimp [s, m] at *; omega, fun j hj ↦ ?_⟩
              by_cases hj_le : j ≤ 2 * t
              · exact halt j hj_le
              · have hj_cases : j = 2 * t + 1 ∨ j = 2 * t + 2 := by omega
                rcases hj_cases with rfl | rfl
                · have hnot : ¬ Even (2 * t + 1) := by intro ⟨r, hr⟩; omega
                  simp only [hnot, ↓reduceIte]
                  rcases hf₁_val ⟨m + 1, by omega⟩ with hbad | hok
                  · have hstep1 :
                        (⟨m + 1, by omega⟩ : Fin k) = ⟨m, by omega⟩ + ⟨1, by omega⟩ :=
                      Fin.ext (by
                        rw [Fin.val_add]; dsimp only
                        rw [Nat.mod_eq_of_lt (by dsimp [m] at *; omega)])
                    exact absurd ⟨hfm, hstep1 ▸ hbad⟩ (hno2 ⟨m, by omega⟩)
                  · exact hok
                · have hev : Even (2 * t + 2) := ⟨t + 1, by omega⟩
                  simp only [hev, ↓reduceIte]; exact h
            exact absurd (Finset.le_max' T_alt (t + 1) ht1_mem) (by dsimp [t]; omega)
          · exact h
      · dsimp [f₀']; rw [hes3]; exact hfk2
  intro C ℋ hcov
  exact stronglyExtendable_cut_dpColorable hsep (fun v hv ↦ by
    rcases hv with rfl | rfl <;> (dsimp only [hfun]; split_ifs <;> omega)) hSE hG₂ ℋ hcov

end CycleHelpers

/-! ### Lemma 3.2: `(3, 4)`-Cycles -/

section Lemma32

/-- Lemma 3.2, unified `(a, b)` form: every `(a - 2b, a - b)`-cycle of
length `k ≥ 4` (`7 * b ≤ 2 * a`) is `(f, b)`-DP-colorable. -/
theorem isMultiDpColorable_cycle_3_4 :
    ∀ {k a b : ℕ} (hk : 4 ≤ k), 7 * b ≤ 2 * a → ∀ f : Fin k → ℕ,
      (∀ i : Fin k, f i = a - 2 * b ∨ a - b ≤ f i) →
      (∀ i : Fin k, 2 * a - 3 * b ≤ f i + f (i + ⟨1, by omega⟩)) →
      (cycleGraph k).IsMultiDpColorable f (fun _ ↦ b) := by
  classical
  intro k a b hk hab f hf_val hf_sum
  have : NeZero k := ⟨by omega⟩
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · intro C ℋ hcov; exact isMultiDpColorable_zero_right (cycleGraph k) f ℋ hcov
  let f₀ : Fin k → ℕ := fun i ↦ if f i = a - 2 * b then a - 2 * b else a - b
  have hf₀_le : f₀ ≤ f := fun i ↦ by
    dsimp only [f₀]; split_ifs with h
    · exact le_of_eq h.symm
    · exact (hf_val i).resolve_left h
  intro C ℋ hcov
  refine IsMultiDpColorable.mono_left hf₀_le ?_ ℋ hcov
  have hf₀_val : ∀ i : Fin k, f₀ i = a - 2 * b ∨ f₀ i = a - b := fun i ↦ by
    dsimp only [f₀]; split_ifs <;> simp
  have hne_ab : a - 2 * b ≠ a - b := by omega
  have hf₀_eq : ∀ {i}, f₀ i = a - 2 * b → f i = a - 2 * b := fun {i} h ↦ by
    dsimp only [f₀] at h; split_ifs at h with hi
    · exact hi
    · exact absurd h.symm hne_ab
  have hno2 : ∀ i : Fin k, ¬ (f₀ i = a - 2 * b ∧ f₀ (i + ⟨1, by omega⟩) = a - 2 * b) := by
    intro i ⟨h1, h2⟩
    have hsum := hf_sum i
    rw [hf₀_eq h1, hf₀_eq h2] at hsum; omega
  let S₃ : Finset (Fin k) := Finset.univ.filter fun i ↦ f₀ i = a - 2 * b
  obtain hcase1 | hcase1 := le_or_gt S₃.card 1
  · obtain ⟨r, hr⟩ : ∃ r : Fin k, ∀ j : Fin k, j ≠ r → f₀ j = a - b := by
      by_cases hne : S₃.Nonempty
      · obtain ⟨r, hr⟩ := hne
        refine ⟨r, fun j hj ↦ (hf₀_val j).resolve_left fun hj3 ↦ ?_⟩
        exact hj (Finset.card_le_one.mp hcase1
          j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj3⟩) r hr)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨0, fun j _ ↦ (hf₀_val j).resolve_left fun hj3 ↦ ?_⟩
        have hmem : j ∈ S₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj3⟩
        rw [hne] at hmem; exact Finset.notMem_empty _ hmem
    apply isMultiDpColorable_cycle_rot r
    let f₁ : Fin k → ℕ := fun i ↦ if i = 0 then a - 2 * b else a - b
    have hf₁_le : f₁ ≤ fun i ↦ f₀ (i + r) := fun i ↦ by
      dsimp only [f₁]; split_ifs with h0
      · rcases hf₀_val (i + r) with h | h <;> omega
      · rw [hr (i + r) (by simpa using h0)]
    intro C₁ ℋ₁ hcov₁
    exact IsMultiDpColorable.mono_left hf₁_le (isMultiDpColorable_cycle_run3 hk hab f₁
      (fun i ↦ by dsimp only [f₁]; split_ifs <;> simp)
      (fun i ⟨h1, h2⟩ ↦ by
        dsimp only [f₁] at h1 h2
        split_ifs at h1 with hi0
        · subst hi0; simp [Fin.ext_iff] at h2
          exact hne_ab h2.symm
        · exact absurd h1.symm hne_ab)
      (by dsimp [f₁]) (by dsimp [f₁]) (by dsimp [f₁]) (by dsimp [f₁])) ℋ₁ hcov₁
  · have hS₃_ge2 : 2 ≤ S₃.card := by omega
    rcases Classical.em (∃ i : Fin k, f₀ i = a - 2 * b ∧
        f₀ (i + ⟨2, by omega⟩) = a - b ∧ f₀ (i - ⟨2, by omega⟩) = a - b) with hcase2 | hcase2
    · obtain ⟨i₀, hi0, hi2p, hi2m⟩ := hcase2
      have hk5 : 5 ≤ k := by
        by_contra hk4
        have hk_eq : k = 4 := by omega
        subst hk_eq
        obtain ⟨y, hy⟩ := Finset.exists_mem_ne (by omega : 1 < S₃.card) i₀
        have hy3 : f₀ y = a - 2 * b := (Finset.mem_filter.mp hy.1).2
        have hne0 : (y - i₀).1 ≠ 0 := fun h ↦ hy.2 (eq_of_sub_eq_zero (Fin.ext h))
        have hlt := (y - i₀).isLt
        have hy_cases : y = i₀ + 1 ∨ y = i₀ + 2 ∨ y = i₀ + 3 := by
          rcases (by omega : (y - i₀).1 = 1 ∨ (y - i₀).1 = 2 ∨ (y - i₀).1 = 3) with h | h | h
          · left; rw [add_comm, ← sub_eq_iff_eq_add]; exact Fin.ext h
          · right; left; rw [add_comm, ← sub_eq_iff_eq_add]; exact Fin.ext h
          · right; right; rw [add_comm, ← sub_eq_iff_eq_add]; exact Fin.ext h
        rcases hy_cases with rfl | rfl | rfl
        · exact hno2 i₀ ⟨hi0, hy3⟩
        · have : i₀ + 2 = i₀ + ⟨2, by decide⟩ := rfl
          rw [this, hi2p] at hy3; exact hne_ab hy3.symm
        · have hadd : i₀ + 3 + ⟨1, by decide⟩ = i₀ := by
            rw [add_assoc, show (3 : Fin 4) + ⟨1, by decide⟩ = 0 from rfl, add_zero]
          exact hno2 (i₀ + 3) ⟨hy3, by rwa [hadd]⟩
      apply isMultiDpColorable_cycle_rot i₀
      let f₁ : Fin k → ℕ := fun j ↦ f₀ (j + i₀)
      have hf₁_0 : f₁ 0 = a - 2 * b := by dsimp [f₁]; simpa using hi0
      have hf₁_1 : f₁ ⟨1, by omega⟩ = a - b :=
        (hf₀_val _).resolve_left fun h ↦ hno2 i₀ ⟨hi0, by simpa [f₁, add_comm] using h⟩
      have hk1_zero : (⟨k - 1, by omega⟩ : Fin k) + ⟨1, by omega⟩ = 0 := Fin.ext (by
        rw [Fin.val_add, Fin.val_zero]; dsimp only
        rw [Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_self])
      have hf₁_k1 : f₁ ⟨k - 1, by omega⟩ = a - b := (hf₀_val _).resolve_left fun h ↦ by
        have hadj : (⟨k - 1, by omega⟩ + i₀) + ⟨1, by omega⟩ = i₀ := by
          rw [add_right_comm, hk1_zero, zero_add]
        exact hno2 _ ⟨h, by rwa [hadj]⟩
      have hf₁_2 : f₁ ⟨2, by omega⟩ = a - b := by
        dsimp [f₁]; rwa [add_comm]
      have hf₁_k2 : f₁ ⟨k - 2, by omega⟩ = a - b := by
        have heq : (⟨k - 2, by omega⟩ : Fin k) + i₀ = i₀ - ⟨2, by omega⟩ := by
          have hzero : (⟨k - 2, by omega⟩ : Fin k) + ⟨2, by omega⟩ = 0 := Fin.ext (by
            rw [Fin.val_add, Fin.val_zero]; dsimp only
            rw [Nat.sub_add_cancel (by omega : 2 ≤ k), Nat.mod_self])
          rw [eq_sub_iff_add_eq, add_right_comm, hzero, zero_add]
        dsimp [f₁]; rwa [heq]
      let f' : Fin k → ℕ := fun v ↦
        if v = 0 then a - 3 * b else if (cycleGraph k).Adj 0 v then a - 2 * b else f₁ v
      let g' : Fin k → ℕ := fun v ↦ if v = 0 then 0 else b
      apply isMultiDpColorable_of_choose_avoid_finset (G := cycleGraph k) (u := 0) (W := ∅)
        (Finset.notMem_empty 0) (s := b) (f := f₁) (g := fun _ ↦ b) (f' := f') (g' := g')
        le_rfl (by simp [hf₁_0]; omega)
        (fun v ↦ by
          dsimp only [f']
          by_cases hv0 : v = 0
          · simp only [hv0, ↓reduceIte, hf₁_0]; omega
          · by_cases hadj : (cycleGraph k).Adj 0 v
            · simp only [hv0, hadj, Finset.notMem_empty, not_false_eq_true, true_and, ↓reduceIte]
              rw [cycleGraph_adj_iff_add (by omega)] at hadj
              rcases hadj with h | h
              · have hv : v = ⟨k - 1, by omega⟩ := by
                  rw [eq_sub_of_add_eq h.symm, sub_eq_iff_eq_add, hk1_zero]
                rw [hv, hf₁_k1]; omega
              · have hv : v = ⟨1, by omega⟩ := by simpa using h
                rw [hv, hf₁_1]; omega
            · simp only [hv0, hadj, and_false, ↓reduceIte, le_rfl])
        (fun v ↦ by dsimp only [g']; split_ifs <;> simp)
      apply isMultiDpColorable_of_target_zero (u := 0) (f := f') (g := g') (by simp [g'])
      let e := cycleArcIso (k := k) (m := k - 1) (by omega) ⟨1, by omega⟩ ({0}ᶜ : Set (Fin k))
        (fun u ↦ by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_zero]
          by_cases h1 : 1 ≤ u.1
          · rw [Fin.sub_val_of_le (a := u) (b := ⟨1, by omega⟩) h1]
            dsimp only; have := u.isLt; omega
          · have hlt : u < ⟨1, by omega⟩ := by simp only [Fin.lt_def]; omega
            rw [Fin.coe_sub_iff_lt.mpr hlt]; dsimp only; omega)
      have hg' : (fun v : ({0}ᶜ : Set (Fin k)) ↦ g' v.1) = fun _ ↦ b :=
        funext fun v ↦ by have hv : v.1 ≠ 0 := v.2; simp [g', hv]
      intro C' ℋ' hcov'
      rw [hg']
      refine isMultiDpColorable_induce_path_3_4 (by omega) hab e f' (fun j ↦ ?_) (fun j hj ↦ ?_)
        ℋ' hcov'
      · dsimp only [f', f₁]; split_ifs with h0
        · exact absurd h0 (e j).2
        · left; rfl
        · rcases hf₀_val ((e j).1 + i₀) with h | h <;> [left; right] <;> omega
      · have hstep : (e ⟨j.1 + 1, hj⟩).1 = (e j).1 + ⟨1, by omega⟩ := by
          rw [cycleArcIso_val, cycleArcIso_val, add_assoc]; congr 1
          exact Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : j.1 + 1 < k)])
        have he1 : (e ⟨0, by omega⟩).1 = ⟨1, by omega⟩ :=
          Fin.ext (by rw [cycleArcIso_val]; simp)
        have he2 : (e ⟨1, by omega⟩).1 = ⟨2, by omega⟩ :=
          Fin.ext (by rw [cycleArcIso_val]; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < k)])
        have hek2 : (e ⟨k - 3, by omega⟩).1 = ⟨k - 2, by omega⟩ := Fin.ext (by
          rw [cycleArcIso_val]
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 + (k - 3) < k)]; omega)
        have hek1 : (e ⟨k - 2, by omega⟩).1 = ⟨k - 1, by omega⟩ := Fin.ext (by
          rw [cycleArcIso_val]
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 + (k - 2) < k)]; omega)
        have hadj0 : ∀ u : Fin k, (cycleGraph k).Adj 0 u ↔
            u = ⟨1, by omega⟩ ∨ u = ⟨k - 1, by omega⟩ := fun u ↦ by
          rw [cycleGraph_adj_iff_add (by omega)]
          constructor <;> rintro (h | h)
          · right; rw [eq_sub_of_add_eq h.symm, sub_eq_iff_eq_add, hk1_zero]
          · exact Or.inl (by simpa using h)
          · exact Or.inr (by simpa using h)
          · left; rw [h, hk1_zero]
        by_cases hj0 : j.1 = 0
        · have hej : (e j).1 = ⟨1, by omega⟩ :=
            (congrArg (fun x ↦ (e x).1) (Fin.ext hj0)).trans he1
          have hej1 : (e ⟨j.1 + 1, hj⟩).1 = ⟨2, by omega⟩ :=
            (congrArg (fun x ↦ (e x).1) (Fin.ext (by dsimp; omega))).trans he2
          have hna : ¬ (cycleGraph k).Adj 0 ⟨2, by omega⟩ := by
            rw [hadj0]; rintro (h | h) <;> (have := congrArg Fin.val h; dsimp at this; omega)
          have h1ne0 : (⟨1, by omega⟩ : Fin k) ≠ 0 :=
            Fin.ne_of_val_ne (by rw [Fin.val_zero]; change 1 ≠ 0; omega)
          have h2ne0 : (⟨2, by omega⟩ : Fin k) ≠ 0 :=
            Fin.ne_of_val_ne (by rw [Fin.val_zero]; change 2 ≠ 0; omega)
          dsimp only [f']
          simp only [hej, hej1, h1ne0, h2ne0, hna, (hadj0 _).mpr (Or.inl rfl),
            ↓reduceIte, hf₁_2]
          omega
        · by_cases hjk : j.1 + 2 = k - 1
          · have hej : (e j).1 = ⟨k - 2, by omega⟩ :=
              (congrArg (fun x ↦ (e x).1) (Fin.ext (by dsimp; omega))).trans hek2
            have hej1 : (e ⟨j.1 + 1, hj⟩).1 = ⟨k - 1, by omega⟩ :=
              (congrArg (fun x ↦ (e x).1) (Fin.ext (by dsimp; omega))).trans hek1
            have hna : ¬ (cycleGraph k).Adj 0 ⟨k - 2, by omega⟩ := by
              rw [hadj0]; rintro (h | h) <;> (have := congrArg Fin.val h; dsimp at this; omega)
            have hk2ne0 : (⟨k - 2, by omega⟩ : Fin k) ≠ 0 :=
              Fin.ne_of_val_ne (by rw [Fin.val_zero]; dsimp; omega)
            have hk1ne0 : (⟨k - 1, by omega⟩ : Fin k) ≠ 0 :=
              Fin.ne_of_val_ne (by rw [Fin.val_zero]; dsimp; omega)
            dsimp only [f']
            simp only [hej, hej1, hk2ne0, hk1ne0, hna, (hadj0 _).mpr (Or.inr rfl),
              ↓reduceIte, hf₁_k2]
            omega
          · have hna1 : ¬ (cycleGraph k).Adj 0 (e j).1 := by
              rw [hadj0]; rintro (h | h)
              · rw [cycleArcIso_val, Fin.ext_iff, Fin.val_add,
                  Nat.mod_eq_of_lt (by omega : 1 + j.1 < k)] at h
                exact hj0 (by dsimp at h; omega)
              · rw [cycleArcIso_val, Fin.ext_iff, Fin.val_add,
                  Nat.mod_eq_of_lt (by omega : 1 + j.1 < k)] at h
                dsimp at h; omega
            have hna2 : ¬ (cycleGraph k).Adj 0 (e ⟨j.1 + 1, hj⟩).1 := by
              rw [hadj0]; rintro (h | h)
              · rw [cycleArcIso_val, Fin.ext_iff, Fin.val_add,
                  Nat.mod_eq_of_lt (by omega : 1 + (j.1 + 1) < k)] at h
                dsimp at h; omega
              · rw [cycleArcIso_val, Fin.ext_iff, Fin.val_add,
                  Nat.mod_eq_of_lt (by omega : 1 + (j.1 + 1) < k)] at h
                exact hjk (by dsimp at h; omega)
            have hne0_1 : (e j).1 ≠ 0 := (e j).2
            have hne0_2 : (e ⟨j.1 + 1, hj⟩).1 ≠ 0 := (e ⟨j.1 + 1, hj⟩).2
            dsimp only [f']
            simp only [hne0_1, hne0_2, hna1, hna2, ↓reduceIte]
            dsimp only [f₁]; rw [hstep, add_right_comm]
            rcases hf₀_val ((e j).1 + i₀) with ha | ha <;>
              rcases hf₀_val ((e j).1 + i₀ + ⟨1, by omega⟩) with hb' | hb'
            · exact absurd ⟨ha, hb'⟩ (hno2 _)
            · omega
            · omega
            · omega
    · have hno_iso : ∀ i : Fin k, f₀ i = a - 2 * b →
          f₀ (i - ⟨2, by omega⟩) = a - 2 * b ∨ f₀ (i + ⟨2, by omega⟩) = a - 2 * b := by
        intro i hi
        by_contra hcon
        push Not at hcon
        exact hcase2 ⟨i, hi, (hf₀_val _).resolve_left hcon.2, (hf₀_val _).resolve_left hcon.1⟩
      rcases Classical.em (∃ v₀ : Fin k, f₀ v₀ = a - 2 * b ∧ f₀ (v₀ + ⟨1, by omega⟩) = a - b ∧
          f₀ (v₀ + ⟨2, by omega⟩) = a - b ∧ f₀ (v₀ + ⟨3, by omega⟩) = a - b) with hcase3 | hcase3
      · obtain ⟨v₀, hv0, hv1, hv2, hv3⟩ := hcase3
        apply isMultiDpColorable_cycle_rot v₀
        let f₁ : Fin k → ℕ := fun i ↦ f₀ (i + v₀)
        intro C₁ ℋ₁ hcov₁
        exact isMultiDpColorable_cycle_run3 hk hab f₁ (fun _ ↦ hf₀_val _)
          (fun i ↦ by dsimp only [f₁]; rw [add_right_comm]; exact hno2 _)
          (by simpa [f₁] using hv0) (by simpa [f₁, add_comm] using hv1)
          (by simpa [f₁, add_comm] using hv2) (by simpa [f₁, add_comm] using hv3) ℋ₁ hcov₁
      · have hno3 : ∀ i : Fin k, ¬ (f₀ i = a - b ∧ f₀ (i + ⟨1, by omega⟩) = a - b ∧
            f₀ (i + ⟨2, by omega⟩) = a - b) := by
          intro i ⟨hi0, hi1, hi2⟩
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < S₃.card)
          have hz3 : f₀ z = a - 2 * b := (Finset.mem_filter.mp hz).2
          let T : Finset (Fin k) := Finset.univ.filter fun t ↦ 1 ≤ t.1 ∧ f₀ (i - t) = a - 2 * b
          have hT_ne : T.Nonempty := by
            refine ⟨i - z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simpa using hz3⟩⟩
            have hne0 : i - z ≠ 0 := fun h ↦ by
              have hiz : i = z := eq_of_sub_eq_zero h
              rw [hiz, hz3] at hi0; exact hne_ab hi0
            exact Nat.pos_of_ne_zero (fun h ↦ hne0 (Fin.ext h))
          obtain ⟨t, ht_mem, ht_min⟩ := Finset.exists_min_image T Fin.val hT_ne
          obtain ⟨ht1, hft⟩ := (Finset.mem_filter.mp ht_mem).2
          let v₀ := i - t
          have hstep : ∀ (d : ℕ) (hd1 : 1 ≤ d) (hd3 : d ≤ 3),
              f₀ (v₀ + ⟨d, by omega⟩) = a - b := by
            intro d hd1 hd3
            by_cases hdt : d < t.1
            · let t' : Fin k := ⟨t.1 - d, by omega⟩
              have ht'_not : t' ∉ T := fun h ↦ absurd (ht_min t' h) (by dsimp [t']; omega)
              have heq : v₀ + ⟨d, by omega⟩ = i - t' := by
                have ht' : t' = t - ⟨d, by omega⟩ := by
                  have hle : (⟨d, by omega⟩ : Fin k) ≤ t :=
                    Fin.le_def.mpr (by change d ≤ t.1; omega)
                  exact Fin.ext (by rw [Fin.sub_val_of_le hle])
                dsimp [v₀]; rw [ht']; abel
              rw [heq]
              refine (hf₀_val _).resolve_left fun hbad ↦ ht'_not
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [t']; omega, hbad⟩)
            · have heq : v₀ + ⟨d, by omega⟩ = i + ⟨d - t.1, by omega⟩ := by
                have hadd : (⟨d, by omega⟩ : Fin k) = ⟨d - t.1, by omega⟩ + t := Fin.ext (by
                  rw [Fin.val_add]; dsimp only
                  rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel (by omega)])
                dsimp [v₀]; rw [sub_add_eq_add_sub, sub_eq_iff_eq_add, hadd, add_assoc]
              rw [heq]
              have hcases : d - t.1 = 0 ∨ d - t.1 = 1 ∨ d - t.1 = 2 := by omega
              rcases hcases with h | h | h <;> simp [h, hi0, hi1, hi2]
          exact hcase3 ⟨v₀, hft, hstep 1 le_rfl (by decide), hstep 2 (by decide) (by decide),
            hstep 3 (by decide) le_rfl⟩
        rcases Classical.em (∀ i : Fin k, ¬ (f₀ i = a - b ∧ f₀ (i + ⟨1, by omega⟩) = a - b)) with
          h4a | h4a
        · obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < S₃.card)
          have hz3 : f₀ z = a - 2 * b := (Finset.mem_filter.mp hz).2
          apply isMultiDpColorable_cycle_rot z
          let f₁ : Fin k → ℕ := fun i ↦ f₀ (i + z)
          intro C₁ ℋ₁ hcov₁
          exact isMultiDpColorable_cycle_subcase4a hk hab f₁ (fun _ ↦ hf₀_val _)
            (fun i ↦ by dsimp only [f₁]; rw [add_right_comm]; exact hno2 _)
            (fun i ↦ by dsimp only [f₁]; rw [add_right_comm]; exact h4a _)
            (by simpa [f₁] using hz3) ℋ₁ hcov₁
        · push Not at h4a
          obtain ⟨i₀, hi0, hi1⟩ := h4a
          have him1 : f₀ (i₀ - ⟨1, by omega⟩) = a - 2 * b :=
            (hf₀_val _).resolve_right fun h ↦ hno3 (i₀ - ⟨1, by omega⟩) ⟨h,
              by simpa using hi0, by
                have heq : i₀ - ⟨1, by omega⟩ + ⟨2, by omega⟩ = i₀ + ⟨1, by omega⟩ := by
                  have hsub : (⟨2, by omega⟩ : Fin k) - ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
                    Fin.ext (by
                      rw [Fin.sub_val_of_le (Fin.le_def.mpr (by change 1 ≤ 2; omega))]; rfl)
                  rw [sub_add_eq_add_sub, add_sub_assoc, hsub]
                rwa [heq]⟩
          have hip2 : f₀ (i₀ + ⟨2, by omega⟩) = a - 2 * b :=
            (hf₀_val _).resolve_right fun h ↦ hno3 i₀ ⟨hi0, hi1, h⟩
          let u := i₀ + ⟨2, by omega⟩
          have hu1 : f₀ (u + ⟨1, by omega⟩) = a - b :=
            (hf₀_val _).resolve_left fun h ↦ hno2 u ⟨hip2, h⟩
          have hu2 : f₀ (u + ⟨2, by omega⟩) = a - 2 * b := by
            rcases hno_iso u hip2 with h | h
            · have heq : u - ⟨2, by omega⟩ = i₀ := by simp [u]
              rw [heq, hi0] at h; exact absurd h.symm hne_ab
            · exact h
          apply isMultiDpColorable_cycle_rot u
          let f₁ : Fin k → ℕ := fun i ↦ f₀ (i + u)
          have hk1 : (⟨k - 1, by omega⟩ : Fin k) + u = i₀ + ⟨1, by omega⟩ := by
            dsimp [u]; rw [add_left_comm]; congr 1
            refine Fin.ext (by
              rw [Fin.val_add]; dsimp only
              rw [show k - 1 + 2 = k + 1 by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega : 1 < k)])
          have hk2 : (⟨k - 2, by omega⟩ : Fin k) + u = i₀ := by
            have hzero : (⟨k - 2, by omega⟩ : Fin k) + ⟨2, by omega⟩ = 0 := Fin.ext (by
              rw [Fin.val_add, Fin.val_zero]; dsimp only
              rw [Nat.sub_add_cancel (by omega : 2 ≤ k), Nat.mod_self])
            dsimp [u]; rw [add_left_comm, hzero, add_zero]
          have hk3 : (⟨k - 3, by omega⟩ : Fin k) + u = i₀ - ⟨1, by omega⟩ := by
            have hk3_aux : (⟨k - 3, by omega⟩ : Fin k) + ⟨2, by omega⟩ + ⟨1, by omega⟩ = 0 :=
              Fin.ext (by
                rw [Fin.val_add, Fin.val_add, Fin.val_zero]; dsimp only
                rw [Nat.mod_eq_of_lt (by omega : k - 3 + 2 < k),
                  show k - 3 + 2 + 1 = k by omega, Nat.mod_self])
            dsimp [u]; rw [eq_sub_iff_add_eq, add_left_comm, add_assoc, hk3_aux, add_zero]
          intro C₁ ℋ₁ hcov₁
          exact isMultiDpColorable_cycle_subcase4b hk hb hab f₁ (fun _ ↦ hf₀_val _)
            (fun i ↦ by dsimp only [f₁]; rw [add_right_comm]; exact hno2 _)
            (fun i ↦ by
              dsimp only [f₁]
              rw [add_right_comm i ⟨1, by omega⟩ u, add_right_comm i ⟨2, by omega⟩ u]
              exact hno3 _)
            (fun i hi ↦ by
              dsimp only [f₁] at hi ⊢
              rw [sub_add_eq_add_sub, add_right_comm i ⟨2, by omega⟩ u]
              exact hno_iso (i + u) hi)
            (by simpa [f₁] using hip2)
            (by dsimp [f₁]; rw [add_comm]; exact hu1)
            (by dsimp [f₁]; rw [add_comm]; exact hu2)
            (by dsimp [f₁]; rwa [hk1])
            (by dsimp [f₁]; rwa [hk2]) (by dsimp [f₁]; rwa [hk3]) ℋ₁ hcov₁

/-- Lemma 3.2, `(3 * m, 5 * m)` specialization. -/
theorem isMultiDpColorable_cycle_3m5m {k m : ℕ} (hk : 4 ≤ k) (f : Fin k → ℕ)
    (hf_val : ∀ i : Fin k, f i = 3 * m ∨ 5 * m ≤ f i)
    (hf_sum : ∀ i : Fin k, 8 * m ≤ f i + f (i + ⟨1, by omega⟩)) :
    (cycleGraph k).IsMultiDpColorable f (fun _ ↦ 2 * m) := by
  refine isMultiDpColorable_cycle_3_4 (a := 7 * m) (b := 2 * m) hk (by omega) f (fun i ↦ ?_)
    (fun i ↦ ?_)
  · rcases hf_val i with h | h <;> [left; right] <;> omega
  · have h := hf_sum i; omega

/-- Lemma 3.2, induced-subgraph transfer along
`cycleGraph k ≃g G.induce S`. -/
theorem isMultiDpColorable_induce_cycle_3_4 {V : Type*} {G : SimpleGraph V} {S : Set V}
    {k a b : ℕ} (hk : 4 ≤ k) (hab : 7 * b ≤ 2 * a) (e : cycleGraph k ≃g G.induce S)
    (f : V → ℕ) (hf_val : ∀ i : Fin k, f (e i).1 = a - 2 * b ∨ a - b ≤ f (e i).1)
    (hf_sum : ∀ i : Fin k, 2 * a - 3 * b ≤ f (e i).1 + f (e (i + ⟨1, by omega⟩)).1) :
    (G.induce S).IsMultiDpColorable (fun u ↦ f u.1) (fun _ ↦ b) :=
  (SimpleGraph.Iso.isMultiDpColorable_iff e).mp
    (isMultiDpColorable_cycle_3_4 hk hab (fun i ↦ f (e i).1) hf_val hf_sum)

end Lemma32

end Papers.arxiv_2201_12028
