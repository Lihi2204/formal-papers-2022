module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natasha Morrison, JD Nir, Sergey Norin, Paweł Rzążewski, and Alexandra Wesolek,
"Every graph is eventually Turán-good", arXiv:2208.08499, https://arxiv.org/abs/2208.08499
(J. Combin. Theory Ser. B, 2023-09-01, DOI https://doi.org/10.1016/j.jctb.2023.06.004).
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by or affiliation with the original authors or copyright holders is implied.
See README.md. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.TuranGood

import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Order.Partition.Equipartition
import Mathlib.Tactic.Positivity
import Papers.arxiv_2208_08499.Rebalance
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Multipartite Turán Comparison Lemma (`arXiv:2208.08499`, Lemma 2.4)

This module formalizes Lemma 2.4 of *Every graph is eventually Turán-good*
(`arXiv:2208.08499`), bounding `inj(H, T_r(n)) - inj(H, G)` from below in terms of
`e(T_r(n)) - e(G)` for any `r`-colorable `δ`-dense graph `G` (`0 < δ ≤ 1/4`) by induction on
`e(T_r(n)) - e(G)` using edge addition and vertex-rebalancing via a one-vertex extension `G̃`.

## Main declarations

* `Papers.arxiv_2208_08499.labelledCopyCount_turanGraph_sub_ge_of_colorable`: for every
  finite graph `H` with at least one edge, `0 < δ ≤ 1/4`, `r : ℕ`, and `r`-colorable `δ`-dense
  finite graph `G` on `n = v(G)` vertices,
  `inj(H, T_r(n)) - inj(H, G) ≥ 2 e(H) (1 - 3δ v(H)^3) (e(T_r(n)) - e(G)) n^(v(H) - 2)`.

## Source correspondence

Corresponds to `turangood.tex` (`arXiv:2208.08499v2`, Section 2):
* Lines 294–300 (Lemma 2.4, `l:rpartite`):
  `Papers.arxiv_2208_08499.labelledCopyCount_turanGraph_sub_ge_of_colorable`.

## Source notes

None on the statement of Lemma 2.4 (`l:rpartite`) itself. Note that in the proof step at
Lemma 2.4, applying Lemma 2.3 (`l:rebalance`) directly to the `(n + 1)`-vertex extension `G̃`
produces a factor `(n + 1)^(v(H) - 2)`, which requires care if `1 - 3δ v(H)^3 < 0`; using the
`M = n` bounds inside `Papers.arxiv_2208_08499.labelledCopyCount_rebalance_of_bounds`
establishes Lemma 2.4 unconditionally across the entire range `0 < δ ≤ 1/4`.
-/

public section

namespace Papers.arxiv_2208_08499

open Finset SimpleGraph

private lemma card_edgeFinset_le_turan_of_colorable {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hcol : G.Colorable r) :
    G.edgeFinset.card ≤ (turanGraph (Fintype.card V) r).edgeFinset.card := by
  have hcf : G.CliqueFree (r + 1) := hcol.cliqueFree (Nat.lt_succ_self r)
  simpa only [turanNumber] using hcf.card_edgeFinset_le

private lemma add_edge_part_le {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} {u v : V} (huv : ¬ G.Adj u v) :
    let G' := G ⊔ SimpleGraph.edge u v
    G.labelledCopyCount H +
        Nat.card {φ : H.Copy G' // ∃ x y : W, H.Adj x y ∧ s(φ x, φ y) = s(u, v)} ≤
      G'.labelledCopyCount H := by
  classical
  intro G'
  have hle : G ≤ G' := le_sup_left
  let NewCopies := {φ : H.Copy G' // ∃ x y : W, H.Adj x y ∧ s(φ x, φ y) = s(u, v)}
  have : Finite NewCopies := Finite.of_injective (fun ψ ↦ (⇑ψ.1 : W → V))
    (fun ψ₁ ψ₂ h ↦ Subtype.ext (Copy.ext (congrFun h)))
  have : Finite (H.Copy G) := Finite.of_injective (fun ψ ↦ (⇑ψ : W → V))
    (fun ψ₁ ψ₂ h ↦ Copy.ext (congrFun h))
  rw [← card_injective_hom_eq_labelledCopyCount, ← card_injective_hom_eq_labelledCopyCount]
  let toG' : H.Copy G ⊕ NewCopies → {φ : H →g G' // Function.Injective φ} :=
    Sum.elim (fun φ ↦ ⟨(Hom.ofLE hle).comp φ.toHom, φ.injective⟩)
      (fun φ ↦ ⟨φ.1.toHom, φ.1.injective⟩)
  have hdisj_inj : Function.Injective toG' := by
    rintro (φ₁ | φ₁) (φ₂ | φ₂) hEq
    · congr 1; apply Copy.ext; intro w; exact congrArg (fun ψ ↦ ψ.1 w) hEq
    · exfalso
      obtain ⟨x, y, hxy, hsym⟩ := φ₂.2
      have hadj1 : G.Adj (φ₁ x) (φ₁ y) := φ₁.toHom.map_adj hxy
      have hfx : φ₁ x = φ₂.1 x := congrArg (fun ψ ↦ ψ.1 x) hEq
      have hfy : φ₁ y = φ₂.1 y := congrArg (fun ψ ↦ ψ.1 y) hEq
      rw [hfx, hfy] at hadj1
      rcases Sym2.eq_iff.mp hsym with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy] at hadj1; exact huv hadj1
      · rw [hx, hy] at hadj1; exact huv hadj1.symm
    · exfalso
      obtain ⟨x, y, hxy, hsym⟩ := φ₁.2
      have hadj2 : G.Adj (φ₂ x) (φ₂ y) := φ₂.toHom.map_adj hxy
      have hfx : φ₁.1 x = φ₂ x := congrArg (fun ψ ↦ ψ.1 x) hEq
      have hfy : φ₁.1 y = φ₂ y := congrArg (fun ψ ↦ ψ.1 y) hEq
      rw [← hfx, ← hfy] at hadj2
      rcases Sym2.eq_iff.mp hsym with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy] at hadj2; exact huv hadj2
      · rw [hx, hy] at hadj2; exact huv hadj2.symm
    · congr 1; apply Subtype.ext; apply Copy.ext; intro w
      exact congrArg (fun ψ ↦ ψ.1 w) hEq
  have hcard_sum := Nat.card_le_card_of_injective toG' hdisj_inj
  rw [Nat.card_sum] at hcard_sum
  have hcopy_eq : Nat.card (H.Copy G) = Nat.card {φ : H →g G // Function.Injective φ} :=
    Nat.card_congr
      { toFun := fun φ ↦ ⟨φ.1, φ.2⟩
        invFun := fun φ ↦ ⟨φ.1, φ.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  linarith [hcard_sum, hcopy_eq]

private lemma add_edge_dart_fib_ge {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {δ : ℝ} (hδ0 : 0 ≤ δ) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsDeltaDense δ) {u v : V} (hne : u ≠ v) (d : H.Dart) :
    let G' := G ⊔ SimpleGraph.edge u v
    (1 - δ * (Fintype.card W : ℝ) ^ 2) * (Fintype.card V : ℝ) ^ (Fintype.card W - 2) ≤
      (Nat.card {φ : H.Copy G' // φ d.fst = u ∧ φ d.snd = v} : ℝ) := by
  classical
  intro G'
  have hG'_dense : G'.IsDeltaDense δ := hG.mono_adj le_sup_left
  let X : Finset W := {d.fst, d.snd}
  have hX_ne : d.fst ≠ d.snd := d.adj.ne
  have hX_card : X.card = 2 := Finset.card_pair hX_ne
  let f' : X → V := fun x ↦ if x.1 = d.fst then u else v
  have hf'_fst : f' ⟨d.fst, Finset.mem_insert_self _ _⟩ = u := by simp [f']
  have hf'_snd : f' ⟨d.snd, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ = v := by
    simp [f', hX_ne.symm]
  let φ' : (H.induce (X : Set W)).Copy G' :=
    { toHom :=
        { toFun := f'
          map_rel' := fun {x y} hxy ↦ by
            have hx : x.1 = d.fst ∨ x.1 = d.snd := by
              simpa only [X, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using x.2
            have hy : y.1 = d.fst ∨ y.1 = d.snd := by
              simpa only [X, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using y.2
            rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
            · exact absurd (hx1.trans hy1.symm) (H.ne_of_adj hxy)
            · simp only [f', hx1, hy2, ↓reduceIte, hX_ne.symm]
              exact Or.inr ((edge_adj u v u v).mpr ⟨.inl ⟨rfl, rfl⟩, hne⟩)
            · simp only [f', hx2, hy1, ↓reduceIte, hX_ne.symm]
              exact Or.inr ((edge_adj u v v u).mpr ⟨.inr ⟨rfl, rfl⟩, hne.symm⟩)
            · exact absurd (hx2.trans hy2.symm) (H.ne_of_adj hxy) }
      injective' := fun x y hEq ↦ by
        have hx : x.1 = d.fst ∨ x.1 = d.snd := by
          simpa only [X, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using x.2
        have hy : y.1 = d.fst ∨ y.1 = d.snd := by
          simpa only [X, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using y.2
        rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
        · exact Subtype.ext (hx1.trans hy1.symm)
        · have h1 : f' x = u := by simp only [f', hx1, ↓reduceIte]
          have h2 : f' y = v := by simp only [f', hy2, ↓reduceIte, hX_ne.symm]
          exact absurd (h1.symm.trans (hEq.trans h2)) hne
        · have h1 : f' x = v := by simp only [f', hx2, ↓reduceIte, hX_ne.symm]
          have h2 : f' y = u := by simp only [f', hy1, ↓reduceIte]
          exact absurd (h2.symm.trans (hEq.symm.trans h1)) hne
        · exact Subtype.ext (hx2.trans hy2.symm) }
  have hext := card_copy_extend_of_isDeltaDense hδ0 hG'_dense X φ'
  rw [hX_card] at hext
  have hfib_eq : Nat.card {φ : H.Copy G' // ∀ x : X, φ x.1 = φ' x} =
      Nat.card {φ : H.Copy G' // φ d.fst = u ∧ φ d.snd = v} := by
    refine Nat.card_congr
      { toFun := fun ⟨φ, hφ⟩ ↦ ⟨φ,
          by have h := hφ ⟨d.fst, Finset.mem_insert_self _ _⟩
             change φ d.fst = f' ⟨d.fst, Finset.mem_insert_self _ _⟩ at h
             rwa [hf'_fst] at h,
          by have h := hφ ⟨d.snd, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
             change φ d.snd = f' ⟨d.snd, Finset.mem_insert_of_mem
               (Finset.mem_singleton_self _)⟩ at h
             rwa [hf'_snd] at h⟩
        invFun := fun ⟨φ, h1, h2⟩ ↦ ⟨φ, fun x ↦ by
          have hx : x.1 = d.fst ∨ x.1 = d.snd := by
            simpa only [X, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using x.2
          rcases hx with hx1 | hx2
          · change φ x.1 = f' x; simp only [f', hx1, ↓reduceIte, h1]
          · change φ x.1 = f' x; simp only [f', hx2, ↓reduceIte, hX_ne.symm, h2]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [hfib_eq] at hext
  have hW_le : ((Fintype.card W - 2 : ℕ) : ℝ) ≤ (Fintype.card W : ℝ) := by
    exact_mod_cast Nat.sub_le (Fintype.card W) 2
  have hcoef : 1 - δ * (Fintype.card W : ℝ) ^ 2 ≤
      1 - δ * ((Fintype.card W - 2 : ℕ) : ℝ) * (Fintype.card W : ℝ) := by
    have h1 : ((Fintype.card W - 2 : ℕ) : ℝ) * (Fintype.card W : ℝ) ≤ (Fintype.card W : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hW_le (Nat.cast_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h1 hδ0]
  have hpow_nn : 0 ≤ (Fintype.card V : ℝ) ^ (Fintype.card W - 2) := pow_nonneg (Nat.cast_nonneg _) _
  exact (mul_le_mul_of_nonneg_right hcoef hpow_nn).trans hext

private lemma add_edge_copy_step {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H ≠ ⊥) {δ : ℝ} (hδ0 : 0 < δ)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsDeltaDense δ)
    {u v : V} (hne : u ≠ v) (huv : ¬ G.Adj u v) :
    let G' := G ⊔ SimpleGraph.edge u v
    2 * (H.edgeFinset.card : ℝ) * (1 - 3 * δ * (Fintype.card W : ℝ) ^ 3) *
        (Fintype.card V : ℝ) ^ (Fintype.card W - 2) ≤
      (G'.labelledCopyCount H : ℝ) - (G.labelledCopyCount H : ℝ) := by
  classical
  intro G'
  obtain ⟨u₀, v₀, hu₀v₀⟩ := ne_bot_iff_exists_adj.mp hH
  have hW2 : 2 ≤ Fintype.card W := by
    have hcard : ({u₀, v₀} : Finset W).card = 2 := Finset.card_pair (H.ne_of_adj hu₀v₀)
    exact hcard ▸ Finset.card_le_univ _
  have hinj_G : G.labelledCopyCount H ≤ G'.labelledCopyCount H := by
    rw [← card_injective_hom_eq_labelledCopyCount, ← card_injective_hom_eq_labelledCopyCount]
    exact Nat.card_le_card_of_injective (fun φ ↦ ⟨(Hom.ofLE le_sup_left).comp φ.1, φ.2⟩)
      fun φ₁ φ₂ hEq ↦ Subtype.ext (RelHom.ext fun w ↦ congrArg (fun ψ ↦ ψ.1 w) hEq)
  by_cases hneg : 1 - δ * (Fintype.card W : ℝ) ^ 2 ≤ 0
  · have hW3 : (Fintype.card W : ℝ) ^ 2 ≤ 3 * (Fintype.card W : ℝ) ^ 3 := by
      have h1 : (1 : ℝ) ≤ (Fintype.card W : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card W)
      nlinarith [sq_nonneg (Fintype.card W : ℝ)]
    have hneg3 : 1 - 3 * δ * (Fintype.card W : ℝ) ^ 3 ≤ 0 := by nlinarith
    have hLHS_le : 2 * (H.edgeFinset.card : ℝ) * (1 - 3 * δ * (Fintype.card W : ℝ) ^ 3) *
        (Fintype.card V : ℝ) ^ (Fintype.card W - 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hneg3) (pow_nonneg (Nat.cast_nonneg _) _)
    have hRHS_nn : 0 ≤ (G'.labelledCopyCount H : ℝ) - (G.labelledCopyCount H : ℝ) := by
      have : (G.labelledCopyCount H : ℝ) ≤ (G'.labelledCopyCount H : ℝ) := by exact_mod_cast hinj_G
      linarith
    exact hLHS_le.trans hRHS_nn
  · push Not at hneg
    let NewCopies := {φ : H.Copy G' // ∃ x y : W, H.Adj x y ∧ s(φ x, φ y) = s(u, v)}
    have hpart_G' := add_edge_part_le (H := H) huv
    let Fib (d : H.Dart) := {φ : H.Copy G' // φ d.fst = u ∧ φ d.snd = v}
    let toNew (p : Σ d : H.Dart, Fib d) : NewCopies :=
      ⟨p.2.1, p.1.fst, p.1.snd, p.1.adj, by rw [p.2.2.1, p.2.2.2]⟩
    have hinj_new : Function.Injective toNew := fun ⟨d₁, φ₁⟩ ⟨d₂, φ₂⟩ hEq ↦ by
      have hφ : φ₁.1 = φ₂.1 := congrArg Subtype.val hEq
      have hfst : d₁.fst = d₂.fst := φ₁.1.injective (by
        have h1 : φ₁.1 d₁.fst = u := φ₁.2.1
        have h2 : φ₂.1 d₂.fst = u := φ₂.2.1
        have h3 : φ₁.1 d₂.fst = φ₂.1 d₂.fst := congrArg (fun g : H.Copy G' ↦ g d₂.fst) hφ
        exact h1.trans (h2.symm.trans h3.symm))
      have hsnd : d₁.snd = d₂.snd := φ₁.1.injective (by
        have h1 : φ₁.1 d₁.snd = v := φ₁.2.2
        have h2 : φ₂.1 d₂.snd = v := φ₂.2.2
        have h3 : φ₁.1 d₂.snd = φ₂.1 d₂.snd := congrArg (fun g : H.Copy G' ↦ g d₂.snd) hφ
        exact h1.trans (h2.symm.trans h3.symm))
      have hd : d₁ = d₂ := Dart.ext _ _ (Prod.ext hfst hsnd)
      subst hd; congr 1; exact Subtype.ext hφ
    have hcard_sig : ∑ d : H.Dart, Nat.card (Fib d) ≤ Nat.card NewCopies := by
      rw [← Nat.card_sigma]; exact Nat.card_le_card_of_injective toNew hinj_new
    have hsum_r : ∑ _d : H.Dart,
        (1 - δ * (Fintype.card W : ℝ) ^ 2) * (Fintype.card V : ℝ) ^ (Fintype.card W - 2) ≤
          (Nat.card NewCopies : ℝ) :=
      (Finset.sum_le_sum fun d _ ↦ add_edge_dart_fib_ge hδ0.le hG hne d).trans
        (by exact_mod_cast hcard_sig)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      H.dart_card_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat] at hsum_r
    have hW_cube : (Fintype.card W : ℝ) ^ 2 ≤ 3 * (Fintype.card W : ℝ) ^ 3 := by
      have h1 : (1 : ℝ) ≤ (Fintype.card W : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card W)
      nlinarith [sq_nonneg (Fintype.card W : ℝ)]
    have hcoef_le : 1 - 3 * δ * (Fintype.card W : ℝ) ^ 3 ≤ 1 - δ * (Fintype.card W : ℝ) ^ 2 := by
      nlinarith
    have hstep : 2 * (H.edgeFinset.card : ℝ) * (1 - 3 * δ * (Fintype.card W : ℝ) ^ 3) *
        (Fintype.card V : ℝ) ^ (Fintype.card W - 2) ≤ (Nat.card NewCopies : ℝ) := by
      calc 2 * (H.edgeFinset.card : ℝ) * (1 - 3 * δ * (Fintype.card W : ℝ) ^ 3) *
              (Fintype.card V : ℝ) ^ (Fintype.card W - 2)
          ≤ 2 * (H.edgeFinset.card : ℝ) * (1 - δ * (Fintype.card W : ℝ) ^ 2) *
              (Fintype.card V : ℝ) ^ (Fintype.card W - 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef_le (by positivity))
              (pow_nonneg (Nat.cast_nonneg _) _)
        _ ≤ (Nat.card NewCopies : ℝ) := by nlinarith
    have hpart_r : (G.labelledCopyCount H : ℝ) + (Nat.card NewCopies : ℝ) ≤
        (G'.labelledCopyCount H : ℝ) := by exact_mod_cast hpart_G'
    linarith

private lemma iso_turanGraph_of_balanced {V : Type*} [Fintype V]
    {r : ℕ} {G : SimpleGraph V} (c : G.Coloring (Fin r))
    (hcomp : ∀ u v : V, c u ≠ c v → G.Adj u v)
    (hbal : ∀ i j : Fin r,
      (Finset.univ.filter fun v : V ↦ c v = i).card ≤
        (Finset.univ.filter fun v : V ↦ c v = j).card + 1) :
    Nonempty (G ≃g turanGraph (Fintype.card V) r) := by
  classical
  let part (i : Fin r) : Finset V := Finset.univ.filter fun v : V ↦ c v = i
  have hG_adj (u v : V) : G.Adj u v ↔ c u ≠ c v := ⟨c.valid, hcomp u v⟩
  by_cases hemp : ∃ j : Fin r, (part j).card = 0
  · obtain ⟨j, hj⟩ := hemp
    have hle1 : ∀ i : Fin r, (part i).card ≤ 1 := fun i ↦ by
      have hbi := hbal i j
      have hj0 : (Finset.univ.filter fun v : V ↦ c v = j).card = 0 := hj
      have hi_eq : (part i).card = (Finset.univ.filter fun v : V ↦ c v = i).card := rfl
      omega
    have hc_inj : Function.Injective c := fun u v hEq ↦ by
      have hu : u ∈ part (c u) := Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
      have hv : v ∈ part (c u) := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hEq.symm⟩
      exact Finset.card_le_one.mp (hle1 (c u)) u hu v hv
    have hV_le_r : Fintype.card V ≤ r := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective c hc_inj
    have ht_top : turanGraph (Fintype.card V) r = ⊤ := turanGraph_eq_top.mpr (.inr hV_le_r)
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
    rw [ht_top, top_adj, hG_adj]
    exact ⟨fun hne hEq ↦ hne (congrArg e (hc_inj hEq)),
      fun hne hEq ↦ hne (congrArg c (e.injective hEq))⟩
  · push Not at hemp
    have hparts_ne : ∀ i : Fin r, (part i).Nonempty := fun i ↦
      Finset.card_pos.mp (Nat.pos_of_ne_zero (hemp i))
    let S : Setoid V := Setoid.ker c
    let P : Finpartition (Finset.univ : Finset V) := Finpartition.ofSetoid S
    have hP_part (v : V) : P.part v = part (c v) := by
      ext w
      simp only [P, Finpartition.mem_part_ofSetoid_iff_rel, part, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun h : c v = c w ↦ h.symm, fun h : c w = c v ↦ h.symm⟩
    have hP_parts : P.parts = Finset.univ.image part := by
      ext s
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hs
        have hne : s.Nonempty := P.nonempty_of_mem_parts hs
        obtain ⟨v, hv⟩ := hne
        refine ⟨c v, ?_⟩
        have hpart_eq : P.part v = s := (P.part_eq_iff_mem hs).mpr hv
        rw [← hpart_eq, hP_part v]
      · rintro ⟨i, rfl⟩
        obtain ⟨v, hv⟩ := hparts_ne i
        have hvi : c v = i := (Finset.mem_filter.mp hv).2
        rw [← hvi, ← hP_part v]
        exact (P.part_mem).mpr (Finset.mem_univ v)
    have hP_card : P.parts.card = r := by
      rw [hP_parts, Finset.card_image_of_injective _ (fun i j hEq ↦ by
        obtain ⟨v, hv⟩ := hparts_ne i
        have hvj : v ∈ part j := hEq ▸ hv
        exact ((Finset.mem_filter.mp hv).2).symm.trans (Finset.mem_filter.mp hvj).2),
        Finset.card_univ, Fintype.card_fin]
    have hP_eq : P.IsEquipartition := by
      by_contra hnot
      rw [Finpartition.not_isEquipartition] at hnot
      obtain ⟨pa, hpa, pb, hpb, hineq⟩ := hnot
      rw [hP_parts, Finset.mem_image] at hpa hpb
      obtain ⟨i, _, rfl⟩ := hpa
      obtain ⟨j, _, rfl⟩ := hpb
      have hb := hbal i j
      have hbi : (part i).card = (Finset.univ.filter fun v : V ↦ c v = i).card := rfl
      have hbj : (part j).card = (Finset.univ.filter fun v : V ↦ c v = j).card := rfl
      omega
    obtain ⟨f, hf⟩ := hP_eq.exists_partPreservingEquiv
    let e : V ≃ Fin (Fintype.card V) :=
      (Equiv.subtypeUnivEquiv Finset.mem_univ).symm.trans (f.trans (finCongr Finset.card_univ))
    refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
    rw [turanGraph_adj, hG_adj]
    have hpart_iff : P.part u = P.part v ↔ c u = c v := by
      rw [hP_part u, hP_part v]
      constructor
      · intro hEq
        have hu_mem : u ∈ part (c v) := by
          rw [← hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
        exact (Finset.mem_filter.mp hu_mem).2
      · intro hEq; rw [hEq]
    have hf_uv := hf ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩
    have hmod : ((f ⟨u, Finset.mem_univ u⟩).val % P.parts.card =
        (f ⟨v, Finset.mem_univ v⟩).val % P.parts.card) ↔ c u = c v :=
      hf_uv.symm.trans hpart_iff
    rw [hP_card] at hmod
    have he_eq (w : V) : (e w).val = (f ⟨w, Finset.mem_univ w⟩).val := rfl
    rw [he_eq u, he_eq v]
    exact not_iff_not.mpr hmod

private lemma card_edgeFinset_completePartite {V : Type*} [Fintype V]
    {r : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (c : G.Coloring (Fin r))
    (hcomp : ∀ u v : V, c u ≠ c v → G.Adj u v) :
    2 * G.edgeFinset.card =
      ∑ k : Fin r, (Finset.univ.filter fun v : V ↦ c v = k).card *
        (Fintype.card V - (Finset.univ.filter fun v : V ↦ c v = k).card) := by
  classical
  let part (k : Fin r) : Finset V := Finset.univ.filter fun v : V ↦ c v = k
  have hdeg (v : V) : G.degree v = Fintype.card V - (part (c v)).card := by
    have hnb : G.neighborFinset v = Finset.univ \ part (c v) := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_sdiff, Finset.mem_univ, true_and, part,
        Finset.mem_filter]
      exact ⟨fun hadj hEq ↦ c.valid hadj hEq.symm, fun hne ↦ hcomp v w (Ne.symm hne)⟩
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ]
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc ∑ v : V, G.degree v
      = ∑ v : V, (Fintype.card V - (part (c v)).card) := Finset.sum_congr rfl fun v _ ↦ hdeg v
    _ = ∑ k : Fin r, ∑ _v ∈ part k, (Fintype.card V - (part k).card) := by
        rw [← Finset.sum_fiberwise Finset.univ c (fun v ↦ Fintype.card V - (part (c v)).card)]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun v hv ↦ ?_
        have hcv : c v = k := (Finset.mem_filter.mp hv).2
        rw [hcv]
    _ = ∑ k : Fin r, (part k).card * (Fintype.card V - (part k).card) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_const, smul_eq_mul]

private noncomputable def recolorGraph {V : Type*} [DecidableEq V] {r : ℕ}
    (c : V → Fin r) (a₀ : V) (j : Fin r) : SimpleGraph V :=
  { Adj := fun u v ↦ Function.update c a₀ j u ≠ Function.update c a₀ j v
    symm := ⟨fun _ _ h ↦ h.symm⟩
    loopless := ⟨fun _ h ↦ h rfl⟩ }

private lemma recolorGraph_isDeltaDense {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (c : G.Coloring (Fin r))
    (hcomp : ∀ u v : V, c u ≠ c v → G.Adj u v) {δ : ℝ} (hG_dense : G.IsDeltaDense δ)
    {i j : Fin r} (hi_ne_j : i ≠ j) {a₀ : V} (ha₀ : c a₀ = i)
    (hij_card : (Finset.univ.filter fun v : V ↦ c v = j).card + 1 <
      (Finset.univ.filter fun v : V ↦ c v = i).card) :
    let G' := recolorGraph c a₀ j
    ∀ [DecidableRel G'.Adj], G'.IsDeltaDense δ := by
  classical
  intro G' _
  let n := Fintype.card V
  let c' : V → Fin r := Function.update c a₀ j
  let part (k : Fin r) : Finset V := Finset.univ.filter fun v : V ↦ c v = k
  let part' (k : Fin r) : Finset V := Finset.univ.filter fun v : V ↦ c' v = k
  have hpart'_i : part' i = (part i).erase a₀ := by
    ext v
    simp only [part', part, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, c']
    by_cases hva : v = a₀ <;> simp [hva, hi_ne_j.symm]
  have hpart'_j : part' j = insert a₀ (part j) := by
    ext v
    simp only [part', part, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, c']
    by_cases hva : v = a₀ <;> simp [hva]
  have hpart'_other {k : Fin r} (hki : k ≠ i) (hkj : k ≠ j) : part' k = part k := by
    ext v; simp only [part', part, Finset.mem_filter, Finset.mem_univ, true_and, c']
    by_cases hva : v = a₀
    · subst hva; simp [hkj.symm, ha₀, hki.symm]
    · simp [Function.update_of_ne hva]
  intro v
  have hdeg_G' : G'.degree v = n - (part' (c' v)).card := by
    have hnb : G'.neighborFinset v = Finset.univ \ part' (c' v) := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_sdiff, Finset.mem_univ, true_and,
        part', Finset.mem_filter]
      change c' v ≠ c' w ↔ ¬ c' w = c' v
      exact ne_comm
    rw [← card_neighborFinset_eq_degree, hnb,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hdeg_G (w : V) : G.degree w = n - (part (c w)).card := by
    have hnb : G.neighborFinset w = Finset.univ \ part (c w) := by
      ext u; simp only [mem_neighborFinset, Finset.mem_sdiff, Finset.mem_univ, true_and,
        part, Finset.mem_filter]
      exact ⟨fun hadj hEq ↦ c.valid hadj hEq.symm, fun hne ↦ hcomp w u (Ne.symm hne)⟩
    rw [← card_neighborFinset_eq_degree, hnb,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have ha0_not_j : a₀ ∉ part j := by simp [part, ha₀, hi_ne_j]
  by_cases hci : c' v = i
  · have hle : G.degree a₀ ≤ G'.degree v := by
      rw [hdeg_G a₀, hdeg_G', hci, hpart'_i, ha₀]
      have := Finset.card_erase_le (s := part i) (a := a₀); omega
    linarith [hG_dense a₀, (Nat.cast_le (α := ℝ)).mpr hle]
  · by_cases hcj : c' v = j
    · have hle : G.degree a₀ ≤ G'.degree v := by
        rw [hdeg_G a₀, hdeg_G', hcj, hpart'_j, Finset.card_insert_of_notMem ha0_not_j, ha₀]
        have hij_lt : (part j).card + 1 < (part i).card := hij_card
        omega
      linarith [hG_dense a₀, (Nat.cast_le (α := ℝ)).mpr hle]
    · have hv_ne : v ≠ a₀ := fun h ↦ hcj (by simp [c', h])
      have hcv : c' v = c v := Function.update_of_ne hv_ne _ _
      have hdeg_eq : G'.degree v = G.degree v := by
        rw [hdeg_G', hdeg_G v, hpart'_other hci hcj, hcv]
      rw [hdeg_eq]; exact hG_dense v

private lemma completePartite_rebalance_edge_step {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (c : G.Coloring (Fin r))
    (hcomp : ∀ u v : V, c u ≠ c v → G.Adj u v) {i j : Fin r} (hi_ne_j : i ≠ j)
    {a₀ : V} (ha₀ : c a₀ = i)
    (hij_card : (Finset.univ.filter fun v : V ↦ c v = j).card + 1 <
      (Finset.univ.filter fun v : V ↦ c v = i).card) :
    let part (k : Fin r) : Finset V := Finset.univ.filter fun v : V ↦ c v = k
    let G' := recolorGraph c a₀ j
    ∀ [DecidableRel G'.Adj],
    G'.edgeFinset.card = G.edgeFinset.card + ((part i).card - (part j).card - 1) := by
  classical
  intro part G' _
  let n := Fintype.card V
  let c' : V → Fin r := Function.update c a₀ j
  let c'Col : G'.Coloring (Fin r) := Coloring.mk c' fun {_ _} h ↦ h
  let part' (k : Fin r) : Finset V := Finset.univ.filter fun v : V ↦ c' v = k
  have ha0_mem : a₀ ∈ part i := Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀⟩
  have hpart'_i : part' i = (part i).erase a₀ := by
    ext v
    simp only [part', part, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, c']
    by_cases hva : v = a₀ <;> simp [hva, hi_ne_j.symm]
  have hpart'_j : part' j = insert a₀ (part j) := by
    ext v
    simp only [part', part, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, c']
    by_cases hva : v = a₀ <;> simp [hva]
  have hpart'_other {k : Fin r} (hki : k ≠ i) (hkj : k ≠ j) : part' k = part k := by
    ext v; simp only [part', part, Finset.mem_filter, Finset.mem_univ, true_and, c']
    by_cases hva : v = a₀
    · subst hva; simp [hkj.symm, ha₀, hki.symm]
    · simp [Function.update_of_ne hva]
  have hsumG := card_edgeFinset_completePartite c hcomp
  have hsumG' := card_edgeFinset_completePartite c'Col fun u v h ↦ h
  have hsplitG := Finset.add_sum_erase Finset.univ
    (fun k : Fin r ↦ (part k).card * (n - (part k).card)) (Finset.mem_univ i)
  have hsplitG' := Finset.add_sum_erase Finset.univ
    (fun k : Fin r ↦ (part' k).card * (n - (part' k).card)) (Finset.mem_univ i)
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hi_ne_j.symm, Finset.mem_univ j⟩
  have hsplitG2 := Finset.add_sum_erase (Finset.univ.erase i)
    (fun k : Fin r ↦ (part k).card * (n - (part k).card)) hj_mem
  have hsplitG'2 := Finset.add_sum_erase (Finset.univ.erase i)
    (fun k : Fin r ↦ (part' k).card * (n - (part' k).card)) hj_mem
  have ha0_not_j : a₀ ∉ part j := by simp [part, ha₀, hi_ne_j]
  have hci_card : (part' i).card = (part i).card - 1 := by
    rw [hpart'_i, Finset.card_erase_of_mem ha0_mem]
  have hcj_card : (part' j).card = (part j).card + 1 := by
    rw [hpart'_j, Finset.card_insert_of_notMem ha0_not_j]
  have hij_add : (part j).card + 1 < (part i).card := hij_card
  have hi_le_n : (part i).card ≤ n := Finset.card_le_univ _
  have hj_le_n : (part j).card + 1 ≤ n := by omega
  have hi_ge_1 : 1 ≤ (part i).card := by omega
  have hi1_le_n : (part i).card - 1 ≤ n := by omega
  have hterm_diff :
      ((part' i).card * (n - (part' i).card) + (part' j).card * (n - (part' j).card) : ℤ) -
      ((part i).card * (n - (part i).card) + (part j).card * (n - (part j).card) : ℤ) =
        2 * (((part i).card : ℤ) - ((part j).card : ℤ) - 1) := by
    rw [hci_card, hcj_card]
    zify [hi_le_n, hj_le_n, hi_ge_1, hi1_le_n]
    ring
  have hnat_term (p : Fin r → Finset V) (k : Fin r) :
      (((p k).card * (n - (p k).card) : ℕ) : ℤ) =
        ((p k).card : ℤ) * ((n : ℤ) - ((p k).card : ℤ)) := by
    have hk_le : (p k).card ≤ n := Finset.card_le_univ _
    zify [hk_le]
  have h2G_z : (2 * G.edgeFinset.card : ℤ) =
      ((part i).card : ℤ) * ((n : ℤ) - ((part i).card : ℤ)) +
        ((part j).card : ℤ) * ((n : ℤ) - ((part j).card : ℤ)) +
        ∑ k ∈ (Finset.univ.erase i).erase j,
          ((part k).card : ℤ) * ((n : ℤ) - ((part k).card : ℤ)) := by
    have h := hsumG.trans hsplitG.symm
    rw [← hsplitG2] at h
    have hz : (2 * G.edgeFinset.card : ℤ) =
        ((part i).card * (n - (part i).card) + ((part j).card * (n - (part j).card) +
          ∑ k ∈ (Finset.univ.erase i).erase j, (part k).card * (n - (part k).card)) : ℕ) := by
      exact_mod_cast h
    rw [hz, Nat.cast_add, Nat.cast_add, Nat.cast_sum, hnat_term part i, hnat_term part j]
    have hsum_eq : ∑ x ∈ (Finset.univ.erase i).erase j,
        (((part x).card * (n - (part x).card) : ℕ) : ℤ) =
        ∑ k ∈ (Finset.univ.erase i).erase j,
          ((part k).card : ℤ) * ((n : ℤ) - ((part k).card : ℤ)) :=
      Finset.sum_congr rfl fun k _ ↦ hnat_term part k
    rw [hsum_eq, add_assoc]
  have h2G'_z : (2 * G'.edgeFinset.card : ℤ) =
      ((part' i).card : ℤ) * ((n : ℤ) - ((part' i).card : ℤ)) +
        ((part' j).card : ℤ) * ((n : ℤ) - ((part' j).card : ℤ)) +
        ∑ k ∈ (Finset.univ.erase i).erase j,
          ((part' k).card : ℤ) * ((n : ℤ) - ((part' k).card : ℤ)) := by
    have h := hsumG'.trans hsplitG'.symm
    rw [← hsplitG'2] at h
    have hz : (2 * G'.edgeFinset.card : ℤ) =
        ((part' i).card * (n - (part' i).card) + ((part' j).card * (n - (part' j).card) +
          ∑ k ∈ (Finset.univ.erase i).erase j, (part' k).card * (n - (part' k).card)) : ℕ) := by
      exact_mod_cast h
    rw [hz, Nat.cast_add, Nat.cast_add, Nat.cast_sum, hnat_term part' i, hnat_term part' j]
    have hsum_eq : ∑ x ∈ (Finset.univ.erase i).erase j,
        (((part' x).card * (n - (part' x).card) : ℕ) : ℤ) =
        ∑ k ∈ (Finset.univ.erase i).erase j,
          ((part' k).card : ℤ) * ((n : ℤ) - ((part' k).card : ℤ)) :=
      Finset.sum_congr rfl fun k _ ↦ hnat_term part' k
    rw [hsum_eq, add_assoc]
  have hrem_z : ∑ k ∈ (Finset.univ.erase i).erase j,
      ((part' k).card : ℤ) * ((n : ℤ) - ((part' k).card : ℤ)) =
      ∑ k ∈ (Finset.univ.erase i).erase j,
        ((part k).card : ℤ) * ((n : ℤ) - ((part k).card : ℤ)) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [hpart'_other (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        (Finset.mem_erase.mp hk).1]
  have hdiff_z : (2 * G'.edgeFinset.card : ℤ) - (2 * G.edgeFinset.card : ℤ) =
      2 * (((part i).card : ℤ) - ((part j).card : ℤ) - 1) := by
    linarith [hterm_diff, h2G_z, h2G'_z, hrem_z]
  have hij_le : (part j).card ≤ (part i).card := by omega
  have hij1_le : 1 ≤ (part i).card - (part j).card := by omega
  have hcast_d : (((part i).card - (part j).card - 1 : ℕ) : ℤ) =
      ((part i).card : ℤ) - ((part j).card : ℤ) - 1 := by
    rw [Nat.cast_sub hij1_le, Nat.cast_sub hij_le]; norm_num
  have hz_eq : (2 * G'.edgeFinset.card : ℤ) =
      (2 * G.edgeFinset.card : ℤ) + 2 * (((part i).card - (part j).card - 1 : ℕ) : ℤ) := by
    linarith [hdiff_z, hcast_d]
  have hnat :
      2 * G'.edgeFinset.card = 2 * G.edgeFinset.card + 2 * ((part i).card - (part j).card - 1) := by
    exact_mod_cast hz_eq
  omega

private def completePartiteGtilde {V : Type*} {r : ℕ} (G : SimpleGraph V) (c : G.Coloring (Fin r))
    (j : Fin r) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | .some u, .some v => G.Adj u v
    | .none, .some v => c v ≠ j
    | .some u, .none => c u ≠ j
    | .none, .none => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> simp only at h ⊢
    · exact h
    · exact h
    · exact G.adj_symm h⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | none => exact h
    | some v => exact G.loopless.irrefl v h⟩

private lemma completePartiteGtilde_isDeltaDense {V : Type*} [Fintype V]
    {r : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (c : G.Coloring (Fin r))
    (hcomp : ∀ u v : V, c u ≠ c v → G.Adj u v) {δ : ℝ} (hδ1 : δ ≤ 1 / 4)
    (hG_dense : G.IsDeltaDense δ) {i j : Fin r}
    (hij_card : (Finset.univ.filter fun v : V ↦ c v = j).card + 1 <
      (Finset.univ.filter fun v : V ↦ c v = i).card) :
    let Gtilde := completePartiteGtilde G c j
    ∀ [DecidableRel Gtilde.Adj], Gtilde.IsDeltaDense δ := by
  classical
  intro Gtilde _
  let n := Fintype.card V
  let part (k : Fin r) : Finset V := Finset.univ.filter fun v : V ↦ c v = k
  have hi_pos : 0 < (part i).card := by
    change 0 < (Finset.univ.filter fun v : V ↦ c v = i).card; omega
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hi_pos
  have hca0 : c a₀ = i := (Finset.mem_filter.mp ha₀).2
  have hpart_i_le : ((part i).card : ℝ) ≤ δ * (n : ℝ) := by
    have hsub : G.neighborFinset a₀ ⊆ Finset.univ \ part i := by
      intro w hw; rw [mem_neighborFinset] at hw
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwi ↦
        c.valid hw (hca0.trans (Finset.mem_filter.mp hwi).2.symm)⟩
    have hdeg_le : G.degree a₀ ≤ n - (part i).card := by
      rw [← card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans
        (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ])
    have hpart_le_n : (part i).card ≤ n := Finset.card_le_univ _
    have hsum_r : (G.degree a₀ : ℝ) + ((part i).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : G.degree a₀ + (part i).card ≤ n)
    linarith [hG_dense a₀]
  have hj1_le : ((part j).card : ℝ) + 1 ≤ ((part i).card : ℝ) := by
    have hlt' : (part j).card + 1 < (part i).card := hij_card
    have hle' : (part j).card + 1 ≤ (part i).card := Nat.le_of_lt hlt'
    exact_mod_cast hle'
  have hn_delta_ge : (1 - δ) * ((n : ℝ) + 1) ≤ (n : ℝ) - ((part j).card : ℝ) := by
    have hδ_nn : 0 ≤ δ := by
      have hpi_nn : (0 : ℝ) ≤ ((part i).card : ℝ) := Nat.cast_nonneg _
      have hn_pos_nat : 0 < n := Fintype.card_pos_iff.mpr ⟨a₀⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
      nlinarith
    have hle1 : ((part j).card : ℝ) ≤ δ * (n : ℝ) - 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hle1 (by norm_num : (0 : ℝ) ≤ 1)]
  intro x
  rw [Fintype.card_option]
  cases x with
  | none =>
    have hdeg_none : Gtilde.degree .none = n - (part j).card := by
      have hnb : Gtilde.neighborFinset .none =
          (Finset.univ \ part j).map ⟨.some, Option.some_injective V⟩ := by
        ext y
        rw [mem_neighborFinset]
        cases y with
        | none => simp [Gtilde, completePartiteGtilde]
        | some v => simp [Gtilde, completePartiteGtilde, part]
      rw [← card_neighborFinset_eq_degree, hnb, Finset.card_map,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have hdeg_r : (Gtilde.degree .none : ℝ) = (n : ℝ) - ((part j).card : ℝ) := by
      rw [hdeg_none]; exact_mod_cast Int.ofNat_sub (Finset.card_le_univ _)
    have hV_eq : Fintype.card V = n := rfl
    rw [hV_eq]; push_cast; linarith
  | some u =>
    by_cases hu : u ∈ part j
    · have hdeg_u : Gtilde.degree (.some u) = G.degree u := by
        have hnb : Gtilde.neighborFinset (.some u) =
            (G.neighborFinset u).map ⟨.some, Option.some_injective V⟩ := by
          ext y
          rw [mem_neighborFinset]
          cases y with
          | none =>
            have hcu : c u = j := (Finset.mem_filter.mp hu).2
            simp [Gtilde, completePartiteGtilde, hcu]
          | some v => simp [Gtilde, completePartiteGtilde, mem_neighborFinset]
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hnb, Finset.card_map]
      have hdegG_u : G.degree u = n - (part j).card := by
        have hnb : G.neighborFinset u = Finset.univ \ part j := by
          ext v; simp only [mem_neighborFinset, Finset.mem_sdiff, Finset.mem_univ, true_and,
            part, Finset.mem_filter]
          have hcu : c u = j := (Finset.mem_filter.mp hu).2
          exact ⟨fun hadj hcv ↦ c.valid hadj (hcu.trans hcv.symm),
            fun hne ↦ hcomp u v (hcu.symm ▸ Ne.symm hne)⟩
        rw [← card_neighborFinset_eq_degree, hnb,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have hdeg_r : (Gtilde.degree (.some u) : ℝ) = (n : ℝ) - ((part j).card : ℝ) := by
        rw [hdeg_u, hdegG_u]; exact_mod_cast Int.ofNat_sub (Finset.card_le_univ _)
      have hV_eq : Fintype.card V = n := rfl
      rw [hV_eq]; push_cast; linarith
    · have hdeg_u : Gtilde.degree (.some u) = G.degree u + 1 := by
        have hcu : c u ≠ j := fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
        have hnb : Gtilde.neighborFinset (.some u) =
            insert .none ((G.neighborFinset u).map ⟨.some, Option.some_injective V⟩) := by
          ext y
          rw [mem_neighborFinset]
          cases y with
          | none => simp [Gtilde, completePartiteGtilde, hcu]
          | some v => simp [Gtilde, completePartiteGtilde, mem_neighborFinset]
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hnb,
          Finset.card_insert_of_notMem (by simp), Finset.card_map]
      have hdeg_r : (Gtilde.degree (.some u) : ℝ) = (G.degree u : ℝ) + 1 := by
        rw [hdeg_u]; push_cast; rfl
      have hGu := hG_dense u
      have hV_eq : Fintype.card V = n := rfl
      rw [hV_eq] at hGu ⊢
      have hδ1' : δ ≤ 1 := hδ1.trans (by norm_num)
      push_cast; nlinarith

private lemma completePartiteGtilde_AB_props {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} {G : SimpleGraph V} (c : G.Coloring (Fin r))
    (hcomp : ∀ u v : V, c u ≠ c v → G.Adj u v) {i j : Fin r} (hi_ne_j : i ≠ j) :
    let part (k : Fin r) : Finset V := Finset.univ.filter fun v : V ↦ c v = k
    let Gtilde := completePartiteGtilde G c j
    let A : Finset (Option V) := (part i).map ⟨.some, Option.some_injective V⟩
    let B : Finset (Option V) := insert .none ((part j).map ⟨.some, Option.some_injective V⟩)
    Disjoint A B ∧ Gtilde.IsIndepSet (A : Set (Option V)) ∧ Gtilde.IsIndepSet (B : Set (Option V)) ∧
      (∀ x ∈ A, ∀ y : Option V, y ∉ A → Gtilde.Adj x y) ∧
      (∀ x ∈ B, ∀ y : Option V, y ∉ B → Gtilde.Adj x y) := by
  intro part Gtilde A B
  have hdisj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    rcases Finset.mem_map.mp hxA with ⟨u, hu, rfl⟩
    rcases Finset.mem_insert.mp hxB with h | h
    · cases h
    · rcases Finset.mem_map.mp h with ⟨v, hv, he⟩
      exact hi_ne_j ((Finset.mem_filter.mp hu).2.symm.trans
        (congrArg c (Option.some.inj he.symm) |>.trans (Finset.mem_filter.mp hv).2))
  refine ⟨hdisj_AB, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy _ hadj
    rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
    exact c.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  · intro x hx y hy _ hadj
    rcases Finset.mem_insert.mp hx with rfl | hx <;>
      rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hadj
    · rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩; exact hadj (Finset.mem_filter.mp hv).2
    · rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩; exact hadj (Finset.mem_filter.mp hu).2
    · rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
      exact c.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  · intro x hx y hy
    rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
    cases y with
    | none =>
      exact fun h ↦ hi_ne_j ((Finset.mem_filter.mp hu).2.symm.trans h)
    | some v =>
      have hv_not : v ∉ part i := fun h ↦ hy (Finset.mem_map.mpr ⟨v, h, rfl⟩)
      have hcv : c v ≠ i := fun h ↦ hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
      exact hcomp u v ((Finset.mem_filter.mp hu).2.symm ▸ hcv.symm)
  · intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · cases y with
      | none => exact absurd (Finset.mem_insert_self _ _) hy
      | some v =>
        exact fun hcv ↦ hy (Finset.mem_insert_of_mem
          (Finset.mem_map.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcv⟩, rfl⟩))
    · rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
      cases y with
      | none => exact absurd (Finset.mem_insert_self _ _) hy
      | some v =>
        have hv_not : v ∉ part j := fun h ↦
          hy (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨v, h, rfl⟩))
        have hcv : c v ≠ j := fun h ↦ hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
        exact hcomp u v ((Finset.mem_filter.mp hu).2.symm ▸ hcv.symm)

private lemma completePartite_rebalance_copy_step {W V : Type*} [Fintype W] [Fintype V]
    [DecidableEq V] {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H ≠ ⊥)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {r : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (c : G.Coloring (Fin r))
    (hcomp : ∀ u v : V, c u ≠ c v → G.Adj u v) (hG_dense : G.IsDeltaDense δ)
    {i j : Fin r} (hi_ne_j : i ≠ j) {a₀ : V} (ha₀ : c a₀ = i)
    (hij_card : (Finset.univ.filter fun v : V ↦ c v = j).card + 1 <
      (Finset.univ.filter fun v : V ↦ c v = i).card) :
    let part (k : Fin r) : Finset V := Finset.univ.filter fun v : V ↦ c v = k
    let G' := recolorGraph c a₀ j
    (G.labelledCopyCount H : ℝ) +
        2 * (H.edgeFinset.card : ℝ) * (1 - 3 * δ * (Fintype.card W : ℝ) ^ 3) *
          (((part i).card - (part j).card - 1 : ℕ) : ℝ) *
          (Fintype.card V : ℝ) ^ (Fintype.card W - 2) ≤
      (G'.labelledCopyCount H : ℝ) := by
  classical
  intro part G'
  let n := Fintype.card V
  let c' : V → Fin r := Function.update c a₀ j
  let Gtilde := completePartiteGtilde G c j
  let A : Finset (Option V) := (part i).map ⟨.some, Option.some_injective V⟩
  let B : Finset (Option V) := insert .none ((part j).map ⟨.some, Option.some_injective V⟩)
  have hGt_dense := completePartiteGtilde_isDeltaDense c hcomp hδ1 hG_dense hij_card
  obtain ⟨hdisj_AB, hA_indep, hB_indep, hAc, hBc⟩ := completePartiteGtilde_AB_props c hcomp hi_ne_j
  have ha0_mem : a₀ ∈ part i := Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀⟩
  have hA_card : A.card = (part i).card := Finset.card_map _
  have hB_card : B.card = (part j).card + 1 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
  have hij_lt : (part j).card + 1 < (part i).card := hij_card
  have hij_add : (part j).card + 1 ≤ (part i).card := Nat.le_of_lt hij_lt
  have hpart_i_le : ((part i).card : ℝ) ≤ δ * (n : ℝ) := by
    have hsub : G.neighborFinset a₀ ⊆ Finset.univ \ part i := by
      intro w hw; rw [mem_neighborFinset] at hw
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwi ↦
        c.valid hw (ha₀.trans (Finset.mem_filter.mp hwi).2.symm)⟩
    have hdeg_le : G.degree a₀ ≤ n - (part i).card := by
      rw [← card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans
        (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ])
    have hpart_le_n : (part i).card ≤ n := Finset.card_le_univ _
    have hsum_r : (G.degree a₀ : ℝ) + ((part i).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : G.degree a₀ + (part i).card ≤ n)
    linarith [hG_dense a₀]
  have hVb_le : (Fintype.card ({Option.none}ᶜ : Set (Option V)) : ℝ) ≤ (n : ℝ) := by
    have eCompl : ({Option.none}ᶜ : Set (Option V)) ≃ V :=
      { toFun := fun x ↦ match x with | ⟨.some v, _⟩ => v | ⟨.none, h⟩ => absurd rfl h
        invFun := fun v ↦ ⟨.some v, by simp⟩
        left_inv := fun x ↦ by
          rcases x with ⟨_ | v, hx⟩
          · exact absurd rfl hx
          · rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eCompl]
  have hdisj_ij : Disjoint (part i) (part j) := by
    rw [Finset.disjoint_left]; intro v hvi hvj
    exact hi_ne_j ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)
  have hij_le_n : (part i).card + (part j).card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj_ij]; exact Finset.card_le_univ _
  have hG0_ge : (1 - 2 * δ) * (n : ℝ) ≤ (((A ∪ B)ᶜ : Finset (Option V)).card : ℝ) := by
    have hcompl_add : ((A ∪ B)ᶜ : Finset (Option V)).card + (A ∪ B).card = n + 1 := by
      simpa only [Fintype.card_option] using Finset.card_compl_add_card (A ∪ B)
    have hAB_eq : (A ∪ B).card = (part i).card + (part j).card + 1 := by
      rw [Finset.card_union_of_disjoint hdisj_AB, hA_card, hB_card]; ring
    have heq_compl : ((A ∪ B)ᶜ : Finset (Option V)).card =
        n - ((part i).card + (part j).card) := by omega
    have hj_le_i_r : ((part j).card : ℝ) ≤ ((part i).card : ℝ) := by
      exact_mod_cast (by omega : (part j).card ≤ (part i).card)
    have hsub_r : ((n - ((part i).card + (part j).card) : ℕ) : ℝ) =
        (n : ℝ) - (((part i).card : ℝ) + ((part j).card : ℝ)) := by
      exact_mod_cast Int.ofNat_sub hij_le_n
    rw [heq_compl]; linarith
  have hAB_sum_le : (A.card : ℝ) + (B.card : ℝ) ≤ 2 * δ * (n : ℝ) := by
    rw [hA_card, hB_card]
    have hij_r : ((part j).card : ℝ) + 1 ≤ ((part i).card : ℝ) := by exact_mod_cast hij_add
    push_cast; linarith
  have hB_le_A : B.card ≤ A.card := by rw [hA_card, hB_card]; exact hij_add
  have hB1 : 1 ≤ B.card := by rw [hB_card]; omega
  have hreb := labelledCopyCount_rebalance_of_bounds hH hδ0 hδ1 hGt_dense hdisj_AB
    hA_indep hB_indep hAc hBc (Finset.mem_map.mpr ⟨a₀, ha0_mem, rfl⟩) (Finset.mem_insert_self _ _)
    hB_le_A hB1 (Nat.cast_nonneg _) (by convert hVb_le) (by convert hG0_ge) hAB_sum_le
  let isoG : Gtilde.induce ({Option.none}ᶜ : Set (Option V)) ≃g G :=
    { toEquiv :=
        { toFun := fun x ↦ match x with | ⟨.some v, _⟩ => v | ⟨.none, h⟩ => absurd rfl h
          invFun := fun v ↦ ⟨.some v, by simp⟩
          left_inv := fun x ↦ by
            rcases x with ⟨_ | v, hx⟩
            · exact absurd rfl hx
            · rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := fun {x y} ↦ by
        rcases x with ⟨_ | u, hx⟩
        · exact absurd rfl hx
        · rcases y with ⟨_ | v, hy⟩
          · exact absurd rfl hy
          · rfl }
  let isoG' : Gtilde.induce ({Option.some a₀}ᶜ : Set (Option V)) ≃g G' :=
    { toEquiv :=
        { toFun := fun x ↦ match x with | ⟨.none, _⟩ => a₀ | ⟨.some v, _⟩ => v
          invFun := fun v ↦ if hv : v = a₀ then ⟨.none, by simp⟩ else ⟨.some v, by simp [hv]⟩
          left_inv := fun x ↦ by
            rcases x with ⟨_ | v, hx⟩
            · simp
            · have hva : v ≠ a₀ := fun h ↦ hx (by simp [h])
              simp [hva]
          right_inv := fun v ↦ by by_cases hva : v = a₀ <;> simp [hva] }
      map_rel_iff' := fun {x y} ↦ by
        rcases x with ⟨_ | u, hx⟩ <;> rcases y with ⟨_ | v, hy⟩
        · simp [G', recolorGraph, Gtilde, completePartiteGtilde]
        · have hva : v ≠ a₀ := fun h ↦ hy (by simp [h])
          change (c' a₀ ≠ c' v) ↔ (c v ≠ j)
          simp only [c', Function.update_self, Function.update_of_ne hva]; exact ne_comm
        · have hua : u ≠ a₀ := fun h ↦ hx (by simp [h])
          change (c' u ≠ c' a₀) ↔ (c u ≠ j)
          simp only [c', Function.update_self, Function.update_of_ne hua]
        · have hua : u ≠ a₀ := fun h ↦ hx (by simp [h])
          have hva : v ≠ a₀ := fun h ↦ hy (by simp [h])
          change (c' u ≠ c' v) ↔ G.Adj u v
          simp only [c', Function.update_of_ne hua, Function.update_of_ne hva]
          exact ⟨hcomp u v, c.valid⟩ }
  have hG_iso : (Gtilde.induce ({Option.none}ᶜ : Set (Option V))).labelledCopyCount H =
      G.labelledCopyCount H := labelledCopyCount_iso_congr isoG (.refl)
  have hG'_iso : (Gtilde.induce ({Option.some a₀}ᶜ : Set (Option V))).labelledCopyCount H =
      G'.labelledCopyCount H := labelledCopyCount_iso_congr isoG' (.refl)
  have hreb' : (G.labelledCopyCount H : ℝ) +
      2 * (H.edgeFinset.card : ℝ) * ((A.card : ℝ) - (B.card : ℝ)) *
        (1 - 3 * δ * (Fintype.card W : ℝ) ^ 3) * (n : ℝ) ^ (Fintype.card W - 2) ≤
      (G'.labelledCopyCount H : ℝ) := by
    rw [← hG_iso, ← hG'_iso]
    convert hreb
  have hA_B_cast :
      ((A.card : ℝ) - (B.card : ℝ)) = (((part i).card - (part j).card - 1 : ℕ) : ℝ) := by
    rw [hA_card, hB_card]
    have h2 : (part i).card - (part j).card - 1 + ((part j).card + 1) = (part i).card := by omega
    have h2r : (((part i).card - (part j).card - 1 : ℕ) : ℝ) + ((part j).card : ℝ) + 1 =
        ((part i).card : ℝ) := by exact_mod_cast h2
    push_cast; linarith
  rw [hA_B_cast] at hreb'
  have hn_eq : (Fintype.card V : ℝ) = (n : ℝ) := rfl
  rw [hn_eq]
  linarith [hreb']

private lemma completePartite_rebalance_step {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H ≠ ⊥)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {r : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (c : G.Coloring (Fin r))
    (hcomp : ∀ u v : V, c u ≠ c v → G.Adj u v) (hG_dense : G.IsDeltaDense δ)
    {i j : Fin r}
    (hij_card : (Finset.univ.filter fun v : V ↦ c v = j).card + 1 <
      (Finset.univ.filter fun v : V ↦ c v = i).card)
    (ih : ∀ d' < (turanGraph (Fintype.card V) r).edgeFinset.card - G.edgeFinset.card,
      ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj], G'.Colorable r → G'.IsDeltaDense δ →
        (turanGraph (Fintype.card V) r).edgeFinset.card - G'.edgeFinset.card = d' →
        2 * (H.edgeFinset.card : ℝ) * (1 - 3 * δ * (Fintype.card W : ℝ) ^ 3) *
            (((turanGraph (Fintype.card V) r).edgeFinset.card : ℝ) - (G'.edgeFinset.card : ℝ)) *
            (Fintype.card V : ℝ) ^ (Fintype.card W - 2) ≤
          ((turanGraph (Fintype.card V) r).labelledCopyCount H : ℝ) -
            (G'.labelledCopyCount H : ℝ)) :
    2 * (H.edgeFinset.card : ℝ) * (1 - 3 * δ * (Fintype.card W : ℝ) ^ 3) *
        (((turanGraph (Fintype.card V) r).edgeFinset.card : ℝ) - (G.edgeFinset.card : ℝ)) *
        (Fintype.card V : ℝ) ^ (Fintype.card W - 2) ≤
      ((turanGraph (Fintype.card V) r).labelledCopyCount H : ℝ) - (G.labelledCopyCount H : ℝ) := by
  classical
  let n := Fintype.card V
  let part (k : Fin r) : Finset V := Finset.univ.filter fun v : V ↦ c v = k
  have hi_ne_j : i ≠ j := by rintro rfl; omega
  have hi_pos : 0 < (part i).card := by
    change 0 < (Finset.univ.filter fun v : V ↦ c v = i).card; omega
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hi_pos
  have hca0 : c a₀ = i := (Finset.mem_filter.mp ha₀).2
  let G' := recolorGraph c a₀ j
  have hcolG' : G'.Colorable r := ⟨Coloring.mk (Function.update c a₀ j) fun {_ _} h ↦ h⟩
  have hG'_dense := recolorGraph_isDeltaDense c hcomp hG_dense hi_ne_j hca0 hij_card
  have hstep_edges := completePartite_rebalance_edge_step c hcomp hi_ne_j hca0 hij_card
  have hG'e_le := card_edgeFinset_le_turan_of_colorable (G := G') hcolG'
  have hij_add : (part j).card + 1 < (part i).card := hij_card
  have hpos_step : 0 < (part i).card - (part j).card - 1 := by omega
  have hGe_lt : G.edgeFinset.card < G'.edgeFinset.card := by
    change _ < (recolorGraph c a₀ j).edgeFinset.card
    have hse : (recolorGraph c a₀ j).edgeFinset.card =
        G.edgeFinset.card + ((part i).card - (part j).card - 1) := hstep_edges
    omega
  have hGe_le : G.edgeFinset.card ≤ (turanGraph n r).edgeFinset.card :=
    card_edgeFinset_le_turan_of_colorable ⟨c⟩
  have hG'e_le' : G'.edgeFinset.card ≤ (turanGraph n r).edgeFinset.card := hG'e_le
  have hlt : (turanGraph n r).edgeFinset.card - G'.edgeFinset.card <
      (turanGraph n r).edgeFinset.card - G.edgeFinset.card := by omega
  have hIH := ih _ hlt G' hcolG' hG'_dense rfl
  have hstep_comb := completePartite_rebalance_copy_step hH hδ0 hδ1 c hcomp hG_dense hi_ne_j hca0
    hij_card
  have hedges_r : ((turanGraph n r).edgeFinset.card : ℝ) - (G.edgeFinset.card : ℝ) =
      (((turanGraph n r).edgeFinset.card : ℝ) - (G'.edgeFinset.card : ℝ)) +
        (((part i).card - (part j).card - 1 : ℕ) : ℝ) := by
    have h1 : (G'.edgeFinset.card : ℝ) =
        (G.edgeFinset.card : ℝ) + (((part i).card - (part j).card - 1 : ℕ) : ℝ) := by
      exact_mod_cast hstep_edges
    linarith
  calc 2 * (H.edgeFinset.card : ℝ) * (1 - 3 * δ * (Fintype.card W : ℝ) ^ 3) *
          (((turanGraph n r).edgeFinset.card : ℝ) - (G.edgeFinset.card : ℝ)) *
          (n : ℝ) ^ (Fintype.card W - 2)
      = 2 * (H.edgeFinset.card : ℝ) * (1 - 3 * δ * (Fintype.card W : ℝ) ^ 3) *
            (((turanGraph n r).edgeFinset.card : ℝ) - (G'.edgeFinset.card : ℝ)) *
            (n : ℝ) ^ (Fintype.card W - 2) +
          2 * (H.edgeFinset.card : ℝ) * (1 - 3 * δ * (Fintype.card W : ℝ) ^ 3) *
            (((part i).card - (part j).card - 1 : ℕ) : ℝ) *
            (n : ℝ) ^ (Fintype.card W - 2) := by rw [hedges_r]; ring
    _ ≤ ((turanGraph n r).labelledCopyCount H : ℝ) - (G'.labelledCopyCount H : ℝ) +
          ((G'.labelledCopyCount H : ℝ) - (G.labelledCopyCount H : ℝ)) :=
        add_le_add hIH (by linarith [hstep_comb])
    _ = ((turanGraph n r).labelledCopyCount H : ℝ) - (G.labelledCopyCount H : ℝ) := by ring

private lemma nonCompletePartite_add_edge_step {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H ≠ ⊥)
    {δ : ℝ} (hδ0 : 0 < δ) {r : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.Coloring (Fin r)) (hG_dense : G.IsDeltaDense δ)
    {u v : V} (hcuv : c u ≠ c v) (huv : ¬ G.Adj u v)
    (ih : ∀ d' < (turanGraph (Fintype.card V) r).edgeFinset.card - G.edgeFinset.card,
      ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj], G'.Colorable r → G'.IsDeltaDense δ →
        (turanGraph (Fintype.card V) r).edgeFinset.card - G'.edgeFinset.card = d' →
        2 * (H.edgeFinset.card : ℝ) * (1 - 3 * δ * (Fintype.card W : ℝ) ^ 3) *
            (((turanGraph (Fintype.card V) r).edgeFinset.card : ℝ) - (G'.edgeFinset.card : ℝ)) *
            (Fintype.card V : ℝ) ^ (Fintype.card W - 2) ≤
          ((turanGraph (Fintype.card V) r).labelledCopyCount H : ℝ) -
            (G'.labelledCopyCount H : ℝ)) :
    2 * (H.edgeFinset.card : ℝ) * (1 - 3 * δ * (Fintype.card W : ℝ) ^ 3) *
        (((turanGraph (Fintype.card V) r).edgeFinset.card : ℝ) - (G.edgeFinset.card : ℝ)) *
        (Fintype.card V : ℝ) ^ (Fintype.card W - 2) ≤
      ((turanGraph (Fintype.card V) r).labelledCopyCount H : ℝ) - (G.labelledCopyCount H : ℝ) := by
  classical
  let n := Fintype.card V
  have hne : u ≠ v := fun h ↦ hcuv (h ▸ rfl)
  let G'₀ : SimpleGraph V :=
    { Adj := fun a b ↦ G.Adj a b ∨ (a = u ∧ b = v ∨ a = v ∧ b = u) ∧ a ≠ b
      symm := ⟨fun a b hab ↦ by
        rcases hab with h | ⟨h1, hne'⟩
        · exact .inl (G.adj_symm h)
        · refine .inr ⟨?_, hne'.symm⟩
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .inr ⟨rfl, rfl⟩
          · exact .inl ⟨rfl, rfl⟩⟩
      loopless := ⟨fun a hab ↦ by
        rcases hab with h | ⟨_, hne'⟩
        · exact G.loopless.irrefl a h
        · exact hne' rfl⟩ }
  have heq_G' : G'₀ = G ⊔ SimpleGraph.edge u v := by
    ext a b; simp only [G'₀, sup_adj, edge_adj]
  have hcolG' : G'₀.Colorable r := ⟨Coloring.mk c fun {a b} hab ↦ by
    rcases hab with h | ⟨h1, _⟩
    · exact c.valid h
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcuv
      · exact hcuv.symm⟩
  have hG'_dense : G'₀.IsDeltaDense δ := hG_dense.mono_adj fun _ _ h ↦ .inl h
  have hG'_edge : G'₀.edgeFinset = insert s(u, v) G.edgeFinset := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeFinset, Finset.mem_insert, Sym2.eq_iff, G'₀]
    constructor
    · rintro (h | ⟨h1, _⟩)
      · exact .inr h
      · exact .inl h1
    · rintro (h1 | h)
      · refine .inr ⟨h1, ?_⟩
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne
        · exact hne.symm
      · exact .inl h
  have hnot_mem : s(u, v) ∉ G.edgeFinset := fun h ↦ huv (mem_edgeFinset.mp h)
  have hGe' : G'₀.edgeFinset.card = G.edgeFinset.card + 1 := by
    rw [hG'_edge, Finset.card_insert_of_notMem hnot_mem]
  have hG'e_le : G'₀.edgeFinset.card ≤ (turanGraph (Fintype.card V) r).edgeFinset.card :=
    card_edgeFinset_le_turan_of_colorable (G := G'₀) hcolG'
  have hGe_le : G.edgeFinset.card ≤ (turanGraph (Fintype.card V) r).edgeFinset.card :=
    card_edgeFinset_le_turan_of_colorable ⟨c⟩
  have hlt : (turanGraph (Fintype.card V) r).edgeFinset.card - G'₀.edgeFinset.card <
      (turanGraph (Fintype.card V) r).edgeFinset.card - G.edgeFinset.card := by omega
  have hIH := ih _ hlt G'₀ hcolG' hG'_dense rfl
  have hstep : 2 * (H.edgeFinset.card : ℝ) * (1 - 3 * δ * (Fintype.card W : ℝ) ^ 3) *
      (n : ℝ) ^ (Fintype.card W - 2) ≤
      (G'₀.labelledCopyCount H : ℝ) - (G.labelledCopyCount H : ℝ) := by
    rw [heq_G']; exact add_edge_copy_step hH hδ0 hG_dense hne huv
  have hedges_r : ((turanGraph n r).edgeFinset.card : ℝ) - (G.edgeFinset.card : ℝ) =
      (((turanGraph n r).edgeFinset.card : ℝ) - (G'₀.edgeFinset.card : ℝ)) + 1 := by
    have : (G'₀.edgeFinset.card : ℝ) = (G.edgeFinset.card : ℝ) + 1 := by exact_mod_cast hGe'
    linarith
  calc 2 * (H.edgeFinset.card : ℝ) * (1 - 3 * δ * (Fintype.card W : ℝ) ^ 3) *
          (((turanGraph n r).edgeFinset.card : ℝ) - (G.edgeFinset.card : ℝ)) *
          (n : ℝ) ^ (Fintype.card W - 2)
      = 2 * (H.edgeFinset.card : ℝ) * (1 - 3 * δ * (Fintype.card W : ℝ) ^ 3) *
            (((turanGraph n r).edgeFinset.card : ℝ) - (G'₀.edgeFinset.card : ℝ)) *
            (n : ℝ) ^ (Fintype.card W - 2) +
          2 * (H.edgeFinset.card : ℝ) * (1 - 3 * δ * (Fintype.card W : ℝ) ^ 3) *
            (n : ℝ) ^ (Fintype.card W - 2) := by rw [hedges_r]; ring
    _ ≤ ((turanGraph n r).labelledCopyCount H : ℝ) - (G'₀.labelledCopyCount H : ℝ) +
          ((G'₀.labelledCopyCount H : ℝ) - (G.labelledCopyCount H : ℝ)) := by linarith [hIH, hstep]
    _ = ((turanGraph n r).labelledCopyCount H : ℝ) - (G.labelledCopyCount H : ℝ) := by ring

/-- **Multipartite Turán comparison lemma.** For every finite graph `H` with at least one edge,
`0 < δ ≤ 1/4`, `r : ℕ`, and `r`-colorable `δ`-dense finite graph `G` on `n = v(G)` vertices,
`inj(H, T_r(n)) - inj(H, G) ≥ 2 e(H) (1 - 3δ v(H)^3) (e(T_r(n)) - e(G)) n^(v(H) - 2)`. -/
theorem labelledCopyCount_turanGraph_sub_ge_of_colorable
    {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H ≠ ⊥)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {r : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcol : G.Colorable r) (hG : G.IsDeltaDense δ) :
    2 * (H.edgeFinset.card : ℝ) * (1 - 3 * δ * (Fintype.card W : ℝ) ^ 3) *
        (((turanGraph (Fintype.card V) r).edgeFinset.card : ℝ) - (G.edgeFinset.card : ℝ)) *
        (Fintype.card V : ℝ) ^ (Fintype.card W - 2) ≤
      ((turanGraph (Fintype.card V) r).labelledCopyCount H : ℝ) -
        (G.labelledCopyCount H : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | _hr
  · have hemp : IsEmpty V := colorable_zero_iff.mp hcol
    have hV0 : Fintype.card V = 0 := Fintype.card_eq_zero
    have hGe0 : G.edgeFinset.card = 0 := Finset.card_eq_zero.mpr (by
      rw [edgeFinset_eq_empty]; ext u; exact isEmptyElim u)
    have hTe0 : (turanGraph (Fintype.card V) 0).edgeFinset.card = 0 := by
      rw [hV0]
      exact Finset.card_eq_zero.mpr (by rw [edgeFinset_eq_empty]; ext u; exact Fin.elim0 u)
    obtain ⟨u₀, _, _⟩ := ne_bot_iff_exists_adj.mp hH
    have hG_cnt0 : G.labelledCopyCount H = 0 := by
      rw [labelledCopyCount_eq_zero]; rintro ⟨φ⟩; exact isEmptyElim (φ u₀)
    have hT_cnt0 : (turanGraph (Fintype.card V) 0).labelledCopyCount H = 0 := by
      rw [labelledCopyCount_eq_zero]; rintro ⟨φ⟩
      have h0 : (φ u₀).val < Fintype.card V := (φ u₀).isLt; omega
    rw [hGe0, hTe0, hG_cnt0, hT_cnt0]; simp
  · let n := Fintype.card V
    have hstrong : ∀ d : ℕ, ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Colorable r → G.IsDeltaDense δ →
        (turanGraph n r).edgeFinset.card - G.edgeFinset.card = d →
        2 * (H.edgeFinset.card : ℝ) * (1 - 3 * δ * (Fintype.card W : ℝ) ^ 3) *
            (((turanGraph n r).edgeFinset.card : ℝ) - (G.edgeFinset.card : ℝ)) *
            (n : ℝ) ^ (Fintype.card W - 2) ≤
          ((turanGraph n r).labelledCopyCount H : ℝ) - (G.labelledCopyCount H : ℝ) := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro G _ hcolG hG_dense hd
        obtain ⟨c⟩ := hcolG
        by_cases hcomp : ∀ u v : V, c u ≠ c v → G.Adj u v
        · by_cases hbal : ∀ i j : Fin r,
              (Finset.univ.filter fun v : V ↦ c v = i).card ≤
                (Finset.univ.filter fun v : V ↦ c v = j).card + 1
          · obtain ⟨iso⟩ := iso_turanGraph_of_balanced c hcomp hbal
            rw [iso.card_edgeFinset_eq, labelledCopyCount_iso_congr iso .refl, sub_self, sub_self]
            simp
          · push Not at hbal
            obtain ⟨i, j, hij_card⟩ := hbal
            exact completePartite_rebalance_step hH hδ0 hδ1 c hcomp hG_dense hij_card
              fun d' hlt G' _ hcol' hdense' hd' ↦ ih d' (hd ▸ hlt) G' hcol' hdense' hd'
        · push Not at hcomp
          obtain ⟨u, v, hcuv, huv⟩ := hcomp
          exact nonCompletePartite_add_edge_step hH hδ0 c hG_dense hcuv huv
            fun d' hlt G' _ hcol' hdense' hd' ↦ ih d' (hd ▸ hlt) G' hcol' hdense' hd'
    exact hstrong _ G hcol hG rfl

end Papers.arxiv_2208_08499
