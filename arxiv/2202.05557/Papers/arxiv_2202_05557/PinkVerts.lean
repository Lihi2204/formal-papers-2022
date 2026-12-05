/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Scott, Paul Seymour, "Polynomial
   bounds for chromatic number. V. Excluding a tree of radius two and a complete multipartite
   graph", arXiv:2202.05557v1, https://arxiv.org/abs/2202.05557v1, DOI:
   https://doi.org/10.1016/j.jctb.2023.10.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HereditaryGraph.ChiBounded

/-!
# Pink Vertices Lemma (`arXiv:2202.05557v1`)

Formalization of the pink-vertices lemma from Alex Scott and Paul Seymour,
*Polynomial bounds for chromatic number. V. Excluding a tree of radius two and a complete
multipartite graph* (`arXiv:2202.05557v1`).

Given finite vertex sets `A, B` in a simple graph `G` and integers `k, t ≥ 1` and `l : ℕ`, if
every `t`-subset of `A` has an `l`-colorable common neighborhood in `B`, every vertex in `B` has at
least `t ^ (k - 1)` neighbors in `A`, and `B` is not `(k * A.card ^ (2 * k - 1) * l)`-colorable,
then there exist `k` distinct vertices `a 0, ..., a (k - 1) ∈ A` and `k` pairwise disjoint subsets
`L 0, ..., L (k - 1) ⊆ B`, none of which is `l`-colorable, such that for all `i, j` and every
`v ∈ L j`, `a i` is adjacent to `v` if and only if `i = j`.

We first prove a sharper version `pinkverts_tight` requiring only that `B` is not
`(k * A.card ^ k * l)`-colorable (by selecting the largest degree threshold `d*` whose upper
sublevel set `U_{d*}` still exceeds chromatic threshold `(k * |A| ^ (k + 1) + t ^ (k - 1)) * l`,
rather than partitioning into `|A|` equal-degree buckets), and then deduce `pinkverts` and
`pinkverts_chromaticNumber` directly.

Note: The proof does not use `Disjoint A B` or `1 ≤ l`, so `pinkverts_tight`, `pinkverts`, and
`pinkverts_chromaticNumber` strictly generalize the source statement by omitting those redundant
hypotheses (and avoiding unused propositional hypotheses); for `Disjoint A B`, each `a i`
automatically lies outside `L j`.

## Main declarations

- `pinkverts_tight`: Tightened pink-vertices lemma with threshold `k * A.card ^ k * l`.
- `pinkverts`: Theorem  in colorability form (generalizing by dropping the
  unused hypotheses `Disjoint A B` and `1 ≤ l`).
- `pinkverts_chromaticNumber`: Equivalent formulation in terms of `SimpleGraph.chromaticNumber`.

## Source correspondence

Corresponds to `main.tex`:
-  (lines 328–411): `pinkverts`, `pinkverts_chromaticNumber`, and the
  sharpened helper `pinkverts_tight`.
-/

public section

namespace Papers.arxiv_2202_05557

open SimpleGraph

section PinkVerts

private lemma exists_disjoint_subsets_of_mul_le_card {V : Type*}
    {S : Finset V} {m t : ℕ} (h : m * t ≤ S.card) :
    ∃ T : Fin m → Finset V,
      (∀ r, T r ⊆ S) ∧ (∀ r, (T r).card = t) ∧ Pairwise (fun r₁ r₂ ↦ Disjoint (T r₁) (T r₂)) := by
  classical
  induction m generalizing S with
  | zero =>
    exact ⟨Fin.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0⟩
  | succ m ih =>
    have htS : t ≤ S.card := le_trans (by simpa using Nat.le_mul_of_pos_left t (Nat.succ_pos m)) h
    obtain ⟨T₀, hT₀S, hT₀card⟩ := Finset.exists_subset_card_eq htS
    have hrem : m * t ≤ (S \ T₀).card := by
      rw [Finset.card_sdiff_of_subset hT₀S, hT₀card]
      have : m * t + t = (m + 1) * t := by ring
      omega
    obtain ⟨T', hT'S, hT'card, hT'disj⟩ := ih hrem
    refine ⟨Fin.cons T₀ T', ?_, ?_, ?_⟩
    · refine Fin.cases hT₀S fun r ↦ (hT'S r).trans Finset.sdiff_subset
    · refine Fin.cases hT₀card hT'card
    · intro r₁ r₂ hne
      induction r₁ using Fin.cases with
      | zero =>
        induction r₂ using Fin.cases with
        | zero => exact (hne rfl).elim
        | succ j =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact Finset.disjoint_of_subset_right (hT'S j) disjoint_sdiff_self_right
      | succ i =>
        induction r₂ using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact Finset.disjoint_of_subset_left (hT'S i) disjoint_sdiff_self_left
        | succ j =>
          simp only [Fin.cons_succ]
          exact hT'disj (fun h ↦ hne (congrArg Fin.succ h))

private lemma card_sdiff_le_of_card_le {V : Type*} [DecidableEq V]
    {X Y : Finset V} (h : X.card ≤ Y.card) : (X \ Y).card ≤ (Y \ X).card := by
  have h1 := Finset.card_sdiff_add_card_inter X Y
  have h2 := Finset.card_sdiff_add_card_inter Y X
  rw [Finset.inter_comm] at h2
  omega

private lemma exists_subset_complete_of_card_sdiff_lt {V : Type*} [DecidableEq V]
    {X Y : Finset V} {m : ℕ} {T : Fin m → Finset V}
    (hTsub : ∀ r, T r ⊆ X) (hTdisj : Pairwise (fun r₁ r₂ ↦ Disjoint (T r₁) (T r₂)))
    (hdiff : (X \ Y).card < m) :
    ∃ r : Fin m, T r ⊆ Y := by
  by_contra hnone
  push Not at hnone
  have hmem : ∀ r : Fin m, ∃ x ∈ T r, x ∈ X \ Y := by
    intro r
    obtain ⟨x, hxT, hxY⟩ := Finset.not_subset.mp (hnone r)
    exact ⟨x, hxT, Finset.mem_sdiff.mpr ⟨hTsub r hxT, hxY⟩⟩
  choose f hfT hfdiff using hmem
  have hfinj : Function.Injective f := by
    intro r₁ r₂ heq
    by_contra hne
    have hd := Finset.disjoint_left.mp (hTdisj hne) (hfT r₁)
    rw [heq] at hd
    exact hd (hfT r₂)
  have hcard : m ≤ (X \ Y).card := by
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
      _ ≤ (X \ Y).card := Finset.card_le_card fun x hx ↦ by
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx
        exact hfdiff r
  omega

private lemma not_colorable_biUnion_exists {ι V : Type*}
    {G : SimpleGraph V} {S : Finset V} {I : Finset ι} {F : ι → Finset V} {c : ℕ}
    (hcov : ∀ v ∈ S, ∃ i ∈ I, v ∈ F i)
    (hchi : ¬ (G.induce (S : Set V)).Colorable (I.card * c)) :
    ∃ i ∈ I, ¬ (G.induce (F i : Set V)).Colorable c := by
  by_contra hall
  push Not at hall
  have hsub : (S : Set V) ⊆ ⋃ i ∈ I, (F i : Set V) := by
    intro v hv
    obtain ⟨i, hiI, hvF⟩ := hcov v hv
    exact Set.mem_biUnion hiI hvF
  have hcol := colorable_induce_of_subset_biUnion (G := G) (c := fun _ ↦ c) hsub hall
  rw [Finset.sum_const, smul_eq_mul] at hcol
  exact hchi hcol

private lemma not_colorable_sdiff_of_colorable {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {C S : Finset V} {c₁ c₂ : ℕ}
    (hcol : (G.induce ((C \ S : Finset V) : Set V)).Colorable c₁)
    (hchi : ¬ (G.induce (C : Set V)).Colorable (c₁ + c₂)) :
    ¬ (G.induce (S : Set V)).Colorable c₂ := by
  intro hS
  have hsub : (C : Set V) ⊆ ((C \ S : Finset V) : Set V) ∪ (S : Set V) := by
    intro v hv
    by_cases hvS : v ∈ S
    · exact Or.inr hvS
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hv, hvS⟩)
  exact hchi (colorable_induce_of_subset_union hsub hcol hS)

private lemma exists_max_nat_prop {P : ℕ → Prop} {N : ℕ} (h0 : P 0) (hN : ¬ P (N + 1)) :
    ∃ m ≤ N, P m ∧ ¬ P (m + 1) := by
  classical
  induction N with
  | zero => exact ⟨0, le_rfl, h0, hN⟩
  | succ n ih =>
    by_cases h : P (n + 1)
    · exact ⟨n + 1, le_rfl, h, hN⟩
    · obtain ⟨m, hm, hPm, hPm'⟩ := ih h
      exact ⟨m, Nat.le_succ_of_le hm, hPm, hPm'⟩

private lemma card_fin_fun_zero_ne_one_add {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : 1 ≤ k) :
    (Finset.univ.filter (fun f : Fin (k + 1) → α ↦ f 0 ≠ f ⟨1, by omega⟩)).card +
        (Fintype.card α) ^ k ≤
      (Fintype.card α) ^ (k + 1) := by
  let g : (Fin k → α) → (Fin (k + 1) → α) := fun h ↦ Fin.cons (h ⟨0, hk⟩) h
  have hg_inj : Function.Injective g := by
    intro h₁ h₂ heq
    funext i
    have := congrFun heq i.succ
    simpa [g] using this
  have hg_mem : ∀ h : Fin k → α,
      g h ∈ Finset.univ.filter (fun f : Fin (k + 1) → α ↦ ¬ f 0 ≠ f ⟨1, by omega⟩) := by
    intro h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, g]
    have h1 : (⟨1, by omega⟩ : Fin (k + 1)) = Fin.succ ⟨0, hk⟩ := rfl
    rw [h1, Fin.cons_zero, Fin.cons_succ]
  have hle_eq : (Fintype.card α) ^ k ≤
      (Finset.univ.filter (fun f : Fin (k + 1) → α ↦ ¬ f 0 ≠ f ⟨1, by omega⟩)).card := by
    calc (Fintype.card α) ^ k
        = (Finset.univ : Finset (Fin k → α)).card := by simp [Fintype.card_pi]
      _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hg_inj).symm
      _ ≤ _ := Finset.card_le_card fun f hf ↦ by
        obtain ⟨h, -, rfl⟩ := Finset.mem_image.mp hf
        exact hg_mem h
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (k + 1) → α)))
    (p := fun f : Fin (k + 1) → α ↦ f 0 ≠ f ⟨1, by omega⟩)
  have huniv : (Finset.univ : Finset (Fin (k + 1) → α)).card = (Fintype.card α) ^ (k + 1) := by
    simp [Fintype.card_pi]
  omega

private def IsFeathering {V : Type*} (G : SimpleGraph V) (B : Finset V) (k l : ℕ)
    (a : Fin (k + 1) → V) (L : Fin k → Finset V) : Prop :=
  (∀ j, L j ⊆ B) ∧
  Pairwise (fun j₁ j₂ ↦ Disjoint (L j₁) (L j₂)) ∧
  (∀ j, ¬ (G.induce (L j : Set V)).Colorable l) ∧
  (∀ i : Fin (k + 1), ∀ j : Fin k, ∀ u ∈ L j, G.Adj (a i) u ↔ i = j.succ)

private def IsTail {V : Type*} (G : SimpleGraph V) (A B : Finset V) (k l : ℕ)
    (v : V) (a : Fin (k + 1) → V) : Prop :=
  Function.Injective a ∧
  (∀ i, a i ∈ A) ∧
  G.Adj (a 0) v ∧
  (∀ j : Fin k, ¬ G.Adj (a j.succ) v) ∧
  ∃ L : Fin k → Finset V, IsFeathering G B k l a L

private lemma pinkverts_tight_s_not_colorable {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B U : Finset V} {k l t d : ℕ} (hk_pos : 1 ≤ k) (ht : 1 ≤ t)
    (hUB : U ⊆ B) (hU_deg : ∀ u ∈ U, d ≤ (A.filter (G.Adj u)).card)
    (hcommon : ∀ T ⊆ A, T.card = t →
      (G.induce ({v : V | v ∈ B ∧ ∀ a ∈ T, G.Adj a v} : Set V)).Colorable l)
    (hdeg : ∀ v ∈ B, t ^ k ≤ (A.filter (G.Adj v)).card)
    (hUchi : ¬ (G.induce (U : Set V)).Colorable ((k * A.card ^ (k + 1) + t ^ (k - 1)) * l))
    {v : V} (hvB : v ∈ B) (hv_deg : (A.filter (G.Adj v)).card ≤ d) :
    ¬ (G.induce ((U.filter (fun u ↦
      t ^ (k - 1) ≤ (A.filter (G.Adj u) \ A.filter (G.Adj v)).card ∧
      ¬ (A.filter (G.Adj v) ⊆ A.filter (G.Adj u))) : Finset V) : Set V)).Colorable
        (k * A.card ^ (k + 1) * l) := by
  let N : V → Finset V := fun u ↦ A.filter (G.Adj u)
  let Sv : Finset V := U.filter (fun u ↦ t ^ (k - 1) ≤ (N u \ N v).card ∧ ¬ (N v ⊆ N u))
  have hNv_ge : t ^ (k - 1) * t ≤ (N v).card := by
    have hpow : t ^ (k - 1) * t = t ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [hpow]; exact hdeg v hvB
  obtain ⟨T, hTsub, hTcard, hTdisj⟩ := exists_disjoint_subsets_of_mul_le_card hNv_ge
  have htk1_pos : 0 < t ^ (k - 1) := Nat.pos_of_ne_zero (by positivity)
  have hcol_diff : (G.induce ((U \ Sv : Finset V) : Set V)).Colorable (t ^ (k - 1) * l) := by
    have hsub_u : ((U \ Sv : Finset V) : Set V) ⊆
        ⋃ r ∈ (Finset.univ : Finset (Fin (t ^ (k - 1)))),
          ({u : V | u ∈ B ∧ ∀ a ∈ T r, G.Adj a u} : Set V) := by
      intro u hu
      obtain ⟨huU, huS⟩ := Finset.mem_sdiff.mp hu
      have hnot := Finset.mem_filter.not.mp huS
      push Not at hnot
      by_cases hsub_nv : N v ⊆ N u
      · refine Set.mem_biUnion (Finset.mem_univ ⟨0, htk1_pos⟩)
          ⟨hUB huU, fun a ha ↦ (Finset.mem_filter.mp (hsub_nv (hTsub ⟨0, htk1_pos⟩ ha))).2.symm⟩
      · have hlt : (N u \ N v).card < t ^ (k - 1) := by
          by_contra hge
          push Not at hge
          exact hsub_nv (hnot huU hge)
        have hlt' : (N v \ N u).card < t ^ (k - 1) :=
          lt_of_le_of_lt (card_sdiff_le_of_card_le (hv_deg.trans (hU_deg u huU))) hlt
        obtain ⟨r, hr⟩ := exists_subset_complete_of_card_sdiff_lt hTsub hTdisj hlt'
        exact Set.mem_biUnion (Finset.mem_univ r)
          ⟨hUB huU, fun a ha ↦ (Finset.mem_filter.mp (hr ha)).2.symm⟩
    simpa using colorable_induce_of_subset_biUnion (G := G) (c := fun _ ↦ l) hsub_u
      fun r _ ↦ hcommon (T r) ((hTsub r).trans (Finset.filter_subset _ _)) (hTcard r)
  have hsum_eq : t ^ (k - 1) * l + k * A.card ^ (k + 1) * l =
      (k * A.card ^ (k + 1) + t ^ (k - 1)) * l := by ring
  exact not_colorable_sdiff_of_colorable hcol_diff (by rwa [hsum_eq])

private lemma pinkverts_tight_exists_tail {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B U : Finset V} {k l t : ℕ} (hUB : U ⊆ B)
    (hcommon : ∀ T ⊆ A, T.card = t →
      (G.induce ({v : V | v ∈ B ∧ ∀ a ∈ T, G.Adj a v} : Set V)).Colorable l)
    (ih : ∀ (A' B' : Finset V),
      (∀ T ⊆ A', T.card = t →
        (G.induce ({v : V | v ∈ B' ∧ ∀ a ∈ T, G.Adj a v} : Set V)).Colorable l) →
      (∀ v ∈ B', t ^ (k - 1) ≤ (A'.filter (G.Adj v)).card) →
      ¬ (G.induce (B' : Set V)).Colorable (k * A'.card ^ k * l) →
      ∃ (a : Fin k → V) (L : Fin k → Finset V),
        Function.Injective a ∧
        (∀ i, a i ∈ A') ∧
        (∀ i, L i ⊆ B') ∧
        Pairwise (fun i j ↦ Disjoint (L i) (L j)) ∧
        (∀ i, ¬ (G.induce (L i : Set V)).Colorable l) ∧
        (∀ i j, ∀ v ∈ L j, G.Adj (a i) v ↔ i = j))
    {v : V}
    (hSchi : ¬ (G.induce ((U.filter (fun u ↦
      t ^ (k - 1) ≤ (A.filter (G.Adj u) \ A.filter (G.Adj v)).card ∧
      ¬ (A.filter (G.Adj v) ⊆ A.filter (G.Adj u))) : Finset V) : Set V)).Colorable
        (k * A.card ^ (k + 1) * l)) :
    ∃ a : Fin (k + 1) → V, IsTail G A B k l v a := by
  let N : V → Finset V := fun u ↦ A.filter (G.Adj u)
  let Sv : Finset V := U.filter (fun u ↦ t ^ (k - 1) ≤ (N u \ N v).card ∧ ¬ (N v ⊆ N u))
  have hcov_nonadj : ∀ u ∈ Sv, ∃ a₁ ∈ N v, u ∈ Sv.filter (fun w ↦ ¬ G.Adj a₁ w) := by
    intro u huS
    have hnot_sub : ¬ (N v ⊆ N u) := (Finset.mem_filter.mp huS).2.2
    obtain ⟨a₁, ha₁Nv, ha₁Nu⟩ := Finset.not_subset.mp hnot_sub
    refine ⟨a₁, ha₁Nv, Finset.mem_filter.mpr ⟨huS, fun hadj ↦ ha₁Nu ?_⟩⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha₁Nv).1, hadj.symm⟩
  have hSchi_mul :
      ¬ (G.induce (Sv : Set V)).Colorable ((N v).card * (k * A.card ^ k * l)) := by
    intro hcol
    have hle : (N v).card * (k * A.card ^ k * l) ≤ k * A.card ^ (k + 1) * l := by
      calc (N v).card * (k * A.card ^ k * l)
          ≤ A.card * (k * A.card ^ k * l) :=
            Nat.mul_le_mul_right _ (Finset.card_filter_le A (G.Adj v))
        _ = k * A.card ^ (k + 1) * l := by rw [pow_succ]; ring
    exact hSchi (hcol.mono hle)
  obtain ⟨a₁, ha₁Nv, hB'chi⟩ := not_colorable_biUnion_exists hcov_nonadj hSchi_mul
  let B' : Finset V := Sv.filter (fun w ↦ ¬ G.Adj a₁ w)
  have hB'S : B' ⊆ Sv := Finset.filter_subset _ _
  have hB'B : B' ⊆ B := (hB'S.trans (Finset.filter_subset _ _)).trans hUB
  have hcommon' : ∀ T ⊆ A \ N v, T.card = t →
      (G.induce ({w : V | w ∈ B' ∧ ∀ a ∈ T, G.Adj a w} : Set V)).Colorable l :=
    fun T hT hTcard ↦ (hcommon T (hT.trans Finset.sdiff_subset) hTcard).induce_mono
      fun _ hw ↦ ⟨hB'B hw.1, hw.2⟩
  have hdeg' : ∀ u ∈ B', t ^ (k - 1) ≤ ((A \ N v).filter (G.Adj u)).card := by
    intro u hu
    have hEq : (A \ N v).filter (G.Adj u) = N u \ N v := by
      ext x; simp only [N, Finset.mem_filter, Finset.mem_sdiff]; tauto
    rw [hEq]; exact (Finset.mem_filter.mp (hB'S hu)).2.1
  have hchi' :
      ¬ (G.induce (B' : Set V)).Colorable (k * (A \ N v).card ^ k * l) := fun hcol ↦
    hB'chi (hcol.mono (Nat.mul_le_mul_right l (Nat.mul_le_mul_left k
      (Nat.pow_le_pow_left (Finset.card_le_card Finset.sdiff_subset) _))))
  obtain ⟨a', L', ha'inj, ha'mem, hL'sub, hL'disj, hL'chi, hL'adj⟩ :=
    ih (A \ N v) B' hcommon' hdeg' hchi'
  refine ⟨Fin.cons a₁ a', ?_, ?_, ?_, ?_, L', fun j ↦ (hL'sub j).trans hB'B, hL'disj, hL'chi, ?_⟩
  · intro i j heq
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j' =>
        simp only [Fin.cons_zero, Fin.cons_succ] at heq
        exact ((Finset.mem_sdiff.mp (ha'mem j')).2 (heq ▸ ha₁Nv)).elim
    | succ i' =>
      induction j using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.cons_succ] at heq
        exact ((Finset.mem_sdiff.mp (ha'mem i')).2 (heq.symm ▸ ha₁Nv)).elim
      | succ j' =>
        simp only [Fin.cons_succ] at heq
        exact congrArg Fin.succ (ha'inj heq)
  · exact Fin.cases (Finset.mem_filter.mp ha₁Nv).1 fun j ↦ Finset.sdiff_subset (ha'mem j)
  · exact (Finset.mem_filter.mp ha₁Nv).2.symm
  · intro j hadj
    exact (Finset.mem_sdiff.mp (ha'mem j)).2
      (Finset.mem_filter.mpr ⟨Finset.sdiff_subset (ha'mem j), hadj.symm⟩)
  · intro i j u hu
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact ⟨fun hadj ↦ ((Finset.mem_filter.mp (hL'sub j hu)).2 hadj).elim,
        fun h ↦ (Fin.succ_ne_zero j h.symm).elim⟩
    | succ i' =>
      simp only [Fin.cons_succ, Fin.succ_inj]
      exact hL'adj i' j u hu

private lemma pinkverts_tight_step {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {k l t : ℕ} (hk_pos : 1 ≤ k) (ht : 1 ≤ t)
    (ih : ∀ (A B : Finset V),
      (∀ T ⊆ A, T.card = t →
        (G.induce ({v : V | v ∈ B ∧ ∀ a ∈ T, G.Adj a v} : Set V)).Colorable l) →
      (∀ v ∈ B, t ^ (k - 1) ≤ (A.filter (G.Adj v)).card) →
      ¬ (G.induce (B : Set V)).Colorable (k * A.card ^ k * l) →
      ∃ (a : Fin k → V) (L : Fin k → Finset V),
        Function.Injective a ∧
        (∀ i, a i ∈ A) ∧
        (∀ i, L i ⊆ B) ∧
        Pairwise (fun i j ↦ Disjoint (L i) (L j)) ∧
        (∀ i, ¬ (G.induce (L i : Set V)).Colorable l) ∧
        (∀ i j, ∀ v ∈ L j, G.Adj (a i) v ↔ i = j))
    (A B : Finset V)
    (hcommon : ∀ T ⊆ A, T.card = t →
      (G.induce ({v : V | v ∈ B ∧ ∀ a ∈ T, G.Adj a v} : Set V)).Colorable l)
    (hdeg : ∀ v ∈ B, t ^ k ≤ (A.filter (G.Adj v)).card)
    (hchi : ¬ (G.induce (B : Set V)).Colorable ((k + 1) * A.card ^ (k + 1) * l)) :
    ∃ (a : Fin (k + 1) → V) (L : Fin (k + 1) → Finset V),
      Function.Injective a ∧
      (∀ i, a i ∈ A) ∧
      (∀ i, L i ⊆ B) ∧
      Pairwise (fun i j ↦ Disjoint (L i) (L j)) ∧
      (∀ i, ¬ (G.induce (L i : Set V)).Colorable l) ∧
      (∀ i j, ∀ v ∈ L j, G.Adj (a i) v ↔ i = j) := by
  classical
  have hBne : B.Nonempty := by
    by_contra hBempty
    rw [Finset.not_nonempty_iff_eq_empty] at hBempty
    subst hBempty
    have : IsEmpty ((∅ : Finset V) : Set V) := by simp
    exact hchi (Colorable.of_isEmpty _)
  obtain ⟨v₀, hv₀B⟩ := hBne
  have htk_le_A : t ^ k ≤ A.card :=
    (hdeg v₀ hv₀B).trans (Finset.card_filter_le A (G.Adj v₀))
  have htk_pos : 1 ≤ t ^ k := Nat.one_le_pow k t ht
  have hA_pos : 1 ≤ A.card := htk_pos.trans htk_le_A
  have htk1_le_Ak : t ^ (k - 1) ≤ A.card ^ k :=
    ((Nat.pow_le_pow_right ht (by omega)).trans htk_le_A).trans (le_self_pow₀ hA_pos (by omega))
  let N : V → Finset V := fun v ↦ A.filter (G.Adj v)
  let c' : ℕ := k * A.card ^ (k + 1) + t ^ (k - 1)
  let Uf : ℕ → Finset V := fun m ↦ B.filter (fun u ↦ m ≤ (N u).card)
  have hU0 : ¬ (G.induce (Uf 0 : Set V)).Colorable (c' * l) := by
    have hEq : Uf 0 = B := by ext u; simp [Uf]
    rw [hEq]
    intro hcol
    have hle : c' * l ≤ (k + 1) * A.card ^ (k + 1) * l := by
      have htk1_le : t ^ (k - 1) ≤ A.card ^ (k + 1) :=
        htk1_le_Ak.trans (Nat.pow_le_pow_right hA_pos (by omega))
      have hc' : c' ≤ (k + 1) * A.card ^ (k + 1) := by
        have h1 : (k + 1) * A.card ^ (k + 1) = k * A.card ^ (k + 1) + A.card ^ (k + 1) := by ring
        dsimp only [c']; omega
      exact Nat.mul_le_mul_right l hc'
    exact hchi (hcol.mono hle)
  have hUtop : (G.induce (Uf (A.card + 1) : Set V)).Colorable (c' * l) := by
    have hEmp : Uf (A.card + 1) = ∅ := by
      ext u
      simp only [Uf, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
      intro _
      exact Nat.lt_succ_of_le (Finset.card_filter_le A (G.Adj u))
    rw [hEmp]
    have : IsEmpty ((∅ : Finset V) : Set V) := by simp
    exact Colorable.of_isEmpty _
  obtain ⟨d, _, hUchi, hU1col⟩ := exists_max_nat_prop
    (P := fun m ↦ ¬ (G.induce (Uf m : Set V)).Colorable (c' * l)) (N := A.card)
    hU0 (not_not.mpr hUtop)
  rw [not_not] at hU1col
  let U : Finset V := Uf d
  let C : Finset V := B \ Uf (d + 1)
  have hUB : U ⊆ B := Finset.filter_subset _ _
  have hCB : C ⊆ B := Finset.sdiff_subset
  have hU_deg : ∀ u ∈ U, d ≤ (N u).card := fun u hu ↦ (Finset.mem_filter.mp hu).2
  have hC_deg : ∀ v ∈ C, (N v).card ≤ d := by
    intro v hv
    obtain ⟨hvB, hvU1⟩ := Finset.mem_sdiff.mp hv
    have hnot := Finset.mem_filter.not.mp hvU1
    push Not at hnot
    have := hnot hvB
    omega
  have hexists_tail : ∀ v ∈ C, ∃ a : Fin (k + 1) → V, IsTail G A B k l v a := fun v hvC ↦
    pinkverts_tight_exists_tail G hUB hcommon ih
      (pinkverts_tight_s_not_colorable G hk_pos ht hUB hU_deg hcommon hdeg hUchi
        (hCB hvC) (hC_deg v hvC))
  let Fset : Finset (Fin (k + 1) → A) :=
    Finset.univ.filter (fun f : Fin (k + 1) → A ↦ f 0 ≠ f ⟨1, by omega⟩)
  let M : (Fin (k + 1) → A) → Finset V :=
    fun f ↦ C.filter (fun v ↦ IsTail G A B k l v (fun i ↦ (f i).1))
  have hcov_tail : ∀ v ∈ C, ∃ f ∈ Fset, v ∈ M f := by
    intro v hvC
    obtain ⟨a, ha_tail⟩ := hexists_tail v hvC
    let f : Fin (k + 1) → A := fun i ↦ ⟨a i, ha_tail.2.1 i⟩
    have hf01 : f 0 ≠ f ⟨1, by omega⟩ := by
      intro heq
      have h01 : (0 : Fin (k + 1)) = ⟨1, by omega⟩ := ha_tail.1 (congrArg Subtype.val heq)
      exact absurd (congrArg Fin.val h01) (by simp)
    exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf01⟩, Finset.mem_filter.mpr ⟨hvC, ha_tail⟩⟩
  have hFcard : Fset.card + A.card ^ k ≤ A.card ^ (k + 1) := by
    simpa [Fset, Fintype.card_coe] using card_fin_fun_zero_ne_one_add (α := A) hk_pos
  have hCchi_fn : ¬ (G.induce (C : Set V)).Colorable (Fset.card * l) := by
    intro hCcol
    have hsub : (B : Set V) ⊆ (Uf (d + 1) : Set V) ∪ (C : Set V) := by
      intro v hv
      by_cases hvU : v ∈ Uf (d + 1)
      · exact Or.inl hvU
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hv, hvU⟩)
    have hBcol := colorable_induce_of_subset_union hsub hU1col hCcol
    have hsum_le : c' * l + Fset.card * l ≤ (k + 1) * A.card ^ (k + 1) * l := by
      have h1 : (k + 1) * A.card ^ (k + 1) = k * A.card ^ (k + 1) + A.card ^ (k + 1) := by ring
      have hcF : c' + Fset.card ≤ (k + 1) * A.card ^ (k + 1) := by dsimp only [c']; omega
      calc c' * l + Fset.card * l = (c' + Fset.card) * l := by ring
        _ ≤ (k + 1) * A.card ^ (k + 1) * l := Nat.mul_le_mul_right l hcF
    exact hchi (hBcol.mono hsum_le)
  obtain ⟨f, -, hMchi⟩ := not_colorable_biUnion_exists hcov_tail hCchi_fn
  have hMne : (M f).Nonempty := by
    by_contra hMempty
    rw [Finset.not_nonempty_iff_eq_empty] at hMempty
    have : IsEmpty ((M f : Finset V) : Set V) := by simp [hMempty]
    exact hMchi (Colorable.of_isEmpty l)
  obtain ⟨v₁, hv₁M⟩ := hMne
  obtain ⟨hfinj, hfmem, -, -, L', hL'sub, hL'disj, hL'chi, hL'adj⟩ := (Finset.mem_filter.mp hv₁M).2
  refine ⟨fun i ↦ (f i).1, Fin.cons (M f) L', hfinj, hfmem,
    Fin.cases ((Finset.filter_subset _ _).trans hCB) hL'sub,
    ?_, Fin.cases hMchi hL'chi, ?_⟩
  · intro i j hne
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (hne rfl).elim
      | succ j' =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        refine Finset.disjoint_left.mpr fun w hwM hwL ↦ ?_
        exact Fin.succ_ne_zero j'
          ((hL'adj 0 j' w hwL).mp (Finset.mem_filter.mp hwM).2.2.2.1).symm
    | succ i' =>
      induction j using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        refine Finset.disjoint_right.mpr fun w hwM hwL ↦ ?_
        exact Fin.succ_ne_zero i'
          ((hL'adj 0 i' w hwL).mp (Finset.mem_filter.mp hwM).2.2.2.1).symm
      | succ j' =>
        simp only [Fin.cons_succ]
        exact hL'disj (fun h ↦ hne (congrArg Fin.succ h))
  · intro i j v hv
    induction j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero] at hv
      have htv := (Finset.mem_filter.mp hv).2
      induction i using Fin.cases with
      | zero => simp [htv.2.2.1]
      | succ i' => simp [htv.2.2.2.1 i']
    | succ j' =>
      simp only [Fin.cons_succ] at hv
      exact hL'adj i j' v hv

private lemma pinkverts_tight_aux {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {l t : ℕ} (ht : 1 ≤ t) :
    ∀ k : ℕ, 1 ≤ k →
      ∀ (A B : Finset V),
        (∀ T ⊆ A, T.card = t →
          (G.induce ({v : V | v ∈ B ∧ ∀ a ∈ T, G.Adj a v} : Set V)).Colorable l) →
        (∀ v ∈ B, t ^ (k - 1) ≤ (A.filter (G.Adj v)).card) →
        ¬ (G.induce (B : Set V)).Colorable (k * A.card ^ k * l) →
        ∃ (a : Fin k → V) (L : Fin k → Finset V),
          Function.Injective a ∧
          (∀ i, a i ∈ A) ∧
          (∀ i, L i ⊆ B) ∧
          Pairwise (fun i j ↦ Disjoint (L i) (L j)) ∧
          (∀ i, ¬ (G.induce (L i : Set V)).Colorable l) ∧
          (∀ i j, ∀ v ∈ L j, G.Adj (a i) v ↔ i = j) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ A B hcommon hdeg hchi
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hcov : ∀ v ∈ B, ∃ a ∈ A, v ∈ B.filter (G.Adj a) := by
        intro v hv
        have hpos : 1 ≤ (A.filter (G.Adj v)).card := by simpa using hdeg v hv
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)
        obtain ⟨haA, hva⟩ := Finset.mem_filter.mp ha
        exact ⟨a, haA, Finset.mem_filter.mpr ⟨hv, hva.symm⟩⟩
      obtain ⟨a₀, ha₀A, hL₀chi⟩ := not_colorable_biUnion_exists hcov (by simpa using hchi)
      refine ⟨fun _ ↦ a₀, fun _ ↦ B.filter (G.Adj a₀), fun i j _ ↦ Fin.ext (by omega),
        fun _ ↦ ha₀A, fun _ ↦ Finset.filter_subset _ _,
        fun i j hij ↦ (hij (Fin.ext (by omega))).elim, fun _ ↦ hL₀chi, ?_⟩
      intro i j v hv
      have hij : i = j := Fin.ext (by omega)
      subst hij
      simp only [iff_true]
      exact (Finset.mem_filter.mp hv).2
    · exact pinkverts_tight_step G hk_pos ht (ih hk_pos) A B hcommon
        (by simpa only [Nat.add_sub_cancel] using hdeg) hchi

/-- **Tightened Pink Vertices Lemma**: sharper form of  requiring only that `B`
is not `(k * A.card ^ k * l)`-colorable (saving a factor of `A.card ^ (k - 1)` over the source
threshold `k * A.card ^ (2 * k - 1) * l`). -/
theorem pinkverts_tight {V : Type*} (G : SimpleGraph V)
    (A B : Finset V) {k l t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hcommon : ∀ T ⊆ A, T.card = t →
      (G.induce ({v : V | v ∈ B ∧ ∀ a ∈ T, G.Adj a v} : Set V)).Colorable l)
    (hdeg : ∀ v ∈ B, t ^ (k - 1) ≤ ({a : V | a ∈ A ∧ G.Adj v a} : Set V).ncard)
    (hchi : ¬ (G.induce (B : Set V)).Colorable (k * A.card ^ k * l)) :
    ∃ (a : Fin k → V) (L : Fin k → Finset V),
      Function.Injective a ∧
      (∀ i, a i ∈ A) ∧
      (∀ i, L i ⊆ B) ∧
      Pairwise (fun i j ↦ Disjoint (L i) (L j)) ∧
      (∀ i, ¬ (G.induce (L i : Set V)).Colorable l) ∧
      (∀ i j, ∀ v ∈ L j, G.Adj (a i) v ↔ i = j) := by
  classical
  have hdeg' : ∀ v ∈ B, t ^ (k - 1) ≤ (A.filter (G.Adj v)).card := by
    intro v hv
    have hEq : ({a : V | a ∈ A ∧ G.Adj v a} : Set V) =
        ((A.filter (G.Adj v) : Finset V) : Set V) := by
      ext a
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
    have hv' := hdeg v hv
    rw [hEq, Set.ncard_coe_finset] at hv'
    exact hv'
  exact pinkverts_tight_aux G ht k hk A B hcommon hdeg' hchi

/-- **Pink Vertices Lemma**: Given finite vertex sets `A` and `B` in a
simple graph `G`, integers `k, t ≥ 1`, and `l : ℕ`, suppose that
1. for every `T ⊆ A` of cardinality `t`, the set of vertices in `B` complete to `T` is
   `l`-colorable;
2. every vertex in `B` has at least `t ^ (k - 1)` neighbors in `A`; and
3. `B` is not `(k * A.card ^ (2 * k - 1) * l)`-colorable.

Then there exist `k` distinct vertices `a 0, ..., a (k - 1) ∈ A` and `k` pairwise disjoint subsets
`L 0, ..., L (k - 1) ⊆ B`, none of which is `l`-colorable, such that for all `i, j : Fin k` and
every `v ∈ L j`, `a i` is adjacent to `v` if and only if `i = j`. -/
theorem pinkverts {V : Type*} (G : SimpleGraph V)
    (A B : Finset V) {k l t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hcommon : ∀ T ⊆ A, T.card = t →
      (G.induce ({v : V | v ∈ B ∧ ∀ a ∈ T, G.Adj a v} : Set V)).Colorable l)
    (hdeg : ∀ v ∈ B, t ^ (k - 1) ≤ ({a : V | a ∈ A ∧ G.Adj v a} : Set V).ncard)
    (hchi : ¬ (G.induce (B : Set V)).Colorable (k * A.card ^ (2 * k - 1) * l)) :
    ∃ (a : Fin k → V) (L : Fin k → Finset V),
      Function.Injective a ∧
      (∀ i, a i ∈ A) ∧
      (∀ i, L i ⊆ B) ∧
      Pairwise (fun i j ↦ Disjoint (L i) (L j)) ∧
      (∀ i, ¬ (G.induce (L i : Set V)).Colorable l) ∧
      (∀ i j, ∀ v ∈ L j, G.Adj (a i) v ↔ i = j) := by
  have hBne : B.Nonempty := by
    by_contra hBempty
    rw [Finset.not_nonempty_iff_eq_empty] at hBempty
    subst hBempty
    have : IsEmpty ((∅ : Finset V) : Set V) := by simp
    exact hchi (Colorable.of_isEmpty _)
  obtain ⟨v₀, hv₀B⟩ := hBne
  have hA_pos : 1 ≤ A.card := by
    have h1 : 1 ≤ ({a : V | a ∈ A ∧ G.Adj v₀ a} : Set V).ncard :=
      (Nat.one_le_pow (k - 1) t ht).trans (hdeg v₀ hv₀B)
    have h2 : ({a : V | a ∈ A ∧ G.Adj v₀ a} : Set V).ncard ≤ A.card := by
      rw [← Set.ncard_coe_finset A]
      exact Set.ncard_le_ncard (fun a ha ↦ ha.1) A.finite_toSet
    exact h1.trans h2
  have hchi_tight : ¬ (G.induce (B : Set V)).Colorable (k * A.card ^ k * l) := fun hcol ↦
    hchi (hcol.mono (Nat.mul_le_mul_right l (Nat.mul_le_mul_left k
      (Nat.pow_le_pow_right hA_pos (by omega)))))
  exact pinkverts_tight G A B hk ht hcommon hdeg hchi_tight

/-- Chromatic-number formulation of `pinkverts`: replaces colorability hypotheses and
conclusions with inequalities on `SimpleGraph.chromaticNumber`. -/
theorem pinkverts_chromaticNumber {V : Type*} (G : SimpleGraph V)
    (A B : Finset V) {k l t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hcommon : ∀ T ⊆ A, T.card = t →
      (G.induce ({v : V | v ∈ B ∧ ∀ a ∈ T, G.Adj a v} : Set V)).chromaticNumber ≤ (l : ℕ∞))
    (hdeg : ∀ v ∈ B, t ^ (k - 1) ≤ ({a : V | a ∈ A ∧ G.Adj v a} : Set V).ncard)
    (hchi : (k * A.card ^ (2 * k - 1) * l : ℕ∞) < (G.induce (B : Set V)).chromaticNumber) :
    ∃ (a : Fin k → V) (L : Fin k → Finset V),
      Function.Injective a ∧
      (∀ i, a i ∈ A) ∧
      (∀ i, L i ⊆ B) ∧
      Pairwise (fun i j ↦ Disjoint (L i) (L j)) ∧
      (∀ i, (l : ℕ∞) < (G.induce (L i : Set V)).chromaticNumber) ∧
      (∀ i j, ∀ v ∈ L j, G.Adj (a i) v ↔ i = j) := by
  have hcommon' : ∀ T ⊆ A, T.card = t →
      (G.induce ({v : V | v ∈ B ∧ ∀ a ∈ T, G.Adj a v} : Set V)).Colorable l :=
    fun T hT hcard ↦ chromaticNumber_le_iff_colorable.mp (hcommon T hT hcard)
  have hchi' : ¬ (G.induce (B : Set V)).Colorable (k * A.card ^ (2 * k - 1) * l) := by
    intro hcol
    exact not_le_of_gt hchi (chromaticNumber_le_iff_colorable.mpr hcol)
  obtain ⟨a, L, hinj, haA, hLB, hdisjL, hchiL, hadj⟩ :=
    pinkverts G A B hk ht hcommon' hdeg hchi'
  refine ⟨a, L, hinj, haA, hLB, hdisjL, ?_, hadj⟩
  intro i
  exact lt_of_not_ge fun hle ↦ hchiL i (chromaticNumber_le_iff_colorable.mp hle)

end PinkVerts

end Papers.arxiv_2202_05557
