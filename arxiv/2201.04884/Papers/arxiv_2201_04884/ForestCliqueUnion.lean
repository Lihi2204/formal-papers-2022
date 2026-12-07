module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sinan Hu, Yuejian Peng, "The Ramsey Number
   for a Forest versus Disjoint Union of Complete Graphs", arXiv:2201.04884,
   https://arxiv.org/abs/2201.04884. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_04884.GouldJacobsonBounds
public import Papers.arxiv_2201_04884.TreeUnequalCliques

import PaperLib.Combinatorics.GirthRamseyTheory.ForestRamsey
import PaperLib.Combinatorics.Ramsey.StahlMatching

/-!
# Disjoint-Union Ramsey Upper Bounds and Forest Goodness

This module formalizes the uniform and general disjoint-union upper bounds and componentwise
Ramsey goodness transport (Remark 4.2 `\label{5.1}` and Theorem 4.3 `\label{mathcal{F}}`),
together with the repaired forest theorem and exact Ramsey formula (Corollary 4.4), the
counterexample for unconditioned forests (`2 K_2` vs `K_m ⊕_g K_l`), and an unconditional
multi-component forest witness (`P_3 ⊕_g K_{1,3}` vs `K_4 ⊕_g K_2`) from Section 4 of Sinan Hu
and Yuejian Peng, *The Ramsey Number for a Forest versus Disjoint Union of Complete Graphs*
(`arXiv:2201.04884v1`).

## Main declarations

- **Remark 4.2 (`\label{5.1}`)**: `sigmaGraph_uniform_edgeRamseyNumber₂_le`,
  `isDisconnectedRamseyGood_sigmaGraph_uniform`,
  `isDisconnectedRamseyGood_sigmaGraph_uniform_of_hasNoIsolatedVertices`.
- **Theorem 4.3 (`\label{mathcal{F}}`)**: `sigmaRamseyUpperBound`,
  `sigmaGraph_edgeRamseyNumber₂_le`, `componentRamseyUpperBound`,
  `edgeRamseyNumber₂_le_componentRamseyUpperBound`,
  `componentRamseyUpperBound_eq_sup_componentOrderSet`,
  `edgeRamseyNumber₂_le_sup_componentOrderSet`, `gouldJacobson_upper`,
  `isDisconnectedRamseyGood_of_forall_component_isRamseyGood`,
  `isDisconnectedRamseyGood_of_forall_component_isRamseyGood_of_hasNoIsolatedVertices`,
  `isDisconnectedRamseyGood_sigmaGraph_of_forall_isRamseyGood`,
  `isDisconnectedRamseyGood_sigmaGraph_of_forall_isRamseyGood_of_hasNoIsolatedVertices`.
- **Corollary 4.4 (repaired forest goodness and exact Ramsey number)**:
  `isDisconnectedRamseyGood_sum_top_of_isAcyclic`, `edgeRamseyNumber₂_sum_top_of_isAcyclic`,
  `isRamseyGood_sum_top_of_lt_of_card_eq_one`,
  `isDisconnectedRamseyGood_sum_top_of_lt_of_isAcyclic`.
- **Unconditioned Corollary 4.4 refutation and joint non-vacuity witness**:
  `gouldJacobsonBoundInt_lt_edgeRamseyNumber₂_cliqueUnion_two_sum_top`,
  `not_isDisconnectedRamseyGood_cliqueUnion_two_sum_top_of_three_le`,
  `isDisconnectedRamseyGood_pathGraph_three_sum_clawGraph_three_sum_top_four_two`,
  `edgeRamseyNumber₂_pathGraph_three_sum_clawGraph_three_sum_top_four_two`.

## Source correspondence

Corresponds to `HSNPYJ.tex` (`arXiv:2201.04884v1`):
- Remark 4.2 (`\label{5.1}`, lines 550–555).
- Theorem 4.3 (`\label{mathcal{F}}`, lines 558–594) and the upper bound of Theorem 4.1
  (`\label{GJ}`).
- Corollary 4.4 (lines 599–603): repaired under component-order conditions (`3 ≤ Nat.card c` for
  `m ≥ l ≥ 2`, and `Nat.card c ≠ 2` for `m > l ≥ 2`) and refuted without them (`2 K_2` vs
  `K_m ⊕_g K_l` for `m ≥ 3`, `2 ≤ l ≤ m`).

## Formalization notes

Documents the repairable omission of minimum component-order hypotheses in Corollary 4.4
(lines 599–603 of `HSNPYJ.tex`), together with its counterexample and sharp repairs (see
`Papers/arxiv-2201.04884/README.md` under `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2201_04884

open SimpleGraph

/-! ### 1. Uniform and General Disjoint-Union Upper Bounds & Component Transport -/

section DisjointUnionUpperBounds

private lemma not_isContained_compl_induce {U W : Type*} {Γ : SimpleGraph U}
    {H : SimpleGraph W} (R : Set U) (h : ¬ H ⊑ Γᶜ) : ¬ H ⊑ (Γ.induce R)ᶜ := by
  rintro ⟨f⟩; apply h
  refine ⟨⟨⟨fun w ↦ (f w).1, fun {u v} huv ↦ ?_⟩, Subtype.val_injective.comp f.injective⟩⟩
  have hadj := f.toHom.map_adj huv; rw [compl_adj] at hadj; rw [compl_adj]
  exact ⟨Subtype.val_injective.ne hadj.1, hadj.2⟩

private lemma sigmaGraph_fin_uniform_edgeRamseyNumber₂_le {W : Type*} [Finite W]
    (H : SimpleGraph W) :
    ∀ (k : ℕ) {V : Fin (k + 1) → Type*} [∀ i, Finite (V i)] (F : ∀ i, SimpleGraph (V i))
      {n : ℕ} (_ : ∀ i, Nat.card (V i) = n), edgeRamseyNumber₂ (sigmaGraph F) H ≤
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ edgeRamseyNumber₂ (F i) H) + n * k
  | 0, V, _, F, n, _ => by
    have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    rw [mul_zero, add_zero, edgeRamseyNumber₂_eq_of_iso (sigmaGraphUniqueIso F) Iso.refl]
    exact Finset.le_sup' (fun i ↦ edgeRamseyNumber₂ (F i) H) (Finset.mem_univ _)
  | k + 1, V, _, F, n, hn => by
    set M := (Finset.univ : Finset (Fin (k + 2))).sup' Finset.univ_nonempty
      fun i ↦ edgeRamseyNumber₂ (F i) H
    rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
    intro Γ; rw [or_iff_not_imp_right]; intro hH
    have hM0 : edgeRamseyNumber₂ (F 0) H ≤ Nat.card (Fin (M + n * (k + 1))) := by
      rw [Nat.card_fin]
      exact (Finset.le_sup' (fun i ↦ edgeRamseyNumber₂ (F i) H) (Finset.mem_univ 0)).trans
        (Nat.le_add_right _ _)
    rcases isContained_or_compl_of_edgeRamseyNumber₂_le (G := Γ) hM0 with h₀ | hbad
    · obtain ⟨f₀⟩ := h₀; let f₀fn : V 0 → Fin (M + n * (k + 1)) := f₀
      let R : Set (Fin (M + n * (k + 1))) := (Set.range f₀fn)ᶜ
      let F' : ∀ j : Fin (k + 1), SimpleGraph (V j.succ) := fun j ↦ F j.succ
      have ih := sigmaGraph_fin_uniform_edgeRamseyNumber₂_le H k F' (fun j ↦ hn j.succ)
      have hM' : (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (k + 1) ↦
          edgeRamseyNumber₂ (F' j) H) ≤ M := Finset.sup'_le _ _ fun j _ ↦
        Finset.le_sup' (fun i ↦ edgeRamseyNumber₂ (F i) H) (Finset.mem_univ j.succ)
      have hRcard : Nat.card R = M + n * k := by
        classical
        rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, Fintype.card_fin,
          ← Nat.card_eq_fintype_card, Nat.card_range_of_injective (f := f₀fn) f₀.injective, hn 0,
          mul_add, mul_one]; omega
      rcases isContained_or_compl_of_edgeRamseyNumber₂_le (G := Γ.induce R)
          (hRcard ▸ ih.trans (Nat.add_le_add_right hM' _)) with hg | hbad'
      · obtain ⟨g⟩ := hg
        let φ : (Σ i : Fin (k + 2), V i) → Fin (M + n * (k + 1))
          | ⟨i, v⟩ => Fin.cases (motive := fun i ↦ V i → Fin (M + n * (k + 1)))
              f₀ (fun j w ↦ (g ⟨j, w⟩).1) i v
        have hφ_inj : Function.Injective φ := by
          rintro ⟨i₁, v₁⟩ ⟨i₂, v₂⟩ heq
          induction i₁ using Fin.cases <;> induction i₂ using Fin.cases
          · exact congrArg (Sigma.mk 0) (f₀.injective heq)
          · exact False.elim ((g ⟨_, v₂⟩).2 ⟨v₁, heq⟩)
          · exact False.elim ((g ⟨_, v₁⟩).2 ⟨v₂, heq.symm⟩)
          · rename_i j₁ j₂; have h := g.injective (Subtype.ext heq)
            have hj : j₁ = j₂ := congrArg Sigma.fst h; subst hj; cases h; rfl
        refine ⟨⟨⟨φ, fun {x y} hxy ↦ ?_⟩, hφ_inj⟩⟩
        rcases x with ⟨i₁, v₁⟩; rcases y with ⟨i₂, v₂⟩
        obtain ⟨rfl, hadj⟩ := (sigmaGraph_adj_mk F v₁ v₂).mp hxy
        induction i₁ using Fin.cases with
        | zero => exact f₀.toHom.map_adj hadj
        | succ j =>
          simp only [φ, Fin.cases_succ]
          exact show (Γ.induce R).Adj (g ⟨j, v₁⟩) (g ⟨j, v₂⟩) from
            g.toHom.map_adj ((sigmaGraph_adj_mk_mk F' v₁ v₂).mpr hadj)
      · exact False.elim (not_isContained_compl_induce R hH hbad')
    · exact False.elim (hH hbad)

/-- **Uniform disjoint-union upper bound (Remark 4.2 `\label{5.1}`).** -/
theorem sigmaGraph_uniform_edgeRamseyNumber₂_le {Q W : Type*} [Fintype Q] [Nonempty Q]
    [Finite W] {V : Q → Type*} [∀ q, Finite (V q)] (F : ∀ q, SimpleGraph (V q))
    (H : SimpleGraph W) {n : ℕ} (hn : ∀ q, Nat.card (V q) = n) :
    edgeRamseyNumber₂ (sigmaGraph F) H ≤
      (Finset.univ.sup' Finset.univ_nonempty fun q ↦ edgeRamseyNumber₂ (F q) H) +
        n * (Fintype.card Q - 1) := by
  have hQpos : 1 ≤ Fintype.card Q := Fintype.card_pos
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card Q = k + 1 := ⟨Fintype.card Q - 1, by omega⟩
  let e : Q ≃ Fin (k + 1) := (Fintype.equivFin Q).trans (finCongr hk)
  let F' : ∀ i : Fin (k + 1), SimpleGraph (V (e.symm i)) := fun i ↦ F (e.symm i)
  rw [edgeRamseyNumber₂_eq_of_iso (sigmaGraphCongrIso e.symm fun _ ↦ Iso.refl).symm Iso.refl]
  have hbound := sigmaGraph_fin_uniform_edgeRamseyNumber₂_le H k F' (fun i ↦ hn (e.symm i))
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (k + 1) ↦
      edgeRamseyNumber₂ (F' i) H) =
      Finset.univ.sup' Finset.univ_nonempty fun q : Q ↦ edgeRamseyNumber₂ (F q) H :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦
        Finset.le_sup' (fun q : Q ↦ edgeRamseyNumber₂ (F q) H) (Finset.mem_univ (e.symm i)))
      (Finset.sup'_le _ _ fun q _ ↦ by
        have hle := Finset.le_sup' (fun i ↦ edgeRamseyNumber₂ (F' i) H) (Finset.mem_univ (e q))
        have heq : edgeRamseyNumber₂ (F' (e q)) H = edgeRamseyNumber₂ (F q) H := by
          dsimp [F']; rw [e.symm_apply_apply]
        exact heq ▸ hle)
  exact hbound.trans_eq (by rw [hsup, show k = Fintype.card Q - 1 by omega])

/-- General disjoint-union Ramsey upper bound over order slices. -/
noncomputable def sigmaRamseyUpperBound {Q W : Type*} [Fintype Q] {V : Q → Type*}
    (F : ∀ q, SimpleGraph (V q)) (H : SimpleGraph W) : ℕ :=
  Finset.sup (Finset.univ.image fun q ↦ Nat.card (V q)) fun j ↦
    (Finset.sup (Finset.univ.filter fun q ↦ Nat.card (V q) = j) fun q ↦ edgeRamseyNumber₂ (F q) H) +
      (∑ q : Q, if j ≤ Nat.card (V q) then Nat.card (V q) else 0) - j

/-- Definitional unfolding of `sigmaRamseyUpperBound`. -/
lemma sigmaRamseyUpperBound_def {Q W : Type*} [Fintype Q] {V : Q → Type*}
    (F : ∀ q, SimpleGraph (V q)) (H : SimpleGraph W) : sigmaRamseyUpperBound F H =
      Finset.sup (Finset.univ.image fun q ↦ Nat.card (V q)) fun j ↦
        (Finset.sup (Finset.univ.filter fun q ↦ Nat.card (V q) = j)
            fun q ↦ edgeRamseyNumber₂ (F q) H) +
          (∑ q : Q, if j ≤ Nat.card (V q) then Nat.card (V q) else 0) - j := by rfl

private lemma sigmaGraph_sub_isContained {Q : Type*} {V : Q → Type*}
    (F : ∀ q, SimpleGraph (V q)) {P₁ P₂ : Q → Prop} (hP : ∀ q, P₁ q → P₂ q) :
    (sigmaGraph fun q : {q // P₁ q} ↦ F q.1) ⊑ (sigmaGraph fun q : {q // P₂ q} ↦ F q.1) := by
  let f : (Σ q : {q // P₁ q}, V q.1) → (Σ q : {q // P₂ q}, V q.1) :=
    fun ⟨⟨q, h⟩, v⟩ ↦ ⟨⟨q, hP q h⟩, v⟩
  have hf : Function.Injective f := fun ⟨⟨q₁, _⟩, v₁⟩ ⟨⟨q₂, _⟩, v₂⟩ h ↦ by
    simp only [f, Sigma.mk.inj_iff, Subtype.mk.injEq] at h; rcases h with ⟨rfl, hv⟩; cases hv; rfl
  refine ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, hf⟩⟩
  rcases x with ⟨⟨q₁, h₁⟩, v₁⟩; rcases y with ⟨⟨q₂, h₂⟩, v₂⟩
  obtain ⟨hqeq, hadj⟩ := (sigmaGraph_adj_mk (fun q : {q // P₁ q} ↦ F q.1) v₁ v₂).mp hxy
  have hq : q₁ = q₂ := congrArg Subtype.val hqeq; subst hq; dsimp only at hadj
  exact (sigmaGraph_adj_mk_mk (fun q : {q // P₂ q} ↦ F q.1) (i := ⟨q₁, hP q₁ h₁⟩) v₁ v₂).mpr hadj

/-- **General disjoint-union upper bound (Theorem 4.3 `\label{mathcal{F}}`).** -/
theorem sigmaGraph_edgeRamseyNumber₂_le {Q W : Type*} [Fintype Q]
    {V : Q → Type*} [∀ q, Finite (V q)] [Finite W]
    (F : ∀ q, SimpleGraph (V q)) (H : SimpleGraph W) :
    edgeRamseyNumber₂ (sigmaGraph F) H ≤ sigmaRamseyUpperBound F H := by
  classical
  set N := sigmaRamseyUpperBound F H
  rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
  intro Γ; rw [or_iff_not_imp_right]; intro hH
  set nMax := Finset.sup (Finset.univ : Finset Q) fun q ↦ Nat.card (V q)
  have hdesc : ∀ m k : ℕ, nMax + 1 ≤ k + m →
      (sigmaGraph fun q : {q : Q // k ≤ Nat.card (V q)} ↦ F q.1) ⊑ Γ := by
    intro m; induction m with
    | zero =>
      intro k hk
      have hemp : IsEmpty {q : Q // k ≤ Nat.card (V q)} := ⟨fun ⟨q, hq⟩ ↦ by
        have := Finset.le_sup (f := fun q : Q ↦ Nat.card (V q)) (Finset.mem_univ q); omega⟩
      exact ⟨⟨⟨fun ⟨q, _⟩ ↦ (hemp.false q).elim,
        fun {x} _ ↦ (hemp.false x.1).elim⟩, fun ⟨q, _⟩ ↦ (hemp.false q).elim⟩⟩
    | succ m ih =>
      intro k hk; obtain ⟨emb_hi⟩ := ih (k + 1) (by omega)
      by_cases hQk : Nonempty {q : Q // Nat.card (V q) = k}
      · let emb_hi_fn : (Σ q : {q : Q // k + 1 ≤ Nat.card (V q)}, V q.1) → Fin N := emb_hi
        let R : Set (Fin N) := (Set.range emb_hi_fn)ᶜ; let Qk := {q : Q // Nat.card (V q) = k}
        have hQk_pos : 1 ≤ Fintype.card Qk := Fintype.card_pos
        have hslice : k ∈ Finset.univ.image (fun q : Q ↦ Nat.card (V q)) := by
          obtain ⟨q₀, hq₀⟩ := hQk; exact Finset.mem_image.mpr ⟨q₀, Finset.mem_univ _, hq₀⟩
        have hN_ge : (Finset.sup (Finset.univ.filter fun q ↦ Nat.card (V q) = k)
              fun q ↦ edgeRamseyNumber₂ (F q) H) +
            (∑ q : Q, if k ≤ Nat.card (V q) then Nat.card (V q) else 0) - k ≤ N :=
          Finset.le_sup (f := fun j ↦
            (Finset.sup (Finset.univ.filter fun q ↦ Nat.card (V q) = j)
              fun q ↦ edgeRamseyNumber₂ (F q) H) +
              (∑ q : Q, if j ≤ Nat.card (V q) then Nat.card (V q) else 0) - j) hslice
        have hsum_split : (∑ q : Q, if k ≤ Nat.card (V q) then Nat.card (V q) else 0) =
            k * Fintype.card Qk +
              ∑ q : Q, if k + 1 ≤ Nat.card (V q) then Nat.card (V q) else 0 := by
          have h1 (q : Q) : (if k ≤ Nat.card (V q) then Nat.card (V q) else 0) =
              (if Nat.card (V q) = k then k else 0) +
                (if k + 1 ≤ Nat.card (V q) then Nat.card (V q) else 0) := by split_ifs <;> omega
          simp_rw [h1, Finset.sum_add_distrib]; congr 1
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm, ← Fintype.card_subtype]
        have hcard_hi : Nat.card (Set.range emb_hi_fn) =
            ∑ q : Q, if k + 1 ≤ Nat.card (V q) then Nat.card (V q) else 0 := by
          rw [Nat.card_range_of_injective (f := emb_hi_fn) emb_hi.injective, Nat.card_sigma,
            ← Finset.sum_subtype (Finset.univ.filter fun q : Q ↦ k + 1 ≤ Nat.card (V q))
              (p := fun q ↦ k + 1 ≤ Nat.card (V q)) (fun _ ↦ by simp) (fun q ↦ Nat.card (V q)),
            Finset.sum_filter]
        have hRcard : Nat.card R = N - Nat.card (Set.range emb_hi_fn) := by
          rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, Fintype.card_fin,
            ← Nat.card_eq_fintype_card]
        let M_k := Finset.univ.sup' Finset.univ_nonempty fun q : Qk ↦ edgeRamseyNumber₂ (F q.1) H
        have hMk_eq : M_k = Finset.sup (Finset.univ.filter fun q ↦ Nat.card (V q) = k)
            fun q ↦ edgeRamseyNumber₂ (F q) H := le_antisymm
          (Finset.sup'_le _ _ fun q _ ↦ Finset.le_sup (f := fun q : Q ↦ edgeRamseyNumber₂ (F q) H)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ q.1, q.2⟩))
          (Finset.sup_le fun q hq ↦ Finset.le_sup' (fun q' : Qk ↦ edgeRamseyNumber₂ (F q'.1) H)
            (Finset.mem_univ ⟨q, (Finset.mem_filter.mp hq).2⟩))
        have hR_ge : M_k + k * (Fintype.card Qk - 1) ≤ Nat.card R := by
          have : k * (Fintype.card Qk - 1) + k = k * Fintype.card Qk := by
            rw [← mul_add_one, Nat.sub_add_cancel hQk_pos]
          rw [hRcard, hcard_hi, hMk_eq]; omega
        have huni := sigmaGraph_uniform_edgeRamseyNumber₂_le (fun q : Qk ↦ F q.1) H (fun q ↦ q.2)
        rcases isContained_or_compl_of_edgeRamseyNumber₂_le (G := Γ.induce R)
            (huni.trans hR_ge) with hemb | hbad
        · obtain ⟨emb_eq⟩ := hemb
          let ψ : (Σ q : {q : Q // k ≤ Nat.card (V q)}, V q.1) → Fin N
            | ⟨⟨q, hq⟩, v⟩ => if hqk : Nat.card (V q) = k then (emb_eq ⟨⟨q, hqk⟩, v⟩).1
              else emb_hi ⟨⟨q, by omega⟩, v⟩
          have hψ_inj : Function.Injective ψ := by
            rintro ⟨⟨q₁, hq₁⟩, v₁⟩ ⟨⟨q₂, hq₂⟩, v₂⟩ heq
            by_cases h1 : Nat.card (V q₁) = k <;> by_cases h2 : Nat.card (V q₂) = k <;>
              simp only [ψ, h1, h2, ↓reduceDIte] at heq
            · cases emb_eq.injective (Subtype.ext heq); rfl
            · exact False.elim ((emb_eq ⟨⟨q₁, h1⟩, v₁⟩).2 ⟨_, heq.symm⟩)
            · exact False.elim ((emb_eq ⟨⟨q₂, h2⟩, v₂⟩).2 ⟨_, heq⟩)
            · cases emb_hi.injective heq; rfl
          refine ⟨⟨⟨ψ, fun {x y} hxy ↦ ?_⟩, hψ_inj⟩⟩
          rcases x with ⟨q₁, v₁⟩; rcases y with ⟨q₂, v₂⟩
          obtain ⟨hqeq, hadj⟩ := (sigmaGraph_adj_mk
            (fun q : {q : Q // k ≤ Nat.card (V q)} ↦ F q.1) v₁ v₂).mp hxy
          subst hqeq; dsimp only at hadj
          by_cases h1 : Nat.card (V q₁.1) = k <;> simp only [ψ, h1, ↓reduceDIte]
          · exact show (Γ.induce R).Adj _ _ from emb_eq.toHom.map_adj
              ((sigmaGraph_adj_mk_mk (fun q : Qk ↦ F q.1) (i := ⟨q₁.1, h1⟩) v₁ v₂).mpr hadj)
          · exact emb_hi.toHom.map_adj
              ((sigmaGraph_adj_mk_mk (fun q : {q : Q // k + 1 ≤ Nat.card (V q)} ↦ F q.1)
                (i := ⟨q₁.1, by omega⟩) v₁ v₂).mpr hadj)
        · exact False.elim (not_isContained_compl_induce R hH hbad)
      · exact (sigmaGraph_sub_isContained F fun q hq ↦
          lt_of_le_of_ne hq fun h ↦ hQk ⟨q, h.symm⟩).trans ⟨emb_hi⟩
  obtain ⟨emb₀⟩ := hdesc (nMax + 1) 0 (by omega)
  let g₀ : (Σ q : Q, V q) → Σ q : {q : Q // 0 ≤ Nat.card (V q)}, V q.1 :=
    fun ⟨q, v⟩ ↦ ⟨⟨q, Nat.zero_le _⟩, v⟩
  have hg₀ : Function.Injective g₀ := fun ⟨q₁, v₁⟩ ⟨q₂, v₂⟩ h ↦ by
    simp only [g₀, Sigma.mk.inj_iff, Subtype.mk.injEq] at h; rcases h with ⟨rfl, hv⟩; cases hv; rfl
  exact (show sigmaGraph F ⊑ sigmaGraph fun q : {q : Q // 0 ≤ Nat.card (V q)} ↦ F q.1 from
    ⟨⟨⟨g₀, fun {x y} hxy ↦ by
      rcases x with ⟨q₁, v₁⟩; rcases y with ⟨q₂, v₂⟩
      obtain ⟨rfl, hadj⟩ := (sigmaGraph_adj_mk F v₁ v₂).mp hxy
      exact (sigmaGraph_adj_mk_mk (fun q : {q : Q // 0 ≤ Nat.card (V q)} ↦ F q.1)
        (i := ⟨q₁, Nat.zero_le _⟩) v₁ v₂).mpr hadj⟩, hg₀⟩⟩).trans ⟨emb₀⟩

/-- Component-decomposition Ramsey upper bound specialized to `F`. -/
noncomputable def componentRamseyUpperBound {V W : Type*} (F : SimpleGraph V)
    [Fintype F.ConnectedComponent] (H : SimpleGraph W) : ℕ :=
  sigmaRamseyUpperBound (fun c : F.ConnectedComponent ↦ c.toSimpleGraph) H

/-- Definitional unfolding of `componentRamseyUpperBound`. -/
lemma componentRamseyUpperBound_def {V W : Type*} (F : SimpleGraph V)
    [Fintype F.ConnectedComponent] (H : SimpleGraph W) : componentRamseyUpperBound F H =
      sigmaRamseyUpperBound (fun c : F.ConnectedComponent ↦ c.toSimpleGraph) H := by rfl

/-- **Connected-component Ramsey upper bound.** -/
theorem edgeRamseyNumber₂_le_componentRamseyUpperBound {V W : Type*} [Finite V]
    [Finite W] (F : SimpleGraph V) [Fintype F.ConnectedComponent]
    (H : SimpleGraph W) : edgeRamseyNumber₂ F H ≤ componentRamseyUpperBound F H := by
  rw [edgeRamseyNumber₂_eq_of_iso F.connectedComponentSigmaIso Iso.refl]
  exact sigmaGraph_edgeRamseyNumber₂_le (fun c : F.ConnectedComponent ↦ c.toSimpleGraph) H

/-- Rewriting `componentRamseyUpperBound F H` in terms of `componentOrderSet F` and
`tailVertexCount F`. -/
theorem componentRamseyUpperBound_eq_sup_componentOrderSet {V W : Type*} [Finite V]
    (F : SimpleGraph V) [Fintype F.ConnectedComponent] (H : SimpleGraph W) :
    componentRamseyUpperBound F H =
      (componentOrderSet F).sup fun j ↦
        ((Finset.univ.filter fun c : F.ConnectedComponent ↦ componentOrder F c = j).sup
          fun c ↦ edgeRamseyNumber₂ c.toSimpleGraph H) + tailVertexCount F j - j := by
  rw [componentRamseyUpperBound_def, sigmaRamseyUpperBound_def]
  have himg : (Finset.univ.image fun c : F.ConnectedComponent ↦ Nat.card c) =
      componentOrderSet F := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_componentOrderSet_iff,
      componentOrder_def]
  rw [himg]
  refine Finset.sup_congr rfl fun j _ ↦ ?_
  simp_rw [componentOrder_def]
  rw [tailVertexCount_eq_sum_connectedComponents]
  simp_rw [componentOrder_def]

/-- **Theorem 4.3 (`\label{mathcal{F}}`) explicit component-order upper bound.** -/
theorem edgeRamseyNumber₂_le_sup_componentOrderSet {V W : Type*} [Finite V]
    [Finite W] (F : SimpleGraph V) [Fintype F.ConnectedComponent]
    (H : SimpleGraph W) :
    edgeRamseyNumber₂ F H ≤
      (componentOrderSet F).sup fun j ↦
        ((Finset.univ.filter fun c : F.ConnectedComponent ↦ componentOrder F c = j).sup
          fun c ↦ edgeRamseyNumber₂ c.toSimpleGraph H) + tailVertexCount F j - j :=
  (edgeRamseyNumber₂_le_componentRamseyUpperBound F H).trans_eq
    (componentRamseyUpperBound_eq_sup_componentOrderSet F H)

/-- **Gould–Jacobson upper bound.** For any finite nonempty graphs `F` and `H`,
`R(F, H) ≤ p(F, H) + max_{c} componentExcessInt F H c`. -/
theorem gouldJacobson_upper {V W : Type*} [Finite V] [Finite W]
    (F : SimpleGraph V) [Fintype F.ConnectedComponent] [Nonempty F.ConnectedComponent]
    (H : SimpleGraph W) :
    (edgeRamseyNumber₂ F H : ℤ) ≤ gouldJacobsonBoundInt F H +
      Finset.univ.sup' Finset.univ_nonempty fun c : F.ConnectedComponent ↦
        componentExcessInt F H c := by
  set M := Finset.univ.sup' Finset.univ_nonempty fun c : F.ConnectedComponent ↦
    componentExcessInt F H c
  have hid (c : F.ConnectedComponent) : (edgeRamseyNumber₂ c.toSimpleGraph H : ℤ) +
      (tailVertexCount F (componentOrder F c) : ℤ) - (componentOrder F c : ℤ) =
      (gouldJacobsonObjInt F H (componentOrder F c) + (H.chromaticSurplus : ℤ) - 1) +
        componentExcessInt F H c := by rw [gouldJacobsonObjInt_def, componentExcessInt_def]; ring
  have htail (j : ℕ) : (∑ c : F.ConnectedComponent,
      if j ≤ Nat.card c then Nat.card c else 0) = tailVertexCount F j := by
    rw [tailVertexCount_eq_sum_connectedComponents]; simp_rw [componentOrder_def]
  refine (Int.ofNat_le.mpr (edgeRamseyNumber₂_le_componentRamseyUpperBound F H)).trans ?_
  rw [componentRamseyUpperBound_def, sigmaRamseyUpperBound_def]
  have hbound : Finset.sup (Finset.univ.image fun c : F.ConnectedComponent ↦ Nat.card c)
      (fun j ↦ (Finset.sup (Finset.univ.filter fun c : F.ConnectedComponent ↦ Nat.card c = j)
          fun c ↦ edgeRamseyNumber₂ c.toSimpleGraph H) +
        (∑ c : F.ConnectedComponent, if j ≤ Nat.card c then Nat.card c else 0) - j) ≤
      (gouldJacobsonBoundInt F H + M).toNat := by
    refine Finset.sup_le fun j hj ↦ ?_
    obtain ⟨c₀, -, hc₀⟩ := Finset.mem_image.mp hj
    have hj' : j ∈ componentOrderSet F :=
      mem_componentOrderSet_iff.mpr ⟨c₀, (componentOrder_def F c₀).trans hc₀⟩
    have hjtail := le_tailVertexCount_of_mem hj'; rw [htail j]
    let Fc := Finset.univ.filter fun c : F.ConnectedComponent ↦ Nat.card c = j
    have hFc : Fc.Nonempty := ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀⟩⟩
    obtain ⟨c, hc, hceq⟩ := Finset.exists_mem_eq_sup' hFc
      (fun c : F.ConnectedComponent ↦ edgeRamseyNumber₂ c.toSimpleGraph H)
    rw [← Finset.sup'_eq_sup hFc, hceq]
    have hcj : componentOrder F c = j := (componentOrder_def F c).trans (Finset.mem_filter.mp hc).2
    zify; rw [Int.ofNat_sub (le_trans hjtail (Nat.le_add_left _ _))]; push_cast
    have hgj := gouldJacobsonObjInt_add_le_gouldJacobsonBoundInt (H := H) hj'
    have hex := Finset.le_sup' (componentExcessInt F H) (Finset.mem_univ c)
    have hidc := hid c; rw [hcj] at hidc
    exact (by linarith : (edgeRamseyNumber₂ c.toSimpleGraph H : ℤ) +
      (tailVertexCount F j : ℤ) - (j : ℤ) ≤ gouldJacobsonBoundInt F H + M).trans
        (Int.self_le_toNat _)
  refine (Int.ofNat_le.mpr hbound).trans ?_
  rw [Int.ofNat_toNat]; refine max_le le_rfl ?_
  obtain ⟨c, -, _⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset F.ConnectedComponent).Nonempty)
    (componentExcessInt F H)
  have h1 := gouldJacobsonObjInt_add_le_gouldJacobsonBoundInt (H := H)
    (componentOrder_mem_componentOrderSet F c)
  have hctail := le_tailVertexCount_of_mem (componentOrder_mem_componentOrderSet F c)
  have hnonneg : (0 : ℤ) ≤ (edgeRamseyNumber₂ c.toSimpleGraph H : ℤ) +
      (tailVertexCount F (componentOrder F c) : ℤ) - (componentOrder F c : ℤ) := by omega
  linarith [hid c]

/-- **Componentwise Ramsey goodness yields disconnected Ramsey goodness.** -/
theorem isDisconnectedRamseyGood_of_forall_component_isRamseyGood {V W : Type*}
    [Finite V] [Nonempty V] [Finite W] [Nonempty W] {F : SimpleGraph V} {H : SimpleGraph W}
    (hk2 : 2 ≤ H.chromaticNumber.toNat)
    (hgood : ∀ c : F.ConnectedComponent, c.toSimpleGraph.IsRamseyGood H) :
    IsDisconnectedRamseyGood F H := by
  classical
  have : Fintype F.ConnectedComponent := Fintype.ofFinite _
  have : Nonempty F.ConnectedComponent := ⟨F.connectedComponentMk (Classical.arbitrary V)⟩
  obtain ⟨c₀, hc₀⟩ := mem_componentOrderSet_iff.mp (gouldJacobsonMaxOrder_mem F H)
  have hsle : H.chromaticSurplus ≤ gouldJacobsonMaxOrder F H := by
    rw [← hc₀, componentOrder_def]; exact (hgood c₀).chromaticSurplus_le
  have hex (c : F.ConnectedComponent) : componentExcessInt F H c = 0 := by
    have h1 := one_le_componentOrder F c
    have hsub : ((componentOrder F c - 1 : ℕ) : ℤ) = (componentOrder F c : ℤ) - 1 ∧
        ((H.chromaticNumber.toNat - 1 : ℕ) : ℤ) = (H.chromaticNumber.toNat : ℤ) - 1 := by omega
    have heqZ := congrArg (Nat.cast (R := ℤ)) (hgood c).edgeRamseyNumber₂_eq
    push_cast at heqZ; rw [← componentOrder_def, hsub.1, hsub.2] at heqZ
    rw [componentExcessInt_def]; linarith
  have hsup0 : (Finset.univ.sup' Finset.univ_nonempty fun c : F.ConnectedComponent ↦
      componentExcessInt F H c) = 0 := by
    obtain ⟨c, -, hceq⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset F.ConnectedComponent).Nonempty)
      (componentExcessInt F H)
    rw [hceq, hex c]
  have hupper := gouldJacobson_upper F H; rw [hsup0, add_zero] at hupper
  exact isDisconnectedRamseyGood_iff.mpr ⟨inferInstance, inferInstance, hsle,
    le_antisymm hupper (gouldJacobsonBoundInt_le_edgeRamseyNumber₂ hk2 hsle)⟩

/-- Variant of `isDisconnectedRamseyGood_of_forall_component_isRamseyGood` assuming
`H.HasNoIsolatedVertices`. -/
theorem isDisconnectedRamseyGood_of_forall_component_isRamseyGood_of_hasNoIsolatedVertices
    {V W : Type*} [Finite V] [Nonempty V] [Finite W] [Nonempty W] {F : SimpleGraph V}
    {H : SimpleGraph W} (hH : H.HasNoIsolatedVertices)
    (hgood : ∀ c : F.ConnectedComponent, c.toSimpleGraph.IsRamseyGood H) :
    IsDisconnectedRamseyGood F H :=
  isDisconnectedRamseyGood_of_forall_component_isRamseyGood hH.two_le_chromaticNumber_toNat hgood

/-- **General goodness propagation across disjoint unions.** -/
theorem isDisconnectedRamseyGood_sigmaGraph_of_forall_isRamseyGood {Q W : Type*} [Finite Q]
    [Nonempty Q] [Finite W] [Nonempty W] {V : Q → Type*} [∀ q, Finite (V q)]
    (F : ∀ q, SimpleGraph (V q)) (H : SimpleGraph W) (hk2 : 2 ≤ H.chromaticNumber.toNat)
    (hgood : ∀ q, (F q).IsRamseyGood H) : IsDisconnectedRamseyGood (sigmaGraph F) H := by
  have hconn := fun q ↦ (hgood q).connected
  have : Nonempty (Σ q, V q) := ⟨⟨Classical.arbitrary Q, (hconn _).nonempty.some⟩⟩
  refine isDisconnectedRamseyGood_of_forall_component_isRamseyGood hk2 fun c ↦ ?_
  induction c using ConnectedComponent.ind with | h x =>
  rcases x with ⟨q, u⟩
  have hwalk : ∀ {a b : Σ r, V r}, (sigmaGraph F).Walk a b → a.1 = b.1 := fun p ↦ by
    induction p with | nil => rfl | cons h _ ih => exact ((sigmaGraph_adj_mk F _ _).mp h).1.trans ih
  have hmem : ∀ y : Σ r, V r, y ∈ (sigmaGraph F).connectedComponentMk ⟨q, u⟩ ↔ y.1 = q := by
    intro y; change (sigmaGraph F).connectedComponentMk y = _ ↔ _
    rw [ConnectedComponent.eq]; refine ⟨fun ⟨p⟩ ↦ hwalk p, fun hy ↦ ?_⟩
    rcases y with ⟨r, v⟩; dsimp at hy; subst hy; obtain ⟨p⟩ := (hconn r).preconnected v u
    exact ⟨p.map ⟨Sigma.mk r, fun h ↦ (sigmaGraph_adj_mk_mk F _ _).mpr h⟩⟩
  let iso : ((sigmaGraph F).connectedComponentMk ⟨q, u⟩).toSimpleGraph ≃g F q :=
    { toFun := fun ⟨⟨r, v⟩, hr⟩ ↦ cast (congrArg V ((hmem ⟨r, v⟩).mp hr)) v
      invFun := fun v ↦ ⟨⟨q, v⟩, (hmem ⟨q, v⟩).mpr rfl⟩
      left_inv := fun ⟨⟨r, v⟩, hr⟩ ↦ by have h : r = q := (hmem ⟨r, v⟩).mp hr; subst h; rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro ⟨⟨r₁, a⟩, h₁⟩ ⟨⟨r₂, b⟩, h₂⟩
        have e₁ : r₁ = q := (hmem ⟨r₁, a⟩).mp h₁; have e₂ : r₂ = q := (hmem ⟨r₂, b⟩).mp h₂
        subst e₁; subst e₂; exact (sigmaGraph_adj_mk_mk F a b).symm }
  exact (Iso.isRamseyGood_iff iso Iso.refl).mpr (hgood q)

/-- Variant of `isDisconnectedRamseyGood_sigmaGraph_of_forall_isRamseyGood` assuming
`H.HasNoIsolatedVertices`. -/
theorem isDisconnectedRamseyGood_sigmaGraph_of_forall_isRamseyGood_of_hasNoIsolatedVertices
    {Q W : Type*} [Finite Q] [Nonempty Q] [Finite W] [Nonempty W] {V : Q → Type*}
    [∀ q, Finite (V q)] (F : ∀ q, SimpleGraph (V q)) (H : SimpleGraph W)
    (hH : H.HasNoIsolatedVertices) (hgood : ∀ q, (F q).IsRamseyGood H) :
    IsDisconnectedRamseyGood (sigmaGraph F) H :=
  isDisconnectedRamseyGood_sigmaGraph_of_forall_isRamseyGood F H
    hH.two_le_chromaticNumber_toNat hgood

/-- **Uniform goodness propagation (Remark 4.2 `\label{5.1}`).** If every summand `F q` has
constant order `n` and is `H`-good, and `2 ≤ H.chromaticNumber.toNat`, then `sigmaGraph F` is
disconnected `H`-good with exact Ramsey number
`(n - 1) * (H.chromaticNumber.toNat - 1) + H.chromaticSurplus + n * (Nat.card Q - 1)`. -/
theorem isDisconnectedRamseyGood_sigmaGraph_uniform {Q W : Type*} [Finite Q] [Nonempty Q]
    [Finite W] [Nonempty W] {V : Q → Type*} [∀ q, Finite (V q)] (F : ∀ q, SimpleGraph (V q))
    (H : SimpleGraph W) {n : ℕ} (hn : ∀ q, Nat.card (V q) = n) (hk2 : 2 ≤ H.chromaticNumber.toNat)
    (hgood : ∀ q, (F q).IsRamseyGood H) :
    IsDisconnectedRamseyGood (sigmaGraph F) H ∧
      edgeRamseyNumber₂ (sigmaGraph F) H =
        (n - 1) * (H.chromaticNumber.toNat - 1) + H.chromaticSurplus + n * (Nat.card Q - 1) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have : ∀ q, Fintype (V q) := fun q ↦ Fintype.ofFinite _
  have hdisc := isDisconnectedRamseyGood_sigmaGraph_of_forall_isRamseyGood F H hk2 hgood
  refine ⟨hdisc, ?_⟩
  have q0 : Q := Classical.arbitrary Q
  have hn1 : 1 ≤ n := by rw [← hn q0]; have := (hgood q0).connected.nonempty; exact Nat.card_pos
  have hub := sigmaGraph_uniform_edgeRamseyNumber₂_le F H hn
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset Q).Nonempty)
    (fun q ↦ edgeRamseyNumber₂ (F q) H)
  rw [hq, (hgood q).edgeRamseyNumber₂_eq, hn q, ← Nat.card_eq_fintype_card] at hub
  have hVne : Nonempty (Σ q, V q) := hdisc.nonempty_left
  have hcomp_ord : ∀ c : (sigmaGraph F).ConnectedComponent,
      componentOrder (sigmaGraph F) c = n := by
    intro c; induction c using ConnectedComponent.ind with | h x =>
    rcases x with ⟨r, u⟩
    have hwalk : ∀ {a b : Σ i, V i}, (sigmaGraph F).Walk a b → a.1 = b.1 := fun p ↦ by
      induction p with
      | nil => rfl
      | cons h _ ih => exact ((sigmaGraph_adj_mk F _ _).mp h).1.trans ih
    have hmem : ∀ y : Σ i, V i,
        y ∈ (sigmaGraph F).connectedComponentMk ⟨r, u⟩ ↔ y.1 = r := by
      intro y; change (sigmaGraph F).connectedComponentMk y = _ ↔ _
      rw [ConnectedComponent.eq]; refine ⟨fun ⟨p⟩ ↦ hwalk p, fun hy ↦ ?_⟩
      rcases y with ⟨i, v⟩; dsimp at hy; subst hy
      obtain ⟨p⟩ := (hgood i).connected.preconnected v u
      exact ⟨p.map ⟨Sigma.mk i, fun h ↦ (sigmaGraph_adj_mk_mk F _ _).mpr h⟩⟩
    let e : ((sigmaGraph F).connectedComponentMk ⟨r, u⟩) ≃ V r :=
      { toFun := fun ⟨⟨i, v⟩, hi⟩ ↦ cast (congrArg V ((hmem ⟨i, v⟩).mp hi)) v
        invFun := fun v ↦ ⟨⟨r, v⟩, (hmem ⟨r, v⟩).mpr rfl⟩
        left_inv := fun ⟨⟨i, v⟩, hi⟩ ↦ by have h : i = r := (hmem ⟨i, v⟩).mp hi; subst h; rfl
        right_inv := fun _ ↦ rfl }
    rw [componentOrder_def, Nat.card_congr e, hn r]
  have hn_mem : n ∈ componentOrderSet (sigmaGraph F) :=
    mem_componentOrderSet_iff.mpr ⟨(sigmaGraph F).connectedComponentMk hVne.some, hcomp_ord _⟩
  have htail : tailVertexCount (sigmaGraph F) n = n * Nat.card Q := by
    rw [tailVertexCount_eq_card_subtype,
      Nat.card_congr (Equiv.subtypeUnivEquiv fun x ↦ by rw [hcomp_ord]),
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card, hn, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm, Nat.card_eq_fintype_card]
  have hsle : H.chromaticSurplus ≤ n := hn q0 ▸ (hgood q0).chromaticSurplus_le
  have hlb := le_edgeRamseyNumber₂_gouldJacobsonObjInt (F := sigmaGraph F) (H := H) hn_mem hsle hk2
  rw [gouldJacobsonObjInt_def, htail] at hlb
  have hsub1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Int.ofNat_sub hn1
  have hsubk : ((H.chromaticNumber.toNat - 1 : ℕ) : ℤ) = (H.chromaticNumber.toNat : ℤ) - 1 :=
    Int.ofNat_sub (by omega)
  have hsubQ : ((Nat.card Q - 1 : ℕ) : ℤ) = (Nat.card Q : ℤ) - 1 :=
    Int.ofNat_sub (by rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos)
  have hlb' : (((n - 1) * (H.chromaticNumber.toNat - 1) + H.chromaticSurplus +
      n * (Nat.card Q - 1) : ℕ) : ℤ) ≤ (edgeRamseyNumber₂ (sigmaGraph F) H : ℤ) := by
    push_cast at hlb ⊢; rw [hsub1, hsubk, hsubQ]; linarith
  exact le_antisymm hub (Int.ofNat_le.mp hlb')

/-- Variant of `isDisconnectedRamseyGood_sigmaGraph_uniform` assuming `H.HasNoIsolatedVertices`. -/
theorem isDisconnectedRamseyGood_sigmaGraph_uniform_of_hasNoIsolatedVertices {Q W : Type*}
    [Finite Q] [Nonempty Q] [Finite W] [Nonempty W] {V : Q → Type*} [∀ q, Finite (V q)]
    (F : ∀ q, SimpleGraph (V q)) (H : SimpleGraph W) {n : ℕ} (hn : ∀ q, Nat.card (V q) = n)
    (hH : H.HasNoIsolatedVertices) (hgood : ∀ q, (F q).IsRamseyGood H) :
    IsDisconnectedRamseyGood (sigmaGraph F) H ∧
      edgeRamseyNumber₂ (sigmaGraph F) H =
        (n - 1) * (H.chromaticNumber.toNat - 1) + H.chromaticSurplus + n * (Nat.card Q - 1) :=
  isDisconnectedRamseyGood_sigmaGraph_uniform F H hn hH.two_le_chromaticNumber_toNat hgood

end DisjointUnionUpperBounds

/-! ### 2. Forest Ramsey Goodness (Corollary 4.4 Repair), Refutation, and Witness -/

section ForestCorollaryAndWitness

/-- **Repaired Corollary 4.4 (Forest Ramsey goodness).** Every finite nonempty forest `F` whose
connected components each have at least `3` vertices is `(K_m ⊕g K_l)`-good for all `m ≥ l ≥ 2`. -/
theorem isDisconnectedRamseyGood_sum_top_of_isAcyclic {V : Type*} [Finite V] [Nonempty V]
    {F : SimpleGraph V} (hF : F.IsAcyclic)
    (hcomp : ∀ c : F.ConnectedComponent, 3 ≤ Nat.card c)
    {m l : ℕ} (hl : 2 ≤ l) (hml : l ≤ m) :
    IsDisconnectedRamseyGood F
      ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))) := by
  have : Nonempty (Fin m ⊕ Fin l) := ⟨.inr ⟨0, by omega⟩⟩
  refine isDisconnectedRamseyGood_of_forall_component_isRamseyGood_of_hasNoIsolatedVertices
    (hasNoIsolatedVertices_sum_top (by omega) hl) fun c ↦ ?_
  have hc_tree : c.toSimpleGraph.IsTree := ⟨c.connected_toSimpleGraph, hF.induce _⟩
  exact isRamseyGood_sum_top_of_isTree hc_tree (hcomp c) hl hml

/-- **Exact Ramsey number for forests versus `K_m ⊕g K_l` (`m ≥ l ≥ 2`).** Under the component
order bound `3 ≤ Nat.card c`, `R(F, K_m ⊕g K_l)` equals the Gould–Jacobson formula. -/
theorem edgeRamseyNumber₂_sum_top_of_isAcyclic {V : Type*} [Finite V] [Nonempty V]
    {F : SimpleGraph V} (hF : F.IsAcyclic)
    (hcomp : ∀ c : F.ConnectedComponent, 3 ≤ Nat.card c)
    {m l : ℕ} (hl : 2 ≤ l) (hml : l ≤ m) :
    (edgeRamseyNumber₂ F ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))) : ℤ) =
      (componentOrderSet F).sup' (componentOrderSet_nonempty F)
        (fun j ↦ ((j : ℤ) - 1) * ((m : ℤ) - 2) + (tailVertexCount F j : ℤ)) +
        (if m = l then 2 else 1) - 1 := by
  have hgood := isDisconnectedRamseyGood_sum_top_of_isAcyclic hF hcomp hl hml
  have heq := hgood.edgeRamseyNumber₂_eq
  have hne := componentOrderSet_nonempty F
  rw [gouldJacobsonBoundInt_def, chromaticSurplus_sum_top (by omega) hml] at heq
  simp only [hne, ↓reduceDIte] at heq
  have hsup : (componentOrderSet F).sup' hne
      (gouldJacobsonObjInt F ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l)))) =
      (componentOrderSet F).sup' hne
        (fun j ↦ ((j : ℤ) - 1) * ((m : ℤ) - 2) + (tailVertexCount F j : ℤ)) :=
    Finset.sup'_congr hne rfl fun j _ ↦ by
      rw [gouldJacobsonObjInt_def, chromaticNumber_toNat_sum_top hml]
  rw [hsup] at heq
  split_ifs at heq ⊢ <;> exact heq

/-- A one-vertex tree `K_1` is `(K_m ⊕g K_l)`-good whenever `2 ≤ l < m` (since
`s(K_m ⊕g K_l) = 1`). -/
theorem isRamseyGood_sum_top_of_lt_of_card_eq_one {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (h1 : Nat.card V = 1) {m l : ℕ} (hl : 2 ≤ l) (hlm : l < m) :
    T.IsRamseyGood ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))) := by
  set H := (⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))
  have hk : H.chromaticNumber.toNat = m := chromaticNumber_toNat_sum_top hlm.le
  have hs : H.chromaticSurplus = 1 := chromaticSurplus_sum_top_of_lt (by omega) hlm
  refine hT.connected.isRamseyGood_of_edgeRamseyNumber₂_le (by rw [hs, h1]) ?_
  rw [hk, hs, h1, Nat.sub_self, zero_mul, zero_add,
    edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
  intro Γ
  have hsub : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp h1.le
  exact Or.inl ⟨⟨⟨fun _ ↦ 0, fun {u v} huv ↦ (T.ne_of_adj huv (hsub.elim u v)).elim⟩,
    fun u v _ ↦ hsub.elim u v⟩⟩

/-- **Sharp unequal-clique forest goodness (`m > l ≥ 2`).** When `2 ≤ l < m`, any finite
nonempty forest `F` with no `2`-vertex component (`∀ c, Nat.card c ≠ 2`) is
`(K_m ⊕g K_l)`-good (permitting isolated vertices alongside trees of order `≥ 3`). -/
theorem isDisconnectedRamseyGood_sum_top_of_lt_of_isAcyclic {V : Type*} [Finite V] [Nonempty V]
    {F : SimpleGraph V} (hF : F.IsAcyclic)
    (hno2 : ∀ c : F.ConnectedComponent, Nat.card c ≠ 2)
    {m l : ℕ} (hl : 2 ≤ l) (hlm : l < m) :
    IsDisconnectedRamseyGood F
      ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))) := by
  have : Nonempty (Fin m ⊕ Fin l) := ⟨.inr ⟨0, by omega⟩⟩
  refine isDisconnectedRamseyGood_of_forall_component_isRamseyGood_of_hasNoIsolatedVertices
    (hasNoIsolatedVertices_sum_top (by omega) hl) fun c ↦ ?_
  have hc_tree : c.toSimpleGraph.IsTree := ⟨c.connected_toSimpleGraph, hF.induce _⟩
  have hc_pos : 1 ≤ Nat.card c := have := c.nonempty_supp.to_subtype; Nat.card_pos
  have hc_ne2 := hno2 c
  rcases eq_or_lt_of_le hc_pos with h1 | hgt1
  · exact isRamseyGood_sum_top_of_lt_of_card_eq_one hc_tree h1.symm hl hlm
  · exact isRamseyGood_sum_top_of_lt_of_isTree hc_tree (by omega) hl hlm

/-- Strict lower-bound gap for `2 K_2` versus `K_m ⊕g K_l` (`m ≥ 3`, `2 ≤ l ≤ m`). -/
theorem gouldJacobsonBoundInt_lt_edgeRamseyNumber₂_cliqueUnion_two_sum_top {m l : ℕ}
    (hm : 3 ≤ m) (hl : 2 ≤ l) (hml : l ≤ m) :
    gouldJacobsonBoundInt (cliqueUnion (fun _ : Fin 2 ↦ 2))
        ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))) <
      (edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 2 ↦ 2))
        ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))) : ℤ) := by
  let F := cliqueUnion (fun _ : Fin 2 ↦ 2)
  let H := (⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))
  let r := if m = l then m else m - 1
  let Γ : SimpleGraph (Fin 3 ⊕ Fin r) := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin r))
  have havoidF : ¬ F ⊑ Γ := by
    intro hF; obtain ⟨f, g, hf, hg, hfg, hadj⟩ := cliqueUnion_two_isContained_iff.mp hF
    let pts : Fin 4 → Fin 3 ⊕ Fin r := ![f 0, g 0, f 1, g 1]
    have hpts_inj : Function.Injective pts := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [pts] at hij
      exacts [rfl, ((hadj 0).ne hij).elim, (hf.ne (by decide) hij).elim, (hfg 0 1 hij).elim,
        ((hadj 0).ne hij.symm).elim, rfl, ((hfg 1 0).symm hij).elim, (hg.ne (by decide) hij).elim,
        (hf.ne (by decide) hij.symm).elim, (hfg 1 0 hij).elim, rfl, ((hadj 1).ne hij).elim,
        ((hfg 0 1).symm hij).elim, (hg.ne (by decide) hij.symm).elim,
        ((hadj 1).ne hij.symm).elim, rfl]
    have hinl_adj : ∀ {x y : Fin 3 ⊕ Fin r}, Γ.Adj x y → ∃ a : Fin 3, x = .inl a := by
      rintro (a | b) y hxy; · exact ⟨a, rfl⟩
      · rcases y with _ | _ <;> simp [Γ] at hxy
    have hinl : ∀ i : Fin 4, ∃ a : Fin 3, pts i = .inl a := fun i ↦ by
      fin_cases i; exacts [hinl_adj (hadj 0), hinl_adj (hadj 0).symm,
        hinl_adj (hadj 1), hinl_adj (hadj 1).symm]
    have hcard := Fintype.card_le_of_injective (fun i : Fin 4 ↦ (hinl i).choose) fun i j hij ↦
      hpts_inj <| by
        have h := congrArg (Sum.inl : Fin 3 → Fin 3 ⊕ Fin r) hij
        rwa [← (hinl i).choose_spec, ← (hinl j).choose_spec] at h
    simp at hcard
  have havoidH : ¬ H ⊑ Γᶜ := by
    rintro ⟨emb⟩
    have hclique_inr : ∀ {t : ℕ} (g : Fin t → Fin 3 ⊕ Fin r),
        (∀ i j, i ≠ j → Γᶜ.Adj (g i) (g j)) →
        t - 1 ≤ (Finset.univ.filter fun i : Fin t ↦ ∃ y, g i = .inr y).card := by
      intro t g hg
      have hleft_le : (Finset.univ.filter fun i : Fin t ↦ ∃ x, g i = .inl x).card ≤ 1 := by
        by_contra! hgt; obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
        obtain ⟨_, hx⟩ := (Finset.mem_filter.mp hi).2; obtain ⟨_, hy⟩ := (Finset.mem_filter.mp hj).2
        have hadj := hg i j hij; rw [compl_adj, hx, hy] at hadj
        exact hadj.2 (sum_adj_inl.mpr fun hxy ↦ hadj.1 (congrArg Sum.inl hxy))
      have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        fun i : Fin t ↦ ∃ x, g i = .inl x
      have hcongr : (Finset.univ.filter fun i : Fin t ↦ ¬ ∃ x, g i = .inl x) =
          Finset.univ.filter fun i : Fin t ↦ ∃ y, g i = .inr y := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases g i with x | y <;> simp
      rw [hcongr, Finset.card_univ, Fintype.card_fin] at hpart; omega
    let Sm := Finset.univ.filter fun i : Fin m ↦ ∃ y, emb (.inl i) = .inr y
    let Sl := Finset.univ.filter fun j : Fin l ↦ ∃ y, emb (.inr j) = .inr y
    have hm_card : m - 1 ≤ Sm.card := hclique_inr (fun i : Fin m ↦ emb (.inl i))
      fun i j hij ↦ emb.toHom.map_adj (sum_adj_inl.mpr hij)
    have hl_card : l - 1 ≤ Sl.card := hclique_inr (fun j : Fin l ↦ emb (.inr j))
      fun i j hij ↦ emb.toHom.map_adj (sum_adj_inr.mpr hij)
    let f : {i : Fin m // i ∈ Sm} ⊕ {j : Fin l // j ∈ Sl} → Fin r :=
      Sum.elim (fun i ↦ (Finset.mem_filter.mp i.2).2.choose)
        (fun j ↦ (Finset.mem_filter.mp j.2).2.choose)
    have hf : Function.Injective f := by
      rintro (⟨i₁, h₁⟩ | ⟨j₁, h₁⟩) (⟨i₂, h₂⟩ | ⟨j₂, h₂⟩) h <;> dsimp [f] at h <;>
        have heq := emb.injective ((Finset.mem_filter.mp h₁).2.choose_spec.trans
          (congrArg Sum.inr h) |>.trans (Finset.mem_filter.mp h₂).2.choose_spec.symm)
      · cases Sum.inl.inj heq; rfl
      · cases heq
      · cases heq
      · cases Sum.inr.inj heq; rfl
    have hle_r : Sm.card + Sl.card ≤ r := by
      simpa [Nat.card_sum, Fintype.card_coe] using Nat.card_le_card_of_injective f hf
    dsimp [r] at hle_r; split_ifs at hle_r <;> omega
  have hlt := lt_edgeRamseyNumber₂_of_avoid havoidF havoidH
  rw [Nat.card_sum, Nat.card_fin, Nat.card_fin] at hlt
  have hmax : gouldJacobsonMaxOrder F H = 2 := by
    obtain ⟨c, hc⟩ := mem_componentOrderSet_iff.mp (gouldJacobsonMaxOrder_mem F H)
    rw [← hc]; exact componentOrder_cliqueUnion_const c
  have hbound : gouldJacobsonBoundInt F H = (3 : ℤ) + (r : ℤ) := by
    rw [← gouldJacobsonObjInt_maxOrder F H, hmax, gouldJacobsonObjInt_def,
      tailVertexCount_cliqueUnion_const, chromaticNumber_toNat_sum_top hml,
      chromaticSurplus_sum_top (by omega) hml]
    dsimp [r]; split_ifs <;> omega
  have hltZ := Int.ofNat_lt.mpr hlt; push_cast at hltZ; linarith

/-- **Refutation of unconditioned Corollary 4.4:** for all `m ≥ 3` and `2 ≤ l ≤ m`, `F = 2 K_2`
is a forest without isolated vertices satisfying `s(K_m ⊕g K_l) ≤ j₀ = 2`, yet `2 K_2` is not
disconnected `(K_m ⊕g K_l)`-good. -/
theorem not_isDisconnectedRamseyGood_cliqueUnion_two_sum_top_of_three_le {m l : ℕ}
    (hm : 3 ≤ m) (hl : 2 ≤ l) (hml : l ≤ m) :
    (cliqueUnion (fun _ : Fin 2 ↦ 2)).IsAcyclic ∧
      (cliqueUnion (fun _ : Fin 2 ↦ 2)).HasNoIsolatedVertices ∧
      ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))).HasNoIsolatedVertices ∧
      (∀ c : (cliqueUnion (fun _ : Fin 2 ↦ 2)).ConnectedComponent, Nat.card c = 2) ∧
      ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))).chromaticSurplus ≤
        gouldJacobsonMaxOrder (cliqueUnion (fun _ : Fin 2 ↦ 2))
          ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))) ∧
      ¬ IsDisconnectedRamseyGood (cliqueUnion (fun _ : Fin 2 ↦ 2))
        ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))) := by
  let F := cliqueUnion (fun _ : Fin 2 ↦ 2)
  let H := (⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))
  have hacyc_top2 : (⊤ : SimpleGraph (Fin 2)).IsAcyclic :=
    fun _ _ hp ↦ (isTree_pathGraph_add_one 1).isAcyclic _
      (hp.map (f := ⟨id, fun {u v} h ↦ by fin_cases u <;> fin_cases v <;> simp_all [pathGraph]⟩)
        Function.injective_id)
  have hacyc_F : F.IsAcyclic := fun _ _ hp ↦
    (isAcyclic_sum_iff.mpr ⟨hacyc_top2, hacyc_top2⟩) _
      (hp.map (f := (cliqueUnionTwoIsoSumTop 2).toHom) (cliqueUnionTwoIsoSumTop 2).injective)
  have hmax : gouldJacobsonMaxOrder F H = 2 := by
    obtain ⟨c, hc⟩ := mem_componentOrderSet_iff.mp (gouldJacobsonMaxOrder_mem F H)
    rw [← hc]; exact componentOrder_cliqueUnion_const c
  have hsle : H.chromaticSurplus ≤ gouldJacobsonMaxOrder F H := by
    rw [hmax, chromaticSurplus_sum_top (by omega) hml]; split_ifs <;> omega
  have hlt := gouldJacobsonBoundInt_lt_edgeRamseyNumber₂_cliqueUnion_two_sum_top hm hl hml
  refine ⟨hacyc_F, hasNoIsolatedVertices_cliqueUnion_const (by decide),
    hasNoIsolatedVertices_sum_top (by omega) hl,
    fun c ↦ (componentOrder_def F c).symm.trans (componentOrder_cliqueUnion_const c),
    hsle, fun hgood ↦ ?_⟩
  have heq := hgood.edgeRamseyNumber₂_eq; omega

private lemma sum_walk_inl {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {s y : V₁ ⊕ V₂} (p : (G₁ ⊕g G₂).Walk s y) (hs : ∃ x : V₁, s = .inl x) :
    ∃ z : V₁, y = .inl z := by
  induction p with
  | nil => exact hs
  | @cons a b c hadj _ ih =>
    rcases hs with ⟨x, rfl⟩
    rcases b with b₁ | b₂
    · exact ih ⟨b₁, rfl⟩
    · simp at hadj

private lemma sum_walk_inr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {s y : V₁ ⊕ V₂} (p : (G₁ ⊕g G₂).Walk s y) (hs : ∃ x : V₂, s = .inr x) :
    ∃ z : V₂, y = .inr z := by
  induction p with
  | nil => exact hs
  | @cons a b c hadj _ ih =>
    rcases hs with ⟨x, rfl⟩
    rcases b with b₁ | b₂
    · simp at hadj
    · exact ih ⟨b₂, rfl⟩

private lemma card_component_sum_path_claw
    (c : (pathGraph 3 ⊕g clawGraph 3).ConnectedComponent) :
    Nat.card c = 3 ∨ Nat.card c = 4 := by
  let F := pathGraph 3 ⊕g clawGraph 3
  induction c using ConnectedComponent.ind with | h v =>
  rcases v with x | y
  · left
    have hmem : ∀ z : Fin 3 ⊕ Option (Fin 3),
        z ∈ F.connectedComponentMk (.inl x) ↔ ∃ a : Fin 3, z = .inl a := by
      intro z; change F.connectedComponentMk z = F.connectedComponentMk (.inl x) ↔ _
      rw [ConnectedComponent.eq]
      refine ⟨fun ⟨p⟩ ↦ sum_walk_inl p.reverse ⟨x, rfl⟩, ?_⟩
      rintro ⟨a, rfl⟩
      exact ⟨((isTree_pathGraph_add_one 2).connected.preconnected a x).some.map
        ⟨Sum.inl, fun hadj ↦ sum_adj_inl.mpr hadj⟩⟩
    let e : (F.connectedComponentMk (.inl x)) ≃ Fin 3 :=
      { toFun := fun ⟨z, hz⟩ ↦ ((hmem z).mp hz).choose
        invFun := fun a ↦ ⟨.inl a, (hmem (.inl a)).mpr ⟨a, rfl⟩⟩
        left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext ((hmem z).mp hz).choose_spec.symm
        right_inv := fun a ↦
          Sum.inl.inj (((hmem (.inl a)).mp ((hmem (.inl a)).mpr ⟨a, rfl⟩)).choose_spec.symm) }
    rw [Nat.card_congr e, Nat.card_fin]
  · right
    have hmem : ∀ z : Fin 3 ⊕ Option (Fin 3),
        z ∈ F.connectedComponentMk (.inr y) ↔ ∃ b : Option (Fin 3), z = .inr b := by
      intro z; change F.connectedComponentMk z = F.connectedComponentMk (.inr y) ↔ _
      rw [ConnectedComponent.eq]
      refine ⟨fun ⟨p⟩ ↦ sum_walk_inr p.reverse ⟨y, rfl⟩, ?_⟩
      rintro ⟨b, rfl⟩
      exact ⟨((isTree_clawGraph 3).connected.preconnected b y).some.map
        ⟨Sum.inr, fun hadj ↦ sum_adj_inr.mpr hadj⟩⟩
    let e : (F.connectedComponentMk (.inr y)) ≃ Option (Fin 3) :=
      { toFun := fun ⟨z, hz⟩ ↦ ((hmem z).mp hz).choose
        invFun := fun b ↦ ⟨.inr b, (hmem (.inr b)).mpr ⟨b, rfl⟩⟩
        left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext ((hmem z).mp hz).choose_spec.symm
        right_inv := fun b ↦
          Sum.inr.inj (((hmem (.inr b)).mp ((hmem (.inr b)).mpr ⟨b, rfl⟩)).choose_spec.symm) }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

/-- **Unconditional joint non-vacuity witness for repaired Corollary 4.4:** the heterogeneous
disconnected forest `pathGraph 3 ⊕g clawGraph 3` (with component orders `3` and `4`, including
the non-path claw `K_{1,3}`) is disconnected `(K_4 ⊕g K_2)`-good. -/
theorem isDisconnectedRamseyGood_pathGraph_three_sum_clawGraph_three_sum_top_four_two :
    IsDisconnectedRamseyGood (pathGraph 3 ⊕g clawGraph 3)
      ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 2))) := by
  have hF : (pathGraph 3 ⊕g clawGraph 3).IsAcyclic :=
    isAcyclic_sum_iff.mpr ⟨(isTree_pathGraph_add_one 2).isAcyclic, (isTree_clawGraph 3).isAcyclic⟩
  have hcomp : ∀ c : (pathGraph 3 ⊕g clawGraph 3).ConnectedComponent, 3 ≤ Nat.card c := fun c ↦ by
    rcases card_component_sum_path_claw c with h3 | h4 <;> omega
  exact isDisconnectedRamseyGood_sum_top_of_isAcyclic hF hcomp (by decide) (by decide)

/-- **Concrete multi-component forest Ramsey evaluation:**
`R(P_3 ⊕g K_{1,3}, K_4 ⊕g K_2) = 11` (attaining the Gould–Jacobson maximum at `j₀ = 3 < 4`). -/
theorem edgeRamseyNumber₂_pathGraph_three_sum_clawGraph_three_sum_top_four_two :
    edgeRamseyNumber₂ (pathGraph 3 ⊕g clawGraph 3)
      ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 2))) = 11 := by
  let F := pathGraph 3 ⊕g clawGraph 3
  have hF : F.IsAcyclic :=
    isAcyclic_sum_iff.mpr ⟨(isTree_pathGraph_add_one 2).isAcyclic, (isTree_clawGraph 3).isAcyclic⟩
  have hcomp : ∀ c : F.ConnectedComponent, 3 ≤ Nat.card c := fun c ↦ by
    rcases card_component_sum_path_claw c with h3 | h4 <;> omega
  have h3_mem : (3 : ℕ) ∈ componentOrderSet F := by
    rw [mem_componentOrderSet_iff]
    refine ⟨F.connectedComponentMk (.inl 0), ?_⟩
    rw [componentOrder_def]
    rcases card_component_sum_path_claw (F.connectedComponentMk (.inl 0)) with h3 | h4
    · exact h3
    · exfalso
      have hle : Nat.card (F.connectedComponentMk (.inl 0)) ≤ 3 := by
        let f : (F.connectedComponentMk (.inl 0)) → Fin 3 := fun ⟨z, hz⟩ ↦
          (sum_walk_inl (ConnectedComponent.eq.mp hz).some.reverse ⟨0, rfl⟩).choose
        have hf : Function.Injective f := fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq ↦ by
          have h1 :=
            (sum_walk_inl (ConnectedComponent.eq.mp hz₁).some.reverse ⟨0, rfl⟩).choose_spec
          have h2 :=
            (sum_walk_inl (ConnectedComponent.eq.mp hz₂).some.reverse ⟨0, rfl⟩).choose_spec
          exact Subtype.ext (h1.trans ((congrArg Sum.inl heq).trans h2.symm))
        simpa using Nat.card_le_card_of_injective f hf
      omega
  have h4_mem : (4 : ℕ) ∈ componentOrderSet F := by
    rw [mem_componentOrderSet_iff]
    refine ⟨F.connectedComponentMk (.inr none), ?_⟩
    rw [componentOrder_def]
    rcases card_component_sum_path_claw (F.connectedComponentMk (.inr none)) with h3 | h4
    · exfalso
      have hge : 4 ≤ Nat.card (F.connectedComponentMk (.inr none)) := by
        let g : Option (Fin 3) → F.connectedComponentMk (.inr none) := fun b ↦
          ⟨.inr b, ConnectedComponent.eq.mpr ⟨((isTree_clawGraph 3).connected.preconnected
            b none).some.map ⟨Sum.inr, fun hadj ↦ sum_adj_inr.mpr hadj⟩⟩⟩
        have hg : Function.Injective g := fun b₁ b₂ heq ↦
          Sum.inr.inj (congrArg Subtype.val heq)
        have hc := Nat.card_le_card_of_injective g hg
        rw [Nat.card_eq_fintype_card] at hc
        have hopt : Fintype.card (Option (Fin 3)) = 4 := by decide
        omega
      omega
    · exact h4
  have hset : componentOrderSet F = {3, 4} := by
    ext j
    simp only [mem_componentOrderSet_iff, componentOrder_def, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ hc ▸ card_component_sum_path_claw c, ?_⟩
    rintro (rfl | rfl)
    · obtain ⟨c, hc⟩ := mem_componentOrderSet_iff.mp h3_mem
      exact ⟨c, (componentOrder_def F c).symm.trans hc⟩
    · obtain ⟨c, hc⟩ := mem_componentOrderSet_iff.mp h4_mem
      exact ⟨c, (componentOrder_def F c).symm.trans hc⟩
  have htail3 : tailVertexCount F 3 = 7 := by
    rw [tailVertexCount_eq_card_subtype]
    simp_rw [componentOrder_def]
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun v ↦ hcomp (F.connectedComponentMk v)),
      Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide
  have htail4 : tailVertexCount F 4 = 4 := by
    rw [tailVertexCount_eq_card_subtype]
    have hiff : ∀ v : Fin 3 ⊕ Option (Fin 3),
        4 ≤ componentOrder F (F.connectedComponentMk v) ↔ ∃ b : Option (Fin 3), v = .inr b := by
      intro v
      rcases v with x | y
      · simp only [reduceCtorEq, exists_false, iff_false, not_le]
        have hle : componentOrder F (F.connectedComponentMk (.inl x)) ≤ 3 := by
          let f : (F.connectedComponentMk (.inl x)) → Fin 3 := fun ⟨z, hz⟩ ↦
            (sum_walk_inl (ConnectedComponent.eq.mp hz).some.reverse ⟨x, rfl⟩).choose
          have hf : Function.Injective f := fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq ↦ by
            have h1 :=
              (sum_walk_inl (ConnectedComponent.eq.mp hz₁).some.reverse ⟨x, rfl⟩).choose_spec
            have h2 :=
              (sum_walk_inl (ConnectedComponent.eq.mp hz₂).some.reverse ⟨x, rfl⟩).choose_spec
            exact Subtype.ext (h1.trans ((congrArg Sum.inl heq).trans h2.symm))
          simpa [componentOrder_def] using Nat.card_le_card_of_injective f hf
        omega
      · refine ⟨fun _ ↦ ⟨y, rfl⟩, fun _ ↦ ?_⟩
        rcases card_component_sum_path_claw (F.connectedComponentMk (.inr y)) with h3 | h4
        · exfalso
          let g : Option (Fin 3) → F.connectedComponentMk (.inr y) := fun b ↦
            ⟨.inr b, ConnectedComponent.eq.mpr ⟨((isTree_clawGraph 3).connected.preconnected
              b y).some.map ⟨Sum.inr, fun hadj ↦ sum_adj_inr.mpr hadj⟩⟩⟩
          have hg : Function.Injective g := fun b₁ b₂ heq ↦
            Sum.inr.inj (congrArg Subtype.val heq)
          have hc := Nat.card_le_card_of_injective g hg
          rw [Nat.card_eq_fintype_card] at hc
          have hopt : Fintype.card (Option (Fin 3)) = 4 := by decide
          omega
        · rw [componentOrder_def]; omega
    let e : {v : Fin 3 ⊕ Option (Fin 3) // 4 ≤ componentOrder F (F.connectedComponentMk v)} ≃
        Option (Fin 3) :=
      { toFun := fun ⟨v, hv⟩ ↦ ((hiff v).mp hv).choose
        invFun := fun b ↦ ⟨.inr b, (hiff (.inr b)).mpr ⟨b, rfl⟩⟩
        left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext ((hiff v).mp hv).choose_spec.symm
        right_inv := fun b ↦
          Sum.inr.inj (((hiff (.inr b)).mp ((hiff (.inr b)).mpr ⟨b, rfl⟩)).choose_spec.symm) }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide
  have heq := edgeRamseyNumber₂_sum_top_of_isAcyclic hF hcomp (m := 4) (l := 2)
    (by decide) (by decide)
  norm_num at heq
  set f : ℕ → ℤ := fun j ↦ ((j : ℤ) - 1) * 2 + (tailVertexCount F j : ℤ)
  have hsup : (componentOrderSet F).sup' (componentOrderSet_nonempty F) f = max (f 3) (f 4) := by
    refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ ?_)
      (max_le_iff.mpr ⟨Finset.le_sup' f h3_mem, Finset.le_sup' f h4_mem⟩)
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hf3 : f 3 = 11 := by dsimp [f]; rw [htail3]; norm_num
  have hf4 : f 4 = 10 := by dsimp [f]; rw [htail4]; norm_num
  rw [hsup, hf3, hf4] at heq
  exact Int.ofNat.inj heq

end ForestCorollaryAndWitness

end Papers.arxiv_2201_04884
