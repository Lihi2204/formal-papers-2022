module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Jin, István Tomon, "Ramsey numbers
   of semi-algebraic and semi-linear hypergraphs", arXiv:2208.01010,
   https://arxiv.org/abs/2208.01010, DOI: https://doi.org/10.1016/j.jctb.2023.07.002. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.CliqueIndep
public import PaperLib.Combinatorics.Hypergraph.SemiAlgebraic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Graph-to-Hypergraph Stepping-Up Construction

This module formalizes Section 2.1 ("The stepping-up lemma") of Jin and Tomon, *Ramsey numbers of
semi-algebraic and semi-linear hypergraphs* (`arXiv:2208.01010`), under standard Lean axioms.

Given a finite graph `G` on a linearly ordered vertex type `I`, the step-up hypergraph
`stepUpGraph G` is the `3`-uniform hypergraph on `Lex (I → Fin 2)` whose hyperedges on ordered
triples `α < β < γ` are those satisfying `δ(α, β) < δ(β, γ)` and `G.Adj (δ(α, β)) (δ(β, γ))`,
where `δ = Pi.firstDiff` is the first-difference index. The fundamental combinatorial laws of `δ`
are imported from `PaperLib.Combinatorics.Hypergraph.CliqueIndep`, and the main lemma bounds
both the clique number and the strong independence number of `stepUpGraph G`.

## Main declarations

- `Papers.arxiv_2208_01010.stepUpGraph`, `stepUpGraph_def`, `mem_stepUpGraph_edges_iff`,
  `mem_stepUpGraph_edges_of_card`, `image_mem_stepUpGraph_edges_of_strictMono`,
  `mem_stepUpGraph_triple_iff`
- `Papers.arxiv_2208_01010.cliqueNum_stepUpGraph_le`,
  `Papers.arxiv_2208_01010.le_cliqueNum_stepUpGraph`,
  `Papers.arxiv_2208_01010.cliqueNum_stepUpGraph`
- `Papers.arxiv_2208_01010.indepNum_stepUpGraph_le`
- `Papers.arxiv_2208_01010.exists_nontrivial_stepUpGraph_witnesses`

## Source correspondence

- `main.tex` (lines 182–236):
  - Bulleted properties of `δ` and `≺` (lines 193–197): `Pi.firstDiff_ne_of_lt_of_lt`,
    `Pi.firstDiff_strictMono_eq_inf'`, `Pi.existsUnique_mem_Ico_firstDiff_eq_inf'` from
    `PaperLib.Combinatorics.Hypergraph.CliqueIndep`.
  - Definition 1 (lines 200–202): `stepUpGraph`.
  - Lemma 5 (`\label{lemma:hom}`, lines 206–236): `cliqueNum_stepUpGraph_le` and
    `indepNum_stepUpGraph_le`.

## Formalization Notes

None.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph Pi

namespace Papers.arxiv_2208_01010

section StepUpDef

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- The **step-up hypergraph** of a finite graph `G` on a linearly ordered vertex type `I`: the
`3`-uniform hypergraph on `Lex (I → Fin 2)` in which an ordered triple `α < β < γ` forms an edge
iff `Pi.firstDiff hab.ne < Pi.firstDiff hbc.ne` and
`G.Adj (Pi.firstDiff hab.ne) (Pi.firstDiff hbc.ne)`. -/
noncomputable def stepUpGraph (G : SimpleGraph I) : UniformHypergraph 3 (Lex (I → Fin 2)) :=
  { edges := (@Finset.filter
        {e : Finset (Lex (I → Fin 2)) // e ∈ (univ : Finset _).powersetCard 3}
        (fun e ↦
          let emb := e.1.orderEmbOfFin (mem_powersetCard.mp e.2).2
          let d1 := Pi.firstDiff (emb.strictMono (by decide : (0 : Fin 3) < 1)).ne
          let d2 := Pi.firstDiff (emb.strictMono (by decide : (1 : Fin 3) < 2)).ne
          d1 < d2 ∧ G.Adj d1 d2)
        (Classical.decPred _) (univ.powersetCard 3).attach).map
          (Function.Embedding.subtype _)
    edge_card := fun _ he ↦ by
      rcases mem_map.mp he with ⟨⟨_, hf⟩, -, rfl⟩
      exact (mem_powersetCard.mp hf).2 }

/-- Definitional unfolding of `stepUpGraph`. -/
lemma stepUpGraph_def (G : SimpleGraph I) :
    stepUpGraph G =
      { edges := (@Finset.filter
            {e : Finset (Lex (I → Fin 2)) // e ∈ (univ : Finset _).powersetCard 3}
            (fun e ↦
              let emb := e.1.orderEmbOfFin (mem_powersetCard.mp e.2).2
              let d1 := Pi.firstDiff (emb.strictMono (by decide : (0 : Fin 3) < 1)).ne
              let d2 := Pi.firstDiff (emb.strictMono (by decide : (1 : Fin 3) < 2)).ne
              d1 < d2 ∧ G.Adj d1 d2)
            (Classical.decPred _) (univ.powersetCard 3).attach).map
              (Function.Embedding.subtype _)
        edge_card := fun _ he ↦ by
          rcases mem_map.mp he with ⟨⟨_, hf⟩, -, rfl⟩
          exact (mem_powersetCard.mp hf).2 } := by rfl

/-- Membership characterization for `(stepUpGraph G).edges`. -/
lemma mem_stepUpGraph_edges_iff {G : SimpleGraph I} {e : Finset (Lex (I → Fin 2))} :
    e ∈ (stepUpGraph G).edges ↔
      ∃ he : #e = 3,
        let emb := e.orderEmbOfFin he
        let d1 := Pi.firstDiff (emb.strictMono (by decide : (0 : Fin 3) < 1)).ne
        let d2 := Pi.firstDiff (emb.strictMono (by decide : (1 : Fin 3) < 2)).ne
        d1 < d2 ∧ G.Adj d1 d2 := by
  simp only [stepUpGraph_def, mem_map, mem_filter, mem_attach, true_and,
    Function.Embedding.coe_subtype, Subtype.exists]
  constructor
  · rintro ⟨e', he', hcond, rfl⟩
    exact ⟨(mem_powersetCard.mp he').2, hcond⟩
  · rintro ⟨he, hcond⟩
    exact ⟨e, mem_powersetCard.mpr ⟨subset_univ e, he⟩, hcond, rfl⟩

/-- Edge membership test for `stepUpGraph G` when `#e = 3` is already known. -/
lemma mem_stepUpGraph_edges_of_card {G : SimpleGraph I} {e : Finset (Lex (I → Fin 2))}
    (he : #e = 3) :
    e ∈ (stepUpGraph G).edges ↔
      let emb := e.orderEmbOfFin he
      let d1 := Pi.firstDiff (emb.strictMono (by decide : (0 : Fin 3) < 1)).ne
      let d2 := Pi.firstDiff (emb.strictMono (by decide : (1 : Fin 3) < 2)).ne
      d1 < d2 ∧ G.Adj d1 d2 := by
  rw [mem_stepUpGraph_edges_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨he, h⟩⟩

private lemma firstDiff_congr_eq {a b a' b' : Lex (I → Fin 2)} (h : a ≠ b) (h' : a' ≠ b')
    (ha : a = a') (hb : b = b') :
    Pi.firstDiff h = Pi.firstDiff h' := by
  subst ha; subst hb; rfl

/-- Edge membership in `stepUpGraph G` evaluated on the image of a strictly increasing triple
`v : Fin 3 → Lex (I → Fin 2)`. -/
@[simp, grind =] theorem image_mem_stepUpGraph_edges_of_strictMono {G : SimpleGraph I}
    {v : Fin 3 → Lex (I → Fin 2)} (hv : StrictMono v) :
    univ.image v ∈ (stepUpGraph G).edges ↔
      Pi.firstDiff (hv (by decide : (0 : Fin 3) < 1)).ne <
        Pi.firstDiff (hv (by decide : (1 : Fin 3) < 2)).ne ∧
      G.Adj (Pi.firstDiff (hv (by decide : (0 : Fin 3) < 1)).ne)
        (Pi.firstDiff (hv (by decide : (1 : Fin 3) < 2)).ne) := by
  have hcard : #(univ.image v) = 3 := by
    rw [card_image_of_injective univ hv.injective, card_fin]
  rw [mem_stepUpGraph_edges_of_card hcard]
  have hemb : ((univ.image v).orderEmbOfFin hcard : Fin 3 → Lex (I → Fin 2)) = v :=
    (orderEmbOfFin_unique hcard (fun i ↦ mem_image_of_mem v (mem_univ i)) hv).symm
  have hd1 : Pi.firstDiff (((univ.image v).orderEmbOfFin hcard).strictMono
        (by decide : (0 : Fin 3) < 1)).ne =
      Pi.firstDiff (hv (by decide : (0 : Fin 3) < 1)).ne :=
    firstDiff_congr_eq _ _ (congrFun hemb 0) (congrFun hemb 1)
  have hd2 : Pi.firstDiff (((univ.image v).orderEmbOfFin hcard).strictMono
        (by decide : (1 : Fin 3) < 2)).ne =
      Pi.firstDiff (hv (by decide : (1 : Fin 3) < 2)).ne :=
    firstDiff_congr_eq _ _ (congrFun hemb 1) (congrFun hemb 2)
  dsimp only
  rw [hd1, hd2]

/-- Edge characterization for `stepUpGraph G` on an explicit strictly increasing triple
`α < β < γ`. -/
theorem mem_stepUpGraph_triple_iff {G : SimpleGraph I} {α β γ : Lex (I → Fin 2)}
    (hab : α < β) (hbc : β < γ) :
    ({α, β, γ} : Finset (Lex (I → Fin 2))) ∈ (stepUpGraph G).edges ↔
      Pi.firstDiff hab.ne < Pi.firstDiff hbc.ne ∧
        G.Adj (Pi.firstDiff hab.ne) (Pi.firstDiff hbc.ne) := by
  let v : Fin 3 → Lex (I → Fin 2) := fun i ↦
    match i with | ⟨0, _⟩ => α | ⟨1, _⟩ => β | ⟨2, _⟩ => γ
  have hv : StrictMono v := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact hab | exact hab.trans hbc | exact hbc
  have himg : univ.image v = ({α, β, γ} : Finset (Lex (I → Fin 2))) := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> dsimp only [v] <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [← himg, image_mem_stepUpGraph_edges_of_strictMono hv]

end StepUpDef

section CliqueBound

private lemma strictMono_fin_of_step {I : Type*} [LinearOrder I] {k : ℕ} {f : Fin k → I}
    (hstep : ∀ i : ℕ, (hi : i + 1 < k) → f ⟨i, by omega⟩ < f ⟨i + 1, hi⟩) :
    StrictMono f := by
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (show a.1 < b.1 from hab)
  suffices h : ∀ d' a', (ha' : a' + (d' + 1) < k) → f ⟨a', by omega⟩ < f ⟨a' + (d' + 1), ha'⟩ by
    have h0 := h d a.1 (by omega)
    rwa [show (⟨a.1, by omega⟩ : Fin k) = a from Fin.ext rfl,
      show (⟨a.1 + (d + 1), by omega⟩ : Fin k) = b from Fin.ext hd.symm] at h0
  intro d'
  induction d' with
  | zero => intro a' ha'; exact hstep a' ha'
  | succ d' ih =>
    intro a' ha'
    exact (ih a' (by omega)).trans (hstep (a' + (d' + 1)) (by omega))

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- Upper bound on the clique number of the step-up hypergraph:
`(stepUpGraph G).cliqueNum ≤ G.cliqueNum + 1`. -/
theorem cliqueNum_stepUpGraph_le (G : SimpleGraph I) :
    (stepUpGraph G).cliqueNum ≤ G.cliqueNum + 1 := by
  refine cliqueNum_le_iff.mpr fun C hC ↦ ?_
  by_cases hle : #C ≤ 1
  · omega
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, #C = m + 2 := ⟨#C - 2, by omega⟩
    let α := C.orderEmbOfFin hm
    let δ : Fin (m + 1) → I := fun i ↦
      Pi.firstDiff (α.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1) :
        (⟨i.1, by omega⟩ : Fin (m + 2)) < ⟨i.1 + 1, by omega⟩)).ne
    have hstep : ∀ i : ℕ, (hi : i + 1 < m + 1) → δ ⟨i, by omega⟩ < δ ⟨i + 1, hi⟩ := by
      intro i hi
      have h01 : α ⟨i, by omega⟩ < α ⟨i + 1, by omega⟩ :=
        α.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
      have h12 : α ⟨i + 1, by omega⟩ < α ⟨i + 2, by omega⟩ :=
        α.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (i + 1)))
      have hcard : #({α ⟨i, by omega⟩, α ⟨i + 1, by omega⟩, α ⟨i + 2, by omega⟩} :
          Finset (Lex (I → Fin 2))) = 3 := by
        rw [card_insert_of_notMem, card_pair h12.ne]
        simp only [mem_insert, mem_singleton]
        rintro (heq | heq)
        · exact h01.ne heq
        · exact (h01.trans h12).ne heq
      have hsub : ({α ⟨i, by omega⟩, α ⟨i + 1, by omega⟩, α ⟨i + 2, by omega⟩} :
          Finset (Lex (I → Fin 2))) ⊆ C := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact orderEmbOfFin_mem C hm _
      exact ((mem_stepUpGraph_triple_iff h01 h12).mp (hC hcard hsub)).1
    have hδ_mono : StrictMono δ := strictMono_fin_of_step hstep
    have hD_clique : G.IsClique (univ.image δ : Set I) := by
      intro x hx y hy hxy
      simp only [mem_coe, mem_image, mem_univ, true_and] at hx hy
      rcases hx with ⟨i, rfl⟩
      rcases hy with ⟨j, rfl⟩
      have hadj_ordered : ∀ {a b : Fin (m + 1)}, a < b → G.Adj (δ a) (δ b) := by
        intro a b hab
        have hab' : α ⟨a.1, by omega⟩ < α ⟨b.1, by omega⟩ := α.strictMono (Fin.mk_lt_mk.mpr hab)
        have hbc' : α ⟨b.1, by omega⟩ < α ⟨b.1 + 1, by omega⟩ :=
          α.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self b.1))
        have hcard : #({α ⟨a.1, by omega⟩, α ⟨b.1, by omega⟩, α ⟨b.1 + 1, by omega⟩} :
            Finset (Lex (I → Fin 2))) = 3 := by
          rw [card_insert_of_notMem, card_pair hbc'.ne]
          simp only [mem_insert, mem_singleton]
          rintro (heq | heq)
          · exact hab'.ne heq
          · exact (hab'.trans hbc').ne heq
        have hsub : ({α ⟨a.1, by omega⟩, α ⟨b.1, by omega⟩, α ⟨b.1 + 1, by omega⟩} :
            Finset (Lex (I → Fin 2))) ⊆ C := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> exact orderEmbOfFin_mem C hm _
        have hedge := (mem_stepUpGraph_triple_iff hab' hbc').mp (hC hcard hsub)
        have hfd : Pi.firstDiff hab'.ne = δ a := by
          rw [Pi.firstDiff_strictMono_eq_inf' α.strictMono (show a.1 < b.1 from hab)
            (by omega : b.1 ≤ m + 1)]
          refine le_antisymm ?_ ?_
          · exact (inf'_le _ (mem_attach _ ⟨a.1, mem_Ico.mpr ⟨le_rfl, hab⟩⟩)).trans_eq
              (firstDiff_congr_eq _ _ rfl rfl)
          · refine le_inf' _ _ fun ⟨s, hs⟩ _ ↦ ?_
            have hsa : a ≤ ⟨s, lt_of_lt_of_le (mem_Ico.mp hs).2 (by omega)⟩ :=
              (mem_Ico.mp hs).1
            exact (hδ_mono.monotone hsa).trans_eq (firstDiff_congr_eq _ _ rfl rfl)
        have hbc_eq : Pi.firstDiff hbc'.ne = δ b := firstDiff_congr_eq _ _ rfl rfl
        have hedge2 := hedge.2
        rw [hfd, hbc_eq] at hedge2
        exact hedge2
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hadj_ordered hij
      · exact absurd rfl hxy
      · exact (hadj_ordered hji).symm
    have hD_card : #(univ.image δ) = m + 1 := by
      rw [card_image_of_injective univ hδ_mono.injective, card_fin]
    have hle_clique := hD_clique.card_le_cliqueNum
    omega

/-- Matching lower bound on the clique number of `stepUpGraph G`:
`G.cliqueNum + 1 ≤ (stepUpGraph G).cliqueNum`. -/
theorem le_cliqueNum_stepUpGraph (G : SimpleGraph I) :
    G.cliqueNum + 1 ≤ (stepUpGraph G).cliqueNum := by
  obtain ⟨C, hC⟩ := G.exists_isNClique_cliqueNum
  by_cases hC1 : #C ≤ 1
  · have hmin := (stepUpGraph G).min_card_sub_one_le_cliqueNum (by decide : 1 ≤ 3)
    rcases Nat.eq_or_lt_of_le (Nat.zero_le #C) with h0 | hpos
    · have hG0 : G.cliqueNum = 0 := hC.card_eq.symm.trans h0.symm
      have hpos_lex : 1 ≤ Fintype.card (Lex (I → Fin 2)) := Fintype.card_pos
      have h1 : 1 ≤ (stepUpGraph G).cliqueNum :=
        (le_min hpos_lex (by decide : 1 ≤ 3 - 1)).trans hmin
      omega
    · have hG1 : G.cliqueNum = 1 := hC.card_eq.symm.trans (by omega : #C = 1)
      have hneI : Nonempty I := by
        obtain ⟨x, _⟩ := card_pos.mp (by omega : 0 < #C)
        exact ⟨x⟩
      have hcard_I : 1 ≤ Fintype.card I := Fintype.card_pos
      have hcard_lex : 2 ≤ Fintype.card (Lex (I → Fin 2)) := by
        change 2 ≤ Fintype.card (I → Fin 2)
        rw [Fintype.card_fun, Fintype.card_fin]
        exact Nat.le_self_pow (by omega : Fintype.card I ≠ 0) 2
      have h2 : 2 ≤ (stepUpGraph G).cliqueNum :=
        (le_min hcard_lex (by decide : 2 ≤ 3 - 1)).trans hmin
      omega
  · push Not at hC1
    let k := G.cliqueNum
    have hc : #C = k := hC.card_eq
    let u := C.orderEmbOfFin hc
    let α : Fin (k + 1) → Lex (I → Fin 2) := fun m ↦
      toLex (fun j ↦ if ∃ s : Fin k, s.1 < m.1 ∧ u s = j then 1 else 0)
    have hfd_eq : ∀ {m n : Fin (k + 1)} (hmn : m < n),
        ∃ hne : α m ≠ α n,
          Pi.firstDiff hne = u ⟨m.1, by omega⟩ ∧
          ofLex (α m) (u ⟨m.1, by omega⟩) = 0 ∧
          ofLex (α n) (u ⟨m.1, by omega⟩) = 1 := by
      intro m n hmn
      have hm_lt : m.1 < k := by omega
      have h0 : ofLex (α m) (u ⟨m.1, hm_lt⟩) = 0 := by
        simp only [α, ofLex_toLex, ite_eq_right_iff]
        rintro ⟨s, hsm, hs_eq⟩
        have := congrArg Fin.val (u.injective hs_eq)
        dsimp only at this
        omega
      have h1 : ofLex (α n) (u ⟨m.1, hm_lt⟩) = 1 := by
        simp only [α, ofLex_toLex, ite_eq_left_iff, not_exists, not_and]
        intro hno
        exact False.elim (hno ⟨m.1, hm_lt⟩ hmn rfl)
      have hne : α m ≠ α n := by
        intro heq
        have hval := congrFun (congrArg ofLex heq) (u ⟨m.1, hm_lt⟩)
        rw [h0, h1] at hval
        exact absurd hval (by decide)
      refine ⟨hne, ?_, h0, h1⟩
      rw [Pi.firstDiff_eq_iff]
      refine ⟨fun j hj ↦ ?_, by rw [h0, h1]; decide⟩
      simp only [α, ofLex_toLex]
      have heqv : (∃ s : Fin k, s.1 < m.1 ∧ u s = j) ↔
          (∃ s : Fin k, s.1 < n.1 ∧ u s = j) := by
        constructor
        · rintro ⟨s, hsm, hs⟩; exact ⟨s, lt_trans hsm hmn, hs⟩
        · rintro ⟨s, hsn, hs⟩
          by_cases hsm : s.1 < m.1
          · exact ⟨s, hsm, hs⟩
          · have hle : u ⟨m.1, hm_lt⟩ ≤ u s :=
              u.monotone (show (⟨m.1, hm_lt⟩ : Fin k) ≤ s by change m.1 ≤ s.1; omega)
            rw [hs] at hle
            exact absurd (lt_of_lt_of_le hj hle) (lt_irrefl j)
      simp only [heqv]
    have hα_mono : StrictMono α := fun m n hmn ↦ by
      obtain ⟨hne, hfd, h0, h1⟩ := hfd_eq hmn
      exact (Pi.lex_lt_iff_ofLex_lt_firstDiff hne).mpr (by rw [hfd, h0, h1]; decide)
    have hclique : (stepUpGraph G).IsClique (univ.image α) := by
      intro e he hsub
      let emb := e.orderEmbOfFin he
      have hidx : ∀ i : Fin 3, ∃ m : Fin (k + 1), α m = emb i := fun i ↦ by
        have hi : emb i ∈ univ.image α := hsub (orderEmbOfFin_mem e he i)
        simpa only [mem_image, mem_univ, true_and] using hi
      choose idx hidx_eq using hidx
      have hidx01 : idx 0 < idx 1 := by
        by_contra! hle
        have hle' := hα_mono.monotone hle
        rw [hidx_eq 0, hidx_eq 1] at hle'
        exact not_le_of_gt (emb.strictMono (by decide : (0 : Fin 3) < 1)) hle'
      have hidx12 : idx 1 < idx 2 := by
        by_contra! hle
        have hle' := hα_mono.monotone hle
        rw [hidx_eq 1, hidx_eq 2] at hle'
        exact not_le_of_gt (emb.strictMono (by decide : (1 : Fin 3) < 2)) hle'
      rw [mem_stepUpGraph_edges_of_card he]
      obtain ⟨hne01, hfd01, -, -⟩ := hfd_eq hidx01
      obtain ⟨hne12, hfd12, -, -⟩ := hfd_eq hidx12
      have hd1 : Pi.firstDiff (emb.strictMono (by decide : (0 : Fin 3) < 1)).ne =
          u ⟨(idx 0).1, by omega⟩ :=
        (firstDiff_congr_eq _ hne01 (hidx_eq 0).symm (hidx_eq 1).symm).trans hfd01
      have hd2 : Pi.firstDiff (emb.strictMono (by decide : (1 : Fin 3) < 2)).ne =
          u ⟨(idx 1).1, by omega⟩ :=
        (firstDiff_congr_eq _ hne12 (hidx_eq 1).symm (hidx_eq 2).symm).trans hfd12
      dsimp only
      rw [hd1, hd2]
      have hidx01_k : (⟨(idx 0).1, by omega⟩ : Fin k) < ⟨(idx 1).1, by omega⟩ :=
        Fin.mk_lt_mk.mpr hidx01
      refine ⟨u.strictMono hidx01_k, hC.isClique ?_ ?_ (u.injective.ne hidx01_k.ne)⟩ <;>
        exact orderEmbOfFin_mem C hc _
    have hcard_img : #(univ.image α) = k + 1 := by
      rw [card_image_of_injective univ hα_mono.injective, card_fin]
    exact hcard_img ▸ hclique.card_le_cliqueNum

/-- Exact clique number of `stepUpGraph G`: `(stepUpGraph G).cliqueNum = G.cliqueNum + 1`. -/
@[simp] theorem cliqueNum_stepUpGraph (G : SimpleGraph I) :
    (stepUpGraph G).cliqueNum = G.cliqueNum + 1 :=
  le_antisymm (cliqueNum_stepUpGraph_le G) (le_cliqueNum_stepUpGraph G)

end CliqueBound

section IndepBound

private lemma pow_add_one_le_succ_pow (m' k : ℕ) (hk : 1 ≤ k) : m' ^ k + 1 ≤ (m' + 1) ^ k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction k' with
  | zero => simp
  | succ k' ih =>
    have h1 : m' ^ (k' + 1) + 1 ≤ (m' + 1) ^ (k' + 1) := ih (by omega)
    have h2 : m' ^ (k' + 1) * m' + 1 ≤ m' ^ (k' + 1) * (m' + 1) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_succ m')) 1
    have h3 : m' ^ (k' + 1) * (m' + 1) + 1 ≤ (m' ^ (k' + 1) + 1) * (m' + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    calc m' ^ (k' + 1 + 1) + 1
        = m' ^ (k' + 1) * m' + 1 := by ring
      _ ≤ (m' ^ (k' + 1) + 1) * (m' + 1) := h2.trans h3
      _ ≤ (m' + 1) ^ (k' + 1) * (m' + 1) := Nat.mul_le_mul_right _ h1
      _ = (m' + 1) ^ (k' + 1 + 1) := by ring

private lemma step_arith (m' k : ℕ) (hk : 1 ≤ k) :
    m' ^ (k + 1) + 1 + m' ^ k ≤ (m' + 1) ^ (k + 1) := by
  have h1 : m' ^ k + 1 ≤ (m' + 1) ^ k := pow_add_one_le_succ_pow m' k hk
  have h2 : m' ^ (k + 1) ≤ m' * (m' + 1) ^ k := by
    calc m' ^ (k + 1) = m' * m' ^ k := by ring
      _ ≤ m' * (m' + 1) ^ k := Nat.mul_le_mul_left m' (Nat.pow_le_pow_left (by omega) k)
  calc m' ^ (k + 1) + 1 + m' ^ k
      = m' ^ (k + 1) + (m' ^ k + 1) := by omega
    _ ≤ m' * (m' + 1) ^ k + (m' + 1) ^ k := by omega
    _ = (m' + 1) ^ (k + 1) := by ring

private lemma strictAntiOn_Ico_of_step {I : Type*} [LinearOrder I] {a b : ℕ} {δ : ℕ → I}
    (hstep : ∀ i : ℕ, a ≤ i → i + 1 < b → δ (i + 1) < δ i) :
    Set.InjOn δ (Ico a b) := by
  have hgap : ∀ d i : ℕ, a ≤ i → i + (d + 1) < b → δ (i + (d + 1)) < δ i := by
    intro d
    induction d with
    | zero => intro i hai hib; exact hstep i hai hib
    | succ d ih =>
      intro i hai hib
      have h1 := ih i hai (by omega)
      have h2 := hstep (i + (d + 1)) (by omega) (by omega)
      exact h2.trans h1
  intro i hi j hj heq
  rcases lt_trichotomy i j with hij | rfl | hji
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    exact absurd heq (hgap d i (mem_Ico.mp hi).1 (mem_Ico.mp hj).2).ne'
  · rfl
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hji
    exact absurd heq (hgap d j (mem_Ico.mp hj).1 (mem_Ico.mp hi).2).ne

variable {I : Type*} [Fintype I] [LinearOrder I]

private def IsBadSubseq (G : SimpleGraph I) (δ : ℕ → I) (J : Finset ℕ) : Prop :=
  (∀ ⦃i j : ℕ⦄, i ∈ J → j ∈ J → i < j → δ i < δ j) ∧
    (∀ ⦃i j : ℕ⦄, i ∈ J → j ∈ J → i ≠ j → ¬ G.Adj (δ i) (δ j))

private lemma interval_card_le_pow_of_no_bad {G : SimpleGraph I}
    {t : ℕ} {α : Fin (t + 1) → Lex (I → Fin 2)} (hα : StrictMono α)
    {δ : ℕ → I}
    (hδ : ∀ (i : ℕ) (hi : i < t),
      δ i = Pi.firstDiff (hα (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i) :
        (⟨i, by omega⟩ : Fin (t + 1)) < ⟨i + 1, by omega⟩)).ne)
    (hind : ∀ ⦃i j k : ℕ⦄, (hij : i < j) → (hjk : j < k) → (hk : k ≤ t) →
      ({α ⟨i, by omega⟩, α ⟨j, by omega⟩, α ⟨k, by omega⟩} : Finset (Lex (I → Fin 2))) ∉
        (stepUpGraph G).edges) :
    ∀ (m ℓ a b : ℕ), 1 ≤ m → 1 ≤ ℓ → a ≤ b → b ≤ t →
      #((Ico a b).image δ) ≤ m →
      (∀ J : Finset ℕ, J ⊆ Ico a b → #J = ℓ → ¬ IsBadSubseq G δ J) →
      b - a ≤ m ^ (ℓ - 1) := by
  have hδ_eq : ∀ {i : ℕ} (hi : i < t) (hne : α ⟨i, by omega⟩ ≠ α ⟨i + 1, by omega⟩),
      Pi.firstDiff hne = δ i := fun hi _ ↦
    (firstDiff_congr_eq _ _ rfl rfl).trans (hδ _ hi).symm
  intro m
  induction m with
  | zero => intro ℓ a b hm; omega
  | succ m' ihm =>
    intro ℓ a b hm hℓ hab hbt hdist hnobad
    by_cases hm1 : m' = 0
    · subst hm1
      simp only [Nat.zero_add, one_pow]
      by_contra! hgt
      have ha1 : a + 1 < b := by omega
      have hne : δ a ≠ δ (a + 1) := by
        rw [hδ a (by omega), hδ (a + 1) (by omega)]
        exact Pi.firstDiff_ne_of_lt_of_lt
          (hα (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a)))
          (hα (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (a + 1))))
      have hsub : {δ a, δ (a + 1)} ⊆ (Ico a b).image δ := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_image_of_mem δ (mem_Ico.mpr ⟨le_rfl, by omega⟩)
        · exact mem_image_of_mem δ (mem_Ico.mpr ⟨by omega, ha1⟩)
      have h2 := (card_pair hne).symm.trans_le (card_le_card hsub)
      omega
    · by_cases hℓ1 : ℓ = 1
      · subst hℓ1
        by_cases heq : a = b
        · simp [heq]
        · have ha_mem : a ∈ Ico a b := mem_Ico.mpr ⟨le_rfl, by omega⟩
          have hbad : IsBadSubseq G δ {a} := by
            refine ⟨fun i j hi hj hij ↦ ?_, fun i j hi hj hij ↦ ?_⟩ <;>
              simp only [mem_singleton] at hi hj <;> subst hi <;> subst hj <;> omega
          exact absurd hbad (hnobad {a} (singleton_subset_iff.mpr ha_mem) (card_singleton a))
      · by_cases hℓ2 : ℓ = 2
        · subst hℓ2
          rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
          have hstep : ∀ i : ℕ, a ≤ i → i + 1 < b → δ (i + 1) < δ i := by
            intro i hai hib
            have hi_lt : i < t := by omega
            have hi1_lt : i + 1 < t := by omega
            have hne : δ i ≠ δ (i + 1) := by
              rw [hδ i hi_lt, hδ (i + 1) hi1_lt]
              exact Pi.firstDiff_ne_of_lt_of_lt
                (hα (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)))
                (hα (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (i + 1))))
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have h01 : α ⟨i, by omega⟩ < α ⟨i + 1, by omega⟩ :=
                hα (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
              have h12 : α ⟨i + 1, by omega⟩ < α ⟨i + 2, by omega⟩ :=
                hα (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (i + 1)))
              have hnot_edge := hind (Nat.lt_succ_self i) (Nat.lt_succ_self (i + 1)) (by omega)
              rw [mem_stepUpGraph_triple_iff h01 h12, not_and] at hnot_edge
              have hfd01 : Pi.firstDiff h01.ne = δ i := (hδ i hi_lt).symm
              have hfd12 : Pi.firstDiff h12.ne = δ (i + 1) := (hδ (i + 1) hi1_lt).symm
              rw [hfd01, hfd12] at hnot_edge
              have hnot_adj := hnot_edge hlt
              have hbad : IsBadSubseq G δ {i, i + 1} := by
                refine ⟨fun u v hu hv huv ↦ ?_, fun u v hu hv huv ↦ ?_⟩
                · simp only [mem_insert, mem_singleton] at hu hv
                  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega
                · simp only [mem_insert, mem_singleton] at hu hv
                  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
                  · exact absurd rfl huv
                  · exact hnot_adj
                  · exact fun hadj ↦ hnot_adj hadj.symm
                  · exact absurd rfl huv
              have hsub : {i, i + 1} ⊆ Ico a b := by
                intro u hu
                simp only [mem_insert, mem_singleton] at hu
                rcases hu with rfl | rfl <;> exact mem_Ico.mpr ⟨by omega, by omega⟩
              exact absurd hbad (hnobad {i, i + 1} hsub (card_pair (by omega)))
            · exact hgt
          have hinj := strictAntiOn_Ico_of_step hstep
          calc b - a = #(Ico a b) := (Nat.card_Ico a b).symm
            _ = #((Ico a b).image δ) := (card_image_of_injOn hinj).symm
            _ ≤ m' + 1 := hdist
        · by_cases heq : a = b
          · simp [heq]
          · have hab_lt : a < b := by omega
            have hℓ3 : 3 ≤ ℓ := by omega
            obtain ⟨p, ⟨hp_mem, hp_eq⟩, hp_uniq⟩ :=
              Pi.existsUnique_mem_Ico_firstDiff_eq_inf' hα hab_lt hbt
            dsimp only at hp_eq hp_uniq
            have hp_ab := mem_Ico.mp hp_mem
            have hp_t : p < t := by omega
            have hp_lt_q : ∀ q ∈ Ico a b, q ≠ p → δ p < δ q := by
              intro q hq hqp
              have hq_t : q < t := lt_of_lt_of_le (mem_Ico.mp hq).2 hbt
              have hp_fd : Pi.firstDiff (hα (Fin.mk_lt_mk.mpr (Nat.lt_succ_self p) :
                  (⟨p, by omega⟩ : Fin (t + 1)) < ⟨p + 1, by omega⟩)).ne = δ p := hδ_eq hp_t _
              have hq_fd : Pi.firstDiff (hα (Fin.mk_lt_mk.mpr (Nat.lt_succ_self q) :
                  (⟨q, by omega⟩ : Fin (t + 1)) < ⟨q + 1, by omega⟩)).ne = δ q := hδ_eq hq_t _
              have hle : δ p ≤ δ q := by
                rw [← hp_fd, hp_eq, ← hq_fd]
                exact inf'_le _ (mem_attach _ ⟨q, hq⟩)
              have hne : δ q ≠ δ p := by
                intro heq_pq
                apply hqp
                refine hp_uniq q ⟨hq, ?_⟩
                rw [hq_fd, heq_pq, ← hp_fd, hp_eq]
              exact lt_of_le_of_ne hle hne.symm
            have hcard_erase : ∀ S : Finset ℕ, S ⊆ Ico a b →
                (∀ q ∈ S, q ≠ p) → #(S.image δ) ≤ m' := by
              intro S hS hSne
              have hsub : S.image δ ⊆ ((Ico a b).image δ).erase (δ p) := by
                intro x hx
                rcases mem_image.mp hx with ⟨q, hqS, rfl⟩
                exact mem_erase.mpr
                  ⟨(hp_lt_q q (hS hqS) (hSne q hqS)).ne', mem_image_of_mem δ (hS hqS)⟩
              have hp_img : δ p ∈ (Ico a b).image δ := mem_image_of_mem δ hp_mem
              have h1 := (card_le_card hsub).trans_eq (card_erase_of_mem hp_img)
              omega
            have hleft : p - a ≤ m' ^ (ℓ - 1) := by
              refine ihm ℓ a p (by omega) hℓ hp_ab.1 (by omega)
                (hcard_erase (Ico a p) (Ico_subset_Ico le_rfl hp_ab.2.le)
                  (fun q hq ↦ (mem_Ico.mp hq).2.ne))
                (fun J hJ hJc ↦ hnobad J (hJ.trans (Ico_subset_Ico le_rfl hp_ab.2.le)) hJc)
            have hright : b - (p + 1) ≤ m' ^ (ℓ - 2) := by
              have hno_bad_right :
                  ∀ J : Finset ℕ, J ⊆ Ico (p + 1) b → #J = ℓ - 1 → ¬ IsBadSubseq G δ J := by
                intro J hJ hJc hbad
                have hpJ : p ∉ J := fun hp_in ↦ by have := (mem_Ico.mp (hJ hp_in)).1; omega
                have hJ_ab : insert p J ⊆ Ico a b := by
                  intro x hx
                  rcases mem_insert.mp hx with rfl | hxJ
                  · exact hp_mem
                  · have hx' := mem_Ico.mp (hJ hxJ)
                    exact mem_Ico.mpr ⟨by omega, hx'.2⟩
                have hJ_card : #(insert p J) = ℓ := by
                  rw [card_insert_of_notMem hpJ, hJc]
                  omega
                have hno_adj_pk : ∀ k ∈ J, ¬ G.Adj (δ p) (δ k) := by
                  intro k hkJ hadj
                  have hk_ab := mem_Ico.mp (hJ hkJ)
                  have hpk : p < k := by omega
                  have hkt : k < t := by omega
                  have h01 : α ⟨p, by omega⟩ < α ⟨k, by omega⟩ :=
                    hα (Fin.mk_lt_mk.mpr hpk)
                  have h12 : α ⟨k, by omega⟩ < α ⟨k + 1, by omega⟩ :=
                    hα (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
                  have hnot_edge := hind hpk (Nat.lt_succ_self k) (by omega)
                  have hfd_pk : Pi.firstDiff h01.ne = δ p := by
                    rw [Pi.firstDiff_strictMono_eq_inf' hα hpk (by omega : k ≤ t)]
                    refine le_antisymm ?_ ?_
                    · exact (inf'_le _ (mem_attach _ ⟨p, mem_Ico.mpr ⟨le_rfl, hpk⟩⟩)).trans_eq
                        (hδ_eq hp_t _)
                    · refine le_inf' _ _ fun ⟨s, hs⟩ _ ↦ ?_
                      have hs_ab : s ∈ Ico a b :=
                        mem_Ico.mpr ⟨by have := (mem_Ico.mp hs).1; omega,
                          by have := (mem_Ico.mp hs).2; omega⟩
                      have hs_t : s < t := lt_of_lt_of_le (mem_Ico.mp hs_ab).2 hbt
                      rw [hδ_eq hs_t _]
                      by_cases hsp : s = p
                      · subst hsp; exact le_rfl
                      · exact (hp_lt_q s hs_ab hsp).le
                  have hfd_k1 : Pi.firstDiff h12.ne = δ k := (hδ k hkt).symm
                  have hedge : ({α ⟨p, by omega⟩, α ⟨k, by omega⟩, α ⟨k + 1, by omega⟩} :
                      Finset (Lex (I → Fin 2))) ∈ (stepUpGraph G).edges := by
                    rw [mem_stepUpGraph_triple_iff h01 h12, hfd_pk, hfd_k1]
                    exact ⟨hp_lt_q k (mem_Ico.mpr ⟨by omega, hk_ab.2⟩) hpk.ne', hadj⟩
                  exact hnot_edge hedge
                have hbad_ins : IsBadSubseq G δ (insert p J) := by
                  refine ⟨fun u v hu hv huv ↦ ?_, fun u v hu hv huv ↦ ?_⟩
                  · rcases mem_insert.mp hu with rfl | huJ <;>
                      rcases mem_insert.mp hv with rfl | hvJ
                    · exact absurd rfl huv.ne
                    · exact hp_lt_q v (hJ_ab (mem_insert_of_mem hvJ)) huv.ne'
                    · have := (mem_Ico.mp (hJ huJ)).1; omega
                    · exact hbad.1 huJ hvJ huv
                  · rcases mem_insert.mp hu with rfl | huJ <;>
                      rcases mem_insert.mp hv with rfl | hvJ
                    · exact absurd rfl huv
                    · exact hno_adj_pk v hvJ
                    · exact fun hadj ↦ hno_adj_pk u huJ hadj.symm
                    · exact hbad.2 huJ hvJ huv
                exact hnobad (insert p J) hJ_ab hJ_card hbad_ins
              have hrec := ihm (ℓ - 1) (p + 1) b (by omega) (by omega) hp_ab.2 hbt
                (hcard_erase (Ico (p + 1) b) (Ico_subset_Ico (by omega) le_rfl)
                  (fun q hq ↦ by have := (mem_Ico.mp hq).1; omega))
                hno_bad_right
              simpa only [show ℓ - 1 - 1 = ℓ - 2 by omega] using hrec
            have harith := step_arith m' (ℓ - 2) (by omega)
            have hexp1 : ℓ - 2 + 1 = ℓ - 1 := by omega
            rw [hexp1] at harith
            omega

/-- Upper bound on the strong independence number of the step-up hypergraph:
`(stepUpGraph G).indepNum ≤ (Fintype.card I) ^ G.indepNum + 1`. -/
theorem indepNum_stepUpGraph_le (G : SimpleGraph I) :
    (stepUpGraph G).indepNum ≤ (Fintype.card I) ^ G.indepNum + 1 := by
  refine indepNum_le_iff.mpr fun S hS ↦ ?_
  by_cases hle : #S ≤ 1
  · omega
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, #S = t + 1 := ⟨#S - 1, by omega⟩
    have ht1 : 1 ≤ t := by omega
    let α := S.orderEmbOfFin ht
    have h01 : α ⟨0, by omega⟩ < α ⟨1, by omega⟩ :=
      α.strictMono (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
    let δ₀ : I := Pi.firstDiff h01.ne
    let δ : ℕ → I := fun i ↦
      if hi : i < t then
        Pi.firstDiff (α.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i) :
          (⟨i, by omega⟩ : Fin (t + 1)) < ⟨i + 1, by omega⟩)).ne
      else δ₀
    have hδ : ∀ (i : ℕ) (hi : i < t),
        δ i = Pi.firstDiff (α.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i) :
          (⟨i, by omega⟩ : Fin (t + 1)) < ⟨i + 1, by omega⟩)).ne := fun i hi ↦ by
      simp only [δ, hi, ↓reduceDIte]
    have hind : ∀ ⦃i j k : ℕ⦄, (hij : i < j) → (hjk : j < k) → (hk : k ≤ t) →
        ({α ⟨i, by omega⟩, α ⟨j, by omega⟩, α ⟨k, by omega⟩} :
          Finset (Lex (I → Fin 2))) ∉ (stepUpGraph G).edges := by
      intro i j k hij hjk hk hedge
      have hsub : ({α ⟨i, by omega⟩, α ⟨j, by omega⟩, α ⟨k, by omega⟩} :
          Finset (Lex (I → Fin 2))) ⊆ S := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact orderEmbOfFin_mem S ht _
      exact isStrongIndep_iff.mp hS _ hedge hsub
    have hdist : #((Ico 0 t).image δ) ≤ Fintype.card I := card_le_univ _
    have hN1 : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨δ₀⟩
    have hnobad : ∀ J : Finset ℕ, J ⊆ Ico 0 t → #J = G.indepNum + 1 → ¬ IsBadSubseq G δ J := by
      intro J _ hJc hbad
      have hinj : Set.InjOn δ J := fun i hi j hj heq ↦ by
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact absurd heq (hbad.1 hi hj hij).ne
        · rfl
        · exact absurd heq (hbad.1 hj hi hji).ne'
      have hindep_G : G.IsIndepSet (J.image δ : Set I) := by
        intro x hx y hy hxy
        simp only [mem_coe, mem_image] at hx hy
        rcases hx with ⟨i, hi, rfl⟩
        rcases hy with ⟨j, hj, rfl⟩
        have hij : i ≠ j := fun heq ↦ hxy (congrArg δ heq)
        exact hbad.2 hi hj hij
      have hcard_img : #(J.image δ) = G.indepNum + 1 := by
        rw [card_image_of_injOn hinj, hJc]
      have hle_G := hindep_G.card_le_indepNum
      omega
    have hbound := interval_card_le_pow_of_no_bad α.strictMono hδ hind
      (Fintype.card I) (G.indepNum + 1) 0 t hN1 (by omega) (Nat.zero_le t) le_rfl hdist hnobad
    simp only [Nat.sub_zero, Nat.add_sub_cancel] at hbound
    omega

end IndepBound

section Witnesses

private def b00 : Lex (Fin 2 → Fin 2) := toLex (fun _ ↦ 0)
private def b01 : Lex (Fin 2 → Fin 2) := toLex (fun i ↦ if i = 0 then 0 else 1)
private def b10 : Lex (Fin 2 → Fin 2) := toLex (fun i ↦ if i = 0 then 1 else 0)
private def b11 : Lex (Fin 2 → Fin 2) := toLex (fun _ ↦ 1)

private lemma lt_b00_b01 : b00 < b01 :=
  ⟨1, fun j hj ↦ by fin_cases j <;> [simp [b00, b01]; exact absurd hj (lt_irrefl 1)], by decide⟩

private lemma lt_b01_b10 : b01 < b10 :=
  ⟨0, fun _ hj ↦ absurd hj (Fin.not_lt_zero _), by decide⟩

private lemma lt_b10_b11 : b10 < b11 :=
  ⟨1, fun j hj ↦ by fin_cases j <;> [simp [b10, b11]; exact absurd hj (lt_irrefl 1)], by decide⟩

private lemma lt_b00_b10 : b00 < b10 := lt_b00_b01.trans lt_b01_b10

private lemma firstDiff_b00_b01 : Pi.firstDiff lt_b00_b01.ne = 1 := by
  rw [Pi.firstDiff_eq_iff]
  refine ⟨fun j hj ↦ ?_, by decide⟩
  fin_cases j <;> simp_all [b00, b01]

private lemma firstDiff_b01_b10 : Pi.firstDiff lt_b01_b10.ne = 0 := by
  rw [Pi.firstDiff_eq_iff]
  exact ⟨fun _ hj ↦ absurd hj (Fin.not_lt_zero _), by decide⟩

private lemma firstDiff_b00_b10 : Pi.firstDiff lt_b00_b10.ne = 0 := by
  rw [Pi.firstDiff_eq_iff]
  exact ⟨fun _ hj ↦ absurd hj (Fin.not_lt_zero _), by decide⟩

private lemma firstDiff_b10_b11 : Pi.firstDiff lt_b10_b11.ne = 1 := by
  rw [Pi.firstDiff_eq_iff]
  refine ⟨fun j hj ↦ ?_, by decide⟩
  fin_cases j <;> simp_all [b10, b11]

/-- Concrete non-vacuity witness on `⊤ : SimpleGraph (Fin 2)`: exhibits an explicit hyperedge, an
explicit non-edge triple, exact clique number `3`, and exact strong independence number `3`
matching both upper bounds. -/
theorem exists_nontrivial_stepUpGraph_witnesses :
    let G : SimpleGraph (Fin 2) := ⊤
    let H := stepUpGraph G
    (∃ α β γ : Lex (Fin 2 → Fin 2), α < β ∧ β < γ ∧
        ({α, β, γ} : Finset (Lex (Fin 2 → Fin 2))) ∈ H.edges) ∧
      (∃ α β γ : Lex (Fin 2 → Fin 2), α < β ∧ β < γ ∧
        ({α, β, γ} : Finset (Lex (Fin 2 → Fin 2))) ∉ H.edges) ∧
      H.cliqueNum = 3 ∧
      H.indepNum = 3 ∧
      (Fintype.card (Fin 2)) ^ G.indepNum + 1 = 3 := by
  intro G H
  have hedge : ({b00, b10, b11} : Finset (Lex (Fin 2 → Fin 2))) ∈ H.edges := by
    rw [mem_stepUpGraph_triple_iff lt_b00_b10 lt_b10_b11, firstDiff_b00_b10, firstDiff_b10_b11]
    exact ⟨by decide, by decide⟩
  have hnonedge : ({b00, b01, b10} : Finset (Lex (Fin 2 → Fin 2))) ∉ H.edges := by
    rw [mem_stepUpGraph_triple_iff lt_b00_b01 lt_b01_b10, firstDiff_b00_b01, firstDiff_b01_b10]
    exact fun ⟨hlt, _⟩ ↦ absurd hlt (by decide)
  have hclique : H.cliqueNum = 3 := by
    dsimp only [H, G]
    rw [cliqueNum_stepUpGraph, SimpleGraph.cliqueNum_top, Nat.card_fin]
  have hG_indep : G.indepNum = 1 := by
    refine le_antisymm ?_ ?_
    · by_contra! hgt
      obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
      have hs2 : 2 ≤ #s := by rw [hs.card_eq]; omega
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < #s)
      exact hs.isIndepSet hx hy hxy hxy
    · have hs1 : G.IsIndepSet ({0} : Finset (Fin 2)) := by
        intro x hx y hy hxy
        simp only [coe_singleton, Set.mem_singleton_iff] at hx hy
        exact absurd (hx.trans hy.symm) hxy
      simpa using hs1.card_le_indepNum
  have hcard_S : #({b00, b01, b10} : Finset (Lex (Fin 2 → Fin 2))) = 3 := by
    rw [card_insert_of_notMem, card_pair lt_b01_b10.ne]
    simp only [mem_insert, mem_singleton]
    rintro (heq | heq)
    · exact lt_b00_b01.ne heq
    · exact lt_b00_b10.ne heq
  have hS_indep : H.IsStrongIndep ({b00, b01, b10} : Finset (Lex (Fin 2 → Fin 2))) := by
    rw [isStrongIndep_iff]
    intro e he hsub
    have he_eq : e = {b00, b01, b10} :=
      eq_of_subset_of_card_le hsub (by rw [H.edge_card e he, hcard_S])
    exact hnonedge (he_eq ▸ he)
  have hindep : H.indepNum = 3 := by
    refine le_antisymm ?_ ?_
    · have hle := indepNum_stepUpGraph_le G
      rw [Fintype.card_fin, hG_indep] at hle
      exact hle
    · calc 3 = #({b00, b01, b10} : Finset (Lex (Fin 2 → Fin 2))) := hcard_S.symm
        _ ≤ H.indepNum := hS_indep.card_le_indepNum
  refine ⟨⟨b00, b10, b11, lt_b00_b10, lt_b10_b11, hedge⟩,
    ⟨b00, b01, b10, lt_b00_b01, lt_b01_b10, hnonedge⟩, hclique, hindep, ?_⟩
  rw [Fintype.card_fin, hG_indep]
  decide

end Witnesses

end Papers.arxiv_2208_01010
