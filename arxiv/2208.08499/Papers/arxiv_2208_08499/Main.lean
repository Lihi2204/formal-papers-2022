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
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeCriticalStability
import PaperLib.Combinatorics.ExtremalGraphTheory.TuranStability
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Positivity
import Papers.arxiv_2208_08499.Partite
import Papers.arxiv_2208_08499.Rebalance
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Main Theorems: Every Graph Is Eventually Turán-Good (`arXiv:2208.08499`, Sections 1 & 3)

This module formalizes Sections 1 and 3 of *Every graph is eventually Turán-good*
(`arXiv:2208.08499`), proving the Gerbner–Palmer conjecture that every nonempty finite simple graph
`H` is `K_{r+1}`-Turán-good for all `r ≥ 300 * v(H)^9` via the injective-homomorphism inequality
`inj(H, G) ≤ inj(H, T_r(n))` for all `n`-vertex `K_{r+1}`-free graphs `G`, together with Füredi's
sharp Turán stability theorem in the `Free` interface and Section 1 recalls of Turán-goodness
and the Erdős–Stone–Simonovits theorems.

## Main declarations

* `Papers.arxiv_2208_08499.IsTuranGood`: definition of `F`-Turán-good graphs (Section 1).
* `Papers.arxiv_2208_08499.erdos_stone_simonovits_isLittleO_sq`,
  `Papers.arxiv_2208_08499.erdos_stone_simonovits`: Erdős–Stone–Simonovits asymptotic theorems
  (Theorem 1.1).
* `Papers.arxiv_2208_08499.furedi_stability`,
  `Papers.arxiv_2208_08499.furedi_stability_maximal`: Füredi's sharp Turán stability theorem.
* `Papers.arxiv_2208_08499.labelledCopyCount_le_labelledCopyCount_turanGraph`: main technical
  result: `inj(H, G) ≤ inj(H, T_r(n))` whenever `300 * v(H)^9 ≤ r` and `G`
  is `K_{r+1}`-free.
* `Papers.arxiv_2208_08499.copyCount_le_copyCount_turanGraph`,
  `Papers.arxiv_2208_08499.generalizedExtremalNumber_eq_copyCount_turanGraph`: exact unlabelled
  copy-count bound and `ex(n, H, K_{r+1}) = N(H, T_r(n))` for every `n : ℕ`.
* `Papers.arxiv_2208_08499.isTuranGood_turanGraph`: main theorem (Theorem 1.2):
  every nonempty finite graph `H` is `K_{r+1}`-Turán-good for all `r ≥ 300 * v(H)^9`.
* `Papers.arxiv_2208_08499.gerbner_palmer_conjecture`: confirmation of the Gerbner–Palmer
  conjecture for all finite simple graphs `H`.
* `Papers.arxiv_2208_08499.rebalance_and_partite_joint_witness`,
  `Papers.arxiv_2208_08499.main_theorem_joint_witness`: joint intended-domain non-vacuity
  witnesses.

## Source correspondence

Corresponds to `turangood.tex` (`arXiv:2208.08499v2`, Sections 1 and 3):
* Section 1 (`F`-Turán-good definition): `Papers.arxiv_2208_08499.IsTuranGood`
  (recalling `SimpleGraph.IsTuranGood`).
* Lines 79–82 (Theorem 1.1): `Papers.arxiv_2208_08499.erdos_stone_simonovits`,
  `Papers.arxiv_2208_08499.erdos_stone_simonovits_isLittleO_sq`
  (recalling `SimpleGraph.erdos_stone_simonovits` and
  `SimpleGraph.erdos_stone_simonovits_isLittleO_sq`).
* Lines 92–94 (Theorem 1.2, `thm:main1`): `Papers.arxiv_2208_08499.isTuranGood_turanGraph`,
  `Papers.arxiv_2208_08499.gerbner_palmer_conjecture`.
* Lines 111–117 (Theorem 1.3, `thm:main2`):
  `Papers.arxiv_2208_08499.labelledCopyCount_le_labelledCopyCount_turanGraph`,
  `Papers.arxiv_2208_08499.copyCount_le_copyCount_turanGraph`,
  `Papers.arxiv_2208_08499.generalizedExtremalNumber_eq_copyCount_turanGraph`.
* Lines 126–130 (Theorem 1.4, `thm:Furedi`): `Papers.arxiv_2208_08499.furedi_stability`,
  `Papers.arxiv_2208_08499.furedi_stability_maximal`.

## Source notes

See `README.md` (`## Formalization Notes`) and `Papers/arxiv_2208_08499/Errata.lean` for
Theorem 1.1 at `k = 2` and the `[Nonempty W]` (`v(H) ≥ 1`) convention in Theorem 1.2.
-/

public section

namespace Papers.arxiv_2208_08499

open Asymptotics Filter Finset SimpleGraph

/-! ### 0. Section 1 Recalls: Turán-Goodness and Erdős–Stone–Simonovits -/

/-- A simple graph `H` is **$F$-Turán-good** if `F` has finite positive chromatic number `k + 1`
and for all sufficiently large `n`, `generalizedExtremalNumber n H F` equals the number of
unlabelled copies of `H` in `turanGraph n k` (recalled from `SimpleGraph.IsTuranGood`). -/
abbrev IsTuranGood {W U : Type*} (H : SimpleGraph W) (F : SimpleGraph U) : Prop :=
  SimpleGraph.IsTuranGood H F

/-- **Erdős–Stone–Simonovits theorem (quadratic error form).** For every finite simple graph `H`
with `H.chromaticNumber = k` (`2 ≤ k`),
`ex(n, K₂, H) - e(T_{n, k - 1}) = o(n²)` as `n → ∞`
(recalled from `SimpleGraph.erdos_stone_simonovits_isLittleO_sq`). -/
theorem erdos_stone_simonovits_isLittleO_sq {W : Type*} [Finite W]
    (H : SimpleGraph W) {k : ℕ} (hk : 2 ≤ k) (hχ : H.chromaticNumber = (k : ℕ)) :
    (fun n : ℕ ↦ (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 2)) H : ℝ) -
        ((turanGraph n (k - 1)).edgeFinset.card : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
  SimpleGraph.erdos_stone_simonovits_isLittleO_sq H hk hχ

/-- **Erdős–Stone–Simonovits theorem (multiplicative form for non-bipartite graphs).** For every
finite simple graph `H` with `H.chromaticNumber = k` (`3 ≤ k`),
`ex(n, K₂, H) - e(T_{n, k - 1}) = o(e(T_{n, k - 1}))` as `n → ∞`, i.e.,
`ex(n, K₂, H) = (1 + o(1)) e(T_{n, k - 1})`
(recalled from `SimpleGraph.erdos_stone_simonovits`). -/
theorem erdos_stone_simonovits {W : Type*} [Finite W]
    (H : SimpleGraph W) {k : ℕ} (hk : 3 ≤ k) (hχ : H.chromaticNumber = (k : ℕ)) :
    (fun n : ℕ ↦ (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 2)) H : ℝ) -
        ((turanGraph n (k - 1)).edgeFinset.card : ℝ)) =o[atTop]
      (fun n : ℕ ↦ ((turanGraph n (k - 1)).edgeFinset.card : ℝ)) :=
  SimpleGraph.erdos_stone_simonovits H hk hχ

/-! ### 1. Füredi Stability in the `Free` Interface -/

/-- **Füredi's sharp Turán stability theorem.** Every `n`-vertex `K_{r+1}`-free finite simple
graph `G` contains an `r`-colorable spanning subgraph `G₀ ≤ G` with
`e(G) - e(G₀) ≤ e(T_r(n)) - e(G)`. -/
theorem furedi_stability {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    (hfree : (⊤ : SimpleGraph (Fin (r + 1))).Free G) :
    ∃ (G₀ : SimpleGraph V) (_ : DecidableRel G₀.Adj),
      G₀ ≤ G ∧ G₀.Colorable r ∧
      G.edgeFinset.card - G₀.edgeFinset.card ≤
        (turanGraph (Fintype.card V) r).edgeFinset.card - G.edgeFinset.card := by
  have hcf : G.CliqueFree (r + 1) := by
    rw [← Fintype.card_fin (r + 1), cliqueFree_card_iff_free_top]
    exact hfree
  exact exists_colorable_subgraph_furedi G r hcf

/-- **Maximal `r`-partite Füredi stability.** Every `n`-vertex `K_{r+1}`-free finite graph `G`
admits an `r`-coloring `c : G₀.Coloring (Fin r)` on a spanning subgraph `G₀ ≤ G` containing all
cross-color edges of `G` with `e(G) - e(G₀) ≤ e(T_r(n)) - e(G)`. -/
theorem furedi_stability_maximal {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    (hfree : (⊤ : SimpleGraph (Fin (r + 1))).Free G) :
    ∃ (G₀ : SimpleGraph V) (_ : DecidableRel G₀.Adj) (c : G₀.Coloring (Fin r)),
      G₀ ≤ G ∧
      (∀ ⦃u v : V⦄, G.Adj u v → ¬ G₀.Adj u v → c u = c v) ∧
      G.edgeFinset.card - G₀.edgeFinset.card ≤
        (turanGraph (Fintype.card V) r).edgeFinset.card - G.edgeFinset.card := by
  have hcf : G.CliqueFree (r + 1) := by
    rw [← Fintype.card_fin (r + 1), cliqueFree_card_iff_free_top]
    exact hfree
  exact exists_maximal_colorable_subgraph_furedi G r hcf

/-! ### 2. Counting Helpers for Section 3 -/

/-- Number of copies of `H` in `G` whose image contains vertex `v`. -/
private noncomputable def copiesContaining {W V : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) (v : V) : ℕ :=
  Nat.card {φ : H.Copy G // ∃ w : W, φ w = v}

private lemma card_copy_eq_labelledCopyCount {W V : Type*} [Fintype W] [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) :
    Nat.card (H.Copy G) = G.labelledCopyCount H := by
  rw [← card_injective_hom_eq_labelledCopyCount]
  exact Nat.card_congr
    { toFun := fun φ ↦ ⟨φ.1, φ.2⟩
      invFun := fun φ ↦ ⟨φ.1, φ.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma sum_copiesContaining_eq {W V : Type*} [Fintype W] [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    ∑ v : V, copiesContaining G H v = Fintype.card W * G.labelledCopyCount H := by
  classical
  have hfin (v : V) : Finite {φ : H.Copy G // ∃ w : W, φ w = v} :=
    Finite.of_injective (fun ψ ↦ (⇑ψ.1 : W → V))
      (fun ψ₁ ψ₂ h ↦ Subtype.ext (Copy.ext (congrFun h)))
  let e : (Σ v : V, {φ : H.Copy G // ∃ w : W, φ w = v}) ≃ H.Copy G × W :=
    { toFun := fun ⟨_v, φ⟩ ↦ (φ.1, Classical.choose φ.2)
      invFun := fun ⟨φ, w⟩ ↦ ⟨φ w, ⟨φ, ⟨w, rfl⟩⟩⟩
      left_inv := fun ⟨v, ⟨φ, h⟩⟩ ↦ by
        dsimp only
        have hw : φ (Classical.choose h) = v := Classical.choose_spec h
        generalize Classical.choose h = w at hw ⊢
        subst hw
        rfl
      right_inv := fun ⟨φ, w⟩ ↦ by
        have hw : φ (Classical.choose (⟨w, rfl⟩ : ∃ w', φ w' = φ w)) = φ w :=
          Classical.choose_spec (⟨w, rfl⟩ : ∃ w', φ w' = φ w)
        exact Prod.ext rfl (φ.injective hw) }
  calc ∑ v : V, copiesContaining G H v
      = Nat.card (Σ v : V, {φ : H.Copy G // ∃ w : W, φ w = v}) := (Nat.card_sigma).symm
    _ = Nat.card (H.Copy G × W) := Nat.card_congr e
    _ = Fintype.card W * G.labelledCopyCount H := by
        rw [Nat.card_prod, card_copy_eq_labelledCopyCount, Nat.card_eq_fintype_card, mul_comm]

private lemma copiesContaining_add_nonNbr_le {W V : Type*} [Fintype W] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} {u u' : W}
    (huu' : H.Adj u u') (v : V) :
    copiesContaining G H v + (Fintype.card V - G.degree v) *
        Fintype.card V ^ (Fintype.card W - 2) ≤
      Fintype.card W * Fintype.card V ^ (Fintype.card W - 1) := by
  classical
  have hne : u ≠ u' := H.ne_of_adj huu'
  let AllMaps := {ψ : W → V // ∃ w : W, ψ w = v}
  have hAll_le : Nat.card AllMaps ≤ Fintype.card W * Fintype.card V ^ (Fintype.card W - 1) := by
    let toSig (ψ : AllMaps) : Σ w : W, {f : W → V // f w = v} :=
      ⟨Classical.choose ψ.2, ψ.1, Classical.choose_spec ψ.2⟩
    have hinj : Function.Injective toSig := fun ψ₁ ψ₂ hEq ↦ by
      have hf : ψ₁.1 = ψ₂.1 :=
        congrArg (fun p : Σ w : W, {f : W → V // f w = v} ↦ p.2.1) hEq
      exact Subtype.ext hf
    have hfib (w : W) :
        Nat.card {f : W → V // f w = v} = Fintype.card V ^ (Fintype.card W - 1) := by
      let eqF : {f : W → V // f w = v} ≃ (↥(Finset.univ.erase w) → V) :=
        { toFun := fun f x ↦ f.1 x.1
          invFun := fun g ↦
            ⟨fun x ↦ if hx : x = w then v
                else g ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩,
              by simp⟩
          left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| funext fun x ↦ by
            by_cases hx : x = w <;> simp [hx, hf]
          right_inv := fun g ↦ funext fun x ↦ by
            have hx : x.1 ≠ w := (Finset.mem_erase.mp x.2).1
            simp [hx] }
      rw [Nat.card_congr eqF, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
    calc Nat.card AllMaps
        ≤ Nat.card (Σ w : W, {f : W → V // f w = v}) := Nat.card_le_card_of_injective toSig hinj
      _ = ∑ w : W, Nat.card {f : W → V // f w = v} := Nat.card_sigma
      _ = Fintype.card W * Fintype.card V ^ (Fintype.card W - 1) := by
          simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  let BadMaps := {ψ : W → V // ψ u = v ∧ ¬ G.Adj v (ψ u')}
  have hBad_eq : Nat.card BadMaps =
      (Fintype.card V - G.degree v) * Fintype.card V ^ (Fintype.card W - 2) := by
    let NonNbr := {x : V // ¬ G.Adj v x}
    have hNon_card : Fintype.card NonNbr = Fintype.card V - G.degree v := by
      rw [← card_neighborFinset_eq_degree, Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun x : V ↦ ¬ G.Adj v x) =
          Finset.univ \ G.neighborFinset v := by
        ext x; simp [mem_neighborFinset]
      rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    let eqB : BadMaps ≃ NonNbr × (↥(Finset.univ \ ({u, u'} : Finset W)) → V) :=
      { toFun := fun ψ ↦ (⟨ψ.1 u', ψ.2.2⟩, fun x ↦ ψ.1 x.1)
        invFun := fun ⟨x, g⟩ ↦
          ⟨fun w ↦ if hw : w = u then v else if hw' : w = u' then x.1
              else g ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hw, hw']⟩⟩,
           by simp, by simp [hne.symm, x.2]⟩
        left_inv := fun ⟨ψ, h1, h2⟩ ↦ Subtype.ext <| funext fun w ↦ by
          by_cases hwu : w = u
          · subst hwu; simp [h1]
          · by_cases hwu' : w = u'
            · subst hwu'; simp [hwu]
            · simp [hwu, hwu']
        right_inv := fun ⟨x, g⟩ ↦ Prod.ext (Subtype.ext (by simp [hne.symm])) (funext fun w ↦ by
          have hw : w.1 ≠ u ∧ w.1 ≠ u' := by
            have hm := (Finset.mem_sdiff.mp w.2).2
            simpa using hm
          simp [hw.1, hw.2]) }
    rw [Nat.card_congr eqB, Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hNon_card,
      Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_pair hne]
  let toAll : {φ : H.Copy G // ∃ w : W, φ w = v} ⊕ BadMaps → AllMaps :=
    Sum.elim (fun φ ↦ ⟨⇑φ.1, φ.2⟩) (fun ψ ↦ ⟨ψ.1, ⟨u, ψ.2.1⟩⟩)
  have htoAll_inj : Function.Injective toAll := by
    rintro (φ₁ | ψ₁) (φ₂ | ψ₂) hEq
    · congr 1; apply Subtype.ext; apply Copy.ext; intro w
      exact congrFun (congrArg Subtype.val hEq) w
    · exfalso
      have hu1 : φ₁.1 u = ψ₂.1 u := congrFun (congrArg Subtype.val hEq) u
      have hu1' : φ₁.1 u' = ψ₂.1 u' := congrFun (congrArg Subtype.val hEq) u'
      have hadj : G.Adj (φ₁.1 u) (φ₁.1 u') := φ₁.1.toHom.map_adj huu'
      rw [hu1, hu1', ψ₂.2.1] at hadj
      exact ψ₂.2.2 hadj
    · exfalso
      have hu1 : ψ₁.1 u = φ₂.1 u := congrFun (congrArg Subtype.val hEq) u
      have hu1' : ψ₁.1 u' = φ₂.1 u' := congrFun (congrArg Subtype.val hEq) u'
      have hadj : G.Adj (φ₂.1 u) (φ₂.1 u') := φ₂.1.toHom.map_adj huu'
      rw [← hu1, ← hu1', ψ₁.2.1] at hadj
      exact ψ₁.2.2 hadj
    · congr 1; exact Subtype.ext (congrArg (fun x : AllMaps ↦ x.1) hEq)
  have hcard_le := Nat.card_le_card_of_injective toAll htoAll_inj
  rw [Nat.card_sum] at hcard_le
  rw [copiesContaining, ← hBad_eq]
  exact hcard_le.trans hAll_le

private lemma card_copy_pair_range_le {W V : Type*} [Fintype W] [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) {v₀ v : V} (hne : v₀ ≠ v) :
    Nat.card {φ : H.Copy G // (∃ w : W, φ w = v₀) ∧ (∃ w : W, φ w = v)} ≤
      Fintype.card W ^ 2 * Fintype.card V ^ (Fintype.card W - 2) := by
  classical
  let Pair := {φ : H.Copy G // (∃ w : W, φ w = v₀) ∧ (∃ w : W, φ w = v)}
  let Pairs := {p : W × W // p.1 ≠ p.2}
  have hcard_rest (p : Pairs) :
      Fintype.card ↥(Finset.univ \ ({p.1.1, p.1.2} : Finset W)) = Fintype.card W - 2 := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_pair p.2]
  let enum (p : Pairs) :
      Fin (Fintype.card W - 2) ≃ ↥(Finset.univ \ ({p.1.1, p.1.2} : Finset W)) :=
    (Fintype.equivFinOfCardEq (hcard_rest p)).symm
  let Target := Pairs × (Fin (Fintype.card W - 2) → V)
  let enc (φ : Pair) : Target :=
    let w₀ : W := Classical.choose φ.2.1
    let w₁ : W := Classical.choose φ.2.2
    have hw_ne : w₀ ≠ w₁ := fun h ↦ by
      have h0 : φ.1 w₀ = v₀ := Classical.choose_spec φ.2.1
      have h1 : φ.1 w₁ = v := Classical.choose_spec φ.2.2
      rw [h] at h0
      exact hne (h0.symm.trans h1)
    let p : Pairs := ⟨(w₀, w₁), hw_ne⟩
    (p, fun i ↦ φ.1 (enum p i).1)
  have hinj : Function.Injective enc := fun φ ψ hEq ↦ by
    have hp : (enc φ).1 = (enc ψ).1 := congrArg Prod.fst hEq
    have hR : (enc φ).2 = (enc ψ).2 := congrArg Prod.snd hEq
    let p := (enc φ).1
    have hw0_eq : Classical.choose φ.2.1 = Classical.choose ψ.2.1 := congrArg (fun q ↦ q.1.1) hp
    have hw1_eq : Classical.choose φ.2.2 = Classical.choose ψ.2.2 := congrArg (fun q ↦ q.1.2) hp
    apply Subtype.ext; apply Copy.ext; intro w
    by_cases h0 : w = p.1.1
    · subst h0
      have hφ0 : φ.1 p.1.1 = v₀ := Classical.choose_spec φ.2.1
      have hψ0 : ψ.1 p.1.1 = v₀ := by
        change ψ.1 (Classical.choose φ.2.1) = v₀
        rw [hw0_eq]; exact Classical.choose_spec ψ.2.1
      exact hφ0.trans hψ0.symm
    · by_cases h1 : w = p.1.2
      · subst h1
        have hφ1 : φ.1 p.1.2 = v := Classical.choose_spec φ.2.2
        have hψ1 : ψ.1 p.1.2 = v := by
          change ψ.1 (Classical.choose φ.2.2) = v
          rw [hw1_eq]; exact Classical.choose_spec ψ.2.2
        exact hφ1.trans hψ1.symm
      · have hmem : w ∈ Finset.univ \ ({p.1.1, p.1.2} : Finset W) := by simp [h0, h1]
        let i : Fin (Fintype.card W - 2) := (enum p).symm ⟨w, hmem⟩
        have hi : (enum p i).1 = w :=
          congrArg Subtype.val ((enum p).apply_symm_apply ⟨w, hmem⟩)
        have hRi := congrFun hR i
        change φ.1 (enum (enc φ).1 i).1 = ψ.1 (enum (enc ψ).1 i).1 at hRi
        rw [← hp] at hRi
        exact hi ▸ hRi
  have hle := Nat.card_le_card_of_injective enc hinj
  have hT : Nat.card Target = Fintype.card Pairs * Fintype.card V ^ (Fintype.card W - 2) := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hp_le : Fintype.card Pairs ≤ Fintype.card W ^ 2 := by
    calc Fintype.card Pairs ≤ Fintype.card (W × W) :=
          Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = Fintype.card W ^ 2 := by rw [Fintype.card_prod, sq]
  exact hle.trans (hT ▸ Nat.mul_le_mul_right _ hp_le)

private lemma copiesContaining_ge_sub_sq {W V : Type*} [Fintype W] [Fintype V]
    {r : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    (hmax : ∀ K : SimpleGraph V, (⊤ : SimpleGraph (Fin (r + 1))).Free K →
      K.labelledCopyCount H ≤ G.labelledCopyCount H)
    (hfree : (⊤ : SimpleGraph (Fin (r + 1))).Free G) (v₀ v : V) :
    copiesContaining G H v₀ ≤
      copiesContaining G H v + Fintype.card W ^ 2 * Fintype.card V ^ (Fintype.card W - 2) := by
  classical
  by_cases hEqv : v₀ = v
  · subst hEqv; exact Nat.le_add_right _ _
  let G' := G.replaceVertex v₀ v
  have hG'_free : (⊤ : SimpleGraph (Fin (r + 1))).Free G' := by
    rw [← cliqueFree_card_iff_free_top, Fintype.card_fin]
    have hcf : G.CliqueFree (r + 1) := by
      rw [← Fintype.card_fin (r + 1), cliqueFree_card_iff_free_top]; exact hfree
    exact hcf.replaceVertex v₀ v
  have hG'_le : G'.labelledCopyCount H ≤ G.labelledCopyCount H := hmax G' hG'_free
  let HitV := {φ : H.Copy G // ∃ w : W, φ w = v}
  let AvoidV := {φ : H.Copy G // ¬ ∃ w : W, φ w = v}
  let Hit0AvoidV := {φ : H.Copy G // (∃ w : W, φ w = v₀) ∧ ¬ ∃ w : W, φ w = v}
  have : Finite HitV := Finite.of_injective (fun ψ ↦ (⇑ψ.1 : W → V))
    (fun ψ₁ ψ₂ h ↦ Subtype.ext (Copy.ext (congrFun h)))
  have : Finite AvoidV := Finite.of_injective (fun ψ ↦ (⇑ψ.1 : W → V))
    (fun ψ₁ ψ₂ h ↦ Subtype.ext (Copy.ext (congrFun h)))
  have : Finite Hit0AvoidV := Finite.of_injective (fun ψ ↦ (⇑ψ.1 : W → V))
    (fun ψ₁ ψ₂ h ↦ Subtype.ext (Copy.ext (congrFun h)))
  have hG_part : G.labelledCopyCount H = Nat.card AvoidV + copiesContaining G H v := by
    let e : H.Copy G ≃ AvoidV ⊕ HitV :=
      { toFun := fun φ ↦ if h : ∃ w, φ w = v then .inr ⟨φ, h⟩ else .inl ⟨φ, h⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun φ ↦ by dsimp only; split_ifs <;> rfl
        right_inv := by
          rintro (⟨φ, h⟩ | ⟨φ, h⟩)
          · exact dite_eq_right h
          · exact dite_eq_left h }
    rw [← card_copy_eq_labelledCopyCount, Nat.card_congr e, Nat.card_sum, copiesContaining]
  have hHit0_split :
      copiesContaining G H v₀ ≤
        Nat.card Hit0AvoidV + Fintype.card W ^ 2 * Fintype.card V ^ (Fintype.card W - 2) := by
    let Pair := {φ : H.Copy G // (∃ w : W, φ w = v₀) ∧ (∃ w : W, φ w = v)}
    have : Finite Pair := Finite.of_injective (fun ψ ↦ (⇑ψ.1 : W → V))
      (fun ψ₁ ψ₂ h ↦ Subtype.ext (Copy.ext (congrFun h)))
    let e : {φ : H.Copy G // ∃ w : W, φ w = v₀} ≃ Hit0AvoidV ⊕ Pair :=
      { toFun := fun φ ↦ if h : ∃ w, φ.1 w = v then .inr ⟨φ.1, φ.2, h⟩ else .inl ⟨φ.1, φ.2, h⟩
        invFun := Sum.elim (fun φ ↦ ⟨φ.1, φ.2.1⟩) (fun φ ↦ ⟨φ.1, φ.2.1⟩)
        left_inv := fun ⟨φ, h⟩ ↦ by dsimp only; split_ifs <;> rfl
        right_inv := by
          rintro (⟨φ, h0, hv⟩ | ⟨φ, h0, hv⟩)
          · exact dite_eq_right hv
          · exact dite_eq_left hv }
    rw [copiesContaining, Nat.card_congr e, Nat.card_sum]
    exact Nat.add_le_add_left (card_copy_pair_range_le G H hEqv) _
  let sw := Equiv.swap v₀ v
  let mapAvoid (φ : AvoidV) : H.Copy G' :=
    { toHom :=
        { toFun := φ.1
          map_rel' := fun {x y} hxy ↦ by
            have hx : φ.1 x ≠ v := fun h ↦ φ.2 ⟨x, h⟩
            have hy : φ.1 y ≠ v := fun h ↦ φ.2 ⟨y, h⟩
            exact (G.adj_replaceVertex_iff_of_ne v₀ hx hy).mpr (φ.1.toHom.map_adj hxy) }
      injective' := φ.1.injective }
  let mapSwap (φ : Hit0AvoidV) : H.Copy G' :=
    { toHom :=
        { toFun := fun w ↦ sw (φ.1 w)
          map_rel' := fun {x y} hxy ↦ by
            have hadj : G.Adj (φ.1 x) (φ.1 y) := φ.1.toHom.map_adj hxy
            have hxn : φ.1 x ≠ v := fun h ↦ φ.2.2 ⟨x, h⟩
            have hyn : φ.1 y ≠ v := fun h ↦ φ.2.2 ⟨y, h⟩
            by_cases hx0 : φ.1 x = v₀ <;> by_cases hy0 : φ.1 y = v₀
            · exact absurd (hx0.trans hy0.symm) (G.ne_of_adj hadj)
            · have hsx : sw (φ.1 x) = v := by simp [sw, hx0]
              have hsy : sw (φ.1 y) = φ.1 y := Equiv.swap_apply_of_ne_of_ne hy0 hyn
              rw [hsx, hsy, G.adj_replaceVertex_iff_of_ne_right v₀ hyn]
              rw [hx0] at hadj
              exact hadj
            · have hsx : sw (φ.1 x) = φ.1 x := Equiv.swap_apply_of_ne_of_ne hx0 hxn
              have hsy : sw (φ.1 y) = v := by simp [sw, hy0]
              rw [hsx, hsy, adj_comm, G.adj_replaceVertex_iff_of_ne_right v₀ hxn]
              rw [hy0] at hadj
              exact hadj.symm
            · have hsx : sw (φ.1 x) = φ.1 x := Equiv.swap_apply_of_ne_of_ne hx0 hxn
              have hsy : sw (φ.1 y) = φ.1 y := Equiv.swap_apply_of_ne_of_ne hy0 hyn
              rw [hsx, hsy, G.adj_replaceVertex_iff_of_ne v₀ hxn hyn]
              exact hadj }
      injective' := sw.injective.comp φ.1.injective }
  let toG' : AvoidV ⊕ Hit0AvoidV → H.Copy G' := Sum.elim mapAvoid mapSwap
  have htoG'_inj : Function.Injective toG' := by
    rintro (φ₁ | φ₁) (φ₂ | φ₂) hEq
    · congr 1; apply Subtype.ext; apply Copy.ext; intro w
      exact congrArg (fun ψ : H.Copy G' ↦ ψ w) hEq
    · exfalso
      obtain ⟨w₀, hw₀⟩ := φ₂.2.1
      have h1 : (toG' (.inl φ₁)) w₀ ≠ v := fun h ↦ φ₁.2 ⟨w₀, h⟩
      have h2 : (toG' (.inr φ₂)) w₀ = v := by
        change sw (φ₂.1 w₀) = v; simp [sw, hw₀]
      exact h1 ((congrArg (fun ψ : H.Copy G' ↦ ψ w₀) hEq).trans h2)
    · exfalso
      obtain ⟨w₀, hw₀⟩ := φ₁.2.1
      have h1 : (toG' (.inr φ₁)) w₀ = v := by
        change sw (φ₁.1 w₀) = v; simp [sw, hw₀]
      have h2 : (toG' (.inl φ₂)) w₀ ≠ v := fun h ↦ φ₂.2 ⟨w₀, h⟩
      exact h2 ((congrArg (fun ψ : H.Copy G' ↦ ψ w₀) hEq).symm.trans h1)
    · congr 1; apply Subtype.ext; apply Copy.ext; intro w
      exact sw.injective (congrArg (fun ψ : H.Copy G' ↦ ψ w) hEq)
  have hG'_ge : Nat.card AvoidV + Nat.card Hit0AvoidV ≤ G'.labelledCopyCount H := by
    rw [← card_copy_eq_labelledCopyCount, ← Nat.card_sum]
    exact Nat.card_le_card_of_injective toG' htoG'_inj
  omega

private lemma copies_diff_le_of_le {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H ≠ ⊥)
    {G₁ G₀ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₀.Adj] (hle : G₁ ≤ G₀) :
    (G₀.labelledCopyCount H : ℝ) - (G₁.labelledCopyCount H : ℝ) ≤
      2 * (H.edgeFinset.card : ℝ) *
        ((G₀.edgeFinset.card : ℝ) - (G₁.edgeFinset.card : ℝ)) *
        (Fintype.card V : ℝ) ^ (Fintype.card W - 2) := by
  classical
  obtain ⟨u₀, v₀, hu₀v₀⟩ := ne_bot_iff_exists_adj.mp hH
  have hW2 : 2 ≤ Fintype.card W := by
    have hcard : ({u₀, v₀} : Finset W).card = 2 := Finset.card_pair (H.ne_of_adj hu₀v₀)
    exact hcard ▸ Finset.card_le_univ _
  let Diff := {φ : H.Copy G₀ // ∃ x y : W, H.Adj x y ∧ ¬ G₁.Adj (φ x) (φ y)}
  have : Finite Diff := Finite.of_injective (fun ψ ↦ (⇑ψ.1 : W → V))
    (fun ψ₁ ψ₂ h ↦ Subtype.ext (Copy.ext (congrFun h)))
  have : Finite (H.Copy G₁) := Finite.of_injective (fun ψ ↦ (⇑ψ : W → V))
    (fun ψ₁ ψ₂ h ↦ Copy.ext (congrFun h))
  have hG0_le : G₀.labelledCopyCount H ≤ G₁.labelledCopyCount H + Nat.card Diff := by
    let toSum (φ : H.Copy G₀) : H.Copy G₁ ⊕ Diff :=
      if h : ∀ x y : W, H.Adj x y → G₁.Adj (φ x) (φ y) then
        .inl ⟨⟨φ.1, fun {x y} hxy ↦ h x y hxy⟩, φ.injective⟩
      else
        .inr ⟨φ, by push Not at h; exact h⟩
    have hinj : Function.Injective toSum := fun φ₁ φ₂ hEq ↦ by
      by_cases h₁ : ∀ x y, H.Adj x y → G₁.Adj (φ₁ x) (φ₁ y) <;>
        by_cases h₂ : ∀ x y, H.Adj x y → G₁.Adj (φ₂ x) (φ₂ y)
      · dsimp only [toSum] at hEq
        rw [dite_eq_left h₁, dite_eq_left h₂, Sum.inl.injEq] at hEq
        exact Copy.ext fun w ↦ congrArg (fun ψ : H.Copy G₁ ↦ ψ w) hEq
      · dsimp only [toSum] at hEq
        rw [dite_eq_left h₁, dite_eq_right h₂] at hEq; exact absurd hEq (by simp)
      · dsimp only [toSum] at hEq
        rw [dite_eq_right h₁, dite_eq_left h₂] at hEq; exact absurd hEq (by simp)
      · dsimp only [toSum] at hEq
        rw [dite_eq_right h₁, dite_eq_right h₂, Sum.inr.injEq] at hEq
        exact congrArg Subtype.val hEq
    rw [← card_copy_eq_labelledCopyCount, ← card_copy_eq_labelledCopyCount, ← Nat.card_sum]
    exact Nat.card_le_card_of_injective toSum hinj
  let DiffEdges := ↥(G₀.edgeFinset \ G₁.edgeFinset)
  have hDiff_card_eq : Fintype.card DiffEdges = G₀.edgeFinset.card - G₁.edgeFinset.card := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (edgeFinset_mono hle)]
  have hrest_card (d : H.Dart) :
      Fintype.card ↥(Finset.univ \ ({d.fst, d.snd} : Finset W)) = Fintype.card W - 2 := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_pair d.adj.ne]
  let enum (d : H.Dart) :
      Fin (Fintype.card W - 2) ≃ ↥(Finset.univ \ ({d.fst, d.snd} : Finset W)) :=
    (Fintype.equivFinOfCardEq (hrest_card d)).symm
  let Target := H.Dart × DiffEdges × (Fin (Fintype.card W - 2) → V)
  let encAux (φ : Diff) :
      {p : Target // φ.1 p.1.fst = p.2.1.1.out.1 ∧ φ.1 p.1.snd = p.2.1.1.out.2} :=
    let x := Classical.choose φ.2
    let hx := Classical.choose_spec φ.2
    let y := Classical.choose hx
    let hxy : H.Adj x y ∧ ¬ G₁.Adj (φ.1 x) (φ.1 y) := Classical.choose_spec hx
    let f : Sym2 V := s(φ.1 x, φ.1 y)
    have hf_mem : f ∈ G₀.edgeFinset \ G₁.edgeFinset := by
      refine Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr (φ.1.toHom.map_adj hxy.1), fun h ↦ ?_⟩
      exact hxy.2 (mem_edgeFinset.mp h)
    let p : V × V := f.out
    have hp_mk : s(p.1, p.2) = f := f.out_eq
    have hd : {d : H.Dart // φ.1 d.fst = p.1 ∧ φ.1 d.snd = p.2} :=
      if h1 : p.1 = φ.1 x ∧ p.2 = φ.1 y then
        ⟨⟨(x, y), hxy.1⟩, h1.1.symm, h1.2.symm⟩
      else
        have h2 : p.1 = φ.1 y ∧ p.2 = φ.1 x := (Sym2.eq_iff.mp hp_mk).resolve_left h1
        ⟨⟨(y, x), hxy.1.symm⟩, h2.1.symm, h2.2.symm⟩
    ⟨(hd.1, ⟨f, hf_mem⟩, fun i ↦ φ.1 (enum hd.1 i).1), hd.2.1, hd.2.2⟩
  let enc (φ : Diff) : Target := (encAux φ).1
  have henc_inj : Function.Injective enc := fun φ ψ hEq ↦ by
    have hd : (enc φ).1 = (enc ψ).1 := congrArg Prod.fst hEq
    have hf : (enc φ).2.1 = (enc ψ).2.1 := congrArg (fun p : Target ↦ p.2.1) hEq
    have hR : (enc φ).2.2 = (enc ψ).2.2 := congrArg (fun p : Target ↦ p.2.2) hEq
    let d := (enc φ).1
    have hfst : φ.1 d.fst = ψ.1 d.fst := by
      have hφ_out : φ.1 (enc φ).1.fst = (enc φ).2.1.1.out.1 := (encAux φ).2.1
      have hψ_out : ψ.1 (enc ψ).1.fst = (enc ψ).2.1.1.out.1 := (encAux ψ).2.1
      rw [← hd] at hψ_out
      exact hφ_out.trans ((congrArg (fun x : DiffEdges ↦ x.1.out.1) hf).trans hψ_out.symm)
    have hsnd : φ.1 d.snd = ψ.1 d.snd := by
      have hφ_out : φ.1 (enc φ).1.snd = (enc φ).2.1.1.out.2 := (encAux φ).2.2
      have hψ_out : ψ.1 (enc ψ).1.snd = (enc ψ).2.1.1.out.2 := (encAux ψ).2.2
      rw [← hd] at hψ_out
      exact hφ_out.trans ((congrArg (fun x : DiffEdges ↦ x.1.out.2) hf).trans hψ_out.symm)
    apply Subtype.ext; apply Copy.ext; intro w
    by_cases h1 : w = d.fst
    · subst h1; exact hfst
    · by_cases h2 : w = d.snd
      · subst h2; exact hsnd
      · have hmem : w ∈ Finset.univ \ ({d.fst, d.snd} : Finset W) := by simp [h1, h2]
        let i : Fin (Fintype.card W - 2) := (enum d).symm ⟨w, hmem⟩
        have hi : (enum d i).1 = w :=
          congrArg Subtype.val ((enum d).apply_symm_apply ⟨w, hmem⟩)
        have hRi := congrFun hR i
        change φ.1 (enum (enc φ).1 i).1 = ψ.1 (enum (enc ψ).1 i).1 at hRi
        rw [← hd] at hRi
        exact hi ▸ hRi
  have hDiff_le :
      Nat.card Diff ≤ 2 * H.edgeFinset.card * (G₀.edgeFinset.card - G₁.edgeFinset.card) *
        Fintype.card V ^ (Fintype.card W - 2) := by
    have h1 := Nat.card_le_card_of_injective enc henc_inj
    rw [Nat.card_prod, Nat.card_prod, Nat.card_fun,
      Nat.card_eq_fintype_card (α := H.Dart),
      Nat.card_eq_fintype_card (α := DiffEdges),
      Nat.card_eq_fintype_card (α := Fin (Fintype.card W - 2)),
      Nat.card_eq_fintype_card (α := V),
      Fintype.card_fin, H.dart_card_eq_twice_card_edges, hDiff_card_eq] at h1
    rw [← Nat.mul_assoc] at h1
    exact h1
  have hle_r : (G₀.labelledCopyCount H : ℝ) ≤
      (G₁.labelledCopyCount H : ℝ) + (Nat.card Diff : ℝ) := by exact_mod_cast hG0_le
  have hDiff_r : (Nat.card Diff : ℝ) ≤
      2 * (H.edgeFinset.card : ℝ) *
        ((G₀.edgeFinset.card : ℝ) - (G₁.edgeFinset.card : ℝ)) *
        (Fintype.card V : ℝ) ^ (Fintype.card W - 2) := by
    have h1 : (Nat.card Diff : ℝ) ≤
        ((2 * H.edgeFinset.card * (G₀.edgeFinset.card - G₁.edgeFinset.card) *
          Fintype.card V ^ (Fintype.card W - 2) : ℕ) : ℝ) := by exact_mod_cast hDiff_le
    push_cast [Nat.cast_sub (Finset.card_le_card (edgeFinset_mono hle))] at h1
    exact h1
  linarith

/-! ### 3. Main Theorems (`thm:main2` and `thm:main1`) -/

private lemma extremal_isDeltaDense {W : Type*} [Fintype W] {H : SimpleGraph W}
    {u₀ v₀ : W} (hu₀v₀ : H.Adj u₀ v₀) {r n : ℕ} (hr : 300 * Fintype.card W ^ 9 ≤ r)
    (hnr : r < n) {G₀ : SimpleGraph (Fin n)} [DecidableRel G₀.Adj]
    (hG₀_free : (⊤ : SimpleGraph (Fin (r + 1))).Free G₀)
    (hG₀_max : ∀ K : SimpleGraph (Fin n), (⊤ : SimpleGraph (Fin (r + 1))).Free K →
      K.labelledCopyCount H ≤ G₀.labelledCopyCount H) :
    G₀.IsDeltaDense (1 / (100 * (Fintype.card W : ℝ) ^ 6)) := by
  classical
  have hW2 : 2 ≤ Fintype.card W := by
    have hcard : ({u₀, v₀} : Finset W).card = 2 := Finset.card_pair (H.ne_of_adj hu₀v₀)
    exact hcard ▸ Finset.card_le_univ _
  have hr300 : 300 ≤ r := by
    have : 1 ≤ Fintype.card W ^ 9 := Nat.one_le_pow 9 (Fintype.card W) (by omega)
    omega
  have hr1 : 1 ≤ r := by omega
  have hn_pos : 1 ≤ n := by omega
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hT_free : (⊤ : SimpleGraph (Fin (r + 1))).Free (turanGraph n r) := by
    refine free_turanGraph_of_chromaticNumber_eq hr1 ?_ n
    rw [chromaticNumber_top, Fintype.card_fin]
  have hT_lb := mul_pow_le_labelledCopyCount_of_isDeltaDense H (by positivity : (0 : ℝ) ≤ 2 / r)
    (isDeltaDense_turanGraph hr1 hnr)
  rw [Fintype.card_fin] at hT_lb
  have hG₀_lb : (1 - 2 / (r : ℝ) * (Fintype.card W : ℝ) ^ 2) * (n : ℝ) ^ (Fintype.card W) ≤
      (G₀.labelledCopyCount H : ℝ) :=
    hT_lb.trans (by exact_mod_cast hG₀_max (turanGraph n r) hT_free)
  obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun v : Fin n ↦ copiesContaining G₀ H v) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn_pos⟩⟩)
  have hv₀_mul : Fintype.card W * G₀.labelledCopyCount H ≤ n * copiesContaining G₀ H v₀ := by
    calc Fintype.card W * G₀.labelledCopyCount H
        = ∑ v : Fin n, copiesContaining G₀ H v := (sum_copiesContaining_eq G₀ H).symm
      _ ≤ ∑ _v : Fin n, copiesContaining G₀ H v₀ :=
          Finset.sum_le_sum fun v _ ↦ hv₀_max v (Finset.mem_univ v)
      _ = n * copiesContaining G₀ H v₀ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hv₀_lb : (Fintype.card W : ℝ) * (1 - 2 / (r : ℝ) * (Fintype.card W : ℝ) ^ 2) *
      (n : ℝ) ^ (Fintype.card W - 1) ≤ (copiesContaining G₀ H v₀ : ℝ) := by
    have hpow_n : (n : ℝ) ^ (Fintype.card W) = (n : ℝ) * (n : ℝ) ^ (Fintype.card W - 1) := by
      have hW1 : Fintype.card W = (Fintype.card W - 1) + 1 := by omega
      conv_lhs => rw [hW1, pow_succ']
    have hmul_r : (Fintype.card W : ℝ) * (G₀.labelledCopyCount H : ℝ) ≤
        (n : ℝ) * (copiesContaining G₀ H v₀ : ℝ) := by exact_mod_cast hv₀_mul
    have h1 : (n : ℝ) * ((Fintype.card W : ℝ) * (1 - 2 / (r : ℝ) * (Fintype.card W : ℝ) ^ 2) *
        (n : ℝ) ^ (Fintype.card W - 1)) ≤ (n : ℝ) * (copiesContaining G₀ H v₀ : ℝ) := by
      calc (n : ℝ) * ((Fintype.card W : ℝ) * (1 - 2 / (r : ℝ) * (Fintype.card W : ℝ) ^ 2) *
              (n : ℝ) ^ (Fintype.card W - 1))
          = (Fintype.card W : ℝ) *
              ((1 - 2 / (r : ℝ) * (Fintype.card W : ℝ) ^ 2) * (n : ℝ) ^ (Fintype.card W)) := by
            rw [hpow_n]; ring
        _ ≤ (Fintype.card W : ℝ) * (G₀.labelledCopyCount H : ℝ) :=
            mul_le_mul_of_nonneg_left hG₀_lb (Nat.cast_nonneg _)
        _ ≤ (n : ℝ) * (copiesContaining G₀ H v₀ : ℝ) := hmul_r
    exact le_of_mul_le_mul_left h1 hn_pos_r
  intro v
  rw [Fintype.card_fin]
  have hub := copiesContaining_add_nonNbr_le (G := G₀) hu₀v₀ v
  have hclone := copiesContaining_ge_sub_sq hG₀_max hG₀_free v₀ v
  rw [Fintype.card_fin] at hub hclone
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (Fintype.card W - 2) := pow_pos hn_pos_r _
  have hpow_1 : (n : ℝ) ^ (Fintype.card W - 1) = (n : ℝ) * (n : ℝ) ^ (Fintype.card W - 2) := by
    have hW1 : Fintype.card W - 1 = (Fintype.card W - 2) + 1 := by omega
    conv_lhs => rw [hW1, pow_succ']
  have hub_r : (copiesContaining G₀ H v : ℝ) +
      ((n - G₀.degree v : ℕ) : ℝ) * (n : ℝ) ^ (Fintype.card W - 2) ≤
      (Fintype.card W : ℝ) * (n : ℝ) ^ (Fintype.card W - 1) := by exact_mod_cast hub
  have hclone_r : (copiesContaining G₀ H v₀ : ℝ) ≤ (copiesContaining G₀ H v : ℝ) +
      (Fintype.card W : ℝ) ^ 2 * (n : ℝ) ^ (Fintype.card W - 2) := by exact_mod_cast hclone
  have hmul_bound : ((n - G₀.degree v : ℕ) : ℝ) * (n : ℝ) ^ (Fintype.card W - 2) ≤
      (2 / (r : ℝ) * (Fintype.card W : ℝ) ^ 3 * (n : ℝ) + (Fintype.card W : ℝ) ^ 2) *
        (n : ℝ) ^ (Fintype.card W - 2) := by
    have hl : (Fintype.card W : ℝ) * (1 - 2 / (r : ℝ) * (Fintype.card W : ℝ) ^ 2) *
        (n : ℝ) ^ (Fintype.card W - 1) = (Fintype.card W : ℝ) * (n : ℝ) ^ (Fintype.card W - 1) -
          2 / (r : ℝ) * (Fintype.card W : ℝ) ^ 3 * (n : ℝ) * (n : ℝ) ^ (Fintype.card W - 2) := by
      rw [hpow_1]; ring
    linarith
  have hsub_le : ((n - G₀.degree v : ℕ) : ℝ) ≤
      2 / (r : ℝ) * (Fintype.card W : ℝ) ^ 3 * (n : ℝ) + (Fintype.card W : ℝ) ^ 2 :=
    le_of_mul_le_mul_right hmul_bound hpow_pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hW2_le : (Fintype.card W : ℝ) ^ 2 ≤ 1 / (r : ℝ) * (Fintype.card W : ℝ) ^ 3 * (n : ℝ) := by
    have hrn : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : r ≤ n)
    have hW1 : (1 : ℝ) ≤ (Fintype.card W : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card W)
    have h1 : (Fintype.card W : ℝ) ^ 2 * (r : ℝ) ≤ (Fintype.card W : ℝ) ^ 3 * (n : ℝ) := by
      calc (Fintype.card W : ℝ) ^ 2 * (r : ℝ) ≤ (Fintype.card W : ℝ) ^ 2 * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hrn (sq_nonneg _)
        _ = (Fintype.card W : ℝ) ^ 2 * 1 * (n : ℝ) := by ring
        _ ≤ (Fintype.card W : ℝ) ^ 2 * (Fintype.card W : ℝ) * (n : ℝ) := by gcongr
        _ = (Fintype.card W : ℝ) ^ 3 * (n : ℝ) := by ring
    calc (Fintype.card W : ℝ) ^ 2 = ((Fintype.card W : ℝ) ^ 2 * (r : ℝ)) / (r : ℝ) := by
          field_simp [hr_pos.ne']
      _ ≤ ((Fintype.card W : ℝ) ^ 3 * (n : ℝ)) / (r : ℝ) := div_le_div_of_nonneg_right h1 hr_pos.le
      _ = 1 / (r : ℝ) * (Fintype.card W : ℝ) ^ 3 * (n : ℝ) := by ring
  have h3r_le :
      3 / (r : ℝ) * (Fintype.card W : ℝ) ^ 3 ≤ 1 / (100 * (Fintype.card W : ℝ) ^ 6) := by
    have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) := by
      exact_mod_cast (by omega : 0 < Fintype.card W)
    have hr_r : 300 * (Fintype.card W : ℝ) ^ 9 ≤ (r : ℝ) := by exact_mod_cast hr
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hr_pos (by positivity)]
    calc 3 * (Fintype.card W : ℝ) ^ 3 * (100 * (Fintype.card W : ℝ) ^ 6)
        = 300 * (Fintype.card W : ℝ) ^ 9 := by ring
      _ ≤ 1 * (r : ℝ) := by linarith
  have hdeg_le_n : G₀.degree v ≤ n := by
    simpa only [Fintype.card_fin] using G₀.degree_lt_card_verts v |>.le
  have hsub_r : ((n - G₀.degree v : ℕ) : ℝ) = (n : ℝ) - (G₀.degree v : ℝ) := by
    exact_mod_cast Int.ofNat_sub hdeg_le_n
  have h3_bound :
      ((n - G₀.degree v : ℕ) : ℝ) ≤ (3 / (r : ℝ) * (Fintype.card W : ℝ) ^ 3) * (n : ℝ) := by
    calc ((n - G₀.degree v : ℕ) : ℝ)
        ≤ 2 / (r : ℝ) * (Fintype.card W : ℝ) ^ 3 * (n : ℝ) + (Fintype.card W : ℝ) ^ 2 := hsub_le
      _ ≤ 2 / (r : ℝ) * (Fintype.card W : ℝ) ^ 3 * (n : ℝ) +
            1 / (r : ℝ) * (Fintype.card W : ℝ) ^ 3 * (n : ℝ) := add_le_add_right hW2_le _
      _ = (3 / (r : ℝ) * (Fintype.card W : ℝ) ^ 3) * (n : ℝ) := by ring
  have h100_bound : ((n - G₀.degree v : ℕ) : ℝ) ≤ 1 / (100 * (Fintype.card W : ℝ) ^ 6) * (n : ℝ) :=
    h3_bound.trans (mul_le_mul_of_nonneg_right h3r_le hn_pos_r.le)
  linarith

private lemma color_class_card_le_of_edges {W : Type*} [Fintype W] (hW2 : 2 ≤ Fintype.card W)
    {n r : ℕ} (hn_pos : 0 < n) {G₁ : SimpleGraph (Fin n)} [DecidableRel G₁.Adj]
    (c : G₁.Coloring (Fin r))
    (hedges : (1 - 1 / (50 * (Fintype.card W : ℝ) ^ 6)) * (n : ℝ) ^ 2 ≤
      2 * (G₁.edgeFinset.card : ℝ)) (i : Fin r) :
    (((Finset.univ.filter fun w : Fin n ↦ c w = i).card : ℝ)) ≤
      (n : ℝ) / (7 * (Fintype.card W : ℝ) ^ 3) := by
  classical
  let part := Finset.univ.filter fun w : Fin n ↦ c w = i
  let Disj := {p : Fin n × Fin n // G₁.Adj p.1 p.2} ⊕ (part × part)
  let toProd : Disj → Fin n × Fin n := Sum.elim Subtype.val (fun p ↦ (p.1.1, p.2.1))
  have hinj_d : Function.Injective toProd := by
    rintro (⟨p₁, hp₁⟩ | ⟨u₁, v₁⟩) (⟨p₂, hp₂⟩ | ⟨u₂, v₂⟩) hEq
    · congr 1; exact Subtype.ext hEq
    · exfalso
      have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
      dsimp only [toProd, Sum.elim_inl, Sum.elim_inr] at h1 h2
      have hu : c u₂.1 = i := (Finset.mem_filter.mp u₂.2).2
      have hv : c v₂.1 = i := (Finset.mem_filter.mp v₂.2).2
      rw [← h1] at hu; rw [← h2] at hv; exact c.valid hp₁ (hu.trans hv.symm)
    · exfalso
      have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
      dsimp only [toProd, Sum.elim_inl, Sum.elim_inr] at h1 h2
      have hu : c u₁.1 = i := (Finset.mem_filter.mp u₁.2).2
      have hv : c v₁.1 = i := (Finset.mem_filter.mp v₁.2).2
      rw [h1] at hu; rw [h2] at hv; exact c.valid hp₂ (hu.trans hv.symm)
    · congr 1; exact Prod.ext (Subtype.ext (congrArg Prod.fst hEq))
        (Subtype.ext (congrArg Prod.snd hEq))
  have hcard_d : 2 * G₁.edgeFinset.card + part.card ^ 2 ≤ n ^ 2 := by
    have hle_prod := Fintype.card_le_of_injective toProd hinj_d
    have hdart : Fintype.card {p : Fin n × Fin n // G₁.Adj p.1 p.2} = 2 * G₁.edgeFinset.card := by
      rw [← G₁.dart_card_eq_twice_card_edges]
      exact Fintype.card_congr
        { toFun := fun p ↦ ⟨p.1, p.2⟩, invFun := fun d ↦ ⟨d.1, d.adj⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_fin, hdart] at hle_prod
    simpa only [sq] using hle_prod
  have hcard_d_r : 2 * (G₁.edgeFinset.card : ℝ) + (part.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast hcard_d
  have hpart_sq : (part.card : ℝ) ^ 2 ≤ 1 / (50 * (Fintype.card W : ℝ) ^ 6) * (n : ℝ) ^ 2 := by
    linarith
  have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card W)
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  rw [le_div_iff₀ (by positivity)]
  have hsq_le : ((part.card : ℝ) * (7 * (Fintype.card W : ℝ) ^ 3)) ^ 2 ≤ (n : ℝ) ^ 2 := by
    calc ((part.card : ℝ) * (7 * (Fintype.card W : ℝ) ^ 3)) ^ 2
        = 49 * (Fintype.card W : ℝ) ^ 6 * (part.card : ℝ) ^ 2 := by ring
      _ ≤ 49 * (Fintype.card W : ℝ) ^ 6 * (1 / (50 * (Fintype.card W : ℝ) ^ 6) * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hpart_sq (by positivity)
      _ = (49 / 50 : ℝ) * (n : ℝ) ^ 2 := by
          have hne : (Fintype.card W : ℝ) ^ 6 ≠ 0 := by positivity
          field_simp [hne]
      _ ≤ (n : ℝ) ^ 2 := by linarith [sq_nonneg (n : ℝ)]
  exact (abs_le_of_sq_le_sq' hsq_le hn_pos_r.le).2

private lemma furedi_subgraph_isDeltaDense {W : Type*} [Fintype W] (hW2 : 2 ≤ Fintype.card W)
    {n r : ℕ} (hr1 : 1 ≤ r) (hn_pos : 0 < n)
    {G₀ G₁ : SimpleGraph (Fin n)} [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (hG₀_free : (⊤ : SimpleGraph (Fin (r + 1))).Free G₀)
    (hG₀_dense : G₀.IsDeltaDense (1 / (100 * (Fintype.card W : ℝ) ^ 6)))
    (c : G₁.Coloring (Fin r)) (hG₁_le : G₁ ≤ G₀)
    (hG₁_max : ∀ ⦃u v : Fin n⦄, G₀.Adj u v → ¬ G₁.Adj u v → c u = c v)
    (hG₁_diff : G₀.edgeFinset.card - G₁.edgeFinset.card ≤
      (turanGraph n r).edgeFinset.card - G₀.edgeFinset.card) :
    G₁.IsDeltaDense (1 / (6 * (Fintype.card W : ℝ) ^ 3)) := by
  classical
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have h2G₀_lb : (1 - 1 / (100 * (Fintype.card W : ℝ) ^ 6)) * (n : ℝ) ^ 2 ≤
      2 * (G₀.edgeFinset.card : ℝ) := by
    have hdeg_sum : ∑ v : Fin n, (1 - 1 / (100 * (Fintype.card W : ℝ) ^ 6)) * (n : ℝ) ≤
        ∑ v : Fin n, (G₀.degree v : ℝ) :=
      Finset.sum_le_sum fun v _ ↦ by simpa only [Fintype.card_fin] using hG₀_dense v
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hdeg_sum
    have hsum_r : ∑ v : Fin n, (G₀.degree v : ℝ) = 2 * (G₀.edgeFinset.card : ℝ) := by
      exact_mod_cast G₀.sum_degrees_eq_twice_card_edges
    nlinarith
  have ht_le : ((turanGraph n r).edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have h1 := card_edgeFinset_turanGraph_le_real n r (by omega)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
    exact h1.trans (by nlinarith [sq_nonneg (n : ℝ)])
  have hG₁_sub_G₀ : G₁.edgeFinset.card ≤ G₀.edgeFinset.card :=
    Finset.card_le_card (edgeFinset_mono hG₁_le)
  have hG₀_sub_T : G₀.edgeFinset.card ≤ (turanGraph n r).edgeFinset.card := by
    have hcf : G₀.CliqueFree (r + 1) := by
      rw [← Fintype.card_fin (r + 1), cliqueFree_card_iff_free_top]; exact hG₀_free
    have hle := hcf.card_edgeFinset_le
    dsimp only [turanNumber] at hle; rwa [Fintype.card_fin] at hle
  have hedges_2G₁ : (1 - 1 / (50 * (Fintype.card W : ℝ) ^ 6)) * (n : ℝ) ^ 2 ≤
      2 * (G₁.edgeFinset.card : ℝ) := by
    have hdiff_r : (G₀.edgeFinset.card : ℝ) + (G₀.edgeFinset.card : ℝ) ≤
        ((turanGraph n r).edgeFinset.card : ℝ) + (G₁.edgeFinset.card : ℝ) := by
      exact_mod_cast (by omega : G₀.edgeFinset.card + G₀.edgeFinset.card ≤
        (turanGraph n r).edgeFinset.card + G₁.edgeFinset.card)
    have hlin : (1 - 1 / (50 * (Fintype.card W : ℝ) ^ 6)) * (n : ℝ) ^ 2 =
        2 * ((1 - 1 / (100 * (Fintype.card W : ℝ) ^ 6)) * (n : ℝ) ^ 2) - 2 * ((n : ℝ) ^ 2 / 2) := by
      ring
    linarith
  intro v
  rw [Fintype.card_fin]
  have hnb_sub : G₀.neighborFinset v \ G₁.neighborFinset v ⊆
      Finset.univ.filter fun w : Fin n ↦ c w = c v := fun w hw ↦ by
    rw [Finset.mem_sdiff, mem_neighborFinset, mem_neighborFinset] at hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (hG₁_max hw.1 hw.2).symm⟩
  have hdeg_diff : G₀.degree v ≤ G₁.degree v +
      (Finset.univ.filter fun w : Fin n ↦ c w = c v).card := by
    have h1 := Finset.card_le_card hnb_sub
    have h2 : (G₀.neighborFinset v \ G₁.neighborFinset v).card + (G₁.neighborFinset v).card ≥
        (G₀.neighborFinset v).card := by
      have := Finset.card_sdiff_add_card_inter (G₀.neighborFinset v) (G₁.neighborFinset v)
      have hi : (G₀.neighborFinset v ∩ G₁.neighborFinset v).card ≤
          (G₁.neighborFinset v).card := Finset.card_le_card Finset.inter_subset_right
      omega
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]; omega
  have hdeg_diff_r : (G₀.degree v : ℝ) ≤ (G₁.degree v : ℝ) +
      ((Finset.univ.filter fun w : Fin n ↦ c w = c v).card : ℝ) := by exact_mod_cast hdeg_diff
  have hG₀_v := hG₀_dense v; rw [Fintype.card_fin] at hG₀_v
  have hpart_v : ((Finset.univ.filter fun w : Fin n ↦ c w = c v).card : ℝ) ≤
      1 / (7 * (Fintype.card W : ℝ) ^ 3) * (n : ℝ) := by
    simpa only [one_div, inv_mul_eq_div] using
      color_class_card_le_of_edges hW2 hn_pos c hedges_2G₁ (c v)
  have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card W)
  have hfrac : 1 / (100 * (Fintype.card W : ℝ) ^ 6) + 1 / (7 * (Fintype.card W : ℝ) ^ 3) ≤
      1 / (6 * (Fintype.card W : ℝ) ^ 3) := by
    have hW3 : (8 : ℝ) ≤ (Fintype.card W : ℝ) ^ 3 := by
      exact_mod_cast (show 2 ^ 3 ≤ Fintype.card W ^ 3 from Nat.pow_le_pow_left hW2 3)
    have h42 : 42 * (Fintype.card W : ℝ) ^ 3 ≤ 100 * (Fintype.card W : ℝ) ^ 6 := by
      calc 42 * (Fintype.card W : ℝ) ^ 3 ≤ 100 * 8 * (Fintype.card W : ℝ) ^ 3 := by
            linarith [pow_nonneg hW_pos.le 3]
        _ ≤ 100 * (Fintype.card W : ℝ) ^ 3 * (Fintype.card W : ℝ) ^ 3 := by gcongr
        _ = 100 * (Fintype.card W : ℝ) ^ 6 := by ring
    have hle42 := one_div_le_one_div_of_le (by positivity : 0 < 42 * (Fintype.card W : ℝ) ^ 3) h42
    have hsum42 : 1 / (42 * (Fintype.card W : ℝ) ^ 3) + 1 / (7 * (Fintype.card W : ℝ) ^ 3) =
        1 / (6 * (Fintype.card W : ℝ) ^ 3) := by
      have hne : (Fintype.card W : ℝ) ^ 3 ≠ 0 := by positivity
      field_simp [hne]; ring
    linarith
  calc (1 - 1 / (6 * (Fintype.card W : ℝ) ^ 3)) * (n : ℝ)
      ≤ (1 - 1 / (100 * (Fintype.card W : ℝ) ^ 6) - 1 / (7 * (Fintype.card W : ℝ) ^ 3)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hn_pos_r.le
    _ = (1 - 1 / (100 * (Fintype.card W : ℝ) ^ 6)) * (n : ℝ) -
          1 / (7 * (Fintype.card W : ℝ) ^ 3) * (n : ℝ) := by ring
    _ ≤ (G₀.degree v : ℝ) - ((Finset.univ.filter fun w : Fin n ↦ c w = c v).card : ℝ) := by linarith
    _ ≤ (G₁.degree v : ℝ) := by linarith

/-- **Main injective-homomorphism inequality.** For every finite graph `H`, every
`r ≥ 300 * v(H)^9`, and every `n`-vertex `K_{r+1}`-free graph `G`,
`inj(H, G) ≤ inj(H, T_r(n))`. -/
theorem labelledCopyCount_le_labelledCopyCount_turanGraph
    {W V : Type*} [Fintype W] [Fintype V]
    (H : SimpleGraph W) {r : ℕ} (hr : 300 * Fintype.card W ^ 9 ≤ r)
    (G : SimpleGraph V) (hfree : (⊤ : SimpleGraph (Fin (r + 1))).Free G) :
    G.labelledCopyCount H ≤ (turanGraph (Fintype.card V) r).labelledCopyCount H := by
  classical
  let n := Fintype.card V
  by_cases hH : H = ⊥
  · subst hH
    have hG_bot : G.labelledCopyCount (⊥ : SimpleGraph W) = n.descFactorial (Fintype.card W) := by
      rw [← card_injective_hom_eq_labelledCopyCount]
      exact (Nat.card_congr
        { toFun := fun φ ↦ ⟨φ.1, φ.2⟩
          invFun := fun f ↦ ⟨⟨f, fun h ↦ False.elim h⟩, f.injective⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
        Nat.card {φ : (⊥ : SimpleGraph W) →g G // Function.Injective φ} = Nat.card (W ↪ V)).trans
        (by rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq])
    have hT_bot : (turanGraph n r).labelledCopyCount (⊥ : SimpleGraph W) =
        n.descFactorial (Fintype.card W) := by
      rw [← card_injective_hom_eq_labelledCopyCount]
      exact (Nat.card_congr
        { toFun := fun φ ↦ ⟨φ.1, φ.2⟩
          invFun := fun f ↦ ⟨⟨f, fun h ↦ False.elim h⟩, f.injective⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
        Nat.card {φ : (⊥ : SimpleGraph W) →g turanGraph n r // Function.Injective φ} =
          Nat.card (W ↪ Fin n)).trans
        (by rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin])
    rw [hG_bot, hT_bot]
  · obtain ⟨u₀, v₀, hu₀v₀⟩ := ne_bot_iff_exists_adj.mp hH
    have hW2 : 2 ≤ Fintype.card W := by
      have hcard : ({u₀, v₀} : Finset W).card = 2 := Finset.card_pair (H.ne_of_adj hu₀v₀)
      exact hcard ▸ Finset.card_le_univ _
    have hr300 : 300 ≤ r := by
      have : 1 ≤ Fintype.card W ^ 9 := Nat.one_le_pow 9 (Fintype.card W) (by omega)
      omega
    have hr1 : 1 ≤ r := by omega
    by_cases hnr : n ≤ r
    · rw [turanGraph_eq_top.mpr (.inr hnr), ← card_injective_hom_eq_labelledCopyCount,
        ← card_injective_hom_eq_labelledCopyCount]
      let eV : V ≃ Fin n := Fintype.equivFin V
      exact Nat.card_le_card_of_injective
        (fun φ ↦ ⟨⟨eV ∘ φ.1, fun {a b} hab ↦ by simpa using φ.2.ne (H.ne_of_adj hab)⟩,
          eV.injective.comp φ.2⟩)
        fun φ₁ φ₂ hEq ↦ Subtype.ext <| RelHom.ext fun w ↦
          eV.injective (congrArg (fun ψ ↦ ψ.1 w) hEq)
    · push Not at hnr
      have hn_pos : 1 ≤ n := by omega
      let freeGraphs := Finset.univ.filter fun K : SimpleGraph (Fin n) ↦
        (⊤ : SimpleGraph (Fin (r + 1))).Free K
      have hT_free : (⊤ : SimpleGraph (Fin (r + 1))).Free (turanGraph n r) := by
        refine free_turanGraph_of_chromaticNumber_eq hr1 ?_ n
        rw [chromaticNumber_top, Fintype.card_fin]
      obtain ⟨G₀, hG₀_mem, hG₀_max⟩ := Finset.exists_max_image freeGraphs (·.labelledCopyCount H)
        ⟨turanGraph n r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT_free⟩⟩
      have hG₀_free : (⊤ : SimpleGraph (Fin (r + 1))).Free G₀ := (Finset.mem_filter.mp hG₀_mem).2
      have hG_iso : G.labelledCopyCount H ≤ G₀.labelledCopyCount H := by
        let iso := Iso.map (Fintype.equivFin V) G
        rw [labelledCopyCount_iso_congr iso .refl]
        exact hG₀_max (G.map (Fintype.equivFin V))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (free_congr .refl iso).mp hfree⟩)
      refine hG_iso.trans ?_
      have hG₀_dense := extremal_isDeltaDense hu₀v₀ hr hnr hG₀_free
        (fun K hK ↦ hG₀_max K (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩))
      obtain ⟨G₁, _, c, hG₁_le, hG₁_max, hG₁_diff⟩ := furedi_stability_maximal G₀ r hG₀_free
      rw [Fintype.card_fin] at hG₁_diff
      have hG₁_dense := furedi_subgraph_isDeltaDense hW2 hr1 hn_pos hG₀_free hG₀_dense c hG₁_le
        hG₁_max hG₁_diff
      have hδ0 : (0 : ℝ) < 1 / (6 * (Fintype.card W : ℝ) ^ 3) := by positivity
      have hδ1 : 1 / (6 * (Fintype.card W : ℝ) ^ 3) ≤ (1 / 4 : ℝ) := by
        have hW3 : (8 : ℝ) ≤ (Fintype.card W : ℝ) ^ 3 := by
          exact_mod_cast (show 2 ^ 3 ≤ Fintype.card W ^ 3 from Nat.pow_le_pow_left hW2 3)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hrp := labelledCopyCount_turanGraph_sub_ge_of_colorable hH hδ0 hδ1 ⟨c⟩ hG₁_dense
      rw [Fintype.card_fin] at hrp
      have hcoef_half : 1 - 3 * (1 / (6 * (Fintype.card W : ℝ) ^ 3)) *
          (Fintype.card W : ℝ) ^ 3 = 1 / 2 := by
        have hne : (Fintype.card W : ℝ) ^ 3 ≠ 0 := by positivity
        field_simp [hne]; ring
      rw [hcoef_half] at hrp
      have hdiff_le := copies_diff_le_of_le hH hG₁_le
      rw [Fintype.card_fin] at hdiff_le
      have hG₁_sub_G₀ : G₁.edgeFinset.card ≤ G₀.edgeFinset.card :=
        Finset.card_le_card (edgeFinset_mono hG₁_le)
      have hG₀_sub_T : G₀.edgeFinset.card ≤ (turanGraph n r).edgeFinset.card := by
        have hcf : G₀.CliqueFree (r + 1) := by
          rw [← Fintype.card_fin (r + 1), cliqueFree_card_iff_free_top]; exact hG₀_free
        have hle := hcf.card_edgeFinset_le
        dsimp only [turanNumber] at hle; rwa [Fintype.card_fin] at hle
      have h1 : 2 * (G₀.edgeFinset.card : ℝ) ≤
          ((turanGraph n r).edgeFinset.card : ℝ) + (G₁.edgeFinset.card : ℝ) := by
        exact_mod_cast (by omega :
          2 * G₀.edgeFinset.card ≤ (turanGraph n r).edgeFinset.card + G₁.edgeFinset.card)
      have hedges_comb : 0 ≤ (H.edgeFinset.card : ℝ) *
          (((turanGraph n r).edgeFinset.card : ℝ) + (G₁.edgeFinset.card : ℝ) -
            2 * (G₀.edgeFinset.card : ℝ)) * (n : ℝ) ^ (Fintype.card W - 2) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (pow_nonneg (Nat.cast_nonneg _) _)
      have hreal : (G₀.labelledCopyCount H : ℝ) ≤ ((turanGraph n r).labelledCopyCount H : ℝ) := by
        linarith
      exact_mod_cast hreal

/-- **Unlabelled Turán-good copy-count inequality.** Under the hypotheses of
`labelledCopyCount_le_labelledCopyCount_turanGraph`, `N(H, G) ≤ N(H, T_r(n))`. -/
theorem copyCount_le_copyCount_turanGraph {W V : Type*} [Fintype W] [Fintype V]
    (H : SimpleGraph W) {r : ℕ} (hr : 300 * Fintype.card W ^ 9 ≤ r)
    (G : SimpleGraph V) (hfree : (⊤ : SimpleGraph (Fin (r + 1))).Free G) :
    G.copyCount H ≤ (turanGraph (Fintype.card V) r).copyCount H := by
  have hlab := labelledCopyCount_le_labelledCopyCount_turanGraph H hr G hfree
  rw [labelledCopyCount_eq_card_iso_mul_copyCount,
    labelledCopyCount_eq_card_iso_mul_copyCount] at hlab
  have hfin_iso : Finite (H ≃g H) :=
    Finite.of_injective (fun σ : H ≃g H ↦ (⇑σ : W → W)) DFunLike.coe_injective
  have haut_pos : 0 < Nat.card (H ≃g H) := by
    rw [Nat.card_pos_iff]
    exact ⟨⟨Iso.refl⟩, hfin_iso⟩
  exact Nat.le_of_mul_le_mul_left hlab haut_pos

/-- **Exact generalized Turán number for `K_{r+1}`.** For every nonempty finite graph `H`, every
`r ≥ 300 * v(H)^9`, and every `n : ℕ`, `ex(n, H, K_{r+1}) = N(H, T_r(n))`. -/
theorem generalizedExtremalNumber_eq_copyCount_turanGraph {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) {r : ℕ} (hr : 300 * Fintype.card W ^ 9 ≤ r) (n : ℕ) :
    generalizedExtremalNumber n H (⊤ : SimpleGraph (Fin (r + 1))) =
      (turanGraph n r).copyCount H := by
  have hr1 : 1 ≤ r := by
    have : 1 ≤ Fintype.card W ^ 9 := Nat.one_le_pow 9 (Fintype.card W) Fintype.card_pos
    omega
  refine le_antisymm ?_ ?_
  · rw [generalizedExtremalNumber_le_iff]
    intro G hfree
    have h := copyCount_le_copyCount_turanGraph H hr G hfree
    rwa [Fintype.card_fin] at h
  · have hT_free : (⊤ : SimpleGraph (Fin (r + 1))).Free (turanGraph n r) := by
      refine free_turanGraph_of_chromaticNumber_eq hr1 ?_ n
      rw [chromaticNumber_top, Fintype.card_fin]
    exact copyCount_le_generalizedExtremalNumber (Fintype.card_fin n) hT_free

/-- **Main Turán-goodness theorem.** For every nonempty finite simple graph `H` and every
`r ≥ 300 * v(H)^9`, `H` is `K_{r+1}`-Turán-good. -/
theorem isTuranGood_turanGraph {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) {r : ℕ} (hr : 300 * Fintype.card W ^ 9 ≤ r) :
    H.IsTuranGood (⊤ : SimpleGraph (Fin (r + 1))) := by
  have hχ : (⊤ : SimpleGraph (Fin (r + 1))).chromaticNumber = (r + 1 : ℕ) := by
    rw [chromaticNumber_top, Fintype.card_fin]
  rw [isTuranGood_iff_of_chromaticNumber_eq hχ]
  exact Eventually.of_forall fun n ↦
    generalizedExtremalNumber_eq_copyCount_turanGraph H hr n

/-- **Gerbner–Palmer conjecture.** Every finite simple graph `H` is `K_{r+1}`-Turán-good for all
sufficiently large `r`. -/
theorem gerbner_palmer_conjecture {W : Type*} [Finite W] (H : SimpleGraph W) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → H.IsTuranGood (⊤ : SimpleGraph (Fin (r + 1))) := by
  classical
  have := Fintype.ofFinite W
  by_cases hW : Nonempty W
  · exact ⟨300 * Fintype.card W ^ 9, fun _ hr ↦ isTuranGood_turanGraph H hr⟩
  · have hEmpty : IsEmpty W := not_nonempty_iff.mp hW
    have hcopy_one : ∀ {m : ℕ} (G : SimpleGraph (Fin m)), G.copyCount H = 1 := by
      intro m G
      have hlab : G.labelledCopyCount H = 1 := by
        rw [← card_injective_hom_eq_labelledCopyCount]
        have he : {φ : H →g G // Function.Injective φ} ≃ Unit :=
          { toFun := fun _ ↦ ()
            invFun := fun _ ↦ ⟨⟨isEmptyElim, fun {a} ↦ isEmptyElim a⟩, fun a ↦ isEmptyElim a⟩
            left_inv := fun _ ↦ Subtype.ext <| RelHom.ext fun a ↦ isEmptyElim a
            right_inv := fun _ ↦ rfl }
        rw [Nat.card_congr he, Nat.card_unique]
      have haut : Nat.card (H ≃g H) = 1 := by
        have he : (H ≃g H) ≃ Unit :=
          { toFun := fun _ ↦ ()
            invFun := fun _ ↦ Iso.refl
            left_inv := fun _ ↦ by ext a; exact isEmptyElim a
            right_inv := fun _ ↦ rfl }
        rw [Nat.card_congr he, Nat.card_unique]
      have horb := labelledCopyCount_eq_card_iso_mul_copyCount G H
      rw [hlab, haut, one_mul] at horb
      exact horb.symm
    refine ⟨1, fun r hr ↦ ?_⟩
    have hχ : (⊤ : SimpleGraph (Fin (r + 1))).chromaticNumber = (r + 1 : ℕ) := by
      rw [chromaticNumber_top, Fintype.card_fin]
    rw [isTuranGood_iff_of_chromaticNumber_eq hχ]
    refine Eventually.of_forall fun n ↦ ?_
    rw [hcopy_one (turanGraph n r)]
    refine le_antisymm ?_ ?_
    · rw [generalizedExtremalNumber_le_iff]
      intro G _
      rw [hcopy_one G]
    · have hT_free : (⊤ : SimpleGraph (Fin (r + 1))).Free (turanGraph n r) := by
        refine free_turanGraph_of_chromaticNumber_eq hr ?_ n
        rw [chromaticNumber_top, Fintype.card_fin]
      simpa only [hcopy_one (turanGraph n r)] using
        copyCount_le_generalizedExtremalNumber (H := H) (Fintype.card_fin n) hT_free

/-! ### 4. Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Joint intended-domain witness for `labelledCopyCount_rebalance` and
`labelledCopyCount_turanGraph_sub_ge_of_colorable`: an unbalanced complete `5`-partite `(1/4)`-dense
graph on `12` vertices (`3 + 1 + 2 + 3 + 3`) with `H = K₂` and parts `|A| = 3 ≥ |B| = 1`. -/
theorem rebalance_and_partite_joint_witness :
    ∃ (G : SimpleGraph (Fin 12)) (_ : DecidableRel G.Adj) (A B : Finset (Fin 12)) (a b : Fin 12),
      let H := (⊤ : SimpleGraph (Fin 2))
      H ≠ ⊥ ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) ≤ 1 / 4 ∧ G.IsDeltaDense (1 / 4) ∧
      Disjoint A B ∧ G.IsIndepSet (A : Set (Fin 12)) ∧ G.IsIndepSet (B : Set (Fin 12)) ∧
      (∀ x ∈ A, ∀ y : Fin 12, y ∉ A → G.Adj x y) ∧
      (∀ x ∈ B, ∀ y : Fin 12, y ∉ B → G.Adj x y) ∧
      a ∈ A ∧ b ∈ B ∧ B.card ≤ A.card ∧ 1 ≤ B.card ∧ G.Colorable 5 ∧
      ((G.induce ({b}ᶜ : Set (Fin 12))).labelledCopyCount H : ℝ) +
          2 * (H.edgeFinset.card : ℝ) * ((A.card : ℝ) - (B.card : ℝ)) *
            (1 - 3 * (1 / 4 : ℝ) * (Fintype.card (Fin 2) : ℝ) ^ 3) *
            (Fintype.card (Fin 12) : ℝ) ^ (Fintype.card (Fin 2) - 2) ≤
        ((G.induce ({a}ᶜ : Set (Fin 12))).labelledCopyCount H : ℝ) ∧
      2 * (H.edgeFinset.card : ℝ) * (1 - 3 * (1 / 4 : ℝ) * (Fintype.card (Fin 2) : ℝ) ^ 3) *
          (((turanGraph (Fintype.card (Fin 12)) 5).edgeFinset.card : ℝ) -
            (G.edgeFinset.card : ℝ)) *
          (Fintype.card (Fin 12) : ℝ) ^ (Fintype.card (Fin 2) - 2) ≤
        ((turanGraph (Fintype.card (Fin 12)) 5).labelledCopyCount H : ℝ) -
          (G.labelledCopyCount H : ℝ) := by
  let c : Fin 12 → Fin 5 := fun i ↦
    if i.val < 3 then 0 else if i.val < 4 then 1 else if i.val < 6 then 2
    else if i.val < 9 then 3 else 4
  let G : SimpleGraph (Fin 12) :=
    { Adj := fun u v ↦ c u ≠ c v
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h rfl⟩ }
  let A : Finset (Fin 12) := {0, 1, 2}
  let B : Finset (Fin 12) := {3}
  have hH : (⊤ : SimpleGraph (Fin 2)) ≠ ⊥ :=
    ne_bot_iff_exists_adj.mpr ⟨0, 1, by decide⟩
  have hdeg : ∀ v : Fin 12, 9 ≤ G.degree v := by decide
  have hG_dense : G.IsDeltaDense (1 / 4) := fun v ↦ by
    have hv : (9 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hdeg v
    rw [Fintype.card_fin]
    linarith
  have hdisj : Disjoint A B := by decide
  have hAc_mem : ∀ x : Fin 12, x ∈ A ↔ c x = 0 := by decide
  have hBc_mem : ∀ x : Fin 12, x ∈ B ↔ c x = 1 := by decide
  have hA : G.IsIndepSet (A : Set (Fin 12)) := fun x hx y hy _ hadj ↦
    hadj (((hAc_mem x).mp hx).trans ((hAc_mem y).mp hy).symm)
  have hB : G.IsIndepSet (B : Set (Fin 12)) := fun x hx y hy _ hadj ↦
    hadj (((hBc_mem x).mp hx).trans ((hBc_mem y).mp hy).symm)
  have hAc : ∀ x ∈ A, ∀ y : Fin 12, y ∉ A → G.Adj x y := fun x hx y hy hEq ↦
    hy ((hAc_mem y).mpr (hEq.symm.trans ((hAc_mem x).mp hx)))
  have hBc : ∀ x ∈ B, ∀ y : Fin 12, y ∉ B → G.Adj x y := fun x hx y hy hEq ↦
    hy ((hBc_mem y).mpr (hEq.symm.trans ((hBc_mem x).mp hx)))
  have ha : (0 : Fin 12) ∈ A := by decide
  have hb : (3 : Fin 12) ∈ B := by decide
  have hAB : B.card ≤ A.card := by decide
  have hB1 : 1 ≤ B.card := by decide
  have hcol : G.Colorable 5 := ⟨Coloring.mk c fun {_ _} h ↦ h⟩
  refine ⟨G, inferInstance, A, B, 0, 3, hH, by norm_num, by norm_num, hG_dense, hdisj,
    hA, hB, hAc, hBc, ha, hb, hAB, hB1, hcol, ?_, ?_⟩
  · exact labelledCopyCount_rebalance hH (by norm_num) (by norm_num) hG_dense hdisj hA hB hAc hBc
      ha hb hAB hB1
  · exact labelledCopyCount_turanGraph_sub_ge_of_colorable hH (by norm_num) (by norm_num)
      hcol hG_dense

/-- Joint intended-domain witness for `labelledCopyCount_le_labelledCopyCount_turanGraph`,
`copyCount_le_copyCount_turanGraph`, `generalizedExtremalNumber_eq_copyCount_turanGraph`,
`isTuranGood_turanGraph`, and `gerbner_palmer_conjecture` on `H = K₂`, `r = 300 * 2^9`, and the
non-complete `K_{r+1}`-free graph `K_{80000, 80000}` on `160000 > r` vertices. -/
theorem main_theorem_joint_witness :
    let H := (⊤ : SimpleGraph (Fin 2))
    let r : ℕ := 300 * Fintype.card (Fin 2) ^ 9
    let G := completeBipartiteGraph (Fin 80000) (Fin 80000)
    (⊤ : SimpleGraph (Fin (r + 1))).Free G ∧
      G.labelledCopyCount H ≤
        (turanGraph (Fintype.card (Fin 80000 ⊕ Fin 80000)) r).labelledCopyCount H ∧
      G.copyCount H ≤
        (turanGraph (Fintype.card (Fin 80000 ⊕ Fin 80000)) r).copyCount H ∧
      generalizedExtremalNumber (Fintype.card (Fin 80000 ⊕ Fin 80000)) H
          (⊤ : SimpleGraph (Fin (r + 1))) =
        (turanGraph (Fintype.card (Fin 80000 ⊕ Fin 80000)) r).copyCount H ∧
      H.IsTuranGood (⊤ : SimpleGraph (Fin (r + 1))) ∧
      ∃ r₀ : ℕ, ∀ r' : ℕ, r₀ ≤ r' → H.IsTuranGood (⊤ : SimpleGraph (Fin (r' + 1))) := by
  let H := (⊤ : SimpleGraph (Fin 2))
  let r : ℕ := 300 * Fintype.card (Fin 2) ^ 9
  let G := completeBipartiteGraph (Fin 80000) (Fin 80000)
  have hcf : G.CliqueFree (Fintype.card (Fin (r + 1))) :=
    (IsBipartite.completeBipartiteGraph (Fin 80000) (Fin 80000)).cliqueFree (by
      rw [Fintype.card_fin]; norm_num [r])
  have hfree : (⊤ : SimpleGraph (Fin (r + 1))).Free G := cliqueFree_card_iff_free_top.mp hcf
  exact ⟨hfree, labelledCopyCount_le_labelledCopyCount_turanGraph H le_rfl G hfree,
    copyCount_le_copyCount_turanGraph H le_rfl G hfree,
    generalizedExtremalNumber_eq_copyCount_turanGraph H le_rfl
      (Fintype.card (Fin 80000 ⊕ Fin 80000)),
    isTuranGood_turanGraph H le_rfl, gerbner_palmer_conjecture H⟩

end Papers.arxiv_2208_08499
