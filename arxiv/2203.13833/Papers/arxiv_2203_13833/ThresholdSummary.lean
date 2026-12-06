module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, John Haslegrave, Ross J.
   Kang, "When removing an independent set is optimal for reducing the chromatic number",
   arXiv:2203.13833, https://arxiv.org/abs/2203.13833, DOI:
   https://doi.org/10.1016/j.ejc.2023.103781. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BrooksStability.Defs
public import PaperLib.Combinatorics.SimpleGraph.VertexStability.Defs

import PaperLib.Combinatorics.SimpleGraph.VertexStability.Brooks
import PaperLib.Combinatorics.SimpleGraph.VertexStability.CriticalBlock
import Papers.arxiv_2203_13833.CliqueStability
import Papers.arxiv_2203_13833.LowerBoundConstruction
import Papers.arxiv_2203_13833.UpperBound

/-!
# Chromatic Vertex Stability Threshold, Question 1 Disproof, and Main Summary Theorem

Formalizes the chromatic vertex stability threshold function $f(\Delta)$, the negative resolution
of Question 1, and the three-part main summary theorem (Theorem 2) from Sections 1 and 5
(lines 60–80 and 536–555) of Stijn Cambie, John Haslegrave, and Ross J. Kang, *When removing an
independent set is optimal for reducing the chromatic number* (*European J. Combin.* **115**
(2024), 103781, `arXiv:2203.13833v2`, source `ivs5.tex`):

1. **Threshold predicate and function (`Papers.arxiv_2203_13833.IsChromaticStabilityThreshold`,
   `Papers.arxiv_2203_13833.chromaticStabilityThreshold`)**: defines $f(\Delta)$ as the least
   natural number $m$ such that every finite simple graph $G$ of maximum degree $\Delta$ and
   chromatic number $\chi(G) \ge m$ satisfies $\mathrm{vs}_\chi(G) = \mathrm{ivs}_\chi(G)$, proves
   universe-polymorphic `[Fintype V]` equivalence, `IsLeast` non-vacuity via Akbari et al.'s upper
   bound $f(\Delta) \le \Delta$, star-padding degree-realization reductions via
   $G_0 \oplus_g K_{1,\Delta}$, and exact small-degree values $f(\Delta) = 0$ for $\Delta \le 2$.
2. **Exact values for $3 \le \Delta \le 10$ and asymptotic lower bounds for $\Delta > 10$**:
   proves $f(\Delta) = \Delta$ for $3 \le \Delta \le 10$ (combining Proposition 12 for
   $\Delta \in \{3, 4\}$ with Proposition 9 for $5 \le \Delta \le 10$), proves
   $f(\Delta) \ge \Delta + 1 - k_\Delta$ for all $\Delta > 10$
   ($k_\Delta = \lfloor \sqrt{\Delta + 1/4} - 3/2 \rfloor = \mathrm{brooksThresholdK}(\Delta)$),
   proves $f(\Delta) \ge \Delta + 2 - k_\Delta$ on every interval
   $(k + 1)(k + 2) \le \Delta \le k^2 + 4k + 1$ with $k \ge 2$ (hence infinitely often, with exact
   evaluation $f(12) = 12$ and sharpness witness $f(6) = 6 < 7$ at $k = 1$), and refutes
   Question 1 both pointwise for every $\Delta \ge 3$ and via the explicit `12`-vertex witness
   `Papers.arxiv_2203_13833.fig5Graph` (Figure 7).
3. **Asymptotic upper bound and two-value determination**: combines the Section 2 upper bound
   (Theorem 3) with the threshold API to prove $f(\Delta) \le \Delta + 2 - k_\Delta$ for all
   sufficiently large $\Delta$, pinning $f(\Delta)$ to
   $\{\Delta + 1 - k_\Delta, \Delta + 2 - k_\Delta\}$ for large $\Delta$ and assembling all three
   parts in `Papers.arxiv_2203_13833.chromaticStabilityThreshold_summary`.

All declarations live in `namespace Papers.arxiv_2203_13833`. The threshold API, Question 1
refutations, and Parts 1–2 of the summary theorem depend only on standard Lean axioms; Part 3, the
two-value window corollary, and the combined summary theorem additionally depend on the Molloy–Reed
Brooks-stability megatheorem
`PaperLib.SimpleGraph.exists_colorable_iff_forall_induce_card_le_of_brooksThresholdK_fin`.

## Main declarations

- **Threshold definition and API**:
  `Papers.arxiv_2203_13833.IsChromaticStabilityThreshold`,
  `Papers.arxiv_2203_13833.isChromaticStabilityThreshold_def`,
  `Papers.arxiv_2203_13833.isChromaticStabilityThreshold_iff`,
  `Papers.arxiv_2203_13833.chromaticStabilityThreshold`,
  `Papers.arxiv_2203_13833.chromaticStabilityThreshold_def`,
  `Papers.arxiv_2203_13833.isChromaticStabilityThreshold_iff_forall_fintype`,
  `Papers.arxiv_2203_13833.IsChromaticStabilityThreshold.mono`,
  `Papers.arxiv_2203_13833.isChromaticStabilityThreshold_self`,
  `Papers.arxiv_2203_13833.chromaticStabilityThreshold_set_nonempty`,
  `Papers.arxiv_2203_13833.isLeast_chromaticStabilityThreshold`,
  `Papers.arxiv_2203_13833.chromaticStabilityThreshold_le_iff`,
  `Papers.arxiv_2203_13833.lt_chromaticStabilityThreshold_iff`,
  `Papers.arxiv_2203_13833.le_chromaticStabilityThreshold_of_exists_lt`,
  `Papers.arxiv_2203_13833.chromaticStabilityThreshold_le_self`,
  `Papers.arxiv_2203_13833.le_chromaticStabilityThreshold_of_maxDegree_le`,
  `Papers.arxiv_2203_13833.chromaticStabilityThreshold_eq_zero_of_le_two`.
- **Negative resolution of Question 1**:
  `Papers.arxiv_2203_13833.exists_graph_half_maxDegree_add_one_le_and_vs_lt_ivs`,
  `Papers.arxiv_2203_13833.half_add_one_lt_chromaticStabilityThreshold`,
  `Papers.arxiv_2203_13833.not_forall_chromaticStabilityThreshold_le_half_add_one`.
- **Main summary theorem (Theorem 2) and concrete evaluations**:
  `Papers.arxiv_2203_13833.chromaticStabilityThreshold_eq_self_of_three_le_of_le_ten`,
  `Papers.arxiv_2203_13833.sub_brooksThresholdK_add_one_le_chromaticStabilityThreshold`,
  `Papers.arxiv_2203_13833.sub_brooksThresholdK_add_two_le_chromaticStabilityThreshold_of_interval`,
  `Papers.arxiv_2203_13833.chromaticStabilityThreshold_six_lt`,
  `Papers.arxiv_2203_13833.infinite_sub_brooksThresholdK_add_two_le_chromaticStabilityThreshold`,
  `Papers.arxiv_2203_13833.chromaticStabilityThreshold_twelve`,
  `Papers.arxiv_2203_13833.exists_chromaticStabilityThreshold_le_sub_brooksThresholdK_add_two`,
  `Papers.arxiv_2203_13833.exists_chromaticStabilityThreshold_eq_or_eq`,
  `Papers.arxiv_2203_13833.chromaticStabilityThreshold_summary`.

## Source correspondence

Corresponds to `ivs5.tex` (`arXiv:2203.13833v2`), Section 1 (lines 60–80) and Section 5
(lines 536–555):
- Threshold definition $f(\Delta)$ and Akbari et al. bound $f(\Delta) \le \Delta$ (lines 64, 74,
  539): `Papers.arxiv_2203_13833.IsChromaticStabilityThreshold`,
  `Papers.arxiv_2203_13833.chromaticStabilityThreshold`,
  `Papers.arxiv_2203_13833.isLeast_chromaticStabilityThreshold`,
  `Papers.arxiv_2203_13833.chromaticStabilityThreshold_le_self`.
- Question 1 (lines 67–70):
  `Papers.arxiv_2203_13833.exists_graph_half_maxDegree_add_one_le_and_vs_lt_ivs`,
  `Papers.arxiv_2203_13833.half_add_one_lt_chromaticStabilityThreshold`,
  `Papers.arxiv_2203_13833.not_forall_chromaticStabilityThreshold_le_half_add_one`.
- Theorem 2 (lines 73–80) and Section 5 proof (lines 538–555):
  - Part 1 (lines 76, 539–540):
    `Papers.arxiv_2203_13833.chromaticStabilityThreshold_eq_self_of_three_le_of_le_ten`.
  - Part 2 (lines 77, 543–552):
    `Papers.arxiv_2203_13833.sub_brooksThresholdK_add_one_le_chromaticStabilityThreshold`,
    `Papers.arxiv_2203_13833.chromaticStabilityThreshold_six_lt`,
    `Papers.arxiv_2203_13833.chromaticStabilityThreshold_twelve`,
    and the interval/infinitude theorems
    `sub_brooksThresholdK_add_two_le_chromaticStabilityThreshold_of_interval` and
    `infinite_sub_brooksThresholdK_add_two_le_chromaticStabilityThreshold`.
  - Part 3 (lines 78, 554) and combined statement:
    `Papers.arxiv_2203_13833.exists_chromaticStabilityThreshold_le_sub_brooksThresholdK_add_two`,
    `Papers.arxiv_2203_13833.exists_chromaticStabilityThreshold_eq_or_eq`,
    `Papers.arxiv_2203_13833.chromaticStabilityThreshold_summary`.

## Formalization notes

Theorem 2 is completely true as stated. In its proof of the second part on lines 550–552 of
`ivs5.tex`, the interval calculation writes `k ≥ 1` with `(k + 1)(k + 2) ≤ Δ ≤ k^2 + 4k + 1` and
checks `χ + ⌈χ / ⌈√χ⌉⌉ - 2 ≤ Δ` rather than Proposition 9's
`χ + max{1, ⌈χ / ⌈√χ⌉⌉ - 2} ≤ Δ`. At `k = 1` (`Δ = 6`), `brooksThresholdK 6 = 1` and
`f(6) = 6 < 7 = Δ + 2 - k_Δ` (`Papers.arxiv_2203_13833.chromaticStabilityThreshold_six_lt`);
for every `k ≥ 2`, `1 ≤ k - 1` holds and the interval bound holds unconditionally (see
`sub_brooksThresholdK_add_two_le_chromaticStabilityThreshold_of_interval`),
yielding infinitely many `Δ` with `f(Δ) ≥ Δ + 2 - k_Δ`. Also, where Proposition 9 produces a graph
of maximum degree `≤ Δ`, taking the disjoint union with a star $K_{1,\Delta}$
(`Papers.arxiv_2203_13833.le_chromaticStabilityThreshold_of_maxDegree_le`) achieves exact maximum
degree `Δ` without altering `χ ≥ 3`, `vs_χ`, or `ivs_χ`.
-/

public section

namespace Papers.arxiv_2203_13833

open SimpleGraph
open scoped Finset

/-! ### 1. Chromatic Vertex Stability Threshold `f(Δ)` and Degree-Padding API -/

section ThresholdAPI

private def transferAlongEquiv {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) : SimpleGraph W where
  Adj u v := G.Adj (e.symm u) (e.symm v)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h⟩

private instance instDecidableRelTransferAlongEquiv {V W : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : V ≃ W) : DecidableRel (transferAlongEquiv G e).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj (e.symm u) (e.symm v)))

private def isoTransferAlongEquiv {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    G ≃g transferAlongEquiv G e where
  toEquiv := e
  map_rel_iff' := by simp [transferAlongEquiv]

/-- Predicate expressing that `m` is an upper threshold at maximum degree `Δ` for equality of
chromatic vertex stability and independent chromatic vertex stability: every finite simple graph
`G` of maximum degree `Δ` with `(m : ℕ∞) ≤ G.chromaticNumber` satisfies
`G.chromaticVertexStability = G.indepChromaticVertexStability`. -/
def IsChromaticStabilityThreshold (Δ m : ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.maxDegree = Δ → (m : ℕ∞) ≤ G.chromaticNumber →
    G.chromaticVertexStability = G.indepChromaticVertexStability

/-- Definitional expansion of `IsChromaticStabilityThreshold`. -/
lemma isChromaticStabilityThreshold_def (Δ m : ℕ) :
    IsChromaticStabilityThreshold Δ m =
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.maxDegree = Δ → (m : ℕ∞) ≤ G.chromaticNumber →
        G.chromaticVertexStability = G.indepChromaticVertexStability) := by rfl

@[simp, grind =]
theorem isChromaticStabilityThreshold_iff {Δ m : ℕ} :
    IsChromaticStabilityThreshold Δ m ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.maxDegree = Δ → (m : ℕ∞) ≤ G.chromaticNumber →
        G.chromaticVertexStability = G.indepChromaticVertexStability := by rfl

/-- The chromatic vertex stability threshold function `f(Δ)`: the smallest `m : ℕ` such that every
finite simple graph `G` of maximum degree `Δ` and chromatic number at least `m` satisfies
`G.chromaticVertexStability = G.indepChromaticVertexStability`. -/
noncomputable def chromaticStabilityThreshold (Δ : ℕ) : ℕ :=
  sInf {m : ℕ | IsChromaticStabilityThreshold Δ m}

/-- Definitional expansion of `chromaticStabilityThreshold`. -/
lemma chromaticStabilityThreshold_def (Δ : ℕ) :
    chromaticStabilityThreshold Δ = sInf {m : ℕ | IsChromaticStabilityThreshold Δ m} := by rfl

/-- Universe-polymorphic characterization of `IsChromaticStabilityThreshold Δ m` over all finite
vertex types `V : Type u`. -/
theorem isChromaticStabilityThreshold_iff_forall_fintype.{u} {Δ m : ℕ} :
    IsChromaticStabilityThreshold Δ m ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.maxDegree = Δ → (m : ℕ∞) ≤ G.chromaticNumber →
        G.chromaticVertexStability = G.indepChromaticVertexStability := by
  rw [isChromaticStabilityThreshold_iff]
  refine ⟨fun h {V} _ G _ hdeg hchi ↦ ?_, fun h n G _ hdeg hchi ↦ ?_⟩
  · let e := Fintype.equivFin V
    let iso := isoTransferAlongEquiv G e
    have hdeg' : (transferAlongEquiv G e).maxDegree = Δ :=
      iso.symm.maxDegree_eq.trans hdeg
    have hchi' : (m : ℕ∞) ≤ (transferAlongEquiv G e).chromaticNumber :=
      hchi.trans_eq (chromaticNumber_congr iso)
    exact iso.chromaticVertexStability_eq.trans <|
      (h (Fintype.card V) (transferAlongEquiv G e) hdeg' hchi').trans
        iso.symm.indepChromaticVertexStability_eq
  · let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let iso := isoTransferAlongEquiv G e
    have hdeg' : (transferAlongEquiv G e).maxDegree = Δ :=
      iso.symm.maxDegree_eq.trans hdeg
    have hchi' : (m : ℕ∞) ≤ (transferAlongEquiv G e).chromaticNumber :=
      hchi.trans_eq (chromaticNumber_congr iso)
    exact iso.chromaticVertexStability_eq.trans <|
      (h (transferAlongEquiv G e) hdeg' hchi').trans
        iso.symm.indepChromaticVertexStability_eq

/-- Upward monotonicity of `IsChromaticStabilityThreshold Δ` in the chromatic threshold `m`. -/
theorem IsChromaticStabilityThreshold.mono {Δ m₁ m₂ : ℕ}
    (h : IsChromaticStabilityThreshold Δ m₁) (hle : m₁ ≤ m₂) :
    IsChromaticStabilityThreshold Δ m₂ :=
  isChromaticStabilityThreshold_iff.mpr fun n G _ hdeg hchi ↦
    isChromaticStabilityThreshold_iff.mp h n G hdeg
      ((Nat.cast_le (α := ℕ∞).mpr hle).trans hchi)

/-- Every finite simple graph `G` with `G.maxDegree = Δ` and `(Δ : ℕ∞) ≤ G.chromaticNumber`
satisfies `G.chromaticVertexStability = G.indepChromaticVertexStability`. -/
theorem isChromaticStabilityThreshold_self (Δ : ℕ) : IsChromaticStabilityThreshold Δ Δ :=
  isChromaticStabilityThreshold_iff.mpr fun _ _ _ hdeg hchi ↦
    chromaticVertexStability_eq_indepChromaticVertexStability_of_maxDegree_le (hdeg ▸ hchi)

/-- Nonemptiness of `{m : ℕ | IsChromaticStabilityThreshold Δ m}`, guarding `sInf` evaluation in
`chromaticStabilityThreshold`. -/
theorem chromaticStabilityThreshold_set_nonempty (Δ : ℕ) :
    {m : ℕ | IsChromaticStabilityThreshold Δ m}.Nonempty :=
  ⟨Δ, isChromaticStabilityThreshold_self Δ⟩

/-- `chromaticStabilityThreshold Δ` is the least element of
`{m : ℕ | IsChromaticStabilityThreshold Δ m}`. -/
theorem isLeast_chromaticStabilityThreshold (Δ : ℕ) :
    IsLeast {m : ℕ | IsChromaticStabilityThreshold Δ m} (chromaticStabilityThreshold Δ) := by
  rw [chromaticStabilityThreshold_def]
  exact ⟨Nat.sInf_mem (chromaticStabilityThreshold_set_nonempty Δ), fun _ hm ↦ Nat.sInf_le hm⟩

/-- `chromaticStabilityThreshold Δ ≤ m` holds if and only if `IsChromaticStabilityThreshold Δ m`. -/
theorem chromaticStabilityThreshold_le_iff {Δ m : ℕ} :
    chromaticStabilityThreshold Δ ≤ m ↔ IsChromaticStabilityThreshold Δ m :=
  ⟨fun hle ↦ (isLeast_chromaticStabilityThreshold Δ).1.mono hle,
    fun hm ↦ (isLeast_chromaticStabilityThreshold Δ).2 hm⟩

/-- `m < chromaticStabilityThreshold Δ` holds if and only if
`¬ IsChromaticStabilityThreshold Δ m`. -/
theorem lt_chromaticStabilityThreshold_iff {Δ m : ℕ} :
    m < chromaticStabilityThreshold Δ ↔ ¬ IsChromaticStabilityThreshold Δ m := by
  rw [← not_le, chromaticStabilityThreshold_le_iff]

/-- For every natural number `Δ`, `chromaticStabilityThreshold Δ ≤ Δ`. -/
theorem chromaticStabilityThreshold_le_self (Δ : ℕ) : chromaticStabilityThreshold Δ ≤ Δ :=
  chromaticStabilityThreshold_le_iff.mpr (isChromaticStabilityThreshold_self Δ)

/-- Lower-bound witness principle for `chromaticStabilityThreshold Δ`: if a finite simple graph `G`
has `G.maxDegree = Δ`, `G.chromaticNumber = χ`, and
`G.chromaticVertexStability < G.indepChromaticVertexStability`, then
`χ + 1 ≤ chromaticStabilityThreshold Δ`. -/
theorem le_chromaticStabilityThreshold_of_exists_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ χ : ℕ}
    (hdeg : G.maxDegree = Δ) (hchi : G.chromaticNumber = (χ : ℕ))
    (hlt : G.chromaticVertexStability < G.indepChromaticVertexStability) :
    χ + 1 ≤ chromaticStabilityThreshold Δ := by
  refine Nat.succ_le_of_lt (lt_chromaticStabilityThreshold_iff.mpr fun hthresh ↦ hlt.ne ?_)
  exact isChromaticStabilityThreshold_iff_forall_fintype.mp hthresh G hdeg hchi.symm.le

/-- Computable decidable adjacency instance on `completeBipartiteGraph V W`. -/
local instance instDecidableRelCompleteBipartiteGraph (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj
  | .inl _, .inl _ => isFalse (by simp)
  | .inl _, .inr _ => isTrue (by simp)
  | .inr _, .inl _ => isTrue (by simp)
  | .inr _, .inr _ => isFalse (by simp)

private lemma colorable_two_completeBipartiteGraph (V W : Type*) :
    (completeBipartiteGraph V W).Colorable 2 := by
  refine ⟨Coloring.mk (fun | .inl _ => 0 | .inr _ => 1) fun {x y} hadj heq ↦ ?_⟩
  rcases x with _ | _ <;> rcases y with _ | _ <;> simp at hadj heq

private lemma maxDegree_completeBipartiteGraph_one (Δ : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin Δ)).maxDegree = Δ := by
  let H := completeBipartiteGraph (Fin 1) (Fin Δ)
  have hdeg0 : H.degree (.inl 0) = Δ := by
    have heq : H.neighborFinset (.inl 0) = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (a | b) <;> simp [H]
    rw [← card_neighborFinset_eq_degree, heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  refine le_antisymm (H.maxDegree_le_of_forall_degree_le Δ ?_)
    (hdeg0.symm.trans_le (H.degree_le_maxDegree (.inl 0)))
  rintro (a | b)
  · rw [Fin.eq_zero a, hdeg0]
  · have heq : H.neighborFinset (.inr b) = {.inl 0} := by
      ext (a | b') <;> simp [H, Fin.eq_zero]
    rw [← card_neighborFinset_eq_degree, heq, Finset.card_singleton]
    have hb := b.isLt
    omega

/-- Star-padding lower-bound principle: if a finite simple graph `G₀` has `G₀.maxDegree ≤ Δ`,
`G₀.chromaticNumber = χ` with `3 ≤ χ`, and
`G₀.chromaticVertexStability < G₀.indepChromaticVertexStability`, then taking the disjoint union
`G₀ ⊕g completeBipartiteGraph (Fin 1) (Fin Δ)` realizes exact maximum degree `Δ` while preserving
`chromaticNumber`, `chromaticVertexStability`, and `indepChromaticVertexStability`, yielding
`χ + 1 ≤ chromaticStabilityThreshold Δ`. -/
theorem le_chromaticStabilityThreshold_of_maxDegree_le {V : Type*} [Fintype V]
    (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] {Δ χ : ℕ}
    (hdeg : G₀.maxDegree ≤ Δ) (hχ : 3 ≤ χ) (hchi : G₀.chromaticNumber = (χ : ℕ))
    (hlt : G₀.chromaticVertexStability < G₀.indepChromaticVertexStability) :
    χ + 1 ≤ chromaticStabilityThreshold Δ := by
  let H := completeBipartiteGraph (Fin 1) (Fin Δ)
  have hH_lt : H.chromaticNumber < G₀.chromaticNumber := by
    have hH_le : H.chromaticNumber ≤ (2 : ℕ) :=
      (colorable_two_completeBipartiteGraph (Fin 1) (Fin Δ)).chromaticNumber_le
    exact hH_le.trans_lt (hchi.symm ▸ Nat.cast_lt.mpr (by omega : 2 < χ))
  have hsum_deg : (G₀ ⊕g H).maxDegree = Δ := by
    rw [maxDegree_sum, maxDegree_completeBipartiteGraph_one, max_eq_right hdeg]
  have hsum_chi : (G₀ ⊕g H).chromaticNumber = (χ : ℕ) :=
    (chromaticNumber_sum_eq_left_of_lt hH_lt).trans hchi
  have hsum_lt : (G₀ ⊕g H).chromaticVertexStability < (G₀ ⊕g H).indepChromaticVertexStability := by
    rwa [chromaticVertexStability_sum_eq_left_of_lt hH_lt,
      indepChromaticVertexStability_sum_eq_left_of_lt hH_lt]
  exact le_chromaticStabilityThreshold_of_exists_lt (G₀ ⊕g H) hsum_deg hsum_chi hsum_lt

/-- For `Δ ≤ 2`, every finite simple graph of maximum degree `Δ` consists of paths, cycles, and
isolated vertices, so `chromaticVertexStability = indepChromaticVertexStability` unconditionally and
`chromaticStabilityThreshold Δ = 0`. -/
theorem chromaticStabilityThreshold_eq_zero_of_le_two {Δ : ℕ} (hΔ : Δ ≤ 2) :
    chromaticStabilityThreshold Δ = 0 :=
  Nat.eq_zero_of_le_zero <| chromaticStabilityThreshold_le_iff.mpr <|
    isChromaticStabilityThreshold_iff.mpr fun _ _ _ hdeg _ ↦
      chromaticVertexStability_eq_indepChromaticVertexStability_of_maxDegree_le_two
        (hdeg.trans_le hΔ)

end ThresholdAPI

/-! ### 2. Exact Regime `3 ≤ Δ ≤ 10` and `12`-Vertex Counterexample -/

section SmallDegreeAndBenchmark

private lemma ceil_div_ceil_sqrt_le_three_of_le_nine {χ : ℕ} (hlo : 4 ≤ χ) (hhi : χ ≤ 9) :
    ⌈(χ : ℝ) / (⌈Real.sqrt (χ : ℝ)⌉₊ : ℝ)⌉₊ ≤ 3 := by
  rw [ceil_div_ceil_sqrt_eq (by omega)]
  obtain ⟨hlt_sq, hle_sq⟩ := ceil_sqrt_sq_bounds (by omega : 1 ≤ χ)
  set a := ⌈Real.sqrt (χ : ℝ)⌉₊
  have ha2 : 2 ≤ a := by nlinarith
  obtain ⟨t, ht⟩ : ∃ t, a = t + 2 := ⟨a - 2, by omega⟩
  rw [ht, show t + 2 - 1 = t + 1 by omega] at hlt_sq
  have ht1 : t ≤ 1 := by nlinarith
  rw [ht] at hle_sq ⊢
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> omega

/-- For every integer `3 ≤ Δ ≤ 10`, `chromaticStabilityThreshold Δ = Δ`. -/
theorem chromaticStabilityThreshold_eq_self_of_three_le_of_le_ten {Δ : ℕ}
    (hlo : 3 ≤ Δ) (hhi : Δ ≤ 10) : chromaticStabilityThreshold Δ = Δ := by
  refine le_antisymm (chromaticStabilityThreshold_le_self Δ) ?_
  by_cases h4 : Δ ≤ 4
  · obtain ⟨n, G, instDec, hdeg, _, hchi, hvs, hlt, hivs⟩ :=
      exists_graph_constr1_of_three_le hlo
    have hparam : ⌈(2 : ℝ) / 3 * (Δ + 1)⌉₊ - 1 = Δ - 1 := by
      rw [← constr1CliqueParam_eq_ceil, constr1CliqueParam_def]
      omega
    rw [hparam] at hchi
    have hlt_vs : G.chromaticVertexStability < G.indepChromaticVertexStability := by
      rwa [hvs, ← hivs]
    have hge := @le_chromaticStabilityThreshold_of_exists_lt (Fin n) _ G instDec Δ (Δ - 1)
      hdeg hchi hlt_vs
    omega
  · obtain ⟨n, G, instDec, _, hchi, hdeg, hlt⟩ :=
      exists_graph_chi_add_sqrt_bound_fin (χ := Δ - 1) (by omega)
    have hb : ⌈((Δ - 1 : ℕ) : ℝ) / (⌈Real.sqrt ((Δ - 1 : ℕ) : ℝ)⌉₊ : ℝ)⌉₊ ≤ 3 :=
      ceil_div_ceil_sqrt_le_three_of_le_nine (by omega) (by omega)
    have hdeg_eq : G.maxDegree = Δ := by omega
    have hge := @le_chromaticStabilityThreshold_of_exists_lt (Fin n) _ G instDec Δ (Δ - 1)
      hdeg_eq hchi hlt
    omega

/-- Explicit `12`-vertex counterexample (`fig5Graph` on `Fin 12` with `maxDegree = 5`,
`chromaticNumber = 4 ≥ 5 / 2 + 1`, `chromaticVertexStability = 2`, and
`indepChromaticVertexStability = 3`) refuting the universal graph statement that
`(G.maxDegree : ℝ) / 2 + 1 ≤ G.chromaticNumber` forces equality of chromatic vertex stability and
independent chromatic vertex stability. -/
theorem exists_graph_half_maxDegree_add_one_le_and_vs_lt_ivs :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (χ : ℕ),
      G.maxDegree = 5 ∧ G.chromaticNumber = (χ : ℕ) ∧
      (G.maxDegree : ℝ) / 2 + 1 ≤ (χ : ℝ) ∧
      G.chromaticVertexStability < G.indepChromaticVertexStability := by
  refine ⟨12, fig5Graph, inferInstance, 4, maxDegree_fig5Graph, chromaticNumber_fig5Graph, ?_, ?_⟩
  · rw [maxDegree_fig5Graph]
    norm_num
  · rw [chromaticVertexStability_fig5Graph, indepChromaticVertexStability_fig5Graph]
    decide

end SmallDegreeAndBenchmark

/-! ### 3. Asymptotic Lower Bounds (`Δ > 10`) and Full Pointwise Disproof of `f(Δ) ≤ Δ / 2 + 1` -/

section AsymptoticLowerBounds

/-- For every `10 < Δ`, `(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ chromaticStabilityThreshold Δ`. -/
theorem sub_brooksThresholdK_add_one_le_chromaticStabilityThreshold {Δ : ℕ} (hΔ : 10 < Δ) :
    (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ chromaticStabilityThreshold Δ := by
  have hk1_int : 1 ≤ brooksThresholdK Δ := one_le_brooksThresholdK_iff.mpr (by omega)
  have hmul_lo := mul_le_of_brooksThresholdK Δ
  have hmul_hi := lt_mul_of_brooksThresholdK Δ
  set k : ℕ := (brooksThresholdK Δ).toNat
  have hk_cast : (k : ℤ) = brooksThresholdK Δ := Int.toNat_of_nonneg (by omega)
  have hk1 : 1 ≤ k := by omega
  have hΔ_lo : (k + 1) * (k + 2) ≤ Δ := by exact_mod_cast (hk_cast ▸ hmul_lo)
  have hΔ_hi : Δ < (k + 2) * (k + 3) := by exact_mod_cast (hk_cast ▸ hmul_hi)
  have hk_add : k + 4 ≤ Δ := by nlinarith
  have hχ4 : 4 ≤ Δ - k := by omega
  set χ : ℕ := Δ - k
  obtain ⟨n, G₀, instDec, _, hchi, hdeg, hlt⟩ := exists_graph_chi_add_sqrt_bound_fin hχ4
  rw [ceil_div_ceil_sqrt_eq (by omega)] at hdeg
  obtain ⟨_, hle_sq⟩ := ceil_sqrt_sq_bounds (by omega : 1 ≤ χ)
  set a := ⌈Real.sqrt (χ : ℝ)⌉₊
  have ha_pos : 0 < a := by nlinarith
  have hχ_mul : χ ≤ (k + 2) * a := by
    rcases le_or_gt a (k + 2) with ha_le | ha_gt
    · exact hle_sq.trans (by rw [sq]; exact Nat.mul_le_mul_right a ha_le)
    · have hk3 : k + 3 ≤ a := ha_gt
      have hprod : (k + 2) * (k + 3) ≤ (k + 2) * a := Nat.mul_le_mul_left (k + 2) hk3
      omega
  have hb_le : (χ + a - 1) / a ≤ k + 2 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul ha_pos).mpr (by rw [Nat.succ_mul]; omega))
  have hdeg_le : G₀.maxDegree ≤ Δ := by omega
  have hthresh := @le_chromaticStabilityThreshold_of_maxDegree_le (Fin n) _ G₀ instDec Δ χ
    hdeg_le (by omega) hchi hlt
  omega

/-- For every integer `2 ≤ k` and every `Δ` in the interval
`(k + 1) * (k + 2) ≤ Δ ≤ k ^ 2 + 4 * k + 1`, one has
`(Δ : ℤ) + 2 - brooksThresholdK Δ ≤ chromaticStabilityThreshold Δ`. -/
theorem sub_brooksThresholdK_add_two_le_chromaticStabilityThreshold_of_interval {k Δ : ℕ}
    (hk : 2 ≤ k) (hlo : (k + 1) * (k + 2) ≤ Δ) (hhi : Δ ≤ k ^ 2 + 4 * k + 1) :
    (Δ : ℤ) + 2 - brooksThresholdK Δ ≤ chromaticStabilityThreshold Δ := by
  have hk_eq : brooksThresholdK Δ = (k : ℤ) := by
    rw [brooksThresholdK_eq_iff (by omega : -1 ≤ (k : ℤ))]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast (by nlinarith : Δ < (k + 2) * (k + 3))⟩
  have hk_add : k + 4 ≤ Δ := by nlinarith
  set χ : ℕ := Δ - k + 1
  have hχ_eq : χ + k = Δ + 1 := by omega
  have hχ4 : 4 ≤ χ := by omega
  have hχ_gt : (k + 1) ^ 2 < χ := by nlinarith
  have hχ_le : χ ≤ (k + 1) * (k + 2) := by nlinarith
  obtain ⟨n, G₀, instDec, _, hchi, hdeg, hlt⟩ := exists_graph_chi_add_sqrt_bound_fin hχ4
  rw [ceil_div_ceil_sqrt_eq (by omega)] at hdeg
  obtain ⟨hlt_sq, hle_sq⟩ := ceil_sqrt_sq_bounds (by omega : 1 ≤ χ)
  set a := ⌈Real.sqrt (χ : ℝ)⌉₊
  have ha_ge : k + 2 ≤ a := by nlinarith
  obtain ⟨t, ht⟩ : ∃ t, a = t + 1 := ⟨a - 1, by omega⟩
  rw [ht, Nat.add_sub_cancel] at hlt_sq
  have ht_le : t ≤ k + 1 := by nlinarith
  have ha_eq : a = k + 2 := by omega
  have hb_le : (χ + a - 1) / a ≤ k + 1 := by
    rw [ha_eq]
    exact Nat.le_of_lt_succ
      ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.succ_mul]; omega))
  have hdeg_le : G₀.maxDegree ≤ Δ := by omega
  have hthresh := @le_chromaticStabilityThreshold_of_maxDegree_le (Fin n) _ G₀ instDec Δ χ
    hdeg_le (by omega) hchi hlt
  omega

/-- Sharpness of `2 ≤ k` in
`sub_brooksThresholdK_add_two_le_chromaticStabilityThreshold_of_interval`: at `k = 1`, `Δ = 6` lies
in `(1 + 1) * (1 + 2) ≤ 6 ≤ 1 ^ 2 + 4 * 1 + 1`, yet `chromaticStabilityThreshold 6 = 6 < 7 =
6 + 2 - brooksThresholdK 6`. -/
theorem chromaticStabilityThreshold_six_lt :
    (chromaticStabilityThreshold 6 : ℤ) < (6 : ℤ) + 2 - brooksThresholdK 6 := by
  rw [chromaticStabilityThreshold_eq_self_of_three_le_of_le_ten (by decide) (by decide),
    brooksThresholdK_eq_one_of_le (by decide) (by decide)]
  decide

/-- There are infinitely many natural numbers `Δ` satisfying
`(Δ : ℤ) + 2 - brooksThresholdK Δ ≤ chromaticStabilityThreshold Δ`. -/
theorem infinite_sub_brooksThresholdK_add_two_le_chromaticStabilityThreshold :
    {Δ : ℕ | (Δ : ℤ) + 2 - brooksThresholdK Δ ≤ chromaticStabilityThreshold Δ}.Infinite := by
  let g : ℕ → ℕ := fun t ↦ (t + 3) * (t + 4)
  have hg_strict : StrictMono g := fun a b hab ↦ by dsimp [g]; nlinarith
  refine Set.infinite_of_injective_forall_mem hg_strict.injective fun t ↦ ?_
  exact sub_brooksThresholdK_add_two_le_chromaticStabilityThreshold_of_interval
    (k := t + 2) (by omega) (by dsimp [g]; nlinarith) (by dsimp [g]; nlinarith)

/-- Exact evaluation `chromaticStabilityThreshold 12 = 12` in the `Δ > 10` regime (`k_12 = 2`). -/
theorem chromaticStabilityThreshold_twelve : chromaticStabilityThreshold 12 = 12 := by
  have hle := chromaticStabilityThreshold_le_self 12
  have hge := sub_brooksThresholdK_add_two_le_chromaticStabilityThreshold_of_interval
    (k := 2) (Δ := 12) (by decide) (by decide) (by decide)
  have hk12 : brooksThresholdK 12 = 2 := brooksThresholdK_add_one_mul_add_two 2
  rw [hk12] at hge
  omega

/-- Pointwise negative resolution of the `(Δ : ℝ) / 2 + 1` threshold question for every `3 ≤ Δ`:
`(Δ : ℝ) / 2 + 1 < chromaticStabilityThreshold Δ`. -/
theorem half_add_one_lt_chromaticStabilityThreshold {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    (Δ : ℝ) / 2 + 1 < (chromaticStabilityThreshold Δ : ℝ) := by
  rcases le_or_gt Δ 10 with hle10 | hgt10
  · rw [chromaticStabilityThreshold_eq_self_of_three_le_of_le_ten hΔ hle10]
    have hΔ_real : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  · have hge := sub_brooksThresholdK_add_one_le_chromaticStabilityThreshold hgt10
    have hk1 : 1 ≤ brooksThresholdK Δ := one_le_brooksThresholdK_iff.mpr (by omega)
    have hmul := mul_le_of_brooksThresholdK Δ
    have htwo : (Δ : ℤ) + 2 < 2 * (chromaticStabilityThreshold Δ : ℤ) := by nlinarith
    have htwo_real : ((Δ : ℝ) + 2) < 2 * (chromaticStabilityThreshold Δ : ℝ) := by
      exact_mod_cast htwo
    linarith

/-- Disproof of the universal bound `∀ Δ, chromaticStabilityThreshold Δ ≤ Δ / 2 + 1`. -/
theorem not_forall_chromaticStabilityThreshold_le_half_add_one :
    ¬ ∀ Δ : ℕ, (chromaticStabilityThreshold Δ : ℝ) ≤ (Δ : ℝ) / 2 + 1 :=
  fun h ↦ (half_add_one_lt_chromaticStabilityThreshold (Δ := 3) (by decide)).not_ge (h 3)

end AsymptoticLowerBounds

/-! ### 4. Asymptotic Upper Bound, Two-Value Window, and Main Summary Theorem -/

section SummaryTheorem

/-- For all sufficiently large `Δ`,
`(chromaticStabilityThreshold Δ : ℤ) ≤ (Δ : ℤ) + 2 - brooksThresholdK Δ`. -/
theorem exists_chromaticStabilityThreshold_le_sub_brooksThresholdK_add_two :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      (chromaticStabilityThreshold Δ : ℤ) ≤ (Δ : ℤ) + 2 - brooksThresholdK Δ := by
  obtain ⟨Δ₀, hUB⟩ := exists_chromaticVertexStability_eq_indep_of_brooksThresholdK
  refine ⟨Δ₀, fun {Δ} hΔ ↦ ?_⟩
  have hk_lt : brooksThresholdK Δ < (Δ : ℤ) := brooksThresholdK_lt_natCast Δ
  set m : ℕ := ((Δ : ℤ) + 2 - brooksThresholdK Δ).toNat
  have hm_cast : (m : ℤ) = (Δ : ℤ) + 2 - brooksThresholdK Δ := Int.toNat_of_nonneg (by omega)
  have hm_pos : 1 ≤ m := by omega
  rw [← hm_cast]
  refine Nat.cast_le.mpr (chromaticStabilityThreshold_le_iff.mpr ?_)
  refine isChromaticStabilityThreshold_iff.mpr fun n G _ hdeg hchi_ge ↦ ?_
  have hne_top : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.colorable_of_fintype.chromaticNumber_le
  set q : ℕ := G.chromaticNumber.toNat
  have hchi_q : G.chromaticNumber = (q : ℕ) := (ENat.natCast_toNat_eq_self.mpr hne_top).symm
  have hmq : m ≤ q := Nat.cast_le.mp (hchi_q ▸ hchi_ge)
  have hchi_c : G.chromaticNumber = ((q - 1) + 1 : ℕ) := by
    rw [hchi_q]
    exact congrArg Nat.cast (by omega : q = (q - 1) + 1)
  exact hUB hΔ G hdeg (by omega) hchi_c

/-- For all sufficiently large `Δ`, `chromaticStabilityThreshold Δ` takes one of at most two
values: `(Δ : ℤ) + 1 - brooksThresholdK Δ` or `(Δ : ℤ) + 2 - brooksThresholdK Δ`. -/
theorem exists_chromaticStabilityThreshold_eq_or_eq :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      (chromaticStabilityThreshold Δ : ℤ) = (Δ : ℤ) + 1 - brooksThresholdK Δ ∨
        (chromaticStabilityThreshold Δ : ℤ) = (Δ : ℤ) + 2 - brooksThresholdK Δ := by
  obtain ⟨Δ₀, hUB⟩ := exists_chromaticStabilityThreshold_le_sub_brooksThresholdK_add_two
  refine ⟨max Δ₀ 11, fun {Δ} hΔ ↦ ?_⟩
  have hlo := sub_brooksThresholdK_add_one_le_chromaticStabilityThreshold
    (lt_of_lt_of_le (by decide : 10 < 11) ((le_max_right Δ₀ 11).trans hΔ))
  have hhi := hUB ((le_max_left Δ₀ 11).trans hΔ)
  omega

/-- Combined three-part summary theorem for `chromaticStabilityThreshold`:
1. `chromaticStabilityThreshold Δ = Δ` for `3 ≤ Δ ≤ 10`;
2. `(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ chromaticStabilityThreshold Δ` for `10 < Δ`, and
   `(Δ : ℤ) + 2 - brooksThresholdK Δ ≤ chromaticStabilityThreshold Δ` for infinitely many `Δ`;
3. `(chromaticStabilityThreshold Δ : ℤ) ≤ (Δ : ℤ) + 2 - brooksThresholdK Δ` for all sufficiently
   large `Δ`. -/
theorem chromaticStabilityThreshold_summary :
    (∀ {Δ : ℕ}, 3 ≤ Δ → Δ ≤ 10 → chromaticStabilityThreshold Δ = Δ) ∧
    ((∀ {Δ : ℕ}, 10 < Δ →
        (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ chromaticStabilityThreshold Δ) ∧
      {Δ : ℕ |
        (Δ : ℤ) + 2 - brooksThresholdK Δ ≤ chromaticStabilityThreshold Δ}.Infinite) ∧
    (∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      (chromaticStabilityThreshold Δ : ℤ) ≤ (Δ : ℤ) + 2 - brooksThresholdK Δ) :=
  ⟨chromaticStabilityThreshold_eq_self_of_three_le_of_le_ten,
    ⟨sub_brooksThresholdK_add_one_le_chromaticStabilityThreshold,
      infinite_sub_brooksThresholdK_add_two_le_chromaticStabilityThreshold⟩,
    exists_chromaticStabilityThreshold_le_sub_brooksThresholdK_add_two⟩

end SummaryTheorem

end Papers.arxiv_2203_13833
