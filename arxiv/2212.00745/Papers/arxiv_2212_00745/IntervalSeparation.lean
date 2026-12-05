module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teeradej Kittipassorn, Thanaporn Sumalroj,
   "Multithreshold multipartite graphs with small parts", arXiv:2212.00745,
   https://arxiv.org/abs/2212.00745, DOI: https://doi.org/10.1016/j.disc.2024.113979. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Multithreshold

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Interval Threshold Separation

Sufficient criteria for constructing `k`-threshold representations from vertex rank assignments
whose edge (or nonedge) rank sums lie in pairwise disjoint closed intervals `[c i, c i + δ i]`
avoided by all complementary pairs, proved under standard Lean axioms for Kittipassorn and
Sumalroj, *Multithreshold multipartite graphs with small parts* (`arXiv:2212.00745`,
`main.tex`):

1. Ordered-interval criteria (`isKThresholdGraph_even_of_interval_avoiding`,
   `isKThresholdGraph_odd_of_interval_avoiding`,
   `isKThresholdGraph_compl_even_of_interval_avoiding`).
2. Unordered pairwise-disjoint finite-family criteria (`isKThresholdGraph_even_of_disjoint_Icc`,
   `isKThresholdGraph_odd_of_disjoint_Icc`, `isKThresholdGraph_compl_even_of_disjoint_Icc`),
   sorting an arbitrary `Fintype`-indexed family of pairwise disjoint closed intervals
   `[x t, x t + w t]`.

## Main declarations

* `Papers.arxiv_2212_00745.isKThresholdGraph_even_of_interval_avoiding`
* `Papers.arxiv_2212_00745.isKThresholdGraph_odd_of_interval_avoiding`
* `Papers.arxiv_2212_00745.isKThresholdGraph_compl_even_of_interval_avoiding`
* `Papers.arxiv_2212_00745.isKThresholdGraph_even_of_disjoint_Icc`
* `Papers.arxiv_2212_00745.isKThresholdGraph_odd_of_disjoint_Icc`
* `Papers.arxiv_2212_00745.isKThresholdGraph_compl_even_of_disjoint_Icc`

## Source correspondence

* `main.tex` (`arXiv:2212.00745`):
  - Interval-separation arguments in the proofs of Theorem `\label{Main theorem K3}` (L487–508,
    L691–701) and Theorem `\label{Main theorem K4}` (L1473–1591, L1649–1710).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_00745

open SimpleGraph

section OrderedIntervals

private noncomputable def intervalThresholds {m : ℕ} (c δ : Fin m → ℝ) (ε : ℝ) :
    Fin (2 * m) → ℝ :=
  fun j ↦
    let i : Fin m := ⟨j.1 / 2, by omega⟩
    if j.1 % 2 = 0 then c i else c i + δ i + ε

private lemma intervalThresholds_even {m : ℕ} (c δ : Fin m → ℝ) (ε : ℝ) (i : Fin m) :
    intervalThresholds c δ ε ⟨2 * i.1, by omega⟩ = c i := by
  have hmod : (2 * i.1) % 2 = 0 := by omega
  simp only [intervalThresholds, hmod, ↓reduceIte]
  exact congrArg c (Fin.ext (Nat.mul_div_right i.1 zero_lt_two))

private lemma intervalThresholds_odd {m : ℕ} (c δ : Fin m → ℝ) (ε : ℝ) (i : Fin m) :
    intervalThresholds c δ ε ⟨2 * i.1 + 1, by omega⟩ = c i + δ i + ε := by
  have hmod : (2 * i.1 + 1) % 2 ≠ 0 := by omega
  simp only [intervalThresholds, hmod, ↓reduceIte]
  have hdiv : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin m) = i := Fin.ext (by
    change (2 * i.1 + 1) / 2 = i.1
    omega)
  rw [hdiv]

private lemma strictMono_intervalThresholds {m : ℕ} {c δ : Fin m → ℝ} {ε : ℝ}
    (hδ : ∀ i : Fin m, 0 ≤ δ i)
    (hgap : ∀ i j : Fin m, i < j → c i + δ i + ε < c j) (hε : 0 < ε) :
    StrictMono (intervalThresholds c δ ε) := by
  intro j₁ j₂ hj
  let i₁ : Fin m := ⟨j₁.1 / 2, by omega⟩
  let i₂ : Fin m := ⟨j₂.1 / 2, by omega⟩
  have hj_nat : j₁.1 < j₂.1 := Fin.lt_def.mp hj
  have hle : i₁.1 ≤ i₂.1 := by dsimp [i₁, i₂]; omega
  rcases hle.eq_or_lt with heq | hlt
  · have hm1 : j₁.1 % 2 = 0 := by dsimp [i₁, i₂] at heq; omega
    have hm2 : j₂.1 % 2 ≠ 0 := by dsimp [i₁, i₂] at heq; omega
    have hi : i₁ = i₂ := Fin.ext heq
    have h1 : intervalThresholds c δ ε j₁ = c i₁ := by
      simp only [intervalThresholds, hm1, ↓reduceIte]; rfl
    have h2 : intervalThresholds c δ ε j₂ = c i₂ + δ i₂ + ε := by
      simp only [intervalThresholds, hm2, ↓reduceIte]; rfl
    rw [h1, h2, hi]
    linarith [hδ i₂]
  · have h1 : intervalThresholds c δ ε j₁ ≤ c i₁ + δ i₁ + ε := by
      dsimp [intervalThresholds]
      split_ifs <;> linarith [hδ i₁]
    have h2 : c i₂ ≤ intervalThresholds c δ ε j₂ := by
      dsimp [intervalThresholds]
      split_ifs <;> linarith [hδ i₂]
    exact h1.trans_lt ((hgap i₁ i₂ (Fin.lt_def.mpr hlt)).trans_le h2)

private lemma isKThresholdRep_intervalThresholds {V : Type*} [Finite V] {G : SimpleGraph V}
    {m : ℕ} {r : V → ℝ} {c δ : Fin m → ℝ}
    (hδ : ∀ i : Fin m, 0 ≤ δ i)
    (hsep : ∀ i j : Fin m, i < j → c i + δ i < c j)
    (hadj : ∀ u v : V, G.Adj u v → ∃ i : Fin m, c i ≤ r u + r v ∧ r u + r v ≤ c i + δ i)
    (hnadj : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      ∀ i : Fin m, r u + r v < c i ∨ c i + δ i < r u + r v) :
    ∃ ε : ℝ, 0 < ε ∧ G.IsKThresholdRep (2 * m) r (intervalThresholds c δ ε) := by
  classical
  let _ := Fintype.ofFinite V
  let s₁ : Finset ℝ :=
    (Finset.univ ×ˢ Finset.univ).image fun p : Fin m × Fin m ↦ c p.2 - (c p.1 + δ p.1)
  let s₂ : Finset ℝ :=
    (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)).image
      fun p : V × V × Fin m ↦ (r p.1 + r p.2.1) - (c p.2.2 + δ p.2.2)
  let gaps : Finset ℝ := (s₁ ∪ s₂).filter (0 < ·)
  let d : ℝ := if h : gaps.Nonempty then gaps.min' h else 1
  have hd_pos : 0 < d := by
    by_cases h : gaps.Nonempty
    · simp only [d, h, ↓reduceDIte]
      exact (Finset.mem_filter.mp (Finset.min'_mem gaps h)).2
    · simp only [d, h, ↓reduceDIte]
      exact zero_lt_one
  let ε : ℝ := d / 2
  have hε : 0 < ε := by positivity
  have hlt_gaps : ∀ x ∈ gaps, ε < x := by
    intro x hx
    have hne : gaps.Nonempty := ⟨x, hx⟩
    have hle : d ≤ x := by simpa only [d, hne, ↓reduceDIte] using Finset.min'_le gaps x hx
    dsimp only [ε]
    linarith
  have hgap : ∀ i j : Fin m, i < j → c i + δ i + ε < c j := by
    intro i j hij
    have hpos : 0 < c j - (c i + δ i) := sub_pos.mpr (hsep i j hij)
    have hmem : c j - (c i + δ i) ∈ gaps := Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, rfl⟩), hpos⟩
    linarith [hlt_gaps _ hmem]
  have hmono : StrictMono (intervalThresholds c δ ε) :=
    strictMono_intervalThresholds hδ hgap hε
  refine ⟨ε, hε, hmono, fun u v huv ↦ ?_⟩
  rw [odd_thresholdCount_iff_exists hmono.monotone]
  constructor
  · intro hadj_uv
    obtain ⟨i, hlo, hhi⟩ := hadj u v hadj_uv
    refine ⟨i.1, by omega, ?_, fun _ ↦ ?_⟩
    · simpa only [intervalThresholds_even] using hlo
    · have hlt : r u + r v < c i + δ i + ε := by linarith
      simpa only [intervalThresholds_odd] using hlt
  · rintro ⟨j, hj, hlo, hhi⟩
    by_contra hna
    let i : Fin m := ⟨j, by omega⟩
    have hlo' : c i ≤ r u + r v := by rwa [← intervalThresholds_even c δ ε i]
    have hhi' : r u + r v < c i + δ i + ε := by
      have hlt := hhi (by omega)
      rwa [intervalThresholds_odd c δ ε i] at hlt
    rcases hnadj u v huv hna i with hlt | hgt
    · linarith
    · have hpos : 0 < (r u + r v) - (c i + δ i) := sub_pos.mpr hgt
      have hmem : (r u + r v) - (c i + δ i) ∈ gaps := Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(u, v, i), Finset.mem_product.mpr ⟨Finset.mem_univ u,
            Finset.mem_product.mpr ⟨Finset.mem_univ v, Finset.mem_univ i⟩⟩, rfl⟩), hpos⟩
      linarith [hlt_gaps _ hmem]

/-- Given `m` separated closed intervals `[c i, c i + δ i]` (`0 ≤ δ i` and `c i + δ i < c j`
for `i < j`) on a finite vertex type `V` such that every edge rank sum `r u + r v` lies in some
`[c i, c i + δ i]` and every nonedge rank sum avoids all `[c i, c i + δ i]`, `G` is a
`(2 * m)`-threshold graph. -/
theorem isKThresholdGraph_even_of_interval_avoiding {V : Type*} [Finite V]
    {G : SimpleGraph V} {m : ℕ} {r : V → ℝ} {c δ : Fin m → ℝ}
    (hδ : ∀ i : Fin m, 0 ≤ δ i)
    (hsep : ∀ i j : Fin m, i < j → c i + δ i < c j)
    (hadj : ∀ u v : V, G.Adj u v → ∃ i : Fin m, c i ≤ r u + r v ∧ r u + r v ≤ c i + δ i)
    (hnadj : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      ∀ i : Fin m, r u + r v < c i ∨ c i + δ i < r u + r v) :
    G.IsKThresholdGraph (2 * m) := by
  obtain ⟨ε, _, hrep⟩ := isKThresholdRep_intervalThresholds hδ hsep hadj hnadj
  exact ⟨r, intervalThresholds c δ ε, hrep⟩

/-- Given `1 ≤ m` and `m` separated closed intervals `[c i, c i + δ i]` on a finite vertex type
`V` such that every edge rank sum lies in some `[c i, c i + δ i]`, every nonedge rank sum avoids
all `[c i, c i + δ i]`, and every distinct pair satisfies `r u + r v ≤ c (m - 1) + δ (m - 1)`,
the final threshold is unneeded and `G` is a `(2 * m - 1)`-threshold graph. -/
theorem isKThresholdGraph_odd_of_interval_avoiding {V : Type*} [Finite V]
    {G : SimpleGraph V} {m : ℕ} (hm : 1 ≤ m) {r : V → ℝ} {c δ : Fin m → ℝ}
    (hδ : ∀ i : Fin m, 0 ≤ δ i)
    (hsep : ∀ i j : Fin m, i < j → c i + δ i < c j)
    (hadj : ∀ u v : V, G.Adj u v → ∃ i : Fin m, c i ≤ r u + r v ∧ r u + r v ≤ c i + δ i)
    (hnadj : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      ∀ i : Fin m, r u + r v < c i ∨ c i + δ i < r u + r v)
    (hhi : ∀ u v : V, u ≠ v → r u + r v ≤ c ⟨m - 1, by omega⟩ + δ ⟨m - 1, by omega⟩) :
    G.IsKThresholdGraph (2 * m - 1) := by
  rcases m with _ | k
  · exact absurd hm (by decide)
  · obtain ⟨ε, hε, hrep⟩ := isKThresholdRep_intervalThresholds hδ hsep hadj hnadj
    let θ : Fin ((2 * k + 1) + 1) → ℝ := intervalThresholds c δ ε
    refine ⟨r, Fin.init θ, hrep.strictMono.comp Fin.strictMono_castSucc, fun u v huv ↦ ?_⟩
    have hlast : r u + r v < θ (Fin.last (2 * k + 1)) := by
      have hle : r u + r v ≤ c ⟨k, Nat.lt_succ_self k⟩ + δ ⟨k, Nat.lt_succ_self k⟩ :=
        hhi u v huv
      have heq : θ (Fin.last (2 * k + 1)) =
          c ⟨k, Nat.lt_succ_self k⟩ + δ ⟨k, Nat.lt_succ_self k⟩ + ε :=
        intervalThresholds_odd c δ ε ⟨k, Nat.lt_succ_self k⟩
      linarith
    rw [← thresholdCount_init_of_lt hlast]
    exact hrep.adj_iff huv

/-- Given `1 ≤ m` and `m + 1` separated closed intervals `[c i, c i + δ i]` on a finite vertex
type `V` such that every nonedge rank sum of `H` lies in some `[c i, c i + δ i]`, every edge
rank sum of `H` avoids all `[c i, c i + δ i]`, and every distinct pair satisfies
`c 0 ≤ r u + r v ≤ c m + δ m`, dropping both outer thresholds of `Hᶜ` gives a
`(2 * m)`-threshold representation of `H`. -/
theorem isKThresholdGraph_compl_even_of_interval_avoiding {V : Type*} [Finite V]
    {H : SimpleGraph V} {m : ℕ} (hm : 1 ≤ m) {r : V → ℝ} {c δ : Fin (m + 1) → ℝ}
    (hδ : ∀ i : Fin (m + 1), 0 ≤ δ i)
    (hsep : ∀ i j : Fin (m + 1), i < j → c i + δ i < c j)
    (hnadj : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
      ∃ i : Fin (m + 1), c i ≤ r u + r v ∧ r u + r v ≤ c i + δ i)
    (hadj : ∀ u v : V, H.Adj u v →
      ∀ i : Fin (m + 1), r u + r v < c i ∨ c i + δ i < r u + r v)
    (hlo : ∀ u v : V, u ≠ v → c 0 ≤ r u + r v)
    (hhi : ∀ u v : V, u ≠ v →
      r u + r v ≤ c ⟨m, Nat.lt_succ_self m⟩ + δ ⟨m, Nat.lt_succ_self m⟩) :
    H.IsKThresholdGraph (2 * m) := by
  rcases m with _ | k
  · exact absurd hm (by decide)
  · obtain ⟨ε, hε, hrep⟩ := isKThresholdRep_intervalThresholds (G := Hᶜ) hδ hsep
      (fun u v huv ↦ by rw [compl_adj] at huv; exact hnadj u v huv.1 huv.2)
      (fun u v huv hna ↦ hadj u v (by simpa [compl_adj, huv] using hna))
    let θ : Fin ((2 * (k + 1) + 1) + 1) → ℝ := intervalThresholds c δ ε
    let θ' : Fin (2 * (k + 1)) → ℝ := Fin.tail (Fin.init θ)
    have hmono' : StrictMono θ' :=
      (hrep.strictMono.comp Fin.strictMono_castSucc).comp Fin.strictMono_succ
    refine ⟨r, θ', hmono', fun u v huv ↦ ?_⟩
    have hlast : r u + r v < θ (Fin.last (2 * (k + 1) + 1)) := by
      have hle := hhi u v huv
      have heq : θ (Fin.last (2 * (k + 1) + 1)) =
          c ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ + δ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ + ε :=
        intervalThresholds_odd c δ ε ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
      linarith
    have hfirst : (Fin.init θ) 0 ≤ r u + r v := by
      have h0 : (Fin.init θ) 0 = c 0 := intervalThresholds_even c δ ε 0
      linarith [hlo u v huv]
    have hcount : thresholdCount θ (r u + r v) = thresholdCount θ' (r u + r v) + 1 := by
      rw [thresholdCount_init_of_lt hlast, thresholdCount_tail_of_le hfirst]
    have hc : H.Adj u v ↔ ¬ Hᶜ.Adj u v := by simp [compl_adj, huv]
    rw [hc, hrep.adj_iff huv, hcount, Nat.not_odd_iff_even, Nat.even_add_one, Nat.not_even_iff_odd]

end OrderedIntervals

section UnorderedDisjointIntervals

private lemma sort_disjoint_Icc_sep {k : ℕ} {x w : Fin k → ℝ}
    (hw : ∀ t : Fin k, 0 ≤ w t)
    (hdisj : Pairwise fun t s : Fin k ↦
      Disjoint (Set.Icc (x t) (x t + w t)) (Set.Icc (x s) (x s + w s))) :
    let σ := Tuple.sort x
    ∀ i j : Fin k, i < j → x (σ i) + w (σ i) < x (σ j) := by
  intro σ i j hij
  have hle : x (σ i) ≤ x (σ j) := Tuple.monotone_sort x hij.le
  have hne : σ i ≠ σ j := σ.injective.ne hij.ne
  by_contra hnot
  have hmem₁ : x (σ j) ∈ Set.Icc (x (σ i)) (x (σ i) + w (σ i)) := ⟨hle, le_of_not_gt hnot⟩
  have hmem₂ : x (σ j) ∈ Set.Icc (x (σ j)) (x (σ j) + w (σ j)) := ⟨le_rfl, by linarith [hw (σ j)]⟩
  exact Set.disjoint_left.mp (hdisj hne) hmem₁ hmem₂

/-- Unordered finite-family `(2 * m)`-threshold criterion: if an `ι`-indexed family of `m`
closed intervals `[x t, x t + w t]` (`0 ≤ w t`) is pairwise disjoint, covers every edge rank sum
of `G`, and is avoided by every nonedge rank sum of `G`, then `G` is a `(2 * m)`-threshold
graph. -/
theorem isKThresholdGraph_even_of_disjoint_Icc {V ι : Type*} [Finite V] [Fintype ι]
    {G : SimpleGraph V} {m : ℕ} (hm_card : Fintype.card ι = m)
    {r : V → ℝ} {x w : ι → ℝ}
    (hw : ∀ t : ι, 0 ≤ w t)
    (hdisj : Pairwise fun t s : ι ↦
      Disjoint (Set.Icc (x t) (x t + w t)) (Set.Icc (x s) (x s + w s)))
    (hadj : ∀ u v : V, G.Adj u v → ∃ t : ι, r u + r v ∈ Set.Icc (x t) (x t + w t))
    (hnadj : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      ∀ t : ι, r u + r v ∉ Set.Icc (x t) (x t + w t)) :
    G.IsKThresholdGraph (2 * m) := by
  classical
  let e : Fin m ≃ ι := (Fintype.equivFinOfCardEq hm_card).symm
  let x' : Fin m → ℝ := x ∘ e
  let w' : Fin m → ℝ := w ∘ e
  let σ := Tuple.sort x'
  have hsep := sort_disjoint_Icc_sep (fun i ↦ hw (e i))
    (fun i j hij ↦ hdisj (e.injective.ne hij))
  refine isKThresholdGraph_even_of_interval_avoiding (r := r)
    (c := x' ∘ σ) (δ := w' ∘ σ) (fun i ↦ hw (e (σ i))) hsep (fun u v huv ↦ ?_)
    fun u v huv hna i ↦ ?_
  · obtain ⟨t, ht⟩ := hadj u v huv
    exact ⟨σ.symm (e.symm t), by simpa [x', w'] using ht⟩
  · have hnot := hnadj u v huv hna (e (σ i))
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    exact hnot

/-- Unordered finite-family `(2 * m - 1)`-threshold criterion: if an `ι`-indexed family of
`m ≥ 1` pairwise disjoint closed intervals `[x t, x t + w t]` covers every edge rank sum of `G`,
is avoided by every nonedge rank sum, and has a strictly greatest interval `t_max` such that
`r u + r v ≤ x t_max + w t_max` for all `u ≠ v`, then `G` is a `(2 * m - 1)`-threshold graph. -/
theorem isKThresholdGraph_odd_of_disjoint_Icc {V ι : Type*} [Finite V] [Fintype ι]
    {G : SimpleGraph V} {m : ℕ} (hm : 1 ≤ m) (hm_card : Fintype.card ι = m)
    {r : V → ℝ} {x w : ι → ℝ} (t_max : ι)
    (hw : ∀ t : ι, 0 ≤ w t)
    (hdisj : Pairwise fun t s : ι ↦
      Disjoint (Set.Icc (x t) (x t + w t)) (Set.Icc (x s) (x s + w s)))
    (hmax : ∀ t : ι, t ≠ t_max → x t < x t_max)
    (hadj : ∀ u v : V, G.Adj u v → ∃ t : ι, r u + r v ∈ Set.Icc (x t) (x t + w t))
    (hnadj : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      ∀ t : ι, r u + r v ∉ Set.Icc (x t) (x t + w t))
    (hhi : ∀ u v : V, u ≠ v → r u + r v ≤ x t_max + w t_max) :
    G.IsKThresholdGraph (2 * m - 1) := by
  classical
  let e : Fin m ≃ ι := (Fintype.equivFinOfCardEq hm_card).symm
  let x' : Fin m → ℝ := x ∘ e
  let w' : Fin m → ℝ := w ∘ e
  let σ := Tuple.sort x'
  have hsep := sort_disjoint_Icc_sep (fun i ↦ hw (e i))
    (fun i j hij ↦ hdisj (e.injective.ne hij))
  let lastIdx : Fin m := ⟨m - 1, by omega⟩
  have hlast_eq : e (σ lastIdx) = t_max := by
    by_contra hne
    have hlt_x : x' (σ lastIdx) < x' (e.symm t_max) := by
      simpa [x'] using hmax (e (σ lastIdx)) hne
    have hle_idx : σ.symm (e.symm t_max) ≤ lastIdx :=
      Fin.le_def.mpr (by have := (σ.symm (e.symm t_max)).isLt; dsimp [lastIdx]; omega)
    have hle_x : x' (σ (σ.symm (e.symm t_max))) ≤ x' (σ lastIdx) :=
      Tuple.monotone_sort x' hle_idx
    simp only [Equiv.apply_symm_apply] at hle_x
    linarith
  refine isKThresholdGraph_odd_of_interval_avoiding hm (r := r)
    (c := x' ∘ σ) (δ := w' ∘ σ) (fun i ↦ hw (e (σ i))) hsep
    (fun u v huv ↦ by
      obtain ⟨t, ht⟩ := hadj u v huv
      exact ⟨σ.symm (e.symm t), by simpa [x', w'] using ht⟩)
    (fun u v huv hna i ↦ by
      have hnot := hnadj u v huv hna (e (σ i))
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      exact hnot)
    fun u v huv ↦ by simpa [x', w', lastIdx, hlast_eq] using hhi u v huv

/-- Unordered finite-family complementary `(2 * m)`-threshold criterion: if an `ι`-indexed family
of `m + 1` pairwise disjoint closed intervals `[x t, x t + w t]` (`1 ≤ m`) covers every nonedge
rank sum of `H`, is avoided by every edge rank sum of `H`, and has strictly least and greatest
intervals `t_min`, `t_max` with `x t_min ≤ r u + r v ≤ x t_max + w t_max` for all `u ≠ v`, then
`H` is a `(2 * m)`-threshold graph. -/
theorem isKThresholdGraph_compl_even_of_disjoint_Icc {V ι : Type*} [Finite V] [Fintype ι]
    {H : SimpleGraph V} {m : ℕ} (hm : 1 ≤ m) (hm_card : Fintype.card ι = m + 1)
    {r : V → ℝ} {x w : ι → ℝ} (t_min t_max : ι)
    (hw : ∀ t : ι, 0 ≤ w t)
    (hdisj : Pairwise fun t s : ι ↦
      Disjoint (Set.Icc (x t) (x t + w t)) (Set.Icc (x s) (x s + w s)))
    (hmin : ∀ t : ι, t ≠ t_min → x t_min < x t)
    (hmax : ∀ t : ι, t ≠ t_max → x t < x t_max)
    (hnadj : ∀ u v : V, u ≠ v → ¬ H.Adj u v → ∃ t : ι, r u + r v ∈ Set.Icc (x t) (x t + w t))
    (hadj : ∀ u v : V, H.Adj u v → ∀ t : ι, r u + r v ∉ Set.Icc (x t) (x t + w t))
    (hlo : ∀ u v : V, u ≠ v → x t_min ≤ r u + r v)
    (hhi : ∀ u v : V, u ≠ v → r u + r v ≤ x t_max + w t_max) :
    H.IsKThresholdGraph (2 * m) := by
  classical
  let e : Fin (m + 1) ≃ ι := (Fintype.equivFinOfCardEq hm_card).symm
  let x' : Fin (m + 1) → ℝ := x ∘ e
  let w' : Fin (m + 1) → ℝ := w ∘ e
  let σ := Tuple.sort x'
  have hsep := sort_disjoint_Icc_sep (fun i ↦ hw (e i))
    (fun i j hij ↦ hdisj (e.injective.ne hij))
  have hfirst_eq : e (σ 0) = t_min := by
    by_contra hne
    have hlt_x : x' (e.symm t_min) < x' (σ 0) := by
      simpa [x'] using hmin (e (σ 0)) hne
    have hle_x : x' (σ 0) ≤ x' (σ (σ.symm (e.symm t_min))) :=
      Tuple.monotone_sort x' (Fin.zero_le _)
    simp only [Equiv.apply_symm_apply] at hle_x
    linarith
  let lastIdx : Fin (m + 1) := ⟨m, Nat.lt_succ_iff.mpr le_rfl⟩
  have hlast_eq : e (σ lastIdx) = t_max := by
    by_contra hne
    have hlt_x : x' (σ lastIdx) < x' (e.symm t_max) := by
      simpa [x'] using hmax (e (σ lastIdx)) hne
    have hle_idx : σ.symm (e.symm t_max) ≤ lastIdx :=
      Fin.le_def.mpr (Nat.lt_succ_iff.mp (σ.symm (e.symm t_max)).isLt)
    have hle_x : x' (σ (σ.symm (e.symm t_max))) ≤ x' (σ lastIdx) :=
      Tuple.monotone_sort x' hle_idx
    simp only [Equiv.apply_symm_apply] at hle_x
    linarith
  refine isKThresholdGraph_compl_even_of_interval_avoiding hm (r := r)
    (c := x' ∘ σ) (δ := w' ∘ σ) (fun i ↦ hw (e (σ i))) hsep
    (fun u v huv hna ↦ by
      obtain ⟨t, ht⟩ := hnadj u v huv hna
      exact ⟨σ.symm (e.symm t), by simpa [x', w'] using ht⟩)
    (fun u v hadj_uv i ↦ by
      have hnot := hadj u v hadj_uv (e (σ i))
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      exact hnot)
    (fun u v huv ↦ by simpa [x', hfirst_eq] using hlo u v huv)
    fun u v huv ↦ by simpa [x', w', lastIdx, hlast_eq] using hhi u v huv

end UnorderedDisjointIntervals

end Papers.arxiv_2212_00745
