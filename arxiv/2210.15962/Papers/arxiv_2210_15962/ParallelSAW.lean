module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borko Bošković, Jana Herzog, Janez Brest,
   "Parallel Self-Avoiding Walks for a Low-Autocorrelation Binary Sequences Problem",
   arXiv:2210.15962, https://arxiv.org/abs/2210.15962, DOI:
   https://doi.org/10.1016/j.jocs.2024.102260. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.WithBot
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.InformationTheory.Coding.AperiodicAutocorrelation
public import Papers.arxiv_2210_15962.Defs
public import Papers.arxiv_2210_15962.Neighborhood

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Chain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Parallel Self-Avoiding Walks and the `sokol_skew` Solver (`arXiv:2210.15962`, Section 3 & 4.1)

This module formalizes the parallel self-avoiding walk (SAW) architecture of the `sokol_skew`
solver from Section 3 (, Eq. 3–5, Algorithms 1–2) and the GPU parameter
equations of Section 4.1 (`main.tex:413-428`):

* **Thread and block counts (`sokolThreads`, `sokolBlocks`, Eq. 5, `main.tex:350, 427`)**:
  `threads = 2 ^ ⌈log₂((L + 1) / 2)⌉` is the least power of `2` at least `D = (L + 1) / 2`,
  satisfying `D ≤ threads < 2 * D`, and for all `L ≤ 511` (`D ≤ 256`),
  `blocks = (6912 / threads) * 128` satisfies `blocks * threads = 6912 * 128`, an exact multiple of
  the `6912` GPU CUDA cores (with `sokolThreads 245 = 128` and `sokolBlocks 245 = 6912`).
* **Parallel binary-tree reduction (`treeReduce`, `parallelCalculateEnergy`,
  `bestUnvisitedNeighbor`, `main.tex:346-359`)**: exactness of power-of-two parallel summation for
  `CalculateEnergy` and exactness of `(Δ_step, Δ_index)` parallel min-reduction for
  `BestUnvisitedNeighbor` (masking visited neighbors and padding slots with `⊤`).
* **Contiguous self-avoiding walk (Eq. 3, Algorithm 2, , `main.tex:280-288,
  361-383`)**: `SawBlockState`, `sawBlockInit`, `sawBlockStep`, `sawBlockRun`, and full invariant
  proof `sawBlockRun_spec` verifying incremental sidelobe/energy accuracy, nodup self-avoiding
  history, hypercube unit-Hamming-distance steps, greedy unvisited-neighbor optimality, block-best
  monotonicity, and length bounds `1 ≤ history.length ≤ min (n + 1) (2 ^ D)`.
* **Parallel blocks and host loop (Eq. 4, Algorithm 1, , `main.tex:297-321`)**:
  `psawRun`, `hostReduceBlocks`, `sokolRun`, exact NFE accounting `T * blocks * n * (D - 1)`,
  global optimality over all explored pivots, and block-permutation invariance.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2210_15962

open CodingTheory

/-! ### 1. Thread Count (Eq. 5) and GPU Block Count (Section 4.1) -/

/-- Number of GPU threads per block `threads = 2 ^ ⌈log₂((L + 1) / 2)⌉` (Eq. 5,
, `main.tex:350`). -/
def sokolThreads (L : ℕ) : ℕ :=
  2 ^ Nat.clog 2 ((L + 1) / 2)

/-- Number of GPU blocks `blocks = (6912 / threads) * 128` (Section 4.1, `main.tex:427`). -/
def sokolBlocks (L : ℕ) : ℕ :=
  (6912 / sokolThreads L) * 128

/-- `sokolThreads L` is always strictly positive. -/
theorem sokolThreads_pos (L : ℕ) : 0 < sokolThreads L := by
  rw [sokolThreads]
  positivity

/-- The thread count covers all `D = (L + 1) / 2` skew-symmetric coordinates (Eq. 5). -/
theorem le_sokolThreads (L : ℕ) : (L + 1) / 2 ≤ sokolThreads L :=
  Nat.le_pow_clog (by decide : 1 < 2) ((L + 1) / 2)

/-- Tightness of Eq. (5): for `L ≥ 1`, `sokolThreads L < 2 * ((L + 1) / 2)`. -/
theorem sokolThreads_lt_two_mul {L : ℕ} (hL : 1 ≤ L) :
    sokolThreads L < 2 * ((L + 1) / 2) := by
  rw [sokolThreads]
  set D := (L + 1) / 2
  have hD1 : 1 ≤ D := by omega
  by_cases hD : D = 1
  · rw [hD]
    decide
  · have hD2 : 1 < D := by omega
    have hclog_pos : 0 < Nat.clog 2 D := Nat.clog_pos (by decide : 1 < 2) hD2
    have hlt : 2 ^ (Nat.clog 2 D - 1) < D := by
      have hsub : Nat.clog 2 D - 1 < Nat.clog 2 D := by omega
      exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hsub
    have hpow : 2 ^ Nat.clog 2 D = 2 * 2 ^ (Nat.clog 2 D - 1) := by
      have hsucc : Nat.clog 2 D = (Nat.clog 2 D - 1) + 1 := by omega
      conv_lhs => rw [hsucc, pow_succ]
      ring
    omega

/-- Minimality of Eq. (5): `sokolThreads L` is the smallest power of `2` that is `≥ (L + 1) / 2`. -/
theorem sokolThreads_le_pow {L k : ℕ} (hk : (L + 1) / 2 ≤ 2 ^ k) :
    sokolThreads L ≤ 2 ^ k := by
  rw [sokolThreads]
  exact Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hk)

/-- Concrete value from Section 4.1 (`main.tex:422-423`): for `L = 245`, `threads = 128`. -/
theorem sokolThreads_245 : sokolThreads 245 = 128 := by
  rw [sokolThreads]
  have h : (245 + 1) / 2 = 123 := by omega
  rw [h]
  have hc : Nat.clog 2 123 = 7 := by
    have hle : Nat.clog 2 123 ≤ 7 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by decide)
    have hgt : 6 < Nat.clog 2 123 :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by decide)
    omega
  rw [hc]
  norm_num

/-- Concrete value from Section 4.1 (`main.tex:423, 427`): for `L = 245`, `blocks = 6912`. -/
theorem sokolBlocks_245 : sokolBlocks 245 = 6912 := by
  rw [sokolBlocks, sokolThreads_245]

/-- For every length `L ≤ 511` (`(L + 1) / 2 ≤ 256`), `sokolThreads L` divides the GPU CUDA core
count `6912 = 256 * 27`. -/
theorem sokolThreads_dvd_6912 {L : ℕ} (hL : L ≤ 511) :
    sokolThreads L ∣ 6912 := by
  have hclog : Nat.clog 2 ((L + 1) / 2) ≤ 8 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
  have hdvd256 : sokolThreads L ∣ 2 ^ 8 := by
    rw [sokolThreads]
    exact Nat.pow_dvd_pow 2 hclog
  exact dvd_trans hdvd256 (by decide : 2 ^ 8 ∣ 6912)

/-- Full GPU utilization identity (Section 4.1, `main.tex:421-422, 427`): for all `L ≤ 511`,
`sokolBlocks L * sokolThreads L = 6912 * 128`, an exact multiple of the `6912` CUDA cores. -/
theorem sokolBlocks_mul_sokolThreads {L : ℕ} (hL : L ≤ 511) :
    sokolBlocks L * sokolThreads L = 6912 * 128 := by
  rw [sokolBlocks]
  have hdvd := sokolThreads_dvd_6912 hL
  calc
    6912 / sokolThreads L * 128 * sokolThreads L
      = 6912 / sokolThreads L * sokolThreads L * 128 := by ring
    _ = 6912 * 128 := by rw [Nat.div_mul_cancel hdvd]

/-! ### 2. Parallel Binary-Tree Reduction (`CalculateEnergy` and `BestUnvisitedNeighbor`) -/

/-- Power-of-two parallel binary-tree reduction over `2 ^ m` threads (`main.tex:347-359`):
at each level, thread `i` combines slot `i` with slot `i + 2 ^ m`. -/
def treeReduce {α : Type*} (op : α → α → α) : ∀ m : ℕ, (Fin (2 ^ m) → α) → α
  | 0, f => f ⟨0, by decide⟩
  | m + 1, f =>
    treeReduce op m fun i ↦
      op (f ⟨i.1, by have := i.2; rw [pow_succ]; omega⟩)
        (f ⟨i.1 + 2 ^ m, by have := i.2; rw [pow_succ]; omega⟩)

/-- Over any `AddCommMonoid`, parallel binary-tree addition equals the exact finite sum
`∑ i : Fin (2 ^ m), f i`. -/
theorem treeReduce_add_eq_sum {M : Type*} [AddCommMonoid M] :
    ∀ (m : ℕ) (f : Fin (2 ^ m) → M), treeReduce (· + ·) m f = ∑ i : Fin (2 ^ m), f i
  | 0, f => by
    simp [treeReduce]
  | m + 1, f => by
    rw [treeReduce, treeReduce_add_eq_sum m]
    rw [Finset.sum_add_distrib]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
    let e : Fin (2 ^ m + 2 ^ m) ≃ Fin (2 ^ (m + 1)) := finCongr hpow.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hidx : e (Fin.natAdd (2 ^ m) i) =
        ⟨i.1 + 2 ^ m, by have := i.2; rw [pow_succ]; omega⟩ := by
      apply Fin.ext; dsimp [e]; omega
    rw [hidx]

/-- Parallel `CalculateEnergy` (`main.tex:353-354`): pads the squared sidelobe array to length
`2 ^ ⌈log₂ L⌉` with zeros (omitting the mainlobe `j = L - 1`) and performs parallel binary-tree
summation. -/
def parallelCalculateEnergy {L : ℕ} (C : Fin L → ℤ) : ℤ :=
  treeReduce (· + ·) (Nat.clog 2 L) fun i ↦
    if hi : i.1 + 1 < L then C ⟨i.1, by omega⟩ ^ 2 else 0

/-- Exactness of parallel `CalculateEnergy`: it equals `sidelobeEnergyFromArray C` identically. -/
theorem parallelCalculateEnergy_eq {L : ℕ} (C : Fin L → ℤ) :
    parallelCalculateEnergy C = sidelobeEnergyFromArray C := by
  rw [parallelCalculateEnergy, treeReduce_add_eq_sum, sidelobeEnergyFromArray_eq]
  have hle : L ≤ 2 ^ Nat.clog 2 L := Nat.le_pow_clog (by decide : 1 < 2) L
  have hfilt :
      (∑ i : Fin (2 ^ Nat.clog 2 L), if hi : i.1 + 1 < L then C ⟨i.1, by omega⟩ ^ 2 else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ Nat.clog 2 L) ↦ i.1 + 1 < L),
        if hi : i.1 + 1 < L then C ⟨i.1, by omega⟩ ^ 2 else 0 := by
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun i : Fin (2 ^ Nat.clog 2 L) ↦ i.1 + 1 < L) Finset.univ)]
    intro i _ hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hi]
  rw [hfilt]
  refine (Finset.sum_nbij (fun j : Fin L ↦ (⟨j.1, by omega⟩ : Fin (2 ^ Nat.clog 2 L)))
    ?_ ?_ ?_ ?_).symm
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, hj.2⟩
  · intro a _ b _ hab
    dsimp only at hab
    exact Fin.ext (Fin.mk.inj hab)
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter] at hi
    refine ⟨⟨i.1, by omega⟩, ?_, Fin.ext rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hi.2⟩
  · intro j hj
    have hlt : j.1 + 1 < L := (Finset.mem_filter.mp hj).2
    simp [hlt]

/-- Exactness of parallel `CalculateEnergy` on `sidelobeArray x`: it computes `sidelobeEnergy x`. -/
theorem parallelCalculateEnergy_sidelobeArray {L : ℕ} (x : Fin L → ℤ) :
    parallelCalculateEnergy (sidelobeArray x) = sidelobeEnergy x := by
  rw [parallelCalculateEnergy_eq, sidelobeEnergyFromArray_sidelobeArray]

/-- Pairwise minimum reducer over `(Δ_step, Δ_index)` pairs (`main.tex:355-359`), using `WithTop ℤ`
so visited neighbors and out-of-range padding slots carry the maximum sentinel `⊤`. -/
def minCandidate {D : ℕ} (a b : WithTop ℤ × Option (Fin D)) : WithTop ℤ × Option (Fin D) :=
  if a.1 ≤ b.1 then a else b

/-- Every entry reduced by `treeReduce minCandidate` dominates all input keys. -/
theorem treeReduce_minCandidate_le {D : ℕ} :
    ∀ (m : ℕ) (f : Fin (2 ^ m) → WithTop ℤ × Option (Fin D)) (i : Fin (2 ^ m)),
      (treeReduce minCandidate m f).1 ≤ (f i).1
  | 0, f, i => by
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.2; omega)
    subst hi
    exact le_rfl
  | m + 1, f, i => by
    rw [treeReduce]
    by_cases hlt : i.1 < 2 ^ m
    · let j : Fin (2 ^ m) := ⟨i.1, hlt⟩
      have h1 := treeReduce_minCandidate_le m
        (fun k ↦ minCandidate (f ⟨k.1, by have := k.2; rw [pow_succ]; omega⟩)
          (f ⟨k.1 + 2 ^ m, by have := k.2; rw [pow_succ]; omega⟩)) j
      refine le_trans h1 ?_
      dsimp only [minCandidate, j]
      split_ifs with hle
      · exact le_rfl
      · exact le_of_not_ge hle
    · have : i.1 < 2 ^ m * 2 := by simpa [pow_succ] using i.2
      let j : Fin (2 ^ m) := ⟨i.1 - 2 ^ m, by omega⟩
      have h1 := treeReduce_minCandidate_le m
        (fun k ↦ minCandidate (f ⟨k.1, by have := k.2; rw [pow_succ]; omega⟩)
          (f ⟨k.1 + 2 ^ m, by have := k.2; rw [pow_succ]; omega⟩)) j
      refine le_trans h1 ?_
      have hidx :
          (⟨j.1 + 2 ^ m, by have := j.2; rw [pow_succ]; omega⟩ : Fin (2 ^ (m + 1))) = i := by
        apply Fin.ext; dsimp [j]; omega
      dsimp only [minCandidate]
      rw [hidx]
      split_ifs with hle
      · exact hle
      · exact le_rfl

/-- The output of `treeReduce minCandidate` is always achieved by some input thread index. -/
theorem treeReduce_minCandidate_mem {D : ℕ} :
    ∀ (m : ℕ) (f : Fin (2 ^ m) → WithTop ℤ × Option (Fin D)),
      ∃ i : Fin (2 ^ m), treeReduce minCandidate m f = f i
  | 0, f => ⟨⟨0, by decide⟩, rfl⟩
  | m + 1, f => by
    rw [treeReduce]
    obtain ⟨j, hj⟩ := treeReduce_minCandidate_mem m
      (fun k ↦ minCandidate (f ⟨k.1, by have := k.2; rw [pow_succ]; omega⟩)
        (f ⟨k.1 + 2 ^ m, by have := k.2; rw [pow_succ]; omega⟩))
    rw [hj]
    dsimp only [minCandidate]
    split_ifs
    · exact ⟨⟨j.1, by have := j.2; rw [pow_succ]; omega⟩, rfl⟩
    · exact ⟨⟨j.1 + 2 ^ m, by have := j.2; rw [pow_succ]; omega⟩, rfl⟩

/-- Parallel `BestUnvisitedNeighbor` (`main.tex:354-359, 372`): assigns each thread
`i < 2 ^ ⌈log₂ D⌉` its neighbor delta `(Δ_step[i], some i)` if `i < D` and `flipBit h i ∉ visited`,
and `(⊤, none)` otherwise (visited neighbor or padding thread), then performs parallel binary-tree
min-reduction over `2 ^ ⌈log₂ D⌉` threads. -/
def bestUnvisitedNeighbor {D : ℕ} (C : Fin (2 * D - 1) → ℤ) (h : Fin D → Bool)
    (visited : Finset (Fin D → Bool)) : Option (Fin D) :=
  (treeReduce minCandidate (Nat.clog 2 D) fun i ↦
    if hi : i.1 < D then
      let p : Fin D := ⟨i.1, hi⟩
      if flipBit h p ∈ visited then (⊤, none)
      else (↑(neighborhoodEnergyDelta C h p), some p)
    else (⊤, none)).2

/-- `bestUnvisitedNeighbor` returns `none` if and only if every Hamming-1 neighbor of `h`
has already been visited (`N_k = ∅`). -/
theorem bestUnvisitedNeighbor_eq_none_iff {D : ℕ} (C : Fin (2 * D - 1) → ℤ) (h : Fin D → Bool)
    (visited : Finset (Fin D → Bool)) :
    bestUnvisitedNeighbor C h visited = none ↔ ∀ p : Fin D, flipBit h p ∈ visited := by
  let f : Fin (2 ^ Nat.clog 2 D) → WithTop ℤ × Option (Fin D) := fun i ↦
    if hi : i.1 < D then
      let p : Fin D := ⟨i.1, hi⟩
      if flipBit h p ∈ visited then (⊤, none)
      else (↑(neighborhoodEnergyDelta C h p), some p)
    else (⊤, none)
  have hleD : D ≤ 2 ^ Nat.clog 2 D := Nat.le_pow_clog (by decide : 1 < 2) D
  obtain ⟨i₀, hi₀⟩ := treeReduce_minCandidate_mem (Nat.clog 2 D) f
  constructor
  · intro hnone p
    by_contra hnot
    let ip : Fin (2 ^ Nat.clog 2 D) := ⟨p.1, by omega⟩
    have hle := treeReduce_minCandidate_le (Nat.clog 2 D) f ip
    have hfp : (f ip).1 = ↑(neighborhoodEnergyDelta C h p) := by
      simp [f, ip, p.2, hnot]
    have hfi0_none : (f i₀).2 = none := by
      have : (treeReduce minCandidate (Nat.clog 2 D) f).2 = none := hnone
      rwa [hi₀] at this
    have hfi0_top : (f i₀).1 = ⊤ := by
      dsimp only [f] at hfi0_none ⊢
      split_ifs at hfi0_none ⊢ <;> simp_all
    rw [hi₀, hfi0_top, hfp] at hle
    exact (WithTop.coe_ne_top (top_le_iff.mp hle)).elim
  · intro hall
    have hres : (treeReduce minCandidate (Nat.clog 2 D) f).2 = (f i₀).2 := congrArg Prod.snd hi₀
    change (treeReduce minCandidate (Nat.clog 2 D) f).2 = none
    rw [hres]
    dsimp only [f]
    split_ifs with hi hmem
    · rfl
    · exact (hmem (hall ⟨i₀.1, hi⟩)).elim
    · rfl

/-- Exact optimality specification of `bestUnvisitedNeighbor` (Eq. 3 & Algorithm 2,
`main.tex:287, 354-359`): whenever `bestUnvisitedNeighbor C h visited = some p`, the neighbor
`flipBit h p` is unvisited and minimizes `neighborhoodEnergyDelta C h` over all unvisited
neighbors of `h`. -/
theorem bestUnvisitedNeighbor_spec {D : ℕ} (C : Fin (2 * D - 1) → ℤ) (h : Fin D → Bool)
    (visited : Finset (Fin D → Bool)) {p : Fin D}
    (hp : bestUnvisitedNeighbor C h visited = some p) :
    flipBit h p ∉ visited ∧
      ∀ q : Fin D, flipBit h q ∉ visited →
        neighborhoodEnergyDelta C h p ≤ neighborhoodEnergyDelta C h q := by
  let f : Fin (2 ^ Nat.clog 2 D) → WithTop ℤ × Option (Fin D) := fun i ↦
    if hi : i.1 < D then
      let r : Fin D := ⟨i.1, hi⟩
      if flipBit h r ∈ visited then (⊤, none)
      else (↑(neighborhoodEnergyDelta C h r), some r)
    else (⊤, none)
  have hleD : D ≤ 2 ^ Nat.clog 2 D := Nat.le_pow_clog (by decide : 1 < 2) D
  obtain ⟨i₀, hi₀⟩ := treeReduce_minCandidate_mem (Nat.clog 2 D) f
  have hfi0_some : (f i₀).2 = some p := by
    have : (treeReduce minCandidate (Nat.clog 2 D) f).2 = some p := hp
    rwa [hi₀] at this
  have hi₀_lt : i₀.1 < D := by
    by_contra hnot
    dsimp only [f] at hfi0_some
    simp [hnot] at hfi0_some
  have hp_eq : (⟨i₀.1, hi₀_lt⟩ : Fin D) = p ∧ flipBit h p ∉ visited := by
    dsimp only [f] at hfi0_some
    simp only [hi₀_lt, ↓reduceDIte] at hfi0_some
    by_cases hmem : flipBit h ⟨i₀.1, hi₀_lt⟩ ∈ visited
    · simp [hmem] at hfi0_some
    · simp only [hmem, ↓reduceIte, Option.some.injEq] at hfi0_some
      exact ⟨hfi0_some, hfi0_some ▸ hmem⟩
  refine ⟨hp_eq.2, fun q hq ↦ ?_⟩
  let iq : Fin (2 ^ Nat.clog 2 D) := ⟨q.1, by omega⟩
  have hle := treeReduce_minCandidate_le (Nat.clog 2 D) f iq
  rw [hi₀] at hle
  have hfi0_val : (f i₀).1 = ↑(neighborhoodEnergyDelta C h p) := by
    dsimp only [f]
    simp only [hi₀_lt, ↓reduceDIte, hp_eq.1, hp_eq.2, ↓reduceIte]
  have hfiq_val : (f iq).1 = ↑(neighborhoodEnergyDelta C h q) := by
    dsimp only [f, iq]
    simp only [q.2, ↓reduceDIte, hq, ↓reduceIte]
  rw [hfi0_val, hfiq_val] at hle
  exact WithTop.coe_le_coe.mp hle

/-! ### 3. Contiguous Self-Avoiding Walk (Eq. 3 and Algorithm 2) -/

/-- State of one contiguous self-avoiding walk executed inside a GPU block (Algorithm 2,
, `main.tex:361-383`). The hash table is modeled faithfully as an exact
`Finset` of visited pivots. -/
structure SawBlockState (D : ℕ) where
  /-- Current pivot `P_{step}` in `{false, true}^D`. -/
  pivot : Fin D → Bool
  /-- Current sidelobe array `C_{step}` of `skewOfBool pivot`. -/
  sidelobes : Fin (2 * D - 1) → ℤ
  /-- Current sidelobe energy `E_{step}`. -/
  energy : ℤ
  /-- Exact set of visited pivots (`HashTable`). -/
  visited : Finset (Fin D → Bool)
  /-- Best pivot `S_{block}` encountered so far in this block. -/
  bestPivot : Fin D → Bool
  /-- Best energy `E_{block}` encountered so far in this block. -/
  bestEnergy : ℤ
  /-- Ordered list of all pivots `[P_1, P_2, ..., P_k]` visited so far. -/
  history : List (Fin D → Bool)
  /-- `true` once all `D` neighbors of the current pivot have been visited (`N_k = ∅`). -/
  halted : Bool

/-- Initial block state from starting pivot `init` (Algorithm 2 lines 366–369). -/
def sawBlockInit {D : ℕ} (init : Fin D → Bool) : SawBlockState D :=
  let C := sidelobeArray (skewOfBool init)
  let E := parallelCalculateEnergy C
  { pivot := init
    sidelobes := C
    energy := E
    visited := {init}
    bestPivot := init
    bestEnergy := E
    history := [init]
    halted := false }

/-- Single step of a contiguous self-avoiding walk (Algorithm 2 lines 371–379):
selects `BestUnvisitedNeighbor`, inserts the next pivot into `visited`, updates `(E, C)` via
`UpdateData`, and updates `(E_{block}, S_{block})` if a strictly lower energy is found. -/
def sawBlockStep {D : ℕ} (st : SawBlockState D) : SawBlockState D :=
  if st.halted then st
  else
    match bestUnvisitedNeighbor st.sidelobes st.pivot st.visited with
    | none => { st with halted := true }
    | some p =>
      let nextPivot := flipBit st.pivot p
      let nextSidelobes := updatedSidelobeArray st.sidelobes st.pivot p
      let nextEnergy := st.energy + neighborhoodEnergyDelta st.sidelobes st.pivot p
      let updateBest := nextEnergy < st.bestEnergy
      { pivot := nextPivot
        sidelobes := nextSidelobes
        energy := nextEnergy
        visited := insert nextPivot st.visited
        bestPivot := if updateBest then nextPivot else st.bestPivot
        bestEnergy := if updateBest then nextEnergy else st.bestEnergy
        history := st.history ++ [nextPivot]
        halted := false }

/-- Execute `n` steps of Algorithm 2 inside one GPU block starting from `init`. -/
def sawBlockRun {D : ℕ} (init : Fin D → Bool) (n : ℕ) : SawBlockState D :=
  Nat.iterate sawBlockStep n (sawBlockInit init)

/-- Complete structural invariant of Algorithm 2:
incremental sidelobe/energy exactness, self-avoiding (`Nodup`) hypercube walk, exact visited-set
tracking, block-best optimality, and dead-end halting soundness. -/
structure SawBlockInvariant {D : ℕ} (st : SawBlockState D) : Prop where
  /-- Sidelobe array matches `sidelobeArray (skewOfBool st.pivot)`. -/
  sidelobes_eq : st.sidelobes = sidelobeArray (skewOfBool st.pivot)
  /-- Tracked energy matches `sidelobeEnergy (skewOfBool st.pivot)`. -/
  energy_eq : st.energy = sidelobeEnergy (skewOfBool st.pivot)
  /-- The walk never visits the same pivot twice (self-avoiding property). -/
  history_nodup : st.history.Nodup
  /-- The visited table equals the set of pivots in `history`. -/
  visited_eq : st.visited = st.history.toFinset
  /-- The current pivot is the last vertex of `history`. -/
  getLast_eq : st.history.getLast? = some st.pivot
  /-- Every consecutive pair of pivots is adjacent in `SimpleGraph.hypercubeGraph D` (`d = 1`). -/
  history_chain : st.history.IsChain (SimpleGraph.hypercubeGraph D).Adj
  /-- Block-best energy equals `sidelobeEnergy (skewOfBool st.bestPivot)`. -/
  bestEnergy_eq : st.bestEnergy = sidelobeEnergy (skewOfBool st.bestPivot)
  /-- Block-best pivot was visited during the walk. -/
  bestPivot_mem : st.bestPivot ∈ st.history
  /-- Block-best energy is at most the energy of every visited pivot. -/
  bestEnergy_le : ∀ p ∈ st.history, st.bestEnergy ≤ sidelobeEnergy (skewOfBool p)
  /-- Halting happens only when every Hamming-1 neighbor of `pivot` has already been visited. -/
  halted_deadEnd : st.halted = true → ∀ p : Fin D, flipBit st.pivot p ∈ st.visited

/-- `sawBlockInit` satisfies `SawBlockInvariant`. -/
theorem sawBlockInvariant_init {D : ℕ} (init : Fin D → Bool) :
    SawBlockInvariant (sawBlockInit init) where
  sidelobes_eq := rfl
  energy_eq := parallelCalculateEnergy_sidelobeArray (skewOfBool init)
  history_nodup := List.nodup_singleton init
  visited_eq := by simp [sawBlockInit]
  getLast_eq := rfl
  history_chain := List.isChain_singleton init
  bestEnergy_eq := parallelCalculateEnergy_sidelobeArray (skewOfBool init)
  bestPivot_mem := List.mem_singleton_self init
  bestEnergy_le := by
    intro p hp
    rw [sawBlockInit] at hp ⊢
    simp only [List.mem_singleton] at hp
    subst hp
    rw [parallelCalculateEnergy_sidelobeArray]
  halted_deadEnd := by simp [sawBlockInit]

/-- Helper lemma: appending `v` to a hypercube chain ending at `u` preserves `IsChain` when
`u` and `v` are adjacent. -/
private lemma isChain_append_singleton {α : Type*} {R : α → α → Prop} {l : List α} {u v : α}
    (hl : l.IsChain R) (hlast : l.getLast? = some u) (huv : R u v) :
    (l ++ [v]).IsChain R := by
  induction l with
  | nil => simp at hlast
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp [huv]
    | cons b tl' =>
      rw [List.cons_append, List.cons_append]
      rw [List.isChain_cons_cons] at hl ⊢
      have hlast' : (b :: tl').getLast? = some u := by simpa using hlast
      exact ⟨hl.1, ih hl.2 hlast'⟩

/-- `sawBlockStep` preserves `SawBlockInvariant`. -/
theorem sawBlockInvariant_step {D : ℕ} {st : SawBlockState D} (hinv : SawBlockInvariant st) :
    SawBlockInvariant (sawBlockStep st) := by
  unfold sawBlockStep
  split_ifs with hhalt
  · exact hinv
  · cases hbest : bestUnvisitedNeighbor st.sidelobes st.pivot st.visited with
    | none =>
      refine
        { sidelobes_eq := hinv.sidelobes_eq
          energy_eq := hinv.energy_eq
          history_nodup := hinv.history_nodup
          visited_eq := hinv.visited_eq
          getLast_eq := hinv.getLast_eq
          history_chain := hinv.history_chain
          bestEnergy_eq := hinv.bestEnergy_eq
          bestPivot_mem := hinv.bestPivot_mem
          bestEnergy_le := hinv.bestEnergy_le
          halted_deadEnd := fun _ ↦ (bestUnvisitedNeighbor_eq_none_iff _ _ _).mp hbest }
    | some p =>
      obtain ⟨hnotvis, _⟩ := bestUnvisitedNeighbor_spec st.sidelobes st.pivot st.visited hbest
      have hnotmem : flipBit st.pivot p ∉ st.history := by
        intro hmem
        apply hnotvis
        rw [hinv.visited_eq, List.mem_toFinset]
        exact hmem
      have hnextSidelobes :
          updatedSidelobeArray st.sidelobes st.pivot p =
            sidelobeArray (skewOfBool (flipBit st.pivot p)) := by
        rw [hinv.sidelobes_eq, updatedSidelobeArray_eq]
      have hnextEnergy :
          st.energy + neighborhoodEnergyDelta st.sidelobes st.pivot p =
            sidelobeEnergy (skewOfBool (flipBit st.pivot p)) := by
        rw [hinv.energy_eq, hinv.sidelobes_eq, ← sidelobeEnergy_skewOfBool_flipBit]
      refine
        { sidelobes_eq := hnextSidelobes
          energy_eq := hnextEnergy
          history_nodup := by
            rw [List.nodup_append]
            exact ⟨hinv.history_nodup, List.nodup_singleton _, fun a ha b hb heq ↦ by
              simp only [List.mem_singleton] at hb
              subst hb; subst heq; exact hnotmem ha⟩
          visited_eq := by
            simp [hinv.visited_eq]
          getLast_eq := by
            simp
          history_chain :=
            isChain_append_singleton hinv.history_chain hinv.getLast_eq
              (adj_hypercubeGraph_flipBit st.pivot p)
          bestEnergy_eq := by
            dsimp only
            split_ifs
            · exact hnextEnergy
            · exact hinv.bestEnergy_eq
          bestPivot_mem := by
            dsimp only
            split_ifs
            · exact List.mem_append_right _ (List.mem_singleton_self _)
            · exact List.mem_append_left _ hinv.bestPivot_mem
          bestEnergy_le := by
            intro q hq
            dsimp only
            rcases List.mem_append.mp hq with hq_old | hq_new
            · split_ifs with hlt
              · exact le_trans (le_of_lt hlt) (hinv.bestEnergy_le q hq_old)
              · exact hinv.bestEnergy_le q hq_old
            · simp only [List.mem_singleton] at hq_new
              subst hq_new
              rw [← hnextEnergy]
              split_ifs with hlt
              · exact le_rfl
              · exact le_of_not_gt hlt
          halted_deadEnd := by simp }

/-- Greedy optimality of each non-halted transition of Algorithm 2 (Eq. 3, `main.tex:287`):
the next pivot minimizes `sidelobeEnergy (skewOfBool w)` over all unvisited Hamming-1 neighbors
`w` of `st.pivot`. -/
theorem sawBlockStep_greedy_opt {D : ℕ} {st : SawBlockState D} (hinv : SawBlockInvariant st)
    (hnot : (sawBlockStep st).halted = false) :
    ∀ w : Fin D → Bool, (SimpleGraph.hypercubeGraph D).Adj st.pivot w → w ∉ st.visited →
      sidelobeEnergy (skewOfBool (sawBlockStep st).pivot) ≤ sidelobeEnergy (skewOfBool w) := by
  intro w hadj hw
  obtain ⟨q, rfl⟩ := hypercubeGraph_adj_iff_exists_flipBit.mp hadj
  have hnh : st.halted = false := by
    by_contra h
    have ht : st.halted = true := by cases hst : st.halted <;> simp_all
    simp [sawBlockStep, ht] at hnot
  unfold sawBlockStep at hnot ⊢
  simp only [hnh, Bool.false_eq_true, ↓reduceIte] at hnot ⊢
  cases hbest : bestUnvisitedNeighbor st.sidelobes st.pivot st.visited with
  | none => simp [hbest] at hnot
  | some p =>
    simp only
    obtain ⟨_, hmin⟩ := bestUnvisitedNeighbor_spec st.sidelobes st.pivot st.visited hbest
    have hdpq := hmin q hw
    rw [sidelobeEnergy_skewOfBool_flipBit st.pivot p, sidelobeEnergy_skewOfBool_flipBit st.pivot q]
    rw [← hinv.sidelobes_eq]
    linarith

/-- Length growth bound for one SAW step: `history.length` increases by `1` when not halted and
stays unchanged when halted. -/
theorem sawBlockStep_history_length {D : ℕ} (st : SawBlockState D) :
    (sawBlockStep st).history.length ≤ st.history.length + 1 ∧
      st.history.length ≤ (sawBlockStep st).history.length ∧
      ((sawBlockStep st).halted = false →
        (sawBlockStep st).history.length = st.history.length + 1) := by
  unfold sawBlockStep
  split_ifs with hhalt
  · exact ⟨Nat.le_succ _, le_rfl, fun h ↦ by rw [hhalt] at h; cases h⟩
  · cases hbest : bestUnvisitedNeighbor st.sidelobes st.pivot st.visited with
    | none =>
      exact ⟨Nat.le_succ _, le_rfl, fun h ↦ by simp at h⟩
    | some p =>
      simp

/-- Main correctness theorem for Algorithm 2 (, `main.tex:361-383`):
for every starting pivot `init : Fin D → Bool` and walk length `n`, `sawBlockRun init n`
satisfies `SawBlockInvariant` and visits between `1` and `min (n + 1) (2 ^ D)` distinct
skew-symmetric states (with exactly `n + 1` states whenever no dead end occurs). -/
theorem sawBlockRun_spec {D : ℕ} (init : Fin D → Bool) (n : ℕ) :
    let st := sawBlockRun init n
    SawBlockInvariant st ∧
      1 ≤ st.history.length ∧
      st.history.length ≤ min (n + 1) (2 ^ D) ∧
      (st.halted = false → st.history.length = n + 1) := by
  suffices h : ∀ k : ℕ,
      let st := sawBlockRun init k
      SawBlockInvariant st ∧
        1 ≤ st.history.length ∧
        st.history.length ≤ k + 1 ∧
        (st.halted = false → st.history.length = k + 1) by
    obtain ⟨hinv, h1, hle, hnh⟩ := h n
    have hcard : (sawBlockRun init n).history.length ≤ 2 ^ D := by
      calc
        (sawBlockRun init n).history.length
          = (sawBlockRun init n).history.toFinset.card :=
            (List.toFinset_card_of_nodup hinv.history_nodup).symm
        _ ≤ Fintype.card (Fin D → Bool) := Finset.card_le_univ _
        _ = 2 ^ D := by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact ⟨hinv, h1, le_min hle hcard, hnh⟩
  intro k
  induction k with
  | zero =>
    refine ⟨sawBlockInvariant_init init, le_rfl, le_rfl, fun _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨hinv, h1, hle, hnh⟩ := ih
    have hstep_eq : sawBlockRun init (k + 1) = sawBlockStep (sawBlockRun init k) :=
      Function.iterate_succ_apply' sawBlockStep k (sawBlockInit init)
    rw [hstep_eq]
    obtain ⟨hl1, hl2, hl3⟩ := sawBlockStep_history_length (sawBlockRun init k)
    refine ⟨sawBlockInvariant_step hinv, le_trans h1 hl2, by omega, fun hfalse ↦ ?_⟩
    have hprev_false : (sawBlockRun init k).halted = false := by
      by_contra h
      have ht : (sawBlockRun init k).halted = true := by
        cases hk : (sawBlockRun init k).halted <;> simp_all
      simp [sawBlockStep, ht] at hfalse
    rw [hl3 hfalse, hnh hprev_false]

/-! ### 4. Parallel Self-Avoiding Walks (Eq. 4) and the `sokol_skew` Algorithm (Algorithm 1) -/

/-- Parallel self-avoiding walk kernel `SAW^p_t <<blocks, threads>>(L, n)` (Eq. 4 & Algorithm 2,
`main.tex:317-321, 361-383`): executes `blocks` independent contiguous SAWs in parallel. -/
def psawRun {D blocks : ℕ} (inits : Fin blocks → (Fin D → Bool)) (n : ℕ) :
    Fin blocks → SawBlockState D :=
  fun b ↦ sawBlockRun (inits b) n

/-- Host reduction over block results (Algorithm 1 lines 305–311): scans `b = 0, ..., blocks - 1`
and updates `(E_best, S_best)` whenever `E_b < E_best`. -/
def hostReduceBlocks {D blocks : ℕ} (initBest : ℤ × (Fin D → Bool))
    (res : Fin blocks → SawBlockState D) : ℤ × (Fin D → Bool) :=
  (List.finRange blocks).foldl
    (fun acc b ↦
      if (res b).bestEnergy < acc.1 then ((res b).bestEnergy, (res b).bestPivot) else acc)
    initBest

/-- Generic invariant of folding a strict-improvement energy update over any list of blocks. -/
private lemma foldl_hostReduce_spec {D blocks : ℕ} (res : Fin blocks → SawBlockState D)
    (l : List (Fin blocks)) (acc : ℤ × (Fin D → Bool))
    (hacc : acc.1 = sidelobeEnergy (skewOfBool acc.2))
    (hres : ∀ b, (res b).bestEnergy = sidelobeEnergy (skewOfBool (res b).bestPivot)) :
    let out := l.foldl
      (fun a b ↦ if (res b).bestEnergy < a.1 then ((res b).bestEnergy, (res b).bestPivot) else a)
      acc
    out.1 = sidelobeEnergy (skewOfBool out.2) ∧
      out.1 ≤ acc.1 ∧
      (∀ b ∈ l, out.1 ≤ (res b).bestEnergy) ∧
      (out.1 = acc.1 ∨ ∃ b ∈ l, out.1 = (res b).bestEnergy) := by
  induction l generalizing acc with
  | nil =>
    exact ⟨hacc, le_rfl, fun _ h ↦ by simp at h, Or.inl rfl⟩
  | cons b tl ih =>
    dsimp only [List.foldl_cons]
    split_ifs with hlt
    · have hnew : (res b).bestEnergy = sidelobeEnergy (skewOfBool (res b).bestPivot) := hres b
      obtain ⟨heq, hle_b, hle_tl, hor⟩ := ih ((res b).bestEnergy, (res b).bestPivot) hnew
      refine ⟨heq, le_trans hle_b (le_of_lt hlt), ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxtl
        · exact hle_b
        · exact hle_tl x hxtl
      · rcases hor with heq_b | ⟨x, hxtl, heq_x⟩
        · exact Or.inr ⟨b, List.mem_cons_self, heq_b⟩
        · exact Or.inr ⟨x, List.mem_cons_of_mem b hxtl, heq_x⟩
    · obtain ⟨heq, hle_acc, hle_tl, hor⟩ := ih acc hacc
      refine ⟨heq, hle_acc, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxtl
        · exact le_trans hle_acc (le_of_not_gt hlt)
        · exact hle_tl x hxtl
      · rcases hor with heq_a | ⟨x, hxtl, heq_x⟩
        · exact Or.inl heq_a
        · exact Or.inr ⟨x, List.mem_cons_of_mem b hxtl, heq_x⟩

/-- Exactness of `hostReduceBlocks`: the output energy equals `min(initBest.1, min_b E_b)` and is
achieved by the returned skew-symmetric sequence. -/
theorem hostReduceBlocks_spec {D blocks : ℕ} (initBest : ℤ × (Fin D → Bool))
    (res : Fin blocks → SawBlockState D)
    (hinit : initBest.1 = sidelobeEnergy (skewOfBool initBest.2))
    (hres : ∀ b, (res b).bestEnergy = sidelobeEnergy (skewOfBool (res b).bestPivot)) :
    let out := hostReduceBlocks initBest res
    out.1 = sidelobeEnergy (skewOfBool out.2) ∧
      out.1 ≤ initBest.1 ∧
      (∀ b : Fin blocks, out.1 ≤ (res b).bestEnergy) ∧
      (out.1 = initBest.1 ∨ ∃ b : Fin blocks, out.1 = (res b).bestEnergy) := by
  obtain ⟨h1, h2, h3, h4⟩ := foldl_hostReduce_spec res (List.finRange blocks) initBest hinit hres
  refine ⟨h1, h2, fun b ↦ h3 b (List.mem_finRange b), ?_⟩
  rcases h4 with h | ⟨b, _, hb⟩
  · exact Or.inl h
  · exact Or.inr ⟨b, hb⟩

/-- Block-permutation invariance of `hostReduceBlocks` (Section 3, `main.tex:326-327`):
because parallel contiguous SAWs are independent, reordering the `blocks` GPU blocks by any
permutation `σ : Equiv.Perm (Fin blocks)` leaves the best achieved energy invariant. -/
theorem hostReduceBlocks_energy_perm {D blocks : ℕ} (initBest : ℤ × (Fin D → Bool))
    (res : Fin blocks → SawBlockState D) (σ : Equiv.Perm (Fin blocks))
    (hinit : initBest.1 = sidelobeEnergy (skewOfBool initBest.2))
    (hres : ∀ b, (res b).bestEnergy = sidelobeEnergy (skewOfBool (res b).bestPivot)) :
    (hostReduceBlocks initBest (res ∘ σ)).1 = (hostReduceBlocks initBest res).1 := by
  obtain ⟨_, h1_init, h1_all, h1_or⟩ :=
    hostReduceBlocks_spec initBest (res ∘ σ) hinit (fun b ↦ hres (σ b))
  obtain ⟨_, h2_init, h2_all, h2_or⟩ := hostReduceBlocks_spec initBest res hinit hres
  apply le_antisymm
  · rcases h2_or with h2 | ⟨b, hb⟩
    · rw [h2]; exact h1_init
    · rw [hb]; simpa using h1_all (σ.symm b)
  · rcases h1_or with h1 | ⟨b, hb⟩
    · rw [h1]; exact h2_init
    · rw [hb]; exact h2_all (σ b)

/-- Host state of the `sokol_skew` outer loop (Algorithm 1, ,
`main.tex:297-315`). -/
structure SokolState (D : ℕ) where
  /-- Cumulative number of function evaluations `NFEs` (`main.tex:301, 304`). -/
  nfes : ℕ
  /-- Best skew-symmetric half-sequence `S_best` found so far. -/
  bestPivot : Fin D → Bool
  /-- Best energy `E_best` found so far. -/
  bestEnergy : ℤ

/-- Initial host state of Algorithm 1 from a seed pivot `seed : Fin D → Bool` with `NFEs = 0`. -/
def sokolInit {D : ℕ} (seed : Fin D → Bool) : SokolState D :=
  { nfes := 0
    bestPivot := seed
    bestEnergy := sidelobeEnergy (skewOfBool seed) }

/-- One outer iteration of Algorithm 1 (`main.tex:303-311`): runs `psawRun inits n`, increments
`NFEs` by `blocks * n * (D - 1)`, and reduces block energies on the host. -/
def sokolIter {D blocks : ℕ} (n : ℕ) (st : SokolState D)
    (inits : Fin blocks → (Fin D → Bool)) : SokolState D :=
  let res := psawRun inits n
  let best := hostReduceBlocks (st.bestEnergy, st.bestPivot) res
  { nfes := st.nfes + blocks * n * (D - 1)
    bestPivot := best.2
    bestEnergy := best.1 }

/-- Execute `T` outer iterations of Algorithm 1 using per-iteration block
seeds `schedule : Fin T → Fin blocks → (Fin D → Bool)`. -/
def sokolRun {D blocks T : ℕ} (seed : Fin D → Bool) (n : ℕ)
    (schedule : Fin T → Fin blocks → (Fin D → Bool)) : SokolState D :=
  (List.finRange T).foldl (fun st t ↦ sokolIter n st (schedule t)) (sokolInit seed)

/-- Main correctness theorem for Algorithm 1 (, `main.tex:297-315`):
after `T` outer iterations with `blocks` parallel blocks of walk length `n`:
1. `nfes = T * (blocks * n * (D - 1))` (exact NFE formula, line 304);
2. `bestEnergy = sidelobeEnergy (skewOfBool bestPivot)` and `skewOfBool bestPivot` is a valid
   binary skew-symmetric sequence (for `1 ≤ D`);
3. `bestEnergy` is at most the energy of `seed` and of every pivot visited by every block in
   every outer iteration. -/
theorem sokolRun_spec {D blocks T : ℕ} (hD : 1 ≤ D) (seed : Fin D → Bool) (n : ℕ)
    (schedule : Fin T → Fin blocks → (Fin D → Bool)) :
    let out := sokolRun seed n schedule
    out.nfes = T * (blocks * n * (D - 1)) ∧
      out.bestEnergy = sidelobeEnergy (skewOfBool out.bestPivot) ∧
      IsBinarySeq (skewOfBool out.bestPivot) ∧
      IsSkewSymmetricSeq (skewOfBool out.bestPivot) ∧
      out.bestEnergy ≤ sidelobeEnergy (skewOfBool seed) ∧
      ∀ (t : Fin T) (b : Fin blocks) (p : Fin D → Bool),
        p ∈ (psawRun (schedule t) n b).history →
          out.bestEnergy ≤ sidelobeEnergy (skewOfBool p) := by
  suffices h : ∀ (l : List (Fin T)) (st : SokolState D),
      st.bestEnergy = sidelobeEnergy (skewOfBool st.bestPivot) →
      let out := l.foldl (fun s t ↦ sokolIter n s (schedule t)) st
      out.nfes = st.nfes + l.length * (blocks * n * (D - 1)) ∧
        out.bestEnergy = sidelobeEnergy (skewOfBool out.bestPivot) ∧
        out.bestEnergy ≤ st.bestEnergy ∧
        ∀ t ∈ l, ∀ (b : Fin blocks) (p : Fin D → Bool),
          p ∈ (psawRun (schedule t) n b).history →
            out.bestEnergy ≤ sidelobeEnergy (skewOfBool p) by
    obtain ⟨hnfes, heq, hseed, hall⟩ := h (List.finRange T) (sokolInit seed) rfl
    refine ⟨?_, heq, isBinarySeq_skewOfBool _, isSkewSymmetricSeq_skewOfBool hD _, hseed,
      fun t b p hp ↦ hall t (List.mem_finRange t) b p hp⟩
    rw [sokolRun, hnfes, sokolInit, List.length_finRange, zero_add]
  intro l
  induction l with
  | nil =>
    intro st hst
    exact ⟨by simp, hst, le_rfl, fun _ h ↦ by simp at h⟩
  | cons t tl ih =>
    intro st hst
    dsimp only [List.foldl_cons]
    have hblock_inv : ∀ b : Fin blocks, SawBlockInvariant (psawRun (schedule t) n b) :=
      fun b ↦ (sawBlockRun_spec (schedule t b) n).1
    obtain ⟨hiter_eq, hiter_le_st, hiter_le_b, _⟩ :=
      hostReduceBlocks_spec (st.bestEnergy, st.bestPivot) (psawRun (schedule t) n)
        hst (fun b ↦ (hblock_inv b).bestEnergy_eq)
    obtain ⟨hnfes_tl, heq_tl, hle_tl, hall_tl⟩ := ih (sokolIter n st (schedule t)) hiter_eq
    refine ⟨?_, heq_tl, le_trans hle_tl hiter_le_st, ?_⟩
    · rw [hnfes_tl, sokolIter, List.length_cons]
      ring
    · intro t' ht' b p hp
      rcases List.mem_cons.mp ht' with rfl | ht'_tl
      · exact le_trans hle_tl (le_trans (hiter_le_b b) ((hblock_inv b).bestEnergy_le p hp))
      · exact hall_tl t' ht'_tl b p hp

/-! ### 5. Concrete Non-Degenerate Witness on `L = 5` (`D = 3`) -/

/-- Every skew-symmetric binary sequence of length `5` has sidelobe energy at least `2`
(achieved by the Barker-5 sequence). -/
private lemma two_le_sidelobeEnergy_five (x : Fin 5 → ℤ) (hbin : IsBinarySeq x)
    (hsk : IsSkewSymmetricSeq x) : 2 ≤ sidelobeEnergy x := by
  rw [sidelobeEnergy_eq_sum_even_lags (D := 3) hsk]
  have hIco : Finset.Ico 1 3 = {1, 2} := by decide
  rw [hIco, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  have hc4 : aperiodicAutocorr x 4 ^ 2 = 1 :=
    aperiodicAutocorr_sub_one_sq_of_isBinarySeq (by decide) hbin
  have hc2_ne : aperiodicAutocorr x 2 ≠ 0 := by
    rw [aperiodicAutocorr_apply, Fin.sum_univ_three]
    have h0 := (isBinarySeq_iff.mp hbin) 0
    have h1 := (isBinarySeq_iff.mp hbin) 1
    have h2 := (isBinarySeq_iff.mp hbin) 2
    have h3 := (isBinarySeq_iff.mp hbin) 3
    have h4 := (isBinarySeq_iff.mp hbin) 4
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
      simp [h0, h1, h2, h3, h4]
  have hc2_sq : 1 ≤ aperiodicAutocorr x 2 ^ 2 := by
    have habs : aperiodicAutocorr x 2 ≤ -1 ∨ 1 ≤ aperiodicAutocorr x 2 := by omega
    rcases habs with h | h <;> nlinarith
  linarith

/-- Non-degenerate execution witness for Algorithm 1 and Algorithm 2 on `L = 5` (`D = 3`):
starting from the non-optimal skew-symmetric sequence `![false, false, true]` of energy `10`,
one SAW step immediately finds an optimal Barker-5 neighbor of energy `2`, and `sokolRun`
returns energy `2` with `NFEs = 2`. -/
theorem sokolRun_barker5_witness :
    let seed : Fin 3 → Bool := ![false, false, true]
    let schedule : Fin 1 → Fin 1 → (Fin 3 → Bool) := fun _ _ ↦ seed
    let out := sokolRun seed 1 schedule
    sidelobeEnergy (skewOfBool seed) = 10 ∧
      out.nfes = 2 ∧
      out.bestEnergy = 2 ∧
      IsBinarySeq (skewOfBool out.bestPivot) ∧
      IsSkewSymmetricSeq (skewOfBool out.bestPivot) := by
  intro seed schedule out
  have hseed10 : sidelobeEnergy (skewOfBool seed) = 10 := by
    have hEq : seed = flipBit (![false, false, false] : Fin 3 → Bool) 2 := by
      ext i
      fin_cases i <;> simp [seed, flipBit_self, flipBit_ne]
    rw [hEq]
    exact neighborhoodEnergyDelta_barker5_witness.2.2.2.2
  have hstep_barker : sidelobeEnergy (skewOfBool (sawBlockRun seed 1).pivot) = 2 := by
    have hinv0 := sawBlockInvariant_init seed
    have hnh : (sawBlockStep (sawBlockInit seed)).halted = false := by
      have hunvis : flipBit seed 2 ∉ (sawBlockInit seed).visited := by
        simp [sawBlockInit, flipBit_ne_self]
      have hne : bestUnvisitedNeighbor (sawBlockInit seed).sidelobes seed
          (sawBlockInit seed).visited ≠ none := by
        intro hnone
        exact hunvis ((bestUnvisitedNeighbor_eq_none_iff _ _ _).mp hnone 2)
      unfold sawBlockStep
      simp only [sawBlockInit, Bool.false_eq_true, ↓reduceIte]
      cases hbest : bestUnvisitedNeighbor (sidelobeArray (skewOfBool seed)) seed {seed} with
      | none => exact (hne hbest).elim
      | some _ => rfl
    have hopt := sawBlockStep_greedy_opt hinv0 hnh (flipBit seed 2)
      (adj_hypercubeGraph_flipBit seed 2) (by simp [sawBlockInit, flipBit_ne_self])
    have hfb : flipBit seed 2 = ![false, false, false] := by
      ext i
      fin_cases i <;> simp [seed, flipBit_self, flipBit_ne]
    have hE2 : sidelobeEnergy (skewOfBool (flipBit seed 2)) = 2 := by
      rw [hfb]
      exact neighborhoodEnergyDelta_barker5_witness.1
    have hle2 : sidelobeEnergy (skewOfBool (sawBlockRun seed 1).pivot) ≤ 2 := by
      simpa [sawBlockRun, hE2] using hopt
    have hge2 : 2 ≤ sidelobeEnergy (skewOfBool (sawBlockRun seed 1).pivot) :=
      two_le_sidelobeEnergy_five _ (isBinarySeq_skewOfBool _)
        (isSkewSymmetricSeq_skewOfBool (by decide) _)
    omega
  obtain ⟨hnfes, heq, hbin, hsk, _, hall⟩ := sokolRun_spec (by decide : 1 ≤ 3) seed 1 schedule
  have hmem_piv : (sawBlockRun seed 1).pivot ∈ (psawRun (schedule 0) 1 0).history := by
    have hlast := (sawBlockRun_spec seed 1).1.getLast_eq
    exact List.mem_of_getLast? hlast
  have hle2 : out.bestEnergy ≤ 2 := by
    have := hall 0 0 (sawBlockRun seed 1).pivot hmem_piv
    linarith
  have hge2 : 2 ≤ out.bestEnergy := by
    rw [heq]
    exact two_le_sidelobeEnergy_five _ hbin hsk
  exact ⟨hseed10, by simpa using hnfes, by omega, hbin, hsk⟩

end Papers.arxiv_2210_15962
