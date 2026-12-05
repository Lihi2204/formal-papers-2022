module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael W. Fisher, Gabriela Hug, Florian
   Dörfler, "Approximation by Simple Poles -- Part I: Density and Geometric Convergence Rate in
   Hardy Space", arXiv:2207.03982 (v1), https://arxiv.org/abs/2207.03982. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Hyperspace.CompactLimits
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2207_03982.HardyNorms
public import Papers.arxiv_2207_03982.PartialFraction

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Pole Selections, Worst-Case Geometric Error, Assumptions A1–A5, and Set Limits

Formalizes set distances and $\varepsilon$-neighborhoods (`setPairDist`, `epsNeighborhood`),
Kuratowski set convergence (`TendstoSetKuratowski`), closest-pole subsets (`IsClosestPoleSubset`,
`closestPoles`), per-pole and worst-case geometric pole approximation errors (`poleApproxDist`,
`poleMaxDist`), Assumptions A1–A5 and the plant-pole separation margin `plantSeparationDelta`,
pole sequences, space-filling and geometric convergence rates, and the simple-pole approximation
spaces `simplePoleApproxSpace` (`arXiv:2207.03982v1`, Sections 2 and 3), proved under standard
Lean axioms.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_2207_03982

/-! ### 1. Set Distances, $\varepsilon$-Neighborhoods, and Kuratowski Set Convergence -/

section SetConvergence

/-- Pairwise infimal distance $d(A, B) = \inf_{x \in A, y \in B} d(x, y)$ between subsets of a
pseudo-metric space. -/
def setPairDist {U : Type*} [PseudoMetricSpace U] (A B : Set U) : ℝ :=
  sInf (Set.image2 dist A B)
/-- Definitional expansion of `setPairDist`. -/
theorem setPairDist_def {U : Type*} [PseudoMetricSpace U] (A B : Set U) :
    setPairDist A B = sInf (Set.image2 dist A B) := by rfl
/-- Nonnegativity of `setPairDist`. -/
theorem setPairDist_nonneg {U : Type*} [PseudoMetricSpace U] (A B : Set U) :
    0 ≤ setPairDist A B :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ dist_nonneg

/-- Closed $\varepsilon$-neighborhood $A_\varepsilon = \{x \in U : d(x, A) \le \varepsilon\}$. -/
def epsNeighborhood {U : Type*} [PseudoMetricSpace U] (A : Set U) (ε : ℝ) : Set U :=
  {x : U | Metric.infDist x A ≤ ε}
/-- Definitional expansion of `epsNeighborhood`. -/
theorem epsNeighborhood_def {U : Type*} [PseudoMetricSpace U] (A : Set U) (ε : ℝ) :
    epsNeighborhood A ε = {x : U | Metric.infDist x A ≤ ε} := by rfl
/-- Membership characterization for `epsNeighborhood`. -/
@[simp] theorem mem_epsNeighborhood_iff {U : Type*} [PseudoMetricSpace U]
    {A : Set U} {ε : ℝ} {x : U} : x ∈ epsNeighborhood A ε ↔ Metric.infDist x A ≤ ε := Iff.rfl

/-- Bridge identifying `epsNeighborhood A ε` with `Metric.cthickening ε A` for nonempty `A` and
`0 ≤ ε`. -/
theorem epsNeighborhood_eq_cthickening {U : Type*} [PseudoMetricSpace U] {A : Set U}
    (hA : A.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    epsNeighborhood A ε = Metric.cthickening ε A := by
  ext x; exact (TauCeti.mem_cthickening_iff_infDist_le hA hε).symm

/-- Every set is contained in its $\varepsilon$-neighborhood for `0 ≤ ε`. -/
theorem self_subset_epsNeighborhood {U : Type*} [PseudoMetricSpace U] (A : Set U) {ε : ℝ}
    (hε : 0 ≤ ε) : A ⊆ epsNeighborhood A ε := fun _ hx ↦
  (Metric.infDist_zero_of_mem hx).le.trans hε

/-- Upper bound on Hausdorff distance from mutual $\varepsilon$-neighborhood inclusions. -/
theorem hausdorffDist_le_of_subset_epsNeighborhood {U : Type*} [PseudoMetricSpace U]
    {A B : Set U} {ε : ℝ} (hε : 0 ≤ ε)
    (hAB : A ⊆ epsNeighborhood B ε) (hBA : B ⊆ epsNeighborhood A ε) :
    Metric.hausdorffDist A B ≤ ε :=
  Metric.hausdorffDist_le_of_infDist hε hAB hBA

/-- Every point of `B` lies within distance `< ε` of some point of nonempty bounded `A` whenever
`B` is bounded and `Metric.hausdorffDist A B < ε`. -/
theorem exists_mem_dist_lt_of_hausdorffDist_lt {U : Type*} [PseudoMetricSpace U]
    {A B : Set U} (hA : A.Nonempty) (hbA : Bornology.IsBounded A) (hbB : Bornology.IsBounded B)
    {ε : ℝ} (hH : Metric.hausdorffDist A B < ε) {y : U} (hy : y ∈ B) :
    ∃ x ∈ A, dist y x < ε := by
  have hfin : Metric.hausdorffEDist B A ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨y, hy⟩ hA hbB hbA
  have hlt : Metric.infDist y A < ε :=
    (Metric.infDist_le_hausdorffDist_of_mem hy hfin).trans_lt
      (Metric.hausdorffDist_comm.trans_lt hH)
  exact (Metric.infDist_lt_iff hA).mp hlt

/-- Kuratowski set convergence $\lim_{n \to \infty} S_n = T$, requiring both
`seqSetLiminf S = T` and `seqSetLimsup S = T`. -/
def TendstoSetKuratowski {U : Type*} [TopologicalSpace U] (S : ℕ → Set U) (T : Set U) : Prop :=
  TopologicalSpace.seqSetLiminf S = T ∧ TopologicalSpace.seqSetLimsup S = T
/-- Definitional expansion of `TendstoSetKuratowski`. -/
theorem tendstoSetKuratowski_def {U : Type*} [TopologicalSpace U] (S : ℕ → Set U) (T : Set U) :
    TendstoSetKuratowski S T =
      (TopologicalSpace.seqSetLiminf S = T ∧ TopologicalSpace.seqSetLimsup S = T) := by rfl
/-- Equivalence characterization of `TendstoSetKuratowski`. -/
@[simp] theorem tendstoSetKuratowski_iff {U : Type*} [TopologicalSpace U]
    {S : ℕ → Set U} {T : Set U} :
    TendstoSetKuratowski S T ↔
      TopologicalSpace.seqSetLiminf S = T ∧ TopologicalSpace.seqSetLimsup S = T := Iff.rfl

/-- Sequential characterization of `TopologicalSpace.seqSetLiminf S` in a metric space when
`S n` is nonempty for all `n ≥ 1` (`part1_v2.tex`, Section 2). -/
theorem mem_seqSetLiminf_iff_exists_forall_ge_one {U : Type*} [PseudoMetricSpace U]
    {S : ℕ → Set U} (hS : ∀ ⦃n : ℕ⦄, 1 ≤ n → (S n).Nonempty) {x : U} :
    x ∈ TopologicalSpace.seqSetLiminf S ↔
      ∃ u : ℕ → U, (∀ ⦃n : ℕ⦄, 1 ≤ n → u n ∈ S n) ∧ Tendsto u atTop (𝓝 x) := by
  rw [TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto]
  refine ⟨fun ⟨u, hu_lim, hu_mem⟩ ↦ ?_, fun ⟨u, hu_mem, hu_lim⟩ ↦
    ⟨u, hu_lim, (eventually_ge_atTop 1).mono fun n hn ↦ hu_mem hn⟩⟩
  rw [Filter.eventually_atTop] at hu_mem
  obtain ⟨N, hN⟩ := hu_mem
  classical
  let v : ℕ → U := fun n ↦
    if hnN : N ≤ n then u n else if hn1 : 1 ≤ n then (hS hn1).some else x
  refine ⟨v, fun n hn1 ↦ ?_, hu_lim.congr' ?_⟩
  · dsimp only [v]; split_ifs with hnN
    · exact hN n hnN
    · exact (hS hn1).some_mem
  · filter_upwards [eventually_ge_atTop N] with n hnN
    simp [v, hnN]

/-- Subsequential characterization of `TopologicalSpace.seqSetLimsup S` in a metric space
matching `1`-indexed subsequences (`part1_v2.tex`, Section 2). -/
theorem mem_seqSetLimsup_iff_exists_subseq_ge_one {U : Type*} [PseudoMetricSpace U]
    {S : ℕ → Set U} {x : U} :
    x ∈ TopologicalSpace.seqSetLimsup S ↔
      ∃ (φ : ℕ → ℕ) (u : ℕ → U), StrictMono φ ∧
        (∀ ⦃m : ℕ⦄, 1 ≤ m → 1 ≤ φ m ∧ u m ∈ S (φ m)) ∧ Tendsto u atTop (𝓝 x) := by
  rw [TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq]
  refine ⟨fun ⟨φ, u, hφ, hu_lim, hu_mem⟩ ↦ ?_, fun ⟨φ, u, hφ, hu_mem, hu_lim⟩ ↦ ?_⟩
  · refine ⟨fun m ↦ φ (m + 1), fun m ↦ u (m + 1),
      fun a b hab ↦ hφ (Nat.add_lt_add_right hab 1), fun m hm ↦ ?_,
      hu_lim.comp (tendsto_add_atTop_nat 1)⟩
    exact ⟨(by omega : 1 ≤ m + 1).trans (hφ.id_le (m + 1)), hu_mem (m + 1)⟩
  · refine ⟨fun k ↦ φ (k + 1), fun k ↦ u (k + 1),
      fun a b hab ↦ hφ (Nat.add_lt_add_right hab 1),
      hu_lim.comp (tendsto_add_atTop_nat 1), fun k ↦ (hu_mem (Nat.succ_pos k)).2⟩

end SetConvergence

/-! ### 2. Closest-Pole Subsets and Worst-Case Geometric Approximation Error -/

section ClosestPoles

/-- `A` is an `m`-closest subset of candidate poles `P` to target pole `q` (`\mathcal{P}(q)` /
`\mathcal{P}(q, j)` in `arXiv:2207.03982v1`). When `P.card < m`, `A` equals `P`. -/
def IsClosestPoleSubset (P : Finset ℂ) (q : ℂ) (m : ℕ) (A : Finset ℂ) : Prop :=
  A ⊆ P ∧ A.card = min m P.card ∧ ∀ p ∈ A, ∀ p' ∈ P \ A, dist p q ≤ dist p' q
/-- Definitional expansion of `IsClosestPoleSubset`. -/
theorem isClosestPoleSubset_def (P : Finset ℂ) (q : ℂ) (m : ℕ) (A : Finset ℂ) :
    IsClosestPoleSubset P q m A =
      (A ⊆ P ∧ A.card = min m P.card ∧ ∀ p ∈ A, ∀ p' ∈ P \ A, dist p q ≤ dist p' q) := by rfl

/-- Existence of an `m`-closest pole subset `A ⊆ P` for any finite set `P`, pole `q`, and
`m : ℕ`. -/
theorem exists_isClosestPoleSubset (P : Finset ℂ) (q : ℂ) (m : ℕ) :
    ∃ A : Finset ℂ, IsClosestPoleSubset P q m A := by
  classical
  induction m with
  | zero => exact ⟨∅, Finset.empty_subset P, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨A, hAP, hcard, hsep⟩ := ih
    by_cases hle : P.card ≤ m
    · refine ⟨A, hAP, ?_, hsep⟩
      rw [hcard, min_eq_right hle, min_eq_right (hle.trans (Nat.le_succ m))]
    · push Not at hle
      have hcard_eq : A.card = m := hcard.trans (min_eq_left hle.le)
      have hrem_ne : (P \ A).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
        intro hsub
        exact absurd (Finset.card_le_card hsub) (by omega)
      obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := (P \ A).exists_min_image (fun p ↦ dist p q) hrem_ne
      have hp₀P : p₀ ∈ P := (Finset.mem_sdiff.mp hp₀_mem).1
      have hp₀A : p₀ ∉ A := (Finset.mem_sdiff.mp hp₀_mem).2
      refine ⟨insert p₀ A, Finset.insert_subset hp₀P hAP, ?_, fun p hp p' hp' ↦ ?_⟩
      · rw [Finset.card_insert_of_notMem hp₀A, hcard_eq, min_eq_left (Nat.succ_le_of_lt hle)]
      · have hp'A : p' ∈ P \ A := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp').1,
          fun h ↦ (Finset.mem_sdiff.mp hp').2 (Finset.mem_insert_of_mem h)⟩
        rcases Finset.mem_insert.mp hp with rfl | hpA
        · exact hp₀_min p' hp'A
        · exact hsep p hpA p' hp'A

/-- Canonical choice of `m`-closest poles in `P` to `q`. -/
def closestPoles (P : Finset ℂ) (q : ℂ) (m : ℕ) : Finset ℂ :=
  Classical.choose (exists_isClosestPoleSubset P q m)
/-- `closestPoles P q m` satisfies `IsClosestPoleSubset P q m`. -/
theorem closestPoles_isClosestPoleSubset (P : Finset ℂ) (q : ℂ) (m : ℕ) :
    IsClosestPoleSubset P q m (closestPoles P q m) :=
  Classical.choose_spec (exists_isClosestPoleSubset P q m)
/-- `closestPoles P q m` is a subset of `P`. -/
theorem closestPoles_subset (P : Finset ℂ) (q : ℂ) (m : ℕ) : closestPoles P q m ⊆ P :=
  (closestPoles_isClosestPoleSubset P q m).1
/-- Cardinality of `closestPoles P q m`. -/
@[simp] theorem card_closestPoles (P : Finset ℂ) (q : ℂ) (m : ℕ) :
    (closestPoles P q m).card = min m P.card :=
  (closestPoles_isClosestPoleSubset P q m).2.1
/-- When `m ≤ P.card`, `closestPoles P q m` has cardinality `m`. -/
theorem card_closestPoles_of_le {P : Finset ℂ} (q : ℂ) {m : ℕ} (hm : m ≤ P.card) :
    (closestPoles P q m).card = m := by rw [card_closestPoles, min_eq_left hm]

/-- Complex conjugation preserves `IsClosestPoleSubset` on conjugation-closed pole sets. -/
theorem isClosestPoleSubset_map_star {P A : Finset ℂ}
    (hP_conj : ∀ p ∈ P, star p ∈ P) {q : ℂ} {m : ℕ} (hA : IsClosestPoleSubset P q m A) :
    IsClosestPoleSubset P (star q) m (A.map ⟨star, star_injective⟩) := by
  obtain ⟨hAP, hcard, hsep⟩ := hA
  refine ⟨fun p hp ↦ ?_, ?_, fun p hp p' hp' ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hp
    exact hP_conj a (hAP ha)
  · rw [Finset.card_map, hcard]
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hp
    have hp's : star p' ∈ P \ A := by
      rw [Finset.mem_sdiff] at hp' ⊢
      exact ⟨hP_conj p' hp'.1, fun h ↦ hp'.2
        (by simpa using Finset.mem_map_of_mem ⟨star, star_injective⟩ h)⟩
    change dist (star a) (star q) ≤ dist p' (star q)
    rw [dist_star_star]
    exact (hsep a ha (star p') hp's).trans_eq (by rw [← dist_star_star (star p') q, star_star])

/-- Maximum distance $\max_{p \in A} |p - q|$ from `q` to a finite pole set `A` (`0` if `A = ∅`). -/
def poleSetMaxDist (q : ℂ) (A : Finset ℂ) : ℝ :=
  if h : A.Nonempty then A.sup' h (fun p ↦ dist p q) else 0
/-- Definitional expansion of `poleSetMaxDist`. -/
theorem poleSetMaxDist_def (q : ℂ) (A : Finset ℂ) :
    poleSetMaxDist q A = if h : A.Nonempty then A.sup' h (fun p ↦ dist p q) else 0 := by rfl
/-- `poleSetMaxDist` of the empty set is `0`. -/
@[simp] theorem poleSetMaxDist_empty (q : ℂ) : poleSetMaxDist q ∅ = 0 := by
  simp [poleSetMaxDist_def]
/-- Nonnegativity of `poleSetMaxDist`. -/
theorem poleSetMaxDist_nonneg (q : ℂ) (A : Finset ℂ) : 0 ≤ poleSetMaxDist q A := by
  rw [poleSetMaxDist_def]; split_ifs with h
  · obtain ⟨p, hp⟩ := h; exact dist_nonneg.trans (Finset.le_sup' (fun x ↦ dist x q) hp)
  · exact le_rfl
/-- Every element of `A` has distance to `q` at most `poleSetMaxDist q A`. -/
theorem dist_le_poleSetMaxDist {q : ℂ} {A : Finset ℂ} {p : ℂ} (hp : p ∈ A) :
    dist p q ≤ poleSetMaxDist q A := by
  rw [poleSetMaxDist_def, dite_eq_left ⟨p, hp⟩]; exact Finset.le_sup' (fun x ↦ dist x q) hp
/-- Upper-bound characterization of `poleSetMaxDist` for `0 ≤ M`. -/
theorem poleSetMaxDist_le_iff {q : ℂ} {A : Finset ℂ} {M : ℝ} (hM : 0 ≤ M) :
    poleSetMaxDist q A ≤ M ↔ ∀ p ∈ A, dist p q ≤ M := by
  rw [poleSetMaxDist_def]; split_ifs with h
  · exact Finset.sup'_le_iff h (fun x ↦ dist x q)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, hM]
/-- Strict upper-bound characterization of `poleSetMaxDist` for `0 < M`. -/
theorem poleSetMaxDist_lt_iff {q : ℂ} {A : Finset ℂ} {M : ℝ} (hM : 0 < M) :
    poleSetMaxDist q A < M ↔ ∀ p ∈ A, dist p q < M := by
  rw [poleSetMaxDist_def]; split_ifs with h
  · exact Finset.sup'_lt_iff h
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, hM]
/-- Conjugation invariance of `poleSetMaxDist`. -/
theorem poleSetMaxDist_map_star (q : ℂ) (A : Finset ℂ) :
    poleSetMaxDist (star q) (A.map ⟨star, star_injective⟩) = poleSetMaxDist q A := by
  refine le_antisymm ((poleSetMaxDist_le_iff (poleSetMaxDist_nonneg q A)).mpr fun p hp ↦ ?_)
    ((poleSetMaxDist_le_iff (poleSetMaxDist_nonneg _ _)).mpr fun a ha ↦ ?_)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hp
    simpa only [Function.Embedding.coeFn_mk, dist_star_star] using dist_le_poleSetMaxDist ha
  · rw [← dist_star_star]
    exact dist_le_poleSetMaxDist (q := star q) (Finset.mem_map_of_mem ⟨star, star_injective⟩ ha)

/-- Variational optimality of `IsClosestPoleSubset`: for any `B ⊆ P` with `min m P.card ≤ B.card`,
every `a ∈ A` is no farther from `q` than some element `b ∈ B`. -/
theorem isClosestPoleSubset_forall_exists_le {P A B : Finset ℂ} {q : ℂ} {m : ℕ}
    (hA : IsClosestPoleSubset P q m A) (hBP : B ⊆ P) (hcard : min m P.card ≤ B.card) :
    ∀ a ∈ A, ∃ b ∈ B, dist a q ≤ dist b q := by
  classical
  intro a ha
  by_cases hBA : B ⊆ A
  · have hEq : B = A := Finset.eq_of_subset_of_card_le hBA (hA.2.1 ▸ hcard)
    exact ⟨a, hEq ▸ ha, le_rfl⟩
  · obtain ⟨b, hbB, hbA⟩ := Finset.not_subset.mp hBA
    exact ⟨b, hbB, hA.2.2 a ha b (Finset.mem_sdiff.mpr ⟨hBP hbB, hbA⟩)⟩

/-- Variational upper bound on `poleSetMaxDist q A` from any subset `B ⊆ P` of cardinality at
least `min m P.card`. -/
theorem poleSetMaxDist_le_of_isClosestPoleSubset {P A B : Finset ℂ} {q : ℂ} {m : ℕ}
    (hA : IsClosestPoleSubset P q m A) (hBP : B ⊆ P) (hcard : min m P.card ≤ B.card) :
    poleSetMaxDist q A ≤ poleSetMaxDist q B := by
  rw [poleSetMaxDist_le_iff (poleSetMaxDist_nonneg q B)]
  intro a ha
  obtain ⟨b, hb, hle⟩ := isClosestPoleSubset_forall_exists_le hA hBP hcard a ha
  exact hle.trans (dist_le_poleSetMaxDist hb)

/-- Tie-breaking independence: any two `m`-closest subsets `A₁, A₂` of `P` to `q` have the same
maximum distance `poleSetMaxDist q`. -/
theorem poleSetMaxDist_eq_of_isClosestPoleSubset {P A₁ A₂ : Finset ℂ} {q : ℂ} {m : ℕ}
    (h₁ : IsClosestPoleSubset P q m A₁) (h₂ : IsClosestPoleSubset P q m A₂) :
    poleSetMaxDist q A₁ = poleSetMaxDist q A₂ :=
  le_antisymm (poleSetMaxDist_le_of_isClosestPoleSubset h₁ h₂.1 h₂.2.1.ge)
    (poleSetMaxDist_le_of_isClosestPoleSubset h₂ h₁.1 h₁.2.1.ge)

/-- Monotonicity of `poleSetMaxDist` in the multiplicity parameter `j ≤ m`. -/
theorem poleSetMaxDist_mono_of_isClosestPoleSubset {P A₁ A₂ : Finset ℂ} {q : ℂ} {j m : ℕ}
    (hjm : j ≤ m) (h₁ : IsClosestPoleSubset P q j A₁) (h₂ : IsClosestPoleSubset P q m A₂) :
    poleSetMaxDist q A₁ ≤ poleSetMaxDist q A₂ :=
  poleSetMaxDist_le_of_isClosestPoleSubset h₁ h₂.1
    (h₂.2.1.symm ▸ min_le_min_right P.card hjm)

end ClosestPoles

/-! ### 3. Worst-Case Pole Distance $D(\mathcal{P})$ and Assumptions A1–A5 -/

section PoleDistanceAndAssumptions

variable {mHat nHat : Type*} [Fintype mHat] [Fintype nHat]

/-- Distance $\hat{d}(q) = \max_{p \in \mathcal{P}(q)} |p - q|$ from pole `q` of `S` to the
farthest of its `S.poleMultiplicity q` closest poles in `P`. -/
def poleApproxDist (S : StrictlyProperTransferFun mHat nHat) (P : Finset ℂ) (q : ℂ) : ℝ :=
  poleSetMaxDist q (closestPoles P q (S.poleMultiplicity q))
/-- Definitional expansion of `poleApproxDist`. -/
theorem poleApproxDist_def (S : StrictlyProperTransferFun mHat nHat) (P : Finset ℂ) (q : ℂ) :
    poleApproxDist S P q = poleSetMaxDist q (closestPoles P q (S.poleMultiplicity q)) := by rfl
/-- Nonnegativity of `poleApproxDist`. -/
theorem poleApproxDist_nonneg (S : StrictlyProperTransferFun mHat nHat) (P : Finset ℂ) (q : ℂ) :
    0 ≤ poleApproxDist S P q := poleSetMaxDist_nonneg _ _
/-- `poleApproxDist S P q` agrees with `poleSetMaxDist q A` for any `IsClosestPoleSubset`. -/
theorem poleApproxDist_eq_of_isClosestPoleSubset (S : StrictlyProperTransferFun mHat nHat)
    {P A : Finset ℂ} {q : ℂ} (hA : IsClosestPoleSubset P q (S.poleMultiplicity q) A) :
    poleApproxDist S P q = poleSetMaxDist q A :=
  poleSetMaxDist_eq_of_isClosestPoleSubset (closestPoles_isClosestPoleSubset _ _ _) hA

/-- Worst-case geometric pole approximation error $D(\mathcal{P}) = \max_{q \in \mathcal{Q}}
\hat{d}(q)$ (`0` when `S = 0`). -/
def poleMaxDist (S : StrictlyProperTransferFun mHat nHat) (P : Finset ℂ) : ℝ :=
  if h : S.poles.Nonempty then S.poles.sup' h (poleApproxDist S P) else 0
/-- Definitional expansion of `poleMaxDist`. -/
theorem poleMaxDist_def (S : StrictlyProperTransferFun mHat nHat) (P : Finset ℂ) :
    poleMaxDist S P =
      if h : S.poles.Nonempty then S.poles.sup' h (poleApproxDist S P) else 0 := by rfl
/-- Nonnegativity of `poleMaxDist`. -/
theorem poleMaxDist_nonneg (S : StrictlyProperTransferFun mHat nHat) (P : Finset ℂ) :
    0 ≤ poleMaxDist S P := by
  rw [poleMaxDist_def]; split_ifs with h
  · obtain ⟨q, hq⟩ := h
    exact (poleApproxDist_nonneg S P q).trans (Finset.le_sup' (poleApproxDist S P) hq)
  · exact le_rfl
/-- `poleMaxDist` of the zero transfer function is `0`. -/
@[simp] theorem poleMaxDist_zero (P : Finset ℂ) :
    poleMaxDist (0 : StrictlyProperTransferFun mHat nHat) P = 0 := by
  have hemp : (0 : StrictlyProperTransferFun mHat nHat).poles = ∅ := by simp
  simp [poleMaxDist_def, hemp]
/-- Every pole `q ∈ S.poles` satisfies `poleApproxDist S P q ≤ poleMaxDist S P`. -/
theorem poleApproxDist_le_poleMaxDist {S : StrictlyProperTransferFun mHat nHat}
    (P : Finset ℂ) {q : ℂ} (hq : q ∈ S.poles) :
    poleApproxDist S P q ≤ poleMaxDist S P := by
  rw [poleMaxDist_def, dite_eq_left ⟨q, hq⟩]; exact Finset.le_sup' (poleApproxDist S P) hq
/-- Upper-bound characterization of `poleMaxDist` for `0 ≤ M`. -/
theorem poleMaxDist_le_iff {S : StrictlyProperTransferFun mHat nHat} {P : Finset ℂ}
    {M : ℝ} (hM : 0 ≤ M) :
    poleMaxDist S P ≤ M ↔ ∀ q ∈ S.poles, poleApproxDist S P q ≤ M := by
  rw [poleMaxDist_def]; split_ifs with h
  · exact Finset.sup'_le_iff h (poleApproxDist S P)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, hM]
/-- Strict upper-bound characterization of `poleMaxDist` for `0 < M`. -/
theorem poleMaxDist_lt_iff {S : StrictlyProperTransferFun mHat nHat} {P : Finset ℂ}
    {M : ℝ} (hM : 0 < M) :
    poleMaxDist S P < M ↔ ∀ q ∈ S.poles, poleApproxDist S P q < M := by
  rw [poleMaxDist_def]; split_ifs with h
  · exact Finset.sup'_lt_iff h
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, hM]

/-- Closed-ball truncation preserves or decreases `poleMaxDist`: if every pole `q` of `S` satisfies
`‖q‖ + poleMaxDist S P ≤ r`, then intersecting `P` with `closedBall 0 r` retains all closest poles
to `S.poles` and satisfies `poleMaxDist S (P.filter (‖·‖ ≤ r)) ≤ poleMaxDist S P`. -/
theorem poleMaxDist_filter_norm_le {S : StrictlyProperTransferFun mHat nHat} {P : Finset ℂ}
    {r : ℝ} (hr : ∀ q ∈ S.poles, ‖q‖ + poleMaxDist S P ≤ r) :
    poleMaxDist S (P.filter fun p ↦ ‖p‖ ≤ r) ≤ poleMaxDist S P := by
  rw [poleMaxDist_le_iff (poleMaxDist_nonneg S P)]
  intro q hq
  set P' := P.filter fun p ↦ ‖p‖ ≤ r
  set m := S.poleMultiplicity q
  set A := closestPoles P q m
  have hA := closestPoles_isClosestPoleSubset P q m
  have hAP' : A ⊆ P' := fun p hp ↦ Finset.mem_filter.mpr ⟨hA.1 hp, by
    have hd : dist p q ≤ poleMaxDist S P :=
      (dist_le_poleSetMaxDist hp).trans (poleApproxDist_le_poleMaxDist P hq)
    have htr : ‖p‖ ≤ ‖q‖ + dist p q := by simpa [dist_eq_norm] using norm_add_le q (p - q)
    linarith [hr q hq]⟩
  have hcard : min m P'.card ≤ A.card := by
    rw [hA.2.1]; exact min_le_min_left m (Finset.card_le_card (Finset.filter_subset _ P))
  exact (poleSetMaxDist_le_of_isClosestPoleSubset (closestPoles_isClosestPoleSubset P' q m)
    hAP' hcard).trans (poleApproxDist_le_poleMaxDist P hq)

/-- Containment of a finite pole set `P` in $\overline{B}_r$ with $r \in (0, 1)$. -/
def PolesInClosedBall (P : Finset ℂ) (r : ℝ) : Prop :=
  0 < r ∧ r < 1 ∧ (P : Set ℂ) ⊆ Metric.closedBall 0 r
/-- Definitional expansion of `PolesInClosedBall`. -/
theorem polesInClosedBall_def (P : Finset ℂ) (r : ℝ) :
    PolesInClosedBall P r = (0 < r ∧ r < 1 ∧ (P : Set ℂ) ⊆ Metric.closedBall 0 r) := by rfl

/-- Assumption A1 (`arXiv:2207.03982v1`, Section 3.1): there exists $r \in (0, 1)$ such that
$\mathcal{P} \subset \overline{B}_r$. -/
def AssumptionA1 (P : Finset ℂ) : Prop := ∃ r : ℝ, PolesInClosedBall P r
/-- Definitional expansion of `AssumptionA1`. -/
theorem assumptionA1_def (P : Finset ℂ) :
    AssumptionA1 P = ∃ r : ℝ, PolesInClosedBall P r := by rfl

/-- For finite sets `P`, Assumption A1 is equivalent to `(P : Set ℂ) ⊆ Complex.openUnitDisk`. -/
theorem assumptionA1_iff_subset_openUnitDisk {P : Finset ℂ} :
    AssumptionA1 P ↔ (P : Set ℂ) ⊆ Complex.openUnitDisk := by
  refine ⟨fun ⟨r, _, hr1, hsub⟩ p hp ↦ Complex.mem_openUnitDisk_iff.mpr
    ((mem_closedBall_zero_iff.mp (hsub hp)).trans_lt hr1), fun hsub ↦ ?_⟩
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
  · let r₀ : ℝ := P.sup' hne fun p ↦ ‖p‖
    have hr₀_lt : r₀ < 1 := (Finset.sup'_lt_iff hne).mpr fun p hp ↦
      Complex.mem_openUnitDisk_iff.mp (hsub hp)
    have hr₀_nn : 0 ≤ r₀ := by
      obtain ⟨p, hp⟩ := hne; exact (norm_nonneg p).trans (Finset.le_sup' (fun x ↦ ‖x‖) hp)
    refine ⟨(r₀ + 1) / 2, by linarith, by linarith, fun p hp ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    linarith [Finset.le_sup' (fun x : ℂ ↦ ‖x‖) hp]

/-- Assumption A2 (`arXiv:2207.03982v1`, Section 3.1): $|\mathcal{P}| \ge m_{\max}$. -/
def AssumptionA2 (S : StrictlyProperTransferFun mHat nHat) (P : Finset ℂ) : Prop :=
  S.maxPoleMultiplicity ≤ P.card
/-- Definitional expansion of `AssumptionA2`. -/
theorem assumptionA2_def (S : StrictlyProperTransferFun mHat nHat) (P : Finset ℂ) :
    AssumptionA2 S P = (S.maxPoleMultiplicity ≤ P.card) := by rfl

/-- Assumption A3 (`arXiv:2207.03982v1`, Section 3.1): $\mathcal{P}$ is closed under complex
conjugation. -/
def AssumptionA3 (P : Finset ℂ) : Prop := ∀ p ∈ P, star p ∈ P
/-- Definitional expansion of `AssumptionA3`. -/
theorem assumptionA3_def (P : Finset ℂ) : AssumptionA3 P = ∀ p ∈ P, star p ∈ P := by rfl

/-- Assumption A4 (`arXiv:2207.03982v1`, Section 3.1): $D(\mathcal{P}) < 1$. -/
def AssumptionA4 (S : StrictlyProperTransferFun mHat nHat) (P : Finset ℂ) : Prop :=
  poleMaxDist S P < 1
/-- Definitional expansion of `AssumptionA4`. -/
theorem assumptionA4_def (S : StrictlyProperTransferFun mHat nHat) (P : Finset ℂ) :
    AssumptionA4 S P = (poleMaxDist S P < 1) := by rfl

/-- Assumption A5 (`arXiv:2207.03982v1`, Section 3.1): for a finite set of plant poles
$\sigma \subset \mathbb{D}$ and closest-pole selections $\mathcal{P}(q)$, every $q \in \mathcal{Q}$
and $\lambda \in \sigma$ with $\lambda \ne q$ satisfies $\lambda \notin \mathcal{P}(q)$. -/
def AssumptionA5 (S : StrictlyProperTransferFun mHat nHat) (P σ : Finset ℂ)
    (Psub : ℂ → Finset ℂ) : Prop :=
  (σ : Set ℂ) ⊆ Complex.openUnitDisk ∧
    (∀ q ∈ S.poles, IsClosestPoleSubset P q (S.poleMultiplicity q) (Psub q)) ∧
    ∀ q ∈ S.poles, ∀ lam ∈ σ, lam ≠ q → lam ∉ Psub q
/-- Definitional expansion of `AssumptionA5`. -/
theorem assumptionA5_def (S : StrictlyProperTransferFun mHat nHat) (P σ : Finset ℂ)
    (Psub : ℂ → Finset ℂ) :
    AssumptionA5 S P σ Psub =
      ((σ : Set ℂ) ⊆ Complex.openUnitDisk ∧
        (∀ q ∈ S.poles, IsClosestPoleSubset P q (S.poleMultiplicity q) (Psub q)) ∧
        ∀ q ∈ S.poles, ∀ lam ∈ σ, lam ≠ q → lam ∉ Psub q) := by rfl

/-- Plant-pole separation $\delta = \min_{q \in \mathcal{Q}, \lambda \in \sigma, \lambda \ne q}
d(\lambda, \mathcal{P}(q))$ (`arXiv:2207.03982v1`, Section 3.1; `1` when the index set of distinct
pairs is empty). -/
def plantSeparationDelta (S : StrictlyProperTransferFun mHat nHat) (σ : Finset ℂ)
    (Psub : ℂ → Finset ℂ) : ℝ := by
  classical
  let pairs := (S.poles ×ˢ σ).filter fun x : ℂ × ℂ ↦ x.2 ≠ x.1
  exact if h : pairs.Nonempty then
    pairs.inf' h (fun x ↦ Metric.infDist x.2 (Psub x.1 : Set ℂ))
  else 1

/-- Under `AssumptionA2` and `AssumptionA5`, the separation margin `plantSeparationDelta` is
strictly positive and lower-bounds `Metric.infDist lam (Psub q)` for all `q ∈ S.poles` and
`lam ∈ σ` with `lam ≠ q`. -/
theorem plantSeparationDelta_pos_and_le {S : StrictlyProperTransferFun mHat nHat}
    {P σ : Finset ℂ} {Psub : ℂ → Finset ℂ}
    (hA2 : AssumptionA2 S P) (hA5 : AssumptionA5 S P σ Psub) :
    0 < plantSeparationDelta S σ Psub ∧
      ∀ q ∈ S.poles, ∀ lam ∈ σ, lam ≠ q →
        plantSeparationDelta S σ Psub ≤ Metric.infDist lam (Psub q : Set ℂ) := by
  classical
  let pairs := (S.poles ×ˢ σ).filter fun x : ℂ × ℂ ↦ x.2 ≠ x.1
  have hpos_pair : ∀ x ∈ pairs, 0 < Metric.infDist x.2 (Psub x.1 : Set ℂ) := fun x hx ↦ by
    dsimp only [pairs] at hx
    obtain ⟨hprod, hne⟩ := Finset.mem_filter.mp hx
    obtain ⟨hq, hlam⟩ := Finset.mem_product.mp hprod
    have hmq_pos : 0 < S.poleMultiplicity x.1 := (S.poleMultiplicity_pos_iff x.1).mpr hq
    have hmq_le : S.poleMultiplicity x.1 ≤ P.card :=
      (S.poleMultiplicity_le_maxPoleMultiplicity x.1).trans hA2
    have hsub_ne : ((Psub x.1 : Set ℂ)).Nonempty := by
      rw [Finset.coe_nonempty, ← Finset.card_pos, (hA5.2.1 x.1 hq).2.1, min_eq_left hmq_le]
      exact hmq_pos
    rw [← (Psub x.1).finite_toSet.isClosed.notMem_iff_infDist_pos hsub_ne]
    exact hA5.2.2 x.1 hq x.2 hlam hne
  set delta := if h : pairs.Nonempty then
    pairs.inf' h (fun x ↦ Metric.infDist x.2 (Psub x.1 : Set ℂ)) else 1
  have hdelta_eq : plantSeparationDelta S σ Psub = delta := by
    unfold plantSeparationDelta; congr! 1
  rw [hdelta_eq]
  have hmem_pair : ∀ {q lam : ℂ}, q ∈ S.poles → lam ∈ σ → lam ≠ q → (q, lam) ∈ pairs :=
    fun hq hlam hne ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq, hlam⟩, hne⟩
  dsimp only [delta]
  split_ifs with h
  · refine ⟨(Finset.lt_inf'_iff h).mpr hpos_pair, fun q hq lam hlam hne ↦ ?_⟩
    exact Finset.inf'_le (fun x : ℂ × ℂ ↦ Metric.infDist x.2 (Psub x.1 : Set ℂ))
      (hmem_pair hq hlam hne)
  · exact ⟨one_pos, fun q hq lam hlam hne ↦ False.elim (h ⟨(q, lam), hmem_pair hq hlam hne⟩)⟩

/-- Lower-bound criterion for `plantSeparationDelta`: any `δ ≤ 1` that lower-bounds
`Metric.infDist lam (Psub q)` for all `q ∈ S.poles` and `lam ∈ σ` with `lam ≠ q` satisfies
`δ ≤ plantSeparationDelta S σ Psub`. -/
theorem le_plantSeparationDelta {S : StrictlyProperTransferFun mHat nHat} {σ : Finset ℂ}
    {Psub : ℂ → Finset ℂ} {δ : ℝ} (hδ1 : δ ≤ 1)
    (hsep : ∀ q ∈ S.poles, ∀ lam ∈ σ, lam ≠ q → δ ≤ Metric.infDist lam (Psub q : Set ℂ)) :
    δ ≤ plantSeparationDelta S σ Psub := by
  classical
  let pairs := (S.poles ×ˢ σ).filter fun x : ℂ × ℂ ↦ x.2 ≠ x.1
  set delta := if hp : pairs.Nonempty then
    pairs.inf' hp (fun x ↦ Metric.infDist x.2 (Psub x.1 : Set ℂ)) else 1
  have hdelta_eq : plantSeparationDelta S σ Psub = delta := by
    unfold plantSeparationDelta; congr! 1
  rw [hdelta_eq]
  dsimp only [delta]
  split_ifs with hp
  · refine (Finset.le_inf'_iff hp (fun x ↦ Metric.infDist x.2 (Psub x.1 : Set ℂ))).mpr
      fun x hx ↦ ?_
    obtain ⟨hprod, hne⟩ := Finset.mem_filter.mp hx
    obtain ⟨hq, hlam⟩ := Finset.mem_product.mp hprod
    exact hsep x.1 hq x.2 hlam hne
  · exact hδ1

end PoleDistanceAndAssumptions

/-! ### 4. Pole Sequences, Space-Filling, Convergence Rates, and Simple-Pole Subspaces -/

section PoleSequences

/-- A sequence of poles $\{\mathcal{P}_n\}_{n=1}^\infty$: for every $n \ge 1$, $\mathcal{P}_n$ is a
nonempty finite subset of $\mathbb{D}$ closed under complex conjugation (`part1_v2.tex`,
Sections 2 and 3.2). -/
def IsPoleSequence (P : ℕ → Finset ℂ) : Prop :=
  ∀ ⦃n : ℕ⦄, 1 ≤ n →
    (P n).Nonempty ∧ ((P n : Set ℂ) ⊆ Complex.openUnitDisk) ∧ AssumptionA3 (P n)
/-- Definitional expansion of `IsPoleSequence`. -/
theorem isPoleSequence_def (P : ℕ → Finset ℂ) :
    IsPoleSequence P = ∀ ⦃n : ℕ⦄, 1 ≤ n →
      (P n).Nonempty ∧ ((P n : Set ℂ) ⊆ Complex.openUnitDisk) ∧ AssumptionA3 (P n) := by rfl

/-- A pole sequence $\{\mathcal{P}_n\}_{n=1}^\infty$ is space-filling if
$d_H(\mathcal{P}_n, \overline{\mathbb{D}}) \to 0$ as $n \to \infty$. -/
def IsSpaceFilling (P : ℕ → Finset ℂ) : Prop :=
  IsPoleSequence P ∧
    Tendsto (fun n : ℕ ↦ Metric.hausdorffDist (P n : Set ℂ) Complex.closedUnitDisk) atTop (𝓝 0)
/-- Definitional expansion of `IsSpaceFilling`. -/
theorem isSpaceFilling_def (P : ℕ → Finset ℂ) :
    IsSpaceFilling P = (IsPoleSequence P ∧
      Tendsto (fun n : ℕ ↦ Metric.hausdorffDist (P n : Set ℂ) Complex.closedUnitDisk)
        atTop (𝓝 0)) := by rfl

/-- A pole sequence $\{\mathcal{P}_n\}_{n=1}^\infty$ exhibits geometric convergence on
$\frac{1}{z}\mathcal{R}\mathcal{H}_\infty$ of dimensions `mHat × nHat` if $D(\mathcal{P}_n) \to 0$
for every $S \in \frac{1}{z}\mathcal{R}\mathcal{H}_\infty$. -/
def ExhibitsGeometricConvergence (mHat nHat : Type*) [Fintype mHat] [Fintype nHat]
    (P : ℕ → Finset ℂ) : Prop :=
  IsPoleSequence P ∧
    ∀ S : StrictlyProperTransferFun mHat nHat,
      Tendsto (fun n : ℕ ↦ poleMaxDist S (P n)) atTop (𝓝 0)
/-- Definitional expansion of `ExhibitsGeometricConvergence`. -/
theorem exhibitsGeometricConvergence_def (mHat nHat : Type*) [Fintype mHat] [Fintype nHat]
    (P : ℕ → Finset ℂ) :
    ExhibitsGeometricConvergence mHat nHat P = (IsPoleSequence P ∧
      ∀ S : StrictlyProperTransferFun mHat nHat,
        Tendsto (fun n : ℕ ↦ poleMaxDist S (P n)) atTop (𝓝 0)) := by rfl

/-- A pole sequence $\{\mathcal{P}_n\}_{n=1}^\infty$ has geometric convergence rate $1 / n^k$
($k > 0$) if for each $S \in \frac{1}{z}\mathcal{R}\mathcal{H}_\infty$ there exists $c_S > 0$ such
that $D(\mathcal{P}_n) \le c_S / n^k$ for all integers $n \ge 1$. -/
def GeometricConvergenceRate (mHat nHat : Type*) [Fintype mHat] [Fintype nHat]
    (P : ℕ → Finset ℂ) (k : ℝ) : Prop :=
  IsPoleSequence P ∧ 0 < k ∧
    ∀ S : StrictlyProperTransferFun mHat nHat, ∃ cS > 0,
      ∀ ⦃n : ℕ⦄, 1 ≤ n → poleMaxDist S (P n) ≤ cS / (n : ℝ) ^ k
/-- Definitional expansion of `GeometricConvergenceRate`. -/
theorem geometricConvergenceRate_def (mHat nHat : Type*) [Fintype mHat] [Fintype nHat]
    (P : ℕ → Finset ℂ) (k : ℝ) :
    GeometricConvergenceRate mHat nHat P k = (IsPoleSequence P ∧ 0 < k ∧
      ∀ S : StrictlyProperTransferFun mHat nHat, ∃ cS > 0,
        ∀ ⦃n : ℕ⦄, 1 ≤ n → poleMaxDist S (P n) ≤ cS / (n : ℝ) ^ k) := by rfl

/-- Every pole sequence with geometric convergence rate $1 / n^k$ ($k > 0$) exhibits geometric
convergence. -/
theorem GeometricConvergenceRate.exhibitsGeometricConvergence {mHat nHat : Type*}
    [Fintype mHat] [Fintype nHat] {P : ℕ → Finset ℂ} {k : ℝ}
    (h : GeometricConvergenceRate mHat nHat P k) :
    ExhibitsGeometricConvergence mHat nHat P := by
  refine ⟨h.1, fun S ↦ ?_⟩
  obtain ⟨cS, _, hcS⟩ := h.2.2 S
  have hlim : Tendsto (fun n : ℕ ↦ cS / (n : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop h.2.1).comp tendsto_natCast_atTop_atTop)
  exact squeeze_zero' (Eventually.of_forall fun n ↦ poleMaxDist_nonneg S (P n))
    ((eventually_ge_atTop 1).mono fun n hn ↦ hcS hn) hlim

/-- Space $\mathcal{A}(\mathcal{P}) \subseteq \frac{1}{z}\mathcal{R}\mathcal{H}_\infty$ of real
rational strictly proper stable transfer functions expressible as simple-pole sums
$\sum_{p \in \mathcal{P}} G_p \frac{1}{z - p}$ (`part1_v2.tex`, Section 3.2). -/
def simplePoleApproxSpace (mHat nHat : Type*) [Fintype mHat] [Fintype nHat] (P : Finset ℂ) :
    Set (StrictlyProperTransferFun mHat nHat) :=
  {T | ∃ G : ℂ → Matrix mHat nHat ℂ,
    ∀ z : ℂ, z ∉ P → z ∉ T.poles → T.eval z = ∑ p ∈ P, (z - p)⁻¹ • G p}
/-- Definitional expansion of `simplePoleApproxSpace`. -/
theorem simplePoleApproxSpace_def (mHat nHat : Type*) [Fintype mHat] [Fintype nHat]
    (P : Finset ℂ) :
    simplePoleApproxSpace mHat nHat P = {T | ∃ G : ℂ → Matrix mHat nHat ℂ,
      ∀ z : ℂ, z ∉ P → z ∉ T.poles → T.eval z = ∑ p ∈ P, (z - p)⁻¹ • G p} := by rfl

/-- The zero transfer function belongs to `simplePoleApproxSpace` for every pole set `P`. -/
theorem zero_mem_simplePoleApproxSpace {mHat nHat : Type*} [Fintype mHat] [Fintype nHat]
    (P : Finset ℂ) :
    (0 : StrictlyProperTransferFun mHat nHat) ∈ simplePoleApproxSpace mHat nHat P :=
  ⟨0, fun z _ _ ↦ by simp⟩

/-- `simplePoleApproxSpace mHat nHat P` is always nonempty. -/
theorem simplePoleApproxSpace_nonempty (mHat nHat : Type*) [Fintype mHat] [Fintype nHat]
    (P : Finset ℂ) : (simplePoleApproxSpace mHat nHat P).Nonempty :=
  ⟨0, zero_mem_simplePoleApproxSpace P⟩

/-- Every transfer function synthesized by `simplePoleTransferFun` belongs to
`simplePoleApproxSpace`. -/
theorem simplePoleTransferFun_mem_simplePoleApproxSpace {mHat nHat : Type*}
    [Fintype mHat] [Fintype nHat] (P : Finset ℂ)
    (hP_disk : (P : Set ℂ) ⊆ Complex.openUnitDisk) (hP_conj : ∀ p ∈ P, star p ∈ P)
    (G : ℂ → Matrix mHat nHat ℂ) (hG_conj : ∀ p ∈ P, G (star p) = (G p).map star) :
    simplePoleTransferFun P hP_disk hP_conj G hG_conj ∈ simplePoleApproxSpace mHat nHat P :=
  ⟨G, fun _ hz _ ↦ eval_simplePoleTransferFun P hP_disk hP_conj G hG_conj hz⟩

/-- Monotonicity of `simplePoleApproxSpace` under pole-set inclusion `P' ⊆ P` by zero-padding
residues outside `P'`. -/
theorem simplePoleApproxSpace_mono {mHat nHat : Type*} [Fintype mHat] [Fintype nHat]
    {P' P : Finset ℂ} (hsub : P' ⊆ P) :
    simplePoleApproxSpace mHat nHat P' ⊆ simplePoleApproxSpace mHat nHat P := by
  rintro T ⟨G', hG'⟩
  classical
  refine ⟨fun p ↦ if p ∈ P' then G' p else 0, fun z hzP hzT ↦ ?_⟩
  rw [hG' z (fun hp' ↦ hzP (hsub hp')) hzT]
  refine (Finset.sum_congr rfl fun p hp' ↦ by
      dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hp' h]).trans
    (Finset.sum_subset hsub fun p _ hp' ↦ by
      dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp', smul_zero])

end PoleSequences

end Papers.arxiv_2207_03982
