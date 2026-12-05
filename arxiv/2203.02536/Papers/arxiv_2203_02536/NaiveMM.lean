module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley Smith, Aidan Goldfarb, Chen Ding,
   "Beyond Time Complexity: Data Movement Complexity Analysis for Matrix Multiplication",
   arXiv:2203.02536, https://arxiv.org/abs/2203.02536. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02536.Framework
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Data Movement Distance for Naive Matrix Multiplication

This module formalizes Section 5.1 of Wesley Smith, Aidan Goldfarb, and Chen Ding,
*Beyond Time Complexity: Data Movement Complexity Analysis for Matrix Multiplication*
(`arXiv:2203.02536`, `main.tex` lines 587–619).

## Main definitions

* `MMAddr`: memory addresses for matrix entries `A[i, k]`, `B[k, j]`, `C[i, j]`.
* `naiveMMTraceAB`: exact memory access trace of the standard `(i, j, k)` matrix multiplication
  loop over `A` and `B` (`main.tex:611-618`).
* `dmdNaiveMMPaper`: exact symbolic DMD expression from `main.tex:613`.
* `tiledMMTrace`: exact memory access trace of the 5-nested tiled matrix multiplication loop
  with `D × D` tiles (`main.tex:623-628`).

## Main results

* `naiveMM_traceDmd_eq`: exact identity
  `traceDmd (naiveMMTraceAB n) = ((n - 1 : ℝ) / n) * dmdNaiveMMPaper n` for all `n ≥ 1`.
* `dmdNaiveMMPaper_isEquivalent` and `naiveMM_traceDmd_isEquivalent`: `DMD_MM ~ n^4`
  (`main.tex:617`).
* `tiledMM_dmd_bounds`: Theorem 3 (`main.tex:631-636`), proving
  `N^4 / D + N^3 * D < traceDmd (tiledMMTrace N D) < 2√3 * N^4 / D + √2 * N^3 * D`
  for all `N ≥ 4` and `D ∣ N` with `1 ≤ D ≤ N`.
* `tiledMM_sqrt_tile_bounds`: optimal-tile (`D = √N`) `Θ(N^{3.5})` specialization.
-/

public section

namespace Papers.arxiv_2203_02536

open Asymptotics

/-- Memory address of an entry in one of the three `N × N` matrices `A`, `B`, `C`. -/
inductive MMAddr where
  /-- Entry `A[i, k]` of the left input matrix. -/
  | A (i k : ℕ)
  /-- Entry `B[k, j]` of the right input matrix. -/
  | B (k j : ℕ)
  /-- Entry `C[i, j]` of the output matrix. -/
  | C (i j : ℕ)
  deriving DecidableEq

/-- Image characterization of a slice of `(List.range L).map f`. -/
theorem slice_toFinset_map_range {α : Type} [DecidableEq α]
    (L : ℕ) (f : ℕ → α) {s t : ℕ} (hst : s ≤ t) (ht : t < L) :
    ((((List.range L).map f).drop s).take (t - s + 1)).toFinset = (Finset.Icc s t).image f := by
  ext x
  simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_Icc]
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj_lt : j < t - s + 1 := by
      rw [List.length_take, List.length_drop, List.length_map, List.length_range] at hj
      omega
    refine ⟨s + j, ⟨by omega, by omega⟩, ?_⟩
    simp [List.getElem_take, List.getElem_drop]
  · rintro ⟨r, ⟨hsr, hrt⟩, rfl⟩
    refine ⟨r - s, ?_, ?_⟩
    · rw [List.length_take, List.length_drop, List.length_map, List.length_range]; omega
    · simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
      congr 1; omega

section NaiveMM

/-- Indexing function of the standard `(i, j, k)` naive matrix multiplication trace accessing
`A[i, k]` and `B[k, j]` (`main.tex:611-618`). -/
def naiveMMIdxAB (n t : ℕ) : MMAddr :=
  let step := t / 2
  let i := step / (n * n)
  let j := (step / n) % n
  let k := step % n
  if t % 2 = 0 then MMAddr.A i k else MMAddr.B k j

/-- Exact `(A, B)` memory access trace of naive `n × n` matrix multiplication. -/
def naiveMMTraceAB (n : ℕ) : List MMAddr :=
  (List.range (2 * n ^ 3)).map (naiveMMIdxAB n)

/-- The symbolic DMD formula for naive `n × n` matrix multiplication from `main.tex:613`. -/
noncomputable def dmdNaiveMMPaper (n : ℕ) : ℝ :=
  (n : ℝ) ^ 3 * Real.sqrt (2 * (n : ℝ)) +
    ((n : ℝ) ^ 3 - 2 * (n : ℝ) ^ 2 + (n : ℝ)) * Real.sqrt ((n : ℝ) ^ 2 + 2 * (n : ℝ)) +
    (∑ i ∈ Finset.Ico 1 n,
      2 * (n : ℝ) * Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + (i : ℝ))) +
    (n : ℝ) * Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ))

private def naivePos (n i j k r : ℕ) : ℕ :=
  2 * (i * (n * n) + j * n + k) + r

private theorem naivePos_lt {n i j k r : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) (hr : r < 2) :
    naivePos n i j k r < 2 * n ^ 3 := by
  unfold naivePos
  have h1 : i * (n * n) + j * n + k < n * (n * n) := by
    have hj' : j + 1 ≤ n := hj
    have hjk : j * n + k < n * n := by nlinarith
    have hi' : i + 1 ≤ n := hi
    nlinarith
  have hpow : n ^ 3 = n * (n * n) := by ring
  omega

private theorem naiveMMIdxAB_pos {n i j k : ℕ} (hj : j < n) (hk : k < n) :
    naiveMMIdxAB n (naivePos n i j k 0) = MMAddr.A i k ∧
    naiveMMIdxAB n (naivePos n i j k 1) = MMAddr.B k j := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by omega)
  have hn2 : 0 < n * n := Nat.mul_pos hn hn
  have hj' : j + 1 ≤ n := hj
  have hjk : j * n + k < n * n := by nlinarith
  have hstep : (i * (n * n) + j * n + k) / (n * n) = i := by
    have heq : i * (n * n) + j * n + k = (j * n + k) + (n * n) * i := by ring
    rw [heq, Nat.add_mul_div_left _ _ hn2, Nat.div_eq_of_lt hjk, Nat.zero_add]
  have hdivn : (i * (n * n) + j * n + k) / n = i * n + j := by
    have heq : i * (n * n) + j * n + k = k + n * (i * n + j) := by ring
    rw [heq, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hk, Nat.zero_add]
  have hmodj : ((i * (n * n) + j * n + k) / n) % n = j := by
    rw [hdivn, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hmodk : (i * (n * n) + j * n + k) % n = k := by
    have heq : i * (n * n) + j * n + k = k + (i * n + j) * n := by ring
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  constructor
  · unfold naiveMMIdxAB naivePos
    have hd : (2 * (i * (n * n) + j * n + k) + 0) / 2 = i * (n * n) + j * n + k := by omega
    have hm : (2 * (i * (n * n) + j * n + k) + 0) % 2 = 0 := by omega
    simp only [hd, hm, ↓reduceIte, hstep, hmodk]
  · unfold naiveMMIdxAB naivePos
    have hd : (2 * (i * (n * n) + j * n + k) + 1) / 2 = i * (n * n) + j * n + k := by omega
    have hm : (2 * (i * (n * n) + j * n + k) + 1) % 2 = 1 := by omega
    simp only [hd, hm, one_ne_zero, ↓reduceIte, hmodj, hmodk]

private theorem naiveDecomp {n t : ℕ} (ht : t < 2 * n ^ 3) :
    ∃ i j k r, i < n ∧ j < n ∧ k < n ∧ r < 2 ∧ t = naivePos n i j k r := by
  have hn : 0 < n := by
    by_contra h0
    have : n = 0 := by omega
    subst this; simp at ht
  have hstep_lt : t / 2 < n * (n * n) := by
    have hpow : n ^ 3 = n * (n * n) := by ring
    omega
  refine ⟨(t / 2) / (n * n), ((t / 2) / n) % n, (t / 2) % n, t % 2,
    Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]),
    Nat.mod_lt _ hn, Nat.mod_lt _ hn, Nat.mod_lt _ (by omega), ?_⟩
  unfold naivePos
  have h1 : (t / 2) / (n * n) * (n * n) + (t / 2) % (n * n) = t / 2 := by
    have := Nat.div_add_mod (t / 2) (n * n); linarith
  have h2 : ((t / 2) / n % n) * n + (t / 2) % n = (t / 2) % (n * n) := by
    have hdiv : (t / 2) / n % n = ((t / 2) % (n * n)) / n := by
      rw [Nat.mod_mul_right_div_self]
    rw [hdiv]
    have hmod : (t / 2) % n = ((t / 2) % (n * n)) % n := by
      rw [Nat.mod_mul_right_mod]
    rw [hmod]
    have := Nat.div_add_mod ((t / 2) % (n * n)) n; linarith
  omega

private theorem naivePos_strictMono {n i₁ j₁ k₁ r₁ i₂ j₂ k₂ r₂ : ℕ}
    (hj₁ : j₁ < n) (hk₁ : k₁ < n) (hr₁ : r₁ < 2)
    (hj₂ : j₂ < n) (hk₂ : k₂ < n) (hr₂ : r₂ < 2) :
    naivePos n i₁ j₁ k₁ r₁ < naivePos n i₂ j₂ k₂ r₂ ↔
      i₁ < i₂ ∨ (i₁ = i₂ ∧ (j₁ < j₂ ∨ (j₁ = j₂ ∧ (k₁ < k₂ ∨ (k₁ = k₂ ∧ r₁ < r₂))))) := by
  unfold naivePos
  have hj₁' : j₁ + 1 ≤ n := hj₁
  have hj₂' : j₂ + 1 ≤ n := hj₂
  have h1 : j₁ * n + k₁ < n * n := by nlinarith
  have h2 : j₂ * n + k₂ < n * n := by nlinarith
  constructor
  · intro hlt
    by_cases hi : i₁ < i₂
    · exact Or.inl hi
    · have hieq : i₁ = i₂ := by
        by_contra hne
        have : i₂ + 1 ≤ i₁ := by omega
        nlinarith
      subst hieq
      right; refine ⟨rfl, ?_⟩
      by_cases hj : j₁ < j₂
      · exact Or.inl hj
      · have hjeq : j₁ = j₂ := by
          by_contra hne
          have : j₂ + 1 ≤ j₁ := by omega
          nlinarith
        subst hjeq
        right; refine ⟨rfl, ?_⟩
        by_cases hk : k₁ < k₂
        · exact Or.inl hk
        · have hkeq : k₁ = k₂ := by omega
          subst hkeq
          exact Or.inr ⟨rfl, by omega⟩
  · rintro (hi | ⟨rfl, hj | ⟨rfl, hk | ⟨rfl, hr⟩⟩⟩)
    · have : i₁ + 1 ≤ i₂ := hi; nlinarith
    · have : j₁ + 1 ≤ j₂ := hj; nlinarith
    · omega
    · omega

private theorem prevAccess_naiveA_zero {n i k : ℕ} (hk : k < n) :
    prevAccess (naiveMMTraceAB n) (naivePos n i 0 k 0) = none := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by omega)
  rw [prevAccess_eq_none_iff]
  intro ht s hs
  have hs_lt : s < 2 * n ^ 3 := by
    have hlen : (naiveMMTraceAB n).length = 2 * n ^ 3 := by simp [naiveMMTraceAB]
    omega
  obtain ⟨is, js, ks, rs, his, hjs, hks, hrs, hseq⟩ := naiveDecomp hs_lt
  have hord := (naivePos_strictMono hjs hks hrs hn hk (by omega)).mp (hseq ▸ hs)
  simp only [naiveMMTraceAB, List.getElem_map, List.getElem_range]
  rw [hseq, (naiveMMIdxAB_pos hn hk).1]
  have hr_cases : rs = 0 ∨ rs = 1 := by omega
  rcases hr_cases with rfl | rfl
  · rw [(naiveMMIdxAB_pos hjs hks).1]
    intro heq
    injection heq with his' hks'
    rcases hord with hlt | ⟨_, hlt | ⟨_, hlt | ⟨_, hlt⟩⟩⟩ <;> omega
  · rw [(naiveMMIdxAB_pos hjs hks).2]
    exact MMAddr.noConfusion

private theorem prevAccess_naiveA_succ {n i j k : ℕ}
    (hi : i < n) (hj : j + 1 < n) (hk : k < n) :
    prevAccess (naiveMMTraceAB n) (naivePos n i (j + 1) k 0) = some (naivePos n i j k 0) := by
  have ht_lt : naivePos n i (j + 1) k 0 < (naiveMMTraceAB n).length := by
    simp only [naiveMMTraceAB, List.length_map, List.length_range]
    exact naivePos_lt hi hj hk (by omega)
  have hs_lt : naivePos n i j k 0 < naivePos n i (j + 1) k 0 :=
    (naivePos_strictMono (by omega) hk (by omega) hj hk (by omega)).mpr
      (Or.inr ⟨rfl, Or.inl (Nat.lt_succ_self j)⟩)
  rw [prevAccess_eq_some_iff]
  refine ⟨ht_lt, hs_lt, ?_, ?_⟩
  · simp only [naiveMMTraceAB, List.getElem_map, List.getElem_range]
    rw [(naiveMMIdxAB_pos (by omega) hk).1, (naiveMMIdxAB_pos hj hk).1]
  · intro r hsr hrt
    have hr_lt : r < 2 * n ^ 3 := by
      have hlen : (naiveMMTraceAB n).length = 2 * n ^ 3 := by simp [naiveMMTraceAB]
      omega
    obtain ⟨ir, jr, kr, rr, hir, hjr, hkr, hrr, hreq⟩ := naiveDecomp hr_lt
    have h1 := (naivePos_strictMono (by omega) hk (by omega) hjr hkr hrr).mp (hreq ▸ hsr)
    have h2 := (naivePos_strictMono hjr hkr hrr hj hk (by omega)).mp (hreq ▸ hrt)
    simp only [naiveMMTraceAB, List.getElem_map, List.getElem_range]
    rw [hreq, (naiveMMIdxAB_pos hj hk).1]
    have hrr' : rr = 0 ∨ rr = 1 := by omega
    rcases hrr' with rfl | rfl
    · rw [(naiveMMIdxAB_pos hjr hkr).1]
      intro heq; injection heq with hir' hkr'
      subst hir'; subst hkr'
      rcases h1 with h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩ <;>
        rcases h2 with g | ⟨_, g | ⟨_, g | ⟨_, g⟩⟩⟩ <;> omega
    · rw [(naiveMMIdxAB_pos hjr hkr).2]
      exact MMAddr.noConfusion

private theorem prevAccess_naiveB_zero {n j k : ℕ} (hj : j < n) (hk : k < n) :
    prevAccess (naiveMMTraceAB n) (naivePos n 0 j k 1) = none := by
  rw [prevAccess_eq_none_iff]
  intro ht s hs
  have hs_lt : s < 2 * n ^ 3 := by
    have hlen : (naiveMMTraceAB n).length = 2 * n ^ 3 := by simp [naiveMMTraceAB]
    omega
  obtain ⟨is, js, ks, rs, his, hjs, hks, hrs, hseq⟩ := naiveDecomp hs_lt
  have hord := (naivePos_strictMono hjs hks hrs hj hk (by omega)).mp (hseq ▸ hs)
  simp only [naiveMMTraceAB, List.getElem_map, List.getElem_range]
  rw [hseq, (naiveMMIdxAB_pos hj hk).2]
  have hr_cases : rs = 0 ∨ rs = 1 := by omega
  rcases hr_cases with rfl | rfl
  · rw [(naiveMMIdxAB_pos hjs hks).1]
    exact MMAddr.noConfusion
  · rw [(naiveMMIdxAB_pos hjs hks).2]
    intro heq; injection heq with hks' hjs'
    rcases hord with h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩ <;> omega

private theorem prevAccess_naiveB_succ {n i j k : ℕ}
    (hi : i + 1 < n) (hj : j < n) (hk : k < n) :
    prevAccess (naiveMMTraceAB n) (naivePos n (i + 1) j k 1) = some (naivePos n i j k 1) := by
  have ht_lt : naivePos n (i + 1) j k 1 < (naiveMMTraceAB n).length := by
    simp only [naiveMMTraceAB, List.length_map, List.length_range]
    exact naivePos_lt hi hj hk (by omega)
  have hs_lt : naivePos n i j k 1 < naivePos n (i + 1) j k 1 :=
    (naivePos_strictMono hj hk (by omega) hj hk (by omega)).mpr (Or.inl (Nat.lt_succ_self i))
  rw [prevAccess_eq_some_iff]
  refine ⟨ht_lt, hs_lt, ?_, ?_⟩
  · simp only [naiveMMTraceAB, List.getElem_map, List.getElem_range]
    rw [(naiveMMIdxAB_pos hj hk).2, (naiveMMIdxAB_pos hj hk).2]
  · intro r hsr hrt
    have hr_lt : r < 2 * n ^ 3 := by
      have hlen : (naiveMMTraceAB n).length = 2 * n ^ 3 := by simp [naiveMMTraceAB]
      omega
    obtain ⟨ir, jr, kr, rr, hir, hjr, hkr, hrr, hreq⟩ := naiveDecomp hr_lt
    have h1 := (naivePos_strictMono hj hk (by omega) hjr hkr hrr).mp (hreq ▸ hsr)
    have h2 := (naivePos_strictMono hjr hkr hrr hj hk (by omega)).mp (hreq ▸ hrt)
    simp only [naiveMMTraceAB, List.getElem_map, List.getElem_range]
    rw [hreq, (naiveMMIdxAB_pos hj hk).2]
    have hrr' : rr = 0 ∨ rr = 1 := by omega
    rcases hrr' with rfl | rfl
    · rw [(naiveMMIdxAB_pos hjr hkr).1]
      exact MMAddr.noConfusion
    · rw [(naiveMMIdxAB_pos hjr hkr).2]
      intro heq; injection heq with hkr' hjr'
      subst hkr'; subst hjr'
      rcases h1 with h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩ <;>
        rcases h2 with g | ⟨_, g | ⟨_, g | ⟨_, g⟩⟩⟩ <;> omega

private theorem naiveMM_reuseDist_A {n i j k : ℕ} (hi : i < n) (hj : j + 1 < n) (hk : k < n) :
    ((naiveMMTraceAB n).drop (naivePos n i j k 0) |>.take
      (naivePos n i (j + 1) k 0 - naivePos n i j k 0 + 1)).toFinset.card = 2 * n := by
  have hs_le : naivePos n i j k 0 ≤ naivePos n i (j + 1) k 0 := by
    unfold naivePos; nlinarith
  have ht_lt : naivePos n i (j + 1) k 0 < 2 * n ^ 3 := naivePos_lt hi hj hk (by omega)
  rw [naiveMMTraceAB, slice_toFinset_map_range (2 * n ^ 3) (naiveMMIdxAB n) hs_le ht_lt]
  let SA : Finset MMAddr := (Finset.range n).image (fun k' ↦ MMAddr.A i k')
  let SB1 : Finset MMAddr := (Finset.Ico k n).image (fun k' ↦ MMAddr.B k' j)
  let SB2 : Finset MMAddr := (Finset.range k).image (fun k' ↦ MMAddr.B k' (j + 1))
  have hset : (Finset.Icc (naivePos n i j k 0) (naivePos n i (j + 1) k 0)).image (naiveMMIdxAB n) =
      SA ∪ (SB1 ∪ SB2) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_union, SA, SB1, SB2,
      Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨r, ⟨hlo, hhi⟩, rfl⟩
      have hr_lt : r < 2 * n ^ 3 := Nat.lt_of_le_of_lt hhi ht_lt
      obtain ⟨ir, jr, kr, rr, hir, hjr, hkr, hrr, hreq⟩ := naiveDecomp hr_lt
      have hlo' : naivePos n i j k 0 ≤ naivePos n ir jr kr rr := hreq ▸ hlo
      have hhi' : naivePos n ir jr kr rr ≤ naivePos n i (j + 1) k 0 := hreq ▸ hhi
      have hir_eq : ir = i := by
        have hjr' : jr + 1 ≤ n := hjr
        have hj' : j + 1 + 1 ≤ n := hj
        have h1 : jr * n + kr < n * n := by nlinarith
        have h2 : j * n + k < n * n := by nlinarith
        have h3 : (j + 1) * n + k < n * n := by nlinarith
        unfold naivePos at hlo' hhi'
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ir + 1 ≤ i := hlt; nlinarith
        · have : i + 1 ≤ ir := hgt; nlinarith
      subst hir_eq
      have hjr_cases : jr = j ∨ jr = j + 1 := by
        unfold naivePos at hlo' hhi'
        by_contra hne
        push Not at hne
        have : jr < j ∨ j + 1 < jr := by omega
        rcases this with hlt | hgt
        · have : jr + 1 ≤ j := hlt; nlinarith
        · have : j + 2 ≤ jr := hgt; nlinarith
      rw [hreq]
      have hrr' : rr = 0 ∨ rr = 1 := by omega
      rcases hrr' with rfl | rfl
      · rw [(naiveMMIdxAB_pos hjr hkr).1]
        exact Or.inl ⟨kr, hkr, rfl⟩
      · rw [(naiveMMIdxAB_pos hjr hkr).2]
        rcases hjr_cases with rfl | rfl
        · unfold naivePos at hlo'; exact Or.inr (Or.inl ⟨kr, ⟨by omega, hkr⟩, rfl⟩)
        · unfold naivePos at hhi'; exact Or.inr (Or.inr ⟨kr, by omega, rfl⟩)
    · rintro (⟨k', hk', rfl⟩ | ⟨k', ⟨hkk', hk'⟩, rfl⟩ | ⟨k', hk', rfl⟩)
      · by_cases hle : k ≤ k'
        · refine ⟨naivePos n i j k' 0, ⟨?_, ?_⟩, (naiveMMIdxAB_pos (by omega) hk').1⟩
          · unfold naivePos; omega
          · unfold naivePos; nlinarith
        · refine ⟨naivePos n i (j + 1) k' 0, ⟨?_, ?_⟩, (naiveMMIdxAB_pos hj hk').1⟩
          · unfold naivePos; nlinarith
          · unfold naivePos; omega
      · refine ⟨naivePos n i j k' 1, ⟨?_, ?_⟩, (naiveMMIdxAB_pos (by omega) hk').2⟩
        · unfold naivePos; omega
        · unfold naivePos; nlinarith
      · refine ⟨naivePos n i (j + 1) k' 1, ⟨?_, ?_⟩, (naiveMMIdxAB_pos hj (by omega)).2⟩
        · unfold naivePos; nlinarith
        · unfold naivePos; omega
  rw [hset]
  have hdisj1 : Disjoint SA (SB1 ∪ SB2) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [SA, SB1, SB2, Finset.mem_union, Finset.mem_image] at hx hy
    rcases hx with ⟨_, _, rfl⟩
    rcases hy with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact MMAddr.noConfusion h
  have hdisj2 : Disjoint SB1 SB2 := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [SB1, SB2, Finset.mem_image] at hx hy
    rcases hx with ⟨_, _, rfl⟩
    rcases hy with ⟨_, _, h⟩
    injection h with _ hjeq
    omega
  rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2]
  have hcA : SA.card = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h), Finset.card_range]
  have hcB1 : SB1.card = n - k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h), Nat.card_Ico]
  have hcB2 : SB2.card = k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h), Finset.card_range]
  omega

/-- Exact reuse distance of every non-cold `B[k, j]` access in `naiveMMTraceAB n`
(`main.tex:596, 613`). -/
def naiveMMRdB (n j k : ℕ) : ℕ :=
  if j = 0 then
    if n = 1 then 2 else n * n + n + k + 1
  else if j + 1 = n then
    n * n + 2 * n - 1 - k
  else
    n * n + 2 * n

private theorem naiveMM_reuseDist_B {n i j k : ℕ} (hi : i + 1 < n) (hj : j < n) (hk : k < n) :
    ((naiveMMTraceAB n).drop (naivePos n i j k 1) |>.take
      (naivePos n (i + 1) j k 1 - naivePos n i j k 1 + 1)).toFinset.card = naiveMMRdB n j k := by
  have hs_le : naivePos n i j k 1 ≤ naivePos n (i + 1) j k 1 := by
    unfold naivePos; nlinarith
  have ht_lt : naivePos n (i + 1) j k 1 < 2 * n ^ 3 := naivePos_lt hi hj hk (by omega)
  rw [naiveMMTraceAB, slice_toFinset_map_range (2 * n ^ 3) (naiveMMIdxAB n) hs_le ht_lt]
  let SB : Finset MMAddr :=
    (Finset.range n ×ˢ Finset.range n).image (fun p ↦ MMAddr.B p.1 p.2)
  let SA1 : Finset MMAddr :=
    (if j + 1 = n then Finset.Ico (k + 1) n else Finset.range n).image (fun k' ↦ MMAddr.A i k')
  let SA2 : Finset MMAddr :=
    (if j = 0 then Finset.range (k + 1) else Finset.range n).image (fun k' ↦ MMAddr.A (i + 1) k')
  have hset :
      (Finset.Icc (naivePos n i j k 1) (naivePos n (i + 1) j k 1)).image (naiveMMIdxAB n) =
        SB ∪ (SA1 ∪ SA2) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_union, SB, SA1, SA2]
    constructor
    · rintro ⟨r, ⟨hlo, hhi⟩, rfl⟩
      have hr_lt : r < 2 * n ^ 3 := Nat.lt_of_le_of_lt hhi ht_lt
      obtain ⟨ir, jr, kr, rr, hir, hjr, hkr, hrr, hreq⟩ := naiveDecomp hr_lt
      have hlo' : naivePos n i j k 1 ≤ naivePos n ir jr kr rr := hreq ▸ hlo
      have hhi' : naivePos n ir jr kr rr ≤ naivePos n (i + 1) j k 1 := hreq ▸ hhi
      have hir_cases : ir = i ∨ ir = i + 1 := by
        have hjr' : jr + 1 ≤ n := hjr
        have hj' : j + 1 ≤ n := hj
        have h1 : jr * n + kr < n * n := by nlinarith
        have h2 : j * n + k < n * n := by nlinarith
        unfold naivePos at hlo' hhi'
        by_contra hne
        push Not at hne
        have : ir < i ∨ i + 1 < ir := by omega
        rcases this with hlt | hgt
        · have : ir + 1 ≤ i := hlt; nlinarith
        · have : i + 2 ≤ ir := hgt; nlinarith
      rw [hreq]
      have hrr' : rr = 0 ∨ rr = 1 := by omega
      rcases hrr' with rfl | rfl
      · rw [(naiveMMIdxAB_pos hjr hkr).1]
        rcases hir_cases with rfl | rfl
        · right; left
          refine ⟨kr, ?_, rfl⟩
          split_ifs with hjn
          · simp only [Finset.mem_Ico]
            have hjeq : jr = j := by
              unfold naivePos at hlo'
              by_contra hne
              have : jr + 1 ≤ j := by omega
              nlinarith
            subst hjeq
            unfold naivePos at hlo'
            exact ⟨by omega, hkr⟩
          · exact Finset.mem_range.mpr hkr
        · right; right
          refine ⟨kr, ?_, rfl⟩
          split_ifs with hj0
          · subst hj0
            simp only [Finset.mem_range]
            have hjeq : jr = 0 := by
              unfold naivePos at hhi'
              by_contra hne
              have : 1 ≤ jr := by omega
              nlinarith
            subst hjeq
            unfold naivePos at hhi'
            omega
          · exact Finset.mem_range.mpr hkr
      · rw [(naiveMMIdxAB_pos hjr hkr).2]
        left
        exact ⟨(kr, jr),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hkr, Finset.mem_range.mpr hjr⟩, rfl⟩
    · rintro (⟨⟨k', j'⟩, hp, rfl⟩ | ⟨k', hk', rfl⟩ | ⟨k', hk', rfl⟩)
      · rcases Finset.mem_product.mp hp with ⟨hk', hj'⟩
        rw [Finset.mem_range] at hk' hj'
        by_cases hge : j * n + k ≤ j' * n + k'
        · refine ⟨naivePos n i j' k' 1, ⟨?_, ?_⟩, (naiveMMIdxAB_pos hj' hk').2⟩
          · unfold naivePos; omega
          · unfold naivePos
            have hj'' : j' + 1 ≤ n := hj'
            have : j' * n + k' < n * n := by nlinarith
            nlinarith
        · refine ⟨naivePos n (i + 1) j' k' 1, ⟨?_, ?_⟩, (naiveMMIdxAB_pos hj' hk').2⟩
          · unfold naivePos
            have hj'' : j + 1 ≤ n := hj
            have : j * n + k < n * n := by nlinarith
            nlinarith
          · unfold naivePos; omega
      · split_ifs at hk' with hjn
        · rw [Finset.mem_Ico] at hk'
          refine ⟨naivePos n i j k' 0, ⟨?_, ?_⟩, (naiveMMIdxAB_pos hj hk'.2).1⟩
          · unfold naivePos; omega
          · unfold naivePos
            have hj'' : j + 1 ≤ n := hj
            have : j * n + k' < n * n := by nlinarith
            nlinarith
        · rw [Finset.mem_range] at hk'
          have hj1 : j + 1 < n := by omega
          refine ⟨naivePos n i (j + 1) k' 0, ⟨?_, ?_⟩, (naiveMMIdxAB_pos hj1 hk').1⟩
          · unfold naivePos; nlinarith
          · unfold naivePos
            have hj'' : j + 1 + 1 ≤ n := hj1
            have : (j + 1) * n + k' < n * n := by nlinarith
            nlinarith
      · split_ifs at hk' with hj0
        · subst hj0
          rw [Finset.mem_range] at hk'
          refine ⟨naivePos n (i + 1) 0 k' 0, ⟨?_, ?_⟩, (naiveMMIdxAB_pos hj (by omega)).1⟩
          · unfold naivePos; nlinarith
          · unfold naivePos; omega
        · rw [Finset.mem_range] at hk'
          refine ⟨naivePos n (i + 1) 0 k' 0, ⟨?_, ?_⟩, (naiveMMIdxAB_pos (by omega) hk').1⟩
          · unfold naivePos
            have hj'' : j + 1 ≤ n := hj
            have : j * n + k < n * n := by nlinarith
            nlinarith
          · unfold naivePos
            have hj1 : 1 ≤ j := by omega
            nlinarith
  rw [hset]
  have hdisj1 : Disjoint SB (SA1 ∪ SA2) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [SB, SA1, SA2, Finset.mem_union, Finset.mem_image] at hx hy
    rcases hx with ⟨_, _, rfl⟩
    rcases hy with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact MMAddr.noConfusion h
  have hdisj2 : Disjoint SA1 SA2 := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [SA1, SA2, Finset.mem_image] at hx hy
    rcases hx with ⟨_, _, rfl⟩
    rcases hy with ⟨_, _, h⟩
    injection h with hieq _
    omega
  rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2]
  have hcB : SB.card = n * n := by
    rw [Finset.card_image_of_injective _ (fun p q h ↦ by
      injection h with h1 h2; exact Prod.ext h1 h2),
      Finset.card_product, Finset.card_range]
  have hcA1 : SA1.card = if j + 1 = n then n - (k + 1) else n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h)]
    split_ifs <;> simp
  have hcA2 : SA2.card = if j = 0 then k + 1 else n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h)]
    split_ifs <;> simp
  rw [hcB, hcA1, hcA2]
  unfold naiveMMRdB
  have hne1 : n ≠ 1 := by omega
  by_cases hj0 : j = 0
  · subst hj0
    have hjn : ¬ (0 + 1 = n) := by omega
    simp [hne1, hjn]; omega
  · by_cases hjn : j + 1 = n
    · simp [hj0, hjn]; omega
    · simp [hj0, hjn]; omega

/-- **Section 5.1 exact identity (`main.tex:613`)**:
for every `n ≥ 1`, the exact finite-reuse DMD of `naiveMMTraceAB n` equals
`((n - 1) / n) * dmdNaiveMMPaper n`. -/
theorem naiveMM_traceDmd_eq {n : ℕ} (hn : 1 ≤ n) :
    traceDmd (naiveMMTraceAB n) = ((n - 1 : ℝ) / (n : ℝ)) * dmdNaiveMMPaper n := by
  by_cases hn1 : n = 1
  · subst hn1
    have htr : traceDmd (naiveMMTraceAB 1) = 0 := by
      rw [traceDmd_eq_sum_range]
      have hlen : (naiveMMTraceAB 1).length = 2 := by simp [naiveMMTraceAB]
      rw [hlen]
      have h0 : prevAccess (naiveMMTraceAB 1) 0 = none :=
        prevAccess_naiveA_zero (n := 1) (i := 0) (k := 0) (by omega)
      have h1 : prevAccess (naiveMMTraceAB 1) 1 = none :=
        prevAccess_naiveB_zero (n := 1) (j := 0) (k := 0) (by omega) (by omega)
      simp [Finset.sum_range_succ, h0, h1]
    simp [htr]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm1 : 1 ≤ m := by omega
  have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [traceDmd_eq_sum_range]
  have hlen : (naiveMMTraceAB (m + 1)).length = 2 * (m + 1) ^ 3 := by simp [naiveMMTraceAB]
  rw [hlen]
  let f : ℕ → ℝ := fun t ↦
    match prevAccess (naiveMMTraceAB (m + 1)) t with
    | none => 0
    | some s =>
      Real.sqrt (((naiveMMTraceAB (m + 1)).drop s |>.take (t - s + 1)).toFinset.card : ℝ)
  have hbij :
      ∑ t ∈ Finset.range (2 * (m + 1) ^ 3), f t =
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
          (f (naivePos (m + 1) i j k 0) + f (naivePos (m + 1) i j k 1)) := by
    let dom := (((Finset.range (m + 1) ×ˢ Finset.range (m + 1)) ×ˢ Finset.range (m + 1)) ×ˢ
      Finset.range 2)
    have hprod :
        ∑ p ∈ dom, f (naivePos (m + 1) p.1.1.1 p.1.1.2 p.1.2 p.2) =
        ∑ t ∈ Finset.range (2 * (m + 1) ^ 3), f t := by
      refine Finset.sum_nbij (fun p ↦ naivePos (m + 1) p.1.1.1 p.1.1.2 p.1.2 p.2) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [dom, Finset.mem_product, Finset.mem_range] at hp ⊢
        exact naivePos_lt hp.1.1.1 hp.1.1.2 hp.1.2 hp.2
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases p₁ with ⟨⟨⟨i₁, j₁⟩, k₁⟩, r₁⟩
        rcases p₂ with ⟨⟨⟨i₂, j₂⟩, k₂⟩, r₂⟩
        simp only [dom, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
        dsimp only at heq
        have hlt1 := (naivePos_strictMono (i₁ := i₁) (i₂ := i₂)
          hp₁.1.1.2 hp₁.1.2 hp₁.2 hp₂.1.1.2 hp₂.1.2 hp₂.2).not.mp (by omega)
        have hlt2 := (naivePos_strictMono (i₁ := i₂) (i₂ := i₁)
          hp₂.1.1.2 hp₂.1.2 hp₂.2 hp₁.1.1.2 hp₁.1.2 hp₁.2).not.mp (by omega)
        push Not at hlt1 hlt2
        have hi : i₁ = i₂ := by omega
        subst hi
        have hj : j₁ = j₂ := by have := (hlt1.2 rfl).1; have := (hlt2.2 rfl).1; omega
        subst hj
        have hk : k₁ = k₂ := by
          have := ((hlt1.2 rfl).2 rfl).1; have := ((hlt2.2 rfl).2 rfl).1; omega
        subst hk
        have hr : r₁ = r₂ := by
          have := ((hlt1.2 rfl).2 rfl).2 rfl; have := ((hlt2.2 rfl).2 rfl).2 rfl; omega
        subst hr; rfl
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_range] at ht
        obtain ⟨i, j, k, r, hi, hj, hk, hr, hteq⟩ := naiveDecomp ht
        refine ⟨(((i, j), k), r), ?_, hteq.symm⟩
        simp only [dom, Finset.mem_coe, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨hi, hj⟩, hk⟩, hr⟩
      · intro _ _; rfl
    rw [← hprod]
    simp only [dom, Finset.sum_product]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    simp [Finset.sum_range_succ]
  change ∑ t ∈ Finset.range (2 * (m + 1) ^ 3), f t = _
  rw [hbij]
  simp only [Finset.sum_add_distrib]
  -- Evaluate A sum = (m + 1) * m * (m + 1) * √(2 * (m + 1))
  have hsumA :
      (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
        f (naivePos (m + 1) i j k 0)) =
      ((m + 1 : ℕ) : ℝ) * (m : ℝ) * ((m + 1 : ℕ) : ℝ) * Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) := by
    have hinner : ∀ i ∈ Finset.range (m + 1),
        (∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1), f (naivePos (m + 1) i j k 0)) =
        (m : ℝ) * ((m + 1 : ℕ) : ℝ) * Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.sum_range_succ']
      have h0 : ∑ k ∈ Finset.range (m + 1), f (naivePos (m + 1) i 0 k 0) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        simp [f, prevAccess_naiveA_zero (Finset.mem_range.mp hk)]
      rw [h0, add_zero]
      have hsucc : ∀ j ∈ Finset.range m,
          (∑ k ∈ Finset.range (m + 1), f (naivePos (m + 1) i (j + 1) k 0)) =
          ((m + 1 : ℕ) : ℝ) * Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) := by
        intro j hj
        have hj' : j + 1 < m + 1 := by rw [Finset.mem_range] at hj; omega
        have hterm : ∀ k ∈ Finset.range (m + 1),
            f (naivePos (m + 1) i (j + 1) k 0) = Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) := by
          intro k hk
          have hk' := Finset.mem_range.mp hk
          simp only [f, prevAccess_naiveA_succ hi hj' hk', naiveMM_reuseDist_A hi hj' hk']
          push_cast; rfl
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hsucc, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  -- Evaluate B sum
  have hsumB :
      (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
        f (naivePos (m + 1) i j k 1)) =
      (m : ℝ) * (
        (((m + 1 : ℕ) : ℝ) ^ 2 - 2 * ((m + 1 : ℕ) : ℝ) + 1) *
          Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 + 2 * ((m + 1 : ℕ) : ℝ)) +
        (∑ r ∈ Finset.Ico 1 (m + 1),
          2 * Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) + (r : ℝ))) +
        Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ))) := by
    rw [Finset.sum_range_succ']
    have h0 : ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
        f (naivePos (m + 1) 0 j k 1) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      apply Finset.sum_eq_zero; intro k hk
      simp [f, prevAccess_naiveB_zero (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)]
    rw [h0, add_zero]
    have hrow : ∀ i ∈ Finset.range m,
        (∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
          f (naivePos (m + 1) (i + 1) j k 1)) =
        ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
          Real.sqrt (naiveMMRdB (m + 1) j k : ℝ) := by
      intro i hi
      have hi' : i + 1 < m + 1 := by rw [Finset.mem_range] at hi; omega
      apply Finset.sum_congr rfl; intro j hj
      apply Finset.sum_congr rfl; intro k hk
      have hj' := Finset.mem_range.mp hj
      have hk' := Finset.mem_range.mp hk
      simp only [f, prevAccess_naiveB_succ hi' hj' hk', naiveMM_reuseDist_B hi' hj' hk']
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    congr 1
    have hj_split : Finset.range (m + 1) = insert 0 (insert m (Finset.Ico 1 m)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [Finset.sum_congr hj_split (fun _ _ ↦ rfl),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Ico]; omega),
      Finset.sum_insert (by simp)]
    have hj0_sum :
        (∑ k ∈ Finset.range (m + 1), Real.sqrt (naiveMMRdB (m + 1) 0 k : ℝ)) =
        (∑ r ∈ Finset.Ico 1 (m + 1),
          Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) + (r : ℝ))) +
          Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 + 2 * ((m + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_nbij (fun k ↦ k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
        · intro _ _ _ _ h; dsimp only at h; omega
        · intro r hr; simp only [Finset.mem_coe, Finset.mem_Ico] at hr ⊢
          exact ⟨r - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
        · intro k _
          have hne1 : m + 1 ≠ 1 := by omega
          simp only [naiveMMRdB, ↓reduceIte, hne1]
          congr 1; push_cast; ring
      · have hne1 : m + 1 ≠ 1 := by omega
        simp only [naiveMMRdB, ↓reduceIte, hne1]
        congr 1; push_cast; ring
    have hjm_sum :
        (∑ k ∈ Finset.range (m + 1), Real.sqrt (naiveMMRdB (m + 1) m k : ℝ)) =
        (∑ r ∈ Finset.Ico 1 (m + 1),
          Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) + (r : ℝ))) +
          Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ]
      have hne0 : m ≠ 0 := by omega
      congr 1
      · refine Finset.sum_nbij (fun k ↦ m - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
        · intro a ha b hb h
          simp only [Finset.mem_coe, Finset.mem_range] at ha hb; dsimp only at h; omega
        · intro r hr; simp only [Finset.mem_coe, Finset.mem_Ico] at hr ⊢
          exact ⟨m - r, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
        · intro k hk
          rw [Finset.mem_range] at hk
          simp only [naiveMMRdB, hne0, ↓reduceIte]
          congr 1
          have hnat : (m + 1) * (m + 1) + 2 * (m + 1) - 1 - k =
              (m + 1) * (m + 1) + (m + 1) + (m - k) := by omega
          rw [hnat]; push_cast; ring
      · simp only [naiveMMRdB, hne0, ↓reduceIte]
        congr 1
        have hnat : (m + 1) * (m + 1) + 2 * (m + 1) - 1 - m =
            (m + 1) * (m + 1) + (m + 1) := by omega
        rw [hnat]; push_cast; ring
    have hjmid_sum :
        (∑ j ∈ Finset.Ico 1 m, ∑ k ∈ Finset.range (m + 1),
          Real.sqrt (naiveMMRdB (m + 1) j k : ℝ)) =
        ((m - 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
          Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 + 2 * ((m + 1 : ℕ) : ℝ)) := by
      have hterm : ∀ j ∈ Finset.Ico 1 m,
          (∑ k ∈ Finset.range (m + 1), Real.sqrt (naiveMMRdB (m + 1) j k : ℝ)) =
          ((m + 1 : ℕ) : ℝ) * Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 + 2 * ((m + 1 : ℕ) : ℝ)) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have h0 : j ≠ 0 := by omega
        have hn' : j + 1 ≠ m + 1 := by omega
        have hk : ∀ k ∈ Finset.range (m + 1),
            Real.sqrt (naiveMMRdB (m + 1) j k : ℝ) =
              Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 + 2 * ((m + 1 : ℕ) : ℝ)) := by
          intro k _
          simp only [naiveMMRdB, h0, hn', ↓reduceIte]
          congr 1; push_cast; ring
        rw [Finset.sum_congr rfl hk, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_assoc]
    rw [hj0_sum, hjm_sum, hjmid_sum]
    have h2sum :
        (∑ r ∈ Finset.Ico 1 (m + 1),
          2 * Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) + (r : ℝ))) =
        (∑ r ∈ Finset.Ico 1 (m + 1),
          Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) + (r : ℝ))) +
        (∑ r ∈ Finset.Ico 1 (m + 1),
          Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) + (r : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r _; ring
    have hcast_m1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm1]; norm_num
    rw [h2sum, hcast_m1]
    push_cast
    ring
  rw [hsumA, hsumB]
  unfold dmdNaiveMMPaper
  have hsum_factor :
      (∑ i ∈ Finset.Ico 1 (m + 1),
        2 * ((m + 1 : ℕ) : ℝ) *
          Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) + (i : ℝ))) =
      ((m + 1 : ℕ) : ℝ) * (∑ i ∈ Finset.Ico 1 (m + 1),
        2 * Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) + (i : ℝ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hsum_factor]
  field_simp [hpos.ne']
  push_cast
  ring

/-- **Section 5.1 asymptotic DMD (`main.tex:617`)**: `dmdNaiveMMPaper n ~ n^4` as `n → ∞`. -/
theorem dmdNaiveMMPaper_isEquivalent :
    dmdNaiveMMPaper ~[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ 4 := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hbound : ∀ᶠ n : ℕ in Filter.atTop,
        (1 - 2 / (n : ℝ)) ≤ dmdNaiveMMPaper n / (n : ℝ) ^ 4 ∧
        dmdNaiveMMPaper n / (n : ℝ) ^ 4 ≤
          1 + (2 : ℝ) / Real.sqrt (n : ℝ) + 4 / (n : ℝ) + 4 / (n : ℝ) ^ 2 := by
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
      have hsq_ge : (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2 + 2 * (n : ℝ)) := by
        calc (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq hn0.le).symm
          _ ≤ Real.sqrt ((n : ℝ) ^ 2 + 2 * (n : ℝ)) := Real.sqrt_le_sqrt (by nlinarith)
      have hsq_le : Real.sqrt ((n : ℝ) ^ 2 + 2 * (n : ℝ)) ≤ (n : ℝ) + 1 := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
      have hsq2n : Real.sqrt (2 * (n : ℝ)) ≤ 2 * Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_mul (by norm_num)]
        have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      have hsum_nonneg :
          0 ≤ ∑ i ∈ Finset.Ico 1 n,
            2 * (n : ℝ) * Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + (i : ℝ)) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hsum_le :
          (∑ i ∈ Finset.Ico 1 n,
            2 * (n : ℝ) * Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + (i : ℝ))) ≤
          2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) := by
        have hterm : ∀ i ∈ Finset.Ico 1 n,
            2 * (n : ℝ) * Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + (i : ℝ)) ≤
            2 * (n : ℝ) * ((n : ℝ) + 1) := by
          intro i hi
          have hi_le : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hi).2.le
          have hsqi : Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + (i : ℝ)) ≤ (n : ℝ) + 1 := by
            rw [Real.sqrt_le_left (by linarith)]
            nlinarith
          nlinarith
        calc (∑ i ∈ Finset.Ico 1 n,
              2 * (n : ℝ) * Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + (i : ℝ)))
            ≤ ∑ _i ∈ Finset.Ico 1 n, 2 * (n : ℝ) * ((n : ℝ) + 1) := Finset.sum_le_sum hterm
          _ = ((n - 1 : ℕ) : ℝ) * (2 * (n : ℝ) * ((n : ℝ) + 1)) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ (n : ℝ) * (2 * (n : ℝ) * ((n : ℝ) + 1)) := by
              have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
              nlinarith
          _ = 2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) := by ring
      have hlast_le : (n : ℝ) * Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ)) ≤ (n : ℝ) * ((n : ℝ) + 1) := by
        have hsq : Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ)) ≤ (n : ℝ) + 1 := by
          rw [Real.sqrt_le_left (by linarith)]; nlinarith
        nlinarith
      have hnum_ge : ((n : ℝ) ^ 4 - 2 * (n : ℝ) ^ 3) ≤ dmdNaiveMMPaper n := by
        unfold dmdNaiveMMPaper
        have h1 : 0 ≤ (n : ℝ) ^ 3 * Real.sqrt (2 * (n : ℝ)) := by positivity
        have h2 : 0 ≤ (n : ℝ) * Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ)) := by positivity
        have h3 : 0 ≤ (n : ℝ) ^ 3 - 2 * (n : ℝ) ^ 2 + (n : ℝ) := by nlinarith
        nlinarith
      have hnum_le :
          dmdNaiveMMPaper n ≤
            (n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 3 * Real.sqrt (n : ℝ) +
              4 * (n : ℝ) ^ 3 + 4 * (n : ℝ) ^ 2 := by
        unfold dmdNaiveMMPaper
        have h3 : 0 ≤ (n : ℝ) ^ 3 - 2 * (n : ℝ) ^ 2 + (n : ℝ) := by nlinarith
        have hterm1 : (n : ℝ) ^ 3 * Real.sqrt (2 * (n : ℝ)) ≤
            2 * (n : ℝ) ^ 3 * Real.sqrt (n : ℝ) := by
          have : 0 ≤ (n : ℝ) ^ 3 := by positivity
          nlinarith
        have hterm2 : ((n : ℝ) ^ 3 - 2 * (n : ℝ) ^ 2 + (n : ℝ)) *
            Real.sqrt ((n : ℝ) ^ 2 + 2 * (n : ℝ)) ≤
            ((n : ℝ) ^ 3 - 2 * (n : ℝ) ^ 2 + (n : ℝ)) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hsq_le h3
        nlinarith
      have hpow_pos : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
      constructor
      · rw [le_div_iff₀ hpow_pos]
        have : (1 - 2 / (n : ℝ)) * (n : ℝ) ^ 4 = (n : ℝ) ^ 4 - 2 * (n : ℝ) ^ 3 := by
          field_simp [hn0.ne']
        linarith
      · rw [div_le_iff₀ hpow_pos]
        have hsq_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
        have : (1 + (2 : ℝ) / Real.sqrt (n : ℝ) + 4 / (n : ℝ) + 4 / (n : ℝ) ^ 2) * (n : ℝ) ^ 4 =
            (n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 3 * Real.sqrt (n : ℝ) +
              4 * (n : ℝ) ^ 3 + 4 * (n : ℝ) ^ 2 := by
          have h1 : (2 : ℝ) / Real.sqrt (n : ℝ) * (n : ℝ) ^ 4 =
              2 * (n : ℝ) ^ 3 * Real.sqrt (n : ℝ) := by
            field_simp [hsq_pos.ne']
            exact (Real.sq_sqrt hn0.le).symm
          have h2 : (4 : ℝ) / (n : ℝ) * (n : ℝ) ^ 4 = 4 * (n : ℝ) ^ 3 := by
            field_simp [hn0.ne']
          have h3 : (4 : ℝ) / (n : ℝ) ^ 2 * (n : ℝ) ^ 4 = 4 * (n : ℝ) ^ 2 := by
            field_simp [hn0.ne']
          linarith
        linarith
    have hlim_lo : Filter.Tendsto (fun n : ℕ ↦ 1 - 2 / (n : ℝ)) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat 2
      simpa using tendsto_const_nhds.sub h0
    have hlim_hi : Filter.Tendsto
        (fun n : ℕ ↦ 1 + (2 : ℝ) / Real.sqrt (n : ℝ) + 4 / (n : ℝ) + 4 / (n : ℝ) ^ 2)
        Filter.atTop (nhds 1) := by
      have hsqrt_atTop :
          Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        refine ⟨Nat.ceil ((max b 0) ^ 2), fun n hn ↦ ?_⟩
        have hb : (max b 0) ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
        exact (le_max_left b 0).trans ((Real.le_sqrt (le_max_right b 0) (Nat.cast_nonneg n)).mpr hb)
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / Real.sqrt (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hsqrt_atTop
      have h2 : Filter.Tendsto (fun n : ℕ ↦ (4 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat 4
      have h3 : Filter.Tendsto (fun n : ℕ ↦ (4 : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds 0) := by
        have hsq : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)) Filter.atTop Filter.atTop := by
          rw [Filter.tendsto_atTop_atTop]
          intro b
          refine ⟨max 1 (Nat.ceil b), fun n hn ↦ ?_⟩
          have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
          have hb : b ≤ (n : ℝ) :=
            (Nat.le_ceil b).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
          nlinarith
        exact tendsto_const_nhds.div_atTop hsq
      simpa using ((tendsto_const_nhds.add h1).add h2).add h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
    exact this.ne'

/-- **Section 5.1 trace asymptotic DMD (`main.tex:617`)**:
`traceDmd (naiveMMTraceAB n) ~ n^4` as `n → ∞`. -/
theorem naiveMM_traceDmd_isEquivalent :
    (fun n ↦ traceDmd (naiveMMTraceAB n)) ~[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ 4 := by
  have hratio : (fun n : ℕ ↦ ((n - 1 : ℝ) / (n : ℝ))) ~[Filter.atTop] fun _ ↦ (1 : ℝ) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one (Filter.Eventually.of_forall fun _ ↦ one_ne_zero)]
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub h0
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    simp only [Pi.div_apply, div_one]
    field_simp [hn0]
  have hmul := hratio.mul dmdNaiveMMPaper_isEquivalent
  have heq : (fun n ↦ traceDmd (naiveMMTraceAB n)) =ᶠ[Filter.atTop]
      fun n ↦ ((n - 1 : ℝ) / (n : ℝ)) * dmdNaiveMMPaper n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact naiveMM_traceDmd_eq hn
  have hright : ((fun _ : ℕ ↦ (1 : ℝ)) * fun n : ℕ ↦ (n : ℝ) ^ 4) =ᶠ[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 4 :=
    Filter.Eventually.of_forall fun _ ↦ by simp
  exact (hmul.congr_left heq.symm).congr_right hright

end NaiveMM


end Papers.arxiv_2203_02536
