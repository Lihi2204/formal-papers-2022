module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Fečkan, Marko Kostić, Daniel
   Velinov, "$(\omega,{\rho})$-Periodic solutions of abstract integro-differential impulsive
   equations on Banach space", arXiv:2203.05110, https://arxiv.org/abs/2203.05110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Analysis.Semigroups.Basic

import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Foundations for $(\omega, \rho)$-Periodic Impulsive Integro-Differential Equations

This module defines the fundamental spaces, impulsive evolution operators, Green's kernels,
and norm-bound constants for $(\omega, \rho)$-periodic solutions of abstract semilinear
integro-differential impulsive equations on complex Banach spaces:
- `ImpulsiveGrid`: periodic impulse times $0 < \tau_0 < \dots < \tau_{m-1} < \omega$ extended
  $\omega$-periodically via $\tau_{n m + k} = \tau_k + n \omega$.
- `PiecewiseContOn`: the Banach space $\Psi = \mathcal{PC}([0, \omega] : X)$ of left-continuous
  piecewise continuous $X$-valued functions on $[0, \omega]$ with finite right limits at the
  impulse times, endowed with the supremum norm and isometric equivalence with the product of
  continuous function spaces on the subintervals $[\tau_k, \tau_{k+1}]$.
- `IsOmegaRhoPeriodic`, `PhiOmegaRho`, and `periodicExtend`: $(\omega, \rho)$-periodicity on
  $[0, \infty)$ and periodic extension from $\Psi$ to $\Phi_{\omega, \rho}$.
- `impulseProd`, `monodromyOp`, `greenKernel`, `greenKernelComm`, and `boundC1`, `boundC1'`,
  `boundC2`, `boundC2'`: ordered impulse products, monodromy operator, Green's function
  $H(t, \tau)$, and integral/sum norm bounds.
- `IsIntegroDiffOdeSol`, `IsLinearImpulsiveMildSolOn`, `IsSemilinearImpulsiveMildSol`: mild and
  classical solution predicates for the ODE, linear impulsive, and semilinear integro-differential
  impulsive problems.

## Main declarations

- `Papers.arxiv_2203_05110.ImpulsiveGrid`: periodic impulse partition of $(0, \omega)$.
- `Papers.arxiv_2203_05110.PiecewiseContOn`: Banach space $\mathcal{PC}([0, \omega] : X)$.
- `Papers.arxiv_2203_05110.IsOmegaRhoPeriodic`, `Papers.arxiv_2203_05110.PhiOmegaRho`,
  `Papers.arxiv_2203_05110.periodicExtend`: $(\omega, \rho)$-periodicity and extension.
- `Papers.arxiv_2203_05110.impulseProd`, `Papers.arxiv_2203_05110.monodromyOp`,
  `Papers.arxiv_2203_05110.greenKernel`, `Papers.arxiv_2203_05110.greenKernelComm`:
  impulsive propagator and Green's kernels.
- `Papers.arxiv_2203_05110.boundC1`, `Papers.arxiv_2203_05110.boundC1'`,
  `Papers.arxiv_2203_05110.boundC2`, `Papers.arxiv_2203_05110.boundC2'`: Green's kernel
  estimate constants.
- `Papers.arxiv_2203_05110.IsIntegroDiffOdeSol`,
  `Papers.arxiv_2203_05110.IsHomLinearImpulsiveMildSol`,
  `Papers.arxiv_2203_05110.IsLinearImpulsiveMildSolOn`,
  `Papers.arxiv_2203_05110.IsLinearImpulsiveMildSol`,
  `Papers.arxiv_2203_05110.IsSemilinearImpulsiveMildSol`: solution predicates.

## Source correspondence

- `main.tex` (`arXiv:2203.05110`), Section 1.1
  (lines 100–157), Section 2, and Section 3.

## Formalization notes

- In `(A6)` (line 138), $g(t+\omega, s, \rho y) = \rho g(t, s, y)$ is stated for $0 \le s \le t$,
  whereas the proof of Lemma 2.1 (line 199) integrates $s$ up to $t + \omega$;
  `IsIntegroDiffOdeSol`, Lemma 2.1, and Theorems 3.1–3.2 require the relation for
  $0 \le s \le t + \omega$.
- In `(A4)` (line 133), only injectivity of $\rho - T(\omega)\prod_{k=1}^m (E + B_k)$ is stated,
  whereas Lemmas 2.3–2.8 and Theorems 3.1–3.2 apply its bounded inverse on $X$; we explicitly
  provide a bounded two-sided inverse `Rinv : X →L[ℝ] X`.
- In Lemma 2.5 (`main.tex`, lines 373, 375) and Lemma 2.6 (`main.tex`, line 440), the
  impulse sum ranges over `Fin G.numImpulses` ($\sum_{i=1}^m$) rather than $1 < i < m$, and the
  operator norm bound uses $\prod_{k=1}^m \max\{\|E + B_k\|, 1\}$ so subproducts are bounded even
  when $\|E + B_k\| < 1$.
- In Lemma 2.6 (`main.tex`, lines 438, 440) and Lemma 2.8 (`main.tex`, lines 536, 538),
  `‖ρ‖` replaces the typographical `‖T‖`.
- In Lemma 2.7 (`main.tex`, line 482), `max (Real.exp (γ * ω)) 1` replaces `Real.exp (γ * ω)`
  so that the bound remains valid when $\gamma < 0$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2203_05110

/-! ### 1. Periodic Impulsive Time Partitions -/

/-- A periodic partition of $(0, \omega)$ by $m \ge 0$ strictly increasing impulsive times
$0 < \tau_0 < \tau_1 < \dots < \tau_{m-1} < \omega$, extended $\omega$-periodically via
$\tau_{n m + k} = \tau_k + n \omega$. -/
@[ext]
structure ImpulsiveGrid where
  /-- The period $\omega > 0$. -/
  omega : ℝ
  /-- Positivity of the period $\omega$. -/
  omega_pos : 0 < omega
  /-- The number $m = i(0, \omega)$ of impulsive points in $(0, \omega)$. -/
  numImpulses : ℕ
  /-- The strictly increasing impulsive times in $(0, \omega)$. -/
  tau : Fin numImpulses → ℝ
  /-- Strict monotonicity of the impulsive times in $(0, \omega)$. -/
  tau_strictMono : StrictMono tau
  /-- Each impulsive time in the fundamental period is strictly positive. -/
  tau_pos : ∀ i, 0 < tau i
  /-- Each impulsive time in the fundamental period is strictly less than $\omega$. -/
  tau_lt_omega : ∀ i, tau i < omega

namespace ImpulsiveGrid

/-- The $k$-th partition node in $[0, \omega]$ for $k \in \{0, \dots, m + 1\}$, with
$\mathrm{node}_0 = 0$, $\mathrm{node}_{i+1} = \tau_i$, and $\mathrm{node}_{m+1} = \omega$. -/
@[expose] def node (G : ImpulsiveGrid) (k : Fin (G.numImpulses + 2)) : ℝ :=
  if hk0 : k.val = 0 then 0
  else if hkl : k.val ≤ G.numImpulses then G.tau ⟨k.val - 1, by omega⟩
  else G.omega

@[simp]
lemma node_zero (G : ImpulsiveGrid) : G.node 0 = 0 := by
  change (if hk0 : (0 : Fin (G.numImpulses + 2)).val = 0 then 0 else _) = 0
  simp

@[simp]
lemma node_last (G : ImpulsiveGrid) : G.node (Fin.last (G.numImpulses + 1)) = G.omega := by
  change (if hk0 : (Fin.last (G.numImpulses + 1)).val = 0 then 0
    else if hkl : (Fin.last (G.numImpulses + 1)).val ≤ G.numImpulses then _ else G.omega) =
    G.omega
  simp

@[simp]
lemma node_succ_castSucc (G : ImpulsiveGrid) (i : Fin G.numImpulses) :
    G.node i.castSucc.succ = G.tau i := by
  have hi : i.val < G.numImpulses := i.isLt
  unfold node
  split_ifs with h1 h2
  · simp only [Fin.val_succ, Fin.val_castSucc] at h1
    omega
  · simp
  · simp only [Fin.val_succ, Fin.val_castSucc] at h2
    omega

/-- The nodes `G.node` are strictly increasing on `Fin (G.numImpulses + 2)`. -/
lemma node_strictMono (G : ImpulsiveGrid) : StrictMono G.node := by
  intro a b hab
  have habv : a.val < b.val := hab
  unfold node
  split_ifs with ha0 hal hb0 hbl hbl2
  · omega
  · exact G.tau_pos _
  · exact G.omega_pos
  · omega
  · exact G.tau_strictMono (Fin.mk_lt_mk.mpr (by omega))
  · exact G.tau_lt_omega _
  · omega
  · omega
  · omega

/-- Every partition node lies in `[0, G.omega]`. -/
lemma node_mem_Icc (G : ImpulsiveGrid) (k : Fin (G.numImpulses + 2)) :
    G.node k ∈ Icc 0 G.omega := by
  refine ⟨?_, ?_⟩
  · simpa only [node_zero] using G.node_strictMono.monotone (Fin.zero_le k)
  · simpa only [node_last] using G.node_strictMono.monotone (Fin.le_last k)

/-- The $k$-th continuity subinterval of $[0, \omega]$ for $k \in \{0, \dots, m\}$:
$[0, \mathrm{node}_1]$ for $k = 0$ and $(\mathrm{node}_k, \mathrm{node}_{k+1}]$ for $k > 0$. -/
@[expose] def pieceSet (G : ImpulsiveGrid) (k : Fin (G.numImpulses + 1)) : Set ℝ :=
  if k = 0 then Icc (G.node k.castSucc) (G.node k.succ)
  else Ioc (G.node k.castSucc) (G.node k.succ)

lemma pieceSet_zero (G : ImpulsiveGrid) :
    G.pieceSet 0 = Icc (G.node 0) (G.node 1) := by
  change (if (0 : Fin (G.numImpulses + 1)) = 0 then Icc (G.node 0) (G.node 1) else _) = _
  simp

lemma pieceSet_of_ne_zero (G : ImpulsiveGrid) {k : Fin (G.numImpulses + 1)} (hk : k ≠ 0) :
    G.pieceSet k = Ioc (G.node k.castSucc) (G.node k.succ) := by
  change (if k = 0 then _ else Ioc (G.node k.castSucc) (G.node k.succ)) = _
  simp [hk]

lemma pieceSet_subset_Icc (G : ImpulsiveGrid) (k : Fin (G.numImpulses + 1)) :
    G.pieceSet k ⊆ Icc 0 G.omega := by
  have h0 : 0 ≤ G.node k.castSucc := (G.node_mem_Icc k.castSucc).1
  have h1 : G.node k.succ ≤ G.omega := (G.node_mem_Icc k.succ).2
  by_cases hk : k = 0
  · subst hk
    rw [pieceSet_zero]
    exact fun t ht ↦ ⟨h0.trans ht.1, ht.2.trans h1⟩
  · rw [G.pieceSet_of_ne_zero hk]
    exact fun t ht ↦ ⟨h0.trans ht.1.le, ht.2.trans h1⟩

lemma node_one_pos (G : ImpulsiveGrid) : (0 : ℝ) < G.node 1 := by
  have h01 : (0 : Fin (G.numImpulses + 2)) < 1 := Fin.pos_iff_ne_zero.mpr (by
    intro h
    have hv := congrArg Fin.val h
    simp at hv)
  simpa only [node_zero] using G.node_strictMono h01

/-- Every $t \in [0, \omega]$ belongs to a unique continuity piece `G.pieceSet k`. -/
lemma existsUnique_mem_pieceSet (G : ImpulsiveGrid) {t : ℝ} (ht : t ∈ Icc 0 G.omega) :
    ∃! k : Fin (G.numImpulses + 1), t ∈ G.pieceSet k := by
  have hmono := G.node_strictMono
  have h01 := G.node_one_pos
  have hex : ∃ k : Fin (G.numImpulses + 1), t ∈ G.pieceSet k := by
    by_cases ht1 : t ≤ G.node 1
    · refine ⟨0, ?_⟩
      rw [pieceSet_zero]
      exact ⟨ht.1, ht1⟩
    · push Not at ht1
      have hm_pos : 0 < G.numImpulses := by
        by_contra hm0
        have h1_omega : G.node 1 = G.omega := by
          unfold node
          split_ifs with h1 h2
          · simp at h1
          · simp at h2; omega
          · rfl
        linarith [ht.2]
      let k1 : Fin (G.numImpulses + 1) := ⟨1, Nat.succ_lt_succ hm_pos⟩
      have hk1_node : G.node k1.castSucc = G.node 1 := rfl
      let S : Finset (Fin (G.numImpulses + 1)) :=
        Finset.univ.filter (fun k ↦ G.node k.castSucc < t)
      have hS_ne : S.Nonempty := ⟨k1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rwa [hk1_node]⟩⟩
      let k := S.max' hS_ne
      have hk_mem : G.node k.castSucc < t := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
      have hk1_le : k1 ≤ k := Finset.le_max' S k1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rwa [hk1_node]⟩)
      have hk_ne : k ≠ 0 := by
        intro hk0
        rw [hk0] at hk1_le
        have hv : k1.val ≤ (0 : Fin (G.numImpulses + 1)).val := hk1_le
        simp [k1] at hv
      have hk_ub : t ≤ G.node k.succ := by
        by_cases hlast : k = Fin.last G.numImpulses
        · rw [hlast, Fin.succ_last, node_last]; exact ht.2
        · by_contra hgt
          push Not at hgt
          let k' : Fin (G.numImpulses + 1) := ⟨k.val + 1, by
            have : k.val ≠ G.numImpulses := fun h ↦ hlast (Fin.ext h)
            omega⟩
          have hk'_mem : k' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
          have hk'_le : k' ≤ k := Finset.le_max' S k' hk'_mem
          exact Nat.not_succ_le_self k.val hk'_le
      exact ⟨k, by rw [G.pieceSet_of_ne_zero hk_ne]; exact ⟨hk_mem, hk_ub⟩⟩
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hk, fun j hj ↦ ?_⟩
  by_contra hne
  have hle : ∀ a b : Fin (G.numImpulses + 1),
      a < b → t ∈ G.pieceSet a → t ∈ G.pieceSet b → False := by
    intro a b hab ha hb
    have ha_ub : t ≤ G.node a.succ := by
      by_cases ha0 : a = 0
      · subst ha0; rw [pieceSet_zero] at ha; exact ha.2
      · rw [G.pieceSet_of_ne_zero ha0] at ha; exact ha.2
    have hb0 : b ≠ 0 := fun hb_eq ↦ by subst hb_eq; exact Nat.not_lt_zero _ hab
    rw [G.pieceSet_of_ne_zero hb0] at hb
    have hns : a.succ ≤ b.castSucc := Fin.succ_le_castSucc_iff.mpr hab
    exact not_lt_of_ge (ha_ub.trans (hmono.monotone hns)) hb.1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hle j k hlt hj hk
  · exact hle k j hgt hk hj

/-- Deterministic index `k : Fin (G.numImpulses + 1)` of the piece containing `t` (equal to the
number of impulsive times `G.tau i < t`). -/
@[expose] def pieceIdx (G : ImpulsiveGrid) (t : ℝ) : Fin (G.numImpulses + 1) :=
  ⟨(Finset.univ.filter fun i : Fin G.numImpulses ↦ G.tau i < t).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

lemma pieceIdx_eq_of_mem_pieceSet (G : ImpulsiveGrid) (k : Fin (G.numImpulses + 1))
    {t : ℝ} (ht : t ∈ G.pieceSet k) : G.pieceIdx t = k := by
  ext
  change (Finset.univ.filter fun i : Fin G.numImpulses ↦ G.tau i < t).card = k.val
  have hset : (Finset.univ.filter fun i : Fin G.numImpulses ↦ G.tau i < t) =
      Finset.univ.filter fun i : Fin G.numImpulses ↦ i.val < k.val := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      by_contra hge
      push Not at hge
      have hle_node : G.node k.succ ≤ G.node i.castSucc.succ :=
        G.node_strictMono.monotone (by
          rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_succ, Fin.val_castSucc]
          omega)
      rw [node_succ_castSucc] at hle_node
      have ht_le : t ≤ G.node k.succ := by
        by_cases hk0 : k = 0
        · subst hk0; rw [pieceSet_zero] at ht; exact ht.2
        · rw [G.pieceSet_of_ne_zero hk0] at ht; exact ht.2
      linarith
    · intro hlt
      have hk0 : k ≠ 0 := fun h0 ↦ by rw [h0] at hlt; exact Nat.not_lt_zero _ hlt
      rw [G.pieceSet_of_ne_zero hk0] at ht
      have hle_node : G.node i.castSucc.succ ≤ G.node k.castSucc :=
        G.node_strictMono.monotone (by
          rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, Fin.val_castSucc]
          omega)
      rw [node_succ_castSucc] at hle_node
      exact hle_node.trans_lt ht.1
  rw [hset]
  have hcard : (Finset.univ.filter fun i : Fin G.numImpulses ↦ i.val < k.val).card =
      (Finset.range k.val).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact Finset.mem_range.mpr hi.2
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro n hn
      rw [Finset.mem_range] at hn
      exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
  rw [hcard, Finset.card_range]

/-- No impulse time `G.tau i` lies in the open interval `(G.node k.castSucc, G.node k.succ)`. -/
lemma not_tau_mem_Ioo_node (G : ImpulsiveGrid) (k : Fin (G.numImpulses + 1))
    (i : Fin G.numImpulses) : G.tau i ∉ Ioo (G.node k.castSucc) (G.node k.succ) := by
  rintro ⟨hlo, hhi⟩
  rw [← G.node_succ_castSucc i] at hlo hhi
  have h1 : k.castSucc < i.castSucc.succ := G.node_strictMono.lt_iff_lt.mp hlo
  have h2 : i.castSucc.succ < k.succ := G.node_strictMono.lt_iff_lt.mp hhi
  have : k.val < i.val + 1 ∧ i.val + 1 < k.val + 1 := ⟨h1, h2⟩
  omega

/-- The periodic extension of the impulse times $(\tau_k)_{k \in \mathbb{N}}$ to $[0, \infty)$:
for $m > 0$, $\tau_{n m + r} = \tau_r + n \omega$. -/
@[expose] def seqTime (G : ImpulsiveGrid) (k : ℕ) : ℝ :=
  if hm : 0 < G.numImpulses then
    G.tau ⟨k % G.numImpulses, Nat.mod_lt k hm⟩ + (k / G.numImpulses : ℕ) * G.omega
  else
    ((k + 1 : ℕ) : ℝ) * G.omega

lemma seqTime_add_numImpulses (G : ImpulsiveGrid) (hm : 0 < G.numImpulses) (k : ℕ) :
    G.seqTime (k + G.numImpulses) = G.seqTime k + G.omega := by
  unfold seqTime
  simp only [hm, ↓reduceDIte]
  have hmod : (k + G.numImpulses) % G.numImpulses = k % G.numImpulses :=
    Nat.add_mod_right k G.numImpulses
  have hdiv : (k + G.numImpulses) / G.numImpulses = k / G.numImpulses + 1 :=
    Nat.add_div_right k hm
  simp only [hmod, hdiv, Nat.cast_add, Nat.cast_one]
  ring

lemma seqTime_pos (G : ImpulsiveGrid) (k : ℕ) : 0 < G.seqTime k := by
  unfold seqTime
  split_ifs with hm
  · have h1 := G.tau_pos ⟨k % G.numImpulses, Nat.mod_lt k hm⟩
    have h2 : 0 ≤ ((k / G.numImpulses : ℕ) : ℝ) * G.omega :=
      mul_nonneg (Nat.cast_nonneg _) G.omega_pos.le
    linarith
  · exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) G.omega_pos

lemma seqTime_lt_omega_iff (G : ImpulsiveGrid) (k : ℕ) :
    G.seqTime k < G.omega ↔ k < G.numImpulses := by
  unfold seqTime
  split_ifs with hm
  · constructor
    · intro hlt
      by_contra hge
      push Not at hge
      have hdiv : 1 ≤ k / G.numImpulses := Nat.div_pos hge hm
      have hdivR : (1 : ℝ) ≤ (k / G.numImpulses : ℕ) := Nat.one_le_cast.mpr hdiv
      have h1 := G.tau_pos ⟨k % G.numImpulses, Nat.mod_lt k hm⟩
      nlinarith [G.omega_pos]
    · intro hlt
      have hdiv : k / G.numImpulses = 0 := Nat.div_eq_of_lt hlt
      simp only [hdiv, Nat.cast_zero, zero_mul, add_zero]
      exact G.tau_lt_omega _
  · have hm0 : G.numImpulses = 0 := Nat.eq_zero_of_not_pos hm
    simp only [hm0, not_lt_zero, iff_false, not_lt]
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    nlinarith [G.omega_pos]

end ImpulsiveGrid

/-! ### 2. The Banach Space $\Psi = \mathcal{PC}([0, \omega] : X)$ -/

/-- The space $\Psi = \mathcal{PC}([0, \omega] : X)$ of left-continuous piecewise continuous
functions $[0, \omega] \to X$ with finite right limits at the impulse times $\tau_i$,
normalized to `0` outside $[0, \omega]$. -/
@[ext]
structure PiecewiseContOn (G : ImpulsiveGrid) (X : Type*) [TopologicalSpace X] [Zero X] where
  /-- Underlying function $\mathbb{R} \to X$, vanishing outside `[0, G.omega]`. -/
  toFun : ℝ → X
  /-- Vanishes outside `[0, G.omega]`. -/
  eq_zero_of_notMem : ∀ t, t ∉ Icc 0 G.omega → toFun t = 0
  /-- Continuous on each continuity subinterval `G.pieceSet k`. -/
  continuousOn_piece : ∀ k : Fin (G.numImpulses + 1), ContinuousOn toFun (G.pieceSet k)
  /-- Finite right limit at the left endpoint of each subinterval `k > 0`. -/
  exists_rightLim : ∀ k : Fin (G.numImpulses + 1), k ≠ 0 →
    ∃ L : X, Tendsto toFun (𝓝[>] (G.node k.castSucc)) (𝓝 L)

namespace PiecewiseContOn

section Basic

variable {G : ImpulsiveGrid} {X : Type*} [TopologicalSpace X] [Zero X]

instance instFunLike : FunLike (PiecewiseContOn G X) ℝ X where
  coe y := y.toFun
  coe_injective y₁ y₂ h := by
    cases y₁
    cases y₂
    congr

@[simp]
lemma toFun_eq_coe (y : PiecewiseContOn G X) : y.toFun = y := rfl

lemma apply_eq_zero_of_notMem (y : PiecewiseContOn G X) {t : ℝ} (ht : t ∉ Icc 0 G.omega) :
    y t = 0 :=
  y.eq_zero_of_notMem t ht

lemma ext_Icc {y₁ y₂ : PiecewiseContOn G X} (h : ∀ t ∈ Icc 0 G.omega, y₁ t = y₂ t) :
    y₁ = y₂ := by
  ext t
  by_cases ht : t ∈ Icc 0 G.omega
  · exact h t ht
  · simp only [toFun_eq_coe, y₁.apply_eq_zero_of_notMem ht, y₂.apply_eq_zero_of_notMem ht]

/-- Continuous extension of `y : PiecewiseContOn G X` to the closed subinterval
`[G.node k.castSucc, G.node k.succ]`. -/
@[expose] def pieceExt (y : PiecewiseContOn G X) (k : Fin (G.numImpulses + 1)) (t : ℝ) : X :=
  if hk : k = 0 then y t
  else if t = G.node k.castSucc then Classical.choose (y.exists_rightLim k hk)
  else y t

lemma pieceExt_eq_of_mem_pieceSet (y : PiecewiseContOn G X) (k : Fin (G.numImpulses + 1))
    {t : ℝ} (ht : t ∈ G.pieceSet k) : y.pieceExt k t = y t := by
  change (if hk : k = 0 then y t
    else if t = G.node k.castSucc then Classical.choose (y.exists_rightLim k hk) else y t) = y t
  by_cases hk : k = 0
  · simp [hk]
  · rw [G.pieceSet_of_ne_zero hk] at ht
    simp [hk, ht.1.ne']

lemma continuousOn_pieceExt (y : PiecewiseContOn G X) (k : Fin (G.numImpulses + 1)) :
    ContinuousOn (y.pieceExt k) (Icc (G.node k.castSucc) (G.node k.succ)) := by
  by_cases hk : k = 0
  · subst hk
    have hsub : Icc (G.node (0 : Fin (G.numImpulses + 1)).castSucc)
        (G.node (0 : Fin (G.numImpulses + 1)).succ) = G.pieceSet 0 := by
      simp [G.pieceSet_zero]
    rw [hsub]
    exact (y.continuousOn_piece 0).congr fun t ht ↦ y.pieceExt_eq_of_mem_pieceSet 0 ht
  · set a := G.node k.castSucc
    set b := G.node k.succ
    have hab : a < b := G.node_strictMono (Fin.castSucc_lt_succ (i := k))
    have hL : Tendsto y (𝓝[>] a) (𝓝 (Classical.choose (y.exists_rightLim k hk))) :=
      Classical.choose_spec (y.exists_rightLim k hk)
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hat
    · have hcont_at : ContinuousWithinAt (y.pieceExt k) (Ioi a) a := by
        rw [ContinuousWithinAt]
        simp only [pieceExt, hk, ↓reduceDIte, a, ↓reduceIte]
        refine hL.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [pieceExt, hk, a, ne_of_gt hs]
      exact (continuousWithinAt_insert_self.mpr hcont_at).mono (fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1 with rfl | hgt
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ hgt)
    · have ht_piece : t ∈ G.pieceSet k := by
        rw [G.pieceSet_of_ne_zero hk]
        exact ⟨hat, ht.2⟩
      have hcont_piece : ContinuousWithinAt y (G.pieceSet k) t :=
        y.continuousOn_piece k t ht_piece
      have hnhds : 𝓝[Icc a b] t ≤ 𝓝[G.pieceSet k] t := by
        rw [G.pieceSet_of_ne_zero hk, nhdsWithin_le_iff, mem_nhdsWithin]
        exact ⟨Ioi a, isOpen_Ioi, hat, fun s hs ↦ ⟨hs.1, hs.2.2⟩⟩
      have h_eq : y =ᶠ[𝓝[Icc a b] t] y.pieceExt k := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hat)] with
          s hs hs_gt
        have hs_piece : s ∈ G.pieceSet k := by
          rw [G.pieceSet_of_ne_zero hk]
          exact ⟨hs_gt, hs.2⟩
        exact (y.pieceExt_eq_of_mem_pieceSet k hs_piece).symm
      rw [ContinuousWithinAt, y.pieceExt_eq_of_mem_pieceSet k ht_piece]
      exact Tendsto.congr' h_eq (hcont_piece.mono_left hnhds)

/-- Construct a `PiecewiseContOn G X` from any function `f : ℝ → X` that is continuous on each
`G.pieceSet k` and has finite right limits at the interior nodes. -/
def ofPiecewise (f : ℝ → X)
    (hcont : ∀ k : Fin (G.numImpulses + 1), ContinuousOn f (G.pieceSet k))
    (hrlim : ∀ k : Fin (G.numImpulses + 1), k ≠ 0 →
      ∃ L : X, Tendsto f (𝓝[>] (G.node k.castSucc)) (𝓝 L)) :
    PiecewiseContOn G X where
  toFun t := if t ∈ Icc 0 G.omega then f t else 0
  eq_zero_of_notMem t ht := by simp [ht]
  continuousOn_piece k := (hcont k).congr fun t ht ↦ by simp [G.pieceSet_subset_Icc k ht]
  exists_rightLim k hk := by
    obtain ⟨L, hL⟩ := hrlim k hk
    have hab : G.node k.castSucc < G.node k.succ :=
      G.node_strictMono (Fin.castSucc_lt_succ (i := k))
    refine ⟨L, hL.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hab] with s hs
    have hs_piece : s ∈ G.pieceSet k := by
      rw [G.pieceSet_of_ne_zero hk]; exact ⟨hs.1, hs.2.le⟩
    simp [G.pieceSet_subset_Icc k hs_piece]

@[simp]
lemma ofPiecewise_apply_of_mem (f : ℝ → X)
    (hcont : ∀ k : Fin (G.numImpulses + 1), ContinuousOn f (G.pieceSet k))
    (hrlim : ∀ k : Fin (G.numImpulses + 1), k ≠ 0 →
      ∃ L : X, Tendsto f (𝓝[>] (G.node k.castSucc)) (𝓝 L))
    {t : ℝ} (ht : t ∈ Icc 0 G.omega) :
    ofPiecewise f hcont hrlim t = f t := by
  change (if t ∈ Icc 0 G.omega then f t else 0) = f t
  simp [ht]

end Basic

section NormedGroup

variable {G : ImpulsiveGrid} {X : Type*} [NormedAddCommGroup X]

/-- Bundle the `k`-th continuous piece as a continuous map on `[G.node k.castSucc, G.node k.succ]`.
-/
@[expose] def toPieceCont (y : PiecewiseContOn G X) (k : Fin (G.numImpulses + 1)) :
    C(Icc (G.node k.castSucc) (G.node k.succ), X) where
  toFun t := y.pieceExt k t.1
  continuous_toFun := (y.continuousOn_pieceExt k).domRestrict

lemma norm_pieceExt_le_sup (y : PiecewiseContOn G X) (k : Fin (G.numImpulses + 1))
    {t : ℝ} (ht : t ∈ Icc (G.node k.castSucc) (G.node k.succ)) :
    ‖y.pieceExt k t‖ ≤ ‖y.toPieceCont k‖ :=
  ContinuousMap.norm_coe_le_norm (y.toPieceCont k) ⟨t, ht⟩

instance instZero : Zero (PiecewiseContOn G X) where
  zero :=
    { toFun := fun _ ↦ 0
      eq_zero_of_notMem := fun _ _ ↦ rfl
      continuousOn_piece := fun _ ↦ continuousOn_const
      exists_rightLim := fun _ _ ↦ ⟨0, tendsto_const_nhds⟩ }

@[simp]
lemma zero_apply (t : ℝ) : (0 : PiecewiseContOn G X) t = 0 := rfl

instance instAdd : Add (PiecewiseContOn G X) where
  add y₁ y₂ :=
    { toFun := fun t ↦ y₁ t + y₂ t
      eq_zero_of_notMem := fun t ht ↦ by
        rw [y₁.apply_eq_zero_of_notMem ht, y₂.apply_eq_zero_of_notMem ht, add_zero]
      continuousOn_piece := fun k ↦ (y₁.continuousOn_piece k).add (y₂.continuousOn_piece k)
      exists_rightLim := fun k hk ↦ by
        obtain ⟨L₁, hL₁⟩ := y₁.exists_rightLim k hk
        obtain ⟨L₂, hL₂⟩ := y₂.exists_rightLim k hk
        exact ⟨L₁ + L₂, hL₁.add hL₂⟩ }

@[simp]
lemma add_apply (y₁ y₂ : PiecewiseContOn G X) (t : ℝ) : (y₁ + y₂) t = y₁ t + y₂ t := rfl

instance instNeg : Neg (PiecewiseContOn G X) where
  neg y :=
    { toFun := fun t ↦ -y t
      eq_zero_of_notMem := fun t ht ↦ by rw [y.apply_eq_zero_of_notMem ht, neg_zero]
      continuousOn_piece := fun k ↦ (y.continuousOn_piece k).neg
      exists_rightLim := fun k hk ↦ by
        obtain ⟨L, hL⟩ := y.exists_rightLim k hk
        exact ⟨-L, hL.neg⟩ }

@[simp]
lemma neg_apply (y : PiecewiseContOn G X) (t : ℝ) : (-y) t = -y t := rfl

instance instSub : Sub (PiecewiseContOn G X) where
  sub y₁ y₂ :=
    { toFun := fun t ↦ y₁ t - y₂ t
      eq_zero_of_notMem := fun t ht ↦ by
        rw [y₁.apply_eq_zero_of_notMem ht, y₂.apply_eq_zero_of_notMem ht, sub_zero]
      continuousOn_piece := fun k ↦ (y₁.continuousOn_piece k).sub (y₂.continuousOn_piece k)
      exists_rightLim := fun k hk ↦ by
        obtain ⟨L₁, hL₁⟩ := y₁.exists_rightLim k hk
        obtain ⟨L₂, hL₂⟩ := y₂.exists_rightLim k hk
        exact ⟨L₁ - L₂, hL₁.sub hL₂⟩ }

@[simp]
lemma sub_apply (y₁ y₂ : PiecewiseContOn G X) (t : ℝ) : (y₁ - y₂) t = y₁ t - y₂ t := rfl

instance instSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X] :
    SMul 𝕜 (PiecewiseContOn G X) where
  smul c y :=
    { toFun := fun t ↦ c • y t
      eq_zero_of_notMem := fun t ht ↦ by
        rw [y.apply_eq_zero_of_notMem ht, smul_zero]
      continuousOn_piece := fun k ↦ (y.continuousOn_piece k).const_smul c
      exists_rightLim := fun k hk ↦ by
        obtain ⟨L, hL⟩ := y.exists_rightLim k hk
        exact ⟨c • L, hL.const_smul c⟩ }

@[simp]
lemma smul_apply {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X]
    (c : 𝕜) (y : PiecewiseContOn G X) (t : ℝ) : (c • y) t = c • y t := rfl

instance instAddCommGroup : AddCommGroup (PiecewiseContOn G X) where
  add_assoc a b c := by ext t; simp only [toFun_eq_coe, add_apply, add_assoc]
  zero_add a := by ext t; simp only [toFun_eq_coe, add_apply, zero_apply, zero_add]
  add_zero a := by ext t; simp only [toFun_eq_coe, add_apply, zero_apply, add_zero]
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := by
    ext t; simp only [toFun_eq_coe, add_apply, neg_apply, zero_apply, neg_add_cancel]
  add_comm a b := by ext t; simp only [toFun_eq_coe, add_apply, add_comm]
  sub_eq_add_neg a b := by
    ext t; simp only [toFun_eq_coe, sub_apply, add_apply, neg_apply, sub_eq_add_neg]

instance instModule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X] :
    Module 𝕜 (PiecewiseContOn G X) where
  one_smul a := by ext t; simp only [toFun_eq_coe, smul_apply, one_smul]
  mul_smul c₁ c₂ a := by ext t; simp only [toFun_eq_coe, smul_apply, mul_smul]
  smul_zero c := by ext t; simp only [toFun_eq_coe, smul_apply, zero_apply, smul_zero]
  smul_add c a b := by ext t; simp only [toFun_eq_coe, smul_apply, add_apply, smul_add]
  add_smul c₁ c₂ a := by ext t; simp only [toFun_eq_coe, smul_apply, add_apply, add_smul]
  zero_smul a := by ext t; simp only [toFun_eq_coe, smul_apply, zero_apply, zero_smul]

/-- The supremum norm on `PiecewiseContOn G X`, defined as the sup over the `m + 1` closed
subinterval extensions `y.toPieceCont k`. -/
instance instNorm : Norm (PiecewiseContOn G X) where
  norm y := ‖fun k : Fin (G.numImpulses + 1) ↦ y.toPieceCont k‖

lemma norm_def (y : PiecewiseContOn G X) :
    ‖y‖ = ‖fun k : Fin (G.numImpulses + 1) ↦ y.toPieceCont k‖ := rfl

lemma norm_apply_le (y : PiecewiseContOn G X) {t : ℝ} (ht : t ∈ Icc 0 G.omega) :
    ‖y t‖ ≤ ‖y‖ := by
  obtain ⟨k, hk, -⟩ := G.existsUnique_mem_pieceSet ht
  have ht_icc : t ∈ Icc (G.node k.castSucc) (G.node k.succ) := by
    by_cases hk0 : k = 0
    · subst hk0; rw [G.pieceSet_zero] at hk; exact hk
    · rw [G.pieceSet_of_ne_zero hk0] at hk; exact ⟨hk.1.le, hk.2⟩
  calc ‖y t‖ = ‖y.pieceExt k t‖ := by rw [y.pieceExt_eq_of_mem_pieceSet k hk]
    _ ≤ ‖y.toPieceCont k‖ := y.norm_pieceExt_le_sup k ht_icc
    _ ≤ ‖fun j : Fin (G.numImpulses + 1) ↦ y.toPieceCont j‖ := norm_le_pi_norm _ k
    _ = ‖y‖ := rfl

lemma norm_le_of_forall {y : PiecewiseContOn G X} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t ∈ Icc 0 G.omega, ‖y t‖ ≤ C) : ‖y‖ ≤ C := by
  rw [norm_def, pi_norm_le_iff_of_nonneg hC]
  intro k
  rw [ContinuousMap.norm_le _ hC]
  rintro ⟨t, ht⟩
  change ‖y.pieceExt k t‖ ≤ C
  by_cases hk : k = 0
  · subst hk
    have ht_piece : t ∈ G.pieceSet 0 := by rw [G.pieceSet_zero]; exact ht
    rw [y.pieceExt_eq_of_mem_pieceSet 0 ht_piece]
    exact h t (G.pieceSet_subset_Icc 0 ht_piece)
  · rcases eq_or_lt_of_le ht.1 with rfl | hat
    · simp only [pieceExt, hk, ↓reduceDIte, ↓reduceIte]
      set L := Classical.choose (y.exists_rightLim k hk)
      have hL : Tendsto y (𝓝[>] (G.node k.castSucc)) (𝓝 L) :=
        Classical.choose_spec (y.exists_rightLim k hk)
      have hab : G.node k.castSucc < G.node k.succ :=
        G.node_strictMono (Fin.castSucc_lt_succ (i := k))
      refine le_of_tendsto hL.norm ?_
      filter_upwards [Ioo_mem_nhdsGT hab] with s hs
      have hs_piece : s ∈ G.pieceSet k := by
        rw [G.pieceSet_of_ne_zero hk]; exact ⟨hs.1, hs.2.le⟩
      exact h s (G.pieceSet_subset_Icc k hs_piece)
    · have ht_piece : t ∈ G.pieceSet k := by
        rw [G.pieceSet_of_ne_zero hk]; exact ⟨hat, ht.2⟩
      rw [y.pieceExt_eq_of_mem_pieceSet k ht_piece]
      exact h t (G.pieceSet_subset_Icc k ht_piece)

end NormedGroup

section NormedSpace

variable {G : ImpulsiveGrid} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The canonical linear map embedding `PiecewiseContOn G X` into the product of `C(I_k, X)`
spaces over the `m + 1` subintervals. -/
@[expose] def toPieceProdLM :
    PiecewiseContOn G X →ₗ[ℝ]
      (∀ k : Fin (G.numImpulses + 1), C(Icc (G.node k.castSucc) (G.node k.succ), X)) where
  toFun y k := y.toPieceCont k
  map_add' y₁ y₂ := by
    ext k ⟨t, ht⟩
    change (y₁ + y₂).pieceExt k t = y₁.pieceExt k t + y₂.pieceExt k t
    by_cases hk : k = 0
    · simp [pieceExt, hk]
    · rcases eq_or_lt_of_le ht.1 with rfl | hat
      · simp only [pieceExt, hk, ↓reduceDIte, ↓reduceIte]
        have h1 := Classical.choose_spec ((y₁ + y₂).exists_rightLim k hk)
        have h2 := (Classical.choose_spec (y₁.exists_rightLim k hk)).add
          (Classical.choose_spec (y₂.exists_rightLim k hk))
        exact tendsto_nhds_unique h1 h2
      · simp [pieceExt, hk, hat.ne']
  map_smul' c y := by
    ext k ⟨t, ht⟩
    change (c • y).pieceExt k t = c • y.pieceExt k t
    by_cases hk : k = 0
    · simp [pieceExt, hk]
    · rcases eq_or_lt_of_le ht.1 with rfl | hat
      · simp only [pieceExt, hk, ↓reduceDIte, ↓reduceIte]
        have h1 := Classical.choose_spec ((c • y).exists_rightLim k hk)
        have h2 := (Classical.choose_spec (y.exists_rightLim k hk)).const_smul c
        exact tendsto_nhds_unique h1 h2
      · simp [pieceExt, hk, hat.ne']

lemma toPieceProdLM_injective : Function.Injective (@toPieceProdLM G X _ _) := by
  intro y₁ y₂ h
  refine ext_Icc fun t ht ↦ ?_
  obtain ⟨k, hk, -⟩ := G.existsUnique_mem_pieceSet ht
  have ht_icc : t ∈ Icc (G.node k.castSucc) (G.node k.succ) := by
    by_cases hk0 : k = 0
    · subst hk0; rw [G.pieceSet_zero] at hk; exact hk
    · rw [G.pieceSet_of_ne_zero hk0] at hk; exact ⟨hk.1.le, hk.2⟩
  have hval := congrArg (fun f ↦ (f k ⟨t, ht_icc⟩ : X)) h
  change y₁.pieceExt k t = y₂.pieceExt k t at hval
  rwa [y₁.pieceExt_eq_of_mem_pieceSet k hk, y₂.pieceExt_eq_of_mem_pieceSet k hk] at hval

instance instNormedAddCommGroup : NormedAddCommGroup (PiecewiseContOn G X) :=
  NormedAddCommGroup.induced (PiecewiseContOn G X)
    (∀ k : Fin (G.numImpulses + 1), C(Icc (G.node k.castSucc) (G.node k.succ), X))
    toPieceProdLM toPieceProdLM_injective

instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X] :
    NormedSpace 𝕜 (PiecewiseContOn G X) where
  norm_smul_le c y := by
    change ‖fun k : Fin (G.numImpulses + 1) ↦ (c • y).toPieceCont k‖ ≤
      ‖c‖ * ‖fun k : Fin (G.numImpulses + 1) ↦ y.toPieceCont k‖
    have h : (fun k : Fin (G.numImpulses + 1) ↦ (c • y).toPieceCont k) =
        c • (fun k : Fin (G.numImpulses + 1) ↦ y.toPieceCont k) := by
      ext k ⟨t, ht⟩
      change (c • y).pieceExt k t = c • y.pieceExt k t
      by_cases hk : k = 0
      · simp [pieceExt, hk]
      · rcases eq_or_lt_of_le ht.1 with rfl | hat
        · simp only [pieceExt, hk, ↓reduceDIte, ↓reduceIte]
          have h1 := Classical.choose_spec ((c • y).exists_rightLim k hk)
          have h2 := (Classical.choose_spec (y.exists_rightLim k hk)).const_smul c
          exact tendsto_nhds_unique h1 h2
        · simp [pieceExt, hk, hat.ne']
    rw [h]
    exact norm_smul_le c _

/-- Clamp a real `t` into the closed interval `[G.node k.castSucc, G.node k.succ]`. -/
def clampToPiece (G : ImpulsiveGrid) (k : Fin (G.numImpulses + 1)) (t : ℝ) :
    Icc (G.node k.castSucc) (G.node k.succ) :=
  ⟨max (G.node k.castSucc) (min t (G.node k.succ)),
    ⟨le_max_left _ _, max_le (G.node_strictMono.monotone (Fin.castSucc_le_succ k))
      (min_le_right _ _)⟩⟩

lemma clampToPiece_of_mem (G : ImpulsiveGrid) (k : Fin (G.numImpulses + 1))
    {t : ℝ} (ht : t ∈ Icc (G.node k.castSucc) (G.node k.succ)) :
    clampToPiece G k t = ⟨t, ht⟩ := by
  ext
  change max (G.node k.castSucc) (min t (G.node k.succ)) = t
  rw [min_eq_left ht.2, max_eq_right ht.1]

/-- The gluing inverse sending a family of continuous functions on the `m + 1` closed subintervals
to a left-continuous function in `PiecewiseContOn G X`. -/
def ofPieceProd
    (f : ∀ k : Fin (G.numImpulses + 1), C(Icc (G.node k.castSucc) (G.node k.succ), X)) :
    PiecewiseContOn G X where
  toFun t := if t ∈ Icc 0 G.omega then f (G.pieceIdx t) (clampToPiece G (G.pieceIdx t) t) else 0
  eq_zero_of_notMem t ht := by simp [ht]
  continuousOn_piece k := by
    have hcont_clamp : Continuous (clampToPiece G k) :=
      (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
    refine ((f k).continuous.comp hcont_clamp).continuousOn.congr fun t ht ↦ ?_
    dsimp only [Function.comp_apply]
    simp only [G.pieceSet_subset_Icc k ht, ↓reduceIte]
    rw [G.pieceIdx_eq_of_mem_pieceSet k ht]
  exists_rightLim k hk := by
    set a := G.node k.castSucc
    set b := G.node k.succ
    have hab : a < b := G.node_strictMono (Fin.castSucc_lt_succ (i := k))
    have ha_icc : a ∈ Icc a b := left_mem_Icc.mpr hab.le
    refine ⟨f k ⟨a, ha_icc⟩, ?_⟩
    have hcont_clamp : Continuous (clampToPiece G k) :=
      (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
    have hclamp_a : clampToPiece G k a = ⟨a, ha_icc⟩ := clampToPiece_of_mem G k ha_icc
    have hlim : Tendsto (fun t ↦ f k (clampToPiece G k t)) (𝓝[>] a) (𝓝 (f k ⟨a, ha_icc⟩)) := by
      rw [← hclamp_a]
      exact ((f k).continuous.comp hcont_clamp).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hab] with t ht
    have ht_piece : t ∈ G.pieceSet k := by
      rw [G.pieceSet_of_ne_zero hk]; exact ⟨ht.1, ht.2.le⟩
    simp only [G.pieceSet_subset_Icc k ht_piece, ↓reduceIte]
    rw [G.pieceIdx_eq_of_mem_pieceSet k ht_piece]

lemma toPieceProdLM_ofPieceProd
    (f : ∀ k : Fin (G.numImpulses + 1), C(Icc (G.node k.castSucc) (G.node k.succ), X)) :
    toPieceProdLM (ofPieceProd f) = f := by
  ext k ⟨t, ht⟩
  change (ofPieceProd f).pieceExt k t = f k ⟨t, ht⟩
  set a := G.node k.castSucc
  set b := G.node k.succ
  have hab : a < b := G.node_strictMono (Fin.castSucc_lt_succ (i := k))
  by_cases hk : k = 0
  · subst hk
    have ht_piece : t ∈ G.pieceSet 0 := by rw [G.pieceSet_zero]; exact ht
    rw [(ofPieceProd f).pieceExt_eq_of_mem_pieceSet 0 ht_piece]
    change (if t ∈ Icc 0 G.omega then f (G.pieceIdx t) (clampToPiece G (G.pieceIdx t) t) else 0) =
      f 0 ⟨t, ht⟩
    simp only [G.pieceSet_subset_Icc 0 ht_piece, ↓reduceIte]
    rw [G.pieceIdx_eq_of_mem_pieceSet 0 ht_piece, clampToPiece_of_mem G 0 ht]
  · rcases eq_or_lt_of_le ht.1 with rfl | hat
    · simp only [pieceExt, hk, ↓reduceDIte, a, ↓reduceIte]
      have h1 := Classical.choose_spec ((ofPieceProd f).exists_rightLim k hk)
      have hcont_clamp : Continuous (clampToPiece G k) :=
        (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
      have hclamp_a : clampToPiece G k a = ⟨a, ht⟩ := clampToPiece_of_mem G k ht
      have h2 : Tendsto (ofPieceProd f) (𝓝[>] a) (𝓝 (f k ⟨a, ht⟩)) := by
        have hlim : Tendsto (fun s ↦ f k (clampToPiece G k s)) (𝓝[>] a) (𝓝 (f k ⟨a, ht⟩)) := by
          rw [← hclamp_a]
          exact ((f k).continuous.comp hcont_clamp).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        refine hlim.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hab] with s hs
        have hs_piece : s ∈ G.pieceSet k := by
          rw [G.pieceSet_of_ne_zero hk]; exact ⟨hs.1, hs.2.le⟩
        change f k (clampToPiece G k s) =
          if s ∈ Icc 0 G.omega then f (G.pieceIdx s) (clampToPiece G (G.pieceIdx s) s) else 0
        simp only [G.pieceSet_subset_Icc k hs_piece, ↓reduceIte]
        rw [G.pieceIdx_eq_of_mem_pieceSet k hs_piece]
      exact tendsto_nhds_unique h1 h2
    · have ht_piece : t ∈ G.pieceSet k := by
        rw [G.pieceSet_of_ne_zero hk]; exact ⟨hat, ht.2⟩
      rw [(ofPieceProd f).pieceExt_eq_of_mem_pieceSet k ht_piece]
      change (if t ∈ Icc 0 G.omega then f (G.pieceIdx t) (clampToPiece G (G.pieceIdx t) t) else 0) =
        f k ⟨t, ht⟩
      simp only [G.pieceSet_subset_Icc k ht_piece, ↓reduceIte]
      rw [G.pieceIdx_eq_of_mem_pieceSet k ht_piece, clampToPiece_of_mem G k ht]

/-- Isometric linear equivalence between `PiecewiseContOn G X` and the finite product of
`C([G.node k.castSucc, G.node k.succ], X)` spaces. -/
def toPieceProd :
    PiecewiseContOn G X ≃ₗᵢ[ℝ]
      (∀ k : Fin (G.numImpulses + 1), C(Icc (G.node k.castSucc) (G.node k.succ), X)) where
  toLinearEquiv :=
    { toPieceProdLM with
      invFun := ofPieceProd
      left_inv := fun _ ↦ toPieceProdLM_injective (toPieceProdLM_ofPieceProd _)
      right_inv := toPieceProdLM_ofPieceProd }
  norm_map' _ := rfl

instance instCompleteSpace [CompleteSpace X] : CompleteSpace (PiecewiseContOn G X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete
    (toPieceProd.isometry.uniformContinuous.comp_cauchySeq hu)
  refine ⟨toPieceProd.symm f, ?_⟩
  have hcont := (toPieceProd.symm.continuous.tendsto f).comp hf
  have hfun : (toPieceProd.symm ∘ (toPieceProd ∘ u)) = u := by
    funext n; exact toPieceProd.symm_apply_apply (u n)
  rwa [hfun] at hcont

/-- Piecewise Arzelà–Ascoli compactness criterion on `PiecewiseContOn G X`: if `S` is uniformly
bounded in norm and for each `k` the restrictions `{y.toPieceCont k | y ∈ S}` are equicontinuous
on `[G.node k.castSucc, G.node k.succ]`, then `closure S` is compact in `PiecewiseContOn G X`
whenever `X` is a finite-dimensional real normed space. -/
theorem isCompact_closure_of_piecewise_equicontinuous [FiniteDimensional ℝ X]
    {S : Set (PiecewiseContOn G X)} {R : ℝ} (hbdd : ∀ y ∈ S, ‖y‖ ≤ R)
    (hequi : ∀ k : Fin (G.numImpulses + 1),
      Equicontinuous (fun y : S ↦ (y.1.toPieceCont k :
        Icc (G.node k.castSucc) (G.node k.succ) → X))) :
    IsCompact (closure S) := by
  have hK : IsCompact (Metric.closedBall (0 : X) R) := isCompact_closedBall 0 R
  let S_k : ∀ k : Fin (G.numImpulses + 1),
      Set (C(Icc (G.node k.castSucc) (G.node k.succ), X)) :=
    fun k ↦ (fun y : PiecewiseContOn G X ↦ y.toPieceCont k) '' S
  have hcomp_prod : IsCompact (closure (toPieceProd '' S)) := by
    refine IsCompact.of_isClosed_subset (s := Set.univ.pi fun k ↦ closure (S_k k))
      (isCompact_univ_pi fun k ↦ ?_) isClosed_closure
      (closure_minimal ?_ (isClosed_set_pi fun _ _ ↦ isClosed_closure))
    · let emb : C(Icc (G.node k.castSucc) (G.node k.succ), X) →
          BoundedContinuousFunction (Icc (G.node k.castSucc) (G.node k.succ)) X :=
        fun f ↦ ⟨f, by
          obtain ⟨C, hC⟩ := (isCompact_range f.continuous).isBounded.exists_pos_norm_le
          exact ⟨2 * C, fun x y ↦ by
            calc dist (f x) (f y) ≤ ‖f x‖ + ‖f y‖ := dist_le_norm_add_norm _ _
              _ ≤ C + C := add_le_add (hC.2 _ ⟨x, rfl⟩) (hC.2 _ ⟨y, rfl⟩)
              _ = 2 * C := by ring⟩⟩
      have hemb_isom : Isometry emb := by
        intro f g
        rw [edist_dist, edist_dist]
        congr 1
      let A_k : Set (BoundedContinuousFunction (Icc (G.node k.castSucc) (G.node k.succ)) X) :=
        emb '' S_k k
      have haa : IsCompact (closure A_k) := by
        refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : X) R) hK A_k ?_ ?_
        · intro f x hf
          obtain ⟨g, hg, heq_f⟩ := hf
          obtain ⟨y, hy, rfl⟩ := hg
          rw [← heq_f, Metric.mem_closedBall, dist_zero_right]
          exact (y.norm_pieceExt_le_sup k x.2).trans
            ((norm_le_pi_norm (fun j ↦ y.toPieceCont j) k).trans (hbdd y hy))
        · let φ : A_k → S := fun f ↦
            ⟨Classical.choose (Classical.choose_spec f.2).1,
              (Classical.choose_spec (Classical.choose_spec f.2).1).1⟩
          have hφ_eq : ∀ f : A_k,
              (f.1 : Icc (G.node k.castSucc) (G.node k.succ) → X) =
                ((φ f).1.toPieceCont k :
                  Icc (G.node k.castSucc) (G.node k.succ) → X) := by
            intro f
            have hg : emb (Classical.choose f.2) = f.1 := (Classical.choose_spec f.2).2
            have hy : (φ f).1.toPieceCont k = Classical.choose f.2 :=
              (Classical.choose_spec (Classical.choose_spec f.2).1).2
            ext t
            have h1 := congrArg (fun h ↦ h t) hg
            have h2 := congrArg (fun h ↦ h t) hy
            exact h1.symm.trans h2.symm
          have heq_fn :
              (fun f : A_k ↦ (f.1 : Icc (G.node k.castSucc) (G.node k.succ) → X)) =
                (fun y : S ↦ (y.1.toPieceCont k :
                  Icc (G.node k.castSucc) (G.node k.succ) → X)) ∘ φ :=
            funext hφ_eq
          rw [heq_fn]
          exact (hequi k).comp φ
      have hpre : emb ⁻¹' closure A_k = closure (S_k k) :=
        (hemb_isom.isClosedEmbedding.isInducing.closure_eq_preimage_closure_image (S_k k)).symm
      rw [← hpre]
      exact hemb_isom.isClosedEmbedding.isCompact_preimage haa
    · rintro _ ⟨y, hy, rfl⟩ k _
      exact subset_closure ⟨y, hy, rfl⟩
  have himg : (toPieceProd.toHomeomorph '' closure S) = closure (toPieceProd '' S) :=
    toPieceProd.toHomeomorph.image_closure S
  rw [← himg] at hcomp_prod
  exact toPieceProd.toHomeomorph.isCompact_image.mp hcomp_prod

end NormedSpace

end PiecewiseContOn

/-! ### 3. $(\omega, \rho)$-Periodic Functions and Periodic Extension -/

/-- A function $y : [0, \infty) \to X$ is $(\omega, \rho)$-periodic if
$y(t + \omega) = \rho(y(t))$ for all $t \ge 0$. -/
@[expose] def IsOmegaRhoPeriodic {X : Type*} (ω : ℝ) (ρ : X → X) (y : ℝ → X) : Prop :=
  ∀ t : ℝ, 0 ≤ t → y (t + ω) = ρ (y t)

lemma isOmegaRhoPeriodic_iff {X : Type*} (ω : ℝ) (ρ : X → X) (y : ℝ → X) :
    IsOmegaRhoPeriodic ω ρ y ↔ ∀ t : ℝ, 0 ≤ t → y (t + ω) = ρ (y t) :=
  Iff.rfl

/-- A function $y : \mathbb{R} \to X$ is piecewise continuous on $[0, \infty)$ with respect to the
periodic grid `G` if on every period $[n \omega, (n + 1) \omega]$ its shifted restriction agrees
with an element of `PiecewiseContOn G X`. -/
@[expose] def IsPiecewiseContHalfLine {X : Type*} [TopologicalSpace X] [Zero X]
    (G : ImpulsiveGrid) (y : ℝ → X) : Prop :=
  ∀ n : ℕ, ∃ z : PiecewiseContOn G X, ∀ t ∈ Icc 0 G.omega, y (t + (n : ℝ) * G.omega) = z t

/-- The set $\Phi_{\omega, \rho}$ of piecewise continuous $(\omega, \rho)$-periodic functions on
$[0, \infty)$. -/
@[expose] def PhiOmegaRho {X : Type*} [TopologicalSpace X] [Zero X]
    (G : ImpulsiveGrid) (ρ : X → X) : Set (ℝ → X) :=
  {y | IsPiecewiseContHalfLine G y ∧ IsOmegaRhoPeriodic G.omega ρ y}

/-- Periodic extension of $y \in \mathcal{PC}([0, \omega] : X)$ to $[0, \infty)$ via
$\tilde{y}(t) = \rho^n(y(t - n \omega))$ for $t \in (n \omega, (n + 1) \omega]$ (and $t = 0$ for
$n = 0$). When $y(\omega) = \rho(y(0))$, this yields an element of $\Phi_{\omega, \rho}$ without
artificial jumps at $n \omega$. -/
@[expose] def periodicExtend {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (G : ImpulsiveGrid) (ρ : X ≃L[ℂ] X) (y : PiecewiseContOn G X) (t : ℝ) : X :=
  if t < 0 then 0
  else if t ≤ G.omega then y t
  else
    let n := Nat.ceil (t / G.omega) - 1
    (ρ ^ n) (y (t - (n : ℝ) * G.omega))

lemma periodicExtend_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (G : ImpulsiveGrid) (ρ : X ≃L[ℂ] X) (y : PiecewiseContOn G X) (t : ℝ) :
    periodicExtend G ρ y t =
      if t < 0 then 0
      else if t ≤ G.omega then y t
      else
        let n := Nat.ceil (t / G.omega) - 1
        (ρ ^ n) (y (t - (n : ℝ) * G.omega)) :=
  by rfl

lemma periodicExtend_of_mem_Icc {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (G : ImpulsiveGrid) (ρ : X ≃L[ℂ] X) (y : PiecewiseContOn G X)
    {t : ℝ} (ht : t ∈ Icc 0 G.omega) :
    periodicExtend G ρ y t = y t := by
  change (if t < 0 then 0 else if t ≤ G.omega then y t else _) = y t
  simp [not_lt_of_ge ht.1, ht.2]

lemma periodicExtend_add_omega {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (G : ImpulsiveGrid) (ρ : X ≃L[ℂ] X) (y : PiecewiseContOn G X)
    (hend : y G.omega = ρ (y 0)) {t : ℝ} (ht : 0 ≤ t) :
    periodicExtend G ρ y (t + G.omega) = ρ (periodicExtend G ρ y t) := by
  have hω := G.omega_pos
  have hnotneg1 : ¬ (t + G.omega < 0) := not_lt_of_ge (add_nonneg ht hω.le)
  have hceil_add : Nat.ceil ((t + G.omega) / G.omega) = Nat.ceil (t / G.omega) + 1 := by
    rw [add_div, div_self hω.ne', Nat.ceil_add_one (div_nonneg ht hω.le)]
  rcases lt_or_eq_of_le ht with ht_pos | ht0
  · have hgt1 : ¬ (t + G.omega ≤ G.omega) := not_le_of_gt (lt_add_of_pos_left G.omega ht_pos)
    by_cases htle : t ≤ G.omega
    · rw [periodicExtend_of_mem_Icc G ρ y ⟨ht, htle⟩]
      simp only [periodicExtend, hnotneg1, hgt1, ↓reduceIte, hceil_add]
      have hceil_pos : 1 ≤ Nat.ceil (t / G.omega) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos ht_pos hω)).ne'
      have hceil_le : Nat.ceil (t / G.omega) ≤ 1 :=
        Nat.ceil_le.mpr (by rw [Nat.cast_one]; exact (div_le_one hω).mpr htle)
      have hceil_eq : Nat.ceil (t / G.omega) = 1 := le_antisymm hceil_le hceil_pos
      rw [hceil_eq, Nat.add_sub_cancel, Nat.cast_one, one_mul, add_sub_cancel_right, pow_one]
    · push Not at htle
      have hnotneg0 : ¬ (t < 0) := not_lt_of_ge ht
      have hgt0 : ¬ (t ≤ G.omega) := not_le_of_gt htle
      simp only [periodicExtend, hnotneg1, hgt1, hnotneg0, hgt0, ↓reduceIte, hceil_add]
      have hceil_gt : 1 < Nat.ceil (t / G.omega) :=
        Nat.lt_ceil.mpr (by rw [Nat.cast_one]; exact (one_lt_div hω).mpr htle)
      set k := Nat.ceil (t / G.omega) - 1
      have hk_eq : Nat.ceil (t / G.omega) = k + 1 := (Nat.sub_eq_iff_eq_add (by omega)).mp rfl
      have hsub_eq : t + G.omega - ((Nat.ceil (t / G.omega) : ℕ) : ℝ) * G.omega =
          t - (k : ℝ) * G.omega := by
        rw [hk_eq, Nat.cast_add, Nat.cast_one]
        ring
      rw [Nat.add_sub_cancel, hsub_eq, hk_eq, pow_succ']
      rfl
  · subst ht0
    rw [zero_add, periodicExtend_of_mem_Icc G ρ y ⟨hω.le, le_rfl⟩,
      periodicExtend_of_mem_Icc G ρ y ⟨le_rfl, hω.le⟩]
    exact hend

lemma periodicExtend_mem_phiOmegaRho {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (G : ImpulsiveGrid) (ρ : X ≃L[ℂ] X) (y : PiecewiseContOn G X)
    (hend : y G.omega = ρ (y 0)) :
    periodicExtend G ρ y ∈ PhiOmegaRho G ρ := by
  refine ⟨fun n ↦ ?_, fun t ht ↦ periodicExtend_add_omega G ρ y hend ht⟩
  induction n with
  | zero =>
    refine ⟨y, fun t ht ↦ ?_⟩
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact periodicExtend_of_mem_Icc G ρ y ht
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    let ρz : PiecewiseContOn G X :=
      { toFun := fun t ↦ ρ (z t)
        eq_zero_of_notMem := fun t ht ↦ by rw [z.apply_eq_zero_of_notMem ht, map_zero]
        continuousOn_piece := fun k ↦ ρ.continuous.comp_continuousOn (z.continuousOn_piece k)
        exists_rightLim := fun k hk ↦ by
          obtain ⟨L, hL⟩ := z.exists_rightLim k hk
          exact ⟨ρ L, (ρ.continuous.tendsto L).comp hL⟩ }
    refine ⟨ρz, fun t ht ↦ ?_⟩
    have hshift : t + ((n + 1 : ℕ) : ℝ) * G.omega = (t + (n : ℝ) * G.omega) + G.omega := by
      push_cast; ring
    have hnn : 0 ≤ t + (n : ℝ) * G.omega :=
      add_nonneg ht.1 (mul_nonneg (Nat.cast_nonneg n) G.omega_pos.le)
    rw [hshift, periodicExtend_add_omega G ρ y hend hnn, hz t ht]
    rfl

/-! ### 4. Impulsive Evolution Operator and Green's Function $H(t, \tau)$ -/

section GreenKernel

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Ordered product $\overrightarrow{\prod}_{P(i)} (E + B_i)$ in `X →L[ℝ] X` (applying smaller
impulse indices first). -/
@[expose] def impulseProd (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X)
    (P : Fin G.numImpulses → Prop) [DecidablePred P] : X →L[ℝ] X :=
  ((List.finRange G.numImpulses).reverse.filter (fun i ↦ decide (P i))).foldl
    (fun acc i ↦ acc.comp (ContinuousLinearMap.id ℝ X + (B i).restrictScalars ℝ))
    (ContinuousLinearMap.id ℝ X)

lemma impulseProd_def (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X)
    (P : Fin G.numImpulses → Prop) [DecidablePred P] :
    impulseProd G B P =
      ((List.finRange G.numImpulses).reverse.filter (fun i ↦ decide (P i))).foldl
        (fun acc i ↦ acc.comp (ContinuousLinearMap.id ℝ X + (B i).restrictScalars ℝ))
        (ContinuousLinearMap.id ℝ X) :=
  by rfl

/-- Uniform upper bound $P_{\max} = \prod_{i=0}^{m-1} \max\{\|E + B_i\|, 1\}$ bounding the
operator norm of every subproduct `impulseProd G B P`. -/
@[expose] def impulseProdBound (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) : ℝ :=
  ∏ i : Fin G.numImpulses, max ‖ContinuousLinearMap.id ℝ X + (B i).restrictScalars ℝ‖ 1

lemma impulseProdBound_def (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) :
    impulseProdBound G B =
      ∏ i : Fin G.numImpulses, max ‖ContinuousLinearMap.id ℝ X + (B i).restrictScalars ℝ‖ 1 :=
  by rfl

lemma one_le_impulseProdBound (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) :
    1 ≤ impulseProdBound G B := by
  unfold impulseProdBound
  induction (Finset.univ : Finset (Fin G.numImpulses)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (le_max_right _ _) ih

/-- The monodromy operator $R_\omega = \rho - T(\omega) \prod_{k=1}^m (E + B_k)$ in `X →L[ℝ] X`. -/
@[expose] def monodromyOp (G : ImpulsiveGrid) (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (ρ : X ≃L[ℂ] X) : X →L[ℝ] X :=
  ρ.toContinuousLinearMap.restrictScalars ℝ -
    (S.realOperator G.omega).comp (impulseProd G B (fun _ ↦ True))

lemma monodromyOp_def (G : ImpulsiveGrid) (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (ρ : X ≃L[ℂ] X) :
    monodromyOp G S B ρ =
      ρ.toContinuousLinearMap.restrictScalars ℝ -
        (S.realOperator G.omega).comp (impulseProd G B (fun _ ↦ True)) :=
  by rfl

lemma monodromyOp_apply (G : ImpulsiveGrid) (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (ρ : X ≃L[ℂ] X) (x : X) :
    monodromyOp G S B ρ x =
      ρ x - S.realOperator G.omega (impulseProd G B (fun _ ↦ True) x) :=
  by rfl

/-- Green's function $H(t, \tau)$ for the $(\omega, \rho)$-periodic linear impulsive problem
(Lemma 2.3, `main.tex`). -/
@[expose] def greenKernel (G : ImpulsiveGrid) (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    (t τ : ℝ) : X →L[ℝ] X :=
  if τ < t then
    ((S.realOperator t).comp ((impulseProd G B (fun i ↦ G.tau i < t)).comp
      (Rinv.comp ((S.realOperator (G.omega - t)).comp
        (impulseProd G B (fun i ↦ t ≤ G.tau i))))) + ContinuousLinearMap.id ℝ X).comp
      ((S.realOperator (t - τ)).comp (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t)))
  else
    (S.realOperator t).comp ((impulseProd G B (fun i ↦ G.tau i < t)).comp
      (Rinv.comp ((S.realOperator (G.omega - τ)).comp
        (impulseProd G B (fun i ↦ τ < G.tau i)))))

lemma greenKernel_def (G : ImpulsiveGrid) (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X) (t τ : ℝ) :
    greenKernel G S B Rinv t τ =
      if τ < t then
        ((S.realOperator t).comp ((impulseProd G B (fun i ↦ G.tau i < t)).comp
          (Rinv.comp ((S.realOperator (G.omega - t)).comp
            (impulseProd G B (fun i ↦ t ≤ G.tau i))))) + ContinuousLinearMap.id ℝ X).comp
          ((S.realOperator (t - τ)).comp (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t)))
      else
        (S.realOperator t).comp ((impulseProd G B (fun i ↦ G.tau i < t)).comp
          (Rinv.comp ((S.realOperator (G.omega - τ)).comp
            (impulseProd G B (fun i ↦ τ < G.tau i))))) :=
  by rfl

/-- Simplified Green's function $H(t, \tau)$ when $R_\omega^{-1}$ commutes with $T(t)$
(Lemma 2.4, lines 319–324). -/
@[expose]
def greenKernelComm (G : ImpulsiveGrid) (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (ρ : X ≃L[ℂ] X) (Rinv : X →L[ℝ] X)
    (t τ : ℝ) : X →L[ℝ] X :=
  if τ < t then
    (ρ.toContinuousLinearMap.restrictScalars ℝ).comp
      (Rinv.comp ((S.realOperator (t - τ)).comp
        (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t))))
  else
    (S.realOperator (t + G.omega - τ)).comp
      ((impulseProd G B (fun i ↦ G.tau i < t)).comp
        ((impulseProd G B (fun i ↦ τ < G.tau i)).comp Rinv))

lemma greenKernelComm_def (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (ρ : X ≃L[ℂ] X) (Rinv : X →L[ℝ] X) (t τ : ℝ) :
    greenKernelComm G S B ρ Rinv t τ =
      if τ < t then
        (ρ.toContinuousLinearMap.restrictScalars ℝ).comp
          (Rinv.comp ((S.realOperator (t - τ)).comp
            (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t))))
      else
        (S.realOperator (t + G.omega - τ)).comp
          ((impulseProd G B (fun i ↦ G.tau i < t)).comp
            ((impulseProd G B (fun i ↦ τ < G.tau i)).comp Rinv)) :=
  by rfl

/-- Bound constant $C_1$ from Lemma 2.5 (`main.tex`, lines 368–376). -/
@[expose] def boundC1 (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    (d : Fin G.numImpulses → X) (M γ : ℝ) : ℝ :=
  if 0 < γ then
    M * (impulseProdBound G B) ^ 2 * max (Real.exp (2 * γ * G.omega)) 1 *
      (M * ‖Rinv‖ + 1) * ∑ i : Fin G.numImpulses, Real.exp (γ * (G.omega - G.tau i)) * ‖d i‖
  else
    M * (impulseProdBound G B) ^ 2 * (M * ‖Rinv‖ + 1) * ∑ i : Fin G.numImpulses, ‖d i‖

lemma boundC1_def (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    (d : Fin G.numImpulses → X) (M γ : ℝ) :
    boundC1 G B Rinv d M γ =
      if 0 < γ then
        M * (impulseProdBound G B) ^ 2 * max (Real.exp (2 * γ * G.omega)) 1 *
          (M * ‖Rinv‖ + 1) * ∑ i : Fin G.numImpulses, Real.exp (γ * (G.omega - G.tau i)) * ‖d i‖
      else
        M * (impulseProdBound G B) ^ 2 * (M * ‖Rinv‖ + 1) * ∑ i : Fin G.numImpulses, ‖d i‖ :=
  by rfl

/-- Sharper bound constant $C'_1$ from Lemma 2.6 (`main.tex`, lines 434–442). -/
@[expose] def boundC1' (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) (ρ : X ≃L[ℂ] X)
    (Rinv : X →L[ℝ] X) (d : Fin G.numImpulses → X) (M γ : ℝ) : ℝ :=
  if 0 < γ then
    M * ‖Rinv‖ * impulseProdBound G B * max ‖(ρ : X →L[ℂ] X)‖ (Real.exp (γ * G.omega)) *
      ∑ i : Fin G.numImpulses, Real.exp (γ * (G.omega - G.tau i)) * ‖d i‖
  else
    M * ‖Rinv‖ * impulseProdBound G B * max ‖(ρ : X →L[ℂ] X)‖ 1 *
      ∑ i : Fin G.numImpulses, ‖d i‖

lemma boundC1'_def (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) (ρ : X ≃L[ℂ] X)
    (Rinv : X →L[ℝ] X) (d : Fin G.numImpulses → X) (M γ : ℝ) :
    boundC1' G B ρ Rinv d M γ =
      if 0 < γ then
        M * ‖Rinv‖ * impulseProdBound G B * max ‖(ρ : X →L[ℂ] X)‖ (Real.exp (γ * G.omega)) *
          ∑ i : Fin G.numImpulses, Real.exp (γ * (G.omega - G.tau i)) * ‖d i‖
      else
        M * ‖Rinv‖ * impulseProdBound G B * max ‖(ρ : X →L[ℂ] X)‖ 1 *
          ∑ i : Fin G.numImpulses, ‖d i‖ :=
  by rfl

/-- Bound constant $C_2$ from Lemma 2.7 (`main.tex`, lines 479–487). -/
@[expose] def boundC2 (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    (M γ : ℝ) : ℝ :=
  if γ ≠ 0 then
    (M * (impulseProdBound G B) ^ 2 * ‖Rinv‖ * max (Real.exp (γ * G.omega)) 1 +
      impulseProdBound G B) * M * ((Real.exp (γ * G.omega) - 1) / γ)
  else
    (M * (impulseProdBound G B) ^ 2 * ‖Rinv‖ + impulseProdBound G B) * M * G.omega

lemma boundC2_def (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    (M γ : ℝ) :
    boundC2 G B Rinv M γ =
      if γ ≠ 0 then
        (M * (impulseProdBound G B) ^ 2 * ‖Rinv‖ * max (Real.exp (γ * G.omega)) 1 +
          impulseProdBound G B) * M * ((Real.exp (γ * G.omega) - 1) / γ)
      else
        (M * (impulseProdBound G B) ^ 2 * ‖Rinv‖ + impulseProdBound G B) * M * G.omega :=
  by rfl

/-- Sharper bound constant $C'_2$ from Lemma 2.8 (`main.tex`, lines 533–539). -/
@[expose] def boundC2' (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) (ρ : X ≃L[ℂ] X)
    (Rinv : X →L[ℝ] X) (M γ : ℝ) : ℝ :=
  if γ ≠ 0 then
    M * ‖Rinv‖ * impulseProdBound G B * max ‖(ρ : X →L[ℂ] X)‖ 1 *
      ((Real.exp (γ * G.omega) - 1) / γ)
  else
    M * ‖Rinv‖ * impulseProdBound G B * max ‖(ρ : X →L[ℂ] X)‖ 1 * G.omega

lemma boundC2'_def (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) (ρ : X ≃L[ℂ] X)
    (Rinv : X →L[ℝ] X) (M γ : ℝ) :
    boundC2' G B ρ Rinv M γ =
      if γ ≠ 0 then
        M * ‖Rinv‖ * impulseProdBound G B * max ‖(ρ : X →L[ℂ] X)‖ 1 *
          ((Real.exp (γ * G.omega) - 1) / γ)
      else
        M * ‖Rinv‖ * impulseProdBound G B * max ‖(ρ : X →L[ℂ] X)‖ 1 * G.omega :=
  by rfl

/-! ### 5. Solution Predicates for the ODE, Linear Impulsive, and Semilinear Problems -/

/-- A function $y : \mathbb{R} \to X$ is a classical solution on $[0, \infty)$ of the
integro-differential ODE `y'(t) = f(t, y(t), ∫_0^t g(t, s, y(t)) ds)`. -/
@[expose] def IsIntegroDiffOdeSol (f : ℝ → X → X → X) (g : ℝ → ℝ → X → X) (y : ℝ → X) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt y (f t (y t) (∫ s in (0 : ℝ)..t, g t s (y t))) (Ici 0) t

lemma isIntegroDiffOdeSol_iff (f : ℝ → X → X → X) (g : ℝ → ℝ → X → X) (y : ℝ → X) :
    IsIntegroDiffOdeSol f g y ↔
      ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt y (f t (y t) (∫ s in (0 : ℝ)..t, g t s (y t))) (Ici 0) t :=
  Iff.rfl

/-- A function $y : \mathbb{R} \to X$ is a mild solution on $[0, \omega]$ of the nonhomogeneous
linear impulsive evolution problem with initial value $y(0) = y_0$. -/
@[expose] def IsLinearImpulsiveMildSolOn (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (d : Fin G.numImpulses → X)
    (f : ℝ → X) (y : ℝ → X) : Prop :=
  ∀ t ∈ Icc 0 G.omega,
    y t =
      S.realOperator t (impulseProd G B (fun i ↦ G.tau i < t) (y 0)) +
      (∫ τ in (0 : ℝ)..t,
        S.realOperator (t - τ) (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t) (f τ))) +
      ∑ i ∈ Finset.univ.filter (fun i ↦ G.tau i < t),
        S.realOperator (t - G.tau i)
          (impulseProd G B (fun j ↦ G.tau i < G.tau j ∧ G.tau j < t) (d i))

lemma isLinearImpulsiveMildSolOn_iff (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (d : Fin G.numImpulses → X)
    (f : ℝ → X) (y : ℝ → X) :
    IsLinearImpulsiveMildSolOn G S B d f y ↔
      ∀ t ∈ Icc 0 G.omega,
        y t =
          S.realOperator t (impulseProd G B (fun i ↦ G.tau i < t) (y 0)) +
          (∫ τ in (0 : ℝ)..t,
            S.realOperator (t - τ) (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i < t) (f τ))) +
          ∑ i ∈ Finset.univ.filter (fun i ↦ G.tau i < t),
            S.realOperator (t - G.tau i)
              (impulseProd G B (fun j ↦ G.tau i < G.tau j ∧ G.tau j < t) (d i)) :=
  by rfl

/-- Left fold composing a list of continuous linear operators in order. -/
@[expose] def foldOps {ι : Type*} (step : ι → X →L[ℝ] X) (L : List ι) : X →L[ℝ] X :=
  L.foldl (fun acc i ↦ acc.comp (step i)) (ContinuousLinearMap.id ℝ X)

lemma foldOps_def {ι : Type*} (step : ι → X →L[ℝ] X) (L : List ι) :
    foldOps step L = L.foldl (fun acc i ↦ acc.comp (step i)) (ContinuousLinearMap.id ℝ X) := by rfl

/-- Commutativity between the semigroup operators $T(t)$ ($t \ge 0$) and the impulse jump
operators $B_i$ ($i = 1, \dots, m$). -/
abbrev CommutesSemigroupImpulse (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ i : Fin G.numImpulses,
    (S.realOperator t).comp ((B i).restrictScalars ℝ) =
      ((B i).restrictScalars ℝ).comp (S.realOperator t)

/-- Commutativity between the periodicity isomorphism $\rho$ and the semigroup operators $T(t)$
($t \ge 0$). -/
abbrev CommutesSemigroupRho
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (ρ : X ≃L[ℂ] X) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    (ρ.toContinuousLinearMap.restrictScalars ℝ).comp (S.realOperator t) =
      (S.realOperator t).comp (ρ.toContinuousLinearMap.restrictScalars ℝ)

/-- Commutativity between the periodicity isomorphism $\rho$ and the impulse jump operators $B_i$
($i = 1, \dots, m$). -/
abbrev CommutesImpulseRho (G : ImpulsiveGrid)
    (B : Fin G.numImpulses → X →L[ℂ] X) (ρ : X ≃L[ℂ] X) : Prop :=
  ∀ i : Fin G.numImpulses,
    (ρ.toContinuousLinearMap.restrictScalars ℝ).comp ((B i).restrictScalars ℝ) =
      ((B i).restrictScalars ℝ).comp (ρ.toContinuousLinearMap.restrictScalars ℝ)

/-- Periodic impulse jump operator $E + B_{k \bmod m}$ at step $k \in \mathbb{N}$. -/
@[expose] def periodicImpulseOp (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) (k : ℕ) :
    X →L[ℝ] X := if hm : 0 < G.numImpulses then
    ContinuousLinearMap.id ℝ X + (B ⟨k % G.numImpulses, Nat.mod_lt k hm⟩).restrictScalars ℝ
  else ContinuousLinearMap.id ℝ X

lemma periodicImpulseOp_def (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X) (k : ℕ) :
    periodicImpulseOp G B k = if hm : 0 < G.numImpulses then
      ContinuousLinearMap.id ℝ X + (B ⟨k % G.numImpulses, Nat.mod_lt k hm⟩).restrictScalars ℝ
    else ContinuousLinearMap.id ℝ X := by rfl

/-- Periodic impulse jump vector $d_k = \rho^{\lfloor k / m \rfloor} d_{k \bmod m}$. -/
@[expose] def periodicImpulseJump (G : ImpulsiveGrid) (d : Fin G.numImpulses → X) (ρ : X ≃L[ℂ] X)
    (k : ℕ) : X := if hm : 0 < G.numImpulses then
    (ρ ^ (k / G.numImpulses)) (d ⟨k % G.numImpulses, Nat.mod_lt k hm⟩)
  else 0

lemma periodicImpulseJump_def (G : ImpulsiveGrid) (d : Fin G.numImpulses → X) (ρ : X ≃L[ℂ] X)
    (k : ℕ) :
    periodicImpulseJump G d ρ k = if hm : 0 < G.numImpulses then
      (ρ ^ (k / G.numImpulses)) (d ⟨k % G.numImpulses, Nat.mod_lt k hm⟩)
    else 0 := by rfl

/-- Periodic impulse time $\tau_{n m + r} = \tau_r + n \omega$ for $m > 0$. -/
@[expose] def periodicImpulseTime (G : ImpulsiveGrid) (k : ℕ) : ℝ := if hm : 0 < G.numImpulses then
    G.tau ⟨k % G.numImpulses, Nat.mod_lt k hm⟩ + (k / G.numImpulses : ℕ) * G.omega
  else ((k + 1 : ℕ) : ℝ) * G.omega

lemma periodicImpulseTime_def (G : ImpulsiveGrid) (k : ℕ) :
    periodicImpulseTime G k = if hm : 0 < G.numImpulses then
      G.tau ⟨k % G.numImpulses, Nat.mod_lt k hm⟩ + (k / G.numImpulses : ℕ) * G.omega
    else ((k + 1 : ℕ) : ℝ) * G.omega := by rfl

/-- Predicate indicating that `G` has an active periodic impulse at index `k`
strictly before `t`. -/
abbrev hasPeriodicImpulse (G : ImpulsiveGrid) (k : ℕ) (t : ℝ) : Prop :=
  0 < G.numImpulses ∧ periodicImpulseTime G k < t

lemma hasPeriodicImpulse_iff (G : ImpulsiveGrid) (k : ℕ) (t : ℝ) :
    hasPeriodicImpulse G k t ↔ 0 < G.numImpulses ∧ periodicImpulseTime G k < t := by rfl

/-- Upper index bound strictly exceeding all periodic impulse indices before `t`. -/
@[expose] def periodicBoundIdx (G : ImpulsiveGrid) (t : ℝ) : ℕ :=
  (Nat.ceil (t / G.omega) + 1) * (G.numImpulses + 1)

lemma periodicBoundIdx_def (G : ImpulsiveGrid) (t : ℝ) :
    periodicBoundIdx G t = (Nat.ceil (t / G.omega) + 1) * (G.numImpulses + 1) := by rfl

/-- Ordered product of periodic impulse operators over `k < M` satisfying `Q k`. -/
@[expose] def periodicImpulseProd (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X)
    (M : ℕ) (Q : ℕ → Prop) [DecidablePred Q] : X →L[ℝ] X :=
  foldOps (periodicImpulseOp G B) ((List.range M).reverse.filter (fun k ↦ decide (Q k)))

lemma periodicImpulseProd_def (G : ImpulsiveGrid) (B : Fin G.numImpulses → X →L[ℂ] X)
    (M : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    periodicImpulseProd G B M Q =
      foldOps (periodicImpulseOp G B) ((List.range M).reverse.filter (fun k ↦ decide (Q k))) :=
  by rfl

/-- A function $y : \mathbb{R} \to X$ is a mild solution on $[0, \infty)$ of the homogeneous
linear impulsive evolution problem under the periodic grid `G` and `(A2)`. -/
@[expose] def IsHomLinearImpulsiveMildSol (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (B : Fin G.numImpulses → X →L[ℂ] X)
    (d : Fin G.numImpulses → X) (ρ : X ≃L[ℂ] X) (y : ℝ → X) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    y t = S.realOperator t
        (periodicImpulseProd G B (periodicBoundIdx G t) (fun k ↦ hasPeriodicImpulse G k t) (y 0)) +
      ∑ k ∈ (Finset.range (periodicBoundIdx G t)).filter (fun k ↦ hasPeriodicImpulse G k t),
        S.realOperator (t - periodicImpulseTime G k)
          (periodicImpulseProd G B (periodicBoundIdx G t)
            (fun l ↦ hasPeriodicImpulse G k (periodicImpulseTime G l) ∧ hasPeriodicImpulse G l t)
            (periodicImpulseJump G d ρ k))

/-- A function $y : \mathbb{R} \to X$ is a mild solution on $[0, \infty)$ of the nonhomogeneous
linear impulsive evolution problem under the periodic grid `G` and `(A2)`. -/
@[expose] def IsLinearImpulsiveMildSol (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (d : Fin G.numImpulses → X) (ρ : X ≃L[ℂ] X)
    (f : ℝ → X) (y : ℝ → X) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    y t =
      S.realOperator t
        (periodicImpulseProd G B (periodicBoundIdx G t) (fun k ↦ hasPeriodicImpulse G k t) (y 0)) +
      (∫ τ in (0 : ℝ)..t,
        S.realOperator (t - τ)
          (periodicImpulseProd G B (periodicBoundIdx G t)
            (fun l ↦ τ < periodicImpulseTime G l ∧ hasPeriodicImpulse G l t) (f τ))) +
      ∑ k ∈ (Finset.range (periodicBoundIdx G t)).filter (fun k ↦ hasPeriodicImpulse G k t),
        S.realOperator (t - periodicImpulseTime G k)
          (periodicImpulseProd G B (periodicBoundIdx G t)
            (fun l ↦ hasPeriodicImpulse G k (periodicImpulseTime G l) ∧ hasPeriodicImpulse G l t)
            (periodicImpulseJump G d ρ k))

lemma isLinearImpulsiveMildSol_iff (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (d : Fin G.numImpulses → X) (ρ : X ≃L[ℂ] X)
    (f : ℝ → X) (y : ℝ → X) :
    IsLinearImpulsiveMildSol G S B d ρ f y ↔
      ∀ t : ℝ, 0 ≤ t →
        y t =
          S.realOperator t
            (periodicImpulseProd G B (periodicBoundIdx G t)
              (fun k ↦ hasPeriodicImpulse G k t) (y 0)) +
          (∫ τ in (0 : ℝ)..t,
            S.realOperator (t - τ)
              (periodicImpulseProd G B (periodicBoundIdx G t)
                (fun l ↦ τ < periodicImpulseTime G l ∧ hasPeriodicImpulse G l t) (f τ))) +
          ∑ k ∈ (Finset.range (periodicBoundIdx G t)).filter (fun k ↦ hasPeriodicImpulse G k t),
            S.realOperator (t - periodicImpulseTime G k)
              (periodicImpulseProd G B (periodicBoundIdx G t)
                (fun l ↦
                  hasPeriodicImpulse G k (periodicImpulseTime G l) ∧ hasPeriodicImpulse G l t)
                (periodicImpulseJump G d ρ k)) :=
  by rfl

/-- A function $y : \mathbb{R} \to X$ is an $(\omega, \rho)$-periodic mild solution on
$[0, \infty)$ of the abstract semilinear integro-differential impulsive problem
when $y \in \Phi_{\omega, \rho}$ and $y$ satisfies the full half-line mild variation-of-constants
equation on $[0, \infty)$ with forcing
$F_y(\tau) = f(\tau, y(\tau), \int_0^\tau g(\tau, s, y(\tau))\,ds)$. -/
@[expose] def IsSemilinearImpulsiveMildSol (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (d : Fin G.numImpulses → X) (ρ : X ≃L[ℂ] X)
    (f : ℝ → X → X → X) (g : ℝ → ℝ → X → X) (y : ℝ → X) : Prop :=
  y ∈ PhiOmegaRho G ρ ∧
  IsLinearImpulsiveMildSol G S B d ρ
    (fun τ ↦ f τ (y τ) (∫ s in (0 : ℝ)..τ, g τ s (y τ))) y

lemma isSemilinearImpulsiveMildSol_iff (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (d : Fin G.numImpulses → X) (ρ : X ≃L[ℂ] X)
    (f : ℝ → X → X → X) (g : ℝ → ℝ → X → X) (y : ℝ → X) :
    IsSemilinearImpulsiveMildSol G S B d ρ f g y ↔
      y ∈ PhiOmegaRho G ρ ∧
      IsLinearImpulsiveMildSol G S B d ρ
        (fun τ ↦ f τ (y τ) (∫ s in (0 : ℝ)..τ, g τ s (y τ))) y :=
  by rfl

end GreenKernel

end Papers.arxiv_2203_05110

end
