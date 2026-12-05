module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Min-Max Polarization
   for Certain Classes of Sharp Configurations on the Sphere", arXiv:2203.13756,
   https://arxiv.org/abs/2203.13756, DOI: https://doi.org/10.1007/s00365-023-09661-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Finset.Card

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Iterated Rolle Zero-Counting and Convex Secant Bounds

Establishes under standard Lean axioms the real-analytic zero-counting and convexity slope
prerequisites for Hermite interpolation error bounds on $[-1, 1]$:

1. **Iterated Rolle zero-counting on finite sets**: a continuous function vanishing on
   $S \subseteq [a, b]$ has at least $|S| - 1$ distinct zeros of its derivative in $(a, b)$
   (`rolle_step_finset`), retaining prescribed interior double zeros
   (`rolle_first_step_with_double_nodes`), and inductively yielding $|S| - k$ distinct zeros of
   its $(r + k)$-th derivative (`rolle_iterate_finset`).
2. **Hermite node zero-counting**: a function vanishing on strictly ordered Hermite nodes
   $t_0 < \dots < t_m = 1$ in $[-1, 1]$ (with interior derivative zeros and an extra root
   $x \notin \{t_0, \dots, t_m\}$) admits three strictly ordered zeros of its $(2m - 2 + \nu)$-th
   derivative in $(-1, 1)$ (`exists_three_zeros_iteratedDeriv_of_hermite_zeros`).
3. **Convexity secant bounds**: a convex function agreeing with $A u^2 + B u + C$ at three
   ordered points satisfies $A \ge 0$ (and $A > 0$ under strict convexity,
   `three_point_convex_quadratic`), and a continuous function on $[-1, 1]$ convex on $(-1, 1)$ is
   bounded above by its endpoint secant chord (`convexOn_chord_majorant_Icc`).

## Main declarations

* `Papers.arxiv_2203_13756.rolle_step_finset`
* `Papers.arxiv_2203_13756.rolle_iterate_finset`
* `Papers.arxiv_2203_13756.rolle_first_step_with_double_nodes`
* `Papers.arxiv_2203_13756.hermite_node_mem_Icc`
* `Papers.arxiv_2203_13756.hermite_interior_node_mem_Ioo`
* `Papers.arxiv_2203_13756.exists_three_zeros_iteratedDeriv_of_hermite_zeros`
* `Papers.arxiv_2203_13756.three_point_convex_quadratic`
* `Papers.arxiv_2203_13756.convexOn_chord_majorant_Icc`

## Source correspondence

* `main.tex` (`arXiv:2203.13756v1`):
  * Section 3, proof of Lemma 3.1: Rolle zero-counting chain and convexity
    secant inequalities.

## Formalization Notes

None.
-/

public section

open Finset Filter Set
open scoped Topology

namespace Papers.arxiv_2203_13756

/-! ### 1. Iterated Rolle Zero-Counting on Finite Sets -/

private lemma pairwise_lt_of_sort (S : Finset ℝ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup S (· ≤ ·)
  suffices ∀ l : List ℝ, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·) from this _ hle hnd
  intro l
  induction l with
  | nil => intros; exact List.Pairwise.nil
  | cons a l ih =>
    intro h1 h2
    rw [List.pairwise_cons] at h1
    rw [List.nodup_cons] at h2
    rw [List.pairwise_cons]
    exact ⟨fun b hb ↦ lt_of_le_of_ne (h1.1 b hb) (fun hab ↦ h2.1 (hab ▸ hb)), ih h1.2 h2.2⟩

private lemma rolle_chain_aux {τ : ℝ → ℝ} {a b : ℝ} (hcont : ContinuousOn τ (Icc a b)) :
    ∀ (z₀ : ℝ) (zs : List ℝ), (z₀ :: zs).Pairwise (· < ·) →
      (∀ z ∈ z₀ :: zs, z ∈ Icc a b ∧ τ z = 0) →
      ∃ l' : List ℝ, l'.length = zs.length ∧ l'.Pairwise (· < ·) ∧
        ∀ w ∈ l', z₀ < w ∧ w ∈ Ioo a b ∧ deriv τ w = 0 ∧ ∀ z ∈ z₀ :: zs, w ≠ z
  | _, [], _, _ => ⟨[], rfl, List.Pairwise.nil, by simp⟩
  | z₀, z₁ :: zs, hpair, hmem => by
    have hz01 : z₀ < z₁ := (List.pairwise_cons.mp hpair).1 z₁ List.mem_cons_self
    have htail : (z₁ :: zs).Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
    obtain ⟨hz0_Icc, hz0_0⟩ := hmem z₀ List.mem_cons_self
    obtain ⟨hz1_Icc, hz1_0⟩ := hmem z₁ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hsub : Icc z₀ z₁ ⊆ Icc a b := Icc_subset_Icc hz0_Icc.1 hz1_Icc.2
    obtain ⟨w₀, hw₀_Ioo, hw₀_0⟩ :=
      exists_deriv_eq_zero hz01 (hcont.mono hsub) (hz0_0.trans hz1_0.symm)
    obtain ⟨l', hlen', hpair', hmem'⟩ :=
      rolle_chain_aux hcont z₁ zs htail (fun z hz ↦ hmem z (List.mem_cons_of_mem _ hz))
    refine ⟨w₀ :: l', by simp [hlen'], ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨fun w hw ↦ hw₀_Ioo.2.trans (hmem' w hw).1, hpair'⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw_tail
      · refine ⟨hw₀_Ioo.1,
          ⟨lt_of_le_of_lt hz0_Icc.1 hw₀_Ioo.1, lt_of_lt_of_le hw₀_Ioo.2 hz1_Icc.2⟩,
          hw₀_0, fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hw₀_Ioo.1.ne'
        · rcases List.mem_cons.mp hz' with rfl | hz''
          · exact hw₀_Ioo.2.ne
          · have hz1_lt : z₁ < z := (List.pairwise_cons.mp htail).1 z hz''
            exact (hw₀_Ioo.2.trans hz1_lt).ne
      · obtain ⟨hz1_w, hw_Ioo, hw_0, hw_disj⟩ := hmem' w hw_tail
        refine ⟨hz01.trans hz1_w, hw_Ioo, hw_0, fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact (hz01.trans hz1_w).ne'
        · exact hw_disj z hz'

/-- Single-step Rolle zero-counting on a finite set: if $\tau$ is continuous on $[a, b]$ and
vanishes on a nonempty finite subset $S \subseteq [a, b]$, then $\tau'$ vanishes on a finite
subset $S' \subseteq (a, b)$ of cardinality $|S| - 1$. -/
theorem rolle_step_finset {τ : ℝ → ℝ} {a b : ℝ} (hcont : ContinuousOn τ (Icc a b))
    {S : Finset ℝ} (hS_ne : 1 ≤ S.card) (hS_sub : (S : Set ℝ) ⊆ Icc a b)
    (hS_zero : ∀ z ∈ S, τ z = 0) :
    ∃ S' : Finset ℝ, S'.card + 1 = S.card ∧ (S' : Set ℝ) ⊆ Ioo a b ∧
      ∀ w ∈ S', deriv τ w = 0 := by
  let l := S.sort (· ≤ ·)
  have hl_strict : l.Pairwise (· < ·) := pairwise_lt_of_sort S
  have hl_len : l.length = S.card := Finset.length_sort (· ≤ ·)
  cases hl_eq : l with
  | nil => rw [hl_eq] at hl_len; simp at hl_len; omega
  | cons z₀ zs =>
    rw [hl_eq] at hl_strict hl_len
    have hmem : ∀ z ∈ z₀ :: zs, z ∈ Icc a b ∧ τ z = 0 := fun z hz ↦ by
      have hzS : z ∈ S := (Finset.mem_sort (· ≤ ·)).mp (show z ∈ l by rw [hl_eq]; exact hz)
      exact ⟨hS_sub hzS, hS_zero z hzS⟩
    obtain ⟨l', hlen', hpair', hmem'⟩ := rolle_chain_aux hcont z₀ zs hl_strict hmem
    have hl'_nodup : l'.Nodup := hpair'.imp fun h ↦ h.ne
    refine ⟨l'.toFinset, ?_,
      fun w hw ↦ (hmem' w (List.mem_toFinset.mp hw)).2.1,
      fun w hw ↦ (hmem' w (List.mem_toFinset.mp hw)).2.2.1⟩
    rw [List.toFinset_card_of_nodup hl'_nodup, hlen']
    simpa using hl_len

/-- Iterated Rolle zero-counting on $(a, b)$: if $\tau$ is $(r + k)$-times continuously
differentiable on $(a, b)$ and $\tau^{(r)}$ vanishes on a finite subset $S \subseteq (a, b)$ of
cardinality at least $k + 1$, then $\tau^{(r + k)}$ vanishes on a finite subset $S' \subseteq
(a, b)$ of cardinality $|S| - k$. -/
theorem rolle_iterate_finset {τ : ℝ → ℝ} {a b : ℝ} :
    ∀ (r k : ℕ) {S : Finset ℝ},
      k + 1 ≤ S.card →
      ContDiffOn ℝ (r + k) τ (Ioo a b) →
      (S : Set ℝ) ⊆ Ioo a b →
      (∀ z ∈ S, iteratedDeriv r τ z = 0) →
      ∃ S' : Finset ℝ, S'.card + k = S.card ∧ (S' : Set ℝ) ⊆ Ioo a b ∧
        ∀ w ∈ S', iteratedDeriv (r + k) τ w = 0
  | _, 0, S, _, _, hS_sub, hS_zero => ⟨S, by simp, hS_sub, by simpa using hS_zero⟩
  | r, k + 1, S, hcard_ge, hcd, hS_sub, hS_zero => by
    have hcd_r : ContDiffOn ℝ r τ (Ioo a b) :=
      hcd.of_le (by exact_mod_cast Nat.le_add_right r (k + 1))
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let c := S.min' hne
    let d := S.max' hne
    have hsub_Icc : Icc c d ⊆ Ioo a b :=
      Icc_subset_Ioo (hS_sub (S.min'_mem hne)).1 (hS_sub (S.max'_mem hne)).2
    have hcont_within : ContinuousOn (iteratedDerivWithin r τ (Ioo a b)) (Icc c d) :=
      (hcd_r.continuousOn_iteratedDerivWithin
        (WithTop.coe_le_coe.mpr le_rfl) isOpen_Ioo.uniqueDiffOn).mono hsub_Icc
    have hcont_r : ContinuousOn (iteratedDeriv r τ) (Icc c d) :=
      hcont_within.congr fun z hz ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo (hsub_Icc hz)).symm
    have hS_Icc : (S : Set ℝ) ⊆ Icc c d := fun z hz ↦ ⟨S.min'_le z hz, S.le_max' z hz⟩
    obtain ⟨S₁, hcard₁, hS₁_sub, hS₁_zero⟩ :=
      rolle_step_finset hcont_r (by omega) hS_Icc hS_zero
    have hS₁_Ioo : (S₁ : Set ℝ) ⊆ Ioo a b := hS₁_sub.trans (Ioo_subset_Icc_self.trans hsub_Icc)
    have hS₁_zero' : ∀ w ∈ S₁, iteratedDeriv (r + 1) τ w = 0 := fun w hw ↦ by
      rw [iteratedDeriv_succ]; exact hS₁_zero w hw
    have hcd_rk : ContDiffOn ℝ ((r + 1) + k) τ (Ioo a b) := by
      have heq : ((r : WithTop ℕ∞) + 1 + k) = ((r + (k + 1) : ℕ) : WithTop ℕ∞) := by
        norm_cast; omega
      exact heq ▸ hcd
    obtain ⟨S', hcard', hS'_sub, hS'_zero⟩ :=
      rolle_iterate_finset (r + 1) k (by omega) hcd_rk hS₁_Ioo hS₁_zero'
    refine ⟨S', by omega, hS'_sub, fun w hw ↦ ?_⟩
    rw [show r + (k + 1) = (r + 1) + k by omega]
    exact hS'_zero w hw

/-- First-step Rolle zero-counting with interior double zeros: if $\tau$ is continuous on
$[-1, 1]$, vanishes on a nonempty finite set $S_0 \subseteq [-1, 1]$, and satisfies $\tau' = 0$ on
$D_0 \subseteq S_0 \cap (-1, 1)$, then $\tau'$ vanishes on a finite subset $S_1 \subseteq (-1, 1)$
of cardinality $|S_0| + |D_0| - 1$. -/
theorem rolle_first_step_with_double_nodes {τ : ℝ → ℝ}
    (hcont : ContinuousOn τ (Icc (-1 : ℝ) 1))
    {S₀ D₀ : Finset ℝ}
    (hS₀_sub : (S₀ : Set ℝ) ⊆ Icc (-1 : ℝ) 1)
    (hS₀_zero : ∀ z ∈ S₀, τ z = 0)
    (hD₀_sub : D₀ ⊆ S₀)
    (hD₀_Ioo : (D₀ : Set ℝ) ⊆ Ioo (-1 : ℝ) 1)
    (hD₀_deriv : ∀ u ∈ D₀, deriv τ u = 0)
    (hS₀_nonempty : 1 ≤ S₀.card) :
    ∃ S₁ : Finset ℝ, S₁.card + 1 = S₀.card + D₀.card ∧
      (S₁ : Set ℝ) ⊆ Ioo (-1 : ℝ) 1 ∧ ∀ w ∈ S₁, iteratedDeriv 1 τ w = 0 := by
  let l := S₀.sort (· ≤ ·)
  have hl_strict : l.Pairwise (· < ·) := pairwise_lt_of_sort S₀
  have hl_len : l.length = S₀.card := Finset.length_sort (· ≤ ·)
  cases hl_eq : l with
  | nil => rw [hl_eq] at hl_len; simp at hl_len; omega
  | cons z₀ zs =>
    rw [hl_eq] at hl_strict hl_len
    have hmem : ∀ z ∈ z₀ :: zs, z ∈ Icc (-1 : ℝ) 1 ∧ τ z = 0 := fun z hz ↦ by
      have hzS : z ∈ S₀ := (Finset.mem_sort (· ≤ ·)).mp (show z ∈ l by rw [hl_eq]; exact hz)
      exact ⟨hS₀_sub hzS, hS₀_zero z hzS⟩
    obtain ⟨l', hlen', hpair', hmem'⟩ := rolle_chain_aux hcont z₀ zs hl_strict hmem
    have hl'_nodup : l'.Nodup := hpair'.imp fun h ↦ h.ne
    let W := l'.toFinset
    have hW_card : W.card + 1 = S₀.card := by
      rw [List.toFinset_card_of_nodup hl'_nodup, hlen']; simpa using hl_len
    have hdisj : Disjoint W D₀ := Finset.disjoint_left.mpr fun w hwW hwD ↦
      (hmem' w (List.mem_toFinset.mp hwW)).2.2.2 w
        (show w ∈ z₀ :: zs by rw [← hl_eq]; exact (Finset.mem_sort (· ≤ ·)).mpr (hD₀_sub hwD))
        rfl
    refine ⟨W ∪ D₀, by rw [Finset.card_union_of_disjoint hdisj]; omega,
      fun w hw ↦ (Finset.mem_union.mp hw).elim
        (fun hwW ↦ (hmem' w (List.mem_toFinset.mp hwW)).2.1) (fun hwD ↦ hD₀_Ioo hwD),
      fun w hw ↦ ?_⟩
    rw [iteratedDeriv_one]
    exact (Finset.mem_union.mp hw).elim
      (fun hwW ↦ (hmem' w (List.mem_toFinset.mp hwW)).2.2.1) (fun hwD ↦ hD₀_deriv w hwD)

/-! ### 2. Rolle Zero-Counting for Hermite Nodes with an Extra Root -/

/-- Every strictly increasing sequence of nodes $t_0 < \dots < t_m = 1$ with $t_0 \ge -1$ lies in
$[-1, 1]$. -/
theorem hermite_node_mem_Icc {m ν : ℕ} (hν : ν ≤ 1) {t : Fin (m + 1) → ℝ}
    (ht_mono : StrictMono t) (ht_last : t ⟨m, Nat.lt_succ_self m⟩ = 1)
    (ht_first : (ν = 0 → t 0 = -1) ∧ (ν = 1 → -1 < t 0)) (i : Fin (m + 1)) :
    t i ∈ Icc (-1 : ℝ) 1 := by
  have h0_le : -1 ≤ t 0 := by
    rcases (show ν = 0 ∨ ν = 1 by omega) with rfl | rfl
    · exact (ht_first.1 rfl).ge
    · exact (ht_first.2 rfl).le
  refine ⟨h0_le.trans (ht_mono.monotone (Fin.zero_le i)), ?_⟩
  exact (ht_mono.monotone (Fin.le_last i)).trans ht_last.le

/-- Interior Hermite nodes $t_1, \dots, t_{m-1}$ (and $t_0$ when $\nu = 1$ and $m \ge 1$) lie
strictly inside $(-1, 1)$. -/
theorem hermite_interior_node_mem_Ioo {m ν : ℕ} (hm : 1 ≤ m) (hν : ν ≤ 1)
    {t : Fin (m + 1) → ℝ} (ht_mono : StrictMono t)
    (ht_last : t ⟨m, Nat.lt_succ_self m⟩ = 1)
    (ht_first : (ν = 0 → t 0 = -1) ∧ (ν = 1 → -1 < t 0)) :
    (∀ j : Fin (m - 1), t ⟨j.1 + 1, by omega⟩ ∈ Ioo (-1 : ℝ) 1) ∧
      (ν = 1 → t 0 ∈ Ioo (-1 : ℝ) 1) := by
  have ht_Icc := hermite_node_mem_Icc hν ht_mono ht_last ht_first
  refine ⟨fun j ↦ ?_, fun hν1 ↦ ?_⟩
  · have h0_lt : -1 < t ⟨j.1 + 1, by omega⟩ :=
      lt_of_le_of_lt (ht_Icc 0).1 (ht_mono (Fin.mk_lt_mk.mpr (by simp)))
    have hlt_m : (⟨j.1 + 1, by omega⟩ : Fin (m + 1)) < ⟨m, Nat.lt_succ_self m⟩ :=
      Fin.mk_lt_mk.mpr (by omega)
    exact ⟨h0_lt, lt_of_lt_of_le (ht_mono hlt_m) (ht_Icc ⟨m, Nat.lt_succ_self m⟩).2⟩
  · have hlt_m : (0 : Fin (m + 1)) < ⟨m, Nat.lt_succ_self m⟩ :=
      Fin.mk_lt_mk.mpr (by simp; omega)
    exact ⟨ht_first.2 hν1, lt_of_lt_of_le (ht_mono hlt_m) (ht_Icc ⟨m, Nat.lt_succ_self m⟩).2⟩

/-- If $\tau$ is continuous on $[-1, 1]$, $(2m - 2 + \nu)$-times continuously differentiable on
$(-1, 1)$ with $L = 2m - 2 + \nu \ge 1$, vanishes at all Hermite nodes $t_0 < \dots < t_m = 1$
and at an additional point $x \in [-1, 1] \setminus \{t_0, \dots, t_m\}$, and has vanishing first
derivative at $t_1, \dots, t_{m-1}$ (and at $t_0$ when $\nu = 1$), then $\tau^{(L)}$ vanishes at
three strictly ordered points $a_0 < b_0 < c_0$ in $(-1, 1)$. -/
theorem exists_three_zeros_iteratedDeriv_of_hermite_zeros {m ν : ℕ} (hm : 1 ≤ m) (hν : ν ≤ 1)
    (hL_pos : 1 ≤ 2 * m - 2 + ν)
    {t : Fin (m + 1) → ℝ} (ht_mono : StrictMono t)
    (ht_last : t ⟨m, Nat.lt_succ_self m⟩ = 1)
    (ht_first : (ν = 0 → t 0 = -1) ∧ (ν = 1 → -1 < t 0))
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hx_not : x ∉ range t)
    {τ : ℝ → ℝ} (hτ_cont : ContinuousOn τ (Icc (-1 : ℝ) 1))
    (hτ_cd : ContDiffOn ℝ (2 * m - 2 + ν) τ (Ioo (-1 : ℝ) 1))
    (hτ_x : τ x = 0) (hτ_nodes : ∀ i : Fin (m + 1), τ (t i) = 0)
    (hτ_d1 : ∀ j : Fin (m - 1), deriv τ (t ⟨j.1 + 1, by omega⟩) = 0)
    (hτ_d0 : ν = 1 → deriv τ (t 0) = 0) :
    ∃ a₀ b₀ c₀ : ℝ,
      a₀ ∈ Ioo (-1 : ℝ) 1 ∧ b₀ ∈ Ioo (-1 : ℝ) 1 ∧ c₀ ∈ Ioo (-1 : ℝ) 1 ∧
      a₀ < b₀ ∧ b₀ < c₀ ∧
      iteratedDeriv (2 * m - 2 + ν) τ a₀ = 0 ∧
      iteratedDeriv (2 * m - 2 + ν) τ b₀ = 0 ∧
      iteratedDeriv (2 * m - 2 + ν) τ c₀ = 0 := by
  let L := 2 * m - 2 + ν
  have ht_Icc := hermite_node_mem_Icc hν ht_mono ht_last ht_first
  have ht_Ioo := hermite_interior_node_mem_Ioo hm hν ht_mono ht_last ht_first
  let S₀ : Finset ℝ := insert x (Finset.univ.image t)
  have hS₀_card : S₀.card = m + 2 := by
    have hx_not_im : x ∉ Finset.univ.image t := by simpa using hx_not
    rw [Finset.card_insert_of_notMem hx_not_im,
      Finset.card_image_of_injective _ ht_mono.injective, Finset.card_univ, Fintype.card_fin]
  have hS₀_sub : (S₀ : Set ℝ) ⊆ Icc (-1 : ℝ) 1 := by
    intro z hz
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hz_im
    · exact hx
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz_im
      exact ht_Icc i
  have hS₀_zero : ∀ z ∈ S₀, τ z = 0 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz_im
    · exact hτ_x
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz_im
      exact hτ_nodes i
  let D_mid : Finset ℝ := Finset.univ.image fun j : Fin (m - 1) ↦ t ⟨j.1 + 1, by omega⟩
  let D₀ : Finset ℝ := if ν = 1 then insert (t 0) D_mid else D_mid
  have hD_mid_card : D_mid.card = m - 1 := by
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro a b hab
    ext
    have hval := congrArg Fin.val (ht_mono.injective hab)
    dsimp at hval
    omega
  have hD₀_card : D₀.card = m - 1 + ν := by
    rcases (show ν = 0 ∨ ν = 1 by omega) with rfl | rfl
    · simp [D₀, hD_mid_card]
    · simp only [D₀, ↓reduceIte]
      have ht0_not : t 0 ∉ D_mid := by
        simp only [D_mid, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j hj
        have hval := congrArg Fin.val (ht_mono.injective hj)
        dsimp at hval
        omega
      rw [Finset.card_insert_of_notMem ht0_not, hD_mid_card]
  have hD₀_cases : ∀ u ∈ D₀,
      (ν = 1 ∧ u = t 0) ∨ ∃ j : Fin (m - 1), u = t ⟨j.1 + 1, by omega⟩ := by
    intro u hu
    rcases (show ν = 0 ∨ ν = 1 by omega) with rfl | rfl
    · simp only [D₀, zero_ne_one, ↓reduceIte, D_mid, Finset.mem_image, Finset.mem_univ,
        true_and] at hu
      obtain ⟨j, rfl⟩ := hu
      exact Or.inr ⟨j, rfl⟩
    · simp only [D₀, ↓reduceIte, Finset.mem_insert, D_mid, Finset.mem_image, Finset.mem_univ,
        true_and] at hu
      rcases hu with rfl | ⟨j, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
  have hD₀_sub : D₀ ⊆ S₀ := fun u hu ↦ by
    apply Finset.mem_insert_of_mem
    rw [Finset.mem_image]
    rcases hD₀_cases u hu with ⟨_, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨0, Finset.mem_univ _, rfl⟩
    · exact ⟨⟨j.1 + 1, by omega⟩, Finset.mem_univ _, rfl⟩
  have hD₀_Ioo : (D₀ : Set ℝ) ⊆ Ioo (-1 : ℝ) 1 := fun u hu ↦ by
    rcases hD₀_cases u (Finset.mem_coe.mpr hu) with ⟨hν1, rfl⟩ | ⟨j, rfl⟩
    · exact ht_Ioo.2 hν1
    · exact ht_Ioo.1 j
  have hD₀_deriv : ∀ u ∈ D₀, deriv τ u = 0 := fun u hu ↦ by
    rcases hD₀_cases u hu with ⟨hν1, rfl⟩ | ⟨j, rfl⟩
    · exact hτ_d0 hν1
    · exact hτ_d1 j
  obtain ⟨S₁, hS₁_card, hS₁_Ioo, hS₁_zero⟩ :=
    rolle_first_step_with_double_nodes hτ_cont hS₀_sub hS₀_zero hD₀_sub hD₀_Ioo hD₀_deriv
      (by omega)
  have hL_eq : 1 + (L - 1) = L := by dsimp [L]; omega
  have hτ_cd' : ContDiffOn ℝ ((1 + (L - 1) : ℕ)) τ (Ioo (-1 : ℝ) 1) := by
    have hcast : (((1 + (L - 1) : ℕ) : WithTop ℕ∞)) = 2 * (m : WithTop ℕ∞) - 2 + ν := by
      rw [hL_eq]
      rcases m with _ | m
      · omega
      · simp [L, Nat.mul_succ]; norm_cast
    exact hcast ▸ hτ_cd
  have hS₁_ge : (L - 1) + 1 ≤ S₁.card := by dsimp [L] at hS₁_card hD₀_card ⊢; omega
  obtain ⟨SL, hSL_card, hSL_Ioo, hSL_zero⟩ :=
    rolle_iterate_finset 1 (L - 1) hS₁_ge hτ_cd' hS₁_Ioo hS₁_zero
  have hSL_card3 : SL.card = 3 := by dsimp [L] at hSL_card hS₁_card hD₀_card; omega
  have hlL_len : (SL.sort (· ≤ ·)).length = 3 := (Finset.length_sort (· ≤ ·)).trans hSL_card3
  have hlL_strict : (SL.sort (· ≤ ·)).Pairwise (· < ·) := pairwise_lt_of_sort SL
  rcases hlL_eq : SL.sort (· ≤ ·) with _ | ⟨a₀, _ | ⟨b₀, _ | ⟨c₀, _ | ⟨_, _⟩⟩⟩⟩
  · simp [hlL_eq] at hlL_len
  · simp [hlL_eq] at hlL_len
  · simp [hlL_eq] at hlL_len
  · rw [hlL_eq] at hlL_strict
    have ha₀b₀ : a₀ < b₀ := (List.pairwise_cons.mp hlL_strict).1 b₀ List.mem_cons_self
    have hb₀c₀ : b₀ < c₀ :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp hlL_strict).2).1 c₀ List.mem_cons_self
    have ha₀_mem : a₀ ∈ SL := (Finset.mem_sort (· ≤ ·)).mp (by rw [hlL_eq]; simp)
    have hb₀_mem : b₀ ∈ SL := (Finset.mem_sort (· ≤ ·)).mp (by rw [hlL_eq]; simp)
    have hc₀_mem : c₀ ∈ SL := (Finset.mem_sort (· ≤ ·)).mp (by rw [hlL_eq]; simp)
    refine ⟨a₀, b₀, c₀, hSL_Ioo ha₀_mem, hSL_Ioo hb₀_mem, hSL_Ioo hc₀_mem, ha₀b₀, hb₀c₀,
      ?_, ?_, ?_⟩
    · simpa [L, hL_eq] using hSL_zero a₀ ha₀_mem
    · simpa [L, hL_eq] using hSL_zero b₀ hb₀_mem
    · simpa [L, hL_eq] using hSL_zero c₀ hc₀_mem
  · simp [hlL_eq] at hlL_len

/-! ### 3. Three-Point Quadratic and Chord Secant Bounds for Convex Functions -/

/-- If a convex function $\phi$ on $s \subseteq \mathbb{R}$ agrees with the quadratic polynomial
$A u^2 + B u + C$ at three strictly ordered points $a < b_0 < c$ with $a, c \in s$, then
$A \ge 0$, and $A > 0$ whenever $\phi$ is strictly convex on $s$. -/
theorem three_point_convex_quadratic {ϕ : ℝ → ℝ} {s : Set ℝ}
    (hconv : ConvexOn ℝ s ϕ) {a b₀ c A B C : ℝ}
    (ha : a ∈ s) (hc : c ∈ s) (hab : a < b₀) (hbc : b₀ < c)
    (hϕa : ϕ a = A * a ^ 2 + B * a + C)
    (hϕb : ϕ b₀ = A * b₀ ^ 2 + B * b₀ + C)
    (hϕc : ϕ c = A * c ^ 2 + B * c + C) :
    0 ≤ A ∧ (StrictConvexOn ℝ s ϕ → 0 < A) := by
  have hba_ne : b₀ - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hcb_ne : c - b₀ ≠ 0 := sub_ne_zero.mpr hbc.ne'
  have hca_pos : 0 < c - a := sub_pos.mpr (hab.trans hbc)
  have hid : (ϕ c - ϕ b₀) / (c - b₀) - (ϕ b₀ - ϕ a) / (b₀ - a) = A * (c - a) := by
    rw [hϕa, hϕb, hϕc]
    field_simp [hba_ne, hcb_ne]
    ring
  have hslopes : (ϕ b₀ - ϕ a) / (b₀ - a) ≤ (ϕ c - ϕ b₀) / (c - b₀) :=
    le_trans (hconv.secant_mono_aux2 ha hc hab hbc) (hconv.secant_mono_aux3 ha hc hab hbc)
  refine ⟨?_, fun hsconv ↦ ?_⟩
  · have hmul : 0 ≤ A * (c - a) := by linarith
    exact nonneg_of_mul_nonneg_left hmul hca_pos
  · have hslopes_lt : (ϕ b₀ - ϕ a) / (b₀ - a) < (ϕ c - ϕ b₀) / (c - b₀) :=
      lt_trans (hsconv.secant_strict_mono_aux2 ha hc hab hbc)
        (hsconv.secant_strict_mono_aux3 ha hc hab hbc)
    have hmul : 0 < A * (c - a) := by linarith
    exact pos_of_mul_pos_left hmul hca_pos.le

/-- Endpoint secant chord upper bound: if $g$ is continuous on $[-1, 1]$ and convex on $(-1, 1)$,
then $g(x) \le ((1 - x) g(-1) + (x + 1) g(1)) / 2$ for every $x \in [-1, 1]$, with strict
inequality on $(-1, 1)$ whenever $g$ is strictly convex on $(-1, 1)$. -/
theorem convexOn_chord_majorant_Icc {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1))
    (hg_conv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) g) :
    (∀ x ∈ Icc (-1 : ℝ) 1, g x ≤ ((1 - x) * g (-1) + (x + 1) * g 1) / 2) ∧
      (StrictConvexOn ℝ (Ioo (-1 : ℝ) 1) g →
        ∀ x ∈ Ioo (-1 : ℝ) 1, g x < ((1 - x) * g (-1) + (x + 1) * g 1) / 2) := by
  have hbound : ∀ x ∈ Ioo (-1 : ℝ) 1,
      g x ≤ ((1 - x) * g (-1) + (x + 1) * g 1) / 2 ∧
        (StrictConvexOn ℝ (Ioo (-1 : ℝ) 1) g →
          g x < ((1 - x) * g (-1) + (x + 1) * g 1) / 2) := by
    intro x hx
    let a₀ := (-1 + x) / 2
    let c₀ := (x + 1) / 2
    have ha₀_Ioo : a₀ ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by dsimp [a₀]; linarith [hx.1], by dsimp [a₀]; linarith [hx.2]⟩
    have hc₀_Ioo : c₀ ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by dsimp [c₀]; linarith [hx.1], by dsimp [c₀]; linarith [hx.2]⟩
    have ha₀_lt_x : a₀ < x := by dsimp [a₀]; linarith [hx.1]
    have hx_lt_c₀ : x < c₀ := by dsimp [c₀]; linarith [hx.2]
    have hmid : (g x - g a₀) / (x - a₀) ≤ (g c₀ - g x) / (c₀ - x) :=
      le_trans (hg_conv.secant_mono_aux2 ha₀_Ioo hc₀_Ioo ha₀_lt_x hx_lt_c₀)
        (hg_conv.secant_mono_aux3 ha₀_Ioo hc₀_Ioo ha₀_lt_x hx_lt_c₀)
    have hleft_lim : (g x - g (-1)) / (x - (-1)) ≤ (g x - g a₀) / (x - a₀) := by
      have hlim : Tendsto (fun a ↦ (g x - g a) / (x - a))
          (𝓝[>] (-1 : ℝ)) (𝓝 ((g x - g (-1)) / (x - (-1)))) := by
        have hg_lim : Tendsto g (𝓝[>] (-1 : ℝ)) (𝓝 (g (-1))) := by
          rw [← nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (-1 : ℝ) < 1)]
          exact (hg_cont (-1) (left_mem_Icc.mpr (by norm_num))).mono_left
            (nhdsWithin_mono (-1) Ioo_subset_Icc_self)
        refine (tendsto_const_nhds.sub hg_lim).div
          (tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)) ?_
        linarith [hx.1]
      refine le_of_tendsto hlim ?_
      have hev : ∀ᶠ a in 𝓝[>] (-1 : ℝ), a ∈ Ioo (-1 : ℝ) a₀ :=
        Ioo_mem_nhdsGT (by dsimp [a₀]; linarith [hx.1])
      exact hev.mono fun a ha ↦
        hg_conv.secant_mono_aux3 ⟨ha.1, ha.2.trans (ha₀_lt_x.trans hx.2)⟩ hx ha.2 ha₀_lt_x
    have hright_lim : (g c₀ - g x) / (c₀ - x) ≤ (g 1 - g x) / (1 - x) := by
      have hlim : Tendsto (fun c ↦ (g c - g x) / (c - x))
          (𝓝[<] (1 : ℝ)) (𝓝 ((g 1 - g x) / (1 - x))) := by
        have hg_lim : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 (g 1)) := by
          rw [← nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (-1 : ℝ) < 1)]
          exact (hg_cont 1 (right_mem_Icc.mpr (by norm_num))).mono_left
            (nhdsWithin_mono 1 Ioo_subset_Icc_self)
        refine (hg_lim.sub tendsto_const_nhds).div
          ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub tendsto_const_nhds) ?_
        linarith [hx.2]
      refine ge_of_tendsto hlim ?_
      have hev : ∀ᶠ c in 𝓝[<] (1 : ℝ), c ∈ Ioo c₀ (1 : ℝ) :=
        Ioo_mem_nhdsLT (by dsimp [c₀]; linarith [hx.2])
      exact hev.mono fun c hc ↦
        hg_conv.secant_mono_aux2 hx ⟨(hx.1.trans hx_lt_c₀).trans hc.1, hc.2⟩ hx_lt_c₀ hc.1
    have hx_pos1 : 0 < x + 1 := by linarith [hx.1]
    have hx_pos2 : 0 < 1 - x := by linarith [hx.2]
    refine ⟨?_, fun hsconv ↦ ?_⟩
    · have hslope : (g x - g (-1)) / (x + 1) ≤ (g 1 - g x) / (1 - x) := by
        have h1 : (g x - g (-1)) / (x - (-1)) ≤ (g 1 - g x) / (1 - x) :=
          hleft_lim.trans (hmid.trans hright_lim)
        rwa [sub_neg_eq_add] at h1
      rw [div_le_div_iff₀ hx_pos1 hx_pos2] at hslope
      linarith
    · have hmid_lt : (g x - g a₀) / (x - a₀) < (g c₀ - g x) / (c₀ - x) :=
        lt_trans (hsconv.secant_strict_mono_aux2 ha₀_Ioo hc₀_Ioo ha₀_lt_x hx_lt_c₀)
          (hsconv.secant_strict_mono_aux3 ha₀_Ioo hc₀_Ioo ha₀_lt_x hx_lt_c₀)
      have hslope : (g x - g (-1)) / (x + 1) < (g 1 - g x) / (1 - x) := by
        have h1 : (g x - g (-1)) / (x - (-1)) < (g 1 - g x) / (1 - x) :=
          lt_of_le_of_lt hleft_lim (lt_of_lt_of_le hmid_lt hright_lim)
        rwa [sub_neg_eq_add] at h1
      rw [div_lt_div_iff₀ hx_pos1 hx_pos2] at hslope
      linarith
  refine ⟨fun x hx ↦ ?_, fun hsconv x hx ↦ (hbound x hx).2 hsconv⟩
  by_cases hxm1 : x = -1
  · subst hxm1; ring_nf; exact le_rfl
  · by_cases hx1 : x = 1
    · subst hx1; ring_nf; exact le_rfl
    · exact (hbound x ⟨lt_of_le_of_ne hx.1 (Ne.symm hxm1), lt_of_le_of_ne hx.2 hx1⟩).1

end Papers.arxiv_2203_13756

end
