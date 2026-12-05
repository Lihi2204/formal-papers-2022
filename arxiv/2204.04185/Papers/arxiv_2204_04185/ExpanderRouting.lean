module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Devulapalli, Eddie Schoute, Aniruddha
   Bapat, Andrew M. Childs, Alexey V. Gorshkov, "Quantum Routing with Teleportation",
   arXiv:2204.04185, https://arxiv.org/abs/2204.04185, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033313. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04185.ExpanderWalks

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Spectral Expander Routing Bounds (Section 6.3, Theorem 6.5 and Eq. 29)

Formalizes Section 6.3 of *Quantum Routing with Teleportation* (`arXiv:2204.04185`):
- **Theorem 6.5 (`expander`)** for Fan Chung's **normalized** graph Laplacian
  (`SimpleGraph.normSpectralGap` from
  `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Cheeger`):
  for every connected finite simple graph `G` on `N ≥ 2` vertices, every permutation `π`, and
  `2 ≤ a`, `rt_swap(G, π) ≤ 12000 * (degRatio G / (G.normSpectralGap)^2) * (log N)^2`.
- **Eq. (29)**: combining Theorem 6.5 with Theorem 3.2 yields
  `adv(G) ≤ 12000 * (degRatio G * c(G) / (G.normSpectralGap)^2) * (log N)^2`.
- **Disproof of literal Eq. (26) + Theorem 6.5**: Section 6.3 Eq. (26) writes the unnormalized
  combinatorial Laplacian `L_{v,v} = d_v` (`SimpleGraph.algConnectivity`), for which `K_N` has
  `algConnectivity = N`, `degRatio = 1`, and `rt_swap(K_N) ≥ 2` (`N ≥ 3`), while
  `(log N)^2 / N^2 → 0`. We commit an explicit disproof showing no universal constant `C` can
  satisfy Eq. (28) with the unnormalized Laplacian.

## Main results

* `Papers.arxiv_2204_04185.swapRoutingTime_le_expander`: **Theorem 6.5** (`expander`),
  `rt_swap(G, π) ≤ 12000 * (degRatio G / (G.normSpectralGap)^2) * (log N)^2` (`2 ≤ a`).
* `Papers.arxiv_2204_04185.teleAdvantage_le_expander`: **Eq. (29)**,
  `adv(G) ≤ 12000 * (degRatio G * vertexExpansion G / (G.normSpectralGap)^2) * (log N)^2`.
* `Papers.arxiv_2204_04185.expander_unnormalized_laplacian_counterexample`: refutes literal
  Eq. (26) + Eq. (28) for the unnormalized combinatorial Laplacian on complete graphs `K_N`.
-/

public section

namespace Papers.arxiv_2204_04185

open SimpleGraph Matrix

/-! ### 1. Valiant Random-Midpoint Walk Sampling and Elementary MGF Chernoff -/

section ValiantRouting

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Weight of a `t`-step lazy walk sequence `α : Fin (t + 1) → V`. -/
private noncomputable def lazyWalkWeight (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (α : Fin (t + 1) → V) : ℝ :=
  ∏ j : Fin t, lazyWalkMat G (α j.castSucc) (α j.succ)

private theorem lazyWalkWeight_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (α : Fin (t + 1) → V) : 0 ≤ lazyWalkWeight G t α :=
  Finset.prod_nonneg fun _j _ ↦ lazyWalkMat_nonneg G _ _

/-- Summing `lazyWalkWeight` over all `t`-step sequences from `x` to `y` equals `(P ^ t) x y`. -/
private theorem sum_lazyWalkWeight_eq_pow (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (t : ℕ) (x y : V),
      (∑ α : Fin (t + 1) → V, if α 0 = x ∧ α (Fin.last t) = y then lazyWalkWeight G t α else 0) =
        (lazyWalkMat G ^ t) x y
  | 0, x, y => by
    let α₀ : Fin 1 → V := fun _ ↦ x
    have hsum :
        (∑ α : Fin 1 → V, if α 0 = x ∧ α (Fin.last 0) = y then lazyWalkWeight G 0 α else 0) =
        if α₀ 0 = x ∧ α₀ (Fin.last 0) = y then lazyWalkWeight G 0 α₀ else 0 := by
      refine Finset.sum_eq_single α₀ ?_ (fun h ↦ (h (Finset.mem_univ _)).elim)
      intro α _ hne
      have h0 : α 0 ≠ x := fun hx ↦ hne (funext fun i ↦ by
        have hi : i = 0 := Fin.ext (by omega); rw [hi, hx])
      simp [h0]
    rw [hsum, pow_zero, Matrix.one_apply]
    simp [α₀, lazyWalkWeight]
  | t + 1, x, y => by
    -- Biject `(Fin (t + 2) → V)` with `(Fin (t + 1) → V) × V` via `(init, last)`
    let e : (Fin (t + 2) → V) ≃ (Fin (t + 1) → V) × V :=
      { toFun := fun α ↦ (fun i ↦ α i.castSucc, α (Fin.last (t + 1)))
        invFun := fun p i ↦ Fin.lastCases p.2 p.1 i
        left_inv := fun α ↦ funext fun i ↦ by
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        right_inv := fun ⟨β, z⟩ ↦ Prod.ext (funext fun j ↦ by simp) (by simp) }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hinner : ∀ (β : Fin (t + 1) → V) (z : V),
        (if e.symm (β, z) 0 = x ∧ e.symm (β, z) (Fin.last (t + 1)) = y then
          lazyWalkWeight G (t + 1) (e.symm (β, z)) else 0) =
        (if z = y then (if β 0 = x then lazyWalkWeight G t β * lazyWalkMat G (β (Fin.last t)) y
          else 0) else 0) := by
      intro β z
      have h0 : e.symm (β, z) 0 = β 0 := by
        change Fin.lastCases z β 0 = β 0
        rw [← Fin.castSucc_zero, Fin.lastCases_castSucc]
      have hlast : e.symm (β, z) (Fin.last (t + 1)) = z := by
        change Fin.lastCases z β (Fin.last (t + 1)) = z
        simp
      have hw : lazyWalkWeight G (t + 1) (e.symm (β, z)) =
          lazyWalkWeight G t β * lazyWalkMat G (β (Fin.last t)) z := by
        unfold lazyWalkWeight
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          have h1 : e.symm (β, z) j.castSucc.castSucc = β j.castSucc := by
            change Fin.lastCases z β j.castSucc.castSucc = β j.castSucc; simp
          have h2 : e.symm (β, z) j.castSucc.succ = β j.succ := by
            change Fin.lastCases z β j.castSucc.succ = β j.succ
            rw [← Fin.castSucc_succ, Fin.lastCases_castSucc]
          rw [h1, h2]
        · have h1 : e.symm (β, z) (Fin.last t).castSucc = β (Fin.last t) := by
            change Fin.lastCases z β (Fin.last t).castSucc = β (Fin.last t); simp
          have h2 : e.symm (β, z) (Fin.last t).succ = z := by
            have : (Fin.last t).succ = Fin.last (t + 1) := rfl
            rw [this]; exact hlast
          rw [h1, h2]
      rw [h0, hlast, hw]
      by_cases hzy : z = y
      · subst hzy; by_cases hbx : β 0 = x <;> simp [hbx]
      · simp [hzy]
    simp_rw [hinner]
    have hsum_z : ∀ β : Fin (t + 1) → V,
        (∑ z : V, if z = y then
          (if β 0 = x then lazyWalkWeight G t β * lazyWalkMat G (β (Fin.last t)) y else 0)
          else 0) =
        if β 0 = x then lazyWalkWeight G t β * lazyWalkMat G (β (Fin.last t)) y else 0 := by
      intro β; simp
    simp_rw [hsum_z]
    -- Split sum over `β` by `w = β (Fin.last t)`
    have hsplit : (∑ β : Fin (t + 1) → V,
        if β 0 = x then lazyWalkWeight G t β * lazyWalkMat G (β (Fin.last t)) y else 0) =
        ∑ w : V, (∑ β : Fin (t + 1) → V,
          if β 0 = x ∧ β (Fin.last t) = w then lazyWalkWeight G t β else 0) *
            lazyWalkMat G w y := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.sum_eq_single (β (Fin.last t))]
      · by_cases hbx : β 0 = x <;> simp [hbx]
      · intro w _ hne; simp [Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsplit, pow_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [sum_lazyWalkWeight_eq_pow G t x w]

/-- Summing `lazyWalkWeight` over `t`-step walks from `x` to `y` visiting `w` at step `j` equals
`(P ^ j) x w * (P ^ (t - j)) w y`. -/
private theorem sum_lazyWalkWeight_hit_eq (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (j : Fin (t + 1)) (x w y : V) :
    (∑ α : Fin (t + 1) → V,
      if α 0 = x ∧ α (Fin.last t) = y ∧ α j = w then lazyWalkWeight G t α else 0) =
    (lazyWalkMat G ^ j.1) x w * (lazyWalkMat G ^ (t - j.1)) w y := by
  let k := j.1
  let m := t - j.1
  have hkm : k + m = t := Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.isLt)
  have hbi : (∑ α : Fin (t + 1) → V,
      if α 0 = x ∧ α (Fin.last t) = y ∧ α j = w then lazyWalkWeight G t α else 0) =
      (∑ α₁ : Fin (k + 1) → V,
        if α₁ 0 = x ∧ α₁ (Fin.last k) = w then lazyWalkWeight G k α₁ else 0) *
      (∑ α₂ : Fin (m + 1) → V,
        if α₂ 0 = w ∧ α₂ (Fin.last m) = y then lazyWalkWeight G m α₂ else 0) := by
    rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter,
      Finset.sum_mul_sum, ← Finset.sum_product']
    let splitFun (α : Fin (t + 1) → V) : (Fin (k + 1) → V) × (Fin (m + 1) → V) :=
      (fun a ↦ α ⟨a.1, by omega⟩, fun b ↦ α ⟨k + b.1, by omega⟩)
    let joinFun (p : (Fin (k + 1) → V) × (Fin (m + 1) → V)) (i : Fin (t + 1)) : V :=
      if h : i.1 ≤ k then p.1 ⟨i.1, by omega⟩ else p.2 ⟨i.1 - k, by omega⟩
    refine Finset.sum_bij' (fun α _ ↦ splitFun α) (fun p _ ↦ joinFun p) ?_ ?_ ?_ ?_ ?_
    · intro α hα
      rcases (Finset.mem_filter.mp hα).2 with ⟨h0, hlast, hjw⟩
      rw [Finset.mem_product]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · simpa [splitFun] using h0
      · have : (⟨(Fin.last k).1, by omega⟩ : Fin (t + 1)) = j := Fin.ext (by simp [k])
        simpa [splitFun, this] using hjw
      · have : (⟨k + (0 : Fin (m + 1)).1, by omega⟩ : Fin (t + 1)) = j := Fin.ext (by simp [k])
        simpa [splitFun, this] using hjw
      · have hlm : (⟨k + m, by omega⟩ : Fin (t + 1)) = Fin.last t :=
          Fin.ext (by simp [k, m]; omega)
        simpa [splitFun, hlm] using hlast
    · intro p hp
      rw [Finset.mem_product] at hp
      rcases (Finset.mem_filter.mp hp.1).2 with ⟨h10, h1k⟩
      rcases (Finset.mem_filter.mp hp.2).2 with ⟨h20, h2m⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · dsimp only [joinFun]
        simp only [Fin.val_zero, Nat.zero_le k, ↓reduceDIte]
        exact h10
      · dsimp only [joinFun]
        by_cases htk : (Fin.last t).1 ≤ k
        · have hm0 : m = 0 := by simp [Fin.last] at htk; omega
          have hlast_eq : (⟨(Fin.last t).1, by omega⟩ : Fin (k + 1)) = Fin.last k :=
            Fin.ext (by simp [Fin.last] at htk ⊢; omega)
          have h2_eq : (0 : Fin (m + 1)) = Fin.last m := Fin.ext (by simp [hm0])
          simp only [htk, ↓reduceDIte]
          rw [hlast_eq, h1k, ← h20, h2_eq, h2m]
        · simp only [htk, ↓reduceDIte]
          have : (⟨(Fin.last t).1 - k, by omega⟩ : Fin (m + 1)) = Fin.last m :=
            Fin.ext (by simp [Fin.last, k, m])
          rw [this, h2m]
      · dsimp only [joinFun]
        have hjk : j.1 ≤ k := le_rfl
        simp only [hjk, ↓reduceDIte]
        have : (⟨j.1, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp [k])
        rw [this, h1k]
    · intro α _
      ext i
      dsimp only [joinFun, splitFun]
      split_ifs with h
      · rfl
      · congr 1; ext; dsimp; omega
    · intro p hp
      rw [Finset.mem_product] at hp
      rcases (Finset.mem_filter.mp hp.1).2 with ⟨_, h1k⟩
      rcases (Finset.mem_filter.mp hp.2).2 with ⟨h20, _⟩
      apply Prod.ext
      · ext a
        dsimp only [splitFun, joinFun]
        simp only [Nat.lt_succ_iff.mp a.isLt, ↓reduceDIte]
      · ext b
        dsimp only [splitFun, joinFun]
        by_cases hb0 : k + b.1 ≤ k
        · have hb : b = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          simp only [hb0, ↓reduceDIte]
          subst hb
          have hlast : (⟨k + (0 : Fin (m + 1)).1, by simp only [Fin.val_zero, add_zero]; omega⟩ :
              Fin (k + 1)) = Fin.last k := Fin.ext (by simp)
          rw [hlast, h1k, h20]
        · simp only [hb0, ↓reduceDIte]
          exact congrArg p.2 (Fin.ext (by dsimp; omega))
    · intro α _
      unfold lazyWalkWeight
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin t)) (fun i ↦ i.1 < k)]
      congr 1
      · refine Finset.prod_bij' (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
          (fun a _ ↦ ⟨a.1, by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩
        · intro i _; exact Fin.ext rfl
        · intro a _; exact Fin.ext rfl
        · intro i _; rfl
      · refine Finset.prod_bij' (fun i hi ↦ ⟨i.1 - k, by
            have := (Finset.mem_filter.mp hi).2; omega⟩)
          (fun b _ ↦ ⟨k + b.1, by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro i hi
          have hge : ¬(i.1 < k) := (Finset.mem_filter.mp hi).2
          exact Fin.ext (by dsimp; omega)
        · intro b _; exact Fin.ext (by dsimp; omega)
        · intro i hi
          have hge : ¬(i.1 < k) := (Finset.mem_filter.mp hi).2
          dsimp only [splitFun]
          congr 1
          · congr 1; ext; dsimp; omega
          · congr 1; ext; dsimp; omega
  rw [hbi, sum_lazyWalkWeight_eq_pow G k x w, sum_lazyWalkWeight_eq_pow G m w y]

/-- Any `t`-step lazy walk sequence with strictly positive weight produces a genuine graph walk
of length `≤ t` whose support is contained in the image of `α`. -/
private noncomputable def lazyWalkToWalk {G : SimpleGraph V} [DecidableRel G.Adj] :
    ∀ (t : ℕ) (α : Fin (t + 1) → V), 0 < lazyWalkWeight G t α →
      { w : G.Walk (α 0) (α (Fin.last t)) //
        w.length ≤ t ∧ ∀ z ∈ w.support, ∃ i : Fin (t + 1), α i = z }
  | 0, α, _ =>
    ⟨(Walk.nil : G.Walk (α 0) (α 0)).copy rfl (by congr 1), by simp, fun z hz ↦ by
      rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz
      exact ⟨0, hz.symm⟩⟩
  | t + 1, α, hpos => by
    let β : Fin (t + 1) → V := fun i ↦ α i.succ
    have hsplit : lazyWalkWeight G (t + 1) α =
        lazyWalkMat G (α 0) (α (1 : Fin (t + 2))) * lazyWalkWeight G t β := by
      unfold lazyWalkWeight
      rw [Fin.prod_univ_succ]
      rfl
    have hstep_pos : 0 < lazyWalkMat G (α 0) (α (1 : Fin (t + 2))) := by
      by_contra hle
      have h0 : lazyWalkMat G (α 0) (α (1 : Fin (t + 2))) = 0 :=
        le_antisymm (not_lt.mp hle) (lazyWalkMat_nonneg G _ _)
      rw [hsplit, h0, zero_mul] at hpos
      exact lt_irrefl 0 hpos
    have hβ_pos : 0 < lazyWalkWeight G t β := by
      by_contra hle
      have h0 : lazyWalkWeight G t β = 0 :=
        le_antisymm (not_lt.mp hle) (lazyWalkWeight_nonneg G t β)
      rw [hsplit, h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have ih := lazyWalkToWalk t β hβ_pos
    rcases ih with ⟨w', hw'_len, hw'_supp⟩
    have hβ0 : β 0 = α (1 : Fin (t + 2)) := rfl
    have hβlast : β (Fin.last t) = α (Fin.last (t + 1)) := rfl
    by_cases heq : α 0 = α (1 : Fin (t + 2))
    · refine ⟨w'.copy (hβ0.trans heq.symm) hβlast, ?_, ?_⟩
      · rw [Walk.length_copy]; omega
      · intro z hz
        rw [Walk.support_copy] at hz
        rcases hw'_supp z hz with ⟨i, hi⟩
        exact ⟨i.succ, hi⟩
    · have hadj : G.Adj (α 0) (α (1 : Fin (t + 2))) := by
        by_contra hna
        simp only [lazyWalkMat_apply, heq, hna, ↓reduceIte, add_zero] at hstep_pos
        exact lt_irrefl 0 hstep_pos
      refine ⟨(Walk.cons hadj (w'.copy hβ0 hβlast)), ?_, ?_⟩
      · simp only [Walk.length_cons, Walk.length_copy]; omega
      · intro z hz
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact ⟨0, rfl⟩
        · rw [Walk.support_copy] at hz'
          rcases hw'_supp z hz' with ⟨i, hi⟩
          exact ⟨i.succ, hi⟩

/-- Valiant bridge weight for a pair of `t₀`-step lazy walks `(α, β)` meeting at a common
stationary midpoint `m = α (Fin.last t₀) = β (Fin.last t₀)`, from `u` to `π u`. -/
private noncomputable def pairWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Equiv.Perm V) (t₀ : ℕ) (u : V)
    (p : (Fin (t₀ + 1) → V) × (Fin (t₀ + 1) → V)) : ℝ :=
  if p.1 0 = u ∧ p.2 0 = π u ∧ p.1 (Fin.last t₀) = p.2 (Fin.last t₀) then
    ((G.degree (p.1 (Fin.last t₀)) : ℝ) / (G.totalVol : ℝ)) *
      (lazyWalkWeight G t₀ p.1 / (lazyWalkMat G ^ t₀) u (p.1 (Fin.last t₀))) *
      (lazyWalkWeight G t₀ p.2 / (lazyWalkMat G ^ t₀) (π u) (p.1 (Fin.last t₀)))
  else 0

/-- Whether a walk pair `(α, β)` visits vertex `w` at any step on either leg. -/
private abbrev pairHits {t₀ : ℕ} (p : (Fin (t₀ + 1) → V) × (Fin (t₀ + 1) → V)) (w : V) : Prop :=
  (∃ j : Fin (t₀ + 1), p.1 j = w) ∨ (∃ j : Fin (t₀ + 1), p.2 j = w)

private theorem pairWeight_nonneg {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (π : Equiv.Perm V) (t₀ : ℕ)
    (ht₀ : (2 / G.normSpectralGap) * Real.log (2 * (Fintype.card V : ℝ) ^ 2) ≤ (t₀ : ℝ))
    (u : V) (p : (Fin (t₀ + 1) → V) × (Fin (t₀ + 1) → V)) :
    0 ≤ pairWeight G π t₀ u p := by
  unfold pairWeight
  split_ifs
  · have h1 : 0 ≤ (G.degree (p.1 (Fin.last t₀)) : ℝ) / (G.totalVol : ℝ) := by positivity
    have h2 : 0 ≤ (lazyWalkMat G ^ t₀) u (p.1 (Fin.last t₀)) :=
      (by positivity : 0 ≤ ((G.degree (p.1 (Fin.last t₀)) : ℝ) / (G.totalVol : ℝ)) / 2).trans
        (lazyWalkMat_pow_mixing hconn hcard t₀ ht₀ u _)
    have h3 : 0 ≤ (lazyWalkMat G ^ t₀) (π u) (p.1 (Fin.last t₀)) :=
      (by positivity : 0 ≤ ((G.degree (p.1 (Fin.last t₀)) : ℝ) / (G.totalVol : ℝ)) / 2).trans
        (lazyWalkMat_pow_mixing hconn hcard t₀ ht₀ (π u) _)
    have hw1 := lazyWalkWeight_nonneg G t₀ p.1
    have hw2 := lazyWalkWeight_nonneg G t₀ p.2
    positivity
  · exact le_rfl

omit [DecidableEq V] in
private theorem totalVol_pos_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    (0 : ℝ) < (G.totalVol : ℝ) := by
  obtain ⟨u⟩ := hconn.nonempty
  have h1 : 0 < G.degree u := degree_pos_of_connected hconn hcard u
  have h2 : G.degree u ≤ G.totalVol := by
    simpa [SimpleGraph.totalVol, SimpleGraph.vol] using
      Finset.single_le_sum (f := fun x : V ↦ G.degree x) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ u)
  exact_mod_cast lt_of_lt_of_le h1 h2

private theorem sum_pairWeight_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (π : Equiv.Perm V) (t₀ : ℕ)
    (ht₀ : (2 / G.normSpectralGap) * Real.log (2 * (Fintype.card V : ℝ) ^ 2) ≤ (t₀ : ℝ))
    (u : V) :
    ∑ p : (Fin (t₀ + 1) → V) × (Fin (t₀ + 1) → V), pairWeight G π t₀ u p = 1 := by
  have hvol_pos : (0 : ℝ) < (G.totalVol : ℝ) := totalVol_pos_of_connected hconn hcard
  have hsplit : (∑ p : (Fin (t₀ + 1) → V) × (Fin (t₀ + 1) → V), pairWeight G π t₀ u p) =
      ∑ m : V, ((G.degree m : ℝ) / (G.totalVol : ℝ)) *
        ((∑ α : Fin (t₀ + 1) → V,
            if α 0 = u ∧ α (Fin.last t₀) = m then lazyWalkWeight G t₀ α else 0) /
          (lazyWalkMat G ^ t₀) u m) *
        ((∑ β : Fin (t₀ + 1) → V,
            if β 0 = π u ∧ β (Fin.last t₀) = m then lazyWalkWeight G t₀ β else 0) /
          (lazyWalkMat G ^ t₀) (π u) m) := by
    have hstep : ∀ m : V,
        ((G.degree m : ℝ) / (G.totalVol : ℝ)) *
          ((∑ α : Fin (t₀ + 1) → V,
              if α 0 = u ∧ α (Fin.last t₀) = m then lazyWalkWeight G t₀ α else 0) /
            (lazyWalkMat G ^ t₀) u m) *
          ((∑ β : Fin (t₀ + 1) → V,
              if β 0 = π u ∧ β (Fin.last t₀) = m then lazyWalkWeight G t₀ β else 0) /
            (lazyWalkMat G ^ t₀) (π u) m) =
        ∑ p : (Fin (t₀ + 1) → V) × (Fin (t₀ + 1) → V),
          if p.1 (Fin.last t₀) = m then pairWeight G π t₀ u p else 0 := by
      intro m
      rw [Fintype.sum_prod_type, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      unfold pairWeight
      by_cases hm : α (Fin.last t₀) = m
      · subst hm
        by_cases h1 : α 0 = u
        · by_cases h2 : β 0 = π u
          · by_cases h3 : β (Fin.last t₀) = α (Fin.last t₀)
            · simp only [h1, h2, h3, and_self, ↓reduceIte]
            · simp only [h1, h2, h3, Ne.symm h3, and_false, ↓reduceIte, zero_div, mul_zero]
          · simp only [h1, h2, false_and, and_false, ↓reduceIte, zero_div, mul_zero]
        · simp only [h1, false_and, ↓reduceIte, zero_div, mul_zero, zero_mul]
      · simp only [hm, and_false, ↓reduceIte, zero_div, mul_zero, zero_mul]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp
  rw [hsplit]
  have hterm : ∀ m : V,
      ((G.degree m : ℝ) / (G.totalVol : ℝ)) *
        ((∑ α : Fin (t₀ + 1) → V,
            if α 0 = u ∧ α (Fin.last t₀) = m then lazyWalkWeight G t₀ α else 0) /
          (lazyWalkMat G ^ t₀) u m) *
        ((∑ β : Fin (t₀ + 1) → V,
            if β 0 = π u ∧ β (Fin.last t₀) = m then lazyWalkWeight G t₀ β else 0) /
          (lazyWalkMat G ^ t₀) (π u) m) =
      (G.degree m : ℝ) / (G.totalVol : ℝ) := by
    intro m
    rw [sum_lazyWalkWeight_eq_pow, sum_lazyWalkWeight_eq_pow]
    have hdm : (0 : ℝ) < (G.degree m : ℝ) := by
      exact_mod_cast degree_pos_of_connected hconn hcard m
    have hP1 : 0 < (lazyWalkMat G ^ t₀) u m :=
      lt_of_lt_of_le (by positivity) (lazyWalkMat_pow_mixing hconn hcard t₀ ht₀ u m)
    have hP2 : 0 < (lazyWalkMat G ^ t₀) (π u) m :=
      lt_of_lt_of_le (by positivity) (lazyWalkMat_pow_mixing hconn hcard t₀ ht₀ (π u) m)
    rw [div_self hP1.ne', div_self hP2.ne', mul_one, mul_one]
  simp_rw [hterm, ← Finset.sum_div]
  have hsum : (∑ m : V, (G.degree m : ℝ)) = (G.totalVol : ℝ) := by
    simp [SimpleGraph.totalVol, SimpleGraph.vol]
  rw [hsum, div_self hvol_pos.ne']

/-- Marginal visit probability bound on a single leg and step `j`. -/
private theorem sum_pairWeight_leg1_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (π : Equiv.Perm V) (t₀ : ℕ)
    (ht₀ : (2 / G.normSpectralGap) * Real.log (2 * (Fintype.card V : ℝ) ^ 2) ≤ (t₀ : ℝ))
    (u w : V) (j : Fin (t₀ + 1)) :
    (∑ p : (Fin (t₀ + 1) → V) × (Fin (t₀ + 1) → V),
      if p.1 j = w then pairWeight G π t₀ u p else 0) ≤
    2 * (lazyWalkMat G ^ j.1) u w := by
  have hvol_pos : (0 : ℝ) < (G.totalVol : ℝ) := totalVol_pos_of_connected hconn hcard
  have hsplit : (∑ p : (Fin (t₀ + 1) → V) × (Fin (t₀ + 1) → V),
      if p.1 j = w then pairWeight G π t₀ u p else 0) =
      ∑ m : V, ((G.degree m : ℝ) / (G.totalVol : ℝ)) *
        ((∑ α : Fin (t₀ + 1) → V,
            if α 0 = u ∧ α (Fin.last t₀) = m ∧ α j = w then lazyWalkWeight G t₀ α else 0) /
          (lazyWalkMat G ^ t₀) u m) *
        ((∑ β : Fin (t₀ + 1) → V,
            if β 0 = π u ∧ β (Fin.last t₀) = m then lazyWalkWeight G t₀ β else 0) /
          (lazyWalkMat G ^ t₀) (π u) m) := by
    have hstep : ∀ m : V,
        ((G.degree m : ℝ) / (G.totalVol : ℝ)) *
          ((∑ α : Fin (t₀ + 1) → V,
              if α 0 = u ∧ α (Fin.last t₀) = m ∧ α j = w then lazyWalkWeight G t₀ α else 0) /
            (lazyWalkMat G ^ t₀) u m) *
          ((∑ β : Fin (t₀ + 1) → V,
              if β 0 = π u ∧ β (Fin.last t₀) = m then lazyWalkWeight G t₀ β else 0) /
            (lazyWalkMat G ^ t₀) (π u) m) =
        ∑ p : (Fin (t₀ + 1) → V) × (Fin (t₀ + 1) → V),
          if p.1 (Fin.last t₀) = m then
            (if p.1 j = w then pairWeight G π t₀ u p else 0) else 0 := by
      intro m
      rw [Fintype.sum_prod_type, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      unfold pairWeight
      by_cases hm : α (Fin.last t₀) = m
      · subst hm
        by_cases hj : α j = w
        · simp only [hj, ↓reduceIte]
          by_cases h1 : α 0 = u
          · by_cases h2 : β 0 = π u
            · by_cases h3 : β (Fin.last t₀) = α (Fin.last t₀)
              · simp only [h1, h2, h3, and_self, ↓reduceIte]
              · simp only [h1, h2, h3, Ne.symm h3, and_false, ↓reduceIte, zero_div, mul_zero]
            · simp only [h1, h2, false_and, and_false, ↓reduceIte, zero_div, mul_zero]
          · simp only [h1, false_and, ↓reduceIte, zero_div, mul_zero, zero_mul]
        · simp only [hj, and_false, ↓reduceIte, zero_div, mul_zero, zero_mul]
      · simp only [hm, and_false, false_and, ↓reduceIte, zero_div, mul_zero, zero_mul]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp
  rw [hsplit]
  have hle_sum : (∑ m : V, ((G.degree m : ℝ) / (G.totalVol : ℝ)) *
      ((∑ α : Fin (t₀ + 1) → V,
          if α 0 = u ∧ α (Fin.last t₀) = m ∧ α j = w then lazyWalkWeight G t₀ α else 0) /
        (lazyWalkMat G ^ t₀) u m) *
      ((∑ β : Fin (t₀ + 1) → V,
          if β 0 = π u ∧ β (Fin.last t₀) = m then lazyWalkWeight G t₀ β else 0) /
        (lazyWalkMat G ^ t₀) (π u) m)) ≤
      ∑ m : V, 2 * ((lazyWalkMat G ^ j.1) u w * (lazyWalkMat G ^ (t₀ - j.1)) w m) := by
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [sum_lazyWalkWeight_hit_eq, sum_lazyWalkWeight_eq_pow]
    have hdm : (0 : ℝ) < (G.degree m : ℝ) := by
      exact_mod_cast degree_pos_of_connected hconn hcard m
    have hmix1 := lazyWalkMat_pow_mixing hconn hcard t₀ ht₀ u m
    have hmix2 := lazyWalkMat_pow_mixing hconn hcard t₀ ht₀ (π u) m
    have hP1 : 0 < (lazyWalkMat G ^ t₀) u m := lt_of_lt_of_le (by positivity) hmix1
    have hP2 : 0 < (lazyWalkMat G ^ t₀) (π u) m := lt_of_lt_of_le (by positivity) hmix2
    rw [div_self hP2.ne', mul_one]
    have hratio : ((G.degree m : ℝ) / (G.totalVol : ℝ)) / (lazyWalkMat G ^ t₀) u m ≤ 2 := by
      rw [div_le_iff₀ hP1]; linarith
    have hprod_nn : 0 ≤ (lazyWalkMat G ^ j.1) u w * (lazyWalkMat G ^ (t₀ - j.1)) w m :=
      mul_nonneg (lazyWalkMat_pow_nonneg G j.1 u w) (lazyWalkMat_pow_nonneg G (t₀ - j.1) w m)
    calc ((G.degree m : ℝ) / (G.totalVol : ℝ)) *
          ((lazyWalkMat G ^ j.1) u w * (lazyWalkMat G ^ (t₀ - j.1)) w m /
            (lazyWalkMat G ^ t₀) u m)
        = (((G.degree m : ℝ) / (G.totalVol : ℝ)) / (lazyWalkMat G ^ t₀) u m) *
          ((lazyWalkMat G ^ j.1) u w * (lazyWalkMat G ^ (t₀ - j.1)) w m) := by ring
      _ ≤ 2 * ((lazyWalkMat G ^ j.1) u w * (lazyWalkMat G ^ (t₀ - j.1)) w m) :=
          mul_le_mul_of_nonneg_right hratio hprod_nn
  refine hle_sum.trans_eq ?_
  simp_rw [← mul_assoc, ← Finset.mul_sum]
  rw [lazyWalkMat_pow_row_sum hconn hcard (t₀ - j.1) w, mul_one]

private theorem sum_pairWeight_leg2_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (π : Equiv.Perm V) (t₀ : ℕ)
    (ht₀ : (2 / G.normSpectralGap) * Real.log (2 * (Fintype.card V : ℝ) ^ 2) ≤ (t₀ : ℝ))
    (u w : V) (j : Fin (t₀ + 1)) :
    (∑ p : (Fin (t₀ + 1) → V) × (Fin (t₀ + 1) → V),
      if p.2 j = w then pairWeight G π t₀ u p else 0) ≤
    2 * (lazyWalkMat G ^ j.1) (π u) w := by
  have hswap : (∑ p : (Fin (t₀ + 1) → V) × (Fin (t₀ + 1) → V),
      if p.2 j = w then pairWeight G π t₀ u p else 0) =
      ∑ p : (Fin (t₀ + 1) → V) × (Fin (t₀ + 1) → V),
        if p.1 j = w then pairWeight G π.symm t₀ (π u) p else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    unfold pairWeight
    dsimp only
    simp only [Equiv.symm_apply_apply]
    by_cases hj : α j = w
    · simp only [hj, ↓reduceIte]
      by_cases h1 : β 0 = u
      · by_cases h2 : α 0 = π u
        · by_cases h3 : β (Fin.last t₀) = α (Fin.last t₀)
          · simp only [h1, h2, h3, and_self, ↓reduceIte]
            have hdeg : (G.degree (β (Fin.last t₀)) : ℝ) = (G.degree (α (Fin.last t₀)) : ℝ) :=
              congrArg (fun v ↦ (G.degree v : ℝ)) h3
            rw [hdeg]; ring
          · simp only [h1, h2, h3, Ne.symm h3, and_false, ↓reduceIte]
        · simp only [h1, h2, false_and, and_false, ↓reduceIte]
      · simp only [h1, false_and, and_false, ↓reduceIte]
    · simp only [hj, ↓reduceIte]
  rw [hswap]
  exact sum_pairWeight_leg1_le hconn hcard π.symm t₀ ht₀ (π u) w j

/-- Total expected vertex congestion at `w` under the Valiant bridge distribution is at most
`4 * (t₀ + 1) * degRatio G`. -/
private theorem sum_expected_hits_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (π : Equiv.Perm V) (t₀ : ℕ)
    (ht₀ : (2 / G.normSpectralGap) * Real.log (2 * (Fintype.card V : ℝ) ^ 2) ≤ (t₀ : ℝ))
    (w : V) :
    (∑ u : V, ∑ p : (Fin (t₀ + 1) → V) × (Fin (t₀ + 1) → V),
      if pairHits p w then pairWeight G π t₀ u p else 0) ≤
    4 * ((t₀ + 1 : ℕ) : ℝ) * degRatio G := by
  classical
  have hu_le : ∀ u : V,
      (∑ p : (Fin (t₀ + 1) → V) × (Fin (t₀ + 1) → V),
        if pairHits p w then pairWeight G π t₀ u p else 0) ≤
      (∑ j : Fin (t₀ + 1), 2 * (lazyWalkMat G ^ j.1) u w) +
      (∑ j : Fin (t₀ + 1), 2 * (lazyWalkMat G ^ j.1) (π u) w) := by
    intro u
    have hpt : ∀ p : (Fin (t₀ + 1) → V) × (Fin (t₀ + 1) → V),
        (if pairHits p w then pairWeight G π t₀ u p else 0) ≤
        (∑ j : Fin (t₀ + 1), if p.1 j = w then pairWeight G π t₀ u p else 0) +
        (∑ j : Fin (t₀ + 1), if p.2 j = w then pairWeight G π t₀ u p else 0) := by
      intro p
      have hnn := pairWeight_nonneg hconn hcard π t₀ ht₀ u p
      by_cases hh : pairHits p w
      · simp only [hh, ↓reduceIte]
        rcases hh with ⟨j₀, hj₀⟩ | ⟨j₀, hj₀⟩
        · have h1 : pairWeight G π t₀ u p ≤
              ∑ j : Fin (t₀ + 1), if p.1 j = w then pairWeight G π t₀ u p else 0 := by
            have := Finset.single_le_sum (f := fun j : Fin (t₀ + 1) ↦
                if p.1 j = w then pairWeight G π t₀ u p else 0)
              (fun j _ ↦ by split_ifs <;> linarith) (Finset.mem_univ j₀)
            simpa [hj₀] using this
          have h2 : 0 ≤ ∑ j : Fin (t₀ + 1), if p.2 j = w then pairWeight G π t₀ u p else 0 :=
            Finset.sum_nonneg fun j _ ↦ by split_ifs <;> linarith
          linarith
        · have h1 : 0 ≤ ∑ j : Fin (t₀ + 1), if p.1 j = w then pairWeight G π t₀ u p else 0 :=
            Finset.sum_nonneg fun j _ ↦ by split_ifs <;> linarith
          have h2 : pairWeight G π t₀ u p ≤
              ∑ j : Fin (t₀ + 1), if p.2 j = w then pairWeight G π t₀ u p else 0 := by
            have := Finset.single_le_sum (f := fun j : Fin (t₀ + 1) ↦
                if p.2 j = w then pairWeight G π t₀ u p else 0)
              (fun j _ ↦ by split_ifs <;> linarith) (Finset.mem_univ j₀)
            simpa [hj₀] using this
          linarith
      · simp only [hh, ↓reduceIte]
        exact add_nonneg (Finset.sum_nonneg fun j _ ↦ by split_ifs <;> linarith)
          (Finset.sum_nonneg fun j _ ↦ by split_ifs <;> linarith)
    calc (∑ p, if pairHits p w then pairWeight G π t₀ u p else 0)
        ≤ ∑ p, ((∑ j : Fin (t₀ + 1), if p.1 j = w then pairWeight G π t₀ u p else 0) +
                (∑ j : Fin (t₀ + 1), if p.2 j = w then pairWeight G π t₀ u p else 0)) :=
          Finset.sum_le_sum fun p _ ↦ hpt p
      _ = (∑ j : Fin (t₀ + 1), ∑ p, if p.1 j = w then pairWeight G π t₀ u p else 0) +
          (∑ j : Fin (t₀ + 1), ∑ p, if p.2 j = w then pairWeight G π t₀ u p else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          conv_lhs => arg 2; rw [Finset.sum_comm]
      _ ≤ (∑ j : Fin (t₀ + 1), 2 * (lazyWalkMat G ^ j.1) u w) +
          (∑ j : Fin (t₀ + 1), 2 * (lazyWalkMat G ^ j.1) (π u) w) :=
          add_le_add
            (Finset.sum_le_sum fun j _ ↦ sum_pairWeight_leg1_le hconn hcard π t₀ ht₀ u w j)
            (Finset.sum_le_sum fun j _ ↦ sum_pairWeight_leg2_le hconn hcard π t₀ ht₀ u w j)
  calc (∑ u : V, ∑ p, if pairHits p w then pairWeight G π t₀ u p else 0)
      ≤ ∑ u : V, ((∑ j : Fin (t₀ + 1), 2 * (lazyWalkMat G ^ j.1) u w) +
                  (∑ j : Fin (t₀ + 1), 2 * (lazyWalkMat G ^ j.1) (π u) w)) :=
        Finset.sum_le_sum fun u _ ↦ hu_le u
    _ = (∑ j : Fin (t₀ + 1), 2 * ∑ u : V, (lazyWalkMat G ^ j.1) u w) +
        (∑ j : Fin (t₀ + 1), 2 * ∑ u : V, (lazyWalkMat G ^ j.1) (π u) w) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        conv_lhs => arg 2; rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
    _ = (∑ j : Fin (t₀ + 1), 2 * ∑ u : V, (lazyWalkMat G ^ j.1) u w) +
        (∑ j : Fin (t₀ + 1), 2 * ∑ u : V, (lazyWalkMat G ^ j.1) u w) := by
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1; exact Equiv.sum_comp π (fun u ↦ (lazyWalkMat G ^ j.1) u w)
    _ ≤ (∑ _j : Fin (t₀ + 1), 2 * degRatio G) + (∑ _j : Fin (t₀ + 1), 2 * degRatio G) := by
        refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) (Finset.sum_le_sum fun j _ ↦ ?_)
        · exact mul_le_mul_of_nonneg_left (lazyWalkMat_pow_col_sum_le hconn hcard j.1 w)
            (by norm_num)
        · exact mul_le_mul_of_nonneg_left (lazyWalkMat_pow_col_sum_le hconn hcard j.1 w)
            (by norm_num)
    _ = 4 * ((t₀ + 1 : ℕ) : ℝ) * degRatio G := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Elementary finite-sum MGF Chernoff derandomization (`2 ^ X = 1 + X ≤ exp X`): produces
deterministic simple paths `P u : G.Walk u (π u)` of length `≤ 2 * t₀` with every vertex visited
by at most `⌈8 * (t₀ + 1) * degRatio G + 2 * log N⌉ + 1` paths. -/
private theorem exists_low_congestion_paths {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (π : Equiv.Perm V) (t₀ : ℕ)
    (ht₀ : (2 / G.normSpectralGap) * Real.log (2 * (Fintype.card V : ℝ) ^ 2) ≤ (t₀ : ℝ)) :
    let K : ℕ := Nat.ceil (8 * ((t₀ + 1 : ℕ) : ℝ) * degRatio G +
      2 * Real.log (Fintype.card V : ℝ)) + 1
    ∃ P : ∀ u : V, G.Walk u (π u),
      (∀ u, (P u).IsPath) ∧
      (∀ u, (P u).length ≤ 2 * t₀) ∧
      (∀ w : V, (Finset.univ.filter fun u : V ↦ w ∈ (P u).support).card ≤ K) := by
  classical
  intro K
  let Q := (Fin (t₀ + 1) → V) × (Fin (t₀ + 1) → V)
  let W (f : V → Q) : ℝ := ∏ u : V, pairWeight G π t₀ u (f u)
  have hW_nn : ∀ f : V → Q, 0 ≤ W f := fun f ↦
    Finset.prod_nonneg fun u _ ↦ pairWeight_nonneg hconn hcard π t₀ ht₀ u (f u)
  have hW_sum : ∑ f : V → Q, W f = 1 := by
    have h := (Fintype.prod_sum (fun u (p : Q) ↦ pairWeight G π t₀ u p)).symm
    rw [show (∑ f : V → Q, W f) = ∑ f : V → Q, ∏ u : V, pairWeight G π t₀ u (f u) from rfl, h]
    refine Finset.prod_eq_one fun u _ ↦ sum_pairWeight_eq_one hconn hcard π t₀ ht₀ u
  -- Moment generating function bound for each vertex `w`
  let cong (f : V → Q) (w : V) : ℕ := (Finset.univ.filter fun u : V ↦ pairHits (f u) w).card
  have hmgf : ∀ w : V,
      (∑ f : V → Q, W f * (2 : ℝ) ^ (cong f w)) ≤
        Real.exp (4 * ((t₀ + 1 : ℕ) : ℝ) * degRatio G) := by
    intro w
    have hfac : (∑ f : V → Q, W f * (2 : ℝ) ^ (cong f w)) =
        ∏ u : V, ∑ p : Q, pairWeight G π t₀ u p * (if pairHits p w then (2 : ℝ) else 1) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      have hpow : (∏ u : V, if pairHits (f u) w then (2 : ℝ) else 1) =
          (2 : ℝ) ^ (cong f w) := by
        rw [← Finset.prod_filter, Finset.prod_const]
      exact hpow.symm
    rw [hfac]
    have hprod_le : (∏ u : V, ∑ p : Q,
          pairWeight G π t₀ u p * (if pairHits p w then (2 : ℝ) else 1)) ≤
        ∏ u : V, Real.exp (∑ p : Q, if pairHits p w then pairWeight G π t₀ u p else 0) := by
      have hterm_nn : ∀ u : V, 0 ≤ ∑ p : Q,
          pairWeight G π t₀ u p * (if pairHits p w then (2 : ℝ) else 1) := fun u ↦
        Finset.sum_nonneg fun p _ ↦ by
          have := pairWeight_nonneg hconn hcard π t₀ ht₀ u p
          split_ifs <;> positivity
      have hterm_le : ∀ u : V, (∑ p : Q,
          pairWeight G π t₀ u p * (if pairHits p w then (2 : ℝ) else 1)) ≤
          Real.exp (∑ p : Q, if pairHits p w then pairWeight G π t₀ u p else 0) := fun u ↦ by
        have hsplit_u : (∑ p : Q,
            pairWeight G π t₀ u p * (if pairHits p w then (2 : ℝ) else 1)) =
            (∑ p : Q, pairWeight G π t₀ u p) +
            (∑ p : Q, if pairHits p w then pairWeight G π t₀ u p else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs <;> ring
        rw [hsplit_u, sum_pairWeight_eq_one hconn hcard π t₀ ht₀ u]
        linarith [Real.add_one_le_exp (∑ p : Q, if pairHits p w then pairWeight G π t₀ u p else 0)]
      have hgen : ∀ s : Finset V,
          (∏ u ∈ s, ∑ p : Q, pairWeight G π t₀ u p * (if pairHits p w then (2 : ℝ) else 1)) ≤
          ∏ u ∈ s, Real.exp (∑ p : Q, if pairHits p w then pairWeight G π t₀ u p else 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hterm_le a) ih (Finset.prod_nonneg fun u _ ↦ hterm_nn u)
            (Real.exp_pos _).le
      exact hgen Finset.univ
    refine hprod_le.trans ?_
    rw [← Real.exp_sum]
    exact Real.exp_le_exp.mpr (sum_expected_hits_le hconn hcard π t₀ ht₀ w)
  -- Show `2 ^ K > N * exp (4 * (t₀ + 1) * degRatio G)` using `log 2 > 1 / 2`
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : Real.exp ((1 : ℝ) / 2) < 2 := by
      have hpos : (0 : ℝ) < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
      have h2 : Real.exp ((1 : ℝ) / 2) * Real.exp ((1 : ℝ) / 2) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hsq
    rwa [Real.log_exp] at hlog
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have h2K_gt : (Fintype.card V : ℝ) * Real.exp (4 * ((t₀ + 1 : ℕ) : ℝ) * degRatio G) <
      (2 : ℝ) ^ K := by
    have hK_ge : 8 * ((t₀ + 1 : ℕ) : ℝ) * degRatio G + 2 * Real.log (Fintype.card V : ℝ) + 1 ≤
        (K : ℝ) := by
      have hc := Nat.le_ceil
        (8 * ((t₀ + 1 : ℕ) : ℝ) * degRatio G + 2 * Real.log (Fintype.card V : ℝ))
      have hK_eq : (K : ℝ) = (Nat.ceil (8 * ((t₀ + 1 : ℕ) : ℝ) * degRatio G +
          2 * Real.log (Fintype.card V : ℝ)) : ℝ) + 1 := by
        dsimp only [K]; norm_cast
      linarith
    have hK_pos : (0 : ℝ) < (K : ℝ) := by
      dsimp only [K]; positivity
    have hlt_exp : 4 * ((t₀ + 1 : ℕ) : ℝ) * degRatio G + Real.log (Fintype.card V : ℝ) <
        (K : ℝ) * Real.log 2 := by nlinarith
    have hexp := Real.exp_lt_exp.mpr hlt_exp
    rw [Real.exp_add, Real.exp_log hN_pos, mul_comm (Real.exp _),
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
    exact hexp
  -- Union bound over all `w : V`
  have hbad_lt : (∑ f : V → Q, if ∃ w : V, K ≤ cong f w then W f else 0) < 1 := by
    have h1 : (∑ f : V → Q, if ∃ w : V, K ≤ cong f w then W f else 0) ≤
        ∑ w : V, ∑ f : V → Q, if K ≤ cong f w then W f else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun f _ ↦ ?_
      by_cases h : ∃ w : V, K ≤ cong f w
      · simp only [h, ↓reduceIte]
        rcases h with ⟨w₀, hw₀⟩
        have := Finset.single_le_sum (f := fun w : V ↦ if K ≤ cong f w then W f else 0)
          (fun w _ ↦ by split_ifs <;> linarith [hW_nn f]) (Finset.mem_univ w₀)
        simpa [hw₀] using this
      · simp only [h, ↓reduceIte]
        exact Finset.sum_nonneg fun w _ ↦ by split_ifs <;> linarith [hW_nn f]
    have hmarkov : ∀ w : V,
        (∑ f : V → Q, if K ≤ cong f w then W f else 0) ≤
          Real.exp (4 * ((t₀ + 1 : ℕ) : ℝ) * degRatio G) / (2 : ℝ) ^ K := by
      intro w
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
      calc (∑ f : V → Q, if K ≤ cong f w then W f else 0) * (2 : ℝ) ^ K
          = ∑ f : V → Q, (if K ≤ cong f w then W f else 0) * (2 : ℝ) ^ K := Finset.sum_mul ..
        _ ≤ ∑ f : V → Q, W f * (2 : ℝ) ^ (cong f w) := by
            refine Finset.sum_le_sum fun f _ ↦ ?_
            split_ifs with hK
            · exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hK) (hW_nn f)
            · rw [zero_mul]; exact mul_nonneg (hW_nn f) (by positivity)
        _ ≤ Real.exp (4 * ((t₀ + 1 : ℕ) : ℝ) * degRatio G) := hmgf w
    have h2 : (∑ w : V, ∑ f : V → Q, if K ≤ cong f w then W f else 0) ≤
        (Fintype.card V : ℝ) *
          (Real.exp (4 * ((t₀ + 1 : ℕ) : ℝ) * degRatio G) / (2 : ℝ) ^ K) := by
      calc (∑ w : V, ∑ f : V → Q, if K ≤ cong f w then W f else 0)
          ≤ ∑ _w : V, (Real.exp (4 * ((t₀ + 1 : ℕ) : ℝ) * degRatio G) / (2 : ℝ) ^ K) :=
            Finset.sum_le_sum fun w _ ↦ hmarkov w
        _ = (Fintype.card V : ℝ) *
              (Real.exp (4 * ((t₀ + 1 : ℕ) : ℝ) * degRatio G) / (2 : ℝ) ^ K) := by simp
    have h3 : (Fintype.card V : ℝ) *
        (Real.exp (4 * ((t₀ + 1 : ℕ) : ℝ) * degRatio G) / (2 : ℝ) ^ K) < 1 := by
      rw [mul_div_assoc', div_lt_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
      exact h2K_gt
    exact (h1.trans h2).trans_lt h3
  -- Extract a good `f : V → Q` with `0 < W f` and `∀ w, cong f w < K`
  have hex : ∃ f : V → Q, 0 < W f ∧ ∀ w : V, cong f w ≤ K := by
    by_contra hall
    push Not at hall
    have hge : 1 ≤ ∑ f : V → Q, if ∃ w : V, K ≤ cong f w then W f else 0 := by
      rw [← hW_sum]
      refine Finset.sum_le_sum fun f _ ↦ ?_
      by_cases hf : 0 < W f
      · rcases hall f hf with ⟨w, hw⟩
        have hexw : ∃ w : V, K ≤ cong f w := ⟨w, le_of_lt hw⟩
        simp only [hexw, ↓reduceIte, le_refl]
      · have h0 : W f = 0 := le_antisymm (not_lt.mp hf) (hW_nn f)
        rw [h0]; split_ifs <;> linarith
    linarith
  rcases hex with ⟨f, hWf_pos, hcong_le⟩
  have hpw_pos : ∀ u : V, 0 < pairWeight G π t₀ u (f u) := by
    intro u
    by_contra hle
    have h0 : pairWeight G π t₀ u (f u) = 0 :=
      le_antisymm (not_lt.mp hle) (pairWeight_nonneg hconn hcard π t₀ ht₀ u (f u))
    have hW0 : W f = 0 := Finset.prod_eq_zero (Finset.mem_univ u) h0
    linarith
  have hvalid : ∀ u : V,
      (f u).1 0 = u ∧ (f u).2 0 = π u ∧ (f u).1 (Fin.last t₀) = (f u).2 (Fin.last t₀) ∧
      0 < lazyWalkWeight G t₀ (f u).1 ∧ 0 < lazyWalkWeight G t₀ (f u).2 := by
    intro u
    have hp := hpw_pos u
    unfold pairWeight at hp
    split_ifs at hp with hcond
    · rcases hcond with ⟨h1, h2, h3⟩
      have hw1 : 0 < lazyWalkWeight G t₀ (f u).1 := by
        by_contra hle
        have h0 := le_antisymm (not_lt.mp hle) (lazyWalkWeight_nonneg G t₀ (f u).1)
        simp [h0] at hp
      have hw2 : 0 < lazyWalkWeight G t₀ (f u).2 := by
        by_contra hle
        have h0 := le_antisymm (not_lt.mp hle) (lazyWalkWeight_nonneg G t₀ (f u).2)
        simp [h0] at hp
      exact ⟨h1, h2, h3, hw1, hw2⟩
    · exact (lt_irrefl 0 hp).elim
  -- Build simple paths `(walk1.append walk2.reverse).bypass`
  let Wwalk (u : V) : G.Walk u (π u) :=
    let w1 := (lazyWalkToWalk t₀ (f u).1 (hvalid u).2.2.2.1).1
    let w2 := (lazyWalkToWalk t₀ (f u).2 (hvalid u).2.2.2.2).1
    (w1.copy (hvalid u).1 rfl).append (w2.reverse.copy (hvalid u).2.2.1.symm (hvalid u).2.1)
  refine ⟨fun u ↦ (Wwalk u).bypass, fun u ↦ (Wwalk u).bypass_isPath, fun u ↦ ?_, fun w ↦ ?_⟩
  · have hlen1 := (lazyWalkToWalk t₀ (f u).1 (hvalid u).2.2.2.1).2.1
    have hlen2 := (lazyWalkToWalk t₀ (f u).2 (hvalid u).2.2.2.2).2.1
    calc ((Wwalk u).bypass).length
        ≤ (Wwalk u).length := Walk.length_bypass_le_length _
      _ ≤ 2 * t₀ := by
          simp only [Wwalk, Walk.length_append, Walk.length_copy, Walk.length_reverse]
          omega
  · have hsub : (Finset.univ.filter fun u : V ↦ w ∈ ((Wwalk u).bypass).support) ⊆
        Finset.univ.filter fun u : V ↦ pairHits (f u) w := by
      intro u hu
      have hw_mem := Walk.support_bypass_subset_support (Wwalk u) (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [Wwalk] at hw_mem
      rw [Walk.support_append, List.mem_append] at hw_mem
      rcases hw_mem with h1 | h2
      · rw [Walk.support_copy] at h1
        exact Or.inl ((lazyWalkToWalk t₀ (f u).1 (hvalid u).2.2.2.1).2.2 w h1)
      · have h2' := List.mem_of_mem_tail h2
        rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at h2'
        exact Or.inr ((lazyWalkToWalk t₀ (f u).2 (hvalid u).2.2.2.2).2.2 w h2')
    exact (Finset.card_le_card hsub).trans (hcong_le w)

end ValiantRouting

/-! ### 3. Theorem 6.5 (`expander`), Eq. (29), and Unnormalized Laplacian Disproof -/

section ExpanderTheorems

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **Theorem 6.5 (`expander`, normalized Laplacian)**: on any connected finite graph `G` with
`N ≥ 2` vertices, normalized Laplacian spectral gap `G.normSpectralGap`, and degree ratio
`degRatio G`, every permutation `π` can be swap-routed (with `2 ≤ a` ancillas) in depth
`≤ 12000 * (degRatio G / (G.normSpectralGap)^2) * (log N)^2`. -/
theorem swapRoutingTime_le_expander {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) {a : ℕ} (ha : 2 ≤ a) (π : Equiv.Perm V) :
    (swapRoutingTime G a π : ℝ) ≤
      12000 * (degRatio G / G.normSpectralGap ^ 2) * (Real.log (Fintype.card V : ℝ)) ^ 2 := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  set N : ℝ := (Fintype.card V : ℝ)
  set lam : ℝ := G.normSpectralGap
  set d : ℝ := degRatio G
  have hN2 : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hcard
  have hlam_pos : 0 < lam := by
    have hvol_pos : (0 : ℝ) < (G.totalVol : ℝ) := totalVol_pos_of_connected hconn hcard
    have hcond_pos : 0 < G.conductance :=
      lt_of_lt_of_le (by positivity) (G.two_div_totalVol_le_conductance hconn)
    exact lt_of_lt_of_le (by positivity) G.conductance_sq_div_two_le_normSpectralGap
  have hlam_le2 : lam ≤ 2 := G.normSpectralGap_le_two
  have hd_ge1 : 1 ≤ d := one_le_degRatio hconn hcard
  let t₀ : ℕ := Nat.ceil ((2 / lam) * Real.log (2 * N ^ 2))
  have ht₀ : (2 / lam) * Real.log (2 * N ^ 2) ≤ (t₀ : ℝ) := Nat.le_ceil _
  obtain ⟨P, hpath, hlen, hcong⟩ := exists_low_congestion_paths hconn hcard π t₀ ht₀
  let K : ℕ := Nat.ceil (8 * ((t₀ + 1 : ℕ) : ℝ) * d + 2 * Real.log N) + 1
  have hrt_nat : swapRoutingTime G a π ≤ 3 * (2 * t₀ + 1) * K + 2 * t₀ + 1 :=
    swapRoutingTime_le_of_paths_congestion P (2 * t₀) K (ha := ha) hpath hlen hcong
  have hrt_real : (swapRoutingTime G a π : ℝ) ≤
      3 * ((2 * (t₀ : ℝ) + 1) * (K : ℝ)) + (2 * (t₀ : ℝ) + 1) := by
    have h1 : (swapRoutingTime G a π : ℝ) ≤ ((3 * (2 * t₀ + 1) * K + 2 * t₀ + 1 : ℕ) : ℝ) := by
      exact_mod_cast hrt_nat
    push_cast at h1
    linarith
  -- Elementary log / ratio estimates for `N ≥ 2`, `0 < lam ≤ 2`, `1 ≤ d`
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : Real.exp ((1 : ℝ) / 2) < 2 := by
      have hpos : (0 : ℝ) < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
      have h2 : Real.exp ((1 : ℝ) / 2) * Real.exp ((1 : ℝ) / 2) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hsq
    rwa [Real.log_exp] at hlog
  have hlogN_ge : (1 : ℝ) / 2 < Real.log N :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hN2)
  have hlogN_pos : 0 < Real.log N := by linarith
  have hlog2N2 : Real.log (2 * N ^ 2) ≤ 3 * Real.log N := by
    have h1 : 2 * N ^ 2 ≤ N ^ 3 := by nlinarith
    have h2 : Real.log (2 * N ^ 2) ≤ Real.log (N ^ 3) :=
      Real.log_le_log (by positivity) h1
    simpa [Real.log_pow] using h2
  set L : ℝ := Real.log N / lam
  have hL_pos : 0 < L := div_pos hlogN_pos hlam_pos
  have h2lam : 1 ≤ 2 / lam := by rw [one_le_div hlam_pos]; exact hlam_le2
  have h1_le : 1 ≤ 4 * L := by
    have h1 : 1 ≤ (2 / lam) * (2 * Real.log N) := by nlinarith
    have heq : (2 / lam) * (2 * Real.log N) = 4 * L := by dsimp [L]; ring
    linarith
  have hlog2N2_nn : 0 ≤ Real.log (2 * N ^ 2) := Real.log_nonneg (by nlinarith)
  have ht0_le : (t₀ : ℝ) + 1 ≤ 14 * L := by
    have hceil : (t₀ : ℝ) < (2 / lam) * Real.log (2 * N ^ 2) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hmul : (2 / lam) * Real.log (2 * N ^ 2) ≤ 6 * L := by
      calc (2 / lam) * Real.log (2 * N ^ 2)
          ≤ (2 / lam) * (3 * Real.log N) :=
            mul_le_mul_of_nonneg_left hlog2N2 (by positivity)
        _ = 6 * L := by dsimp [L]; ring
    linarith
  have hL_le : 2 * (t₀ : ℝ) + 1 ≤ 28 * L := by linarith
  have hK_le : (K : ℝ) ≤ 124 * (d * L) := by
    have harg_nn : 0 ≤ 8 * ((t₀ + 1 : ℕ) : ℝ) * d + 2 * Real.log N := by positivity
    have hceil : (Nat.ceil (8 * ((t₀ + 1 : ℕ) : ℝ) * d + 2 * Real.log N) : ℝ) <
        8 * ((t₀ + 1 : ℕ) : ℝ) * d + 2 * Real.log N + 1 := Nat.ceil_lt_add_one harg_nn
    have hK_ub : (K : ℝ) ≤ 8 * ((t₀ : ℝ) + 1) * d + 2 * Real.log N + 2 := by
      dsimp only [K]; push_cast at hceil ⊢; linarith
    have hterm1 : 8 * ((t₀ : ℝ) + 1) * d ≤ 112 * (d * L) := by
      have h1 := mul_le_mul_of_nonneg_right ht0_le (by positivity : 0 ≤ 8 * d)
      nlinarith
    have hterm2 : 2 * Real.log N ≤ 4 * (d * L) := by
      have h1 : Real.log N ≤ 2 * (d * L) := by
        have hmul : 1 ≤ (2 / lam) * d := by nlinarith
        have h2 := mul_le_mul_of_nonneg_right hmul hlogN_pos.le
        have heq : (2 / lam) * d * Real.log N = 2 * (d * L) := by dsimp [L]; ring
        linarith
      linarith
    have hterm3 : 2 ≤ 8 * (d * L) := by
      have h1 : 1 ≤ 4 * (d * L) := by nlinarith
      linarith
    linarith
  have hprod_le : (2 * (t₀ : ℝ) + 1) * (K : ℝ) ≤ 3472 * (d * L ^ 2) := by
    have h1 := mul_le_mul hL_le hK_le (by positivity) (by positivity)
    have heq : 28 * L * (124 * (d * L)) = 3472 * (d * L ^ 2) := by ring
    linarith
  have hlin_le : 2 * (t₀ : ℝ) + 1 ≤ 112 * (d * L ^ 2) := by
    have hfac : 1 ≤ 4 * (d * L) := by nlinarith
    have h1 : 28 * L ≤ 28 * L * (4 * (d * L)) :=
      le_mul_of_one_le_right (by positivity) hfac
    have heq : 28 * L * (4 * (d * L)) = 112 * (d * L ^ 2) := by ring
    linarith
  have hnn_rhs : 0 ≤ d * L ^ 2 := by positivity
  have hrhs_eq : 12000 * (d * L ^ 2) = 12000 * (d / lam ^ 2) * (Real.log N) ^ 2 := by
    dsimp [L]; ring
  linarith

/-- Worst-case swap routing bound from **Theorem 6.5**. -/
theorem worstSwapRoutingTime_le_expander {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) {a : ℕ} (ha : 2 ≤ a) :
    (worstSwapRoutingTime G a : ℝ) ≤
      12000 * (degRatio G / G.normSpectralGap ^ 2) * (Real.log (Fintype.card V : ℝ)) ^ 2 := by
  have hd0 : 0 ≤ degRatio G := le_trans (by norm_num) (one_le_degRatio hconn hcard)
  have hbound_nn : 0 ≤ 12000 * (degRatio G / G.normSpectralGap ^ 2) *
      (Real.log (Fintype.card V : ℝ)) ^ 2 := by positivity
  have hnat : worstSwapRoutingTime G a ≤
      Nat.floor (12000 * (degRatio G / G.normSpectralGap ^ 2) *
        (Real.log (Fintype.card V : ℝ)) ^ 2) :=
    worstSwapRoutingTime_le fun π ↦
      Nat.le_floor (swapRoutingTime_le_expander hconn hcard ha π)
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hbound_nn)

/-- **Section 6.3 Eq. (29)**: worst-case teleportation advantage bounded by normalized spectral
expansion and vertex expansion (`2 ≤ a`). -/
theorem teleAdvantage_le_expander {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) {a : ℕ} (ha : 2 ≤ a) :
    teleAdvantage G a ≤
      12000 * (degRatio G * vertexExpansion G / G.normSpectralGap ^ 2) *
        (Real.log (Fintype.card V : ℝ)) ^ 2 := by
  rw [teleAdvantage_eq]
  have hd0 : 0 ≤ degRatio G := le_trans (by norm_num) (one_le_degRatio hconn hcard)
  have hswap := worstSwapRoutingTime_le_expander hconn hcard ha
  have hc_pos : 0 < vertexExpansion G := vertexExpansion_pos hconn hcard
  have htele := inv_vertexExpansion_le_worstTeleRoutingTime hconn hcard a
  have htele_pos : (0 : ℝ) < (worstTeleRoutingTime G a : ℝ) :=
    lt_of_lt_of_le (by positivity) htele
  calc (worstSwapRoutingTime G a : ℝ) / (worstTeleRoutingTime G a : ℝ)
      ≤ (12000 * (degRatio G / G.normSpectralGap ^ 2) * (Real.log (Fintype.card V : ℝ)) ^ 2) /
          (1 / vertexExpansion G) :=
        div_le_div₀ (by positivity) hswap (by positivity) htele
    _ = 12000 * (degRatio G * vertexExpansion G / G.normSpectralGap ^ 2) *
          (Real.log (Fintype.card V : ℝ)) ^ 2 := by
        field_simp

/-- **Disproof of literal Section 6.3 Eq. (26) + Eq. (28) (`main.tex` L768–796)**: if the
unnormalized combinatorial Laplacian `L_{v,v} = d_v` (`SimpleGraph.algConnectivity`) is used in
place of the normalized Laplacian (`SimpleGraph.normSpectralGap`), then on complete graphs `K_N`
we have `degRatio K_N = 1`, `algConnectivity K_N = N`, and `rt_swap(K_N) ≥ 2` (`N ≥ 3`), while
`(log N)^2 / N^2 → 0`. Hence no universal constant `C` satisfies Eq. (28) with the unnormalized
Laplacian. -/
theorem expander_unnormalized_laplacian_counterexample (C : ℝ) (a : ℕ) :
    ∃ (N : ℕ) (_ : 3 ≤ N),
      C * (degRatio (⊤ : SimpleGraph (Fin N)) /
          ((⊤ : SimpleGraph (Fin N)).algConnectivity) ^ 2) *
          (Real.log (N : ℝ)) ^ 2 <
        (worstSwapRoutingTime (⊤ : SimpleGraph (Fin N)) a : ℝ) := by
  let N : ℕ := max 3 (Nat.ceil (4 * max C 0) + 1)
  have hN3 : 3 ≤ N := le_max_left _ _
  have hN_gt : 4 * max C 0 < (N : ℝ) := by
    have h1 : Nat.ceil (4 * max C 0) + 1 ≤ N := le_max_right _ _
    have h2 : 4 * max C 0 ≤ (Nat.ceil (4 * max C 0) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (4 * max C 0) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
    push_cast at h3
    linarith
  refine ⟨N, hN3, ?_⟩
  have hreg : (⊤ : SimpleGraph (Fin N)).IsRegularOfDegree (N - 1) := by
    intro v
    simp [Fintype.card_fin]
  have hmax : (⊤ : SimpleGraph (Fin N)).maxDegree = N - 1 := by
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    exact hreg.maxDegree_eq
  have hmin : (⊤ : SimpleGraph (Fin N)).minDegree = N - 1 := by
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    exact hreg.minDegree_eq
  have hdeg : degRatio (⊤ : SimpleGraph (Fin N)) = 1 := by
    rw [degRatio_def, hmax, hmin]
    have hpos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
    exact div_self hpos.ne'
  have halg : (⊤ : SimpleGraph (Fin N)).algConnectivity = (N : ℝ) := by
    have h1 := hreg.normSpectralGap_eq (by omega : 0 < N - 1)
    have h2 := SimpleGraph.normSpectralGap_top (V := Fin N) (by simp; omega)
    simp only [Fintype.card_fin] at h2
    have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hsub] at h1
    have hne : (N : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      linarith
    have h3 : (⊤ : SimpleGraph (Fin N)).algConnectivity / ((N : ℝ) - 1) =
        (N : ℝ) / ((N : ℝ) - 1) := h1.symm.trans h2
    exact (div_left_inj₀ hne).mp h3
  have hconn : (⊤ : SimpleGraph (Fin N)).Connected := by
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    exact SimpleGraph.connected_top
  have hrt_ge2 : (2 : ℝ) ≤ (worstSwapRoutingTime (⊤ : SimpleGraph (Fin N)) a : ℝ) := by
    have h1 := two_le_worstLOCCRoutingTime_of_three_le_card hconn (by simp; omega) a
    have h2 := (worstLOCCRoutingTime_le_worstTeleRoutingTime hconn a).trans
      (worstTeleRoutingTime_le_worstSwapRoutingTime hconn a)
    exact_mod_cast h1.trans h2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_le : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN_pos)
    rw [Real.log_sqrt hN_pos.le] at h1
    linarith
  have hlog_nn : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlog_sq : (Real.log (N : ℝ)) ^ 2 ≤ 4 * (N : ℝ) := by
    calc (Real.log (N : ℝ)) ^ 2
        ≤ (2 * Real.sqrt (N : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
      _ = 4 * (Real.sqrt (N : ℝ) ^ 2) := by ring
      _ = 4 * (N : ℝ) := by rw [Real.sq_sqrt hN_pos.le]
  rw [hdeg, halg]
  have h1 : C * (1 / (N : ℝ) ^ 2) * (Real.log (N : ℝ)) ^ 2 ≤
      max C 0 * (1 / (N : ℝ) ^ 2) * (4 * (N : ℝ)) := by
    have hC : C ≤ max C 0 := le_max_left C 0
    have hnn1 : 0 ≤ (1 / (N : ℝ) ^ 2) * (Real.log (N : ℝ)) ^ 2 := by positivity
    calc C * (1 / (N : ℝ) ^ 2) * (Real.log (N : ℝ)) ^ 2
        = C * ((1 / (N : ℝ) ^ 2) * (Real.log (N : ℝ)) ^ 2) := by ring
      _ ≤ max C 0 * ((1 / (N : ℝ) ^ 2) * (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hC hnn1
      _ ≤ max C 0 * ((1 / (N : ℝ) ^ 2) * (4 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog_sq (by positivity)) (le_max_right C 0)
      _ = max C 0 * (1 / (N : ℝ) ^ 2) * (4 * (N : ℝ)) := by ring
  have h2 : max C 0 * (1 / (N : ℝ) ^ 2) * (4 * (N : ℝ)) < 1 := by
    have heq : max C 0 * (1 / (N : ℝ) ^ 2) * (4 * (N : ℝ)) = (4 * max C 0) / (N : ℝ) := by
      field_simp
    rw [heq, div_lt_one hN_pos]
    exact hN_gt
  linarith

end ExpanderTheorems

end Papers.arxiv_2204_04185
