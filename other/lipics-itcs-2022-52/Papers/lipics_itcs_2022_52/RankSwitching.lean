module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Dawar and Gregory Wilsenach, "Lower
   Bounds for Symmetric Circuits for the Determinant", lipics-itcs-2022-52, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.52. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_52.RandomCubicBipartite
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Section 5.2 (Part 2): Rank-Increasing Switching and Theorem 24 (Lemma 27, Theorem 24)

This module completes Section 5.2 by proving:

* `f2Rank_eq_full_iff_odd_perfectMatchings`: a 3-regular bipartite graph `Γ` on `(n, n)` vertices
  has an odd number of perfect matchings iff its `𝔽₂`-biadjacency matrix has full rank `n`.
* `CubicBipartiteGraph.switch` and `isWellConnected_switch`: switching a pair of disjoint
  non-adjacent edges preserves 3-regularity and decreases `k`-well-connectedness by at most `4`.
* **Lemma 27** (`exists_switch_rank_gt_of_zeroSum`): if `A_Γ` has a nonempty zero-sum set `S`
  with `|S| < 2n / 3`, then some switchable edge pair strictly increases `f2Rank`.
* `exists_switch_rank_gt`: unconditional rank-increasing switch for all `n ≥ 9` whenever
  `f2Rank Γ < n` (also handling the boundary case `|S| = 2n / 3`).
* **Theorem 24** (`exists_wellConnected_odd_matchings`): there exists `c > 0` such that for all
  `n ≥ 4`, there is a 3-regular bipartite graph `Γ` on `(n, n)` vertices with an odd number of
  perfect matchings that is `⌊c * n⌋`-well-connected.
* `no_cubicBipartite_odd_matchings_small`: compiling witness showing no such graph exists for
  `n ∈ {1, 2, 3}` (for `n ∈ {1, 2}` no simple 3-regular bipartite graph exists; for `n = 3` the
  unique graph `K_{3,3}` has `6` perfect matchings).
-/

namespace Papers.lipics_itcs_2022_52

open Equiv Equiv.Perm Finset Matrix

public section

/-! ### `𝔽₂`-Rank, Determinant, and Parity of Perfect Matchings -/

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : b = a := by
  have ha : a = 0 ∨ a = 1 := match a with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
  have hb : b = 0 ∨ b = 1 := match b with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

/-- Over `ZMod 2`, `det (f2Matrix Γ)` equals the number of perfect matchings of `Γ` mod 2. -/
theorem det_f2Matrix_eq_card_perfectMatchings {n : ℕ} (Γ : CubicBipartiteGraph n) :
    (f2Matrix Γ).det = (Γ.perfectMatchings.card : ZMod 2) := by
  classical
  rw [Matrix.det_apply]
  have hunit : ∀ s : ℤˣ, ((s : ℤ) : ZMod 2) = 1 := fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl <;> decide
  have hterm : ∀ σ : Perm (Fin n),
      (Perm.sign σ) • ∏ u : Fin n, f2Matrix Γ (σ u) u =
        if ∀ u : Fin n, Γ.adj (σ u) u = true then (1 : ZMod 2) else 0 := fun σ => by
    rw [Units.smul_def, zsmul_eq_mul, hunit (Perm.sign σ), one_mul]
    split_ifs with h
    · exact Finset.prod_eq_one fun u _ => by simp [f2Matrix_apply, h u]
    · push Not at h
      obtain ⟨u, hu⟩ := h
      have hfalse : Γ.adj (σ u) u = false := Bool.eq_false_iff.mpr hu
      exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp [f2Matrix_apply, hfalse])
  rw [Finset.sum_congr rfl fun σ _ => hterm σ]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  -- Biject `{σ : Perm (Fin n) | ∀ u, Γ.adj (σ u) u = true}` with `Γ.perfectMatchings`.
  refine Finset.card_bij (fun σ _ u v => decide (u = σ v)) ?_ ?_ ?_
  · intro σ hσ
    have hadj := (Finset.mem_filter.mp hσ).2
    rw [CubicBipartiteGraph.mem_perfectMatchings]
    refine ⟨?_, ?_, ?_⟩
    · intro u v huv
      have heq : u = σ v := of_decide_eq_true huv
      subst heq; exact hadj v
    · intro u
      have hEq : (Finset.univ.filter fun v : Fin n => decide (u = σ v) = true) = {σ⁻¹ u} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          Finset.mem_singleton]
        exact ⟨fun h => by rw [h, Equiv.Perm.inv_def, σ.symm_apply_apply],
          fun h => by rw [h, Equiv.Perm.inv_def, σ.apply_symm_apply]⟩
      rw [hEq, Finset.card_singleton]
    · intro v
      have hEq : (Finset.univ.filter fun u : Fin n => decide (u = σ v) = true) = {σ v} := by
        ext u; simp
      rw [hEq, Finset.card_singleton]
  · intro σ₁ _ σ₂ _ heq
    refine Equiv.ext fun v => ?_
    have h1 := congrFun (congrFun heq (σ₁ v)) v
    simp only [decide_true] at h1
    exact of_decide_eq_true h1.symm
  · intro M hM
    obtain ⟨_, hsub, hdegL, hdegR⟩ := Finset.mem_filter.mp hM
    have huniqR : ∀ v : Fin n, ∃! u : Fin n, M u v = true := fun v => by
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hdegR v)
      refine ⟨u, ?_, fun u' hu' => ?_⟩
      · have hmem : u ∈ Finset.univ.filter (fun u' => M u' v = true) := by rw [hu]; simp
        exact (Finset.mem_filter.mp hmem).2
      · have hmem : u' ∈ ({u} : Finset (Fin n)) := by rw [← hu]; simp [hu']
        exact Finset.mem_singleton.mp hmem
    let f : Fin n → Fin n := fun v => (huniqR v).choose
    have hf_true : ∀ v, M (f v) v = true := fun v => (huniqR v).choose_spec.1
    have hf_inj : Function.Injective f := fun v₁ v₂ heq => by
      obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp (hdegL (f v₁))
      have h1 : v₁ ∈ ({v₀} : Finset (Fin n)) := by rw [← hv₀]; simp [hf_true v₁]
      have h2 : v₂ ∈ ({v₀} : Finset (Fin n)) := by rw [← hv₀]; simp [heq, hf_true v₂]
      exact (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
    let σ : Perm (Fin n) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => hsub (f v) v (hf_true v)⟩, ?_⟩
    funext u v
    change decide (u = f v) = M u v
    by_cases hu : u = f v
    · subst hu; simp [hf_true v]
    · simp only [hu, decide_false]
      cases hMuv : M u v
      · rfl
      · exact absurd ((huniqR v).choose_spec.2 u hMuv) hu

/-- `f2Rank Γ = n` iff `Γ` has an odd number of perfect matchings. -/
theorem f2Rank_eq_full_iff_odd_perfectMatchings {n : ℕ} (Γ : CubicBipartiteGraph n) :
    f2Rank Γ = n ↔ Odd Γ.perfectMatchings.card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : f2Rank Γ = n ↔ (f2Matrix Γ).det ≠ 0 := by
    have hker : f2Rank Γ = n ↔ LinearMap.ker (f2Matrix Γ).mulVecLin = ⊥ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (f2Matrix Γ).mulVecLin
      rw [Module.finrank_pi (ZMod 2), Fintype.card_fin] at hrn
      constructor
      · intro h
        have h0 : Module.finrank (ZMod 2) (LinearMap.ker (f2Matrix Γ).mulVecLin) = 0 := by
          rw [f2Rank_def] at h; omega
        exact Submodule.finrank_eq_zero.mp h0
      · intro h
        have h0 : Module.finrank (ZMod 2) (LinearMap.ker (f2Matrix Γ).mulVecLin) = 0 := by
          rw [h]; exact finrank_bot _ _
        rw [f2Rank_def]; omega
    rw [hker, LinearMap.ker_eq_bot]
    have hinj :
        Function.Injective (f2Matrix Γ).mulVecLin ↔ Function.Injective (f2Matrix Γ).mulVec :=
      Iff.rfl
    rw [hinj, Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [h1, det_f2Matrix_eq_card_perfectMatchings, ne_eq, ZMod.natCast_eq_zero_iff,
    ← even_iff_two_dvd, Nat.not_even_iff_odd]

/-- For `n ∈ {1, 2, 3}`, no 3-regular simple bipartite graph on `(n, n)` vertices has an odd
number of perfect matchings. -/
theorem no_cubicBipartite_odd_matchings_small :
    ∀ n ∈ ({1, 2, 3} : Finset ℕ), ¬ ∃ Γ : CubicBipartiteGraph n, Odd Γ.perfectMatchings.card := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · rintro ⟨Γ, _⟩
    have h1 := Γ.deg_left 0
    have h2 : (Finset.univ.filter fun v : Fin 1 => Γ.adj 0 v = true).card ≤ 1 :=
      (Finset.card_filter_le _ _).trans (by simp)
    omega
  · rintro ⟨Γ, _⟩
    have h1 := Γ.deg_left 0
    have h2 : (Finset.univ.filter fun v : Fin 2 => Γ.adj 0 v = true).card ≤ 2 :=
      (Finset.card_filter_le _ _).trans (by simp)
    omega
  · rintro ⟨Γ, hodd⟩
    -- Every entry of `Γ.adj` is `true`, so `f2Matrix Γ` is the all-ones `3 × 3` matrix (det 0).
    have hall : ∀ u v : Fin 3, Γ.adj u v = true := fun u v => by
      have hEq : Finset.univ.filter (fun w : Fin 3 => Γ.adj u w = true) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Γ.deg_left u]; simp)
      have hv : v ∈ Finset.univ.filter (fun w : Fin 3 => Γ.adj u w = true) := by rw [hEq]; simp
      exact (Finset.mem_filter.mp hv).2
    have hdet : (f2Matrix Γ).det = 0 := by
      have hM : f2Matrix Γ = Matrix.of (fun _ _ : Fin 3 => (1 : ZMod 2)) := by
        ext u v; simp [f2Matrix_apply, hall u v]
      rw [hM, Matrix.det_fin_three]; decide
    have hne : (f2Matrix Γ).det ≠ 0 := by
      rw [det_f2Matrix_eq_card_perfectMatchings, ne_eq, ZMod.natCast_eq_zero_iff,
        ← even_iff_two_dvd, Nat.not_even_iff_odd]
      exact hodd
    exact hne hdet

/-! ### Edge Switching and Connectivity Preservation -/

/-- A pair of edges `(u₁, v₁)` and `(u₂, v₂)` of `Γ` is *switchable* if they are vertex-disjoint
and neither `(u₁, v₂)` nor `(u₂, v₁)` is an edge of `Γ`. -/
@[expose] def CubicBipartiteGraph.IsSwitchable {n : ℕ} (Γ : CubicBipartiteGraph n)
    (u₁ v₁ u₂ v₂ : Fin n) : Prop :=
  u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
  Γ.adj u₁ v₁ = true ∧ Γ.adj u₂ v₂ = true ∧
  Γ.adj u₁ v₂ = false ∧ Γ.adj u₂ v₁ = false

/-- The 3-regular bipartite graph `Γ̃_{e₁, e₂}` obtained by switching a switchable pair of edges
`e₁ = (u₁, v₁)` and `e₂ = (u₂, v₂)`. -/
@[expose] def CubicBipartiteGraph.switch {n : ℕ} (Γ : CubicBipartiteGraph n)
    (u₁ v₁ u₂ v₂ : Fin n) (h : Γ.IsSwitchable u₁ v₁ u₂ v₂) : CubicBipartiteGraph n where
  adj u v :=
    if (u = u₁ ∧ v = v₁) ∨ (u = u₂ ∧ v = v₂) then false
    else if (u = u₁ ∧ v = v₂) ∨ (u = u₂ ∧ v = v₁) then true
    else Γ.adj u v
  deg_left u := by
    obtain ⟨hu, hv, ha1, ha2, hn1, hn2⟩ := h
    by_cases h1 : u = u₁
    · subst h1
      have hEq : (Finset.univ.filter fun v : Fin n =>
          (if (u = u ∧ v = v₁) ∨ (u = u₂ ∧ v = v₂) then false
           else if (u = u ∧ v = v₂) ∨ (u = u₂ ∧ v = v₁) then true
           else Γ.adj u v) = true) =
          insert v₂ ((Finset.univ.filter fun v => Γ.adj u v = true).erase v₁) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, hu, false_and, or_false]
        by_cases hv1 : v = v₁
        · subst hv1; simp [hv]
        · by_cases hv2 : v = v₂
          · subst hv2; simp [hv1]
          · simp [hv1, hv2]
      rw [hEq, Finset.card_insert_of_notMem, Finset.card_erase_of_mem, Γ.deg_left u]
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩
      · intro hm
        have := (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2
        rw [hn1] at this; exact Bool.false_ne_true this
    · by_cases h2 : u = u₂
      · subst h2
        have hEq : (Finset.univ.filter fun v : Fin n =>
            (if (u = u₁ ∧ v = v₁) ∨ (u = u ∧ v = v₂) then false
             else if (u = u₁ ∧ v = v₂) ∨ (u = u ∧ v = v₁) then true
             else Γ.adj u v) = true) =
            insert v₁ ((Finset.univ.filter fun v => Γ.adj u v = true).erase v₂) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase, h1, false_and, false_or]
          by_cases hv2 : v = v₂
          · subst hv2; simp [hv.symm]
          · by_cases hv1 : v = v₁
            · subst hv1; simp [hv2]
            · simp [hv1, hv2]
        rw [hEq, Finset.card_insert_of_notMem, Finset.card_erase_of_mem, Γ.deg_left u]
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2⟩
        · intro hm
          have := (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2
          rw [hn2] at this; exact Bool.false_ne_true this
      · have hEq : (Finset.univ.filter fun v : Fin n =>
            (if (u = u₁ ∧ v = v₁) ∨ (u = u₂ ∧ v = v₂) then false
             else if (u = u₁ ∧ v = v₂) ∨ (u = u₂ ∧ v = v₁) then true
             else Γ.adj u v) = true) =
            Finset.univ.filter fun v => Γ.adj u v = true := by
          ext v; simp [h1, h2]
        rw [hEq, Γ.deg_left u]
  deg_right v := by
    obtain ⟨hu, hv, ha1, ha2, hn1, hn2⟩ := h
    by_cases h1 : v = v₁
    · subst h1
      have hEq : (Finset.univ.filter fun u : Fin n =>
          (if (u = u₁ ∧ v = v) ∨ (u = u₂ ∧ v = v₂) then false
           else if (u = u₁ ∧ v = v₂) ∨ (u = u₂ ∧ v = v) then true
           else Γ.adj u v) = true) =
          insert u₂ ((Finset.univ.filter fun u => Γ.adj u v = true).erase u₁) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, hv, and_false, or_false, false_or, and_true]
        by_cases hu1 : u = u₁
        · subst hu1; simp [hu]
        · by_cases hu2 : u = u₂
          · subst hu2; simp [hu1]
          · simp [hu1, hu2]
      rw [hEq, Finset.card_insert_of_notMem, Finset.card_erase_of_mem, Γ.deg_right v]
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩
      · intro hm
        have := (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2
        rw [hn2] at this; exact Bool.false_ne_true this
    · by_cases h2 : v = v₂
      · subst h2
        have hEq : (Finset.univ.filter fun u : Fin n =>
            (if (u = u₁ ∧ v = v₁) ∨ (u = u₂ ∧ v = v) then false
             else if (u = u₁ ∧ v = v) ∨ (u = u₂ ∧ v = v₁) then true
             else Γ.adj u v) = true) =
            insert u₁ ((Finset.univ.filter fun u => Γ.adj u v = true).erase u₂) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase, h1, and_false, false_or, or_false, and_true]
          by_cases hu2 : u = u₂
          · subst hu2; simp [hu.symm]
          · by_cases hu1 : u = u₁
            · subst hu1; simp [hu2]
            · simp [hu1, hu2]
        rw [hEq, Finset.card_insert_of_notMem, Finset.card_erase_of_mem, Γ.deg_right v]
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2⟩
        · intro hm
          have := (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2
          rw [hn1] at this; exact Bool.false_ne_true this
      · have hEq : (Finset.univ.filter fun u : Fin n =>
            (if (u = u₁ ∧ v = v₁) ∨ (u = u₂ ∧ v = v₂) then false
             else if (u = u₁ ∧ v = v₂) ∨ (u = u₂ ∧ v = v₁) then true
             else Γ.adj u v) = true) =
            Finset.univ.filter fun u => Γ.adj u v = true := by
          ext u; simp [h1, h2]
        rw [hEq, Γ.deg_right v]

/-- Switching a pair of edges decreases `k`-well-connectedness by at most `4` (for `4 ≤ k`). -/
theorem isWellConnected_switch {n k : ℕ} (Γ : CubicBipartiteGraph n)
    {u₁ v₁ u₂ v₂ : Fin n} (h : Γ.IsSwitchable u₁ v₁ u₂ v₂)
    (hwc : IsWellConnected Γ k) (hk : 4 ≤ k) :
    IsWellConnected (Γ.switch u₁ v₁ u₂ v₂ h) (k - 4) := by
  classical
  set Γ' := Γ.switch u₁ v₁ u₂ v₂ h
  intro S' hS'
  let E4 : Finset (Fin n ⊕ Fin n) := {Sum.inl u₁, Sum.inr v₁, Sum.inl u₂, Sum.inr v₂}
  let S : Finset (Fin n ⊕ Fin n) := S' ∪ E4
  have hScard : S.card ≤ S'.card + 4 := by
    have h1 : S.card ≤ S'.card + E4.card := Finset.card_union_le S' E4
    have h2 : E4.card ≤ 4 := by
      calc E4.card
          ≤ ({Sum.inr v₁, Sum.inl u₂, Sum.inr v₂} : Finset (Fin n ⊕ Fin n)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ ({Sum.inl u₂, Sum.inr v₂} : Finset (Fin n ⊕ Fin n)).card + 1 + 1 := by
            gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({Sum.inr v₂} : Finset (Fin n ⊕ Fin n)).card + 1 + 1 + 1 := by
            gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp
    omega
  have hSbal : IsBalancedSeparator Γ S := by
    intro x hx
    have hx' : x ∈ S'ᶜ := Finset.mem_compl.mpr fun hm =>
      Finset.mem_compl.mp hx (Finset.mem_union_left _ hm)
    have hlift : ∀ {y}, Γ.ReachableIn Sᶜ x y → Γ'.ReachableIn S'ᶜ x y := by
      intro y hreach
      induction hreach with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b _ hstep ih =>
        refine Relation.ReflTransGen.tail ih ⟨?_, ?_, ?_⟩
        · exact Finset.mem_compl.mpr fun hm =>
            Finset.mem_compl.mp hstep.1 (Finset.mem_union_left _ hm)
        · exact Finset.mem_compl.mpr fun hm =>
            Finset.mem_compl.mp hstep.2.1 (Finset.mem_union_left _ hm)
        · have haNot : a ∉ E4 := fun hm =>
            Finset.mem_compl.mp hstep.1 (Finset.mem_union_right _ hm)
          have hbNot : b ∉ E4 := fun hm =>
            Finset.mem_compl.mp hstep.2.1 (Finset.mem_union_right _ hm)
          rcases a with u | v <;> rcases b with u' | v'
          · exact hstep.2.2
          · simp only [CubicBipartiteGraph.bipAdj_inl_inr, Γ',
              CubicBipartiteGraph.switch] at hstep ⊢
            have hu1 : u ≠ u₁ := fun heq => haNot (by simp [E4, heq])
            have hu2 : u ≠ u₂ := fun heq => haNot (by simp [E4, heq])
            simpa [hu1, hu2] using hstep.2.2
          · simp only [CubicBipartiteGraph.bipAdj_inr_inl, Γ',
              CubicBipartiteGraph.switch] at hstep ⊢
            have hv1 : v ≠ v₁ := fun heq => haNot (by simp [E4, heq])
            have hv2 : v ≠ v₂ := fun heq => haNot (by simp [E4, heq])
            simpa [hv1, hv2] using hstep.2.2
          · exact hstep.2.2
    have hsub : (Sᶜ.filter fun y => Γ.ReachableIn Sᶜ x y) ⊆
        (S'ᶜ.filter fun y => Γ'.ReachableIn S'ᶜ x y) := by
      intro y hy
      obtain ⟨hyS, hreach⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr fun hm =>
        Finset.mem_compl.mp hyS (Finset.mem_union_left _ hm), hlift hreach⟩
    exact (Finset.card_le_card hsub).trans (hS' x hx')
  have hgt := hwc S hSbal
  omega

/-! ### Lemma 27 and Unconditional Rank-Increasing Switching -/

/-- Row space of `f2Matrix Γ` has the same dimension as `f2Rank Γ`. -/
private theorem f2Rank_eq_finrank_rowSpace {n : ℕ} (Γ : CubicBipartiteGraph n) :
    f2Rank Γ = Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range (fun u : Fin n => (f2Matrix Γ u : Fin n → ZMod 2)))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htr : f2Rank Γ = Module.finrank (ZMod 2) (LinearMap.range (f2Matrix Γ)ᵀ.mulVecLin) := by
    change (f2Matrix Γ).rank = (f2Matrix Γ)ᵀ.rank
    exact (Matrix.rank_transpose (f2Matrix Γ)).symm
  rw [htr]
  refine congrArg (fun M : Submodule (ZMod 2) (Fin n → ZMod 2) => Module.finrank (ZMod 2) M) ?_
  ext w
  rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    ext v
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    ext v
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]

/-- Core linear-algebraic rank-increase lemma: given a zero-sum row set `S`, a kernel vector `y`,
and a switchable pair `(u₁, v₁), (u₂, v₂)` with `u₁ ∈ S`, `u₂ ∉ S`, and `y v₁ ≠ y v₂`, switching
strictly increases `f2Rank`. -/
private theorem f2Rank_switch_gt_of_witness {n : ℕ} (Γ : CubicBipartiteGraph n)
    (S : Finset (Fin n)) (hzero : ∑ u ∈ S, f2Matrix Γ u = 0)
    (y : Fin n → ZMod 2) (hy : (f2Matrix Γ).mulVec y = 0)
    {u₁ v₁ u₂ v₂ : Fin n} (hsw : Γ.IsSwitchable u₁ v₁ u₂ v₂)
    (hu₁S : u₁ ∈ S) (hu₂S : u₂ ∉ S) (hyne : y v₁ ≠ y v₂) :
    f2Rank Γ < f2Rank (Γ.switch u₁ v₁ u₂ v₂ hsw) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set Γ' := Γ.switch u₁ v₁ u₂ v₂ hsw
  set R := Submodule.span (ZMod 2) (Set.range (fun u : Fin n => (f2Matrix Γ u : Fin n → ZMod 2)))
  set R' := Submodule.span (ZMod 2) (Set.range (fun u : Fin n => (f2Matrix Γ' u : Fin n → ZMod 2)))
  rw [f2Rank_eq_finrank_rowSpace Γ, f2Rank_eq_finrank_rowSpace Γ']
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ ?_)
  · -- First show `R ≤ R'`.
    obtain ⟨hu, hv, ha1, ha2, hn1, hn2⟩ := hsw
    let δ : Fin n → ZMod 2 := fun v => if v = v₁ ∨ v = v₂ then 1 else 0
    have hrow_other : ∀ u : Fin n, u ≠ u₁ → u ≠ u₂ → f2Matrix Γ' u = f2Matrix Γ u := by
      intro u h1 h2; ext v; simp [f2Matrix_apply, Γ', CubicBipartiteGraph.switch, h1, h2]
    have hrow_u1 : f2Matrix Γ' u₁ = f2Matrix Γ u₁ + δ := by
      ext v
      simp only [f2Matrix_apply, Γ', CubicBipartiteGraph.switch, Pi.add_apply, δ, hu, false_and,
        or_false]
      by_cases hv1 : v = v₁
      · subst hv1
        simp only [and_self, ↓reduceIte, Bool.false_eq_true, true_or, ha1]
        exact (CharTwo.add_self_eq_zero (1 : ZMod 2)).symm
      · by_cases hv2 : v = v₂
        · subst hv2; simp [hn1, hv1]
        · simp [hv1, hv2]
    have hrow_u2 : f2Matrix Γ' u₂ = f2Matrix Γ u₂ + δ := by
      ext v
      simp only [f2Matrix_apply, Γ', CubicBipartiteGraph.switch, Pi.add_apply, δ, hu.symm,
        false_and,
        false_or]
      by_cases hv2 : v = v₂
      · subst hv2
        simp only [and_self, ↓reduceIte, Bool.false_eq_true, or_true, ha2]
        exact (CharTwo.add_self_eq_zero (1 : ZMod 2)).symm
      · by_cases hv1 : v = v₁
        · subst hv1; simp [hn2, hv2]
        · simp [hv1, hv2]
    have htwo : ∀ w : Fin n → ZMod 2, w + w = 0 := fun w => by
      ext v; exact CharTwo.add_self_eq_zero (w v)
    -- `r_{u₁} = ∑_{u ∈ S \ {u₁}} r_u = ∑_{u ∈ S \ {u₁}} r'_u ∈ R'`.
    have hru1_mem : (f2Matrix Γ u₁ : Fin n → ZMod 2) ∈ R' := by
      have hsum : (f2Matrix Γ u₁ : Fin n → ZMod 2) =
          ∑ u ∈ S.erase u₁, (f2Matrix Γ' u : Fin n → ZMod 2) := by
        have h1 : (f2Matrix Γ u₁ : Fin n → ZMod 2) +
            ∑ u ∈ S.erase u₁, (f2Matrix Γ u : Fin n → ZMod 2) = 0 := by
          rw [Finset.add_sum_erase S (fun u => (f2Matrix Γ u : Fin n → ZMod 2)) hu₁S]
          exact hzero
        have h2 : (f2Matrix Γ u₁ : Fin n → ZMod 2) =
            ∑ u ∈ S.erase u₁, (f2Matrix Γ u : Fin n → ZMod 2) := by
          have := congrArg (fun z => z + ∑ u ∈ S.erase u₁, (f2Matrix Γ u : Fin n → ZMod 2)) h1
          simpa [add_assoc, htwo] using this
        rw [h2]
        refine Finset.sum_congr rfl fun u hu' => ?_
        have hne1 : u ≠ u₁ := (Finset.mem_erase.mp hu').1
        have hne2 : u ≠ u₂ := fun heq => hu₂S (heq ▸ (Finset.mem_erase.mp hu').2)
        exact (hrow_other u hne1 hne2).symm
      rw [hsum]
      exact Submodule.sum_mem R' fun u _ => Submodule.subset_span ⟨u, rfl⟩
    have hδ_mem : δ ∈ R' := by
      have h1 : δ = (f2Matrix Γ' u₁ : Fin n → ZMod 2) + f2Matrix Γ u₁ := by
        rw [hrow_u1, add_comm (f2Matrix Γ u₁) δ, add_assoc, htwo, add_zero]
      rw [h1]
      exact R'.add_mem (Submodule.subset_span ⟨u₁, rfl⟩) hru1_mem
    have hru2_mem : (f2Matrix Γ u₂ : Fin n → ZMod 2) ∈ R' := by
      have h1 : (f2Matrix Γ u₂ : Fin n → ZMod 2) = f2Matrix Γ' u₂ + δ := by
        rw [hrow_u2, add_assoc, htwo, add_zero]
      rw [h1]
      exact R'.add_mem (Submodule.subset_span ⟨u₂, rfl⟩) hδ_mem
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, rfl⟩
    by_cases h1 : u = u₁
    · subst h1; exact hru1_mem
    · by_cases h2 : u = u₂
      · subst h2; exact hru2_mem
      · dsimp only
        have hEqU : (f2Matrix Γ u : Fin n → ZMod 2) = (f2Matrix Γ' u : Fin n → ZMod 2) :=
          (hrow_other u h1 h2).symm
        rw [hEqU]; exact Submodule.subset_span ⟨u, rfl⟩
  · -- Show `R ≠ R'` by exhibiting `δ ∈ R' \ R` via `dotProduct δ y ≠ 0`.
    intro hEq
    obtain ⟨hu, hv, ha1, ha2, hn1, hn2⟩ := hsw
    let δ : Fin n → ZMod 2 := fun v => if v = v₁ ∨ v = v₂ then 1 else 0
    have hrow_other : ∀ u : Fin n, u ≠ u₁ → u ≠ u₂ → f2Matrix Γ' u = f2Matrix Γ u := by
      intro u h1 h2; ext v; simp [f2Matrix_apply, Γ', CubicBipartiteGraph.switch, h1, h2]
    have hrow_u1 : f2Matrix Γ' u₁ = f2Matrix Γ u₁ + δ := by
      ext v
      simp only [f2Matrix_apply, Γ', CubicBipartiteGraph.switch, Pi.add_apply, δ, hu, false_and,
        or_false]
      by_cases hv1 : v = v₁
      · subst hv1
        simp only [and_self, ↓reduceIte, Bool.false_eq_true, true_or, ha1]
        exact (CharTwo.add_self_eq_zero (1 : ZMod 2)).symm
      · by_cases hv2 : v = v₂
        · subst hv2; simp [hn1, hv1]
        · simp [hv1, hv2]
    have htwo : ∀ w : Fin n → ZMod 2, w + w = 0 := fun w => by
      ext v; exact CharTwo.add_self_eq_zero (w v)
    have hru1_mem : (f2Matrix Γ u₁ : Fin n → ZMod 2) ∈ R' := by
      have hsum : (f2Matrix Γ u₁ : Fin n → ZMod 2) =
          ∑ u ∈ S.erase u₁, (f2Matrix Γ' u : Fin n → ZMod 2) := by
        have h1 : (f2Matrix Γ u₁ : Fin n → ZMod 2) +
            ∑ u ∈ S.erase u₁, (f2Matrix Γ u : Fin n → ZMod 2) = 0 := by
          rw [Finset.add_sum_erase S (fun u => (f2Matrix Γ u : Fin n → ZMod 2)) hu₁S]
          exact hzero
        have h2 : (f2Matrix Γ u₁ : Fin n → ZMod 2) =
            ∑ u ∈ S.erase u₁, (f2Matrix Γ u : Fin n → ZMod 2) := by
          have := congrArg (fun z => z + ∑ u ∈ S.erase u₁, (f2Matrix Γ u : Fin n → ZMod 2)) h1
          simpa [add_assoc, htwo] using this
        rw [h2]
        refine Finset.sum_congr rfl fun u hu' => ?_
        have hne1 : u ≠ u₁ := (Finset.mem_erase.mp hu').1
        have hne2 : u ≠ u₂ := fun heq => hu₂S (heq ▸ (Finset.mem_erase.mp hu').2)
        exact (hrow_other u hne1 hne2).symm
      rw [hsum]; exact Submodule.sum_mem R' fun u _ => Submodule.subset_span ⟨u, rfl⟩
    have hδ_in_R : δ ∈ R := by
      change δ ∈ Submodule.span (ZMod 2)
        (Set.range (fun u : Fin n => (f2Matrix Γ u : Fin n → ZMod 2)))
      rw [hEq]
      have h1 : δ = (f2Matrix Γ' u₁ : Fin n → ZMod 2) + f2Matrix Γ u₁ := by
        rw [hrow_u1, add_comm (f2Matrix Γ u₁) δ, add_assoc, htwo, add_zero]
      rw [h1]; exact R'.add_mem (Submodule.subset_span ⟨u₁, rfl⟩) hru1_mem
    -- Every `w ∈ R` satisfies `dotProduct w y = 0`.
    have horth : ∀ w ∈ R, dotProduct w y = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨u, rfl⟩; exact congrFun hy u
      · simp [dotProduct]
      · intro a b _ _ ha hb; simp [add_dotProduct, ha, hb]
      · intro c a _ ha; simp [smul_dotProduct, ha]
    have hdot0 : dotProduct δ y = 0 := horth δ hδ_in_R
    have hdot_eq : dotProduct δ y = y v₁ + y v₂ := by
      unfold dotProduct
      have hfilt : (Finset.univ.filter fun v : Fin n => v = v₁ ∨ v = v₂) = {v₁, v₂} := by
        ext v; simp
      calc ∑ v : Fin n, δ v * y v
          = ∑ v ∈ Finset.univ.filter (fun v : Fin n => v = v₁ ∨ v = v₂), y v := by
            simp only [δ, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
        _ = ∑ v ∈ ({v₁, v₂} : Finset (Fin n)), y v := by rw [hfilt]
        _ = y v₁ + y v₂ := by rw [Finset.sum_pair hv]
    rw [hdot_eq] at hdot0
    apply hyne
    have h1 := congrArg (· + y v₂) hdot0
    simpa [add_assoc, CharTwo.add_self_eq_zero] using h1

/-- Every nonzero vector in `ker(f2Matrix Γ)` is non-constant (since every row has odd weight 3). -/
private theorem ker_vec_not_const {n : ℕ} (Γ : CubicBipartiteGraph n)
    (y : Fin n → ZMod 2) (hy0 : y ≠ 0) (hy : (f2Matrix Γ).mulVec y = 0) :
    ∃ a b : Fin n, y a ≠ y b := by
  by_contra hconst
  push Not at hconst
  have hex : ∃ v₀ : Fin n, y v₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hy0 (funext hall)
  obtain ⟨v₀, hv₀⟩ := hex
  have hy1 : ∀ v : Fin n, y v = 1 := fun v => by
    rw [hconst v v₀]
    generalize y v₀ = c at hv₀ ⊢
    fin_cases c
    · exact absurd rfl hv₀
    · rfl
  have hrow := congrFun hy v₀
  simp only [Matrix.mulVec, dotProduct, hy1, mul_one, Pi.zero_apply, f2Matrix_apply] at hrow
  have hsum : (∑ v : Fin n, if Γ.adj v₀ v = true then (1 : ZMod 2) else 0) = 1 := by
    rw [← Finset.sum_filter, Finset.sum_const, Γ.deg_left v₀]; decide
  rw [hsum] at hrow
  exact one_ne_zero hrow

/-- For any nonempty zero-sum set `S` of `f2Matrix Γ`, every vertex `v ∈ N(S)` has exactly 2
neighbors in `S`, and `2 * |N(S)| = 3 * |S|`. -/
private theorem zeroSum_nbr_card {n : ℕ} (Γ : CubicBipartiteGraph n)
    (S : Finset (Fin n)) (hzero : ∑ u ∈ S, f2Matrix Γ u = 0) :
    let NS := Finset.univ.filter fun v : Fin n => ∃ u ∈ S, Γ.adj u v = true
    (∀ v ∈ NS, (S.filter fun u => Γ.adj u v = true).card = 2) ∧
    2 * NS.card = 3 * S.card := by
  intro NS
  have hdeg2 : ∀ v ∈ NS, (S.filter fun u => Γ.adj u v = true).card = 2 := by
    intro v hv
    obtain ⟨u₀, hu₀S, hadj₀⟩ := (Finset.mem_filter.mp hv).2
    have hpos : 0 < (S.filter fun u => Γ.adj u v = true).card :=
      Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨hu₀S, hadj₀⟩⟩
    have hle3 : (S.filter fun u => Γ.adj u v = true).card ≤ 3 := by
      have hsub : S.filter (fun u => Γ.adj u v = true) ⊆
          Finset.univ.filter (fun u => Γ.adj u v = true) :=
        Finset.filter_subset_filter _ (Finset.subset_univ _)
      exact (Finset.card_le_card hsub).trans (le_of_eq (Γ.deg_right v))
    have heven : Even (S.filter fun u => Γ.adj u v = true).card := by
      have hv0 : (∑ u ∈ S, fun w => f2Matrix Γ u w) v = 0 := congrFun hzero v
      rw [Finset.sum_apply] at hv0
      simp only [f2Matrix_apply] at hv0
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd] at hv0
      exact hv0
    rcases heven with ⟨k, hk⟩
    omega
  refine ⟨hdeg2, ?_⟩
  -- Double count edges between `S` and `NS`.
  let E := (S ×ˢ NS).filter fun p => Γ.adj p.1 p.2 = true
  have hE1 : E.card = 3 * S.card := by
    have hEq : E = S.biUnion fun u =>
        (Finset.univ.filter fun v => Γ.adj u v = true).image fun v => (u, v) := by
      ext ⟨u, v⟩
      simp only [E, NS, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨⟨hu, _⟩, ha⟩ => ⟨u, hu, v, ha, rfl, rfl⟩,
        fun ⟨_, hu, _, ha, rfl, rfl⟩ => ⟨⟨hu, u, hu, ha⟩, ha⟩⟩
    rw [hEq, Finset.card_biUnion]
    · calc ∑ u ∈ S, ((Finset.univ.filter fun v => Γ.adj u v = true).image fun v => (u, v)).card
          = ∑ u ∈ S, (Finset.univ.filter fun v => Γ.adj u v = true).card :=
            Finset.sum_congr rfl fun u _ =>
              Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
        _ = ∑ _u ∈ S, 3 := Finset.sum_congr rfl fun u _ => Γ.deg_left u
        _ = 3 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    · intro u₁ _ u₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
      exact hne (Prod.mk.inj heq).1.symm
  have hE2 : E.card = 2 * NS.card := by
    have hEq : E = NS.biUnion fun v =>
        (S.filter fun u => Γ.adj u v = true).image fun u => (u, v) := by
      ext ⟨u, v⟩
      simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
        Prod.mk.injEq]
      exact ⟨fun ⟨⟨hu, hv⟩, ha⟩ => ⟨v, hv, u, ⟨hu, ha⟩, rfl, rfl⟩,
        fun ⟨_, hv, _, ⟨hu, ha⟩, rfl, rfl⟩ => ⟨⟨hu, hv⟩, ha⟩⟩
    rw [hEq, Finset.card_biUnion]
    · calc ∑ v ∈ NS, ((S.filter fun u => Γ.adj u v = true).image fun u => (u, v)).card
          = ∑ v ∈ NS, (S.filter fun u => Γ.adj u v = true).card :=
            Finset.sum_congr rfl fun v _ =>
              Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
        _ = ∑ _v ∈ NS, 2 := Finset.sum_congr rfl fun v hv => hdeg2 v hv
        _ = 2 * NS.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    · intro v₁ _ v₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
      exact hne (Prod.mk.inj heq).2.symm
  omega

/-- **Lemma 27**: If `Γ` has a nonempty zero-sum set `S` of rows of `f2Matrix Γ` with
`3 * |S| < 2 * n` (i.e., `|S| < 2n / 3`), then there exists a switchable pair of edges whose
switching strictly increases `f2Rank`. -/
theorem exists_switch_rank_gt_of_zeroSum {n : ℕ} (Γ : CubicBipartiteGraph n)
    (S : Finset (Fin n)) (hSne : S.Nonempty) (hzero : ∑ u ∈ S, f2Matrix Γ u = 0)
    (hSlt : 3 * S.card < 2 * n) :
    ∃ (u₁ v₁ u₂ v₂ : Fin n) (h : Γ.IsSwitchable u₁ v₁ u₂ v₂),
      f2Rank Γ < f2Rank (Γ.switch u₁ v₁ u₂ v₂ h) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Step 1: `NS` and `NSᶜ` are both nonempty.
  let NS := Finset.univ.filter fun v : Fin n => ∃ u ∈ S, Γ.adj u v = true
  obtain ⟨hdeg2, hdbl⟩ := zeroSum_nbr_card Γ S hzero
  have hdbl' : 3 * S.card = 2 * NS.card := hdbl.symm
  have hNS_lt : NS.card < n := by omega
  have hNS_ne : NS.Nonempty := Finset.card_pos.mp (by
    have := Finset.card_pos.mpr hSne; omega)
  have hNSc_ne : NSᶜ.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_compl, Fintype.card_fin]; omega)
  -- Step 2: `S` gives a linear dependence on rows ⇒ `f2Rank Γ < n` ⇒ `∃ y ≠ 0, A y = 0`.
  have hrk_lt : f2Rank Γ < n := by
    have hkerT : LinearMap.ker (f2Matrix Γ)ᵀ.mulVecLin ≠ ⊥ := by
      intro hbot
      let c : Fin n → ZMod 2 := fun u => if u ∈ S then 1 else 0
      have hc0 : (f2Matrix Γ)ᵀ.mulVec c = 0 := by
        ext v
        have hv : (∑ u ∈ S, fun w => f2Matrix Γ u w) v = 0 := congrFun hzero v
        rw [Finset.sum_apply] at hv
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, c, mul_ite,
          mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact hv
      have hceq : c = 0 := by
        have hmem : c ∈ LinearMap.ker (f2Matrix Γ)ᵀ.mulVecLin := hc0
        rw [hbot] at hmem; exact hmem
      obtain ⟨u₀, hu₀⟩ := hSne
      have := congrFun hceq u₀
      simp [c, hu₀] at this
    have hrn := LinearMap.finrank_range_add_finrank_ker (f2Matrix Γ)ᵀ.mulVecLin
    rw [Module.finrank_pi (ZMod 2), Fintype.card_fin] at hrn
    have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.ker (f2Matrix Γ)ᵀ.mulVecLin) :=
      Nat.pos_of_ne_zero fun h0 => hkerT (Submodule.finrank_eq_zero.mp h0)
    have htr : f2Rank Γ = Module.finrank (ZMod 2) (LinearMap.range (f2Matrix Γ)ᵀ.mulVecLin) := by
      change (f2Matrix Γ).rank = (f2Matrix Γ)ᵀ.rank; exact (Matrix.rank_transpose _).symm
    omega
  have hex_y : ∃ y : Fin n → ZMod 2, y ≠ 0 ∧ (f2Matrix Γ).mulVec y = 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (f2Matrix Γ).mulVecLin
    rw [Module.finrank_pi (ZMod 2), Fintype.card_fin] at hrn
    have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.ker (f2Matrix Γ).mulVecLin) := by
      rw [f2Rank_def] at hrk_lt; omega
    have hne : LinearMap.ker (f2Matrix Γ).mulVecLin ≠ ⊥ := fun h0 => by
      rw [h0, finrank_bot] at hpos; omega
    obtain ⟨y, hyker, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨y, hy0, hyker⟩
  obtain ⟨y, hy0, hy⟩ := hex_y
  -- Step 3: Since `y` is non-constant, `∃ v₁ ∈ NS, ∃ v₂ ∉ NS, y v₁ ≠ y v₂`.
  obtain ⟨a, b, hab⟩ := ker_vec_not_const Γ y hy0 hy
  have hv12 : ∃ v₁ ∈ NS, ∃ v₂ ∉ NS, y v₁ ≠ y v₂ := by
    obtain ⟨w₁, hw₁⟩ := hNS_ne
    by_cases h : ∃ v₂ ∈ NSᶜ, y v₂ ≠ y w₁
    · obtain ⟨v₂, hv₂, hne⟩ := h
      exact ⟨w₁, hw₁, v₂, Finset.mem_compl.mp hv₂, hne.symm⟩
    · push Not at h
      obtain ⟨w₂, hw₂⟩ := hNSc_ne
      have h1 : ∃ v₁ ∈ NS, y v₁ ≠ y w₁ := by
        by_cases ha : a ∈ NS
        · by_cases hya : y a = y w₁
          · by_cases hb : b ∈ NS
            · exact ⟨b, hb, fun hyb => hab (hya.trans hyb.symm)⟩
            · exact absurd (hya.trans (h b (Finset.mem_compl.mpr hb)).symm) hab
          · exact ⟨a, ha, hya⟩
        · have hya := h a (Finset.mem_compl.mpr ha)
          by_cases hb : b ∈ NS
          · exact ⟨b, hb, fun hyb => hab (hya.trans hyb.symm)⟩
          · exact absurd (hya.trans (h b (Finset.mem_compl.mpr hb)).symm) hab
      obtain ⟨v₁, hv₁, hne1⟩ := h1
      exact ⟨v₁, hv₁, w₂, Finset.mem_compl.mp hw₂, by rw [h w₂ hw₂]; exact hne1⟩
  obtain ⟨v₁, hv₁, v₂, hv₂, hyne⟩ := hv12
  obtain ⟨u₁, hu₁S, ha1⟩ := (Finset.mem_filter.mp hv₁).2
  -- Step 4: `v₂ ∉ NS` has 3 neighbors (all in `Sᶜ`), while `v₁ ∈ NS` has only 1 neighbor in `Sᶜ`.
  have hv2_nbr_notS : ∀ u, Γ.adj u v₂ = true → u ∉ S := fun u ha huS =>
    hv₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huS, ha⟩)
  have hv1_out : (Sᶜ.filter fun u => Γ.adj u v₁ = true).card = 1 := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun u => Γ.adj u v₁ = true) (p := fun u => u ∈ S)
    have h1 : ((Finset.univ.filter fun u => Γ.adj u v₁ = true).filter fun u => u ∈ S) =
        S.filter fun u => Γ.adj u v₁ = true := by ext u; simp [and_comm]
    have h2 : ((Finset.univ.filter fun u => Γ.adj u v₁ = true).filter fun u => u ∉ S) =
        Sᶜ.filter fun u => Γ.adj u v₁ = true := by ext u; simp [and_comm]
    rw [h1, h2, hdeg2 v₁ hv₁, Γ.deg_right v₁] at hsplit
    omega
  have hex_u2 : ∃ u₂ : Fin n, Γ.adj u₂ v₂ = true ∧ Γ.adj u₂ v₁ = false := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ.filter fun u => Γ.adj u v₂ = true) ⊆
        (Sᶜ.filter fun u => Γ.adj u v₁ = true) := by
      intro u hu
      have ha : Γ.adj u v₂ = true := (Finset.mem_filter.mp hu).2
      have ha1' : Γ.adj u v₁ = true := by
        cases h : Γ.adj u v₁
        · exact absurd h (hall u ha)
        · rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr (hv2_nbr_notS u ha), ha1'⟩
    have hle := Finset.card_le_card hsub
    rw [Γ.deg_right v₂, hv1_out] at hle
    omega
  obtain ⟨u₂, ha2, hn2⟩ := hex_u2
  have hu₂S : u₂ ∉ S := hv2_nbr_notS u₂ ha2
  have hsw : Γ.IsSwitchable u₁ v₁ u₂ v₂ := by
    refine ⟨fun heq => hu₂S (heq ▸ hu₁S), fun heq => hv₂ (heq ▸ hv₁), ha1, ha2, ?_, hn2⟩
    cases h : Γ.adj u₁ v₂
    · rfl
    · exact absurd hu₁S (hv2_nbr_notS u₁ h)
  exact ⟨u₁, v₁, u₂, v₂, hsw, f2Rank_switch_gt_of_witness Γ S hzero y hy hsw hu₁S hu₂S hyne⟩

/-- Unconditional rank-increasing switch for all `n ≥ 9`: whenever `f2Rank Γ < n`, there exists
a switchable edge pair strictly increasing `f2Rank` (handling both `|S| < 2n/3` via Lemma 27
and the boundary case `|S| = 2n/3`). -/
theorem exists_switch_rank_gt {n : ℕ} (hn : 9 ≤ n) (Γ : CubicBipartiteGraph n)
    (hrk : f2Rank Γ < n) :
    ∃ (u₁ v₁ u₂ v₂ : Fin n) (h : Γ.IsSwitchable u₁ v₁ u₂ v₂),
      f2Rank Γ < f2Rank (Γ.switch u₁ v₁ u₂ v₂ h) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Extract a nonempty zero-sum set `S` from `ker((f2Matrix Γ)ᵀ) ≠ ⊥`.
  have hex_S : ∃ S : Finset (Fin n), S.Nonempty ∧ ∑ u ∈ S, f2Matrix Γ u = 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (f2Matrix Γ)ᵀ.mulVecLin
    rw [Module.finrank_pi (ZMod 2), Fintype.card_fin] at hrn
    have htr : f2Rank Γ = Module.finrank (ZMod 2) (LinearMap.range (f2Matrix Γ)ᵀ.mulVecLin) := by
      change (f2Matrix Γ).rank = (f2Matrix Γ)ᵀ.rank; exact (Matrix.rank_transpose _).symm
    have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.ker (f2Matrix Γ)ᵀ.mulVecLin) := by omega
    have hne : LinearMap.ker (f2Matrix Γ)ᵀ.mulVecLin ≠ ⊥ := fun h0 => by
      rw [h0, finrank_bot] at hpos; omega
    obtain ⟨c, hcker, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    let S := Finset.univ.filter fun u : Fin n => c u = 1
    have hSne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hemp
      apply hc0; ext u
      have hu : c u ≠ 1 := fun h1 => hemp u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      have h01 : c u = 0 ∨ c u = 1 :=
        match c u with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
      exact h01.resolve_right hu
    refine ⟨S, hSne, ?_⟩
    ext v
    have hv := congrFun hcker v
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Pi.zero_apply] at hv
    have hterm : ∀ u : Fin n, f2Matrix Γ u v * c u = if c u = 1 then f2Matrix Γ u v else 0 :=
      fun u => by
        have h01 : c u = 0 ∨ c u = 1 :=
          match c u with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
        rcases h01 with h | h <;> simp [h]
    rw [Finset.sum_congr rfl fun u _ => hterm u] at hv
    change (∑ u ∈ S, fun w => f2Matrix Γ u w) v = 0
    rw [Finset.sum_apply]
    simpa [S, Finset.sum_filter] using hv
  obtain ⟨S, hSne, hzero⟩ := hex_S
  by_cases hlt : 3 * S.card < 2 * n
  · exact exists_switch_rank_gt_of_zeroSum Γ S hSne hzero hlt
  · -- Boundary case: `3 * S.card = 2 * n`, so `NS = univ`, every `v` has 2 nbrs in `S`, 1 in `Sᶜ`.
    let NS := Finset.univ.filter fun v : Fin n => ∃ u ∈ S, Γ.adj u v = true
    obtain ⟨hdeg2, hdbl⟩ := zeroSum_nbr_card Γ S hzero
    have hdbl' : 3 * S.card = 2 * NS.card := hdbl.symm
    have hNS_eq : NS = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
        have hle : NS.card ≤ n := (Finset.card_le_univ NS).trans (by simp)
        simp only [Finset.card_univ, Fintype.card_fin]; omega)
    have hdegS : ∀ v : Fin n, (S.filter fun u => Γ.adj u v = true).card = 2 := fun v =>
      hdeg2 v (by change v ∈ NS; rw [hNS_eq]; exact Finset.mem_univ v)
    have hdegSc : ∀ v : Fin n, (Sᶜ.filter fun u => Γ.adj u v = true).card = 1 := fun v => by
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter fun u => Γ.adj u v = true) (p := fun u => u ∈ S)
      have h1 : ((Finset.univ.filter fun u => Γ.adj u v = true).filter fun u => u ∈ S) =
          S.filter fun u => Γ.adj u v = true := by ext u; simp [and_comm]
      have h2 : ((Finset.univ.filter fun u => Γ.adj u v = true).filter fun u => u ∉ S) =
          Sᶜ.filter fun u => Γ.adj u v = true := by ext u; simp [and_comm]
      rw [h1, h2, hdegS v, Γ.deg_right v] at hsplit; omega
    -- Extract a nonzero kernel vector `y ∈ ker(f2Matrix Γ)`.
    have hex_y : ∃ y : Fin n → ZMod 2, y ≠ 0 ∧ (f2Matrix Γ).mulVec y = 0 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (f2Matrix Γ).mulVecLin
      rw [Module.finrank_pi (ZMod 2), Fintype.card_fin] at hrn
      have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.ker (f2Matrix Γ).mulVecLin) := by
        rw [f2Rank_def] at hrk; omega
      have hne : LinearMap.ker (f2Matrix Γ).mulVecLin ≠ ⊥ := fun h0 => by
        rw [h0, finrank_bot] at hpos; omega
      obtain ⟨y, hyker, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨y, hy0, hyker⟩
    obtain ⟨y, hy0, hy⟩ := hex_y
    obtain ⟨a₀, b₀, hab₀⟩ := ker_vec_not_const Γ y hy0 hy
    let V0 := Finset.univ.filter fun v : Fin n => y v = 0
    let V1 := Finset.univ.filter fun v : Fin n => y v = 1
    have hVsum : V0.card + V1.card = n := by
      have hdisj : Disjoint V0 V1 := Finset.disjoint_left.mpr fun v h0 h1 => by
        have e0 := (Finset.mem_filter.mp h0).2
        have e1 := (Finset.mem_filter.mp h1).2
        rw [e0] at e1; exact zero_ne_one e1
      rw [← Finset.card_union_of_disjoint hdisj]
      have hEq : V0 ∪ V1 = Finset.univ := by
        ext v; simp only [V0, V1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact match y v with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
      rw [hEq, Finset.card_univ, Fintype.card_fin]
    have hV0_ne : V0.Nonempty := by
      by_cases h : y a₀ = 0
      · exact ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      · refine ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have ha : y a₀ = 0 ∨ y a₀ = 1 :=
          match y a₀ with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
        have hb : y b₀ = 0 ∨ y b₀ = 1 :=
          match y b₀ with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
        rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> simp_all
    have hV1_ne : V1.Nonempty := by
      by_cases h : y a₀ = 1
      · exact ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      · refine ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have ha : y a₀ = 0 ∨ y a₀ = 1 :=
          match y a₀ with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
        have hb : y b₀ = 0 ∨ y b₀ = 1 :=
          match y b₀ with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
        rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> simp_all
    -- Pick `v₁` in the smaller (or either) part so the other part `W` has `≥ 5` vertices.
    have hex_v1_W : ∃ (v₁ : Fin n) (W : Finset (Fin n)),
        5 ≤ W.card ∧ ∀ v₂ ∈ W, y v₁ ≠ y v₂ := by
      by_cases h5 : 5 ≤ V0.card
      · obtain ⟨v₁, hv₁⟩ := hV1_ne
        refine ⟨v₁, V0, h5, fun v₂ hv₂ => ?_⟩
        rw [(Finset.mem_filter.mp hv₁).2, (Finset.mem_filter.mp hv₂).2]; exact one_ne_zero
      · obtain ⟨v₁, hv₁⟩ := hV0_ne
        refine ⟨v₁, V1, by omega, fun v₂ hv₂ => ?_⟩
        rw [(Finset.mem_filter.mp hv₁).2, (Finset.mem_filter.mp hv₂).2]; exact zero_ne_one
    obtain ⟨v₁, W, hW5, hWne⟩ := hex_v1_W
    -- Pick a neighbor `u₁ ∈ S` of `v₁` and the unique neighbor `w ∈ Sᶜ` of `v₁`.
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by rw [hdegS v₁]; omega)
    obtain ⟨hu₁S, ha1⟩ := Finset.mem_filter.mp hu₁
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hdegSc v₁]; omega)
    obtain ⟨hwSc, haw⟩ := Finset.mem_filter.mp hw
    -- At most 2 vertices `v₂ ≠ v₁` are adjacent to `u₁`, and at most 2 are adjacent to `w`.
    let B1 := (Finset.univ.filter fun v => Γ.adj u₁ v = true).erase v₁
    let B2 := (Finset.univ.filter fun v => Γ.adj w v = true).erase v₁
    have hB1 : B1.card = 2 := by
      have hm1 : v₁ ∈ Finset.univ.filter (fun v : Fin n => Γ.adj u₁ v = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩
      dsimp only [B1]; rw [Finset.card_erase_of_mem hm1, Γ.deg_left u₁]
    have hB2 : B2.card = 2 := by
      have hm2 : v₁ ∈ Finset.univ.filter (fun v : Fin n => Γ.adj w v = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, haw⟩
      dsimp only [B2]; rw [Finset.card_erase_of_mem hm2, Γ.deg_left w]
    have hrem : (W \ (B1 ∪ B2)).Nonempty := by
      refine Finset.card_pos.mp ?_
      have h1 := Finset.le_card_sdiff (B1 ∪ B2) W
      have h2 := Finset.card_union_le B1 B2
      omega
    obtain ⟨v₂, hv₂⟩ := hrem
    obtain ⟨hv₂W, hv₂not⟩ := Finset.mem_sdiff.mp hv₂
    have hyne : y v₁ ≠ y v₂ := hWne v₂ hv₂W
    have hvne : v₁ ≠ v₂ := fun heq => hyne (congrArg y heq)
    have hn1 : Γ.adj u₁ v₂ = false := by
      cases h : Γ.adj u₁ v₂
      · rfl
      · exfalso; exact hv₂not (Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨hvne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩))
    have hnw : Γ.adj w v₂ = false := by
      cases h : Γ.adj w v₂
      · rfl
      · exfalso; exact hv₂not (Finset.mem_union_right _
          (Finset.mem_erase.mpr ⟨hvne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩))
    -- Pick the unique neighbor `u₂ ∈ Sᶜ` of `v₂`; since `Γ.adj w v₂ = false`, `u₂ ≠ w`.
    obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by rw [hdegSc v₂]; omega)
    obtain ⟨hu₂Sc, ha2⟩ := Finset.mem_filter.mp hu₂
    have hu₂S : u₂ ∉ S := Finset.mem_compl.mp hu₂Sc
    have hu₂_ne_w : u₂ ≠ w := fun heq => by rw [heq, hnw] at ha2; exact Bool.false_ne_true ha2
    have hn2 : Γ.adj u₂ v₁ = false := by
      cases h : Γ.adj u₂ v₁
      · rfl
      · exfalso
        obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp (hdegSc v₁)
        have hm1 : u₂ ∈ ({u₀} : Finset (Fin n)) := by
          rw [← hu₀]; exact Finset.mem_filter.mpr ⟨hu₂Sc, h⟩
        have hm2 : w ∈ ({u₀} : Finset (Fin n)) := by
          rw [← hu₀]; exact Finset.mem_filter.mpr ⟨hwSc, haw⟩
        exact hu₂_ne_w ((Finset.mem_singleton.mp hm1).trans (Finset.mem_singleton.mp hm2).symm)
    have hsw : Γ.IsSwitchable u₁ v₁ u₂ v₂ :=
      ⟨fun heq => hu₂S (heq ▸ hu₁S), hvne, ha1, ha2, hn1, hn2⟩
    exact ⟨u₁, v₁, u₂, v₂, hsw, f2Rank_switch_gt_of_witness Γ S hzero y hy hsw hu₁S hu₂S hyne⟩

/-! ### Explicit Connected 3-Regular Bipartite Graphs with Odd `#PM` for All `n ≥ 4` -/

/-- A connected 3-regular bipartite graph is `0`-well-connected (since `S = ∅` leaves a single
component of size `2 * n > n`). -/
private theorem isWellConnected_zero_of_connected {n : ℕ} (hn : 1 ≤ n)
    (Γ : CubicBipartiteGraph n)
    (hconn : ∀ x y : Fin n ⊕ Fin n, Γ.ReachableIn Finset.univ x y) :
    IsWellConnected Γ 0 := by
  classical
  intro S hS
  by_contra h0
  have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
  subst hSe
  have hcomp : ((∅ : Finset (Fin n ⊕ Fin n))ᶜ.filter fun y : Fin n ⊕ Fin n =>
      Γ.ReachableIn ((∅ : Finset (Fin n ⊕ Fin n))ᶜ) (Sum.inl ⟨0, hn⟩) y) = Finset.univ := by
    ext y; simp only [Finset.compl_empty, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hconn _ y
  have hle := hS (Sum.inl ⟨0, hn⟩) (by simp)
  rw [hcomp, Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hle
  omega

/-- Explicit 3-element neighborhood list for the 4-row-patched band graph (used when `3 ∣ n`). -/
private def bandPatchNbr (n : ℕ) (hn : 6 ≤ n) (u : Fin n) : Finset (Fin n) :=
  if _ : u.val < n - 4 then
    {⟨u.val, by omega⟩, ⟨u.val + 1, by omega⟩, ⟨u.val + 2, by omega⟩}
  else if u.val = n - 4 then {⟨0, by omega⟩, ⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩}
  else if u.val = n - 3 then {⟨1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩}
  else if u.val = n - 2 then {⟨0, by omega⟩, ⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩}
  else {⟨n - 4, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩}

/-- The 4-row-patched 3-regular bipartite band graph for `n ≥ 6`. -/
private def bandPatchGraph (n : ℕ) (hn : 6 ≤ n) : CubicBipartiteGraph n where
  adj u v := decide (v ∈ bandPatchNbr n hn u)
  deg_left u := by
    have hEq : (Finset.univ.filter fun v : Fin n =>
        decide (v ∈ bandPatchNbr n hn u) = true) = bandPatchNbr n hn u := by
      ext v; simp
    rw [hEq]; dsimp only [bandPatchNbr]
    split_ifs with h1 h2 h3' h4 <;>
      (rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
       · simp only [Finset.mem_singleton, Fin.ext_iff]; omega
       · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega)
  deg_right v := by
    let nbrR (v : Fin n) : Finset (Fin n) :=
      if v.val = 0 then {⟨0, by omega⟩, ⟨n - 4, by omega⟩, ⟨n - 2, by omega⟩}
      else if v.val = 1 then {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨n - 3, by omega⟩}
      else if _ : v.val < n - 4 then
        {⟨v.val - 2, by omega⟩, ⟨v.val - 1, by omega⟩, ⟨v.val, by omega⟩}
      else if v.val = n - 4 then
        {⟨n - 6, by omega⟩, ⟨n - 5, by omega⟩, ⟨n - 1, by omega⟩}
      else if v.val = n - 3 then {⟨n - 5, by omega⟩, ⟨n - 4, by omega⟩, ⟨n - 2, by omega⟩}
      else if v.val = n - 2 then {⟨n - 4, by omega⟩, ⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩}
      else {⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩}
    have hEq : (Finset.univ.filter fun u : Fin n =>
        decide (v ∈ bandPatchNbr n hn u) = true) = nbrR v := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      dsimp only [bandPatchNbr, nbrR]
      split_ifs with h1 h2 h3' h4 h5 h6 h7 h8 h9 h10 <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] <;> omega
    rw [hEq]; dsimp only [nbrR]
    split_ifs with h1 h2 h3' h4 h5 h6 <;>
      (rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
       · simp only [Finset.mem_singleton, Fin.ext_iff]; omega
       · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega)

/-- For every `n ≥ 4`, there exists a connected (`0`-well-connected) 3-regular bipartite graph on
`(n, n)` vertices with an odd number of perfect matchings (`f2Rank = n`). -/
private theorem exists_connected_odd_matchings {n : ℕ} (hn : 4 ≤ n) :
    ∃ Γ : CubicBipartiteGraph n, Odd Γ.perfectMatchings.card ∧ IsWellConnected Γ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases h3 : ¬ (3 ∣ n)
  · -- Case 1: `3 ∤ n`. Use the circulant graph `adj u v := (v ∈ {u, u + 1, u + 2} mod n)`.
    let addM (a : Fin n) (k : ℕ) : Fin n := ⟨(a.val + k) % n, Nat.mod_lt _ (by omega)⟩
    let subM (a : Fin n) (k : ℕ) : Fin n := ⟨(a.val + n - k) % n, Nat.mod_lt _ (by omega)⟩
    have hmod_add : ∀ (a : Fin n) (k : ℕ), k < n →
        (a.val + k) % n = if a.val + k < n then a.val + k else a.val + k - n := by
      intro a k hk
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hmod_sub : ∀ (a : Fin n) (k : ℕ), k < n →
        (a.val + n - k) % n = if k ≤ a.val then a.val - k else a.val + n - k := by
      intro a k hk
      split_ifs with h
      · rw [Nat.mod_eq_sub_mod (by omega), show a.val + n - k - n = a.val - k by omega,
          Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    let Γ : CubicBipartiteGraph n :=
      { adj u v := decide (v = addM u 0 ∨ v = addM u 1 ∨ v = addM u 2)
        deg_left u := by
          have hEq : (Finset.univ.filter fun v : Fin n =>
              decide (v = addM u 0 ∨ v = addM u 1 ∨ v = addM u 2) = true) =
              {addM u 0, addM u 1, addM u 2} := by ext v; simp
          have h0 := hmod_add u 0 (by omega)
          have h1 := hmod_add u 1 (by omega)
          have h2 := hmod_add u 2 (by omega)
          rw [hEq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_singleton]
          · simp only [Finset.mem_singleton, Fin.ext_iff, addM]; split_ifs at h1 h2 <;> omega
          · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, addM]
            split_ifs at h0 h1 h2 <;> omega
        deg_right v := by
          have hiff : ∀ u : Fin n,
              (v = addM u 0 ∨ v = addM u 1 ∨ v = addM u 2) ↔
              (u = subM v 0 ∨ u = subM v 1 ∨ u = subM v 2) := fun u => by
            have ha0 := hmod_add u 0 (by omega)
            have ha1 := hmod_add u 1 (by omega)
            have ha2 := hmod_add u 2 (by omega)
            have hs0 := hmod_sub v 0 (by omega)
            have hs1 := hmod_sub v 1 (by omega)
            have hs2 := hmod_sub v 2 (by omega)
            simp only [Fin.ext_iff, addM, subM]
            split_ifs at ha0 ha1 ha2 hs0 hs1 hs2 <;> omega
          have hEq : (Finset.univ.filter fun u : Fin n =>
              decide (v = addM u 0 ∨ v = addM u 1 ∨ v = addM u 2) = true) =
              {subM v 0, subM v 1, subM v 2} := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
              Finset.mem_insert, Finset.mem_singleton]; exact hiff u
          have hs0 := hmod_sub v 0 (by omega)
          have hs1 := hmod_sub v 1 (by omega)
          have hs2 := hmod_sub v 2 (by omega)
          rw [hEq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_singleton]
          · simp only [Finset.mem_singleton, Fin.ext_iff, subM]; split_ifs at hs1 hs2 <;> omega
          · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, subM]
            split_ifs at hs0 hs1 hs2 <;> omega }
    refine ⟨Γ, ?_, isWellConnected_zero_of_connected (by omega) Γ ?_⟩
    · -- Prove `ker(f2Matrix Γ) = ⊥` (hence `f2Rank Γ = n` and `Odd #PM`).
      rw [← f2Rank_eq_full_iff_odd_perfectMatchings]
      have hker : ∀ x : Fin n → ZMod 2, (f2Matrix Γ).mulVec x = 0 → x = 0 := by
        intro x hx
        have hrow : ∀ u : Fin n, x (addM u 0) + x (addM u 1) + x (addM u 2) = 0 := fun u => by
          have hu := congrFun hx u
          simp only [Matrix.mulVec, dotProduct, f2Matrix_apply, Γ, Pi.zero_apply, ite_mul,
            one_mul,
            zero_mul, ← Finset.sum_filter] at hu
          have hS : (Finset.univ.filter fun v : Fin n =>
              decide (v = addM u 0 ∨ v = addM u 1 ∨ v = addM u 2) = true) =
              {addM u 0, addM u 1, addM u 2} := by ext v; simp
          have h0 := hmod_add u 0 (by omega)
          have h1 := hmod_add u 1 (by omega)
          have h2 := hmod_add u 2 (by omega)
          rw [hS, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, ← add_assoc] at hu
          · exact hu
          · simp only [Finset.mem_singleton, Fin.ext_iff, addM]; split_ifs at h1 h2 <;> omega
          · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, addM]
            split_ifs at h0 h1 h2 <;> omega
        have hper3 : ∀ u : Fin n, x (addM u 3) = x u := fun u => by
          have h1 := hrow u
          have h2 := hrow (addM u 1)
          have e0 : addM u 0 = u := Fin.ext (by simp [addM, Nat.mod_eq_of_lt u.isLt])
          have e1 : addM (addM u 1) 0 = addM u 1 :=
            Fin.ext (by simp [addM, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega : 0 < n))])
          have e2 : addM (addM u 1) 1 = addM u 2 := Fin.ext (by
            dsimp only [addM]; rw [Nat.mod_add_mod, add_assoc])
          have e3 : addM (addM u 1) 2 = addM u 3 := Fin.ext (by
            dsimp only [addM]; rw [Nat.mod_add_mod, add_assoc])
          rw [e0] at h1; rw [e1, e2, e3] at h2
          have hsum := congrArg₂ (· + ·) h1 h2
          simp only [add_zero] at hsum
          have hcancel : (x u + x (addM u 1) + x (addM u 2)) +
              (x (addM u 1) + x (addM u 2) + x (addM u 3)) = x u + x (addM u 3) := by
            ring_nf
            rw [show (2 : ZMod 2) = 0 from rfl]; simp
          rw [hcancel] at hsum
          exact zmod2_eq_of_add_eq_zero hsum
        have hper3k : ∀ k (u : Fin n), x (addM u (3 * k)) = x u := by
          intro k; induction k with
          | zero => intro u; congr 1; exact Fin.ext (by simp [addM, Nat.mod_eq_of_lt u.isLt])
          | succ k ih =>
            intro u
            have hstep : addM u (3 * (k + 1)) = addM (addM u (3 * k)) 3 := Fin.ext (by
              dsimp only [addM]; rw [Nat.mod_add_mod]; rw [show 3 * (k + 1) = 3 * k + 3 by ring,
                ← add_assoc])
            rw [hstep, hper3, ih]
        -- Since `3 ∤ n`, `gcd(3, n) = 1`, so `∃ k, (3 * k) % n = 1`, hence `x` is constant.
        have hex_k : ∃ k : ℕ, (3 * k) % n = 1 := by
          rcases (show n % 3 = 1 ∨ n % 3 = 2 by omega) with hm | hm
          · refine ⟨2 * (n / 3) + 1, ?_⟩
            rw [show 3 * (2 * (n / 3) + 1) = 1 + n * 2 by omega, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (by omega)]
          · refine ⟨n / 3 + 1, ?_⟩
            rw [show 3 * (n / 3 + 1) = 1 + n * 1 by omega, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (by omega)]
        obtain ⟨k, hk⟩ := hex_k
        have hper1 : ∀ u : Fin n, x (addM u 1) = x u := fun u => by
          have heq : addM u 1 = addM u (3 * k) := Fin.ext (by
            dsimp only [addM]
            rw [Nat.add_mod u.val (3 * k) n, hk, Nat.add_mod u.val 1 n,
              Nat.mod_eq_of_lt (by omega : 1 < n)])
          rw [heq, hper3k]
        ext u
        have h1 := hrow u
        have e0 : addM u 0 = u := Fin.ext (by simp [addM, Nat.mod_eq_of_lt u.isLt])
        have e2 : addM u 2 = addM (addM u 1) 1 := Fin.ext (by
          dsimp only [addM]; rw [Nat.mod_add_mod, add_assoc])
        rw [e0, e2, hper1, hper1, hper1] at h1
        have h3x : x u + x u + x u = x u := by rw [CharTwo.add_self_eq_zero, zero_add]
        rwa [h3x] at h1
      have hbot : LinearMap.ker (f2Matrix Γ).mulVecLin = ⊥ :=
        eq_bot_iff.mpr fun x hx => hker x hx
      have hrn := LinearMap.finrank_range_add_finrank_ker (f2Matrix Γ).mulVecLin
      rw [Module.finrank_pi (ZMod 2), Fintype.card_fin, hbot, finrank_bot, add_zero] at hrn
      exact hrn
    · -- Connectivity: `inl i` reaches `inr i` and `inr (i+1)`, hence `inl (i+1)`.
      have hreach0 : ∀ x : Fin n ⊕ Fin n, Γ.ReachableIn Finset.univ (Sum.inl ⟨0, by omega⟩) x := by
        have hstepL : ∀ i : ℕ, (hi : i < n) →
            Γ.ReachableIn Finset.univ (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨i, hi⟩) := by
          intro i; induction i with
          | zero => intro _; exact Γ.reachableIn_refl _ _
          | succ i ih =>
            intro hi
            have h1 := ih (by omega)
            have hadj1 : Γ.bipAdj (Sum.inl ⟨i, by omega⟩) (Sum.inr ⟨i + 1, hi⟩) = true := by
              simp only [CubicBipartiteGraph.bipAdj_inl_inr, Γ, decide_eq_true_eq,
                Fin.ext_iff, addM]
              right; left; exact (Nat.mod_eq_of_lt hi).symm
            have hadj2 : Γ.bipAdj (Sum.inr ⟨i + 1, hi⟩) (Sum.inl ⟨i + 1, hi⟩) = true := by
              simp only [CubicBipartiteGraph.bipAdj_inr_inl, Γ, decide_eq_true_eq,
                Fin.ext_iff, addM]
              left; exact (Nat.mod_eq_of_lt hi).symm
            exact Relation.ReflTransGen.tail
              (Relation.ReflTransGen.tail h1 ⟨Finset.mem_univ _, Finset.mem_univ _, hadj1⟩)
              ⟨Finset.mem_univ _, Finset.mem_univ _, hadj2⟩
        intro x
        rcases x with ⟨i, hi⟩ | ⟨j, hj⟩
        · exact hstepL i hi
        · have hadj : Γ.bipAdj (Sum.inl ⟨j, hj⟩) (Sum.inr ⟨j, hj⟩) = true := by
            simp only [CubicBipartiteGraph.bipAdj_inl_inr, Γ, decide_eq_true_eq,
              Fin.ext_iff, addM]
            left; exact (Nat.mod_eq_of_lt hj).symm
          exact Relation.ReflTransGen.tail (hstepL j hj)
            ⟨Finset.mem_univ _, Finset.mem_univ _, hadj⟩
      intro x y
      exact Γ.reachableIn_trans _ (Γ.reachableIn_symm _ (hreach0 x)) (hreach0 y)
  · -- Case 2: `3 ∣ n`, so `n ≥ 6`. Use `bandPatchGraph n hn6`.
    push Not at h3
    have hn6 : 6 ≤ n := by rcases h3 with ⟨q, hq⟩; omega
    let f0 : Fin n := ⟨0, by omega⟩
    let f1 : Fin n := ⟨1, by omega⟩
    let fm4 : Fin n := ⟨n - 4, by omega⟩
    let fm3 : Fin n := ⟨n - 3, by omega⟩
    let fm2 : Fin n := ⟨n - 2, by omega⟩
    let fm1 : Fin n := ⟨n - 1, by omega⟩
    let Γ : CubicBipartiteGraph n := bandPatchGraph n hn6
    refine ⟨Γ, ?_, isWellConnected_zero_of_connected (by omega) Γ ?_⟩
    · -- Prove `ker(f2Matrix Γ) = ⊥`.
      rw [← f2Rank_eq_full_iff_odd_perfectMatchings]
      have hker : ∀ x : Fin n → ZMod 2, (f2Matrix Γ).mulVec x = 0 → x = 0 := by
        intro x hx
        have hrow_sum : ∀ u : Fin n, ∑ v ∈ bandPatchNbr n hn6 u, x v = 0 := fun u => by
          have hu := congrFun hx u
          simp only [Matrix.mulVec, dotProduct, f2Matrix_apply, Γ, bandPatchGraph,
            Pi.zero_apply,
            ite_mul, one_mul, zero_mul, ← Finset.sum_filter] at hu
          have hS : (Finset.univ.filter fun v : Fin n =>
              decide (v ∈ bandPatchNbr n hn6 u) = true) = bandPatchNbr n hn6 u := by
            ext v; simp
          rwa [hS] at hu
        have hband : ∀ i : ℕ, (hi : i < n - 4) →
            x ⟨i, by omega⟩ + x ⟨i + 1, by omega⟩ + x ⟨i + 2, by omega⟩ = 0 := fun i hi => by
          have h1 := hrow_sum ⟨i, by omega⟩
          simp only [bandPatchNbr, hi, ↓reduceDIte] at h1
          rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, ← add_assoc] at h1
          · exact h1
          · simp [Fin.ext_iff]
          · simp [Fin.ext_iff]
        -- Induction shows `x ⟨i, _⟩ = x ⟨i % 3, _⟩` for all `i ≤ n - 3`.
        have hper : ∀ i : ℕ, (hi : i ≤ n - 3) →
            x ⟨i, by omega⟩ = x ⟨i % 3, by omega⟩ := by
          intro i
          induction i using Nat.strong_induction_on with
          | ind i ih =>
            intro hi
            by_cases hlt3 : i < 3
            · congr 1; exact Fin.ext (Nat.mod_eq_of_lt hlt3).symm
            · have hb1 := hband (i - 3) (by omega)
              have hb2 := hband (i - 2) (by omega)
              have hstep : x ⟨i, by omega⟩ = x ⟨i - 3, by omega⟩ := by
                have e1 : (⟨i - 3 + 1, by omega⟩ : Fin n) = ⟨i - 2, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                have e2 : (⟨i - 3 + 2, by omega⟩ : Fin n) = ⟨i - 1, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                have e3 : (⟨i - 2 + 1, by omega⟩ : Fin n) = ⟨i - 1, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                have e4 : (⟨i - 2 + 2, by omega⟩ : Fin n) = ⟨i, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rw [e1, e2] at hb1; rw [e3, e4] at hb2
                have hsum := congrArg₂ (· + ·) hb1 hb2
                simp only [add_zero] at hsum
                have hc : (x ⟨i - 3, by omega⟩ + x ⟨i - 2, by omega⟩ + x ⟨i - 1, by omega⟩) +
                    (x ⟨i - 2, by omega⟩ + x ⟨i - 1, by omega⟩ + x ⟨i, by omega⟩) =
                    x ⟨i - 3, by omega⟩ + x ⟨i, by omega⟩ := by
                  ring_nf; rw [show (2 : ZMod 2) = 0 from rfl]; simp
                rw [hc] at hsum
                exact zmod2_eq_of_add_eq_zero hsum
              rw [hstep, ih (i - 3) (by omega) (by omega)]
              congr 1; exact Fin.ext (by dsimp only; omega)
        -- Evaluate the last 4 rows using `3 ∣ n`: `(n - 4) % 3 = 2`, `(n - 3) % 3 = 0`.
        have hm3_eq : x fm3 = x f0 := by
          have := hper (n - 3) (le_refl _)
          have hmod : (n - 3) % 3 = 0 := by rcases h3 with ⟨q, hq⟩; omega
          simpa [fm3, f0, hmod] using this
        have hm4_eq : x fm4 = x ⟨2, by omega⟩ := by
          have := hper (n - 4) (by omega)
          have hmod : (n - 4) % 3 = 2 := by rcases h3 with ⟨q, hq⟩; omega
          simpa [fm4, hmod] using this
        have hr1 : x f0 + x fm3 + x fm2 = 0 := by
          have h := hrow_sum fm4
          have hnot : ¬ (fm4.val < n - 4) := by dsimp [fm4]; omega
          simp only [bandPatchNbr, hnot, ↓reduceDIte, fm4, ↓reduceIte] at h
          rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, ← add_assoc] at h
          · exact h
          · simp only [Finset.mem_singleton, Fin.ext_iff]; omega
          · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        have hr2 : x f1 + x fm2 + x fm1 = 0 := by
          have h := hrow_sum fm3
          have hnot1 : ¬ (fm3.val < n - 4) := by dsimp [fm3]; omega
          have hnot2 : fm3.val ≠ n - 4 := by dsimp [fm3]; omega
          simp only [bandPatchNbr, hnot1, ↓reduceDIte, hnot2, ↓reduceIte, fm3] at h
          rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, ← add_assoc] at h
          · exact h
          · simp only [Finset.mem_singleton, Fin.ext_iff]; omega
          · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        have hr3 : x f0 + x fm3 + x fm1 = 0 := by
          have h := hrow_sum fm2
          have hnot1 : ¬ (fm2.val < n - 4) := by dsimp [fm2]; omega
          have hnot2 : fm2.val ≠ n - 4 := by dsimp [fm2]; omega
          have hnot3 : fm2.val ≠ n - 3 := by dsimp [fm2]; omega
          simp only [bandPatchNbr, hnot1, ↓reduceDIte, hnot2, hnot3, ↓reduceIte, fm2] at h
          rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, ← add_assoc] at h
          · exact h
          · simp only [Finset.mem_singleton, Fin.ext_iff]; omega
          · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        have hr4 : x fm4 + x fm2 + x fm1 = 0 := by
          have h := hrow_sum fm1
          have hnot1 : ¬ (fm1.val < n - 4) := by dsimp [fm1]; omega
          have hnot2 : fm1.val ≠ n - 4 := by dsimp [fm1]; omega
          have hnot3 : fm1.val ≠ n - 3 := by dsimp [fm1]; omega
          have hnot4 : fm1.val ≠ n - 2 := by dsimp [fm1]; omega
          simp only [bandPatchNbr, hnot1, ↓reduceDIte, hnot2, hnot3, hnot4, ↓reduceIte, fm1] at h
          rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, ← add_assoc] at h
          · exact h
          · simp only [Finset.mem_singleton, Fin.ext_iff]; omega
          · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        have hxm2 : x fm2 = 0 := by
          rw [hm3_eq, CharTwo.add_self_eq_zero, zero_add] at hr1; exact hr1
        have hxm1 : x fm1 = 0 := by
          rw [hm3_eq, CharTwo.add_self_eq_zero, zero_add] at hr3; exact hr3
        have hxf1 : x f1 = 0 := by rw [hxm2, hxm1, add_zero, add_zero] at hr2; exact hr2
        have hxm4 : x fm4 = 0 := by rw [hxm2, hxm1, add_zero, add_zero] at hr4; exact hr4
        have hxf2 : x ⟨2, by omega⟩ = 0 := by rwa [← hm4_eq]
        have hxf0 : x f0 = 0 := by
          have h0 := hband 0 (by omega)
          change x f0 + x f1 + x ⟨2, by omega⟩ = 0 at h0
          rw [hxf1, hxf2, add_zero, add_zero] at h0; exact h0
        ext ⟨i, hi⟩
        by_cases hle : i ≤ n - 3
        · rw [hper i hle]
          rcases (show i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 by omega) with hm | hm | hm
          · simp only [hm]; exact hxf0
          · simp only [hm]; exact hxf1
          · simp only [hm]; exact hxf2
        · rcases (show i = n - 2 ∨ i = n - 1 by omega) with rfl | rfl
          · exact hxm2
          · exact hxm1
      have hbot : LinearMap.ker (f2Matrix Γ).mulVecLin = ⊥ :=
        eq_bot_iff.mpr fun x hx => hker x hx
      have hrn := LinearMap.finrank_range_add_finrank_ker (f2Matrix Γ).mulVecLin
      rw [Module.finrank_pi (ZMod 2), Fintype.card_fin, hbot, finrank_bot, add_zero] at hrn
      exact hrn
    · -- Connectivity of the patched band graph.
      have hadj_of_mem : ∀ u v, v ∈ bandPatchNbr n hn6 u →
          Γ.bipAdj (Sum.inl u) (Sum.inr v) = true :=
        fun u v h => by simp [CubicBipartiteGraph.bipAdj_inl_inr, Γ, bandPatchGraph, h]
      have hreach0 : ∀ x : Fin n ⊕ Fin n, Γ.ReachableIn Finset.univ (Sum.inl f0) x := by
        have hbandL : ∀ i : ℕ, (hi : i < n - 4) →
            Γ.ReachableIn Finset.univ (Sum.inl f0) (Sum.inl ⟨i, by omega⟩) := by
          intro i; induction i with
          | zero => intro _; exact Γ.reachableIn_refl _ _
          | succ i ih =>
            intro hi
            have h1 := ih (by omega)
            have ha1 : Γ.bipAdj (Sum.inl ⟨i, by omega⟩) (Sum.inr ⟨i + 1, by omega⟩) = true :=
              hadj_of_mem _ _ (by simp [bandPatchNbr, show i < n - 4 by omega])
            have ha2 : Γ.bipAdj (Sum.inr ⟨i + 1, by omega⟩) (Sum.inl ⟨i + 1, by omega⟩) = true := by
              rw [Γ.bipAdj_symm]; exact hadj_of_mem _ _ (by simp [bandPatchNbr, hi])
            exact Relation.ReflTransGen.tail
              (Relation.ReflTransGen.tail h1 ⟨Finset.mem_univ _, Finset.mem_univ _, ha1⟩)
              ⟨Finset.mem_univ _, Finset.mem_univ _, ha2⟩
        have hrf0 : Γ.ReachableIn Finset.univ (Sum.inl f0) (Sum.inr f0) :=
          Relation.ReflTransGen.single ⟨Finset.mem_univ _, Finset.mem_univ _,
            hadj_of_mem _ _ (by simp [bandPatchNbr, f0, show 0 < n - 4 by omega])⟩
        have hrf1 : Γ.ReachableIn Finset.univ (Sum.inl f0) (Sum.inr f1) :=
          Relation.ReflTransGen.single ⟨Finset.mem_univ _, Finset.mem_univ _,
            hadj_of_mem _ _ (by simp [bandPatchNbr, f0, f1, show 0 < n - 4 by omega])⟩
        have hlm4 : Γ.ReachableIn Finset.univ (Sum.inl f0) (Sum.inl fm4) :=
          Relation.ReflTransGen.tail hrf0 ⟨Finset.mem_univ _, Finset.mem_univ _, by
            rw [Γ.bipAdj_symm]; exact hadj_of_mem _ _ (by simp [bandPatchNbr, fm4, f0])⟩
        have hrm2 : Γ.ReachableIn Finset.univ (Sum.inl f0) (Sum.inr fm2) :=
          Relation.ReflTransGen.tail hlm4 ⟨Finset.mem_univ _, Finset.mem_univ _,
            hadj_of_mem _ _ (by simp [bandPatchNbr, fm4, fm2])⟩
        have hlm3 : Γ.ReachableIn Finset.univ (Sum.inl f0) (Sum.inl fm3) :=
          Relation.ReflTransGen.tail hrf1 ⟨Finset.mem_univ _, Finset.mem_univ _, by
            rw [Γ.bipAdj_symm]
            have hnot : ¬ (fm3.val < n - 4) := by dsimp [fm3]; omega
            have hne : fm3.val ≠ n - 4 := by dsimp [fm3]; omega
            exact hadj_of_mem _ _ (by simp [bandPatchNbr, hnot, hne, fm3, f1])⟩
        have hlm2 : Γ.ReachableIn Finset.univ (Sum.inl f0) (Sum.inl fm2) :=
          Relation.ReflTransGen.tail hrf0 ⟨Finset.mem_univ _, Finset.mem_univ _, by
            rw [Γ.bipAdj_symm]
            have h1 : ¬ (fm2.val < n - 4) := by dsimp [fm2]; omega
            have h2 : fm2.val ≠ n - 4 := by dsimp [fm2]; omega
            have h3' : fm2.val ≠ n - 3 := by dsimp [fm2]; omega
            exact hadj_of_mem _ _ (by simp [bandPatchNbr, h1, h2, h3', fm2, f0])⟩
        have hlm1 : Γ.ReachableIn Finset.univ (Sum.inl f0) (Sum.inl fm1) :=
          Relation.ReflTransGen.tail hrm2 ⟨Finset.mem_univ _, Finset.mem_univ _, by
            rw [Γ.bipAdj_symm]
            have h1 : ¬ (fm1.val < n - 4) := by dsimp [fm1]; omega
            have h2 : fm1.val ≠ n - 4 := by dsimp [fm1]; omega
            have h3' : fm1.val ≠ n - 3 := by dsimp [fm1]; omega
            have h4 : fm1.val ≠ n - 2 := by dsimp [fm1]; omega
            exact hadj_of_mem _ _ (by simp [bandPatchNbr, h1, h2, h3', h4, fm1, fm2])⟩
        intro x
        rcases x with ⟨i, hi⟩ | ⟨j, hj⟩
        · by_cases hlt : i < n - 4
          · exact hbandL i hlt
          · rcases (show i = n - 4 ∨ i = n - 3 ∨ i = n - 2 ∨ i = n - 1 by omega) with
              rfl | rfl | rfl | rfl
            · exact hlm4
            · exact hlm3
            · exact hlm2
            · exact hlm1
        · by_cases hlt : j < n - 4
          · exact Relation.ReflTransGen.tail (hbandL j hlt) ⟨Finset.mem_univ _, Finset.mem_univ _,
              hadj_of_mem _ _ (by simp [bandPatchNbr, hlt])⟩
          · rcases (show j = n - 4 ∨ j = n - 3 ∨ j = n - 2 ∨ j = n - 1 by omega) with
              rfl | rfl | rfl | rfl
            · exact Relation.ReflTransGen.tail hlm1 ⟨Finset.mem_univ _, Finset.mem_univ _, by
                have h1 : ¬ (fm1.val < n - 4) := by dsimp [fm1]; omega
                have h2 : fm1.val ≠ n - 4 := by dsimp [fm1]; omega
                have h3' : fm1.val ≠ n - 3 := by dsimp [fm1]; omega
                have h4 : fm1.val ≠ n - 2 := by dsimp [fm1]; omega
                exact hadj_of_mem _ _ (by simp [bandPatchNbr, h1, h2, h3', h4, fm1])⟩
            · exact Relation.ReflTransGen.tail hlm4 ⟨Finset.mem_univ _, Finset.mem_univ _,
                hadj_of_mem _ _ (by simp [bandPatchNbr, fm4])⟩
            · exact hrm2
            · exact Relation.ReflTransGen.tail hlm3 ⟨Finset.mem_univ _, Finset.mem_univ _, by
                have h1 : ¬ (fm3.val < n - 4) := by dsimp [fm3]; omega
                have h2 : fm3.val ≠ n - 4 := by dsimp [fm3]; omega
                exact hadj_of_mem _ _ (by simp [bandPatchNbr, h1, h2, fm3])⟩
      intro x y
      exact Γ.reachableIn_trans _ (Γ.reachableIn_symm _ (hreach0 x)) (hreach0 y)

/-! ### Theorem 24: Well-Connected 3-Regular Bipartite Graphs with Odd `#PM` -/

/-- Elementary inequality `4000 * (12 * k + 30) ≤ 2 ^ k` for all `k ≥ 21`. -/
private theorem log_slack_bound : ∀ k : ℕ, 21 ≤ k → 4000 * (12 * k + 30) ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    omega

/-- **Theorem 24**: There exists a constant `c > 0` such that for all `n ≥ 4`, there is a
3-regular bipartite graph `Γ` on `(n, n)` vertices that has an odd number of perfect matchings
and is `⌊c * n⌋`-well-connected. -/
theorem exists_wellConnected_odd_matchings :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 4 ≤ n →
      ∃ Γ : CubicBipartiteGraph n,
        Odd Γ.perfectMatchings.card ∧ IsWellConnected Γ (Nat.floor (c * (n : ℝ))) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨1 / (2 ^ 21 : ℝ), by positivity, fun n hn => ?_⟩
  by_cases hsmall : n < 2 ^ 21
  · have hfloor0 : Nat.floor ((1 / (2 ^ 21 : ℝ)) * (n : ℝ)) = 0 := by
      apply Nat.floor_eq_zero.mpr
      have hn_r : (n : ℝ) < (2 ^ 21 : ℝ) := by exact_mod_cast hsmall
      rw [one_div_mul_eq_div, div_lt_one (by positivity)]; exact hn_r
    rw [hfloor0]
    exact exists_connected_odd_matchings hn
  · have hn_big : 2 ^ 21 ≤ n := not_lt.mp hsmall
    -- Step 1: Pick `t ∈ disjointTripleFinset n` that is both a `(1/400)`-expander
    -- and has `f2Rank ≥ n - (3 * Nat.log 2 n + 7)`.
    have hexp_half := card_expander_triples_gt_half (by omega : 651 ≤ n)
    have hrk_half := card_highRank_triples_ge_half (by omega : 4 ≤ n)
    let E := (disjointTripleFinset n).filter fun t =>
      ∃ h : t ∈ disjointTripleFinset n, IsAlphaExpander (tripleGraph t h) (1 / 400)
    let R := (disjointTripleFinset n).filter fun t =>
      ∃ h : t ∈ disjointTripleFinset n, n - (3 * Nat.log 2 n + 7) ≤ f2Rank (tripleGraph t h)
    have hinter_ne : (E ∩ R).Nonempty := by
      refine Finset.card_pos.mp ?_
      have h1 := Finset.card_union_add_card_inter E R
      have h2 : (E ∪ R).card ≤ (disjointTripleFinset n).card := Finset.card_le_card
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have h3 : ((disjointTripleFinset n).card : ℝ) < (E.card : ℝ) + (R.card : ℝ) := by
        linarith
      have h4 : (disjointTripleFinset n).card < E.card + R.card := by exact_mod_cast h3
      omega
    obtain ⟨t, htER⟩ := hinter_ne
    obtain ⟨htE, htR⟩ := Finset.mem_inter.mp htER
    obtain ⟨htd, _, hexp⟩ := Finset.mem_filter.mp htE
    obtain ⟨_, _, hrk0⟩ := Finset.mem_filter.mp htR
    let Γ₀ := tripleGraph t htd
    have hrk0' : n - (3 * Nat.log 2 n + 7) ≤ f2Rank Γ₀ := hrk0
    -- Step 2: `Γ₀` is `k₀`-well-connected with `k₀ = n / 2000`.
    have hwc0 : IsWellConnected Γ₀ (n / 2000) := by
      refine isWellConnected_of_isAlphaExpander (α := 1 / 400) (by norm_num) Γ₀ hexp ?_
      have hle : ((n / 2000 : ℕ) : ℝ) ≤ (n : ℝ) / 2000 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2000)]
        exact_mod_cast Nat.div_mul_le_self n 2000
      have hpos : (0 : ℝ) < (n : ℝ) := by positivity
      have hconst : (1 / 2000 : ℝ) < 2 * (1 / 400) / (9 + 1 / 400) := by norm_num
      nlinarith
    -- Step 3: Repeatedly apply `exists_switch_rank_gt` until `f2Rank Γ = n`.
    have hiter : ∀ d : ℕ, ∀ (Γ : CubicBipartiteGraph n) (k : ℕ),
        n - f2Rank Γ = d → 4 * d ≤ k → IsWellConnected Γ k →
        ∃ Γ' : CubicBipartiteGraph n, f2Rank Γ' = n ∧ IsWellConnected Γ' (k - 4 * d) := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro Γ k hd hdk hwc
        by_cases hd0 : d = 0
        · subst hd0
          have hrk_le : f2Rank Γ ≤ n := by
            have hrn := LinearMap.finrank_range_add_finrank_ker (f2Matrix Γ).mulVecLin
            rw [Module.finrank_pi (ZMod 2), Fintype.card_fin] at hrn
            rw [f2Rank_def]; omega
          exact ⟨Γ, by omega, by simpa using hwc⟩
        · have hrk_lt : f2Rank Γ < n := by omega
          obtain ⟨u₁, v₁, u₂, v₂, hsw, hgt⟩ := exists_switch_rank_gt (by omega) Γ hrk_lt
          let Γ₁ := Γ.switch u₁ v₁ u₂ v₂ hsw
          have hgt' : f2Rank Γ < f2Rank Γ₁ := hgt
          have hwc₁ : IsWellConnected Γ₁ (k - 4) := isWellConnected_switch Γ hsw hwc (by omega)
          have hd1_lt : n - f2Rank Γ₁ < d := by omega
          obtain ⟨Γ', hfull, hwc'⟩ := ih (n - f2Rank Γ₁) hd1_lt Γ₁ (k - 4) rfl (by omega) hwc₁
          refine ⟨Γ', hfull, fun S hS => ?_⟩
          have h1 := hwc' S hS
          omega
    have hlog_ge21 : 21 ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hn_big
    have hpow_le : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hslack : 4000 * (12 * Nat.log 2 n + 30) ≤ n :=
      (log_slack_bound (Nat.log 2 n) hlog_ge21).trans hpow_le
    have hdef_le : n - f2Rank Γ₀ ≤ 3 * Nat.log 2 n + 7 := by omega
    obtain ⟨Γ', hfull, hwc'⟩ := hiter (n - f2Rank Γ₀) Γ₀ (n / 2000) rfl (by omega) hwc0
    refine ⟨Γ', (f2Rank_eq_full_iff_odd_perfectMatchings Γ').mp hfull, fun S hS => ?_⟩
    have hgt := hwc' S hS
    have hfloor_le : Nat.floor ((1 / (2 ^ 21 : ℝ)) * (n : ℝ)) ≤ n / 4000 := by
      refine Nat.floor_le_of_le ?_
      have h1 : (n : ℝ) / (2 ^ 21 : ℝ) ≤ ((n / 4000 : ℕ) : ℝ) := by
        have hnat : n ≤ 4000 * (n / 4000) + 4000 := by omega
        have hn_r : (2 ^ 21 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
        have hnat_r : (n : ℝ) ≤ 4000 * ((n / 4000 : ℕ) : ℝ) + 4000 := by exact_mod_cast hnat
        linarith
      rw [one_div_mul_eq_div]; exact h1
    omega

end

end Papers.lipics_itcs_2022_52
