module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia G. Berloff, "Complex matter field
   universal models with optimal scaling for solving combinatorial optimization problems",
   arXiv:2201.10595, https://arxiv.org/abs/2201.10595. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PhaseColoring

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2201_10595.Defs

/-!
# Travelling Salesman Problem in Ising vs. Complex Matter Field Formulations

This module formalizes the Travelling Salesman Problem (TSP) Hamiltonians and scaling results from
`arXiv:2201.10595` (`main.tex` lines 117–129, Eq. (6)  and Eq. (7) ),
under standard Lean axioms:

- **Ising TSP Hamiltonian (`H_{TS}`, `Eq. (6)`, `main.tex:119–123`)**: defined on `N²` binary spins
  `V × Fin N → ℤˣ` with cyclic step convention `N + 1 ≡ 1` and graph/non-edge weight completion
  `W_{uv} = w_{uv}` on `E(G)` and `W_{uv} = w̄ > max w` off `E(G)`. We prove exact tour-cost
  evaluation on permutation states and penalty dominance when `A > N * w̄`.
- **CFH TSP Hamiltonian (`\widetilde{H_{TS}}`, `Eq. (7)`, `main.tex:127`)**: defined on `N` complex
  oscillators `V → ℂ`.
  1. On **bijective** discrete-phase assignments `σ : V ≃ Fin N` (`ψ_v = exp(2π i σ(v) / N)`), we
     prove `\widetilde{H_{TS}}(ψ_σ) = N² ∑_i W_{σ⁻¹(i+1), σ⁻¹(i)}`, matching `N²` times the cyclic
     tour cost (`cfhTSPHamiltonian_bijective_tour_eq`).
  2. Over **unconstrained** discrete-phase assignments `V → Fin N`, because Eq. (7) omits a
     pairwise phase-distinctness penalty, the synchronous state `ψ ≡ 1` evaluates to `0`, strictly
     below the positive energy of every valid tour when edge weights are positive
     (`cfhTSPHamiltonian_const_one_lt_tour` + `K_3` witness
     `cfhTSP_triangle_counterexample_witness`, recorded in `README.md` `## Formalization Notes`).
  3. Adding the pairwise distinctness penalty `A ∑_{u ≠ v} Φ_N(ψ_u, ψ_v)`
     (`repairedCfhTSPHamiltonian`, mirroring the column-distinctness term of Eq. (9)) preserves all
     bijective tour values and restores exact unconstrained discrete-phase global minimization
     whenever `N * w̄ < 2 * A` (`repairedCfhTSPHamiltonian_gt_tour_of_not_injective`).
-/

public section

open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2201_10595

open PaperLib

universe u

variable {V : Type u}

/-! ### 1. Cyclic Tour Step & TSP Weight Completion (`main.tex:117–123`) -/

/-- Cyclic step successor `i ↦ (i + 1) mod N` on `Fin N` (`N + 1 = 1` in `main.tex:123`). -/
def cyclicNext {N : ℕ} [NeZero N] (i : Fin N) : Fin N :=
  ⟨(i.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

/-- For `N ≥ 2`, `cyclicNext i` has no fixed points (`cyclicNext i ≠ i`). -/
theorem cyclicNext_ne_self {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : Fin N) :
    cyclicNext i ≠ i := by
  intro heq
  have hval : (i.val + 1) % N = i.val := congrArg Fin.val heq
  have hi := i.isLt
  by_cases hlast : i.val + 1 = N
  · rw [hlast, Nat.mod_self] at hval
    omega
  · have hlt : i.val + 1 < N := by omega
    rw [Nat.mod_eq_of_lt hlt] at hval
    omega

/-- Cyclic successor `cyclicNext` is bijective on `Fin N`. -/
theorem cyclicNext_bijective (N : ℕ) [NeZero N] :
    Function.Bijective (cyclicNext (N := N)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j hij ↦ ?_, rfl⟩
  have hmod : (i.val + 1) % N = (j.val + 1) % N := congrArg Fin.val hij
  have hi := i.isLt
  have hj := j.isLt
  by_cases hi1 : i.val + 1 = N <;> by_cases hj1 : j.val + 1 = N
  · exact Fin.ext (by omega)
  · rw [hi1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  · rw [hj1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    exact Fin.ext (by omega)

/-- TSP coupling completion `W_{uv} = w_{uv}` on `E(G)` and `W_{uv} = w̄` off `E(G)`
(`main.tex:123`). -/
def tspCouplingMatrix (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ)
    (wBar : ℝ) (u v : V) : ℝ :=
  if G.Adj u v then w u v else wBar

/-- Total directed cyclic tour weight `∑_{i : Fin N} W(σ⁻¹(i), σ⁻¹(i+1))` of a vertex ordering
`σ : V ≃ Fin N`. -/
noncomputable def tspTourCost {N : ℕ} [NeZero N] (W : V → V → ℝ) (σ : V ≃ Fin N) : ℝ :=
  ∑ i : Fin N, W (σ.symm i) (σ.symm (cyclicNext i))

/-! ### 2. Ising TSP Hamiltonian (`Eq. (6)`, , `main.tex:119–123`) -/

/-- Ising TSP Hamiltonian `H_{TS}` on `|V| * N` binary spins `V × Fin N → ℤˣ`
(`Eq. (6)`, , `main.tex:119–121`). -/
noncomputable def isingTSPHamiltonian [Fintype V] [DecidableEq V] {N : ℕ} [NeZero N]
    (A : ℝ) (W : V → V → ℝ) (s : V × Fin N → ℤˣ) : ℝ :=
  A * (∑ v : V, (1 - ∑ i : Fin N, SimpleGraph.spinIndicator (s (v, i))) ^ 2) +
    A * (∑ i : Fin N, (1 - ∑ v : V, SimpleGraph.spinIndicator (s (v, i))) ^ 2) +
    ∑ u : V, ∑ v ∈ Finset.univ.erase u,
      W u v * ∑ i : Fin N,
        SimpleGraph.spinIndicator (s (u, i)) * SimpleGraph.spinIndicator (s (v, cyclicNext i))

/-- Canonical one-hot Ising spin configuration encoding a tour `σ : V ≃ Fin N`. -/
def tourIsingSpins {N : ℕ} (σ : V ≃ Fin N) (p : V × Fin N) : ℤˣ :=
  if p.2 = σ p.1 then 1 else -1

/-- **Ising TSP Tour Evaluation (`Eq. (6)`, `main.tex:119–123`)**: for `N ≥ 2` and any tour
bijection `σ : V ≃ Fin N`, both `A`-weighted constraints vanish and `H_{TS}` equals the cyclic tour
cost `tspTourCost W σ`. -/
theorem isingTSPHamiltonian_tourIsingSpins [Fintype V] [DecidableEq V] {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) (A : ℝ) (W : V → V → ℝ) (σ : V ≃ Fin N) :
    isingTSPHamiltonian A W (tourIsingSpins σ) = tspTourCost W σ := by
  unfold isingTSPHamiltonian tspTourCost
  have hspin (v : V) (i : Fin N) :
      SimpleGraph.spinIndicator (tourIsingSpins σ (v, i)) = if i = σ v then 1 else 0 := by
    by_cases h : i = σ v <;> simp [tourIsingSpins, h]
  have hp1 : (∑ v : V, (1 - ∑ i : Fin N,
      SimpleGraph.spinIndicator (tourIsingSpins σ (v, i))) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    simp [hspin]
  have hp2 : (∑ i : Fin N, (1 - ∑ v : V,
      SimpleGraph.spinIndicator (tourIsingSpins σ (v, i))) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hsum_v : (∑ v : V, SimpleGraph.spinIndicator (tourIsingSpins σ (v, i))) = 1 := by
      rw [Finset.sum_eq_single (σ.symm i)]
      · simp [hspin]
      · intro v _ hv
        have hne : i ≠ σ v := fun h ↦ hv (by simpa using congrArg σ.symm h.symm)
        simp [hspin, hne]
      · intro hnotmem
        exact absurd (Finset.mem_univ _) hnotmem
    simp [hsum_v]
  rw [hp1, hp2, mul_zero, add_zero, zero_add]
  -- Swap outer vertex sums and step sum `i : Fin N`.
  have hinner (u v : V) :
      W u v * (∑ i : Fin N, SimpleGraph.spinIndicator (tourIsingSpins σ (u, i)) *
          SimpleGraph.spinIndicator (tourIsingSpins σ (v, cyclicNext i))) =
        ∑ i : Fin N,
          if u = σ.symm i ∧ v = σ.symm (cyclicNext i) then W u v else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hspin, hspin]
    by_cases h1 : u = σ.symm i
    · subst h1
      by_cases h2 : v = σ.symm (cyclicNext i)
      · subst h2
        simp
      · have hj : cyclicNext i ≠ σ v := fun h ↦ h2 (by simpa using (congrArg σ.symm h).symm)
        simp [h2, hj]
    · have hi : i ≠ σ u := fun h ↦ h1 (by simpa using (congrArg σ.symm h).symm)
      simp [h1, hi]
  simp_rw [hinner]
  have herase (u : V) :
      (∑ v ∈ Finset.univ.erase u, ∑ i : Fin N,
          if u = σ.symm i ∧ v = σ.symm (cyclicNext i) then W u v else 0) =
        ∑ v : V, ∑ i : Fin N,
          if u = σ.symm i ∧ v = σ.symm (cyclicNext i) then W u v else 0 := by
    rw [← Finset.sum_erase_add Finset.univ
      (fun v ↦ ∑ i : Fin N, if u = σ.symm i ∧ v = σ.symm (cyclicNext i) then W u v else 0)
      (Finset.mem_univ u)]
    have hdiag : (∑ i : Fin N,
        if u = σ.symm i ∧ u = σ.symm (cyclicNext i) then W u u else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : σ.symm i ≠ σ.symm (cyclicNext i) := fun h ↦
        cyclicNext_ne_self hN i (σ.symm.injective h.symm)
      by_cases hu : u = σ.symm i
      · subst hu
        simp [hne]
      · simp [hu]
    rw [hdiag, add_zero]
  simp_rw [herase]
  conv_lhs =>
    arg 2
    ext u
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (σ.symm i)]
  · rw [Finset.sum_eq_single (σ.symm (cyclicNext i))]
    · simp
    · intro v _ hv
      simp only [hv, and_false, ite_false]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro u _ hu
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    simp only [hu, false_and, ite_false]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Nonnegativity of `isingTSPHamiltonian` whenever `A ≥ 0` and off-diagonal weights are
nonnegative. -/
theorem isingTSPHamiltonian_nonneg [Fintype V] [DecidableEq V] {N : ℕ} [NeZero N]
    {A : ℝ} (hA : 0 ≤ A) {W : V → V → ℝ} (hW_nonneg : ∀ u v, u ≠ v → 0 ≤ W u v)
    (s : V × Fin N → ℤˣ) :
    0 ≤ isingTSPHamiltonian A W s := by
  unfold isingTSPHamiltonian
  have hp1 : 0 ≤ ∑ v : V, (1 - ∑ i : Fin N, SimpleGraph.spinIndicator (s (v, i))) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hp2 : 0 ≤ ∑ i : Fin N, (1 - ∑ v : V, SimpleGraph.spinIndicator (s (v, i))) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw :
      0 ≤ ∑ u : V, ∑ v ∈ Finset.univ.erase u, W u v * ∑ i : Fin N,
        SimpleGraph.spinIndicator (s (u, i)) * SimpleGraph.spinIndicator (s (v, cyclicNext i)) := by
    refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v hv ↦ ?_
    have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    refine mul_nonneg (hW_nonneg u v huv) (Finset.sum_nonneg fun i _ ↦ ?_)
    exact mul_nonneg (SimpleGraph.spinIndicator_nonneg _) (SimpleGraph.spinIndicator_nonneg _)
  nlinarith

/-- **Ising TSP Penalty Dominance (`Eq. (6)`, `main.tex:119–123`)**: for `N ≥ 2`, nonnegative
off-diagonal weights bounded by `wBar` (`0 ≤ W u v ≤ wBar`), and penalty weight `A > N * wBar`,
every Ising spin configuration `s : V × Fin N → ℤˣ` that is not a valid one-hot tour
`tourIsingSpins σ'` has strictly greater `isingTSPHamiltonian` energy than *every* valid tour
`tourIsingSpins σ`. -/
theorem isingTSPHamiltonian_gt_tour_of_not_tour [Fintype V] [DecidableEq V] {N : ℕ}
    [NeZero N] (hN : 2 ≤ N) {A wBar : ℝ} {W : V → V → ℝ}
    (hW_nonneg : ∀ u v, u ≠ v → 0 ≤ W u v) (hW_le : ∀ u v, u ≠ v → W u v ≤ wBar)
    (hA : (N : ℝ) * wBar < A) {s : V × Fin N → ℤˣ}
    (hs : ∀ σ' : V ≃ Fin N, s ≠ tourIsingSpins σ') (σ : V ≃ Fin N) :
    isingTSPHamiltonian A W (tourIsingSpins σ) < isingTSPHamiltonian A W s := by
  have htour_eq := isingTSPHamiltonian_tourIsingSpins hN A W σ
  have hwBar_nonneg : 0 ≤ wBar := by
    have hne : σ.symm 0 ≠ σ.symm (cyclicNext 0) :=
      fun h ↦ cyclicNext_ne_self hN 0 (σ.symm.injective h.symm)
    exact (hW_nonneg _ _ hne).trans (hW_le _ _ hne)
  have hA_pos : 0 < A := by
    have hNw : (0 : ℝ) ≤ (N : ℝ) * wBar := mul_nonneg (Nat.cast_nonneg N) hwBar_nonneg
    linarith
  have htour_le : tspTourCost W σ ≤ (N : ℝ) * wBar := by
    unfold tspTourCost
    have hterm (i : Fin N) : W (σ.symm i) (σ.symm (cyclicNext i)) ≤ wBar :=
      hW_le _ _ fun h ↦ cyclicNext_ne_self hN i (σ.symm.injective h.symm)
    calc
      ∑ i : Fin N, W (σ.symm i) (σ.symm (cyclicNext i))
          ≤ ∑ _i : Fin N, wBar := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (N : ℝ) * wBar := by simp
  let x : V → Fin N → ℕ := fun v i ↦ if s (v, i) = 1 then 1 else 0
  have hx_cast (v : V) (i : Fin N) :
      SimpleGraph.spinIndicator (s (v, i)) = ((x v i : ℤ) : ℝ) := by
    rcases Int.units_eq_one_or (s (v, i)) with h | h <;> simp [x, h]
  have hx_le (v : V) (i : Fin N) : x v i ≤ 1 := by
    dsimp [x]; split_ifs <;> omega
  let P : ℤ :=
    (∑ v : V, (1 - ∑ i : Fin N, (x v i : ℤ)) ^ 2) +
      ∑ i : Fin N, (1 - ∑ v : V, (x v i : ℤ)) ^ 2
  have hP_nonneg : 0 ≤ P :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hP_ne_zero : P ≠ 0 := by
    intro hP0
    have hP1 : (∑ v : V, (1 - ∑ i : Fin N, (x v i : ℤ)) ^ 2) = 0 := by
      have h1 : 0 ≤ ∑ v : V, (1 - ∑ i : Fin N, (x v i : ℤ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h2 : 0 ≤ ∑ i : Fin N, (1 - ∑ v : V, (x v i : ℤ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      omega
    have hP2 : (∑ i : Fin N, (1 - ∑ v : V, (x v i : ℤ)) ^ 2) = 0 := by omega
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hP1 hP2
    have hrow (v : V) : ∑ i : Fin N, x v i = 1 := by
      have hv : (1 - ∑ i : Fin N, (x v i : ℤ)) = 0 := sq_eq_zero_iff.mp (hP1 v (Finset.mem_univ v))
      have hv' : ((∑ i : Fin N, x v i : ℕ) : ℤ) = 1 := by
        push_cast
        linarith
      exact_mod_cast hv'
    have hcol (i : Fin N) : ∑ v : V, x v i = 1 := by
      have hi : (1 - ∑ v : V, (x v i : ℤ)) = 0 := sq_eq_zero_iff.mp (hP2 i (Finset.mem_univ i))
      have hi' : ((∑ v : V, x v i : ℕ) : ℤ) = 1 := by
        push_cast
        linarith
      exact_mod_cast hi'
    have hex_row (v : V) : ∃ i : Fin N, x v i = 1 ∧ ∀ j : Fin N, j ≠ i → x v j = 0 := by
      have h1 : ∃ i ∈ (Finset.univ : Finset (Fin N)), x v i ≠ 0 := by
        by_contra hall
        push Not at hall
        have hz : ∑ i : Fin N, x v i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ hall i (Finset.mem_univ i)
        have hrv := hrow v
        omega
      rcases h1 with ⟨i, _, hi0⟩
      have hi1 : x v i = 1 := by have := hx_le v i; omega
      refine ⟨i, hi1, fun j hji ↦ ?_⟩
      have hle : x v i + x v j ≤ ∑ k : Fin N, x v k := by
        have hsub : ({i, j} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := x v) hsub
          (fun _ _ _ ↦ Nat.zero_le _)
        rw [Finset.sum_pair hji.symm] at hsum
        exact hsum
      have hrv := hrow v
      omega
    choose f hf_one hf_zero using hex_row
    have hf_surj : Function.Surjective f := by
      intro i
      have h1 : ∃ v ∈ (Finset.univ : Finset V), x v i ≠ 0 := by
        by_contra hall
        push Not at hall
        have hz : ∑ v : V, x v i = 0 :=
          Finset.sum_eq_zero fun v _ ↦ hall v (Finset.mem_univ v)
        have hci := hcol i
        omega
      rcases h1 with ⟨v, _, hv0⟩
      refine ⟨v, ?_⟩
      by_contra hne
      exact hv0 (hf_zero v i (Ne.symm hne))
    have hcard : Fintype.card V = Fintype.card (Fin N) := Fintype.card_congr σ
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, hcard⟩
    let σ' : V ≃ Fin N := Equiv.ofBijective f hf_bij
    apply hs σ'
    ext ⟨v, i⟩
    by_cases hvi : i = f v
    · subst hvi
      have h1 : x v (f v) = 1 := hf_one v
      have hs1 : s (v, f v) = 1 := by
        dsimp [x] at h1
        split_ifs at h1 with hs_eq
        exact hs_eq
      simp [tourIsingSpins, σ', hs1]
    · have h0 : x v i = 0 := hf_zero v i hvi
      have hs_ne1 : s (v, i) ≠ 1 := by
        dsimp [x] at h0
        intro hs_eq
        simp [hs_eq] at h0
      have hs_m1 : s (v, i) = -1 := by
        rcases Int.units_eq_one_or (s (v, i)) with h | h
        · exact absurd h hs_ne1
        · exact h
      simp [tourIsingSpins, σ', hvi, hs_m1]
  have hP_ge_one : (1 : ℝ) ≤ (P : ℝ) := by
    have : (1 : ℤ) ≤ P := by omega
    exact_mod_cast this
  have hpen_eq :
      (∑ v : V, (1 - ∑ i : Fin N, SimpleGraph.spinIndicator (s (v, i))) ^ 2) +
        ∑ i : Fin N, (1 - ∑ v : V, SimpleGraph.spinIndicator (s (v, i))) ^ 2 = (P : ℝ) := by
    simp only [hx_cast, P]
    push_cast
    rfl
  have hw_nonneg :
      0 ≤ ∑ u : V, ∑ v ∈ Finset.univ.erase u, W u v * ∑ i : Fin N,
        SimpleGraph.spinIndicator (s (u, i)) * SimpleGraph.spinIndicator (s (v, cyclicNext i)) := by
    refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v hv ↦ ?_
    have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    refine mul_nonneg (hW_nonneg u v huv) (Finset.sum_nonneg fun i _ ↦ ?_)
    exact mul_nonneg (SimpleGraph.spinIndicator_nonneg _) (SimpleGraph.spinIndicator_nonneg _)
  have hs_ge_A : A ≤ isingTSPHamiltonian A W s := by
    unfold isingTSPHamiltonian
    have hsplit :
        A * (∑ v : V, (1 - ∑ i : Fin N, SimpleGraph.spinIndicator (s (v, i))) ^ 2) +
          A * (∑ i : Fin N, (1 - ∑ v : V, SimpleGraph.spinIndicator (s (v, i))) ^ 2) =
          A * (P : ℝ) := by
      rw [← mul_add, hpen_eq]
    nlinarith
  linarith

/-! ### 3. CFH TSP Hamiltonian (`Eq. (7)`, , `main.tex:127`) & Sharp Repair -/

/-- Literal Complex Field Hamiltonian
`\widetilde{H_{TS}} = ∑_{u, v ≠ u} W_{uv} Φ_N(ψ_u, ψ_v e^{2π i / N})` (`Eq. (7)`, ,
`main.tex:127`). -/
noncomputable def cfhTSPHamiltonian [Fintype V] [DecidableEq V] (N : ℕ) (W : V → V → ℝ)
    (ψ : V → ℂ) : ℝ :=
  ∑ u : V, ∑ v ∈ Finset.univ.erase u,
    W u v * cfhPairKernel N (ψ u) (ψ v * Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)))

private lemma discretePhase_mul_step {N : ℕ} [NeZero N] (i : Fin N) :
    SimpleGraph.discretePhase i * Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) =
      SimpleGraph.discretePhase (cyclicNext i) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [SimpleGraph.discretePhase_eq_exp, cyclicNext]
  rw [← Complex.exp_add]
  by_cases hlast : i.val + 1 = N
  · simp only [hlast, Nat.mod_self, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero]
    have harg :
        2 * Real.pi * Complex.I * (i.val : ℂ) / (N : ℂ) +
            2 * Real.pi * Complex.I / (N : ℂ) =
          (1 : ℤ) * (2 * Real.pi * Complex.I) := by
      have hiN : (i.val : ℂ) + 1 = (N : ℂ) := by exact_mod_cast hlast
      calc
        2 * Real.pi * Complex.I * (i.val : ℂ) / (N : ℂ) +
            2 * Real.pi * Complex.I / (N : ℂ) =
          2 * Real.pi * Complex.I * (((i.val : ℂ) + 1) / (N : ℂ)) := by ring
        _ = 2 * Real.pi * Complex.I * ((N : ℂ) / (N : ℂ)) := by rw [hiN]
        _ = (1 : ℤ) * (2 * Real.pi * Complex.I) := by
          push_cast
          field_simp [hN0]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  · have hlt : i.val + 1 < N := by
      have hi := i.isLt
      omega
    simp only [Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one]
    congr 1
    ring

private lemma cfhPairKernel_discretePhase_step {N : ℕ} [NeZero N] (a b : Fin N) :
    cfhPairKernel N (SimpleGraph.discretePhase a)
        (SimpleGraph.discretePhase b * Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))) =
      if a = cyclicNext b then (N : ℝ) ^ 2 else 0 := by
  have hN1 : 1 ≤ N := NeZero.pos N
  rw [discretePhase_mul_step]
  by_cases hab : a = cyclicNext b
  · subst hab
    simp only [ite_true]
    exact SimpleGraph.complexFejerKernel_self_of_norm_eq_one N
      (SimpleGraph.norm_discretePhase _)
  · simp only [hab, ite_false]
    rw [cfhPairKernel_eq_zero_iff_of_norm_eq_one hN1
      (SimpleGraph.norm_discretePhase (cyclicNext b))]
    refine ⟨?_, fun h ↦ hab (SimpleGraph.discretePhase_injective h)⟩
    rw [SimpleGraph.discretePhase_pow hN1, SimpleGraph.discretePhase_pow hN1]

/-- **CFH TSP Evaluation on Bijective Discrete-Phase Tours (`Eq. (7)`, `main.tex:127`)**:
for `N ≥ 2` and any bijective tour assignment `σ : V ≃ Fin N` (`ψ_v = discretePhase (σ v)`),
`\widetilde{H_{TS}}(ψ_σ) = N² ∑_{i : Fin N} W(σ⁻¹(i+1), σ⁻¹(i))`, which for symmetric `W` equals
`N² * tspTourCost W σ`. -/
theorem cfhTSPHamiltonian_bijective_tour_eq [Fintype V] [DecidableEq V] {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) (W : V → V → ℝ) (σ : V ≃ Fin N) :
    cfhTSPHamiltonian N W (fun v ↦ SimpleGraph.discretePhase (σ v)) =
      (N : ℝ) ^ 2 * ∑ i : Fin N, W (σ.symm (cyclicNext i)) (σ.symm i) := by
  unfold cfhTSPHamiltonian
  simp_rw [cfhPairKernel_discretePhase_step]
  have herase (u : V) :
      (∑ v ∈ Finset.univ.erase u, W u v * if σ u = cyclicNext (σ v) then (N : ℝ) ^ 2 else 0) =
        ∑ v : V, W u v * if σ u = cyclicNext (σ v) then (N : ℝ) ^ 2 else 0 := by
    rw [← Finset.sum_erase_add Finset.univ
      (fun v ↦ W u v * if σ u = cyclicNext (σ v) then (N : ℝ) ^ 2 else 0)
      (Finset.mem_univ u)]
    have hne : σ u ≠ cyclicNext (σ u) := (cyclicNext_ne_self hN (σ u)).symm
    simp [hne]
  simp_rw [herase]
  rw [Finset.sum_comm, Finset.mul_sum]
  -- Reindex outer `v : V` along `σ.symm : Fin N ≃ V`.
  rw [← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (σ.symm (cyclicNext i))]
  · simp [mul_comm]
  · intro u _ hu
    have hne : σ u ≠ cyclicNext i := fun h ↦ hu (by simpa using congrArg σ.symm h)
    simp only [σ.apply_symm_apply, hne, ite_false, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Unconstrained Constant-Phase Counterexample (`main.tex:127`)**: for `N ≥ 2`, the unconstrained
constant discrete-phase state `ψ ≡ 1` (`= discretePhase 0`) gives
`cfhTSPHamiltonian N W (fun _ ↦ 1) = 0`, strictly below
`cfhTSPHamiltonian N W (fun v ↦ discretePhase (σ v))` for every bijective tour `σ` whenever
off-diagonal weights are positive. -/
theorem cfhTSPHamiltonian_const_one_lt_tour [Fintype V] [DecidableEq V] {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) {W : V → V → ℝ} (hWpos : ∀ u v, u ≠ v → 0 < W u v) (σ : V ≃ Fin N) :
    cfhTSPHamiltonian N W (fun _ ↦ 1) = 0 ∧
      cfhTSPHamiltonian N W (fun _ ↦ 1) <
        cfhTSPHamiltonian N W (fun v ↦ SimpleGraph.discretePhase (σ v)) := by
  have h1_eq : (1 : ℂ) = SimpleGraph.discretePhase (0 : Fin N) :=
    SimpleGraph.discretePhase_zero.symm
  have hconst : cfhTSPHamiltonian N W (fun _ ↦ 1) = 0 := by
    unfold cfhTSPHamiltonian
    simp_rw [h1_eq, cfhPairKernel_discretePhase_step]
    have hne : (0 : Fin N) ≠ cyclicNext (0 : Fin N) := (cyclicNext_ne_self hN 0).symm
    simp [hne]
  refine ⟨hconst, ?_⟩
  rw [hconst, cfhTSPHamiltonian_bijective_tour_eq hN W σ]
  have hsum_pos : 0 < ∑ i : Fin N, W (σ.symm (cyclicNext i)) (σ.symm i) := by
    refine Finset.sum_pos (fun i _ ↦ hWpos _ _ ?_) ⟨0, Finset.mem_univ 0⟩
    exact fun h ↦ cyclicNext_ne_self hN i (σ.symm.injective h)
  have hNsq : 0 < (N : ℝ) ^ 2 := by positivity
  exact mul_pos hNsq hsum_pos

/-- Concrete non-vacuity witness on the `3`-city triangle `V = Fin 3` with unit edge weights:
every discrete-phase state `ψ ≡ 1` lies in the discrete phase space and gives literal Eq. (7)
energy `0 < 27`, whereas every valid `3`-city tour has literal Eq. (7) energy `27`. -/
theorem cfhTSP_triangle_counterexample_witness :
    let W : Fin 3 → Fin 3 → ℝ := fun u v ↦ if u = v then 0 else 1
    let ψ₁ : Fin 3 → ℂ := fun _ ↦ 1
    (∀ v : Fin 3, ‖ψ₁ v‖ = 1 ∧ (ψ₁ v) ^ 3 = 1) ∧
      cfhTSPHamiltonian 3 W ψ₁ = 0 ∧
      ∀ σ : Fin 3 ≃ Fin 3,
        cfhTSPHamiltonian 3 W (fun v ↦ SimpleGraph.discretePhase (σ v)) = 27 := by
  intro W ψ₁
  refine ⟨fun v ↦ by simp [ψ₁], ?_, fun σ ↦ ?_⟩
  · exact (cfhTSPHamiltonian_const_one_lt_tour (N := 3) (by decide)
      (fun u v huv ↦ by simp [W, huv]) (Equiv.refl (Fin 3))).1
  · rw [cfhTSPHamiltonian_bijective_tour_eq (N := 3) (by decide) W σ]
    have hterm (i : Fin 3) : W (σ.symm (cyclicNext i)) (σ.symm i) = 1 := by
      have hne : σ.symm (cyclicNext i) ≠ σ.symm i := fun h ↦
        cyclicNext_ne_self (N := 3) (by decide) i (σ.symm.injective h)
      simp [W, hne]
    simp_rw [hterm]
    norm_num

/-- **Repaired CFH TSP Hamiltonian (`repairedCfhTSPHamiltonian`)**: adds the pairwise
phase-distinctness penalty `A ∑_{u, v ≠ u} Φ_N(ψ_u, ψ_v)` (analogous to the first sum in Eq. (9)
for modular `N`-queens) so that distinct vertices cannot collapse onto the same tour step. -/
noncomputable def repairedCfhTSPHamiltonian [Fintype V] [DecidableEq V] (N : ℕ) (A : ℝ)
    (W : V → V → ℝ) (ψ : V → ℂ) : ℝ :=
  A * (∑ u : V, ∑ v ∈ Finset.univ.erase u, cfhPairKernel N (ψ u) (ψ v)) +
    cfhTSPHamiltonian N W ψ

/-- On every bijective discrete-phase tour `σ : V ≃ Fin N`, the pairwise distinctness penalty in
`repairedCfhTSPHamiltonian` vanishes identically, leaving Eq. (7) unchanged on tours. -/
theorem repairedCfhTSPHamiltonian_bijective_tour_eq [Fintype V] [DecidableEq V] {N : ℕ}
    [NeZero N] (hN : 2 ≤ N) (A : ℝ) (W : V → V → ℝ) (σ : V ≃ Fin N) :
    repairedCfhTSPHamiltonian N A W (fun v ↦ SimpleGraph.discretePhase (σ v)) =
      (N : ℝ) ^ 2 * ∑ i : Fin N, W (σ.symm (cyclicNext i)) (σ.symm i) := by
  have hN1 : 1 ≤ N := by omega
  unfold repairedCfhTSPHamiltonian
  have hpen :
      (∑ u : V, ∑ v ∈ Finset.univ.erase u,
        cfhPairKernel N (SimpleGraph.discretePhase (σ u))
          (SimpleGraph.discretePhase (σ v))) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v hv ↦ ?_
    have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    rw [cfhPairKernel_eq_zero_iff_of_norm_eq_one hN1
      (SimpleGraph.norm_discretePhase (σ v))]
    refine ⟨?_, fun h ↦ huv (σ.injective (SimpleGraph.discretePhase_injective h))⟩
    rw [SimpleGraph.discretePhase_pow hN1, SimpleGraph.discretePhase_pow hN1]
  rw [hpen, mul_zero, zero_add, cfhTSPHamiltonian_bijective_tour_eq hN W σ]

/-- **Sharp Repair Guarantee (`repairedCfhTSPHamiltonian_gt_tour_of_not_injective`)**: for `N ≥ 2`,
nonnegative off-diagonal weights bounded by `wBar` (`0 ≤ W u v ≤ wBar`), and `N * wBar < 2 * A`,
every non-bijective discrete-phase assignment `c : V → Fin N` (`¬ Function.Injective c`) incurs
strictly higher energy under `repairedCfhTSPHamiltonian` than *every* bijective tour
`σ : V ≃ Fin N`. Hence global minimizers of `repairedCfhTSPHamiltonian` over `V → Fin N` are exact
TSP optimal tours. -/
theorem repairedCfhTSPHamiltonian_gt_tour_of_not_injective [Fintype V] [DecidableEq V] {N : ℕ}
    [NeZero N] (hN : 2 ≤ N) {A wBar : ℝ} {W : V → V → ℝ}
    (hW_nonneg : ∀ u v, u ≠ v → 0 ≤ W u v) (hW_le : ∀ u v, u ≠ v → W u v ≤ wBar)
    (hA : (N : ℝ) * wBar < 2 * A) {c : V → Fin N} (hc : ¬ Function.Injective c)
    (σ : V ≃ Fin N) :
    repairedCfhTSPHamiltonian N A W (fun v ↦ SimpleGraph.discretePhase (σ v)) <
      repairedCfhTSPHamiltonian N A W (fun v ↦ SimpleGraph.discretePhase (c v)) := by
  have hwBar_nonneg : 0 ≤ wBar := by
    have h01 : (0 : Fin N) ≠ ⟨1, by omega⟩ := by
      intro h
      have hval := congrArg Fin.val h
      simp at hval
    have huv : σ.symm 0 ≠ σ.symm ⟨1, by omega⟩ := fun h ↦ h01 (σ.symm.injective h)
    exact (hW_nonneg _ _ huv).trans (hW_le _ _ huv)
  have hA_pos : 0 < A := by
    have hNw : 0 ≤ (N : ℝ) * wBar := mul_nonneg (Nat.cast_nonneg N) hwBar_nonneg
    linarith
  -- Upper bound on any valid tour energy: `≤ N³ * wBar`.
  have htour_le :
      repairedCfhTSPHamiltonian N A W (fun v ↦ SimpleGraph.discretePhase (σ v)) ≤
        (N : ℝ) ^ 2 * ((N : ℝ) * wBar) := by
    rw [repairedCfhTSPHamiltonian_bijective_tour_eq hN A W σ]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    calc
      (∑ i : Fin N, W (σ.symm (cyclicNext i)) (σ.symm i)) ≤ ∑ _i : Fin N, wBar := by
        refine Finset.sum_le_sum fun i _ ↦ hW_le _ _ fun h ↦ ?_
        exact cyclicNext_ne_self hN i (σ.symm.injective h)
      _ = (N : ℝ) * wBar := by simp
  -- Lower bound on non-injective `c`: at least one colliding pair `(u₀, v₀)` contributes `2 A N²`.
  unfold Function.Injective at hc
  push Not at hc
  obtain ⟨u₀, v₀, hc_eq, huv₀⟩ := hc
  have hpen_ge :
      2 * (N : ℝ) ^ 2 ≤
        ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          cfhPairKernel N (SimpleGraph.discretePhase (c u))
            (SimpleGraph.discretePhase (c v)) := by
    have hpair_sub : ({u₀, v₀} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have hrow_u₀ :
        (N : ℝ) ^ 2 ≤
          ∑ v ∈ Finset.univ.erase u₀,
            cfhPairKernel N (SimpleGraph.discretePhase (c u₀))
              (SimpleGraph.discretePhase (c v)) := by
      have hv₀_mem : v₀ ∈ Finset.univ.erase u₀ :=
        Finset.mem_erase.mpr ⟨huv₀.symm, Finset.mem_univ v₀⟩
      calc
        (N : ℝ) ^ 2 =
            cfhPairKernel N (SimpleGraph.discretePhase (c u₀))
              (SimpleGraph.discretePhase (c v₀)) := by
          rw [hc_eq]
          exact (SimpleGraph.complexFejerKernel_self_of_norm_eq_one N
            (SimpleGraph.norm_discretePhase _)).symm
        _ ≤ ∑ v ∈ Finset.univ.erase u₀,
              cfhPairKernel N (SimpleGraph.discretePhase (c u₀))
                (SimpleGraph.discretePhase (c v)) :=
          Finset.single_le_sum
            (f := fun v ↦ cfhPairKernel N (SimpleGraph.discretePhase (c u₀))
              (SimpleGraph.discretePhase (c v)))
            (fun v _ ↦ cfhPairKernel_nonneg N _ _) hv₀_mem
    have hrow_v₀ :
        (N : ℝ) ^ 2 ≤
          ∑ v ∈ Finset.univ.erase v₀,
            cfhPairKernel N (SimpleGraph.discretePhase (c v₀))
              (SimpleGraph.discretePhase (c v)) := by
      have hu₀_mem : u₀ ∈ Finset.univ.erase v₀ :=
        Finset.mem_erase.mpr ⟨huv₀, Finset.mem_univ u₀⟩
      calc
        (N : ℝ) ^ 2 =
            cfhPairKernel N (SimpleGraph.discretePhase (c v₀))
              (SimpleGraph.discretePhase (c u₀)) := by
          rw [hc_eq]
          exact (SimpleGraph.complexFejerKernel_self_of_norm_eq_one N
            (SimpleGraph.norm_discretePhase _)).symm
        _ ≤ ∑ v ∈ Finset.univ.erase v₀,
              cfhPairKernel N (SimpleGraph.discretePhase (c v₀))
                (SimpleGraph.discretePhase (c v)) :=
          Finset.single_le_sum
            (f := fun v ↦ cfhPairKernel N (SimpleGraph.discretePhase (c v₀))
              (SimpleGraph.discretePhase (c v)))
            (fun v _ ↦ cfhPairKernel_nonneg N _ _) hu₀_mem
    calc
      2 * (N : ℝ) ^ 2 ≤
          (∑ v ∈ Finset.univ.erase u₀,
            cfhPairKernel N (SimpleGraph.discretePhase (c u₀))
              (SimpleGraph.discretePhase (c v))) +
          (∑ v ∈ Finset.univ.erase v₀,
            cfhPairKernel N (SimpleGraph.discretePhase (c v₀))
              (SimpleGraph.discretePhase (c v))) := by linarith
      _ = ∑ u ∈ ({u₀, v₀} : Finset V), ∑ v ∈ Finset.univ.erase u,
            cfhPairKernel N (SimpleGraph.discretePhase (c u))
              (SimpleGraph.discretePhase (c v)) := by
          rw [Finset.sum_pair huv₀]
      _ ≤ ∑ u : V, ∑ v ∈ Finset.univ.erase u,
            cfhPairKernel N (SimpleGraph.discretePhase (c u))
              (SimpleGraph.discretePhase (c v)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun u _ _ ↦
            Finset.sum_nonneg fun v _ ↦ cfhPairKernel_nonneg N _ _
  have hcfh_nonneg : 0 ≤ cfhTSPHamiltonian N W (fun v ↦ SimpleGraph.discretePhase (c v)) := by
    refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v hv ↦ ?_
    have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    exact mul_nonneg (hW_nonneg u v huv) (cfhPairKernel_nonneg N _ _)
  have hNsq_pos : 0 < (N : ℝ) ^ 2 := by positivity
  have hrhs :
      (N : ℝ) ^ 2 * (2 * A) ≤
        repairedCfhTSPHamiltonian N A W (fun v ↦ SimpleGraph.discretePhase (c v)) := by
    unfold repairedCfhTSPHamiltonian
    nlinarith
  have hstrict : (N : ℝ) ^ 2 * ((N : ℝ) * wBar) < (N : ℝ) ^ 2 * (2 * A) :=
    mul_lt_mul_of_pos_left hA hNsq_pos
  linarith

end Papers.arxiv_2201_10595
