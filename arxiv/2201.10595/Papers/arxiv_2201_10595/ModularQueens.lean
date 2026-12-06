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

public import PaperLib.Combinatorics.Grid.ModularQueens
public import Papers.arxiv_2201_10595.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Log
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2201_10595.ModularQueensKernels

/-!
# Modular $N$-Queens, Amplitude Local-Minimum Escape & Multi-Oscillator Base-$p$ Scaling

This module formalizes the modular (doubly periodic) `N`-queens formulations, the Figure 3
amplitude-annealing escape from local minima, and the multi-oscillator base-`p` scaling law from
`arXiv:2201.10595` (`main.tex` lines 131–163, `Eq. (8)`, `Eq. (9)`, Figure 1, and Figure 3), under
standard Lean axioms:

- **Ising Modular `N`-Queens (`H_Q`, `Eq. (8)`, `main.tex:134`)**: defined on `N²` binary spins
  `Fin N × Fin N → ℤˣ`, proving nonnegativity and exact zero-energy equivalence (for any `B > 0`)
  with valid toroidal `N`-queens placements (and hence with `Nat.Coprime N 6` via Pólya's theorem).
- **CFH Modular `N`-Queens (`\widetilde{H_Q}`, `Eq. (9)`, `main.tex:141–142`)**: defined on `N`
  complex oscillators `Fin N → ℂ`, proving exact zero-energy equivalence both on discrete `N`-th
  root phases and on the full continuous unit torus `{ψ : Fin N → ℂ | ∀ k, ‖ψ k‖ = 1}`
  (`cfhModularQueens_unit_zero_iff`), plus the explicit Figure 1(a,c) `N = 5` solution
  `(0, 6π/5, 2π/5, 8π/5, 4π/5)`.
- **Amplitude Escape from Spurious Local Minima (Abstract & Figure 3,
  `main.tex:33, 148–155, 164`)**: on the exact Figure 3 slice `θ₁ = 0, θ₂ = 6π/5, θ₃ = 2π/5,
  θ₄ = 8π/5` for `N = 5`, we formalize both the unit-row specialization `fig3QueensSlice` and the
  full simultaneous five-amplitude slice `fig3QueensSliceFull`. We prove the closed-form identity
  `fig3QueensSlice a₅ θ₅ = 25 ∑_{m < 5} a₅^{2m} - 5 Φ_5(a₅ e^{i θ₅}, e^{i 4π/5})`, prove that unit
  amplitude `a₅ = 1` creates a strict non-global local minimum `IsLocalMin` at `θ₅ = 9π/5` of
  positive energy `120 > 0` (`fig3QueensSlice_unit_spurious_localMin`), prove strictly positive
  phase derivative across `(4π/5, 9π/5)` for `fig3QueensSlice` (`a₅ ∈ (0, 1/10]`) and uniform-row
  five-amplitude schedules `fig3QueensSliceFull_uniform_annealed_deriv_pos`, and prove strictly
  positive phase derivative across `[6π/5, 3π/2]` for all three Figure 3 five-amplitude schedules
  `fig3BlueAmps`, `fig3OrangeAmps`, `fig3GreenAmps` (`fig3QueensSliceFull_fig3_annealed_deriv_pos`).
- **Base-`p` Multi-Oscillator Phase Scaling (`main.tex:160`)**: proves the non-power counterexample
  to literal floor `⌊log_p N⌋` (`Nat.log p N`, e.g. `p = 2, N = 3` and `p = 3, N = 5`) and proves
  the sharp ceiling characterization `Nat.clog p N ≤ k ↔ ∃ f : Fin N → (Fin k → Fin p),
  Function.Injective f`, giving `N ⌈log_p N⌉ < N²` oscillators for all `p ≥ 2` and `N ≥ 3`.
-/

public section

open scoped BigOperators ComplexConjugate Topology

namespace Papers.arxiv_2201_10595

open PaperLib

/-! ### 1. Ising Modular `N`-Queens Hamiltonian (`Eq. (8)`, `main.tex:134`) -/

/-- Pairwise modular queen-attack indicator `W_{ijkl}` on `Fin N × Fin N`: two distinct squares
attack each other iff they share a row, column, modular anti-diagonal, or modular main diagonal
(`main.tex:137`). -/
@[expose]
def modularQueensAttack {N : ℕ} (p q : Fin N × Fin N) : Prop :=
  p ≠ q ∧
    (p.1 = q.1 ∨
      p.2 = q.2 ∨
      ((p.2 : ℕ) + (p.1 : ℕ) : ZMod N) = ((q.2 : ℕ) + (q.1 : ℕ) : ZMod N) ∨
      ((p.2 : ℕ) - (p.1 : ℕ) : ZMod N) = ((q.2 : ℕ) - (q.1 : ℕ) : ZMod N))

instance instDecidableModularQueensAttack {N : ℕ} (p q : Fin N × Fin N) :
    Decidable (modularQueensAttack p q) :=
  inferInstanceAs
    (Decidable
      (p ≠ q ∧
        (p.1 = q.1 ∨
          p.2 = q.2 ∨
          ((p.2 : ℕ) + (p.1 : ℕ) : ZMod N) = ((q.2 : ℕ) + (q.1 : ℕ) : ZMod N) ∨
          ((p.2 : ℕ) - (p.1 : ℕ) : ZMod N) = ((q.2 : ℕ) - (q.1 : ℕ) : ZMod N))))

/-- Ising Modular `N`-Queens Hamiltonian
`H_Q(s) = B (N - ∑_{i,j} x_{ij})² + ∑_{i,j,k,l} W_{ijkl} x_{ij} x_{kl}`
(`Eq. (8)`, `main.tex:134`). -/
noncomputable def isingModularQueensHamiltonian (N : ℕ) (B : ℝ)
    (s : Fin N × Fin N → ℤˣ) : ℝ :=
  B * ((N : ℝ) - ∑ p : Fin N × Fin N, SimpleGraph.spinIndicator (s p)) ^ 2 +
    ∑ p : Fin N × Fin N, ∑ q : Fin N × Fin N,
      (if modularQueensAttack p q then (1 : ℝ) else 0) *
        SimpleGraph.spinIndicator (s p) * SimpleGraph.spinIndicator (s q)

/-- Nonnegativity of `isingModularQueensHamiltonian` for `B ≥ 0`. -/
theorem isingModularQueensHamiltonian_nonneg (N : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (s : Fin N × Fin N → ℤˣ) : 0 ≤ isingModularQueensHamiltonian N B s := by
  refine add_nonneg (mul_nonneg hB (sq_nonneg _))
    (Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ ?_)
  have hw : 0 ≤ (if modularQueensAttack p q then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  exact mul_nonneg (mul_nonneg hw (SimpleGraph.spinIndicator_nonneg _))
    (SimpleGraph.spinIndicator_nonneg _)

/-- **Ising Modular `N`-Queens Exactness (`Eq. (8)`, `main.tex:134`)**: for any `N : ℕ` and `B > 0`,
`isingModularQueensHamiltonian N B` attains zero energy on `Fin N × Fin N → ℤˣ` if and only if a
modular `N`-queens placement exists. -/
theorem exists_isingModularQueensHamiltonian_eq_zero_iff (N : ℕ) {B : ℝ}
    (hB : 0 < B) :
    (∃ s : Fin N × Fin N → ℤˣ, isingModularQueensHamiltonian N B s = 0) ↔
      ∃ c : Fin N → Fin N, Combinatorics.IsFinModularQueensPlacement c := by
  classical
  refine ⟨fun ⟨s, hzero⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · unfold isingModularQueensHamiltonian at hzero
    have hterm2_nonneg :
        0 ≤ ∑ p : Fin N × Fin N, ∑ q : Fin N × Fin N,
          (if modularQueensAttack p q then (1 : ℝ) else 0) *
            SimpleGraph.spinIndicator (s p) * SimpleGraph.spinIndicator (s q) :=
      Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
        mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) (SimpleGraph.spinIndicator_nonneg _))
          (SimpleGraph.spinIndicator_nonneg _)
    have hsq_nonneg : 0 ≤ B * ((N : ℝ) - ∑ p : Fin N × Fin N,
        SimpleGraph.spinIndicator (s p)) ^ 2 := mul_nonneg hB.le (sq_nonneg _)
    have h1 : B * ((N : ℝ) - ∑ p : Fin N × Fin N, SimpleGraph.spinIndicator (s p)) ^ 2 = 0 := by
      linarith
    have h2 :
        (∑ p : Fin N × Fin N, ∑ q : Fin N × Fin N,
          (if modularQueensAttack p q then (1 : ℝ) else 0) *
            SimpleGraph.spinIndicator (s p) * SimpleGraph.spinIndicator (s q)) = 0 := by
      linarith
    have hsumN : (∑ p : Fin N × Fin N, SimpleGraph.spinIndicator (s p)) = (N : ℝ) := by
      have hsq0 : ((N : ℝ) - ∑ p : Fin N × Fin N, SimpleGraph.spinIndicator (s p)) ^ 2 = 0 :=
        (mul_eq_zero.mp h1).resolve_left hB.ne'
      linarith [sq_eq_zero_iff.mp hsq0]
    -- Active queen set `Q` has cardinality `N` and at most `1` queen per row, hence `1` per row.
    let Q : Finset (Fin N × Fin N) :=
      Finset.univ.filter fun p ↦ SimpleGraph.spinIndicator (s p) = 1
    have hind_Q (p : Fin N × Fin N) :
        SimpleGraph.spinIndicator (s p) = if p ∈ Q then 1 else 0 := by
      rcases SimpleGraph.spinIndicator_eq_zero_or_one (s p) with h0 | h1'
      · have hnot : p ∉ Q := by simp [Q, h0]
        simp [h0, hnot]
      · have hmem : p ∈ Q := by simp [Q, h1']
        simp [h1', hmem]
    have hcard_Q : Q.card = N := by
      have hsumQ : (∑ p : Fin N × Fin N, SimpleGraph.spinIndicator (s p)) = (Q.card : ℝ) := by
        simp_rw [hind_Q]
        simp [Q]
      rw [hsumQ] at hsumN
      exact_mod_cast hsumN
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ Finset.sum_nonneg fun q _ ↦
      mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) (SimpleGraph.spinIndicator_nonneg _))
        (SimpleGraph.spinIndicator_nonneg _))] at h2
    have hno_attack {p q : Fin N × Fin N} (hp : p ∈ Q) (hq : q ∈ Q) :
        ¬ modularQueensAttack p q := by
      intro hatt
      have hp0 := h2 p (Finset.mem_univ p)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun q' _ ↦
        mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) (SimpleGraph.spinIndicator_nonneg _))
          (SimpleGraph.spinIndicator_nonneg _))] at hp0
      have hq0 := hp0 q (Finset.mem_univ q)
      have hsp : SimpleGraph.spinIndicator (s p) = 1 := (Finset.mem_filter.mp hp).2
      have hsq : SimpleGraph.spinIndicator (s q) = 1 := (Finset.mem_filter.mp hq).2
      simp [hatt, hsp, hsq] at hq0
    -- Projection `Prod.fst : Q → Fin N` is injective (no two queens in the same row), hence
    -- surjective because `Q.card = N = Fintype.card (Fin N)`.
    have hinj_row : Set.InjOn Prod.fst (Q : Set (Fin N × Fin N)) := by
      intro p hp q hq hrow
      by_contra hpq
      exact hno_attack hp hq ⟨hpq, Or.inl hrow⟩
    have himg_card : (Q.image Prod.fst).card = N := by
      rw [Finset.card_image_of_injOn hinj_row, hcard_Q]
    have himg_univ : Q.image Prod.fst = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using himg_card)
    have hex_col (k : Fin N) : ∃ j : Fin N, (k, j) ∈ Q := by
      have hk : k ∈ Q.image Prod.fst := by rw [himg_univ]; exact Finset.mem_univ k
      obtain ⟨⟨k', j⟩, hmem, rfl⟩ := Finset.mem_image.mp hk
      exact ⟨j, hmem⟩
    let c : Fin N → Fin N := fun k ↦ (hex_col k).choose
    have hcQ (k : Fin N) : (k, c k) ∈ Q := (hex_col k).choose_spec
    refine ⟨c, Combinatorics.isFinModularQueensPlacement_iff.mpr fun k j hkj ↦ ?_⟩
    have hpq : ((k, c k) : Fin N × Fin N) ≠ (j, c j) := fun h ↦ hkj (congrArg Prod.fst h)
    have hna := hno_attack (hcQ k) (hcQ j)
    refine ⟨fun hcol ↦ hna ⟨hpq, Or.inr (Or.inl hcol)⟩,
      fun hadd ↦ hna ⟨hpq, Or.inr (Or.inr (Or.inl hadd))⟩,
      fun hsub ↦ hna ⟨hpq, Or.inr (Or.inr (Or.inr hsub))⟩⟩
  · refine ⟨fun p ↦ if p.2 = c p.1 then 1 else -1, ?_⟩
    unfold isingModularQueensHamiltonian
    have hspin (p : Fin N × Fin N) :
        SimpleGraph.spinIndicator (if p.2 = c p.1 then (1 : ℤˣ) else -1) =
          if p.2 = c p.1 then 1 else 0 := by
      by_cases h : p.2 = c p.1 <;> simp [h]
    have hsumN :
        (∑ p : Fin N × Fin N,
          SimpleGraph.spinIndicator (if p.2 = c p.1 then (1 : ℤˣ) else -1)) = (N : ℝ) := by
      simp_rw [hspin]
      rw [Fintype.sum_prod_type]
      simp
    rw [hsumN, sub_self, zero_pow two_ne_zero, mul_zero, zero_add]
    refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    rw [hspin, hspin]
    by_cases hp : p.2 = c p.1 <;> by_cases hq : q.2 = c q.1
    · by_cases hrow : p.1 = q.1
      · have hpq : p = q := Prod.ext hrow (by rw [hp, hq, hrow])
        subst hpq
        simp [modularQueensAttack]
      · obtain ⟨hcol, hadd, hsub⟩ :=
          Combinatorics.isFinModularQueensPlacement_iff.mp hc p.1 q.1 hrow
        have hna : ¬ modularQueensAttack p q := by
          rintro ⟨_, hr | hcl | had | hsb⟩
          · exact hrow hr
          · exact hcol (by rw [← hp, ← hq, hcl])
          · exact hadd (by simpa only [← hp, ← hq] using had)
          · exact hsub (by simpa only [← hp, ← hq] using hsb)
        simp [hp, hq, hna]
    · simp [hp, hq]
    · simp [hp, hq]
    · simp [hp, hq]

/-! ### 2. CFH Modular `N`-Queens Hamiltonian (`Eq. (9)`, `main.tex:141–142`) -/

/-- Phase-shift factor `exp(2π i (k - j) / N)` used in diagonal terms of Eq. (9)
(`main.tex:141–142`). -/
noncomputable def queensDiagShift (N : ℕ) (k j : Fin N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) / (N : ℂ))

@[simp]
theorem norm_queensDiagShift (N : ℕ) (k j : Fin N) : ‖queensDiagShift N k j‖ = 1 := by
  unfold queensDiagShift
  have harg :
      2 * Real.pi * Complex.I * (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) / (N : ℂ) =
        ((2 * Real.pi * ((k.val : ℝ) - (j.val : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

theorem queensDiagShift_pow {N : ℕ} (hN : 1 ≤ N) (k j : Fin N) :
    (queensDiagShift N k j) ^ N = 1 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold queensDiagShift
  rw [← Complex.exp_nat_mul]
  have harg :
      (N : ℂ) *
          (2 * Real.pi * Complex.I * (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
        (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hN0]
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

/-- Complex Field Hamiltonian `\widetilde{H_Q}(ψ)` for the modular `N`-queens problem on `N`
oscillators (`Eq. (9)`, `main.tex:141–142`). -/
noncomputable def cfhModularQueensHamiltonian (N : ℕ) (ψ : Fin N → ℂ) : ℝ :=
  (∑ j : Fin N, ∑ k : Fin N with j < k, cfhPairKernel N (ψ k) (ψ j)) +
    ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
      (cfhPairKernel N (ψ k * queensDiagShift N k j) (ψ j) +
        cfhPairKernel N (ψ k) (ψ j * queensDiagShift N k j))

/-- Nonnegativity of `cfhModularQueensHamiltonian` for all `ψ : Fin N → ℂ`. -/
theorem cfhModularQueensHamiltonian_nonneg (N : ℕ) (ψ : Fin N → ℂ) :
    0 ≤ cfhModularQueensHamiltonian N ψ :=
  add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      SimpleGraph.complexFejerKernel_nonneg N _ _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      add_nonneg (SimpleGraph.complexFejerKernel_nonneg N _ _)
        (SimpleGraph.complexFejerKernel_nonneg N _ _))

private lemma exp_zmod_eq_iff {N : ℕ} [NeZero N] (a b : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (N : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / (N : ℂ)) ↔
      (a : ZMod N) = (b : ZMod N) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [Complex.exp_eq_exp_iff_exists_int, ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨-m, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨-m, ?_⟩⟩
  · have h1 :
        (2 * Real.pi * Complex.I) * (((a : ℂ) - (b : ℂ)) / (N : ℂ)) =
          (2 * Real.pi * Complex.I) * (m : ℂ) := by
      linear_combination hm
    have h2 := mul_left_cancel₀ hpi h1
    rw [div_eq_iff hN0] at h2
    have hrel : ((b - a : ℤ) : ℂ) = ((N : ℤ) * (-m) : ℤ) := by
      push_cast
      linear_combination -h2
    exact_mod_cast hrel
  · have hba : (a : ℂ) - (b : ℂ) = -((N : ℂ) * (m : ℂ)) := by
      have hcast : ((b - a : ℤ) : ℂ) = (((N : ℤ) * m : ℤ) : ℂ) := by exact_mod_cast hm
      push_cast at hcast
      linear_combination -hcast
    calc
      2 * Real.pi * Complex.I * (a : ℂ) / (N : ℂ) =
          2 * Real.pi * Complex.I * (b : ℂ) / (N : ℂ) +
            2 * Real.pi * Complex.I * (((a : ℂ) - (b : ℂ)) / (N : ℂ)) := by ring
      _ = 2 * Real.pi * Complex.I * (b : ℂ) / (N : ℂ) +
            2 * Real.pi * Complex.I * (-((N : ℂ) * (m : ℂ)) / (N : ℂ)) := by rw [hba]
      _ = 2 * Real.pi * Complex.I * (b : ℂ) / (N : ℂ) +
            ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          field_simp [hN0]

/-- On discrete `N`-th root phases `k ↦ discretePhase (c k)`, `cfhModularQueensHamiltonian` vanishes
if and only if `c : Fin N → Fin N` is a valid modular `N`-queens placement (`Eq. (9)`,
`main.tex:141–142`). -/
theorem cfhModularQueensHamiltonian_discretePhase_eq_zero_iff {N : ℕ} [NeZero N]
    (c : Fin N → Fin N) :
    cfhModularQueensHamiltonian N (fun k ↦ SimpleGraph.discretePhase (c k)) = 0 ↔
      Combinatorics.IsFinModularQueensPlacement c := by
  have hN1 : 1 ≤ N := NeZero.pos N
  rw [Combinatorics.isFinModularQueensPlacement_iff]
  unfold cfhModularQueensHamiltonian
  dsimp only
  have hnonneg1 :
      0 ≤ ∑ j : Fin N, ∑ k : Fin N with j < k,
        cfhPairKernel N (SimpleGraph.discretePhase (c k)) (SimpleGraph.discretePhase (c j)) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ cfhPairKernel_nonneg N _ _
  have hnonneg2 :
      0 ≤ ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
        (cfhPairKernel N (SimpleGraph.discretePhase (c k) * queensDiagShift N k j)
            (SimpleGraph.discretePhase (c j)) +
          cfhPairKernel N (SimpleGraph.discretePhase (c k))
            (SimpleGraph.discretePhase (c j) * queensDiagShift N k j)) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      add_nonneg (cfhPairKernel_nonneg N _ _) (cfhPairKernel_nonneg N _ _)
  have hshift_prod (r k j : Fin N) :
      SimpleGraph.discretePhase r * queensDiagShift N k j =
        Complex.exp
          (2 * Real.pi * Complex.I * (((r.val : ℤ) + (k.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) /
            (N : ℂ)) := by
    rw [SimpleGraph.discretePhase_eq_exp, queensDiagShift, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  refine ⟨fun hzero k j hkj ↦ ?_, fun hc ↦ ?_⟩
  · have hsum1 : (∑ j' : Fin N, ∑ k' : Fin N with j' < k',
        cfhPairKernel N (SimpleGraph.discretePhase (c k'))
          (SimpleGraph.discretePhase (c j'))) = 0 := by linarith
    have hsum2 : (∑ j' : Fin N, ∑ k' ∈ Finset.univ.erase j',
        (cfhPairKernel N (SimpleGraph.discretePhase (c k') * queensDiagShift N k' j')
            (SimpleGraph.discretePhase (c j')) +
          cfhPairKernel N (SimpleGraph.discretePhase (c k'))
            (SimpleGraph.discretePhase (c j') * queensDiagShift N k' j'))) = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      cfhPairKernel_nonneg N _ _)] at hsum1
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      add_nonneg (cfhPairKernel_nonneg N _ _) (cfhPairKernel_nonneg N _ _))] at hsum2
    -- Column distinctness from `hsum1` (handling `j < k` or `k < j`).
    have hcol : c k ≠ c j := by
      rcases lt_trichotomy j k with hjk | rfl | hkj_lt
      · have hj0 := hsum1 j (Finset.mem_univ j)
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ cfhPairKernel_nonneg N _ _)] at hj0
        have hkj0 := hj0 k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hjk⟩)
        rw [SimpleGraph.complexFejerKernel_eq_zero_iff_of_norm_eq_one hN1
          (SimpleGraph.norm_discretePhase (c j))] at hkj0
        exact fun heq ↦ hkj0.2 (congrArg SimpleGraph.discretePhase heq)
      · exact absurd rfl hkj
      · have hk0 := hsum1 k (Finset.mem_univ k)
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ cfhPairKernel_nonneg N _ _)] at hk0
        have hjk0 := hk0 j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hkj_lt⟩)
        rw [SimpleGraph.complexFejerKernel_eq_zero_iff_of_norm_eq_one hN1
          (SimpleGraph.norm_discretePhase (c k))] at hjk0
        exact fun heq ↦ hjk0.2 (congrArg SimpleGraph.discretePhase heq.symm)
    -- Diagonal distinctness from `hsum2` at `(j, k)`.
    have hj2 := hsum2 j (Finset.mem_univ j)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
      add_nonneg (cfhPairKernel_nonneg N _ _) (cfhPairKernel_nonneg N _ _))] at hj2
    have hkj2 := hj2 k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
    have hd1_nonneg := cfhPairKernel_nonneg N
      (SimpleGraph.discretePhase (c k) * queensDiagShift N k j)
      (SimpleGraph.discretePhase (c j))
    have hd2_nonneg := cfhPairKernel_nonneg N
      (SimpleGraph.discretePhase (c k))
      (SimpleGraph.discretePhase (c j) * queensDiagShift N k j)
    have hd1 : cfhPairKernel N (SimpleGraph.discretePhase (c k) * queensDiagShift N k j)
        (SimpleGraph.discretePhase (c j)) = 0 := by linarith
    have hd2 : cfhPairKernel N (SimpleGraph.discretePhase (c k))
        (SimpleGraph.discretePhase (c j) * queensDiagShift N k j) = 0 := by linarith
    rw [SimpleGraph.complexFejerKernel_eq_zero_iff_of_norm_eq_one hN1
      (SimpleGraph.norm_discretePhase (c j))] at hd1
    have hnorm_rhs : ‖SimpleGraph.discretePhase (c j) * queensDiagShift N k j‖ = 1 := by
      rw [norm_mul, SimpleGraph.norm_discretePhase, norm_queensDiagShift, mul_one]
    rw [SimpleGraph.complexFejerKernel_eq_zero_iff_of_norm_eq_one hN1 hnorm_rhs] at hd2
    refine ⟨hcol, ?_, ?_⟩
    · intro hadd
      apply hd1.2
      rw [hshift_prod, SimpleGraph.discretePhase_eq_exp]
      have hcast : (((c j).val : ℂ)) = ((((c j).val : ℤ)) : ℂ) := by push_cast; rfl
      rw [hcast, exp_zmod_eq_iff]
      push_cast
      linear_combination hadd
    · intro hsub
      apply hd2.2
      rw [hshift_prod, SimpleGraph.discretePhase_eq_exp]
      have hcast : (((c k).val : ℂ)) = ((((c k).val : ℤ)) : ℂ) := by push_cast; rfl
      rw [hcast, exp_zmod_eq_iff]
      push_cast
      linear_combination hsub
  · have hs1 : (∑ j : Fin N, ∑ k : Fin N with j < k,
        cfhPairKernel N (SimpleGraph.discretePhase (c k))
          (SimpleGraph.discretePhase (c j))) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k hk ↦ ?_
      have hjk : k ≠ j := ne_of_gt (Finset.mem_filter.mp hk).2
      rw [SimpleGraph.complexFejerKernel_eq_zero_iff_of_norm_eq_one hN1
        (SimpleGraph.norm_discretePhase (c j))]
      refine ⟨?_, fun h ↦ (hc k j hjk).1 (SimpleGraph.discretePhase_injective h)⟩
      rw [SimpleGraph.discretePhase_pow hN1, SimpleGraph.discretePhase_pow hN1]
    have hs2 : (∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
        (cfhPairKernel N (SimpleGraph.discretePhase (c k) * queensDiagShift N k j)
            (SimpleGraph.discretePhase (c j)) +
          cfhPairKernel N (SimpleGraph.discretePhase (c k))
            (SimpleGraph.discretePhase (c j) * queensDiagShift N k j))) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k hk ↦ ?_
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      obtain ⟨_, hadd, hsub⟩ := hc k j hkj
      have hnorm_rhs : ‖SimpleGraph.discretePhase (c j) * queensDiagShift N k j‖ = 1 := by
        rw [norm_mul, SimpleGraph.norm_discretePhase, norm_queensDiagShift, mul_one]
      have hd1 : cfhPairKernel N (SimpleGraph.discretePhase (c k) * queensDiagShift N k j)
          (SimpleGraph.discretePhase (c j)) = 0 := by
        rw [SimpleGraph.complexFejerKernel_eq_zero_iff_of_norm_eq_one hN1
          (SimpleGraph.norm_discretePhase (c j))]
        refine ⟨?_, fun heq ↦ hadd ?_⟩
        · rw [mul_pow, SimpleGraph.discretePhase_pow hN1, queensDiagShift_pow hN1, mul_one,
            SimpleGraph.discretePhase_pow hN1]
        · rw [hshift_prod, SimpleGraph.discretePhase_eq_exp] at heq
          have hcast : (((c j).val : ℂ)) = ((((c j).val : ℤ)) : ℂ) := by push_cast; rfl
          rw [hcast, exp_zmod_eq_iff] at heq
          push_cast at heq
          linear_combination heq
      have hd2 : cfhPairKernel N (SimpleGraph.discretePhase (c k))
          (SimpleGraph.discretePhase (c j) * queensDiagShift N k j) = 0 := by
        rw [SimpleGraph.complexFejerKernel_eq_zero_iff_of_norm_eq_one hN1 hnorm_rhs]
        refine ⟨?_, fun heq ↦ hsub ?_⟩
        · rw [mul_pow, SimpleGraph.discretePhase_pow hN1, queensDiagShift_pow hN1, mul_one,
            SimpleGraph.discretePhase_pow hN1]
        · rw [hshift_prod, SimpleGraph.discretePhase_eq_exp] at heq
          have hcast : (((c k).val : ℂ)) = ((((c k).val : ℤ)) : ℂ) := by push_cast; rfl
          rw [hcast, exp_zmod_eq_iff] at heq
          push_cast at heq
          linear_combination heq
      rw [hd1, hd2, add_zero]
    rw [hs1, hs2, add_zero]

/-- **Continuous Unit-Torus & Pólya Equivalence for CFH Modular `N`-Queens (`Eq. (9)`,
`main.tex:139–143`)**: for all `N ≥ 1`, there exists a unit-amplitude complex field
`ψ : Fin N → ℂ` (`∀ k, ‖ψ k‖ = 1`) with `\widetilde{H_Q}(ψ) = 0` if and only if a modular
`N`-queens placement exists, and if and only if `Nat.Coprime N 6`. -/
theorem cfhModularQueens_unit_zero_iff (N : ℕ) [NeZero N] :
    ((∃ ψ : Fin N → ℂ, (∀ k, ‖ψ k‖ = 1) ∧ cfhModularQueensHamiltonian N ψ = 0) ↔
        ∃ c : Fin N → Fin N, Combinatorics.IsFinModularQueensPlacement c) ∧
      ((∃ ψ : Fin N → ℂ, (∀ k, ‖ψ k‖ = 1) ∧ cfhModularQueensHamiltonian N ψ = 0) ↔
        N.Coprime 6) := by
  have hmain :
      (∃ ψ : Fin N → ℂ, (∀ k, ‖ψ k‖ = 1) ∧ cfhModularQueensHamiltonian N ψ = 0) ↔
        ∃ c : Fin N → Fin N, Combinatorics.IsFinModularQueensPlacement c := by
    refine ⟨fun ⟨ψ, hunit, hzero⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · have hN1 : 1 ≤ N := NeZero.pos N
      by_cases hN_eq1 : N = 1
      · subst hN_eq1
        exact ⟨fun _ ↦ 0, Combinatorics.isFinModularQueensPlacement_iff.mpr fun k j hkj ↦
          absurd (Subsingleton.elim k j) hkj⟩
      · -- Factor out the global `U(1)` phase `ψ 0`: `ψ' k = ψ k * star (ψ 0)` satisfies `ψ'^N = 1`.
        have hzero' := hzero
        unfold cfhModularQueensHamiltonian at hzero'
        have hs1_nonneg :
            0 ≤ ∑ j : Fin N, ∑ k : Fin N with j < k, cfhPairKernel N (ψ k) (ψ j) :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ cfhPairKernel_nonneg N _ _
        have hs2_nonneg :
            0 ≤ ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
              (cfhPairKernel N (ψ k * queensDiagShift N k j) (ψ j) +
                cfhPairKernel N (ψ k) (ψ j * queensDiagShift N k j)) :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            add_nonneg (cfhPairKernel_nonneg N _ _) (cfhPairKernel_nonneg N _ _)
        have hs1 : (∑ j : Fin N, ∑ k : Fin N with j < k, cfhPairKernel N (ψ k) (ψ j)) = 0 := by
          linarith
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          cfhPairKernel_nonneg N _ _)] at hs1
        let ψ' : Fin N → ℂ := fun k ↦ ψ k * star (ψ 0)
        have hψ'_pow (k : Fin N) : (ψ' k) ^ N = 1 := by
          have hconj : ψ 0 * star (ψ 0) = 1 := by
            rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit 0,
              one_pow, Complex.ofReal_one]
          by_cases hk0 : k = 0
          · subst hk0
            simp only [ψ', hconj, one_pow]
          · have h0lt : (0 : Fin N) < k := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
            have h0 := hs1 0 (Finset.mem_univ 0)
            rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ cfhPairKernel_nonneg N _ _)] at h0
            have hk_eq := h0 k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h0lt⟩)
            rw [SimpleGraph.complexFejerKernel_eq_zero_iff_of_norm_eq_one hN1 (hunit 0)] at hk_eq
            calc
              (ψ' k) ^ N = ψ k ^ N * (star (ψ 0)) ^ N := mul_pow _ _ N
              _ = ψ 0 ^ N * (star (ψ 0)) ^ N := by rw [hk_eq.1]
              _ = (ψ 0 * star (ψ 0)) ^ N := (mul_pow _ _ N).symm
              _ = 1 := by rw [hconj, one_pow]
        -- Every `N`-th root of unity in `ℂ` is in the image of `discretePhase : Fin N → ℂ`!
        -- Indeed, `discretePhase : Fin N → {z // z^N = 1}` is injective and `{z | z^N = 1}` has
        -- cardinality `≤ N` (roots of `X^N - C 1`), hence `discretePhase` surjects onto `N`-th
        -- roots!
        let P : Polynomial ℂ := Polynomial.X ^ N - Polynomial.C 1
        have hP_ne : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega) 1
        let R : Finset ℂ := P.roots.toFinset
        have hmem_R {z : ℂ} (hz : z ^ N = 1) : z ∈ R := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
          simp [P, Polynomial.IsRoot, hz]
        have hcard_R : R.card ≤ N := by
          calc
            R.card ≤ P.roots.card := Multiset.toFinset_card_le P.roots
            _ ≤ P.natDegree := Polynomial.card_roots' P
            _ = N := Polynomial.natDegree_X_pow_sub_C (n := N) (a := (1 : ℂ))
        let emb : Fin N → R := fun c ↦ ⟨SimpleGraph.discretePhase c,
          hmem_R (SimpleGraph.discretePhase_pow hN1 c)⟩
        have hemb_inj : Function.Injective emb := fun a b hab ↦
          SimpleGraph.discretePhase_injective (Subtype.ext_iff.mp hab)
        have hN_le_R : N ≤ R.card := by
          simpa only [Fintype.card_fin, Fintype.card_coe] using
            Fintype.card_le_of_injective emb hemb_inj
        have hemb_bij : Function.Bijective emb := by
          rw [Fintype.bijective_iff_injective_and_card]
          exact ⟨hemb_inj, by rw [Fintype.card_fin, Fintype.card_coe]; omega⟩
        let eR : Fin N ≃ R := Equiv.ofBijective emb hemb_bij
        let c : Fin N → Fin N := fun k ↦ eR.symm ⟨ψ' k, hmem_R (hψ'_pow k)⟩
        have hc_phase (k : Fin N) : SimpleGraph.discretePhase (c k) = ψ' k :=
          Subtype.ext_iff.mp (eR.apply_symm_apply ⟨ψ' k, hmem_R (hψ'_pow k)⟩)
        -- Gauge invariance `Φ_N(α z, α w) = Φ_N(z, w)` for `α = star (ψ 0)` transfers `hzero` to
        -- `ψ'`!
        have hα : ‖star (ψ 0)‖ = 1 := by rw [norm_star, hunit 0]
        have hgauge :
            cfhModularQueensHamiltonian N (fun k ↦ SimpleGraph.discretePhase (c k)) =
              cfhModularQueensHamiltonian N ψ := by
          simp_rw [hc_phase]
          have hpsi' (k : Fin N) : ψ' k = star (ψ 0) * ψ k := mul_comm _ _
          simp_rw [hpsi']
          unfold cfhModularQueensHamiltonian
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            exact cfhPairKernel_mul_left_of_norm_eq_one N hα (ψ k) (ψ j)
          · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            have hm1 : star (ψ 0) * ψ k * queensDiagShift N k j =
                star (ψ 0) * (ψ k * queensDiagShift N k j) := mul_assoc _ _ _
            have hm2 : star (ψ 0) * ψ j * queensDiagShift N k j =
                star (ψ 0) * (ψ j * queensDiagShift N k j) := mul_assoc _ _ _
            rw [hm1, hm2,
              cfhPairKernel_mul_left_of_norm_eq_one N hα,
              cfhPairKernel_mul_left_of_norm_eq_one N hα]
        have hzero_c :
            cfhModularQueensHamiltonian N (fun k ↦ SimpleGraph.discretePhase (c k)) = 0 := by
          rw [hgauge, hzero]
        exact ⟨c, (cfhModularQueensHamiltonian_discretePhase_eq_zero_iff c).mp hzero_c⟩
    · refine ⟨fun k ↦ SimpleGraph.discretePhase (c k),
        fun k ↦ SimpleGraph.norm_discretePhase (c k),
        (cfhModularQueensHamiltonian_discretePhase_eq_zero_iff c).mpr hc⟩
  exact ⟨hmain, hmain.trans (Combinatorics.exists_isFinModularQueensPlacement_iff_coprime_six N)⟩

/-! ### 3. Figure 1 & Figure 3 `N = 5` Witness & Amplitude Escape from Local Minima
    (`main.tex:95–100, 146–156`) -/

/-- Exact `5`-queens column assignment `(0, 3, 1, 4, 2)` depicted in Figure 1(a,c) (bottom row) and
used in Figure 3 (`θ = (0, 6π/5, 2π/5, 8π/5, 4π/5)`, `main.tex:98, 148`). -/
def fig1FiveQueensCol : Fin 5 → Fin 5
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 2

/-- **Figure 1(a,c) Modular `5`-Queens Witness (`main.tex:98`)**: `fig1FiveQueensCol` is a valid
modular `5`-queens placement and achieves zero CFH energy `\widetilde{H_Q} = 0`. -/
theorem fig1FiveQueens_cfh_zero :
    Combinatorics.IsFinModularQueensPlacement fig1FiveQueensCol ∧
      cfhModularQueensHamiltonian 5
        (fun k ↦ SimpleGraph.discretePhase (fig1FiveQueensCol k)) = 0 := by
  have hc : Combinatorics.IsFinModularQueensPlacement fig1FiveQueensCol := by
    rw [Combinatorics.isFinModularQueensPlacement_iff]
    intro k j hkj
    fin_cases k <;> fin_cases j <;>
      first | exact absurd rfl hkj | decide
  exact ⟨hc, (cfhModularQueensHamiltonian_discretePhase_eq_zero_iff fig1FiveQueensCol).mpr hc⟩

/-- The `1`-dimensional landscape slice of `\widetilde{H_Q}` studied in Figure 3
(`main.tex:148–154`): rows `1..4` (`0..3` in `Fin 5`) have unit amplitude and fixed phases
`(0, 6π/5, 2π/5, 8π/5)`, while row `5` (`4` in `Fin 5`) has amplitude `a₅` and phase `θ₅`. -/
noncomputable def fig3QueensSlice (a₅ θ₅ : ℝ) : ℝ :=
  cfhModularQueensHamiltonian 5 fun k : Fin 5 ↦
    if k.val < 4 then SimpleGraph.discretePhase (fig1FiveQueensCol k)
    else complexOscillator a₅ θ₅

/-- Full simultaneous five-amplitude Figure 3 slice of `\widetilde{H_Q}` (`Eq. (9)`,
`main.tex:148–155`): rows `1..4` (`0..3` in `Fin 5`) have amplitudes `a 0..a 3` and fixed phases
`(0, 6π/5, 2π/5, 8π/5)`, while row `5` (`4` in `Fin 5`) has amplitude `a 4` and phase `θ₅`. -/
noncomputable def fig3QueensSliceFull (a : Fin 5 → ℝ) (θ₅ : ℝ) : ℝ :=
  cfhModularQueensHamiltonian 5 fun k : Fin 5 ↦
    if k.val < 4 then (a k : ℂ) * SimpleGraph.discretePhase (fig1FiveQueensCol k)
    else complexOscillator (a 4) θ₅

/-- `fig3QueensSlice a₅` is the `(1, 1, 1, 1, a₅)` specialization of `fig3QueensSliceFull`. -/
theorem fig3QueensSlice_eq_full (a₅ θ₅ : ℝ) :
    fig3QueensSlice a₅ θ₅ = fig3QueensSliceFull ![1, 1, 1, 1, a₅] θ₅ := by
  unfold fig3QueensSlice fig3QueensSliceFull
  congr 1
  ext k
  fin_cases k <;> simp

/-- Blue Figure 3 amplitude schedule `(1, 0.5, 0.9, 0.4, 0.4)` (`main.tex:153`). -/
noncomputable def fig3BlueAmps : Fin 5 → ℝ := ![1, 1 / 2, 9 / 10, 2 / 5, 2 / 5]

/-- Orange Figure 3 amplitude schedule `(1, 0.7, 0.9, 0.4, 0.55)` (`main.tex:153`). -/
noncomputable def fig3OrangeAmps : Fin 5 → ℝ := ![1, 7 / 10, 9 / 10, 2 / 5, 11 / 20]

/-- Green Figure 3 amplitude schedule `(1, 0.75, 0.95, 0.45, 0.6)` (`main.tex:153`). -/
noncomputable def fig3GreenAmps : Fin 5 → ℝ := ![1, 3 / 4, 19 / 20, 9 / 20, 3 / 5]

private lemma queensDiagShift_swap (k j : Fin 5) (a b : ℂ) :
    cfhPairKernel 5 (a * queensDiagShift 5 k j) b =
      cfhPairKernel 5 a (b * queensDiagShift 5 j k) := by
  have hα : ‖queensDiagShift 5 j k‖ = 1 := norm_queensDiagShift 5 j k
  have hinv : queensDiagShift 5 j k * queensDiagShift 5 k j = 1 := by
    unfold queensDiagShift
    rw [← Complex.exp_add]
    have h0 :
        2 * Real.pi * Complex.I * (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ) / ((5 : ℕ) : ℂ) +
          2 * Real.pi * Complex.I * (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) / ((5 : ℕ) : ℂ) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero]
  rw [← cfhPairKernel_mul_left_of_norm_eq_one 5 hα (a * queensDiagShift 5 k j) b]
  have h1 : queensDiagShift 5 j k * (a * queensDiagShift 5 k j) = a := by
    calc
      queensDiagShift 5 j k * (a * queensDiagShift 5 k j) =
          a * (queensDiagShift 5 j k * queensDiagShift 5 k j) := by ring
      _ = a := by rw [hinv, mul_one]
  rw [h1, mul_comm (queensDiagShift 5 j k) b]

private lemma fig1_phase_shift (r a b c : Fin 5)
    (hmod : ((r.val : ℤ) + ((a.val : ℤ) - (b.val : ℤ)) : ZMod 5) = (c.val : ZMod 5)) :
    SimpleGraph.discretePhase r * queensDiagShift 5 a b = SimpleGraph.discretePhase c := by
  rw [SimpleGraph.discretePhase_eq_exp, queensDiagShift, SimpleGraph.discretePhase_eq_exp,
    ← Complex.exp_add]
  have hcombine :
      2 * Real.pi * Complex.I * (r.val : ℂ) / ((5 : ℕ) : ℂ) +
          2 * Real.pi * Complex.I * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) / ((5 : ℕ) : ℂ) =
        2 * Real.pi * Complex.I *
          (((r.val : ℤ) + ((a.val : ℤ) - (b.val : ℤ)) : ℤ) : ℂ) / ((5 : ℕ) : ℂ) := by
    push_cast; ring
  have hc_cast : (c.val : ℂ) = ((c.val : ℤ) : ℂ) := by push_cast; rfl
  rw [hcombine, hc_cast, exp_zmod_eq_iff]
  simpa only [Int.cast_add, Int.cast_sub, Int.cast_natCast] using hmod

private noncomputable def fig3LowConst (a : Fin 5 → ℝ) : ℝ :=
  (∑ j : Fin 5, ∑ k : Fin 5 with j < k ∧ k.val < 4,
    cfhPairKernel 5 ((a k : ℂ) * SimpleGraph.discretePhase (fig1FiveQueensCol k))
      ((a j : ℂ) * SimpleGraph.discretePhase (fig1FiveQueensCol j))) +
  ∑ j : Fin 5, ∑ k ∈ (Finset.univ.erase j).filter (fun k : Fin 5 ↦ j.val < 4 ∧ k.val < 4),
    (cfhPairKernel 5
        ((a k : ℂ) * SimpleGraph.discretePhase (fig1FiveQueensCol k) * queensDiagShift 5 k j)
        ((a j : ℂ) * SimpleGraph.discretePhase (fig1FiveQueensCol j)) +
      cfhPairKernel 5 ((a k : ℂ) * SimpleGraph.discretePhase (fig1FiveQueensCol k))
        ((a j : ℂ) * SimpleGraph.discretePhase (fig1FiveQueensCol j) * queensDiagShift 5 k j))

private noncomputable def fig3Row4Terms (a : Fin 5 → ℝ) (θ₅ : ℝ) : ℝ :=
  let z := complexOscillator (a 4) θ₅
  let term (b : ℝ) (r₀ r₁ r₂ : Fin 5) : ℝ :=
    cfhPairKernel 5 z ((b : ℂ) * SimpleGraph.discretePhase r₀) +
      2 * cfhPairKernel 5 z ((b : ℂ) * SimpleGraph.discretePhase r₁) +
      2 * cfhPairKernel 5 z ((b : ℂ) * SimpleGraph.discretePhase r₂)
  term (a 0) 0 4 1 + term (a 1) 3 1 0 + term (a 2) 1 3 4 + term (a 3) 4 0 3

private lemma fig3QueensSliceFull_eq_const_add_row4 (a : Fin 5 → ℝ) (θ₅ : ℝ) :
    fig3QueensSliceFull a θ₅ = fig3LowConst a + fig3Row4Terms a θ₅ := by
  set z : ℂ := complexOscillator (a 4) θ₅
  set ψ : Fin 5 → ℂ := fun k ↦
    if k.val < 4 then (a k : ℂ) * SimpleGraph.discretePhase (fig1FiveQueensCol k) else z
  have hψ0 : ψ 0 = (a 0 : ℂ) * SimpleGraph.discretePhase (0 : Fin 5) := by
    simp [ψ, fig1FiveQueensCol]
  have hψ1 : ψ 1 = (a 1 : ℂ) * SimpleGraph.discretePhase (3 : Fin 5) := by
    simp [ψ, fig1FiveQueensCol]
  have hψ2 : ψ 2 = (a 2 : ℂ) * SimpleGraph.discretePhase (1 : Fin 5) := by
    simp [ψ, fig1FiveQueensCol]
  have hψ3 : ψ 3 = (a 3 : ℂ) * SimpleGraph.discretePhase (4 : Fin 5) := by
    simp [ψ, fig1FiveQueensCol]
  have hψ4 : ψ 4 = z := by simp [ψ]
  have hs1 :
      (∑ j : Fin 5, ∑ k : Fin 5 with j < k, cfhPairKernel 5 (ψ k) (ψ j)) =
        (∑ j : Fin 5, ∑ k : Fin 5 with j < k ∧ k.val < 4,
          cfhPairKernel 5 ((a k : ℂ) * SimpleGraph.discretePhase (fig1FiveQueensCol k))
            ((a j : ℂ) * SimpleGraph.discretePhase (fig1FiveQueensCol j))) +
        (cfhPairKernel 5 z ((a 0 : ℂ) * SimpleGraph.discretePhase (0 : Fin 5)) +
          cfhPairKernel 5 z ((a 1 : ℂ) * SimpleGraph.discretePhase (3 : Fin 5)) +
          cfhPairKernel 5 z ((a 2 : ℂ) * SimpleGraph.discretePhase (1 : Fin 5)) +
          cfhPairKernel 5 z ((a 3 : ℂ) * SimpleGraph.discretePhase (4 : Fin 5))) := by
    have hsplit (j : Fin 5) :
        (∑ k : Fin 5 with j < k, cfhPairKernel 5 (ψ k) (ψ j)) =
          (∑ k : Fin 5 with j < k ∧ k.val < 4,
            cfhPairKernel 5 ((a k : ℂ) * SimpleGraph.discretePhase (fig1FiveQueensCol k))
              ((a j : ℂ) * SimpleGraph.discretePhase (fig1FiveQueensCol j))) +
          (∑ k : Fin 5 with j < k ∧ ¬ k.val < 4, cfhPairKernel 5 (ψ k) (ψ j)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun k : Fin 5 ↦ j < k)
        (fun k : Fin 5 ↦ k.val < 4)]
      simp only [Finset.filter_filter]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hj4 : j.val < 4 := lt_trans hk.1 hk.2
      simp [ψ, hk.2, hj4]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Fin.sum_univ_five]
    have hf0 : (Finset.univ.filter fun k : Fin 5 ↦ (0 : Fin 5) < k ∧ ¬ k.val < 4) = {4} := by
      decide
    have hf1 : (Finset.univ.filter fun k : Fin 5 ↦ (1 : Fin 5) < k ∧ ¬ k.val < 4) = {4} := by
      decide
    have hf2 : (Finset.univ.filter fun k : Fin 5 ↦ (2 : Fin 5) < k ∧ ¬ k.val < 4) = {4} := by
      decide
    have hf3 : (Finset.univ.filter fun k : Fin 5 ↦ (3 : Fin 5) < k ∧ ¬ k.val < 4) = {4} := by
      decide
    have hf4 : (Finset.univ.filter fun k : Fin 5 ↦ (4 : Fin 5) < k ∧ ¬ k.val < 4) = ∅ := by
      decide
    rw [hf0, hf1, hf2, hf3, hf4]
    simp only [Finset.sum_singleton, Finset.sum_empty, hψ0, hψ1, hψ2, hψ3, hψ4]
    ring
  have hd_40 := fig1_phase_shift 0 4 0 4 (by decide)
  have hd_41 := fig1_phase_shift 3 4 1 1 (by decide)
  have hd_42 := fig1_phase_shift 1 4 2 3 (by decide)
  have hd_43 := fig1_phase_shift 4 4 3 0 (by decide)
  have hd_04 := fig1_phase_shift 0 0 4 1 (by decide)
  have hd_14 := fig1_phase_shift 3 1 4 0 (by decide)
  have hd_24 := fig1_phase_shift 1 2 4 4 (by decide)
  have hd_34 := fig1_phase_shift 4 3 4 3 (by decide)
  have hker_symm (u v : ℂ) : cfhPairKernel 5 u v = cfhPairKernel 5 v u :=
    SimpleGraph.complexFejerKernel_symm 5 u v
  have hs2 :
      (∑ j : Fin 5, ∑ k ∈ Finset.univ.erase j,
        (cfhPairKernel 5 (ψ k * queensDiagShift 5 k j) (ψ j) +
          cfhPairKernel 5 (ψ k) (ψ j * queensDiagShift 5 k j))) =
        (∑ j : Fin 5, ∑ k ∈ (Finset.univ.erase j).filter (fun k : Fin 5 ↦ j.val < 4 ∧ k.val < 4),
          (cfhPairKernel 5
              ((a k : ℂ) * SimpleGraph.discretePhase (fig1FiveQueensCol k) * queensDiagShift 5 k j)
              ((a j : ℂ) * SimpleGraph.discretePhase (fig1FiveQueensCol j)) +
            cfhPairKernel 5 ((a k : ℂ) * SimpleGraph.discretePhase (fig1FiveQueensCol k))
              ((a j : ℂ) * SimpleGraph.discretePhase (fig1FiveQueensCol j) *
                queensDiagShift 5 k j))) +
        2 * (cfhPairKernel 5 z ((a 0 : ℂ) * SimpleGraph.discretePhase (4 : Fin 5)) +
          cfhPairKernel 5 z ((a 0 : ℂ) * SimpleGraph.discretePhase (1 : Fin 5)) +
          cfhPairKernel 5 z ((a 1 : ℂ) * SimpleGraph.discretePhase (1 : Fin 5)) +
          cfhPairKernel 5 z ((a 1 : ℂ) * SimpleGraph.discretePhase (0 : Fin 5)) +
          cfhPairKernel 5 z ((a 2 : ℂ) * SimpleGraph.discretePhase (3 : Fin 5)) +
          cfhPairKernel 5 z ((a 2 : ℂ) * SimpleGraph.discretePhase (4 : Fin 5)) +
          cfhPairKernel 5 z ((a 3 : ℂ) * SimpleGraph.discretePhase (0 : Fin 5)) +
          cfhPairKernel 5 z ((a 3 : ℂ) * SimpleGraph.discretePhase (3 : Fin 5))) := by
    have hsplit (j : Fin 5) :
        (∑ k ∈ Finset.univ.erase j,
          (cfhPairKernel 5 (ψ k * queensDiagShift 5 k j) (ψ j) +
            cfhPairKernel 5 (ψ k) (ψ j * queensDiagShift 5 k j))) =
          (∑ k ∈ (Finset.univ.erase j).filter (fun k : Fin 5 ↦ j.val < 4 ∧ k.val < 4),
            (cfhPairKernel 5
                ((a k : ℂ) * SimpleGraph.discretePhase (fig1FiveQueensCol k) *
                  queensDiagShift 5 k j)
                ((a j : ℂ) * SimpleGraph.discretePhase (fig1FiveQueensCol j)) +
              cfhPairKernel 5 ((a k : ℂ) * SimpleGraph.discretePhase (fig1FiveQueensCol k))
                ((a j : ℂ) * SimpleGraph.discretePhase (fig1FiveQueensCol j) *
                  queensDiagShift 5 k j))) +
          (∑ k ∈ (Finset.univ.erase j).filter (fun k : Fin 5 ↦ ¬ (j.val < 4 ∧ k.val < 4)),
            (cfhPairKernel 5 (ψ k * queensDiagShift 5 k j) (ψ j) +
              cfhPairKernel 5 (ψ k) (ψ j * queensDiagShift 5 k j))) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j)
        (fun k : Fin 5 ↦ j.val < 4 ∧ k.val < 4)]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨_, hj4, hk4⟩ := Finset.mem_filter.mp hk
      simp [ψ, hj4, hk4]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Fin.sum_univ_five, Fin.sum_univ_five]
    have he0 : ((Finset.univ.erase (0 : Fin 5)).filter
        fun k : Fin 5 ↦ ¬ ((0 : Fin 5).val < 4 ∧ k.val < 4)) = {4} := by decide
    have he1 : ((Finset.univ.erase (1 : Fin 5)).filter
        fun k : Fin 5 ↦ ¬ ((1 : Fin 5).val < 4 ∧ k.val < 4)) = {4} := by decide
    have he2 : ((Finset.univ.erase (2 : Fin 5)).filter
        fun k : Fin 5 ↦ ¬ ((2 : Fin 5).val < 4 ∧ k.val < 4)) = {4} := by decide
    have he3 : ((Finset.univ.erase (3 : Fin 5)).filter
        fun k : Fin 5 ↦ ¬ ((3 : Fin 5).val < 4 ∧ k.val < 4)) = {4} := by decide
    have he4 : ((Finset.univ.erase (4 : Fin 5)).filter
        fun k : Fin 5 ↦ ¬ ((4 : Fin 5).val < 4 ∧ k.val < 4)) = {0, 1, 2, 3} := by decide
    rw [he0, he1, he2, he3, he4]
    simp only [Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({1, 2, 3} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2, 3} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3} : Finset (Fin 5))),
      Finset.sum_singleton, hψ0, hψ1, hψ2, hψ3, hψ4]
    rw [queensDiagShift_swap 4 0 z _, queensDiagShift_swap 4 1 z _,
      queensDiagShift_swap 4 2 z _, queensDiagShift_swap 4 3 z _,
      hker_symm _ z, hker_symm _ z, hker_symm _ z, hker_symm _ z,
      hker_symm _ (z * queensDiagShift 5 0 4),
      hker_symm _ (z * queensDiagShift 5 1 4),
      hker_symm _ (z * queensDiagShift 5 2 4),
      hker_symm _ (z * queensDiagShift 5 3 4),
      queensDiagShift_swap 0 4 z _, queensDiagShift_swap 1 4 z _,
      queensDiagShift_swap 2 4 z _, queensDiagShift_swap 3 4 z _]
    simp only [mul_assoc, hd_40, hd_41, hd_42, hd_43, hd_04, hd_14, hd_24, hd_34]
    ring
  change cfhModularQueensHamiltonian 5 ψ = fig3LowConst a + fig3Row4Terms a θ₅
  unfold cfhModularQueensHamiltonian fig3LowConst fig3Row4Terms
  rw [hs1, hs2]
  dsimp only [z]
  ring

private lemma fig3LowConst_ones (a₅ : ℝ) : fig3LowConst ![1, 1, 1, 1, a₅] = 0 := by
  have hzero := fig1FiveQueens_cfh_zero.2
  let ψ₁ : Fin 5 → ℂ := fun k ↦ SimpleGraph.discretePhase (fig1FiveQueensCol k)
  have ha1 (k : Fin 5) (hk : k.val < 4) : (![1, 1, 1, 1, a₅] k : ℂ) = 1 := by
    fin_cases k <;> simp_all
  have hle1 :
      (∑ j : Fin 5, ∑ k : Fin 5 with j < k ∧ k.val < 4,
        cfhPairKernel 5 ((![1, 1, 1, 1, a₅] k : ℂ) * ψ₁ k)
          ((![1, 1, 1, 1, a₅] j : ℂ) * ψ₁ j)) ≤
        ∑ j : Fin 5, ∑ k : Fin 5 with j < k, cfhPairKernel 5 (ψ₁ k) (ψ₁ j) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have heq :
        (∑ k : Fin 5 with j < k ∧ k.val < 4,
          cfhPairKernel 5 ((![1, 1, 1, 1, a₅] k : ℂ) * ψ₁ k)
            ((![1, 1, 1, 1, a₅] j : ℂ) * ψ₁ j)) =
          ∑ k : Fin 5 with j < k ∧ k.val < 4, cfhPairKernel 5 (ψ₁ k) (ψ₁ j) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [ha1 k hk.2, ha1 j (lt_trans hk.1 hk.2), one_mul, one_mul]
    rw [heq]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ ↦ cfhPairKernel_nonneg 5 _ _
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_filter.mp hk).2.1⟩
  have hle2 :
      (∑ j : Fin 5, ∑ k ∈ (Finset.univ.erase j).filter (fun k : Fin 5 ↦ j.val < 4 ∧ k.val < 4),
        (cfhPairKernel 5 ((![1, 1, 1, 1, a₅] k : ℂ) * ψ₁ k * queensDiagShift 5 k j)
            ((![1, 1, 1, 1, a₅] j : ℂ) * ψ₁ j) +
          cfhPairKernel 5 ((![1, 1, 1, 1, a₅] k : ℂ) * ψ₁ k)
            ((![1, 1, 1, 1, a₅] j : ℂ) * ψ₁ j * queensDiagShift 5 k j))) ≤
        ∑ j : Fin 5, ∑ k ∈ Finset.univ.erase j,
          (cfhPairKernel 5 (ψ₁ k * queensDiagShift 5 k j) (ψ₁ j) +
            cfhPairKernel 5 (ψ₁ k) (ψ₁ j * queensDiagShift 5 k j)) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have heq :
        (∑ k ∈ (Finset.univ.erase j).filter (fun k : Fin 5 ↦ j.val < 4 ∧ k.val < 4),
          (cfhPairKernel 5 ((![1, 1, 1, 1, a₅] k : ℂ) * ψ₁ k * queensDiagShift 5 k j)
              ((![1, 1, 1, 1, a₅] j : ℂ) * ψ₁ j) +
            cfhPairKernel 5 ((![1, 1, 1, 1, a₅] k : ℂ) * ψ₁ k)
              ((![1, 1, 1, 1, a₅] j : ℂ) * ψ₁ j * queensDiagShift 5 k j))) =
          ∑ k ∈ (Finset.univ.erase j).filter (fun k : Fin 5 ↦ j.val < 4 ∧ k.val < 4),
            (cfhPairKernel 5 (ψ₁ k * queensDiagShift 5 k j) (ψ₁ j) +
              cfhPairKernel 5 (ψ₁ k) (ψ₁ j * queensDiagShift 5 k j)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨_, hj4, hk4⟩ := Finset.mem_filter.mp hk
      rw [ha1 k hk4, ha1 j hj4, one_mul, one_mul]
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun k _ _ ↦ add_nonneg (cfhPairKernel_nonneg 5 _ _) (cfhPairKernel_nonneg 5 _ _)
  have hnn : 0 ≤ fig3LowConst ![1, 1, 1, 1, a₅] := by
    unfold fig3LowConst
    exact add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ cfhPairKernel_nonneg 5 _ _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        add_nonneg (cfhPairKernel_nonneg 5 _ _) (cfhPairKernel_nonneg 5 _ _))
  have hle : fig3LowConst ![1, 1, 1, 1, a₅] ≤ cfhModularQueensHamiltonian 5 ψ₁ :=
    add_le_add hle1 hle2
  linarith

private lemma cfhPairKernel_mul_right_ofReal (N : ℕ) (b : ℝ) (z w : ℂ) :
    cfhPairKernel N z ((b : ℂ) * w) = cfhPairKernel N ((b : ℂ) * z) w := by
  simp only [cfhPairKernel_eq_norm_geom_sum_sq, star_mul', Complex.star_def, Complex.conj_ofReal]
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

private lemma fig3QueensSliceFull_uniform_eq (a : Fin 5 → ℝ) {a₀ : ℝ}
    (h0 : a 0 = a₀) (h1 : a 1 = a₀) (h2 : a 2 = a₀) (h3 : a 3 = a₀) (θ₅ : ℝ) :
    fig3QueensSliceFull a θ₅ =
      fig3LowConst a +
        (25 * (∑ m ∈ Finset.range 5, (a₀ * a 4) ^ (2 * m)) -
          5 * cfhPairKernel 5 (complexOscillator (a₀ * a 4) θ₅)
            (SimpleGraph.discretePhase (2 : Fin 5))) := by
  rw [fig3QueensSliceFull_eq_const_add_row4]
  congr 1
  unfold fig3Row4Terms
  rw [h0, h1, h2, h3]
  set z : ℂ := complexOscillator (a 4) θ₅
  have hsum :
      (cfhPairKernel 5 z ((a₀ : ℂ) * SimpleGraph.discretePhase (0 : Fin 5)) +
          2 * cfhPairKernel 5 z ((a₀ : ℂ) * SimpleGraph.discretePhase (4 : Fin 5)) +
          2 * cfhPairKernel 5 z ((a₀ : ℂ) * SimpleGraph.discretePhase (1 : Fin 5))) +
        (cfhPairKernel 5 z ((a₀ : ℂ) * SimpleGraph.discretePhase (3 : Fin 5)) +
          2 * cfhPairKernel 5 z ((a₀ : ℂ) * SimpleGraph.discretePhase (1 : Fin 5)) +
          2 * cfhPairKernel 5 z ((a₀ : ℂ) * SimpleGraph.discretePhase (0 : Fin 5))) +
        (cfhPairKernel 5 z ((a₀ : ℂ) * SimpleGraph.discretePhase (1 : Fin 5)) +
          2 * cfhPairKernel 5 z ((a₀ : ℂ) * SimpleGraph.discretePhase (3 : Fin 5)) +
          2 * cfhPairKernel 5 z ((a₀ : ℂ) * SimpleGraph.discretePhase (4 : Fin 5))) +
        (cfhPairKernel 5 z ((a₀ : ℂ) * SimpleGraph.discretePhase (4 : Fin 5)) +
          2 * cfhPairKernel 5 z ((a₀ : ℂ) * SimpleGraph.discretePhase (0 : Fin 5)) +
          2 * cfhPairKernel 5 z ((a₀ : ℂ) * SimpleGraph.discretePhase (3 : Fin 5))) =
        5 * (cfhPairKernel 5 ((a₀ : ℂ) * z) (SimpleGraph.discretePhase (0 : Fin 5)) +
          cfhPairKernel 5 ((a₀ : ℂ) * z) (SimpleGraph.discretePhase (1 : Fin 5)) +
          cfhPairKernel 5 ((a₀ : ℂ) * z) (SimpleGraph.discretePhase (3 : Fin 5)) +
          cfhPairKernel 5 ((a₀ : ℂ) * z) (SimpleGraph.discretePhase (4 : Fin 5))) := by
    simp only [cfhPairKernel_mul_right_ofReal]
    ring
  have hparseval := sum_cfhPairKernel_fifth_roots ((a₀ : ℂ) * z)
  rw [Fin.sum_univ_five] at hparseval
  have hz_prod : (a₀ : ℂ) * z = complexOscillator (a₀ * a 4) θ₅ := by
    dsimp only [z]
    rw [complexOscillator_eq_mul_exp, complexOscillator_eq_mul_exp, Complex.ofReal_mul]
    ring
  have hnorm_z (m : ℕ) : ‖(a₀ : ℂ) * z‖ ^ (2 * m) = (a₀ * a 4) ^ (2 * m) := by
    rw [hz_prod, norm_complexOscillator, pow_mul, sq_abs, ← pow_mul]
  simp_rw [hnorm_z] at hparseval
  rw [hsum, ← hz_prod]
  linarith

/-- **Closed-Form Identity for the Figure 3 Landscape Slice (`main.tex:148–154`)**:
for all amplitudes `a₅ ∈ ℝ` and phases `θ₅ ∈ ℝ`,
`fig3QueensSlice a₅ θ₅ = 25 ∑_{m < 5} a₅^{2m} - 5 Φ_5(complexOscillator a₅ θ₅, exp(i 4π/5))`. -/
theorem fig3QueensSlice_closed_form (a₅ θ₅ : ℝ) :
    fig3QueensSlice a₅ θ₅ =
      25 * (∑ m ∈ Finset.range 5, a₅ ^ (2 * m)) -
        5 * cfhPairKernel 5 (complexOscillator a₅ θ₅) (SimpleGraph.discretePhase (2 : Fin 5)) := by
  rw [fig3QueensSlice_eq_full,
    fig3QueensSliceFull_uniform_eq ![1, 1, 1, 1, a₅] rfl rfl rfl rfl θ₅,
    fig3LowConst_ones a₅, zero_add]
  simp [one_mul]

/-- **Spurious Positive-Energy Local Minimum at Unit Amplitude (`Figure 3` inset,
`main.tex:148–149`)**: at unit amplitude `a₅ = 1`, `fig3QueensSlice 1` vanishes at the global
minimum `θ₅ = 4π/5`, yet exhibits a strict local minimum (`IsLocalMin`) of positive energy `120 > 0`
at `θ₅ = 9π/5`. -/
theorem fig3QueensSlice_unit_spurious_localMin :
    fig3QueensSlice 1 (4 * Real.pi / 5) = 0 ∧
      fig3QueensSlice 1 (9 * Real.pi / 5) = 120 ∧
      IsLocalMin (fig3QueensSlice 1) (9 * Real.pi / 5) := by
  have htrig_unit (θ₅ : ℝ) :
      fig3QueensSlice 1 θ₅ =
        125 - 5 * (4 * Real.cos (θ₅ - 4 * Real.pi / 5) ^ 2 +
          2 * Real.cos (θ₅ - 4 * Real.pi / 5) - 1) ^ 2 := by
    rw [fig3QueensSlice_closed_form 1 θ₅]
    have h1 : (∑ m ∈ Finset.range 5, (1 : ℝ) ^ (2 * m)) = 5 := by norm_num
    set δ : ℝ := θ₅ - 4 * Real.pi / 5
    have hsym :
        cfhPairKernel 5 (complexOscillator 1 θ₅) (SimpleGraph.discretePhase (2 : Fin 5)) =
          (4 * Real.cos δ ^ 2 + 2 * Real.cos δ - 1) ^ 2 := by
      have h := cfhPairKernel_oscillator_scaled_cos 1 1 θ₅ (2 : Fin 5)
      have h4 : 2 * Real.pi * ((2 : Fin 5).val : ℝ) / 5 = 4 * Real.pi / 5 := by
        change 2 * Real.pi * ((2 : ℕ) : ℝ) / 5 = 4 * Real.pi / 5
        ring
      rw [Complex.ofReal_one, one_mul, h4] at h
      rw [h]
      have hsum5 : (∑ m ∈ Finset.range 5, (1 * 1 : ℝ) ^ (2 * m)) = 5 := by norm_num
      have hc2 : Real.cos (2 * δ) = 2 * Real.cos δ ^ 2 - 1 := Real.cos_two_mul δ
      have hc3 : Real.cos (3 * δ) = 4 * Real.cos δ ^ 3 - 3 * Real.cos δ := Real.cos_three_mul δ
      have hc4 : Real.cos (4 * δ) = 2 * (2 * Real.cos δ ^ 2 - 1) ^ 2 - 1 := by
        have h4d : (4 * δ : ℝ) = 2 * (2 * δ) := by ring
        rw [h4d, Real.cos_two_mul, Real.cos_two_mul]
      change _ = (4 * Real.cos δ ^ 2 + 2 * Real.cos δ - 1) ^ 2
      rw [hsum5]
      dsimp only [δ] at hc2 hc3 hc4 ⊢
      rw [hc2, hc3, hc4]
      ring
    rw [h1, hsym]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [htrig_unit, sub_self, Real.cos_zero]
    norm_num
  · have hdiff : 9 * Real.pi / 5 - 4 * Real.pi / 5 = Real.pi := by ring
    rw [htrig_unit, hdiff, Real.cos_pi]
    norm_num
  · -- By continuity of `θ ↦ cos(θ - 4π/5)` at `9π/5` (value `-1`), eventually `cos(...) < -3/4`.
    have hdiff0 : 9 * Real.pi / 5 - 4 * Real.pi / 5 = Real.pi := by ring
    have hcont : Continuous (fun θ : ℝ ↦ Real.cos (θ - 4 * Real.pi / 5)) :=
      Real.continuous_cos.comp (continuous_id.sub continuous_const)
    have hev : ∀ᶠ θ in 𝓝 (9 * Real.pi / 5), Real.cos (θ - 4 * Real.pi / 5) < -3 / 4 := by
      refine hcont.continuousAt.eventually (gt_mem_nhds ?_)
      dsimp only
      rw [hdiff0, Real.cos_pi]
      norm_num
    refine hev.mono fun θ hθ ↦ ?_
    have ht_ge : -1 ≤ Real.cos (θ - 4 * Real.pi / 5) := Real.neg_one_le_cos _
    set t : ℝ := Real.cos (θ - 4 * Real.pi / 5)
    -- On `[-1, -3/4]`, `-3/4 ≤ 4 t² + 2 t - 1 ≤ 1`, so `(4 t² + 2 t - 1)² ≤ 1`!
    have hp_le : 4 * t ^ 2 + 2 * t - 1 ≤ 1 := by nlinarith
    have hp_ge : -1 ≤ 4 * t ^ 2 + 2 * t - 1 := by nlinarith
    have hsq_le : (4 * t ^ 2 + 2 * t - 1) ^ 2 ≤ 1 := by nlinarith
    have hval0 : fig3QueensSlice 1 (9 * Real.pi / 5) = 120 := by
      rw [htrig_unit, hdiff0, Real.cos_pi]
      norm_num
    rw [hval0, htrig_unit]
    linarith

/-- **Amplitude Annealing Escapes the Spurious Local Minimum (`Figure 3` main plot,
`main.tex:33, 148–155, 164`)**: for every annealed amplitude `a₅ ∈ (0, 1/10]` and every phase
`θ₅ ∈ (4π/5, 9π/5)` (in particular at the Figure 3 initial state `θ₅ = 7π/5` and across the unit
barrier `θ₅ = 8π/5`), `fig3QueensSlice a₅` is differentiable at `θ₅` with strictly positive
derivative `deriv (fig3QueensSlice a₅) θ₅ > 0`, so negative-gradient descent
`- d\widetilde{H_Q}/dθ₅ < 0` has zero spurious local minima on `(4π/5, 9π/5)` and drives `θ₅`
strictly toward the global minimum `θ₅ = 4π/5`. -/
theorem fig3QueensSlice_annealed_deriv_pos {a₅ θ₅ : ℝ} (ha_pos : 0 < a₅) (ha_le : a₅ ≤ 1 / 10)
    (hθ_gt : 4 * Real.pi / 5 < θ₅) (hθ_lt : θ₅ < 9 * Real.pi / 5) :
    ∃ d : ℝ, HasDerivAt (fig3QueensSlice a₅) d θ₅ ∧ 0 < d := by
  set δ : ℝ := θ₅ - 4 * Real.pi / 5
  have hsin_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [δ]; linarith) (by dsimp [δ]; linarith)
  let dVal : ℝ :=
    10 *
      (((1 + a₅ ^ 2 + a₅ ^ 4 + a₅ ^ 6) * a₅) * Real.sin δ +
        2 * ((1 + a₅ ^ 2 + a₅ ^ 4) * a₅ ^ 2) * Real.sin (2 * δ) +
        3 * ((1 + a₅ ^ 2) * a₅ ^ 3) * Real.sin (3 * δ) +
        4 * a₅ ^ 4 * Real.sin (4 * δ))
  have hderiv : HasDerivAt (fig3QueensSlice a₅) dVal θ₅ := by
    have hfun : fig3QueensSlice a₅ = fun θ ↦
        25 * (∑ m ∈ Finset.range 5, a₅ ^ (2 * m)) -
          5 * cfhPairKernel 5 (complexOscillator a₅ θ)
            ((1 : ℂ) * SimpleGraph.discretePhase (2 : Fin 5)) := by
      ext θ
      rw [one_mul, fig3QueensSlice_closed_form]
    rw [hfun]
    have hd := (hasDerivAt_cfhPairKernel_oscillator_scaled_cos a₅ 1 θ₅ (2 : Fin 5)).const_mul 5
    have h4 : 2 * Real.pi * ((2 : Fin 5).val : ℝ) / 5 = 4 * Real.pi / 5 := by
      change 2 * Real.pi * ((2 : ℕ) : ℝ) / 5 = 4 * Real.pi / 5; ring
    convert (hasDerivAt_const θ₅ (25 * ∑ m ∈ Finset.range 5, a₅ ^ (2 * m))).sub hd using 1
    rw [mul_one, h4]
    dsimp only [dVal, δ]
    ring
  refine ⟨dVal, hderiv, ?_⟩
  have hs2 : -2 * Real.sin δ ≤ Real.sin (2 * δ) := by
    rw [Real.sin_two_mul]
    nlinarith [Real.neg_one_le_cos δ]
  have hs3 : -3 * Real.sin δ ≤ Real.sin (3 * δ) := by
    rw [Real.sin_three_mul]
    nlinarith [Real.sin_sq_le_one δ]
  have hs4 : -4 * Real.sin δ ≤ Real.sin (4 * δ) := by
    have h4 : (4 * δ : ℝ) = 2 * (2 * δ) := by ring
    rw [h4, Real.sin_two_mul, Real.sin_two_mul]
    have hc1 : |Real.cos δ| ≤ 1 := Real.abs_cos_le_one δ
    have hc2' : |Real.cos (2 * δ)| ≤ 1 := Real.abs_cos_le_one (2 * δ)
    have hprod : -1 ≤ Real.cos δ * Real.cos (2 * δ) := by
      have habs : |Real.cos δ * Real.cos (2 * δ)| ≤ 1 := by
        rw [abs_mul]
        nlinarith [abs_nonneg (Real.cos δ), abs_nonneg (Real.cos (2 * δ))]
      exact (abs_le.mp habs).1
    nlinarith
  have ha2_nonneg : 0 ≤ (1 + a₅ ^ 2 + a₅ ^ 4) * a₅ ^ 2 := by positivity
  have ha3_nonneg : 0 ≤ (1 + a₅ ^ 2) * a₅ ^ 3 := by positivity
  have ha4_nonneg : 0 ≤ a₅ ^ 4 := by positivity
  have h1_ge : a₅ ≤ (1 + a₅ ^ 2 + a₅ ^ 4 + a₅ ^ 6) * a₅ := by
    have hpos_pows : 0 ≤ a₅ ^ 2 + a₅ ^ 4 + a₅ ^ 6 := by positivity
    nlinarith [hpos_pows]
  have hp2 : a₅ ^ 2 ≤ (1 / 100 : ℝ) := by nlinarith
  have hp3 : a₅ ^ 3 ≤ (1 / 100 : ℝ) * a₅ := by nlinarith [hp2]
  have hp4 : a₅ ^ 4 ≤ (1 / 10000 : ℝ) := by nlinarith [hp2]
  have ha2_le : (1 + a₅ ^ 2 + a₅ ^ 4) * a₅ ^ 2 ≤ (102 / 1000 : ℝ) * a₅ := by
    have hp1 : a₅ ^ 2 ≤ (1 / 10 : ℝ) * a₅ := by nlinarith
    nlinarith
  have ha3_le : (1 + a₅ ^ 2) * a₅ ^ 3 ≤ (11 / 1000 : ℝ) * a₅ := by nlinarith
  have ha4_le : a₅ ^ 4 ≤ (1 / 1000 : ℝ) * a₅ := by
    have hp3' : a₅ ^ 3 ≤ (1 / 1000 : ℝ) := by nlinarith [hp2]
    nlinarith
  dsimp only [dVal]
  have h2_term : -4 * ((102 / 1000 : ℝ) * a₅) * Real.sin δ ≤
      2 * ((1 + a₅ ^ 2 + a₅ ^ 4) * a₅ ^ 2) * Real.sin (2 * δ) := by nlinarith
  have h3_term : -9 * ((11 / 1000 : ℝ) * a₅) * Real.sin δ ≤
      3 * ((1 + a₅ ^ 2) * a₅ ^ 3) * Real.sin (3 * δ) := by nlinarith
  have h4_term : -16 * ((1 / 1000 : ℝ) * a₅) * Real.sin δ ≤ 4 * a₅ ^ 4 * Real.sin (4 * δ) := by
    nlinarith
  have hlead : a₅ * Real.sin δ ≤ ((1 + a₅ ^ 2 + a₅ ^ 4 + a₅ ^ 6) * a₅) * Real.sin δ :=
    mul_le_mul_of_nonneg_right h1_ge hsin_pos.le
  have hpos_prod : 0 < a₅ * Real.sin δ := mul_pos ha_pos hsin_pos
  linarith

/-- **Uniform-Row Five-Amplitude Annealing Escape (`Figure 3`, `main.tex:148–155`)**:
for any simultaneous five-amplitude vector `a : Fin 5 → ℝ` with equal positive row-`1..4`
amplitudes `a 0 = a 1 = a 2 = a 3 = a₀ > 0`, `a 4 > 0`, and effective annealed product
`a₀ * a 4 ≤ 1 / 10`, `fig3QueensSliceFull a` has a strictly positive phase derivative across all of
`(4π/5, 9π/5)`. -/
theorem fig3QueensSliceFull_uniform_annealed_deriv_pos {a : Fin 5 → ℝ} {a₀ θ₅ : ℝ}
    (h0 : a 0 = a₀) (h1 : a 1 = a₀) (h2 : a 2 = a₀) (h3 : a 3 = a₀)
    (ha₀_pos : 0 < a₀) (ha₄_pos : 0 < a 4) (hprod : a₀ * a 4 ≤ 1 / 10)
    (hθ_gt : 4 * Real.pi / 5 < θ₅) (hθ_lt : θ₅ < 9 * Real.pi / 5) :
    ∃ d : ℝ, HasDerivAt (fig3QueensSliceFull a) d θ₅ ∧ 0 < d := by
  obtain ⟨d, hd, hpos⟩ :=
    fig3QueensSlice_annealed_deriv_pos (mul_pos ha₀_pos ha₄_pos) hprod hθ_gt hθ_lt
  refine ⟨d, ?_, hpos⟩
  have hfun : fig3QueensSliceFull a = fun θ ↦ fig3LowConst a + fig3QueensSlice (a₀ * a 4) θ := by
    ext θ
    rw [fig3QueensSliceFull_uniform_eq a h0 h1 h2 h3 θ, fig3QueensSlice_closed_form (a₀ * a 4) θ]
  rw [hfun]
  exact ((hasDerivAt_const θ₅ (fig3LowConst a)).add hd).congr_deriv (zero_add d)

private lemma fig3QueensSliceFull_hasDerivAt_poly (a : Fin 5 → ℝ) (θ : ℝ) :
    HasDerivAt (fig3QueensSliceFull a)
      (Real.sin θ * fig3A a (Real.cos θ) + fig3B a (Real.cos θ)) θ := by
  have hfun : fig3QueensSliceFull a = fun t ↦ fig3LowConst a + fig3Row4Terms a t := by
    ext t; exact fig3QueensSliceFull_eq_const_add_row4 a t
  rw [hfun]
  exact ((hasDerivAt_const θ (fig3LowConst a)).add
    (hasDerivAt_fig3_row4_poly a θ)).congr_deriv (zero_add _)

private lemma fig3_profile_deriv_pos {a : Fin 5 → ℝ} (n0 n1 n2 n3 : ℤ) {θ₅ : ℝ}
    (ha_nn : ∀ i, 0 ≤ a i) (ha_le : ∀ i, a i ≤ 1) (ha4 : a 4 ≤ 3 / 5)
    (hn0 : a 4 * a 0 = (n0 : ℝ) / 200) (hn1 : a 4 * a 1 = (n1 : ℝ) / 200)
    (hn2 : a 4 * a 2 = (n2 : ℝ) / 200) (hn3 : a 4 * a 3 = (n3 : ℝ) / 200)
    (hchk : fig3CheckZ n0 n1 n2 n3 = true)
    (hθ_lo : 6 * Real.pi / 5 ≤ θ₅) (hθ_hi : θ₅ ≤ 3 * Real.pi / 2) :
    ∃ d : ℝ, HasDerivAt (fig3QueensSliceFull a) d θ₅ ∧ 0 < d := by
  refine ⟨Real.sin θ₅ * fig3A a (Real.cos θ₅) + fig3B a (Real.cos θ₅),
    fig3QueensSliceFull_hasDerivAt_poly a θ₅, ?_⟩
  obtain ⟨_, hcos4_eq, hX_lo, hX_hi, hY_lo, hY_hi, hY2_lo, hY2_hi⟩ := cos_two_pi_div_five_bounds
  set X := Real.cos (2 * Real.pi / 5)
  set Y := Real.sin (2 * Real.pi / 5)
  set Y2 := Real.sin (4 * Real.pi / 5)
  have hcos_le0 : Real.cos θ₅ ≤ 0 := by
    have hle : Real.cos (2 * Real.pi - θ₅) ≤ Real.cos (Real.pi / 2) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        (by linarith)
    rw [Real.cos_two_pi_sub, Real.cos_pi_div_two] at hle
    exact hle
  have hcos_ge : -X - 1 / 2 ≤ Real.cos θ₅ := by
    have hle : Real.cos (4 * Real.pi / 5) ≤ Real.cos (2 * Real.pi - θ₅) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        (by linarith)
    rw [Real.cos_two_pi_sub, hcos4_eq] at hle
    exact hle
  have hsin_le : Real.sin θ₅ ≤ -Y2 := by
    set φ : ℝ := 3 * Real.pi / 2 - θ₅
    have hle : Real.cos (3 * Real.pi / 10) ≤ Real.cos φ :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
        (by dsimp [φ]; linarith)
    have h1 : Real.cos φ = -Real.sin θ₅ := by
      rw [show φ = Real.pi / 2 - (θ₅ - Real.pi) by dsimp [φ]; ring,
        Real.cos_pi_div_two_sub, Real.sin_sub_pi]
    have h2 : Real.cos (3 * Real.pi / 10) = Y2 := by
      rw [show (3 * Real.pi / 10 : ℝ) = Real.pi / 2 - Real.pi / 5 by ring,
        Real.cos_pi_div_two_sub, show Y2 = Real.sin (4 * Real.pi / 5) from rfl,
        show (4 * Real.pi / 5 : ℝ) = Real.pi - Real.pi / 5 by ring, Real.sin_pi_sub]
    linarith
  set u : ℝ := -Real.cos θ₅
  have hu_nn : 0 ≤ u := by dsimp [u]; linarith
  have hu_le : u ≤ 81 / 100 := by dsimp [u]; linarith
  have hcos_eq : Real.cos θ₅ = -u := by dsimp [u]; ring
  rw [hcos_eq]
  have hsin_lt : Real.sin θ₅ ≤ -(5876 / 10000 : ℝ) := by linarith
  obtain ⟨hA0, hQ0⟩ := fig3_A0_Q0_bounds n0 n1 n2 n3 hn0 hn1 hn2 hn3 hchk hu_nn hu_le
  obtain ⟨hAX, hBY, hBY2⟩ := fig3_err_bounds_of_le_three_fifths ha_nn ha_le ha4
    (by linarith : -1 ≤ -u) (by linarith : -u ≤ 0)
  have hA_split :
      fig3A a (-u) = fig3AVal (3090 / 10000) a (-u) + (X - 3090 / 10000) * fig3AX a (-u) :=
    fig3A_split a (-u)
  have hB_split :
      fig3B a (-u) = fig3BVal (9510 / 10000) (5876 / 10000) a (-u) +
        (Y - 9510 / 10000) * fig3BY a (-u) + (Y2 - 5876 / 10000) * fig3BY2 a (-u) :=
    fig3B_split a (-u)
  have hdX0 : 0 ≤ X - 3090 / 10000 := by linarith only [hX_lo]
  have hdX1 : X - 3090 / 10000 ≤ 1 / 10000 := by linarith only [hX_hi]
  have hdY0 : 0 ≤ Y - 9510 / 10000 := by linarith only [hY_lo]
  have hdY1 : Y - 9510 / 10000 ≤ 1 / 10000 := by linarith only [hY_hi]
  have hdY20 : 0 ≤ Y2 - 5876 / 10000 := by linarith only [hY2_lo]
  have hdY21 : Y2 - 5876 / 10000 ≤ 3 / 10000 := by linarith only [hY2_hi]
  have hAX_mul : -25 / 1000 ≤ (X - 3090 / 10000) * fig3AX a (-u) ∧
      (X - 3090 / 10000) * fig3AX a (-u) ≤ 25 / 1000 :=
    ⟨by nlinarith only [hdX0, hdX1, hAX.1, hAX.2],
     by nlinarith only [hdX0, hdX1, hAX.1, hAX.2]⟩
  have hBY_mul : -10 / 1000 ≤ (Y - 9510 / 10000) * fig3BY a (-u) ∧
      (Y - 9510 / 10000) * fig3BY a (-u) ≤ 10 / 1000 :=
    ⟨by nlinarith only [hdY0, hdY1, hBY.1, hBY.2],
     by nlinarith only [hdY0, hdY1, hBY.1, hBY.2]⟩
  have hBY2_mul : -30 / 1000 ≤ (Y2 - 5876 / 10000) * fig3BY2 a (-u) ∧
      (Y2 - 5876 / 10000) * fig3BY2 a (-u) ≤ 30 / 1000 :=
    ⟨by nlinarith only [hdY20, hdY21, hBY2.1, hBY2.2],
     by nlinarith only [hdY20, hdY21, hBY2.1, hBY2.2]⟩
  have hA_neg : fig3A a (-u) ≤ 0 := by linarith only [hA_split, hA0, hAX_mul.2]
  have hQ_pos : 0 < -(5876 / 10000 : ℝ) * fig3A a (-u) + fig3B a (-u) := by
    linarith only [hA_split, hB_split, hQ0, hAX_mul.1, hAX_mul.2, hBY_mul.1, hBY2_mul.1]
  nlinarith only [hsin_lt, hA_neg, hQ_pos]

/-- **Figure 3 Simultaneous Five-Amplitude Local-Minimum Escape (`Figure 3` main plot,
`main.tex:148–155`)**: for each of the three exact Figure 3 five-amplitude annealing profiles
(`fig3BlueAmps`, `fig3OrangeAmps`, `fig3GreenAmps`) and every phase `θ₅ ∈ [6π/5, 3π/2]` (covering
the Figure 3 initial point `θ₅ = 7π/5` and the unit-amplitude spurious valley around `1.38π`),
`fig3QueensSliceFull a` is differentiable at `θ₅` with strictly positive derivative, eliminating
the excited-state trap and driving gradient descent toward the global minimum. -/
theorem fig3QueensSliceFull_fig3_annealed_deriv_pos {a : Fin 5 → ℝ}
    (ha : a = fig3BlueAmps ∨ a = fig3OrangeAmps ∨ a = fig3GreenAmps)
    {θ₅ : ℝ} (hθ_lo : 6 * Real.pi / 5 ≤ θ₅) (hθ_hi : θ₅ ≤ 3 * Real.pi / 2) :
    ∃ d : ℝ, HasDerivAt (fig3QueensSliceFull a) d θ₅ ∧ 0 < d := by
  rcases ha with rfl | rfl | rfl
  · exact fig3_profile_deriv_pos 80 40 72 32
      (fun i ↦ by fin_cases i <;> norm_num [fig3BlueAmps])
      (fun i ↦ by fin_cases i <;> norm_num [fig3BlueAmps])
      (by norm_num [fig3BlueAmps]) (by norm_num [fig3BlueAmps]) (by norm_num [fig3BlueAmps])
      (by norm_num [fig3BlueAmps]) (by norm_num [fig3BlueAmps]) (by decide) hθ_lo hθ_hi
  · exact fig3_profile_deriv_pos 110 77 99 44
      (fun i ↦ by fin_cases i <;> norm_num [fig3OrangeAmps])
      (fun i ↦ by fin_cases i <;> norm_num [fig3OrangeAmps])
      (by norm_num [fig3OrangeAmps]) (by norm_num [fig3OrangeAmps]) (by norm_num [fig3OrangeAmps])
      (by norm_num [fig3OrangeAmps]) (by norm_num [fig3OrangeAmps]) (by decide) hθ_lo hθ_hi
  · exact fig3_profile_deriv_pos 120 90 114 54
      (fun i ↦ by fin_cases i <;> norm_num [fig3GreenAmps])
      (fun i ↦ by fin_cases i <;> norm_num [fig3GreenAmps])
      (by norm_num [fig3GreenAmps]) (by norm_num [fig3GreenAmps]) (by norm_num [fig3GreenAmps])
      (by norm_num [fig3GreenAmps]) (by norm_num [fig3GreenAmps]) (by decide) hθ_lo hθ_hi

/-! ### 4. Multi-Oscillator Base-`p` Phase Encoding & Scaling (`main.tex:160`) -/

/-- **Floor-Logarithm Counterexample on `⌊log_p N⌋` (`main.tex:160`)**: whenever
`p ≥ 2` and `N` is not an exact power of `p` (`p ^ Nat.log p N < N`, e.g. `p = 2, N = 3` or
`p = 3, N = 5`), `⌊log_p N⌋` `p`-phase oscillators cannot injectively encode `N` states. -/
theorem not_exists_injective_phase_encoding_floor_log {p N : ℕ}
    (hstrict : p ^ Nat.log p N < N) :
    ¬ ∃ f : Fin N → (Fin (Nat.log p N) → Fin p), Function.Injective f := by
  rintro ⟨f, hf⟩
  have hle : Fintype.card (Fin N) ≤ Fintype.card (Fin (Nat.log p N) → Fin p) :=
    Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Fintype.card_fun] at hle
  omega

/-- Concrete non-vacuity witness for `not_exists_injective_phase_encoding_floor_log` on `p = 3`
phases and `N = 5` states (`⌊log_3 5⌋ = 1` oscillator has `3 < 5` states). -/
theorem phase_encoding_floor_log_counterexample_three_five :
    Nat.log 3 5 = 1 ∧ ¬ ∃ f : Fin 5 → (Fin (Nat.log 3 5) → Fin 3), Function.Injective f := by
  have hlog : Nat.log 3 5 = 1 := by decide
  exact ⟨hlog, not_exists_injective_phase_encoding_floor_log (by rw [hlog]; decide)⟩

/-- **Sharp Base-`p` Multi-Oscillator Encoding Theorem (`main.tex:160` repaired via `⌈log_p N⌉`)**:
for `p ≥ 2` resolvable discrete phases per oscillator and `N ≥ 1` states per variable:
1. An injective encoding `Fin N → (Fin k → Fin p)` into `k` oscillators exists if and only if
   `Nat.clog p N ≤ k` (agreeing with `Nat.log p N` whenever `N = p ^ m`).
2. For all `p ≥ 2` and `N ≥ 3`, the total CFH oscillator count `N * Nat.clog p N` for `N`
   `N`-state variables is strictly smaller than the `N²` Ising spin count. -/
theorem phase_encoding_clog_iff_and_scaling {p N k : ℕ} (hp : 2 ≤ p) :
    ((∃ f : Fin N → (Fin k → Fin p), Function.Injective f) ↔ Nat.clog p N ≤ k) ∧
      (3 ≤ N → N * Nat.clog p N < N ^ 2) := by
  refine ⟨?_, fun hN3 ↦ ?_⟩
  · rw [Nat.clog_le_iff_le_pow (by omega : 1 < p)]
    refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun hle ↦ ?_⟩
    · have hcard := Fintype.card_le_of_injective f hf
      simpa only [Fintype.card_fin, Fintype.card_fun] using hcard
    · have hcard : Fintype.card (Fin N) ≤ Fintype.card (Fin k → Fin p) := by
        simpa only [Fintype.card_fin, Fintype.card_fun] using hle
      exact Function.Embedding.nonempty_of_card_le hcard |>.elim fun e ↦ ⟨e, e.injective⟩
  · -- Show `Nat.clog p N < N` for `p ≥ 2` and `N ≥ 3`, because `N ≤ 2 ^ (N - 1) ≤ p ^ (N - 1)`.
    have hpow2 : ∀ m : ℕ, 3 ≤ m → m ≤ 2 ^ (m - 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
        have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
        rw [hsub, pow_succ]
        omega
    have hle_pow : N ≤ p ^ (N - 1) :=
      (hpow2 N hN3).trans (Nat.pow_le_pow_left hp (N - 1))
    have hclog_le : Nat.clog p N ≤ N - 1 :=
      (Nat.clog_le_iff_le_pow (by omega : 1 < p)).mpr hle_pow
    have hclog_lt : Nat.clog p N < N := by omega
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_left hclog_lt (by omega)

end Papers.arxiv_2201_10595
