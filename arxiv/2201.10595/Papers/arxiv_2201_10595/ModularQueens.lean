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

/-!
# Modular $N$-Queens, Amplitude Local-Minimum Escape & Multi-Oscillator Base-$p$ Scaling

This module formalizes the modular (doubly periodic) `N`-queens formulations, the Figure 3
amplitude-annealing escape from local minima, and the multi-oscillator base-`p` scaling law from
`arXiv:2201.10595` (`main.tex` lines 131–163, Eq. (8) , Eq. (9) ,
Figure 1 , and Figure 3 ), under standard Lean axioms:

- **Ising Modular `N`-Queens (`H_Q`, `Eq. (8)`, `main.tex:134`)**: defined on `N²` binary spins
  `Fin N × Fin N → ℤˣ`, proving nonnegativity and exact zero-energy equivalence (for any `B > 0`)
  with valid toroidal `N`-queens placements (and hence with `Nat.Coprime N 6` via Pólya's theorem).
- **CFH Modular `N`-Queens (`\widetilde{H_Q}`, `Eq. (9)`, `main.tex:141–142`)**: defined on `N`
  complex oscillators `Fin N → ℂ`, proving exact zero-energy equivalence both on discrete `N`-th
  root phases and on the full continuous unit torus `{ψ : Fin N → ℂ | ∀ k, ‖ψ k‖ = 1}`
  (`cfhModularQueens_unit_zero_iff`), plus the explicit Figure 1(a,c) `N = 5` solution
  `(0, 6π/5, 2π/5, 8π/5, 4π/5)`.
- **Amplitude Escape from Spurious Local Minima (Abstract & Figure 3 ,
  `main.tex:33, 148–155, 164`)**: on the exact Figure 3 slice `θ₁ = 0, θ₂ = 6π/5, θ₃ = 2π/5,
  θ₄ = 8π/5` for `N = 5`, we prove the closed-form identity
  `fig3QueensSlice a₅ θ₅ = 25 ∑_{m < 5} a₅^{2m} - 5 Φ_5(a₅ e^{i θ₅}, e^{i 4π/5})`, prove that unit
  amplitude `a₅ = 1` creates a strict non-global local minimum `IsLocalMin` at `θ₅ = 9π/5` of
  positive energy `120 > 0` (`fig3QueensSlice_unit_spurious_localMin`), and prove that annealing
  `a₅ ∈ (0, 1/10]` makes `d/dθ₅ (fig3QueensSlice a₅ θ₅) > 0` across the entire interval
  `(4π/5, 9π/5)` (including the Figure 3 initial state `θ₅ = 7π/5`), eliminating the local trap and
  driving gradient descent toward the global minimum `θ₅ = 4π/5`
  (`fig3QueensSlice_annealed_deriv_pos`).
- **Base-`p` Multi-Oscillator Phase Scaling (`main.tex:160`)**: proves the Case-1 non-power
  counterexample to literal floor `⌊log_p N⌋` (`Nat.log p N`, e.g. `p = 2, N = 3` and
  `p = 3, N = 5`) and proves the sharp ceiling characterization
  `Nat.clog p N ≤ k ↔ ∃ f : Fin N → (Fin k → Fin p), Function.Injective f`, giving
  `N ⌈log_p N⌉ < N²` oscillators for all `p ≥ 2` and `N ≥ 3`.
-/

public section

open scoped BigOperators ComplexConjugate Topology

namespace Papers.arxiv_2201_10595

open PaperLib

/-! ### 1. Ising Modular `N`-Queens Hamiltonian (`Eq. (8)`, , `main.tex:134`) -/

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
(`Eq. (8)`, , `main.tex:134`). -/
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

/-! ### 2. CFH Modular `N`-Queens Hamiltonian (`Eq. (9)`, , `main.tex:141–142`) -/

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
oscillators (`Eq. (9)`, , `main.tex:141–142`). -/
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

/-- The `1`-dimensional landscape slice of `\widetilde{H_Q}` studied in Figure 3 (,
`main.tex:148–154`): rows `1..4` (`0..3` in `Fin 5`) have unit amplitude and fixed phases
`(0, 6π/5, 2π/5, 8π/5)`, while row `5` (`4` in `Fin 5`) has amplitude `a₅` and phase `θ₅`. -/
noncomputable def fig3QueensSlice (a₅ θ₅ : ℝ) : ℝ :=
  cfhModularQueensHamiltonian 5 fun k : Fin 5 ↦
    if k.val < 4 then SimpleGraph.discretePhase (fig1FiveQueensCol k)
    else complexOscillator a₅ θ₅

private lemma sum_fifth_roots_pow (m : ℕ) (hm : 1 ≤ m) (hm4 : m ≤ 4) :
    (∑ r : Fin 5, (SimpleGraph.discretePhase r) ^ m) = 0 := by
  let ζ : ℂ := SimpleGraph.discretePhase (1 : Fin 5)
  have hζ_pow (r : Fin 5) : SimpleGraph.discretePhase r = ζ ^ r.val := by
    simp only [ζ, SimpleGraph.discretePhase_eq_exp, ← Complex.exp_nat_mul]
    congr 1
    simp only [Fin.val_one, Nat.cast_one, mul_one]
    ring
  have hζ5 : (ζ ^ m) ^ 5 = 1 := by
    calc
      (ζ ^ m) ^ 5 = (ζ ^ 5) ^ m := by ring
      _ = 1 ^ m := by rw [SimpleGraph.discretePhase_pow (by decide : 1 ≤ 5)]
      _ = 1 := one_pow m
  have hζm_ne1 : ζ ^ m ≠ 1 := by
    have hm_fin : SimpleGraph.discretePhase (⟨m, by omega⟩ : Fin 5) = ζ ^ m :=
      hζ_pow ⟨m, by omega⟩
    rw [← hm_fin]
    have h0 : (1 : ℂ) = SimpleGraph.discretePhase (0 : Fin 5) :=
      SimpleGraph.discretePhase_zero.symm
    rw [h0]
    intro heq
    have hinj := SimpleGraph.discretePhase_injective heq
    have hval := congrArg Fin.val hinj
    dsimp at hval
    omega
  have hsum_eq :
      (∑ r : Fin 5, (SimpleGraph.discretePhase r) ^ m) =
        ∑ r ∈ Finset.range 5, (ζ ^ m) ^ r := by
    have h1 : (∑ r : Fin 5, (SimpleGraph.discretePhase r) ^ m) =
        ∑ r : Fin 5, (ζ ^ m) ^ r.val := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hζ_pow r]
      ring
    rw [h1, Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ (ζ ^ m) ^ r) 5]
  rw [hsum_eq]
  have hmul := geom_sum_mul (ζ ^ m) 5
  rw [hζ5, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζm_ne1)

private lemma sum_cfhPairKernel_fifth_roots (z : ℂ) :
    (∑ r : Fin 5, cfhPairKernel 5 z (SimpleGraph.discretePhase r)) =
      5 * ∑ m ∈ Finset.range 5, ‖z‖ ^ (2 * m) := by
  -- Expand `‖∑_{m<5} (z * star ζ_r)^m‖² = Re(∑_{m<5} ∑_{n<5} z^m (star z)^n (star ζ_r)^m ζ_r^n)`.
  have hnorm_expand (w : ℂ) :
      cfhPairKernel 5 z w =
        (∑ m ∈ Finset.range 5, ∑ n ∈ Finset.range 5,
          z ^ m * star (z ^ n) * (star w) ^ m * w ^ n).re := by
    rw [cfhPairKernel_eq_norm_geom_sum_sq]
    have hsq :
        (‖∑ m ∈ Finset.range 5, (z * star w) ^ m‖ ^ 2 : ℝ) =
          ((∑ m ∈ Finset.range 5, (z * star w) ^ m) *
            star (∑ n ∈ Finset.range 5, (z * star w) ^ n)).re := by
      set S : ℂ := ∑ m ∈ Finset.range 5, (z * star w) ^ m
      rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hsq, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [star_pow, star_mul', star_star, mul_pow]
    ring
  have hpoint (r : Fin 5) :
      cfhPairKernel 5 z (SimpleGraph.discretePhase r) =
        (∑ m ∈ Finset.range 5, ∑ n ∈ Finset.range 5,
          z ^ m * star (z ^ n) *
            (star (SimpleGraph.discretePhase r)) ^ m * (SimpleGraph.discretePhase r) ^ n).re :=
    hnorm_expand _
  simp_rw [hpoint, ← Complex.re_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 1
    arg 2
    ext m
    rw [Finset.sum_comm]
  -- Off-diagonal `m ≠ n` sums over `r : Fin 5` vanish!
  have hinner (m n : ℕ) (hm : m ∈ Finset.range 5) (hn : n ∈ Finset.range 5) :
      (∑ r : Fin 5,
        z ^ m * star (z ^ n) *
          (star (SimpleGraph.discretePhase r)) ^ m * (SimpleGraph.discretePhase r) ^ n) =
        if m = n then 5 * ((‖z‖ ^ (2 * m) : ℝ) : ℂ) else 0 := by
    have hm5 : m < 5 := Finset.mem_range.mp hm
    have hn5 : n < 5 := Finset.mem_range.mp hn
    by_cases hmn : m = n
    · subst hmn
      simp only [ite_true]
      have hunit_r (r : Fin 5) :
          (star (SimpleGraph.discretePhase r)) ^ m * (SimpleGraph.discretePhase r) ^ m = 1 := by
        rw [← mul_pow, mul_comm, ← starRingEnd_apply, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, SimpleGraph.norm_discretePhase, one_pow, Complex.ofReal_one,
          one_pow]
      have hz_norm : z ^ m * star (z ^ m) = ((‖z‖ ^ (2 * m) : ℝ) : ℂ) := by
        rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul,
          mul_comm 2 m]
      have hterm (r : Fin 5) :
          z ^ m * star (z ^ m) *
              (star (SimpleGraph.discretePhase r)) ^ m * (SimpleGraph.discretePhase r) ^ m =
            ((‖z‖ ^ (2 * m) : ℝ) : ℂ) := by
        calc
          z ^ m * star (z ^ m) *
              (star (SimpleGraph.discretePhase r)) ^ m * (SimpleGraph.discretePhase r) ^ m =
            (z ^ m * star (z ^ m)) *
              ((star (SimpleGraph.discretePhase r)) ^ m * (SimpleGraph.discretePhase r) ^ m) := by
            ring
          _ = ((‖z‖ ^ (2 * m) : ℝ) : ℂ) := by rw [hunit_r, mul_one, hz_norm]
      simp_rw [hterm]
      simp
    · simp only [hmn, ite_false]
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · -- `m < n`: `(star ζ_r)^m * ζ_r^n = ζ_r^{n - m}` since `star ζ_r * ζ_r = 1`.
        have hdiff (r : Fin 5) :
            (star (SimpleGraph.discretePhase r)) ^ m * (SimpleGraph.discretePhase r) ^ n =
              (SimpleGraph.discretePhase r) ^ (n - m) := by
          have hn_eq : n = m + (n - m) := (Nat.add_sub_of_le hlt.le).symm
          conv_lhs => rw [hn_eq, pow_add]
          have h1 :
              (star (SimpleGraph.discretePhase r)) ^ m * (SimpleGraph.discretePhase r) ^ m = 1 := by
            rw [← mul_pow, mul_comm, ← starRingEnd_apply, Complex.mul_conj,
              Complex.normSq_eq_norm_sq, SimpleGraph.norm_discretePhase, one_pow,
              Complex.ofReal_one, one_pow]
          calc
            (star (SimpleGraph.discretePhase r)) ^ m *
                ((SimpleGraph.discretePhase r) ^ m * (SimpleGraph.discretePhase r) ^ (n - m)) =
              ((star (SimpleGraph.discretePhase r)) ^ m * (SimpleGraph.discretePhase r) ^ m) *
                (SimpleGraph.discretePhase r) ^ (n - m) := by ring
            _ = (SimpleGraph.discretePhase r) ^ (n - m) := by rw [h1, one_mul]
        simp_rw [mul_assoc (z ^ m * star (z ^ n)), hdiff, ← Finset.mul_sum]
        rw [sum_fifth_roots_pow (n - m) (by omega) (by omega), mul_zero]
      · -- `n < m`: `(star ζ_r)^m * ζ_r^n = star (ζ_r^{m - n})`.
        have hdiff (r : Fin 5) :
            (star (SimpleGraph.discretePhase r)) ^ m * (SimpleGraph.discretePhase r) ^ n =
              star ((SimpleGraph.discretePhase r) ^ (m - n)) := by
          have hm_eq : m = n + (m - n) := (Nat.add_sub_of_le hgt.le).symm
          conv_lhs => rw [hm_eq, pow_add]
          have h1 :
              (star (SimpleGraph.discretePhase r)) ^ n * (SimpleGraph.discretePhase r) ^ n = 1 := by
            rw [← mul_pow, mul_comm, ← starRingEnd_apply, Complex.mul_conj,
              Complex.normSq_eq_norm_sq, SimpleGraph.norm_discretePhase, one_pow,
              Complex.ofReal_one, one_pow]
          rw [star_pow]
          calc
            ((star (SimpleGraph.discretePhase r)) ^ n *
                (star (SimpleGraph.discretePhase r)) ^ (m - n)) *
                (SimpleGraph.discretePhase r) ^ n =
              ((star (SimpleGraph.discretePhase r)) ^ n * (SimpleGraph.discretePhase r) ^ n) *
                (star (SimpleGraph.discretePhase r)) ^ (m - n) := by ring
            _ = (star (SimpleGraph.discretePhase r)) ^ (m - n) := by rw [h1, one_mul]
        simp_rw [mul_assoc (z ^ m * star (z ^ n)), hdiff, ← Finset.mul_sum, ← star_sum]
        rw [sum_fifth_roots_pow (m - n) (by omega) (by omega), star_zero, mul_zero]
  have hsum2 :
      (∑ m ∈ Finset.range 5, ∑ n ∈ Finset.range 5,
        ∑ r : Fin 5,
          z ^ m * star (z ^ n) *
            (star (SimpleGraph.discretePhase r)) ^ m * (SimpleGraph.discretePhase r) ^ n) =
        ∑ m ∈ Finset.range 5, 5 * ((‖z‖ ^ (2 * m) : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.sum_congr rfl fun n hn ↦ hinner m n hm hn]
    simp [hm]
  rw [hsum2, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h5 : (5 : ℂ) = ((5 : ℝ) : ℂ) := by norm_num
  rw [h5, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Closed-Form Identity for the Figure 3 Landscape Slice (, `main.tex:148–154`)**:
for all amplitudes `a₅ ∈ ℝ` and phases `θ₅ ∈ ℝ`,
`fig3QueensSlice a₅ θ₅ = 25 ∑_{m < 5} a₅^{2m} - 5 Φ_5(complexOscillator a₅ θ₅, exp(i 4π/5))`. -/
theorem fig3QueensSlice_closed_form (a₅ θ₅ : ℝ) :
    fig3QueensSlice a₅ θ₅ =
      25 * (∑ m ∈ Finset.range 5, a₅ ^ (2 * m)) -
        5 * cfhPairKernel 5 (complexOscillator a₅ θ₅) (SimpleGraph.discretePhase (2 : Fin 5)) := by
  set z : ℂ := complexOscillator a₅ θ₅
  set ψ : Fin 5 → ℂ := fun k ↦
    if k.val < 4 then SimpleGraph.discretePhase (fig1FiveQueensCol k) else z
  have hψ0 : ψ 0 = SimpleGraph.discretePhase (0 : Fin 5) := rfl
  have hψ1 : ψ 1 = SimpleGraph.discretePhase (3 : Fin 5) := rfl
  have hψ2 : ψ 2 = SimpleGraph.discretePhase (1 : Fin 5) := rfl
  have hψ3 : ψ 3 = SimpleGraph.discretePhase (4 : Fin 5) := rfl
  have hψ4 : ψ 4 = z := rfl
  -- Pairs among rows `0..3` coincide with `fig1FiveQueensCol`, hence vanish identically!
  have hcol_low {j k : Fin 5} (hjk : j < k) (hk4 : k.val < 4) :
      cfhPairKernel 5 (ψ k) (ψ j) = 0 := by
    have hj4 : j.val < 4 := lt_trans hjk hk4
    have hpsi_k : ψ k = SimpleGraph.discretePhase (fig1FiveQueensCol k) := by simp [ψ, hk4]
    have hpsi_j : ψ j = SimpleGraph.discretePhase (fig1FiveQueensCol j) := by simp [ψ, hj4]
    rw [hpsi_k, hpsi_j,
      SimpleGraph.complexFejerKernel_eq_zero_iff_of_norm_eq_one (by decide : 1 ≤ 5)
        (SimpleGraph.norm_discretePhase _)]
    refine ⟨by rw [SimpleGraph.discretePhase_pow (by decide),
      SimpleGraph.discretePhase_pow (by decide)], fun h ↦ ?_⟩
    exact (Combinatorics.isFinModularQueensPlacement_iff.mp fig1FiveQueens_cfh_zero.1 k j
      (ne_of_gt hjk)).1 (SimpleGraph.discretePhase_injective h)
  have hdiag_low {j k : Fin 5} (hkj : k ≠ j) (hj4 : j.val < 4) (hk4 : k.val < 4) :
      cfhPairKernel 5 (ψ k * queensDiagShift 5 k j) (ψ j) +
        cfhPairKernel 5 (ψ k) (ψ j * queensDiagShift 5 k j) = 0 := by
    -- Extract from `fig1FiveQueens_cfh_zero.2`!
    have hzero := fig1FiveQueens_cfh_zero.2
    unfold cfhModularQueensHamiltonian at hzero
    dsimp only at hzero
    have hs1_nn :
        0 ≤ ∑ j' : Fin 5, ∑ k' : Fin 5 with j' < k',
          cfhPairKernel 5 (SimpleGraph.discretePhase (fig1FiveQueensCol k'))
            (SimpleGraph.discretePhase (fig1FiveQueensCol j')) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ cfhPairKernel_nonneg 5 _ _
    have hs2_nn :
        0 ≤ ∑ j' : Fin 5, ∑ k' ∈ Finset.univ.erase j',
          (cfhPairKernel 5
              (SimpleGraph.discretePhase (fig1FiveQueensCol k') * queensDiagShift 5 k' j')
              (SimpleGraph.discretePhase (fig1FiveQueensCol j')) +
            cfhPairKernel 5 (SimpleGraph.discretePhase (fig1FiveQueensCol k'))
              (SimpleGraph.discretePhase (fig1FiveQueensCol j') * queensDiagShift 5 k' j')) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        add_nonneg (cfhPairKernel_nonneg 5 _ _) (cfhPairKernel_nonneg 5 _ _)
    have hs2 :
        (∑ j' : Fin 5, ∑ k' ∈ Finset.univ.erase j',
          (cfhPairKernel 5
              (SimpleGraph.discretePhase (fig1FiveQueensCol k') * queensDiagShift 5 k' j')
              (SimpleGraph.discretePhase (fig1FiveQueensCol j')) +
            cfhPairKernel 5 (SimpleGraph.discretePhase (fig1FiveQueensCol k'))
              (SimpleGraph.discretePhase (fig1FiveQueensCol j') * queensDiagShift 5 k' j'))) =
          0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      add_nonneg (cfhPairKernel_nonneg 5 _ _) (cfhPairKernel_nonneg 5 _ _))] at hs2
    have hj_eq := hs2 j (Finset.mem_univ j)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
      add_nonneg (cfhPairKernel_nonneg 5 _ _) (cfhPairKernel_nonneg 5 _ _))] at hj_eq
    have hkj_eq := hj_eq k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
    simpa only [ψ, hj4, hk4, ite_true] using hkj_eq
  -- Shift helper: `Φ_5(z * shift, w) = Φ_5(z, w * shift_inv)` via `U(1)` gauge invariance!
  have hshift_swap (k j : Fin 5) (a b : ℂ) :
      cfhPairKernel 5 (a * queensDiagShift 5 k j) b =
        cfhPairKernel 5 a (b * queensDiagShift 5 j k) := by
    have hα : ‖queensDiagShift 5 j k‖ = 1 := norm_queensDiagShift 5 j k
    have hinv : queensDiagShift 5 j k * queensDiagShift 5 k j = 1 := by
      unfold queensDiagShift
      rw [← Complex.exp_add]
      have h0 :
          2 * Real.pi * Complex.I * (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ) / ((5 : ℕ) : ℂ) +
            2 * Real.pi * Complex.I * (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) / ((5 : ℕ) : ℂ) =
              0 := by
        push_cast
        ring
      rw [h0, Complex.exp_zero]
    rw [← cfhPairKernel_mul_left_of_norm_eq_one 5 hα (a * queensDiagShift 5 k j) b]
    have h1 : queensDiagShift 5 j k * (a * queensDiagShift 5 k j) = a := by
      calc
        queensDiagShift 5 j k * (a * queensDiagShift 5 k j) =
            a * (queensDiagShift 5 j k * queensDiagShift 5 k j) := by ring
        _ = a := by rw [hinv, mul_one]
    have h2 : queensDiagShift 5 j k * b = b * queensDiagShift 5 j k := mul_comm _ _
    rw [h1, h2]
  have hphase_shift (r a b c : Fin 5)
      (hmod : ((r.val : ℤ) + ((a.val : ℤ) - (b.val : ℤ)) : ZMod 5) = (c.val : ZMod 5)) :
      SimpleGraph.discretePhase r * queensDiagShift 5 a b = SimpleGraph.discretePhase c := by
    rw [SimpleGraph.discretePhase_eq_exp, queensDiagShift, SimpleGraph.discretePhase_eq_exp,
      ← Complex.exp_add]
    have hcombine :
        2 * Real.pi * Complex.I * (r.val : ℂ) / ((5 : ℕ) : ℂ) +
            2 * Real.pi * Complex.I * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) / ((5 : ℕ) : ℂ) =
          2 * Real.pi * Complex.I *
            (((r.val : ℤ) + ((a.val : ℤ) - (b.val : ℤ)) : ℤ) : ℂ) / ((5 : ℕ) : ℂ) := by
      push_cast
      ring
    have hc_cast : (c.val : ℂ) = ((c.val : ℤ) : ℂ) := by push_cast; rfl
    rw [hcombine, hc_cast, exp_zmod_eq_iff]
    simpa only [Int.cast_add, Int.cast_sub, Int.cast_natCast] using hmod
  -- Evaluate the 8 shifted targets for `j = 0, 1, 2, 3` against `k = 4`:
  have hd_40 : SimpleGraph.discretePhase (0 : Fin 5) * queensDiagShift 5 4 0 =
      SimpleGraph.discretePhase (4 : Fin 5) :=
    hphase_shift 0 4 0 4 (by decide)
  have hd_41 : SimpleGraph.discretePhase (3 : Fin 5) * queensDiagShift 5 4 1 =
      SimpleGraph.discretePhase (1 : Fin 5) :=
    hphase_shift 3 4 1 1 (by decide)
  have hd_42 : SimpleGraph.discretePhase (1 : Fin 5) * queensDiagShift 5 4 2 =
      SimpleGraph.discretePhase (3 : Fin 5) :=
    hphase_shift 1 4 2 3 (by decide)
  have hd_43 : SimpleGraph.discretePhase (4 : Fin 5) * queensDiagShift 5 4 3 =
      SimpleGraph.discretePhase (0 : Fin 5) :=
    hphase_shift 4 4 3 0 (by decide)
  have hd_04 : SimpleGraph.discretePhase (0 : Fin 5) * queensDiagShift 5 0 4 =
      SimpleGraph.discretePhase (1 : Fin 5) :=
    hphase_shift 0 0 4 1 (by decide)
  have hd_14 : SimpleGraph.discretePhase (3 : Fin 5) * queensDiagShift 5 1 4 =
      SimpleGraph.discretePhase (0 : Fin 5) :=
    hphase_shift 3 1 4 0 (by decide)
  have hd_24 : SimpleGraph.discretePhase (1 : Fin 5) * queensDiagShift 5 2 4 =
      SimpleGraph.discretePhase (4 : Fin 5) :=
    hphase_shift 1 2 4 4 (by decide)
  have hd_34 : SimpleGraph.discretePhase (4 : Fin 5) * queensDiagShift 5 3 4 =
      SimpleGraph.discretePhase (3 : Fin 5) :=
    hphase_shift 4 3 4 3 (by decide)
  have hker_symm (a b : ℂ) : cfhPairKernel 5 a b = cfhPairKernel 5 b a :=
    SimpleGraph.complexFejerKernel_symm 5 a b
  -- Expand the finite `Fin 5` sums and collect the 4 active roots `{0, 1, 3, 4}`!
  have hs1_eval :
      (∑ j : Fin 5, ∑ k : Fin 5 with j < k, cfhPairKernel 5 (ψ k) (ψ j)) =
        cfhPairKernel 5 z (SimpleGraph.discretePhase (0 : Fin 5)) +
          cfhPairKernel 5 z (SimpleGraph.discretePhase (1 : Fin 5)) +
          cfhPairKernel 5 z (SimpleGraph.discretePhase (3 : Fin 5)) +
          cfhPairKernel 5 z (SimpleGraph.discretePhase (4 : Fin 5)) := by
    rw [Fin.sum_univ_five]
    have hf0 : (Finset.univ.filter fun k : Fin 5 ↦ (0 : Fin 5) < k) = {1, 2, 3, 4} := by decide
    have hf1 : (Finset.univ.filter fun k : Fin 5 ↦ (1 : Fin 5) < k) = {2, 3, 4} := by decide
    have hf2 : (Finset.univ.filter fun k : Fin 5 ↦ (2 : Fin 5) < k) = {3, 4} := by decide
    have hf3 : (Finset.univ.filter fun k : Fin 5 ↦ (3 : Fin 5) < k) = {4} := by decide
    have hf4 : (Finset.univ.filter fun k : Fin 5 ↦ (4 : Fin 5) < k) = ∅ := by decide
    rw [hf0, hf1, hf2, hf3, hf4]
    simp only [Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))),
      Finset.sum_singleton, Finset.sum_empty,
      hcol_low (by decide : (0 : Fin 5) < 1) (by decide),
      hcol_low (by decide : (0 : Fin 5) < 2) (by decide),
      hcol_low (by decide : (0 : Fin 5) < 3) (by decide),
      hcol_low (by decide : (1 : Fin 5) < 2) (by decide),
      hcol_low (by decide : (1 : Fin 5) < 3) (by decide),
      hcol_low (by decide : (2 : Fin 5) < 3) (by decide)]
    rw [hψ0, hψ1, hψ2, hψ3, hψ4]
    ring
  have hs2_eval :
      (∑ j : Fin 5, ∑ k ∈ Finset.univ.erase j,
        (cfhPairKernel 5 (ψ k * queensDiagShift 5 k j) (ψ j) +
          cfhPairKernel 5 (ψ k) (ψ j * queensDiagShift 5 k j))) =
        4 * (cfhPairKernel 5 z (SimpleGraph.discretePhase (0 : Fin 5)) +
          cfhPairKernel 5 z (SimpleGraph.discretePhase (1 : Fin 5)) +
          cfhPairKernel 5 z (SimpleGraph.discretePhase (3 : Fin 5)) +
          cfhPairKernel 5 z (SimpleGraph.discretePhase (4 : Fin 5))) := by
    rw [Fin.sum_univ_five]
    have he0 : (Finset.univ.erase (0 : Fin 5)) = {1, 2, 3, 4} := by decide
    have he1 : (Finset.univ.erase (1 : Fin 5)) = {0, 2, 3, 4} := by decide
    have he2 : (Finset.univ.erase (2 : Fin 5)) = {0, 1, 3, 4} := by decide
    have he3 : (Finset.univ.erase (3 : Fin 5)) = {0, 1, 2, 4} := by decide
    have he4 : (Finset.univ.erase (4 : Fin 5)) = {0, 1, 2, 3} := by decide
    rw [he0, he1, he2, he3, he4]
    simp only [Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({1, 3, 4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({1, 2, 4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({1, 2, 3} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2, 4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2, 3} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3} : Finset (Fin 5))),
      Finset.sum_singleton,
      hdiag_low (by decide : (1 : Fin 5) ≠ 0) (by decide) (by decide),
      hdiag_low (by decide : (2 : Fin 5) ≠ 0) (by decide) (by decide),
      hdiag_low (by decide : (3 : Fin 5) ≠ 0) (by decide) (by decide),
      hdiag_low (by decide : (0 : Fin 5) ≠ 1) (by decide) (by decide),
      hdiag_low (by decide : (2 : Fin 5) ≠ 1) (by decide) (by decide),
      hdiag_low (by decide : (3 : Fin 5) ≠ 1) (by decide) (by decide),
      hdiag_low (by decide : (0 : Fin 5) ≠ 2) (by decide) (by decide),
      hdiag_low (by decide : (1 : Fin 5) ≠ 2) (by decide) (by decide),
      hdiag_low (by decide : (3 : Fin 5) ≠ 2) (by decide) (by decide),
      hdiag_low (by decide : (0 : Fin 5) ≠ 3) (by decide) (by decide),
      hdiag_low (by decide : (1 : Fin 5) ≠ 3) (by decide) (by decide),
      hdiag_low (by decide : (2 : Fin 5) ≠ 3) (by decide) (by decide)]
    rw [hψ0, hψ1, hψ2, hψ3, hψ4]
    rw [hshift_swap 4 0 z (SimpleGraph.discretePhase (0 : Fin 5)),
      hshift_swap 4 1 z (SimpleGraph.discretePhase (3 : Fin 5)),
      hshift_swap 4 2 z (SimpleGraph.discretePhase (1 : Fin 5)),
      hshift_swap 4 3 z (SimpleGraph.discretePhase (4 : Fin 5)),
      ← hshift_swap 4 0 (SimpleGraph.discretePhase (0 : Fin 5)) z,
      ← hshift_swap 4 1 (SimpleGraph.discretePhase (3 : Fin 5)) z,
      ← hshift_swap 4 2 (SimpleGraph.discretePhase (1 : Fin 5)) z,
      ← hshift_swap 4 3 (SimpleGraph.discretePhase (4 : Fin 5)) z,
      hd_40, hd_41, hd_42, hd_43, hd_04, hd_14, hd_24, hd_34,
      hker_symm (SimpleGraph.discretePhase (0 : Fin 5)) z,
      hker_symm (SimpleGraph.discretePhase (1 : Fin 5)) z,
      hker_symm (SimpleGraph.discretePhase (3 : Fin 5)) z,
      hker_symm (SimpleGraph.discretePhase (4 : Fin 5)) z]
    ring
  have hparseval := sum_cfhPairKernel_fifth_roots z
  rw [Fin.sum_univ_five] at hparseval
  have hnorm_z (m : ℕ) : ‖z‖ ^ (2 * m) = a₅ ^ (2 * m) := by
    rw [norm_complexOscillator, pow_mul, sq_abs, ← pow_mul]
  simp_rw [hnorm_z] at hparseval
  change cfhModularQueensHamiltonian 5 ψ = _
  unfold cfhModularQueensHamiltonian
  rw [hs1_eval, hs2_eval]
  linarith

private lemma cfhPairKernel_oscillator_target_two (a₅ θ₅ : ℝ) :
    cfhPairKernel 5 (complexOscillator a₅ θ₅) (SimpleGraph.discretePhase (2 : Fin 5)) =
      (∑ m ∈ Finset.range 5, a₅ ^ m * Real.cos ((m : ℝ) * (θ₅ - 4 * Real.pi / 5))) ^ 2 +
        (∑ m ∈ Finset.range 5, a₅ ^ m * Real.sin ((m : ℝ) * (θ₅ - 4 * Real.pi / 5))) ^ 2 := by
  rw [cfhPairKernel_eq_norm_geom_sum_sq,
    complexOscillator_eq_mul_exp, SimpleGraph.discretePhase_eq_exp]
  have hbase :
      (a₅ : ℂ) * Complex.exp (Complex.I * (θ₅ : ℂ)) *
          star (Complex.exp (2 * Real.pi * Complex.I * ((2 : Fin 5).val : ℂ) / ((5 : ℕ) : ℂ))) =
        (a₅ : ℂ) * Complex.exp (((θ₅ - 4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    have hexp2 :
        2 * Real.pi * Complex.I * ((2 : Fin 5).val : ℂ) / ((5 : ℕ) : ℂ) =
          ((4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
      simp only [Fin.val_two]
      push_cast
      ring
    have hconj :
        star (Complex.exp (((4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (-(((4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I)) := by
      rw [← starRingEnd_apply, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        mul_neg]
    rw [hexp2, hconj, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hbase, Complex.sq_norm, Complex.normSq_apply]
  have hpow (m : ℕ) :
      ((a₅ : ℂ) * Complex.exp (((θ₅ - 4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I)) ^ m =
        ((a₅ ^ m : ℝ) : ℂ) *
          Complex.exp ((((m : ℝ) * (θ₅ - 4 * Real.pi / 5) : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    congr 2
    ring
  simp_rw [hpow]
  simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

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
    -- Use `Φ_5(e^{i θ₅}, e^{i 4π/5}) = Φ_5(e^{2 i δ} * ..., ...)` via symmetric phases `-2..2`!
    set δ : ℝ := θ₅ - 4 * Real.pi / 5
    have hsym :
        cfhPairKernel 5 (complexOscillator 1 θ₅) (SimpleGraph.discretePhase (2 : Fin 5)) =
          (4 * Real.cos δ ^ 2 + 2 * Real.cos δ - 1) ^ 2 := by
      rw [cfhPairKernel_oscillator_target_two]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, one_pow, one_mul,
        Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, zero_add, Nat.cast_one]
      have hc2 : Real.cos (((2 : ℕ) : ℝ) * δ) = 2 * Real.cos δ ^ 2 - 1 := by
        simpa using Real.cos_two_mul δ
      have hs2 : Real.sin (((2 : ℕ) : ℝ) * δ) = 2 * Real.sin δ * Real.cos δ := by
        simpa using Real.sin_two_mul δ
      have hc3 : Real.cos (((3 : ℕ) : ℝ) * δ) = 4 * Real.cos δ ^ 3 - 3 * Real.cos δ := by
        simpa using Real.cos_three_mul δ
      have hs3 : Real.sin (((3 : ℕ) : ℝ) * δ) = 3 * Real.sin δ - 4 * Real.sin δ ^ 3 := by
        simpa using Real.sin_three_mul δ
      have hc4 : Real.cos (((4 : ℕ) : ℝ) * δ) =
          2 * (2 * Real.cos δ ^ 2 - 1) ^ 2 - 1 := by
        have h4 : (((4 : ℕ) : ℝ) * δ) = 2 * (2 * δ) := by push_cast; ring
        rw [h4, Real.cos_two_mul, Real.cos_two_mul]
      have hs4 : Real.sin (((4 : ℕ) : ℝ) * δ) =
          4 * Real.sin δ * Real.cos δ * (2 * Real.cos δ ^ 2 - 1) := by
        have h4 : (((4 : ℕ) : ℝ) * δ) = 2 * (2 * δ) := by push_cast; ring
        rw [h4, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]
        ring
      rw [hc2, hs2, hc3, hs3, hc4, hs4]
      have hsc : Real.sin δ ^ 2 = 1 - Real.cos δ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq δ]
      -- Replace even powers of `Real.sin δ` in the expanded polynomial!
      calc
        (1 + Real.cos δ + (2 * Real.cos δ ^ 2 - 1) +
            (4 * Real.cos δ ^ 3 - 3 * Real.cos δ) +
            (2 * (2 * Real.cos δ ^ 2 - 1) ^ 2 - 1)) ^ 2 +
          (Real.sin δ + 2 * Real.sin δ * Real.cos δ +
            (3 * Real.sin δ - 4 * Real.sin δ ^ 3) +
            4 * Real.sin δ * Real.cos δ * (2 * Real.cos δ ^ 2 - 1)) ^ 2
          = (1 + Real.cos δ + (2 * Real.cos δ ^ 2 - 1) +
              (4 * Real.cos δ ^ 3 - 3 * Real.cos δ) +
              (2 * (2 * Real.cos δ ^ 2 - 1) ^ 2 - 1)) ^ 2 +
            Real.sin δ ^ 2 *
              (1 + 2 * Real.cos δ + (3 - 4 * Real.sin δ ^ 2) +
                4 * Real.cos δ * (2 * Real.cos δ ^ 2 - 1)) ^ 2 := by ring
        _ = (4 * Real.cos δ ^ 2 + 2 * Real.cos δ - 1) ^ 2 *
              (Real.cos (2 * δ) ^ 2 + Real.sin (2 * δ) ^ 2) := by
          rw [Real.cos_two_mul, Real.sin_two_mul, mul_pow, mul_pow, hsc]
          ring
        _ = (4 * Real.cos δ ^ 2 + 2 * Real.cos δ - 1) ^ 2 := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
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
  -- Expand `Φ_5(a₅ e^{i δ}, 1)` in cosine harmonics `cos(k δ)` (`k = 1..4`)!
  have hharm (θ : ℝ) :
      fig3QueensSlice a₅ θ =
        (25 * (∑ m ∈ Finset.range 5, a₅ ^ (2 * m)) - 5 * (∑ m ∈ Finset.range 5, a₅ ^ (2 * m))) -
          10 *
            (((1 + a₅ ^ 2 + a₅ ^ 4 + a₅ ^ 6) * a₅) * Real.cos (θ - 4 * Real.pi / 5) +
              ((1 + a₅ ^ 2 + a₅ ^ 4) * a₅ ^ 2) * Real.cos (2 * (θ - 4 * Real.pi / 5)) +
              ((1 + a₅ ^ 2) * a₅ ^ 3) * Real.cos (3 * (θ - 4 * Real.pi / 5)) +
              a₅ ^ 4 * Real.cos (4 * (θ - 4 * Real.pi / 5))) := by
    rw [fig3QueensSlice_closed_form a₅ θ, cfhPairKernel_oscillator_target_two]
    set δ : ℝ := θ - 4 * Real.pi / 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, one_mul,
      Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, zero_add, Nat.cast_one, pow_one]
    have hc2 : Real.cos (((2 : ℕ) : ℝ) * δ) = 2 * Real.cos δ ^ 2 - 1 := by
      simpa using Real.cos_two_mul δ
    have hs2 : Real.sin (((2 : ℕ) : ℝ) * δ) = 2 * Real.sin δ * Real.cos δ := by
      simpa using Real.sin_two_mul δ
    have hc3 : Real.cos (((3 : ℕ) : ℝ) * δ) = 4 * Real.cos δ ^ 3 - 3 * Real.cos δ := by
      simpa using Real.cos_three_mul δ
    have hs3 : Real.sin (((3 : ℕ) : ℝ) * δ) = 3 * Real.sin δ - 4 * Real.sin δ ^ 3 := by
      simpa using Real.sin_three_mul δ
    have hc4 : Real.cos (((4 : ℕ) : ℝ) * δ) = 2 * (2 * Real.cos δ ^ 2 - 1) ^ 2 - 1 := by
      have h4 : (((4 : ℕ) : ℝ) * δ) = 2 * (2 * δ) := by push_cast; ring
      rw [h4, Real.cos_two_mul, Real.cos_two_mul]
    have hs4 : Real.sin (((4 : ℕ) : ℝ) * δ) =
        4 * Real.sin δ * Real.cos δ * (2 * Real.cos δ ^ 2 - 1) := by
      have h4 : (((4 : ℕ) : ℝ) * δ) = 2 * (2 * δ) := by push_cast; ring
      rw [h4, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]
      ring
    have hr2 : Real.cos (2 * δ) = 2 * Real.cos δ ^ 2 - 1 := Real.cos_two_mul δ
    have hr3 : Real.cos (3 * δ) = 4 * Real.cos δ ^ 3 - 3 * Real.cos δ := Real.cos_three_mul δ
    have hr4 : Real.cos (4 * δ) = 2 * (2 * Real.cos δ ^ 2 - 1) ^ 2 - 1 := by
      have h4 : (4 * δ : ℝ) = 2 * (2 * δ) := by ring
      rw [h4, Real.cos_two_mul, Real.cos_two_mul]
    rw [hc2, hs2, hc3, hs3, hc4, hs4, hr2, hr3, hr4]
    have hsc : Real.sin δ ^ 2 = 1 - Real.cos δ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq δ]
    have hsin_sq :
        (a₅ * Real.sin δ + a₅ ^ 2 * (2 * Real.sin δ * Real.cos δ) +
          a₅ ^ 3 * (3 * Real.sin δ - 4 * Real.sin δ ^ 3) +
          a₅ ^ 4 * (4 * Real.sin δ * Real.cos δ * (2 * Real.cos δ ^ 2 - 1))) ^ 2 =
        (1 - Real.cos δ ^ 2) *
          (a₅ + 2 * a₅ ^ 2 * Real.cos δ + a₅ ^ 3 * (4 * Real.cos δ ^ 2 - 1) +
            4 * a₅ ^ 4 * Real.cos δ * (2 * Real.cos δ ^ 2 - 1)) ^ 2 := by
      calc
        (a₅ * Real.sin δ + a₅ ^ 2 * (2 * Real.sin δ * Real.cos δ) +
            a₅ ^ 3 * (3 * Real.sin δ - 4 * Real.sin δ ^ 3) +
            a₅ ^ 4 * (4 * Real.sin δ * Real.cos δ * (2 * Real.cos δ ^ 2 - 1))) ^ 2
          = Real.sin δ ^ 2 *
              (a₅ + 2 * a₅ ^ 2 * Real.cos δ + a₅ ^ 3 * (3 - 4 * Real.sin δ ^ 2) +
                4 * a₅ ^ 4 * Real.cos δ * (2 * Real.cos δ ^ 2 - 1)) ^ 2 := by ring
        _ = (1 - Real.cos δ ^ 2) *
              (a₅ + 2 * a₅ ^ 2 * Real.cos δ + a₅ ^ 3 * (4 * Real.cos δ ^ 2 - 1) +
                4 * a₅ ^ 4 * Real.cos δ * (2 * Real.cos δ ^ 2 - 1)) ^ 2 := by
          rw [hsc]
          ring
    rw [hsin_sq]
    ring
  set δ : ℝ := θ₅ - 4 * Real.pi / 5
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt : δ < Real.pi := by dsimp [δ]; linarith
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt
  -- Differentiate `fig3QueensSlice a₅` via `hharm`!
  have hd_cos (m : ℝ) :
      HasDerivAt (fun θ : ℝ ↦ Real.cos (m * (θ - 4 * Real.pi / 5)))
        (-m * Real.sin (m * δ)) θ₅ := by
    have hlin : HasDerivAt (fun θ : ℝ ↦ m * (θ - 4 * Real.pi / 5)) (m * 1) θ₅ :=
      ((hasDerivAt_id θ₅).sub_const (4 * Real.pi / 5)).const_mul m
    have hcomp := (Real.hasDerivAt_cos (m * (θ₅ - 4 * Real.pi / 5))).comp θ₅ hlin
    have heq : -Real.sin (m * (θ₅ - 4 * Real.pi / 5)) * (m * 1) = -m * Real.sin (m * δ) := by
      dsimp only [δ]
      ring
    simpa only [Function.comp_def, heq] using hcomp
  let dVal : ℝ :=
    10 *
      (((1 + a₅ ^ 2 + a₅ ^ 4 + a₅ ^ 6) * a₅) * Real.sin δ +
        2 * ((1 + a₅ ^ 2 + a₅ ^ 4) * a₅ ^ 2) * Real.sin (2 * δ) +
        3 * ((1 + a₅ ^ 2) * a₅ ^ 3) * Real.sin (3 * δ) +
        4 * a₅ ^ 4 * Real.sin (4 * δ))
  have hderiv : HasDerivAt (fig3QueensSlice a₅) dVal θ₅ := by
    have hfun : fig3QueensSlice a₅ = fun θ ↦
        (25 * (∑ m ∈ Finset.range 5, a₅ ^ (2 * m)) - 5 * (∑ m ∈ Finset.range 5, a₅ ^ (2 * m))) -
          10 *
            (((1 + a₅ ^ 2 + a₅ ^ 4 + a₅ ^ 6) * a₅) * Real.cos (1 * (θ - 4 * Real.pi / 5)) +
              ((1 + a₅ ^ 2 + a₅ ^ 4) * a₅ ^ 2) * Real.cos (2 * (θ - 4 * Real.pi / 5)) +
              ((1 + a₅ ^ 2) * a₅ ^ 3) * Real.cos (3 * (θ - 4 * Real.pi / 5)) +
              a₅ ^ 4 * Real.cos (4 * (θ - 4 * Real.pi / 5))) := by
      ext θ
      simpa only [one_mul] using hharm θ
    rw [hfun]
    have hcomb :=
      (((((hd_cos 1).const_mul ((1 + a₅ ^ 2 + a₅ ^ 4 + a₅ ^ 6) * a₅)).add
        ((hd_cos 2).const_mul ((1 + a₅ ^ 2 + a₅ ^ 4) * a₅ ^ 2))).add
        ((hd_cos 3).const_mul ((1 + a₅ ^ 2) * a₅ ^ 3))).add
        ((hd_cos 4).const_mul (a₅ ^ 4))).const_mul 10
    convert (hasDerivAt_const θ₅
      (25 * (∑ m ∈ Finset.range 5, a₅ ^ (2 * m)) -
        5 * (∑ m ∈ Finset.range 5, a₅ ^ (2 * m)))).sub hcomb using 1
    simp only [dVal, one_mul]
    ring
  refine ⟨dVal, hderiv, ?_⟩
  -- Bound higher harmonics using `|sin(k δ)| ≤ k sin δ` for `sin δ > 0`:
  have hs2 : -2 * Real.sin δ ≤ Real.sin (2 * δ) := by
    rw [Real.sin_two_mul]
    have hc : -1 ≤ Real.cos δ := Real.neg_one_le_cos δ
    nlinarith
  have hs3 : -3 * Real.sin δ ≤ Real.sin (3 * δ) := by
    rw [Real.sin_three_mul]
    have hs_le : Real.sin δ ^ 2 ≤ 1 := Real.sin_sq_le_one δ
    nlinarith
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
  -- Since `0 < a₅ ≤ 1/10`, `a₅² ≤ a₅ / 10`, `a₅³ ≤ a₅ / 100`, `a₅⁴ ≤ a₅ / 1000`, `a₅⁶ ≤ a₅ /
  -- 100000`!
  have ha2_nonneg : 0 ≤ (1 + a₅ ^ 2 + a₅ ^ 4) * a₅ ^ 2 := by positivity
  have ha3_nonneg : 0 ≤ (1 + a₅ ^ 2) * a₅ ^ 3 := by positivity
  have ha4_nonneg : 0 ≤ a₅ ^ 4 := by positivity
  have h1_ge : a₅ ≤ (1 + a₅ ^ 2 + a₅ ^ 4 + a₅ ^ 6) * a₅ := by
    have hpos_pows : 0 ≤ a₅ ^ 2 + a₅ ^ 4 + a₅ ^ 6 := by positivity
    nlinarith [hpos_pows]
  have ha2_le : (1 + a₅ ^ 2 + a₅ ^ 4) * a₅ ^ 2 ≤ (102 / 1000 : ℝ) * a₅ := by
    have hp2 : a₅ ^ 2 ≤ (1 / 100 : ℝ) := by nlinarith
    have hp4 : a₅ ^ 4 ≤ (1 / 10000 : ℝ) := by nlinarith [hp2]
    have hp1 : a₅ ^ 2 ≤ (1 / 10 : ℝ) * a₅ := by nlinarith
    nlinarith [hp2, hp4, hp1]
  have ha3_le : (1 + a₅ ^ 2) * a₅ ^ 3 ≤ (11 / 1000 : ℝ) * a₅ := by
    have hp2 : a₅ ^ 2 ≤ (1 / 100 : ℝ) := by nlinarith
    have hp3 : a₅ ^ 3 ≤ (1 / 100 : ℝ) * a₅ := by nlinarith [hp2]
    nlinarith [hp2, hp3]
  have ha4_le : a₅ ^ 4 ≤ (1 / 1000 : ℝ) * a₅ := by
    have hp2 : a₅ ^ 2 ≤ (1 / 100 : ℝ) := by nlinarith
    have hp3 : a₅ ^ 3 ≤ (1 / 1000 : ℝ) := by nlinarith [hp2]
    nlinarith [hp3]
  dsimp only [dVal]
  have h2_term :
      -4 * ((102 / 1000 : ℝ) * a₅) * Real.sin δ ≤
        2 * ((1 + a₅ ^ 2 + a₅ ^ 4) * a₅ ^ 2) * Real.sin (2 * δ) := by
    nlinarith
  have h3_term :
      -9 * ((11 / 1000 : ℝ) * a₅) * Real.sin δ ≤
        3 * ((1 + a₅ ^ 2) * a₅ ^ 3) * Real.sin (3 * δ) := by
    nlinarith
  have h4_term :
      -16 * ((1 / 1000 : ℝ) * a₅) * Real.sin δ ≤
        4 * a₅ ^ 4 * Real.sin (4 * δ) := by
    nlinarith
  have hlead : a₅ * Real.sin δ ≤ ((1 + a₅ ^ 2 + a₅ ^ 4 + a₅ ^ 6) * a₅) * Real.sin δ :=
    mul_le_mul_of_nonneg_right h1_ge hsin_pos.le
  have hpos_prod : 0 < a₅ * Real.sin δ := mul_pos ha_pos hsin_pos
  linarith

/-! ### 4. Multi-Oscillator Base-`p` Phase Encoding & Scaling (`main.tex:160`) -/

/-- **Case-1 Source-Discrepancy Counterexample on Floor `⌊log_p N⌋` (`main.tex:160`)**: whenever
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
