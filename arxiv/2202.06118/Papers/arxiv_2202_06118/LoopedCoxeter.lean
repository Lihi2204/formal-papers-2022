module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Stevens, "Knots, Braids, and Knot
   Invariants", arXiv:2202.06118 (v1), https://arxiv.org/abs/2202.06118. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_06118.BraidsAndHecke
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.TypeAHeckeAlgebra.CosetBasis
import TauCeti.Algebra.TypeAHeckeAlgebra.Reverse
import TauCeti.Algebra.TypeAHeckeAlgebra.Tail
import all TauCeti.KnotTheory.Markov.Basic

/-!
# Coxeter Braids, Looped Coxeter Braids, and Jones–Ocneanu Trace Recurrences

Formalization of Sections 3 and 3.1 of Matthew Stevens, *Knots, Braids, and Knot Invariants*,
`arXiv:2202.06118v1` (`confusion.tex`, lines 861–946), covering
Coxeter braids, both the left-loop (`loopedCoxeterBraid`) and literal Figure 17 right-loop
(`paperLoopedCoxeterBraid`) forms, their conjugacy equivalence, Hecke-algebra decompositions,
Jones–Ocneanu trace recurrences, and HOMFLY polynomials.

## Main declarations

- Section 3: `coxeterBraid`, `permHom_coxeterBraid_zero`, `permHom_coxeterBraid_succ`,
  `closedBraidWrithe_coxeterBraid`, `markovEquiv_coxeterBraid_unknot`,
  `closedBraidComponentCount_coxeterBraid`, `loopSweepRight`, `shiftOneBraid`,
  `loopedCoxeterBraid`, `loopedCoxeterBraid_two`, `permHom_loopedCoxeterBraid_zero`,
  `permHom_loopedCoxeterBraid_succ`, `closedBraidComponentCount_loopedCoxeterBraid`,
  `closedBraidWrithe_loopedCoxeterBraid`, `paperLoopedCoxeterBraid`,
  `paperLoopedCoxeterBraid_two`, `permHom_paperLoopedCoxeterBraid_last`,
  `permHom_paperLoopedCoxeterBraid_castSucc`, `closedBraidComponentCount_paperLoopedCoxeterBraid`,
  `closedBraidWrithe_paperLoopedCoxeterBraid`, `coxeterBraid_mul_shiftOneBraid`,
  `loopSweepRight_conj_paperLoopedCoxeterBraid`,
  `markovEquiv_paperLoopedCoxeterBraid_loopedCoxeterBraid`.
- Section 3.1: `lcbHecke`, `lcbBraid2`–`lcbBraid6`, `lcbHecke_step1`–`lcbHecke_step4`,
  `lcbBraid5_eq_lcbBraid3`, `trace_lcbBraid3`, `trace_lcbBraid5`, `trace_lcbBraid6`,
  `trace_loopedCoxeterBraid_recurrence`, `trace_loopedCoxeterBraid_two`,
  `trace_loopedCoxeterBraid_three`, `paperHomfly_loopedCoxeterBraid`,
  `paperHomflyRaw_loopedCoxeterBraid`, `paperHomflyRaw_loopedCoxeterBraid_ne_paperHomfly`;
  and Figure 17 counterparts `paperLcbHecke`, `paperLcbBraid2`–`paperLcbBraid6`,
  `paperLcbHecke_step1`–`paperLcbHecke_step4`, `jonesOcneanuTrace_tailIncl`,
  `jonesOcneanuTrace_T_zero_mul_tailIncl`, `trace_paperLcbHecke_eq_trace_lcbHecke`,
  `trace_paperLcbBraid3`, `trace_paperLcbBraid5`, `trace_paperLcbBraid6`,
  `trace_paperLoopedCoxeterBraid_recurrence`, `trace_paperLoopedCoxeterBraid_two`,
  `trace_paperLoopedCoxeterBraid_three`, `paperHomfly_paperLoopedCoxeterBraid`,
  `paperHomflyRaw_paperLoopedCoxeterBraid`, `paperHomflyRaw_paperLoopedCoxeterBraid_ne_paperHomfly`.

## Source notes

- Section 3.1 (`confusion.tex`, line 945, `arXiv:2202.06118v1`) writes `(-a)^{-3n+4}` rather than
  `(-a)^{3n-4}`. `paperHomfly` carries `(-a)^{3n-4}`, whereas `paperHomflyRaw` carries
  `(-a)^{-(3n-4)}` and disagrees with `paperHomfly` at `n = 2`
  (`paperHomflyRaw_loopedCoxeterBraid_ne_paperHomfly`,
  `paperHomflyRaw_paperLoopedCoxeterBraid_ne_paperHomfly`).
-/

public noncomputable section

namespace Papers.arxiv_2202_06118

open TauCeti

/-! ### Section 3: Coxeter Braids -/

/-- The Coxeter braid `σ_{n-2} * ⋯ * σ_1 * σ_0` on `n` strands, sending strand `0` over all
remaining strands to position `n - 1` through `n - 1` positive crossings. -/
def coxeterBraid : (n : ℕ) → BraidGrp n
  | 0 => 1
  | 1 => 1
  | k + 2 => braidGen (Fin.last k) * BraidGroup.strandIncl (coxeterBraid (k + 1))

/-- On `0` strands, the Coxeter braid is `1`. -/
@[simp] theorem coxeterBraid_zero : coxeterBraid 0 = 1 := (rfl)

/-- On `1` strand, the Coxeter braid is `1`. -/
@[simp] theorem coxeterBraid_one : coxeterBraid 1 = 1 := (rfl)

/-- Recursive unfolding of `coxeterBraid` on `k + 2` strands. -/
theorem coxeterBraid_succ_succ (k : ℕ) :
    coxeterBraid (k + 2) =
      braidGen (Fin.last k) * BraidGroup.strandIncl (coxeterBraid (k + 1)) := (rfl)

/-- The Coxeter braid on `k + 1` strands sends strand `0` to the last strand `Fin.last k`. -/
theorem permHom_coxeterBraid_zero (k : ℕ) :
    BraidGroup.permHom (k + 1) (coxeterBraid (k + 1)) 0 = Fin.last k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [coxeterBraid_succ_succ, map_mul, Equiv.Perm.mul_apply, braidGen_def,
      BraidGroup.permHom_sigma_last]
    have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
    rw [h0, BraidGroup.permHom_strandIncl_castSucc, ih, Equiv.swap_apply_left]

/-- The Coxeter braid on `k + 1` strands shifts each strand `i.succ` down by one to `i.castSucc`. -/
theorem permHom_coxeterBraid_succ (k : ℕ) (i : Fin k) :
    BraidGroup.permHom (k + 1) (coxeterBraid (k + 1)) i.succ = i.castSucc := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [coxeterBraid_succ_succ, map_mul, Equiv.Perm.mul_apply, braidGen_def,
      BraidGroup.permHom_sigma_last]
    by_cases hlast : i = Fin.last k
    · subst hlast; rw [Fin.succ_last, BraidGroup.permHom_strandIncl_last, Equiv.swap_apply_right]
    · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hlast
      rw [← Fin.castSucc_succ, BraidGroup.permHom_strandIncl_castSucc, ih j]
      have hj : (j : ℕ) < k := j.isLt
      exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega)

/-- The Coxeter braid on `k + 1` strands has writhe `k`. -/
theorem closedBraidWrithe_coxeterBraid (k : ℕ) :
    closedBraidWrithe ⟨k, coxeterBraid (k + 1)⟩ = (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [coxeterBraid_succ_succ, closedBraidWrithe_def, braidGen_def, map_mul,
      BraidGroup.exponentSum_sigma, BraidGroup.exponentSum_strandIncl, toAdd_mul, toAdd_ofAdd]
    rw [closedBraidWrithe_def] at ih
    rw [ih, Nat.cast_succ, add_comm]

/-- Every Coxeter braid on `k + 1` strands is Markov equivalent to the trivial braid on `1` strand
(so its closure is the unknot). -/
theorem markovEquiv_coxeterBraid_unknot (k : ℕ) :
    MarkovEquiv ⟨k, coxeterBraid (k + 1)⟩ ⟨0, (1 : BraidGrp 1)⟩ := by
  induction k with
  | zero => exact MarkovEquiv.refl _
  | succ k ih =>
    have hconj_eq : coxeterBraid (k + 2) = braidGen (Fin.last k) *
        (BraidGroup.strandIncl (coxeterBraid (k + 1)) * braidGen (Fin.last k)) *
        (braidGen (Fin.last k))⁻¹ := by
      rw [coxeterBraid_succ_succ, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
    have hconj : MarkovEquiv ⟨k + 1, coxeterBraid (k + 2)⟩
        ⟨k + 1, BraidGroup.strandIncl (coxeterBraid (k + 1)) * braidGen (Fin.last k)⟩ := by
      rw [hconj_eq]; exact (IsMarkovMove.conj _ _).markovEquiv
    have hstab : MarkovEquiv
        ⟨k + 1, BraidGroup.strandIncl (coxeterBraid (k + 1)) * braidGen (Fin.last k)⟩
        ⟨k, coxeterBraid (k + 1)⟩ := by
      rw [braidGen_def]; exact (IsMarkovMove.stabilize (coxeterBraid (k + 1))).markovEquiv
    exact hconj.trans (hstab.trans ih)

/-- The closure of the Coxeter braid on `k + 1` strands has `1` component. -/
theorem closedBraidComponentCount_coxeterBraid (k : ℕ) :
    closedBraidComponentCount ⟨k, coxeterBraid (k + 1)⟩ = 1 := by
  rw [closedBraidComponentCount_def, (markovEquiv_coxeterBraid_unknot k).componentCount_eq,
    ← closedBraidComponentCount_def]
  exact closedBraidComponentCount_unknot

/-! ### Section 3: Looped Coxeter Braids -/

/-- The upward positive crossing sweep `σ_0 * σ_1 * ⋯ * σ_{n-2}` on `n` strands, carrying the
top strand `n - 1` under all preceding strands to position `0`. -/
def loopSweepRight : (n : ℕ) → BraidGrp n
  | 0 => 1
  | 1 => 1
  | k + 2 => BraidGroup.strandIncl (loopSweepRight (k + 1)) * braidGen (Fin.last k)

/-- On `0` strands, `loopSweepRight` is `1`. -/
@[simp] theorem loopSweepRight_zero : loopSweepRight 0 = 1 := (rfl)

/-- On `1` strand, `loopSweepRight` is `1`. -/
@[simp] theorem loopSweepRight_one : loopSweepRight 1 = 1 := (rfl)

/-- Recursive unfolding of `loopSweepRight` on `k + 2` strands. -/
theorem loopSweepRight_succ_succ (k : ℕ) :
    loopSweepRight (k + 2) =
      BraidGroup.strandIncl (loopSweepRight (k + 1)) * braidGen (Fin.last k) := (rfl)

/-- `loopSweepRight (k + 1)` sends the last strand `Fin.last k` to strand `0`. -/
theorem permHom_loopSweepRight_last (k : ℕ) :
    BraidGroup.permHom (k + 1) (loopSweepRight (k + 1)) (Fin.last k) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [loopSweepRight_succ_succ, map_mul, Equiv.Perm.mul_apply, braidGen_def,
      BraidGroup.permHom_sigma_last, Equiv.swap_apply_right,
      BraidGroup.permHom_strandIncl_castSucc, ih]; rfl

/-- `loopSweepRight (k + 1)` shifts each strand `i.castSucc` up by one to `i.succ`. -/
theorem permHom_loopSweepRight_castSucc (k : ℕ) (i : Fin k) :
    BraidGroup.permHom (k + 1) (loopSweepRight (k + 1)) i.castSucc = i.succ := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [loopSweepRight_succ_succ, map_mul, Equiv.Perm.mul_apply, braidGen_def,
      BraidGroup.permHom_sigma_last]
    by_cases hlast : i = Fin.last k
    · subst hlast
      rw [Equiv.swap_apply_left, BraidGroup.permHom_strandIncl_last, Fin.succ_last]
    · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hlast
      have hj : (j : ℕ) < k := j.isLt
      rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega), BraidGroup.permHom_strandIncl_castSucc, ih j,
        Fin.castSucc_succ]

/-- `loopSweepRight (k + 1)` has writhe `k`. -/
theorem closedBraidWrithe_loopSweepRight (k : ℕ) :
    closedBraidWrithe ⟨k, loopSweepRight (k + 1)⟩ = (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [loopSweepRight_succ_succ, closedBraidWrithe_def, braidGen_def, map_mul,
      BraidGroup.exponentSum_strandIncl, BraidGroup.exponentSum_sigma, toAdd_mul, toAdd_ofAdd]
    rw [closedBraidWrithe_def] at ih
    rw [ih, Nat.cast_succ]

/-- Shifts a `(k + 1)`-strand braid upward by one strand (`braidGen i ↦ braidGen i.succ`). -/
def shiftOneBraid {k : ℕ} : BraidGrp (k + 1) →* BraidGrp (k + 2) :=
  braidLift (n := k + 1) (fun i : Fin (k + 1 - 1) ↦ braidGen (n := k + 2) i.succ)
    (fun {i j} h ↦ braidGen_comm (by simp only [Fin.val_succ]; omega))
    (fun {i j} h ↦ braidGen_braid (by simp only [Fin.val_succ]; omega))

/-- Applying `shiftOneBraid` to `braidGen i` yields `braidGen i.succ`. -/
@[simp]
theorem shiftOneBraid_braidGen {k : ℕ} (i : Fin (k + 1 - 1)) :
    shiftOneBraid (braidGen (n := k + 1) i) = braidGen (n := k + 2) i.succ := by
  rw [shiftOneBraid]
  exact braidLift_braidGen _
    (fun {i j} h ↦ braidGen_comm (by simp only [Fin.val_succ]; omega))
    (fun {i j} h ↦ braidGen_braid (by simp only [Fin.val_succ]; omega)) i

/-- Applying `shiftOneBraid` to `BraidGroup.sigma i` yields `BraidGroup.sigma i.succ`. -/
@[simp]
theorem shiftOneBraid_sigma {k : ℕ} (i : Fin (k + 1 - 1)) :
    shiftOneBraid (BraidGroup.sigma i) = BraidGroup.sigma (n := k + 2) i.succ := by
  rw [← braidGen_def, ← braidGen_def]; exact shiftOneBraid_braidGen i

private theorem strandIncl_braidGen {k : ℕ} (i : Fin (k + 1 - 1)) :
    BraidGroup.strandIncl (braidGen (n := k + 1) i) = braidGen (n := k + 2) i.castSucc := by
  rw [braidGen_def, BraidGroup.strandIncl_sigma, ← braidGen_def]

/-- The looped Coxeter braid on `n` strands (`n ≥ 2` gives `n = k + 2`): an outer unknot loop
wrapping around an inner `(n - 1)`-strand Coxeter braid. -/
def loopedCoxeterBraid : (n : ℕ) → BraidGrp n
  | 0 => 1
  | 1 => 1
  | k + 2 =>
    loopSweepRight (k + 2) * coxeterBraid (k + 2) * shiftOneBraid (coxeterBraid (k + 1))

/-- On `0` strands, `loopedCoxeterBraid` is `1`. -/
@[simp] theorem loopedCoxeterBraid_zero : loopedCoxeterBraid 0 = 1 := (rfl)

/-- On `1` strand, `loopedCoxeterBraid` is `1`. -/
@[simp] theorem loopedCoxeterBraid_one : loopedCoxeterBraid 1 = 1 := (rfl)

private theorem loopedCoxeterBraid_succ_succ (k : ℕ) :
    loopedCoxeterBraid (k + 2) =
      loopSweepRight (k + 2) * coxeterBraid (k + 2) * shiftOneBraid (coxeterBraid (k + 1)) := (rfl)

/-- On `2` strands, `loopedCoxeterBraid 2` is `σ_0 ^ 2`, presenting the positive Hopf link. -/
theorem loopedCoxeterBraid_two : loopedCoxeterBraid 2 = braidGen (n := 2) 0 ^ 2 := by
  rw [loopedCoxeterBraid_succ_succ 0, loopSweepRight_succ_succ 0, coxeterBraid_succ_succ 0,
    loopSweepRight_one, coxeterBraid_one, map_one, map_one, one_mul, mul_one, mul_one, sq]; rfl

private theorem permHom_loopSweepRight_mul_coxeterBraid (k : ℕ) :
    BraidGroup.permHom (k + 2) (loopSweepRight (k + 2) * coxeterBraid (k + 2)) = 1 := by
  ext x; rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  refine Fin.cases ?_ (fun i ↦ ?_) x
  · rw [permHom_coxeterBraid_zero, permHom_loopSweepRight_last]
  · rw [permHom_coxeterBraid_succ, permHom_loopSweepRight_castSucc]

private theorem permHom_shiftOneBraid_zero {k : ℕ} (b : BraidGrp (k + 1)) :
    BraidGroup.permHom (k + 2) (shiftOneBraid b) 0 = 0 := by
  induction b using BraidGroup.sigma_induction_on with
  | sigma j =>
    rw [shiftOneBraid_sigma, BraidGroup.permHom_sigma,
      BraidGroup.transposition_eq_swap_castSucc_succ]
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> simp [Fin.ext_iff]
  | one => simp
  | mul b b' hb hb' => simp only [map_mul, Equiv.Perm.mul_apply, hb', hb]
  | inv b hb => simp only [map_inv]; exact (Equiv.Perm.inv_eq_iff_eq).mpr hb.symm

private theorem permHom_shiftOneBraid_succ {k : ℕ} (b : BraidGrp (k + 1)) (i : Fin (k + 1)) :
    BraidGroup.permHom (k + 2) (shiftOneBraid b) i.succ =
      (BraidGroup.permHom (k + 1) b i).succ := by
  revert i
  induction b using BraidGroup.sigma_induction_on with
  | sigma j =>
    intro i; simp only [shiftOneBraid_sigma, BraidGroup.permHom_sigma,
      BraidGroup.transposition_eq_swap_castSucc_succ]
    exact ((Fin.succ_injective (k + 1)).map_swap j.castSucc j.succ i).symm
  | one => simp
  | mul b b' hb hb' => intro i; simp only [map_mul, Equiv.Perm.mul_apply, hb', hb]
  | inv b hb =>
    intro i; simp only [map_inv]
    refine (BraidGroup.permHom (k + 2) (shiftOneBraid b)).injective ?_
    rw [hb ((BraidGroup.permHom (k + 1) b)⁻¹ i)]; simp

/-- The outer loop strand `0` of `loopedCoxeterBraid (k + 2)` closes onto itself. -/
theorem permHom_loopedCoxeterBraid_zero (k : ℕ) :
    BraidGroup.permHom (k + 2) (loopedCoxeterBraid (k + 2)) 0 = 0 := by
  rw [loopedCoxeterBraid_succ_succ, map_mul, Equiv.Perm.mul_apply, permHom_shiftOneBraid_zero,
    permHom_loopSweepRight_mul_coxeterBraid, Equiv.Perm.one_apply]

/-- The inner `k + 1` strands of `loopedCoxeterBraid (k + 2)` undergo the shifted Coxeter
permutation. -/
theorem permHom_loopedCoxeterBraid_succ (k : ℕ) (i : Fin (k + 1)) :
    BraidGroup.permHom (k + 2) (loopedCoxeterBraid (k + 2)) i.succ =
      (BraidGroup.permHom (k + 1) (coxeterBraid (k + 1)) i).succ := by
  rw [loopedCoxeterBraid_succ_succ, map_mul, Equiv.Perm.mul_apply, permHom_shiftOneBraid_succ,
    permHom_loopSweepRight_mul_coxeterBraid, Equiv.Perm.one_apply]

private theorem componentCount_eq_orbitCount (β : MarkovBraid) :
    β.componentCount = orbitCount (BraidGroup.permHom (β.predStrands + 1) β.braid) := rfl

/-- The closure of `loopedCoxeterBraid (k + 2)` has `2` components (the outer unknot loop and the
inner Coxeter closure). -/
theorem closedBraidComponentCount_loopedCoxeterBraid (k : ℕ) :
    closedBraidComponentCount ⟨k + 1, loopedCoxeterBraid (k + 2)⟩ = 2 := by
  have horb := orbitCount_add_one_eq_of_semiconj
    (f := (Fin.succ : Fin (k + 1) → Fin (k + 2))) (p := (0 : Fin (k + 2)))
    (σ := BraidGroup.permHom (k + 1) (coxeterBraid (k + 1)))
    (τ := BraidGroup.permHom (k + 2) (loopedCoxeterBraid (k + 2)))
    (Fin.succ_injective _) (fun i ↦ Fin.succ_ne_zero i)
    (fun y hy ↦ Fin.exists_succ_eq.mpr hy)
    (fun i ↦ (permHom_loopedCoxeterBraid_succ k i).symm)
  have hinner := closedBraidComponentCount_coxeterBraid k
  rw [closedBraidComponentCount_def, componentCount_eq_orbitCount] at hinner ⊢
  rw [← horb, hinner]

private theorem closedBraidWrithe_shiftOneBraid {k : ℕ} (b : BraidGrp (k + 1)) :
    closedBraidWrithe ⟨k + 1, shiftOneBraid b⟩ = closedBraidWrithe ⟨k, b⟩ := by
  induction b using BraidGroup.sigma_induction_on with
  | sigma i =>
    simp only [shiftOneBraid_sigma, closedBraidWrithe_def, BraidGroup.exponentSum_sigma]
  | one => simp
  | mul b b' hb hb' =>
    simp only [closedBraidWrithe_def, map_mul, toAdd_mul] at hb hb' ⊢; rw [hb, hb']
  | inv b hb =>
    simp only [closedBraidWrithe_def, map_inv, toAdd_inv] at hb ⊢; rw [hb]

/-- The looped Coxeter braid on `n = k + 2` strands has writhe `3n - 4`. -/
theorem closedBraidWrithe_loopedCoxeterBraid (k : ℕ) :
    closedBraidWrithe ⟨k + 1, loopedCoxeterBraid (k + 2)⟩ = 3 * ((k + 2 : ℕ) : ℤ) - 4 := by
  have hmul : closedBraidWrithe ⟨k + 1, loopedCoxeterBraid (k + 2)⟩ =
      closedBraidWrithe ⟨k + 1, loopSweepRight (k + 2)⟩ +
        closedBraidWrithe ⟨k + 1, coxeterBraid (k + 2)⟩ +
        closedBraidWrithe ⟨k + 1, shiftOneBraid (coxeterBraid (k + 1))⟩ := by
    simp only [loopedCoxeterBraid_succ_succ, closedBraidWrithe_def, map_mul, toAdd_mul]
  rw [hmul, closedBraidWrithe_loopSweepRight (k + 1), closedBraidWrithe_coxeterBraid (k + 1),
    closedBraidWrithe_shiftOneBraid, closedBraidWrithe_coxeterBraid k]
  push_cast; ring

/-! ### Section 3.1: Hecke Algebra Manipulation & Trace Recurrence -/

/-- The image of `loopedCoxeterBraid n` in the type-A Hecke algebra `HeckeAlg R q n`. -/
def lcbHecke {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) : HeckeAlg R q n :=
  ↑(heckeOfBraid q n (loopedCoxeterBraid n))

/-- Defining equation for `lcbHecke`. -/
theorem lcbHecke_def {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) :
    lcbHecke q n = ↑(heckeOfBraid q n (loopedCoxeterBraid n)) := (rfl)

private def lcbPartA {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) : HeckeAlg R q (m + 4) :=
  TypeAHeckeAlgebra.strandIncl R q (m + 3) ↑(heckeOfBraid q (m + 3) (loopSweepRight (m + 3)))

private def lcbPartB {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) : HeckeAlg R q (m + 4) :=
  TypeAHeckeAlgebra.strandIncl R q (m + 3) ↑(heckeOfBraid q (m + 3) (coxeterBraid (m + 3)))

private def lcbPartC {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) : HeckeAlg R q (m + 4) :=
  ↑(heckeOfBraid q (m + 4) (shiftOneBraid (coxeterBraid (m + 3))))

private def lcbPartB' {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) : HeckeAlg R q (m + 4) :=
  TypeAHeckeAlgebra.strandIncl R q (m + 3)
    (TypeAHeckeAlgebra.strandIncl R q (m + 2) ↑(heckeOfBraid q (m + 2) (coxeterBraid (m + 2))))

private def lcbPartC' {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) : HeckeAlg R q (m + 4) :=
  TypeAHeckeAlgebra.strandIncl R q (m + 3)
    ↑(heckeOfBraid q (m + 3) (shiftOneBraid (coxeterBraid (m + 2))))

/-- Intermediate Hecke element obtained by replacing the quadratic crossing `T_{m+2}^2` in
`lcbHecke q (m + 4)` with a single positive crossing `T_{m+2}`. -/
def lcbBraid2 {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) : HeckeAlg R q (m + 4) :=
  lcbPartA q m * heckeGen q (Fin.last (m + 2)) * lcbPartB q m * lcbPartC q m

/-- Intermediate Hecke element obtained by smoothing the crossing `T_{m+2}` in `lcbBraid2 q m`. -/
def lcbBraid3 {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) : HeckeAlg R q (m + 4) :=
  lcbPartA q m * lcbPartB q m * lcbPartC q m

/-- Intermediate Hecke element obtained by replacing `T_{m+2}` in `lcbBraid2 q m` with
`T_{m+2}⁻¹`. -/
def lcbBraid4 {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) : HeckeAlg R q (m + 4) :=
  lcbPartA q m * ↑(heckeUnit q (n := m + 4) (Fin.last (m + 2)))⁻¹ * lcbPartB q m * lcbPartC q m

/-- Intermediate Hecke element obtained after the braid move `T_{m+2}⁻¹ T_{m+1} T_{m+2} =
T_{m+1} T_{m+2} T_{m+1}⁻¹` and smoothing `T_{m+1}⁻¹`. -/
def lcbBraid5 {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) : HeckeAlg R q (m + 4) :=
  lcbPartA q m * heckeGen q (Fin.last (m + 1)).castSucc * heckeGen q (Fin.last (m + 2)) *
    lcbPartB' q m * lcbPartC' q m

/-- Intermediate Hecke element obtained after the braid move and replacing `(q - q⁻¹) T_{m+1}⁻¹`
with `1 - T_{m+1}⁻²`. -/
def lcbBraid6 {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) : HeckeAlg R q (m + 4) :=
  lcbPartA q m * heckeGen q (Fin.last (m + 1)).castSucc * heckeGen q (Fin.last (m + 2)) *
    (↑(heckeUnit q (n := m + 4) (Fin.last (m + 1)).castSucc)⁻¹ : HeckeAlg R q (m + 4)) ^ 2 *
    lcbPartB' q m * lcbPartC' q m

private theorem heckeOfBraid_strandIncl {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ}
    (b : BraidGrp (n + 1)) :
    (heckeOfBraid q (n + 2) (BraidGroup.strandIncl b) : HeckeAlg R q (n + 2)) =
      TypeAHeckeAlgebra.strandIncl R q (n + 1) ↑(heckeOfBraid q (n + 1) b) := by
  have h : (heckeOfBraid q (n + 2)).comp BraidGroup.strandIncl =
      (Units.map (TypeAHeckeAlgebra.strandIncl R q (n + 1) :
        HeckeAlg R q (n + 1) →* HeckeAlg R q (n + 2))).comp (heckeOfBraid q (n + 1)) := by
    refine braidHom_ext fun i ↦ Units.ext ?_
    simp only [MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_ofClass, strandIncl_braidGen,
      heckeOfBraid_braidGen, val_heckeUnit, heckeGen_def, TypeAHeckeAlgebra.strandIncl_T_castSucc]
  exact congrArg Units.val (DFunLike.congr_fun h b)

private theorem lcbHecke_eq_mul_sq {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) :
    lcbHecke q (m + 4) =
      lcbPartA q m * (heckeGen q (Fin.last (m + 2)) * heckeGen q (Fin.last (m + 2))) *
        lcbPartB q m * lcbPartC q m := by
  simp only [lcbHecke_def, loopedCoxeterBraid_succ_succ, loopSweepRight_succ_succ,
    coxeterBraid_succ_succ, map_mul, Units.val_mul, heckeOfBraid_strandIncl,
    heckeOfBraid_braidGen, val_heckeUnit, lcbPartA, lcbPartB, lcbPartC, mul_assoc]

/-- First Hecke algebra reduction step:
`lcbHecke q (m + 4) = ((q : R) - ↑q⁻¹) • lcbBraid2 q m + lcbBraid3 q m`. -/
theorem lcbHecke_step1 {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) :
    lcbHecke q (m + 4) = ((q : R) - ↑q⁻¹) • lcbBraid2 q m + lcbBraid3 q m := by
  rw [lcbHecke_eq_mul_sq, heckeGen_mul_self, mul_add, add_mul, add_mul, mul_smul_comm,
    smul_mul_assoc, smul_mul_assoc, mul_one]; rfl

/-- Second Hecke algebra reduction step:
`((q : R) - ↑q⁻¹) • lcbBraid2 q m =
((q : R) - ↑q⁻¹) ^ 2 • lcbBraid3 q m + ((q : R) - ↑q⁻¹) • lcbBraid4 q m`. -/
theorem lcbHecke_step2 {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) :
    ((q : R) - ↑q⁻¹) • lcbBraid2 q m =
      ((q : R) - ↑q⁻¹) ^ 2 • lcbBraid3 q m + ((q : R) - ↑q⁻¹) • lcbBraid4 q m := by
  have hgen : heckeGen q (n := m + 4) (Fin.last (m + 2)) =
      ((q : R) - ↑q⁻¹) • 1 + ↑(heckeUnit q (n := m + 4) (Fin.last (m + 2)))⁻¹ := by
    rw [← heckeGen_sub_inv q (n := m + 4) (Fin.last (m + 2)), sub_add_cancel]
  have hbr2 : lcbBraid2 q m = ((q : R) - ↑q⁻¹) • lcbBraid3 q m + lcbBraid4 q m := by
    rw [lcbBraid2, hgen, mul_add, add_mul, add_mul, mul_smul_comm, smul_mul_assoc,
      smul_mul_assoc, mul_one]; rfl
  rw [hbr2, smul_add, smul_smul, sq]

private theorem lcbPartB_eq {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) :
    lcbPartB q m = heckeGen q (Fin.last (m + 1)).castSucc * lcbPartB' q m := by
  simp only [lcbPartB, lcbPartB', coxeterBraid_succ_succ, map_mul, Units.val_mul,
    heckeOfBraid_strandIncl, heckeOfBraid_braidGen, val_heckeUnit, heckeGen_def,
    TypeAHeckeAlgebra.strandIncl_T_castSucc]

private theorem shiftOneBraid_strandIncl {k : ℕ} (b : BraidGrp (k + 1)) :
    shiftOneBraid (BraidGroup.strandIncl b) = BraidGroup.strandIncl (shiftOneBraid b) := by
  induction b using BraidGroup.sigma_induction_on with
  | sigma i => simp only [BraidGroup.strandIncl_sigma, shiftOneBraid_sigma, Fin.castSucc_succ]
  | one => simp
  | mul b₁ b₂ ih₁ ih₂ => simp only [map_mul, ih₁, ih₂]
  | inv b ih => simp only [map_inv, ih]

private theorem lcbPartC_eq {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) :
    lcbPartC q m = heckeGen q (Fin.last (m + 2)) * lcbPartC' q m := by
  simp only [lcbPartC, lcbPartC', coxeterBraid_succ_succ, map_mul, Units.val_mul,
    shiftOneBraid_braidGen, Fin.succ_last, shiftOneBraid_strandIncl, heckeOfBraid_strandIncl,
    heckeOfBraid_braidGen, val_heckeUnit]

private theorem commute_heckeGen_last_lcbPartB' {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) :
    Commute (heckeGen q (Fin.last (m + 2))) (lcbPartB' q m) := by
  simpa only [heckeGen_def, lcbPartB'] using
    TypeAHeckeAlgebra.commute_T_last_strandIncl_strandIncl (m + 1)
      (↑(heckeOfBraid q (m + 2) (coxeterBraid (m + 2))) : HeckeAlg R q (m + 2))

private theorem hecke_inv_braid_move {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) :
    (↑(heckeUnit q (n := m + 4) (Fin.last (m + 2)))⁻¹ : HeckeAlg R q (m + 4)) *
        heckeGen q (n := m + 4) (Fin.last (m + 1)).castSucc *
        heckeGen q (n := m + 4) (Fin.last (m + 2)) =
      heckeGen q (n := m + 4) (Fin.last (m + 1)).castSucc *
        heckeGen q (n := m + 4) (Fin.last (m + 2)) *
        (↑(heckeUnit q (n := m + 4) (Fin.last (m + 1)).castSucc)⁻¹ : HeckeAlg R q (m + 4)) := by
  let u₁ := heckeUnit q (n := m + 4) (Fin.last (m + 1)).castSucc
  let u₂ := heckeUnit q (n := m + 4) (Fin.last (m + 2))
  have hbraid : u₁ * u₂ * u₁ = u₂ * u₁ * u₂ := Units.ext <| by
    simpa only [u₁, u₂, Units.val_mul, val_heckeUnit, heckeGen_def] using
      TypeAHeckeAlgebra.T_braid (R := R) (q := q) (n := m + 4) (Or.inl (by simp))
  have hu : u₂⁻¹ * u₁ * u₂ = u₁ * u₂ * u₁⁻¹ := by
    calc u₂⁻¹ * u₁ * u₂ = u₂⁻¹ * (u₁ * u₂ * u₁) * u₁⁻¹ := by
          simp only [mul_assoc, mul_inv_cancel, mul_one]
      _ = u₂⁻¹ * (u₂ * u₁ * u₂) * u₁⁻¹ := by rw [hbraid]
      _ = u₁ * u₂ * u₁⁻¹ := by simp only [mul_assoc, inv_mul_cancel_left]
  simpa only [u₁, u₂, Units.val_mul, val_heckeUnit] using congrArg Units.val hu

private theorem smul_val_inv_heckeUnit {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    ((q : R) - ↑q⁻¹) • (↑(heckeUnit q (n := n) i)⁻¹ : HeckeAlg R q n) =
      1 - (↑(heckeUnit q (n := n) i)⁻¹ : HeckeAlg R q n) ^ 2 := by
  have h1 := congrArg (· * (↑(heckeUnit q (n := n) i)⁻¹ : HeckeAlg R q n)) (heckeGen_sub_inv q i)
  rw [sub_mul, ← val_heckeUnit, ← Units.val_mul, mul_inv_cancel, Units.val_one, ← sq,
    smul_mul_assoc, one_mul] at h1
  exact h1.symm

/-- Third Hecke algebra reduction step:
`((q : R) - ↑q⁻¹) • lcbBraid4 q m = lcbBraid5 q m - lcbBraid6 q m`. -/
theorem lcbHecke_step3 {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) :
    ((q : R) - ↑q⁻¹) • lcbBraid4 q m = lcbBraid5 q m - lcbBraid6 q m := by
  let u₁ : HeckeAlg R q (m + 4) := ↑(heckeUnit q (n := m + 4) (Fin.last (m + 1)).castSucc)⁻¹
  let u₂ : HeckeAlg R q (m + 4) := ↑(heckeUnit q (n := m + 4) (Fin.last (m + 2)))⁻¹
  let t₁ : HeckeAlg R q (m + 4) := heckeGen q (Fin.last (m + 1)).castSucc
  let t₂ : HeckeAlg R q (m + 4) := heckeGen q (Fin.last (m + 2))
  have h1 : u₂ * (t₁ * t₂) = t₁ * (t₂ * u₁) := by
    simpa only [mul_assoc] using hecke_inv_braid_move q m
  have hbr4 : lcbBraid4 q m = lcbPartA q m * t₁ * t₂ * u₁ * lcbPartB' q m * lcbPartC' q m := by
    rw [lcbBraid4, lcbPartB_eq, lcbPartC_eq]
    change lcbPartA q m * u₂ * (t₁ * lcbPartB' q m) * (t₂ * lcbPartC' q m) = _
    simp only [mul_assoc]
    rw [← mul_assoc (lcbPartB' q m), ← (commute_heckeGen_last_lcbPartB' q m).eq]
    change lcbPartA q m * (u₂ * (t₁ * (t₂ * lcbPartB' q m * lcbPartC' q m))) = _
    rw [mul_assoc t₂, ← mul_assoc t₁ t₂, ← mul_assoc u₂ (t₁ * t₂), h1]
    simp only [← mul_assoc]
  rw [hbr4, ← smul_mul_assoc, ← smul_mul_assoc, ← mul_smul_comm, smul_val_inv_heckeUnit, mul_sub,
    sub_mul, sub_mul, mul_one]; rfl

/-- Combined Hecke algebra identity expressing `lcbHecke q (m + 4)` in terms of `lcbBraid3 q m`,
`lcbBraid5 q m`, and `lcbBraid6 q m`. -/
theorem lcbHecke_step4 {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) :
    lcbHecke q (m + 4) =
      (((q : R) - ↑q⁻¹) ^ 2 + 1) • lcbBraid3 q m + lcbBraid5 q m - lcbBraid6 q m := by
  rw [lcbHecke_step1, lcbHecke_step2, lcbHecke_step3, add_smul, one_smul]; abel

/-- `lcbBraid5 q m` equals `lcbBraid3 q m` in `HeckeAlg R q (m + 4)` because `lcbPartB' q m`
commutes with `heckeGen q (Fin.last (m + 2))`. -/
theorem lcbBraid5_eq_lcbBraid3 {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) :
    lcbBraid5 q m = lcbBraid3 q m := by
  simp only [lcbBraid5, lcbBraid3, lcbPartB_eq, lcbPartC_eq, mul_assoc]
  rw [← mul_assoc (heckeGen q (n := m + 4) (Fin.last (m + 2))),
    (commute_heckeGen_last_lcbPartB' q m).eq, mul_assoc]

/-- Trace evaluation of `lcbBraid3 q m`: `Tr(Braid 3) = (-q⁻¹) * Tr(LCB_{m+3})`. -/
theorem trace_lcbBraid3 {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0) (m : ℕ) :
    jonesOcneanuTrace q a (m + 4) (lcbBraid3 q m) =
      (-(↑q⁻¹ : K)) * jonesOcneanuTrace q a (m + 3) (lcbHecke q (m + 3)) := by
  let a₀ : HeckeAlg K q (m + 3) := ↑(heckeOfBraid q (m + 3) (loopSweepRight (m + 3)))
  let b₀ : HeckeAlg K q (m + 3) := ↑(heckeOfBraid q (m + 3) (coxeterBraid (m + 3)))
  let c' : HeckeAlg K q (m + 3) := ↑(heckeOfBraid q (m + 3) (shiftOneBraid (coxeterBraid (m + 2))))
  have hbr3 : lcbBraid3 q m = (TypeAHeckeAlgebra.strandIncl K q (m + 3) (a₀ * b₀) *
      heckeGen q (Fin.last (m + 2))) * TypeAHeckeAlgebra.strandIncl K q (m + 3) c' := by
    rw [lcbBraid3, lcbPartC_eq, map_mul]
    simp only [lcbPartA, lcbPartB, lcbPartC', a₀, b₀, c', mul_assoc]
  have hinner : a₀ * b₀ * c' = lcbHecke q (m + 3) := by
    simp only [a₀, b₀, c', lcbHecke_def, loopedCoxeterBraid_succ_succ, map_mul, Units.val_mul]
  rw [hbr3, jonesOcneanuTrace_mul_comm, ← mul_assoc, ← map_mul,
    jonesOcneanuTrace_stabilize q a hq ha (m + 2), jonesOcneanuTrace_mul_comm, hinner]

/-- Trace evaluation of `lcbBraid5 q m`: `Tr(Braid 5) = (-q⁻¹) * Tr(LCB_{m+3})`. -/
theorem trace_lcbBraid5 {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0) (m : ℕ) :
    jonesOcneanuTrace q a (m + 4) (lcbBraid5 q m) =
      (-(↑q⁻¹ : K)) * jonesOcneanuTrace q a (m + 3) (lcbHecke q (m + 3)) := by
  rw [lcbBraid5_eq_lcbBraid3, trace_lcbBraid3 q a hq ha m]

private theorem strandIncl_inv_heckeUnit {R : Type*} [CommRing R] (q : Rˣ) (k : ℕ)
    (i : Fin (k + 1)) :
    TypeAHeckeAlgebra.strandIncl R q (k + 2)
        (↑(heckeUnit q (n := k + 2) i)⁻¹ : HeckeAlg R q (k + 2)) =
      ↑(heckeUnit q (n := k + 3) i.castSucc)⁻¹ := by
  have hmul : TypeAHeckeAlgebra.strandIncl R q (k + 2) ↑(heckeUnit q (n := k + 2) i)⁻¹ *
      heckeGen q (n := k + 3) i.castSucc = 1 := by
    rw [heckeGen_def, ← TypeAHeckeAlgebra.strandIncl_T_castSucc, ← map_mul, ← heckeGen_def,
      ← val_heckeUnit, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  simpa only [mul_assoc, ← val_heckeUnit, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    mul_one, one_mul] using
    congrArg (· * (↑(heckeUnit q (n := k + 3) i.castSucc)⁻¹ : HeckeAlg R q (k + 3))) hmul

private theorem loopSweepRight_hecke_succ {R : Type*} [CommRing R] (q : Rˣ) (k : ℕ) :
    (heckeOfBraid q (k + 2) (loopSweepRight (k + 2)) : HeckeAlg R q (k + 2)) =
      TypeAHeckeAlgebra.strandIncl R q (k + 1)
          ↑(heckeOfBraid q (k + 1) (loopSweepRight (k + 1))) * heckeGen q (Fin.last k) := by
  simp only [loopSweepRight_succ_succ, map_mul, Units.val_mul, heckeOfBraid_strandIncl,
    heckeOfBraid_braidGen, val_heckeUnit]

private theorem shiftOne_coxeter_hecke_succ {R : Type*} [CommRing R] (q : Rˣ) (k : ℕ) :
    (heckeOfBraid q (k + 3) (shiftOneBraid (coxeterBraid (k + 2))) : HeckeAlg R q (k + 3)) =
      heckeGen q (Fin.last (k + 1)) *
        TypeAHeckeAlgebra.strandIncl R q (k + 2)
          ↑(heckeOfBraid q (k + 2) (shiftOneBraid (coxeterBraid (k + 1)))) := by
  simp only [coxeterBraid_succ_succ, map_mul, Units.val_mul, shiftOneBraid_braidGen,
    Fin.succ_last, shiftOneBraid_strandIncl, heckeOfBraid_strandIncl, heckeOfBraid_braidGen,
    val_heckeUnit]

/-- Trace evaluation of `lcbBraid6 q m`: `Tr(Braid 6) = (q⁻¹)^2 * Tr(LCB_{m+2})`. -/
theorem trace_lcbBraid6 {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0) (m : ℕ) :
    jonesOcneanuTrace q a (m + 4) (lcbBraid6 q m) =
      (↑q⁻¹ : K) ^ 2 * jonesOcneanuTrace q a (m + 2) (lcbHecke q (m + 2)) := by
  let a₀ : HeckeAlg K q (m + 3) := ↑(heckeOfBraid q (m + 3) (loopSweepRight (m + 3)))
  let b' : HeckeAlg K q (m + 3) :=
    TypeAHeckeAlgebra.strandIncl K q (m + 2) ↑(heckeOfBraid q (m + 2) (coxeterBraid (m + 2)))
  let c' : HeckeAlg K q (m + 3) := ↑(heckeOfBraid q (m + 3) (shiftOneBraid (coxeterBraid (m + 2))))
  let u₁ : HeckeAlg K q (m + 3) := ↑(heckeUnit q (n := m + 3) (Fin.last (m + 1)))⁻¹
  let X : HeckeAlg K q (m + 3) := c' * a₀ * heckeGen q (Fin.last (m + 1))
  let Y : HeckeAlg K q (m + 3) := u₁ ^ 2 * b'
  have htr_rot : jonesOcneanuTrace q a (m + 4) (lcbBraid6 q m) =
      jonesOcneanuTrace q a (m + 4) (TypeAHeckeAlgebra.strandIncl K q (m + 3) X *
        heckeGen q (Fin.last (m + 2)) * TypeAHeckeAlgebra.strandIncl K q (m + 3) Y) := by
    change jonesOcneanuTrace q a (m + 4) (_ * lcbPartC' q m) = _
    rw [jonesOcneanuTrace_mul_comm]
    simp only [X, Y, u₁, map_mul, map_pow, heckeGen_def, TypeAHeckeAlgebra.strandIncl_T_castSucc,
      strandIncl_inv_heckeUnit, lcbPartC', lcbPartA, lcbPartB', a₀, b', c', mul_assoc]
  let a'' : HeckeAlg K q (m + 2) := ↑(heckeOfBraid q (m + 2) (loopSweepRight (m + 2)))
  let b'' : HeckeAlg K q (m + 2) := ↑(heckeOfBraid q (m + 2) (coxeterBraid (m + 2)))
  let c'' : HeckeAlg K q (m + 2) := ↑(heckeOfBraid q (m + 2) (shiftOneBraid (coxeterBraid (m + 1))))
  have hcancel : heckeGen q (n := m + 3) (Fin.last (m + 1)) * u₁ = 1 := by
    simp only [u₁, ← val_heckeUnit, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hXY : X * Y = heckeGen q (Fin.last (m + 1)) *
      TypeAHeckeAlgebra.strandIncl K q (m + 2) (c'' * (a'' * b'')) := by
    dsimp [X, Y, a₀, c']
    rw [loopSweepRight_hecke_succ q (m + 1), shiftOne_coxeter_hecke_succ q m]
    simp only [sq, mul_assoc]; rw [← mul_assoc _ u₁, hcancel, one_mul, ← mul_assoc _ u₁, hcancel,
      one_mul]; simp only [b', b'', a'', c'', map_mul]
  have hinner : a'' * b'' * c'' = lcbHecke q (m + 2) := by
    simp only [a'', b'', c'', lcbHecke_def, loopedCoxeterBraid_succ_succ, map_mul, Units.val_mul]
  rw [htr_rot, jonesOcneanuTrace_mul_comm, ← mul_assoc, ← map_mul,
    jonesOcneanuTrace_stabilize q a hq ha (m + 2), jonesOcneanuTrace_mul_comm, hXY,
    jonesOcneanuTrace_mul_comm, jonesOcneanuTrace_stabilize q a hq ha (m + 1),
    jonesOcneanuTrace_mul_comm, hinner]; ring

private theorem lcb_recurrence_coeff {K : Type*} [Field K] (q : Kˣ) :
    (((q : K) - ↑q⁻¹) ^ 2 + 1) * (-(↑q⁻¹ : K)) + (-(↑q⁻¹ : K)) = -(q : K) - (↑q⁻¹ : K) ^ 3 := by
  linear_combination (-(q : K) + 2 * ↑q⁻¹) * q.mul_inv

/-- Second-order linear recurrence for the Jones–Ocneanu trace of looped Coxeter braids:
`Tr(LCB_{m+4}) = (-q - q⁻³) * Tr(LCB_{m+3}) - (q⁻¹)^2 * Tr(LCB_{m+2})`. -/
theorem trace_loopedCoxeterBraid_recurrence {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0) (m : ℕ) :
    jonesOcneanuTrace q a (m + 4) (lcbHecke q (m + 4)) =
      (-(q : K) - (↑q⁻¹ : K) ^ 3) * jonesOcneanuTrace q a (m + 3) (lcbHecke q (m + 3)) -
        (↑q⁻¹ : K) ^ 2 * jonesOcneanuTrace q a (m + 2) (lcbHecke q (m + 2)) := by
  rw [lcbHecke_step4, map_sub, map_add, map_smul, smul_eq_mul,
    trace_lcbBraid3 q a hq ha m, trace_lcbBraid5 q a hq ha m, trace_lcbBraid6 q a hq ha m]
  linear_combination jonesOcneanuTrace q a (m + 3) (lcbHecke q (m + 3)) * lcb_recurrence_coeff q

/-! ### Base Cases and HOMFLY Polynomial of Looped Coxeter Braids -/

private theorem trace_heckeGen_two_zero {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0) :
    jonesOcneanuTrace q a 2 (heckeGen q (n :=
      2) (0 : Fin 1)) = (-(↑q⁻¹ : K)) * joLoopFactor q a := by
  have h0 : heckeGen q (n := 2) (0 : Fin 1) =
      TypeAHeckeAlgebra.strandIncl K q 1 1 * heckeGen q (Fin.last 0) := by
    rw [map_one, one_mul, Subsingleton.elim (0 : Fin 1) (Fin.last 0)]
  rw [h0, jonesOcneanuTrace_stabilize q a hq ha 0 1, jonesOcneanuTrace_one_one]

/-- Base-case evaluation of the Jones–Ocneanu trace of the `2`-strand looped Coxeter braid
`σ_0^2`. -/
theorem trace_loopedCoxeterBraid_two {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0) :
    jonesOcneanuTrace q a 2 (lcbHecke q 2) =
      ((q : K) - ↑q⁻¹) * (-(↑q⁻¹ : K)) * joLoopFactor q a + joLoopFactor q a ^ 2 := by
  have h2 : lcbHecke q 2 = heckeGen q (n := 2) (0 : Fin 1) * heckeGen q (n := 2) (0 : Fin 1) := by
    rw [lcbHecke_def, loopedCoxeterBraid_two, sq, map_mul, Units.val_mul, heckeOfBraid_braidGen,
      val_heckeUnit]
  rw [h2, heckeGen_mul_self, map_add, map_smul, smul_eq_mul, trace_heckeGen_two_zero q a hq ha,
    jonesOcneanuTrace_one]; ring

/-- Base-case evaluation of the Jones–Ocneanu trace of the `3`-strand looped Coxeter braid. -/
theorem trace_loopedCoxeterBraid_three {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0) :
    jonesOcneanuTrace q a 3 (lcbHecke q 3) =
      (((q : K) - ↑q⁻¹) ^ 3 + 2 * ((q : K) - ↑q⁻¹)) * (↑q⁻¹ : K) ^ 2 * joLoopFactor q a +
        (((q : K) - ↑q⁻¹) ^ 2 + 1) * (-(↑q⁻¹ : K)) * joLoopFactor q a ^ 2 := by
  let t0 : HeckeAlg K q 3 := heckeGen q (n := 3) (0 : Fin 2)
  let t1 : HeckeAlg K q 3 := heckeGen q (n := 3) (1 : Fin 2)
  have h0 : t0 = TypeAHeckeAlgebra.strandIncl K q 2 (heckeGen q (n := 2) (0 : Fin 1)) := by
    simp only [t0, heckeGen_def, TypeAHeckeAlgebra.strandIncl_T]; rfl
  have htr_t0 : jonesOcneanuTrace q a 3 t0 = (-(↑q⁻¹ : K)) * joLoopFactor q a ^ 2 := by
    rw [h0, jonesOcneanuTrace_strandIncl, trace_heckeGen_two_zero q a hq ha]; ring
  have htr_t1 : jonesOcneanuTrace q a 3 t1 = (-(↑q⁻¹ : K)) * joLoopFactor q a ^ 2 := by
    rw [show t1 = TypeAHeckeAlgebra.strandIncl K q 2 1 * heckeGen q (Fin.last 1) by
      simp only [map_one, one_mul]; rfl, jonesOcneanuTrace_stabilize q a hq ha 1 1,
      jonesOcneanuTrace_one]
  have htr_t0t1 : jonesOcneanuTrace q a 3 (t0 * t1) = (↑q⁻¹ : K) ^ 2 * joLoopFactor q a := by
    rw [h0, show t1 = heckeGen q (Fin.last 1) from rfl, jonesOcneanuTrace_stabilize q a hq ha 1,
      trace_heckeGen_two_zero q a hq ha]; ring
  have htr_t1t0t1 : jonesOcneanuTrace q a 3 (t1 * t0 * t1) =
      ((q : K) - ↑q⁻¹) * (↑q⁻¹ : K) ^ 2 * joLoopFactor q a +
        (-(↑q⁻¹ : K)) * joLoopFactor q a ^ 2 := by
    rw [jonesOcneanuTrace_mul_comm, ← mul_assoc, heckeGen_mul_self q (n := 3) (1 : Fin 2),
      add_mul, smul_mul_assoc, one_mul, map_add, map_smul, smul_eq_mul,
      jonesOcneanuTrace_mul_comm q a 3 t1 t0, htr_t0t1, htr_t0]; ring
  have hb : loopedCoxeterBraid 3 =
      BraidGroup.strandIncl (braidGen (n := 2) 0) * braidGen (n := 3) 1 *
        (braidGen (n := 3) 1 * BraidGroup.strandIncl (braidGen (n := 2) 0)) *
        braidGen (n := 3) 1 := by
    rw [loopedCoxeterBraid_succ_succ 1, loopSweepRight_succ_succ 1, loopSweepRight_succ_succ 0,
      loopSweepRight_one, coxeterBraid_succ_succ 1, coxeterBraid_succ_succ 0, coxeterBraid_one,
      map_one, one_mul, mul_one, shiftOneBraid_braidGen]; rfl
  have hlcb : lcbHecke q 3 = t0 * (t1 * t1) * t0 * t1 := by
    rw [lcbHecke_def, hb]
    simp only [t0, t1, map_mul, Units.val_mul, heckeOfBraid_strandIncl, heckeOfBraid_braidGen,
      val_heckeUnit, heckeGen_def, TypeAHeckeAlgebra.strandIncl_T_castSucc, mul_assoc]; rfl
  have h3 : lcbHecke q 3 = ((q : K) - ↑q⁻¹) • (t0 * t1 * t0 * t1) + (t0 * t0 * t1) := by
    rw [hlcb, heckeGen_mul_self q (n := 3) (1 : Fin 2), mul_add, add_mul, add_mul, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, mul_one]
  have hbraid : t0 * t1 * t0 = t1 * t0 * t1 := heckeGen_braid q (Or.inl rfl)
  rw [h3, map_add, map_smul, smul_eq_mul, hbraid, mul_assoc (t1 * t0) t1 t1,
    heckeGen_mul_self q (n := 3) (1 : Fin 2), mul_add, mul_smul_comm, mul_one, map_add, map_smul,
    smul_eq_mul]
  change ((q : K) - ↑q⁻¹) * (((q : K) - ↑q⁻¹) * jonesOcneanuTrace q a 3 (t1 * t0 * t1) +
    jonesOcneanuTrace q a 3 (t1 * t0)) + jonesOcneanuTrace q a 3 (t0 * t0 * t1) = _
  rw [htr_t1t0t1, jonesOcneanuTrace_mul_comm q a 3 t1 t0,
    heckeGen_mul_self q (n := 3) (0 : Fin 2), add_mul, smul_mul_assoc, one_mul, map_add, map_smul,
    smul_eq_mul, htr_t0t1, htr_t1]; ring

/-- Writhe-normalized HOMFLY polynomial of the closure of `loopedCoxeterBraid (k + 2)` on
`n = k + 2` strands. -/
theorem paperHomfly_loopedCoxeterBraid {K : Type*} [Field K] (q a : Kˣ) (k : ℕ) :
    paperHomfly q a ⟨k + 1, loopedCoxeterBraid (k + 2)⟩ =
      ((q : K) * ↑a⁻¹) ^ (k + 2) * (-(a : K)) ^ (3 * ((k + 2 : ℕ) : ℤ) - 4) *
        jonesOcneanuTrace q a (k + 2) (lcbHecke q (k + 2)) := by
  rw [paperHomfly_def, closedBraidWrithe_loopedCoxeterBraid, lcbHecke_def]

/-- Literal writhe-inverted formula `paperHomflyRaw` evaluated on `loopedCoxeterBraid (k + 2)`,
carrying `(-a)^{-(3n-4)}` instead of `(-a)^{3n-4}`. -/
theorem paperHomflyRaw_loopedCoxeterBraid {K : Type*} [Field K] (q a : Kˣ) (k : ℕ) :
    paperHomflyRaw q a ⟨k + 1, loopedCoxeterBraid (k + 2)⟩ =
      ((q : K) * ↑a⁻¹) ^ (k + 2) * (-(a : K)) ^ (-(3 * ((k + 2 : ℕ) : ℤ) - 4)) *
        jonesOcneanuTrace q a (k + 2) (lcbHecke q (k + 2)) := by
  rw [paperHomflyRaw_def, closedBraidWrithe_loopedCoxeterBraid, lcbHecke_def]

/-- Over `ℚ` at `q = 2`, `a = 3`, the literal writhe-inverted expression `paperHomflyRaw`
disagrees with `paperHomfly` on the `2`-strand looped Coxeter braid (`n = 2`, `3n - 4 = 2 ≠ -2`). -/
theorem paperHomflyRaw_loopedCoxeterBraid_ne_paperHomfly :
    paperHomflyRaw (Units.mk0 (2 : ℚ) (by norm_num)) (Units.mk0 (3 : ℚ) (by norm_num))
        ⟨1, loopedCoxeterBraid 2⟩ ≠
      paperHomfly (Units.mk0 (2 : ℚ) (by norm_num)) (Units.mk0 (3 : ℚ) (by norm_num))
        ⟨1, loopedCoxeterBraid 2⟩ := by
  let q : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  let a : ℚˣ := Units.mk0 (3 : ℚ) (by norm_num)
  have hq : 1 - (q : ℚ) ^ 2 ≠ 0 := by norm_num [q]
  have ha : 1 - (a : ℚ) ^ 2 ≠ 0 := by norm_num [a]
  rw [paperHomflyRaw_loopedCoxeterBraid q a 0, paperHomfly_loopedCoxeterBraid q a 0,
    trace_loopedCoxeterBraid_two q a hq ha, joLoopFactor_def]
  norm_num [q, a]

/-! ### Section 3 & 3.1: Literal Figure 17 Looped Coxeter Braid -/

/-- The literal Figure 17 looped Coxeter braid on `n` strands (`n ≥ 2` gives `n = k + 2`), with the
outer unknot loop on the rightmost strand `k + 1` wrapping around the inner `(k + 1)`-strand
Coxeter braid. -/
def paperLoopedCoxeterBraid : (n : ℕ) → BraidGrp n
  | 0 => 1
  | 1 => 1
  | k + 2 =>
    BraidGroup.strandIncl (coxeterBraid (k + 1)) * coxeterBraid (k + 2) * loopSweepRight (k + 2)

/-- On `0` strands, `paperLoopedCoxeterBraid` is `1`. -/
@[simp] theorem paperLoopedCoxeterBraid_zero : paperLoopedCoxeterBraid 0 = 1 := (rfl)

/-- On `1` strand, `paperLoopedCoxeterBraid` is `1`. -/
@[simp] theorem paperLoopedCoxeterBraid_one : paperLoopedCoxeterBraid 1 = 1 := (rfl)

private theorem paperLoopedCoxeterBraid_succ_succ (k : ℕ) :
    paperLoopedCoxeterBraid (k + 2) =
      BraidGroup.strandIncl (coxeterBraid (k + 1)) * coxeterBraid (k + 2) *
        loopSweepRight (k + 2) := (rfl)

/-- On `2` strands, `paperLoopedCoxeterBraid 2` is `σ_0 ^ 2`, presenting the positive Hopf link. -/
theorem paperLoopedCoxeterBraid_two :
    paperLoopedCoxeterBraid 2 = braidGen (n := 2) 0 ^ 2 := by
  rw [paperLoopedCoxeterBraid_succ_succ 0, coxeterBraid_one, map_one, one_mul,
    coxeterBraid_succ_succ 0, loopSweepRight_succ_succ 0, coxeterBraid_one, loopSweepRight_one,
    map_one, mul_one, one_mul, sq]; rfl

private theorem permHom_coxeterBraid_mul_loopSweepRight (k : ℕ) :
    BraidGroup.permHom (k + 2) (coxeterBraid (k + 2) * loopSweepRight (k + 2)) = 1 := by
  have h := permHom_loopSweepRight_mul_coxeterBraid k
  rw [map_mul] at h; rw [map_mul, eq_inv_of_mul_eq_one_right h, inv_mul_cancel]

/-- The outer loop strand `Fin.last (k + 1)` of `paperLoopedCoxeterBraid (k + 2)` closes onto
itself. -/
theorem permHom_paperLoopedCoxeterBraid_last (k : ℕ) :
    BraidGroup.permHom (k + 2) (paperLoopedCoxeterBraid (k + 2)) (Fin.last (k + 1)) =
      Fin.last (k + 1) := by
  rw [paperLoopedCoxeterBraid_succ_succ, mul_assoc, map_mul, Equiv.Perm.mul_apply,
    permHom_coxeterBraid_mul_loopSweepRight, Equiv.Perm.one_apply,
    BraidGroup.permHom_strandIncl_last]

/-- The inner `k + 1` strands of `paperLoopedCoxeterBraid (k + 2)` undergo the lower Coxeter
permutation. -/
theorem permHom_paperLoopedCoxeterBraid_castSucc (k : ℕ) (i : Fin (k + 1)) :
    BraidGroup.permHom (k + 2) (paperLoopedCoxeterBraid (k + 2)) i.castSucc =
      (BraidGroup.permHom (k + 1) (coxeterBraid (k + 1)) i).castSucc := by
  rw [paperLoopedCoxeterBraid_succ_succ, mul_assoc, map_mul, Equiv.Perm.mul_apply,
    permHom_coxeterBraid_mul_loopSweepRight, Equiv.Perm.one_apply,
    BraidGroup.permHom_strandIncl_castSucc]

/-- The closure of `paperLoopedCoxeterBraid (k + 2)` has `2` components. -/
theorem closedBraidComponentCount_paperLoopedCoxeterBraid (k : ℕ) :
    closedBraidComponentCount ⟨k + 1, paperLoopedCoxeterBraid (k + 2)⟩ = 2 := by
  have horb := orbitCount_add_one_eq_of_semiconj
    (f := (Fin.castSucc : Fin (k + 1) → Fin (k + 2))) (p := Fin.last (k + 1))
    (σ := BraidGroup.permHom (k + 1) (coxeterBraid (k + 1)))
    (τ := BraidGroup.permHom (k + 2) (paperLoopedCoxeterBraid (k + 2)))
    (Fin.castSucc_injective _) (fun i ↦ Fin.castSucc_ne_last i)
    (fun y hy ↦ Fin.eq_castSucc_of_ne_last hy)
    (fun i ↦ (permHom_paperLoopedCoxeterBraid_castSucc k i).symm)
  have hinner := closedBraidComponentCount_coxeterBraid k
  rw [closedBraidComponentCount_def, componentCount_eq_orbitCount] at hinner ⊢
  rw [← horb, hinner]

/-- The literal Figure 17 looped Coxeter braid on `n = k + 2` strands has writhe `3n - 4`. -/
theorem closedBraidWrithe_paperLoopedCoxeterBraid (k : ℕ) :
    closedBraidWrithe ⟨k + 1, paperLoopedCoxeterBraid (k + 2)⟩ = 3 * ((k + 2 : ℕ) : ℤ) - 4 := by
  have hmul : closedBraidWrithe ⟨k + 1, paperLoopedCoxeterBraid (k + 2)⟩ =
      closedBraidWrithe ⟨k + 1, BraidGroup.strandIncl (coxeterBraid (k + 1))⟩ +
        closedBraidWrithe ⟨k + 1, coxeterBraid (k + 2)⟩ +
        closedBraidWrithe ⟨k + 1, loopSweepRight (k + 2)⟩ := by
    simp only [paperLoopedCoxeterBraid_succ_succ, closedBraidWrithe_def, map_mul, toAdd_mul]
  rw [hmul, closedBraidWrithe_strandIncl, closedBraidWrithe_coxeterBraid k,
    closedBraidWrithe_coxeterBraid (k + 1), closedBraidWrithe_loopSweepRight (k + 1)]
  push_cast; ring

private theorem coxeterBraid_mul_braidGen_succ :
    ∀ {k : ℕ} (i : Fin k),
      coxeterBraid (k + 2) * braidGen (n := k + 2) i.succ =
        braidGen (n := k + 2) i.castSucc * coxeterBraid (k + 2)
  | 0, i => i.elim0
  | k + 1, i => by
    by_cases hlast : i = Fin.last k
    · subst hlast
      let a : BraidGrp (k + 3) := braidGen (Fin.last (k + 1))
      let b : BraidGrp (k + 3) := braidGen (Fin.last k).castSucc
      let c : BraidGrp (k + 3) :=
        BraidGroup.strandIncl (BraidGroup.strandIncl (coxeterBraid (k + 1)))
      have hcomm : a * c = c * a := by
        simpa only [a, c, ← braidGen_def] using
          (BraidGroup.commute_sigma_last_strandIncl_strandIncl (coxeterBraid (k + 1))).eq
      have hbraid : a * b * a = b * a * b := braidGen_braid (Or.inr (by simp))
      have hlhs : coxeterBraid (k + 3) = a * (b * c) := by
        rw [coxeterBraid_succ_succ (k + 1), coxeterBraid_succ_succ k, map_mul,
          strandIncl_braidGen (k := k + 1)]
      rw [hlhs, Fin.succ_last]
      calc a * (b * c) * a = a * b * (c * a) := by simp only [mul_assoc]
        _ = a * b * a * c := by rw [← hcomm, ← mul_assoc]
        _ = b * a * b * c := by rw [hbraid]
        _ = b * (a * (b * c)) := by simp only [mul_assoc]
    · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hlast
      have hcomm : braidGen (n := k + 3) (Fin.last (k + 1)) *
          braidGen (n := k + 3) j.castSucc.castSucc =
          braidGen (n := k + 3) j.castSucc.castSucc *
            braidGen (n := k + 3) (Fin.last (k + 1)) := braidGen_comm (Or.inr (by simp))
      rw [coxeterBraid_succ_succ (k + 1), ← Fin.castSucc_succ, ← strandIncl_braidGen (k := k + 1),
        mul_assoc, ← map_mul, coxeterBraid_mul_braidGen_succ j, map_mul,
        strandIncl_braidGen (k := k + 1), ← mul_assoc, hcomm, mul_assoc,
        ← coxeterBraid_succ_succ (k + 1)]

/-- Conjugating a shifted `(k + 1)`-strand braid past `coxeterBraid (k + 2)` yields its lower
strand inclusion. -/
theorem coxeterBraid_mul_shiftOneBraid {k : ℕ} (b : BraidGrp (k + 1)) :
    coxeterBraid (k + 2) * shiftOneBraid b = BraidGroup.strandIncl b * coxeterBraid (k + 2) := by
  induction b using BraidGroup.sigma_induction_on with
  | sigma i =>
    rw [shiftOneBraid_sigma, BraidGroup.strandIncl_sigma, ← braidGen_def, ← braidGen_def]
    exact coxeterBraid_mul_braidGen_succ i
  | one => simp
  | mul b₁ b₂ h₁ h₂ => rw [map_mul, map_mul, ← mul_assoc, h₁, mul_assoc, h₂, ← mul_assoc]
  | inv b h =>
    rw [map_inv, map_inv, mul_inv_eq_iff_eq_mul, mul_assoc, h, ← mul_assoc, inv_mul_cancel, one_mul]

/-- Conjugating `paperLoopedCoxeterBraid (k + 2)` by `loopSweepRight (k + 2)` yields
`loopedCoxeterBraid (k + 2)`. -/
theorem loopSweepRight_conj_paperLoopedCoxeterBraid (k : ℕ) :
    loopSweepRight (k + 2) * paperLoopedCoxeterBraid (k + 2) * (loopSweepRight (k + 2))⁻¹ =
      loopedCoxeterBraid (k + 2) := by
  simp only [paperLoopedCoxeterBraid_succ_succ, mul_assoc, mul_inv_cancel, mul_one]
  rw [← coxeterBraid_mul_shiftOneBraid, ← mul_assoc, loopedCoxeterBraid_succ_succ]

/-- `paperLoopedCoxeterBraid (k + 2)` and `loopedCoxeterBraid (k + 2)` are Markov equivalent. -/
theorem markovEquiv_paperLoopedCoxeterBraid_loopedCoxeterBraid (k : ℕ) :
    MarkovEquiv ⟨k + 1, paperLoopedCoxeterBraid (k + 2)⟩
      ⟨k + 1, loopedCoxeterBraid (k + 2)⟩ := by
  rw [← loopSweepRight_conj_paperLoopedCoxeterBraid]
  exact (IsMarkovMove.conj _ _).markovEquiv.symm

private theorem coxeterBraid_eq_shiftOneBraid_mul_zero :
    ∀ k : ℕ, coxeterBraid (k + 2) =
      shiftOneBraid (coxeterBraid (k + 1)) * braidGen (0 : Fin (k + 1))
  | 0 => by
    rw [coxeterBraid_succ_succ 0, coxeterBraid_one, map_one, map_one, mul_one, one_mul]
    exact congrArg braidGen (Fin.ext rfl)
  | k + 1 => by
    have hz : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
    conv_lhs =>
      rw [coxeterBraid_succ_succ (k + 1), coxeterBraid_eq_shiftOneBraid_mul_zero k, map_mul,
        strandIncl_braidGen (k := k + 1), hz, ← mul_assoc, ← Fin.succ_last,
        ← shiftOneBraid_braidGen (k := k + 1) (Fin.last k), ← shiftOneBraid_strandIncl, ← map_mul,
        ← coxeterBraid_succ_succ k]

private theorem loopSweepRight_eq_zero_mul_shiftOneBraid :
    ∀ k : ℕ, loopSweepRight (k + 2) =
      braidGen (0 : Fin (k + 1)) * shiftOneBraid (loopSweepRight (k + 1))
  | 0 => by
    rw [loopSweepRight_succ_succ 0, loopSweepRight_one, map_one, map_one, one_mul, mul_one]
    exact congrArg braidGen (Fin.ext rfl)
  | k + 1 => by
    have hz : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
    conv_lhs =>
      rw [loopSweepRight_succ_succ (k + 1), loopSweepRight_eq_zero_mul_shiftOneBraid k, map_mul,
        strandIncl_braidGen (k := k + 1), hz, mul_assoc, ← Fin.succ_last,
        ← shiftOneBraid_braidGen (k := k + 1) (Fin.last k), ← shiftOneBraid_strandIncl, ← map_mul,
        ← loopSweepRight_succ_succ k]

/-- The image of `paperLoopedCoxeterBraid n` in the type-A Hecke algebra `HeckeAlg R q n`. -/
def paperLcbHecke {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) : HeckeAlg R q n :=
  ↑(heckeOfBraid q n (paperLoopedCoxeterBraid n))

/-- Defining equation for `paperLcbHecke`. -/
theorem paperLcbHecke_def {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) :
    paperLcbHecke q n = ↑(heckeOfBraid q n (paperLoopedCoxeterBraid n)) := (rfl)

private def paperLcbPartA {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) : HeckeAlg R q (m + 4) :=
  ↑(heckeOfBraid q (m + 4) (BraidGroup.strandIncl (coxeterBraid (m + 3))))

private def paperLcbPartB {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) : HeckeAlg R q (m + 4) :=
  ↑(heckeOfBraid q (m + 4) (shiftOneBraid (coxeterBraid (m + 3))))

private def paperLcbPartC {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) : HeckeAlg R q (m + 4) :=
  ↑(heckeOfBraid q (m + 4) (shiftOneBraid (loopSweepRight (m + 3))))

/-- Intermediate Figure 17 Hecke element with `T_0^2` replaced by `T_0`. -/
def paperLcbBraid2 {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) : HeckeAlg R q (m + 4) :=
  paperLcbPartA q m * paperLcbPartB q m * heckeGen q (0 : Fin (m + 3)) * paperLcbPartC q m

/-- Intermediate Figure 17 Hecke element obtained by smoothing `T_0` in `paperLcbBraid2 q m`. -/
def paperLcbBraid3 {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) : HeckeAlg R q (m + 4) :=
  paperLcbPartA q m * paperLcbPartB q m * paperLcbPartC q m

/-- Intermediate Figure 17 Hecke element with `T_0` replaced by `T_0⁻¹`. -/
def paperLcbBraid4 {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) : HeckeAlg R q (m + 4) :=
  paperLcbPartA q m * paperLcbPartB q m *
    ↑(heckeUnit q (n := m + 4) (0 : Fin (m + 3)))⁻¹ * paperLcbPartC q m

/-- Intermediate Figure 17 Hecke element with `T_1` inserted after `T_0⁻¹`. -/
def paperLcbBraid5 {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) : HeckeAlg R q (m + 4) :=
  paperLcbPartA q m * paperLcbPartB q m *
    (↑(heckeUnit q (n := m + 4) (0 : Fin (m + 3)))⁻¹ : HeckeAlg R q (m + 4)) *
    heckeGen q (1 : Fin (m + 3)) * paperLcbPartC q m

/-- Intermediate Figure 17 Hecke element with `T_1⁻¹` inserted after `T_0⁻¹`. -/
def paperLcbBraid6 {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) : HeckeAlg R q (m + 4) :=
  paperLcbPartA q m * paperLcbPartB q m *
    ↑(heckeUnit q (n := m + 4) (0 : Fin (m + 3)))⁻¹ *
    ↑(heckeUnit q (n := m + 4) (1 : Fin (m + 3)))⁻¹ * paperLcbPartC q m

private theorem paperLcbHecke_eq_mul_sq {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) :
    paperLcbHecke q (m + 4) = paperLcbPartA q m * paperLcbPartB q m *
      (heckeGen q (0 : Fin (m + 3)) * heckeGen q (0 : Fin (m + 3))) * paperLcbPartC q m := by
  rw [paperLcbHecke_def, paperLoopedCoxeterBraid_succ_succ (m + 2),
    coxeterBraid_eq_shiftOneBraid_mul_zero (m + 2), loopSweepRight_eq_zero_mul_shiftOneBraid (m +
      2)]
  simp only [map_mul, Units.val_mul, heckeOfBraid_braidGen, val_heckeUnit, paperLcbPartA,
    paperLcbPartB, paperLcbPartC, mul_assoc]

/-- First Figure 17 Hecke algebra reduction step:
`paperLcbHecke q (m + 4) = ((q : R) - ↑q⁻¹) • paperLcbBraid2 q m + paperLcbBraid3 q m`. -/
theorem paperLcbHecke_step1 {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) :
    paperLcbHecke q (m + 4) = ((q : R) - ↑q⁻¹) • paperLcbBraid2 q m + paperLcbBraid3 q m := by
  rw [paperLcbHecke_eq_mul_sq, heckeGen_mul_self, mul_add, add_mul, mul_smul_comm,
    smul_mul_assoc, mul_one]; rfl

/-- Second Figure 17 Hecke algebra reduction step. -/
theorem paperLcbHecke_step2 {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) :
    ((q : R) - ↑q⁻¹) • paperLcbBraid2 q m =
      ((q : R) - ↑q⁻¹) ^ 2 • paperLcbBraid3 q m + ((q : R) - ↑q⁻¹) • paperLcbBraid4 q m := by
  have hgen : heckeGen q (n := m + 4) (0 : Fin (m + 3)) =
      ((q : R) - ↑q⁻¹) • 1 + ↑(heckeUnit q (n := m + 4) (0 : Fin (m + 3)))⁻¹ := by
    rw [← heckeGen_sub_inv q (n := m + 4) (0 : Fin (m + 3)), sub_add_cancel]
  have hbr2 : paperLcbBraid2 q m = ((q : R) - ↑q⁻¹) • paperLcbBraid3 q m + paperLcbBraid4 q m := by
    rw [paperLcbBraid2, hgen, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one]; rfl
  rw [hbr2, smul_add, smul_smul, sq]

/-- Third Figure 17 Hecke algebra reduction step. -/
theorem paperLcbHecke_step3 {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) :
    ((q : R) - ↑q⁻¹) • paperLcbBraid4 q m = paperLcbBraid5 q m - paperLcbBraid6 q m := by
  have h := congrArg (fun x ↦
    (paperLcbPartA q m * paperLcbPartB q m *
      (↑(heckeUnit q (n := m + 4) (0 : Fin (m + 3)))⁻¹ : HeckeAlg R q (m + 4))) * x *
      paperLcbPartC q m) (heckeGen_sub_inv q (n := m + 4) (1 : Fin (m + 3)))
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one] at h
  rw [paperLcbBraid4, paperLcbBraid5, paperLcbBraid6]; exact h.symm

/-- Combined Figure 17 Hecke algebra identity expressing `paperLcbHecke q (m + 4)` in terms of
`paperLcbBraid3 q m`, `paperLcbBraid5 q m`, and `paperLcbBraid6 q m`. -/
theorem paperLcbHecke_step4 {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) :
    paperLcbHecke q (m + 4) =
      (((q : R) - ↑q⁻¹) ^ 2 + 1) • paperLcbBraid3 q m +
        paperLcbBraid5 q m - paperLcbBraid6 q m := by
  rw [paperLcbHecke_step1, paperLcbHecke_step2, paperLcbHecke_step3, add_smul, one_smul]; abel

/-! ### Trace Symmetries and Figure 17 Trace / HOMFLY Evaluation -/

/-- The tail-inclusion embedding multiplies the Jones–Ocneanu trace by `joLoopFactor q a`. -/
theorem jonesOcneanuTrace_tailIncl {K : Type*} [Field K] (q a : Kˣ) (n : ℕ)
    (x : HeckeAlg K q n) :
    jonesOcneanuTrace q a (n + 1) (TypeAHeckeAlgebra.tailIncl q n x) =
      joLoopFactor q a * jonesOcneanuTrace q a n x := by
  rw [← TypeAHeckeAlgebra.strandCycleConj_strandIncl, TypeAHeckeAlgebra.strandCycleConj_apply,
    jonesOcneanuTrace_mul_comm, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_mul, jonesOcneanuTrace_strandIncl]

section TraceSymmetries

open InfiniteTypeAHeckeAlgebra in
private theorem isMarkovTrace_map_T_zero_mul_shift {R : Type*} [CommRing R] {q : Rˣ} {z : R}
    {τ : InfiniteTypeAHeckeAlgebra R q →ₗ[R] R} (hτ : IsMarkovTrace z τ) :
    ∀ (n : ℕ) (x : InfiniteTypeAHeckeAlgebra R q),
      x ∈ stage R q (n + 1) → τ (T q 0 * shift R q 1 x) = z * τ x
  | 0, x, hx => by
    rw [stage_eq_bot_of_le_one le_rfl, Algebra.mem_bot] at hx
    obtain ⟨r, rfl⟩ := hx
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul,
      map_smul, smul_eq_mul, smul_eq_mul, ← one_mul (T q 0), hτ.map_mul_T (Subalgebra.one_mem _),
      hτ.map_one, mul_one, mul_one, mul_comm]
  | n + 1, x, hx => by
    let c := (cosetEquiv R q (n + 1)).symm ⟨x, hx⟩
    have hx_eq : x = ∑ m : Fin (n + 2),
        (c m : InfiniteTypeAHeckeAlgebra R q) * cosetRep q (n + 1) m := by
      rw [← coe_cosetEquiv_apply, show cosetEquiv R q (n + 1) c = ⟨x, hx⟩ from
        LinearEquiv.apply_symm_apply _ _]
    rw [hx_eq, map_sum, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    let b : InfiniteTypeAHeckeAlgebra R q := c m
    have hb : b ∈ stage R q (n + 1) := (c m).2
    rcases Fin.eq_castSucc_or_eq_last m with ⟨j, rfl⟩ | rfl
    · have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
      have ha : T q 0 * shift R q 1 b ∈ stage R q (n + 2) :=
        Subalgebra.mul_mem _ (T_mem_stage (by omega)) (shift_mem_stage 1 hb)
      have hcos : cosetRep (R := R) q n j ∈ stage R q (n + 1) := cosetRep_mem_stage n j
      have hscos : shift R q 1 (cosetRep (R := R) q n j) ∈ stage R q (n + 2) :=
        shift_mem_stage 1 hcos
      have ih := isMarkovTrace_map_T_zero_mul_shift hτ n (b * cosetRep q n j)
        (Subalgebra.mul_mem _ hb hcos)
      rw [Fin.val_castSucc, cosetRep_succ hj, map_mul (shift R q 1), map_mul (shift R q 1),
        shift_T, ← mul_assoc _ (T q (n + 1)), ← mul_assoc (T q 0), ← mul_assoc (T q 0),
        hτ.map_mul_T_mul ha hscos, hτ.map_mul_comm, mul_assoc (T q 0), ← map_mul (shift R q 1), ih,
        hτ.map_mul_comm b, ← hτ.map_mul_T_mul hb hcos, mul_assoc b]
    · simp only [Fin.val_last, cosetRep_self, mul_one]
      exact isMarkovTrace_map_T_zero_mul_shift hτ n b hb

end TraceSymmetries

/-- Left stabilization by `T_0` on a tail-included element multiplies the Jones–Ocneanu trace by
`-q⁻¹`. -/
theorem jonesOcneanuTrace_T_zero_mul_tailIncl {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0) (n : ℕ) (x : HeckeAlg K q (n + 1)) :
    jonesOcneanuTrace q a (n + 2)
        (heckeGen q (n := n + 2) (0 : Fin (n + 1)) * TypeAHeckeAlgebra.tailIncl q (n + 1) x) =
      (-(↑q⁻¹ : K)) * jonesOcneanuTrace q a (n + 1) x := by
  have hx : TypeAHeckeAlgebra.toInfinite K q (n + 1) x ∈
      InfiniteTypeAHeckeAlgebra.stage K q (n + 1) := by
    rw [← TypeAHeckeAlgebra.range_toInfinite]; exact ⟨x, rfl⟩
  have hT := isMarkovTrace_map_T_zero_mul_shift
    (InfiniteTypeAHeckeAlgebra.isMarkovTrace_ocneanuTrace (q := q) (joMarkovParam q a)) n _ hx
  have hmul : joLoopFactor q a * joMarkovParam q a = -(↑q⁻¹ : K) := by
    rw [joLoopFactor_def, joMarkovParam_def]; simp only [Units.val_inv_eq_inv_val]
    field_simp [hq, ha, q.ne_zero]; ring
  simp only [jonesOcneanuTrace_def, heckeGen_def, map_mul, TypeAHeckeAlgebra.toInfinite_T,
    Fin.val_zero, TypeAHeckeAlgebra.toInfinite_tailIncl, hT, pow_succ']
  rw [← hmul]; ring

section Rot180

open TypeAHeckeAlgebra

private def strandReflectHom {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) :
    HeckeAlg R q n →ₐ[R] HeckeAlg R q n :=
  lift (fun i ↦ T q i.rev) (fun _ ↦ T_mul_self _)
    (fun {i j} h ↦ T_braid (.inr (by simp [Fin.val_rev]; omega)))
    (fun {i j} h ↦ (commute_T (.inr (by simp [Fin.val_rev]; omega))).eq)

private def strandReflect {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) :
    HeckeAlg R q n ≃ₐ[R] HeckeAlg R q n :=
  AlgEquiv.ofAlgHom (strandReflectHom q n) (strandReflectHom q n)
    (hom_ext fun i ↦ by simp [strandReflectHom])
    (hom_ext fun i ↦ by simp [strandReflectHom])

private theorem strandReflect_T {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    strandReflect q n (T q i) = T q i.rev :=
  lift_T ..

private theorem strandReflect_strandReflect {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ)
    (x : HeckeAlg R q n) : strandReflect q n (strandReflect q n x) = x :=
  (strandReflect q n).symm_apply_apply x

private def reverseOp {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) :
    HeckeAlg R q n →ₐ[R] (HeckeAlg R q n)ᵐᵒᵖ :=
  lift (fun i ↦ MulOpposite.op (T q i))
    (fun i ↦ MulOpposite.unop_injective (by simp [T_mul_self]))
    (fun {i j} h ↦ MulOpposite.unop_injective (by simpa [mul_assoc] using T_braid (.inl h)))
    (fun {i j} h ↦ MulOpposite.unop_injective (commute_T (.inl h)).eq.symm)

private def reverse {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) :
    HeckeAlg R q n →ₗ[R] HeckeAlg R q n :=
  (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ (reverseOp q n).toLinearMap

private theorem reverse_T {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    reverse q n (T q i) = T q i :=
  MulOpposite.op_injective (lift_T (q := q) ..)

private theorem reverse_algebraMap {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) (r : R) :
    reverse q n (algebraMap R (HeckeAlg R q n) r) = algebraMap R _ r :=
  MulOpposite.op_injective ((reverseOp q n).commutes r)

@[simp]
private theorem reverse_one {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) :
    reverse q n (1 : HeckeAlg R q n) = 1 :=
  MulOpposite.op_injective (map_one (reverseOp q n))

private theorem reverse_mul {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ)
    (x y : HeckeAlg R q n) : reverse q n (x * y) = reverse q n y * reverse q n x :=
  MulOpposite.op_injective (map_mul (reverseOp q n) x y)

private theorem reverse_reverse {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ)
    (x : HeckeAlg R q n) : reverse q n (reverse q n x) = x := by
  have h : (AlgHom.opComm (reverseOp q n)).comp (reverseOp q n) = AlgHom.id R _ :=
    hom_ext fun i ↦ by simp [reverseOp, AlgHom.opComm]
  simpa [reverse, AlgHom.opComm] using AlgHom.congr_fun h x

private theorem strandReflect_reverse {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ)
    (x : HeckeAlg R q n) :
    strandReflect q n (reverse q n x) = reverse q n (strandReflect q n x) := by
  have hx : x ∈ Algebra.adjoin R (Set.range (T (R := R) (n := n) q)) :=
    adjoin_range_T (R := R) (q := q) (n := n) ▸ trivial
  induction hx using Algebra.adjoin_induction with
  | mem _ hy => obtain ⟨i, rfl⟩ := hy; simp only [reverse_T, strandReflect_T]
  | algebraMap r => simp only [reverse_algebraMap, AlgEquiv.commutes]
  | add _ _ _ _ ha hb => simp only [map_add, ha, hb]
  | mul _ _ _ _ ha hb => simp only [reverse_mul, map_mul, ha, hb]

private theorem strandReflect_strandIncl {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ)
    (x : HeckeAlg R q n) :
    strandReflect q (n + 1) (strandIncl R q n x) = tailIncl q n (strandReflect q n x) := by
  refine DFunLike.congr_fun (hom_ext
    (F := (strandReflect q (n + 1) : _ →ₐ[R] _).comp (strandIncl R q n))
    (G := (tailIncl q n).comp (strandReflect q n : _ →ₐ[R] _)) fun i ↦ ?_) x
  rcases Nat.lt_or_ge n 2 with hn | hn
  · exact absurd i.isLt (by omega)
  · simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, strandIncl_T, strandReflect_T,
      tailIncl_T]
    exact congrArg (T q) (Fin.ext (by simp; omega))

private theorem jonesOcneanuTrace_strandReflect {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0) (n : ℕ) (x : HeckeAlg K q n) :
    jonesOcneanuTrace q a n (strandReflect q n x) = jonesOcneanuTrace q a n x := by
  refine jonesOcneanuTrace_unique q a hq ha
    (fun m ↦ (jonesOcneanuTrace q a m).comp (strandReflect q m).toLinearMap) (by simp)
    (fun m y ↦ by simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      strandReflect_strandIncl, jonesOcneanuTrace_tailIncl])
    (fun m y z ↦ by simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul,
      jonesOcneanuTrace_mul_comm])
    (fun m y ↦ by
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, heckeGen_def, map_mul,
        strandReflect_strandIncl, strandReflect_T, Fin.rev_last, jonesOcneanuTrace_mul_comm]
      rw [← heckeGen_def]; exact jonesOcneanuTrace_T_zero_mul_tailIncl q a hq ha m _) n x

private theorem reverse_strandIncl {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ)
    (x : HeckeAlg R q n) :
    reverse q (n + 1) (strandIncl R q n x) = strandIncl R q n (reverse q n x) := by
  have hx : x ∈ Algebra.adjoin R (Set.range (T (R := R) (n := n) q)) :=
    adjoin_range_T (R := R) (q := q) (n := n) ▸ trivial
  induction hx using Algebra.adjoin_induction with
  | mem _ hy => obtain ⟨i, rfl⟩ := hy; rw [strandIncl_T, reverse_T, reverse_T, strandIncl_T]
  | algebraMap r => simp only [AlgHom.commutes, reverse_algebraMap]
  | add _ _ _ _ ha hb => simp only [map_add, ha, hb]
  | mul _ _ _ _ ha hb => simp only [map_mul, reverse_mul, ha, hb]

private theorem jonesOcneanuTrace_reverse {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0) (n : ℕ) (x : HeckeAlg K q n) :
    jonesOcneanuTrace q a n (reverse q n x) = jonesOcneanuTrace q a n x := by
  refine jonesOcneanuTrace_unique q a hq ha
    (fun m ↦ (jonesOcneanuTrace q a m).comp (reverse q m)) (by simp)
    (fun m y ↦ by simp only [LinearMap.comp_apply, reverse_strandIncl,
      jonesOcneanuTrace_strandIncl])
    (fun m y z ↦ by simp only [LinearMap.comp_apply, reverse_mul, jonesOcneanuTrace_mul_comm])
    (fun m y ↦ by
      simp only [LinearMap.comp_apply, heckeGen_def, reverse_mul, reverse_T, reverse_strandIncl]
      rw [← heckeGen_def, jonesOcneanuTrace_mul_comm]
      exact jonesOcneanuTrace_stabilize q a hq ha m _) n x

private def rot180 {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) (x : HeckeAlg R q n) :
    HeckeAlg R q n :=
  reverse q n (strandReflect q n x)

private theorem rot180_mul {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) (x y : HeckeAlg R q n) :
    rot180 q n (x * y) = rot180 q n y * rot180 q n x := by simp only [rot180, map_mul, reverse_mul]

private theorem rot180_heckeGen {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    rot180 q n (heckeGen q i) = heckeGen q i.rev := by
  simp only [rot180, heckeGen_def, strandReflect_T, reverse_T]

private theorem rot180_inv_heckeUnit {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    rot180 q n (↑(heckeUnit q (n := n) i)⁻¹ : HeckeAlg R q n) =
      ↑(heckeUnit q (n := n) i.rev)⁻¹ := by
  have h : (↑(heckeUnit q (n := n) i)⁻¹ : HeckeAlg R q n) =
      heckeGen q i - ((q : R) - ↑q⁻¹) • 1 := by rw [← heckeGen_sub_inv q i]; abel
  have hrev : (↑(heckeUnit q (n := n) i.rev)⁻¹ : HeckeAlg R q n) =
      heckeGen q i.rev - ((q : R) - ↑q⁻¹) • 1 := by rw [← heckeGen_sub_inv q i.rev]; abel
  have h1 : reverse q n (strandReflect q n (heckeGen q i)) = heckeGen q i.rev :=
    rot180_heckeGen q i
  rw [h]; simp only [rot180, map_sub, map_smul, map_one, reverse_one, h1, ← hrev]

private theorem rot180_strandIncl {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ)
    (x : HeckeAlg R q n) :
    rot180 q (n + 1) (strandIncl R q n x) = tailIncl q n (rot180 q n x) := by
  have hx : x ∈ Algebra.adjoin R (Set.range (T (R := R) (n := n) q)) :=
    adjoin_range_T (R := R) (q := q) (n := n) ▸ trivial
  induction hx using Algebra.adjoin_induction with
  | mem _ hy =>
    obtain ⟨i, rfl⟩ := hy
    rcases Nat.lt_or_ge n 2 with hn | hn
    · exact absurd i.isLt (by omega)
    · simp only [rot180, strandIncl_T, strandReflect_T, reverse_T, tailIncl_T]
      exact congrArg (T q) (Fin.ext (by simp; omega))
  | algebraMap r => simp only [rot180, AlgEquiv.commutes, AlgHom.commutes, reverse_algebraMap]
  | add _ _ _ _ ha hb => simp only [rot180, map_add] at ha hb ⊢; rw [ha, hb]
  | mul _ _ _ _ ha hb => simp only [map_mul, rot180_mul, ha, hb]

private theorem rot180_tailIncl {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) (x : HeckeAlg R q n) :
    rot180 q (n + 1) (tailIncl q n x) = strandIncl R q n (rot180 q n x) := by
  have hinv {m : ℕ} (y : HeckeAlg R q m) : rot180 q m (rot180 q m y) = y := by
    simp only [rot180, strandReflect_reverse, reverse_reverse, strandReflect_strandReflect]
  conv_lhs => rw [← hinv x, ← rot180_strandIncl]
  exact hinv _

private theorem heckeOfBraid_shiftOneBraid {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ}
    (b : BraidGrp (n + 1)) :
    (heckeOfBraid q (n + 2) (shiftOneBraid b) : HeckeAlg R q (n + 2)) =
      tailIncl q (n + 1) ↑(heckeOfBraid q (n + 1) b) := by
  have hhom :
      (Units.map (tailIncl q (n + 1) : HeckeAlg R q (n + 1) →* HeckeAlg R q (n + 2))).comp
          (heckeOfBraid q (n + 1)) = (heckeOfBraid q (n + 2)).comp shiftOneBraid := by
    refine braidHom_ext fun i ↦ Units.ext ?_
    simp only [MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_ofClass, heckeOfBraid_braidGen,
      val_heckeUnit, shiftOneBraid_braidGen, heckeGen_def, tailIncl_T_succ]
  exact (congrArg Units.val (DFunLike.congr_fun hhom b)).symm

private theorem rot180_coxeterBraid {R : Type*} [CommRing R] (q : Rˣ) :
    ∀ k : ℕ, rot180 q (k + 2) ↑(heckeOfBraid q (k + 2) (coxeterBraid (k + 2))) =
      ↑(heckeOfBraid q (k + 2) (coxeterBraid (k + 2)))
  | 0 => by
    have h0 : coxeterBraid 2 = braidGen (0 : Fin 1) := by simp [coxeterBraid_succ_succ]
    rw [h0, heckeOfBraid_braidGen, val_heckeUnit, rot180_heckeGen]
    exact congrArg (heckeGen q) (Fin.ext (by simp))
  | k + 1 => by
    have ih := rot180_coxeterBraid q k
    conv_rhs => rw [coxeterBraid_eq_shiftOneBraid_mul_zero (k + 1)]
    rw [coxeterBraid_succ_succ (k + 1), map_mul, Units.val_mul, heckeOfBraid_braidGen,
      val_heckeUnit, heckeOfBraid_strandIncl, rot180_mul, rot180_heckeGen, Fin.rev_last,
      rot180_strandIncl, ih, map_mul, Units.val_mul, heckeOfBraid_shiftOneBraid,
      heckeOfBraid_braidGen, val_heckeUnit]

private theorem rot180_loopSweepRight {R : Type*} [CommRing R] (q : Rˣ) :
    ∀ k : ℕ, rot180 q (k + 2) ↑(heckeOfBraid q (k + 2) (loopSweepRight (k + 2))) =
      ↑(heckeOfBraid q (k + 2) (loopSweepRight (k + 2)))
  | 0 => by
    have h0 : loopSweepRight 2 = braidGen (0 : Fin 1) := by simp [loopSweepRight_succ_succ]
    rw [h0, heckeOfBraid_braidGen, val_heckeUnit, rot180_heckeGen]
    exact congrArg (heckeGen q) (Fin.ext (by simp))
  | k + 1 => by
    have ih := rot180_loopSweepRight q k
    conv_rhs => rw [loopSweepRight_eq_zero_mul_shiftOneBraid (k + 1)]
    rw [loopSweepRight_succ_succ (k + 1), map_mul, Units.val_mul, heckeOfBraid_braidGen,
      val_heckeUnit, heckeOfBraid_strandIncl, rot180_mul, rot180_heckeGen, Fin.rev_last,
      rot180_strandIncl, ih, map_mul, Units.val_mul, heckeOfBraid_braidGen, val_heckeUnit,
      heckeOfBraid_shiftOneBraid]

private theorem rot180_paperLcbPartA {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) :
    rot180 q (m + 4) (paperLcbPartA q m) = lcbPartC q m := by
  rw [paperLcbPartA, heckeOfBraid_strandIncl, rot180_strandIncl, rot180_coxeterBraid,
    ← heckeOfBraid_shiftOneBraid, lcbPartC]

private theorem rot180_paperLcbPartB {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) :
    rot180 q (m + 4) (paperLcbPartB q m) = lcbPartB q m := by
  rw [paperLcbPartB, heckeOfBraid_shiftOneBraid, rot180_tailIncl, rot180_coxeterBraid, lcbPartB]

private theorem rot180_paperLcbPartC {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) :
    rot180 q (m + 4) (paperLcbPartC q m) = lcbPartA q m := by
  rw [paperLcbPartC, heckeOfBraid_shiftOneBraid, rot180_tailIncl, rot180_loopSweepRight, lcbPartA]

private theorem rot180_paperLcbBraid3 {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) :
    rot180 q (m + 4) (paperLcbBraid3 q m) = lcbBraid3 q m := by
  simp only [paperLcbBraid3, rot180_mul, rot180_paperLcbPartA, rot180_paperLcbPartB,
    rot180_paperLcbPartC, lcbBraid3, mul_assoc]

private theorem rot180_paperLcbBraid4 {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) :
    rot180 q (m + 4) (paperLcbBraid4 q m) = lcbBraid4 q m := by
  simp only [paperLcbBraid4, rot180_mul, rot180_inv_heckeUnit, Fin.rev_zero,
    rot180_paperLcbPartA, rot180_paperLcbPartB, rot180_paperLcbPartC, lcbBraid4, mul_assoc]

private theorem rot180_paperLcbBraid6 {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) :
    rot180 q (m + 4) (paperLcbBraid6 q m) =
      lcbPartA q m * heckeGen q (Fin.last (m + 2)) *
        (↑(heckeUnit q (n := m + 4) (Fin.last (m + 1)).castSucc)⁻¹ : HeckeAlg R q (m + 4)) *
        lcbPartB' q m * lcbPartC' q m := by
  have hrev1 : (1 : Fin (m + 3)).rev = (Fin.last (m + 1)).castSucc := by
    ext; simp [Fin.val_rev]
  let u₁ : HeckeAlg R q (m + 4) := ↑(heckeUnit q (n := m + 4) (Fin.last (m + 1)).castSucc)⁻¹
  let u₂ : HeckeAlg R q (m + 4) := ↑(heckeUnit q (n := m + 4) (Fin.last (m + 2)))⁻¹
  let t₁ : HeckeAlg R q (m + 4) := heckeGen q (Fin.last (m + 1)).castSucc
  let t₂ : HeckeAlg R q (m + 4) := heckeGen q (Fin.last (m + 2))
  have h1 : u₂ * (t₁ * t₂) = t₁ * (t₂ * u₁) := by
    simpa only [mul_assoc] using hecke_inv_braid_move q m
  have h2 : u₁ * t₁ = 1 := by
    simp only [u₁, t₁, ← val_heckeUnit, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp only [paperLcbBraid6, rot180_mul, rot180_inv_heckeUnit, Fin.rev_zero, hrev1,
    rot180_paperLcbPartA, rot180_paperLcbPartB, rot180_paperLcbPartC, lcbPartB_eq, lcbPartC_eq,
    mul_assoc]
  change lcbPartA q m * (u₁ * (u₂ * (t₁ * (lcbPartB' q m * (t₂ * lcbPartC' q m))))) = _
  rw [← mul_assoc (lcbPartB' q m), ← (commute_heckeGen_last_lcbPartB' q m).eq]
  change lcbPartA q m * (u₁ * (u₂ * (t₁ * (t₂ * lcbPartB' q m * lcbPartC' q m)))) = _
  rw [mul_assoc t₂, ← mul_assoc t₁ t₂, ← mul_assoc u₂ (t₁ * t₂), h1, mul_assoc t₁,
    ← mul_assoc u₁ t₁, h2, one_mul]
  simp only [mul_assoc]; rfl

private theorem rot180_paperLcbBraid5 {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) :
    rot180 q (m + 4) (paperLcbBraid5 q m) =
      lcbBraid5 q m - lcbBraid6 q m + rot180 q (m + 4) (paperLcbBraid6 q m) := by
  have h := congrArg (rot180 q (m + 4)) (paperLcbHecke_step3 q m)
  simp only [rot180, map_smul, map_sub] at h
  rw [← rot180, ← rot180, ← rot180, rot180_paperLcbBraid4, lcbHecke_step3] at h
  exact eq_add_of_sub_eq h.symm

private theorem jonesOcneanuTrace_rot180 {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0) (n : ℕ) (x : HeckeAlg K q n) :
    jonesOcneanuTrace q a n (rot180 q n x) = jonesOcneanuTrace q a n x := by
  rw [rot180, jonesOcneanuTrace_reverse q a hq ha, jonesOcneanuTrace_strandReflect q a hq ha]

end Rot180

/-- `paperLcbHecke q n` and `lcbHecke q n` have identical Jones–Ocneanu traces for all `n`. -/
theorem trace_paperLcbHecke_eq_trace_lcbHecke {K : Type*} [Field K] (q a : Kˣ) (n : ℕ) :
    jonesOcneanuTrace q a n (paperLcbHecke q n) = jonesOcneanuTrace q a n (lcbHecke q n) := by
  match n with
  | 0 | 1 => rfl
  | k + 2 =>
    simp only [paperLcbHecke_def, lcbHecke_def, ← loopSweepRight_conj_paperLoopedCoxeterBraid,
      map_mul, map_inv, Units.val_mul]
    rw [jonesOcneanuTrace_mul_comm, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul]

/-- Trace evaluation of `paperLcbBraid3 q m`: `Tr(Braid 3) = (-q⁻¹) * Tr(LCB_{m+3})`. -/
theorem trace_paperLcbBraid3 {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0) (m : ℕ) :
    jonesOcneanuTrace q a (m + 4) (paperLcbBraid3 q m) =
      (-(↑q⁻¹ : K)) * jonesOcneanuTrace q a (m + 3) (paperLcbHecke q (m + 3)) := by
  rw [← jonesOcneanuTrace_rot180 q a hq ha, rot180_paperLcbBraid3, trace_lcbBraid3 q a hq ha m,
    trace_paperLcbHecke_eq_trace_lcbHecke]

/-- Trace evaluation of `paperLcbBraid6 q m`: `Tr(Braid 6) = (q⁻¹)^2 * Tr(LCB_{m+2})`. -/
theorem trace_paperLcbBraid6 {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0) (m : ℕ) :
    jonesOcneanuTrace q a (m + 4) (paperLcbBraid6 q m) =
      (↑q⁻¹ : K) ^ 2 * jonesOcneanuTrace q a (m + 2) (paperLcbHecke q (m + 2)) := by
  let a₀ : HeckeAlg K q (m + 3) := ↑(heckeOfBraid q (m + 3) (loopSweepRight (m + 3)))
  let b' : HeckeAlg K q (m + 3) :=
    TypeAHeckeAlgebra.strandIncl K q (m + 2) ↑(heckeOfBraid q (m + 2) (coxeterBraid (m + 2)))
  let c' : HeckeAlg K q (m + 3) := ↑(heckeOfBraid q (m + 3) (shiftOneBraid (coxeterBraid (m + 2))))
  let u₁ : HeckeAlg K q (m + 3) := ↑(heckeUnit q (n := m + 3) (Fin.last (m + 1)))⁻¹
  have hrot : rot180 q (m + 4) (paperLcbBraid6 q m) =
      (TypeAHeckeAlgebra.strandIncl K q (m + 3) a₀ * heckeGen q (Fin.last (m + 2))) *
        TypeAHeckeAlgebra.strandIncl K q (m + 3) (u₁ * b' * c') := by
    rw [rot180_paperLcbBraid6]
    simp only [map_mul, strandIncl_inv_heckeUnit, lcbPartA, lcbPartB', lcbPartC', a₀, b', c', u₁,
      mul_assoc]
  let a'' : HeckeAlg K q (m + 2) := ↑(heckeOfBraid q (m + 2) (loopSweepRight (m + 2)))
  let b'' : HeckeAlg K q (m + 2) := ↑(heckeOfBraid q (m + 2) (coxeterBraid (m + 2)))
  let c'' : HeckeAlg K q (m + 2) := ↑(heckeOfBraid q (m + 2) (shiftOneBraid (coxeterBraid (m + 1))))
  have hcancel : heckeGen q (n := m + 3) (Fin.last (m + 1)) * u₁ = 1 := by
    simp only [u₁, ← val_heckeUnit, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hred : a₀ * (u₁ * b' * c') =
      (TypeAHeckeAlgebra.strandIncl K q (m + 2) (a'' * b'') * heckeGen q (Fin.last (m + 1))) *
        TypeAHeckeAlgebra.strandIncl K q (m + 2) c'' := by
    dsimp [a₀, c']; rw [loopSweepRight_hecke_succ q (m + 1), shiftOne_coxeter_hecke_succ q m]
    simp only [mul_assoc, ← mul_assoc _ u₁, hcancel, one_mul, b', b'', a'', c'', map_mul]
  have hinner : a'' * b'' * c'' = lcbHecke q (m + 2) := by
    simp only [a'', b'', c'', lcbHecke_def, loopedCoxeterBraid_succ_succ, map_mul, Units.val_mul]
  rw [← jonesOcneanuTrace_rot180 q a hq ha, hrot, jonesOcneanuTrace_mul_comm, ← mul_assoc,
    ← map_mul, jonesOcneanuTrace_stabilize q a hq ha (m + 2), jonesOcneanuTrace_mul_comm, hred,
    jonesOcneanuTrace_mul_comm _ _ _ _ (TypeAHeckeAlgebra.strandIncl K q (m + 2) c''),
    ← mul_assoc, ← map_mul, jonesOcneanuTrace_stabilize q a hq ha (m + 1),
    jonesOcneanuTrace_mul_comm, hinner, ← trace_paperLcbHecke_eq_trace_lcbHecke]
  ring

/-- Trace evaluation of `paperLcbBraid5 q m`: `Tr(Braid 5) = (-q⁻¹) * Tr(LCB_{m+3})`. -/
theorem trace_paperLcbBraid5 {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0) (m : ℕ) :
    jonesOcneanuTrace q a (m + 4) (paperLcbBraid5 q m) =
      (-(↑q⁻¹ : K)) * jonesOcneanuTrace q a (m + 3) (paperLcbHecke q (m + 3)) := by
  rw [← jonesOcneanuTrace_rot180 q a hq ha, rot180_paperLcbBraid5, map_add, map_sub,
    trace_lcbBraid5 q a hq ha m, trace_lcbBraid6 q a hq ha m,
    jonesOcneanuTrace_rot180 q a hq ha, trace_paperLcbBraid6 q a hq ha m,
    trace_paperLcbHecke_eq_trace_lcbHecke, trace_paperLcbHecke_eq_trace_lcbHecke]
  ring

/-- Second-order linear recurrence for the Jones–Ocneanu trace of the Figure 17 looped Coxeter
braids: `Tr(LCB_{m+4}) = (-q - q⁻³) * Tr(LCB_{m+3}) - (q⁻¹)^2 * Tr(LCB_{m+2})`. -/
theorem trace_paperLoopedCoxeterBraid_recurrence {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0) (m : ℕ) :
    jonesOcneanuTrace q a (m + 4) (paperLcbHecke q (m + 4)) =
      (-(q : K) - (↑q⁻¹ : K) ^ 3) * jonesOcneanuTrace q a (m + 3) (paperLcbHecke q (m + 3)) -
        (↑q⁻¹ : K) ^ 2 * jonesOcneanuTrace q a (m + 2) (paperLcbHecke q (m + 2)) := by
  rw [paperLcbHecke_step4, map_sub, map_add, map_smul, smul_eq_mul,
    trace_paperLcbBraid3 q a hq ha m, trace_paperLcbBraid5 q a hq ha m,
    trace_paperLcbBraid6 q a hq ha m]
  linear_combination jonesOcneanuTrace q a (m + 3) (paperLcbHecke q (m + 3)) *
    lcb_recurrence_coeff q

/-- Base-case evaluation of the Jones–Ocneanu trace of `paperLoopedCoxeterBraid 2`. -/
theorem trace_paperLoopedCoxeterBraid_two {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0) :
    jonesOcneanuTrace q a 2 (paperLcbHecke q 2) =
      ((q : K) - ↑q⁻¹) * (-(↑q⁻¹ : K)) * joLoopFactor q a + joLoopFactor q a ^ 2 := by
  rw [trace_paperLcbHecke_eq_trace_lcbHecke, trace_loopedCoxeterBraid_two q a hq ha]

/-- Base-case evaluation of the Jones–Ocneanu trace of `paperLoopedCoxeterBraid 3`. -/
theorem trace_paperLoopedCoxeterBraid_three {K : Type*} [Field K] (q a : Kˣ)
    (hq : 1 - (q : K) ^ 2 ≠ 0) (ha : 1 - (a : K) ^ 2 ≠ 0) :
    jonesOcneanuTrace q a 3 (paperLcbHecke q 3) =
      (((q : K) - ↑q⁻¹) ^ 3 + 2 * ((q : K) - ↑q⁻¹)) * (↑q⁻¹ : K) ^ 2 * joLoopFactor q a +
        (((q : K) - ↑q⁻¹) ^ 2 + 1) * (-(↑q⁻¹ : K)) * joLoopFactor q a ^ 2 := by
  rw [trace_paperLcbHecke_eq_trace_lcbHecke, trace_loopedCoxeterBraid_three q a hq ha]

/-- Writhe-normalized HOMFLY polynomial of the closure of `paperLoopedCoxeterBraid (k + 2)` on
`n = k + 2` strands. -/
theorem paperHomfly_paperLoopedCoxeterBraid {K : Type*} [Field K] (q a : Kˣ) (k : ℕ) :
    paperHomfly q a ⟨k + 1, paperLoopedCoxeterBraid (k + 2)⟩ =
      ((q : K) * ↑a⁻¹) ^ (k + 2) * (-(a : K)) ^ (3 * ((k + 2 : ℕ) : ℤ) - 4) *
        jonesOcneanuTrace q a (k + 2) (paperLcbHecke q (k + 2)) := by
  rw [paperHomfly_def, closedBraidWrithe_paperLoopedCoxeterBraid, paperLcbHecke_def]

/-- Literal writhe-inverted formula `paperHomflyRaw` evaluated on `paperLoopedCoxeterBraid (k + 2)`,
carrying `(-a)^{-(3n-4)}` instead of `(-a)^{3n-4}`. -/
theorem paperHomflyRaw_paperLoopedCoxeterBraid {K : Type*} [Field K] (q a : Kˣ) (k : ℕ) :
    paperHomflyRaw q a ⟨k + 1, paperLoopedCoxeterBraid (k + 2)⟩ =
      ((q : K) * ↑a⁻¹) ^ (k + 2) * (-(a : K)) ^ (-(3 * ((k + 2 : ℕ) : ℤ) - 4)) *
        jonesOcneanuTrace q a (k + 2) (paperLcbHecke q (k + 2)) := by
  rw [paperHomflyRaw_def, closedBraidWrithe_paperLoopedCoxeterBraid, paperLcbHecke_def]

/-- Over `ℚ` at `q = 2`, `a = 3`, `paperHomflyRaw` disagrees with `paperHomfly` on
`paperLoopedCoxeterBraid 2` (`n = 2`, `3n - 4 = 2 ≠ -2`). -/
theorem paperHomflyRaw_paperLoopedCoxeterBraid_ne_paperHomfly :
    paperHomflyRaw (Units.mk0 (2 : ℚ) (by norm_num)) (Units.mk0 (3 : ℚ) (by norm_num))
        ⟨1, paperLoopedCoxeterBraid 2⟩ ≠
      paperHomfly (Units.mk0 (2 : ℚ) (by norm_num)) (Units.mk0 (3 : ℚ) (by norm_num))
        ⟨1, paperLoopedCoxeterBraid 2⟩ := by
  let q : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  let a : ℚˣ := Units.mk0 (3 : ℚ) (by norm_num)
  have hq : 1 - (q : ℚ) ^ 2 ≠ 0 := by norm_num [q]
  have ha : 1 - (a : ℚ) ^ 2 ≠ 0 := by norm_num [a]
  rw [paperHomflyRaw_paperLoopedCoxeterBraid q a 0, paperHomfly_paperLoopedCoxeterBraid q a 0,
    trace_paperLoopedCoxeterBraid_two q a hq ha, joLoopFactor_def]
  norm_num [q, a]

end Papers.arxiv_2202_06118

