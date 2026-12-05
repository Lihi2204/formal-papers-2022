module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tohru Koma, "$\pi$ Flux Phase and
   Superconductivity for Lattice Fermions Coupled to Classical Gauge Fields", arXiv:2205.00835
   (v1), https://arxiv.org/abs/2205.00835. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00835.GaugeCorrelations
public import Papers.arxiv_2205_00835.PiFlux
import Papers.arxiv_2205_00835.LatticeSymmetry
import Papers.arxiv_2205_00835.SpinReflection
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main $\pi$-Flux Partition-Function Bound and Ground-State Energy Minimization

This module completes the Dyson–Lieb–Simon maximizer argument for the auxiliary Hamiltonian
$\acute{H}^{(\Lambda)}(\tilde{A})$ (Equation (5.60)), proves Theorem 5.1
bounding the fermionic partition function $Z_\beta^{(\Lambda)}(\tilde{A}) \le
Z_\beta^{(\Lambda)}(0)$, deduces ground-state energy minimization (`minEigenvalue`) for
`fermionHamiltonian`, `barFullHamiltonian` ($K \ge 0$), and the original Section 2 Hamiltonian
`fullHamiltonian` via `piFluxGauge` ($L \ge 2$), characterizes the pure-gauge equivalence class
of $\tilde{A} = 0$ together with the on-site Cooper-pair average, and exhibits a joint non-vacuity
witness at $L = 2, d = 3, \kappa = 1, g = 1, K = 1, \beta = 1$.

## Main declarations

* `Papers.arxiv_2205_00835.gibbsTrace_acuteHamiltonian_le_zero`: Dyson–Lieb–Simon zero-gauge
  maximizer bound $\mathrm{Tr}\exp(-\beta \acute{H}^{(\Lambda)}(\tilde{A})) \le
  \mathrm{Tr}\exp(-\beta \acute{H}^{(\Lambda)}(0))$ (`main.tex` Equation (5.60)).
* `Papers.arxiv_2205_00835.partitionFun_le_zero`: Theorem 5.1,
  $Z_\beta^{(\Lambda)}(\tilde{A}) \le Z_\beta^{(\Lambda)}(0)$ for all $L \ge 1, d \ge 1,
  g \ge 0, \beta \ge 0$, and classical gauge fields $\tilde{A}$.
* `Papers.arxiv_2205_00835.minEigenvalue_fermionHamiltonian_zero_le`,
  `Papers.arxiv_2205_00835.minEigenvalue_barFullHamiltonian_zero_le`,
  `Papers.arxiv_2205_00835.minEigenvalue_fullHamiltonian_piFluxGauge_le`: ground-state energy
  minimization at $\tilde{A} = 0$ and at the $\pi$-flux configuration `piFluxGauge hL 0` for
  $L \ge 2$.
* `Papers.arxiv_2205_00835.minEigenvalue_barFullHamiltonian_pureGauge`,
  `Papers.arxiv_2205_00835.gaugeAvgGroundStateExpectation_cooperPair_self`: energy degeneracy
  across the pure-gauge equivalence class $\tilde{A}_{x,y} = \varphi_x - \varphi_y$ and invariance
  of the on-site Cooper-pair correlation under gauge averaging.
* `Papers.arxiv_2205_00835.maintheorem_nonvacuous`: concrete joint non-vacuity witness at
  $L = 2, d = 3, \kappa = 1, g = 1, K = 1, \beta = 1$ with a non-zero gauge field.

## Source correspondence

* `main.tex` (`arXiv:2205.00835v1`), Abstract, Section 1,
  Section 2 (`\label{Hhop}`, Equation (2.5)), Section 3,
  Section 5 (Equation (5.60), lines 861–885), and Section 6 (lines 891–995).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2205_00835

open scoped Matrix
open Complex NormedSpace

/-! ### Section 5 Dyson–Lieb–Simon zero-bond maximizer argument (Eq. (5.60)) -/

section ZeroMaximizer

private noncomputable def nnDirectedSupport (L d : ℕ) [NeZero L] (A : GaugeField L d) :
    Finset (Site L d × Fin d) :=
  let _ : DecidablePred (fun p : Site L d × Fin d ↦ A p.1 (p.1 + unitVec L d p.2) ≠ 0) :=
    Classical.decPred _
  Finset.univ.filter fun p : Site L d × Fin d ↦ A p.1 (p.1 + unitVec L d p.2) ≠ 0

private theorem mem_nnDirectedSupport {L d : ℕ} [NeZero L] (A : GaugeField L d)
    (p : Site L d × Fin d) :
    p ∈ nnDirectedSupport L d A ↔ A p.1 (p.1 + unitVec L d p.2) ≠ 0 := by
  classical
  simp [nnDirectedSupport]

private theorem gaugeField_eq_zero_of_support_empty {L d : ℕ} [NeZero L] {A : GaugeField L d}
    (hb : IsBoundedNNGauge L d A) (hemp : (nnDirectedSupport L d A).card = 0) :
    A = 0 := by
  have hzero : ∀ (x : Site L d) (i : Fin d), A x (x + unitVec L d i) = 0 := fun x i ↦ by
    by_contra hne
    have hpos : 0 < (nnDirectedSupport L d A).card :=
      Finset.card_pos.mpr ⟨(x, i), (mem_nnDirectedSupport A (x, i)).mpr hne⟩
    omega
  ext u v
  rw [GaugeField.zero_apply]
  by_cases hnn : IsNearestNeighbor u v
  · rcases (isNearestNeighbor_iff u v).mp hnn with ⟨i, rfl | rfl⟩
    · exact hzero u i
    · rw [A.map_swap, hzero v i, neg_zero]
  · rw [isBoundedNNGauge_iff] at hb
    exact hb.2 u v hnn

private theorem isNearestNeighbor_reflect_iff {L d : ℕ} [NeZero d] (u v : Site L d) :
    IsNearestNeighbor (reflectAxisZeroSite L d u) (reflectAxisZeroSite L d v) ↔
      IsNearestNeighbor u v := by
  have hdir : ∀ a b : Site L d, IsNearestNeighbor a b →
      IsNearestNeighbor (reflectAxisZeroSite L d a) (reflectAxisZeroSite L d b) := fun a b h ↦ by
    rw [isNearestNeighbor_iff] at h ⊢
    rcases h with ⟨i, rfl | rfl⟩ <;> by_cases hi : i = 0
    · subst hi
      exact ⟨0, Or.inr (reflectAxisZeroSite_add_unitVec_zero L d _).symm⟩
    · exact ⟨i, Or.inl (reflectAxisZeroSite_add_unitVec_of_pos L d _
        (Fin.pos_iff_ne_zero.mpr hi))⟩
    · subst hi
      exact ⟨0, Or.inl (reflectAxisZeroSite_add_unitVec_zero L d _).symm⟩
    · exact ⟨i, Or.inr (reflectAxisZeroSite_add_unitVec_of_pos L d _
        (Fin.pos_iff_ne_zero.mpr hi))⟩
  exact ⟨fun h ↦ by simpa only [reflectAxisZeroSite_involutive] using hdir _ _ h, hdir u v⟩

private theorem isBoundedNNGauge_reflectLeft {L d : ℕ} [NeZero d] {A : GaugeField L d}
    (hA : IsBoundedNNGauge L d A) :
    IsBoundedNNGauge L d (reflectLeftGaugeField L d A) := by
  rw [isBoundedNNGauge_iff] at hA ⊢
  have hzero : (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [reflectLeftGaugeField_apply]
    split_ifs
    · exact hA.1 u v huv
    · exact hA.1 _ _ ((isNearestNeighbor_reflect_iff u v).mpr huv)
    · exact hzero
  · exact reflectLeftGaugeField_of_not_isNearestNeighbor hA.2 huv

private theorem isBoundedNNGauge_reflectRight {L d : ℕ} [NeZero d] {A : GaugeField L d}
    (hA : IsBoundedNNGauge L d A) :
    IsBoundedNNGauge L d (reflectRightGaugeField L d A) := by
  rw [isBoundedNNGauge_iff] at hA ⊢
  have hzero : (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [reflectRightGaugeField_apply]
    split_ifs
    · exact hA.1 u v huv
    · exact hA.1 _ _ ((isNearestNeighbor_reflect_iff u v).mpr huv)
    · exact hzero
  · exact reflectRightGaugeField_of_not_isNearestNeighbor hA.2 huv

private theorem isBoundedNNGauge_pushGauge {L d : ℕ} (π : Site L d ≃ Site L d)
    (hnn : ∀ u v : Site L d, IsNearestNeighbor (π.symm u) (π.symm v) ↔ IsNearestNeighbor u v)
    {A : GaugeField L d} (hA : IsBoundedNNGauge L d A) :
    IsBoundedNNGauge L d (pushGauge π A) := by
  rw [isBoundedNNGauge_iff] at hA ⊢
  refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [pushGauge_apply]
    exact hA.1 _ _ ((hnn u v).mpr huv)
  · rw [pushGauge_apply]
    exact hA.2 _ _ (mt (hnn u v).mp huv)

private theorem isNearestNeighbor_swapAxisZero_iff {L d : ℕ} [NeZero d] (j : Fin d)
    (u v : Site L d) :
    IsNearestNeighbor ((swapAxisZeroEquiv L d j).symm u) ((swapAxisZeroEquiv L d j).symm v) ↔
      IsNearestNeighbor u v := by
  have hfwd : ∀ (a b : Site L d), IsNearestNeighbor a b →
      IsNearestNeighbor (swapAxisZeroEquiv L d j a) (swapAxisZeroEquiv L d j b) := fun a b h ↦ by
    rw [isNearestNeighbor_iff] at h ⊢
    rcases h with ⟨i, rfl | rfl⟩
    · exact ⟨Equiv.swap 0 j i, Or.inl (swapAxisZeroEquiv_add_unitVec L d j a i)⟩
    · exact ⟨Equiv.swap 0 j i, Or.inr (swapAxisZeroEquiv_add_unitVec L d j b i)⟩
  rw [swapAxisZeroEquiv_symm]
  refine ⟨fun h ↦ ?_, hfwd u v⟩
  simpa only [swapAxisZeroEquiv_involutive] using hfwd _ _ h

private theorem isNearestNeighbor_shiftAxisZero_iff {L d : ℕ} [NeZero d] (u v : Site L d) :
    IsNearestNeighbor ((shiftAxisZeroEquiv L d).symm u) ((shiftAxisZeroEquiv L d).symm v) ↔
      IsNearestNeighbor u v := by
  simp only [shiftAxisZeroEquiv_symm_apply, isNearestNeighbor_iff]
  refine exists_congr fun i ↦ ?_
  have h1 : v - unitVec L d 0 = (u - unitVec L d 0) + unitVec L d i ↔ v = u + unitVec L d i := by
    rw [sub_add_eq_add_sub, sub_left_inj]
  have h2 : u - unitVec L d 0 = (v - unitVec L d 0) + unitVec L d i ↔ u = v + unitVec L d i := by
    rw [sub_add_eq_add_sub, sub_left_inj]
  rw [h1, h2]

private theorem card_nnDirectedSupport_swapAxisZero {L d : ℕ} [NeZero L] [NeZero d]
    (j : Fin d) (A : GaugeField L d) :
    (nnDirectedSupport L d (pushGauge (swapAxisZeroEquiv L d j) A)).card =
      (nnDirectedSupport L d A).card := by
  let f : Site L d × Fin d → Site L d × Fin d :=
    fun p ↦ (swapAxisZeroEquiv L d j p.1, Equiv.swap 0 j p.2)
  refine Finset.card_nbij f (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
  · simp only [Finset.mem_coe, mem_nnDirectedSupport] at hp ⊢
    dsimp only [f]
    rw [pushGauge_apply, swapAxisZeroEquiv_symm] at hp
    rwa [← swapAxisZeroEquiv_add_unitVec]
  · dsimp only [f] at h
    exact Prod.ext ((swapAxisZeroEquiv L d j).injective (congrArg Prod.fst h))
      ((Equiv.swap 0 j).injective (congrArg Prod.snd h))
  · refine ⟨f q, ?_, ?_⟩
    · simp only [Finset.mem_coe, mem_nnDirectedSupport] at hq ⊢
      dsimp only [f]
      rw [← swapAxisZeroEquiv_add_unitVec]
      simpa only [pushGauge_apply, swapAxisZeroEquiv_symm, swapAxisZeroEquiv_involutive] using hq
    · dsimp only [f]
      exact Prod.ext (swapAxisZeroEquiv_involutive L d j q.1) (Equiv.swap_apply_self 0 j q.2)

private theorem card_nnDirectedSupport_shiftAxisZero {L d : ℕ} [NeZero L] [NeZero d]
    (A : GaugeField L d) :
    (nnDirectedSupport L d (pushGauge (shiftAxisZeroEquiv L d) A)).card =
      (nnDirectedSupport L d A).card := by
  let f : Site L d × Fin d → Site L d × Fin d :=
    fun p ↦ ((shiftAxisZeroEquiv L d).symm p.1, p.2)
  refine Finset.card_nbij f (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
  · simp only [Finset.mem_coe, mem_nnDirectedSupport] at hp ⊢
    dsimp only [f]
    rw [pushGauge_apply] at hp
    have hsub : (shiftAxisZeroEquiv L d).symm p.1 + unitVec L d p.2 =
        (shiftAxisZeroEquiv L d).symm (p.1 + unitVec L d p.2) := by
      rw [shiftAxisZeroEquiv_symm_apply, shiftAxisZeroEquiv_symm_apply, sub_add_eq_add_sub]
    rwa [hsub]
  · rcases p₁ with ⟨x₁, i₁⟩
    rcases p₂ with ⟨x₂, i₂⟩
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext ((shiftAxisZeroEquiv L d).symm.injective h.1) h.2
  · refine ⟨(shiftAxisZeroEquiv L d q.1, q.2), ?_, ?_⟩
    · simp only [Finset.mem_coe, mem_nnDirectedSupport] at hq ⊢
      rw [pushGauge_apply, Equiv.symm_apply_apply, shiftAxisZeroEquiv_apply, add_right_comm,
        ← shiftAxisZeroEquiv_apply, Equiv.symm_apply_apply]
      exact hq
    · dsimp only [f]
      exact Prod.ext ((shiftAxisZeroEquiv L d).symm_apply_apply q.1) rfl

private theorem card_nnDirectedSupport_iterate_shiftAxisZero {L d : ℕ} [NeZero L] [NeZero d]
    (n : ℕ) (A : GaugeField L d) :
    (nnDirectedSupport L d ((pushGauge (shiftAxisZeroEquiv L d))^[n] A)).card =
      (nnDirectedSupport L d A).card := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', card_nnDirectedSupport_shiftAxisZero, ih]

private theorem isBoundedNNGauge_iterate_shiftAxisZero {L d : ℕ} [NeZero d] (n : ℕ)
    {A : GaugeField L d} (hA : IsBoundedNNGauge L d A) :
    IsBoundedNNGauge L d ((pushGauge (shiftAxisZeroEquiv L d))^[n] A) := by
  induction n generalizing A with
  | zero => exact hA
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact isBoundedNNGauge_pushGauge _ isNearestNeighbor_shiftAxisZero_iff (ih hA)

private theorem iterate_pushGauge_shiftAxisZero_apply {L d : ℕ} [NeZero d] (n : ℕ)
    (A : GaugeField L d) (u v : Site L d) :
    ((pushGauge (shiftAxisZeroEquiv L d))^[n] A)
        ((shiftAxisZeroEquiv L d)^[n] u) ((shiftAxisZeroEquiv L d)^[n] v) = A u v := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', pushGauge_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, ih]

private theorem shiftAxisZeroEquiv_iterate_add_unitVec_zero {L d : ℕ} [NeZero d] (n : ℕ)
    (x : Site L d) :
    (shiftAxisZeroEquiv L d)^[n] (x + unitVec L d 0) =
      (shiftAxisZeroEquiv L d)^[n] x + unitVec L d 0 := by
  rw [shiftAxisZeroEquiv_iterate_apply, shiftAxisZeroEquiv_iterate_apply]
  abel

private noncomputable def reflectDirectedStep (L d : ℕ) [NeZero d] :
    Site L d × Fin d → Site L d × Fin d
  | (x, i) => if i = 0 then (reflectAxisZeroSite L d (x + unitVec L d 0), 0)
      else (reflectAxisZeroSite L d x, i)

private theorem reflectDirectedStep_involutive (L d : ℕ) [NeZero d] (p : Site L d × Fin d) :
    reflectDirectedStep L d (reflectDirectedStep L d p) = p := by
  rcases p with ⟨x, i⟩
  by_cases hi : i = 0
  · subst hi
    simp only [reflectDirectedStep, ↓reduceIte, reflectAxisZeroSite_add_unitVec_zero,
      reflectAxisZeroSite_involutive]
  · simp only [reflectDirectedStep, hi, ↓reduceIte, reflectAxisZeroSite_involutive]

private theorem reflectDirectedStep_injective (L d : ℕ) [NeZero d] :
    Function.Injective (reflectDirectedStep L d) := by
  intro p q h
  simpa only [reflectDirectedStep_involutive] using congrArg (reflectDirectedStep L d) h

private def IsLeftDirectedStep (L d : ℕ) [NeZero d] (p : Site L d × Fin d) : Prop :=
  IsLeftHalfSite L d p.1 ∧ IsLeftHalfSite L d (p.1 + unitVec L d p.2)

private def IsRightDirectedStep (L d : ℕ) [NeZero d] (p : Site L d × Fin d) : Prop :=
  ¬ IsLeftHalfSite L d p.1 ∧ ¬ IsLeftHalfSite L d (p.1 + unitVec L d p.2)

private theorem isRightDirectedStep_reflect_iff {L d : ℕ} [NeZero L] [NeZero d]
    (p : Site L d × Fin d) :
    IsRightDirectedStep L d (reflectDirectedStep L d p) ↔ IsLeftDirectedStep L d p := by
  rcases p with ⟨x, i⟩
  by_cases hi : i = 0
  · subst hi
    simp only [IsRightDirectedStep, IsLeftDirectedStep, reflectDirectedStep, ↓reduceIte,
      reflectAxisZeroSite_add_unitVec_zero, ← mem_leftHalf_iff_not_reflect]
    exact and_comm
  · have hip : 0 < i := Fin.pos_iff_ne_zero.mpr hi
    simp only [IsRightDirectedStep, IsLeftDirectedStep, reflectDirectedStep, hi, ↓reduceIte,
      ← reflectAxisZeroSite_add_unitVec_of_pos L d x hip, ← mem_leftHalf_iff_not_reflect]

private theorem isLeftDirectedStep_reflect_iff {L d : ℕ} [NeZero L] [NeZero d]
    (p : Site L d × Fin d) :
    IsLeftDirectedStep L d (reflectDirectedStep L d p) ↔ IsRightDirectedStep L d p := by
  simpa only [reflectDirectedStep_involutive] using
    (isRightDirectedStep_reflect_iff (reflectDirectedStep L d p)).symm

private theorem reflectLeftGaugeField_directed_ne_zero {L d : ℕ} [NeZero L] [NeZero d]
    (B : GaugeField L d) (p : Site L d × Fin d) :
    p ∈ nnDirectedSupport L d (reflectLeftGaugeField L d B) ↔
      (IsLeftDirectedStep L d p ∧ p ∈ nnDirectedSupport L d B) ∨
        (IsRightDirectedStep L d p ∧ reflectDirectedStep L d p ∈ nnDirectedSupport L d B) := by
  rcases p with ⟨x, i⟩
  rw [mem_nnDirectedSupport, mem_nnDirectedSupport, mem_nnDirectedSupport,
    reflectLeftGaugeField_apply]
  change (if IsLeftHalfSite L d x ∧ IsLeftHalfSite L d (x + unitVec L d i) then
      B x (x + unitVec L d i)
    else if ¬ IsLeftHalfSite L d x ∧ ¬ IsLeftHalfSite L d (x + unitVec L d i) then
      B (reflectAxisZeroSite L d x) (reflectAxisZeroSite L d (x + unitVec L d i))
    else 0) ≠ 0 ↔ _
  by_cases hL : IsLeftDirectedStep L d (x, i)
  · have hL' : IsLeftHalfSite L d x ∧ IsLeftHalfSite L d (x + unitVec L d i) := hL
    have hR : ¬ IsRightDirectedStep L d (x, i) := fun h ↦ h.1 hL'.1
    rw [ite_eq_left hL']
    simp only [hL, true_and, hR, false_and, or_false]
  · by_cases hR : IsRightDirectedStep L d (x, i)
    · have hR' : ¬ IsLeftHalfSite L d x ∧ ¬ IsLeftHalfSite L d (x + unitVec L d i) := hR
      have hL' : ¬ (IsLeftHalfSite L d x ∧ IsLeftHalfSite L d (x + unitVec L d i)) := hL
      rw [ite_eq_right hL', ite_eq_left hR']
      simp only [hL, false_and, false_or, hR, true_and]
      by_cases hi : i = 0
      · subst hi
        simp only [reflectDirectedStep, ↓reduceIte, reflectAxisZeroSite_add_unitVec_zero,
          B.map_swap (reflectAxisZeroSite L d x), neg_ne_zero]
      · have hip : 0 < i := Fin.pos_iff_ne_zero.mpr hi
        simp only [reflectDirectedStep, hi, ↓reduceIte,
          reflectAxisZeroSite_add_unitVec_of_pos L d x hip]
    · have hL' : ¬ (IsLeftHalfSite L d x ∧ IsLeftHalfSite L d (x + unitVec L d i)) := hL
      have hR' : ¬ (¬ IsLeftHalfSite L d x ∧ ¬ IsLeftHalfSite L d (x + unitVec L d i)) := hR
      rw [ite_eq_right hL', ite_eq_right hR']
      simp only [ne_eq, not_true_eq_false, hL, hR, false_and, or_self]

private theorem reflectRightGaugeField_directed_ne_zero {L d : ℕ} [NeZero L] [NeZero d]
    (B : GaugeField L d) (p : Site L d × Fin d) :
    p ∈ nnDirectedSupport L d (reflectRightGaugeField L d B) ↔
      (IsRightDirectedStep L d p ∧ p ∈ nnDirectedSupport L d B) ∨
        (IsLeftDirectedStep L d p ∧ reflectDirectedStep L d p ∈ nnDirectedSupport L d B) := by
  rcases p with ⟨x, i⟩
  rw [mem_nnDirectedSupport, mem_nnDirectedSupport, mem_nnDirectedSupport,
    reflectRightGaugeField_apply]
  change (if ¬ IsLeftHalfSite L d x ∧ ¬ IsLeftHalfSite L d (x + unitVec L d i) then
      B x (x + unitVec L d i)
    else if IsLeftHalfSite L d x ∧ IsLeftHalfSite L d (x + unitVec L d i) then
      B (reflectAxisZeroSite L d x) (reflectAxisZeroSite L d (x + unitVec L d i))
    else 0) ≠ 0 ↔ _
  by_cases hR : IsRightDirectedStep L d (x, i)
  · have hR' : ¬ IsLeftHalfSite L d x ∧ ¬ IsLeftHalfSite L d (x + unitVec L d i) := hR
    have hL : ¬ IsLeftDirectedStep L d (x, i) := fun h ↦ hR'.1 h.1
    rw [ite_eq_left hR']
    simp only [hR, true_and, hL, false_and, or_false]
  · by_cases hL : IsLeftDirectedStep L d (x, i)
    · have hL' : IsLeftHalfSite L d x ∧ IsLeftHalfSite L d (x + unitVec L d i) := hL
      have hR' : ¬ (¬ IsLeftHalfSite L d x ∧ ¬ IsLeftHalfSite L d (x + unitVec L d i)) := hR
      rw [ite_eq_right hR', ite_eq_left hL']
      simp only [hR, false_and, false_or, hL, true_and]
      by_cases hi : i = 0
      · subst hi
        simp only [reflectDirectedStep, ↓reduceIte, reflectAxisZeroSite_add_unitVec_zero,
          B.map_swap (reflectAxisZeroSite L d x), neg_ne_zero]
      · have hip : 0 < i := Fin.pos_iff_ne_zero.mpr hi
        simp only [reflectDirectedStep, hi, ↓reduceIte,
          reflectAxisZeroSite_add_unitVec_of_pos L d x hip]
    · have hR' : ¬ (¬ IsLeftHalfSite L d x ∧ ¬ IsLeftHalfSite L d (x + unitVec L d i)) := hR
      have hL' : ¬ (IsLeftHalfSite L d x ∧ IsLeftHalfSite L d (x + unitVec L d i)) := hL
      rw [ite_eq_right hR', ite_eq_right hL']
      simp only [ne_eq, not_true_eq_false, hR, hL, false_and, or_self]

private theorem card_reflect_sum_lt {L d : ℕ} [NeZero L] [NeZero d] (B : GaugeField L d)
    {y : Site L d} (hyL : IsLeftHalfSite L d y)
    (hyR : ¬ IsLeftHalfSite L d (y + unitVec L d 0))
    (hyB : B y (y + unitVec L d 0) ≠ 0) :
    (nnDirectedSupport L d (reflectLeftGaugeField L d B)).card +
        (nnDirectedSupport L d (reflectRightGaugeField L d B)).card <
      2 * (nnDirectedSupport L d B).card := by
  classical
  let sL := (nnDirectedSupport L d B).filter (IsLeftDirectedStep L d)
  let sR := (nnDirectedSupport L d B).filter (IsRightDirectedStep L d)
  have hdisj_LR : Disjoint sL sR := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1
  have hsub_LR : sL ∪ sR ⊂ nnDirectedSupport L d B := by
    refine Finset.ssubset_iff_of_subset (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) |>.mpr ⟨(y, 0), (mem_nnDirectedSupport B (y, 0)).mpr hyB, ?_⟩
    simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and]
    exact ⟨fun _ h ↦ hyR h.2, fun _ h ↦ h.1 hyL⟩
  have hsum_strict : sL.card + sR.card < (nnDirectedSupport L d B).card := by
    rw [← Finset.card_union_of_disjoint hdisj_LR]
    exact Finset.card_lt_card hsub_LR
  have hcard_refl_left :
      (nnDirectedSupport L d (reflectLeftGaugeField L d B)).card = 2 * sL.card := by
    let pL := (nnDirectedSupport L d (reflectLeftGaugeField L d B)).filter (IsLeftDirectedStep L d)
    let pR := (nnDirectedSupport L d (reflectLeftGaugeField L d B)).filter (IsRightDirectedStep L d)
    have hsplit : nnDirectedSupport L d (reflectLeftGaugeField L d B) = pL ∪ pR := by
      ext p
      simp only [pL, pR, Finset.mem_union, Finset.mem_filter]
      rw [reflectLeftGaugeField_directed_ne_zero]
      tauto
    have hdisj : Disjoint pL pR := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1
    have hpL_eq : pL = sL := by
      ext p
      simp only [pL, sL, Finset.mem_filter, reflectLeftGaugeField_directed_ne_zero]
      constructor
      · rintro ⟨hmem, h1⟩
        rcases hmem with ⟨_, h2⟩ | ⟨hR, _⟩
        · exact ⟨h2, h1⟩
        · exact False.elim (hR.1 h1.1)
      · rintro ⟨h2, h1⟩
        exact ⟨Or.inl ⟨h1, h2⟩, h1⟩
    have hpR_eq : pR.card = sL.card := by
      refine Finset.card_nbij (reflectDirectedStep L d) (fun p hp ↦ ?_)
        (fun p₁ _ p₂ _ h ↦ reflectDirectedStep_injective L d h) (fun q hq ↦ ?_)
      · rw [Finset.mem_coe] at hp ⊢
        dsimp only [pR, sL] at hp ⊢
        rw [Finset.mem_filter] at hp ⊢
        rw [reflectLeftGaugeField_directed_ne_zero] at hp
        rcases hp with ⟨hmem, hR⟩
        rcases hmem with ⟨hL, _⟩ | ⟨_, hB⟩
        · exact False.elim (hR.1 hL.1)
        · exact ⟨hB, (isLeftDirectedStep_reflect_iff p).mpr hR⟩
      · refine ⟨reflectDirectedStep L d q, ?_, reflectDirectedStep_involutive L d q⟩
        rw [Finset.mem_coe] at hq ⊢
        dsimp only [sL, pR] at hq ⊢
        rw [Finset.mem_filter] at hq ⊢
        rw [reflectLeftGaugeField_directed_ne_zero]
        exact ⟨Or.inr ⟨(isRightDirectedStep_reflect_iff q).mpr hq.2,
          by simpa only [reflectDirectedStep_involutive] using hq.1⟩,
          (isRightDirectedStep_reflect_iff q).mpr hq.2⟩
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hpL_eq, hpR_eq, two_mul]
  have hcard_refl_right :
      (nnDirectedSupport L d (reflectRightGaugeField L d B)).card = 2 * sR.card := by
    let qR := (nnDirectedSupport L d (reflectRightGaugeField L d B)).filter
      (IsRightDirectedStep L d)
    let qL := (nnDirectedSupport L d (reflectRightGaugeField L d B)).filter (IsLeftDirectedStep L d)
    have hsplit : nnDirectedSupport L d (reflectRightGaugeField L d B) = qR ∪ qL := by
      ext p
      simp only [qR, qL, Finset.mem_union, Finset.mem_filter]
      rw [reflectRightGaugeField_directed_ne_zero]
      tauto
    have hdisj : Disjoint qR qL := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.1 h2.1
    have hqR_eq : qR = sR := by
      ext p
      simp only [qR, sR, Finset.mem_filter, reflectRightGaugeField_directed_ne_zero]
      constructor
      · rintro ⟨hmem, h1⟩
        rcases hmem with ⟨_, h2⟩ | ⟨hL, _⟩
        · exact ⟨h2, h1⟩
        · exact False.elim (h1.1 hL.1)
      · rintro ⟨h2, h1⟩
        exact ⟨Or.inl ⟨h1, h2⟩, h1⟩
    have hqL_eq : qL.card = sR.card := by
      refine Finset.card_nbij (reflectDirectedStep L d) (fun p hp ↦ ?_)
        (fun p₁ _ p₂ _ h ↦ reflectDirectedStep_injective L d h) (fun q hq ↦ ?_)
      · rw [Finset.mem_coe] at hp ⊢
        dsimp only [qL, sR] at hp ⊢
        rw [Finset.mem_filter] at hp ⊢
        rw [reflectRightGaugeField_directed_ne_zero] at hp
        rcases hp with ⟨hmem, hL⟩
        rcases hmem with ⟨hR, _⟩ | ⟨_, hB⟩
        · exact False.elim (hR.1 hL.1)
        · exact ⟨hB, (isRightDirectedStep_reflect_iff p).mpr hL⟩
      · refine ⟨reflectDirectedStep L d q, ?_, reflectDirectedStep_involutive L d q⟩
        rw [Finset.mem_coe] at hq ⊢
        dsimp only [sR, qL] at hq ⊢
        rw [Finset.mem_filter] at hq ⊢
        rw [reflectRightGaugeField_directed_ne_zero]
        exact ⟨Or.inr ⟨(isLeftDirectedStep_reflect_iff q).mpr hq.2,
          by simpa only [reflectDirectedStep_involutive] using hq.1⟩,
          (isLeftDirectedStep_reflect_iff q).mpr hq.2⟩
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hqR_eq, hqL_eq, two_mul]
  omega

/-- Dyson–Lieb–Simon zero-bond maximizer bound for $\acute{H}^{(\Lambda)}(\tilde{A})$
(`main.tex` Equation (5.60)): for all $L \ge 1, d \ge 1, g \ge 0, \beta \ge 0$, and every
classical gauge field $\tilde{A}$,
$$
\mathrm{Tr}\exp\bigl(-\beta \acute{H}^{(\Lambda)}(\tilde{A})\bigr) \le
\mathrm{Tr}\exp\bigl(-\beta \acute{H}^{(\Lambda)}(0)\bigr).
$$ -/
theorem gibbsTrace_acuteHamiltonian_le_zero (L d : ℕ) [NeZero L] [NeZero d]
    (κ g β : ℝ) (hg : 0 ≤ g) (hβ : 0 ≤ β) (tildeA : GaugeField L d) :
    gibbsTrace β (acuteHamiltonian L d κ g tildeA) ≤
      gibbsTrace β (acuteHamiltonian L d κ g 0) := by
  classical
  let P : ℕ → Prop := fun k ↦
    ∃ A : GaugeField L d, IsBoundedNNGauge L d A ∧
      (∀ B : GaugeField L d,
        gibbsTrace β (acuteHamiltonian L d κ g B) ≤
          gibbsTrace β (acuteHamiltonian L d κ g A)) ∧
      (nnDirectedSupport L d A).card = k
  have hexP : ∃ k : ℕ, P k := by
    obtain ⟨A₀, hAb, hAmax⟩ := exists_gaugeField_maximizes_acute_gibbsTrace L d κ g β
    exact ⟨(nnDirectedSupport L d A₀).card, A₀, hAb, hAmax, rfl⟩
  let k₀ := Nat.find hexP
  obtain ⟨Amax, hAmax_bnd, hAmax_max, hAmax_card⟩ := Nat.find_spec hexP
  have hk₀_zero : k₀ = 0 := by
    by_contra hk_ne
    have hk_pos : 0 < (nnDirectedSupport L d Amax).card := by omega
    obtain ⟨⟨x₀, j⟩, hxj⟩ := Finset.card_pos.mp hk_pos
    rw [mem_nnDirectedSupport] at hxj
    let A₁ := pushGauge (swapAxisZeroEquiv L d j) Amax
    have hA₁_bnd : IsBoundedNNGauge L d A₁ :=
      isBoundedNNGauge_pushGauge _ (isNearestNeighbor_swapAxisZero_iff j) hAmax_bnd
    have hA₁_max : ∀ B : GaugeField L d,
        gibbsTrace β (acuteHamiltonian L d κ g B) ≤
          gibbsTrace β (acuteHamiltonian L d κ g A₁) := fun B ↦ by
      rw [gibbsTrace_acuteHamiltonian_pushGauge_swapAxisZero]
      exact hAmax_max B
    have hA₁_card : (nnDirectedSupport L d A₁).card = (nnDirectedSupport L d Amax).card :=
      card_nnDirectedSupport_swapAxisZero j Amax
    let x₁ : Site L d := swapAxisZeroEquiv L d j x₀
    have hx₁ : A₁ x₁ (x₁ + unitVec L d 0) ≠ 0 := by
      have hadd : x₁ + unitVec L d 0 = swapAxisZeroEquiv L d j (x₀ + unitVec L d j) := by
        dsimp only [x₁]
        rw [swapAxisZeroEquiv_add_unitVec, Equiv.swap_apply_right]
      dsimp only [A₁, x₁]
      rw [hadd, pushGauge_apply, swapAxisZeroEquiv_symm,
        swapAxisZeroEquiv_involutive, swapAxisZeroEquiv_involutive]
      exact hxj
    let n : ℕ := (-x₁ 0).val
    let A₂ := (pushGauge (shiftAxisZeroEquiv L d))^[n] A₁
    have hA₂_bnd : IsBoundedNNGauge L d A₂ := isBoundedNNGauge_iterate_shiftAxisZero n hA₁_bnd
    have hA₂_max : ∀ B : GaugeField L d,
        gibbsTrace β (acuteHamiltonian L d κ g B) ≤
          gibbsTrace β (acuteHamiltonian L d κ g A₂) := fun B ↦ by
      rw [gibbsTrace_acuteHamiltonian_iterate_shiftAxisZero]
      exact hA₁_max B
    have hA₂_card : (nnDirectedSupport L d A₂).card = (nnDirectedSupport L d Amax).card := by
      rw [card_nnDirectedSupport_iterate_shiftAxisZero, hA₁_card]
    let y : Site L d := (shiftAxisZeroEquiv L d)^[n] x₁
    have hyA₂ : A₂ y (y + unitVec L d 0) ≠ 0 := by
      dsimp only [A₂, y]
      rw [← shiftAxisZeroEquiv_iterate_add_unitVec_zero n x₁,
        iterate_pushGauge_shiftAxisZero_apply]
      exact hx₁
    have hy0 : y 0 = 0 := by
      have _ : NeZero (2 * L) := ⟨by have := NeZero.ne L; omega⟩
      dsimp only [y]
      rw [shiftAxisZeroEquiv_iterate_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul,
        unitVec_apply, ite_eq_left rfl, mul_one]
      have hval : ((n : ℕ) : ZMod (2 * L)) = -x₁ 0 := ZMod.natCast_zmod_val (-x₁ 0)
      rw [hval, add_neg_cancel]
    have hyL : IsLeftHalfSite L d y := by
      rw [isLeftHalfSite_iff, hy0, zmodCoord_def]
      simp
    have hyR : ¬ IsLeftHalfSite L d (y + unitVec L d 0) := by
      have hL1 : 1 ≤ (L : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
      have hcoord1 : zmodCoord L (1 : ZMod (2 * L)) = 1 := by
        simpa using zmodCoord_intCast_of_mem_Icc L (m := 1) ⟨by linarith, hL1⟩
      have hy1 : (y + unitVec L d 0) 0 = 1 := by
        simp [hy0, unitVec_apply]
      rw [isLeftHalfSite_iff, hy1, hcoord1]
      omega
    let AL := reflectLeftGaugeField L d A₂
    let AR := reflectRightGaugeField L d A₂
    have hsq := acuteHamiltonian_sq_le_reflect L d κ g β hg hβ A₂
    set M := gibbsTrace β (acuteHamiltonian L d κ g A₂)
    set tL := gibbsTrace β (acuteHamiltonian L d κ g AL)
    set tR := gibbsTrace β (acuteHamiltonian L d κ g AR)
    have hM_pos : 0 < M := gibbsTrace_acuteHamiltonian_pos L d κ g β A₂
    have htL_pos : 0 < tL := gibbsTrace_acuteHamiltonian_pos L d κ g β AL
    have htR_pos : 0 < tR := gibbsTrace_acuteHamiltonian_pos L d κ g β AR
    have htL_le : tL ≤ M := hA₂_max AL
    have htR_le : tR ≤ M := hA₂_max AR
    have htL_eq : tL = M := by nlinarith
    have htR_eq : tR = M := by nlinarith
    have hcard_lt :
        (nnDirectedSupport L d AL).card + (nnDirectedSupport L d AR).card < 2 * k₀ := by
      dsimp only [k₀]
      rw [← hAmax_card, ← hA₂_card]
      exact card_reflect_sum_lt A₂ hyL hyR hyA₂
    have hmin_lt : (nnDirectedSupport L d AL).card < k₀ ∨
        (nnDirectedSupport L d AR).card < k₀ := by omega
    rcases hmin_lt with hLt | hRt
    · exact Nat.find_min hexP hLt
        ⟨AL, isBoundedNNGauge_reflectLeft hA₂_bnd,
          fun B ↦ (hA₂_max B).trans htL_eq.symm.le, rfl⟩
    · exact Nat.find_min hexP hRt
        ⟨AR, isBoundedNNGauge_reflectRight hA₂_bnd,
          fun B ↦ (hA₂_max B).trans htR_eq.symm.le, rfl⟩
  have hAzero : Amax = 0 :=
    gaugeField_eq_zero_of_support_empty hAmax_bnd (hAmax_card.trans hk₀_zero)
  simpa [hAzero] using hAmax_max tildeA

end ZeroMaximizer

/-! ### Theorem 5.1 and ground-state energy minimization -/

section MainTheorems

/-- Theorem 5.1 (`main.tex` `\label{maintheorem}`): for all $L \ge 1, d \ge 1, \kappa \in
\mathbb{R}, g \ge 0, \beta \ge 0$, and every classical gauge field $\tilde{A}$, the fermionic
partition function is maximized at $\tilde{A} = 0$:
$$
\mathrm{Tr}\exp\bigl[-\beta\bigl(\bar{H}_{\mathrm{hop}}^{(\Lambda)}(\tilde{A}) +
\bar{H}_{\mathrm{int}}^{(\Lambda)}(\tilde{A})\bigr)\bigr] \le
\mathrm{Tr}\exp\bigl[-\beta\bigl(\bar{H}_{\mathrm{hop}}^{(\Lambda)}(0) +
\bar{H}_{\mathrm{int}}^{(\Lambda)}(0)\bigr)\bigr].
$$ -/
theorem partitionFun_le_zero (L d : ℕ) [NeZero L] [NeZero d]
    (κ g β : ℝ) (hg : 0 ≤ g) (hβ : 0 ≤ β) (tildeA : GaugeField L d) :
    partitionFun L d κ g β tildeA ≤ partitionFun L d κ g β 0 := by
  have hspin := partitionFun_sq_le_acuteHamiltonian L d κ g β hg hβ tildeA
  have hA := gibbsTrace_acuteHamiltonian_le_zero L d κ g β hg hβ tildeA
  have hnegA := gibbsTrace_acuteHamiltonian_le_zero L d κ g β hg hβ (-tildeA)
  have h0pos : 0 ≤ gibbsTrace β (acuteHamiltonian L d κ g 0) :=
    (gibbsTrace_acuteHamiltonian_pos L d κ g β 0).le
  have hneg_pos : 0 ≤ gibbsTrace β (acuteHamiltonian L d κ g (-tildeA)) :=
    (gibbsTrace_acuteHamiltonian_pos L d κ g β (-tildeA)).le
  have hprod :
      gibbsTrace β (acuteHamiltonian L d κ g tildeA) *
          gibbsTrace β (acuteHamiltonian L d κ g (-tildeA)) ≤
        (partitionFun L d κ g β 0) ^ 2 := by
    have hmul :
        gibbsTrace β (acuteHamiltonian L d κ g tildeA) *
            gibbsTrace β (acuteHamiltonian L d κ g (-tildeA)) ≤
          gibbsTrace β (acuteHamiltonian L d κ g 0) *
            gibbsTrace β (acuteHamiltonian L d κ g 0) :=
      mul_le_mul hA hnegA hneg_pos h0pos
    simpa only [sq, acuteHamiltonian_zero, partitionFun_def] using hmul
  have hsq : (partitionFun L d κ g β tildeA) ^ 2 ≤ (partitionFun L d κ g β 0) ^ 2 :=
    hspin.trans hprod
  nlinarith [partitionFun_pos L d κ g β tildeA, partitionFun_pos L d κ g β 0]

private theorem eigenvectorUnitary_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix n n ℂ) * (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2

private theorem conjTranspose_mul_eigenvectorUnitary {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2

private theorem gibbsTrace_eq_sum_exp_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    gibbsTrace β H = ∑ i : n, Real.exp (-β * hH.eigenvalues i) := by
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  let u' : (Matrix n n ℂ)ˣ :=
    ⟨Uᴴ, U, conjTranspose_mul_eigenvectorUnitary hH, eigenvectorUnitary_mul_conjTranspose hH⟩
  have hspec : H = U * Matrix.diagonal (fun i : n ↦ (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  have hsmul :
      (-β : ℝ) • H =
        (↑u'⁻¹ : Matrix n n ℂ) *
          Matrix.diagonal (fun i : n ↦ ((-β * hH.eigenvalues i : ℝ) : ℂ)) *
          (u' : Matrix n n ℂ) := by
    change (-β : ℝ) • H =
      U * Matrix.diagonal (fun i : n ↦ ((-β * hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ
    calc
      (-β : ℝ) • H =
          U * ((-β : ℝ) • Matrix.diagonal (fun i : n ↦ (hH.eigenvalues i : ℂ))) * Uᴴ := by
        conv_lhs => rw [hspec]
        rw [← smul_mul_assoc, ← mul_smul_comm]
      _ = U * Matrix.diagonal (fun i : n ↦ ((-β * hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
        congr 2
        ext i j
        simp only [Matrix.smul_apply, Matrix.diagonal_apply, Complex.real_smul]
        split_ifs <;> push_cast <;> ring
  have hexp :
      NormedSpace.exp ((-β : ℝ) • H) =
        U * Matrix.diagonal (fun i : n ↦ ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
    rw [hsmul, Matrix.exp_units_conj', Matrix.exp_diagonal]
    change U * Matrix.diagonal _ * Uᴴ = U * Matrix.diagonal _ * Uᴴ
    congr 2
    refine congrArg Matrix.diagonal ?_
    ext i
    rw [congrFun (Pi.exp_def _) i, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  rw [gibbsTrace_def, hexp, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    conjTranspose_mul_eigenvectorUnitary hH, Matrix.one_mul, Matrix.trace_diagonal, map_sum]
  simp only [RCLike.re_eq_complex_re, Complex.ofReal_re]

private theorem minEigenvalue_le_of_gibbsTrace_le {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {H₁ H₂ : Matrix n n ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hle : ∀ β : ℝ, 0 ≤ β → gibbsTrace β H₂ ≤ gibbsTrace β H₁) :
    minEigenvalue hH₁ ≤ minEigenvalue hH₂ := by
  by_contra hlt
  push Not at hlt
  have hΔ : 0 < minEigenvalue hH₁ - minEigenvalue hH₂ := sub_pos.mpr hlt
  let N : ℝ := Fintype.card n
  have hNpos : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos (α := n))
  let β : ℝ := (|Real.log N| + 1) / (minEigenvalue hH₁ - minEigenvalue hH₂)
  have hβpos : 0 < β := div_pos (by positivity) hΔ
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_minEigenvalue hH₂
  have hlo : Real.exp (-β * minEigenvalue hH₂) ≤ gibbsTrace β H₂ := by
    rw [gibbsTrace_eq_sum_exp_eigenvalues hH₂ β, ← hi₀]
    exact Finset.single_le_sum (f := fun i : n ↦ Real.exp (-β * hH₂.eigenvalues i))
      (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)
  have hhi : gibbsTrace β H₁ ≤ N * Real.exp (-β * minEigenvalue hH₁) := by
    rw [gibbsTrace_eq_sum_exp_eigenvalues hH₁ β]
    calc
      ∑ i : n, Real.exp (-β * hH₁.eigenvalues i) ≤
          ∑ _i : n, Real.exp (-β * minEigenvalue hH₁) := by
        refine Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr ?_
        have hmi := minEigenvalue_le hH₁ i
        nlinarith [hβpos]
      _ = N * Real.exp (-β * minEigenvalue hH₁) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hexp :
      Real.exp (-β * minEigenvalue hH₂) ≤ N * Real.exp (-β * minEigenvalue hH₁) :=
    hlo.trans ((hle β hβpos.le).trans hhi)
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rw [Real.log_mul hNpos.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_exp] at hlog
  have hmul : β * (minEigenvalue hH₁ - minEigenvalue hH₂) = |Real.log N| + 1 :=
    div_mul_cancel₀ _ hΔ.ne'
  have hle_abs : Real.log N ≤ |Real.log N| := le_abs_self _
  linarith

/-- Ground-state energy minimization for the fermionic Hamiltonian
$\bar{H}_{\mathrm{hop}}^{(\Lambda)}(\tilde{A}) + \bar{H}_{\mathrm{int}}^{(\Lambda)}(\tilde{A})$:
the configuration $\tilde{A} = 0$ minimizes the lowest eigenvalue for all $L \ge 1, d \ge 1,
\kappa \in \mathbb{R}, g \ge 0$. -/
theorem minEigenvalue_fermionHamiltonian_zero_le (L d : ℕ) [NeZero L] [NeZero d]
    (κ g : ℝ) (hg : 0 ≤ g) (tildeA : GaugeField L d) :
    minEigenvalue (isHermitian_fermionHamiltonian L d κ g 0) ≤
      minEigenvalue (isHermitian_fermionHamiltonian L d κ g tildeA) :=
  minEigenvalue_le_of_gibbsTrace_le
    (isHermitian_fermionHamiltonian L d κ g 0)
    (isHermitian_fermionHamiltonian L d κ g tildeA)
    fun β hβ ↦ by
      simpa only [partitionFun_def, fermionHamiltonian_def] using
        partitionFun_le_zero L d κ g β hg hβ tildeA

/-- Hermiticity of the full $\pi$-flux-shifted Hamiltonian $\bar{H}^{(\Lambda)}(\tilde{A})$. -/
theorem isHermitian_barFullHamiltonian (L d : ℕ) [NeZero L] (κ g K : ℝ)
    (tildeA : GaugeField L d) :
    (barFullHamiltonian L d κ g K tildeA).IsHermitian := by
  rw [barFullHamiltonian_def, ← fermionHamiltonian_def]
  refine (isHermitian_fermionHamiltonian L d κ g tildeA).sub ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
    Complex.conj_ofReal]

/-- Hermiticity of the original-gauge full Hamiltonian $H^{(\Lambda)}(A)$. -/
theorem isHermitian_fullHamiltonian (L d : ℕ) [NeZero L] (κ g K : ℝ) (A : GaugeField L d) :
    (fullHamiltonian L d κ g K A).IsHermitian := by
  rw [fullHamiltonian_def]
  refine ((isHermitian_hopHamiltonian L d κ A).add (isHermitian_intHamiltonian L d g A)).add ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
    Complex.conj_ofReal]

private theorem gibbsTrace_sub_real_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (c β : ℝ) :
    gibbsTrace β (H - ((c : ℝ) : ℂ) • (1 : Matrix n n ℂ)) =
      Real.exp (β * c) * gibbsTrace β H := by
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  let u' : (Matrix n n ℂ)ˣ :=
    ⟨Uᴴ, U, conjTranspose_mul_eigenvectorUnitary hH, eigenvectorUnitary_mul_conjTranspose hH⟩
  have hspec : H = U * Matrix.diagonal (fun i : n ↦ (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  have hsub_spec :
      H - ((c : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
        U * Matrix.diagonal (fun i : n ↦ ((hH.eigenvalues i - c : ℝ) : ℂ)) * Uᴴ := by
    have hdiag :
        Matrix.diagonal (fun i : n ↦ (hH.eigenvalues i : ℂ)) - ((c : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
          Matrix.diagonal (fun i : n ↦ ((hH.eigenvalues i - c : ℝ) : ℂ)) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs <;> push_cast <;> ring
    rw [← hdiag, Matrix.mul_sub, Matrix.sub_mul, ← hspec]
    congr 1
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, eigenvectorUnitary_mul_conjTranspose hH]
  have hsmul :
      (-β : ℝ) • (H - ((c : ℝ) : ℂ) • (1 : Matrix n n ℂ)) =
        (↑u'⁻¹ : Matrix n n ℂ) *
          Matrix.diagonal (fun i : n ↦ ((-β * (hH.eigenvalues i - c) : ℝ) : ℂ)) *
          (u' : Matrix n n ℂ) := by
    change (-β : ℝ) • (H - ((c : ℝ) : ℂ) • (1 : Matrix n n ℂ)) =
      U * Matrix.diagonal (fun i : n ↦ ((-β * (hH.eigenvalues i - c) : ℝ) : ℂ)) * Uᴴ
    conv_lhs => rw [hsub_spec]
    rw [← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, Complex.real_smul]
    split_ifs <;> push_cast <;> ring
  have hexp :
      NormedSpace.exp ((-β : ℝ) • (H - ((c : ℝ) : ℂ) • (1 : Matrix n n ℂ))) =
        U * Matrix.diagonal (fun i : n ↦ ((Real.exp (-β * (hH.eigenvalues i - c)) : ℝ) : ℂ)) *
          Uᴴ := by
    rw [hsmul, Matrix.exp_units_conj', Matrix.exp_diagonal]
    change U * Matrix.diagonal _ * Uᴴ = U * Matrix.diagonal _ * Uᴴ
    congr 2
    refine congrArg Matrix.diagonal ?_
    ext i
    rw [congrFun (Pi.exp_def _) i, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  rw [gibbsTrace_def, hexp, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    conjTranspose_mul_eigenvectorUnitary hH, Matrix.one_mul, Matrix.trace_diagonal, map_sum]
  simp only [RCLike.re_eq_complex_re, Complex.ofReal_re,
    gibbsTrace_eq_sum_exp_eigenvalues hH β, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- Partition-function bound for the full $\pi$-flux-shifted Hamiltonian
$\bar{H}^{(\Lambda)}(\tilde{A})$ (`main.tex` `\label{fullbarHtildeA}`) when $K \ge 0$ and
$g \ge 0$. -/
theorem gibbsTrace_barFullHamiltonian_le_zero (L d : ℕ) [NeZero L] [NeZero d]
    (κ g K β : ℝ) (hg : 0 ≤ g) (hK : 0 ≤ K) (hβ : 0 ≤ β) (tildeA : GaugeField L d) :
    gibbsTrace β (barFullHamiltonian L d κ g K tildeA) ≤
      gibbsTrace β (barFullHamiltonian L d κ g K 0) := by
  have hc_le :
      K * ∑ p : Plaquette L d, Real.cos (plaquetteFlux tildeA p) ≤
        K * ∑ p : Plaquette L d, Real.cos (plaquetteFlux (0 : GaugeField L d) p) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) hK
    simpa only [plaquetteFlux_zero, Real.cos_zero] using Real.cos_le_one (plaquetteFlux tildeA p)
  rw [barFullHamiltonian_def, ← fermionHamiltonian_def, barFullHamiltonian_def,
    ← fermionHamiltonian_def,
    gibbsTrace_sub_real_smul_one (isHermitian_fermionHamiltonian L d κ g tildeA),
    gibbsTrace_sub_real_smul_one (isHermitian_fermionHamiltonian L d κ g 0)]
  refine mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc_le hβ)) ?_
    (gibbsTrace_pos (isHermitian_fermionHamiltonian L d κ g tildeA) β).le (Real.exp_pos _).le
  simpa only [partitionFun_def, fermionHamiltonian_def] using
    partitionFun_le_zero L d κ g β hg hβ tildeA

/-- Ground-state energy minimization for $\bar{H}^{(\Lambda)}(\tilde{A})$ (`main.tex` lines
883–885, 891): for all $L \ge 1, d \ge 1, \kappa \in \mathbb{R}, g \ge 0, K \ge 0$, the zero
fluctuation gauge field $\tilde{A} = 0$ minimizes the ground-state energy of
$\bar{H}^{(\Lambda)}(\tilde{A})$. -/
theorem minEigenvalue_barFullHamiltonian_zero_le (L d : ℕ) [NeZero L] [NeZero d]
    (κ g K : ℝ) (hg : 0 ≤ g) (hK : 0 ≤ K) (tildeA : GaugeField L d) :
    minEigenvalue (isHermitian_barFullHamiltonian L d κ g K 0) ≤
      minEigenvalue (isHermitian_barFullHamiltonian L d κ g K tildeA) :=
  minEigenvalue_le_of_gibbsTrace_le
    (isHermitian_barFullHamiltonian L d κ g K 0)
    (isHermitian_barFullHamiltonian L d κ g K tildeA)
    fun β hβ ↦ gibbsTrace_barFullHamiltonian_le_zero L d κ g K β hg hK hβ tildeA

private theorem fullHamiltonian_congr_nn {L d : ℕ} [NeZero L] (κ g K : ℝ)
    {A B : GaugeField L d} (h : ∀ x y : Site L d, IsNearestNeighbor x y → A x y = B x y) :
    fullHamiltonian L d κ g K A = fullHamiltonian L d κ g K B := by
  have hhop : hopHamiltonian L d κ A = hopHamiltonian L d κ B := by
    rw [hopHamiltonian_def, hopHamiltonian_def]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    rw [mem_nearestNeighborBonds_iff] at hb
    refine Sym2.ind (fun x y hxy ↦ ?_) b hb
    rw [isNearestNeighborBond_mk] at hxy
    rw [hopBondOp_mk, hopBondOp_mk, h x y hxy]
  have hint : intHamiltonian L d g A = intHamiltonian L d g B := by
    rw [intHamiltonian_def, intHamiltonian_def]
    congr 1
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [mem_nearestNeighborBonds_iff] at hb
    refine Sym2.ind (fun x y hxy ↦ ?_) b hb
    rw [isNearestNeighborBond_mk] at hxy
    rw [intBondOp_mk, intBondOp_mk, h x y hxy]
  have hflux : ∀ p : Plaquette L d, plaquetteFlux A p = plaquetteFlux B p := fun p ↦ by
    rw [plaquetteFlux_def, plaquetteFlux_def]
    have h1 : IsNearestNeighbor p.base (p.base + unitVec L d p.dir1) :=
      (isNearestNeighbor_iff _ _).mpr ⟨p.dir1, Or.inl rfl⟩
    have h2 : IsNearestNeighbor (p.base + unitVec L d p.dir1)
        (p.base + unitVec L d p.dir1 + unitVec L d p.dir2) :=
      (isNearestNeighbor_iff _ _).mpr ⟨p.dir2, Or.inl rfl⟩
    have h3 : IsNearestNeighbor (p.base + unitVec L d p.dir1 + unitVec L d p.dir2)
        (p.base + unitVec L d p.dir2) :=
      (isNearestNeighbor_iff _ _).mpr ⟨p.dir1, Or.inr (add_right_comm _ _ _)⟩
    have h4 : IsNearestNeighbor (p.base + unitVec L d p.dir2) p.base :=
      (isNearestNeighbor_iff _ _).mpr ⟨p.dir2, Or.inr rfl⟩
    rw [h _ _ h1, h _ _ h2, h _ _ h3, h _ _ h4]
  rw [fullHamiltonian_def, fullHamiltonian_def, hhop, hint]
  congr 2
  exact congrArg (fun x ↦ ((K * x : ℝ) : ℂ))
    (Finset.sum_congr rfl fun p _ ↦ congrArg Real.cos (hflux p))

private theorem piFluxGauge_sub_zero_nn {L d : ℕ} (hL : 2 ≤ L) (A : GaugeField L d) :
    ∀ x y : Site L d,
      IsNearestNeighbor x y → piFluxGauge hL (A - piFluxGauge hL 0) x y = A x y := by
  intro x y hxy
  rcases (isNearestNeighbor_iff x y).mp hxy with ⟨i, rfl | rfl⟩
  · simp only [piFluxGauge_apply_add_unitVec, GaugeField.sub_apply, GaugeField.zero_apply,
      add_zero]
    ring
  · simp only [piFluxGauge_apply_add_unitVec_left, GaugeField.sub_apply, GaugeField.zero_apply,
      add_zero]
    ring

/-- Ground-state energy minimization for the original Section 2 Hamiltonian $H^{(\Lambda)}(A)$
(`main.tex` Equation (2.5), lines 883–885): for every $L \ge 2$, $d \ge 1$, $\kappa \in
\mathbb{R}$, $g \ge 0$, and $K \ge 0$, the $\pi$-flux gauge field `piFluxGauge hL 0` minimizes the
ground-state energy of $H^{(\Lambda)}(A)$ over all classical gauge fields $A$. -/
theorem minEigenvalue_fullHamiltonian_piFluxGauge_le (L d : ℕ) [NeZero L] (hL : 2 ≤ L)
    [NeZero d] (κ g K : ℝ) (hg : 0 ≤ g) (hK : 0 ≤ K) (A : GaugeField L d) :
    minEigenvalue (isHermitian_fullHamiltonian L d κ g K (piFluxGauge hL 0)) ≤
      minEigenvalue (isHermitian_fullHamiltonian L d κ g K A) := by
  have hpi0 : fullHamiltonian L d κ g K (piFluxGauge hL 0) = barFullHamiltonian L d κ g K 0 :=
    fullHamiltonian_piFluxGauge hL κ g K 0
  have hpiA : fullHamiltonian L d κ g K A =
      barFullHamiltonian L d κ g K (A - piFluxGauge hL 0) :=
    (fullHamiltonian_congr_nn κ g K (piFluxGauge_sub_zero_nn hL A)).symm.trans
      (fullHamiltonian_piFluxGauge hL κ g K (A - piFluxGauge hL 0))
  exact minEigenvalue_le_of_gibbsTrace_le
    (isHermitian_fullHamiltonian L d κ g K (piFluxGauge hL 0))
    (isHermitian_fullHamiltonian L d κ g K A)
    fun β hβ ↦ by
      rw [hpi0, hpiA]
      exact gibbsTrace_barFullHamiltonian_le_zero L d κ g K β hg hK hβ (A - piFluxGauge hL 0)

end MainTheorems

/-! ### Pure-gauge equivalence class and on-site Cooper correlation (`Abstract` / §3 / §6) -/

section PureGaugeClass

/-- Zero plaquette flux $\tilde{F}_\wp = 0$ for every pure-gauge field
$\tilde{A}_{x,y} = \varphi_x - \varphi_y$. -/
@[simp]
theorem plaquetteFlux_pureGauge {L d : ℕ} (φ : Site L d → ℝ) (p : Plaquette L d) :
    plaquetteFlux (pureGauge φ) p = 0 := by
  rw [plaquetteFlux_def]
  simp only [pureGauge_apply]
  ring

/-- Every pure-gauge configuration $\tilde{A} = \mathrm{pureGauge}\,\varphi$ has the same full
partition function as $\tilde{A} = 0$. -/
theorem gibbsTrace_barFullHamiltonian_pureGauge (L d : ℕ) [NeZero L]
    (κ g K β : ℝ) (φ : Site L d → ℝ) :
    gibbsTrace β (barFullHamiltonian L d κ g K (pureGauge φ)) =
      gibbsTrace β (barFullHamiltonian L d κ g K 0) := by
  let U := gaugeTransformUnitary L d φ
  have hU₁ : U * Uᴴ = 1 := gaugeTransformUnitary_mul_conjTranspose L d φ
  have hU₂ : Uᴴ * U = 1 := conjTranspose_mul_gaugeTransformUnitary L d φ
  have hconj :
      Uᴴ * barFullHamiltonian L d κ g K (pureGauge φ) * U =
        barFullHamiltonian L d κ g K 0 := by
    rw [barFullHamiltonian_def, ← fermionHamiltonian_def, barFullHamiltonian_def,
      ← fermionHamiltonian_def, Matrix.mul_sub, Matrix.sub_mul,
      conj_gaugeTransformUnitary_fermionHamiltonian_pureGauge,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU₂]
    simp only [plaquetteFlux_pureGauge, plaquetteFlux_zero]
  have htr :
      gibbsTrace β (Uᴴ * barFullHamiltonian L d κ g K (pureGauge φ) * U) =
        gibbsTrace β (barFullHamiltonian L d κ g K (pureGauge φ)) := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      gibbsTrace_conj_unitary (U := Uᴴ) (H := barFullHamiltonian L d κ g K (pureGauge φ))
        (by simpa only [Matrix.conjTranspose_conjTranspose] using hU₂)
        (by simpa only [Matrix.conjTranspose_conjTranspose] using hU₁) β
  rw [← htr, hconj]

/-- Every pure-gauge configuration $\tilde{A} = \mathrm{pureGauge}\,\varphi$ achieves the same
minimum ground-state energy as $\tilde{A} = 0$. -/
theorem minEigenvalue_barFullHamiltonian_pureGauge (L d : ℕ) [NeZero L]
    (κ g K : ℝ) (φ : Site L d → ℝ) :
    minEigenvalue (isHermitian_barFullHamiltonian L d κ g K (pureGauge φ)) =
      minEigenvalue (isHermitian_barFullHamiltonian L d κ g K 0) :=
  le_antisymm
    (minEigenvalue_le_of_gibbsTrace_le
      (isHermitian_barFullHamiltonian L d κ g K (pureGauge φ))
      (isHermitian_barFullHamiltonian L d κ g K 0)
      fun β _ ↦ (gibbsTrace_barFullHamiltonian_pureGauge L d κ g K β φ).symm.le)
    (minEigenvalue_le_of_gibbsTrace_le
      (isHermitian_barFullHamiltonian L d κ g K 0)
      (isHermitian_barFullHamiltonian L d κ g K (pureGauge φ))
      fun β _ ↦ (gibbsTrace_barFullHamiltonian_pureGauge L d κ g K β φ).le)

/-- Invariance of the on-site Cooper-pair correlation under averaging over the pure-gauge
equivalence class (`main.tex` Abstract & Introduction: only off-site Cooper correlations vanish
under gauge averaging). -/
theorem gaugeAvgGroundStateExpectation_cooperPair_self (L d : ℕ) [NeZero L]
    (κ g : ℝ) (x : Site L d) :
    gaugeAvgGroundStateExpectation L d κ g
        (fun _ ↦ (cooperPairOp L d x)ᴴ * cooperPairOp L d x) =
      groundStateExpectation L d κ g ((cooperPairOp L d x)ᴴ * cooperPairOp L d x) 0 := by
  rw [gaugeAvgGroundStateExpectation_def]
  have hconst :
      (fun φ : Site L d → ℝ ↦
        groundStateExpectation L d κ g ((cooperPairOp L d x)ᴴ * cooperPairOp L d x)
          (pureGauge φ)) =
      fun _ ↦ groundStateExpectation L d κ g ((cooperPairOp L d x)ᴴ * cooperPairOp L d x) 0 := by
    ext φ
    rw [groundStateExpectation_cooperPair_pureGauge, ← Complex.exp_add]
    have h0 : -2 * I * (φ x : ℂ) + 2 * I * (φ x : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_mul]
  rw [hconst, MeasureTheory.integral_const, MeasureTheory.measureReal_def,
    MeasureTheory.measure_univ, ENNReal.toReal_one, one_smul]

end PureGaugeClass

/-! ### Joint non-vacuity witness at $L = 2, d = 3, \kappa = 1, g = 1, K = 1, \beta = 1$ -/

section NonVacuity

private noncomputable def nonvacuousGauge : GaugeField 2 3 where
  toFun x y :=
    if x = 0 ∧ y = unitVec 2 3 0 then Real.pi / 2
    else if x = unitVec 2 3 0 ∧ y = 0 then -(Real.pi / 2)
    else 0
  map_swap' x y := by
    have hne : (0 : Site 2 3) ≠ unitVec 2 3 0 :=
      IsNearestNeighbor.ne
        ((isNearestNeighbor_iff (0 : Site 2 3) (unitVec 2 3 0)).mpr
          ⟨0, Or.inl (zero_add _).symm⟩)
    by_cases h1 : y = 0 ∧ x = unitVec 2 3 0 <;> by_cases h2 : x = 0 ∧ y = unitVec 2 3 0
    · exact absurd (h2.1.symm.trans h1.2) hne
    · rcases h1 with ⟨rfl, rfl⟩
      simp [hne, hne.symm]
    · rcases h2 with ⟨rfl, rfl⟩
      simp [hne, hne.symm]
    · simp only [eq_false h1, eq_false h2, ↓reduceIte, neg_zero,
        eq_false (fun (h : y = unitVec 2 3 0 ∧ x = 0) ↦ h2 ⟨h.2, h.1⟩),
        eq_false (fun (h : x = unitVec 2 3 0 ∧ y = 0) ↦ h1 ⟨h.2, h.1⟩)]

/-- Joint non-vacuity theorem showing all standing hypotheses ($L = 2 \ge 2$, $d = 3 \ge 3$,
$\kappa = 1$, $g = 1 \ge 0$, $K = 1 > 0$, $\beta = 1 \ge 0$) and conclusions hold simultaneously on
a concrete non-zero classical gauge field, including $\pi$-flux on all plaquettes, Theorem 5.1,
ground-state energy minimization in both gauges, and Section 6 Cooper/string correlation
behavior. -/
theorem maintheorem_nonvacuous :
    ∃ (tildeA : GaugeField 2 3) (x y : Site 2 3) (γ : LatticePath 2 3 x y),
      tildeA ≠ 0 ∧ x ≠ y ∧
      (∀ p : Plaquette 2 3,
        Real.cos (plaquetteFlux (piFluxGauge (by omega : 2 ≤ 2) 0) p) = -1) ∧
      partitionFun 2 3 1 1 1 tildeA ≤ partitionFun 2 3 1 1 1 0 ∧
      minEigenvalue (isHermitian_barFullHamiltonian 2 3 1 1 1 0) ≤
        minEigenvalue (isHermitian_barFullHamiltonian 2 3 1 1 1 tildeA) ∧
      minEigenvalue (isHermitian_fullHamiltonian 2 3 1 1 1 (piFluxGauge (by omega : 2 ≤ 2) 0)) ≤
        minEigenvalue
          (isHermitian_fullHamiltonian 2 3 1 1 1 (piFluxGauge (by omega : 2 ≤ 2) tildeA)) ∧
      gaugeAvgGroundStateExpectation 2 3 1 1
        (fun _ ↦ (cooperPairOp 2 3 x)ᴴ * cooperPairOp 2 3 y) = 0 ∧
      gaugeAvgGroundStateExpectation 2 3 1 1 (stringCooperPairOp 2 3 γ) =
        groundStateExpectation 2 3 1 1 ((cooperPairOp 2 3 x)ᴴ * cooperPairOp 2 3 y) 0 := by
  let x : Site 2 3 := 0
  let y : Site 2 3 := unitVec 2 3 0
  have hxy_nn : IsNearestNeighbor x y :=
    (isNearestNeighbor_iff x y).mpr ⟨0, Or.inl (zero_add _).symm⟩
  have hne : x ≠ y := hxy_nn.ne
  have hAnon0 : nonvacuousGauge ≠ 0 := by
    intro h0
    have heval := congrArg (fun f : GaugeField 2 3 ↦ f 0 (unitVec 2 3 0)) h0
    simp only [nonvacuousGauge, GaugeField.zero_apply, and_self, reduceIte] at heval
    linarith [Real.pi_pos]
  refine ⟨nonvacuousGauge, x, y, LatticePath.single hxy_nn, hAnon0, hne,
    fun p ↦ cos_plaquetteFlux_piFluxGauge_zero (by omega : 2 ≤ 2) p,
    partitionFun_le_zero 2 3 1 1 1 (by norm_num) (by norm_num) nonvacuousGauge,
    minEigenvalue_barFullHamiltonian_zero_le 2 3 1 1 1 (by norm_num) (by norm_num)
      nonvacuousGauge,
    minEigenvalue_fullHamiltonian_piFluxGauge_le 2 3 (by omega : 2 ≤ 2) 1 1 1
      (by norm_num) (by norm_num) (piFluxGauge (by omega : 2 ≤ 2) nonvacuousGauge),
    gaugeAvgGroundStateExpectation_cooperPair_eq_zero 2 3 1 1 hne,
    gaugeAvgGroundStateExpectation_stringCooperPair 2 3 1 1 (LatticePath.single hxy_nn)⟩

end NonVacuity

end Papers.arxiv_2205_00835
