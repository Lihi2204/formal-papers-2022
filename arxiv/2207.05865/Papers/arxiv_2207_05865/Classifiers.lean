module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Jäger, Roman V. Krems, "Universal
   expressiveness of variational quantum classifiers and quantum kernels for support vector
   machines", arXiv:2207.05865v2, https://arxiv.org/abs/2207.05865v2, DOI:
   https://doi.org/10.1038/s41467-023-36144-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05865.Defs
public import Papers.arxiv_2207_05865.Gadgets
public import Papers.arxiv_2207_05865.TrainingData
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# VQC, QSVM, and QSVM Counterexamples & Repair

This module formalizes the classification algorithms and expressiveness proofs of Jäger and Krems
(`arXiv:2207.05865`, `main.tex:336-446, 485-524`):

- **Variational Quantum Classifier (VQC)** (`main.tex:336-381, 485-500`): measurement projectors
  `M_±`, classification probability `p_{+1}(x)`, decision rule `p_{+1}(x) > (1 - b) / 2`, proof
  that the `k`-Forrelation feature map with `W(θ) = I`, `M_{+1} = |0^n⟩⟨0^n|`, and
  `b ∈ (7 / 25, 4999 / 5000) ⊆ [-1, 1]` solves `k`-Forrelation, plus the minor sign-typo note at
  `main.tex:367`.
- **Quantum Kernel Support Vector Machine (QSVM)** (`main.tex:384-446, 510-524`): fidelity quantum
  kernel `k(x, y) = |⟨Φ(x) | Φ(y)⟩|²` (symmetry, `[0, 1]` range, positive semidefiniteness), SVM
  dual optimization problem, and decision margin.
- **Discrepancy 1 (QSVM `m = 2` counterexamples and sharp `m = 3` repair)**:
  1. For every `n ≥ 3`, odd `k ≥ 3`, and `j₀ ≠ j₁`, the negative test sample `x⁻_{j₁}` has
     `k(x⁺, x⁻_{j₁}) = 0 = k(x⁻_{j₀}, x⁻_{j₁})`, refuting `main.tex:437` and causing every
     `b ∈ (7α/25, 4999α/5000)` (`main.tex:444`) to misclassify `x⁻_{j₁}` as `+1`.
  2. On `n = 3, k = 7`, for **every** choice of single negative training sample `x⁻_j`
     (`j : Fin 3`), an explicit valid yes-instance `s⁺` achieves `Φ(s⁺) = 5/8 ≥ 3/5` and
     `⟨e_j | U_{F(s⁺)} | 0³⟩ = -5/8`, so `k(x⁺, s⁺) = k(x⁻_j, s⁺) = 25/64`, matching the zero
     difference of `s⁻ = x⁻_{j'}` (`j' ≠ j`): **no** `(α, b) ∈ ℝ²` separates `Π_+` and `Π_-` with
     the `m = 2` training set `{x⁺, x⁻_j}`.
  3. **Sharp `m = 3` repair**: adding a second orthogonal negative training sample gives
     `{(x⁺, +1), (x⁻_0, -1), (x⁻_1, -1)}` with kernel matrix `I₃`, unique optimal dual solution
     `α* = (α₀*, α₀*/2, α₀*/2)` where `α₀* = min (4 / 3) C > 0`, and exact classification of all
     `s ∈ explicitKForrelation.yes ∪ explicitKForrelation.no` of dimension `n` for every
     `b ∈ (-α₀*/25, -α₀*/10000) ⊆ [-1, 1]`.
-/

public section

namespace Papers.arxiv_2207_05865

open Cslib.Quantum
open Matrix Finset BigOperators

/-! ### Auxiliary norm helper -/

private theorem norm_ket_eq_one {n : ℕ} (z : Fin n → Bool) : ‖ket z‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ x : Fin n → Bool, ‖(ket z).ofLp x‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single z]
    · simp [ket_apply]
    · intro x _ hxz; simp [ket_apply, hxz]
    · intro hz; exact absurd (mem_univ z) hz
  rw [hsum, Real.sqrt_one]

private theorem sum_measureProb_singleton {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    ∑ z : Fin n → Bool, measureProb ψ {z} = 1 := by
  have hsq : ‖ψ‖ ^ 2 = 1 := by rw [hψ]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa [measureProb] using hsq

/-! ### Variational Quantum Classifier (VQC) (`main.tex:336-381, 485-500`) -/

/-- Positive VQC measurement projector `M_+ = (1 / 2)(I + ∑_z h_z |z⟩⟨z|)` (`main.tex:498`). -/
noncomputable def vqcProjectorPlus {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
    Matrix.diagonal (fun z => (h z : ℂ)))

/-- Negative VQC measurement projector `M_- = (1 / 2)(I - ∑_z h_z |z⟩⟨z|)` (`main.tex:498`). -/
noncomputable def vqcProjectorMinus {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
    Matrix.diagonal (fun z => (h z : ℂ)))

theorem vqcProjectorPlus_apply {n : ℕ} (h : (Fin n → Bool) → ℝ) (y x : Fin n → Bool) :
    vqcProjectorPlus h y x = if y = x then ((1 + h y : ℝ) / 2 : ℂ) else 0 := by
  simp only [vqcProjectorPlus, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  split_ifs
  · push_cast; ring
  · simp

theorem vqcProjectorPlus_add_minus {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    vqcProjectorPlus h + vqcProjectorMinus h = 1 := by
  ext y x
  simp only [Matrix.add_apply, vqcProjectorPlus, vqcProjectorMinus, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> ring

theorem vqcProjectorPlus_mul_self {n : ℕ} {h : (Fin n → Bool) → ℝ} (hh : IsSignValued h) :
    vqcProjectorPlus h * vqcProjectorPlus h = vqcProjectorPlus h := by
  ext y x
  rw [Matrix.mul_apply, vqcProjectorPlus_apply]
  rw [Finset.sum_eq_single y]
  · rw [vqcProjectorPlus_apply, vqcProjectorPlus_apply, ite_eq_left rfl]
    by_cases hyx : y = x
    · rw [ite_eq_left hyx]
      rcases hh.eq_one_or_neg_one y with hy | hy <;> simp [hy]
    · rw [ite_eq_right hyx, mul_zero]
  · intro z _ hzy
    rw [vqcProjectorPlus_apply, ite_eq_right (Ne.symm hzy), zero_mul]
  · intro hy; exact absurd (mem_univ y) hy

theorem vqcProjectorPlus_isHermitian {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    (vqcProjectorPlus h).IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, vqcProjectorPlus_apply]
  by_cases hyx : y = x
  · subst hyx; simp
  · have hxy : x ≠ y := Ne.symm hyx
    simp [hyx, hxy]

/-- Sign assignment `h_z` selecting the `|0^n⟩⟨0^n|` observable: `+1` at `0^n`, `-1` elsewhere. -/
def vqcZeroIndicator (n : ℕ) : (Fin n → Bool) → ℝ :=
  fun z => if z = zeroBits n then 1 else -1

theorem vqcZeroIndicator_isSignValued (n : ℕ) : IsSignValued (vqcZeroIndicator n) := by
  rw [isSignValued_iff]
  intro x
  dsimp only [vqcZeroIndicator]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem vqcProjectorPlus_zeroIndicator_apply (n : ℕ) (y x : Fin n → Bool) :
    vqcProjectorPlus (vqcZeroIndicator n) y x =
      if y = zeroBits n ∧ x = zeroBits n then 1 else 0 := by
  rw [vqcProjectorPlus_apply]
  dsimp only [vqcZeroIndicator]
  by_cases hy : y = zeroBits n <;> by_cases hx : x = zeroBits n
  · subst hy; subst hx; norm_num
  · have hyx : y ≠ x := by rw [hy]; exact Ne.symm hx
    simp [hyx, hx]
  · have hyx : y ≠ x := by rw [hx]; exact hy
    simp [hyx, hy]
  · by_cases hyx : y = x
    · simp [hyx, hx]
    · simp [hyx, hy]

/-- VQC binary measurement probability `p(x) = ⟨Φ(x) | W† M W | Φ(x)⟩` (`main.tex:340, 487`). -/
noncomputable def vqcProb {n : ℕ} (U W : unitaryGroup (Fin n → Bool) ℂ)
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℝ :=
  let ψ := unitaryEquiv W (unitaryEquiv U (ket (zeroBits n)))
  (inner ℂ ψ (WithLp.toLp 2 (M.mulVec ψ.ofLp))).re

/-- With `W = I` and `M_+ = |0^n⟩⟨0^n|`, the VQC probability equals the computational-basis
probability `|⟨0^n | U | 0^n⟩|²` (`main.tex:355-356`). -/
theorem vqcProb_zeroProjector {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) :
    vqcProb U 1 (vqcProjectorPlus (vqcZeroIndicator n)) =
      measureProb (unitaryEquiv U (ket (zeroBits n))) {zeroBits n} := by
  unfold vqcProb
  dsimp only
  rw [unitaryEquiv_one]
  set ψ := unitaryEquiv U (ket (zeroBits n))
  have hmul :
      (vqcProjectorPlus (vqcZeroIndicator n)).mulVec ψ.ofLp =
        fun y => if y = zeroBits n then ψ.ofLp (zeroBits n) else 0 := by
    funext y
    simp only [Matrix.mulVec, dotProduct, vqcProjectorPlus_zeroIndicator_apply]
    by_cases hy : y = zeroBits n
    · rw [Finset.sum_eq_single (zeroBits n)]
      · simp [hy]
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (mem_univ _) h
    · rw [ite_eq_right hy]
      refine sum_eq_zero fun z _ => ?_
      simp [hy]
  rw [hmul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Finset.sum_eq_single (zeroBits n)]
  · simp only [↓reduceIte, Pi.star_apply, Complex.star_def, measureProb, Finset.sum_singleton]
    have hconj :
        ((starRingEnd ℂ) (ψ.ofLp (zeroBits n)) * ψ.ofLp (zeroBits n)).re =
          ‖ψ.ofLp (zeroBits n)‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simpa [mul_comm] using hconj
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (mem_univ _) h

/-- **VQC Forrelation measurement identity (`main.tex:355-357`)**:
`p_{+1}(x) = |⟨0^n | U_{F(x)} | 0^n⟩|² = Φ_{f₁, …, fₖ}²`. -/
theorem vqcProb_forrelation {n k : ℕ} (fs : Fin k → (Fin n → Bool) → ℝ)
    (hfs : ∀ i, IsSignValued (fs i)) :
    vqcProb (forrelationUnitary fs hfs) 1 (vqcProjectorPlus (vqcZeroIndicator n)) =
      (forrelation fs) ^ 2 := by
  rw [vqcProb_zeroProjector, ← forrelation_sq_eq_measureProb fs hfs]

theorem vqcProb_multiHot (inst : MultiHotInstance) :
    vqcProb inst.unitary 1 (vqcProjectorPlus (vqcZeroIndicator inst.n)) = inst.phi ^ 2 := by
  rw [MultiHotInstance.unitary_eq, MultiHotInstance.phi_eq]
  exact vqcProb_forrelation inst.funcs inst.funcs_isSignValued

/-- VQC decision predicate `p_{+1}(x) > (1 - b) / 2` (`main.tex:345, 492`). -/
def vqcPredictsPos (pPlus b : ℝ) : Prop :=
  (1 - b) / 2 < pPlus

/-- VQC binary classification output in `{-1, +1}` (`main.tex:345, 492`). -/
noncomputable def vqcClassify (pPlus b : ℝ) : ℤ :=
  if (1 - b) / 2 < pPlus then 1 else -1

theorem vqcClassify_eq_one_iff (pPlus b : ℝ) :
    vqcClassify pPlus b = 1 ↔ vqcPredictsPos pPlus b := by
  unfold vqcClassify vqcPredictsPos
  split_ifs with h <;> simp [h]

theorem vqcClassify_eq_neg_one_iff (pPlus b : ℝ) :
    vqcClassify pPlus b = -1 ↔ ¬vqcPredictsPos pPlus b := by
  unfold vqcClassify vqcPredictsPos
  split_ifs with h <;> simp [h]

/-- **Sign correction for `main.tex:367`**: `9/25 > (1 - b)/2` holds iff `b > +7/25` (the final
interval `(7/25, 4999/5000)` at `main.tex:377` is correct, whereas intermediate line 367 writes
`b > -7/25`, refuted by `b = 0`). -/
theorem vqc_line367_threshold_iff (b : ℝ) :
    (1 - b) / 2 < (9 : ℝ) / 25 ↔ (7 : ℝ) / 25 < b := by
  constructor <;> intro h <;> linarith

theorem vqc_line367_counterexample :
    -(7 : ℝ) / 25 < 0 ∧ ¬((1 - (0 : ℝ)) / 2 < (9 : ℝ) / 25) := by
  norm_num

/-- **Universal expressiveness of VQC on `k`-Forrelation (`main.tex:349-381`)**: for every bias
`b ∈ (7 / 25, 4999 / 5000)` (which lies in `[-1, 1]`), the VQC with `U_{Φ(x)} = U_{F(x)}`,
`W(θ) = I`, and `M_{+1} = |0^n⟩⟨0^n|` predicts `+1` on every yes-instance and `-1` on every
no-instance of `kForrelationPromise n k`. -/
theorem vqc_solves_kForrelation {n k : ℕ} {b : ℝ} (hb₁ : (7 : ℝ) / 25 < b)
    (hb₂ : b < (4999 : ℝ) / 5000) :
    b ∈ Set.Icc (-1 : ℝ) 1 ∧
      (∀ (fs : Fin k → (Fin n → Bool) → Bool),
        let signFs : Fin k → (Fin n → Bool) → ℝ := fun i x => if fs i x then -1 else 1
        let hsign : ∀ i, IsSignValued (signFs i) := fun i =>
          isSignValued_iff.mpr fun x => by cases h : fs i x <;> simp [signFs, h]
        fs ∈ (kForrelationPromise n k).yes →
          vqcClassify
            (vqcProb (forrelationUnitary signFs hsign) 1 (vqcProjectorPlus (vqcZeroIndicator n)))
            b = 1) ∧
      (∀ (fs : Fin k → (Fin n → Bool) → Bool),
        let signFs : Fin k → (Fin n → Bool) → ℝ := fun i x => if fs i x then -1 else 1
        let hsign : ∀ i, IsSignValued (signFs i) := fun i =>
          isSignValued_iff.mpr fun x => by cases h : fs i x <;> simp [signFs, h]
        fs ∈ (kForrelationPromise n k).no →
          vqcClassify
            (vqcProb (forrelationUnitary signFs hsign) 1 (vqcProjectorPlus (vqcZeroIndicator n)))
            b = -1) := by
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · intro fs signFs hsign hyes
    rw [mem_kForrelationPromise_yes] at hyes
    rw [vqcClassify_eq_one_iff, vqcPredictsPos, vqcProb_forrelation]
    have hsq : (9 : ℝ) / 25 ≤ (forrelation signFs) ^ 2 := by nlinarith [hyes]
    linarith
  · intro fs signFs hsign hno
    rw [mem_kForrelationPromise_no] at hno
    rw [vqcClassify_eq_neg_one_iff, vqcPredictsPos, vqcProb_forrelation]
    have hsq : (forrelation signFs) ^ 2 ≤ (1 : ℝ) / 10000 := by
      have habs := abs_le.mp hno
      nlinarith [habs.1, habs.2]
    linarith

/-- VQC solves `explicitKForrelation` for every `b ∈ (7 / 25, 4999 / 5000)` (`main.tex:377`). -/
theorem vqc_solves_explicitKForrelation {b : ℝ} (hb₁ : (7 : ℝ) / 25 < b)
    (hb₂ : b < (4999 : ℝ) / 5000) :
    b ∈ Set.Icc (-1 : ℝ) 1 ∧
      (∀ inst ∈ explicitKForrelation.yes,
        vqcClassify
          (vqcProb inst.unitary 1 (vqcProjectorPlus (vqcZeroIndicator inst.n))) b = 1) ∧
      (∀ inst ∈ explicitKForrelation.no,
        vqcClassify
          (vqcProb inst.unitary 1 (vqcProjectorPlus (vqcZeroIndicator inst.n))) b = -1) := by
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · intro inst hyes
    rw [mem_explicitKForrelation_yes] at hyes
    rw [vqcClassify_eq_one_iff, vqcPredictsPos, vqcProb_multiHot]
    have hsq : (9 : ℝ) / 25 ≤ inst.phi ^ 2 := by nlinarith [hyes.2]
    linarith
  · intro inst hno
    rw [mem_explicitKForrelation_no] at hno
    rw [vqcClassify_eq_neg_one_iff, vqcPredictsPos, vqcProb_multiHot]
    have hsq : inst.phi ^ 2 ≤ (1 : ℝ) / 10000 := by
      have habs := abs_le.mp hno.2
      nlinarith [habs.1, habs.2]
    linarith

/-- VQC solves `explicitOddKForrelation` for every `b ∈ (7 / 25, 4999 / 5000)`. -/
theorem vqc_solves_explicitOddKForrelation {b : ℝ} (hb₁ : (7 : ℝ) / 25 < b)
    (hb₂ : b < (4999 : ℝ) / 5000) :
    b ∈ Set.Icc (-1 : ℝ) 1 ∧
      (∀ inst ∈ explicitOddKForrelation.yes,
        vqcClassify
          (vqcProb inst.unitary 1 (vqcProjectorPlus (vqcZeroIndicator inst.n))) b = 1) ∧
      (∀ inst ∈ explicitOddKForrelation.no,
        vqcClassify
          (vqcProb inst.unitary 1 (vqcProjectorPlus (vqcZeroIndicator inst.n))) b = -1) := by
  have h := vqc_solves_explicitKForrelation hb₁ hb₂
  exact ⟨h.1, fun inst hi => h.2.1 inst (explicitOddKForrelation_yes_subset hi),
    fun inst hi => h.2.2 inst (explicitOddKForrelation_no_subset hi)⟩

/-- Unconditional non-degenerate witness for `vqc_solves_explicitOddKForrelation`:
`b = 1 / 2`, `n = 3`, `k = 3`, separating `posTrainingSample 3 3 _` and
`negTrainingSample 3 3 _ 0`. -/
theorem vqc_solves_witness :
    ∃ b : ℝ, (7 : ℝ) / 25 < b ∧ b < (4999 : ℝ) / 5000 ∧
      posTrainingSample 3 3 le_rfl ∈ explicitOddKForrelation.yes ∧
      negTrainingSample 3 3 le_rfl 0 ∈ explicitOddKForrelation.no ∧
      vqcClassify
        (vqcProb (posTrainingSample 3 3 le_rfl).unitary 1
          (vqcProjectorPlus (vqcZeroIndicator 3))) b = 1 ∧
      vqcClassify
        (vqcProb (negTrainingSample 3 3 le_rfl 0).unitary 1
          (vqcProjectorPlus (vqcZeroIndicator 3))) b = -1 := by
  have hpos : posTrainingSample 3 3 le_rfl ∈ explicitOddKForrelation.yes :=
    posTrainingSample_mem_yes le_rfl (by decide) le_rfl
  have hneg : negTrainingSample 3 3 le_rfl 0 ∈ explicitOddKForrelation.no :=
    negTrainingSample_mem_no le_rfl (by decide) le_rfl 0
  have hv := vqc_solves_explicitOddKForrelation (b := (1 : ℝ) / 2) (by norm_num) (by norm_num)
  exact ⟨1 / 2, by norm_num, by norm_num, hpos, hneg, hv.2.1 _ hpos, hv.2.2 _ hneg⟩

/-! ### Quantum Kernel Support Vector Machine (QSVM) (`main.tex:384-446, 510-524`) -/

/-- Quantum fidelity kernel `k(x, y) = |⟨Φ(x) | Φ(y)⟩|²` (`main.tex:389, 522`). -/
noncomputable def quantumKernel {n : ℕ} (U V : unitaryGroup (Fin n → Bool) ℂ) : ℝ :=
  ‖inner ℂ (unitaryEquiv U (ket (zeroBits n))) (unitaryEquiv V (ket (zeroBits n)))‖ ^ 2

theorem quantumKernel_eq_measureProb {n : ℕ} (U V : unitaryGroup (Fin n → Bool) ℂ) :
    quantumKernel U V =
      measureProb (unitaryEquiv (star U * V) (ket (zeroBits n))) {zeroBits n} := by
  unfold quantumKernel measureProb
  rw [Finset.sum_singleton]
  have hinner :
      inner ℂ (unitaryEquiv U (ket (zeroBits n))) (unitaryEquiv V (ket (zeroBits n))) =
        (unitaryEquiv (star U * V) (ket (zeroBits n))).ofLp (zeroBits n) := by
    have hU : U * star U = 1 := Subtype.ext (Unitary.mul_star_self_of_mem U.2)
    have hmul : U * (star U * V) = V := by rw [← mul_assoc, hU, one_mul]
    calc
      inner ℂ (unitaryEquiv U (ket (zeroBits n))) (unitaryEquiv V (ket (zeroBits n)))
          = inner ℂ (unitaryEquiv U (ket (zeroBits n)))
              (unitaryEquiv U (unitaryEquiv (star U * V) (ket (zeroBits n)))) := by
            rw [← unitaryEquiv_mul, hmul]
      _ = inner ℂ (ket (zeroBits n)) (unitaryEquiv (star U * V) (ket (zeroBits n))) :=
            (unitaryEquiv U).inner_map_map _ _
      _ = (unitaryEquiv (star U * V) (ket (zeroBits n))).ofLp (zeroBits n) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
              Finset.sum_eq_single (zeroBits n)]
            · simp [ket_apply]
            · intro z _ hz; simp [ket_apply, hz]
            · intro h; exact absurd (mem_univ _) h
  rw [hinner]

theorem quantumKernel_symm {n : ℕ} (U V : unitaryGroup (Fin n → Bool) ℂ) :
    quantumKernel U V = quantumKernel V U := by
  unfold quantumKernel
  rw [← inner_conj_symm, RCLike.norm_conj]

theorem quantumKernel_self {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) :
    quantumKernel U U = 1 := by
  have hU : star U * U = 1 := Subtype.ext (Unitary.star_mul_self_of_mem U.2)
  rw [quantumKernel_eq_measureProb, hU, unitaryEquiv_one]
  simp [measureProb, ket_apply]

theorem quantumKernel_nonneg {n : ℕ} (U V : unitaryGroup (Fin n → Bool) ℂ) :
    0 ≤ quantumKernel U V :=
  sq_nonneg _

theorem quantumKernel_le_one {n : ℕ} (U V : unitaryGroup (Fin n → Bool) ℂ) :
    quantumKernel U V ≤ 1 := by
  rw [quantumKernel_eq_measureProb]
  have hnorm : ‖unitaryEquiv (star U * V) (ket (zeroBits n))‖ = 1 := by
    rw [(unitaryEquiv (star U * V)).norm_map, norm_ket_eq_one]
  calc
    measureProb (unitaryEquiv (star U * V) (ket (zeroBits n))) {zeroBits n}
        ≤ ∑ z : Fin n → Bool, measureProb (unitaryEquiv (star U * V) (ket (zeroBits n))) {z} :=
      Finset.single_le_sum
        (f := fun z => measureProb (unitaryEquiv (star U * V) (ket (zeroBits n))) {z})
        (fun z _ => by unfold measureProb; rw [Finset.sum_singleton]; positivity)
        (mem_univ (zeroBits n))
    _ = 1 := sum_measureProb_singleton _ hnorm

/-- The quantum kernel Gram matrix `K_{ij} = k(U_i, U_j)` is symmetric positive semidefinite
(so the SVM dual quadratic program is concave, `main.tex:413, 477`). -/
theorem quantumKernel_posSemidef {n m : ℕ} (Us : Fin m → unitaryGroup (Fin n → Bool) ℂ) :
    Matrix.PosSemidef (Matrix.of fun i j => quantumKernel (Us i) (Us j)) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, quantumKernel_symm]
  · intro c
    have hre :
        (star c ⬝ᵥ (Matrix.of fun i j => quantumKernel (Us i) (Us j)).mulVec c) =
          ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
            ‖∑ i : Fin m,
              (c i : ℂ) * (starRingEnd ℂ ((unitaryEquiv (Us i) (ket (zeroBits n))).ofLp a)) *
                (unitaryEquiv (Us i) (ket (zeroBits n))).ofLp b‖ ^ 2 := by
      let ψ : Fin m → (Fin n → Bool) → ℂ :=
        fun i a => (unitaryEquiv (Us i) (ket (zeroBits n))).ofLp a
      have hterm : ∀ i j : Fin m,
          (quantumKernel (Us i) (Us j) : ℂ) =
            ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
              ψ i a * starRingEnd ℂ (ψ i b) * starRingEnd ℂ (ψ j a) * ψ j b := by
        intro i j
        have hK : (quantumKernel (Us i) (Us j) : ℂ) =
            inner ℂ (unitaryEquiv (Us i) (ket (zeroBits n)))
              (unitaryEquiv (Us j) (ket (zeroBits n))) *
            starRingEnd ℂ (inner ℂ (unitaryEquiv (Us i) (ket (zeroBits n)))
              (unitaryEquiv (Us j) (ket (zeroBits n)))) := by
          unfold quantumKernel
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hK, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, map_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun a _ => ?_
        refine sum_congr rfl fun b _ => ?_
        simp only [ψ, Pi.star_apply, Complex.star_def, map_mul, RingHomCompTriple.comp_apply,
          RingHom.id_apply]
        ring
      have hC :
          ((star c ⬝ᵥ (Matrix.of fun i j => quantumKernel (Us i) (Us j)).mulVec c : ℝ) : ℂ) =
            ((∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
              ‖∑ i : Fin m, (c i : ℂ) * starRingEnd ℂ (ψ i a) * ψ i b‖ ^ 2 : ℝ) : ℂ) := by
        have hlhs :
            ((star c ⬝ᵥ (Matrix.of fun i j => quantumKernel (Us i) (Us j)).mulVec c : ℝ) : ℂ) =
              ∑ i : Fin m, ∑ j : Fin m, ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
                (c i : ℂ) * (c j : ℂ) *
                  (ψ i a * starRingEnd ℂ (ψ i b) * starRingEnd ℂ (ψ j a) * ψ j b) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.of_apply,
            Complex.ofReal_sum, Complex.ofReal_mul, hterm]
          refine sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine sum_congr rfl fun j _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
        have hrhs :
            ((∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
                ‖∑ i : Fin m, (c i : ℂ) * starRingEnd ℂ (ψ i a) * ψ i b‖ ^ 2 : ℝ) : ℂ) =
              ∑ a : Fin n → Bool, ∑ b : Fin n → Bool, ∑ i : Fin m, ∑ j : Fin m,
                (c i : ℂ) * (c j : ℂ) *
                  (ψ i a * starRingEnd ℂ (ψ i b) * starRingEnd ℂ (ψ j a) * ψ j b) := by
          simp only [Complex.ofReal_sum, Complex.ofReal_pow]
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          set S : ℂ := ∑ i : Fin m, (c i : ℂ) * starRingEnd ℂ (ψ i a) * ψ i b
          have hsq : ((‖S‖ : ℝ) : ℂ) ^ 2 = starRingEnd ℂ S * S := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          rw [hsq]
          simp only [S, map_sum, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
            RingHom.id_apply]
          rw [Finset.sum_mul]
          refine sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine sum_congr rfl fun j _ => by ring
        rw [hlhs, hrhs]
        calc
          ∑ i : Fin m, ∑ j : Fin m, ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
              (c i : ℂ) * (c j : ℂ) *
                (ψ i a * starRingEnd ℂ (ψ i b) * starRingEnd ℂ (ψ j a) * ψ j b)
              = ∑ i : Fin m, ∑ a : Fin n → Bool, ∑ j : Fin m, ∑ b : Fin n → Bool,
                  (c i : ℂ) * (c j : ℂ) *
                    (ψ i a * starRingEnd ℂ (ψ i b) * starRingEnd ℂ (ψ j a) * ψ j b) :=
                sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ a : Fin n → Bool, ∑ i : Fin m, ∑ j : Fin m, ∑ b : Fin n → Bool,
                (c i : ℂ) * (c j : ℂ) *
                  (ψ i a * starRingEnd ℂ (ψ i b) * starRingEnd ℂ (ψ j a) * ψ j b) :=
              Finset.sum_comm
          _ = ∑ a : Fin n → Bool, ∑ i : Fin m, ∑ b : Fin n → Bool, ∑ j : Fin m,
                (c i : ℂ) * (c j : ℂ) *
                  (ψ i a * starRingEnd ℂ (ψ i b) * starRingEnd ℂ (ψ j a) * ψ j b) :=
              sum_congr rfl fun a _ => sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ a : Fin n → Bool, ∑ b : Fin n → Bool, ∑ i : Fin m, ∑ j : Fin m,
                (c i : ℂ) * (c j : ℂ) *
                  (ψ i a * starRingEnd ℂ (ψ i b) * starRingEnd ℂ (ψ j a) * ψ j b) :=
              sum_congr rfl fun a _ => Finset.sum_comm
      exact Complex.ofReal_injective hC
    rw [hre]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Kernel value against `|x⟩` (`U |0^n⟩ = |x⟩`) equals the computational-basis probability
`|⟨x | V | 0^n⟩|²` (`main.tex:422`). -/
theorem quantumKernel_of_eval_ket {n : ℕ} {U V : unitaryGroup (Fin n → Bool) ℂ}
    {z : Fin n → Bool} (hU : unitaryEquiv U (ket (zeroBits n)) = ket z) :
    quantumKernel U V = measureProb (unitaryEquiv V (ket (zeroBits n))) {z} := by
  unfold quantumKernel measureProb
  rw [Finset.sum_singleton, hU, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Finset.sum_eq_single z]
  · simp [ket_apply]
  · intro w _ hw; simp [ket_apply, hw]
  · intro h; exact absurd (mem_univ _) h

/-- Convenience specialization of `quantumKernel_of_eval_ket` for a `MultiHotInstance`. -/
theorem quantumKernel_of_featureState {inst : MultiHotInstance}
    {V : unitaryGroup (Fin inst.n → Bool) ℂ} {z : Fin inst.n → Bool}
    (h : inst.featureState = ket z) :
    quantumKernel inst.unitary V = measureProb (unitaryEquiv V (ket (zeroBits inst.n))) {z} := by
  rw [MultiHotInstance.featureState_eq] at h
  exact quantumKernel_of_eval_ket h

/-- SVM dual objective `∑_i α_i - (1 / 2) ∑_{i,j} α_i α_j y_i y_j K_{ij}` (`main.tex:393, 512`). -/
noncomputable def svmDualObjective {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (y α : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, α i) - (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, α i * α j * y i * y j * K i j

/-- SVM dual feasibility constraints `0 ≤ α_i ≤ C` and `∑_i α_i y_i = 0` (`main.tex:394, 513`). -/
def IsSvmDualFeasible {m : ℕ} (C : ℝ) (y α : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, 0 ≤ α i ∧ α i ≤ C) ∧ ∑ i : Fin m, α i * y i = 0

/-- Optimality of `α` for the SVM dual program with box bound `C` and kernel matrix `K`
(`main.tex:393-394`). -/
def IsSvmDualOptimal {m : ℕ} (C : ℝ) (K : Matrix (Fin m) (Fin m) ℝ) (y α : Fin m → ℝ) : Prop :=
  IsSvmDualFeasible C y α ∧
    ∀ β : Fin m → ℝ, IsSvmDualFeasible C y β → svmDualObjective K y β ≤ svmDualObjective K y α

/-- QSVM decision margin `∑_i α_i y_i k(x_i, s) + b` (`main.tex:399, 518`). -/
noncomputable def qsvmMargin {n m : ℕ} (Us : Fin m → unitaryGroup (Fin n → Bool) ℂ)
    (y α : Fin m → ℝ) (b : ℝ) (U : unitaryGroup (Fin n → Bool) ℂ) : ℝ :=
  (∑ i : Fin m, α i * y i * quantumKernel (Us i) U) + b

/-- Real sign function `{-1, 0, +1}` used in the QSVM prediction rule `m(s)` (`main.tex:399`). -/
noncomputable def realSign (r : ℝ) : ℤ :=
  if 0 < r then 1 else if r < 0 then -1 else 0

theorem realSign_of_pos {r : ℝ} (hr : 0 < r) : realSign r = 1 := by
  unfold realSign; rw [ite_eq_left hr]

theorem realSign_of_neg {r : ℝ} (hr : r < 0) : realSign r = -1 := by
  unfold realSign
  rw [ite_eq_right (not_lt.mpr hr.le), ite_eq_left hr]

/-- QSVM classification rule `m(s) = sign(∑_i α_i y_i k(x_i, s) + b)` (`main.tex:399, 518`). -/
noncomputable def qsvmPredict {n m : ℕ} (Us : Fin m → unitaryGroup (Fin n → Bool) ℂ)
    (y α : Fin m → ℝ) (b : ℝ) (U : unitaryGroup (Fin n → Bool) ℂ) : ℤ :=
  realSign (qsvmMargin Us y α b U)

/-! ### Paper's `m = 2` SVM dual and Discrepancy 1 counterexamples (`main.tex:407-446`) -/

/-- The `2 × 2` kernel matrix of `(x⁺, x⁻_j)` is the identity matrix `I₂` (`main.tex:417`). -/
theorem qsvm_two_sample_kernel_matrix {n k : ℕ} (hn : 3 ≤ n) (hk : Odd k) (hk3 : 3 ≤ k)
    (j : Fin n) :
    let Us : Fin 2 → unitaryGroup (Fin n → Bool) ℂ :=
      ![(posTrainingSample n k hn).unitary, (negTrainingSample n k hn j).unitary]
    Matrix.of (fun a b => quantumKernel (Us a) (Us b)) = 1 := by
  intro Us
  have h01 : quantumKernel (posTrainingSample n k hn).unitary
      (negTrainingSample n k hn j).unitary = 0 := by
    rw [quantumKernel_of_featureState (posTrainingSample_featureState hn hk hk3),
      ← MultiHotInstance.featureState_eq, negTrainingSample_featureState hn hk hk3 j]
    simp [measureProb, ket_apply, (basisBit_ne_zeroBits j).symm]
  have h10 : quantumKernel (negTrainingSample n k hn j).unitary
      (posTrainingSample n k hn).unitary = 0 := by
    rw [quantumKernel_symm, h01]
  ext a b
  fin_cases a <;> fin_cases b
  · simp [Us, quantumKernel_self]
  · simp [Us, h01]
  · simp [Us, h10]
  · simp [Us, quantumKernel_self]

/-- **Unique optimal solution of the `m = 2` SVM dual (`main.tex:407-415`)**: for `K = I₂`,
`y = (+1, -1)`, and `C > 0`, the unique optimal dual vector is `α* = (min 1 C, min 1 C)`. -/
theorem qsvm_two_sample_dual_unique_opt {C : ℝ} (hC : 0 < C) :
    let αStar : Fin 2 → ℝ := ![min 1 C, min 1 C]
    IsSvmDualOptimal C 1 ![1, -1] αStar ∧
      ∀ β : Fin 2 → ℝ, IsSvmDualOptimal C 1 ![1, -1] β → β = αStar := by
  intro αStar
  have hobj : ∀ β : Fin 2 → ℝ, β 0 = β 1 →
      svmDualObjective (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, -1] β =
        2 * β 0 - (β 0) ^ 2 := by
    intro β heq
    unfold svmDualObjective
    simp [Fin.sum_univ_two, heq]
    ring
  have hfeas_star : IsSvmDualFeasible C ![1, -1] αStar := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [αStar, hC.le]
    · simp [αStar, Fin.sum_univ_two]
  have hopt_star : IsSvmDualOptimal C 1 ![1, -1] αStar := by
    refine ⟨hfeas_star, fun β hβ => ?_⟩
    have hsum : β 0 - β 1 = 0 := by
      have h := hβ.2; simp [Fin.sum_univ_two] at h; linarith
    have heq : β 0 = β 1 := by linarith
    rw [hobj β heq, hobj αStar rfl]
    have h0 : 0 ≤ β 0 ∧ β 0 ≤ C := hβ.1 0
    change 2 * β 0 - (β 0) ^ 2 ≤ 2 * min 1 C - (min 1 C) ^ 2
    by_cases hC1 : 1 ≤ C
    · rw [min_eq_left hC1]; nlinarith [sq_nonneg (β 0 - 1)]
    · push Not at hC1
      rw [min_eq_right hC1.le]
      nlinarith [h0.2, hC1]
  refine ⟨hopt_star, fun β hβ => ?_⟩
  have hsum : β 0 - β 1 = 0 := by
    have h := hβ.1.2; simp [Fin.sum_univ_two] at h; linarith
  have heq : β 0 = β 1 := by linarith
  have hle₁ := hopt_star.2 β hβ.1
  have hle₂ := hβ.2 αStar hfeas_star
  have heqObj : 2 * β 0 - (β 0) ^ 2 = 2 * min 1 C - (min 1 C) ^ 2 := by
    have h := le_antisymm hle₁ hle₂
    rw [hobj β heq, hobj αStar rfl] at h
    exact h
  have h0 : 0 ≤ β 0 ∧ β 0 ≤ C := hβ.1.1 0
  have hb0 : β 0 = min 1 C := by
    by_cases hC1 : 1 ≤ C
    · rw [min_eq_left hC1] at heqObj ⊢
      nlinarith [sq_nonneg (β 0 - 1)]
    · push Not at hC1
      rw [min_eq_right hC1.le] at heqObj ⊢
      have hdiff : (C - β 0) * (2 - (C + β 0)) = 0 := by nlinarith [heqObj]
      rcases mul_eq_zero.mp hdiff with h | h
      · linarith
      · linarith [h0.2, hC1]
  ext i
  fin_cases i
  · exact hb0
  · exact heq.symm.trans hb0

/-- **Discrepancy 1a (`main.tex:437, 444`)**: for every `n ≥ 3`, odd `k ≥ 3`, and distinct qubit
indices `j₀ ≠ j₁`, the negative test sample `s⁻ = x⁻_{j₁} ∈ explicitOddKForrelation.no` satisfies
`k(x⁺, s⁻) = 0` and `k(x⁻_{j₀}, s⁻) = 0` (refuting `main.tex:437`'s claim
`|⟨z | U_{F(s)} | 0^n⟩|² ≥ 9999/10000`), and for every `α > 0` and every bias
`b ∈ (7α / 25, 4999α / 5000)` (`main.tex:444`), the `m = 2` QSVM misclassifies `s⁻` as `+1`. -/
theorem qsvm_two_sample_line437_counterexample {n k : ℕ} (hn : 3 ≤ n) (hk : Odd k) (hk3 : 3 ≤ k)
    {j₀ j₁ : Fin n} (hne : j₀ ≠ j₁) :
    let Us : Fin 2 → unitaryGroup (Fin n → Bool) ℂ :=
      ![(posTrainingSample n k hn).unitary, (negTrainingSample n k hn j₀).unitary]
    let sNeg := negTrainingSample n k hn j₁
    sNeg ∈ explicitOddKForrelation.no ∧
      quantumKernel (posTrainingSample n k hn).unitary sNeg.unitary = 0 ∧
      quantumKernel (negTrainingSample n k hn j₀).unitary sNeg.unitary = 0 ∧
      ∀ {α b : ℝ}, 0 < α → (7 : ℝ) / 25 * α < b → b < (4999 : ℝ) / 5000 * α →
        qsvmMargin Us ![1, -1] ![α, α] b sNeg.unitary = b ∧
        qsvmPredict Us ![1, -1] ![α, α] b sNeg.unitary = 1 := by
  intro Us sNeg
  have hkpos : quantumKernel (posTrainingSample n k hn).unitary sNeg.unitary = 0 := by
    rw [quantumKernel_of_featureState (posTrainingSample_featureState hn hk hk3),
      ← MultiHotInstance.featureState_eq, negTrainingSample_featureState hn hk hk3 j₁]
    simp [measureProb, ket_apply, (basisBit_ne_zeroBits j₁).symm]
  have hkneg : quantumKernel (negTrainingSample n k hn j₀).unitary sNeg.unitary = 0 := by
    unfold quantumKernel
    rw [← MultiHotInstance.featureState_eq, ← MultiHotInstance.featureState_eq,
      negTrainingSample_inner_eq_zero hn hk hk3 hne]
    simp
  refine ⟨negTrainingSample_mem_no hn hk hk3 j₁, hkpos, hkneg, ?_⟩
  intro α b hα hb₁ _
  have hm : qsvmMargin Us ![1, -1] ![α, α] b sNeg.unitary = b := by
    unfold qsvmMargin
    simp [Us, Fin.sum_univ_two, hkpos, hkneg]
  refine ⟨hm, ?_⟩
  unfold qsvmPredict
  rw [hm, realSign_of_pos (by linarith)]

/-! #### Discrepancy 1b: Exact `n = 3, k = 7` `m = 2` QSVM impossibility for ALL `(α, b) ∈ ℝ²` -/

/-- Exact integer vector embedded into `Qubits 3`. -/
private noncomputable def intState3 (v : (Fin 3 → Bool) → ℤ) : Qubits 3 :=
  WithLp.toLp 2 (fun x => ((v x : ℝ) : ℂ))

/-- Self-contained computable `bitDot` on `Fin 3 → Bool` for kernel `decide`. -/
private def bitDot3 (x y : Fin 3 → Bool) : ℕ :=
  (if x 0 && y 0 then 1 else 0) + (if x 1 && y 1 then 1 else 0) + (if x 2 && y 2 then 1 else 0)

private theorem bitDot_eq_bitDot3 (x y : Fin 3 → Bool) : bitDot x y = bitDot3 x y := by
  rw [bitDot_eq_sum, Fin.sum_univ_three]
  rfl

/-- Exact unnormalized 3-qubit Walsh–Hadamard transform on `ℤ`. -/
private def walshStep3 (v : (Fin 3 → Bool) → ℤ) (y : Fin 3 → Bool) : ℤ :=
  ∑ x : Fin 3 → Bool, (-1 : ℤ) ^ bitDot3 y x * v x

/-- Exact integer sign for a 3-qubit monomial row `r : Fin 3 → Bool`. -/
private def monomialSignInt3 (r : Fin 3 → Bool) (x : Fin 3 → Bool) : ℤ :=
  if (r 0 || r 1 || r 2) &&
      ((!r 0 || x 0) && (!r 1 || x 1) && (!r 2 || x 2)) then -1 else 1

private theorem monomialBoolFun_eq_int3 (r x : Fin 3 → Bool) :
    monomialBoolFun r x = (monomialSignInt3 r x : ℝ) := by
  have hex : (monomialSupport r).Nonempty ↔ (r 0 || r 1 || r 2) = true := by
    rw [Finset.Nonempty]
    constructor
    · rintro ⟨j, hj⟩
      rw [mem_monomialSupport_iff] at hj
      fin_cases j
      · simp [show r 0 = true from hj]
      · simp [show r 1 = true from hj]
      · simp [show r 2 = true from hj]
    · intro h
      cases h0 : r 0 <;> cases h1 : r 1 <;> cases h2 : r 2 <;> simp [h0, h1, h2] at h
      · exact ⟨2, mem_monomialSupport_iff.mpr h2⟩
      · exact ⟨1, mem_monomialSupport_iff.mpr h1⟩
      · exact ⟨1, mem_monomialSupport_iff.mpr h1⟩
      · exact ⟨0, mem_monomialSupport_iff.mpr h0⟩
      · exact ⟨0, mem_monomialSupport_iff.mpr h0⟩
      · exact ⟨0, mem_monomialSupport_iff.mpr h0⟩
      · exact ⟨0, mem_monomialSupport_iff.mpr h0⟩
  have hall :
      (∀ j ∈ monomialSupport r, x j = true) ↔
        ((!r 0 || x 0) && (!r 1 || x 1) && (!r 2 || x 2)) = true := by
    constructor
    · intro h
      have h0 : (!r 0 || x 0) = true := by
        cases hr : r 0
        · rfl
        · simpa using h 0 (mem_monomialSupport_iff.mpr hr)
      have h1 : (!r 1 || x 1) = true := by
        cases hr : r 1
        · rfl
        · simpa using h 1 (mem_monomialSupport_iff.mpr hr)
      have h2 : (!r 2 || x 2) = true := by
        cases hr : r 2
        · rfl
        · simpa using h 2 (mem_monomialSupport_iff.mpr hr)
      simp [h0, h1, h2]
    · intro h j hj
      rw [mem_monomialSupport_iff] at hj
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      fin_cases j
      · rcases h.1.1 with hr | hx
        · exact absurd (hr.symm.trans hj) Bool.noConfusion
        · exact hx
      · rcases h.1.2 with hr | hx
        · exact absurd (hr.symm.trans hj) Bool.noConfusion
        · exact hx
      · rcases h.2 with hr | hx
        · exact absurd (hr.symm.trans hj) Bool.noConfusion
        · exact hx
  unfold monomialSignInt3
  by_cases hne : (monomialSupport r).Nonempty
  · rw [monomialBoolFun_of_nonempty hne, hex.mp hne, Bool.true_and]
    by_cases ha : ∀ j ∈ monomialSupport r, x j = true
    · rw [ite_eq_left ha, hall.mp ha]; norm_num
    · have hf : ((!r 0 || x 0) && (!r 1 || x 1) && (!r 2 || x 2)) = false :=
        Bool.eq_false_iff.mpr (mt hall.mpr ha)
      rw [ite_eq_right ha, hf]; norm_num
  · have hf : (r 0 || r 1 || r 2) = false := Bool.eq_false_iff.mpr (mt hex.mpr hne)
    rw [monomialBoolFun_of_empty (Finset.not_nonempty_iff_eq_empty.mp hne), hf, Bool.false_and]
    norm_num

private theorem hadamardLayer_intState3 (v : (Fin 3 → Bool) → ℤ) :
    unitaryEquiv (hadamardLayer 3) (intState3 v) =
      ((((Real.sqrt 2)⁻¹) ^ 3 : ℝ) : ℂ) • intState3 (walshStep3 v) := by
  ext y
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, intState3, coe_hadamardLayer,
    hadamardMatrixN_apply, PiLp.smul_apply, smul_eq_mul, walshStep3, bitDot_eq_bitDot3]
  push_cast
  rw [Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  ring

private theorem diagPhaseUnitary_intState3 (r : Fin 3 → Bool) (v : (Fin 3 → Bool) → ℤ) :
    unitaryEquiv (diagPhaseUnitary (monomialBoolFun r) (monomialBoolFun_isSignValued r))
      (intState3 v) = intState3 (fun x => monomialSignInt3 r x * v x) := by
  ext y
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, intState3, diagPhaseUnitary_apply]
  rw [Finset.sum_eq_single y]
  · simp [monomialBoolFun_eq_int3]
  · intro z _ hzy
    rw [ite_eq_right (Ne.symm hzy), zero_mul]
  · intro hy; exact absurd (mem_univ y) hy

private def zeroBits3 : Fin 3 → Bool := Function.const (Fin 3) false

private def basisBit3 (j : Fin 3) : Fin 3 → Bool := fun r => decide (r = j)

private theorem basisBit3_eq (j : Fin 3) : basisBit3 j = basisBit 3 j := by
  funext r
  rw [basisBit3, basisBit_apply]
  by_cases h : r = j <;> simp [h]

private def ketZeroInt3 : (Fin 3 → Bool) → ℤ :=
  fun x => if !x 0 && !x 1 && !x 2 then 1 else 0

private theorem ket_zeroBits3_eq_intState3 : ket (zeroBits 3) = intState3 ketZeroInt3 := by
  ext x
  simp only [ket_apply, intState3, ketZeroInt3]
  have heq : (x = zeroBits 3) ↔ ((!x 0 && !x 1 && !x 2) = true) := by
    constructor
    · intro h; subst h; simp [zeroBits_apply]
    · intro h
      funext r
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      rw [zeroBits_apply]
      fin_cases r
      · exact h.1.1
      · exact h.1.2
      · exact h.2
  by_cases h : x = zeroBits 3
  · rw [ite_eq_left h, heq.mp h]; simp
  · have hf : (!x 0 && !x 1 && !x 2) = false := Bool.eq_false_iff.mpr (mt heq.mpr h)
    rw [ite_eq_right h, hf]; simp

/-- Helper building a computable `Fin 3 → Bool` row from three explicit Booleans. -/
private def row3 (b0 b1 b2 : Bool) : Fin 3 → Bool :=
  fun r => match r.1 with | 0 => b0 | 1 => b1 | _ => b2

/-- Bit table of the `n = 3, k = 7` positive instance `[{0,1}, {0}, {0,1,2}, {1}, {2}, {0,1,2},
{0,1,2}]` (`Φ = 5/8 ≥ 3/5`, amplitude `-5/8` on `|e_0⟩`), permuted to place the equal-magnitude
amplitude on wire `j : Fin 3`. -/
def qsvmTwoSamplePosCounterexampleBits (j : Fin 3) : Fin 7 → Fin 3 → Bool :=
  match j.1 with
  | 0 =>
    ![row3 true true false, row3 true false false, row3 true true true, row3 false true false,
      row3 false false true, row3 true true true, row3 true true true]
  | 1 =>
    ![row3 true true false, row3 false true false, row3 true true true, row3 true false false,
      row3 false false true, row3 true true true, row3 true true true]
  | _ =>
    ![row3 false true true, row3 false false true, row3 true true true, row3 false true false,
      row3 true false false, row3 true true true, row3 true true true]

/-- Explicit `n = 3, k = 7` valid restricted odd-`7`-Forrelation yes-instance satisfying
`Φ = 5 / 8 ≥ 3 / 5` and `|⟨e_j | U | 0³⟩|² = 25 / 64 = |⟨0³ | U | 0³⟩|²`. -/
abbrev qsvmTwoSamplePosCounterexample (j : Fin 3) : MultiHotInstance :=
  ⟨3, 7, qsvmTwoSamplePosCounterexampleBits j⟩

private def evalSevenStepsInt3 (rs : Fin 7 → Fin 3 → Bool) : (Fin 3 → Bool) → ℤ :=
  let v0 := walshStep3 ketZeroInt3
  let v1 := walshStep3 (fun x => monomialSignInt3 (rs 0) x * v0 x)
  let v2 := walshStep3 (fun x => monomialSignInt3 (rs 1) x * v1 x)
  let v3 := walshStep3 (fun x => monomialSignInt3 (rs 2) x * v2 x)
  let v4 := walshStep3 (fun x => monomialSignInt3 (rs 3) x * v3 x)
  let v5 := walshStep3 (fun x => monomialSignInt3 (rs 4) x * v4 x)
  let v6 := walshStep3 (fun x => monomialSignInt3 (rs 5) x * v5 x)
  walshStep3 (fun x => monomialSignInt3 (rs 6) x * v6 x)

private theorem featureState_seven_eq_intState3 (rs : Fin 7 → Fin 3 → Bool) :
    (⟨3, 7, rs⟩ : MultiHotInstance).featureState =
      ((4096 : ℂ)⁻¹) • intState3 (evalSevenStepsInt3 rs) := by
  rw [MultiHotInstance.featureState_eq, MultiHotInstance.unitary_eq,
    forrelationUnitary_succ, forrelationUnitary_succ, forrelationUnitary_succ,
    forrelationUnitary_succ, forrelationUnitary_succ, forrelationUnitary_succ,
    forrelationUnitary_succ, forrelationUnitary_zero]
  simp only [unitaryEquiv_mul, ket_zeroBits3_eq_intState3, hadamardLayer_intState3,
    map_smul, MultiHotInstance.funcs_apply, diagPhaseUnitary_intState3]
  rw [smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  have hreal :
      ((((Real.sqrt 2)⁻¹) ^ 3 : ℝ) * (((Real.sqrt 2)⁻¹) ^ 3) * (((Real.sqrt 2)⁻¹) ^ 3) *
        (((Real.sqrt 2)⁻¹) ^ 3) * (((Real.sqrt 2)⁻¹) ^ 3) * (((Real.sqrt 2)⁻¹) ^ 3) *
        (((Real.sqrt 2)⁻¹) ^ 3) * (((Real.sqrt 2)⁻¹) ^ 3)) = (4096 : ℝ)⁻¹ := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpow : ((Real.sqrt 2)⁻¹) ^ 24 = (4096 : ℝ)⁻¹ := by
      have h24 : (24 : ℕ) = 2 * 12 := rfl
      rw [h24, pow_mul, inv_pow, hsq]
      norm_num
    linarith [show (((Real.sqrt 2)⁻¹) ^ 3 : ℝ) * (((Real.sqrt 2)⁻¹) ^ 3) *
        (((Real.sqrt 2)⁻¹) ^ 3) * (((Real.sqrt 2)⁻¹) ^ 3) * (((Real.sqrt 2)⁻¹) ^ 3) *
        (((Real.sqrt 2)⁻¹) ^ 3) * (((Real.sqrt 2)⁻¹) ^ 3) * (((Real.sqrt 2)⁻¹) ^ 3) =
        ((Real.sqrt 2)⁻¹) ^ 24 by ring]
  have hC := congrArg ((↑) : ℝ → ℂ) hreal
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
    Complex.ofReal_ofNat] using hC

private theorem evalSevenStepsInt3_counterexample_zero (j : Fin 3) :
    evalSevenStepsInt3 (qsvmTwoSamplePosCounterexampleBits j) zeroBits3 = 2560 := by
  fin_cases j <;> decide

private theorem evalSevenStepsInt3_counterexample_basis (j : Fin 3) :
    evalSevenStepsInt3 (qsvmTwoSamplePosCounterexampleBits j) (basisBit3 j) = -2560 := by
  fin_cases j <;> decide

/-- **Discrepancy 1b (`n = 3, k = 7`, ALL `(α, b) ∈ ℝ²`)**: for **every** choice of single negative
training sample `x⁻_j` (`j : Fin 3`), the `m = 2` QSVM with training set `{x⁺, x⁻_j}` cannot
separate `explicitOddKForrelation.yes` and `explicitOddKForrelation.no` for **any** choice of
`(α, b) ∈ ℝ²`: `s⁺ = qsvmTwoSamplePosCounterexample j ∈ Π_+` (`Φ = 5/8`) and `s⁻ = x⁻_{j'} ∈ Π_-`
(`j' ≠ j`) produce the **exact same** QSVM margin `b` for every `(α, b) ∈ ℝ²`. -/
theorem qsvm_two_sample_no_separator (j : Fin 3) :
    let Us : Fin 2 → unitaryGroup (Fin 3 → Bool) ℂ :=
      ![(posTrainingSample 3 7 le_rfl).unitary, (negTrainingSample 3 7 le_rfl j).unitary]
    let sPos := qsvmTwoSamplePosCounterexample j
    let j' : Fin 3 := if j = 0 then 1 else 0
    let sNeg := negTrainingSample 3 7 le_rfl j'
    sPos ∈ explicitOddKForrelation.yes ∧
      sNeg ∈ explicitOddKForrelation.no ∧
      sPos.phi = 5 / 8 ∧
      quantumKernel (posTrainingSample 3 7 le_rfl).unitary sPos.unitary = 25 / 64 ∧
      quantumKernel (negTrainingSample 3 7 le_rfl j).unitary sPos.unitary = 25 / 64 ∧
      ∀ (α b : ℝ),
        qsvmMargin Us ![1, -1] ![α, α] b sPos.unitary = b ∧
        qsvmMargin Us ![1, -1] ![α, α] b sNeg.unitary = b ∧
        qsvmPredict Us ![1, -1] ![α, α] b sPos.unitary =
          qsvmPredict Us ![1, -1] ![α, α] b sNeg.unitary := by
  intro Us sPos j' sNeg
  have hjne : j ≠ j' := by fin_cases j <;> decide
  have hvalid : sPos.IsValidRestricted := by
    rw [MultiHotInstance.isValidRestricted_iff]
    refine ⟨fun i => (Finset.card_le_univ _).trans (by simp [sPos]), ⟨2, ?_⟩⟩
    have hall : monomialSupport (sPos.bits 2) = Finset.univ := by
      ext r
      simp only [mem_monomialSupport_iff, mem_univ, iff_true]
      fin_cases j <;> fin_cases r <;> rfl
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have hstate : sPos.featureState =
      ((4096 : ℂ)⁻¹) • intState3 (evalSevenStepsInt3 (qsvmTwoSamplePosCounterexampleBits j)) :=
    featureState_seven_eq_intState3 (qsvmTwoSamplePosCounterexampleBits j)
  have hphi : sPos.phi = 5 / 8 := by
    have hz3 : zeroBits 3 = zeroBits3 := by
      funext r; rw [zeroBits_apply]; rfl
    have h0 := sPos.featureState_apply_zero
    rw [hstate] at h0
    change ((4096 : ℂ)⁻¹ •
      intState3 (evalSevenStepsInt3 (qsvmTwoSamplePosCounterexampleBits j))).ofLp (zeroBits 3) =
      (sPos.phi : ℂ) at h0
    rw [hz3] at h0
    change (((4096 : ℂ)⁻¹) *
      ((evalSevenStepsInt3 (qsvmTwoSamplePosCounterexampleBits j) zeroBits3 : ℝ) : ℂ)) =
      (sPos.phi : ℂ) at h0
    rw [evalSevenStepsInt3_counterexample_zero j] at h0
    have hreal : (4096 : ℝ)⁻¹ * (2560 : ℝ) = sPos.phi := by
      apply Complex.ofReal_injective
      simpa using h0
    linarith
  have hodd7 : Odd (7 : ℕ) := by decide
  have hle37 : (3 : ℕ) ≤ 7 := by omega
  have hyes : sPos ∈ explicitOddKForrelation.yes :=
    mem_explicitOddKForrelation_yes.mpr ⟨hvalid, hodd7, hle37, by rw [hphi]; norm_num⟩
  have hno : sNeg ∈ explicitOddKForrelation.no :=
    negTrainingSample_mem_no le_rfl hodd7 hle37 j'
  have hk_pos_sPos :
      quantumKernel (posTrainingSample 3 7 le_rfl).unitary sPos.unitary = 25 / 64 := by
    rw [quantumKernel_of_featureState (posTrainingSample_featureState le_rfl hodd7 hle37),
      MultiHotInstance.unitary_eq]
    have hm : measureProb
        (unitaryEquiv (forrelationUnitary sPos.funcs sPos.funcs_isSignValued) (ket (zeroBits 3)))
        {zeroBits 3} = sPos.phi ^ 2 := by
      rw [MultiHotInstance.phi_eq, ← forrelation_sq_eq_measureProb]
    rw [hm, hphi]
    norm_num
  have hk_neg_sPos :
      quantumKernel (negTrainingSample 3 7 le_rfl j).unitary sPos.unitary = 25 / 64 := by
    rw [quantumKernel_of_featureState (negTrainingSample_featureState le_rfl hodd7 hle37 j),
      ← MultiHotInstance.featureState_eq, hstate, ← basisBit3_eq j]
    simp only [measureProb, Finset.sum_singleton, PiLp.smul_apply, smul_eq_mul, intState3,
      evalSevenStepsInt3_counterexample_basis j, norm_mul, norm_inv, Complex.norm_ofNat,
      Complex.norm_real]
    norm_num
  have ⟨_, hce_pos, hce_neg, _⟩ :=
    qsvm_two_sample_line437_counterexample (n := 3) (k := 7) le_rfl hodd7 hle37 hjne
  refine ⟨hyes, hno, hphi, hk_pos_sPos, hk_neg_sPos, fun α b => ?_⟩
  have hm_pos : qsvmMargin Us ![1, -1] ![α, α] b sPos.unitary = b := by
    unfold qsvmMargin
    simp [Us, Fin.sum_univ_two, hk_pos_sPos, hk_neg_sPos]
  have hm_neg : qsvmMargin Us ![1, -1] ![α, α] b sNeg.unitary = b := by
    unfold qsvmMargin
    dsimp only [sNeg]
    simp [Us, Fin.sum_univ_two, hce_pos, hce_neg]
  refine ⟨hm_pos, hm_neg, ?_⟩
  unfold qsvmPredict
  rw [hm_pos, hm_neg]

/-! ### Sharp `m = 3` QSVM Universality Repair (`x⁺`, `x⁻_0`, `x⁻_1`) -/

/-- The `3`-sample QSVM training family `(x⁺, x⁻_0, x⁻_1)` for `n ≥ 3`, odd `k ≥ 3`. -/
noncomputable def qsvmThreeSampleUnitaries (n k : ℕ) (hn : 3 ≤ n) :
    Fin 3 → unitaryGroup (Fin n → Bool) ℂ :=
  ![(posTrainingSample n k hn).unitary,
    (negTrainingSample n k hn ⟨0, by omega⟩).unitary,
    (negTrainingSample n k hn ⟨1, by omega⟩).unitary]

/-- Labels `y = (+1, -1, -1)` for the `3`-sample QSVM training set. -/
def qsvmThreeSampleLabels : Fin 3 → ℝ := ![1, -1, -1]

/-- The `3 × 3` kernel matrix of `(x⁺, x⁻_0, x⁻_1)` is the identity matrix `I₃`. -/
theorem qsvm_three_sample_kernel_matrix {n k : ℕ} (hn : 3 ≤ n) (hk : Odd k) (hk3 : 3 ≤ k) :
    Matrix.of (fun a b =>
      quantumKernel (qsvmThreeSampleUnitaries n k hn a) (qsvmThreeSampleUnitaries n k hn b)) =
      1 := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hk_p_0 : quantumKernel (posTrainingSample n k hn).unitary
      (negTrainingSample n k hn ⟨0, by omega⟩).unitary = 0 := by
    rw [quantumKernel_of_featureState (posTrainingSample_featureState hn hk hk3),
      ← MultiHotInstance.featureState_eq, negTrainingSample_featureState hn hk hk3 ⟨0, by omega⟩]
    simp [measureProb, ket_apply, (basisBit_ne_zeroBits _).symm]
  have hk_p_1 : quantumKernel (posTrainingSample n k hn).unitary
      (negTrainingSample n k hn ⟨1, by omega⟩).unitary = 0 := by
    rw [quantumKernel_of_featureState (posTrainingSample_featureState hn hk hk3),
      ← MultiHotInstance.featureState_eq, negTrainingSample_featureState hn hk hk3 ⟨1, by omega⟩]
    simp [measureProb, ket_apply, (basisBit_ne_zeroBits _).symm]
  have hk_0_1 : quantumKernel (negTrainingSample n k hn ⟨0, by omega⟩).unitary
      (negTrainingSample n k hn ⟨1, by omega⟩).unitary = 0 := by
    unfold quantumKernel
    rw [← MultiHotInstance.featureState_eq, ← MultiHotInstance.featureState_eq,
      negTrainingSample_inner_eq_zero hn hk hk3 h01]
    simp
  have hk_0_p : quantumKernel (negTrainingSample n k hn ⟨0, by omega⟩).unitary
      (posTrainingSample n k hn).unitary = 0 := by rw [quantumKernel_symm, hk_p_0]
  have hk_1_p : quantumKernel (negTrainingSample n k hn ⟨1, by omega⟩).unitary
      (posTrainingSample n k hn).unitary = 0 := by rw [quantumKernel_symm, hk_p_1]
  have hk_1_0 : quantumKernel (negTrainingSample n k hn ⟨1, by omega⟩).unitary
      (negTrainingSample n k hn ⟨0, by omega⟩).unitary = 0 := by rw [quantumKernel_symm, hk_0_1]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [qsvmThreeSampleUnitaries, quantumKernel_self, hk_p_0, hk_p_1, hk_0_1, hk_0_p, hk_1_p,
      hk_1_0]

/-- **Unique optimal solution of the `m = 3` SVM dual**: for `K = I₃`, `y = (+1, -1, -1)`, and
`C > 0`, the unique optimal dual vector is `α* = (s*, s*/2, s*/2)` with `s* = min (4 / 3) C > 0`. -/
theorem qsvm_three_sample_dual_unique_opt {C : ℝ} (hC : 0 < C) :
    let sStar : ℝ := min ((4 : ℝ) / 3) C
    let αStar : Fin 3 → ℝ := ![sStar, sStar / 2, sStar / 2]
    0 < sStar ∧ sStar ≤ (4 : ℝ) / 3 ∧
      IsSvmDualOptimal C 1 qsvmThreeSampleLabels αStar ∧
      ∀ β : Fin 3 → ℝ, IsSvmDualOptimal C 1 qsvmThreeSampleLabels β → β = αStar := by
  intro sStar αStar
  have hs_pos : 0 < sStar := lt_min (by norm_num) hC
  have hs_le43 : sStar ≤ (4 : ℝ) / 3 := min_le_left _ _
  have hs_leC : sStar ≤ C := min_le_right _ _
  have hobj : ∀ β : Fin 3 → ℝ, β 0 = β 1 + β 2 →
      svmDualObjective (1 : Matrix (Fin 3) (Fin 3) ℝ) qsvmThreeSampleLabels β =
        2 * β 0 - (3 / 4 : ℝ) * (β 0) ^ 2 - (1 / 4 : ℝ) * (β 1 - β 2) ^ 2 := by
    intro β hsum
    have hlin :
        svmDualObjective (1 : Matrix (Fin 3) (Fin 3) ℝ) qsvmThreeSampleLabels β =
          (β 0 + β 1 + β 2) - (1 / 2 : ℝ) * (β 0 * β 0 + β 1 * β 1 + β 2 * β 2) := by
      unfold svmDualObjective qsvmThreeSampleLabels
      simp [Fin.sum_univ_three]
    rw [hlin, hsum]
    ring
  have hfeas_star : IsSvmDualFeasible C qsvmThreeSampleLabels αStar := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact ⟨hs_pos.le, hs_leC⟩
      · change 0 ≤ sStar / 2 ∧ sStar / 2 ≤ C
        exact ⟨by linarith, by linarith⟩
      · change 0 ≤ sStar / 2 ∧ sStar / 2 ≤ C
        exact ⟨by linarith, by linarith⟩
    · simp [qsvmThreeSampleLabels, αStar, Fin.sum_univ_three]
      ring
  have hobj_star :
      svmDualObjective (1 : Matrix (Fin 3) (Fin 3) ℝ) qsvmThreeSampleLabels αStar =
        2 * sStar - (3 / 4 : ℝ) * sStar ^ 2 := by
    rw [hobj αStar (by simp [αStar])]
    simp only [αStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    ring
  have hopt_star : IsSvmDualOptimal C 1 qsvmThreeSampleLabels αStar := by
    refine ⟨hfeas_star, fun β hβ => ?_⟩
    have hsum : β 0 = β 1 + β 2 := by
      have h := hβ.2
      simp [qsvmThreeSampleLabels, Fin.sum_univ_three] at h
      linarith
    rw [hobj β hsum, hobj_star]
    have h0 : 0 ≤ β 0 ∧ β 0 ≤ C := hβ.1 0
    by_cases hC43 : (4 : ℝ) / 3 ≤ C
    · have hs : sStar = (4 : ℝ) / 3 := min_eq_left hC43
      rw [hs]
      nlinarith [sq_nonneg (β 0 - 4 / 3), sq_nonneg (β 1 - β 2)]
    · push Not at hC43
      have hs : sStar = C := min_eq_right hC43.le
      rw [hs]
      have hpos_factor : 0 < 2 - (3 / 4 : ℝ) * (C + β 0) := by linarith [h0.2, hC43]
      have hnonneg : 0 ≤ (C - β 0) * (2 - (3 / 4 : ℝ) * (C + β 0)) :=
        mul_nonneg (by linarith [h0.2]) hpos_factor.le
      nlinarith [hnonneg, sq_nonneg (β 1 - β 2)]
  refine ⟨hs_pos, hs_le43, hopt_star, fun β hβ => ?_⟩
  have hsum : β 0 = β 1 + β 2 := by
    have h := hβ.1.2
    simp [qsvmThreeSampleLabels, Fin.sum_univ_three] at h
    linarith
  have hle₁ := hopt_star.2 β hβ.1
  have hle₂ := hβ.2 αStar hfeas_star
  have heqObj := le_antisymm hle₁ hle₂
  rw [hobj β hsum, hobj_star] at heqObj
  have h0 : 0 ≤ β 0 ∧ β 0 ≤ C := hβ.1.1 0
  have hb0_and_d : β 0 = sStar ∧ β 1 = β 2 := by
    by_cases hC43 : (4 : ℝ) / 3 ≤ C
    · have hs : sStar = (4 : ℝ) / 3 := min_eq_left hC43
      rw [hs] at heqObj ⊢
      have h1 : (β 0 - 4 / 3) ^ 2 = 0 := by
        nlinarith [sq_nonneg (β 0 - 4 / 3), sq_nonneg (β 1 - β 2)]
      have h2 : (β 1 - β 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (β 0 - 4 / 3), sq_nonneg (β 1 - β 2)]
      exact ⟨by nlinarith [sq_eq_zero_iff.mp h1], by nlinarith [sq_eq_zero_iff.mp h2]⟩
    · push Not at hC43
      have hs : sStar = C := min_eq_right hC43.le
      rw [hs] at heqObj ⊢
      have hpos_factor : 0 < 2 - (3 / 4 : ℝ) * (C + β 0) := by linarith [h0.2, hC43]
      have hterm1 : 0 ≤ (C - β 0) * (2 - (3 / 4 : ℝ) * (C + β 0)) :=
        mul_nonneg (by linarith [h0.2]) hpos_factor.le
      have ht1 : (C - β 0) * (2 - (3 / 4 : ℝ) * (C + β 0)) = 0 := by
        nlinarith [hterm1, sq_nonneg (β 1 - β 2)]
      have ht2 : (β 1 - β 2) ^ 2 = 0 := by
        nlinarith [hterm1, sq_nonneg (β 1 - β 2)]
      rcases mul_eq_zero.mp ht1 with hc | hc
      · exact ⟨by linarith, by nlinarith [sq_eq_zero_iff.mp ht2]⟩
      · linarith
  ext i
  fin_cases i
  · exact hb0_and_d.1
  · change β 1 = sStar / 2; linarith [hb0_and_d.1, hb0_and_d.2, hsum]
  · change β 2 = sStar / 2; linarith [hb0_and_d.1, hb0_and_d.2, hsum]

/-- **Universal expressiveness of QSVM (Sharp `m = 3` Repair)**: for every `n ≥ 3`, odd
`k ≥ 3`, regularization constant `C > 0`, and bias `b ∈ (-α₀*/25, -α₀*/10000)` where
`α₀* = min (4 / 3) C` is the unique SVM dual optimum on `{(x⁺, +1), (x⁻_0, -1), (x⁻_1, -1)}`:
- the bias interval is nonempty and contained in `[-1, 1]`;
- the trained `m = 3` QSVM predicts `+1` on every yes-instance `s ∈ explicitKForrelation.yes` with
  `s.n = n`, and `-1` on every no-instance `s ∈ explicitKForrelation.no` with `s.n = n` (hence in
  particular solves `explicitOddKForrelation` for all instances of qubit count `n`). -/
theorem qsvm_three_sample_solves_explicitKForrelation {n k : ℕ} (hn : 3 ≤ n) (hk : Odd k)
    (hk3 : 3 ≤ k) {C b : ℝ} (hC : 0 < C)
    (hb₁ : -(min ((4 : ℝ) / 3) C) / 25 < b) (hb₂ : b < -(min ((4 : ℝ) / 3) C) / 10000) :
    let sStar : ℝ := min ((4 : ℝ) / 3) C
    let αStar : Fin 3 → ℝ := ![sStar, sStar / 2, sStar / 2]
    b ∈ Set.Icc (-1 : ℝ) 1 ∧
      IsSvmDualOptimal C
        (Matrix.of fun a b =>
          quantumKernel (qsvmThreeSampleUnitaries n k hn a) (qsvmThreeSampleUnitaries n k hn b))
        qsvmThreeSampleLabels αStar ∧
      (∀ (s : MultiHotInstance) (hsn : s.n = n),
        s ∈ explicitKForrelation.yes →
          qsvmPredict (qsvmThreeSampleUnitaries n k hn) qsvmThreeSampleLabels αStar b
            (forrelationUnitary (fun i x => s.funcs i (fun r => x (Fin.cast hsn r)))
              (fun i => (s.funcs_isSignValued i).comp _)) = 1) ∧
      (∀ (s : MultiHotInstance) (hsn : s.n = n),
        s ∈ explicitKForrelation.no →
          qsvmPredict (qsvmThreeSampleUnitaries n k hn) qsvmThreeSampleLabels αStar b
            (forrelationUnitary (fun i x => s.funcs i (fun r => x (Fin.cast hsn r)))
              (fun i => (s.funcs_isSignValued i).comp _)) = -1) := by
  intro sStar αStar
  have hopt := qsvm_three_sample_dual_unique_opt hC
  have hs_pos : 0 < sStar := hopt.1
  have hs_le43 : sStar ≤ (4 : ℝ) / 3 := hopt.2.1
  have hK := qsvm_three_sample_kernel_matrix hn hk hk3
  have hb_mem : b ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hmargin : ∀ U : unitaryGroup (Fin n → Bool) ℂ,
      let ψ := unitaryEquiv U (ket (zeroBits n))
      qsvmMargin (qsvmThreeSampleUnitaries n k hn) qsvmThreeSampleLabels αStar b U =
        sStar * (measureProb ψ {zeroBits n} -
          (measureProb ψ {basisBit n ⟨0, by omega⟩} +
            measureProb ψ {basisBit n ⟨1, by omega⟩}) / 2) + b := by
    intro U ψ
    unfold qsvmMargin qsvmThreeSampleLabels qsvmThreeSampleUnitaries
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, αStar]
    rw [quantumKernel_of_featureState (posTrainingSample_featureState hn hk hk3),
      quantumKernel_of_featureState (negTrainingSample_featureState hn hk hk3 ⟨0, by omega⟩),
      quantumKernel_of_featureState (negTrainingSample_featureState hn hk hk3 ⟨1, by omega⟩)]
    ring
  have hprob_sum_le : ∀ ψ : Qubits n, ‖ψ‖ = 1 →
      measureProb ψ {zeroBits n} + measureProb ψ {basisBit n ⟨0, by omega⟩} +
        measureProb ψ {basisBit n ⟨1, by omega⟩} ≤ 1 := by
    intro ψ hψ
    have htot := sum_measureProb_singleton ψ hψ
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    let S : Finset (Fin n → Bool) :=
      {zeroBits n, basisBit n ⟨0, by omega⟩, basisBit n ⟨1, by omega⟩}
    have hS :
        ∑ z ∈ S, measureProb ψ {z} =
          measureProb ψ {zeroBits n} + measureProb ψ {basisBit n ⟨0, by omega⟩} +
            measureProb ψ {basisBit n ⟨1, by omega⟩} := by
      dsimp only [S]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · ring
      · simp only [mem_singleton]
        exact fun h => h01 (basisBit_injective n h)
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨(basisBit_ne_zeroBits _).symm, (basisBit_ne_zeroBits _).symm⟩
    calc
      measureProb ψ {zeroBits n} + measureProb ψ {basisBit n ⟨0, by omega⟩} +
          measureProb ψ {basisBit n ⟨1, by omega⟩}
          = ∑ z ∈ S, measureProb ψ {z} := hS.symm
      _ ≤ ∑ z : Fin n → Bool, measureProb ψ {z} :=
          Finset.sum_le_univ_sum_of_nonneg fun z => by
            simp only [measureProb, Finset.sum_singleton]; positivity
      _ = 1 := htot
  have hphi_cast : ∀ (s : MultiHotInstance) (hsn : s.n = n),
      forrelation (fun i x => s.funcs i (fun r => x (Fin.cast hsn r))) = s.phi := by
    intro s hsn
    rcases s with ⟨sn, sk, sbits⟩
    dsimp only at hsn
    subst hsn
    rw [MultiHotInstance.phi_eq]
    rfl
  refine ⟨hb_mem, by rw [hK]; exact hopt.2.2.1, ?_, ?_⟩
  · intro s hsn hyes
    rw [mem_explicitKForrelation_yes] at hyes
    set U := forrelationUnitary (fun i x => s.funcs i (fun r => x (Fin.cast hsn r)))
      (fun i => (s.funcs_isSignValued i).comp _)
    set ψ := unitaryEquiv U (ket (zeroBits n))
    have hnorm : ‖ψ‖ = 1 := by
      rw [show ‖ψ‖ = ‖ket (zeroBits n)‖ from (unitaryEquiv U).norm_map _, norm_ket_eq_one]
    have hp0 : measureProb ψ {zeroBits n} = s.phi ^ 2 := by
      dsimp only [ψ, U]
      rw [← hphi_cast s hsn, forrelation_sq_eq_measureProb]
    have hp0_ge : (9 : ℝ) / 25 ≤ measureProb ψ {zeroBits n} := by
      rw [hp0]; nlinarith [hyes.2]
    have hsum_le := hprob_sum_le ψ hnorm
    have hpos_m :
        0 < qsvmMargin (qsvmThreeSampleUnitaries n k hn) qsvmThreeSampleLabels αStar b U := by
      rw [hmargin U]
      have hgap : (1 : ℝ) / 25 ≤ measureProb ψ {zeroBits n} -
          (measureProb ψ {basisBit n ⟨0, by omega⟩} +
            measureProb ψ {basisBit n ⟨1, by omega⟩}) / 2 := by linarith
      nlinarith [hs_pos, hgap, hb₁]
    unfold qsvmPredict
    exact realSign_of_pos hpos_m
  · intro s hsn hno
    rw [mem_explicitKForrelation_no] at hno
    set U := forrelationUnitary (fun i x => s.funcs i (fun r => x (Fin.cast hsn r)))
      (fun i => (s.funcs_isSignValued i).comp _)
    set ψ := unitaryEquiv U (ket (zeroBits n))
    have hp0 : measureProb ψ {zeroBits n} = s.phi ^ 2 := by
      dsimp only [ψ, U]
      rw [← hphi_cast s hsn, forrelation_sq_eq_measureProb]
    have hp0_le : measureProb ψ {zeroBits n} ≤ (1 : ℝ) / 10000 := by
      rw [hp0]
      have habs := abs_le.mp hno.2
      nlinarith [habs.1, habs.2]
    have hp1_nn : 0 ≤ measureProb ψ {basisBit n ⟨0, by omega⟩} := by
      simp only [measureProb, Finset.sum_singleton]; positivity
    have hp2_nn : 0 ≤ measureProb ψ {basisBit n ⟨1, by omega⟩} := by
      simp only [measureProb, Finset.sum_singleton]; positivity
    have hneg_m :
        qsvmMargin (qsvmThreeSampleUnitaries n k hn) qsvmThreeSampleLabels αStar b U < 0 := by
      rw [hmargin U]
      have hgap : measureProb ψ {zeroBits n} -
          (measureProb ψ {basisBit n ⟨0, by omega⟩} +
            measureProb ψ {basisBit n ⟨1, by omega⟩}) / 2 ≤ (1 : ℝ) / 10000 := by linarith
      nlinarith [hs_pos, hgap, hb₂]
    unfold qsvmPredict
    exact realSign_of_neg hneg_m

/-- Direct specialization of `qsvm_three_sample_solves_explicitKForrelation` to
`explicitOddKForrelation`. -/
theorem qsvm_three_sample_solves_explicitOddKForrelation {n k : ℕ} (hn : 3 ≤ n) (hk : Odd k)
    (hk3 : 3 ≤ k) {C b : ℝ} (hC : 0 < C)
    (hb₁ : -(min ((4 : ℝ) / 3) C) / 25 < b) (hb₂ : b < -(min ((4 : ℝ) / 3) C) / 10000) :
    let sStar : ℝ := min ((4 : ℝ) / 3) C
    let αStar : Fin 3 → ℝ := ![sStar, sStar / 2, sStar / 2]
    b ∈ Set.Icc (-1 : ℝ) 1 ∧
      (∀ (s : MultiHotInstance) (hsn : s.n = n),
        s ∈ explicitOddKForrelation.yes →
          qsvmPredict (qsvmThreeSampleUnitaries n k hn) qsvmThreeSampleLabels αStar b
            (forrelationUnitary (fun i x => s.funcs i (fun r => x (Fin.cast hsn r)))
              (fun i => (s.funcs_isSignValued i).comp _)) = 1) ∧
      (∀ (s : MultiHotInstance) (hsn : s.n = n),
        s ∈ explicitOddKForrelation.no →
          qsvmPredict (qsvmThreeSampleUnitaries n k hn) qsvmThreeSampleLabels αStar b
            (forrelationUnitary (fun i x => s.funcs i (fun r => x (Fin.cast hsn r)))
              (fun i => (s.funcs_isSignValued i).comp _)) = -1) := by
  have h := qsvm_three_sample_solves_explicitKForrelation hn hk hk3 hC hb₁ hb₂
  exact ⟨h.1, fun s hsn hs => h.2.2.1 s hsn (explicitOddKForrelation_yes_subset hs),
    fun s hsn hs => h.2.2.2 s hsn (explicitOddKForrelation_no_subset hs)⟩

/-- Unconditional non-degenerate witness for the repaired `m = 3` QSVM (`n = 3, k = 7, C = 2`,
`b = -1 / 50`), separating the exact `sPos` and `sNeg` that defeated `m = 2`. -/
theorem qsvm_three_sample_witness :
    ∃ (C b : ℝ), 0 < C ∧ -(min ((4 : ℝ) / 3) C) / 25 < b ∧ b < -(min ((4 : ℝ) / 3) C) / 10000 ∧
      qsvmTwoSamplePosCounterexample 0 ∈ explicitOddKForrelation.yes ∧
      negTrainingSample 3 7 le_rfl 1 ∈ explicitOddKForrelation.no ∧
      qsvmPredict (qsvmThreeSampleUnitaries 3 7 le_rfl) qsvmThreeSampleLabels
        ![min (4 / 3) C, min (4 / 3) C / 2, min (4 / 3) C / 2] b
        (qsvmTwoSamplePosCounterexample 0).unitary = 1 ∧
      qsvmPredict (qsvmThreeSampleUnitaries 3 7 le_rfl) qsvmThreeSampleLabels
        ![min (4 / 3) C, min (4 / 3) C / 2, min (4 / 3) C / 2] b
        (negTrainingSample 3 7 le_rfl 1).unitary = -1 := by
  have hC : (0 : ℝ) < 2 := by norm_num
  have hmin : min ((4 : ℝ) / 3) 2 = 4 / 3 := by norm_num
  have hb₁ : -(min ((4 : ℝ) / 3) 2) / 25 < -(1 : ℝ) / 50 := by rw [hmin]; norm_num
  have hb₂ : -(1 : ℝ) / 50 < -(min ((4 : ℝ) / 3) 2) / 10000 := by rw [hmin]; norm_num
  have hce := qsvm_two_sample_no_separator 0
  have hsol := qsvm_three_sample_solves_explicitOddKForrelation (n := 3) (k := 7) le_rfl
    (by decide) (by omega) hC hb₁ hb₂
  refine ⟨2, -1 / 50, hC, hb₁, hb₂, hce.1, ?_, ?_, ?_⟩
  · simpa using hce.2.1
  · simpa [MultiHotInstance.unitary_eq] using hsol.2.1 (qsvmTwoSamplePosCounterexample 0) rfl hce.1
  · simpa [MultiHotInstance.unitary_eq] using
      hsol.2.2 (negTrainingSample 3 7 le_rfl 1) rfl (by simpa using hce.2.1)

end Papers.arxiv_2207_05865
