module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Pérez-Salinas, Radoica Draškić,
   Jordi Tura, Vedran Dunjko, "Reduce&chop: Shallow circuits for deeper problems",
   arXiv:2212.11862, https://arxiv.org/abs/2212.11862, DOI:
   https://doi.org/10.1103/PhysRevA.108.062423. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11862.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Feynman Sum-Over-Paths Circuit Chopping (`arXiv:2212.11862`)

This module formalizes the single-chop and multi-chop Feynman sum-over-paths identities, with
and without unitary reducers, together with the quantitative truncation error bound for
restricting the intermediate sum to a computational-basis subset `S`.

## Source correspondence (`arXiv:2212.11862`)

* Section 2, Eq. (1) (`eq:feynman`, `main.tex:107-109`): single-chop decomposition `U = U₂ U₁`.
* Section 2, Eq. (3)–(4) (`eq:feynman_reduce`, `eq:feynman_reduce2`, `main.tex:138-142`):
  single chop with unitary reducer `R` and truncation to a subset `S`.
* Appendix A (`app:feynman`, `eq:prob_def`, `main.tex:624-640`): multi-chop decomposition
  `U = U_{m+1} U_m ⋯ U_1` with and without intermediate reducers `R_1, …, R_m`.

## Main results

* `Papers.arxiv_2212_11862.feynman_single_chop_prob`
* `Papers.arxiv_2212_11862.feynman_single_chop_reducer_prob`
* `Papers.arxiv_2212_11862.feynman_circuit_chop_prob`
* `Papers.arxiv_2212_11862.feynman_truncated_prob_error`
* `Papers.arxiv_2212_11862.feynman_multi_chop_prob`
* `Papers.arxiv_2212_11862.feynman_multi_chop_reducer_prob`
-/

public section

namespace Papers.arxiv_2212_11862

open Cslib.Quantum Finset Matrix
open scoped ComplexInnerProductSpace

section SingleChop

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Resolution of the identity in the computational basis for a product of two unitaries
(`eq:feynman`, `main.tex:107-109`, amplitude form). -/
theorem feynman_single_chop_amp (U₁ U₂ : unitaryGroup ι ℂ) (x z : ι) :
    inner ℂ (ket x) (unitaryEquiv (U₂ * U₁) (ket z)) =
      ∑ b : ι, inner ℂ (ket x) (unitaryEquiv U₂ (ket b)) *
        inner ℂ (ket b) (unitaryEquiv U₁ (ket z)) := by
  have hspan : unitaryEquiv U₁ (ket z) = ∑ b : ι, (unitaryEquiv U₁ (ket z)).ofLp b • ket b :=
    (sum_smul_ket _).symm
  conv_lhs => rw [unitaryEquiv_mul, hspan]
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, inner_smul_right, mul_comm]
  congr 1
  simp only [ket, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Single-chop Feynman sum-over-paths formula for measurement probabilities
(`eq:feynman`, `main.tex:107-109`):
`P(x) = |⟨x| U₂ U₁ |z⟩|² = |∑_b ⟨x| U₂ |b⟩ ⟨b| U₁ |z⟩|²`. -/
theorem feynman_single_chop_prob (U₁ U₂ : unitaryGroup ι ℂ) (x z : ι) :
    fidelity (ket x) (unitaryEquiv (U₂ * U₁) (ket z)) =
      ‖∑ b : ι, inner ℂ (ket x) (unitaryEquiv U₂ (ket b)) *
        inner ℂ (ket b) (unitaryEquiv U₁ (ket z))‖ ^ 2 := by
  rw [fidelity_eq_norm_inner_sq, feynman_single_chop_amp]

/-- Circuit-level specialization of the single-chop Feynman formula (`eq:feynman`,
`main.tex:107-109`) on `n`-qubit quantum circuits `C₁ ++ C₂`. -/
theorem feynman_circuit_chop_prob {n : ℕ} (C₁ C₂ : Circuit n) (x : Fin n → Bool) :
    fidelity (ket x) ((C₁ ++ C₂).eval (zeroKet n)) =
      ‖∑ b : Fin n → Bool,
        inner ℂ (ket x) (C₂.eval (ket b)) * inner ℂ (ket b) (C₁.eval (zeroKet n))‖ ^ 2 := by
  simpa only [Circuit.eval, Circuit.matrix_append, zeroKet_eq] using
    feynman_single_chop_prob C₁.matrix C₂.matrix x (fun _ ↦ false)

/-- Single-chop Feynman amplitude identity with a unitary reducer `R`
(`eq:feynman_reduce`, `main.tex:138-139`). -/
theorem feynman_single_chop_reducer_amp (U₁ U₂ R : unitaryGroup ι ℂ) (x z : ι) :
    inner ℂ (ket x) (unitaryEquiv (U₂ * U₁) (ket z)) =
      ∑ b : ι, inner ℂ (ket x) (unitaryEquiv (U₂ * star R) (ket b)) *
        inner ℂ (ket b) (unitaryEquiv (R * U₁) (ket z)) := by
  have hmul : (U₂ * star R) * (R * U₁) = U₂ * U₁ := by
    calc (U₂ * star R) * (R * U₁)
        = U₂ * (star R * R) * U₁ := by simp only [mul_assoc]
      _ = U₂ * 1 * U₁ := by rw [(Subtype.ext (Unitary.coe_star_mul_self R) : star R * R = 1)]
      _ = U₂ * U₁ := by rw [mul_one]
  rw [← hmul, feynman_single_chop_amp]

/-- Single-chop Feynman probability identity with a unitary reducer `R`
(`eq:feynman_reduce`, `main.tex:138-139`):
`P(x) = |∑_b ⟨x| U₂ R† |b⟩ ⟨b| R U₁ |z⟩|²`. -/
theorem feynman_single_chop_reducer_prob (U₁ U₂ R : unitaryGroup ι ℂ) (x z : ι) :
    fidelity (ket x) (unitaryEquiv (U₂ * U₁) (ket z)) =
      ‖∑ b : ι, inner ℂ (ket x) (unitaryEquiv (U₂ * star R) (ket b)) *
        inner ℂ (ket b) (unitaryEquiv (R * U₁) (ket z))‖ ^ 2 := by
  rw [fidelity_eq_norm_inner_sq, feynman_single_chop_reducer_amp]

/-- Amplitude error when truncating the reduced Feynman sum (`eq:feynman_reduce2`,
`main.tex:140`) to a computational-basis subset `S`: bounded by `√(measureProb (R U₁ |z⟩) Sᶜ)`. -/
theorem feynman_truncated_amp_error (U₁ U₂ R : unitaryGroup ι ℂ) (x z : ι) (S : Finset ι) :
    ‖inner ℂ (ket x) (unitaryEquiv (U₂ * U₁) (ket z)) -
      ∑ b ∈ S, inner ℂ (ket x) (unitaryEquiv (U₂ * star R) (ket b)) *
        inner ℂ (ket b) (unitaryEquiv (R * U₁) (ket z))‖ ≤
      Real.sqrt (measureProb (unitaryEquiv (R * U₁) (ket z)) Sᶜ) := by
  set ψ₁ : EuclideanSpace ℂ ι := unitaryEquiv (R * U₁) (ket z)
  have hdiff : inner ℂ (ket x) (unitaryEquiv (U₂ * U₁) (ket z)) -
      ∑ b ∈ S, inner ℂ (ket x) (unitaryEquiv (U₂ * star R) (ket b)) *
        inner ℂ (ket b) ψ₁ =
      inner ℂ (ket x) (unitaryEquiv (U₂ * star R) (truncateState Sᶜ ψ₁)) := by
    rw [feynman_single_chop_reducer_amp U₁ U₂ R x z, ← Finset.sum_add_sum_compl S,
      add_sub_cancel_left]
    have htrunc : truncateState Sᶜ ψ₁ = ∑ b ∈ Sᶜ, ψ₁.ofLp b • ket b := by
      ext y
      rw [truncateState_apply, WithLp.ofLp_sum, Finset.sum_apply]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_compl]
    rw [htrunc, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, inner_smul_right, mul_comm]
    congr 1
    exact show inner ℂ (ket b) ψ₁ = ψ₁.ofLp b by
      simp only [ket, EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [hdiff]
  calc ‖inner ℂ (ket x) (unitaryEquiv (U₂ * star R) (truncateState Sᶜ ψ₁))‖
      ≤ ‖ket x‖ * ‖unitaryEquiv (U₂ * star R) (truncateState Sᶜ ψ₁)‖ := norm_inner_le_norm _ _
    _ = 1 * ‖truncateState Sᶜ ψ₁‖ := by rw [norm_ket, LinearIsometryEquiv.norm_map]
    _ = Real.sqrt (measureProb ψ₁ Sᶜ) := by rw [one_mul, norm_truncateState]

/-- Probability error when truncating the reduced Feynman sum (`eq:feynman_reduce2`,
`main.tex:140`) to a computational-basis subset `S`: bounded by
`2 √(measureProb (R U₁ |z⟩) Sᶜ)`. -/
theorem feynman_truncated_prob_error (U₁ U₂ R : unitaryGroup ι ℂ) (x z : ι) (S : Finset ι) :
    |fidelity (ket x) (unitaryEquiv (U₂ * U₁) (ket z)) -
      ‖∑ b ∈ S, inner ℂ (ket x) (unitaryEquiv (U₂ * star R) (ket b)) *
        inner ℂ (ket b) (unitaryEquiv (R * U₁) (ket z))‖ ^ 2| ≤
      2 * Real.sqrt (measureProb (unitaryEquiv (R * U₁) (ket z)) Sᶜ) := by
  set ψ₁ : EuclideanSpace ℂ ι := unitaryEquiv (R * U₁) (ket z)
  set a : ℂ := inner ℂ (ket x) (unitaryEquiv (U₂ * U₁) (ket z))
  set bsum : ℂ := ∑ b ∈ S, inner ℂ (ket x) (unitaryEquiv (U₂ * star R) (ket b)) *
    inner ℂ (ket b) ψ₁
  have ha1 : ‖a‖ ≤ 1 := by
    calc ‖a‖ ≤ ‖ket x‖ * ‖unitaryEquiv (U₂ * U₁) (ket z)‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [norm_ket, LinearIsometryEquiv.norm_map, norm_ket, mul_one]
  have hb1 : ‖bsum‖ ≤ 1 := by
    have hbeq : bsum = inner ℂ (ket x) (unitaryEquiv (U₂ * star R) (truncateState S ψ₁)) := by
      have htrunc : truncateState S ψ₁ = ∑ b ∈ S, ψ₁.ofLp b • ket b := by
        ext y
        rw [truncateState_apply, WithLp.ofLp_sum, Finset.sum_apply]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq]
      rw [htrunc, map_sum, inner_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, inner_smul_right, mul_comm]
      congr 1
      exact show inner ℂ (ket b) ψ₁ = ψ₁.ofLp b by
        simp only [ket, EuclideanSpace.inner_single_left, map_one, one_mul]
    rw [hbeq]
    calc ‖inner ℂ (ket x) (unitaryEquiv (U₂ * star R) (truncateState S ψ₁))‖
        ≤ ‖ket x‖ * ‖unitaryEquiv (U₂ * star R) (truncateState S ψ₁)‖ := norm_inner_le_norm _ _
      _ = Real.sqrt (measureProb ψ₁ S) := by
          rw [norm_ket, one_mul, LinearIsometryEquiv.norm_map, norm_truncateState]
      _ ≤ Real.sqrt 1 := by
          apply Real.sqrt_le_sqrt
          have hle := measureProb_le_measureProb_univ ψ₁ S
          rw [measureProb_univ, LinearIsometryEquiv.norm_map, norm_ket, one_pow] at hle
          exact hle
      _ = 1 := Real.sqrt_one
  have herr : ‖a - bsum‖ ≤ Real.sqrt (measureProb ψ₁ Sᶜ) :=
    feynman_truncated_amp_error U₁ U₂ R x z S
  have hsq : |‖a‖ ^ 2 - ‖bsum‖ ^ 2| = |‖a‖ - ‖bsum‖| * (‖a‖ + ‖bsum‖) := by
    have hfac : ‖a‖ ^ 2 - ‖bsum‖ ^ 2 = (‖a‖ - ‖bsum‖) * (‖a‖ + ‖bsum‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg bsum))]
  rw [fidelity_eq_norm_inner_sq]
  change |‖a‖ ^ 2 - ‖bsum‖ ^ 2| ≤ 2 * Real.sqrt (measureProb ψ₁ Sᶜ)
  rw [hsq]
  have htri : |‖a‖ - ‖bsum‖| ≤ ‖a - bsum‖ := abs_norm_sub_norm_le a bsum
  calc |‖a‖ - ‖bsum‖| * (‖a‖ + ‖bsum‖)
      ≤ ‖a - bsum‖ * 2 := by nlinarith [norm_nonneg a, norm_nonneg bsum, abs_nonneg (‖a‖ - ‖bsum‖)]
    _ ≤ Real.sqrt (measureProb ψ₁ Sᶜ) * 2 := by linarith
    _ = 2 * Real.sqrt (measureProb ψ₁ Sᶜ) := mul_comm _ _

end SingleChop

section MultiChop

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ordered composition `U_m ⋯ U_1 U_0` of `m + 1` subcircuit unitaries (`app:feynman`,
`main.tex:627`), where `U 0` acts first and `U (Fin.last m)` acts last. -/
def chopProduct : {m : ℕ} → (Fin (m + 1) → unitaryGroup ι ℂ) → unitaryGroup ι ℂ
  | 0, U => U 0
  | _ + 1, U => U (Fin.last _) * chopProduct (fun i ↦ U i.castSucc)

/-- Base case of `chopProduct`. -/
@[simp] theorem chopProduct_zero (U : Fin 1 → unitaryGroup ι ℂ) :
    chopProduct U = U 0 := by
  rfl

/-- Step equation for `chopProduct`. -/
theorem chopProduct_succ {m : ℕ} (U : Fin (m + 2) → unitaryGroup ι ℂ) :
    chopProduct U = U (Fin.last (m + 1)) * chopProduct (fun i : Fin (m + 1) ↦ U i.castSucc) := by
  rfl

/-- Feynman amplitude along an intermediate basis path `b : Fin m → ι` from `|z⟩` to `⟨x|`
for `m + 1` subcircuits `U_0, …, U_m` (`eq:prob_def`, `main.tex:631`):
`⟨x| U_m |b_{m-1}⟩ ⋯ ⟨b_1| U_1 |b_0⟩ ⟨b_0| U_0 |z⟩`. -/
noncomputable def feynmanPathAmp :
    {m : ℕ} → (Fin (m + 1) → unitaryGroup ι ℂ) → ι → ι → (Fin m → ι) → ℂ
  | 0, U, x, z, _ => inner ℂ (ket x) (unitaryEquiv (U 0) (ket z))
  | _ + 1, U, x, z, b =>
      inner ℂ (ket x) (unitaryEquiv (U (Fin.last _)) (ket (b (Fin.last _)))) *
        feynmanPathAmp (fun i ↦ U i.castSucc) (b (Fin.last _)) z (fun j ↦ b j.castSucc)

/-- Multi-chop Feynman sum-over-paths amplitude identity (`eq:prob_def`, `main.tex:631`):
`⟨x| U_m ⋯ U_0 |z⟩ = ∑_{b : Fin m → ι} feynmanPathAmp U x z b`. -/
theorem feynman_multi_chop_amp :
    ∀ {m : ℕ} (U : Fin (m + 1) → unitaryGroup ι ℂ) (x z : ι),
      inner ℂ (ket x) (unitaryEquiv (chopProduct U) (ket z)) =
        ∑ b : Fin m → ι, feynmanPathAmp U x z b
  | 0, U, x, z => by
      simp [chopProduct, feynmanPathAmp]
  | m + 1, U, x, z => by
      rw [chopProduct_succ, feynman_single_chop_amp]
      have ih : ∀ y : ι,
          inner ℂ (ket y) (unitaryEquiv (chopProduct (fun i : Fin (m + 1) ↦ U i.castSucc))
            (ket z)) =
            ∑ b' : Fin m → ι, feynmanPathAmp (fun i : Fin (m + 1) ↦ U i.castSucc) y z b' :=
        fun y ↦ feynman_multi_chop_amp (fun i ↦ U i.castSucc) y z
      simp_rw [ih, Finset.mul_sum]
      let e : (Fin (m + 1) → ι) ≃ ι × (Fin m → ι) :=
        { toFun := fun b ↦ (b (Fin.last m), fun j ↦ b j.castSucc)
          invFun := fun p ↦ Fin.snoc p.2 p.1
          left_inv := fun b ↦ by
            ext i
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp [Fin.snoc]
            · simp [Fin.snoc]
          right_inv := fun p ↦ by
            ext
            · simp [Fin.snoc]
            · simp [Fin.snoc] }
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv e _ _ fun b ↦ ?_).symm
      rfl

/-- Multi-chop Feynman sum-over-paths probability identity (`eq:prob_def`, `main.tex:630-632`):
`P(x) = |⟨x| U_m ⋯ U_0 |z⟩|² = |∑_{b : Fin m → ι} feynmanPathAmp U x z b|²`. -/
theorem feynman_multi_chop_prob {m : ℕ} (U : Fin (m + 1) → unitaryGroup ι ℂ) (x z : ι) :
    fidelity (ket x) (unitaryEquiv (chopProduct U) (ket z)) =
      ‖∑ b : Fin m → ι, feynmanPathAmp U x z b‖ ^ 2 := by
  rw [fidelity_eq_norm_inner_sq, feynman_multi_chop_amp]

/-- Subcircuit `i` conjugated by the adjacent reducers `R_0, …, R_{m-1}` (`main.tex:637-639`):
`R_0 U_0` for `i = 0`, `R_i U_i R_{i-1}†` for `0 < i < m`, and `U_m R_{m-1}†` for `i = m`
(leaving `U_0` unchanged when `m = 0`). -/
def reducedSubcircuit {m : ℕ} (U : Fin (m + 1) → unitaryGroup ι ℂ)
    (R : Fin m → unitaryGroup ι ℂ) (i : Fin (m + 1)) : unitaryGroup ι ℂ :=
  let leftR : unitaryGroup ι ℂ :=
    if h : i.val < m then R ⟨i.val, h⟩ else 1
  let rightR : unitaryGroup ι ℂ :=
    if h : 0 < i.val then star (R ⟨i.val - 1, by omega⟩) else 1
  leftR * U i * rightR

private theorem chopProduct_reducedSubcircuit_prefix {m : ℕ}
    (U : Fin (m + 1) → unitaryGroup ι ℂ) (R : Fin m → unitaryGroup ι ℂ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      chopProduct (fun i : Fin (k + 1) ↦ reducedSubcircuit U R ⟨i.val, by omega⟩) =
        (if h : k < m then R ⟨k, h⟩ else 1) *
          chopProduct (fun i : Fin (k + 1) ↦ U ⟨i.val, by omega⟩)
  | 0, hk => by
      simp [chopProduct, reducedSubcircuit]
  | k + 1, hk => by
      have hklt : k < m := by omega
      have ih := chopProduct_reducedSubcircuit_prefix U R k (by omega)
      rw [chopProduct_succ, chopProduct_succ]
      change reducedSubcircuit U R ⟨k + 1, by omega⟩ *
        chopProduct (fun i : Fin (k + 1) ↦ reducedSubcircuit U R ⟨i.val, by omega⟩) =
        (if h : k + 1 < m then R ⟨k + 1, h⟩ else 1) *
          (U ⟨k + 1, by omega⟩ * chopProduct (fun i : Fin (k + 1) ↦ U ⟨i.val, by omega⟩))
      rw [ih]
      simp only [reducedSubcircuit, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel, hklt]
      calc ((if h : k + 1 < m then R ⟨k + 1, h⟩ else 1) * U ⟨k + 1, by omega⟩ *
              star (R ⟨k, hklt⟩)) *
            (R ⟨k, hklt⟩ * chopProduct (fun i : Fin (k + 1) ↦ U ⟨i.val, by omega⟩))
          = (if h : k + 1 < m then R ⟨k + 1, h⟩ else 1) * U ⟨k + 1, by omega⟩ *
              (star (R ⟨k, hklt⟩) * R ⟨k, hklt⟩) *
              chopProduct (fun i : Fin (k + 1) ↦ U ⟨i.val, by omega⟩) := by
            simp only [mul_assoc]
        _ = (if h : k + 1 < m then R ⟨k + 1, h⟩ else 1) *
              (U ⟨k + 1, by omega⟩ * chopProduct (fun i : Fin (k + 1) ↦ U ⟨i.val, by omega⟩)) := by
            have hinv : star (R ⟨k, hklt⟩) * R ⟨k, hklt⟩ = 1 :=
              Subtype.ext (Unitary.coe_star_mul_self _)
            rw [hinv, mul_one, mul_assoc]

/-- Inserting unitary reducers `R_0, …, R_{m-1}` at every chop preserves the total unitary
`U_m ⋯ U_0` (`main.tex:637`). -/
theorem chopProduct_reducedSubcircuit {m : ℕ} (U : Fin (m + 1) → unitaryGroup ι ℂ)
    (R : Fin m → unitaryGroup ι ℂ) :
    chopProduct (reducedSubcircuit U R) = chopProduct U := by
  have h := chopProduct_reducedSubcircuit_prefix U R m le_rfl
  simp only [lt_irrefl, ↓reduceDIte, one_mul] at h
  exact h

/-- Multi-chop Feynman sum-over-paths probability identity with unitary reducers `R_0, …, R_{m-1}`
at every chop (`main.tex:634-640`). -/
theorem feynman_multi_chop_reducer_prob {m : ℕ} (U : Fin (m + 1) → unitaryGroup ι ℂ)
    (R : Fin m → unitaryGroup ι ℂ) (x z : ι) :
    fidelity (ket x) (unitaryEquiv (chopProduct U) (ket z)) =
      ‖∑ b : Fin m → ι, feynmanPathAmp (reducedSubcircuit U R) x z b‖ ^ 2 := by
  rw [← chopProduct_reducedSubcircuit U R, feynman_multi_chop_prob]

end MultiChop

end Papers.arxiv_2212_11862
