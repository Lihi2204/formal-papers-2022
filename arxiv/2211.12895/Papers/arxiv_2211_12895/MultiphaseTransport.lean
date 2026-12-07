module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr O. Smirnov, Aleksandra A.
   Caplieva, "The vector form of Kundu-Eckhaus equation and its simplest solutions",
   arXiv:2211.12895 (v2), https://arxiv.org/abs/2211.12895, DOI:
   https://doi.org/10.13108/2023-15-3-148. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12895.Hierarchy

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Multiphase Transport PDE and Phase-Amplitude Reduction

Formalizes the multiphase coordinate partial derivatives, the repaired first-order linear
transport PDE deduced from the stationary Novikov equations and hierarchy flows, a smooth plane-wave
counterexample exhibiting both printed typos in `manres.tex` (lines 1037–1038), and the forward
and converse multiphase phase-amplitude representations for `arXiv:2211.12895v2` under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.12895».partialCoord`, `Papers.«arxiv-2211.12895».multiphaseArgs`:
  coordinate partial derivative along `Fin (n + 1) → ℝ` and reduced `n`-phase arguments
  `(t - c_n z_n, z_1 - c_{n-1} z_n, ..., z_{n-1} - c_1 z_n)`.
* `Papers.«arxiv-2211.12895».multiphase_transport_pde`,
  `Papers.«arxiv-2211.12895».multiphase_transport_pde_of_hierarchy`: repaired multiphase
  first-order transport PDE from the stationary and evolutionary hierarchy relations.
* `Papers.«arxiv-2211.12895».multiphase_transport_printed_typos_counterexample`: smooth `n = 1`
  plane-wave solution satisfying `IsLaxRecurrence`, `IsStationaryEquation`, and
  `IsHierarchyEquation` where the repaired equations hold everywhere while both printed typos fail
  at `0`.
* `Papers.«arxiv-2211.12895».multiphase_ansatz_solves_transport`,
  `Papers.«arxiv-2211.12895».multiphase_representation_of_transport`: forward verification and
  characteristic integrating-factor representation of `C^1` transport solutions as `n`-phase
  amplitudes times exponential phase factors.

## Source correspondence

* `manres.tex` (`arXiv:2211.12895v2`):
  * Discussions and conclusions (lines 1033–1047): `partialCoord`, `multiphaseArgs`,
    `multiphase_transport_pde`, `multiphase_transport_pde_of_hierarchy`,
    `multiphase_transport_printed_typos_counterexample`, `multiphase_ansatz_solves_transport`,
    `multiphase_representation_of_transport`.

## Formalization notes

* In `manres.tex` (lines 1037–1038), the coefficient of `c_n` in
  the phase potential term is printed as `c_n r_n` instead of `c_n r`, and the `t`-derivative in
  the `\partial_{z_n} \mathbf{q}` equation is printed as `-c_n \partial_t \mathbf{p}` instead of
  `-c_n \partial_t \mathbf{q}`. `multiphase_transport_pde` proves the repaired equations and
  `multiphase_transport_printed_typos_counterexample` refutes both printed variants.
-/

public section

namespace Papers.arxiv_2211_12895

open Complex Matrix
open scoped Matrix.Norms.Elementwise

/-! ### Multiphase coordinates and coordinate partial derivatives -/

/-- Coordinate partial derivative along the `k`-th coordinate of `Fin (n + 1) → ℝ`. -/
noncomputable def partialCoord {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : Fin (n + 1)) (f : (Fin (n + 1) → ℝ) → E) (x : Fin (n + 1) → ℝ) : E :=
  deriv (fun s : ℝ ↦ f (Function.update x k s)) (x k)

/-- Unfolded formula for `partialCoord`. -/
theorem partialCoord_def {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : Fin (n + 1)) (f : (Fin (n + 1) → ℝ) → E) (x : Fin (n + 1) → ℝ) :
    partialCoord k f x = deriv (fun s : ℝ ↦ f (Function.update x k s)) (x k) := by
  rfl

/-- Reduced `n`-phase arguments `(t - c_n z_n, z_1 - c_{n-1} z_n, ..., z_{n-1} - c_1 z_n)`
associated with coordinates `(t, z_1, ..., z_n)` on `Fin (n + 1) → ℝ`. -/
def multiphaseArgs {n : ℕ} (c : ℕ → ℝ) (x : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun j ↦ x (Fin.castSucc j) - c (n - j.1) * x ⟨n, Nat.lt_succ_self n⟩

/-- Unfolded formula for `multiphaseArgs`. -/
theorem multiphaseArgs_def {n : ℕ} (c : ℕ → ℝ) (x : Fin (n + 1) → ℝ) :
    multiphaseArgs c x =
      fun j ↦ x (Fin.castSucc j) - c (n - j.1) * x ⟨n, Nat.lt_succ_self n⟩ := by
  rfl

/-- Coordinatewise evaluation of `multiphaseArgs`. -/
@[simp, grind =]
theorem multiphaseArgs_apply {n : ℕ} (c : ℕ → ℝ) (x : Fin (n + 1) → ℝ) (j : Fin n) :
    multiphaseArgs c x j =
      x (Fin.castSucc j) - c (n - j.1) * x ⟨n, Nat.lt_succ_self n⟩ := by
  rfl

/-! ### Private slice, characteristic-vector, and calculus helpers -/

private lemma fin2_cases_one {α : Fin 2 → Sort*} (H0 : α 0) (Hs : ∀ i : Fin 1, α i.succ) :
    @Fin.cases 1 α H0 Hs 1 = Hs 0 := rfl

private lemma sum_Icc_split_right {E : Type*} [AddCommMonoid E] {n : ℕ} (hn : n ≥ 1)
    (f : ℕ → E) :
    ∑ k ∈ Finset.Icc 1 n, f k = (∑ k ∈ Finset.Icc 1 (n - 1), f k) + f n := by
  have hsub : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsub, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]

private lemma partialCoord_eq_fderiv_single {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Fin (n + 1) → ℝ) → E} {x : Fin (n + 1) → ℝ}
    (hf : DifferentiableAt ℝ f x) (k : Fin (n + 1)) :
    partialCoord k f x = fderiv ℝ f x (Pi.single k 1) := by
  rw [partialCoord_def]
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x k (x k)) := by
    rw [Function.update_eq_self]; exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (x k) (hasDerivAt_update x k (x k))).deriv

private lemma partialCoord_pi_apply {n : ℕ} {f : (Fin (n + 1) → ℝ) → Fin 2 → ℂ}
    {x : Fin (n + 1) → ℝ} (hf : DifferentiableAt ℝ f x) (k : Fin (n + 1)) (j : Fin 2) :
    partialCoord k f x j = partialCoord k (fun y ↦ f y j) x := by
  let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) j
  have hfj : DifferentiableAt ℝ (fun y ↦ f y j) x := proj.differentiableAt.comp x hf
  have hcomp : fderiv ℝ (fun y ↦ f y j) x = proj.comp (fderiv ℝ f x) :=
    (proj.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  rw [partialCoord_eq_fderiv_single hf k, partialCoord_eq_fderiv_single hfj k, hcomp]; rfl

private def charVec {n : ℕ} (c : ℕ → ℝ) : Fin (n + 1) → ℝ :=
  fun i ↦ if i.1 < n then c (n - i.1) else 1

private lemma charVec_eq_snoc {n : ℕ} (c : ℕ → ℝ) :
    charVec c = Fin.snoc (fun j : Fin n ↦ c (n - j.1)) 1 := by
  ext i
  exact Fin.lastCases (by simp [charVec]) (fun j ↦ by simp [charVec, Fin.snoc_castSucc, j.isLt]) i

private noncomputable def multiphaseArgsCLM {n : ℕ} (c : ℕ → ℝ) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := multiphaseArgs c
      map_add' := fun x y ↦ by ext j; simp [multiphaseArgs_apply]; ring
      map_smul' := fun r x ↦ by ext j; simp [multiphaseArgs_apply]; ring }

private noncomputable def snocZeroCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ Fin.snoc u (0 : ℝ)
      map_add' := fun u v ↦ by
        ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp [Fin.snoc_castSucc]) i
      map_smul' := fun r u ↦ by
        ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp [Fin.snoc_castSucc]) i }

private lemma multiphaseArgs_charVec {n : ℕ} (c : ℕ → ℝ) :
    multiphaseArgs (n := n) c (charVec c) = 0 := by
  ext j; simp [multiphaseArgs_apply, charVec, j.isLt]

private lemma multiphaseArgs_add_smul_charVec {n : ℕ} (c : ℕ → ℝ)
    (x : Fin (n + 1) → ℝ) (s : ℝ) :
    multiphaseArgs c (x + s • charVec c) = multiphaseArgs c x := by
  change multiphaseArgsCLM c (x + s • charVec c) = multiphaseArgsCLM c x
  rw [map_add, map_smul, show multiphaseArgsCLM c (charVec c) = 0 from multiphaseArgs_charVec c,
    smul_zero, add_zero]

private lemma eq_snoc_multiphaseArgs_add_charVec {n : ℕ} (c : ℕ → ℝ) (x : Fin (n + 1) → ℝ) :
    x = Fin.snoc (multiphaseArgs c x) 0 + x ⟨n, Nat.lt_succ_self n⟩ • charVec c := by
  ext i
  refine Fin.lastCases (by change x ⟨n, Nat.lt_succ_self n⟩ = _; simp [charVec]) (fun j ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc,
      multiphaseArgs_apply, charVec, Fin.val_castSucc, j.isLt, ↓reduceIte]; ring) i

private lemma fderiv_charVec_eq_transport {n : ℕ} (hn : n ≥ 1) (c : ℕ → ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin (n + 1) → ℝ) → E} {x : Fin (n + 1) → ℝ} (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ f x (charVec c) =
      partialCoord ⟨n, Nat.lt_succ_self n⟩ f x +
        (∑ k ∈ Finset.Icc 1 (n - 1),
          c k • partialCoord ⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ f x) +
        c n • partialCoord 0 f x := by
  have hdec : charVec c = ∑ i : Fin (n + 1), charVec c i • Pi.single i (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hdec, map_sum]
  simp_rw [map_smul, ← partialCoord_eq_fderiv_single hf, Fin.sum_univ_castSucc]
  have hlast : charVec c (Fin.last n) • partialCoord (Fin.last n) f x =
      partialCoord ⟨n, Nat.lt_succ_self n⟩ f x := by
    change charVec c ⟨n, Nat.lt_succ_self n⟩ • partialCoord ⟨n, Nat.lt_succ_self n⟩ f x = _
    simp [charVec]
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hsplit : ∑ j : Fin n, charVec c (Fin.castSucc j) • partialCoord (Fin.castSucc j) f x =
      c n • partialCoord 0 f x + ∑ j ∈ Finset.univ.erase ⟨0, hn0⟩,
        charVec c (Fin.castSucc j) • partialCoord (Fin.castSucc j) f x := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hn0⟩)]
    congr 1; change charVec c 0 • partialCoord 0 f x = _; simp [charVec, hn0]
  have hbij : ∑ j ∈ Finset.univ.erase ⟨0, hn0⟩,
        charVec c (Fin.castSucc j) • partialCoord (Fin.castSucc j) f x =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        c k • partialCoord ⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ f x := by
    refine Finset.sum_bij (fun j _ ↦ n - j.1) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ heq ↦ ?_)
      (fun k hk ↦ ?_) (fun j _ ↦ ?_)
    · have hj0 : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      have hjlt := j.isLt; simp only [Finset.mem_Icc]; omega
    · have h1 := j₁.isLt; have h2 := j₂.isLt; exact Fin.ext (by omega)
    · simp only [Finset.mem_Icc] at hk
      refine ⟨⟨n - k, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by dsimp; omega⟩
      intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
    · have hjlt := j.isLt; have hnn : n - (n - j.1) = j.1 := by omega
      have hcs : Fin.castSucc j = ⟨n - (n - j.1), Nat.lt_succ_of_le (Nat.sub_le n _)⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hcs]; simp only [charVec, hnn, hjlt, ↓reduceIte]
  rw [hlast, hsplit, hbij]; abel

private lemma matrixCn_diag_mulVec (n : ℕ) (c : ℕ → ℝ)
    (hc3 : c (n + 3) = 0) (hc4 : c (n + 4) = 0) (v : Fin 2 → ℂ) (j : Fin 2) :
    let cc : ℕ → ℂ := fun k ↦ (c k : ℂ)
    let diag : Fin 2 → ℂ := fun i ↦
      if i = 0 then 2 * cc (n + 1) + cc (n + 2) else cc (n + 1) + 2 * cc (n + 2)
    ((matrixCn n cc)ᵀ *ᵥ v) j = diag j * v j ∧ (matrixCn n cc *ᵥ v) j = diag j * v j := by
  intro cc diag
  have hc3c : cc (n + 3) = 0 := by simp [cc, hc3]
  have hc4c : cc (n + 4) = 0 := by simp [cc, hc4]
  fin_cases j <;> simp [diag, Matrix.mulVec, dotProduct, Fin.sum_univ_two, matrixCn_apply,
    fin2_cases_one, hc3c, hc4c]

/-! ### Repaired multiphase first-order transport PDE (`manres.tex:1036–1040`) -/

private lemma multiphase_transport_pde_side {n : ℕ} (hn : n ≥ 1) (c : ℕ → ℂ) (σ : ℂ)
    (u : (Fin (n + 1) → ℝ) → Fin 2 → ℂ) (r : (Fin (n + 1) → ℝ) → ℂ)
    (rk : Fin n → (Fin (n + 1) → ℝ) → ℂ) (K : (Fin n → ℝ) → ℕ → ℝ → Fin 2 → ℂ)
    (M : Fin 2 → ℂ) (x : Fin (n + 1) → ℝ)
    (hK1 : K (fun j ↦ x j.succ) 1 (x 0) = Complex.I • partialCoord 0 u x + (σ * r x) • u x)
    (hstat : K (fun j ↦ x j.succ) (n + 1) (x 0) +
      (∑ k ∈ Finset.Icc 1 n, c k • K (fun j ↦ x j.succ) (n + 1 - k) (x 0)) + σ • M = 0)
    (hhier : ∀ (m : ℕ) (hm₁ : 1 ≤ m) (hm₂ : m ≤ n),
      Complex.I • partialCoord ⟨m, by omega⟩ u x =
        K (fun j ↦ x j.succ) (m + 1) (x 0) - (σ * rk ⟨m - 1, by omega⟩ x) • u x) :
    partialCoord ⟨n, Nat.lt_succ_self n⟩ u x =
      -(∑ k ∈ Finset.Icc 1 (n - 1),
          c k • partialCoord ⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ u x) -
        c n • partialCoord 0 u x +
        (σ * (Complex.I * (rk ⟨n - 1, by omega⟩ x +
          (∑ k ∈ Finset.Icc 1 (n - 1), c k * rk ⟨n - k - 1, by omega⟩ x) +
          c n * r x))) • u x +
        σ • (Complex.I • M) := by
  let z : Fin n → ℝ := fun j ↦ x j.succ
  have hK : ∀ (m : ℕ) (hm₁ : 1 ≤ m) (hm₂ : m ≤ n),
      K z (m + 1) (x 0) =
        Complex.I • partialCoord ⟨m, by omega⟩ u x + (σ * rk ⟨m - 1, by omega⟩ x) • u x :=
    fun m hm₁ hm₂ ↦ eq_add_of_sub_eq (hhier m hm₁ hm₂).symm
  have hsum : ∑ k ∈ Finset.Icc 1 (n - 1), c k • K z (n + 1 - k) (x 0) =
      Complex.I • (∑ k ∈ Finset.Icc 1 (n - 1),
        c k • partialCoord ⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ u x) +
      (∑ k ∈ Finset.Icc 1 (n - 1), c k * (σ * rk ⟨n - k - 1, by omega⟩ x)) • u x := by
    have hterm : ∀ k ∈ Finset.Icc 1 (n - 1), c k • K z (n + 1 - k) (x 0) =
        Complex.I • (c k • partialCoord ⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ u x) +
          (c k * (σ * rk ⟨n - k - 1, by omega⟩ x)) • u x := fun k hk ↦ by
      have hk_mem := Finset.mem_Icc.mp hk
      rw [show n + 1 - k = (n - k) + 1 by omega, hK (n - k) (by omega) (by omega),
        smul_add, smul_smul, smul_smul, mul_comm (c k) Complex.I, ← smul_smul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul]
  have hstat' : K z (n + 1) (x 0) + (∑ k ∈ Finset.Icc 1 n, c k • K z (n + 1 - k) (x 0)) +
      σ • M = 0 := hstat
  rw [sum_Icc_split_right hn, Nat.add_sub_cancel_left n 1, hK1, hK n hn le_rfl, hsum] at hstat'
  ext j
  have hj := congr_fun hstat' j
  have hsum_mul : ∑ k ∈ Finset.Icc 1 (n - 1), c k * (σ * rk ⟨n - k - 1, by omega⟩ x) =
      σ * ∑ k ∈ Finset.Icc 1 (n - 1), c k * rk ⟨n - k - 1, by omega⟩ x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply,
    Finset.sum_apply, smul_eq_mul, hsum_mul] at hj ⊢
  linear_combination -Complex.I * hj +
    (partialCoord ⟨n, Nat.lt_succ_self n⟩ u x j +
      (∑ k ∈ Finset.Icc 1 (n - 1),
        c k * partialCoord ⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ u x j) +
      c n * partialCoord 0 u x j) * Complex.I_sq

/-- Repaired multiphase first-order transport PDE deduced from the `t`-slice recurrence base
formulas, the `n`-th stationary Novikov equations, and the hierarchy flows for `1 ≤ m ≤ n`:
fixes both typographical errors in `manres.tex` by using `c_n r` instead of `c_n r_n` and
`-c_n ∂_t q` instead of `-c_n ∂_t p`. -/
theorem multiphase_transport_pde {n : ℕ} (hn : n ≥ 1) (c : ℕ → ℂ)
    (p q : (Fin (n + 1) → ℝ) → Fin 2 → ℂ) (r : (Fin (n + 1) → ℝ) → ℂ)
    (rk : Fin n → (Fin (n + 1) → ℝ) → ℂ) (H G : (Fin n → ℝ) → ℕ → ℝ → Fin 2 → ℂ)
    (x : Fin (n + 1) → ℝ)
    (hH1 : H (fun j ↦ x j.succ) 1 (x 0) = Complex.I • partialCoord 0 p x + r x • p x)
    (hG1 : G (fun j ↦ x j.succ) 1 (x 0) = Complex.I • partialCoord 0 q x - r x • q x)
    (hstat_p :
      H (fun j ↦ x j.succ) (n + 1) (x 0) +
        (∑ k ∈ Finset.Icc 1 n, c k • H (fun j ↦ x j.succ) (n + 1 - k) (x 0)) +
        (matrixCn n c)ᵀ *ᵥ p x = 0)
    (hstat_q :
      G (fun j ↦ x j.succ) (n + 1) (x 0) +
        (∑ k ∈ Finset.Icc 1 n, c k • G (fun j ↦ x j.succ) (n + 1 - k) (x 0)) -
        matrixCn n c *ᵥ q x = 0)
    (hhier_p : ∀ (m : ℕ) (hm₁ : 1 ≤ m) (hm₂ : m ≤ n),
      Complex.I • partialCoord ⟨m, by omega⟩ p x =
        H (fun j ↦ x j.succ) (m + 1) (x 0) - rk ⟨m - 1, by omega⟩ x • p x)
    (hhier_q : ∀ (m : ℕ) (hm₁ : 1 ≤ m) (hm₂ : m ≤ n),
      Complex.I • partialCoord ⟨m, by omega⟩ q x =
        G (fun j ↦ x j.succ) (m + 1) (x 0) + rk ⟨m - 1, by omega⟩ x • q x) :
    partialCoord ⟨n, Nat.lt_succ_self n⟩ p x =
      -(∑ k ∈ Finset.Icc 1 (n - 1),
          c k • partialCoord ⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ p x) -
        c n • partialCoord 0 p x +
        (Complex.I * (rk ⟨n - 1, by omega⟩ x +
          (∑ k ∈ Finset.Icc 1 (n - 1), c k * rk ⟨n - k - 1, by omega⟩ x) +
          c n * r x)) • p x +
        Complex.I • ((matrixCn n c)ᵀ *ᵥ p x) ∧
    partialCoord ⟨n, Nat.lt_succ_self n⟩ q x =
      -(∑ k ∈ Finset.Icc 1 (n - 1),
          c k • partialCoord ⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ q x) -
        c n • partialCoord 0 q x -
        (Complex.I * (rk ⟨n - 1, by omega⟩ x +
          (∑ k ∈ Finset.Icc 1 (n - 1), c k * rk ⟨n - k - 1, by omega⟩ x) +
          c n * r x)) • q x -
        Complex.I • (matrixCn n c *ᵥ q x) := by
  refine ⟨?_, ?_⟩
  · simpa only [one_mul, one_smul] using
      multiphase_transport_pde_side hn c 1 p r rk H ((matrixCn n c)ᵀ *ᵥ p x) x
        (by simpa only [one_mul] using hH1) (by simpa only [one_smul] using hstat_p)
        (fun m hm₁ hm₂ ↦ by simpa only [one_mul] using hhier_p m hm₁ hm₂)
  · have hq := multiphase_transport_pde_side hn c (-1) q r rk G (matrixCn n c *ᵥ q x) x
      (by simpa only [neg_one_mul, neg_smul, sub_eq_add_neg] using hG1)
      (by simpa only [neg_one_smul, sub_eq_add_neg] using hstat_q)
      (fun m hm₁ hm₂ ↦ by
        simpa only [neg_one_mul, neg_smul, sub_neg_eq_add] using hhier_q m hm₁ hm₂)
    simpa only [neg_one_mul, neg_one_smul, neg_smul, one_smul,
      sub_eq_add_neg] using hq

/-- Specialization of `multiphase_transport_pde` directly from `IsLaxRecurrence`,
`IsStationaryEquation`, and `IsHierarchyEquation` along the coordinate slices at `x`. -/
theorem multiphase_transport_pde_of_hierarchy {n : ℕ} (hn : n ≥ 1) (c : ℕ → ℂ)
    (p q : (Fin (n + 1) → ℝ) → Fin 2 → ℂ) (r : (Fin (n + 1) → ℝ) → ℂ)
    (rk : Fin n → (Fin (n + 1) → ℝ) → ℂ) (H G : (Fin n → ℝ) → ℕ → ℝ → Fin 2 → ℂ)
    (F : (Fin n → ℝ) → ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x : Fin (n + 1) → ℝ)
    (hrec :
      let z : Fin n → ℝ := fun j ↦ x j.succ
      IsLaxRecurrence (fun τ ↦ p (Function.update x 0 τ))
        (fun τ ↦ q (Function.update x 0 τ)) (fun τ ↦ r (Function.update x 0 τ))
        (H z) (G z) (F z))
    (hstat :
      let z : Fin n → ℝ := fun j ↦ x j.succ
      IsStationaryEquation (fun τ ↦ p (Function.update x 0 τ))
        (fun τ ↦ q (Function.update x 0 τ)) (H z) (G z) n c)
    (hhier : ∀ (m : ℕ) (hm₁ : 1 ≤ m) (hm₂ : m ≤ n),
      IsHierarchyEquation
        (fun t ζ ↦ p (Function.update (Function.update x 0 t) ⟨m, by omega⟩ ζ))
        (fun t ζ ↦ q (Function.update (Function.update x 0 t) ⟨m, by omega⟩ ζ))
        (fun t ζ ↦ r (Function.update (Function.update x 0 t) ⟨m, by omega⟩ ζ))
        (fun t ζ ↦ rk ⟨m - 1, by omega⟩
          (Function.update (Function.update x 0 t) ⟨m, by omega⟩ ζ))
        (fun ζ ↦ H (fun j : Fin n ↦ Function.update x ⟨m, by omega⟩ ζ j.succ))
        (fun ζ ↦ G (fun j : Fin n ↦ Function.update x ⟨m, by omega⟩ ζ j.succ))
        m) :
    partialCoord ⟨n, Nat.lt_succ_self n⟩ p x =
      -(∑ k ∈ Finset.Icc 1 (n - 1),
          c k • partialCoord ⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ p x) -
        c n • partialCoord 0 p x +
        (Complex.I * (rk ⟨n - 1, by omega⟩ x +
          (∑ k ∈ Finset.Icc 1 (n - 1), c k * rk ⟨n - k - 1, by omega⟩ x) +
          c n * r x)) • p x +
        Complex.I • ((matrixCn n c)ᵀ *ᵥ p x) ∧
    partialCoord ⟨n, Nat.lt_succ_self n⟩ q x =
      -(∑ k ∈ Finset.Icc 1 (n - 1),
          c k • partialCoord ⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ q x) -
        c n • partialCoord 0 q x -
        (Complex.I * (rk ⟨n - 1, by omega⟩ x +
          (∑ k ∈ Finset.Icc 1 (n - 1), c k * rk ⟨n - k - 1, by omega⟩ x) +
          c n * r x)) • q x -
        Complex.I • (matrixCn n c *ᵥ q x) := by
  have hH1 : H (fun j ↦ x j.succ) 1 (x 0) = Complex.I • partialCoord 0 p x + r x • p x := by
    simpa only [Function.update_eq_self, partialCoord_def] using hrec.h_one (x 0)
  have hG1 : G (fun j ↦ x j.succ) 1 (x 0) = Complex.I • partialCoord 0 q x - r x • q x := by
    simpa only [Function.update_eq_self, partialCoord_def] using hrec.g_one (x 0)
  obtain ⟨hstat_p, hstat_q⟩ := (isStationaryEquation_def _ _ _ _ n c).mp hstat (x 0)
  simp only [Function.update_eq_self] at hstat_p hstat_q
  refine multiphase_transport_pde hn c p q r rk H G x hH1 hG1 hstat_p hstat_q ?_ ?_
  · intro m hm₁ hm₂
    obtain ⟨_, _, _, _, hpde⟩ := (isHierarchyEquation_def _ _ _ _ _ _ m).mp (hhier m hm₁ hm₂)
    simpa only [dz_def, Function.update_eq_self, partialCoord_def] using
      (hpde (x 0) (x ⟨m, by omega⟩)).1
  · intro m hm₁ hm₂
    obtain ⟨_, _, _, _, hpde⟩ := (isHierarchyEquation_def _ _ _ _ _ _ m).mp (hhier m hm₁ hm₂)
    simpa only [dz_def, Function.update_eq_self, partialCoord_def] using
      (hpde (x 0) (x ⟨m, by omega⟩)).2.1

/-! ### Smooth plane-wave counterexample to both printed typos (`manres.tex:1037–1038`) -/

private lemma hasDerivAt_fin2_cexp (a b : ℂ) (s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ![Complex.exp (a * (τ : ℂ) + b), (0 : ℂ)])
      ![a * Complex.exp (a * (s : ℂ) + b), 0] s := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ a * (τ : ℂ) + b) a s := by
    convert ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id' s)).const_mul a).add
      (hasDerivAt_const s b) using 1
    · rfl
    · simp [Complex.ofRealCLM_apply]
  have hexp : HasDerivAt (fun τ : ℝ ↦ Complex.exp (a * (τ : ℂ) + b))
      (a * Complex.exp (a * (s : ℂ) + b)) s := by simpa [mul_comm] using hlin.cexp
  convert hexp.smul_const (![1, 0] : Fin 2 → ℂ) using 1
  · ext τ j; fin_cases j <;> simp
  · ext j; fin_cases j <;> simp

/-- Explicit smooth, nowhere-vanishing `n = 1` plane-wave solution satisfying `IsLaxRecurrence`,
`IsStationaryEquation`, and `IsHierarchyEquation` everywhere: the repaired multiphase transport
equations hold for all `x`, while the printed `c_1 r_1` replacement and the printed `-c_1 ∂_t p`
substitution (both with `c_1 r_1` and with repaired `c_1 r`) fail at `0`. -/
theorem multiphase_transport_printed_typos_counterexample :
    ∃ (p q : (Fin 2 → ℝ) → Fin 2 → ℂ) (r : (Fin 2 → ℝ) → ℂ)
      (rk : Fin 1 → (Fin 2 → ℝ) → ℂ) (H G : (Fin 1 → ℝ) → ℕ → ℝ → Fin 2 → ℂ)
      (F : (Fin 1 → ℝ) → ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (c : ℕ → ℂ),
      c 1 = 1 ∧
      (∀ x, p x ≠ 0 ∧ q x ≠ 0) ∧
      (∀ x,
        let z : Fin 1 → ℝ := fun j ↦ x j.succ
        IsLaxRecurrence (fun τ ↦ p (Function.update x 0 τ))
          (fun τ ↦ q (Function.update x 0 τ)) (fun τ ↦ r (Function.update x 0 τ))
          (H z) (G z) (F z)) ∧
      (∀ x,
        let z : Fin 1 → ℝ := fun j ↦ x j.succ
        IsStationaryEquation (fun τ ↦ p (Function.update x 0 τ))
          (fun τ ↦ q (Function.update x 0 τ)) (H z) (G z) 1 c) ∧
      (∀ x,
        IsHierarchyEquation
          (fun t ζ ↦ p (Function.update (Function.update x 0 t) 1 ζ))
          (fun t ζ ↦ q (Function.update (Function.update x 0 t) 1 ζ))
          (fun t ζ ↦ r (Function.update (Function.update x 0 t) 1 ζ))
          (fun t ζ ↦ rk 0 (Function.update (Function.update x 0 t) 1 ζ))
          (fun ζ ↦ H (fun j : Fin 1 ↦ Function.update x 1 ζ j.succ))
          (fun ζ ↦ G (fun j : Fin 1 ↦ Function.update x 1 ζ j.succ))
          1) ∧
      (∀ x,
        partialCoord 1 p x =
          -(c 1 • partialCoord 0 p x) +
            (Complex.I * (rk 0 x + c 1 * r x)) • p x +
            Complex.I • ((matrixCn 1 c)ᵀ *ᵥ p x) ∧
        partialCoord 1 q x =
          -(c 1 • partialCoord 0 q x) -
            (Complex.I * (rk 0 x + c 1 * r x)) • q x -
            Complex.I • (matrixCn 1 c *ᵥ q x)) ∧
      partialCoord 1 p 0 ≠
        -(c 1 • partialCoord 0 p 0) +
          (Complex.I * (rk 0 0 + c 1 * rk 0 0)) • p 0 +
          Complex.I • ((matrixCn 1 c)ᵀ *ᵥ p 0) ∧
      partialCoord 1 q 0 ≠
        -(c 1 • partialCoord 0 p 0) -
          (Complex.I * (rk 0 0 + c 1 * rk 0 0)) • q 0 -
          Complex.I • (matrixCn 1 c *ᵥ q 0) ∧
      partialCoord 1 q 0 ≠
        -(c 1 • partialCoord 0 p 0) -
          (Complex.I * (rk 0 0 + c 1 * r 0)) • q 0 -
          Complex.I • (matrixCn 1 c *ᵥ q 0) := by
  let c : ℕ → ℂ := fun k ↦ if k = 1 then 1 else if k = 2 then -2 else 0
  let p : (Fin 2 → ℝ) → Fin 2 → ℂ := fun x ↦
    ![Complex.exp (Complex.I * (2 * (x 0 : ℂ) - 3 * (x 1 : ℂ))), 0]
  let q : (Fin 2 → ℝ) → Fin 2 → ℂ := fun x ↦
    ![Complex.exp (-Complex.I * (2 * (x 0 : ℂ) - 3 * (x 1 : ℂ))), 0]
  let r : (Fin 2 → ℝ) → ℂ := fun _ ↦ 3
  let rk : Fin 1 → (Fin 2 → ℝ) → ℂ := fun _ _ ↦ 0
  let H : (Fin 1 → ℝ) → ℕ → ℝ → Fin 2 → ℂ := fun z k t ↦
    if k = 1 then p ![t, z 0] else (3 : ℂ) • p ![t, z 0]
  let G : (Fin 1 → ℝ) → ℕ → ℝ → Fin 2 → ℂ := fun z k t ↦
    if k = 1 then -q ![t, z 0] else (-3 : ℂ) • q ![t, z 0]
  let F : (Fin 1 → ℝ) → ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ k _ ↦
    if k = 1 then !![1, 0; 0, 0] else 0
  have hupd0 : ∀ (x : Fin 2 → ℝ) (τ : ℝ), Function.update x 0 τ = ![τ, x 1] := fun x τ ↦ by
    ext i; fin_cases i <;> simp
  have hupd01 : ∀ (x : Fin 2 → ℝ) (t ζ : ℝ),
      Function.update (Function.update x 0 t) 1 ζ = ![t, ζ] := fun x t ζ ↦ by
    ext i; fin_cases i <;> simp
  have hupd1 : ∀ (x : Fin 2 → ℝ) (ζ : ℝ),
      (fun j : Fin 1 ↦ Function.update x 1 ζ j.succ) = ![ζ] := fun x ζ ↦ by
    ext j; fin_cases j; simp
  have hpt : ∀ ζ τ, HasDerivAt (fun s ↦ p ![s, ζ]) ((2 * Complex.I) • p ![τ, ζ]) τ := fun ζ τ ↦ by
    convert hasDerivAt_fin2_cexp (2 * Complex.I) (-3 * Complex.I * (ζ : ℂ)) τ using 1
    · ext s j; (fin_cases j <;> simp [p]); ring_nf
    · ext j; (fin_cases j <;> simp [p]); ring_nf
  have hqt : ∀ ζ τ, HasDerivAt (fun s ↦ q ![s, ζ]) ((-2 * Complex.I) • q ![τ, ζ]) τ := fun ζ τ ↦ by
    convert hasDerivAt_fin2_cexp (-2 * Complex.I) (3 * Complex.I * (ζ : ℂ)) τ using 1
    · ext s j; (fin_cases j <;> simp [q]); ring_nf
    · ext j; (fin_cases j <;> simp [q]); ring_nf
  have hpz : ∀ t ζ, HasDerivAt (fun s ↦ p ![t, s]) ((-3 * Complex.I) • p ![t, ζ]) ζ := fun t ζ ↦ by
    convert hasDerivAt_fin2_cexp (-3 * Complex.I) (2 * Complex.I * (t : ℂ)) ζ using 1
    · ext s j; (fin_cases j <;> simp [p]); ring_nf
    · ext j; (fin_cases j <;> simp [p]); ring_nf
  have hqz : ∀ t ζ, HasDerivAt (fun s ↦ q ![t, s]) ((3 * Complex.I) • q ![t, ζ]) ζ := fun t ζ ↦ by
    convert hasDerivAt_fin2_cexp (3 * Complex.I) (-2 * Complex.I * (t : ℂ)) ζ using 1
    · ext s j; (fin_cases j <;> simp [q]); ring_nf
    · ext j; (fin_cases j <;> simp [q]); ring_nf
  have hrec_all : ∀ x,
      let z : Fin 1 → ℝ := fun j ↦ x j.succ
      IsLaxRecurrence (fun τ ↦ p (Function.update x 0 τ))
        (fun τ ↦ q (Function.update x 0 τ)) (fun τ ↦ r (Function.update x 0 τ))
        (H z) (G z) (F z) := by
    intro x z
    rw [show (fun τ ↦ p (Function.update x 0 τ)) = fun τ ↦ p ![τ, z 0] from
        funext fun τ ↦ by rw [hupd0 x τ]; rfl,
      show (fun τ ↦ q (Function.update x 0 τ)) = fun τ ↦ q ![τ, z 0] from
        funext fun τ ↦ by rw [hupd0 x τ]; rfl]
    refine
      { diff_p := fun τ ↦ (hpt (z 0) τ).differentiableAt
        diff_q := fun τ ↦ (hqt (z 0) τ).differentiableAt
        diff_H := fun k _ τ ↦ by
          by_cases hk1 : k = 1
          · rw [show H z k = fun τ' ↦ p ![τ', z 0] from funext fun _ ↦ by simp [H, hk1]]
            exact (hpt (z 0) τ).differentiableAt
          · rw [show H z k = (3 : ℂ) • fun τ' ↦ p ![τ', z 0] from funext fun _ ↦ by simp [H, hk1]]
            exact (hpt (z 0) τ).differentiableAt.const_smul 3
        diff_G := fun k _ τ ↦ by
          by_cases hk1 : k = 1
          · rw [show G z k = -fun τ' ↦ q ![τ', z 0] from funext fun _ ↦ by simp [G, hk1]]
            exact (hqt (z 0) τ).differentiableAt.neg
          · rw [show G z k = (-3 : ℂ) • fun τ' ↦ q ![τ', z 0] from
              funext fun _ ↦ by simp [G, hk1]]
            exact (hqt (z 0) τ).differentiableAt.const_smul (-3)
        diff_F := fun _ _ _ ↦ differentiableAt_const _
        h_one := fun τ ↦ by
          rw [(hpt (z 0) τ).deriv]; ext j
          (fin_cases j <;> simp [H, r, p]); ring_nf; simp [Complex.I_sq]; ring
        g_one := fun τ ↦ by
          rw [(hqt (z 0) τ).deriv]; ext j
          (fin_cases j <;> simp [G, r, q]); ring_nf; simp [Complex.I_sq]; ring
        f_one := fun τ ↦ by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [F, Matrix.vecMulVec_apply, p, q, ← Complex.exp_add]
        f_deriv := fun k _ τ ↦ by
          rw [show deriv (F z k) τ = 0 from deriv_const τ _, smul_zero]
          by_cases hk1 : k = 1
          · ext i j; fin_cases i <;> fin_cases j <;> simp [G, H, hk1, p, q]
          · ext i j; (fin_cases i <;> fin_cases j <;> simp [G, H, hk1, p, q]); ring
        h_succ := fun k hk τ ↦ by
          have hk0 : k ≠ 0 := by omega
          by_cases hk1 : k = 1
          · subst hk1
            rw [show H z 1 = fun s ↦ p ![s, z 0] from funext fun _ ↦ by simp [H],
              (hpt (z 0) τ).deriv]
            ext j; (fin_cases j <;> simp [H, F, r, p, Matrix.mulVec, dotProduct,
              Matrix.trace_fin_two, Fin.sum_univ_two]); ring_nf; simp [Complex.I_sq]; ring
          · rw [show H z k = (3 : ℂ) • fun s ↦ p ![s, z 0] from funext fun _ ↦ by simp [H, hk1],
              ((hpt (z 0) τ).const_smul (3 : ℂ)).deriv]
            ext j; (fin_cases j <;>
              simp [H, F, r, p, hk1, hk0]); ring_nf; simp [Complex.I_sq]; ring
        g_succ := fun k hk τ ↦ by
          have hk0 : k ≠ 0 := by omega
          by_cases hk1 : k = 1
          · subst hk1
            rw [show G z 1 = -fun s ↦ q ![s, z 0] from funext fun _ ↦ by simp [G],
              (hqt (z 0) τ).neg.deriv]
            ext j; (fin_cases j <;> simp [G, F, r, q, Matrix.mulVec, dotProduct,
              Matrix.trace_fin_two, Fin.sum_univ_two]); ring_nf; simp [Complex.I_sq]; ring
          · rw [show G z k = (-3 : ℂ) • fun s ↦ q ![s, z 0] from funext fun _ ↦ by simp [G, hk1],
              ((hqt (z 0) τ).const_smul (-3 : ℂ)).deriv]
            ext j; (fin_cases j <;>
              simp [G, F, r, q, hk1, hk0]); ring_nf; simp [Complex.I_sq]; ring }
  have hstat_all : ∀ x,
      let z : Fin 1 → ℝ := fun j ↦ x j.succ
      IsStationaryEquation (fun τ ↦ p (Function.update x 0 τ))
        (fun τ ↦ q (Function.update x 0 τ)) (H z) (G z) 1 c := by
    intro x z; rw [isStationaryEquation_def]; intro τ
    rw [Finset.Icc_self, Finset.sum_singleton, hupd0 x τ]
    constructor <;>
      · ext i; (fin_cases i <;>
          simp [z, H, G, c, p, q, matrixCn_apply, fin2_cases_one, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two, Fin.succ_zero_eq_one]); ring
  have hhier_all : ∀ x,
      IsHierarchyEquation
        (fun t ζ ↦ p (Function.update (Function.update x 0 t) 1 ζ))
        (fun t ζ ↦ q (Function.update (Function.update x 0 t) 1 ζ))
        (fun t ζ ↦ r (Function.update (Function.update x 0 t) 1 ζ))
        (fun t ζ ↦ rk 0 (Function.update (Function.update x 0 t) 1 ζ))
        (fun ζ ↦ H (fun j : Fin 1 ↦ Function.update x 1 ζ j.succ))
        (fun ζ ↦ G (fun j : Fin 1 ↦ Function.update x 1 ζ j.succ)) 1 := fun x ↦ by
    rw [isHierarchyEquation_def]; simp_rw [hupd01, hupd1]
    refine ⟨fun ζ ↦ ⟨fun τ ↦ (hpt ζ τ).differentiableAt, fun τ ↦ (hqt ζ τ).differentiableAt⟩,
      fun t ↦ ⟨fun ζ ↦ (hpz t ζ).differentiableAt, fun ζ ↦ (hqz t ζ).differentiableAt⟩,
      fun _ ↦ ⟨differentiable_const _, differentiable_const _⟩,
      fun _ ↦ ⟨differentiable_const _, differentiable_const _⟩, fun t ζ ↦ ⟨?_, ?_, ?_⟩⟩
    · rw [dz_def, (hpz t ζ).deriv]; ext j
      (fin_cases j <;> simp [H, rk, p]); ring_nf; simp [Complex.I_sq]
    · rw [dz_def, (hqz t ζ).deriv]; ext j
      (fin_cases j <;> simp [G, rk, q]); ring_nf; simp [Complex.I_sq]
    · simp [dz_def, dt_def, r, rk, deriv_const]
  have hp_d0 : partialCoord 0 p 0 = ![(2 * Complex.I : ℂ), 0] := by
    rw [partialCoord_def, show (fun s : ℝ ↦ p (Function.update 0 0 s)) = fun s ↦ p ![s, 0] from
      funext fun s ↦ by rw [hupd0]; rfl]
    simp only [Pi.zero_apply]; rw [(hpt 0 0).deriv]; ext j; fin_cases j <;> simp [p]
  have hp_d1 : partialCoord 1 p 0 = ![(-3 * Complex.I : ℂ), 0] := by
    rw [partialCoord_def, show (fun s : ℝ ↦ p (Function.update 0 1 s)) = fun s ↦ p ![0, s] from
      funext fun s ↦ by congr 1; ext j; fin_cases j <;> simp]
    simp only [Pi.zero_apply]; rw [(hpz 0 0).deriv]; ext j; fin_cases j <;> simp [p]
  have hq_d1 : partialCoord 1 q 0 = ![(3 * Complex.I : ℂ), 0] := by
    rw [partialCoord_def, show (fun s : ℝ ↦ q (Function.update 0 1 s)) = fun s ↦ q ![0, s] from
      funext fun s ↦ by congr 1; ext j; fin_cases j <;> simp]
    simp only [Pi.zero_apply]; rw [(hqz 0 0).deriv]; ext j; fin_cases j <;> simp [q]
  refine ⟨p, q, r, rk, H, G, F, c, by simp [c], fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩,
    hrec_all, hstat_all, hhier_all, fun x ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h0 := congr_fun hx 0; simp [p, Complex.exp_ne_zero] at h0
  · have h0 := congr_fun hx 0; simp [q, Complex.exp_ne_zero] at h0
  · simpa [Finset.Icc_eq_empty_of_lt] using
      multiphase_transport_pde_of_hierarchy (n := 1) le_rfl c p q r rk H G F x
        (hrec_all x) (hstat_all x) fun m _ _ ↦ by
          obtain rfl : m = 1 := by omega
          exact hhier_all x
  · have h0 := congr_fun heq 0; rw [hp_d1, hp_d0] at h0
    exact absurd (congr_arg Complex.im h0) (by
      simp [c, rk, p, matrixCn_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num)
  · have h0 := congr_fun heq 0; rw [hq_d1, hp_d0] at h0
    exact absurd (congr_arg Complex.im h0) (by
      simp [c, rk, q, matrixCn_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num)
  · have h0 := congr_fun heq 0; rw [hq_d1, hp_d0] at h0
    exact absurd (congr_arg Complex.im h0) (by
      simp [c, rk, r, q, matrixCn_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num)

/-! ### Multiphase phase-amplitude reduction (`manres.tex:1044–1047`) -/

private lemma transport_of_phase_factor {n : ℕ} (hn : n ≥ 1) (c : ℕ → ℝ) (σ : ℂ)
    (fp : (Fin n → ℝ) → Fin 2 → ℂ) (θ : Fin 2 → (Fin (n + 1) → ℝ) → ℂ)
    (u : (Fin (n + 1) → ℝ) → Fin 2 → ℂ) (R : (Fin (n + 1) → ℝ) → ℂ)
    (hfp : Differentiable ℝ fp) (hθ : ∀ j : Fin 2, Differentiable ℝ (θ j))
    (hu : ∀ x j, u x j = fp (multiphaseArgs c x) j * Complex.exp (σ * Complex.I * θ j x))
    (hθ_pde : ∀ x (j : Fin 2),
      partialCoord ⟨n, Nat.lt_succ_self n⟩ (θ j) x +
        (∑ k ∈ Finset.Icc 1 (n - 1),
          (c k : ℂ) • partialCoord ⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ (θ j) x) +
        (c n : ℂ) • partialCoord 0 (θ j) x =
        R x + (if j = 0 then 2 * (c (n + 1) : ℂ) + (c (n + 2) : ℂ)
          else (c (n + 1) : ℂ) + 2 * (c (n + 2) : ℂ))) (x : Fin (n + 1) → ℝ) (j : Fin 2) :
    let cc : ℕ → ℂ := fun k ↦ (c k : ℂ)
    let diag : ℂ := if j = 0 then 2 * cc (n + 1) + cc (n + 2) else cc (n + 1) + 2 * cc (n + 2)
    partialCoord ⟨n, Nat.lt_succ_self n⟩ u x j =
      -(∑ k ∈ Finset.Icc 1 (n - 1),
          cc k * partialCoord ⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ u x j) -
        cc n * partialCoord 0 u x j + σ * (Complex.I * R x) * u x j +
        σ * Complex.I * (diag * u x j) := by
  let f : (Fin (n + 1) → ℝ) → Fin 2 → ℂ := fun y ↦ fp (multiphaseArgs c y)
  have hf_diff : Differentiable ℝ f := hfp.comp (multiphaseArgsCLM c).differentiable
  have hu_diff : Differentiable ℝ u := fun y ↦ differentiableAt_pi.mpr fun j' ↦ by
    rw [show (fun z ↦ u z j') = fun z ↦ f z j' * Complex.exp (σ * Complex.I * θ j' z) from
      funext fun z ↦ hu z j']
    exact (differentiableAt_pi.mp (hf_diff y) j').mul ((hθ j' y).const_mul (σ * Complex.I)).cexp
  have hf_char : fderiv ℝ f x (charVec c) = 0 := by
    have hfd : HasFDerivAt (fun z ↦ fp (multiphaseArgsCLM c z))
        ((fderiv ℝ fp (multiphaseArgs c x)).comp (multiphaseArgsCLM c)) x :=
      (hfp (multiphaseArgs c x)).hasFDerivAt.comp x (multiphaseArgsCLM c).hasFDerivAt
    change fderiv ℝ (fun z ↦ fp (multiphaseArgsCLM c z)) x (charVec c) = 0
    rw [hfd.fderiv]; change fderiv ℝ fp (multiphaseArgs c x) (multiphaseArgs c (charVec c)) = 0
    rw [multiphaseArgs_charVec, map_zero]
  have hu_partial : ∀ m : Fin (n + 1),
      partialCoord m u x j =
        partialCoord m f x j * Complex.exp (σ * Complex.I * θ j x) +
          (σ * Complex.I * u x j) * partialCoord m (θ j) x := fun m ↦ by
    rw [partialCoord_pi_apply (hu_diff x) m j, partialCoord_pi_apply (hf_diff x) m j,
      partialCoord_def, partialCoord_def, partialCoord_def]
    have hxupd : Function.update x m (x m) = x := Function.update_eq_self m x
    have hslice : ∀ {g : (Fin (n + 1) → ℝ) → ℂ}, DifferentiableAt ℝ g x →
        HasDerivAt (fun s ↦ g (Function.update x m s))
          (deriv (fun s ↦ g (Function.update x m s)) (x m)) (x m) := fun {g} hg ↦
      ((hxupd ▸ hg).hasFDerivAt.comp_hasDerivAt (x m)
        (hasDerivAt_update x m (x m))).differentiableAt.hasDerivAt
    have hf_sl := hslice (differentiableAt_pi.mp (hf_diff x) j)
    have hexp_sl := ((hslice (hθ j x)).const_mul (σ * Complex.I)).cexp
    have hderiv := (hf_sl.mul hexp_sl).deriv
    change deriv (fun s ↦ f (Function.update x m s) j *
      Complex.exp (σ * Complex.I * θ j (Function.update x m s))) (x m) = _ at hderiv
    rw [show (fun s ↦ u (Function.update x m s) j) = _ from funext fun s ↦ hu _ j, hderiv]
    simp only [hxupd, hu x j, f]; ring
  have hf_tr := fderiv_charVec_eq_transport hn c (hf_diff x)
  rw [hf_char] at hf_tr
  have hfj := congr_fun hf_tr j
  have hθj := hθ_pde x j
  simp only [Pi.zero_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    Complex.real_smul, smul_eq_mul] at hfj hθj
  simp only [hu_partial]
  have hsum_split :
      ∑ k ∈ Finset.Icc 1 (n - 1),
        (c k : ℂ) * (partialCoord ⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ f x j *
          Complex.exp (σ * Complex.I * θ j x) + (σ * Complex.I * u x j) *
            partialCoord ⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ (θ j) x) =
      (∑ k ∈ Finset.Icc 1 (n - 1),
        (c k : ℂ) * partialCoord ⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ f x j) *
          Complex.exp (σ * Complex.I * θ j x) +
      (σ * Complex.I * u x j) * ∑ k ∈ Finset.Icc 1 (n - 1),
        (c k : ℂ) * partialCoord ⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ (θ j) x := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  rw [hsum_split]
  linear_combination Complex.exp (σ * Complex.I * θ j x) * hfj.symm + (σ * Complex.I * u x j) * hθj

/-- Forward multiphase phase-amplitude reduction: if `c : ℕ → ℝ` has diagonal `C_n`
(`c (n + 3) = 0`, `c (n + 4) = 0`), `p_j(x) = fp_j(multiphaseArgs c x) exp(i θ_j(x))`,
`q_j(x) = fq_j(multiphaseArgs c x) exp(-i θ_j(x))` with differentiable `fp, fq, θ`, and each
`θ_j` solves `(∂_{z_n} + ∑_{k=1}^{n-1} c_k ∂_{z_{n-k}} + c_n ∂_t) θ_j = R(x) + diag_j`, then
`(p, q)` satisfies the multiphase transport PDE. -/
theorem multiphase_ansatz_solves_transport {n : ℕ} (hn : n ≥ 1) (c : ℕ → ℝ)
    (hc3 : c (n + 3) = 0) (hc4 : c (n + 4) = 0)
    (fp fq : (Fin n → ℝ) → Fin 2 → ℂ) (θ : Fin 2 → (Fin (n + 1) → ℝ) → ℂ)
    (p q : (Fin (n + 1) → ℝ) → Fin 2 → ℂ) (R : (Fin (n + 1) → ℝ) → ℂ)
    (hfp : Differentiable ℝ fp) (hfq : Differentiable ℝ fq)
    (hθ : ∀ j : Fin 2, Differentiable ℝ (θ j))
    (hp : ∀ x j, p x j = fp (multiphaseArgs c x) j * Complex.exp (Complex.I * θ j x))
    (hq : ∀ x j, q x j = fq (multiphaseArgs c x) j * Complex.exp (-Complex.I * θ j x))
    (hθ_pde : ∀ x (j : Fin 2),
      partialCoord ⟨n, Nat.lt_succ_self n⟩ (θ j) x +
        (∑ k ∈ Finset.Icc 1 (n - 1),
          (c k : ℂ) • partialCoord ⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ (θ j) x) +
        (c n : ℂ) • partialCoord 0 (θ j) x =
        R x + (if j = 0 then 2 * (c (n + 1) : ℂ) + (c (n + 2) : ℂ)
          else (c (n + 1) : ℂ) + 2 * (c (n + 2) : ℂ))) :
    let cc : ℕ → ℂ := fun k ↦ (c k : ℂ)
    ∀ x,
      partialCoord ⟨n, Nat.lt_succ_self n⟩ p x =
        -(∑ k ∈ Finset.Icc 1 (n - 1),
            cc k • partialCoord ⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ p x) -
          cc n • partialCoord 0 p x + (Complex.I * R x) • p x +
          Complex.I • ((matrixCn n cc)ᵀ *ᵥ p x) ∧
      partialCoord ⟨n, Nat.lt_succ_self n⟩ q x =
        -(∑ k ∈ Finset.Icc 1 (n - 1),
            cc k • partialCoord ⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ q x) -
          cc n • partialCoord 0 q x - (Complex.I * R x) • q x -
          Complex.I • (matrixCn n cc *ᵥ q x) := by
  intro cc x; constructor
  · ext j
    have hpj := transport_of_phase_factor hn c 1 fp θ p R hfp hθ
      (fun y k ↦ by simpa only [one_mul] using hp y k) hθ_pde x j
    have hmat := (matrixCn_diag_mulVec n c hc3 hc4 (p x) j).1
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul]
    rw [hpj, hmat]; ring
  · ext j
    have hqj := transport_of_phase_factor hn c (-1) fq θ q R hfq hθ
      (fun y k ↦ by simpa only [neg_one_mul] using hq y k) hθ_pde x j
    have hmat := (matrixCn_diag_mulVec n c hc3 hc4 (q x) j).2
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [hqj, hmat]; ring

private lemma phase_factor_of_transport {n : ℕ} (hn : n ≥ 1) (c : ℕ → ℝ) (σ : ℂ)
    {u : (Fin (n + 1) → ℝ) → Fin 2 → ℂ} {R : (Fin (n + 1) → ℝ) → ℂ}
    (hu_diff : Differentiable ℝ u) (hR_cont : Continuous R) (x : Fin (n + 1) → ℝ) (j : Fin 2)
    (d : ℂ)
    (h_ode : ∀ s : ℝ,
      partialCoord ⟨n, Nat.lt_succ_self n⟩ u (Fin.snoc (multiphaseArgs c x) 0 + s • charVec c) j +
        (∑ k ∈ Finset.Icc 1 (n - 1),
          (c k : ℂ) * partialCoord ⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ u
            (Fin.snoc (multiphaseArgs c x) 0 + s • charVec c) j) +
        (c n : ℂ) * partialCoord 0 u (Fin.snoc (multiphaseArgs c x) 0 + s • charVec c) j =
        σ * Complex.I * (R (Fin.snoc (multiphaseArgs c x) 0 + s • charVec c) + d) *
          u (Fin.snoc (multiphaseArgs c x) 0 + s • charVec c) j) :
    let γ : ℝ → Fin (n + 1) → ℝ := fun s ↦ Fin.snoc (multiphaseArgs c x) 0 + s • charVec c
    u x j = u (Fin.snoc (multiphaseArgs c x) 0) j *
      Complex.exp (σ * Complex.I * ∫ s in (0 : ℝ)..(x ⟨n, Nat.lt_succ_self n⟩), (R (γ s) + d)) := by
  intro γ
  let g : ℝ → ℂ := fun τ ↦ R (γ τ) + d
  let Ij : ℝ → ℂ := fun s ↦ ∫ τ in (0 : ℝ)..s, g τ
  have hg_cont : Continuous g :=
    (hR_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).add continuous_const
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (charVec c) s := fun s ↦ by
    convert (hasDerivAt_const s (Fin.snoc (multiphaseArgs c x) 0)).add
      ((hasDerivAt_id' s).smul_const (charVec c)) using 1; simp
  have hIj_deriv : ∀ s : ℝ, HasDerivAt Ij (g s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
      (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s)) hg_cont.continuousAt
  have hu_γ_deriv : ∀ s : ℝ, HasDerivAt (fun τ ↦ u (γ τ) j) (σ * Complex.I * g s * u (γ s) j) s :=
    fun s ↦ by
      have hd1 := (hu_diff (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
      have hfd := congr_fun (fderiv_charVec_eq_transport hn c (hu_diff (γ s))) j
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Complex.real_smul] at hfd
      have hval : fderiv ℝ u (γ s) (charVec c) j = σ * Complex.I * g s * u (γ s) j :=
        hfd.trans (h_ode s)
      rw [← hval]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ)
        j).hasFDerivAt.comp_hasDerivAt s hd1
  let v : ℝ → ℂ := fun s ↦ u (γ s) j * Complex.exp (-σ * Complex.I * Ij s)
  have hv_deriv : ∀ s : ℝ, HasDerivAt v 0 s := fun s ↦ by
    convert (hu_γ_deriv s).mul ((hIj_deriv s).const_mul (-σ * Complex.I)).cexp using 1; ring
  have hv_const := is_const_of_deriv_eq_zero (fun s ↦ (hv_deriv s).differentiableAt)
    (fun s ↦ (hv_deriv s).deriv) (x ⟨n, Nat.lt_succ_self n⟩) 0
  have hγ0 : γ 0 = Fin.snoc (multiphaseArgs c x) 0 := by simp [γ]
  have hγx : γ (x ⟨n, Nat.lt_succ_self n⟩) = x := (eq_snoc_multiphaseArgs_add_charVec c x).symm
  have hv_eq : u x j * Complex.exp (-σ * Complex.I * Ij (x ⟨n, Nat.lt_succ_self n⟩)) =
      u (Fin.snoc (multiphaseArgs c x) 0) j := by simpa [v, hγx, hγ0, Ij] using hv_const
  calc
    u x j = (u x j * Complex.exp (-σ * Complex.I * Ij (x ⟨n, Nat.lt_succ_self n⟩))) *
        Complex.exp (σ * Complex.I * Ij (x ⟨n, Nat.lt_succ_self n⟩)) := by
      rw [mul_assoc, ← Complex.exp_add]; simp
    _ = u (Fin.snoc (multiphaseArgs c x) 0) j *
        Complex.exp (σ * Complex.I * Ij (x ⟨n, Nat.lt_succ_self n⟩)) := by rw [hv_eq]

/-- Converse multiphase phase-amplitude representation: every `C^1` solution `(p, q)` of the
multiphase linear transport PDE with real speeds `c`, diagonal `C_n` (`c (n + 3) = c (n + 4) = 0`),
and continuous `R` factors globally as `n`-phase `C^1` functions `(fp, fq)` evaluated at
`multiphaseArgs c x` times explicit continuous characteristic-integral phase exponentials
`exp(±i θ_j(x))`. -/
theorem multiphase_representation_of_transport {n : ℕ} (hn : n ≥ 1) (c : ℕ → ℝ)
    (hc3 : c (n + 3) = 0) (hc4 : c (n + 4) = 0)
    {p q : (Fin (n + 1) → ℝ) → Fin 2 → ℂ} {R : (Fin (n + 1) → ℝ) → ℂ}
    (hp_cd : ContDiff ℝ 1 p) (hq_cd : ContDiff ℝ 1 q) (hR_cont : Continuous R)
    (hp_pde : ∀ x,
      let cc : ℕ → ℂ := fun k ↦ (c k : ℂ)
      partialCoord ⟨n, Nat.lt_succ_self n⟩ p x =
        -(∑ k ∈ Finset.Icc 1 (n - 1),
            cc k • partialCoord ⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ p x) -
          cc n • partialCoord 0 p x + (Complex.I * R x) • p x +
          Complex.I • ((matrixCn n cc)ᵀ *ᵥ p x))
    (hq_pde : ∀ x,
      let cc : ℕ → ℂ := fun k ↦ (c k : ℂ)
      partialCoord ⟨n, Nat.lt_succ_self n⟩ q x =
        -(∑ k ∈ Finset.Icc 1 (n - 1),
            cc k • partialCoord ⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ q x) -
          cc n • partialCoord 0 q x - (Complex.I * R x) • q x -
          Complex.I • (matrixCn n cc *ᵥ q x)) :
    ∃ (fp fq : (Fin n → ℝ) → Fin 2 → ℂ) (θ₀ θ₁ : (Fin (n + 1) → ℝ) → ℂ),
      ContDiff ℝ 1 fp ∧
      ContDiff ℝ 1 fq ∧
      Continuous θ₀ ∧
      Continuous θ₁ ∧
      (∀ x,
        HasDerivAt (fun s : ℝ ↦ θ₀ (x + s • Fin.snoc (fun j : Fin n ↦ c (n - j.1)) 1))
          (R x + (2 * (c (n + 1) : ℂ) + (c (n + 2) : ℂ))) 0 ∧
        HasDerivAt (fun s : ℝ ↦ θ₁ (x + s • Fin.snoc (fun j : Fin n ↦ c (n - j.1)) 1))
          (R x + ((c (n + 1) : ℂ) + 2 * (c (n + 2) : ℂ))) 0) ∧
      (∀ x j, p x j = fp (multiphaseArgs c x) j *
        Complex.exp (Complex.I * (if j = 0 then θ₀ x else θ₁ x))) ∧
      (∀ x j, q x j = fq (multiphaseArgs c x) j *
        Complex.exp (-Complex.I * (if j = 0 then θ₀ x else θ₁ x))) := by
  let fp : (Fin n → ℝ) → Fin 2 → ℂ := fun u ↦ p (Fin.snoc u 0)
  let fq : (Fin n → ℝ) → Fin 2 → ℂ := fun u ↦ q (Fin.snoc u 0)
  let diag0 : ℂ := 2 * (c (n + 1) : ℂ) + (c (n + 2) : ℂ)
  let diag1 : ℂ := (c (n + 1) : ℂ) + 2 * (c (n + 2) : ℂ)
  let θ₀ : (Fin (n + 1) → ℝ) → ℂ := fun x ↦
    ∫ s in (0 : ℝ)..(x ⟨n, Nat.lt_succ_self n⟩),
      (R (Fin.snoc (multiphaseArgs c x) 0 + s • charVec c) + diag0)
  let θ₁ : (Fin (n + 1) → ℝ) → ℂ := fun x ↦
    ∫ s in (0 : ℝ)..(x ⟨n, Nat.lt_succ_self n⟩),
      (R (Fin.snoc (multiphaseArgs c x) 0 + s • charVec c) + diag1)
  have hθ_cont : ∀ d : ℂ, Continuous (fun x : Fin (n + 1) → ℝ ↦
      ∫ s in (0 : ℝ)..(x ⟨n, Nat.lt_succ_self n⟩),
        (R (Fin.snoc (multiphaseArgs c x) 0 + s • charVec c) + d)) := fun d ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      ((hR_cont.comp (((snocZeroCLM n).continuous.comp ((multiphaseArgsCLM c).continuous.comp
        continuous_fst)).add (continuous_snd.smul continuous_const))).add continuous_const)
      (continuous_apply (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)))
  have hθ_char_deriv : ∀ (d : ℂ) (x : Fin (n + 1) → ℝ),
      HasDerivAt (fun s : ℝ ↦
        ∫ τ in (0 : ℝ)..((x + s • charVec c : Fin (n + 1) → ℝ) ⟨n, Nat.lt_succ_self n⟩),
          (R (Fin.snoc (multiphaseArgs c (x + s • charVec c)) 0 + τ • charVec c) + d))
        (R x + d) 0 := fun d x ↦ by
    let g : ℝ → ℂ := fun τ ↦ R (Fin.snoc (multiphaseArgs c x) 0 + τ • charVec c) + d
    have hg_cont : Continuous g :=
      (hR_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).add
        continuous_const
    rw [show (fun s : ℝ ↦
        ∫ τ in (0 : ℝ)..((x + s • charVec c : Fin (n + 1) → ℝ) ⟨n, Nat.lt_succ_self n⟩),
          (R (Fin.snoc (multiphaseArgs c (x + s • charVec c)) 0 + τ • charVec c) + d)) =
        fun s ↦ ∫ τ in (0 : ℝ)..(x ⟨n, Nat.lt_succ_self n⟩ + s), g τ from funext fun s ↦ by
      simp_rw [multiphaseArgs_add_smul_charVec]; congr 1
      simp [charVec, Pi.add_apply, Pi.smul_apply]]
    have hftc : HasDerivAt (fun u ↦ ∫ τ in (0 : ℝ)..u, g τ)
        (g (x ⟨n, Nat.lt_succ_self n⟩ + 0)) (x ⟨n, Nat.lt_succ_self n⟩ + 0) := by
      simpa only [add_zero] using intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 (x ⟨n, Nat.lt_succ_self n⟩))
        (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds (x ⟨n, Nat.lt_succ_self n⟩)))
        hg_cont.continuousAt
    have hlin : HasDerivAt (fun s : ℝ ↦ x ⟨n, Nat.lt_succ_self n⟩ + s) 1 0 := by
      convert (hasDerivAt_const (0 : ℝ) (x ⟨n, Nat.lt_succ_self n⟩)).add (hasDerivAt_id' 0) using 1
      norm_num
    have hpt0 : g (x ⟨n, Nat.lt_succ_self n⟩ + 0) = R x + d := by
      simp only [add_zero, g, ← eq_snoc_multiphaseArgs_add_charVec c x]
    convert hftc.scomp 0 hlin using 1
    · rfl
    · simp only [one_smul, hpt0]
  refine ⟨fp, fq, θ₀, θ₁, hp_cd.comp (snocZeroCLM n).contDiff, hq_cd.comp (snocZeroCLM n).contDiff,
    hθ_cont diag0, hθ_cont diag1, fun x ↦ ?_, fun x j ↦ ?_, fun x j ↦ ?_⟩
  · rw [← charVec_eq_snoc c]; exact ⟨hθ_char_deriv diag0 x, hθ_char_deriv diag1 x⟩
  · have hp_fact := phase_factor_of_transport hn c 1 (hp_cd.differentiable one_ne_zero) hR_cont x j
      (if j = 0 then diag0 else diag1) fun s ↦ by
      let γs := Fin.snoc (multiphaseArgs c x) 0 + s • charVec c
      have hpj := congr_fun (hp_pde γs) j
      have hmat := (matrixCn_diag_mulVec n c hc3 hc4 (p γs) j).1
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hpj
      rw [hpj, hmat]; dsimp only [γs, diag0, diag1]; split_ifs <;> ring
    split_ifs with hj <;> simpa only [one_mul, hj, ↓reduceIte, θ₀, θ₁] using hp_fact
  · have hq_fact := phase_factor_of_transport hn c (-1)
      (hq_cd.differentiable one_ne_zero) hR_cont x j
      (if j = 0 then diag0 else diag1) fun s ↦ by
      let γs := Fin.snoc (multiphaseArgs c x) 0 + s • charVec c
      have hqj := congr_fun (hq_pde γs) j
      have hmat := (matrixCn_diag_mulVec n c hc3 hc4 (q γs) j).2
      simp only [Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hqj
      rw [hqj, hmat]; dsimp only [γs, diag0, diag1]; split_ifs <;> ring
    split_ifs with hj <;> simpa only [neg_one_mul, hj, ↓reduceIte, θ₀, θ₁] using hq_fact

end Papers.arxiv_2211_12895
