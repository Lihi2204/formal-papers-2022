module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Siddhartha Jain, "Communication
   Complexity of Collision", arXiv:2208.00029, https://arxiv.org/abs/2208.00029. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00029.Defs
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Computability.Communication.Amplification
import CslibFrontier.Computability.Communication.Discrepancy
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Probability.PMF
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sherstov's `Ver`-lifting dual polynomial and randomized lifting theorem

This module proves the first half of Sherstov's generalized pattern-matrix lifting theorem for the
2-bit versatile gadget `Ver : ℤ/4ℤ × ℤ/4ℤ → {0, 1}` (Sherstov 2011, Section 12; used in Lemma 7 of
`collision.tex:265-270`) unconditionally under standard Lean axioms:

1. **LP duality for partial approximate degree (`exists_dual_poly_of_le_partialApproxDegree`)**:
   via `Matrix.not_exists_mulVec_le_iff` (Farkas' lemma), any partial Boolean function
   `f : (ι → Bool) → Option Bool` with `1 ≤ d ≤ partialApproxDegree (1 / 3) f` admits a dual
   polynomial `ψ : (ι → Bool) → ℝ` with `‖ψ‖₁ = 1`, orthogonal to all characters `χ_S` of degree
   `< d`, and achieving strict correlation `> 1 / 3` against every bounded function agreeing within
   `2 / 3` on promise inputs.
2. **Exact spectral norm bound for the `Ver`-lifted dual matrix (`verDualMatrix_l2_opNorm_sq_le`)**:
   using the exact rational 4×4 orthogonal diagonalization of `Vᵀ V / 8` and `Jᵀ J / 16` on `ℤ/4ℤ`,
   the lifted matrix `Ψ(x, y) := 8^(-|ι|) ψ(Ver^ι(x, y))` satisfies
   `(‖Ψ‖₂ * 4^|ι|)² * 2^d ≤ 1`.
3. **Randomized `Ver`-lifting (`sherstov_ver_randomized_lifting`)**: combining the spectral
   discrepancy bound with `Protocol.toRectanglePartition` and majority amplification yields
   `partialApproxDegree (1 / 3) f ≤ 64 * R_{1/3}(f ∘ Ver) + 3`.

## Main results

* `Papers.arxiv_2208_00029.sherstov_ver_randomized_lifting`: randomized `Ver`-lifting theorem.
-/

public section

namespace Papers.arxiv_2208_00029

open Cslib Cslib.Communication Cslib.Probability Finset Matrix
open scoped Matrix.Norms.L2Operator

/-! ### Part 1: Farkas LP dual polynomial for `partialApproxDegree` -/

private theorem chi_mem_lowDegree {ι : Type*} (S : Finset ι) :
    BitString.chi ℝ S ∈ BitString.lowDegree ℝ ι S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h : BitString.chi ℝ (∅ : Finset ι) = 1 := funext fun x => by simp [BitString.chi]
    rw [h]
    exact BitString.one_mem_lowDegree 0
  | @insert a S ha ih =>
    have hmul : BitString.chi ℝ (insert a S) =
        (fun x : ι → Bool => 1 - 2 * BitString.bitVal ℝ (x a)) * BitString.chi ℝ S := by
      funext x
      simp only [Pi.mul_apply, BitString.chi, Finset.prod_insert ha]
      congr 1
      cases x a
      · simp [BitString.bitVal]
      · simp [BitString.bitVal]; norm_num
    rw [hmul, Finset.card_insert_of_notMem ha, add_comm]
    have hlin : (fun x : ι → Bool => 1 - 2 * BitString.bitVal ℝ (x a)) ∈
        BitString.lowDegree ℝ ι 1 := by
      have h1 : (fun _ : ι → Bool => (1 : ℝ)) ∈ BitString.lowDegree ℝ ι 1 :=
        BitString.const_mem_lowDegree 1 1
      have h2 : (fun x : ι → Bool => (2 : ℝ) * BitString.bitVal ℝ (x a)) ∈
          BitString.lowDegree ℝ ι 1 := by
        simpa [Pi.smul_def, smul_eq_mul] using
          Submodule.smul_mem _ (2 : ℝ) (BitString.bitVal_mem_lowDegree (R := ℝ) a)
      simpa [Pi.sub_def] using Submodule.sub_mem _ h1 h2
    exact BitString.mul_mem_lowDegree hlin ih

/-- Dual polynomial characterization for `partialApproxDegree (1 / 3) f`: if `1 ≤ d` and
`d ≤ partialApproxDegree (1 / 3) f`, there exists `ψ : (ι → Bool) → ℝ` with unit `ℓ¹` norm,
vanishing Fourier coefficients of degree `< d`, and strict correlation against any bounded real
function agreeing within `2 / 3` on promise inputs. -/
theorem exists_dual_poly_of_le_partialApproxDegree {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Option Bool} {d : ℕ} (hd1 : 1 ≤ d)
    (hd : d ≤ partialApproxDegree (1 / 3) f) :
    ∃ ψ : (ι → Bool) → ℝ,
      (∑ z : ι → Bool, |ψ z| = 1) ∧
      (∀ S : Finset ι, S.card < d → BitString.fourierCoeff ψ S = 0) ∧
      (∀ g : (ι → Bool) → ℝ,
        (∀ z, |g z| ≤ 1) →
        (∀ z b, f z = some b → (2 : ℝ) / 3 ≤ BitString.signVal b * g z) →
        (1 : ℝ) / 3 < ∑ z : ι → Bool, ψ z * g z) := by
  let target : (ι → Bool) → ℝ := fun z =>
    match f z with
    | some b => BitString.signVal b
    | none => 0
  let tol : (ι → Bool) → ℝ := fun z =>
    match f z with
    | some _ => 2 / 3
    | none => 5 / 3
  let Col := {S : Finset ι // S.card < d}
  let Row := (ι → Bool) × Bool
  let A : Matrix Row Col ℝ := fun r S =>
    if r.2 = false then BitString.chi ℝ S.1 r.1 else -BitString.chi ℝ S.1 r.1
  let b : Row → ℝ := fun r =>
    if r.2 = false then target r.1 + tol r.1 else -target r.1 + tol r.1
  have hinfeas : ¬∃ c : Col → ℝ, A *ᵥ c ≤ b := by
    rintro ⟨c, hc⟩
    let q : (ι → Bool) → ℝ := fun z => ∑ S : Col, c S * BitString.chi ℝ S.1 z
    let p : (ι → Bool) → ℝ := fun z => (1 - q z) / 2
    have hq_mem : q ∈ BitString.lowDegree ℝ ι (d - 1) := by
      have hq_eq : q = ∑ S : Col, c S • BitString.chi ℝ S.1 := by
        funext z
        simp [q, Finset.sum_apply, smul_eq_mul]
      rw [hq_eq]
      refine Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ ?_
      exact BitString.lowDegree_mono (by omega : S.1.card ≤ d - 1) (chi_mem_lowDegree S.1)
    have hp_mem : p ∈ BitString.lowDegree ℝ ι (d - 1) := by
      have hp_eq : p = (1 / 2 : ℝ) • ((fun _ => (1 : ℝ)) - q) := by
        funext z; simp [p]; ring
      rw [hp_eq]
      exact Submodule.smul_mem _ _
        (Submodule.sub_mem _ (BitString.const_mem_lowDegree (d - 1) 1) hq_mem)
    have hq_bound : ∀ z, |q z - target z| ≤ tol z := by
      intro z
      have hpos := hc (z, false)
      have hneg := hc (z, true)
      have h1 : (A *ᵥ c) (z, false) = q z := by
        simp only [Matrix.mulVec, dotProduct, A, ↓reduceIte, q]
        refine Finset.sum_congr rfl fun S _ => mul_comm _ _
      have h2 : (A *ᵥ c) (z, true) = -q z := by
        simp only [Matrix.mulVec, dotProduct, A, Bool.true_eq_false, ↓reduceIte, q]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun S _ => by ring
      simp only [h1, h2, b, ↓reduceIte, Bool.true_eq_false] at hpos hneg
      rw [abs_le]
      constructor <;> linarith
    have happrox : IsPartialApprox (1 / 3) f p := by
      refine ⟨fun z b0 hfz => ?_, fun z hfz => ?_⟩
      · have hbz := hq_bound z
        simp only [target, tol, hfz] at hbz
        have hrel : p z - BitString.bitVal ℝ b0 = -(q z - BitString.signVal b0) / 2 := by
          cases b0
          · simp [p, BitString.bitVal, BitString.signVal]
          · simp [p, BitString.bitVal, BitString.signVal]; ring
        rw [hrel, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        push_cast
        linarith
      · have hbz := hq_bound z
        simp only [target, tol, hfz, sub_zero] at hbz
        have habs : |q z| ≤ 5 / 3 := hbz
        rw [abs_le] at habs ⊢
        simp only [p]
        push_cast
        constructor <;> linarith
    have hle : partialApproxDegree (1 / 3) f ≤ d - 1 :=
      Nat.sInf_le ⟨p, hp_mem, happrox⟩
    omega
  obtain ⟨y, hy0, hyA, hyb⟩ := (Matrix.not_exists_mulVec_le_iff A b).mp hinfeas
  let ψ₀ : (ι → Bool) → ℝ := fun z => y (z, true) - y (z, false)
  have horth₀ : ∀ S : Finset ι, S.card < d → ∑ z : ι → Bool, ψ₀ z * BitString.chi ℝ S z = 0 := by
    intro S hS
    have h0 : ∑ x : (ι → Bool) × Bool, y x * A x ⟨S, hS⟩ = 0 := congrFun hyA ⟨S, hS⟩
    rw [Fintype.sum_prod_type] at h0
    simp only [Fintype.sum_bool, A, Bool.true_eq_false, ↓reduceIte] at h0
    have heq : ∑ z : ι → Bool, ψ₀ z * BitString.chi ℝ S z =
        -(∑ z : ι → Bool, (y (z, true) * -BitString.chi ℝ S z +
          y (z, false) * BitString.chi ℝ S z)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => by simp only [ψ₀]; ring
    rw [heq, h0, neg_zero]
  have hcorr₀ : ∑ z : ι → Bool, |ψ₀ z| * tol z < ∑ z : ι → Bool, ψ₀ z * target z := by
    have hyb' : ∑ x : (ι → Bool) × Bool, y x * b x < 0 := hyb
    rw [Fintype.sum_prod_type] at hyb'
    simp only [Fintype.sum_bool, b, Bool.true_eq_false, ↓reduceIte] at hyb'
    have hle : ∑ z : ι → Bool, (|ψ₀ z| * tol z - ψ₀ z * target z) ≤
        ∑ z : ι → Bool, (y (z, true) * (-target z + tol z) +
          y (z, false) * (target z + tol z)) := by
      refine Finset.sum_le_sum fun z _ => ?_
      have hyt : 0 ≤ y (z, true) := hy0 (z, true)
      have hyf : 0 ≤ y (z, false) := hy0 (z, false)
      have htol : 0 ≤ tol z := by dsimp only [tol]; cases f z <;> norm_num
      have habs : |ψ₀ z| ≤ y (z, true) + y (z, false) := by
        simp only [ψ₀]
        rw [abs_le]
        constructor <;> linarith
      have hmul : |ψ₀ z| * tol z ≤ (y (z, true) + y (z, false)) * tol z :=
        mul_le_mul_of_nonneg_right habs htol
      simp only [ψ₀] at hmul ⊢
      linarith
    have hneg : ∑ z : ι → Bool, (|ψ₀ z| * tol z - ψ₀ z * target z) < 0 := lt_of_le_of_lt hle hyb'
    rw [Finset.sum_sub_distrib] at hneg
    linarith
  have hL1_pos : 0 < ∑ z : ι → Bool, |ψ₀ z| := by
    by_contra hle
    push Not at hle
    have hzero : ∀ z, ψ₀ z = 0 := by
      have hnonneg : ∀ z ∈ (Finset.univ : Finset (ι → Bool)), 0 ≤ |ψ₀ z| := fun _ _ => abs_nonneg _
      have hsum0 : ∑ z : ι → Bool, |ψ₀ z| = 0 :=
        le_antisymm hle (Finset.sum_nonneg hnonneg)
      intro z
      exact abs_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 z (Finset.mem_univ _))
    simp only [hzero, abs_zero, zero_mul, Finset.sum_const_zero, lt_self_iff_false] at hcorr₀
  let L := ∑ z : ι → Bool, |ψ₀ z|
  let ψ : (ι → Bool) → ℝ := fun z => ψ₀ z / L
  refine ⟨ψ, ?_, ?_, ?_⟩
  · simp only [ψ, abs_div, L, abs_of_pos hL1_pos, ← Finset.sum_div]
    exact div_self hL1_pos.ne'
  · intro S hS
    simp only [BitString.fourierCoeff, Finset.expect_univ, ψ]
    have hsum : ∑ z : ι → Bool, ψ₀ z / L * BitString.chi ℝ S z =
        (∑ z : ι → Bool, ψ₀ z * BitString.chi ℝ S z) / L := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [hsum, horth₀ S hS, zero_div, smul_zero]
  · intro g hg1 hgprom
    have hcorr : ∑ z : ι → Bool, |ψ z| * tol z < ∑ z : ι → Bool, ψ z * target z := by
      have h1 : ∑ z : ι → Bool, |ψ z| * tol z = (∑ z : ι → Bool, |ψ₀ z| * tol z) / L := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [ψ, abs_div, L, abs_of_pos hL1_pos]; ring
      have h2 : ∑ z : ι → Bool, ψ z * target z = (∑ z : ι → Bool, ψ₀ z * target z) / L := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun z _ => by simp only [ψ]; ring
      rw [h1, h2]
      exact div_lt_div_of_pos_right hcorr₀ hL1_pos
    have hstep : ∀ z : ι → Bool,
        ψ z * target z - |ψ z| * tol z + (1 / 3 : ℝ) * |ψ z| ≤ ψ z * g z := by
      intro z
      cases hfz : f z with
      | some b0 =>
        have hpr := hgprom z b0 hfz
        have h1 := hg1 z
        have hdiff : |g z - BitString.signVal b0| ≤ 1 / 3 := by
          rw [abs_le] at h1 ⊢
          cases b0 <;> simp [BitString.signVal] at hpr ⊢ <;> constructor <;> linarith
        have hmul : |ψ z * (g z - BitString.signVal b0)| ≤ |ψ z| * (1 / 3) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
        have hneg := (abs_le.mp hmul).1
        simp only [target, tol, hfz]
        linarith
      | none =>
        have h1 := hg1 z
        have hmul : |ψ z * g z| ≤ |ψ z| := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (mul_one _)
        have hneg := (abs_le.mp hmul).1
        simp only [target, tol, hfz, mul_zero]
        linarith [abs_nonneg (ψ z)]
    have hsum_le : ∑ z : ι → Bool, (ψ z * target z - |ψ z| * tol z + (1 / 3 : ℝ) * |ψ z|) ≤
        ∑ z : ι → Bool, ψ z * g z := Finset.sum_le_sum fun z _ => hstep z
    have hsum_one : ∑ z : ι → Bool, |ψ z| = 1 := by
      simp only [ψ, abs_div, L, abs_of_pos hL1_pos, ← Finset.sum_div]
      exact div_self hL1_pos.ne'
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_one, mul_one]
      at hsum_le
    linarith

/-! ### Part 2: Exact spectral norm of the `Ver`-lifted dual matrix -/

/-- Sign matrix of `ver : ZMod 4 × ZMod 4 → Bool`. -/
private def verSignMat : Matrix (ZMod 4) (ZMod 4) ℝ :=
  fun x y => BitString.signVal (ver x y)

/-- All-ones `4 × 4` matrix on `ZMod 4`. -/
private def allOnesMat : Matrix (ZMod 4) (ZMod 4) ℝ :=
  fun _ _ => 1

/-- Integer sign matrix of `ver : ZMod 4 × ZMod 4 → Bool`. -/
private def verSignMatZ (x y : ZMod 4) : ℤ :=
  if ver x y then -1 else 1

/-- Integer `4 × 4` Walsh–Hadamard matrix (`2 * hadamard4`) on `ZMod 4`. -/
private def hadamard4Z (w y : ZMod 4) : ℤ :=
  if w = 0 then 1
  else if w = 1 then if y = 0 ∨ y = 1 then 1 else -1
  else if w = 2 then if y = 0 ∨ y = 3 then 1 else -1
  else if y = 0 ∨ y = 2 then 1 else -1

/-- Real `4 × 4` Walsh–Hadamard orthogonal matrix on `ZMod 4`. -/
private noncomputable def hadamard4 : Matrix (ZMod 4) (ZMod 4) ℝ :=
  fun w y => (hadamard4Z w y : ℝ) / 2

private theorem verSignMat_eq_cast (x y : ZMod 4) :
    verSignMat x y = (verSignMatZ x y : ℝ) := by
  simp only [verSignMat, verSignMatZ, BitString.signVal]
  cases ver x y <;> norm_num

private theorem sum_zmod4 {α : Type*} [AddCommMonoid α] (f : ZMod 4 → α) :
    ∑ x : ZMod 4, f x = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ac_rfl

private theorem hadamard4_orth (y₁ y₂ : ZMod 4) :
    ∑ w : ZMod 4, hadamard4 w y₁ * hadamard4 w y₂ = if y₁ = y₂ then 1 else 0 := by
  have hz : hadamard4Z 0 y₁ * hadamard4Z 0 y₂ + hadamard4Z 1 y₁ * hadamard4Z 1 y₂ +
      hadamard4Z 2 y₁ * hadamard4Z 2 y₂ + hadamard4Z 3 y₁ * hadamard4Z 3 y₂ =
      if y₁ = y₂ then (4 : ℤ) else 0 := by
    revert y₁ y₂; decide
  have hr := congrArg (Int.cast (R := ℝ)) hz
  simp only [Int.cast_add, Int.cast_mul, apply_ite (Int.cast (R := ℝ)), Int.cast_ofNat,
    Int.cast_zero] at hr
  rw [sum_zmod4]
  simp only [hadamard4]
  split_ifs at hr ⊢ <;> linarith

private theorem verSignMat_orth_allOnes (y₁ y₂ : ZMod 4) :
    ∑ x : ZMod 4, verSignMat x y₁ * allOnesMat x y₂ = 0 := by
  have hz : verSignMatZ 0 y₁ + verSignMatZ 1 y₁ + verSignMatZ 2 y₁ + verSignMatZ 3 y₁ = 0 := by
    revert y₁; decide
  have hr := congrArg (Int.cast (R := ℝ)) hz
  simp only [Int.cast_add, Int.cast_zero] at hr
  rw [sum_zmod4]
  simp only [verSignMat_eq_cast, allOnesMat, mul_one]
  exact hr

private theorem verSignMat_gram (y₁ y₂ : ZMod 4) :
    ∑ x : ZMod 4, verSignMat x y₁ * verSignMat x y₂ =
      8 * (hadamard4 1 y₁ * hadamard4 1 y₂ + hadamard4 2 y₁ * hadamard4 2 y₂) := by
  have hz : verSignMatZ 0 y₁ * verSignMatZ 0 y₂ + verSignMatZ 1 y₁ * verSignMatZ 1 y₂ +
      verSignMatZ 2 y₁ * verSignMatZ 2 y₂ + verSignMatZ 3 y₁ * verSignMatZ 3 y₂ =
      2 * (hadamard4Z 1 y₁ * hadamard4Z 1 y₂ + hadamard4Z 2 y₁ * hadamard4Z 2 y₂) := by
    revert y₁ y₂; decide
  have hr := congrArg (Int.cast (R := ℝ)) hz
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] at hr
  rw [sum_zmod4]
  simp only [verSignMat_eq_cast, hadamard4]
  linarith

private theorem allOnesMat_gram (y₁ y₂ : ZMod 4) :
    ∑ x : ZMod 4, allOnesMat x y₁ * allOnesMat x y₂ =
      16 * (hadamard4 0 y₁ * hadamard4 0 y₂) := by
  simp [allOnesMat, hadamard4, hadamard4Z]
  norm_num

/-- Each fiber of `ver : ZMod 4 × ZMod 4 → Bool` has size `8`. -/
private theorem ver_fiber_card (b : Bool) :
    (Finset.univ.filter fun p : ZMod 4 × ZMod 4 => ver p.1 p.2 = b).card = 8 := by
  cases b <;> decide

/-- Coordinatewise `Ver` gadget on `ι`-tuples. -/
@[expose] def verVec {ι : Type*} (x y : ι → ZMod 4) : ι → Bool :=
  fun i => ver (x i) (y i)

/-- The `Ver`-lifted dual matrix `Ψ(x, y) := 8^(-|ι|) ψ(verVec x y)`. -/
@[expose] noncomputable def verDualMatrix {ι : Type*} [Fintype ι] (ψ : (ι → Bool) → ℝ) :
    Matrix (ι → ZMod 4) (ι → ZMod 4) ℝ :=
  fun x y => ((8 : ℝ) ^ Fintype.card ι)⁻¹ * ψ (verVec x y)

/-- Entrywise evaluation of `verDualMatrix`. -/
theorem verDualMatrix_apply {ι : Type*} [Fintype ι] (ψ : (ι → Bool) → ℝ) (x y : ι → ZMod 4) :
    verDualMatrix ψ x y = ((8 : ℝ) ^ Fintype.card ι)⁻¹ * ψ (verVec x y) :=
  rfl

/-- Summing any function of `verVec x y` over `(x, y)` scales by `8 ^ |ι|`. -/
theorem sum_verVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → ℝ) :
    ∑ x : ι → ZMod 4, ∑ y : ι → ZMod 4, g (verVec x y) =
      (8 : ℝ) ^ Fintype.card ι * ∑ z : ι → Bool, g z := by
  let e : (ι → ZMod 4 × ZMod 4) ≃ (ι → ZMod 4) × (ι → ZMod 4) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (ι → ZMod 4 × ZMod 4)))
    (t := (Finset.univ : Finset (ι → Bool)))
    (g := fun f i => ver (f i).1 (f i).2)
    (f := fun f => g (verVec (e f).1 (e f).2))
    (fun _ _ => Finset.mem_univ _)
  rw [← hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hconst : ∀ f ∈ Finset.univ.filter (fun f : ι → ZMod 4 × ZMod 4 =>
      (fun i => ver (f i).1 (f i).2) = z), g (verVec (e f).1 (e f).2) = g z := by
    intro f hf
    have hfz := (Finset.mem_filter.mp hf).2
    exact congrArg g hfz
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hpi : (Finset.univ.filter fun f : ι → ZMod 4 × ZMod 4 =>
      (fun i => ver (f i).1 (f i).2) = z) =
      Fintype.piFinset fun i : ι =>
        Finset.univ.filter fun p : ZMod 4 × ZMod 4 => ver p.1 p.2 = z i := by
    ext f
    simp [Fintype.mem_piFinset, funext_iff]
  rw [hpi, Fintype.card_piFinset]
  simp_rw [ver_fiber_card]
  simp

/-- Exact Euclidean operator-norm bound for the `Ver`-lifted dual matrix:
if `∑ z, |ψ z| = 1` and `ψ` has no Fourier weight below degree `d`, then
`(‖verDualMatrix ψ‖₂ * 4 ^ |ι|) ^ 2 * 2 ^ d ≤ 1`. -/
theorem verDualMatrix_l2_opNorm_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : (ι → Bool) → ℝ} {d : ℕ}
    (hnorm : ∑ z : ι → Bool, |ψ z| = 1)
    (horth : ∀ S : Finset ι, S.card < d → BitString.fourierCoeff ψ S = 0) :
    (‖verDualMatrix ψ‖ * (4 : ℝ) ^ Fintype.card ι) ^ 2 * (2 : ℝ) ^ d ≤ 1 := by
  let M := Fintype.card ι
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ M := by positivity
  have h2dpos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hquad : ∀ u : (ι → ZMod 4) → ℝ,
      ∑ x : ι → ZMod 4, (verDualMatrix ψ *ᵥ u) x ^ 2 ≤
        ((4 : ℝ) ^ (2 * M) * (2 : ℝ) ^ d)⁻¹ * ∑ y : ι → ZMod 4, u y ^ 2 := by
    intro u
    let T (S : Finset ι) : Matrix (ι → ZMod 4) (ι → ZMod 4) ℝ :=
      fun x y => ∏ i : ι, if i ∈ S then verSignMat (x i) (y i) else allOnesMat (x i) (y i)
    have hchi : ∀ S : Finset ι, ∀ x y : ι → ZMod 4,
        BitString.chi ℝ S (verVec x y) = T S x y := by
      intro S x y
      simp only [T, BitString.chi, verVec, verSignMat, allOnesMat]
      conv_rhs => rw [← Finset.prod_filter_mul_prod_filter_not (p := fun i => i ∈ S)]
      have h1 : Finset.univ.filter (fun i => i ∈ S) = S := by ext i; simp
      have h2 : ∏ i ∈ Finset.univ.filter (fun i => i ∉ S),
          (if i ∈ S then BitString.signVal (ver (x i) (y i)) else (1 : ℝ)) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      rw [h1, h2, mul_one]
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [hi, ↓reduceIte]
      cases ver (x i) (y i) <;> simp [BitString.signVal]
    have hmulVec : ∀ x : ι → ZMod 4,
        (verDualMatrix ψ *ᵥ u) x =
          ((8 : ℝ) ^ M)⁻¹ * ∑ S : Finset ι, BitString.fourierCoeff ψ S * (T S *ᵥ u) x := by
      intro x
      simp only [Matrix.mulVec, dotProduct, verDualMatrix]
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      congr 1
      have hexp : ∀ y : ι → ZMod 4,
          ψ (verVec x y) * u y =
            ∑ S : Finset ι, BitString.fourierCoeff ψ S * (T S x y * u y) := by
        intro y
        rw [← BitString.sum_fourierCoeff_mul_chi ψ (verVec x y), Finset.sum_mul]
        refine Finset.sum_congr rfl fun S _ => by rw [hchi S x y, mul_assoc]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => by rw [← Finset.mul_sum]
    have hcross : ∀ S₁ S₂ : Finset ι, S₁ ≠ S₂ →
        ∑ x : ι → ZMod 4, (T S₁ *ᵥ u) x * (T S₂ *ᵥ u) x = 0 := by
      intro S₁ S₂ hne
      have hdiff : ∃ i₀ : ι, (i₀ ∈ S₁ ∧ i₀ ∉ S₂) ∨ (i₀ ∉ S₁ ∧ i₀ ∈ S₂) := by
        by_contra hall
        push Not at hall
        apply hne
        ext i
        have hi := hall i
        tauto
      have hexpand : ∑ x : ι → ZMod 4, (T S₁ *ᵥ u) x * (T S₂ *ᵥ u) x =
          ∑ y₁ : ι → ZMod 4, ∑ y₂ : ι → ZMod 4, u y₁ * u y₂ *
            ∏ i : ι, ∑ xi : ZMod 4,
              (if i ∈ S₁ then verSignMat xi (y₁ i) else allOnesMat xi (y₁ i)) *
              (if i ∈ S₂ then verSignMat xi (y₂ i) else allOnesMat xi (y₂ i)) := by
        have hstep : ∀ x : ι → ZMod 4,
            (T S₁ *ᵥ u) x * (T S₂ *ᵥ u) x =
              ∑ y₁ : ι → ZMod 4, ∑ y₂ : ι → ZMod 4, u y₁ * u y₂ * (T S₁ x y₁ * T S₂ x y₂) := by
          intro x
          simp only [Matrix.mulVec, dotProduct]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y₂ _ => by ring
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        simp only [T, ← Finset.prod_mul_distrib]
        exact (Fintype.prod_sum fun i xi =>
          (if i ∈ S₁ then verSignMat xi (y₁ i) else allOnesMat xi (y₁ i)) *
          (if i ∈ S₂ then verSignMat xi (y₂ i) else allOnesMat xi (y₂ i))).symm
      rw [hexpand]
      refine Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => ?_
      obtain ⟨i₀, hi₀⟩ := hdiff
      have h0 : ∑ xi : ZMod 4,
          (if i₀ ∈ S₁ then verSignMat xi (y₁ i₀) else allOnesMat xi (y₁ i₀)) *
          (if i₀ ∈ S₂ then verSignMat xi (y₂ i₀) else allOnesMat xi (y₂ i₀)) = 0 := by
        rcases hi₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [h1, h2, ↓reduceIte]
          exact verSignMat_orth_allOnes (y₁ i₀) (y₂ i₀)
        · simp only [h1, h2, ↓reduceIte]
          simpa [mul_comm] using verSignMat_orth_allOnes (y₂ i₀) (y₁ i₀)
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h0, mul_zero]
    let uhat : (ι → ZMod 4) → ℝ := fun w =>
      ∑ y : ι → ZMod 4, u y * ∏ i : ι, hadamard4 (w i) (y i)
    let Wset (S : Finset ι) : Finset (ι → ZMod 4) :=
      Finset.univ.filter fun w => ∀ i : ι, if i ∈ S then (w i = 1 ∨ w i = 2) else w i = 0
    have hdiag : ∀ S : Finset ι,
        ∑ x : ι → ZMod 4, (T S *ᵥ u) x ^ 2 =
          (8 : ℝ) ^ S.card * (16 : ℝ) ^ (M - S.card) * ∑ w ∈ Wset S, uhat w ^ 2 := by
      intro S
      have hexpand : ∑ x : ι → ZMod 4, (T S *ᵥ u) x ^ 2 =
          ∑ y₁ : ι → ZMod 4, ∑ y₂ : ι → ZMod 4, u y₁ * u y₂ *
            ∏ i : ι, ∑ xi : ZMod 4,
              (if i ∈ S then verSignMat xi (y₁ i) else allOnesMat xi (y₁ i)) *
              (if i ∈ S then verSignMat xi (y₂ i) else allOnesMat xi (y₂ i)) := by
        have hstep : ∀ x : ι → ZMod 4,
            (T S *ᵥ u) x ^ 2 =
              ∑ y₁ : ι → ZMod 4, ∑ y₂ : ι → ZMod 4, u y₁ * u y₂ * (T S x y₁ * T S x y₂) := by
          intro x
          rw [sq]
          simp only [Matrix.mulVec, dotProduct]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y₂ _ => by ring
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        simp only [T, ← Finset.prod_mul_distrib]
        exact (Fintype.prod_sum fun i xi =>
          (if i ∈ S then verSignMat xi (y₁ i) else allOnesMat xi (y₁ i)) *
          (if i ∈ S then verSignMat xi (y₂ i) else allOnesMat xi (y₂ i))).symm
      rw [hexpand]
      have hfactor : ∀ y₁ y₂ : ι → ZMod 4,
          ∏ i : ι, ∑ xi : ZMod 4,
            (if i ∈ S then verSignMat xi (y₁ i) else allOnesMat xi (y₁ i)) *
            (if i ∈ S then verSignMat xi (y₂ i) else allOnesMat xi (y₂ i)) =
          (8 : ℝ) ^ S.card * (16 : ℝ) ^ (M - S.card) *
            ∏ i : ι, ∑ wi ∈ (if i ∈ S then ({1, 2} : Finset (ZMod 4)) else {0}),
              hadamard4 wi (y₁ i) * hadamard4 wi (y₂ i) := by
        intro y₁ y₂
        have hcoord : ∀ i : ι,
            ∑ xi : ZMod 4,
              (if i ∈ S then verSignMat xi (y₁ i) else allOnesMat xi (y₁ i)) *
              (if i ∈ S then verSignMat xi (y₂ i) else allOnesMat xi (y₂ i)) =
            (if i ∈ S then (8 : ℝ) else 16) *
              ∑ wi ∈ (if i ∈ S then ({1, 2} : Finset (ZMod 4)) else {0}),
                hadamard4 wi (y₁ i) * hadamard4 wi (y₂ i) := by
          intro i
          by_cases hi : i ∈ S
          · simp only [hi, ↓reduceIte]
            rw [verSignMat_gram, Finset.sum_pair (by decide : (1 : ZMod 4) ≠ 2)]
          · simp only [hi, ↓reduceIte]
            rw [allOnesMat_gram, Finset.sum_singleton]
        simp_rw [hcoord, Finset.prod_mul_distrib]
        congr 1
        rw [← Finset.prod_filter_mul_prod_filter_not (p := fun i => i ∈ S)]
        have h1 : Finset.univ.filter (fun i => i ∈ S) = S := by ext i; simp
        have h2 : (Finset.univ.filter (fun i => i ∉ S)).card = M - S.card := by
          have hdisj : Disjoint (Finset.univ.filter fun i : ι => i ∈ S)
              (Finset.univ.filter fun i : ι => i ∉ S) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
          have hunion : (Finset.univ.filter fun i : ι => i ∈ S) ∪
              (Finset.univ.filter fun i : ι => i ∉ S) = Finset.univ := by
            ext i; simp [em]
          have hcard := congrArg Finset.card hunion
          rw [Finset.card_union_of_disjoint hdisj, h1, Finset.card_univ] at hcard
          omega
        have hp1 : ∏ i ∈ S, (if i ∈ S then (8 : ℝ) else 16) = (8 : ℝ) ^ S.card := by
          have hc : ∏ i ∈ S, (if i ∈ S then (8 : ℝ) else 16) = ∏ _i ∈ S, (8 : ℝ) :=
            Finset.prod_congr rfl fun i hi => by simp [hi]
          rw [hc, Finset.prod_const]
        have hp2 : ∏ i ∈ Finset.univ.filter (fun i => i ∉ S),
            (if i ∈ S then (8 : ℝ) else 16) = (16 : ℝ) ^ (M - S.card) := by
          have hc : ∏ i ∈ Finset.univ.filter (fun i => i ∉ S),
              (if i ∈ S then (8 : ℝ) else 16) =
              ∏ _i ∈ Finset.univ.filter (fun i => i ∉ S), (16 : ℝ) :=
            Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
          rw [hc, Finset.prod_const, h2]
        rw [h1, hp1, hp2]
      simp_rw [hfactor]
      have hpull :
          ∑ y₁ : ι → ZMod 4, ∑ y₂ : ι → ZMod 4,
            u y₁ * u y₂ * ((8 : ℝ) ^ S.card * (16 : ℝ) ^ (M - S.card) *
              ∏ i : ι, ∑ wi ∈ (if i ∈ S then ({1, 2} : Finset (ZMod 4)) else {0}),
                hadamard4 wi (y₁ i) * hadamard4 wi (y₂ i)) =
          (8 : ℝ) ^ S.card * (16 : ℝ) ^ (M - S.card) *
            ∑ y₁ : ι → ZMod 4, ∑ y₂ : ι → ZMod 4, u y₁ * u y₂ *
              ∏ i : ι, ∑ wi ∈ (if i ∈ S then ({1, 2} : Finset (ZMod 4)) else {0}),
                hadamard4 wi (y₁ i) * hadamard4 wi (y₂ i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₂ _ => by ring
      rw [hpull]
      congr 1
      have hpi : Wset S =
          Fintype.piFinset fun i : ι => if i ∈ S then ({1, 2} : Finset (ZMod 4)) else {0} := by
        ext w
        simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
        refine forall_congr' fun i => ?_
        by_cases hi : i ∈ S <;> simp [hi]
      have huhat_sq : ∑ w ∈ Wset S, uhat w ^ 2 =
          ∑ y₁ : ι → ZMod 4, ∑ y₂ : ι → ZMod 4, u y₁ * u y₂ *
            ∑ w ∈ Wset S, ∏ i : ι, (hadamard4 (w i) (y₁ i) * hadamard4 (w i) (y₂ i)) := by
        have hex : ∀ w : ι → ZMod 4,
            uhat w ^ 2 = ∑ y₁ : ι → ZMod 4, ∑ y₂ : ι → ZMod 4,
              u y₁ * u y₂ * ∏ i : ι, (hadamard4 (w i) (y₁ i) * hadamard4 (w i) (y₂ i)) := by
          intro w
          rw [sq]
          simp only [uhat]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y₂ _ => by rw [Finset.prod_mul_distrib]; ring
        simp_rw [hex]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₂ _ => by rw [← Finset.mul_sum]
      rw [huhat_sq]
      refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
      congr 1
      rw [hpi, Finset.prod_univ_sum]
    have hparseval : ∑ w : ι → ZMod 4, uhat w ^ 2 = ∑ y : ι → ZMod 4, u y ^ 2 := by
      have hex : ∀ w : ι → ZMod 4,
          uhat w ^ 2 = ∑ y₁ : ι → ZMod 4, ∑ y₂ : ι → ZMod 4,
            u y₁ * u y₂ * ∏ i : ι, (hadamard4 (w i) (y₁ i) * hadamard4 (w i) (y₂ i)) := by
        intro w
        rw [sq]
        simp only [uhat]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₂ _ => by rw [Finset.prod_mul_distrib]; ring
      simp_rw [hex]
      rw [Finset.sum_comm]
      have hinner : ∀ y₁ : ι → ZMod 4,
          ∑ w : ι → ZMod 4, ∑ y₂ : ι → ZMod 4,
            u y₁ * u y₂ * ∏ i : ι, (hadamard4 (w i) (y₁ i) * hadamard4 (w i) (y₂ i)) =
          u y₁ ^ 2 := by
        intro y₁
        rw [Finset.sum_comm]
        have hterm : ∀ y₂ : ι → ZMod 4,
            ∑ w : ι → ZMod 4,
              u y₁ * u y₂ * ∏ i : ι, (hadamard4 (w i) (y₁ i) * hadamard4 (w i) (y₂ i)) =
            u y₁ * u y₂ * (if y₁ = y₂ then 1 else 0) := by
          intro y₂
          rw [← Finset.mul_sum, ← Fintype.prod_sum
            (f := fun i wi => hadamard4 wi (y₁ i) * hadamard4 wi (y₂ i))]
          congr 1
          simp_rw [hadamard4_orth]
          by_cases heq : y₁ = y₂
          · subst heq; simp
          · simp only [heq, ↓reduceIte]
            have hne : ∃ i, y₁ i ≠ y₂ i := by
              by_contra hall; push Not at hall; exact heq (funext hall)
            obtain ⟨i₀, hi₀⟩ := hne
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
        simp_rw [hterm]
        rw [Finset.sum_eq_single y₁]
        · simp [sq]
        · intro y₂ _ hne; simp [hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simp_rw [hinner]
    have hWdisj : Set.PairwiseDisjoint
        ((Finset.univ : Finset (Finset ι)) : Set (Finset ι)) Wset := by
      intro S₁ _ S₂ _ hne
      change Disjoint (Wset S₁) (Wset S₂)
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have h1 := (Finset.mem_filter.mp hw₁).2
      have h2 := (Finset.mem_filter.mp hw₂).2
      apply hne
      ext i
      have hi1 := h1 i
      have hi2 := h2 i
      by_cases hm1 : i ∈ S₁ <;> by_cases hm2 : i ∈ S₂
      · simp [hm1, hm2]
      · simp only [hm1, hm2, ↓reduceIte] at hi1 hi2
        rcases hi1 with h | h <;> rw [hi2] at h <;> exact absurd h (by decide)
      · simp only [hm1, hm2, ↓reduceIte] at hi1 hi2
        rcases hi2 with h | h <;> rw [hi1] at h <;> exact absurd h (by decide)
      · simp [hm1, hm2]
    have hexp_sum : ∑ x : ι → ZMod 4, (verDualMatrix ψ *ᵥ u) x ^ 2 =
        (((8 : ℝ) ^ M)⁻¹) ^ 2 *
          ∑ S : Finset ι, (BitString.fourierCoeff ψ S) ^ 2 *
            ((8 : ℝ) ^ S.card * (16 : ℝ) ^ (M - S.card) * ∑ w ∈ Wset S, uhat w ^ 2) := by
      simp_rw [hmulVec, mul_pow, ← Finset.mul_sum]
      congr 1
      have hsq : ∀ x : ι → ZMod 4,
          (∑ S : Finset ι, BitString.fourierCoeff ψ S * (T S *ᵥ u) x) ^ 2 =
            ∑ S₁ : Finset ι, ∑ S₂ : Finset ι,
              BitString.fourierCoeff ψ S₁ * BitString.fourierCoeff ψ S₂ *
                ((T S₁ *ᵥ u) x * (T S₂ *ᵥ u) x) := by
        intro x
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun S₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S₂ _ => by ring
      simp_rw [hsq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S₁ _ => ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single S₁]
      · rw [← Finset.mul_sum]
        simp_rw [← sq]
        rw [hdiag S₁]
      · intro S₂ _ hne
        rw [← Finset.mul_sum, hcross S₁ S₂ hne.symm, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hexp_sum]
    have hf_bound : ∀ S : Finset ι, |BitString.fourierCoeff ψ S| ≤ ((2 : ℝ) ^ M)⁻¹ := by
      intro S
      have h := BitString.abs_fourierCoeff_le_expect_abs ψ S
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        hnorm, one_div] at h
      simpa [M] using h
    have hterm_le : ∀ S : Finset ι,
        (((8 : ℝ) ^ M)⁻¹) ^ 2 *
          ((BitString.fourierCoeff ψ S) ^ 2 *
            ((8 : ℝ) ^ S.card * (16 : ℝ) ^ (M - S.card) * ∑ w ∈ Wset S, uhat w ^ 2)) ≤
        ((4 : ℝ) ^ (2 * M) * (2 : ℝ) ^ d)⁻¹ * ∑ w ∈ Wset S, uhat w ^ 2 := by
      intro S
      by_cases hSd : S.card < d
      · rw [horth S hSd]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · push Not at hSd
        have hSM : S.card ≤ M := Finset.card_le_univ S
        have hfsq : (BitString.fourierCoeff ψ S) ^ 2 ≤ (((2 : ℝ) ^ M)⁻¹) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hf_bound S) 2
        have hcoeff : (((8 : ℝ) ^ M)⁻¹) ^ 2 * (((2 : ℝ) ^ M)⁻¹) ^ 2 *
            ((8 : ℝ) ^ S.card * (16 : ℝ) ^ (M - S.card)) ≤
            ((4 : ℝ) ^ (2 * M) * (2 : ℝ) ^ d)⁻¹ := by
          have hpow16 : (16 : ℝ) ^ (M - S.card) * (16 : ℝ) ^ S.card = (16 : ℝ) ^ M := by
            rw [← pow_add, Nat.sub_add_cancel hSM]
          have h2le : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ S.card :=
            pow_le_pow_right₀ one_le_two hSd
          have hident : (((8 : ℝ) ^ M)⁻¹) ^ 2 * (((2 : ℝ) ^ M)⁻¹) ^ 2 *
              ((8 : ℝ) ^ S.card * (16 : ℝ) ^ (M - S.card)) =
              ((4 : ℝ) ^ (2 * M) * (2 : ℝ) ^ S.card)⁻¹ := by
            have h16 : (16 : ℝ) ^ (M - S.card) = (16 : ℝ) ^ M / (16 : ℝ) ^ S.card :=
              eq_div_of_mul_eq (by positivity) hpow16
            rw [h16]
            have h8 : (8 : ℝ) ^ S.card / (16 : ℝ) ^ S.card = ((2 : ℝ) ^ S.card)⁻¹ := by
              rw [← div_pow, show (8 : ℝ) / 16 = (2 : ℝ)⁻¹ by norm_num, inv_pow]
            have hM16 : (((8 : ℝ) ^ M)⁻¹) ^ 2 * (((2 : ℝ) ^ M)⁻¹) ^ 2 * (16 : ℝ) ^ M =
                ((4 : ℝ) ^ (2 * M))⁻¹ := by
              have h4 : (4 : ℝ) ^ (2 * M) = (16 : ℝ) ^ M := by rw [pow_mul]; norm_num
              have h82 : ((8 : ℝ) ^ M) ^ 2 * ((2 : ℝ) ^ M) ^ 2 = (16 : ℝ) ^ M * (16 : ℝ) ^ M := by
                rw [← mul_pow, ← mul_pow]
                norm_num
                ring
              rw [h4, inv_pow, inv_pow, ← mul_inv, h82]
              field_simp
            calc (((8 : ℝ) ^ M)⁻¹) ^ 2 * (((2 : ℝ) ^ M)⁻¹) ^ 2 *
                  ((8 : ℝ) ^ S.card * ((16 : ℝ) ^ M / (16 : ℝ) ^ S.card))
                = ((((8 : ℝ) ^ M)⁻¹) ^ 2 * (((2 : ℝ) ^ M)⁻¹) ^ 2 * (16 : ℝ) ^ M) *
                    ((8 : ℝ) ^ S.card / (16 : ℝ) ^ S.card) := by ring
              _ = ((4 : ℝ) ^ (2 * M))⁻¹ * ((2 : ℝ) ^ S.card)⁻¹ := by rw [hM16, h8]
              _ = ((4 : ℝ) ^ (2 * M) * (2 : ℝ) ^ S.card)⁻¹ := by rw [mul_inv]
          rw [hident]
          exact inv_anti₀ (by positivity)
            (mul_le_mul_of_nonneg_left h2le (by positivity))
        have hsum_nn : 0 ≤ ∑ w ∈ Wset S, uhat w ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        calc (((8 : ℝ) ^ M)⁻¹) ^ 2 *
              ((BitString.fourierCoeff ψ S) ^ 2 *
                ((8 : ℝ) ^ S.card * (16 : ℝ) ^ (M - S.card) * ∑ w ∈ Wset S, uhat w ^ 2))
            = (((8 : ℝ) ^ M)⁻¹) ^ 2 * (BitString.fourierCoeff ψ S) ^ 2 *
                ((8 : ℝ) ^ S.card * (16 : ℝ) ^ (M - S.card)) * ∑ w ∈ Wset S, uhat w ^ 2 := by
              ring
          _ ≤ (((8 : ℝ) ^ M)⁻¹) ^ 2 * (((2 : ℝ) ^ M)⁻¹) ^ 2 *
                ((8 : ℝ) ^ S.card * (16 : ℝ) ^ (M - S.card)) * ∑ w ∈ Wset S, uhat w ^ 2 := by
              gcongr
          _ ≤ ((4 : ℝ) ^ (2 * M) * (2 : ℝ) ^ d)⁻¹ * ∑ w ∈ Wset S, uhat w ^ 2 :=
              mul_le_mul_of_nonneg_right hcoeff hsum_nn
    rw [Finset.mul_sum]
    calc ∑ S : Finset ι, (((8 : ℝ) ^ M)⁻¹) ^ 2 *
            ((BitString.fourierCoeff ψ S) ^ 2 *
              ((8 : ℝ) ^ S.card * (16 : ℝ) ^ (M - S.card) * ∑ w ∈ Wset S, uhat w ^ 2))
        ≤ ∑ S : Finset ι, ((4 : ℝ) ^ (2 * M) * (2 : ℝ) ^ d)⁻¹ * ∑ w ∈ Wset S, uhat w ^ 2 :=
          Finset.sum_le_sum fun S _ => hterm_le S
      _ = ((4 : ℝ) ^ (2 * M) * (2 : ℝ) ^ d)⁻¹ * ∑ S : Finset ι, ∑ w ∈ Wset S, uhat w ^ 2 := by
          rw [← Finset.mul_sum]
      _ = ((4 : ℝ) ^ (2 * M) * (2 : ℝ) ^ d)⁻¹ *
            ∑ w ∈ Finset.univ.biUnion Wset, uhat w ^ 2 := by
          rw [Finset.sum_biUnion fun S₁ h₁ S₂ h₂ hne => hWdisj h₁ h₂ hne]
      _ ≤ ((4 : ℝ) ^ (2 * M) * (2 : ℝ) ^ d)⁻¹ * ∑ w : ι → ZMod 4, uhat w ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = ((4 : ℝ) ^ (2 * M) * (2 : ℝ) ^ d)⁻¹ * ∑ y : ι → ZMod 4, u y ^ 2 := by rw [hparseval]
  have hop : ‖verDualMatrix ψ‖ ≤ Real.sqrt (((4 : ℝ) ^ (2 * M) * (2 : ℝ) ^ d)⁻¹) := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    have hq := hquad v.ofLp
    have hnorm_lhs :
        ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (verDualMatrix ψ)).toContinuousLinearMap) v‖ ^ 2 =
        ∑ x : ι → ZMod 4, (verDualMatrix ψ *ᵥ v.ofLp) x ^ 2 := by
      change ‖WithLp.toLp 2 (verDualMatrix ψ *ᵥ v.ofLp)‖ ^ 2 = _
      rw [EuclideanSpace.real_norm_sq_eq]
    have hnorm_rhs : ‖v‖ ^ 2 = ∑ y : ι → ZMod 4, v.ofLp y ^ 2 :=
      EuclideanSpace.real_norm_sq_eq v
    have hsq :
        ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (verDualMatrix ψ)).toContinuousLinearMap) v‖ ^ 2 ≤
        (Real.sqrt (((4 : ℝ) ^ (2 * M) * (2 : ℝ) ^ d)⁻¹) * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hnorm_lhs, hnorm_rhs]
      exact hq
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hsq_op : ‖verDualMatrix ψ‖ ^ 2 ≤ ((4 : ℝ) ^ (2 * M) * (2 : ℝ) ^ d)⁻¹ := by
    calc ‖verDualMatrix ψ‖ ^ 2
        ≤ (Real.sqrt (((4 : ℝ) ^ (2 * M) * (2 : ℝ) ^ d)⁻¹)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hop 2
      _ = ((4 : ℝ) ^ (2 * M) * (2 : ℝ) ^ d)⁻¹ := Real.sq_sqrt (by positivity)
  have h4sq : ((4 : ℝ) ^ M) ^ 2 = (4 : ℝ) ^ (2 * M) := by
    rw [← pow_mul, mul_comm]
  rw [mul_pow, h4sq, mul_assoc]
  have hmul := mul_le_mul_of_nonneg_right hsq_op
    (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ (2 * M) * (2 : ℝ) ^ d)
  rwa [inv_mul_cancel₀ (by positivity)] at hmul

/-! ### Part 3: Randomized `Ver`-lifting -/

/-- Correlation bound for a deterministic protocol against any matrix `Ψ` via its rectangle
partition and `Matrix.abs_sum_sum_le_l2_opNorm`. -/
private theorem abs_sum_protocol_le {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (Ψ : Matrix X Y ℝ) (p : Protocol X Y Bool) :
    |∑ x : X, ∑ y : Y, Ψ x y * BitString.signVal (p.run x y)| ≤
      (2 : ℝ) ^ p.depth * (‖Ψ‖ * Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card Y)) := by
  classical
  let rp := p.toRectanglePartition
  have hrun : ∀ x y, p.run x y = rp.run x y := fun x y =>
    (congrFun (congrFun p.run_toRectanglePartition x) y).symm
  simp_rw [hrun]
  rw [rp.sum_eq_sum_rectangles]
  have hpiece : ∀ i : Fin rp.size,
      |∑ x with x ∈ rp.alice i, ∑ y with y ∈ rp.bob i, Ψ x y * BitString.signVal (rp.run x y)| ≤
        ‖Ψ‖ * Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card Y) := by
    intro i
    have hconst : ∑ x with x ∈ rp.alice i, ∑ y with y ∈ rp.bob i,
          Ψ x y * BitString.signVal (rp.run x y) =
        BitString.signVal (rp.output i) *
          ∑ x with x ∈ rp.alice i, ∑ y with y ∈ rp.bob i, Ψ x y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [rp.run_eq_output (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2, mul_comm]
    rw [hconst, abs_mul, BitString.abs_signVal, one_mul]
    refine (Matrix.abs_sum_sum_le_l2_opNorm Ψ _ _).trans ?_
    have hA : ((Finset.univ.filter (fun x => x ∈ rp.alice i)).card : ℝ) ≤ Fintype.card X := by
      exact_mod_cast Finset.card_le_univ _
    have hB : ((Finset.univ.filter (fun y => y ∈ rp.bob i)).card : ℝ) ≤ Fintype.card Y := by
      exact_mod_cast Finset.card_le_univ _
    gcongr
  have hleaves : (rp.size : ℝ) ≤ (2 : ℝ) ^ p.depth := by
    have : rp.size = p.leafCount := rfl
    rw [this]
    exact_mod_cast p.leafCount_le_two_pow_depth
  calc |∑ i : Fin rp.size, ∑ x with x ∈ rp.alice i, ∑ y with y ∈ rp.bob i,
          Ψ x y * BitString.signVal (rp.run x y)|
      ≤ ∑ i : Fin rp.size, |∑ x with x ∈ rp.alice i, ∑ y with y ∈ rp.bob i,
          Ψ x y * BitString.signVal (rp.run x y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin rp.size, (‖Ψ‖ * Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card Y)) :=
        Finset.sum_le_sum fun i _ => hpiece i
    _ = (rp.size : ℝ) * (‖Ψ‖ * Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card Y)) := by
        simp
    _ ≤ (2 : ℝ) ^ p.depth * (‖Ψ‖ * Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card Y)) :=
        mul_le_mul_of_nonneg_right hleaves (by positivity)

/-- Lower bound at error `1 / 6`: any public-coin protocol of depth `c` solving `f ∘ Ver` with
error at most `1 / 6` satisfies `partialApproxDegree (1 / 3) f ≤ 2 * c + 3`. -/
private theorem partialApproxDegree_le_of_publicCoin_one_sixth {ι : Type*} [Finite ι]
    {f : (ι → Bool) → Option Bool} {c : ℕ}
    {μ : PublicCoin (ι → ZMod 4) (ι → ZMod 4) Bool}
    (hμ : μ.Solves (1 / 6) (partialRel (partialCompose f ver)) Set.univ Set.univ)
    (hc : μ.depth ≤ c) :
    partialApproxDegree (1 / 3) f ≤ 2 * c + 3 := by
  classical
  have := Fintype.ofFinite ι
  let d := partialApproxDegree (1 / 3) f
  by_cases hd0 : d = 0
  · omega
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  obtain ⟨ψ, hnorm, horth, hcorr⟩ := exists_dual_poly_of_le_partialApproxDegree hd1 le_rfl
  let M := Fintype.card ι
  let Ψ := verDualMatrix ψ
  let B : (ι → ZMod 4) → (ι → ZMod 4) → ℝ := fun x y =>
    ∑' p : Protocol (ι → ZMod 4) (ι → ZMod 4) Bool, (μ p).toReal * BitString.signVal (p.run x y)
  have hsumm : ∀ x y, Summable fun p : Protocol (ι → ZMod 4) (ι → ZMod 4) Bool =>
      (μ p).toReal * BitString.signVal (p.run x y) := fun x y =>
    (Cslib.Probability.PMF.summable_toReal μ).of_norm_bounded fun p => by
      simp [abs_of_nonneg ENNReal.toReal_nonneg, BitString.abs_signVal]
  have hB1 : ∀ x y, |B x y| ≤ 1 := fun x y => by
    have hnorm_sum : Summable fun p => ‖(μ p).toReal * BitString.signVal (p.run x y)‖ :=
      (hsumm x y).norm
    calc |B x y| = ‖∑' p, (μ p).toReal * BitString.signVal (p.run x y)‖ := rfl
      _ ≤ ∑' p, ‖(μ p).toReal * BitString.signVal (p.run x y)‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ = ∑' p, (μ p).toReal := by
          refine tsum_congr fun p => by
            simp [abs_of_nonneg ENNReal.toReal_nonneg, BitString.abs_signVal]
      _ = 1 := Cslib.Probability.PMF.tsum_toReal μ
  have hBprom : ∀ x y b, f (verVec x y) = some b → (2 : ℝ) / 3 ≤ BitString.signVal b * B x y := by
    intro x y b hfz
    have herr := hμ x trivial y trivial
    have herr_eq : μ.errorProb (partialRel (partialCompose f ver)) x y =
        ∑' p, (μ p).toReal * (if p.run x y = b then (0 : ℝ) else 1) := by
      unfold PublicCoin.errorProb Probability.PMF.errorProb
      rw [PMF.toOuterMeasure_apply]
      have hset : {p : Protocol (ι → ZMod 4) (ι → ZMod 4) Bool |
          ¬partialRel (partialCompose f ver) x y (p.run x y)} = {p | p.run x y ≠ b} := by
        ext p
        simp only [Set.mem_ofPred_eq]
        have hcomp : partialCompose f ver x y = some b := by
          rw [partialCompose_apply]; exact hfz
        rw [partialRel_of_eq_some_iff hcomp]
      rw [hset]
      rw [ENNReal.tsum_toReal_eq fun p => by
        by_cases hp : p ∈ {p : Protocol (ι → ZMod 4) (ι → ZMod 4) Bool | p.run x y ≠ b}
        · simp [Set.indicator_of_mem hp, μ.apply_ne_top]
        · simp [Set.indicator_of_notMem hp]]
      refine tsum_congr fun p => ?_
      by_cases hp : p.run x y = b
      · simp [hp]
      · simp [hp]
    have hcorr_xy : BitString.signVal b * B x y =
        1 - 2 * μ.errorProb (partialRel (partialCompose f ver)) x y := by
      rw [herr_eq]
      simp only [B, ← tsum_mul_left]
      have h1 : (1 : ℝ) = ∑' p, (μ p).toReal := (Cslib.Probability.PMF.tsum_toReal μ).symm
      have hs2 : Summable fun p : Protocol (ι → ZMod 4) (ι → ZMod 4) Bool =>
          2 * ((μ p).toReal * if p.run x y = b then (0 : ℝ) else 1) :=
        ((Cslib.Probability.PMF.summable_toReal μ).of_nonneg_of_le
          (fun p => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
          (fun p => by split_ifs <;> simp [ENNReal.toReal_nonneg])).mul_left 2
      conv_rhs => rw [show (1 : ℝ) -
          ∑' p, 2 * ((μ p).toReal * if p.run x y = b then (0 : ℝ) else 1) =
        (∑' p, (μ p).toReal) -
          ∑' p, 2 * ((μ p).toReal * if p.run x y = b then (0 : ℝ) else 1) by
        rw [← h1]]
      rw [← (Cslib.Probability.PMF.summable_toReal μ).tsum_sub hs2]
      refine tsum_congr fun p => ?_
      cases b <;> cases hp : p.run x y <;> simp [BitString.signVal] <;> ring
    rw [hcorr_xy]
    linarith
  let g : (ι → Bool) → ℝ := fun z =>
    ((8 : ℝ) ^ M)⁻¹ * ∑ x : ι → ZMod 4, ∑ y : ι → ZMod 4, if verVec x y = z then B x y else 0
  have hfib_size : ∀ z : ι → Bool,
      ∑ x : ι → ZMod 4, ∑ y : ι → ZMod 4, (if verVec x y = z then (1 : ℝ) else 0) =
        (8 : ℝ) ^ M := by
    intro z
    have h := sum_verVec_eq (fun w : ι → Bool => if w = z then (1 : ℝ) else 0)
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one] at h
    exact h
  have hg1 : ∀ z, |g z| ≤ 1 := by
    intro z
    simp only [g, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((8 : ℝ) ^ M)⁻¹)]
    calc ((8 : ℝ) ^ M)⁻¹ * |∑ x, ∑ y, if verVec x y = z then B x y else 0|
        ≤ ((8 : ℝ) ^ M)⁻¹ * ∑ x, ∑ y, |if verVec x y = z then B x y else 0| := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
            Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ((8 : ℝ) ^ M)⁻¹ * ∑ x, ∑ y, if verVec x y = z then (1 : ℝ) else 0 := by
          gcongr with x _ y _
          split_ifs
          · exact hB1 x y
          · simp
      _ = 1 := by rw [hfib_size z, inv_mul_cancel₀ (by positivity)]
  have hgprom : ∀ z b, f z = some b → (2 : ℝ) / 3 ≤ BitString.signVal b * g z := by
    intro z b hfz
    simp only [g]
    have hpull : BitString.signVal b * (((8 : ℝ) ^ M)⁻¹ *
          ∑ x, ∑ y, if verVec x y = z then B x y else 0) =
        ((8 : ℝ) ^ M)⁻¹ * ∑ x, ∑ y, if verVec x y = z then BitString.signVal b * B x y else 0 := by
      rw [← mul_assoc, mul_comm (BitString.signVal b), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    rw [hpull]
    have hle : ∑ x, ∑ y, (if verVec x y = z then (2 : ℝ) / 3 else 0) ≤
        ∑ x, ∑ y, (if verVec x y = z then BitString.signVal b * B x y else 0) := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      split_ifs with hv
      · exact hBprom x y b (hv.symm ▸ hfz)
      · exact le_rfl
    have hconst : ∑ x : ι → ZMod 4, ∑ y : ι → ZMod 4,
        (if verVec x y = z then (2 : ℝ) / 3 else 0) = ((2 : ℝ) / 3) * (8 : ℝ) ^ M := by
      have : ∀ x y, (if verVec x y = z then (2 : ℝ) / 3 else 0) =
          ((2 : ℝ) / 3) * (if verVec x y = z then (1 : ℝ) else 0) := fun x y => by
        split_ifs <;> ring
      simp_rw [this, ← Finset.mul_sum, hfib_size z]
    calc (2 : ℝ) / 3 = ((8 : ℝ) ^ M)⁻¹ * (((2 : ℝ) / 3) * (8 : ℝ) ^ M) := by field_simp
      _ = ((8 : ℝ) ^ M)⁻¹ * ∑ x, ∑ y, (if verVec x y = z then (2 : ℝ) / 3 else 0) := by rw [hconst]
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
  have hlb : (1 : ℝ) / 3 < ∑ x : ι → ZMod 4, ∑ y : ι → ZMod 4, Ψ x y * B x y := by
    have heq : ∑ z : ι → Bool, ψ z * g z =
        ∑ x : ι → ZMod 4, ∑ y : ι → ZMod 4, Ψ x y * B x y := by
      simp only [g, Ψ, verDualMatrix]
      have h1 : ∀ z, ψ z * (((8 : ℝ) ^ M)⁻¹ * ∑ x, ∑ y, if verVec x y = z then B x y else 0) =
          ∑ x, ∑ y, if verVec x y = z then ((8 : ℝ) ^ M)⁻¹ * ψ z * B x y else 0 := by
        intro z
        rw [← mul_assoc, mul_comm (ψ z), Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => by simp [M]
    rw [← heq]
    exact hcorr g hg1 hgprom
  have hcard4 : (Fintype.card (ι → ZMod 4) : ℝ) = (4 : ℝ) ^ M := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    rfl
  have hub : |∑ x : ι → ZMod 4, ∑ y : ι → ZMod 4, Ψ x y * B x y| ≤
      (2 : ℝ) ^ c * (‖Ψ‖ * (4 : ℝ) ^ M) := by
    have hterm : ∀ x y, Ψ x y * B x y =
        ∑' p, (μ p).toReal * (Ψ x y * BitString.signVal (p.run x y)) := fun x y => by
      simp only [B, ← tsum_mul_left]
      refine tsum_congr fun p => by ring
    have hsumm_xy : ∀ x y, Summable fun p : Protocol (ι → ZMod 4) (ι → ZMod 4) Bool =>
        (μ p).toReal * (Ψ x y * BitString.signVal (p.run x y)) := fun x y => by
      simpa [mul_left_comm] using (hsumm x y).mul_left (Ψ x y)
    have hswap : ∑ x : ι → ZMod 4, ∑ y : ι → ZMod 4, Ψ x y * B x y =
        ∑' p : Protocol (ι → ZMod 4) (ι → ZMod 4) Bool,
          (μ p).toReal * ∑ x : ι → ZMod 4, ∑ y : ι → ZMod 4,
            Ψ x y * BitString.signVal (p.run x y) := by
      simp_rw [hterm]
      rw [← Fintype.sum_prod_type']
      rw [← Summable.tsum_finsetSum fun q _ => hsumm_xy q.1 q.2]
      refine tsum_congr fun p => ?_
      rw [Fintype.sum_prod_type (f := fun q : (ι → ZMod 4) × (ι → ZMod 4) =>
        (μ p).toReal * (Ψ q.1 q.2 * BitString.signVal (p.run q.1 q.2))), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    rw [hswap]
    have hsumm_tot : Summable fun p : Protocol (ι → ZMod 4) (ι → ZMod 4) Bool =>
        (μ p).toReal * ∑ x : ι → ZMod 4, ∑ y : ι → ZMod 4,
          Ψ x y * BitString.signVal (p.run x y) := by
      have h1 : Summable fun p => ∑ q : (ι → ZMod 4) × (ι → ZMod 4),
          (μ p).toReal * (Ψ q.1 q.2 * BitString.signVal (p.run q.1 q.2)) :=
        summable_sum fun q _ => hsumm_xy q.1 q.2
      refine h1.congr fun p => ?_
      rw [Fintype.sum_prod_type (f := fun q : (ι → ZMod 4) × (ι → ZMod 4) =>
        (μ p).toReal * (Ψ q.1 q.2 * BitString.signVal (p.run q.1 q.2))), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    have hle_p : ∀ p : Protocol (ι → ZMod 4) (ι → ZMod 4) Bool,
        ‖(μ p).toReal * ∑ x : ι → ZMod 4, ∑ y : ι → ZMod 4,
            Ψ x y * BitString.signVal (p.run x y)‖ ≤
          (μ p).toReal * ((2 : ℝ) ^ c * (‖Ψ‖ * (4 : ℝ) ^ M)) := by
      intro p
      by_cases hp : p ∈ μ.support
      · have hdp : p.depth ≤ c := by
          have := PublicCoin.depth_le_iff.mp hc p hp
          exact_mod_cast this
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        refine (abs_sum_protocol_le Ψ p).trans ?_
        have hsqrt : Real.sqrt (Fintype.card (ι → ZMod 4)) *
            Real.sqrt (Fintype.card (ι → ZMod 4)) = (4 : ℝ) ^ M := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg _), hcard4]
        rw [mul_assoc (‖Ψ‖), hsqrt]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hdp) (by positivity)
      · have h0 : μ p = 0 := by simpa [PMF.mem_support_iff] using hp
        simp [h0]
    calc |∑' p, (μ p).toReal * ∑ x, ∑ y, Ψ x y * BitString.signVal (p.run x y)|
        = ‖∑' p, (μ p).toReal * ∑ x, ∑ y, Ψ x y * BitString.signVal (p.run x y)‖ := rfl
      _ ≤ ∑' p, ‖(μ p).toReal * ∑ x, ∑ y, Ψ x y * BitString.signVal (p.run x y)‖ :=
          norm_tsum_le_tsum_norm hsumm_tot.norm
      _ ≤ ∑' p, (μ p).toReal * ((2 : ℝ) ^ c * (‖Ψ‖ * (4 : ℝ) ^ M)) :=
          hsumm_tot.norm.tsum_le_tsum hle_p
            ((Cslib.Probability.PMF.summable_toReal μ).mul_right _)
      _ = (∑' p, (μ p).toReal) * ((2 : ℝ) ^ c * (‖Ψ‖ * (4 : ℝ) ^ M)) := tsum_mul_right
      _ = (2 : ℝ) ^ c * (‖Ψ‖ * (4 : ℝ) ^ M) := by
          rw [Cslib.Probability.PMF.tsum_toReal μ, one_mul]
  have hsq : ((1 : ℝ) / 3) ^ 2 * (2 : ℝ) ^ d <
      ((2 : ℝ) ^ c * (‖Ψ‖ * (4 : ℝ) ^ M)) ^ 2 * (2 : ℝ) ^ d := by
    have hlt : (1 : ℝ) / 3 < (2 : ℝ) ^ c * (‖Ψ‖ * (4 : ℝ) ^ M) :=
      lt_of_lt_of_le hlb ((le_abs_self _).trans hub)
    have hsq1 : ((1 : ℝ) / 3) ^ 2 < ((2 : ℝ) ^ c * (‖Ψ‖ * (4 : ℝ) ^ M)) ^ 2 :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    exact mul_lt_mul_of_pos_right hsq1 (by positivity)
  have hspec := verDualMatrix_l2_opNorm_sq_le hnorm horth
  have h2d_lt : (2 : ℝ) ^ d < 9 * (2 : ℝ) ^ (2 * c) := by
    have hrhs : ((2 : ℝ) ^ c * (‖Ψ‖ * (4 : ℝ) ^ M)) ^ 2 * (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (2 * c) := by
      have hpow : ((2 : ℝ) ^ c) ^ 2 = (2 : ℝ) ^ (2 * c) := by rw [← pow_mul, mul_comm]
      rw [mul_pow, hpow, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hspec (by positivity)).trans_eq (mul_one _)
    linarith
  have h2d_nat : 2 ^ d < 2 ^ (2 * c + 4) := by
    have hreal : ((2 ^ d : ℕ) : ℝ) < ((2 ^ (2 * c + 4) : ℕ) : ℝ) := by
      push_cast
      rw [pow_add]
      have : (9 : ℝ) < 2 ^ 4 := by norm_num
      nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (2 * c)]
    exact_mod_cast hreal
  have hlt_exp : d < 2 * c + 4 := (Nat.pow_lt_pow_iff_right one_lt_two).mp h2d_nat
  omega

/-- Partial-function majority amplification for `PublicCoin`: reduces error `1 / 3` to `1 / 6` at
cost `32` times the depth. -/
private theorem publicCoin_one_sixth_le_one_third {X Y : Type*} {f : X → Y → Option Bool} :
    PublicCoin.ecomplexity (1 / 6) (partialRel f) Set.univ Set.univ ≤
      32 * PublicCoin.ecomplexity (1 / 3) (partialRel f) Set.univ Set.univ := by
  by_cases htop : PublicCoin.ecomplexity (1 / 3) (partialRel f) Set.univ Set.univ = ⊤
  · rw [htop]
    have hmul : (32 : ℕ∞) * ⊤ = ⊤ := by simp
    rw [hmul]
    exact le_top
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp htop
  obtain ⟨μ, hμ, hdepth⟩ := PublicCoin.ecomplexity_le_iff.mp hc.ge
  have hamp_depth : (μ.amplify 16).depth ≤ 32 * (c : ℕ∞) := by
    have h1 := PublicCoin.depth_amplify_le hdepth 16
    have h2 : (2 : ℕ∞) * (16 : ℕ) * (c : ℕ∞) = 32 * (c : ℕ∞) := by norm_num
    exact h1.trans_eq h2
  have hamp_solves : (μ.amplify 16).Solves (1 / 6) (partialRel f) Set.univ Set.univ := by
    intro x _ y _
    cases hfx : f x y with
    | none =>
      have hzero : (μ.amplify 16).errorProb (partialRel f) x y = 0 := by
        unfold PublicCoin.errorProb Probability.PMF.errorProb
        have hempty : {p : Protocol X Y Bool | ¬partialRel f x y (p.run x y)} = ∅ := by
          ext p; simp [partialRel_of_eq_none hfx]
        simp [hempty]
      rw [hzero]
      norm_num
    | some b =>
      let fTot : X → Y → Bool := fun x' y' => (f x' y').getD false
      have hpt : μ.Solves (1 / 3) (fun x' y' v => fTot x' y' = v) {x} {y} := by
        intro x' hx' y' hy'
        simp only [Set.mem_singleton_iff] at hx' hy'
        subst x' y'
        have heq : μ.errorProb (fun x' y' v => fTot x' y' = v) x y =
            μ.errorProb (partialRel f) x y := by
          unfold PublicCoin.errorProb Probability.PMF.errorProb
          congr 2
          ext p
          simp only [Set.mem_ofPred_eq, partialRel_of_eq_some_iff hfx, fTot, hfx, Option.getD_some]
          exact not_congr eq_comm
        rw [heq]
        exact hμ x trivial y trivial
      have hamp_pt := PublicCoin.Solves.amplify hpt (by norm_num) 16 x rfl y rfl
      have heq' : (μ.amplify 16).errorProb (partialRel f) x y =
          (μ.amplify 16).errorProb (fun x' y' v => fTot x' y' = v) x y := by
        unfold PublicCoin.errorProb Probability.PMF.errorProb
        congr 2
        ext p
        simp only [Set.mem_ofPred_eq, partialRel_of_eq_some_iff hfx, fTot, hfx, Option.getD_some]
        exact not_congr eq_comm
      rw [heq']
      refine hamp_pt.trans (by norm_num)
  refine (PublicCoin.ecomplexity_le_depth hamp_solves).trans ?_
  rw [← hc]
  exact hamp_depth

/-- **Sherstov's randomized `Ver`-lifting theorem** (`collision.tex:265-270`, Sherstov 2011 §12):
for any partial Boolean function `f : (ι → Bool) → Option Bool`,
`partialApproxDegree (1 / 3) f ≤ 64 * R_{1/3}(f ∘ Ver) + 3`. -/
theorem sherstov_ver_randomized_lifting {ι : Type*} [Finite ι]
    (f : (ι → Bool) → Option Bool) :
    (partialApproxDegree (1 / 3) f : ℕ∞) ≤
      64 * PublicCoin.ecomplexity (1 / 3) (partialRel (partialCompose f ver))
        Set.univ Set.univ + 3 := by
  classical
  have h16 : (partialApproxDegree (1 / 3) f : ℕ∞) ≤
      2 * PublicCoin.ecomplexity (1 / 6) (partialRel (partialCompose f ver))
        Set.univ Set.univ + 3 := by
    by_cases htop : PublicCoin.ecomplexity (1 / 6) (partialRel (partialCompose f ver))
        Set.univ Set.univ = ⊤
    · rw [htop]
      have hmul : (2 : ℕ∞) * ⊤ + 3 = ⊤ := by simp
      rw [hmul]
      exact le_top
    obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp htop
    obtain ⟨μ, hμ, hdepth⟩ := PublicCoin.ecomplexity_le_iff.mp hc.ge
    have hbd := partialApproxDegree_le_of_publicCoin_one_sixth hμ hdepth
    rw [← hc]
    calc (partialApproxDegree (1 / 3) f : ℕ∞) ≤ ((2 * c + 3 : ℕ) : ℕ∞) := Nat.cast_le.mpr hbd
      _ = 2 * (c : ℕ∞) + 3 := by push_cast; rfl
  refine h16.trans ?_
  calc 2 * PublicCoin.ecomplexity (1 / 6) (partialRel (partialCompose f ver)) Set.univ Set.univ + 3
      ≤ 2 * (32 * PublicCoin.ecomplexity (1 / 3) (partialRel (partialCompose f ver))
          Set.univ Set.univ) + 3 := by
        gcongr
        exact publicCoin_one_sixth_le_one_third
    _ = 64 * PublicCoin.ecomplexity (1 / 3) (partialRel (partialCompose f ver))
          Set.univ Set.univ + 3 := by
        rw [← mul_assoc]; norm_num

end Papers.arxiv_2208_00029
