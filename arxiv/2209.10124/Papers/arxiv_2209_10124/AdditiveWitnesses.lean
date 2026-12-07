module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyin Chen and Marjan Sheibani,
   "Pseudo core invertibility in Banach *-algebras and its applications", arXiv:2209.10124,
   https://arxiv.org/abs/2209.10124. Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2209_10124.AdditiveCommuting

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2209_10124.HilbertDrazin

/-!
# Section 3 Matrix Refutation and Hilbert-Space Shift Witnesses

Lean 4 formalization under standard Lean axioms of the concrete matrix refutation and infinite-
dimensional `ℓ²(ℕ, ℂ)` operator witnesses accompanying Section 3 of Huanyin Chen and Marjan
Sheibani, *Pseudo core invertibility in Banach \*-algebras and its applications*
(`arXiv:2209.10124v1`, `main.tex`).

## Main declarations

- `Papers.arxiv_2209_10124.exists_counterexample_literal_exam3_finTwo`: explicit refutation of
  literal Example 3.3 on `Matrix (Fin 2) (Fin 2) ℂ`, proving that `a + b` is core invertible
  (hence pseudo-core invertible).
- `Papers.arxiv_2209_10124.exists_not_isPseudoCoreInvertible_add_of_not_commute_l2`: genuine
  non-commuting counterexample on `lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2` splitting the
  unilateral right shift into `*-DMP` and nilpotent summands whose sum is not pseudo-core
  invertible.
- `Papers.arxiv_2209_10124.exists_thm3_1_nonStarDMP_l2_witness`: non-`*-DMP` witness for
  Theorem 3.1 on `lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2` with
  `a * pseudoCoreInverse a ≠ pseudoCoreInverse a * a`.

## Source correspondence

- `main.tex`:
  - Section 3, Example 3.3 (lines 418–439): `exists_counterexample_literal_exam3_finTwo`,
    `exists_not_isPseudoCoreInvertible_add_of_not_commute_l2`.
  - Section 3, Theorem 3.1 intended-domain non-`*-DMP` witness (lines 216–221, 406):
    `exists_thm3_1_nonStarDMP_l2_witness`.

## Formalization Notes

- Example 3.3 (`arXiv:2209.10124v1`, lines 418–439) asserts that `a + b` in
  `Matrix (Fin 2) (Fin 2) ℂ` is not pseudo-core invertible, whereas `a + b` is core invertible
  (hence pseudo-core invertible); refuted in `exists_counterexample_literal_exam3_finTwo` and
  repaired via a unilateral-shift decomposition on `ℓ²(ℕ, ℂ)` in
  `exists_not_isPseudoCoreInvertible_add_of_not_commute_l2`.
-/

public section

namespace Papers.arxiv_2209_10124

open StarRing
open scoped ENNReal

section Section3Witnesses

/-- On `Matrix (Fin 2) (Fin 2) ℂ`, `a = [[i, 0], [0, 0]]` is `*-DMP`, `b = [[0, 0], [1, 0]]` is
pseudo-core invertible with `b ^ 2 = 0` (`pseudoCoreInverse b = 0`),
`1 + pseudoCoreInverse a * b = 1` is pseudo-core invertible, `a * b ≠ b * a`, and `a + b` is
core invertible (hence pseudo-core invertible), with core inverse
`(1 / 2 : ℂ) • [[-i, 1], [-1, -i]]`. -/
theorem exists_counterexample_literal_exam3_finTwo :
    ∃ a b : Matrix (Fin 2) (Fin 2) ℂ,
      a = Matrix.of (fun i j ↦ if i = 0 ∧ j = 0 then Complex.I else 0) ∧
        b = Matrix.of (fun i j ↦ if i = 1 ∧ j = 0 then (1 : ℂ) else 0) ∧
        IsStarDMP a ∧ IsPseudoCoreInvertible b ∧
        pseudoCoreInverse b = 0 ∧
        IsPseudoCoreInvertible (1 + pseudoCoreInverse a * b) ∧
        a * b ≠ b * a ∧
        IsCoreInvertible (a + b) ∧
        IsPseudoCoreInvertible (a + b) := by
  let a : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then Complex.I else 0
  let b : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then (1 : ℂ) else 0
  let a' : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (-Complex.I : ℂ) else 0
  let x : Matrix (Fin 2) (Fin 2) ℂ :=
    (1 / 2 : ℂ) • Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then -Complex.I else 1) else (if j = 0 then -1 else -Complex.I)
  have ha_mp : IsMoorePenroseInverse (a ^ 1) a' := by
    rw [pow_one, isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [a, a', Matrix.mul_apply, Matrix.star_apply]
  have ha_dz : IsDrazinInverseOf (a ^ 1) a' 1 := by
    rw [pow_one]
    refine isDrazinInverseOf_iff.mpr ⟨?_, ?_, ?_⟩
    · change a * a' = a' * a
      ext i j; fin_cases i <;> fin_cases j <;> simp [a, a', Matrix.mul_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [a, a', Matrix.mul_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [a, a', Matrix.mul_apply]
  have ha_dmp : IsStarDMP a :=
    isStarDMP_iff.mpr ⟨1, le_rfl, ha_mp.isMoorePenroseInvertible, ⟨a', ha_dz⟩,
      ha_mp.eq_moorePenroseInverse.symm.trans ha_dz.eq_drazinInverse⟩
  have ha_pc : IsPseudoCoreInverseOf a a' 1 := by
    refine ⟨le_rfl, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [a, a', pow_succ, Matrix.mul_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [a, a', sq, Matrix.mul_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [a, a', Matrix.mul_apply, Matrix.star_apply]
  have ha_inv_eq : pseudoCoreInverse a = a' := ha_pc.eq_pseudoCoreInverse.symm
  have hb_sq : b ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b, sq, Matrix.mul_apply]
  have hb_pc : IsPseudoCoreInverseOf b 0 2 := by
    refine ⟨by decide, ?_, by simp, by simp⟩
    simp [pow_succ, hb_sq]
  have hab_pc_unit : 1 + pseudoCoreInverse a * b = 1 := by
    rw [ha_inv_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [a', b, Matrix.mul_apply]
  have hnot_comm : a * b ≠ b * a := by
    intro h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) h
    simp [a, b, Matrix.mul_apply] at h10
    exact Complex.I_ne_zero h10.symm
  have hx_core : IsCoreInverseOf (a + b) x := by
    rw [isCoreInverseOf_iff_three_eqs]
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [a, b, x, Matrix.mul_apply, Matrix.star_apply, one_div] <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [a, b, x, sq, Matrix.mul_apply, one_div] <;>
        ring_nf; simp [Complex.I_sq]; ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [a, b, x, sq, Matrix.mul_apply, one_div] <;>
        ring_nf <;> simp [Complex.I_sq] <;> ring
  have hx_pc : IsPseudoCoreInvertible (a + b) :=
    ⟨x, 1, isCoreInverseOf_iff_isPseudoCoreInverseOf_one.mp hx_core⟩
  refine ⟨a, b, rfl, rfl, ha_dmp, ⟨0, 2, hb_pc⟩, hb_pc.eq_pseudoCoreInverse.symm, ?_, hnot_comm,
    ⟨x, hx_core⟩, hx_pc⟩
  rw [hab_pc_unit]
  exact ⟨1, 1, by simp⟩

private def shiftFun (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => f n

private lemma memℓp_shiftFun (f : lp (fun _ : ℕ ↦ ℂ) 2) : Memℓp (shiftFun f) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  refine (summable_nat_add_iff 1).mp ?_
  simpa [shiftFun] using (lp.memℓp f).summable hp

private noncomputable def l2RightShift :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨shiftFun f, memℓp_shiftFun f⟩
      map_add' := fun f g ↦ lp.ext <| funext fun n ↦ by
        change shiftFun (⇑(f + g)) n = shiftFun f n + shiftFun g n
        rcases n with _ | k <;> simp [shiftFun]
      map_smul' := fun c f ↦ lp.ext <| funext fun n ↦ by
        change shiftFun (⇑(c • f)) n = c * shiftFun f n
        rcases n with _ | k <;> simp [shiftFun] }
    1
    (fun f ↦ by
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      rw [one_mul]
      refine lp.norm_le_of_tsum_le hp (norm_nonneg f) ?_
      have hs : Summable fun n : ℕ ↦ ‖shiftFun f n‖ ^ (2 : ℝ≥0∞).toReal :=
        (memℓp_shiftFun f).summable hp
      change (∑' n : ℕ, ‖shiftFun f n‖ ^ (2 : ℝ≥0∞).toReal) ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal
      rw [hs.tsum_eq_zero_add, lp.norm_rpow_eq_tsum hp f]
      simp [shiftFun])

@[simp]
private lemma l2RightShift_apply_zero (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    l2RightShift f 0 = 0 := by rfl

@[simp]
private lemma l2RightShift_apply_succ (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    l2RightShift f (n + 1) = f n := by rfl

private def evenProjFun (f : ℕ → ℂ) : ℕ → ℂ := fun n ↦ if Even n then f n else 0

private lemma memℓp_evenProjFun (f : lp (fun _ : ℕ ↦ ℂ) 2) : Memℓp (evenProjFun f) 2 :=
  (lp.memℓp f).mono' fun n ↦ by dsimp [evenProjFun]; split_ifs <;> simp

private noncomputable def l2EvenProj :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨evenProjFun f, memℓp_evenProjFun f⟩
      map_add' := fun f g ↦ lp.ext <| funext fun n ↦ by
        change evenProjFun (⇑(f + g)) n = evenProjFun f n + evenProjFun g n
        by_cases hn : Even n <;> simp [evenProjFun, hn]
      map_smul' := fun c f ↦ lp.ext <| funext fun n ↦ by
        change evenProjFun (⇑(c • f)) n = c * evenProjFun f n
        by_cases hn : Even n <;> simp [evenProjFun, hn] }
    1
    (fun f ↦ by
      rw [one_mul]
      exact lp.norm_mono (by positivity) fun n ↦ by dsimp [evenProjFun]; split_ifs <;> simp)

@[simp]
private lemma l2EvenProj_apply (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    l2EvenProj f n = if Even n then f n else 0 := by rfl

private lemma l2RightShift_pow_lt :
    ∀ k (g : lp (fun _ : ℕ ↦ ℂ) 2) i, i < k → (l2RightShift ^ k) g i = 0
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, g, 0, _ => by
    rw [pow_succ']
    change l2RightShift ((l2RightShift ^ k) g) 0 = 0
    exact l2RightShift_apply_zero _
  | k + 1, g, j + 1, hj => by
    rw [pow_succ']
    change l2RightShift ((l2RightShift ^ k) g) (j + 1) = 0
    rw [l2RightShift_apply_succ]
    exact l2RightShift_pow_lt k g j (Nat.succ_lt_succ_iff.mp hj)

private lemma l2RightShift_pow_single_zero :
    ∀ k : ℕ, (l2RightShift ^ k) (lp.single 2 0 (1 : ℂ)) = lp.single 2 k (1 : ℂ)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ']
    change l2RightShift ((l2RightShift ^ k) (lp.single 2 0 (1 : ℂ))) =
      lp.single 2 (k + 1) (1 : ℂ)
    rw [l2RightShift_pow_single_zero k]
    apply lp.ext
    ext n
    rcases n with _ | m
    · simp [lp.single_apply]
    · simp [lp.single_apply, Pi.single_apply]

/-- Non-commuting counterexample on `lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2`:
splitting the unilateral right shift `S` as `a + b` with `a = S * P_even` and
`b = S * (1 - P_even)` gives `IsStarDMP a` (`a ^ 2 = 0`), `IsPseudoCoreInvertible b`
(`b ^ 2 = 0`), `IsPseudoCoreInvertible (1 + pseudoCoreInverse a * b)` (`1 + 0 * b = 1`),
`a * b ≠ b * a`, and `¬ IsPseudoCoreInvertible (a + b)`, showing that the commutativity
hypotheses cannot be omitted when characterizing pseudo-core invertibility of `a + b` via
`1 + pseudoCoreInverse a * b`. -/
theorem exists_not_isPseudoCoreInvertible_add_of_not_commute_l2 :
    ∃ a b : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      IsStarDMP a ∧ IsPseudoCoreInvertible b ∧
        IsPseudoCoreInvertible (1 + pseudoCoreInverse a * b) ∧
        a * b ≠ b * a ∧ ¬ IsPseudoCoreInvertible (a + b) := by
  let a := l2RightShift * l2EvenProj
  let b := l2RightShift * (1 - l2EvenProj)
  have ha_sq : a ^ 2 = 0 := by
    ext f n
    rcases n with _ | _ | m
    · simp [a, sq]
    · simp [a, sq]
    · by_cases hm : Even m <;> simp [a, sq, Nat.even_add_one, hm]
  have hb_sq : b ^ 2 = 0 := by
    ext f n
    rcases n with _ | _ | m
    · simp [b, sq]
    · simp [b, sq]
    · by_cases hm : Even m <;> simp [b, sq, Nat.even_add_one, hm]
  have ha_dmp : IsStarDMP a := by
    rw [isStarDMP_iff]
    refine ⟨2, by decide, ⟨0, ?_⟩, ⟨0, ?_⟩, ?_⟩
    · simp [isMoorePenroseInverse_iff, ha_sq]
    · simp [isDrazinInverseOf_iff, ha_sq]
    · have hmp : IsMoorePenroseInverse (a ^ 2) 0 := by simp [isMoorePenroseInverse_iff, ha_sq]
      have hdz : IsDrazinInverseOf (a ^ 2) 0 1 := by simp [isDrazinInverseOf_iff, ha_sq]
      exact hmp.eq_moorePenroseInverse.symm.trans hdz.eq_drazinInverse
  have ha_pc0 : pseudoCoreInverse a = 0 := by
    have hpc : IsPseudoCoreInverseOf a 0 2 := by
      refine ⟨by decide, ?_, by simp, by simp⟩
      simp [pow_succ, ha_sq]
    exact hpc.eq_pseudoCoreInverse.symm
  have hb_pc : IsPseudoCoreInvertible b := by
    refine ⟨0, 2, by decide, ?_, by simp, by simp⟩
    simp [pow_succ, hb_sq]
  have hab_1 : IsPseudoCoreInvertible (1 + pseudoCoreInverse a * b) := by
    rw [ha_pc0, zero_mul, add_zero]
    exact ⟨1, 1, by simp⟩
  have hnot_comm : a * b ≠ b * a := by
    intro h
    have hval := congrArg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
      T (lp.single 2 1 (1 : ℂ)) 3) h
    simp [a, b, lp.single_apply] at hval
  have hnot_shift : ¬ IsPseudoCoreInvertible (a + b) := by
    have hsum : a + b = l2RightShift := by
      rw [← mul_add, add_sub_cancel, mul_one]
    rw [hsum]
    intro hpc
    obtain ⟨x, k, hx⟩ := hpc.isDrazinInvertible
    have hpow := hx.pow_succ_mul_eq_pow (n := k) le_rfl
    have heval := congrArg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
      T (lp.single 2 0 (1 : ℂ)) k) hpow
    change (l2RightShift ^ (k + 1)) (x (lp.single 2 0 (1 : ℂ))) k =
      (l2RightShift ^ k) (lp.single 2 0 (1 : ℂ)) k at heval
    rw [l2RightShift_pow_lt (k + 1) _ k (Nat.lt_succ_self k), l2RightShift_pow_single_zero,
      lp.single_apply_self] at heval
    exact zero_ne_one heval
  exact ⟨a, b, ha_dmp, hb_pc, hab_1, hnot_comm, hnot_shift⟩

/-- Non-`*-DMP` witness on `lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2`:
`a = rankOne ℂ e₀ (e₀ + e₁)` and `b = 1` are commuting pseudo-core invertible operators
(`star a * b = b * star a`) with `a * pseudoCoreInverse a ≠ pseudoCoreInverse a * a` (hence
`¬ IsStarDMP a`), while `a + b` and `1 + pseudoCoreInverse a * b` are both pseudo-core invertible
with `drazinSpectralIdempotent a * pseudoCoreInverse (a + b) * a * pseudoCoreInverse a = 0`. -/
theorem exists_thm3_1_nonStarDMP_l2_witness :
    ∃ a b : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      IsPseudoCoreInvertible a ∧ IsPseudoCoreInvertible b ∧
        a * b = b * a ∧ star a * b = b * star a ∧
        a * pseudoCoreInverse a ≠ pseudoCoreInverse a * a ∧ ¬ IsStarDMP a ∧
        IsPseudoCoreInvertible (a + b) ∧
        drazinSpectralIdempotent a * pseudoCoreInverse (a + b) * a * pseudoCoreInverse a = 0 ∧
        IsPseudoCoreInvertible (1 + pseudoCoreInverse a * b) := by
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  let e₁ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 1 (1 : ℂ)
  let a := InnerProductSpace.rankOne ℂ e₀ (e₀ + e₁)
  let P₀ := InnerProductSpace.rankOne ℂ e₀ e₀
  let b : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := 1
  have he00 : inner ℂ e₀ e₀ = (1 : ℂ) := by
    rw [lp.inner_single_left, lp.single_apply_self]; simp
  have he10 : inner ℂ e₁ e₀ = (0 : ℂ) := by
    rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne (by decide : (1 : ℕ) ≠ 0)]
    simp
  have he01_0 : inner ℂ (e₀ + e₁) e₀ = (1 : ℂ) := by
    rw [inner_add_left, he00, he10, add_zero]
  have ha_sq : a ^ 2 = a := by
    change a ∘L a = a
    rw [InnerProductSpace.rankOne_comp_rankOne, he01_0, one_smul]
  have hP0_sq : P₀ ^ 2 = P₀ := by
    change P₀ ∘L P₀ = P₀
    rw [InnerProductSpace.rankOne_comp_rankOne, he00, one_smul]
  have haP0 : a * P₀ = P₀ := by
    change a ∘L P₀ = P₀
    rw [InnerProductSpace.rankOne_comp_rankOne, he01_0, one_smul]
  have hP0a : P₀ * a = a := by
    change P₀ ∘L a = a
    rw [InnerProductSpace.rankOne_comp_rankOne, he00, one_smul]
  have ha_core : IsCoreInverseOf a P₀ := by
    rw [isCoreInverseOf_iff_three_eqs]
    refine ⟨?_, ?_, ?_⟩
    · rw [haP0, ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
    · rw [ha_sq, hP0a]
    · rw [sq, ← mul_assoc, haP0, ← sq P₀, hP0_sq]
  have ha_pc : IsPseudoCoreInvertible a :=
    ⟨P₀, 1, isCoreInverseOf_iff_isPseudoCoreInverseOf_one.mp ha_core⟩
  have ha_pc_eq : pseudoCoreInverse a = P₀ :=
    (isCoreInverseOf_iff_isPseudoCoreInverseOf_one.mp ha_core).eq_pseudoCoreInverse.symm
  have hb_pc : IsPseudoCoreInvertible b := ⟨1, 1, by simp [b]⟩
  have hnot_comm_inv : a * pseudoCoreInverse a ≠ pseudoCoreInverse a * a := by
    intro h
    rw [ha_pc_eq, haP0, hP0a] at h
    have heval := congrArg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
      T e₁ 0) h
    have he0_1 : inner ℂ e₀ e₁ = (0 : ℂ) := by
      rw [lp.inner_single_right, lp.single_apply, Pi.single_eq_of_ne (by decide : (1 : ℕ) ≠ 0)]
      simp
    simp [P₀, a, InnerProductSpace.rankOne_apply, he0_1, e₀, e₁, lp.norm_single] at heval
  have hnot_dmp : ¬ IsStarDMP a :=
    fun hdmp ↦ hnot_comm_inv hdmp.mul_pseudoCoreInverse_eq
  have hw_unit : IsUnit (1 + P₀) := by
    refine ⟨⟨1 + P₀, 1 - (1 / 2 : ℂ) • P₀, ?_, ?_⟩, rfl⟩
    · rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, mul_smul_comm, ← sq P₀, hP0_sq]
      ext v i
      simp only [sub_apply, add_apply, one_apply_eq_self, smul_apply, lp.coeFn_sub, lp.coeFn_add,
        lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rw [mul_add, sub_mul, sub_mul, one_mul, one_mul, mul_one, smul_mul_assoc, ← sq P₀, hP0_sq]
      ext v i
      simp only [sub_apply, add_apply, one_apply_eq_self, smul_apply, lp.coeFn_sub, lp.coeFn_add,
        lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hw_pc : IsPseudoCoreInvertible (1 + pseudoCoreInverse a * b) := by
    rw [ha_pc_eq, mul_one]
    obtain ⟨y, hy⟩ := isCoreInvertible_of_isUnit hw_unit
    exact ⟨y, 1, isCoreInverseOf_iff_isPseudoCoreInverseOf_one.mp hy⟩
  have hpi_w : drazinSpectralIdempotent (1 + pseudoCoreInverse a * b) = 0 := by
    rw [ha_pc_eq, mul_one]
    exact hw_unit.drazinSpectralIdempotent_eq_zero
  have hthm := (isPseudoCoreInvertible_add_iff_of_commute ha_pc hb_pc
    (by simp [b]) (by simp [b])).mpr
    ⟨hw_pc, posDrazinIndex (1 + pseudoCoreInverse a * b), le_rfl, by simp [hpi_w]⟩
  exact ⟨a, b, ha_pc, hb_pc, (by simp [b]), (by simp [b]), hnot_comm_inv, hnot_dmp,
    hthm.1, hthm.2, hw_pc⟩

end Section3Witnesses

end Papers.arxiv_2209_10124
