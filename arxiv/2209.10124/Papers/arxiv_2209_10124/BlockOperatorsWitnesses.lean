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

public import Papers.arxiv_2209_10124.BlockOperators

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FinCases
import Papers.arxiv_2209_10124.HilbertDrazin

/-!
# Section 4 Counterexamples and Non-`*-DMP` Block-Operator Witnesses

Lean 4 formalization under standard Lean axioms of the compiling counterexamples and intended-domain
witnesses accompanying Section 4 of Huanyin Chen and Marjan Sheibani, *Pseudo core invertibility in
Banach \*-algebras and its applications* (`arXiv:2209.10124v1`,
`main.tex`), stated on `ContinuousLinearMap.blockOp` inside
`Papers.arxiv_2209_10124`.

## Main declarations

- `Papers.arxiv_2209_10124.exists_pseudoCoreInverse_star_ne_star_pseudoCoreInverse`: explicit
  `Matrix (Fin 2) (Fin 2) ℂ` witness showing `pseudoCoreInverse (star A) ≠
  star (pseudoCoreInverse A)` in general, motivating the direct Jacobson-lemma reduction of
  Corollary 4.2 (`main.tex`, lines 499–507).
- `Papers.arxiv_2209_10124.exists_thm4_3_adj_comm_fail`: explicit `WithLp 2 (ℂ × ℂ)`
  counterexample satisfying every hypothesis of Theorem 4.3 for which `star Q * P ≠ P * star Q`,
  refuting the intermediate commutation claim in the source proof of Theorem 4.3.
- `Papers.arxiv_2209_10124.exists_counterexample_literal_cor4_4`: Hilbert-space counterexample on
  `WithLp 2 (ℓ² × ℓ²)` refuting literal Corollary 4.4 even when `X = Y`.
- `Papers.arxiv_2209_10124.exists_section4_nonStarDMP_witness`: joint intended-domain cross-space
  (`Module.finrank ℂ X ≠ Module.finrank ℂ Y`, `¬ Nonempty (X ≃L[ℂ] Y)`) witness satisfying every
  hypothesis of Theorems 4.1 and 4.3 and Corollaries 4.2 and 4.4 with non-`*-DMP` entry `A`
  (`pseudoCoreIndex A = 2`, `A * pseudoCoreInverse A ≠ pseudoCoreInverse A * A`) and nonzero
  off-diagonal blocks `B`, `C` (`B ∘L C ≠ 0`, `C ∘L B = 1`).
- `Papers.arxiv_2209_10124.exists_not_cor4_6_nonCStar_starAlgebra`: non-`C*` finite-dimensional
  complex Banach `*-algebra` counterexample (`M₃(ℂ)` with `L²`-operator norm and conjugate-linear
  Krein involution `X* = G Xᴴ G`, `G = diag(1, 1, -1)`) satisfying every hypothesis of
  Corollary 4.6 as well as `IsDrazinInvertible M` and `IsPseudoCoreInvertible (star M)`, yet
  `¬ IsPseudoCoreInvertible M`.

## Source correspondence

- `main.tex`:
  - Section 4, Corollary 4.2 adjoint-duality benchmark (lines 496–507):
    `exists_pseudoCoreInverse_star_ne_star_pseudoCoreInverse`.
  - Section 4, Theorem 4.3 proof check (lines 524–558):
    `exists_thm4_3_adj_comm_fail`.
  - Section 4, Corollary 4.4 literal statement (line 609):
    `exists_counterexample_literal_cor4_4`.
  - Section 4, Theorems 4.1 & 4.3 joint non-vacuity (lines 450, 511):
    `exists_section4_nonStarDMP_witness`.
  - Section 4, Corollary 4.6 non-`C*` necessity (lines 497, 507, 655–656):
    `exists_not_cor4_6_nonCStar_starAlgebra`.

## Formalization Notes

- Discharges the Section 4 source discrepancies recorded in
  `Papers/arxiv_2209_10124/BlockOperators.lean`
  and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2209_10124

open scoped InnerProductSpace ENNReal
open StarRing StarProjectionCorner ContinuousLinearMap

section Section4Witnesses

/-- Counterexample showing that `pseudoCoreInverse (star A) ≠ star (pseudoCoreInverse A)` in
`Matrix (Fin 2) (Fin 2) ℂ`: `A = [[1, 1], [0, 0]]` is core invertible with
`pseudoCoreInverse A = [[1, 0], [0, 0]]`, whereas
`pseudoCoreInverse (star A) = (1 / 2) [[1, 1], [1, 1]] ≠ star (pseudoCoreInverse A)`. -/
theorem exists_pseudoCoreInverse_star_ne_star_pseudoCoreInverse :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      IsPseudoCoreInvertible A ∧
        pseudoCoreInverse (star A) ≠ star (pseudoCoreInverse A) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 then 1 else 0
  let X : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let Y : Matrix (Fin 2) (Fin 2) ℂ :=
    (1 / 2 : ℂ) • Matrix.of fun _ _ ↦ (1 : ℂ)
  have hAX : IsPseudoCoreInverseOf A X 1 := by
    refine ⟨le_rfl, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A, X, sq, Matrix.mul_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A, X, sq, Matrix.mul_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, X, Matrix.mul_apply, Matrix.star_apply]
  have hAY : IsPseudoCoreInverseOf (star A) Y 1 := by
    refine ⟨le_rfl, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Y, sq, Matrix.mul_apply, Matrix.star_apply, one_div]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Y, sq, Matrix.mul_apply, Matrix.star_apply, one_div]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Y, Matrix.mul_apply, Matrix.star_apply, one_div]
  refine ⟨A, ⟨X, 1, hAX⟩, fun heq ↦ ?_⟩
  rw [← hAX.eq_pseudoCoreInverse, ← hAY.eq_pseudoCoreInverse] at heq
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) heq
  simp [X, Y, Matrix.star_apply] at h01

/-- Counterexample showing that `star Q * P ≠ P * star Q` can hold for `P = blockOp A 0 0 D` and
`Q = blockOp 0 B C 0` even when `A`, `D`, `B ∘L C`, and `C ∘L B` are pseudo-core invertible,
`A ∘L B = B ∘L D`, `D ∘L C = C ∘L A`, `B.adjoint ∘L A = D ∘L B.adjoint`, and
`B ∘L pseudoCoreInverse (C ∘L B) ∘L D ∘L C ∘L pseudoCoreInverse (B ∘L C) ∘L A` is nilpotent,
taking `X = Y = WithLp 2 (ℂ × ℂ)`, `A = D = C = blockOp 1 1 0 0`, and `B = 0`. -/
theorem exists_thm4_3_adj_comm_fail :
    ∃ (E : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)),
      let A := E
      let B := (0 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ))
      let C := E
      let D := E
      let P := blockOp A 0 0 D
      let Q := blockOp 0 B C 0
      IsPseudoCoreInvertible A ∧ IsPseudoCoreInvertible D ∧
        IsPseudoCoreInvertible (B ∘L C) ∧ IsPseudoCoreInvertible (C ∘L B) ∧
        A ∘L B = B ∘L D ∧ D ∘L C = C ∘L A ∧ B.adjoint ∘L A = D ∘L B.adjoint ∧
        IsNilpotent (B ∘L pseudoCoreInverse (C ∘L B) ∘L D ∘L C ∘L
          pseudoCoreInverse (B ∘L C) ∘L A) ∧
        star Q * P ≠ P * star Q := by
  let E : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
    blockOp (1 : ℂ →L[ℂ] ℂ) 1 0 0
  have hadj1 : (1 : ℂ →L[ℂ] ℂ).adjoint = 1 := by rw [← star_eq_adjoint, star_one]
  have hE_idem : IsIdempotentElem E := by
    change blockOp (1 : ℂ →L[ℂ] ℂ) 1 0 0 * blockOp 1 1 0 0 = _
    rw [blockOp_mul_blockOp]
    simp [E, ← mul_def]
  have hE_pc : IsPseudoCoreInvertible E :=
    isDrazinInvertible_iff_isPseudoCoreInvertible.mp hE_idem.isDrazinInvertible
  refine ⟨E, hE_pc, hE_pc, ⟨0, 1, by simp⟩, ⟨0, 1, by simp⟩, by simp, rfl, by simp,
    ⟨1, by simp⟩, fun heq ↦ ?_⟩
  have hE_adj : E.adjoint = blockOp (1 : ℂ →L[ℂ] ℂ) 0 1 0 := by
    simp [E, adjoint_blockOp, hadj1]
  have h1 : E.adjoint ∘L E = blockOp (1 : ℂ →L[ℂ] ℂ) 1 1 1 := by
    change E.adjoint * E = _
    rw [hE_adj, blockOp_mul_blockOp]
    simp [← mul_def]
  have h2 : E ∘L E.adjoint = blockOp (2 : ℂ →L[ℂ] ℂ) 0 0 0 := by
    change E * E.adjoint = _
    rw [hE_adj, blockOp_mul_blockOp]
    simp [← mul_def, one_add_one_eq_two]
  rw [star_blockOp, map_zero, star_zero, blockOp_mul_blockOp, blockOp_mul_blockOp] at heq
  simp only [zero_comp, comp_zero, add_zero, zero_add, h1, h2, blockOp_eq_iff] at heq
  have h12 := congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) heq.2.1.2.1
  simp at h12

private lemma l2DiagOp_memℓp (w : ℕ → ℂ) (C : ℝ) (hw : ∀ n, ‖w n‖ ≤ C)
    (f : lp (fun _ : ℕ ↦ ℂ) 2) : Memℓp (fun n ↦ w n * f n) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (((lp.memℓp f).summable hp).mul_left (C ^ 2))
  have hrw : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  rw [hrw, Real.rpow_natCast, Real.rpow_natCast, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hw n) 2) (sq_nonneg _)

private noncomputable def l2DiagOp (w : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ n, ‖w n‖ ≤ C) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun n ↦ w n * f n, l2DiagOp_memℓp w C hw f⟩
      map_add' := fun f g ↦ lp.ext <| funext fun n ↦ by simp [mul_add]; rfl
      map_smul' := fun c f ↦ lp.ext <| funext fun n ↦ by simp [mul_left_comm] }
    C
    (fun f ↦ by
      have hnorm : ‖(⟨fun n ↦ w n * f n, l2DiagOp_memℓp w C hw f⟩ :
          lp (fun _ : ℕ ↦ ℂ) 2)‖ ≤ ‖(C : ℂ) • f‖ := by
        refine lp.norm_mono (by positivity) fun n ↦ ?_
        change ‖w n * f n‖ ≤ ‖((C : ℂ) • f) n‖
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right (hw n) (norm_nonneg _)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC] at hnorm
      exact hnorm)

@[simp]
private lemma l2DiagOp_apply (w : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ n, ‖w n‖ ≤ C)
    (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) : l2DiagOp w C hC hw f n = w n * f n := rfl

private lemma not_isPseudoCoreInvertible_cor44_block (w : ℕ → ℂ)
    (hw : ∀ n : ℕ, w n = (n + 1 : ℂ) / (n + 2 : ℂ)) (hw_le : ∀ n : ℕ, ‖w n‖ ≤ 1) :
    let T := l2DiagOp w 1 zero_le_one hw_le
    let X := WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)
    ¬ IsPseudoCoreInvertible
        (blockOp (1 : X →L[ℂ] X) (blockOp 0 1 0 0 : X →L[ℂ] X)
          (blockOp 0 0 T 0 : X →L[ℂ] X) 1) := by
  intro T X hM_pc
  let A : X →L[ℂ] X := 1
  let D : X →L[ℂ] X := 1
  let B : X →L[ℂ] X := blockOp 0 1 0 0
  let C : X →L[ℂ] X := blockOp 0 0 T 0
  set M := blockOp A B C D
  obtain ⟨Z, k, hZ⟩ := isDrazinInvertible_iff_isPseudoCoreInvertible.mpr hM_pc
  have hM_inj : Function.Injective M := by
    intro z₁ z₂ hz
    rw [← sub_eq_zero, ← map_sub] at hz
    set d := z₁ - z₂
    have hf1 : d.fst.fst + d.snd.snd = 0 := by
      simpa [M, A, B, C, D, X] using congrArg (fun u ↦ u.fst.fst) hz
    have hf2 : d.fst.snd = 0 := by
      simpa [M, A, B, C, D, X] using congrArg (fun u ↦ u.fst.snd) hz
    have hs1 : d.snd.fst = 0 := by
      simpa [M, A, B, C, D, X] using congrArg (fun u ↦ u.snd.fst) hz
    have hs2 : T d.fst.fst + d.snd.snd = 0 := by
      simpa [M, A, B, C, D, X] using congrArg (fun u ↦ u.snd.snd) hz
    have hd11 : d.fst.fst = 0 := by
      ext n
      have hn := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f n) (by
        calc (1 - T) d.fst.fst
            = (d.fst.fst + d.snd.snd) - (T d.fst.fst + d.snd.snd) := by simp [sub_apply]
          _ = 0 := by rw [hf1, hs2, sub_self])
      simp only [sub_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply, T, l2DiagOp_apply,
        lp.coeFn_zero, Pi.zero_apply] at hn
      have hcoeff : (1 : ℂ) - w n ≠ 0 := by
        have hne : (n + 2 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
        rw [show (1 : ℂ) - w n = 1 / (n + 2 : ℂ) by rw [hw n]; field_simp [hne]; ring]
        exact one_div_ne_zero hne
      rw [← one_sub_mul] at hn
      exact (mul_eq_zero.mp hn).resolve_left hcoeff
    have hd22 : d.snd.snd = 0 := by rw [hd11, zero_add] at hf1; exact hf1
    have hd0 : d = 0 := WithLp.ofLp_injective 2 <| Prod.ext
      (WithLp.ofLp_injective 2 (Prod.ext hd11 hf2))
      (WithLp.ofLp_injective 2 (Prod.ext hs1 hd22))
    exact sub_eq_zero.mp hd0
  have hpow_inj : ∀ r : ℕ, Function.Injective (M ^ r) := fun r ↦ by
    induction r with
    | zero => intro x y h; exact h
    | succ r ih => intro x y h; exact ih (hM_inj (by simpa [pow_succ', mul_def] using h))
  have hMZ : M * Z = 1 := by
    ext z
    refine hpow_inj k ?_
    calc (M ^ k) ((M * Z) z) = (M ^ k * (M * Z)) z := rfl
      _ = (M ^ k * Z * M) z := by rw [hZ.1.eq, mul_assoc]
      _ = (M ^ k) z := by rw [hZ.pow_mul_self]
      _ = (M ^ k) ((1 : WithLp 2 (X × X) →L[ℂ] WithLp 2 (X × X)) z) := rfl
  let f0Fun : ℕ → ℂ := fun n ↦ (1 : ℂ) / (n + 1 : ℂ)
  have hf0_mem : Memℓp f0Fun 2 := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [memℓp_gen_iff hp]
    have hs : Summable fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ (2 : ℕ) :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    refine hs.congr fun n ↦ ?_
    have hrw : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
    have hn : ‖(n + 1 : ℂ)‖ = ((n + 1 : ℕ) : ℝ) := by
      rw [show (n + 1 : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    rw [hrw, Real.rpow_natCast]
    simp [f0Fun, hn, one_div]
  let f0 : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨f0Fun, hf0_mem⟩
  let target : WithLp 2 (X × X) := WithLp.toLp 2 (WithLp.toLp 2 (f0, 0), 0)
  let z := Z target
  have hz : M z = target := by
    have h := congrArg (fun L : WithLp 2 (X × X) →L[ℂ] WithLp 2 (X × X) ↦ L target) hMZ
    simpa [mul_def] using h
  have hz1 : z.fst.fst + z.snd.snd = f0 := by
    simpa [M, A, B, C, D, X, target] using congrArg (fun u ↦ u.fst.fst) hz
  have hz4 : T z.fst.fst + z.snd.snd = 0 := by
    simpa [M, A, B, C, D, X, target] using congrArg (fun u ↦ u.snd.snd) hz
  have hdiff : (1 - T) z.fst.fst = f0 := by
    calc (1 - T) z.fst.fst
        = (z.fst.fst + z.snd.snd) - (T z.fst.fst + z.snd.snd) := by simp [sub_apply]
      _ = f0 := by rw [hz1, hz4, sub_zero]
  have hcoord : ∀ n : ℕ, 1 ≤ ‖z.fst.fst n‖ ^ (2 : ℝ≥0∞).toReal := fun n ↦ by
    have hn := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f n) hdiff
    simp only [sub_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply, T, l2DiagOp_apply,
      f0, f0Fun] at hn
    have h1 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h2 : (n + 2 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    have hval : z.fst.fst n = (n + 2 : ℂ) / (n + 1 : ℂ) := by
      rw [show z.fst.fst n - w n * z.fst.fst n =
        (1 / (n + 2 : ℂ)) * z.fst.fst n by rw [hw n]; field_simp [h2]; ring] at hn
      calc z.fst.fst n
          = (n + 2 : ℂ) * ((1 / (n + 2 : ℂ)) * z.fst.fst n) := by field_simp [h2]
        _ = (n + 2 : ℂ) / (n + 1 : ℂ) := by rw [hn]; ring
    have hge : (1 : ℝ) ≤ ‖z.fst.fst n‖ := by
      have ha : ‖(n + 1 : ℂ)‖ = (n : ℝ) + 1 := by
        rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hb : ‖(n + 2 : ℂ)‖ = (n : ℝ) + 2 := by
        rw [show (n + 2 : ℂ) = ((n + 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hval, norm_div, ha, hb, le_div_iff₀ (by positivity)]
      linarith
    have hrw : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
    rw [hrw, Real.rpow_natCast]
    nlinarith
  have htend := ((lp.memℓp z.fst.fst).summable
    (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).tendsto_atTop_zero
  have hev := htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  linarith [hN N le_rfl, hcoord N]

/-- Hilbert-space counterexample showing that swapping `B ∘L C` and `C ∘L B` fails even for
`X = Y`: on `X = WithLp 2 (ℓ² × ℓ²)`, taking `A = D = 1`, `B = blockOp 0 1 0 0`, and
`C = blockOp 0 0 T 0` with `(T f)(n) = ((n + 1) / (n + 2)) f(n)` satisfies `A ∘L B = B ∘L D`,
`D ∘L C = C ∘L A`, `C.adjoint ∘L A = D ∘L C.adjoint`, pseudo-core invertibility of `A`, `D`,
`B ∘L C`, and `C ∘L B`, and
`A ∘L pseudoCoreInverse (C ∘L B) ∘L B ∘L D ∘L pseudoCoreInverse (B ∘L C) ∘L C = 0`, yet
`blockOp A B C D` is injective and not surjective, hence not pseudo-core invertible. -/
theorem exists_counterexample_literal_cor4_4 :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X) (_ : CompleteSpace X)
      (A B C D : X →L[ℂ] X),
      IsPseudoCoreInvertible A ∧ IsPseudoCoreInvertible D ∧
        IsPseudoCoreInvertible (B ∘L C) ∧ IsPseudoCoreInvertible (C ∘L B) ∧
        A ∘L B = B ∘L D ∧ D ∘L C = C ∘L A ∧ C.adjoint ∘L A = D ∘L C.adjoint ∧
        IsNilpotent (A ∘L pseudoCoreInverse (C ∘L B) ∘L B ∘L D ∘L
          pseudoCoreInverse (B ∘L C) ∘L C) ∧
        ¬ IsPseudoCoreInvertible (blockOp A B C D) := by
  let w : ℕ → ℂ := fun n ↦ (n + 1 : ℂ) / (n + 2 : ℂ)
  let wInv : ℕ → ℂ := fun n ↦ (n + 2 : ℂ) / (n + 1 : ℂ)
  have hw_le : ∀ n : ℕ, ‖w n‖ ≤ 1 := fun n ↦ by
    have h1 : ‖(n + 1 : ℂ)‖ = (n : ℝ) + 1 := by
      rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2 : ‖(n + 2 : ℂ)‖ = (n : ℝ) + 2 := by
      rw [show (n + 2 : ℂ) = ((n + 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [show w n = (n + 1 : ℂ) / (n + 2 : ℂ) from rfl, norm_div, h1, h2]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hwInv_le : ∀ n : ℕ, ‖wInv n‖ ≤ 2 := fun n ↦ by
    have h1 : ‖(n + 1 : ℂ)‖ = (n : ℝ) + 1 := by
      rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2 : ‖(n + 2 : ℂ)‖ = (n : ℝ) + 2 := by
      rw [show (n + 2 : ℂ) = ((n + 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [show wInv n = (n + 2 : ℂ) / (n + 1 : ℂ) from rfl, norm_div, h1, h2,
      div_le_iff₀ (by positivity)]
    linarith
  let T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := l2DiagOp w 1 zero_le_one hw_le
  let Tinv : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    l2DiagOp wInv 2 zero_le_two hwInv_le
  have hTTinv : T * Tinv = 1 := by
    ext f n
    have h1 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h2 : (n + 2 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    simp only [T, Tinv, mul_def, comp_apply, l2DiagOp_apply, one_apply_eq_self, w, wInv]
    field_simp [h1, h2]
  have hTinvT : Tinv * T = 1 := by
    ext f n
    have h1 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h2 : (n + 2 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    simp only [T, Tinv, mul_def, comp_apply, l2DiagOp_apply, one_apply_eq_self, w, wInv]
    field_simp [h1, h2]
  let X := WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)
  let A : X →L[ℂ] X := 1
  let D : X →L[ℂ] X := 1
  let B : X →L[ℂ] X := blockOp 0 1 0 0
  let C : X →L[ℂ] X := blockOp 0 0 T 0
  have hBC_core : IsCoreInverseOf (B ∘L C) (blockOp Tinv 0 0 0) := by
    have hBC_eq : B ∘L C = blockOp T 0 0 0 := by
      change B * C = _
      dsimp only [B, C, X]
      rw [blockOp_mul_blockOp]
      simp [one_def]
    rw [hBC_eq, isCoreInverseOf_iff_three_eqs]
    refine ⟨?_, ?_, ?_⟩
    · rw [blockOp_mul_blockOp, ← mul_def, hTTinv, star_blockOp]
      simp
    · rw [sq, blockOp_mul_blockOp, blockOp_mul_blockOp]
      simp [← mul_def, ← mul_assoc, hTinvT]
    · rw [sq, blockOp_mul_blockOp, blockOp_mul_blockOp]
      simp [← mul_def, ← mul_assoc, hTTinv]
  have hCB_core : IsCoreInverseOf (C ∘L B) (blockOp 0 0 0 Tinv) := by
    have hCB_eq : C ∘L B = blockOp 0 0 0 T := by
      change C * B = _
      dsimp only [B, C, X]
      rw [blockOp_mul_blockOp]
      simp [one_def]
    rw [hCB_eq, isCoreInverseOf_iff_three_eqs]
    refine ⟨?_, ?_, ?_⟩
    · rw [blockOp_mul_blockOp, star_blockOp]
      simp [← mul_def, hTTinv]
    · rw [sq, blockOp_mul_blockOp, blockOp_mul_blockOp]
      simp [← mul_def, ← mul_assoc, hTinvT]
    · rw [sq, blockOp_mul_blockOp, blockOp_mul_blockOp]
      simp [← mul_def, ← mul_assoc, hTTinv]
  have hCB_inv : pseudoCoreInverse (C ∘L B) = blockOp 0 0 0 Tinv :=
    (isCoreInverseOf_iff_isPseudoCoreInverseOf_one.mp hCB_core).eq_pseudoCoreInverse.symm
  have hprod_zero : A ∘L pseudoCoreInverse (C ∘L B) ∘L B ∘L D ∘L
      pseudoCoreInverse (B ∘L C) ∘L C = 0 := by
    have h1 : pseudoCoreInverse (C ∘L B) ∘L B = 0 := by
      rw [hCB_inv]
      change (blockOp 0 0 0 Tinv : X →L[ℂ] X) * B = 0
      dsimp only [B, X]
      rw [blockOp_mul_blockOp]; simp
    rw [← comp_assoc (pseudoCoreInverse (C ∘L B)), h1, zero_comp, comp_zero]
  exact ⟨X, inferInstance, inferInstance, inferInstance, A, B, C, D,
    ⟨1, 1, by simp [A]⟩, ⟨1, 1, by simp [D]⟩,
    ⟨blockOp Tinv 0 0 0, 1, isCoreInverseOf_iff_isPseudoCoreInverseOf_one.mp hBC_core⟩,
    ⟨blockOp 0 0 0 Tinv, 1, isCoreInverseOf_iff_isPseudoCoreInverseOf_one.mp hCB_core⟩,
    by ext z; simp [A, D], by ext z; simp [A, D], by ext z; simp [A, D],
    ⟨1, by rw [pow_one]; exact hprod_zero⟩,
    not_isPseudoCoreInvertible_cor44_block w (fun _ ↦ rfl) hw_le⟩

private lemma section4_witness_offDiag_nilpotent :
    let H2 := WithLp 2 (ℂ × ℂ)
    let X := WithLp 2 (H2 × H2)
    let Y := H2
    let E : H2 →L[ℂ] H2 := blockOp (1 : ℂ →L[ℂ] ℂ) 1 0 0
    let N : H2 →L[ℂ] H2 := blockOp (0 : ℂ →L[ℂ] ℂ) 1 0 0
    let A : X →L[ℂ] X := blockOp E 0 0 N
    let D : Y →L[ℂ] Y := N
    let B : Y →L[ℂ] X := WithLp.inrL 2 ℂ H2 H2
    let C : X →L[ℂ] Y := WithLp.sndL 2 ℂ H2 H2
    IsNilpotent (B ∘L pseudoCoreInverse (C ∘L B) ∘L D ∘L C ∘L
      pseudoCoreInverse (B ∘L C) ∘L A) := by
  intro H2 X Y E N A D B C
  have hN_sq : N ^ 2 = 0 := by rw [sq]; dsimp only [N, H2]; rw [blockOp_mul_blockOp]; simp
  have hBC_eq : B ∘L C = blockOp (0 : H2 →L[ℂ] H2) 0 0 1 := by
    dsimp only [B, C, X, Y, H2]
    refine ContinuousLinearMap.ext fun z ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp
  have hCB_eq : C ∘L B = 1 := by
    dsimp only [B, C, X, Y, H2]; rw [WithLp.sndL_comp_inrL]; rfl
  have h0_of : IsPseudoCoreInverseOf (0 : H2 →L[ℂ] H2) 0 1 := ⟨by decide, by simp, by simp, by simp⟩
  have h0 : pseudoCoreInverse (0 : H2 →L[ℂ] H2) = 0 := h0_of.eq_pseudoCoreInverse.symm
  have h1_of : IsPseudoCoreInverseOf (1 : H2 →L[ℂ] H2) 1 1 := ⟨le_rfl, by simp, by simp, by simp⟩
  have h1 : pseudoCoreInverse (1 : H2 →L[ℂ] H2) = 1 := h1_of.eq_pseudoCoreInverse.symm
  have hBC_inv : pseudoCoreInverse (B ∘L C) = blockOp (0 : H2 →L[ℂ] H2) 0 0 1 := by
    rw [hBC_eq, pseudoCoreInverse_blockDiag ⟨0, 1, by simp⟩ ⟨1, 1, by simp⟩, h0, h1]
  have hCB_inv : pseudoCoreInverse (C ∘L B) = 1 := by
    rw [hCB_eq]
    have hY_of : IsPseudoCoreInverseOf (1 : Y →L[ℂ] Y) 1 1 := ⟨le_rfl, by simp, by simp, by simp⟩
    exact hY_of.eq_pseudoCoreInverse.symm
  have hprod0 : B ∘L pseudoCoreInverse (C ∘L B) ∘L D ∘L C ∘L
      pseudoCoreInverse (B ∘L C) ∘L A = 0 := by
    rw [hBC_inv, hCB_inv]
    ext y
    simp only [comp_apply, zero_apply]
    have hC1 : C (blockOp (0 : H2 →L[ℂ] H2) 0 0 1 (A y)) = N (C y) := by
      dsimp only [A, C, D, N, X, Y, H2]; simp
    change B (N (C (blockOp (0 : H2 →L[ℂ] H2) 0 0 1 (A y)))) = 0
    rw [hC1]
    have hN2 : N (N (C y)) = 0 := by
      simpa [sq, mul_def] using congrArg (fun T : H2 →L[ℂ] H2 ↦ T (C y)) hN_sq
    rw [hN2, map_zero]
  exact ⟨1, by rw [pow_one, hprod0]⟩

/-- Intended-domain cross-space witness (`¬ Nonempty (X ≃L[ℂ] Y)`,
`Module.finrank ℂ X ≠ Module.finrank ℂ Y`) for block-operator pseudo-core invertibility with
non-`*-DMP` component `A` (`pseudoCoreIndex A = 2`,
`A * pseudoCoreInverse A ≠ pseudoCoreInverse A * A`) and nonzero off-diagonal blocks `B, C`
(`B ∘L C ≠ 0`, `C ∘L B = 1`). -/
theorem exists_section4_nonStarDMP_witness :
    ∃ (X Y : Type) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X) (_ : CompleteSpace X)
      (_ : NormedAddCommGroup Y) (_ : InnerProductSpace ℂ Y) (_ : CompleteSpace Y)
      (A : X →L[ℂ] X) (B : Y →L[ℂ] X) (C : X →L[ℂ] Y) (D : Y →L[ℂ] Y),
      ¬ Nonempty (X ≃L[ℂ] Y) ∧ Module.finrank ℂ X ≠ Module.finrank ℂ Y ∧
      A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0 ∧ B ∘L C ≠ 0 ∧ C ∘L B = 1 ∧
      ¬ IsStarDMP A ∧ A * pseudoCoreInverse A ≠ pseudoCoreInverse A * A ∧
      pseudoCoreIndex A = 2 ∧
      IsPseudoCoreInvertible A ∧ IsPseudoCoreInvertible D ∧
      IsPseudoCoreInvertible (B ∘L C) ∧ IsPseudoCoreInvertible (C ∘L B) ∧
      A ∘L B = B ∘L D ∧ D ∘L C = C ∘L A ∧
      A.adjoint ∘L B = B ∘L D.adjoint ∧ D.adjoint ∘L C = C ∘L A.adjoint ∧
      IsNilpotent (pseudoCoreInverse A ∘L B ∘L pseudoCoreInverse D ∘L C) ∧
      IsNilpotent (B ∘L pseudoCoreInverse (C ∘L B) ∘L D ∘L C ∘L
        pseudoCoreInverse (B ∘L C) ∘L A) ∧
      IsPseudoCoreInvertible (blockOp A B C D) := by
  let H2 := WithLp 2 (ℂ × ℂ)
  let X := WithLp 2 (H2 × H2)
  let Y := H2
  let E : H2 →L[ℂ] H2 := blockOp (1 : ℂ →L[ℂ] ℂ) 1 0 0
  let Epc : H2 →L[ℂ] H2 := blockOp (1 : ℂ →L[ℂ] ℂ) 0 0 0
  let N : H2 →L[ℂ] H2 := blockOp (0 : ℂ →L[ℂ] ℂ) 1 0 0
  let A : X →L[ℂ] X := blockOp E 0 0 N
  let D : Y →L[ℂ] Y := N
  let B : Y →L[ℂ] X := WithLp.inrL 2 ℂ H2 H2
  let C : X →L[ℂ] Y := WithLp.sndL 2 ℂ H2 H2
  have hE_pc_of : IsPseudoCoreInverseOf E Epc 1 := by
    refine ⟨le_rfl, ?_, ?_, ?_⟩
    · change Epc * E ^ 2 = E ^ 1
      dsimp only [E, Epc, H2]
      rw [sq, blockOp_mul_blockOp, blockOp_mul_blockOp]
      simp [← mul_def]
    · dsimp only [E, Epc, H2]
      rw [sq, blockOp_mul_blockOp, blockOp_mul_blockOp]
      simp [← mul_def]
    · change star (E * Epc) = E * Epc
      dsimp only [E, Epc, H2]
      rw [blockOp_mul_blockOp, star_blockOp]
      simp [← mul_def]
  have hN_sq : N ^ 2 = 0 := by
    rw [sq]; dsimp only [N, H2]; rw [blockOp_mul_blockOp]; simp
  have hN_pc_of : IsPseudoCoreInverseOf N 0 2 :=
    ⟨by decide, by simp [pow_succ, hN_sq], by simp, by simp⟩
  have hA_pc2_of : IsPseudoCoreInverseOf A (blockOp Epc 0 0 0) 2 := by
    have hE_m := hE_pc_of.mono (by decide : 1 ≤ 2)
    dsimp only [A, X, H2] at hE_m ⊢
    exact isPseudoCoreInverseOf_blockDiag hE_m hN_pc_of
  have hA_pc : IsPseudoCoreInvertible A := ⟨_, 2, hA_pc2_of⟩
  have hA_inv : pseudoCoreInverse A = blockOp Epc 0 0 0 := hA_pc2_of.eq_pseudoCoreInverse.symm
  have hA_ne : A ≠ 0 := fun h ↦ by
    have hv := congrArg (fun T : X →L[ℂ] X ↦
      (T (WithLp.toLp 2 (WithLp.toLp 2 ((1 : ℂ), 0), 0))).fst.fst) h
    dsimp only [A, E, X, H2] at hv
    simp at hv
  have hB_ne : B ≠ 0 := fun h ↦ by
    have hv := congrArg (fun T : Y →L[ℂ] X ↦ (T (WithLp.toLp 2 ((1 : ℂ), 0))).snd.fst) h
    dsimp only [B, X, Y, H2] at hv
    simp at hv
  have hC_ne : C ≠ 0 := fun h ↦ by
    have hv := congrArg (fun T : X →L[ℂ] Y ↦
      (T (WithLp.toLp 2 (0, WithLp.toLp 2 ((1 : ℂ), 0)))).fst) h
    dsimp only [C, X, Y, H2] at hv
    simp at hv
  have hD_ne : D ≠ 0 := fun h ↦ by
    have hv := congrArg (fun T : Y →L[ℂ] Y ↦ (T (WithLp.toLp 2 (0, (1 : ℂ)))).fst) h
    dsimp only [D, N, Y, H2] at hv
    simp at hv
  have hA_ncomm : A * pseudoCoreInverse A ≠ pseudoCoreInverse A * A := fun heq ↦ by
    rw [hA_inv] at heq
    have hv := congrArg (fun T : X →L[ℂ] X ↦
      (T (WithLp.toLp 2 (WithLp.toLp 2 (0, (1 : ℂ)), 0))).fst.fst) heq
    dsimp only [A, E, Epc, X, H2] at hv
    simp [blockOp_mul_blockOp, ← mul_def] at hv
  have hA_ndmp : ¬ IsStarDMP A := fun hdmp ↦ hA_ncomm hdmp.mul_pseudoCoreInverse_eq
  have hA_idx : pseudoCoreIndex A = 2 := by
    refine le_antisymm hA_pc2_of.pseudoCoreIndex_le ?_
    by_contra! hlt
    have h1 : pseudoCoreIndex A = 1 :=
      le_antisymm (Nat.lt_succ_iff.mp hlt) hA_pc.one_le_pseudoCoreIndex
    have hc := hA_pc.isPseudoCoreInverseOf_pseudoCoreInverse
    rw [h1, ← hA_pc2_of.eq_pseudoCoreInverse] at hc
    have hv := congrArg (fun T : X →L[ℂ] X ↦
      (T (WithLp.toLp 2 (WithLp.toLp 2 (0, 0), WithLp.toLp 2 (0, (1 : ℂ))))).snd.fst) hc.2.1
    dsimp only [A, N, X, H2] at hv
    simp at hv
  have hBC_eq : B ∘L C = blockOp (0 : H2 →L[ℂ] H2) 0 0 1 := by
    dsimp only [B, C, X, Y, H2]
    refine ContinuousLinearMap.ext fun z ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp
  have hCB_eq : C ∘L B = 1 := by
    dsimp only [B, C, X, Y, H2]; rw [WithLp.sndL_comp_inrL]; rfl
  have hBC_pc : IsPseudoCoreInvertible (B ∘L C) := by
    rw [hBC_eq]
    exact isPseudoCoreInvertible_blockDiag_iff.mpr ⟨⟨0, 1, by simp⟩, ⟨1, 1, by simp⟩⟩
  have hCB_pc : IsPseudoCoreInvertible (C ∘L B) := by
    rw [hCB_eq]; exact ⟨1, 1, by simp⟩
  have hAB : A ∘L B = B ∘L D := by
    refine ContinuousLinearMap.ext fun y ↦ ?_
    dsimp only [A, B, D, X, Y, H2]; simp
  have hDC : D ∘L C = C ∘L A := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    dsimp only [A, C, D, X, Y, H2]; simp
  have hB_adj : B.adjoint = C := WithLp.adjoint_inrL ℂ H2 H2
  have hC_adj : C.adjoint = B := WithLp.adjoint_sndL ℂ H2 H2
  have hABAdj : A.adjoint ∘L B = B ∘L D.adjoint := by
    rw [← hC_adj, ← adjoint_comp, ← adjoint_comp, hDC]
  have hDCAdj : D.adjoint ∘L C = C ∘L A.adjoint := by
    rw [← hB_adj, ← adjoint_comp, ← adjoint_comp, hAB]
  have hnil1 : IsNilpotent (pseudoCoreInverse A ∘L B ∘L pseudoCoreInverse D ∘L C) := by
    rw [hN_pc_of.eq_pseudoCoreInverse.symm]
    exact ⟨1, by simp⟩
  have hnil2 := section4_witness_offDiag_nilpotent
  have hdim_Y : Module.finrank ℂ Y = 2 := by
    dsimp only [Y, H2]
    rw [(WithLp.linearEquiv 2 ℂ (ℂ × ℂ)).finrank_eq, Module.finrank_prod,
      Module.finrank_self ℂ]
  have hdim_X : Module.finrank ℂ X = 4 := by
    dsimp only [X]
    rw [(WithLp.linearEquiv 2 ℂ (H2 × H2)).finrank_eq, Module.finrank_prod]
    change Module.finrank ℂ Y + Module.finrank ℂ Y = 4
    omega
  have hdim_ne : Module.finrank ℂ X ≠ Module.finrank ℂ Y := by omega
  have hno_equiv : ¬ Nonempty (X ≃L[ℂ] Y) := fun ⟨e⟩ ↦ hdim_ne e.toLinearEquiv.finrank_eq
  have hBC_ne : B ∘L C ≠ 0 := fun h ↦ by
    have hv := congrArg (fun T : X →L[ℂ] X ↦
      (T (WithLp.toLp 2 (0, WithLp.toLp 2 ((1 : ℂ), 0)))).snd.fst) h
    rw [hBC_eq] at hv
    dsimp only [X, H2] at hv
    simp at hv
  exact ⟨X, Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, A, B, C, D, hno_equiv, hdim_ne, hA_ne, hB_ne, hC_ne, hD_ne, hBC_ne, hCB_eq,
    hA_ndmp, hA_ncomm, hA_idx, hA_pc, ⟨_, 2, hN_pc_of⟩, hBC_pc, hCB_pc, hAB, hDC, hABAdj,
    hDCAdj, hnil1, hnil2,
    isPseudoCoreInvertible_blockOp_of_isNilpotent_pseudoCoreInverse_mul
      hA_pc ⟨_, 2, hN_pc_of⟩ hBC_pc hCB_pc hAB hDC hABAdj hDCAdj hnil1⟩

section NonCStarCounterexample

open scoped Matrix Matrix.Norms.L2Operator

private def kreinG : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, 1, (-1 : ℂ)]

private lemma kreinG_sq : kreinG * kreinG = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kreinG, Matrix.mul_apply, Fin.sum_univ_three]

private lemma kreinG_conjTranspose : kreinGᴴ = kreinG := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kreinG, Matrix.conjTranspose_apply]

@[ext]
private structure KreinMat3 where
  val : Matrix (Fin 3) (Fin 3) ℂ

@[instance_reducible]
private def ringKreinMat3 : Ring KreinMat3 where
  zero := ⟨0⟩
  one := ⟨1⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  mul a b := ⟨a.val * b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  npow n a := ⟨a.val ^ n⟩
  natCast n := ⟨n⟩
  intCast n := ⟨n⟩
  add_assoc a b c := congrArg KreinMat3.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg KreinMat3.mk (zero_add a.val)
  add_zero a := congrArg KreinMat3.mk (add_zero a.val)
  nsmul_zero a := congrArg KreinMat3.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg KreinMat3.mk (succ_nsmul a.val n)
  zsmul_zero' a := congrArg KreinMat3.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg KreinMat3.mk <| by
    change (Int.ofNat n.succ) • a.val = Int.ofNat n • a.val + a.val
    simp only [Int.ofNat_eq_natCast, natCast_zsmul, succ_nsmul]
  zsmul_neg' n a := congrArg KreinMat3.mk <| by
    change (Int.negSucc n) • a.val = -((Int.ofNat n.succ) • a.val)
    rw [Int.ofNat_eq_natCast, natCast_zsmul, negSucc_zsmul]
  neg_add_cancel a := congrArg KreinMat3.mk (neg_add_cancel a.val)
  add_comm a b := congrArg KreinMat3.mk (add_comm a.val b.val)
  sub_eq_add_neg a b := congrArg KreinMat3.mk (sub_eq_add_neg a.val b.val)
  mul_assoc a b c := congrArg KreinMat3.mk (mul_assoc a.val b.val c.val)
  zero_mul a := congrArg KreinMat3.mk (zero_mul a.val)
  mul_zero a := congrArg KreinMat3.mk (mul_zero a.val)
  one_mul a := congrArg KreinMat3.mk (one_mul a.val)
  mul_one a := congrArg KreinMat3.mk (mul_one a.val)
  npow_zero a := congrArg KreinMat3.mk (pow_zero a.val)
  npow_succ n a := congrArg KreinMat3.mk (pow_succ a.val n)
  left_distrib a b c := congrArg KreinMat3.mk (left_distrib a.val b.val c.val)
  right_distrib a b c := congrArg KreinMat3.mk (right_distrib a.val b.val c.val)
  natCast_zero := congrArg KreinMat3.mk Nat.cast_zero
  natCast_succ n := congrArg KreinMat3.mk (Nat.cast_succ n)
  intCast_ofNat n := congrArg KreinMat3.mk (Int.cast_natCast n)
  intCast_negSucc n := congrArg KreinMat3.mk (Int.cast_negSucc n)

private noncomputable local instance instNormedRingKreinMat3 : NormedRing KreinMat3 :=
  let _ : Ring KreinMat3 := ringKreinMat3
  let hom : KreinMat3 →+* Matrix (Fin 3) (Fin 3) ℂ :=
    { toFun := KreinMat3.val
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  NormedRing.induced KreinMat3 (Matrix (Fin 3) (Fin 3) ℂ) hom fun _ _ h ↦ KreinMat3.ext h

private local instance instStarRingKreinMat3 : StarRing KreinMat3 where
  star a := ⟨kreinG * a.valᴴ * kreinG⟩
  star_involutive a := KreinMat3.ext <| by
    change kreinG * (kreinG * a.valᴴ * kreinG)ᴴ * kreinG = a.val
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      kreinG_conjTranspose]
    calc kreinG * (kreinG * (a.val * kreinG)) * kreinG
        = (kreinG * kreinG) * a.val * (kreinG * kreinG) := by noncomm_ring
      _ = a.val := by rw [kreinG_sq, one_mul, mul_one]
  star_mul a b := KreinMat3.ext <| by
    change kreinG * (a.val * b.val)ᴴ * kreinG =
      (kreinG * b.valᴴ * kreinG) * (kreinG * a.valᴴ * kreinG)
    rw [Matrix.conjTranspose_mul]
    calc kreinG * (b.valᴴ * a.valᴴ) * kreinG
        = kreinG * b.valᴴ * (kreinG * kreinG) * a.valᴴ * kreinG := by
          rw [kreinG_sq]; simp only [mul_assoc, one_mul]
      _ = (kreinG * b.valᴴ * kreinG) * (kreinG * a.valᴴ * kreinG) := by noncomm_ring
  star_add a b := KreinMat3.ext <| by
    change kreinG * (a.val + b.val)ᴴ * kreinG =
      kreinG * a.valᴴ * kreinG + kreinG * b.valᴴ * kreinG
    rw [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]

private local instance instSMulComplexKreinMat3 : SMul ℂ KreinMat3 where
  smul c a := ⟨c • a.val⟩

private noncomputable local instance instNormedAlgebraComplexKreinMat3 :
    NormedAlgebra ℂ KreinMat3 where
  algebraMap :=
    { toFun := fun c ↦ ⟨algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) c⟩
      map_one' := KreinMat3.ext (map_one _)
      map_mul' := fun x y ↦ KreinMat3.ext (map_mul _ x y)
      map_zero' := KreinMat3.ext (map_zero _)
      map_add' := fun x y ↦ KreinMat3.ext (map_add _ x y) }
  smul_def' c x := KreinMat3.ext (Algebra.smul_def c x.val)
  commutes' c x := KreinMat3.ext (Algebra.commutes c x.val)
  norm_smul_le r x := by
    change ‖r • x.val‖ ≤ ‖r‖ * ‖x.val‖
    exact norm_smul_le r x.val

private local instance instStarModuleComplexKreinMat3 : StarModule ℂ KreinMat3 where
  star_smul c x := KreinMat3.ext <| by
    change kreinG * (c • x.val)ᴴ * kreinG = star c • (kreinG * x.valᴴ * kreinG)
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]

private local instance instFiniteDimensionalComplexKreinMat3 :
    FiniteDimensional ℂ KreinMat3 :=
  let e : Matrix (Fin 3) (Fin 3) ℂ ≃ₗ[ℂ] KreinMat3 :=
    { toFun := KreinMat3.mk
      invFun := KreinMat3.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  Module.Finite.equiv e

private noncomputable local instance instNormedStarGroupKreinMat3 :
    NormedStarGroup KreinMat3 where
  norm_star_le a := by
    change ‖kreinG * a.valᴴ * kreinG‖ ≤ ‖a.val‖
    have hG : ‖kreinG‖ = 1 := by
      rw [kreinG, Matrix.l2_opNorm_diagonal]
      have h1 : (1 : ℝ) ≤ ‖![(1 : ℂ), 1, -1]‖ := by
        simpa using norm_le_pi_norm (![(1 : ℂ), 1, -1]) 0
      have h2 : ‖![(1 : ℂ), 1, -1]‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
        fin_cases i <;> simp
      exact le_antisymm h2 h1
    calc ‖kreinG * a.valᴴ * kreinG‖
        ≤ ‖kreinG * a.valᴴ‖ * ‖kreinG‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖kreinG‖ * ‖a.valᴴ‖) * ‖kreinG‖ := by
          gcongr
          exact Matrix.l2_opNorm_mul _ _
      _ = ‖a.val‖ := by rw [hG, Matrix.l2_opNorm_conjTranspose, one_mul, mul_one]

@[simp]
private lemma kreinMat3_val_zero : (0 : KreinMat3).val = 0 := rfl

@[simp]
private lemma kreinMat3_val_one : (1 : KreinMat3).val = 1 := rfl

@[simp]
private lemma kreinMat3_val_add (a b : KreinMat3) : (a + b).val = a.val + b.val := rfl

@[simp]
private lemma kreinMat3_val_neg (a : KreinMat3) : (-a).val = -a.val := rfl

@[simp]
private lemma kreinMat3_val_sub (a b : KreinMat3) : (a - b).val = a.val - b.val := rfl

@[simp]
private lemma kreinMat3_val_mul (a b : KreinMat3) : (a * b).val = a.val * b.val := rfl

@[simp]
private lemma kreinMat3_val_star (a : KreinMat3) :
    (star a).val = kreinG * a.valᴴ * kreinG := rfl

/-- Non-`C*` finite-dimensional complex Banach `*-algebra` counterexample showing that
Corollary 4.6 (`main.tex`, line 655) and its `M^* ∈ A^ⓒ ⇒ M ∈ A^ⓒ` duality step (`main.tex`,
lines 507, 656) fail without `C*` structure: in `M₃(ℂ)` with the `L²`-operator norm and the
conjugate-linear Krein involution `X* = G Xᴴ G` (`G = diag(1, 1, -1)`), the star projection
`p = diag(1, 1, 0)` decomposes `M = A + B + C + D = E₁₁ + E₃₁` satisfying every hypothesis of
Corollary 4.6, `M^2 = M` (`IsDrazinInvertible M`), and `IsPseudoCoreInvertible (star M)`, yet
`¬ IsPseudoCoreInvertible M`. -/
theorem exists_not_cor4_6_nonCStar_starAlgebra :
    ∃ (R : Type) (_ : NormedRing R) (_ : StarRing R) (_ : NormedAlgebra ℂ R) (_ : StarModule ℂ R)
      (_ : CompleteSpace R) (_ : NormedStarGroup R) (_ : FiniteDimensional ℂ R)
      (p : R) (hp : IsStarProjection p)
      (A : StarProjectionCorner hp) (D : StarProjectionCorner hp.one_sub) (B C : R),
      p * B = B ∧ B * (1 - p) = B ∧ (1 - p) * C = C ∧ C * p = C ∧
      IsPseudoCoreInvertible A ∧ IsPseudoCoreInvertible D ∧
      B * C = 0 ∧ C * B = 0 ∧
      A.val * B = B * D.val ∧ star A.val * B = B * star D.val ∧
      (∑ i ∈ Finset.Icc 1 (posDrazinIndex A.val),
        C * A.val ^ (i - 1) * drazinSpectralIdempotent A.val = 0) ∧
      IsDrazinInvertible (A.val + B + C + D.val) ∧
      IsPseudoCoreInvertible (star (A.val + B + C + D.val)) ∧
      ¬ IsPseudoCoreInvertible (A.val + B + C + D.val) := by
  let p : KreinMat3 :=
    ⟨Matrix.of fun i j ↦ if i = j ∧ (i = 0 ∨ i = 1) then 1 else 0⟩
  have hp : IsStarProjection p := by
    refine ⟨?_, ?_⟩
    · refine KreinMat3.ext ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [p, Matrix.mul_apply, Fin.sum_univ_three]
    · refine KreinMat3.ext ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [p, kreinG, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
  let a0 : KreinMat3 := ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0⟩
  have ha0_mem : a0 ∈ Subsemigroup.corner p :=
    (Subsemigroup.mem_corner_iff hp.isIdempotentElem).mpr
      ⟨KreinMat3.ext (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [p, a0, Matrix.mul_apply]),
       KreinMat3.ext (by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [p, a0, Matrix.mul_apply, Fin.sum_univ_three])⟩
  let A : StarProjectionCorner hp := ⟨⟨a0, ha0_mem⟩⟩
  have hA_val : A.val = a0 := StarProjectionCorner.val_mk _
  let D : StarProjectionCorner hp.one_sub := 0
  let B : KreinMat3 := 0
  let C : KreinMat3 := ⟨Matrix.of fun i j ↦ if i = 2 ∧ j = 0 then 1 else 0⟩
  have hCp : (1 - p) * C = C := KreinMat3.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [p, C, Matrix.mul_apply]
  have hCq : C * p = C := KreinMat3.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [p, C, Matrix.mul_apply, Fin.sum_univ_three]
  have hAval_sq : A.val * A.val = A.val := KreinMat3.ext <| by
    rw [hA_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp [a0, Matrix.mul_apply]
  have hA_sq : A * A = A :=
    StarProjectionCorner.val_injective <| by rw [StarProjectionCorner.val_mul, hAval_sq]
  have hAval_star : star A.val = A.val := KreinMat3.ext <| by
    rw [hA_val]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [a0, kreinG, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
  have hA_star : star A = A :=
    StarProjectionCorner.val_injective <| by rw [StarProjectionCorner.val_star, hAval_star]
  have hA_pc : IsPseudoCoreInvertible A :=
    ⟨A, 1, le_rfl, by simp [pow_succ, hA_sq], by simp [sq, hA_sq], by simp [hA_sq, hA_star]⟩
  have hD_pc : IsPseudoCoreInvertible D := ⟨0, 1, by simp [D]⟩
  have hAval_drz : IsDrazinInverseOf A.val A.val 1 :=
    ⟨Commute.refl A.val, by rw [hAval_sq, hAval_sq], by simp [pow_succ, hAval_sq]⟩
  have hAval_pi : drazinSpectralIdempotent A.val = 1 - A.val := by
    rw [hAval_drz.drazinSpectralIdempotent_eq, hAval_sq]
  have hAval_idx : posDrazinIndex A.val = 1 :=
    le_antisymm (hAval_drz.posDrazinIndex_le le_rfl)
      (IsDrazinInvertible.one_le_posDrazinIndex ⟨A.val, 1, hAval_drz⟩)
  have hCA_zero : C * (1 - A.val) = 0 := KreinMat3.ext <| by
    rw [hA_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, a0, Matrix.mul_apply]
  have hsum : ∑ i ∈ Finset.Icc 1 (posDrazinIndex A.val),
      C * A.val ^ (i - 1) * drazinSpectralIdempotent A.val = 0 := by
    rw [hAval_idx, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one,
      hAval_pi, hCA_zero]
  set M : KreinMat3 := A.val + B + C + D.val
  have hM_val : M.val = Matrix.of fun i j ↦ if (i = 0 ∨ i = 2) ∧ j = 0 then 1 else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, hA_val, a0, B, C, D]
  have hM_sq : M * M = M := KreinMat3.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hM_val, Matrix.mul_apply, Fin.sum_univ_three]
  have hM_drz : IsDrazinInvertible M :=
    ⟨M, 1, ⟨Commute.refl M, by rw [hM_sq, hM_sq], by simp [pow_succ, hM_sq]⟩⟩
  have hStarM_pc : IsPseudoCoreInvertible (star M) := by
    refine ⟨a0, 1, le_rfl, ?_, ?_, ?_⟩
    · refine KreinMat3.ext ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hM_val, a0, kreinG, pow_succ, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_three]
    · refine KreinMat3.ext ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hM_val, a0, kreinG, sq, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_three]
    · refine KreinMat3.ext ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hM_val, a0, kreinG, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
  have hNotM_pc : ¬ IsPseudoCoreInvertible M := by
    rintro ⟨x, m, hm, hx1, -, hx3⟩
    have hpow : ∀ k : ℕ, 1 ≤ k → M ^ k = M := fun k hk ↦ by
      induction k with
      | zero => exact absurd hk (by decide)
      | succ k ih =>
        rcases k with _ | k
        · exact pow_one M
        · rw [pow_succ, ih (Nat.succ_pos k), hM_sq]
    have hxM : x * M = M := by
      simpa [hpow m hm, hpow (m + 1) (Nat.le_succ_of_le hm)] using hx1
    set Z : KreinMat3 := M * x
    have hZM : Z * M = M := by
      calc Z * M = M * (x * M) := mul_assoc M x M
        _ = M * M := by rw [hxM]
        _ = M := hM_sq
    have hZ01 : Z.val 0 1 = 0 := by
      have hs := congrArg (fun T : KreinMat3 ↦ T.val 0 1) hx3
      have h10 : Z.val 1 0 = 0 := by
        change (M * x).val 1 0 = 0
        rw [kreinMat3_val_mul]
        simp [Matrix.mul_apply, hM_val]
      rw [kreinMat3_val_star] at hs
      simpa [kreinG, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, h10] using
        hs.symm
    have hZ20 : Z.val 2 0 = Z.val 0 0 := by
      change (M * x).val 2 0 = (M * x).val 0 0
      rw [kreinMat3_val_mul]
      simp [Matrix.mul_apply, hM_val]
    have hZ00_real : starRingEnd ℂ (Z.val 0 0) = Z.val 0 0 := by
      have hs := congrArg (fun T : KreinMat3 ↦ T.val 0 0) hx3
      rw [kreinMat3_val_star] at hs
      simpa [kreinG, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] using hs
    have hZ02 : Z.val 0 2 = -Z.val 0 0 := by
      have hs := congrArg (fun T : KreinMat3 ↦ T.val 0 2) hx3
      rw [kreinMat3_val_star] at hs
      have hs' : -starRingEnd ℂ (Z.val 2 0) = Z.val 0 2 := by
        simpa [kreinG, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] using hs
      rw [hZ20, hZ00_real] at hs'
      exact hs'.symm
    have hZM00 := congrArg (fun T : KreinMat3 ↦ T.val 0 0) hZM
    rw [kreinMat3_val_mul] at hZM00
    simp [Matrix.mul_apply, Fin.sum_univ_three, hM_val, hZ02] at hZM00
  have hComplete : CompleteSpace KreinMat3 :=
    let _ : ProperSpace KreinMat3 := FiniteDimensional.proper ℂ KreinMat3
    inferInstance
  exact ⟨KreinMat3, instNormedRingKreinMat3, instStarRingKreinMat3,
    instNormedAlgebraComplexKreinMat3, instStarModuleComplexKreinMat3, hComplete,
    instNormedStarGroupKreinMat3, instFiniteDimensionalComplexKreinMat3, p, hp, A, D, B, C,
    by simp [B], by simp [B], hCp, hCq, hA_pc, hD_pc, by simp [B], by simp [B], by simp [B],
    by simp [B], hsum, hM_drz, hStarM_pc, hNotM_pc⟩

end NonCStarCounterexample

end Section4Witnesses

end Papers.arxiv_2209_10124
