module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr O. Smirnov, Aleksandra A.
   Caplieva, "The vector form of Kundu-Eckhaus equation and its simplest solutions",
   arXiv:2211.12895 (v1), https://arxiv.org/abs/2211.12895, DOI:
   https://doi.org/10.13108/2023-15-3-148. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.RatFunc.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.FieldTheory.FunctionField.Basic
public import Papers.arxiv_2211_12895.DressingRecurrence
public import Papers.arxiv_2211_12895.Equations
public import Papers.arxiv_2211_12895.SpectralCurve
public import Papers.arxiv_2211_12895.SpectralCurveFunctionField
public import Papers.arxiv_2211_12895.SpectralCurveGenus

import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_12895.Monodromy
import Papers.arxiv_2211_12895.OnePhaseReduction
import Papers.arxiv_2211_12895.SpectralCurveRiemannHurwitz

/-!
# Non-Degenerate Genus-2 Spectral Curve Witness (`n = 1`)

Constructs an explicit global `C^\infty`, nowhere-vanishing, `ℂ`-linearly independent `n = 1`
focusing Manakov (`r = 0`, `q = -p*`) stationary solution solving
`x'' = (4 - 2(x^2 + y^2)) x`, `y'' = (2 - 2(x^2 + y^2)) y` with
`c_2 = 2, c_1 = c_3 = c_4 = c_5 = 0`, and proves that its trigonal spectral curve has squarefree
discriminant, is irreducible in `MvPolynomial (Fin 2) ℂ`, and defines an algebraic function field
of genus `g = 2`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.12895».exists_nondegenerate_genus_two_spectralCurve`: joint non-vacuity
  witness for all hypotheses of `monodromyCurve_genus_eq` at `n = 1`.
-/

public section

namespace Papers.arxiv_2211_12895

open Complex Matrix Polynomial
open scoped IntermediateField

private lemma fin3_cases_zero {α : Fin 3 → Sort*} (a : α 0) (f : ∀ i : Fin 2, α i.succ) :
    @Fin.cases 2 α a f (0 : Fin 3) = a := rfl
private lemma fin3_cases_one {α : Fin 3 → Sort*} (a : α 0) (f : ∀ i : Fin 2, α i.succ) :
    @Fin.cases 2 α a f (1 : Fin 3) = f 0 := rfl
private lemma fin3_cases_two {α : Fin 3 → Sort*} (a : α 0) (f : ∀ i : Fin 2, α i.succ) :
    @Fin.cases 2 α a f (2 : Fin 3) = f 1 := rfl
private lemma fin2_cases_one {α : Fin 2 → Sort*} (a : α 0) (f : ∀ i : Fin 1, α i.succ) :
    @Fin.cases 1 α a f (1 : Fin 2) = f 0 := rfl

private lemma hasDerivAt_pi_apply {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Fin k → E} {v : Fin k → E} {t : ℝ} (h : HasDerivAt f v t) (j : Fin k) :
    HasDerivAt (fun τ ↦ f τ j) (v j) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ E) j).hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivAt_pi_mk {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Fin k → E} {v : Fin k → E} {t : ℝ}
    (h : ∀ j : Fin k, HasDerivAt (fun τ ↦ f τ j) (v j) t) :
    HasDerivAt f v t := by
  convert (hasFDerivAt_pi.mpr fun j ↦ (h j).hasFDerivAt).hasDerivAt
  ext j; simp

private def clamp3 (u : ℝ) : ℝ := max (-3) (min 3 u)

private lemma clamp3_abs_le (u : ℝ) : |clamp3 u| ≤ 3 := by
  dsimp only [clamp3]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clamp3_sub_abs_le (u v : ℝ) : |clamp3 u - clamp3 v| ≤ |u - v| := by
  have hmin : ∀ a b : ℝ, |min 3 a - min 3 b| ≤ |a - b| := fun a b ↦ by
    simp only [min_def, abs_le]; split_ifs <;> constructor <;>
      linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have hmax : ∀ a b : ℝ, |max (-3) a - max (-3) b| ≤ |a - b| := fun a b ↦ by
    simp only [max_def, abs_le]; split_ifs <;> constructor <;>
      linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  exact (hmax _ _).trans (hmin u v)

private lemma clamp3_eq_self {u : ℝ} (hu : |u| ≤ 3) : clamp3 u = u := by
  rw [abs_le] at hu
  simp only [clamp3, min_eq_right hu.2, max_eq_right hu.1]

private def witnessUnclampedVF (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![z 2, z 3, (4 - 2 * (z 0 ^ 2 + z 1 ^ 2)) * z 0, (2 - 2 * (z 0 ^ 2 + z 1 ^ 2)) * z 1]

private def witnessVF (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  witnessUnclampedVF (fun i ↦ clamp3 (z i))

private lemma witnessVF_eq_unclamped {z : Fin 4 → ℝ} (hz : ∀ i, |z i| ≤ 3) :
    witnessVF z = witnessUnclampedVF z := by
  simp only [witnessVF]
  congr 1; funext i; exact clamp3_eq_self (hz i)

private lemma norm_witnessVF_le (z : Fin 4 → ℝ) : ‖witnessVF z‖ ≤ (150 : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  have hx := clamp3_abs_le (z 0)
  have hy := clamp3_abs_le (z 1)
  have hvx := clamp3_abs_le (z 2)
  have hvy := clamp3_abs_le (z 3)
  have hsq : clamp3 (z 0) ^ 2 + clamp3 (z 1) ^ 2 ≤ 18 := by rw [abs_le] at hx hy; nlinarith
  have hsq0 : 0 ≤ clamp3 (z 0) ^ 2 + clamp3 (z 1) ^ 2 := by positivity
  intro i; fin_cases i <;> rw [Real.norm_eq_abs]
  · change |clamp3 (z 2)| ≤ 150; linarith
  · change |clamp3 (z 3)| ≤ 150; linarith
  · change |(4 - 2 * (clamp3 (z 0) ^ 2 + clamp3 (z 1) ^ 2)) * clamp3 (z 0)| ≤ 150
    calc |(4 - 2 * (clamp3 (z 0) ^ 2 + clamp3 (z 1) ^ 2)) * clamp3 (z 0)|
          = |4 - 2 * (clamp3 (z 0) ^ 2 + clamp3 (z 1) ^ 2)| * |clamp3 (z 0)| := abs_mul _ _
      _ ≤ 40 * 3 := mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) hx (abs_nonneg _)
          (by norm_num)
      _ ≤ 150 := by norm_num
  · change |(2 - 2 * (clamp3 (z 0) ^ 2 + clamp3 (z 1) ^ 2)) * clamp3 (z 1)| ≤ 150
    calc |(2 - 2 * (clamp3 (z 0) ^ 2 + clamp3 (z 1) ^ 2)) * clamp3 (z 1)|
          = |2 - 2 * (clamp3 (z 0) ^ 2 + clamp3 (z 1) ^ 2)| * |clamp3 (z 1)| := abs_mul _ _
      _ ≤ 38 * 3 := mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) hy (abs_nonneg _)
          (by norm_num)
      _ ≤ 150 := by norm_num

private lemma witnessVF_cubic_lip (z w : Fin 4 → ℝ) {c₀ : ℝ} (hc₀ : |c₀| ≤ 4) (j : Fin 2) :
    |(c₀ - 2 * (clamp3 (z 0) ^ 2 + clamp3 (z 1) ^ 2)) * clamp3 (z (j.castAdd 2)) -
      (c₀ - 2 * (clamp3 (w 0) ^ 2 + clamp3 (w 1) ^ 2)) * clamp3 (w (j.castAdd 2))| ≤
      150 * ‖z - w‖ := by
  have hc : ∀ i, |clamp3 (z i) - clamp3 (w i)| ≤ ‖z - w‖ := fun i ↦
    (clamp3_sub_abs_le _ _).trans (norm_le_pi_norm (z - w) i)
  have hx1 := clamp3_abs_le (z 0)
  have hx2 := clamp3_abs_le (w 0)
  have hy1 := clamp3_abs_le (z 1)
  have hy2 := clamp3_abs_le (w 1)
  have hwj := clamp3_abs_le (w (j.castAdd 2))
  have hx12 : |clamp3 (z 0) + clamp3 (w 0)| ≤ 6 := (abs_add_le _ _).trans (by linarith)
  have hy12 : |clamp3 (z 1) + clamp3 (w 1)| ≤ 6 := (abs_add_le _ _).trans (by linarith)
  have hsq : |c₀ - 2 * (clamp3 (z 0) ^ 2 + clamp3 (z 1) ^ 2)| ≤ 40 := by
    have hs : 0 ≤ clamp3 (z 0) ^ 2 + clamp3 (z 1) ^ 2 := by positivity
    have hs2 : clamp3 (z 0) ^ 2 + clamp3 (z 1) ^ 2 ≤ 18 := by rw [abs_le] at hx1 hy1; nlinarith
    rw [abs_le] at hc₀
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hid : (c₀ - 2 * (clamp3 (z 0) ^ 2 + clamp3 (z 1) ^ 2)) * clamp3 (z (j.castAdd 2)) -
      (c₀ - 2 * (clamp3 (w 0) ^ 2 + clamp3 (w 1) ^ 2)) * clamp3 (w (j.castAdd 2)) =
      (c₀ - 2 * (clamp3 (z 0) ^ 2 + clamp3 (z 1) ^ 2)) *
        (clamp3 (z (j.castAdd 2)) - clamp3 (w (j.castAdd 2))) -
        2 * ((clamp3 (z 0) + clamp3 (w 0)) * (clamp3 (z 0) - clamp3 (w 0)) +
          (clamp3 (z 1) + clamp3 (w 1)) * (clamp3 (z 1) - clamp3 (w 1))) *
          clamp3 (w (j.castAdd 2)) := by ring
  rw [hid]
  calc |(c₀ - 2 * (clamp3 (z 0) ^ 2 + clamp3 (z 1) ^ 2)) *
          (clamp3 (z (j.castAdd 2)) - clamp3 (w (j.castAdd 2))) -
        2 * ((clamp3 (z 0) + clamp3 (w 0)) * (clamp3 (z 0) - clamp3 (w 0)) +
          (clamp3 (z 1) + clamp3 (w 1)) * (clamp3 (z 1) - clamp3 (w 1))) *
          clamp3 (w (j.castAdd 2))|
      ≤ |(c₀ - 2 * (clamp3 (z 0) ^ 2 + clamp3 (z 1) ^ 2)) *
            (clamp3 (z (j.castAdd 2)) - clamp3 (w (j.castAdd 2)))| +
        |2 * ((clamp3 (z 0) + clamp3 (w 0)) * (clamp3 (z 0) - clamp3 (w 0)) +
          (clamp3 (z 1) + clamp3 (w 1)) * (clamp3 (z 1) - clamp3 (w 1))) *
          clamp3 (w (j.castAdd 2))| := abs_sub _ _
    _ = |c₀ - 2 * (clamp3 (z 0) ^ 2 + clamp3 (z 1) ^ 2)| *
            |clamp3 (z (j.castAdd 2)) - clamp3 (w (j.castAdd 2))| +
        2 * |(clamp3 (z 0) + clamp3 (w 0)) * (clamp3 (z 0) - clamp3 (w 0)) +
          (clamp3 (z 1) + clamp3 (w 1)) * (clamp3 (z 1) - clamp3 (w 1))| *
          |clamp3 (w (j.castAdd 2))| := by simp only [abs_mul]; norm_num
    _ ≤ 40 * ‖z - w‖ + 2 * (6 * ‖z - w‖ + 6 * ‖z - w‖) * 3 := by
        gcongr
        · exact hc (j.castAdd 2)
        · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact mul_le_mul hx12 (hc 0) (abs_nonneg _) (by norm_num)
          · rw [abs_mul]; exact mul_le_mul hy12 (hc 1) (abs_nonneg _) (by norm_num)
    _ ≤ 150 * ‖z - w‖ := by linarith [norm_nonneg (z - w)]

private lemma lipschitzWith_witnessVF : LipschitzWith 150 witnessVF := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i; fin_cases i <;> simp only [Pi.sub_apply, Real.norm_eq_abs, NNReal.coe_ofNat]
  · change |clamp3 (z 2) - clamp3 (w 2)| ≤ 150 * ‖z - w‖
    have h2 : |clamp3 (z 2) - clamp3 (w 2)| ≤ ‖z - w‖ :=
      (clamp3_sub_abs_le _ _).trans (norm_le_pi_norm (z - w) 2)
    linarith [norm_nonneg (z - w)]
  · change |clamp3 (z 3) - clamp3 (w 3)| ≤ 150 * ‖z - w‖
    have h3 : |clamp3 (z 3) - clamp3 (w 3)| ≤ ‖z - w‖ :=
      (clamp3_sub_abs_le _ _).trans (norm_le_pi_norm (z - w) 3)
    linarith [norm_nonneg (z - w)]
  · exact witnessVF_cubic_lip z w (c₀ := 4) (by norm_num) 0
  · exact witnessVF_cubic_lip z w (c₀ := 2) (by norm_num) 1

private lemma witnessApproxExists (N : ℕ) :
    ∃ α : ℝ → (Fin 4 → ℝ), α 0 = ![1, 0, 0, 1] ∧
      ∀ t ∈ Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1),
        HasDerivWithinAt α (witnessVF (α t)) (Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1)) t := by
  have ht0 : (0 : ℝ) ∈ Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1) := by
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) N]
  have hpl : IsPicardLindelof (fun _ ↦ witnessVF)
      (⟨0, ht0⟩ : Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1)) ![1, 0, 0, 1]
      (150 * ((N : NNReal) + 1)) 0 150 150 := by
    refine IsPicardLindelof.of_time_independent (fun z _ ↦ norm_witnessVF_le z)
      lipschitzWith_witnessVF.lipschitzOnWith ?_
    simp only [sub_zero, sub_neg_eq_add, zero_add, max_self, NNReal.coe_zero, NNReal.coe_ofNat,
      NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, NNReal.coe_natCast]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private noncomputable def witnessApprox (N : ℕ) : ℝ → (Fin 4 → ℝ) :=
  (witnessApproxExists N).choose

private lemma witnessApprox_zero (N : ℕ) : witnessApprox N 0 = ![1, 0, 0, 1] :=
  (witnessApproxExists N).choose_spec.1

private lemma witnessApprox_hasDerivAt {N : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ioo (-((N : ℝ) + 1)) ((N : ℝ) + 1)) :
    HasDerivAt (witnessApprox N) (witnessVF (witnessApprox N t)) t :=
  ((witnessApproxExists N).choose_spec.2 t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

private lemma witnessApprox_agree {N M : ℕ} (hNM : N ≤ M) :
    Set.EqOn (witnessApprox N) (witnessApprox M)
      (Set.Ioo (-((N : ℝ) + 1)) ((N : ℝ) + 1)) := by
  have hNM' : (N : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hNM 1
  have ht0 : (0 : ℝ) ∈ Set.Ioo (-((N : ℝ) + 1)) ((N : ℝ) + 1) := by
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) N]
  refine ODE_solution_unique_of_mem_Ioo
    (v := fun _ ↦ witnessVF) (s := fun _ ↦ Set.univ) (K := 150)
    (fun _ _ ↦ lipschitzWith_witnessVF.lipschitzOnWith) ht0
    (fun _ ht ↦ ⟨witnessApprox_hasDerivAt ht, trivial⟩)
    (fun _ ht ↦ ⟨witnessApprox_hasDerivAt ⟨by linarith [ht.1], by linarith [ht.2]⟩, trivial⟩)
    ((witnessApprox_zero N).trans (witnessApprox_zero M).symm)

private noncomputable def witnessCurve (t : ℝ) : Fin 4 → ℝ :=
  witnessApprox (Nat.floor |t|) t

private lemma witnessCurve_zero : witnessCurve 0 = ![1, 0, 0, 1] := by
  simp [witnessCurve, witnessApprox_zero]

private lemma witnessCurve_eq_approx_eventually (t₀ : ℝ) :
    let N : ℕ := Nat.floor |t₀| + 1
    ∀ τ ∈ Set.Ioo (-((N : ℝ) + 1)) ((N : ℝ) + 1), witnessCurve τ = witnessApprox N τ := by
  intro N τ hτ
  let K : ℕ := Nat.floor |τ|
  have hK_lt : |τ| < (K : ℝ) + 1 := Nat.lt_floor_add_one |τ|
  have hτK : τ ∈ Set.Ioo (-((K : ℝ) + 1)) ((K : ℝ) + 1) := abs_lt.mp hK_lt
  rcases le_total K N with hKN | hNK
  · exact witnessApprox_agree hKN hτK
  · exact (witnessApprox_agree hNK hτ).symm

private lemma hasDerivAt_witnessCurve_clamped (t₀ : ℝ) :
    HasDerivAt witnessCurve (witnessVF (witnessCurve t₀)) t₀ := by
  let N : ℕ := Nat.floor |t₀| + 1
  have ht0_lt : |t₀| < (N : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one |t₀|
    push_cast [N]; linarith
  have ht0_Ioo : t₀ ∈ Set.Ioo (-((N : ℝ) + 1)) ((N : ℝ) + 1) := abs_lt.mp ht0_lt
  have hev : witnessCurve =ᶠ[nhds t₀] witnessApprox N :=
    Filter.eventually_of_mem ((isOpen_Ioo.mem_nhds ht0_Ioo))
      (witnessCurve_eq_approx_eventually t₀)
  have hd := (witnessApprox_hasDerivAt ht0_Ioo).congr_of_eventuallyEq hev
  rwa [← witnessCurve_eq_approx_eventually t₀ t₀ ht0_Ioo] at hd

private noncomputable def witnessEnergy (z : Fin 4 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z 2 ^ 2 + z 3 ^ 2) + (1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2) ^ 2 -
    2 * z 0 ^ 2 - z 1 ^ 2

private lemma witnessEnergy_zero : witnessEnergy (witnessCurve 0) = -1 := by
  rw [witnessCurve_zero]
  simp only [witnessEnergy, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

private lemma norm_lt_of_witnessEnergy_eq_neg_one {z : Fin 4 → ℝ} (hE : witnessEnergy z = -1) :
    ‖z‖ < 5 / 2 := by
  have hid : z 2 ^ 2 + z 3 ^ 2 + (z 0 ^ 2 + z 1 ^ 2 - 2) ^ 2 + 2 * z 1 ^ 2 = 2 := by
    dsimp only [witnessEnergy] at hE
    linarith [hE, show (z 0 ^ 2 + z 1 ^ 2 - 2) ^ 2 =
      (z 0 ^ 2 + z 1 ^ 2) ^ 2 - 4 * (z 0 ^ 2 + z 1 ^ 2) + 4 by ring]
  have hz2 : z 2 ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (z 3), sq_nonneg (z 0 ^ 2 + z 1 ^ 2 - 2), sq_nonneg (z 1)]
  have hz3 : z 3 ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (z 2), sq_nonneg (z 0 ^ 2 + z 1 ^ 2 - 2), sq_nonneg (z 1)]
  have h01_sq : (z 0 ^ 2 + z 1 ^ 2 - 2) ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (z 2), sq_nonneg (z 3), sq_nonneg (z 1)]
  have h01_le : z 0 ^ 2 + z 1 ^ 2 ≤ 4 := by nlinarith
  have hz0 : z 0 ^ 2 ≤ 4 := by nlinarith [sq_nonneg (z 1)]
  have hz1 : z 1 ^ 2 ≤ 4 := by nlinarith [sq_nonneg (z 0)]
  have hle2 : ‖z‖ ≤ 2 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs]
    have hisq : |z i| ^ 2 ≤ 4 := by
      rw [sq_abs]
      fin_cases i <;> dsimp <;> linarith
    nlinarith [abs_nonneg (z i)]
  linarith

private lemma hasDerivAt_witnessEnergy_of_norm_lt {t : ℝ} (ht : ‖witnessCurve t‖ < 3) :
    HasDerivAt (fun τ ↦ witnessEnergy (witnessCurve τ)) 0 t := by
  have hz3 : ∀ i, |witnessCurve t i| ≤ 3 := fun i ↦
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (witnessCurve t) i)).trans ht.le
  have hdz := hasDerivAt_witnessCurve_clamped t
  rw [witnessVF_eq_unclamped hz3] at hdz
  have hc : ∀ i : Fin 4, HasDerivAt (fun τ ↦ witnessCurve τ i)
      (witnessUnclampedVF (witnessCurve t) i) t := fun i ↦ hasDerivAt_pi_apply hdz i
  have hd0 := hc 0
  have hd1 := hc 1
  have hd2 := hc 2
  have hd3 := hc 3
  dsimp only [witnessUnclampedVF] at hd0 hd1 hd2 hd3
  have hpow2 : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' t →
      HasDerivAt (fun τ ↦ f τ ^ 2) (2 * f t * f') t := fun hf ↦ by
    convert hf.fun_pow 2 using 1
    norm_num
  have hE := ((((hpow2 hd2).fun_add (hpow2 hd3)).const_mul (1 / 2 : ℝ)).fun_add
    ((hpow2 ((hpow2 hd0).fun_add (hpow2 hd1))).const_mul (1 / 2 : ℝ))).fun_sub
      ((hpow2 hd0).const_mul (2 : ℝ)) |>.fun_sub (hpow2 hd1)
  convert hE using 1
  · ext τ; dsimp only [witnessEnergy]
  · simp; ring

private lemma witnessEnergy_eq_neg_one_endpoints {a b : ℝ} (hab : a < b)
    (hcont : Continuous (fun τ ↦ witnessEnergy (witnessCurve τ)))
    (hlt : ∀ τ ∈ Set.Ioo a b, ‖witnessCurve τ‖ < 5 / 2)
    (h_end : witnessEnergy (witnessCurve a) = -1 ∨ witnessEnergy (witnessCurve b) = -1) :
    witnessEnergy (witnessCurve a) = -1 ∧ witnessEnergy (witnessCurve b) = -1 := by
  have hderiv0 : Set.EqOn (deriv (fun τ ↦ witnessEnergy (witnessCurve τ))) 0 (Set.Ioo a b) :=
    fun τ hτ ↦ (hasDerivAt_witnessEnergy_of_norm_lt ((hlt τ hτ).trans (by norm_num))).deriv
  have hdiff : DifferentiableOn ℝ (fun τ ↦ witnessEnergy (witnessCurve τ)) (Set.Ioo a b) :=
    fun τ hτ ↦ (hasDerivAt_witnessEnergy_of_norm_lt
      ((hlt τ hτ).trans (by norm_num))).differentiableAt.differentiableWithinAt
  obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hderiv0
  have heq_end : ∀ e ∈ ({a, b} : Set ℝ), witnessEnergy (witnessCurve e) = C := fun e he ↦ by
    have he_cl : e ∈ closure (Set.Ioo a b) := by
      rw [closure_Ioo hab.ne]
      rcases he with rfl | rfl <;> [exact ⟨le_rfl, hab.le⟩; exact ⟨hab.le, le_rfl⟩]
    have : (nhdsWithin e (Set.Ioo a b)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp he_cl
    have ht1 : Filter.Tendsto (fun τ ↦ witnessEnergy (witnessCurve τ))
        (nhdsWithin e (Set.Ioo a b)) (nhds (witnessEnergy (witnessCurve e))) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Filter.Tendsto (fun τ ↦ witnessEnergy (witnessCurve τ))
        (nhdsWithin e (Set.Ioo a b)) (nhds C) :=
      tendsto_const_nhds.congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ (hC τ hτ).symm)
    exact tendsto_nhds_unique ht1 ht2
  have haC := heq_end a (Set.mem_insert a {b})
  have hbC := heq_end b (Set.mem_insert_of_mem a (Set.mem_singleton b))
  rcases h_end with ha | hb
  · exact ⟨ha, hbC.trans (haC.symm.trans ha)⟩
  · exact ⟨haC.trans (hbC.symm.trans hb), hb⟩

private lemma witnessCurve_norm_lt_five_halves (t : ℝ) : ‖witnessCurve t‖ < 5 / 2 := by
  have hcont_z : Continuous witnessCurve :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_witnessCurve_clamped τ).continuousAt
  have hcont_E : Continuous (fun τ ↦ witnessEnergy (witnessCurve τ)) := by
    dsimp only [witnessEnergy]
    exact (((((continuous_apply 2).comp hcont_z).pow 2).add
      (((continuous_apply 3).comp hcont_z).pow 2)).const_mul _).add
      (((((continuous_apply 0).comp hcont_z).pow 2).add
        (((continuous_apply 1).comp hcont_z).pow 2)).pow 2 |>.const_mul _) |>.sub
      ((((continuous_apply 0).comp hcont_z).pow 2).const_mul _) |>.sub
      (((continuous_apply 1).comp hcont_z).pow 2)
  have h0_lt : ‖witnessCurve 0‖ < 5 / 2 := by
    have hle1 : ‖witnessCurve 0‖ ≤ 1 := by
      rw [witnessCurve_zero, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i; fin_cases i <;> norm_num
    linarith
  by_contra hbad
  push Not at hbad
  rcases le_or_gt 0 t with ht0 | ht0
  · let S : Set ℝ := {τ : ℝ | 0 ≤ τ ∧ 5 / 2 ≤ ‖witnessCurve τ‖}
    have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1⟩
    have hS_cl : IsClosed S := isClosed_Ici.inter (isClosed_le continuous_const hcont_z.norm)
    let T := sInf S
    have hT_mem : T ∈ S := hS_cl.csInf_mem ⟨t, ht0, hbad⟩ hS_bdd
    have hT_pos : 0 < T := by
      rcases eq_or_lt_of_le hT_mem.1 with h0 | hpos
      · have := hT_mem.2; rw [← h0] at this; linarith
      · exact hpos
    have hlt_Ioo : ∀ τ ∈ Set.Ioo 0 T, ‖witnessCurve τ‖ < 5 / 2 := fun τ hτ ↦ by
      by_contra hge; push Not at hge
      exact absurd (csInf_le hS_bdd ⟨hτ.1.le, hge⟩) (not_le.mpr hτ.2)
    have hET := (witnessEnergy_eq_neg_one_endpoints hT_pos hcont_E hlt_Ioo
      (Or.inl witnessEnergy_zero)).2
    exact (not_le.mpr (norm_lt_of_witnessEnergy_eq_neg_one hET)) hT_mem.2
  · let S : Set ℝ := {τ : ℝ | τ ≤ 0 ∧ 5 / 2 ≤ ‖witnessCurve τ‖}
    have hS_bdd : BddAbove S := ⟨0, fun _ h ↦ h.1⟩
    have hS_cl : IsClosed S := isClosed_Iic.inter (isClosed_le continuous_const hcont_z.norm)
    let T := sSup S
    have hT_mem : T ∈ S := hS_cl.csSup_mem ⟨t, ht0.le, hbad⟩ hS_bdd
    have hT_neg : T < 0 := by
      rcases eq_or_lt_of_le hT_mem.1 with h0 | hneg
      · have := hT_mem.2; rw [h0] at this; linarith
      · exact hneg
    have hlt_Ioo : ∀ τ ∈ Set.Ioo T 0, ‖witnessCurve τ‖ < 5 / 2 := fun τ hτ ↦ by
      by_contra hge; push Not at hge
      exact absurd (le_csSup hS_bdd ⟨hτ.2.le, hge⟩) (not_le.mpr hτ.1)
    have hET := (witnessEnergy_eq_neg_one_endpoints hT_neg hcont_E hlt_Ioo
      (Or.inr witnessEnergy_zero)).1
    exact (not_le.mpr (norm_lt_of_witnessEnergy_eq_neg_one hET)) hT_mem.2

private lemma hasDerivAt_witnessCurve (t : ℝ) :
    HasDerivAt witnessCurve (witnessUnclampedVF (witnessCurve t)) t := by
  have hz3 : ∀ i, |witnessCurve t i| ≤ 3 := fun i ↦
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (witnessCurve t) i)).trans
      ((witnessCurve_norm_lt_five_halves t).le.trans (by norm_num))
  simpa only [witnessVF_eq_unclamped hz3] using hasDerivAt_witnessCurve_clamped t

private lemma witnessEnergy_witnessCurve (t : ℝ) : witnessEnergy (witnessCurve t) = -1 := by
  have hdiff : Differentiable ℝ (fun τ ↦ witnessEnergy (witnessCurve τ)) := fun τ ↦
    (hasDerivAt_witnessEnergy_of_norm_lt
      ((witnessCurve_norm_lt_five_halves τ).trans (by norm_num))).differentiableAt
  have hderiv : ∀ τ, deriv (fun s ↦ witnessEnergy (witnessCurve s)) τ = 0 := fun τ ↦
    (hasDerivAt_witnessEnergy_of_norm_lt
      ((witnessCurve_norm_lt_five_halves τ).trans (by norm_num))).deriv
  rw [is_const_of_deriv_eq_zero hdiff hderiv t 0, witnessEnergy_zero]

private lemma contDiff_witnessCurve : ContDiff ℝ (⊤ : ℕ∞) witnessCurve := by
  refine contDiff_infty.mpr fun m ↦ ?_
  induction m with
  | zero =>
    exact contDiff_zero.mpr <| continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_witnessCurve t).continuousAt
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    have hdiff : Differentiable ℝ witnessCurve :=
      fun t ↦ (hasDerivAt_witnessCurve t).differentiableAt
    have hder : deriv witnessCurve = fun t ↦ witnessUnclampedVF (witnessCurve t) :=
      funext fun t ↦ (hasDerivAt_witnessCurve t).deriv
    refine ⟨hdiff, ?_, ?_⟩
    · intro hm; simp at hm
    · rw [hder]
      refine contDiff_pi.mpr fun i ↦ ?_
      have ih0 : ContDiff ℝ m (fun t ↦ witnessCurve t 0) := contDiff_pi.mp ih 0
      have ih1 : ContDiff ℝ m (fun t ↦ witnessCurve t 1) := contDiff_pi.mp ih 1
      have ih2 : ContDiff ℝ m (fun t ↦ witnessCurve t 2) := contDiff_pi.mp ih 2
      have ih3 : ContDiff ℝ m (fun t ↦ witnessCurve t 3) := contDiff_pi.mp ih 3
      fin_cases i <;> dsimp only [witnessUnclampedVF]
      · exact ih2
      · exact ih3
      · exact (contDiff_const.sub (contDiff_const.mul ((ih0.pow 2).add (ih1.pow 2)))).mul ih0
      · exact (contDiff_const.sub (contDiff_const.mul ((ih0.pow 2).add (ih1.pow 2)))).mul ih1

private noncomputable def witnessP (t : ℝ) : Fin 2 → ℂ :=
  ![(witnessCurve t 0 : ℂ), (witnessCurve t 1 : ℂ)]

private noncomputable def witnessQ (t : ℝ) : Fin 2 → ℂ :=
  ![-(witnessCurve t 0 : ℂ), -(witnessCurve t 1 : ℂ)]

private def witnessC : ℕ → ℂ := fun k ↦ if k = 2 then 2 else 0

private lemma witnessPoly_bezout (Δ : ℂ[X])
    (hΔ : Δ = 4 * Polynomial.X ^ 8 + 36 * Polynomial.X ^ 6 + 64 * Polynomial.X ^ 4 +
      60 * Polynomial.X ^ 2 + 5) :
    Squarefree Δ := by
  let U : ℂ[X] := 2202144 * Polynomial.X ^ 6 + 14701240 * Polynomial.X ^ 4 +
    16297296 * Polynomial.X ^ 2 + 5848414
  let V : ℂ[X] := -275268 * Polynomial.X ^ 7 - 2457008 * Polynomial.X ^ 5 -
    4193397 * Polynomial.X ^ 3 - 3603261 * Polynomial.X
  have hD : Polynomial.derivative Δ =
      32 * Polynomial.X ^ 7 + 216 * Polynomial.X ^ 5 + 256 * Polynomial.X ^ 3 +
        120 * Polynomial.X := by
    rw [hΔ]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.derivative_X, Polynomial.derivative_ofNat, zero_mul, zero_add, add_zero, mul_one,
      Nat.cast_ofNat, map_ofNat]
    ring
  have hint : U * Δ + V * Polynomial.derivative Δ = Polynomial.C (29242070 : ℂ) := by
    rw [hD, hΔ]
    dsimp only [U, V]
    simp only [map_ofNat]
    ring
  have hsep : Δ.Separable := by
    rw [Polynomial.separable_def']
    refine ⟨Polynomial.C ((1 : ℂ) / 29242070) * U,
      Polynomial.C ((1 : ℂ) / 29242070) * V, ?_⟩
    calc Polynomial.C ((1 : ℂ) / 29242070) * U * Δ +
          Polynomial.C ((1 : ℂ) / 29242070) * V * Polynomial.derivative Δ
        = Polynomial.C ((1 : ℂ) / 29242070) * (U * Δ + V * Polynomial.derivative Δ) := by ring
      _ = Polynomial.C ((1 : ℂ) / 29242070) * Polynomial.C (29242070 : ℂ) := by rw [hint]
      _ = Polynomial.C (((1 : ℂ) / 29242070) * 29242070) := (Polynomial.C.map_mul _ _).symm
      _ = 1 := by norm_num
  exact hsep.squarefree

private lemma witnessPoly_irreducible (A B : ℂ[X])
    (hA : A = Polynomial.C (-1 / 3 : ℂ) * Polynomial.X ^ 4 - 2 * Polynomial.X ^ 2 - 2)
    (hB : B = Polynomial.C (2 / 27 : ℂ) * Polynomial.X ^ 6 +
      Polynomial.C (2 / 3 : ℂ) * Polynomial.X ^ 4 +
      Polynomial.C (2 / 3 : ℂ) * Polynomial.X ^ 2 + 1) :
    Irreducible (Polynomial.Bivariate.equivMvPolynomial ℂ
      (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B)) := by
  let f : (ℂ[X])[X] := Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B
  have hmon : f.Monic := by
    dsimp only [f]; rw [add_assoc]
    refine Polynomial.monic_X_pow_add ((Polynomial.degree_add_le _ _).trans_lt ?_)
    exact max_lt ((Polynomial.degree_C_mul_X_le A).trans_lt (by decide))
      (Polynomial.degree_C_le.trans_lt (by decide))
  have hdeg : f.natDegree = 3 := by
    dsimp only [f]; rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · calc (Polynomial.C A * Polynomial.X + Polynomial.C B).natDegree
          ≤ max (Polynomial.C A * Polynomial.X).natDegree (Polynomial.C B).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 1 0 := max_le_max
            ((Polynomial.natDegree_C_mul_le A Polynomial.X).trans Polynomial.natDegree_X_le)
            (Polynomial.natDegree_C B).le
        _ < (Polynomial.X ^ 3 : (ℂ[X])[X]).natDegree := by simp
  refine (MulEquiv.irreducible_iff (Polynomial.Bivariate.equivMvPolynomial ℂ).toMulEquiv).mpr ?_
  rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro u hu
  rw [Polynomial.mem_roots hmon.ne_zero, Polynomial.IsRoot.def] at hu
  have hu_eq : u ^ 3 + A * u + B = 0 := by
    simpa [f] using hu
  have hu_deg : u.natDegree ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hgt
    have hA_deg : A.natDegree ≤ 4 := by
      rw [hA]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 4)
      · exact (Polynomial.natDegree_mul_le).trans (by simp)
    have hB_deg : B.natDegree ≤ 6 := by
      rw [hB]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 6)
        · exact ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 4)).trans
            (by decide)
      · exact ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)).trans
          (by decide)
    have h3_deg : (u ^ 3).natDegree = 3 * u.natDegree :=
      Polynomial.natDegree_pow' (pow_ne_zero 3 (Polynomial.leadingCoeff_ne_zero.mpr hu_ne))
    have hrest_lt : (A * u + B).natDegree < (u ^ 3).natDegree := by
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ (by omega))
      exact (Polynomial.natDegree_mul_le).trans_lt (by omega)
    have htot := Polynomial.natDegree_add_eq_left_of_natDegree_lt hrest_lt
    rw [← add_assoc, hu_eq, Polynomial.natDegree_zero] at htot
    omega
  have hu_decomp : u = Polynomial.C (u.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (u.coeff 1) * Polynomial.X + Polynomial.C (u.coeff 0) := by
    ext k
    rcases lt_or_ge k 3 with hk | hk
    · interval_cases k <;> simp [Polynomial.coeff_X]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      have h0 : (Polynomial.C (u.coeff 0) : ℂ[X]).coeff k = 0 := by
        rw [Polynomial.coeff_C, ite_eq_right]; intro h; omega
      have h1 : (Polynomial.C (u.coeff 1) * Polynomial.X).coeff k = 0 := by
        rw [Polynomial.coeff_C_mul_X, ite_eq_right]; intro h; omega
      have h2 : (Polynomial.C (u.coeff 2) * Polynomial.X ^ 2).coeff k = 0 := by
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]; intro h; omega
      simp [h0, h1, h2]
  have h27A : 27 * A = -9 * Polynomial.X ^ 4 - 54 * Polynomial.X ^ 2 - 54 := by
    rw [hA]
    have hc : (27 : ℂ[X]) * Polynomial.C (-1 / 3 : ℂ) = -9 := by
      rw [← map_ofNat (Polynomial.C : ℂ →+* ℂ[X]) 27, ← Polynomial.C.map_mul]
      norm_num; rw [map_ofNat]
    calc 27 * (Polynomial.C (-1 / 3 : ℂ) * Polynomial.X ^ 4 - 2 * Polynomial.X ^ 2 - 2)
        = (27 * Polynomial.C (-1 / 3 : ℂ)) * Polynomial.X ^ 4 - 54 * Polynomial.X ^ 2 - 54 := by
          ring
      _ = -9 * Polynomial.X ^ 4 - 54 * Polynomial.X ^ 2 - 54 := by rw [hc]
  have h27B : 27 * B =
      2 * Polynomial.X ^ 6 + 18 * Polynomial.X ^ 4 + 18 * Polynomial.X ^ 2 + 27 := by
    rw [hB]
    have hc1 : (27 : ℂ[X]) * Polynomial.C (2 / 27 : ℂ) = 2 := by
      rw [← map_ofNat (Polynomial.C : ℂ →+* ℂ[X]) 27, ← Polynomial.C.map_mul]
      norm_num; rw [map_ofNat]
    have hc2 : (27 : ℂ[X]) * Polynomial.C (2 / 3 : ℂ) = 18 := by
      rw [← map_ofNat (Polynomial.C : ℂ →+* ℂ[X]) 27, ← Polynomial.C.map_mul]
      norm_num; rw [map_ofNat]
    calc 27 * (Polynomial.C (2 / 27 : ℂ) * Polynomial.X ^ 6 +
          Polynomial.C (2 / 3 : ℂ) * Polynomial.X ^ 4 +
          Polynomial.C (2 / 3 : ℂ) * Polynomial.X ^ 2 + 1)
        = (27 * Polynomial.C (2 / 27 : ℂ)) * Polynomial.X ^ 6 +
          (27 * Polynomial.C (2 / 3 : ℂ)) * Polynomial.X ^ 4 +
          (27 * Polynomial.C (2 / 3 : ℂ)) * Polynomial.X ^ 2 + 27 := by ring
      _ = 2 * Polynomial.X ^ 6 + 18 * Polynomial.X ^ 4 + 18 * Polynomial.X ^ 2 + 27 := by
          rw [hc1, hc2]
  set a₂ := u.coeff 2
  set a₁ := u.coeff 1
  set a₀ := u.coeff 0
  let E : ℂ[X] :=
    Polynomial.C ((3 * a₂ - 1) ^ 2 * (3 * a₂ + 2)) * Polynomial.X ^ 6 +
      Polynomial.C (9 * a₁ * (3 * a₂ - 1) * (3 * a₂ + 1)) * Polynomial.X ^ 5 +
      Polynomial.C (9 * (9 * a₀ * a₂ ^ 2 - a₀ + 9 * a₁ ^ 2 * a₂ - 6 * a₂ + 2)) *
        Polynomial.X ^ 4 +
      Polynomial.C (27 * a₁ * (6 * a₀ * a₂ + a₁ ^ 2 - 2)) * Polynomial.X ^ 3 +
      Polynomial.C (9 * (9 * a₀ ^ 2 * a₂ + 9 * a₀ * a₁ ^ 2 - 6 * a₀ - 6 * a₂ + 2)) *
        Polynomial.X ^ 2 +
      Polynomial.C (27 * a₁ * (3 * a₀ ^ 2 - 2)) * Polynomial.X ^ 1 +
      Polynomial.C (27 * (a₀ ^ 3 - 2 * a₀ + 1))
  have hE0 : E = 0 := by
    have hscaled : 27 * (u ^ 3 + A * u + B) = 0 := by rw [hu_eq, mul_zero]
    have hE_eq : 27 * (u ^ 3 + A * u + B) = E := by
      rw [show 27 * (u ^ 3 + A * u + B) = 27 * u ^ 3 + (27 * A) * u + 27 * B by ring,
        h27A, h27B, hu_decomp]
      dsimp only [E]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
      ring
    rwa [hE_eq] at hscaled
  have hcoeffE : ∀ k : ℕ, E.coeff k = 0 := fun k ↦ by rw [hE0, Polynomial.coeff_zero]
  have hc6 : (3 * a₂ - 1) ^ 2 * (3 * a₂ + 2) = 0 := by
    simpa only [E, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
      Nat.reduceEqDiff, ite_true, ite_false, zero_add, add_zero] using hcoeffE 6
  have hc5 : 9 * a₁ * (3 * a₂ - 1) * (3 * a₂ + 1) = 0 := by
    simpa only [E, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
      Nat.reduceEqDiff, ite_true, ite_false, zero_add, add_zero] using hcoeffE 5
  have hc4 : 9 * (9 * a₀ * a₂ ^ 2 - a₀ + 9 * a₁ ^ 2 * a₂ - 6 * a₂ + 2) = 0 := by
    simpa only [E, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
      Nat.reduceEqDiff, ite_true, ite_false, zero_add, add_zero] using hcoeffE 4
  have hc2 : 9 * (9 * a₀ ^ 2 * a₂ + 9 * a₀ * a₁ ^ 2 - 6 * a₀ - 6 * a₂ + 2) = 0 := by
    simpa only [E, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
      Nat.reduceEqDiff, ite_true, ite_false, zero_add, add_zero] using hcoeffE 2
  have hc0 : 27 * (a₀ ^ 3 - 2 * a₀ + 1) = 0 := by
    simpa only [E, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
      Nat.reduceEqDiff, ite_true, ite_false, zero_add, add_zero] using hcoeffE 0
  rcases mul_eq_zero.mp hc6 with h3a2_sq | h3a2_2
  · have ha2_3 : 3 * a₂ = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h3a2_sq)
    have ha2 : a₂ = 1 / 3 := by linear_combination (1 / 3 : ℂ) * ha2_3
    have hc4' : 27 * a₁ ^ 2 = 0 := by rw [ha2] at hc4; linear_combination hc4
    have ha1 : a₁ = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hc4').resolve_left (by norm_num))
    have hc2' : a₀ * (a₀ - 2) = 0 := by
      rw [ha2, ha1] at hc2
      linear_combination (1 / 27 : ℂ) * hc2
    rcases mul_eq_zero.mp hc2' with ha0 | ha0
    · rw [ha0] at hc0; norm_num at hc0
    · have ha0' : a₀ = 2 := sub_eq_zero.mp ha0
      rw [ha0'] at hc0; norm_num at hc0
  · have ha2 : a₂ = -2 / 3 := by linear_combination (1 / 3 : ℂ) * h3a2_2
    have ha1 : a₁ = 0 := by rw [ha2] at hc5; linear_combination (1 / 27 : ℂ) * hc5
    have ha0 : a₀ = -2 := by rw [ha2, ha1] at hc4; linear_combination (1 / 27 : ℂ) * hc4
    rw [ha0] at hc0; norm_num at hc0

private lemma hasDerivAt_witnessP (t : ℝ) :
    HasDerivAt witnessP ![(witnessCurve t 2 : ℂ), (witnessCurve t 3 : ℂ)] t := by
  refine hasDerivAt_pi_mk fun j ↦ ?_
  fin_cases j
  · convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi_apply (hasDerivAt_witnessCurve t) 0) using 1
    · rfl
    · simp [witnessUnclampedVF]
  · convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi_apply (hasDerivAt_witnessCurve t) 1) using 1
    · rfl
    · simp [witnessUnclampedVF]

private lemma hasDerivAt_witnessQ (t : ℝ) :
    HasDerivAt witnessQ ![-(witnessCurve t 2 : ℂ), -(witnessCurve t 3 : ℂ)] t := by
  refine hasDerivAt_pi_mk fun j ↦ ?_
  fin_cases j
  · convert (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi_apply (hasDerivAt_witnessCurve t) 0)).neg using 1
    · rfl
    · simp [witnessUnclampedVF]
  · convert (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi_apply (hasDerivAt_witnessCurve t) 1)).neg using 1
    · rfl
    · simp [witnessUnclampedVF]

private lemma hasDerivAt_deriv_witnessP (t : ℝ) :
    HasDerivAt (deriv witnessP)
      ![(((4 - 2 * (witnessCurve t 0 ^ 2 + witnessCurve t 1 ^ 2)) * witnessCurve t 0 : ℝ) : ℂ),
        (((2 - 2 * (witnessCurve t 0 ^ 2 + witnessCurve t 1 ^ 2)) * witnessCurve t 1 : ℝ) : ℂ)]
      t := by
  have hder : deriv witnessP = fun τ ↦ ![(witnessCurve τ 2 : ℂ), (witnessCurve τ 3 : ℂ)] :=
    funext fun τ ↦ (hasDerivAt_witnessP τ).deriv
  rw [hder]
  refine hasDerivAt_pi_mk fun j ↦ ?_
  fin_cases j
  · convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi_apply (hasDerivAt_witnessCurve t) 2) using 1
    · rfl
    · simp [witnessUnclampedVF]
  · convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi_apply (hasDerivAt_witnessCurve t) 3) using 1
    · rfl
    · simp [witnessUnclampedVF]

private lemma hasDerivAt_deriv_witnessQ (t : ℝ) :
    HasDerivAt (deriv witnessQ)
      ![-(((4 - 2 * (witnessCurve t 0 ^ 2 + witnessCurve t 1 ^ 2)) * witnessCurve t 0 : ℝ) : ℂ),
        -(((2 - 2 * (witnessCurve t 0 ^ 2 + witnessCurve t 1 ^ 2)) * witnessCurve t 1 : ℝ) : ℂ)]
      t := by
  have hder : deriv witnessQ = fun τ ↦ ![-(witnessCurve τ 2 : ℂ), -(witnessCurve τ 3 : ℂ)] :=
    funext fun τ ↦ (hasDerivAt_witnessQ τ).deriv
  rw [hder]
  refine hasDerivAt_pi_mk fun j ↦ ?_
  fin_cases j
  · convert (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi_apply (hasDerivAt_witnessCurve t) 2)).neg using 1
    · rfl
    · simp [witnessUnclampedVF]
  · convert (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi_apply (hasDerivAt_witnessCurve t) 3)).neg using 1
    · rfl
    · simp [witnessUnclampedVF]

/-- Joint non-vacuity witness at `n = 1` exhibiting a global `C^\infty`, nowhere-vanishing,
`ℂ`-linearly independent stationary Manakov solution whose trigonal spectral curve has squarefree
discriminant, is irreducible in `MvPolynomial (Fin 2) ℂ`, satisfies `(c₂ - c₃)² + 4 c₄ c₅ ≠ 0`,
and defines an algebraic function field of genus `2`. -/
theorem exists_nondegenerate_genus_two_spectralCurve :
    ∃ (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (c : ℕ → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) p ∧
      ContDiff ℝ (⊤ : ℕ∞) q ∧
      (∀ t, q t = -star (p t)) ∧
      (∀ t, r t = 0) ∧
      (∀ t, p t ≠ 0) ∧
      LinearIndependent ℂ (fun i : Fin 2 ↦ fun t : ℝ ↦ p t i) ∧
      IsStationaryEquation p q (canonicalH p q r) (canonicalG p q r) 1 c ∧
      (c (1 + 1) - c (1 + 2)) ^ 2 + 4 * c (1 + 3) * c (1 + 4) ≠ 0 ∧
      Squarefree (monodromyDisc p q r 1 c 0) ∧
      Irreducible (spectralCurveMvPoly p q r 1 c 0) ∧
      ∃ (F : Type) (_ : Field F) (_ : Algebra ℂ F) (_ : Algebra (RatFunc ℂ) F)
        (_ : IsScalarTower ℂ (RatFunc ℂ) F) (μ : F),
        (RatFunc ℂ)⟮μ⟯ = ⊤ ∧
        μ ^ 3 +
          Polynomial.aeval (algebraMap (RatFunc ℂ) F RatFunc.X)
            (monodromyCurveA p q (canonicalH p q r) (canonicalG p q r)
              (canonicalF p q r) 1 c 0) * μ +
          Polynomial.aeval (algebraMap (RatFunc ℂ) F RatFunc.X)
            (monodromyCurveB p q (canonicalH p q r) (canonicalG p q r)
              (canonicalF p q r) 1 c 0) = 0 ∧
        TauCeti.genus ℂ F = 2 := by
  let r0 : ℝ → ℂ := fun _ ↦ 0
  have hp_cd : ContDiff ℝ (⊤ : ℕ∞) witnessP := by
    refine contDiff_infty.mpr fun m ↦ contDiff_pi.mpr fun j ↦ ?_
    fin_cases j
    · exact Complex.ofRealCLM.contDiff.comp
        (contDiff_pi.mp (contDiff_infty.mp contDiff_witnessCurve m) 0)
    · exact Complex.ofRealCLM.contDiff.comp
        (contDiff_pi.mp (contDiff_infty.mp contDiff_witnessCurve m) 1)
  have hq_cd : ContDiff ℝ (⊤ : ℕ∞) witnessQ := by
    refine contDiff_infty.mpr fun m ↦ contDiff_pi.mpr fun j ↦ ?_
    fin_cases j
    · exact (Complex.ofRealCLM.contDiff.comp
        (contDiff_pi.mp (contDiff_infty.mp contDiff_witnessCurve m) 0)).neg
    · exact (Complex.ofRealCLM.contDiff.comp
        (contDiff_pi.mp (contDiff_infty.mp contDiff_witnessCurve m) 1)).neg
  have hinv : ∀ t, witnessQ t = -star (witnessP t) := fun t ↦ by
    ext j; fin_cases j <;> simp [witnessP, witnessQ]
  have hp_ne : ∀ t, witnessP t ≠ 0 := fun t hp0 ↦ by
    have hx0 : witnessCurve t 0 = 0 := Complex.ofReal_eq_zero.mp (congr_fun hp0 0)
    have hy0 : witnessCurve t 1 = 0 := Complex.ofReal_eq_zero.mp (congr_fun hp0 1)
    have hE := witnessEnergy_witnessCurve t
    dsimp only [witnessEnergy] at hE
    rw [hx0, hy0] at hE
    nlinarith [sq_nonneg (witnessCurve t 2), sq_nonneg (witnessCurve t 3)]
  have hlin : LinearIndependent ℂ (fun i : Fin 2 ↦ fun t : ℝ ↦ witnessP t i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hpt : ∀ t : ℝ, g 0 * witnessP t 0 + g 1 * witnessP t 1 = 0 := fun t ↦ by
      have ht := congr_fun hg t
      simpa [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] using ht
    have h0 := hpt 0
    have hp00 : witnessP 0 0 = 1 := by simp [witnessP, witnessCurve_zero]
    have hp01 : witnessP 0 1 = 0 := by simp [witnessP, witnessCurve_zero]
    rw [hp00, hp01, mul_one, mul_zero, add_zero] at h0
    have hg1_fn : (fun t : ℝ ↦ g 1 * witnessP t 1) = fun _ ↦ 0 := funext fun t ↦ by
      have ht := hpt t; rw [h0, zero_mul, zero_add] at ht; exact ht
    have hd1 : HasDerivAt (fun t : ℝ ↦ witnessP t 1) 1 0 := by
      have h := hasDerivAt_pi_apply (hasDerivAt_witnessP 0) 1
      simpa [witnessCurve_zero] using h
    have hd_g1 : HasDerivAt (fun t : ℝ ↦ g 1 * witnessP t 1) (g 1 * 1) 0 := hd1.const_mul (g 1)
    rw [hg1_fn] at hd_g1
    have hg1 : g 1 = 0 := by
      have := hd_g1.unique (hasDerivAt_const 0 (0 : ℂ))
      simpa using this
    intro i; fin_cases i
    · exact h0
    · exact hg1
  have hstat : IsStationaryEquation witnessP witnessQ (canonicalH witnessP witnessQ r0)
      (canonicalG witnessP witnessQ r0) 1 witnessC := by
    have hrec := isLaxRecurrence_canonical hp_cd hq_cd (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) r0)
    refine (isStationaryEquation_one_iff witnessP witnessQ r0
      (canonicalH witnessP witnessQ r0) (canonicalG witnessP witnessQ r0)
      (canonicalF witnessP witnessQ r0) hrec witnessC 0 (by simp [witnessC])
      (by simp [witnessC]) (fun _ ↦ by simp [r0]) (contDiff_infty.mp hp_cd 2)
      (contDiff_infty.mp hq_cd 2)).mpr fun t ↦ ?_
    have hd2P := (hasDerivAt_deriv_witnessP t).deriv
    have hd2Q := (hasDerivAt_deriv_witnessQ t).deriv
    have hpq : dotProduct (witnessP t) (witnessQ t) =
        -((witnessCurve t 0 : ℂ) ^ 2 + (witnessCurve t 1 : ℂ) ^ 2) := by
      simp [witnessP, witnessQ, dotProduct, Fin.sum_univ_two]; ring
    have hc1 : witnessC 1 = 0 := by simp [witnessC]
    have hc2 : witnessC 2 = 2 := by simp [witnessC]
    have hc3 : witnessC 3 = 0 := by simp [witnessC]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hd2P, hpq, hc1, hc2, hc3]
      simp only [witnessP, Matrix.cons_val_zero, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_pow]; ring
    · rw [hd2P, hpq, hc1, hc2, hc3]
      simp only [witnessP, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.ofReal_mul,
        Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_pow]; ring
    · rw [hd2Q, hpq, hc1, hc2, hc3]
      simp only [witnessQ, Matrix.cons_val_zero, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_pow]; ring
    · rw [hd2Q, hpq, hc1, hc2, hc3]
      simp only [witnessQ, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.ofReal_mul,
        Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_pow]; ring
  have hnd : (witnessC (1 + 1) - witnessC (1 + 2)) ^ 2 +
      4 * witnessC (1 + 3) * witnessC (1 + 4) ≠ 0 := by simp [witnessC]
  have hp0 : witnessP 0 = ![1, 0] := by
    ext i; fin_cases i <;> simp [witnessP, witnessCurve_zero]
  have hq0 : witnessQ 0 = ![-1, 0] := by
    ext i; fin_cases i <;> simp [witnessQ, witnessCurve_zero]
  have hdp0 : deriv witnessP 0 = ![0, 1] := by
    rw [(hasDerivAt_witnessP 0).deriv]; ext i; fin_cases i <;> simp [witnessCurve_zero]
  have hdq0 : deriv witnessQ 0 = ![0, -1] := by
    rw [(hasDerivAt_witnessQ 0).deriv]; ext i; fin_cases i <;> simp [witnessCurve_zero]
  obtain ⟨hH1, hG1, _, _, _, _, _, _⟩ := manakov_low_order_eq hp_cd hq_cd 0
  have hrec := isLaxRecurrence_canonical hp_cd hq_cd (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) r0)
  have hH1_0 : canonicalH witnessP witnessQ r0 1 0 = ![0, Complex.I] := by
    rw [show r0 = fun _ ↦ 0 from rfl, hH1, hdp0]; ext i; fin_cases i <;> simp
  have hG1_0 : canonicalG witnessP witnessQ r0 1 0 = ![0, -Complex.I] := by
    rw [show r0 = fun _ ↦ 0 from rfl, hG1, hdq0]; ext i; fin_cases i <;> simp
  have hF1_0 : canonicalF witnessP witnessQ r0 1 0 = !![-1, 0; 0, 0] := by
    rw [hrec.f_one 0, hp0, hq0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]
  have htrF1 : Matrix.trace (canonicalF witnessP witnessQ r0 1 0) = -1 := by
    rw [hF1_0]; simp [Matrix.trace, Fin.sum_univ_two]
  let M₀ := monodromyPoly witnessP witnessQ (canonicalH witnessP witnessQ r0)
    (canonicalG witnessP witnessQ r0) (canonicalF witnessP witnessQ r0) 1 witnessC 0
  have hM0_entries :
      M₀ 0 0 = -Polynomial.C (2 / 3 : ℂ) * Polynomial.X ^ 2 - 1 ∧
      M₀ 0 1 = Polynomial.X ∧
      M₀ 0 2 = Polynomial.C Complex.I ∧
      M₀ 1 0 = Polynomial.X ∧
      M₀ 1 1 = -Polynomial.C (-1 / 3 : ℂ) * Polynomial.X ^ 2 + 1 ∧
      M₀ 1 2 = 0 ∧
      M₀ 2 0 = Polynomial.C (-Complex.I) ∧
      M₀ 2 1 = 0 ∧
      M₀ 2 2 = -Polynomial.C (-1 / 3 : ℂ) * Polynomial.X ^ 2 := by
    have hIcc : Finset.Icc 1 (1 - 1) = ∅ := by decide
    have hC2 : witnessC 2 = 2 := by simp [witnessC]
    have hC3 : witnessC 3 = 0 := by simp [witnessC]
    have hC4 : witnessC 4 = 0 := by simp [witnessC]
    have hC5 : witnessC 5 = 0 := by simp [witnessC]
    have hC1 : witnessC 1 = 0 := by simp [witnessC]
    have hsub (i j : Fin 3) : M₀ i j =
        laxVkPoly witnessP witnessQ (canonicalH witnessP witnessQ r0)
          (canonicalG witnessP witnessQ r0) (canonicalF witnessP witnessQ r0) 1 0 i j +
          Polynomial.C (matrixJn 1 witnessC i j) := by
      dsimp only [M₀]
      rw [monodromyPoly_apply, hIcc, Finset.sum_empty, hC1, map_zero, zero_mul, add_zero, add_zero]
    have hM0_mat (i j : Fin 3) : M₀ i j =
        Polynomial.X * ((-Polynomial.X) * Polynomial.C (matrixJ i j) +
          Polynomial.C (matrixQ ![1, 0] ![-1, 0] i j)) +
          Polynomial.C (blockV0 (-1 : ℂ) ![0, Complex.I] ![0, -Complex.I]
            !![-1, 0; 0, 0] i j) +
          Polynomial.C (matrixJn 1 witnessC i j) := by
      rw [hsub i j, laxVkPoly_succ, laxVkPoly_zero, htrF1, hH1_0, hG1_0, hF1_0, hp0, hq0]
      simp [Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply]
      ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hM0_mat]
      simp [hC2, hC3, map_ofNat]
      ring
    · rw [hM0_mat]
      simp [fin3_cases_one]
    · rw [hM0_mat]
      simp [fin3_cases_two]
    · rw [hM0_mat]
      simp [fin3_cases_one]
    · rw [hM0_mat]
      simp [fin3_cases_one, hC2, map_ofNat]
      ring
    · rw [hM0_mat]
      simp [fin3_cases_one, fin3_cases_two, fin2_cases_one, hC4]
    · rw [hM0_mat]
      simp [fin3_cases_two]
    · rw [hM0_mat]
      simp [fin3_cases_two, fin3_cases_one, fin2_cases_one, hC5]
    · rw [hM0_mat]
      simp [fin3_cases_two, fin2_cases_one, hC3]
      ring
  have hc13 : (3 : ℂ[X]) * (-Polynomial.C (-1 / 3 : ℂ)) = 1 := by
    rw [← map_ofNat (Polynomial.C : ℂ →+* ℂ[X]) 3, mul_neg, ← Polynomial.C.map_mul]
    norm_num
  have hc23 : (3 : ℂ[X]) * (-Polynomial.C (2 / 3 : ℂ)) = -2 := by
    rw [← map_ofNat (Polynomial.C : ℂ →+* ℂ[X]) 3, mul_neg, ← Polynomial.C.map_mul]
    norm_num; rw [map_ofNat]
  have hI2 : Polynomial.C Complex.I * Polynomial.C (-Complex.I) = (1 : ℂ[X]) := by
    rw [← Polynomial.C.map_mul]; simp
  have hm00 : 3 * M₀ 0 0 = -2 * Polynomial.X ^ 2 - 3 := by
    rw [hM0_entries.1]; linear_combination (Polynomial.X ^ 2) * hc23
  have hm11 : 3 * M₀ 1 1 = Polynomial.X ^ 2 + 3 := by
    rw [hM0_entries.2.2.2.2.1]; linear_combination (Polynomial.X ^ 2) * hc13
  have hm22 : 3 * M₀ 2 2 = Polynomial.X ^ 2 := by
    rw [hM0_entries.2.2.2.2.2.2.2.2]; linear_combination (Polynomial.X ^ 2) * hc13
  have hm01 : M₀ 0 1 = Polynomial.X := hM0_entries.2.1
  have hm02 : M₀ 0 2 = Polynomial.C Complex.I := hM0_entries.2.2.1
  have hm10 : M₀ 1 0 = Polynomial.X := hM0_entries.2.2.2.1
  have hm12 : M₀ 1 2 = 0 := hM0_entries.2.2.2.2.2.1
  have hm20 : M₀ 2 0 = Polynomial.C (-Complex.I) := hM0_entries.2.2.2.2.2.2.1
  have hm21 : M₀ 2 1 = 0 := hM0_entries.2.2.2.2.2.2.2.1
  let A₀ := monodromyCurveA witnessP witnessQ (canonicalH witnessP witnessQ r0)
    (canonicalG witnessP witnessQ r0) (canonicalF witnessP witnessQ r0) 1 witnessC 0
  let B₀ := monodromyCurveB witnessP witnessQ (canonicalH witnessP witnessQ r0)
    (canonicalG witnessP witnessQ r0) (canonicalF witnessP witnessQ r0) 1 witnessC 0
  have hA_eq : A₀ = Polynomial.C (-1 / 3 : ℂ) * Polynomial.X ^ 4 - 2 * Polynomial.X ^ 2 - 2 := by
    have h9A : (9 : ℂ[X]) * A₀ = -3 * Polynomial.X ^ 4 - 18 * Polynomial.X ^ 2 - 18 := by
      dsimp only [A₀]; rw [monodromyCurveA_apply, spectralCurveA_apply]
      calc 9 * (M₀ 0 0 * M₀ 1 1 + M₀ 0 0 * M₀ 2 2 + M₀ 1 1 * M₀ 2 2 -
            M₀ 0 1 * M₀ 1 0 - M₀ 0 2 * M₀ 2 0 - M₀ 1 2 * M₀ 2 1)
          = (3 * M₀ 0 0) * (3 * M₀ 1 1) + (3 * M₀ 0 0) * (3 * M₀ 2 2) +
              (3 * M₀ 1 1) * (3 * M₀ 2 2) - 9 * (M₀ 0 1 * M₀ 1 0) -
              9 * (M₀ 0 2 * M₀ 2 0) - 9 * (M₀ 1 2 * M₀ 2 1) := by ring
        _ = (-2 * Polynomial.X ^ 2 - 3) * (Polynomial.X ^ 2 + 3) +
              (-2 * Polynomial.X ^ 2 - 3) * Polynomial.X ^ 2 +
              (Polynomial.X ^ 2 + 3) * Polynomial.X ^ 2 -
              9 * (Polynomial.X * Polynomial.X) - 9 * 1 - 9 * (0 * 0) := by
            rw [hm00, hm11, hm22, hm01, hm10, hm02, hm20, hI2, hm12, hm21]
        _ = -3 * Polynomial.X ^ 4 - 18 * Polynomial.X ^ 2 - 18 := by ring
    have h9R : (9 : ℂ[X]) * (Polynomial.C (-1 / 3 : ℂ) * Polynomial.X ^ 4 -
        2 * Polynomial.X ^ 2 - 2) = -3 * Polynomial.X ^ 4 - 18 * Polynomial.X ^ 2 - 18 := by
      have hc9 : (9 : ℂ[X]) * Polynomial.C (-1 / 3 : ℂ) = -3 := by
        rw [← map_ofNat (Polynomial.C : ℂ →+* ℂ[X]) 9, ← Polynomial.C.map_mul]
        norm_num; rw [map_ofNat]
      calc 9 * (Polynomial.C (-1 / 3 : ℂ) * Polynomial.X ^ 4 - 2 * Polynomial.X ^ 2 - 2)
          = (9 * Polynomial.C (-1 / 3 : ℂ)) * Polynomial.X ^ 4 -
              18 * Polynomial.X ^ 2 - 18 := by ring
        _ = -3 * Polynomial.X ^ 4 - 18 * Polynomial.X ^ 2 - 18 := by rw [hc9]
    have h9ne : (9 : ℂ[X]) ≠ 0 := by
      rw [← map_ofNat (Polynomial.C : ℂ →+* ℂ[X]) 9, Polynomial.C_ne_zero]; norm_num
    exact mul_left_cancel₀ h9ne (h9A.trans h9R.symm)
  have h27R : (27 : ℂ[X]) * (Polynomial.C (2 / 27 : ℂ) * Polynomial.X ^ 6 +
      Polynomial.C (2 / 3 : ℂ) * Polynomial.X ^ 4 + Polynomial.C (2 / 3 : ℂ) * Polynomial.X ^ 2 +
      1) = 2 * Polynomial.X ^ 6 + 18 * Polynomial.X ^ 4 + 18 * Polynomial.X ^ 2 + 27 := by
    have hc27 : (27 : ℂ[X]) * Polynomial.C (2 / 27 : ℂ) = 2 := by
      rw [← map_ofNat (Polynomial.C : ℂ →+* ℂ[X]) 27, ← Polynomial.C.map_mul]
      norm_num; rw [map_ofNat]
    have hc23' : (27 : ℂ[X]) * Polynomial.C (2 / 3 : ℂ) = 18 := by
      rw [← map_ofNat (Polynomial.C : ℂ →+* ℂ[X]) 27, ← Polynomial.C.map_mul]
      norm_num; rw [map_ofNat]
    calc 27 * (Polynomial.C (2 / 27 : ℂ) * Polynomial.X ^ 6 +
          Polynomial.C (2 / 3 : ℂ) * Polynomial.X ^ 4 +
          Polynomial.C (2 / 3 : ℂ) * Polynomial.X ^ 2 + 1)
        = (27 * Polynomial.C (2 / 27 : ℂ)) * Polynomial.X ^ 6 +
            (27 * Polynomial.C (2 / 3 : ℂ)) * Polynomial.X ^ 4 +
            (27 * Polynomial.C (2 / 3 : ℂ)) * Polynomial.X ^ 2 + 27 := by ring
      _ = 2 * Polynomial.X ^ 6 + 18 * Polynomial.X ^ 4 + 18 * Polynomial.X ^ 2 + 27 := by
          rw [hc27, hc23']
  have hB_eq : B₀ = Polynomial.C (2 / 27 : ℂ) * Polynomial.X ^ 6 +
      Polynomial.C (2 / 3 : ℂ) * Polynomial.X ^ 4 + Polynomial.C (2 / 3 : ℂ) * Polynomial.X ^ 2 +
      1 := by
    have h27B : (27 : ℂ[X]) * B₀ =
        2 * Polynomial.X ^ 6 + 18 * Polynomial.X ^ 4 + 18 * Polynomial.X ^ 2 + 27 := by
      dsimp only [B₀]; rw [monodromyCurveB_apply, spectralCurveB_apply, Matrix.det_fin_three]
      change 27 * -(M₀ 0 0 * M₀ 1 1 * M₀ 2 2 - M₀ 0 0 * M₀ 1 2 * M₀ 2 1 -
        M₀ 0 1 * M₀ 1 0 * M₀ 2 2 + M₀ 0 1 * M₀ 1 2 * M₀ 2 0 +
        M₀ 0 2 * M₀ 1 0 * M₀ 2 1 - M₀ 0 2 * M₀ 1 1 * M₀ 2 0) = _
      calc 27 * -(M₀ 0 0 * M₀ 1 1 * M₀ 2 2 - M₀ 0 0 * M₀ 1 2 * M₀ 2 1 -
            M₀ 0 1 * M₀ 1 0 * M₀ 2 2 + M₀ 0 1 * M₀ 1 2 * M₀ 2 0 +
            M₀ 0 2 * M₀ 1 0 * M₀ 2 1 - M₀ 0 2 * M₀ 1 1 * M₀ 2 0)
          = -((3 * M₀ 0 0) * (3 * M₀ 1 1) * (3 * M₀ 2 2) -
              9 * (3 * M₀ 0 0) * M₀ 1 2 * M₀ 2 1 - 9 * M₀ 0 1 * M₀ 1 0 * (3 * M₀ 2 2) +
              27 * M₀ 0 1 * M₀ 1 2 * M₀ 2 0 + 27 * M₀ 0 2 * M₀ 1 0 * M₀ 2 1 -
              9 * (M₀ 0 2 * M₀ 2 0) * (3 * M₀ 1 1)) := by ring
        _ = -((-2 * Polynomial.X ^ 2 - 3) * (Polynomial.X ^ 2 + 3) * Polynomial.X ^ 2 -
              9 * (-2 * Polynomial.X ^ 2 - 3) * 0 * 0 -
              9 * Polynomial.X * Polynomial.X * Polynomial.X ^ 2 +
              27 * Polynomial.X * 0 * Polynomial.C (-Complex.I) +
              27 * Polynomial.C Complex.I * Polynomial.X * 0 -
              9 * 1 * (Polynomial.X ^ 2 + 3)) := by
            rw [hm00, hm11, hm22, hm01, hm10, hm02, hm20, hI2, hm12, hm21]
        _ = 2 * Polynomial.X ^ 6 + 18 * Polynomial.X ^ 4 + 18 * Polynomial.X ^ 2 + 27 := by ring
    have h27ne : (27 : ℂ[X]) ≠ 0 := by
      rw [← map_ofNat (Polynomial.C : ℂ →+* ℂ[X]) 27, Polynomial.C_ne_zero]; norm_num
    exact mul_left_cancel₀ h27ne (h27B.trans h27R.symm)
  have hΔ_eq : monodromyDisc witnessP witnessQ r0 1 witnessC 0 =
      4 * Polynomial.X ^ 8 + 36 * Polynomial.X ^ 6 + 64 * Polynomial.X ^ 4 +
        60 * Polynomial.X ^ 2 + 5 := by
    have h3A : 3 * A₀ = -Polynomial.X ^ 4 - 6 * Polynomial.X ^ 2 - 6 := by
      rw [hA_eq]
      have hc3 : (3 : ℂ[X]) * Polynomial.C (-1 / 3 : ℂ) = -1 := by
        rw [← map_ofNat (Polynomial.C : ℂ →+* ℂ[X]) 3, ← Polynomial.C.map_mul]; norm_num
      calc 3 * (Polynomial.C (-1 / 3 : ℂ) * Polynomial.X ^ 4 - 2 * Polynomial.X ^ 2 - 2)
          = (3 * Polynomial.C (-1 / 3 : ℂ)) * Polynomial.X ^ 4 -
              6 * Polynomial.X ^ 2 - 6 := by ring
        _ = -Polynomial.X ^ 4 - 6 * Polynomial.X ^ 2 - 6 := by rw [hc3]; ring
    have h27B : 27 * B₀ =
        2 * Polynomial.X ^ 6 + 18 * Polynomial.X ^ 4 + 18 * Polynomial.X ^ 2 + 27 := by
      rw [hB_eq]; exact h27R
    have h729 : (729 : ℂ[X]) * monodromyDisc witnessP witnessQ r0 1 witnessC 0 =
        729 * (4 * Polynomial.X ^ 8 + 36 * Polynomial.X ^ 6 + 64 * Polynomial.X ^ 4 +
          60 * Polynomial.X ^ 2 + 5) := by
      rw [monodromyDisc_eq]
      change 729 * (-4 * A₀ ^ 3 - 27 * B₀ ^ 2) = _
      calc 729 * (-4 * A₀ ^ 3 - 27 * B₀ ^ 2)
          = -108 * (3 * A₀) ^ 3 - 27 * (27 * B₀) ^ 2 := by ring
        _ = -108 * (-Polynomial.X ^ 4 - 6 * Polynomial.X ^ 2 - 6) ^ 3 -
              27 * (2 * Polynomial.X ^ 6 + 18 * Polynomial.X ^ 4 +
                18 * Polynomial.X ^ 2 + 27) ^ 2 := by rw [h3A, h27B]
        _ = 729 * (4 * Polynomial.X ^ 8 + 36 * Polynomial.X ^ 6 + 64 * Polynomial.X ^ 4 +
              60 * Polynomial.X ^ 2 + 5) := by ring
    have h729ne : (729 : ℂ[X]) ≠ 0 := by
      rw [← map_ofNat (Polynomial.C : ℂ →+* ℂ[X]) 729, Polynomial.C_ne_zero]; norm_num
    exact mul_left_cancel₀ h729ne h729
  have hsq : Squarefree (monodromyDisc witnessP witnessQ r0 1 witnessC 0) :=
    witnessPoly_bezout _ hΔ_eq
  have hirr : Irreducible (spectralCurveMvPoly witnessP witnessQ r0 1 witnessC 0) := by
    rw [spectralCurveMvPoly_def]
    exact witnessPoly_irreducible _ _ hA_eq hB_eq
  obtain ⟨F, _, _, _, _, μ, hμ_gen, hμ_eq, hg⟩ :=
    exists_functionField_monodromyCurve_genus_eq witnessP witnessQ r0 le_rfl witnessC 0
      hsq hnd hirr
  exact ⟨witnessP, witnessQ, r0, witnessC, hp_cd, hq_cd, hinv, fun _ ↦ rfl, hp_ne, hlin,
    hstat, hnd, hsq, hirr, F, inferInstance, inferInstance, inferInstance, inferInstance, μ,
    hμ_gen, hμ_eq, hg.trans (by decide : 2 * 1 = 2)⟩

end Papers.arxiv_2211_12895
