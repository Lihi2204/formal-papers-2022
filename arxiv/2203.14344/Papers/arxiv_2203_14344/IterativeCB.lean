module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Sitnik, "On generalizations of
   discrete and integral Cauchy-Bunyakovskii inequalities by the method of mean values. Some
   applications", arXiv:2203.14344 (v1), https://arxiv.org/abs/2203.14344. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2203_14344.Means

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Iterative Power-Mean Cauchy–Bunyakovskii Refinement Procedure

This module formalizes the first part of Section 5.3 of S. M. Sitnik's paper `arXiv:2203.14344v1`
under standard Lean axioms: the iterative power-mean Cauchy–Bunyakovskii refinement procedure
(Theorem 12, , `\eqref{it1}`–`\eqref{it3}`) on s-finite measure spaces and on
compact intervals `[a, b]`, pointwise convergence of the conjugate power-mean iteration
`(M_α, M_{-α})` to the geometric mean, convergence of the integral functionals `L_n`, `G_n`, and
`A_n`, and a counterexample showing that the `n = 1` two-sided chain fails without `g ≤ f`.

## Main declarations

* `Papers.arxiv_2203_14344.iterCBSeq`, `Papers.arxiv_2203_14344.iterCBU`,
  `Papers.arxiv_2203_14344.iterCBV`, `Papers.arxiv_2203_14344.iterCBL`,
  `Papers.arxiv_2203_14344.iterCBG`, `Papers.arxiv_2203_14344.iterCBA`,
  `Papers.arxiv_2203_14344.iterCBIntervalL`, `Papers.arxiv_2203_14344.iterCBIntervalG`,
  `Papers.arxiv_2203_14344.iterCBIntervalA`: iterative power-mean refinement sequences and
  integral functionals.
* `Papers.arxiv_2203_14344.iterCB_pos`, `Papers.arxiv_2203_14344.iterCB_prod_eq`,
  `Papers.arxiv_2203_14344.iterCB_mono_pointwise`,
  `Papers.arxiv_2203_14344.iterCB_mono_pointwise_zero`,
  `Papers.arxiv_2203_14344.hasIterativeMean_powerMean_pair`: pointwise positivity, product
  invariance, monotonicity, and convergence to `√(x * y)`.
* `Papers.arxiv_2203_14344.iterCB_A_chain`, `Papers.arxiv_2203_14344.iterCB_LG_chain`,
  `Papers.arxiv_2203_14344.iterCB_LG_chain_of_le`, `Papers.arxiv_2203_14344.tendsto_iterCB_L`,
  `Papers.arxiv_2203_14344.tendsto_iterCB_G`, `Papers.arxiv_2203_14344.tendsto_iterCB_A`,
  `Papers.arxiv_2203_14344.iterCBInterval_A_chain`,
  `Papers.arxiv_2203_14344.iterCBInterval_LG_chain`,
  `Papers.arxiv_2203_14344.iterCBInterval_LG_chain_of_le`,
  `Papers.arxiv_2203_14344.tendsto_iterCBInterval_A`,
  `Papers.arxiv_2203_14344.iterCBInterval_A_chain_of_continuousOn`,
  `Papers.arxiv_2203_14344.iterCBInterval_LG_chain_of_continuousOn`,
  `Papers.arxiv_2203_14344.iterCBInterval_LG_chain_of_le_of_continuousOn`,
  `Papers.arxiv_2203_14344.tendsto_iterCBInterval_A_of_continuousOn`,
  `Papers.arxiv_2203_14344.iterCB_LG_n1_counterexample`: Theorem 12 (,
  `\eqref{it1}`–`\eqref{it3}`) on s-finite measure spaces and on `[a, b]` (both for
  square-integrable and continuous functions), with counterexample at `n = 1` without `g ≤ f`.

## Source correspondence

* `arxivKB.tex` (`arXiv:2203.14344v1`, Section 5.3, lines
  1152–1215): Theorem 12 (, `\eqref{it1}`–`\eqref{it3}`, lines 1172–1197).

## Formalization notes

* In Theorem 12 (`\eqref{it2}`), `L_{n-1} ≤ L_n ≤ S ≤ G_n ≤ G_{n-1}` fails at `n = 1` without
  `g ≤ f` (`iterCB_LG_n1_counterexample`); it holds unconditionally for `n ≥ 2`
  (`iterCB_LG_chain`) and for all `n ≥ 1` under `g ≤ f` a.e. (`iterCB_LG_chain_of_le`).
-/

public section

open Filter Real Set MeasureTheory
open scoped Topology Interval

namespace Papers.arxiv_2203_14344

/-! ### Iterative Power-Mean Cauchy–Bunyakovskii Refinement Procedure (Theorem 12) -/

section IterativeCB

/-- Iterative power-mean pair `(U_n x, V_n x)` starting from `(f x, g x)` with order `α`:
`U_{n+1} = M_α(U_n, V_n)` and `V_{n+1} = M_{-α}(U_n, V_n)`. -/
noncomputable def iterCBSeq {Ω : Type*} (α : ℝ) (f g : Ω → ℝ) (n : ℕ) (x : Ω) : ℝ × ℝ :=
  iterMeanSeq (powerMean (α : ℝ)) (powerMean ((-α : ℝ) : EReal)) (f x) (g x) n

/-- Upper iterate function `U_n` of the iterative power-mean refinement procedure. -/
noncomputable def iterCBU {Ω : Type*} (α : ℝ) (f g : Ω → ℝ) (n : ℕ) (x : Ω) : ℝ :=
  (iterCBSeq α f g n x).1

/-- Lower iterate function `V_n` of the iterative power-mean refinement procedure. -/
noncomputable def iterCBV {Ω : Type*} (α : ℝ) (f g : Ω → ℝ) (n : ℕ) (x : Ω) : ℝ :=
  (iterCBSeq α f g n x).2

theorem iterCBSeq_def {Ω : Type*} (α : ℝ) (f g : Ω → ℝ) (n : ℕ) (x : Ω) :
    iterCBSeq α f g n x =
      iterMeanSeq (powerMean (α : ℝ)) (powerMean ((-α : ℝ) : EReal)) (f x) (g x) n := by rfl
theorem iterCBU_def {Ω : Type*} (α : ℝ) (f g : Ω → ℝ) (n : ℕ) (x : Ω) :
    iterCBU α f g n x = (iterCBSeq α f g n x).1 := by rfl
theorem iterCBV_def {Ω : Type*} (α : ℝ) (f g : Ω → ℝ) (n : ℕ) (x : Ω) :
    iterCBV α f g n x = (iterCBSeq α f g n x).2 := by rfl

@[simp] theorem iterCBU_zero {Ω : Type*} (α : ℝ) (f g : Ω → ℝ) (x : Ω) :
    iterCBU α f g 0 x = f x := by rw [iterCBU_def, iterCBSeq_def, iterMeanSeq_zero]
@[simp] theorem iterCBV_zero {Ω : Type*} (α : ℝ) (f g : Ω → ℝ) (x : Ω) :
    iterCBV α f g 0 x = g x := by rw [iterCBV_def, iterCBSeq_def, iterMeanSeq_zero]
@[simp] theorem iterCBU_succ {Ω : Type*} (α : ℝ) (f g : Ω → ℝ) (n : ℕ) (x : Ω) :
    iterCBU α f g (n + 1) x = powerMean (α : ℝ) (iterCBU α f g n x) (iterCBV α f g n x) := by
  rw [iterCBU_def, iterCBSeq_def, iterMeanSeq_succ]; rfl
@[simp] theorem iterCBV_succ {Ω : Type*} (α : ℝ) (f g : Ω → ℝ) (n : ℕ) (x : Ω) :
    iterCBV α f g (n + 1) x =
      powerMean ((-α : ℝ) : EReal) (iterCBU α f g n x) (iterCBV α f g n x) := by
  rw [iterCBV_def, iterCBSeq_def, iterMeanSeq_succ]; rfl

/-- Lower integral functional $L_n = \int V_n^2 \, d\mu$. -/
noncomputable def iterCBL {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (α : ℝ) (f g : Ω → ℝ) (n : ℕ) : ℝ := ∫ x, (iterCBV α f g n x) ^ 2 ∂μ

/-- Upper integral functional $G_n = \int U_n^2 \, d\mu$. -/
noncomputable def iterCBG {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (α : ℝ) (f g : Ω → ℝ) (n : ℕ) : ℝ := ∫ x, (iterCBU α f g n x) ^ 2 ∂μ

/-- Product functional $A_n = L_n G_n$ of the iterative power-mean refinement procedure. -/
noncomputable def iterCBA {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (α : ℝ) (f g : Ω → ℝ) (n : ℕ) : ℝ := iterCBL μ α f g n * iterCBG μ α f g n

theorem iterCBL_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (α : ℝ) (f g : Ω → ℝ) (n : ℕ) : iterCBL μ α f g n = ∫ x, (iterCBV α f g n x) ^ 2 ∂μ := by rfl
theorem iterCBG_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (α : ℝ) (f g : Ω → ℝ) (n : ℕ) : iterCBG μ α f g n = ∫ x, (iterCBU α f g n x) ^ 2 ∂μ := by rfl
theorem iterCBA_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (α : ℝ) (f g : Ω → ℝ) (n : ℕ) :
    iterCBA μ α f g n = iterCBL μ α f g n * iterCBG μ α f g n := by rfl

/-- Interval-integral lower functional $L_n = \int_a^b V_n^2 \, dx$. -/
noncomputable def iterCBIntervalL (α : ℝ) (f g : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ∫ x in a..b, (iterCBV α f g n x) ^ 2

/-- Interval-integral upper functional $G_n = \int_a^b U_n^2 \, dx$. -/
noncomputable def iterCBIntervalG (α : ℝ) (f g : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ∫ x in a..b, (iterCBU α f g n x) ^ 2

/-- Interval-integral product functional $A_n = L_n G_n$. -/
noncomputable def iterCBIntervalA (α : ℝ) (f g : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  iterCBIntervalL α f g a b n * iterCBIntervalG α f g a b n

theorem iterCBIntervalL_def (α : ℝ) (f g : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    iterCBIntervalL α f g a b n = ∫ x in a..b, (iterCBV α f g n x) ^ 2 := by rfl
theorem iterCBIntervalG_def (α : ℝ) (f g : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    iterCBIntervalG α f g a b n = ∫ x in a..b, (iterCBU α f g n x) ^ 2 := by rfl
theorem iterCBIntervalA_def (α : ℝ) (f g : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    iterCBIntervalA α f g a b n =
      iterCBIntervalL α f g a b n * iterCBIntervalG α f g a b n := by rfl
theorem iterCBIntervalL_eq_iterCBL {a b : ℝ} (hab : a ≤ b) (α : ℝ) (f g : ℝ → ℝ) (n : ℕ) :
    iterCBIntervalL α f g a b n = iterCBL (volume.restrict (Ioc a b)) α f g n := by
  rw [iterCBIntervalL_def, iterCBL_def, intervalIntegral.integral_of_le hab]
theorem iterCBIntervalG_eq_iterCBG {a b : ℝ} (hab : a ≤ b) (α : ℝ) (f g : ℝ → ℝ) (n : ℕ) :
    iterCBIntervalG α f g a b n = iterCBG (volume.restrict (Ioc a b)) α f g n := by
  rw [iterCBIntervalG_def, iterCBG_def, intervalIntegral.integral_of_le hab]
theorem iterCBIntervalA_eq_iterCBA {a b : ℝ} (hab : a ≤ b) (α : ℝ) (f g : ℝ → ℝ) (n : ℕ) :
    iterCBIntervalA α f g a b n = iterCBA (volume.restrict (Ioc a b)) α f g n := by
  rw [iterCBIntervalA_def, iterCBA_def, iterCBIntervalL_eq_iterCBL hab,
    iterCBIntervalG_eq_iterCBG hab]

/-- Positivity of the iterates `U_n` and `V_n`. -/
theorem iterCB_pos {Ω : Type*} (α : ℝ) {f g : Ω → ℝ} {x : Ω}
    (hf : 0 < f x) (hg : 0 < g x) (n : ℕ) :
    0 < iterCBU α f g n x ∧ 0 < iterCBV α f g n x := by
  induction n with
  | zero => rw [iterCBU_zero, iterCBV_zero]; exact ⟨hf, hg⟩
  | succ k ih =>
    rw [iterCBU_succ, iterCBV_succ]
    exact ⟨powerMean_pos _ ih.1 ih.2, powerMean_pos _ ih.1 ih.2⟩

/-- Pointwise product invariance: `U_n x * V_n x = f x * g x` for all `n`. -/
theorem iterCB_prod_eq {Ω : Type*} (α : ℝ) {f g : Ω → ℝ} {x : Ω}
    (hf : 0 < f x) (hg : 0 < g x) (n : ℕ) :
    iterCBU α f g n x * iterCBV α f g n x = f x * g x := by
  induction n with
  | zero => rw [iterCBU_zero, iterCBV_zero]
  | succ k ih =>
    have hp := iterCB_pos α hf hg k
    rw [iterCBU_succ, iterCBV_succ, EReal.coe_neg,
      ← complementaryMean_powerMean (α : ℝ) hp.1 hp.2,
      (powerMean_isPosAbstractMean (α : ℝ)).mul_complementaryMean hp.1 hp.2, ih]

private lemma iterCB_bounds {Ω : Type*} (α : ℝ) {f g : Ω → ℝ} {x : Ω}
    (hf : 0 < f x) (hg : 0 < g x) (n : ℕ) :
    (min (f x) (g x) ≤ iterCBU α f g n x ∧ iterCBU α f g n x ≤ max (f x) (g x)) ∧
    (min (f x) (g x) ≤ iterCBV α f g n x ∧ iterCBV α f g n x ≤ max (f x) (g x)) := by
  induction n with
  | zero =>
    rw [iterCBU_zero, iterCBV_zero]
    exact ⟨⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_right _ _, le_max_right _ _⟩⟩
  | succ k ih =>
    have hp := iterCB_pos α hf hg k
    have hU := (powerMean_isPosAbstractMean (α : ℝ)).internality hp.1 hp.2
    have hV := (powerMean_isPosAbstractMean ((-α : ℝ) : EReal)).internality hp.1 hp.2
    rw [iterCBU_succ, iterCBV_succ]
    exact ⟨⟨le_trans (le_min ih.1.1 ih.2.1) hU.1, le_trans hU.2 (max_le ih.1.2 ih.2.2)⟩,
      ⟨le_trans (le_min ih.1.1 ih.2.1) hV.1, le_trans hV.2 (max_le ih.1.2 ih.2.2)⟩⟩

private lemma iterCB_V_le_sqrt_le_U {Ω : Type*} {α : ℝ} (hα : 0 < α) {f g : Ω → ℝ} {x : Ω}
    (hf : 0 < f x) (hg : 0 < g x) {n : ℕ} (hn : 1 ≤ n) :
    iterCBV α f g n x ≤ Real.sqrt (f x * g x) ∧ Real.sqrt (f x * g x) ≤ iterCBU α f g n x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hp := iterCB_pos α hf hg k
  have hle1 : ((-α : ℝ) : EReal) ≤ (0 : EReal) := by
    rw [← EReal.coe_zero]; exact EReal.coe_le_coe_iff.mpr (by linarith)
  have hle2 : (0 : EReal) ≤ (α : EReal) := by
    rw [← EReal.coe_zero]; exact EReal.coe_le_coe_iff.mpr hα.le
  have h1 := powerMean_mono_order hle1 hp.1 hp.2
  have h2 := powerMean_mono_order hle2 hp.1 hp.2
  rw [powerMean_zero, iterCB_prod_eq α hf hg k] at h1 h2
  rw [iterCBV_succ, iterCBU_succ]
  exact ⟨h1, h2⟩

/-- Pointwise monotonicity of the iterates for `n ≥ 1` (unconditionally for positive `f, g`). -/
theorem iterCB_mono_pointwise {Ω : Type*} {α : ℝ} (hα : 0 < α) {f g : Ω → ℝ} {x : Ω}
    (hf : 0 < f x) (hg : 0 < g x) {n : ℕ} (hn : 1 ≤ n) :
    iterCBV α f g n x ≤ iterCBV α f g (n + 1) x ∧
    iterCBV α f g (n + 1) x ≤ Real.sqrt (f x * g x) ∧
    Real.sqrt (f x * g x) ≤ iterCBU α f g (n + 1) x ∧
    iterCBU α f g (n + 1) x ≤ iterCBU α f g n x := by
  have hp := iterCB_pos α hf hg n
  have hord := iterCB_V_le_sqrt_le_U hα hf hg hn
  have hVU : iterCBV α f g n x ≤ iterCBU α f g n x := le_trans hord.1 hord.2
  have hord1 := iterCB_V_le_sqrt_le_U hα hf hg (Nat.succ_le_succ (Nat.zero_le n))
  have hU_int := (powerMean_isPosAbstractMean (α : ℝ)).internality hp.1 hp.2
  have hV_int := (powerMean_isPosAbstractMean ((-α : ℝ) : EReal)).internality hp.1 hp.2
  rw [min_eq_right hVU] at hV_int
  rw [max_eq_left hVU] at hU_int
  rw [iterCBV_succ, iterCBU_succ] at hord1 ⊢
  exact ⟨hV_int.1, hord1.1, hord1.2, hU_int.2⟩

/-- Pointwise monotonicity at step `0 → 1` when `g x ≤ f x`. -/
theorem iterCB_mono_pointwise_zero {Ω : Type*} {α : ℝ} (hα : 0 < α) {f g : Ω → ℝ} {x : Ω}
    (hf : 0 < f x) (hg : 0 < g x) (hle : g x ≤ f x) :
    iterCBV α f g 0 x ≤ iterCBV α f g 1 x ∧
    iterCBV α f g 1 x ≤ Real.sqrt (f x * g x) ∧
    Real.sqrt (f x * g x) ≤ iterCBU α f g 1 x ∧
    iterCBU α f g 1 x ≤ iterCBU α f g 0 x := by
  have hord1 := iterCB_V_le_sqrt_le_U hα hf hg le_rfl
  have hU_int := (powerMean_isPosAbstractMean (α : ℝ)).internality hf hg
  have hV_int := (powerMean_isPosAbstractMean ((-α : ℝ) : EReal)).internality hf hg
  rw [min_eq_right hle] at hV_int
  rw [max_eq_left hle] at hU_int
  have hU1 : iterCBU α f g 1 x = powerMean (α : ℝ) (f x) (g x) := by
    rw [iterCBU_succ α f g 0 x, iterCBU_zero, iterCBV_zero]
  have hV1 : iterCBV α f g 1 x = powerMean ((-α : ℝ) : EReal) (f x) (g x) := by
    rw [iterCBV_succ α f g 0 x, iterCBU_zero, iterCBV_zero]
  rw [iterCBV_zero, iterCBU_zero]
  exact ⟨hV1 ▸ hV_int.1, hord1.1, hord1.2, hU1 ▸ hU_int.2⟩

/-- Pointwise convergence of the conjugate power-mean iteration `(M_α, M_{-α})` to the geometric
mean `√(x * y)` for any `α > 0` and `x, y > 0`. -/
theorem hasIterativeMean_powerMean_pair {α x y : ℝ} (hα : 0 < α) (hx : 0 < x) (hy : 0 < y) :
    HasIterativeMean (powerMean (α : ℝ)) (powerMean ((-α : ℝ) : EReal)) x y
      (Real.sqrt (x * y)) := by
  let f : Unit → ℝ := fun _ ↦ x; let g : Unit → ℝ := fun _ ↦ y
  let u : ℕ → ℝ := fun n ↦ iterCBU α f g n (); let v : ℕ → ℝ := fun n ↦ iterCBV α f g n ()
  have hmono : ∀ n, 1 ≤ n → v n ≤ v (n + 1) ∧ v (n + 1) ≤ Real.sqrt (x * y) ∧
      Real.sqrt (x * y) ≤ u (n + 1) ∧ u (n + 1) ≤ u n := fun n hn ↦
    iterCB_mono_pointwise hα (f := f) (g := g) (x := ()) hx hy hn
  have hord : ∀ n, v (n + 1) ≤ Real.sqrt (x * y) ∧ Real.sqrt (x * y) ≤ u (n + 1) := fun n ↦
    iterCB_V_le_sqrt_le_U hα (f := f) (g := g) (x := ()) hx hy (Nat.succ_le_succ (Nat.zero_le n))
  have hu_bdd : BddBelow (range (fun n ↦ u (n + 1))) :=
    ⟨Real.sqrt (x * y), by rintro _ ⟨n, rfl⟩; exact (hord n).2⟩
  have hv_bdd : BddAbove (range (fun n ↦ v (n + 1))) :=
    ⟨Real.sqrt (x * y), by rintro _ ⟨n, rfl⟩; exact (hord n).1⟩
  let U : ℝ := ⨅ n, u (n + 1); let V : ℝ := ⨆ n, v (n + 1)
  have hu_lim : Tendsto u atTop (𝓝 U) := (tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_ciInf
    (antitone_nat_of_succ_le fun n ↦ (hmono (n + 1) (Nat.succ_le_succ (Nat.zero_le n))).2.2.2)
    hu_bdd)
  have hv_lim : Tendsto v atTop (𝓝 V) := (tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_ciSup
    (monotone_nat_of_le_succ fun n ↦ (hmono (n + 1) (Nat.succ_le_succ (Nat.zero_le n))).1) hv_bdd)
  have hU_pos : 0 < U :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (mul_pos hx hy)) (le_ciInf fun n ↦ (hord n).2)
  have hV_pos : 0 < V :=
    lt_of_lt_of_le (iterCB_pos α (f := f) (g := g) (x := ()) hx hy 1).2 (le_ciSup hv_bdd 0)
  have hUV_prod : U * V = x * y := tendsto_nhds_unique (hu_lim.mul hv_lim)
    ((tendsto_const_nhds (x := x * y)).congr fun n ↦
      (iterCB_prod_eq α (f := f) (g := g) (x := ()) hx hy n).symm)
  have havg_pos : 0 < (U ^ α + V ^ α) / 2 :=
    div_pos (add_pos (Real.rpow_pos_of_pos hU_pos α) (Real.rpow_pos_of_pos hV_pos α)) two_pos
  have hU_fix : U = ((U ^ α + V ^ α) / 2) ^ (1 / α) := by
    have hstep := (((hu_lim.rpow_const (p := α) (Or.inl hU_pos.ne')).add
      (hv_lim.rpow_const (p := α) (Or.inl hV_pos.ne'))).div_const 2).rpow_const
      (p := 1 / α) (Or.inl havg_pos.ne')
    refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr hu_lim) (hstep.congr fun n ↦ ?_)
    have hpos := iterCB_pos α (f := f) (g := g) (x := ()) hx hy n
    dsimp only [u, v]; rw [iterCBU_succ, powerMean_coe_of_ne_zero hα.ne' hpos.1 hpos.2]
  have hU_eq_V : U = V := by
    have hpow : U ^ α = (U ^ α + V ^ α) / 2 := by
      calc U ^ α = (((U ^ α + V ^ α) / 2) ^ (1 / α)) ^ α := by rw [← hU_fix]
        _ = (U ^ α + V ^ α) / 2 := by
            rw [← Real.rpow_mul havg_pos.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    have hα_eq : U ^ α = V ^ α := by linarith
    have hinv : ∀ {z : ℝ}, 0 < z → (z ^ α) ^ (1 / α) = z := fun hz ↦ by
      rw [← Real.rpow_mul hz.le, mul_one_div_cancel hα.ne', Real.rpow_one]
    rw [← hinv hU_pos, hα_eq, hinv hV_pos]
  have hU_sqrt : U = Real.sqrt (x * y) := by
    rw [← hU_eq_V] at hUV_prod; rw [← hUV_prod, Real.sqrt_mul_self hU_pos.le]
  rw [hasIterativeMean_def]; exact ⟨hU_sqrt ▸ hu_lim, (hU_eq_V ▸ hU_sqrt) ▸ hv_lim⟩

private lemma two_point_mean_sq_ineq {M : ℝ → ℝ → ℝ} (hM : IsPosAbstractMean M)
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    M a b ^ 2 * complementaryMean M c d ^ 2 + M c d ^ 2 * complementaryMean M a b ^ 2 ≤
      a ^ 2 * d ^ 2 + c ^ 2 * b ^ 2 := by
  have haux : ∀ {a₁ b₁ c₁ d₁ : ℝ}, 0 < a₁ → 0 < b₁ → 0 < c₁ → 0 < d₁ →
      b₁ / a₁ ≤ d₁ / c₁ →
      M a₁ b₁ ^ 2 * complementaryMean M c₁ d₁ ^ 2 +
        M c₁ d₁ ^ 2 * complementaryMean M a₁ b₁ ^ 2 ≤ a₁ ^ 2 * d₁ ^ 2 + c₁ ^ 2 * b₁ ^ 2 := by
    intro a₁ b₁ c₁ d₁ ha₁ hb₁ hc₁ hd₁ hrat
    have hM' := hM.complementary
    set P := M a₁ b₁ * complementaryMean M c₁ d₁; set Q := M c₁ d₁ * complementaryMean M a₁ b₁
    set R := a₁ * d₁; set S := c₁ * b₁
    have hP_pos : 0 < P := mul_pos (hM.pos ha₁ hb₁) (hM'.pos hc₁ hd₁)
    have hQ_pos : 0 < Q := mul_pos (hM.pos hc₁ hd₁) (hM'.pos ha₁ hb₁)
    have hPQ : P * Q = R * S := by
      calc P * Q = (M a₁ b₁ * complementaryMean M a₁ b₁) *
              (M c₁ d₁ * complementaryMean M c₁ d₁) := by ring
        _ = (a₁ * b₁) * (c₁ * d₁) := by
            rw [hM.mul_complementaryMean ha₁ hb₁, hM.mul_complementaryMean hc₁ hd₁]
        _ = R * S := by ring
    have hhom : ∀ {N : ℝ → ℝ → ℝ}, IsPosAbstractMean N → ∀ {x y : ℝ}, 0 < x → 0 < y →
        N x y = x * N 1 (y / x) := fun hN _ _ hx hy ↦ by
      rw [← hN.homogeneous hx zero_lt_one (div_pos hy hx), mul_one, mul_div_cancel₀ _ hx.ne']
    have hPR : P ≤ R := by
      have hm := hM.mono_right zero_lt_one (div_pos hb₁ ha₁) hrat
      have hpos2 := hM.pos zero_lt_one (div_pos hd₁ hc₁)
      have hP_eq : P = R * (M 1 (b₁ / a₁) / M 1 (d₁ / c₁)) := by
        simp only [P, R, complementaryMean_def, hhom hM ha₁ hb₁, hhom hM hc₁ hd₁]
        field_simp [hc₁.ne', hpos2.ne']
      rw [hP_eq]; exact mul_le_of_le_one_right (mul_pos ha₁ hd₁).le ((div_le_one hpos2).mpr hm)
    have hSP : S ≤ P := by
      have hm' := hM'.mono_right zero_lt_one (div_pos hb₁ ha₁) hrat
      have hpos1 := hM'.pos zero_lt_one (div_pos hb₁ ha₁)
      have hMab : M a₁ b₁ = a₁ * b₁ / complementaryMean M a₁ b₁ := by
        rw [eq_div_iff (hM'.pos ha₁ hb₁).ne', hM.mul_complementaryMean ha₁ hb₁]
      have hP_eq : P = S *
          (complementaryMean M 1 (d₁ / c₁) / complementaryMean M 1 (b₁ / a₁)) := by
        simp only [P, S, hMab, hhom hM' ha₁ hb₁, hhom hM' hc₁ hd₁]
        field_simp [ha₁.ne', hpos1.ne']
      rw [hP_eq]; exact le_mul_of_one_le_right (mul_pos hc₁ hb₁).le ((one_le_div hpos1).mpr hm')
    have hsum : P + Q ≤ R + S := le_of_mul_le_mul_left (by
      have hfac := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hPR) (sub_nonneg.mpr hSP)
      nlinarith [hPQ, hfac]) hP_pos
    have hsq : P ^ 2 + Q ^ 2 ≤ R ^ 2 + S ^ 2 := by nlinarith [hPQ, hsum, hP_pos, hQ_pos]
    simpa [P, Q, R, S, mul_pow] using hsq
  rcases le_total (b / a) (d / c) with h | h
  · exact haux ha hb hc hd h
  · linarith [haux hc hd ha hb h]

private lemma fubini_mean_sq_prod_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {M : ℝ → ℝ → ℝ} (hM : IsPosAbstractMean M) {u v : Ω → ℝ}
    (hu_pos : ∀ᵐ x ∂μ, 0 < u x) (hv_pos : ∀ᵐ x ∂μ, 0 < v x)
    (hu2 : Integrable (fun x ↦ u x ^ 2) μ) (hv2 : Integrable (fun x ↦ v x ^ 2) μ)
    (hM2 : Integrable (fun x ↦ M (u x) (v x) ^ 2) μ)
    (hM'2 : Integrable (fun x ↦ complementaryMean M (u x) (v x) ^ 2) μ) :
    (∫ x, M (u x) (v x) ^ 2 ∂μ) * (∫ x, complementaryMean M (u x) (v x) ^ 2 ∂μ) ≤
      (∫ x, u x ^ 2 ∂μ) * (∫ x, v x ^ 2 ∂μ) := by
  let F : Ω → ℝ := fun x ↦ M (u x) (v x) ^ 2
  let G : Ω → ℝ := fun x ↦ complementaryMean M (u x) (v x) ^ 2
  let U : Ω → ℝ := fun x ↦ u x ^ 2
  let V : Ω → ℝ := fun x ↦ v x ^ 2
  have hswap : ∀ {A B : Ω → ℝ}, Integrable A μ → Integrable B μ →
      Integrable (fun p : Ω × Ω ↦ A p.2 * B p.1) (μ.prod μ) ∧
      (∫ p : Ω × Ω, A p.2 * B p.1 ∂(μ.prod μ)) = (∫ x, A x ∂μ) * (∫ x, B x ∂μ) :=
    fun {A B} hA hB ↦ ⟨(hB.mul_prod hA).congr (Eventually.of_forall fun _ ↦ mul_comm _ _), by
      rw [integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _),
        integral_prod_mul (f := B) (g := A), mul_comm]⟩
  have h1 := hM2.mul_prod hM'2; have h2 := hswap hM2 hM'2
  have h3 := hu2.mul_prod hv2; have h4 := hswap hu2 hv2
  have h12 : Integrable (fun p : Ω × Ω ↦ F p.1 * G p.2 + F p.2 * G p.1) (μ.prod μ) := h1.add h2.1
  have h34 : Integrable (fun p : Ω × Ω ↦ U p.1 * V p.2 + U p.2 * V p.1) (μ.prod μ) := h3.add h4.1
  have hae : ∀ᵐ p : Ω × Ω ∂(μ.prod μ),
      F p.1 * G p.2 + F p.2 * G p.1 ≤ U p.1 * V p.2 + U p.2 * V p.1 := by
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hu_pos,
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hv_pos,
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hu_pos,
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hv_pos] with p u1 v1 u2 v2
    exact two_point_mean_sq_ineq hM u1 v1 u2 v2
  have hint := integral_mono_ae h12 h34 hae
  rw [integral_add h1 h2.1, integral_add h3 h4.1, integral_prod_mul (f := F) (g := G), h2.2,
    integral_prod_mul (f := U) (g := V), h4.2] at hint
  linarith

private lemma aestronglyMeasurable_of_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hf2 : Integrable (fun x ↦ f x ^ 2) μ) :
    AEStronglyMeasurable f μ :=
  (Real.continuous_sqrt.comp_aestronglyMeasurable hf2.aestronglyMeasurable).congr
    (hf_pos.mono fun _ hx ↦ Real.sqrt_sq hx.le)

private lemma iterCB_aestronglyMeasurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : ℝ} (hα : α ≠ 0) {f g : Ω → ℝ}
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) (n : ℕ) :
    AEStronglyMeasurable (iterCBU α f g n) μ ∧ AEStronglyMeasurable (iterCBV α f g n) μ := by
  induction n with
  | zero =>
    rw [show iterCBU α f g 0 = f from funext (iterCBU_zero α f g),
      show iterCBV α f g 0 = g from funext (iterCBV_zero α f g)]
    exact ⟨hf, hg⟩
  | succ k ih =>
    have hpow : ∀ {p : ℝ}, p ≠ 0 →
        AEStronglyMeasurable (fun x ↦ powerMean (p : ℝ) (iterCBU α f g k x)
          (iterCBV α f g k x)) μ := fun {p} hp ↦ by
      refine ((((ih.1.aemeasurable.pow_const p).add (ih.2.aemeasurable.pow_const p)).div_const 2
        |>.pow_const (1 / p)).aestronglyMeasurable).congr ?_
      filter_upwards [hf_pos, hg_pos] with x hfx hgx
      have hpos := iterCB_pos α hfx hgx k
      exact (powerMean_coe_of_ne_zero hp hpos.1 hpos.2).symm
    rw [show iterCBU α f g (k + 1) = fun x ↦ powerMean (α : ℝ) (iterCBU α f g k x)
        (iterCBV α f g k x) from funext (iterCBU_succ α f g k),
      show iterCBV α f g (k + 1) = fun x ↦ powerMean ((-α : ℝ) : EReal) (iterCBU α f g k x)
        (iterCBV α f g k x) from funext (iterCBV_succ α f g k)]
    exact ⟨hpow hα, hpow (neg_ne_zero.mpr hα)⟩

private lemma iterCB_norm_sq_le {Ω : Type*} (α : ℝ) {f g : Ω → ℝ} {x : Ω}
    (hfx : 0 < f x) (hgx : 0 < g x) (n : ℕ) :
    ‖iterCBU α f g n x ^ 2‖ ≤ f x ^ 2 + g x ^ 2 ∧
    ‖iterCBV α f g n x ^ 2‖ ≤ f x ^ 2 + g x ^ 2 := by
  have hb := iterCB_bounds α hfx hgx n
  have hp := iterCB_pos α hfx hgx n
  constructor <;> (
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rcases le_total (f x) (g x) with h | h
    · rw [max_eq_right h] at hb; nlinarith [hb.1.2, hb.2.2, hp.1, hp.2, sq_nonneg (f x)]
    · rw [max_eq_left h] at hb; nlinarith [hb.1.2, hb.2.2, hp.1, hp.2, sq_nonneg (g x)])

/-- Square-integrability of the iterates `U_n` and `V_n` when `f, g > 0` almost everywhere and
`f ^ 2, g ^ 2` are integrable. -/
theorem iterCB_integrable_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : ℝ} (hα : α ≠ 0) {f g : Ω → ℝ}
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ) (n : ℕ) :
    Integrable (fun x ↦ (iterCBU α f g n x) ^ 2) μ ∧
    Integrable (fun x ↦ (iterCBV α f g n x) ^ 2) μ := by
  have hm := iterCB_aestronglyMeasurable hα hf_pos hg_pos (aestronglyMeasurable_of_sq hf_pos hf2)
    (aestronglyMeasurable_of_sq hg_pos hg2) n
  refine ⟨(hf2.add hg2).mono' (hm.1.pow 2) ?_, (hf2.add hg2).mono' (hm.2.pow 2) ?_⟩
  · filter_upwards [hf_pos, hg_pos] with x hfx hgx; exact (iterCB_norm_sq_le α hfx hgx n).1
  · filter_upwards [hf_pos, hg_pos] with x hfx hgx; exact (iterCB_norm_sq_le α hfx hgx n).2

private lemma integrable_mul_of_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  refine (hf2.add hg2).mono' ((aestronglyMeasurable_of_sq hf_pos hf2).mul
    (aestronglyMeasurable_of_sq hg_pos hg2)) ?_
  filter_upwards [hf_pos, hg_pos] with x hfx hgx
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (mul_pos hfx hgx).le]
  nlinarith [sq_nonneg (f x - g x)]

/-- Unconditional chain of iterative Cauchy–Bunyakovskii refinements
`S ^ 2 ≤ A_n ≤ A_{n-1} ≤ (∫ f^2)(∫ g^2)` for all `n ≥ 1` on any s-finite measure space. -/
theorem iterCB_A_chain {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {α : ℝ} (hα : 0 < α) {f g : Ω → ℝ}
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ)
    {n : ℕ} (hn : 1 ≤ n) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ iterCBA μ α f g n ∧
    iterCBA μ α f g n ≤ iterCBA μ α f g (n - 1) ∧
    iterCBA μ α f g (n - 1) ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have hstep : ∀ k, iterCBA μ α f g (k + 1) ≤ iterCBA μ α f g k := fun k ↦ by
    have hk := iterCB_integrable_sq hα.ne' hf_pos hg_pos hf2 hg2 k
    have hk1 := iterCB_integrable_sq hα.ne' hf_pos hg_pos hf2 hg2 (k + 1)
    have hpu : ∀ᵐ x ∂μ, 0 < iterCBU α f g k x :=
      (hf_pos.and hg_pos).mono fun _ h ↦ (iterCB_pos α h.1 h.2 k).1
    have hpv : ∀ᵐ x ∂μ, 0 < iterCBV α f g k x :=
      (hf_pos.and hg_pos).mono fun _ h ↦ (iterCB_pos α h.1 h.2 k).2
    have hUeq : (fun x ↦ powerMean (α : ℝ) (iterCBU α f g k x) (iterCBV α f g k x) ^ 2) =
        fun x ↦ iterCBU α f g (k + 1) x ^ 2 := funext fun x ↦ by rw [iterCBU_succ]
    have hcomp_eq : ∀ᵐ x ∂μ,
        complementaryMean (powerMean (α : ℝ)) (iterCBU α f g k x) (iterCBV α f g k x) ^ 2 =
          iterCBV α f g (k + 1) x ^ 2 := by
      filter_upwards [hpu, hpv] with x hu hv
      rw [iterCBV_succ, complementaryMean_powerMean (α : ℝ) hu hv, EReal.coe_neg]
    have hle := fubini_mean_sq_prod_le (powerMean_isPosAbstractMean (α : ℝ)) hpu hpv hk.1 hk.2
      (hUeq ▸ hk1.1) (hk1.2.congr (hcomp_eq.mono fun _ h ↦ h.symm))
    rw [hUeq, integral_congr_ae hcomp_eq] at hle
    rw [iterCBA_def, iterCBA_def, iterCBL_def, iterCBG_def, iterCBL_def, iterCBG_def]; linarith
  have hcs : (∫ x, f x * g x ∂μ) ^ 2 ≤ iterCBA μ α f g n := by
    have hn_int := iterCB_integrable_sq hα.ne' hf_pos hg_pos hf2 hg2 n
    have hfg := integrable_mul_of_sq hf_pos hg_pos hf2 hg2
    have hpu : ∀ᵐ x ∂μ, 0 < iterCBU α f g n x :=
      (hf_pos.and hg_pos).mono fun _ h ↦ (iterCB_pos α h.1 h.2 n).1
    have hpv : ∀ᵐ x ∂μ, 0 < iterCBV α f g n x :=
      (hf_pos.and hg_pos).mono fun _ h ↦ (iterCB_pos α h.1 h.2 n).2
    have hgeq : ∀ᵐ x ∂μ, geomMean (iterCBU α f g n x) (iterCBV α f g n x) ^ 2 = f x * g x := by
      filter_upwards [hf_pos, hg_pos] with x hfx hgx
      rw [geomMean_def, iterCB_prod_eq α hfx hgx n, Real.sq_sqrt (mul_pos hfx hgx).le]
    have hg'eq : ∀ᵐ x ∂μ,
        complementaryMean geomMean (iterCBU α f g n x) (iterCBV α f g n x) ^ 2 = f x * g x := by
      filter_upwards [hf_pos, hg_pos] with x hfx hgx
      rw [complementaryMean_def, geomMean_def, iterCB_prod_eq α hfx hgx n, div_pow,
        Real.sq_sqrt (mul_pos hfx hgx).le, sq, mul_div_cancel_right₀ _ (mul_pos hfx hgx).ne']
    have hle := fubini_mean_sq_prod_le isAbstractMean_geomMean.toPosAbstractMean hpu hpv
      hn_int.1 hn_int.2 (hfg.congr (hgeq.mono fun _ h ↦ h.symm))
      (hfg.congr (hg'eq.mono fun _ h ↦ h.symm))
    rw [integral_congr_ae hgeq, integral_congr_ae hg'eq, ← sq] at hle
    rw [iterCBA_def, iterCBL_def, iterCBG_def]; linarith
  have h0 : iterCBA μ α f g 0 = (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
    rw [iterCBA_def, iterCBL_def, iterCBG_def]; simp only [iterCBV_zero, iterCBU_zero, mul_comm]
  exact ⟨hcs, (Nat.sub_add_cancel hn) ▸ hstep (n - 1),
    h0 ▸ antitone_nat_of_succ_le hstep (Nat.zero_le (n - 1))⟩

private lemma iterCB_LG_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : ℝ} (hα : 0 < α) {f g : Ω → ℝ}
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ)
    {m n : ℕ}
    (hpt : ∀ᵐ x ∂μ, iterCBV α f g m x ≤ iterCBV α f g n x ∧
      iterCBV α f g n x ≤ Real.sqrt (f x * g x) ∧
      Real.sqrt (f x * g x) ≤ iterCBU α f g n x ∧
      iterCBU α f g n x ≤ iterCBU α f g m x) :
    iterCBL μ α f g m ≤ iterCBL μ α f g n ∧ iterCBL μ α f g n ≤ ∫ x, f x * g x ∂μ ∧
    ∫ x, f x * g x ∂μ ≤ iterCBG μ α f g n ∧ iterCBG μ α f g n ≤ iterCBG μ α f g m := by
  have hm := iterCB_integrable_sq hα.ne' hf_pos hg_pos hf2 hg2 m
  have hn := iterCB_integrable_sq hα.ne' hf_pos hg_pos hf2 hg2 n
  have hfg := integrable_mul_of_sq hf_pos hg_pos hf2 hg2
  rw [iterCBL_def, iterCBL_def, iterCBG_def, iterCBG_def]
  refine ⟨integral_mono_ae hm.2 hn.2 ?_, integral_mono_ae hn.2 hfg ?_,
    integral_mono_ae hfg hn.1 ?_, integral_mono_ae hn.1 hm.1 ?_⟩
  · filter_upwards [hf_pos, hg_pos, hpt] with x fx gx h; nlinarith [h.1, (iterCB_pos α fx gx m).2]
  · filter_upwards [hf_pos, hg_pos, hpt] with x fx gx h
    nlinarith [h.2.1, (iterCB_pos α fx gx n).2, Real.sq_sqrt (mul_pos fx gx).le]
  · filter_upwards [hf_pos, hg_pos, hpt] with x fx gx h
    nlinarith [h.2.2.1, Real.sqrt_nonneg (f x * g x), Real.sq_sqrt (mul_pos fx gx).le]
  · filter_upwards [hf_pos, hg_pos, hpt] with x fx gx h
    nlinarith [h.2.2.2, (iterCB_pos α fx gx n).1]

/-- Unconditional two-sided monotone refinement chain `L_{n-1} ≤ L_n ≤ S ≤ G_n ≤ G_{n-1}` for all
`n ≥ 2` and positive square-integrable `f, g`. -/
theorem iterCB_LG_chain {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : ℝ} (hα : 0 < α) {f g : Ω → ℝ}
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ)
    {n : ℕ} (hn : 2 ≤ n) :
    iterCBL μ α f g (n - 1) ≤ iterCBL μ α f g n ∧ iterCBL μ α f g n ≤ ∫ x, f x * g x ∂μ ∧
    ∫ x, f x * g x ∂μ ≤ iterCBG μ α f g n ∧ iterCBG μ α f g n ≤ iterCBG μ α f g (n - 1) := by
  refine iterCB_LG_step hα hf_pos hg_pos hf2 hg2 ?_
  filter_upwards [hf_pos, hg_pos] with x hfx hgx
  have h := iterCB_mono_pointwise hα hfx hgx (show 1 ≤ n - 1 by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h

/-- Two-sided monotone refinement chain `L_{n-1} ≤ L_n ≤ S ≤ G_n ≤ G_{n-1}` for all `n ≥ 1`
(including `n = 1`) when `g ≤ f` almost everywhere. -/
theorem iterCB_LG_chain_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : ℝ} (hα : 0 < α) {f g : Ω → ℝ}
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x) (hle : ∀ᵐ x ∂μ, g x ≤ f x)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ)
    {n : ℕ} (hn : 1 ≤ n) :
    iterCBL μ α f g (n - 1) ≤ iterCBL μ α f g n ∧ iterCBL μ α f g n ≤ ∫ x, f x * g x ∂μ ∧
    ∫ x, f x * g x ∂μ ≤ iterCBG μ α f g n ∧ iterCBG μ α f g n ≤ iterCBG μ α f g (n - 1) := by
  by_cases hn2 : 2 ≤ n
  · exact iterCB_LG_chain hα hf_pos hg_pos hf2 hg2 hn2
  · obtain rfl : n = 1 := by omega
    refine iterCB_LG_step hα hf_pos hg_pos hf2 hg2 ?_
    filter_upwards [hf_pos, hg_pos, hle] with x hfx hgx hgf
    exact iterCB_mono_pointwise_zero hα hfx hgx hgf

/-- Convergence of the lower iterates: `L_n → ∫ f * g`. -/
theorem tendsto_iterCB_L {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : ℝ} (hα : 0 < α) {f g : Ω → ℝ}
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ) :
    Tendsto (iterCBL μ α f g) atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ f x ^ 2 + g x ^ 2)
    (fun n ↦ (iterCB_aestronglyMeasurable hα.ne' hf_pos hg_pos
      (aestronglyMeasurable_of_sq hf_pos hf2)
      (aestronglyMeasurable_of_sq hg_pos hg2) n).2.pow 2) (hf2.add hg2)
    (fun n ↦ by filter_upwards [hf_pos, hg_pos] with x hfx hgx
                exact (iterCB_norm_sq_le α hfx hgx n).2) ?_
  filter_upwards [hf_pos, hg_pos] with x hfx hgx
  have hpair := (hasIterativeMean_def ..).mp (hasIterativeMean_powerMean_pair hα hfx hgx)
  simpa [iterCBV_def, iterCBSeq_def, Real.sq_sqrt (mul_pos hfx hgx).le] using hpair.2.pow 2

/-- Convergence of the upper iterates: `G_n → ∫ f * g`. -/
theorem tendsto_iterCB_G {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : ℝ} (hα : 0 < α) {f g : Ω → ℝ}
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ) :
    Tendsto (iterCBG μ α f g) atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ f x ^ 2 + g x ^ 2)
    (fun n ↦ (iterCB_aestronglyMeasurable hα.ne' hf_pos hg_pos
      (aestronglyMeasurable_of_sq hf_pos hf2)
      (aestronglyMeasurable_of_sq hg_pos hg2) n).1.pow 2) (hf2.add hg2)
    (fun n ↦ by filter_upwards [hf_pos, hg_pos] with x hfx hgx
                exact (iterCB_norm_sq_le α hfx hgx n).1) ?_
  filter_upwards [hf_pos, hg_pos] with x hfx hgx
  have hpair := (hasIterativeMean_def ..).mp (hasIterativeMean_powerMean_pair hα hfx hgx)
  simpa [iterCBU_def, iterCBSeq_def, Real.sq_sqrt (mul_pos hfx hgx).le] using hpair.1.pow 2

/-- Convergence of the iterative product functionals: `A_n = L_n G_n → (∫ f * g)^2`. -/
theorem tendsto_iterCB_A {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : ℝ} (hα : 0 < α) {f g : Ω → ℝ}
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ) :
    Tendsto (iterCBA μ α f g) atTop (𝓝 ((∫ x, f x * g x ∂μ) ^ 2)) := by
  rw [sq]; exact (tendsto_iterCB_L hα hf_pos hg_pos hf2 hg2).mul
    (tendsto_iterCB_G hα hf_pos hg_pos hf2 hg2)

/-- Interval-integral specialization of the iterative product-functional chain on `[a, b]`. -/
theorem iterCBInterval_A_chain {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf_pos : ∀ᵐ x ∂(volume.restrict (Ioc a b)), 0 < f x)
    (hg_pos : ∀ᵐ x ∂(volume.restrict (Ioc a b)), 0 < g x)
    (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b)
    (hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b) {n : ℕ} (hn : 1 ≤ n) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ iterCBIntervalA α f g a b n ∧
    iterCBIntervalA α f g a b n ≤ iterCBIntervalA α f g a b (n - 1) ∧
    iterCBIntervalA α f g a b (n - 1) ≤ (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  simp only [iterCBIntervalA_eq_iterCBA hab, intervalIntegral.integral_of_le hab]
  exact iterCB_A_chain hα hf_pos hg_pos
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf2)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg2) hn

/-- Interval-integral specialization of the two-sided chain on `[a, b]` for `n ≥ 2`. -/
theorem iterCBInterval_LG_chain {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf_pos : ∀ᵐ x ∂(volume.restrict (Ioc a b)), 0 < f x)
    (hg_pos : ∀ᵐ x ∂(volume.restrict (Ioc a b)), 0 < g x)
    (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b)
    (hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b) {n : ℕ} (hn : 2 ≤ n) :
    iterCBIntervalL α f g a b (n - 1) ≤ iterCBIntervalL α f g a b n ∧
    iterCBIntervalL α f g a b n ≤ ∫ x in a..b, f x * g x ∧
    ∫ x in a..b, f x * g x ≤ iterCBIntervalG α f g a b n ∧
    iterCBIntervalG α f g a b n ≤ iterCBIntervalG α f g a b (n - 1) := by
  simp only [iterCBIntervalL_eq_iterCBL hab, iterCBIntervalG_eq_iterCBG hab,
    intervalIntegral.integral_of_le hab]
  exact iterCB_LG_chain hα hf_pos hg_pos
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf2)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg2) hn

/-- Interval-integral specialization of the two-sided chain on `[a, b]` for all `n ≥ 1` when
`g ≤ f` a.e. on `(a, b]`. -/
theorem iterCBInterval_LG_chain_of_le {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf_pos : ∀ᵐ x ∂(volume.restrict (Ioc a b)), 0 < f x)
    (hg_pos : ∀ᵐ x ∂(volume.restrict (Ioc a b)), 0 < g x)
    (hle : ∀ᵐ x ∂(volume.restrict (Ioc a b)), g x ≤ f x)
    (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b)
    (hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b) {n : ℕ} (hn : 1 ≤ n) :
    iterCBIntervalL α f g a b (n - 1) ≤ iterCBIntervalL α f g a b n ∧
    iterCBIntervalL α f g a b n ≤ ∫ x in a..b, f x * g x ∧
    ∫ x in a..b, f x * g x ≤ iterCBIntervalG α f g a b n ∧
    iterCBIntervalG α f g a b n ≤ iterCBIntervalG α f g a b (n - 1) := by
  simp only [iterCBIntervalL_eq_iterCBL hab, iterCBIntervalG_eq_iterCBG hab,
    intervalIntegral.integral_of_le hab]
  exact iterCB_LG_chain_of_le hα hf_pos hg_pos hle
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf2)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg2) hn

/-- Interval-integral specialization of the convergence `A_n → (∫ f * g)^2` on `[a, b]`. -/
theorem tendsto_iterCBInterval_A {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf_pos : ∀ᵐ x ∂(volume.restrict (Ioc a b)), 0 < f x)
    (hg_pos : ∀ᵐ x ∂(volume.restrict (Ioc a b)), 0 < g x)
    (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b)
    (hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b) :
    Tendsto (iterCBIntervalA α f g a b) atTop (𝓝 ((∫ x in a..b, f x * g x) ^ 2)) := by
  rw [show iterCBIntervalA α f g a b = iterCBA (volume.restrict (Ioc a b)) α f g from
    funext (iterCBIntervalA_eq_iterCBA hab α f g), intervalIntegral.integral_of_le hab]
  exact tendsto_iterCB_A hα hf_pos hg_pos
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf2)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg2)

/-- Continuous-function specialization of `iterCBInterval_A_chain` on `[a, b]`. -/
theorem iterCBInterval_A_chain_of_continuousOn {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf_pos : ∀ x ∈ Icc a b, 0 < f x) (hg_pos : ∀ x ∈ Icc a b, 0 < g x)
    {n : ℕ} (hn : 1 ≤ n) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ iterCBIntervalA α f g a b n ∧
    iterCBIntervalA α f g a b n ≤ iterCBIntervalA α f g a b (n - 1) ∧
    iterCBIntervalA α f g a b (n - 1) ≤ (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) :=
  iterCBInterval_A_chain hα hab
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hf_pos x (Ioc_subset_Icc_self hx))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hg_pos x (Ioc_subset_Icc_self hx))
    ((hf.pow 2).intervalIntegrable_of_Icc hab)
    ((hg.pow 2).intervalIntegrable_of_Icc hab) hn

/-- Continuous-function specialization of `iterCBInterval_LG_chain` on `[a, b]` for `n ≥ 2`. -/
theorem iterCBInterval_LG_chain_of_continuousOn {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf_pos : ∀ x ∈ Icc a b, 0 < f x) (hg_pos : ∀ x ∈ Icc a b, 0 < g x)
    {n : ℕ} (hn : 2 ≤ n) :
    iterCBIntervalL α f g a b (n - 1) ≤ iterCBIntervalL α f g a b n ∧
    iterCBIntervalL α f g a b n ≤ ∫ x in a..b, f x * g x ∧
    ∫ x in a..b, f x * g x ≤ iterCBIntervalG α f g a b n ∧
    iterCBIntervalG α f g a b n ≤ iterCBIntervalG α f g a b (n - 1) :=
  iterCBInterval_LG_chain hα hab
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hf_pos x (Ioc_subset_Icc_self hx))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hg_pos x (Ioc_subset_Icc_self hx))
    ((hf.pow 2).intervalIntegrable_of_Icc hab)
    ((hg.pow 2).intervalIntegrable_of_Icc hab) hn

/-- Continuous-function specialization of `iterCBInterval_LG_chain_of_le` on `[a, b]` for all
`n ≥ 1` when `g ≤ f` on `[a, b]`. -/
theorem iterCBInterval_LG_chain_of_le_of_continuousOn {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf_pos : ∀ x ∈ Icc a b, 0 < f x) (hg_pos : ∀ x ∈ Icc a b, 0 < g x)
    (hle : ∀ x ∈ Icc a b, g x ≤ f x) {n : ℕ} (hn : 1 ≤ n) :
    iterCBIntervalL α f g a b (n - 1) ≤ iterCBIntervalL α f g a b n ∧
    iterCBIntervalL α f g a b n ≤ ∫ x in a..b, f x * g x ∧
    ∫ x in a..b, f x * g x ≤ iterCBIntervalG α f g a b n ∧
    iterCBIntervalG α f g a b n ≤ iterCBIntervalG α f g a b (n - 1) :=
  iterCBInterval_LG_chain_of_le hα hab
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hf_pos x (Ioc_subset_Icc_self hx))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hg_pos x (Ioc_subset_Icc_self hx))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hle x (Ioc_subset_Icc_self hx))
    ((hf.pow 2).intervalIntegrable_of_Icc hab)
    ((hg.pow 2).intervalIntegrable_of_Icc hab) hn

/-- Continuous-function specialization of `tendsto_iterCBInterval_A` on `[a, b]`. -/
theorem tendsto_iterCBInterval_A_of_continuousOn {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf_pos : ∀ x ∈ Icc a b, 0 < f x) (hg_pos : ∀ x ∈ Icc a b, 0 < g x) :
    Tendsto (iterCBIntervalA α f g a b) atTop (𝓝 ((∫ x in a..b, f x * g x) ^ 2)) :=
  tendsto_iterCBInterval_A hα hab
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hf_pos x (Ioc_subset_Icc_self hx))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hg_pos x (Ioc_subset_Icc_self hx))
    ((hf.pow 2).intervalIntegrable_of_Icc hab)
    ((hg.pow 2).intervalIntegrable_of_Icc hab)

/-- Counterexample showing that `L_0 ≤ L_1 ≤ S ≤ G_1 ≤ G_0` fails without `g ≤ f`: for
`a = 0, b = 1, α = 2, f ≡ 1, g ≡ 2`, we have `L_0 = 4 > S = 2 > G_0 = 1`. -/
theorem iterCB_LG_n1_counterexample :
    iterCBIntervalL 2 (fun _ ↦ 1) (fun _ ↦ 2) 0 1 0 = 4 ∧
    (∫ _x in (0 : ℝ)..1, (1 : ℝ) * 2) = 2 ∧
    iterCBIntervalG 2 (fun _ ↦ 1) (fun _ ↦ 2) 0 1 0 = 1 ∧
    ¬ (iterCBIntervalL 2 (fun _ ↦ 1) (fun _ ↦ 2) 0 1 0 ≤
        iterCBIntervalL 2 (fun _ ↦ 1) (fun _ ↦ 2) 0 1 1 ∧
       iterCBIntervalL 2 (fun _ ↦ 1) (fun _ ↦ 2) 0 1 1 ≤ ∫ _x in (0 : ℝ)..1, (1 : ℝ) * 2 ∧
       (∫ _x in (0 : ℝ)..1, (1 : ℝ) * 2) ≤ iterCBIntervalG 2 (fun _ ↦ 1) (fun _ ↦ 2) 0 1 1 ∧
       iterCBIntervalG 2 (fun _ ↦ 1) (fun _ ↦ 2) 0 1 1 ≤
        iterCBIntervalG 2 (fun _ ↦ 1) (fun _ ↦ 2) 0 1 0) := by
  have hL0 : iterCBIntervalL 2 (fun _ ↦ 1) (fun _ ↦ 2) 0 1 0 = 4 := by
    rw [iterCBIntervalL_def]; simp [intervalIntegral.integral_const]; norm_num
  have hS : (∫ _x in (0 : ℝ)..1, (1 : ℝ) * 2) = 2 := by simp [intervalIntegral.integral_const]
  have hG0 : iterCBIntervalG 2 (fun _ ↦ 1) (fun _ ↦ 2) 0 1 0 = 1 := by
    rw [iterCBIntervalG_def]; simp [intervalIntegral.integral_const]
  exact ⟨hL0, hS, hG0, fun h ↦ by linarith [h.1, h.2.1, hL0, hS]⟩

end IterativeCB

end Papers.arxiv_2203_14344
