module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George A. Anastassiou, "Algebraic function based Banach space valued ordinary and fractional
neural network approximations", arXiv:2202.07425 (v1), https://arxiv.org/abs/2202.07425.
Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2202_07425.FractionalPrelims

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Interval Neural Network Operators and Continuous Approximation Rates

Formalizes the interval-supported Banach-space-valued neural network operators $A_n^*$ and $A_n$
(Definition 8, eqs. –), their representation as one-hidden-layer
feed-forward neural networks `oneHiddenLayerNet` on `EuclideanSpace ℝ (Fin 1)`, continuity,
linearity, positivity, and the uniform and pointwise continuous approximation rates of Theorems 11
and 12 of George A. Anastassiou, *"Algebraic function based
Banach space valued ordinary and fractional neural network approximations"* (`arXiv:2202.07425v1`).

## Main declarations

- `Papers.arxiv_2202_07425.intervalNeuralNetNum`,
  `Papers.arxiv_2202_07425.intervalNeuralNetDenom`,
  `Papers.arxiv_2202_07425.intervalNeuralNet`
- `Papers.arxiv_2202_07425.intervalNeuralNetNum_eq_oneHiddenLayerNet`,
  `Papers.arxiv_2202_07425.intervalNeuralNet_eq_oneHiddenLayerNet`
- `Papers.arxiv_2202_07425.continuousOn_intervalNeuralNet`,
  `Papers.arxiv_2202_07425.intervalNeuralNet_const`,
  `Papers.arxiv_2202_07425.intervalNeuralNet_nonneg`,
  `Papers.arxiv_2202_07425.abs_intervalNeuralNet_le`
- `Papers.arxiv_2202_07425.intervalNeuralNet_sub_eq`,
  `Papers.arxiv_2202_07425.norm_intervalNeuralNet_sub_le`
- `Papers.arxiv_2202_07425.norm_intervalNeuralNet_sub_le_rate`,
  `Papers.arxiv_2202_07425.supNormOn_intervalNeuralNet_sub_le_rate`,
  `Papers.arxiv_2202_07425.tendsto_intervalNeuralNet`,
  `Papers.arxiv_2202_07425.tendsto_supNormOn_intervalNeuralNet_sub`
- `Papers.arxiv_2202_07425.norm_quasiInterpNet_sub_le_rate`,
  `Papers.arxiv_2202_07425.supNormReal_quasiInterpNet_sub_le_rate`,
  `Papers.arxiv_2202_07425.tendsto_quasiInterpNet`,
  `Papers.arxiv_2202_07425.tendsto_supNormReal_quasiInterpNet_sub`

## Source correspondence

- Definition 8 (, eqs. –):
  `intervalNeuralNetNum`, `intervalNeuralNetDenom`, `intervalNeuralNet`,
  `intervalNeuralNet_sub_eq`, `norm_intervalNeuralNet_sub_le`
- Theorem 11 (, eqs. –):
  `norm_intervalNeuralNet_sub_le_rate`, `supNormOn_intervalNeuralNet_sub_le_rate`,
  `tendsto_intervalNeuralNet`, `tendsto_supNormOn_intervalNeuralNet_sub`
- Theorem 12 (, eqs. –):
  `norm_quasiInterpNet_sub_le_rate`, `supNormReal_quasiInterpNet_sub_le_rate`,
  `tendsto_quasiInterpNet`, `tendsto_supNormReal_quasiInterpNet_sub`

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2202_07425

/-! ### Interval Neural Network Operators $A_n^*$ and $A_n$ -/

section IntervalOperators

/-- Unnormalized interval neural network operator
$A_n^*(f, x) = \sum_{k = \lceil na \rceil}^{\lfloor nb \rfloor} f(k/n) \Phi_m(nx - k)$. -/
noncomputable def intervalNeuralNetNum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (m n : ℕ) (a b : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
    algebraicActivation m ((n : ℝ) * x - k) • f ((k : ℝ) / n)

/-- Definitional equation for `intervalNeuralNetNum`. -/
lemma intervalNeuralNetNum_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (m n : ℕ) (a b : ℝ) (f : ℝ → E) (x : ℝ) :
    intervalNeuralNetNum m n a b f x =
      ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
        algebraicActivation m ((n : ℝ) * x - k) • f ((k : ℝ) / n) := by
  unfold intervalNeuralNetNum
  rfl

/-- Partition denominator
$\sum_{k = \lceil na \rceil}^{\lfloor nb \rfloor} \Phi_m(nx - k)$ of $A_n$. -/
noncomputable def intervalNeuralNetDenom (m n : ℕ) (a b x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
    algebraicActivation m ((n : ℝ) * x - k)

/-- Definitional equation for `intervalNeuralNetDenom`. -/
lemma intervalNeuralNetDenom_def (m n : ℕ) (a b x : ℝ) :
    intervalNeuralNetDenom m n a b x =
      ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
        algebraicActivation m ((n : ℝ) * x - k) := by
  unfold intervalNeuralNetDenom
  rfl

/-- Normalized interval-supported Banach-space-valued neural network operator
$A_n(f, x) =
  \frac{A_n^*(f, x)}{\sum_{k = \lceil na \rceil}^{\lfloor nb \rfloor} \Phi_m(nx - k)}$. -/
noncomputable def intervalNeuralNet {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (m n : ℕ) (a b : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  (intervalNeuralNetDenom m n a b x)⁻¹ • intervalNeuralNetNum m n a b f x

/-- Definitional equation for `intervalNeuralNet`. -/
lemma intervalNeuralNet_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (m n : ℕ) (a b : ℝ) (f : ℝ → E) (x : ℝ) :
    intervalNeuralNet m n a b f x =
      (intervalNeuralNetDenom m n a b x)⁻¹ • intervalNeuralNetNum m n a b f x := by
  unfold intervalNeuralNet
  rfl

/-- Real-valued division form of `intervalNeuralNet`. -/
lemma intervalNeuralNet_eq_div (m n : ℕ) (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    intervalNeuralNet m n a b f x =
      intervalNeuralNetNum m n a b f x / intervalNeuralNetDenom m n a b x := by
  rw [intervalNeuralNet_def, smul_eq_mul, inv_mul_eq_div]

/-- Representation of `intervalNeuralNetNum` as a one-hidden-layer feed-forward neural network
`oneHiddenLayerNet` on `EuclideanSpace ℝ (Fin 1)` when $\lceil na \rceil \le \lfloor nb \rfloor$. -/
theorem intervalNeuralNetNum_eq_oneHiddenLayerNet {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (m n : ℕ) {a b : ℝ} (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b))
    (f : ℝ → E) (x : EuclideanSpace ℝ (Fin 1)) :
    let K : ℕ := (Int.floor ((n : ℝ) * b) - Int.ceil ((n : ℝ) * a)).toNat
    let kOf : Fin (K + 1) → ℤ := fun j ↦ Int.ceil ((n : ℝ) * a) + (j : ℕ)
    let w : Fin (K + 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ (n : ℝ))
    let bias : Fin (K + 1) → ℝ := fun j ↦ -(kOf j : ℝ)
    let coeff : Fin (K + 1) → E := fun j ↦ f ((kOf j : ℝ) / n)
    oneHiddenLayerNet K coeff w bias (algebraicActivation m) x =
      intervalNeuralNetNum m n a b f (x 0) := by
  intro K kOf w bias coeff
  rw [oneHiddenLayerNet_def, intervalNeuralNetNum_def]
  refine Finset.sum_bij (fun j _ ↦ kOf j)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨by dsimp [kOf]; omega, by dsimp [kOf, K]; omega⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by dsimp [kOf] at h; omega))
    (fun k hk ↦ ?_)
    (fun j _ ↦ ?_)
  · rw [Finset.mem_Icc] at hk
    refine ⟨⟨(k - Int.ceil ((n : ℝ) * a)).toNat, by dsimp [K]; omega⟩,
      Finset.mem_univ _, ?_⟩
    dsimp [kOf]
    omega
  · have hinn : inner ℝ (w j) x = (n : ℝ) * x 0 := by
      dsimp [w]
      simp [PiLp.inner_apply, mul_comm]
    dsimp [bias, coeff]
    rw [hinn, sub_eq_add_neg]

/-- Representation of `intervalNeuralNet` as a one-hidden-layer feed-forward neural network
`oneHiddenLayerNet` on `EuclideanSpace ℝ (Fin 1)` when $\lceil na \rceil \le \lfloor nb \rfloor$. -/
theorem intervalNeuralNet_eq_oneHiddenLayerNet {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (m n : ℕ) {a b : ℝ} (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b))
    (f : ℝ → E) (x : EuclideanSpace ℝ (Fin 1)) :
    let K : ℕ := (Int.floor ((n : ℝ) * b) - Int.ceil ((n : ℝ) * a)).toNat
    let kOf : Fin (K + 1) → ℤ := fun j ↦ Int.ceil ((n : ℝ) * a) + (j : ℕ)
    let w : Fin (K + 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ (n : ℝ))
    let bias : Fin (K + 1) → ℝ := fun j ↦ -(kOf j : ℝ)
    let coeff : Fin (K + 1) → E := fun j ↦
      (intervalNeuralNetDenom m n a b (x 0))⁻¹ • f ((kOf j : ℝ) / n)
    oneHiddenLayerNet K coeff w bias (algebraicActivation m) x =
      intervalNeuralNet m n a b f (x 0) := by
  intro K kOf w bias coeff
  rw [intervalNeuralNet_def, ← intervalNeuralNetNum_eq_oneHiddenLayerNet m n hceil f x,
    oneHiddenLayerNet_def, oneHiddenLayerNet_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [coeff, kOf, w, bias]
  rw [smul_comm]

/-- Continuity of $x \mapsto A_n^*(f, x)$ on $\mathbb{R}$ for $m \ge 1$. -/
@[fun_prop] theorem continuous_intervalNeuralNetNum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (a b : ℝ) (f : ℝ → E) :
    Continuous (intervalNeuralNetNum m n a b f) := by
  change Continuous fun x ↦
    ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
      algebraicActivation m ((n : ℝ) * x - k) • f ((k : ℝ) / n)
  fun_prop

/-- Continuity of the denominator $x \mapsto \sum_{k = \lceil na \rceil}^{\lfloor nb \rfloor}
\Phi_m(nx - k)$ on $\mathbb{R}$ for $m \ge 1$. -/
@[fun_prop] theorem continuous_intervalNeuralNetDenom {m : ℕ} (hm : 1 ≤ m)
    (n : ℕ) (a b : ℝ) :
    Continuous (intervalNeuralNetDenom m n a b) := by
  change Continuous fun x ↦
    ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
      algebraicActivation m ((n : ℝ) * x - k)
  fun_prop

/-- Continuity of $x \mapsto A_n(f, x)$ on $[a, b]$ for $m \ge 1$ and
$\lceil na \rceil \le \lfloor nb \rfloor$. -/
theorem continuousOn_intervalNeuralNet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {a b : ℝ}
    (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b)) (f : ℝ → E) :
    ContinuousOn (intervalNeuralNet m n a b f) (Icc a b) := by
  change ContinuousOn
    (fun x ↦ (intervalNeuralNetDenom m n a b x)⁻¹ • intervalNeuralNetNum m n a b f x) (Icc a b)
  refine ContinuousOn.smul ?_ (continuous_intervalNeuralNetNum hm n a b f).continuousOn
  exact (continuous_intervalNeuralNetDenom hm n a b).continuousOn.inv₀ fun x hx ↦
    (sum_algebraicActivation_pos hm n hceil hx).ne'

theorem intervalNeuralNetNum_add {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (m n : ℕ) (a b : ℝ) (f g : ℝ → E) (x : ℝ) :
    intervalNeuralNetNum m n a b (f + g) x =
      intervalNeuralNetNum m n a b f x + intervalNeuralNetNum m n a b g x := by
  simp only [intervalNeuralNetNum_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem intervalNeuralNetNum_smul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (m n : ℕ) (a b c : ℝ) (f : ℝ → E) (x : ℝ) :
    intervalNeuralNetNum m n a b (c • f) x = c • intervalNeuralNetNum m n a b f x := by
  simp only [intervalNeuralNetNum_def, Pi.smul_apply, smul_comm _ c, Finset.smul_sum]

theorem intervalNeuralNet_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    (m n : ℕ) (a b : ℝ) (f g : ℝ → E) (x : ℝ) :
    intervalNeuralNet m n a b (f + g) x =
      intervalNeuralNet m n a b f x + intervalNeuralNet m n a b g x := by
  simp only [intervalNeuralNet_def, intervalNeuralNetNum_add, smul_add]

theorem intervalNeuralNet_smul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (m n : ℕ) (a b c : ℝ) (f : ℝ → E) (x : ℝ) :
    intervalNeuralNet m n a b (c • f) x = c • intervalNeuralNet m n a b f x := by
  rw [intervalNeuralNet_def, intervalNeuralNetNum_smul, smul_comm, ← intervalNeuralNet_def]

theorem intervalNeuralNet_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (m n : ℕ) (a b : ℝ) (f g : ℝ → E) (x : ℝ) :
    intervalNeuralNet m n a b (f - g) x =
      intervalNeuralNet m n a b f x - intervalNeuralNet m n a b g x := by
  rw [sub_eq_add_neg, intervalNeuralNet_add, ← neg_one_smul ℝ g,
    intervalNeuralNet_smul, neg_one_smul, ← sub_eq_add_neg]

/-- Constant reproduction $A_n(c, x) = c$ on $[a, b]$ when $m \ge 1$ and
$\lceil na \rceil \le \lfloor nb \rfloor$. -/
theorem intervalNeuralNet_const {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {a b : ℝ}
    (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b))
    (c : E) {x : ℝ} (hx : x ∈ Icc a b) :
    intervalNeuralNet m n a b (fun _ ↦ c) x = c := by
  have hpos : 0 < intervalNeuralNetDenom m n a b x :=
    sum_algebraicActivation_pos hm n hceil hx
  rw [intervalNeuralNet_def, intervalNeuralNetNum_def, ← Finset.sum_smul,
    ← intervalNeuralNetDenom_def, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- Positivity of $A_n$ on real-valued functions: if $f(k/n) \ge 0$ on the lattice nodes, then
$A_n(f, x) \ge 0$. -/
theorem intervalNeuralNet_nonneg {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (a b : ℝ)
    {f : ℝ → ℝ} (hf : ∀ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
      0 ≤ f ((k : ℝ) / n)) (x : ℝ) :
    0 ≤ intervalNeuralNet m n a b f x := by
  rw [intervalNeuralNet_eq_div, intervalNeuralNetNum_def, intervalNeuralNetDenom_def]
  refine div_nonneg (Finset.sum_nonneg fun k hk ↦ ?_)
    (Finset.sum_nonneg fun k _ ↦ algebraicActivation_nonneg hm _)
  rw [smul_eq_mul]
  exact mul_nonneg (algebraicActivation_nonneg hm _) (hf k hk)

/-- Monotonicity of $A_n$ on real-valued functions. -/
theorem intervalNeuralNet_mono {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (a b : ℝ)
    {f g : ℝ → ℝ} (hfg : ∀ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
      f ((k : ℝ) / n) ≤ g ((k : ℝ) / n)) (x : ℝ) :
    intervalNeuralNet m n a b f x ≤ intervalNeuralNet m n a b g x := by
  have hdiff : 0 ≤ intervalNeuralNet m n a b (g - f) x :=
    intervalNeuralNet_nonneg hm n a b (f := g - f)
      (fun k hk ↦ sub_nonneg.mpr (hfg k hk)) x
  rw [intervalNeuralNet_sub] at hdiff
  linarith

/-- Triangle inequality $|A_n(f, x)| \le A_n(|f|, x)$ for real-valued functions. -/
theorem abs_intervalNeuralNet_le {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (a b : ℝ)
    (f : ℝ → ℝ) (x : ℝ) :
    |intervalNeuralNet m n a b f x| ≤ intervalNeuralNet m n a b (fun t ↦ |f t|) x := by
  rw [abs_le]
  constructor
  · have h := intervalNeuralNet_mono hm n a b (f := fun t ↦ -|f t|) (g := f)
      (fun k _ ↦ neg_abs_le _) x
    have hneg : intervalNeuralNet m n a b (fun t ↦ -|f t|) x =
        -intervalNeuralNet m n a b (fun t ↦ |f t|) x := by
      have hsm := intervalNeuralNet_smul m n a b (-1) (fun t ↦ |f t|) x
      rw [neg_one_smul, neg_one_smul] at hsm
      exact hsm
    linarith
  · exact intervalNeuralNet_mono hm n a b (fun k _ ↦ le_abs_self _) x

/-- Pointwise approximation defect identity: for $m \ge 1$,
$\lceil na \rceil \le \lfloor nb \rfloor$, and $x \in [a, b]$,
$A_n(f, x) - f(x) = (\sum_{k = \lceil na \rceil}^{\lfloor nb \rfloor} \Phi_m(nx - k))^{-1}
\sum_{k = \lceil na \rceil}^{\lfloor nb \rfloor} \Phi_m(nx - k) \cdot (f(k/n) - f(x))$. -/
theorem intervalNeuralNet_sub_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {a b : ℝ}
    (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b))
    (f : ℝ → E) {x : ℝ} (hx : x ∈ Icc a b) :
    intervalNeuralNet m n a b f x - f x =
      (intervalNeuralNetDenom m n a b x)⁻¹ •
        ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
          algebraicActivation m ((n : ℝ) * x - k) • (f ((k : ℝ) / n) - f x) := by
  have hpos : 0 < intervalNeuralNetDenom m n a b x :=
    sum_algebraicActivation_pos hm n hceil hx
  have hfx : f x = (intervalNeuralNetDenom m n a b x)⁻¹ •
      (intervalNeuralNetDenom m n a b x • f x) := by
    rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  rw [intervalNeuralNet_def, intervalNeuralNetNum_def]
  conv_lhs => rhs; rw [hfx]
  rw [← smul_sub, intervalNeuralNetDenom_def, Finset.sum_smul, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_sub]

/-- Norm defect inequality: for $m \ge 1$,
$\lceil na \rceil \le \lfloor nb \rfloor$, and $x \in [a, b]$,
$\|A_n(f, x) - f(x)\| \le 2 (1 + 4^m)^{1/(2m)}
\Vert \sum_{k = \lceil na \rceil}^{\lfloor nb \rfloor} \Phi_m(nx - k) (f(k/n) - f(x)) \Vert$. -/
theorem norm_intervalNeuralNet_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {a b : ℝ}
    (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b))
    (f : ℝ → E) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖intervalNeuralNet m n a b f x - f x‖ ≤
      2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
        ‖∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
          algebraicActivation m ((n : ℝ) * x - k) • (f ((k : ℝ) / n) - f x)‖ := by
  have hpos : 0 < intervalNeuralNetDenom m n a b x :=
    sum_algebraicActivation_pos hm n hceil hx
  rw [intervalNeuralNet_sub_eq hm n hceil f hx, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_eq_one_div]
  have hinv := inv_sum_algebraicActivation_lt hm n hceil hx
  rw [← intervalNeuralNetDenom_def] at hinv
  exact mul_le_mul_of_nonneg_right hinv.le (norm_nonneg _)

end IntervalOperators

/-! ### Shell and Tail Estimation Helpers and Theorems 11 and 12 -/

section ContinuousApproximation

/-- From $\alpha < 1$ and $n^{1 - \alpha} > 2$, we obtain $2 \le n$ (in particular $n \ge 1$). -/
theorem nat_pos_of_two_lt_rpow {n : ℕ} {α : ℝ} (hα1 : α < 1)
    (hn : (2 : ℝ) < (n : ℝ) ^ (1 - α)) : 2 ≤ n := by
  by_contra! hlt
  have h1 : n ≤ 1 := Nat.lt_succ_iff.mp hlt
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl
  · rw [Nat.cast_zero, Real.zero_rpow (sub_ne_zero.mpr hα1.ne')] at hn
    norm_num at hn
  · rw [Nat.cast_one, Real.one_rpow] at hn
    norm_num at hn

private lemma rpow_two_mul_le_four_mul {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 2 < r) :
    1 / (2 * (m : ℝ) * (2 * r - 2) ^ (2 * m)) ≤
      (1 / 4 : ℝ) * (1 / (2 * (m : ℝ) * (r - 2) ^ (2 * m))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hr2 : 0 < r - 2 := sub_pos.mpr hr
  have h1 : 2 * (r - 2) ≤ 2 * r - 2 := by linarith
  have hpow1 : (2 * (r - 2)) ^ (2 * m) ≤ (2 * r - 2) ^ (2 * m) :=
    pow_le_pow_left₀ (by positivity) h1 (2 * m)
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
    calc (4 : ℝ) = 4 ^ 1 := (pow_one 4).symm
      _ ≤ 4 ^ m := pow_le_pow_right₀ (by norm_num) hm
      _ = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
  have hden : 4 * (2 * (m : ℝ) * (r - 2) ^ (2 * m)) ≤
      2 * (m : ℝ) * (2 * r - 2) ^ (2 * m) := by
    calc 4 * (2 * (m : ℝ) * (r - 2) ^ (2 * m))
        ≤ (2 : ℝ) ^ (2 * m) * (2 * (m : ℝ) * (r - 2) ^ (2 * m)) := by gcongr
      _ = 2 * (m : ℝ) * (2 * (r - 2)) ^ (2 * m) := by rw [mul_pow]; ring
      _ ≤ 2 * (m : ℝ) * (2 * r - 2) ^ (2 * m) := by gcongr
  rw [one_div_mul_one_div]
  exact one_div_le_one_div_of_le (by positivity) hden

private lemma sum_mul_activation_shell_le {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 2 < r)
    (y : ℝ) (S : Finset ℤ) (g : ℤ → ℝ)
    {ω M : ℝ} (hω_nn : 0 ≤ ω) (hM_nn : 0 ≤ M)
    (hg0 : ∀ k ∈ S, |y - (k : ℝ)| ≤ r → g k ≤ ω)
    (hg1 : ∀ k ∈ S, r < |y - (k : ℝ)| → |y - (k : ℝ)| ≤ 2 * r → g k ≤ 2 * ω)
    (hg2 : ∀ k ∈ S, r < |y - (k : ℝ)| → g k ≤ 2 * M) :
    ∑ k ∈ S, algebraicActivation m (y - k) * g k ≤
      ω + M / (2 * (m : ℝ) * (r - 2) ^ (2 * m)) := by
  let Q : ℝ := 1 / (2 * (m : ℝ) * (r - 2) ^ (2 * m))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hQ_nn : 0 ≤ Q := by dsimp [Q]; positivity
  let S0 : Finset ℤ := S.filter fun k ↦ |y - (k : ℝ)| ≤ r
  let S1 : Finset ℤ := S.filter fun k ↦ r < |y - (k : ℝ)| ∧ |y - (k : ℝ)| ≤ 2 * r
  let S2 : Finset ℤ := S.filter fun k ↦ 2 * r < |y - (k : ℝ)|
  let W0 : ℝ := ∑ k ∈ S0, algebraicActivation m (y - k)
  let T1 : ℝ := ∑ k ∈ S1, algebraicActivation m (y - k)
  let T2 : ℝ := ∑ k ∈ S2, algebraicActivation m (y - k)
  have hW0_nn : 0 ≤ W0 := Finset.sum_nonneg fun k _ ↦ algebraicActivation_nonneg hm _
  have hT1_nn : 0 ≤ T1 := Finset.sum_nonneg fun k _ ↦ algebraicActivation_nonneg hm _
  have hT2_nn : 0 ≤ T2 := Finset.sum_nonneg fun k _ ↦ algebraicActivation_nonneg hm _
  have hpart_tot : W0 + T1 + T2 = ∑ k ∈ S, algebraicActivation m (y - k) := by
    dsimp [W0, T1, T2, S0, S1, S2]
    simp_rw [Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases le_or_gt |y - (k : ℝ)| r with h1 | h1
    · have h2 : ¬ (2 * r < |y - (k : ℝ)|) := by linarith
      simp [h1, not_lt.mpr h1, h2]
    · rcases le_or_gt |y - (k : ℝ)| (2 * r) with h2 | h2
      · simp [not_le.mpr h1, h1, h2, not_lt.mpr h2]
      · simp [not_le.mpr h1, not_le.mpr h2, h2]
  have hsum_le_one : ∑ k ∈ S, algebraicActivation m (y - k) ≤ 1 :=
    (summable_algebraicActivation_sub hm y).sum_le_tsum S
      (fun k _ ↦ algebraicActivation_nonneg hm _) |>.trans_eq
      (tsum_algebraicActivation_sub hm y)
  have hW0_le : W0 ≤ 1 - (T1 + T2) := by linarith
  have hT12_le : T1 + T2 ≤ Q := by
    let fgt : ℤ → ℝ := fun k ↦ if r < |y - (k : ℝ)| then algebraicActivation m (y - k) else 0
    have hfgt_sum : Summable fgt :=
      (summable_algebraicActivation_sub hm y).of_nonneg_of_le
        (fun k ↦ by dsimp [fgt]; split_ifs <;> simp [algebraicActivation_nonneg hm])
        (fun k ↦ by dsimp [fgt]; split_ifs <;> simp [algebraicActivation_nonneg hm])
    have hsplit_12 : T1 + T2 = ∑ k ∈ S, fgt k := by
      dsimp [T1, T2, S1, S2, fgt]
      simp_rw [Finset.sum_filter]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases le_or_gt |y - (k : ℝ)| r with h1 | h1
      · have h2 : ¬ (2 * r < |y - (k : ℝ)|) := by linarith
        simp [not_lt.mpr h1, h2]
      · rcases le_or_gt |y - (k : ℝ)| (2 * r) with h2 | h2
        · simp [h1, h2, not_lt.mpr h2]
        · simp [h1, not_le.mpr h2, h2]
    rw [hsplit_12]
    have h1 := hfgt_sum.sum_le_tsum S fun k _ ↦ by
      dsimp [fgt]; split_ifs <;> simp [algebraicActivation_nonneg hm]
    exact h1.trans (tsum_algebraicActivation_tail_two_sided_gt_repaired hm hr y).le
  have hT2_le : T2 ≤ (1 / 4 : ℝ) * Q := by
    let fgt2 : ℤ → ℝ :=
      fun k ↦ if 2 * r < |y - (k : ℝ)| then algebraicActivation m (y - k) else 0
    have hfgt2_sum : Summable fgt2 :=
      (summable_algebraicActivation_sub hm y).of_nonneg_of_le
        (fun k ↦ by dsimp [fgt2]; split_ifs <;> simp [algebraicActivation_nonneg hm])
        (fun k ↦ by dsimp [fgt2]; split_ifs <;> simp [algebraicActivation_nonneg hm])
    have hsplit_2 : T2 = ∑ k ∈ S, fgt2 k := by
      dsimp [T2, S2, fgt2]
      rw [Finset.sum_filter]
    rw [hsplit_2]
    have h1 := hfgt2_sum.sum_le_tsum S fun k _ ↦ by
      dsimp [fgt2]; split_ifs <;> simp [algebraicActivation_nonneg hm]
    exact h1.trans
      ((tsum_algebraicActivation_tail_two_sided_gt_repaired hm (by linarith) y).le.trans
        (rpow_two_mul_le_four_mul hm hr))
  have hmain_split : ∑ k ∈ S, algebraicActivation m (y - k) * g k =
      (∑ k ∈ S0, algebraicActivation m (y - k) * g k) +
      (∑ k ∈ S1, algebraicActivation m (y - k) * g k) +
      (∑ k ∈ S2, algebraicActivation m (y - k) * g k) := by
    dsimp [S0, S1, S2]
    simp_rw [Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases le_or_gt |y - (k : ℝ)| r with h1 | h1
    · have h2 : ¬ (2 * r < |y - (k : ℝ)|) := by linarith
      simp [h1, not_lt.mpr h1, h2]
    · rcases le_or_gt |y - (k : ℝ)| (2 * r) with h2 | h2
      · simp [not_le.mpr h1, h1, h2, not_lt.mpr h2]
      · simp [not_le.mpr h1, not_le.mpr h2, h2]
  have hB0 : ∑ k ∈ S0, algebraicActivation m (y - k) * g k ≤ ω * W0 := by
    dsimp [W0]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hg0 k hk.1 hk.2) (algebraicActivation_nonneg hm _)
  have hB1 : ∑ k ∈ S1, algebraicActivation m (y - k) * g k ≤ (2 * ω) * T1 := by
    dsimp [T1]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hg1 k hk.1 hk.2.1 hk.2.2) (algebraicActivation_nonneg hm _)
  have hB2 : ∑ k ∈ S2, algebraicActivation m (y - k) * g k ≤ (2 * M) * T2 := by
    dsimp [T2]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hg2 k hk.1 (by linarith [hk.2])) (algebraicActivation_nonneg hm _)
  have hM_div : M / (2 * (m : ℝ) * (r - 2) ^ (2 * m)) = M * Q := div_eq_mul_one_div M _
  rw [hM_div]
  rcases le_total M ω with hMω | hωM
  · have hB1' : ∑ k ∈ S1, algebraicActivation m (y - k) * g k ≤ (2 * M) * T1 := by
      dsimp [T1]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_filter] at hk
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hg2 k hk.1 hk.2.1) (algebraicActivation_nonneg hm _)
    have hcomb : ω * W0 + (2 * M) * (T1 + T2) ≤ ω + M * Q := by
      calc ω * W0 + (2 * M) * (T1 + T2)
          ≤ ω * (1 - (T1 + T2)) + (2 * M) * (T1 + T2) := by gcongr
        _ = ω + (2 * M - ω) * (T1 + T2) := by ring
        _ ≤ ω + M * (T1 + T2) := by
            have h2M : 2 * M - ω ≤ M := by linarith
            have hT12_nn : 0 ≤ T1 + T2 := add_nonneg hT1_nn hT2_nn
            gcongr
        _ ≤ ω + M * Q := by gcongr
    linarith
  · have hcomb : ω * W0 + (2 * ω) * T1 + (2 * M) * T2 ≤ ω + M * Q := by
      calc ω * W0 + (2 * ω) * T1 + (2 * M) * T2
          ≤ ω * (1 - (T1 + T2)) + (2 * ω) * T1 + (2 * M) * T2 := by gcongr
        _ = ω + ω * (T1 + T2) + 2 * (M - ω) * T2 := by ring
        _ ≤ ω + ω * Q + 2 * (M - ω) * ((1 / 4 : ℝ) * Q) := by
            have hMω_nn : 0 ≤ M - ω := sub_nonneg.mpr hωM
            gcongr
        _ = ω + ((ω + M) / 2) * Q := by ring
        _ ≤ ω + M * Q := by
            have havg : (ω + M) / 2 ≤ M := by linarith
            gcongr
    linarith

/-- Pointwise approximation rate for $A_n(f, x)$ on $[a, b]$:
for $f \in C([a, b], E)$, $\alpha < 1$, $m \ge 1$, $n^{1 - \alpha} > 2$,
$\lceil na \rceil \le \lfloor nb \rfloor$, and $x \in [a, b]$,
$\|A_n(f, x) - f(x)\| \le (1 + 4^m)^{1/(2m)}
\left[ 2 \omega_1\left(f, \frac{1}{n^\alpha}\right)_{[a, b]} +
\frac{\|f\|_{\infty, [a, b]}}{m(n^{1-\alpha} - 2)^{2m}} \right]$. -/
theorem norm_intervalNeuralNet_sub_le_rate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (hm : 1 ≤ m) {a b α : ℝ} (hα1 : α < 1)
    (hn : (2 : ℝ) < (n : ℝ) ^ (1 - α))
    (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b))
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖intervalNeuralNet m n a b f x - f x‖ ≤
      (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
        (2 * modulusOn f a b (1 / (n : ℝ) ^ α) +
          supNormOn f a b / ((m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m))) := by
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_two (nat_pos_of_two_lt_rpow hα1 hn)
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  let S : Finset ℤ := Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b))
  have hnorm_sum : ‖∑ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) • (f ((k : ℝ) / n) - f x)‖ ≤
      ∑ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) * ‖f ((k : ℝ) / n) - f x‖ := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (algebraicActivation_nonneg hm _)]
  have hsplit_rpow : (n : ℝ) ^ (1 - α) = (n : ℝ) * (1 / (n : ℝ) ^ α) := by
    rw [Real.rpow_sub hn_rpos, Real.rpow_one, div_eq_mul_one_div]
  have habs_eq : ∀ k : ℤ, |(n : ℝ) * x - (k : ℝ)| = (n : ℝ) * |(k : ℝ) / (n : ℝ) - x| := fun k ↦ by
    rw [show (n : ℝ) * x - (k : ℝ) = -((n : ℝ) * ((k : ℝ) / (n : ℝ) - x)) by
      field_simp [hn_rpos.ne']; ring, abs_neg, abs_mul, abs_of_pos hn_rpos]
  have hshell := sum_mul_activation_shell_le hm hn ((n : ℝ) * x) S
    (fun k ↦ ‖f ((k : ℝ) / n) - f x‖)
    (modulusOn_nonneg f a b _) (supNormOn_nonneg f a b)
    (fun k hk hle ↦ by
      have hk_mem : (k : ℝ) / (n : ℝ) ∈ Icc a b := (div_mem_Icc_iff_mem_Icc hn_pos k).mpr hk
      rw [habs_eq, hsplit_rpow, mul_le_mul_iff_right₀ hn_rpos] at hle
      exact norm_sub_le_modulusOn hf hk_mem hx hle)
    (fun k hk _ hle ↦ by
      have hk_mem : (k : ℝ) / (n : ℝ) ∈ Icc a b := (div_mem_Icc_iff_mem_Icc hn_pos k).mpr hk
      rw [habs_eq, hsplit_rpow, show 2 * ((n : ℝ) * (1 / (n : ℝ) ^ α)) =
        (n : ℝ) * (2 * (1 / (n : ℝ) ^ α)) by ring, mul_le_mul_iff_right₀ hn_rpos] at hle
      exact norm_sub_le_two_mul_modulusOn hf hk_mem hx hle)
    (fun k hk _ ↦ by
      have hk_mem : (k : ℝ) / (n : ℝ) ∈ Icc a b := (div_mem_Icc_iff_mem_Icc hn_pos k).mpr hk
      calc ‖f ((k : ℝ) / n) - f x‖
          ≤ ‖f ((k : ℝ) / n)‖ + ‖f x‖ := norm_sub_le _ _
        _ ≤ supNormOn f a b + supNormOn f a b :=
            add_le_add (norm_le_supNormOn hf hk_mem) (norm_le_supNormOn hf hx)
        _ = 2 * supNormOn f a b := by ring)
  have hdef := norm_intervalNeuralNet_sub_le hm n hceil f hx
  have hcomb : ‖intervalNeuralNet m n a b f x - f x‖ ≤
      2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
        (modulusOn f a b (1 / (n : ℝ) ^ α) +
          supNormOn f a b / (2 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m))) := by
    have h2pos : 0 ≤ 2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) := by positivity
    exact hdef.trans (mul_le_mul_of_nonneg_left (hnorm_sum.trans hshell) h2pos)
  refine hcomb.trans_eq ?_
  ring

/-- Uniform approximation rate for $A_n(f)$ on $[a, b]$. -/
theorem supNormOn_intervalNeuralNet_sub_le_rate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (hm : 1 ≤ m) {a b α : ℝ} (hα1 : α < 1)
    (hn : (2 : ℝ) < (n : ℝ) ^ (1 - α))
    (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b))
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    supNormOn (fun x ↦ intervalNeuralNet m n a b f x - f x) a b ≤
      (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
        (2 * modulusOn f a b (1 / (n : ℝ) ^ α) +
          supNormOn f a b / ((m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m))) := by
  have hC : 0 ≤ (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
      (2 * modulusOn f a b (1 / (n : ℝ) ^ α) +
        supNormOn f a b / ((m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m))) := by
    have h1 := modulusOn_nonneg f a b (1 / (n : ℝ) ^ α)
    have h2 := supNormOn_nonneg f a b
    have h3 : 0 ≤ (n : ℝ) ^ (1 - α) - 2 := sub_nonneg.mpr hn.le
    positivity
  exact supNormOn_le hC fun x hx ↦
    norm_intervalNeuralNet_sub_le_rate hm hα1 hn hceil hf hx

private lemma tendsto_one_div_rpow_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ α) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  simp_rw [one_div]
  exact tendsto_inv_atTop_zero.comp hrpow

private lemma tendsto_tail_rate_atTop {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : α < 1) (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C / ((m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)))
      atTop (𝓝 0) := by
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - α)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hα)).comp tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - α) - 2) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-2 : ℝ) hrpow
  have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)) atTop atTop :=
    (tendsto_pow_atTop (by omega : 2 * m ≠ 0)).comp hsub
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmul : Tendsto (fun n : ℕ ↦ (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m))
      atTop atTop :=
    Tendsto.const_mul_atTop hm_pos hpow
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hmul).const_mul C

/-- Uniform convergence on $[a, b]$: for $a < b$, $m \ge 1$, $0 < \alpha < 1$, and
$f \in C([a, b], E)$, $\|A_n(f) - f\|_{\infty, [a, b]} \to 0$ as $n \to \infty$. -/
theorem tendsto_supNormOn_intervalNeuralNet_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (hm : 1 ≤ m) {a b α : ℝ} (hab : a < b) (hα0 : 0 < α) (hα1 : α < 1)
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n : ℕ ↦ supNormOn (fun x ↦ intervalNeuralNet m n a b f x - f x) a b)
      atTop (𝓝 0) := by
  let B : ℕ → ℝ := fun n ↦
    (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
      (2 * modulusOn f a b (1 / (n : ℝ) ^ α) +
        supNormOn f a b / ((m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)))
  have hlim_mod : Tendsto (fun n : ℕ ↦ modulusOn f a b (1 / (n : ℝ) ^ α)) atTop (𝓝 0) :=
    (tendsto_modulusOn_zero hf).comp (tendsto_one_div_rpow_atTop hα0)
  have hlim_tail : Tendsto
      (fun n : ℕ ↦ supNormOn f a b / ((m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)))
      atTop (𝓝 0) :=
    tendsto_tail_rate_atTop hm hα1 (supNormOn f a b)
  have hlim_B : Tendsto B atTop (𝓝 0) := by
    have hinner : Tendsto (fun n : ℕ ↦ 2 * modulusOn f a b (1 / (n : ℝ) ^ α) +
        supNormOn f a b / ((m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)))
        atTop (𝓝 (2 * 0 + 0)) :=
      (hlim_mod.const_mul 2).add hlim_tail
    simpa [B] using hinner.const_mul ((1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))))
  have hev_rpow : ∀ᶠ n : ℕ in atTop, (2 : ℝ) < (n : ℝ) ^ (1 - α) :=
    ((tendsto_rpow_atTop (sub_pos.mpr hα1)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop 2)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ceil_le_floor hab
  have hev_le : ∀ᶠ n : ℕ in atTop,
      supNormOn (fun x ↦ intervalNeuralNet m n a b f x - f x) a b ≤ B n := by
    filter_upwards [hev_rpow, eventually_ge_atTop N₀] with n hn_rpow hn_N₀
    exact supNormOn_intervalNeuralNet_sub_le_rate hm hα1 hn_rpow (hN₀ n hn_N₀) hf
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim_B (Eventually.of_forall fun _ ↦ supNormOn_nonneg _ _ _) hev_le

/-- Pointwise convergence on $[a, b]$: for $a < b$, $m \ge 1$, $0 < \alpha < 1$,
$f \in C([a, b], E)$, and $x \in [a, b]$, $\lim_{n \to \infty} A_n(f, x) = f(x)$. -/
theorem tendsto_intervalNeuralNet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (hm : 1 ≤ m) {a b α : ℝ} (hab : a < b) (hα0 : 0 < α) (hα1 : α < 1)
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    Tendsto (fun n : ℕ ↦ intervalNeuralNet m n a b f x) atTop (𝓝 (f x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hcont : ∀ n : ℕ, ContinuousOn (fun y ↦ intervalNeuralNet m n a b f y - f y) (Icc a b) :=
    fun n ↦ by
      by_cases hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b)
      · exact (continuousOn_intervalNeuralNet hm n hceil f).sub hf
      · have hemp : Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)) = ∅ :=
          Finset.Icc_eq_empty hceil
        have hzero : (fun y ↦ intervalNeuralNet m n a b f y - f y) = fun y ↦ -f y := by
          ext y
          simp [intervalNeuralNet_def, intervalNeuralNetNum_def, hemp]
        rw [hzero]
        exact hf.neg
  have hlim := tendsto_supNormOn_intervalNeuralNet_sub hm hab hα0 hα1 hf
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun n ↦ norm_le_supNormOn (hcont n) hx)

/-- Pointwise approximation rate for the whole-line quasi-interpolation operator
$\overline{A_n}(f, x)$: for bounded $f : \mathbb{R} \to E$, $\alpha < 1$, $m \ge 1$,
$n^{1 - \alpha} > 2$, and $x \in \mathbb{R}$,
$\|\overline{A_n}(f, x) - f(x)\| \le \omega_1\left(f, \frac{1}{n^\alpha}\right) +
\frac{\|f\|_{\infty, \mathbb{R}}}{2m(n^{1-\alpha} - 2)^{2m}}$. -/
theorem norm_quasiInterpNet_sub_le_rate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m n : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα1 : α < 1)
    (hn : (2 : ℝ) < (n : ℝ) ^ (1 - α))
    {f : ℝ → E} (hbd : Bornology.IsBounded (Set.range f)) (x : ℝ) :
    ‖quasiInterpNet m n f x - f x‖ ≤
      modulusReal f (1 / (n : ℝ) ^ α) +
        supNormReal f / (2 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)) := by
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_two (nat_pos_of_two_lt_rpow hα1 hn)
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  let g : ℤ → ℝ := fun k ↦ algebraicActivation m ((n : ℝ) * x - k) * ‖f ((k : ℝ) / n) - f x‖
  have hg_nn : ∀ k : ℤ, 0 ≤ g k := fun k ↦
    mul_nonneg (algebraicActivation_nonneg hm _) (norm_nonneg _)
  have hg_sum : Summable g := by
    refine ((summable_algebraicActivation_sub hm ((n : ℝ) * x)).mul_left
      (2 * supNormReal f)).of_nonneg_of_le hg_nn fun k ↦ ?_
    dsimp [g]
    have hdiff : ‖f ((k : ℝ) / n) - f x‖ ≤ 2 * supNormReal f := by
      calc ‖f ((k : ℝ) / n) - f x‖ ≤ ‖f ((k : ℝ) / n)‖ + ‖f x‖ := norm_sub_le _ _
        _ ≤ supNormReal f + supNormReal f :=
            add_le_add (norm_le_supNormReal hbd _) (norm_le_supNormReal hbd x)
        _ = 2 * supNormReal f := by ring
    rw [mul_comm (2 * supNormReal f)]
    exact mul_le_mul_of_nonneg_left hdiff (algebraicActivation_nonneg hm _)
  have hsplit_rpow : (n : ℝ) ^ (1 - α) = (n : ℝ) * (1 / (n : ℝ) ^ α) := by
    rw [Real.rpow_sub hn_rpos, Real.rpow_one, div_eq_mul_one_div]
  have habs_eq : ∀ k : ℤ, |(n : ℝ) * x - (k : ℝ)| = (n : ℝ) * |(k : ℝ) / (n : ℝ) - x| := fun k ↦ by
    rw [show (n : ℝ) * x - (k : ℝ) = -((n : ℝ) * ((k : ℝ) / (n : ℝ) - x)) by
      field_simp [hn_rpos.ne']; ring, abs_neg, abs_mul, abs_of_pos hn_rpos]
  have htsum_le : ∑' k : ℤ, g k ≤
      modulusReal f (1 / (n : ℝ) ^ α) +
        supNormReal f / (2 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)) := by
    refine hg_sum.tsum_le_of_sum_le fun S ↦ ?_
    exact sum_mul_activation_shell_le hm hn ((n : ℝ) * x) S
      (fun k ↦ ‖f ((k : ℝ) / n) - f x‖)
      (modulusReal_nonneg f _) (supNormReal_nonneg f)
      (fun k _ hle ↦ by
        rw [habs_eq, hsplit_rpow, mul_le_mul_iff_right₀ hn_rpos] at hle
        exact norm_sub_le_modulusReal hbd hle)
      (fun k _ _ hle ↦ by
        rw [habs_eq, hsplit_rpow, show 2 * ((n : ℝ) * (1 / (n : ℝ) ^ α)) =
          (n : ℝ) * (2 * (1 / (n : ℝ) ^ α)) by ring, mul_le_mul_iff_right₀ hn_rpos] at hle
        exact norm_sub_le_two_mul_modulusReal hbd hle)
      (fun k _ _ ↦ by
        calc ‖f ((k : ℝ) / n) - f x‖
            ≤ ‖f ((k : ℝ) / n)‖ + ‖f x‖ := norm_sub_le _ _
          _ ≤ supNormReal f + supNormReal f :=
              add_le_add (norm_le_supNormReal hbd _) (norm_le_supNormReal hbd x)
          _ = 2 * supNormReal f := by ring)
  have hterm_sum : Summable (fun k : ℤ ↦
      algebraicActivation m ((n : ℝ) * x - k) • (f ((k : ℝ) / n) - f x)) := by
    simp_rw [smul_sub]
    exact (summable_quasiInterpNet hm n hbd x).sub
      ((summable_algebraicActivation_sub hm ((n : ℝ) * x)).smul_const (f x))
  have hnorm_tsum : ‖∑' k : ℤ, algebraicActivation m ((n : ℝ) * x - k) • (f ((k : ℝ) / n) - f x)‖ ≤
      ∑' k : ℤ, g k := by
    have heq : (fun k : ℤ ↦ ‖algebraicActivation m ((n : ℝ) * x - k) • (f ((k : ℝ) / n) - f x)‖) =
        g := by
      ext k
      rw [norm_smul, Real.norm_of_nonneg (algebraicActivation_nonneg hm _)]
    calc ‖∑' k : ℤ, algebraicActivation m ((n : ℝ) * x - k) • (f ((k : ℝ) / n) - f x)‖
        ≤ ∑' k : ℤ, ‖algebraicActivation m ((n : ℝ) * x - k) • (f ((k : ℝ) / n) - f x)‖ :=
            norm_tsum_le_tsum_norm (by rw [heq]; exact hg_sum)
      _ = ∑' k : ℤ, g k := by rw [heq]
  rw [quasiInterpNet_sub_eq hm n hbd x]
  exact hnorm_tsum.trans htsum_le

/-- Uniform approximation rate for the whole-line quasi-interpolation operator
$\overline{A_n}(f)$. -/
theorem supNormReal_quasiInterpNet_sub_le_rate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m n : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα1 : α < 1)
    (hn : (2 : ℝ) < (n : ℝ) ^ (1 - α))
    {f : ℝ → E} (hbd : Bornology.IsBounded (Set.range f)) :
    supNormReal (fun x ↦ quasiInterpNet m n f x - f x) ≤
      modulusReal f (1 / (n : ℝ) ^ α) +
        supNormReal f / (2 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)) := by
  have hC : 0 ≤ modulusReal f (1 / (n : ℝ) ^ α) +
      supNormReal f / (2 * (m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)) := by
    have h1 := modulusReal_nonneg f (1 / (n : ℝ) ^ α)
    have h2 := supNormReal_nonneg f
    have h3 : 0 ≤ (n : ℝ) ^ (1 - α) - 2 := sub_nonneg.mpr hn.le
    positivity
  exact supNormReal_le hC fun x ↦ norm_quasiInterpNet_sub_le_rate hm hα1 hn hbd x

/-- Uniform convergence on $\mathbb{R}$: for bounded uniformly continuous
$f : \mathbb{R} \to E$, $m \ge 1$, and $0 < \alpha < 1$,
$\|\overline{A_n}(f) - f\|_{\infty, \mathbb{R}} \to 0$ as $n \to \infty$. -/
theorem tendsto_supNormReal_quasiInterpNet_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f : ℝ → E} (hf : UniformContinuous f) (hbd : Bornology.IsBounded (Set.range f)) :
    Tendsto (fun n : ℕ ↦ supNormReal (fun x ↦ quasiInterpNet m n f x - f x))
      atTop (𝓝 0) := by
  let B : ℕ → ℝ := fun n ↦
    modulusReal f (1 / (n : ℝ) ^ α) +
      (supNormReal f / 2) / ((m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m))
  have hlim_mod : Tendsto (fun n : ℕ ↦ modulusReal f (1 / (n : ℝ) ^ α)) atTop (𝓝 0) :=
    (tendsto_modulusReal_zero hf hbd).comp (tendsto_one_div_rpow_atTop hα0)
  have hlim_tail : Tendsto
      (fun n : ℕ ↦ (supNormReal f / 2) / ((m : ℝ) * ((n : ℝ) ^ (1 - α) - 2) ^ (2 * m)))
      atTop (𝓝 0) :=
    tendsto_tail_rate_atTop hm hα1 (supNormReal f / 2)
  have hlim_B : Tendsto B atTop (𝓝 0) := by
    simpa [B] using hlim_mod.add hlim_tail
  have hev_rpow : ∀ᶠ n : ℕ in atTop, (2 : ℝ) < (n : ℝ) ^ (1 - α) :=
    ((tendsto_rpow_atTop (sub_pos.mpr hα1)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop 2)
  have hev_le : ∀ᶠ n : ℕ in atTop,
      supNormReal (fun x ↦ quasiInterpNet m n f x - f x) ≤ B n := by
    filter_upwards [hev_rpow] with n hn_rpow
    refine (supNormReal_quasiInterpNet_sub_le_rate hm hα1 hn_rpow hbd).trans_eq ?_
    dsimp [B]
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim_B (Eventually.of_forall fun _ ↦ supNormReal_nonneg _) hev_le

/-- Pointwise convergence on $\mathbb{R}$: for bounded uniformly continuous
$f : \mathbb{R} \to E$, $m \ge 1$, $0 < \alpha < 1$, and $x \in \mathbb{R}$,
$\lim_{n \to \infty} \overline{A_n}(f, x) = f(x)$. -/
theorem tendsto_quasiInterpNet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f : ℝ → E} (hf : UniformContinuous f) (hbd : Bornology.IsBounded (Set.range f)) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ quasiInterpNet m n f x) atTop (𝓝 (f x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbd' : ∀ n : ℕ, Bornology.IsBounded (Set.range fun t : ℝ ↦ quasiInterpNet m n f t - f t) :=
    fun n ↦ by
      rw [Metric.isBounded_range_iff]
      refine ⟨4 * supNormReal f, fun t₁ t₂ ↦ ?_⟩
      have hpt : ∀ t : ℝ, ‖quasiInterpNet m n f t - f t‖ ≤ 2 * supNormReal f := fun t ↦ by
        have hq : ‖quasiInterpNet m n f t‖ ≤ supNormReal f := by
          rw [quasiInterpNet_def]
          exact (norm_tsum_le_tsum_norm (summable_norm_quasiInterpNet hm n hbd t)).trans
            (tsum_norm_quasiInterpNet_le hm n hbd t)
        calc ‖quasiInterpNet m n f t - f t‖
            ≤ ‖quasiInterpNet m n f t‖ + ‖f t‖ := norm_sub_le _ _
          _ ≤ supNormReal f + supNormReal f := add_le_add hq (norm_le_supNormReal hbd t)
          _ = 2 * supNormReal f := by ring
      rw [dist_eq_norm]
      calc ‖(quasiInterpNet m n f t₁ - f t₁) - (quasiInterpNet m n f t₂ - f t₂)‖
          ≤ ‖quasiInterpNet m n f t₁ - f t₁‖ + ‖quasiInterpNet m n f t₂ - f t₂‖ :=
              norm_sub_le _ _
        _ ≤ 2 * supNormReal f + 2 * supNormReal f := add_le_add (hpt t₁) (hpt t₂)
        _ = 4 * supNormReal f := by ring
  have hlim := tendsto_supNormReal_quasiInterpNet_sub hm hα0 hα1 hf hbd
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun n ↦ norm_le_supNormReal (hbd' n) x)

end ContinuousApproximation

end Papers.arxiv_2202_07425
