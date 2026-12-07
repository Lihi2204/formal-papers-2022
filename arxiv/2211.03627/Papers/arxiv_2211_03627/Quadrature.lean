module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Uriarte, David Pardo, Ignacio Muga,
   Judit Muñoz-Matute, "A Deep Double Ritz Method (D$^2$RM) for solving Partial Differential
   Equations using Neural Networks", arXiv:2211.03627 (v3), https://arxiv.org/abs/2211.03627v3, DOI:
   https://doi.org/10.1016/j.cma.2023.115892. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Composite Intermediate-Point Quadrature Rules (Section 3.2)

Formalization of the 1D and 2D composite intermediate-point quadrature rules from Section 3.2
(`main.tex`, `arXiv:2211.03627v3`, Algorithm 2 and cartesian-product
extension, lines 336–360) in `namespace Papers.arxiv_2211_03627`.

## Main declarations

* **1D intermediate-point quadrature** (`Papers.arxiv_2211_03627`):
  - `intermediateInterface`, `intermediateInterface_zero`,
    `intermediateInterface_last`, `intermediateInterface_interior`:
    panel interfaces $0 = m_0 < x_0 < m_1 < \dots < x_{N-1} < m_N = 1$.
  - `intermediateWeight`, `intermediateWeight_pos`,
    `sum_intermediateWeight`: strictly positive weights summing to $1$.
  - `intermediateQuad1D`, `intermediateQuad1D_add`,
    `intermediateQuad1D_smul`, `intermediateQuad1D_mono`,
    `intermediateQuad1D_const`, `intermediateQuad1D_const_eq_integral`:
    linearity, monotonicity, and constant exactness.
  - `intermediateInterface_castSucc_lt_node`,
    `node_lt_intermediateInterface_succ`, `strictMono_intermediateInterface`,
    `integral_eq_sum_intermediateInterface`: strict interleaving and panel integral
    splitting.
  - `abs_integral_sub_intermediateQuad1D_le_sum_sq`,
    `abs_integral_sub_intermediateQuad1D_le_half`,
    `abs_integral_sub_intermediateQuad1D_le_of_lip`,
    `abs_integral_sub_intermediateQuad1D_le_of_hasDerivAt`,
    `abs_integral_sub_intermediateQuad1D_le_of_hasDerivWithinAt`,
    `abs_integral_sub_intermediateQuad1D_le_of_contDiffOn_one`:
    panelwise quadratic and $O(h)$ error bounds for Lipschitz and $C^1$ integrands on $[0, 1]$.
* **2D Cartesian-product intermediate-point quadrature** (`Papers.arxiv_2211_03627`):
  - `intermediateWeight2D`, `intermediateWeight2D_pos`,
    `sum_intermediateWeight2D`: positive tensor-product weights summing to $1$.
  - `intermediateQuad2D`, `intermediateQuad2D_const`,
    `intermediateQuad2D_const_eq_integral`,
    `abs_setIntegral_sub_intermediateQuad2D_le_of_lip`:
    constant exactness and $L_x h_x + L_y h_y$ error bound on $(0, 1) \times (0, 1)$.
* **Algorithm 2 indexing discrepancy & uniform convergence witness**:
  - `literalPaperInterface`, `literalPaperWeight`,
    `literalPaperQuad1D`: literal 1-based transcription of line 352 of `main.tex`.
  - `literalPaperInterface_not_mem_first_panel`,
    `erratum2_counterexample`: non-containment for $N \ge 2$ and exact discrepancy
    witness at $N = 2$, $x = ![1/3, 2/3]$.
  - `uniformInteriorNodes`, `intermediateWeight_uniformInteriorNodes_le`,
    `tendsto_intermediateQuad1D_uniform_of_lip`,
    `tendsto_intermediateQuad1D_uniform_of_continuousOn`:
    uniform interior node weights $\le 2 / (N + 1)$ and convergence to $\int_0^1 I(t)\,dt$.

## Source correspondence

* `main.tex`:
  - Section 3.2 (`\label{section:Quadrature rules}`, lines 336–359), Algorithm 2
    (`\label{alg:intermediate-point quadrature rule}`, lines 347–355):
    `intermediateInterface`, `intermediateWeight`,
    `intermediateQuad1D`, `sum_intermediateWeight`,
    `intermediateQuad1D_const`,
    `abs_integral_sub_intermediateQuad1D_le_of_lip`.
  - 2D Cartesian-product extension (line 358):
    `intermediateWeight2D`, `intermediateQuad2D`,
    `sum_intermediateWeight2D`,
    `abs_setIntegral_sub_intermediateQuad2D_le_of_lip`.

## Formalization Notes

* Algorithm 2 (`main.tex`, lines 350 and 352) writes
  $x_{i-1} < x_i$ for $1 \le i \le N$ and defines $m_i := (x_{i-1} + x_i)/2$ for $1 \le i \le N-1$
  alongside $m_0 := 0$ and $m_N := 1$, even though line 349 only generates $x_i \in (0, 1)$ for
  $1 \le i \le N$. When $x_0$ is taken as $0$, $m_1 = x_1 / 2 < x_1$ places $x_1$ outside the first
  panel $[m_0, m_1]$ and omits any interface between $x_{N-1}$ and $x_N$; for $N = 2$ and
  $x = [1/3, 2/3]$, this gives quadrature value $11/18 \ne 1/2 = \int_0^1 t\,dt$
  (`erratum2_counterexample`). Shifting the interior interface index to
  $m_i := (x_i + x_{i+1})/2$ ($1 \le i \le N - 1$, i.e. `intermediateInterface`)
  restores strict interleaving, positivity, exactness on constants, and convergence.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_03627

open scoped BigOperators
open MeasureTheory Set

/-! ### 1D Composite Intermediate-Point Quadrature -/

/-- The $(N + 1)$ panel interfaces $0 = m_0 < m_1 < \dots < m_N = 1$ for the 1D composite
intermediate-point quadrature rule attached to nodes `x : Fin N → ℝ`, setting $m_0 = 0$,
$m_{i+1} = (x_i + x_{i+1}) / 2$ for $i + 1 < N$, and $m_N = 1$ (with `0 ↦ 0` taking precedence
if $N = 0$). -/
def intermediateInterface {N : ℕ} (x : Fin N → ℝ) (k : Fin (N + 1)) : ℝ :=
  if hk0 : k.1 = 0 then 0
  else if hkN : k.1 = N then 1
  else (x ⟨k.1 - 1, by have := k.2; omega⟩ + x ⟨k.1, by have := k.2; omega⟩) / 2

theorem intermediateInterface_def {N : ℕ} (x : Fin N → ℝ) (k : Fin (N + 1)) :
    intermediateInterface x k =
      if hk0 : k.1 = 0 then 0
      else if hkN : k.1 = N then 1
      else (x ⟨k.1 - 1, by have := k.2; omega⟩ + x ⟨k.1, by have := k.2; omega⟩) / 2 := rfl

@[simp]
theorem intermediateInterface_zero {N : ℕ} (x : Fin N → ℝ) :
    intermediateInterface x 0 = 0 := by
  simp [intermediateInterface_def]

@[simp]
theorem intermediateInterface_last {N : ℕ} [NeZero N] (x : Fin N → ℝ) :
    intermediateInterface x (Fin.last N) = 1 := by
  have hN : N ≠ 0 := NeZero.ne N
  simp [intermediateInterface_def, hN]

@[simp]
theorem intermediateInterface_interior {N : ℕ} (x : Fin N → ℝ) (i : ℕ) (hi : i + 1 < N) :
    intermediateInterface x ⟨i + 1, Nat.lt_succ_of_lt hi⟩ =
      (x ⟨i, Nat.lt_of_succ_lt hi⟩ + x ⟨i + 1, hi⟩) / 2 := by
  rw [intermediateInterface_def]
  have hN : i + 1 ≠ N := Nat.ne_of_lt hi
  simp [hN]

@[simp]
theorem intermediateInterface_succ_of_lt {N : ℕ} (x : Fin N → ℝ) (i : Fin N) (hi : i.1 + 1 < N) :
    intermediateInterface x i.succ = (x i + x ⟨i.1 + 1, hi⟩) / 2 := by
  have h := intermediateInterface_interior x i.1 hi
  simpa [Fin.succ] using h

private theorem intermediateInterface_of_pos_of_lt {N : ℕ} (x : Fin N → ℝ) (k : Fin (N + 1))
    (hk0 : 0 < k.1) (hkN : k.1 < N) :
    intermediateInterface x k = (x ⟨k.1 - 1, by omega⟩ + x ⟨k.1, hkN⟩) / 2 := by
  rw [intermediateInterface_def]
  simp [hk0.ne', hkN.ne]

/-- The $i$-th composite intermediate-point quadrature weight $\omega_i = m_{i+1} - m_i$ on
$(0, 1)$. -/
def intermediateWeight {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  intermediateInterface x i.succ - intermediateInterface x i.castSucc

theorem intermediateWeight_def {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    intermediateWeight x i = intermediateInterface x i.succ - intermediateInterface x i.castSucc :=
  rfl

/-- Strict left interleaving: for sorted interior nodes `x` in $(0, 1)$, the left panel endpoint
`intermediateInterface x i.castSucc` is strictly less than the node `x i`. -/
theorem intermediateInterface_castSucc_lt_node {N : ℕ} {x : Fin N → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ i : Fin N, x i ∈ Set.Ioo (0 : ℝ) 1) (i : Fin N) :
    intermediateInterface x i.castSucc < x i := by
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · have hcast : i.castSucc = 0 := Fin.ext (by simp [hi0])
    rw [hcast, intermediateInterface_zero]
    exact (hx_mem i).1
  · rw [intermediateInterface_of_pos_of_lt x i.castSucc (by simp [hipos]) (by simp [i.2])]
    have hlt : (⟨i.1 - 1, by omega⟩ : Fin N) < i := by
      change i.1 - 1 < i.1
      omega
    have hxlt : x ⟨i.1 - 1, by omega⟩ < x i := hx_mono hlt
    have heq : x ⟨i.1, i.2⟩ = x i := by congr 1
    simp only [Fin.val_castSucc]
    rw [heq]
    linarith

/-- Strict right interleaving: for sorted interior nodes `x` in $(0, 1)$, the node `x i` is
strictly less than the right panel endpoint `intermediateInterface x i.succ`. -/
theorem node_lt_intermediateInterface_succ {N : ℕ} [NeZero N] {x : Fin N → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ i : Fin N, x i ∈ Set.Ioo (0 : ℝ) 1) (i : Fin N) :
    x i < intermediateInterface x i.succ := by
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i.2) with hlt | heq
  · rw [intermediateInterface_succ_of_lt x i hlt]
    have hidx : i < ⟨i.1 + 1, hlt⟩ := Nat.lt_succ_self i.1
    linarith [hx_mono hidx]
  · have hsucc : i.succ = Fin.last N := Fin.ext (by simpa [Fin.val_succ] using heq)
    rw [hsucc, intermediateInterface_last]
    exact (hx_mem i).2

/-- Every node `x i` lies in the open panel `(m_i, m_{i+1})`. -/
theorem node_mem_Ioo_intermediateInterface {N : ℕ} [NeZero N] {x : Fin N → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ i : Fin N, x i ∈ Set.Ioo (0 : ℝ) 1) (i : Fin N) :
    x i ∈ Set.Ioo (intermediateInterface x i.castSucc) (intermediateInterface x i.succ) :=
  ⟨intermediateInterface_castSucc_lt_node hx_mono hx_mem i,
    node_lt_intermediateInterface_succ hx_mono hx_mem i⟩

/-- For sorted interior nodes `x` in $(0, 1)$, the interface sequence `intermediateInterface x`
is strictly increasing on `Fin (N + 1)`. -/
theorem strictMono_intermediateInterface {N : ℕ} [NeZero N] {x : Fin N → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ i : Fin N, x i ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMono (intermediateInterface x) :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦
    (intermediateInterface_castSucc_lt_node hx_mono hx_mem i).trans
      (node_lt_intermediateInterface_succ hx_mono hx_mem i)

/-- Every interface `intermediateInterface x k` lies in $[0, 1]$. -/
theorem intermediateInterface_mem_Icc {N : ℕ} [NeZero N] {x : Fin N → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ i : Fin N, x i ∈ Set.Ioo (0 : ℝ) 1)
    (k : Fin (N + 1)) :
    intermediateInterface x k ∈ Set.Icc (0 : ℝ) 1 := by
  have hmono := (strictMono_intermediateInterface hx_mono hx_mem).monotone
  refine ⟨?_, ?_⟩
  · simpa using hmono (Fin.zero_le k)
  · simpa using hmono (Fin.le_last k)

/-- Every quadrature weight `intermediateWeight x i` is strictly positive. -/
theorem intermediateWeight_pos {N : ℕ} [NeZero N] {x : Fin N → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ i : Fin N, x i ∈ Set.Ioo (0 : ℝ) 1) (i : Fin N) :
    0 < intermediateWeight x i := by
  rw [intermediateWeight_def, sub_pos]
  exact strictMono_intermediateInterface hx_mono hx_mem Fin.castSucc_lt_succ

theorem intermediateWeight_nonneg {N : ℕ} [NeZero N] {x : Fin N → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ i : Fin N, x i ∈ Set.Ioo (0 : ℝ) 1) (i : Fin N) :
    0 ≤ intermediateWeight x i :=
  (intermediateWeight_pos hx_mono hx_mem i).le

private theorem sum_fin_succ_sub_castSucc {N : ℕ} (f : Fin (N + 1) → ℝ) :
    ∑ i : Fin N, (f i.succ - f i.castSucc) = f (Fin.last N) - f 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have hih := ih (fun k ↦ f k.succ)
    have hshift : ∑ i : Fin n, (f i.succ.succ - f i.succ.castSucc) =
        ∑ i : Fin n, (f i.succ.succ - f i.castSucc.succ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        have h : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
        rw [h]
    rw [hshift, hih]
    have h0 : (0 : Fin (n + 1)).castSucc = 0 := rfl
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
    rw [h0, hlast]
    ring

/-- The composite intermediate-point weights form a partition of unity:
$\sum_{i=0}^{N-1} \omega_i = 1$. -/
theorem sum_intermediateWeight {N : ℕ} [NeZero N] (x : Fin N → ℝ) :
    ∑ i : Fin N, intermediateWeight x i = 1 := by
  simp only [intermediateWeight_def, sum_fin_succ_sub_castSucc,
    intermediateInterface_last, intermediateInterface_zero, sub_zero]

/-- The 1D composite intermediate-point quadrature rule $\sum_{i=0}^{N-1} \omega_i I(x_i)$
approximating $\int_0^1 I(t)\,dt$. -/
def intermediateQuad1D {N : ℕ} (I : ℝ → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, intermediateWeight x i * I (x i)

theorem intermediateQuad1D_def {N : ℕ} (I : ℝ → ℝ) (x : Fin N → ℝ) :
    intermediateQuad1D I x = ∑ i : Fin N, intermediateWeight x i * I (x i) := rfl

@[simp]
theorem intermediateQuad1D_zero {N : ℕ} (x : Fin N → ℝ) :
    intermediateQuad1D (fun _ ↦ 0) x = 0 := by
  simp [intermediateQuad1D_def]

/-- Additivity of the 1D composite intermediate-point quadrature rule. -/
theorem intermediateQuad1D_add {N : ℕ} (f g : ℝ → ℝ) (x : Fin N → ℝ) :
    intermediateQuad1D (fun t ↦ f t + g t) x =
      intermediateQuad1D f x + intermediateQuad1D g x := by
  simp only [intermediateQuad1D_def, mul_add, Finset.sum_add_distrib]

/-- Subtraction linearity of the 1D composite intermediate-point quadrature rule. -/
theorem intermediateQuad1D_sub {N : ℕ} (f g : ℝ → ℝ) (x : Fin N → ℝ) :
    intermediateQuad1D (fun t ↦ f t - g t) x =
      intermediateQuad1D f x - intermediateQuad1D g x := by
  simp only [intermediateQuad1D_def, mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of the 1D composite intermediate-point quadrature rule. -/
theorem intermediateQuad1D_smul {N : ℕ} (c : ℝ) (f : ℝ → ℝ) (x : Fin N → ℝ) :
    intermediateQuad1D (fun t ↦ c * f t) x = c * intermediateQuad1D f x := by
  simp only [intermediateQuad1D_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
theorem intermediateQuad1D_neg {N : ℕ} (f : ℝ → ℝ) (x : Fin N → ℝ) :
    intermediateQuad1D (fun t ↦ -f t) x = -intermediateQuad1D f x := by
  simp only [intermediateQuad1D_def, mul_neg, Finset.sum_neg_distrib]

/-- Two integrands agreeing on $(0, 1)$ have the same 1D quadrature value when all nodes lie
in $(0, 1)$. -/
theorem intermediateQuad1D_congr {N : ℕ} {f g : ℝ → ℝ} {x : Fin N → ℝ}
    (hx_mem : ∀ i : Fin N, x i ∈ Set.Ioo (0 : ℝ) 1)
    (hfg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t = g t) :
    intermediateQuad1D f x = intermediateQuad1D g x := by
  simp only [intermediateQuad1D_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hfg (x i) (hx_mem i)]

/-- Monotonicity of the 1D composite intermediate-point quadrature rule on $(0, 1)$. -/
theorem intermediateQuad1D_mono {N : ℕ} [NeZero N] {f g : ℝ → ℝ} {x : Fin N → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ i : Fin N, x i ∈ Set.Ioo (0 : ℝ) 1)
    (hfg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t ≤ g t) :
    intermediateQuad1D f x ≤ intermediateQuad1D g x := by
  simp only [intermediateQuad1D_def]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (hfg (x i) (hx_mem i)) (intermediateWeight_nonneg hx_mono hx_mem i)

/-- Constant exactness of the 1D composite intermediate-point quadrature rule:
`intermediateQuad1D (fun _ ↦ c) x = c`. -/
theorem intermediateQuad1D_const {N : ℕ} [NeZero N] (c : ℝ) (x : Fin N → ℝ) :
    intermediateQuad1D (fun _ ↦ c) x = c := by
  rw [intermediateQuad1D_def, ← Finset.sum_mul, sum_intermediateWeight, one_mul]

/-- Constant exactness of the 1D composite intermediate-point quadrature rule relative to
$\int_0^1 c\,dt$. -/
theorem intermediateQuad1D_const_eq_integral {N : ℕ} [NeZero N] (c : ℝ) (x : Fin N → ℝ) :
    intermediateQuad1D (fun _ ↦ c) x = ∫ _ in (0 : ℝ)..1, c := by
  rw [intermediateQuad1D_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]

/-- Splitting of $\int_0^1 I(t)\,dt$ over the panel interfaces `intermediateInterface x`:
$\int_0^1 I(t)\,dt = \sum_{i=0}^{N-1} \int_{m_i}^{m_{i+1}} I(t)\,dt$. -/
theorem integral_eq_sum_intermediateInterface {N : ℕ} [NeZero N] {x : Fin N → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ i : Fin N, x i ∈ Set.Ioo (0 : ℝ) 1)
    {I : ℝ → ℝ} (hI : IntervalIntegrable I volume 0 1) :
    ∫ t in (0 : ℝ)..1, I t =
      ∑ i : Fin N,
        ∫ t in (intermediateInterface x i.castSucc)..(intermediateInterface x i.succ), I t := by
  let a : ℕ → ℝ := fun k ↦
    if hk : k ≤ N then intermediateInterface x ⟨k, Nat.lt_succ_of_le hk⟩ else 1
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a N = 1 := by
    simp only [a, le_rfl, ↓reduceDIte]
    exact intermediateInterface_last x
  have hint : ∀ k < N, IntervalIntegrable I volume (a k) (a (k + 1)) := by
    intro k hk
    have hk0 : a k = intermediateInterface x ⟨k, Nat.lt_succ_of_lt hk⟩ := by
      simp [a, hk.le]
    have hk1 : a (k + 1) = intermediateInterface x ⟨k + 1, Nat.lt_succ_of_le hk⟩ := by
      simp [a, Nat.succ_le_of_lt hk]
    rw [hk0, hk1]
    have hmem0 := intermediateInterface_mem_Icc hx_mono hx_mem ⟨k, Nat.lt_succ_of_lt hk⟩
    have hmem1 := intermediateInterface_mem_Icc hx_mono hx_mem ⟨k + 1, Nat.lt_succ_of_le hk⟩
    refine hI.mono_set ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact uIcc_subset_Icc hmem0 hmem1
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [ha0, haN] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range (fun k ↦ ∫ t in (a k)..(a (k + 1)), I t) N]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi0 : a i.1 = intermediateInterface x i.castSucc := by
    simp only [a, i.2.le, ↓reduceDIte]
    congr 1
  have hi1 : a (i.1 + 1) = intermediateInterface x i.succ := by
    simp only [a, Nat.succ_le_of_lt i.2, ↓reduceDIte]
    congr 1
  rw [hi0, hi1]

/-! ### 1D Lipschitz and $C^1$ Error Bounds -/

private theorem integral_abs_sub_eq_of_mem_Icc {u v c : ℝ} (huc : u ≤ c) (hcv : c ≤ v) :
    ∫ t in u..v, |t - c| = ((c - u) ^ 2 + (v - c) ^ 2) / 2 := by
  have hcont : Continuous (fun t : ℝ ↦ |t - c|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable u c) (hcont.intervalIntegrable c v)]
  have hleft : ∫ t in u..c, |t - c| = (c - u) ^ 2 / 2 := by
    have hc : ∫ t in u..c, |t - c| = ∫ t in u..c, (c - t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le huc] at ht
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
    have hs := intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s) c (a := u) (b := c)
    rw [sub_self] at hs
    rw [hc, hs, integral_id]
    ring
  have hright : ∫ t in c..v, |t - c| = (v - c) ^ 2 / 2 := by
    have hc : ∫ t in c..v, |t - c| = ∫ t in c..v, (t - c) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hcv] at ht
        exact abs_of_nonneg (sub_nonneg.mpr ht.1)
    have hs := intervalIntegral.integral_comp_sub_right (fun s : ℝ ↦ s) c (a := c) (b := v)
    rw [sub_self] at hs
    rw [hc, hs, integral_id]
    ring
  rw [hleft, hright]
  ring

private theorem continuousOn_of_lip_Icc {I : ℝ → ℝ} {L : ℝ}
    (hL : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |I s - I t| ≤ L * |s - t|) :
    ContinuousOn I (Set.Icc (0 : ℝ) 1) := by
  have hL0 : 0 ≤ L := by
    have h01 := hL 0 (by norm_num) 1 (by norm_num)
    norm_num at h01
    exact (abs_nonneg _).trans h01
  have hlip : LipschitzOnWith ⟨L, hL0⟩ I (Set.Icc (0 : ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    rw [Real.dist_eq]
    exact hL s hs t ht
  exact hlip.continuousOn

/-- Panelwise quadratic Lipschitz error bound on $[0, 1]$:
$\left|\int_0^1 I(t)\,dt - \sum_{i=0}^{N-1} \omega_i I(x_i)\right|
\le \frac{L}{2} \sum_{i=0}^{N-1} ((x_i - m_i)^2 + (m_{i+1} - x_i)^2)$. -/
theorem abs_integral_sub_intermediateQuad1D_le_sum_sq {N : ℕ} [NeZero N] {x : Fin N → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ i : Fin N, x i ∈ Set.Ioo (0 : ℝ) 1)
    {I : ℝ → ℝ} {L : ℝ}
    (hL : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |I s - I t| ≤ L * |s - t|) :
    |(∫ t in (0 : ℝ)..1, I t) - intermediateQuad1D I x| ≤
      (L / 2) * ∑ i : Fin N,
        ((x i - intermediateInterface x i.castSucc) ^ 2 +
          (intermediateInterface x i.succ - x i) ^ 2) := by
  have hcont : ContinuousOn I (Set.Icc (0 : ℝ) 1) := continuousOn_of_lip_Icc hL
  have hint : IntervalIntegrable I volume 0 1 := by
    rw [← uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hcont
    exact hcont.intervalIntegrable
  rw [integral_eq_sum_intermediateInterface hx_mono hx_mem hint, intermediateQuad1D_def,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  set m := intermediateInterface x i.castSucc
  set M := intermediateInterface x i.succ
  have hm_mem : m ∈ Set.Icc (0 : ℝ) 1 := intermediateInterface_mem_Icc hx_mono hx_mem i.castSucc
  have hM_mem : M ∈ Set.Icc (0 : ℝ) 1 := intermediateInterface_mem_Icc hx_mono hx_mem i.succ
  have hmx : m ≤ x i := (intermediateInterface_castSucc_lt_node hx_mono hx_mem i).le
  have hxM : x i ≤ M := (node_lt_intermediateInterface_succ hx_mono hx_mem i).le
  have hmM : m ≤ M := hmx.trans hxM
  have hint_panel : IntervalIntegrable I volume m M := by
    refine hint.mono_set ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact uIcc_subset_Icc hm_mem hM_mem
  have hsub_eq : (∫ t in m..M, I t) - intermediateWeight x i * I (x i) =
      ∫ t in m..M, (I t - I (x i)) := by
    rw [intervalIntegral.integral_sub hint_panel intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, intermediateWeight_def]
  rw [hsub_eq]
  have hmono_int : ∫ t in m..M, |I t - I (x i)| ≤ ∫ t in m..M, L * |t - x i| := by
    refine intervalIntegral.integral_mono_on hmM (hint_panel.sub intervalIntegrable_const).abs
      ((by fun_prop : Continuous (fun t : ℝ ↦ L * |t - x i|)).intervalIntegrable m M)
      fun t ht ↦ ?_
    exact hL t ⟨hm_mem.1.trans ht.1, ht.2.trans hM_mem.2⟩ (x i) (Ioo_subset_Icc_self (hx_mem i))
  calc |∫ t in m..M, (I t - I (x i))|
      ≤ ∫ t in m..M, |I t - I (x i)| := intervalIntegral.abs_integral_le_integral_abs hmM
    _ ≤ ∫ t in m..M, L * |t - x i| := hmono_int
    _ = L * ∫ t in m..M, |t - x i| := intervalIntegral.integral_const_mul L _
    _ = (L / 2) * ((x i - m) ^ 2 + (M - x i) ^ 2) := by
        rw [integral_abs_sub_eq_of_mem_Icc hmx hxM]; ring

/-- Sharp Lipschitz error bound $\frac{L h}{2}$ for the 1D composite intermediate-point quadrature
rule when all weights satisfy $\omega_i \le h$. -/
theorem abs_integral_sub_intermediateQuad1D_le_half {N : ℕ} [NeZero N] {x : Fin N → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ i : Fin N, x i ∈ Set.Ioo (0 : ℝ) 1)
    {I : ℝ → ℝ} {L h : ℝ}
    (hL : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |I s - I t| ≤ L * |s - t|)
    (hx_bound : ∀ i : Fin N, intermediateWeight x i ≤ h) :
    |(∫ t in (0 : ℝ)..1, I t) - intermediateQuad1D I x| ≤ L * h / 2 := by
  have hL0 : 0 ≤ L := by
    have h01 := hL 0 (by norm_num) 1 (by norm_num)
    norm_num at h01
    exact (abs_nonneg _).trans h01
  have hpanel : ∀ i : Fin N,
      (x i - intermediateInterface x i.castSucc) ^ 2 +
        (intermediateInterface x i.succ - x i) ^ 2 ≤
          h * intermediateWeight x i := fun i ↦ by
    have h1 : 0 ≤ x i - intermediateInterface x i.castSucc :=
      sub_nonneg.mpr (intermediateInterface_castSucc_lt_node hx_mono hx_mem i).le
    have h2 : 0 ≤ intermediateInterface x i.succ - x i :=
      sub_nonneg.mpr (node_lt_intermediateInterface_succ hx_mono hx_mem i).le
    have hsum_w : (x i - intermediateInterface x i.castSucc) +
        (intermediateInterface x i.succ - x i) = intermediateWeight x i := by
      rw [intermediateWeight_def]; ring
    have hsq : (x i - intermediateInterface x i.castSucc) ^ 2 +
        (intermediateInterface x i.succ - x i) ^ 2 ≤
          intermediateWeight x i ^ 2 := by
      rw [← hsum_w]; nlinarith
    have hw0 := intermediateWeight_nonneg hx_mono hx_mem i
    have hwh := hx_bound i
    nlinarith
  have hsum_sq : ∑ i : Fin N,
      ((x i - intermediateInterface x i.castSucc) ^ 2 +
        (intermediateInterface x i.succ - x i) ^ 2) ≤ h := by
    calc ∑ i : Fin N,
          ((x i - intermediateInterface x i.castSucc) ^ 2 +
            (intermediateInterface x i.succ - x i) ^ 2)
        ≤ ∑ i : Fin N, h * intermediateWeight x i := Finset.sum_le_sum fun i _ ↦ hpanel i
      _ = h * ∑ i : Fin N, intermediateWeight x i := (Finset.mul_sum _ _ _).symm
      _ = h := by rw [sum_intermediateWeight, mul_one]
  calc |(∫ t in (0 : ℝ)..1, I t) - intermediateQuad1D I x|
      ≤ (L / 2) * ∑ i : Fin N,
          ((x i - intermediateInterface x i.castSucc) ^ 2 +
            (intermediateInterface x i.succ - x i) ^ 2) :=
        abs_integral_sub_intermediateQuad1D_le_sum_sq hx_mono hx_mem hL
    _ ≤ (L / 2) * h := mul_le_mul_of_nonneg_left hsum_sq (by linarith)
    _ = L * h / 2 := by ring

/-- Lipschitz error bound on $[0, 1]$ for the 1D composite intermediate-point quadrature rule:
if $I$ is $L$-Lipschitz on $[0, 1]$ and all weights satisfy $\omega_i \le h$, then
$\left|\int_0^1 I(t)\,dt - \sum_{i=0}^{N-1} \omega_i I(x_i)\right| \le L h$. -/
theorem abs_integral_sub_intermediateQuad1D_le_of_lip {N : ℕ} [NeZero N] {x : Fin N → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ i : Fin N, x i ∈ Set.Ioo (0 : ℝ) 1)
    {I : ℝ → ℝ} {L h : ℝ}
    (hL : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |I s - I t| ≤ L * |s - t|)
    (hx_bound : ∀ i : Fin N, intermediateWeight x i ≤ h) :
    |(∫ t in (0 : ℝ)..1, I t) - intermediateQuad1D I x| ≤ L * h := by
  have hL0 : 0 ≤ L := by
    have h01 := hL 0 (by norm_num) 1 (by norm_num)
    norm_num at h01
    exact (abs_nonneg _).trans h01
  have hh0 : 0 ≤ h :=
    (intermediateWeight_nonneg hx_mono hx_mem 0).trans (hx_bound 0)
  have hLh0 : 0 ≤ L * h := mul_nonneg hL0 hh0
  exact (abs_integral_sub_intermediateQuad1D_le_half hx_mono hx_mem hL hx_bound).trans
    (by linarith)

private theorem lip_of_hasDerivAt_Ioo {I I' : ℝ → ℝ} {L : ℝ}
    (hcont : ContinuousOn I (Set.Icc (0 : ℝ) 1))
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt I (I' t) t)
    (hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |I' t| ≤ L) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |I s - I t| ≤ L * |s - t| := by
  intro s hs t ht
  rcases lt_trichotomy s t with hst | rfl | hts
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope I I' hst
      (hcont.mono (Icc_subset_Icc hs.1 ht.2))
      (fun u hu ↦ hderiv u (Ioo_subset_Ioo hs.1 ht.2 hu))
    rw [abs_sub_comm, show I t - I s = I' c * (t - s) by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hst.ne')], abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hbound c (Ioo_subset_Ioo hs.1 ht.2 hc)) (abs_nonneg _)
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope I I' hts
      (hcont.mono (Icc_subset_Icc ht.1 hs.2))
      (fun u hu ↦ hderiv u (Ioo_subset_Ioo ht.1 hs.2 hu))
    rw [show I s - I t = I' c * (s - t) by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hts.ne')], abs_mul]
    exact mul_le_mul_of_nonneg_right (hbound c (Ioo_subset_Ioo ht.1 hs.2 hc)) (abs_nonneg _)

/-- $C^1$ error bound on $[0, 1]$ via `HasDerivAt` for the 1D composite intermediate-point
quadrature rule. -/
theorem abs_integral_sub_intermediateQuad1D_le_of_hasDerivAt {N : ℕ} [NeZero N] {x : Fin N → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ i : Fin N, x i ∈ Set.Ioo (0 : ℝ) 1)
    {I I' : ℝ → ℝ} {L h : ℝ}
    (hcont : ContinuousOn I (Set.Icc (0 : ℝ) 1))
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt I (I' t) t)
    (hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |I' t| ≤ L)
    (hx_bound : ∀ i : Fin N, intermediateWeight x i ≤ h) :
    |(∫ t in (0 : ℝ)..1, I t) - intermediateQuad1D I x| ≤ L * h :=
  abs_integral_sub_intermediateQuad1D_le_of_lip hx_mono hx_mem
    (lip_of_hasDerivAt_Ioo hcont hderiv hbound) hx_bound

/-- $C^1$ error bound on $[0, 1]$ via `HasDerivWithinAt` on $[0, 1]$ for the 1D composite
intermediate-point quadrature rule. -/
theorem abs_integral_sub_intermediateQuad1D_le_of_hasDerivWithinAt {N : ℕ} [NeZero N]
    {x : Fin N → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ i : Fin N, x i ∈ Set.Ioo (0 : ℝ) 1)
    {I I' : ℝ → ℝ} {L h : ℝ}
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt I (I' t) (Set.Icc (0 : ℝ) 1) t)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |I' t| ≤ L)
    (hx_bound : ∀ i : Fin N, intermediateWeight x i ≤ h) :
    |(∫ t in (0 : ℝ)..1, I t) - intermediateQuad1D I x| ≤ L * h :=
  abs_integral_sub_intermediateQuad1D_le_of_hasDerivAt hx_mono hx_mem
    (fun t ht ↦ (hderiv t ht).continuousWithinAt)
    (fun t ht ↦ (hderiv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun t ht ↦ hbound t (Ioo_subset_Icc_self ht)) hx_bound

/-- $C^1$ error bound on $[0, 1]$ via `ContDiffOn ℝ 1` for the 1D composite intermediate-point
quadrature rule. -/
theorem abs_integral_sub_intermediateQuad1D_le_of_contDiffOn_one {N : ℕ} [NeZero N]
    {x : Fin N → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ i : Fin N, x i ∈ Set.Ioo (0 : ℝ) 1)
    {I : ℝ → ℝ} {L h : ℝ}
    (hI : ContDiffOn ℝ 1 I (Set.Icc (0 : ℝ) 1))
    (hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |deriv I t| ≤ L)
    (hx_bound : ∀ i : Fin N, intermediateWeight x i ≤ h) :
    |(∫ t in (0 : ℝ)..1, I t) - intermediateQuad1D I x| ≤ L * h :=
  abs_integral_sub_intermediateQuad1D_le_of_hasDerivAt hx_mono hx_mem hI.continuousOn
    (fun _ ht ↦
      ((hI.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero).hasDerivAt)
    hbound hx_bound

/-! ### 2D Cartesian-Product Composite Intermediate-Point Quadrature -/

/-- The 2D Cartesian-product weight $\omega_{i,j} = \omega_i^x \omega_j^y$ on
$(0, 1) \times (0, 1)$. -/
def intermediateWeight2D {Nx Ny : ℕ} (x : Fin Nx → ℝ) (y : Fin Ny → ℝ)
    (i : Fin Nx) (j : Fin Ny) : ℝ :=
  intermediateWeight x i * intermediateWeight y j

theorem intermediateWeight2D_def {Nx Ny : ℕ} (x : Fin Nx → ℝ) (y : Fin Ny → ℝ)
    (i : Fin Nx) (j : Fin Ny) :
    intermediateWeight2D x y i j = intermediateWeight x i * intermediateWeight y j := rfl

/-- Every 2D tensor-product weight `intermediateWeight2D x y i j` is strictly positive. -/
theorem intermediateWeight2D_pos {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {x : Fin Nx → ℝ} {y : Fin Ny → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ i : Fin Nx, x i ∈ Set.Ioo (0 : ℝ) 1)
    (hy_mono : StrictMono y) (hy_mem : ∀ j : Fin Ny, y j ∈ Set.Ioo (0 : ℝ) 1)
    (i : Fin Nx) (j : Fin Ny) :
    0 < intermediateWeight2D x y i j :=
  mul_pos (intermediateWeight_pos hx_mono hx_mem i) (intermediateWeight_pos hy_mono hy_mem j)

theorem intermediateWeight2D_nonneg {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {x : Fin Nx → ℝ} {y : Fin Ny → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ i : Fin Nx, x i ∈ Set.Ioo (0 : ℝ) 1)
    (hy_mono : StrictMono y) (hy_mem : ∀ j : Fin Ny, y j ∈ Set.Ioo (0 : ℝ) 1)
    (i : Fin Nx) (j : Fin Ny) :
    0 ≤ intermediateWeight2D x y i j :=
  (intermediateWeight2D_pos hx_mono hx_mem hy_mono hy_mem i j).le

/-- The 2D tensor-product intermediate-point weights form a partition of unity on
$(0, 1) \times (0, 1)$: $\sum_{i=0}^{N_x-1} \sum_{j=0}^{N_y-1} \omega_{i,j} = 1$. -/
theorem sum_intermediateWeight2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (x : Fin Nx → ℝ) (y : Fin Ny → ℝ) :
    ∑ i : Fin Nx, ∑ j : Fin Ny, intermediateWeight2D x y i j = 1 := by
  simp only [intermediateWeight2D_def, ← Finset.sum_mul_sum, sum_intermediateWeight, mul_one]

/-- The 2D Cartesian-product composite intermediate-point quadrature rule
$\sum_{i=0}^{N_x-1} \sum_{j=0}^{N_y-1} \omega_{i,j} I(x_i, y_j)$ approximating
$\int_{(0,1) \times (0,1)} I(x, y)\,dx\,dy$. -/
def intermediateQuad2D {Nx Ny : ℕ} (I : ℝ × ℝ → ℝ) (x : Fin Nx → ℝ) (y : Fin Ny → ℝ) : ℝ :=
  ∑ i : Fin Nx, ∑ j : Fin Ny, intermediateWeight2D x y i j * I (x i, y j)

theorem intermediateQuad2D_def {Nx Ny : ℕ} (I : ℝ × ℝ → ℝ) (x : Fin Nx → ℝ) (y : Fin Ny → ℝ) :
    intermediateQuad2D I x y =
      ∑ i : Fin Nx, ∑ j : Fin Ny, intermediateWeight2D x y i j * I (x i, y j) := rfl

/-- Iterated 1D representation of the 2D Cartesian-product quadrature rule. -/
theorem intermediateQuad2D_eq_iterated {Nx Ny : ℕ} (I : ℝ × ℝ → ℝ)
    (x : Fin Nx → ℝ) (y : Fin Ny → ℝ) :
    intermediateQuad2D I x y =
      intermediateQuad1D (fun s ↦ intermediateQuad1D (fun t ↦ I (s, t)) y) x := by
  simp only [intermediateQuad2D_def, intermediateQuad1D_def, intermediateWeight2D_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

@[simp]
theorem intermediateQuad2D_zero {Nx Ny : ℕ} (x : Fin Nx → ℝ) (y : Fin Ny → ℝ) :
    intermediateQuad2D (fun _ ↦ 0) x y = 0 := by
  simp [intermediateQuad2D_def]

/-- Additivity of the 2D Cartesian-product composite intermediate-point quadrature rule. -/
theorem intermediateQuad2D_add {Nx Ny : ℕ} (f g : ℝ × ℝ → ℝ)
    (x : Fin Nx → ℝ) (y : Fin Ny → ℝ) :
    intermediateQuad2D (fun p ↦ f p + g p) x y =
      intermediateQuad2D f x y + intermediateQuad2D g x y := by
  simp only [intermediateQuad2D_def, mul_add, Finset.sum_add_distrib]

/-- Subtraction linearity of the 2D Cartesian-product composite intermediate-point quadrature
rule. -/
theorem intermediateQuad2D_sub {Nx Ny : ℕ} (f g : ℝ × ℝ → ℝ)
    (x : Fin Nx → ℝ) (y : Fin Ny → ℝ) :
    intermediateQuad2D (fun p ↦ f p - g p) x y =
      intermediateQuad2D f x y - intermediateQuad2D g x y := by
  simp only [intermediateQuad2D_def, mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of the 2D Cartesian-product composite intermediate-point quadrature rule. -/
theorem intermediateQuad2D_smul {Nx Ny : ℕ} (c : ℝ) (f : ℝ × ℝ → ℝ)
    (x : Fin Nx → ℝ) (y : Fin Ny → ℝ) :
    intermediateQuad2D (fun p ↦ c * f p) x y = c * intermediateQuad2D f x y := by
  simp only [intermediateQuad2D_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

@[simp]
theorem intermediateQuad2D_neg {Nx Ny : ℕ} (f : ℝ × ℝ → ℝ)
    (x : Fin Nx → ℝ) (y : Fin Ny → ℝ) :
    intermediateQuad2D (fun p ↦ -f p) x y = -intermediateQuad2D f x y := by
  simp only [intermediateQuad2D_def, mul_neg, Finset.sum_neg_distrib]

/-- Two integrands agreeing on $(0, 1) \times (0, 1)$ have the same 2D quadrature value when all
nodes lie in $(0, 1)$. -/
theorem intermediateQuad2D_congr {Nx Ny : ℕ} {f g : ℝ × ℝ → ℝ}
    {x : Fin Nx → ℝ} {y : Fin Ny → ℝ}
    (hx_mem : ∀ i : Fin Nx, x i ∈ Set.Ioo (0 : ℝ) 1)
    (hy_mem : ∀ j : Fin Ny, y j ∈ Set.Ioo (0 : ℝ) 1)
    (hfg : ∀ p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, f p = g p) :
    intermediateQuad2D f x y = intermediateQuad2D g x y := by
  simp only [intermediateQuad2D_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [hfg (x i, y j) ⟨hx_mem i, hy_mem j⟩]

/-- Monotonicity of the 2D Cartesian-product composite intermediate-point quadrature rule on
$(0, 1) \times (0, 1)$. -/
theorem intermediateQuad2D_mono {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {f g : ℝ × ℝ → ℝ}
    {x : Fin Nx → ℝ} {y : Fin Ny → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ i : Fin Nx, x i ∈ Set.Ioo (0 : ℝ) 1)
    (hy_mono : StrictMono y) (hy_mem : ∀ j : Fin Ny, y j ∈ Set.Ioo (0 : ℝ) 1)
    (hfg : ∀ p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, f p ≤ g p) :
    intermediateQuad2D f x y ≤ intermediateQuad2D g x y := by
  simp only [intermediateQuad2D_def]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (hfg (x i, y j) ⟨hx_mem i, hy_mem j⟩)
      (intermediateWeight2D_nonneg hx_mono hx_mem hy_mono hy_mem i j)

/-- Constant exactness of the 2D Cartesian-product composite intermediate-point quadrature rule:
`intermediateQuad2D (fun _ ↦ c) x y = c`. -/
theorem intermediateQuad2D_const {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (c : ℝ) (x : Fin Nx → ℝ) (y : Fin Ny → ℝ) :
    intermediateQuad2D (fun _ ↦ c) x y = c := by
  rw [intermediateQuad2D_eq_iterated]
  simp_rw [intermediateQuad1D_const]

/-- Constant exactness of the 2D Cartesian-product quadrature rule relative to
$\int_{(0,1) \times (0,1)} c\,dx\,dy$. -/
theorem intermediateQuad2D_const_eq_integral {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (c : ℝ) (x : Fin Nx → ℝ) (y : Fin Ny → ℝ) :
    intermediateQuad2D (fun _ ↦ c) x y =
      ∫ _ in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, c := by
  rw [intermediateQuad2D_const, setIntegral_const, smul_eq_mul]
  have hvol : (volume : Measure (ℝ × ℝ)).real (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) = 1 := by
    rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    norm_num
  rw [hvol, one_mul]

private theorem setIntegral_Ioo_unit_eq_intervalIntegral {g : ℝ → ℝ} :
    ∫ t in Set.Ioo (0 : ℝ) 1, g t = ∫ t in (0 : ℝ)..1, g t := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]

/-- Sharp 2D error bound $\frac{L_x h_x + L_y h_y}{2}$ for the Cartesian-product composite
intermediate-point quadrature rule on $(0, 1) \times (0, 1)$. -/
theorem abs_setIntegral_sub_intermediateQuad2D_le_half
    {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {x : Fin Nx → ℝ} {y : Fin Ny → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ i : Fin Nx, x i ∈ Set.Ioo (0 : ℝ) 1)
    (hy_mono : StrictMono y) (hy_mem : ∀ j : Fin Ny, y j ∈ Set.Ioo (0 : ℝ) 1)
    {I : ℝ × ℝ → ℝ} {Lx Ly hx hy : ℝ}
    (hLx : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |I (s₁, t) - I (s₂, t)| ≤ Lx * |s₁ - s₂|)
    (hLy : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1,
      ∀ t₂ ∈ Set.Icc (0 : ℝ) 1, |I (s, t₁) - I (s, t₂)| ≤ Ly * |t₁ - t₂|)
    (hx_bound : ∀ i : Fin Nx, intermediateWeight x i ≤ hx)
    (hy_bound : ∀ j : Fin Ny, intermediateWeight y j ≤ hy) :
    |(∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, I p) - intermediateQuad2D I x y| ≤
      (Lx * hx + Ly * hy) / 2 := by
  have hLx0 : 0 ≤ Lx := by
    have h01 := hLx 0 (by norm_num) 1 (by norm_num) 0 (by norm_num)
    norm_num at h01
    exact (abs_nonneg _).trans h01
  have hcont_I : ContinuousOn I (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hLy0 : 0 ≤ Ly := by
      have h01 := hLy 0 (by norm_num) 0 (by norm_num) 1 (by norm_num)
      norm_num at h01
      exact (abs_nonneg _).trans h01
    have hlip : LipschitzOnWith ⟨Lx + Ly, add_nonneg hLx0 hLy0⟩ I
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
      rw [Real.dist_eq]
      have h1 : |I p - I (q.1, p.2)| ≤ Lx * |p.1 - q.1| := hLx p.1 hp.1 q.1 hq.1 p.2 hp.2
      have h2 : |I (q.1, p.2) - I q| ≤ Ly * |p.2 - q.2| := hLy q.1 hq.1 p.2 hp.2 q.2 hq.2
      have hd1 : |p.1 - q.1| ≤ dist p q :=
        (Real.dist_eq _ _).symm.trans_le (le_max_left _ _)
      have hd2 : |p.2 - q.2| ≤ dist p q :=
        (Real.dist_eq _ _).symm.trans_le (le_max_right _ _)
      calc |I p - I q|
          ≤ |I p - I (q.1, p.2)| + |I (q.1, p.2) - I q| := abs_sub_le _ _ _
        _ ≤ Lx * |p.1 - q.1| + Ly * |p.2 - q.2| := add_le_add h1 h2
        _ ≤ Lx * dist p q + Ly * dist p q :=
            add_le_add (mul_le_mul_of_nonneg_left hd1 hLx0) (mul_le_mul_of_nonneg_left hd2 hLy0)
        _ = (Lx + Ly) * dist p q := by ring
    exact hlip.continuousOn
  have hint_I : IntegrableOn I (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (volume.prod volume) := by
    have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.prod isCompact_Icc
    have hint_Icc := hcont_I.integrableOn_compact (μ := (volume : Measure (ℝ × ℝ))) hcomp
    rw [← Measure.volume_eq_prod]
    exact hint_Icc.mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  let J : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..1, I (s, t)
  let Qy : ℝ → ℝ := fun s ↦ intermediateQuad1D (fun t ↦ I (s, t)) y
  have hprod_eq : ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, I p = ∫ s in (0 : ℝ)..1, J s := by
    have houter : ∫ s in Set.Ioo (0 : ℝ) 1, ∫ t in Set.Ioo (0 : ℝ) 1, I (s, t) =
        ∫ s in Set.Ioo (0 : ℝ) 1, J s :=
      setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ setIntegral_Ioo_unit_eq_intervalIntegral
    rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod I hint_I, houter,
      setIntegral_Ioo_unit_eq_intervalIntegral]
  have hJ_lip : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
      |J s₁ - J s₂| ≤ Lx * |s₁ - s₂| := by
    intro s₁ hs₁ s₂ hs₂
    have hi₁ : IntervalIntegrable (fun t ↦ I (s₁, t)) volume 0 1 := by
      have hc := continuousOn_of_lip_Icc (hLy s₁ hs₁)
      rw [← uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hc
      exact hc.intervalIntegrable
    have hi₂ : IntervalIntegrable (fun t ↦ I (s₂, t)) volume 0 1 := by
      have hc := continuousOn_of_lip_Icc (hLy s₂ hs₂)
      rw [← uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hc
      exact hc.intervalIntegrable
    rw [show J s₁ - J s₂ = ∫ t in (0 : ℝ)..1, (I (s₁, t) - I (s₂, t)) by
        exact (intervalIntegral.integral_sub hi₁ hi₂).symm]
    calc |∫ t in (0 : ℝ)..1, (I (s₁, t) - I (s₂, t))|
        ≤ ∫ t in (0 : ℝ)..1, |I (s₁, t) - I (s₂, t)| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ _ in (0 : ℝ)..1, (Lx * |s₁ - s₂|) :=
          intervalIntegral.integral_mono_on (by norm_num) (hi₁.sub hi₂).abs
            intervalIntegrable_const (fun t ht ↦ hLx s₁ hs₁ s₂ hs₂ t ht)
      _ = Lx * |s₁ - s₂| := by simp
  have hQy_lip : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
      |Qy s₁ - Qy s₂| ≤ Lx * |s₁ - s₂| := by
    intro s₁ hs₁ s₂ hs₂
    simp only [Qy, intermediateQuad1D_def, ← Finset.sum_sub_distrib]
    calc |∑ j : Fin Ny, (intermediateWeight y j * I (s₁, y j) -
            intermediateWeight y j * I (s₂, y j))|
        ≤ ∑ j : Fin Ny, |intermediateWeight y j * (I (s₁, y j) - I (s₂, y j))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun j _ ↦ by ring_nf
      _ ≤ ∑ j : Fin Ny, intermediateWeight y j * (Lx * |s₁ - s₂|) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (intermediateWeight_nonneg hy_mono hy_mem j)]
          exact mul_le_mul_of_nonneg_left
            (hLx s₁ hs₁ s₂ hs₂ (y j) (Ioo_subset_Icc_self (hy_mem j)))
            (intermediateWeight_nonneg hy_mono hy_mem j)
      _ = Lx * |s₁ - s₂| := by rw [← Finset.sum_mul, sum_intermediateWeight, one_mul]
  have hJ_int : IntervalIntegrable J volume 0 1 := by
    have hc := continuousOn_of_lip_Icc hJ_lip
    rw [← uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hc
    exact hc.intervalIntegrable
  have hQy_int : IntervalIntegrable Qy volume 0 1 := by
    have hc := continuousOn_of_lip_Icc hQy_lip
    rw [← uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hc
    exact hc.intervalIntegrable
  have h_err1 : |(∫ s in (0 : ℝ)..1, J s) - (∫ s in (0 : ℝ)..1, Qy s)| ≤ Ly * hy / 2 := by
    rw [← intervalIntegral.integral_sub hJ_int hQy_int]
    calc |∫ s in (0 : ℝ)..1, (J s - Qy s)|
        ≤ ∫ s in (0 : ℝ)..1, |J s - Qy s| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ _ in (0 : ℝ)..1, (Ly * hy / 2) :=
          intervalIntegral.integral_mono_on (by norm_num) (hJ_int.sub hQy_int).abs
            intervalIntegrable_const fun s hs ↦
              abs_integral_sub_intermediateQuad1D_le_half hy_mono hy_mem (hLy s hs) hy_bound
      _ = Ly * hy / 2 := by simp
  have h_err2 : |(∫ s in (0 : ℝ)..1, Qy s) - intermediateQuad2D I x y| ≤ Lx * hx / 2 := by
    rw [intermediateQuad2D_eq_iterated]
    exact abs_integral_sub_intermediateQuad1D_le_half hx_mono hx_mem hQy_lip hx_bound
  rw [hprod_eq]
  calc |(∫ s in (0 : ℝ)..1, J s) - intermediateQuad2D I x y|
      ≤ |(∫ s in (0 : ℝ)..1, J s) - (∫ s in (0 : ℝ)..1, Qy s)| +
          |(∫ s in (0 : ℝ)..1, Qy s) - intermediateQuad2D I x y| := abs_sub_le _ _ _
    _ ≤ Ly * hy / 2 + Lx * hx / 2 := add_le_add h_err1 h_err2
    _ = (Lx * hx + Ly * hy) / 2 := by ring

/-- 2D coordinatewise Lipschitz error bound on $(0, 1) \times (0, 1)$:
$\left|\int_{(0,1) \times (0,1)} I(p)\,dp - Q_{N_x, N_y}(I; x, y)\right| \le L_x h_x + L_y h_y$. -/
theorem abs_setIntegral_sub_intermediateQuad2D_le_of_lip
    {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {x : Fin Nx → ℝ} {y : Fin Ny → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ i : Fin Nx, x i ∈ Set.Ioo (0 : ℝ) 1)
    (hy_mono : StrictMono y) (hy_mem : ∀ j : Fin Ny, y j ∈ Set.Ioo (0 : ℝ) 1)
    {I : ℝ × ℝ → ℝ} {Lx Ly hx hy : ℝ}
    (hLx : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |I (s₁, t) - I (s₂, t)| ≤ Lx * |s₁ - s₂|)
    (hLy : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1,
      ∀ t₂ ∈ Set.Icc (0 : ℝ) 1, |I (s, t₁) - I (s, t₂)| ≤ Ly * |t₁ - t₂|)
    (hx_bound : ∀ i : Fin Nx, intermediateWeight x i ≤ hx)
    (hy_bound : ∀ j : Fin Ny, intermediateWeight y j ≤ hy) :
    |(∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, I p) - intermediateQuad2D I x y| ≤
      Lx * hx + Ly * hy := by
  have hLx0 : 0 ≤ Lx := by
    have h01 := hLx 0 (by norm_num) 1 (by norm_num) 0 (by norm_num)
    norm_num at h01
    exact (abs_nonneg _).trans h01
  have hLy0 : 0 ≤ Ly := by
    have h01 := hLy 0 (by norm_num) 0 (by norm_num) 1 (by norm_num)
    norm_num at h01
    exact (abs_nonneg _).trans h01
  have hhx0 : 0 ≤ hx := (intermediateWeight_nonneg hx_mono hx_mem 0).trans (hx_bound 0)
  have hhy0 : 0 ≤ hy := (intermediateWeight_nonneg hy_mono hy_mem 0).trans (hy_bound 0)
  have hnonneg : 0 ≤ Lx * hx + Ly * hy := add_nonneg (mul_nonneg hLx0 hhx0) (mul_nonneg hLy0 hhy0)
  exact (abs_setIntegral_sub_intermediateQuad2D_le_half hx_mono hx_mem hy_mono hy_mem
    hLx hLy hx_bound hy_bound).trans (by linarith)

/-- Isotropic Lipschitz error bound on $(0, 1) \times (0, 1)$ when
$|I(p) - I(q)| \le L \cdot \mathrm{dist}(p, q)$ on $[0, 1] \times [0, 1]$. -/
theorem abs_setIntegral_sub_intermediateQuad2D_le_of_dist_lip
    {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {x : Fin Nx → ℝ} {y : Fin Ny → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ i : Fin Nx, x i ∈ Set.Ioo (0 : ℝ) 1)
    (hy_mono : StrictMono y) (hy_mem : ∀ j : Fin Ny, y j ∈ Set.Ioo (0 : ℝ) 1)
    {I : ℝ × ℝ → ℝ} {L hx hy : ℝ}
    (hL : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, |I p - I q| ≤ L * dist p q)
    (hx_bound : ∀ i : Fin Nx, intermediateWeight x i ≤ hx)
    (hy_bound : ∀ j : Fin Ny, intermediateWeight y j ≤ hy) :
    |(∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, I p) - intermediateQuad2D I x y| ≤
      L * (hx + hy) := by
  have hLx : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |I (s₁, t) - I (s₂, t)| ≤ L * |s₁ - s₂| :=
    fun s₁ hs₁ s₂ hs₂ t ht ↦ by
      simpa [Real.dist_eq] using hL (s₁, t) ⟨hs₁, ht⟩ (s₂, t) ⟨hs₂, ht⟩
  have hLy : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1,
      ∀ t₂ ∈ Set.Icc (0 : ℝ) 1, |I (s, t₁) - I (s, t₂)| ≤ L * |t₁ - t₂| :=
    fun s hs t₁ ht₁ t₂ ht₂ ↦ by
      simpa [Real.dist_eq] using hL (s, t₁) ⟨hs, ht₁⟩ (s, t₂) ⟨hs, ht₂⟩
  exact (abs_setIntegral_sub_intermediateQuad2D_le_of_lip hx_mono hx_mem hy_mono hy_mem
    hLx hLy hx_bound hy_bound).trans_eq (by ring)

/-! ### Erratum 2: Algorithm 2 Indexing Discrepancy and Uniform Convergence Witness -/

/-- Shifted 1-based midpoint interface formula transcribed into 0-based `Fin` indexing (setting the
ungenerated sentinel $x_0 = 0$): for `x : Fin N → ℝ` representing $(x_1, \dots, x_N)$, defines
$m_0 = 0$, $m_i = (x_{i-1} + x_i) / 2$ for $1 \le i \le N - 1$, and $m_N = 1$ (with `0 ↦ 0` taking
precedence when $N = 0$). -/
def literalPaperInterface {N : ℕ} (x : Fin N → ℝ) (k : Fin (N + 1)) : ℝ :=
  if hk0 : k.1 = 0 then 0
  else if hkN : k.1 = N then 1
  else if hk1 : k.1 = 1 then (0 + x ⟨0, by have := k.2; omega⟩) / 2
  else (x ⟨k.1 - 2, by have := k.2; omega⟩ + x ⟨k.1 - 1, by have := k.2; omega⟩) / 2

/-- Quadrature weights $\omega_i = m_i - m_{i-1}$ induced by `literalPaperInterface`. -/
def literalPaperWeight {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  literalPaperInterface x i.succ - literalPaperInterface x i.castSucc

/-- 1D quadrature sum induced by `literalPaperInterface` and `literalPaperWeight`. -/
def literalPaperQuad1D {N : ℕ} (I : ℝ → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, literalPaperWeight x i * I (x i)

/-- For every $N \ge 2$ and every sorted node family $x : \mathrm{Fin}\,N \to (0, 1)$,
`literalPaperInterface` violates first-panel containment: $x_0 \notin [m_0, m_1]$. -/
theorem literalPaperInterface_not_mem_first_panel {N : ℕ} (hN : 2 ≤ N) {x : Fin N → ℝ}
    (hx_mem : ∀ i : Fin N, x i ∈ Set.Ioo (0 : ℝ) 1) :
    x ⟨0, by omega⟩ ∉
      Set.Icc (literalPaperInterface x 0) (literalPaperInterface x ⟨1, by omega⟩) := by
  have hm0 : literalPaperInterface x 0 = 0 := by simp [literalPaperInterface]
  have hm1 : literalPaperInterface x ⟨1, by omega⟩ = x ⟨0, by omega⟩ / 2 := by
    rw [literalPaperInterface]
    have hN1 : (1 : ℕ) ≠ N := by omega
    simp [hN1]
  rw [hm0, hm1, Set.mem_Icc, not_and]
  intro _
  have hx0 : 0 < x ⟨0, by omega⟩ := (hx_mem ⟨0, by omega⟩).1
  linarith

/-- **Shifted midpoint-indexing counterexample**: for $N = 2$ and $x = ![1/3, 2/3]$, the node
family satisfies `StrictMono x` and `∀ i, x i ∈ Set.Ioo (0 : ℝ) 1`, yet `literalPaperInterface`
places `x 0` outside `[m 0, m 1]` and gives quadrature value `11 / 18 ≠ 1 / 2 = ∫ t in 0..1, t`,
whereas the repaired rule `intermediateQuad1D` satisfies panel containment and equals `1 / 2`. -/
theorem erratum2_counterexample :
    let x : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    StrictMono x ∧
      (∀ i : Fin 2, x i ∈ Set.Ioo (0 : ℝ) 1) ∧
      x 0 ∉ Set.Icc (literalPaperInterface x 0) (literalPaperInterface x 1) ∧
      literalPaperQuad1D id x = 11 / 18 ∧
      literalPaperQuad1D id x ≠ ∫ t in (0 : ℝ)..1, t ∧
      intermediateQuad1D id x = 1 / 2 ∧
      intermediateQuad1D id x = ∫ t in (0 : ℝ)..1, t ∧
      (∀ i : Fin 2,
        x i ∈ Set.Ioo (intermediateInterface x i.castSucc) (intermediateInterface x i.succ)) := by
  intro x
  have hx_mono : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x]
    norm_num
  have hx_mem : ∀ i : Fin 2, x i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i
    fin_cases i <;> simp [x] <;> norm_num
  have hint_id : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
    rw [integral_id]
    norm_num
  have hlit_not : x 0 ∉ Set.Icc (literalPaperInterface x 0) (literalPaperInterface x 1) := by
    simpa using literalPaperInterface_not_mem_first_panel (N := 2) le_rfl hx_mem
  have hlit_val : literalPaperQuad1D id x = 11 / 18 := by
    simp only [literalPaperQuad1D, literalPaperWeight, Fin.sum_univ_two, id_eq]
    have hm0 : literalPaperInterface x (0 : Fin 2).castSucc = 0 := by
      simp [literalPaperInterface]
    have hm1 : literalPaperInterface x (0 : Fin 2).succ = 1 / 6 := by
      simp [literalPaperInterface, x]
      norm_num
    have hm1' : literalPaperInterface x (1 : Fin 2).castSucc = 1 / 6 := by
      simp [literalPaperInterface, x]
      norm_num
    have hm2 : literalPaperInterface x (1 : Fin 2).succ = 1 := by
      simp [literalPaperInterface]
    rw [hm0, hm1, hm1', hm2]
    norm_num [x]
  have hrep_val : intermediateQuad1D id x = 1 / 2 := by
    simp only [intermediateQuad1D_def, intermediateWeight_def, Fin.sum_univ_two, id_eq]
    have hm0 : intermediateInterface x (0 : Fin 2).castSucc = 0 := by
      simp [intermediateInterface_def]
    have hm1 : intermediateInterface x (0 : Fin 2).succ = 1 / 2 := by
      rw [intermediateInterface_succ_of_lt x 0 (by decide)]
      norm_num [x]
    have hm1' : intermediateInterface x (1 : Fin 2).castSucc = 1 / 2 := by
      have hcast : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
      rw [hcast, hm1]
    have hm2 : intermediateInterface x (1 : Fin 2).succ = 1 := by
      have hsucc : (1 : Fin 2).succ = Fin.last 2 := rfl
      rw [hsucc, intermediateInterface_last]
    rw [hm0, hm1, hm1', hm2]
    norm_num [x]
  refine ⟨hx_mono, hx_mem, hlit_not, hlit_val, ?_, hrep_val, ?_, ?_⟩
  · rw [hlit_val, hint_id]
    norm_num
  · rw [hrep_val, hint_id]
  · exact node_mem_Ioo_intermediateInterface hx_mono hx_mem

/-- Uniform interior nodes $x_i = (i + 1) / (N + 1) \in (0, 1)$ for $i \in \mathrm{Fin}\,N$. -/
def uniformInteriorNodes (N : ℕ) (i : Fin N) : ℝ :=
  ((i.1 : ℝ) + 1) / ((N : ℝ) + 1)

theorem uniformInteriorNodes_def (N : ℕ) (i : Fin N) :
    uniformInteriorNodes N i = ((i.1 : ℝ) + 1) / ((N : ℝ) + 1) := rfl

/-- Uniform interior nodes `uniformInteriorNodes N` are strictly increasing on `Fin N`. -/
theorem uniformInteriorNodes_strictMono (N : ℕ) : StrictMono (uniformInteriorNodes N) := by
  intro i j hij
  simp only [uniformInteriorNodes_def]
  have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  exact div_lt_div_of_pos_right (by exact_mod_cast Nat.add_lt_add_right hij 1) hden

/-- Every uniform interior node `uniformInteriorNodes N i` lies in $(0, 1)$. -/
theorem uniformInteriorNodes_mem_Ioo (N : ℕ) (i : Fin N) :
    uniformInteriorNodes N i ∈ Set.Ioo (0 : ℝ) 1 := by
  simp only [uniformInteriorNodes_def, Set.mem_Ioo]
  have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  refine ⟨div_pos (by positivity) hden, (div_lt_one hden).mpr ?_⟩
  have hi : i.1 + 1 < N + 1 := Nat.add_lt_add_right i.2 1
  exact_mod_cast hi

/-- For every $N \ge 1$, all quadrature weights on uniform interior nodes satisfy
$\omega_i \le 2 / (N + 1)$. -/
theorem intermediateWeight_uniformInteriorNodes_le (N : ℕ) [NeZero N] (i : Fin N) :
    intermediateWeight (uniformInteriorNodes N) i ≤ 2 / ((N : ℝ) + 1) := by
  have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [intermediateWeight_def]
  have hright : intermediateInterface (uniformInteriorNodes N) i.succ ≤
      ((i.1 : ℝ) + 2) / ((N : ℝ) + 1) := by
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i.2) with hlt | heq
    · rw [intermediateInterface_succ_of_lt _ i hlt]
      simp only [uniformInteriorNodes_def, Nat.cast_add, Nat.cast_one]
      have hmid : (((i.1 : ℝ) + 1) / ((N : ℝ) + 1) + ((i.1 : ℝ) + 1 + 1) / ((N : ℝ) + 1)) / 2 =
          ((i.1 : ℝ) + 3 / 2) / ((N : ℝ) + 1) := by ring
      rw [hmid, div_le_div_iff_of_pos_right hden]
      linarith
    · have hsucc : i.succ = Fin.last N := Fin.ext (by simpa [Fin.val_succ] using heq)
      rw [hsucc, intermediateInterface_last, le_div_iff₀ hden]
      have hiN : (i.1 : ℝ) + 1 = N := by exact_mod_cast heq
      linarith
  have hleft : ((i.1 : ℝ)) / ((N : ℝ) + 1) ≤
      intermediateInterface (uniformInteriorNodes N) i.castSucc := by
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have hcast : i.castSucc = 0 := Fin.ext (by simp [hi0])
      rw [hcast, intermediateInterface_zero, hi0, Nat.cast_zero, zero_div]
    · rw [intermediateInterface_of_pos_of_lt _ i.castSucc (by simp [hipos]) (by simp [i.2])]
      simp only [uniformInteriorNodes_def, Fin.val_castSucc]
      have hi1 : ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1 := by
        exact_mod_cast Nat.cast_sub hipos
      rw [hi1]
      have hmid : (((i.1 : ℝ) - 1 + 1) / ((N : ℝ) + 1) + ((i.1 : ℝ) + 1) / ((N : ℝ) + 1)) / 2 =
          ((i.1 : ℝ) + 1 / 2) / ((N : ℝ) + 1) := by ring
      rw [hmid, div_le_div_iff_of_pos_right hden]
      linarith
  calc intermediateInterface (uniformInteriorNodes N) i.succ -
        intermediateInterface (uniformInteriorNodes N) i.castSucc
      ≤ ((i.1 : ℝ) + 2) / ((N : ℝ) + 1) - ((i.1 : ℝ)) / ((N : ℝ) + 1) :=
        sub_le_sub hright hleft
    _ = 2 / ((N : ℝ) + 1) := by ring

/-- Explicit $O(1/N)$ convergence rate on uniform interior nodes for $L$-Lipschitz integrands on
$[0, 1]$: for every $N \ge 1$,
$\left|\int_0^1 I(t)\,dt - Q_N(I; x^{\mathrm{unif}})\right| \le 2 L / (N + 1)$. -/
theorem abs_integral_sub_intermediateQuad1D_uniform_le_of_lip {I : ℝ → ℝ} {L : ℝ}
    (hL : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |I s - I t| ≤ L * |s - t|)
    (N : ℕ) [NeZero N] :
    |(∫ t in (0 : ℝ)..1, I t) - intermediateQuad1D I (uniformInteriorNodes N)| ≤
      L * (2 / ((N : ℝ) + 1)) :=
  abs_integral_sub_intermediateQuad1D_le_of_lip (uniformInteriorNodes_strictMono N)
    (uniformInteriorNodes_mem_Ioo N) hL (intermediateWeight_uniformInteriorNodes_le N)

/-- Convergence of the 1D composite intermediate-point quadrature rule on uniform interior nodes
for every $L$-Lipschitz integrand on $[0, 1]$. -/
theorem tendsto_intermediateQuad1D_uniform_of_lip {I : ℝ → ℝ} {L : ℝ}
    (hL : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |I s - I t| ≤ L * |s - t|) :
    Filter.Tendsto (fun N : ℕ ↦ intermediateQuad1D I (uniformInteriorNodes N))
      Filter.atTop (nhds (∫ t in (0 : ℝ)..1, I t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ N in Filter.atTop,
      ‖intermediateQuad1D I (uniformInteriorNodes N) - ∫ t in (0 : ℝ)..1, I t‖ ≤
        (2 * L) * (1 / ((N : ℝ) + 1)) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have : NeZero N := ⟨by omega⟩
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (abs_integral_sub_intermediateQuad1D_uniform_le_of_lip hL N).trans_eq (by ring)
  have hlim : Filter.Tendsto (fun N : ℕ ↦ (2 * L) * (1 / ((N : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_const_nhds (x := 2 * L)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound

/-- Convergence of the 1D composite intermediate-point quadrature rule on uniform interior nodes
for every continuous integrand on $[0, 1]$. -/
theorem tendsto_intermediateQuad1D_uniform_of_continuousOn {I : ℝ → ℝ}
    (hI : ContinuousOn I (Set.Icc (0 : ℝ) 1)) :
    Filter.Tendsto (fun N : ℕ ↦ intermediateQuad1D I (uniformInteriorNodes N))
      Filter.atTop (nhds (∫ t in (0 : ℝ)..1, I t)) := by
  have hunif : UniformContinuousOn I (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hI
  rw [Metric.uniformContinuousOn_iff] at hunif
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := hunif (ε / 2) (by linarith)
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (by positivity : 0 < δ / 2)
  refine ⟨N₀ + 1, fun N hN ↦ ?_⟩
  have hNe : NeZero N := ⟨by omega⟩
  have hint : IntervalIntegrable I volume 0 1 := by
    rw [← uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hI
    exact hI.intervalIntegrable
  have hstep : 2 / ((N : ℝ) + 1) < δ := by
    have h1 : 1 / ((N₀ : ℝ) + 1) < δ / 2 := hN₀
    have h2 : (N₀ : ℝ) + 1 ≤ (N : ℝ) + 1 := by
      have hnat : N₀ + 1 ≤ N + 1 := Nat.le_trans hN (Nat.le_succ N)
      exact_mod_cast hnat
    have h3 : 1 / ((N : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) h2
    have hmul : 2 / ((N : ℝ) + 1) = 2 * (1 / ((N : ℝ) + 1)) := by ring
    linarith
  have hx_mono := uniformInteriorNodes_strictMono N
  have hx_mem := uniformInteriorNodes_mem_Ioo N
  rw [Real.dist_eq, abs_sub_comm, integral_eq_sum_intermediateInterface hx_mono hx_mem hint,
    intermediateQuad1D_def, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
  have hpanel_le : ∀ i : Fin N,
      |(∫ t in (intermediateInterface (uniformInteriorNodes N) i.castSucc)..
          (intermediateInterface (uniformInteriorNodes N) i.succ), I t) -
          intermediateWeight (uniformInteriorNodes N) i * I (uniformInteriorNodes N i)| ≤
        intermediateWeight (uniformInteriorNodes N) i * (ε / 2) := by
    intro i
    set x := uniformInteriorNodes N
    set m := intermediateInterface x i.castSucc
    set M := intermediateInterface x i.succ
    have hm_mem : m ∈ Set.Icc (0 : ℝ) 1 := intermediateInterface_mem_Icc hx_mono hx_mem i.castSucc
    have hM_mem : M ∈ Set.Icc (0 : ℝ) 1 := intermediateInterface_mem_Icc hx_mono hx_mem i.succ
    have hmM : m ≤ M := (strictMono_intermediateInterface hx_mono hx_mem Fin.castSucc_lt_succ).le
    have hint_panel : IntervalIntegrable I volume m M := by
      refine hint.mono_set ?_
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact uIcc_subset_Icc hm_mem hM_mem
    have hsub_eq : (∫ t in m..M, I t) - intermediateWeight x i * I (x i) =
        ∫ t in m..M, (I t - I (x i)) := by
      rw [intervalIntegral.integral_sub hint_panel intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, intermediateWeight_def]
    rw [hsub_eq]
    have hpt : ∀ t ∈ Set.Icc m M, |I t - I (x i)| ≤ ε / 2 := by
      intro t ht
      have hmx : m ≤ x i := (intermediateInterface_castSucc_lt_node hx_mono hx_mem i).le
      have hxM : x i ≤ M := (node_lt_intermediateInterface_succ hx_mono hx_mem i).le
      have hdist : dist t (x i) < δ := by
        rw [Real.dist_eq, abs_lt]
        have hw : M - m ≤ 2 / ((N : ℝ) + 1) := intermediateWeight_uniformInteriorNodes_le N i
        constructor <;> linarith [ht.1, ht.2]
      exact (hδ t ⟨hm_mem.1.trans ht.1, ht.2.trans hM_mem.2⟩ (x i)
        (Ioo_subset_Icc_self (hx_mem i)) hdist).le
    calc |∫ t in m..M, (I t - I (x i))|
        ≤ ∫ t in m..M, |I t - I (x i)| := intervalIntegral.abs_integral_le_integral_abs hmM
      _ ≤ ∫ _ in m..M, (ε / 2) :=
          intervalIntegral.integral_mono_on hmM (hint_panel.sub intervalIntegrable_const).abs
            intervalIntegrable_const hpt
      _ = intermediateWeight x i * (ε / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, intermediateWeight_def]
  calc ∑ i : Fin N,
        |(∫ t in (intermediateInterface (uniformInteriorNodes N) i.castSucc)..
            (intermediateInterface (uniformInteriorNodes N) i.succ), I t) -
            intermediateWeight (uniformInteriorNodes N) i * I (uniformInteriorNodes N i)|
      ≤ ∑ i : Fin N, intermediateWeight (uniformInteriorNodes N) i * (ε / 2) :=
        Finset.sum_le_sum fun i _ ↦ hpanel_le i
    _ = ε / 2 := by rw [← Finset.sum_mul, sum_intermediateWeight, one_mul]
    _ < ε := by linarith

private theorem intermediateWeight_fin2_zero (x : Fin 2 → ℝ) :
    intermediateWeight x 0 = (x 0 + x 1) / 2 := by
  have hm0 : intermediateInterface x (0 : Fin 2).castSucc = 0 := by
    simp [intermediateInterface_def]
  have hm1 : intermediateInterface x (0 : Fin 2).succ = (x 0 + x 1) / 2 := by
    have h1 : (⟨(0 : Fin 2).1 + 1, by decide⟩ : Fin 2) = 1 := rfl
    rw [intermediateInterface_succ_of_lt x 0 (by decide), h1]
  rw [intermediateWeight_def, hm0, hm1, sub_zero]

private theorem intermediateWeight_fin2_one (x : Fin 2 → ℝ) :
    intermediateWeight x 1 = 1 - (x 0 + x 1) / 2 := by
  have hm1 : intermediateInterface x (1 : Fin 2).castSucc = (x 0 + x 1) / 2 := by
    have hcast : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
    have h1 : (⟨(0 : Fin 2).1 + 1, by decide⟩ : Fin 2) = 1 := rfl
    rw [hcast, intermediateInterface_succ_of_lt x 0 (by decide), h1]
  have hm2 : intermediateInterface x (1 : Fin 2).succ = 1 := by
    have hsucc : (1 : Fin 2).succ = Fin.last 2 := rfl
    rw [hsucc, intermediateInterface_last]
  rw [intermediateWeight_def, hm1, hm2]

/-- Non-degenerate 2D witness verifying joint consistency of the 2D quadrature hypotheses and
error bound on non-uniform nodes `x = ![1 / 3, 2 / 3]` and `y = ![1 / 5, 3 / 5]`. -/
theorem intermediateQuad2D_nondegenerate_witness :
    let x : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let y : Fin 2 → ℝ := ![1 / 5, 3 / 5]
    let I : ℝ × ℝ → ℝ := fun p ↦ p.1 + 2 * p.2
    StrictMono x ∧ (∀ i : Fin 2, x i ∈ Set.Ioo (0 : ℝ) 1) ∧
      StrictMono y ∧ (∀ j : Fin 2, y j ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ i : Fin 2, 0 < intermediateWeight x i) ∧
      (∀ i : Fin 2, ∀ j : Fin 2, 0 < intermediateWeight2D x y i j) ∧
      ∑ i : Fin 2, ∑ j : Fin 2, intermediateWeight2D x y i j = 1 ∧
      intermediateQuad2D (fun _ ↦ 3) x y = 3 ∧
      intermediateQuad2D I x y = 69 / 50 ∧
      |(∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, I p) - intermediateQuad2D I x y| ≤
        1 * (1 / 2) + 2 * (3 / 5) := by
  intro x y I
  have hx_mono : StrictMono x := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [x]; norm_num
  have hx_mem : ∀ i : Fin 2, x i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i; fin_cases i <;> simp [x] <;> norm_num
  have hy_mono : StrictMono y := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [y]; norm_num
  have hy_mem : ∀ j : Fin 2, y j ∈ Set.Ioo (0 : ℝ) 1 := by
    intro j; fin_cases j <;> simp [y] <;> norm_num
  have hwx0 : intermediateWeight x 0 = 1 / 2 := by
    rw [intermediateWeight_fin2_zero]; norm_num [x]
  have hwx1 : intermediateWeight x 1 = 1 / 2 := by
    rw [intermediateWeight_fin2_one]; norm_num [x]
  have hwy0 : intermediateWeight y 0 = 2 / 5 := by
    rw [intermediateWeight_fin2_zero]; norm_num [y]
  have hwy1 : intermediateWeight y 1 = 3 / 5 := by
    rw [intermediateWeight_fin2_one]; norm_num [y]
  have hwx : ∀ i : Fin 2, intermediateWeight x i ≤ 1 / 2 := by
    intro i; fin_cases i <;> simp [hwx0, hwx1]
  have hwy : ∀ j : Fin 2, intermediateWeight y j ≤ 3 / 5 := by
    intro j; fin_cases j <;> simp [hwy0, hwy1]; norm_num
  have hQ_val : intermediateQuad2D I x y = 69 / 50 := by
    simp only [intermediateQuad2D_def, intermediateWeight2D_def, Fin.sum_univ_two, I,
      hwx0, hwx1, hwy0, hwy1, x, y]
    norm_num
  have hLx : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |I (s₁, t) - I (s₂, t)| ≤ 1 * |s₁ - s₂| := by
    intro s₁ _ s₂ _ t _
    simp [I]
  have hLy : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1,
      ∀ t₂ ∈ Set.Icc (0 : ℝ) 1, |I (s, t₁) - I (s, t₂)| ≤ 2 * |t₁ - t₂| := by
    intro s _ t₁ _ t₂ _
    simp only [I, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rfl
  exact ⟨hx_mono, hx_mem, hy_mono, hy_mem, intermediateWeight_pos hx_mono hx_mem,
    intermediateWeight2D_pos hx_mono hx_mem hy_mono hy_mem, sum_intermediateWeight2D x y,
    intermediateQuad2D_const 3 x y, hQ_val,
    abs_setIntegral_sub_intermediateQuad2D_le_of_lip hx_mono hx_mem hy_mono hy_mem
      hLx hLy hwx hwy⟩

end Papers.arxiv_2211_03627
