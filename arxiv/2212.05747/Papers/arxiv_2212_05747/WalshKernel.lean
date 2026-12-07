module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Pillichshammer, "Optimal periodic
   $L_2$-discrepancy and diaphony bounds for higher order digital sequences",
   arXiv:2212.05747 (v1), https://arxiv.org/abs/2212.05747. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Discrepancy.FourierRKHS
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.Walsh

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Periodic $L_2$-Discrepancy Kernel and Base-2 Walsh Functions

Normalized periodic $L_2$-discrepancy, Zinterhof diaphony proportionality, base-2 Walsh
functions, dyadic addition, periodic discrepancy kernel $K_1$, and Fourier--Walsh coefficients
$\rho(k, l)$ (Sections 1 and 3 of Pillichshammer, `arXiv:2212.05747v1`).

## Main declarations

- `Papers.arxiv_2212_05747.periodicL2Discrepancy`, `seqPeriodicL2Discrepancy`,
  `periodicL2Discrepancy_eq_diaphony`: normalized periodic $L_2$-discrepancy and exact diaphony
  proportionality (Eq. (1), `main.tex:116–127`).
- `walsh2`, `walsh2Multi`, `IsDyadicRational`, `dyadicAdd`, `dyadicAddVec`,
  `walsh2Multi_dyadicAdd`: base-2 Walsh functions, dyadic rationals, and digit-wise addition
  multiplicativity (Eq. (7), `main.tex:319–321`).
- `kernel1D`, `kernel1D_eq`, `betaFourier`, `rho1D`, `rhoMulti`, `rho1D_eq_tsum_fourier`:
  periodic discrepancy kernel and Fourier--Walsh coefficients.

## Source correspondence

- `main.tex` (`arXiv:2212.05747v1`):
  - Section 1 (lines 97--127, Eq. (1)): `periodicL2Discrepancy`,
    `seqPeriodicL2Discrepancy`, `periodicL2Discrepancy_eq_diaphony`.
  - Section 3 (lines 295--353, Eq. (7)): `walsh2`, `walsh2Multi`, `dyadicAdd`,
    `walsh2Multi_dyadicAdd`, `kernel1D`, `betaFourier`, `rho1D`, `rhoMulti`.

-/

public section

open scoped BigOperators
open MeasureTheory Set

namespace Papers.arxiv_2212_05747

/-- The $d$-dimensional half-open unit cube $[0, 1)^d$. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ j, x j ∈ Set.Ico 0 1}

lemma mem_unitCube {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitCube d ↔ ∀ j, x j ∈ Set.Ico (0 : ℝ) 1 := by rfl

/-! ### 1. Normalized Periodic $L_2$-Discrepancy and Diaphony -/

/-- Normalized periodic $L_2$-discrepancy $L_{2, N}^{\mathrm{per}}(\mathcal{P})$ of an $N$-point
configuration $\mathcal{P} : \mathrm{Fin}\,N \to \mathrm{Fin}\,d \to \mathbb{R}$. -/
noncomputable def periodicL2Discrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  NumberTheory.Discrepancy.l2PeriodicDiscrepancy P / (N : ℝ)

theorem periodicL2Discrepancy_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    periodicL2Discrepancy P = NumberTheory.Discrepancy.l2PeriodicDiscrepancy P / (N : ℝ) := by rfl

/-- Normalized periodic $L_2$-discrepancy of the initial $N$ points $S_0, \dots, S_{N-1}$ of an
infinite sequence $S : \mathbb{N} \to \mathrm{Fin}\,d \to \mathbb{R}$. -/
noncomputable def seqPeriodicL2Discrepancy {d : ℕ} (S : ℕ → Fin d → ℝ) (N : ℕ) : ℝ :=
  periodicL2Discrepancy (fun n : Fin N ↦ S n.1)

theorem seqPeriodicL2Discrepancy_def {d : ℕ} (S : ℕ → Fin d → ℝ) (N : ℕ) :
    seqPeriodicL2Discrepancy S N = periodicL2Discrepancy (fun n : Fin N ↦ S n.1) := by rfl

theorem periodicL2Discrepancy_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    0 ≤ periodicL2Discrepancy P :=
  div_nonneg (NumberTheory.Discrepancy.l2PeriodicDiscrepancy_nonneg P) (Nat.cast_nonneg N)

theorem seqPeriodicL2Discrepancy_nonneg {d : ℕ} (S : ℕ → Fin d → ℝ) (N : ℕ) :
    0 ≤ seqPeriodicL2Discrepancy S N :=
  periodicL2Discrepancy_nonneg _

/-- Squared normalized periodic $L_2$-discrepancy equals the squared unnormalized periodic $L_2$
discrepancy divided by $N^2$. -/
theorem periodicL2Discrepancy_sq {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    (periodicL2Discrepancy P) ^ 2 =
      NumberTheory.Discrepancy.l2PeriodicDiscrepancySq P / (N : ℝ) ^ 2 := by
  rw [periodicL2Discrepancy_def, div_pow, NumberTheory.Discrepancy.l2PeriodicDiscrepancy_sq]

/-- Exact proportionality between normalized periodic $L_2$-discrepancy and Zinterhof diaphony
for nonempty point sets in $[0, 1)^d$. -/
theorem periodicL2Discrepancy_eq_diaphony {d N : ℕ} (hN : 1 ≤ N) {P : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ unitCube d) :
    periodicL2Discrepancy P =
      NumberTheory.Discrepancy.diaphony P / Real.sqrt ((3 : ℝ) ^ d) := by
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [periodicL2Discrepancy_def,
    NumberTheory.Discrepancy.l2PeriodicDiscrepancy_eq_diaphony hN (by simpa [unitCube] using hP)]
  field_simp [hNpos]

/-! ### 2. Base-2 Walsh Functions and Dyadic Addition -/

/-- Univariate base-2 Walsh function $\mathrm{wal}_k(x) \in \{-1, 1\}$. -/
noncomputable def walsh2 (k : ℕ) (x : ℝ) : ℝ :=
  (QMC.walsh 2 k x).re

theorem walsh2_def (k : ℕ) (x : ℝ) : walsh2 k x = (QMC.walsh 2 k x).re := by rfl

/-- Multivariate base-2 Walsh function $\mathrm{wal}_{\mathbf{k}}(\mathbf{x}) =
\prod_{j=1}^d \mathrm{wal}_{k_j}(x_j)$. -/
noncomputable def walsh2Multi {d : ℕ} (k : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, walsh2 (k j) (x j)

theorem walsh2Multi_def {d : ℕ} (k : Fin d → ℕ) (x : Fin d → ℝ) :
    walsh2Multi k x = ∏ j : Fin d, walsh2 (k j) (x j) := by rfl

@[scoped simp, scoped grind =]
theorem walshRoot_two : QMC.walshRoot 2 = -1 := by
  rw [QMC.walshRoot_def]
  have h : 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

private lemma walsh_two_eq_ofReal_pow (k : ℕ) (x : ℝ) :
    QMC.walsh 2 k x =
      (((-1 : ℝ) ^ (∑ j ∈ Finset.range (QMC.digitLen 2 k),
        QMC.digit 2 k j * QMC.realDigit 2 x j) : ℝ) : ℂ) := by
  rw [QMC.walsh_eq_pow_sum (by norm_num) le_rfl x, walshRoot_two]
  push_cast; rfl

theorem walsh_two_eq_ofReal (k : ℕ) (x : ℝ) :
    QMC.walsh 2 k x = (walsh2 k x : ℂ) := by
  rw [walsh2_def, walsh_two_eq_ofReal_pow k x, Complex.ofReal_re]

theorem walshMulti_two_eq_ofReal {d : ℕ} (k : Fin d → ℕ) (x : Fin d → ℝ) :
    QMC.walshMulti 2 k x = (walsh2Multi k x : ℂ) := by
  simp only [QMC.walshMulti_def, walsh2Multi_def, walsh_two_eq_ofReal, Complex.ofReal_prod]

@[simp, grind =]
theorem walsh2_zero (x : ℝ) : walsh2 0 x = 1 := by
  simp [walsh2]

@[simp, grind =]
theorem walsh2Multi_zero {d : ℕ} (x : Fin d → ℝ) : walsh2Multi (0 : Fin d → ℕ) x = 1 := by
  simp [walsh2Multi]

/-- Explicit sign-power representation of `walsh2 k x` from the binary digits of `k` and `x`. -/
theorem walsh2_eq_neg_one_pow (k : ℕ) (x : ℝ) :
    walsh2 k x = (-1 : ℝ) ^ (∑ j ∈ Finset.range (QMC.digitLen 2 k),
      QMC.digit 2 k j * QMC.realDigit 2 x j) := by
  rw [walsh2_def, walsh_two_eq_ofReal_pow k x, Complex.ofReal_re]

/-- Sign-power representation truncated at any `M ≥ QMC.digitLen 2 k`. -/
theorem walsh2_eq_neg_one_pow_of_le {k M : ℕ} (hM : QMC.digitLen 2 k ≤ M) (x : ℝ) :
    walsh2 k x = (-1 : ℝ) ^ (∑ j ∈ Finset.range M, QMC.digit 2 k j * QMC.realDigit 2 x j) := by
  have h := QMC.walsh_eq_prod_of_le (by norm_num : 1 < 2) hM x
  rw [walshRoot_two, Finset.prod_pow_eq_pow_sum] at h
  have h' : QMC.walsh 2 k x =
      (((-1 : ℝ) ^ (∑ j ∈ Finset.range M, QMC.digit 2 k j * QMC.realDigit 2 x j) : ℝ) : ℂ) := by
    rw [h]; push_cast; rfl
  rw [walsh2_def, h', Complex.ofReal_re]

theorem walsh2_abs_eq_one (k : ℕ) (x : ℝ) : |walsh2 k x| = 1 := by
  rw [walsh2_eq_neg_one_pow, abs_pow, abs_neg, abs_one, one_pow]

theorem walsh2_sq_eq_one (k : ℕ) (x : ℝ) : walsh2 k x ^ 2 = 1 := by
  rw [walsh2_eq_neg_one_pow, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

theorem walsh2Multi_abs_eq_one {d : ℕ} (k : Fin d → ℕ) (x : Fin d → ℝ) :
    |walsh2Multi k x| = 1 := by
  rw [walsh2Multi_def, Finset.abs_prod]
  exact Finset.prod_eq_one fun j _ ↦ walsh2_abs_eq_one (k j) (x j)

theorem walsh2Multi_sq_eq_one {d : ℕ} (k : Fin d → ℕ) (x : Fin d → ℝ) :
    walsh2Multi k x ^ 2 = 1 := by
  rw [← sq_abs, walsh2Multi_abs_eq_one, one_pow]

theorem walsh2_eq_walsh2_of_realDigit_eq {k : ℕ} {x y : ℝ}
    (h : ∀ j < QMC.digitLen 2 k, QMC.realDigit 2 x j = QMC.realDigit 2 y j) :
    walsh2 k x = walsh2 k y := by
  rw [walsh2_eq_neg_one_pow, walsh2_eq_neg_one_pow]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.1 hj)]

/-- Orthonormality of base-2 Walsh functions on $[0, 1]$. -/
theorem walsh2_orthonormal (k l : ℕ) :
    ∫ x in (0 : ℝ)..1, walsh2 k x * walsh2 l x = if k = l then 1 else 0 := by
  have h := QMC.walsh_orthonormal (by norm_num : 1 < 2) k l
  have hint : ∀ x : ℝ, QMC.walsh 2 k x * star (QMC.walsh 2 l x) =
      ((walsh2 k x * walsh2 l x : ℝ) : ℂ) := fun x ↦ by
    rw [walsh_two_eq_ofReal k x, walsh_two_eq_ofReal l x]
    simp [← Complex.ofReal_mul]
  simp_rw [hint, intervalIntegral.integral_ofReal] at h
  have hre := congr_arg Complex.re h
  rw [Complex.ofReal_re] at hre
  rw [hre]
  split_ifs <;> simp

/-- Constancy of `walsh2 k` on dyadic intervals $[c / 2^M, (c + 1) / 2^M)$ for $k < 2^M$. -/
theorem walsh2_eq_on_cell {k M c : ℕ} (hk : k < 2 ^ M) {x : ℝ}
    (hx1 : (c : ℝ) / (2 : ℝ) ^ M ≤ x) (hx2 : x < ((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) :
    walsh2 k x = (-1 : ℝ) ^ (∑ j ∈ Finset.range M,
      QMC.digit 2 k j * QMC.digit 2 c (M - 1 - j)) := by
  have h := QMC.walsh_eq_on_cell (by norm_num : 1 < 2) hk (x := x) (by simpa using hx1)
    (by simpa using hx2)
  rw [walshRoot_two, Finset.prod_pow_eq_pow_sum] at h
  have h' : QMC.walsh 2 k x =
      (((-1 : ℝ) ^ (∑ j ∈ Finset.range M, QMC.digit 2 k j * QMC.digit 2 c (M - 1 - j)) : ℝ) :
        ℂ) := by
    rw [h]; push_cast; rfl
  rw [walsh2_def, h', Complex.ofReal_re]

theorem walsh2_const_on_cell {k M c : ℕ} (hk : k < 2 ^ M) {x y : ℝ}
    (hx : x ∈ Set.Ico ((c : ℝ) / (2 : ℝ) ^ M) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M))
    (hy : y ∈ Set.Ico ((c : ℝ) / (2 : ℝ) ^ M) (((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M)) :
    walsh2 k x = walsh2 k y := by
  rw [walsh2_eq_on_cell hk hx.1 hx.2, walsh2_eq_on_cell hk hy.1 hy.2]

/-- A real number `x ∈ [0, 1)` is a dyadic rational if its base-2 fractional expansion
terminates. -/
def IsDyadicRational (x : ℝ) : Prop :=
  x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ M : ℕ, ∀ a ≥ M, QMC.realDigit 2 x a = 0

theorem isDyadicRational_def (x : ℝ) :
    IsDyadicRational x ↔ x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ M : ℕ, ∀ a ≥ M, QMC.realDigit 2 x a = 0 := by
  rfl

/-- Digit-wise modulo-2 dyadic addition $x \oplus y$ on $[0, 1)$. -/
noncomputable def dyadicAdd (x y : ℝ) : ℝ :=
  ∑' a : ℕ,
    (((QMC.realDigit 2 x a + QMC.realDigit 2 y a) % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (a + 1)

theorem dyadicAdd_def (x y : ℝ) :
    dyadicAdd x y =
      ∑' a : ℕ,
        (((QMC.realDigit 2 x a + QMC.realDigit 2 y a) % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (a + 1) := by
  rfl

/-- Coordinatewise digit-wise modulo-2 addition on $\mathbb{R}^d$. -/
noncomputable def dyadicAddVec {d : ℕ} (x y : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ dyadicAdd (x j) (y j)

theorem dyadicAddVec_def {d : ℕ} (x y : Fin d → ℝ) :
    dyadicAddVec x y = fun j ↦ dyadicAdd (x j) (y j) := by rfl

@[simp, grind =]
theorem dyadicAddVec_apply {d : ℕ} (x y : Fin d → ℝ) (j : Fin d) :
    dyadicAddVec x y j = dyadicAdd (x j) (y j) := by rfl

lemma isDyadicRational_zero : IsDyadicRational 0 :=
  ⟨⟨le_rfl, zero_lt_one⟩, 0, fun a _ ↦ QMC.realDigit_zero 2 a⟩

lemma isDyadicRational_of_finite_sum {M : ℕ} (ξ : ℕ → ℕ) (hξ : ∀ a < M, ξ a < 2)
    (hξ0 : ∀ a ≥ M, ξ a = 0) :
    IsDyadicRational (∑ a ∈ Finset.range M, (ξ a : ℝ) / (2 : ℝ) ^ (a + 1)) := by
  refine ⟨by simpa using QMC.sum_b_adic_mem_Ico (b := 2) (by norm_num) ξ hξ, M, fun a ha ↦ ?_⟩
  have h := QMC.realDigit_sum_b_adic (b := 2) (by norm_num) ξ hξ hξ0 a
  simpa [hξ0 a ha] using h

private lemma dyadicAdd_eq_sum_of_bound {x y : ℝ} {M : ℕ}
    (hx : ∀ a ≥ M, QMC.realDigit 2 x a = 0) (hy : ∀ a ≥ M, QMC.realDigit 2 y a = 0) :
    dyadicAdd x y = ∑ a ∈ Finset.range M,
      (((QMC.realDigit 2 x a + QMC.realDigit 2 y a) % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (a + 1) := by
  rw [dyadicAdd_def]
  refine tsum_eq_sum fun a ha ↦ ?_
  rw [Finset.mem_range, not_lt] at ha
  rw [hx a ha, hy a ha]; simp

/-- Dyadic addition preserves `IsDyadicRational`. -/
theorem dyadicAdd_isDyadicRational {x y : ℝ} (hx : IsDyadicRational x)
    (hy : IsDyadicRational y) : IsDyadicRational (dyadicAdd x y) := by
  rcases hx with ⟨_, Mx, hMx⟩
  rcases hy with ⟨_, My, hMy⟩
  let M := max Mx My
  have hMx' : ∀ a ≥ M, QMC.realDigit 2 x a = 0 := fun a ha ↦ hMx a ((le_max_left Mx My).trans ha)
  have hMy' : ∀ a ≥ M, QMC.realDigit 2 y a = 0 := fun a ha ↦ hMy a ((le_max_right Mx My).trans ha)
  rw [dyadicAdd_eq_sum_of_bound hMx' hMy']
  refine isDyadicRational_of_finite_sum
    (fun a ↦ (QMC.realDigit 2 x a + QMC.realDigit 2 y a) % 2)
    (fun a _ ↦ Nat.mod_lt _ (by norm_num)) (fun a ha ↦ ?_)
  rw [hMx' a ha, hMy' a ha]

/-- Exact fractional binary digits of `dyadicAdd x y` for dyadic rationals `x, y`. -/
theorem realDigit_dyadicAdd {x y : ℝ} (hx : IsDyadicRational x) (hy : IsDyadicRational y)
    (a : ℕ) :
    QMC.realDigit 2 (dyadicAdd x y) a = (QMC.realDigit 2 x a + QMC.realDigit 2 y a) % 2 := by
  rcases hx with ⟨_, Mx, hMx⟩
  rcases hy with ⟨_, My, hMy⟩
  let M := max Mx My
  have hMx' : ∀ r ≥ M, QMC.realDigit 2 x r = 0 := fun r hr ↦ hMx r ((le_max_left Mx My).trans hr)
  have hMy' : ∀ r ≥ M, QMC.realDigit 2 y r = 0 := fun r hr ↦ hMy r ((le_max_right Mx My).trans hr)
  rw [dyadicAdd_eq_sum_of_bound hMx' hMy']
  simpa using QMC.realDigit_sum_b_adic (b := 2) (by norm_num)
    (fun r ↦ (QMC.realDigit 2 x r + QMC.realDigit 2 y r) % 2)
    (fun r _ ↦ Nat.mod_lt _ (by norm_num))
    (fun r hr ↦ by rw [hMx' r hr, hMy' r hr]) a

private lemma neg_one_pow_eq_of_mod_two_eq {m n : ℕ} (h : m % 2 = n % 2) :
    (-1 : ℝ) ^ m = (-1 : ℝ) ^ n := by
  have hm : (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m % 2) := by
    conv_lhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  have hn : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n % 2) := by
    conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hm, hn, h]

/-- Multiplicativity of univariate base-2 Walsh functions under dyadic addition of dyadic
rationals. -/
theorem walsh2_dyadicAdd (k : ℕ) {x y : ℝ} (hx : IsDyadicRational x)
    (hy : IsDyadicRational y) :
    walsh2 k (dyadicAdd x y) = walsh2 k x * walsh2 k y := by
  rw [walsh2_eq_neg_one_pow, walsh2_eq_neg_one_pow, walsh2_eq_neg_one_pow, ← pow_add,
    ← Finset.sum_add_distrib]
  refine neg_one_pow_eq_of_mod_two_eq ?_
  have hsum : ∀ s : Finset ℕ, ∀ f g : ℕ → ℕ, (∀ i ∈ s, f i % 2 = g i % 2) →
      (∑ i ∈ s, f i) % 2 = (∑ i ∈ s, g i) % 2 := by
    intro s f g hfg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod,
        hfg a (Finset.mem_insert_self a s),
        ih (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)), ← Nat.add_mod]
  refine hsum _ _ _ fun j _ ↦ ?_
  rw [realDigit_dyadicAdd hx hy j]
  have hmod : (QMC.digit 2 k j * ((QMC.realDigit 2 x j + QMC.realDigit 2 y j) % 2)) % 2 =
      (QMC.digit 2 k j * (QMC.realDigit 2 x j + QMC.realDigit 2 y j)) % 2 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [hmod, mul_add]

/-- Multiplicativity of multivariate base-2 Walsh functions under dyadic addition of vectors
with dyadic-rational coordinates. -/
theorem walsh2Multi_dyadicAdd {d : ℕ} (k : Fin d → ℕ) {x y : Fin d → ℝ}
    (hx : ∀ j, IsDyadicRational (x j)) (hy : ∀ j, IsDyadicRational (y j)) :
    walsh2Multi k (dyadicAddVec x y) = walsh2Multi k x * walsh2Multi k y := by
  simp only [walsh2Multi_def, dyadicAddVec_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ walsh2_dyadicAdd (k j) (hx j) (hy j)

/-! ### 3. Periodic Discrepancy Kernel and Walsh Coefficients $\rho(k, l)$ -/

/-- One-dimensional periodic discrepancy kernel $K_1(x, y)$. -/
noncomputable def kernel1D (x y : ℝ) : ℝ :=
  (∑' h : ℤ, ((1 / (NumberTheory.Discrepancy.zinterhofWeight1D h) ^ 2 : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((x - y : ℝ) : ℂ))).re

theorem kernel1D_def (x y : ℝ) :
    kernel1D x y =
      (∑' h : ℤ, ((1 / (NumberTheory.Discrepancy.zinterhofWeight1D h) ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((x - y : ℝ) : ℂ))).re := by rfl

private lemma one_div_zinterhofWeight1D_sq_of_ne_zero {h : ℤ} (hh : h ≠ 0) :
    1 / (NumberTheory.Discrepancy.zinterhofWeight1D h) ^ 2 =
      3 / (2 * Real.pi ^ 2 * (h : ℝ) ^ 2) := by
  rw [NumberTheory.Discrepancy.zinterhofWeight1D_of_ne_zero hh, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), one_div_div, mul_pow, mul_pow, sq_abs]
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hh' : (h : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.mpr hh)
  field_simp [hpi, hh']; ring

private lemma summable_one_div_zinterhofWeight1D_sq :
    Summable fun h : ℤ ↦ 1 / (NumberTheory.Discrepancy.zinterhofWeight1D h) ^ 2 := by
  have hbase : Summable fun h : ℤ ↦ (3 / (2 * Real.pi ^ 2)) * (1 / (h : ℝ) ^ 2) :=
    ((Real.summable_one_div_int_pow (p := 2)).mpr (by norm_num)).mul_left _
  have hdiff : Summable fun h : ℤ ↦
      1 / (NumberTheory.Discrepancy.zinterhofWeight1D h) ^ 2 -
        (3 / (2 * Real.pi ^ 2)) * (1 / (h : ℝ) ^ 2) :=
    summable_of_ne_finset_zero (s := {(0 : ℤ)}) fun h hh ↦ by
      rw [one_div_zinterhofWeight1D_sq_of_ne_zero (Finset.notMem_singleton.mp hh)]; ring
  simpa using hdiff.add hbase

private lemma hasSum_kernel1D_complex {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun h : ℤ ↦ ((1 / (NumberTheory.Discrepancy.zinterhofWeight1D h) ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (u : ℂ)))
      (((3 * (1 / 2 - |u| + u ^ 2) : ℝ) : ℂ)) := by
  have hcore : ∀ {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 →
      HasSum (fun h : ℤ ↦
          ((1 / (NumberTheory.Discrepancy.zinterhofWeight1D h) ^ 2 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x : ℂ)))
        (((3 * (1 / 2 - x + x ^ 2) : ℝ) : ℂ)) := fun {x} hx ↦ by
    have hB := (hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (k := 2) le_rfl hx).mul_left
      ((3 / (2 * Real.pi ^ 2) : ℝ) : ℂ)
    rw [show ((3 / (2 * Real.pi ^ 2) : ℝ) : ℂ) *
        (-(2 * (Real.pi : ℂ) * Complex.I) ^ 2 / ((Nat.factorial 2 : ℕ) : ℂ) *
          (bernoulliFun 2 x : ℂ)) = (((3 * (x ^ 2 - x + 1 / 6) : ℝ) : ℂ)) by
      rw [bernoulliFun_two]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; rw [mul_pow, mul_pow, Complex.I_sq]; norm_num [Nat.factorial]
      field_simp [hpi]; ring] at hB
    convert (hasSum_ite_eq (0 : ℤ) (1 : ℂ)).add hB using 1
    · ext h; by_cases hh : h = 0
      · simp [hh]
      · simp only [hh, ↓reduceIte, zero_add, fourier_coe_apply, Complex.ofReal_one, div_one,
          one_div_zinterhofWeight1D_sq_of_ne_zero hh]; push_cast; ring
    · push_cast; ring
  rcases le_total 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0]; exact hcore ⟨hu0, hu.2⟩
  · have h := hcore (x := u + 1) ⟨by linarith [hu.1], by linarith⟩
    rw [show (((3 * (1 / 2 - (u + 1) + (u + 1) ^ 2) : ℝ) : ℂ)) =
        (((3 * (1 / 2 - |u| + u ^ 2) : ℝ) : ℂ)) by
      rw [abs_of_nonpos hu0]; push_cast; ring] at h
    refine h.congr_fun fun k ↦ congrArg _ ?_
    rw [Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one, Complex.exp_add,
      show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact closed-form formula for $K_1(x, y)$ on $[0, 1] \times [0, 1]$. -/
theorem kernel1D_eq {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    kernel1D x y = 3 * (1 / 2 - |x - y| + (x - y) ^ 2) := by
  have hu : x - y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  rw [kernel1D_def, (hasSum_kernel1D_complex hu).tsum_eq, Complex.ofReal_re]

lemma kernel1D_symm_Icc {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    kernel1D x y = kernel1D y x := by
  rw [kernel1D_eq hx hy, kernel1D_eq hy hx, abs_sub_comm, sub_sq_comm]

lemma kernel1D_abs_sub_le {u v x y : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |kernel1D u v - kernel1D x y| ≤ 9 * (|u - x| + |v - y|) := by
  rw [kernel1D_eq hu hv, kernel1D_eq hx hy]
  have h1 : |(u - v) - (x - y)| ≤ |u - x| + |v - y| := by
    rw [show (u - v) - (x - y) = (u - x) - (v - y) by ring]
    exact abs_sub _ _
  have h2 : |(|u - v| - |x - y|)| ≤ |u - x| + |v - y| :=
    (abs_abs_sub_abs_le (u - v) (x - y)).trans h1
  have h3 : |(u - v) ^ 2 - (x - y) ^ 2| ≤ 2 * (|u - x| + |v - y|) := by
    rw [show (u - v) ^ 2 - (x - y) ^ 2 = ((u - v) + (x - y)) * ((u - v) - (x - y)) by ring,
      abs_mul]
    have hsum : |(u - v) + (x - y)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2, hx.1, hx.2, hy.1, hy.2]
    calc |(u - v) + (x - y)| * |(u - v) - (x - y)|
        ≤ 2 * |(u - v) - (x - y)| := mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
      _ ≤ 2 * (|u - x| + |v - y|) := by gcongr
  rw [show 3 * (1 / 2 - |u - v| + (u - v) ^ 2) - 3 * (1 / 2 - |x - y| + (x - y) ^ 2) =
      3 * (((u - v) ^ 2 - (x - y) ^ 2) - (|u - v| - |x - y|)) by ring, abs_mul,
    show |(3 : ℝ)| = 3 by norm_num]
  have h4 : |((u - v) ^ 2 - (x - y) ^ 2) - (|u - v| - |x - y|)| ≤ 3 * (|u - x| + |v - y|) :=
    (abs_sub _ _).trans (by linarith)
  linarith

/-- Fourier--Walsh transform coefficient
$\beta_{h, k} = \int_0^1 e^{2\pi i h x} \mathrm{wal}_k(x)\,dx$. -/
noncomputable def betaFourier (h : ℤ) (k : ℕ) : ℂ :=
  ∫ x in (0 : ℝ)..1,
    Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x : ℂ)) * (walsh2 k x : ℂ)

theorem betaFourier_def (h : ℤ) (k : ℕ) :
    betaFourier h k = ∫ x in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x : ℂ)) * (walsh2 k x : ℂ) := by rfl

/-- One-dimensional Walsh--Fourier kernel coefficient $\rho(k, l)$. -/
noncomputable def rho1D (k l : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, kernel1D x y * walsh2 k x * walsh2 l y

theorem rho1D_def (k l : ℕ) :
    rho1D k l =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, kernel1D x y * walsh2 k x * walsh2 l y := by rfl

/-- Multivariate product coefficient
$\rho(\mathbf{k}, \mathbf{l}) = \prod_{j=1}^d \rho(k_j, l_j)$. -/
noncomputable def rhoMulti {d : ℕ} (k l : Fin d → ℕ) : ℝ :=
  ∏ j : Fin d, rho1D (k j) (l j)

theorem rhoMulti_def {d : ℕ} (k l : Fin d → ℕ) :
    rhoMulti k l = ∏ j : Fin d, rho1D (k j) (l j) := by rfl

lemma aestronglyMeasurable_walsh2_Icc (k : ℕ) :
    AEStronglyMeasurable (walsh2 k) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  Complex.reCLM.continuous.comp_aestronglyMeasurable
    (QMC.aestronglyMeasurable_walsh_Icc (b := 2) (k := k) (by norm_num))

lemma intervalIntegrable_walsh2 (k : ℕ) :
    IntervalIntegrable (walsh2 k) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  refine IntegrableOn.of_bound (by simp) (aestronglyMeasurable_walsh2_Icc k) 1 ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, walsh2_abs_eq_one]

private lemma norm_exp_two_pi_I_mul_real (h : ℤ) (u : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (u : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (u : ℂ) =
      ((2 * Real.pi * (h : ℝ) * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_betaFourier_le_one (h : ℤ) (k : ℕ) : ‖betaFourier h k‖ ≤ 1 := by
  rw [betaFourier_def]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := 1) (f := fun x : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x : ℂ)) * (walsh2 k x : ℂ))
    fun x _ ↦ by
      rw [norm_mul, norm_exp_two_pi_I_mul_real h x, Complex.norm_real, Real.norm_eq_abs,
        walsh2_abs_eq_one, mul_one]
  simpa using hle

/-- Fourier-series representation of $\rho(k, l)$ in terms of `betaFourier`. -/
theorem rho1D_eq_tsum_fourier (k l : ℕ) :
    ((rho1D k l : ℝ) : ℂ) = ∑' h : ℤ,
      ((1 / (NumberTheory.Discrepancy.zinterhofWeight1D h) ^ 2 : ℝ) : ℂ) *
        betaFourier h k * star (betaFourier h l) := by
  have hstar_beta (h : ℤ) :
      star (betaFourier h l) = ∫ y in Set.Icc (0 : ℝ) 1,
        Complex.exp (-(2 * Real.pi * Complex.I * (h : ℂ) * (y : ℂ))) * (walsh2 l y : ℂ) := by
    rw [betaFourier_def, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc]
    change (starRingEnd ℂ) (∫ y in Set.Icc (0 : ℝ) 1, _) = _
    rw [← integral_conj]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
    rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
    congr 2
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
    ring
  have hinner (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      ((∫ y in (0 : ℝ)..1, kernel1D x y * walsh2 k x * walsh2 l y : ℝ) : ℂ) =
        ∑' h : ℤ, ((1 / (NumberTheory.Discrepancy.zinterhofWeight1D h) ^ 2 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x : ℂ)) *
          (walsh2 k x : ℂ) * star (betaFourier h l) := by
    rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc]
    let f : ℤ → ℝ → ℂ := fun h y ↦
      ((1 / (NumberTheory.Discrepancy.zinterhofWeight1D h) ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((x - y : ℝ) : ℂ)) *
        (walsh2 k x : ℂ) * (walsh2 l y : ℂ)
    have hfun : Set.EqOn
        (fun y ↦ ((kernel1D x y * walsh2 k x * walsh2 l y : ℝ) : ℂ))
        (fun y ↦ ∑' h : ℤ, f h y) (Set.Icc (0 : ℝ) 1) := fun y hy ↦ by
      have hhs := (hasSum_kernel1D_complex (u := x - y)
        ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩).mul_right
        ((walsh2 k x : ℂ) * (walsh2 l y : ℂ))
      have hk := kernel1D_eq hx hy
      rw [← Complex.ofReal_inj] at hk
      dsimp only
      rw [show ((kernel1D x y * walsh2 k x * walsh2 l y : ℝ) : ℂ) =
          (kernel1D x y : ℂ) * ((walsh2 k x : ℂ) * (walsh2 l y : ℂ)) by push_cast; ring,
        hk, ← hhs.tsum_eq]
      refine tsum_congr fun h ↦ ?_
      simp only [f]; ring
    rw [setIntegral_congr_fun measurableSet_Icc hfun]
    have hmeas (h : ℤ) : AEStronglyMeasurable (f h) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      have hc : Continuous fun y : ℝ ↦
          ((1 / (NumberTheory.Discrepancy.zinterhofWeight1D h) ^ 2 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((x - y : ℝ) : ℂ)) *
            (walsh2 k x : ℂ) := by fun_prop
      exact (hc.aestronglyMeasurable).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (aestronglyMeasurable_walsh2_Icc l))
    have hbound : (∑' h : ℤ, ∫⁻ y in Set.Icc (0 : ℝ) 1, ‖f h y‖ₑ) ≠ ⊤ := by
      have hle (h : ℤ) : ∫⁻ y in Set.Icc (0 : ℝ) 1, ‖f h y‖ₑ ≤
          ENNReal.ofReal (1 / (NumberTheory.Discrepancy.zinterhofWeight1D h) ^ 2) := by
        calc ∫⁻ y in Set.Icc (0 : ℝ) 1, ‖f h y‖ₑ
            ≤ ∫⁻ _ in Set.Icc (0 : ℝ) 1,
                ENNReal.ofReal (1 / (NumberTheory.Discrepancy.zinterhofWeight1D h) ^ 2) := by
              refine lintegral_mono fun y ↦ ?_
              rw [← ofReal_norm]
              apply ENNReal.ofReal_le_ofReal
              simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, walsh2_abs_eq_one,
                mul_one, norm_exp_two_pi_I_mul_real h (x - y)]
              rw [abs_of_nonneg (by positivity)]
          _ = ENNReal.ofReal (1 / (NumberTheory.Discrepancy.zinterhofWeight1D h) ^ 2) := by
              simp [Real.volume_Icc]
      refine ne_of_lt ((tsum_le_tsum hle).trans_lt ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        summable_one_div_zinterhofWeight1D_sq]
      exact ENNReal.ofReal_lt_top
    rw [integral_tsum hmeas hbound]
    refine tsum_congr fun h ↦ ?_
    have heq : ∀ y : ℝ, f h y =
        (((1 / (NumberTheory.Discrepancy.zinterhofWeight1D h) ^ 2 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x : ℂ)) * (walsh2 k x : ℂ)) *
        (Complex.exp (-(2 * Real.pi * Complex.I * (h : ℂ) * (y : ℂ))) * (walsh2 l y : ℂ)) := by
      intro y
      simp only [f, Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv,
        ← Complex.exp_neg]
      ring
    simp_rw [heq, integral_const_mul, hstar_beta]
  rw [rho1D_def, ← intervalIntegral.integral_ofReal,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  have houter : Set.EqOn
      (fun x ↦ ((∫ y in (0 : ℝ)..1, kernel1D x y * walsh2 k x * walsh2 l y : ℝ) : ℂ))
      (fun x ↦ ∑' h : ℤ,
        ((1 / (NumberTheory.Discrepancy.zinterhofWeight1D h) ^ 2 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x : ℂ)) *
          (walsh2 k x : ℂ) * star (betaFourier h l))
      (Set.Icc (0 : ℝ) 1) := fun x hx ↦ hinner x hx
  rw [setIntegral_congr_fun measurableSet_Icc houter]
  let g : ℤ → ℝ → ℂ := fun h x ↦
    ((1 / (NumberTheory.Discrepancy.zinterhofWeight1D h) ^ 2 : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x : ℂ)) *
      (walsh2 k x : ℂ) * star (betaFourier h l)
  have hmeas_g (h : ℤ) : AEStronglyMeasurable (g h) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    have hc : Continuous fun x : ℝ ↦
        ((1 / (NumberTheory.Discrepancy.zinterhofWeight1D h) ^ 2 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x : ℂ)) := by fun_prop
    exact ((hc.aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (aestronglyMeasurable_walsh2_Icc k))).mul_const _
  have hbound_g : (∑' h : ℤ, ∫⁻ x in Set.Icc (0 : ℝ) 1, ‖g h x‖ₑ) ≠ ⊤ := by
    have hle (h : ℤ) : ∫⁻ x in Set.Icc (0 : ℝ) 1, ‖g h x‖ₑ ≤
        ENNReal.ofReal (1 / (NumberTheory.Discrepancy.zinterhofWeight1D h) ^ 2) := by
      calc ∫⁻ x in Set.Icc (0 : ℝ) 1, ‖g h x‖ₑ
          ≤ ∫⁻ _ in Set.Icc (0 : ℝ) 1,
              ENNReal.ofReal (1 / (NumberTheory.Discrepancy.zinterhofWeight1D h) ^ 2) := by
            refine lintegral_mono fun x ↦ ?_
            rw [← ofReal_norm]
            apply ENNReal.ofReal_le_ofReal
            simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, walsh2_abs_eq_one,
              norm_star, norm_exp_two_pi_I_mul_real h x]
            rw [abs_of_nonneg (by positivity), mul_one, mul_one]
            exact mul_le_of_le_one_right (by positivity) (norm_betaFourier_le_one h l)
        _ = ENNReal.ofReal (1 / (NumberTheory.Discrepancy.zinterhofWeight1D h) ^ 2) := by
            simp [Real.volume_Icc]
    refine ne_of_lt ((tsum_le_tsum hle).trans_lt ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      summable_one_div_zinterhofWeight1D_sq]
    exact ENNReal.ofReal_lt_top
  rw [integral_tsum hmeas_g hbound_g]
  refine tsum_congr fun h ↦ ?_
  have heq : ∀ x : ℝ, g h x =
      (((1 / (NumberTheory.Discrepancy.zinterhofWeight1D h) ^ 2 : ℝ) : ℂ) *
        star (betaFourier h l)) *
      (Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x : ℂ)) * (walsh2 k x : ℂ)) := by
    intro x; simp only [g]; ring
  simp_rw [heq, integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← betaFourier_def]
  ring

private lemma betaFourier_zero (k : ℕ) : betaFourier 0 k = if k = 0 then 1 else 0 := by
  have h := walsh2_orthonormal k 0
  simp only [walsh2_zero, mul_one] at h
  rw [betaFourier_def]
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    intervalIntegral.integral_ofReal, h]
  split_ifs <;> simp

private lemma betaFourier_of_ne_zero {h : ℤ} (hh : h ≠ 0) : betaFourier h 0 = 0 := by
  rw [betaFourier_def]
  simp only [walsh2_zero, Complex.ofReal_one, mul_one]
  let c : ℂ := 2 * Real.pi * Complex.I * (h : ℂ)
  have hc : c ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Int.cast_ne_zero.mpr hh)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
        (Complex.exp (c * (x : ℂ))) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
      simpa using (hasDerivAt_id (x : ℝ)).ofReal_comp.const_mul c
    have h2 := (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x h1
    rw [mul_comm (Complex.exp (c * (x : ℂ))) c] at h2
    simpa [mul_div_cancel_left₀ _ hc] using h2.div_const c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Continuous.intervalIntegrable (by fun_prop) 0 1))]
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hexp : Complex.exp c = 1 := by
    rw [show c = (h : ℂ) * (2 * Real.pi * Complex.I) by simp only [c]; ring]
    exact Complex.exp_int_mul_two_pi_mul_I h
  rw [hexp, sub_self]

@[simp, grind =]
theorem rho1D_zero_zero : rho1D 0 0 = 1 := by
  have h := rho1D_eq_tsum_fourier 0 0
  rw [tsum_eq_single (0 : ℤ)] at h
  · simpa [betaFourier_zero] using h
  · intro b hb; simp [betaFourier_of_ne_zero hb]

@[grind =]
theorem rhoMulti_zero {d : ℕ} : rhoMulti (0 : Fin d → ℕ) (0 : Fin d → ℕ) = 1 := by
  simp [rhoMulti]

@[simp, grind =]
theorem rho1D_of_zero_left {l : ℕ} (hl : 1 ≤ l) : rho1D 0 l = 0 := by
  have h := rho1D_eq_tsum_fourier 0 l
  rw [tsum_eq_single (0 : ℤ)] at h
  · simpa [betaFourier_zero, show l ≠ 0 by omega] using h
  · intro b hb; simp [betaFourier_of_ne_zero hb]

@[simp, grind =]
theorem rho1D_of_zero_right {k : ℕ} (hk : 1 ≤ k) : rho1D k 0 = 0 := by
  have h := rho1D_eq_tsum_fourier k 0
  rw [tsum_eq_single (0 : ℤ)] at h
  · simpa [betaFourier_zero, show k ≠ 0 by omega] using h
  · intro b hb; simp [betaFourier_of_ne_zero hb]

theorem rho1D_symm (k l : ℕ) : rho1D k l = rho1D l k := by
  have hk := rho1D_eq_tsum_fourier k l
  have hl := rho1D_eq_tsum_fourier l k
  have hconj := congr_arg Complex.conjCLE hk
  rw [Complex.conjCLE.map_tsum] at hconj
  have hconj_l : Complex.conjCLE ((rho1D k l : ℝ) : ℂ) = ((rho1D k l : ℝ) : ℂ) := by
    simp
  rw [hconj_l] at hconj
  have hterm : (∑' h : ℤ, Complex.conjCLE
        (((1 / (NumberTheory.Discrepancy.zinterhofWeight1D h) ^ 2 : ℝ) : ℂ) *
          betaFourier h k * star (betaFourier h l))) =
      ∑' h : ℤ, ((1 / (NumberTheory.Discrepancy.zinterhofWeight1D h) ^ 2 : ℝ) : ℂ) *
        betaFourier h l * star (betaFourier h k) := by
    refine tsum_congr fun n ↦ ?_
    change (starRingEnd ℂ) _ = _
    simp only [map_mul, Complex.conj_ofReal, RCLike.star_def, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    ring
  rw [hterm, ← hl, Complex.ofReal_inj] at hconj
  exact hconj

theorem rhoMulti_symm {d : ℕ} (k l : Fin d → ℕ) : rhoMulti k l = rhoMulti l k := by
  simp only [rhoMulti_def]
  exact Finset.prod_congr rfl fun j _ ↦ rho1D_symm (k j) (l j)

end Papers.arxiv_2212_05747
