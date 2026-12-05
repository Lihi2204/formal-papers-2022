module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Partial Skew Motzkin
   Paths", arXiv:2203.14999 (v1), https://arxiv.org/abs/2203.14999. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2203_14999.Defs

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2: Generating Functions and the Kernel Method

This file formalizes Section 2 of Helmut Prodinger, *Partial Skew Motzkin Paths*
(`arXiv:2203.14999v1`, `main.tex:222-329`), under standard Lean axioms only:

- Univariate generating functions `fSeries`, `gSeries`, `hSeries`, `kSeries`, `smSeries`,
  `partialSeries`, and `allPartialSeries` in `ℚ⟦X⟧`, and their recurrences (`main.tex:227-230`).
- Bivariate generating functions `F_biv`, `G_biv`, `H_biv`, `K_biv` in `(Polynomial ℚ)⟦X⟧`,
  `[u^j]` extraction `extractU`, and evaluation ring homomorphisms `evalU` and `evalUConst`.
- The bivariate functional equations (`main.tex:238-241`), together with Erratum #1
  (`erratum_sec2_eqK_false`) disproving the literal typo in `main.tex:241`.
- The rational system with kernel denominator `kernelDenom` (`main.tex:245-257`), together with
  Erratum #2 (`erratum_sec2_scrK_false`) disproving the literal `\mathscr{K}` in `main.tex:256-257`.
- Kernel factorization `kernelDenom = (u - u_2)(z u - z u_1)` via `PowerSeries.posSqrt`, kernel
  cancellation (`main.tex:273-276`), closed forms for `g_0`, `h_0`, `k_0`, `smSeries`
  (`main.tex:280-288`), simplified bivariate formulas (`main.tex:297-304`), level-`j` extraction
  (`main.tex:308`), and the `u = 1` generating function for all partial paths (`main.tex:322`).
- Exact leading coefficients for `j = 0, 1, 2, 3, 4` and total partial paths
  (`main.tex:291, 314-317, 327`).
-/

public section

namespace Papers.arxiv_2203_14999

open PowerSeries

/-! ### Univariate Generating Functions (`main.tex:224-231`) -/

/-- Generating function `f_j(z)` for partial skew Motzkin paths ending at level `j` in layer `f`. -/
noncomputable def fSeries (j : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun n => (fCount n j : ℚ)

/-- Generating function `g_j(z)` for partial skew Motzkin paths ending at level `j` in layer `g`. -/
noncomputable def gSeries (j : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun n => (gCount n j : ℚ)

/-- Generating function `h_j(z)` for partial skew Motzkin paths ending at level `j` in layer `h`. -/
noncomputable def hSeries (j : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun n => (hCount n j : ℚ)

/-- Generating function `k_j(z)` for partial skew Motzkin paths ending at level `j` in layer `k`. -/
noncomputable def kSeries (j : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun n => (kCount n j : ℚ)

/-- Generating function of skew Motzkin paths (returning to height `0`). -/
noncomputable def smSeries : ℚ⟦X⟧ := PowerSeries.mk fun n => (skewMotzkinCount n : ℚ)

/-- Generating function of partial skew Motzkin paths ending at height `j`. -/
noncomputable def partialSeries (j : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (partialSkewMotzkinCount n j : ℚ)

/-- Generating function of all partial skew Motzkin paths (ending at any height). -/
noncomputable def allPartialSeries : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (allPartialSkewMotzkinCount n : ℚ)

theorem fSeries_def (j : ℕ) : fSeries j = PowerSeries.mk fun n => (fCount n j : ℚ) := by rfl
theorem gSeries_def (j : ℕ) : gSeries j = PowerSeries.mk fun n => (gCount n j : ℚ) := by rfl
theorem hSeries_def (j : ℕ) : hSeries j = PowerSeries.mk fun n => (hCount n j : ℚ) := by rfl
theorem kSeries_def (j : ℕ) : kSeries j = PowerSeries.mk fun n => (kCount n j : ℚ) := by rfl
theorem smSeries_def : smSeries = PowerSeries.mk fun n => (skewMotzkinCount n : ℚ) := by rfl
theorem partialSeries_def (j : ℕ) :
    partialSeries j = PowerSeries.mk fun n => (partialSkewMotzkinCount n j : ℚ) := by rfl
theorem allPartialSeries_def :
    allPartialSeries = PowerSeries.mk fun n => (allPartialSkewMotzkinCount n : ℚ) := by rfl

@[simp] theorem coeff_fSeries (n j : ℕ) : coeff n (fSeries j) = (fCount n j : ℚ) := by
  rw [fSeries_def, coeff_mk]
@[simp] theorem coeff_gSeries (n j : ℕ) : coeff n (gSeries j) = (gCount n j : ℚ) := by
  rw [gSeries_def, coeff_mk]
@[simp] theorem coeff_hSeries (n j : ℕ) : coeff n (hSeries j) = (hCount n j : ℚ) := by
  rw [hSeries_def, coeff_mk]
@[simp] theorem coeff_kSeries (n j : ℕ) : coeff n (kSeries j) = (kCount n j : ℚ) := by
  rw [kSeries_def, coeff_mk]
@[simp] theorem coeff_smSeries (n : ℕ) : coeff n smSeries = (skewMotzkinCount n : ℚ) := by
  rw [smSeries_def, coeff_mk]
@[simp] theorem coeff_partialSeries (n j : ℕ) :
    coeff n (partialSeries j) = (partialSkewMotzkinCount n j : ℚ) := by
  rw [partialSeries_def, coeff_mk]
@[simp] theorem coeff_allPartialSeries (n : ℕ) :
    coeff n allPartialSeries = (allPartialSkewMotzkinCount n : ℚ) := by
  rw [allPartialSeries_def, coeff_mk]

/-- Initial condition `f_0(z) = 1` (`main.tex:227`). -/
theorem fSeries_zero : fSeries 0 = 1 := by
  ext n; cases n <;> simp [coeff_one]

/-- Recurrence `f_{j+1} = z f_j + z g_j + z h_j` (`main.tex:227`). -/
theorem fSeries_succ (j : ℕ) :
    fSeries (j + 1) = X * fSeries j + X * gSeries j + X * hSeries j := by
  ext n; cases n with
  | zero => simp
  | succ n => simp [fCount_succ_succ]

/-- Recurrence `g_j = z f_{j+1} + z g_{j+1} + z h_{j+1} + z k_{j+1}` (`main.tex:228`). -/
theorem gSeries_eq (j : ℕ) :
    gSeries j =
      X * fSeries (j + 1) + X * gSeries (j + 1) + X * hSeries (j + 1) + X * kSeries (j + 1) := by
  ext n; cases n with
  | zero => simp
  | succ n => simp [gCount_succ]

/-- Recurrence `h_j = z f_j + z g_j + z h_j + z k_j` (`main.tex:229`). -/
theorem hSeries_eq (j : ℕ) :
    hSeries j = X * fSeries j + X * gSeries j + X * hSeries j + X * kSeries j := by
  ext n; cases n with
  | zero => simp
  | succ n => simp [hCount_succ]

/-- Recurrence `k_j = z g_{j+1} + z h_{j+1} + z k_{j+1}` (`main.tex:230`). -/
theorem kSeries_eq (j : ℕ) :
    kSeries j = X * gSeries (j + 1) + X * hSeries (j + 1) + X * kSeries (j + 1) := by
  ext n; cases n with
  | zero => simp
  | succ n => simp [kCount_succ]

/-- Level-`j` partial skew Motzkin generating function as the sum of the four layers. -/
theorem partialSeries_eq_sum (j : ℕ) :
    partialSeries j = fSeries j + gSeries j + hSeries j + kSeries j := by
  ext n; simp [partialSkewMotzkinCount_eq_sum]

/-- Skew Motzkin paths are partial paths ending at level `0`. -/
theorem partialSeries_zero : partialSeries 0 = smSeries := by
  ext n; simp [skewMotzkinCount_eq_partialZero]

/-- Generating function of skew Motzkin paths as `1 + g_0 + h_0 + k_0` (`main.tex:287`). -/
theorem smSeries_eq_sum : smSeries = 1 + gSeries 0 + hSeries 0 + kSeries 0 := by
  rw [← partialSeries_zero, partialSeries_eq_sum, fSeries_zero]

/-- Direct identity `h_0(z) = z * smSeries` from the `h_0` recurrence. -/
theorem hSeries_zero_eq : hSeries 0 = X * smSeries := by
  rw [hSeries_eq 0, fSeries_zero, smSeries_eq_sum]; ring

/-! ### Bivariate Generating Functions (`(Polynomial ℚ)⟦X⟧`, `main.tex:233-235`) -/

/-- The length variable `z` in `(Polynomial ℚ)⟦X⟧`. -/
noncomputable def bivZ : (Polynomial ℚ)⟦X⟧ := PowerSeries.X

/-- The ending-height variable `u` in `(Polynomial ℚ)⟦X⟧`. -/
noncomputable def bivU : (Polynomial ℚ)⟦X⟧ := PowerSeries.C Polynomial.X

/-- Canonical embedding `ℚ⟦X⟧ →+* (Polynomial ℚ)⟦X⟧` constant in `u`. -/
noncomputable def liftZ : ℚ⟦X⟧ →+* (Polynomial ℚ)⟦X⟧ := PowerSeries.map Polynomial.C

theorem bivZ_def : bivZ = (PowerSeries.X : (Polynomial ℚ)⟦X⟧) := by rfl
theorem bivU_def : bivU = (PowerSeries.C Polynomial.X : (Polynomial ℚ)⟦X⟧) := by rfl
theorem liftZ_def :
    liftZ = (PowerSeries.map Polynomial.C : ℚ⟦X⟧ →+* (Polynomial ℚ)⟦X⟧) := by rfl

@[simp] theorem liftZ_X : liftZ (X : ℚ⟦X⟧) = bivZ := by
  rw [liftZ_def, bivZ_def, PowerSeries.map_X]

@[simp] theorem coeff_liftZ (n : ℕ) (s : ℚ⟦X⟧) :
    coeff n (liftZ s) = Polynomial.C (coeff n s) := by
  rw [liftZ_def, PowerSeries.coeff_map]

/-- Build a bivariate formal power series `∑_n (∑_{j ≤ n} c(n, j) u^j) z^n` from natural counts. -/
noncomputable def bivOfCounts (c : ℕ → ℕ → ℕ) : (Polynomial ℚ)⟦X⟧ :=
  PowerSeries.mk fun n =>
    ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (c n j : ℚ)

theorem bivOfCounts_def (c : ℕ → ℕ → ℕ) :
    bivOfCounts c = PowerSeries.mk fun n =>
      ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (c n j : ℚ) := by rfl

@[simp] theorem coeff_bivOfCounts (c : ℕ → ℕ → ℕ) (n : ℕ) :
    coeff n (bivOfCounts c) =
      ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (c n j : ℚ) := by
  rw [bivOfCounts_def, coeff_mk]

/-- Bivariate generating function `F(u) = ∑_{j ≥ 0} f_j(z) u^j` (`main.tex:234`). -/
noncomputable def F_biv : (Polynomial ℚ)⟦X⟧ := bivOfCounts fCount
/-- Bivariate generating function `G(u) = ∑_{j ≥ 0} g_j(z) u^j` (`main.tex:234`). -/
noncomputable def G_biv : (Polynomial ℚ)⟦X⟧ := bivOfCounts gCount
/-- Bivariate generating function `H(u) = ∑_{j ≥ 0} h_j(z) u^j` (`main.tex:234`). -/
noncomputable def H_biv : (Polynomial ℚ)⟦X⟧ := bivOfCounts hCount
/-- Bivariate generating function `K(u) = ∑_{j ≥ 0} k_j(z) u^j` (`main.tex:234`). -/
noncomputable def K_biv : (Polynomial ℚ)⟦X⟧ := bivOfCounts kCount

theorem F_biv_def : F_biv = bivOfCounts fCount := by rfl
theorem G_biv_def : G_biv = bivOfCounts gCount := by rfl
theorem H_biv_def : H_biv = bivOfCounts hCount := by rfl
theorem K_biv_def : K_biv = bivOfCounts kCount := by rfl

/-- Extract the coefficient `[u^j] P` as a univariate power series in `ℚ⟦X⟧`. -/
noncomputable def extractU (j : ℕ) (P : (Polynomial ℚ)⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (coeff n P).coeff j

theorem extractU_def (j : ℕ) (P : (Polynomial ℚ)⟦X⟧) :
    extractU j P = PowerSeries.mk fun n => (coeff n P).coeff j := by rfl

@[simp] theorem coeff_extractU (j n : ℕ) (P : (Polynomial ℚ)⟦X⟧) :
    coeff n (extractU j P) = (coeff n P).coeff j := by
  rw [extractU_def, coeff_mk]

private theorem poly_finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

theorem extractU_ext {P Q : (Polynomial ℚ)⟦X⟧} (h : ∀ j, extractU j P = extractU j Q) :
    P = Q := by
  ext n j
  simpa using congrArg (coeff n) (h j)

@[simp] theorem extractU_zero_arg (j : ℕ) : extractU j 0 = 0 := by ext n; simp
@[simp] theorem extractU_add (j : ℕ) (P Q : (Polynomial ℚ)⟦X⟧) :
    extractU j (P + Q) = extractU j P + extractU j Q := by ext n; simp
@[simp] theorem extractU_sub (j : ℕ) (P Q : (Polynomial ℚ)⟦X⟧) :
    extractU j (P - Q) = extractU j P - extractU j Q := by ext n; simp
@[simp] theorem extractU_neg (j : ℕ) (P : (Polynomial ℚ)⟦X⟧) :
    extractU j (-P) = -extractU j P := by ext n; simp

@[simp] theorem extractU_one (j : ℕ) : extractU j 1 = if j = 0 then 1 else 0 := by
  ext n
  cases n with
  | zero => cases j <;> simp [coeff_one, Polynomial.coeff_one]
  | succ n => split_ifs <;> simp [coeff_one]

@[simp] theorem extractU_liftZ (j : ℕ) (s : ℚ⟦X⟧) :
    extractU j (liftZ s) = if j = 0 then s else 0 := by
  ext n; cases j <;> simp

@[simp] theorem extractU_liftZ_mul (j : ℕ) (s : ℚ⟦X⟧) (P : (Polynomial ℚ)⟦X⟧) :
    extractU j (liftZ s * P) = s * extractU j P := by
  ext n
  simp only [coeff_extractU, coeff_mul, poly_finset_sum_coeff, coeff_liftZ, Polynomial.coeff_C_mul]

@[simp] theorem extractU_bivZ_mul (j : ℕ) (P : (Polynomial ℚ)⟦X⟧) :
    extractU j (bivZ * P) = X * extractU j P := by
  rw [← liftZ_X, extractU_liftZ_mul]

@[simp] theorem extractU_zero_bivU_mul (P : (Polynomial ℚ)⟦X⟧) :
    extractU 0 (bivU * P) = 0 := by
  ext n; simp [bivU_def]

@[simp] theorem extractU_succ_bivU_mul (j : ℕ) (P : (Polynomial ℚ)⟦X⟧) :
    extractU (j + 1) (bivU * P) = extractU j P := by
  ext n; simp [bivU_def]

/-- `[u^j]` extraction recovers the univariate series when `c n j = 0` for `n < j`. -/
theorem extractU_bivOfCounts (c : ℕ → ℕ → ℕ) (hc : ∀ n j, n < j → c n j = 0) (j : ℕ) :
    extractU j (bivOfCounts c) = PowerSeries.mk fun n => (c n j : ℚ) := by
  ext n
  simp only [coeff_extractU, coeff_bivOfCounts, poly_finset_sum_coeff, Polynomial.coeff_monomial,
    coeff_mk]
  by_cases hj : j < n + 1
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro hmem; exact absurd (Finset.mem_range.mpr hj) hmem
  · rw [hc n j (by omega), Nat.cast_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbj : b ≠ j := by have := Finset.mem_range.mp hb; omega
    simp [hbj]

@[simp] theorem extractU_F_biv (j : ℕ) : extractU j F_biv = fSeries j :=
  extractU_bivOfCounts fCount (fun _ _ h => fCount_eq_zero_of_lt h) j
@[simp] theorem extractU_G_biv (j : ℕ) : extractU j G_biv = gSeries j :=
  extractU_bivOfCounts gCount (fun _ _ h => gCount_eq_zero_of_lt h) j
@[simp] theorem extractU_H_biv (j : ℕ) : extractU j H_biv = hSeries j :=
  extractU_bivOfCounts hCount (fun _ _ h => hCount_eq_zero_of_lt h) j
@[simp] theorem extractU_K_biv (j : ℕ) : extractU j K_biv = kSeries j :=
  extractU_bivOfCounts kCount (fun _ _ h => kCount_eq_zero_of_lt h) j

/-! #### Evaluation Ring Homomorphisms `u ↦ r` and `u ↦ c` -/

private noncomputable def evalUFun (r : ℚ⟦X⟧) (P : (Polynomial ℚ)⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.mk fun k =>
    ∑ n ∈ Finset.range (k + 1), coeff (k - n) (Polynomial.aeval r (coeff n P))

private theorem coeff_evalUFun (r : ℚ⟦X⟧) (P : (Polynomial ℚ)⟦X⟧) (k : ℕ) :
    coeff k (evalUFun r P) =
      ∑ n ∈ Finset.range (k + 1), coeff (k - n) (Polynomial.aeval r (coeff n P)) := by
  rw [evalUFun, coeff_mk]

private theorem evalUFun_mul (r : ℚ⟦X⟧) (P Q : (Polynomial ℚ)⟦X⟧) :
    evalUFun r (P * Q) = evalUFun r P * evalUFun r Q := by
  ext k
  rw [coeff_evalUFun, coeff_mul]
  let f : ℕ × ℕ → ℚ := fun x => coeff x.2 (Polynomial.aeval r (coeff x.1 P))
  let g : ℕ × ℕ → ℚ := fun x => coeff x.2 (Polynomial.aeval r (coeff x.1 Q))
  let S := ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)) ×ˢ
    (Finset.range (k + 1) ×ˢ Finset.range (k + 1))).filter
      (fun t => t.1.1 + t.1.2 + t.2.1 + t.2.2 = k)
  have hL :
      ∑ n ∈ Finset.range (k + 1), coeff (k - n) (Polynomial.aeval r (coeff n (P * Q))) =
        ∑ t ∈ S, f (t.1.1, t.2.1) * g (t.1.2, t.2.2) := by
    calc ∑ n ∈ Finset.range (k + 1), coeff (k - n) (Polynomial.aeval r (coeff n (P * Q)))
        = ∑ p ∈ Finset.antidiagonal k,
            ∑ a ∈ Finset.antidiagonal p.1,
              ∑ b ∈ Finset.antidiagonal p.2, f (a.1, b.1) * g (a.2, b.2) := by
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun n m => ∑ a ∈ Finset.antidiagonal n,
              ∑ b ∈ Finset.antidiagonal m, f (a.1, b.1) * g (a.2, b.2))]
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [coeff_mul, map_sum, map_mul]
          rfl
      _ = ∑ t ∈ S, f (t.1.1, t.2.1) * g (t.1.2, t.2.2) := by
          rw [Finset.sum_sigma', Finset.sum_sigma']
          refine Finset.sum_nbij'
            (fun x => ((x.1.2.1, x.1.2.2), (x.2.1, x.2.2)))
            (fun t => ⟨⟨⟨t.1.1 + t.1.2, t.2.1 + t.2.2⟩, (t.1.1, t.1.2)⟩, (t.2.1, t.2.2)⟩)
            ?_ ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
          · intro x hx
            simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
          · intro t ht
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
            simp only [Finset.mem_sigma, Finset.mem_antidiagonal]
            exact ⟨⟨by omega, trivial⟩, trivial⟩
          · rintro ⟨⟨⟨p1, p2⟩, ⟨a1, a2⟩⟩, ⟨b1, b2⟩⟩ hx
            simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
            simp [hx]
  have hR :
      ∑ p ∈ Finset.antidiagonal k, coeff p.1 (evalUFun r P) * coeff p.2 (evalUFun r Q) =
        ∑ t ∈ S, f (t.1.1, t.2.1) * g (t.1.2, t.2.2) := by
    calc ∑ p ∈ Finset.antidiagonal k, coeff p.1 (evalUFun r P) * coeff p.2 (evalUFun r Q)
        = ∑ p ∈ Finset.antidiagonal k,
            ∑ a ∈ Finset.antidiagonal p.1,
              ∑ b ∈ Finset.antidiagonal p.2, f a * g b := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [coeff_evalUFun, coeff_evalUFun,
            ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun n m => f (n, m)),
            ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun n m => g (n, m)), Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => Finset.mul_sum ..
      _ = ∑ t ∈ S, f (t.1.1, t.2.1) * g (t.1.2, t.2.2) := by
          rw [Finset.sum_sigma', Finset.sum_sigma']
          refine Finset.sum_nbij'
            (fun x => ((x.1.2.1, x.2.1), (x.1.2.2, x.2.2)))
            (fun t => ⟨⟨⟨t.1.1 + t.2.1, t.1.2 + t.2.2⟩, (t.1.1, t.2.1)⟩, (t.1.2, t.2.2)⟩)
            ?_ ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
          · intro x hx
            simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
          · intro t ht
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
            simp only [Finset.mem_sigma, Finset.mem_antidiagonal]
            exact ⟨⟨by omega, trivial⟩, trivial⟩
          · rintro ⟨⟨⟨p1, p2⟩, ⟨a1, a2⟩⟩, ⟨b1, b2⟩⟩ hx
            simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
            simp [hx]
  rw [hL, hR]

/-- Substitution ring homomorphism `(Polynomial ℚ)⟦X⟧ →+* ℚ⟦X⟧` sending `u ↦ r` and `z ↦ X`.
Well-defined for any `r : ℚ⟦X⟧` because each `[z^n]` coefficient is a polynomial in `u`. -/
noncomputable def evalU (r : ℚ⟦X⟧) : (Polynomial ℚ)⟦X⟧ →+* ℚ⟦X⟧ where
  toFun := evalUFun r
  map_one' := by
    ext k
    rw [coeff_evalUFun, Finset.sum_eq_single 0]
    · simp [coeff_one]
    · intro n _ hn; simp [coeff_one, hn]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h0
  map_mul' := evalUFun_mul r
  map_zero' := by ext k; simp [coeff_evalUFun]
  map_add' P Q := by ext k; simp [coeff_evalUFun, Finset.sum_add_distrib]

/-- Scalar evaluation ring homomorphism `(Polynomial ℚ)⟦X⟧ →+* ℚ⟦X⟧` sending `u ↦ c`. -/
noncomputable def evalUConst (c : ℚ) : (Polynomial ℚ)⟦X⟧ →+* ℚ⟦X⟧ :=
  PowerSeries.map (Polynomial.evalRingHom c)

theorem evalUConst_def (c : ℚ) :
    evalUConst c = PowerSeries.map (Polynomial.evalRingHom c) := by rfl

@[simp] theorem evalU_bivZ (r : ℚ⟦X⟧) : evalU r bivZ = X := by
  ext k
  change coeff k (evalUFun r PowerSeries.X) = coeff k X
  rw [coeff_evalUFun]
  cases k with
  | zero => simp [coeff_X]
  | succ k =>
    rw [Finset.sum_eq_single 1]
    · simp [coeff_X, coeff_one]
    · intro n _ hn; simp [coeff_X, hn]
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

@[simp] theorem evalU_bivU (r : ℚ⟦X⟧) : evalU r bivU = r := by
  ext k
  change coeff k (evalUFun r (PowerSeries.C Polynomial.X)) = coeff k r
  rw [coeff_evalUFun, Finset.sum_eq_single 0]
  · simp [coeff_C]
  · intro n _ hn; simp [coeff_C, hn]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h0

@[simp] theorem evalU_liftZ (r s : ℚ⟦X⟧) : evalU r (liftZ s) = s := by
  ext k
  change coeff k (evalUFun r (liftZ s)) = coeff k s
  rw [coeff_evalUFun, Finset.sum_eq_single k]
  · simp [Polynomial.aeval_C, coeff_C]
  · intro n hn hnk
    have hsub : k - n ≠ 0 := by have := Finset.mem_range.mp hn; omega
    simp [Polynomial.aeval_C, coeff_C, hsub]
  · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk

private theorem aeval_C_eq_C_eval (c : ℚ) (p : Polynomial ℚ) :
    Polynomial.aeval (PowerSeries.C c) p = PowerSeries.C (p.eval c) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial n a =>
    simp [Polynomial.aeval_monomial, Polynomial.eval_monomial, PowerSeries.C_eq_algebraMap,
      map_mul, map_pow]

theorem evalU_C (c : ℚ) : evalU (PowerSeries.C c) = evalUConst c := by
  ext P k
  change coeff k (evalUFun (PowerSeries.C c) P) = (coeff k P).eval c
  rw [coeff_evalUFun, Finset.sum_eq_single k]
  · rw [Nat.sub_self, aeval_C_eq_C_eval, coeff_zero_C]
  · intro n hn hnk
    have hsub : k - n ≠ 0 := by have := Finset.mem_range.mp hn; omega
    rw [aeval_C_eq_C_eval, coeff_C, ite_eq_right_iff.mpr fun h => absurd h hsub]
  · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk

theorem evalUConst_zero_eq_extractU (P : (Polynomial ℚ)⟦X⟧) :
    evalUConst 0 P = extractU 0 P := by
  ext n
  simp only [evalUConst_def, PowerSeries.coeff_map, Polynomial.coe_evalRingHom, coeff_extractU]
  induction (coeff n P) using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial m a => cases m <;> simp [Polynomial.eval_monomial]

@[simp] theorem evalUConst_zero_F_biv : evalUConst 0 F_biv = fSeries 0 := by
  rw [evalUConst_zero_eq_extractU, extractU_F_biv]
@[simp] theorem evalUConst_zero_G_biv : evalUConst 0 G_biv = gSeries 0 := by
  rw [evalUConst_zero_eq_extractU, extractU_G_biv]
@[simp] theorem evalUConst_zero_H_biv : evalUConst 0 H_biv = hSeries 0 := by
  rw [evalUConst_zero_eq_extractU, extractU_H_biv]
@[simp] theorem evalUConst_zero_K_biv : evalUConst 0 K_biv = kSeries 0 := by
  rw [evalUConst_zero_eq_extractU, extractU_K_biv]

/-- Evaluating `F + G + H + K` at `u = 1` gives the generating function of all partial paths. -/
theorem evalUConst_one_sum :
    evalUConst 1 (F_biv + G_biv + H_biv + K_biv) = allPartialSeries := by
  ext n
  have hev : ∀ c : ℕ → ℕ → ℕ,
      Polynomial.evalRingHom (1 : ℚ) (coeff n (bivOfCounts c)) =
        ∑ j ∈ Finset.range (n + 1), (c n j : ℚ) := by
    intro c
    rw [coeff_bivOfCounts, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (Polynomial.monomial j (c n j : ℚ)).eval 1 = (c n j : ℚ)
    simp [Polynomial.eval_monomial]
  simp only [evalUConst_def, map_add, PowerSeries.coeff_map, F_biv_def, G_biv_def, H_biv_def,
    K_biv_def, hev, coeff_allPartialSeries, allPartialSkewMotzkinCount_eq_sum_range,
    Nat.cast_sum, partialSkewMotzkinCount_eq_sum, Nat.cast_add, Finset.sum_add_distrib]

/-! ### Bivariate Functional Equations (`main.tex:238-241`) and Erratum #1 -/

/-- Bivariate functional equation for `F(u)` (`main.tex:238`). -/
theorem F_biv_eq :
    F_biv = 1 + bivZ * bivU * F_biv + bivZ * bivU * G_biv + bivZ * bivU * H_biv := by
  apply extractU_ext; intro j
  cases j with
  | zero => simp [mul_assoc, fSeries_zero]
  | succ j =>
    simp only [extractU_F_biv, extractU_add, extractU_one, Nat.succ_ne_zero, ↓reduceIte,
      zero_add, mul_assoc, extractU_bivZ_mul, extractU_succ_bivU_mul, extractU_G_biv,
      extractU_H_biv]
    exact fSeries_succ j

/-- Bivariate functional equation for `u G(u)` (`main.tex:239`). -/
theorem U_mul_G_biv_eq :
    bivU * G_biv =
      bivZ * F_biv + bivZ * G_biv + bivZ * H_biv + bivZ * K_biv -
        bivZ - bivZ * liftZ (gSeries 0) - bivZ * liftZ (hSeries 0) - bivZ * liftZ (kSeries 0) := by
  apply extractU_ext; intro j
  cases j with
  | zero =>
    have hb : extractU 0 bivZ = X := by rw [← liftZ_X, extractU_liftZ]; simp
    simp only [extractU_zero_bivU_mul, extractU_sub, extractU_add, extractU_bivZ_mul,
      extractU_F_biv, extractU_G_biv, extractU_H_biv, extractU_K_biv, extractU_liftZ,
      ↓reduceIte, hb, fSeries_zero]
    ring
  | succ j =>
    have hb : extractU (j + 1) bivZ = 0 := by rw [← liftZ_X, extractU_liftZ]; simp
    simp only [extractU_succ_bivU_mul, extractU_G_biv, extractU_sub, extractU_add,
      extractU_bivZ_mul, extractU_F_biv, extractU_H_biv, extractU_K_biv, extractU_liftZ,
      Nat.succ_ne_zero, ↓reduceIte, hb, mul_zero, sub_zero]
    exact gSeries_eq j

/-- Bivariate functional equation for `H(u)` (`main.tex:240`). -/
theorem H_biv_eq :
    H_biv = bivZ * F_biv + bivZ * G_biv + bivZ * H_biv + bivZ * K_biv := by
  apply extractU_ext; intro j
  simp only [extractU_H_biv, extractU_add, extractU_bivZ_mul, extractU_F_biv, extractU_G_biv,
    extractU_K_biv]
  exact hSeries_eq j

/-- Repaired bivariate functional equation for `u K(u)` (`main.tex:241`). -/
theorem U_mul_K_biv_eq :
    bivU * K_biv =
      bivZ * G_biv + bivZ * H_biv + bivZ * K_biv -
        bivZ * liftZ (gSeries 0) - bivZ * liftZ (hSeries 0) - bivZ * liftZ (kSeries 0) := by
  apply extractU_ext; intro j
  cases j with
  | zero =>
    simp only [extractU_zero_bivU_mul, extractU_sub, extractU_add, extractU_bivZ_mul,
      extractU_G_biv, extractU_H_biv, extractU_K_biv, extractU_liftZ, ↓reduceIte]
    ring
  | succ j =>
    simp only [extractU_succ_bivU_mul, extractU_K_biv, extractU_sub, extractU_add,
      extractU_bivZ_mul, extractU_G_biv, extractU_H_biv, extractU_liftZ, Nat.succ_ne_zero,
      ↓reduceIte, mul_zero, sub_zero]
    exact kSeries_eq j

/-- **Erratum #1 disproof (`main.tex:241`)**: the literal printed equation
`u K(u) = z G(u) + z H(u) + K(u) - z g_0 + z h_0 + z k_0` is false (missing `z` before `K(u)`
and wrong signs before `z h_0` and `z k_0`). At `[u^0 z^2]`, LHS is `0` while RHS is `2`. -/
theorem erratum_sec2_eqK_false :
    bivU * K_biv ≠
      bivZ * G_biv + bivZ * H_biv + K_biv -
        bivZ * liftZ (gSeries 0) + bivZ * liftZ (hSeries 0) + bivZ * liftZ (kSeries 0) := by
  intro heq
  have h0 := congrArg (fun P => coeff 2 (extractU 0 P)) heq
  simp only [extractU_zero_bivU_mul, map_zero, extractU_add, extractU_sub, extractU_bivZ_mul,
    extractU_G_biv, extractU_H_biv, extractU_K_biv, extractU_liftZ, ↓reduceIte, map_add,
    map_sub, coeff_succ_X_mul, coeff_gSeries, coeff_hSeries, coeff_kSeries] at h0
  have hh1 : hCount 1 0 = 1 := by rw [hCount_succ 0 0]; simp
  have hk2 : kCount 2 0 = 0 := by
    rw [kCount_succ 1 0, gCount_succ 0 1, hCount_succ 0 1, kCount_succ 0 1]
    simp [fCount_eq_zero_of_lt (by omega : 0 < 2)]
  have hk1 : kCount 1 0 = 0 := by rw [kCount_succ 0 0]; simp
  rw [hh1, hk2, hk1] at h0
  norm_num at h0

/-! ### Kernel Polynomial, Rational System (`main.tex:245-257`), and Erratum #2 -/

/-- The kernel denominator `2z - u + zu - z^2 u + z u^2 - z^3 - z^3 u` (`main.tex:245`). -/
noncomputable def kernelDenom : (Polynomial ℚ)⟦X⟧ :=
  2 * bivZ - bivU + bivZ * bivU - bivZ ^ 2 * bivU + bivZ * bivU ^ 2 -
    bivZ ^ 3 - bivZ ^ 3 * bivU

/-- Numerator `\mathscr{F}` in `main.tex:250-251`. -/
noncomputable def scrF : (Polynomial ℚ)⟦X⟧ :=
  -(bivZ ^ 3) + 2 * bivZ - bivU + bivZ * bivU + bivZ ^ 2 * bivU +
    bivZ ^ 2 * bivU * liftZ (gSeries 0) + bivZ ^ 2 * bivU * liftZ (hSeries 0) +
    bivZ ^ 2 * bivU * liftZ (kSeries 0) + bivZ ^ 3 * bivU * liftZ (gSeries 0) +
    bivZ ^ 3 * bivU * liftZ (hSeries 0) + bivZ ^ 3 * bivU * liftZ (kSeries 0)

/-- Numerator `\mathscr{G}` in `main.tex:252-254`. -/
noncomputable def scrG : (Polynomial ℚ)⟦X⟧ :=
  -(bivZ ^ 2 * liftZ (hSeries 0)) + bivZ ^ 4 + bivZ ^ 4 * liftZ (kSeries 0) -
    bivZ ^ 2 * bivU * liftZ (gSeries 0) - bivZ ^ 2 * bivU -
    bivZ ^ 2 * liftZ (kSeries 0) - bivZ ^ 2 - bivZ ^ 2 * bivU * liftZ (hSeries 0) -
    bivZ ^ 2 * bivU * liftZ (kSeries 0) + bivZ ^ 4 * liftZ (hSeries 0) + bivZ ^ 3 -
    bivZ ^ 2 * liftZ (gSeries 0) + bivZ * liftZ (hSeries 0) + bivZ * liftZ (gSeries 0) +
    bivZ * liftZ (kSeries 0) + bivZ ^ 4 * liftZ (gSeries 0)

/-- Numerator `\mathscr{H}` in `main.tex:255-256`. -/
noncomputable def scrH : (Polynomial ℚ)⟦X⟧ :=
  -(bivZ ^ 4) + 2 * bivZ ^ 2 * liftZ (gSeries 0) + 2 * bivZ ^ 2 * liftZ (hSeries 0) +
    2 * bivZ ^ 2 * liftZ (kSeries 0) + 2 * bivZ ^ 2 - bivZ * bivU -
    bivZ ^ 4 * liftZ (gSeries 0) - bivZ ^ 4 * liftZ (hSeries 0) -
    bivZ ^ 4 * liftZ (kSeries 0) - bivZ ^ 3 * bivU * liftZ (gSeries 0) -
    bivZ ^ 3 * bivU * liftZ (hSeries 0) - bivZ ^ 3 * bivU * liftZ (kSeries 0)

/-- Repaired numerator `\mathscr{K}` matching `kernelDenom * K_biv`. -/
noncomputable def scrK_repaired : (Polynomial ℚ)⟦X⟧ :=
  let s0 := liftZ (gSeries 0 + hSeries 0 + kSeries 0)
  bivZ * s0 - bivZ ^ 2 - bivZ ^ 3 - bivZ ^ 2 * s0 - bivZ ^ 3 * s0 - bivZ ^ 2 * bivU * s0

/-- Literal printed `\mathscr{K}` in `main.tex:256-257`
(missing `z h_0 - z^2 - z^2 u (g_0 + h_0 + k_0)`). -/
noncomputable def scrK_literal : (Polynomial ℚ)⟦X⟧ :=
  bivZ * liftZ (gSeries 0) - bivZ ^ 3 - bivZ ^ 2 * liftZ (gSeries 0) -
    bivZ ^ 2 * liftZ (hSeries 0) + bivZ * liftZ (kSeries 0) -
    bivZ ^ 2 * liftZ (kSeries 0) - bivZ ^ 3 * liftZ (gSeries 0) -
    bivZ ^ 3 * liftZ (hSeries 0) - bivZ ^ 3 * liftZ (kSeries 0)

private theorem bivU_mul_left_cancel {P Q : (Polynomial ℚ)⟦X⟧}
    (h : bivU * P = bivU * Q) : P = Q :=
  extractU_ext fun j => by simpa using congrArg (extractU (j + 1)) h

private theorem bivZ_mul_left_cancel {P Q : (Polynomial ℚ)⟦X⟧}
    (h : bivZ * P = bivZ * Q) : P = Q :=
  PowerSeries.ext fun n => by simpa [bivZ_def] using congrArg (coeff (n + 1)) h

private theorem X_mul_left_cancel {f g : ℚ⟦X⟧} (h : (X : ℚ⟦X⟧) * f = X * g) : f = g :=
  PowerSeries.ext fun n => by simpa using congrArg (coeff (n + 1)) h

private theorem mul_left_cancel_of_const_ne_zero {a f g : ℚ⟦X⟧}
    (ha : constantCoeff a ≠ 0) (h : a * f = a * g) : f = g := by
  have h0 : a * (f - g) = 0 := by rw [mul_sub, h, sub_self]
  suffices f - g = 0 from sub_eq_zero.mp this
  refine PowerSeries.ext fun n => ?_
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hn := congrArg (coeff n) h0
    rw [map_zero, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hn
    rw [Finset.sum_eq_single 0] at hn
    · simp only [Nat.sub_zero, coeff_zero_eq_constantCoeff] at hn
      exact (mul_eq_zero.mp hn).resolve_left ha
    · intro k hk hk0
      have hlt : n - k < n := by have := Finset.mem_range.mp hk; omega
      rw [ih (n - k) hlt, map_zero, mul_zero]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) hmem

private theorem H_biv_eq_U_mul_G_add :
    H_biv = bivU * G_biv + bivZ * (1 + liftZ (gSeries 0 + hSeries 0 + kSeries 0)) := by
  simp only [map_add]
  linear_combination H_biv_eq - U_mul_G_biv_eq

private theorem U_mul_K_eq_U_mul_G_sub :
    bivU * K_biv = bivU * G_biv + bivZ - bivZ * F_biv := by
  linear_combination U_mul_K_biv_eq - U_mul_G_biv_eq

private theorem elim_FG_A :
    (1 - bivZ * bivU) * F_biv =
      1 + bivZ ^ 2 * bivU * (1 + liftZ (gSeries 0 + hSeries 0 + kSeries 0)) +
        bivZ * bivU * (1 + bivU) * G_biv := by
  linear_combination F_biv_eq + bivZ * bivU * H_biv_eq_U_mul_G_add

private theorem elim_FG_B :
    bivU * (bivU - bivZ * bivU - 2 * bivZ) * G_biv =
      bivZ * (bivU - bivZ) * F_biv + bivZ ^ 2 -
        bivZ * bivU * (1 - bivZ) * (1 + liftZ (gSeries 0 + hSeries 0 + kSeries 0)) := by
  linear_combination -(bivU - bivZ * bivU) * H_biv_eq_U_mul_G_add +
    bivU * H_biv_eq + bivZ * U_mul_K_eq_U_mul_G_sub

/-- Rational form `kernelDenom * F(u) = \mathscr{F}` (`main.tex:245, 250-251`). -/
theorem kernelDenom_mul_F_biv : kernelDenom * F_biv = scrF := by
  have hA := elim_FG_A; have hB := elim_FG_B
  unfold kernelDenom scrF
  simp only [map_add] at hA hB
  linear_combination -(bivU - bivZ * bivU - 2 * bivZ) * hA - bivZ * (1 + bivU) * hB

/-- Rational form `kernelDenom * G(u) = \mathscr{G}` (`main.tex:246, 252-254`). -/
theorem kernelDenom_mul_G_biv : kernelDenom * G_biv = scrG := by
  apply bivU_mul_left_cancel
  have hA := elim_FG_A; have hB := elim_FG_B
  unfold kernelDenom scrG
  simp only [map_add] at hA hB
  linear_combination -bivZ * (bivU - bivZ) * hA - (1 - bivZ * bivU) * hB

/-- Rational form `kernelDenom * H(u) = \mathscr{H}` (`main.tex:247, 255-256`). -/
theorem kernelDenom_mul_H_biv : kernelDenom * H_biv = scrH := by
  have hG := kernelDenom_mul_G_biv
  have hH := H_biv_eq_U_mul_G_add
  unfold kernelDenom scrG at hG; unfold kernelDenom scrH
  simp only [map_add] at hH
  linear_combination bivU * hG +
    (2 * bivZ - bivU + bivZ * bivU - bivZ ^ 2 * bivU + bivZ * bivU ^ 2 -
      bivZ ^ 3 - bivZ ^ 3 * bivU) * hH

/-- Repaired rational form `kernelDenom * K(u) = scrK_repaired` (`main.tex:248`). -/
theorem kernelDenom_mul_K_biv : kernelDenom * K_biv = scrK_repaired := by
  apply bivU_mul_left_cancel
  have hF := kernelDenom_mul_F_biv; have hG := kernelDenom_mul_G_biv
  have hK := U_mul_K_eq_U_mul_G_sub
  unfold kernelDenom scrF at hF; unfold kernelDenom scrG at hG
  unfold kernelDenom scrK_repaired
  simp only [map_add]
  linear_combination bivU * hG - bivZ * hF +
    (2 * bivZ - bivU + bivZ * bivU - bivZ ^ 2 * bivU + bivZ * bivU ^ 2 -
      bivZ ^ 3 - bivZ ^ 3 * bivU) * hK

/-- **Erratum #2 disproof (`main.tex:256-257`)**: the literal printed `\mathscr{K}` is not equal
to `kernelDenom * K_biv`. At `[u^0 z^3]`, `scrK_repaired - scrK_literal` has coefficient
`hCount 2 0 = 1 ≠ 0`. -/
theorem erratum_sec2_scrK_false : kernelDenom * K_biv ≠ scrK_literal := by
  intro heq
  rw [kernelDenom_mul_K_biv] at heq
  have h0 := congrArg (fun P => coeff 3 (extractU 0 P)) heq
  have hdiff : scrK_repaired - scrK_literal =
      bivZ * liftZ (hSeries 0) - bivZ ^ 2 -
        bivZ ^ 2 * bivU * liftZ (gSeries 0 + hSeries 0 + kSeries 0) := by
    unfold scrK_repaired scrK_literal; simp only [map_add]; ring
  have hsub : coeff 3 (extractU 0 (scrK_repaired - scrK_literal)) = 0 := by
    rw [extractU_sub, map_sub, h0, sub_self]
  rw [hdiff] at hsub
  have hb2 : extractU 0 (bivZ ^ 2) = X ^ 2 := by
    rw [sq, extractU_bivZ_mul, ← liftZ_X, extractU_liftZ]; simp [sq]
  have hbu : extractU 0 (bivZ ^ 2 * bivU * liftZ (gSeries 0 + hSeries 0 + kSeries 0)) = 0 := by
    rw [show bivZ ^ 2 * bivU * liftZ (gSeries 0 + hSeries 0 + kSeries 0) =
      bivU * (bivZ ^ 2 * liftZ (gSeries 0 + hSeries 0 + kSeries 0)) by ring,
      extractU_zero_bivU_mul]
  simp only [extractU_sub, extractU_bivZ_mul, extractU_liftZ, ↓reduceIte, hb2, hbu, sub_zero,
    map_sub, coeff_succ_X_mul, coeff_hSeries] at hsub
  have hx2 : coeff 3 (X ^ 2 : ℚ⟦X⟧) = 0 := by rw [coeff_X_pow]; norm_num
  have hh2 : hCount 2 0 = 1 := by
    rw [hCount_succ 1 0, gCount_succ 0 0, hCount_succ 0 0, kCount_succ 0 0]; simp
  rw [hx2, hh2] at hsub
  norm_num at hsub

/-! ### Kernel Factorization & Closed Forms (`main.tex:261-328`) -/

/-- The radicand `(1 - z)(1 - 3z - z^2 - z^3) = 1 - 4z + 2z^2 + z^4` (`main.tex:269`). -/
noncomputable def radicandW : ℚ⟦X⟧ := (1 - X) * (1 - 3 * X - X ^ 2 - X ^ 3)

theorem radicandW_eq : radicandW = 1 - 4 * X + 2 * X ^ 2 + X ^ 4 := by unfold radicandW; ring

@[simp] theorem constantCoeff_radicandW : constantCoeff radicandW = 1 := by simp [radicandW]

/-- The square root series `W = \sqrt{1 - 4z + 2z^2 + z^4}` with constant term `1`
(`main.tex:269`). -/
noncomputable def W_series : ℚ⟦X⟧ := PowerSeries.posSqrt radicandW

theorem W_series_def : W_series = PowerSeries.posSqrt radicandW := by rfl

@[simp] theorem constantCoeff_W_series : constantCoeff W_series = 1 := by
  rw [W_series_def, constantCoeff_posSqrt]

theorem W_series_sq : W_series ^ 2 = radicandW := by
  rw [W_series_def, posSqrt_sq constantCoeff_radicandW]

private theorem coeff_one_W_series : coeff 1 W_series = -2 := by
  rw [W_series_def, coeff_one_posSqrt, radicandW_eq]; simp [coeff_X_pow]; norm_num

private theorem coeff_two_W_series : coeff 2 W_series = -1 := by
  have h2 := congrArg (coeff 2) W_series_sq
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    coeff_zero_eq_constantCoeff, constantCoeff_W_series, coeff_one_W_series, radicandW_eq] at h2
  have h4X : coeff 2 (4 * X : ℚ⟦X⟧) = 0 := by
    rw [show (4 : ℚ⟦X⟧) = C 4 from (map_ofNat C 4).symm, coeff_C_mul, coeff_X]; norm_num
  have h2X2 : coeff 2 (2 * X ^ 2 : ℚ⟦X⟧) = 2 := by
    rw [show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm, coeff_C_mul, coeff_X_pow]; norm_num
  simp only [map_add, map_sub, coeff_one, coeff_X_pow, h4X, h2X2] at h2
  norm_num at h2; linarith

/-- Scaled large root `z u_1(z) = (1 - z + z^2 + z^3 + (1 + z) W) / 2` (`main.tex:265`). -/
noncomputable def zu1_series : ℚ⟦X⟧ :=
  C (1 / 2 : ℚ) * (1 - X + X ^ 2 + X ^ 3 + (1 + X) * W_series)

/-- Scaled small root `z u_2(z) = (1 - z + z^2 + z^3 - (1 + z) W) / 2` (`main.tex:265`). -/
noncomputable def zu2_series : ℚ⟦X⟧ :=
  C (1 / 2 : ℚ) * (1 - X + X ^ 2 + X ^ 3 - (1 + X) * W_series)

private theorem two_mul_C_half : (2 : ℚ⟦X⟧) * C (1 / 2 : ℚ) = 1 := by
  rw [show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm, ← map_mul]; norm_num

theorem two_mul_zu1_series :
    2 * zu1_series = 1 - X + X ^ 2 + X ^ 3 + (1 + X) * W_series := by
  unfold zu1_series; rw [← mul_assoc, two_mul_C_half, one_mul]

theorem two_mul_zu2_series :
    2 * zu2_series = 1 - X + X ^ 2 + X ^ 3 - (1 + X) * W_series := by
  unfold zu2_series; rw [← mul_assoc, two_mul_C_half, one_mul]

@[simp] theorem constantCoeff_zu1_series : constantCoeff zu1_series = 1 := by
  have h := congrArg constantCoeff two_mul_zu1_series
  simp only [map_mul, map_ofNat, map_add, map_sub, map_one, map_pow, constantCoeff_X,
    constantCoeff_W_series] at h
  linarith

private theorem constantCoeff_zu2_series : constantCoeff zu2_series = 0 := by
  have h := congrArg constantCoeff two_mul_zu2_series
  simp only [map_mul, map_ofNat, map_add, map_sub, map_one, map_pow, constantCoeff_X,
    constantCoeff_W_series] at h
  linarith

private theorem coeff_one_zu2_series : coeff 1 zu2_series = 0 := by
  have h := congrArg (coeff 1) two_mul_zu2_series
  have hW : coeff 1 ((1 + X) * W_series) = -1 := by
    rw [add_mul, one_mul, map_add, coeff_one_W_series, coeff_succ_X_mul,
      coeff_zero_eq_constantCoeff, constantCoeff_W_series]; norm_num
  simp only [map_add, map_sub, coeff_one, coeff_X, coeff_X_pow, hW] at h
  rw [show coeff 1 (2 * zu2_series) = 2 * coeff 1 zu2_series from by
    rw [show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm, coeff_C_mul]] at h
  norm_num at h; linarith

private theorem coeff_two_zu2_series : coeff 2 zu2_series = 2 := by
  have h := congrArg (coeff 2) two_mul_zu2_series
  have hW : coeff 2 ((1 + X) * W_series) = -3 := by
    rw [add_mul, one_mul, map_add, coeff_two_W_series, coeff_succ_X_mul, coeff_one_W_series]
    norm_num
  simp only [map_add, map_sub, coeff_one, coeff_X, coeff_X_pow, hW] at h
  rw [show coeff 2 (2 * zu2_series) = 2 * coeff 2 zu2_series from by
    rw [show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm, coeff_C_mul]] at h
  norm_num at h; linarith

/-- The small kernel root `u_2(z) = (z u_2(z)) / z = 2z + O(z^2)` (`main.tex:265, 271`). -/
noncomputable def u2_series : ℚ⟦X⟧ := PowerSeries.mk fun n => coeff (n + 1) zu2_series

theorem u2_series_def : u2_series = PowerSeries.mk fun n => coeff (n + 1) zu2_series := by rfl

/-- `z * u_2(z) = z u_2(z)`. -/
theorem X_mul_u2_series : X * u2_series = zu2_series := by
  ext n; cases n with
  | zero => rw [coeff_zero_X_mul, coeff_zero_eq_constantCoeff, constantCoeff_zu2_series]
  | succ n => rw [coeff_succ_X_mul, u2_series_def, coeff_mk]

@[simp] theorem constantCoeff_u2_series : constantCoeff u2_series = 0 := by
  rw [← coeff_zero_eq_constantCoeff, u2_series_def, coeff_mk, coeff_one_zu2_series]

theorem coeff_one_u2_series : coeff 1 u2_series = 2 := by
  rw [u2_series_def, coeff_mk, coeff_two_zu2_series]

/-- **Kernel factorization (`main.tex:261`)**:
`2z - u + zu - z^2 u + z u^2 - z^3 - z^3 u = (u - u_2)(z u - z u_1)`. -/
theorem kernelDenom_factor :
    kernelDenom = (bivU - liftZ u2_series) * (bivZ * bivU - liftZ zu1_series) := by
  apply bivZ_mul_left_cancel
  have h4 : (4 : (Polynomial ℚ)⟦X⟧) * (bivZ * kernelDenom) =
      4 * (bivZ * ((bivU - liftZ u2_series) * (bivZ * bivU - liftZ zu1_series))) := by
    have hzu1 : 2 * liftZ zu1_series =
        1 - bivZ + bivZ ^ 2 + bivZ ^ 3 + (1 + bivZ) * liftZ W_series := by
      have := congrArg liftZ two_mul_zu1_series
      simpa only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, liftZ_X] using this
    have hzu2 : 2 * liftZ zu2_series =
        1 - bivZ + bivZ ^ 2 + bivZ ^ 3 - (1 + bivZ) * liftZ W_series := by
      have := congrArg liftZ two_mul_zu2_series
      simpa only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, liftZ_X] using this
    have hXu2 : bivZ * liftZ u2_series = liftZ zu2_series := by
      rw [← liftZ_X, ← map_mul, X_mul_u2_series]
    have hW2 : liftZ W_series ^ 2 = 1 - 4 * bivZ + 2 * bivZ ^ 2 + bivZ ^ 4 := by
      have := congrArg liftZ (W_series_sq.trans radicandW_eq)
      simpa only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, liftZ_X] using this
    have hmul :
        4 * (bivZ * ((bivU - liftZ u2_series) * (bivZ * bivU - liftZ zu1_series))) =
          (2 * bivZ * bivU - 2 * liftZ zu2_series) * (2 * bivZ * bivU - 2 * liftZ zu1_series) := by
      linear_combination (2 * bivZ * bivU - 2 * liftZ zu1_series) * (-2 * hXu2)
    rw [hmul, hzu1, hzu2]
    unfold kernelDenom
    linear_combination ((1 + bivZ) ^ 2) * hW2
  refine PowerSeries.ext fun n => ?_
  have h4' : PowerSeries.C (4 : Polynomial ℚ) * (bivZ * kernelDenom) =
      PowerSeries.C (4 : Polynomial ℚ) *
        (bivZ * ((bivU - liftZ u2_series) * (bivZ * bivU - liftZ zu1_series))) := by
    simpa only [map_ofNat] using h4
  have hn := congrArg (coeff n) h4'
  simp only [coeff_C_mul] at hn
  exact mul_left_cancel₀ (by norm_num : (4 : Polynomial ℚ) ≠ 0) hn

private theorem bivU_sub_liftZ_u2_cancel {P Q : (Polynomial ℚ)⟦X⟧}
    (h : (bivU - liftZ u2_series) * P = (bivU - liftZ u2_series) * Q) : P = Q := by
  have h0 : (bivU - liftZ u2_series) * (P - Q) = 0 := by rw [mul_sub, h, sub_self]
  suffices P - Q = 0 from sub_eq_zero.mp this
  refine PowerSeries.ext fun n => ?_
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hn := congrArg (coeff n) h0
    rw [map_zero, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hn
    rw [Finset.sum_eq_single 0] at hn
    · simp only [Nat.sub_zero, map_sub, bivU_def, coeff_zero_C, coeff_liftZ,
        coeff_zero_eq_constantCoeff, constantCoeff_u2_series, map_zero, sub_zero] at hn
      simpa using (mul_eq_zero.mp hn).resolve_left Polynomial.X_ne_zero
    · intro k hk hk0
      have hlt : n - k < n := by have := Finset.mem_range.mp hk; omega
      rw [ih (n - k) hlt, map_zero, mul_zero]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) hmem

private theorem cancel_u_sub_u2 (P : (Polynomial ℚ)⟦X⟧) (a b : ℚ⟦X⟧)
    (h : kernelDenom * P = liftZ a + bivU * liftZ b) :
    (bivZ * bivU - liftZ zu1_series) * P = liftZ b := by
  have hev := congrArg (evalU u2_series) h
  rw [kernelDenom_factor] at hev h
  simp only [map_mul, map_sub, map_add, evalU_bivU, evalU_liftZ, sub_self, zero_mul] at hev
  have ha : a = -(u2_series * b) := by linear_combination -hev
  apply bivU_sub_liftZ_u2_cancel
  calc (bivU - liftZ u2_series) * ((bivZ * bivU - liftZ zu1_series) * P)
      = (bivU - liftZ u2_series) * (bivZ * bivU - liftZ zu1_series) * P := by ring
    _ = liftZ a + bivU * liftZ b := h
    _ = (bivU - liftZ u2_series) * liftZ b := by rw [ha, map_neg, map_mul]; ring

/-- Kernel-cancelled equation for `F(u)` (`main.tex:273`). -/
theorem F_biv_kernel_eq :
    (bivZ * bivU - liftZ zu1_series) * F_biv =
      liftZ (-1 + X + X ^ 2 + X ^ 2 * (gSeries 0 + hSeries 0 + kSeries 0) +
        X ^ 3 * (gSeries 0 + hSeries 0 + kSeries 0)) := by
  apply cancel_u_sub_u2 F_biv (-(X ^ 3) + 2 * X)
  rw [kernelDenom_mul_F_biv]; unfold scrF
  simp only [map_add, map_neg, map_one, map_mul, map_pow, map_ofNat, liftZ_X]; ring

/-- Kernel-cancelled equation for `G(u)` (`main.tex:274`). -/
theorem G_biv_kernel_eq :
    (bivZ * bivU - liftZ zu1_series) * G_biv =
      liftZ (-(X ^ 2) - X ^ 2 * (gSeries 0 + hSeries 0 + kSeries 0)) := by
  apply cancel_u_sub_u2 G_biv
    (X ^ 4 + X ^ 3 - X ^ 2 + (X - X ^ 2 + X ^ 4) * (gSeries 0 + hSeries 0 + kSeries 0))
  rw [kernelDenom_mul_G_biv]; unfold scrG
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, liftZ_X]; ring

/-- Kernel-cancelled equation for `H(u)` (`main.tex:275`). -/
theorem H_biv_kernel_eq :
    (bivZ * bivU - liftZ zu1_series) * H_biv =
      liftZ (-X - X ^ 3 * (gSeries 0 + hSeries 0 + kSeries 0)) := by
  apply cancel_u_sub_u2 H_biv
    (-(X ^ 4) + 2 * X ^ 2 + (2 * X ^ 2 - X ^ 4) * (gSeries 0 + hSeries 0 + kSeries 0))
  rw [kernelDenom_mul_H_biv]; unfold scrH
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, liftZ_X]; ring

/-- Kernel-cancelled equation for `K(u)` (`main.tex:276`). -/
theorem K_biv_kernel_eq :
    (bivZ * bivU - liftZ zu1_series) * K_biv =
      liftZ (-(X ^ 2) * (gSeries 0 + hSeries 0 + kSeries 0)) := by
  apply cancel_u_sub_u2 K_biv
    (-(X ^ 2) - X ^ 3 + (X - X ^ 2 - X ^ 3) * (gSeries 0 + hSeries 0 + kSeries 0))
  rw [kernelDenom_mul_K_biv]; unfold scrK_repaired
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, liftZ_X]; ring

/-! #### Closed Forms at `u = 0` (`main.tex:280-288`) -/

private theorem const_ofNat_ne_zero (n : ℕ) [n.AtLeastTwo] :
    constantCoeff (OfNat.ofNat n : ℚ⟦X⟧) ≠ 0 := by
  rw [map_ofNat]; norm_num

/-- **Closed form for skew Motzkin paths (`main.tex:287`)**:
`2 z^2 (1 + g_0 + h_0 + k_0) = (1 - z)^2 - W`. -/
theorem smSeries_closed_form :
    2 * X ^ 2 * smSeries = (1 - X) ^ 2 - W_series := by
  have h0 := congrArg (evalU 0) F_biv_kernel_eq
  have hF0 : evalU 0 F_biv = 1 := by
    rw [show (0 : ℚ⟦X⟧) = C 0 by simp, evalU_C, evalUConst_zero_F_biv, fSeries_zero]
  simp only [map_mul, map_sub, evalU_bivZ, evalU_bivU, evalU_liftZ, mul_zero, zero_sub,
    hF0, mul_one] at h0
  have hsm : gSeries 0 + hSeries 0 + kSeries 0 = smSeries - 1 := by rw [smSeries_eq_sum]; ring
  rw [hsm] at h0
  have h1pX : (1 + X) * (2 * X ^ 2 * smSeries) = (1 + X) * ((1 - X) ^ 2 - W_series) := by
    linear_combination -2 * h0 - two_mul_zu1_series
  exact mul_left_cancel_of_const_ne_zero (by simp) h1pX

/-- Closed form for `h_0(z)` (`main.tex:282`). -/
theorem hSeries_zero_closed_form :
    2 * X * hSeries 0 = -(-(X ^ 2) + 2 * X - 1 + W_series) := by
  rw [hSeries_zero_eq]; linear_combination smSeries_closed_form

private theorem zu1_mul_zu2 : zu1_series * zu2_series = -(X ^ 2) * (-2 + X ^ 2) := by
  have h4 : 4 * (zu1_series * zu2_series) = 4 * (-(X ^ 2) * (-2 + X ^ 2)) := by
    linear_combination (2 * zu2_series) * two_mul_zu1_series +
      (1 - X + X ^ 2 + X ^ 3 + (1 + X) * W_series) * two_mul_zu2_series -
      (1 + X) ^ 2 * (W_series_sq.trans radicandW_eq)
  exact mul_left_cancel_of_const_ne_zero (const_ofNat_ne_zero 4) h4

/-- Closed form for `g_0(z)` (`main.tex:280`). -/
theorem gSeries_zero_closed_form :
    2 * X ^ 2 * (-2 + X ^ 2) * gSeries 0 =
      -(X ^ 5) + X ^ 3 * W_series - X ^ 2 - X * W_series + 3 * X - 1 + W_series := by
  have h0 := congrArg (evalU 0) G_biv_kernel_eq
  have hG0 : evalU 0 G_biv = gSeries 0 := by
    rw [show (0 : ℚ⟦X⟧) = C 0 by simp, evalU_C, evalUConst_zero_G_biv]
  simp only [map_mul, map_sub, evalU_bivZ, evalU_bivU, evalU_liftZ, mul_zero, zero_sub,
    hG0] at h0
  have hsm0 : 1 + (gSeries 0 + hSeries 0 + kSeries 0) = smSeries := by rw [smSeries_eq_sum]; ring
  have hzg : zu1_series * gSeries 0 = X ^ 2 * smSeries := by linear_combination -h0 + X ^ 2 * hsm0
  have h4 : 2 * (2 * X ^ 2 * (-2 + X ^ 2) * gSeries 0) =
      2 * (-(X ^ 5) + X ^ 3 * W_series - X ^ 2 - X * W_series + 3 * X - 1 + W_series) := by
    linear_combination (4 * gSeries 0) * zu1_mul_zu2 - (4 * zu2_series) * hzg -
      (2 * zu2_series) * smSeries_closed_form - ((1 - X) ^ 2 - W_series) * two_mul_zu2_series -
      (1 + X) * (W_series_sq.trans radicandW_eq)
  exact mul_left_cancel_of_const_ne_zero (const_ofNat_ne_zero 2) h4

/-- Closed form for `k_0(z)` (`main.tex:283`). -/
theorem kSeries_zero_closed_form :
    2 * X ^ 2 * (-2 + X ^ 2) * kSeries 0 =
      -(-(X ^ 4) + X ^ 3 + X ^ 2 * W_series + X * W_series - 3 * X + 1 - W_series) := by
  have h0 := congrArg (evalU 0) K_biv_kernel_eq
  have hK0 : evalU 0 K_biv = kSeries 0 := by
    rw [show (0 : ℚ⟦X⟧) = C 0 by simp, evalU_C, evalUConst_zero_K_biv]
  simp only [map_mul, map_sub, evalU_bivZ, evalU_bivU, evalU_liftZ, mul_zero, zero_sub,
    hK0] at h0
  have hsm0 : gSeries 0 + hSeries 0 + kSeries 0 = smSeries - 1 := by rw [smSeries_eq_sum]; ring
  have hzk : zu1_series * kSeries 0 = X ^ 2 * smSeries - X ^ 2 := by
    linear_combination -h0 + X ^ 2 * hsm0
  have h4 : 2 * (2 * X ^ 2 * (-2 + X ^ 2) * kSeries 0) =
      2 * (-(-(X ^ 4) + X ^ 3 + X ^ 2 * W_series + X * W_series - 3 * X + 1 - W_series)) := by
    linear_combination (4 * kSeries 0) * zu1_mul_zu2 - (4 * zu2_series) * hzk -
      (2 * zu2_series) * smSeries_closed_form -
      ((1 - X) ^ 2 - 2 * X ^ 2 - W_series) * two_mul_zu2_series -
      (1 + X) * (W_series_sq.trans radicandW_eq)
  exact mul_left_cancel_of_const_ne_zero (const_ofNat_ne_zero 2) h4

/-- Direct relation between `u_2(z)` and `smSeries`: `u_2 = z (1 + (1 + z) smSeries)`. -/
theorem u2_series_eq : u2_series = X * (1 + (1 + X) * smSeries) := by
  apply X_mul_left_cancel
  have h2 : 2 * (X * u2_series) = 2 * (X * (X * (1 + (1 + X) * smSeries))) := by
    rw [X_mul_u2_series, two_mul_zu2_series]
    linear_combination -(1 + X) * smSeries_closed_form
  exact mul_left_cancel_of_const_ne_zero (const_ofNat_ne_zero 2) h2

/-! #### Simplified Bivariate Formulas, Level-`j` Extraction, and `u = 1` (`main.tex:297-328`) -/

private theorem smSeries_u2_aux :
    X ^ 2 * (1 + X) * (gSeries 0 + hSeries 0 + kSeries 0) =
      X * u2_series - 2 * X ^ 2 - X ^ 3 := by
  have hsm : gSeries 0 + hSeries 0 + kSeries 0 = smSeries - 1 := by rw [smSeries_eq_sum]; ring
  linear_combination (X ^ 2 * (1 + X)) * hsm - X * u2_series_eq

/-- Simplified formula for `F(u)` (`main.tex:297`). -/
theorem F_biv_simplified :
    (bivZ * bivU - liftZ zu1_series) * F_biv =
      -1 + bivZ - bivZ ^ 2 - bivZ ^ 3 + liftZ u2_series * bivZ := by
  rw [F_biv_kernel_eq]
  have hrhs : -1 + X + X ^ 2 + X ^ 2 * (gSeries 0 + hSeries 0 + kSeries 0) +
      X ^ 3 * (gSeries 0 + hSeries 0 + kSeries 0) = -1 + X - X ^ 2 - X ^ 3 + u2_series * X := by
    linear_combination smSeries_u2_aux
  rw [hrhs]
  simp only [map_add, map_sub, map_neg, map_one, map_mul, map_pow, liftZ_X]

/-- Simplified formula for `G(u)` (`main.tex:298`). -/
theorem G_biv_simplified :
    (bivZ * bivU - liftZ zu1_series) * (1 + bivZ) * G_biv =
      bivZ * (bivZ - liftZ u2_series) := by
  have hmul : (bivZ * bivU - liftZ zu1_series) * (1 + bivZ) * G_biv =
      liftZ ((1 + X) * (-(X ^ 2) - X ^ 2 * (gSeries 0 + hSeries 0 + kSeries 0))) := by
    rw [map_mul, map_add, map_one, liftZ_X]; linear_combination (1 + bivZ) * G_biv_kernel_eq
  rw [hmul, show (1 + X) * (-(X ^ 2) - X ^ 2 * (gSeries 0 + hSeries 0 + kSeries 0)) =
    X * (X - u2_series) by linear_combination -smSeries_u2_aux]
  simp only [map_mul, map_sub, liftZ_X]

/-- Simplified formula for `H(u)` (`main.tex:299`). -/
theorem H_biv_simplified :
    (bivZ * bivU - liftZ zu1_series) * (1 + bivZ) * H_biv =
      bivZ * (-1 - bivZ + 2 * bivZ ^ 2 + bivZ ^ 3 - bivZ * liftZ u2_series) := by
  have hmul : (bivZ * bivU - liftZ zu1_series) * (1 + bivZ) * H_biv =
      liftZ ((1 + X) * (-X - X ^ 3 * (gSeries 0 + hSeries 0 + kSeries 0))) := by
    rw [map_mul, map_add, map_one, liftZ_X]; linear_combination (1 + bivZ) * H_biv_kernel_eq
  rw [hmul, show (1 + X) * (-X - X ^ 3 * (gSeries 0 + hSeries 0 + kSeries 0)) =
    X * (-1 - X + 2 * X ^ 2 + X ^ 3 - X * u2_series) by linear_combination -X * smSeries_u2_aux]
  simp only [map_mul, map_add, map_sub, map_neg, map_one, map_pow, map_ofNat, liftZ_X]

/-- Simplified formula for `K(u)` (`main.tex:300`). -/
theorem K_biv_simplified :
    (bivZ * bivU - liftZ zu1_series) * (1 + bivZ) * K_biv =
      bivZ * (bivZ ^ 2 + 2 * bivZ - liftZ u2_series) := by
  have hmul : (bivZ * bivU - liftZ zu1_series) * (1 + bivZ) * K_biv =
      liftZ ((1 + X) * (-(X ^ 2) * (gSeries 0 + hSeries 0 + kSeries 0))) := by
    rw [map_mul, map_add, map_one, liftZ_X]; linear_combination (1 + bivZ) * K_biv_kernel_eq
  rw [hmul, show (1 + X) * (-(X ^ 2) * (gSeries 0 + hSeries 0 + kSeries 0)) =
    X * (X ^ 2 + 2 * X - u2_series) by linear_combination -smSeries_u2_aux]
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, liftZ_X]

/-- Simplified formula for `F(u) + G(u) + H(u) + K(u)` (`main.tex:304`). -/
theorem sum_biv_simplified :
    (bivZ * bivU - liftZ zu1_series) * (1 + bivZ) * (F_biv + G_biv + H_biv + K_biv) =
      -1 - bivZ + 2 * bivZ ^ 2 + bivZ ^ 3 - bivZ * liftZ u2_series := by
  linear_combination (1 + bivZ) * F_biv_simplified + G_biv_simplified +
    H_biv_simplified + K_biv_simplified

/-- **Level-`j` partial skew Motzkin generating function (`main.tex:308`)**:
`(1 + z) (z u_1)^{j + 1} [u^j](F + G + H + K) = z^j (1 + z - 2 z^2 - z^3 + z u_2)`. -/
theorem partialSeries_closed_form (j : ℕ) :
    (1 + X) * zu1_series ^ (j + 1) * partialSeries j =
      X ^ j * (1 + X - 2 * X ^ 2 - X ^ 3 + X * u2_series) := by
  have hsum : (bivZ * bivU - liftZ zu1_series) *
      (liftZ (1 + X) * (F_biv + G_biv + H_biv + K_biv)) =
      liftZ (-1 - X + 2 * X ^ 2 + X ^ 3 - X * u2_series) := by
    simp only [map_add, map_sub, map_neg, map_one, map_mul, map_pow, map_ofNat, liftZ_X]
    linear_combination sum_biv_simplified
  induction j with
  | zero =>
    have h0 := congrArg (extractU 0) hsum
    simp only [sub_mul, extractU_sub, mul_assoc, extractU_bivZ_mul, extractU_zero_bivU_mul,
      mul_zero, zero_sub, extractU_liftZ_mul, extractU_add, extractU_F_biv, extractU_G_biv,
      extractU_H_biv, extractU_K_biv, ← partialSeries_eq_sum, extractU_liftZ, ↓reduceIte] at h0
    linear_combination -h0
  | succ j ih =>
    have hs := congrArg (extractU (j + 1)) hsum
    simp only [sub_mul, extractU_sub, mul_assoc, extractU_bivZ_mul, extractU_succ_bivU_mul,
      extractU_liftZ_mul, extractU_add, extractU_F_biv, extractU_G_biv, extractU_H_biv,
      extractU_K_biv, ← partialSeries_eq_sum, extractU_liftZ, Nat.succ_ne_zero, ↓reduceIte] at hs
    have hstep : zu1_series * ((1 + X) * partialSeries (j + 1)) =
        X * ((1 + X) * partialSeries j) := by
      linear_combination -hs
    calc (1 + X) * zu1_series ^ (j + 2) * partialSeries (j + 1)
        = zu1_series ^ (j + 1) * (zu1_series * ((1 + X) * partialSeries (j + 1))) := by ring
      _ = zu1_series ^ (j + 1) * (X * ((1 + X) * partialSeries j)) := by rw [hstep]
      _ = X * ((1 + X) * zu1_series ^ (j + 1) * partialSeries j) := by ring
      _ = X * (X ^ j * (1 + X - 2 * X ^ 2 - X ^ 3 + X * u2_series)) := by rw [ih]
      _ = X ^ (j + 1) * (1 + X - 2 * X ^ 2 - X ^ 3 + X * u2_series) := by ring

/-- **All partial skew Motzkin paths (`u = 1`, `main.tex:322`)**:
`2 z (1 + z) (2 z^2 + 3 z - 1) * allPartialSeries = 2 - 3z - 7z^2 - z^3 + z^4 - (2+z)(1+z)W`. -/
theorem allPartialSeries_closed_form :
    2 * X * (1 + X) * (2 * X ^ 2 + 3 * X - 1) * allPartialSeries =
      2 - 3 * X - 7 * X ^ 2 - X ^ 3 + X ^ 4 - (2 + X) * (1 + X) * W_series := by
  have h1 := congrArg (evalU 1) sum_biv_simplified
  have hall : evalU 1 (F_biv + G_biv + H_biv + K_biv) = allPartialSeries := by
    rw [show (1 : ℚ⟦X⟧) = C 1 by simp, evalU_C, evalUConst_one_sum]
  simp only [map_mul, map_add, map_sub, map_neg, map_one, map_pow, map_ofNat,
    evalU_bivZ, evalU_bivU, evalU_liftZ, mul_one, hall] at h1
  have h2 : 2 * ((X - zu1_series) *
      (2 * X * (1 + X) * (2 * X ^ 2 + 3 * X - 1) * allPartialSeries)) =
      2 * ((X - zu1_series) *
        (2 - 3 * X - 7 * X ^ 2 - X ^ 3 + X ^ 4 - (2 + X) * (1 + X) * W_series)) := by
    linear_combination (4 * X * (2 * X ^ 2 + 3 * X - 1)) * h1 -
      (4 * X * (2 * X ^ 2 + 3 * X - 1)) * X_mul_u2_series -
      (2 * X * (2 * X ^ 2 + 3 * X - 1)) * two_mul_zu2_series +
      (2 - 3 * X - 7 * X ^ 2 - X ^ 3 + X ^ 4 - (2 + X) * (1 + X) * W_series) *
        two_mul_zu1_series -
      ((2 + X) * (1 + X) ^ 2) * (W_series_sq.trans radicandW_eq)
  have hmul := mul_left_cancel_of_const_ne_zero (const_ofNat_ne_zero 2) h2
  exact mul_left_cancel_of_const_ne_zero (by simp) hmul

/-! ### Exact Leading Coefficients (`main.tex:291, 314-317, 327`) -/

private def nextLayerRow (prev : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range (prev.length + 1)).map fun j =>
    let cur := prev.getD j (0, 0, 0, 0)
    let nxt := prev.getD (j + 1) (0, 0, 0, 0)
    let fVal := match j with
      | 0 => 0
      | j' + 1 => let p := prev.getD j' (0, 0, 0, 0); p.1 + p.2.1 + p.2.2.1
    (fVal, nxt.1 + nxt.2.1 + nxt.2.2.1 + nxt.2.2.2,
      cur.1 + cur.2.1 + cur.2.2.1 + cur.2.2.2, nxt.2.1 + nxt.2.2.1 + nxt.2.2.2)

private def layerRow : ℕ → List (ℕ × ℕ × ℕ × ℕ)
  | 0 => [(1, 0, 0, 0)]
  | n + 1 => nextLayerRow (layerRow n)

private theorem layerRow_length (n : ℕ) : (layerRow n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [layerRow, nextLayerRow, ih]

private theorem layerRow_getD (n j : ℕ) :
    (layerRow n).getD j (0, 0, 0, 0) = (fCount n j, gCount n j, hCount n j, kCount n j) := by
  induction n generalizing j with
  | zero => cases j <;> simp [layerRow]
  | succ n ih =>
    by_cases hj : j < n + 2
    · have hidx : j < (nextLayerRow (layerRow n)).length := by
        simp [nextLayerRow, layerRow_length n, hj]
      rw [layerRow, List.getD_eq_getElem _ _ hidx]
      simp only [nextLayerRow, List.getElem_map, List.getElem_range]
      rw [ih j, ih (j + 1)]
      cases j with
      | zero => simp [gCount_succ, hCount_succ, kCount_succ]
      | succ j' =>
        dsimp only
        rw [ih j']
        simp [fCount_succ_succ, gCount_succ, hCount_succ, kCount_succ]
    · have hlen : (layerRow (n + 1)).length ≤ j := by rw [layerRow_length]; omega
      rw [List.getD_eq_default _ _ hlen]
      have hlt : n + 1 < j := by omega
      simp [fCount_eq_zero_of_lt hlt, gCount_eq_zero_of_lt hlt,
        hCount_eq_zero_of_lt hlt, kCount_eq_zero_of_lt hlt]

private def partialCountFast (n j : ℕ) : ℕ :=
  let t := (layerRow n).getD j (0, 0, 0, 0)
  t.1 + t.2.1 + t.2.2.1 + t.2.2.2

private theorem partialCountFast_eq (n j : ℕ) :
    partialSkewMotzkinCount n j = partialCountFast n j := by
  rw [partialSkewMotzkinCount_eq_sum, partialCountFast, layerRow_getD]

private def allPartialCountFast (n : ℕ) : ℕ :=
  (layerRow n).foldr (fun t acc => t.1 + t.2.1 + t.2.2.1 + t.2.2.2 + acc) 0

private theorem allPartialCountFast_eq (n : ℕ) :
    allPartialSkewMotzkinCount n = allPartialCountFast n := by
  rw [allPartialSkewMotzkinCount_eq_sum_range]
  have hfold : ∀ (l : List (ℕ × ℕ × ℕ × ℕ)),
      l.foldr (fun t acc => t.1 + t.2.1 + t.2.2.1 + t.2.2.2 + acc) 0 =
        ∑ j ∈ Finset.range l.length,
          let t := l.getD j (0, 0, 0, 0)
          t.1 + t.2.1 + t.2.2.1 + t.2.2.2 := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.foldr_cons, List.length_cons, ih, Finset.sum_range_succ']
      simp [add_comm]
  rw [allPartialCountFast, hfold, layerRow_length]
  refine Finset.sum_congr rfl fun j _ => by rw [partialCountFast_eq, partialCountFast]

/-- Leading coefficients of skew Motzkin paths (`n = 0..11`, OEIS A082582, `main.tex:291`). -/
theorem skewMotzkinCount_values :
    (List.range 12).map skewMotzkinCount =
      [1, 1, 2, 5, 13, 35, 97, 275, 794, 2327, 6905, 20705] := by
  have h : (List.range 12).map skewMotzkinCount =
      (List.range 12).map (fun n => partialCountFast n 0) :=
    List.map_congr_left fun n _ => by rw [skewMotzkinCount_eq_partialZero, partialCountFast_eq]
  rw [h]; decide

/-- Leading coefficients of partial skew Motzkin paths landing at level `1`
(`n = 1..11`, `main.tex:314`). -/
theorem partialSkewMotzkinCount_level1_values :
    (List.range 11).map (fun i => partialSkewMotzkinCount (i + 1) 1) =
      [1, 2, 5, 13, 36, 102, 295, 866, 2574, 7730, 23419] := by
  rw [List.map_congr_left fun i _ => partialCountFast_eq (i + 1) 1]; decide

/-- Leading coefficients of partial skew Motzkin paths landing at level `2`
(`n = 2..12`, `main.tex:315`). -/
theorem partialSkewMotzkinCount_level2_values :
    (List.range 11).map (fun i => partialSkewMotzkinCount (i + 2) 2) =
      [1, 3, 9, 26, 77, 230, 694, 2110, 6459, 19890, 61577] := by
  rw [List.map_congr_left fun i _ => partialCountFast_eq (i + 2) 2]; decide

/-- Leading coefficients of partial skew Motzkin paths landing at level `3`
(`n = 3..12`, `main.tex:316`). -/
theorem partialSkewMotzkinCount_level3_values :
    (List.range 10).map (fun i => partialSkewMotzkinCount (i + 3) 3) =
      [1, 4, 14, 45, 143, 451, 1421, 4478, 14129, 44654] := by
  rw [List.map_congr_left fun i _ => partialCountFast_eq (i + 3) 3]; decide

/-- Leading coefficients of partial skew Motzkin paths landing at level `4`
(`n = 4..12`, `main.tex:317`). -/
theorem partialSkewMotzkinCount_level4_values :
    (List.range 9).map (fun i => partialSkewMotzkinCount (i + 4) 4) =
      [1, 5, 20, 71, 242, 806, 2653, 8670, 28213] := by
  rw [List.map_congr_left fun i _ => partialCountFast_eq (i + 4) 4]; decide

/-- Leading coefficients of all partial skew Motzkin paths (`n = 0..10`, `main.tex:327`). -/
theorem allPartialSkewMotzkinCount_values :
    (List.range 11).map allPartialSkewMotzkinCount =
      [1, 2, 5, 14, 40, 117, 348, 1049, 3196, 9823, 30413] := by
  rw [List.map_congr_left fun n _ => allPartialCountFast_eq n]; decide

end Papers.arxiv_2203_14999
