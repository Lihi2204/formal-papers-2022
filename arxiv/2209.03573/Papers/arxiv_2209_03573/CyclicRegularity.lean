module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Chung, Nicholas Sieger, "Quasi-Random
   Influences of Boolean Functions", arXiv:2209.03573 (v1), https://arxiv.org/abs/2209.03573v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.CyclicRegularity
public import Papers.arxiv_2209_03573.QuasiRandomProperties

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $\mathbb{R}$-Regularity, Cyclic $\mathbb{Z}/2^n\mathbb{Z}$-Regularity, and Conjecture 8.3

This module formalizes $(\varepsilon, d)$ $\mathbb{R}$-regularity, cyclic
$\mathbb{Z}/2^n\mathbb{Z}$-regularity, the binary digit transfer $z \mapsto z^*$, the Chung–Graham
all-ones cyclic regularity lemma (Lemma 7.5), the dyadic block-factorization proof and repaired
statement of Theorem 4.4 (together with compiling counterexamples for the two literal typos in
`arXiv:2209.03573v1`), and Conjecture 8.3 from Sections 4, 7, and 8 of `arXiv:2209.03573v1`
(*Quasi-Random Influences of Boolean Functions* by Fan Chung and Nicholas Sieger), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_03573.IsRRegular`,
  `Papers.arxiv_2209_03573.isRRegular_iff_isLowDegreeWalshRegular`,
  `Papers.arxiv_2209_03573.exists_isRRegular_not_succ`: $(\varepsilon, d)$
  $\mathbb{R}$-regularity, bridge to `BooleanFunction.IsLowDegreeWalshRegular`, and strict degree
  hierarchy separation via weight-$(d + 1)$ characters.
- `Papers.arxiv_2209_03573.IsCyclicRegular`, `Papers.arxiv_2209_03573.zmodToBitVec`,
  `Papers.arxiv_2209_03573.fourierChar_allOnesVec_zmodToBitVec`,
  `Papers.arxiv_2209_03573.norm_cyclicTwoPowFourierCoeff_allOnesVec_le`,
  `Papers.arxiv_2209_03573.exists_const_allOnes_isCyclicRegular`: cyclic
  $\mathbb{Z}/2^n\mathbb{Z}$-regularity, binary transfer $z \mapsto z^*$, and Lemma 7.5.
- `Papers.arxiv_2209_03573.prefixOnesVec`,
  `Papers.arxiv_2209_03573.cyclicTwoPowFourierCoeff_prefixOnesVec_eq_ite`,
  `Papers.arxiv_2209_03573.norm_cyclicTwoPowFourierCoeff_prefixOnesVec_le`,
  `Papers.arxiv_2209_03573.isCyclicRegular_prefixOnesVec_and_not_isRRegular`,
  `Papers.arxiv_2209_03573.exists_consts_cyclicRegular_not_isRRegular`: exact dyadic block
  factorization and repaired Theorem 4.4.
- `Papers.arxiv_2209_03573.counterexample_sign_typo_thm44`,
  `Papers.arxiv_2209_03573.counterexample_fixed_weight_cyclicRegular`: compiling counterexamples
  for the literal sign and exponent expressions in Theorem 4.4.
- `Papers.arxiv_2209_03573.lowDegreeImpliesCyclicRegularityConjecture_iff`,
  `Papers.arxiv_2209_03573.HasSpectralDiscrepancy.isRRegular_of_le`,
  `Papers.arxiv_2209_03573.isCyclicRegular_of_hasSpectralDiscrepancy_of_conjecture`:
  Conjecture 8.3 and its conditional spectral-discrepancy implication.

## Source correspondence

`booleanqr-v1.tex` (`arXiv:2209.03573v1`):

- `\label{property low degree fourier}` (L574–581): `IsRRegular`, `IsRRegular.mono_deg`,
  `IsRRegular.mono_eps`, `isRRegular_iff_isLowDegreeWalshRegular`, `exists_isRRegular_not_succ`.
- `\label{property mod 2^n regularity}` (L592–597): `IsCyclicRegular`, `IsCyclicRegular.mono`.
- `\label{defn transfer F_2^n to Z/2^nZ}` (L1151–1156): `zmodToBitVec`, `sum_zmodToBitVec_two_pow`,
  `zmodToBitVec_bijective`, `fourierChar_allOnesVec_zmodToBitVec`.
- `\label{lem all ones vector is Zp pseudorandom}` (L1161–1165):
  `norm_cyclicTwoPowFourierCoeff_allOnesVec_le`, `isCyclicRegular_allOnesVec`,
  `exists_const_allOnes_isCyclicRegular`, `not_isRRegular_allOnesVec`.
- `\label{thm relation to Z/2^nZ regularity}` (L603–605, L1167–1195): `prefixCoordSet`,
  `prefixOnesVec`, `prefixOnesVec_eq_subcubeCombine`, `hammingNorm_prefixOnesVec`,
  `cyclicTwoPowFourierCoeff_prefixOnesVec_eq_ite`,
  `norm_cyclicTwoPowFourierCoeff_prefixOnesVec_le`,
  `isCyclicRegular_prefixOnesVec_and_not_isRRegular`, `exists_consts_cyclicRegular_not_isRRegular`,
  `counterexample_sign_typo_thm44`, `counterexample_fixed_weight_cyclicRegular`.
- `\label{conj relation to Z/2^nZ regularity}` (L1269–1271):
  `lowDegreeImpliesCyclicRegularityConjecture_iff`, `HasSpectralDiscrepancy.isRRegular_of_le`,
  `isCyclicRegular_of_hasSpectralDiscrepancy_of_conjecture`.

## Formalization Notes

- In Theorem 4.4 (`\label{thm relation to Z/2^nZ regularity}`, L604 vs L1168, L1184–1194):
  1. Line 604 writes $k = -C_0 \ln(1 / \varepsilon)$, which is negative for $0 < \varepsilon < 1$
     and $C_0 > 0$ (`counterexample_sign_typo_thm44`), whereas line 1168 writes
     $k = \lceil -C_0 \ln(\varepsilon) \rceil = \lceil C_0 \ln(1 / \varepsilon) \rceil$.
  2. In line 1184, the surviving factor $\mathbb{E}_{0 \le y < 2^{n-k}} [\chi_{\mathbf{1}}(y^*)
     \omega_{n-k}^{a y}]$ has dimension $m = n - k = |\gamma|$ rather than $k$, so Lemma 7.5 bounds
     it by $C (\sqrt{2 + \sqrt{2}} / 2)^{|\gamma|}$ rather than
     $C (\sqrt{2 + \sqrt{2}} / 2)^k$. Indeed, for $|\gamma| = 1$ ($k = n - 1$ arbitrarily large),
     evaluating at frequency $c = 2^{n-1}$ gives exact correlation $1$
     (`counterexample_fixed_weight_cyclicRegular`). Choosing $|\gamma| = m = \lceil C_0 \ln(1 /
     \varepsilon) \rceil + C_1$ yields $\varepsilon$-$\mathbb{Z}/2^n\mathbb{Z}$-regularity while
     failing $(\delta, d)$ $\mathbb{R}$-regularity for all $\delta \le 1$ and $d \ge m$ (in
     particular $d = n - m + 1$ when $n \ge 2 m - 1$; see
     `isCyclicRegular_prefixOnesVec_and_not_isRRegular` and
     `exists_consts_cyclicRegular_not_isRRegular`).
-/

public section

namespace Papers.arxiv_2209_03573

open scoped BigOperators

/-! ### 1. $(\varepsilon, d)$ $\mathbb{R}$-Regularity and Hierarchy Separation -/

/-- $(\varepsilon, d)$ $\mathbb{R}$-regularity: a
$\{1, -1\}$-valued Boolean function $f : \mathbb{F}_2^n \to \{1, -1\}$ satisfies
$|\widehat{f}(\gamma)| < \varepsilon$ whenever $|\gamma| \le d$. -/
def IsRRegular {n : ℕ} (ε : ℝ) (d : ℕ) (f : (Fin n → ZMod 2) → ℝ) : Prop :=
  IsBoolPM f ∧ ∀ γ : Fin n → ZMod 2, hammingNorm γ ≤ d → |fourierCoeff f γ| < ε

/-- Definitional unfolding of `IsRRegular`. -/
theorem isRRegular_def {n : ℕ} (ε : ℝ) (d : ℕ) (f : (Fin n → ZMod 2) → ℝ) :
    IsRRegular ε d f =
      (IsBoolPM f ∧ ∀ γ : Fin n → ZMod 2, hammingNorm γ ≤ d → |fourierCoeff f γ| < ε) := by
  rfl

@[simp, grind =] theorem isRRegular_iff {n : ℕ} {ε : ℝ} {d : ℕ} {f : (Fin n → ZMod 2) → ℝ} :
    IsRRegular ε d f ↔
      IsBoolPM f ∧ ∀ γ : Fin n → ZMod 2, hammingNorm γ ≤ d → |fourierCoeff f γ| < ε := by
  exact Iff.rfl

/-- Degree monotonicity of `IsRRegular`: $(\varepsilon, d_2)$ $\mathbb{R}$-regularity implies
$(\varepsilon, d_1)$ $\mathbb{R}$-regularity for $d_1 \le d_2$. -/
theorem IsRRegular.mono_deg {n d₁ d₂ : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hd : d₁ ≤ d₂) (hf : IsRRegular ε d₂ f) : IsRRegular ε d₁ f :=
  ⟨hf.1, fun γ hγ ↦ hf.2 γ (hγ.trans hd)⟩

/-- Error-bound monotonicity of `IsRRegular`. -/
theorem IsRRegular.mono_eps {n d : ℕ} {ε₁ ε₂ : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hε : ε₁ ≤ ε₂) (hf : IsRRegular ε₁ d f) : IsRRegular ε₂ d f :=
  ⟨hf.1, fun γ hγ ↦ (hf.2 γ hγ).trans_le hε⟩

/-- Agreement between `BooleanFunction.walshFourierCoeff` and `fourierCoeff` on `Fin n → ZMod 2`.
-/
theorem walshFourierCoeff_eq_fourierCoeff {n : ℕ} (f : (Fin n → ZMod 2) → ℝ)
    (γ : Fin n → ZMod 2) :
    BooleanFunction.walshFourierCoeff f γ = fourierCoeff f γ := by
  rw [BooleanFunction.walshFourierCoeff_apply, fourierCoeff_apply]
  exact Finset.expect_congr rfl fun x _ ↦ by rw [fourierChar_apply]

/-- Equivalence between `IsRRegular` and `BooleanFunction.IsLowDegreeWalshRegular`. -/
theorem isRRegular_iff_isLowDegreeWalshRegular {n : ℕ} {ε : ℝ} {d : ℕ}
    {f : (Fin n → ZMod 2) → ℝ} :
    IsRRegular ε d f ↔ BooleanFunction.IsLowDegreeWalshRegular ε d f := by
  rw [isRRegular_iff, BooleanFunction.isLowDegreeWalshRegular_iff, isBoolPM_iff]
  simp_rw [walshFourierCoeff_eq_fourierCoeff]

/-- Initial coordinate set $\{i \in \mathrm{Fin}\,n \mid i < m\}$ of size $m$ when $m \le n$. -/
def prefixCoordSet (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ i.val < m)

/-- Definitional unfolding of `prefixCoordSet`. -/
theorem prefixCoordSet_def (n m : ℕ) :
    prefixCoordSet n m = Finset.univ.filter (fun i : Fin n ↦ i.val < m) := by
  rfl

@[simp, grind =] theorem mem_prefixCoordSet_iff {n m : ℕ} {i : Fin n} :
    i ∈ prefixCoordSet n m ↔ i.val < m := by
  simp [prefixCoordSet]

@[simp] theorem card_prefixCoordSet {n m : ℕ} (hm : m ≤ n) :
    (prefixCoordSet n m).card = m := by
  have h1 : (prefixCoordSet n m).card = Fintype.card (Fin m) := by
    refine Finset.card_bij (fun i hi ↦ (⟨i.val, mem_prefixCoordSet_iff.mp hi⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun k _ ↦ ⟨⟨k.val, k.isLt.trans_le hm⟩, mem_prefixCoordSet_iff.mpr k.isLt, rfl⟩)
  simpa using h1

/-- Indicator vector in `Fin n → ZMod 2` supported on the first $m$ coordinates. -/
def prefixOnesVec (n m : ℕ) : Fin n → ZMod 2 :=
  fun i ↦ if i.val < m then 1 else 0

/-- Definitional unfolding of `prefixOnesVec`. -/
theorem prefixOnesVec_def (n m : ℕ) :
    prefixOnesVec n m = fun i ↦ if i.val < m then 1 else 0 := by
  rfl

@[simp, grind =] theorem prefixOnesVec_apply (n m : ℕ) (i : Fin n) :
    prefixOnesVec n m i = if i.val < m then 1 else 0 := by
  rfl

/-- `prefixOnesVec n m` coincides with $\mathbf{1} \otimes_S 0$ on `S = prefixCoordSet n m`. -/
theorem prefixOnesVec_eq_subcubeCombine (n m : ℕ) :
    prefixOnesVec n m = subcubeCombine (prefixCoordSet n m) (allOnesVec _) 0 := by
  ext i
  by_cases hi : i ∈ prefixCoordSet n m
  · have hlt : i.val < m := mem_prefixCoordSet_iff.mp hi
    simp [hi, hlt]
  · have hge : ¬ i.val < m := fun h ↦ hi (mem_prefixCoordSet_iff.mpr h)
    simp [hi, hge]

@[simp] theorem hammingNorm_prefixOnesVec {n m : ℕ} (hm : m ≤ n) :
    hammingNorm (prefixOnesVec n m) = m := by
  rw [prefixOnesVec_eq_subcubeCombine, hammingNorm_subcubeCombine_zero_right,
    hammingNorm_allOnesVec, Fintype.card_coe, card_prefixCoordSet hm]

/-- A Walsh–Fourier character `fourierChar δ` is $(\varepsilon, d)$ $\mathbb{R}$-regular whenever
$\varepsilon > 0$ and $d < |\delta|$. -/
theorem isRRegular_fourierChar_of_lt_hammingNorm {n d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {δ : Fin n → ZMod 2} (hd : d < hammingNorm δ) :
    IsRRegular ε d (fourierChar δ) := by
  refine ⟨isBoolPM_fourierChar δ, fun γ hγ ↦ ?_⟩
  have hne : δ ≠ γ := fun h ↦ by subst h; omega
  rw [fourierCoeff_fourierChar, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, abs_zero]
  exact hε

/-- A Walsh–Fourier character `fourierChar δ` fails $(\varepsilon, d)$ $\mathbb{R}$-regularity
whenever $\varepsilon \le 1$ and $|\delta| \le d$. -/
theorem not_isRRegular_fourierChar_of_hammingNorm_le {n d : ℕ} {ε : ℝ} (hε : ε ≤ 1)
    {δ : Fin n → ZMod 2} (hd : hammingNorm δ ≤ d) :
    ¬ IsRRegular ε d (fourierChar δ) := by
  intro h
  have h1 := h.2 δ hd
  rw [fourierCoeff_fourierChar, ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim, abs_one] at h1
  linarith

/-- Strict hierarchy separation for `IsRRegular`: when $d + 1 \le n$ and $0 < \varepsilon \le 1$,
there exists $f : \mathbb{F}_2^n \to \{1, -1\}$ (namely $\chi_\gamma$ with $|\gamma| = d + 1$) that
is $(\varepsilon, d)$ $\mathbb{R}$-regular but not $(\varepsilon, d + 1)$ $\mathbb{R}$-regular. -/
theorem exists_isRRegular_not_succ {n d : ℕ} {ε : ℝ} (hd : d + 1 ≤ n) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∃ f : (Fin n → ZMod 2) → ℝ, IsRRegular ε d f ∧ ¬ IsRRegular ε (d + 1) f := by
  refine ⟨fourierChar (prefixOnesVec n (d + 1)), ?_, ?_⟩
  · exact isRRegular_fourierChar_of_lt_hammingNorm hε0 (by simp [hammingNorm_prefixOnesVec hd])
  · exact not_isRRegular_fourierChar_of_hammingNorm_le hε1 (by simp [hammingNorm_prefixOnesVec hd])

/-! ### 2. $\mathbb{Z}/2^n\mathbb{Z}$-Regularity, Binary Transfer, and Chung–Graham Lemma 7.5 -/

/-- $\mathbb{Z}/2^n\mathbb{Z}$-regularity with error bound $\varepsilon$. -/
def IsCyclicRegular {n : ℕ} (ε : ℝ) (f : ZMod (2 ^ n) → ℝ) : Prop :=
  BooleanFunction.IsCyclicTwoPowRegular ε f

/-- Definitional unfolding of `IsCyclicRegular`. -/
theorem isCyclicRegular_def {n : ℕ} (ε : ℝ) (f : ZMod (2 ^ n) → ℝ) :
    IsCyclicRegular ε f = BooleanFunction.IsCyclicTwoPowRegular ε f := by
  rfl

@[simp, grind =] theorem isCyclicRegular_iff {n : ℕ} {ε : ℝ} {f : ZMod (2 ^ n) → ℝ} :
    IsCyclicRegular ε f ↔ BooleanFunction.IsCyclicTwoPowRegular ε f := by
  exact Iff.rfl

/-- Explicit character-correlation characterization of `IsCyclicRegular`. -/
theorem isCyclicRegular_iff_forall {n : ℕ} {ε : ℝ} {f : ZMod (2 ^ n) → ℝ} :
    IsCyclicRegular ε f ↔ (∀ z, f z = 1 ∨ f z = -1) ∧
      ∀ j : ZMod (2 ^ n), j ≠ 0 → ‖BooleanFunction.cyclicTwoPowFourierCoeff f j‖ < ε := by
  rw [isCyclicRegular_iff, BooleanFunction.isCyclicTwoPowRegular_iff]

/-- Error-bound monotonicity of `IsCyclicRegular`. -/
theorem IsCyclicRegular.mono {n : ℕ} {ε₁ ε₂ : ℝ} {f : ZMod (2 ^ n) → ℝ}
    (hε : ε₁ ≤ ε₂) (hf : IsCyclicRegular ε₁ f) : IsCyclicRegular ε₂ f :=
  isCyclicRegular_iff.mpr ((isCyclicRegular_iff.mp hf).mono hε)

/-- Binary digit transfer $z \mapsto z^*$ sending
$z \in \mathbb{Z}/2^n\mathbb{Z}$ to its binary expansion vector in `Fin n → ZMod 2`. -/
def zmodToBitVec (n : ℕ) : ZMod (2 ^ n) → (Fin n → ZMod 2) :=
  BooleanFunction.zmodTwoPowEquivBitVec n

/-- Definitional unfolding of `zmodToBitVec`. -/
theorem zmodToBitVec_def (n : ℕ) :
    zmodToBitVec n = BooleanFunction.zmodTwoPowEquivBitVec n := by
  rfl

@[simp, grind =] theorem zmodToBitVec_apply (n : ℕ) (z : ZMod (2 ^ n)) :
    zmodToBitVec n z = BooleanFunction.zmodTwoPowEquivBitVec n z := by
  rfl

/-- Explicit $i$th binary digit formula for `zmodToBitVec`. -/
theorem zmodToBitVec_coord (n : ℕ) (z : ZMod (2 ^ n)) (i : Fin n) :
    zmodToBitVec n z i = (((z.val / 2 ^ i.val) % 2 : ℕ) : ZMod 2) := by
  simp

/-- Binary expansion identity $\sum_{i=0}^{n-1} z^*_i 2^i = z$. -/
theorem sum_zmodToBitVec_two_pow (n : ℕ) (z : ZMod (2 ^ n)) :
    ∑ i : Fin n, (zmodToBitVec n z i).val * 2 ^ i.val = z.val := by
  simpa using BooleanFunction.sum_bit_two_pow_val z

/-- Bijectivity of `zmodToBitVec n`. -/
theorem zmodToBitVec_bijective (n : ℕ) : Function.Bijective (zmodToBitVec n) := by
  rw [zmodToBitVec_def]
  exact (BooleanFunction.zmodTwoPowEquivBitVec n).bijective

/-- Transferring the all-ones character $\chi_{\mathbf{1}}$ along `zmodToBitVec` yields
`BooleanFunction.dyadicParitySign`. -/
theorem fourierChar_allOnesVec_zmodToBitVec (n : ℕ) (z : ZMod (2 ^ n)) :
    fourierChar (allOnesVec (Fin n)) (zmodToBitVec n z) =
      BooleanFunction.dyadicParitySign n z := by
  rw [fourierChar_eq_prod, zmodToBitVec_apply, BooleanFunction.dyadicParitySign_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [allOnesVec_apply, one_mul]

/-- Explicit Chung–Graham correlation bound for $z \mapsto \chi_{\mathbf{1}}(z^*)$. -/
theorem norm_cyclicTwoPowFourierCoeff_allOnesVec_le (n : ℕ) (j : ZMod (2 ^ n)) :
    ‖BooleanFunction.cyclicTwoPowFourierCoeff
        (fun z ↦ fourierChar (allOnesVec (Fin n)) (zmodToBitVec n z)) j‖ ≤
      (2 / Real.sqrt (2 + Real.sqrt 2)) * (Real.sqrt (2 + Real.sqrt 2) / 2) ^ n := by
  simp_rw [fourierChar_allOnesVec_zmodToBitVec]
  exact BooleanFunction.norm_cyclicTwoPowFourierCoeff_dyadicParitySign_le n j

/-- $z \mapsto \chi_{\mathbf{1}}(z^*)$ is $\varepsilon$-$\mathbb{Z}/2^n\mathbb{Z}$-regular whenever
$\varepsilon > (2 / \sqrt{2 + \sqrt{2}}) (\sqrt{2 + \sqrt{2}} / 2)^n$. -/
theorem isCyclicRegular_allOnesVec {n : ℕ} {ε : ℝ}
    (hε : (2 / Real.sqrt (2 + Real.sqrt 2)) * (Real.sqrt (2 + Real.sqrt 2) / 2) ^ n < ε) :
    IsCyclicRegular ε (fun z ↦ fourierChar (allOnesVec (Fin n)) (zmodToBitVec n z)) := by
  rw [isCyclicRegular_iff]
  simp_rw [fourierChar_allOnesVec_zmodToBitVec]
  exact BooleanFunction.isCyclicTwoPowRegular_dyadicParitySign hε

/-- Lemma 7.5: there exists an absolute positive
constant $C > 0$ such that $z \mapsto \chi_{\mathbf{1}}(z^*)$ is
$C (\sqrt{2 + \sqrt{2}} / 2)^n$-$\mathbb{Z}/2^n\mathbb{Z}$-regular for every $n \in \mathbb{N}$. -/
theorem exists_const_allOnes_isCyclicRegular :
    ∃ C > 0, ∀ n : ℕ, IsCyclicRegular (C * (Real.sqrt (2 + Real.sqrt 2) / 2) ^ n)
      (fun z ↦ fourierChar (allOnesVec (Fin n)) (zmodToBitVec n z)) := by
  obtain ⟨C, hC, hreg⟩ := BooleanFunction.exists_const_isCyclicTwoPowRegular_dyadicParitySign
  refine ⟨C, hC, fun n ↦ ?_⟩
  rw [isCyclicRegular_iff]
  simp_rw [fourierChar_allOnesVec_zmodToBitVec]
  exact hreg n

/-- The all-ones Walsh character $\chi_{\mathbf{1}}$ fails $(\varepsilon, n)$
$\mathbb{R}$-regularity for every $\varepsilon \le 1$. -/
theorem not_isRRegular_allOnesVec {n : ℕ} {ε : ℝ} (hε : ε ≤ 1) :
    ¬ IsRRegular ε n (fourierChar (allOnesVec (Fin n))) :=
  not_isRRegular_fourierChar_of_hammingNorm_le hε (by simp)

/-! ### 3. Dyadic Block Factorization and Repaired Theorem 4.4 -/

private lemma add_two_pow_mul_lt {n m : ℕ} (hm : m ≤ n) (y : ZMod (2 ^ m))
    (x : ZMod (2 ^ (n - m))) :
    y.val + 2 ^ m * x.val < 2 ^ n := by
  have hy : y.val < 2 ^ m := ZMod.val_lt y
  have hx : x.val + 1 ≤ 2 ^ (n - m) := ZMod.val_lt x
  have hpow : 2 ^ m * 2 ^ (n - m) = 2 ^ n := by rw [← pow_add, Nat.add_sub_cancel' hm]
  calc y.val + 2 ^ m * x.val
      < 2 ^ m + 2 ^ m * x.val := Nat.add_lt_add_right hy _
    _ = 2 ^ m * (x.val + 1) := by ring
    _ ≤ 2 ^ m * 2 ^ (n - m) := Nat.mul_le_mul_left _ hx
    _ = 2 ^ n := hpow

private def dyadicSplitEquiv {n m : ℕ} (hm : m ≤ n) :
    ZMod (2 ^ m) × ZMod (2 ^ (n - m)) ≃ ZMod (2 ^ n) where
  toFun p := ((p.1.val + 2 ^ m * p.2.val : ℕ) : ZMod (2 ^ n))
  invFun z := (((z.val % 2 ^ m : ℕ) : ZMod (2 ^ m)), ((z.val / 2 ^ m : ℕ) : ZMod (2 ^ (n - m))))
  left_inv := fun ⟨y, x⟩ ↦ by
    dsimp
    have hlt := add_two_pow_mul_lt hm y x
    have hy : y.val < 2 ^ m := ZMod.val_lt y
    have hpos : 0 < 2 ^ m := by positivity
    rw [ZMod.val_natCast_of_lt hlt]
    have hmod : (y.val + 2 ^ m * x.val) % 2 ^ m = y.val := by
      rw [mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
    have hdiv : (y.val + 2 ^ m * x.val) / 2 ^ m = x.val := by
      rw [mul_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hy, zero_add]
    rw [hmod, hdiv, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  right_inv z := by
    dsimp
    have hz : z.val < 2 ^ m * 2 ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_cancel' hm]; exact ZMod.val_lt z
    have hmod_lt : z.val % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
    have hdiv_lt : z.val / 2 ^ m < 2 ^ (n - m) := by
      rwa [Nat.div_lt_iff_lt_mul (by positivity), mul_comm]
    rw [ZMod.val_natCast_of_lt hmod_lt, ZMod.val_natCast_of_lt hdiv_lt,
      Nat.mod_add_div, ZMod.natCast_zmod_val]

private lemma val_dyadicSplitEquiv {n m : ℕ} (hm : m ≤ n) (y : ZMod (2 ^ m))
    (x : ZMod (2 ^ (n - m))) :
    (dyadicSplitEquiv hm (y, x)).val = y.val + 2 ^ m * x.val :=
  ZMod.val_natCast_of_lt (add_two_pow_mul_lt hm y x)

private lemma fourierChar_prefixOnesVec_dyadicSplitEquiv {n m : ℕ} (hm : m ≤ n)
    (y : ZMod (2 ^ m)) (x : ZMod (2 ^ (n - m))) :
    fourierChar (prefixOnesVec n m) (zmodToBitVec n (dyadicSplitEquiv hm (y, x))) =
      BooleanFunction.dyadicParitySign m y := by
  rw [fourierChar_eq_prod, BooleanFunction.dyadicParitySign_apply,
    ← Finset.prod_mul_prod_compl (prefixCoordSet n m)]
  have hcompl : ∏ i ∈ (prefixCoordSet n m)ᶜ,
      (-1 : ℝ) ^ (prefixOnesVec n m i * zmodToBitVec n (dyadicSplitEquiv hm (y, x)) i).val = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      have hge : ¬ i.val < m := by simpa [mem_prefixCoordSet_iff] using hi
      simp [hge]
  rw [hcompl, mul_one]
  refine Finset.prod_bij (fun i hi ↦ (⟨i.val, mem_prefixCoordSet_iff.mp hi⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j.val, j.isLt.trans_le hm⟩, mem_prefixCoordSet_iff.mpr j.isLt, rfl⟩)
    (fun i hi ↦ ?_)
  have hlt : i.val < m := mem_prefixCoordSet_iff.mp hi
  rw [prefixOnesVec_apply, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim, one_mul, zmodToBitVec_apply,
    BooleanFunction.val_zmodTwoPowEquivBitVec_apply,
    BooleanFunction.val_zmodTwoPowEquivBitVec_apply, val_dyadicSplitEquiv hm y x]
  dsimp
  have hpow : 2 ^ m = 2 ^ i.val * (2 * 2 ^ (m - 1 - i.val)) := by
    have hexp : i.val + (1 + (m - 1 - i.val)) = m := by omega
    calc 2 ^ m = 2 ^ (i.val + (1 + (m - 1 - i.val))) := by rw [hexp]
      _ = 2 ^ i.val * (2 * 2 ^ (m - 1 - i.val)) := by rw [pow_add, pow_add, pow_one]
  have hmul : y.val + 2 ^ m * x.val =
      y.val + (2 * (2 ^ (m - 1 - i.val) * x.val)) * 2 ^ i.val := by
    calc y.val + 2 ^ m * x.val
        = y.val + (2 ^ i.val * (2 * 2 ^ (m - 1 - i.val))) * x.val :=
          congrArg (fun t ↦ y.val + t * x.val) hpow
      _ = y.val + (2 * (2 ^ (m - 1 - i.val) * x.val)) * 2 ^ i.val := by ring
  rw [hmul, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ i.val)]
  congr 1; omega

private lemma geom_sum_mul_sub_one (ω : ℂ) :
    ∀ N : ℕ, (∑ r ∈ Finset.range N, ω ^ r) * (ω - 1) = ω ^ N - 1
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, add_mul, geom_sum_mul_sub_one ω N, pow_succ]
    ring

private lemma expect_exp_two_pi_mul_eq_zero {k b : ℕ} (hb0 : b ≠ 0) (hbk : b < 2 ^ k) :
    (𝔼 x : ZMod (2 ^ k),
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (x.val : ℂ) / (2 ^ k : ℂ))) = 0 := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_zero_iff]
  left
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / (2 ^ k : ℂ))
  have hbij : (∑ x : ZMod (2 ^ k),
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (x.val : ℂ) / (2 ^ k : ℂ))) =
        ∑ r ∈ Finset.range (2 ^ k), ω ^ r := by
    refine Finset.sum_bij (fun x _ ↦ x.val)
      (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x))
      (fun _ _ _ _ h ↦ ZMod.val_injective _ h)
      (fun r hr ↦ ⟨(r : ZMod (2 ^ k)), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩)
      (fun x _ ↦ ?_)
    simp only [ω, ← Complex.exp_nat_mul]
    congr 1; ring
  rw [hbij]
  have hpow1 : ω ^ (2 ^ k) = 1 := by
    simp only [ω, ← Complex.exp_nat_mul]
    have h2ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hexp : ((2 ^ k : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * (b : ℂ) / (2 ^ k : ℂ)) =
        (b : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast; field_simp [h2ne]
    rw [hexp, Complex.exp_nat_mul_two_pi_mul_I]
  have hmul : (∑ r ∈ Finset.range (2 ^ k), ω ^ r) * (ω - 1) = 0 := by
    rw [geom_sum_mul_sub_one, hpow1, sub_self]
  have hω_ne : ω - 1 ≠ 0 := by
    intro hsub
    have hω1 : ω = 1 := sub_eq_zero.mp hsub
    obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hω1
    have h2pi_ne : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have h2ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hbq_c : (b : ℂ) = (q : ℂ) * (2 : ℂ) ^ k := by
      have h1 : (2 * ↑Real.pi * Complex.I) * (b : ℂ) =
          (2 * ↑Real.pi * Complex.I) * ((q : ℂ) * (2 : ℂ) ^ k) := by
        calc (2 * ↑Real.pi * Complex.I) * (b : ℂ)
            = (2 * ↑Real.pi * Complex.I * (b : ℂ) / (2 ^ k : ℂ)) * (2 ^ k : ℂ) := by
                field_simp [h2ne]
          _ = ((q : ℂ) * (2 * ↑Real.pi * Complex.I)) * (2 ^ k : ℂ) := by rw [hq]
          _ = (2 * ↑Real.pi * Complex.I) * ((q : ℂ) * (2 : ℂ) ^ k) := by ring
      exact mul_left_cancel₀ h2pi_ne h1
    have hbq : (b : ℤ) = q * (2 : ℤ) ^ k := by exact_mod_cast hbq_c
    have hb_pos : (0 : ℤ) < (b : ℤ) := by omega
    have hb_lt : (b : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast hbk
    rcases le_or_gt q 0 with hq0 | hq1
    · have hle : q * (2 : ℤ) ^ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hq0 (by positivity)
      omega
    · have hge : (2 : ℤ) ^ k ≤ q * (2 : ℤ) ^ k := by
        have hq_ge : 1 ≤ q := hq1
        calc (2 : ℤ) ^ k = 1 * (2 : ℤ) ^ k := (one_mul _).symm
          _ ≤ q * (2 : ℤ) ^ k := mul_le_mul_of_nonneg_right hq_ge (by positivity)
      omega
  exact (mul_eq_zero.mp hmul).resolve_right hω_ne

/-- Exact dyadic block-factorization identity (`\label{thm relation to Z/2^nZ regularity}`,
L1172–1186): for $m \le n$ and $c \in \mathbb{Z}/2^n\mathbb{Z}$, the cyclic Fourier correlation of
$z \mapsto \chi_{\gamma}(z^*)$ ($\gamma = \mathrm{prefixOnesVec}\,n\,m$) vanishes unless
$2^{n-m} \mid c$, where it reduces to `dyadicParitySign m` at frequency $\lfloor c / 2^{n-m}
\rfloor$. -/
theorem cyclicTwoPowFourierCoeff_prefixOnesVec_eq_ite {n m : ℕ} (hm : m ≤ n)
    (c : ZMod (2 ^ n)) :
    BooleanFunction.cyclicTwoPowFourierCoeff
        (fun z ↦ fourierChar (prefixOnesVec n m) (zmodToBitVec n z)) c =
      if c.val % 2 ^ (n - m) = 0 then
        BooleanFunction.cyclicTwoPowFourierCoeff (BooleanFunction.dyadicParitySign m)
          ((c.val / 2 ^ (n - m) : ℕ) : ZMod (2 ^ m))
      else 0 := by
  let k := n - m
  let b := c.val % 2 ^ k
  let a := c.val / 2 ^ k
  have hc_decomp : 2 ^ k * a + b = c.val := Nat.div_add_mod c.val (2 ^ k)
  have hpow_n : 2 ^ m * 2 ^ k = 2 ^ n := by dsimp [k]; rw [← pow_add, Nat.add_sub_cancel' hm]
  have h2m_ne : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have h2k_ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  let Φ : ZMod (2 ^ m) → ZMod (2 ^ k) → ℂ := fun y x ↦
    (fourierChar (prefixOnesVec n m) (zmodToBitVec n (dyadicSplitEquiv hm (y, x))) : ℂ) *
      Complex.exp (2 * ↑Real.pi * Complex.I * (c.val : ℂ) *
        ((dyadicSplitEquiv hm (y, x)).val : ℂ) / (2 ^ n : ℂ))
  have hfub : BooleanFunction.cyclicTwoPowFourierCoeff
      (fun z ↦ fourierChar (prefixOnesVec n m) (zmodToBitVec n z)) c =
        𝔼 y : ZMod (2 ^ m), 𝔼 x : ZMod (2 ^ k), Φ y x := by
    rw [BooleanFunction.cyclicTwoPowFourierCoeff_apply,
      ← Fintype.expect_equiv (dyadicSplitEquiv hm) (fun p ↦ Φ p.1 p.2) _ (fun _ ↦ rfl)]
    exact Finset.expect_product' (Finset.univ : Finset (ZMod (2 ^ m)))
      (Finset.univ : Finset (ZMod (2 ^ k))) Φ
  rw [hfub]
  have hfactor : ∀ (y : ZMod (2 ^ m)),
      (𝔼 x : ZMod (2 ^ k), Φ y x) =
        ((BooleanFunction.dyadicParitySign m y : ℂ) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (c.val : ℂ) * (y.val : ℂ) / (2 ^ n : ℂ))) *
        (𝔼 x : ZMod (2 ^ k),
          Complex.exp (2 * ↑Real.pi * Complex.I * (b : ℂ) * (x.val : ℂ) / (2 ^ k : ℂ))) :=
    fun y ↦ by
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun x _ ↦ ?_
      dsimp only [Φ]
      rw [fourierChar_prefixOnesVec_dyadicSplitEquiv hm y x, val_dyadicSplitEquiv hm y x]
      have hexp : 2 * ↑Real.pi * Complex.I * (c.val : ℂ) *
          (((y.val + 2 ^ m * x.val : ℕ) : ℂ)) / (2 ^ n : ℂ) =
            ((a * x.val : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) +
              (2 * ↑Real.pi * Complex.I * (c.val : ℂ) * (y.val : ℂ) / (2 ^ n : ℂ)) +
              (2 * ↑Real.pi * Complex.I * (b : ℂ) * (x.val : ℂ) / (2 ^ k : ℂ)) := by
        have hc_c : (c.val : ℂ) = (2 : ℂ) ^ k * (a : ℂ) + (b : ℂ) := by
          exact_mod_cast hc_decomp.symm
        have hn_c : (2 : ℂ) ^ n = (2 : ℂ) ^ m * (2 : ℂ) ^ k := by exact_mod_cast hpow_n.symm
        push_cast
        rw [hc_c, hn_c]
        field_simp [h2m_ne, h2k_ne]
        ring
      rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
      ring
  simp_rw [hfactor, ← Finset.expect_mul]
  by_cases hb : b = 0
  · have hb' : c.val % 2 ^ (n - m) = 0 := hb
    rw [ite_eq_left_iff.mpr fun h ↦ (h hb').elim]
    have hexp_x : (𝔼 x : ZMod (2 ^ k),
        Complex.exp (2 * ↑Real.pi * Complex.I * (b : ℂ) * (x.val : ℂ) / (2 ^ k : ℂ))) = 1 := by
      simp [hb]
    rw [hexp_x, mul_one, BooleanFunction.cyclicTwoPowFourierCoeff_apply]
    have ha_lt : a < 2 ^ m := by
      have hc_lt : c.val < 2 ^ k * 2 ^ m := by rw [mul_comm, hpow_n]; exact ZMod.val_lt c
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [mul_comm])
    have ha_val : ((a : ZMod (2 ^ m)).val) = a := ZMod.val_natCast_of_lt ha_lt
    refine Finset.expect_congr rfl fun y _ ↦ ?_
    congr 2
    dsimp [a, k] at ha_val ⊢
    rw [ha_val]
    have hc_eq : (c.val : ℂ) = (2 : ℂ) ^ k * (a : ℂ) := by
      have : c.val = 2 ^ k * a := by omega
      exact_mod_cast this
    have hn_c : (2 : ℂ) ^ n = (2 : ℂ) ^ m * (2 : ℂ) ^ k := by exact_mod_cast hpow_n.symm
    rw [hc_eq, hn_c]
    field_simp [h2m_ne, h2k_ne]; dsimp [a, k]; ring
  · have hb' : c.val % 2 ^ (n - m) ≠ 0 := hb
    rw [ite_eq_right_iff.mpr fun h ↦ (hb' h).elim]
    have hbk : b < 2 ^ k := Nat.mod_lt _ (by positivity)
    rw [expect_exp_two_pi_mul_eq_zero hb hbk, mul_zero]

/-- Uniform correlation bound for `prefixOnesVec n m`: for $m \le n$ and every
$c \in \mathbb{Z}/2^n\mathbb{Z}$, the cyclic Fourier correlation of $z \mapsto \chi_\gamma(z^*)$ is
at most $(2 / \sqrt{2 + \sqrt{2}}) (\sqrt{2 + \sqrt{2}} / 2)^m$. -/
theorem norm_cyclicTwoPowFourierCoeff_prefixOnesVec_le {n m : ℕ} (hm : m ≤ n)
    (c : ZMod (2 ^ n)) :
    ‖BooleanFunction.cyclicTwoPowFourierCoeff
        (fun z ↦ fourierChar (prefixOnesVec n m) (zmodToBitVec n z)) c‖ ≤
      (2 / Real.sqrt (2 + Real.sqrt 2)) * (Real.sqrt (2 + Real.sqrt 2) / 2) ^ m := by
  rw [cyclicTwoPowFourierCoeff_prefixOnesVec_eq_ite hm c]
  split_ifs
  · exact BooleanFunction.norm_cyclicTwoPowFourierCoeff_dyadicParitySign_le m _
  · rw [norm_zero]; positivity

private lemma chung_graham_bound_lt_eps {ε : ℝ} (hε : 0 < ε) :
    (2 / Real.sqrt (2 + Real.sqrt 2)) *
      (Real.sqrt (2 + Real.sqrt 2) / 2) ^ (Nat.ceil (16 * Real.log (1 / ε)) + 2) < ε := by
  set k := Nat.ceil (16 * Real.log (1 / ε))
  set ρ := Real.sqrt (2 + Real.sqrt 2) / 2
  set C := 2 / Real.sqrt (2 + Real.sqrt 2)
  have hsub_pos : 0 < Real.sqrt (2 + Real.sqrt 2) := Real.sqrt_pos.mpr (by positivity)
  have hCρ : C * ρ = 1 := by simp only [C, ρ]; field_simp [hsub_pos.ne']
  have hs_le : Real.sqrt 2 ≤ 97 / 64 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsub_le : Real.sqrt (2 + Real.sqrt 2) ≤ 15 / 8 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hρ_le : ρ ≤ 15 / 16 := by simp only [ρ]; linarith
  have hρ_lt_one : ρ < 1 := by linarith
  have hρ_pos : 0 < ρ := by positivity
  have hstep : C * ρ ^ (k + 2) = ρ * ρ ^ k := by
    calc C * ρ ^ (k + 2) = (C * ρ) * ρ * ρ ^ k := by ring
      _ = ρ * ρ ^ k := by rw [hCρ, one_mul]
  rw [hstep]
  rcases le_or_gt 1 ε with hε1 | hε1
  · have hpow_le : ρ ^ k ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt_one.le
    have hlt : ρ * ρ ^ k < 1 := by nlinarith [pow_pos hρ_pos k]
    linarith
  · have hρ_exp : ρ ≤ Real.exp (-1 / 16) := by
      have hexp := Real.add_one_le_exp (-1 / 16)
      linarith
    have hpow_exp : ρ ^ k ≤ Real.exp (-(k : ℝ) / 16) := by
      calc ρ ^ k ≤ (Real.exp (-1 / 16)) ^ k := pow_le_pow_left₀ hρ_pos.le hρ_exp k
        _ = Real.exp ((k : ℝ) * (-1 / 16)) := (Real.exp_nat_mul _ k).symm
        _ = Real.exp (-(k : ℝ) / 16) := by congr 1; ring
    have hk_ge : 16 * Real.log (1 / ε) ≤ (k : ℝ) := Nat.le_ceil _
    have hexp_le : Real.exp (-(k : ℝ) / 16) ≤ ε := by
      have hlog : -(k : ℝ) / 16 ≤ Real.log ε := by
        rw [one_div, Real.log_inv] at hk_ge; linarith
      calc Real.exp (-(k : ℝ) / 16) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr hlog
        _ = ε := Real.exp_log hε
    have hpow_le_eps : ρ ^ k ≤ ε := hpow_exp.trans hexp_le
    calc ρ * ρ ^ k < 1 * ρ ^ k := mul_lt_mul_of_pos_right hρ_lt_one (pow_pos hρ_pos k)
      _ = ρ ^ k := one_mul _
      _ ≤ ε := hpow_le_eps

/-- Repaired Theorem 4.4 (`\label{thm relation to Z/2^nZ regularity}`, explicit constants
$C_0 = 16$, $C_1 = 2$): for every $\varepsilon > 0$, setting $m := \lceil 16 \ln(1 / \varepsilon)
\rceil + 2$, in every dimension $n \ge m$ the character $g = \chi_{\mathrm{prefixOnesVec}\,n\,m}$
is $\varepsilon$-$\mathbb{Z}/2^n\mathbb{Z}$-regular of weight $m$, fails $(\delta, d)$
$\mathbb{R}$-regularity for all $\delta \le 1$ and $d \ge m$, and in particular fails
$(\delta, n - m + 1)$ $\mathbb{R}$-regularity whenever $n \ge 2 m - 1$. -/
theorem isCyclicRegular_prefixOnesVec_and_not_isRRegular {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : Nat.ceil (16 * Real.log (1 / ε)) + 2 ≤ n) :
    let m := Nat.ceil (16 * Real.log (1 / ε)) + 2
    let g := fourierChar (prefixOnesVec n m)
    IsCyclicRegular ε (fun z ↦ g (zmodToBitVec n z)) ∧
      hammingNorm (prefixOnesVec n m) = m ∧
      (∀ δ ≤ 1, ∀ d ≥ m, ¬ IsRRegular δ d g) ∧
      (2 * m - 1 ≤ n → ∀ δ ≤ 1, ¬ IsRRegular δ (n - m + 1) g) := by
  dsimp only
  set m := Nat.ceil (16 * Real.log (1 / ε)) + 2
  refine ⟨?_, hammingNorm_prefixOnesVec hn, ?_, ?_⟩
  · rw [isCyclicRegular_iff_forall]
    refine ⟨fun z ↦ isBoolPM_iff.mp (isBoolPM_fourierChar _) _, fun c _ ↦ ?_⟩
    exact (norm_cyclicTwoPowFourierCoeff_prefixOnesVec_le hn c).trans_lt
      (chung_graham_bound_lt_eps hε)
  · intro δ hδ d hd
    exact not_isRRegular_fourierChar_of_hammingNorm_le hδ
      ((hammingNorm_prefixOnesVec hn).trans_le hd)
  · intro hn2 δ hδ
    have hd : m ≤ n - m + 1 := by omega
    exact not_isRRegular_fourierChar_of_hammingNorm_le hδ
      ((hammingNorm_prefixOnesVec hn).trans_le hd)

/-- Existential constant packaging of repaired Theorem 4.4. -/
theorem exists_consts_cyclicRegular_not_isRRegular :
    ∃ (C₀ : ℝ) (C₁ : ℕ), 0 < C₀ ∧
      ∀ ε > 0,
        let m := Nat.ceil (C₀ * Real.log (1 / ε)) + C₁
        ∀ n ≥ m,
          let g := fourierChar (prefixOnesVec n m)
          IsCyclicRegular ε (fun z ↦ g (zmodToBitVec n z)) ∧
            hammingNorm (prefixOnesVec n m) = m ∧
            (∀ δ ≤ 1, ∀ d ≥ m, ¬ IsRRegular δ d g) ∧
            (2 * m - 1 ≤ n → ∀ δ ≤ 1, ¬ IsRRegular δ (n - m + 1) g) :=
  ⟨16, 2, by norm_num, fun _ hε _ hn ↦ isCyclicRegular_prefixOnesVec_and_not_isRRegular hε hn⟩

/-! ### 4. Compiling Errata Counterexamples for Theorem 4.4 -/

/-- Errata counterexample 1 for Theorem 4.4 (L604): for $0 < \varepsilon < 1$ and $C_0 > 0$, the
literal expression $-C_0 \ln(1 / \varepsilon)$ is strictly negative. -/
theorem counterexample_sign_typo_thm44 {ε C₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hC₀ : 0 < C₀) :
    -C₀ * Real.log (1 / ε) < 0 := by
  have hgt1 : 1 < 1 / ε := one_lt_one_div hε0 hε1
  have hlog : 0 < Real.log (1 / ε) := Real.log_pos hgt1
  nlinarith

/-- Errata counterexample 2 for Theorem 4.4 (L1168, L1189): for every $n \ge 1$, the weight-$1$
character $g = \chi_{\mathrm{prefixOnesVec}\,n\,1}$ ($k = n - 1$ in L1168) has exact cyclic Fourier
correlation norm $1$ at the nonzero frequency $c = 2^{n-1} \in \mathbb{Z}/2^n\mathbb{Z}$, refuting
$\varepsilon$-$\mathbb{Z}/2^n\mathbb{Z}$-regularity for all $\varepsilon \le 1$ regardless of how
large $k = n - 1$ is. -/
theorem counterexample_fixed_weight_cyclicRegular {n : ℕ} (hn : 1 ≤ n) :
    let g := fourierChar (prefixOnesVec n 1)
    let c : ZMod (2 ^ n) := ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n))
    IsBoolPM g ∧ hammingNorm (prefixOnesVec n 1) = 1 ∧ c ≠ 0 ∧
      ‖BooleanFunction.cyclicTwoPowFourierCoeff (fun z ↦ g (zmodToBitVec n z)) c‖ = 1 ∧
      ∀ ε ≤ 1, ¬ IsCyclicRegular ε (fun z ↦ g (zmodToBitVec n z)) := by
  dsimp only
  set c : ZMod (2 ^ n) := ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n))
  have hc_lt : 2 ^ (n - 1) < 2 ^ n :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hc_val : c.val = 2 ^ (n - 1) := ZMod.val_natCast_of_lt hc_lt
  have hc_ne : c ≠ 0 := by
    intro h0
    have : c.val = 0 := by simp [h0]
    have hpos : 0 < 2 ^ (n - 1) := by positivity
    omega
  have hnorm : ‖BooleanFunction.cyclicTwoPowFourierCoeff
      (fun z ↦ fourierChar (prefixOnesVec n 1) (zmodToBitVec n z)) c‖ = 1 := by
    rw [cyclicTwoPowFourierCoeff_prefixOnesVec_eq_ite hn c, hc_val, Nat.mod_self,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      Nat.div_self (by positivity : 0 < 2 ^ (n - 1)), Nat.cast_one]
    have hv1 : (1 : ZMod (2 ^ 1)).val = 1 := rfl
    have hcast1 : BooleanFunction.cyclicTwoPowFourierCoeff (BooleanFunction.dyadicParitySign 1) 1 =
        𝔼 z : ZMod (2 ^ 1), (BooleanFunction.dyadicParitySign 1 z : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (z.val : ℂ) / (2 ^ 1 : ℂ)) := by
      simp [BooleanFunction.cyclicTwoPowFourierCoeff_apply, hv1]
    rw [hcast1, BooleanFunction.norm_expect_dyadicParitySign_mul_exp 1 1, Fin.prod_univ_one,
      Fin.val_zero, pow_zero, pow_one]
    have harg : Real.pi * ((1 : ℤ) : ℝ) * 1 / 2 = Real.pi / 2 := by push_cast; ring
    rw [harg, Real.sin_pi_div_two, abs_one]
  refine ⟨isBoolPM_fourierChar _, hammingNorm_prefixOnesVec hn, hc_ne, hnorm, fun ε hε hreg ↦ ?_⟩
  have hlt := (isCyclicRegular_iff_forall.mp hreg).2 c hc_ne
  linarith

/-! ### 5. Conjecture 8.3 and Conditional Spectral Discrepancy Implication -/

/-- Conjecture 8.3: equivalence of
`BooleanFunction.LowDegreeImpliesCyclicRegularityConjecture` with the paper's formulation in terms
of `IsRRegular`, `IsCyclicRegular`, and `zmodToBitVec`. -/
theorem lowDegreeImpliesCyclicRegularityConjecture_iff :
    BooleanFunction.LowDegreeImpliesCyclicRegularityConjecture ↔
      ∀ ε > 0, ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧
        ∀ (n : ℕ) (f : (Fin n → ZMod 2) → ℝ),
          IsRRegular δ k f → IsCyclicRegular ε (fun z ↦ f (zmodToBitVec n z)) := by
  rw [BooleanFunction.lowDegreeImpliesCyclicRegularityConjecture_iff]
  simp only [isRRegular_iff_isLowDegreeWalshRegular, isCyclicRegular_iff, zmodToBitVec_apply]

/-- Unconditional bridge from `HasSpectralDiscrepancy d δ` to full-degree `IsRRegular δ_R n` when
$d \le n$ and $2^{-d} + \delta \le \delta_R^2$. -/
theorem HasSpectralDiscrepancy.isRRegular_of_le {n d : ℕ} {δ δ_R : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} (hSD : HasSpectralDiscrepancy d δ f) (hdn : d ≤ n)
    (hδR_pos : 0 < δ_R) (hbound : ((2 : ℝ) ^ d)⁻¹ + δ ≤ δ_R ^ 2) :
    IsRRegular δ_R n f := by
  obtain ⟨hf, _, hdisc_all⟩ := hasSpectralDiscrepancy_iff.mp hSD
  refine ⟨hf, fun γ _ ↦ ?_⟩
  let S := prefixCoordSet n (n - d)
  have hScard : S.card = n - d := card_prefixCoordSet (Nat.sub_le n d)
  let z : ↥Sᶜ → ZMod 2 := fun i ↦ γ i.1
  have hmem : γ ∈ subcube S z := mem_subcube_iff.mpr fun _ _ ↦ rfl
  have hle : (fourierCoeff f γ) ^ 2 ≤ spectralMass f (subcube S z) :=
    single_le_spectralMass f hmem
  have hdisc := hdisc_all S z (by rw [hScard])
  have hexp : ((S.card : ℤ) - (n : ℤ)) = -(d : ℤ) := by rw [hScard]; omega
  rw [hexp, zpow_neg, zpow_natCast] at hdisc
  have hsq_lt : (fourierCoeff f γ) ^ 2 < δ_R ^ 2 := by
    linarith [(abs_lt.mp hdisc).2]
  have habs_sq : |fourierCoeff f γ| ^ 2 < |δ_R| ^ 2 := by
    rwa [sq_abs, sq_abs]
  have habs := lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) habs_sq
  rwa [abs_of_pos hδR_pos] at habs

/-- Conditional implication under Conjecture 8.3: assuming
`BooleanFunction.LowDegreeImpliesCyclicRegularityConjecture`, for every $\varepsilon > 0$ there
exist $d \ge 1$, $\delta > 0$, and $N_0 \in \mathbb{N}$ such that for all $n \ge N_0$ and all
$f : \mathbb{F}_2^n \to \mathbb{R}$, `HasSpectralDiscrepancy d δ f` implies
`IsCyclicRegular ε (fun z ↦ f (zmodToBitVec n z))`. -/
theorem isCyclicRegular_of_hasSpectralDiscrepancy_of_conjecture
    (hconj : BooleanFunction.LowDegreeImpliesCyclicRegularityConjecture) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (δ : ℝ) (N₀ : ℕ), 1 ≤ d ∧ 0 < δ ∧
      ∀ ⦃n : ℕ⦄, N₀ ≤ n → ∀ (f : (Fin n → ZMod 2) → ℝ),
        HasSpectralDiscrepancy d δ f → IsCyclicRegular ε (fun z ↦ f (zmodToBitVec n z)) := by
  obtain ⟨k, δ_R, hδR, htransfer⟩ := lowDegreeImpliesCyclicRegularityConjecture_iff.mp hconj ε hε
  let d := max 1 (Nat.ceil (2 / δ_R ^ 2) + 1)
  have hd1 : 1 ≤ d := le_max_left _ _
  have hd_gt : 2 / δ_R ^ 2 < (d : ℝ) := by
    have hceil : 2 / δ_R ^ 2 < ((Nat.ceil (2 / δ_R ^ 2) + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil (2 / δ_R ^ 2)]
    have hmax : ((Nat.ceil (2 / δ_R ^ 2) + 1 : ℕ) : ℝ) ≤ (d : ℝ) :=
      Nat.cast_le.mpr (le_max_right 1 (Nat.ceil (2 / δ_R ^ 2) + 1))
    exact hceil.trans_le hmax
  have h2d_gt : (d : ℝ) < (2 : ℝ) ^ d := by exact_mod_cast d.lt_two_pow_self
  have hinv_lt : ((2 : ℝ) ^ d)⁻¹ < δ_R ^ 2 / 2 := by
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    rw [inv_lt_iff_one_lt_mul₀' hpos2]
    have hgt : 2 / δ_R ^ 2 < (2 : ℝ) ^ d := hd_gt.trans h2d_gt
    have hmul := (div_lt_iff₀ (sq_pos_of_pos hδR)).mp hgt
    linarith
  refine ⟨d, δ_R ^ 2 / 2, d, hd1, by positivity, fun n hn f hSD ↦ ?_⟩
  have hR_full : IsRRegular δ_R n f :=
    hSD.isRRegular_of_le hn hδR (by linarith)
  rcases le_or_gt k n with hkn | hnk
  · exact htransfer n f (hR_full.mono_deg hkn)
  · have hR_k : IsRRegular δ_R k f :=
      ⟨hR_full.1,
        fun γ _ ↦ hR_full.2 γ ((hammingNorm_le_card_fintype).trans_eq (Fintype.card_fin n))⟩
    exact htransfer n f hR_k

end Papers.arxiv_2209_03573
