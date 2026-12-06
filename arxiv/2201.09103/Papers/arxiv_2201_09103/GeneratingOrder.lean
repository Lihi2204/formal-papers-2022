module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. M. Nasir, Khadija Al Hasani, "Analysis
   of a new type of fractional linear multistep method of order two with improved stability",
   arXiv:2201.09103 (v1), https://arxiv.org/abs/2201.09103. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.BDF
public import Papers.arxiv_2201_09103.GeneratingOrder.BromwichBase

import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Generating-Function Consistency, Superconvergence, and Order-2 NFLMM2

Formalizes the convolution quadrature and generating-function equivalence (Section 2.3),
Theorem 2 generating-function consistency characterization and asymptotic Riemann–Liouville
expansion (Section 2.4, ), first-order convergence of Grünwald and
integer-shift Grünwald approximations and $O(h^2)$ superconvergence at $r = \beta / 2$
(Sections 2 and 2.1, , ), and the nodal-alignment
construction, generating-function expansion, order-2 consistency, and classical BDF2 bridge of
the new implicit fractional linear multistep method NFLMM2 (Section 3, Theorems 3–4, Remark 2)
from H. M. Nasir and Khadija Al Hasani, *Analysis of a new type of fractional linear multistep
method of order two with improved stability*, `arXiv:2201.09103v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_09103.convQuad`, `Papers.arxiv_2201_09103.vieStartingApprox`,
  `Papers.arxiv_2201_09103.glSchemeHolds`, `Papers.arxiv_2201_09103.vieSchemeHolds`,
  `Papers.arxiv_2201_09103.flmmSchemeHolds`,
  `Papers.arxiv_2201_09103.IsCausalConvInverse`,
  `Papers.arxiv_2201_09103.vieSchemeHolds_iff_flmmSchemeHolds`,
  `Papers.arxiv_2201_09103.generating_function_mul_eq_one`,
  `Papers.arxiv_2201_09103.lubichVieGen`, `Papers.arxiv_2201_09103.lubichFlmmGen`,
  `Papers.arxiv_2201_09103.genFlmmSymbol`:
  discrete convolution quadrature, VIE/FLMM equivalence under causal convolution inversion,
  generating-function reciprocal identity $\delta(\xi)\omega(\xi) = 1$, Lubich rational power
  pairs, and generalized polynomial-power generating symbols.
- `Papers.arxiv_2201_09103.isConsistentFLMMOfOrder_of_hasScaledSymbolOrder`,
  `Papers.arxiv_2201_09103.flmmDiffOp_asymptotic_expansion`,
  `Papers.arxiv_2201_09103.hasScaledSymbolOrder_of_isConsistentFLMMOfOrder`,
  `Papers.arxiv_2201_09103.isConsistentFLMMOfOrder_iff_scaledSymbol_asymp`:
  Theorem 2 generating-function order-$p$ consistency characterization
  $x^{-\beta} \delta(e^{-x}) = 1 + O(x^p)$ and asymptotic Riemann–Liouville expansion.
- `Papers.arxiv_2201_09103.grunwaldApprox_sub_rlDeriv_le`,
  `Papers.arxiv_2201_09103.tendsto_grunwaldApprox_rlDeriv`,
  `Papers.arxiv_2201_09103.tendsto_grunwaldApprox_caputoDerivAt`,
  `Papers.arxiv_2201_09103.shiftedGrunwaldApprox_int_sub_rlDeriv_le`,
  `Papers.arxiv_2201_09103.shiftedGrunwaldApprox_half_sub_rlDeriv_le`:
  first-order convergence of GA and integer-shift SGA, and $O(h^2)$ superconvergence of SGA at
  $r = \beta / 2$ across $0 < \beta \le 1$.
- `Papers.arxiv_2201_09103.nodal_alignment_error_le`,
  `Papers.arxiv_2201_09103.errata_eq_align_printed_sign`,
  `Papers.arxiv_2201_09103.nflmm2_raw_tsum_eq_flmmDiffOp`,
  `Papers.arxiv_2201_09103.nflmm2ScaledSymbol_expansion`,
  `Papers.arxiv_2201_09103.nflmm2ScaledSymbol_order_two`,
  `Papers.arxiv_2201_09103.isConsistentFLMMOfOrder_nflmm2`,
  `Papers.arxiv_2201_09103.nflmm2_sub_rlDeriv_le_of_contDiff_four`,
  `Papers.arxiv_2201_09103.nflmm2Weight_one_order_eq_bdf2`:
  nodal alignment error bound and printed-sign counterexample, NFLMM2 series reformulation,
  closed-disk generating-series asymptotic expansion with exact error constant
  $-\beta(3\beta + 5)/24$, order-2 consistency for $C^{p+3}$ and $C^4$ data, and exact
  $\beta = 1$ bridge to `LinearMultistep.bdf2`.

## Source correspondence

- `Nasir_Katheejah_21.tex` (`arXiv:2201.09103v1`):
  - Section 2 & 2.1 (, , ,
    lines 154, 172, 193–217): `grunwaldApprox_sub_rlDeriv_le`, `tendsto_grunwaldApprox_rlDeriv`,
    `tendsto_grunwaldApprox_caputoDerivAt`, `shiftedGrunwaldApprox_int_sub_rlDeriv_le`,
    `shiftedGrunwaldApprox_half_sub_rlDeriv_le`.
  - Section 2.3 (, , ,
    , , , ,
    lines 178–185, 268–351): `convQuad`, `vieStartingApprox`, `glSchemeHolds`, `vieSchemeHolds`,
    `flmmSchemeHolds`, `IsCausalConvInverse`, `isCausalConvInverse_comm`,
    `vieSchemeHolds_iff_flmmSchemeHolds`, `generating_function_mul_eq_one`, `lubichVieGen`,
    `lubichFlmmGen`, `genFlmmSymbol`.
  - Section 2.4 (, lines 418–430, Theorem 2):
    `isConsistentFLMMOfOrder_of_hasScaledSymbolOrder`, `flmmDiffOp_asymptotic_expansion`,
    `hasScaledSymbolOrder_of_isConsistentFLMMOfOrder`,
    `isConsistentFLMMOfOrder_iff_scaledSymbol_asymp`.
  - Section 3 (, , ,
    , , Theorems 3–4, Remark 2, lines 433–526):
    `nodal_alignment_error_le`, `errata_eq_align_printed_sign`,
    `nflmm2_raw_tsum_eq_flmmDiffOp`, `nflmm2ScaledSymbol_expansion`,
    `nflmm2ScaledSymbol_order_two`, `isConsistentFLMMOfOrder_nflmm2`,
    `nflmm2_sub_rlDeriv_le_of_contDiff_four`, `nflmm2Weight_one_order_eq_bdf2`.

## Formalization Notes

- In Section 3 (, line 446 of `arXiv:2201.09103v1`), the nodal alignment
  formula prints $y(t_n - (k - 1)h)$ in the second term on the right-hand side instead of
  $y(t_n - (k + 1)h)$ (compare the surrounding prose on line 444 referring to grid points
  $t_{n - k}$ and $t_{n - k - 1}$ and the resulting scheme  on line 454).
  Theorem `errata_eq_align_printed_sign` proves that the printed point gives a first-order defect
  $\beta h$ on $y(t) = t$, whereas `nodal_alignment_error_le` establishes the $O(h^2)$ bound at
  $t_n - (k + 1)h$.
- In Remark 2 (line 523 of `arXiv:2201.09103v1`), the fractional order parameter is printed as
  $\alpha = 1$ rather than $\beta = 1$.
-/

public section

open Asymptotics Complex Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2201_09103

/-! ### 1. Convolution Quadrature and FLMM–VIE Equivalence -/

section ConvolutionQuadrature

/-- Discrete convolution quadrature
$J_h^\beta f(t_n) = h^\beta \sum_{k=0}^n \omega_k f(t_0 + (n - k) h)$
approximating the Riemann–Liouville fractional integral at $t_n = t_0 + n h$. -/
noncomputable def convQuad (β h t₀ : ℝ) (om : ℕ → ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  h ^ β * ∑ k ∈ Finset.range (n + 1), om k * f (t₀ + ((n : ℝ) - (k : ℝ)) * h)

lemma convQuad_def (β h t₀ : ℝ) (om : ℕ → ℝ) (f : ℝ → ℝ) (n : ℕ) :
    convQuad β h t₀ om f n =
      h ^ β * ∑ k ∈ Finset.range (n + 1), om k * f (t₀ + ((n : ℝ) - (k : ℝ)) * h) := by rfl

/-- Convolution quadrature for the Volterra integral equation augmented with starting weights
$w_{n,k}$: $h^\beta \sum_{k=0}^s w_{n,k} f_k + h^\beta \sum_{k=0}^n w_k f_{n-k}$. -/
noncomputable def vieStartingApprox (β h : ℝ) (s : ℕ) (wStart : ℕ → ℕ → ℝ) (w : ℕ → ℝ)
    (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  h ^ β * ∑ k ∈ Finset.range (s + 1), wStart n k * f k +
    h ^ β * ∑ k ∈ Finset.range (n + 1), w k * f (n - k)

lemma vieStartingApprox_def (β h : ℝ) (s : ℕ) (wStart : ℕ → ℕ → ℝ) (w : ℕ → ℝ)
    (f : ℕ → ℝ) (n : ℕ) :
    vieStartingApprox β h s wStart w f n =
      h ^ β * ∑ k ∈ Finset.range (s + 1), wStart n k * f k +
        h ^ β * ∑ k ∈ Finset.range (n + 1), w k * f (n - k) := by rfl

/-- Grünwald–Letnikov (fractional backward Euler) discrete scheme
$\sum_{k=0}^n g_k^{(\beta)} y_{n-k} = h^\beta f_n$ for $n = 1, \dots, N$. -/
def glSchemeHolds (β h : ℝ) (N : ℕ) (y f : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ N →
    ∑ k ∈ Finset.range (n + 1), grunwaldWeight β k * y (n - k) = h ^ β * f n

lemma glSchemeHolds_def (β h : ℝ) (N : ℕ) (y f : ℕ → ℝ) :
    glSchemeHolds β h N y f ↔
      ∀ n : ℕ, 1 ≤ n → n ≤ N →
        ∑ k ∈ Finset.range (n + 1), grunwaldWeight β k * y (n - k) = h ^ β * f n := by rfl

/-- Volterra integral equation FLMM scheme $y_n = h^\beta \sum_{k=0}^n \omega_k f_{n-k}$ for
$n \ge 1$. -/
def vieSchemeHolds (β h : ℝ) (om y f : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → y n = h ^ β * ∑ k ∈ Finset.range (n + 1), om k * f (n - k)

lemma vieSchemeHolds_def (β h : ℝ) (om y f : ℕ → ℝ) :
    vieSchemeHolds β h om y f ↔
      ∀ n : ℕ, 1 ≤ n → y n = h ^ β * ∑ k ∈ Finset.range (n + 1), om k * f (n - k) := by rfl

/-- Grünwald-type FLMM scheme $\sum_{k=0}^n w_k y_{n-k} = h^\beta f_n$ for $n \ge 1$. -/
def flmmSchemeHolds (β h : ℝ) (w y f : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.range (n + 1), w k * y (n - k) = h ^ β * f n

lemma flmmSchemeHolds_def (β h : ℝ) (w y f : ℕ → ℝ) :
    flmmSchemeHolds β h w y f ↔
      ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.range (n + 1), w k * y (n - k) = h ^ β * f n := by rfl

/-- Two weight sequences `om, w : ℕ → ℝ` are causal convolution inverses if their discrete Cauchy
product equals the Kronecker delta at $0$:
$\sum_{j=0}^m w_j \omega_{m-j} = \delta_{m,0}$ for all $m \in \mathbb{N}$. -/
def IsCausalConvInverse (om w : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), w j * om (m - j) = if m = 0 then 1 else 0

lemma isCausalConvInverse_def (om w : ℕ → ℝ) :
    IsCausalConvInverse om w ↔
      ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), w j * om (m - j) = if m = 0 then 1 else 0 := by rfl

/-- Discrete causal convolution inversion is symmetric in `(om, w)`. -/
theorem isCausalConvInverse_comm {om w : ℕ → ℝ} :
    IsCausalConvInverse om w ↔ IsCausalConvInverse w om := by
  have hswap : ∀ (a b : ℕ → ℝ) (m : ℕ),
      ∑ j ∈ Finset.range (m + 1), a j * b (m - j) =
        ∑ j ∈ Finset.range (m + 1), b j * a (m - j) := by
    intro a b m
    rw [← Finset.sum_range_reflect (fun j ↦ b j * a (m - j)) (m + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hjm, mul_comm]
  constructor <;> intro h m <;> [rw [hswap om w m]; rw [hswap w om m]] <;> exact h m

private lemma causal_double_sum_swap (a b c : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), a k * ∑ j ∈ Finset.range (n - k + 1), b j * c (n - k - j) =
      ∑ r ∈ Finset.range (n + 1), (∑ k ∈ Finset.range (r + 1), a k * b (r - k)) * c (n - r) := by
  have h1 : (∑ k ∈ Finset.range (n + 1),
        a k * ∑ j ∈ Finset.range (n - k + 1), b j * c (n - k - j)) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - k + 1),
        (a k * b j) * c (n - (k + j)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.sub_sub, mul_assoc]
  rw [h1]
  have h2 : (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - k + 1),
        (a k * b j) * c (n - (k + j))) =
      ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.Ico k (n + 1),
        (a k * b (r - k)) * c (n - r) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine Finset.sum_nbij (fun j ↦ k + j) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' : j ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Finset.mem_Ico]
      exact ⟨Nat.le_add_right k j, by omega⟩
    · intro j₁ _ j₂ _ h; exact Nat.add_left_cancel h
    · intro r hr
      rw [Finset.coe_Ico, Set.mem_Ico] at hr
      exact ⟨r - k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
    · intro j _; rw [Nat.add_sub_cancel_left]
  rw [h2]
  have h3 : (∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.Ico k (n + 1),
        (a k * b (r - k)) * c (n - r)) =
      ∑ r ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (r + 1),
        (a k * b (r - k)) * c (n - r) := by
    trans ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
        if k ≤ r then (a k * b (r - k)) * c (n - r) else 0
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [h3]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_mul]

/-- General algebraic equivalence between the Volterra FLMM scheme `vieSchemeHolds` and the
derivative FLMM scheme `flmmSchemeHolds` under causal convolution inversion `IsCausalConvInverse`
and exact step-0 compatibility `y 0 = h ^ β * om 0 * f 0`. -/
theorem vieSchemeHolds_iff_flmmSchemeHolds_of_init {β h : ℝ} {om w y f : ℕ → ℝ}
    (hinv : IsCausalConvInverse om w) (hy0 : y 0 = h ^ β * om 0 * f 0) :
    vieSchemeHolds β h om y f ↔ flmmSchemeHolds β h w y f := by
  have hy0_all : ∀ n : ℕ, (∀ m : ℕ, 1 ≤ m → y m = h ^ β * ∑ j ∈ Finset.range (m + 1),
      om j * f (m - j)) → y n = h ^ β * ∑ j ∈ Finset.range (n + 1), om j * f (n - j) := by
    intro n hv
    rcases n with _ | n
    · rw [Finset.range_one, Finset.sum_singleton, Nat.sub_self, hy0, mul_assoc]
    · exact hv (n + 1) (Nat.succ_pos n)
  have hf0_all : ∀ n : ℕ, (∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.range (m + 1), w k * y (m - k) = h ^ β * f m) →
      ∑ k ∈ Finset.range (n + 1), w k * y (n - k) = h ^ β * f n := by
    intro n hfl
    rcases n with _ | n
    · have hw0 : w 0 * om 0 = 1 := by
        simpa only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self, ite_true] using
          hinv 0
      rw [Finset.range_one, Finset.sum_singleton, Nat.sub_self, hy0]
      calc w 0 * (h ^ β * om 0 * f 0) = (w 0 * om 0) * (h ^ β * f 0) := by ring
        _ = h ^ β * f 0 := by rw [hw0, one_mul]
    · exact hfl (n + 1) (Nat.succ_pos n)
  constructor
  · intro hv n _
    have hsub : ∀ k ≤ n, y (n - k) =
        h ^ β * ∑ j ∈ Finset.range (n - k + 1), om j * f (n - k - j) :=
      fun k _ ↦ hy0_all (n - k) hv
    calc ∑ k ∈ Finset.range (n + 1), w k * y (n - k)
        = ∑ k ∈ Finset.range (n + 1),
            w k * (h ^ β * ∑ j ∈ Finset.range (n - k + 1), om j * f (n - k - j)) :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [hsub k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      _ = h ^ β * ∑ k ∈ Finset.range (n + 1),
            w k * ∑ j ∈ Finset.range (n - k + 1), om j * f (n - k - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = h ^ β * ∑ r ∈ Finset.range (n + 1),
            (∑ k ∈ Finset.range (r + 1), w k * om (r - k)) * f (n - r) := by
          rw [causal_double_sum_swap]
      _ = h ^ β * ∑ r ∈ Finset.range (n + 1),
            (if r = 0 then (1 : ℝ) else 0) * f (n - r) := by
          congr 1; refine Finset.sum_congr rfl fun r _ ↦ by rw [hinv r]
      _ = h ^ β * f n := by
          rw [Finset.sum_eq_single 0 (fun r _ hr ↦ by simp [hr]) (fun h0 ↦ by simp at h0)]
          simp
  · intro hfl n _
    have hinv' : IsCausalConvInverse w om := isCausalConvInverse_comm.mp hinv
    have hcon : ∀ k ≤ n, ∑ j ∈ Finset.range (n - k + 1), w j * y (n - k - j) =
        h ^ β * f (n - k) := fun k _ ↦ hf0_all (n - k) hfl
    have hid : ∑ k ∈ Finset.range (n + 1),
          om k * ∑ j ∈ Finset.range (n - k + 1), w j * y (n - k - j) =
        y n := by
      rw [causal_double_sum_swap]
      calc ∑ r ∈ Finset.range (n + 1),
            (∑ k ∈ Finset.range (r + 1), om k * w (r - k)) * y (n - r)
          = ∑ r ∈ Finset.range (n + 1), (if r = 0 then (1 : ℝ) else 0) * y (n - r) :=
            Finset.sum_congr rfl fun r _ ↦ by rw [hinv' r]
        _ = y n := by
            rw [Finset.sum_eq_single 0 (fun r _ hr ↦ by simp [hr]) (fun h0 ↦ by simp at h0)]
            simp
    calc y n = ∑ k ∈ Finset.range (n + 1),
            om k * ∑ j ∈ Finset.range (n - k + 1), w j * y (n - k - j) := hid.symm
      _ = ∑ k ∈ Finset.range (n + 1), om k * (h ^ β * f (n - k)) :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [hcon k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      _ = h ^ β * ∑ k ∈ Finset.range (n + 1), om k * f (n - k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Equivalence between `vieSchemeHolds` and `flmmSchemeHolds` under causal convolution inversion
when $y_0 = 0$ and $f_0 = 0$ (as in the homogeneous origin FIVP). -/
theorem vieSchemeHolds_iff_flmmSchemeHolds {β h : ℝ} {om w y f : ℕ → ℝ}
    (hinv : IsCausalConvInverse om w) (hy0 : y 0 = 0) (hf0 : f 0 = 0) :
    vieSchemeHolds β h om y f ↔ flmmSchemeHolds β h w y f :=
  vieSchemeHolds_iff_flmmSchemeHolds_of_init hinv (by simp [hy0, hf0])

/-- Generating-function reciprocal relation: if $\omega(\xi) = \sum_{k=0}^\infty \omega_k \xi^k$
and $\delta(\xi) = \sum_{k=0}^\infty w_k \xi^k$ converge absolutely at $\xi \in \mathbb{C}$ and
`IsCausalConvInverse om w`, then $\delta(\xi) \omega(\xi) = 1$ and $\delta(\xi) = \omega(\xi)^{-1}$.
-/
theorem generating_function_mul_eq_one {om w : ℕ → ℝ} (hinv : IsCausalConvInverse om w)
    {ξ omVal δVal : ℂ} (hom_norm : Summable (fun k : ℕ ↦ ‖(om k : ℂ) * ξ ^ k‖))
    (hw_norm : Summable (fun k : ℕ ↦ ‖(w k : ℂ) * ξ ^ k‖))
    (hom : HasSum (fun k : ℕ ↦ (om k : ℂ) * ξ ^ k) omVal)
    (hw : HasSum (fun k : ℕ ↦ (w k : ℂ) * ξ ^ k) δVal) :
    δVal * omVal = 1 ∧ δVal = omVal⁻¹ := by
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hw_norm hom_norm
  rw [hw.tsum_eq, hom.tsum_eq] at hcauchy
  have hsingle : (fun n : ℕ ↦
        ∑ k ∈ Finset.range (n + 1), ((w k : ℂ) * ξ ^ k) * ((om (n - k) : ℂ) * ξ ^ (n - k))) =
      fun n : ℕ ↦ if n = 0 then (1 : ℂ) else 0 := by
    ext n
    have hmul : ∑ k ∈ Finset.range (n + 1),
          ((w k : ℂ) * ξ ^ k) * ((om (n - k) : ℂ) * ξ ^ (n - k)) =
        (∑ k ∈ Finset.range (n + 1), ((w k * om (n - k) : ℝ) : ℂ)) * ξ ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      push_cast
      calc (w k : ℂ) * ξ ^ k * ((om (n - k) : ℂ) * ξ ^ (n - k))
          = (w k : ℂ) * (om (n - k) : ℂ) * (ξ ^ k * ξ ^ (n - k)) := by ring
        _ = (w k : ℂ) * (om (n - k) : ℂ) * ξ ^ n := by rw [← pow_add, Nat.add_sub_cancel' hkn]
    rw [hmul, ← Complex.ofReal_sum, hinv n]
    split_ifs with hn
    · subst hn; simp
    · simp
  rw [hsingle] at hcauchy
  have hprod : δVal * omVal = 1 := hcauchy.unique (hasSum_ite_eq (0 : ℕ) (1 : ℂ))
  exact ⟨hprod, eq_inv_of_mul_eq_one_left hprod⟩

/-- Lubich VIE generating function $\omega(\xi) = (\sigma(1/\xi) / \rho(1/\xi))^\beta$. -/
noncomputable def lubichVieGen (ρ σ : ℂ → ℂ) (β : ℝ) (ξ : ℂ) : ℂ :=
  (σ ξ⁻¹ / ρ ξ⁻¹) ^ (β : ℂ)

lemma lubichVieGen_def (ρ σ : ℂ → ℂ) (β : ℝ) (ξ : ℂ) :
    lubichVieGen ρ σ β ξ = (σ ξ⁻¹ / ρ ξ⁻¹) ^ (β : ℂ) := by rfl

/-- Lubich FLMM generating function $\delta(\xi) = (\rho(1/\xi) / \sigma(1/\xi))^\beta$. -/
noncomputable def lubichFlmmGen (ρ σ : ℂ → ℂ) (β : ℝ) (ξ : ℂ) : ℂ :=
  (ρ ξ⁻¹ / σ ξ⁻¹) ^ (β : ℂ)

lemma lubichFlmmGen_def (ρ σ : ℂ → ℂ) (β : ℝ) (ξ : ℂ) :
    lubichFlmmGen ρ σ β ξ = (ρ ξ⁻¹ / σ ξ⁻¹) ^ (β : ℂ) := by rfl

/-- When the ratio $\sigma(\xi^{-1}) / \rho(\xi^{-1})$ lies off the branch cut $(-\infty, 0]$,
the Lubich FLMM and VIE generating functions are reciprocals. -/
theorem lubichFlmmGen_mul_lubichVieGen {ρ σ : ℂ → ℂ} {β : ℝ} {ξ : ℂ}
    (hmem : σ ξ⁻¹ / ρ ξ⁻¹ ∈ Complex.slitPlane) :
    lubichFlmmGen ρ σ β ξ * lubichVieGen ρ σ β ξ = 1 := by
  rw [lubichFlmmGen_def, lubichVieGen_def,
    show ρ ξ⁻¹ / σ ξ⁻¹ = (σ ξ⁻¹ / ρ ξ⁻¹)⁻¹ from (inv_div _ _).symm]
  have harg : (σ ξ⁻¹ / ρ ξ⁻¹).arg ≠ Real.pi := Complex.slitPlane_arg_ne_pi hmem
  rw [Complex.inv_cpow _ _ harg]
  have hne : (σ ξ⁻¹ / ρ ξ⁻¹) ^ (β : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hmem))
  exact inv_mul_cancel₀ hne

/-- Generalized FLMM generating symbol $\delta(\xi) = (a(\xi) / b(\xi))^\beta (p(\xi) / q(\xi))$. -/
noncomputable def genFlmmSymbol (a b p q : ℂ → ℂ) (β : ℝ) (ξ : ℂ) : ℂ :=
  (a ξ / b ξ) ^ (β : ℂ) * (p ξ / q ξ)

lemma genFlmmSymbol_def (a b p q : ℂ → ℂ) (β : ℝ) (ξ : ℂ) :
    genFlmmSymbol a b p q β ξ = (a ξ / b ξ) ^ (β : ℂ) * (p ξ / q ξ) := by rfl

end ConvolutionQuadrature

/-! ### 2. Generating-Function Consistency Characterization (Theorem 2) -/

section Theorem2Consistency

private lemma contDiff_ite_pos_pow :
    ∀ (n k : ℕ), n < k → ContDiff ℝ n (fun t : ℝ ↦ if 0 < t then t ^ k else 0)
  | 0, k, hk => by
    rw [Nat.cast_zero, contDiff_zero]
    exact Continuous.if
      (fun x (hx : x ∈ frontier {s : ℝ | 0 < s}) ↦ by
        have hx' : x ∈ frontier (Ioi (0 : ℝ)) := hx
        rw [frontier_Ioi, mem_singleton_iff] at hx'; subst hx'
        simp [zero_pow (by omega : k ≠ 0)])
      (continuous_pow k) continuous_const
  | n + 1, k, hk => by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ if 0 < s then s ^ k else 0)
        ((k : ℝ) * (if 0 < t then t ^ (k - 1) else 0)) t := by
      intro t
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · have hev : (fun s : ℝ ↦ if 0 < s then s ^ k else 0) =ᶠ[𝓝 t] fun _ ↦ 0 := by
          filter_upwards [Iio_mem_nhds ht] with s hs; simp [not_lt.mpr (mem_Iio.mp hs).le]
        simp only [not_lt.mpr ht.le, ↓reduceIte, mul_zero]
        exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
      · simp only [lt_irrefl, ↓reduceIte, mul_zero, hasDerivAt_iff_tendsto_slope_zero, zero_add]
        have hev : (fun s : ℝ ↦ s⁻¹ • ((if 0 < s then s ^ k else (0 : ℝ)) - 0)) =ᶠ[𝓝[≠] 0]
            fun s : ℝ ↦ if 0 < s then s ^ (k - 1) else 0 := by
          filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
          by_cases hpos : 0 < s
          · simp only [hpos, ↓reduceIte, sub_zero, smul_eq_mul]
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            rw [Nat.succ_sub_one, pow_succ', inv_mul_cancel_left₀ hs]
          · simp only [hpos, ↓reduceIte, sub_zero, smul_zero]
        rw [tendsto_congr' hev]
        have hc : Continuous (fun s : ℝ ↦ if 0 < s then s ^ (k - 1) else (0 : ℝ)) :=
          Continuous.if
            (fun x (hx : x ∈ frontier {s : ℝ | 0 < s}) ↦ by
              have hx' : x ∈ frontier (Ioi (0 : ℝ)) := hx
              rw [frontier_Ioi, mem_singleton_iff] at hx'; subst hx'
              simp [zero_pow (by omega : k - 1 ≠ 0)])
            (continuous_pow (k - 1)) continuous_const
        have hc0 : Tendsto (fun s : ℝ ↦ if 0 < s then s ^ (k - 1) else (0 : ℝ)) (𝓝 0)
            (𝓝 (if 0 < (0 : ℝ) then (0 : ℝ) ^ (k - 1) else 0)) := hc.continuousAt.tendsto
        simp only [lt_irrefl, ↓reduceIte] at hc0
        exact hc0.mono_left nhdsWithin_le_nhds
      · have hev : (fun s : ℝ ↦ if 0 < s then s ^ k else 0) =ᶠ[𝓝 t] fun s ↦ s ^ k := by
          filter_upwards [Ioi_mem_nhds ht] with s hs; simp [mem_Ioi.mp hs]
        simp only [ht, ↓reduceIte]
        have hd := hasDerivAt_pow k t
        simpa using hd.congr_of_eventuallyEq hev
    refine ⟨fun t ↦ (hderiv t).differentiableAt, fun h ↦ absurd h (WithTop.coe_ne_top), ?_⟩
    have hfun : deriv (fun s : ℝ ↦ if 0 < s then s ^ k else 0) =
        fun t : ℝ ↦ (k : ℝ) * (if 0 < t then t ^ (k - 1) else 0) :=
      funext fun t ↦ (hderiv t).deriv
    rw [hfun]
    exact (contDiff_const (c := (k : ℝ))).mul (contDiff_ite_pos_pow n (k - 1) (by omega))

/-- **Theorem 2 (sufficient direction, )**: if $0 < \beta \le 1$, $p \ge 1$,
`w` is $\ell^1$-summable with closed-disk generating function $\delta$, and
`HasScaledSymbolOrder β δ p` holds, then `IsConsistentFLMMOfOrder β w p`. -/
theorem isConsistentFLMMOfOrder_of_hasScaledSymbolOrder {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {w : ℕ → ℝ} (hw_abs : Summable (fun k : ℕ ↦ |w k|))
    {δ : ℂ → ℂ} (hδ : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → HasSum (fun k : ℕ ↦ (w k : ℂ) * ξ ^ k) (δ ξ))
    {p : ℕ} (hp : 1 ≤ p) (hord : HasScaledSymbolOrder β δ p) :
    IsConsistentFLMMOfOrder β w p := by
  rw [hasScaledSymbolOrder_def] at hord
  obtain ⟨r₀, hr₀, G, hG, hG0, hGj, hG_eq⟩ := hord
  rw [isConsistentFLMMOfOrder_def]
  intro t₀ T ht₀T y hy hsupp
  obtain ⟨C, hC, hbd⟩ := shifted_flmmDiffOp_asymptotic_expansion hβ₀ hβ₁
    (q := p) (m := p + 3) (by omega) (by push_cast; linarith) 0 hw_abs hδ hr₀ hG
    (fun ζ hζ hre ↦ by simpa using hG_eq ζ hζ hre) ht₀T hy hsupp
  refine ⟨C, hC, fun h hh t ht ↦ ?_⟩
  have hsum : (∑ j ∈ Finset.range p,
        (iteratedDeriv j G 0 / (j.factorial : ℂ)).re * h ^ j *
          rlDeriv (β + (j : ℝ)) t₀ y t) = rlDeriv β t₀ y t := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hp)
    rw [Finset.sum_range_succ']
    have hrest : ∑ x ∈ Finset.range q,
        (iteratedDeriv (x + 1) G 0 / ((x + 1).factorial : ℂ)).re * h ^ (x + 1) *
          rlDeriv (β + ((x + 1 : ℕ) : ℝ)) t₀ y t = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx_lt : x + 1 < q + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hx)
      rw [hGj (x + 1) (by omega) hx_lt, zero_div, Complex.zero_re, zero_mul, zero_mul]
    rw [hrest, zero_add]
    simp [hG0]
  have hstep := hbd h hh t ht
  simp only [zero_mul, add_zero] at hstep
  rw [hsum] at hstep
  exact hstep

/-- **Theorem 2 (two-term asymptotic Riemann–Liouville expansion, )**:
for $0 < \beta \le 1$, $1 \le p \le q$, `HasScaledSymbolOrder β δ p` with analytic extension `G`,
and causal $y \in C^{q + 3}(\mathbb{R})$,
$\Omega_h^\beta y(t) = {}^{RL}_{t_0} D_t^\beta y(t) + \sum_{j=p}^{q-1} a_j(\beta) h^j
{}^{RL}_{t_0} D_t^{\beta + j} y(t) + O(h^q)$. -/
theorem flmmDiffOp_asymptotic_expansion {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {w : ℕ → ℝ} (hw_abs : Summable (fun k : ℕ ↦ |w k|))
    {δ : ℂ → ℂ} (hδ : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → HasSum (fun k : ℕ ↦ (w k : ℂ) * ξ ^ k) (δ ξ))
    {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r₀))
    (hG0 : G 0 = 1) (hGj : ∀ j : ℕ, 1 ≤ j → j < p → iteratedDeriv j G 0 = 0)
    (hG_eq : ∀ z ∈ Metric.ball (0 : ℂ) r₀, 0 < z.re → G z = flmmScaledSymbol β δ z)
    {t₀ T : ℝ} (ht₀T : t₀ < T) {y : ℝ → ℝ} (hy : ContDiff ℝ (q + 3) y) (hsupp : ∀ τ ≤ t₀, y τ = 0) :
    ∃ C ≥ 0, ∀ h ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc t₀ T,
      |flmmDiffOp β h w y t -
        (rlDeriv β t₀ y t +
          ∑ j ∈ Finset.Ico p q,
            (iteratedDeriv j G 0 / (j.factorial : ℂ)).re * h ^ j *
              rlDeriv (β + (j : ℝ)) t₀ y t)| ≤ C * h ^ q := by
  obtain ⟨C, hC, hbd⟩ := shifted_flmmDiffOp_asymptotic_expansion hβ₀ hβ₁
    (q := q) (m := q + 3) (by omega) (by push_cast; linarith) 0 hw_abs hδ hr₀ hG
    (fun ζ hζ hre ↦ by simpa using hG_eq ζ hζ hre) ht₀T hy hsupp
  refine ⟨C, hC, fun h hh t ht ↦ ?_⟩
  have hsplit : (∑ j ∈ Finset.range q,
        (iteratedDeriv j G 0 / (j.factorial : ℂ)).re * h ^ j *
          rlDeriv (β + (j : ℝ)) t₀ y t) =
      rlDeriv β t₀ y t +
        ∑ j ∈ Finset.Ico p q,
          (iteratedDeriv j G 0 / (j.factorial : ℂ)).re * h ^ j *
            rlDeriv (β + (j : ℝ)) t₀ y t := by
    rw [← Finset.sum_range_add_sum_Ico _ hpq]
    congr 1
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hp)
    rw [Finset.sum_range_succ']
    have hrest : ∑ x ∈ Finset.range r,
        (iteratedDeriv (x + 1) G 0 / ((x + 1).factorial : ℂ)).re * h ^ (x + 1) *
          rlDeriv (β + ((x + 1 : ℕ) : ℝ)) t₀ y t = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx_lt : x + 1 < r + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hx)
      rw [hGj (x + 1) (by omega) hx_lt, zero_div, Complex.zero_re, zero_mul, zero_mul]
    rw [hrest, zero_add]
    simp [hG0]
  have hstep := hbd h hh t ht
  simp only [zero_mul, add_zero] at hstep
  rw [hsplit] at hstep
  exact hstep

/-- **Theorem 2 (necessary direction, )**: if `w` is consistent of order
$p \ge 1$ and $z^{-\beta} \delta(e^{-z})$ extends holomorphically to a neighborhood of $0$, then
`HasScaledSymbolOrder β δ p` holds. -/
theorem hasScaledSymbolOrder_of_isConsistentFLMMOfOrder {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {w : ℕ → ℝ} (hw_abs : Summable (fun k : ℕ ↦ |w k|))
    {δ : ℂ → ℂ} (hδ : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → HasSum (fun k : ℕ ↦ (w k : ℂ) * ξ ^ k) (δ ξ))
    {p : ℕ} (hp : 1 ≤ p) (hcons : IsConsistentFLMMOfOrder β w p)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r₀))
    (hG_eq : ∀ z ∈ Metric.ball (0 : ℂ) r₀, 0 < z.re → G z = flmmScaledSymbol β δ z) :
    HasScaledSymbolOrder β δ p := by
  let y : ℝ → ℝ := fun t ↦ if 0 < t then t ^ (p + 4) else 0
  have hy_cd : ContDiff ℝ (p + 3) y := contDiff_ite_pos_pow (p + 3) (p + 4) (by omega)
  have hy_supp : ∀ τ ≤ (0 : ℝ), y τ = 0 := fun τ hτ ↦ by simp [y, not_lt.mpr hτ]
  rw [isConsistentFLMMOfOrder_def] at hcons
  obtain ⟨C₁, hC₁, hbd₁⟩ := hcons (t₀ := 0) (T := 1) zero_lt_one hy_cd hy_supp
  obtain ⟨C₂, hC₂, hbd₂⟩ := shifted_flmmDiffOp_asymptotic_expansion hβ₀ hβ₁
    (q := p) (m := p + 3) (by omega) (by push_cast; linarith) 0 hw_abs hδ hr₀ hG
    (fun ζ hζ hre ↦ by simpa using hG_eq ζ hζ hre) zero_lt_one hy_cd hy_supp
  let a : ℕ → ℝ := fun j ↦ (iteratedDeriv j G 0 / (j.factorial : ℂ)).re
  let d : ℕ → ℂ := fun j ↦
    (((if j = 0 then a 0 - 1 else a j) * rlDeriv (β + (j : ℝ)) 0 y 1 : ℝ) : ℂ)
  have hsum_bd : ∀ᶠ x : ℝ in 𝓝[>] 0,
      ‖∑ j ∈ Finset.range p, d j * (x : ℂ) ^ j‖ ≤ (C₁ + C₂) * x ^ p := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
    have h1 := hbd₁ x hx 1 ⟨zero_le_one, le_rfl⟩
    have h2 : |flmmDiffOp β x w y 1 -
        ∑ j ∈ Finset.range p, a j * x ^ j * rlDeriv (β + (j : ℝ)) 0 y 1| ≤ C₂ * x ^ p := by
      simpa [a] using hbd₂ x hx 1 ⟨zero_le_one, le_rfl⟩
    have hsplit : (∑ j ∈ Finset.range p, a j * x ^ j * rlDeriv (β + (j : ℝ)) 0 y 1) -
        rlDeriv β 0 y 1 =
        ∑ j ∈ Finset.range p,
          ((if j = 0 then a 0 - 1 else a j) * rlDeriv (β + (j : ℝ)) 0 y 1) * x ^ j := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hp)
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, pow_zero, mul_one,
        Nat.cast_zero, add_zero]
      have hcongr : ∑ k ∈ Finset.range q,
          a (k + 1) * x ^ (k + 1) * rlDeriv (β + ((k + 1 : ℕ) : ℝ)) 0 y 1 =
          ∑ k ∈ Finset.range q,
            (a (k + 1) * rlDeriv (β + ((k + 1 : ℕ) : ℝ)) 0 y 1) * x ^ (k + 1) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hcongr]
      ring
    have hreal_eq : (∑ j ∈ Finset.range p, d j * (x : ℂ) ^ j) =
        (((∑ j ∈ Finset.range p, a j * x ^ j * rlDeriv (β + (j : ℝ)) 0 y 1) -
          rlDeriv β 0 y 1 : ℝ) : ℂ) := by
      rw [hsplit, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [d]; push_cast; rfl
    rw [hreal_eq, Complex.norm_real, Real.norm_eq_abs]
    calc |(∑ j ∈ Finset.range p, a j * x ^ j * rlDeriv (β + (j : ℝ)) 0 y 1) - rlDeriv β 0 y 1|
        ≤ |flmmDiffOp β x w y 1 - rlDeriv β 0 y 1| +
            |flmmDiffOp β x w y 1 -
              ∑ j ∈ Finset.range p, a j * x ^ j * rlDeriv (β + (j : ℝ)) 0 y 1| := by
          rw [show (∑ j ∈ Finset.range p, a j * x ^ j * rlDeriv (β + (j : ℝ)) 0 y 1) -
              rlDeriv β 0 y 1 =
            (flmmDiffOp β x w y 1 - rlDeriv β 0 y 1) -
              (flmmDiffOp β x w y 1 -
                ∑ j ∈ Finset.range p, a j * x ^ j * rlDeriv (β + (j : ℝ)) 0 y 1) by ring]
          exact abs_sub _ _
      _ ≤ C₁ * x ^ p + C₂ * x ^ p := add_le_add h1 h2
      _ = (C₁ + C₂) * x ^ p := by ring
  have hd_zero := eq_zero_of_sum_pow_bound hsum_bd
  have hrl_pos : ∀ j < p, 0 < rlDeriv (β + (j : ℝ)) 0 y 1 := by
    intro j hj
    have hγ₀ : 0 < β + (j : ℝ) := by positivity
    have hcongr : rlDeriv (β + (j : ℝ)) 0 y 1 =
        rlDeriv (β + (j : ℝ)) 0 (fun t : ℝ ↦ (t - 0) ^ (((p + 4 : ℕ) : ℝ))) 1 := by
      refine rlDeriv_congr (T := 2) ⟨zero_lt_one, by norm_num⟩ fun s hs ↦ ?_
      simp [y, hs.1, ← Real.rpow_natCast]
    rw [hcongr]
    rcases eq_or_lt_of_le hβ₁ with rfl | hβ_lt
    · have hnat : (1 : ℝ) + (j : ℝ) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hnat, rlDeriv_natCast]
      have hpow_fun : (fun t : ℝ ↦ (t - 0) ^ (((p + 4 : ℕ) : ℝ))) =
          fun t : ℝ ↦ t ^ (p + 4) := by ext t; simp only [sub_zero, Real.rpow_natCast]
      rw [hpow_fun, iteratedDeriv_pow]
      simp only [one_pow, mul_one, Nat.cast_pos]
      exact Nat.descFactorial_pos.mpr (by omega)
    · have hceil : ⌈β + (j : ℝ)⌉₊ = j + 1 :=
        ((mem_Ioc_sub_one_iff_eq_ceil hγ₀ (m := j + 1)).mp
          ⟨by push_cast; linarith, by push_cast; linarith⟩).symm
      have hlt : β + (j : ℝ) < (⌈β + (j : ℝ)⌉₊ : ℝ) := by rw [hceil]; push_cast; linarith
      have hj_le_p : (j : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hj
      have hdeg_pos : 0 < ((p + 4 : ℕ) : ℝ) + 1 - (β + (j : ℝ)) := by push_cast; linarith
      have hp4_pos : 0 < ((p + 4 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (p + 3)
      rw [rlDeriv_eq_riemannLiouvilleDerivOrder hlt, hceil,
        MeasureTheory.riemannLiouvilleDerivOrder_sub_rpow_of_pos zero_lt_one
          (by linarith [hp4_pos]) (by push_cast; linarith) (by push_cast; linarith)]
      simp only [sub_zero, Real.one_rpow, mul_one]
      exact div_pos (Real.Gamma_pos_of_pos (by linarith [hp4_pos]))
        (Real.Gamma_pos_of_pos hdeg_pos)
  have ha_zero : ∀ j < p, a j = if j = 0 then 1 else 0 := by
    intro j hj
    have hdj := Complex.ofReal_eq_zero.mp (hd_zero j hj)
    have hmul := (mul_eq_zero.mp hdj).resolve_right (hrl_pos j hj).ne'
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [↓reduceIte] at hmul ⊢; linarith
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)] at hmul ⊢; exact hmul
  have hreal_G : ∀ x : ℝ, 0 < x → x < r₀ → (G (x : ℂ)).im = 0 := by
    intro x hx₀ hx₁
    have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hx₀.le] using hx₁
    rw [hG_eq (x : ℂ) hx_ball (by simpa using hx₀), flmmScaledSymbol_def]
    have hδ_re : (δ (Complex.exp (-(x : ℂ)))).im = 0 := by
      have hnorm_le : ‖Complex.exp (-(x : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_exp]; simp [hx₀.le]
      have hs := hδ (Complex.exp (-(x : ℂ))) hnorm_le
      have hs' : HasSum (fun k : ℕ ↦ ((w k * (Real.exp (-x)) ^ k : ℝ) : ℂ))
          (δ (Complex.exp (-(x : ℂ)))) := by
        refine hs.congr_fun fun k ↦ ?_
        rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp, Complex.ofReal_neg]
      have him : HasSum (fun _ : ℕ ↦ (0 : ℝ)) (δ (Complex.exp (-(x : ℂ)))).im := by
        refine (Complex.imCLM.hasSum hs').congr_fun fun k ↦ ?_
        exact Complex.ofReal_im (w k * (Real.exp (-x)) ^ k)
      exact (hasSum_zero.unique him).symm
    have hpow : ((x : ℂ) ^ (β : ℂ)) = ((x ^ β : ℝ) : ℂ) := (Complex.ofReal_cpow hx₀.le β).symm
    have hδ_eq : δ (Complex.exp (-(x : ℂ))) = ((δ (Complex.exp (-(x : ℂ)))).re : ℂ) :=
      Complex.ext rfl hδ_re
    rw [hpow, hδ_eq, ← Complex.ofReal_div, Complex.ofReal_im]
  have him_zero : ∀ j : ℕ, (iteratedDeriv j G 0).im = 0 := by
    have hG0_an : AnalyticAt ℂ G 0 := hG 0 (Metric.mem_ball_self hr₀)
    have hind : ∀ (n : ℕ) (F : ℂ → ℂ), AnalyticAt ℂ F 0 →
        (∃ r₁ > 0, ∀ x : ℝ, 0 < x → x < r₁ → (F (x : ℂ)).im = 0) →
        (iteratedDeriv n F 0).im = 0 := by
      intro n
      induction n with
      | zero =>
        intro F hFa ⟨r₁, hr₁, hrx⟩
        have hcont : ContinuousAt (fun x : ℝ ↦ (F (x : ℂ)).im) 0 :=
          Complex.continuous_im.continuousAt.comp
            ((by simpa using hFa.continuousAt : ContinuousAt F ((0 : ℝ) : ℂ)).comp
              Complex.continuous_ofReal.continuousAt)
        have hlim0 : Tendsto (fun x : ℝ ↦ (F (x : ℂ)).im) (𝓝[>] 0) (𝓝 0) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [Ioo_mem_nhdsGT hr₁] with x hx; exact (hrx x hx.1 hx.2).symm)
        simpa using tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlim0
      | succ n ih =>
        intro F hFa ⟨r₁, hr₁, hrx⟩
        obtain ⟨r₂, hr₂, hball⟩ := Metric.eventually_nhds_iff_ball.mp hFa.eventually_analyticAt
        let r := min r₁ r₂
        have hr : 0 < r := lt_min hr₁ hr₂
        have hd_im : ∀ x : ℝ, 0 < x → x < r → (deriv F (x : ℂ)).im = 0 := by
          intro x hx₀ hx₁
          have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) r₂ := by
            simpa [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hx₀.le] using
              hx₁.trans_le (min_le_right _ _)
          have hd_r : HasDerivAt (fun t : ℝ ↦ (F (t : ℂ)).im) (deriv F (x : ℂ)).im x := by
            simpa only [Function.comp_def, Complex.imCLM_apply] using
              Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
                ((hball (x : ℂ) hx_ball).differentiableAt.hasDerivAt.comp_ofReal)
          have hev : (fun t : ℝ ↦ (F (t : ℂ)).im) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
            filter_upwards [Ioo_mem_nhds hx₀ (hx₁.trans_le (min_le_left _ _))] with t ht
            exact hrx t ht.1 ht.2
          exact hd_r.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev)
        rw [iteratedDeriv_succ']
        exact ih (deriv F) hFa.deriv ⟨r, hr, hd_im⟩
    exact fun j ↦ hind j G hG0_an ⟨r₀, hr₀, hreal_G⟩
  rw [hasScaledSymbolOrder_def]
  refine ⟨r₀, hr₀, G, hG, ?_, ?_, hG_eq⟩
  · have ha0 := ha_zero 0 hp
    simp only [a, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte] at ha0
    exact Complex.ext ha0 (by simpa using him_zero 0)
  · intro j hj1 hjp
    have haj := ha_zero j hjp
    simp only [a, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : j ≠ 0))] at haj
    have hdiv_re : (iteratedDeriv j G 0 / (j.factorial : ℂ)).re = 0 := haj
    have hdiv_im : (iteratedDeriv j G 0 / (j.factorial : ℂ)).im = 0 := by
      rw [Complex.div_natCast_im, him_zero j, zero_div]
    have hdiv0 : iteratedDeriv j G 0 / (j.factorial : ℂ) = 0 := Complex.ext hdiv_re hdiv_im
    exact (div_eq_zero_iff.mp hdiv0).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))

/-- **Theorem 2**: for $0 < \beta \le 1$, $p \ge 1$, and an FLMM whose
scaled generating symbol $z^{-\beta}\delta(e^{-z})$ extends holomorphically to a neighborhood of
$0$, the FLMM has order of consistency $p$ if and only if
$x^{-\beta} \delta(e^{-x}) = 1 + O(x^p)$ as $x \to 0^+$. -/
theorem isConsistentFLMMOfOrder_iff_scaledSymbol_asymp {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {w : ℕ → ℝ} (hw_abs : Summable (fun k : ℕ ↦ |w k|))
    {δ : ℂ → ℂ} (hδ : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → HasSum (fun k : ℕ ↦ (w k : ℂ) * ξ ^ k) (δ ξ))
    {p : ℕ} (hp : 1 ≤ p)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r₀))
    (hG_eq : ∀ z ∈ Metric.ball (0 : ℂ) r₀, 0 < z.re → G z = flmmScaledSymbol β δ z) :
    IsConsistentFLMMOfOrder β w p ↔
      (fun x : ℝ ↦ flmmScaledSymbol β δ (x : ℂ) - 1) =O[𝓝[>] (0 : ℝ)] fun x ↦ x ^ p := by
  constructor
  · intro hcons
    have hord :=
      hasScaledSymbolOrder_of_isConsistentFLMMOfOrder hβ₀ hβ₁ hw_abs hδ hp hcons hr₀ hG hG_eq
    rw [hasScaledSymbolOrder_def] at hord
    obtain ⟨r₀', hr₀', G', hG', hG0', hGj', hG'_eq⟩ := hord
    obtain ⟨r₁, hr₁, C, _, hbd⟩ := analyticAt_taylor_bound (hG' 0 (Metric.mem_ball_self hr₀')) p
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr₀' hr₁)] with x hx
    have hx_b0 : (x : ℂ) ∈ Metric.ball (0 : ℂ) r₀' := by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hx.1.le] using
        hx.2.trans_le (min_le_left _ _)
    have hx_b1 : (x : ℂ) ∈ Metric.ball (0 : ℂ) r₁ := by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hx.1.le] using
        hx.2.trans_le (min_le_right _ _)
    have hsum : (∑ j ∈ Finset.range p,
          (iteratedDeriv j G' 0 / (j.factorial : ℂ)) * (x : ℂ) ^ j) = 1 := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hp)
      rw [Finset.sum_range_succ']
      have hrest : ∑ k ∈ Finset.range q,
          (iteratedDeriv (k + 1) G' 0 / ((k + 1).factorial : ℂ)) * (x : ℂ) ^ (k + 1) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [hGj' (k + 1) (by omega) (Nat.succ_lt_succ (Finset.mem_range.mp hk)),
            zero_div, zero_mul]
      rw [hrest, zero_add]
      simp [hG0']
    rw [← hG'_eq (x : ℂ) hx_b0 (by simpa using hx.1), Real.norm_of_nonneg (pow_nonneg hx.1.le p)]
    simpa [hsum, Real.norm_of_nonneg hx.1.le] using hbd (x : ℂ) hx_b1
  · intro hO
    have hG0_an : AnalyticAt ℂ G 0 := hG 0 (Metric.mem_ball_self hr₀)
    have hO_G : (fun x : ℝ ↦
        G (x : ℂ) - ∑ j ∈ Finset.range p, (if j = 0 then (1 : ℂ) else 0) * (x : ℂ) ^ j)
          =O[𝓝[>] (0 : ℝ)] fun x ↦ x ^ p := by
      have hsum_one : ∀ x : ℝ, (∑ j ∈ Finset.range p,
          (if j = 0 then (1 : ℂ) else 0) * (x : ℂ) ^ j) = 1 := by
        intro x
        obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hp)
        rw [Finset.sum_range_succ']
        simp
      refine hO.congr' (by
        filter_upwards [Ioo_mem_nhdsGT hr₀] with x hx
        have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
          simpa [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hx.1.le] using hx.2
        rw [hG_eq (x : ℂ) hx_ball (by simpa using hx.1), hsum_one x]) EventuallyEq.rfl
    have hcoeff := analyticAt_eq_of_isBigO hG0_an hO_G
    have hord : HasScaledSymbolOrder β δ p := by
      rw [hasScaledSymbolOrder_def]
      refine ⟨r₀, hr₀, G, hG, ?_, ?_, hG_eq⟩
      · have h0 := hcoeff 0 hp
        simpa using h0
      · intro j hj1 hjp
        have hj := hcoeff j hjp
        simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : j ≠ 0))] at hj
        exact (div_eq_zero_iff.mp hj).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
    exact isConsistentFLMMOfOrder_of_hasScaledSymbolOrder hβ₀ hβ₁ hw_abs hδ hp hord

end Theorem2Consistency

/-! ### 3. Grünwald Approximation, Integer Shifts, and $O(h^2)$ Superconvergence at $r = \beta/2$ -/

section GrunwaldAndSuperconvergence

private noncomputable def phiExp : ℂ → ℂ :=
  dslope (fun w : ℂ ↦ 1 - Complex.exp (-w)) 0

private lemma analyticAt_cexp_const_mul (c z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (c * w)) z :=
  (Complex.differentiable_exp.comp (differentiable_const c |>.mul differentiable_id)).analyticAt z

private lemma analyticOnNhd_cpow_const_of_slitPlane {f : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hf : AnalyticOnNhd ℂ f s) (h0 : ∀ z ∈ s, f z ∈ Complex.slitPlane) (c : ℂ) :
    AnalyticOnNhd ℂ (fun z ↦ (f z) ^ c) s := by
  have hdiff : DifferentiableOn ℂ f s :=
    fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt
  exact fun z hz ↦ (hdiff.cpow_const h0).analyticAt (hs.mem_nhds hz)

private lemma analyticOnNhd_phiExp : AnalyticOnNhd ℂ phiExp univ := by
  have hbase : AnalyticOnNhd ℂ (fun w : ℂ ↦ 1 - Complex.exp (-w)) univ := fun z _ ↦
    analyticAt_const.sub (by simpa using analyticAt_cexp_const_mul (-1) z)
  exact hbase.dslope 0

private lemma phiExp_mul_self (z : ℂ) : z * phiExp z = 1 - Complex.exp (-z) := by
  have h := sub_smul_dslope (fun w : ℂ ↦ 1 - Complex.exp (-w)) 0 z
  simpa [phiExp, sub_zero, smul_eq_mul] using h

private lemma iteratedDeriv_id_mul_zero {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (n : ℕ) :
    iteratedDeriv (n + 1) (fun z : ℂ ↦ z * F z) 0 =
      ((n + 1 : ℕ) : ℂ) * iteratedDeriv n F 0 := by
  induction n generalizing F with
  | zero =>
    have hd : HasDerivAt (fun z : ℂ ↦ z * F z) (1 * F 0 + 0 * deriv F 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul hF.differentiableAt.hasDerivAt
    simpa using hd.deriv
  | succ n ih =>
    have hd_ev : deriv (fun z : ℂ ↦ z * F z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ F z + z * deriv F z := by
      filter_upwards [hF.eventually_analyticAt] with z hz
      have h1 := ((hasDerivAt_id z).mul hz.differentiableAt.hasDerivAt).deriv
      dsimp [id] at h1
      exact h1.trans (by ring)
    have hprod_an : AnalyticAt ℂ (fun z : ℂ ↦ z * deriv F z) 0 := analyticAt_id.mul hF.deriv
    have hadd : (fun z : ℂ ↦ F z + z * deriv F z) = F + fun z : ℂ ↦ z * deriv F z := rfl
    rw [iteratedDeriv_succ', hd_ev.iteratedDeriv_eq (n + 1), hadd,
      iteratedDeriv_add (hF.contDiffAt.of_le le_top) (hprod_an.contDiffAt.of_le le_top),
      ih hF.deriv, ← iteratedDeriv_succ']
    push_cast
    ring

private lemma iteratedDeriv_one_sub_exp_neg (n : ℕ) :
    iteratedDeriv (n + 1) (fun w : ℂ ↦ 1 - Complex.exp (-w)) 0 = (-1 : ℂ) ^ n := by
  have hsub : (fun w : ℂ ↦ 1 - Complex.exp (-w)) =
      (fun _ : ℂ ↦ (1 : ℂ)) - fun w : ℂ ↦ Complex.exp (-w) := rfl
  have hcexp : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (-w)) 0 := by
    simpa using analyticAt_cexp_const_mul (-1) 0
  have hc1 : iteratedDeriv (n + 1) (fun _ : ℂ ↦ (1 : ℂ)) 0 = 0 := by
    rw [iteratedDeriv_succ', show (deriv fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ (0 : ℂ) from by
      ext _; exact deriv_const _ _]
    exact iteratedDeriv_const_zero
  rw [hsub, iteratedDeriv_sub (contDiffAt_const.of_le le_top) (hcexp.contDiffAt.of_le le_top),
    hc1, zero_sub]
  have hexp : ∀ k : ℕ, iteratedDeriv k (fun w : ℂ ↦ Complex.exp (-w)) =
      fun w : ℂ ↦ (-1 : ℂ) ^ k * Complex.exp (-w) := by
    intro k
    induction k with
    | zero => ext w; simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      ext w
      have hd : HasDerivAt (fun z : ℂ ↦ (-1 : ℂ) ^ k * Complex.exp (-z))
          ((-1 : ℂ) ^ k * (Complex.exp (-w) * -1)) w :=
        ((Complex.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w)).const_mul _
      rw [hd.deriv, pow_succ]
      ring
  rw [hexp (n + 1)]
  simp only [neg_zero, Complex.exp_zero, mul_one, pow_succ]
  ring

private lemma phiExp_zero : phiExp 0 = 1 := by
  have h0 := analyticOnNhd_phiExp 0 (mem_univ 0)
  have heq : (fun z : ℂ ↦ z * phiExp z) = fun z : ℂ ↦ 1 - Complex.exp (-z) :=
    funext phiExp_mul_self
  have h1 : iteratedDeriv 1 (fun z : ℂ ↦ z * phiExp z) 0 =
      iteratedDeriv 1 (fun z : ℂ ↦ 1 - Complex.exp (-z)) 0 := by rw [heq]
  rw [iteratedDeriv_id_mul_zero h0 0, iteratedDeriv_one_sub_exp_neg 0] at h1
  simpa using h1

private lemma deriv_phiExp_zero : deriv phiExp 0 = -(1 / 2 : ℂ) := by
  have h0 := analyticOnNhd_phiExp 0 (mem_univ 0)
  have heq : (fun z : ℂ ↦ z * phiExp z) = fun z : ℂ ↦ 1 - Complex.exp (-z) :=
    funext phiExp_mul_self
  have h2 : iteratedDeriv 2 (fun z : ℂ ↦ z * phiExp z) 0 =
      iteratedDeriv 2 (fun z : ℂ ↦ 1 - Complex.exp (-z)) 0 := by rw [heq]
  rw [iteratedDeriv_id_mul_zero h0 1, iteratedDeriv_one_sub_exp_neg 1, iteratedDeriv_one] at h2
  norm_num at h2
  linear_combination h2 / 2

private lemma iteratedDeriv_two_phiExp_zero : iteratedDeriv 2 phiExp 0 = (1 / 3 : ℂ) := by
  have h0 := analyticOnNhd_phiExp 0 (mem_univ 0)
  have heq : (fun z : ℂ ↦ z * phiExp z) = fun z : ℂ ↦ 1 - Complex.exp (-z) :=
    funext phiExp_mul_self
  have h3 : iteratedDeriv 3 (fun z : ℂ ↦ z * phiExp z) 0 =
      iteratedDeriv 3 (fun z : ℂ ↦ 1 - Complex.exp (-z)) 0 := by rw [heq]
  rw [iteratedDeriv_id_mul_zero h0 2, iteratedDeriv_one_sub_exp_neg 2] at h3
  norm_num at h3
  linear_combination h3 / 3

private lemma exists_ball_re_phiExp_pos :
    ∃ r₀ > 0, ∀ z ∈ Metric.ball (0 : ℂ) r₀, 0 < (phiExp z).re := by
  have hcont : Continuous (fun z : ℂ ↦ (phiExp z).re) :=
    Complex.continuous_re.comp analyticOnNhd_phiExp.continuous
  have hopen : IsOpen {z : ℂ | 0 < (phiExp z).re} := isOpen_lt continuous_const hcont
  have hmem : (0 : ℂ) ∈ {z : ℂ | 0 < (phiExp z).re} := by simp [phiExp_zero]
  exact Metric.isOpen_iff.mp hopen 0 hmem

private lemma cpow_phiExp_eq_flmmScaledSymbol {β : ℝ} {z : ℂ}
    (hphi : 0 < (phiExp z).re) (hz : 0 < z.re) :
    (phiExp z) ^ (β : ℂ) = flmmScaledSymbol β (fun ξ ↦ (1 - ξ) ^ (β : ℂ)) z := by
  have hz_ne : z ≠ 0 := by intro h; rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have hp_ne : phiExp z ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hphi; exact lt_irrefl 0 hphi
  have harg_z := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have harg_p := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hphi))
  have hlog : Complex.log (z * phiExp z) = Complex.log z + Complex.log (phiExp z) :=
    (Complex.log_mul_eq_add_log_iff hz_ne hp_ne).mpr
      ⟨by linarith [harg_z.1, harg_p.1, Real.pi_pos],
        by linarith [harg_z.2, harg_p.2, Real.pi_pos]⟩
  have hmul : (z * phiExp z) ^ (β : ℂ) = z ^ (β : ℂ) * (phiExp z) ^ (β : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hz_ne hp_ne), hlog, add_mul, Complex.exp_add,
      ← Complex.cpow_def_of_ne_zero hz_ne, ← Complex.cpow_def_of_ne_zero hp_ne]
  rw [phiExp_mul_self] at hmul
  rw [flmmScaledSymbol_def, hmul,
    mul_div_cancel_left₀ _ (Complex.cpow_ne_zero_iff.mpr (Or.inl hz_ne))]

private lemma sga_analytic_bridge (β r : ℝ) :
    ∃ r₀ > 0, ∃ H : ℂ → ℂ,
      AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) r₀) ∧
      H 0 = 1 ∧
      deriv H 0 = (r : ℂ) - (β : ℂ) / 2 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r₀, 0 < z.re →
        H z = Complex.exp ((r : ℂ) * z) *
          flmmScaledSymbol β (fun ξ ↦ (1 - ξ) ^ (β : ℂ)) z := by
  obtain ⟨r₀, hr₀, hphi⟩ := exists_ball_re_phiExp_pos
  let H : ℂ → ℂ := fun z ↦ Complex.exp ((r : ℂ) * z) * (phiExp z) ^ (β : ℂ)
  have hcpow_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ (phiExp z) ^ (β : ℂ)) (Metric.ball (0 : ℂ) r₀) :=
    analyticOnNhd_cpow_const_of_slitPlane Metric.isOpen_ball
      (fun z _ ↦ analyticOnNhd_phiExp z (mem_univ z))
      (fun z hz ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (hphi z hz))) (β : ℂ)
  have hexp_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.exp ((r : ℂ) * z)) (Metric.ball (0 : ℂ) r₀) :=
    fun z _ ↦ analyticAt_cexp_const_mul (r : ℂ) z
  refine ⟨r₀, hr₀, H, hexp_an.mul hcpow_an, ?_, ?_, ?_⟩
  · simp [H, phiExp_zero]
  · have hd1 : HasDerivAt (fun z : ℂ ↦ Complex.exp ((r : ℂ) * z))
        (Complex.exp ((r : ℂ) * 0) * ((r : ℂ) * 1)) 0 :=
      (Complex.hasDerivAt_exp ((r : ℂ) * 0)).comp (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ))
    have hd2 : HasDerivAt (fun z : ℂ ↦ (phiExp z) ^ (β : ℂ))
        ((β : ℂ) * (phiExp 0) ^ ((β : ℂ) - 1) * deriv phiExp 0) 0 :=
      ((analyticOnNhd_phiExp 0 (mem_univ 0)).differentiableAt.hasDerivAt).cpow_const
        (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [phiExp_zero])))
    have hdH := hd1.mul hd2
    change deriv ((fun z : ℂ ↦ Complex.exp ((r : ℂ) * z)) *
      fun z : ℂ ↦ (phiExp z) ^ (β : ℂ)) 0 = _
    rw [hdH.deriv, phiExp_zero, deriv_phiExp_zero]
    simp only [mul_zero, Complex.exp_zero, mul_one, one_mul, Complex.one_cpow]
    ring
  · intro z hz hz_re
    dsimp [H]
    rw [cpow_phiExp_eq_flmmScaledSymbol (hphi z hz) hz_re]

/-- **First-order convergence of the Grünwald approximation**:
for $0 < \beta \le 1$, $t_0 < T$, and $y \in C^4(\mathbb{R})$ vanishing for $\tau \le t_0$,
$|\delta_h^\beta y(t) - {}^{RL}_{t_0} D_t^\beta y(t)| \le C h$ uniformly for $h \in (0, 1]$ and
$t \in [t_0, T]$. -/
theorem grunwaldApprox_sub_rlDeriv_le {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {t₀ T : ℝ} (ht₀T : t₀ < T) {y : ℝ → ℝ} (hy : ContDiff ℝ 4 y) (hsupp : ∀ τ ≤ t₀, y τ = 0) :
    ∃ C ≥ 0, ∀ h ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc t₀ T,
      |grunwaldApprox β h y t - rlDeriv β t₀ y t| ≤ C * h := by
  obtain ⟨r₀, hr₀, H, hH, hH0, _, hH_eq⟩ := sga_analytic_bridge β 0
  obtain ⟨C, hC, hbd⟩ := shifted_flmmDiffOp_asymptotic_expansion hβ₀ hβ₁
    (q := 1) (m := 4) (by omega) (by norm_num at *; linarith) 0
    (summable_abs_grunwaldWeight hβ₀.le hβ₁)
    (fun _ hξ ↦ hasSum_grunwaldWeight_closedDisk hβ₀ hβ₁ hξ) hr₀ hH
    (fun ζ hζ hre ↦ by simpa using hH_eq ζ hζ hre) ht₀T hy hsupp
  refine ⟨C, hC, fun h hh t ht ↦ ?_⟩
  have hstep := hbd h hh t ht
  simp only [zero_mul, add_zero, flmmDiffOp_grunwaldWeight, Finset.range_one,
    Finset.sum_singleton, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, hH0,
    Complex.one_re, pow_zero, one_mul, Nat.cast_zero, pow_one] at hstep
  exact hstep

/-- Convergence of the Grünwald approximation $\delta_h^\beta y(t)$ to the Riemann–Liouville
derivative ${}^{RL}_{t_0} D_t^\beta y(t)$ as $h \to 0^+$. -/
theorem tendsto_grunwaldApprox_rlDeriv {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {t₀ T : ℝ} (ht₀T : t₀ < T) {y : ℝ → ℝ} (hy : ContDiff ℝ 4 y) (hsupp : ∀ τ ≤ t₀, y τ = 0)
    {t : ℝ} (ht : t ∈ Icc t₀ T) :
    Tendsto (fun h : ℝ ↦ grunwaldApprox β h y t) (𝓝[>] 0) (𝓝 (rlDeriv β t₀ y t)) := by
  obtain ⟨C, _, hbd⟩ := grunwaldApprox_sub_rlDeriv_le hβ₀ hβ₁ ht₀T hy hsupp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun h : ℝ ↦ C * h) ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
    rw [Real.norm_eq_abs, abs_norm]
    exact hbd h hh t ht
  · have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.continuousAt.tendsto)
    simpa using (tendsto_const_nhds (x := C)).mul hid

/-- Convergence of the Grünwald approximation $\delta_h^\beta y(t)$ to the Caputo derivative
${}^C_{t_0} D_t^\beta y(t)$ as $h \to 0^+$ for $t > t_0$ when $y(t_0) = 0$. -/
theorem tendsto_grunwaldApprox_caputoDerivAt {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {t₀ T : ℝ} (ht₀T : t₀ < T) {y : ℝ → ℝ} (hy : ContDiff ℝ 4 y) (hsupp : ∀ τ ≤ t₀, y τ = 0)
    {t : ℝ} (ht : t ∈ Ioc t₀ T) :
    Tendsto (fun h : ℝ ↦ grunwaldApprox β h y t) (𝓝[>] 0) (𝓝 (caputoDerivAt β t₀ y t)) := by
  have hy_ceil : ContDiff ℝ ⌈β⌉₊ y :=
    hy.of_le (by rw [ceil_eq_one_of_mem_Ioc hβ₀ hβ₁]; norm_num)
  rw [← rlDeriv_eq_caputoDerivAt_of_iteratedDeriv_eq_zero hβ₀ ht.1 hy_ceil (fun k hk ↦ by
    rw [ceil_eq_one_of_mem_Ioc hβ₀ hβ₁] at hk
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    simpa using hsupp t₀ le_rfl)]
  exact tendsto_grunwaldApprox_rlDeriv hβ₀ hβ₁ ht₀T hy hsupp (Ioc_subset_Icc_self ht)

/-- **First-order convergence of the integer-shift Grünwald approximation**:
for $0 < \beta \le 1$, any integer shift $k \in \mathbb{Z}$, $t_0 < T$, and $y \in C^4(\mathbb{R})$
vanishing for $\tau \le t_0$,
$|\delta_{h, k}^\beta y(t) - {}^{RL}_{t_0} D_t^\beta y(t)| \le C h$ uniformly for $h \in (0, 1]$ and
$t \in [t_0, T]$. -/
theorem shiftedGrunwaldApprox_int_sub_rlDeriv_le {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (k : ℤ) {t₀ T : ℝ} (ht₀T : t₀ < T) {y : ℝ → ℝ} (hy : ContDiff ℝ 4 y)
    (hsupp : ∀ τ ≤ t₀, y τ = 0) :
    ∃ C ≥ 0, ∀ h ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc t₀ T,
      |shiftedGrunwaldApprox β h (k : ℝ) y t - rlDeriv β t₀ y t| ≤ C * h := by
  obtain ⟨r₀, hr₀, H, hH, hH0, _, hH_eq⟩ := sga_analytic_bridge β (k : ℝ)
  obtain ⟨C, hC, hbd⟩ := shifted_flmmDiffOp_asymptotic_expansion hβ₀ hβ₁
    (q := 1) (m := 4) (by omega) (by norm_num at *; linarith) (k : ℝ)
    (summable_abs_grunwaldWeight hβ₀.le hβ₁)
    (fun _ hξ ↦ hasSum_grunwaldWeight_closedDisk hβ₀ hβ₁ hξ) hr₀ hH hH_eq ht₀T hy hsupp
  refine ⟨C, hC, fun h hh t ht ↦ ?_⟩
  have hstep := hbd h hh t ht
  have hsga : flmmDiffOp β h (grunwaldWeight β) y (t + (k : ℝ) * h) =
      shiftedGrunwaldApprox β h (k : ℝ) y t := by
    rw [flmmDiffOp_def, shiftedGrunwaldApprox_def]
    congr 1; refine tsum_congr fun j ↦ ?_; congr 2; ring
  rw [hsga] at hstep
  simp only [Finset.range_one, Finset.sum_singleton, iteratedDeriv_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, hH0, Complex.one_re, pow_zero, one_mul, Nat.cast_zero, add_zero,
    pow_one] at hstep
  exact hstep

/-- **$O(h^2)$ superconvergence of the shifted Grünwald approximation at $r = \beta/2$**:
for $0 < \beta \le 1$, $t_0 < T$, and $y \in C^5(\mathbb{R})$ vanishing for $\tau \le t_0$,
$|\delta_{h, \beta/2}^\beta y(t) - {}^{RL}_{t_0} D_t^\beta y(t)| \le C h^2$ uniformly for
$h \in (0, 1]$ and $t \in [t_0, T]$. -/
theorem shiftedGrunwaldApprox_half_sub_rlDeriv_le {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {t₀ T : ℝ} (ht₀T : t₀ < T) {y : ℝ → ℝ} (hy : ContDiff ℝ 5 y) (hsupp : ∀ τ ≤ t₀, y τ = 0) :
    ∃ C ≥ 0, ∀ h ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc t₀ T,
      |shiftedGrunwaldApprox β h (β / 2) y t - rlDeriv β t₀ y t| ≤ C * h ^ 2 := by
  obtain ⟨r₀, hr₀, H, hH, hH0, hdH0, hH_eq⟩ := sga_analytic_bridge β (β / 2)
  obtain ⟨C, hC, hbd⟩ := shifted_flmmDiffOp_asymptotic_expansion hβ₀ hβ₁
    (q := 2) (m := 5) (by omega) (by norm_num at *; linarith) (β / 2)
    (summable_abs_grunwaldWeight hβ₀.le hβ₁)
    (fun _ hξ ↦ hasSum_grunwaldWeight_closedDisk hβ₀ hβ₁ hξ) hr₀ hH hH_eq ht₀T hy hsupp
  refine ⟨C, hC, fun h hh t ht ↦ ?_⟩
  have hstep := hbd h hh t ht
  have hsga : flmmDiffOp β h (grunwaldWeight β) y (t + (β / 2) * h) =
      shiftedGrunwaldApprox β h (β / 2) y t := by
    rw [flmmDiffOp_def, shiftedGrunwaldApprox_def]
    congr 1; refine tsum_congr fun j ↦ ?_; congr 2; ring
  have hd_zero : deriv H 0 = 0 := by rw [hdH0]; push_cast; ring
  have hsum : (∑ j ∈ Finset.range 2,
        (iteratedDeriv j H 0 / (j.factorial : ℂ)).re * h ^ j *
          rlDeriv (β + (j : ℝ)) t₀ y t) = rlDeriv β t₀ y t := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [hH0, iteratedDeriv_one, hd_zero]
  rw [hsga, hsum] at hstep
  exact hstep

end GrunwaldAndSuperconvergence

/-! ### 4. Nodal Alignment, NFLMM2 Generating Series, Order 2, and BDF2 Bridge -/

section NewFLMM2Order

private lemma taylor_first_order_bound {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) {M : ℝ}
    {x₀ x : ℝ} (hbd : ∀ s ∈ uIcc x₀ x, |iteratedDeriv 2 y s| ≤ M) :
    |y x - (y x₀ + deriv y x₀ * (x - x₀))| ≤ M * (x - x₀) ^ 2 / 2 := by
  rcases eq_or_ne x₀ x with rfl | hne
  · simp
  · obtain ⟨x', hx', hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv hne (n := 1) (hy.contDiffOn (s := uIcc x₀ x))
    have htay : taylorWithinEval y 1 (uIcc x₀ x) x₀ x = y x₀ + deriv y x₀ * (x - x₀) := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
        iteratedDerivWithin_zero, Nat.factorial_one, pow_one,
        iteratedDerivWithin_one, smul_eq_mul]
      have hdw : derivWithin y (uIcc x₀ x) x₀ = deriv y x₀ :=
        ((hy.differentiable (by decide)).differentiableAt).derivWithin
          (uniqueDiffOn_Icc (min_lt_max.mpr hne) x₀ left_mem_uIcc)
      rw [hdw]
      ring
    rw [htay] at hrem
    have hfac : ((1 + 1).factorial : ℝ) = 2 := by norm_num
    rw [hrem, hfac, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg (x - x₀))]
    have hM' := hbd x' (Ioo_subset_Icc_self hx')
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM' (sq_nonneg (x - x₀))) (by norm_num)

/-- **Second-order nodal alignment error bound**:
for $y \in C^2(\mathbb{R})$, $0 \le \beta \le 1$, and $h \ge 0$, approximating
$y(t - (k - \beta/2)h)$ by the linear combination
$(1 + \beta/2) y(t - k h) - (\beta/2) y(t - (k + 1) h)$ on grid nodes incurs an error bounded by
$\frac{M}{2} \frac{\beta}{2}\left(1 + \frac{\beta}{2}\right) h^2$, where $M$ bounds $|y''|$ on
$[t - (k + 1) h, t - (k - \beta/2) h]$. -/
theorem nodal_alignment_error_le {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) {β h t M : ℝ}
    (hβ₀ : 0 ≤ β) (hh : 0 ≤ h) (k : ℕ)
    (hbd : ∀ s ∈ Icc (t - ((k + 1 : ℕ) : ℝ) * h) (t - ((k : ℝ) - β / 2) * h),
      |iteratedDeriv 2 y s| ≤ M) :
    |y (t - ((k : ℝ) - β / 2) * h) -
      ((1 + β / 2) * y (t - (k : ℝ) * h) - (β / 2) * y (t - ((k + 1 : ℕ) : ℝ) * h))| ≤
      (M / 2) * (β / 2) * (1 + β / 2) * h ^ 2 := by
  let x₀ : ℝ := t - (k : ℝ) * h
  let x₁ : ℝ := t - ((k : ℝ) - β / 2) * h
  let x₂ : ℝ := t - ((k + 1 : ℕ) : ℝ) * h
  have hdx₁ : x₁ - x₀ = (β / 2) * h := by dsimp [x₁, x₀]; ring
  have hdx₂ : x₂ - x₀ = -h := by dsimp [x₂, x₀]; push_cast; ring
  have hsub₁ : uIcc x₀ x₁ ⊆ Icc x₂ x₁ := by
    rw [uIcc_of_le (by dsimp [x₀, x₁]; nlinarith)]
    exact Icc_subset_Icc_left (by dsimp [x₂, x₀]; push_cast; nlinarith)
  have hsub₂ : uIcc x₀ x₂ ⊆ Icc x₂ x₁ := by
    rw [uIcc_of_ge (by dsimp [x₂, x₀]; push_cast; nlinarith)]
    exact Icc_subset_Icc_right (by dsimp [x₀, x₁]; nlinarith)
  have hb₁ := taylor_first_order_bound hy (fun s hs ↦ hbd s (hsub₁ hs))
  have hb₂ := taylor_first_order_bound hy (fun s hs ↦ hbd s (hsub₂ hs))
  rw [hdx₁] at hb₁
  rw [hdx₂] at hb₂
  have hid : y x₁ - ((1 + β / 2) * y x₀ - (β / 2) * y x₂) =
      (y x₁ - (y x₀ + deriv y x₀ * ((β / 2) * h))) +
        (β / 2) * (y x₂ - (y x₀ + deriv y x₀ * (-h))) := by ring
  rw [show t - ((k : ℝ) - β / 2) * h = x₁ from rfl,
    show t - (k : ℝ) * h = x₀ from rfl,
    show t - ((k + 1 : ℕ) : ℝ) * h = x₂ from rfl, hid]
  calc |(y x₁ - (y x₀ + deriv y x₀ * ((β / 2) * h))) +
          (β / 2) * (y x₂ - (y x₀ + deriv y x₀ * (-h)))|
      ≤ |y x₁ - (y x₀ + deriv y x₀ * ((β / 2) * h))| +
          |(β / 2) * (y x₂ - (y x₀ + deriv y x₀ * (-h)))| := abs_add_le _ _
    _ ≤ M * ((β / 2) * h) ^ 2 / 2 + (β / 2) * (M * (-h) ^ 2 / 2) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ β / 2)]
        exact add_le_add hb₁ (mul_le_mul_of_nonneg_left hb₂ (by positivity))
    _ = (M / 2) * (β / 2) * (1 + β / 2) * h ^ 2 := by ring

/-- **Errata witness for printed  (line 446 of `arXiv:2201.09103v1`)**:
evaluating the printed right-hand side $(1 + \beta/2) y(t_n - k h) - (\beta/2) y(t_n - (k - 1) h)$
on the smooth linear function $y(t) = t$ yields a first-order discrepancy $\beta h$ instead of
$O(h^2)$. -/
theorem errata_eq_align_printed_sign (β h t₀ : ℝ) (n k : ℕ) :
    let y : ℝ → ℝ := id
    let tn : ℝ := t₀ + (n : ℝ) * h
    y (tn - ((k : ℝ) - β / 2) * h) -
      ((1 + β / 2) * y (tn - (k : ℝ) * h) - (β / 2) * y (tn - ((k : ℝ) - 1) * h)) =
    β * h := by
  dsimp [id]
  ring

/-- **Series reformulation**: for $0 \le \beta \le 1$ and any bounded function
$y : \mathbb{R} \to \mathbb{R}$, substituting the nodal alignment combination into
$\delta_{h, \beta/2}^\beta y(t)$ produces `flmmDiffOp β h (nflmm2Weight β) y t`. -/
theorem nflmm2_raw_tsum_eq_flmmDiffOp {β h t : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {y : ℝ → ℝ} {M : ℝ} (hM : ∀ τ : ℝ, |y τ| ≤ M) :
    h ^ (-β) * ∑' k : ℕ, grunwaldWeight β k *
      ((1 + β / 2) * y (t - (k : ℝ) * h) - (β / 2) * y (t - ((k + 1 : ℕ) : ℝ) * h)) =
    flmmDiffOp β h (nflmm2Weight β) y t := by
  have hM_nn : 0 ≤ M := (abs_nonneg (y 0)).trans (hM 0)
  have hg := summable_abs_grunwaldWeight hβ₀ hβ₁
  have hs0 : Summable (fun k : ℕ ↦ (1 + β / 2) * (grunwaldWeight β k * y (t - (k : ℝ) * h))) := by
    refine Summable.of_norm_bounded ((hg.mul_left M).mul_left |1 + β / 2|) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |1 + β / 2| * (|grunwaldWeight β k| * |y (t - (k : ℝ) * h)|)
        ≤ |1 + β / 2| * (|grunwaldWeight β k| * M) := by
          gcongr; exact hM _
      _ = |1 + β / 2| * (M * |grunwaldWeight β k|) := by ring
  have hs1 : Summable (fun k : ℕ ↦
      (β / 2) * (grunwaldWeight β k * y (t - ((k + 1 : ℕ) : ℝ) * h))) := by
    refine Summable.of_norm_bounded ((hg.mul_left M).mul_left |β / 2|) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |β / 2| * (|grunwaldWeight β k| * |y (t - ((k + 1 : ℕ) : ℝ) * h)|)
        ≤ |β / 2| * (|grunwaldWeight β k| * M) := by
          gcongr; exact hM _
      _ = |β / 2| * (M * |grunwaldWeight β k|) := by ring
  have hshift : (∑' k : ℕ, (β / 2) * (grunwaldWeight β k * y (t - ((k + 1 : ℕ) : ℝ) * h))) =
      ∑' j : ℕ, match j with
        | 0 => 0
        | k + 1 => (β / 2) * (grunwaldWeight β k * y (t - ((k + 1 : ℕ) : ℝ) * h)) := by
    have hs1' : Summable (fun j : ℕ ↦ match j with
        | 0 => (0 : ℝ)
        | k + 1 => (β / 2) * (grunwaldWeight β k * y (t - ((k + 1 : ℕ) : ℝ) * h))) :=
      (summable_nat_add_iff 1).mp hs1
    rw [hs1'.tsum_eq_zero_add, zero_add]
  have hs_shift : Summable (fun j : ℕ ↦ match j with
      | 0 => (0 : ℝ)
      | k + 1 => (β / 2) * (grunwaldWeight β k * y (t - ((k + 1 : ℕ) : ℝ) * h))) :=
    (summable_nat_add_iff 1).mp hs1
  rw [flmmDiffOp_def]
  congr 1
  have hsplit : (∑' k : ℕ, grunwaldWeight β k *
        ((1 + β / 2) * y (t - (k : ℝ) * h) - (β / 2) * y (t - ((k + 1 : ℕ) : ℝ) * h))) =
      (∑' k : ℕ, (1 + β / 2) * (grunwaldWeight β k * y (t - (k : ℝ) * h))) -
        ∑' k : ℕ, (β / 2) * (grunwaldWeight β k * y (t - ((k + 1 : ℕ) : ℝ) * h)) := by
    rw [← hs0.tsum_sub hs1]
    refine tsum_congr fun k ↦ by ring
  rw [hsplit, hshift, ← hs0.tsum_sub hs_shift]
  refine tsum_congr fun j ↦ ?_
  cases j with
  | zero =>
    rw [nflmm2Weight_zero, grunwaldWeight_zero]
    simp only [Nat.cast_zero, zero_mul, sub_zero, sub_zero]
    ring
  | succ k =>
    rw [nflmm2Weight_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

/-- **Theorem 4 (generating-function analytic expansion, , line 518)**:
for any $\beta \in \mathbb{R}$, $x^{-\beta} \delta_{\mathrm{NFLMM2}}(e^{-x})$ extends
holomorphically to a neighborhood of $0$ with Taylor expansion
$1 + 0 \cdot x - \frac{\beta(3\beta + 5)}{24} x^2 + O(x^3)$. -/
theorem nflmm2ScaledSymbol_expansion (β : ℝ) :
    ∃ r₀ > 0, ∃ G : ℂ → ℂ,
      AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r₀) ∧
      G 0 = 1 ∧
      iteratedDeriv 1 G 0 = 0 ∧
      iteratedDeriv 2 G 0 / (2 : ℂ) = -((β : ℂ) * (3 * (β : ℂ) + 5) / 24) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r₀, 0 < z.re →
        G z = flmmScaledSymbol β (nflmm2Gen β) z := by
  obtain ⟨r₀, hr₀, hphi⟩ := exists_ball_re_phiExp_pos
  let F₁ : ℂ → ℂ := fun z ↦ (phiExp z) ^ (β : ℂ)
  let F₂ : ℂ → ℂ := fun z ↦ nflmm2Poly β (Complex.exp (-z))
  let G : ℂ → ℂ := fun z ↦ F₁ z * F₂ z
  have hF₁_an : AnalyticOnNhd ℂ F₁ (Metric.ball (0 : ℂ) r₀) :=
    analyticOnNhd_cpow_const_of_slitPlane Metric.isOpen_ball
      (fun z _ ↦ analyticOnNhd_phiExp z (mem_univ z))
      (fun z hz ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (hphi z hz))) (β : ℂ)
  have hF₂_eq : F₂ = fun z : ℂ ↦ (1 + (β : ℂ) / 2) - ((β : ℂ) / 2) * Complex.exp (-z) :=
    funext fun z ↦ nflmm2Poly_def β (Complex.exp (-z))
  have hF₂_an : AnalyticOnNhd ℂ F₂ (Metric.ball (0 : ℂ) r₀) := by
    rw [hF₂_eq]
    exact fun z _ ↦
      analyticAt_const.sub (analyticAt_const.mul (by simpa using analyticAt_cexp_const_mul (-1) z))
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r₀) := hF₁_an.mul hF₂_an
  have hF₁0 : F₁ 0 = 1 := by simp [F₁, phiExp_zero]
  have hF₂0 : F₂ 0 = 1 := by simp [F₂]
  have hdF₁_ev : deriv F₁ =ᶠ[𝓝 (0 : ℂ)] fun z : ℂ ↦
      (β : ℂ) * ((phiExp z) ^ ((β : ℂ) - 1) * deriv phiExp z) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀] with z hz
    have hd : HasDerivAt F₁ ((β : ℂ) * (phiExp z) ^ ((β : ℂ) - 1) * deriv phiExp z) z :=
      ((analyticOnNhd_phiExp z (mem_univ z)).differentiableAt.hasDerivAt).cpow_const
        (Complex.mem_slitPlane_iff.mpr (Or.inl (hphi z hz)))
    exact hd.deriv.trans (by ring)
  have hdF₁0 : deriv F₁ 0 = -(β : ℂ) / 2 := by
    rw [hdF₁_ev.eq_of_nhds, phiExp_zero, deriv_phiExp_zero]
    simp only [Complex.one_cpow]
    ring
  have hdF₂_eq : deriv F₂ = fun z : ℂ ↦ ((β : ℂ) / 2) * Complex.exp (-z) := by
    ext z
    rw [hF₂_eq]
    have hd : HasDerivAt (fun w : ℂ ↦ (1 + (β : ℂ) / 2) - ((β : ℂ) / 2) * Complex.exp (-w))
        (0 - ((β : ℂ) / 2) * (Complex.exp (-z) * -1)) z :=
      (hasDerivAt_const z _).sub (((Complex.hasDerivAt_exp (-z)).comp z
        (hasDerivAt_neg z)).const_mul _)
    exact hd.deriv.trans (by ring)
  have hdF₂0 : deriv F₂ 0 = (β : ℂ) / 2 := by rw [hdF₂_eq]; simp
  have hdG_ev : deriv G =ᶠ[𝓝 (0 : ℂ)] fun z : ℂ ↦ deriv F₁ z * F₂ z + F₁ z * deriv F₂ z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀] with z hz
    exact ((hF₁_an z hz).differentiableAt.hasDerivAt.mul
      (hF₂_an z hz).differentiableAt.hasDerivAt).deriv
  have hdG0 : deriv G 0 = 0 := by
    rw [hdG_ev.eq_of_nhds, hdF₁0, hF₂0, hF₁0, hdF₂0]
    ring
  have hd2F₁ : iteratedDeriv 2 F₁ 0 = (β : ℂ) * (3 * (β : ℂ) + 1) / 12 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdF₁_ev.deriv_eq]
    have hdphi_an : AnalyticAt ℂ (deriv phiExp) 0 := (analyticOnNhd_phiExp 0 (mem_univ 0)).deriv
    have hd_pow : HasDerivAt (fun z : ℂ ↦ (phiExp z) ^ ((β : ℂ) - 1))
        (((β : ℂ) - 1) * (phiExp 0) ^ (((β : ℂ) - 1) - 1) * deriv phiExp 0) 0 :=
      ((analyticOnNhd_phiExp 0 (mem_univ 0)).differentiableAt.hasDerivAt).cpow_const
        (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [phiExp_zero])))
    have hd_prod : HasDerivAt (fun z : ℂ ↦
          (β : ℂ) * ((phiExp z) ^ ((β : ℂ) - 1) * deriv phiExp z))
        ((β : ℂ) * ((((β : ℂ) - 1) * (phiExp 0) ^ (((β : ℂ) - 1) - 1) * deriv phiExp 0) *
          deriv phiExp 0 + (phiExp 0) ^ ((β : ℂ) - 1) * deriv (deriv phiExp) 0)) 0 :=
      (hd_pow.mul hdphi_an.differentiableAt.hasDerivAt).const_mul (β : ℂ)
    rw [hd_prod.deriv, ← iteratedDeriv_one, ← iteratedDeriv_succ,
      iteratedDeriv_two_phiExp_zero, phiExp_zero, iteratedDeriv_one, deriv_phiExp_zero]
    simp only [Complex.one_cpow, mul_one]
    ring
  have hd2F₂ : iteratedDeriv 2 F₂ 0 = -(β : ℂ) / 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdF₂_eq]
    have hd : HasDerivAt (fun z : ℂ ↦ ((β : ℂ) / 2) * Complex.exp (-z))
        (((β : ℂ) / 2) * (Complex.exp (-0) * -1)) 0 :=
      ((Complex.hasDerivAt_exp (-0)).comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))).const_mul _
    rw [hd.deriv]
    simp only [neg_zero, Complex.exp_zero]
    ring
  have hd2G : iteratedDeriv 2 G 0 = -((β : ℂ) * (3 * (β : ℂ) + 5) / 12) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdG_ev.deriv_eq]
    have hF₁0_an : AnalyticAt ℂ F₁ 0 := hF₁_an 0 (Metric.mem_ball_self hr₀)
    have hF₂0_an : AnalyticAt ℂ F₂ 0 := hF₂_an 0 (Metric.mem_ball_self hr₀)
    have hd_sum : HasDerivAt (fun z : ℂ ↦ deriv F₁ z * F₂ z + F₁ z * deriv F₂ z)
        ((deriv (deriv F₁) 0 * F₂ 0 + deriv F₁ 0 * deriv F₂ 0) +
          (deriv F₁ 0 * deriv F₂ 0 + F₁ 0 * deriv (deriv F₂) 0)) 0 :=
      (hF₁0_an.deriv.differentiableAt.hasDerivAt.mul hF₂0_an.differentiableAt.hasDerivAt).add
        (hF₁0_an.differentiableAt.hasDerivAt.mul hF₂0_an.deriv.differentiableAt.hasDerivAt)
    rw [hd_sum.deriv, show deriv (deriv F₁) 0 = iteratedDeriv 2 F₁ 0 by
          rw [iteratedDeriv_succ, iteratedDeriv_one],
      show deriv (deriv F₂) 0 = iteratedDeriv 2 F₂ 0 by
          rw [iteratedDeriv_succ, iteratedDeriv_one],
      hd2F₁, hd2F₂, hF₁0, hF₂0, hdF₁0, hdF₂0]
    ring
  refine ⟨r₀, hr₀, G, hG_an, ?_, ?_, ?_, ?_⟩
  · simp [G, hF₁0, hF₂0]
  · rw [iteratedDeriv_one, hdG0]
  · rw [hd2G]; ring
  · intro z hz hz_re
    dsimp [G, F₁, F₂]
    rw [cpow_phiExp_eq_flmmScaledSymbol (hphi z hz) hz_re,
      flmmScaledSymbol_def, flmmScaledSymbol_def, nflmm2Gen_def, nflmm2Poly_def]
    ring

/-- **Theorem 4 (generating-function order-2 characterization)**:
for any $\beta \in \mathbb{R}$, `HasScaledSymbolOrder β (nflmm2Gen β) 2` holds and
$x^{-\beta} \delta_{\mathrm{NFLMM2}}(e^{-x}) = 1 + O(x^2)$ as $x \to 0^+$. -/
theorem nflmm2ScaledSymbol_order_two (β : ℝ) :
    HasScaledSymbolOrder β (nflmm2Gen β) 2 ∧
      (fun x : ℝ ↦ flmmScaledSymbol β (nflmm2Gen β) (x : ℂ) - 1) =O[𝓝[>] (0 : ℝ)]
        fun x ↦ x ^ 2 := by
  obtain ⟨r₀, hr₀, G, hG, hG0, hG1, _, hG_eq⟩ := nflmm2ScaledSymbol_expansion β
  have hord : HasScaledSymbolOrder β (nflmm2Gen β) 2 := by
    rw [hasScaledSymbolOrder_def]
    refine ⟨r₀, hr₀, G, hG, hG0, fun j hj1 hj2 ↦ ?_, hG_eq⟩
    obtain rfl : j = 1 := by omega
    exact hG1
  refine ⟨hord, ?_⟩
  obtain ⟨r₁, hr₁, C, _, hbd⟩ := analyticAt_taylor_bound (hG 0 (Metric.mem_ball_self hr₀)) 2
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr₀ hr₁)] with x hx
  have hx_b0 : (x : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hx.1.le] using
      hx.2.trans_le (min_le_left _ _)
  have hx_b1 : (x : ℂ) ∈ Metric.ball (0 : ℂ) r₁ := by
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hx.1.le] using
      hx.2.trans_le (min_le_right _ _)
  have hsum : (∑ j ∈ Finset.range 2,
        (iteratedDeriv j G 0 / (j.factorial : ℂ)) * (x : ℂ) ^ j) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [hG0, hG1]
  rw [← hG_eq (x : ℂ) hx_b0 (by simpa using hx.1), Real.norm_of_nonneg (sq_nonneg x)]
  simpa [hsum, Real.norm_of_nonneg hx.1.le] using hbd (x : ℂ) hx_b1

/-- **Theorem 3 & Theorem 4 (order-2 consistency of NFLMM2)**:
for all $0 < \beta \le 1$, the new implicit FLMM with weights `nflmm2Weight β` is consistent of
order $2$: `IsConsistentFLMMOfOrder β (nflmm2Weight β) 2`. -/
theorem isConsistentFLMMOfOrder_nflmm2 {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    IsConsistentFLMMOfOrder β (nflmm2Weight β) 2 :=
  isConsistentFLMMOfOrder_of_hasScaledSymbolOrder hβ₀ hβ₁
    (summable_abs_nflmm2Weight hβ₀.le hβ₁)
    (fun _ hξ ↦ hasSum_nflmm2Weight_closedDisk hβ₀ hβ₁ hξ)
    (by norm_num) (nflmm2ScaledSymbol_order_two β).1

private lemma taylor_second_order_bound {y : ℝ → ℝ} (hy : ContDiff ℝ 3 y) {M : ℝ}
    {x₀ x : ℝ} (hbd : ∀ s ∈ uIcc x₀ x, |iteratedDeriv 3 y s| ≤ M) :
    |y x - (y x₀ + deriv y x₀ * (x - x₀) +
      (iteratedDeriv 2 y x₀ / 2) * (x - x₀) ^ 2)| ≤ M * |x - x₀| ^ 3 / 6 := by
  rcases eq_or_ne x₀ x with rfl | hne
  · simp
  · obtain ⟨x', hx', hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv hne (n := 2) (hy.contDiffOn (s := uIcc x₀ x))
    have htay : taylorWithinEval y 2 (uIcc x₀ x) x₀ x =
        y x₀ + deriv y x₀ * (x - x₀) + (iteratedDeriv 2 y x₀ / 2) * (x - x₀) ^ 2 := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hu : UniqueDiffOn ℝ (uIcc x₀ x) := uniqueDiffOn_Icc (min_lt_max.mpr hne)
      have hdw1 : derivWithin y (uIcc x₀ x) x₀ = deriv y x₀ :=
        ((hy.differentiable (by decide)).differentiableAt).derivWithin (hu x₀ left_mem_uIcc)
      have hdw2 : iteratedDerivWithin 2 y (uIcc x₀ x) x₀ = iteratedDeriv 2 y x₀ :=
        iteratedDerivWithin_eq_iteratedDeriv hu
          (hy.contDiffAt.of_le (by norm_num)) left_mem_uIcc
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
        iteratedDerivWithin_zero, Nat.factorial_one, pow_one, iteratedDerivWithin_one,
        Nat.factorial_two, Nat.cast_ofNat, smul_eq_mul, hdw1, hdw2]
      ring
    rw [htay] at hrem
    have hfac : ((2 + 1).factorial : ℝ) = 6 := by norm_num
    rw [hrem, hfac, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hM' := hbd x' (Ioo_subset_Icc_self hx')
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM' (pow_nonneg (abs_nonneg (x - x₀)) 3)) (by norm_num)

/-- **Theorem 3 ($O(h^2)$ truncation error under $C^4$ regularity for $0 < \beta \le 1$)**:
for $0 < \beta \le 1$, $t_0 < T$, and $y \in C^4(\mathbb{R})$ vanishing for $\tau \le t_0$,
$|\Omega_h^\beta y(t) - {}^{RL}_{t_0} D_t^\beta y(t)| \le C h^2$ uniformly for $h \in (0, 1]$ and
$t \in [t_0, T]$. -/
theorem nflmm2_sub_rlDeriv_le_of_contDiff_four {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {t₀ T : ℝ} (ht₀T : t₀ < T) {y : ℝ → ℝ} (hy : ContDiff ℝ 4 y) (hsupp : ∀ τ ≤ t₀, y τ = 0) :
    ∃ C ≥ 0, ∀ h ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc t₀ T,
      |flmmDiffOp β h (nflmm2Weight β) y t - rlDeriv β t₀ y t| ≤ C * h ^ 2 := by
  rcases lt_or_eq_of_le hβ₁ with hβ_lt | rfl
  · obtain ⟨r₀, hr₀, G, hG, hG0, hG1, _, hG_eq⟩ := nflmm2ScaledSymbol_expansion β
    obtain ⟨C, hC, hbd⟩ := shifted_flmmDiffOp_asymptotic_expansion hβ₀ hβ_lt.le
      (q := 2) (m := 4) (by omega) (by norm_num at *; linarith) 0
      (summable_abs_nflmm2Weight hβ₀.le hβ_lt.le)
      (fun _ hξ ↦ hasSum_nflmm2Weight_closedDisk hβ₀ hβ_lt.le hξ) hr₀ hG
      (fun ζ hζ hre ↦ by simpa using hG_eq ζ hζ hre) ht₀T hy hsupp
    refine ⟨C, hC, fun h hh t ht ↦ ?_⟩
    have hstep := hbd h hh t ht
    simp only [zero_mul, add_zero] at hstep
    have hsum : (∑ j ∈ Finset.range 2,
          (iteratedDeriv j G 0 / (j.factorial : ℂ)).re * h ^ j *
            rlDeriv (β + (j : ℝ)) t₀ y t) = rlDeriv β t₀ y t := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [hG0, hG1]
    rw [hsum] at hstep
    exact hstep
  · have hy3 : ContDiff ℝ 3 y := hy.of_le (by norm_num)
    have h3 : Continuous (iteratedDeriv 3 y) := hy.continuous_iteratedDeriv 3 (by norm_num)
    have hcont3 : Continuous (fun s : ℝ ↦ |iteratedDeriv 3 y s|) := h3.abs
    have hne : (Icc (t₀ - 2) T).Nonempty := ⟨T, by linarith, le_rfl⟩
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn hne hcont3.continuousOn
    refine ⟨|iteratedDeriv 3 y s₀|, abs_nonneg _, fun h hh t ht ↦ ?_⟩
    have hw0 : nflmm2Weight 1 0 = 3 / 2 := by rw [nflmm2Weight_zero]; norm_num
    have hw1 : nflmm2Weight 1 1 = -2 := by rw [nflmm2Weight_one]; norm_num
    have hw2 : nflmm2Weight 1 2 = 1 / 2 := by
      rw [nflmm2Weight_succ, grunwaldWeight_two, grunwaldWeight_one]; norm_num
    have hwk : ∀ k : ℕ, nflmm2Weight 1 (k + 3) = 0 := fun k ↦ by
      rw [nflmm2Weight_succ, grunwaldWeight_one_order_add_two (k + 1),
        grunwaldWeight_one_order_add_two k]
      ring
    have htsum : (∑' k : ℕ, nflmm2Weight 1 k * y (t - (k : ℝ) * h)) =
        (3 / 2) * y t - 2 * y (t - h) + (1 / 2) * y (t - 2 * h) := by
      rw [tsum_eq_sum (s := Finset.range 3) (fun k hk ↦ by
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by simp [Finset.mem_range] at hk; omega⟩
        rw [hwk m, zero_mul])]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_one, one_mul, Nat.cast_ofNat]
      rw [hw0, hw1, hw2]
      ring
    have hdiff_eq : flmmDiffOp 1 h (nflmm2Weight 1) y t =
        ((3 / 2) * y t - 2 * y (t - h) + (1 / 2) * y (t - 2 * h)) / h := by
      rw [flmmDiffOp_def, htsum, Real.rpow_neg_one, inv_mul_eq_div]
    have hbd_Icc : ∀ s ∈ Icc (t₀ - 2) T, |iteratedDeriv 3 y s| ≤ |iteratedDeriv 3 y s₀| :=
      fun s hs ↦ hs₀ hs
    have hsub1 : uIcc t (t - h) ⊆ Icc (t₀ - 2) T := by
      rw [uIcc_of_ge (by linarith [hh.1])]
      exact Icc_subset_Icc (by linarith [ht.1, hh.2]) ht.2
    have hsub2 : uIcc t (t - 2 * h) ⊆ Icc (t₀ - 2) T := by
      rw [uIcc_of_ge (by linarith [hh.1])]
      exact Icc_subset_Icc (by linarith [ht.1, hh.2]) ht.2
    let r₁ : ℝ := y (t - h) - (y t + deriv y t * (-h) + (iteratedDeriv 2 y t / 2) * (-h) ^ 2)
    let r₂ : ℝ :=
      y (t - 2 * h) - (y t + deriv y t * (-(2 * h)) + (iteratedDeriv 2 y t / 2) * (-(2 * h)) ^ 2)
    have hb1 : |r₁| ≤ |iteratedDeriv 3 y s₀| * h ^ 3 / 6 := by
      simpa [r₁, show t - h - t = -h by ring, abs_neg, abs_of_pos hh.1] using
        taylor_second_order_bound hy3 (fun s hs ↦ hbd_Icc s (hsub1 hs))
    have hb2 : |r₂| ≤ |iteratedDeriv 3 y s₀| * (2 * h) ^ 3 / 6 := by
      simpa [r₂, show t - 2 * h - t = -(2 * h) by ring, abs_neg,
        abs_of_pos (by linarith [hh.1] : 0 < 2 * h)] using
        taylor_second_order_bound hy3 (fun s hs ↦ hbd_Icc s (hsub2 hs))
    have herr_id :
        ((3 / 2) * y t - 2 * y (t - h) + (1 / 2) * y (t - 2 * h)) - h * deriv y t =
          (-2) * r₁ + (1 / 2) * r₂ := by dsimp [r₁, r₂]; ring
    have hnum_bd :
        |((3 / 2) * y t - 2 * y (t - h) + (1 / 2) * y (t - 2 * h)) - h * deriv y t| ≤
          |iteratedDeriv 3 y s₀| * h ^ 3 := by
      rw [herr_id]
      calc |(-2) * r₁ + (1 / 2) * r₂|
          ≤ |(-2) * r₁| + |(1 / 2) * r₂| := abs_add_le _ _
        _ = 2 * |r₁| + (1 / 2) * |r₂| := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        _ ≤ 2 * (|iteratedDeriv 3 y s₀| * h ^ 3 / 6) +
            (1 / 2) * (|iteratedDeriv 3 y s₀| * (2 * h) ^ 3 / 6) := by gcongr
        _ = |iteratedDeriv 3 y s₀| * h ^ 3 := by ring
    rw [hdiff_eq, rlDeriv_one,
      show ((3 / 2) * y t - 2 * y (t - h) + (1 / 2) * y (t - 2 * h)) / h - deriv y t =
        (((3 / 2) * y t - 2 * y (t - h) + (1 / 2) * y (t - 2 * h)) - h * deriv y t) / h by
          field_simp [hh.1.ne'],
      abs_div, abs_of_pos hh.1, div_le_iff₀ hh.1]
    simpa [pow_succ, mul_assoc] using hnum_bd

/-- **Remark 2 (classical $\beta = 1$ bridge to `LinearMultistep.bdf2`)**:
at order $\beta = 1$, the NFLMM2 weight sequence truncates to $(3/2, -2, 1/2, 0, 0, \dots)$,
matching the normalized 2-step backward differentiation formula `LinearMultistep.bdf2` rescaled
by $3/2$, which is order-2 consistent and $A$-stable. -/
theorem nflmm2Weight_one_order_eq_bdf2 :
    nflmm2Weight 1 0 = (3 / 2) * LinearMultistep.bdf2.alpha 2 ∧
    nflmm2Weight 1 1 = (3 / 2) * LinearMultistep.bdf2.alpha 1 ∧
    nflmm2Weight 1 2 = (3 / 2) * LinearMultistep.bdf2.alpha 0 ∧
    (∀ k : ℕ, nflmm2Weight 1 (k + 3) = 0) ∧
    (3 / 2) * LinearMultistep.bdf2.beta 2 = 1 ∧
    LinearMultistep.bdf2.beta 0 = 0 ∧
    LinearMultistep.bdf2.beta 1 = 0 ∧
    LinearMultistep.bdf2.IsConsistentOfOrder 2 ∧
    LinearMultistep.bdf2.IsMultistepAStable := by
  have hw0 : nflmm2Weight 1 0 = 3 / 2 := by rw [nflmm2Weight_zero]; norm_num
  have hw1 : nflmm2Weight 1 1 = -2 := by rw [nflmm2Weight_one]; norm_num
  have hw2 : nflmm2Weight 1 2 = 1 / 2 := by
    rw [nflmm2Weight_succ, grunwaldWeight_two, grunwaldWeight_one]; norm_num
  have hwk : ∀ k : ℕ, nflmm2Weight 1 (k + 3) = 0 := fun k ↦ by
    rw [nflmm2Weight_succ, grunwaldWeight_one_order_add_two (k + 1),
      grunwaldWeight_one_order_add_two k]
    ring
  have hbdf2 : LinearMultistep.bdf2 = ⟨![1 / 3, -4 / 3, 1], ![0, 0, 2 / 3]⟩ := rfl
  refine ⟨?_, ?_, ?_, hwk, ?_, ?_, ?_,
    LinearMultistep.isConsistentOfOrder_bdf2, LinearMultistep.isMultistepAStable_bdf2⟩
  · rw [hw0, hbdf2]; simp
  · rw [hw1, hbdf2]; simp; norm_num
  · rw [hw2, hbdf2]; simp; norm_num
  · rw [hbdf2]; simp
  · rw [hbdf2]; simp
  · rw [hbdf2]; simp

end NewFLMM2Order

end Papers.arxiv_2201_09103
