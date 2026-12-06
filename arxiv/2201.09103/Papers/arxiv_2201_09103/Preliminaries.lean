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

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import PaperLib.NumericalAnalysis.TimeIntegration.WSGD

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Fractional Calculus Preliminaries, FIVP–Volterra Equivalence, and FLMM Generating Symbols

Formalizes the foundational fractional-calculus operators, Grünwald and shifted Grünwald
approximations, fractional initial value problem (FIVP) reductions, Volterra integral equation
equivalence, Lipschitz uniqueness, and fractional linear multistep method (FLMM) weights and
generating functions from Sections 1, 2, 3, and 6 of H. M. Nasir and Khadija Al Hasani,
*Analysis of a new type of fractional linear multistep method of order two with improved
stability*, `arXiv:2201.09103v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_09103.rlIntegral`, `Papers.arxiv_2201_09103.rlDeriv`,
  `Papers.arxiv_2201_09103.caputoDerivAt`,
  `Papers.arxiv_2201_09103.mem_Ioc_sub_one_iff_eq_ceil`,
  `Papers.arxiv_2201_09103.ceil_eq_one_of_mem_Ioc`:
  left-sided Riemann–Liouville fractional integral (extended by $J_{t_0}^0 = \mathrm{id}$ so that
  $m - 1 < \beta \le m$ with $m = \lceil \beta \rceil$ uniformly includes integer orders),
  Riemann–Liouville fractional derivative, and Caputo fractional derivative, together with bridges
  to `MeasureTheory.riemannLiouvilleDerivOrder`, `MeasureTheory.caputoDerivOrder`,
  `MeasureTheory.riemannLiouvilleDeriv`, and `MeasureTheory.caputoDeriv`.
- `Papers.arxiv_2201_09103.rlDeriv_eq_caputoDerivAt_within_of_eq_zero`,
  `Papers.arxiv_2201_09103.rlDeriv_eq_caputoDerivAt_of_iteratedDeriv_eq_zero`,
  `Papers.arxiv_2201_09103.rlDeriv_sub_rpow`, `Papers.arxiv_2201_09103.caputoDerivAt_sub_rpow`,
  `Papers.arxiv_2201_09103.rlDeriv_posRpow_zero`,
  `Papers.arxiv_2201_09103.caputoDerivAt_posRpow_zero`:
  coincidence of Riemann–Liouville and Caputo derivatives under homogeneous initial conditions and
  power rules across $0 < \beta \le 1$ (including $\beta = 1$).
- `Papers.arxiv_2201_09103.grunwaldWeight`, `Papers.arxiv_2201_09103.grunwaldApprox`,
  `Papers.arxiv_2201_09103.shiftedGrunwaldApprox`,
  `Papers.arxiv_2201_09103.summable_abs_grunwaldWeight`,
  `Papers.arxiv_2201_09103.tsum_abs_grunwaldWeight_le_two`,
  `Papers.arxiv_2201_09103.hasSum_grunwaldWeight_closedDisk`,
  `Papers.arxiv_2201_09103.tsum_grunwaldWeight_eq_zero`:
  Grünwald weights, recurrence and Gamma representation, $\ell^1$ summability on $[0, 1]$,
  generating series identity on the closed unit disk $\|\xi\| \le 1$ for $0 < \beta \le 1$, and
  Grünwald / shifted Grünwald difference operators with causal finite-sum truncation.
- `Papers.arxiv_2201_09103.taylorInitialPoly`,
  `Papers.arxiv_2201_09103.SolvesCaputoFIVP`,
  `Papers.arxiv_2201_09103.SolvesGeneralCaputoFIVP`,
  `Papers.arxiv_2201_09103.SolvesHomogOriginRLFIVP`,
  `Papers.arxiv_2201_09103.solvesGeneralCaputoFIVP_iff_solvesHomogOriginRLFIVP`,
  `Papers.arxiv_2201_09103.solvesHomogOriginRLFIVP_iff_volterra`,
  `Papers.arxiv_2201_09103.solvesCaputoFIVP_unique_on_Icc`:
  Taylor-polynomial shift reduction from a general Caputo FIVP at $t_0$ to a homogeneous origin
  Riemann–Liouville FIVP, equivalence with the second-kind Volterra integral equation, and
  uniqueness on $[t_0, T]$ under a Lipschitz condition in the state variable.
- `Papers.arxiv_2201_09103.flmmDiffOp`, `Papers.arxiv_2201_09103.nflmm2Poly`,
  `Papers.arxiv_2201_09103.nflmm2Gen`, `Papers.arxiv_2201_09103.nflmm2Weight`,
  `Papers.arxiv_2201_09103.summable_abs_nflmm2Weight`,
  `Papers.arxiv_2201_09103.hasSum_nflmm2Weight`,
  `Papers.arxiv_2201_09103.hasSum_nflmm2Weight_closedDisk`,
  `Papers.arxiv_2201_09103.ft2Gen`, `Papers.arxiv_2201_09103.fbdfPoly`,
  `Papers.arxiv_2201_09103.fbdfGen`, `Papers.arxiv_2201_09103.fbdf2Gen`,
  `Papers.arxiv_2201_09103.famGen`, `Papers.arxiv_2201_09103.fam1Gen`:
  general Grünwald-type FLMM operator, weights and generating function of the proposed order-2
  method (NFLMM2) with closed-unit-disk series convergence, and comparison generating functions
  for FT2, FBDF$m$/FBDF2, and FAM/FAM1.

## Source correspondence

- `Nasir_Katheejah_21.tex` (`arXiv:2201.09103v1`):
  - Section 1 (, , , lines 71–81):
    `SolvesCaputoFIVP`, `solvesCaputoFIVP_unique_on_Icc`.
  - Section 2 (, , , lines 129–150, 172):
    `rlIntegral`, `mem_Ioc_sub_one_iff_eq_ceil`, `ceil_eq_one_of_mem_Ioc`, `rlDeriv`,
    `caputoDerivAt`, `rlDeriv_eq_caputoDerivAt_within_of_eq_zero`,
    `rlDeriv_eq_caputoDerivAt_of_iteratedDeriv_eq_zero`, `rlDeriv_sub_rpow`,
    `caputoDerivAt_sub_rpow`, `rlDeriv_posRpow_zero`, `caputoDerivAt_posRpow_zero`.
  - Section 2 & 2.1 (, , , ,
    lines 152–171, 189–204): `grunwaldWeight`, `grunwaldWeight_succ`, `grunwaldWeight_eq_gamma`,
    `summable_abs_grunwaldWeight`, `tsum_abs_grunwaldWeight_le_two`,
    `hasSum_grunwaldWeight_closedDisk`, `tsum_grunwaldWeight_eq_zero`, `grunwaldApprox`,
    `shiftedGrunwaldApprox`, `grunwaldApprox_eq_sum_of_support`.
  - Section 2.2 (, , , ,
    lines 220–254): `taylorInitialPoly`, `SolvesGeneralCaputoFIVP`, `SolvesHomogOriginRLFIVP`,
    `solvesGeneralCaputoFIVP_iff_solvesHomogOriginRLFIVP`,
    `solvesCaputoFIVP_iff_solvesHomogOriginRLFIVP`, `solvesHomogOriginRLFIVP_iff_volterra`,
    `solvesHomogOriginRLFIVP_posRpow`.
  - Sections 2.3, 2.4, 3, and 6 (, ,
    , lines 312–324, 385–412, 469–525, 817–828):
    `flmmDiffOp`, `flmmDiffOp_eq_sum_of_support`, `nflmm2Poly`, `nflmm2Gen`, `nflmm2Weight`,
    `summable_abs_nflmm2Weight`, `hasSum_nflmm2Weight`, `hasSum_nflmm2Weight_closedDisk`,
    `tsum_nflmm2Weight_eq_zero`, `ft2Gen`, `fbdfPoly`, `fbdfPoly_two`, `fbdfGen`, `fbdf2Gen`,
    `famGen`, `fam1Gen`.

## Formalization Notes

- In Section 6 (line 820 of `arXiv:2201.09103v1`), the display formula for $\delta_{FBDF2}(\xi)$
  contains a typographic omission of $\xi^2$ on the quadratic term, printing
  $(\frac{3}{2} - 2\xi + \frac{1}{2})^\beta$ instead of
  $(\frac{3}{2} - 2\xi + \frac{1}{2}\xi^2)^\beta$ as defined by the Section 2.4 FBDF polynomial
  $\sum_{k=1}^m \frac{1}{k}(1 - \xi)^k$ (line 399) and Remark 2 (line 525); `fbdf2Gen` is defined
  from `fbdfGen 2` and `fbdfPoly_two` proves the quadratic expansion
  $\frac{3}{2} - 2\xi + \frac{1}{2}\xi^2$.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2201_09103

/-! ### 1. Riemann–Liouville Integral, Fractional Derivatives, and Power Rules -/

section FractionalOperators

/-- Left-sided Riemann–Liouville fractional integral $J_{t_0}^\beta f(t)$ anchored at $t_0$,
extended at $\beta = 0$ by the identity operator $J_{t_0}^0 f = f$ so that fractional derivatives
of order $m - 1 < \beta \le m$ with $m = \lceil \beta \rceil$ include the integer boundary
$\beta = m$. -/
noncomputable def rlIntegral (β t₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if β = 0 then f t else MeasureTheory.riemannLiouvilleIntegral β t₀ f t

lemma rlIntegral_def (β t₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rlIntegral β t₀ f t =
      if β = 0 then f t else MeasureTheory.riemannLiouvilleIntegral β t₀ f t := by rfl

@[simp, grind =]
theorem rlIntegral_zero (t₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : rlIntegral 0 t₀ f t = f t := by
  simp [rlIntegral_def]

/-- For any nonzero order $\beta \ne 0$, `rlIntegral` coincides with
`MeasureTheory.riemannLiouvilleIntegral`. -/
theorem rlIntegral_of_ne_zero {β : ℝ} (hβ : β ≠ 0) (t₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rlIntegral β t₀ f t = MeasureTheory.riemannLiouvilleIntegral β t₀ f t := by
  rw [rlIntegral_def, ite_eq_right_iff.mpr fun h ↦ absurd h hβ]

/-- For $\beta > 0$, `rlIntegral` coincides with `MeasureTheory.riemannLiouvilleIntegral`. -/
theorem rlIntegral_of_pos {β : ℝ} (hβ : 0 < β) (t₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rlIntegral β t₀ f t = MeasureTheory.riemannLiouvilleIntegral β t₀ f t :=
  rlIntegral_of_ne_zero hβ.ne' t₀ f t

/-- At order $\beta = 1$, `rlIntegral 1 t₀ f t` equals $\int_{(t_0, t)} f(\tau)\,\mathrm{d}\tau$. -/
theorem rlIntegral_one (t₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rlIntegral 1 t₀ f t = ∫ τ in Ioo t₀ t, f τ := by
  rw [rlIntegral_of_pos one_pos, MeasureTheory.riemannLiouvilleIntegral_one]

/-- For $\beta > 0$ and $t \le t_0$, `rlIntegral β t₀ f t` vanishes. -/
theorem rlIntegral_of_le {β t₀ t : ℝ} (hβ : 0 < β) (ht : t ≤ t₀) (f : ℝ → ℝ) :
    rlIntegral β t₀ f t = 0 := by
  rw [rlIntegral_of_pos hβ, MeasureTheory.riemannLiouvilleIntegral_of_le ht]

/-- For $\beta > 0$, `rlIntegral β t₀ f t₀ = 0`. -/
theorem rlIntegral_same {β : ℝ} (hβ : 0 < β) (t₀ : ℝ) (f : ℝ → ℝ) :
    rlIntegral β t₀ f t₀ = 0 :=
  rlIntegral_of_le hβ le_rfl f

@[simp, grind =]
theorem rlIntegral_zero_fun (β t₀ t : ℝ) : rlIntegral β t₀ (0 : ℝ → ℝ) t = 0 := by
  by_cases hβ : β = 0
  · subst hβ; simp
  · rw [rlIntegral_of_ne_zero hβ, MeasureTheory.riemannLiouvilleIntegral_zero]

/-- Translation invariance of `rlIntegral` for all $\beta \in \mathbb{R}$. -/
theorem rlIntegral_comp_sub_right (β t₀ c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rlIntegral β (t₀ + c) (fun τ ↦ f (τ - c)) (t + c) = rlIntegral β t₀ f t := by
  by_cases hβ : β = 0
  · subst hβ; simp
  · simp only [rlIntegral_of_ne_zero hβ]
    exact MeasureTheory.riemannLiouvilleIntegral_comp_sub_right β t₀ c f t

/-- Ceiling characterization for positive fractional orders: for $\beta > 0$ and $m \in \mathbb{N}$,
$m - 1 < \beta \le m$ holds if and only if $m = \lceil \beta \rceil$. -/
theorem mem_Ioc_sub_one_iff_eq_ceil {β : ℝ} (hβ : 0 < β) {m : ℕ} :
    (m : ℝ) - 1 < β ∧ β ≤ (m : ℝ) ↔ m = ⌈β⌉₊ := by
  constructor
  · rintro ⟨hlo, hhi⟩
    have hm1 : 1 ≤ m := by exact_mod_cast (hβ.trans_le hhi : (0 : ℝ) < (m : ℝ))
    have hle : ⌈β⌉₊ ≤ m := Nat.ceil_le.mpr hhi
    have hlt : m - 1 < ⌈β⌉₊ := by rw [Nat.lt_ceil, Nat.cast_sub hm1, Nat.cast_one]; exact hlo
    omega
  · rintro rfl
    have hm1 : 1 ≤ ⌈β⌉₊ := Nat.ceil_pos.mpr hβ
    refine ⟨?_, Nat.le_ceil β⟩
    have hlt : ⌈β⌉₊ - 1 < ⌈β⌉₊ := by omega
    rw [Nat.lt_ceil, Nat.cast_sub hm1, Nat.cast_one] at hlt
    exact hlt

/-- For $0 < \beta \le 1$, the integer ceiling satisfies $\lceil \beta \rceil = 1$. -/
theorem ceil_eq_one_of_mem_Ioc {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) : ⌈β⌉₊ = 1 :=
  ((mem_Ioc_sub_one_iff_eq_ceil hβ₀ (m := 1)).mp
    ⟨by norm_num; exact hβ₀, by norm_num; exact hβ₁⟩).symm

/-- Left-sided Riemann–Liouville fractional derivative ${}^{RL}_{t_0} D_t^\beta y(t)$ of order
$\beta$ anchored at $t_0$, defined with integer ceiling $m = \lceil \beta \rceil$ by
$\frac{\mathrm{d}^m}{\mathrm{d}t^m} J_{t_0}^{m - \beta} y(t)$. -/
noncomputable def rlDeriv (β t₀ : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv ⌈β⌉₊ (rlIntegral ((⌈β⌉₊ : ℝ) - β) t₀ y) t

lemma rlDeriv_def (β t₀ : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    rlDeriv β t₀ y t = iteratedDeriv ⌈β⌉₊ (rlIntegral ((⌈β⌉₊ : ℝ) - β) t₀ y) t := by rfl

/-- Left-sided Caputo fractional derivative ${}^C_{t_0} D_t^\beta y(t)$ of order $\beta$ anchored
at $t_0$, defined with integer ceiling $m = \lceil \beta \rceil$ by
$J_{t_0}^{m - \beta} y^{(m)}(t)$. -/
noncomputable def caputoDerivAt (β t₀ : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  rlIntegral ((⌈β⌉₊ : ℝ) - β) t₀ (iteratedDeriv ⌈β⌉₊ y) t

lemma caputoDerivAt_def (β t₀ : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    caputoDerivAt β t₀ y t = rlIntegral ((⌈β⌉₊ : ℝ) - β) t₀ (iteratedDeriv ⌈β⌉₊ y) t := by rfl

/-- For non-integer $\beta$ ($\beta < \lceil \beta \rceil$), `rlDeriv` coincides with
`MeasureTheory.riemannLiouvilleDerivOrder ⌈β⌉₊`. -/
theorem rlDeriv_eq_riemannLiouvilleDerivOrder {β : ℝ} (hβ : β < (⌈β⌉₊ : ℝ))
    (t₀ : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    rlDeriv β t₀ y t = MeasureTheory.riemannLiouvilleDerivOrder ⌈β⌉₊ β t₀ y t := by
  rw [rlDeriv_def, MeasureTheory.riemannLiouvilleDerivOrder_def]
  have hfun : rlIntegral ((⌈β⌉₊ : ℝ) - β) t₀ y =
      MeasureTheory.riemannLiouvilleIntegral ((⌈β⌉₊ : ℝ) - β) t₀ y :=
    funext fun s ↦ rlIntegral_of_pos (sub_pos.mpr hβ) t₀ y s
  rw [hfun]

/-- For non-integer $\beta$ ($\beta < \lceil \beta \rceil$), `caputoDerivAt` coincides with
`MeasureTheory.caputoDerivOrder ⌈β⌉₊`. -/
theorem caputoDerivAt_eq_caputoDerivOrder {β : ℝ} (hβ : β < (⌈β⌉₊ : ℝ))
    (t₀ : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    caputoDerivAt β t₀ y t = MeasureTheory.caputoDerivOrder ⌈β⌉₊ β t₀ y t := by
  rw [caputoDerivAt_def, MeasureTheory.caputoDerivOrder_def,
    rlIntegral_of_pos (sub_pos.mpr hβ)]

/-- For $0 < \beta < 1$, `rlDeriv` coincides with `MeasureTheory.riemannLiouvilleDeriv`. -/
theorem rlDeriv_eq_riemannLiouvilleDeriv {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (t₀ : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    rlDeriv β t₀ y t = MeasureTheory.riemannLiouvilleDeriv β t₀ y t := by
  have hceil : ⌈β⌉₊ = 1 := ceil_eq_one_of_mem_Ioc hβ₀ hβ₁.le
  rw [rlDeriv_eq_riemannLiouvilleDerivOrder (by rw [hceil, Nat.cast_one]; exact hβ₁),
    hceil, MeasureTheory.riemannLiouvilleDerivOrder_one]

/-- For $0 < \beta < 1$, `caputoDerivAt` coincides with `MeasureTheory.caputoDeriv`. -/
theorem caputoDerivAt_eq_caputoDeriv {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (t₀ : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    caputoDerivAt β t₀ y t = MeasureTheory.caputoDeriv β t₀ y t := by
  have hceil : ⌈β⌉₊ = 1 := ceil_eq_one_of_mem_Ioc hβ₀ hβ₁.le
  rw [caputoDerivAt_eq_caputoDerivOrder (by rw [hceil, Nat.cast_one]; exact hβ₁),
    hceil, MeasureTheory.caputoDerivOrder_one]

/-- At any natural integer order $m \in \mathbb{N}$ (in particular $m \ge 1$), `rlDeriv` recovers
the classical $m$-th derivative `iteratedDeriv m y`. -/
@[simp, grind =]
theorem rlDeriv_natCast (m : ℕ) (t₀ : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    rlDeriv (m : ℝ) t₀ y t = iteratedDeriv m y t := by
  rw [rlDeriv_def, Nat.ceil_natCast, sub_self]
  have hfun : rlIntegral 0 t₀ y = y := funext fun s ↦ rlIntegral_zero t₀ y s
  rw [hfun]

/-- At any natural integer order $m \in \mathbb{N}$ (in particular $m \ge 1$), `caputoDerivAt`
recovers the classical $m$-th derivative `iteratedDeriv m y`. -/
@[simp, grind =]
theorem caputoDerivAt_natCast (m : ℕ) (t₀ : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    caputoDerivAt (m : ℝ) t₀ y t = iteratedDeriv m y t := by
  rw [caputoDerivAt_def, Nat.ceil_natCast, sub_self, rlIntegral_zero]

@[simp, grind =]
theorem rlDeriv_one (t₀ : ℝ) (y : ℝ → ℝ) (t : ℝ) : rlDeriv 1 t₀ y t = deriv y t := by
  simpa using rlDeriv_natCast 1 t₀ y t

@[simp, grind =]
theorem caputoDerivAt_one (t₀ : ℝ) (y : ℝ → ℝ) (t : ℝ) : caputoDerivAt 1 t₀ y t = deriv y t := by
  simpa using caputoDerivAt_natCast 1 t₀ y t

/-- Translation invariance of `rlDeriv`. -/
theorem rlDeriv_comp_sub_right (β t₀ c : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    rlDeriv β (t₀ + c) (fun τ ↦ y (τ - c)) (t + c) = rlDeriv β t₀ y t := by
  rw [rlDeriv_def, rlDeriv_def]
  have hfun : rlIntegral ((⌈β⌉₊ : ℝ) - β) (t₀ + c) (fun τ ↦ y (τ - c)) =
      fun s ↦ rlIntegral ((⌈β⌉₊ : ℝ) - β) t₀ y (s - c) := by
    ext s
    simpa [sub_add_cancel] using
      rlIntegral_comp_sub_right ((⌈β⌉₊ : ℝ) - β) t₀ c y (s - c)
  rw [hfun, iteratedDeriv_comp_sub_const]
  simp

/-- Translation invariance of `caputoDerivAt`. -/
theorem caputoDerivAt_comp_sub_right (β t₀ c : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    caputoDerivAt β (t₀ + c) (fun τ ↦ y (τ - c)) (t + c) = caputoDerivAt β t₀ y t := by
  rw [caputoDerivAt_def, caputoDerivAt_def]
  have hder : iteratedDeriv ⌈β⌉₊ (fun τ ↦ y (τ - c)) =
      fun τ ↦ iteratedDeriv ⌈β⌉₊ y (τ - c) :=
    iteratedDeriv_comp_sub_const ⌈β⌉₊ y c
  rw [hder, rlIntegral_comp_sub_right]

/-- Locality of `rlDeriv` on an open interval `(t₀, T)`. -/
theorem rlDeriv_congr {β t₀ T t : ℝ} {y₁ y₂ : ℝ → ℝ}
    (ht : t ∈ Ioo t₀ T) (h : EqOn y₁ y₂ (Ioo t₀ T)) :
    rlDeriv β t₀ y₁ t = rlDeriv β t₀ y₂ t := by
  rcases eq_or_lt_of_le (Nat.le_ceil β) with h_eq | h_lt
  · rw [h_eq, rlDeriv_natCast, rlDeriv_natCast]
    exact (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) h).iteratedDeriv_eq ⌈β⌉₊
  · rw [rlDeriv_eq_riemannLiouvilleDerivOrder h_lt, rlDeriv_eq_riemannLiouvilleDerivOrder h_lt]
    exact MeasureTheory.riemannLiouvilleDerivOrder_congr ht h

/-- Locality of `caputoDerivAt` on an open interval `(t₀, T)`. -/
theorem caputoDerivAt_congr {β t₀ T t : ℝ} {y₁ y₂ : ℝ → ℝ}
    (ht : t ∈ Ioo t₀ T) (h : EqOn y₁ y₂ (Ioo t₀ T)) :
    caputoDerivAt β t₀ y₁ t = caputoDerivAt β t₀ y₂ t := by
  rcases eq_or_lt_of_le (Nat.le_ceil β) with h_eq | h_lt
  · rw [h_eq, caputoDerivAt_natCast, caputoDerivAt_natCast]
    exact (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) h).iteratedDeriv_eq ⌈β⌉₊
  · rw [caputoDerivAt_eq_caputoDerivOrder h_lt, caputoDerivAt_eq_caputoDerivOrder h_lt]
    exact MeasureTheory.caputoDerivOrder_congr (h.mono (Ioo_subset_Ioo_right ht.2.le))

/-- Coincidence of the left Riemann–Liouville and Caputo fractional derivatives on $(t_0, T)$
for $y \in C^{\lceil \beta \rceil}([t_0, T])$ satisfying homogeneous initial conditions
$y_{[t_0, T]}^{(k)}(t_0) = 0$ for all $k < \lceil \beta \rceil$ (covering both non-integer
orders and integer orders $\beta = \lceil \beta \rceil$). -/
theorem rlDeriv_eq_caputoDerivAt_within_of_eq_zero {β t₀ T s : ℝ} {y : ℝ → ℝ}
    (hβ : 0 < β) (hs : s ∈ Ioo t₀ T) (hy : ContDiffOn ℝ ⌈β⌉₊ y (Icc t₀ T))
    (hzero : ∀ k < ⌈β⌉₊, iteratedDerivWithin k y (Icc t₀ T) t₀ = 0) :
    rlDeriv β t₀ y s = caputoDerivAt β t₀ y s := by
  rcases eq_or_lt_of_le (Nat.le_ceil β) with h_eq | h_lt
  · rw [h_eq, rlDeriv_natCast, caputoDerivAt_natCast]
  · have hm : 1 ≤ ⌈β⌉₊ := Nat.ceil_pos.mpr hβ
    have hlo : (⌈β⌉₊ : ℝ) - 1 < β := ((mem_Ioc_sub_one_iff_eq_ceil hβ).mpr rfl).1
    rw [rlDeriv_eq_riemannLiouvilleDerivOrder h_lt, caputoDerivAt_eq_caputoDerivOrder h_lt]
    exact MeasureTheory.riemannLiouvilleDerivOrder_eq_caputoDerivOrder_within_of_eq_zero
      hm hlo h_lt hs hy hzero

/-- Global coincidence of the left Riemann–Liouville and Caputo fractional derivatives at any
$s > t_0$ for $y \in C^{\lceil \beta \rceil}(\mathbb{R})$ satisfying $y^{(k)}(t_0) = 0$ for all
$k < \lceil \beta \rceil$. -/
theorem rlDeriv_eq_caputoDerivAt_of_iteratedDeriv_eq_zero {β t₀ s : ℝ} {y : ℝ → ℝ}
    (hβ : 0 < β) (hs : t₀ < s) (hy : ContDiff ℝ ⌈β⌉₊ y)
    (hzero : ∀ k < ⌈β⌉₊, iteratedDeriv k y t₀ = 0) :
    rlDeriv β t₀ y s = caputoDerivAt β t₀ y s := by
  rcases eq_or_lt_of_le (Nat.le_ceil β) with h_eq | h_lt
  · rw [h_eq, rlDeriv_natCast, caputoDerivAt_natCast]
  · have hm : 1 ≤ ⌈β⌉₊ := Nat.ceil_pos.mpr hβ
    have hlo : (⌈β⌉₊ : ℝ) - 1 < β := ((mem_Ioc_sub_one_iff_eq_ceil hβ).mpr rfl).1
    rw [rlDeriv_eq_riemannLiouvilleDerivOrder h_lt, caputoDerivAt_eq_caputoDerivOrder h_lt]
    exact MeasureTheory.riemannLiouvilleDerivOrder_eq_caputoDerivOrder_of_iteratedDeriv_eq_zero
      hm hlo h_lt hs hy hzero

private lemma deriv_sub_rpow_eq_gamma {t₀ t γ : ℝ} (ht : t₀ < t) (hγ : 0 < γ) :
    deriv (fun τ : ℝ ↦ (τ - t₀) ^ γ) t =
      Real.Gamma (γ + 1) / Real.Gamma γ * (t - t₀) ^ (γ - 1) := by
  have hd : HasDerivAt (fun τ : ℝ ↦ (τ - t₀) ^ γ) (1 * γ * (t - t₀) ^ (γ - 1)) t :=
    ((hasDerivAt_id' t).sub_const t₀).rpow_const (p := γ) (Or.inl (sub_pos.mpr ht).ne')
  have hG : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
  rw [hd.deriv, one_mul, Real.Gamma_add_one hγ.ne', mul_div_cancel_right₀ _ hG]

/-- Power rule for `rlDeriv` on shifted powers $\tau \mapsto (\tau - t_0)^\gamma$ across the full
range $0 < \beta \le 1$ (including $\beta = 1$) for $\gamma > 0$ and $t > t_0$. -/
theorem rlDeriv_sub_rpow {β γ t₀ t : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hγ : 0 < γ)
    (ht : t₀ < t) :
    rlDeriv β t₀ (fun τ ↦ (τ - t₀) ^ γ) t =
      Real.Gamma (γ + 1) / Real.Gamma (γ - β + 1) * (t - t₀) ^ (γ - β) := by
  rcases eq_or_lt_of_le hβ₁ with rfl | hβ_lt
  · rw [rlDeriv_one, deriv_sub_rpow_eq_gamma ht hγ, sub_add_cancel]
  · have hceil : ⌈β⌉₊ = 1 := ceil_eq_one_of_mem_Ioc hβ₀ hβ₁
    rw [rlDeriv_eq_riemannLiouvilleDerivOrder (by rw [hceil, Nat.cast_one]; exact hβ_lt), hceil,
      MeasureTheory.riemannLiouvilleDerivOrder_sub_rpow_of_pos ht (by linarith)
        (by norm_num; exact hβ_lt) (by linarith),
      show γ + 1 - β = γ - β + 1 by ring]

/-- Power rule for `caputoDerivAt` on shifted powers $\tau \mapsto (\tau - t_0)^\gamma$ across the
full range $0 < \beta \le 1$ (including $\beta = 1$) for $\gamma > 0$ and $t > t_0$. -/
theorem caputoDerivAt_sub_rpow {β γ t₀ t : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hγ : 0 < γ)
    (ht : t₀ < t) :
    caputoDerivAt β t₀ (fun τ ↦ (τ - t₀) ^ γ) t =
      Real.Gamma (γ + 1) / Real.Gamma (γ - β + 1) * (t - t₀) ^ (γ - β) := by
  rcases eq_or_lt_of_le hβ₁ with rfl | hβ_lt
  · rw [caputoDerivAt_one, deriv_sub_rpow_eq_gamma ht hγ, sub_add_cancel]
  · rw [caputoDerivAt_eq_caputoDeriv hβ₀ hβ_lt,
      MeasureTheory.caputoDeriv_sub_rpow hβ_lt hγ ht,
      show γ + 1 - β = γ - β + 1 by ring]

/-- Power rule for `rlDeriv` at $t_0 = 0$ on the zero-extended power function
$\tau \mapsto \tau_+^\gamma$ (`if 0 ≤ τ then τ ^ γ else 0`) for $0 < \beta \le 1$, $\gamma > 0$,
and $t > 0$. -/
theorem rlDeriv_posRpow_zero {β γ t : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hγ : 0 < γ)
    (ht : 0 < t) :
    rlDeriv β 0 (fun τ ↦ if 0 ≤ τ then τ ^ γ else 0) t =
      Real.Gamma (γ + 1) / Real.Gamma (γ - β + 1) * t ^ (γ - β) := by
  have heq : EqOn (fun τ : ℝ ↦ if 0 ≤ τ then τ ^ γ else 0)
      (fun τ : ℝ ↦ (τ - 0) ^ γ) (Ioo 0 (t + 1)) := fun τ hτ ↦ by simp [hτ.1.le]
  rw [rlDeriv_congr ⟨ht, by linarith⟩ heq, rlDeriv_sub_rpow hβ₀ hβ₁ hγ ht, sub_zero]

/-- Power rule for `caputoDerivAt` at $t_0 = 0$ on the zero-extended power function
$\tau \mapsto \tau_+^\gamma$ (`if 0 ≤ τ then τ ^ γ else 0`) for $0 < \beta \le 1$, $\gamma > 0$,
and $t > 0$. -/
theorem caputoDerivAt_posRpow_zero {β γ t : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hγ : 0 < γ)
    (ht : 0 < t) :
    caputoDerivAt β 0 (fun τ ↦ if 0 ≤ τ then τ ^ γ else 0) t =
      Real.Gamma (γ + 1) / Real.Gamma (γ - β + 1) * t ^ (γ - β) := by
  have heq : EqOn (fun τ : ℝ ↦ if 0 ≤ τ then τ ^ γ else 0)
      (fun τ : ℝ ↦ (τ - 0) ^ γ) (Ioo 0 (t + 1)) := fun τ hτ ↦ by simp [hτ.1.le]
  rw [caputoDerivAt_congr ⟨ht, by linarith⟩ heq, caputoDerivAt_sub_rpow hβ₀ hβ₁ hγ ht, sub_zero]

/-- Global $C^1(\mathbb{R})$ regularity of the zero-extended power $\tau \mapsto \tau_+^\gamma$
whenever $\gamma > 1$. -/
theorem contDiff_one_posRpow {γ : ℝ} (hγ : 1 < γ) :
    ContDiff ℝ 1 (fun τ : ℝ ↦ if 0 ≤ τ then τ ^ γ else 0) := by
  let g : ℝ → ℝ := fun τ ↦ if 0 ≤ τ then γ * τ ^ (γ - 1) else 0
  have hd : ∀ τ : ℝ, HasDerivAt (fun s : ℝ ↦ if 0 ≤ s then s ^ γ else 0) (g τ) τ := by
    intro τ
    rcases lt_trichotomy τ 0 with hneg | rfl | hpos
    · have hev : (fun s : ℝ ↦ if 0 ≤ s then s ^ γ else 0) =ᶠ[𝓝 τ] fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds hneg] with s hs
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs)
      simpa [g, not_le_of_gt hneg] using (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq hev
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have h0 : g 0 = 0 := by simp [g, Real.zero_rpow (sub_pos.mpr hγ).ne']
      rw [h0]
      have hlim : Tendsto (fun u : ℝ ↦ |u| ^ (γ - 1)) (𝓝[≠] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun x : ℝ ↦ |x| ^ (γ - 1)) 0 :=
          (continuous_abs.continuousAt).rpow_const (Or.inr (sub_pos.mpr hγ).le)
        simpa [Real.zero_rpow (sub_pos.mpr hγ).ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
      simp only [zero_add, Real.zero_rpow (by linarith : γ ≠ 0), le_refl, ↓reduceIte, sub_zero,
        smul_eq_mul, Real.norm_eq_abs]
      split_ifs with hu0
      · have hupos : 0 < u := lt_of_le_of_ne hu0 hu.symm
        rw [abs_of_pos hupos,
          show u⁻¹ * u ^ γ = u ^ (γ - 1) by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hupos]; congr 1; ring,
          abs_of_pos (Real.rpow_pos_of_pos hupos _)]
      · rw [mul_zero, abs_zero]
        exact Real.rpow_nonneg (abs_nonneg u) _
    · have hev : (fun s : ℝ ↦ if 0 ≤ s then s ^ γ else 0) =ᶠ[𝓝 τ] fun s ↦ s ^ γ := by
        filter_upwards [Ioi_mem_nhds hpos] with s hs
        exact ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp hs).le h
      have hd_pos : HasDerivAt (fun s : ℝ ↦ s ^ γ) (γ * τ ^ (γ - 1)) τ := by
        simpa using (hasDerivAt_id' τ).rpow_const (p := γ) (Or.inl hpos.ne')
      simpa [g, hpos.le] using hd_pos.congr_of_eventuallyEq hev
  have hg_cont : Continuous g := by
    refine Continuous.if_le (continuous_const.mul (Continuous.rpow_const continuous_id fun _ ↦
        Or.inr (sub_pos.mpr hγ).le))
      continuous_const continuous_const continuous_id fun x hx ↦ ?_
    subst hx; simp [Real.zero_rpow (sub_pos.mpr hγ).ne']
  rw [contDiff_one_iff_deriv]
  exact ⟨fun τ ↦ (hd τ).differentiableAt, hg_cont.congr fun τ ↦ ((hd τ).deriv).symm⟩

end FractionalOperators

/-! ### 2. Grünwald Weights, Closed-Disk Generating Series, GA, and SGA -/

section GrunwaldWeights

/-- Grünwald fractional difference weight $g_k^{(\beta)} = (-1)^k \binom{\beta}{k}$ of real order
$\beta \in \mathbb{R}$ and index $k \in \mathbb{N}$. -/
noncomputable def grunwaldWeight (β : ℝ) (k : ℕ) : ℝ :=
  NumericalAnalysis.grunwaldCoeff β k

lemma grunwaldWeight_def (β : ℝ) (k : ℕ) :
    grunwaldWeight β k = NumericalAnalysis.grunwaldCoeff β k := by rfl

@[simp, grind =]
theorem grunwaldWeight_zero (β : ℝ) : grunwaldWeight β 0 = 1 :=
  NumericalAnalysis.grunwaldCoeff_zero β

@[simp, grind =]
theorem grunwaldWeight_one (β : ℝ) : grunwaldWeight β 1 = -β :=
  NumericalAnalysis.grunwaldCoeff_one β

/-- Explicit value of the second Grünwald weight: $g_2^{(\beta)} = \frac{\beta(\beta - 1)}{2}$. -/
theorem grunwaldWeight_two (β : ℝ) : grunwaldWeight β 2 = β * (β - 1) / 2 :=
  NumericalAnalysis.grunwaldCoeff_two β

/-- Two-term recurrence $g_{k+1}^{(\beta)} = \left(1 - \frac{\beta + 1}{k + 1}\right) g_k^{(\beta)}$
for Grünwald weights. -/
theorem grunwaldWeight_succ (β : ℝ) (k : ℕ) :
    grunwaldWeight β (k + 1) = (1 - (β + 1) / (k + 1)) * grunwaldWeight β k :=
  NumericalAnalysis.grunwaldCoeff_succ β k

/-- For $0 < \beta < 1$ and $k \ge 1$, the Grünwald weight $g_k^{(\beta)}$ is strictly negative. -/
theorem grunwaldWeight_neg_of_pos {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) {k : ℕ} (hk : 0 < k) :
    grunwaldWeight β k < 0 :=
  NumericalAnalysis.grunwaldCoeff_neg_of_pos hβ₀ hβ₁ hk

/-- For $0 \le \beta \le 1$ and all $k \in \mathbb{N}$, $|g_k^{(\beta)}| \le 1$. -/
theorem abs_grunwaldWeight_le_one {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (k : ℕ) :
    |grunwaldWeight β k| ≤ 1 :=
  NumericalAnalysis.abs_grunwaldCoeff_le_one hβ₀ hβ₁ k

/-- Bridge from `grunwaldWeight` to `NumericalAnalysis.grunwaldCoeffGamma` away from non-positive
integer poles of $\Gamma(\beta - k + 1)$. -/
theorem grunwaldWeight_eq_grunwaldCoeffGamma {β : ℝ} {k : ℕ}
    (h : ∀ m : ℕ, β - (k : ℝ) + 1 ≠ -(m : ℝ)) :
    grunwaldWeight β k = NumericalAnalysis.grunwaldCoeffGamma β k :=
  NumericalAnalysis.grunwaldCoeff_eq_grunwaldCoeffGamma h

/-- Euler Gamma representation
$g_k^{(\beta)} = (-1)^k \frac{\Gamma(\beta + 1)}{\Gamma(\beta - k + 1) k!}$ whenever
$\beta - k + 1$ avoids the non-positive integer poles of $\Gamma$. -/
theorem grunwaldWeight_eq_gamma {β : ℝ} {k : ℕ}
    (h : ∀ m : ℕ, β - (k : ℝ) + 1 ≠ -(m : ℝ)) :
    grunwaldWeight β k =
      (-1) ^ k * Real.Gamma (β + 1) / (Real.Gamma (β - (k : ℝ) + 1) * (k.factorial : ℝ)) := by
  rw [grunwaldWeight_eq_grunwaldCoeffGamma h, NumericalAnalysis.grunwaldCoeffGamma_def,
    Real.Gamma_nat_eq_factorial]
  ring

/-- Unconditional Euler Gamma representation of $g_k^{(\beta)}$ for non-integer orders
$0 < \beta < 1$. -/
theorem grunwaldWeight_eq_gamma_of_mem_Ioo {β : ℝ} (hβ : β ∈ Ioo 0 1) (k : ℕ) :
    grunwaldWeight β k =
      (-1) ^ k * Real.Gamma (β + 1) / (Real.Gamma (β - (k : ℝ) + 1) * (k.factorial : ℝ)) := by
  rw [grunwaldWeight_def, NumericalAnalysis.grunwaldCoeff_eq_grunwaldCoeffGamma_of_mem_Ioo hβ k,
    NumericalAnalysis.grunwaldCoeffGamma_def, Real.Gamma_nat_eq_factorial]
  ring

/-- At $\beta = 0$, $g_{k+1}^{(0)} = 0$ for all $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem grunwaldWeight_zero_order_succ (k : ℕ) : grunwaldWeight 0 (k + 1) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [grunwaldWeight_succ, ih, mul_zero]

/-- At $\beta = 1$, $g_{k+2}^{(1)} = 0$ for all $k \in \mathbb{N}$ (while $g_0^{(1)} = 1$ and
$g_1^{(1)} = -1$). -/
@[simp, grind =]
theorem grunwaldWeight_one_order_add_two (k : ℕ) : grunwaldWeight 1 (k + 2) = 0 := by
  induction k with
  | zero => norm_num [grunwaldWeight_two]
  | succ k ih => rw [grunwaldWeight_succ 1 (k + 2), ih, mul_zero]

private lemma tendsto_one_sub_inv_add_two :
    Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0

private lemma sum_range_abs_grunwaldWeight_le_two {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, |grunwaldWeight β k| ≤ 2 := by
  rcases N with _ | N
  · simp
  rcases eq_or_lt_of_le hβ₀ with rfl | hβ_pos
  · rw [Finset.sum_range_succ', grunwaldWeight_zero, abs_one,
      Finset.sum_eq_zero fun k _ ↦ by simp]
    norm_num
  rcases eq_or_lt_of_le hβ₁ with rfl | hβ_lt
  · rcases N with _ | N
    · simp
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [grunwaldWeight_one_order_add_two, abs_zero, Finset.sum_const_zero, zero_add,
        grunwaldWeight_one, abs_neg, abs_one, grunwaldWeight_zero]
      norm_num
  · rw [Finset.sum_range_succ', grunwaldWeight_zero, abs_one]
    suffices htail : ∑ k ∈ Finset.range N, |grunwaldWeight β (k + 1)| ≤ 1 by linarith
    let x : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
    have hx_pos : ∀ m : ℕ, 0 < x m := fun m ↦ by
      dsimp [x]
      have : 1 / ((m : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have hx_lt : ∀ m : ℕ, |x m| < 1 := fun m ↦ by
      rw [abs_of_pos (hx_pos m)]; dsimp [x]
      linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]
    have hsum_m : ∀ m : ℕ,
        ∑ k ∈ Finset.range N, |grunwaldWeight β (k + 1)| * (x m) ^ (k + 1) ≤ 1 := by
      intro m
      have hg := NumericalAnalysis.hasSum_grunwaldCoeff_real β (hx_lt m)
      have hshift : HasSum (fun k : ℕ ↦ grunwaldWeight β (k + 1) * (x m) ^ (k + 1))
          ((1 - x m) ^ β - 1) := by
        have h0 : HasSum (fun j : ℕ ↦ grunwaldWeight β j * (x m) ^ j) ((1 - x m) ^ β) := by
          simpa [grunwaldWeight_def] using hg
        simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr h0
      have hneg : HasSum (fun k : ℕ ↦ |grunwaldWeight β (k + 1)| * (x m) ^ (k + 1))
          (1 - (1 - x m) ^ β) := by
        convert hshift.neg using 2 with k
        · rw [abs_of_neg (grunwaldWeight_neg_of_pos hβ_pos hβ_lt (Nat.succ_pos k))]; ring
        · ring
      have hle1 : ∑ k ∈ Finset.range N, |grunwaldWeight β (k + 1)| * (x m) ^ (k + 1) ≤
          1 - (1 - x m) ^ β :=
        sum_le_hasSum (Finset.range N)
          (fun k _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg (hx_pos m).le _)) hneg
      have h1x_nn : 0 ≤ (1 - x m) ^ β := by
        refine Real.rpow_nonneg ?_ β
        dsimp [x]
        linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]
      linarith
    let S : ℝ → ℝ := fun z ↦ ∑ k ∈ Finset.range N, |grunwaldWeight β (k + 1)| * z ^ (k + 1)
    have hS_cont : Continuous S := by dsimp [S]; fun_prop
    have hlim : Tendsto (fun m : ℕ ↦ S (x m)) atTop (𝓝 (S 1)) :=
      hS_cont.continuousAt.tendsto.comp tendsto_one_sub_inv_add_two
    have hS1 : S 1 = ∑ k ∈ Finset.range N, |grunwaldWeight β (k + 1)| := by simp [S]
    rw [← hS1]
    exact le_of_tendsto_of_tendsto' hlim tendsto_const_nhds hsum_m

/-- Absolute $\ell^1(\mathbb{N})$ summability of the Grünwald weights $g_k^{(\beta)}$ for all
$0 \le \beta \le 1$. -/
theorem summable_abs_grunwaldWeight {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    Summable (fun k : ℕ ↦ |grunwaldWeight β k|) :=
  summable_of_sum_range_le (fun _ ↦ abs_nonneg _) (sum_range_abs_grunwaldWeight_le_two hβ₀ hβ₁)

/-- Explicit $\ell^1$ norm bound $\sum_{k=0}^\infty |g_k^{(\beta)}| \le 2$ for $0 \le \beta \le 1$.
-/
theorem tsum_abs_grunwaldWeight_le_two {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    (∑' k : ℕ, |grunwaldWeight β k|) ≤ 2 :=
  (summable_abs_grunwaldWeight hβ₀ hβ₁).tsum_le_of_sum_range_le
    (sum_range_abs_grunwaldWeight_le_two hβ₀ hβ₁)

/-- Absolute summability of the Grünwald generating series $\sum_{k=0}^\infty g_k^{(\beta)} \xi^k$
on the closed unit disk $\|\xi\| \le 1$ for $0 \le \beta \le 1$. -/
theorem summable_grunwaldWeight_closedDisk {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) :
    Summable (fun k : ℕ ↦ (grunwaldWeight β k : ℂ) * ξ ^ k) := by
  refine Summable.of_norm_bounded (summable_abs_grunwaldWeight hβ₀ hβ₁) fun k ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg ξ) hξ)

/-- Generating series identity $\sum_{k=0}^\infty g_k^{(\beta)} \xi^k = (1 - \xi)^\beta$ valid on
the entire closed unit disk $\|\xi\| \le 1$ for $0 < \beta \le 1$. -/
theorem hasSum_grunwaldWeight_closedDisk {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) :
    HasSum (fun k : ℕ ↦ (grunwaldWeight β k : ℂ) * ξ ^ k) ((1 - ξ) ^ (β : ℂ)) := by
  rw [(summable_grunwaldWeight_closedDisk hβ₀.le hβ₁ hξ).hasSum_iff]
  let r : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
  have hr_pos : ∀ m : ℕ, 0 < r m := fun m ↦ by
    dsimp [r]
    have : 1 / ((m : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hr_lt : ∀ m : ℕ, r m < 1 := fun m ↦ by
    dsimp [r]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]
  have hrC_tendsto : Tendsto (fun m : ℕ ↦ (r m : ℂ)) atTop (𝓝 1) := by
    simpa only [Complex.ofReal_one, Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_sub_inv_add_two
  let F : ℕ → ℕ → ℂ := fun m k ↦ (grunwaldWeight β k : ℂ) * ((r m : ℂ) * ξ) ^ k
  have hF_eval : ∀ m : ℕ, (∑' k : ℕ, F m k) = (1 - (r m : ℂ) * ξ) ^ (β : ℂ) := fun m ↦ by
    have hnorm : ‖(r m : ℂ) * ξ‖ < 1 := by
      rw [norm_mul, Complex.norm_of_nonneg (hr_pos m).le]
      exact (mul_le_of_le_one_right (hr_pos m).le hξ).trans_lt (hr_lt m)
    exact (NumericalAnalysis.hasSum_grunwaldCoeff β hnorm).tsum_eq
  have hF_lhs : Tendsto (fun m : ℕ ↦ ∑' k : ℕ, F m k) atTop
      (𝓝 (∑' k : ℕ, (grunwaldWeight β k : ℂ) * ξ ^ k)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_abs_grunwaldWeight hβ₀.le hβ₁)
      (fun k ↦ ?_) (Eventually.of_forall fun m k ↦ ?_)
    · have hmul : Tendsto (fun m : ℕ ↦ (r m : ℂ) * ξ) atTop (𝓝 (1 * ξ)) :=
        hrC_tendsto.mul tendsto_const_nhds
      rw [one_mul] at hmul
      exact (hmul.pow k).const_mul _
    · dsimp [F]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul,
        Complex.norm_of_nonneg (hr_pos m).le]
      have hle1 : r m * ‖ξ‖ ≤ 1 := (mul_le_of_le_one_right (hr_pos m).le hξ).trans (hr_lt m).le
      exact mul_le_of_le_one_right (abs_nonneg _)
        (pow_le_one₀ (mul_nonneg (hr_pos m).le (norm_nonneg ξ)) hle1)
  have hF_rhs : Tendsto (fun m : ℕ ↦ (1 - (r m : ℂ) * ξ) ^ (β : ℂ)) atTop
      (𝓝 ((1 - ξ) ^ (β : ℂ))) := by
    have hre : 0 ≤ (1 - ξ).re := by
      rw [Complex.sub_re, Complex.one_re, sub_nonneg]
      exact (Complex.re_le_norm ξ).trans hξ
    have hc : ContinuousAt (fun w : ℂ ↦ w ^ (β : ℂ)) (1 - ξ) :=
      Complex.continuousAt_cpow_const_of_re_pos (Or.inl hre) (by simpa using hβ₀)
    have harg : Tendsto (fun m : ℕ ↦ 1 - (r m : ℂ) * ξ) atTop (𝓝 (1 - ξ)) := by
      simpa only [one_mul] using
        (tendsto_const_nhds (x := (1 : ℂ))).sub (hrC_tendsto.mul tendsto_const_nhds)
    exact hc.tendsto.comp harg
  simp_rw [hF_eval] at hF_lhs
  exact tendsto_nhds_unique hF_lhs hF_rhs

/-- Zero-sum property $\sum_{k=0}^\infty g_k^{(\beta)} = 0$ for $0 < \beta \le 1$. -/
theorem hasSum_grunwaldWeight_eq_zero {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    HasSum (grunwaldWeight β) 0 := by
  have h := hasSum_grunwaldWeight_closedDisk hβ₀ hβ₁ (ξ := 1) (by simp)
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ₀.ne'
  simp only [one_pow, mul_one, sub_self, Complex.zero_cpow hβC] at h
  exact Complex.hasSum_ofReal.mp h

/-- For $0 < \beta \le 1$, $\sum_{k=0}^\infty g_k^{(\beta)} = 0$. -/
theorem tsum_grunwaldWeight_eq_zero {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    (∑' k : ℕ, grunwaldWeight β k) = 0 :=
  (hasSum_grunwaldWeight_eq_zero hβ₀ hβ₁).tsum_eq

/-- Grünwald approximation (GA) $\delta_h^\beta y(t) = h^{-\beta} \sum_{k=0}^\infty g_k^{(\beta)}
y(t - k h)$ for step size $h$. -/
noncomputable def grunwaldApprox (β h : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  h ^ (-β) * ∑' k : ℕ, grunwaldWeight β k * y (t - (k : ℝ) * h)

lemma grunwaldApprox_def (β h : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    grunwaldApprox β h y t =
      h ^ (-β) * ∑' k : ℕ, grunwaldWeight β k * y (t - (k : ℝ) * h) := by rfl

/-- Shifted Grünwald approximation (SGA)
$\delta_{h, r}^\beta y(t) = h^{-\beta} \sum_{k=0}^\infty g_k^{(\beta)} y(t - (k - r) h)$ with real
shift parameter $r$. -/
noncomputable def shiftedGrunwaldApprox (β h r : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  h ^ (-β) * ∑' k : ℕ, grunwaldWeight β k * y (t - ((k : ℝ) - r) * h)

lemma shiftedGrunwaldApprox_def (β h r : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    shiftedGrunwaldApprox β h r y t =
      h ^ (-β) * ∑' k : ℕ, grunwaldWeight β k * y (t - ((k : ℝ) - r) * h) := by rfl

@[simp, grind =]
theorem shiftedGrunwaldApprox_zero (β h : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    shiftedGrunwaldApprox β h 0 y t = grunwaldApprox β h y t := by
  simp [shiftedGrunwaldApprox_def, grunwaldApprox_def]

end GrunwaldWeights

/-! ### 3. FIVP Reduction to Origin, Volterra Equivalence, and Lipschitz Uniqueness -/

section FIVPAndVolterra

/-- Initial-condition Taylor polynomial $T_{m-1}(t) = \sum_{k=0}^{m-1} \frac{t^k}{k!} y_0^{(k)}$
associated with $m$ initial derivative values `y₀ : ℕ → ℝ`. -/
noncomputable def taylorInitialPoly (m : ℕ) (y₀ : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, (t ^ k / (k.factorial : ℝ)) * y₀ k

lemma taylorInitialPoly_def (m : ℕ) (y₀ : ℕ → ℝ) (t : ℝ) :
    taylorInitialPoly m y₀ t = ∑ k ∈ Finset.range m, (t ^ k / (k.factorial : ℝ)) * y₀ k := by rfl

@[simp, grind =]
theorem taylorInitialPoly_zero (y₀ : ℕ → ℝ) (t : ℝ) : taylorInitialPoly 0 y₀ t = 0 := by
  simp [taylorInitialPoly_def]

@[simp, grind =]
theorem taylorInitialPoly_one (y₀ : ℕ → ℝ) (t : ℝ) : taylorInitialPoly 1 y₀ t = y₀ 0 := by
  simp [taylorInitialPoly_def]

@[simp, grind =]
theorem taylorInitialPoly_succ_eval_zero (m : ℕ) (y₀ : ℕ → ℝ) :
    taylorInitialPoly (m + 1) y₀ 0 = y₀ 0 := by
  rw [taylorInitialPoly_def, Finset.sum_range_succ']; simp

theorem contDiff_taylorInitialPoly (m : ℕ) (y₀ : ℕ → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (taylorInitialPoly m y₀) :=
  ContDiff.sum fun k _ ↦ ((contDiff_id.pow k).div_const _).mul contDiff_const

private lemma hasDerivAt_taylorInitialPoly_succ (m : ℕ) (y₀ : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (taylorInitialPoly (m + 1) y₀)
      (taylorInitialPoly m (fun j ↦ y₀ (j + 1)) t) t := by
  have hfun : taylorInitialPoly (m + 1) y₀ =
      fun s ↦ (∑ j ∈ Finset.range m,
        (s ^ (j + 1) / ((j + 1).factorial : ℝ)) * y₀ (j + 1)) + y₀ 0 := by
    ext s; rw [taylorInitialPoly_def, Finset.sum_range_succ']; simp
  rw [hfun, taylorInitialPoly_def]
  have hsum : HasDerivAt
      (fun s ↦ ∑ j ∈ Finset.range m, (s ^ (j + 1) / ((j + 1).factorial : ℝ)) * y₀ (j + 1))
      (∑ j ∈ Finset.range m, (t ^ j / (j.factorial : ℝ)) * y₀ (j + 1)) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * t ^ j) t := by
      simpa using hasDerivAt_pow (j + 1) t
    refine ((hd.div_const ((j + 1).factorial : ℝ)).mul_const (y₀ (j + 1))).congr_deriv ?_
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    rw [Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _ _ hj1]
  exact hsum.add_const (y₀ 0)

private lemma iteratedDeriv_taylorInitialPoly (j m : ℕ) (y₀ : ℕ → ℝ) :
    iteratedDeriv j (taylorInitialPoly m y₀) =
      taylorInitialPoly (m - j) (fun i ↦ y₀ (i + j)) := by
  induction j with
  | zero => ext t; simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    ext t
    rcases Nat.eq_zero_or_pos (m - j) with h0 | hpos
    · have hsub : m - (j + 1) = 0 := by omega
      rw [h0, hsub, show taylorInitialPoly 0 (fun i ↦ y₀ (i + j)) = fun _ ↦ 0 from
        funext (taylorInitialPoly_zero _), deriv_const, taylorInitialPoly_zero]
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hsub : m - (j + 1) = n := by omega
      rw [hn, hsub, (hasDerivAt_taylorInitialPoly_succ n (fun i ↦ y₀ (i + j)) t).deriv]
      simp only [taylorInitialPoly_def, Nat.add_assoc, Nat.add_comm 1 j]

/-- The $m$-th derivative of `taylorInitialPoly m y₀` vanishes identically. -/
theorem iteratedDeriv_taylorInitialPoly_self (m : ℕ) (y₀ : ℕ → ℝ) (t : ℝ) :
    iteratedDeriv m (taylorInitialPoly m y₀) t = 0 := by
  rw [iteratedDeriv_taylorInitialPoly, Nat.sub_self, taylorInitialPoly_zero]

/-- For $k < m$, the $k$-th derivative of `taylorInitialPoly m y₀` at $0$ recovers `y₀ k`. -/
theorem iteratedDeriv_taylorInitialPoly_eval_zero {m k : ℕ} (hk : k < m) (y₀ : ℕ → ℝ) :
    iteratedDeriv k (taylorInitialPoly m y₀) 0 = y₀ k := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hk).ne'
  rw [iteratedDeriv_taylorInitialPoly, hn, taylorInitialPoly_succ_eval_zero, zero_add]

/-- Predicate stating that `y : ℝ → ℝ` solves the scalar-initial-value Caputo FIVP of order
$0 < \beta \le 1$ on $[t_0, T]$: ${}^C_{t_0} D_t^\beta y(t) = f(t, y(t))$ for $t \in (t_0, T]$
and $y(t_0) = y_0$. -/
def SolvesCaputoFIVP (β t₀ T : ℝ) (f : ℝ → ℝ → ℝ) (y₀ : ℝ) (y : ℝ → ℝ) : Prop :=
  (∀ t ∈ Ioc t₀ T, caputoDerivAt β t₀ y t = f t (y t)) ∧ y t₀ = y₀

lemma solvesCaputoFIVP_def (β t₀ T : ℝ) (f : ℝ → ℝ → ℝ) (y₀ : ℝ) (y : ℝ → ℝ) :
    SolvesCaputoFIVP β t₀ T f y₀ y ↔
      (∀ t ∈ Ioc t₀ T, caputoDerivAt β t₀ y t = f t (y t)) ∧ y t₀ = y₀ := by rfl

/-- Predicate stating that `yBar : ℝ → ℝ` solves the general higher-order Caputo FIVP on
$[t_0, T]$ with ceiling $m = \lceil \beta \rceil$:
${}^C_{t_0} D_t^\beta \bar{y}(t) = \bar{f}(t, \bar{y}(t))$ for $t \in (t_0, T]$ and
$\bar{y}^{(k)}(t_0) = y_0^{(k)}$ for $0 \le k < \lceil \beta \rceil$. -/
def SolvesGeneralCaputoFIVP (β t₀ T : ℝ) (fBar : ℝ → ℝ → ℝ) (y₀ : ℕ → ℝ)
    (yBar : ℝ → ℝ) : Prop :=
  (∀ t ∈ Ioc t₀ T, caputoDerivAt β t₀ yBar t = fBar t (yBar t)) ∧
    ∀ k < ⌈β⌉₊, iteratedDeriv k yBar t₀ = y₀ k

lemma solvesGeneralCaputoFIVP_def (β t₀ T : ℝ) (fBar : ℝ → ℝ → ℝ) (y₀ : ℕ → ℝ)
    (yBar : ℝ → ℝ) :
    SolvesGeneralCaputoFIVP β t₀ T fBar y₀ yBar ↔
      (∀ t ∈ Ioc t₀ T, caputoDerivAt β t₀ yBar t = fBar t (yBar t)) ∧
        ∀ k < ⌈β⌉₊, iteratedDeriv k yBar t₀ = y₀ k := by rfl

/-- For $0 < \beta \le 1$, `SolvesGeneralCaputoFIVP` reduces to `SolvesCaputoFIVP` with initial
value `y₀ 0`. -/
theorem solvesGeneralCaputoFIVP_iff_solvesCaputoFIVP {β t₀ T : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (fBar : ℝ → ℝ → ℝ) (y₀ : ℕ → ℝ) (yBar : ℝ → ℝ) :
    SolvesGeneralCaputoFIVP β t₀ T fBar y₀ yBar ↔
      SolvesCaputoFIVP β t₀ T fBar (y₀ 0) yBar := by
  rw [solvesGeneralCaputoFIVP_def, solvesCaputoFIVP_def, ceil_eq_one_of_mem_Ioc hβ₀ hβ₁]
  refine and_congr_right' ⟨fun h ↦ by simpa using h 0 Nat.zero_lt_one, fun h k hk ↦ ?_⟩
  obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
  simpa using h

/-- Predicate stating that `y : ℝ → ℝ` solves the homogeneous origin Riemann–Liouville FIVP on
$[0, T]$: ${}^{RL}_0 D_t^\beta y(t) = f(t, y(t))$ for $t \in (0, T]$ and $y^{(k)}(0) = 0$ for
$0 \le k < \lceil \beta \rceil$. -/
def SolvesHomogOriginRLFIVP (β T : ℝ) (f : ℝ → ℝ → ℝ) (y : ℝ → ℝ) : Prop :=
  (∀ t ∈ Ioc 0 T, rlDeriv β 0 y t = f t (y t)) ∧ ∀ k < ⌈β⌉₊, iteratedDeriv k y 0 = 0

lemma solvesHomogOriginRLFIVP_def (β T : ℝ) (f : ℝ → ℝ → ℝ) (y : ℝ → ℝ) :
    SolvesHomogOriginRLFIVP β T f y ↔
      (∀ t ∈ Ioc 0 T, rlDeriv β 0 y t = f t (y t)) ∧ ∀ k < ⌈β⌉₊, iteratedDeriv k y 0 = 0 :=
  by rfl

/-- Equivalence between the general Caputo FIVP on $[t_0, T]$ and the homogeneous origin
Riemann–Liouville FIVP on $[0, T - t_0]$ under the Taylor-polynomial shift
$\bar{y}(t) = y(t - t_0) + T_{m-1}(t - t_0)$ with $m = \lceil \beta \rceil$ and
$f(t, u) = \bar{f}(t + t_0, u + T_{m-1}(t))$. -/
theorem solvesGeneralCaputoFIVP_iff_solvesHomogOriginRLFIVP {β t₀ T : ℝ}
    (hβ : 0 < β) (fBar : ℝ → ℝ → ℝ) (y₀ : ℕ → ℝ) {y : ℝ → ℝ} (hy : ContDiff ℝ ⌈β⌉₊ y) :
    SolvesGeneralCaputoFIVP β t₀ T fBar y₀
        (fun t ↦ y (t - t₀) + taylorInitialPoly ⌈β⌉₊ y₀ (t - t₀)) ↔
      SolvesHomogOriginRLFIVP β (T - t₀)
        (fun t u ↦ fBar (t + t₀) (u + taylorInitialPoly ⌈β⌉₊ y₀ t)) y := by
  let P : ℝ → ℝ := fun t ↦ taylorInitialPoly ⌈β⌉₊ y₀ (t - t₀)
  let yShift : ℝ → ℝ := fun t ↦ y (t - t₀)
  have hyShift : ContDiff ℝ ⌈β⌉₊ yShift := hy.comp (contDiff_id.sub contDiff_const)
  have hP : ContDiff ℝ ⌈β⌉₊ P :=
    contDiff_taylorInitialPoly ⌈β⌉₊ y₀ |>.comp (contDiff_id.sub contDiff_const)
  have hder_sum : ∀ k ≤ ⌈β⌉₊, ∀ t : ℝ,
      iteratedDeriv k (fun s ↦ yShift s + P s) t =
        iteratedDeriv k y (t - t₀) + iteratedDeriv k (taylorInitialPoly ⌈β⌉₊ y₀) (t - t₀) := by
    intro k hk t
    have h1 : ContDiffAt ℝ k yShift t := hyShift.contDiffAt.of_le (by exact_mod_cast hk)
    have h2 : ContDiffAt ℝ k P t := hP.contDiffAt.of_le (by exact_mod_cast hk)
    rw [show (fun s ↦ yShift s + P s) = yShift + P from rfl, iteratedDeriv_add h1 h2,
      show yShift = fun s ↦ y (s - t₀) from rfl, iteratedDeriv_comp_sub_const,
      show P = fun s ↦ taylorInitialPoly ⌈β⌉₊ y₀ (s - t₀) from rfl,
      iteratedDeriv_comp_sub_const]
  have hcap_eq : ∀ t : ℝ,
      caputoDerivAt β t₀ (fun s ↦ yShift s + P s) t = caputoDerivAt β 0 y (t - t₀) := by
    intro t
    rw [caputoDerivAt_def]
    have htop : iteratedDeriv ⌈β⌉₊ (fun s ↦ yShift s + P s) =
        fun s ↦ iteratedDeriv ⌈β⌉₊ y (s - t₀) := by
      ext s; rw [hder_sum ⌈β⌉₊ le_rfl s, iteratedDeriv_taylorInitialPoly_self, add_zero]
    rw [htop]
    simpa [caputoDerivAt_def, zero_add, sub_add_cancel] using
      rlIntegral_comp_sub_right ((⌈β⌉₊ : ℝ) - β) 0 t₀ (iteratedDeriv ⌈β⌉₊ y) (t - t₀)
  have hinit_iff :
      (∀ k < ⌈β⌉₊, iteratedDeriv k (fun s ↦ yShift s + P s) t₀ = y₀ k) ↔
        ∀ k < ⌈β⌉₊, iteratedDeriv k y 0 = 0 := by
    refine forall₂_congr fun k hk ↦ ?_
    rw [hder_sum k hk.le t₀, sub_self, iteratedDeriv_taylorInitialPoly_eval_zero hk]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [solvesGeneralCaputoFIVP_def, solvesHomogOriginRLFIVP_def]
  constructor
  · rintro ⟨hfde, hinit⟩
    have hinit0 := hinit_iff.mp hinit
    refine ⟨fun s hs ↦ ?_, hinit0⟩
    have ht : s + t₀ ∈ Ioc t₀ T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hcap := hfde (s + t₀) ht
    rw [hcap_eq (s + t₀), add_sub_cancel_right] at hcap
    rw [rlDeriv_eq_caputoDerivAt_of_iteratedDeriv_eq_zero hβ hs.1 hy hinit0, hcap]
  · rintro ⟨hfde, hinit0⟩
    refine ⟨fun t ht ↦ ?_, hinit_iff.mpr hinit0⟩
    have hs : t - t₀ ∈ Ioc 0 (T - t₀) := ⟨sub_pos.mpr ht.1, sub_le_sub_right ht.2 t₀⟩
    rw [hcap_eq t, ← rlDeriv_eq_caputoDerivAt_of_iteratedDeriv_eq_zero hβ hs.1 hy hinit0,
      hfde (t - t₀) hs, sub_add_cancel]

/-- Specialization of the Taylor-shift FIVP equivalence to $0 < \beta \le 1$, where
$T_0(t) = y_0$ and $f(t, u) = \bar{f}(t + t_0, u + y_0)$. -/
theorem solvesCaputoFIVP_iff_solvesHomogOriginRLFIVP {β t₀ T : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (fBar : ℝ → ℝ → ℝ) (y₀ : ℝ) {y : ℝ → ℝ}
    (hy : ContDiff ℝ 1 y) :
    SolvesCaputoFIVP β t₀ T fBar y₀ (fun t ↦ y (t - t₀) + y₀) ↔
      SolvesHomogOriginRLFIVP β (T - t₀) (fun t u ↦ fBar (t + t₀) (u + y₀)) y := by
  have hceil : ⌈β⌉₊ = 1 := ceil_eq_one_of_mem_Ioc hβ₀ hβ₁
  have hy' : ContDiff ℝ ⌈β⌉₊ y := by rwa [hceil]
  have hgen := solvesGeneralCaputoFIVP_iff_solvesHomogOriginRLFIVP
    (t₀ := t₀) (T := T) hβ₀ fBar (fun _ ↦ y₀) hy'
  rw [solvesGeneralCaputoFIVP_iff_solvesCaputoFIVP hβ₀ hβ₁] at hgen
  simpa [hceil, taylorInitialPoly_one] using hgen

/-- Equivalence between the homogeneous origin Riemann–Liouville FIVP of order $0 < \beta \le 1$
on $[0, T]$ ($T > 0$) and the second-kind Volterra integral equation
$y(t) = \frac{1}{\Gamma(\beta)} \int_0^t (t - \eta)^{\beta - 1} f(\eta, y(\eta))\,\mathrm{d}\eta$
for $y \in C^1(\mathbb{R})$ and continuous $f$. -/
theorem solvesHomogOriginRLFIVP_iff_volterra {β T : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (hT : 0 < T) {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {y : ℝ → ℝ} (hy : ContDiff ℝ 1 y) :
    SolvesHomogOriginRLFIVP β T f y ↔
      (y 0 = 0 ∧ ∀ t ∈ Icc 0 T, y t = rlIntegral β 0 (fun η ↦ f η (y η)) t) := by
  let g : ℝ → ℝ := fun η ↦ f η (y η)
  have hg_cont : Continuous g := hf.comp (continuous_id.prodMk hy.continuous)
  have hceil : ⌈β⌉₊ = 1 := ceil_eq_one_of_mem_Ioc hβ₀ hβ₁
  have hy_ceil : ContDiff ℝ ⌈β⌉₊ y := by rwa [hceil]
  constructor
  · rintro ⟨hfde, hinit⟩
    have hy0 : y 0 = 0 := by simpa using hinit 0 (by omega)
    refine ⟨hy0, fun t ht ↦ ?_⟩
    have hcap_on : ∀ η ∈ Ioc 0 T, caputoDerivAt β 0 y η = g η := fun η hη ↦ by
      rw [← rlDeriv_eq_caputoDerivAt_of_iteratedDeriv_eq_zero hβ₀ hη.1 hy_ceil hinit]
      exact hfde η hη
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hy0, rlIntegral_same hβ₀]
    · rcases eq_or_lt_of_le hβ₁ with rfl | hβ_lt
      · rw [rlIntegral_one]
        have hcongr : ∫ η in Ioo 0 t, g η = ∫ η in Ioo 0 t, deriv y η :=
          setIntegral_congr_fun measurableSet_Ioo fun η hη ↦ by
            simpa using (hcap_on η ⟨hη.1, hη.2.le.trans ht.2⟩).symm
        rw [hcongr, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le ht_pos.le,
          intervalIntegral.integral_deriv_of_contDiffOn_Icc hy.contDiffOn ht_pos.le,
          hy0, sub_zero]
      · rw [rlIntegral_of_pos hβ₀]
        have hcongr : MeasureTheory.riemannLiouvilleIntegral β 0 g t =
            MeasureTheory.riemannLiouvilleIntegral β 0 (MeasureTheory.caputoDeriv β 0 y) t :=
          MeasureTheory.riemannLiouvilleIntegral_congr fun η hη ↦ by
            rw [← caputoDerivAt_eq_caputoDeriv hβ₀ hβ_lt,
              hcap_on η ⟨hη.1, hη.2.le.trans ht.2⟩]
        rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_caputoDeriv hβ₀ hβ_lt
          hy.contDiffOn ht, hy0, sub_zero]
  · rintro ⟨hy0, hvie⟩
    have hinit : ∀ k < ⌈β⌉₊, iteratedDeriv k y 0 = 0 := by
      rw [hceil]; intro k hk; obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; simpa using hy0
    refine ⟨?_, hinit⟩
    have hcap_Ioo : ∀ s ∈ Ioo 0 T, caputoDerivAt β 0 y s = g s := by
      intro s hs
      rw [← rlDeriv_eq_caputoDerivAt_of_iteratedDeriv_eq_zero hβ₀ hs.1 hy_ceil hinit]
      rcases eq_or_lt_of_le hβ₁ with rfl | hβ_lt
      · rw [rlDeriv_one]
        have hev : y =ᶠ[𝓝 s] fun u ↦ ∫ η in (0 : ℝ)..u, g η := by
          filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
          rw [hvie u (Ioo_subset_Icc_self hu), rlIntegral_one,
            intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo]
        have hd : HasDerivAt (fun u ↦ ∫ η in (0 : ℝ)..u, g η) (g s) s :=
          intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
            hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
        exact (hd.congr_of_eventuallyEq hev).deriv
      · have heq : EqOn y (MeasureTheory.riemannLiouvilleIntegral β 0 g) (Ioo 0 T) :=
          fun u hu ↦ by rw [hvie u (Ioo_subset_Icc_self hu), rlIntegral_of_pos hβ₀]
        rw [rlDeriv_congr hs heq, rlDeriv_eq_riemannLiouvilleDeriv hβ₀ hβ_lt]
        exact MeasureTheory.riemannLiouvilleDeriv_riemannLiouvilleIntegral hβ₀ hβ_lt
          hg_cont.continuousOn hs
    have hcap_cont : ContinuousOn (caputoDerivAt β 0 y) (Icc 0 T) := by
      have hder_cont : Continuous (deriv y) := hy.continuous_deriv le_rfl
      rcases eq_or_lt_of_le hβ₁ with rfl | hβ_lt
      · rw [show caputoDerivAt 1 0 y = deriv y from funext (caputoDerivAt_one 0 y)]
        exact hder_cont.continuousOn
      · have hfun : caputoDerivAt β 0 y =
            MeasureTheory.riemannLiouvilleIntegral (1 - β) 0 (deriv y) :=
          funext fun s ↦ by
            rw [caputoDerivAt_eq_caputoDeriv hβ₀ hβ_lt, MeasureTheory.caputoDeriv_def]
        rw [hfun]
        exact MeasureTheory.continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hβ_lt) hT.le
          hder_cont.continuousOn
    intro t ht
    rw [rlDeriv_eq_caputoDerivAt_of_iteratedDeriv_eq_zero hβ₀ ht.1 hy_ceil hinit]
    rcases lt_or_eq_of_le ht.2 with ht_lt | ht_eq
    · exact hcap_Ioo t ⟨ht.1, ht_lt⟩
    · rw [ht_eq]
      have hmem_cl : T ∈ closure (Ioo 0 T) := by rw [closure_Ioo hT.ne]; exact ⟨hT.le, le_rfl⟩
      have : (𝓝[Ioo 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
      have ht1 : Tendsto (caputoDerivAt β 0 y) (𝓝[Ioo 0 T] T) (𝓝 (caputoDerivAt β 0 y T)) :=
        (hcap_cont T ⟨hT.le, le_rfl⟩).mono Ioo_subset_Icc_self
      have ht2 : Tendsto g (𝓝[Ioo 0 T] T) (𝓝 (g T)) :=
        hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique (ht1.congr' (eventuallyEq_nhdsWithin_of_eqOn hcap_Ioo)) ht2

/-- Uniqueness on $[t_0, T]$ for $C^1$ solutions of the order-$\beta$ Caputo FIVP
($0 < \beta \le 1$, $t_0 < T$) when the continuous source function $f(t, y)$ satisfies a
Lipschitz condition in its second argument on $[t_0, T]$. -/
theorem solvesCaputoFIVP_unique_on_Icc {β t₀ T y₀ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (hT : t₀ < T) {f : ℝ → ℝ → ℝ} (hf_cont : Continuous (Function.uncurry f))
    (hLip : ∃ L ≥ 0, ∀ t ∈ Icc t₀ T, ∀ u v : ℝ, |f t u - f t v| ≤ L * |u - v|)
    {y₁ y₂ : ℝ → ℝ} (hy₁ : ContDiff ℝ 1 y₁) (hy₂ : ContDiff ℝ 1 y₂)
    (hsol₁ : SolvesCaputoFIVP β t₀ T f y₀ y₁)
    (hsol₂ : SolvesCaputoFIVP β t₀ T f y₀ y₂) :
    EqOn y₁ y₂ (Icc t₀ T) := by
  obtain ⟨L, hL₀, hL⟩ := hLip
  let b : ℝ := T - t₀
  have hb : 0 < b := sub_pos.mpr hT
  let z₁ : ℝ → ℝ := fun s ↦ y₁ (s + t₀) - y₀
  let z₂ : ℝ → ℝ := fun s ↦ y₂ (s + t₀) - y₀
  let f₀ : ℝ → ℝ → ℝ := fun s u ↦ f (s + t₀) (u + y₀)
  have hz₁_cd : ContDiff ℝ 1 z₁ := (hy₁.comp (contDiff_id.add contDiff_const)).sub contDiff_const
  have hz₂_cd : ContDiff ℝ 1 z₂ := (hy₂.comp (contDiff_id.add contDiff_const)).sub contDiff_const
  have hf₀_cont : Continuous (Function.uncurry f₀) :=
    hf_cont.comp ((continuous_fst.add continuous_const).prodMk
      (continuous_snd.add continuous_const))
  have hz₁_sol : SolvesHomogOriginRLFIVP β b f₀ z₁ := by
    rw [← solvesCaputoFIVP_iff_solvesHomogOriginRLFIVP hβ₀ hβ₁ f y₀ hz₁_cd]
    have hfun : (fun t ↦ z₁ (t - t₀) + y₀) = y₁ :=
      funext fun t ↦ by dsimp [z₁]; rw [sub_add_cancel, sub_add_cancel]
    rwa [hfun]
  have hz₂_sol : SolvesHomogOriginRLFIVP β b f₀ z₂ := by
    rw [← solvesCaputoFIVP_iff_solvesHomogOriginRLFIVP hβ₀ hβ₁ f y₀ hz₂_cd]
    have hfun : (fun t ↦ z₂ (t - t₀) + y₀) = y₂ :=
      funext fun t ↦ by dsimp [z₂]; rw [sub_add_cancel, sub_add_cancel]
    rwa [hfun]
  obtain ⟨hz₁0, hz₁_vie⟩ :=
    (solvesHomogOriginRLFIVP_iff_volterra hβ₀ hβ₁ hb hf₀_cont hz₁_cd).mp hz₁_sol
  obtain ⟨hz₂0, hz₂_vie⟩ :=
    (solvesHomogOriginRLFIVP_iff_volterra hβ₀ hβ₁ hb hf₀_cont hz₂_cd).mp hz₂_sol
  let u : ℝ → ℝ := fun s ↦ |z₁ s - z₂ s|
  have hu_cont : Continuous u := (hz₁_cd.continuous.sub hz₂_cd.continuous).abs
  have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ₀
  have hstep : ∀ r ∈ Ioc 0 b,
      u r ≤ 0 + (L / Real.Gamma β) * ∫ s in (0 : ℝ)..r, (r - s) ^ (β - 1) * u s := by
    intro r hr
    have hr_Icc : r ∈ Icc 0 b := Ioc_subset_Icc_self hr
    have hdiff : z₁ r - z₂ r =
        MeasureTheory.riemannLiouvilleIntegral β 0 (fun s ↦ f₀ s (z₁ s) - f₀ s (z₂ s)) r := by
      have hg₁_cont : Continuous (fun s ↦ f₀ s (z₁ s)) :=
        hf₀_cont.comp (continuous_id.prodMk hz₁_cd.continuous)
      have hg₂_cont : Continuous (fun s ↦ f₀ s (z₂ s)) :=
        hf₀_cont.comp (continuous_id.prodMk hz₂_cd.continuous)
      rw [hz₁_vie r hr_Icc, hz₂_vie r hr_Icc, rlIntegral_of_pos hβ₀, rlIntegral_of_pos hβ₀,
        ← MeasureTheory.riemannLiouvilleIntegral_sub
          (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hβ₀ hg₁_cont.continuousOn)
          (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hβ₀ hg₂_cont.continuousOn)]
      rfl
    have hdom : IntegrableOn (fun s : ℝ ↦ (L / Real.Gamma β) * ((r - s) ^ (β - 1) * u s))
        (Ioo 0 r) := by
      have h1 := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hβ₀
        (a := 0) (x := r) hu_cont.continuousOn
      rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at h1
      refine (h1.const_mul L).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
      simp only [smul_eq_mul]; ring
    calc u r = ‖MeasureTheory.riemannLiouvilleIntegral β 0
          (fun s ↦ f₀ s (z₁ s) - f₀ s (z₂ s)) r‖ := by
          dsimp [u]; rw [hdiff]
      _ ≤ ∫ s in Ioo 0 r, (L / Real.Gamma β) * ((r - s) ^ (β - 1) * u s) := by
          rw [MeasureTheory.riemannLiouvilleIntegral_def]
          refine norm_integral_le_of_norm_le hdom ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hrs : 0 < r - s := sub_pos.mpr hs.2
          have hs_t₀ : s + t₀ ∈ Icc t₀ T := ⟨by linarith [hs.1], by linarith [hs.2, hr.2]⟩
          have hlip_s : |f₀ s (z₁ s) - f₀ s (z₂ s)| ≤ L * u s := by
            dsimp [f₀, u]
            simpa [add_sub_add_right_eq_sub] using hL (s + t₀) hs_t₀ (z₁ s + y₀) (z₂ s + y₀)
          rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div,
            abs_of_pos (Real.rpow_pos_of_pos hrs _), abs_of_pos hG]
          calc (r - s) ^ (β - 1) / Real.Gamma β * |f₀ s (z₁ s) - f₀ s (z₂ s)|
              ≤ (r - s) ^ (β - 1) / Real.Gamma β * (L * u s) :=
                mul_le_mul_of_nonneg_left hlip_s (by positivity)
            _ = (L / Real.Gamma β) * ((r - s) ^ (β - 1) * u s) := by ring
      _ = 0 + (L / Real.Gamma β) * ∫ s in (0 : ℝ)..r, (r - s) ^ (β - 1) * u s := by
          rw [zero_add, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hr.1.le]
  intro t ht
  let r : ℝ := t - t₀
  have hr : r ∈ Icc 0 b := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 t₀⟩
  have hgron := MeasureTheory.fractional_gronwall_Icc_of_intervalIntegrable
    (a := fun _ ↦ 0) (u := u) (g := fun _ ↦ L / Real.Gamma β)
    hβ₀ (fun _ _ ↦ le_rfl) (fun _ _ ↦ abs_nonneg _)
    intervalIntegrable_const (hu_cont.intervalIntegrable 0 b)
    (fun _ _ ↦ div_nonneg hL₀ hG.le) monotoneOn_const
    (by simp [u, hz₁0, hz₂0]) hstep hr (fun _ _ ↦ by simp)
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at hgron
  have hu0 : u r = 0 := le_antisymm hgron (abs_nonneg _)
  have hz_eq : z₁ r = z₂ r := sub_eq_zero.mp (abs_eq_zero.mp hu0)
  dsimp [z₁, z₂, r] at hz_eq
  rw [sub_add_cancel] at hz_eq
  linarith

/-- Non-vacuity witness for `SolvesHomogOriginRLFIVP` across all $0 < \beta \le 1$, $\gamma > 1$,
and $T > 0$: the $C^1(\mathbb{R})$ function $y(\tau) = \tau_+^\gamma$ solves the homogeneous
origin Riemann–Liouville FIVP with source
$\frac{\Gamma(\gamma + 1)}{\Gamma(\gamma - \beta + 1)} t^{\gamma - \beta}$. -/
theorem solvesHomogOriginRLFIVP_posRpow {β γ T : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (hγ : 1 < γ) :
    SolvesHomogOriginRLFIVP β T
      (fun t _ ↦ Real.Gamma (γ + 1) / Real.Gamma (γ - β + 1) * t ^ (γ - β))
      (fun τ ↦ if 0 ≤ τ then τ ^ γ else 0) := by
  rw [solvesHomogOriginRLFIVP_def, ceil_eq_one_of_mem_Ioc hβ₀ hβ₁]
  refine ⟨fun t ht ↦ rlDeriv_posRpow_zero hβ₀ hβ₁ (zero_lt_one.trans hγ) ht.1, fun k hk ↦ ?_⟩
  obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
  simp [Real.zero_rpow (zero_lt_one.trans hγ).ne']

end FIVPAndVolterra

/-! ### 4. Shared FLMM & NFLMM2 Weights and Generating Functions -/

section FLMMAndNFLMM2

/-- General Grünwald-type fractional linear multistep difference operator
$\Omega_h^\beta y(t) = h^{-\beta} \sum_{k=0}^\infty w_k y(t - k h)$ associated with a weight
sequence `w : ℕ → ℝ`. -/
noncomputable def flmmDiffOp (β h : ℝ) (w : ℕ → ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  h ^ (-β) * ∑' k : ℕ, w k * y (t - (k : ℝ) * h)

lemma flmmDiffOp_def (β h : ℝ) (w : ℕ → ℝ) (y : ℝ → ℝ) (t : ℝ) :
    flmmDiffOp β h w y t = h ^ (-β) * ∑' k : ℕ, w k * y (t - (k : ℝ) * h) := by rfl

@[simp, grind =]
theorem flmmDiffOp_grunwaldWeight (β h : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    flmmDiffOp β h (grunwaldWeight β) y t = grunwaldApprox β h y t := by rfl

/-- Causal finite-sum truncation of `flmmDiffOp`: if $y(\tau) = 0$ for all $\tau < t_0$,
$t_0 \le t$, and $h > 0$, then the infinite series in `flmmDiffOp` truncates to
$0 \le k \le \lfloor (t - t_0) / h \rfloor$ (where $\lfloor (t - t_0) / h \rfloor \ge 0$). -/
theorem flmmDiffOp_eq_sum_of_support {β h t₀ t : ℝ} (w : ℕ → ℝ) {y : ℝ → ℝ}
    (hy : ∀ τ < t₀, y τ = 0) (ht : t₀ ≤ t) (hh : 0 < h) :
    flmmDiffOp β h w y t =
      h ^ (-β) * ∑ k ∈ Finset.range (⌊(t - t₀) / h⌋₊ + 1), w k * y (t - (k : ℝ) * h) := by
  have hnn : 0 ≤ (t - t₀) / h := div_nonneg (sub_nonneg.mpr ht) hh.le
  rw [flmmDiffOp_def]
  congr 1
  refine tsum_eq_sum fun k hk ↦ ?_
  have hk_ge : ⌊(t - t₀) / h⌋₊ + 1 ≤ k := by simpa using hk
  have hle_int : ⌊(t - t₀) / h⌋ + 1 ≤ (k : ℤ) := by
    rw [← Int.natCast_floor_eq_floor hnn]
    exact_mod_cast hk_ge
  have hdiv_lt : (t - t₀) / h < (k : ℝ) :=
    (Int.lt_floor_add_one ((t - t₀) / h)).trans_le (by exact_mod_cast hle_int)
  have hmul_lt : t - t₀ < (k : ℝ) * h := (div_lt_iff₀ hh).mp hdiv_lt
  rw [hy _ (by linarith), mul_zero]

/-- Causal finite-sum truncation of the Grünwald approximation `grunwaldApprox` for functions
vanishing below $t_0$ when $t_0 \le t$ and $h > 0$. -/
theorem grunwaldApprox_eq_sum_of_support {β h t₀ t : ℝ} {y : ℝ → ℝ}
    (hy : ∀ τ < t₀, y τ = 0) (ht : t₀ ≤ t) (hh : 0 < h) :
    grunwaldApprox β h y t =
      h ^ (-β) * ∑ k ∈ Finset.range (⌊(t - t₀) / h⌋₊ + 1),
        grunwaldWeight β k * y (t - (k : ℝ) * h) :=
  flmmDiffOp_eq_sum_of_support (grunwaldWeight β) hy ht hh

/-- Grid-point specialization of causal truncation at $t_n = t_0 + n h$. -/
theorem flmmDiffOp_grid_eq_sum {β h t₀ : ℝ} (w : ℕ → ℝ) {y : ℝ → ℝ}
    (hy : ∀ τ < t₀, y τ = 0) (hh : 0 < h) (n : ℕ) :
    flmmDiffOp β h w y (t₀ + (n : ℝ) * h) =
      h ^ (-β) * ∑ k ∈ Finset.range (n + 1), w k * y (t₀ + ((n : ℝ) - (k : ℝ)) * h) := by
  have ht : t₀ ≤ t₀ + (n : ℝ) * h :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hh.le)
  rw [flmmDiffOp_eq_sum_of_support w hy ht hh]
  have hfloor : ⌊(t₀ + (n : ℝ) * h - t₀) / h⌋₊ = n := by
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hh.ne', Nat.floor_natCast]
  rw [hfloor]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2; ring

/-- Linear alignment factor $p(\xi) = (1 + \frac{\beta}{2}) - \frac{\beta}{2} \xi$ of the order-2
fractional linear multistep method (NFLMM2). -/
noncomputable def nflmm2Poly (β : ℝ) (ξ : ℂ) : ℂ :=
  (1 + (β : ℂ) / 2) - ((β : ℂ) / 2) * ξ

lemma nflmm2Poly_def (β : ℝ) (ξ : ℂ) :
    nflmm2Poly β ξ = (1 + (β : ℂ) / 2) - ((β : ℂ) / 2) * ξ := by rfl

@[simp, grind =]
theorem nflmm2Poly_zero (β : ℝ) : nflmm2Poly β 0 = 1 + (β : ℂ) / 2 := by simp [nflmm2Poly_def]

@[simp, grind =]
theorem nflmm2Poly_one (β : ℝ) : nflmm2Poly β 1 = 1 := by simp [nflmm2Poly_def]

/-- Generating function $\delta(\xi) = (1 - \xi)^\beta ((1 + \frac{\beta}{2}) - \frac{\beta}{2}\xi)$
of the proposed order-2 fractional linear multistep method (NFLMM2). -/
noncomputable def nflmm2Gen (β : ℝ) (ξ : ℂ) : ℂ :=
  (1 - ξ) ^ (β : ℂ) * nflmm2Poly β ξ

lemma nflmm2Gen_def (β : ℝ) (ξ : ℂ) :
    nflmm2Gen β ξ = (1 - ξ) ^ (β : ℂ) * nflmm2Poly β ξ := by rfl

@[simp, grind =]
theorem nflmm2Gen_eq_wsgdGamma (β : ℝ) (ξ : ℂ) :
    nflmm2Gen β ξ = NumericalAnalysis.wsgdGamma β ξ := by
  rw [nflmm2Gen_def, nflmm2Poly_def, NumericalAnalysis.wsgdGamma_def]

/-- Weight sequence $w_k^{(\beta)}$ of the proposed order-2 fractional linear multistep method
(NFLMM2), defined by $w_0 = (1 + \frac{\beta}{2}) g_0^{(\beta)}$ and
$w_{k+1} = (1 + \frac{\beta}{2}) g_{k+1}^{(\beta)} - \frac{\beta}{2} g_k^{(\beta)}$. -/
noncomputable def nflmm2Weight (β : ℝ) : ℕ → ℝ
  | 0 => (1 + β / 2) * grunwaldWeight β 0
  | k + 1 => (1 + β / 2) * grunwaldWeight β (k + 1) - (β / 2) * grunwaldWeight β k

theorem nflmm2Weight_zero (β : ℝ) : nflmm2Weight β 0 = 1 + β / 2 := by simp [nflmm2Weight]

theorem nflmm2Weight_succ (β : ℝ) (k : ℕ) :
    nflmm2Weight β (k + 1) =
      (1 + β / 2) * grunwaldWeight β (k + 1) - (β / 2) * grunwaldWeight β k := by rfl

/-- Bridge identifying `nflmm2Weight` with `NumericalAnalysis.wsgdWeight`. -/
@[simp, grind =]
theorem nflmm2Weight_eq_wsgdWeight (β : ℝ) (k : ℕ) :
    nflmm2Weight β k = NumericalAnalysis.wsgdWeight β k := by
  cases k with
  | zero => rw [nflmm2Weight_zero, NumericalAnalysis.wsgdWeight_zero]; ring
  | succ k =>
    rw [nflmm2Weight_succ, grunwaldWeight_def, grunwaldWeight_def,
      NumericalAnalysis.wsgdWeight_succ]
    ring

/-- Explicit value of the first NFLMM2 weight: $w_1^{(\beta)} = -\frac{\beta(\beta + 3)}{2}$. -/
theorem nflmm2Weight_one (β : ℝ) : nflmm2Weight β 1 = -β * (β + 3) / 2 := by
  rw [nflmm2Weight_eq_wsgdWeight, NumericalAnalysis.wsgdWeight_one]

/-- Absolute $\ell^1(\mathbb{N})$ summability of the NFLMM2 weights $w_k^{(\beta)}$ for all
$0 \le \beta \le 1$. -/
theorem summable_abs_nflmm2Weight {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    Summable (fun k : ℕ ↦ |nflmm2Weight β k|) := by
  rw [← summable_nat_add_iff 1]
  have hg0 := summable_abs_grunwaldWeight hβ₀ hβ₁
  have hg1 := (summable_nat_add_iff 1).mpr hg0
  have hdom : Summable (fun k : ℕ ↦
      |1 + β / 2| * |grunwaldWeight β (k + 1)| + |β / 2| * |grunwaldWeight β k|) :=
    (hg1.mul_left |1 + β / 2|).add (hg0.mul_left |β / 2|)
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hdom
  rw [nflmm2Weight_succ]
  exact (abs_sub _ _).trans (by rw [abs_mul, abs_mul])

/-- Open-unit-disk generating series identity $\sum_{k=0}^\infty w_k^{(\beta)} \xi^k = \delta(\xi)$
for all $\beta \in \mathbb{R}$ and $\|\xi\| < 1$. -/
theorem hasSum_nflmm2Weight (β : ℝ) {ξ : ℂ} (hξ : ‖ξ‖ < 1) :
    HasSum (fun k : ℕ ↦ (nflmm2Weight β k : ℂ) * ξ ^ k) (nflmm2Gen β ξ) := by
  simpa only [nflmm2Weight_eq_wsgdWeight, nflmm2Gen_eq_wsgdGamma] using
    NumericalAnalysis.hasSum_wsgdWeight β hξ

/-- Closed-unit-disk generating series identity
$\sum_{k=0}^\infty w_k^{(\beta)} \xi^k = \delta(\xi)$ valid for all $0 < \beta \le 1$ and
$\|\xi\| \le 1$. -/
theorem hasSum_nflmm2Weight_closedDisk {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) :
    HasSum (fun k : ℕ ↦ (nflmm2Weight β k : ℂ) * ξ ^ k) (nflmm2Gen β ξ) := by
  have hg := hasSum_grunwaldWeight_closedDisk hβ₀ hβ₁ hξ
  let u : ℕ → ℂ := fun j ↦
    match j with
    | 0 => 0
    | k + 1 => (grunwaldWeight β k : ℂ) * ξ ^ (k + 1)
  have hu : HasSum u (ξ * (1 - ξ) ^ (β : ℂ)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, u, sub_zero]
    convert hg.mul_left ξ using 2 with k
    ring
  rw [show nflmm2Gen β ξ = (1 + (β : ℂ) / 2) * (1 - ξ) ^ (β : ℂ) -
      ((β : ℂ) / 2) * (ξ * (1 - ξ) ^ (β : ℂ)) by
    rw [nflmm2Gen_def, nflmm2Poly_def]; ring]
  refine ((hg.mul_left (1 + (β : ℂ) / 2)).sub (hu.mul_left ((β : ℂ) / 2))).congr_fun ?_
  rintro (_ | k)
  · simp only [u, nflmm2Weight_zero, grunwaldWeight_zero, pow_zero, mul_one, mul_zero, sub_zero,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat]
  · simp only [u, nflmm2Weight_succ, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring

/-- Zero-sum property $\sum_{k=0}^\infty w_k^{(\beta)} = 0$ for $0 < \beta \le 1$. -/
theorem hasSum_nflmm2Weight_eq_zero {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    HasSum (nflmm2Weight β) 0 := by
  have h := hasSum_nflmm2Weight_closedDisk hβ₀ hβ₁ (ξ := 1) (by simp)
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ₀.ne'
  simp only [one_pow, mul_one, nflmm2Gen_def, sub_self, Complex.zero_cpow hβC, zero_mul] at h
  exact Complex.hasSum_ofReal.mp h

/-- For $0 < \beta \le 1$, $\sum_{k=0}^\infty w_k^{(\beta)} = 0$. -/
theorem tsum_nflmm2Weight_eq_zero {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    (∑' k : ℕ, nflmm2Weight β k) = 0 :=
  (hasSum_nflmm2Weight_eq_zero hβ₀ hβ₁).tsum_eq

/-- Generating function $\delta_{\mathrm{FT2}}(\xi) = \left(\frac{2(1 - \xi)}{1 + \xi}\right)^\beta$
of the fractional trapezoidal method of order 2 (FT2). -/
noncomputable def ft2Gen (β : ℝ) (ξ : ℂ) : ℂ :=
  (2 * (1 - ξ) / (1 + ξ)) ^ (β : ℂ)

lemma ft2Gen_def (β : ℝ) (ξ : ℂ) : ft2Gen β ξ = (2 * (1 - ξ) / (1 + ξ)) ^ (β : ℂ) := by rfl

/-- Generating polynomial $a_m(\xi) = \sum_{k=1}^m \frac{1}{k}(1 - \xi)^k$ of the backward
difference formula of order $m$. -/
noncomputable def fbdfPoly (m : ℕ) (ξ : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℂ)) * (1 - ξ) ^ k

lemma fbdfPoly_def (m : ℕ) (ξ : ℂ) :
    fbdfPoly m ξ = ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℂ)) * (1 - ξ) ^ k := by rfl

@[simp, grind =]
theorem fbdfPoly_one (ξ : ℂ) : fbdfPoly 1 ξ = 1 - ξ := by simp [fbdfPoly_def]

/-- Quadratic expansion $a_2(\xi) = \frac{3}{2} - 2\xi + \frac{1}{2}\xi^2$ of the order-2 BDF
generating polynomial. -/
theorem fbdfPoly_two (ξ : ℂ) : fbdfPoly 2 ξ = 3 / 2 - 2 * ξ + (1 / 2) * ξ ^ 2 := by
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [fbdfPoly_def, hIcc, Finset.sum_pair (by decide)]
  norm_num
  ring

/-- Generating function $\delta_{\mathrm{FBDF}m}(\xi) = (a_m(\xi))^\beta$ of Lubich's fractional
backward difference method of order $m$. -/
noncomputable def fbdfGen (m : ℕ) (β : ℝ) (ξ : ℂ) : ℂ :=
  (fbdfPoly m ξ) ^ (β : ℂ)

lemma fbdfGen_def (m : ℕ) (β : ℝ) (ξ : ℂ) : fbdfGen m β ξ = (fbdfPoly m ξ) ^ (β : ℂ) := by rfl

/-- Generating function
$\delta_{\mathrm{FBDF2}}(\xi) = (\frac{3}{2} - 2\xi + \frac{1}{2}\xi^2)^\beta$ of the fractional
backward difference method of order 2 (FBDF2). -/
noncomputable def fbdf2Gen (β : ℝ) (ξ : ℂ) : ℂ :=
  fbdfGen 2 β ξ

lemma fbdf2Gen_def (β : ℝ) (ξ : ℂ) : fbdf2Gen β ξ = fbdfGen 2 β ξ := by rfl

theorem fbdf2Gen_eq (β : ℝ) (ξ : ℂ) :
    fbdf2Gen β ξ = (3 / 2 - 2 * ξ + (1 / 2) * ξ ^ 2) ^ (β : ℂ) := by
  rw [fbdf2Gen_def, fbdfGen_def, fbdfPoly_two]

/-- At classical order $\beta = 1$, the NFLMM2 generating function reduces to the classical BDF2
polynomial $\frac{3}{2} - 2\xi + \frac{1}{2}\xi^2 = \delta_{\mathrm{FBDF2}}(1, \xi)$. -/
theorem nflmm2Gen_one (ξ : ℂ) : nflmm2Gen 1 ξ = 3 / 2 - 2 * ξ + (1 / 2) * ξ ^ 2 := by
  rw [nflmm2Gen_def, nflmm2Poly_def]
  simp only [Complex.ofReal_one, Complex.cpow_one]
  ring

theorem nflmm2Gen_one_eq_fbdf2Gen_one (ξ : ℂ) : nflmm2Gen 1 ξ = fbdf2Gen 1 ξ := by
  rw [nflmm2Gen_one, fbdf2Gen_eq, Complex.ofReal_one, Complex.cpow_one]

/-- General fractional Adams generating function $\delta(\xi) = \frac{(a(\xi))^\beta}{q(\xi)}$
built from numerator polynomial $a$ and denominator polynomial $q$. -/
noncomputable def famGen (a q : ℂ → ℂ) (β : ℝ) (ξ : ℂ) : ℂ :=
  (a ξ) ^ (β : ℂ) / q ξ

lemma famGen_def (a q : ℂ → ℂ) (β : ℝ) (ξ : ℂ) : famGen a q β ξ = (a ξ) ^ (β : ℂ) / q ξ := by rfl

/-- Generating function
$\delta_{\mathrm{FAM1}}(\xi) = \frac{(1 - \xi)^\beta}{(1 - \frac{\beta}{2}) + \frac{\beta}{2}\xi}$
of the order-2 fractional Adams–Moulton method (FAM1). -/
noncomputable def fam1Gen (β : ℝ) (ξ : ℂ) : ℂ :=
  (1 - ξ) ^ (β : ℂ) / ((1 - (β : ℂ) / 2) + ((β : ℂ) / 2) * ξ)

lemma fam1Gen_def (β : ℝ) (ξ : ℂ) :
    fam1Gen β ξ = (1 - ξ) ^ (β : ℂ) / ((1 - (β : ℂ) / 2) + ((β : ℂ) / 2) * ξ) := by rfl

theorem fam1Gen_eq_famGen (β : ℝ) (ξ : ℂ) :
    fam1Gen β ξ =
      famGen (fun z ↦ 1 - z) (fun z ↦ (1 - (β : ℂ) / 2) + ((β : ℂ) / 2) * z) β ξ := by rfl

end FLMMAndNFLMM2

end Papers.arxiv_2201_09103
