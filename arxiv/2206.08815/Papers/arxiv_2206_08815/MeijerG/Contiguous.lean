module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08815.MeijerG.LoopSummable

import PaperLib.Analysis.Contour.HigherOrderPole
import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables

/-!
# Euler Reflection Shift and Meijer $G$-Function Contiguous Identity

This module formalizes the Euler reflection shift identity `gamma_div_gamma_shift_nat`,
Proposition A.1 (`meijerG_sub_contiguous`), and Remarks 1--2 (`meijerG_sub_contiguous_neg_nat`
and `meijerG_add_contiguous_zero_one`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_08815.gamma_div_gamma_shift_nat`: Euler reflection shift
  $\Gamma(z + n) / \Gamma(z) = (-1)^n \Gamma(1 - z) / \Gamma(1 - z - n)$.
* `Papers.arxiv_2206_08815.meijerGContiguousTerm`,
  `Papers.arxiv_2206_08815.meijerG_sub_contiguous`: Proposition A.1 contiguous finite-sum
  identity for $a_n - b_m = k \in \mathbb{N}$.
* `Papers.arxiv_2206_08815.meijerG_sub_contiguous_neg_nat`,
  `Papers.arxiv_2206_08815.meijerG_add_contiguous_zero_one`: Remarks 1 and 2 (`a_n - b_m = -d`
  and `b_m = 0, a_n = 1`).

## Source correspondence

In `ABEv2.tex` (`arXiv:2206.08815v2`):
* Eq. `\eqref{eq:Gamma identity}`: `gamma_div_gamma_shift_nat`.
* Proposition A.1 (`\label{prop:Meijer G identity}`, Eq. `\eqref{eq:Meijer G identity}`):
  `meijerG_sub_contiguous`.
* Remarks 1--2 after Proposition A.1 (Eq. `\eqref{eq:Meijer G identity}` and Remark 2 unnumbered
  display, lines 2004--2011): `meijerG_sub_contiguous_neg_nat`, `meijerG_add_contiguous_zero_one`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval Real ComplexConjugate

namespace Papers.arxiv_2206_08815

/-! ### Section 2: Euler reflection shift and Meijer $G$-function contiguous identity -/

/-- Rising factorial (Pochhammer product) $\prod_{r=0}^{n-1} (w + r)$ on $\mathbb{C}$. -/
private def pochhammerRising (w : ℂ) (n : ℕ) : ℂ :=
  ∏ r ∈ Finset.range n, (w + (r : ℂ))

private lemma Gamma_add_nat_eq_pochhammerRising_mul (w : ℂ) (n : ℕ)
    (hw : ∀ r < n, w + (r : ℂ) ≠ 0) :
    Complex.Gamma (w + (n : ℂ)) = pochhammerRising w n * Complex.Gamma w := by
  induction n with
  | zero => simp [pochhammerRising]
  | succ n ih =>
    have hw_n : w + (n : ℂ) ≠ 0 := hw n (Nat.lt_succ_self n)
    have hcast : w + ((n + 1 : ℕ) : ℂ) = (w + (n : ℂ)) + 1 := by push_cast; ring
    rw [hcast, Complex.Gamma_add_one (w + (n : ℂ)) hw_n,
      ih (fun r hr ↦ hw r (Nat.lt_succ_of_lt hr)), pochhammerRising, pochhammerRising,
      Finset.prod_range_succ]
    ring

private lemma inv_Gamma_sub_nat_eq_pochhammerRising_mul (u : ℂ) (n : ℕ) :
    (Complex.Gamma (u - (n : ℂ)))⁻¹ =
      (-1 : ℂ) ^ n * pochhammerRising (1 - u) n * (Complex.Gamma u)⁻¹ := by
  have hstep1 : ∀ w : ℂ, (Complex.Gamma (w - 1))⁻¹ = (w - 1) * (Complex.Gamma w)⁻¹ := fun w ↦ by
    by_cases hw : w - 1 = 0
    · rw [hw, Complex.Gamma_zero, inv_zero, zero_mul]
    · have hg := Complex.Gamma_add_one (w - 1) hw
      rw [sub_add_cancel] at hg
      rw [hg, mul_inv, ← mul_assoc, mul_inv_cancel₀ hw, one_mul]
  induction n with
  | zero => simp [pochhammerRising]
  | succ n ih =>
    have hsub : u - ((n + 1 : ℕ) : ℂ) = (u - (n : ℂ)) - 1 := by push_cast; ring
    rw [hsub, hstep1, ih, pochhammerRising, pochhammerRising, Finset.prod_range_succ, pow_succ]
    ring

/-- **Euler reflection shift identity**: for every $n \in \mathbb{N}$ and $z \in \mathbb{C}$ whose
integer translates avoid $\mathbb{Z}$,
$$\frac{\Gamma(z + n)}{\Gamma(z)} = (-1)^n \frac{\Gamma(1 - z)}{\Gamma(1 - z - n)}.$$ -/
theorem gamma_div_gamma_shift_nat (n : ℕ) {z : ℂ} (hz : ∀ k : ℤ, z ≠ (k : ℂ)) :
    Complex.Gamma (z + (n : ℂ)) / Complex.Gamma z =
      (-1 : ℂ) ^ n * (Complex.Gamma (1 - z) / Complex.Gamma (1 - z - (n : ℂ))) := by
  have hzn : ∀ r < n, z + (r : ℂ) ≠ 0 := fun r _ hr ↦
    hz (-r) (by push_cast; linear_combination hr)
  have hGz_ne : Complex.Gamma z ≠ 0 :=
    Complex.Gamma_ne_zero fun r hr ↦ hz (-r) (by push_cast; exact hr)
  have hG1z_ne : Complex.Gamma (1 - z) ≠ 0 :=
    Complex.Gamma_ne_zero fun r hr ↦ hz (1 + r) (by push_cast; linear_combination -hr)
  rw [Gamma_add_nat_eq_pochhammerRising_mul z n hzn, mul_div_cancel_right₀ _ hGz_ne, div_eq_mul_inv,
    inv_Gamma_sub_nat_eq_pochhammerRising_mul (1 - z) n]
  have hsub : 1 - (1 - z) = z := by ring
  rw [hsub]
  calc pochhammerRising z n
      = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * pochhammerRising z n *
          (Complex.Gamma (1 - z) * (Complex.Gamma (1 - z))⁻¹) := by
        rw [← mul_pow, show (-1 : ℂ) * -1 = 1 by norm_num, one_pow, one_mul,
          mul_inv_cancel₀ hG1z_ne, mul_one]
    _ = (-1 : ℂ) ^ n * (Complex.Gamma (1 - z) *
          ((-1 : ℂ) ^ n * pochhammerRising z n * (Complex.Gamma (1 - z))⁻¹)) := by ring

/-- Residue of $\Gamma(s)$ at the simple pole $s = -r$ ($r \in \mathbb{N}$):
$\mathrm{Res}_{s = -r} \Gamma(s) = (-1)^r / r!$. -/
private lemma residue_Gamma_neg_nat (r : ℕ) :
    TauCeti.Contour.residue Complex.Gamma (-(r : ℂ)) = (-1 : ℂ) ^ r / (r.factorial : ℂ) := by
  let g : ℂ → ℂ := fun s ↦ Complex.Gamma (s + ((r + 1 : ℕ) : ℂ)) *
    ∏ j ∈ Finset.range r, (s + (j : ℂ))⁻¹
  have hg_an : AnalyticAt ℂ g (-(r : ℂ)) := by
    have hG : AnalyticAt ℂ (fun s ↦ Complex.Gamma (s + ((r + 1 : ℕ) : ℂ))) (-(r : ℂ)) := by
      refine AnalyticAt.comp (analyticAt_Gamma_of_ne_neg_nat fun k hk ↦ ?_)
        (analyticAt_id.add analyticAt_const)
      have hre := congrArg Complex.re hk
      change -(r : ℝ) + ((r + 1 : ℕ) : ℝ) = -(k : ℝ) at hre
      rw [Nat.cast_add, Nat.cast_one] at hre
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hP : AnalyticAt ℂ (fun s : ℂ ↦ ∏ j ∈ Finset.range r, (s + (j : ℂ))⁻¹) (-(r : ℂ)) := by
      refine Finset.analyticAt_fun_prod _ fun j hj ↦ (analyticAt_id.add analyticAt_const).inv ?_
      rw [Finset.mem_range] at hj
      intro heq
      have hre := congrArg Complex.re heq
      change -(r : ℝ) + (j : ℝ) = 0 at hre
      have : (j : ℝ) < (r : ℝ) := Nat.cast_lt.mpr hj
      linarith
    exact hG.mul hP
  have hfeq : Complex.Gamma =ᶠ[𝓝[≠] (-(r : ℂ))] fun s ↦ (s - -(r : ℂ)) ^ (-1 : ℤ) • g s := by
    have hnhds : {s : ℂ | ∀ j < r, s + (j : ℂ) ≠ 0} ∈ 𝓝 (-(r : ℂ)) := by
      have hopen' : IsOpen {s : ℂ | ∀ j < r, s + (j : ℂ) ≠ 0} := by
        have : {s : ℂ | ∀ j < r, s + (j : ℂ) ≠ 0} =
            ⋂ j ∈ Finset.range r, {s : ℂ | s + (j : ℂ) ≠ 0} := by
          ext s; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
        rw [this]
        exact isOpen_biInter_finset fun j _ ↦ isOpen_ne_fun (by fun_prop) continuous_const
      refine hopen'.mem_nhds fun j hj heq ↦ ?_
      have hre := congrArg Complex.re heq
      simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re, Complex.zero_re] at hre
      have : (j : ℝ) < (r : ℝ) := Nat.cast_lt.mpr hj
      linarith
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with s hs hne
    have hne' : s ≠ -(r : ℂ) := hne
    have hsr : s + (r : ℂ) ≠ 0 := by
      intro heq; apply hne'; linear_combination heq
    have hshift := Gamma_add_nat_eq_pochhammerRising_mul s (r + 1) fun j hj ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hs j hlt
      · exact hsr
    have hpoch : pochhammerRising s (r + 1) =
        (s + (r : ℂ)) * ∏ j ∈ Finset.range r, (s + (j : ℂ)) := by
      rw [pochhammerRising, Finset.prod_range_succ, mul_comm]
    have hprod_ne : (∏ j ∈ Finset.range r, (s + (j : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hs j (Finset.mem_range.mp hj)
    dsimp [g]
    change Complex.Gamma s = (s - -(r : ℂ)) ^ (-1 : ℤ) *
      (Complex.Gamma (s + ((r + 1 : ℕ) : ℂ)) * ∏ j ∈ Finset.range r, (s + (j : ℂ))⁻¹)
    rw [zpow_neg_one, sub_neg_eq_add, hshift, hpoch, Finset.prod_inv_distrib]
    field_simp [hsr, hprod_ne]
  have hres := TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (le_refl (-1 : ℤ)) hg_an hfeq
  simp only [sub_self, Int.toNat_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
    iteratedDeriv_zero, one_smul] at hres
  rw [hres]
  dsimp [g]
  have hadd1 : -(r : ℂ) + ((r + 1 : ℕ) : ℂ) = 1 := by push_cast; ring
  rw [hadd1, Complex.Gamma_one, one_mul]
  have hprod_eval : (∏ j ∈ Finset.range r, (-(r : ℂ) + (j : ℂ))⁻¹) =
      (-1 : ℂ) ^ r / (r.factorial : ℂ) := by
    rw [Finset.prod_inv_distrib, div_eq_mul_inv]
    have h1 : (∏ j ∈ Finset.range r, (-(r : ℂ) + (j : ℂ))) =
        (-1 : ℂ) ^ r * ∏ j ∈ Finset.range r, ((r - j : ℕ) : ℂ) := by
      have hterm : ∀ j ∈ Finset.range r,
          (-(r : ℂ) + (j : ℂ)) = (-1 : ℂ) * ((r - j : ℕ) : ℂ) := by
        intro j hj
        rw [Nat.cast_sub (Finset.mem_range.mp hj).le]
        ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range]
    have h2 : (∏ j ∈ Finset.range r, ((r - j : ℕ) : ℂ)) = (r.factorial : ℂ) := by
      have hnat : ∀ d : ℕ, (∏ j ∈ Finset.range d, (d - j)) = d.factorial := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ]
          have hsub : ∏ k ∈ Finset.range d, (d + 1 - (k + 1)) =
              ∏ k ∈ Finset.range d, (d - k) :=
            Finset.prod_congr rfl fun k _ ↦ by omega
          rw [hsub, ih, mul_comm]
      exact_mod_cast hnat r
    rw [h1, h2, mul_inv]
    have hsign : ((-1 : ℂ) ^ r)⁻¹ = (-1 : ℂ) ^ r := by
      rw [← inv_pow, show (-1 : ℂ)⁻¹ = -1 by norm_num]
    rw [hsign]
  exact hprod_eval

/-- Residue of $s \mapsto H(s) \Gamma(1 - a_n + s)$ at $s = a_n - 1 - r$ ($r \in \mathbb{N}$) when
$H$ is analytic at $s_0$: equals $H(s_0) (-1)^r / r!$. -/
private lemma residue_mul_Gamma_shift {H : ℂ → ℂ} {aₙ : ℂ} {r : ℕ}
    (hH : AnalyticAt ℂ H (aₙ - 1 - (r : ℂ))) :
    TauCeti.Contour.residue (fun s ↦ H s * Complex.Gamma (1 - aₙ + s)) (aₙ - 1 - (r : ℂ)) =
      H (aₙ - 1 - (r : ℂ)) * ((-1 : ℂ) ^ r / (r.factorial : ℂ)) := by
  set s₀ : ℂ := aₙ - 1 - (r : ℂ)
  have hshift_res : TauCeti.Contour.residue (fun s ↦ Complex.Gamma (1 - aₙ + s)) s₀ =
      (-1 : ℂ) ^ r / (r.factorial : ℂ) := by
    have htr := TauCeti.Contour.residue_comp_add_const Complex.Gamma (1 - aₙ) s₀
    have heq_f : (fun z ↦ Complex.Gamma (z + (1 - aₙ))) = fun s ↦ Complex.Gamma (1 - aₙ + s) := by
      ext s; ring_nf
    have heq_pt : s₀ + (1 - aₙ) = -(r : ℂ) := by dsimp [s₀]; ring
    rw [heq_f, heq_pt, residue_Gamma_neg_nat] at htr
    exact htr
  have hord : (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun s ↦ Complex.Gamma (1 - aₙ + s)) s₀ := by
    let g₁ : ℂ → ℂ := fun s ↦ (s - s₀) * Complex.Gamma (1 - aₙ + s)
    have hg₁_eq : g₁ =ᶠ[𝓝[≠] s₀] fun s ↦ Complex.Gamma (1 - aₙ + s + ((r + 1 : ℕ) : ℂ)) *
        ∏ j ∈ Finset.range r, (1 - aₙ + s + (j : ℂ))⁻¹ := by
      have hnhds : {s : ℂ | ∀ j < r, 1 - aₙ + s + (j : ℂ) ≠ 0} ∈ 𝓝 s₀ := by
        have hopen : IsOpen {s : ℂ | ∀ j < r, 1 - aₙ + s + (j : ℂ) ≠ 0} := by
          have : {s : ℂ | ∀ j < r, 1 - aₙ + s + (j : ℂ) ≠ 0} =
              ⋂ j ∈ Finset.range r, {s : ℂ | 1 - aₙ + s + (j : ℂ) ≠ 0} := by
            ext s; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
          rw [this]
          exact isOpen_biInter_finset fun j _ ↦ isOpen_ne_fun (by fun_prop) continuous_const
        refine hopen.mem_nhds fun j hj heq ↦ ?_
        have hre := congrArg Complex.re heq
        change 1 - aₙ.re + s₀.re + (j : ℝ) = 0 at hre
        have hs₀_re : s₀.re = aₙ.re - 1 - (r : ℝ) := by
          simp only [s₀, Complex.sub_re, Complex.one_re, Complex.natCast_re]
        rw [hs₀_re] at hre
        have : (j : ℝ) < (r : ℝ) := Nat.cast_lt.mpr hj
        linarith
      filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with s hs hne
      have hne' : s ≠ s₀ := hne
      have hsr : 1 - aₙ + s + (r : ℂ) ≠ 0 := by
        intro heq; apply hne'; dsimp [s₀]; linear_combination heq
      have hsub_eq : 1 - aₙ + s + (r : ℂ) = s - s₀ := by dsimp [s₀]; ring
      have hshift := Gamma_add_nat_eq_pochhammerRising_mul (1 - aₙ + s) (r + 1) fun j hj ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hs j hlt
        · exact hsr
      have hpoch : pochhammerRising (1 - aₙ + s) (r + 1) =
          (s - s₀) * ∏ j ∈ Finset.range r, (1 - aₙ + s + (j : ℂ)) := by
        rw [pochhammerRising, Finset.prod_range_succ, mul_comm, hsub_eq]
      have hprod_ne : (∏ j ∈ Finset.range r, (1 - aₙ + s + (j : ℂ))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj ↦ hs j (Finset.mem_range.mp hj)
      dsimp [g₁]
      rw [hshift, hpoch, Finset.prod_inv_distrib]
      have hss₀ : s - s₀ ≠ 0 := sub_ne_zero.mpr hne'
      field_simp [hss₀, hprod_ne]
    have hg₁_an : AnalyticAt ℂ (fun s ↦ Complex.Gamma (1 - aₙ + s + ((r + 1 : ℕ) : ℂ)) *
        ∏ j ∈ Finset.range r, (1 - aₙ + s + (j : ℂ))⁻¹) s₀ := by
      have hG : AnalyticAt ℂ (fun s ↦ Complex.Gamma (1 - aₙ + s + ((r + 1 : ℕ) : ℂ))) s₀ := by
        refine AnalyticAt.comp (analyticAt_Gamma_of_ne_neg_nat fun v hv ↦ ?_)
          ((analyticAt_const.add analyticAt_id).add analyticAt_const)
        have hre := congrArg Complex.re hv
        change 1 - aₙ.re + s₀.re + ((r + 1 : ℕ) : ℝ) = -(v : ℝ) at hre
        have hs₀_re : s₀.re = aₙ.re - 1 - (r : ℝ) := by
          simp only [s₀, Complex.sub_re, Complex.one_re, Complex.natCast_re]
        rw [hs₀_re, Nat.cast_add, Nat.cast_one] at hre
        have : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
        linarith
      have hP : AnalyticAt ℂ (fun s : ℂ ↦ ∏ j ∈ Finset.range r, (1 - aₙ + s + (j : ℂ))⁻¹) s₀ := by
        refine Finset.analyticAt_fun_prod _ fun j hj ↦
          ((analyticAt_const.add analyticAt_id).add analyticAt_const).inv ?_
        rw [Finset.mem_range] at hj
        intro heq
        have hre := congrArg Complex.re heq
        change 1 - aₙ.re + s₀.re + (j : ℝ) = 0 at hre
        have hs₀_re : s₀.re = aₙ.re - 1 - (r : ℝ) := by
          simp only [s₀, Complex.sub_re, Complex.one_re, Complex.natCast_re]
        rw [hs₀_re] at hre
        have : (j : ℝ) < (r : ℝ) := Nat.cast_lt.mpr hj
        linarith
      exact hG.mul hP
    have hpres : (fun s ↦ Complex.Gamma (1 - aₙ + s)) =ᶠ[𝓝[≠] s₀]
        fun s ↦ (s - s₀) ^ (-1 : ℤ) •
          (Complex.Gamma (1 - aₙ + s + ((r + 1 : ℕ) : ℂ)) *
            ∏ j ∈ Finset.range r, (1 - aₙ + s + (j : ℂ))⁻¹) := by
      filter_upwards [hg₁_eq, self_mem_nhdsWithin] with s hs hne
      dsimp [g₁] at hs
      rw [zpow_neg_one, smul_eq_mul, ← hs, inv_mul_cancel_left₀ (sub_ne_zero.mpr hne)]
    have heq_ord := meromorphicOrderAt_congr hpres
    rw [heq_ord]
    have hzpow_mer : MeromorphicAt (fun s : ℂ ↦ (s - s₀) ^ (-1 : ℤ)) s₀ := by fun_prop
    rw [show (fun s : ℂ ↦ (s - s₀) ^ (-1 : ℤ) •
          (Complex.Gamma (1 - aₙ + s + ((r + 1 : ℕ) : ℂ)) *
            ∏ j ∈ Finset.range r, (1 - aₙ + s + (j : ℂ))⁻¹)) =
        (fun s : ℂ ↦ (s - s₀) ^ (-1 : ℤ)) *
          (fun s ↦ Complex.Gamma (1 - aₙ + s + ((r + 1 : ℕ) : ℂ)) *
            ∏ j ∈ Finset.range r, (1 - aₙ + s + (j : ℂ))⁻¹) by ext; simp [smul_eq_mul],
      meromorphicOrderAt_mul hzpow_mer hg₁_an.meromorphicAt]
    have hord_zpow : meromorphicOrderAt (fun s : ℂ ↦ (s - s₀) ^ (-1 : ℤ)) s₀ = (-1 : ℤ) :=
      meromorphicOrderAt_zpow_id_sub_const (x := s₀) (n := (-1 : ℤ))
    rw [hord_zpow]
    exact le_add_of_nonneg_right hg₁_an.meromorphicOrderAt_nonneg
  have hmer : MeromorphicAt (fun s ↦ Complex.Gamma (1 - aₙ + s)) s₀ :=
    (meromorphicAt_Gamma _).comp_analyticAt (analyticAt_const.add analyticAt_id)
  rw [TauCeti.Contour.residue_analyticAt_mul_of_neg_one_le_order hH hmer hord, hshift_res]

/-- Summand of the finite series in Proposition A.1 (`\eqref{eq:Meijer G identity}`) at
$c = b_m + \nu$ ($0 \le \nu < k$, where $a_n - b_m = k$):
$$(-1)^{k - 1 - \nu} \frac{\prod_{l < m} \Gamma(b_l - c) \prod_{l < n} \Gamma(1 - a_l + c)}
{\prod_{l = m}^{q} \Gamma(1 - b_l + c) \prod_{l = n}^{p} \Gamma(a_l - c)} z^c,$$
written with entire reciprocal factors $(\Gamma(\cdot))^{-1}$ matching `meijerGKernel`. -/
def meijerGContiguousTerm (m n p q : ℕ) (a : Fin (p + 1) → ℂ) (b : Fin (q + 1) → ℂ)
    (k : ℕ) (z : ℂ) (ν : ℕ) : ℂ :=
  if h : n ≤ p ∧ m ≤ q then
    let c : ℂ := b ⟨m, Nat.lt_succ_of_le h.2⟩ + (ν : ℂ)
    (-1 : ℂ) ^ (k - 1 - ν) *
      (((∏ l : Fin m, Complex.Gamma (b ⟨l.1, by omega⟩ - c)) *
        ∏ l : Fin n, Complex.Gamma (1 - a ⟨l.1, by omega⟩ + c)) *
      ((∏ l : Fin (q + 1 - m), (Complex.Gamma (1 - b ⟨m + l.1, by omega⟩ + c))⁻¹) *
        ∏ l : Fin (p + 1 - n), (Complex.Gamma (a ⟨n + l.1, by omega⟩ - c))⁻¹)) *
      z ^ c
  else 0

/-- Unfolding lemma for `meijerGContiguousTerm` in the valid index range $n \le p$, $m \le q$. -/
theorem meijerGContiguousTerm_of_le {m n p q : ℕ} (hnp : n ≤ p) (hmq : m ≤ q)
    (a : Fin (p + 1) → ℂ) (b : Fin (q + 1) → ℂ) (k : ℕ) (z : ℂ) (ν : ℕ) :
    meijerGContiguousTerm m n p q a b k z ν =
      let c : ℂ := b ⟨m, Nat.lt_succ_of_le hmq⟩ + (ν : ℂ)
      (-1 : ℂ) ^ (k - 1 - ν) *
        (((∏ l : Fin m, Complex.Gamma (b ⟨l.1, by omega⟩ - c)) *
          ∏ l : Fin n, Complex.Gamma (1 - a ⟨l.1, by omega⟩ + c)) *
        ((∏ l : Fin (q + 1 - m), (Complex.Gamma (1 - b ⟨m + l.1, by omega⟩ + c))⁻¹) *
          ∏ l : Fin (p + 1 - n), (Complex.Gamma (a ⟨n + l.1, by omega⟩ - c))⁻¹)) *
        z ^ c := by
  rw [meijerGContiguousTerm, dite_eq_left ⟨hnp, hmq⟩]

/-- Common cofactor $\gamma(z; s)$ of Proposition A.1 multiplying
$\Gamma(1 - a_n + s) / \Gamma(1 - b_m + s)$ in $G^{m, n+1}_{p+1, q+1}$ and
$\Gamma(b_m - s) / \Gamma(a_n - s)$ in $G^{m+1, n}_{p+1, q+1}$. -/
private def meijerGCommonFactor (m n p q : ℕ) (hnp : n ≤ p) (hmq : m ≤ q)
    (a : Fin (p + 1) → ℂ) (b : Fin (q + 1) → ℂ) (z s : ℂ) : ℂ :=
  z ^ s *
    (((∏ l : Fin m, Complex.Gamma (b ⟨l.1, by omega⟩ - s)) *
      ∏ l : Fin n, Complex.Gamma (1 - a ⟨l.1, by omega⟩ + s)) *
    ((∏ l : Fin (q - m), (Complex.Gamma (1 - b ⟨m + 1 + l.1, by omega⟩ + s))⁻¹) *
      ∏ l : Fin (p - n), (Complex.Gamma (a ⟨n + 1 + l.1, by omega⟩ - s))⁻¹))

private lemma split_fin_succ_prod {K N : ℕ} (hKN : K ≤ N) (f : Fin (N + 1) → ℂ) :
    (∏ l : Fin (N + 1 - K), f ⟨K + l.1, by omega⟩) =
      f ⟨K, Nat.lt_succ_of_le hKN⟩ * ∏ l : Fin (N - K), f ⟨K + 1 + l.1, by omega⟩ := by
  have hsub : N + 1 - K = (N - K) + 1 := by omega
  let e : Fin (N + 1 - K) ≃ Fin ((N - K) + 1) := finCongr hsub
  rw [← Equiv.prod_comp e.symm, Fin.prod_univ_succ]
  refine congrArg₂ (· * ·) (congrArg f (Fin.ext (by simp [e]))) ?_
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  refine congrArg f (Fin.ext ?_)
  change K + (e.symm l.succ).1 = K + 1 + l.1
  simp [e]; omega

private lemma meijerGIntegrand_left_eq_common {m n p q : ℕ} (hnp : n ≤ p) (hmq : m ≤ q)
    (a : Fin (p + 1) → ℂ) (b : Fin (q + 1) → ℂ) (z s : ℂ) :
    meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z s =
      meijerGCommonFactor m n p q hnp hmq a b z s *
        Complex.Gamma (1 - a ⟨n, Nat.lt_succ_of_le hnp⟩ + s) *
        (Complex.Gamma (1 - b ⟨m, Nat.lt_succ_of_le hmq⟩ + s))⁻¹ := by
  have hnp1 : n + 1 ≤ p + 1 := Nat.succ_le_succ hnp
  have hmq1 : m ≤ q + 1 := Nat.le_succ_of_le hmq
  rw [meijerGIntegrand_apply, meijerGKernel_of_le hnp1 hmq1, meijerGCommonFactor]
  have hp_an : (∏ j : Fin (n + 1), Complex.Gamma (1 - a ⟨j.1, by omega⟩ + s)) =
      (∏ j : Fin n, Complex.Gamma (1 - a ⟨j.1, by omega⟩ + s)) *
        Complex.Gamma (1 - a ⟨n, Nat.lt_succ_of_le hnp⟩ + s) := by
    rw [Fin.prod_univ_castSucc]
    rfl
  have hp_bq : (∏ j : Fin (q + 1 - m), (Complex.Gamma (1 - b ⟨m + j.1, by omega⟩ + s))⁻¹) =
      (Complex.Gamma (1 - b ⟨m, Nat.lt_succ_of_le hmq⟩ + s))⁻¹ *
        ∏ l : Fin (q - m), (Complex.Gamma (1 - b ⟨m + 1 + l.1, by omega⟩ + s))⁻¹ :=
    split_fin_succ_prod hmq (fun idx ↦ (Complex.Gamma (1 - b idx + s))⁻¹)
  have hp_sub : p + 1 - (n + 1) = p - n := by omega
  have hp_ap : (∏ j : Fin (p + 1 - (n + 1)),
        (Complex.Gamma (a ⟨n + 1 + j.1, by omega⟩ - s))⁻¹) =
      ∏ l : Fin (p - n), (Complex.Gamma (a ⟨n + 1 + l.1, by omega⟩ - s))⁻¹ := by
    let e : Fin (p + 1 - (n + 1)) ≃ Fin (p - n) := finCongr hp_sub
    rw [← Equiv.prod_comp e.symm]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    simp [e]
  rw [hp_an, hp_bq, hp_ap]
  ring

private lemma meijerGIntegrand_right_eq_common {m n p q : ℕ} (hnp : n ≤ p) (hmq : m ≤ q)
    (a : Fin (p + 1) → ℂ) (b : Fin (q + 1) → ℂ) (z s : ℂ) :
    meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z s =
      meijerGCommonFactor m n p q hnp hmq a b z s *
        Complex.Gamma (b ⟨m, Nat.lt_succ_of_le hmq⟩ - s) *
        (Complex.Gamma (a ⟨n, Nat.lt_succ_of_le hnp⟩ - s))⁻¹ := by
  have hnp1 : n ≤ p + 1 := Nat.le_succ_of_le hnp
  have hmq1 : m + 1 ≤ q + 1 := Nat.succ_le_succ hmq
  rw [meijerGIntegrand_apply, meijerGKernel_of_le hnp1 hmq1, meijerGCommonFactor]
  have hp_bm : (∏ j : Fin (m + 1), Complex.Gamma (b ⟨j.1, by omega⟩ - s)) =
      (∏ j : Fin m, Complex.Gamma (b ⟨j.1, by omega⟩ - s)) *
        Complex.Gamma (b ⟨m, Nat.lt_succ_of_le hmq⟩ - s) := by
    rw [Fin.prod_univ_castSucc]
    rfl
  have hq_sub : q + 1 - (m + 1) = q - m := by omega
  have hp_bq : (∏ j : Fin (q + 1 - (m + 1)),
        (Complex.Gamma (1 - b ⟨m + 1 + j.1, by omega⟩ + s))⁻¹) =
      ∏ l : Fin (q - m), (Complex.Gamma (1 - b ⟨m + 1 + l.1, by omega⟩ + s))⁻¹ := by
    let e : Fin (q + 1 - (m + 1)) ≃ Fin (q - m) := finCongr hq_sub
    rw [← Equiv.prod_comp e.symm]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    simp [e]
  have hp_ap : (∏ j : Fin (p + 1 - n), (Complex.Gamma (a ⟨n + j.1, by omega⟩ - s))⁻¹) =
      (Complex.Gamma (a ⟨n, Nat.lt_succ_of_le hnp⟩ - s))⁻¹ *
        ∏ l : Fin (p - n), (Complex.Gamma (a ⟨n + 1 + l.1, by omega⟩ - s))⁻¹ :=
    split_fin_succ_prod hnp (fun idx ↦ (Complex.Gamma (a idx - s))⁻¹)
  rw [hp_bm, hp_bq, hp_ap]
  ring

/-- Pointwise identity `\eqref{eq:Gamma identity}`: away from $s \in b_m + \mathbb{Z}$, the two
integrands in Proposition A.1 agree up to the sign $(-1)^k$ whenever
$a_n - b_m = k \in \mathbb{N}$. -/
private lemma meijerGIntegrand_left_eq_sign_mul_right {m n p q : ℕ} (hnp : n ≤ p) (hmq : m ≤ q)
    (a : Fin (p + 1) → ℂ) (b : Fin (q + 1) → ℂ) {k : ℕ}
    (hab : a ⟨n, Nat.lt_succ_of_le hnp⟩ - b ⟨m, Nat.lt_succ_of_le hmq⟩ = (k : ℂ))
    (z : ℂ) {s : ℂ} (hs : ∀ r : ℤ, s ≠ b ⟨m, Nat.lt_succ_of_le hmq⟩ + (r : ℂ)) :
    meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z s =
      (-1 : ℂ) ^ k * meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z s := by
  set bₘ : ℂ := b ⟨m, Nat.lt_succ_of_le hmq⟩
  set aₙ : ℂ := a ⟨n, Nat.lt_succ_of_le hnp⟩
  rw [meijerGIntegrand_left_eq_common hnp hmq, meijerGIntegrand_right_eq_common hnp hmq]
  have han_eq : aₙ = bₘ + (k : ℂ) := by linear_combination hab
  have hshift := gamma_div_gamma_shift_nat k (z := 1 - aₙ + s) fun r hr ↦ by
    apply hs ((k : ℤ) - 1 + r)
    push_cast
    linear_combination hr + han_eq
  have hz1 : (1 - aₙ + s) + (k : ℂ) = 1 - bₘ + s := by rw [han_eq]; ring
  have hz2 : 1 - (1 - aₙ + s) = aₙ - s := by ring
  have hz3 : aₙ - s - (k : ℂ) = bₘ - s := by rw [han_eq]; ring
  rw [hz1, hz2, hz3] at hshift
  have hinv := congrArg Inv.inv hshift
  rw [inv_div, mul_inv, inv_div] at hinv
  have hsign : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
    rw [← inv_pow, show (-1 : ℂ)⁻¹ = -1 by norm_num]
  rw [hsign, div_eq_mul_inv, div_eq_mul_inv] at hinv
  calc meijerGCommonFactor m n p q hnp hmq a b z s *
          Complex.Gamma (1 - aₙ + s) * (Complex.Gamma (1 - bₘ + s))⁻¹
      = meijerGCommonFactor m n p q hnp hmq a b z s *
          (Complex.Gamma (1 - aₙ + s) * (Complex.Gamma (1 - bₘ + s))⁻¹) := by ring
    _ = meijerGCommonFactor m n p q hnp hmq a b z s *
          ((-1 : ℂ) ^ k * (Complex.Gamma (bₘ - s) * (Complex.Gamma (aₙ - s))⁻¹)) := by rw [hinv]
    _ = (-1 : ℂ) ^ k * (meijerGCommonFactor m n p q hnp hmq a b z s *
          Complex.Gamma (bₘ - s) * (Complex.Gamma (aₙ - s))⁻¹) := by ring

/-- When $s_0 = b_m + r$ with $r \ge k$ (where $a_n - b_m = k$), the ratio
$\Gamma(b_m - s) (\Gamma(a_n - s))^{-1}$ extends analytically across $s_0$ because the simple pole
of $\Gamma(b_m - s)$ cancels the simple zero of $(\Gamma(a_n - s))^{-1}$. -/
private lemma analyticAt_gamma_ratio_above {bₘ aₙ : ℂ} {k r : ℕ} (hab : aₙ - bₘ = (k : ℂ))
    (hrk : k ≤ r) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R (bₘ + (r : ℂ)) ∧
      (fun s ↦ Complex.Gamma (bₘ - s) * (Complex.Gamma (aₙ - s))⁻¹) =ᶠ[𝓝[≠] (bₘ + (r : ℂ))] R := by
  set s₀ : ℂ := bₘ + (r : ℂ)
  have han_eq : aₙ = bₘ + (k : ℂ) := by linear_combination hab
  refine ⟨fun s ↦ (-1 : ℂ) ^ k * Complex.Gamma (1 - aₙ + s) * (Complex.Gamma (1 - bₘ + s))⁻¹,
    ?_, ?_⟩
  · have hG1 : AnalyticAt ℂ (fun s ↦ Complex.Gamma (1 - aₙ + s)) s₀ := by
      refine AnalyticAt.comp (analyticAt_Gamma_of_ne_neg_nat fun v hv ↦ ?_)
        (analyticAt_const.add analyticAt_id)
      have hre := congrArg Complex.re hv
      change 1 - aₙ.re + s₀.re = -(v : ℝ) at hre
      have ha_re : aₙ.re = bₘ.re + (k : ℝ) := by
        rw [han_eq]; simp only [Complex.add_re, Complex.natCast_re]
      have hs₀_re : s₀.re = bₘ.re + (r : ℝ) := by
        simp only [s₀, Complex.add_re, Complex.natCast_re]
      rw [ha_re, hs₀_re] at hre
      have hkr : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hrk
      have hv0 : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
      linarith
    have hinvG : AnalyticAt ℂ (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) (1 - bₘ + s₀) := by
      simpa [one_div] using (Complex.differentiable_one_div_Gamma.analyticAt (1 - bₘ + s₀))
    have hG2 : AnalyticAt ℂ (fun s ↦ (Complex.Gamma (1 - bₘ + s))⁻¹) s₀ :=
      hinvG.comp_of_eq (analyticAt_const.add analyticAt_id) rfl
    exact (analyticAt_const.mul hG1).mul hG2
  · have hball : Metric.ball s₀ 1 ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ zero_lt_one
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with s hs hne
    have hne' : s ≠ s₀ := hne
    have hs_not_int : ∀ m' : ℤ, s ≠ bₘ + (m' : ℂ) := by
      intro m' hm'
      rcases eq_or_ne m' (r : ℤ) with rfl | hne_m
      · apply hne'; dsimp [s₀]; push_cast at hm'; exact hm'
      · rw [Metric.mem_ball, dist_eq_norm] at hs
        have hdiff : s - s₀ = ((m' - (r : ℤ) : ℤ) : ℂ) := by
          dsimp [s₀]; rw [hm']; push_cast; ring
        rw [hdiff, Complex.norm_intCast] at hs
        have h1 : (1 : ℝ) ≤ |((m' - (r : ℤ) : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne_m)
        linarith
    have hshift := gamma_div_gamma_shift_nat k (z := 1 - aₙ + s) fun m' hm' ↦ by
      apply hs_not_int ((k : ℤ) - 1 + m')
      push_cast; linear_combination hm' + han_eq
    have hz1 : (1 - aₙ + s) + (k : ℂ) = 1 - bₘ + s := by rw [han_eq]; ring
    have hz2 : 1 - (1 - aₙ + s) = aₙ - s := by ring
    have hz3 : aₙ - s - (k : ℂ) = bₘ - s := by rw [han_eq]; ring
    rw [hz1, hz2, hz3] at hshift
    have hinv := congrArg Inv.inv hshift
    rw [inv_div, mul_inv, inv_div] at hinv
    have hsign : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
      rw [← inv_pow, show (-1 : ℂ)⁻¹ = -1 by norm_num]
    rw [hsign, div_eq_mul_inv, div_eq_mul_inv] at hinv
    calc Complex.Gamma (bₘ - s) * (Complex.Gamma (aₙ - s))⁻¹
        = (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k *
            (Complex.Gamma (bₘ - s) * (Complex.Gamma (aₙ - s))⁻¹)) := by
          rw [← mul_assoc, ← mul_pow, show (-1 : ℂ) * -1 = 1 by norm_num, one_pow, one_mul]
      _ = (-1 : ℂ) ^ k * (Complex.Gamma (1 - aₙ + s) * (Complex.Gamma (1 - bₘ + s))⁻¹) := by
          rw [hinv]
      _ = (-1 : ℂ) ^ k * Complex.Gamma (1 - aₙ + s) * (Complex.Gamma (1 - bₘ + s))⁻¹ := by ring

private lemma residue_meijerGIntegrand_left_at_bridge {m n p q : ℕ} (hnp : n ≤ p) (hmq : m ≤ q)
    (a : Fin (p + 1) → ℂ) (b : Fin (q + 1) → ℂ) {k : ℕ}
    (hab : a ⟨n, Nat.lt_succ_of_le hnp⟩ - b ⟨m, Nat.lt_succ_of_le hmq⟩ = (k : ℂ))
    {z : ℂ} (hz : z ≠ 0) {ν : ℕ} (hν : ν < k)
    (hsep_b : ∀ (j : Fin m) (r : ℕ),
      b ⟨m, Nat.lt_succ_of_le hmq⟩ + (ν : ℂ) ≠ b ⟨j.1, by omega⟩ + (r : ℂ))
    (hsep_a : ∀ (j : Fin n) (r : ℕ),
      b ⟨m, Nat.lt_succ_of_le hmq⟩ + (ν : ℂ) ≠ a ⟨j.1, by omega⟩ - 1 - (r : ℂ)) :
    TauCeti.Contour.residue (meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z)
        (b ⟨m, Nat.lt_succ_of_le hmq⟩ + (ν : ℂ)) =
      meijerGContiguousTerm m n p q a b k z ν := by
  set bₘ : ℂ := b ⟨m, Nat.lt_succ_of_le hmq⟩
  set aₙ : ℂ := a ⟨n, Nat.lt_succ_of_le hnp⟩
  set c : ℂ := bₘ + (ν : ℂ)
  set r : ℕ := k - 1 - ν
  have hc_eq : c = aₙ - 1 - (r : ℂ) := by
    have hkν : ((k - 1 - ν : ℕ) : ℂ) = (k : ℂ) - 1 - (ν : ℂ) := by
      rw [Nat.cast_sub (by omega : ν ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    dsimp [c, r]
    rw [hkν]
    linear_combination -hab
  let H : ℂ → ℂ := fun s ↦ meijerGCommonFactor m n p q hnp hmq a b z s *
    (Complex.Gamma (1 - bₘ + s))⁻¹
  have hH_an : AnalyticAt ℂ H c := by
    have hzpow : AnalyticAt ℂ (fun w : ℂ ↦ z ^ w) c := by
      have heq : (fun w : ℂ ↦ z ^ w) = fun w : ℂ ↦ Complex.exp (Complex.log z * w) := by
        ext w; rw [Complex.cpow_def_of_ne_zero hz]
      rw [heq]; exact AnalyticAt.cexp (analyticAt_const.mul analyticAt_id)
    have hinvG : ∀ u : ℂ, AnalyticAt ℂ (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) u := fun u ↦ by
      simpa [one_div] using (Complex.differentiable_one_div_Gamma.analyticAt u)
    have hp1 : AnalyticAt ℂ (fun w : ℂ ↦ ∏ l : Fin m, Complex.Gamma (b ⟨l.1, by omega⟩ - w)) c :=
      Finset.analyticAt_fun_prod _ fun l _ ↦ AnalyticAt.comp
        (analyticAt_Gamma_of_ne_neg_nat fun v hv ↦ hsep_b l v (by linear_combination -hv))
        (analyticAt_const.sub analyticAt_id)
    have hp2 : AnalyticAt ℂ
        (fun w : ℂ ↦ ∏ l : Fin n, Complex.Gamma (1 - a ⟨l.1, by omega⟩ + w)) c :=
      Finset.analyticAt_fun_prod _ fun l _ ↦ AnalyticAt.comp
        (analyticAt_Gamma_of_ne_neg_nat fun v hv ↦ hsep_a l v (by linear_combination hv))
        (analyticAt_const.add analyticAt_id)
    have hp3 : AnalyticAt ℂ
        (fun w : ℂ ↦ ∏ l : Fin (q - m), (Complex.Gamma (1 - b ⟨m + 1 + l.1, by omega⟩ + w))⁻¹) c :=
      Finset.analyticAt_fun_prod _ fun l _ ↦
        (hinvG _).comp_of_eq (analyticAt_const.add analyticAt_id) rfl
    have hp4 : AnalyticAt ℂ
        (fun w : ℂ ↦ ∏ l : Fin (p - n), (Complex.Gamma (a ⟨n + 1 + l.1, by omega⟩ - w))⁻¹) c :=
      Finset.analyticAt_fun_prod _ fun l _ ↦
        (hinvG _).comp_of_eq (analyticAt_const.sub analyticAt_id) rfl
    have hbm : AnalyticAt ℂ (fun w : ℂ ↦ (Complex.Gamma (1 - bₘ + w))⁻¹) c :=
      (hinvG _).comp_of_eq (analyticAt_const.add analyticAt_id) rfl
    exact (hzpow.mul ((hp1.mul hp2).mul (hp3.mul hp4))).mul hbm
  have hI_eq : meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z =
      fun s ↦ H s * Complex.Gamma (1 - aₙ + s) := by
    ext s
    rw [meijerGIntegrand_left_eq_common hnp hmq]
    dsimp [H]; ring
  rw [hI_eq, hc_eq, residue_mul_Gamma_shift (hc_eq ▸ hH_an), ← hc_eq,
    meijerGContiguousTerm_of_le hnp hmq]
  have han_sub_c : aₙ - c = ((r : ℂ) + 1) := by
    rw [hc_eq]; ring
  have hfac : ((r.factorial : ℂ))⁻¹ = (Complex.Gamma (aₙ - c))⁻¹ := by
    rw [han_sub_c, Complex.Gamma_nat_eq_factorial]
  have hp_bq : (∏ l : Fin (q + 1 - m), (Complex.Gamma (1 - b ⟨m + l.1, by omega⟩ + c))⁻¹) =
      (Complex.Gamma (1 - bₘ + c))⁻¹ *
        ∏ l : Fin (q - m), (Complex.Gamma (1 - b ⟨m + 1 + l.1, by omega⟩ + c))⁻¹ :=
    split_fin_succ_prod hmq (fun idx ↦ (Complex.Gamma (1 - b idx + c))⁻¹)
  have hp_ap : (∏ l : Fin (p + 1 - n), (Complex.Gamma (a ⟨n + l.1, by omega⟩ - c))⁻¹) =
      (Complex.Gamma (aₙ - c))⁻¹ *
        ∏ l : Fin (p - n), (Complex.Gamma (a ⟨n + 1 + l.1, by omega⟩ - c))⁻¹ :=
    split_fin_succ_prod hnp (fun idx ↦ (Complex.Gamma (a idx - c))⁻¹)
  dsimp only [H, meijerGCommonFactor]
  rw [div_eq_mul_inv, hfac]
  change (z ^ c *
        (((∏ l : Fin m, Complex.Gamma (b ⟨l.1, by omega⟩ - c)) *
          ∏ l : Fin n, Complex.Gamma (1 - a ⟨l.1, by omega⟩ + c)) *
        ((∏ l : Fin (q - m), (Complex.Gamma (1 - b ⟨m + 1 + l.1, by omega⟩ + c))⁻¹) *
          ∏ l : Fin (p - n), (Complex.Gamma (a ⟨n + 1 + l.1, by omega⟩ - c))⁻¹)) *
        (Complex.Gamma (1 - bₘ + c))⁻¹) *
      ((-1 : ℂ) ^ r * (Complex.Gamma (aₙ - c))⁻¹) =
    (-1 : ℂ) ^ r *
      (((∏ l : Fin m, Complex.Gamma (b ⟨l.1, by omega⟩ - c)) *
        ∏ l : Fin n, Complex.Gamma (1 - a ⟨l.1, by omega⟩ + c)) *
      ((∏ l : Fin (q + 1 - m), (Complex.Gamma (1 - b ⟨m + l.1, by omega⟩ + c))⁻¹) *
        ∏ l : Fin (p + 1 - n), (Complex.Gamma (a ⟨n + l.1, by omega⟩ - c))⁻¹)) *
      z ^ c
  rw [hp_bq, hp_ap]
  ring

/-- Helper: every point `w : ℂ` has a punctured ball avoiding `bₘ + ℤ`. -/
private lemma exists_ball_avoiding_int_lattice (bₘ w : ℂ) :
    ∃ r_rad > (0 : ℝ), ∀ s ∈ Metric.ball w r_rad, s ≠ w → ∀ m' : ℤ, s ≠ bₘ + (m' : ℂ) := by
  by_cases hint : ∃ m' : ℤ, w = bₘ + (m' : ℂ)
  · obtain ⟨m₀, rfl⟩ := hint
    refine ⟨1 / 2, by norm_num, fun s hs hne m' hm' ↦ ?_⟩
    rcases eq_or_ne m' m₀ with rfl | hne_m
    · exact hne hm'
    · rw [Metric.mem_ball, dist_eq_norm] at hs
      have hdiff : s - (bₘ + (m₀ : ℂ)) = ((m' - m₀ : ℤ) : ℂ) := by rw [hm']; push_cast; ring
      rw [hdiff, Complex.norm_intCast] at hs
      have h1 : (1 : ℝ) ≤ |(m' - m₀ : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne_m)
      have hcast : ((m' - m₀ : ℤ) : ℝ) = (m' : ℝ) - (m₀ : ℝ) := by push_cast; rfl
      rw [hcast] at hs
      linarith
  · have hclosed : IsClosed {s : ℂ | ∃ m' : ℤ, s = bₘ + (m' : ℂ)} := by
      rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro u hu
      by_cases hu_im : (u - bₘ).im ≠ 0
      · refine ⟨|(u - bₘ).im|, abs_pos.mpr hu_im, fun v hv ⟨m', hm'⟩ ↦ ?_⟩
        rw [Metric.mem_ball, dist_eq_norm] at hv
        have him : (v - u).im = -(u - bₘ).im := by rw [hm']; simp
        have hle := (Complex.abs_im_le_norm (v - u)).trans_lt hv
        rw [him, abs_neg] at hle; exact lt_irrefl _ hle
      · push Not at hu_im
        set x : ℝ := (u - bₘ).re
        have hx_not_int : ∀ m' : ℤ, x ≠ (m' : ℝ) := fun m' hm' ↦ hu ⟨m', by
          apply Complex.ext
          · simp only [Complex.add_re, Complex.intCast_re]
            dsimp [x] at hm'; linarith
          · simp only [Complex.add_im, Complex.intCast_im, add_zero]
            simp only [Complex.sub_im] at hu_im; linarith⟩
        let ε : ℝ := min (x - Int.floor x) (Int.floor x + 1 - x)
        have hε : 0 < ε :=
          lt_min (sub_pos.mpr (lt_of_le_of_ne (Int.floor_le x) (hx_not_int _).symm))
            (sub_pos.mpr (Int.lt_floor_add_one x))
        refine ⟨ε, hε, fun v hv ⟨m', hm'⟩ ↦ ?_⟩
        rw [Metric.mem_ball, dist_eq_norm] at hv
        have hre_lt : |v.re - u.re| < ε := (Complex.abs_re_le_norm (v - u)).trans_lt hv
        have hv_re : v.re - bₘ.re = (m' : ℝ) := by rw [hm']; simp
        have hdiff : |(m' : ℝ) - x| < ε := by
          have : v.re - u.re = (m' : ℝ) - x := by dsimp [x]; linarith
          rwa [← this]
        rcases le_or_gt m' (Int.floor x) with hm_le | hm_gt
        · have hm_real : (m' : ℝ) ≤ Int.floor x := Int.cast_le.mpr hm_le
          have hlt1 := hdiff.trans_le (min_le_left _ _)
          rw [abs_of_nonpos (by linarith [Int.floor_le x])] at hlt1; linarith
        · have hm_ge : Int.floor x + 1 ≤ m' := hm_gt
          have hm_real : (Int.floor x : ℝ) + 1 ≤ (m' : ℝ) := by exact_mod_cast hm_ge
          have hlt2 := hdiff.trans_le (min_le_right _ _)
          rw [abs_of_nonneg (by linarith [Int.lt_floor_add_one x])] at hlt2; linarith
    obtain ⟨r_rad, hr_pos, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl w hint
    exact ⟨r_rad, hr_pos, fun s hs _ m' hm' ↦ hball hs ⟨m', hm'⟩⟩

/-- Equality of residues at every point $w \in \mathbb{C}$ via `\eqref{eq:Gamma identity}` on the
punctured unit ball: $\mathrm{Res}_w I_1 = (-1)^k \mathrm{Res}_w I_2$. -/
private lemma residue_meijerGIntegrand_left_eq_sign_mul_right {m n p q : ℕ}
    (hnp : n ≤ p) (hmq : m ≤ q) (a : Fin (p + 1) → ℂ) (b : Fin (q + 1) → ℂ) {k : ℕ}
    (hab : a ⟨n, Nat.lt_succ_of_le hnp⟩ - b ⟨m, Nat.lt_succ_of_le hmq⟩ = (k : ℂ))
    (z w : ℂ) :
    TauCeti.Contour.residue (meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z) w =
      (-1 : ℂ) ^ k *
        TauCeti.Contour.residue (meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z) w := by
  obtain ⟨r_rad, hr_pos, hball⟩ :=
    exists_ball_avoiding_int_lattice (b ⟨m, Nat.lt_succ_of_le hmq⟩) w
  have heq_ne : meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z =ᶠ[𝓝[≠] w]
      fun s ↦ (-1 : ℂ) ^ k * meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z s := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds w hr_pos), self_mem_nhdsWithin]
      with s hs hne
    exact meijerGIntegrand_left_eq_sign_mul_right hnp hmq a b hab z (hball s hs hne)
  rw [TauCeti.Contour.residue_congr_nhdsNE heq_ne, TauCeti.Contour.residue_const_mul]

/-- **Proposition A.1 (`\label{prop:Meijer G identity}`, Eq. `\eqref{eq:Meijer G identity}`)**:
Let $n \le p$, $m \le q$, and let
$\mathbf{a} : \mathrm{Fin}(p + 1) \to \mathbb{C}$,
$\mathbf{b} : \mathrm{Fin}(q + 1) \to \mathbb{C}$ satisfy the pole-separation condition for all
other numerator pairs (`a_l - b_j ∉ ℕ₊` for `l ≤ n`, `j ≤ m` except `(l, j) = (n, m)`), while
$a_n - b_m = k \in \mathbb{N}$ ($k$ a nonnegative integer, including $k = 0$ where the sum is
empty). For every $z \in \mathbb{C}$ in the full convergence domain `IsMeijerGDomain` (covering the
sectorial Mellin--Barnes regime and both loop-contour regimes),
$$G^{m, n+1}_{p+1, q+1}(\mathbf{a}; \mathbf{b} \mid z)
  - (-1)^k G^{m+1, n}_{p+1, q+1}(\mathbf{a}; \mathbf{b} \mid z)
  = \sum_{\nu = 0}^{k - 1}
      \text{meijerGContiguousTerm}(m, n, p, q, \mathbf{a}, \mathbf{b}, k, z, \nu).$$ -/
theorem meijerG_sub_contiguous {m n p q : ℕ} (hnp : n ≤ p) (hmq : m ≤ q)
    (a : Fin (p + 1) → ℂ) (b : Fin (q + 1) → ℂ) {k : ℕ}
    (hab : a ⟨n, Nat.lt_succ_of_le hnp⟩ - b ⟨m, Nat.lt_succ_of_le hmq⟩ = (k : ℂ))
    (hsep_bm : ∀ (l : Fin n) (r : ℕ),
      a ⟨l.1, by omega⟩ - b ⟨m, Nat.lt_succ_of_le hmq⟩ ≠ ((r + 1 : ℕ) : ℂ))
    (hsep_an : ∀ (j : Fin m) (r : ℕ),
      a ⟨n, Nat.lt_succ_of_le hnp⟩ - b ⟨j.1, by omega⟩ ≠ ((r + 1 : ℕ) : ℂ))
    {z : ℂ} (hdom : IsMeijerGDomain m (n + 1) (p + 1) (q + 1) z) :
    meijerG m (n + 1) (p + 1) (q + 1) a b z -
        (-1 : ℂ) ^ k * meijerG (m + 1) n (p + 1) (q + 1) a b z =
      ∑ ν ∈ Finset.range k, meijerGContiguousTerm m n p q a b k z ν := by
  classical
  obtain ⟨hz, hreg⟩ := isMeijerGDomain_iff.mp (isMeijerGDomain_succ_left_iff.mp hdom)
  set bₘ : ℂ := b ⟨m, Nat.lt_succ_of_le hmq⟩
  set aₙ : ℂ := a ⟨n, Nat.lt_succ_of_le hnp⟩
  have hnp1_l : n + 1 ≤ p + 1 := Nat.succ_le_succ hnp
  have hmq1_l : m ≤ q + 1 := Nat.le_succ_of_le hmq
  have hnp1_r : n ≤ p + 1 := Nat.le_succ_of_le hnp
  have hmq1_r : m + 1 ≤ q + 1 := Nat.succ_le_succ hmq
  have hbridge_not_b : ∀ {ν : ℕ}, ν < k → ∀ (j : Fin m) (r : ℕ),
      bₘ + (ν : ℂ) ≠ b ⟨j.1, by omega⟩ + (r : ℂ) := by
    intro ν hν j r heq
    apply hsep_an j (k - 1 - ν + r)
    have hkν : ((k - 1 - ν : ℕ) : ℂ) = (k : ℂ) - 1 - (ν : ℂ) := by
      rw [Nat.cast_sub (by omega : ν ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    push_cast
    rw [hkν]
    linear_combination hab + heq
  have hbridge_not_a : ∀ {ν : ℕ}, ν < k → ∀ (l : Fin n) (r : ℕ),
      bₘ + (ν : ℂ) ≠ a ⟨l.1, by omega⟩ - 1 - (r : ℂ) := by
    intro ν _ l r heq
    apply hsep_bm l (ν + r)
    push_cast; linear_combination -heq
  have hres_right_above : ∀ (r : ℕ), k ≤ r →
      (∀ (j : Fin m) (r' : ℕ), bₘ + (r : ℂ) ≠ b ⟨j.1, by omega⟩ + (r' : ℂ)) →
      TauCeti.Contour.residue (meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z)
        (bₘ + (r : ℂ)) = 0 := by
    intro r hrk hnot_b
    set s₀ : ℂ := bₘ + (r : ℂ)
    obtain ⟨R, hR_an, hR_eq⟩ := analyticAt_gamma_ratio_above hab hrk
    have hnot_a : ∀ (l : Fin n) (r' : ℕ), s₀ ≠ a ⟨l.1, by omega⟩ - 1 - (r' : ℂ) := by
      intro l r' heq
      apply hsep_bm l (r + r')
      dsimp [s₀] at heq; push_cast; linear_combination -heq
    have hCF_an : AnalyticAt ℂ (meijerGCommonFactor m n p q hnp hmq a b z) s₀ := by
      have hzpow : AnalyticAt ℂ (fun w : ℂ ↦ z ^ w) s₀ := by
        have heq : (fun w : ℂ ↦ z ^ w) = fun w : ℂ ↦ Complex.exp (Complex.log z * w) := by
          ext w; rw [Complex.cpow_def_of_ne_zero hz]
        rw [heq]; exact AnalyticAt.cexp (analyticAt_const.mul analyticAt_id)
      have hinvG : ∀ u : ℂ, AnalyticAt ℂ (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) u := fun u ↦ by
        simpa [one_div] using (Complex.differentiable_one_div_Gamma.analyticAt u)
      have hp1 : AnalyticAt ℂ (fun w : ℂ ↦ ∏ l : Fin m, Complex.Gamma (b ⟨l.1, by omega⟩ - w)) s₀ :=
        Finset.analyticAt_fun_prod _ fun l _ ↦ AnalyticAt.comp
          (analyticAt_Gamma_of_ne_neg_nat fun v hv ↦ hnot_b l v (by linear_combination -hv))
          (analyticAt_const.sub analyticAt_id)
      have hp2 : AnalyticAt ℂ
          (fun w : ℂ ↦ ∏ l : Fin n, Complex.Gamma (1 - a ⟨l.1, by omega⟩ + w)) s₀ :=
        Finset.analyticAt_fun_prod _ fun l _ ↦ AnalyticAt.comp
          (analyticAt_Gamma_of_ne_neg_nat fun v hv ↦ hnot_a l v (by linear_combination hv))
          (analyticAt_const.add analyticAt_id)
      have hp3 : AnalyticAt ℂ (fun w : ℂ ↦
          ∏ l : Fin (q - m), (Complex.Gamma (1 - b ⟨m + 1 + l.1, by omega⟩ + w))⁻¹) s₀ :=
        Finset.analyticAt_fun_prod _ fun l _ ↦
          (hinvG _).comp_of_eq (analyticAt_const.add analyticAt_id) rfl
      have hp4 : AnalyticAt ℂ (fun w : ℂ ↦
          ∏ l : Fin (p - n), (Complex.Gamma (a ⟨n + 1 + l.1, by omega⟩ - w))⁻¹) s₀ :=
        Finset.analyticAt_fun_prod _ fun l _ ↦
          (hinvG _).comp_of_eq (analyticAt_const.sub analyticAt_id) rfl
      exact hzpow.mul ((hp1.mul hp2).mul (hp3.mul hp4))
    have hI2_eq : meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z =ᶠ[𝓝[≠] s₀]
        fun s ↦ meijerGCommonFactor m n p q hnp hmq a b z s * R s := by
      filter_upwards [hR_eq] with s hs
      rw [meijerGIntegrand_right_eq_common hnp hmq, mul_assoc, hs]
    rw [TauCeti.Contour.residue_congr_nhdsNE hI2_eq]
    exact TauCeti.Contour.residue_eq_zero_of_analyticAt (hCF_an.mul hR_an)
  let B_fin : Finset ℂ := (Finset.range k).image fun ν : ℕ ↦ bₘ + (ν : ℂ)
  rcases hreg with ⟨hsec_idx, hsec⟩ | ⟨hloop_idx, hloop_or⟩
  · have hsec_idx' : (p + 1) + (q + 1) < 2 * (m + (n + 1)) := by omega
    have hsec_idx'' : (p + 1) + (q + 1) < 2 * ((m + 1) + n) := by omega
    have hsec' : |z.arg| < (((m : ℝ) + ((n + 1 : ℕ) : ℝ)) -
        (((p + 1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ)) / 2) * Real.pi := by
      push_cast; convert hsec using 2; ring
    have hsec'' : |z.arg| < ((((m + 1 : ℕ) : ℝ) + (n : ℝ)) -
        (((p + 1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ)) / 2) * Real.pi := by
      push_cast; convert hsec using 2; ring
    let L_top : ℝ := max (∑ i : Fin (p + 1), |(a i - 1).re|) (|bₘ.re| + (k : ℝ))
    let bad : Set ℝ := {x : ℝ | (∃ (j : Fin (q + 1)) (r : ℕ), x = (b j + (r : ℂ)).re) ∨
      ∃ m' : ℤ, x = (bₘ + (m' : ℂ)).re}
    have hbad_cnt : bad.Countable := by
      have h1 : {x : ℝ | ∃ (j : Fin (q + 1)) (r : ℕ), x = (b j + (r : ℂ)).re}.Countable := by
        refine (countable_iUnion fun j : Fin (q + 1) ↦
          countable_iUnion fun r : ℕ ↦ countable_singleton ((b j + (r : ℂ)).re)).mono ?_
        rintro x ⟨j, r, rfl⟩; exact mem_iUnion₂.mpr ⟨j, r, rfl⟩
      have h2 : {x : ℝ | ∃ m' : ℤ, x = (bₘ + (m' : ℂ)).re}.Countable := by
        refine (countable_iUnion fun m' : ℤ ↦ countable_singleton ((bₘ + (m' : ℂ)).re)).mono ?_
        rintro x ⟨m', rfl⟩; exact mem_iUnion.mpr ⟨m', rfl⟩
      exact h1.union h2
    have hmeas : volume (Ioo L_top (L_top + 1) \ bad) ≠ 0 := by
      rw [measure_sdiff_null (hbad_cnt.measure_zero volume), Real.volume_Ioo]; simp
    obtain ⟨σ, hσI, hσ_not_bad⟩ := nonempty_of_measure_ne_zero hmeas
    have hσ_gt_a : ∀ i : Fin (p + 1), (a i - 1).re < σ := fun i ↦ by
      have h1 : (a i - 1).re ≤ ∑ l : Fin (p + 1), |(a l - 1).re| :=
        (le_abs_self _).trans
          (Finset.single_le_sum (f := fun l : Fin (p + 1) ↦ |(a l - 1).re|)
            (fun l _ ↦ abs_nonneg _) (Finset.mem_univ i))
      have h2 : ∑ l : Fin (p + 1), |(a l - 1).re| ≤ L_top := le_max_left _ _
      linarith [hσI.1]
    have hσ_gt_bk : (bₘ + (k : ℂ)).re < σ := by
      have h1 : (bₘ + (k : ℂ)).re ≤ |bₘ.re| + (k : ℝ) := by
        simp only [Complex.add_re, Complex.natCast_re]; linarith [le_abs_self bₘ.re]
      linarith [le_max_right (∑ i : Fin (p + 1), |(a i - 1).re|) (|bₘ.re| + (k : ℝ)), hσI.1]
    have hσ_ne_b : ∀ (j : Fin (q + 1)) (r : ℕ), σ ≠ (b j + (r : ℂ)).re :=
      fun j r heq ↦ hσ_not_bad (Or.inl ⟨j, r, heq⟩)
    have hσ_ne_bm : ∀ m' : ℤ, σ ≠ (bₘ + (m' : ℂ)).re :=
      fun m' heq ↦ hσ_not_bad (Or.inr ⟨m', heq⟩)
    rw [meijerG_eq_shiftedVertical hnp1_l hmq1_l hsec_idx' a b hz hsec'
        (fun l ↦ hσ_gt_a ⟨l.1, by omega⟩) (fun j r ↦ hσ_ne_b ⟨j.1, by omega⟩ r),
      meijerG_eq_shiftedVertical hnp1_r hmq1_r hsec_idx'' a b hz hsec''
        (fun l ↦ hσ_gt_a ⟨l.1, by omega⟩) (fun j r ↦ hσ_ne_b ⟨j.1, by omega⟩ r)]
    have hint_eq : (∫ t : ℝ, meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z
          ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        (-1 : ℂ) ^ k * ∫ t : ℝ, meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z
          ((σ : ℂ) + (t : ℂ) * Complex.I) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      exact meijerGIntegrand_left_eq_sign_mul_right hnp hmq a b hab z fun m' hm' ↦
        hσ_ne_bm m' (by simpa using congrArg Complex.re hm')
    rw [hint_eq]
    set P₁ : Finset ℂ := meijerGRightPolesBelow m (q + 1) b σ
    set P₂ : Finset ℂ := meijerGRightPolesBelow (m + 1) (q + 1) b σ
    have hP₁_sub : P₁ ⊆ P₂ := by
      intro w hw
      rw [mem_meijerGRightPolesBelow_iff hmq1_l] at hw
      rw [mem_meijerGRightPolesBelow_iff hmq1_r]
      obtain ⟨⟨j, r, rfl⟩, hre⟩ := hw
      exact ⟨⟨⟨j.1, by omega⟩, r, rfl⟩, hre⟩
    have hsum_P₂ : (-1 : ℂ) ^ k *
        (∑ w ∈ P₂, TauCeti.Contour.residue
          (meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z) w) =
        (∑ w ∈ P₁, TauCeti.Contour.residue
          (meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z) w) +
        ∑ w ∈ P₂ \ P₁, TauCeti.Contour.residue
          (meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z) w := by
      rw [Finset.mul_sum]
      have hcongr : ∑ w ∈ P₂, (-1 : ℂ) ^ k *
            TauCeti.Contour.residue (meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z) w =
          ∑ w ∈ P₂,
            TauCeti.Contour.residue (meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z) w :=
        Finset.sum_congr rfl fun w _ ↦
          (residue_meijerGIntegrand_left_eq_sign_mul_right hnp hmq a b hab z w).symm
      rw [hcongr, ← Finset.sum_sdiff hP₁_sub, add_comm]
    have hB_sub : B_fin ⊆ P₂ \ P₁ := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨ν, hν_mem, rfl⟩
      have hν : ν < k := Finset.mem_range.mp hν_mem
      rw [Finset.mem_sdiff, mem_meijerGRightPolesBelow_iff hmq1_r,
        mem_meijerGRightPolesBelow_iff hmq1_l]
      have hre_lt : (bₘ + (ν : ℂ)).re < σ := by
        simp only [Complex.add_re, Complex.natCast_re] at hσ_gt_bk ⊢
        have : (ν : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hν
        linarith
      refine ⟨⟨⟨⟨m, Nat.lt_succ_self m⟩, ν, rfl⟩, hre_lt⟩, ?_⟩
      rintro ⟨⟨j, r, heq⟩, _⟩
      exact hbridge_not_b hν j r heq
    have hzero_outside : ∀ w ∈ (P₂ \ P₁) \ B_fin,
        TauCeti.Contour.residue (meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z) w = 0 := by
      intro w hw
      rw [Finset.mem_sdiff, Finset.mem_sdiff, mem_meijerGRightPolesBelow_iff hmq1_r,
        mem_meijerGRightPolesBelow_iff hmq1_l] at hw
      obtain ⟨⟨⟨⟨j, r, rfl⟩, hre⟩, hnot_P₁⟩, hnot_B⟩ := hw
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.2) with hj_lt | hj_eq
      · exfalso; exact hnot_P₁ ⟨⟨⟨j.1, hj_lt⟩, r, rfl⟩, hre⟩
      · have hbm_eq : b ⟨j.1, lt_of_lt_of_le j.2 hmq1_r⟩ = bₘ := by
          dsimp [bₘ]; congr 1; ext; exact hj_eq
        rw [hbm_eq] at hnot_P₁ hnot_B hre ⊢
        have hrk : k ≤ r := by
          by_contra hlt
          exact hnot_B (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (not_le.mp hlt), rfl⟩)
        rw [residue_meijerGIntegrand_left_eq_sign_mul_right hnp hmq a b hab z,
          hres_right_above r hrk (fun j' r' heq ↦ hnot_P₁ ⟨⟨j', r', heq⟩, hre⟩), mul_zero]
    have hsum_diff : ∑ w ∈ P₂ \ P₁,
          TauCeti.Contour.residue (meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z) w =
        ∑ ν ∈ Finset.range k, meijerGContiguousTerm m n p q a b k z ν := by
      rw [← Finset.sum_sdiff hB_sub, Finset.sum_eq_zero hzero_outside, zero_add]
      have hinj : Set.InjOn (fun ν : ℕ ↦ bₘ + (ν : ℂ)) (Finset.range k) := by
        intro ν₁ _ ν₂ _ heq
        exact Nat.cast_injective (add_left_cancel heq)
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun ν hν ↦ ?_
      exact residue_meijerGIntegrand_left_at_bridge hnp hmq a b hab hz (Finset.mem_range.mp hν)
        (hbridge_not_b (Finset.mem_range.mp hν)) (hbridge_not_a (Finset.mem_range.mp hν))
    calc ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ((-1 : ℂ) ^ k *
            ∫ t : ℝ, meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z
              ((σ : ℂ) + (t : ℂ) * Complex.I)) -
          ∑ w ∈ P₁, TauCeti.Contour.residue (meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z) w -
          (-1 : ℂ) ^ k * (((2 * Real.pi : ℝ)⁻¹ : ℂ) *
            (∫ t : ℝ, meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z
              ((σ : ℂ) + (t : ℂ) * Complex.I)) -
          ∑ w ∈ P₂, TauCeti.Contour.residue (meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z) w)
        = (-1 : ℂ) ^ k *
            ∑ w ∈ P₂, TauCeti.Contour.residue (meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z) w -
          ∑ w ∈ P₁, TauCeti.Contour.residue
            (meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z) w := by ring
      _ = ∑ w ∈ P₂ \ P₁,
            TauCeti.Contour.residue (meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z) w := by
          rw [hsum_P₂]; ring
      _ = ∑ ν ∈ Finset.range k, meijerGContiguousTerm m n p q a b k z ν := hsum_diff
  · have hloop_l : 2 * (m + (n + 1)) ≤ (p + 1) + (q + 1) := by omega
    have hloop_r : 2 * ((m + 1) + n) ≤ (p + 1) + (q + 1) := by omega
    let f₁ : ℂ → ℂ := fun w ↦
      TauCeti.Contour.residue (meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z) w
    let f₂ : ℂ → ℂ := fun w ↦
      TauCeti.Contour.residue (meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z) w
    have hsplit : (p < q ∨ (p = q ∧ ‖z‖ < 1)) ∨ (q < p ∨ (p = q ∧ 1 < ‖z‖)) := by
      rcases hloop_or with hpq | hqp | ⟨rfl, hne1⟩
      · exact Or.inl (Or.inl hpq)
      · exact Or.inr (Or.inl hqp)
      · rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
        · exact Or.inl (Or.inr ⟨rfl, hlt1⟩)
        · exact Or.inr (Or.inr ⟨rfl, hgt1⟩)
    rcases hsplit with hright | hleft
    · have hright1 : p + 1 < q + 1 ∨ (p + 1 = q + 1 ∧ ‖z‖ < 1) := by
        rcases hright with h | ⟨rfl, h⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨rfl, h⟩
      rw [meijerG_of_rightLoop hnp1_l hmq1_l hloop_l a b hright1,
        meijerG_of_rightLoop hnp1_r hmq1_r hloop_r a b hright1]
      let R₁ : Set ℂ := meijerGRightPoleSet m (q + 1) b
      let R₂ : Set ℂ := meijerGRightPoleSet (m + 1) (q + 1) b
      have hR_sub : R₁ ⊆ R₂ := fun w hw ↦ by
        rw [mem_meijerGRightPoleSet_iff hmq1_l] at hw
        rw [mem_meijerGRightPoleSet_iff hmq1_r]
        obtain ⟨j, r, rfl⟩ := hw
        exact ⟨⟨j.1, by omega⟩, r, rfl⟩
      have hsum_R₁ : Summable (R₁.indicator f₁) :=
        summable_subtype_iff_indicator.mp
          (summable_residue_meijerGRightPoleSet hnp1_l hmq1_l a b hz hright1)
      have hsum_R₂ : Summable (R₂.indicator f₁) := by
        have h2 := (summable_subtype_iff_indicator.mp
          (summable_residue_meijerGRightPoleSet hnp1_r hmq1_r a b hz hright1)).mul_left
            ((-1 : ℂ) ^ k)
        refine h2.congr fun w ↦ ?_
        change (-1 : ℂ) ^ k * R₂.indicator f₂ w = R₂.indicator f₁ w
        by_cases hw : w ∈ R₂
        · simp only [Set.indicator_of_mem hw]
          exact (residue_meijerGIntegrand_left_eq_sign_mul_right hnp hmq a b hab z w).symm
        · simp only [Set.indicator_of_notMem hw, mul_zero]
      have hB_sub_R : ∀ w ∈ B_fin, w ∈ R₂ ∧ w ∉ R₁ := fun w hw ↦ by
        rcases Finset.mem_image.mp hw with ⟨ν, hν_mem, rfl⟩
        have hν : ν < k := Finset.mem_range.mp hν_mem
        rw [mem_meijerGRightPoleSet_iff hmq1_r, mem_meijerGRightPoleSet_iff hmq1_l]
        refine ⟨⟨⟨m, Nat.lt_succ_self m⟩, ν, rfl⟩, ?_⟩
        rintro ⟨j, r, heq⟩
        exact hbridge_not_b hν j r heq
      have hzero : ∀ w ∉ B_fin, R₂.indicator f₁ w - R₁.indicator f₁ w = 0 := fun w hwB ↦ by
        by_cases hw₂ : w ∈ R₂
        · by_cases hw₁ : w ∈ R₁
          · simp [hw₂, hw₁]
          · simp only [Set.indicator_of_mem hw₂, Set.indicator_of_notMem hw₁, sub_zero]
            rw [mem_meijerGRightPoleSet_iff hmq1_r] at hw₂
            rw [mem_meijerGRightPoleSet_iff hmq1_l] at hw₁
            obtain ⟨j, r, rfl⟩ := hw₂
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.2) with hj_lt | hj_eq
            · exact absurd ⟨⟨j.1, hj_lt⟩, r, rfl⟩ hw₁
            · have hbm_eq : b ⟨j.1, lt_of_lt_of_le j.2 hmq1_r⟩ = bₘ := by
                dsimp [bₘ]; congr 1; ext; exact hj_eq
              rw [hbm_eq] at hw₁ hwB ⊢
              have hrk : k ≤ r := by
                by_contra hlt
                exact hwB (Finset.mem_image.mpr
                  ⟨r, Finset.mem_range.mpr (not_le.mp hlt), rfl⟩)
              dsimp only [f₁]
              rw [residue_meijerGIntegrand_left_eq_sign_mul_right hnp hmq a b hab z,
                hres_right_above r hrk (fun j' r' heq ↦ hw₁ ⟨j', r', heq⟩), mul_zero]
        · have hw₁ : w ∉ R₁ := fun h ↦ hw₂ (hR_sub h)
          simp [hw₂, hw₁]
      have hLHS : (-∑' w : R₁, f₁ w.1) - (-1 : ℂ) ^ k * (-∑' w : R₂, f₂ w.1) =
          (∑' w : ℂ, R₂.indicator f₁ w) - (∑' w : ℂ, R₁.indicator f₁ w) := by
        rw [tsum_subtype R₁ f₁, tsum_subtype R₂ f₂, mul_neg, ← tsum_mul_left]
        have heq_R₂ : (∑' w : ℂ, (-1 : ℂ) ^ k * R₂.indicator f₂ w) =
            ∑' w : ℂ, R₂.indicator f₁ w := by
          congr 1; ext w
          by_cases hw : w ∈ R₂
          · simp only [Set.indicator_of_mem hw]
            exact (residue_meijerGIntegrand_left_eq_sign_mul_right hnp hmq a b hab z w).symm
          · simp only [Set.indicator_of_notMem hw, mul_zero]
        rw [heq_R₂]
        ring
      rw [hLHS, ← hsum_R₂.tsum_sub hsum_R₁, tsum_eq_sum hzero]
      have hsum_B : ∑ w ∈ B_fin, (R₂.indicator f₁ w - R₁.indicator f₁ w) = ∑ w ∈ B_fin, f₁ w := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        obtain ⟨hw₂, hw₁⟩ := hB_sub_R w hw
        simp [hw₂, hw₁]
      rw [hsum_B]
      have hinj : Set.InjOn (fun ν : ℕ ↦ bₘ + (ν : ℂ)) (Finset.range k) := by
        intro ν₁ _ ν₂ _ heq
        exact Nat.cast_injective (add_left_cancel heq)
      dsimp only [B_fin]
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun ν hν ↦ ?_
      exact residue_meijerGIntegrand_left_at_bridge hnp hmq a b hab hz (Finset.mem_range.mp hν)
        (hbridge_not_b (Finset.mem_range.mp hν)) (hbridge_not_a (Finset.mem_range.mp hν))
    · have hleft1 : q + 1 < p + 1 ∨ (p + 1 = q + 1 ∧ 1 < ‖z‖) := by
        rcases hleft with h | ⟨rfl, h⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨rfl, h⟩
      rw [meijerG_of_leftLoop hnp1_l hmq1_l hloop_l a b hleft1,
        meijerG_of_leftLoop hnp1_r hmq1_r hloop_r a b hleft1]
      let L₁ : Set ℂ := meijerGLeftPoleSet (n + 1) (p + 1) a
      let L₂ : Set ℂ := meijerGLeftPoleSet n (p + 1) a
      have hL_sub : L₂ ⊆ L₁ := fun w hw ↦ by
        rw [mem_meijerGLeftPoleSet_iff hnp1_r] at hw
        rw [mem_meijerGLeftPoleSet_iff hnp1_l]
        obtain ⟨l, r, rfl⟩ := hw
        exact ⟨⟨l.1, by omega⟩, r, rfl⟩
      have hsum_L₁ : Summable (L₁.indicator f₁) :=
        summable_subtype_iff_indicator.mp
          (summable_residue_meijerGLeftPoleSet hnp1_l hmq1_l a b hz hleft1)
      have hsum_L₂ : Summable (L₂.indicator f₁) := by
        have h2 := (summable_subtype_iff_indicator.mp
          (summable_residue_meijerGLeftPoleSet hnp1_r hmq1_r a b hz hleft1)).mul_left
            ((-1 : ℂ) ^ k)
        refine h2.congr fun w ↦ ?_
        change (-1 : ℂ) ^ k * L₂.indicator f₂ w = L₂.indicator f₁ w
        by_cases hw : w ∈ L₂
        · simp only [Set.indicator_of_mem hw]
          exact (residue_meijerGIntegrand_left_eq_sign_mul_right hnp hmq a b hab z w).symm
        · simp only [Set.indicator_of_notMem hw, mul_zero]
      have hB_sub_L : ∀ w ∈ B_fin, w ∈ L₁ ∧ w ∉ L₂ := fun w hw ↦ by
        rcases Finset.mem_image.mp hw with ⟨ν, hν_mem, rfl⟩
        have hν : ν < k := Finset.mem_range.mp hν_mem
        rw [mem_meijerGLeftPoleSet_iff hnp1_l, mem_meijerGLeftPoleSet_iff hnp1_r]
        refine ⟨⟨⟨n, Nat.lt_succ_self n⟩, k - 1 - ν, ?_⟩, ?_⟩
        · have hkν : ((k - 1 - ν : ℕ) : ℂ) = (k : ℂ) - 1 - (ν : ℂ) := by
            rw [Nat.cast_sub (by omega : ν ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          rw [hkν]; dsimp [aₙ, bₘ]; linear_combination -hab
        · rintro ⟨l, r, heq⟩
          exact hbridge_not_a hν l r heq
      have hzero : ∀ w ∉ B_fin, L₁.indicator f₁ w - L₂.indicator f₁ w = 0 := fun w hwB ↦ by
        by_cases hw₁ : w ∈ L₁
        · by_cases hw₂ : w ∈ L₂
          · simp [hw₁, hw₂]
          · simp only [Set.indicator_of_mem hw₁, Set.indicator_of_notMem hw₂, sub_zero]
            rw [mem_meijerGLeftPoleSet_iff hnp1_l] at hw₁
            rw [mem_meijerGLeftPoleSet_iff hnp1_r] at hw₂
            obtain ⟨l, r, rfl⟩ := hw₁
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l.2) with hl_lt | hl_eq
            · exact absurd ⟨⟨l.1, hl_lt⟩, r, rfl⟩ hw₂
            · have han_eq : a ⟨l.1, lt_of_lt_of_le l.2 hnp1_l⟩ = aₙ := by
                dsimp [aₙ]; congr 1; ext; exact hl_eq
              rw [han_eq] at hw₂ hwB ⊢
              have hrk : k ≤ r := by
                by_contra hlt
                have hlt' : r < k := not_le.mp hlt
                refine hwB (Finset.mem_image.mpr
                  ⟨k - 1 - r, Finset.mem_range.mpr (by omega), ?_⟩)
                have hk_r : ((k - 1 - r : ℕ) : ℂ) = (k : ℂ) - 1 - (r : ℂ) := by
                  rw [Nat.cast_sub (by omega : r ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k),
                    Nat.cast_one]
                rw [hk_r]; dsimp [bₘ, aₙ]; linear_combination -hab
              have hf₂0 : f₂ (aₙ - 1 - (r : ℂ)) = 0 := by
                refine TauCeti.Contour.residue_eq_zero_of_analyticAt
                  (analyticAt_meijerGIntegrand hnp1_r hmq1_r a b hz ?_ ?_)
                · intro j r' heq
                  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.2) with hj_lt | hj_eq
                  · apply hsep_an ⟨j.1, hj_lt⟩ (r + r')
                    push_cast; linear_combination heq
                  · have hbm_eq : b ⟨j.1, lt_of_lt_of_le j.2 hmq1_r⟩ = bₘ := by
                      dsimp [bₘ]; congr 1; ext; exact hj_eq
                    rw [hbm_eq] at heq
                    have hre_eq := congrArg Complex.re heq
                    have ha_re : aₙ.re = bₘ.re + (k : ℝ) := by
                      have := congrArg Complex.re hab
                      simp only [Complex.sub_re, Complex.natCast_re] at this
                      linarith
                    simp only [Complex.add_re, Complex.sub_re, Complex.one_re,
                      Complex.natCast_re] at hre_eq
                    have hkr : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hrk
                    linarith [Nat.cast_nonneg (α := ℝ) r']
                · intro l' r' heq; exact hw₂ ⟨l', r', heq⟩
              dsimp only [f₁, f₂] at hf₂0 ⊢
              rw [residue_meijerGIntegrand_left_eq_sign_mul_right hnp hmq a b hab z, hf₂0, mul_zero]
        · have hw₂ : w ∉ L₂ := fun h ↦ hw₁ (hL_sub h)
          simp [hw₁, hw₂]
      have hLHS : (∑' w : L₁, f₁ w.1) - (-1 : ℂ) ^ k * (∑' w : L₂, f₂ w.1) =
          (∑' w : ℂ, L₁.indicator f₁ w) - (∑' w : ℂ, L₂.indicator f₁ w) := by
        rw [tsum_subtype L₁ f₁, tsum_subtype L₂ f₂, ← tsum_mul_left]
        congr 2; ext w
        change (-1 : ℂ) ^ k * L₂.indicator f₂ w = L₂.indicator f₁ w
        by_cases hw : w ∈ L₂
        · simp only [Set.indicator_of_mem hw]
          exact (residue_meijerGIntegrand_left_eq_sign_mul_right hnp hmq a b hab z w).symm
        · simp only [Set.indicator_of_notMem hw, mul_zero]
      rw [hLHS, ← hsum_L₁.tsum_sub hsum_L₂, tsum_eq_sum hzero]
      have hsum_B : ∑ w ∈ B_fin, (L₁.indicator f₁ w - L₂.indicator f₁ w) = ∑ w ∈ B_fin, f₁ w := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        obtain ⟨hw₁, hw₂⟩ := hB_sub_L w hw
        simp [hw₁, hw₂]
      rw [hsum_B]
      have hinj : Set.InjOn (fun ν : ℕ ↦ bₘ + (ν : ℂ)) (Finset.range k) := by
        intro ν₁ _ ν₂ _ heq
        exact Nat.cast_injective (add_left_cancel heq)
      dsimp only [B_fin]
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun ν hν ↦ ?_
      exact residue_meijerGIntegrand_left_at_bridge hnp hmq a b hab hz (Finset.mem_range.mp hν)
        (hbridge_not_b (Finset.mem_range.mp hν)) (hbridge_not_a (Finset.mem_range.mp hν))

/-- **Remark 1 after Proposition A.1**: When $a_n - b_m = -d$ ($d \in \mathbb{N}$, i.e., zero or a
negative integer), no contour surgery is required: all poles of $\Gamma(b_m - s)$ cancel against
zeros of $(\Gamma(a_n - s))^{-1}$ and vice versa, so
$$G^{m, n+1}_{p+1, q+1}(\mathbf{a}; \mathbf{b} \mid z)
  - (-1)^d G^{m+1, n}_{p+1, q+1}(\mathbf{a}; \mathbf{b} \mid z) = 0.$$ -/
theorem meijerG_sub_contiguous_neg_nat {m n p q : ℕ} (hnp : n ≤ p) (hmq : m ≤ q)
    (a : Fin (p + 1) → ℂ) (b : Fin (q + 1) → ℂ) {d : ℕ}
    (hab : b ⟨m, Nat.lt_succ_of_le hmq⟩ - a ⟨n, Nat.lt_succ_of_le hnp⟩ = (d : ℂ))
    (hsep_bm : ∀ (l : Fin n) (r : ℕ),
      a ⟨l.1, by omega⟩ - b ⟨m, Nat.lt_succ_of_le hmq⟩ ≠ ((r + 1 : ℕ) : ℂ))
    {z : ℂ} (hdom : IsMeijerGDomain m (n + 1) (p + 1) (q + 1) z)
    (hsep_an : 2 * (m + n) ≤ p + q ∧ (q < p ∨ (p = q ∧ 1 < ‖z‖)) →
      ∀ (j : Fin m) (r : ℕ),
        a ⟨n, Nat.lt_succ_of_le hnp⟩ - b ⟨j.1, by omega⟩ ≠ ((r + 1 : ℕ) : ℂ)) :
    meijerG m (n + 1) (p + 1) (q + 1) a b z -
        (-1 : ℂ) ^ d * meijerG (m + 1) n (p + 1) (q + 1) a b z = 0 := by
  classical
  obtain ⟨hz, hreg⟩ := isMeijerGDomain_iff.mp (isMeijerGDomain_succ_left_iff.mp hdom)
  set bₘ : ℂ := b ⟨m, Nat.lt_succ_of_le hmq⟩
  set aₙ : ℂ := a ⟨n, Nat.lt_succ_of_le hnp⟩
  have hbm_eq_an : bₘ = aₙ + (d : ℂ) := by linear_combination hab
  have hnp1_l : n + 1 ≤ p + 1 := Nat.succ_le_succ hnp
  have hmq1_l : m ≤ q + 1 := Nat.le_succ_of_le hmq
  have hnp1_r : n ≤ p + 1 := Nat.le_succ_of_le hnp
  have hmq1_r : m + 1 ≤ q + 1 := Nat.succ_le_succ hmq
  have hpt : ∀ {s : ℂ}, (∀ m' : ℤ, s ≠ bₘ + (m' : ℂ)) →
      meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z s =
        (-1 : ℂ) ^ d * meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z s := by
    intro s hs
    rw [meijerGIntegrand_left_eq_common hnp hmq, meijerGIntegrand_right_eq_common hnp hmq]
    have hshift := gamma_div_gamma_shift_nat d (z := 1 - bₘ + s) fun m' hm' ↦ by
      apply hs (-1 + m')
      push_cast; linear_combination hm'
    have hz1 : (1 - bₘ + s) + (d : ℂ) = 1 - aₙ + s := by rw [hbm_eq_an]; ring
    have hz2 : 1 - (1 - bₘ + s) = bₘ - s := by ring
    have hz3 : bₘ - s - (d : ℂ) = aₙ - s := by rw [hbm_eq_an]; ring
    rw [hz1, hz2, hz3, div_eq_mul_inv, div_eq_mul_inv] at hshift
    calc meijerGCommonFactor m n p q hnp hmq a b z s *
            Complex.Gamma (1 - aₙ + s) * (Complex.Gamma (1 - bₘ + s))⁻¹
        = meijerGCommonFactor m n p q hnp hmq a b z s *
            (Complex.Gamma (1 - aₙ + s) * (Complex.Gamma (1 - bₘ + s))⁻¹) := by ring
      _ = meijerGCommonFactor m n p q hnp hmq a b z s *
            ((-1 : ℂ) ^ d * (Complex.Gamma (bₘ - s) * (Complex.Gamma (aₙ - s))⁻¹)) := by rw [hshift]
      _ = (-1 : ℂ) ^ d * (meijerGCommonFactor m n p q hnp hmq a b z s *
            Complex.Gamma (bₘ - s) * (Complex.Gamma (aₙ - s))⁻¹) := by ring
  have hres_eq : ∀ w : ℂ,
      TauCeti.Contour.residue (meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z) w =
        (-1 : ℂ) ^ d *
          TauCeti.Contour.residue (meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z) w := by
    intro w
    obtain ⟨r_rad, hr_pos, hball⟩ := exists_ball_avoiding_int_lattice bₘ w
    have heq_ne : meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z =ᶠ[𝓝[≠] w]
        fun s ↦ (-1 : ℂ) ^ d * meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z s := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds w hr_pos), self_mem_nhdsWithin]
        with s hs hne
      exact hpt (hball s hs hne)
    rw [TauCeti.Contour.residue_congr_nhdsNE heq_ne, TauCeti.Contour.residue_const_mul]
  rcases hreg with ⟨hsec_idx, hsec⟩ | ⟨hloop_idx, hloop_or⟩
  · have hsec_idx' : (p + 1) + (q + 1) < 2 * (m + (n + 1)) := by omega
    have hsec_idx'' : (p + 1) + (q + 1) < 2 * ((m + 1) + n) := by omega
    have hsec' : |z.arg| < (((m : ℝ) + ((n + 1 : ℕ) : ℝ)) -
        (((p + 1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ)) / 2) * Real.pi := by
      push_cast; convert hsec using 2; ring
    have hsec'' : |z.arg| < ((((m + 1 : ℕ) : ℝ) + (n : ℝ)) -
        (((p + 1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ)) / 2) * Real.pi := by
      push_cast; convert hsec using 2; ring
    let L_top : ℝ := ∑ i : Fin (p + 1), |(a i - 1).re|
    let bad : Set ℝ := {x : ℝ | (∃ (j : Fin (q + 1)) (r : ℕ), x = (b j + (r : ℂ)).re) ∨
      ∃ m' : ℤ, x = (bₘ + (m' : ℂ)).re}
    have hbad_cnt : bad.Countable := by
      have h1 : {x : ℝ | ∃ (j : Fin (q + 1)) (r : ℕ), x = (b j + (r : ℂ)).re}.Countable := by
        refine (countable_iUnion fun j : Fin (q + 1) ↦
          countable_iUnion fun r : ℕ ↦ countable_singleton ((b j + (r : ℂ)).re)).mono ?_
        rintro x ⟨j, r, rfl⟩; exact mem_iUnion₂.mpr ⟨j, r, rfl⟩
      have h2 : {x : ℝ | ∃ m' : ℤ, x = (bₘ + (m' : ℂ)).re}.Countable := by
        refine (countable_iUnion fun m' : ℤ ↦ countable_singleton ((bₘ + (m' : ℂ)).re)).mono ?_
        rintro x ⟨m', rfl⟩; exact mem_iUnion.mpr ⟨m', rfl⟩
      exact h1.union h2
    have hmeas : volume (Ioo L_top (L_top + 1) \ bad) ≠ 0 := by
      rw [measure_sdiff_null (hbad_cnt.measure_zero volume), Real.volume_Ioo]; simp
    obtain ⟨σ, hσI, hσ_not_bad⟩ := nonempty_of_measure_ne_zero hmeas
    have hσ_gt_a : ∀ i : Fin (p + 1), (a i - 1).re < σ := fun i ↦ by
      have h1 : (a i - 1).re ≤ L_top :=
        (le_abs_self _).trans
          (Finset.single_le_sum (f := fun l : Fin (p + 1) ↦ |(a l - 1).re|)
            (fun l _ ↦ abs_nonneg _) (Finset.mem_univ i))
      linarith [hσI.1]
    have hσ_ne_b : ∀ (j : Fin (q + 1)) (r : ℕ), σ ≠ (b j + (r : ℂ)).re :=
      fun j r heq ↦ hσ_not_bad (Or.inl ⟨j, r, heq⟩)
    have hσ_ne_bm : ∀ m' : ℤ, σ ≠ (bₘ + (m' : ℂ)).re :=
      fun m' heq ↦ hσ_not_bad (Or.inr ⟨m', heq⟩)
    rw [meijerG_eq_shiftedVertical hnp1_l hmq1_l hsec_idx' a b hz hsec'
        (fun l ↦ hσ_gt_a ⟨l.1, by omega⟩) (fun j r ↦ hσ_ne_b ⟨j.1, by omega⟩ r),
      meijerG_eq_shiftedVertical hnp1_r hmq1_r hsec_idx'' a b hz hsec''
        (fun l ↦ hσ_gt_a ⟨l.1, by omega⟩) (fun j r ↦ hσ_ne_b ⟨j.1, by omega⟩ r)]
    have hint_eq : (∫ t : ℝ, meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z
          ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        (-1 : ℂ) ^ d * ∫ t : ℝ, meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z
          ((σ : ℂ) + (t : ℂ) * Complex.I) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      exact hpt fun m' hm' ↦ hσ_ne_bm m' (by simpa using congrArg Complex.re hm')
    rw [hint_eq]
    set P₁ : Finset ℂ := meijerGRightPolesBelow m (q + 1) b σ
    set P₂ : Finset ℂ := meijerGRightPolesBelow (m + 1) (q + 1) b σ
    have hP₁_sub : P₁ ⊆ P₂ := by
      intro w hw
      rw [mem_meijerGRightPolesBelow_iff hmq1_l] at hw
      rw [mem_meijerGRightPolesBelow_iff hmq1_r]
      obtain ⟨⟨j, r, rfl⟩, hre⟩ := hw
      exact ⟨⟨⟨j.1, by omega⟩, r, rfl⟩, hre⟩
    have hzero_diff : ∀ w ∈ P₂ \ P₁,
        TauCeti.Contour.residue (meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z) w = 0 := by
      intro w hw
      rw [Finset.mem_sdiff, mem_meijerGRightPolesBelow_iff hmq1_r,
        mem_meijerGRightPolesBelow_iff hmq1_l] at hw
      obtain ⟨⟨⟨j, r, rfl⟩, hre⟩, hnot_P₁⟩ := hw
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.2) with hj_lt | hj_eq
      · exfalso; exact hnot_P₁ ⟨⟨⟨j.1, hj_lt⟩, r, rfl⟩, hre⟩
      · have hbm_eq : b ⟨j.1, lt_of_lt_of_le j.2 hmq1_r⟩ = bₘ := by
          dsimp [bₘ]; congr 1; ext; exact hj_eq
        rw [hbm_eq] at hnot_P₁ hre ⊢
        refine TauCeti.Contour.residue_eq_zero_of_analyticAt
          (analyticAt_meijerGIntegrand hnp1_l hmq1_l a b hz ?_ ?_)
        · intro j' r' heq
          exact hnot_P₁ ⟨⟨j', r', heq⟩, hre⟩
        · intro l r' heq
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l.2) with hl_lt | hl_eq
          · apply hsep_bm ⟨l.1, hl_lt⟩ (r + r')
            push_cast; linear_combination -heq
          · have han_eq' : a ⟨l.1, lt_of_lt_of_le l.2 hnp1_l⟩ = aₙ := by
              dsimp [aₙ]; congr 1; ext; exact hl_eq
            rw [han_eq'] at heq
            have hre_eq := congrArg Complex.re heq
            rw [hbm_eq_an] at hre_eq
            simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re] at hre_eq
            linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) r,
              Nat.cast_nonneg (α := ℝ) r']
    have hsum_P₂ : (-1 : ℂ) ^ d *
        (∑ w ∈ P₂, TauCeti.Contour.residue
          (meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z) w) =
        ∑ w ∈ P₁, TauCeti.Contour.residue
          (meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z) w := by
      rw [Finset.mul_sum]
      have hcongr : ∑ w ∈ P₂, (-1 : ℂ) ^ d *
            TauCeti.Contour.residue (meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z) w =
          ∑ w ∈ P₂,
            TauCeti.Contour.residue (meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z) w :=
        Finset.sum_congr rfl fun w _ ↦ (hres_eq w).symm
      rw [hcongr, ← Finset.sum_sdiff hP₁_sub, Finset.sum_eq_zero hzero_diff, zero_add]
    calc ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ((-1 : ℂ) ^ d *
            ∫ t : ℝ, meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z
              ((σ : ℂ) + (t : ℂ) * Complex.I)) -
          ∑ w ∈ P₁, TauCeti.Contour.residue (meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z) w -
          (-1 : ℂ) ^ d * (((2 * Real.pi : ℝ)⁻¹ : ℂ) *
            (∫ t : ℝ, meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z
              ((σ : ℂ) + (t : ℂ) * Complex.I)) -
          ∑ w ∈ P₂, TauCeti.Contour.residue (meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z) w)
        = (-1 : ℂ) ^ d *
            ∑ w ∈ P₂, TauCeti.Contour.residue (meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z) w -
          ∑ w ∈ P₁, TauCeti.Contour.residue
            (meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z) w := by ring
      _ = 0 := sub_eq_zero.mpr hsum_P₂
  · have hloop_l : 2 * (m + (n + 1)) ≤ (p + 1) + (q + 1) := by omega
    have hloop_r : 2 * ((m + 1) + n) ≤ (p + 1) + (q + 1) := by omega
    let f₁ : ℂ → ℂ := fun w ↦
      TauCeti.Contour.residue (meijerGIntegrand m (n + 1) (p + 1) (q + 1) a b z) w
    let f₂ : ℂ → ℂ := fun w ↦
      TauCeti.Contour.residue (meijerGIntegrand (m + 1) n (p + 1) (q + 1) a b z) w
    have hsplit : (p < q ∨ (p = q ∧ ‖z‖ < 1)) ∨ (q < p ∨ (p = q ∧ 1 < ‖z‖)) := by
      rcases hloop_or with hpq | hqp | ⟨rfl, hne1⟩
      · exact Or.inl (Or.inl hpq)
      · exact Or.inr (Or.inl hqp)
      · rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
        · exact Or.inl (Or.inr ⟨rfl, hlt1⟩)
        · exact Or.inr (Or.inr ⟨rfl, hgt1⟩)
    rcases hsplit with hright | hleft
    · have hright1 : p + 1 < q + 1 ∨ (p + 1 = q + 1 ∧ ‖z‖ < 1) := by
        rcases hright with h | ⟨rfl, h⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨rfl, h⟩
      rw [meijerG_of_rightLoop hnp1_l hmq1_l hloop_l a b hright1,
        meijerG_of_rightLoop hnp1_r hmq1_r hloop_r a b hright1]
      let R₁ : Set ℂ := meijerGRightPoleSet m (q + 1) b
      let R₂ : Set ℂ := meijerGRightPoleSet (m + 1) (q + 1) b
      have hR_sub : R₁ ⊆ R₂ := fun w hw ↦ by
        rw [mem_meijerGRightPoleSet_iff hmq1_l] at hw
        rw [mem_meijerGRightPoleSet_iff hmq1_r]
        obtain ⟨j, r, rfl⟩ := hw
        exact ⟨⟨j.1, by omega⟩, r, rfl⟩
      have hres_R₂ : ∀ w ∈ R₂ \ R₁, f₁ w = 0 := fun w ⟨hw₂, hw₁⟩ ↦ by
        rw [mem_meijerGRightPoleSet_iff hmq1_r] at hw₂
        rw [mem_meijerGRightPoleSet_iff hmq1_l] at hw₁
        obtain ⟨j, r, rfl⟩ := hw₂
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.2) with hj_lt | hj_eq
        · exact absurd ⟨⟨j.1, hj_lt⟩, r, rfl⟩ hw₁
        · have hbm_eq : b ⟨j.1, lt_of_lt_of_le j.2 hmq1_r⟩ = bₘ := by
            dsimp [bₘ]; congr 1; ext; exact hj_eq
          rw [hbm_eq] at hw₁ ⊢
          refine TauCeti.Contour.residue_eq_zero_of_analyticAt
            (analyticAt_meijerGIntegrand hnp1_l hmq1_l a b hz ?_ ?_)
          · intro j' r' heq; exact hw₁ ⟨j', r', heq⟩
          · intro l r' heq
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l.2) with hl_lt | hl_eq
            · apply hsep_bm ⟨l.1, hl_lt⟩ (r + r')
              push_cast; linear_combination -heq
            · have han_eq' : a ⟨l.1, lt_of_lt_of_le l.2 hnp1_l⟩ = aₙ := by
                dsimp [aₙ]; congr 1; ext; exact hl_eq
              rw [han_eq'] at heq
              have hre_eq := congrArg Complex.re heq
              rw [hbm_eq_an] at hre_eq
              simp only [Complex.add_re, Complex.sub_re, Complex.one_re,
                Complex.natCast_re] at hre_eq
              linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) r,
                Nat.cast_nonneg (α := ℝ) r']
      have hind_eq : R₁.indicator f₁ = R₂.indicator (fun w ↦ (-1 : ℂ) ^ d * f₂ w) := by
        ext w
        have hfw : (-1 : ℂ) ^ d * f₂ w = f₁ w := (hres_eq w).symm
        by_cases hw₁ : w ∈ R₁
        · simp [hw₁, hR_sub hw₁, hfw]
        · by_cases hw₂ : w ∈ R₂
          · simp [hw₁, hw₂, hfw, hres_R₂ w ⟨hw₂, hw₁⟩]
          · simp [hw₁, hw₂]
      have htsum_eq : (∑' w : R₁, f₁ w.1) = (-1 : ℂ) ^ d * ∑' w : R₂, f₂ w.1 := by
        rw [tsum_subtype R₁ f₁, hind_eq, tsum_subtype R₂ f₂, ← tsum_mul_left]
        congr 1; ext w
        by_cases hw₂ : w ∈ R₂
        · simp only [Set.indicator_of_mem hw₂]
        · simp only [Set.indicator_of_notMem hw₂, mul_zero]
      rw [htsum_eq]; ring
    · have hleft1 : q + 1 < p + 1 ∨ (p + 1 = q + 1 ∧ 1 < ‖z‖) := by
        rcases hleft with h | ⟨rfl, h⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨rfl, h⟩
      have hsep_an_use := hsep_an ⟨hloop_idx, hleft⟩
      rw [meijerG_of_leftLoop hnp1_l hmq1_l hloop_l a b hleft1,
        meijerG_of_leftLoop hnp1_r hmq1_r hloop_r a b hleft1]
      let L₁ : Set ℂ := meijerGLeftPoleSet (n + 1) (p + 1) a
      let L₂ : Set ℂ := meijerGLeftPoleSet n (p + 1) a
      have hL_sub : L₂ ⊆ L₁ := fun w hw ↦ by
        rw [mem_meijerGLeftPoleSet_iff hnp1_r] at hw
        rw [mem_meijerGLeftPoleSet_iff hnp1_l]
        obtain ⟨l, r, rfl⟩ := hw
        exact ⟨⟨l.1, by omega⟩, r, rfl⟩
      have hres_L₁ : ∀ w ∈ L₁ \ L₂, f₂ w = 0 := fun w ⟨hw₁, hw₂⟩ ↦ by
        rw [mem_meijerGLeftPoleSet_iff hnp1_l] at hw₁
        rw [mem_meijerGLeftPoleSet_iff hnp1_r] at hw₂
        obtain ⟨l, r, rfl⟩ := hw₁
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l.2) with hl_lt | hl_eq
        · exact absurd ⟨⟨l.1, hl_lt⟩, r, rfl⟩ hw₂
        · have han_eq' : a ⟨l.1, lt_of_lt_of_le l.2 hnp1_l⟩ = aₙ := by
            dsimp [aₙ]; congr 1; ext; exact hl_eq
          rw [han_eq'] at hw₂ ⊢
          refine TauCeti.Contour.residue_eq_zero_of_analyticAt
            (analyticAt_meijerGIntegrand hnp1_r hmq1_r a b hz ?_ ?_)
          · intro j r' heq
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.2) with hj_lt | hj_eq
            · apply hsep_an_use ⟨j.1, hj_lt⟩ (r + r')
              push_cast; linear_combination heq
            · have hbm_eq' : b ⟨j.1, lt_of_lt_of_le j.2 hmq1_r⟩ = bₘ := by
                dsimp [bₘ]; congr 1; ext; exact hj_eq
              rw [hbm_eq'] at heq
              have hre_eq := congrArg Complex.re heq
              rw [hbm_eq_an] at hre_eq
              simp only [Complex.add_re, Complex.sub_re, Complex.one_re,
                Complex.natCast_re] at hre_eq
              linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) r,
                Nat.cast_nonneg (α := ℝ) r']
          · intro l' r' heq; exact hw₂ ⟨l', r', heq⟩
      have hind_eq : L₁.indicator f₁ = L₂.indicator (fun w ↦ (-1 : ℂ) ^ d * f₂ w) := by
        ext w
        have hfw : f₁ w = (-1 : ℂ) ^ d * f₂ w := hres_eq w
        by_cases hw₂ : w ∈ L₂
        · simp [hw₂, hL_sub hw₂, hfw]
        · by_cases hw₁ : w ∈ L₁
          · simp [hw₁, hw₂, hfw, hres_L₁ w ⟨hw₁, hw₂⟩]
          · simp [hw₁, hw₂]
      have htsum_eq : (∑' w : L₁, f₁ w.1) = (-1 : ℂ) ^ d * ∑' w : L₂, f₂ w.1 := by
        rw [tsum_subtype L₁ f₁, hind_eq, tsum_subtype L₂ f₂, ← tsum_mul_left]
        congr 1; ext w
        by_cases hw₂ : w ∈ L₂
        · simp only [Set.indicator_of_mem hw₂]
        · simp only [Set.indicator_of_notMem hw₂, mul_zero]
      rw [htsum_eq, sub_self]

/-- **Remark 2 after Proposition A.1 (unnumbered display, lines 2004–2011)**: Specializing
Proposition A.1 to $b_m = 0$ and $a_n = 1$ ($k = 1$) collapses the finite sum to the single
$z$-independent term $c = 0$:
$$G^{m, n+1}_{p+1, q+1}(\mathbf{a}; \mathbf{b} \mid z)
  + G^{m+1, n}_{p+1, q+1}(\mathbf{a}; \mathbf{b} \mid z)
  = \frac{\prod_{l < m} \Gamma(b_l) \prod_{l < n} \Gamma(1 - a_l)}
         {\prod_{l = m}^{q} \Gamma(1 - b_l) \prod_{l = n}^{p} \Gamma(a_l)}.$$ -/
theorem meijerG_add_contiguous_zero_one {m n p q : ℕ} (hnp : n ≤ p) (hmq : m ≤ q)
    (a : Fin (p + 1) → ℂ) (b : Fin (q + 1) → ℂ)
    (ha_last : a ⟨n, Nat.lt_succ_of_le hnp⟩ = 1)
    (hb_last : b ⟨m, Nat.lt_succ_of_le hmq⟩ = 0)
    (hsep_bm : ∀ (l : Fin n) (r : ℕ), a ⟨l.1, by omega⟩ ≠ ((r + 1 : ℕ) : ℂ))
    (hsep_an : ∀ (j : Fin m) (r : ℕ), 1 - b ⟨j.1, by omega⟩ ≠ ((r + 1 : ℕ) : ℂ))
    {z : ℂ} (hdom : IsMeijerGDomain m (n + 1) (p + 1) (q + 1) z) :
    meijerG m (n + 1) (p + 1) (q + 1) a b z +
        meijerG (m + 1) n (p + 1) (q + 1) a b z =
      ((∏ l : Fin m, Complex.Gamma (b ⟨l.1, by omega⟩)) *
        ∏ l : Fin n, Complex.Gamma (1 - a ⟨l.1, by omega⟩)) *
      ((∏ l : Fin (q + 1 - m), (Complex.Gamma (1 - b ⟨m + l.1, by omega⟩))⁻¹) *
        ∏ l : Fin (p + 1 - n), (Complex.Gamma (a ⟨n + l.1, by omega⟩))⁻¹) := by
  have hab : a ⟨n, Nat.lt_succ_of_le hnp⟩ - b ⟨m, Nat.lt_succ_of_le hmq⟩ = ((1 : ℕ) : ℂ) := by
    rw [ha_last, hb_last]; norm_num
  have h1 := meijerG_sub_contiguous hnp hmq a b hab
    (fun l r ↦ by rw [hb_last, sub_zero]; exact hsep_bm l r)
    (fun j r ↦ by rw [ha_last]; exact hsep_an j r) hdom
  rw [Finset.sum_range_one, meijerGContiguousTerm_of_le hnp hmq] at h1
  simp only [hb_last, Nat.cast_zero, add_zero, sub_zero, Complex.cpow_zero,
    mul_one, pow_one, neg_one_mul, sub_neg_eq_add, Nat.sub_self, pow_zero, one_mul] at h1
  exact h1

end Papers.arxiv_2206_08815
