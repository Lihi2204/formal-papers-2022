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

public import PaperLib.Analysis.SpecialFunctions.VerticalStirling
public import TauCeti.Analysis.Contour.Residue.Theorem
public import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

import PaperLib.Analysis.MellinTransform.Inversion
import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Meijer $G$-Function Mellin--Barnes Definition and Contour Shift

This module defines the Mellin--Barnes Gamma-ratio kernel `meijerGKernel`, integrand
`meijerGIntegrand`, pole-separation predicate `IsMeijerGSeparated`, and Meijer $G$-function
`meijerG`, and establishes vertical-line integrability, Cauchy contour independence, and pure
vertical integral representations under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_08815.meijerGKernel`, `Papers.arxiv_2206_08815.meijerGIntegrand`,
  `Papers.arxiv_2206_08815.IsMeijerGSeparated`, `Papers.arxiv_2206_08815.meijerG`:
  Mellin--Barnes kernel, integrand, separation predicate, and Meijer $G$-function.
* `Papers.arxiv_2206_08815.integrable_meijerGIntegrand_vertical`,
  `Papers.arxiv_2206_08815.meijerG_eq_shiftedVertical`,
  `Papers.arxiv_2206_08815.meijerG_eq_verticalIntegral`: vertical strip integrability and
  Cauchy contour-shift representations.

## Source correspondence

In `ABEv2.tex` (`arXiv:2206.08815v2`):
* Appendix A (`\label{Appendix_Meijer G}`, Eq. `\eqref{Meijer G}`): `meijerGKernel`,
  `meijerGIntegrand`, `IsMeijerGSeparated`, `meijerG`, `meijerG_eq_verticalIntegral`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval Real ComplexConjugate

namespace Papers.arxiv_2206_08815

/-! ### Section 1: Meijer $G$-function kernel, Mellin--Barnes & residue definitions, and shift -/

/-- Mellin--Barnes Gamma-ratio kernel of the Meijer $G$-function
$G^{m,n}_{p,q}(a_1,\dots,a_p; b_1,\dots,b_q \mid z)$, defined for $n \le p$ and $m \le q$ by
$$\frac{\prod_{j=0}^{m-1} \Gamma(b_j - s) \prod_{j=0}^{n-1} \Gamma(1 - a_j + s)}
{\prod_{j=0}^{q-m-1} \Gamma(1 - b_{m+j} + s) \prod_{j=0}^{p-n-1} \Gamma(a_{n+j} - s)}$$
using entire reciprocal factors $(\Gamma(\cdot))^{-1}$, and extended by $0$ outside $n \le p \land
m \le q$. -/
def meijerGKernel (m n p q : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ) (s : ℂ) : ℂ :=
  if h : n ≤ p ∧ m ≤ q then
    ((∏ j : Fin m, Complex.Gamma (b ⟨j.1, lt_of_lt_of_le j.2 h.2⟩ - s)) *
      ∏ j : Fin n, Complex.Gamma (1 - a ⟨j.1, lt_of_lt_of_le j.2 h.1⟩ + s)) *
    ((∏ j : Fin (q - m),
        (Complex.Gamma (1 - b ⟨m + j.1, by omega⟩ + s))⁻¹) *
      ∏ j : Fin (p - n),
        (Complex.Gamma (a ⟨n + j.1, by omega⟩ - s))⁻¹)
  else 0

/-- Unfolding lemma for `meijerGKernel`. -/
theorem meijerGKernel_def (m n p q : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ) (s : ℂ) :
    meijerGKernel m n p q a b s =
      if h : n ≤ p ∧ m ≤ q then
        ((∏ j : Fin m, Complex.Gamma (b ⟨j.1, lt_of_lt_of_le j.2 h.2⟩ - s)) *
          ∏ j : Fin n, Complex.Gamma (1 - a ⟨j.1, lt_of_lt_of_le j.2 h.1⟩ + s)) *
        ((∏ j : Fin (q - m),
            (Complex.Gamma (1 - b ⟨m + j.1, by omega⟩ + s))⁻¹) *
          ∏ j : Fin (p - n),
            (Complex.Gamma (a ⟨n + j.1, by omega⟩ - s))⁻¹)
      else 0 := by
  rfl

/-- Evaluation of `meijerGKernel` in the valid index range $n \le p$ and $m \le q$. -/
theorem meijerGKernel_of_le {m n p q : ℕ} (hnp : n ≤ p) (hmq : m ≤ q)
    (a : Fin p → ℂ) (b : Fin q → ℂ) (s : ℂ) :
    meijerGKernel m n p q a b s =
      ((∏ j : Fin m, Complex.Gamma (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ - s)) *
        ∏ j : Fin n, Complex.Gamma (1 - a ⟨j.1, lt_of_lt_of_le j.2 hnp⟩ + s)) *
      ((∏ j : Fin (q - m),
          (Complex.Gamma (1 - b ⟨m + j.1, by omega⟩ + s))⁻¹) *
        ∏ j : Fin (p - n),
          (Complex.Gamma (a ⟨n + j.1, by omega⟩ - s))⁻¹) := by
  rw [meijerGKernel_def, dite_eq_left ⟨hnp, hmq⟩]

/-- Mellin--Barnes integrand $z^s K(s)$ of the Meijer $G$-function, using `Complex.cpow` ($z^s$). -/
def meijerGIntegrand (m n p q : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ) (z s : ℂ) : ℂ :=
  z ^ s * meijerGKernel m n p q a b s

/-- Unfolding lemma for `meijerGIntegrand`. -/
@[simp, grind =]
theorem meijerGIntegrand_apply (m n p q : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ) (z s : ℂ) :
    meijerGIntegrand m n p q a b z s = z ^ s * meijerGKernel m n p q a b s := by
  rfl

/-- Function-level unfolding lemma for `meijerGIntegrand`. -/
theorem meijerGIntegrand_def (m n p q : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ) (z : ℂ) :
    meijerGIntegrand m n p q a b z = fun s ↦ z ^ s * meijerGKernel m n p q a b s := by
  rfl

/-- Pole-separation predicate for $G^{m,n}_{p,q}(\mathbf{a}; \mathbf{b} \mid z)$: requires
$n \le p$, $m \le q$, and that no pole $a_k - 1 - r'$ of $\Gamma(1 - a_k + s)$ ($k < n$) coincides
with any pole $b_j + r''$ of $\Gamma(b_j - s)$ ($j < m$), i.e. $a_k - b_j \ne r + 1$ for all
$r \in \mathbb{N}$. -/
def IsMeijerGSeparated (m n p q : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ) : Prop :=
  ∃ (hnp : n ≤ p) (hmq : m ≤ q),
    ∀ (k : Fin n) (j : Fin m) (r : ℕ),
      a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ ≠ ((r + 1 : ℕ) : ℂ)

/-- Unfolding characterization of `IsMeijerGSeparated`. -/
theorem isMeijerGSeparated_iff {m n p q : ℕ} {a : Fin p → ℂ} {b : Fin q → ℂ} :
    IsMeijerGSeparated m n p q a b ↔
      ∃ (hnp : n ≤ p) (hmq : m ≤ q),
        ∀ (k : Fin n) (j : Fin m) (r : ℕ),
          a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ ≠ ((r + 1 : ℕ) : ℂ) :=
  Iff.rfl

/-- Set of right-hand candidate poles $\{b_j + r \mid j < m,\, r \in \mathbb{N}\}$ of the numerator
factors $\Gamma(b_j - s)$ ($j < m$). -/
def meijerGRightPoleSet (m q : ℕ) (b : Fin q → ℂ) : Set ℂ :=
  if hmq : m ≤ q then
    {w : ℂ | ∃ (j : Fin m) (r : ℕ), w = b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ + (r : ℂ)}
  else ∅

/-- Set of left-hand candidate poles $\{a_k - 1 - r \mid k < n,\, r \in \mathbb{N}\}$ of the
numerator factors $\Gamma(1 - a_k + s)$ ($k < n$). -/
def meijerGLeftPoleSet (n p : ℕ) (a : Fin p → ℂ) : Set ℂ :=
  if hnp : n ≤ p then
    {w : ℂ | ∃ (k : Fin n) (r : ℕ), w = a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - 1 - (r : ℂ)}
  else ∅

/-- Finite set of right-hand candidate poles $w = b_j + r$ ($j < m$, $r \in \mathbb{N}$) satisfying
$\mathrm{Re}(w) < \sigma$. -/
def meijerGRightPolesBelow (m q : ℕ) (b : Fin q → ℂ) (σ : ℝ) : Finset ℂ :=
  if hmq : m ≤ q then
    (Finset.univ : Finset (Fin m)).biUnion fun j ↦
      let bj := b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩
      ((Finset.range (Nat.ceil (σ - bj.re) + 1)).image fun r : ℕ ↦ bj + (r : ℂ)).filter
        fun w : ℂ ↦ w.re < σ
  else ∅

lemma mem_meijerGRightPolesBelow_iff {m q : ℕ} (hmq : m ≤ q) (b : Fin q → ℂ) (σ : ℝ)
    (w : ℂ) :
    w ∈ meijerGRightPolesBelow m q b σ ↔
      (∃ (j : Fin m) (r : ℕ), w = b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ + (r : ℂ)) ∧ w.re < σ := by
  classical
  simp only [meijerGRightPolesBelow, dite_eq_left hmq, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, ⟨r, _, rfl⟩, hre⟩
    exact ⟨⟨j, r, rfl⟩, hre⟩
  · rintro ⟨⟨j, r, rfl⟩, hre⟩
    refine ⟨j, ⟨r, ?_, rfl⟩, hre⟩
    have hr : (r : ℝ) < σ - (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩).re := by
      simp only [Complex.add_re, Complex.natCast_re] at hre
      linarith
    have hle : σ - (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩).re ≤
        (Nat.ceil (σ - (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩).re) : ℝ) := Nat.le_ceil _
    have hlt : (r : ℝ) < (Nat.ceil (σ - (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩).re) + 1 : ℕ) := by
      push_cast; linarith
    exact_mod_cast hlt

/-- Existence of a reference vertical line $\mathrm{Re}(s) = \sigma$ lying strictly to the right of
all left-hand pole abscissas $(a_k - 1).\mathrm{re}$ and avoiding the countable set of right-hand
pole abscissas $\{(b_j + r).\mathrm{re}\}$. -/
private lemma exists_ref_sigma (p q : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ) :
    ∃ σ : ℝ,
      (∀ i : Fin p, (a i - 1).re < σ) ∧
      ∀ (j : Fin q) (r : ℕ), σ ≠ (b j + (r : ℂ)).re := by
  let L0 : ℝ := ∑ i : Fin p, |(a i - 1).re|
  let bad : Set ℝ := {x : ℝ | ∃ (j : Fin q) (r : ℕ), x = (b j + (r : ℂ)).re}
  have hbad_cnt : bad.Countable := by
    have hsub : bad ⊆ ⋃ (j : Fin q) (r : ℕ), {(b j + (r : ℂ)).re} := by
      rintro x ⟨j, r, rfl⟩
      exact mem_iUnion₂.mpr ⟨j, r, rfl⟩
    exact (countable_iUnion fun _ ↦ countable_iUnion fun _ ↦ countable_singleton _).mono hsub
  have hmeas : volume (Ioo L0 (L0 + 1) \ bad) ≠ 0 := by
    rw [measure_sdiff_null (hbad_cnt.measure_zero volume), Real.volume_Ioo]
    simp
  have hne : (Ioo L0 (L0 + 1) \ bad).Nonempty := nonempty_of_measure_ne_zero hmeas
  obtain ⟨σ, hσI, hσbad⟩ := hne
  refine ⟨σ, fun i ↦ ?_, fun j r heq ↦ hσbad ⟨j, r, heq⟩⟩
  have hle : (a i - 1).re ≤ L0 :=
    (le_abs_self _).trans
      (Finset.single_le_sum (fun k _ ↦ abs_nonneg ((a k - 1).re)) (Finset.mem_univ i))
  linarith [hσI.1]

/-- Chosen reference vertical abscissa $\sigma_0$ strictly above all $(a_i - 1).\mathrm{re}$ and
avoiding all $(b_j + r).\mathrm{re}$. -/
def meijerGRefSigma (p q : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ) : ℝ :=
  (exists_ref_sigma p q a b).choose

private lemma meijerGRefSigma_gt (p q : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ) (i : Fin p) :
    (a i - 1).re < meijerGRefSigma p q a b :=
  (exists_ref_sigma p q a b).choose_spec.1 i

private lemma meijerGRefSigma_ne (p q : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ) (j : Fin q) (r : ℕ) :
    meijerGRefSigma p q a b ≠ (b j + (r : ℂ)).re :=
  (exists_ref_sigma p q a b).choose_spec.2 j r

/-- Shifted vertical-line Meijer $G$ expression along $\mathrm{Re}(s) = \sigma$:
$$\frac{1}{2\pi} \int_{-\infty}^{\infty} z^{\sigma + it} K(\sigma + it)\,dt
  - \sum_{\substack{w \in P_R \\ \mathrm{Re}(w) < \sigma}} \mathrm{Res}_{s=w}(z^s K(s)).$$ -/
private def meijerGShiftedVertical (m n p q : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ) (z : ℂ)
    (σ : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      (∫ t : ℝ, meijerGIntegrand m n p q a b z ((σ : ℂ) + (t : ℂ) * Complex.I)) -
    ∑ w ∈ meijerGRightPolesBelow m q b σ,
      TauCeti.Contour.residue (meijerGIntegrand m n p q a b z) w

/-- The Meijer $G$-function $G^{m,n}_{p,q}(a_1,\dots,a_p; b_1,\dots,b_q \mid z)$ (DLMF §16.17):
* For $n \le p$, $m \le q$, and $2(m + n) > p + q$ (sectorial Mellin--Barnes regime, DLMF §16.17.2),
  evaluated via the Mellin--Barnes vertical integral along $\sigma_0$ minus the finite sum of
  residues at right-hand poles $w \in \{b_j + r\}$ with $\mathrm{Re}(w) < \sigma_0$ (which by
  Cauchy's residue theorem and vertical Stirling decay is independent of $\sigma_0$ and agrees with
  the pure vertical integral along any separating line $\sigma$).
* For $n \le p$, $m \le q$, and $2(m + n) \le p + q$ (left/right loop residue regimes, DLMF
  §16.17.1):
  * when $p < q$, or $p = q \land \|z\| < 1$: $-\sum'_{w \in P_R} \mathrm{Res}_{s=w}(z^s K(s))$
    (clockwise loop $L_{+\infty}$ around the right-hand poles);
  * when $q < p$, or $p = q \land 1 < \|z\|$: $\sum'_{w \in P_L} \mathrm{Res}_{s=w}(z^s K(s))$
    (counterclockwise loop $L_{-\infty}$ around the left-hand poles);
  * otherwise $0$. -/
def meijerG (m n p q : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ) (z : ℂ) : ℂ :=
  if n ≤ p ∧ m ≤ q then
    if p + q < 2 * (m + n) then
      meijerGShiftedVertical m n p q a b z (meijerGRefSigma p q a b)
    else if p < q ∨ (p = q ∧ ‖z‖ < 1) then
      -∑' w : meijerGRightPoleSet m q b,
        TauCeti.Contour.residue (meijerGIntegrand m n p q a b z) w.1
    else if q < p ∨ (p = q ∧ 1 < ‖z‖) then
      ∑' w : meijerGLeftPoleSet n p a,
        TauCeti.Contour.residue (meijerGIntegrand m n p q a b z) w.1
    else 0
  else 0

/-- Unfolding lemma for `meijerG` in the sectorial Mellin--Barnes regime $2(m + n) > p + q$. -/
theorem meijerG_of_sectorial {m n p q : ℕ} (hnp : n ≤ p) (hmq : m ≤ q)
    (hsec : p + q < 2 * (m + n)) (a : Fin p → ℂ) (b : Fin q → ℂ) (z : ℂ) :
    meijerG m n p q a b z =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
          (∫ t : ℝ,
            meijerGIntegrand m n p q a b z
              ((meijerGRefSigma p q a b : ℂ) + (t : ℂ) * Complex.I)) -
        ∑ w ∈ meijerGRightPolesBelow m q b (meijerGRefSigma p q a b),
          TauCeti.Contour.residue (meijerGIntegrand m n p q a b z) w := by
  rw [meijerG, ite_eq_left ⟨hnp, hmq⟩, ite_eq_left hsec, meijerGShiftedVertical]

/-- Unfolding lemma for `meijerG` in the right-loop regime ($2(m + n) \le p + q$ and
$p < q \lor (p = q \land \|z\| < 1)$). -/
theorem meijerG_of_rightLoop {m n p q : ℕ} (hnp : n ≤ p) (hmq : m ≤ q)
    (hloop : 2 * (m + n) ≤ p + q) (a : Fin p → ℂ) (b : Fin q → ℂ) {z : ℂ}
    (hz : p < q ∨ (p = q ∧ ‖z‖ < 1)) :
    meijerG m n p q a b z =
      -∑' w : meijerGRightPoleSet m q b,
        TauCeti.Contour.residue (meijerGIntegrand m n p q a b z) w.1 := by
  rw [meijerG, ite_eq_left ⟨hnp, hmq⟩, ite_eq_right (not_lt.mpr hloop), ite_eq_left hz]

/-- Unfolding lemma for `meijerG` in the left-loop regime ($2(m + n) \le p + q$ and
$q < p \lor (p = q \land 1 < \|z\|)$). -/
theorem meijerG_of_leftLoop {m n p q : ℕ} (hnp : n ≤ p) (hmq : m ≤ q)
    (hloop : 2 * (m + n) ≤ p + q) (a : Fin p → ℂ) (b : Fin q → ℂ) {z : ℂ}
    (hz : q < p ∨ (p = q ∧ 1 < ‖z‖)) :
    meijerG m n p q a b z =
      ∑' w : meijerGLeftPoleSet n p a,
        TauCeti.Contour.residue (meijerGIntegrand m n p q a b z) w.1 := by
  have hnot_right : ¬ (p < q ∨ (p = q ∧ ‖z‖ < 1)) := by
    rcases hz with hqp | ⟨hpq, h1z⟩ <;> rintro (hpq' | ⟨hpq', hz1⟩)
    · omega
    · omega
    · omega
    · linarith
  rw [meijerG, ite_eq_left ⟨hnp, hmq⟩, ite_eq_right (not_lt.mpr hloop),
    ite_eq_right hnot_right, ite_eq_left hz]

/-! #### Vertical Stirling bounds, meromorphy, and Cauchy rectangle contour shift -/

private lemma norm_gamma_shifted_strip_bounds (c : ℂ) (σ₁ σ₂ : ℝ) :
    ∃ c_lo > 0, ∃ c_hi > 0, ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, 2 + 2 * |c.im| ≤ |t| →
      c_lo * |t| ^ (c.re + σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2) ≤
        ‖Complex.Gamma (c + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ∧
      ‖Complex.Gamma (c + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        c_hi * |t| ^ (c.re + σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ := Complex.exists_vertical_strip_Gamma_bounds
    (c.re + σ₁) (c.re + σ₂)
  let B : ℝ := max |c.re + σ₁ - 1 / 2| |c.re + σ₂ - 1 / 2|
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (le_max_left _ _)
  let K : ℝ := (2 : ℝ) ^ B
  have hK : 1 ≤ K := Real.one_le_rpow (by norm_num) hB
  have hK_pos : 0 < K := by positivity
  refine ⟨c₁ / K * Real.exp (-Real.pi * |c.im| / 2), by positivity,
    c₂ * K * Real.exp (Real.pi * |c.im| / 2), by positivity, fun σ hσ t ht ↦ ?_⟩
  have hc_nn : 0 ≤ |c.im| := abs_nonneg c.im
  have ht_pos : 0 < |t| := by linarith
  have hy_lo : |t| / 2 ≤ |c.im + t| := by
    have htri : |t| - |c.im| ≤ |c.im + t| := by
      have := abs_sub_abs_le_abs_sub t (-c.im)
      simpa [sub_neg_eq_add, add_comm] using this
    linarith
  have hy1 : 1 ≤ |c.im + t| := by linarith
  have hy_hi : |c.im + t| ≤ 2 * |t| := by
    have := abs_add_le c.im t
    linarith
  have hre_mem : c.re + σ ∈ Icc (c.re + σ₁) (c.re + σ₂) := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hsplit : c + ((σ : ℂ) + (t : ℂ) * Complex.I) =
      ((c.re + σ : ℝ) : ℂ) + ((c.im + t : ℝ) * Complex.I) := by
    apply Complex.ext <;> simp [add_assoc]
  rw [hsplit]
  obtain ⟨hlo, hhi⟩ := hbd (c.re + σ) hre_mem (c.im + t) hy1
  set α : ℝ := c.re + σ - 1 / 2
  have hαB : |α| ≤ B := by
    rcases le_total 0 α with h0 | h0
    · rw [abs_of_nonneg h0]
      exact le_trans (by dsimp [α]; linarith [hσ.2, le_abs_self (c.re + σ₂ - 1 / 2)])
        (le_max_right _ _)
    · rw [abs_of_nonpos h0]
      exact le_trans (by dsimp [α]; linarith [hσ.1, neg_abs_le (c.re + σ₁ - 1 / 2)])
        (le_max_left _ _)
  have h2α : (2 : ℝ) ^ |α| ≤ K := Real.rpow_le_rpow_of_exponent_le (by norm_num) hαB
  have hrpow_hi : |c.im + t| ^ α ≤ K * |t| ^ α := by
    rcases le_total 0 α with hα | hα
    · calc |c.im + t| ^ α ≤ (2 * |t|) ^ α := Real.rpow_le_rpow (by positivity) hy_hi hα
        _ = (2 : ℝ) ^ α * |t| ^ α := Real.mul_rpow zero_le_two ht_pos.le
        _ ≤ K * |t| ^ α := mul_le_mul_of_nonneg_right
            (by rwa [abs_of_nonneg hα] at h2α) (by positivity)
    · calc |c.im + t| ^ α ≤ (|t| / 2) ^ α :=
            Real.rpow_le_rpow_of_nonpos (half_pos ht_pos) hy_lo hα
        _ = |t| ^ α * (2 : ℝ) ^ (-α) := by
            rw [div_eq_mul_inv, Real.mul_rpow ht_pos.le (by norm_num),
              Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
        _ ≤ K * |t| ^ α := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right
              (by rwa [abs_of_nonpos hα] at h2α) (by positivity)
  have hrpow_lo : |t| ^ α / K ≤ |c.im + t| ^ α := by
    rw [div_le_iff₀ hK_pos]
    rcases le_total 0 α with hα | hα
    · calc |t| ^ α = (2 : ℝ) ^ α * (|t| / 2) ^ α := by
            rw [← Real.mul_rpow zero_le_two (by positivity), mul_div_cancel₀ _ two_ne_zero]
        _ ≤ K * |c.im + t| ^ α := mul_le_mul (by rwa [abs_of_nonneg hα] at h2α)
            (Real.rpow_le_rpow (by positivity) hy_lo hα) (by positivity) hK_pos.le
        _ = |c.im + t| ^ α * K := mul_comm _ _
    · calc |t| ^ α = (2 * |t|) ^ α * (2 : ℝ) ^ (-α) := by
            rw [Real.mul_rpow zero_le_two ht_pos.le, mul_right_comm, ← Real.rpow_add two_pos,
              add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ |c.im + t| ^ α * K := mul_le_mul
            (Real.rpow_le_rpow_of_nonpos (by positivity) hy_hi hα)
            (by rwa [abs_of_nonpos hα] at h2α) (by positivity) (by positivity)
  have hexp_hi : Real.exp (-Real.pi * |c.im + t| / 2) ≤
      Real.exp (Real.pi * |c.im| / 2) * Real.exp (-Real.pi * |t| / 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have htri : |t| - |c.im| ≤ |c.im + t| := by
      have := abs_sub_abs_le_abs_sub t (-c.im)
      simpa [sub_neg_eq_add, add_comm] using this
    nlinarith [Real.pi_pos]
  have hexp_lo : Real.exp (-Real.pi * |c.im| / 2) * Real.exp (-Real.pi * |t| / 2) ≤
      Real.exp (-Real.pi * |c.im + t| / 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := abs_add_le c.im t
    nlinarith [Real.pi_pos]
  constructor
  · calc c₁ / K * Real.exp (-Real.pi * |c.im| / 2) * |t| ^ α * Real.exp (-Real.pi * |t| / 2)
        = c₁ * (|t| ^ α / K) *
            (Real.exp (-Real.pi * |c.im| / 2) * Real.exp (-Real.pi * |t| / 2)) := by ring
      _ ≤ c₁ * |c.im + t| ^ α * Real.exp (-Real.pi * |c.im + t| / 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hrpow_lo hc₁.le) hexp_lo
            (by positivity) (by positivity)
      _ ≤ ‖Complex.Gamma (((c.re + σ : ℝ) : ℂ) + ((c.im + t : ℝ) : ℂ) * Complex.I)‖ := hlo
  · calc ‖Complex.Gamma (((c.re + σ : ℝ) : ℂ) + ((c.im + t : ℝ) : ℂ) * Complex.I)‖
        ≤ c₂ * |c.im + t| ^ α * Real.exp (-Real.pi * |c.im + t| / 2) := hhi
      _ ≤ c₂ * (K * |t| ^ α) *
            (Real.exp (Real.pi * |c.im| / 2) * Real.exp (-Real.pi * |t| / 2)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hrpow_hi hc₂.le) hexp_hi
            (by positivity) (by positivity)
      _ = c₂ * K * Real.exp (Real.pi * |c.im| / 2) * |t| ^ α * Real.exp (-Real.pi * |t| / 2) := by
          ring

private lemma norm_gamma_sub_strip_bounds (c : ℂ) (σ₁ σ₂ : ℝ) :
    ∃ c_lo > 0, ∃ c_hi > 0, ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, 2 + 2 * |c.im| ≤ |t| →
      c_lo * |t| ^ (c.re - σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2) ≤
        ‖Complex.Gamma (c - ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ∧
      ‖Complex.Gamma (c - ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        c_hi * |t| ^ (c.re - σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2) := by
  obtain ⟨c_lo, hlo_pos, c_hi, hhi_pos, hbd⟩ := norm_gamma_shifted_strip_bounds c (-σ₂) (-σ₁)
  refine ⟨c_lo, hlo_pos, c_hi, hhi_pos, fun σ hσ t ht ↦ ?_⟩
  have hneg_mem : -σ ∈ Icc (-σ₂) (-σ₁) := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have ht_neg : 2 + 2 * |c.im| ≤ |-t| := by rwa [abs_neg]
  have h := hbd (-σ) hneg_mem (-t) ht_neg
  have heq : c - ((σ : ℂ) + (t : ℂ) * Complex.I) =
      c + (((-σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [heq]
  simpa [abs_neg, sub_eq_add_neg] using h

private lemma norm_prod_gamma_strip_le {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ → ℂ} {σ₁ σ₂ : ℝ}
    {e : ℝ} (he : ∀ i : ι, ∃ T ≥ 0, ∃ C > 0, ∃ β : ℝ, ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, T ≤ |t| →
      ‖f i σ t‖ ≤ C * |t| ^ β * Real.exp (e * |t|)) :
    ∃ T ≥ 0, ∃ C > 0, ∃ P : ℝ, P ≥ 0 ∧ ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, 1 ≤ |t| → T ≤ |t| →
      ‖∏ i : ι, f i σ t‖ ≤ C * |t| ^ P * Real.exp ((Fintype.card ι : ℝ) * (e * |t|)) := by
  choose T hT C hC β hbd using he
  refine ⟨∑ i : ι, T i, Finset.sum_nonneg fun i _ ↦ hT i,
    ∏ i : ι, C i, Finset.prod_pos fun i _ ↦ hC i,
    ∑ i : ι, max (β i) 0, ⟨Finset.sum_nonneg fun i _ ↦ le_max_right _ _,
    fun σ hσ t ht1 htT ↦ ?_⟩⟩
  have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht1
  rw [norm_prod]
  have hstep : ∀ i : ι, ‖f i σ t‖ ≤ C i * |t| ^ max (β i) 0 * Real.exp (e * |t|) := fun i ↦ by
    have hTi : T i ≤ |t| := (Finset.single_le_sum (fun j _ ↦ hT j) (Finset.mem_univ i)).trans htT
    exact (hbd i σ hσ t hTi).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 (le_max_left _ _))
        (hC i).le) (Real.exp_nonneg _))
  calc ∏ i : ι, ‖f i σ t‖
      ≤ ∏ i : ι, (C i * |t| ^ max (β i) 0 * Real.exp (e * |t|)) := by
        gcongr with i; exact hstep i
    _ = (∏ i : ι, C i) * (∏ i : ι, |t| ^ max (β i) 0) * (∏ _ : ι, Real.exp (e * |t|)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    _ = (∏ i : ι, C i) * |t| ^ (∑ i : ι, max (β i) 0) *
          Real.exp ((Fintype.card ι : ℝ) * (e * |t|)) := by
        rw [← Real.rpow_sum_of_pos ht_pos, Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]

/-- Uniform exponential-decay Stirling upper bound for `meijerGIntegrand` on vertical strips
`σ ∈ [σ₁, σ₂]` for large `|t|` when `z ≠ 0` satisfies the sectorial bound
`|z.arg| < ((m + n) - (p + q) / 2) * π`. -/
private lemma exists_meijerGIntegrand_strip_exp_decay {m n p q : ℕ} (hnp : n ≤ p) (hmq : m ≤ q)
    (a : Fin p → ℂ) (b : Fin q → ℂ) {z : ℂ} (hz : z ≠ 0)
    (hsec : |z.arg| < ((m + n : ℝ) - (p + q : ℝ) / 2) * Real.pi) (σ₁ σ₂ : ℝ) :
    ∃ T₀ ≥ 1, ∃ C > 0, ∃ δ > 0, ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
      ‖meijerGIntegrand m n p q a b z ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * Real.exp (-δ * |t|) := by
  obtain ⟨T₁, hT₁, C₁, hC₁, P₁, _, hbd₁⟩ := norm_prod_gamma_strip_le (σ₁ := σ₁) (σ₂ := σ₂)
    (e := -Real.pi / 2) (f := fun (j : Fin m) σ t ↦
      Complex.Gamma (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ - ((σ : ℂ) + (t : ℂ) * Complex.I))) fun j ↦ by
    obtain ⟨_, _, c_hi, hhi, hbd⟩ :=
      norm_gamma_sub_strip_bounds (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩) σ₁ σ₂
    refine ⟨2 + 2 * |(b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩).im|,
      by linarith [abs_nonneg (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩).im], c_hi, hhi,
      (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩).re - σ₁ - 1 / 2, fun σ hσ t ht ↦ ?_⟩
    have ht1 : 1 ≤ |t| := by linarith [abs_nonneg (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩).im]
    refine (hbd σ hσ t ht).2.trans ?_
    rw [show -Real.pi * |t| / 2 = (-Real.pi / 2) * |t| by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [hσ.1])) hhi.le) (Real.exp_nonneg _)
  obtain ⟨T₂, hT₂, C₂, hC₂, P₂, _, hbd₂⟩ := norm_prod_gamma_strip_le (σ₁ := σ₁) (σ₂ := σ₂)
    (e := -Real.pi / 2) (f := fun (j : Fin n) σ t ↦
      Complex.Gamma (1 - a ⟨j.1, lt_of_lt_of_le j.2 hnp⟩ + ((σ : ℂ) + (t : ℂ) * Complex.I)))
      fun j ↦ by
    obtain ⟨_, _, c_hi, hhi, hbd⟩ :=
      norm_gamma_shifted_strip_bounds (1 - a ⟨j.1, lt_of_lt_of_le j.2 hnp⟩) σ₁ σ₂
    refine ⟨2 + 2 * |(1 - a ⟨j.1, lt_of_lt_of_le j.2 hnp⟩).im|,
      by linarith [abs_nonneg (1 - a ⟨j.1, lt_of_lt_of_le j.2 hnp⟩).im], c_hi, hhi,
      (1 - a ⟨j.1, lt_of_lt_of_le j.2 hnp⟩).re + σ₂ - 1 / 2, fun σ hσ t ht ↦ ?_⟩
    have ht1 : 1 ≤ |t| := by linarith [abs_nonneg (1 - a ⟨j.1, lt_of_lt_of_le j.2 hnp⟩).im]
    refine (hbd σ hσ t ht).2.trans ?_
    rw [show -Real.pi * |t| / 2 = (-Real.pi / 2) * |t| by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [hσ.2])) hhi.le) (Real.exp_nonneg _)
  obtain ⟨T₃, hT₃, C₃, hC₃, P₃, _, hbd₃⟩ := norm_prod_gamma_strip_le (σ₁ := σ₁) (σ₂ := σ₂)
    (e := Real.pi / 2) (f := fun (j : Fin (q - m)) σ t ↦
      (Complex.Gamma (1 - b ⟨m + j.1, by omega⟩ + ((σ : ℂ) + (t : ℂ) * Complex.I)))⁻¹) fun j ↦ by
    obtain ⟨c_lo, hlo, _, _, hbd⟩ :=
      norm_gamma_shifted_strip_bounds (1 - b ⟨m + j.1, by omega⟩) σ₁ σ₂
    refine ⟨2 + 2 * |(1 - b ⟨m + j.1, by omega⟩).im|,
      by linarith [abs_nonneg (1 - b ⟨m + j.1, by omega⟩).im], c_lo⁻¹, inv_pos.mpr hlo,
      1 / 2 - (1 - b ⟨m + j.1, by omega⟩).re - σ₁, fun σ hσ t ht ↦ ?_⟩
    have ht1 : 1 ≤ |t| := by linarith [abs_nonneg (1 - b ⟨m + j.1, by omega⟩).im]
    have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht1
    rw [norm_inv]
    calc ‖Complex.Gamma (1 - b ⟨m + j.1, by omega⟩ + ((σ : ℂ) + (t : ℂ) * Complex.I))‖⁻¹
        ≤ (c_lo * |t| ^ ((1 - b ⟨m + j.1, by omega⟩).re + σ - 1 / 2) *
            Real.exp (-Real.pi * |t| / 2))⁻¹ := inv_anti₀ (by positivity) (hbd σ hσ t ht).1
      _ = c_lo⁻¹ * |t| ^ (1 / 2 - (1 - b ⟨m + j.1, by omega⟩).re - σ) *
            Real.exp (Real.pi / 2 * |t|) := by
          rw [mul_inv, mul_inv, ← Real.rpow_neg ht_pos.le, ← Real.exp_neg]
          congr 2 <;> [congr 1; skip] <;> ring
      _ ≤ c_lo⁻¹ * |t| ^ (1 / 2 - (1 - b ⟨m + j.1, by omega⟩).re - σ₁) *
            Real.exp (Real.pi / 2 * |t|) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [hσ.1]))
            (by positivity)) (Real.exp_nonneg _)
  obtain ⟨T₄, hT₄, C₄, hC₄, P₄, _, hbd₄⟩ := norm_prod_gamma_strip_le (σ₁ := σ₁) (σ₂ := σ₂)
    (e := Real.pi / 2) (f := fun (j : Fin (p - n)) σ t ↦
      (Complex.Gamma (a ⟨n + j.1, by omega⟩ - ((σ : ℂ) + (t : ℂ) * Complex.I)))⁻¹) fun j ↦ by
    obtain ⟨c_lo, hlo, _, _, hbd⟩ :=
      norm_gamma_sub_strip_bounds (a ⟨n + j.1, by omega⟩) σ₁ σ₂
    refine ⟨2 + 2 * |(a ⟨n + j.1, by omega⟩).im|,
      by linarith [abs_nonneg (a ⟨n + j.1, by omega⟩).im], c_lo⁻¹, inv_pos.mpr hlo,
      1 / 2 - (a ⟨n + j.1, by omega⟩).re + σ₂, fun σ hσ t ht ↦ ?_⟩
    have ht1 : 1 ≤ |t| := by linarith [abs_nonneg (a ⟨n + j.1, by omega⟩).im]
    have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht1
    rw [norm_inv]
    calc ‖Complex.Gamma (a ⟨n + j.1, by omega⟩ - ((σ : ℂ) + (t : ℂ) * Complex.I))‖⁻¹
        ≤ (c_lo * |t| ^ ((a ⟨n + j.1, by omega⟩).re - σ - 1 / 2) *
            Real.exp (-Real.pi * |t| / 2))⁻¹ := inv_anti₀ (by positivity) (hbd σ hσ t ht).1
      _ = c_lo⁻¹ * |t| ^ (1 / 2 - (a ⟨n + j.1, by omega⟩).re + σ) *
            Real.exp (Real.pi / 2 * |t|) := by
          rw [mul_inv, mul_inv, ← Real.rpow_neg ht_pos.le, ← Real.exp_neg]
          congr 2 <;> [congr 1; skip] <;> ring
      _ ≤ c_lo⁻¹ * |t| ^ (1 / 2 - (a ⟨n + j.1, by omega⟩).re + σ₂) *
            Real.exp (Real.pi / 2 * |t|) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [hσ.2]))
            (by positivity)) (Real.exp_nonneg _)
  set η : ℝ := ((m + n : ℝ) - (p + q : ℝ) / 2) * Real.pi - |z.arg|
  have hη : 0 < η := sub_pos.mpr hsec
  obtain ⟨T_tail, hT_tail⟩ := eventually_atTop.mp
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (P₁ + P₂ + P₃ + P₄) (η / 2)
      (half_pos hη)).eventually (gt_mem_nhds zero_lt_one))
  let T₀ : ℝ := max (1 + T₁ + T₂ + T₃ + T₄) (max T_tail 1)
  have hT₀1 : 1 ≤ T₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  let Mz : ℝ := max (‖z‖ ^ σ₁) (‖z‖ ^ σ₂)
  have hMz : 0 < Mz := lt_max_of_lt_left (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _)
  refine ⟨T₀, hT₀1, Mz * (C₁ * C₂ * C₃ * C₄), by positivity, η / 2, half_pos hη, fun σ hσ t ht ↦ ?_⟩
  have ht1 : 1 ≤ |t| := hT₀1.trans ht
  have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht1
  have ht_sum : 1 + T₁ + T₂ + T₃ + T₄ ≤ |t| := (le_max_left _ _).trans ht
  have hpow_le_one : |t| ^ (P₁ + P₂ + P₃ + P₄) * Real.exp (-(η / 2) * |t|) ≤ 1 :=
    (hT_tail |t| ((le_trans (le_max_left _ _) (le_max_right _ _)).trans ht)).le
  have hz_norm : ‖z ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Mz * Real.exp (|z.arg| * |t|) := by
    rw [Complex.norm_cpow_of_ne_zero hz]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
      zero_add]
    have h1 : ‖z‖ ^ σ ≤ Mz := by
      rcases le_total 0 (Real.log ‖z‖) with hlog | hlog
      · rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
        refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hσ.2 hlog)).trans ?_
        rw [← Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]; exact le_max_right _ _
      · rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
        refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hσ.1 hlog)).trans ?_
        rw [← Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]; exact le_max_left _ _
    have h2 : (Real.exp (z.arg * t))⁻¹ ≤ Real.exp (|z.arg| * |t|) := by
      rw [← Real.exp_neg]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans_eq (by rw [abs_neg, abs_mul]))
    exact mul_le_mul h1 h2 (by positivity) hMz.le
  have hp1 := hbd₁ σ hσ t ht1 (by linarith)
  have hp2 := hbd₂ σ hσ t ht1 (by linarith)
  have hp3 := hbd₃ σ hσ t ht1 (by linarith)
  have hp4 := hbd₄ σ hσ t ht1 (by linarith)
  simp only [Fintype.card_fin] at hp1 hp2 hp3 hp4
  rw [meijerGIntegrand_apply, meijerGKernel_of_le hnp hmq, norm_mul, norm_mul, norm_mul, norm_mul]
  have h12 := mul_le_mul hp1 hp2 (norm_nonneg _) (by positivity)
  have h34 := mul_le_mul hp3 hp4 (norm_nonneg _) (by positivity)
  have hall := mul_le_mul hz_norm (mul_le_mul h12 h34 (by positivity) (by positivity))
    (by positivity) (by positivity)
  refine hall.trans ?_
  have hexp_sum : Real.exp (|z.arg| * |t|) * Real.exp ((m : ℝ) * (-Real.pi / 2 * |t|)) *
      Real.exp ((n : ℝ) * (-Real.pi / 2 * |t|)) *
      Real.exp (((q - m : ℕ) : ℝ) * (Real.pi / 2 * |t|)) *
      Real.exp (((p - n : ℕ) : ℝ) * (Real.pi / 2 * |t|)) =
      Real.exp (-(η / 2) * |t|) * Real.exp (-(η / 2) * |t|) := by
    simp only [← Real.exp_add]
    congr 1
    rw [Nat.cast_sub hmq, Nat.cast_sub hnp]
    dsimp [η]; ring
  have hrpow_sum : |t| ^ P₁ * |t| ^ P₂ * |t| ^ P₃ * |t| ^ P₄ = |t| ^ (P₁ + P₂ + P₃ + P₄) := by
    rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
  calc Mz * Real.exp (|z.arg| * |t|) *
        ((C₁ * |t| ^ P₁ * Real.exp ((m : ℝ) * (-Real.pi / 2 * |t|)) *
          (C₂ * |t| ^ P₂ * Real.exp ((n : ℝ) * (-Real.pi / 2 * |t|)))) *
         (C₃ * |t| ^ P₃ * Real.exp (((q - m : ℕ) : ℝ) * (Real.pi / 2 * |t|)) *
          (C₄ * |t| ^ P₄ * Real.exp (((p - n : ℕ) : ℝ) * (Real.pi / 2 * |t|)))))
      = Mz * (C₁ * C₂ * C₃ * C₄) * ((|t| ^ P₁ * |t| ^ P₂ * |t| ^ P₃ * |t| ^ P₄) *
          (Real.exp (|z.arg| * |t|) * Real.exp ((m : ℝ) * (-Real.pi / 2 * |t|)) *
           Real.exp ((n : ℝ) * (-Real.pi / 2 * |t|)) *
           Real.exp (((q - m : ℕ) : ℝ) * (Real.pi / 2 * |t|)) *
           Real.exp (((p - n : ℕ) : ℝ) * (Real.pi / 2 * |t|)))) := by ring
    _ = Mz * (C₁ * C₂ * C₃ * C₄) *
          ((|t| ^ (P₁ + P₂ + P₃ + P₄) * Real.exp (-(η / 2) * |t|)) *
            Real.exp (-(η / 2) * |t|)) := by rw [hrpow_sum, hexp_sum]; ring
    _ ≤ Mz * (C₁ * C₂ * C₃ * C₄) * (1 * Real.exp (-(η / 2) * |t|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le_one (Real.exp_nonneg _))
          (by positivity)
    _ = Mz * (C₁ * C₂ * C₃ * C₄) * Real.exp (-(η / 2) * |t|) := by ring

lemma analyticAt_Gamma_of_ne_neg_nat {u : ℂ} (hu : ∀ r : ℕ, u ≠ -(r : ℂ)) :
    AnalyticAt ℂ Complex.Gamma u := by
  have hinv : AnalyticAt ℂ (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) u := by
    simpa [one_div] using (Complex.differentiable_one_div_Gamma.analyticAt u)
  have hne : (Complex.Gamma u)⁻¹ ≠ 0 := inv_ne_zero (Complex.Gamma_ne_zero hu)
  exact (hinv.inv hne).congr (Eventually.of_forall fun w ↦ inv_inv _)

lemma meromorphicAt_Gamma (u : ℂ) : MeromorphicAt Complex.Gamma u := by
  have hinv : AnalyticAt ℂ (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) u := by
    simpa [one_div] using (Complex.differentiable_one_div_Gamma.analyticAt u)
  exact hinv.meromorphicAt.inv.congr (Eventually.of_forall fun w ↦ inv_inv _)

/-- Analyticity of `meijerGIntegrand` away from the candidate poles of the numerator Gamma factors
when `z ≠ 0`. -/
lemma analyticAt_meijerGIntegrand {m n p q : ℕ} (hnp : n ≤ p) (hmq : m ≤ q)
    (a : Fin p → ℂ) (b : Fin q → ℂ) {z : ℂ} (hz : z ≠ 0) {s : ℂ}
    (hb : ∀ (j : Fin m) (r : ℕ), s ≠ b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ + (r : ℂ))
    (ha : ∀ (k : Fin n) (r : ℕ), s ≠ a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - 1 - (r : ℂ)) :
    AnalyticAt ℂ (meijerGIntegrand m n p q a b z) s := by
  have hzpow : AnalyticAt ℂ (fun w : ℂ ↦ z ^ w) s := by
    have heq : (fun w : ℂ ↦ z ^ w) = fun w : ℂ ↦ Complex.exp (Complex.log z * w) := by
      ext w
      rw [Complex.cpow_def_of_ne_zero hz]
    rw [heq]
    exact AnalyticAt.cexp (analyticAt_const.mul analyticAt_id)
  have hinvG : ∀ c : ℂ, AnalyticAt ℂ (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) c := fun c ↦ by
    simpa [one_div] using (Complex.differentiable_one_div_Gamma.analyticAt c)
  have hp1 : AnalyticAt ℂ
      (fun w : ℂ ↦ ∏ j : Fin m, Complex.Gamma (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ - w)) s := by
    refine Finset.analyticAt_fun_prod _ fun j _ ↦ ?_
    exact AnalyticAt.comp
      (analyticAt_Gamma_of_ne_neg_nat fun r hr ↦ hb j r (by linear_combination -hr))
      (analyticAt_const.sub analyticAt_id)
  have hp2 : AnalyticAt ℂ
      (fun w : ℂ ↦ ∏ k : Fin n, Complex.Gamma (1 - a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ + w)) s := by
    refine Finset.analyticAt_fun_prod _ fun k _ ↦ ?_
    exact AnalyticAt.comp
      (analyticAt_Gamma_of_ne_neg_nat fun r hr ↦ ha k r (by linear_combination hr))
      (analyticAt_const.add analyticAt_id)
  have hp3 : AnalyticAt ℂ
      (fun w : ℂ ↦ ∏ j : Fin (q - m),
        (Complex.Gamma (1 - b ⟨m + j.1, by omega⟩ + w))⁻¹) s :=
    Finset.analyticAt_fun_prod _ fun j _ ↦
      (hinvG _).comp_of_eq (analyticAt_const.add analyticAt_id) rfl
  have hp4 : AnalyticAt ℂ
      (fun w : ℂ ↦ ∏ j : Fin (p - n),
        (Complex.Gamma (a ⟨n + j.1, by omega⟩ - w))⁻¹) s :=
    Finset.analyticAt_fun_prod _ fun j _ ↦
      (hinvG _).comp_of_eq (analyticAt_const.sub analyticAt_id) rfl
  have hfun : meijerGIntegrand m n p q a b z = fun w ↦
      z ^ w * (((∏ j : Fin m, Complex.Gamma (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ - w)) *
        ∏ k : Fin n, Complex.Gamma (1 - a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ + w)) *
      ((∏ j : Fin (q - m), (Complex.Gamma (1 - b ⟨m + j.1, by omega⟩ + w))⁻¹) *
        ∏ j : Fin (p - n), (Complex.Gamma (a ⟨n + j.1, by omega⟩ - w))⁻¹)) := by
    ext w
    rw [meijerGIntegrand_apply, meijerGKernel_of_le hnp hmq]
  rw [hfun]
  exact hzpow.mul ((hp1.mul hp2).mul (hp3.mul hp4))

/-- Meromorphicity of `meijerGIntegrand` at every complex point when `z ≠ 0`. -/
lemma meromorphicAt_meijerGIntegrand {m n p q : ℕ} (hnp : n ≤ p) (hmq : m ≤ q)
    (a : Fin p → ℂ) (b : Fin q → ℂ) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    MeromorphicAt (meijerGIntegrand m n p q a b z) s := by
  have hzpow : AnalyticAt ℂ (fun w : ℂ ↦ z ^ w) s := by
    have heq : (fun w : ℂ ↦ z ^ w) = fun w : ℂ ↦ Complex.exp (Complex.log z * w) := by
      ext w
      rw [Complex.cpow_def_of_ne_zero hz]
    rw [heq]
    exact AnalyticAt.cexp (analyticAt_const.mul analyticAt_id)
  have hinvG : ∀ c : ℂ, AnalyticAt ℂ (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) c := fun c ↦ by
    simpa [one_div] using (Complex.differentiable_one_div_Gamma.analyticAt c)
  have hp1 : MeromorphicAt
      (fun w : ℂ ↦ ∏ j : Fin m, Complex.Gamma (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ - w)) s := by
    refine MeromorphicAt.fun_prod fun j _ ↦ ?_
    exact (meromorphicAt_Gamma _).comp_analyticAt (analyticAt_const.sub analyticAt_id)
  have hp2 : MeromorphicAt
      (fun w : ℂ ↦ ∏ k : Fin n, Complex.Gamma (1 - a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ + w)) s := by
    refine MeromorphicAt.fun_prod fun k _ ↦ ?_
    exact (meromorphicAt_Gamma _).comp_analyticAt (analyticAt_const.add analyticAt_id)
  have hp3 : AnalyticAt ℂ
      (fun w : ℂ ↦ ∏ j : Fin (q - m),
        (Complex.Gamma (1 - b ⟨m + j.1, by omega⟩ + w))⁻¹) s :=
    Finset.analyticAt_fun_prod _ fun j _ ↦
      (hinvG _).comp_of_eq (analyticAt_const.add analyticAt_id) rfl
  have hp4 : AnalyticAt ℂ
      (fun w : ℂ ↦ ∏ j : Fin (p - n),
        (Complex.Gamma (a ⟨n + j.1, by omega⟩ - w))⁻¹) s :=
    Finset.analyticAt_fun_prod _ fun j _ ↦
      (hinvG _).comp_of_eq (analyticAt_const.sub analyticAt_id) rfl
  have hfun : meijerGIntegrand m n p q a b z = fun w ↦
      z ^ w * (((∏ j : Fin m, Complex.Gamma (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ - w)) *
        ∏ k : Fin n, Complex.Gamma (1 - a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ + w)) *
      ((∏ j : Fin (q - m), (Complex.Gamma (1 - b ⟨m + j.1, by omega⟩ + w))⁻¹) *
        ∏ j : Fin (p - n), (Complex.Gamma (a ⟨n + j.1, by omega⟩ - w))⁻¹)) := by
    ext w
    rw [meijerGIntegrand_apply, meijerGKernel_of_le hnp hmq]
  rw [hfun]
  exact hzpow.meromorphicAt.mul ((hp1.mul hp2).mul (hp3.mul hp4).meromorphicAt)

/-- Integrability of `meijerGIntegrand` along any vertical line $\mathrm{Re}(s) = \sigma$ avoiding
the numerator Gamma poles when `z ≠ 0` lies in the convergence sector. -/
theorem integrable_meijerGIntegrand_vertical {m n p q : ℕ} (hnp : n ≤ p) (hmq : m ≤ q)
    (a : Fin p → ℂ) (b : Fin q → ℂ) {z : ℂ} (hz : z ≠ 0)
    (hsec : |z.arg| < ((m + n : ℝ) - (p + q : ℝ) / 2) * Real.pi) {σ : ℝ}
    (hσa : ∀ k : Fin n, (a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - 1).re < σ)
    (hσb : ∀ (j : Fin m) (r : ℕ), σ ≠ (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ + (r : ℂ)).re) :
    Integrable (fun t : ℝ ↦
      meijerGIntegrand m n p q a b z ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  let g : ℝ → ℂ := fun t ↦ meijerGIntegrand m n p q a b z ((σ : ℂ) + (t : ℂ) * Complex.I)
  have hg_cont : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have han := analyticAt_meijerGIntegrand hnp hmq a b hz (s := (σ : ℂ) + (t : ℂ) * Complex.I)
      (fun j r heq ↦ hσb j r (by simpa using congrArg Complex.re heq))
      (fun k r heq ↦ by
        have hre := congrArg Complex.re heq
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.I_im, mul_one, Complex.ofReal_im, sub_self, add_zero, Complex.sub_re,
          Complex.one_re, Complex.natCast_re] at hre
        have hk := hσa k
        simp only [Complex.sub_re, Complex.one_re] at hk
        linarith [Nat.cast_nonneg (α := ℝ) r])
    have hlin : Continuous (fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * Complex.I) := by fun_prop
    exact ContinuousAt.comp (g := meijerGIntegrand m n p q a b z)
      (f := fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * Complex.I) han.continuousAt hlin.continuousAt
  obtain ⟨T₀, hT₀1, C, _, δ, hδ, hbd⟩ :=
    exists_meijerGIntegrand_strip_exp_decay hnp hmq a b hz hsec σ σ
  have hexp_on : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-δ * t)) (Ioi T₀) := by
    have h0 : IntegrableOn (fun x : ℝ ↦ C * (x ^ ((1 : ℝ) - 1) * Real.exp (-(δ * x)))) (Ioi T₀) :=
      (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := 1) hδ
        (lt_of_lt_of_le zero_lt_one hT₀1)).const_mul C
    exact IntegrableOn.congr_fun h0 (fun t _ ↦ by simp [neg_mul]) measurableSet_Ioi
  have htail_pos : IntegrableOn g (Ioi T₀) := by
    refine hexp_on.mono' (hg_cont.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : T₀ < t)
    have ht0 : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hT₀1) ht.le
    have h := hbd σ ⟨le_rfl, le_rfl⟩ t (by rw [abs_of_pos ht0]; exact ht.le)
    rwa [abs_of_pos ht0] at h
  have htail_neg : IntegrableOn g (Iio (-T₀)) := by
    have hcomp : IntegrableOn (fun t : ℝ ↦ g (-t)) (Ioi T₀) := by
      refine hexp_on.mono'
        ((hg_cont.comp continuous_neg).continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : T₀ < t)
      have ht0 : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hT₀1) ht.le
      have h := hbd σ ⟨le_rfl, le_rfl⟩ (-t) (by rw [abs_neg, abs_of_pos ht0]; exact ht.le)
      rwa [abs_neg, abs_of_pos ht0] at h
    rw [← integrable_indicator_iff measurableSet_Ioi] at hcomp
    have hind : (Iio (-T₀)).indicator g =
        fun t : ℝ ↦ (Ioi T₀).indicator (fun u ↦ g (-u)) (-t) := by
      ext t
      by_cases ht : t < -T₀
      · have hnt : T₀ < -t := by linarith
        rw [indicator_of_mem ht, indicator_of_mem hnt, neg_neg]
      · have hnt : ¬ T₀ < -t := by linarith
        rw [indicator_of_notMem ht, indicator_of_notMem hnt]
    rw [← integrable_indicator_iff measurableSet_Iio, hind]
    exact hcomp.comp_neg
  have hmid : IntegrableOn g (Icc (-T₀) T₀) := hg_cont.continuousOn.integrableOn_Icc
  have hunion : (Iio (-T₀) ∪ Icc (-T₀) T₀) ∪ Ioi T₀ = univ := by
    ext t
    simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    rcases lt_or_ge t (-T₀) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt t T₀ with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  rw [← integrableOn_univ, ← hunion]
  exact (htail_neg.union hmid).union htail_pos

/-- General Cauchy rectangle contour-shift identity for `meijerGShiftedVertical`: any two vertical
abscissas $\sigma_1, \sigma_2$ lying strictly to the right of $(a_k - 1).\mathrm{re}$ ($k < n$) and
avoiding $\{(b_j + r).\mathrm{re}\}$ ($j < m$) yield the exact same shifted vertical value. -/
private lemma meijerGShiftedVertical_eq {m n p q : ℕ} (hnp : n ≤ p) (hmq : m ≤ q)
    (a : Fin p → ℂ) (b : Fin q → ℂ) {z : ℂ} (hz : z ≠ 0)
    (hsec : |z.arg| < ((m + n : ℝ) - (p + q : ℝ) / 2) * Real.pi) {σ₁ σ₂ : ℝ}
    (hσ₁a : ∀ k : Fin n, (a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - 1).re < σ₁)
    (hσ₁b : ∀ (j : Fin m) (r : ℕ), σ₁ ≠ (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ + (r : ℂ)).re)
    (hσ₂a : ∀ k : Fin n, (a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - 1).re < σ₂)
    (hσ₂b : ∀ (j : Fin m) (r : ℕ), σ₂ ≠ (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ + (r : ℂ)).re) :
    meijerGShiftedVertical m n p q a b z σ₁ = meijerGShiftedVertical m n p q a b z σ₂ := by
  classical
  -- Without loss of generality assume `σ₁ ≤ σ₂` by symmetry, and handle `σ₁ = σ₂` trivially.
  suffices hle_case : ∀ {c₁ c₂ : ℝ}, c₁ < c₂ →
      (∀ k : Fin n, (a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - 1).re < c₁) →
      (∀ (j : Fin m) (r : ℕ), c₁ ≠ (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ + (r : ℂ)).re) →
      (∀ (j : Fin m) (r : ℕ), c₂ ≠ (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ + (r : ℂ)).re) →
      meijerGShiftedVertical m n p q a b z c₁ = meijerGShiftedVertical m n p q a b z c₂ by
    rcases lt_trichotomy σ₁ σ₂ with hlt | rfl | hgt
    · exact hle_case hlt hσ₁a hσ₁b hσ₂b
    · rfl
    · exact (hle_case hgt hσ₂a hσ₂b hσ₁b).symm
  intro c₁ c₂ hc₁₂ hc₁a hc₁b hc₂b
  let F : ℂ → ℂ := meijerGIntegrand m n p q a b z
  -- The finite set of right poles in the strip `(c₁, c₂)`:
  let S : Finset ℂ := meijerGRightPolesBelow m q b c₂ \ meijerGRightPolesBelow m q b c₁
  have hsub_poles : meijerGRightPolesBelow m q b c₁ ⊆ meijerGRightPolesBelow m q b c₂ := by
    intro w hw
    rw [mem_meijerGRightPolesBelow_iff hmq] at hw ⊢
    exact ⟨hw.1, hw.2.trans hc₁₂⟩
  have hmem_S : ∀ w : ℂ, w ∈ S ↔
      (∃ (j : Fin m) (r : ℕ), w = b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ + (r : ℂ)) ∧
      c₁ < w.re ∧ w.re < c₂ := by
    intro w
    rw [Finset.mem_sdiff, mem_meijerGRightPolesBelow_iff hmq, mem_meijerGRightPolesBelow_iff hmq]
    constructor
    · rintro ⟨⟨⟨j, r, rfl⟩, hw2⟩, hnot1⟩
      have hle1 : c₁ ≤ (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ + (r : ℂ)).re :=
        not_lt.mp fun hlt1 ↦ hnot1 ⟨⟨j, r, rfl⟩, hlt1⟩
      exact ⟨⟨j, r, rfl⟩, lt_of_le_of_ne hle1 (hc₁b j r), hw2⟩
    · rintro ⟨hpol, hw1, hw2⟩
      exact ⟨⟨hpol, hw2⟩, fun ⟨_, hlt1⟩ ↦ (lt_irrefl _ (hw1.trans hlt1))⟩
  let P_near : Finset ℂ := meijerGRightPolesBelow m q b (c₂ + 1)
  let minSet (A : Finset ℝ) : ℝ :=
    if hA : A.Nonempty then min 1 (A.min' hA) else 1
  have hminSet_pos : ∀ (A : Finset ℝ), (∀ x ∈ A, 0 < x) → 0 < minSet A := by
    intro A hA_pos
    dsimp [minSet]
    split_ifs with hA
    · exact lt_min zero_lt_one (hA_pos _ (Finset.min'_mem A hA))
    · exact zero_lt_one
  have hminSet_le : ∀ (A : Finset ℝ) {x : ℝ}, x ∈ A → minSet A ≤ x := by
    intro A x hx
    dsimp [minSet]
    rw [dite_eq_left ⟨x, hx⟩]
    exact le_trans (min_le_right _ _) (Finset.min'_le A x hx)
  let gap_a' : ℝ := minSet ((Finset.univ : Finset (Fin n)).image
    fun k ↦ (c₁ - (a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - 1).re) / 2)
  have hgap_a'_pos : 0 < gap_a' := by
    refine hminSet_pos _ ?_
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    linarith [hc₁a k]
  let gap_b' : ℝ := minSet ((P_near \ S).image
    fun w ↦ min (|w.re - c₁| / 2) (|w.re - c₂| / 2))
  have hgap_b'_pos : 0 < gap_b' := by
    refine hminSet_pos _ ?_
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
    rw [Finset.mem_sdiff, mem_meijerGRightPolesBelow_iff hmq] at hw
    obtain ⟨⟨⟨j, r, rfl⟩, _⟩, _⟩ := hw
    have hne1 : (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ + (r : ℂ)).re - c₁ ≠ 0 :=
      sub_ne_zero.mpr (hc₁b j r).symm
    have hne2 : (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ + (r : ℂ)).re - c₂ ≠ 0 :=
      sub_ne_zero.mpr (hc₂b j r).symm
    exact lt_min (half_pos (abs_pos.mpr hne1)) (half_pos (abs_pos.mpr hne2))
  let εs : ℝ := min gap_a' (min gap_b' (1 / 2))
  have hεs_pos : 0 < εs := lt_min hgap_a'_pos (lt_min hgap_b'_pos (by norm_num))
  let R_pole : ℝ := 1 + ∑ w ∈ S, |w.im|
  have hR_pole_ge1 : 1 ≤ R_pole := by
    dsimp [R_pole]
    linarith [Finset.sum_nonneg fun w (_ : w ∈ S) ↦ abs_nonneg w.im]
  obtain ⟨T₀, hT₀1, C_dec, hC_dec, δ, hδ, hbd_dec⟩ :=
    exists_meijerGIntegrand_strip_exp_decay hnp hmq a b hz hsec c₁ c₂
  have hrect_res : ∀ R : ℝ, max R_pole T₀ ≤ R →
      (∫ x : ℝ in c₁..c₂, F ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
        (∫ x : ℝ in c₁..c₂, F ((x : ℂ) + (R : ℂ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in (-R)..R, F ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in (-R)..R, F ((c₁ : ℂ) + (y : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I * ∑ w ∈ S, TauCeti.Contour.residue F w := by
    intro R hR
    have hR_pole : R_pole ≤ R := (le_max_left _ _).trans hR
    let zL : ℂ := (c₁ : ℂ) + ((-R : ℝ) : ℂ) * Complex.I
    let zU : ℂ := (c₂ : ℂ) + (R : ℂ) * Complex.I
    let U : Set ℂ := Ioo (c₁ - εs) (c₂ + εs) ×ℂ Ioo (-R - 1) (R + 1)
    have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
    have hrect_sub : Complex.Rectangle zL zU ⊆ U := by
      rintro s ⟨hsre, hsim⟩
      simp only [zL, zU, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add] at hsre hsim
      rw [uIcc_of_le hc₁₂.le] at hsre
      rw [uIcc_of_le (by linarith)] at hsim
      exact ⟨⟨by linarith [hsre.1], by linarith [hsre.2]⟩,
        ⟨by linarith [hsim.1], by linarith [hsim.2]⟩⟩
    have hF_diff : DifferentiableOn ℂ F (U \ (↑S : Set ℂ)) := by
      rintro s ⟨⟨hsre, _⟩, hsS⟩
      refine (analyticAt_meijerGIntegrand hnp hmq a b hz ?_
        ?_).differentiableAt.differentiableWithinAt
      · intro j r heq
        apply hsS
        rw [Finset.mem_coe, hmem_S]
        refine ⟨⟨j, r, heq⟩, ?_⟩
        have hs_near : s ∈ P_near := by
          rw [mem_meijerGRightPolesBelow_iff hmq]
          refine ⟨⟨j, r, heq⟩, ?_⟩
          have : εs ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
          linarith [hsre.2]
        by_contra hnot_in
        have hs_diff : s ∈ P_near \ S := Finset.mem_sdiff.mpr ⟨hs_near, fun hS ↦
          hnot_in ((hmem_S s).mp hS).2⟩
        have hgb : gap_b' ≤ min (|s.re - c₁| / 2) (|s.re - c₂| / 2) :=
          hminSet_le _ (Finset.mem_image_of_mem _ hs_diff)
        have hεb : εs ≤ gap_b' := le_trans (min_le_right _ _) (min_le_left _ _)
        have hd1 : 2 * εs ≤ |s.re - c₁| := by
          have := le_trans hεb (le_trans hgb (min_le_left _ _)); linarith
        have hd2 : 2 * εs ≤ |s.re - c₂| := by
          have := le_trans hεb (le_trans hgb (min_le_right _ _)); linarith
        rcases le_or_gt s.re c₁ with hle1 | hgt1
        · rw [abs_of_nonpos (by linarith)] at hd1; linarith [hsre.1]
        · have hge2 : c₂ ≤ s.re := not_lt.mp fun hlt2 ↦ hnot_in ⟨hgt1, hlt2⟩
          rw [abs_of_nonneg (by linarith)] at hd2; linarith [hsre.2]
      · intro k r heq
        have hre := congrArg Complex.re heq
        simp only [Complex.sub_re, Complex.one_re, Complex.natCast_re] at hre
        have hga : gap_a' ≤ (c₁ - (a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - 1).re) / 2 :=
          hminSet_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
        have hεa : εs ≤ gap_a' := min_le_left _ _
        have hk_re : (a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - 1).re =
            (a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩).re - 1 := by simp
        linarith [hsre.1, Nat.cast_nonneg (α := ℝ) r]
    have hS_in_open : ∀ s ∈ S, s ∈ Ioo zL.re zU.re ×ℂ Ioo zL.im zU.im := by
      intro s hs
      obtain ⟨_, hs1, hs2⟩ := (hmem_S s).mp hs
      have him : |s.im| ≤ ∑ w ∈ S, |w.im| :=
        Finset.single_le_sum (fun w _ ↦ abs_nonneg w.im) hs
      have him_abs : |s.im| < R := by dsimp [R_pole] at hR_pole; linarith
      rcases abs_lt.mp him_abs with ⟨hi1, hi2⟩
      simp only [zL, zU, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      exact ⟨⟨hs1, hs2⟩, ⟨hi1, hi2⟩⟩
    have hoff : ∀ t ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary zL zU t ∉ (↑S : Set ℂ) := by
      intro t _ htS
      have hfr := Complex.rectBoundary_mem_frontier (z := zL) (w := zU) t
      have hint : Complex.rectBoundary zL zU t ∈ interior (Complex.Rectangle zL zU) := by
        rw [Complex.interior_rectangle (by simp [zL, zU, hc₁₂.le]) (by simp [zL, zU]; linarith)]
        exact hS_in_open _ (Finset.mem_coe.mp htS)
      exact disjoint_left.mp disjoint_interior_frontier hint hfr
    have hF_cont_fr : ContinuousOn F (frontier (Complex.Rectangle zL zU)) := by
      intro s hs
      have hsU : s ∈ U := hrect_sub ((Complex.isClosed_rectangle zL zU).frontier_subset hs)
      have hs_notS : s ∉ (↑S : Set ℂ) := fun hsS ↦ by
        have hint : s ∈ interior (Complex.Rectangle zL zU) := by
          rw [Complex.interior_rectangle (by simp [zL, zU, hc₁₂.le]) (by simp [zL, zU]; linarith)]
          exact hS_in_open _ (Finset.mem_coe.mp hsS)
        exact disjoint_left.mp disjoint_interior_frontier hint hs
      exact (hF_diff.continuousOn s ⟨hsU, hs_notS⟩).mono fun w hw ↦
        ⟨hrect_sub ((Complex.isClosed_rectangle zL zU).frontier_subset hw), fun hwS ↦ by
          have hint : w ∈ interior (Complex.Rectangle zL zU) := by
            rw [Complex.interior_rectangle (by simp [zL, zU, hc₁₂.le])
              (by simp [zL, zU]; linarith)]
            exact hS_in_open _ (Finset.mem_coe.mp hwS)
          exact disjoint_left.mp disjoint_interior_frontier hint hw⟩
    have hcrt := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hF_diff
      (fun s _ _ ↦ meromorphicAt_meijerGIntegrand hnp hmq a b hz s)
      (Complex.isPiecewiseC1On_rectBoundary zL zU)
      (fun t _ ↦ hrect_sub (Complex.rectBoundary_mem_rectangle t))
      (by simp) hoff (TauCeti.Contour.isNullHomologous_rectBoundary hrect_sub)
    rw [Complex.integral_rectBoundary hF_cont_fr] at hcrt
    simp only [zL, zU, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] at hcrt
    rw [hcrt]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (hS_in_open s hs), one_mul]
  have hhoriz : ∀ (sgn : ℝ → ℝ), (∀ R ≥ 0, |sgn R| = R) →
      Tendsto (fun R : ℝ ↦ ∫ x : ℝ in c₁..c₂, F ((x : ℂ) + (sgn R : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    intro sgn hsgn
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ C_dec * Real.exp (-δ * R) * |c₂ - c₁|) ?_ ?_
    · filter_upwards [eventually_ge_atTop T₀] with R hR
      have hR0 : 0 ≤ R := le_trans (by linarith) hR
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      rw [uIoc_of_le hc₁₂.le] at hx
      have h := hbd_dec x ⟨hx.1.le, hx.2⟩ (sgn R) (by rw [hsgn R hR0]; exact hR)
      rwa [hsgn R hR0] at h
    · have h0 : Tendsto (fun R : ℝ ↦ Real.exp (-δ * R)) atTop (𝓝 0) := by
        have hcomp := Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ) tendsto_id)
        exact hcomp.congr fun R ↦ by simp
      simpa using (h0.const_mul C_dec).mul_const |c₂ - c₁|
  have hbot := hhoriz (fun R ↦ -R) (fun R hR ↦ by rw [abs_neg, abs_of_nonneg hR])
  have htop := hhoriz id (fun R hR ↦ abs_of_nonneg hR)
  have hc₂a : ∀ k : Fin n, (a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - 1).re < c₂ :=
    fun k ↦ (hc₁a k).trans hc₁₂
  have hV₁ := MeasureTheory.intervalIntegral_tendsto_integral
    (integrable_meijerGIntegrand_vertical hnp hmq a b hz hsec hc₁a hc₁b)
    tendsto_neg_atTop_atBot tendsto_id
  have hV₂ := MeasureTheory.intervalIntegral_tendsto_integral
    (integrable_meijerGIntegrand_vertical hnp hmq a b hz hsec hc₂a hc₂b)
    tendsto_neg_atTop_atBot tendsto_id
  let rectLHS : ℝ → ℂ := fun R ↦
    (∫ x : ℝ in c₁..c₂, F ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
      (∫ x : ℝ in c₁..c₂, F ((x : ℂ) + (R : ℂ) * Complex.I)) +
      Complex.I • (∫ y : ℝ in (-R)..R, F ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I • (∫ y : ℝ in (-R)..R, F ((c₁ : ℂ) + (y : ℂ) * Complex.I))
  have hlim_lhs : Tendsto rectLHS atTop (𝓝 (0 - 0 +
      Complex.I • (∫ y : ℝ, F ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I • (∫ y : ℝ, F ((c₁ : ℂ) + (y : ℂ) * Complex.I)))) :=
    ((hbot.sub htop).add (hV₂.const_smul Complex.I)).sub (hV₁.const_smul Complex.I)
  have hlim_rhs : Tendsto rectLHS atTop
      (𝓝 (2 * (Real.pi : ℂ) * Complex.I * ∑ w ∈ S, TauCeti.Contour.residue F w)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max R_pole T₀)] with R hR
    exact (hrect_res R hR).symm
  have heq_lim := tendsto_nhds_unique hlim_lhs hlim_rhs
  simp only [sub_self, zero_add, smul_eq_mul] at heq_lim
  have hI_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
  have hdiv : ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (∫ y : ℝ, F ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (∫ y : ℝ, F ((c₁ : ℂ) + (y : ℂ) * Complex.I)) =
      ∑ w ∈ S, TauCeti.Contour.residue F w := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    apply mul_left_cancel₀ hI_ne
    have hcast : (((2 * Real.pi : ℝ)⁻¹ : ℂ)) = (2 * (Real.pi : ℂ))⁻¹ := by push_cast; rfl
    rw [hcast, mul_sub]
    have hcancel : ∀ u : ℂ,
        2 * (Real.pi : ℂ) * Complex.I * ((2 * (Real.pi : ℂ))⁻¹ * u) = Complex.I * u := fun u ↦ by
      field_simp [hpi]
    rw [hcancel, hcancel, heq_lim]
  have hsplit_sum : ∑ w ∈ meijerGRightPolesBelow m q b c₂, TauCeti.Contour.residue F w =
      (∑ w ∈ meijerGRightPolesBelow m q b c₁, TauCeti.Contour.residue F w) +
        ∑ w ∈ S, TauCeti.Contour.residue F w := by
    rw [← Finset.sum_sdiff hsub_poles, add_comm]
  dsimp only [meijerGShiftedVertical, F] at hdiv hsplit_sum ⊢
  rw [hsplit_sum]
  linear_combination -hdiv

/-- **Shifted vertical-line representation of `meijerG`** in the sectorial Mellin--Barnes regime
$2(m + n) > p + q$: for any $\sigma \in \mathbb{R}$ strictly to the right of all
$(a_k - 1).\mathrm{re}$ ($k < n$) and avoiding all $(b_j + r).\mathrm{re}$ ($j < m$), `meijerG`
equals the vertical integral along $\mathrm{Re}(s) = \sigma$ minus the finite sum of residues at
right-hand poles with real part $< \sigma$. -/
theorem meijerG_eq_shiftedVertical {m n p q : ℕ} (hnp : n ≤ p) (hmq : m ≤ q)
    (hsec_idx : p + q < 2 * (m + n)) (a : Fin p → ℂ) (b : Fin q → ℂ) {z : ℂ} (hz : z ≠ 0)
    (hsec : |z.arg| < ((m + n : ℝ) - (p + q : ℝ) / 2) * Real.pi) {σ : ℝ}
    (hσa : ∀ k : Fin n, (a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - 1).re < σ)
    (hσb : ∀ (j : Fin m) (r : ℕ), σ ≠ (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ + (r : ℂ)).re) :
    meijerG m n p q a b z =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
          (∫ t : ℝ, meijerGIntegrand m n p q a b z ((σ : ℂ) + (t : ℂ) * Complex.I)) -
        ∑ w ∈ meijerGRightPolesBelow m q b σ,
          TauCeti.Contour.residue (meijerGIntegrand m n p q a b z) w := by
  rw [meijerG, ite_eq_left ⟨hnp, hmq⟩, ite_eq_left hsec_idx]
  exact meijerGShiftedVertical_eq hnp hmq a b hz hsec
    (fun k ↦ meijerGRefSigma_gt p q a b ⟨k.1, lt_of_lt_of_le k.2 hnp⟩)
    (fun j r ↦ meijerGRefSigma_ne p q a b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ r)
    hσa hσb

/-- **Pure vertical Mellin--Barnes integral representation (`meijerG_eq_verticalIntegral`)**:
in the sectorial regime $2(m + n) > p + q$ with $z \ne 0$ and
$|\arg z| < ((m + n) - (p + q)/2)\pi$, for ANY vertical line $\sigma \in \mathbb{R}$ strictly
separating all left-hand poles $\mathrm{Re}(a_k - 1) < \sigma$ ($k < n$) from all right-hand poles
$\sigma < \mathrm{Re}(b_j)$ ($j < m$),
$$G^{m,n}_{p,q}(\mathbf{a}; \mathbf{b} \mid z)
  = \frac{1}{2\pi} \int_{-\infty}^{\infty} z^{\sigma + it} K(\sigma + it)\,dt.$$ -/
theorem meijerG_eq_verticalIntegral {m n p q : ℕ} (hnp : n ≤ p) (hmq : m ≤ q)
    (hsec_idx : p + q < 2 * (m + n)) (a : Fin p → ℂ) (b : Fin q → ℂ) {z : ℂ} (hz : z ≠ 0)
    (hsec : |z.arg| < ((m + n : ℝ) - (p + q : ℝ) / 2) * Real.pi) {σ : ℝ}
    (hσa : ∀ k : Fin n, (a ⟨k.1, lt_of_lt_of_le k.2 hnp⟩ - 1).re < σ)
    (hσb : ∀ j : Fin m, σ < (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩).re) :
    meijerG m n p q a b z =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t : ℝ, meijerGIntegrand m n p q a b z ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  have hσb_ne : ∀ (j : Fin m) (r : ℕ), σ ≠ (b ⟨j.1, lt_of_lt_of_le j.2 hmq⟩ + (r : ℂ)).re := by
    intro j r heq
    have := hσb j
    simp only [Complex.add_re, Complex.natCast_re] at heq
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hemp : meijerGRightPolesBelow m q b σ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [mem_meijerGRightPolesBelow_iff hmq] at hw
    obtain ⟨⟨j, r, rfl⟩, hlt⟩ := hw
    have := hσb j
    simp only [Complex.add_re, Complex.natCast_re] at hlt
    linarith [Nat.cast_nonneg (α := ℝ) r]
  rw [meijerG_eq_shiftedVertical hnp hmq hsec_idx a b hz hsec hσa hσb_ne, hemp, Finset.sum_empty,
    sub_zero]


end Papers.arxiv_2206_08815
