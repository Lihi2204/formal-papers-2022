module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiří Benedikt, Petr Girg, Lukáš Kotrla,
   Peter Takáč, "On the strong comparison principle for degenerate elliptic problems with
   convection", arXiv:2202.00106 (v1), https://arxiv.org/abs/2202.00106, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126267. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Degenerate Elliptic Comparison Principle with Convection: Core Definitions

This module defines the canonical analytic carriers, differential operators, weak solution
predicates on `TauCeti.W1p` and `TauCeti.W1p0`, comparison sets, structural hypotheses, and
variational energy functional for one-dimensional degenerate $p$-Laplacian boundary value
problems with convection and reaction under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2202.00106».openInterval`, `Papers.«arxiv-2202.00106».unitOpenInterval`,
  `Papers.«arxiv-2202.00106».sobolevExp`: open interval domains and clamped Sobolev exponent
  $p \mapsto \max(1, p) \in [1, \infty]$.
* `Papers.«arxiv-2202.00106».pLaplaceFlux`, `Papers.«arxiv-2202.00106».pLaplaceFluxInv`:
  the one-dimensional $p$-Laplacian flux $t \mapsto |t|^{p-2} t$ and its continuous strictly
  increasing inverse $y \mapsto |y|^{1/(p-1) - 1} y$, with derivative and $C^1$ regularity for
  $p > 2$.
* `Papers.«arxiv-2202.00106».secantDiffusion`, `Papers.«arxiv-2202.00106».secantDiffusionFunc`:
  the linearized secant diffusion coefficient
  $D(\xi, \eta) = (p - 1) \int_0^1 |(1 - \theta)\xi + \theta \eta|^{p-2}\,\mathrm{d}\theta$,
  together with the mean-value secant identity and Takáč's uniform lower bound
  $(p - 1) 2^{-p} \max(|\xi|, |\eta|)^{p-2} \le D(\xi, \eta)$.
* `Papers.«arxiv-2202.00106».IsWeakSolutionOn`, `Papers.«arxiv-2202.00106».IsWeakSolution`,
  `Papers.«arxiv-2202.00106».IsDirichletWeakSolution`: Sobolev weak solutions of
  $-(|u'|^{p-2} u')' - b(x) u' + \varphi(x, u) = f(x)$ tested against `TauCeti.W1p0`.
* `Papers.«arxiv-2202.00106».HypothesisM`, `Papers.«arxiv-2202.00106».coincidenceSet`,
  `Papers.«arxiv-2202.00106».strictComparisonSet`, `Papers.«arxiv-2202.00106».HypothesisHpm1`,
  `Papers.«arxiv-2202.00106».HypothesisH0`, `Papers.«arxiv-2202.00106».reactionPotential`,
  `Papers.«arxiv-2202.00106».dirichletEnergy`: structural monotonicity and source comparison
  hypotheses, coincidence/comparison sets $P_0, P_1$, and variational energy functional.

## Source correspondence

* Problem formulations `\eqref{e:ell_PDE}`, `\eqref{eq:WCP}`, `\eqref{eq:intro:counter}`, and
  `\eqref{eqs:SCP}` in `arXiv:2202.00106v1` (§1.2–§1.3, §2.1, §3.1).
* Variational energy functional `\eqref{energy:ell_PDE}` in `arXiv:2202.00106v1` (§1.4).
* Hypothesis **(M)** `\eqref{hypo:b,phi}` and secant formula `\eqref{e:(u'-v')}` in
  `arXiv:2202.00106v1` (§2.1).
* Secant diffusion lower bound `\eqref{e:D(u',v')}`, sets $P_0, P_1$, Hypothesis
  $\mathbf{H}_{\pm 1}$, and Hypothesis $\mathbf{H}_0$ in `arXiv:2202.00106v1` (§3.1–§3.3).
-/

public section

namespace Papers.arxiv_2202_00106

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

/-! ### Open intervals and clamped Sobolev exponent -/

/-- The open interval $(a, c) \subset \mathbb{R}$ packaged as an element of
`TopologicalSpace.Opens ℝ`. -/
@[expose]
def openInterval (a c : ℝ) : Opens ℝ := ⟨Set.Ioo a c, isOpen_Ioo⟩

theorem openInterval_def (a c : ℝ) : openInterval a c = ⟨Set.Ioo a c, isOpen_Ioo⟩ := by rfl

@[simp]
theorem coe_openInterval (a c : ℝ) : (openInterval a c : Set ℝ) = Set.Ioo a c := by rfl

@[simp]
theorem mem_openInterval_iff {a c x : ℝ} : x ∈ openInterval a c ↔ x ∈ Set.Ioo a c := Iff.rfl

/-- Inclusion of open intervals $(a', c') \subseteq (a, c)$ when $a \le a'$ and $c' \le c$. -/
theorem openInterval_le_openInterval {a c a' c' : ℝ} (ha : a ≤ a') (hc : c' ≤ c) :
    openInterval a' c' ≤ openInterval a c :=
  Set.Ioo_subset_Ioo ha hc

/-- The reference open interval $(-1, 1) \subset \mathbb{R}$ in `TopologicalSpace.Opens ℝ`. -/
@[expose]
def unitOpenInterval : Opens ℝ := openInterval (-1) 1

theorem unitOpenInterval_def : unitOpenInterval = openInterval (-1) 1 := by rfl

@[simp]
theorem coe_unitOpenInterval : (unitOpenInterval : Set ℝ) = Set.Ioo (-1) 1 := by rfl

@[simp]
theorem mem_unitOpenInterval_iff {x : ℝ} : x ∈ unitOpenInterval ↔ x ∈ Set.Ioo (-1) 1 := Iff.rfl

/-- Clamped Sobolev integrability exponent $\max(1, p) \in [1, \infty]$, ensuring
`Fact (1 ≤ sobolevExp p)` holds typeclass-automatically for every real parameter `p`. -/
noncomputable def sobolevExp (p : ℝ) : ℝ≥0∞ := max 1 (ENNReal.ofReal p)

theorem sobolevExp_def (p : ℝ) : sobolevExp p = max 1 (ENNReal.ofReal p) := by rfl

/-- Automatic `Fact (1 ≤ sobolevExp p)` instance scoped to `Papers.«arxiv-2202.00106»`. -/
scoped instance instFactOneLeSobolevExp (p : ℝ) : Fact (1 ≤ sobolevExp p) := ⟨le_max_left _ _⟩

@[simp]
theorem one_le_sobolevExp (p : ℝ) : 1 ≤ sobolevExp p := le_max_left _ _

@[simp]
theorem sobolevExp_of_one_le {p : ℝ} (hp : 1 ≤ p) : sobolevExp p = ENNReal.ofReal p := by
  rw [sobolevExp_def, max_eq_right (ENNReal.one_le_ofReal.mpr hp)]

@[simp]
theorem sobolevExp_ne_top (p : ℝ) : sobolevExp p ≠ ⊤ := by
  rw [sobolevExp_def]
  exact (max_lt_iff.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩).ne

/-- Evaluation of `(sobolevExp p).toReal` when $p \ge 1$. -/
theorem toReal_sobolevExp_of_one_le {p : ℝ} (hp : 1 ≤ p) : (sobolevExp p).toReal = p := by
  rw [sobolevExp_of_one_le hp, ENNReal.toReal_ofReal (by linarith)]

/-! ### One-dimensional $p$-Laplacian flux and its inverse -/

/-- The one-dimensional $p$-Laplacian flux function $t \mapsto |t|^{p-2} t$. -/
noncomputable def pLaplaceFlux (p t : ℝ) : ℝ := |t| ^ (p - 2) * t

theorem pLaplaceFlux_def : pLaplaceFlux = fun p t ↦ |t| ^ (p - 2) * t := by rfl

theorem pLaplaceFlux_apply (p t : ℝ) : pLaplaceFlux p t = |t| ^ (p - 2) * t := by rfl

@[simp]
theorem pLaplaceFlux_zero (p : ℝ) : pLaplaceFlux p 0 = 0 := by
  rw [pLaplaceFlux_apply, mul_zero]

@[simp]
theorem pLaplaceFlux_one (p : ℝ) : pLaplaceFlux p 1 = 1 := by
  rw [pLaplaceFlux_apply, abs_one, Real.one_rpow, mul_one]

/-- Oddness of the $p$-Laplacian flux: $\Phi_p(-t) = -\Phi_p(t)$. -/
@[simp]
theorem pLaplaceFlux_neg (p t : ℝ) : pLaplaceFlux p (-t) = -pLaplaceFlux p t := by
  rw [pLaplaceFlux_apply, pLaplaceFlux_apply, abs_neg, mul_neg]

/-- Evaluation of `pLaplaceFlux` on nonnegative arguments for $p > 1$. -/
theorem pLaplaceFlux_of_nonneg {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    pLaplaceFlux p t = t ^ (p - 1) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [pLaplaceFlux_zero, Real.zero_rpow (by linarith)]
  · rw [pLaplaceFlux_apply, abs_of_pos ht_pos, show p - 1 = (p - 2) + 1 by ring,
      Real.rpow_add ht_pos, Real.rpow_one]

/-- Evaluation of `pLaplaceFlux` on nonpositive arguments for $p > 1$. -/
theorem pLaplaceFlux_of_nonpos {p t : ℝ} (hp : 1 < p) (ht : t ≤ 0) :
    pLaplaceFlux p t = -((-t) ^ (p - 1)) := by
  have h := pLaplaceFlux_of_nonneg hp (neg_nonneg.mpr ht)
  rw [pLaplaceFlux_neg] at h
  linarith

/-- Magnitude of the $p$-Laplacian flux: $|\Phi_p(t)| = |t|^{p-1}$ for $p > 1$. -/
theorem abs_pLaplaceFlux {p : ℝ} (hp : 1 < p) (t : ℝ) :
    |pLaplaceFlux p t| = |t| ^ (p - 1) := by
  rcases le_total 0 t with ht | ht
  · rw [pLaplaceFlux_of_nonneg hp ht, abs_of_nonneg ht, abs_of_nonneg (Real.rpow_nonneg ht _)]
  · rw [pLaplaceFlux_of_nonpos hp ht, abs_neg, abs_of_nonpos ht,
      abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr ht) _)]

/-- Strict positivity characterization for `pLaplaceFlux` when $p > 1$. -/
theorem pLaplaceFlux_pos_iff {p : ℝ} (hp : 1 < p) {t : ℝ} :
    0 < pLaplaceFlux p t ↔ 0 < t := by
  refine ⟨fun h ↦ ?_, fun ht ↦ ?_⟩
  · by_contra ht
    push Not at ht
    rw [pLaplaceFlux_of_nonpos hp ht] at h
    linarith [Real.rpow_nonneg (neg_nonneg.mpr ht) (p - 1)]
  · rw [pLaplaceFlux_of_nonneg hp ht.le]
    exact Real.rpow_pos_of_pos ht _

/-- Nonnegativity characterization for `pLaplaceFlux` when $p > 1$. -/
theorem pLaplaceFlux_nonneg_iff {p : ℝ} (hp : 1 < p) {t : ℝ} :
    0 ≤ pLaplaceFlux p t ↔ 0 ≤ t := by
  refine ⟨fun h ↦ ?_, fun ht ↦ ?_⟩
  · by_contra ht
    push Not at ht
    have hneg : 0 < pLaplaceFlux p (-t) := (pLaplaceFlux_pos_iff hp).mpr (neg_pos.mpr ht)
    rw [pLaplaceFlux_neg] at hneg
    linarith
  · rw [pLaplaceFlux_of_nonneg hp ht]
    exact Real.rpow_nonneg ht _

/-- Zero-locus characterization for `pLaplaceFlux` when $p > 1$. -/
theorem pLaplaceFlux_eq_zero_iff {p : ℝ} (hp : 1 < p) {t : ℝ} :
    pLaplaceFlux p t = 0 ↔ t = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, pLaplaceFlux_zero]⟩
  have h1 : 0 ≤ t := (pLaplaceFlux_nonneg_iff hp).mp h.ge
  have h2 : 0 ≤ -t := (pLaplaceFlux_nonneg_iff hp).mp (by rw [pLaplaceFlux_neg, h, neg_zero])
  linarith

/-- Strict monotonicity of $t \mapsto |t|^{p-2} t$ on $\mathbb{R}$ for $p > 1$. -/
theorem strictMono_pLaplaceFlux {p : ℝ} (hp : 1 < p) : StrictMono (pLaplaceFlux p) := by
  intro x y hxy
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases le_or_gt 0 y with hy | hy
    · have hp' : 0 < pLaplaceFlux p (-x) := (pLaplaceFlux_pos_iff hp).mpr (neg_pos.mpr hx)
      rw [pLaplaceFlux_neg] at hp'
      exact (neg_pos.mp hp').trans_le ((pLaplaceFlux_nonneg_iff hp).mpr hy)
    · rw [pLaplaceFlux_of_nonpos hp hx.le, pLaplaceFlux_of_nonpos hp hy.le, neg_lt_neg_iff]
      exact Real.rpow_lt_rpow (by linarith) (by linarith) (by linarith)
  · rw [pLaplaceFlux_zero]
    exact (pLaplaceFlux_pos_iff hp).mpr hxy
  · rw [pLaplaceFlux_of_nonneg hp hx.le, pLaplaceFlux_of_nonneg hp (hx.trans hxy).le]
    exact Real.rpow_lt_rpow hx.le hxy (by linarith)

/-- Continuity of $t \mapsto |t|^{p-2} t$ on $\mathbb{R}$ for $p > 1$. -/
theorem continuous_pLaplaceFlux {p : ℝ} (hp : 1 < p) : Continuous (pLaplaceFlux p) := by
  have hpos : ContinuousOn (pLaplaceFlux p) (Set.Ici 0) :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).congr
      fun _ hx ↦ pLaplaceFlux_of_nonneg hp hx
  have hneg : ContinuousOn (pLaplaceFlux p) (Set.Iic 0) :=
    ((continuousOn_id.neg.rpow_const fun _ _ ↦ Or.inr (by linarith)).neg).congr
      fun _ hx ↦ pLaplaceFlux_of_nonpos hp hx
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
  exact hneg.union_of_isClosed hpos isClosed_Iic isClosed_Ici

/-- Classical derivative of $t \mapsto |t|^{p-2} t$ on $\mathbb{R}$ in the degenerate regime
$p > 2$. -/
theorem hasDerivAt_pLaplaceFlux {p : ℝ} (hp : 2 < p) (t : ℝ) :
    HasDerivAt (pLaplaceFlux p) ((p - 1) * |t| ^ (p - 2)) t := by
  have hp1 : 1 < p := by linarith
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hd : HasDerivAt (fun s : ℝ ↦ s ^ (p - 1)) ((p - 1) * (-t) ^ (p - 1 - 1)) (-t) :=
      Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr ht).ne')
    have hcomp := (hd.comp t (hasDerivAt_id t).neg).neg
    rw [show -(((p - 1) * (-t) ^ (p - 1 - 1)) * (-1)) = (p - 1) * |t| ^ (p - 2) by
      rw [abs_of_neg ht]; ring_nf] at hcomp
    exact hcomp.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds ht) fun _ hs ↦ pLaplaceFlux_of_nonpos hp1 hs.le)
  · rw [abs_zero, Real.zero_rpow (by linarith), mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Continuous fun s : ℝ ↦ |s| ^ (p - 2) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have hlim : Tendsto (fun s : ℝ ↦ |s| ^ (p - 2)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : p - 2 ≠ 0)] using
        (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    simp only [smul_eq_mul, zero_add, pLaplaceFlux_apply]
    field_simp
    ring
  · have hd : HasDerivAt (fun s : ℝ ↦ s ^ (p - 1)) ((p - 1) * t ^ (p - 1 - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    rw [show (p - 1) * t ^ (p - 1 - 1) = (p - 1) * |t| ^ (p - 2) by
      rw [abs_of_pos ht]; ring_nf] at hd
    exact hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun _ hs ↦ pLaplaceFlux_of_nonneg hp1 hs.le)

/-- Continuous differentiability of $t \mapsto |t|^{p-2} t$ on $\mathbb{R}$ for $p > 2$. -/
theorem contDiff_pLaplaceFlux {p : ℝ} (hp : 2 < p) : ContDiff ℝ 1 (pLaplaceFlux p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_pLaplaceFlux hp t).differentiableAt, ?_⟩
  rw [show deriv (pLaplaceFlux p) = fun t ↦ (p - 1) * |t| ^ (p - 2) from
    funext fun t ↦ (hasDerivAt_pLaplaceFlux hp t).deriv]
  exact continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))

/-- Inverse of the one-dimensional $p$-Laplacian flux: $y \mapsto |y|^{1/(p-1) - 1} y$. -/
noncomputable def pLaplaceFluxInv (p y : ℝ) : ℝ := |y| ^ ((1 : ℝ) / (p - 1) - 1) * y

theorem pLaplaceFluxInv_def :
    pLaplaceFluxInv = fun p y ↦ |y| ^ ((1 : ℝ) / (p - 1) - 1) * y := by rfl

theorem pLaplaceFluxInv_apply (p y : ℝ) :
    pLaplaceFluxInv p y = |y| ^ ((1 : ℝ) / (p - 1) - 1) * y := by rfl

/-- Identification of `pLaplaceFluxInv p` with `pLaplaceFlux (1 / (p - 1) + 1)`. -/
theorem pLaplaceFluxInv_eq_pLaplaceFlux (p y : ℝ) :
    pLaplaceFluxInv p y = pLaplaceFlux ((1 : ℝ) / (p - 1) + 1) y := by
  rw [pLaplaceFluxInv_apply, pLaplaceFlux_apply]
  ring_nf

@[simp]
theorem pLaplaceFluxInv_zero (p : ℝ) : pLaplaceFluxInv p 0 = 0 := by
  rw [pLaplaceFluxInv_apply, mul_zero]

@[simp]
theorem pLaplaceFluxInv_neg (p y : ℝ) : pLaplaceFluxInv p (-y) = -pLaplaceFluxInv p y := by
  rw [pLaplaceFluxInv_eq_pLaplaceFlux, pLaplaceFlux_neg, ← pLaplaceFluxInv_eq_pLaplaceFlux]

/-- Continuity of `pLaplaceFluxInv p` for $p > 1$. -/
theorem continuous_pLaplaceFluxInv {p : ℝ} (hp : 1 < p) : Continuous (pLaplaceFluxInv p) := by
  have hq : 1 < (1 : ℝ) / (p - 1) + 1 := by
    linarith [div_pos one_pos (sub_pos.mpr hp)]
  rw [funext (pLaplaceFluxInv_eq_pLaplaceFlux p)]
  exact continuous_pLaplaceFlux hq

/-- Strict monotonicity of `pLaplaceFluxInv p` for $p > 1$. -/
theorem strictMono_pLaplaceFluxInv {p : ℝ} (hp : 1 < p) : StrictMono (pLaplaceFluxInv p) := by
  have hq : 1 < (1 : ℝ) / (p - 1) + 1 := by
    linarith [div_pos one_pos (sub_pos.mpr hp)]
  intro x y hxy
  rw [pLaplaceFluxInv_eq_pLaplaceFlux, pLaplaceFluxInv_eq_pLaplaceFlux]
  exact strictMono_pLaplaceFlux hq hxy

private lemma pLaplaceFlux_pLaplaceFluxInv_of_nonneg {p y : ℝ} (hp : 1 < p) (hy : 0 ≤ y) :
    pLaplaceFlux p (pLaplaceFluxInv p y) = y := by
  have hq : 1 < (1 : ℝ) / (p - 1) + 1 := by linarith [div_pos one_pos (sub_pos.mpr hp)]
  rw [pLaplaceFluxInv_eq_pLaplaceFlux, pLaplaceFlux_of_nonneg hq hy,
    show (1 : ℝ) / (p - 1) + 1 - 1 = (1 : ℝ) / (p - 1) by ring,
    pLaplaceFlux_of_nonneg hp (Real.rpow_nonneg hy _), ← Real.rpow_mul hy,
    one_div_mul_cancel (by linarith), Real.rpow_one]

/-- Right-inverse identity $\Phi_p(\Phi_p^{-1}(y)) = y$ for $p > 1$. -/
@[simp]
theorem pLaplaceFlux_pLaplaceFluxInv {p : ℝ} (hp : 1 < p) (y : ℝ) :
    pLaplaceFlux p (pLaplaceFluxInv p y) = y := by
  rcases le_total 0 y with hy | hy
  · exact pLaplaceFlux_pLaplaceFluxInv_of_nonneg hp hy
  · have h := pLaplaceFlux_pLaplaceFluxInv_of_nonneg hp (neg_nonneg.mpr hy)
    rw [pLaplaceFluxInv_neg, pLaplaceFlux_neg] at h
    linarith

/-- Left-inverse identity $\Phi_p^{-1}(\Phi_p(t)) = t$ for $p > 1$. -/
@[simp]
theorem pLaplaceFluxInv_pLaplaceFlux {p : ℝ} (hp : 1 < p) (t : ℝ) :
    pLaplaceFluxInv p (pLaplaceFlux p t) = t :=
  (strictMono_pLaplaceFlux hp).injective (pLaplaceFlux_pLaplaceFluxInv hp _)

/-! ### Secant diffusion coefficient and Takáč's lower bound -/

/-- Linearized secant diffusion coefficient
$D(\xi, \eta) = (p - 1) \int_0^1 |(1 - \theta)\xi + \theta \eta|^{p-2}\,\mathrm{d}\theta$. -/
noncomputable def secantDiffusion (p ξ η : ℝ) : ℝ :=
  (p - 1) * ∫ θ in (0 : ℝ)..1, |(1 - θ) * ξ + θ * η| ^ (p - 2)

theorem secantDiffusion_def :
    secantDiffusion =
      fun p ξ η ↦ (p - 1) * ∫ θ in (0 : ℝ)..1, |(1 - θ) * ξ + θ * η| ^ (p - 2) := by rfl

theorem secantDiffusion_apply (p ξ η : ℝ) :
    secantDiffusion p ξ η =
      (p - 1) * ∫ θ in (0 : ℝ)..1, |(1 - θ) * ξ + θ * η| ^ (p - 2) := by rfl

/-- Symmetry $D(\xi, \eta) = D(\eta, \xi)$ under $\theta \mapsto 1 - \theta$. -/
theorem secantDiffusion_comm (p ξ η : ℝ) :
    secantDiffusion p ξ η = secantDiffusion p η ξ := by
  rw [secantDiffusion_apply, secantDiffusion_apply]
  congr 1
  have h := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ |(1 - θ) * ξ + θ * η| ^ (p - 2)) (1 : ℝ) (a := 0) (b := 1)
  rw [sub_self, sub_zero] at h
  rw [← h]
  exact intervalIntegral.integral_congr fun θ _ ↦ by
    rw [show (1 - (1 - θ)) * ξ + (1 - θ) * η = (1 - θ) * η + θ * ξ by ring]

/-- Evaluation of `secantDiffusion` along the diagonal $\xi = \eta$. -/
theorem secantDiffusion_self (p ξ : ℝ) :
    secantDiffusion p ξ ξ = (p - 1) * |ξ| ^ (p - 2) := by
  rw [secantDiffusion_apply, intervalIntegral.integral_congr (g := fun _ ↦ |ξ| ^ (p - 2))
    (fun θ _ ↦ by rw [show (1 - θ) * ξ + θ * ξ = ξ by ring]),
    intervalIntegral.integral_const, sub_zero, one_smul]

@[simp]
theorem secantDiffusion_zero_zero {p : ℝ} (hp : 2 < p) : secantDiffusion p 0 0 = 0 := by
  rw [secantDiffusion_self, abs_zero, Real.zero_rpow (by linarith), mul_zero]

/-- Nonnegativity of `secantDiffusion` for $p > 2$. -/
theorem secantDiffusion_nonneg {p : ℝ} (hp : 2 < p) (ξ η : ℝ) :
    0 ≤ secantDiffusion p ξ η := by
  rw [secantDiffusion_apply]
  exact mul_nonneg (by linarith) <|
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

/-- Joint continuity of $(\xi, \eta) \mapsto D(\xi, \eta)$ on $\mathbb{R} \times \mathbb{R}$ for
$p > 2$. -/
theorem continuous_secantDiffusion {p : ℝ} (hp : 2 < p) :
    Continuous fun q : ℝ × ℝ ↦ secantDiffusion p q.1 q.2 := by
  simp_rw [secantDiffusion_apply]
  refine continuous_const.mul <|
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) (θ : ℝ) ↦ |(1 - θ) * q.1 + θ * q.2| ^ (p - 2)) ?_ 0 1
  have hlin : Continuous fun z : (ℝ × ℝ) × ℝ ↦ (1 - z.2) * z.1.1 + z.2 * z.1.2 :=
    ((continuous_const.sub continuous_snd).mul (continuous_fst.comp continuous_fst)).add
      (continuous_snd.mul (continuous_snd.comp continuous_fst))
  exact (continuous_abs.comp hlin).rpow_const fun _ ↦ Or.inr (by linarith)

/-- Mean-value secant factorization of $p$-Laplacian flux differences for $p > 2$:
$|\xi|^{p-2} \xi - |\eta|^{p-2} \eta = D(\xi, \eta)(\xi - \eta)$. -/
theorem pLaplaceFlux_sub_eq_secantDiffusion {p : ℝ} (hp : 2 < p) (ξ η : ℝ) :
    pLaplaceFlux p ξ - pLaplaceFlux p η = secantDiffusion p ξ η * (ξ - η) := by
  have hc : Continuous fun s : ℝ ↦ (p - 1) * |s| ^ (p - 2) :=
    continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
  have hftc := intervalIntegral.integral_unitInterval_deriv_eq_sub
    (𝕜 := ℝ) (E := ℝ) (f := pLaplaceFlux p)
    (f' := fun s ↦ (p - 1) * |s| ^ (p - 2)) (z₀ := ξ) (z₁ := η - ξ)
    (hc.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
    (fun _ _ ↦ hasDerivAt_pLaplaceFlux hp _)
  rw [show ξ + (η - ξ) = η by ring, smul_eq_mul] at hftc
  have hint : (∫ θ in (0 : ℝ)..1, (p - 1) * |ξ + θ • (η - ξ)| ^ (p - 2)) =
      secantDiffusion p ξ η := by
    rw [secantDiffusion_apply, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      rw [show ξ + θ • (η - ξ) = (1 - θ) * ξ + θ * η by simp only [smul_eq_mul]; ring]
  rw [hint] at hftc
  linarith

/-- Equivalence of $\sup_{\theta \in [0, 1]} |(1 - \theta)\xi + \theta \eta|$ with
$\max(|\xi|, |\eta|)$. -/
theorem sSup_abs_convexCombo_Icc (ξ η : ℝ) :
    sSup ((fun θ : ℝ ↦ |(1 - θ) * ξ + θ * η|) '' Set.Icc 0 1) = max |ξ| |η| := by
  have hne : ((fun θ : ℝ ↦ |(1 - θ) * ξ + θ * η|) '' Set.Icc 0 1).Nonempty :=
    ⟨|(1 - 0) * ξ + 0 * η|, 0, Set.left_mem_Icc.mpr zero_le_one, rfl⟩
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) 1, |(1 - θ) * ξ + θ * η| ≤ max |ξ| |η| := by
    rintro θ ⟨h0, h1⟩
    calc
      |(1 - θ) * ξ + θ * η| ≤ |(1 - θ) * ξ| + |θ * η| := abs_add_le _ _
      _ = (1 - θ) * |ξ| + θ * |η| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg h0]
      _ ≤ (1 - θ) * max |ξ| |η| + θ * max |ξ| |η| :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) h0)
      _ = max |ξ| |η| := by ring
  have hbdd : BddAbove ((fun θ : ℝ ↦ |(1 - θ) * ξ + θ * η|) '' Set.Icc 0 1) :=
    ⟨max |ξ| |η|, by rintro _ ⟨θ, hθ, rfl⟩; exact hpt θ hθ⟩
  refine le_antisymm (csSup_le hne (by rintro _ ⟨θ, hθ, rfl⟩; exact hpt θ hθ)) (max_le ?_ ?_)
  · exact le_csSup hbdd ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp⟩
  · exact le_csSup hbdd ⟨1, Set.right_mem_Icc.mpr zero_le_one, by simp⟩

private lemma max_abs_rpow_le_integral_of_abs_le {p ξ η : ℝ} (hp : 2 < p) (hle : |η| ≤ |ξ|) :
    (2 : ℝ) ^ (-p) * |ξ| ^ (p - 2) ≤
      ∫ θ in (0 : ℝ)..1, |(1 - θ) * ξ + θ * η| ^ (p - 2) := by
  have hp2 : 0 ≤ p - 2 := by linarith
  have hcont : Continuous fun θ : ℝ ↦ |(1 - θ) * ξ + θ * η| ^ (p - 2) :=
    ((continuous_const.sub continuous_id).mul continuous_const |>.add
      (continuous_id.mul continuous_const)).abs.rpow_const fun _ ↦ Or.inr hp2
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (1 / 4 : ℝ))
    (hcont.intervalIntegrable (μ := volume) (1 / 4 : ℝ) 1)).symm
  have htail : 0 ≤ ∫ θ in (1 / 4 : ℝ)..1, |(1 - θ) * ξ + θ * η| ^ (p - 2) :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (1 / 4),
      ((1 / 2 : ℝ) * |ξ|) ^ (p - 2) ≤ |(1 - θ) * ξ + θ * η| ^ (p - 2) := by
    intro θ ⟨h0, h14⟩
    refine Real.rpow_le_rpow (by positivity) ?_ hp2
    have htri : |(1 - θ) * ξ| - |θ * η| ≤ |(1 - θ) * ξ + θ * η| := by
      simpa [sub_neg_eq_add] using abs_sub_abs_le_abs_sub ((1 - θ) * ξ) (-(θ * η))
    rw [abs_mul, abs_of_nonneg (by linarith), abs_mul, abs_of_nonneg h0] at htri
    linarith [mul_le_mul_of_nonneg_left hle h0,
      mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ 1 - 2 * θ) (abs_nonneg ξ)]
  have hint_le := intervalIntegral.integral_mono_on (a := 0) (b := 1 / 4) (by norm_num)
    (intervalIntegrable_const (μ := volume)) (hcont.intervalIntegrable (μ := volume) _ _) hpt
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    Real.mul_rpow (by norm_num) (abs_nonneg ξ), ← mul_assoc] at hint_le
  have hexp : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (p - 2) = (2 : ℝ) ^ (-p) := by
    have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast]
      norm_num
    have h2 : (1 / 2 : ℝ) ^ (p - 2) = (2 : ℝ) ^ (-(p - 2)) := by
      rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
    rw [h4, h2, ← Real.rpow_add two_pos]
    ring_nf
  rw [hexp] at hint_le
  linarith

/-- Takáč's uniform lower bound for the secant diffusion coefficient when $p > 2$:
$(p - 1) 2^{-p} \max(|\xi|, |\eta|)^{p-2} \le D(\xi, \eta)$. -/
theorem takac_secantDiffusion_le {p : ℝ} (hp : 2 < p) (ξ η : ℝ) :
    (p - 1) * (2 : ℝ) ^ (-p) * max |ξ| |η| ^ (p - 2) ≤ secantDiffusion p ξ η := by
  rcases le_total |η| |ξ| with hle | hle
  · rw [max_eq_left hle, secantDiffusion_apply, mul_assoc]
    exact mul_le_mul_of_nonneg_left (max_abs_rpow_le_integral_of_abs_le hp hle) (by linarith)
  · rw [max_eq_right hle, secantDiffusion_comm, secantDiffusion_apply, mul_assoc]
    exact mul_le_mul_of_nonneg_left (max_abs_rpow_le_integral_of_abs_le hp hle) (by linarith)

/-- Strict positivity of `secantDiffusion p ξ η` when $p > 2$ and $(\xi, \eta) \ne (0, 0)$. -/
theorem secantDiffusion_pos_of_ne_zero {p ξ η : ℝ} (hp : 2 < p) (h : ξ ≠ 0 ∨ η ≠ 0) :
    0 < secantDiffusion p ξ η := by
  have hmax : 0 < max |ξ| |η| :=
    h.elim (fun hξ ↦ (abs_pos.mpr hξ).trans_le (le_max_left _ _))
      (fun hη ↦ (abs_pos.mpr hη).trans_le (le_max_right _ _))
  refine lt_of_lt_of_le ?_ (takac_secantDiffusion_le hp ξ η)
  exact mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos two_pos _))
    (Real.rpow_pos_of_pos hmax _)

/-- Pointwise secant diffusion coefficient $D(u', v')(x)$ along two functions on $[-1, 1]$,
using `derivWithin` on `Set.Icc (-1) 1` so endpoint values at $\pm 1$ are well-defined. -/
noncomputable def secantDiffusionFunc (p : ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  secantDiffusion p (derivWithin u (Set.Icc (-1) 1) x) (derivWithin v (Set.Icc (-1) 1) x)

theorem secantDiffusionFunc_def :
    secantDiffusionFunc = fun p u v x ↦
      secantDiffusion p (derivWithin u (Set.Icc (-1) 1) x)
        (derivWithin v (Set.Icc (-1) 1) x) := by rfl

@[simp]
theorem secantDiffusionFunc_apply (p : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    secantDiffusionFunc p u v x =
      secantDiffusion p (derivWithin u (Set.Icc (-1) 1) x)
        (derivWithin v (Set.Icc (-1) 1) x) := by rfl

/-- At interior points $x \in (-1, 1)$, `secantDiffusionFunc` agrees with `secantDiffusion`
evaluated at ordinary derivatives `deriv u x` and `deriv v x`. -/
theorem secantDiffusionFunc_eq_deriv_of_mem_Ioo (p : ℝ) (u v : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1) 1) :
    secantDiffusionFunc p u v x = secantDiffusion p (deriv u x) (deriv v x) := by
  rw [secantDiffusionFunc_apply, derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2),
    derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]

/-! ### Sobolev weak solutions on intervals -/

/-- Weak solution predicate on $(a, c)$ for the one-dimensional quasilinear elliptic equation
$-(|u'|^{p-2} u')' - b(x) u' + \varphi(x, u) = f(x)$, meaning $u \in C([a, c])$ represents a
Sobolev class $U \in W^{1,p}(a, c)$ satisfying the weak variational identity against every test
function $\eta \in W_0^{1,p}(a, c)$. -/
def IsWeakSolutionOn (a c p : ℝ) (b : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (f u : ℝ → ℝ) : Prop :=
  a < c ∧ 1 < p ∧ ContinuousOn u (Set.Icc a c) ∧
    ∃ U : TauCeti.W1p volume (openInterval a c) (sobolevExp p),
      TauCeti.W1p.value U =ᵐ[volume.restrict (Set.Ioo a c)] u ∧
      ∀ η : TauCeti.W1p0 volume (openInterval a c) (sobolevExp p),
        (∫ x in Set.Ioo a c, pLaplaceFlux p (TauCeti.W1p.gradient U x) *
            TauCeti.W1p.gradient (η : TauCeti.W1p volume (openInterval a c) (sobolevExp p)) x) -
        (∫ x in Set.Ioo a c, b x * TauCeti.W1p.gradient U x *
            TauCeti.W1p.value (η : TauCeti.W1p volume (openInterval a c) (sobolevExp p)) x) +
        (∫ x in Set.Ioo a c, φ x (u x) *
            TauCeti.W1p.value (η : TauCeti.W1p volume (openInterval a c) (sobolevExp p)) x) =
        ∫ x in Set.Ioo a c, f x *
          TauCeti.W1p.value (η : TauCeti.W1p volume (openInterval a c) (sobolevExp p)) x

/-- Explicit characterization of `IsWeakSolutionOn`. -/
theorem isWeakSolutionOn_iff {a c p : ℝ} {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {f u : ℝ → ℝ} :
    IsWeakSolutionOn a c p b φ f u ↔
      a < c ∧ 1 < p ∧ ContinuousOn u (Set.Icc a c) ∧
        ∃ U : TauCeti.W1p volume (openInterval a c) (sobolevExp p),
          TauCeti.W1p.value U =ᵐ[volume.restrict (Set.Ioo a c)] u ∧
          ∀ η : TauCeti.W1p0 volume (openInterval a c) (sobolevExp p),
            (∫ x in Set.Ioo a c, pLaplaceFlux p (TauCeti.W1p.gradient U x) *
                TauCeti.W1p.gradient
                  (η : TauCeti.W1p volume (openInterval a c) (sobolevExp p)) x) -
            (∫ x in Set.Ioo a c, b x * TauCeti.W1p.gradient U x *
                TauCeti.W1p.value
                  (η : TauCeti.W1p volume (openInterval a c) (sobolevExp p)) x) +
            (∫ x in Set.Ioo a c, φ x (u x) *
                TauCeti.W1p.value
                  (η : TauCeti.W1p volume (openInterval a c) (sobolevExp p)) x) =
            ∫ x in Set.Ioo a c, f x *
              TauCeti.W1p.value (η : TauCeti.W1p volume (openInterval a c) (sobolevExp p)) x :=
  Iff.rfl

/-- Weak solution predicate on the reference interval $(-1, 1)$. -/
def IsWeakSolution (p : ℝ) (b : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (f u : ℝ → ℝ) : Prop :=
  IsWeakSolutionOn (-1) 1 p b φ f u

@[simp]
theorem isWeakSolution_iff {p : ℝ} {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {f u : ℝ → ℝ} :
    IsWeakSolution p b φ f u ↔ IsWeakSolutionOn (-1) 1 p b φ f u := Iff.rfl

/-- Homogeneous Dirichlet weak solution on $(-1, 1)$ satisfying $u(-1) = u(1) = 0$. -/
def IsDirichletWeakSolution (p : ℝ) (b : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (f u : ℝ → ℝ) : Prop :=
  IsWeakSolution p b φ f u ∧ u (-1) = 0 ∧ u 1 = 0

@[simp]
theorem isDirichletWeakSolution_iff {p : ℝ} {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {f u : ℝ → ℝ} :
    IsDirichletWeakSolution p b φ f u ↔
      IsWeakSolutionOn (-1) 1 p b φ f u ∧ u (-1) = 0 ∧ u 1 = 0 := by
  simp [IsDirichletWeakSolution]

/-! ### Monotonicity and source hypotheses, comparison sets, and variational energy -/

/-- Structural monotonicity hypothesis **(M)** on the convection velocity $b$ and reaction
function $\varphi$: $b \in C^1([-1, 1])$, $\varphi$ and $\partial_u \varphi$ are continuous on
$[-1, 1] \times \mathbb{R}$, and $\frac{1}{2} b'(x) + \partial_u \varphi(x, s) \ge 0$ for all
$(x, s) \in (-1, 1) \times \mathbb{R}$. -/
def HypothesisM (b : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 b (Set.Icc (-1) 1) ∧
    ContinuousOn (Function.uncurry φ) (Set.Icc (-1) 1 ×ˢ Set.univ) ∧
    ∃ φ_u : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry φ_u) (Set.Icc (-1) 1 ×ˢ Set.univ) ∧
      (∀ x ∈ Set.Icc (-1) 1, ∀ s : ℝ, HasDerivAt (φ x) (φ_u x s) s) ∧
      ∀ x ∈ Set.Ioo (-1) 1, ∀ s : ℝ, 0 ≤ (1 / 2 : ℝ) * deriv b x + φ_u x s

theorem hypothesisM_iff {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} :
    HypothesisM b φ ↔
      ContDiffOn ℝ 1 b (Set.Icc (-1) 1) ∧
        ContinuousOn (Function.uncurry φ) (Set.Icc (-1) 1 ×ˢ Set.univ) ∧
        ∃ φ_u : ℝ → ℝ → ℝ,
          ContinuousOn (Function.uncurry φ_u) (Set.Icc (-1) 1 ×ˢ Set.univ) ∧
          (∀ x ∈ Set.Icc (-1) 1, ∀ s : ℝ, HasDerivAt (φ x) (φ_u x s) s) ∧
          ∀ x ∈ Set.Ioo (-1) 1, ∀ s : ℝ, 0 ≤ (1 / 2 : ℝ) * deriv b x + φ_u x s :=
  Iff.rfl

/-- For vanishing reaction $\varphi \equiv 0$, `HypothesisM` reduces to $b \in C^1([-1, 1])$
with $b'(x) \ge 0$ on $(-1, 1)$. -/
theorem hypothesisM_zero_iff {b : ℝ → ℝ} :
    HypothesisM b (fun _ _ ↦ 0) ↔
      ContDiffOn ℝ 1 b (Set.Icc (-1) 1) ∧ ∀ x ∈ Set.Ioo (-1) 1, 0 ≤ deriv b x := by
  rw [hypothesisM_iff]
  refine ⟨fun ⟨hb, _, φ_u, _, hderiv, hmon⟩ ↦ ⟨hb, fun x hx ↦ ?_⟩, fun ⟨hb, hmon⟩ ↦ ?_⟩
  · have hz := (hderiv x (Set.Ioo_subset_Icc_self hx) 0).unique (hasDerivAt_const 0 0)
    linarith [hmon x hx 0]
  · exact ⟨hb, continuousOn_const, fun _ _ ↦ 0, continuousOn_const,
      fun _ _ s ↦ hasDerivAt_const s 0, fun x hx _ ↦ by linarith [hmon x hx]⟩

/-- Any constant convection velocity $b \equiv b_0$ with zero reaction satisfies `HypothesisM`. -/
theorem hypothesisM_const_zero (b₀ : ℝ) : HypothesisM (fun _ ↦ b₀) (fun _ _ ↦ 0) := by
  rw [hypothesisM_zero_iff]
  exact ⟨contDiffOn_const, fun x _ ↦ by simp⟩

/-- Interior coincidence set $P_0 = \{x \in (-1, 1) \mid u(x) = v(x)\}$. -/
def coincidenceSet (u v : ℝ → ℝ) : Set ℝ := {x ∈ Set.Ioo (-1) 1 | u x = v x}

theorem coincidenceSet_def (u v : ℝ → ℝ) :
    coincidenceSet u v = {x ∈ Set.Ioo (-1) 1 | u x = v x} := by rfl

@[simp]
theorem mem_coincidenceSet_iff {u v : ℝ → ℝ} {x : ℝ} :
    x ∈ coincidenceSet u v ↔ x ∈ Set.Ioo (-1) 1 ∧ u x = v x := Iff.rfl

/-- Interior strict comparison set $P_1 = \{x \in (-1, 1) \mid u(x) < v(x)\}$. -/
def strictComparisonSet (u v : ℝ → ℝ) : Set ℝ := {x ∈ Set.Ioo (-1) 1 | u x < v x}

theorem strictComparisonSet_def (u v : ℝ → ℝ) :
    strictComparisonSet u v = {x ∈ Set.Ioo (-1) 1 | u x < v x} := by rfl

@[simp]
theorem mem_strictComparisonSet_iff {u v : ℝ → ℝ} {x : ℝ} :
    x ∈ strictComparisonSet u v ↔ x ∈ Set.Ioo (-1) 1 ∧ u x < v x := Iff.rfl

/-- Disjointness of $P_0$ and $P_1$. -/
theorem disjoint_coincidenceSet_strictComparisonSet (u v : ℝ → ℝ) :
    Disjoint (coincidenceSet u v) (strictComparisonSet u v) :=
  Set.disjoint_left.mpr fun _ hx0 hx1 ↦ (hx0.2 ▸ hx1.2).false

/-- Partition of $(-1, 1)$ into $P_0 \cup P_1$ whenever $u \le v$ on $(-1, 1)$. -/
theorem coincidenceSet_union_strictComparisonSet_of_le {u v : ℝ → ℝ}
    (hle : ∀ x ∈ Set.Ioo (-1) 1, u x ≤ v x) :
    coincidenceSet u v ∪ strictComparisonSet u v = Set.Ioo (-1) 1 := by
  ext x
  simp only [Set.mem_union, mem_coincidenceSet_iff, mem_strictComparisonSet_iff]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
    (hle x hx).eq_or_lt.elim (fun heq ↦ Or.inl ⟨hx, heq⟩) (fun hlt ↦ Or.inr ⟨hx, hlt⟩)⟩

/-- Boundary source comparison hypothesis $\mathbf{H}_{\pm 1}$: $f, g \in L^\infty(-1, 1)$ satisfy
$0 \le f \le g$ a.e. on $(-1, 1)$ and $\{f < g\}$ has positive measure near both endpoints
$-1$ and $1$. -/
def HypothesisHpm1 (f g : ℝ → ℝ) : Prop :=
  MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)) ∧
    MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)) ∧
    (∀ᵐ x ∂volume.restrict (Set.Ioo (-1) 1), 0 ≤ f x ∧ f x ≤ g x) ∧
    ∀ δ : ℝ, 0 < δ →
      0 < volume ({x ∈ Set.Ioo (-1) 1 | f x < g x} ∩ Set.Ioo (-1) (-1 + δ)) ∧
      0 < volume ({x ∈ Set.Ioo (-1) 1 | f x < g x} ∩ Set.Ioo (1 - δ) 1)

theorem hypothesisHpm1_iff {f g : ℝ → ℝ} :
    HypothesisHpm1 f g ↔
      MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)) ∧
        MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)) ∧
        (∀ᵐ x ∂volume.restrict (Set.Ioo (-1) 1), 0 ≤ f x ∧ f x ≤ g x) ∧
        ∀ δ : ℝ, 0 < δ →
          0 < volume ({x ∈ Set.Ioo (-1) 1 | f x < g x} ∩ Set.Ioo (-1) (-1 + δ)) ∧
          0 < volume ({x ∈ Set.Ioo (-1) 1 | f x < g x} ∩ Set.Ioo (1 - δ) 1) :=
  Iff.rfl

/-- Equivalence of the $\forall \delta > 0$ formulation of `HypothesisHpm1` with the
small-$\delta$ filter formulation `∀ᶠ δ in 𝓝[>] 0`. -/
theorem hypothesisHpm1_iff_eventually {f g : ℝ → ℝ} :
    HypothesisHpm1 f g ↔
      MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)) ∧
        MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)) ∧
        (∀ᵐ x ∂volume.restrict (Set.Ioo (-1) 1), 0 ≤ f x ∧ f x ≤ g x) ∧
        ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          0 < volume ({x ∈ Set.Ioo (-1) 1 | f x < g x} ∩ Set.Ioo (-1) (-1 + δ)) ∧
          0 < volume ({x ∈ Set.Ioo (-1) 1 | f x < g x} ∩ Set.Ioo (1 - δ) 1) := by
  rw [hypothesisHpm1_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ Filter.eventually_of_mem self_mem_nhdsWithin h, fun hev δ hδ ↦ ?_⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  set δ' := min δ (ε / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (half_pos hε)
  have hδ'_dist : dist δ' 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ'_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)
  obtain ⟨hl, hr⟩ := hball hδ'_dist hδ'_pos
  have hle : δ' ≤ δ := min_le_left _ _
  exact ⟨hl.trans_le (measure_mono (Set.inter_subset_inter_right _
      (Set.Ioo_subset_Ioo le_rfl (by linarith)))),
    hr.trans_le (measure_mono (Set.inter_subset_inter_right _
      (Set.Ioo_subset_Ioo (by linarith) le_rfl)))⟩

/-- Global source comparison hypothesis $\mathbf{H}_0$: $f, g \in L^\infty(-1, 1)$ satisfy
$0 \le f \le g$ a.e. on $(-1, 1)$ and $\{x \in (-1, 1) \mid f(x) < g(x)\}$ has positive measure. -/
def HypothesisH0 (f g : ℝ → ℝ) : Prop :=
  MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)) ∧
    MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)) ∧
    (∀ᵐ x ∂volume.restrict (Set.Ioo (-1) 1), 0 ≤ f x ∧ f x ≤ g x) ∧
    0 < volume {x ∈ Set.Ioo (-1) 1 | f x < g x}

theorem hypothesisH0_iff {f g : ℝ → ℝ} :
    HypothesisH0 f g ↔
      MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)) ∧
        MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)) ∧
        (∀ᵐ x ∂volume.restrict (Set.Ioo (-1) 1), 0 ≤ f x ∧ f x ≤ g x) ∧
        0 < volume {x ∈ Set.Ioo (-1) 1 | f x < g x} :=
  Iff.rfl

/-- `HypothesisHpm1` implies the weaker hypothesis `HypothesisH0`. -/
theorem HypothesisHpm1.hypothesisH0 {f g : ℝ → ℝ} (h : HypothesisHpm1 f g) :
    HypothesisH0 f g :=
  ⟨h.1, h.2.1, h.2.2.1, (h.2.2.2 1 one_pos).1.trans_le (measure_mono Set.inter_subset_left)⟩

/-- Primitive $\Phi(x, s) = \int_0^s \varphi(x, t)\,\mathrm{d}t$ of the reaction term. -/
noncomputable def reactionPotential (φ : ℝ → ℝ → ℝ) (x s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, φ x t

theorem reactionPotential_def (φ : ℝ → ℝ → ℝ) :
    reactionPotential φ = fun x s ↦ ∫ t in (0 : ℝ)..s, φ x t := by rfl

theorem reactionPotential_apply (φ : ℝ → ℝ → ℝ) (x s : ℝ) :
    reactionPotential φ x s = ∫ t in (0 : ℝ)..s, φ x t := by rfl

@[simp]
theorem reactionPotential_zero (φ : ℝ → ℝ → ℝ) (x : ℝ) :
    reactionPotential φ x 0 = 0 := by
  rw [reactionPotential_apply, intervalIntegral.integral_same]

/-- Variational Dirichlet energy functional on $W_0^{1,p}(-1, 1)$ in the convection-free case:
$\mathcal{E}(u) = \frac{1}{p} \int_{-1}^1 |u'|^p\,\mathrm{d}x
  + \int_{-1}^1 \Phi(x, u)\,\mathrm{d}x$. -/
noncomputable def dirichletEnergy (p : ℝ) (φ : ℝ → ℝ → ℝ)
    (u : TauCeti.W1p0 volume unitOpenInterval (sobolevExp p)) : ℝ :=
  (1 / p) * (∫ x in Set.Ioo (-1) 1,
      |TauCeti.W1p.gradient (u : TauCeti.W1p volume unitOpenInterval (sobolevExp p)) x| ^ p) +
    ∫ x in Set.Ioo (-1) 1, reactionPotential φ x
      (TauCeti.W1p.value (u : TauCeti.W1p volume unitOpenInterval (sobolevExp p)) x)

theorem dirichletEnergy_def (p : ℝ) (φ : ℝ → ℝ → ℝ) :
    dirichletEnergy p φ = fun u ↦
      (1 / p) * (∫ x in Set.Ioo (-1) 1, |TauCeti.W1p.gradient u.1 x| ^ p) +
        ∫ x in Set.Ioo (-1) 1, reactionPotential φ x (TauCeti.W1p.value u.1 x) := by rfl

@[simp]
theorem dirichletEnergy_apply (p : ℝ) (φ : ℝ → ℝ → ℝ)
    (u : TauCeti.W1p0 volume unitOpenInterval (sobolevExp p)) :
    dirichletEnergy p φ u =
      (1 / p) * (∫ x in Set.Ioo (-1) 1,
          |TauCeti.W1p.gradient (u : TauCeti.W1p volume unitOpenInterval (sobolevExp p)) x| ^ p) +
        ∫ x in Set.Ioo (-1) 1, reactionPotential φ x
          (TauCeti.W1p.value (u : TauCeti.W1p volume unitOpenInterval (sobolevExp p)) x) := by
  rfl

end Papers.arxiv_2202_00106
