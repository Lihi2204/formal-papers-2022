module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nualart, Bhargobjyoti Saikia, "Error
   Distribution Of The Euler Approximation Scheme For Stochastic Volterra Integral Equations",
   arXiv:2203.02460, https://arxiv.org/abs/2203.02460. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Definitions, Kernels, and Limiting Covariance Constants for `arXiv:2203.02460`

Defines the uniform Euler discretization grid $\eta_n$, the singular Volterra error kernels
$\psi_{n,1}, \psi_{n,2}$ and their collapsed representation $\psi_{\mathrm{collapse}}$, and all
limiting covariance constants $\kappa_1, \kappa_3, \kappa_4, \kappa_5$ together with both the
paper's stated $\kappa_{2,\mathrm{paper}}$ and the repaired $\kappa_{2,\mathrm{true}}$ from
Nualart–Saikia (`arXiv:2203.02460v2`).

## Main declarations

* `Papers.arxiv_2203_02460.etaGrid`, `Papers.arxiv_2203_02460.betaGrid`: uniform discretization
  maps and basic monotonicity, floor-interval, separation, and measurability properties.
* `Papers.arxiv_2203_02460.psi1`, `Papers.arxiv_2203_02460.psi2`,
  `Papers.arxiv_2203_02460.psiCollapse`: singular Volterra discrepancy kernels and collapsed form.
* `Papers.arxiv_2203_02460.kappa1`, `Papers.arxiv_2203_02460.kappa3`,
  `Papers.arxiv_2203_02460.kappa4`, `Papers.arxiv_2203_02460.kappa5`,
  `Papers.arxiv_2203_02460.kappa2Paper`, `Papers.arxiv_2203_02460.kappa2True`: limiting
  covariance constants, summability on $(-1/2, 1/2)$, exact identity
  $\kappa_{2,\mathrm{true}}^2 = \kappa_3 + \frac{1-\alpha}{2(\alpha+1)^2} + \kappa_4 - 2\kappa_5$,
  strict positivity, $\kappa_{2,\mathrm{true}}(\alpha) < \kappa_{2,\mathrm{paper}}(\alpha)$ on
  $(0, 1/2)$, and $\kappa_1(1/4)^2 < 1$.

## Source correspondence

* `main.tex` (`arXiv:2203.02460v2`):
  - Eq. (1.2) (`L120`): `etaGrid`.
  - Eqs. (2.1)–(2.5) (`L165–188`): `kappa1`, `kappa2Paper`, `kappa3`, `kappa4`, `kappa5`.
  - Eqs. (4.10), (4.25) (`L324`, `L640`), `L1631`: `psi1`, `psi2`, `betaGrid`.
  - Note on $\kappa_2$: Eq. (2.2) (`main.tex:175`) omits the factor of $2$ in the cross-term limits
    Eqs. (4.33)–(4.34) (`L1223`, `L1309`) and flips signs at `L650–651`, giving
    $\kappa_3 + \frac{2\alpha+1}{2(\alpha+1)^2} + \kappa_4 + \kappa_5$ (`kappa2PaperSq`) instead of
    $\kappa_3 + \frac{1-\alpha}{2(\alpha+1)^2} + \kappa_4 - 2\kappa_5$ (`kappa2TrueSq`). We prove
    both the exact identity and the strict separation
    $\kappa_{2,\mathrm{true}} < \kappa_{2,\mathrm{paper}}$ for $\alpha \in (0, 1/2)$.
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

/-! ### 1. Euler time grid and Volterra discrepancy kernels -/

/-- Uniform Euler grid discretization map $\eta_n(s) = \lfloor n s \rfloor / n$ for $n \ge 1$ and
$s \ge 0$ (guarded by $0$ when $n = 0$). -/
def etaGrid (n : ℕ) (s : ℝ) : ℝ :=
  if n = 0 then 0 else (Nat.floor ((n : ℝ) * s) : ℝ) / n

theorem etaGrid_def (n : ℕ) (s : ℝ) :
    etaGrid n s = if n = 0 then 0 else (Nat.floor ((n : ℝ) * s) : ℝ) / n := by rfl

@[simp]
theorem etaGrid_zero (n : ℕ) : etaGrid n 0 = 0 := by
  simp [etaGrid_def]

@[simp]
theorem etaGrid_zero_step (s : ℝ) : etaGrid 0 s = 0 := by
  simp [etaGrid_def]

theorem etaGrid_of_pos {n : ℕ} (hn : 0 < n) (s : ℝ) :
    etaGrid n s = (Nat.floor ((n : ℝ) * s) : ℝ) / n := by
  simp [etaGrid_def, hn.ne']

theorem etaGrid_nonneg (n : ℕ) (s : ℝ) : 0 ≤ etaGrid n s := by
  rw [etaGrid_def]
  split_ifs
  · exact le_rfl
  · positivity

theorem etaGrid_le {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) : etaGrid n s ≤ s := by
  rw [etaGrid_of_pos hn]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact (div_le_iff₀ hn_pos).mpr
    ((Nat.floor_le (mul_nonneg hn_pos.le hs)).trans_eq (mul_comm _ _))

theorem lt_etaGrid_add_inv {n : ℕ} (hn : 0 < n) (s : ℝ) :
    s < etaGrid n s + (n : ℝ)⁻¹ := by
  rw [etaGrid_of_pos hn]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfl := Nat.lt_floor_add_one ((n : ℝ) * s)
  calc s = ((n : ℝ) * s) / n := by field_simp
    _ < ((Nat.floor ((n : ℝ) * s) : ℝ) + 1) / n := div_lt_div_of_pos_right hfl hn_pos
    _ = (Nat.floor ((n : ℝ) * s) : ℝ) / n + (n : ℝ)⁻¹ := by ring

theorem self_sub_etaGrid_nonneg {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ s - etaGrid n s :=
  sub_nonneg.mpr (etaGrid_le hn hs)

theorem self_sub_etaGrid_lt_inv {n : ℕ} (hn : 0 < n) (s : ℝ) :
    s - etaGrid n s < (n : ℝ)⁻¹ :=
  sub_lt_iff_lt_add'.mpr (lt_etaGrid_add_inv hn s)

theorem self_sub_etaGrid_le_inv {n : ℕ} (hn : 0 < n) (s : ℝ) :
    s - etaGrid n s ≤ (n : ℝ)⁻¹ :=
  (self_sub_etaGrid_lt_inv hn s).le

theorem etaGrid_mono (n : ℕ) {s t : ℝ} (hst : s ≤ t) : etaGrid n s ≤ etaGrid n t := by
  rw [etaGrid_def, etaGrid_def]
  split_ifs
  · exact le_rfl
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    exact_mod_cast Nat.floor_mono (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n))

theorem measurable_etaGrid (n : ℕ) : Measurable (etaGrid n) :=
  Monotone.measurable (fun _ _ h ↦ etaGrid_mono n h)

theorem etaGrid_eq_of_mem_Ico {n i : ℕ} (hn : 0 < n) {s : ℝ}
    (hlo : (i : ℝ) / n ≤ s) (hhi : s < ((i + 1 : ℕ) : ℝ) / n) :
    etaGrid n s = (i : ℝ) / n := by
  rw [etaGrid_of_pos hn]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : (i : ℝ) ≤ (n : ℝ) * s := by
    rw [mul_comm]
    exact (div_le_iff₀ hn_pos).mp hlo
  have h2 : (n : ℝ) * s < (i : ℝ) + 1 := by
    have := (lt_div_iff₀ hn_pos).mp hhi
    push_cast at this
    linarith
  have hfl : Nat.floor ((n : ℝ) * s) = i :=
    Nat.floor_eq_iff (le_trans (Nat.cast_nonneg i) h1) |>.mpr ⟨h1, by exact_mod_cast h2⟩
  rw [hfl]

@[simp]
theorem etaGrid_etaGrid (n : ℕ) (s : ℝ) : etaGrid n (etaGrid n s) = etaGrid n s := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    rw [etaGrid_of_pos hn_pos, etaGrid_of_pos hn_pos]
    have hmul : (n : ℝ) * ((Nat.floor ((n : ℝ) * s) : ℝ) / n) = Nat.floor ((n : ℝ) * s) := by
      field_simp
    rw [hmul, Nat.floor_natCast]

theorem etaGrid_natCast_div {n : ℕ} (hn : 0 < n) (k : ℕ) :
    etaGrid n ((k : ℝ) / n) = (k : ℝ) / n := by
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [etaGrid_of_pos hn, mul_div_cancel₀ _ hn_r.ne', Nat.floor_natCast]

theorem etaGrid_eq_zero_of_lt {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : s < (n : ℝ)⁻¹) :
    etaGrid n s = 0 := by
  rw [etaGrid_of_pos hn]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmul : (n : ℝ) * s < 1 := by
    calc (n : ℝ) * s < (n : ℝ) * (n : ℝ)⁻¹ := mul_lt_mul_of_pos_left hs hn_pos
      _ = 1 := mul_inv_cancel₀ hn_pos.ne'
  rw [Nat.floor_eq_zero.mpr hmul]; simp

theorem etaGrid_pos_iff {n : ℕ} (hn : 0 < n) (s : ℝ) :
    0 < etaGrid n s ↔ (n : ℝ)⁻¹ ≤ s := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  constructor
  · intro h
    by_contra! hlt
    rw [etaGrid_eq_zero_of_lt hn hlt] at h
    exact h.false
  · intro hs
    rw [etaGrid_of_pos hn]
    have h1 : 0 < Nat.floor ((n : ℝ) * s) := Nat.floor_pos.mpr <| by
      calc (1 : ℝ) = (n : ℝ) * (n : ℝ)⁻¹ := (mul_inv_cancel₀ hn_pos.ne').symm
        _ ≤ (n : ℝ) * s := mul_le_mul_of_nonneg_left hs hn_pos.le
    exact div_pos (Nat.cast_pos.mpr h1) hn_pos

theorem etaGrid_le_sub_of_lt {n : ℕ} (hn : 0 < n) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s < etaGrid n t) : etaGrid n s ≤ etaGrid n t - (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simp_rw [etaGrid_of_pos hn] at hst ⊢
  have hmul : (n : ℝ) * s < Nat.floor ((n : ℝ) * t) := by
    rw [mul_comm (n : ℝ) s]
    exact (lt_div_iff₀ hn_pos).mp hst
  have hfl_lt : Nat.floor ((n : ℝ) * s) < Nat.floor ((n : ℝ) * t) :=
    (Nat.floor_lt (mul_nonneg hn_pos.le hs)).mpr hmul
  have hsucc : ((Nat.floor ((n : ℝ) * s) : ℝ) + 1) ≤ Nat.floor ((n : ℝ) * t) := by
    exact_mod_cast Nat.succ_le_of_lt hfl_lt
  rw [le_sub_iff_add_le, inv_eq_one_div, ← add_div, div_le_div_iff_of_pos_right hn_pos]
  exact hsucc

theorem lt_etaGrid_of_add_inv_lt {n : ℕ} (hn : 0 < n) {s t : ℝ}
    (hst : s + (n : ℝ)⁻¹ < t) : s < etaGrid n t := by
  linarith [lt_etaGrid_add_inv hn t]

/-- Coarse partition discretization map $\beta_m(s) = \lfloor m s \rfloor / m$ used in
Proposition `prop45`. -/
def betaGrid (m : ℕ) (s : ℝ) : ℝ := etaGrid m s

theorem betaGrid_def (m : ℕ) (s : ℝ) : betaGrid m s = etaGrid m s := by rfl

/-- First discrepancy kernel $\psi_{n,1}(u, s) = (s - \eta_n(u))^\alpha - (s - u)^\alpha$
(`main.tex:324`). -/
def psi1 (n : ℕ) (α u s : ℝ) : ℝ :=
  (s - etaGrid n u) ^ α - (s - u) ^ α

theorem psi1_def (n : ℕ) (α u s : ℝ) :
    psi1 n α u s = (s - etaGrid n u) ^ α - (s - u) ^ α := by rfl

/-- Second discrepancy kernel
$\psi_{n,2}(u, s) = (s - \eta_n(u))^\alpha - (\eta_n(s) - \eta_n(u))^\alpha$ (`main.tex:640`). -/
def psi2 (n : ℕ) (α u s : ℝ) : ℝ :=
  (s - etaGrid n u) ^ α - (etaGrid n s - etaGrid n u) ^ α

theorem psi2_def (n : ℕ) (α u s : ℝ) :
    psi2 n α u s = (s - etaGrid n u) ^ α - (etaGrid n s - etaGrid n u) ^ α := by rfl

/-- Collapsed single kernel combining $\psi_{n,1}$ with $-I_2 - I_3$:
on $[0, \eta_n(s))$ it equals $(\eta_n(s) - \eta_n(u))^\alpha - (s - u)^\alpha$, and on
$[\eta_n(s), s)$ it equals $-(s - u)^\alpha$. -/
def psiCollapse (n : ℕ) (α u s : ℝ) : ℝ :=
  if u < etaGrid n s then (etaGrid n s - etaGrid n u) ^ α - (s - u) ^ α else -(s - u) ^ α

theorem psiCollapse_def (n : ℕ) (α u s : ℝ) :
    psiCollapse n α u s =
      if u < etaGrid n s then (etaGrid n s - etaGrid n u) ^ α - (s - u) ^ α
      else -(s - u) ^ α := by rfl

theorem psi1_sub_psi2_eq_psiCollapse {n : ℕ} {α u s : ℝ} (hu : u < etaGrid n s) :
    psi1 n α u s - psi2 n α u s = psiCollapse n α u s := by
  simp [psi1_def, psi2_def, psiCollapse_def, hu]

theorem psi1_sub_eq_psiCollapse {n : ℕ} {α u s : ℝ} (hu_lo : etaGrid n s ≤ u) :
    psi1 n α u s - (s - etaGrid n u) ^ α = psiCollapse n α u s := by
  simp [psi1_def, psiCollapse_def, hu_lo.not_gt]

theorem psi1_nonneg {n : ℕ} (hn : 0 < n) {α u s : ℝ} (hα : 0 ≤ α)
    (hu0 : 0 ≤ u) (hus : u ≤ s) : 0 ≤ psi1 n α u s := by
  rw [psi1_def, sub_nonneg]
  exact Real.rpow_le_rpow (sub_nonneg.mpr hus) (sub_le_sub_left (etaGrid_le hn hu0) s) hα

theorem psi1_nonpos {n : ℕ} (hn : 0 < n) {α u s : ℝ} (hα : α ≤ 0)
    (hu0 : 0 ≤ u) (hus : u < s) : psi1 n α u s ≤ 0 := by
  rw [psi1_def, sub_nonpos]
  exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hus) (sub_le_sub_left (etaGrid_le hn hu0) s) hα

theorem psi2_nonneg {n : ℕ} (hn : 0 < n) {α u s : ℝ} (hα : 0 ≤ α)
    (hu : etaGrid n u ≤ etaGrid n s) (hs0 : 0 ≤ s) : 0 ≤ psi2 n α u s := by
  rw [psi2_def, sub_nonneg]
  exact Real.rpow_le_rpow (sub_nonneg.mpr hu) (sub_le_sub_right (etaGrid_le hn hs0) _) hα

theorem psi2_nonpos {n : ℕ} (hn : 0 < n) {α u s : ℝ} (hα : α ≤ 0)
    (hu : etaGrid n u < etaGrid n s) (hs0 : 0 ≤ s) : psi2 n α u s ≤ 0 := by
  rw [psi2_def, sub_nonpos]
  exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hu)
    (sub_le_sub_right (etaGrid_le hn hs0) _) hα

/-! ### 2. Limiting covariance constants and series terms -/

/-- $k$-th summand (zero-indexed, matching $k + 1 \ge 1$) of $\kappa_1^2$ (`\eqref{kappa1}`). -/
def kappa1Term (α : ℝ) (k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (((k + 1 : ℕ) : ℝ) ^ α - (((k + 1 : ℕ) : ℝ) - x) ^ α) ^ 2

theorem kappa1Term_def (α : ℝ) (k : ℕ) :
    kappa1Term α k =
      ∫ x in (0 : ℝ)..1, (((k + 1 : ℕ) : ℝ) ^ α - (((k + 1 : ℕ) : ℝ) - x) ^ α) ^ 2 := by rfl

/-- Squared limiting variance constant $\kappa_1^2(\alpha)$ (`\eqref{kappa1}`). -/
def kappa1Sq (α : ℝ) : ℝ := ∑' k : ℕ, kappa1Term α k

theorem kappa1Sq_def (α : ℝ) : kappa1Sq α = ∑' k : ℕ, kappa1Term α k := by rfl

/-- Limiting standard deviation $\kappa_1(\alpha) = \sqrt{\kappa_1^2(\alpha)}$
(`\eqref{kappa1}`). -/
def kappa1 (α : ℝ) : ℝ := √(kappa1Sq α)

theorem kappa1_def (α : ℝ) : kappa1 α = √(kappa1Sq α) := by rfl

/-- $k$-th summand (zero-indexed, matching $k + 1 \ge 1$) of $\kappa_3$ (`\eqref{kappa3}`). -/
def kappa3Term (α : ℝ) (k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ((x + ((k + 1 : ℕ) : ℝ)) ^ α - ((k + 1 : ℕ) : ℝ) ^ α) ^ 2

theorem kappa3Term_def (α : ℝ) (k : ℕ) :
    kappa3Term α k =
      ∫ x in (0 : ℝ)..1, ((x + ((k + 1 : ℕ) : ℝ)) ^ α - ((k + 1 : ℕ) : ℝ) ^ α) ^ 2 := by rfl

/-- Series constant $\kappa_3(\alpha)$ (`\eqref{kappa3}`). -/
def kappa3 (α : ℝ) : ℝ := ∑' k : ℕ, kappa3Term α k

theorem kappa3_def (α : ℝ) : kappa3 α = ∑' k : ℕ, kappa3Term α k := by rfl

/-- $k$-th summand ($k \ge 0$) of $\kappa_4$ (`\eqref{kappa4}`). -/
def kappa4Term (α : ℝ) (k : ℕ) : ℝ :=
  ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..(min 1 (y + (k : ℝ))),
    ((y + (k : ℝ)) ^ α - (y + (k : ℝ) - z) ^ α) ^ 2

theorem kappa4Term_def (α : ℝ) (k : ℕ) :
    kappa4Term α k =
      ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..(min 1 (y + (k : ℝ))),
        ((y + (k : ℝ)) ^ α - (y + (k : ℝ) - z) ^ α) ^ 2 := by rfl

/-- Series constant $\kappa_4(\alpha)$ (`\eqref{kappa4}`). -/
def kappa4 (α : ℝ) : ℝ := ∑' k : ℕ, kappa4Term α k

theorem kappa4_def (α : ℝ) : kappa4 α = ∑' k : ℕ, kappa4Term α k := by rfl

/-- $k$-th summand (zero-indexed, matching $k + 1 \ge 1$) of $\kappa_5$ (`\eqref{kappa5}`). -/
def kappa5Term (α : ℝ) (k : ℕ) : ℝ :=
  ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
    ((y + ((k + 1 : ℕ) : ℝ)) ^ α - (y + ((k + 1 : ℕ) : ℝ) - z) ^ α) *
      ((y + ((k + 1 : ℕ) : ℝ)) ^ α - ((k + 1 : ℕ) : ℝ) ^ α)

theorem kappa5Term_def (α : ℝ) (k : ℕ) :
    kappa5Term α k =
      ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
        ((y + ((k + 1 : ℕ) : ℝ)) ^ α - (y + ((k + 1 : ℕ) : ℝ) - z) ^ α) *
          ((y + ((k + 1 : ℕ) : ℝ)) ^ α - ((k + 1 : ℕ) : ℝ) ^ α) := by rfl

/-- Series constant $\kappa_5(\alpha)$ (`\eqref{kappa5}`). -/
def kappa5 (α : ℝ) : ℝ := ∑' k : ℕ, kappa5Term α k

theorem kappa5_def (α : ℝ) : kappa5 α = ∑' k : ℕ, kappa5Term α k := by rfl

/-- Paper's stated squared diffusion constant `\eqref{kappa2}` (`main.tex:175`). -/
def kappa2PaperSq (α : ℝ) : ℝ :=
  kappa3 α + (2 * α + 1) / (2 * (α + 1) ^ 2) + kappa4 α + kappa5 α

theorem kappa2PaperSq_def (α : ℝ) :
    kappa2PaperSq α =
      kappa3 α + (2 * α + 1) / (2 * (α + 1) ^ 2) + kappa4 α + kappa5 α := by rfl

/-- Paper's stated diffusion constant $\kappa_{2,\mathrm{paper}}(\alpha)$
(`\eqref{kappa2}`). -/
def kappa2Paper (α : ℝ) : ℝ := √(kappa2PaperSq α)

theorem kappa2Paper_def (α : ℝ) : kappa2Paper α = √(kappa2PaperSq α) := by rfl

/-- $k$-th summand (zero-indexed, matching $k + 1 \ge 1$) of the collapsed off-diagonal integral
in $\kappa_{2,\mathrm{true}}^2$. -/
def kappa2TrueTerm (α : ℝ) (k : ℕ) : ℝ :=
  ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
    ((y + ((k + 1 : ℕ) : ℝ) - z) ^ α - ((k + 1 : ℕ) : ℝ) ^ α) ^ 2

theorem kappa2TrueTerm_def (α : ℝ) (k : ℕ) :
    kappa2TrueTerm α k =
      ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
        ((y + ((k + 1 : ℕ) : ℝ) - z) ^ α - ((k + 1 : ℕ) : ℝ) ^ α) ^ 2 := by rfl

/-- Repaired squared diffusion constant from the collapsed kernel $\psi_{\mathrm{collapse}}$:
$\frac{1}{(2\alpha+1)(2\alpha+2)} + \sum_{k=1}^\infty \int_0^1 \int_0^1
[(y + k - z)^\alpha - k^\alpha]^2\,dz\,dy$. -/
def kappa2TrueSq (α : ℝ) : ℝ :=
  1 / ((2 * α + 1) * (2 * α + 2)) + ∑' k : ℕ, kappa2TrueTerm α k

theorem kappa2TrueSq_def (α : ℝ) :
    kappa2TrueSq α = 1 / ((2 * α + 1) * (2 * α + 2)) + ∑' k : ℕ, kappa2TrueTerm α k := by rfl

/-- Repaired diffusion constant
$\kappa_{2,\mathrm{true}}(\alpha) = \sqrt{\kappa_{2,\mathrm{true}}^2(\alpha)}$. -/
def kappa2True (α : ℝ) : ℝ := √(kappa2TrueSq α)

theorem kappa2True_def (α : ℝ) : kappa2True α = √(kappa2TrueSq α) := by rfl

/-! ### 3. Elementary MVT bounds, integrability, and summability -/

private lemma abs_rpow_sub_rpow_le {α a b : ℝ} (hα : α ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    |b ^ α - a ^ α| ≤ |α| * (min a b) ^ (α - 1) * |b - a| := by
  let s := Set.Icc (min a b) (max a b)
  have hderiv : ∀ x ∈ s, DifferentiableAt ℝ (fun t : ℝ ↦ t ^ α) x :=
    fun x hx ↦ Real.differentiableAt_rpow_const_of_ne α ((lt_min ha hb).trans_le hx.1).ne'
  have hbound : ∀ x ∈ s, ‖deriv (fun t : ℝ ↦ t ^ α) x‖ ≤ |α| * (min a b) ^ (α - 1) := by
    intro x hx
    have hx_pos : 0 < x := (lt_min ha hb).trans_le hx.1
    have hd := (Real.hasDerivAt_rpow_const (x := x) (p := α) (Or.inl hx_pos.ne')).deriv
    rw [hd, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (lt_min ha hb) hx.1 (sub_nonpos.mpr hα)) (abs_nonneg α)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (min a b) (max a b)).norm_image_sub_le_of_norm_deriv_le hderiv hbound
      ⟨min_le_left a b, le_max_left a b⟩ ⟨min_le_right a b, le_max_right a b⟩

private lemma integrableOn_Ioo_rpow_sub {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun z : ℝ ↦ (1 - z) ^ r) (Ioo 0 1) volume := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ r) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have h1 : IntervalIntegrable (fun z : ℝ ↦ (1 - z) ^ r) volume 0 1 := by
    simpa [sub_zero, sub_self] using (h0.comp_sub_left 1).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h1

private lemma intervalIntegrable_pow_sub_rpow {c y α : ℝ} (hα : -(1 / 2 : ℝ) < α)
    (hy : 0 ≤ y) :
    IntervalIntegrable (fun u : ℝ ↦ (c - u ^ α) ^ 2) volume 0 y := by
  have hr1 : IntervalIntegrable (fun u : ℝ ↦ u ^ α) volume 0 y :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hr2 : IntervalIntegrable (fun u : ℝ ↦ u ^ (2 * α)) volume 0 y :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint : IntervalIntegrable (fun u : ℝ ↦ c ^ 2 - 2 * c * u ^ α + u ^ (2 * α))
      volume 0 y :=
    (intervalIntegrable_const.sub (hr1.const_mul (2 * c))).add hr2
  refine hint.congr fun u hu ↦ ?_
  rw [uIoc_of_le hy] at hu
  have hu0 : 0 ≤ u := hu.1.le
  rw [sub_sq, ← Real.rpow_two (u ^ α), ← Real.rpow_mul hu0, mul_comm α 2]

private lemma integral_rpow_sub_rpow_sq {α y : ℝ} (hα : -(1 / 2 : ℝ) < α) (hy : 0 < y) :
    ∫ u in (0 : ℝ)..y, (y ^ α - u ^ α) ^ 2 =
      (2 * α ^ 2 / ((α + 1) * (2 * α + 1))) * y ^ (2 * α + 1) := by
  have hr1 : IntervalIntegrable (fun u : ℝ ↦ u ^ α) volume 0 y :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hr2 : IntervalIntegrable (fun u : ℝ ↦ u ^ (2 * α)) volume 0 y :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have heq : ∫ u in (0 : ℝ)..y, (y ^ α - u ^ α) ^ 2 =
      ∫ u in (0 : ℝ)..y, ((y ^ α) ^ 2 - 2 * y ^ α * u ^ α + u ^ (2 * α)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with u hu
    rw [uIoc_of_le hy.le] at hu
    rw [sub_sq, ← Real.rpow_two (u ^ α), ← Real.rpow_mul hu.1.le, mul_comm α 2]
  rw [heq, intervalIntegral.integral_add (intervalIntegrable_const.sub (hr1.const_mul _)) hr2,
    intervalIntegral.integral_sub intervalIntegrable_const (hr1.const_mul _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), sub_zero, sub_zero]
  have hy2 : y * (y ^ α) ^ 2 = y ^ (2 * α + 1) := by
    rw [← Real.rpow_two (y ^ α), ← Real.rpow_mul hy.le, mul_comm α 2,
      Real.rpow_add hy, Real.rpow_one, mul_comm]
  have hy1 : y ^ α * y ^ (α + 1) = y ^ (2 * α + 1) := by
    rw [← Real.rpow_add hy]
    congr 1; ring
  have h1 : α + 1 ≠ 0 := by linarith
  have h2 : 2 * α + 1 ≠ 0 := by linarith
  calc y * (y ^ α) ^ 2 - 2 * y ^ α * (y ^ (α + 1) / (α + 1)) + y ^ (2 * α + 1) / (2 * α + 1)
      = y ^ (2 * α + 1) - 2 * (y ^ α * y ^ (α + 1)) / (α + 1) +
          y ^ (2 * α + 1) / (2 * α + 1) := by
        rw [hy2]; ring
    _ = y ^ (2 * α + 1) - 2 * y ^ (2 * α + 1) / (α + 1) + y ^ (2 * α + 1) / (2 * α + 1) := by
        rw [hy1]
    _ = (2 * α ^ 2 / ((α + 1) * (2 * α + 1))) * y ^ (2 * α + 1) := by
        field_simp [h1, h2]; ring

private lemma doubleIntegral_integrable_of_bound {F : ℝ → ℝ → ℝ} {bound : ℝ → ℝ}
    (hFy : ∀ y ∈ Ioc (0 : ℝ) 1, ContinuousOn (F y) (Icc 0 1))
    (hFz : ∀ z ∈ Ioo (0 : ℝ) 1, ContinuousOn (fun y ↦ F y z) (Ioc 0 1))
    (hbd : ∀ y ∈ Ioc (0 : ℝ) 1, ∀ z ∈ Ioo (0 : ℝ) 1, ‖F y z‖ ≤ bound z)
    (hint : IntegrableOn bound (Ioo 0 1) volume) :
    (∀ y ∈ Ioc (0 : ℝ) 1, IntervalIntegrable (F y) volume 0 1) ∧
      IntervalIntegrable (fun y ↦ ∫ z in (0 : ℝ)..1, F y z) volume 0 1 ∧
      ContinuousOn (fun y ↦ ∫ z in (0 : ℝ)..1, F y z) (Ioc 0 1) := by
  refine ⟨fun y hy ↦ (hFy y hy).intervalIntegrable_of_Icc zero_le_one, ?_⟩
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hcont : ContinuousOn (fun y ↦ ∫ z, F y z ∂μ) (Ioc 0 1) := by
    refine continuousOn_of_dominated
      (fun y hy ↦ ((hFy y hy).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      (fun y hy ↦ ?_) hint ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      exact hbd y hy z hz
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      exact hFz z hz
  have hmeas : AEStronglyMeasurable (fun y ↦ ∫ z, F y z ∂μ) (volume.restrict (Ioc 0 1)) :=
    hcont.aestronglyMeasurable measurableSet_Ioc
  let M : ℝ := ∫ z, bound z ∂μ
  have hbound : ∀ᵐ y ∂(volume.restrict (Ioc 0 1)), ‖∫ z, F y z ∂μ‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact hbd y hy z hz
  have hint_μ : IntegrableOn (fun y ↦ ∫ z, F y z ∂μ) (Ioc 0 1) volume :=
    Integrable.of_bound hmeas M hbound
  have heq : EqOn (fun y ↦ ∫ z in (0 : ℝ)..1, F y z) (fun y ↦ ∫ z, F y z ∂μ) (Ioc 0 1) := by
    intro y _
    dsimp only
    rw [intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (hint_μ.congr_fun heq.symm measurableSet_Ioc), hcont.congr heq⟩

theorem kappa1Term_nonneg (α : ℝ) (k : ℕ) : 0 ≤ kappa1Term α k := by
  rw [kappa1Term_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _

theorem kappa3Term_nonneg (α : ℝ) (k : ℕ) : 0 ≤ kappa3Term α k := by
  rw [kappa3Term_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _

theorem kappa4Term_nonneg (α : ℝ) (k : ℕ) : 0 ≤ kappa4Term α k := by
  rw [kappa4Term_def]
  refine intervalIntegral.integral_nonneg zero_le_one fun y hy ↦ ?_
  have hyk : 0 ≤ y + (k : ℝ) := add_nonneg hy.1 (Nat.cast_nonneg k)
  exact intervalIntegral.integral_nonneg (le_min zero_le_one hyk) fun z _ ↦ sq_nonneg _

theorem kappa2TrueTerm_nonneg (α : ℝ) (k : ℕ) : 0 ≤ kappa2TrueTerm α k := by
  rw [kappa2TrueTerm_def]
  refine intervalIntegral.integral_nonneg zero_le_one fun y _ ↦ ?_
  exact intervalIntegral.integral_nonneg zero_le_one fun z _ ↦ sq_nonneg _

theorem intervalIntegrable_kappa1Term {α : ℝ} (hα : -(1 / 2 : ℝ) < α) (k : ℕ) :
    IntervalIntegrable
      (fun x ↦ (((k + 1 : ℕ) : ℝ) ^ α - (((k + 1 : ℕ) : ℝ) - x) ^ α) ^ 2) volume 0 1 := by
  cases k with
  | zero =>
    have h0 : IntervalIntegrable (fun u : ℝ ↦ ((1 : ℝ) ^ α - u ^ α) ^ 2) volume 0 1 :=
      intervalIntegrable_pow_sub_rpow hα zero_le_one
    simpa [sub_zero, sub_self] using (h0.comp_sub_left 1).symm
  | succ k =>
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    have hk2 : (2 : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by norm_cast; omega
    have hcont : ContinuousOn (fun x : ℝ ↦ (((k + 1 + 1 : ℕ) : ℝ) - x) ^ α) (Icc 0 1) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦
        Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hx.2, hk2])
    exact (continuousOn_const.sub hcont).pow 2

theorem intervalIntegrable_kappa3Term (α : ℝ) (k : ℕ) :
    IntervalIntegrable
      (fun x ↦ ((x + ((k + 1 : ℕ) : ℝ)) ^ α - ((k + 1 : ℕ) : ℝ) ^ α) ^ 2) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
  have hcont : ContinuousOn (fun x : ℝ ↦ (x + ((k + 1 : ℕ) : ℝ)) ^ α) (Icc 0 1) :=
    (continuousOn_id.add continuousOn_const).rpow_const fun x hx ↦
      Or.inl (by simp only [Pi.add_apply, id_eq]; linarith [hx.1, hk1])
  exact (hcont.sub continuousOn_const).pow 2

private lemma kappa4Term_integrable_succ {α : ℝ} (hα : -(1 / 2 : ℝ) < α) (k : ℕ) :
    (∀ y ∈ Ioc (0 : ℝ) 1, IntervalIntegrable
      (fun z ↦ ((y + ((k + 1 : ℕ) : ℝ)) ^ α - (y + ((k + 1 : ℕ) : ℝ) - z) ^ α) ^ 2)
      volume 0 1) ∧
    IntervalIntegrable (fun y ↦ ∫ z in (0 : ℝ)..1,
      ((y + ((k + 1 : ℕ) : ℝ)) ^ α - (y + ((k + 1 : ℕ) : ℝ) - z) ^ α) ^ 2) volume 0 1 ∧
    ContinuousOn (fun y ↦ ∫ z in (0 : ℝ)..1,
      ((y + ((k + 1 : ℕ) : ℝ)) ^ α - (y + ((k + 1 : ℕ) : ℝ) - z) ^ α) ^ 2) (Ioc 0 1) := by
  let m : ℝ := ((k + 1 : ℕ) : ℝ)
  have hm : (1 : ℝ) ≤ m := by dsimp only [m]; norm_cast; omega
  let C0 : ℝ := 2 * max (m ^ (2 * α)) ((m + 1) ^ (2 * α))
  let bound : ℝ → ℝ := fun z ↦ C0 + 2 * max ((m + 1) ^ (2 * α)) ((1 - z) ^ (2 * α))
  refine doubleIntegral_integrable_of_bound (bound := bound) ?_ ?_ ?_ ?_
  · intro y hy
    have hcont : ContinuousOn (fun z : ℝ ↦ (y + m - z) ^ α) (Icc 0 1) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun z hz ↦
        Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hy.1, hz.2, hm])
    exact (continuousOn_const.sub hcont).pow 2
  · intro z hz
    have h1 : ContinuousOn (fun y : ℝ ↦ (y + m) ^ α) (Ioc 0 1) :=
      (continuousOn_id.add continuousOn_const).rpow_const fun y hy ↦
        Or.inl (by simp only [Pi.add_apply, id_eq]; linarith [hy.1, hm])
    have h2 : ContinuousOn (fun y : ℝ ↦ (y + m - z) ^ α) (Ioc 0 1) :=
      ((continuousOn_id.add continuousOn_const).sub continuousOn_const).rpow_const
        fun y hy ↦ Or.inl (by
          simp only [Pi.sub_apply, Pi.add_apply, id_eq]
          linarith [hy.1, hz.2, hm])
    exact (h1.sub h2).pow 2
  · intro y hy z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsub_sq : ((y + m) ^ α - (y + m - z) ^ α) ^ 2 ≤
        2 * ((y + m) ^ α) ^ 2 + 2 * ((y + m - z) ^ α) ^ 2 := by
      nlinarith [sq_nonneg ((y + m) ^ α + (y + m - z) ^ α)]
    have hy_pos : 0 < y + m := by linarith [hy.1, hm]
    have h1 : ((y + m) ^ α) ^ 2 = (y + m) ^ (2 * α) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hy_pos.le, mul_comm α 2]
    have hyz_pos : 0 < y + m - z := by linarith [hy.1, hz.2, hm]
    have h2 : ((y + m - z) ^ α) ^ 2 = (y + m - z) ^ (2 * α) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hyz_pos.le, mul_comm α 2]
    have hbd1 : (y + m) ^ (2 * α) ≤ max (m ^ (2 * α)) ((m + 1) ^ (2 * α)) := by
      by_cases hα0 : 0 ≤ α
      · exact (Real.rpow_le_rpow hy_pos.le (by linarith [hy.2]) (by linarith)).trans
          (le_max_right _ _)
      · push Not at hα0
        exact (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hy.1])
          (by linarith)).trans (le_max_left _ _)
    have hbd2 : (y + m - z) ^ (2 * α) ≤ max ((m + 1) ^ (2 * α)) ((1 - z) ^ (2 * α)) := by
      by_cases hα0 : 0 ≤ α
      · exact (Real.rpow_le_rpow hyz_pos.le (by linarith [hy.2, hz.1]) (by linarith)).trans
          (le_max_left _ _)
      · push Not at hα0
        exact (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hz.2)
          (by linarith [hy.1, hm]) (by linarith)).trans (le_max_right _ _)
    calc ((y + m) ^ α - (y + m - z) ^ α) ^ 2
        ≤ 2 * (y + m) ^ (2 * α) + 2 * (y + m - z) ^ (2 * α) := by rw [← h1, ← h2]; exact hsub_sq
      _ ≤ bound z := by dsimp only [bound, C0]; linarith
  · have hconst : IntegrableOn (fun _ : ℝ ↦ C0 + 2 * (m + 1) ^ (2 * α)) (Ioo 0 1) volume :=
      integrableOn_const (by simp)
    have hrpow : IntegrableOn (fun z : ℝ ↦ 2 * (1 - z) ^ (2 * α)) (Ioo 0 1) volume :=
      (integrableOn_Ioo_rpow_sub (by linarith)).const_mul 2
    refine (hconst.add hrpow).mono'
      ((measurable_const.add ((measurable_const.max
        ((measurable_const.sub measurable_id).pow_const _)).const_mul 2)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hm1_nn : 0 ≤ (m + 1) ^ (2 * α) := Real.rpow_nonneg (by linarith) _
    have h1z_nn : 0 ≤ (1 - z) ^ (2 * α) := Real.rpow_nonneg (sub_pos.mpr hz.2).le _
    have hC0_nn : 0 ≤ C0 :=
      mul_nonneg (by norm_num) (le_trans (Real.rpow_nonneg (by linarith) _) (le_max_left _ _))
    have hnn : 0 ≤ bound z :=
      add_nonneg hC0_nn (mul_nonneg (by norm_num) (le_trans hm1_nn (le_max_left _ _)))
    rw [Real.norm_of_nonneg hnn]
    have hmax : max ((m + 1) ^ (2 * α)) ((1 - z) ^ (2 * α)) ≤
        (m + 1) ^ (2 * α) + (1 - z) ^ (2 * α) :=
      max_le (le_add_of_nonneg_right h1z_nn) (le_add_of_nonneg_left hm1_nn)
    change bound z ≤ (C0 + 2 * (m + 1) ^ (2 * α)) + 2 * (1 - z) ^ (2 * α)
    dsimp only [bound]
    linarith

private lemma kappa5Term_integrable {α : ℝ} (hα : -(1 / 2 : ℝ) < α) (k : ℕ) :
    (∀ y ∈ Ioc (0 : ℝ) 1, IntervalIntegrable (fun z ↦
      ((y + ((k + 1 : ℕ) : ℝ)) ^ α - (y + ((k + 1 : ℕ) : ℝ) - z) ^ α) *
        ((y + ((k + 1 : ℕ) : ℝ)) ^ α - ((k + 1 : ℕ) : ℝ) ^ α)) volume 0 1) ∧
    IntervalIntegrable (fun y ↦ ∫ z in (0 : ℝ)..1,
      ((y + ((k + 1 : ℕ) : ℝ)) ^ α - (y + ((k + 1 : ℕ) : ℝ) - z) ^ α) *
        ((y + ((k + 1 : ℕ) : ℝ)) ^ α - ((k + 1 : ℕ) : ℝ) ^ α)) volume 0 1 ∧
    ContinuousOn (fun y ↦ ∫ z in (0 : ℝ)..1,
      ((y + ((k + 1 : ℕ) : ℝ)) ^ α - (y + ((k + 1 : ℕ) : ℝ) - z) ^ α) *
        ((y + ((k + 1 : ℕ) : ℝ)) ^ α - ((k + 1 : ℕ) : ℝ) ^ α)) (Ioc 0 1) := by
  let m : ℝ := ((k + 1 : ℕ) : ℝ)
  have hm : (1 : ℝ) ≤ m := by dsimp only [m]; norm_cast; omega
  let K : ℝ := max (m ^ α) ((m + 1) ^ α) + m ^ α
  let C0 : ℝ := K * max (m ^ α) ((m + 1) ^ α)
  let bound : ℝ → ℝ := fun z ↦ C0 + K * max ((m + 1) ^ α) ((1 - z) ^ α)
  refine doubleIntegral_integrable_of_bound (bound := bound) ?_ ?_ ?_ ?_
  · intro y hy
    have hcont : ContinuousOn (fun z : ℝ ↦ (y + m - z) ^ α) (Icc 0 1) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun z hz ↦
        Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hy.1, hz.2, hm])
    exact (continuousOn_const.sub hcont).mul continuousOn_const
  · intro z hz
    have h1 : ContinuousOn (fun y : ℝ ↦ (y + m) ^ α) (Ioc 0 1) :=
      (continuousOn_id.add continuousOn_const).rpow_const fun y hy ↦
        Or.inl (by simp only [Pi.add_apply, id_eq]; linarith [hy.1, hm])
    have h2 : ContinuousOn (fun y : ℝ ↦ (y + m - z) ^ α) (Ioc 0 1) :=
      ((continuousOn_id.add continuousOn_const).sub continuousOn_const).rpow_const
        fun y hy ↦ Or.inl (by
          simp only [Pi.sub_apply, Pi.add_apply, id_eq]
          linarith [hy.1, hz.2, hm])
    exact (h1.sub h2).mul (h1.sub continuousOn_const)
  · intro y hy z hz
    rw [Real.norm_eq_abs, abs_mul]
    have hy_pos : 0 < y + m := by linarith [hy.1, hm]
    have hyz_pos : 0 < y + m - z := by linarith [hy.1, hz.2, hm]
    have h1 : (y + m) ^ α ≤ max (m ^ α) ((m + 1) ^ α) := by
      by_cases hα0 : 0 ≤ α
      · exact (Real.rpow_le_rpow hy_pos.le (by linarith [hy.2]) hα0).trans (le_max_right _ _)
      · push Not at hα0
        exact (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hy.1]) hα0.le).trans
          (le_max_left _ _)
    have h2 : (y + m - z) ^ α ≤ max ((m + 1) ^ α) ((1 - z) ^ α) := by
      by_cases hα0 : 0 ≤ α
      · exact (Real.rpow_le_rpow hyz_pos.le (by linarith [hy.2, hz.1]) hα0).trans
          (le_max_left _ _)
      · push Not at hα0
        exact (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hz.2)
          (by linarith [hy.1, hm]) hα0.le).trans (le_max_right _ _)
    have hfac1 : |(y + m) ^ α - (y + m - z) ^ α| ≤
        max (m ^ α) ((m + 1) ^ α) + max ((m + 1) ^ α) ((1 - z) ^ α) := by
      calc |(y + m) ^ α - (y + m - z) ^ α|
          ≤ |(y + m) ^ α| + |(y + m - z) ^ α| := abs_sub _ _
        _ = (y + m) ^ α + (y + m - z) ^ α := by
            rw [abs_of_nonneg (Real.rpow_nonneg hy_pos.le _),
              abs_of_nonneg (Real.rpow_nonneg hyz_pos.le _)]
        _ ≤ _ := add_le_add h1 h2
    have hfac2 : |(y + m) ^ α - m ^ α| ≤ K := by
      calc |(y + m) ^ α - m ^ α|
          ≤ |(y + m) ^ α| + |m ^ α| := abs_sub _ _
        _ = (y + m) ^ α + m ^ α := by
            rw [abs_of_nonneg (Real.rpow_nonneg hy_pos.le _),
              abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
        _ ≤ K := add_le_add h1 le_rfl
    have hm_nn : 0 ≤ m ^ α := Real.rpow_nonneg (by linarith) _
    have hK0 : 0 ≤ K := add_nonneg (le_trans hm_nn (le_max_left _ _)) hm_nn
    have hmax_nn : 0 ≤ max (m ^ α) ((m + 1) ^ α) + max ((m + 1) ^ α) ((1 - z) ^ α) :=
      add_nonneg (le_trans hm_nn (le_max_left _ _))
        (le_trans (Real.rpow_nonneg (by linarith) _) (le_max_left _ _))
    calc |(y + m) ^ α - (y + m - z) ^ α| * |(y + m) ^ α - m ^ α|
        ≤ (max (m ^ α) ((m + 1) ^ α) + max ((m + 1) ^ α) ((1 - z) ^ α)) * K :=
          mul_le_mul hfac1 hfac2 (abs_nonneg _) hmax_nn
      _ = bound z := by dsimp only [bound, C0]; ring
  · have hconst : IntegrableOn (fun _ : ℝ ↦ C0 + K * (m + 1) ^ α) (Ioo 0 1) volume :=
      integrableOn_const (by simp)
    have hrpow : IntegrableOn (fun z : ℝ ↦ K * (1 - z) ^ α) (Ioo 0 1) volume :=
      (integrableOn_Ioo_rpow_sub (by linarith)).const_mul K
    refine (hconst.add hrpow).mono'
      ((measurable_const.add ((measurable_const.max
        ((measurable_const.sub measurable_id).pow_const _)).const_mul K)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hm_nn : 0 ≤ m ^ α := Real.rpow_nonneg (by linarith) _
    have hm1_nn : 0 ≤ (m + 1) ^ α := Real.rpow_nonneg (by linarith) _
    have h1z_nn : 0 ≤ (1 - z) ^ α := Real.rpow_nonneg (sub_pos.mpr hz.2).le _
    have hK0 : 0 ≤ K := add_nonneg (le_trans hm_nn (le_max_left _ _)) hm_nn
    have hC0 : 0 ≤ C0 := mul_nonneg hK0 (le_trans hm_nn (le_max_left _ _))
    have hnn : 0 ≤ bound z := add_nonneg hC0 (mul_nonneg hK0 (le_trans hm1_nn (le_max_left _ _)))
    rw [Real.norm_of_nonneg hnn]
    have hmax : max ((m + 1) ^ α) ((1 - z) ^ α) ≤ (m + 1) ^ α + (1 - z) ^ α :=
      max_le (le_add_of_nonneg_right h1z_nn) (le_add_of_nonneg_left hm1_nn)
    change bound z ≤ (C0 + K * (m + 1) ^ α) + K * (1 - z) ^ α
    dsimp only [bound]
    linarith [mul_le_mul_of_nonneg_left hmax hK0]

theorem kappa1Term_zero {α : ℝ} (hα : -(1 / 2 : ℝ) < α) :
    kappa1Term α 0 = 2 * α ^ 2 / ((α + 1) * (2 * α + 1)) := by
  rw [kappa1Term_def]
  have hcast : (((0 + 1 : ℕ) : ℝ)) = 1 := by norm_num
  simp_rw [hcast]
  have hsub : ∫ x in (0 : ℝ)..1, ((1 : ℝ) ^ α - (1 - x) ^ α) ^ 2 =
      ∫ u in (0 : ℝ)..1, ((1 : ℝ) ^ α - u ^ α) ^ 2 := by
    rw [intervalIntegral.integral_comp_sub_left
      (f := fun u ↦ ((1 : ℝ) ^ α - u ^ α) ^ 2) (a := 0) (b := 1) 1, sub_zero, sub_self]
  rw [hsub, integral_rpow_sub_rpow_sq hα zero_lt_one, Real.one_rpow, mul_one]

theorem kappa4Term_zero {α : ℝ} (hα : -(1 / 2 : ℝ) < α) :
    kappa4Term α 0 = α ^ 2 / ((α + 1) ^ 2 * (2 * α + 1)) := by
  rw [kappa4Term_def]
  let c : ℝ := 2 * α ^ 2 / ((α + 1) * (2 * α + 1))
  have heq : ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..(min 1 (y + ((0 : ℕ) : ℝ))),
      ((y + ((0 : ℕ) : ℝ)) ^ α - (y + ((0 : ℕ) : ℝ) - z) ^ α) ^ 2 =
      ∫ y in (0 : ℝ)..1, c * y ^ (2 * α + 1) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with y hy
    rw [uIoc_of_le zero_le_one] at hy
    rw [Nat.cast_zero, add_zero, min_eq_right hy.2]
    have hcomp : ∫ z in (0 : ℝ)..y, (y ^ α - (y - z) ^ α) ^ 2 =
        ∫ u in (0 : ℝ)..y, (y ^ α - u ^ α) ^ 2 := by
      rw [intervalIntegral.integral_comp_sub_left
        (f := fun u ↦ (y ^ α - u ^ α) ^ 2) (a := 0) (b := y) y, sub_zero, sub_self]
    rw [hcomp, integral_rpow_sub_rpow_sq hα hy.1]
  rw [heq, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    Real.one_rpow, Real.zero_rpow (by linarith), sub_zero,
    show 2 * α + 1 + 1 = 2 * (α + 1) by ring]
  have h1 : α + 1 ≠ 0 := by linarith
  have h2 : 2 * α + 1 ≠ 0 := by linarith
  dsimp only [c]
  field_simp [h1, h2]

theorem kappa2TrueTerm_eq {α : ℝ} (hα : -(1 / 2 : ℝ) < α) (k : ℕ) :
    kappa2TrueTerm α k = kappa3Term α k + kappa4Term α (k + 1) - 2 * kappa5Term α k := by
  rw [kappa2TrueTerm_def, kappa3Term_def, kappa4Term_def, kappa5Term_def]
  let m : ℝ := ((k + 1 : ℕ) : ℝ)
  have hm : (1 : ℝ) ≤ m := by dsimp only [m]; norm_cast; omega
  have hi3 : IntervalIntegrable (fun x ↦ ((x + m) ^ α - m ^ α) ^ 2) volume 0 1 :=
    intervalIntegrable_kappa3Term α k
  have hi4 := kappa4Term_integrable_succ hα k
  have hi5 := kappa5Term_integrable hα k
  have hsub1 : (∫ y in (0 : ℝ)..1, ((y + m) ^ α - m ^ α) ^ 2) +
      (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..min 1 (y + ((k + 1 : ℕ) : ℝ)),
        ((y + ((k + 1 : ℕ) : ℝ)) ^ α - (y + ((k + 1 : ℕ) : ℝ) - z) ^ α) ^ 2) -
      2 * (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
        ((y + m) ^ α - (y + m - z) ^ α) * ((y + m) ^ α - m ^ α)) =
      ∫ y in (0 : ℝ)..1, (((y + m) ^ α - m ^ α) ^ 2 +
        (∫ z in (0 : ℝ)..1, ((y + m) ^ α - (y + m - z) ^ α) ^ 2) -
        2 * ∫ z in (0 : ℝ)..1, ((y + m) ^ α - (y + m - z) ^ α) * ((y + m) ^ α - m ^ α)) := by
    have hmin : (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..min 1 (y + ((k + 1 : ℕ) : ℝ)),
        ((y + ((k + 1 : ℕ) : ℝ)) ^ α - (y + ((k + 1 : ℕ) : ℝ) - z) ^ α) ^ 2) =
        ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, ((y + m) ^ α - (y + m - z) ^ α) ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with y hy
      rw [uIoc_of_le zero_le_one] at hy
      have hmy : 1 ≤ y + ((k + 1 : ℕ) : ℝ) := by linarith [hy.1, hm]
      rw [min_eq_left hmy]
    rw [hmin, ← intervalIntegral.integral_add hi3 hi4.2.1, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hi3.add hi4.2.1) (hi5.2.1.const_mul 2)]
  rw [hsub1]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with y hy
  rw [uIoc_of_le zero_le_one] at hy
  have h1 : ((y + m) ^ α - m ^ α) ^ 2 = ∫ z in (0 : ℝ)..1, ((y + m) ^ α - m ^ α) ^ 2 := by
    simp
  rw [h1, ← intervalIntegral.integral_add intervalIntegrable_const (hi4.1 y hy),
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (intervalIntegrable_const.add (hi4.1 y hy))
      ((hi5.1 y hy).const_mul 2)]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  ring

private lemma kappa1Term_le_of_succ {α : ℝ} (hα : α ≤ 1) (m : ℕ) :
    kappa1Term α (m + 1) ≤ (α ^ 2 / 3) * ((m + 1 : ℕ) : ℝ) ^ (2 * α - 2) := by
  rw [kappa1Term_def]
  let M : ℝ := ((m + 2 : ℕ) : ℝ)
  let L : ℝ := ((m + 1 : ℕ) : ℝ)
  have hL : (1 : ℝ) ≤ L := by dsimp only [L]; norm_cast; omega
  have hL0 : 0 < L := by linarith
  have hint_l : IntervalIntegrable
      (fun x ↦ (((m + 1 + 1 : ℕ) : ℝ) ^ α - (((m + 1 + 1 : ℕ) : ℝ) - x) ^ α) ^ 2)
      volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    have hcont : ContinuousOn (fun x : ℝ ↦ (M - x) ^ α) (Icc 0 1) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦
        Or.inl (by simp only [Pi.sub_apply, id_eq]; push_cast; linarith [hx.2, hL])
    have hfull : ContinuousOn (fun x : ℝ ↦ (M ^ α - (M - x) ^ α) ^ 2) (Icc 0 1) :=
      (continuousOn_const.sub hcont).pow 2
    simpa [M, Nat.cast_add, Nat.cast_one, add_assoc] using hfull
  have hint_r : IntervalIntegrable (fun x : ℝ ↦ α ^ 2 * L ^ (2 * α - 2) * x ^ 2) volume 0 1 :=
    (continuousOn_const.mul (continuous_pow 2).continuousOn).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint_l hint_r fun x hx ↦ by
    have hxM : 0 < M - x := by dsimp only [M]; push_cast; linarith [hx.2, hL]
    have hM0 : 0 < M := by dsimp only [M]; norm_cast; omega
    have hmvt := abs_rpow_sub_rpow_le hα hxM hM0
    have hmin : min (M - x) M = M - x := min_eq_left (by linarith [hx.1])
    have hmin_ge : L ≤ M - x := by dsimp only [L, M]; push_cast; linarith [hx.2]
    have hpow_le : (M - x) ^ (α - 1) ≤ L ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hL0 hmin_ge (sub_nonpos.mpr hα)
    have hsub : |M - (M - x)| = x := by rw [sub_sub_cancel, abs_of_nonneg hx.1]
    have habs : |M ^ α - (M - x) ^ α| ≤ |α| * L ^ (α - 1) * x := by
      calc |M ^ α - (M - x) ^ α|
          ≤ |α| * (min (M - x) M) ^ (α - 1) * |M - (M - x)| := hmvt
        _ = |α| * (M - x) ^ (α - 1) * x := by rw [hmin, hsub]
        _ ≤ |α| * L ^ (α - 1) * x :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg α)) hx.1
    have hsq := sq_le_sq' (abs_le.mp habs).1 (abs_le.mp habs).2
    have hL2 : (L ^ (α - 1)) ^ 2 = L ^ (2 * α - 2) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hL0.le]
      congr 1; ring
    have hsq_eq : (|α| * L ^ (α - 1) * x) ^ 2 = α ^ 2 * L ^ (2 * α - 2) * x ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, hL2]
    have hcast : ((m + 1 + 1 : ℕ) : ℝ) = M := rfl
    rw [hcast]
    exact hsq.trans_eq hsq_eq
  refine hmono.trans_eq ?_
  rw [intervalIntegral.integral_const_mul]
  have hint_sq : ∫ x in (0 : ℝ)..1, x ^ 2 = 1 / 3 := by norm_num
  rw [hint_sq]
  ring

private lemma kappa3Term_le {α : ℝ} (hα : α ≤ 1) (k : ℕ) :
    kappa3Term α k ≤ (α ^ 2 / 3) * ((k + 1 : ℕ) : ℝ) ^ (2 * α - 2) := by
  rw [kappa3Term_def]
  let m : ℝ := ((k + 1 : ℕ) : ℝ)
  have hm0 : 0 < m := by dsimp only [m]; norm_cast; omega
  have hint_r : IntervalIntegrable (fun x : ℝ ↦ α ^ 2 * m ^ (2 * α - 2) * x ^ 2) volume 0 1 :=
    (continuousOn_const.mul (continuous_pow 2).continuousOn).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_kappa3Term α k) hint_r fun x hx ↦ by
    have hxm : 0 < x + m := by linarith [hx.1]
    have hmvt := abs_rpow_sub_rpow_le hα hm0 hxm
    have hmin : min m (x + m) = m := min_eq_left (by linarith [hx.1])
    have hsub : |(x + m) - m| = x := by rw [add_sub_cancel_right, abs_of_nonneg hx.1]
    rw [hmin, hsub] at hmvt
    have hsq : ((x + m) ^ α - m ^ α) ^ 2 ≤ (|α| * m ^ (α - 1) * x) ^ 2 := by
      rw [← sq_abs ((x + m) ^ α - m ^ α)]
      exact pow_le_pow_left₀ (abs_nonneg _) hmvt 2
    have hm2 : (m ^ (α - 1)) ^ 2 = m ^ (2 * α - 2) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hm0.le]; congr 1; ring
    have hsq_eq : (|α| * m ^ (α - 1) * x) ^ 2 = α ^ 2 * m ^ (2 * α - 2) * x ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, hm2]
    exact hsq.trans_eq hsq_eq
  refine hmono.trans_eq ?_
  rw [intervalIntegral.integral_const_mul]
  have hint_sq : ∫ x in (0 : ℝ)..1, x ^ 2 = 1 / 3 := by norm_num
  rw [hint_sq]
  ring

private lemma kappa4Term_le_of_succ {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α ≤ 1) (m : ℕ) :
    kappa4Term α (m + 2) ≤ (α ^ 2 / 3) * ((m + 1 : ℕ) : ℝ) ^ (2 * α - 2) := by
  rw [kappa4Term_def]
  let M : ℝ := ((m + 2 : ℕ) : ℝ)
  let L : ℝ := ((m + 1 : ℕ) : ℝ)
  have hL0 : 0 < L := by dsimp only [L]; norm_cast; omega
  have hM : (2 : ℝ) ≤ M := by dsimp only [M]; norm_cast; omega
  have hi4 := kappa4Term_integrable_succ hα_lo (m + 1)
  have hmin : ∀ y ∈ Icc (0 : ℝ) 1, min 1 (y + ((m + 2 : ℕ) : ℝ)) = 1 := fun y hy ↦
    min_eq_left (by linarith [hy.1, hM])
  have heq : (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..min 1 (y + ((m + 2 : ℕ) : ℝ)),
      ((y + ((m + 2 : ℕ) : ℝ)) ^ α - (y + ((m + 2 : ℕ) : ℝ) - z) ^ α) ^ 2) =
      ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
        ((y + M) ^ α - (y + M - z) ^ α) ^ 2 := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy
    rw [hmin y hy]
  rw [heq]
  have hint_outer : IntervalIntegrable
      (fun y ↦ ∫ z in (0 : ℝ)..1, ((y + M) ^ α - (y + M - z) ^ α) ^ 2) volume 0 1 := by
    simpa [M, Nat.cast_add, Nat.cast_one, add_assoc] using hi4.2.1
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint_outer
    (intervalIntegrable_const (c := α ^ 2 / 3 * L ^ (2 * α - 2))) fun y hy ↦ by
      have hint_in : IntervalIntegrable
          (fun z ↦ ((y + M) ^ α - (y + M - z) ^ α) ^ 2) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
        have hcont : ContinuousOn (fun z : ℝ ↦ (y + M - z) ^ α) (Icc 0 1) :=
          (continuousOn_const.sub continuousOn_id).rpow_const fun z hz ↦
            Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hy.1, hz.2, hM])
        exact (continuousOn_const.sub hcont).pow 2
      have hint_z2 : IntervalIntegrable
          (fun z : ℝ ↦ α ^ 2 * L ^ (2 * α - 2) * z ^ 2) volume 0 1 :=
        (continuousOn_const.mul (continuous_pow 2).continuousOn).intervalIntegrable
      have hin := intervalIntegral.integral_mono_on zero_le_one hint_in hint_z2 fun z hz ↦ by
        have hym : 0 < y + M := by linarith [hy.1, hM]
        have hymz : 0 < y + M - z := by linarith [hy.1, hz.2, hM]
        have hmvt := abs_rpow_sub_rpow_le hα_hi hymz hym
        have hmin_eq : min (y + M - z) (y + M) = y + M - z := min_eq_left (by linarith [hz.1])
        have hsub : |(y + M) - (y + M - z)| = z := by
          rw [sub_sub_cancel, abs_of_nonneg hz.1]
        rw [hmin_eq, hsub] at hmvt
        have hle : L ≤ y + M - z := by
          dsimp only [L, M]; push_cast; linarith [hy.1, hz.2]
        have hpow_le : (y + M - z) ^ (α - 1) ≤ L ^ (α - 1) :=
          Real.rpow_le_rpow_of_nonpos hL0 hle (sub_nonpos.mpr hα_hi)
        have habs : |(y + M) ^ α - (y + M - z) ^ α| ≤ |α| * L ^ (α - 1) * z :=
          hmvt.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg α)) hz.1)
        have hsq : ((y + M) ^ α - (y + M - z) ^ α) ^ 2 ≤ (|α| * L ^ (α - 1) * z) ^ 2 := by
          rw [← sq_abs ((y + M) ^ α - (y + M - z) ^ α)]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        have hL2 : (L ^ (α - 1)) ^ 2 = L ^ (2 * α - 2) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hL0.le]; congr 1; ring
        have hsq_eq : (|α| * L ^ (α - 1) * z) ^ 2 = α ^ 2 * L ^ (2 * α - 2) * z ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs, hL2]
        exact hsq.trans_eq hsq_eq
      refine hin.trans_eq ?_
      rw [intervalIntegral.integral_const_mul]
      have hint_sq : ∫ z in (0 : ℝ)..1, z ^ 2 = 1 / 3 := by norm_num
      rw [hint_sq]
      ring
  refine hmono.trans_eq ?_
  simp [L]

private lemma kappa5Term_abs_le {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α ≤ 1) (m : ℕ) :
    |kappa5Term α (m + 1)| ≤ α ^ 2 * ((m + 1 : ℕ) : ℝ) ^ (2 * α - 2) := by
  rw [kappa5Term_def]
  let M : ℝ := ((m + 2 : ℕ) : ℝ)
  let L : ℝ := ((m + 1 : ℕ) : ℝ)
  have hL0 : 0 < L := by dsimp only [L]; norm_cast; omega
  have hM : (2 : ℝ) ≤ M := by dsimp only [M]; norm_cast; omega
  have hi5 := kappa5Term_integrable hα_lo (m + 1)
  have hcast_hi : ((m + 1 + 1 : ℕ) : ℝ) = M := rfl
  have hint_outer : IntervalIntegrable (fun y ↦ ∫ z in (0 : ℝ)..1,
      ((y + M) ^ α - (y + M - z) ^ α) * ((y + M) ^ α - M ^ α)) volume 0 1 := by
    simpa [hcast_hi] using hi5.2.1
  rw [hcast_hi, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  have hle_on : ∀ y ∈ Icc (0 : ℝ) 1,
      ‖∫ z in (0 : ℝ)..1, ((y + M) ^ α - (y + M - z) ^ α) * ((y + M) ^ α - M ^ α)‖ ≤
        α ^ 2 * L ^ (2 * α - 2) := by
    intro y hy
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    have hint_norm : IntervalIntegrable (fun z : ℝ ↦
        ‖((y + M) ^ α - (y + M - z) ^ α) * ((y + M) ^ α - M ^ α)‖) volume 0 1 := by
      refine (ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_).norm
      have hc : ContinuousOn (fun z : ℝ ↦ (y + M - z) ^ α) (Icc 0 1) :=
        (continuousOn_const.sub continuousOn_id).rpow_const fun z hz ↦
          Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hy.1, hz.2, hM])
      exact (continuousOn_const.sub hc).mul continuousOn_const
    refine (intervalIntegral.integral_mono_on zero_le_one hint_norm
      (intervalIntegrable_const (c := α ^ 2 * L ^ (2 * α - 2))) fun z hz ↦ ?_).trans (by simp)
    rw [Real.norm_eq_abs, abs_mul]
    have hym : 0 < y + M := by linarith [hy.1, hM]
    have hymz : 0 < y + M - z := by linarith [hy.1, hz.2, hM]
    have hM0 : 0 < M := by linarith
    have h1 := abs_rpow_sub_rpow_le hα_hi hymz hym
    rw [min_eq_left (by linarith [hz.1]), sub_sub_cancel, abs_of_nonneg hz.1] at h1
    have h1' : |(y + M) ^ α - (y + M - z) ^ α| ≤ |α| * L ^ (α - 1) := by
      have hle : L ≤ y + M - z := by dsimp only [L, M]; push_cast; linarith [hy.1, hz.2]
      have hp := Real.rpow_le_rpow_of_nonpos hL0 hle (sub_nonpos.mpr hα_hi)
      have hL_nn : 0 ≤ |α| * L ^ (α - 1) := mul_nonneg (abs_nonneg α) (Real.rpow_nonneg hL0.le _)
      calc |(y + M) ^ α - (y + M - z) ^ α|
          ≤ |α| * (y + M - z) ^ (α - 1) * z := h1
        _ ≤ |α| * L ^ (α - 1) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp (abs_nonneg α)) hz.2 hz.1 hL_nn
        _ = |α| * L ^ (α - 1) := mul_one _
    have h2 := abs_rpow_sub_rpow_le hα_hi hM0 hym
    rw [min_eq_left (by linarith [hy.1]), add_sub_cancel_right, abs_of_nonneg hy.1] at h2
    have h2' : |(y + M) ^ α - M ^ α| ≤ |α| * L ^ (α - 1) := by
      have hle : L ≤ M := by dsimp only [L, M]; push_cast; linarith
      have hp := Real.rpow_le_rpow_of_nonpos hL0 hle (sub_nonpos.mpr hα_hi)
      have hL_nn : 0 ≤ |α| * L ^ (α - 1) := mul_nonneg (abs_nonneg α) (Real.rpow_nonneg hL0.le _)
      calc |(y + M) ^ α - M ^ α|
          ≤ |α| * M ^ (α - 1) * y := h2
        _ ≤ |α| * L ^ (α - 1) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp (abs_nonneg α)) hy.2 hy.1 hL_nn
        _ = |α| * L ^ (α - 1) := mul_one _
    have hL2 : (L ^ (α - 1)) * (L ^ (α - 1)) = L ^ (2 * α - 2) := by
      rw [← Real.rpow_add hL0]; congr 1; ring
    have hL_nn : 0 ≤ |α| * L ^ (α - 1) := mul_nonneg (abs_nonneg α) (Real.rpow_nonneg hL0.le _)
    calc |(y + M) ^ α - (y + M - z) ^ α| * |(y + M) ^ α - M ^ α|
        ≤ (|α| * L ^ (α - 1)) * (|α| * L ^ (α - 1)) :=
          mul_le_mul h1' h2' (abs_nonneg _) hL_nn
      _ = α ^ 2 * L ^ (2 * α - 2) := by
          rw [show (|α| * L ^ (α - 1)) * (|α| * L ^ (α - 1)) =
            (|α| * |α|) * (L ^ (α - 1) * L ^ (α - 1)) by ring, ← sq, sq_abs, hL2]
  exact (intervalIntegral.integral_mono_on zero_le_one hint_outer.norm
    (intervalIntegrable_const (c := α ^ 2 * L ^ (2 * α - 2))) hle_on).trans (by simp [L])

private lemma summable_nat_succ_rpow {p : ℝ} (hp : p < -1) :
    Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ p :=
  ((Real.summable_nat_rpow (p := p)).mpr hp).comp_injective Nat.succ_injective

theorem summable_kappa1Term {α : ℝ} (hα_hi : α < 1 / 2) :
    Summable (kappa1Term α) := by
  rw [← summable_nat_add_iff 1]
  have hdom : Summable fun m : ℕ ↦ (α ^ 2 / 3) * ((m + 1 : ℕ) : ℝ) ^ (2 * α - 2) :=
    (summable_nat_succ_rpow (by linarith)).mul_left _
  exact Summable.of_nonneg_of_le (fun m ↦ kappa1Term_nonneg α (m + 1))
    (fun m ↦ kappa1Term_le_of_succ (by linarith) m) hdom

theorem summable_kappa3Term {α : ℝ} (hα_hi : α < 1 / 2) :
    Summable (kappa3Term α) := by
  have hdom : Summable fun k : ℕ ↦ (α ^ 2 / 3) * ((k + 1 : ℕ) : ℝ) ^ (2 * α - 2) :=
    (summable_nat_succ_rpow (by linarith)).mul_left _
  exact Summable.of_nonneg_of_le (fun k ↦ kappa3Term_nonneg α k)
    (fun k ↦ kappa3Term_le (by linarith) k) hdom

theorem summable_kappa4Term {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) :
    Summable (kappa4Term α) := by
  rw [← summable_nat_add_iff 2]
  have hdom : Summable fun m : ℕ ↦ (α ^ 2 / 3) * ((m + 1 : ℕ) : ℝ) ^ (2 * α - 2) :=
    (summable_nat_succ_rpow (by linarith)).mul_left _
  exact Summable.of_nonneg_of_le (fun m ↦ kappa4Term_nonneg α (m + 2))
    (fun m ↦ kappa4Term_le_of_succ hα_lo (by linarith) m) hdom

theorem summable_kappa5Term {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) :
    Summable (kappa5Term α) := by
  rw [← summable_nat_add_iff 1]
  have hdom : Summable fun m : ℕ ↦ α ^ 2 * ((m + 1 : ℕ) : ℝ) ^ (2 * α - 2) :=
    (summable_nat_succ_rpow (by linarith)).mul_left _
  exact Summable.of_norm_bounded hdom fun m ↦ by
    simpa [Real.norm_eq_abs] using kappa5Term_abs_le hα_lo (by linarith) m

theorem summable_kappa2TrueTerm {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) :
    Summable (kappa2TrueTerm α) := by
  have h3 := summable_kappa3Term hα_hi
  have h4 := (summable_nat_add_iff 1).mpr (summable_kappa4Term hα_lo hα_hi)
  have h5 := (summable_kappa5Term hα_lo hα_hi).mul_left 2
  exact ((h3.add h4).sub h5).congr fun k ↦ (kappa2TrueTerm_eq hα_lo k).symm

theorem kappa1Sq_nonneg (α : ℝ) : 0 ≤ kappa1Sq α := by
  rw [kappa1Sq_def]
  exact tsum_nonneg (kappa1Term_nonneg α)

theorem kappa1_nonneg (α : ℝ) : 0 ≤ kappa1 α := by
  rw [kappa1_def]
  exact Real.sqrt_nonneg _

theorem kappa3_nonneg (α : ℝ) : 0 ≤ kappa3 α := by
  rw [kappa3_def]
  exact tsum_nonneg (kappa3Term_nonneg α)

theorem kappa4_nonneg (α : ℝ) : 0 ≤ kappa4 α := by
  rw [kappa4_def]
  exact tsum_nonneg (kappa4Term_nonneg α)

theorem kappa2TrueSq_nonneg {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) : 0 ≤ kappa2TrueSq α := by
  rw [kappa2TrueSq_def]
  have h1 : 0 ≤ 1 / ((2 * α + 1) * (2 * α + 2)) :=
    div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
  exact add_nonneg h1 (tsum_nonneg (kappa2TrueTerm_nonneg α))

theorem kappa2True_nonneg (α : ℝ) : 0 ≤ kappa2True α := by
  rw [kappa2True_def]
  exact Real.sqrt_nonneg _

theorem kappa2Paper_nonneg (α : ℝ) : 0 ≤ kappa2Paper α := by
  rw [kappa2Paper_def]
  exact Real.sqrt_nonneg _

theorem kappa2TrueSq_eq {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) :
    kappa2TrueSq α = kappa3 α + (1 - α) / (2 * (α + 1) ^ 2) + kappa4 α - 2 * kappa5 α := by
  have h3 := summable_kappa3Term hα_hi
  have h4 := summable_kappa4Term hα_lo hα_hi
  have h4_shift := (summable_nat_add_iff 1).mpr h4
  have h5 := summable_kappa5Term hα_lo hα_hi
  have hsum_eq : ∑' k : ℕ, kappa2TrueTerm α k =
      kappa3 α + (kappa4 α - kappa4Term α 0) - 2 * kappa5 α := by
    calc ∑' k : ℕ, kappa2TrueTerm α k
        = ∑' k : ℕ, (kappa3Term α k + kappa4Term α (k + 1) - 2 * kappa5Term α k) :=
          tsum_congr (kappa2TrueTerm_eq hα_lo)
      _ = (∑' k : ℕ, (kappa3Term α k + kappa4Term α (k + 1))) - ∑' k : ℕ, 2 * kappa5Term α k :=
          (h3.add h4_shift).tsum_sub (h5.mul_left 2)
      _ = ((∑' k : ℕ, kappa3Term α k) + ∑' k : ℕ, kappa4Term α (k + 1)) -
            2 * ∑' k : ℕ, kappa5Term α k := by
          rw [h3.tsum_add h4_shift, tsum_mul_left]
      _ = kappa3 α + (kappa4 α - kappa4Term α 0) - 2 * kappa5 α := by
          rw [kappa3_def, kappa4_def, kappa5_def, h4.tsum_eq_zero_add]
          ring
  rw [kappa2TrueSq_def, hsum_eq, kappa4Term_zero hα_lo]
  have h1 : α + 1 ≠ 0 := by linarith
  have h2 : 2 * α + 1 ≠ 0 := by linarith
  have h3' : 2 * α + 2 ≠ 0 := by linarith
  field_simp [h1, h2, h3']
  ring

theorem kappa1Term_zero_pos {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_ne : α ≠ 0) :
    0 < kappa1Term α 0 := by
  rw [kappa1Term_zero hα_lo]
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα_ne
  exact div_pos (mul_pos (by norm_num) hα2) (mul_pos (by linarith) (by linarith))

theorem kappa1Sq_pos {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) (hα_ne : α ≠ 0) :
    0 < kappa1Sq α := by
  rw [kappa1Sq_def]
  exact (summable_kappa1Term hα_hi).tsum_pos (kappa1Term_nonneg α) 0
    (kappa1Term_zero_pos hα_lo hα_ne)

theorem kappa1_pos {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) (hα_ne : α ≠ 0) :
    0 < kappa1 α := by
  rw [kappa1_def]
  exact Real.sqrt_pos.mpr (kappa1Sq_pos hα_lo hα_hi hα_ne)

theorem kappa1Sq_zero : kappa1Sq 0 = 0 := by
  rw [kappa1Sq_def]
  have h0 : ∀ k : ℕ, kappa1Term 0 k = 0 := fun k ↦ by
    rw [kappa1Term_def, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
    simp [Real.rpow_zero]
  simp [h0]

theorem kappa1_zero : kappa1 0 = 0 := by
  rw [kappa1_def, kappa1Sq_zero, Real.sqrt_zero]

theorem kappa2TrueSq_pos {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) : 0 < kappa2TrueSq α := by
  rw [kappa2TrueSq_def]
  have h1 : 0 < 1 / ((2 * α + 1) * (2 * α + 2)) :=
    div_pos zero_lt_one (mul_pos (by linarith) (by linarith))
  exact add_pos_of_pos_of_nonneg h1 (tsum_nonneg (kappa2TrueTerm_nonneg α))

theorem kappa2True_pos {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) : 0 < kappa2True α := by
  rw [kappa2True_def]
  exact Real.sqrt_pos.mpr (kappa2TrueSq_pos hα_lo)

theorem kappa5Term_nonneg (α : ℝ) (k : ℕ) : 0 ≤ kappa5Term α k := by
  rw [kappa5Term_def]
  let m : ℝ := ((k + 1 : ℕ) : ℝ)
  have hm : (1 : ℝ) ≤ m := by dsimp only [m]; norm_cast; omega
  refine intervalIntegral.integral_nonneg zero_le_one fun y hy ↦ ?_
  refine intervalIntegral.integral_nonneg zero_le_one fun z hz ↦ ?_
  have hy_m : 0 < y + m := by linarith [hy.1, hm]
  have hm_pos : 0 < m := by linarith
  rcases le_or_gt 0 α with hα0 | hα0
  · by_cases hyz : 0 ≤ y + m - z
    · exact mul_nonneg
        (sub_nonneg.mpr (Real.rpow_le_rpow hyz (by linarith [hz.1]) hα0))
        (sub_nonneg.mpr (Real.rpow_le_rpow hm_pos.le (by linarith [hy.1]) hα0))
    · push Not at hyz
      have hy0_eq : y = 0 := by linarith [hy.1, hz.2, hm]
      subst hy0_eq
      simp
  · by_cases hyz : 0 < y + m - z
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos hyz (by linarith [hz.1]) hα0.le))
        (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos hm_pos (by linarith [hy.1]) hα0.le))
    · push Not at hyz
      have hy0_eq : y = 0 := by linarith [hy.1, hz.2, hm]
      subst hy0_eq
      simp

theorem kappa5Term_pos {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_ne : α ≠ 0) (k : ℕ) :
    0 < kappa5Term α k := by
  rw [kappa5Term_def]
  let m : ℝ := ((k + 1 : ℕ) : ℝ)
  have hm : (1 : ℝ) ≤ m := by dsimp only [m]; norm_cast; omega
  have hm_pos : 0 < m := by linarith
  let g : ℝ → ℝ := fun y ↦ ∫ z in (0 : ℝ)..1,
    ((y + m) ^ α - (y + m - z) ^ α) * ((y + m) ^ α - m ^ α)
  have hg_int : IntervalIntegrable g volume 0 1 := (kappa5Term_integrable hα_lo k).2.1
  have hg_nn : ∀ y ∈ Ioc (0 : ℝ) 1, 0 ≤ g y := fun y hy ↦ by
    refine intervalIntegral.integral_nonneg zero_le_one fun z hz ↦ ?_
    have hymz : 0 < y + m - z := by linarith [hy.1, hz.2, hm]
    rcases lt_or_gt_of_ne hα_ne with hα0 | hα0
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos hymz (by linarith [hz.1]) hα0.le))
        (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos hm_pos (by linarith [hy.1]) hα0.le))
    · exact mul_nonneg
        (sub_nonneg.mpr (Real.rpow_le_rpow hymz.le (by linarith [hz.1]) hα0.le))
        (sub_nonneg.mpr (Real.rpow_le_rpow hm_pos.le (by linarith [hy.1]) hα0.le))
  have hpos_mid : ∀ y ∈ Icc (1 / 4 : ℝ) (3 / 4 : ℝ), 0 < g y := fun y hy ↦ by
    have hcont : ContinuousOn (fun z : ℝ ↦
        ((y + m) ^ α - (y + m - z) ^ α) * ((y + m) ^ α - m ^ α)) (Icc 0 1) := by
      have hc : ContinuousOn (fun z : ℝ ↦ (y + m - z) ^ α) (Icc 0 1) :=
        (continuousOn_const.sub continuousOn_id).rpow_const fun z hz ↦
          Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hy.1, hz.2, hm])
      exact (continuousOn_const.sub hc).mul continuousOn_const
    refine intervalIntegral.integral_pos zero_lt_one hcont (fun z hz ↦ ?_)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    · have hymz : 0 < y + m - z := by linarith [hy.1, hz.2, hm]
      rcases lt_or_gt_of_ne hα_ne with hα0 | hα0
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos hymz (by linarith [hz.1]) hα0.le))
          (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos hm_pos (by linarith [hy.1]) hα0.le))
      · exact mul_nonneg
          (sub_nonneg.mpr (Real.rpow_le_rpow hymz.le (by linarith [hz.1]) hα0.le))
          (sub_nonneg.mpr (Real.rpow_le_rpow hm_pos.le (by linarith [hy.1]) hα0.le))
    · have hymz : 0 < y + m - 1 / 2 := by linarith [hy.1, hm]
      rcases lt_or_gt_of_ne hα_ne with hα0 | hα0
      · exact mul_pos_of_neg_of_neg
          (sub_neg.mpr (Real.rpow_lt_rpow_of_neg hymz (by linarith) hα0))
          (sub_neg.mpr (Real.rpow_lt_rpow_of_neg hm_pos (by linarith [hy.1]) hα0))
      · exact mul_pos
          (sub_pos.mpr (Real.rpow_lt_rpow hymz.le (by linarith) hα0))
          (sub_pos.mpr (Real.rpow_lt_rpow hm_pos.le (by linarith [hy.1]) hα0))
  have hcont_mid : ContinuousOn g (Icc (1 / 4 : ℝ) (3 / 4 : ℝ)) :=
    (kappa5Term_integrable hα_lo k).2.2.mono fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hmid_pos : 0 < ∫ y in (1 / 4 : ℝ)..(3 / 4 : ℝ), g y :=
    intervalIntegral.integral_pos (by norm_num) hcont_mid
      (fun y hy ↦ (hpos_mid y ⟨hy.1.le, hy.2⟩).le)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hpos_mid (1 / 2) ⟨by norm_num, by norm_num⟩⟩
  have hi1 : IntervalIntegrable g volume 0 (1 / 4) :=
    hg_int.mono_set (uIcc_subset_uIcc (by simp) (by simp; norm_num))
  have hi2 : IntervalIntegrable g volume (1 / 4) (3 / 4) :=
    hg_int.mono_set (uIcc_subset_uIcc (by simp; norm_num) (by simp; norm_num))
  have hi3 : IntervalIntegrable g volume (3 / 4) 1 :=
    hg_int.mono_set (uIcc_subset_uIcc (by simp; norm_num) (by simp))
  have hi12 : IntervalIntegrable g volume 0 (3 / 4) :=
    hg_int.mono_set (uIcc_subset_uIcc (by simp) (by simp; norm_num))
  have hsplit : ∫ y in (0 : ℝ)..1, g y =
      (∫ y in (0 : ℝ)..(1 / 4 : ℝ), g y) +
        (∫ y in (1 / 4 : ℝ)..(3 / 4 : ℝ), g y) +
        (∫ y in (3 / 4 : ℝ)..1, g y) := by
    rw [(intervalIntegral.integral_add_adjacent_intervals hi12 hi3).symm,
      (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm]
  have hnn1 : 0 ≤ ∫ y in (0 : ℝ)..(1 / 4 : ℝ), g y := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_nonneg measurableSet_Ioc fun y hy ↦ hg_nn y ⟨hy.1, hy.2.trans (by norm_num)⟩
  have hnn3 : 0 ≤ ∫ y in (3 / 4 : ℝ)..1, g y := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_nonneg measurableSet_Ioc fun y hy ↦ hg_nn y ⟨by linarith [hy.1], hy.2⟩
  change 0 < ∫ y in (0 : ℝ)..1, g y
  linarith

theorem kappa5_pos {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) (hα_ne : α ≠ 0) :
    0 < kappa5 α := by
  rw [kappa5_def]
  exact (summable_kappa5Term hα_lo hα_hi).tsum_pos (kappa5Term_nonneg α) 0
    (kappa5Term_pos hα_lo hα_ne 0)

theorem kappa2TrueSq_lt_kappa2PaperSq {α : ℝ} (hα_lo : 0 < α) (hα_hi : α < 1 / 2) :
    kappa2TrueSq α < kappa2PaperSq α := by
  rw [kappa2TrueSq_eq (by linarith) hα_hi, kappa2PaperSq_def]
  have h5 := kappa5_pos (by linarith) hα_hi hα_lo.ne'
  have hfrac : (1 - α) / (2 * (α + 1) ^ 2) < (2 * α + 1) / (2 * (α + 1) ^ 2) :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  linarith

theorem kappa2True_lt_kappa2Paper {α : ℝ} (hα_lo : 0 < α) (hα_hi : α < 1 / 2) :
    kappa2True α < kappa2Paper α := by
  rw [kappa2True_def, kappa2Paper_def]
  exact Real.sqrt_lt_sqrt (kappa2TrueSq_nonneg (by linarith))
    (kappa2TrueSq_lt_kappa2PaperSq hα_lo hα_hi)

private lemma rpow_neg_three_halves_le_telescoping (k : ℕ) :
    ((k + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      2 * (((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - ((k + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let a : ℝ := ((k + 1 : ℕ) : ℝ)
  let b : ℝ := ((k + 2 : ℕ) : ℝ)
  have ha : (1 : ℝ) ≤ a := by dsimp only [a]; norm_cast; omega
  have hb : b = a + 1 := by dsimp only [a, b]; push_cast; ring
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  let sa : ℝ := √a
  let sb : ℝ := √b
  have hsa0 : 0 < sa := Real.sqrt_pos.mpr ha0
  have hsb0 : 0 < sb := Real.sqrt_pos.mpr hb0
  have hsa_le : sa ≤ sb := Real.sqrt_le_sqrt (by linarith)
  have hsa_sq : sa ^ 2 = a := Real.sq_sqrt ha0.le
  have hsb_sq : sb ^ 2 = b := Real.sq_sqrt hb0.le
  have ha_rpow : a ^ (-(1 / 2 : ℝ)) = sa⁻¹ := by
    rw [Real.rpow_neg ha0.le, ← Real.sqrt_eq_rpow]
  have hb_rpow : b ^ (-(1 / 2 : ℝ)) = sb⁻¹ := by
    rw [Real.rpow_neg hb0.le, ← Real.sqrt_eq_rpow]
  have hb3_rpow : b ^ (-(3 / 2 : ℝ)) = (sb ^ 3)⁻¹ := by
    rw [Real.rpow_neg hb0.le, show (3 / 2 : ℝ) = (1 / 2 : ℝ) * 3 by norm_num,
      Real.rpow_mul hb0.le, ← Real.sqrt_eq_rpow,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [ha_rpow, hb_rpow, hb3_rpow]
  have hdiff : sb ^ 2 - sa ^ 2 = 1 := by linarith
  have hmul : (sb - sa) * (sb + sa) = 1 := by linarith
  have hinv_diff : sa⁻¹ - sb⁻¹ = 1 / (sa * sb * (sb + sa)) := by
    have hsb_sa : sb + sa ≠ 0 := by positivity
    calc sa⁻¹ - sb⁻¹ = (sb - sa) / (sa * sb) := by field_simp [hsa0.ne', hsb0.ne']
      _ = ((sb - sa) * (sb + sa)) / (sa * sb * (sb + sa)) := by field_simp [hsb_sa]
      _ = 1 / (sa * sb * (sb + sa)) := by rw [hmul]
  have hdenom : sa * sb * (sb + sa) ≤ 2 * sb ^ 3 := by
    have h1 : sa * sb ≤ sb * sb := mul_le_mul_of_nonneg_right hsa_le hsb0.le
    have h2 : sb + sa ≤ 2 * sb := by linarith
    calc sa * sb * (sb + sa)
        ≤ (sb * sb) * (2 * sb) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 * sb ^ 3 := by ring
  rw [hinv_diff]
  calc (sb ^ 3)⁻¹ = 2 / (2 * sb ^ 3) := by ring
    _ ≤ 2 / (sa * sb * (sb + sa)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hdenom
    _ = 2 * (1 / (sa * sb * (sb + sa))) := by ring

theorem kappa1Sq_quarter_lt_one : kappa1Sq (1 / 4) < 1 := by
  have h0 : kappa1Term (1 / 4) 0 = 1 / 15 := by
    rw [kappa1Term_zero (by norm_num)]
    norm_num
  have hsum_k1 : Summable (kappa1Term (1 / 4)) := summable_kappa1Term (by norm_num)
  have hsum_rpow : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    summable_nat_succ_rpow (by norm_num)
  have hle_sum_rpow : ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
    have hshift : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
      (summable_nat_add_iff 1).mpr hsum_rpow
    have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 := by
      intro N
      have htel : ∑ k ∈ Finset.range N,
          (((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - ((k + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) =
          ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - ((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Finset.sum_range_sub' (fun k ↦ ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) N
      calc ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
          ≤ ∑ k ∈ Finset.range N, 2 *
              (((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - ((k + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) :=
            Finset.sum_le_sum fun k _ ↦ rpow_neg_three_halves_le_telescoping k
        _ = 2 * (1 - ((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
            rw [← Finset.mul_sum, htel]; norm_num
        _ ≤ 2 := by
            have hnn : 0 ≤ ((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_nonneg (Nat.cast_nonneg _) _
            linarith
    have htsum_tail : ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 :=
      le_of_tendsto hshift.hasSum.tendsto_sum_nat (.of_forall hpart)
    rw [hsum_rpow.tsum_eq_zero_add]
    have htsum_tail' : ∑' b : ℕ, (((b + 1 + 1 : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ)) ≤ 2 := htsum_tail
    norm_num at htsum_tail' ⊢
    linarith
  have hle_tail : ∑' m : ℕ, kappa1Term (1 / 4) (m + 1) ≤ (1 / 48 : ℝ) * 3 := by
    have hterm : ∀ m : ℕ, kappa1Term (1 / 4) (m + 1) ≤
        (1 / 48 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := fun m ↦ by
      have h := kappa1Term_le_of_succ (α := 1 / 4) (by norm_num) m
      norm_num at h
      simpa using h
    have hsum_shift : Summable (fun m : ℕ ↦ kappa1Term (1 / 4) (m + 1)) :=
      (summable_nat_add_iff 1).mpr hsum_k1
    calc ∑' m : ℕ, kappa1Term (1 / 4) (m + 1)
        ≤ ∑' m : ℕ, (1 / 48 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
          hsum_shift.tsum_le_tsum hterm (hsum_rpow.mul_left _)
      _ = (1 / 48 : ℝ) * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := tsum_mul_left
      _ ≤ (1 / 48 : ℝ) * 3 := mul_le_mul_of_nonneg_left hle_sum_rpow (by norm_num)
  rw [kappa1Sq_def, hsum_k1.tsum_eq_zero_add, h0]
  linarith

end

end

end Papers.arxiv_2203_02460
