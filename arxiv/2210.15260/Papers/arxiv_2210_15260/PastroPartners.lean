module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vutha Vichhea Chea, Luc Vinet, Meri Zaimi,
   Alexei Zhedanov, "An algebraic treatment of the Pastro polynomials on the real line",
   arXiv:2210.15260v1, https://arxiv.org/abs/2210.15260, DOI: https://doi.org/10.1090/proc/16458.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15260.PastroPolynomials
public import Papers.arxiv_2210_15260.BaxterQuadrature

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Explicit Pastro Grid, Weights, Baxter Coefficients, Norms, and Laurent Partners

Formalization of the explicit finite $q$-grid, discrete biorthogonality weights, normalization
constants, parameter-reversal invariance $\mathcal{T}$, Baxter recurrence coefficients
$(\alpha_n, \beta_n)$, closed-form Baxter norm identification, and explicit ${}_2\phi_1$ Laurent
partner polynomials $R_n(x)$ under standard Lean axioms, following Section 5 and Subsection 5.1
(`\label{prop:biorth}`, and `\label{transf T}`) of V. V. Chea, L. Vinet,
M. Zaimi, and A. Zhedanov, *An algebraic treatment of the Pastro polynomials on the real line*
(`main.tex`, `arXiv:2210.15260v1`).

## Main declarations

* **Finite $q$-grid and reversal**: `Papers.arxiv_2210_15260.gridRev`, `gridRev_involutive`,
  `gridRev_bijective`, `qGrid`, `qGrid_ne_zero`, `qGrid_injective`, `qGrid_gridRev`,
  `qGrid_gridRev_mul`, `qGrid_gridRev_eq_mul_inv`.
* **Truncation nonvanishing and $q$-Pochhammer reversal**:
  `Papers.arxiv_2210_15260.qPochhammer_ne_zero_of_le`, `qPochhammer_inv_mul_zpow`,
  `qPochhammer_trunc_div_ne_zero`, `qPochhammer_ne_zero_of_mul_inv_succ`,
  `qPochhammer_pred_ne_zero_of_mul_inv_succ`, `one_sub_mul_inv_ne_zero_of_mul_inv_succ`,
  `qPochhammer_trunc_div_top_ne_zero`, `qPochhammer_transformT_ne_zero`.
* **Explicit weight, norm, and $\mathcal{T}$-invariance**:
  `Papers.arxiv_2210_15260.pastroWeight`, `pastroWeight_zero_index`, `pastroWeight_ne_zero`,
  `pastroNorm`, `pastroNorm_zero`, `pastroNorm_succ`, `pastroNorm_trunc_eq_zero`,
  `pastroNorm_trunc_ne_zero`, `paramTransformT`, `paramTransformT_paramTransformT`,
  `pastroWeight_transformT`.
* **Explicit Baxter coefficients and closed-form norm**:
  `Papers.arxiv_2210_15260.pastroBaxterAlpha`, `pastroBaxterAlpha_zero`,
  `pastroBaxterAlpha_ne_zero`, `pastroPoly_one_eq_X_sub_pastroBaxterAlpha_zero`,
  `pastroBaxterBeta`, `pastroBaxterBeta_ne_zero`, `pastroPartnerQ`, `pastroPartnerQ_zero`,
  `one_sub_pastroBaxterAlpha_mul_beta`, `baxterNorm_pastro_eq_pastroNorm`.
* **Explicit Laurent partner $R_n(x)$ and ${}_2\phi_1$ bridge**:
  `Papers.arxiv_2210_15260.pastroPartnerPrefactor`, `pastroPartnerCoeff`,
  `pastroPartnerCoeff_self`, `pastroPartnerLaurent`, `evalLaurent_pastroPartnerLaurent`,
  `evalLaurent_pastroPartnerLaurent_eq_phi21`.

## Source correspondence

* `main.tex` (`\label{sect biorth}`,
  under standard Lean axioms):
  - `\label{q-grid}`: `qGrid`, `qGrid_ne_zero`, `qGrid_injective`.
  - `\label{full eq weight}`: `pastroWeight`, `pastroWeight_zero_index`, `pastroWeight_ne_zero`.
  - `\label{full norm h}`: `pastroNorm`, `pastroNorm_zero`, `pastroNorm_succ`,
    `pastroNorm_trunc_eq_zero`, `pastroNorm_trunc_ne_zero`, `baxterNorm_pastro_eq_pastroNorm`.
  - `\label{full poly Q}`: `pastroPartnerPrefactor`, `pastroPartnerCoeff`,
    `pastroPartnerCoeff_self`, `pastroPartnerLaurent`, `evalLaurent_pastroPartnerLaurent`,
    `evalLaurent_pastroPartnerLaurent_eq_phi21`.
  - `\label{full rec coeff alpha}`, `\label{full rec coeff beta}`: `pastroBaxterAlpha`,
    `pastroBaxterBeta`, `pastroPartnerQ`, `one_sub_pastroBaxterAlpha_mul_beta`.
  - `\label{transf T}`: `gridRev`, `paramTransformT`, `pastroWeight_transformT`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_15260

noncomputable section

/-! ### 1. Finite $q$-Grid and Index Reversal -/

section GridAndReversal

/-- Index reversal $s \mapsto N - 1 - s$ on `Fin N`. -/
def gridRev {N : ℕ} (s : Fin N) : Fin N := ⟨N - 1 - (s : ℕ), by omega⟩

/-- Unfolding identity for `gridRev`. -/
theorem gridRev_def {N : ℕ} (s : Fin N) : gridRev s = ⟨N - 1 - (s : ℕ), by omega⟩ := rfl

/-- Underlying natural-number value of `gridRev s`. -/
@[simp, grind =]
theorem coe_gridRev {N : ℕ} (s : Fin N) : (gridRev s : ℕ) = N - 1 - (s : ℕ) := rfl

/-- Index reversal `gridRev` on `Fin N` is an involution. -/
theorem gridRev_involutive {N : ℕ} : Function.Involutive (gridRev (N := N)) := by
  intro s; ext; simp only [coe_gridRev]; omega

/-- Applying `gridRev` twice returns the original index. -/
@[simp, grind =]
theorem gridRev_gridRev {N : ℕ} (s : Fin N) : gridRev (gridRev s) = s := gridRev_involutive s

/-- Index reversal `gridRev` on `Fin N` is bijective. -/
theorem gridRev_bijective {N : ℕ} : Function.Bijective (gridRev (N := N)) :=
  gridRev_involutive.bijective

variable {K : Type*} [Field K]

/-- The $N$-point finite $q$-grid $x_s = q^{s + 1}$ for $s \in \mathrm{Fin}\, N$. -/
def qGrid (q : K) {N : ℕ} (s : Fin N) : K := q ^ ((s : ℕ) + 1)

/-- Unfolding identity for `qGrid`. -/
theorem qGrid_def (q : K) {N : ℕ} (s : Fin N) : qGrid q s = q ^ ((s : ℕ) + 1) := rfl

/-- Evaluation formula for `qGrid`. -/
@[simp, grind =]
theorem qGrid_apply (q : K) {N : ℕ} (s : Fin N) : qGrid q s = q ^ ((s : ℕ) + 1) := rfl

/-- Every node of `qGrid q` is nonzero when `q ≠ 0`. -/
theorem qGrid_ne_zero {q : K} (hq : q ≠ 0) {N : ℕ} (s : Fin N) : qGrid q s ≠ 0 := by
  rw [qGrid_apply]; exact pow_ne_zero _ hq

/-- The finite $q$-grid `qGrid q` on `Fin N` is injective when `q ≠ 0` and `(q; q)_N ≠ 0`. -/
theorem qGrid_injective {q : K} {N : ℕ} (hq₀ : q ≠ 0) (hqq : TauCeti.qPochhammer q q N ≠ 0) :
    Function.Injective (qGrid q (N := N)) := by
  have hlt : ∀ {i j : Fin N}, (i : ℕ) < (j : ℕ) → qGrid q i ≠ qGrid q j := by
    intro i j hij heq
    rw [qGrid_apply, qGrid_apply] at heq
    set d : ℕ := (j : ℕ) - (i : ℕ) - 1
    have hsplit : (j : ℕ) + 1 = ((i : ℕ) + 1) + (d + 1) := by omega
    conv_rhs at heq => rw [hsplit, pow_add, pow_succ' q d]
    have hmul : q ^ ((i : ℕ) + 1) * 1 = q ^ ((i : ℕ) + 1) * (q * q ^ d) := by rwa [mul_one]
    exact TauCeti.qPochhammer_ne_zero_iff.mp hqq d (by omega)
      (mul_left_cancel₀ (pow_ne_zero _ hq₀) hmul).symm
  intro i j heq
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hji
  · exact absurd heq (hlt hij)
  · exact Fin.ext hij
  · exact absurd heq.symm (hlt hji)

/-- The reversed grid node `qGrid q (gridRev s)` equals `q ^ (N - s)`. -/
theorem qGrid_gridRev (q : K) {N : ℕ} (s : Fin N) :
    qGrid q (gridRev s) = q ^ (N - (s : ℕ)) := by
  rw [qGrid_apply, coe_gridRev]; congr 1; omega

/-- Product of opposite grid nodes: `qGrid q (gridRev s) * qGrid q s = q ^ (N + 1)`. -/
theorem qGrid_gridRev_mul (q : K) {N : ℕ} (s : Fin N) :
    qGrid q (gridRev s) * qGrid q s = q ^ (N + 1) := by
  rw [qGrid_gridRev, qGrid_apply, ← pow_add]; congr 1; omega

/-- Reciprocal relation `qGrid q (gridRev s) = q ^ (N + 1) * (qGrid q s)⁻¹` when `q ≠ 0`. -/
theorem qGrid_gridRev_eq_mul_inv {q : K} (hq : q ≠ 0) {N : ℕ} (s : Fin N) :
    qGrid q (gridRev s) = q ^ (N + 1) * (qGrid q s)⁻¹ := by
  rw [← qGrid_gridRev_mul q s, mul_inv_cancel_right₀ (qGrid_ne_zero hq s)]

end GridAndReversal

/-! ### 2. $q$-Pochhammer Nonvanishing and Reversal Identities -/

section QPochhammerIdentities

variable {K : Type*} [Field K]

/-- Monotonicity of nonvanishing for `TauCeti.qPochhammer`: if `(a; q)_n ≠ 0` and `k ≤ n`,
then `(a; q)_k ≠ 0`. -/
theorem qPochhammer_ne_zero_of_le {a q : K} {n k : ℕ}
    (h : TauCeti.qPochhammer a q n ≠ 0) (hk : k ≤ n) : TauCeti.qPochhammer a q k ≠ 0 :=
  TauCeti.qPochhammer_ne_zero_iff.mpr fun j hj ↦
    TauCeti.qPochhammer_ne_zero_iff.mp h j (lt_of_lt_of_le hj hk)

private lemma two_mul_choose_two_int (n : ℕ) :
    2 * ((n.choose 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; linarith

private lemma prod_neg_inv_mul_zpow_neg {b q : K} (hq : q ≠ 0) (hb : b ≠ 0) (m : ℕ) :
    ∏ j ∈ Finset.range m, (-b⁻¹ * q ^ (-(j : ℤ))) =
      (-1 : K) ^ m * b ^ (-(m : ℤ)) * q ^ (-((m.choose 2 : ℕ) : ℤ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, pow_succ]
    have hbm : b ^ (-((m + 1 : ℕ) : ℤ)) = b ^ (-(m : ℤ)) * b⁻¹ := by
      rw [← zpow_neg_one b, ← zpow_add₀ hb]; congr 1; push_cast; ring
    have hqm : q ^ (-(((m + m.choose 2 : ℕ) : ℤ))) =
        q ^ (-((m.choose 2 : ℕ) : ℤ)) * q ^ (-(m : ℤ)) := by
      rw [← zpow_add₀ hq]; congr 1; push_cast; ring
    rw [hbm, hqm]; ring

/-- Product-reversal identity for $q$-Pochhammer symbols:
`(b⁻¹ * q ^ (1 - m); q)_m = (-1)^m * b^(-m) * q^(-m.choose 2) * (b; q)_m` when `q ≠ 0` and
`b ≠ 0`. -/
theorem qPochhammer_inv_mul_zpow {b q : K} (hq : q ≠ 0) (hb : b ≠ 0) (m : ℕ) :
    TauCeti.qPochhammer (b⁻¹ * q ^ (1 - (m : ℤ))) q m =
      (-1 : K) ^ m * b ^ (-(m : ℤ)) * q ^ (-((m.choose 2 : ℕ) : ℤ)) *
        TauCeti.qPochhammer b q m := by
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, ← Finset.prod_range_reflect]
  have hterm : ∀ j ∈ Finset.range m,
      1 - b⁻¹ * q ^ (1 - (m : ℤ)) * q ^ (m - 1 - j) =
        (-b⁻¹ * q ^ (-(j : ℤ))) * (1 - b * q ^ j) := by
    intro j hj; rw [Finset.mem_range] at hj
    have hexp : q ^ (1 - (m : ℤ)) * q ^ (m - 1 - j) = q ^ (-(j : ℤ)) := by
      rw [← zpow_natCast q (m - 1 - j), ← zpow_add₀ hq]; congr 1; omega
    have hq' : q ^ (-(j : ℤ)) * q ^ j = 1 := by
      rw [← zpow_natCast q j, ← zpow_add₀ hq, neg_add_cancel, zpow_zero]
    rw [mul_assoc, hexp, mul_sub, mul_one]
    have hmul : -b⁻¹ * q ^ (-(j : ℤ)) * (b * q ^ j) = -1 := by
      rw [show -b⁻¹ * q ^ (-(j : ℤ)) * (b * q ^ j) = -(b⁻¹ * b) * (q ^ (-(j : ℤ)) * q ^ j)
        by ring, inv_mul_cancel₀ hb, hq', mul_one]
    rw [hmul]; ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, prod_neg_inv_mul_zpow_neg hq hb m]

private theorem qPochhammer_trunc_ne_zero {q : K} {N n : ℕ} (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hn : n < N) :
    TauCeti.qPochhammer (q ^ (1 - (N : ℤ))) q n ≠ 0 := by
  refine TauCeti.qPochhammer_ne_zero_iff.mpr fun k hk h1 ↦ ?_
  set d : ℕ := N - 2 - k
  have hmul : q ^ (1 - (N : ℤ)) * q ^ k * (q * q ^ d) = 1 := by
    rw [← pow_succ' q d, ← zpow_natCast q k, ← zpow_natCast q (d + 1),
      ← zpow_add₀ hq₀, ← zpow_add₀ hq₀,
      show 1 - (N : ℤ) + (k : ℤ) + ((d + 1 : ℕ) : ℤ) = 0 by omega, zpow_zero]
  rw [h1, one_mul] at hmul
  exact TauCeti.qPochhammer_ne_zero_iff.mp hqq d (by omega) hmul

private theorem qPochhammer_trunc_self_eq_zero {q : K} {N : ℕ} (hN : 0 < N) (hq₀ : q ≠ 0) :
    TauCeti.qPochhammer (q ^ (1 - (N : ℤ))) q N = 0 := by
  refine TauCeti.qPochhammer_eq_zero_iff.mpr ⟨N - 1, Nat.sub_lt hN zero_lt_one, ?_⟩
  rw [← zpow_natCast q (N - 1), ← zpow_add₀ hq₀,
    show 1 - (N : ℤ) + ((N - 1 : ℕ) : ℤ) = 0 by omega, zpow_zero]

private theorem one_sub_trunc_div_factor {b q : K} (hq₀ : q ≠ 0) (hb₀ : b ≠ 0) {N k : ℕ}
    (hk : k + 1 < N) :
    1 - q ^ (1 - (N : ℤ)) * b⁻¹ * q * q ^ k =
      -b⁻¹ * q ^ (2 - (N : ℤ) + (k : ℤ)) * (1 - b * q ^ (N - 2 - k)) := by
  have hexp1 : q ^ (1 - (N : ℤ)) * (q * q ^ k) = q ^ (2 - (N : ℤ) + (k : ℤ)) := by
    rw [← pow_succ' q k, ← zpow_natCast q (k + 1), ← zpow_add₀ hq₀]; congr 1; push_cast; ring
  have hexp2 : q ^ (2 - (N : ℤ) + (k : ℤ)) * q ^ (N - 2 - k) = 1 := by
    rw [← zpow_natCast q (N - 2 - k), ← zpow_add₀ hq₀,
      show 2 - (N : ℤ) + (k : ℤ) + ((N - 2 - k : ℕ) : ℤ) = 0 by omega, zpow_zero]
  have h1 : q ^ (1 - (N : ℤ)) * b⁻¹ * q * q ^ k = b⁻¹ * q ^ (2 - (N : ℤ) + (k : ℤ)) := by
    rw [show q ^ (1 - (N : ℤ)) * b⁻¹ * q * q ^ k = b⁻¹ * (q ^ (1 - (N : ℤ)) * (q * q ^ k))
      by ring, hexp1]
  have h2 : -b⁻¹ * q ^ (2 - (N : ℤ) + (k : ℤ)) * (b * q ^ (N - 2 - k)) = -1 := by
    rw [show -b⁻¹ * q ^ (2 - (N : ℤ) + (k : ℤ)) * (b * q ^ (N - 2 - k)) =
      -(b⁻¹ * b) * (q ^ (2 - (N : ℤ) + (k : ℤ)) * q ^ (N - 2 - k)) by ring,
      inv_mul_cancel₀ hb₀, hexp2, mul_one]
  rw [h1, mul_sub, mul_one, h2]; ring

/-- Nonvanishing of `(q ^ (1 - N) * b⁻¹ * q; q)_n` for all `n < N`, assuming only `q ≠ 0` and
`(b; q)_{N - 1} ≠ 0`. -/
theorem qPochhammer_trunc_div_ne_zero {b q : K} {N n : ℕ} (hq₀ : q ≠ 0)
    (hb : TauCeti.qPochhammer b q (N - 1) ≠ 0) (hn : n < N) :
    TauCeti.qPochhammer (q ^ (1 - (N : ℤ)) * b⁻¹ * q) q n ≠ 0 := by
  rcases eq_or_ne b 0 with rfl | hb₀
  · simp [TauCeti.qPochhammer_zero_left]
  · refine TauCeti.qPochhammer_ne_zero_iff.mpr fun k hk h1 ↦ ?_
    have hfac := one_sub_trunc_div_factor hq₀ hb₀ (by omega : k + 1 < N)
    rw [h1, sub_self] at hfac
    have hsub0 : 1 - b * q ^ (N - 2 - k) = 0 := (mul_eq_zero.mp hfac.symm).resolve_left
      (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hb₀)) (zpow_ne_zero _ hq₀))
    exact TauCeti.qPochhammer_ne_zero_iff.mp hb (N - 2 - k) (by omega)
      (sub_eq_zero.mp hsub0).symm

/-- From `q ≠ 0` and `(b * q⁻¹; q)_{N + 1} ≠ 0`, deduce `(b; q)_N ≠ 0`. -/
theorem qPochhammer_ne_zero_of_mul_inv_succ {b q : K} {N : ℕ} (hq₀ : q ≠ 0)
    (hb_ext : TauCeti.qPochhammer (b * q⁻¹) q (N + 1) ≠ 0) :
    TauCeti.qPochhammer b q N ≠ 0 := by
  rw [TauCeti.qPochhammer_succ_left, inv_mul_cancel_right₀ hq₀] at hb_ext
  exact right_ne_zero_of_mul hb_ext

/-- From `q ≠ 0` and `(b * q⁻¹; q)_{N + 1} ≠ 0`, deduce `(b; q)_{N - 1} ≠ 0`. -/
theorem qPochhammer_pred_ne_zero_of_mul_inv_succ {b q : K} {N : ℕ} (hq₀ : q ≠ 0)
    (hb_ext : TauCeti.qPochhammer (b * q⁻¹) q (N + 1) ≠ 0) :
    TauCeti.qPochhammer b q (N - 1) ≠ 0 :=
  qPochhammer_ne_zero_of_le (qPochhammer_ne_zero_of_mul_inv_succ hq₀ hb_ext) (Nat.sub_le N 1)

/-- From `(b * q⁻¹; q)_{N + 1} ≠ 0`, deduce `1 - b * q⁻¹ ≠ 0`. -/
theorem one_sub_mul_inv_ne_zero_of_mul_inv_succ {b q : K} {N : ℕ}
    (hb_ext : TauCeti.qPochhammer (b * q⁻¹) q (N + 1) ≠ 0) :
    1 - b * q⁻¹ ≠ 0 := by
  rw [TauCeti.qPochhammer_succ_left] at hb_ext
  exact left_ne_zero_of_mul hb_ext

/-- Length-`N` nonvanishing: from `q ≠ 0` and `(b * q⁻¹; q)_{N + 1} ≠ 0`, deduce
`(q ^ (1 - N) * b⁻¹ * q; q)_N ≠ 0`. -/
theorem qPochhammer_trunc_div_top_ne_zero {b q : K} {N : ℕ} (hq₀ : q ≠ 0)
    (hb_ext : TauCeti.qPochhammer (b * q⁻¹) q (N + 1) ≠ 0) :
    TauCeti.qPochhammer (q ^ (1 - (N : ℤ)) * b⁻¹ * q) q N ≠ 0 := by
  rcases eq_or_ne b 0 with rfl | hb₀
  · simp [TauCeti.qPochhammer_zero_left]
  · refine TauCeti.qPochhammer_ne_zero_iff.mpr fun k hk h1 ↦ ?_
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hk1 | hk1
    · exact TauCeti.qPochhammer_ne_zero_iff.mp
        (qPochhammer_trunc_div_ne_zero hq₀
          (qPochhammer_pred_ne_zero_of_mul_inv_succ hq₀ hb_ext) hk1)
        k (Nat.lt_succ_self k) h1
    · have hq1 : q ^ (1 - (N : ℤ)) * q ^ k = 1 := by
        rw [← zpow_natCast q k, ← zpow_add₀ hq₀, show 1 - (N : ℤ) + (k : ℤ) = 0 by omega,
          zpow_zero]
      have htop : b⁻¹ * q = 1 := by
        rw [show q ^ (1 - (N : ℤ)) * b⁻¹ * q * q ^ k = b⁻¹ * q * (q ^ (1 - (N : ℤ)) * q ^ k)
          by ring, hq1, mul_one] at h1
        exact h1
      have hbq1 : b * q⁻¹ = 1 := by
        rw [show b * q⁻¹ = b * q⁻¹ * (b⁻¹ * q) by rw [htop, mul_one],
          show b * q⁻¹ * (b⁻¹ * q) = (b * b⁻¹) * (q⁻¹ * q) by ring,
          mul_inv_cancel₀ hb₀, inv_mul_cancel₀ hq₀, mul_one]
      exact one_sub_mul_inv_ne_zero_of_mul_inv_succ hb_ext (by rw [hbq1, sub_self])

/-- Under the parameter transformation `b ↦ b⁻¹ * q ^ (2 - N)`, nonvanishing of `(b; q)_{N - 1}`
is preserved whenever `q ≠ 0` and `b ≠ 0`. -/
theorem qPochhammer_transformT_ne_zero {b q : K} {N : ℕ} (hq₀ : q ≠ 0) (hb₀ : b ≠ 0)
    (hb : TauCeti.qPochhammer b q (N - 1) ≠ 0) :
    TauCeti.qPochhammer (b⁻¹ * q ^ (2 - (N : ℤ))) q (N - 1) ≠ 0 := by
  cases N with
  | zero => simp
  | succ M =>
    rw [Nat.add_sub_cancel, show (2 - ((M + 1 : ℕ) : ℤ)) = 1 - (M : ℤ) by push_cast; ring,
      qPochhammer_inv_mul_zpow hq₀ hb₀ M]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero M (neg_ne_zero.mpr one_ne_zero))
        (zpow_ne_zero _ hb₀)) (zpow_ne_zero _ hq₀)) (by simpa using hb)

end QPochhammerIdentities

/-! ### 3. Explicit Weights, Normalizations, and $\mathcal{T}$-Invariance -/

section WeightNormAndSymmetry

variable {K : Type*} [Field K]

/-- Explicit discrete biorthogonality weight on the $N$-point $q$-grid:
$w_s = (b; q)_{N - 1}^{-1} \frac{(q^{1 - N}; q)_s}{(q; q)_s} (b q^{N - 1})^s$. -/
def pastroWeight (N : ℕ) (b q : K) (s : Fin N) : K :=
  (TauCeti.qPochhammer b q (N - 1))⁻¹ *
    (TauCeti.qPochhammer (q ^ (1 - (N : ℤ))) q s / TauCeti.qPochhammer q q s) *
    (b * q ^ ((N : ℤ) - 1)) ^ (s : ℕ)

/-- Unfolding identity for `pastroWeight`. -/
theorem pastroWeight_def (N : ℕ) (b q : K) (s : Fin N) :
    pastroWeight N b q s =
      (TauCeti.qPochhammer b q (N - 1))⁻¹ *
        (TauCeti.qPochhammer (q ^ (1 - (N : ℤ))) q s / TauCeti.qPochhammer q q s) *
        (b * q ^ ((N : ℤ) - 1)) ^ (s : ℕ) := rfl

/-- At grid index `0`, `pastroWeight` evaluates to `(b; q)_{N - 1}⁻¹`. -/
@[simp]
theorem pastroWeight_zero_index {N : ℕ} (hN : 0 < N) (b q : K) :
    pastroWeight N b q ⟨0, hN⟩ = (TauCeti.qPochhammer b q (N - 1))⁻¹ := by
  simp [pastroWeight_def]

/-- Every discrete weight `pastroWeight N b q s` is nonzero when `q ≠ 0`, `(q; q)_N ≠ 0`,
`b ≠ 0`, and `(b; q)_{N - 1} ≠ 0`. -/
theorem pastroWeight_ne_zero {N : ℕ} {b q : K} (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hb₀ : b ≠ 0)
    (hb : TauCeti.qPochhammer b q (N - 1) ≠ 0) (s : Fin N) :
    pastroWeight N b q s ≠ 0 := by
  rw [pastroWeight_def]
  exact mul_ne_zero
    (mul_ne_zero (inv_ne_zero hb)
      (div_ne_zero (qPochhammer_trunc_ne_zero hq₀ hqq s.isLt)
        (qPochhammer_ne_zero_of_le hqq s.isLt.le)))
    (pow_ne_zero _ (mul_ne_zero hb₀ (zpow_ne_zero _ hq₀)))

/-- Explicit biorthogonality normalization constant
$h_n = \frac{(a; q)_n (q; q)_n}{(a b^{-1} q; q)_n (b; q)_n}$. -/
def pastroNorm (a b q : K) (n : ℕ) : K :=
  (TauCeti.qPochhammer a q n * TauCeti.qPochhammer q q n) /
    (TauCeti.qPochhammer (a * b⁻¹ * q) q n * TauCeti.qPochhammer b q n)

/-- Unfolding identity for `pastroNorm`. -/
theorem pastroNorm_def (a b q : K) (n : ℕ) :
    pastroNorm a b q n =
      (TauCeti.qPochhammer a q n * TauCeti.qPochhammer q q n) /
        (TauCeti.qPochhammer (a * b⁻¹ * q) q n * TauCeti.qPochhammer b q n) := rfl

/-- At degree `0`, `pastroNorm` equals `1`. -/
@[simp, grind =]
theorem pastroNorm_zero (a b q : K) : pastroNorm a b q 0 = 1 := by simp [pastroNorm_def]

/-- Multiplicative step identity for `pastroNorm`. -/
theorem pastroNorm_succ (a b q : K) (n : ℕ) :
    pastroNorm a b q (n + 1) =
      pastroNorm a b q n *
        (((1 - a * q ^ n) * (1 - q ^ (n + 1))) /
          ((1 - a * b⁻¹ * q ^ (n + 1)) * (1 - b * q ^ n))) := by
  rw [pastroNorm_def, pastroNorm_def, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
    TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ← pow_succ' q n,
    show a * b⁻¹ * q * q ^ n = a * b⁻¹ * q ^ (n + 1) by rw [pow_succ', mul_assoc],
    mul_mul_mul_comm, mul_mul_mul_comm (TauCeti.qPochhammer (a * b⁻¹ * q) q n), mul_div_mul_comm]

/-- Under truncation $a = q^{1 - N}$ (`0 < N`, `q ≠ 0`), the $N$-th normalization constant
vanishes: `pastroNorm (q ^ (1 - N)) b q N = 0`. -/
theorem pastroNorm_trunc_eq_zero {b q : K} {N : ℕ} (hN : 0 < N) (hq : q ≠ 0) :
    pastroNorm (q ^ (1 - (N : ℤ))) b q N = 0 := by
  rw [pastroNorm_def, qPochhammer_trunc_self_eq_zero hN hq, zero_mul, zero_div]

/-- Under truncation $a = q^{1 - N}$, `pastroNorm (q ^ (1 - N)) b q n ≠ 0` for every `n < N`
provided `q ≠ 0`, `(q; q)_N ≠ 0`, and `(b; q)_{N - 1} ≠ 0`. -/
theorem pastroNorm_trunc_ne_zero {b q : K} {N n : ℕ} (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hb : TauCeti.qPochhammer b q (N - 1) ≠ 0)
    (hn : n < N) :
    pastroNorm (q ^ (1 - (N : ℤ))) b q n ≠ 0 := by
  rw [pastroNorm_def]
  exact div_ne_zero
    (mul_ne_zero (qPochhammer_trunc_ne_zero hq₀ hqq hn) (qPochhammer_ne_zero_of_le hqq hn.le))
    (mul_ne_zero (qPochhammer_trunc_div_ne_zero hq₀ hb hn)
      (qPochhammer_ne_zero_of_le hb (by omega)))

/-- The combined parameter-and-grid transformation
$\mathcal{T} : (b, s) \mapsto (b^{-1} q^{2 - N}, N - 1 - s)$ acting on $b$-dependent grid
functions `w : K → Fin N → K`. -/
def paramTransformT {N : ℕ} (q : K) (w : K → Fin N → K) (b : K) (s : Fin N) : K :=
  w (b⁻¹ * q ^ (2 - (N : ℤ))) (gridRev s)

/-- Unfolding identity for `paramTransformT`. -/
theorem paramTransformT_def {N : ℕ} (q : K) (w : K → Fin N → K) (b : K) (s : Fin N) :
    paramTransformT q w b s = w (b⁻¹ * q ^ (2 - (N : ℤ))) (gridRev s) := rfl

/-- Evaluation formula for `paramTransformT`. -/
@[simp, grind =]
theorem paramTransformT_apply {N : ℕ} (q : K) (w : K → Fin N → K) (b : K) (s : Fin N) :
    paramTransformT q w b s = w (b⁻¹ * q ^ (2 - (N : ℤ))) (gridRev s) := rfl

/-- Applying `paramTransformT q` twice is the identity when `q ≠ 0`. -/
theorem paramTransformT_paramTransformT {N : ℕ} {q : K} (hq : q ≠ 0) (w : K → Fin N → K)
    (b : K) (s : Fin N) :
    paramTransformT q (paramTransformT q w) b s = w b s := by
  simp only [paramTransformT_apply, gridRev_gridRev, mul_inv, inv_inv, ← zpow_neg]
  rw [mul_assoc, ← zpow_add₀ hq, neg_add_cancel, zpow_zero, mul_one]

private lemma qPochhammer_neg_nat_mul_self {q : K} (hq : q ≠ 0) {M s : ℕ} (hs : s ≤ M) :
    TauCeti.qPochhammer (q ^ (-(M : ℤ))) q s * TauCeti.qPochhammer q q (M - s) =
      (-1 : K) ^ s * q ^ (((s.choose 2 : ℕ) : ℤ) - (s : ℤ) * M) *
        TauCeti.qPochhammer q q M := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsplit : M - s = (M - (s + 1)) + 1 := by omega
    have hqq_step : TauCeti.qPochhammer q q (M - s) =
        TauCeti.qPochhammer q q (M - (s + 1)) * (1 - q ^ (M - s)) := by
      conv_lhs => rw [hsplit]
      rw [TauCeti.qPochhammer_succ, ← pow_succ' q (M - (s + 1)), ← hsplit]
    have hfac : 1 - q ^ (-(M : ℤ)) * q ^ s =
        (-q ^ ((s : ℤ) - (M : ℤ))) * (1 - q ^ (M - s)) := by
      rw [← zpow_natCast q s, ← zpow_add₀ hq, neg_add_eq_sub, mul_sub, mul_one, neg_mul,
        ← zpow_natCast q (M - s), ← zpow_add₀ hq,
        show (s : ℤ) - (M : ℤ) + ((M - s : ℕ) : ℤ) = 0 by omega, zpow_zero]
      ring
    have hqpow : q ^ ((s : ℤ) - (M : ℤ)) * q ^ (((s.choose 2 : ℕ) : ℤ) - (s : ℤ) * M) =
        q ^ ((((s + 1).choose 2 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) * M) := by
      rw [← zpow_add₀ hq, Nat.choose_succ_succ, Nat.choose_one_right]; congr 1; push_cast; ring
    rw [TauCeti.qPochhammer_succ, hfac]
    calc
      _ = (-q ^ ((s : ℤ) - (M : ℤ))) *
            (TauCeti.qPochhammer (q ^ (-(M : ℤ))) q s * TauCeti.qPochhammer q q (M - s)) := by
          rw [hqq_step]; ring
      _ = ((-1 : K) ^ s * -1) *
            (q ^ ((s : ℤ) - (M : ℤ)) * q ^ (((s.choose 2 : ℕ) : ℤ) - (s : ℤ) * M)) *
            TauCeti.qPochhammer q q M := by rw [ih (Nat.le_of_succ_le hs)]; ring
      _ = _ := by rw [hqpow, ← pow_succ]

private lemma pastroWeight_eq_symm {N : ℕ} {q : K} (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (b : K) (s : Fin N) :
    pastroWeight N b q s =
      (TauCeti.qPochhammer b q (N - 1))⁻¹ *
        (TauCeti.qPochhammer q q (N - 1) /
          (TauCeti.qPochhammer q q s * TauCeti.qPochhammer q q (N - 1 - s))) *
        ((-1 : K) ^ (s : ℕ) * b ^ (s : ℕ) * q ^ ((s : ℕ).choose 2)) := by
  set M : ℕ := N - 1
  have hN : 0 < N := s.pos
  have h1N : 1 - (N : ℤ) = -(M : ℤ) := by omega
  have hN1 : (N : ℤ) - 1 = (M : ℤ) := by omega
  have hqq_rem : TauCeti.qPochhammer q q (M - s) ≠ 0 := qPochhammer_ne_zero_of_le hqq (by omega)
  have hnum : TauCeti.qPochhammer (q ^ (-(M : ℤ))) q s =
      ((-1 : K) ^ (s : ℕ) * q ^ ((((s : ℕ).choose 2 : ℕ) : ℤ) - (s : ℕ) * M) *
        TauCeti.qPochhammer q q M) / TauCeti.qPochhammer q q (M - s) :=
    eq_div_of_mul_eq hqq_rem (qPochhammer_neg_nat_mul_self hq₀ (by omega))
  have hqcancel : q ^ ((((s : ℕ).choose 2 : ℕ) : ℤ) - (s : ℕ) * M) * (q ^ (M : ℤ)) ^ (s : ℕ) =
      q ^ ((s : ℕ).choose 2) := by
    rw [← zpow_natCast (q ^ (M : ℤ)) s, ← zpow_mul, ← zpow_add₀ hq₀, ← zpow_natCast q]
    congr 1; ring
  have hnum' : (-1 : K) ^ (s : ℕ) * q ^ ((((s : ℕ).choose 2 : ℕ) : ℤ) - (s : ℕ) * M) *
      TauCeti.qPochhammer q q M * (b ^ (s : ℕ) * (q ^ (M : ℤ)) ^ (s : ℕ)) =
      TauCeti.qPochhammer q q M * ((-1 : K) ^ (s : ℕ) * b ^ (s : ℕ) * q ^ ((s : ℕ).choose 2)) := by
    calc
      _ = TauCeti.qPochhammer q q M * ((-1 : K) ^ (s : ℕ) * b ^ (s : ℕ)) *
            (q ^ ((((s : ℕ).choose 2 : ℕ) : ℤ) - (s : ℕ) * M) * (q ^ (M : ℤ)) ^ (s : ℕ)) := by ring
      _ = _ := by rw [hqcancel]; ring
  rw [pastroWeight_def, h1N, hN1, hnum, div_div, mul_comm (TauCeti.qPochhammer q q (M - s)),
    mul_pow, mul_assoc, div_mul_eq_mul_div, hnum', ← div_mul_eq_mul_div, ← mul_assoc]

/-- Invariance of the discrete Pastro weight under the transformation
$\mathcal{T} : (b, s) \mapsto (b^{-1} q^{2 - N}, N - 1 - s)$ whenever `q ≠ 0`, `(q; q)_N ≠ 0`,
and `b ≠ 0`. -/
theorem pastroWeight_transformT {N : ℕ} {b q : K} (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hb₀ : b ≠ 0) (s : Fin N) :
    paramTransformT q (pastroWeight N · q) b s = pastroWeight N b q s := by
  set M : ℕ := N - 1
  set r : ℕ := M - (s : ℕ)
  have hM : M = r + (s : ℕ) := by omega
  have hneg_inv : ((-1 : K) ^ M)⁻¹ = (-1 : K) ^ M := by rw [← inv_pow, inv_neg, inv_one]
  have hsign : (-1 : K) ^ M * (-1 : K) ^ r = (-1 : K) ^ (s : ℕ) := by
    rw [hM, pow_add, mul_right_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have hbpow : b ^ (M : ℤ) * (b⁻¹) ^ r = b ^ (s : ℕ) := by
    rw [inv_pow, ← zpow_natCast b r, ← zpow_neg, ← zpow_add₀ hb₀, ← zpow_natCast b (s : ℕ)]
    congr 1; omega
  have hqexp : ((M.choose 2 : ℕ) : ℤ) + (1 - (M : ℤ)) * (r : ℤ) + ((r.choose 2 : ℕ) : ℤ) =
      (((s : ℕ).choose 2 : ℕ) : ℤ) := by
    have h1 := two_mul_choose_two_int M
    have h2 := two_mul_choose_two_int r
    have h3 := two_mul_choose_two_int (s : ℕ)
    have hM' : (M : ℤ) = (r : ℤ) + (s : ℕ) := by exact_mod_cast hM
    nlinarith
  have hqpow : q ^ ((M.choose 2 : ℕ) : ℤ) * (q ^ (1 - (M : ℤ))) ^ r * q ^ (r.choose 2) =
      q ^ ((s : ℕ).choose 2) := by
    rw [← zpow_natCast (q ^ (1 - (M : ℤ))) r, ← zpow_mul, ← zpow_natCast q (r.choose 2),
      ← zpow_add₀ hq₀, ← zpow_add₀ hq₀, hqexp, zpow_natCast]
  rw [paramTransformT_apply, pastroWeight_eq_symm hq₀ hqq, pastroWeight_eq_symm hq₀ hqq]
  change (TauCeti.qPochhammer (b⁻¹ * q ^ (2 - (N : ℤ))) q M)⁻¹ *
      (TauCeti.qPochhammer q q M /
        (TauCeti.qPochhammer q q r * TauCeti.qPochhammer q q (M - r))) *
      ((-1 : K) ^ r * (b⁻¹ * q ^ (2 - (N : ℤ))) ^ r * q ^ (r.choose 2)) = _
  rw [show 2 - (N : ℤ) = 1 - (M : ℤ) by omega, show M - r = (s : ℕ) by omega,
    qPochhammer_inv_mul_zpow hq₀ hb₀ M, mul_inv, mul_inv, mul_inv, hneg_inv, ← zpow_neg, neg_neg,
    ← zpow_neg, neg_neg, mul_pow, mul_comm (TauCeti.qPochhammer q q r)]
  calc
    _ = (TauCeti.qPochhammer b q M)⁻¹ *
          (TauCeti.qPochhammer q q M / (TauCeti.qPochhammer q q s * TauCeti.qPochhammer q q r)) *
          (((-1 : K) ^ M * (-1 : K) ^ r) * (b ^ (M : ℤ) * (b⁻¹) ^ r) *
            (q ^ ((M.choose 2 : ℕ) : ℤ) * (q ^ (1 - (M : ℤ))) ^ r * q ^ (r.choose 2))) := by ring
    _ = _ := by rw [hsign, hbpow, hqpow]

end WeightNormAndSymmetry

/-! ### 4. Explicit Baxter Recurrence Coefficients and Closed-Form Norm -/

section BaxterCoefficients

variable {K : Type*} [Field K]

/-- Explicit Baxter recurrence coefficient
$\alpha_n = -(a^{-1} b q)^{n + 1} \frac{(a b^{-1}; q)_{n + 1}}{(b; q)_{n + 1}}$. -/
def pastroBaxterAlpha (a b q : K) (n : ℕ) : K :=
  -((a⁻¹ * b * q) ^ (n + 1)) *
    (TauCeti.qPochhammer (a * b⁻¹) q (n + 1) / TauCeti.qPochhammer b q (n + 1))

/-- Unfolding identity for `pastroBaxterAlpha`. -/
theorem pastroBaxterAlpha_def (a b q : K) (n : ℕ) :
    pastroBaxterAlpha a b q n =
      -((a⁻¹ * b * q) ^ (n + 1)) *
        (TauCeti.qPochhammer (a * b⁻¹) q (n + 1) / TauCeti.qPochhammer b q (n + 1)) := rfl

/-- Initial Baxter coefficient `pastroBaxterAlpha a b q 0 = q * (1 - a⁻¹ * b) / (1 - b)` when
`a ≠ 0` and `b ≠ 0`. -/
theorem pastroBaxterAlpha_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (q : K) :
    pastroBaxterAlpha a b q 0 = q * (1 - a⁻¹ * b) / (1 - b) := by
  rw [pastroBaxterAlpha_def]
  simp only [zero_add, pow_one, TauCeti.qPochhammer_one, ← mul_div_assoc]
  congr 1; field_simp [ha, hb]; ring

/-- Nonvanishing of `pastroBaxterAlpha a b q n`. -/
theorem pastroBaxterAlpha_ne_zero {a b q : K} {n : ℕ} (ha : a ≠ 0) (hb₀ : b ≠ 0) (hq : q ≠ 0)
    (hab : TauCeti.qPochhammer (a * b⁻¹) q (n + 1) ≠ 0)
    (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0) :
    pastroBaxterAlpha a b q n ≠ 0 := by
  rw [pastroBaxterAlpha_def]
  exact mul_ne_zero
    (neg_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (inv_ne_zero ha) hb₀) hq)))
    (div_ne_zero hab hb)

/-- Degree-`1` Pastro polynomial expressed via `pastroBaxterAlpha a b q 0`. -/
theorem pastroPoly_one_eq_X_sub_pastroBaxterAlpha_zero {a b q : K} (ha : a ≠ 0) (hb₀ : b ≠ 0)
    (hq₀ : q ≠ 0) (hq₁ : q ≠ 1) (hb₁ : b ≠ 1) (hab : a⁻¹ * b ≠ 1) :
    pastroPoly a b q 1 = Polynomial.X - Polynomial.C (pastroBaxterAlpha a b q 0) := by
  rw [pastroBaxterAlpha_zero ha hb₀ q, pastroPoly_one hq₀ hq₁ hb₁ hab]

/-- Explicit Baxter recurrence coefficient
$\beta_n = -(a^{-1} b)^{-(n + 1)} \frac{(b q^{-1}; q)_{n + 1}}{(a b^{-1} q; q)_{n + 1}}$. -/
def pastroBaxterBeta (a b q : K) (n : ℕ) : K :=
  -((a⁻¹ * b) ^ (-((n + 1 : ℕ) : ℤ))) *
    (TauCeti.qPochhammer (b * q⁻¹) q (n + 1) / TauCeti.qPochhammer (a * b⁻¹ * q) q (n + 1))

/-- Unfolding identity for `pastroBaxterBeta`. -/
theorem pastroBaxterBeta_def (a b q : K) (n : ℕ) :
    pastroBaxterBeta a b q n =
      -((a⁻¹ * b) ^ (-((n + 1 : ℕ) : ℤ))) *
        (TauCeti.qPochhammer (b * q⁻¹) q (n + 1) /
          TauCeti.qPochhammer (a * b⁻¹ * q) q (n + 1)) := rfl

/-- Nonvanishing of `pastroBaxterBeta a b q n`. -/
theorem pastroBaxterBeta_ne_zero {a b q : K} {n : ℕ} (ha : a ≠ 0) (hb₀ : b ≠ 0)
    (hbq : TauCeti.qPochhammer (b * q⁻¹) q (n + 1) ≠ 0)
    (hab : TauCeti.qPochhammer (a * b⁻¹ * q) q (n + 1) ≠ 0) :
    pastroBaxterBeta a b q n ≠ 0 := by
  rw [pastroBaxterBeta_def]
  exact mul_ne_zero
    (neg_ne_zero.mpr (zpow_ne_zero _ (mul_ne_zero (inv_ne_zero ha) hb₀)))
    (div_ne_zero hbq hab)

/-- The Baxter partner polynomial sequence $Q_n$ reconstructed from `pastroPoly` and
`pastroBaxterAlpha`. -/
def pastroPartnerQ (a b q : K) (n : ℕ) : Polynomial K :=
  baxterPartnerFromRecurrence (pastroPoly a b q) (pastroBaxterAlpha a b q) n

/-- Unfolding identity for `pastroPartnerQ`. -/
theorem pastroPartnerQ_def (a b q : K) (n : ℕ) :
    pastroPartnerQ a b q n =
      baxterPartnerFromRecurrence (pastroPoly a b q) (pastroBaxterAlpha a b q) n := rfl

/-- Initial partner polynomial `pastroPartnerQ a b q 0 = 1`. -/
theorem pastroPartnerQ_zero {a b q : K} (ha : a ≠ 0) (hb₀ : b ≠ 0) (hq₀ : q ≠ 0)
    (hq₁ : q ≠ 1) (hb₁ : b ≠ 1) (hab : a⁻¹ * b ≠ 1) :
    pastroPartnerQ a b q 0 = 1 := by
  refine baxterPartnerFromRecurrence_zero (pastroPoly_zero a b q)
    (pastroPoly_one_eq_X_sub_pastroBaxterAlpha_zero ha hb₀ hq₀ hq₁ hb₁ hab) ?_
  rw [pastroBaxterAlpha_zero ha hb₀ q]
  exact div_ne_zero (mul_ne_zero hq₀ (sub_ne_zero.mpr hab.symm)) (sub_ne_zero.mpr hb₁.symm)

/-- Single-factor Baxter norm identity:
$1 - \alpha_k \beta_k = \frac{(1 - a q^k)(1 - q^{k + 1})}{(1 - a b^{-1} q^{k + 1})(1 - b q^k)}$. -/
theorem one_sub_pastroBaxterAlpha_mul_beta {a b q : K} (ha : a ≠ 0) (hb₀ : b ≠ 0) (hq : q ≠ 0)
    {k : ℕ} (hb : TauCeti.qPochhammer b q (k + 1) ≠ 0)
    (hab : TauCeti.qPochhammer (a * b⁻¹ * q) q (k + 1) ≠ 0) :
    1 - pastroBaxterAlpha a b q k * pastroBaxterBeta a b q k =
      ((1 - a * q ^ k) * (1 - q ^ (k + 1))) /
        ((1 - a * b⁻¹ * q ^ (k + 1)) * (1 - b * q ^ k)) := by
  have hmul : a * b⁻¹ * q * q ^ k = a * b⁻¹ * q ^ (k + 1) := by rw [pow_succ', mul_assoc]
  have hab_k : TauCeti.qPochhammer (a * b⁻¹ * q) q k ≠ 0 :=
    qPochhammer_ne_zero_of_le hab (Nat.le_succ k)
  have hb_k : TauCeti.qPochhammer b q k ≠ 0 := qPochhammer_ne_zero_of_le hb (Nat.le_succ k)
  have h1ab : 1 - a * b⁻¹ * q ^ (k + 1) ≠ 0 := by
    rw [TauCeti.qPochhammer_succ, hmul] at hab; exact right_ne_zero_of_mul hab
  have h1b : 1 - b * q ^ k ≠ 0 := by
    rw [TauCeti.qPochhammer_succ] at hb; exact right_ne_zero_of_mul hb
  have hrat1 : TauCeti.qPochhammer (a * b⁻¹) q (k + 1) /
      TauCeti.qPochhammer (a * b⁻¹ * q) q (k + 1) =
      (1 - a * b⁻¹) / (1 - a * b⁻¹ * q ^ (k + 1)) := by
    rw [TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ, hmul, mul_comm (1 - a * b⁻¹),
      mul_div_mul_left _ _ hab_k]
  have hrat2 : TauCeti.qPochhammer (b * q⁻¹) q (k + 1) / TauCeti.qPochhammer b q (k + 1) =
      (1 - b * q⁻¹) / (1 - b * q ^ k) := by
    rw [TauCeti.qPochhammer_succ_left, inv_mul_cancel_right₀ hq, TauCeti.qPochhammer_succ,
      mul_comm (1 - b * q⁻¹), mul_div_mul_left _ _ hb_k]
  have hpre : (-((a⁻¹ * b * q) ^ (k + 1))) * (-((a⁻¹ * b) ^ (-((k + 1 : ℕ) : ℤ)))) =
      q ^ (k + 1) := by
    rw [neg_mul_neg, mul_pow, zpow_neg, zpow_natCast, mul_right_comm,
      mul_inv_cancel₀ (pow_ne_zero _ (mul_ne_zero (inv_ne_zero ha) hb₀)), one_mul]
  have hprod : pastroBaxterAlpha a b q k * pastroBaxterBeta a b q k =
      q ^ (k + 1) * (((1 - a * b⁻¹) * (1 - b * q⁻¹)) /
        ((1 - a * b⁻¹ * q ^ (k + 1)) * (1 - b * q ^ k))) := by
    rw [pastroBaxterAlpha_def, pastroBaxterBeta_def]
    calc
      _ = (-((a⁻¹ * b * q) ^ (k + 1)) * -((a⁻¹ * b) ^ (-((k + 1 : ℕ) : ℤ)))) *
            ((TauCeti.qPochhammer (a * b⁻¹) q (k + 1) /
              TauCeti.qPochhammer (a * b⁻¹ * q) q (k + 1)) *
            (TauCeti.qPochhammer (b * q⁻¹) q (k + 1) / TauCeti.qPochhammer b q (k + 1))) := by
          ring
      _ = _ := by rw [hpre, hrat1, hrat2, div_mul_div_comm]
  rw [hprod, eq_div_iff (mul_ne_zero h1ab h1b), sub_mul, one_mul, mul_assoc (q ^ (k + 1)),
    div_mul_cancel₀ _ (mul_ne_zero h1ab h1b), pow_succ']
  field_simp [hb₀, hq]; ring

/-- The Baxter normalization product `baxterNorm (pastroBaxterAlpha a b q) (pastroBaxterBeta a b q)`
at degree `n` equals the explicit $q$-Pochhammer normalization `pastroNorm a b q n`. -/
theorem baxterNorm_pastro_eq_pastroNorm {a b q : K} (ha : a ≠ 0) (hb₀ : b ≠ 0) (hq : q ≠ 0)
    {n : ℕ} (hb : TauCeti.qPochhammer b q n ≠ 0)
    (hab : TauCeti.qPochhammer (a * b⁻¹ * q) q n ≠ 0) :
    baxterNorm (pastroBaxterAlpha a b q) (pastroBaxterBeta a b q) n = pastroNorm a b q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [baxterNorm_succ, pastroNorm_succ,
      ih (qPochhammer_ne_zero_of_le hb (Nat.le_succ n))
        (qPochhammer_ne_zero_of_le hab (Nat.le_succ n)),
      one_sub_pastroBaxterAlpha_mul_beta ha hb₀ hq hb hab]

end BaxterCoefficients

/-! ### 5. Explicit Laurent Partners $R_n(x)$ and ${}_2\phi_1$ Bridge -/

section LaurentPartners

variable {K : Type*} [Field K]

/-- Constant-term prefactor
$\frac{(q^{-n}; q)_n (b q^{-1}; q)_n}{(a^{-1} b q^{-n}; q)_n (q; q)_n}$
of the explicit Laurent partner $R_n(x)$. -/
def pastroPartnerPrefactor (a b q : K) (n : ℕ) : K :=
  (TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n * TauCeti.qPochhammer (b * q⁻¹) q n) /
    (TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q n * TauCeti.qPochhammer q q n)

/-- Unfolding identity for `pastroPartnerPrefactor`. -/
theorem pastroPartnerPrefactor_def (a b q : K) (n : ℕ) :
    pastroPartnerPrefactor a b q n =
      (TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n * TauCeti.qPochhammer (b * q⁻¹) q n) /
        (TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q n * TauCeti.qPochhammer q q n) := rfl

/-- At degree `0`, `pastroPartnerPrefactor` equals `1`. -/
@[simp, grind =]
theorem pastroPartnerPrefactor_zero (a b q : K) : pastroPartnerPrefactor a b q 0 = 1 := by
  simp [pastroPartnerPrefactor_def]

/-- The coefficient of $x^{-k}$ in the explicit Laurent partner polynomial $R_n(x; a, b; q)$. -/
def pastroPartnerCoeff (a b q : K) (n k : ℕ) : K :=
  pastroPartnerPrefactor a b q n *
    ((TauCeti.qPochhammer (q ^ (-(n : ℤ))) q k * TauCeti.qPochhammer (a * b⁻¹ * q) q k) /
      (TauCeti.qPochhammer (b⁻¹ * q ^ (2 - (n : ℤ))) q k * TauCeti.qPochhammer q q k)) *
    (q ^ 2 * a⁻¹) ^ k

/-- Unfolding identity for `pastroPartnerCoeff`. -/
theorem pastroPartnerCoeff_def (a b q : K) (n k : ℕ) :
    pastroPartnerCoeff a b q n k =
      pastroPartnerPrefactor a b q n *
        ((TauCeti.qPochhammer (q ^ (-(n : ℤ))) q k * TauCeti.qPochhammer (a * b⁻¹ * q) q k) /
          (TauCeti.qPochhammer (b⁻¹ * q ^ (2 - (n : ℤ))) q k * TauCeti.qPochhammer q q k)) *
        (q ^ 2 * a⁻¹) ^ k := rfl

/-- At `k = 0`, `pastroPartnerCoeff a b q n 0` equals `pastroPartnerPrefactor a b q n`. -/
@[simp, grind =]
theorem pastroPartnerCoeff_zero_right (a b q : K) (n : ℕ) :
    pastroPartnerCoeff a b q n 0 = pastroPartnerPrefactor a b q n := by
  simp [pastroPartnerCoeff_def]

/-- The top negative-degree coefficient `pastroPartnerCoeff a b q n n` equals `1`, reflecting
monicity of $Q_n(x) = R_n(x^{-1})$. -/
theorem pastroPartnerCoeff_self {a b q : K} {n : ℕ} (ha : a ≠ 0) (hb₀ : b ≠ 0) (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q n ≠ 0) (hab : TauCeti.qPochhammer (a * b⁻¹ * q) q n ≠ 0)
    (hbq : TauCeti.qPochhammer (b * q⁻¹) q n ≠ 0) :
    pastroPartnerCoeff a b q n n = 1 := by
  have hqi : q⁻¹ * q ^ (1 - (n : ℤ)) = q ^ (-(n : ℤ)) := by
    rw [← zpow_neg_one q, ← zpow_add₀ hq₀]; congr 1; ring
  have hqp : q * q ^ (1 - (n : ℤ)) = q ^ (2 - (n : ℤ)) := by
    rw [← zpow_one_add₀ hq₀]; congr 1; ring
  have hq_rev := qPochhammer_inv_mul_zpow hq₀ hq₀ n
  rw [hqi] at hq_rev
  have hb_rev := qPochhammer_inv_mul_zpow hq₀ (mul_ne_zero hb₀ (inv_ne_zero hq₀)) n
  rw [show (b * q⁻¹)⁻¹ * q ^ (1 - (n : ℤ)) = b⁻¹ * q ^ (2 - (n : ℤ)) by
    rw [mul_inv, inv_inv, mul_assoc, hqp]] at hb_rev
  have hab_rev :=
    qPochhammer_inv_mul_zpow hq₀ (mul_ne_zero (mul_ne_zero ha (inv_ne_zero hb₀)) hq₀) n
  rw [show (a * b⁻¹ * q)⁻¹ * q ^ (1 - (n : ℤ)) = a⁻¹ * b * q ^ (-(n : ℤ)) by
    rw [mul_inv, mul_inv, inv_inv, mul_assoc, hqi]] at hab_rev
  have hzn : (a * b⁻¹ * q) ^ (-(n : ℤ)) = (a ^ n)⁻¹ * b ^ n * (q ^ n)⁻¹ := by
    rw [zpow_neg, zpow_natCast, mul_pow, mul_pow, inv_pow, mul_inv, mul_inv, inv_inv]
  have hzb : (b * q⁻¹) ^ (-(n : ℤ)) = (b ^ n)⁻¹ * q ^ n := by
    rw [zpow_neg, zpow_natCast, mul_pow, inv_pow, mul_inv, inv_inv]
  rw [pastroPartnerCoeff_def, pastroPartnerPrefactor_def, hq_rev, hb_rev, hab_rev, hzn, hzb,
    zpow_neg, zpow_natCast, mul_pow, inv_pow, ← pow_mul, show 2 * n = n + n by omega, pow_add]
  generalize TauCeti.qPochhammer q q n = Pq at hqq ⊢
  generalize TauCeti.qPochhammer (a * b⁻¹ * q) q n = Pab at hab ⊢
  generalize TauCeti.qPochhammer (b * q⁻¹) q n = Pbq at hbq ⊢
  have h1 : (-1 : K) ^ n ≠ 0 := pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)
  have hq2 : q ^ (-((n.choose 2 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hq₀
  field_simp [h1, hq2, hqq, hab, hbq, pow_ne_zero n ha, pow_ne_zero n hb₀, pow_ne_zero n hq₀]

/-- The explicit biorthogonal partner Laurent polynomial
$R_n(x; a, b; q) = \sum_{k = 0}^n c_{n, k} x^{-k}$. -/
def pastroPartnerLaurent (a b q : K) (n : ℕ) : LaurentPolynomial K :=
  ∑ k ∈ Finset.range (n + 1),
    LaurentPolynomial.C (pastroPartnerCoeff a b q n k) * LaurentPolynomial.T (-(k : ℤ))

/-- Unfolding identity for `pastroPartnerLaurent`. -/
theorem pastroPartnerLaurent_def (a b q : K) (n : ℕ) :
    pastroPartnerLaurent a b q n =
      ∑ k ∈ Finset.range (n + 1),
        LaurentPolynomial.C (pastroPartnerCoeff a b q n k) * LaurentPolynomial.T (-(k : ℤ)) := rfl

/-- At degree `0`, `pastroPartnerLaurent a b q 0 = 1`. -/
@[simp, grind =]
theorem pastroPartnerLaurent_zero (a b q : K) : pastroPartnerLaurent a b q 0 = 1 := by
  simp [pastroPartnerLaurent_def]

private lemma evalLaurent_sum {ι : Type*} (s : Finset ι) (x : K) (f : ι → LaurentPolynomial K) :
    evalLaurent x (∑ i ∈ s, f i) = ∑ i ∈ s, evalLaurent x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, evalLaurent_add, ih]

/-- Pointwise evaluation formula for `pastroPartnerLaurent a b q n` at `x : K`. -/
theorem evalLaurent_pastroPartnerLaurent (a b q : K) (n : ℕ) (x : K) :
    evalLaurent x (pastroPartnerLaurent a b q n) =
      ∑ k ∈ Finset.range (n + 1), pastroPartnerCoeff a b q n k * (x ^ k)⁻¹ := by
  rw [pastroPartnerLaurent_def, evalLaurent_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [evalLaurent_C_mul_T, zpow_neg, zpow_natCast]

end LaurentPartners

/-- Basic hypergeometric ${}_2\phi_1$ evaluation bridge for the explicit Laurent partner
`pastroPartnerLaurent a b q n` over a normed field `𝕜` at nonzero `x` under non-degenerate
parameters. -/
theorem evalLaurent_pastroPartnerLaurent_eq_phi21 {𝕜 : Type*} [NormedField 𝕜]
    {a b q : 𝕜} (ha : a ≠ 0) (hb₀ : b ≠ 0) (hq : q ≠ 0) {n : ℕ}
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q n ≠ 0)
    (hqq : TauCeti.qPochhammer q q n ≠ 0)
    (hdenR : TauCeti.qPochhammer (b⁻¹ * q ^ (2 - (n : ℤ))) q n ≠ 0) {x : 𝕜} (hx : x ≠ 0) :
    evalLaurent x (pastroPartnerLaurent a b q n) =
      ((TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n * TauCeti.qPochhammer (b * q⁻¹) q n) /
        (TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q n * TauCeti.qPochhammer q q n)) *
        QCalculus.phi21 (q ^ (-(n : ℤ))) (a * b⁻¹ * q) (b⁻¹ * q ^ (2 - (n : ℤ))) q
          (q ^ 2 / (a * x)) := by
  have hz_div : a⁻¹ * b * (q ^ n)⁻¹ = (b * (q ^ n)⁻¹) / a := by
    rw [inv_eq_one_div]; field_simp [ha]
  have hb_div : b⁻¹ * q ^ (2 - (n : ℤ)) = q ^ (2 - (n : ℤ)) / b := by
    rw [inv_eq_one_div]; field_simp [hb₀]
  have hz' : TauCeti.qPochhammer ((b * (q ^ n)⁻¹) / a) q n ≠ 0 := by
    rwa [zpow_neg, zpow_natCast, hz_div] at hz
  rw [evalLaurent_pastroPartnerLaurent, zpow_neg (q : 𝕜) (n : ℤ), zpow_natCast,
    QCalculus.phi21_inv_pow_eq_sum_range hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hqk : TauCeti.qPochhammer q q k ≠ 0 := qPochhammer_ne_zero_of_le hqq hkn
  have hdenRk : TauCeti.qPochhammer (q ^ (2 - (n : ℤ)) / b) q k ≠ 0 :=
    hb_div ▸ qPochhammer_ne_zero_of_le hdenR hkn
  rw [pastroPartnerCoeff_def, pastroPartnerPrefactor_def, zpow_neg (q : 𝕜) (n : ℤ), zpow_natCast,
    hz_div, hb_div]
  have harg : (q ^ 2 * a⁻¹) ^ k * (x ^ k)⁻¹ = (q ^ 2 / (a * x)) ^ k := by
    rw [mul_pow, inv_eq_one_div, inv_eq_one_div, div_pow, one_pow, div_pow, mul_pow]
    field_simp [pow_ne_zero k ha, pow_ne_zero k hx]
  rw [mul_assoc, mul_assoc, harg]
  field_simp [hz', hqq, hqk, hdenRk]

end

end Papers.arxiv_2210_15260
