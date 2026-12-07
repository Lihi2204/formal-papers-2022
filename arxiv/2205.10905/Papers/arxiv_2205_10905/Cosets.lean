module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changrim Ahn, André LeClair, "On the
   classification of UV completions of integrable $T \bar{T}$ deformations of CFT",
   arXiv:2205.10905 (v2), https://arxiv.org/abs/2205.10905, DOI:
   https://doi.org/10.1007/JHEP08(2022)179. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.RootSystem.BadPrime
public import PaperLib.LinearAlgebra.RootSystem.TitsIndex
public import Mathlib.Data.Real.Basic
public import TauCeti.LinearAlgebra.RootSystem.DynkinType

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Current Algebra CFTs, GKO Cosets, and Parafermions

Formalization of the Lie-algebraic coset, WZW, perturbation-dimension, fractional supersymmetry,
and parafermion central charge formulas from Appendix A and Sections 2, 5, and 6 of Ahn and
LeClair, *On the classification of UV completions of integrable $T \bar{T}$ deformations of CFT*,
arXiv:2205.10905 (v2), verified under standard Lean axioms.

## Main declarations

* `dualCoxeter_pos`, `lieDim_eq_dualCoxeter_add_one_mul_rank`: positivity of
  `TauCeti.DynkinType.dualCoxeter` ($h^*$) and the simply-laced identity
  $\dim \mathfrak{g} = (h^* + 1)\,\mathrm{rank}\,\mathfrak{g}$ for `TauCeti.DynkinType.lieDim`.
* `wzwCentralCharge`, `gkoCosetCentralCharge`: WZW central charge $c(k)$ and Goddard-Kent-Olive
  coset central charge $c([G]_k) = c(k) + c(1) - c(k+1)$, together with the closed forms
  `gkoCosetCentralCharge_eq`, `gkoCosetCentralCharge_one`, and `gkoCosetCentralCharge_two`.
* `gkoRelDim`, `gkoIrrelDim`, `gkoFsusySpin`: scaling dimensions of $\Phi^{(0)}_{\mathrm{rel};k}$
  and $\Phi^{(0)}_{\mathrm{irrel};k-1}$ and the fractional supersymmetry current spin
  $\Delta(J_{\mathrm{fsusy}})$.
* `parafermionCentralCharge`, `parafermionCentralCharge_two_eq`: non-abelian parafermion central
  charge $c(\mathrm{Pf}_k)$ and the level-$2$ identity
  $c(\mathrm{Pf}_2) = c(2) - c(1) = \mathrm{rank}\, G - c([G]_1)$.
* `unitaryMinimalCentralCharge`, `unitaryMinimalCentralCharge_eq_gko_su2`: unitary minimal model
  central charges $1 - 6 / ((p + 2)(p + 3))$ and their identification with $[\mathrm{su}(2)]_p$.
* General $\mathrm{su}(n+1)$ (`DynkinType.A n`) formulas and concrete evaluations for
  $\mathrm{su}(2)$, $\mathrm{su}(3)$, $\mathrm{su}(4)$, $E_6$, $E_7$, and $E_8$.

## Source correspondence

* Section 2, eq. (688) and footnote at line 692 of `AhnAndreFINAL2.tex`:
  `gkoCosetCentralCharge_one`, `unitaryMinimalCentralCharge_eq_gko_su2`, and concrete
  central charges for $\mathrm{su}(2)$, $\mathrm{su}(3)$, $E_6$, $E_7$, and $E_8$.
* Section 4.2, eq. (1052) of `AhnAndreFINAL2.tex`: `parafermionCentralCharge_two_eq`.
* Sections 5 and 6, eqs. (1146), (1209), (1394)-(1433), (1460)-(1480), (1542)-(1576),
  (1617)-(1727) of `AhnAndreFINAL2.tex`: concrete evaluations for $\mathrm{su}(2)$, $E_8$,
  $\mathrm{su}(3)$, $\mathrm{su}(4)$, and general $\mathrm{su}(n+1)$ formulas.
* Appendix A, eqs. (1888)-(1978) of `AhnAndreFINAL2.tex`: `dualCoxeter_pos`,
  `lieDim_eq_dualCoxeter_add_one_mul_rank`, `wzwCentralCharge`, `gkoCosetCentralCharge`,
  `gkoRelDim`, `gkoIrrelDim`, `gkoFsusySpin`, and `parafermionCentralCharge`.
-/

public section

namespace Papers.arxiv_2205_10905

/-! ### Lie algebra data: dual Coxeter positivity and simply-laced dimension identity -/

/-- Every valid Dynkin type has strictly positive dual Coxeter number. -/
theorem dualCoxeter_pos {t : TauCeti.DynkinType} (ht : t.Valid) : 0 < t.dualCoxeter := by
  cases t with
  | A n => simp
  | B n =>
    have hn : 2 ≤ n := TauCeti.DynkinType.valid_B.mp ht
    rw [TauCeti.DynkinType.dualCoxeter_B]
    omega
  | C n => simp
  | D n =>
    have hn : 4 ≤ n := TauCeti.DynkinType.valid_D.mp ht
    rw [TauCeti.DynkinType.dualCoxeter_D]
    omega
  | E6 | E7 | E8 | F4 | G2 => simp

/-- For every valid simply-laced Dynkin type, `dim G = (h^* + 1) * rank G`. -/
theorem lieDim_eq_dualCoxeter_add_one_mul_rank {t : TauCeti.DynkinType}
    (hv : t.Valid) (hsl : t.IsSimplyLaced) :
    t.lieDim = (t.dualCoxeter + 1) * t.rank := by
  cases t with
  | A n =>
    simp only [TauCeti.DynkinType.lieDim_A, TauCeti.DynkinType.dualCoxeter_A,
      TauCeti.DynkinType.rank_A]
    ring
  | D n =>
    have hn : 4 ≤ n := TauCeti.DynkinType.valid_D.mp hv
    simp only [TauCeti.DynkinType.lieDim_D_of_one_le (by omega : 1 ≤ n),
      TauCeti.DynkinType.dualCoxeter_D, TauCeti.DynkinType.rank_D]
    have h1 : 2 * n - 2 + 1 = 2 * n - 1 := by omega
    rw [h1, Nat.mul_comm]
  | E6 | E7 | E8 => simp
  | B n => exact absurd hsl (TauCeti.DynkinType.not_isSimplyLaced_B n)
  | C n => exact absurd hsl (TauCeti.DynkinType.not_isSimplyLaced_C n)
  | F4 => exact absurd hsl TauCeti.DynkinType.not_isSimplyLaced_F4
  | G2 => exact absurd hsl TauCeti.DynkinType.not_isSimplyLaced_G2

noncomputable section

/-! ### WZW and GKO coset central charges -/

/-- Central charge `c(k) = k * dim G / (k + h^*)` of the WZW model `G_k`. -/
def wzwCentralCharge (t : TauCeti.DynkinType) (k : ℕ) : ℝ :=
  (k : ℝ) * (t.lieDim : ℝ) / ((k : ℝ) + (t.dualCoxeter : ℝ))

theorem wzwCentralCharge_def :
    wzwCentralCharge = fun (t : TauCeti.DynkinType) (k : ℕ) ↦
      (k : ℝ) * (t.lieDim : ℝ) / ((k : ℝ) + (t.dualCoxeter : ℝ)) :=
  (rfl)

@[simp]
theorem wzwCentralCharge_apply (t : TauCeti.DynkinType) (k : ℕ) :
    wzwCentralCharge t k =
      (k : ℝ) * (t.lieDim : ℝ) / ((k : ℝ) + (t.dualCoxeter : ℝ)) :=
  (rfl)

/-- At level `k = 0`, the WZW central charge formula evaluates to `0`. -/
theorem wzwCentralCharge_zero (t : TauCeti.DynkinType) : wzwCentralCharge t 0 = 0 := by
  simp

/-- Closed form of `wzwCentralCharge` for valid simply-laced Dynkin types. -/
theorem wzwCentralCharge_eq_of_isSimplyLaced {t : TauCeti.DynkinType}
    (hv : t.Valid) (hsl : t.IsSimplyLaced) (k : ℕ) :
    wzwCentralCharge t k =
      (k : ℝ) * ((t.dualCoxeter : ℝ) + 1) * (t.rank : ℝ) /
        ((k : ℝ) + (t.dualCoxeter : ℝ)) := by
  rw [wzwCentralCharge_apply, lieDim_eq_dualCoxeter_add_one_mul_rank hv hsl]
  push_cast
  ring

/-- At level `k = 1`, the WZW central charge of a valid simply-laced group equals its rank. -/
theorem wzwCentralCharge_one_of_isSimplyLaced {t : TauCeti.DynkinType}
    (hv : t.Valid) (hsl : t.IsSimplyLaced) :
    wzwCentralCharge t 1 = (t.rank : ℝ) := by
  rw [wzwCentralCharge_eq_of_isSimplyLaced hv hsl 1]
  have hpos : (0 : ℝ) < t.dualCoxeter := by exact_mod_cast dualCoxeter_pos hv
  have hden : (1 : ℝ) + (t.dualCoxeter : ℝ) ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Central charge of the GKO coset `[G]_k = G_k ⊗ G_1 / G_{k+1}`. -/
def gkoCosetCentralCharge (t : TauCeti.DynkinType) (k : ℕ) : ℝ :=
  wzwCentralCharge t k + wzwCentralCharge t 1 - wzwCentralCharge t (k + 1)

theorem gkoCosetCentralCharge_def :
    gkoCosetCentralCharge = fun (t : TauCeti.DynkinType) (k : ℕ) ↦
      wzwCentralCharge t k + wzwCentralCharge t 1 - wzwCentralCharge t (k + 1) :=
  (rfl)

@[simp]
theorem gkoCosetCentralCharge_apply (t : TauCeti.DynkinType) (k : ℕ) :
    gkoCosetCentralCharge t k =
      wzwCentralCharge t k + wzwCentralCharge t 1 - wzwCentralCharge t (k + 1) :=
  (rfl)

/-- Closed form of the GKO coset central charge `c([G]_k)` for valid simply-laced types. -/
theorem gkoCosetCentralCharge_eq {t : TauCeti.DynkinType}
    (hv : t.Valid) (hsl : t.IsSimplyLaced) (k : ℕ) :
    gkoCosetCentralCharge t k =
      (t.rank : ℝ) * (k : ℝ) * ((k : ℝ) + 1 + 2 * (t.dualCoxeter : ℝ)) /
        (((k : ℝ) + (t.dualCoxeter : ℝ)) * ((k : ℝ) + 1 + (t.dualCoxeter : ℝ))) := by
  rw [gkoCosetCentralCharge_apply, wzwCentralCharge_eq_of_isSimplyLaced hv hsl k,
    wzwCentralCharge_one_of_isSimplyLaced hv hsl,
    wzwCentralCharge_eq_of_isSimplyLaced hv hsl (k + 1)]
  have hpos : (0 : ℝ) < t.dualCoxeter := by exact_mod_cast dualCoxeter_pos hv
  have h1 : (k : ℝ) + (t.dualCoxeter : ℝ) ≠ 0 := by positivity
  have h2 : (k : ℝ) + 1 + (t.dualCoxeter : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [h1, h2]
  ring

/-- At level `k = 1`, `c([G]_1) = 2 * rank G / (2 + h^*)`. -/
theorem gkoCosetCentralCharge_one {t : TauCeti.DynkinType}
    (hv : t.Valid) (hsl : t.IsSimplyLaced) :
    gkoCosetCentralCharge t 1 = 2 * (t.rank : ℝ) / (2 + (t.dualCoxeter : ℝ)) := by
  rw [gkoCosetCentralCharge_eq hv hsl 1]
  have hpos : (0 : ℝ) < t.dualCoxeter := by exact_mod_cast dualCoxeter_pos hv
  have h1 : 1 + (t.dualCoxeter : ℝ) ≠ 0 := by positivity
  have h2 : 2 + (t.dualCoxeter : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

/-- At level `k = 2`, `c([G]_2) = 2 * rank G * (3 + 2 * h^*) / ((2 + h^*) * (3 + h^*))`. -/
theorem gkoCosetCentralCharge_two {t : TauCeti.DynkinType}
    (hv : t.Valid) (hsl : t.IsSimplyLaced) :
    gkoCosetCentralCharge t 2 =
      2 * (t.rank : ℝ) * (3 + 2 * (t.dualCoxeter : ℝ)) /
        ((2 + (t.dualCoxeter : ℝ)) * (3 + (t.dualCoxeter : ℝ))) := by
  rw [gkoCosetCentralCharge_eq hv hsl 2]
  norm_num
  ring

/-! ### Perturbation dimensions, fractional SUSY spin, and parafermions -/

/-- Scaling dimension of the relevant coset perturbation `Φ^{(0)}_{rel;k}`. -/
def gkoRelDim (t : TauCeti.DynkinType) (k : ℕ) : ℝ :=
  2 * ((k : ℝ) + 1) / ((k : ℝ) + 1 + (t.dualCoxeter : ℝ))

theorem gkoRelDim_def :
    gkoRelDim = fun (t : TauCeti.DynkinType) (k : ℕ) ↦
      2 * ((k : ℝ) + 1) / ((k : ℝ) + 1 + (t.dualCoxeter : ℝ)) :=
  (rfl)

@[simp]
theorem gkoRelDim_apply (t : TauCeti.DynkinType) (k : ℕ) :
    gkoRelDim t k = 2 * ((k : ℝ) + 1) / ((k : ℝ) + 1 + (t.dualCoxeter : ℝ)) :=
  (rfl)

/-- At level `k = 2`, the relevant coset perturbation has dimension `6 / (3 + h^*)`. -/
theorem gkoRelDim_two (t : TauCeti.DynkinType) :
    gkoRelDim t 2 = 6 / (3 + (t.dualCoxeter : ℝ)) := by
  rw [gkoRelDim_apply]
  norm_num

/-- The perturbation `Φ^{(0)}_{rel;k}` is strictly relevant (`0 < dim < 2`) for valid types. -/
theorem gkoRelDim_pos_and_lt_two {t : TauCeti.DynkinType} (hv : t.Valid) (k : ℕ) :
    0 < gkoRelDim t k ∧ gkoRelDim t k < 2 := by
  rw [gkoRelDim_apply]
  have hpos : (0 : ℝ) < t.dualCoxeter := by exact_mod_cast dualCoxeter_pos hv
  have hden : 0 < (k : ℝ) + 1 + (t.dualCoxeter : ℝ) := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hden]
  linarith

/-- Scaling dimension of the irrelevant arrival operator `Φ^{(0)}_{irrel;k-1}` (for `k ≥ 1`). -/
def gkoIrrelDim (t : TauCeti.DynkinType) (k : ℕ) : ℝ :=
  2 * (1 + (t.dualCoxeter : ℝ) / ((k : ℝ) - 1 + (t.dualCoxeter : ℝ)))

theorem gkoIrrelDim_def :
    gkoIrrelDim = fun (t : TauCeti.DynkinType) (k : ℕ) ↦
      2 * (1 + (t.dualCoxeter : ℝ) / ((k : ℝ) - 1 + (t.dualCoxeter : ℝ))) :=
  (rfl)

@[simp]
theorem gkoIrrelDim_apply (t : TauCeti.DynkinType) (k : ℕ) :
    gkoIrrelDim t k =
      2 * (1 + (t.dualCoxeter : ℝ) / ((k : ℝ) - 1 + (t.dualCoxeter : ℝ))) :=
  (rfl)

/-- For `k ≥ 1` and a valid Dynkin type, `Φ^{(0)}_{irrel;k-1}` is strictly irrelevant (`dim > 2`).
-/
theorem two_lt_gkoIrrelDim {t : TauCeti.DynkinType} (hv : t.Valid) {k : ℕ} (hk : 1 ≤ k) :
    2 < gkoIrrelDim t k := by
  rw [gkoIrrelDim_apply]
  have hpos : (0 : ℝ) < t.dualCoxeter := by exact_mod_cast dualCoxeter_pos hv
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hden : 0 < (k : ℝ) - 1 + (t.dualCoxeter : ℝ) := by positivity
  have hfrac : 0 < (t.dualCoxeter : ℝ) / ((k : ℝ) - 1 + (t.dualCoxeter : ℝ)) := by positivity
  linarith

/-- Dimension and spin `Δ(J_{fsusy}) = 1 + h^* / (2 + h^*)` of the fractional supersymmetry
current. -/
def gkoFsusySpin (t : TauCeti.DynkinType) : ℝ :=
  1 + (t.dualCoxeter : ℝ) / (2 + (t.dualCoxeter : ℝ))

theorem gkoFsusySpin_def :
    gkoFsusySpin = fun (t : TauCeti.DynkinType) ↦
      1 + (t.dualCoxeter : ℝ) / (2 + (t.dualCoxeter : ℝ)) :=
  (rfl)

@[simp]
theorem gkoFsusySpin_apply (t : TauCeti.DynkinType) :
    gkoFsusySpin t = 1 + (t.dualCoxeter : ℝ) / (2 + (t.dualCoxeter : ℝ)) :=
  (rfl)

/-- The scaling dimension of `Φ^{(0)}_{irrel;2}` (i.e., `k = 3`) is twice `Δ(J_{fsusy})`. -/
theorem gkoIrrelDim_three_eq_two_mul_gkoFsusySpin (t : TauCeti.DynkinType) :
    gkoIrrelDim t 3 = 2 * gkoFsusySpin t := by
  rw [gkoIrrelDim_apply, gkoFsusySpin_apply]
  norm_num

/-- Central charge `c(Pf_k) = rank G * h^* * (k - 1) / (k + h^*)` of the non-abelian parafermion
coset `G_k / u(1)^{rank G}` (for `k ≥ 1`). -/
def parafermionCentralCharge (t : TauCeti.DynkinType) (k : ℕ) : ℝ :=
  (t.rank : ℝ) * ((t.dualCoxeter : ℝ) * ((k : ℝ) - 1) / ((k : ℝ) + (t.dualCoxeter : ℝ)))

theorem parafermionCentralCharge_def :
    parafermionCentralCharge = fun (t : TauCeti.DynkinType) (k : ℕ) ↦
      (t.rank : ℝ) * ((t.dualCoxeter : ℝ) * ((k : ℝ) - 1) / ((k : ℝ) + (t.dualCoxeter : ℝ))) :=
  (rfl)

@[simp]
theorem parafermionCentralCharge_apply (t : TauCeti.DynkinType) (k : ℕ) :
    parafermionCentralCharge t k =
      (t.rank : ℝ) * ((t.dualCoxeter : ℝ) * ((k : ℝ) - 1) / ((k : ℝ) + (t.dualCoxeter : ℝ))) :=
  (rfl)

/-- At level `k = 1`, the parafermion central charge vanishes. -/
theorem parafermionCentralCharge_one (t : TauCeti.DynkinType) :
    parafermionCentralCharge t 1 = 0 := by
  simp

/-- For a valid simply-laced type and `k ≥ 1`, `c(Pf_k) = c(k) - rank G`. -/
theorem parafermionCentralCharge_eq_wzw_sub_rank {t : TauCeti.DynkinType}
    (hv : t.Valid) (hsl : t.IsSimplyLaced) {k : ℕ} (hk : 1 ≤ k) :
    parafermionCentralCharge t k = wzwCentralCharge t k - (t.rank : ℝ) := by
  have hpos : (0 : ℝ) < t.dualCoxeter := by exact_mod_cast dualCoxeter_pos hv
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hden : (k : ℝ) + (t.dualCoxeter : ℝ) ≠ 0 := by positivity
  rw [parafermionCentralCharge_apply, wzwCentralCharge_eq_of_isSimplyLaced hv hsl k]
  field_simp [hden]
  ring

/-- Level-2 parafermion and `G_2 / G_1` central charge identities:
`c(Pf_2) = rank G * h^* / (2 + h^*) = c(2) - c(1) = rank G - c([G]_1)`. -/
theorem parafermionCentralCharge_two_eq {t : TauCeti.DynkinType}
    (hv : t.Valid) (hsl : t.IsSimplyLaced) :
    parafermionCentralCharge t 2 =
        (t.rank : ℝ) * (t.dualCoxeter : ℝ) / (2 + (t.dualCoxeter : ℝ)) ∧
      parafermionCentralCharge t 2 = wzwCentralCharge t 2 - wzwCentralCharge t 1 ∧
      parafermionCentralCharge t 2 = (t.rank : ℝ) - gkoCosetCentralCharge t 1 := by
  have hpos : (0 : ℝ) < t.dualCoxeter := by exact_mod_cast dualCoxeter_pos hv
  have hden : 2 + (t.dualCoxeter : ℝ) ≠ 0 := by positivity
  have h1 : parafermionCentralCharge t 2 =
      (t.rank : ℝ) * (t.dualCoxeter : ℝ) / (2 + (t.dualCoxeter : ℝ)) := by
    rw [parafermionCentralCharge_apply]
    norm_num
    ring
  have h2 : parafermionCentralCharge t 2 = wzwCentralCharge t 2 - wzwCentralCharge t 1 := by
    rw [parafermionCentralCharge_eq_wzw_sub_rank hv hsl (by decide),
      wzwCentralCharge_one_of_isSimplyLaced hv hsl]
  have h3 : parafermionCentralCharge t 2 = (t.rank : ℝ) - gkoCosetCentralCharge t 1 := by
    rw [h1, gkoCosetCentralCharge_one hv hsl]
    field_simp [hden]
    ring
  exact ⟨h1, h2, h3⟩

/-! ### Unitary minimal models and `[su(2)]_p` -/

/-- Central charge `1 - 6 / ((p + 2)(p + 3))` of the `p`-th unitary minimal CFT model. -/
def unitaryMinimalCentralCharge (p : ℕ) : ℝ :=
  1 - 6 / (((p : ℝ) + 2) * ((p : ℝ) + 3))

theorem unitaryMinimalCentralCharge_def :
    unitaryMinimalCentralCharge = fun (p : ℕ) ↦ 1 - 6 / (((p : ℝ) + 2) * ((p : ℝ) + 3)) :=
  (rfl)

@[simp]
theorem unitaryMinimalCentralCharge_apply (p : ℕ) :
    unitaryMinimalCentralCharge p = 1 - 6 / (((p : ℝ) + 2) * ((p : ℝ) + 3)) :=
  (rfl)

/-- Every unitary minimal model has central charge strictly less than `1`. -/
theorem unitaryMinimalCentralCharge_lt_one (p : ℕ) :
    unitaryMinimalCentralCharge p < 1 := by
  rw [unitaryMinimalCentralCharge_apply]
  have hpos : 0 < 6 / (((p : ℝ) + 2) * ((p : ℝ) + 3)) := by positivity
  linarith

/-- Identification of the `p`-th unitary minimal model central charge with `c([su(2)]_p)`. -/
theorem unitaryMinimalCentralCharge_eq_gko_su2 (p : ℕ) :
    unitaryMinimalCentralCharge p = gkoCosetCentralCharge (.A 1) p := by
  rw [unitaryMinimalCentralCharge_apply,
    gkoCosetCentralCharge_eq (TauCeti.DynkinType.valid_A.mpr le_rfl)
      (TauCeti.DynkinType.isSimplyLaced_A 1) p]
  simp only [TauCeti.DynkinType.rank_A, TauCeti.DynkinType.dualCoxeter_A]
  have h1 : (p : ℝ) + ((1 : ℕ) + 1 : ℕ) ≠ 0 := by positivity
  have h2 : (p : ℝ) + 1 + ((1 : ℕ) + 1 : ℕ) ≠ 0 := by positivity
  have hp2 : (p : ℝ) + 2 ≠ 0 := by positivity
  have hp3 : (p : ℝ) + 3 ≠ 0 := by positivity
  push_cast
  field_simp [h1, h2, hp2, hp3]
  ring

/-- Direct formula `1 - 6 / ((p + 2)(p + 3)) = c([su(2)]_p)` for the unitary minimal models. -/
theorem one_sub_six_div_eq_gko_su2 (p : ℕ) :
    1 - 6 / ((p + 2 : ℝ) * (p + 3)) = gkoCosetCentralCharge (.A 1) p :=
  unitaryMinimalCentralCharge_eq_gko_su2 p

/-! ### General `su(n+1)` (`DynkinType.A n`) formulas -/

/-- Lie algebra dimension `dim su(n+1) = (n + 1)^2 - 1`. -/
theorem lieDim_A_eq_sq_sub_one (n : ℕ) :
    (TauCeti.DynkinType.A n).lieDim = (n + 1) ^ 2 - 1 := by
  rw [TauCeti.DynkinType.lieDim_A]
  have h : n * (n + 2) + 1 = (n + 1) ^ 2 := by ring
  omega

/-- For `su(n+1)`, `c([su(n+1)]_1) = 2 * n / (n + 3)`. -/
theorem gkoCosetCentralCharge_A_one {n : ℕ} (hn : 1 ≤ n) :
    gkoCosetCentralCharge (.A n) 1 = 2 * (n : ℝ) / ((n : ℝ) + 3) := by
  rw [gkoCosetCentralCharge_one (TauCeti.DynkinType.valid_A.mpr hn)
    (TauCeti.DynkinType.isSimplyLaced_A n)]
  simp only [TauCeti.DynkinType.rank_A, TauCeti.DynkinType.dualCoxeter_A]
  push_cast
  ring_nf

/-- For `su(n+1)`, `c([su(n+1)]_2) = 2 * n * (2 * n + 5) / ((n + 3) * (n + 4))`. -/
theorem gkoCosetCentralCharge_A_two {n : ℕ} (hn : 1 ≤ n) :
    gkoCosetCentralCharge (.A n) 2 =
      2 * (n : ℝ) * (2 * (n : ℝ) + 5) / (((n : ℝ) + 3) * ((n : ℝ) + 4)) := by
  rw [gkoCosetCentralCharge_two (TauCeti.DynkinType.valid_A.mpr hn)
    (TauCeti.DynkinType.isSimplyLaced_A n)]
  simp only [TauCeti.DynkinType.rank_A, TauCeti.DynkinType.dualCoxeter_A]
  push_cast
  have h1 : (n : ℝ) + 3 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 4 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

/-- For `su(n+1)`, `dim Φ^{(0)}_{rel;1} = 4 / (n + 3)`. -/
theorem gkoRelDim_A_one (n : ℕ) :
    gkoRelDim (.A n) 1 = 4 / ((n : ℝ) + 3) := by
  rw [gkoRelDim_apply, TauCeti.DynkinType.dualCoxeter_A]
  push_cast
  ring_nf

/-- For `su(n+1)`, `dim Φ^{(0)}_{rel;2} = 6 / (n + 4)`. -/
theorem gkoRelDim_A_two (n : ℕ) :
    gkoRelDim (.A n) 2 = 6 / ((n : ℝ) + 4) := by
  rw [gkoRelDim_apply, TauCeti.DynkinType.dualCoxeter_A]
  push_cast
  ring_nf

/-- For `su(n+1)`, `c(Pf_2) = n * (n + 1) / (n + 3)`. -/
theorem parafermionCentralCharge_A_two {n : ℕ} (hn : 1 ≤ n) :
    parafermionCentralCharge (.A n) 2 = (n : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) + 3) := by
  rw [(parafermionCentralCharge_two_eq (TauCeti.DynkinType.valid_A.mpr hn)
    (TauCeti.DynkinType.isSimplyLaced_A n)).1]
  simp only [TauCeti.DynkinType.rank_A, TauCeti.DynkinType.dualCoxeter_A]
  push_cast
  ring_nf

/-! ### Concrete evaluations for `su(2)`, `su(3)`, `su(4)`, `E₆`, `E₇`, and `E₈` -/

theorem gko_su2_one : gkoCosetCentralCharge (.A 1) 1 = 1 / 2 := by
  rw [gkoCosetCentralCharge_A_one le_rfl]; norm_num

theorem gko_su2_two : gkoCosetCentralCharge (.A 1) 2 = 7 / 10 := by
  rw [gkoCosetCentralCharge_A_two le_rfl]; norm_num

theorem wzw_su2_two : wzwCentralCharge (.A 1) 2 = 3 / 2 := by
  simp; norm_num

theorem gkoRelDim_su2_two : gkoRelDim (.A 1) 2 = 6 / 5 := by
  rw [gkoRelDim_A_two]; norm_num

theorem gkoFsusySpin_su2 : gkoFsusySpin (.A 1) = 3 / 2 := by
  simp; norm_num

theorem parafermion_su2_two : parafermionCentralCharge (.A 1) 2 = 1 / 2 := by
  rw [parafermionCentralCharge_A_two le_rfl]; norm_num

theorem gko_su3_one : gkoCosetCentralCharge (.A 2) 1 = 4 / 5 := by
  rw [gkoCosetCentralCharge_A_one (by decide)]; norm_num

theorem gko_su3_two : gkoCosetCentralCharge (.A 2) 2 = 6 / 5 := by
  rw [gkoCosetCentralCharge_A_two (by decide)]; norm_num

theorem wzw_su3_two : wzwCentralCharge (.A 2) 2 = 16 / 5 := by
  simp; norm_num

theorem gkoRelDim_su3_one : gkoRelDim (.A 2) 1 = 4 / 5 := by
  rw [gkoRelDim_A_one]; norm_num

theorem gkoRelDim_su3_two : gkoRelDim (.A 2) 2 = 1 := by
  rw [gkoRelDim_A_two]; norm_num

theorem gkoFsusySpin_su3 : gkoFsusySpin (.A 2) = 8 / 5 := by
  simp; norm_num

theorem parafermion_su3_two : parafermionCentralCharge (.A 2) 2 = 6 / 5 := by
  rw [parafermionCentralCharge_A_two (by decide)]; norm_num

/-- Equivalence of central charges between `[su(3)]_1`, `[su(2)]_3`, and the `Z_3` parafermion
`su(2)_3 / u(1)`, and distinctness from the `su(3)`-based parafermion `Pf_2`. -/
theorem su3_one_eq_su2_three_and_z3_parafermion :
    gkoCosetCentralCharge (.A 2) 1 = gkoCosetCentralCharge (.A 1) 3 ∧
      parafermionCentralCharge (.A 1) 3 = 4 / 5 ∧
      parafermionCentralCharge (.A 1) 3 ≠ parafermionCentralCharge (.A 2) 2 := by
  have h1 : gkoCosetCentralCharge (.A 1) 3 = 4 / 5 := by
    rw [← unitaryMinimalCentralCharge_eq_gko_su2 3, unitaryMinimalCentralCharge_apply]
    norm_num
  have h2 : parafermionCentralCharge (.A 1) 3 = 4 / 5 := by
    simp; norm_num
  rw [gko_su3_one, h1, h2, parafermion_su3_two]
  norm_num

theorem gko_su4_one : gkoCosetCentralCharge (.A 3) 1 = 1 := by
  rw [gkoCosetCentralCharge_A_one (by decide)]; norm_num

theorem gko_su4_two : gkoCosetCentralCharge (.A 3) 2 = 11 / 7 := by
  rw [gkoCosetCentralCharge_A_two (by decide)]; norm_num

theorem wzw_su4_two : wzwCentralCharge (.A 3) 2 = 5 := by
  simp; norm_num

theorem gkoRelDim_su4_two : gkoRelDim (.A 3) 2 = 6 / 7 := by
  rw [gkoRelDim_A_two]; norm_num

theorem parafermion_su4_two : parafermionCentralCharge (.A 3) 2 = 2 := by
  rw [parafermionCentralCharge_A_two (by decide)]; norm_num

/-- Central charge `c(su(4)_2) - c(su(2)_1) = 4` from the `su(4)_2 / su(2)_1` coset in Table II.
-/
theorem su4_two_sub_su2_one :
    wzwCentralCharge (.A 3) 2 - wzwCentralCharge (.A 1) 1 = 4 := by
  simp; norm_num

theorem gko_E6_one : gkoCosetCentralCharge .E6 1 = 6 / 7 := by
  rw [gkoCosetCentralCharge_one TauCeti.DynkinType.valid_E6 TauCeti.DynkinType.isSimplyLaced_E6]
  simp; norm_num

theorem gko_E7_one : gkoCosetCentralCharge .E7 1 = 7 / 10 := by
  rw [gkoCosetCentralCharge_one TauCeti.DynkinType.valid_E7 TauCeti.DynkinType.isSimplyLaced_E7]
  simp; norm_num

theorem gko_E8_one : gkoCosetCentralCharge .E8 1 = 1 / 2 := by
  rw [gkoCosetCentralCharge_one TauCeti.DynkinType.valid_E8 TauCeti.DynkinType.isSimplyLaced_E8]
  simp; norm_num

theorem gko_E8_two : gkoCosetCentralCharge .E8 2 = 21 / 22 := by
  rw [gkoCosetCentralCharge_two TauCeti.DynkinType.valid_E8 TauCeti.DynkinType.isSimplyLaced_E8]
  simp; norm_num

theorem wzw_E8_two : wzwCentralCharge .E8 2 = 31 / 2 := by
  simp; norm_num

theorem parafermion_E8_two : parafermionCentralCharge .E8 2 = 15 / 2 := by
  rw [(parafermionCentralCharge_two_eq TauCeti.DynkinType.valid_E8
    TauCeti.DynkinType.isSimplyLaced_E8).1]
  simp; norm_num

theorem gkoRelDim_E8_two : gkoRelDim .E8 2 = 2 / 11 := by
  rw [gkoRelDim_two]; simp; norm_num

theorem gkoFsusySpin_E8 : gkoFsusySpin .E8 = 31 / 16 := by
  simp; norm_num

/-- The `[E₈]₂` coset central charge `21 / 22` equals that of the `p = 9` unitary minimal model.
-/
theorem gko_E8_two_eq_unitaryMinimal_nine :
    gkoCosetCentralCharge .E8 2 = unitaryMinimalCentralCharge 9 ∧
      unitaryMinimalCentralCharge 9 = 21 / 22 := by
  rw [gko_E8_two, unitaryMinimalCentralCharge_apply]
  norm_num

end

end Papers.arxiv_2205_10905
