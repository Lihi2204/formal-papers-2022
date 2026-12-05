module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rim Adenane, Eric Avila-Vales, Florin
   Avram, Andrei Halanay, Angel G. C. Pérez, "On a three-dimensional and two four-dimensional
   oncolytic viro-therapy models", arXiv:2210.00401, https://arxiv.org/abs/2210.00401, DOI:
   https://doi.org/10.1007/s40590-023-00534-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00401.Defs
public import Papers.arxiv_2210_00401.ThreeDimModel
public import PaperLib.Analysis.ODE.QuarticRouthHurwitz
public import Mathlib.Algebra.CubicDiscriminant

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Analysis.ODE.SpectralInstability
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2210_00401.FourDimBoundedness

/-!
# Four-Dimensional Viro-Therapy Model with Linear Immune Clearance (`eps = 0`)

Formalization of the linear immune clearance regime (`eps = 0`, `K = 1`, `γ = 1`) for
`viroField ... 0` (`bd.tex:192-207`, `inter.tex:1-129`) in Adenane–Avila-Vales–Avram–Halanay–Pérez
(`arXiv:2210.00401`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Benchmark and discrepancy witnesses live in `FourDimEpsZeroWitnesses.lean`.

## Main declarations

- Interior equilibrium reduction and monic cubic `P(v)`: `eps0Ye`, `eps0H`, `eps0F`, `eps0G`,
  `eps0VBound`, `eps0EquilibriumOfV`, `eps0A2`, `eps0A1`, `eps0A0`, `eps0P`, `eps0Dis`,
  `eps0_rational_identity`, `eps0_no_interior_equilibrium_of_one_le_ye`,
  `eps0_interior_equilibrium_iff`, `eps0_at_most_two_interior_equilibria`,
  `eps0_sign_changes_bound`, `eps0_discr_roots_eq`.
- Stability of `E_*` (Lemma `l:lst0`): `viroJacobian_viroEStar_epsZero_charpoly`,
  `isHurwitzStable_viroJacobian_viroEStar_epsZero_iff`, `eps0YStarRatio`, `eps0CritDiscr`,
  `eps0B1`, `eps0B2`, `eps0YStarRatio_eq_repaired`, `eps0_yStar_cmp_ye_iff_quadratic`,
  `eps0_yStar_lt_ye_iff_quadratic`, `eps0_critQuad_eq_mul_b1_b2`,
  `isHurwitzStable_viroJacobian_viroEStar_epsZero_of_critDiscr_neg`,
  `isHurwitzStable_viroJacobian_viroEStar_epsZero_iff_sdiff_Icc`,
  `isLocallyAsymptoticallyStable_viroEStar_epsZero`,
  `isLocalUnstableOn_viroEStar_epsZero_of_mem_Ioo_b1_b2`,
  `isLocalUnstableOn_viroEStar_epsZero_of_bH_lt`.
- Quartic Routh–Hurwitz criterion and non-exchange of stability (`inter.tex:104-128`):
  `routhHurwitz_fin_four_paper_form`, `viroJacobian_epsZero_det_eq_neg_mul_deriv_P`,
  `eps0_no_stability_exchange_of_two_interior_eq`,
  `eps0_at_most_one_stable_interior_equilibrium`.

## Source correspondence

- `bd.tex:192-207`, `inter.tex:1-30`: `eps0Ye`..`eps0_discr_roots_eq`.
- `inter.tex:37-61` (Lemma `l:lst0`): `viroJacobian_viroEStar_epsZero_charpoly`..
  `isLocalUnstableOn_viroEStar_epsZero_of_bH_lt`.
- `inter.tex:104-128`: `routhHurwitz_fin_four_paper_form`,
  `viroJacobian_epsZero_det_eq_neg_mul_deriv_P`, `eps0_no_stability_exchange_of_two_interior_eq`,
  `eps0_at_most_one_stable_interior_equilibrium`.

## Formalization notes

See `FourDimEpsZeroWitnesses.lean` and `README.md` (`## Formalization Notes`) for formalized
counterexamples and repairs on `inter.tex:16, 23, 26-28, 42-55`.
-/

public section

open Filter Matrix Metric Polynomial Set Topology

namespace Papers.arxiv_2210_00401

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

/-! ### 1. Interior Equilibrium & Monic Cubic `P(v)` (`bd.tex:192-207`, `inter.tex:1-30`) -/

/-- Threshold infected-cell level `y_e = c / (ρ * β_y)` (`bd.tex:202`, `inter.tex:4`). -/
noncomputable def eps0Ye (rho betaY c : ℝ) : ℝ := c / (rho * betaY)

theorem eps0Ye_def (rho betaY c : ℝ) : eps0Ye rho betaY c = c / (rho * betaY) := by rfl

/-- Susceptible tumor density `h(v) = 1 - y_e - v * β / λ` (`inter.tex:5`). -/
noncomputable def eps0H (lam beta rho betaY c v : ℝ) : ℝ :=
  1 - eps0Ye rho betaY c - v * beta / lam

theorem eps0H_def (lam beta rho betaY c : ℝ) :
    eps0H lam beta rho betaY c = fun v ↦ 1 - eps0Ye rho betaY c - v * beta / lam := by rfl

@[simp] theorem eps0H_apply (lam beta rho betaY c v : ℝ) :
    eps0H lam beta rho betaY c v = 1 - eps0Ye rho betaY c - v * beta / lam := by rfl

/-- Numerator `f(v) = y_e * (b - 1) - v * δ` of `z(v)` (`inter.tex:11`). -/
noncomputable def eps0F (rho betaY b delta c v : ℝ) : ℝ :=
  eps0Ye rho betaY c * (b - 1) - v * delta

theorem eps0F_def (rho betaY b delta c : ℝ) :
    eps0F rho betaY b delta c = fun v ↦ eps0Ye rho betaY c * (b - 1) - v * delta := by rfl

@[simp] theorem eps0F_apply (rho betaY b delta c v : ℝ) :
    eps0F rho betaY b delta c v = eps0Ye rho betaY c * (b - 1) - v * delta := by rfl

/-- Denominator `g(v) = y_e * β_y + v * β_v` of `z(v)` (`inter.tex:11`). -/
noncomputable def eps0G (rho betaY betaV c v : ℝ) : ℝ :=
  eps0Ye rho betaY c * betaY + v * betaV

theorem eps0G_def (rho betaY betaV c : ℝ) :
    eps0G rho betaY betaV c = fun v ↦ eps0Ye rho betaY c * betaY + v * betaV := by rfl

@[simp] theorem eps0G_apply (rho betaY betaV c v : ℝ) :
    eps0G rho betaY betaV c v = eps0Ye rho betaY c * betaY + v * betaV := by rfl

/-- Upper bound `min (λ / β * (1 - y_e)) (y_e * (b - 1) / δ)` on `v` (`bd.tex:202`). -/
noncomputable def eps0VBound (lam beta rho betaY b delta c : ℝ) : ℝ :=
  min (lam / beta * (1 - eps0Ye rho betaY c)) (eps0Ye rho betaY c * (b - 1) / delta)

theorem eps0VBound_def (lam beta rho betaY b delta c : ℝ) :
    eps0VBound lam beta rho betaY b delta c =
      min (lam / beta * (1 - eps0Ye rho betaY c))
        (eps0Ye rho betaY c * (b - 1) / delta) := by rfl

/-- Parametric reconstruction `(h(v), y_e, v, f(v) / g(v))` of an `ε = 0` interior equilibrium. -/
noncomputable def eps0EquilibriumOfV (lam beta rho betaY b delta betaV c v : ℝ) : Fin 4 → ℝ :=
  ![eps0H lam beta rho betaY c v, eps0Ye rho betaY c, v,
    eps0F rho betaY b delta c v / eps0G rho betaY betaV c v]

theorem eps0EquilibriumOfV_def (lam beta rho betaY b delta betaV c v : ℝ) :
    eps0EquilibriumOfV lam beta rho betaY b delta betaV c v =
      ![eps0H lam beta rho betaY c v, eps0Ye rho betaY c, v,
        eps0F rho betaY b delta c v / eps0G rho betaY betaV c v] := by rfl

@[simp] theorem eps0EquilibriumOfV_apply_zero (lam beta rho betaY b delta betaV c v : ℝ) :
    eps0EquilibriumOfV lam beta rho betaY b delta betaV c v 0 =
      eps0H lam beta rho betaY c v := by rfl

@[simp] theorem eps0EquilibriumOfV_apply_one (lam beta rho betaY b delta betaV c v : ℝ) :
    eps0EquilibriumOfV lam beta rho betaY b delta betaV c v 1 = eps0Ye rho betaY c := by rfl

@[simp] theorem eps0EquilibriumOfV_apply_two (lam beta rho betaY b delta betaV c v : ℝ) :
    eps0EquilibriumOfV lam beta rho betaY b delta betaV c v 2 = v := by rfl

@[simp] theorem eps0EquilibriumOfV_apply_three (lam beta rho betaY b delta betaV c v : ℝ) :
    eps0EquilibriumOfV lam beta rho betaY b delta betaV c v 3 =
      eps0F rho betaY b delta c v / eps0G rho betaY betaV c v := by rfl

/-- Corrected quadratic coefficient `a_2 = y_e * (β_y / β_v) - (λ / β) * (1 - y_e)` of the monic
cubic `P(v)` (`inter.tex:16`). -/
noncomputable def eps0A2 (lam beta rho betaY betaV c : ℝ) : ℝ :=
  eps0Ye rho betaY c * (betaY / betaV) - (lam / beta) * (1 - eps0Ye rho betaY c)

theorem eps0A2_def (lam beta rho betaY betaV c : ℝ) :
    eps0A2 lam beta rho betaY betaV c =
      eps0Ye rho betaY c * (betaY / betaV) - (lam / beta) * (1 - eps0Ye rho betaY c) := by rfl

/-- Linear coefficient `a_1` of `P(v)` (`inter.tex:17`). -/
noncomputable def eps0A1 (lam beta rho betaY delta betaV c : ℝ) : ℝ :=
  (lam / beta ^ 2) * eps0Ye rho betaY c *
    (1 + (beta * betaY / betaV) * (eps0Ye rho betaY c - bCrit 1 beta delta))

theorem eps0A1_def (lam beta rho betaY delta betaV c : ℝ) :
    eps0A1 lam beta rho betaY delta betaV c = (lam / beta ^ 2) * eps0Ye rho betaY c *
      (1 + (beta * betaY / betaV) * (eps0Ye rho betaY c - bCrit 1 beta delta)) := by rfl

/-- Constant coefficient `a_0` of `P(v)` (`inter.tex:18`). -/
noncomputable def eps0A0 (lam beta rho betaY b betaV c : ℝ) : ℝ :=
  b * c ^ 2 * lam * betaY / (beta ^ 2 * (rho * betaY) ^ 2 * betaV)

theorem eps0A0_def (lam beta rho betaY b betaV c : ℝ) :
    eps0A0 lam beta rho betaY b betaV c =
      b * c ^ 2 * lam * betaY / (beta ^ 2 * (rho * betaY) ^ 2 * betaV) := by rfl

/-- Monic cubic equilibrium polynomial `P(v) = v^3 + a_2 v^2 + a_1 v + a_0` (`inter.tex:15`). -/
noncomputable def eps0P (lam beta rho betaY b delta betaV c v : ℝ) : ℝ :=
  v ^ 3 + eps0A2 lam beta rho betaY betaV c * v ^ 2 +
    eps0A1 lam beta rho betaY delta betaV c * v + eps0A0 lam beta rho betaY b betaV c

theorem eps0P_def (lam beta rho betaY b delta betaV c : ℝ) :
    eps0P lam beta rho betaY b delta betaV c = fun v ↦
      v ^ 3 + eps0A2 lam beta rho betaY betaV c * v ^ 2 +
        eps0A1 lam beta rho betaY delta betaV c * v +
        eps0A0 lam beta rho betaY b betaV c := by rfl

@[simp] theorem eps0P_apply (lam beta rho betaY b delta betaV c v : ℝ) :
    eps0P lam beta rho betaY b delta betaV c v =
      v ^ 3 + eps0A2 lam beta rho betaY betaV c * v ^ 2 +
        eps0A1 lam beta rho betaY delta betaV c * v +
        eps0A0 lam beta rho betaY b betaV c := by rfl

/-- First literal formula for `a_2` in `inter.tex:16`, omitting `β_y / β_v`. -/
noncomputable def eps0A2PaperLiteral1 (lam beta rho betaY c : ℝ) : ℝ :=
  eps0Ye rho betaY c * (1 + lam / beta) - lam / beta

theorem eps0A2PaperLiteral1_def (lam beta rho betaY c : ℝ) :
    eps0A2PaperLiteral1 lam beta rho betaY c =
      eps0Ye rho betaY c * (1 + lam / beta) - lam / beta := by rfl

/-- Second literal formula for `a_2` in `inter.tex:16`, substituting `b_0 - 1 = δ / β` for
`λ / β`. -/
noncomputable def eps0A2PaperLiteral2 (beta rho betaY delta c : ℝ) : ℝ :=
  bCrit 1 beta delta * eps0Ye rho betaY c - bCrit 1 beta delta + 1

theorem eps0A2PaperLiteral2_def (beta rho betaY delta c : ℝ) :
    eps0A2PaperLiteral2 beta rho betaY delta c =
      bCrit 1 beta delta * eps0Ye rho betaY c - bCrit 1 beta delta + 1 := by rfl

/-- Exact rational identity relating the equilibrium residual to `P(v)` (`inter.tex:15`). -/
theorem eps0_rational_identity {lam beta rho betaY b delta betaV c v : ℝ}
    (hlam : lam ≠ 0) (hbeta : beta ≠ 0) (hrho : rho ≠ 0) (hbetaY : betaY ≠ 0)
    (hbetaV : betaV ≠ 0) (hg : eps0G rho betaY betaV c v ≠ 0) :
    v * beta * eps0H lam beta rho betaY c v -
        eps0Ye rho betaY c *
          (1 + betaY * eps0F rho betaY b delta c v / eps0G rho betaY betaV c v) =
      -(beta ^ 2 * betaV / lam) * eps0P lam beta rho betaY b delta betaV c v /
        eps0G rho betaY betaV c v := by
  simp only [eps0H_apply, eps0F_apply, eps0G_apply, eps0P_apply, eps0A2_def, eps0A1_def,
    eps0A0_def, eps0Ye_def, bCrit_def] at hg ⊢
  have hden : v * rho * betaV + c ≠ 0 := by
    intro h0; apply hg; field_simp [hrho, hbetaY]; linear_combination h0
  have hdiv : c / (rho * betaY) * betaY + v * betaV = (v * rho * betaV + c) / rho := by
    field_simp [hrho, hbetaY]; ring
  rw [hdiv]; field_simp [hlam, hbeta, hrho, hbetaY, hbetaV, hden]; ring

/-- Algebraic discrepancy between literal `inter.tex:16` expressions and true `eps0A2`. -/
theorem eps0A2_paper_literal_diff {lam beta rho betaY delta betaV c : ℝ}
    (hbeta : beta ≠ 0) (hbetaV : betaV ≠ 0) :
    eps0A2PaperLiteral1 lam beta rho betaY c - eps0A2 lam beta rho betaY betaV c =
        eps0Ye rho betaY c * (1 - betaY / betaV) ∧
      eps0A2PaperLiteral2 beta rho betaY delta c - eps0A2 lam beta rho betaY betaV c =
        eps0Ye rho betaY c * (1 - betaY / betaV) +
          (1 - eps0Ye rho betaY c) * (lam - delta) / beta := by
  rw [eps0A2PaperLiteral1_def, eps0A2PaperLiteral2_def, eps0A2_def, bCrit_def]
  constructor
  · field_simp [hbetaV]; ring
  · field_simp [hbeta, hbetaV]; ring

/-- Nonexistence of interior equilibria in `posOrthant4` when `1 ≤ y_e` (`inter.tex:6`). -/
theorem eps0_no_interior_equilibrium_of_one_le_ye
    {lam beta rho betaY b delta betaV c : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hye : 1 ≤ eps0Ye rho betaY c) :
    ∀ u ∈ posOrthant4, viroField lam 1 beta rho betaY 1 b delta betaV c 0 u ≠ 0 := by
  intro u hu hfield
  rw [mem_posOrthant4_iff] at hu
  have h0 : lam * u 0 * (1 - (u 0 + u 1)) - beta * u 0 * u 2 = 0 := by
    simpa [viroField_apply_zero] using congrFun hfield 0
  have h3 : u 3 * (rho * betaY * u 1 - c) = 0 := by
    simpa [viroField_apply_three] using congrFun hfield 3
  have hy_eq : u 1 = eps0Ye rho betaY c := by
    rw [eps0Ye_def, eq_div_iff (mul_pos hrho hbetaY).ne']
    linarith [(mul_eq_zero.mp h3).resolve_left (hu 3).ne']
  have h0' : u 0 * (lam * (1 - (u 0 + u 1)) - beta * u 2) = 0 := by linear_combination h0
  have h0'' : lam * (1 - (u 0 + u 1)) = beta * u 2 := by
    linarith [(mul_eq_zero.mp h0').resolve_left (hu 0).ne']
  have hpos : 0 < lam * (1 - (u 0 + u 1)) := by rw [h0'']; exact mul_pos hbeta (hu 2)
  have hlt : u 0 + u 1 < 1 := by linarith [(mul_pos_iff_of_pos_left hlam).mp hpos]
  linarith [hu 0, hy_eq, hye]

/-- Exact characterization of interior equilibria in `posOrthant4` for `eps = 0, K = 1, γ = 1`
via the cubic `P(v) = 0` (`bd.tex:194-207`, `inter.tex:4-19`). -/
theorem eps0_interior_equilibrium_iff {lam beta rho betaY b delta betaV c : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hdelta : 0 < delta) (hbetaV : 0 < betaV) (hc : 0 < c) (u : Fin 4 → ℝ) :
    (u ∈ posOrthant4 ∧ viroField lam 1 beta rho betaY 1 b delta betaV c 0 u = 0) ↔
      eps0Ye rho betaY c < 1 ∧ 1 < b ∧ u 1 = eps0Ye rho betaY c ∧
        u 2 ∈ Ioo 0 (eps0VBound lam beta rho betaY b delta c) ∧
        eps0P lam beta rho betaY b delta betaV c (u 2) = 0 ∧
        u = eps0EquilibriumOfV lam beta rho betaY b delta betaV c (u 2) := by
  have hye_pos : 0 < eps0Ye rho betaY c := by rw [eps0Ye_def]; positivity
  constructor
  · rintro ⟨hu, hfield⟩
    rw [mem_posOrthant4_iff] at hu
    have hx := hu 0; have hy := hu 1; have hv := hu 2; have hz := hu 3
    have h0 : lam * u 0 * (1 - (u 0 + u 1)) - beta * u 0 * u 2 = 0 := by
      simpa [viroField_apply_zero] using congrFun hfield 0
    have h1 : beta * u 0 * u 2 - u 1 - betaY * u 1 * u 3 = 0 := by
      simpa [viroField_apply_one] using congrFun hfield 1
    have h2 : b * u 1 - beta * u 0 * u 2 - delta * u 2 - betaV * u 2 * u 3 = 0 := by
      simpa [viroField_apply_two] using congrFun hfield 2
    have h3 : u 3 * (rho * betaY * u 1 - c) = 0 := by
      simpa [viroField_apply_three] using congrFun hfield 3
    have hy_eq : u 1 = eps0Ye rho betaY c := by
      rw [eps0Ye_def, eq_div_iff (mul_pos hrho hbetaY).ne']
      linarith [(mul_eq_zero.mp h3).resolve_left hz.ne']
    have h0' : lam * (1 - (u 0 + eps0Ye rho betaY c)) = beta * u 2 := by
      have hm : u 0 * (lam * (1 - (u 0 + eps0Ye rho betaY c)) - beta * u 2) = 0 := by
        rw [← hy_eq]; linear_combination h0
      linarith [(mul_eq_zero.mp hm).resolve_left hx.ne']
    have hx_eq : u 0 = eps0H lam beta rho betaY c (u 2) := by
      rw [eps0H_apply]; field_simp [hlam.ne']; linarith
    have hye_lt : eps0Ye rho betaY c < 1 := by
      have hpos : 0 < lam * (1 - (u 0 + eps0Ye rho betaY c)) := by
        rw [h0']; exact mul_pos hbeta hv
      linarith [(mul_pos_iff_of_pos_left hlam).mp hpos]
    have hv_lt1 : u 2 < lam / beta * (1 - eps0Ye rho betaY c) := by
      have hpos : 0 < 1 - eps0Ye rho betaY c - u 2 * beta / lam := by
        rw [← eps0H_apply, ← hx_eq]; exact hx
      have hvb : beta * u 2 < lam * (1 - eps0Ye rho betaY c) := by
        have hmul := mul_pos hlam hpos
        have heq : lam * (1 - eps0Ye rho betaY c - u 2 * beta / lam) =
            lam * (1 - eps0Ye rho betaY c) - beta * u 2 := by field_simp [hlam.ne']
        linarith
      have heq2 : beta * (lam / beta * (1 - eps0Ye rho betaY c)) =
          lam * (1 - eps0Ye rho betaY c) := by field_simp [hbeta.ne']
      exact (mul_lt_mul_iff_left₀ hbeta).mp (by linarith)
    have hg_pos : 0 < eps0G rho betaY betaV c (u 2) := by rw [eps0G_apply]; positivity
    have hsum : eps0F rho betaY b delta c (u 2) = u 3 * eps0G rho betaY betaV c (u 2) := by
      rw [eps0F_apply, eps0G_apply, ← hy_eq]; linear_combination h1 + h2
    have hz_eq : u 3 = eps0F rho betaY b delta c (u 2) / eps0G rho betaY betaV c (u 2) :=
      eq_div_of_mul_eq hg_pos.ne' hsum.symm
    have hf_pos : 0 < eps0F rho betaY b delta c (u 2) := by rw [hsum]; exact mul_pos hz hg_pos
    have hb_gt : 1 < b := by
      have : 0 < eps0Ye rho betaY c * (b - 1) := by
        rw [eps0F_apply] at hf_pos; nlinarith [mul_pos hv hdelta]
      linarith [(mul_pos_iff_of_pos_left hye_pos).mp this]
    have hv_lt2 : u 2 < eps0Ye rho betaY c * (b - 1) / delta := by
      rw [eps0F_apply] at hf_pos; rw [lt_div_iff₀ hdelta]; linarith
    have hrat := eps0_rational_identity (lam := lam) (beta := beta) (rho := rho) (betaY := betaY)
      (b := b) (delta := delta) (betaV := betaV) (c := c) (v := u 2)
      hlam.ne' hbeta.ne' hrho.ne' hbetaY.ne' hbetaV.ne' hg_pos.ne'
    have hrat0 : u 2 * beta * eps0H lam beta rho betaY c (u 2) -
        eps0Ye rho betaY c * (1 + betaY * eps0F rho betaY b delta c (u 2) /
          eps0G rho betaY betaV c (u 2)) = 0 := by
      rw [mul_div_assoc, ← hx_eq, ← hz_eq, ← hy_eq]; linear_combination h1
    rw [hrat0] at hrat
    have hP0 : eps0P lam beta rho betaY b delta betaV c (u 2) = 0 := by
      have hnum : -(beta ^ 2 * betaV / lam) *
          eps0P lam beta rho betaY b delta betaV c (u 2) = 0 :=
        (div_eq_zero_iff.mp hrat.symm).resolve_right hg_pos.ne'
      exact (mul_eq_zero.mp hnum).resolve_left (neg_ne_zero.mpr (by positivity))
    refine ⟨hye_lt, hb_gt, hy_eq, ⟨hv, lt_min hv_lt1 hv_lt2⟩, hP0, ?_⟩
    ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [hx_eq, hy_eq, hz_eq]
  · rintro ⟨_, _, _, hv_mem, hP0, hu_eq⟩
    set v := u 2
    have hv : 0 < v := hv_mem.1
    have hv1 : v < lam / beta * (1 - eps0Ye rho betaY c) := hv_mem.2.trans_le (min_le_left _ _)
    have hv2 : v < eps0Ye rho betaY c * (b - 1) / delta := hv_mem.2.trans_le (min_le_right _ _)
    have hx_pos : 0 < eps0H lam beta rho betaY c v := by
      rw [eps0H_apply]
      have hvb : v * beta < lam * (1 - eps0Ye rho betaY c) := by
        calc v * beta < (lam / beta * (1 - eps0Ye rho betaY c)) * beta :=
              mul_lt_mul_of_pos_right hv1 hbeta
          _ = lam * (1 - eps0Ye rho betaY c) := by field_simp [hbeta.ne']
      rw [sub_pos, div_lt_iff₀ hlam]; linarith
    have hf_pos : 0 < eps0F rho betaY b delta c v := by
      rw [eps0F_apply]; linarith [(lt_div_iff₀ hdelta).mp hv2]
    have hg_pos : 0 < eps0G rho betaY betaV c v := by rw [eps0G_apply]; positivity
    have hrat := eps0_rational_identity (lam := lam) (beta := beta) (rho := rho) (betaY := betaY)
      (b := b) (delta := delta) (betaV := betaV) (c := c) (v := v)
      hlam.ne' hbeta.ne' hrho.ne' hbetaY.ne' hbetaV.ne' hg_pos.ne'
    rw [hP0, mul_zero, zero_div] at hrat
    refine ⟨mem_posOrthant4_iff.mpr fun i ↦ ?_, ?_⟩
    · rw [hu_eq]
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · simpa using hx_pos
      · simpa using hye_pos
      · simpa using hv
      · simpa using div_pos hf_pos hg_pos
    · rw [hu_eq]; ext i
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · simp only [viroField_apply_zero, eps0EquilibriumOfV_apply_zero,
          eps0EquilibriumOfV_apply_one, eps0EquilibriumOfV_apply_two, eps0H_apply, div_one,
          Pi.zero_apply]
        field_simp [hlam.ne']; ring
      · simp only [viroField_apply_one, eps0EquilibriumOfV_apply_zero,
          eps0EquilibriumOfV_apply_one, eps0EquilibriumOfV_apply_two,
          eps0EquilibriumOfV_apply_three, Pi.zero_apply]
        linear_combination hrat
      · simp only [viroField_apply_two, eps0EquilibriumOfV_apply_zero,
          eps0EquilibriumOfV_apply_one, eps0EquilibriumOfV_apply_two,
          eps0EquilibriumOfV_apply_three, Pi.zero_apply]
        have hfg : (eps0Ye rho betaY c * betaY + v * betaV) *
            (eps0F rho betaY b delta c v / eps0G rho betaY betaV c v) =
            eps0Ye rho betaY c * (b - 1) - v * delta := by
          rw [← eps0G_apply, mul_div_cancel₀ _ hg_pos.ne', eps0F_apply]
        have hrat' : v * beta * eps0H lam beta rho betaY c v - eps0Ye rho betaY c -
            eps0Ye rho betaY c * betaY *
              (eps0F rho betaY b delta c v / eps0G rho betaY betaV c v) = 0 := by
          linear_combination hrat
        linear_combination -hrat' - hfg
      · simp only [viroField_apply_three, pow_zero, mul_one, eps0EquilibriumOfV_apply_one,
          eps0EquilibriumOfV_apply_three, eps0Ye_def, Pi.zero_apply]
        field_simp [hrho.ne', hbetaY.ne']; ring

private noncomputable def eps0Poly (lam beta rho betaY b delta betaV c : ℝ) : ℝ[X] :=
  X ^ 3 + C (eps0A2 lam beta rho betaY betaV c) * X ^ 2 +
    C (eps0A1 lam beta rho betaY delta betaV c) * X + C (eps0A0 lam beta rho betaY b betaV c)

private lemma eps0Poly_eval (lam beta rho betaY b delta betaV c v : ℝ) :
    (eps0Poly lam beta rho betaY b delta betaV c).eval v =
      eps0P lam beta rho betaY b delta betaV c v := by
  simp [eps0Poly, eps0P_apply]

private lemma eps0Poly_natDegree (lam beta rho betaY b delta betaV c : ℝ) :
    (eps0Poly lam beta rho betaY b delta betaV c).natDegree = 3 := by
  have hlow :
      (C (eps0A2 lam beta rho betaY betaV c) * X ^ 2 +
        C (eps0A1 lam beta rho betaY delta betaV c) * X +
        C (eps0A0 lam beta rho betaY b betaV c) : ℝ[X]).natDegree <
        (X ^ 3 : ℝ[X]).natDegree := by
    rw [natDegree_X_pow]; compute_degree!
  have hsplit : eps0Poly lam beta rho betaY b delta betaV c =
      X ^ 3 + (C (eps0A2 lam beta rho betaY betaV c) * X ^ 2 +
        C (eps0A1 lam beta rho betaY delta betaV c) * X +
        C (eps0A0 lam beta rho betaY b betaV c)) := by
    dsimp [eps0Poly]; ring
  rw [hsplit, natDegree_add_eq_left_of_natDegree_lt hlow, natDegree_X_pow]

/-- `eps0P` has a negative root when `0 < a_0` (`b > 0`), and at most `2` interior equilibria in
`posOrthant4` (`inter.tex:22-24`). -/
theorem eps0_at_most_two_interior_equilibria
    {lam beta rho betaY b delta betaV c : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hdelta : 0 < delta) (hbetaV : 0 < betaV) (hc : 0 < c) :
    let S : Set (Fin 4 → ℝ) :=
      {u ∈ posOrthant4 | viroField lam 1 beta rho betaY 1 b delta betaV c 0 u = 0}
    (0 < b → ∃ v_neg < (0 : ℝ), eps0P lam beta rho betaY b delta betaV c v_neg = 0) ∧
      S.Finite ∧ S.ncard ≤ 2 := by
  classical
  intro S
  set P := eps0Poly lam beta rho betaY b delta betaV c
  have hdeg : P.natDegree = 3 := eps0Poly_natDegree ..
  have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  have hneg_root :
      0 < b → ∃ v_neg < (0 : ℝ), eps0P lam beta rho betaY b delta betaV c v_neg = 0 := by
    intro hb
    set a2 := eps0A2 lam beta rho betaY betaV c
    set a1 := eps0A1 lam beta rho betaY delta betaV c
    set a0 := eps0A0 lam beta rho betaY b betaV c
    have ha0 : 0 < a0 := by dsimp [a0]; rw [eps0A0_def]; positivity
    set R : ℝ := 1 + |a2| + |a1| + |a0|
    have hR : 1 ≤ R := by linarith [abs_nonneg a2, abs_nonneg a1, abs_nonneg a0]
    have hP0 : 0 < P.eval 0 := by rw [eps0Poly_eval, eps0P_apply]; linarith
    have hPR : P.eval (-R) < 0 := by
      rw [eps0Poly_eval, eps0P_apply]
      have h1 : a2 * (-R) ^ 2 ≤ |a2| * R ^ 2 := by
        rw [neg_sq]; exact mul_le_mul_of_nonneg_right (le_abs_self a2) (sq_nonneg R)
      have h2 : a1 * (-R) ≤ |a1| * R := by
        have := neg_abs_le a1
        nlinarith [hR]
      have h3 : |a1| * R ≤ |a1| * R ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg a1)
      have h4 : a0 ≤ |a0| * R ^ 2 := (le_abs_self a0).trans
        (le_mul_of_one_le_right (abs_nonneg a0) (by nlinarith))
      nlinarith [sq_nonneg R]
    obtain ⟨v_neg, hv_mem, hv_root⟩ := intermediate_value_Icc (by linarith : -R ≤ 0)
      P.continuous.continuousOn ⟨hPR.le, hP0.le⟩
    have hv_lt : v_neg < 0 := lt_of_le_of_ne hv_mem.2 fun h0 ↦ by
      subst h0; dsimp at hv_root; linarith
    exact ⟨v_neg, hv_lt, by rwa [← eps0Poly_eval]⟩
  refine ⟨hneg_root, ?_⟩
  by_cases hcond : eps0Ye rho betaY c < 1 ∧ 1 < b
  · obtain ⟨v_neg, hv_neg, hP_neg⟩ := hneg_root (zero_lt_one.trans hcond.2)
    have hv_mem_roots : v_neg ∈ P.roots := by
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, eps0Poly_eval]; exact hP_neg
    let R := (P.roots.erase v_neg).toFinset.filter
      (fun v ↦ 0 < v ∧ v < eps0VBound lam beta rho betaY b delta c)
    have hR_card : R.card ≤ 2 := by
      have hsub : R.card ≤ (P.roots.erase v_neg).toFinset.card := Finset.card_filter_le _ _
      have hts := Multiset.toFinset_card_le (P.roots.erase v_neg)
      have her := Multiset.card_erase_add_one hv_mem_roots
      have hcr : P.roots.card ≤ 3 := (Polynomial.card_roots' P).trans hdeg.le
      omega
    let F := R.image (eps0EquilibriumOfV lam beta rho betaY b delta betaV c)
    have hF_eq : (F : Set (Fin 4 → ℝ)) = S := by
      ext u; rw [Finset.mem_coe, Finset.mem_image]; constructor
      · rintro ⟨v, hvR, rfl⟩
        have hv_f := Finset.mem_filter.mp hvR
        have hv_root : eps0P lam beta rho betaY b delta betaV c v = 0 := by
          rw [← eps0Poly_eval]
          exact (Polynomial.mem_roots hP_ne).mp
            (Multiset.mem_of_mem_erase (Multiset.mem_toFinset.mp hv_f.1))
        exact (eps0_interior_equilibrium_iff hlam hbeta hrho hbetaY hdelta hbetaV hc _).mpr
          ⟨hcond.1, hcond.2, rfl, hv_f.2, hv_root, rfl⟩
      · intro huS
        obtain ⟨_, _, _, hv_mem, hP0, hu_eq⟩ :=
          (eps0_interior_equilibrium_iff hlam hbeta hrho hbetaY hdelta hbetaV hc u).mp huS
        have hne : u 2 ≠ v_neg := by linarith [hv_mem.1]
        have hu_roots : u 2 ∈ P.roots := by
          rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, eps0Poly_eval]; exact hP0
        refine ⟨u 2, Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr ((Multiset.mem_erase_of_ne hne).mpr hu_roots),
            hv_mem⟩, hu_eq.symm⟩
    rw [← hF_eq]
    exact ⟨F.finite_toSet, (Set.ncard_coe_finset F).trans_le (Finset.card_image_le.trans hR_card)⟩
  · have hS_empty : S = ∅ := by
      ext u; simp only [Set.mem_empty_iff_false, iff_false]; intro huS
      have h := (eps0_interior_equilibrium_iff hlam hbeta hrho hbetaY hdelta hbetaV hc u).mp huS
      exact hcond ⟨h.1, h.2.1⟩
    exact ⟨hS_empty ▸ Set.finite_empty, by simp [hS_empty]⟩

/-- Sign-change bound (`inter.tex:23`, corrected for `eps0A2`): any positive root of `eps0P` (and
in particular having two interior equilibria) requires `eps0A2 < 0 ∨ eps0A1 < 0`, yielding the
upper bound `y_e < max (λ / (β β_y / β_v + λ)) (b_0 - β_v / (β β_y))`. -/
theorem eps0_sign_changes_bound {lam beta rho betaY b delta betaV c : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hbetaV : 0 < betaV) (hc : 0 < c) (hb : 0 ≤ b)
    (hpos : ∃ v > (0 : ℝ), eps0P lam beta rho betaY b delta betaV c v = 0) :
    (eps0A2 lam beta rho betaY betaV c < 0 ∨ eps0A1 lam beta rho betaY delta betaV c < 0) ∧
      eps0Ye rho betaY c <
        max (lam / (beta * betaY / betaV + lam))
          (bCrit 1 beta delta - betaV / (beta * betaY)) := by
  obtain ⟨v, hv_pos, hv_root⟩ := hpos
  have ha0_nn : 0 ≤ eps0A0 lam beta rho betaY b betaV c := by rw [eps0A0_def]; positivity
  have hsign : eps0A2 lam beta rho betaY betaV c < 0 ∨
      eps0A1 lam beta rho betaY delta betaV c < 0 := by
    by_contra hnot
    push Not at hnot
    rw [eps0P_apply] at hv_root
    nlinarith [pow_pos hv_pos 3, mul_nonneg hnot.1 (sq_nonneg v), mul_nonneg hnot.2 hv_pos.le]
  refine ⟨hsign, ?_⟩
  rcases hsign with ha2 | ha1
  · refine lt_max_of_lt_left ?_
    rw [eps0A2_def] at ha2
    have hmul : (eps0Ye rho betaY c * (betaY / betaV) -
        (lam / beta) * (1 - eps0Ye rho betaY c)) * (beta * betaV) < 0 :=
      mul_neg_of_neg_of_pos ha2 (mul_pos hbeta hbetaV)
    have hden : 0 < beta * betaY / betaV + lam := by positivity
    have hmul2 : eps0Ye rho betaY c * (beta * betaY + lam * betaV) < lam * betaV := by
      have hid : (eps0Ye rho betaY c * (betaY / betaV) -
          (lam / beta) * (1 - eps0Ye rho betaY c)) * (beta * betaV) =
          eps0Ye rho betaY c * (beta * betaY + lam * betaV) - lam * betaV := by
        field_simp [hbeta.ne', hbetaV.ne']; ring
      linarith
    rw [lt_div_iff₀ hden]
    have hdiv : eps0Ye rho betaY c * (beta * betaY / betaV + lam) =
        (eps0Ye rho betaY c * (beta * betaY + lam * betaV)) / betaV := by
      field_simp [hbetaV.ne']
    rw [hdiv, div_lt_iff₀ hbetaV]; linarith
  · refine lt_max_of_lt_right ?_
    rw [eps0A1_def] at ha1
    have hpre : 0 < (lam / beta ^ 2) * eps0Ye rho betaY c := by
      rw [eps0Ye_def]; positivity
    have hfac : 1 + (beta * betaY / betaV) * (eps0Ye rho betaY c - bCrit 1 beta delta) < 0 :=
      neg_of_mul_neg_right ha1 hpre.le
    have hby : 0 < beta * betaY / betaV := by positivity
    have hsub : eps0Ye rho betaY c - bCrit 1 beta delta < -(betaV / (beta * betaY)) := by
      rw [← mul_lt_mul_iff_left₀ hby]
      have h1 : (beta * betaY / betaV) * -(betaV / (beta * betaY)) = -1 := by
        field_simp [hbeta.ne', hbetaY.ne', hbetaV.ne']
      linarith
    linarith

/-- Cubic discriminant `Dis(b)` of the monic interior-equilibrium polynomial `eps0P`
(`inter.tex:24-28`). -/
noncomputable def eps0Dis (lam beta rho betaY b delta betaV c : ℝ) : ℝ :=
  (⟨1, eps0A2 lam beta rho betaY betaV c, eps0A1 lam beta rho betaY delta betaV c,
    eps0A0 lam beta rho betaY b betaV c⟩ : Cubic ℝ).discr

theorem eps0Dis_def (lam beta rho betaY b delta betaV c : ℝ) :
    eps0Dis lam beta rho betaY b delta betaV c =
      (⟨1, eps0A2 lam beta rho betaY betaV c, eps0A1 lam beta rho betaY delta betaV c,
        eps0A0 lam beta rho betaY b betaV c⟩ : Cubic ℝ).discr := by rfl

/-- Radicand factor inside `2 √(β^2 s^2 β_y^2 Q_rad^3)` (`inter.tex:26`). -/
def eps0DisRadicand (lam beta rho betaY delta betaV c : ℝ) : ℝ :=
  let s := rho * betaY;
  beta ^ 2 * c ^ 2 * betaY ^ 2 + lam * betaV ^ 2 * (lam * (c - s) ^ 2 - 3 * c * s) +
    c * lam * betaV * betaY * (s * (beta + 3 * delta) - beta * c)

theorem eps0DisRadicand_def (lam beta rho betaY delta betaV c : ℝ) :
    eps0DisRadicand lam beta rho betaY delta betaV c =
      let s := rho * betaY;
      beta ^ 2 * c ^ 2 * betaY ^ 2 + lam * betaV ^ 2 * (lam * (c - s) ^ 2 - 3 * c * s) +
        c * lam * betaV * betaY * (s * (beta + 3 * delta) - beta * c) := by rfl

/-- Linear offset `lin` in `den * b - lin` for `Dis(b)` (`inter.tex:27-28`). -/
def eps0DisLin (lam beta rho betaY delta betaV c : ℝ) : ℝ :=
  let s := rho * betaY;
  (-beta) * s * betaY * (lam * (c - s) * betaV + beta * c * betaY) *
    (2 * beta ^ 2 * c ^ 2 * betaY ^ 2 + lam * betaV ^ 2 * (2 * lam * (c - s) ^ 2 - 9 * c * s) +
      c * lam * betaV * betaY * (-5 * beta * c + 5 * beta * s + 9 * delta * s))

theorem eps0DisLin_def (lam beta rho betaY delta betaV c : ℝ) :
    eps0DisLin lam beta rho betaY delta betaV c =
      let s := rho * betaY;
      (-beta) * s * betaY * (lam * (c - s) * betaV + beta * c * betaY) *
        (2 * beta ^ 2 * c ^ 2 * betaY ^ 2 +
          lam * betaV ^ 2 * (2 * lam * (c - s) ^ 2 - 9 * c * s) +
          c * lam * betaV * betaY * (-5 * beta * c + 5 * beta * s + 9 * delta * s)) := by rfl

/-- Common denominator `27 β^2 c^2 λ s^2 β_v^2 β_y^2` for the `Dis(b) = 0` roots
(`inter.tex:26`). -/
def eps0DisDenom (lam beta rho betaY betaV c : ℝ) : ℝ :=
  27 * beta ^ 2 * c ^ 2 * lam * (rho * betaY) ^ 2 * betaV ^ 2 * betaY ^ 2

theorem eps0DisDenom_def (lam beta rho betaY betaV c : ℝ) :
    eps0DisDenom lam beta rho betaY betaV c =
      27 * beta ^ 2 * c ^ 2 * lam * (rho * betaY) ^ 2 * betaV ^ 2 * betaY ^ 2 := by rfl

/-- Exact rational syzygy expressing `eps0Dis` as a difference of squares in `b`. -/
theorem eps0Dis_eq {lam beta rho betaY b delta betaV c : ℝ}
    (hbeta : beta ≠ 0) (hrho : rho ≠ 0) (hbetaY : betaY ≠ 0) (hbetaV : betaV ≠ 0) :
    eps0Dis lam beta rho betaY b delta betaV c =
      (4 * beta ^ 2 * (rho * betaY) ^ 2 * betaY ^ 2 *
          eps0DisRadicand lam beta rho betaY delta betaV c ^ 3 -
        (eps0DisDenom lam beta rho betaY betaV c * b -
          eps0DisLin lam beta rho betaY delta betaV c) ^ 2) /
        (27 * beta ^ 8 * betaV ^ 6 * betaY ^ 2 * (rho * betaY) ^ 8) := by
  set s := rho * betaY
  set M := beta * betaV * s
  set A := beta * c * betaY + lam * betaV * (c - s)
  set B := c * lam * betaV * (betaV * s + betaY * (beta * (c - s) - delta * s))
  set C := b * beta * betaV ^ 2 * c ^ 2 * lam * betaY * s
  have hs : s ≠ 0 := mul_ne_zero hrho hbetaY
  have hM : M ≠ 0 := mul_ne_zero (mul_ne_zero hbeta hbetaV) hs
  have hK : beta * s * betaY ≠ 0 := mul_ne_zero (mul_ne_zero hbeta hs) hbetaY
  have hA2 : eps0A2 lam beta rho betaY betaV c = A / M := by
    rw [eps0A2_def, eps0Ye_def]; dsimp [A, M, s]; field_simp [hbeta, hs, hbetaV]; ring
  have hA1 : eps0A1 lam beta rho betaY delta betaV c = B / M ^ 2 := by
    rw [eps0A1_def, eps0Ye_def, bCrit_def]; dsimp [B, M, s]
    field_simp [hbeta, hs, hbetaV]; ring
  have hA0 : eps0A0 lam beta rho betaY b betaV c = C / M ^ 3 := by
    rw [eps0A0_def]; dsimp [C, M, s]; field_simp [hbeta, hs, hbetaV]
  have hQ : eps0DisRadicand lam beta rho betaY delta betaV c = A ^ 2 - 3 * B := by
    rw [eps0DisRadicand_def]; dsimp [A, B, s]; ring
  have hL : eps0DisLin lam beta rho betaY delta betaV c =
      -beta * s * betaY * A * (2 * A ^ 2 - 9 * B) := by
    rw [eps0DisLin_def]; dsimp [A, B, s]; ring
  have hD : eps0DisDenom lam beta rho betaY betaV c * b = beta * s * betaY * (27 * C) := by
    rw [eps0DisDenom_def]; dsimp [C, s]; ring
  have hden : 27 * beta ^ 8 * betaV ^ 6 * betaY ^ 2 * s ^ 8 =
      27 * (beta * s * betaY) ^ 2 * M ^ 6 := by
    dsimp [M, s]; ring
  rw [eps0Dis_def, Cubic.discr, hA2, hA1, hA0, hQ, hL, hD]
  change (A / M) ^ 2 * (B / M ^ 2) ^ 2 - 4 * 1 * (B / M ^ 2) ^ 3 - 4 * (A / M) ^ 3 * (C / M ^ 3) -
      27 * 1 ^ 2 * (C / M ^ 3) ^ 2 + 18 * 1 * (A / M) * (B / M ^ 2) * (C / M ^ 3) =
    (4 * beta ^ 2 * s ^ 2 * betaY ^ 2 * (A ^ 2 - 3 * B) ^ 3 -
      (beta * s * betaY * (27 * C) - (-beta * s * betaY * A * (2 * A ^ 2 - 9 * B))) ^ 2) /
      (27 * beta ^ 8 * betaV ^ 6 * betaY ^ 2 * s ^ 8)
  rw [hden]; field_simp [hM, hK]; ring

/-- Closed-form characterization of `Dis(b) = 0` (`inter.tex:26-28`, with `(\mp)` on the radical
term and without cubing `β^2 s^2 β_y^2`). -/
theorem eps0_discr_roots_eq {lam beta rho betaY b delta betaV c : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hbetaV : 0 < betaV) (hc : 0 < c) :
    eps0Dis lam beta rho betaY b delta betaV c = 0 ↔
      0 ≤ eps0DisRadicand lam beta rho betaY delta betaV c ∧
        (b = (eps0DisLin lam beta rho betaY delta betaV c -
              2 * beta * (rho * betaY) * betaY *
                Real.sqrt (eps0DisRadicand lam beta rho betaY delta betaV c ^ 3)) /
              eps0DisDenom lam beta rho betaY betaV c ∨
          b = (eps0DisLin lam beta rho betaY delta betaV c +
              2 * beta * (rho * betaY) * betaY *
                Real.sqrt (eps0DisRadicand lam beta rho betaY delta betaV c ^ 3)) /
              eps0DisDenom lam beta rho betaY betaV c) := by
  set Q := eps0DisRadicand lam beta rho betaY delta betaV c
  set L := eps0DisLin lam beta rho betaY delta betaV c
  set D := eps0DisDenom lam beta rho betaY betaV c
  have hD_pos : 0 < D := by dsimp [D]; rw [eps0DisDenom_def]; positivity
  have hden_pos : 0 < 27 * beta ^ 8 * betaV ^ 6 * betaY ^ 2 * (rho * betaY) ^ 8 := by positivity
  rw [eps0Dis_eq hbeta.ne' hrho.ne' hbetaY.ne' hbetaV.ne', div_eq_zero_iff]
  rw [or_iff_left hden_pos.ne', sub_eq_zero]
  constructor
  · intro heq
    have hQ3_nn : 0 ≤ Q ^ 3 := by
      have hfac : 0 < 4 * beta ^ 2 * (rho * betaY) ^ 2 * betaY ^ 2 := by positivity
      nlinarith [sq_nonneg (D * b - L)]
    have hQ_nn : 0 ≤ Q := by
      by_contra hneg; push Not at hneg
      have : Q ^ 3 < 0 := Odd.pow_neg (by decide) hneg
      linarith
    have hsq : (2 * beta * (rho * betaY) * betaY * Real.sqrt (Q ^ 3)) ^ 2 =
        4 * beta ^ 2 * (rho * betaY) ^ 2 * betaY ^ 2 * Q ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (pow_nonneg hQ_nn 3)]; ring
    rw [← hsq] at heq
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ heq.symm with h | h
    · exact ⟨hQ_nn, Or.inr (eq_div_of_mul_eq hD_pos.ne' (by linarith))⟩
    · exact ⟨hQ_nn, Or.inl (eq_div_of_mul_eq hD_pos.ne' (by linarith))⟩
  · rintro ⟨hQ_nn, rfl | rfl⟩
    · have hsq : Real.sqrt (Q ^ 3) ^ 2 = Q ^ 3 := Real.sq_sqrt (pow_nonneg hQ_nn 3)
      have hmul : D * ((L - 2 * beta * (rho * betaY) * betaY * Real.sqrt (Q ^ 3)) / D) - L =
          -(2 * beta * (rho * betaY) * betaY * Real.sqrt (Q ^ 3)) := by
        rw [mul_div_cancel₀ _ hD_pos.ne']; ring
      have hsq2 : (2 * beta * (rho * betaY) * betaY * Real.sqrt (Q ^ 3)) ^ 2 =
          4 * beta ^ 2 * (rho * betaY) ^ 2 * betaY ^ 2 * Q ^ 3 := by
        rw [mul_pow, hsq]; ring
      rw [hmul, neg_sq, hsq2]
    · have hsq : Real.sqrt (Q ^ 3) ^ 2 = Q ^ 3 := Real.sq_sqrt (pow_nonneg hQ_nn 3)
      have hmul : D * ((L + 2 * beta * (rho * betaY) * betaY * Real.sqrt (Q ^ 3)) / D) - L =
          2 * beta * (rho * betaY) * betaY * Real.sqrt (Q ^ 3) := by
        rw [mul_div_cancel₀ _ hD_pos.ne']; ring
      have hsq2 : (2 * beta * (rho * betaY) * betaY * Real.sqrt (Q ^ 3)) ^ 2 =
          4 * beta ^ 2 * (rho * betaY) ^ 2 * betaY ^ 2 * Q ^ 3 := by
        rw [mul_pow, hsq]; ring
      rw [hmul, hsq2]

/-- Literal minus branch of `inter.tex:26-28` placing `(-)` outside `[2 √(...) + lin]`. -/
noncomputable def eps0DisMinusPaperLiteral (lam beta rho betaY delta betaV c : ℝ) : ℝ :=
  -(2 * beta * (rho * betaY) * betaY *
      Real.sqrt (eps0DisRadicand lam beta rho betaY delta betaV c ^ 3) +
    eps0DisLin lam beta rho betaY delta betaV c) /
    eps0DisDenom lam beta rho betaY betaV c

theorem eps0DisMinusPaperLiteral_def (lam beta rho betaY delta betaV c : ℝ) :
    eps0DisMinusPaperLiteral lam beta rho betaY delta betaV c =
      -(2 * beta * (rho * betaY) * betaY *
          Real.sqrt (eps0DisRadicand lam beta rho betaY delta betaV c ^ 3) +
        eps0DisLin lam beta rho betaY delta betaV c) /
        eps0DisDenom lam beta rho betaY betaV c := by rfl

/-! ### 2. Stability of `E_*` when `ε = 0` (`inter.tex:37-61`, Lemma `l:lst0`) -/

private lemma viroField_viroEStar_epsZero {lam beta rho betaY b delta betaV c : ℝ}
    (hbeta : beta ≠ 0) (hb : b - 1 ≠ 0) (hden : (b - 1) * beta + delta * lam ≠ 0) :
    viroField lam 1 beta rho betaY 1 b delta betaV c 0 (viroEStar lam 1 beta 1 b delta) = 0 := by
  have h3 := viralField3_viralEStar (lam := lam) (K := 1) (beta := beta) (gamma := 1)
    (b := b) (delta := delta) one_ne_zero hbeta hb (by simpa [mul_comm] using hden)
  ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl
  · simpa [viroField_apply_zero, viralField3_apply_zero] using congrFun h3 0
  · simpa [viroField_apply_one, viralField3_apply_one] using congrFun h3 1
  · simpa [viroField_apply_two, viralField3_apply_two] using congrFun h3 2
  · simp [viroField_apply_three]

private lemma not_isLyapunovStable_of_unstable4 {f : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    {S : Set (Fin 4 → ℝ)} {x₀ : Fin 4 → ℝ} (h : ODE.IsLocalUnstableOn f S x₀) :
    ¬ ODE.IsLyapunovStable f x₀ := by
  rw [← ODE.isLocalLyapunovStableOn_iff_isLyapunovStable_of_isOpen isOpen_univ (mem_univ _)]
  exact ODE.not_isLocalLyapunovStableOn_of_isLocalUnstableOn (h.mono_domain (subset_univ _))

private lemma isLocalUnstableOn_of_not_isLyapunovStable_of_isOpen4 {f : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    {Ω : Set (Fin 4 → ℝ)} {x₀ : Fin 4 → ℝ} (hΩ : IsOpen Ω) (hx₀ : x₀ ∈ Ω) (hf0 : f x₀ = 0)
    (hnot : ¬ ODE.IsLyapunovStable f x₀) : ODE.IsLocalUnstableOn f Ω x₀ := by
  rw [← ODE.isLocalLyapunovStableOn_iff_isLyapunovStable_of_isOpen hΩ hx₀,
    ODE.isLocalLyapunovStableOn_iff] at hnot
  simp only [not_and, not_forall, not_exists, not_lt] at hnot
  obtain ⟨ε, hε, hex⟩ := hnot hx₀ hf0
  refine ⟨hx₀, hf0, ε, hε, fun δ hδ ↦ ?_⟩
  obtain ⟨_, _, x, hx, h0, t, ht, hge⟩ := hex δ hδ
  exact ⟨t, ht.1, x, hx.restrict_Icc ht.1 ht.2, h0, hge⟩

private lemma isLocalAsympStableOn_of_isLocallyAsymptoticallyStable {f : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    {Ω : Set (Fin 4 → ℝ)} {x₀ : Fin 4 → ℝ} (hx₀ : x₀ ∈ Ω)
    (h : ODE.IsLocallyAsymptoticallyStable f x₀) : ODE.IsLocalAsympStableOn f Ω x₀ := by
  obtain ⟨hlyap, δ, hδ, hattr⟩ := h
  refine ⟨⟨hx₀, hlyap.1, fun ε hε ↦ ?_⟩, δ, hδ, fun x hx h0 ↦
    hattr x (hx.mono_domain (subset_univ _)) h0⟩
  obtain ⟨δ₁, hδ₁, hstay⟩ := hlyap.2 ε hε
  exact ⟨δ₁, hδ₁, fun T hT x hx h0 t ht ↦ hstay T hT x (hx.mono_domain (subset_univ _)) h0 t ht⟩

/-- Block-diagonal characteristic polynomial factorization of `viroJacobian` at `viroEStar` for
`ε = 0, K = 1, γ = 1` (`bd.tex:149-154`, `inter.tex:49`). -/
theorem viroJacobian_viroEStar_epsZero_charpoly (lam beta rho betaY b delta betaV c : ℝ) :
    (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0
        (viroEStar lam 1 beta 1 b delta)).charpoly =
      (X - C (rho * betaY * viroEStar lam 1 beta 1 b delta 1 - c)) *
        (viralJacobian3 lam 1 beta 1 b delta (viralEStar lam 1 beta 1 b delta)).charpoly := by
  set J4 := viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0 (viroEStar lam 1 beta 1 b delta)
  set J3 := viralJacobian3 lam 1 beta 1 b delta (viralEStar lam 1 beta 1 b delta)
  set d := rho * betaY * viroEStar lam 1 beta 1 b delta 1 - c
  have h00 : J4 0 0 = J3 0 0 := by simp [J4, J3]
  have h01 : J4 0 1 = J3 0 1 := by simp [J4, J3]
  have h02 : J4 0 2 = J3 0 2 := by simp [J4, J3]
  have h03 : J4 0 3 = 0 := by simp [J4]
  have h10 : J4 1 0 = J3 1 0 := by simp [J4, J3]
  have h11 : J4 1 1 = J3 1 1 := by simp [J4, J3]
  have h12 : J4 1 2 = J3 1 2 := by simp [J4, J3]
  have h20 : J4 2 0 = J3 2 0 := by simp [J4, J3]
  have h21 : J4 2 1 = J3 2 1 := by simp [J4, J3]
  have h22 : J4 2 2 = J3 2 2 := by simp [J4, J3]
  have h30 : J4 3 0 = 0 := by simp [J4]
  have h31 : J4 3 1 = 0 := by simp [J4]
  have h32 : J4 3 2 = 0 := by simp [J4]
  have h33 : J4 3 3 = d := by simp [J4, d]
  rw [Matrix.charpoly_fin_four_eq, Matrix.trace_fin_four, Matrix.det_fin_four_quartic_routh_hurwitz,
    Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
  rw [h00, h01, h02, h03, h10, h11, h12, h20, h21, h22, h30, h31, h32, h33]
  simp only [map_add, map_sub, map_mul, map_zero]
  ring

/-- Hurwitz stability equivalence for `J_4(E_*)` when `ε = 0, K = 1, γ = 1` (`inter.tex:42-49`). -/
theorem isHurwitzStable_viroJacobian_viroEStar_epsZero_iff
    {lam beta rho betaY delta betaV c b_H b : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hdelta : 0 < delta) (hbH0 : bCrit 1 beta delta < b_H) (hbH : viral3Phi lam beta delta b_H = 0)
    (hb1 : 1 < b) :
    (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0
        (viroEStar lam 1 beta 1 b delta)).IsHurwitzStable ↔
      b ∈ Ioo (bCrit 1 beta delta) b_H ∧
        viralEStar lam 1 beta 1 b delta 1 < eps0Ye rho betaY c := by
  set J4 := viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0 (viroEStar lam 1 beta 1 b delta)
  set J3 := viralJacobian3 lam 1 beta 1 b delta (viralEStar lam 1 beta 1 b delta)
  set d := rho * betaY * viroEStar lam 1 beta 1 b delta 1 - c
  have hchar := viroJacobian_viroEStar_epsZero_charpoly lam beta rho betaY b delta betaV c
  have hsub : J4.IsHurwitzStable ↔ d < 0 ∧ J3.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff, Matrix.isHurwitzStable_iff, hchar]
    constructor
    · intro hall
      refine ⟨?_, fun z hz ↦ hall z (by rw [map_mul, hz, mul_zero])⟩
      have hd_root : aeval (d : ℂ) ((X - C d) * J3.charpoly) = 0 := by simp
      simpa only [Complex.ofReal_re] using hall (d : ℂ) hd_root
    · rintro ⟨hd, hJ3⟩ z hz
      rw [map_mul, mul_eq_zero, map_sub, aeval_X, aeval_C, sub_eq_zero,
        Complex.coe_algebraMap] at hz
      rcases hz with rfl | hz
      · simpa only [Complex.ofReal_re] using hd
      · exact hJ3 z hz
  have hd_iff : d < 0 ↔ viralEStar lam 1 beta 1 b delta 1 < eps0Ye rho betaY c := by
    dsimp [d]
    rw [viroEStar_apply_one, ← viralEStar_apply_one (K := 1) (gamma := 1), eps0Ye_def, sub_neg,
      lt_div_iff₀ (mul_pos hrho hbetaY)]
    rw [mul_comm (viralEStar lam 1 beta 1 b delta 1) (rho * betaY)]
  rw [hsub, hd_iff, isHurwitzStable_viralJacobian3_viralEStar_iff hlam hbeta hdelta hbH0 hbH hb1]
  exact and_comm

/-- Ratio `y_*(b) / y_e` (`inter.tex:51`). -/
noncomputable def eps0YStarRatio (lam beta b delta rho betaY c : ℝ) : ℝ :=
  viralEStar lam 1 beta 1 b delta 1 / eps0Ye rho betaY c

theorem eps0YStarRatio_def (lam beta b delta rho betaY c : ℝ) :
    eps0YStarRatio lam beta b delta rho betaY c =
      viralEStar lam 1 beta 1 b delta 1 / eps0Ye rho betaY c := by rfl

/-- Literal formula for `y_*(b) / y_e` in `inter.tex:51` using `(1 - R_0)` instead of
`(R_0 - 1)`. -/
noncomputable def eps0YStarRatioPaperLiteral (lam beta b delta rho betaY c : ℝ) : ℝ :=
  delta * lam * (rho * betaY) * (beta + delta) * (1 - basicReprNumber 1 beta b delta) /
    ((b - 1) * beta * c * ((b - 1) * beta + delta * lam))

theorem eps0YStarRatioPaperLiteral_def (lam beta b delta rho betaY c : ℝ) :
    eps0YStarRatioPaperLiteral lam beta b delta rho betaY c =
      delta * lam * (rho * betaY) * (beta + delta) * (1 - basicReprNumber 1 beta b delta) /
        ((b - 1) * beta * c * ((b - 1) * beta + delta * lam)) := by rfl

/-- Repaired formula for `y_*(b) / y_e` using `(R_0 - 1)` (`inter.tex:51`). -/
theorem eps0YStarRatio_eq_repaired {lam beta b delta rho betaY c : ℝ}
    (hbeta : beta ≠ 0) (hc : c ≠ 0) (hb : b - 1 ≠ 0)
    (hden : (b - 1) * beta + delta * lam ≠ 0) (hbd : beta + delta ≠ 0) :
    eps0YStarRatio lam beta b delta rho betaY c =
      delta * lam * (rho * betaY) * (beta + delta) * (basicReprNumber 1 beta b delta - 1) /
        ((b - 1) * beta * c * ((b - 1) * beta + delta * lam)) := by
  have hden' : beta * (b - 1) + lam * delta ≠ 0 := fun h0 ↦ hden (by linear_combination h0)
  simp only [eps0YStarRatio_def, viralEStar_apply_one, eps0Ye_def, basicReprNumber_def, mul_one,
    one_mul]
  rw [show (b - 1) * beta + delta * lam = beta * (b - 1) + lam * delta by ring]
  field_simp [hbeta, hc, hb, hden', hbd]; ring

/-- Discriminant factor `λ (c - ρ β_y)^2 - 4 c (ρ β_y)` inside `\eqref{b12}` (`inter.tex:52`). -/
def eps0CritDiscr (lam rho betaY c : ℝ) : ℝ :=
  lam * (c - rho * betaY) ^ 2 - 4 * c * (rho * betaY)

theorem eps0CritDiscr_def (lam rho betaY c : ℝ) :
    eps0CritDiscr lam rho betaY c = lam * (c - rho * betaY) ^ 2 - 4 * c * (rho * betaY) := by rfl

/-- Lower stability switch threshold `b_1` of `\eqref{b12}` (`inter.tex:52`). -/
noncomputable def eps0B1 (lam beta rho betaY delta c : ℝ) : ℝ :=
  (2 * beta * c - delta * lam * (c - rho * betaY) -
      delta * Real.sqrt (lam * eps0CritDiscr lam rho betaY c)) /
    (2 * beta * c)

theorem eps0B1_def (lam beta rho betaY delta c : ℝ) :
    eps0B1 lam beta rho betaY delta c =
      (2 * beta * c - delta * lam * (c - rho * betaY) -
          delta * Real.sqrt (lam * eps0CritDiscr lam rho betaY c)) /
        (2 * beta * c) := by rfl

/-- Upper stability switch threshold `b_2` of `\eqref{b12}` (`inter.tex:52`). -/
noncomputable def eps0B2 (lam beta rho betaY delta c : ℝ) : ℝ :=
  (2 * beta * c - delta * lam * (c - rho * betaY) +
      delta * Real.sqrt (lam * eps0CritDiscr lam rho betaY c)) /
    (2 * beta * c)

theorem eps0B2_def (lam beta rho betaY delta c : ℝ) :
    eps0B2 lam beta rho betaY delta c =
      (2 * beta * c - delta * lam * (c - rho * betaY) +
          delta * Real.sqrt (lam * eps0CritDiscr lam rho betaY c)) /
        (2 * beta * c) := by rfl

private lemma eps0_one_sub_yStar_div_ye_eq {lam beta rho betaY b delta c : ℝ}
    (hbeta : beta ≠ 0) (hc : c ≠ 0) (hb : b - 1 ≠ 0)
    (hden : (b - 1) * beta + delta * lam ≠ 0) :
    1 - viralEStar lam 1 beta 1 b delta 1 / eps0Ye rho betaY c =
      (beta ^ 2 * c * (b - 1) ^ 2 + delta * lam * beta * (c - rho * betaY) * (b - 1) +
          delta ^ 2 * lam * (rho * betaY)) /
        (beta * c * (b - 1) * ((b - 1) * beta + delta * lam)) := by
  have hden' : beta * (b - 1) + lam * delta ≠ 0 := fun h0 ↦ hden (by linear_combination h0)
  simp only [viralEStar_apply_one, eps0Ye_def, one_mul, mul_one]
  rw [show (b - 1) * beta + delta * lam = beta * (b - 1) + lam * delta by ring]
  field_simp [hbeta, hc, hb, hden']; ring

/-- Trichotomy comparison between `y_*(b)` and `y_e` via the sign of the quadratic in `b - 1`
(`inter.tex:51-52`). -/
theorem eps0_yStar_cmp_ye_iff_quadratic {lam beta rho betaY b delta c : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hdelta : 0 < delta) (hc : 0 < c) (hb : bCrit 1 beta delta < b) :
    let Q := beta ^ 2 * c * (b - 1) ^ 2 + delta * lam * beta * (c - rho * betaY) * (b - 1) +
      delta ^ 2 * lam * (rho * betaY)
    (viralEStar lam 1 beta 1 b delta 1 < eps0Ye rho betaY c ↔ 0 < Q) ∧
      (eps0Ye rho betaY c < viralEStar lam 1 beta 1 b delta 1 ↔ Q < 0) ∧
      (viralEStar lam 1 beta 1 b delta 1 = eps0Ye rho betaY c ↔ Q = 0) := by
  have hb1 : 0 < b - 1 := by have := one_lt_bCrit one_pos hbeta hdelta; linarith
  have hden : 0 < (b - 1) * beta + delta * lam := by positivity
  have hden2 : 0 < beta * c * (b - 1) * ((b - 1) * beta + delta * lam) := by positivity
  have hye : 0 < eps0Ye rho betaY c := by rw [eps0Ye_def]; positivity
  have hid := eps0_one_sub_yStar_div_ye_eq (lam := lam) (rho := rho) (betaY := betaY)
    (delta := delta) hbeta.ne' hc.ne' hb1.ne' hden.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [← div_lt_one hye, ← sub_pos, hid, div_pos_iff_of_pos_right hden2]
  · rw [← one_lt_div hye, ← sub_neg, hid, div_lt_iff₀ hden2, zero_mul]
  · rw [← div_eq_one_iff_eq hye.ne', eq_comm, ← sub_eq_zero, hid, div_eq_zero_iff,
      or_iff_left hden2.ne']

/-- Quadratic characterization of `y_*(b) < y_e` (`inter.tex:51-52`). -/
theorem eps0_yStar_lt_ye_iff_quadratic {lam beta rho betaY b delta c : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hdelta : 0 < delta) (hc : 0 < c) (hb : bCrit 1 beta delta < b) :
    viralEStar lam 1 beta 1 b delta 1 < eps0Ye rho betaY c ↔
      0 < beta ^ 2 * c * (b - 1) ^ 2 + delta * lam * beta * (c - rho * betaY) * (b - 1) +
        delta ^ 2 * lam * (rho * betaY) :=
  (eps0_yStar_cmp_ye_iff_quadratic hlam hbeta hrho hbetaY hdelta hc hb).1

private lemma eps0_critQuad_pos_of_critDiscr_neg {lam beta rho betaY b delta c : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hdelta : 0 < delta) (hc : 0 < c)
    (hdisc : eps0CritDiscr lam rho betaY c < 0) :
    0 < beta ^ 2 * c * (b - 1) ^ 2 + delta * lam * beta * (c - rho * betaY) * (b - 1) +
      delta ^ 2 * lam * (rho * betaY) := by
  have hfac : 0 < 4 * beta ^ 2 * c := by positivity
  have h4 : 0 < 4 * beta ^ 2 * c * (beta ^ 2 * c * (b - 1) ^ 2 +
      delta * lam * beta * (c - rho * betaY) * (b - 1) + delta ^ 2 * lam * (rho * betaY)) := by
    have hid : 4 * beta ^ 2 * c * (beta ^ 2 * c * (b - 1) ^ 2 +
        delta * lam * beta * (c - rho * betaY) * (b - 1) + delta ^ 2 * lam * (rho * betaY)) =
        (2 * beta ^ 2 * c * (b - 1) + delta * lam * beta * (c - rho * betaY)) ^ 2 +
          beta ^ 2 * delta ^ 2 * lam * (-eps0CritDiscr lam rho betaY c) := by
      rw [eps0CritDiscr_def]; ring
    rw [hid]
    have hpos : 0 < beta ^ 2 * delta ^ 2 * lam * (-eps0CritDiscr lam rho betaY c) := by
      have : 0 < -eps0CritDiscr lam rho betaY c := by linarith
      positivity
    nlinarith [sq_nonneg (2 * beta ^ 2 * c * (b - 1) + delta * lam * beta * (c - rho * betaY))]
  exact pos_of_mul_pos_right h4 hfac.le

/-- Factorization of the `y_* - y_e` comparison quadratic into `β^2 c (b - b_1) (b - b_2)`
(`inter.tex:51-52`). -/
theorem eps0_critQuad_eq_mul_b1_b2 {lam beta rho betaY b delta c : ℝ}
    (hlam : 0 ≤ lam) (hbeta : 0 < beta) (hc : 0 < c) (hdisc : 0 ≤ eps0CritDiscr lam rho betaY c) :
    beta ^ 2 * c * (b - 1) ^ 2 + delta * lam * beta * (c - rho * betaY) * (b - 1) +
        delta ^ 2 * lam * (rho * betaY) =
      beta ^ 2 * c * (b - eps0B1 lam beta rho betaY delta c) *
        (b - eps0B2 lam beta rho betaY delta c) := by
  have hsq : Real.sqrt (lam * eps0CritDiscr lam rho betaY c) ^ 2 =
      lam * eps0CritDiscr lam rho betaY c := Real.sq_sqrt (mul_nonneg hlam hdisc)
  rw [eps0B1_def, eps0B2_def]
  have hden : 2 * beta * c ≠ 0 := by positivity
  have h4 : 4 * beta ^ 2 * c ≠ 0 := by positivity
  rw [← mul_right_inj' h4]
  calc 4 * beta ^ 2 * c * (beta ^ 2 * c * (b - 1) ^ 2 +
        delta * lam * beta * (c - rho * betaY) * (b - 1) + delta ^ 2 * lam * (rho * betaY))
      = beta ^ 2 * ((2 * beta * c * b - (2 * beta * c - delta * lam * (c - rho * betaY))) ^ 2 -
          delta ^ 2 * (lam * eps0CritDiscr lam rho betaY c)) := by
          rw [eps0CritDiscr_def]; ring
    _ = beta ^ 2 * ((2 * beta * c * b - (2 * beta * c - delta * lam * (c - rho * betaY))) ^ 2 -
          (delta * Real.sqrt (lam * eps0CritDiscr lam rho betaY c)) ^ 2) := by
          rw [mul_pow, hsq]
    _ = 4 * beta ^ 2 * c * (beta ^ 2 * c *
          (b - (2 * beta * c - delta * lam * (c - rho * betaY) -
            delta * Real.sqrt (lam * eps0CritDiscr lam rho betaY c)) / (2 * beta * c)) *
          (b - (2 * beta * c - delta * lam * (c - rho * betaY) +
            delta * Real.sqrt (lam * eps0CritDiscr lam rho betaY c)) / (2 * beta * c))) := by
          field_simp [hden]; ring

private lemma eps0B1_le_eps0B2 {lam beta rho betaY delta c : ℝ}
    (hbeta : 0 < beta) (hdelta : 0 < delta) (hc : 0 < c) :
    eps0B1 lam beta rho betaY delta c ≤ eps0B2 lam beta rho betaY delta c := by
  rw [eps0B1_def, eps0B2_def, div_le_div_iff_of_pos_right (by positivity)]
  linarith [mul_nonneg hdelta.le (Real.sqrt_nonneg (lam * eps0CritDiscr lam rho betaY c))]

private lemma zero_lt_mul_sub_iff_notMem_Icc {b b1 b2 : ℝ} (h12 : b1 ≤ b2) :
    0 < (b - b1) * (b - b2) ↔ b ∉ Icc b1 b2 := by
  rw [mem_Icc, not_and_or, not_le, not_le]; constructor
  · intro h
    by_cases hb : b1 ≤ b
    · right; by_contra hle; push Not at hle
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb) (sub_nonpos.mpr hle)]
    · exact Or.inl (lt_of_not_ge hb)
  · rintro (h | h)
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (h.trans_le h12))
    · exact mul_pos (sub_pos.mpr (h12.trans_lt h)) (sub_pos.mpr h)

private lemma mul_sub_lt_zero_iff_mem_Ioo {b b1 b2 : ℝ} (h12 : b1 ≤ b2) :
    (b - b1) * (b - b2) < 0 ↔ b ∈ Ioo b1 b2 := by
  rw [mem_Ioo]; constructor
  · intro h
    by_contra hnot; push Not at hnot
    have hnn : 0 ≤ (b - b1) * (b - b2) := by
      rcases lt_or_ge b1 b with hlt | hle
      · exact mul_nonneg (sub_nonneg.mpr hlt.le) (sub_nonneg.mpr (hnot hlt))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr (hle.trans h12))
    linarith
  · rintro ⟨h1, h2⟩; exact mul_neg_of_pos_of_neg (sub_pos.mpr h1) (sub_neg.mpr h2)

/-- **Sharp repair of Lemma `l:lst0` when `b_{1,2}` are nonreal (`eps0CritDiscr < 0`)**: `E_*`
has Hurwitz-stable Jacobian for all `b ∈ (b_0, b_H)` (`inter.tex:42-55`). -/
theorem isHurwitzStable_viroJacobian_viroEStar_epsZero_of_critDiscr_neg
    {lam beta rho betaY delta betaV c b_H b : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hdelta : 0 < delta) (hc : 0 < c) (hdisc : eps0CritDiscr lam rho betaY c < 0)
    (hbH0 : bCrit 1 beta delta < b_H) (hbH : viral3Phi lam beta delta b_H = 0) (hb1 : 1 < b) :
    (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0
        (viroEStar lam 1 beta 1 b delta)).IsHurwitzStable ↔
      b ∈ Ioo (bCrit 1 beta delta) b_H := by
  rw [isHurwitzStable_viroJacobian_viroEStar_epsZero_iff hlam hbeta hrho hbetaY hdelta hbH0 hbH hb1]
  exact and_iff_left_of_imp fun hb ↦
    (eps0_yStar_lt_ye_iff_quadratic hlam hbeta hrho hbetaY hdelta hc hb.1).mpr
      (eps0_critQuad_pos_of_critDiscr_neg hlam hbeta hdelta hc hdisc)

/-- **Repaired Lemma `l:lst0` when `0 ≤ eps0CritDiscr`**: `J_4(E_*)` is Hurwitz stable if and only
if `b ∈ (b_0, b_H) \ [b_1, b_2]` (`inter.tex:42-55`, excluding endpoints `b_1, b_2`). -/
theorem isHurwitzStable_viroJacobian_viroEStar_epsZero_iff_sdiff_Icc
    {lam beta rho betaY delta betaV c b_H b : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hdelta : 0 < delta) (hc : 0 < c) (hdisc : 0 ≤ eps0CritDiscr lam rho betaY c)
    (hbH0 : bCrit 1 beta delta < b_H) (hbH : viral3Phi lam beta delta b_H = 0) (hb1 : 1 < b) :
    (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0
        (viroEStar lam 1 beta 1 b delta)).IsHurwitzStable ↔
      b ∈ Ioo (bCrit 1 beta delta) b_H \
        Icc (eps0B1 lam beta rho betaY delta c) (eps0B2 lam beta rho betaY delta c) := by
  rw [isHurwitzStable_viroJacobian_viroEStar_epsZero_iff hlam hbeta hrho hbetaY hdelta hbH0 hbH hb1,
    Set.mem_sdiff]
  refine and_congr_right fun hb ↦ ?_
  rw [eps0_yStar_lt_ye_iff_quadratic hlam hbeta hrho hbetaY hdelta hc hb.1,
    eps0_critQuad_eq_mul_b1_b2 hlam.le hbeta hc hdisc, mul_assoc,
    mul_pos_iff_of_pos_left (by positivity : 0 < beta ^ 2 * c)]
  exact zero_lt_mul_sub_iff_notMem_Icc (eps0B1_le_eps0B2 hbeta hdelta hc)

/-- Local asymptotic stability of `E_*` (on `ℝ^4` and on `nonnegOrthant4`) whenever `J_4(E_*)` is
Hurwitz stable (`inter.tex:42-44`). -/
theorem isLocallyAsymptoticallyStable_viroEStar_epsZero
    {lam beta rho betaY delta betaV c b : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hdelta : 0 < delta) (hb : bCrit 1 beta delta < b)
    (hJ : (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0
      (viroEStar lam 1 beta 1 b delta)).IsHurwitzStable) :
    ODE.IsLocallyAsymptoticallyStable (viroField lam 1 beta rho betaY 1 b delta betaV c 0)
        (viroEStar lam 1 beta 1 b delta) ∧
      ODE.IsLocalAsympStableOn (viroField lam 1 beta rho betaY 1 b delta betaV c 0)
        nonnegOrthant4 (viroEStar lam 1 beta 1 b delta) := by
  have hb1 : 0 < b - 1 := by have := one_lt_bCrit one_pos hbeta hdelta; linarith
  have hden : (b - 1) * beta + delta * lam ≠ 0 := by positivity
  have h3_pos : viralEStar lam 1 beta 1 b delta ∈ posOrthant3 :=
    (viralEStar_mem_posOrthant3_iff hlam one_pos hbeta one_pos hdelta).mpr
      ((one_lt_basicReprNumber_iff one_pos hbeta hdelta).mpr hb)
  have hE_nn : viroEStar lam 1 beta 1 b delta ∈ nonnegOrthant4 :=
    mem_nonnegOrthant4_iff.mpr fun i ↦ by
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · rw [viroEStar_apply_zero, ← viralEStar_apply_zero]
        exact (mem_posOrthant3_iff.mp h3_pos 0).le
      · rw [viroEStar_apply_one, ← viralEStar_apply_one]
        exact (mem_posOrthant3_iff.mp h3_pos 1).le
      · rw [viroEStar_apply_two, ← viralEStar_apply_two]
        exact (mem_posOrthant3_iff.mp h3_pos 2).le
      · simp
  have hstab := isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable
    (viroField_viroEStar_epsZero hbeta.ne' hb1.ne' hden)
    (hasFDerivAt_viroField lam 1 beta rho betaY 1 b delta betaV c 0 _) hJ
  exact ⟨hstab, isLocalAsympStableOn_of_isLocallyAsymptoticallyStable hE_nn hstab⟩

/-- Instability of `E_*` on `nonnegOrthant4` and `ℝ^4` for `b ∈ (b_1, b_2)` (`b > b_0`) where
`y_*(b) > y_e` (`inter.tex:42-55`, `bd.tex:168-170`). -/
theorem isLocalUnstableOn_viroEStar_epsZero_of_mem_Ioo_b1_b2
    {lam beta rho betaY delta betaV c b : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hdelta : 0 < delta) (hc : 0 < c) (hdisc : 0 ≤ eps0CritDiscr lam rho betaY c)
    (hb0 : bCrit 1 beta delta < b)
    (hb : b ∈ Ioo (eps0B1 lam beta rho betaY delta c) (eps0B2 lam beta rho betaY delta c)) :
    ODE.IsLocalUnstableOn (viroField lam 1 beta rho betaY 1 b delta betaV c 0)
        nonnegOrthant4 (viroEStar lam 1 beta 1 b delta) ∧
      ¬ ODE.IsLyapunovStable (viroField lam 1 beta rho betaY 1 b delta betaV c 0)
        (viroEStar lam 1 beta 1 b delta) := by
  have hb1 : 0 < b - 1 := by have := one_lt_bCrit one_pos hbeta hdelta; linarith
  have hb_pos : 0 < b := by linarith
  have hden : (b - 1) * beta + delta * lam ≠ 0 := by positivity
  have hquad_neg : beta ^ 2 * c * (b - 1) ^ 2 + delta * lam * beta * (c - rho * betaY) * (b - 1) +
      delta ^ 2 * lam * (rho * betaY) < 0 := by
    rw [eps0_critQuad_eq_mul_b1_b2 hlam.le hbeta hc hdisc, mul_assoc]
    exact mul_neg_of_pos_of_neg (by positivity)
      ((mul_sub_lt_zero_iff_mem_Ioo (eps0B1_le_eps0B2 hbeta hdelta hc)).mpr hb)
  have hye_lt : eps0Ye rho betaY c < viralEStar lam 1 beta 1 b delta 1 :=
    (eps0_yStar_cmp_ye_iff_quadratic hlam hbeta hrho hbetaY hdelta hc hb0).2.1.mpr hquad_neg
  have hmu : 0 < (rho * betaY * viralEStar lam 1 beta 1 b delta 1 - c) / 2 := by
    rw [eps0Ye_def, div_lt_iff₀ (mul_pos hrho hbetaY)] at hye_lt; linarith
  have h3_pos := mem_posOrthant3_iff.mp
    ((viralEStar_mem_posOrthant3_iff hlam one_pos hbeta one_pos hdelta).mpr
      ((one_lt_basicReprNumber_iff one_pos hbeta hdelta).mpr hb0))
  set E := viroEStar lam 1 beta 1 b delta
  have hE0_nn : 0 ≤ E 0 := by
    dsimp only [E]; rw [viroEStar_apply_zero, ← viralEStar_apply_zero]; exact (h3_pos 0).le
  have hE1_nn : 0 ≤ E 1 := by
    dsimp only [E]; rw [viroEStar_apply_one, ← viralEStar_apply_one]; exact (h3_pos 1).le
  have hE2_nn : 0 ≤ E 2 := by
    dsimp only [E]; rw [viroEStar_apply_two, ← viralEStar_apply_two]; exact (h3_pos 2).le
  have hE_nn : E ∈ nonnegOrthant4 := mem_nonnegOrthant4_iff.mpr fun i ↦ by
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact hE0_nn
    · exact hE1_nn
    · exact hE2_nn
    · simp [E]
  let L : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3
  let ε : ℝ := (viralEStar lam 1 beta 1 b delta 1 - eps0Ye rho betaY c) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hye_lt)
  have hinst : ODE.IsLocalUnstableOn (viroField lam 1 beta rho betaY 1 b delta betaV c 0)
      nonnegOrthant4 E := by
    refine isLocalUnstableOn_of_linear_growth_invariant (ε := ε)
      (contDiff_one_viroField lam 1 beta rho betaY 1 b delta betaV c 0)
      (fun _ _ _ hu hu0 t ht ↦
        nonnegOrthant4_local_positivelyInvariant hbeta.le zero_le_one hb_pos.le hu hu0 t ht)
      hE_nn
      (viroField_viroEStar_epsZero hbeta.ne' hb1.ne' hden) L hε hmu ?_ ?_
    · intro u hu hnorm; rw [mem_nonnegOrthant4_iff] at hu
      have h1_lt : |u 1 - E 1| < ε := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using (norm_le_pi_norm (u - E) 1).trans_lt hnorm
      have hu1_gt : (viralEStar lam 1 beta 1 b delta 1 + eps0Ye rho betaY c) / 2 < u 1 := by
        have hE1 : E 1 = viralEStar lam 1 beta 1 b delta 1 := by
          simp only [E, viroEStar_apply_one, viralEStar_apply_one]
        have := (abs_lt.mp h1_lt).1; dsimp [ε] at this; linarith
      have hrate : (rho * betaY * viralEStar lam 1 beta 1 b delta 1 - c) / 2 ≤
          rho * betaY * u 1 - c := by
        have hc_eq : rho * betaY * eps0Ye rho betaY c = c := by
          rw [eps0Ye_def]; field_simp [hrho.ne', hbetaY.ne']
        nlinarith [mul_pos hrho hbetaY]
      simp only [L, ContinuousLinearMap.proj_apply, viroField_apply_three, pow_zero, mul_one,
        show E 3 = 0 by simp [E], sub_zero]
      rw [mul_comm (u 3)]
      exact mul_le_mul_of_nonneg_right hrate (hu 3)
    · intro d hd
      let t : ℝ := d / 2
      have ht : 0 < t := half_pos hd
      have ht_lt : t < d := half_lt_self hd
      refine ⟨![E 0, E 1, E 2, t], mem_nonnegOrthant4_iff.mpr fun i ↦ ?_, ?_,
        by simpa [L, E] using ht⟩
      · rcases fin4_cases i with rfl | rfl | rfl | rfl
        · exact hE0_nn
        · exact hE1_nn
        · exact hE2_nn
        · simp [ht.le]
      · refine (pi_norm_lt_iff hd).mpr fun i ↦ ?_
        rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
          simp [E, Real.norm_eq_abs, abs_of_pos ht, hd, ht_lt]
  exact ⟨hinst, not_isLyapunovStable_of_unstable4 hinst⟩

/-- Instability of `E_*` on `nonnegOrthant4` and `ℝ^4` for `b > b_H` (`inter.tex:42-55`, lifted
from the 3D unstable equilibrium). -/
theorem isLocalUnstableOn_viroEStar_epsZero_of_bH_lt
    {lam beta rho betaY delta betaV c b_H b : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hdelta : 0 < delta)
    (hbH0 : bCrit 1 beta delta < b_H) (hbH : viral3Phi lam beta delta b_H = 0) (hb : b_H < b) :
    ODE.IsLocalUnstableOn (viroField lam 1 beta rho betaY 1 b delta betaV c 0)
        nonnegOrthant4 (viroEStar lam 1 beta 1 b delta) ∧
      ¬ ODE.IsLyapunovStable (viroField lam 1 beta rho betaY 1 b delta betaV c 0)
        (viroEStar lam 1 beta 1 b delta) := by
  have h3 := isLocalUnstableOn_viralEStar_posOrthant3_of_bH_lt hlam hbeta hdelta hbH0 hbH hb
  have hb0_lt : bCrit 1 beta delta < b := hbH0.trans hb
  have hb1 : 0 < b - 1 := by have := one_lt_bCrit one_pos hbeta hdelta; linarith
  have hden : (b - 1) * beta + delta * lam ≠ 0 := by positivity
  let embedLin : (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ ![w 0, w 1, w 2, 0]
        map_add' := fun u v ↦ by ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp
        map_smul' := fun r u ↦ by ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp }
  have hembed_norm (w : Fin 3 → ℝ) : ‖embedLin w‖ = ‖w‖ := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun i ↦ ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg (embedLin w))).mpr fun i ↦ ?_)
    · rcases fin4_cases i with rfl | rfl | rfl | rfl
      · simpa [embedLin] using norm_le_pi_norm w 0
      · simpa [embedLin] using norm_le_pi_norm w 1
      · simpa [embedLin] using norm_le_pi_norm w 2
      · simp [embedLin]
    · fin_cases i
      · simpa [embedLin] using norm_le_pi_norm (embedLin w) 0
      · simpa [embedLin] using norm_le_pi_norm (embedLin w) 1
      · simpa [embedLin] using norm_le_pi_norm (embedLin w) 2
  have hembed_field (w : Fin 3 → ℝ) :
      viroField lam 1 beta rho betaY 1 b delta betaV c 0 (embedLin w) =
        embedLin (viralField3 lam 1 beta 1 b delta w) := by
    ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [embedLin]
  have hembed_E : embedLin (viralEStar lam 1 beta 1 b delta) = viroEStar lam 1 beta 1 b delta := by
    ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl
    · change viralEStar lam 1 beta 1 b delta 0 = viroEStar lam 1 beta 1 b delta 0
      rw [viroEStar_apply_zero, viralEStar_apply_zero]
    · change viralEStar lam 1 beta 1 b delta 1 = viroEStar lam 1 beta 1 b delta 1
      rw [viroEStar_apply_one, viralEStar_apply_one]
    · change viralEStar lam 1 beta 1 b delta 2 = viroEStar lam 1 beta 1 b delta 2
      rw [viroEStar_apply_two, viralEStar_apply_two]
    · simp [embedLin]
  obtain ⟨h3_mem, _, ε, hε, h3_inst⟩ := h3
  have h3_pos := mem_posOrthant3_iff.mp h3_mem
  have hE_nn : viroEStar lam 1 beta 1 b delta ∈ nonnegOrthant4 :=
    mem_nonnegOrthant4_iff.mpr fun i ↦ by
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · rw [viroEStar_apply_zero, ← viralEStar_apply_zero]; exact (h3_pos 0).le
      · rw [viroEStar_apply_one, ← viralEStar_apply_one]; exact (h3_pos 1).le
      · rw [viroEStar_apply_two, ← viralEStar_apply_two]; exact (h3_pos 2).le
      · simp
  have hinst : ODE.IsLocalUnstableOn (viroField lam 1 beta rho betaY 1 b delta betaV c 0)
      nonnegOrthant4 (viroEStar lam 1 beta 1 b delta) := by
    refine ⟨hE_nn, viroField_viroEStar_epsZero hbeta.ne' hb1.ne' hden, ε, hε, fun δ hδ ↦ ?_⟩
    obtain ⟨T, hT, y, hy, hy0, hyT⟩ := h3_inst δ hδ
    let x : ℝ → Fin 4 → ℝ := fun t ↦ embedLin (y t)
    have hx : ODE.IsLocalForwardODESol (viroField lam 1 beta rho betaY 1 b delta betaV c 0)
        nonnegOrthant4 (x 0) T x := by
      refine ⟨hT, rfl, fun t ht ↦ mem_nonnegOrthant4_iff.mpr fun i ↦ ?_, fun t ht ↦ ?_⟩
      · have hyi := mem_posOrthant3_iff.mp (hy.mem_domain ht)
        rcases fin4_cases i with rfl | rfl | rfl | rfl
        · exact (hyi 0).le
        · exact (hyi 1).le
        · exact (hyi 2).le
        · simp [x, embedLin]
      · simpa only [x, Function.comp_def, hembed_field] using
          embedLin.hasFDerivAt.comp_hasDerivWithinAt t (hy.hasDerivWithinAt ht)
    have hx0 : ‖x 0 - viroEStar lam 1 beta 1 b delta‖ < δ := by
      rw [← hembed_E, show x 0 - embedLin (viralEStar lam 1 beta 1 b delta) =
        embedLin (y 0 - viralEStar lam 1 beta 1 b delta) by simp [x, map_sub], hembed_norm]
      exact hy0
    have hxT : ε ≤ ‖x T - viroEStar lam 1 beta 1 b delta‖ := by
      rw [← hembed_E, show x T - embedLin (viralEStar lam 1 beta 1 b delta) =
        embedLin (y T - viralEStar lam 1 beta 1 b delta) by simp [x, map_sub], hembed_norm]
      exact hyT
    exact ⟨T, hT, x, hx, hx0, hxT⟩
  exact ⟨hinst, not_isLyapunovStable_of_unstable4 hinst⟩

/-! ### 3. Quartic Routh–Hurwitz Paper Form & Non-Exchange of Stability (`inter.tex:104-128`) -/

/-- **Paper-form Routh–Hurwitz criterion (`inter.tex:104-110`)**: `M : Matrix (Fin 4) (Fin 4) ℝ`
is Hurwitz stable if and only if `M.trace < 0`, `0 < M.principalMinorSum 2`,
`M.principalMinorSum 3 < 0`, `0 < M.det`, and
`0 < M.trace * (M.principalMinorSum 2 * M.principalMinorSum 3 - M.trace * M.det) -
M.principalMinorSum 3 ^ 2`. -/
theorem routhHurwitz_fin_four_paper_form (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.IsHurwitzStable ↔
      M.trace < 0 ∧ 0 < M.principalMinorSum 2 ∧ M.principalMinorSum 3 < 0 ∧ 0 < M.det ∧
        0 < M.trace * (M.principalMinorSum 2 * M.principalMinorSum 3 - M.trace * M.det) -
          M.principalMinorSum 3 ^ 2 := by
  constructor
  · intro h
    obtain ⟨htr, hm2, hm3, hdet, _, hH⟩ := (Matrix.isHurwitzStable_fin_four_iff M).mp h
    exact ⟨htr, hm2, hm3, hdet, by linarith⟩
  · rintro ⟨htr, _, hm3, hdet, hH⟩
    exact (Matrix.isHurwitzStable_fin_four_iff_minimal M).mpr ⟨htr, hm3, hdet, by linarith⟩

private lemma monic_cubic_eq_prod_of_three_roots {a2 a1 a0 r1 r2 r3 : ℝ}
    (hr12 : r1 ≠ r2) (hr13 : r1 ≠ r3) (hr23 : r2 ≠ r3)
    (h1 : r1 ^ 3 + a2 * r1 ^ 2 + a1 * r1 + a0 = 0)
    (h2 : r2 ^ 3 + a2 * r2 ^ 2 + a1 * r2 + a0 = 0)
    (h3 : r3 ^ 3 + a2 * r3 ^ 2 + a1 * r3 + a0 = 0) (v : ℝ) :
    v ^ 3 + a2 * v ^ 2 + a1 * v + a0 = (v - r1) * (v - r2) * (v - r3) := by
  let D : ℝ[X] := C (a2 + (r1 + r2 + r3)) * X ^ 2 +
    C (a1 - (r1 * r2 + r1 * r3 + r2 * r3)) * X + C (a0 + r1 * r2 * r3)
  have hD_deg : D.natDegree < 3 := by dsimp [D]; compute_degree!
  have hS_card : ({r1, r2, r3} : Finset ℝ).card = 3 := by simp [hr12, hr13, hr23]
  have hD0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' D {r1, r2, r3}
    (fun r hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      simp only [D, eval_add, eval_mul, eval_pow, eval_X, eval_C]
      rcases hr with rfl | rfl | rfl <;>
        [linear_combination h1; linear_combination h2; linear_combination h3]) (by omega)
  have hev := congrArg (Polynomial.eval v) hD0
  simp only [D, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_zero] at hev
  linear_combination hev

private lemma exists_pos_eigenvalue_of_quartic_det_neg {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hdet : M.det < 0) : ∃ μ : ℂ, aeval μ M.charpoly = 0 ∧ 0 < μ.re := by
  have hev := Matrix.eval_charpoly_fin_four M
  have h0 : M.charpoly.eval 0 < 0 := by rw [hev]; simpa
  set t := M.trace; set m2 := M.principalMinorSum 2
  set m3 := M.principalMinorSum 3; set d := M.det; set R : ℝ := 1 + |t| + |m2| + |m3| + |d|
  have hR_ge : 1 ≤ R := by linarith [abs_nonneg t, abs_nonneg m2, abs_nonneg m3, abs_nonneg d]
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge
  have hR_eval : 0 < M.charpoly.eval R := by
    rw [hev]
    have hb1 : -|t| * R ^ 3 ≤ -t * R ^ 3 :=
      mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self t)) (by positivity)
    have hb2 : -|m2| * R ^ 3 ≤ m2 * R ^ 2 := (mul_le_mul_of_nonpos_left
      (pow_le_pow_right₀ hR_ge (by decide)) (neg_nonpos.mpr (abs_nonneg m2))).trans
      (mul_le_mul_of_nonneg_right (neg_abs_le m2) (by positivity))
    have hb3 : -|m3| * R ^ 3 ≤ -m3 * R := (mul_le_mul_of_nonpos_left
      (le_self_pow₀ hR_ge (by decide)) (neg_nonpos.mpr (abs_nonneg m3))).trans
      (mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self m3)) hR_pos.le)
    have hb4 : -|d| * R ^ 3 ≤ d := (mul_le_mul_of_nonpos_left (one_le_pow₀ hR_ge)
      (neg_nonpos.mpr (abs_nonneg d))).trans (by rw [mul_one]; exact neg_abs_le d)
    have hpos : 0 < R ^ 4 - (|t| + |m2| + |m3| + |d|) * R ^ 3 := by
      rw [show R ^ 4 - (|t| + |m2| + |m3| + |d|) * R ^ 3 = R ^ 3 * 1 by dsimp [R]; ring]; positivity
    linarith [hb1, hb2, hb3, hb4, hpos]
  obtain ⟨r, hr_Icc, hr_root⟩ :=
    intermediate_value_Icc hR_pos.le M.charpoly.continuous.continuousOn ⟨h0.le, hR_eval.le⟩
  have hr_pos : 0 < r := lt_of_le_of_ne hr_Icc.1 (fun h ↦ by subst h; dsimp at hr_root; linarith)
  refine ⟨(r : ℂ), ?_, by simpa using hr_pos⟩
  change aeval (algebraMap ℝ ℂ r) M.charpoly = 0
  rw [aeval_algebraMap_apply_eq_algebraMap_eval, show M.charpoly.eval r = 0 from hr_root, map_zero]

/-- **Jacobian determinant vs. `P'(v)` identity (`inter.tex:15, 125-128`)**: at any interior
equilibrium `u ∈ posOrthant4` of the `ε = 0, K = 1, γ = 1` model,
`det J(u) = -(ρ β_y u_3) β^2 β_v u_0 P'(u_2)`. -/
theorem viroJacobian_epsZero_det_eq_neg_mul_deriv_P
    {lam beta rho betaY b delta betaV c : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hrho : 0 < rho)
    (hbetaY : 0 < betaY) (hbetaV : 0 < betaV) {u : Fin 4 → ℝ}
    (hu : u ∈ posOrthant4)
    (hfield : viroField lam 1 beta rho betaY 1 b delta betaV c 0 u = 0) :
    (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0 u).det =
      -(rho * betaY * u 3) * beta ^ 2 * betaV * u 0 *
        (3 * u 2 ^ 2 + 2 * eps0A2 lam beta rho betaY betaV c * u 2 +
          eps0A1 lam beta rho betaY delta betaV c) := by
  rw [mem_posOrthant4_iff] at hu
  have h0 : lam * u 0 * (1 - (u 0 + u 1)) - beta * u 0 * u 2 = 0 := by
    simpa [viroField_apply_zero] using congrFun hfield 0
  have h1 : beta * u 0 * u 2 - u 1 - betaY * u 1 * u 3 = 0 := by
    simpa [viroField_apply_one] using congrFun hfield 1
  have h3 : u 3 * (rho * betaY * u 1 - c) = 0 := by
    simpa [viroField_apply_three] using congrFun hfield 3
  have hc_eq : c = rho * betaY * u 1 := by
    linarith [(mul_eq_zero.mp h3).resolve_left (hu 3).ne']
  have hx_eq : u 0 = 1 - u 1 - u 2 * beta / lam := by
    have hm : u 0 * (lam * (1 - (u 0 + u 1)) - beta * u 2) = 0 := by linear_combination h0
    have h0' := (mul_eq_zero.mp hm).resolve_left (hu 0).ne'
    field_simp [hlam.ne']; linarith
  have hz_eq : u 3 = (beta * u 0 * u 2 - u 1) / (betaY * u 1) := by
    rw [eq_div_iff (mul_pos hbetaY (hu 1)).ne']; linarith
  rw [Matrix.det_fin_four_quartic_routh_hurwitz]
  simp only [viroJacobian_0_0, viroJacobian_0_1, viroJacobian_0_2, viroJacobian_0_3,
    viroJacobian_1_0, viroJacobian_1_1, viroJacobian_1_2, viroJacobian_1_3,
    viroJacobian_2_0, viroJacobian_2_1, viroJacobian_2_2, viroJacobian_2_3,
    viroJacobian_3_0, viroJacobian_3_1, viroJacobian_3_2, viroJacobian_3_3,
    Nat.cast_zero, zero_add, pow_zero, mul_one, div_one,
    eps0A2_def, eps0A1_def, eps0Ye_def, bCrit_def]
  rw [hz_eq, hx_eq, hc_eq]
  field_simp [hlam.ne', hbeta.ne', hrho.ne', hbetaY.ne', hbetaV.ne', (hu 1).ne']
  ring

/-- **Non-exchange of stability between `E_im` and `E_+` (`inter.tex:34, 125-128`)**: whenever
two interior equilibria `u₁, u₂ ∈ posOrthant4` satisfy `u₁ 2 < u₂ 2` (`E_im` below `E_+`),
`P'(u₁ 2) < 0` gives `0 < (J(u₁)).det`, whereas `P'(u₂ 2) > 0` gives `(J(u₂)).det < 0`, so `E_+`
cannot have a Hurwitz-stable Jacobian and is locally unstable on `posOrthant4`,
`nonnegOrthant4`, and `ℝ^4`. -/
theorem eps0_no_stability_exchange_of_two_interior_eq
    {lam beta rho betaY b delta betaV c : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hdelta : 0 < delta) (hbetaV : 0 < betaV) (hc : 0 < c)
    {u₁ u₂ : Fin 4 → ℝ}
    (hu₁ : u₁ ∈ posOrthant4) (hf₁ : viroField lam 1 beta rho betaY 1 b delta betaV c 0 u₁ = 0)
    (hu₂ : u₂ ∈ posOrthant4) (hf₂ : viroField lam 1 beta rho betaY 1 b delta betaV c 0 u₂ = 0)
    (hv_lt : u₁ 2 < u₂ 2) :
    (3 * u₁ 2 ^ 2 + 2 * eps0A2 lam beta rho betaY betaV c * u₁ 2 +
        eps0A1 lam beta rho betaY delta betaV c < 0) ∧
      0 < (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0 u₁).det ∧
      (0 < 3 * u₂ 2 ^ 2 + 2 * eps0A2 lam beta rho betaY betaV c * u₂ 2 +
        eps0A1 lam beta rho betaY delta betaV c) ∧
      (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0 u₂).det < 0 ∧
      ¬ (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0 u₂).IsHurwitzStable ∧
      ODE.IsLocalUnstableOn (viroField lam 1 beta rho betaY 1 b delta betaV c 0)
        posOrthant4 u₂ ∧
      ODE.IsLocalUnstableOn (viroField lam 1 beta rho betaY 1 b delta betaV c 0)
        nonnegOrthant4 u₂ ∧
      ¬ ODE.IsLyapunovStable (viroField lam 1 beta rho betaY 1 b delta betaV c 0) u₂ := by
  obtain ⟨_, hb, _, hv₁_mem, hP1, _⟩ :=
    (eps0_interior_equilibrium_iff hlam hbeta hrho hbetaY hdelta hbetaV hc u₁).mp ⟨hu₁, hf₁⟩
  obtain ⟨_, _, _, hv₂_mem, hP2, _⟩ :=
    (eps0_interior_equilibrium_iff hlam hbeta hrho hbetaY hdelta hbetaV hc u₂).mp ⟨hu₂, hf₂⟩
  obtain ⟨v_neg, hv_neg, hPn⟩ :=
    (eps0_at_most_two_interior_equilibria hlam hbeta hrho hbetaY hdelta hbetaV hc).1
      (zero_lt_one.trans hb)
  simp only [eps0P_apply] at hPn hP1 hP2
  have hfac := monic_cubic_eq_prod_of_three_roots (hv_neg.trans hv₁_mem.1).ne
    (hv_neg.trans hv₂_mem.1).ne hv_lt.ne hPn hP1 hP2
  have ha2 : eps0A2 lam beta rho betaY betaV c = -(v_neg + u₁ 2 + u₂ 2) := by
    linear_combination (hfac 1 + hfac (-1)) / 2 - hfac 0
  have ha1 : eps0A1 lam beta rho betaY delta betaV c =
      v_neg * u₁ 2 + v_neg * u₂ 2 + u₁ 2 * u₂ 2 := by
    linear_combination (hfac 1 - hfac (-1)) / 2
  have hP1' : 3 * u₁ 2 ^ 2 + 2 * eps0A2 lam beta rho betaY betaV c * u₁ 2 +
      eps0A1 lam beta rho betaY delta betaV c < 0 := by
    rw [ha2, ha1]
    rw [show 3 * u₁ 2 ^ 2 + 2 * -(v_neg + u₁ 2 + u₂ 2) * u₁ 2 +
        (v_neg * u₁ 2 + v_neg * u₂ 2 + u₁ 2 * u₂ 2) =
        (u₁ 2 - v_neg) * (u₁ 2 - u₂ 2) by ring]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr (hv_neg.trans hv₁_mem.1)) (sub_neg.mpr hv_lt)
  have hP2' : 0 < 3 * u₂ 2 ^ 2 + 2 * eps0A2 lam beta rho betaY betaV c * u₂ 2 +
      eps0A1 lam beta rho betaY delta betaV c := by
    rw [ha2, ha1]
    rw [show 3 * u₂ 2 ^ 2 + 2 * -(v_neg + u₁ 2 + u₂ 2) * u₂ 2 +
        (v_neg * u₁ 2 + v_neg * u₂ 2 + u₁ 2 * u₂ 2) =
        (u₂ 2 - v_neg) * (u₂ 2 - u₁ 2) by ring]
    exact mul_pos (sub_pos.mpr (hv_neg.trans hv₂_mem.1)) (sub_pos.mpr hv_lt)
  have hdet1_eq :=
    viroJacobian_epsZero_det_eq_neg_mul_deriv_P hlam hbeta hrho hbetaY hbetaV hu₁ hf₁
  have hdet2_eq :=
    viroJacobian_epsZero_det_eq_neg_mul_deriv_P hlam hbeta hrho hbetaY hbetaV hu₂ hf₂
  have h1pos := mem_posOrthant4_iff.mp hu₁
  have h2pos := mem_posOrthant4_iff.mp hu₂
  have hdet1 : 0 < (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0 u₁).det := by
    rw [hdet1_eq]
    exact mul_pos_of_neg_of_neg
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (neg_lt_zero.mpr (mul_pos (mul_pos hrho hbetaY) (h1pos 3))) (sq_pos_of_pos hbeta)) hbetaV)
        (h1pos 0))
      hP1'
  have hdet2 : (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0 u₂).det < 0 := by
    rw [hdet2_eq]
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (neg_lt_zero.mpr (mul_pos (mul_pos hrho hbetaY) (h2pos 3))) (sq_pos_of_pos hbeta)) hbetaV)
        (h2pos 0))
      hP2'
  have hnotH : ¬ (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0 u₂).IsHurwitzStable :=
    fun hH ↦ by
      have hpos := (Matrix.isHurwitzStable_fin_four_iff_minimal _).mp hH
      linarith [hdet2, hpos.2.2.1]
  have heig : ∃ μ : ℂ, aeval μ
      (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0 u₂).charpoly = 0 ∧ 0 < μ.re :=
    exists_pos_eigenvalue_of_quartic_det_neg hdet2
  have hnotLyap : ¬ ODE.IsLyapunovStable (viroField lam 1 beta rho betaY 1 b delta betaV c 0) u₂ :=
    ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_charpoly_re_pos hf₂
      (contDiff_one_viroField lam 1 beta rho betaY 1 b delta betaV c 0).contDiffAt
      (hasFDerivAt_viroField lam 1 beta rho betaY 1 b delta betaV c 0 u₂) heig
  have hunstPos : ODE.IsLocalUnstableOn (viroField lam 1 beta rho betaY 1 b delta betaV c 0)
      posOrthant4 u₂ :=
    isLocalUnstableOn_of_not_isLyapunovStable_of_isOpen4 isOpen_posOrthant4 hu₂ hf₂ hnotLyap
  exact ⟨hP1', hdet1, hP2', hdet2, hnotH, hunstPos,
    hunstPos.mono_domain posOrthant4_subset_nonnegOrthant4, hnotLyap⟩

/-- **At most one stable interior equilibrium for `ε = 0` (`inter.tex:125-128`)**: no two
distinct interior equilibria `u₁ ≠ u₂` in `posOrthant4` can both have Hurwitz-stable Jacobians or
both be Lyapunov stable. -/
theorem eps0_at_most_one_stable_interior_equilibrium
    {lam beta rho betaY b delta betaV c : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hdelta : 0 < delta) (hbetaV : 0 < betaV) (hc : 0 < c)
    {u₁ u₂ : Fin 4 → ℝ}
    (hu₁ : u₁ ∈ posOrthant4) (hf₁ : viroField lam 1 beta rho betaY 1 b delta betaV c 0 u₁ = 0)
    (hu₂ : u₂ ∈ posOrthant4) (hf₂ : viroField lam 1 beta rho betaY 1 b delta betaV c 0 u₂ = 0)
    (hne : u₁ ≠ u₂) :
    ¬ ((viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0 u₁).IsHurwitzStable ∧
        (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0 u₂).IsHurwitzStable) ∧
      ¬ (ODE.IsLyapunovStable (viroField lam 1 beta rho betaY 1 b delta betaV c 0) u₁ ∧
          ODE.IsLyapunovStable (viroField lam 1 beta rho betaY 1 b delta betaV c 0) u₂) := by
  have hv_ne : u₁ 2 ≠ u₂ 2 := fun h2 ↦ hne <| by
    have h1 := (eps0_interior_equilibrium_iff hlam hbeta hrho hbetaY hdelta hbetaV hc u₁).mp
      ⟨hu₁, hf₁⟩
    have h2' := (eps0_interior_equilibrium_iff hlam hbeta hrho hbetaY hdelta hbetaV hc u₂).mp
      ⟨hu₂, hf₂⟩
    rw [h1.2.2.2.2.2, h2'.2.2.2.2.2, h2]
  rcases lt_or_gt_of_ne hv_ne with hv12 | hv21
  · have hno := eps0_no_stability_exchange_of_two_interior_eq hlam hbeta hrho hbetaY hdelta hbetaV
      hc hu₁ hf₁ hu₂ hf₂ hv12
    exact ⟨fun ⟨_, hJ2⟩ ↦ hno.2.2.2.2.1 hJ2, fun ⟨_, hL2⟩ ↦ hno.2.2.2.2.2.2.2 hL2⟩
  · have hno := eps0_no_stability_exchange_of_two_interior_eq hlam hbeta hrho hbetaY hdelta hbetaV
      hc hu₂ hf₂ hu₁ hf₁ hv21
    exact ⟨fun ⟨hJ1, _⟩ ↦ hno.2.2.2.2.1 hJ1, fun ⟨hL1, _⟩ ↦ hno.2.2.2.2.2.2.2 hL1⟩

end Papers.arxiv_2210_00401
