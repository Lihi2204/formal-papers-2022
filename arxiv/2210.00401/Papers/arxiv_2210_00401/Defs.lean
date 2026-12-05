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

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.OpenDomainStability
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Basic.Real.Basic

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Shared Definitions, Domains, Jacobians, and ODE Infrastructure for `arxiv:2210.00401`

Shared vector fields, epidemiological domains, equilibria, Jacobians, Fréchet differentiability
and smoothness proofs, and reusable `Fin n → ℝ` ODE invariance, barrier, and stability/instability
transfer lemmas for Adenane–Avila-Vales–Avram–Halanay–Pérez (`arXiv:2210.00401`).

## Main declarations

- Orthants and invariant domains: `nonnegOrthant3`, `posOrthant3`, `viralDomain3`,
  `nonnegOrthant4`, `posOrthant4`, `viroZeta`, `viroDomain`, and compactness lemmas.
- Vector fields and equilibria: `viralField3`, `viroField`, `basicReprNumber`, `bCrit`,
  `viralE0`, `viralEK`, `viralEStar`, `viroE0`, `viroEK`, `viroEStar`, `viroEN`.
- Jacobians and regularity: `viralJacobian3`, `viroJacobian`, `hasFDerivAt_viralField3`,
  `contDiff_viralField3`, `hasFDerivAt_viroField`, `contDiff_viroField`.
- ODE infrastructure on `Fin n → ℝ`: `mem_nonnegOrthant_of_inward_fin`,
  `le_of_hasDerivWithinAt_nonpos_of_ge`, `isLocalUnstableOn_of_linear_growth_invariant`,
  `isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable`.

## Source correspondence

- `int.tex` (`\eqref{viroeq}`), `3.tex` (`\eqref{Tian11}`, `\eqref{R0}`, `\eqref{bcr}`),
  `Ch1.tex`, and `bd.tex` (, `\eqref{Es}`).
-/

public section

open Filter Matrix Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2210_00401

/-! ### 1. Orthants and Epidemiological Domains -/

/-- The nonnegative orthant `ℝ_≥0^3` in `Fin 3 → ℝ`. -/
def nonnegOrthant3 : Set (Fin 3 → ℝ) := {u | ∀ i, 0 ≤ u i}

theorem nonnegOrthant3_def : nonnegOrthant3 = {u : Fin 3 → ℝ | ∀ i, 0 ≤ u i} := by rfl

@[simp] theorem mem_nonnegOrthant3_iff {u : Fin 3 → ℝ} :
    u ∈ nonnegOrthant3 ↔ ∀ i, 0 ≤ u i := by rfl

/-- The strictly positive orthant `ℝ_{>0}^3` in `Fin 3 → ℝ`. -/
def posOrthant3 : Set (Fin 3 → ℝ) := {u | ∀ i, 0 < u i}

theorem posOrthant3_def : posOrthant3 = {u : Fin 3 → ℝ | ∀ i, 0 < u i} := by rfl

@[simp] theorem mem_posOrthant3_iff {u : Fin 3 → ℝ} :
    u ∈ posOrthant3 ↔ ∀ i, 0 < u i := by rfl

theorem isOpen_posOrthant3 : IsOpen posOrthant3 := by
  rw [posOrthant3_def]
  have h : {u : Fin 3 → ℝ | ∀ i, 0 < u i} = ⋂ i : Fin 3, {u : Fin 3 → ℝ | 0 < u i} := by
    ext u; simp
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)

theorem posOrthant3_subset_nonnegOrthant3 : posOrthant3 ⊆ nonnegOrthant3 :=
  fun _ hu i ↦ (hu i).le

/-- Epidemiological domain for the 3D viral model:
`{(x, y, v) ∈ ℝ_≥0^3 | x + y ≤ K, v ≤ b * γ * K / δ}`. -/
def viralDomain3 (K gamma b delta : ℝ) : Set (Fin 3 → ℝ) :=
  {u | (∀ i, 0 ≤ u i) ∧ u 0 + u 1 ≤ K ∧ u 2 ≤ b * gamma * K / delta}

theorem viralDomain3_def (K gamma b delta : ℝ) :
    viralDomain3 K gamma b delta =
      {u : Fin 3 → ℝ | (∀ i, 0 ≤ u i) ∧ u 0 + u 1 ≤ K ∧ u 2 ≤ b * gamma * K / delta} := by rfl

@[simp] theorem mem_viralDomain3_iff {K gamma b delta : ℝ} {u : Fin 3 → ℝ} :
    u ∈ viralDomain3 K gamma b delta ↔
      (∀ i, 0 ≤ u i) ∧ u 0 + u 1 ≤ K ∧ u 2 ≤ b * gamma * K / delta := by rfl

theorem viralDomain3_subset_nonnegOrthant3 {K gamma b delta : ℝ} :
    viralDomain3 K gamma b delta ⊆ nonnegOrthant3 := fun _ hu ↦ hu.1

theorem isCompact_viralDomain3 (K gamma b delta : ℝ) :
    IsCompact (viralDomain3 K gamma b delta) := by
  let B : ℝ := max K (b * gamma * K / delta)
  let box : Set (Fin 3 → ℝ) := Set.pi univ fun _ ↦ Icc (0 : ℝ) B
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset ?_ fun u hu ↦ ?_
  · have hsum : Continuous fun u : Fin 3 → ℝ ↦ u 0 + u 1 :=
      (continuous_apply (0 : Fin 3)).add (continuous_apply (1 : Fin 3))
    have heq : viralDomain3 K gamma b delta =
        (⋂ i : Fin 3, {u : Fin 3 → ℝ | 0 ≤ u i}) ∩
          ({u : Fin 3 → ℝ | u 0 + u 1 ≤ K} ∩
            {u : Fin 3 → ℝ | u 2 ≤ b * gamma * K / delta}) := by
      ext u; simp
    rw [heq]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      ((isClosed_le hsum continuous_const).inter
        (isClosed_le (continuous_apply (2 : Fin 3)) continuous_const))
  · intro i _
    refine ⟨hu.1 i, ?_⟩
    fin_cases i
    · exact (by linarith [hu.1 1, hu.2.1] : u 0 ≤ K).trans (le_max_left _ _)
    · exact (by linarith [hu.1 0, hu.2.1] : u 1 ≤ K).trans (le_max_left _ _)
    · exact hu.2.2.trans (le_max_right _ _)

/-- The nonnegative orthant `ℝ_≥0^4` in `Fin 4 → ℝ`. -/
def nonnegOrthant4 : Set (Fin 4 → ℝ) := {u | ∀ i, 0 ≤ u i}

theorem nonnegOrthant4_def : nonnegOrthant4 = {u : Fin 4 → ℝ | ∀ i, 0 ≤ u i} := by rfl

@[simp] theorem mem_nonnegOrthant4_iff {u : Fin 4 → ℝ} :
    u ∈ nonnegOrthant4 ↔ ∀ i, 0 ≤ u i := by rfl

/-- The strictly positive orthant `ℝ_{>0}^4` in `Fin 4 → ℝ`. -/
def posOrthant4 : Set (Fin 4 → ℝ) := {u | ∀ i, 0 < u i}

theorem posOrthant4_def : posOrthant4 = {u : Fin 4 → ℝ | ∀ i, 0 < u i} := by rfl

@[simp] theorem mem_posOrthant4_iff {u : Fin 4 → ℝ} :
    u ∈ posOrthant4 ↔ ∀ i, 0 < u i := by rfl

theorem isOpen_posOrthant4 : IsOpen posOrthant4 := by
  rw [posOrthant4_def]
  have h : {u : Fin 4 → ℝ | ∀ i, 0 < u i} = ⋂ i : Fin 4, {u : Fin 4 → ℝ | 0 < u i} := by
    ext u; simp
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)

theorem posOrthant4_subset_nonnegOrthant4 : posOrthant4 ⊆ nonnegOrthant4 :=
  fun _ hu i ↦ (hu i).le

/-- Upper threshold `ζ` on the immune-cell compartment `z` in `Ch1.tex`. -/
noncomputable def viroZeta (beta rho betaY gamma b delta K c : ℝ) (eps : ℕ) : ℝ :=
  if eps = 0 then rho * beta * b * gamma * K ^ 2 / (delta * min gamma c)
  else rho * betaY * K / c

theorem viroZeta_def (beta rho betaY gamma b delta K c : ℝ) (eps : ℕ) :
    viroZeta beta rho betaY gamma b delta K c eps =
      if eps = 0 then rho * beta * b * gamma * K ^ 2 / (delta * min gamma c)
      else rho * betaY * K / c := by rfl

@[simp] theorem viroZeta_zero (beta rho betaY gamma b delta K c : ℝ) :
    viroZeta beta rho betaY gamma b delta K c 0 =
      rho * beta * b * gamma * K ^ 2 / (delta * min gamma c) := by
  simp [viroZeta_def]

@[simp] theorem viroZeta_one (beta rho betaY gamma b delta K c : ℝ) :
    viroZeta beta rho betaY gamma b delta K c 1 = rho * betaY * K / c := by
  simp [viroZeta_def]

/-- The epidemiological domain `Ω` in `Ch1.tex`. -/
def viroDomain (beta rho betaY gamma b delta K c : ℝ) (eps : ℕ) : Set (Fin 4 → ℝ) :=
  {u | (∀ i, 0 ≤ u i) ∧ u 0 + u 1 ≤ K ∧ u 2 ≤ b * gamma * K / delta ∧
    u 3 ≤ viroZeta beta rho betaY gamma b delta K c eps}

theorem viroDomain_def (beta rho betaY gamma b delta K c : ℝ) (eps : ℕ) :
    viroDomain beta rho betaY gamma b delta K c eps =
      {u : Fin 4 → ℝ | (∀ i, 0 ≤ u i) ∧ u 0 + u 1 ≤ K ∧ u 2 ≤ b * gamma * K / delta ∧
        u 3 ≤ viroZeta beta rho betaY gamma b delta K c eps} := by rfl

@[simp] theorem mem_viroDomain_iff {beta rho betaY gamma b delta K c : ℝ} {eps : ℕ}
    {u : Fin 4 → ℝ} :
    u ∈ viroDomain beta rho betaY gamma b delta K c eps ↔
      (∀ i, 0 ≤ u i) ∧ u 0 + u 1 ≤ K ∧ u 2 ≤ b * gamma * K / delta ∧
        u 3 ≤ viroZeta beta rho betaY gamma b delta K c eps := by rfl

theorem viroDomain_subset_nonnegOrthant4 {beta rho betaY gamma b delta K c : ℝ} {eps : ℕ} :
    viroDomain beta rho betaY gamma b delta K c eps ⊆ nonnegOrthant4 := fun _ hu ↦ hu.1

theorem isCompact_viroDomain (beta rho betaY gamma b delta K c : ℝ) (eps : ℕ) :
    IsCompact (viroDomain beta rho betaY gamma b delta K c eps) := by
  let B : ℝ := max K (max (b * gamma * K / delta) (viroZeta beta rho betaY gamma b delta K c eps))
  let box : Set (Fin 4 → ℝ) := Set.pi univ fun _ ↦ Icc (0 : ℝ) B
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset ?_ fun u hu ↦ ?_
  · have hsum : Continuous fun u : Fin 4 → ℝ ↦ u 0 + u 1 :=
      (continuous_apply (0 : Fin 4)).add (continuous_apply (1 : Fin 4))
    have heq : viroDomain beta rho betaY gamma b delta K c eps =
        (⋂ i : Fin 4, {u : Fin 4 → ℝ | 0 ≤ u i}) ∩
          ({u : Fin 4 → ℝ | u 0 + u 1 ≤ K} ∩
            ({u : Fin 4 → ℝ | u 2 ≤ b * gamma * K / delta} ∩
              {u : Fin 4 → ℝ | u 3 ≤ viroZeta beta rho betaY gamma b delta K c eps})) := by
      ext u; simp
    rw [heq]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      ((isClosed_le hsum continuous_const).inter
        ((isClosed_le (continuous_apply (2 : Fin 4)) continuous_const).inter
          (isClosed_le (continuous_apply (3 : Fin 4)) continuous_const)))
  · intro i _
    refine ⟨hu.1 i, ?_⟩
    fin_cases i
    · exact (by linarith [hu.1 1, hu.2.1] : u 0 ≤ K).trans (le_max_left _ _)
    · exact (by linarith [hu.1 0, hu.2.1] : u 1 ≤ K).trans (le_max_left _ _)
    · exact hu.2.2.1.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact hu.2.2.2.trans ((le_max_right _ _).trans (le_max_right _ _))

/-! ### 2. Vector Fields, Basic Reproduction Number, and Equilibria -/

/-- Right-hand side of the 3-dimensional tumor–virus model `\eqref{Tian11}` on `(x, y, v)`. -/
noncomputable def viralField3 (lam K beta gamma b delta : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![lam * u 0 * (1 - (u 0 + u 1) / K) - beta * u 0 * u 2,
    beta * u 0 * u 2 - gamma * u 1,
    b * gamma * u 1 - beta * u 0 * u 2 - delta * u 2]

theorem viralField3_def (lam K beta gamma b delta : ℝ) (u : Fin 3 → ℝ) :
    viralField3 lam K beta gamma b delta u =
      ![lam * u 0 * (1 - (u 0 + u 1) / K) - beta * u 0 * u 2,
        beta * u 0 * u 2 - gamma * u 1,
        b * gamma * u 1 - beta * u 0 * u 2 - delta * u 2] := by rfl

@[simp] theorem viralField3_apply_zero (lam K beta gamma b delta : ℝ) (u : Fin 3 → ℝ) :
    viralField3 lam K beta gamma b delta u 0 =
      lam * u 0 * (1 - (u 0 + u 1) / K) - beta * u 0 * u 2 := by rfl

@[simp] theorem viralField3_apply_one (lam K beta gamma b delta : ℝ) (u : Fin 3 → ℝ) :
    viralField3 lam K beta gamma b delta u 1 = beta * u 0 * u 2 - gamma * u 1 := by rfl

@[simp] theorem viralField3_apply_two (lam K beta gamma b delta : ℝ) (u : Fin 3 → ℝ) :
    viralField3 lam K beta gamma b delta u 2 =
      b * gamma * u 1 - beta * u 0 * u 2 - delta * u 2 := by rfl

/-- Right-hand side of the unified 4-dimensional viro-therapy and immunity model `\eqref{viroeq}`
on `(x, y, v, z)`, where `eps ∈ {0, 1}` selects linear (`eps = 0`) vs quadratic (`eps = 1`) immune
clearance and `ρ * β_y` plays the role of `β_z = s`. -/
noncomputable def viroField (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ)
    (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![lam * u 0 * (1 - (u 0 + u 1) / K) - beta * u 0 * u 2,
    beta * u 0 * u 2 - gamma * u 1 - betaY * u 1 * u 3,
    b * gamma * u 1 - beta * u 0 * u 2 - delta * u 2 - betaV * u 2 * u 3,
    u 3 * (rho * betaY * u 1 - c * u 3 ^ eps)]

theorem viroField_def (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ)
    (u : Fin 4 → ℝ) :
    viroField lam K beta rho betaY gamma b delta betaV c eps u =
      ![lam * u 0 * (1 - (u 0 + u 1) / K) - beta * u 0 * u 2,
        beta * u 0 * u 2 - gamma * u 1 - betaY * u 1 * u 3,
        b * gamma * u 1 - beta * u 0 * u 2 - delta * u 2 - betaV * u 2 * u 3,
        u 3 * (rho * betaY * u 1 - c * u 3 ^ eps)] := by rfl

@[simp] theorem viroField_apply_zero (lam K beta rho betaY gamma b delta betaV c : ℝ)
    (eps : ℕ) (u : Fin 4 → ℝ) :
    viroField lam K beta rho betaY gamma b delta betaV c eps u 0 =
      lam * u 0 * (1 - (u 0 + u 1) / K) - beta * u 0 * u 2 := by rfl

@[simp] theorem viroField_apply_one (lam K beta rho betaY gamma b delta betaV c : ℝ)
    (eps : ℕ) (u : Fin 4 → ℝ) :
    viroField lam K beta rho betaY gamma b delta betaV c eps u 1 =
      beta * u 0 * u 2 - gamma * u 1 - betaY * u 1 * u 3 := by rfl

@[simp] theorem viroField_apply_two (lam K beta rho betaY gamma b delta betaV c : ℝ)
    (eps : ℕ) (u : Fin 4 → ℝ) :
    viroField lam K beta rho betaY gamma b delta betaV c eps u 2 =
      b * gamma * u 1 - beta * u 0 * u 2 - delta * u 2 - betaV * u 2 * u 3 := by rfl

@[simp] theorem viroField_apply_three (lam K beta rho betaY gamma b delta betaV c : ℝ)
    (eps : ℕ) (u : Fin 4 → ℝ) :
    viroField lam K beta rho betaY gamma b delta betaV c eps u 3 =
      u 3 * (rho * betaY * u 1 - c * u 3 ^ eps) := by rfl

/-- Basic reproduction number `R_0 = (β K / (β K + δ)) b` (`\eqref{R0}`). -/
noncomputable def basicReprNumber (K beta b delta : ℝ) : ℝ :=
  beta * K / (beta * K + delta) * b

theorem basicReprNumber_def (K beta b delta : ℝ) :
    basicReprNumber K beta b delta = beta * K / (beta * K + delta) * b := by rfl

/-- Critical viral burst threshold `b_0 = 1 + δ / (β K)` (`\eqref{bcr}`). -/
noncomputable def bCrit (K beta delta : ℝ) : ℝ :=
  1 + delta / (beta * K)

theorem bCrit_def (K beta delta : ℝ) :
    bCrit K beta delta = 1 + delta / (beta * K) := by rfl

theorem one_lt_bCrit {K beta delta : ℝ} (hK : 0 < K) (hbeta : 0 < beta) (hdelta : 0 < delta) :
    1 < bCrit K beta delta := by
  rw [bCrit_def]
  exact lt_add_of_pos_right 1 (by positivity)

theorem basicReprNumber_sub_one_eq {K beta b delta : ℝ} (hden : beta * K + delta ≠ 0) :
    basicReprNumber K beta b delta - 1 = (K * beta * (b - 1) - delta) / (beta * K + delta) := by
  rw [basicReprNumber_def]
  field_simp [hden]
  ring

theorem basicReprNumber_eq_div_bCrit {K beta b delta : ℝ} (hK : 0 < K) (hbeta : 0 < beta)
    (hden : beta * K + delta ≠ 0) :
    basicReprNumber K beta b delta = b / bCrit K beta delta := by
  rw [basicReprNumber_def, bCrit_def]
  field_simp [hK.ne', hbeta.ne', hden]

theorem one_lt_basicReprNumber_iff {K beta b delta : ℝ} (hK : 0 < K) (hbeta : 0 < beta)
    (hdelta : 0 < delta) :
    1 < basicReprNumber K beta b delta ↔ bCrit K beta delta < b := by
  have hden : 0 < beta * K + delta := by positivity
  rw [basicReprNumber_eq_div_bCrit hK hbeta hden.ne',
    one_lt_div (one_pos.trans (one_lt_bCrit hK hbeta hdelta))]

theorem basicReprNumber_lt_one_iff {K beta b delta : ℝ} (hK : 0 < K) (hbeta : 0 < beta)
    (hdelta : 0 < delta) :
    basicReprNumber K beta b delta < 1 ↔ b < bCrit K beta delta := by
  have hden : 0 < beta * K + delta := by positivity
  rw [basicReprNumber_eq_div_bCrit hK hbeta hden.ne',
    div_lt_one (one_pos.trans (one_lt_bCrit hK hbeta hdelta))]

theorem basicReprNumber_eq_one_iff {K beta b delta : ℝ} (hK : 0 < K) (hbeta : 0 < beta)
    (hdelta : 0 < delta) :
    basicReprNumber K beta b delta = 1 ↔ b = bCrit K beta delta := by
  have hden : 0 < beta * K + delta := by positivity
  rw [basicReprNumber_eq_div_bCrit hK hbeta hden.ne',
    div_eq_one_iff_eq (one_pos.trans (one_lt_bCrit hK hbeta hdelta)).ne']

/-- Trivial equilibrium `E_0 = (0, 0, 0)` of the 3D viral model. -/
def viralE0 : Fin 3 → ℝ := ![0, 0, 0]

theorem viralE0_def : viralE0 = ![0, 0, 0] := by rfl

@[simp] theorem viralE0_apply_zero : viralE0 0 = 0 := by rfl
@[simp] theorem viralE0_apply_one : viralE0 1 = 0 := by rfl
@[simp] theorem viralE0_apply_two : viralE0 2 = 0 := by rfl

/-- Infection-free tumor equilibrium `E_K = (K, 0, 0)` of the 3D viral model. -/
def viralEK (K : ℝ) : Fin 3 → ℝ := ![K, 0, 0]

theorem viralEK_def (K : ℝ) : viralEK K = ![K, 0, 0] := by rfl

@[simp] theorem viralEK_apply_zero (K : ℝ) : viralEK K 0 = K := by rfl
@[simp] theorem viralEK_apply_one (K : ℝ) : viralEK K 1 = 0 := by rfl
@[simp] theorem viralEK_apply_two (K : ℝ) : viralEK K 2 = 0 := by rfl

/-- Endemic tumor-virus equilibrium `E_*` of the 3D viral model (`3.tex:19-21`). -/
noncomputable def viralEStar (lam K beta gamma b delta : ℝ) : Fin 3 → ℝ :=
  ![delta / (beta * (b - 1)),
    lam * (delta / (beta * (b - 1))) *
      (K * beta * (b - 1) - delta) / (K * beta * gamma * (b - 1) + lam * delta),
    lam * (gamma / beta) *
      (K * beta * (b - 1) - delta) / (K * beta * gamma * (b - 1) + lam * delta)]

theorem viralEStar_def (lam K beta gamma b delta : ℝ) :
    viralEStar lam K beta gamma b delta =
      ![delta / (beta * (b - 1)),
        lam * (delta / (beta * (b - 1))) *
          (K * beta * (b - 1) - delta) / (K * beta * gamma * (b - 1) + lam * delta),
        lam * (gamma / beta) *
          (K * beta * (b - 1) - delta) / (K * beta * gamma * (b - 1) + lam * delta)] := by rfl

@[simp] theorem viralEStar_apply_zero (lam K beta gamma b delta : ℝ) :
    viralEStar lam K beta gamma b delta 0 = delta / (beta * (b - 1)) := by rfl

@[simp] theorem viralEStar_apply_one (lam K beta gamma b delta : ℝ) :
    viralEStar lam K beta gamma b delta 1 =
      lam * (delta / (beta * (b - 1))) *
        (K * beta * (b - 1) - delta) / (K * beta * gamma * (b - 1) + lam * delta) := by rfl

@[simp] theorem viralEStar_apply_two (lam K beta gamma b delta : ℝ) :
    viralEStar lam K beta gamma b delta 2 =
      lam * (gamma / beta) *
        (K * beta * (b - 1) - delta) / (K * beta * gamma * (b - 1) + lam * delta) := by rfl

/-- Trivial equilibrium `E_0 = (0, 0, 0, 0)` of the 4D model. -/
def viroE0 : Fin 4 → ℝ := ![0, 0, 0, 0]

theorem viroE0_def : viroE0 = ![0, 0, 0, 0] := by rfl

@[simp] theorem viroE0_apply_zero : viroE0 0 = 0 := by rfl
@[simp] theorem viroE0_apply_one : viroE0 1 = 0 := by rfl
@[simp] theorem viroE0_apply_two : viroE0 2 = 0 := by rfl
@[simp] theorem viroE0_apply_three : viroE0 3 = 0 := by rfl

/-- Infection-free tumor equilibrium `E_K = (K, 0, 0, 0)` of the 4D model. -/
def viroEK (K : ℝ) : Fin 4 → ℝ := ![K, 0, 0, 0]

theorem viroEK_def (K : ℝ) : viroEK K = ![K, 0, 0, 0] := by rfl

@[simp] theorem viroEK_apply_zero (K : ℝ) : viroEK K 0 = K := by rfl
@[simp] theorem viroEK_apply_one (K : ℝ) : viroEK K 1 = 0 := by rfl
@[simp] theorem viroEK_apply_two (K : ℝ) : viroEK K 2 = 0 := by rfl
@[simp] theorem viroEK_apply_three (K : ℝ) : viroEK K 3 = 0 := by rfl

/-- Immune-free boundary equilibrium `E_* = (x_*, y_*, v_*, 0)` of the 4D model (`\eqref{Es}`). -/
noncomputable def viroEStar (lam K beta gamma b delta : ℝ) : Fin 4 → ℝ :=
  ![viralEStar lam K beta gamma b delta 0,
    viralEStar lam K beta gamma b delta 1,
    viralEStar lam K beta gamma b delta 2,
    0]

theorem viroEStar_def (lam K beta gamma b delta : ℝ) :
    viroEStar lam K beta gamma b delta =
      ![viralEStar lam K beta gamma b delta 0,
        viralEStar lam K beta gamma b delta 1,
        viralEStar lam K beta gamma b delta 2,
        0] := by rfl

@[simp] theorem viroEStar_apply_zero (lam K beta gamma b delta : ℝ) :
    viroEStar lam K beta gamma b delta 0 = delta / (beta * (b - 1)) := by rfl

@[simp] theorem viroEStar_apply_one (lam K beta gamma b delta : ℝ) :
    viroEStar lam K beta gamma b delta 1 =
      lam * (delta / (beta * (b - 1))) *
        (K * beta * (b - 1) - delta) / (K * beta * gamma * (b - 1) + lam * delta) := by rfl

@[simp] theorem viroEStar_apply_two (lam K beta gamma b delta : ℝ) :
    viroEStar lam K beta gamma b delta 2 =
      lam * (gamma / beta) *
        (K * beta * (b - 1) - delta) / (K * beta * gamma * (b - 1) + lam * delta) := by rfl

@[simp] theorem viroEStar_apply_three (lam K beta gamma b delta : ℝ) :
    viroEStar lam K beta gamma b delta 3 = 0 := by rfl

/-- Unphysical boundary equilibrium `E_N` with `x = 0` and `z = -γ / β_y < 0` (`bd.tex:13`). -/
noncomputable def viroEN (rho betaY gamma b delta betaV c : ℝ) (eps : ℕ) : Fin 4 → ℝ :=
  let ye := c / (rho * betaY)
  if eps = 0 then
    ![0, ye, -ye * (b * gamma * betaY) / (gamma * betaV - delta * betaY), -gamma / betaY]
  else
    ![0, -ye * (gamma / betaY), ye * (gamma ^ 2 * b) / (gamma * betaV - delta * betaY),
      -gamma / betaY]

theorem viroEN_def (rho betaY gamma b delta betaV c : ℝ) (eps : ℕ) :
    viroEN rho betaY gamma b delta betaV c eps =
      let ye := c / (rho * betaY)
      if eps = 0 then
        ![0, ye, -ye * (b * gamma * betaY) / (gamma * betaV - delta * betaY), -gamma / betaY]
      else
        ![0, -ye * (gamma / betaY), ye * (gamma ^ 2 * b) / (gamma * betaV - delta * betaY),
          -gamma / betaY] := by rfl

@[simp] theorem viroEN_zero (rho betaY gamma b delta betaV c : ℝ) :
    viroEN rho betaY gamma b delta betaV c 0 =
      ![0, c / (rho * betaY),
        -(c / (rho * betaY)) * (b * gamma * betaY) / (gamma * betaV - delta * betaY),
        -gamma / betaY] := by
  simp [viroEN_def]

@[simp] theorem viroEN_one (rho betaY gamma b delta betaV c : ℝ) :
    viroEN rho betaY gamma b delta betaV c 1 =
      ![0, -(c / (rho * betaY)) * (gamma / betaY),
        (c / (rho * betaY)) * (gamma ^ 2 * b) / (gamma * betaV - delta * betaY),
        -gamma / betaY] := by
  simp [viroEN_def]

theorem viroEStar_one_eq_R0_form {lam K beta gamma b delta : ℝ} (hb0 : b ≠ 0)
    (hden2 : beta * K + delta ≠ 0) :
    viroEStar lam K beta gamma b delta 1 =
      (delta / (beta * (b - 1))) * (b * lam * (basicReprNumber K beta b delta - 1)) /
        (lam * (b - basicReprNumber K beta b delta) +
          (b - 1) * gamma * basicReprNumber K beta b delta) := by
  simp only [viroEStar_apply_one, basicReprNumber_def]
  have hden4 :
      lam * (b - beta * K / (beta * K + delta) * b) +
        (b - 1) * gamma * (beta * K / (beta * K + delta) * b) =
        b * (K * beta * gamma * (b - 1) + lam * delta) / (beta * K + delta) := by
    field_simp [hden2]
    ring
  rw [hden4]
  field_simp [hb0, hden2]
  ring

/-! ### 3. Jacobians, Fréchet Derivatives, and Smoothness -/

/-- Jacobian matrix `J_3(u)` of `viralField3` at `u : Fin 3 → ℝ`. -/
noncomputable def viralJacobian3 (lam K beta gamma b delta : ℝ) (u : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => lam - lam * (2 * u 0 + u 1) / K - beta * u 2
    | 0, 1 => -lam * u 0 / K
    | 0, 2 => -beta * u 0
    | 1, 0 => beta * u 2
    | 1, 1 => -gamma
    | 1, 2 => beta * u 0
    | 2, 0 => -beta * u 2
    | 2, 1 => b * gamma
    | 2, 2 => -beta * u 0 - delta

theorem viralJacobian3_def (lam K beta gamma b delta : ℝ) (u : Fin 3 → ℝ) :
    viralJacobian3 lam K beta gamma b delta u =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => lam - lam * (2 * u 0 + u 1) / K - beta * u 2
        | 0, 1 => -lam * u 0 / K
        | 0, 2 => -beta * u 0
        | 1, 0 => beta * u 2
        | 1, 1 => -gamma
        | 1, 2 => beta * u 0
        | 2, 0 => -beta * u 2
        | 2, 1 => b * gamma
        | 2, 2 => -beta * u 0 - delta := by rfl

@[simp] theorem viralJacobian3_0_0 (lam K beta gamma b delta : ℝ) (u : Fin 3 → ℝ) :
    viralJacobian3 lam K beta gamma b delta u 0 0 =
      lam - lam * (2 * u 0 + u 1) / K - beta * u 2 := by rfl

@[simp] theorem viralJacobian3_0_1 (lam K beta gamma b delta : ℝ) (u : Fin 3 → ℝ) :
    viralJacobian3 lam K beta gamma b delta u 0 1 = -lam * u 0 / K := by rfl

@[simp] theorem viralJacobian3_0_2 (lam K beta gamma b delta : ℝ) (u : Fin 3 → ℝ) :
    viralJacobian3 lam K beta gamma b delta u 0 2 = -beta * u 0 := by rfl

@[simp] theorem viralJacobian3_1_0 (lam K beta gamma b delta : ℝ) (u : Fin 3 → ℝ) :
    viralJacobian3 lam K beta gamma b delta u 1 0 = beta * u 2 := by rfl

@[simp] theorem viralJacobian3_1_1 (lam K beta gamma b delta : ℝ) (u : Fin 3 → ℝ) :
    viralJacobian3 lam K beta gamma b delta u 1 1 = -gamma := by rfl

@[simp] theorem viralJacobian3_1_2 (lam K beta gamma b delta : ℝ) (u : Fin 3 → ℝ) :
    viralJacobian3 lam K beta gamma b delta u 1 2 = beta * u 0 := by rfl

@[simp] theorem viralJacobian3_2_0 (lam K beta gamma b delta : ℝ) (u : Fin 3 → ℝ) :
    viralJacobian3 lam K beta gamma b delta u 2 0 = -beta * u 2 := by rfl

@[simp] theorem viralJacobian3_2_1 (lam K beta gamma b delta : ℝ) (u : Fin 3 → ℝ) :
    viralJacobian3 lam K beta gamma b delta u 2 1 = b * gamma := by rfl

@[simp] theorem viralJacobian3_2_2 (lam K beta gamma b delta : ℝ) (u : Fin 3 → ℝ) :
    viralJacobian3 lam K beta gamma b delta u 2 2 = -beta * u 0 - delta := by rfl

/-- Jacobian matrix `J(u)` of `viroField` at `u : Fin 4 → ℝ`. -/
noncomputable def viroJacobian (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ)
    (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => lam - lam * (2 * u 0 + u 1) / K - beta * u 2
    | 0, 1 => -lam * u 0 / K
    | 0, 2 => -beta * u 0
    | 0, 3 => 0
    | 1, 0 => beta * u 2
    | 1, 1 => -gamma - betaY * u 3
    | 1, 2 => beta * u 0
    | 1, 3 => -betaY * u 1
    | 2, 0 => -beta * u 2
    | 2, 1 => b * gamma
    | 2, 2 => -beta * u 0 - delta - betaV * u 3
    | 2, 3 => -betaV * u 2
    | 3, 0 => 0
    | 3, 1 => rho * betaY * u 3
    | 3, 2 => 0
    | 3, 3 => rho * betaY * u 1 - c * ((eps : ℝ) + 1) * u 3 ^ eps

theorem viroJacobian_def (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ)
    (u : Fin 4 → ℝ) :
    viroJacobian lam K beta rho betaY gamma b delta betaV c eps u =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => lam - lam * (2 * u 0 + u 1) / K - beta * u 2
        | 0, 1 => -lam * u 0 / K
        | 0, 2 => -beta * u 0
        | 0, 3 => 0
        | 1, 0 => beta * u 2
        | 1, 1 => -gamma - betaY * u 3
        | 1, 2 => beta * u 0
        | 1, 3 => -betaY * u 1
        | 2, 0 => -beta * u 2
        | 2, 1 => b * gamma
        | 2, 2 => -beta * u 0 - delta - betaV * u 3
        | 2, 3 => -betaV * u 2
        | 3, 0 => 0
        | 3, 1 => rho * betaY * u 3
        | 3, 2 => 0
        | 3, 3 => rho * betaY * u 1 - c * ((eps : ℝ) + 1) * u 3 ^ eps := by rfl

@[simp] theorem viroJacobian_0_0 (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ)
    (u : Fin 4 → ℝ) :
    viroJacobian lam K beta rho betaY gamma b delta betaV c eps u 0 0 =
      lam - lam * (2 * u 0 + u 1) / K - beta * u 2 := by rfl

@[simp] theorem viroJacobian_0_1 (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ)
    (u : Fin 4 → ℝ) :
    viroJacobian lam K beta rho betaY gamma b delta betaV c eps u 0 1 = -lam * u 0 / K := by rfl

@[simp] theorem viroJacobian_0_2 (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ)
    (u : Fin 4 → ℝ) :
    viroJacobian lam K beta rho betaY gamma b delta betaV c eps u 0 2 = -beta * u 0 := by rfl

@[simp] theorem viroJacobian_0_3 (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ)
    (u : Fin 4 → ℝ) :
    viroJacobian lam K beta rho betaY gamma b delta betaV c eps u 0 3 = 0 := by rfl

@[simp] theorem viroJacobian_1_0 (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ)
    (u : Fin 4 → ℝ) :
    viroJacobian lam K beta rho betaY gamma b delta betaV c eps u 1 0 = beta * u 2 := by rfl

@[simp] theorem viroJacobian_1_1 (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ)
    (u : Fin 4 → ℝ) :
    viroJacobian lam K beta rho betaY gamma b delta betaV c eps u 1 1 =
      -gamma - betaY * u 3 := by rfl

@[simp] theorem viroJacobian_1_2 (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ)
    (u : Fin 4 → ℝ) :
    viroJacobian lam K beta rho betaY gamma b delta betaV c eps u 1 2 = beta * u 0 := by rfl

@[simp] theorem viroJacobian_1_3 (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ)
    (u : Fin 4 → ℝ) :
    viroJacobian lam K beta rho betaY gamma b delta betaV c eps u 1 3 = -betaY * u 1 := by rfl

@[simp] theorem viroJacobian_2_0 (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ)
    (u : Fin 4 → ℝ) :
    viroJacobian lam K beta rho betaY gamma b delta betaV c eps u 2 0 = -beta * u 2 := by rfl

@[simp] theorem viroJacobian_2_1 (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ)
    (u : Fin 4 → ℝ) :
    viroJacobian lam K beta rho betaY gamma b delta betaV c eps u 2 1 = b * gamma := by rfl

@[simp] theorem viroJacobian_2_2 (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ)
    (u : Fin 4 → ℝ) :
    viroJacobian lam K beta rho betaY gamma b delta betaV c eps u 2 2 =
      -beta * u 0 - delta - betaV * u 3 := by rfl

@[simp] theorem viroJacobian_2_3 (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ)
    (u : Fin 4 → ℝ) :
    viroJacobian lam K beta rho betaY gamma b delta betaV c eps u 2 3 = -betaV * u 2 := by rfl

@[simp] theorem viroJacobian_3_0 (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ)
    (u : Fin 4 → ℝ) :
    viroJacobian lam K beta rho betaY gamma b delta betaV c eps u 3 0 = 0 := by rfl

@[simp] theorem viroJacobian_3_1 (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ)
    (u : Fin 4 → ℝ) :
    viroJacobian lam K beta rho betaY gamma b delta betaV c eps u 3 1 = rho * betaY * u 3 := by rfl

@[simp] theorem viroJacobian_3_2 (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ)
    (u : Fin 4 → ℝ) :
    viroJacobian lam K beta rho betaY gamma b delta betaV c eps u 3 2 = 0 := by rfl

@[simp] theorem viroJacobian_3_3 (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ)
    (u : Fin 4 → ℝ) :
    viroJacobian lam K beta rho betaY gamma b delta betaV c eps u 3 3 =
      rho * betaY * u 1 - c * ((eps : ℝ) + 1) * u 3 ^ eps := by rfl

private lemma hasFDerivAt_proj_fin {n : ℕ} (i : Fin n) (u : Fin n → ℝ) :
    HasFDerivAt (fun x : Fin n → ℝ ↦ x i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) u :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt

/-- Smoothness (`C^∞`) of the 3D viral vector field. -/
theorem contDiff_viralField3 (lam K beta gamma b delta : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (viralField3 lam K beta gamma b delta) := by
  rw [contDiff_pi]
  rintro ⟨i, hi⟩
  rcases i with _ | _ | _ | i
  · change ContDiff ℝ (⊤ : ℕ∞) fun u : Fin 3 → ℝ ↦ viralField3 lam K beta gamma b delta u 0
    simp only [viralField3_apply_zero]; fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) fun u : Fin 3 → ℝ ↦ viralField3 lam K beta gamma b delta u 1
    simp only [viralField3_apply_one]; fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) fun u : Fin 3 → ℝ ↦ viralField3 lam K beta gamma b delta u 2
    simp only [viralField3_apply_two]; fun_prop
  · omega

theorem contDiff_one_viralField3 (lam K beta gamma b delta : ℝ) :
    ContDiff ℝ 1 (viralField3 lam K beta gamma b delta) :=
  (contDiff_viralField3 lam K beta gamma b delta).of_le (by simp)

/-- Fréchet derivative of `viralField3` equals `viralJacobian3` at every `u : Fin 3 → ℝ`. -/
theorem hasFDerivAt_viralField3 (lam K beta gamma b delta : ℝ) (u : Fin 3 → ℝ) :
    HasFDerivAt (viralField3 lam K beta gamma b delta)
      (LinearMap.toContinuousLinearMap
        (viralJacobian3 lam K beta gamma b delta u).mulVecLin) u := by
  have h0 := hasFDerivAt_proj_fin (0 : Fin 3) u
  have h1 := hasFDerivAt_proj_fin (1 : Fin 3) u
  have h2 := hasFDerivAt_proj_fin (2 : Fin 3) u
  have h0f :=
    (((h0.const_mul lam).mul ((hasFDerivAt_const (1 : ℝ) u).sub ((h0.add h1).mul_const K⁻¹))).sub
      ((h0.const_mul beta).mul h2))
  have h1f := ((h0.const_mul beta).mul h2).sub (h1.const_mul gamma)
  have h2f :=
    ((h1.const_mul (b * gamma)).sub ((h0.const_mul beta).mul h2)).sub (h2.const_mul delta)
  let L : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun i ↦
    ∑ j : Fin 3, (viralJacobian3 lam K beta gamma b delta u i j) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j
  have hcoord : ∀ i : Fin 3,
      HasFDerivAt (fun x : Fin 3 → ℝ ↦ viralField3 lam K beta gamma b delta x i) (L i) u := by
    rintro ⟨i, hi⟩
    rcases i with _ | _ | _ | i
    · change HasFDerivAt (fun x : Fin 3 → ℝ ↦ viralField3 lam K beta gamma b delta x 0) (L 0) u
      refine (h0f.congr_fderiv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by simp [div_eq_mul_inv])
      ext v; simp [L, Fin.sum_univ_three]; ring
    · change HasFDerivAt (fun x : Fin 3 → ℝ ↦ viralField3 lam K beta gamma b delta x 1) (L 1) u
      refine (h1f.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
      ext v; simp [L, Fin.sum_univ_three]; ring
    · change HasFDerivAt (fun x : Fin 3 → ℝ ↦ viralField3 lam K beta gamma b delta x 2) (L 2) u
      refine (h2f.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
      ext v; simp [L, Fin.sum_univ_three]; ring
    · omega
  refine (hasFDerivAt_pi.mpr hcoord).congr_fderiv ?_
  ext v i
  fin_cases i <;> simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]

/-- Smoothness (`C^∞`) of the unified 4D viro-therapy vector field. -/
theorem contDiff_viroField (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (viroField lam K beta rho betaY gamma b delta betaV c eps) := by
  rw [contDiff_pi]
  rintro ⟨i, hi⟩
  rcases i with _ | _ | _ | _ | i
  · change ContDiff ℝ (⊤ : ℕ∞) fun u : Fin 4 → ℝ ↦
      viroField lam K beta rho betaY gamma b delta betaV c eps u 0
    simp only [viroField_apply_zero]; fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) fun u : Fin 4 → ℝ ↦
      viroField lam K beta rho betaY gamma b delta betaV c eps u 1
    simp only [viroField_apply_one]; fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) fun u : Fin 4 → ℝ ↦
      viroField lam K beta rho betaY gamma b delta betaV c eps u 2
    simp only [viroField_apply_two]; fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) fun u : Fin 4 → ℝ ↦
      viroField lam K beta rho betaY gamma b delta betaV c eps u 3
    simp only [viroField_apply_three]; fun_prop
  · omega

theorem contDiff_one_viroField (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ) :
    ContDiff ℝ 1 (viroField lam K beta rho betaY gamma b delta betaV c eps) :=
  (contDiff_viroField lam K beta rho betaY gamma b delta betaV c eps).of_le (by simp)

/-- Fréchet derivative of `viroField` equals `viroJacobian` at every `u : Fin 4 → ℝ`. -/
theorem hasFDerivAt_viroField (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ)
    (u : Fin 4 → ℝ) :
    HasFDerivAt (viroField lam K beta rho betaY gamma b delta betaV c eps)
      (LinearMap.toContinuousLinearMap
        (viroJacobian lam K beta rho betaY gamma b delta betaV c eps u).mulVecLin) u := by
  have h0 := hasFDerivAt_proj_fin (0 : Fin 4) u
  have h1 := hasFDerivAt_proj_fin (1 : Fin 4) u
  have h2 := hasFDerivAt_proj_fin (2 : Fin 4) u
  have h3 := hasFDerivAt_proj_fin (3 : Fin 4) u
  have h0f :=
    (((h0.const_mul lam).mul ((hasFDerivAt_const (1 : ℝ) u).sub ((h0.add h1).mul_const K⁻¹))).sub
      ((h0.const_mul beta).mul h2))
  have h1f :=
    (((h0.const_mul beta).mul h2).sub (h1.const_mul gamma)).sub ((h1.const_mul betaY).mul h3)
  have h2f :=
    (((h1.const_mul (b * gamma)).sub ((h0.const_mul beta).mul h2)).sub (h2.const_mul delta)).sub
      ((h2.const_mul betaV).mul h3)
  have h3f := h3.mul ((h1.const_mul (rho * betaY)).sub ((h3.pow eps).const_mul c))
  let L : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := fun i ↦
    ∑ j : Fin 4, (viroJacobian lam K beta rho betaY gamma b delta betaV c eps u i j) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j
  have hcoord : ∀ i : Fin 4,
      HasFDerivAt
        (fun x : Fin 4 → ℝ ↦ viroField lam K beta rho betaY gamma b delta betaV c eps x i)
        (L i) u := by
    rintro ⟨i, hi⟩
    rcases i with _ | _ | _ | _ | i
    · change HasFDerivAt
        (fun x : Fin 4 → ℝ ↦ viroField lam K beta rho betaY gamma b delta betaV c eps x 0) (L 0) u
      refine (h0f.congr_fderiv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by simp [div_eq_mul_inv])
      ext v; simp [L, Fin.sum_univ_four]; ring
    · change HasFDerivAt
        (fun x : Fin 4 → ℝ ↦ viroField lam K beta rho betaY gamma b delta betaV c eps x 1) (L 1) u
      refine (h1f.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
      ext v; simp [L, Fin.sum_univ_four]; ring
    · change HasFDerivAt
        (fun x : Fin 4 → ℝ ↦ viroField lam K beta rho betaY gamma b delta betaV c eps x 2) (L 2) u
      refine (h2f.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
      ext v; simp [L, Fin.sum_univ_four]; ring
    · change HasFDerivAt
        (fun x : Fin 4 → ℝ ↦ viroField lam K beta rho betaY gamma b delta betaV c eps x 3) (L 3) u
      refine (h3f.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
      cases eps with
      | zero => ext v; simp [L, Fin.sum_univ_four]; ring
      | succ k => ext v; simp [L, Fin.sum_univ_four]; ring
    · omega
  refine (hasFDerivAt_pi.mpr hcoord).congr_fderiv ?_
  ext v i
  fin_cases i <;> simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm]

/-! ### 4. ODE Invariance, Barriers, Instability, and Hurwitz Bridges on `Fin n → ℝ` -/

private lemma hasDerivAt_sq_min_zero_real (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (min u 0) ^ 2) (2 * min x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun u : ℝ ↦ (min u 0) ^ 2) =ᶠ[𝓝 x] (fun u : ℝ ↦ u ^ 2) :=
      (eventually_lt_nhds hx).mono fun u (hu : u < 0) ↦ by dsimp only; rw [min_eq_left hu.le]
    simpa [min_eq_left hx.le] using (hasDerivAt_pow 2 x).congr_of_eventuallyEq hev
  · rw [min_self, mul_zero, hasDerivAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with u hu
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
    have hmin : |min u 0| ≤ |u| := by
      rcases le_total u 0 with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, abs_zero]; exact abs_nonneg u
    calc ‖(min u 0) ^ 2 - (min (0 : ℝ) 0) ^ 2 - (u - 0) • (0 : ℝ)‖
        = |min u 0| ^ 2 := by simp [sq_abs]
      _ ≤ |u| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmin 2
      _ = |u| * |u| := sq _
      _ ≤ c * |u| := mul_le_mul_of_nonneg_right hu.le (abs_nonneg _)
      _ = c * ‖u - 0‖ := by simp [Real.norm_eq_abs]
  · have hev : (fun u : ℝ ↦ (min u 0) ^ 2) =ᶠ[𝓝 x] (fun _ : ℝ ↦ (0 : ℝ)) :=
      (eventually_gt_nhds hx).mono fun u (hu : 0 < u) ↦ by
        dsimp only; rw [min_eq_right hu.le, zero_pow two_ne_zero]
    simpa [min_eq_right hx.le] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_sq_max_zero_real (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (max u 0) ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun u : ℝ ↦ (max u 0) ^ 2) =ᶠ[𝓝 x] (fun _ : ℝ ↦ (0 : ℝ)) :=
      (eventually_lt_nhds hx).mono fun u (hu : u < 0) ↦ by
        dsimp only; rw [max_eq_right hu.le, zero_pow two_ne_zero]
    simpa [max_eq_right hx.le] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with u hu
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
    have hmax : |max u 0| ≤ |u| := by
      rcases le_total u 0 with h | h
      · rw [max_eq_right h, abs_zero]; exact abs_nonneg u
      · rw [max_eq_left h]
    calc ‖(max u 0) ^ 2 - (max (0 : ℝ) 0) ^ 2 - (u - 0) • (0 : ℝ)‖
        = |max u 0| ^ 2 := by simp [sq_abs]
      _ ≤ |u| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmax 2
      _ = |u| * |u| := sq _
      _ ≤ c * |u| := mul_le_mul_of_nonneg_right hu.le (abs_nonneg _)
      _ = c * ‖u - 0‖ := by simp [Real.norm_eq_abs]
  · have hev : (fun u : ℝ ↦ (max u 0) ^ 2) =ᶠ[𝓝 x] (fun u : ℝ ↦ u ^ 2) :=
      (eventually_gt_nhds hx).mono fun u (hu : 0 < u) ↦ by dsimp only; rw [max_eq_left hu.le]
    simpa [max_eq_left hx.le] using (hasDerivAt_pow 2 x).congr_of_eventuallyEq hev

private lemma contDiffAt_locallyLipschitzOn_univ {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ 1 f) : LocallyLipschitzOn univ f := fun x _ ↦
  let ⟨K, t, ht, hK⟩ := (hf.contDiffAt (x := x)).exists_lipschitzOnWith
  ⟨K, t, nhdsWithin_le_nhds ht, hK⟩

private lemma exists_lipschitz_on_closedBall {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ContDiff ℝ 1 f) (R : ℝ) :
    ∃ L ≥ (0 : ℝ), ∀ u ∈ closedBall (0 : Fin n → ℝ) R,
      ∀ v ∈ closedBall (0 : Fin n → ℝ) R, ‖f u - f v‖ ≤ L * ‖u - v‖ := by
  by_cases hR : R < 0
  · refine ⟨0, le_rfl, fun u hu _ _ ↦ ?_⟩
    exfalso; linarith [norm_nonneg u, mem_closedBall_zero_iff.mp hu]
  · push Not at hR
    have hcont : ContinuousOn (fun x ↦ ‖fderiv ℝ f x‖) (closedBall (0 : Fin n → ℝ) R) :=
      (hf.continuous_fderiv (by simp)).norm.continuousOn
    obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : Fin n → ℝ) R).bddAbove_image hcont
    refine ⟨max L 0, le_max_right _ _, fun u hu v hv ↦ ?_⟩
    have hbound : ∀ x ∈ closedBall (0 : Fin n → ℝ) R,
        ‖fderiv ℝ f x‖ ≤ max L 0 := fun x hx ↦
      (hL ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    exact (convex_closedBall (0 : Fin n → ℝ) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ ↦ (hf.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt) hbound hv hu

/-- **Forward invariance of the nonnegative orthant on `Fin n → ℝ`** for any `C¹` inward-pointing
vector field along a local forward ODE solution on `[0, T]`. -/
theorem mem_nonnegOrthant_of_inward_fin {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : ℝ → Fin n → ℝ} {T : ℝ}
    (hf : ContDiff ℝ 1 f) (hT : 0 ≤ T) (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (f (x t)) (Ici t) t)
    (hx0 : ∀ i, 0 ≤ x 0 i)
    (hinward : ∀ y : Fin n → ℝ, (∀ j, 0 ≤ y j) → ∀ i, y i = 0 → 0 ≤ f y i) :
    ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ x t i := by
  by_cases hn : n = 0
  · subst hn; intro _ _ i; exact Fin.elim0 i
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · intro t ht; rw [show t = 0 by linarith [ht.1, ht.2]]; exact hx0
  have hK_img : IsCompact (x '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hx_cont
  obtain ⟨R, hR⟩ := hK_img.isBounded.subset_closedBall (0 : Fin n → ℝ)
  obtain ⟨L, hL0, hLip⟩ := exists_lipschitz_on_closedBall hf R
  let E : ℝ → ℝ := fun t ↦ ∑ i : Fin n, (min (x t i) 0) ^ 2
  let E' : ℝ → ℝ := fun t ↦ 2 * ∑ i : Fin n, min (x t i) 0 * f (x t) i
  have hE_cont : ContinuousOn E (Icc 0 T) := by
    change ContinuousOn (fun t ↦ ∑ i : Fin n, (min (x t i) 0) ^ 2) (Icc 0 T)
    have hterm (i : Fin n) : ContinuousOn (fun t ↦ (min (x t i) 0) ^ 2) (Icc 0 T) :=
      ((continuous_id.min continuous_const).pow 2).comp_continuousOn
        ((continuous_apply i).comp_continuousOn hx_cont)
    fun_prop
  have hE_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt E (E' t) (Ici t) t := fun t ht ↦ by
    have hsum : HasDerivWithinAt E (∑ i : Fin n, 2 * min (x t i) 0 * f (x t) i) (Ici t) t :=
      HasDerivWithinAt.fun_sum fun i _ ↦ by
        have hxi : HasDerivWithinAt (fun s ↦ x s i) (f (x t) i) (Ici t) t :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
            |>.comp_hasDerivWithinAt t (hx_deriv t ht)
        exact (hasDerivAt_sq_min_zero_real (x t i)).comp_hasDerivWithinAt t hxi
    simpa only [E', Finset.mul_sum, mul_assoc] using hsum
  have hE_le : ∀ t ∈ Ico 0 T, E' t ≤ -(-(2 * L * (n : ℝ))) * E t := fun t ht ↦ by
    let yPos : Fin n → ℝ := fun i ↦ max (x t i) 0
    have hxt_ball : x t ∈ closedBall (0 : Fin n → ℝ) R :=
      hR ⟨t, Ico_subset_Icc_self ht, rfl⟩
    have hyPos_ball : yPos ∈ closedBall (0 : Fin n → ℝ) R := by
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg (x t))).mpr (fun i ↦ ?_) |>.trans
        (mem_closedBall_zero_iff.mp hxt_ball)
      rw [Real.norm_eq_abs]
      rcases le_total (x t i) 0 with h | h
      · simp only [yPos, max_eq_right h, abs_zero]; exact norm_nonneg _
      · simp only [yPos, max_eq_left h]
        simpa [Real.norm_eq_abs, abs_of_nonneg h] using norm_le_pi_norm (x t) i
    have hdiff_apply (i : Fin n) : x t i - yPos i = min (x t i) 0 := by
      rcases le_total (x t i) 0 with h | h
      · simp [yPos, max_eq_right h, min_eq_left h]
      · simp [yPos, max_eq_left h, min_eq_right h]
    have hsum_le : ∑ i : Fin n, min (x t i) 0 * f (x t) i ≤
        ∑ i : Fin n, min (x t i) 0 * (f (x t) i - f yPos i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hterm : min (x t i) 0 * f yPos i ≤ 0 := by
        rcases lt_or_ge (x t i) 0 with hlt | hge
        · exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _)
            (hinward yPos (fun j ↦ le_max_right _ _) i (by simp [yPos, max_eq_right hlt.le]))
        · rw [min_eq_right hge, zero_mul]
      linarith
    have hnorm_diff_sq : ‖x t - yPos‖ ^ 2 ≤ E t := by
      have hpi : ‖x t - yPos‖ ≤ Real.sqrt (E t) := by
        rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
        intro i
        rw [Real.norm_eq_abs, Pi.sub_apply, hdiff_apply i, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (min (x t j) 0)) (Finset.mem_univ i))
      have := pow_le_pow_left₀ (norm_nonneg _) hpi 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)] at this
    have hterm_le (i : Fin n) :
        min (x t i) 0 * (f (x t) i - f yPos i) ≤ L * ‖x t - yPos‖ ^ 2 := by
      calc min (x t i) 0 * (f (x t) i - f yPos i)
          ≤ |min (x t i) 0| * |f (x t) i - f yPos i| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ ‖x t - yPos‖ * ‖f (x t) - f yPos‖ := by
            gcongr
            · rw [← hdiff_apply i, ← Pi.sub_apply, ← Real.norm_eq_abs]
              exact norm_le_pi_norm (x t - yPos) i
            · rw [← Pi.sub_apply, ← Real.norm_eq_abs]
              exact norm_le_pi_norm (f (x t) - f yPos) i
        _ ≤ ‖x t - yPos‖ * (L * ‖x t - yPos‖) :=
            mul_le_mul_of_nonneg_left (hLip (x t) hxt_ball yPos hyPos_ball) (norm_nonneg _)
        _ = L * ‖x t - yPos‖ ^ 2 := by ring
    have htot : ∑ i : Fin n, min (x t i) 0 * (f (x t) i - f yPos i) ≤ L * (n : ℝ) * E t := calc
      ∑ i : Fin n, min (x t i) 0 * (f (x t) i - f yPos i)
          ≤ ∑ _ : Fin n, L * ‖x t - yPos‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = (n : ℝ) * (L * ‖x t - yPos‖ ^ 2) := by simp [nsmul_eq_mul]
      _ ≤ (n : ℝ) * (L * E t) := by gcongr
      _ = L * (n : ℝ) * E t := by ring
    dsimp only [E']
    linarith
  have hE0 : E 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [min_eq_right (hx0 i), zero_pow two_ne_zero]
  intro t ht i
  have hEt := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hE_cont hE_deriv hE_le ht
  rw [hE0, zero_mul] at hEt
  have hE_nonneg : 0 ≤ E t := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hE_zero : E t = 0 := le_antisymm hEt hE_nonneg
  have hsq0 : (min (x t i) 0) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hE_zero i (Finset.mem_univ i)
  exact min_eq_right_iff.mp (sq_eq_zero_iff.mp hsq0)

/-- **Upper barrier invariance via quadratic excess**: if `V` is continuous on `[a, b]`,
`V a ≤ B`, and `B ≤ V s → V' s ≤ M * (V s - B)` on `[a, b)`, then `V t ≤ B` for all `t ∈ [a, b]`.
In particular, setting `M = 0` shows `B ≤ V s → V' s ≤ 0` suffices. -/
theorem le_of_hasDerivWithinAt_nonpos_of_ge {V V' : ℝ → ℝ} {a b B M : ℝ}
    (hV : ContinuousOn V (Icc a b))
    (hVd : ∀ s ∈ Ico a b, HasDerivWithinAt V (V' s) (Ici s) s)
    (hVa : V a ≤ B) (hdec : ∀ s ∈ Ico a b, B ≤ V s → V' s ≤ M * (V s - B))
    {t : ℝ} (ht : t ∈ Icc a b) :
    V t ≤ B := by
  let W : ℝ → ℝ := fun s ↦ (max (V s - B) 0) ^ 2
  let W' : ℝ → ℝ := fun s ↦ 2 * max (V s - B) 0 * V' s
  have hW_cont : ContinuousOn W (Icc a b) :=
    ((continuous_id.max continuous_const).pow 2).comp_continuousOn (hV.sub continuousOn_const)
  have hW_deriv : ∀ s ∈ Ico a b, HasDerivWithinAt W (W' s) (Ici s) s := fun s hs ↦ by
    have hd :=
      (hasDerivAt_sq_max_zero_real (V s - B)).comp_hasDerivWithinAt s ((hVd s hs).sub_const B)
    change HasDerivWithinAt ((fun u ↦ (max u 0) ^ 2) ∘ fun x ↦ V x - B) (W' s) (Ici s) s
    exact hd
  have hW_le : ∀ s ∈ Ico a b, W' s ≤ -(-(2 * M)) * W s := fun s hs ↦ by
    dsimp only [W', W]
    rcases le_or_gt B (V s) with hge | hlt
    · have hmax : max (V s - B) 0 = V s - B := max_eq_left (sub_nonneg.mpr hge)
      rw [hmax]
      have h1 := mul_le_mul_of_nonneg_left (hdec s hs hge)
        (mul_nonneg two_pos.le (sub_nonneg.mpr hge))
      linarith
    · have hmax : max (V s - B) 0 = 0 := max_eq_right (sub_nonpos.mpr hlt.le)
      rw [hmax]; simp
  have hWa : W a = 0 := by simp [W, max_eq_right (sub_nonpos.mpr hVa)]
  have hWt := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hW_cont hW_deriv hW_le ht
  rw [hWa, zero_mul] at hWt
  have hsq0 : (max (V t - B) 0) ^ 2 = 0 := le_antisymm hWt (sq_nonneg _)
  have hmax0 : max (V t - B) 0 = 0 := sq_eq_zero_iff.mp hsq0
  linarith [le_max_left (V t - B) 0]

/-- **Coordinate/linear-growth instability on a positively invariant subset `S`**:
if `f : (Fin n → ℝ) → (Fin n → ℝ)` is `C¹`, leaves `S` positively invariant along local forward ODE
solutions, vanishes at `x₀ ∈ S`, and a linear functional `L : (Fin n → ℝ) →L[ℝ] ℝ` satisfies
`μ * (L u - L x₀) ≤ L (f u)` on `S ∩ ball x₀ ε` with seeds `y₀ ∈ S` arbitrarily close to `x₀`
having `L x₀ < L y₀`, then `ODE.IsLocalUnstableOn f S x₀`. -/
theorem isLocalUnstableOn_of_linear_growth_invariant {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {S : Set (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hf : ContDiff ℝ 1 f)
    (hS_inv : ∀ T ≥ 0, ∀ x : ℝ → Fin n → ℝ,
      ODE.IsLocalForwardODESol f univ (x 0) T x → x 0 ∈ S → ∀ t ∈ Icc 0 T, x t ∈ S)
    (hx₀ : x₀ ∈ S) (hf0 : f x₀ = 0)
    (L : (Fin n → ℝ) →L[ℝ] ℝ) {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ)
    (hgrow : ∀ u ∈ S, ‖u - x₀‖ < ε → μ * (L u - L x₀) ≤ L (f u))
    (hseed : ∀ δ > 0, ∃ y₀ ∈ S, ‖y₀ - x₀‖ < δ ∧ L x₀ < L y₀) :
    ODE.IsLocalUnstableOn f S x₀ := by
  classical
  refine ⟨hx₀, hf0, ε, hε, fun δ hδ ↦ ?_⟩
  obtain ⟨y₀, hy₀S, hy₀_ball, hy₀L⟩ := hseed (min δ ε) (lt_min hδ hε)
  have hlip : LocallyLipschitzOn univ f := contDiffAt_locallyLipschitzOn_univ hf
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hlip (mem_univ y₀) with
    ⟨x, hx, _⟩ | ⟨Tmax, _, x, _, hx, _, hexit⟩
  · have hx_in_S : ∀ t ≥ 0, x t ∈ S := fun t ht ↦
      hS_inv t ht x (by simpa [hx.apply_zero] using hx.restrict_Icc ht)
        (by simpa [hx.apply_zero] using hy₀S) t ⟨ht, le_rfl⟩
    have hexit_global : ∃ T ≥ 0, ε ≤ ‖x T - x₀‖ := by
      by_contra hstay
      push Not at hstay
      let V : ℝ → ℝ := fun t ↦ -(L (x t) - L x₀)
      let V' : ℝ → ℝ := fun t ↦ -L (f (x t))
      have hV_cont : ContinuousOn V (Ici 0) :=
        ((L.continuous.comp_continuousOn hx.continuousOn).sub continuousOn_const).neg
      have hV_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Ici t) t := fun t ht ↦
        ((L.hasFDerivAt.comp_hasDerivWithinAt t (hx.hasDerivWithinAt_Ici ht)).sub_const (L x₀)).neg
      have hV_le : ∀ t ∈ Ici (0 : ℝ), V' t ≤ -(-μ) * V t := fun t ht ↦ by
        dsimp only [V', V]
        linarith [hgrow (x t) (hx_in_S t ht) (hstay t ht)]
      have hVt : ∀ t ≥ 0, (L y₀ - L x₀) * Real.exp (μ * t) ≤ L (x t) - L x₀ := fun t ht ↦ by
        have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_deriv hV_le ht
        simp only [V, sub_zero, neg_neg, hx.apply_zero] at hcomp
        linarith
      have hupper : ∀ t ≥ 0, L (x t) - L x₀ ≤ ‖L‖ * ε := fun t ht ↦ by
        calc L (x t) - L x₀ = L (x t - x₀) := (L.map_sub (x t) x₀).symm
          _ ≤ ‖L (x t - x₀)‖ := Real.le_norm_self _
          _ ≤ ‖L‖ * ‖x t - x₀‖ := L.le_opNorm _
          _ ≤ ‖L‖ * ε := mul_le_mul_of_nonneg_left (hstay t ht).le (norm_nonneg L)
      have hten : Tendsto (fun t : ℝ ↦ (L y₀ - L x₀) * Real.exp (μ * t)) atTop atTop :=
        (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hμ)).const_mul_atTop
          (sub_pos.mpr hy₀L)
      obtain ⟨T, _, hTbig⟩ :=
        ((hten.eventually_gt_atTop (‖L‖ * ε)).and (eventually_ge_atTop (0 : ℝ))).exists
      have hT0 : 0 ≤ T := by assumption
      linarith [hVt T hT0, hupper T hT0]
    obtain ⟨T, hT, hT_norm⟩ := hexit_global
    refine ⟨T, hT, x, ⟨hT, rfl, fun t ht ↦ hx_in_S t ht.1, fun t ht ↦ ?_⟩,
      by simpa [hx.apply_zero] using hy₀_ball.trans_le (min_le_left _ _), hT_norm⟩
    exact (hx.hasDerivWithinAt ht.1).mono (Icc_subset_Ici_self)
  · obtain ⟨t₀, ht₀, hout⟩ := hexit (closedBall x₀ ε) (isCompact_closedBall x₀ ε) (subset_univ _)
    have ht₀_ge : 0 ≤ t₀ := ht₀.1
    have hlocal_univ : ODE.IsLocalForwardODESol f univ (x 0) t₀ x := by
      simpa [hx.apply_zero] using hx.restrict_Icc ht₀_ge ht₀.2
    have hx_in_S : ∀ t ∈ Icc 0 t₀, x t ∈ S := fun t ht ↦
      hS_inv t₀ ht₀_ge x hlocal_univ (by simpa [hx.apply_zero] using hy₀S) t ht
    refine ⟨t₀, ht₀_ge, x,
      ⟨ht₀_ge, rfl, hx_in_S, fun t ht ↦ (hx.hasDerivWithinAt ⟨ht.1, ht.2.trans_lt ht₀.2⟩).mono
        fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht₀.2⟩⟩,
      by simpa [hx.apply_zero] using hy₀_ball.trans_le (min_le_left _ _), ?_⟩
    have hnot := hout t₀ ⟨le_rfl, ht₀.2⟩
    rw [mem_closedBall_iff_norm, not_le] at hnot
    exact hnot.le

private lemma lt_barrier_Icc_of_hasDerivWithinAt_nonpos {V V' : ℝ → ℝ} {T B : ℝ}
    (hV : ContinuousOn V (Icc 0 T))
    (hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s)
    (hV0 : V 0 < B) (hdec : ∀ s ∈ Ico 0 T, V s ≤ B → V' s ≤ 0) :
    ∀ t ∈ Icc 0 T, V t < B := by
  intro t ht
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {s ∈ Icc 0 T | B ≤ V s}
  have hS_cl : IsClosed S := hV.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let τ : ℝ := sInf S
  have hτ_mem : τ ∈ S := hS_cl.csInf_mem ⟨t, ht, hnot⟩ ⟨0, fun _ h ↦ h.1.1⟩
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.1.1 fun h0τ ↦ by linarith [h0τ ▸ hτ_mem.2]
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hV.mono (Icc_subset_Icc_right hτ_mem.1.2))
    (fun s hs ↦ hVd s ⟨hs.1, hs.2.trans_le hτ_mem.1.2⟩)
    (fun s hs ↦ by
      have hlt : V s < B := by
        by_contra hge
        push Not at hge
        exact (not_le_of_gt hs.2)
          (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hτ_mem.1.2⟩, hge⟩)
      simpa using hdec s ⟨hs.1, hs.2.trans_le hτ_mem.1.2⟩ hlt.le)
    ⟨hτ_pos.le, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle
  linarith [hτ_mem.2]

private theorem isLyapunovStable_of_hasFDerivAt_isHurwitzStable_inner {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → H} {x₀ : H} {B : H →L[ℝ] H}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f B x₀) (hB : B.IsHurwitzStable) :
    ODE.IsLyapunovStable f x₀ := by
  refine ⟨hf0, fun ε hε ↦ ?_⟩
  let c₁ : ℝ := 1 / (2 * (‖B‖ + 1))
  have hc₁ : 0 < c₁ := by positivity
  have hlow : ∀ u : H, c₁ * ‖u‖ ^ 2 ≤ B.lyapunovQuadratic u := hB.le_lyapunovQuadratic
  obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  have hup : ∀ u : H, B.lyapunovQuadratic u ≤ c₂ * ‖u‖ ^ 2 := fun u ↦ by
    calc B.lyapunovQuadratic u ≤ |B.lyapunovBilinForm u u| := le_abs_self _
      _ ≤ c₂ * ‖u‖ * ‖u‖ := hub u u
      _ = c₂ * ‖u‖ ^ 2 := by ring
  obtain ⟨ρ₁, hρ₁, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfderiv.isLittleO (by positivity : (0 : ℝ) < 1 / (4 * c₂)))
  let ρ : ℝ := min ε ρ₁
  have hρ : 0 < ρ := lt_min hε hρ₁
  let Bbar : ℝ := c₁ * (ρ / 2) ^ 2
  have hBbar : 0 < Bbar := by positivity
  let δ : ℝ := Real.sqrt (Bbar / c₂)
  refine ⟨δ, Real.sqrt_pos.mpr (div_pos hBbar hc₂), fun T _ x hx hinit t ht ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (x s - x₀)
  let V' : ℝ → ℝ := fun s ↦ 2 * B.lyapunovBilinForm (x s - x₀) (f (x s))
  have hV_cont : ContinuousOn V (Icc 0 T) :=
    hB.continuous_lyapunovQuadratic.comp_continuousOn (hx.continuousOn.sub continuousOn_const)
  have hV_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    hB.hasDerivWithinAt_lyapunovQuadratic_comp ((hx.hasDerivWithinAt_Ici hs).sub_const x₀)
  have hV0 : V 0 < Bbar := by
    have hsq : ‖x 0 - x₀‖ ^ 2 < Bbar / c₂ := by
      have h0 := sq_lt_sq' (by linarith [norm_nonneg (x 0 - x₀)]) hinit
      rwa [Real.sq_sqrt (div_pos hBbar hc₂).le] at h0
    calc V 0 ≤ c₂ * ‖x 0 - x₀‖ ^ 2 := hup _
      _ < c₂ * (Bbar / c₂) := mul_lt_mul_of_pos_left hsq hc₂
      _ = Bbar := mul_div_cancel₀ Bbar hc₂.ne'
  have hbelow_norm : ∀ u : H, B.lyapunovQuadratic u ≤ Bbar → ‖u‖ ≤ ρ / 2 := fun u hu ↦
    le_of_sq_le_sq (le_of_mul_le_mul_left ((hlow u).trans hu) hc₁) (by positivity)
  have hV_dec : ∀ s ∈ Ico 0 T, V s ≤ Bbar → V' s ≤ 0 := fun s _ hVs ↦ by
    set u : H := x s - x₀
    have hu_lt : dist (x s) x₀ < ρ₁ := by
      rw [dist_eq_norm]
      exact (hbelow_norm u hVs).trans_lt ((half_lt_self hρ).trans_le (min_le_right ε ρ₁))
    have hrem_s : ‖f (x s) - B u‖ ≤ (1 / (4 * c₂)) * ‖u‖ := by
      simpa only [hf0, sub_zero, u] using hrem hu_lt
    set w : H := f (x s) - B u
    have hV's : V' s = -(‖u‖ ^ 2) + 2 * B.lyapunovBilinForm u w := by
      dsimp only [V']
      rw [show f (x s) = B u + w by simp [w], hB.lyapunovBilinForm_add_right, mul_add,
        hB.two_mul_lyapunovBilinForm_apply]
    have hpert : 2 * B.lyapunovBilinForm u w ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
      have h1 : B.lyapunovBilinForm u w ≤ c₂ * ‖u‖ * ‖w‖ := (le_abs_self _).trans (hub u w)
      have h2 : c₂ * ‖u‖ * ‖w‖ ≤ c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) :=
        mul_le_mul_of_nonneg_left hrem_s (by positivity)
      have h3 : c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) = (1 / 4 : ℝ) * ‖u‖ ^ 2 := by
        field_simp [hc₂.ne']
      linarith
    linarith [sq_nonneg ‖u‖]
  have hVt := lt_barrier_Icc_of_hasDerivWithinAt_nonpos hV_cont hV_deriv hV0 hV_dec t ht
  exact (hbelow_norm (x t - x₀) hVt.le).trans_lt
    ((half_lt_self hρ).trans_le (min_le_left ε ρ₁))

/-- **Matrix-Jacobian local asymptotic stability on `ι → ℝ`**: if `f x₀ = 0` and
`HasFDerivAt f J.mulVecLin.toContinuousLinearMap x₀` with `J.IsHurwitzStable`, then `x₀` is
locally asymptotically stable (`ODE.IsLocallyAsymptoticallyStable f x₀`). -/
theorem isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {J : Matrix ι ι ℝ}
    (hf0 : f x₀ = 0)
    (hfderiv : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (hJ : J.IsHurwitzStable) :
    ODE.IsLocallyAsymptoticallyStable f x₀ := by
  let H := EuclideanSpace ℝ ι
  let e : (ι → ℝ) ≃L[ℝ] H := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toContinuousLinearEquiv
  let A : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap J.mulVecLin
  let B : H →L[ℝ] H := (e : (ι → ℝ) →L[ℝ] H).comp (A.comp (e.symm : H →L[ℝ] (ι → ℝ)))
  have hA : A.IsHurwitzStable :=
    (Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff J).mpr hJ
  have hB : B.IsHurwitzStable := (ContinuousLinearMap.isHurwitzStable_conj_iff e A).mpr hA
  let g : H → H := fun y ↦ e (f (e.symm y))
  have hg0 : g (e x₀) = 0 := by simp [g, hf0]
  have hgderiv : HasFDerivAt g B (e x₀) := by
    have hf' : HasFDerivAt f A (e.symm (e x₀)) := by simpa using hfderiv
    exact (e : (ι → ℝ) →L[ℝ] H).hasFDerivAt.comp (e x₀)
      (hf'.comp (e x₀) (e.symm : H →L[ℝ] (ι → ℝ)).hasFDerivAt)
  have hlyap_g : ODE.IsLyapunovStable g (e x₀) :=
    isLyapunovStable_of_hasFDerivAt_isHurwitzStable_inner hg0 hgderiv hB
  have hlyap_f : ODE.IsLyapunovStable f x₀ := (ODE.isLyapunovStable_conj_iff e f x₀).mp hlyap_g
  obtain ⟨δ, hδ, K, _, α, hα, hdecay⟩ :=
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable one_pos hf0 hfderiv hJ
  refine ⟨hlyap_f, δ, hδ.1, fun x hx h0 ↦ ?_⟩
  have hx_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Ici 0) t :=
    fun t ht ↦ hx.hasDerivWithinAt ht
  have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖x t - x₀‖) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun t : ℝ ↦ K * Real.exp (-α * t) * ‖x 0 - x₀‖)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hdecay x hx.continuousOn hx_deriv h0 t ht).2
    · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
      simpa using (hexp.const_mul K).mul_const ‖x 0 - x₀‖
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim

end Papers.arxiv_2210_00401
