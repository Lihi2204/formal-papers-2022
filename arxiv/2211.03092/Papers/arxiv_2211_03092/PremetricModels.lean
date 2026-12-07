module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakov Itin, "Hilbert's energy-momentum
   tensor extended", arXiv:2211.03092 (v1), https://arxiv.org/abs/2211.03092. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03092.VacuumElectromagnetism

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Premetric Electromagnetism and Premetric Coframe Gravity

This module formalizes Sections 4.3–4.4 ("Premetric electromagnetism" and "Premetric gravity",
`main.tex` lines 768–881) of Yakov Itin, *Hilbert's energy-momentum tensor extended*
(`arXiv:2211.03092v1`):

1. **Section 4.3: Premetric electromagnetism (`main.tex` lines 768–830)**:
   - Algebraic constitutive space `PremetricEMSubmodule` (`χ^{αβγδ} = -χ^{βαγδ} = -χ^{αβδγ}`)
     and the **Hehl–Obukhov `36 = 20 + 15 + 1` irreducible decomposition**:
     - `finrank_premetricEMSubmodule` (`= 36`),
     - `finrank_principalSubmodule` (`= 20`, satisfying `χ^{αβγδ} = χ^{γδαβ}` and `χ^{[αβγδ]} = 0`,
       `main.tex` line 808),
     - `finrank_skewonSubmodule` (`= 15`),
     - `finrank_axionSubmodule` (`= 1`),
     - `hehl_obukhov_decomposition` (`χ = principalPart χ + skewonPart χ + axionPart χ`).
   - Physical vanishing theorems (`main.tex` lines 806–807):
     - `skewon_lagrangian_eq_zero`: skewon constitutive maps contribute `0` to `F ∧ κ F`,
     - `axion_hilbertCurrent_eq_zero`: axion constitutive maps `κ F = φ_ax ∧ F` contribute `0` to
       Hilbert's energy-momentum current `Σ_α`.
   - Premetric electromagnetic field equation `d(κ(dA)) = J` (`premetricEM_eulerLagrange_iff`,
     `main.tex` line 815 from `L = (1 / 2) F ∧ H - A ∧ J`), Hilbert current formula
     (`premetricEM_hilbertCurrent_eq`, `main.tex` lines 819, 824), and `4`D tracelessness
     (`premetricEM_hilbertCurrent_traceless`, `main.tex` line 827).
2. **Section 4.4: Premetric gravity (`main.tex` lines 831–881,
   Eqs. (122)–(131))**:
   - Gravitational field strength `gravFieldStrength C α = dϑ^α` (`dF^α = 0`),
     coframe constitutive relation `H_α^{μν} = (1 / 2) χ_α^{μν}_β^{ρσ} F^β_{ρσ}`
     (Eqs. (124)–(126)), gravitational Maxwell-type Lagrangian
     `gravLagrangianForm` (`-(1 / 2) ∑_α F^α ∧ H_α`), and gravitational
     energy-momentum current `gravEnergyMomentumCurrent` (`main.tex` line 874).
   - Full coframe variational derivation (`premetricGravity_lagrangian_variation` for general
     index-coupled self-adjoint constitutive maps `H_α = ∑_β D_{αβ}(F^β)`,
     `premetricGravity_chi_lagrangian_variation` for `gravExcitationForm`, and
     `premetricGravity_diagonal_lagrangian_variation` for diagonal `HodgeTypeMap`s) and integral
     Euler–Lagrange characterization (`premetricGravity_fieldEquation_iff`) of the premetric
     gravitational field equation `dH_α = {}^{\mathrm{(gr)}}Σ_α + {}^{\mathrm{(mat)}}Σ_α` and
     its Einstein-type form `dH_α - {}^{\mathrm{(gr)}}Σ_α =
     {}^{\mathrm{(mat)}}Σ_α` (`main.tex` line 879).

## Main declarations

- `Papers.arxiv_2211_03092.PremetricEMSubmodule`,
  `Papers.arxiv_2211_03092.principalSubmodule`,
  `Papers.arxiv_2211_03092.skewonSubmodule`,
  `Papers.arxiv_2211_03092.axionSubmodule`
- `Papers.arxiv_2211_03092.finrank_premetricEMSubmodule`,
  `Papers.arxiv_2211_03092.finrank_principalSubmodule`,
  `Papers.arxiv_2211_03092.finrank_skewonSubmodule`,
  `Papers.arxiv_2211_03092.finrank_axionSubmodule`,
  `Papers.arxiv_2211_03092.hehl_obukhov_decomposition`
- `Papers.arxiv_2211_03092.skewon_lagrangian_eq_zero`,
  `Papers.arxiv_2211_03092.axion_hilbertCurrent_eq_zero`
- `Papers.arxiv_2211_03092.premetricEM_eulerLagrange_iff`,
  `Papers.arxiv_2211_03092.premetricEM_hilbertCurrent_eq`,
  `Papers.arxiv_2211_03092.premetricEM_hilbertCurrent_traceless`
- `Papers.arxiv_2211_03092.gravFieldStrength`,
  `Papers.arxiv_2211_03092.gravCoupledConstitutiveMap`,
  `Papers.arxiv_2211_03092.gravLagrangianForm`,
  `Papers.arxiv_2211_03092.gravEnergyMomentumCurrent`,
  `Papers.arxiv_2211_03092.premetricGravity_lagrangian_variation`,
  `Papers.arxiv_2211_03092.premetricGravity_chi_lagrangian_variation`,
  `Papers.arxiv_2211_03092.premetricGravity_fieldEquation_iff`

## Source correspondence

- `main.tex` (`arXiv:2211.03092v1`):
  - Section 4.3, Eq. (113) (lines 768–830): `PremetricEMSubmodule`,
    `hehl_obukhov_decomposition`, `finrank_premetricEMSubmodule`, `finrank_principalSubmodule`,
    `finrank_skewonSubmodule`, `finrank_axionSubmodule`, `skewon_lagrangian_eq_zero`,
    `axion_hilbertCurrent_eq_zero`, `premetricEM_eulerLagrange_iff`,
    `premetricEM_hilbertCurrent_eq`, `premetricEM_hilbertCurrent_traceless`.
  - Section 4.4, Eqs. (122)–(131) (lines 831–881): `gravFieldStrength`,
    `extDeriv_gravFieldStrength`, `gravExcitationComp`, `gravExcitationForm`,
    `gravCoupledConstitutiveMap`, `gravLagrangianForm`, `gravEnergyMomentumCurrent`,
    `gravEnergyMomentumCurrent_eq`, `premetricGravity_lagrangian_variation`,
    `premetricGravity_chi_lagrangian_variation`, `premetricGravity_diagonal_lagrangian_variation`,
    `premetricGravity_fieldEquation_iff`.

## Formalization Notes

1. In Section 4.4 (`main.tex` lines 849–866), deriving Eq. (128) from the quadratic
   Lagrangian `L_gr = -(1 / 2) ∑_α F^α ∧ H_α` (Eq. (127), described on line 862 as
   satisfying the condition of the general Maxwell-type action) requires the index-coupled
   constitutive law `H_α = ∑_β D_{αβ}(F^β)` to be self-adjoint (`A ∧ D_{αβ}(B) = B ∧ D_{βα}(A)`),
   which for Eq. (125) (`gravExcitationForm`) holds under pair-exchange symmetry
   `χ_α^{μν}_β^{ρσ} = χ_β^{ρσ}_α^{μν}`.
-/

public section

noncomputable section

open Bundle Function Manifold Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2211_03092

/-! ### Section 4.3: Premetric Electromagnetism and the Hehl–Obukhov `36 = 20 + 15 + 1` Split -/

section HehlObukhovDecomposition

/-- Ambient space of `4`-index real arrays `χ^{αβγδ}` on `Fin 4`. -/
abbrev Tensor4 := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ

/-- The `6` strictly ordered index pairs `(α, β)` (`α < β`) of `Fin 4`. -/
def orderedPairs6 : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- Elementary bivector basis `e_i(α, β)` (`+1` on `orderedPairs6 i`, `-1` on its transpose, `0`
otherwise). -/
def bivectorBasis6 (i : Fin 6) (α β : Fin 4) : ℝ :=
  if (α, β) = orderedPairs6 i then 1 else if (β, α) = orderedPairs6 i then -1 else 0

private theorem bivectorBasis6_swap (i : Fin 6) (α β : Fin 4) :
    bivectorBasis6 i β α = -bivectorBasis6 i α β := by
  fin_cases i <;> fin_cases α <;> fin_cases β <;> simp [bivectorBasis6, orderedPairs6]

private theorem bivectorBasis6_eval_pair (i j : Fin 6) :
    bivectorBasis6 i (orderedPairs6 j).1 (orderedPairs6 j).2 = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [bivectorBasis6, orderedPairs6]

/-- Subspace of premetric electromagnetic constitutive tensors `χ^{αβγδ}` skew-symmetric in both
index pairs (`main.tex` line 804: `χ^{αβγδ} = -χ^{βαγδ} = -χ^{αβδγ}`). -/
def PremetricEMSubmodule : Submodule ℝ Tensor4 where
  carrier := {χ | ∀ α β γ δ : Fin 4, χ β α γ δ = -χ α β γ δ ∧ χ α β δ γ = -χ α β γ δ}
  zero_mem' _ _ _ _ := by simp
  add_mem' {χ₁ χ₂} h₁ h₂ α β γ δ := by
    simp only [Pi.add_apply, (h₁ α β γ δ).1, (h₂ α β γ δ).1, (h₁ α β γ δ).2, (h₂ α β γ δ).2]
    exact ⟨by ring, by ring⟩
  smul_mem' c {χ} h α β γ δ := by
    simp only [Pi.smul_apply, smul_eq_mul, (h α β γ δ).1, (h α β γ δ).2]
    exact ⟨by ring, by ring⟩

/-- Linear isomorphism between `PremetricEMSubmodule` and `6 × 6` real matrices `Matrix (Fin 6)
(Fin 6) ℝ` (`main.tex` line 806). -/
def premetricEMEquivMatrix : PremetricEMSubmodule ≃ₗ[ℝ] Matrix (Fin 6) (Fin 6) ℝ where
  toFun χ := Matrix.of fun i j ↦
    χ.1 (orderedPairs6 i).1 (orderedPairs6 i).2 (orderedPairs6 j).1 (orderedPairs6 j).2
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl
  invFun P :=
    ⟨fun α β γ δ ↦ ∑ i : Fin 6, ∑ j : Fin 6,
        P i j * bivectorBasis6 i α β * bivectorBasis6 j γ δ,
      fun α β γ δ ↦ by
        constructor
        · simp_rw [bivectorBasis6_swap _ α β, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        · simp_rw [bivectorBasis6_swap _ γ δ, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring⟩
  left_inv χ := by
    ext α β γ δ
    have hexp_left (u : Fin 4 → Fin 4 → ℝ) (hu : ∀ a b, u b a = -u a b) (a b : Fin 4) :
        (∑ i : Fin 6, u (orderedPairs6 i).1 (orderedPairs6 i).2 * bivectorBasis6 i a b) =
          u a b := by
      fin_cases a <;> fin_cases b <;>
        simp [Fin.sum_univ_six, orderedPairs6, bivectorBasis6]
      all_goals
        linarith [hu 0 0, hu 1 1, hu 2 2, hu 3 3, hu 0 1, hu 0 2, hu 0 3, hu 1 2, hu 1 3, hu 2 3]
    simp only [Matrix.of_apply]
    have houter :
        (∑ i : Fin 6, ∑ j : Fin 6,
          χ.1 (orderedPairs6 i).1 (orderedPairs6 i).2 (orderedPairs6 j).1 (orderedPairs6 j).2 *
            bivectorBasis6 i α β * bivectorBasis6 j γ δ) =
        ∑ i : Fin 6,
          (∑ j : Fin 6,
            χ.1 (orderedPairs6 i).1 (orderedPairs6 i).2 (orderedPairs6 j).1 (orderedPairs6 j).2 *
              bivectorBasis6 j γ δ) * bivectorBasis6 i α β := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [houter]
    have hinner (i : Fin 6) :
        (∑ j : Fin 6,
          χ.1 (orderedPairs6 i).1 (orderedPairs6 i).2 (orderedPairs6 j).1 (orderedPairs6 j).2 *
            bivectorBasis6 j γ δ) =
        χ.1 (orderedPairs6 i).1 (orderedPairs6 i).2 γ δ :=
      hexp_left (fun c d ↦ χ.1 (orderedPairs6 i).1 (orderedPairs6 i).2 c d)
        (fun c d ↦ (χ.2 _ _ c d).2) γ δ
    simp_rw [hinner]
    exact hexp_left (fun a b ↦ χ.1 a b γ δ) (fun a b ↦ (χ.2 a b γ δ).1) α β
  right_inv P := by
    ext i j
    simp only [Matrix.of_apply, bivectorBasis6_eval_pair]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i' _ hne
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **`PremetricEMSubmodule` has dimension `36` (`main.tex` line 806).** -/
theorem finrank_premetricEMSubmodule : Module.finrank ℝ PremetricEMSubmodule = 36 := by
  rw [premetricEMEquivMatrix.finrank_eq, Module.finrank_matrix]
  simp

/-- Hodge / Levi-Civita pairing matrix `J` on `Fin 6` representing `ε^{αβγδ}` via Laplace
expansion (`(0,1)↔(2,3)` `+1`, `(0,2)↔(1,3)` `-1`, `(0,3)↔(1,2)` `+1`). -/
def hodgePairMatrix6 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if (i, j) = (0, 5) ∨ (i, j) = (5, 0) ∨ (i, j) = (2, 3) ∨ (i, j) = (3, 2) then 1
    else if (i, j) = (1, 4) ∨ (i, j) = (4, 1) then -1
    else 0

private theorem hodgePairMatrix6_isSymm : hodgePairMatrix6.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hodgePairMatrix6]

/-- `4`-dimensional Levi-Civita permutation tensor `ε^{αβγδ}` (`main.tex` line 801). -/
def leviCivita4 : Tensor4 :=
  (premetricEMEquivMatrix.symm hodgePairMatrix6).1

theorem leviCivita4_mem : leviCivita4 ∈ PremetricEMSubmodule := by
  exact (premetricEMEquivMatrix.symm hodgePairMatrix6).2

theorem leviCivita4_0123 : leviCivita4 0 1 2 3 = 1 := by
  have hm := premetricEMEquivMatrix.apply_symm_apply hodgePairMatrix6
  have h05 := congrArg (fun P : Matrix (Fin 6) (Fin 6) ℝ ↦ P 0 5) hm
  simpa [leviCivita4, premetricEMEquivMatrix, orderedPairs6, hodgePairMatrix6] using h05

/-- Skewon projection `(1 / 2) (χ^{αβγδ} - χ^{γδαβ})` (`main.tex` line 806). -/
def skewonPart (χ : Tensor4) : Tensor4 :=
  fun α β γ δ ↦ 2⁻¹ * (χ α β γ δ - χ γ δ α β)

/-- Normalized axion scalar `(1 / 6) ∑_{i,j} J_{ij} χ_{ij} = (1 / 24) ε_{αβγδ} χ^{αβγδ}`. -/
def axionScalar (χ : Tensor4) : ℝ :=
  6⁻¹ *
    ∑ i : Fin 6, ∑ j : Fin 6,
      hodgePairMatrix6 i j *
        χ (orderedPairs6 i).1 (orderedPairs6 i).2 (orderedPairs6 j).1 (orderedPairs6 j).2

private theorem axionScalar_add (a b : Tensor4) :
    axionScalar (a + b) = axionScalar a + axionScalar b := by
  simp only [axionScalar, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem axionScalar_sub (a b : Tensor4) :
    axionScalar (a - b) = axionScalar a - axionScalar b := by
  simp only [axionScalar, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem axionScalar_smul (c : ℝ) (a : Tensor4) :
    axionScalar (c • a) = c * axionScalar a := by
  unfold axionScalar
  simp only [Pi.smul_apply, smul_eq_mul]
  have hpull :
      (∑ i : Fin 6, ∑ j : Fin 6,
        hodgePairMatrix6 i j *
          (c * a (orderedPairs6 i).1 (orderedPairs6 i).2
            (orderedPairs6 j).1 (orderedPairs6 j).2)) =
      c * ∑ i : Fin 6, ∑ j : Fin 6,
        hodgePairMatrix6 i j *
          a (orderedPairs6 i).1 (orderedPairs6 i).2
            (orderedPairs6 j).1 (orderedPairs6 j).2 := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpull]
  ring

/-- Axion projection `axionScalar(χ) • ε^{αβγδ}` (`main.tex` line 806). -/
def axionPart (χ : Tensor4) : Tensor4 :=
  axionScalar χ • leviCivita4

/-- Principal-part projection `(1 / 2) (χ^{αβγδ} + χ^{γδαβ}) - axionPart χ` (`main.tex` lines
806–809). -/
def principalPart (χ : Tensor4) : Tensor4 :=
  fun α β γ δ ↦ 2⁻¹ * (χ α β γ δ + χ γ δ α β) - axionPart χ α β γ δ

/-- **Hehl–Obukhov decomposition (`main.tex` line 806):
`χ = principalPart χ + skewonPart χ + axionPart χ`.** -/
theorem hehl_obukhov_decomposition (χ : Tensor4) :
    χ = principalPart χ + skewonPart χ + axionPart χ := by
  ext α β γ δ
  simp only [Pi.add_apply, principalPart, skewonPart, axionPart, Pi.smul_apply, smul_eq_mul]
  ring

/-- Skewon `15`-dimensional submodule (`χ ∈ PremetricEMSubmodule` with `χ^{γδαβ} = -χ^{αβγδ}`). -/
def skewonSubmodule : Submodule ℝ Tensor4 where
  carrier := {χ | χ ∈ PremetricEMSubmodule ∧ ∀ α β γ δ, χ γ δ α β = -χ α β γ δ}
  zero_mem' := ⟨PremetricEMSubmodule.zero_mem, fun _ _ _ _ ↦ by simp⟩
  add_mem' {a b} ha hb :=
    ⟨PremetricEMSubmodule.add_mem ha.1 hb.1, fun α β γ δ ↦ by
      simp only [Pi.add_apply, ha.2 α β γ δ, hb.2 α β γ δ]; ring⟩
  smul_mem' c {a} ha :=
    ⟨PremetricEMSubmodule.smul_mem c ha.1, fun α β γ δ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, ha.2 α β γ δ]; ring⟩

/-- Axion `1`-dimensional submodule spanned by `leviCivita4`. -/
def axionSubmodule : Submodule ℝ Tensor4 :=
  Submodule.span ℝ {leviCivita4}

/-- Principal `20`-dimensional submodule (`main.tex` line 808: `χ ∈ PremetricEMSubmodule` with
pair-exchange symmetry `χ^{αβγδ} = χ^{γδαβ}` and vanishing totally antisymmetric part
`axionScalar χ = 0`, equivalently `χ^{[0123]} = 0`). -/
def principalSubmodule : Submodule ℝ Tensor4 where
  carrier :=
    {χ | χ ∈ PremetricEMSubmodule ∧ (∀ α β γ δ, χ α β γ δ = χ γ δ α β) ∧ axionScalar χ = 0}
  zero_mem' := ⟨PremetricEMSubmodule.zero_mem, fun _ _ _ _ ↦ rfl, by simp [axionScalar]⟩
  add_mem' {a b} ha hb :=
    ⟨PremetricEMSubmodule.add_mem ha.1 hb.1,
      fun α β γ δ ↦ by simp [ha.2.1 α β γ δ, hb.2.1 α β γ δ],
      by rw [axionScalar_add, ha.2.2, hb.2.2, add_zero]⟩
  smul_mem' c {a} ha :=
    ⟨PremetricEMSubmodule.smul_mem c ha.1,
      fun α β γ δ ↦ by simp [ha.2.1 α β γ δ],
      by rw [axionScalar_smul, ha.2.2, mul_zero]⟩

/-- Vanishing of `axionScalar χ` is equivalent to vanishing of the totally antisymmetric sum
`χ 0 1 2 3 - χ 0 2 1 3 + χ 0 3 1 2 + χ 1 2 0 3 - χ 1 3 0 2 + χ 2 3 0 1 = 0` (`main.tex` line
808). -/
theorem axionScalar_eq_zero_iff_totallySkew_zero (χ : Tensor4) :
    axionScalar χ = 0 ↔
      χ 0 1 2 3 - χ 0 2 1 3 + χ 0 3 1 2 + χ 1 2 0 3 - χ 1 3 0 2 + χ 2 3 0 1 = 0 := by
  have hval :
      axionScalar χ =
        6⁻¹ * (χ 0 1 2 3 - χ 0 2 1 3 + χ 0 3 1 2 + χ 1 2 0 3 - χ 1 3 0 2 + χ 2 3 0 1) := by
    simp [axionScalar, Fin.sum_univ_six, orderedPairs6, hodgePairMatrix6]
    ring
  rw [hval]
  constructor <;> intro h <;> linarith

theorem principalPart_mem {χ : Tensor4} (hχ : χ ∈ PremetricEMSubmodule) :
    principalPart χ ∈ principalSubmodule := by
  have hsym_mem : (fun α β γ δ ↦ 2⁻¹ * (χ α β γ δ + χ γ δ α β)) ∈ PremetricEMSubmodule := by
    intro α β γ δ
    dsimp only
    exact ⟨by rw [(hχ α β γ δ).1, (hχ γ δ α β).2]; ring,
      by rw [(hχ α β γ δ).2, (hχ γ δ α β).1]; ring⟩
  have hax_mem : axionPart χ ∈ PremetricEMSubmodule :=
    PremetricEMSubmodule.smul_mem (axionScalar χ) leviCivita4_mem
  refine ⟨PremetricEMSubmodule.sub_mem hsym_mem hax_mem, ?_, ?_⟩
  · intro α β γ δ
    have hlc_sym : leviCivita4 α β γ δ = leviCivita4 γ δ α β := by
      simp only [leviCivita4, premetricEMEquivMatrix, LinearEquiv.coe_symm_mk]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hodgePairMatrix6_isSymm.apply j i]
      ring
    simp only [principalPart, axionPart, Pi.smul_apply, smul_eq_mul, hlc_sym]
    ring
  · have hax_lc : axionScalar leviCivita4 = 1 := by
      have hm := premetricEMEquivMatrix.apply_symm_apply hodgePairMatrix6
      have hentry (i j : Fin 6) :
          leviCivita4 (orderedPairs6 i).1 (orderedPairs6 i).2
            (orderedPairs6 j).1 (orderedPairs6 j).2 = hodgePairMatrix6 i j :=
        congrArg (fun P : Matrix (Fin 6) (Fin 6) ℝ ↦ P i j) hm
      simp [axionScalar, hentry, Fin.sum_univ_six, hodgePairMatrix6]
      norm_num
    have hax_sym :
        axionScalar (fun α β γ δ ↦ 2⁻¹ * (χ α β γ δ + χ γ δ α β)) = axionScalar χ := by
      simp only [axionScalar]
      congr 1
      have hswap :
          (∑ i : Fin 6, ∑ j : Fin 6,
            hodgePairMatrix6 i j *
              χ (orderedPairs6 j).1 (orderedPairs6 j).2
                (orderedPairs6 i).1 (orderedPairs6 i).2) =
          ∑ i : Fin 6, ∑ j : Fin 6,
            hodgePairMatrix6 i j *
              χ (orderedPairs6 i).1 (orderedPairs6 i).2
                (orderedPairs6 j).1 (orderedPairs6 j).2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hodgePairMatrix6_isSymm.apply j i]
      have hsplit :
          (∑ i : Fin 6, ∑ j : Fin 6,
            hodgePairMatrix6 i j *
              (2⁻¹ *
                (χ (orderedPairs6 i).1 (orderedPairs6 i).2
                    (orderedPairs6 j).1 (orderedPairs6 j).2 +
                  χ (orderedPairs6 j).1 (orderedPairs6 j).2
                    (orderedPairs6 i).1 (orderedPairs6 i).2))) =
          2⁻¹ *
              (∑ i : Fin 6, ∑ j : Fin 6,
                hodgePairMatrix6 i j *
                  χ (orderedPairs6 i).1 (orderedPairs6 i).2
                    (orderedPairs6 j).1 (orderedPairs6 j).2) +
            2⁻¹ *
              (∑ i : Fin 6, ∑ j : Fin 6,
                hodgePairMatrix6 i j *
                  χ (orderedPairs6 j).1 (orderedPairs6 j).2
                    (orderedPairs6 i).1 (orderedPairs6 i).2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsplit, hswap]
      ring
    have hlin :
        axionScalar (principalPart χ) =
          axionScalar (fun α β γ δ ↦ 2⁻¹ * (χ α β γ δ + χ γ δ α β)) -
            axionScalar χ * axionScalar leviCivita4 := by
      have hdef :
          principalPart χ =
            (fun α β γ δ ↦ 2⁻¹ * (χ α β γ δ + χ γ δ α β)) - axionScalar χ • leviCivita4 := by
        ext α β γ δ; rfl
      rw [hdef, axionScalar_sub, axionScalar_smul]
    rw [hlin, hax_sym, hax_lc, mul_one, sub_self]

/-- **`axionSubmodule` has dimension `1` (`main.tex` line 806).** -/
theorem finrank_axionSubmodule : Module.finrank ℝ axionSubmodule = 1 := by
  refine finrank_span_singleton ?_
  intro h0
  have h1 := leviCivita4_0123
  rw [h0] at h1
  norm_num at h1

/-- **`skewonSubmodule` has dimension `15` (`main.tex` line 806).** -/
theorem finrank_skewonSubmodule : Module.finrank ℝ skewonSubmodule = 15 := by
  let Upper15 := {p : Fin 6 × Fin 6 // p.1 < p.2}
  have hcard : Fintype.card Upper15 = 15 := by decide
  let e : skewonSubmodule ≃ₗ[ℝ] (Upper15 → ℝ) :=
    { toFun := fun χ u ↦ premetricEMEquivMatrix ⟨χ.1, χ.2.1⟩ u.1.1 u.1.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        let M : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j ↦
          if hlt : i < j then f ⟨(i, j), hlt⟩
          else if hgt : j < i then -f ⟨(j, i), hgt⟩
          else 0
        have hM_skew (i j : Fin 6) : M j i = -M i j := by
          simp only [M, Matrix.of_apply]
          by_cases hij : i < j
          · have hji : ¬ j < i := Nat.lt_asymm hij
            simp [hij, hji]
          · by_cases hji : j < i
            · simp [hij, hji]
            · simp [hij, hji]
        let χ := premetricEMEquivMatrix.symm M
        ⟨χ.1, χ.2, fun α β γ δ ↦ by
          simp only [χ, premetricEMEquivMatrix, LinearEquiv.coe_symm_mk]
          rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hM_skew j i]
          ring⟩
      left_inv := fun χ ↦ by
        ext1
        change (premetricEMEquivMatrix.symm _).1 = (⟨χ.1, χ.2.1⟩ : PremetricEMSubmodule).1
        congr 1
        apply premetricEMEquivMatrix.injective
        rw [premetricEMEquivMatrix.apply_symm_apply]
        ext i j
        simp only [Matrix.of_apply]
        by_cases hij : i < j
        · simp only [hij, ↓reduceDIte]
        · by_cases hji : j < i
          · simp only [hij, ↓reduceDIte, hji]
            exact (χ.2.2 _ _ _ _).symm
          · have heq : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
            subst heq
            simp only [lt_irrefl, ↓reduceDIte]
            have h0 := χ.2.2 (orderedPairs6 i).1 (orderedPairs6 i).2
              (orderedPairs6 i).1 (orderedPairs6 i).2
            symm
            linarith [show (premetricEMEquivMatrix ⟨χ.1, χ.2.1⟩) i i =
              χ.1 (orderedPairs6 i).1 (orderedPairs6 i).2
                (orderedPairs6 i).1 (orderedPairs6 i).2 from rfl]
      right_inv := fun f ↦ by
        ext ⟨⟨i, j⟩, hij⟩
        dsimp only
        rw [premetricEMEquivMatrix.apply_symm_apply]
        simp [hij] }
  rw [e.finrank_eq, Module.finrank_pi, hcard]

/-- **`principalSubmodule` has dimension `20` (`main.tex` line 806).** -/
theorem finrank_principalSubmodule : Module.finrank ℝ principalSubmodule = 20 := by
  -- Construct the `21`-dimensional symmetric pair submodule `Sym21` (`Mᵀ = M`) and apply
  -- rank-nullity to `axionScalar : Sym21 →ₗ[ℝ] ℝ`:
  let SymSub : Submodule ℝ Tensor4 :=
    { carrier := {χ | χ ∈ PremetricEMSubmodule ∧ ∀ α β γ δ, χ α β γ δ = χ γ δ α β}
      zero_mem' := ⟨PremetricEMSubmodule.zero_mem, fun _ _ _ _ ↦ rfl⟩
      add_mem' := fun {a b} ha hb ↦
        ⟨PremetricEMSubmodule.add_mem ha.1 hb.1,
          fun α β γ δ ↦ by simp [ha.2 α β γ δ, hb.2 α β γ δ]⟩
      smul_mem' := fun c {a} ha ↦
        ⟨PremetricEMSubmodule.smul_mem c ha.1, fun α β γ δ ↦ by simp [ha.2 α β γ δ]⟩ }
  let UpperEq21 := {p : Fin 6 × Fin 6 // p.1 ≤ p.2}
  have hcard21 : Fintype.card UpperEq21 = 21 := by decide
  let eSym : SymSub ≃ₗ[ℝ] (UpperEq21 → ℝ) :=
    { toFun := fun χ u ↦ premetricEMEquivMatrix ⟨χ.1, χ.2.1⟩ u.1.1 u.1.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        let M : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j ↦
          if hle : i ≤ j then f ⟨(i, j), hle⟩ else f ⟨(j, i), le_of_not_ge hle⟩
        have hM_sym (i j : Fin 6) : M i j = M j i := by
          simp only [M, Matrix.of_apply]
          by_cases hij : i ≤ j
          · by_cases hji : j ≤ i
            · have heq : i = j := le_antisymm hij hji
              subst heq; rfl
            · simp [hij, hji]
          · have hji : j ≤ i := le_of_not_ge hij
            simp [hij, hji]
        let χ := premetricEMEquivMatrix.symm M
        ⟨χ.1, χ.2, fun α β γ δ ↦ by
          simp only [χ, premetricEMEquivMatrix, LinearEquiv.coe_symm_mk]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hM_sym j i]
          ring⟩
      left_inv := fun χ ↦ by
        ext1
        change (premetricEMEquivMatrix.symm _).1 = (⟨χ.1, χ.2.1⟩ : PremetricEMSubmodule).1
        congr 1
        apply premetricEMEquivMatrix.injective
        rw [premetricEMEquivMatrix.apply_symm_apply]
        ext i j
        simp only [Matrix.of_apply]
        by_cases hij : i ≤ j
        · simp only [hij, ↓reduceDIte]
        · simp only [hij, ↓reduceDIte]
          exact (χ.2.2 _ _ _ _).symm
      right_inv := fun f ↦ by
        ext ⟨⟨i, j⟩, hij⟩
        dsimp only
        rw [premetricEMEquivMatrix.apply_symm_apply]
        simp [hij] }
  have hfin21 : Module.finrank ℝ SymSub = 21 := by
    rw [eSym.finrank_eq, Module.finrank_pi, hcard21]
  have : FiniteDimensional ℝ SymSub :=
    Module.Finite.equiv eSym.symm
  let axLin : SymSub →ₗ[ℝ] ℝ :=
    { toFun := fun χ ↦ axionScalar χ.1
      map_add' := fun a b ↦ axionScalar_add a.1 b.1
      map_smul' := fun c a ↦ by
        simp only [SetLike.val_smul, RingHom.id_apply, smul_eq_mul, axionScalar_smul] }
  have hlc_sym : leviCivita4 ∈ SymSub := by
    refine ⟨leviCivita4_mem, fun α β γ δ ↦ ?_⟩
    simp only [leviCivita4, premetricEMEquivMatrix, LinearEquiv.coe_symm_mk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hodgePairMatrix6_isSymm.apply j i]
    ring
  have hsurj : Function.Surjective axLin := by
    intro r
    have hax1 : axLin ⟨leviCivita4, hlc_sym⟩ = 1 := by
      have hm := premetricEMEquivMatrix.apply_symm_apply hodgePairMatrix6
      have hentry (i j : Fin 6) :
          leviCivita4 (orderedPairs6 i).1 (orderedPairs6 i).2
            (orderedPairs6 j).1 (orderedPairs6 j).2 = hodgePairMatrix6 i j :=
        congrArg (fun P : Matrix (Fin 6) (Fin 6) ℝ ↦ P i j) hm
      simp [axLin, axionScalar, hentry, Fin.sum_univ_six, hodgePairMatrix6]
      norm_num
    refine ⟨r • ⟨leviCivita4, hlc_sym⟩, ?_⟩
    rw [map_smul, hax1, smul_eq_mul, mul_one]
  have hrange : Module.finrank ℝ (LinearMap.range axLin) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hrn := LinearMap.finrank_range_add_finrank_ker axLin
  rw [hrange, hfin21] at hrn
  let eKer : principalSubmodule ≃ₗ[ℝ] LinearMap.ker axLin :=
    { toFun := fun χ ↦ ⟨⟨χ.1, χ.2.1, χ.2.2.1⟩, χ.2.2.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun χ ↦ ⟨χ.1.1, χ.1.2.1, χ.1.2.2, χ.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [eKer.finrank_eq]
  omega

end HehlObukhovDecomposition

section PremetricElectromagnetism

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Skewon vanishing in the premetric Lagrangian (`main.tex` line 806).**
For any skewon constitutive operator `κ_skew : Ω^2(M) →ₗ Ω^2_tw(M)` satisfying `F₁ ∧ κ_skew F₂ =
- F₂ ∧ κ_skew F₁`, the Lagrangian term `F ∧ κ_skew F` vanishes identically. -/
theorem skewon_lagrangian_eq_zero
    (κ_skew : SmoothForm I M ℝ 2 →ₗ[C^∞⟮I, M; ℝ⟯] TwistedForm I M ℝ 2)
    (hskew : ∀ F₁ F₂ : SmoothForm I M ℝ 2,
      TwistedForm.wedgeLeft F₁ (κ_skew F₂) = -TwistedForm.wedgeLeft F₂ (κ_skew F₁))
    (F : SmoothForm I M ℝ 2) :
    TwistedForm.wedgeLeft F (κ_skew F) = 0 := by
  have h2 : (2 : ℝ) • TwistedForm.wedgeLeft F (κ_skew F) = 0 := by
    rw [two_smul]
    nth_rw 1 [hskew F F]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Axion vanishing in Hilbert's energy-momentum current (`main.tex` lines 806–807).**
For an axion constitutive relation `H = φ_ax ∧ F` (`φ_ax : Ω^0_tw(M)`), Hilbert's energy-momentum
current `hilbertCurrent` vanishes identically on every `2`-form `F`. -/
theorem axion_hilbertCurrent_eq_zero {n : ℕ} (C : SmoothCoframe I M n)
    (φ_ax : TwistedForm I M ℝ 0) (F : SmoothForm I M ℝ 2) (α : Fin n) :
    hilbertCurrent C (show 2 + 2 = 3 + 1 by rfl) F
      (TwistedForm.cast (Nat.zero_add 2) (TwistedForm.wedgeRight φ_ax F)) α = 0 := by
  rw [hilbertCurrent_def]
  simp only [neg_one_sq, one_smul, wedgeInteriorRight_succ, interiorWedgeLeft_succ]
  have hint :
      (TwistedForm.cast (Nat.zero_add 2) (TwistedForm.wedgeRight φ_ax F)).interior (C.frame α) =
        TwistedForm.cast (Nat.zero_add 1)
          (TwistedForm.wedgeRight φ_ax (F.interior (C.frame α))) :=
    TwistedForm.interior_wedgeRight_zero_left (C.frame α) φ_ax F
  rw [hint]
  have hcomm_ax {k : ℕ} (w : SmoothForm I M ℝ k) :
      TwistedForm.cast (Nat.zero_add k) (TwistedForm.wedgeRight φ_ax w) =
        TwistedForm.wedgeLeft w φ_ax := by
    rw [TwistedForm.wedgeRight_comm φ_ax w, zero_mul, pow_zero, one_smul, TwistedForm.cast_cast,
      TwistedForm.cast_rfl]
  have hw1 := TwistedForm.wedgeLeft_wedge (F.interior (C.frame α)) F φ_ax
  have hw2 := TwistedForm.wedgeLeft_wedge F (F.interior (C.frame α)) φ_ax
  rw [TwistedForm.cast_rfl] at hw1 hw2
  rw [hcomm_ax F, hcomm_ax (F.interior (C.frame α)), TwistedForm.cast_rfl, TwistedForm.cast_rfl,
    ← hw1, ← hw2, wedge_comm_castUntwisted F (F.interior (C.frame α))]
  simp only [mul_one, neg_one_sq, one_smul, wedgeLeft_cast_left, TwistedForm.cast_rfl,
    sub_self, smul_zero]

/-- **Premetric electromagnetic field equation `dH = J` (`main.tex` line 775,
line 815).**
For the premetric Lagrangian `(1 / 2) F ∧ κ F - A ∧ J` (`F = dA`, equal to `-1` times
`sourcedMaxwellActionDiff κ rfl J A δA`), `d(κ(dA)) = J` holds if and only if the action is
stationary at `s = 0` for all compactly supported `1`-form perturbations `δA`. -/
theorem premetricEM_eulerLagrange_iff [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    (C : SmoothCoframe I M 4) (κ : HodgeTypeMap I M 4 2 2) (J : TwistedForm I M ℝ 3)
    (A : SmoothForm I M ℝ 1) :
    TwistedForm.extDeriv 2 (κ (mextDerivₗ I 1 A)) = J ↔
      ∀ δA : SmoothForm I M ℝ 1,
        IsCompact (_root_.tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ) δA.1) →
        HasDerivAt (fun s ↦ -sourcedMaxwellActionDiff κ (show 1 + 3 = 4 by rfl) J A δA s) 0 0 := by
  rw [euler_lagrange_sourced_iff C κ (show 1 + 3 = 4 by rfl) J A]
  refine forall_congr' fun δA ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · intro hd
    have hneg := hd.neg
    rwa [neg_zero] at hneg
  · intro hd
    have hneg := hd.neg
    rw [neg_zero] at hneg
    exact hneg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ (neg_neg _).symm)

/-- **Premetric electromagnetic Hilbert energy-momentum current (`main.tex` lines 819, 824).**
For `L = +(1 / 2) F ∧ H = - maxwellLagrangianForm rfl F H` (`H = κ F`), the coframe current
`-hilbertCurrent` equals `(1 / 2) ((e_α ⌋ F) ∧ H - F ∧ (e_α ⌋ H))`. -/
theorem premetricEM_hilbertCurrent_eq (C : SmoothCoframe I M 4) (F : SmoothForm I M ℝ 2)
    (H : TwistedForm I M ℝ 2) (α : Fin 4) :
    -hilbertCurrent C (show 2 + 2 = 3 + 1 by rfl) F H α =
      (2⁻¹ : ℝ) •
        (TwistedForm.cast (show 1 + 2 = 3 by rfl)
            (TwistedForm.wedgeLeft (F.interior (C.frame α)) H) -
          TwistedForm.cast (show 2 + 1 = 3 by rfl)
            (TwistedForm.wedgeLeft F (H.interior (C.frame α)))) := by
  rw [hilbertCurrent_def C, ← smul_neg, neg_sub]
  simp [wedgeInteriorRight_succ, interiorWedgeLeft_succ]

/-- **`4`-dimensional tracelessness of the premetric electromagnetic Hilbert current (`main.tex`
line 827).** -/
theorem premetricEM_hilbertCurrent_traceless (C : SmoothCoframe I M 4) (F : SmoothForm I M ℝ 2)
    (H : TwistedForm I M ℝ 2) :
    (∑ α : Fin 4,
      TwistedForm.cast (Nat.add_comm 1 3)
        (TwistedForm.wedgeLeft (C.coframe α)
          (-hilbertCurrent C (show 2 + 2 = 3 + 1 by rfl) F H α))) = 0 := by
  simp only [map_neg, Finset.sum_neg_distrib, neg_eq_zero]
  exact vacuumEM_hilbertCurrent_traceless C F H

end PremetricElectromagnetism

/-! ### Section 4.4: Premetric Coframe Gravity (Eqs. (122)–(131)) -/

section PremetricGravity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Gravitational field strength (torsion `2`-form) `F^α = dϑ^α` (`main.tex` Eq. (123),
line 839).** -/
def gravFieldStrength {n : ℕ} (C : SmoothCoframe I M n) (α : Fin n) : SmoothForm I M ℝ 2 :=
  mextDerivₗ I 1 (C.coframe α)

/-- **Homogeneous gravitational Bianchi identity `dF^α = 0` (`main.tex` Eq. (122)).** -/
@[simp]
theorem extDeriv_gravFieldStrength {n : ℕ} (C : SmoothCoframe I M n) (α : Fin n) :
    mextDerivₗ I 2 (gravFieldStrength C α) = 0 := by
  rw [show gravFieldStrength C α = mextDerivₗ I 1 (C.coframe α) from rfl]
  apply Subtype.ext; funext x; ext v
  simp [mextDerivₗ_apply]

/-- Premetric gravitational excitation components `H_α^{μν} = (1 / 2) ∑_{β,ρ,σ} χ_α^{μν}_β^{ρσ}
F^β_{ρσ}` (`main.tex` Eq. (125), line 850). -/
def gravExcitationComp {n : ℕ} (C : SmoothCoframe I M n)
    (χ_gr : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → C^∞⟮I, M; ℝ⟯)
    (F : Fin n → SmoothForm I M ℝ 2) (α μ ν : Fin n) : C^∞⟮I, M; ℝ⟯ :=
  (2⁻¹ : ℝ) •
    ∑ β : Fin n, ∑ ρ : Fin n, ∑ σ : Fin n,
      χ_gr α μ ν β ρ σ * C.untwistedComponent (F β) ![ρ, σ]

/-- Premetric gravitational excitation `(n - 2)`-form `H_α = (1 / 2) ∑_{μ,ν} H_α^{μν}
(e_μ ⌋ (e_ν ⌋ vol))` (`main.tex` Eq. (124), line 844). -/
def gravExcitationForm {n k : ℕ} (C : SmoothCoframe I M n) (vol : TwistedForm I M ℝ n)
    (hk : 2 + k = n) (χ_gr : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → C^∞⟮I, M; ℝ⟯)
    (F : Fin n → SmoothForm I M ℝ 2) (α : Fin n) : TwistedForm I M ℝ k :=
  (2⁻¹ : ℝ) •
    ∑ μ : Fin n, ∑ ν : Fin n,
      gravExcitationComp C χ_gr F α μ ν •
        (((TwistedForm.cast (show n = (k + 1) + 1 by omega) vol).interior
          (C.frame ν)).interior (C.frame μ))

/-- Skew-symmetry of `gravExcitationComp` in `(μ, ν)` from Eq. (126) (`main.tex` line
854). -/
theorem gravExcitationComp_skew {n : ℕ} (C : SmoothCoframe I M n)
    (χ_gr : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → C^∞⟮I, M; ℝ⟯)
    (hχ_skew : ∀ α μ ν β ρ σ, χ_gr α ν μ β ρ σ = -χ_gr α μ ν β ρ σ)
    (F : Fin n → SmoothForm I M ℝ 2) (α μ ν : Fin n) :
    gravExcitationComp C χ_gr F α ν μ = -gravExcitationComp C χ_gr F α μ ν := by
  unfold gravExcitationComp
  have hsum :
      (∑ β : Fin n, ∑ ρ : Fin n, ∑ σ : Fin n,
        χ_gr α ν μ β ρ σ * C.untwistedComponent (F β) ![ρ, σ]) =
      -∑ β : Fin n, ∑ ρ : Fin n, ∑ σ : Fin n,
        χ_gr α μ ν β ρ σ * C.untwistedComponent (F β) ![ρ, σ] := by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun ρ _ ↦
      Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hχ_skew α μ ν β ρ σ, neg_mul]
  rw [hsum, smul_neg]

/-- **Gravitational Maxwell-type Lagrangian `4`-form `L_gr = -(1 / 2) ∑_α F^α ∧ H_α` (`main.tex`
Eq. (127), line 858).** -/
def gravLagrangianForm (F : Fin 4 → SmoothForm I M ℝ 2) (H : Fin 4 → TwistedForm I M ℝ 2) :
    TwistedForm I M ℝ 4 :=
  ∑ α : Fin 4, maxwellLagrangianForm (show 2 + 2 = 4 by rfl) (F α) (H α)

/-- **Gravitational energy-momentum `3`-form `{}^{\mathrm{(gr)}}Σ_α` (`main.tex` line 874).** -/
def gravEnergyMomentumCurrent (C : SmoothCoframe I M 4) (F : Fin 4 → SmoothForm I M ℝ 2)
    (H : Fin 4 → TwistedForm I M ℝ 2) (α : Fin 4) : TwistedForm I M ℝ 3 :=
  -∑ β : Fin 4, hilbertCurrent C (show 2 + 2 = 3 + 1 by rfl) (F β) (H β) α

/-- **Explicit formula
`{}^{\mathrm{(gr)}}Σ_α = (1 / 2) ∑_β ((e_α ⌋ F^β) ∧ H_β - F^β ∧ (e_α ⌋ H_β))`
(`main.tex` line 874).** -/
theorem gravEnergyMomentumCurrent_eq (C : SmoothCoframe I M 4) (F : Fin 4 → SmoothForm I M ℝ 2)
    (H : Fin 4 → TwistedForm I M ℝ 2) (α : Fin 4) :
    gravEnergyMomentumCurrent C F H α =
      (2⁻¹ : ℝ) •
        ∑ β : Fin 4,
          (TwistedForm.cast (show 1 + 2 = 3 by rfl)
              (TwistedForm.wedgeLeft ((F β).interior (C.frame α)) (H β)) -
            TwistedForm.cast (show 2 + 1 = 3 by rfl)
              (TwistedForm.wedgeLeft (F β) ((H β).interior (C.frame α)))) := by
  unfold gravEnergyMomentumCurrent
  rw [← Finset.sum_neg_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ premetricEM_hilbertCurrent_eq C (F β) (H β) α

/-- Coupled `(α, β)`-block constitutive map `Ω^2(M) →ₗ[C^∞(M, ℝ)] Ω^k_tw(M)` sending `A` to
`(1 / 2) ∑_{μ,ν} ((1 / 2) ∑_{ρ,σ} χ_α^{μν}_β^{ρσ} A_{ρσ}) (e_μ ⌋ (e_ν ⌋ vol))`
(`main.tex` Eqs. (124)–(125), lines 844, 850). -/
def gravCoupledConstitutiveMap {n k : ℕ} (C : SmoothCoframe I M n) (vol : TwistedForm I M ℝ n)
    (hk : 2 + k = n) (χ_gr : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → C^∞⟮I, M; ℝ⟯)
    (α β : Fin n) :
    SmoothForm I M ℝ 2 →ₗ[C^∞⟮I, M; ℝ⟯] TwistedForm I M ℝ k where
  toFun A :=
    (2⁻¹ : ℝ) •
      ∑ μ : Fin n, ∑ ν : Fin n,
        ((2⁻¹ : ℝ) • ∑ ρ : Fin n, ∑ σ : Fin n,
          χ_gr α μ ν β ρ σ * C.untwistedComponent A ![ρ, σ]) •
          (((TwistedForm.cast (show n = (k + 1) + 1 by omega) vol).interior
            (C.frame ν)).interior (C.frame μ))
  map_add' A B := by
    have hc (ρ σ : Fin n) :
        C.untwistedComponent (A + B) ![ρ, σ] =
          C.untwistedComponent A ![ρ, σ] + C.untwistedComponent B ![ρ, σ] := by
      ext x; simp
    simp_rw [hc, mul_add, Finset.sum_add_distrib, smul_add, add_smul, Finset.sum_add_distrib,
      smul_add]
  map_smul' f A := by
    have hc (ρ σ : Fin n) :
        C.untwistedComponent (f • A) ![ρ, σ] = f * C.untwistedComponent A ![ρ, σ] := by
      ext x; simp
    have hsum (μ ν : Fin n) :
        (∑ ρ : Fin n, ∑ σ : Fin n,
          χ_gr α μ ν β ρ σ * C.untwistedComponent (f • A) ![ρ, σ]) =
          f * ∑ ρ : Fin n, ∑ σ : Fin n,
            χ_gr α μ ν β ρ σ * C.untwistedComponent A ![ρ, σ] := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ by rw [hc ρ σ]; ring
    have hterm (μ ν : Fin n) :
        ((2⁻¹ : ℝ) • (f * ∑ ρ : Fin n, ∑ σ : Fin n,
          χ_gr α μ ν β ρ σ * C.untwistedComponent A ![ρ, σ])) •
            (((TwistedForm.cast (show n = (k + 1) + 1 by omega) vol).interior
              (C.frame ν)).interior (C.frame μ)) =
          f • (((2⁻¹ : ℝ) • ∑ ρ : Fin n, ∑ σ : Fin n,
            χ_gr α μ ν β ρ σ * C.untwistedComponent A ![ρ, σ]) •
              (((TwistedForm.cast (show n = (k + 1) + 1 by omega) vol).interior
                (C.frame ν)).interior (C.frame μ))) := by
      rw [smul_assoc (2⁻¹ : ℝ), mul_smul, smul_comm (2⁻¹ : ℝ) f, ← smul_assoc (2⁻¹ : ℝ)]
    simp only [RingHom.id_apply, hsum, hterm, ← Finset.smul_sum]
    rw [smul_comm (2⁻¹ : ℝ) f]

theorem gravCoupledConstitutiveMap_apply {n k : ℕ} (C : SmoothCoframe I M n)
    (vol : TwistedForm I M ℝ n) (hk : 2 + k = n)
    (χ_gr : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → C^∞⟮I, M; ℝ⟯)
    (α β : Fin n) (A : SmoothForm I M ℝ 2) :
    gravCoupledConstitutiveMap C vol hk χ_gr α β A =
      (2⁻¹ : ℝ) •
        ∑ μ : Fin n, ∑ ν : Fin n,
          ((2⁻¹ : ℝ) • ∑ ρ : Fin n, ∑ σ : Fin n,
            χ_gr α μ ν β ρ σ * C.untwistedComponent A ![ρ, σ]) •
            (((TwistedForm.cast (show n = (k + 1) + 1 by omega) vol).interior
              (C.frame ν)).interior (C.frame μ)) := by
  exact Eq.refl (gravCoupledConstitutiveMap C vol hk χ_gr α β A)

/-- Decomposition `H_α = ∑_β D_{αβ}(F^β)` of `gravExcitationForm` (Eq. (125)) into the
coupled linear constitutive operators `gravCoupledConstitutiveMap`. -/
theorem gravExcitationForm_eq_sum_gravCoupledConstitutiveMap {n k : ℕ}
    (C : SmoothCoframe I M n) (vol : TwistedForm I M ℝ n) (hk : 2 + k = n)
    (χ_gr : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → C^∞⟮I, M; ℝ⟯)
    (F : Fin n → SmoothForm I M ℝ 2) (α : Fin n) :
    gravExcitationForm C vol hk χ_gr F α =
      ∑ β : Fin n, gravCoupledConstitutiveMap C vol hk χ_gr α β (F β) := by
  unfold gravExcitationForm gravExcitationComp gravCoupledConstitutiveMap
  simp only [LinearMap.coe_mk, AddHom.coe_mk, ← Finset.smul_sum]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [← Finset.sum_smul]
  refine congrArg (· • (((TwistedForm.cast _ vol).interior (C.frame ν)).interior (C.frame μ))) ?_
  rw [Finset.smul_sum]

/-- Every fixed tensorial constitutive block `gravCoupledConstitutiveMap` is non-dynamical along
any smooth coframe family `C` with `coframeScaledVolume (C 0) (C s) vol₀`. -/
theorem isNonDynamicalTwistedMap_gravCoupledConstitutiveMap {n k : ℕ}
    (C : ℝ → SmoothCoframe I M n) {δϑ : Fin n → SmoothForm I M ℝ 1}
    (hϑ : ∀ γ, HasUntwistedVariation (fun s ↦ (C s).coframe γ) (δϑ γ))
    (vol₀ : TwistedForm I M ℝ n) (hk : 2 + k = n)
    (χ_gr : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → C^∞⟮I, M; ℝ⟯)
    (α β : Fin n) :
    IsNonDynamicalTwistedMap C δϑ
      (fun s ↦ gravCoupledConstitutiveMap (C s)
        (SmoothCoframe.coframeScaledVolume (C 0) (C s) vol₀) hk χ_gr α β) := by
  intro idx
  let cDet (ρ σ : Fin n) : ℝ :=
    Matrix.det (Matrix.of fun r c : Fin 2 ↦ if idx r = ![ρ, σ] c then (1 : ℝ) else 0)
  let hkn : k + 2 = n := by omega
  let W : TwistedForm I M ℝ k →ₗ[ℝ] TwistedForm I M ℝ k :=
    { toFun := fun ξ ↦ ∑ γ : Fin n, wedgeInteriorTwisted (δϑ γ) ((C 0).frame γ) ξ
      map_add' := fun a b ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by simp [Finset.smul_sum] }
  have hit_eq (C' : SmoothCoframe I M n) (vol' : TwistedForm I M ℝ n) (μ ν : Fin n) :
      (((TwistedForm.cast (show n = (k + 1) + 1 by omega) vol').interior
          (C'.frame ν)).interior (C'.frame μ)) =
        C'.iteratedInterior (TwistedForm.cast hkn.symm vol') ![μ, ν] := by
    simp only [SmoothCoframe.iteratedInterior_succ, SmoothCoframe.iteratedInterior_zero,
      TwistedForm.cast_cast, Matrix.cons_val_zero]
    rfl
  have hexp (s : ℝ) :
      gravCoupledConstitutiveMap (C s) (SmoothCoframe.coframeScaledVolume (C 0) (C s) vol₀) hk
          χ_gr α β ((C s).basisForm idx) =
        (2⁻¹ : ℝ) • ∑ μ : Fin n, ∑ ν : Fin n, (2⁻¹ : ℝ) •
          ∑ ρ : Fin n, ∑ σ : Fin n,
            cDet ρ σ • (χ_gr α μ ν β ρ σ •
              ((C s).iteratedInterior
                (TwistedForm.cast hkn.symm (SmoothCoframe.coframeScaledVolume (C 0) (C s) vol₀))
                ![μ, ν])) := by
    rw [gravCoupledConstitutiveMap_apply]
    congr 1
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    have hc (ρ σ : Fin n) :
        (C s).untwistedComponent ((C s).basisForm idx) ![ρ, σ] =
          cDet ρ σ • (1 : C^∞⟮I, M; ℝ⟯) := by
      ext x
      rw [(C s).untwistedComponent_apply, (C s).basisForm_apply_frame]
      simp [cDet]
    have hpt (ρ σ : Fin n) :
        χ_gr α μ ν β ρ σ * (C s).untwistedComponent ((C s).basisForm idx) ![ρ, σ] =
          cDet ρ σ • χ_gr α μ ν β ρ σ := by
      rw [hc ρ σ, mul_smul_comm, mul_one]
    simp_rw [hpt]
    rw [smul_assoc, Finset.sum_smul]
    simp_rw [Finset.sum_smul, smul_assoc,
      hit_eq (C s) (SmoothCoframe.coframeScaledVolume (C 0) (C s) vol₀) μ ν]
  have hvar_it (μ ν : Fin n) :=
    SmoothCoframe.hasTwistedVariation_iteratedInterior_coframeScaledVolume C hϑ vol₀ hkn ![μ, ν]
  have hW_smul_fun (f : C^∞⟮I, M; ℝ⟯) (ξ : TwistedForm I M ℝ k) :
      W (f • ξ) = f • W ξ := by
    simp only [W, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    cases k with
    | zero => simp
    | succ m =>
      simp only [wedgeInteriorTwisted_succ, TwistedForm.interior_smul_contMDiffMap,
        TwistedForm.wedgeLeft_smul_contMDiffMap_right, TwistedForm.cast_smul_contMDiffMap]
  have hfull :
      HasTwistedVariation
        (fun s ↦ gravCoupledConstitutiveMap (C s)
          (SmoothCoframe.coframeScaledVolume (C 0) (C s) vol₀) hk χ_gr α β
          ((C s).basisForm idx))
        ((2⁻¹ : ℝ) • ∑ μ : Fin n, ∑ ν : Fin n, (2⁻¹ : ℝ) •
          ∑ ρ : Fin n, ∑ σ : Fin n,
            cDet ρ σ • (χ_gr α μ ν β ρ σ •
              W ((C 0).iteratedInterior
                (TwistedForm.cast hkn.symm (SmoothCoframe.coframeScaledVolume (C 0) (C 0) vol₀))
                ![μ, ν]))) := by
    simp_rw [hexp]
    refine (HasTwistedVariation.sum Finset.univ fun μ _ ↦
      (HasTwistedVariation.sum Finset.univ fun ν _ ↦
        ((HasTwistedVariation.sum Finset.univ fun ρ _ ↦
          HasTwistedVariation.sum Finset.univ fun σ _ ↦
            ((hvar_it μ ν).smul_const_fun
              (χ_gr α μ ν β ρ σ)).smul_real _).smul_real _))).smul_real _
  have hW_eq :
      (2⁻¹ : ℝ) • ∑ μ : Fin n, ∑ ν : Fin n, (2⁻¹ : ℝ) •
          ∑ ρ : Fin n, ∑ σ : Fin n,
            cDet ρ σ • (χ_gr α μ ν β ρ σ •
              W ((C 0).iteratedInterior
                (TwistedForm.cast hkn.symm (SmoothCoframe.coframeScaledVolume (C 0) (C 0) vol₀))
                ![μ, ν])) =
        W (gravCoupledConstitutiveMap (C 0) (SmoothCoframe.coframeScaledVolume (C 0) (C 0) vol₀) hk
          χ_gr α β ((C 0).basisForm idx)) := by
    rw [hexp 0]
    simp only [map_smul, map_sum, hW_smul_fun]
  rwa [hW_eq] at hfull

/-- Coupled Hodge-type self-adjointness `A ∧ D_{αβ}(B) = B ∧ D_{βα}(A)` of
`gravCoupledConstitutiveMap` whenever the gravitational constitutive tensor `χ_gr` is
pair-exchange symmetric (`χ_α^{μν}_β^{ρσ} = χ_β^{ρσ}_α^{μν}`). -/
theorem gravCoupledConstitutiveMap_wedge_selfAdjoint {n k : ℕ}
    (C : SmoothCoframe I M n) (vol : TwistedForm I M ℝ n) (hk : 2 + k = n)
    (χ_gr : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → C^∞⟮I, M; ℝ⟯)
    (hsym : ∀ α μ ν β ρ σ, χ_gr α μ ν β ρ σ = χ_gr β ρ σ α μ ν)
    (α β : Fin n) (A B : SmoothForm I M ℝ 2) :
    TwistedForm.wedgeLeft A (gravCoupledConstitutiveMap C vol hk χ_gr α β B) =
      TwistedForm.wedgeLeft B (gravCoupledConstitutiveMap C vol hk χ_gr β α A) := by
  apply (TwistedForm.cast (I := I) (M := M) (F := ℝ) hk).injective
  have hpair (α' β' : Fin n) (U V : SmoothForm I M ℝ 2) :
      TwistedForm.cast hk
          (TwistedForm.wedgeLeft U (gravCoupledConstitutiveMap C vol hk χ_gr α' β' V)) =
        (-(2⁻¹ * 2⁻¹ : ℝ)) •
          (∑ μ : Fin n, ∑ ν : Fin n, ∑ ρ : Fin n, ∑ σ : Fin n,
            C.untwistedComponent U ![μ, ν] * χ_gr α' μ ν β' ρ σ *
              C.untwistedComponent V ![ρ, σ]) • vol := by
    let k2 (idx : Fin 2 → Fin n) (μ ν : Fin n) : C^∞⟮I, M; ℝ⟯ :=
      kroneckerFun (I := I) (M := M) (idx 1) μ * kroneckerFun (I := I) (M := M) (idx 0) ν -
        kroneckerFun (I := I) (M := M) (idx 1) ν * kroneckerFun (I := I) (M := M) (idx 0) μ
    have hU := C.untwistedExpansion U
    conv_lhs => rw [hU]
    rw [gravCoupledConstitutiveMap_apply]
    have hbasis (idx : Fin 2 → Fin n) (μ ν : Fin n) :
        TwistedForm.cast hk
          (TwistedForm.wedgeLeft (C.basisForm idx)
            (((TwistedForm.cast (show n = (k + 1) + 1 by omega) vol).interior
              (C.frame ν)).interior (C.frame μ))) =
          k2 idx μ ν • vol := by
      have hrev : C.basisForm idx = C.revBasisForm ![idx 1, idx 0] := by
        rw [C.revBasisForm_eq_basisForm_rev]
        congr 1; ext j; fin_cases j <;> rfl
      have hit2 :
          (((TwistedForm.cast (show n = (k + 1) + 1 by omega) vol).interior
            (C.frame ν)).interior (C.frame μ)) =
            C.iteratedInterior (TwistedForm.cast (show n = k + 2 by omega) vol) ![μ, ν] := by
        simp only [SmoothCoframe.iteratedInterior_succ, SmoothCoframe.iteratedInterior_zero,
          TwistedForm.cast_cast, Matrix.cons_val_zero]
        rfl
      rw [hrev, hit2, C.wedge_revBasisForm_iteratedInterior (show k + 2 = n by omega) vol
        ![idx 1, idx 0] ![μ, ν]]
      have hcf :
          k2 idx μ ν =
            Matrix.det (Matrix.of fun r s : Fin 2 ↦
              if ![idx 1, idx 0] r = ![μ, ν] s then (1 : ℝ) else 0) • (1 : C^∞⟮I, M; ℝ⟯) := by
        ext x
        simp only [k2, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, ContMDiffMap.coe_smul,
          ContMDiffMap.coe_one, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, Pi.one_apply,
          Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          kroneckerFun_apply, smul_eq_mul, mul_one]
        by_cases h1 : idx 1 = μ <;> by_cases h2 : idx 0 = ν <;>
          by_cases h3 : idx 1 = ν <;> by_cases h4 : idx 0 = μ <;>
          simp [h1, h2, h3, h4]
      rw [hcf, smul_assoc, one_smul]
    simp only [Nat.factorial_two, Nat.cast_ofNat, map_smul, LinearMap.smul_apply,
      map_sum, LinearMap.sum_apply,
      TwistedForm.wedgeLeft_smul_contMDiffMap_left, TwistedForm.wedgeLeft_smul_contMDiffMap_right,
      TwistedForm.cast_smul_contMDiffMap, hbasis]
    have hidx_sum (μ ν : Fin n) :
        (∑ idx : Fin 2 → Fin n, (C.untwistedComponent U idx * k2 idx μ ν) • vol) =
          (-(2 : ℝ)) • (C.untwistedComponent U ![μ, ν] • vol) := by
      have hsub :
          (∑ idx : Fin 2 → Fin n, C.untwistedComponent U idx * k2 idx μ ν) =
            -(2 : ℝ) • C.untwistedComponent U ![μ, ν] := by
        have hperm : C.untwistedComponent U ![ν, μ] = -C.untwistedComponent U ![μ, ν] := by
          ext x
          rw [C.untwistedComponent_apply, ContMDiffMap.coe_neg, Pi.neg_apply,
            C.untwistedComponent_apply]
          let σ_swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1
          have hp := (U.1 x).toAlternatingMap.map_perm (fun j ↦ C.frame (![μ, ν] j) x) σ_swap
          rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.neg_smul, one_smul] at hp
          have hfun : ((fun j : Fin 2 ↦ C.frame (![μ, ν] j) x) ∘ ⇑σ_swap) =
              fun j : Fin 2 ↦ C.frame (![ν, μ] j) x := by
            ext j; fin_cases j <;> rfl
          rwa [hfun] at hp
        have hs (a b : Fin n) :
            (∑ idx : Fin 2 → Fin n,
              C.untwistedComponent U idx *
                (kroneckerFun (idx 1) a * kroneckerFun (idx 0) b)) =
              C.untwistedComponent U ![b, a] := by
          rw [Finset.sum_eq_single ![b, a]]
          · simp
          · intro idx _ hne
            by_cases h1 : idx 1 = a
            · by_cases h0 : idx 0 = b
              · exact absurd (by ext i; fin_cases i <;> simp [h0, h1]) hne
              · simp [kroneckerFun_of_ne h0]
            · simp [kroneckerFun_of_ne h1]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [k2, mul_sub, Finset.sum_sub_distrib, hs μ ν, hs ν μ, hperm]
        ext x; simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_neg, ContMDiffMap.coe_smul,
          Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [← Finset.sum_smul, hsub, smul_assoc]
    have hinner_pt (μ ν : Fin n) :
        (∑ idx : Fin 2 → Fin n, (2⁻¹ : ℝ) • (C.untwistedComponent U idx •
          (∑ ρ : Fin n, ∑ σ : Fin n, χ_gr α' μ ν β' ρ σ * C.untwistedComponent V ![ρ, σ]) •
            (k2 idx μ ν • vol))) =
          (-1 : ℝ) • ((∑ ρ : Fin n, ∑ σ : Fin n,
            C.untwistedComponent U ![μ, ν] * χ_gr α' μ ν β' ρ σ *
              C.untwistedComponent V ![ρ, σ]) • vol) := by
      rw [← Finset.smul_sum]
      have hpull : (∑ idx : Fin 2 → Fin n, C.untwistedComponent U idx •
          (∑ ρ : Fin n, ∑ σ : Fin n, χ_gr α' μ ν β' ρ σ * C.untwistedComponent V ![ρ, σ]) •
            (k2 idx μ ν • vol)) =
          (∑ ρ : Fin n, ∑ σ : Fin n, χ_gr α' μ ν β' ρ σ * C.untwistedComponent V ![ρ, σ]) •
            ∑ idx : Fin 2 → Fin n, (C.untwistedComponent U idx * k2 idx μ ν) • vol := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun idx _ ↦ by simp_rw [← mul_smul]; congr 1; ring
      rw [hpull, hidx_sum μ ν, smul_comm _ (-(2 : ℝ)), smul_smul,
        show (2⁻¹ : ℝ) * -(2 : ℝ) = -1 by norm_num]
      congr 1; rw [← mul_smul]; congr 1; rw [mul_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ ↦ by ring
    have hterm_reord (μ ν : Fin n) (idx : Fin 2 → Fin n) :
        ((2⁻¹ : ℝ) • ∑ ρ : Fin n, ∑ σ : Fin n,
            χ_gr α' μ ν β' ρ σ * C.untwistedComponent V ![ρ, σ]) •
          C.untwistedComponent U idx • (k2 idx μ ν • vol) =
        (2⁻¹ : ℝ) • (C.untwistedComponent U idx •
          (∑ ρ : Fin n, ∑ σ : Fin n, χ_gr α' μ ν β' ρ σ * C.untwistedComponent V ![ρ, σ]) •
            (k2 idx μ ν • vol)) := by
      rw [smul_assoc (2⁻¹ : ℝ), smul_comm _ (C.untwistedComponent U idx)]
    simp_rw [hterm_reord, hinner_pt, ← Finset.smul_sum, smul_smul,
      show (2⁻¹ : ℝ) * (2⁻¹ * -1) = -(2⁻¹ * 2⁻¹ : ℝ) by ring, ← Finset.sum_smul]
  rw [hpair α β A B, hpair β α B A]
  congr 2
  refine (Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ ↦ (Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun μ _ ↦
    Finset.sum_congr rfl fun ν _ ↦ by rw [hsym α μ ν β ρ σ]; ring

/-- **Coframe variation of the total premetric gravitational + matter Lagrangian `4`-form
(`main.tex` Eq. (125), Eqs. (127)–(128), lines 849–880).**
Along any smooth `1`-parameter coframe family `C` with variation `δϑ^α`, `δ(dϑ^β) = d(δϑ^β)`,
an arbitrary non-dynamical index-coupled self-adjoint constitutive family
`H_α = ∑_β D_{αβ}(F^β)` (`A ∧ D_{αβ}(B) = B ∧ D_{βα}(A)`), and matter Lagrangian variation
`δL_mat = ∑_α δϑ^α ∧ Σ_mat_α`,
`δ(L_gr + L_mat) = - ∑_β d(δϑ^β ∧ H_β) - ∑_α δϑ^α ∧ (dH_α - {}^{\mathrm{(gr)}}Σ_α -
{}^{\mathrm{(mat)}}Σ_α)`. -/
theorem premetricGravity_lagrangian_variation
    {C : ℝ → SmoothCoframe I M 4} {δϑ : Fin 4 → SmoothForm I M ℝ 1}
    (hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α) (δϑ α))
    (hdϑ : ∀ β,
      HasUntwistedVariation (fun s ↦ gravFieldStrength (C s) β) (mextDerivₗ I 1 (δϑ β)))
    (D : Fin 4 → Fin 4 → ℝ →
      SmoothForm I M ℝ 2 →ₗ[C^∞⟮I, M; ℝ⟯] TwistedForm I M ℝ 2)
    (hD : ∀ α β, IsNonDynamicalTwistedMap C δϑ (D α β))
    (hsym : ∀ α β (A B : SmoothForm I M ℝ 2),
      TwistedForm.wedgeLeft A (D α β 0 B) = TwistedForm.wedgeLeft B (D β α 0 A))
    {L_mat : ℝ → TwistedForm I M ℝ 4} {curMat : Fin 4 → TwistedForm I M ℝ 3}
    (hmat : HasTwistedVariation L_mat
      (∑ α : Fin 4, TwistedForm.wedgeLeft (δϑ α) (curMat α))) :
    let F : ℝ → Fin 4 → SmoothForm I M ℝ 2 := fun s β ↦ gravFieldStrength (C s) β
    let H : ℝ → Fin 4 → TwistedForm I M ℝ 2 := fun s α ↦ ∑ β : Fin 4, D α β s (F s β)
    HasTwistedVariation (fun s ↦ gravLagrangianForm (F s) (H s) + L_mat s)
      (-(∑ β : Fin 4, TwistedForm.extDeriv 3 (TwistedForm.wedgeLeft (δϑ β) (H 0 β))) -
        ∑ α : Fin 4,
          TwistedForm.wedgeLeft (δϑ α)
            (TwistedForm.extDeriv 2 (H 0 α) -
              gravEnergyMomentumCurrent (C 0) (F 0) (H 0) α - curMat α)) := by
  intro F H
  have hDF (α β : Fin 4) := hasTwistedVariation_mapped hϑ (hD α β) (hdϑ β)
  have hpair (α β : Fin 4) :=
    (HasTwistedVariation.wedgeLeft (hdϑ α) (hDF α β)).cast (show 2 + 2 = 4 by rfl) |>.smul_real
      (-(2⁻¹ : ℝ))
  have hgr_sum :
      HasTwistedVariation
        (fun s ↦ ∑ α : Fin 4, ∑ β : Fin 4,
          -(2⁻¹ : ℝ) • TwistedForm.cast (show 2 + 2 = 4 by rfl)
            (TwistedForm.wedgeLeft (F s α) (D α β s (F s β))))
        (∑ α : Fin 4, ∑ β : Fin 4,
          -(2⁻¹ : ℝ) • TwistedForm.cast (show 2 + 2 = 4 by rfl)
            (TwistedForm.wedgeLeft (mextDerivₗ I 1 (δϑ α)) (D α β 0 (F 0 β)) +
              TwistedForm.wedgeLeft (F 0 α)
                (D α β 0 (mextDerivₗ I 1 (δϑ β)) -
                  D α β 0 (∑ μ : Fin 4,
                    wedgeInteriorUntwisted (δϑ μ) ((C 0).frame μ) (F 0 β)) +
                  ∑ μ : Fin 4,
                    wedgeInteriorTwisted (δϑ μ) ((C 0).frame μ) (D α β 0 (F 0 β))))) :=
    HasTwistedVariation.sum Finset.univ fun α _ ↦
      HasTwistedVariation.sum Finset.univ fun β _ ↦ hpair α β
  have hlag_eq (s : ℝ) :
      gravLagrangianForm (F s) (H s) =
        ∑ α : Fin 4, ∑ β : Fin 4,
          -(2⁻¹ : ℝ) • TwistedForm.cast (show 2 + 2 = 4 by rfl)
            (TwistedForm.wedgeLeft (F s α) (D α β s (F s β))) := by
    unfold gravLagrangianForm
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [H, maxwellLagrangianForm_def, map_sum, Finset.smul_sum]
  simp_rw [← hlag_eq] at hgr_sum
  have htot := hgr_sum.add hmat
  refine Eq.subst
    (motive := HasTwistedVariation (fun s ↦ gravLagrangianForm (F s) (H s) + L_mat s))
    ?_ htot
  -- Collapse the `(α, β)` double sum using `hsym` and `H 0 α = ∑ β, D α β 0 (F 0 β)`:
  have hterm1 :
      (∑ α : Fin 4, ∑ β : Fin 4,
          TwistedForm.wedgeLeft (F 0 α) (D α β 0 (mextDerivₗ I 1 (δϑ β)))) =
        ∑ β : Fin 4, TwistedForm.wedgeLeft (mextDerivₗ I 1 (δϑ β)) (H 0 β) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [H, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ hsym α β (F 0 α) (mextDerivₗ I 1 (δϑ β))
  have hterm2 :
      (∑ α : Fin 4, ∑ β : Fin 4,
          TwistedForm.wedgeLeft (F 0 α)
            (D α β 0 (∑ μ : Fin 4,
              wedgeInteriorUntwisted (δϑ μ) ((C 0).frame μ) (F 0 β)))) =
        ∑ β : Fin 4, ∑ μ : Fin 4,
          TwistedForm.wedgeLeft (wedgeInteriorUntwisted (δϑ μ) ((C 0).frame μ) (F 0 β))
            (H 0 β) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [map_sum, H]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun α _ ↦
      hsym α β (F 0 α) (wedgeInteriorUntwisted (δϑ μ) ((C 0).frame μ) (F 0 β))
  have hterm3 :
      (∑ α : Fin 4, ∑ β : Fin 4,
          TwistedForm.wedgeLeft (F 0 α)
            (∑ μ : Fin 4,
              wedgeInteriorTwisted (δϑ μ) ((C 0).frame μ) (D α β 0 (F 0 β)))) =
        ∑ α : Fin 4, ∑ μ : Fin 4,
          TwistedForm.wedgeLeft (F 0 α)
            (wedgeInteriorTwisted (δϑ μ) ((C 0).frame μ) (H 0 α)) := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [map_sum, H]
    rw [Finset.sum_comm]
    have hsum_wi (u : Finset (Fin 4)) (μ : Fin 4) :
        (∑ β ∈ u, wedgeInteriorTwisted (δϑ μ) ((C 0).frame μ) (D α β 0 (F 0 β))) =
          wedgeInteriorTwisted (δϑ μ) ((C 0).frame μ) (∑ β ∈ u, D α β 0 (F 0 β)) := by
      induction u using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, wedgeInteriorTwisted_zero_form]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, wedgeInteriorTwisted_add_right]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← map_sum, hsum_wi Finset.univ μ]
  have hsimp_gr :
      (∑ α : Fin 4, ∑ β : Fin 4,
          -(2⁻¹ : ℝ) • TwistedForm.cast (show 2 + 2 = 4 by rfl)
            (TwistedForm.wedgeLeft (mextDerivₗ I 1 (δϑ α)) (D α β 0 (F 0 β)) +
              TwistedForm.wedgeLeft (F 0 α)
                (D α β 0 (mextDerivₗ I 1 (δϑ β)) -
                  D α β 0 (∑ μ : Fin 4,
                    wedgeInteriorUntwisted (δϑ μ) ((C 0).frame μ) (F 0 β)) +
                  ∑ μ : Fin 4,
                    wedgeInteriorTwisted (δϑ μ) ((C 0).frame μ) (D α β 0 (F 0 β))))) =
        -(∑ β : Fin 4, TwistedForm.wedgeLeft (mextDerivₗ I 1 (δϑ β)) (H 0 β)) -
          ∑ μ : Fin 4, TwistedForm.wedgeLeft (δϑ μ)
            (∑ β : Fin 4, hilbertCurrent (C 0) (show 2 + 2 = 3 + 1 by rfl) (F 0 β) (H 0 β) μ) := by
    simp only [TwistedForm.cast_rfl, map_add, map_sub, neg_smul, Finset.sum_neg_distrib,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
    have h0 :
        (∑ α : Fin 4, ∑ β : Fin 4,
            TwistedForm.wedgeLeft (mextDerivₗ I 1 (δϑ α)) (D α β 0 (F 0 β))) =
          ∑ α : Fin 4, TwistedForm.wedgeLeft (mextDerivₗ I 1 (δϑ α)) (H 0 α) := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp [H, map_sum]
    rw [h0, hterm1, hterm2, hterm3]
    have hcur_eq :
        (∑ μ : Fin 4, TwistedForm.wedgeLeft (δϑ μ)
            (∑ β : Fin 4, hilbertCurrent (C 0) (show 2 + 2 = 3 + 1 by rfl) (F 0 β) (H 0 β) μ)) =
          (2⁻¹ : ℝ) •
            ((∑ α : Fin 4, ∑ μ : Fin 4,
                TwistedForm.wedgeLeft (F 0 α)
                  (wedgeInteriorTwisted (δϑ μ) ((C 0).frame μ) (H 0 α))) -
              ∑ β : Fin 4, ∑ μ : Fin 4,
                TwistedForm.wedgeLeft (wedgeInteriorUntwisted (δϑ μ) ((C 0).frame μ) (F 0 β))
                  (H 0 β)) := by
      have hw1 (β μ : Fin 4) :
          TwistedForm.wedgeLeft (F 0 β)
              (wedgeInteriorTwisted (δϑ μ) ((C 0).frame μ) (H 0 β)) =
            TwistedForm.wedgeLeft (δϑ μ)
              (wedgeInteriorRight (show 2 + 2 = 3 + 1 by rfl) ((C 0).frame μ) (F 0 β) (H 0 β)) := by
        have h := oneForm_wedge_wedgeInteriorRight (show 2 + 2 = 3 + 1 by rfl)
          (δϑ μ) ((C 0).frame μ) (F 0 β) (H 0 β)
        simp only [TwistedForm.cast_rfl, neg_one_sq, one_smul] at h
        exact h.symm
      have hw2 (β μ : Fin 4) :
          TwistedForm.wedgeLeft (wedgeInteriorUntwisted (δϑ μ) ((C 0).frame μ) (F 0 β)) (H 0 β) =
            TwistedForm.wedgeLeft (δϑ μ)
              (interiorWedgeLeft (show 2 + 2 = 3 + 1 by rfl) ((C 0).frame μ) (F 0 β) (H 0 β)) := by
        have h := oneForm_wedge_interiorWedgeLeft (show 2 + 2 = 3 + 1 by rfl)
          (δϑ μ) ((C 0).frame μ) (F 0 β) (H 0 β)
        simp only [TwistedForm.cast_rfl] at h
        exact h.symm
      simp_rw [hw1, hw2, hilbertCurrent_def, neg_one_sq, one_smul]
      conv_rhs => arg 2; arg 1; rw [Finset.sum_comm]
      conv_rhs => arg 2; arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      simp only [map_sum, LinearMap.map_smul, map_sub, Finset.sum_sub_distrib, ← Finset.smul_sum]
    rw [hcur_eq]
    module
  rw [hsimp_gr]
  have hleib (β : Fin 4) :
      TwistedForm.wedgeLeft (mextDerivₗ I 1 (δϑ β)) (H 0 β) =
        TwistedForm.extDeriv 3 (TwistedForm.wedgeLeft (δϑ β) (H 0 β)) +
          TwistedForm.wedgeLeft (δϑ β) (TwistedForm.extDeriv 2 (H 0 β)) := by
    have hm := maxwell_potential_leibniz (show (1 + 1) + 2 = 3 + 1 by rfl) (δϑ β) (H 0 β)
    simp only [pow_one, neg_one_smul, TwistedForm.cast_rfl, sub_neg_eq_add] at hm
    exact hm
  simp only [hleib, gravEnergyMomentumCurrent, sub_neg_eq_add, map_add, map_sub, map_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

/-- **Full tensorial Eq. (125) specialization of `premetricGravity_lagrangian_variation`.**
For `H_α = gravExcitationForm C (vol_s) rfl χ_gr F α` (`main.tex` lines 844, 850) with
`vol_s = coframeScaledVolume (C 0) (C s) vol₀` and pair-exchange symmetry
`χ_α^{μν}_β^{ρσ} = χ_β^{ρσ}_α^{μν}`, varying `L_gr + L_mat` yields Eq. (128). -/
theorem premetricGravity_chi_lagrangian_variation
    {C : ℝ → SmoothCoframe I M 4} {δϑ : Fin 4 → SmoothForm I M ℝ 1}
    (hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α) (δϑ α))
    (hdϑ : ∀ β,
      HasUntwistedVariation (fun s ↦ gravFieldStrength (C s) β) (mextDerivₗ I 1 (δϑ β)))
    (vol₀ : TwistedForm I M ℝ 4)
    (χ_gr : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → C^∞⟮I, M; ℝ⟯)
    (hsym : ∀ α μ ν β ρ σ, χ_gr α μ ν β ρ σ = χ_gr β ρ σ α μ ν)
    {L_mat : ℝ → TwistedForm I M ℝ 4} {curMat : Fin 4 → TwistedForm I M ℝ 3}
    (hmat : HasTwistedVariation L_mat
      (∑ α : Fin 4, TwistedForm.wedgeLeft (δϑ α) (curMat α))) :
    let F : ℝ → Fin 4 → SmoothForm I M ℝ 2 := fun s β ↦ gravFieldStrength (C s) β
    let H : ℝ → Fin 4 → TwistedForm I M ℝ 2 := fun s α ↦
      gravExcitationForm (C s) (SmoothCoframe.coframeScaledVolume (C 0) (C s) vol₀)
        (show 2 + 2 = 4 by rfl) χ_gr (F s) α
    HasTwistedVariation (fun s ↦ gravLagrangianForm (F s) (H s) + L_mat s)
      (-(∑ β : Fin 4, TwistedForm.extDeriv 3 (TwistedForm.wedgeLeft (δϑ β) (H 0 β))) -
        ∑ α : Fin 4,
          TwistedForm.wedgeLeft (δϑ α)
            (TwistedForm.extDeriv 2 (H 0 α) -
              gravEnergyMomentumCurrent (C 0) (F 0) (H 0) α - curMat α)) := by
  intro F H
  have hmain :
      ∀ (D : Fin 4 → Fin 4 → ℝ →
          SmoothForm I M ℝ 2 →ₗ[C^∞⟮I, M; ℝ⟯] TwistedForm I M ℝ 2)
        (H' : ℝ → Fin 4 → TwistedForm I M ℝ 2),
        (∀ α β, IsNonDynamicalTwistedMap C δϑ (D α β)) →
        (∀ α β (A B : SmoothForm I M ℝ 2),
          TwistedForm.wedgeLeft A (D α β 0 B) = TwistedForm.wedgeLeft B (D β α 0 A)) →
        (∀ s α, ∑ β : Fin 4, D α β s (F s β) = H' s α) →
        HasTwistedVariation (fun s ↦ gravLagrangianForm (F s) (H' s) + L_mat s)
          (-(∑ β : Fin 4, TwistedForm.extDeriv 3 (TwistedForm.wedgeLeft (δϑ β) (H' 0 β))) -
            ∑ α : Fin 4, TwistedForm.wedgeLeft (δϑ α)
              (TwistedForm.extDeriv 2 (H' 0 α) -
                gravEnergyMomentumCurrent (C 0) (F 0) (H' 0) α - curMat α)) := by
    intro D H' hD' hsym' hHeq
    have hH_fun : (fun s α ↦ ∑ β : Fin 4, D α β s (F s β)) = H' := funext fun s ↦ funext (hHeq s)
    have hres := premetricGravity_lagrangian_variation hϑ hdϑ D hD' hsym' hmat
    rw [← hH_fun]; exact hres
  exact hmain
    (fun α β s ↦ gravCoupledConstitutiveMap (C s)
      (SmoothCoframe.coframeScaledVolume (C 0) (C s) vol₀) rfl χ_gr α β)
    H (fun α β ↦ isNonDynamicalTwistedMap_gravCoupledConstitutiveMap C hϑ vol₀ rfl χ_gr α β)
    (fun α β A B ↦ gravCoupledConstitutiveMap_wedge_selfAdjoint (C 0) _ rfl χ_gr hsym α β A B)
    (fun s α ↦ (gravExcitationForm_eq_sum_gravCoupledConstitutiveMap (C s) _ rfl χ_gr (F s) α).symm)

/-- **Diagonal `HodgeTypeMap` specialization of `premetricGravity_lagrangian_variation`
(`H_β = D_β(F^β)`).** -/
theorem premetricGravity_diagonal_lagrangian_variation [T2Space M]
    {C : ℝ → SmoothCoframe I M 4} {δϑ : Fin 4 → SmoothForm I M ℝ 1}
    (hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α) (δϑ α))
    (hdϑ : ∀ β,
      HasUntwistedVariation (fun s ↦ gravFieldStrength (C s) β) (mextDerivₗ I 1 (δϑ β)))
    (D : Fin 4 → ℝ → HodgeTypeMap I M 4 2 2)
    (hD : ∀ β, IsNonDynamicalTwistedMap C δϑ (fun s ↦ (D β s).toLinearMap))
    {L_mat : ℝ → TwistedForm I M ℝ 4} {curMat : Fin 4 → TwistedForm I M ℝ 3}
    (hmat : HasTwistedVariation L_mat
      (∑ α : Fin 4, TwistedForm.wedgeLeft (δϑ α) (curMat α))) :
    let F₀ : Fin 4 → SmoothForm I M ℝ 2 := fun β ↦ gravFieldStrength (C 0) β
    let H₀ : Fin 4 → TwistedForm I M ℝ 2 := fun β ↦ D β 0 (F₀ β)
    HasTwistedVariation
      (fun s ↦
        gravLagrangianForm (fun β ↦ gravFieldStrength (C s) β)
          (fun β ↦ D β s (gravFieldStrength (C s) β)) + L_mat s)
      (-(∑ β : Fin 4, TwistedForm.extDeriv 3 (TwistedForm.wedgeLeft (δϑ β) (H₀ β))) -
        ∑ α : Fin 4,
          TwistedForm.wedgeLeft (δϑ α)
            (TwistedForm.extDeriv 2 (H₀ α) -
              gravEnergyMomentumCurrent (C 0) F₀ H₀ α - curMat α)) := by
  let Dc : Fin 4 → Fin 4 → ℝ → SmoothForm I M ℝ 2 →ₗ[C^∞⟮I, M; ℝ⟯] TwistedForm I M ℝ 2 :=
    fun α β s ↦ if α = β then (D α s).toLinearMap else 0
  have hDc : ∀ α β, IsNonDynamicalTwistedMap C δϑ (Dc α β) := by
    intro α β idx
    by_cases h : α = β
    · subst h; simpa [Dc] using hD α idx
    · simp only [Dc, h, ↓reduceIte, LinearMap.zero_apply, wedgeInteriorTwisted_zero_form,
        Finset.sum_const_zero]
      exact hasTwistedVariation_const (0 : TwistedForm I M ℝ 2)
  have hsym : ∀ α β (A B : SmoothForm I M ℝ 2),
      TwistedForm.wedgeLeft A (Dc α β 0 B) = TwistedForm.wedgeLeft B (Dc β α 0 A) := by
    intro α β A B
    by_cases h : α = β
    · subst h; simp only [Dc, ↓reduceIte]; exact (D α 0).wedge_selfAdjoint A B
    · simp [Dc, h, Ne.symm h]
  have hH_fun (s : ℝ) :
      (fun α ↦ ∑ β : Fin 4, Dc α β s (gravFieldStrength (C s) β)) =
        fun α ↦ D α s (gravFieldStrength (C s) α) := funext fun α ↦ by
    rw [Finset.sum_eq_single α]
    · simp [Dc]
    · intro β _ hne; simp [Dc, Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have res := premetricGravity_lagrangian_variation hϑ hdϑ Dc hDc hsym hmat
  refine Eq.subst (motive := fun Φ : ℝ → Fin 4 → TwistedForm I M ℝ 2 ↦
      HasTwistedVariation
        (fun s ↦ gravLagrangianForm (fun β ↦ gravFieldStrength (C s) β) (Φ s) + L_mat s)
        (-(∑ β : Fin 4, TwistedForm.extDeriv 3 (TwistedForm.wedgeLeft (δϑ β) (Φ 0 β))) -
          ∑ α : Fin 4, TwistedForm.wedgeLeft (δϑ α)
            (TwistedForm.extDeriv 2 (Φ 0 α) -
              gravEnergyMomentumCurrent (C 0) (fun β ↦ gravFieldStrength (C 0) β) (Φ 0) α -
              curMat α)))
    (funext hH_fun) res

/-- **Variational Characterization of the Premetric Gravitational Field Equation
(`main.tex` Eq. (128) and Einstein-type form line 879).**
On a boundaryless Hausdorff `σ`-compact `4`-manifold `M`, the total coframe variation integral
`∫_M (- ∑_β d(δϑ^β ∧ H_β) - ∑_α δϑ^α ∧ (dH_α - {}^{\mathrm{(gr)}}Σ_α - {}^{\mathrm{(mat)}}Σ_α))`
vanishes for all compactly supported coframe variations `δϑ : Fin 4 → SmoothForm I M ℝ 1` **if and
only if** `dH_α = {}^{\mathrm{(gr)}}Σ_α + {}^{\mathrm{(mat)}}Σ_α`, **if and
only if** `dH_α - {}^{\mathrm{(gr)}}Σ_α = {}^{\mathrm{(mat)}}Σ_α` (`main.tex` line 879). -/
theorem premetricGravity_fieldEquation_iff [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] (C₀ : SmoothCoframe I M 4) (F₀ : Fin 4 → SmoothForm I M ℝ 2)
    (H₀ : Fin 4 → TwistedForm I M ℝ 2) (curMat : Fin 4 → TwistedForm I M ℝ 3) :
    let curGr := gravEnergyMomentumCurrent C₀ F₀ H₀
    (∀ δϑ : Fin 4 → SmoothForm I M ℝ 1,
        (∀ α, IsCompact (_root_.tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ) (δϑ α).1)) →
        TwistedForm.integral C₀.dim_eq
          (-(∑ β : Fin 4, TwistedForm.extDeriv 3 (TwistedForm.wedgeLeft (δϑ β) (H₀ β))) -
            ∑ α : Fin 4,
              TwistedForm.wedgeLeft (δϑ α)
                (TwistedForm.extDeriv 2 (H₀ α) - curGr α - curMat α)) = 0) ↔
      (∀ α : Fin 4, TwistedForm.extDeriv 2 (H₀ α) = curGr α + curMat α) ∧
        (∀ α : Fin 4, TwistedForm.extDeriv 2 (H₀ α) - curGr α = curMat α) := by
  intro curGr
  have hequiv_eq :
      ((∀ α : Fin 4, TwistedForm.extDeriv 2 (H₀ α) = curGr α + curMat α) ∧
        (∀ α : Fin 4, TwistedForm.extDeriv 2 (H₀ α) - curGr α = curMat α)) ↔
        ∀ α : Fin 4, TwistedForm.extDeriv 2 (H₀ α) - curGr α - curMat α = 0 := by
    constructor
    · rintro ⟨h1, _⟩ α
      rw [h1 α]
      abel
    · intro h0
      refine ⟨fun α ↦ ?_, fun α ↦ sub_eq_zero.mp (h0 α)⟩
      have h := sub_eq_zero.mp (h0 α)
      calc
        TwistedForm.extDeriv 2 (H₀ α) = (TwistedForm.extDeriv 2 (H₀ α) - curGr α) + curGr α := by
          abel
        _ = curGr α + curMat α := by rw [h]; exact add_comm _ _
  rw [hequiv_eq]
  -- Show that Stokes' theorem eliminates the exact boundary term `- ∑_β d(δϑ^β ∧ H_β)`:
  have hbd_zero (δϑ : Fin 4 → SmoothForm I M ℝ 1)
      (hcomp : ∀ α, IsCompact (_root_.tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ) (δϑ α).1)) :
      TwistedForm.integral C₀.dim_eq
        (∑ β : Fin 4, TwistedForm.extDeriv 3 (TwistedForm.wedgeLeft (δϑ β) (H₀ β))) = 0 := by
    rw [← map_sum, TwistedForm.integral_extDeriv_eq_zero C₀.dim_eq]
    have hsum_comp :
        ∀ (u : Finset (Fin 4)),
          (∑ β ∈ u, TwistedForm.wedgeLeft (δϑ β) (H₀ β)).HasCompactSupport := by
      intro u
      induction u using Finset.induction_on with
      | empty => simpa using TwistedForm.hasCompactSupport_zero
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (TwistedForm.hasCompactSupport_wedgeLeft_of_left (hcomp a) (H₀ a)).add ih
    exact hsum_comp Finset.univ
  constructor
  · intro hint α₀
    -- Test with `δϑ β = if β = α₀ then φ else 0` for arbitrary compactly supported `1`-form `φ`:
    set R := TwistedForm.extDeriv 2 (H₀ α₀) - curGr α₀ - curMat α₀
    have : NeZero 4 := ⟨by decide⟩
    refine C₀.eq_zero_of_forall_wedgeLeft_revBasisForm (show 3 + 1 = 4 by rfl) R fun μ ↦ ?_
    apply (TwistedForm.cast (I := I) (M := M) (F := ℝ) (show 1 + 3 = 4 by rfl)).injective
    rw [map_zero, TwistedForm.cast_rfl]
    refine TwistedForm.eq_zero_of_forall_integral_smul_eq_zero C₀.dim_eq _ fun f hf ↦ ?_
    let φ : SmoothForm I M ℝ 1 := f • C₀.revBasisForm μ
    have hφ_comp : IsCompact (_root_.tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ) φ.1) := by
      refine hf.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport f))
      intro x hx; by_contra hnx; apply hx
      have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport hnx
      change (φ.1 x : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) = 0; ext vec; simp [φ, hf0]
    let δϑ : Fin 4 → SmoothForm I M ℝ 1 := fun β ↦ if β = α₀ then φ else 0
    have hδ_comp (β : Fin 4) :
        IsCompact (_root_.tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ) (δϑ β).1) := by
      by_cases hβ : β = α₀
      · simpa [δϑ, hβ] using hφ_comp
      · refine isCompact_empty.of_isClosed_subset (isClosed_tsupport _)
          (closure_minimal ?_ isClosed_empty)
        intro x hx
        simp only [δϑ, hβ, ↓reduceIte] at hx
        exact hx rfl
    have hval := hint δϑ hδ_comp
    have hbd_c : (∑ β : Fin 4,
          TwistedForm.extDeriv 3 (TwistedForm.wedgeLeft (δϑ β) (H₀ β))).HasCompactSupport := by
      have h1 : ∀ u : Finset (Fin 4), (∑ β ∈ u,
          TwistedForm.extDeriv 3 (TwistedForm.wedgeLeft (δϑ β) (H₀ β))).HasCompactSupport := by
        intro u; induction u using Finset.induction_on with
        | empty => simpa using TwistedForm.hasCompactSupport_zero
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          have hca : (TwistedForm.extDeriv 3
              (TwistedForm.wedgeLeft (δϑ a) (H₀ a))).HasCompactSupport := by
            have hcw := TwistedForm.hasCompactSupport_wedgeLeft_of_left (hδ_comp a) (H₀ a)
            rw [TwistedForm.hasCompactSupport_iff] at hcw
            rw [TwistedForm.hasCompactSupport_iff, TwistedForm.toCoverForm_extDeriv,
              mextDerivₗ_apply]
            exact hcw.of_isClosed_subset (isClosed_tsupport _)
              (RoughForm.tsupport_mextDeriv_subset _)
          exact hca.add ih
      exact h1 Finset.univ
    have hsum_single : (∑ α : Fin 4,
          TwistedForm.wedgeLeft (δϑ α) (TwistedForm.extDeriv 2 (H₀ α) - curGr α - curMat α)) =
        TwistedForm.wedgeLeft φ R := by
      rw [Finset.sum_eq_single α₀]
      · simp [δϑ, R]
      · intro α _ hne; simp [δϑ, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum_single] at hval
    have hR_c : (TwistedForm.wedgeLeft φ R).HasCompactSupport :=
      TwistedForm.hasCompactSupport_wedgeLeft_of_left hφ_comp R
    rw [TwistedForm.integral_sub C₀.dim_eq hbd_c.neg hR_c, TwistedForm.integral_neg,
      hbd_zero δϑ hδ_comp, neg_zero, zero_sub, neg_eq_zero] at hval
    rw [← TwistedForm.wedgeLeft_smul_contMDiffMap_left]
    exact hval
  · intro h0 δϑ hcomp
    simp_rw [h0, map_zero, Finset.sum_const_zero, sub_zero, TwistedForm.integral_neg,
      hbd_zero δϑ hcomp, neg_zero]

end PremetricGravity

end Papers.arxiv_2211_03092
