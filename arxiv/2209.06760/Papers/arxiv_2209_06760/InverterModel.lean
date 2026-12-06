module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohammad Pirani, Mehdi Hosseinzadeh,
Joshua A. Taylor, and Bruno Sinopoli, "Optimal Active Fault Detection in Inverter-Based Grids",
arXiv:2209.06760 (v1), https://arxiv.org/abs/2209.06760. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06760.InverterControl
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Inverter State-Space Realizations, Physical ODE Bridges, and Equilibria (`arXiv:2209.06760v1`)

This module formalizes Sections II-C, II-D, III, and IV-B of Mohammad Pirani, Mehdi Hosseinzadeh,
Joshua A. Taylor, and Bruno Sinopoli, *Optimal Active Fault Detection in Inverter-Based Grids*
(`arXiv:2209.06760v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
- Single-axis and two-axis $dq$ state-space matrices (`faultFreeChannelA`, `faultFreeChannelB`,
  `faultFreeChannelAPaper`, `faultFreeChannelBPaper`, `faultyChannelA`, `faultyChannelB`,
  `faultFreeMatA`, `faultFreeMatB`, `faultFreeMatAPaper`, `faultFreeMatBPaper`, `faultFreeMatC`,
  `faultyMatA`, `faultyMatB`, `faultyMatC`, `twoAxisInput`) and Kronecker product factorizations;
- Physical cascaded PI / FCL ODE predicates (`IsFaultFreeCascadedODE`, `IsFaultyFCLODE`),
  state-space equivalences, PI-controller-to-ODE bridges
  (`isFaultFreeCascadedODE_of_piControllers`, `isFaultyFCLODE_of_piControllers`), and non-vacuity
  witnesses on `paperInverterCircuit` (`exists_isFaultFreeCascadedODE`, `exists_isFaultyFCLODE`);
- Determinants, invertibility, unique steady-state equilibria (`faultFreeEquilibrium`,
  `faultyEquilibrium`), and steady-state perturbation attenuation;
- Forward-Euler discretization operators (`eulerDiscA`, `eulerDiscB`).
-/

public section

namespace Papers.arxiv_2209_06760

open scoped Matrix

/-! ### 1. State-Space Realizations and Kronecker Product Factorizations -/

/-- Repaired single-axis fault-free state matrix $A_h \in \mathbb{R}^{3 \times 3}$ in state order
$[z_1, I_i, z_3]^\top$ under resistive load $V_{\mathrm{PCC}} = R I_i$. -/
noncomputable def faultFreeChannelA (p : InverterCircuit) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -p.kiI - p.kiI * p.kpV * p.R, p.kiI],
    ![p.vDC / (2 * p.L1),
      -(p.kpI * p.vDC / (2 * p.L1) + p.R1 / p.L1 + p.kpI * p.kpV * p.vDC * p.R / (2 * p.L1)),
      p.kpI * p.vDC / (2 * p.L1)],
    ![0, -p.kiV * p.R, 0] ]

lemma faultFreeChannelA_def (p : InverterCircuit) :
    faultFreeChannelA p = Matrix.of ![![0, -p.kiI - p.kiI * p.kpV * p.R, p.kiI],
      ![p.vDC / (2 * p.L1),
        -(p.kpI * p.vDC / (2 * p.L1) + p.R1 / p.L1 + p.kpI * p.kpV * p.vDC * p.R / (2 * p.L1)),
        p.kpI * p.vDC / (2 * p.L1)],
      ![0, -p.kiV * p.R, 0] ] := by rfl

@[simp, grind =] lemma faultFreeChannelA_zero_zero (p : InverterCircuit) :
    faultFreeChannelA p 0 0 = 0 := by rfl
@[simp, grind =] lemma faultFreeChannelA_zero_one (p : InverterCircuit) :
    faultFreeChannelA p 0 1 = -p.kiI - p.kiI * p.kpV * p.R := by rfl
@[simp, grind =] lemma faultFreeChannelA_zero_two (p : InverterCircuit) :
    faultFreeChannelA p 0 2 = p.kiI := by rfl
@[simp, grind =] lemma faultFreeChannelA_one_zero (p : InverterCircuit) :
    faultFreeChannelA p 1 0 = p.vDC / (2 * p.L1) := by rfl
@[simp, grind =] lemma faultFreeChannelA_one_one (p : InverterCircuit) :
    faultFreeChannelA p 1 1 = -(p.kpI * p.vDC / (2 * p.L1) + p.R1 / p.L1 +
      p.kpI * p.kpV * p.vDC * p.R / (2 * p.L1)) := by rfl
@[simp, grind =] lemma faultFreeChannelA_one_two (p : InverterCircuit) :
    faultFreeChannelA p 1 2 = p.kpI * p.vDC / (2 * p.L1) := by rfl
@[simp, grind =] lemma faultFreeChannelA_two_zero (p : InverterCircuit) :
    faultFreeChannelA p 2 0 = 0 := by rfl
@[simp, grind =] lemma faultFreeChannelA_two_one (p : InverterCircuit) :
    faultFreeChannelA p 2 1 = -p.kiV * p.R := by rfl
@[simp, grind =] lemma faultFreeChannelA_two_two (p : InverterCircuit) :
    faultFreeChannelA p 2 2 = 0 := by rfl

/-- Repaired single-axis fault-free input matrix $B_h \in \mathbb{R}^{3 \times 2}$ for single-axis
input $[V_{\mathrm{PCC}}^{\mathrm{ref}}, \Delta u]^\top$. -/
noncomputable def faultFreeChannelB (p : InverterCircuit) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![p.kiI * p.kpV, p.kiI],
    ![p.kpI * p.kpV * p.vDC / (2 * p.L1), p.kpI * p.vDC / (2 * p.L1)], ![p.kiV, 0] ]

lemma faultFreeChannelB_def (p : InverterCircuit) :
    faultFreeChannelB p = Matrix.of ![![p.kiI * p.kpV, p.kiI],
      ![p.kpI * p.kpV * p.vDC / (2 * p.L1), p.kpI * p.vDC / (2 * p.L1)], ![p.kiV, 0] ] := by rfl

@[simp, grind =] lemma faultFreeChannelB_zero_zero (p : InverterCircuit) :
    faultFreeChannelB p 0 0 = p.kiI * p.kpV := by rfl
@[simp, grind =] lemma faultFreeChannelB_zero_one (p : InverterCircuit) :
    faultFreeChannelB p 0 1 = p.kiI := by rfl
@[simp, grind =] lemma faultFreeChannelB_one_zero (p : InverterCircuit) :
    faultFreeChannelB p 1 0 = p.kpI * p.kpV * p.vDC / (2 * p.L1) := by rfl
@[simp, grind =] lemma faultFreeChannelB_one_one (p : InverterCircuit) :
    faultFreeChannelB p 1 1 = p.kpI * p.vDC / (2 * p.L1) := by rfl
@[simp, grind =] lemma faultFreeChannelB_two_zero (p : InverterCircuit) :
    faultFreeChannelB p 2 0 = p.kiV := by rfl
@[simp, grind =] lemma faultFreeChannelB_two_one (p : InverterCircuit) :
    faultFreeChannelB p 2 1 = 0 := by rfl

/-- Verbatim printed single-axis fault-free state matrix $A_h$ from `eqn:cn09j2`, whose $(0, 1)$
entry omits the resistive load factor $R$ on $-k_i^I k_p^V$. -/
noncomputable def faultFreeChannelAPaper (p : InverterCircuit) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -p.kiI - p.kiI * p.kpV, p.kiI],
    ![p.vDC / (2 * p.L1),
      -(p.kpI * p.vDC / (2 * p.L1) + p.R1 / p.L1 + p.kpI * p.kpV * p.vDC * p.R / (2 * p.L1)),
      p.kpI * p.vDC / (2 * p.L1)],
    ![0, -p.kiV * p.R, 0] ]

lemma faultFreeChannelAPaper_def (p : InverterCircuit) :
    faultFreeChannelAPaper p = Matrix.of ![![0, -p.kiI - p.kiI * p.kpV, p.kiI],
      ![p.vDC / (2 * p.L1),
        -(p.kpI * p.vDC / (2 * p.L1) + p.R1 / p.L1 + p.kpI * p.kpV * p.vDC * p.R / (2 * p.L1)),
        p.kpI * p.vDC / (2 * p.L1)],
      ![0, -p.kiV * p.R, 0] ] := by rfl

@[simp, grind =] lemma faultFreeChannelAPaper_zero_zero (p : InverterCircuit) :
    faultFreeChannelAPaper p 0 0 = 0 := by rfl
@[simp, grind =] lemma faultFreeChannelAPaper_zero_one (p : InverterCircuit) :
    faultFreeChannelAPaper p 0 1 = -p.kiI - p.kiI * p.kpV := by rfl
@[simp, grind =] lemma faultFreeChannelAPaper_zero_two (p : InverterCircuit) :
    faultFreeChannelAPaper p 0 2 = p.kiI := by rfl

/-- Verbatim printed single-axis fault-free input matrix $B_h$ from `eqn:cn09j2`, whose $(1, 0)$
entry prints $\frac{k_p^I k_i^I V_{\mathrm{DC}}}{2 L_1}$ in place of
$\frac{k_p^I k_p^V V_{\mathrm{DC}}}{2 L_1}$. -/
noncomputable def faultFreeChannelBPaper (p : InverterCircuit) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![p.kiI * p.kpV, p.kiI],
    ![p.kpI * p.kiI * p.vDC / (2 * p.L1), p.kpI * p.vDC / (2 * p.L1)], ![p.kiV, 0] ]

lemma faultFreeChannelBPaper_def (p : InverterCircuit) :
    faultFreeChannelBPaper p = Matrix.of ![![p.kiI * p.kpV, p.kiI],
      ![p.kpI * p.kiI * p.vDC / (2 * p.L1), p.kpI * p.vDC / (2 * p.L1)], ![p.kiV, 0] ] := by rfl

@[simp, grind =] lemma faultFreeChannelBPaper_one_zero (p : InverterCircuit) :
    faultFreeChannelBPaper p 1 0 = p.kpI * p.kiI * p.vDC / (2 * p.L1) := by rfl
@[simp, grind =] lemma faultFreeChannelBPaper_one_one (p : InverterCircuit) :
    faultFreeChannelBPaper p 1 1 = p.kpI * p.vDC / (2 * p.L1) := by rfl

/-- Single-axis faulty-mode state matrix $A_f \in \mathbb{R}^{2 \times 2}$ in state order
$[z_1, I_i]^\top$ when the fault current limiter is active (`eqn:cn09j2`). -/
noncomputable def faultyChannelA (p : InverterCircuit) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -p.kiI], ![p.vDC / (2 * p.L1), -(p.kpI * p.vDC / (2 * p.L1) + p.R1 / p.L1)] ]

lemma faultyChannelA_def (p : InverterCircuit) :
    faultyChannelA p = Matrix.of ![![0, -p.kiI],
      ![p.vDC / (2 * p.L1), -(p.kpI * p.vDC / (2 * p.L1) + p.R1 / p.L1)] ] := by rfl

@[simp, grind =] lemma faultyChannelA_zero_zero (p : InverterCircuit) :
    faultyChannelA p 0 0 = 0 := by rfl
@[simp, grind =] lemma faultyChannelA_zero_one (p : InverterCircuit) :
    faultyChannelA p 0 1 = -p.kiI := by rfl
@[simp, grind =] lemma faultyChannelA_one_zero (p : InverterCircuit) :
    faultyChannelA p 1 0 = p.vDC / (2 * p.L1) := by rfl
@[simp, grind =] lemma faultyChannelA_one_one (p : InverterCircuit) :
    faultyChannelA p 1 1 = -(p.kpI * p.vDC / (2 * p.L1) + p.R1 / p.L1) := by rfl

/-- Single-axis faulty-mode input matrix $B_f \in \mathbb{R}^{2 \times 2}$ for single-axis input
$[\zeta_U, \Delta u]^\top$ when the fault current limiter is active (`eqn:cn09j2`). -/
noncomputable def faultyChannelB (p : InverterCircuit) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![p.kiI, p.kiI], ![p.kpI * p.vDC / (2 * p.L1), p.kpI * p.vDC / (2 * p.L1)] ]

lemma faultyChannelB_def (p : InverterCircuit) :
    faultyChannelB p = Matrix.of ![![p.kiI, p.kiI],
      ![p.kpI * p.vDC / (2 * p.L1), p.kpI * p.vDC / (2 * p.L1)] ] := by rfl

@[simp, grind =] lemma faultyChannelB_zero_zero (p : InverterCircuit) :
    faultyChannelB p 0 0 = p.kiI := by rfl
@[simp, grind =] lemma faultyChannelB_zero_one (p : InverterCircuit) :
    faultyChannelB p 0 1 = p.kiI := by rfl
@[simp, grind =] lemma faultyChannelB_one_zero (p : InverterCircuit) :
    faultyChannelB p 1 0 = p.kpI * p.vDC / (2 * p.L1) := by rfl
@[simp, grind =] lemma faultyChannelB_one_one (p : InverterCircuit) :
    faultyChannelB p 1 1 = p.kpI * p.vDC / (2 * p.L1) := by rfl

/-- Explicit block-diagonal two-axis $dq$ fault-free state matrix $A_h^{dq} \in
\mathbb{R}^{6 \times 6}$ in state order $[z_1^d, I_i^d, z_3^d, z_1^q, I_i^q, z_3^q]^\top$. -/
noncomputable def faultFreeMatA (p : InverterCircuit) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun r c ↦ if r.val / 3 = c.val / 3 then faultFreeChannelA p
    ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 3, Nat.mod_lt _ (by decide)⟩ else 0

lemma faultFreeMatA_def (p : InverterCircuit) :
    faultFreeMatA p = Matrix.of fun r c ↦ if r.val / 3 = c.val / 3 then faultFreeChannelA p
      ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 3, Nat.mod_lt _ (by decide)⟩ else 0 := by rfl

@[simp, grind =] lemma faultFreeMatA_apply (p : InverterCircuit) (r c : Fin 6) :
    faultFreeMatA p r c = if r.val / 3 = c.val / 3 then faultFreeChannelA p
      ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 3, Nat.mod_lt _ (by decide)⟩ else 0 := by rfl

/-- Explicit block-diagonal two-axis $dq$ fault-free input matrix $B_h^{dq} \in
\mathbb{R}^{6 \times 4}$ for input $[V_{\mathrm{PCC}}^{\mathrm{ref}, d}, \Delta u^d,
V_{\mathrm{PCC}}^{\mathrm{ref}, q}, \Delta u^q]^\top$. -/
noncomputable def faultFreeMatB (p : InverterCircuit) : Matrix (Fin 6) (Fin 4) ℝ :=
  Matrix.of fun r c ↦ if r.val / 3 = c.val / 2 then faultFreeChannelB p
    ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ else 0

lemma faultFreeMatB_def (p : InverterCircuit) :
    faultFreeMatB p = Matrix.of fun r c ↦ if r.val / 3 = c.val / 2 then faultFreeChannelB p
      ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ else 0 := by rfl

@[simp, grind =] lemma faultFreeMatB_apply (p : InverterCircuit) (r : Fin 6) (c : Fin 4) :
    faultFreeMatB p r c = if r.val / 3 = c.val / 2 then faultFreeChannelB p
      ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ else 0 := by rfl

/-- Two-axis $dq$ fault-free state matrix built from `faultFreeChannelAPaper`. -/
noncomputable def faultFreeMatAPaper (p : InverterCircuit) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun r c ↦ if r.val / 3 = c.val / 3 then faultFreeChannelAPaper p
    ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 3, Nat.mod_lt _ (by decide)⟩ else 0

lemma faultFreeMatAPaper_def (p : InverterCircuit) :
    faultFreeMatAPaper p = Matrix.of fun r c ↦ if r.val / 3 = c.val / 3 then
      faultFreeChannelAPaper p ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩
        ⟨c.val % 3, Nat.mod_lt _ (by decide)⟩ else 0 := by rfl

@[simp, grind =] lemma faultFreeMatAPaper_apply (p : InverterCircuit) (r c : Fin 6) :
    faultFreeMatAPaper p r c = if r.val / 3 = c.val / 3 then faultFreeChannelAPaper p
      ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 3, Nat.mod_lt _ (by decide)⟩ else 0 := by rfl

/-- Two-axis $dq$ fault-free input matrix built from `faultFreeChannelBPaper`. -/
noncomputable def faultFreeMatBPaper (p : InverterCircuit) : Matrix (Fin 6) (Fin 4) ℝ :=
  Matrix.of fun r c ↦ if r.val / 3 = c.val / 2 then faultFreeChannelBPaper p
    ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ else 0

lemma faultFreeMatBPaper_def (p : InverterCircuit) :
    faultFreeMatBPaper p = Matrix.of fun r c ↦ if r.val / 3 = c.val / 2 then
      faultFreeChannelBPaper p ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩
        ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ else 0 := by rfl

@[simp, grind =] lemma faultFreeMatBPaper_apply (p : InverterCircuit) (r : Fin 6) (c : Fin 4) :
    faultFreeMatBPaper p r c = if r.val / 3 = c.val / 2 then faultFreeChannelBPaper p
      ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ else 0 := by rfl

/-- Fault-free output measurement matrix $C_h \in \mathbb{R}^{2 \times 6}$ extracting the $dq$
inverter current $(I_i^d, I_i^q) = (x_2, x_5)$ (`eqn:cn09j2svs`). -/
def faultFreeMatC : Matrix (Fin 2) (Fin 6) ℝ :=
  Matrix.of fun r c ↦ if (r = 0 ∧ c = 1) ∨ (r = 1 ∧ c = 4) then 1 else 0

lemma faultFreeMatC_def :
    faultFreeMatC = Matrix.of fun r c ↦ if (r = 0 ∧ c = 1) ∨ (r = 1 ∧ c = 4) then 1 else 0 := by rfl

@[simp, grind =] lemma faultFreeMatC_apply (r : Fin 2) (c : Fin 6) :
    faultFreeMatC r c = if (r = 0 ∧ c = 1) ∨ (r = 1 ∧ c = 4) then 1 else 0 := by rfl

@[simp, grind =] lemma faultFreeMatC_mulVec (x : Fin 6 → ℝ) :
    faultFreeMatC *ᵥ x = ![x 1, x 4] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec_apply_eq_sum]

/-- Explicit block-diagonal two-axis $dq$ faulty-mode state matrix $A_f^{dq} \in
\mathbb{R}^{4 \times 4}$ in state order $[z_1^d, I_i^d, z_1^q, I_i^q]^\top$. -/
noncomputable def faultyMatA (p : InverterCircuit) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦ if r.val / 2 = c.val / 2 then faultyChannelA p
    ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ else 0

lemma faultyMatA_def (p : InverterCircuit) :
    faultyMatA p = Matrix.of fun r c ↦ if r.val / 2 = c.val / 2 then faultyChannelA p
      ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ else 0 := by rfl

@[simp, grind =] lemma faultyMatA_apply (p : InverterCircuit) (r c : Fin 4) :
    faultyMatA p r c = if r.val / 2 = c.val / 2 then faultyChannelA p
      ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ else 0 := by rfl

/-- Explicit block-diagonal two-axis $dq$ faulty-mode input matrix $B_f^{dq} \in
\mathbb{R}^{4 \times 4}$ for input $[\zeta_U^d, \Delta u^d, \zeta_U^q, \Delta u^q]^\top$. -/
noncomputable def faultyMatB (p : InverterCircuit) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦ if r.val / 2 = c.val / 2 then faultyChannelB p
    ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ else 0

lemma faultyMatB_def (p : InverterCircuit) :
    faultyMatB p = Matrix.of fun r c ↦ if r.val / 2 = c.val / 2 then faultyChannelB p
      ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ else 0 := by rfl

@[simp, grind =] lemma faultyMatB_apply (p : InverterCircuit) (r c : Fin 4) :
    faultyMatB p r c = if r.val / 2 = c.val / 2 then faultyChannelB p
      ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ else 0 := by rfl

/-- Faulty-mode output measurement matrix $C_f \in \mathbb{R}^{2 \times 4}$ extracting the $dq$
inverter current $(I_i^d, I_i^q) = (x_2, x_4)$. -/
def faultyMatC : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun r c ↦ if (r = 0 ∧ c = 1) ∨ (r = 1 ∧ c = 3) then 1 else 0

lemma faultyMatC_def :
    faultyMatC = Matrix.of fun r c ↦ if (r = 0 ∧ c = 1) ∨ (r = 1 ∧ c = 3) then 1 else 0 := by rfl

@[simp, grind =] lemma faultyMatC_apply (r : Fin 2) (c : Fin 4) :
    faultyMatC r c = if (r = 0 ∧ c = 1) ∨ (r = 1 ∧ c = 3) then 1 else 0 := by rfl

@[simp, grind =] lemma faultyMatC_mulVec (x : Fin 4 → ℝ) :
    faultyMatC *ᵥ x = ![x 1, x 3] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec_apply_eq_sum]

/-- Interleaved two-axis $dq$ input vector $[u_{\mathrm{nom}}^d, \Delta u^d, u_{\mathrm{nom}}^q,
\Delta u^q]^\top \in \mathbb{R}^4$ combining nominal setpoint $u_{\mathrm{nom}}$ and active
perturbation $\Delta u$. -/
def twoAxisInput (nom du : Fin 2 → ℝ) : Fin 4 → ℝ := ![nom 0, du 0, nom 1, du 1]

lemma twoAxisInput_def (nom du : Fin 2 → ℝ) :
    twoAxisInput nom du = ![nom 0, du 0, nom 1, du 1] := by rfl

@[simp, grind =] lemma twoAxisInput_zero (nom du : Fin 2 → ℝ) : twoAxisInput nom du 0 = nom 0 := by
  rfl
@[simp, grind =] lemma twoAxisInput_one (nom du : Fin 2 → ℝ) : twoAxisInput nom du 1 = du 0 := by
  rfl
@[simp, grind =] lemma twoAxisInput_two (nom du : Fin 2 → ℝ) : twoAxisInput nom du 2 = nom 1 := by
  rfl
@[simp, grind =] lemma twoAxisInput_three (nom du : Fin 2 → ℝ) : twoAxisInput nom du 3 = du 1 := by
  rfl

private lemma one_kronecker_reindex_eq {n m : ℕ} [NeZero n] [NeZero m]
    (M : Matrix (Fin n) (Fin m) ℝ) (r : Fin (2 * n)) (c : Fin (2 * m)) :
    (Matrix.reindex (finProdFinEquiv (m := 2) (n := n)) (finProdFinEquiv (m := 2) (n := m))
      (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℝ) M)) r c =
      if r.val / n = c.val / m then
        M ⟨r.val % n, Nat.mod_lt _ (NeZero.pos n)⟩ ⟨c.val % m, Nat.mod_lt _ (NeZero.pos m)⟩
      else 0 := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finProdFinEquiv_symm_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fin.divNat, Fin.modNat, Fin.ext_iff]
  split_ifs <;> simp

/-- Kronecker product factorization $A_h^{dq} = I_2 \otimes A_h$ (`eqn:cn09j2svs`). -/
theorem faultFreeMatA_eq_kronecker (p : InverterCircuit) :
    faultFreeMatA p =
      Matrix.reindex (finProdFinEquiv (m := 2) (n := 3)) (finProdFinEquiv (m := 2) (n := 3))
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℝ) (faultFreeChannelA p)) := by
  ext r c; exact (one_kronecker_reindex_eq (faultFreeChannelA p) r c).symm

/-- Kronecker product factorization $B_h^{dq} = I_2 \otimes B_h$ (`eqn:cn09j2svs`). -/
theorem faultFreeMatB_eq_kronecker (p : InverterCircuit) :
    faultFreeMatB p =
      Matrix.reindex (finProdFinEquiv (m := 2) (n := 3)) (finProdFinEquiv (m := 2) (n := 2))
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℝ) (faultFreeChannelB p)) := by
  ext r c; exact (one_kronecker_reindex_eq (faultFreeChannelB p) r c).symm

/-- Kronecker product factorization for the printed matrix `faultFreeMatAPaper`. -/
theorem faultFreeMatAPaper_eq_kronecker (p : InverterCircuit) :
    faultFreeMatAPaper p =
      Matrix.reindex (finProdFinEquiv (m := 2) (n := 3)) (finProdFinEquiv (m := 2) (n := 3))
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (faultFreeChannelAPaper p)) := by
  ext r c; exact (one_kronecker_reindex_eq (faultFreeChannelAPaper p) r c).symm

/-- Kronecker product factorization for the printed matrix `faultFreeMatBPaper`. -/
theorem faultFreeMatBPaper_eq_kronecker (p : InverterCircuit) :
    faultFreeMatBPaper p =
      Matrix.reindex (finProdFinEquiv (m := 2) (n := 3)) (finProdFinEquiv (m := 2) (n := 2))
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (faultFreeChannelBPaper p)) := by
  ext r c; exact (one_kronecker_reindex_eq (faultFreeChannelBPaper p) r c).symm

/-- Kronecker product factorization $A_f^{dq} = I_2 \otimes A_f$. -/
theorem faultyMatA_eq_kronecker (p : InverterCircuit) :
    faultyMatA p =
      Matrix.reindex (finProdFinEquiv (m := 2) (n := 2)) (finProdFinEquiv (m := 2) (n := 2))
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℝ) (faultyChannelA p)) := by
  ext r c; exact (one_kronecker_reindex_eq (faultyChannelA p) r c).symm

/-- Kronecker product factorization $B_f^{dq} = I_2 \otimes B_f$. -/
theorem faultyMatB_eq_kronecker (p : InverterCircuit) :
    faultyMatB p =
      Matrix.reindex (finProdFinEquiv (m := 2) (n := 2)) (finProdFinEquiv (m := 2) (n := 2))
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℝ) (faultyChannelB p)) := by
  ext r c; exact (one_kronecker_reindex_eq (faultyChannelB p) r c).symm

/-! ### 2. Physical Cascaded PI / FCL ODE Equivalences and PI Controller Bridges -/

/-- Physical two-axis cascaded outer-voltage / inner-current PI + resistive-load
($V_{\mathrm{PCC}} = R I_i$) ODE at time $t$ for state trajectory
$x(t) = [z_1^d, I_i^d, z_3^d, z_1^q, I_i^q, z_3^q]^\top$. -/
def IsFaultFreeCascadedODE (p : InverterCircuit) (vRef du : Fin 2 → ℝ)
    (x : ℝ → Fin 6 → ℝ) (t : ℝ) : Prop :=
  let e2d := vRef 0 - p.R * x t 1
  let e2q := vRef 1 - p.R * x t 4
  let e1d := p.kpV * e2d + x t 2 + du 0 - x t 1
  let e1q := p.kpV * e2q + x t 5 + du 1 - x t 4
  let uId := p.kpI * e1d + x t 0
  let uIq := p.kpI * e1q + x t 3
  HasDerivAt (fun s ↦ x s 0) (p.kiI * e1d) t ∧
  (∃ dId : ℝ, HasDerivAt (fun s ↦ x s 1) dId t ∧
    p.L1 * dId = (1 / 2 : ℝ) * p.vDC * uId - p.R1 * x t 1) ∧
  HasDerivAt (fun s ↦ x s 2) (p.kiV * e2d) t ∧
  HasDerivAt (fun s ↦ x s 3) (p.kiI * e1q) t ∧
  (∃ dIq : ℝ, HasDerivAt (fun s ↦ x s 4) dIq t ∧
    p.L1 * dIq = (1 / 2 : ℝ) * p.vDC * uIq - p.R1 * x t 4) ∧
  HasDerivAt (fun s ↦ x s 5) (p.kiV * e2q) t

lemma isFaultFreeCascadedODE_def (p : InverterCircuit) (vRef du : Fin 2 → ℝ)
    (x : ℝ → Fin 6 → ℝ) (t : ℝ) :
    IsFaultFreeCascadedODE p vRef du x t =
      (let e2d := vRef 0 - p.R * x t 1; let e2q := vRef 1 - p.R * x t 4
       let e1d := p.kpV * e2d + x t 2 + du 0 - x t 1
       let e1q := p.kpV * e2q + x t 5 + du 1 - x t 4
       let uId := p.kpI * e1d + x t 0; let uIq := p.kpI * e1q + x t 3
       HasDerivAt (fun s ↦ x s 0) (p.kiI * e1d) t ∧
       (∃ dId : ℝ, HasDerivAt (fun s ↦ x s 1) dId t ∧
         p.L1 * dId = (1 / 2 : ℝ) * p.vDC * uId - p.R1 * x t 1) ∧
       HasDerivAt (fun s ↦ x s 2) (p.kiV * e2d) t ∧
       HasDerivAt (fun s ↦ x s 3) (p.kiI * e1q) t ∧
       (∃ dIq : ℝ, HasDerivAt (fun s ↦ x s 4) dIq t ∧
         p.L1 * dIq = (1 / 2 : ℝ) * p.vDC * uIq - p.R1 * x t 4) ∧
       HasDerivAt (fun s ↦ x s 5) (p.kiV * e2q) t) := by rfl

/-- Componentwise expansion of $A_h^{dq} x + B_h^{dq} [V_{\mathrm{PCC}}^{\mathrm{ref}, d},
\Delta u^d, V_{\mathrm{PCC}}^{\mathrm{ref}, q}, \Delta u^q]^\top$. -/
lemma faultFree_rhs_eq (p : InverterCircuit)
    (vRef du : Fin 2 → ℝ) (x : Fin 6 → ℝ) :
    let rhs := faultFreeMatA p *ᵥ x + faultFreeMatB p *ᵥ twoAxisInput vRef du
    rhs 0 = p.kiI * (p.kpV * (vRef 0 - p.R * x 1) + x 2 + du 0 - x 1) ∧
    rhs 1 = ((1 / 2 : ℝ) * p.vDC *
      (p.kpI * (p.kpV * (vRef 0 - p.R * x 1) + x 2 + du 0 - x 1) + x 0) -
      p.R1 * x 1) / p.L1 ∧
    rhs 2 = p.kiV * (vRef 0 - p.R * x 1) ∧
    rhs 3 = p.kiI * (p.kpV * (vRef 1 - p.R * x 4) + x 5 + du 1 - x 4) ∧
    rhs 4 = ((1 / 2 : ℝ) * p.vDC *
      (p.kpI * (p.kpV * (vRef 1 - p.R * x 4) + x 5 + du 1 - x 4) + x 3) -
      p.R1 * x 4) / p.L1 ∧
    rhs 5 = p.kiV * (vRef 1 - p.R * x 4) := by
  by_cases hL1 : p.L1 = 0
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_six, Fin.sum_univ_four, hL1] <;>
      ring
  · refine ⟨by simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_six, Fin.sum_univ_four]; ring,
      ?_,
      by simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_six, Fin.sum_univ_four]; ring,
      by simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_six, Fin.sum_univ_four]; ring,
      ?_,
      by simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_six, Fin.sum_univ_four]; ring⟩
    · have h1 : (faultFreeMatA p *ᵥ x + faultFreeMatB p *ᵥ twoAxisInput vRef du) 1 =
          p.vDC / (2 * p.L1) * x 0 -
            (p.kpI * p.vDC / (2 * p.L1) + p.R1 / p.L1 +
              p.kpI * p.kpV * p.vDC * p.R / (2 * p.L1)) * x 1 +
            p.kpI * p.vDC / (2 * p.L1) * x 2 +
            p.kpI * p.kpV * p.vDC / (2 * p.L1) * vRef 0 +
            p.kpI * p.vDC / (2 * p.L1) * du 0 := by
        simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_six, Fin.sum_univ_four]; ring
      change (faultFreeMatA p *ᵥ x + faultFreeMatB p *ᵥ twoAxisInput vRef du) 1 = _
      rw [h1]; field_simp; ring
    · have h4 : (faultFreeMatA p *ᵥ x + faultFreeMatB p *ᵥ twoAxisInput vRef du) 4 =
          p.vDC / (2 * p.L1) * x 3 -
            (p.kpI * p.vDC / (2 * p.L1) + p.R1 / p.L1 +
              p.kpI * p.kpV * p.vDC * p.R / (2 * p.L1)) * x 4 +
            p.kpI * p.vDC / (2 * p.L1) * x 5 +
            p.kpI * p.kpV * p.vDC / (2 * p.L1) * vRef 1 +
            p.kpI * p.vDC / (2 * p.L1) * du 1 := by
        simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_six, Fin.sum_univ_four]; ring
      change (faultFreeMatA p *ᵥ x + faultFreeMatB p *ᵥ twoAxisInput vRef du) 4 = _
      rw [h4]; field_simp; ring

/-- Equivalence between the physical two-axis cascaded PI + resistive-load ODE
(`IsFaultFreeCascadedODE`) and $\dot{x}(t) = A_h^{dq} x(t) + B_h^{dq} u$ whenever $L_1 \neq 0$. -/
theorem isFaultFreeCascadedODE_iff_stateSpace {p : InverterCircuit} (hL1 : p.L1 ≠ 0)
    (vRef du : Fin 2 → ℝ) (x : ℝ → Fin 6 → ℝ) (t : ℝ) :
    IsFaultFreeCascadedODE p vRef du x t ↔
      ∀ j : Fin 6, HasDerivAt (fun s ↦ x s j)
        ((faultFreeMatA p *ᵥ x t + faultFreeMatB p *ᵥ twoAxisInput vRef du) j) t := by
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩ := faultFree_rhs_eq p vRef du (x t)
  constructor
  · rintro ⟨h0, ⟨dId, hdId, eqId⟩, h2, h3, ⟨dIq, hdIq, eqIq⟩, h5⟩ j
    fin_cases j
    · simpa [hr0] using h0
    · have hdId' : dId = (faultFreeMatA p *ᵥ x t + faultFreeMatB p *ᵥ twoAxisInput vRef du) 1 := by
        rw [hr1, eq_div_iff hL1]; linarith
      simpa [hdId'] using hdId
    · simpa [hr2] using h2
    · simpa [hr3] using h3
    · have hdIq' : dIq = (faultFreeMatA p *ᵥ x t + faultFreeMatB p *ᵥ twoAxisInput vRef du) 4 := by
        rw [hr4, eq_div_iff hL1]; linarith
      simpa [hdIq'] using hdIq
    · simpa [hr5] using h5
  · intro hall
    refine ⟨by simpa [hr0] using hall 0, ⟨_, hall 1, by rw [hr1]; exact mul_div_cancel₀ _ hL1⟩,
      by simpa [hr2] using hall 2, by simpa [hr3] using hall 3,
      ⟨_, hall 4, by rw [hr4]; exact mul_div_cancel₀ _ hL1⟩, by simpa [hr5] using hall 5⟩

/-- Bridge from continuous-time outer-voltage and inner-current PI controllers (`piIntegral` /
`piController`) to `IsFaultFreeCascadedODE`: given a differentiable $dq$ current trajectory `iI`
with derivative `dI`, outer integrator state `z3` driven by
$e_2^j(t) = V_{\mathrm{PCC}}^{\mathrm{ref}, j} - R I_i^j(t)$, inner integrator state `z1` driven by
$e_1^j(t) = k_p^V e_2^j(t) + z_3^j(t) + \Delta u^j - I_i^j(t)$, and duty cycle
$u_I^j(t) = k_p^I e_1^j(t) + z_1^j(t)$, the inductor dynamics yield `IsFaultFreeCascadedODE`. -/
theorem isFaultFreeCascadedODE_of_piControllers (p : InverterCircuit) (vRef du : Fin 2 → ℝ)
    {iI dI : ℝ → Fin 2 → ℝ}
    (hiCont : ∀ j : Fin 2, Continuous (fun s ↦ iI s j))
    (hdI : ∀ t : ℝ, ∀ j : Fin 2, HasDerivAt (fun s ↦ iI s j) (dI t j) t)
    (z10 z30 : Fin 2 → ℝ) :
    let e2 : Fin 2 → ℝ → ℝ := fun j s ↦ vRef j - p.R * iI s j
    let z3 : Fin 2 → ℝ → ℝ := fun j t ↦ piIntegral p.kiV (e2 j) (z30 j) t
    let e1 : Fin 2 → ℝ → ℝ := fun j s ↦ p.kpV * e2 j s + z3 j s + du j - iI s j
    let z1 : Fin 2 → ℝ → ℝ := fun j t ↦ piIntegral p.kiI (e1 j) (z10 j) t
    let uI : Fin 2 → ℝ → ℝ := fun j t ↦ p.kpI * e1 j t + z1 j t
    (∀ t : ℝ, ∀ j : Fin 2,
      p.L1 * dI t j = (1 / 2 : ℝ) * p.vDC * uI j t - p.R1 * iI t j) →
    ∀ t : ℝ, IsFaultFreeCascadedODE p vRef du
      (fun s ↦ ![z1 0 s, iI s 0, z3 0 s, z1 1 s, iI s 1, z3 1 s]) t := by
  intro e2 z3 e1 z1 uI hL t
  have he2 : ∀ j : Fin 2, Continuous (e2 j) := fun j ↦
    continuous_const.sub (continuous_const.mul (hiCont j))
  have hz3 : ∀ j : Fin 2, ∀ s : ℝ, HasDerivAt (z3 j) (p.kiV * e2 j s) s := fun j s ↦
    hasDerivAt_piIntegral' (he2 j) (z30 j) s
  have hz3Cont : ∀ j : Fin 2, Continuous (z3 j) := fun j ↦
    continuous_iff_continuousAt.mpr fun s ↦ (hz3 j s).continuousAt
  have he1 : ∀ j : Fin 2, Continuous (e1 j) := fun j ↦
    (((continuous_const.mul (he2 j)).add (hz3Cont j)).add continuous_const).sub (hiCont j)
  have hz1 : ∀ j : Fin 2, ∀ s : ℝ, HasDerivAt (z1 j) (p.kiI * e1 j s) s := fun j s ↦
    hasDerivAt_piIntegral' (he1 j) (z10 j) s
  refine ⟨hz1 0 t, ⟨dI t 0, hdI t 0, hL t 0⟩, hz3 0 t,
    hz1 1 t, ⟨dI t 1, hdI t 1, hL t 1⟩, hz3 1 t⟩

/-- Physical two-axis faulty-mode inner-current PI ODE at time $t$ for state trajectory
$x(t) = [z_1^d, I_i^d, z_1^q, I_i^q]^\top$ under FCL saturation reference $\zeta_U + \Delta u$. -/
def IsFaultyFCLODE (p : InverterCircuit) (zetaU du : Fin 2 → ℝ)
    (x : ℝ → Fin 4 → ℝ) (t : ℝ) : Prop :=
  let e1d := zetaU 0 + du 0 - x t 1
  let e1q := zetaU 1 + du 1 - x t 3
  let uId := p.kpI * e1d + x t 0
  let uIq := p.kpI * e1q + x t 2
  HasDerivAt (fun s ↦ x s 0) (p.kiI * e1d) t ∧
  (∃ dId : ℝ, HasDerivAt (fun s ↦ x s 1) dId t ∧
    p.L1 * dId = (1 / 2 : ℝ) * p.vDC * uId - p.R1 * x t 1) ∧
  HasDerivAt (fun s ↦ x s 2) (p.kiI * e1q) t ∧
  (∃ dIq : ℝ, HasDerivAt (fun s ↦ x s 3) dIq t ∧
    p.L1 * dIq = (1 / 2 : ℝ) * p.vDC * uIq - p.R1 * x t 3)

lemma isFaultyFCLODE_def (p : InverterCircuit) (zetaU du : Fin 2 → ℝ)
    (x : ℝ → Fin 4 → ℝ) (t : ℝ) :
    IsFaultyFCLODE p zetaU du x t =
      (let e1d := zetaU 0 + du 0 - x t 1; let e1q := zetaU 1 + du 1 - x t 3
       let uId := p.kpI * e1d + x t 0; let uIq := p.kpI * e1q + x t 2
       HasDerivAt (fun s ↦ x s 0) (p.kiI * e1d) t ∧
       (∃ dId : ℝ, HasDerivAt (fun s ↦ x s 1) dId t ∧
         p.L1 * dId = (1 / 2 : ℝ) * p.vDC * uId - p.R1 * x t 1) ∧
       HasDerivAt (fun s ↦ x s 2) (p.kiI * e1q) t ∧
       (∃ dIq : ℝ, HasDerivAt (fun s ↦ x s 3) dIq t ∧
         p.L1 * dIq = (1 / 2 : ℝ) * p.vDC * uIq - p.R1 * x t 3)) := by rfl

/-- Componentwise expansion of $A_f^{dq} x + B_f^{dq} [\zeta_U^d, \Delta u^d, \zeta_U^q,
\Delta u^q]^\top$. -/
lemma faulty_rhs_eq (p : InverterCircuit)
    (zetaU du : Fin 2 → ℝ) (x : Fin 4 → ℝ) :
    let rhs := faultyMatA p *ᵥ x + faultyMatB p *ᵥ twoAxisInput zetaU du
    rhs 0 = p.kiI * (zetaU 0 + du 0 - x 1) ∧
    rhs 1 = ((1 / 2 : ℝ) * p.vDC * (p.kpI * (zetaU 0 + du 0 - x 1) + x 0) - p.R1 * x 1) / p.L1 ∧
    rhs 2 = p.kiI * (zetaU 1 + du 1 - x 3) ∧
    rhs 3 = ((1 / 2 : ℝ) * p.vDC * (p.kpI * (zetaU 1 + du 1 - x 3) + x 2) - p.R1 * x 3) / p.L1 := by
  by_cases hL1 : p.L1 = 0
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four, hL1] <;> ring
  · refine ⟨by simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four]; ring,
      ?_,
      by simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four]; ring,
      ?_⟩
    · have h1 : (faultyMatA p *ᵥ x + faultyMatB p *ᵥ twoAxisInput zetaU du) 1 =
          p.vDC / (2 * p.L1) * x 0 - (p.kpI * p.vDC / (2 * p.L1) + p.R1 / p.L1) * x 1 +
            p.kpI * p.vDC / (2 * p.L1) * zetaU 0 + p.kpI * p.vDC / (2 * p.L1) * du 0 := by
        simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four]; ring
      change (faultyMatA p *ᵥ x + faultyMatB p *ᵥ twoAxisInput zetaU du) 1 = _
      rw [h1]; field_simp; ring
    · have h3 : (faultyMatA p *ᵥ x + faultyMatB p *ᵥ twoAxisInput zetaU du) 3 =
          p.vDC / (2 * p.L1) * x 2 - (p.kpI * p.vDC / (2 * p.L1) + p.R1 / p.L1) * x 3 +
            p.kpI * p.vDC / (2 * p.L1) * zetaU 1 + p.kpI * p.vDC / (2 * p.L1) * du 1 := by
        simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four]; ring
      change (faultyMatA p *ᵥ x + faultyMatB p *ᵥ twoAxisInput zetaU du) 3 = _
      rw [h3]; field_simp; ring

/-- Equivalence between the physical faulty-mode FCL-saturated inner-current PI ODE
(`IsFaultyFCLODE`) and $\dot{x}(t) = A_f^{dq} x(t) + B_f^{dq} u$ whenever $L_1 \neq 0$. -/
theorem isFaultyFCLODE_iff_stateSpace {p : InverterCircuit} (hL1 : p.L1 ≠ 0)
    (zetaU du : Fin 2 → ℝ) (x : ℝ → Fin 4 → ℝ) (t : ℝ) :
    IsFaultyFCLODE p zetaU du x t ↔
      ∀ j : Fin 4, HasDerivAt (fun s ↦ x s j)
        ((faultyMatA p *ᵥ x t + faultyMatB p *ᵥ twoAxisInput zetaU du) j) t := by
  obtain ⟨hr0, hr1, hr2, hr3⟩ := faulty_rhs_eq p zetaU du (x t)
  constructor
  · rintro ⟨h0, ⟨dId, hdId, eqId⟩, h2, ⟨dIq, hdIq, eqIq⟩⟩ j
    fin_cases j
    · simpa [hr0] using h0
    · have hdId' : dId = (faultyMatA p *ᵥ x t + faultyMatB p *ᵥ twoAxisInput zetaU du) 1 := by
        rw [hr1, eq_div_iff hL1]; linarith
      simpa [hdId'] using hdId
    · simpa [hr2] using h2
    · have hdIq' : dIq = (faultyMatA p *ᵥ x t + faultyMatB p *ᵥ twoAxisInput zetaU du) 3 := by
        rw [hr3, eq_div_iff hL1]; linarith
      simpa [hdIq'] using hdIq
  · intro hall
    refine ⟨by simpa [hr0] using hall 0, ⟨_, hall 1, by rw [hr1]; exact mul_div_cancel₀ _ hL1⟩,
      by simpa [hr2] using hall 2, ⟨_, hall 3, by rw [hr3]; exact mul_div_cancel₀ _ hL1⟩⟩

/-- Bridge from continuous-time FCL-saturated inner-current PI controllers (`piIntegral` /
`piController`) to `IsFaultyFCLODE`: given a differentiable $dq$ current trajectory `iI` with
derivative `dI`, inner integrator state `z1` driven by
$e_1^j(t) = \zeta_U^j + \Delta u^j - I_i^j(t)$, and duty cycle
$u_I^j(t) = k_p^I e_1^j(t) + z_1^j(t)$, the inductor dynamics yield `IsFaultyFCLODE`. -/
theorem isFaultyFCLODE_of_piControllers (p : InverterCircuit) (zetaU du : Fin 2 → ℝ)
    {iI dI : ℝ → Fin 2 → ℝ}
    (hiCont : ∀ j : Fin 2, Continuous (fun s ↦ iI s j))
    (hdI : ∀ t : ℝ, ∀ j : Fin 2, HasDerivAt (fun s ↦ iI s j) (dI t j) t)
    (z10 : Fin 2 → ℝ) :
    let e1 : Fin 2 → ℝ → ℝ := fun j s ↦ zetaU j + du j - iI s j
    let z1 : Fin 2 → ℝ → ℝ := fun j t ↦ piIntegral p.kiI (e1 j) (z10 j) t
    let uI : Fin 2 → ℝ → ℝ := fun j t ↦ p.kpI * e1 j t + z1 j t
    (∀ t : ℝ, ∀ j : Fin 2,
      p.L1 * dI t j = (1 / 2 : ℝ) * p.vDC * uI j t - p.R1 * iI t j) →
    ∀ t : ℝ, IsFaultyFCLODE p zetaU du
      (fun s ↦ ![z1 0 s, iI s 0, z1 1 s, iI s 1]) t := by
  intro e1 z1 uI hL t
  have he1 : ∀ j : Fin 2, Continuous (e1 j) := fun j ↦
    (continuous_const.add continuous_const).sub (hiCont j)
  have hz1 : ∀ j : Fin 2, ∀ s : ℝ, HasDerivAt (z1 j) (p.kiI * e1 j s) s := fun j s ↦
    hasDerivAt_piIntegral' (he1 j) (z10 j) s
  refine ⟨hz1 0 t, ⟨dI t 0, hdI t 0, hL t 0⟩, hz1 1 t, ⟨dI t 1, hdI t 1, hL t 1⟩⟩

/-! ### 3. Invertibility, Unique Equilibria, and Steady-State Perturbation Attenuation -/

/-- Exact determinant of the single-axis fault-free state matrix:
$\det(A_h) = -k_i^V R \frac{V_{\mathrm{DC}}}{2 L_1} k_i^I$. -/
theorem det_faultFreeChannelA (p : InverterCircuit) :
    (faultFreeChannelA p).det = -p.kiV * p.R * (p.vDC / (2 * p.L1)) * p.kiI := by
  rw [faultFreeChannelA_def p, Matrix.det_fin_three]; simp; ring

/-- Exact determinant of the single-axis faulty state matrix:
$\det(A_f) = \frac{V_{\mathrm{DC}}}{2 L_1} k_i^I$. -/
theorem det_faultyChannelA (p : InverterCircuit) :
    (faultyChannelA p).det = (p.vDC / (2 * p.L1)) * p.kiI := by
  rw [faultyChannelA_def p, Matrix.det_fin_two]; simp; ring

/-- Exact determinant of the two-axis fault-free state matrix: $\det(A_h^{dq}) = \det(A_h)^2$. -/
theorem det_faultFreeMatA (p : InverterCircuit) :
    (faultFreeMatA p).det = (faultFreeChannelA p).det ^ 2 := by
  rw [faultFreeMatA_eq_kronecker p, Matrix.det_reindex_self, Matrix.det_kronecker]; simp

/-- Exact determinant of the two-axis faulty state matrix: $\det(A_f^{dq}) = \det(A_f)^2$. -/
theorem det_faultyMatA (p : InverterCircuit) :
    (faultyMatA p).det = (faultyChannelA p).det ^ 2 := by
  rw [faultyMatA_eq_kronecker p, Matrix.det_reindex_self, Matrix.det_kronecker]; simp

/-- Every physical inverter circuit (`p.IsPhysical`) has an invertible single-axis fault-free
matrix `faultFreeChannelA p`. -/
theorem isUnit_faultFreeChannelA {p : InverterCircuit} (hp : p.IsPhysical) :
    IsUnit (faultFreeChannelA p) := by
  obtain ⟨_, hkiV, _, hkiI, hvDC, _, hL1, hR⟩ := hp
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_faultFreeChannelA]
  have hpos : 0 < p.kiV * p.R * (p.vDC / (2 * p.L1)) * p.kiI := by positivity
  linarith

/-- Every physical inverter circuit (`p.IsPhysical`) has an invertible single-axis faulty matrix
`faultyChannelA p`. -/
theorem isUnit_faultyChannelA {p : InverterCircuit} (hp : p.IsPhysical) :
    IsUnit (faultyChannelA p) := by
  obtain ⟨_, _, _, hkiI, hvDC, _, hL1, _⟩ := hp
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_faultyChannelA]
  have hpos : 0 < (p.vDC / (2 * p.L1)) * p.kiI := by positivity
  linarith

/-- Every physical inverter circuit (`p.IsPhysical`) has an invertible two-axis fault-free matrix
`faultFreeMatA p`. -/
theorem isUnit_faultFreeMatA {p : InverterCircuit} (hp : p.IsPhysical) :
    IsUnit (faultFreeMatA p) := by
  have hu := isUnit_faultFreeChannelA hp
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hu ⊢
  rw [det_faultFreeMatA]; exact pow_ne_zero 2 hu

/-- Every physical inverter circuit (`p.IsPhysical`) has an invertible two-axis faulty matrix
`faultyMatA p`. -/
theorem isUnit_faultyMatA {p : InverterCircuit} (hp : p.IsPhysical) :
    IsUnit (faultyMatA p) := by
  have hu := isUnit_faultyChannelA hp
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hu ⊢
  rw [det_faultyMatA]; exact pow_ne_zero 2 hu

/-- Explicit steady-state equilibrium state $x_h^\star \in \mathbb{R}^6$ of the fault-free cascaded
PI system for constant reference $V_{\mathrm{PCC}}^{\mathrm{ref}}$ and constant perturbation
$\Delta u$. -/
noncomputable def faultFreeEquilibrium (p : InverterCircuit) (vRef du : Fin 2 → ℝ) : Fin 6 → ℝ :=
  ![2 * p.R1 * vRef 0 / (p.vDC * p.R), vRef 0 / p.R, vRef 0 / p.R - du 0,
    2 * p.R1 * vRef 1 / (p.vDC * p.R), vRef 1 / p.R, vRef 1 / p.R - du 1]

lemma faultFreeEquilibrium_def (p : InverterCircuit) (vRef du : Fin 2 → ℝ) :
    faultFreeEquilibrium p vRef du =
      ![2 * p.R1 * vRef 0 / (p.vDC * p.R), vRef 0 / p.R, vRef 0 / p.R - du 0,
        2 * p.R1 * vRef 1 / (p.vDC * p.R), vRef 1 / p.R, vRef 1 / p.R - du 1] := by rfl

/-- Under `p.IsPhysical`, `faultFreeEquilibrium p vRef du` is an exact equilibrium of the
fault-free state-space dynamics. -/
theorem faultFreeEquilibrium_spec {p : InverterCircuit} (hp : p.IsPhysical)
    (vRef du : Fin 2 → ℝ) :
    faultFreeMatA p *ᵥ faultFreeEquilibrium p vRef du +
      faultFreeMatB p *ᵥ twoAxisInput vRef du = 0 := by
  obtain ⟨_, _, _, _, hvDC, _, hL1, hR⟩ := hp
  have hvDC' : p.vDC ≠ 0 := hvDC.ne'
  have hL1' : p.L1 ≠ 0 := hL1.ne'
  have hR' : p.R ≠ 0 := hR.ne'
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩ :=
    faultFree_rhs_eq p vRef du (faultFreeEquilibrium p vRef du)
  ext j; fin_cases j
  · simpa [faultFreeEquilibrium_def, mul_div_cancel₀ _ hR'] using hr0
  · change (faultFreeMatA p *ᵥ faultFreeEquilibrium p vRef du +
        faultFreeMatB p *ᵥ twoAxisInput vRef du) 1 = 0
    rw [hr1]; simp only [faultFreeEquilibrium_def, Fin.isValue, Matrix.cons_val]
    field_simp [hvDC', hL1', hR']; ring
  · simpa [faultFreeEquilibrium_def, mul_div_cancel₀ _ hR'] using hr2
  · simpa [faultFreeEquilibrium_def, mul_div_cancel₀ _ hR'] using hr3
  · change (faultFreeMatA p *ᵥ faultFreeEquilibrium p vRef du +
        faultFreeMatB p *ᵥ twoAxisInput vRef du) 4 = 0
    rw [hr4]; simp only [faultFreeEquilibrium_def, Fin.isValue, Matrix.cons_val]
    field_simp [hvDC', hL1', hR']; ring
  · simpa [faultFreeEquilibrium_def, mul_div_cancel₀ _ hR'] using hr5

/-- Uniqueness of the fault-free equilibrium under `p.IsPhysical`: any state $x \in \mathbb{R}^6$
satisfying $A_h^{dq} x + B_h^{dq} u = 0$ equals `faultFreeEquilibrium p vRef du`. -/
theorem faultFree_equilibrium_eq {p : InverterCircuit} (hp : p.IsPhysical)
    {vRef du : Fin 2 → ℝ} {x : Fin 6 → ℝ}
    (hx : faultFreeMatA p *ᵥ x + faultFreeMatB p *ᵥ twoAxisInput vRef du = 0) :
    x = faultFreeEquilibrium p vRef du := by
  have h0 := faultFreeEquilibrium_spec hp vRef du
  have hmul : faultFreeMatA p *ᵥ x = faultFreeMatA p *ᵥ faultFreeEquilibrium p vRef du := by
    ext j; have hj1 := congr_fun hx j; have hj2 := congr_fun h0 j
    simp only [Pi.add_apply, Pi.zero_apply] at hj1 hj2; linarith
  exact (Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_faultFreeMatA hp)) hmul

/-- Existence and uniqueness of the fault-free steady-state equilibrium under `p.IsPhysical`. -/
theorem existsUnique_faultFree_equilibrium {p : InverterCircuit} (hp : p.IsPhysical)
    (vRef du : Fin 2 → ℝ) :
    ∃! x : Fin 6 → ℝ,
      faultFreeMatA p *ᵥ x + faultFreeMatB p *ᵥ twoAxisInput vRef du = 0 :=
  ⟨faultFreeEquilibrium p vRef du, faultFreeEquilibrium_spec hp vRef du,
    fun _ hx ↦ faultFree_equilibrium_eq hp hx⟩

/-- At any fault-free equilibrium under `p.IsPhysical`, the steady-state inverter current equals
$V_{\mathrm{PCC}}^{\mathrm{ref}} / R$, completely independent of $\Delta u$. -/
theorem faultFree_equilibrium_current {p : InverterCircuit} (hp : p.IsPhysical)
    {vRef du : Fin 2 → ℝ} {x : Fin 6 → ℝ}
    (hx : faultFreeMatA p *ᵥ x + faultFreeMatB p *ᵥ twoAxisInput vRef du = 0) :
    faultFreeMatC *ᵥ x = fun i ↦ vRef i / p.R := by
  rw [faultFree_equilibrium_eq hp hx, faultFreeMatC_mulVec, faultFreeEquilibrium_def]
  ext i; fin_cases i <;> rfl

/-- Section IV-B Fault-Free Complete Steady-State Perturbation Attenuation: under `p.IsPhysical`,
every equilibrium of $A_h^{dq} x + B_h^{dq} u = 0$ satisfies $V_{\mathrm{PCC}} = R (C_h x) =
V_{\mathrm{PCC}}^{\mathrm{ref}}$. -/
theorem faultFree_equilibrium_pccVoltage {p : InverterCircuit} (hp : p.IsPhysical)
    {vRef du : Fin 2 → ℝ} {x : Fin 6 → ℝ}
    (hx : faultFreeMatA p *ᵥ x + faultFreeMatB p *ᵥ twoAxisInput vRef du = 0) :
    p.R • (faultFreeMatC *ᵥ x) = vRef := by
  have hR : p.R ≠ 0 := hp.2.2.2.2.2.2.2.ne'
  rw [faultFree_equilibrium_current hp hx]
  ext i; simp [Pi.smul_apply, mul_div_cancel₀ _ hR]

/-- Explicit steady-state equilibrium state $x_f^\star \in \mathbb{R}^4$ of the faulty FCL-saturated
system for constant FCL limit $\zeta_U$ and constant perturbation $\Delta u$. -/
noncomputable def faultyEquilibrium (p : InverterCircuit) (zetaU du : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![2 * p.R1 * (zetaU 0 + du 0) / p.vDC, zetaU 0 + du 0,
    2 * p.R1 * (zetaU 1 + du 1) / p.vDC, zetaU 1 + du 1]

lemma faultyEquilibrium_def (p : InverterCircuit) (zetaU du : Fin 2 → ℝ) :
    faultyEquilibrium p zetaU du =
      ![2 * p.R1 * (zetaU 0 + du 0) / p.vDC, zetaU 0 + du 0,
        2 * p.R1 * (zetaU 1 + du 1) / p.vDC, zetaU 1 + du 1] := by rfl

/-- Under `p.IsPhysical`, `faultyEquilibrium p zetaU du` is an exact equilibrium of the faulty
state-space dynamics. -/
theorem faultyEquilibrium_spec {p : InverterCircuit} (hp : p.IsPhysical)
    (zetaU du : Fin 2 → ℝ) :
    faultyMatA p *ᵥ faultyEquilibrium p zetaU du +
      faultyMatB p *ᵥ twoAxisInput zetaU du = 0 := by
  obtain ⟨_, _, _, _, hvDC, _, hL1, _⟩ := hp
  have hvDC' : p.vDC ≠ 0 := hvDC.ne'
  have hL1' : p.L1 ≠ 0 := hL1.ne'
  obtain ⟨hr0, hr1, hr2, hr3⟩ :=
    faulty_rhs_eq p zetaU du (faultyEquilibrium p zetaU du)
  ext j; fin_cases j
  · simpa [faultyEquilibrium_def] using hr0
  · change (faultyMatA p *ᵥ faultyEquilibrium p zetaU du +
        faultyMatB p *ᵥ twoAxisInput zetaU du) 1 = 0
    rw [hr1]; simp only [faultyEquilibrium_def, Fin.isValue, Matrix.cons_val]
    field_simp [hvDC', hL1']; ring
  · simpa [faultyEquilibrium_def] using hr2
  · change (faultyMatA p *ᵥ faultyEquilibrium p zetaU du +
        faultyMatB p *ᵥ twoAxisInput zetaU du) 3 = 0
    rw [hr3]; simp only [faultyEquilibrium_def, Fin.isValue, Matrix.cons_val]
    field_simp [hvDC', hL1']; ring

/-- Uniqueness of the faulty equilibrium under `p.IsPhysical`: any state $x \in \mathbb{R}^4$
satisfying $A_f^{dq} x + B_f^{dq} u = 0$ equals `faultyEquilibrium p zetaU du`. -/
theorem faulty_equilibrium_eq {p : InverterCircuit} (hp : p.IsPhysical)
    {zetaU du : Fin 2 → ℝ} {x : Fin 4 → ℝ}
    (hx : faultyMatA p *ᵥ x + faultyMatB p *ᵥ twoAxisInput zetaU du = 0) :
    x = faultyEquilibrium p zetaU du := by
  have h0 := faultyEquilibrium_spec hp zetaU du
  have hmul : faultyMatA p *ᵥ x = faultyMatA p *ᵥ faultyEquilibrium p zetaU du := by
    ext j; have hj1 := congr_fun hx j; have hj2 := congr_fun h0 j
    simp only [Pi.add_apply, Pi.zero_apply] at hj1 hj2; linarith
  exact (Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_faultyMatA hp)) hmul

/-- Existence and uniqueness of the faulty steady-state equilibrium under `p.IsPhysical`. -/
theorem existsUnique_faulty_equilibrium {p : InverterCircuit} (hp : p.IsPhysical)
    (zetaU du : Fin 2 → ℝ) :
    ∃! x : Fin 4 → ℝ,
      faultyMatA p *ᵥ x + faultyMatB p *ᵥ twoAxisInput zetaU du = 0 :=
  ⟨faultyEquilibrium p zetaU du, faultyEquilibrium_spec hp zetaU du,
    fun _ hx ↦ faulty_equilibrium_eq hp hx⟩

/-- Section IV-B Faulty Unattenuated Steady-State Pass-Through (Current): under `p.IsPhysical`,
at the unique faulty equilibrium $A_f^{dq} x + B_f^{dq} u = 0$, the output current satisfies
$C_f x = \zeta_U + \Delta u$, passing $\Delta u$ through with unit gain. -/
theorem faulty_equilibrium_current {p : InverterCircuit} (hp : p.IsPhysical)
    {zetaU du : Fin 2 → ℝ} {x : Fin 4 → ℝ}
    (hx : faultyMatA p *ᵥ x + faultyMatB p *ᵥ twoAxisInput zetaU du = 0) :
    faultyMatC *ᵥ x = zetaU + du := by
  rw [faulty_equilibrium_eq hp hx, faultyMatC_mulVec, faultyEquilibrium_def]
  ext i; fin_cases i <;> rfl

/-- Section IV-B Faulty Unattenuated Steady-State Pass-Through (Voltage): under `p.IsPhysical`,
for any load impedance $Z$, $Z (C_f x) = Z \zeta_U + Z \Delta u$ shifts linearly with $\Delta u$. -/
theorem faulty_equilibrium_pccVoltage {p : InverterCircuit} (hp : p.IsPhysical)
    (Z : ℝ) {zetaU du : Fin 2 → ℝ} {x : Fin 4 → ℝ}
    (hx : faultyMatA p *ᵥ x + faultyMatB p *ᵥ twoAxisInput zetaU du = 0) :
    Z • (faultyMatC *ᵥ x) = Z • zetaU + Z • du := by
  rw [faulty_equilibrium_current hp hx, smul_add]

/-- Non-vacuity witness for `IsFaultFreeCascadedODE` and `isFaultFreeCascadedODE_iff_stateSpace`:
on `paperInverterCircuit` with non-zero reference `vRef = ![1, 0]` and perturbation `du = 0`,
the constant equilibrium trajectory `fun _ ↦ faultFreeEquilibrium paperInverterCircuit ![1, 0] 0`
satisfies `IsFaultFreeCascadedODE` at every time $t \in \mathbb{R}$. -/
theorem exists_isFaultFreeCascadedODE :
    ∃ x : ℝ → Fin 6 → ℝ, x 0 1 ≠ 0 ∧
      ∀ t : ℝ, IsFaultFreeCascadedODE paperInverterCircuit ![1, 0] 0 x t := by
  have hp := isPhysical_paperInverterCircuit
  refine ⟨fun _ ↦ faultFreeEquilibrium paperInverterCircuit ![1, 0] 0, ?_, fun t ↦ ?_⟩
  · simp [faultFreeEquilibrium_def]
  · rw [isFaultFreeCascadedODE_iff_stateSpace hp.2.2.2.2.2.2.1.ne']
    intro j
    rw [faultFreeEquilibrium_spec hp ![1, 0] 0, Pi.zero_apply]
    exact hasDerivAt_const t _

/-- Non-vacuity witness for `IsFaultyFCLODE` and `isFaultyFCLODE_iff_stateSpace`: on
`paperInverterCircuit` with FCL limit `zetaU = ![1, 0]` and perturbation `du = ![1 / 2, 0]`,
the constant equilibrium trajectory
`fun _ ↦ faultyEquilibrium paperInverterCircuit ![1, 0] ![1 / 2, 0]` satisfies
`IsFaultyFCLODE` at every time $t \in \mathbb{R}$. -/
theorem exists_isFaultyFCLODE :
    ∃ x : ℝ → Fin 4 → ℝ, x 0 1 ≠ 0 ∧
      ∀ t : ℝ, IsFaultyFCLODE paperInverterCircuit ![1, 0] ![1 / 2, 0] x t := by
  have hp := isPhysical_paperInverterCircuit
  refine ⟨fun _ ↦ faultyEquilibrium paperInverterCircuit ![1, 0] ![1 / 2, 0], ?_, fun t ↦ ?_⟩
  · simp [faultyEquilibrium_def]; norm_num
  · rw [isFaultyFCLODE_iff_stateSpace hp.2.2.2.2.2.2.1.ne']
    intro j
    rw [faultyEquilibrium_spec hp ![1, 0] ![1 / 2, 0], Pi.zero_apply]
    exact hasDerivAt_const t _

/-! ### 4. Forward-Euler Discretization Helpers -/

/-- Forward-Euler discrete-time state transition matrix $A_d = I + T_s A_c$ for sampling period
$T_s \in \mathbb{R}$. -/
def eulerDiscA {n : Type*} [DecidableEq n] (Ts : ℝ) (Ac : Matrix n n ℝ) :
    Matrix n n ℝ := 1 + Ts • Ac

lemma eulerDiscA_def {n : Type*} [DecidableEq n] (Ts : ℝ) (Ac : Matrix n n ℝ) :
    eulerDiscA Ts Ac = 1 + Ts • Ac := by rfl

@[simp, grind =]
lemma eulerDiscA_apply {n : Type*} [DecidableEq n] (Ts : ℝ) (Ac : Matrix n n ℝ) (i j : n) :
    eulerDiscA Ts Ac i j = (1 : Matrix n n ℝ) i j + Ts * Ac i j := by rfl

/-- Forward-Euler discrete-time input matrix $B_d = T_s B_c$ for sampling period
$T_s \in \mathbb{R}$. -/
def eulerDiscB {n m : Type*} (Ts : ℝ) (Bc : Matrix n m ℝ) : Matrix n m ℝ := Ts • Bc

lemma eulerDiscB_def {n m : Type*} (Ts : ℝ) (Bc : Matrix n m ℝ) :
    eulerDiscB Ts Bc = Ts • Bc := by rfl

@[simp, grind =]
lemma eulerDiscB_apply {n m : Type*} (Ts : ℝ) (Bc : Matrix n m ℝ) (i : n) (j : m) :
    eulerDiscB Ts Bc i j = Ts * Bc i j := by rfl

attribute [nolint defsWithUnderscore]
  faultFreeChannelA faultFreeChannelB faultFreeChannelAPaper faultFreeChannelBPaper
  faultyChannelA faultyChannelB faultFreeMatA faultFreeMatB faultFreeMatAPaper
  faultFreeMatBPaper faultFreeMatC faultyMatA faultyMatB faultyMatC twoAxisInput
  IsFaultFreeCascadedODE IsFaultyFCLODE faultFreeEquilibrium faultyEquilibrium
  eulerDiscA eulerDiscB

end Papers.arxiv_2209_06760
