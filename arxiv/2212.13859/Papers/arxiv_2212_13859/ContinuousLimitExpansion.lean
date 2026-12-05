module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Jolly, Giuseppe Di Molfetta,
   "Twisted quantum walks, generalised Dirac equation and Fermion doubling", arXiv:2212.13859,
   https://arxiv.org/abs/2212.13859, DOI: https://doi.org/10.1140/epjd/s10053-023-00659-9.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2212_13859.HomogeneousYY
public import Papers.arxiv_2212_13859.Model
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-Order Continuous-Limit Expansion and Case 1 Classification

Formalization of Annex Subsection 5.1 setup and Subsections 5.2.1–5.2.2 (`main.tex:472-511,
555-769`) of Nicolas Jolly and Giuseppe Di Molfetta, *Twisted quantum walks, generalised Dirac
equation and Fermion doubling* (`arXiv:2212.13859`).

## Main definitions

- `Papers.arxiv_2212_13859.HomogeneousYParams`: parameter record
  `(δ_α, θ_α^(0), θ_α^(1/2), φ_α, ζ_α; δ_β, θ_β^(0), θ_β^(1/2), φ_β, ζ_β)` (Eq. 494-501).
- `Papers.arxiv_2212_13859.section3Params`: specialization recovering Section 3's homogeneous
  `Y-Y` walk.
- `Papers.arxiv_2212_13859.generalGY`, `generalUYY`: general homogeneous `Y`-twisted walk
  operators `G(s)` and `U_{YY}(s) = G(s)²` with `s = √ε`.
- `Papers.arxiv_2212_13859.HasSecondOrderExpansion`: analytic second-order Taylor expansion
  `F(s) = A₀ + s A₁ + s² A₂ + o(s²)` as `s → 0⁺`.
- `Papers.arxiv_2212_13859.G0`, `G12`, `G1`, `U0`, `U12`, `U1`: exact perturbative expansion
  coefficients (Eq. 479-490, 570-642).

## Main results

- `hasSecondOrderExpansion_generalUYY`, `tendsto_generalUYY_iff`: exact analytic equivalence
  between existence of `lim_{ε → 0⁺} (i / (2ε))(U_{YY}(√ε) - I₂)` and the constraints
  `U0 = 1 ∧ U12 = 0`, identifying the limit Hamiltonian with `(i/2) U1`.
- `det_constraint_of_U0`: `U0 = 1 → ∃ ℓ : ℤ, δ_α + δ_β = ℓ π / 2` (Eq. 660-663).
- `case1_no_free_theta`, `case1_fixed_theta_constraints`, `case1_angle_constraints_iff`,
  `case1_literal_branch1_false`, `case1_hamiltonian_dirac`: full analysis of Case 1
  (`δ = ℓ' π`), proving no free-`θ` or `k²` dispersion term exists, repairing the missing `+ π`
  in Eq. 688 / 742 with a counterexample, and deriving the linear Dirac Hamiltonian (Eq. 766).
-/

public section

namespace Papers.arxiv_2212_13859

open Complex Filter Matrix Topology

/-- Parameters of a general homogeneous `Y`-twisted quantum walk (Annex, Eq. 494-501). -/
@[ext]
structure HomogeneousYParams where
  /-- Global phase `δ_α` of coin `C_α`. -/
  δa : ℝ
  /-- Zeroth-order rotation angle `θ_α^(0)` of coin `C_α`. -/
  θa0 : ℝ
  /-- `√ε`-order rotation angle `θ_α^(1/2)` of coin `C_α`. -/
  θa12 : ℝ
  /-- Right `z`-rotation angle `φ_α` of coin `C_α`. -/
  φa : ℝ
  /-- Left `z`-rotation angle `ζ_α` of coin `C_α`. -/
  ζa : ℝ
  /-- Global phase `δ_β` of coin `C_β`. -/
  δb : ℝ
  /-- Zeroth-order rotation angle `θ_β^(0)` of coin `C_β`. -/
  θb0 : ℝ
  /-- `√ε`-order rotation angle `θ_β^(1/2)` of coin `C_β`. -/
  θb12 : ℝ
  /-- Right `z`-rotation angle `φ_β` of coin `C_β`. -/
  φb : ℝ
  /-- Left `z`-rotation angle `ζ_β` of coin `C_β`. -/
  ζb : ℝ

/-- The Section 3 homogeneous `Y-Y` walk parameters (Eq. 180-187, 244) packaged as a
`HomogeneousYParams` instance. -/
noncomputable def section3Params (α₁ : ℝ) : HomogeneousYParams where
  δa := Real.pi / 2
  θa0 := -Real.pi
  θa12 := -2 * α₁
  φa := Real.pi / 2
  ζa := -3 * Real.pi / 2
  δb := 0
  θb0 := -2 * Real.pi
  θb12 := -2 * α₁
  φb := Real.pi / 2
  ζb := -Real.pi / 2

/-- Field values of `section3Params α₁`. -/
theorem section3Params_fields (α₁ : ℝ) :
    (section3Params α₁).δa = Real.pi / 2 ∧
    (section3Params α₁).θa0 = -Real.pi ∧
    (section3Params α₁).θa12 = -2 * α₁ ∧
    (section3Params α₁).φa = Real.pi / 2 ∧
    (section3Params α₁).ζa = -3 * Real.pi / 2 ∧
    (section3Params α₁).δb = 0 ∧
    (section3Params α₁).θb0 = -2 * Real.pi ∧
    (section3Params α₁).θb12 = -2 * α₁ ∧
    (section3Params α₁).φb = Real.pi / 2 ∧
    (section3Params α₁).ζb = -Real.pi / 2 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `s`-dependent coin operator `C_α(s) = C(δ_α, θ_α^(0) + s θ_α^(1/2), φ_α, ζ_α)`
with `s = √ε`. -/
noncomputable def coinAlphaOf (p : HomogeneousYParams) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  coinOp p.δa (p.θa0 + s * p.θa12) p.φa p.ζa

/-- `s`-dependent coin operator `C_β(s) = C(δ_β, θ_β^(0) + s θ_β^(1/2), φ_β, ζ_β)`
with `s = √ε`. -/
noncomputable def coinBetaOf (p : HomogeneousYParams) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  coinOp p.δb (p.θb0 + s * p.θb12) p.φb p.ζb

/-- One-period homogeneous `Y`-twisted walk operator `G(s) = Tᴴ S_x(k s) T C_β(s) S_x(k s) C_α(s)`
(Annex, Eq. 494-508). -/
noncomputable def generalGY (p : HomogeneousYParams) (θ k s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  twistedWalkG (rotY θ) (coinAlphaOf p s) (coinBetaOf p s) (k * s)

/-- Massless two-step homogeneous `Y`-twisted walk operator `U_{YY}(s) = G(s)²`
(Annex, line 477). -/
noncomputable def generalUYY (p : HomogeneousYParams) (θ k s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (generalGY p θ k s) ^ 2

/-! ### Perturbative expansion coefficients (Annex, Eq. 479-490, 570-642) -/

/-- Zeroth-order coin `C_α^(0)`. -/
noncomputable def Ca0 (p : HomogeneousYParams) : Matrix (Fin 2) (Fin 2) ℂ :=
  coinOp p.δa p.θa0 p.φa p.ζa

/-- Expansion of `Ca0 p`. -/
theorem Ca0_eq (p : HomogeneousYParams) : Ca0 p = coinOp p.δa p.θa0 p.φa p.ζa := by rfl

/-- Zeroth-order coin `C_β^(0)`. -/
noncomputable def Cb0 (p : HomogeneousYParams) : Matrix (Fin 2) (Fin 2) ℂ :=
  coinOp p.δb p.θb0 p.φb p.ζb

/-- Expansion of `Cb0 p`. -/
theorem Cb0_eq (p : HomogeneousYParams) : Cb0 p = coinOp p.δb p.θb0 p.φb p.ζb := by rfl

/-- Auxiliary matrix `J_α = R_z(-2 φ_α) σ_y` (Annex, Eq. 619). -/
noncomputable def JaMat (p : HomogeneousYParams) : Matrix (Fin 2) (Fin 2) ℂ :=
  rotZ (-2 * p.φa) * sigmaY

/-- Auxiliary matrix `J_β = σ_y R_z(-2 ζ_β)` (Annex, Eq. 620). -/
noncomputable def JbMat (p : HomogeneousYParams) : Matrix (Fin 2) (Fin 2) ℂ :=
  sigmaY * rotZ (-2 * p.ζb)

/-- Auxiliary matrix `K = (C_α^(0))ᴴ σ_z C_α^(0)` (Annex, Eq. 618). -/
noncomputable def Kmat (p : HomogeneousYParams) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Ca0 p)ᴴ * sigmaZ * Ca0 p

/-- Expansion of `Kmat p` as `(Ca0 p)ᴴ * sigmaZ * Ca0 p`. -/
theorem Kmat_def_eq (p : HomogeneousYParams) :
    Kmat p = (Ca0 p)ᴴ * sigmaZ * Ca0 p := by rfl

/-- Auxiliary matrix `T_z(θ) = R_y(-θ) σ_z R_y(θ) = cos θ σ_z - sin θ σ_x`. -/
noncomputable def TzMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rotY (-θ) * sigmaZ * rotY θ

/-- Expansion of `TzMat θ`. -/
theorem TzMat_eq (θ : ℝ) : TzMat θ = rotY (-θ) * sigmaZ * rotY θ := by rfl

/-- `√ε`-order coin coefficient `C_α^(1/2) = -(i/2) θ_α^(1/2) C_α^(0) J_α` (Annex, Eq. 574). -/
noncomputable def Ca12 (p : HomogeneousYParams) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-(I * (p.θa12 : ℂ) / 2)) • (Ca0 p * JaMat p)

/-- Expansion of `Ca12 p`. -/
theorem Ca12_eq (p : HomogeneousYParams) :
    Ca12 p = (-(I * (p.θa12 : ℂ) / 2)) • (Ca0 p * JaMat p) := by rfl

/-- `√ε`-order coin coefficient `C_β^(1/2) = -(i/2) θ_β^(1/2) J_β C_β^(0)` (Annex, Eq. 573). -/
noncomputable def Cb12 (p : HomogeneousYParams) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-(I * (p.θb12 : ℂ) / 2)) • (JbMat p * Cb0 p)

/-- Expansion of `Cb12 p`. -/
theorem Cb12_eq (p : HomogeneousYParams) :
    Cb12 p = (-(I * (p.θb12 : ℂ) / 2)) • (JbMat p * Cb0 p) := by rfl

/-- `ε`-order coin coefficient `C_α^(1) = -(θ_α^(1/2))² / 8 • C_α^(0)` (Annex, Eq. 573). -/
noncomputable def Ca1 (p : HomogeneousYParams) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((-(p.θa12 ^ 2 / 8) : ℝ) : ℂ) • Ca0 p

/-- Expansion of `Ca1 p`. -/
theorem Ca1_eq (p : HomogeneousYParams) :
    Ca1 p = ((-(p.θa12 ^ 2 / 8) : ℝ) : ℂ) • Ca0 p := by rfl

/-- `ε`-order coin coefficient `C_β^(1) = -(θ_β^(1/2))² / 8 • C_β^(0)` (Annex, Eq. 573). -/
noncomputable def Cb1 (p : HomogeneousYParams) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((-(p.θb12 ^ 2 / 8) : ℝ) : ℂ) • Cb0 p

/-- Expansion of `Cb1 p`. -/
theorem Cb1_eq (p : HomogeneousYParams) :
    Cb1 p = ((-(p.θb12 ^ 2 / 8) : ℝ) : ℂ) • Cb0 p := by rfl

/-- Zeroth-order walk operator `G^(0) = C_β^(0) C_α^(0)` (Annex, Eq. 582). -/
noncomputable def G0 (p : HomogeneousYParams) : Matrix (Fin 2) (Fin 2) ℂ :=
  Cb0 p * Ca0 p

/-- Expansion of `G0 p`. -/
theorem G0_eq (p : HomogeneousYParams) : G0 p = Cb0 p * Ca0 p := by rfl

/-- Auxiliary matrix `B = G^(0) σ_z T² G^(0)` (Annex, Eq. 617). -/
noncomputable def Bmat (p : HomogeneousYParams) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  G0 p * sigmaZ * (rotY θ) ^ 2 * G0 p

/-- `√ε`-order walk operator `G^(1/2)` (Annex, Eq. 590-591). -/
noncomputable def G12 (p : HomogeneousYParams) (θ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (I * (k : ℂ)) • (TzMat θ * G0 p) + Cb12 p * Ca0 p +
    (I * (k : ℂ)) • (Cb0 p * sigmaZ * Ca0 p) + Cb0 p * Ca12 p

/-- Expansion of `G12 p θ k`. -/
theorem G12_eq (p : HomogeneousYParams) (θ k : ℝ) :
    G12 p θ k = (I * (k : ℂ)) • (TzMat θ * G0 p) + Cb12 p * Ca0 p +
      (I * (k : ℂ)) • (Cb0 p * sigmaZ * Ca0 p) + Cb0 p * Ca12 p := by rfl

/-- `ε`-order walk operator `G^(1)` (Annex, Eq. 601-604). -/
noncomputable def G1 (p : HomogeneousYParams) (θ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((-(k ^ 2 / 2) : ℝ) : ℂ) • G0 p + Cb1 p * Ca0 p +
    ((-(k ^ 2 / 2) : ℝ) : ℂ) • G0 p + Cb0 p * Ca1 p +
    (I * (k : ℂ)) • (TzMat θ * (Cb12 p * Ca0 p)) +
    (-(k ^ 2 : ℝ) : ℂ) • (TzMat θ * (Cb0 p * sigmaZ * Ca0 p)) +
    (I * (k : ℂ)) • (TzMat θ * (Cb0 p * Ca12 p)) +
    (I * (k : ℂ)) • (Cb12 p * sigmaZ * Ca0 p) +
    (I * (k : ℂ)) • (Cb0 p * sigmaZ * Ca12 p) +
    Cb12 p * Ca12 p

/-- Expansion of `G1 p θ k`. -/
theorem G1_eq (p : HomogeneousYParams) (θ k : ℝ) :
    G1 p θ k =
      ((-(k ^ 2 / 2) : ℝ) : ℂ) • G0 p + Cb1 p * Ca0 p +
        ((-(k ^ 2 / 2) : ℝ) : ℂ) • G0 p + Cb0 p * Ca1 p +
        (I * (k : ℂ)) • (TzMat θ * (Cb12 p * Ca0 p)) +
        (-(k ^ 2 : ℝ) : ℂ) • (TzMat θ * (Cb0 p * sigmaZ * Ca0 p)) +
        (I * (k : ℂ)) • (TzMat θ * (Cb0 p * Ca12 p)) +
        (I * (k : ℂ)) • (Cb12 p * sigmaZ * Ca0 p) +
        (I * (k : ℂ)) • (Cb0 p * sigmaZ * Ca12 p) +
        Cb12 p * Ca12 p := by rfl

/-- Zeroth-order two-step operator `U_{YY}^(0) = (G^(0))²` (Annex, Eq. 480). -/
noncomputable def U0 (p : HomogeneousYParams) : Matrix (Fin 2) (Fin 2) ℂ :=
  (G0 p) ^ 2

/-- Expansion of `U0 p`. -/
theorem U0_eq (p : HomogeneousYParams) : U0 p = (G0 p) ^ 2 := by rfl

/-- `√ε`-order two-step operator `U_{YY}^(1/2) = G^(0) G^(1/2) + G^(1/2) G^(0)` (Annex, Eq. 481).
-/
noncomputable def U12 (p : HomogeneousYParams) (θ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  G0 p * G12 p θ k + G12 p θ k * G0 p

/-- Expansion of `U12 p θ k`. -/
theorem U12_eq (p : HomogeneousYParams) (θ k : ℝ) :
    U12 p θ k = G0 p * G12 p θ k + G12 p θ k * G0 p := by rfl

/-- `ε`-order two-step operator `U_{YY}^(1) = G^(0) G^(1) + G^(1) G^(0) + (G^(1/2))²`
(Annex, Eq. 489). -/
noncomputable def U1 (p : HomogeneousYParams) (θ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  G0 p * G1 p θ k + G1 p θ k * G0 p + (G12 p θ k) ^ 2

/-- Expansion of `U1 p θ k`. -/
theorem U1_eq (p : HomogeneousYParams) (θ k : ℝ) :
    U1 p θ k = G0 p * G1 p θ k + G1 p θ k * G0 p + (G12 p θ k) ^ 2 := by rfl

/-! ### Analytic second-order expansion and equivalence with `(C_0)` and `(C_{1/2})` -/

/-- Second-order Taylor expansion `F(s) = A₀ + s A₁ + s² A₂ + o(s²)` as `s → 0⁺`. -/
def HasSecondOrderExpansion (F : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (A0 A1 A2 : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  Tendsto (fun s : ℝ ↦ ((s : ℂ)⁻¹ ^ 2) • (F s - A0 - (s : ℂ) • A1)) (𝓝[>] 0) (𝓝 A2)

private theorem tendsto_ofReal_nhdsWithin_zero :
    Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun s : ℝ ↦ (s : ℂ)) 0 := Complex.continuous_ofReal.continuousAt
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- From `HasSecondOrderExpansion F A0 A1 A2`, the first-order difference quotient converges to
`A1`. -/
theorem HasSecondOrderExpansion.tendsto_first {F : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {A0 A1 A2 : Matrix (Fin 2) (Fin 2) ℂ} (hF : HasSecondOrderExpansion F A0 A1 A2) :
    Tendsto (fun s : ℝ ↦ (s : ℂ)⁻¹ • (F s - A0)) (𝓝[>] 0) (𝓝 A1) := by
  have h1 := (tendsto_ofReal_nhdsWithin_zero.smul hF).add (tendsto_const_nhds (x := A1))
  simp only [zero_smul, zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
  rw [smul_smul, show (s : ℂ) * (s : ℂ)⁻¹ ^ 2 = (s : ℂ)⁻¹ by field_simp [hs0],
    smul_sub, smul_smul, inv_mul_cancel₀ hs0, one_smul, sub_add_cancel]

/-- From `HasSecondOrderExpansion F A0 A1 A2`, `F s → A0` as `s → 0⁺`. -/
theorem HasSecondOrderExpansion.tendsto_zero {F : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {A0 A1 A2 : Matrix (Fin 2) (Fin 2) ℂ} (hF : HasSecondOrderExpansion F A0 A1 A2) :
    Tendsto F (𝓝[>] 0) (𝓝 A0) := by
  have h1 := (tendsto_ofReal_nhdsWithin_zero.smul hF.tendsto_first).add
    (tendsto_const_nhds (x := A0))
  simp only [zero_smul, zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
  rw [smul_smul, mul_inv_cancel₀ hs0, one_smul, sub_add_cancel]

/-- Constant matrix functions have expansion `(C, 0, 0)`. -/
theorem hasSecondOrderExpansion_const (C : Matrix (Fin 2) (Fin 2) ℂ) :
    HasSecondOrderExpansion (fun _ ↦ C) C 0 0 := by
  unfold HasSecondOrderExpansion
  simp

/-- Scalar multiplication preserves `HasSecondOrderExpansion`. -/
theorem HasSecondOrderExpansion.const_smul {F : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {A0 A1 A2 : Matrix (Fin 2) (Fin 2) ℂ} (hF : HasSecondOrderExpansion F A0 A1 A2) (c : ℂ) :
    HasSecondOrderExpansion (fun s ↦ c • F s) (c • A0) (c • A1) (c • A2) := by
  unfold HasSecondOrderExpansion
  have h := (tendsto_const_nhds (x := c)).smul hF
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  simp only [smul_sub, smul_smul]
  congr 1
  · congr 1
    · congr 1; ring
    · congr 1; ring
  · congr 1; ring

/-- Product rule for `HasSecondOrderExpansion`. -/
theorem HasSecondOrderExpansion.mul {F G : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {A0 A1 A2 B0 B1 B2 : Matrix (Fin 2) (Fin 2) ℂ}
    (hF : HasSecondOrderExpansion F A0 A1 A2)
    (hG : HasSecondOrderExpansion G B0 B1 B2) :
    HasSecondOrderExpansion (fun s ↦ F s * G s)
      (A0 * B0) (A0 * B1 + A1 * B0) (A0 * B2 + A1 * B1 + A2 * B0) := by
  unfold HasSecondOrderExpansion
  have ht1 := Filter.Tendsto.mul (tendsto_const_nhds (x := A0)) hG
  have ht2 := Filter.Tendsto.mul hF.tendsto_first hG.tendsto_first
  have ht3 := Filter.Tendsto.mul hF (tendsto_const_nhds (x := B0))
  have htot := (ht1.add ht2).add ht3
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, smul_eq_mul]
  field_simp [hs0]
  ring

private theorem abs_sin_sub_le (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 2 := by
  have hpos : ∀ t : ℝ, 0 < t → |Real.sin t - t| ≤ t ^ 3 / 2 := by
    intro t ht
    have hcont : ContinuousOn (fun u : ℝ ↦ Real.sin u - u) (Set.Icc 0 t) := by fun_prop
    have hderiv : ∀ u ∈ Set.Ico 0 t,
        HasDerivWithinAt (fun u : ℝ ↦ Real.sin u - u) (Real.cos u - 1) (Set.Ici u) u :=
      fun u _ ↦ ((Real.hasDerivAt_sin u).sub (hasDerivAt_id u)).hasDerivWithinAt
    have hbound : ∀ u ∈ Set.Ico 0 t, ‖Real.cos u - 1‖ ≤ t ^ 2 / 2 := by
      intro u hu
      have hcos : Real.cos u - 1 = -2 * Real.sin (u / 2) ^ 2 := by
        have h := Real.cos_two_mul' (u / 2)
        have hcs := Real.cos_sq_add_sin_sq (u / 2)
        rw [show 2 * (u / 2) = u by ring] at h
        linarith
      rw [Real.norm_eq_abs, hcos, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
      have hsin_le : |Real.sin (u / 2)| ≤ u / 2 := by
        have h1 := norm_image_sub_le_of_norm_deriv_right_le_segment
          (f := Real.sin) (f' := Real.cos) (a := 0) (b := u / 2) (C := 1)
          (by fun_prop) (fun v _ ↦ (Real.hasDerivAt_sin v).hasDerivWithinAt)
          (fun v _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one v)
          (u / 2) ⟨by linarith [hu.1], le_rfl⟩
        simpa [Real.sin_zero, Real.norm_eq_abs] using h1
      have hle : |Real.sin (u / 2)| ≤ t / 2 := le_trans hsin_le (by linarith [hu.2])
      nlinarith [abs_nonneg (Real.sin (u / 2))]
    have hseg := norm_image_sub_le_of_norm_deriv_right_le_segment hcont hderiv hbound t
      ⟨le_of_lt ht, le_rfl⟩
    simp only [Real.sin_zero, sub_zero, Real.norm_eq_abs] at hseg
    nlinarith
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h := hpos (-x) (neg_pos.mpr hx)
    rw [Real.sin_neg] at h
    rw [abs_of_neg hx]
    have hrew : -Real.sin x - -x = -(Real.sin x - x) := by ring
    rwa [hrew, abs_neg] at h
  · simp
  · rw [abs_of_pos hx]
    exact hpos x hx

private theorem tendsto_cos_sub_one_div_sq (c : ℝ) :
    Tendsto (fun s : ℝ ↦ (Real.cos (c * s) - 1) / s ^ 2) (𝓝[>] 0) (𝓝 (-(c ^ 2 / 2))) := by
  have hslope : Tendsto (fun s : ℝ ↦ Real.sin (c / 2 * s) / s) (𝓝[>] 0) (𝓝 (c / 2)) := by
    have hd : HasDerivAt (fun s : ℝ ↦ Real.sin (c / 2 * s)) (c / 2) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ c / 2 * s) (c / 2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (c / 2)
      have h2 := (Real.hasDerivAt_sin (c / 2 * 0)).comp 0 h1
      simpa [Function.comp_def] using h2
    simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
  have h := (tendsto_const_nhds (x := (-2 : ℝ))).mul (hslope.pow 2)
  have hval : (-2 : ℝ) * (c / 2) ^ 2 = -(c ^ 2 / 2) := by ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  have hcos : Real.cos (c * s) - 1 = -2 * Real.sin (c / 2 * s) ^ 2 := by
    have h1 := Real.cos_two_mul' (c / 2 * s)
    have h2 := Real.cos_sq_add_sin_sq (c / 2 * s)
    rw [show 2 * (c / 2 * s) = c * s by ring] at h1
    linarith
  rw [hcos, div_pow]
  ring

private theorem tendsto_sin_sub_linear_div_sq (c : ℝ) :
    Tendsto (fun s : ℝ ↦ (Real.sin (c * s) - c * s) / s ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hupper : Tendsto (fun s : ℝ ↦ |c| ^ 3 / 2 * s) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℝ ↦ |c| ^ 3 / 2 * s) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := hs
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hs0]
  have hb := abs_sin_sub_le (c * s)
  rw [abs_mul, abs_of_pos hs0, mul_pow] at hb
  have hdiv := div_le_div_of_nonneg_right hb (sq_nonneg s)
  have hsimp : |c| ^ 3 * s ^ 3 / 2 / s ^ 2 = |c| ^ 3 / 2 * s := by
    field_simp [ne_of_gt hs0]
  linarith

/-- Second-order expansion of `s ↦ shiftOp (k * s)` (Annex, Eq. 570-571). -/
theorem hasSecondOrderExpansion_shiftOp (k : ℝ) :
    HasSecondOrderExpansion (fun s : ℝ ↦ shiftOp (k * s))
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ((I * (k : ℂ)) • sigmaZ)
      (((-(k ^ 2 / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  unfold HasSecondOrderExpansion
  have hcos := Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_cos_sub_one_div_sq k)
  have hsin := Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_sin_sub_linear_div_sq k)
  have hcomb := (hcos.smul (tendsto_const_nhds (x := (1 : Matrix (Fin 2) (Fin 2) ℂ)))).add
    (((tendsto_const_nhds (x := I)).mul hsin).smul (tendsto_const_nhds (x := sigmaZ)))
  simp only [Function.comp_def, Complex.ofReal_zero, mul_zero, zero_smul, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
  rw [shiftOp_eq_cos_add_sin]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_pow]
  field_simp [hs0]
  ring

/-- Second-order expansion of `s ↦ rotY (θ₀ + s * θ₁₂)`. -/
theorem hasSecondOrderExpansion_rotY (θ₀ θ₁₂ : ℝ) :
    HasSecondOrderExpansion (fun s : ℝ ↦ rotY (θ₀ + s * θ₁₂))
      (rotY θ₀) ((-(I * (θ₁₂ : ℂ) / 2)) • (sigmaY * rotY θ₀))
      (((-(θ₁₂ ^ 2 / 8) : ℝ) : ℂ) • rotY θ₀) := by
  have h0 : HasSecondOrderExpansion (fun s : ℝ ↦ rotY (θ₁₂ * s))
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ((-(I * (θ₁₂ : ℂ) / 2)) • sigmaY)
      (((-(θ₁₂ ^ 2 / 8) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    unfold HasSecondOrderExpansion
    have hcos := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_cos_sub_one_div_sq (θ₁₂ / 2))
    have hsin := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_sin_sub_linear_div_sq (θ₁₂ / 2))
    have hcomb := (hcos.smul (tendsto_const_nhds (x := (1 : Matrix (Fin 2) (Fin 2) ℂ)))).sub
      (((tendsto_const_nhds (x := I)).mul hsin).smul (tendsto_const_nhds (x := sigmaY)))
    have hval : -((θ₁₂ / 2) ^ 2 / 2) = -(θ₁₂ ^ 2 / 8) := by ring
    simp only [Function.comp_def, hval, Complex.ofReal_zero, mul_zero, zero_smul,
      sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
    have harg : θ₁₂ * s / 2 = θ₁₂ / 2 * s := by ring
    rw [rotY_eq, harg]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    field_simp [hs0]
    ring
  have hmul := h0.mul (hasSecondOrderExpansion_const (rotY θ₀))
  have hfun : (fun s : ℝ ↦ rotY (θ₁₂ * s) * rotY θ₀) = fun s : ℝ ↦ rotY (θ₀ + s * θ₁₂) := by
    ext s i j
    rw [rotY_mul, show θ₁₂ * s + θ₀ = θ₀ + s * θ₁₂ by ring]
  rw [hfun] at hmul
  simpa only [one_mul, mul_zero, zero_add, add_zero, Matrix.smul_mul] using hmul

/-- Second-order expansion of `s ↦ coinAlphaOf p s` (Annex, Eq. 574). -/
theorem hasSecondOrderExpansion_coinAlphaOf (p : HomogeneousYParams) :
    HasSecondOrderExpansion (coinAlphaOf p) (Ca0 p) (Ca12 p) (Ca1 p) := by
  have h := (((hasSecondOrderExpansion_const (rotZ p.ζa)).mul
    (hasSecondOrderExpansion_rotY p.θa0 p.θa12)).mul
    (hasSecondOrderExpansion_const (rotZ p.φa))).const_smul (Complex.exp (I * (p.δa : ℂ)))
  have hfun : (fun s : ℝ ↦ Complex.exp (I * (p.δa : ℂ)) •
      (rotZ p.ζa * rotY (p.θa0 + s * p.θa12) * rotZ p.φa)) = coinAlphaOf p := by
    ext s i j; rw [coinAlphaOf, coinOp_eq]
  rw [hfun] at h
  have hA1 : Complex.exp (I * (p.δa : ℂ)) •
      (rotZ p.ζa * rotY p.θa0 * 0 +
        (rotZ p.ζa * (-(I * (p.θa12 : ℂ) / 2)) • (sigmaY * rotY p.θa0) + 0 * rotY p.θa0) *
          rotZ p.φa) = Ca12 p := by
    simp only [zero_mul, add_zero, zero_add, mul_zero, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Ca12, Ca0, coinOp_eq, JaMat]
    rw [mul_comm (Complex.exp _)]
    congr 1
    calc rotZ p.ζa * (sigmaY * rotY p.θa0) * rotZ p.φa
        = rotZ p.ζa * (rotY p.θa0 * sigmaY) * rotZ p.φa := by rw [rotY_mul_sigmaY]
      _ = rotZ p.ζa * rotY p.θa0 * (sigmaY * rotZ p.φa) := by simp only [Matrix.mul_assoc]
      _ = rotZ p.ζa * rotY p.θa0 * (rotZ (-p.φa) * sigmaY) := by
            rw [show rotZ (-p.φa) * sigmaY = sigmaY * rotZ p.φa by
              rw [rotZ_mul_sigmaY, neg_neg]]
      _ = rotZ p.ζa * rotY p.θa0 * (rotZ p.φa * rotZ (-2 * p.φa) * sigmaY) := by
            rw [rotZ_mul, show p.φa + -2 * p.φa = -p.φa by ring]
      _ = rotZ p.ζa * rotY p.θa0 * rotZ p.φa * (rotZ (-2 * p.φa) * sigmaY) := by
            simp only [Matrix.mul_assoc]
  have hA2 : Complex.exp (I * (p.δa : ℂ)) •
      (rotZ p.ζa * rotY p.θa0 * 0 +
        (rotZ p.ζa * (-(I * (p.θa12 : ℂ) / 2)) • (sigmaY * rotY p.θa0) + 0 * rotY p.θa0) * 0 +
        (rotZ p.ζa * ((-(p.θa12 ^ 2 / 8) : ℝ) : ℂ) • rotY p.θa0 +
          0 * (-(I * (p.θa12 : ℂ) / 2)) • (sigmaY * rotY p.θa0) + 0 * rotY p.θa0) *
          rotZ p.φa) = Ca1 p := by
    simp only [zero_mul, add_zero, zero_add, mul_zero, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Ca1, Ca0, coinOp_eq]
    rw [mul_comm (Complex.exp _)]
  have hA0 : Complex.exp (I * (p.δa : ℂ)) • (rotZ p.ζa * rotY p.θa0 * rotZ p.φa) = Ca0 p := by
    rw [Ca0, coinOp_eq]
  rwa [hA0, hA1, hA2] at h

/-- Second-order expansion of `s ↦ coinBetaOf p s` (Annex, Eq. 573). -/
theorem hasSecondOrderExpansion_coinBetaOf (p : HomogeneousYParams) :
    HasSecondOrderExpansion (coinBetaOf p) (Cb0 p) (Cb12 p) (Cb1 p) := by
  have h := (((hasSecondOrderExpansion_const (rotZ p.ζb)).mul
    (hasSecondOrderExpansion_rotY p.θb0 p.θb12)).mul
    (hasSecondOrderExpansion_const (rotZ p.φb))).const_smul (Complex.exp (I * (p.δb : ℂ)))
  have hfun : (fun s : ℝ ↦ Complex.exp (I * (p.δb : ℂ)) •
      (rotZ p.ζb * rotY (p.θb0 + s * p.θb12) * rotZ p.φb)) = coinBetaOf p := by
    ext s i j; rw [coinBetaOf, coinOp_eq]
  rw [hfun] at h
  have hA1 : Complex.exp (I * (p.δb : ℂ)) •
      (rotZ p.ζb * rotY p.θb0 * 0 +
        (rotZ p.ζb * (-(I * (p.θb12 : ℂ) / 2)) • (sigmaY * rotY p.θb0) + 0 * rotY p.θb0) *
          rotZ p.φb) = Cb12 p := by
    simp only [zero_mul, add_zero, zero_add, mul_zero, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Cb12, Cb0, coinOp_eq, JbMat]
    rw [mul_comm (Complex.exp _)]
    congr 1
    calc rotZ p.ζb * (sigmaY * rotY p.θb0) * rotZ p.φb
        = (rotZ p.ζb * sigmaY) * rotY p.θb0 * rotZ p.φb := by simp only [Matrix.mul_assoc]
      _ = (sigmaY * rotZ (-p.ζb)) * rotY p.θb0 * rotZ p.φb := by rw [rotZ_mul_sigmaY]
      _ = (sigmaY * (rotZ (-2 * p.ζb) * rotZ p.ζb)) * rotY p.θb0 * rotZ p.φb := by
            rw [rotZ_mul, show -2 * p.ζb + p.ζb = -p.ζb by ring]
      _ = sigmaY * rotZ (-2 * p.ζb) * (rotZ p.ζb * rotY p.θb0 * rotZ p.φb) := by
            simp only [Matrix.mul_assoc]
  have hA2 : Complex.exp (I * (p.δb : ℂ)) •
      (rotZ p.ζb * rotY p.θb0 * 0 +
        (rotZ p.ζb * (-(I * (p.θb12 : ℂ) / 2)) • (sigmaY * rotY p.θb0) + 0 * rotY p.θb0) * 0 +
        (rotZ p.ζb * ((-(p.θb12 ^ 2 / 8) : ℝ) : ℂ) • rotY p.θb0 +
          0 * (-(I * (p.θb12 : ℂ) / 2)) • (sigmaY * rotY p.θb0) + 0 * rotY p.θb0) *
          rotZ p.φb) = Cb1 p := by
    simp only [zero_mul, add_zero, zero_add, mul_zero, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Cb1, Cb0, coinOp_eq]
    rw [mul_comm (Complex.exp _)]
  have hA0 : Complex.exp (I * (p.δb : ℂ)) • (rotZ p.ζb * rotY p.θb0 * rotZ p.φb) = Cb0 p := by
    rw [Cb0, coinOp_eq]
  rwa [hA0, hA1, hA2] at h

/-- Second-order expansion of the twisted shift `s ↦ R_y(-θ) S_x(k s) R_y(θ)`. -/
theorem hasSecondOrderExpansion_twistedShift (θ k : ℝ) :
    HasSecondOrderExpansion (fun s : ℝ ↦ (rotY θ)ᴴ * shiftOp (k * s) * rotY θ)
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ((I * (k : ℂ)) • TzMat θ)
      (((-(k ^ 2 / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have h := ((hasSecondOrderExpansion_const (rotY θ)ᴴ).mul
    (hasSecondOrderExpansion_shiftOp k)).mul (hasSecondOrderExpansion_const (rotY θ))
  have hTT : rotY (-θ) * rotY θ = 1 := by
    rw [rotY_mul, neg_add_cancel, rotY_zero]
  convert h using 1
  · simp [rotY_conjTranspose, hTT]
  · simp [TzMat, rotY_conjTranspose]
  · simp [rotY_conjTranspose, hTT]

/-- Exact second-order Taylor expansion of `s ↦ generalGY p θ k s` (Annex, Eq. 582, 590, 601). -/
theorem hasSecondOrderExpansion_generalGY (p : HomogeneousYParams) (θ k : ℝ) :
    HasSecondOrderExpansion (generalGY p θ k) (G0 p) (G12 p θ k) (G1 p θ k) := by
  have hWa := (hasSecondOrderExpansion_shiftOp k).mul (hasSecondOrderExpansion_coinAlphaOf p)
  have hWb := (hasSecondOrderExpansion_twistedShift θ k).mul (hasSecondOrderExpansion_coinBetaOf p)
  have hG := hWb.mul hWa
  have hfun : (fun s : ℝ ↦ ((rotY θ)ᴴ * shiftOp (k * s) * rotY θ * coinBetaOf p s) *
      (shiftOp (k * s) * coinAlphaOf p s)) = generalGY p θ k := by
    ext s i j; rw [generalGY, twistedWalkG_eq_mul]
  rw [hfun] at hG
  convert hG using 1
  · simp [G0]
  · simp only [G12, G0, one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_assoc]
    abel
  · simp only [G1, G0, one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_assoc, smul_add, smul_smul]
    have hIk : I * (k : ℂ) * (I * (k : ℂ)) = (-(k ^ 2 : ℝ) : ℂ) := by
      push_cast; calc I * (k : ℂ) * (I * (k : ℂ)) = I ^ 2 * (k : ℂ) ^ 2 := by ring
        _ = -((k : ℂ) ^ 2) := by rw [I_sq]; ring
    rw [hIk]
    abel

/-- Exact second-order Taylor expansion of `s ↦ generalUYY p θ k s` (Annex, Eq. 479-490). -/
theorem hasSecondOrderExpansion_generalUYY (p : HomogeneousYParams) (θ k : ℝ) :
    HasSecondOrderExpansion (generalUYY p θ k) (U0 p) (U12 p θ k) (U1 p θ k) := by
  have h := (hasSecondOrderExpansion_generalGY p θ k).mul
    (hasSecondOrderExpansion_generalGY p θ k)
  have hfun : (fun s : ℝ ↦ generalGY p θ k s * generalGY p θ k s) = generalUYY p θ k := by
    ext s i j; rw [generalUYY, sq]
  rw [hfun] at h
  convert h using 1
  · simp [U0, sq]
  · simp [U12]
  · simp [U1, sq]; abel

/-- Rigorous analytic equivalence between existence of the `ε → 0⁺` continuous limit
`lim_{ε → 0⁺} (i / (2ε))(U_{YY}(√ε) - I₂)` and the constraints `(C_0) : U0 = 1` and
`(C_{1/2}) : U12 = 0`, identifying the continuous-limit Hamiltonian with `(i / 2) • U1`
(Annex, Eq. 479-490). -/
theorem tendsto_generalUYY_iff (p : HomogeneousYParams) (θ k : ℝ) :
    (∃ H : Matrix (Fin 2) (Fin 2) ℂ,
      Tendsto (fun ε : ℝ ↦ (I / (2 * (ε : ℂ))) • (generalUYY p θ k (Real.sqrt ε) - 1))
        (𝓝[>] 0) (𝓝 H)) ↔
      U0 p = 1 ∧ U12 p θ k = 0 := by
  have hexp := hasSecondOrderExpansion_generalUYY p θ k
  have hsqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt Real.sqrt 0 := Real.continuous_sqrt.continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Real.sqrt_pos.mpr hε
  constructor
  · rintro ⟨H, hH⟩
    have hε0 : Tendsto (fun ε : ℝ ↦ ((2 * (ε : ℂ)) / I)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ (2 * (ε : ℂ)) / I) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hU_lim : Tendsto (fun ε : ℝ ↦ generalUYY p θ k (Real.sqrt ε) - 1) (𝓝[>] 0) (𝓝 0) := by
      have h1 := hε0.smul hH
      simp only [zero_smul] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε)
      rw [smul_smul, show 2 * (ε : ℂ) / I * (I / (2 * (ε : ℂ))) = 1 by
        field_simp [hεc, I_ne_zero], one_smul]
    have hU0_lim : Tendsto (fun ε : ℝ ↦ generalUYY p θ k (Real.sqrt ε) - 1)
        (𝓝[>] 0) (𝓝 (U0 p - 1)) :=
      (hexp.tendsto_zero.comp hsqrt).sub (tendsto_const_nhds (x := 1))
    have hU0 : U0 p = 1 := sub_eq_zero.mp (tendsto_nhds_unique hU0_lim hU_lim)
    have hs0 : Tendsto (fun ε : ℝ ↦ (2 * (Real.sqrt ε : ℂ)) / I) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ (2 * (Real.sqrt ε : ℂ)) / I) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hU12_lim : Tendsto (fun ε : ℝ ↦ (Real.sqrt ε : ℂ)⁻¹ •
        (generalUYY p θ k (Real.sqrt ε) - 1)) (𝓝[>] 0) (𝓝 0) := by
      have h1 := hs0.smul hH
      simp only [zero_smul] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε)
      have hsc : (Real.sqrt ε : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hε))
      have hsq : (Real.sqrt ε : ℂ) * (Real.sqrt ε : ℂ) = (ε : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hε)]
      rw [smul_smul]
      congr 1
      field_simp [hεc, hsc, I_ne_zero]
      rw [sq, hsq]
    have hU12_exp : Tendsto (fun ε : ℝ ↦ (Real.sqrt ε : ℂ)⁻¹ •
        (generalUYY p θ k (Real.sqrt ε) - 1)) (𝓝[>] 0) (𝓝 (U12 p θ k)) := by
      simpa [hU0, Function.comp_def] using hexp.tendsto_first.comp hsqrt
    exact ⟨hU0, tendsto_nhds_unique hU12_exp hU12_lim⟩
  · rintro ⟨hU0, hU12⟩
    refine ⟨(I / 2) • U1 p θ k, ?_⟩
    have hcomp := ((tendsto_const_nhds (x := I / 2)).smul hexp).comp hsqrt
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε)
    have hsq : (Real.sqrt ε : ℂ) ^ 2 = (ε : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt hε)]
    simp only [Function.comp_apply, hU0, hU12, smul_zero, sub_zero, smul_smul]
    congr 1
    rw [inv_pow, hsq]
    field_simp [hεc]

/-- Whenever `(C_0)` and `(C_{1/2})` hold, `(i / (2ε))(U_{YY}(√ε) - I₂) → (i / 2) • U1`
as `ε → 0⁺`. -/
theorem tendsto_generalUYY_of_constraints {p : HomogeneousYParams} {θ k : ℝ}
    (hU0 : U0 p = 1) (hU12 : U12 p θ k = 0) :
    Tendsto (fun ε : ℝ ↦ (I / (2 * (ε : ℂ))) • (generalUYY p θ k (Real.sqrt ε) - 1))
      (𝓝[>] 0) (𝓝 ((I / 2) • U1 p θ k)) := by
  have hexp := hasSecondOrderExpansion_generalUYY p θ k
  have hsqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt Real.sqrt 0 := Real.continuous_sqrt.continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Real.sqrt_pos.mpr hε
  have hcomp := ((tendsto_const_nhds (x := I / 2)).smul hexp).comp hsqrt
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε)
  have hsq : (Real.sqrt ε : ℂ) ^ 2 = (ε : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt hε)]
  simp only [Function.comp_apply, hU0, hU12, smul_zero, sub_zero, smul_smul]
  congr 1
  rw [inv_pow, hsq]
  field_simp [hεc]

/-! ### Determinant constraint and Pauli decompositions (Annex, Subsection 5.2.1, Eq. 652-665) -/

/-- Determinant of `G^(0)`: `det(G^(0)) = exp(2 i (δ_α + δ_β))`. -/
theorem det_G0 (p : HomogeneousYParams) :
    (G0 p).det = Complex.exp (2 * I * ((p.δa + p.δb : ℝ) : ℂ)) := by
  rw [G0, Cb0, Ca0, Matrix.det_mul, det_coinOp, det_coinOp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- From `(C_0) : (G^(0))² = 1`, taking determinants yields `δ_α + δ_β = ℓ π / 2` for some
`ℓ ∈ ℤ` (Annex, Eq. 660-663). -/
theorem det_constraint_of_U0 {p : HomogeneousYParams} (hU0 : U0 p = 1) :
    ∃ ℓ : ℤ, p.δa + p.δb = (ℓ : ℝ) * (Real.pi / 2) := by
  have hdet := congrArg Matrix.det hU0
  rw [U0, Matrix.det_pow, sq, det_G0, ← Complex.exp_add, Matrix.det_one] at hdet
  have h4 : 2 * I * ((p.δa + p.δb : ℝ) : ℂ) + 2 * I * ((p.δa + p.δb : ℝ) : ℂ) =
      4 * I * ((p.δa + p.δb : ℝ) : ℂ) := by ring
  rw [h4, Complex.exp_eq_one_iff] at hdet
  obtain ⟨ℓ, hℓ⟩ := hdet
  refine ⟨ℓ, ?_⟩
  have him := congrArg Complex.im hℓ
  simp only [Complex.mul_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
    mul_zero, zero_mul, add_zero, zero_add, mul_one] at him
  linarith

/-- Explicit Pauli decomposition of `K = (C_α^(0))ᴴ σ_z C_α^(0)`:
`K = cos(θ_α^(0)) σ_z - sin(θ_α^(0)) cos(φ_α) σ_x + sin(θ_α^(0)) sin(φ_α) σ_y`. -/
theorem Kmat_eq (p : HomogeneousYParams) :
    Kmat p =
      (Real.cos p.θa0 : ℂ) • sigmaZ -
      ((Real.sin p.θa0 * Real.cos p.φa : ℝ) : ℂ) • sigmaX +
      ((Real.sin p.θa0 * Real.sin p.φa : ℝ) : ℂ) • sigmaY := by
  have hphase : star (Complex.exp (I * (p.δa : ℂ))) * Complex.exp (I * (p.δa : ℂ)) = 1 := by
    rw [RCLike.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    have : -I * (p.δa : ℂ) + I * (p.δa : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  have h1 : Kmat p = rotZ (-p.φa) * (rotY (-p.θa0) * sigmaZ * rotY p.θa0) * rotZ p.φa := by
    rw [Kmat, Ca0, coinOp_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, rotZ_conjTranspose, rotY_conjTranspose, rotZ_conjTranspose]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (Complex.exp _),
      hphase, one_smul, Matrix.mul_assoc]
    have hz : rotZ (-p.ζa) * (sigmaZ * (rotZ p.ζa * (rotY p.θa0 * rotZ p.φa))) =
        sigmaZ * (rotY p.θa0 * rotZ p.φa) := by
      rw [← Matrix.mul_assoc, rotZ_mul_sigmaZ, Matrix.mul_assoc sigmaZ,
        ← Matrix.mul_assoc (rotZ (-p.ζa)) (rotZ p.ζa), rotZ_mul, neg_add_cancel, rotZ_zero,
        one_mul]
    rw [hz]
  rw [h1, rotY_neg_mul_sigmaZ_mul_rotY]
  have hrx : rotZ (-p.φa) * sigmaX * rotZ p.φa =
      (Real.cos p.φa : ℂ) • sigmaX - (Real.sin p.φa : ℂ) • sigmaY := by
    rw [rotZ_mul_sigmaX (-p.φa), neg_neg, Matrix.mul_assoc, rotZ_mul,
      show p.φa + p.φa = 2 * p.φa by ring]
    have hdiv : 2 * p.φa / 2 = p.φa := by ring
    rw [rotZ_eq, hdiv, mul_sub, Matrix.mul_smul, mul_one, Matrix.mul_smul, sigmaX_mul_sigmaZ,
      smul_smul]
    have hc : I * (Real.sin p.φa : ℂ) * -I = (Real.sin p.φa : ℂ) := by
      calc I * (Real.sin p.φa : ℂ) * -I = -(I ^ 2) * (Real.sin p.φa : ℂ) := by ring
        _ = (Real.sin p.φa : ℂ) := by rw [I_sq]; ring
    rw [hc]
  have hrz : rotZ (-p.φa) * sigmaZ * rotZ p.φa = sigmaZ := by
    rw [rotZ_mul_sigmaZ, Matrix.mul_assoc, rotZ_mul, neg_add_cancel, rotZ_zero, mul_one]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, hrz, hrx]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_mul]
  ring

/-- Pauli expansion of `J_α = R_z(-2 φ_α) σ_y = cos(φ_α) σ_y + sin(φ_α) σ_x`. -/
theorem JaMat_eq (p : HomogeneousYParams) :
    JaMat p = (Real.cos p.φa : ℂ) • sigmaY + (Real.sin p.φa : ℂ) • sigmaX := by
  have hdiv : -2 * p.φa / 2 = -p.φa := by ring
  rw [JaMat, rotZ_eq, hdiv, Real.cos_neg, Real.sin_neg, sub_mul, Matrix.smul_mul, one_mul,
    Matrix.smul_mul, sigmaZ_mul_sigmaY, smul_smul]
  have hc : I * ((-Real.sin p.φa : ℝ) : ℂ) * -I = -(Real.sin p.φa : ℂ) := by
    rw [Complex.ofReal_neg]
    calc I * -(Real.sin p.φa : ℂ) * -I = I ^ 2 * (Real.sin p.φa : ℂ) := by ring
      _ = -(Real.sin p.φa : ℂ) := by rw [I_sq]; ring
  rw [hc, neg_smul, sub_neg_eq_add]

/-- Pauli expansion of `J_β = σ_y R_z(-2 ζ_β) = cos(ζ_β) σ_y - sin(ζ_β) σ_x`. -/
theorem JbMat_eq (p : HomogeneousYParams) :
    JbMat p = (Real.cos p.ζb : ℂ) • sigmaY - (Real.sin p.ζb : ℂ) • sigmaX := by
  have hdiv : -2 * p.ζb / 2 = -p.ζb := by ring
  rw [JbMat, rotZ_eq, hdiv, Real.cos_neg, Real.sin_neg, mul_sub, Matrix.mul_smul, mul_one,
    Matrix.mul_smul, sigmaY_mul_sigmaZ, smul_smul]
  have hc : I * ((-Real.sin p.ζb : ℝ) : ℂ) * I = (Real.sin p.ζb : ℂ) := by
    rw [Complex.ofReal_neg]
    calc I * -(Real.sin p.ζb : ℂ) * I = -(I ^ 2) * (Real.sin p.ζb : ℂ) := by ring
      _ = (Real.sin p.ζb : ℂ) := by rw [I_sq]; ring
  rw [hc]

/-- `G^(0)` is unitary. -/
theorem G0_mem_unitaryGroup (p : HomogeneousYParams) :
    G0 p ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Submonoid.mul_mem _ (coinOp_mem_unitaryGroup _ _ _ _) (coinOp_mem_unitaryGroup _ _ _ _)

/-- Exact identity `C_β^(0) σ_z C_α^(0) = G^(0) K`. -/
theorem Cb0_mul_sigmaZ_mul_Ca0 (p : HomogeneousYParams) :
    Cb0 p * sigmaZ * Ca0 p = G0 p * Kmat p := by
  have hCaU' : Ca0 p * (Ca0 p)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (coinOp_mem_unitaryGroup _ _ _ _)
  calc Cb0 p * sigmaZ * Ca0 p
      = Cb0 p * (1 * sigmaZ) * Ca0 p := by rw [one_mul]
    _ = Cb0 p * (Ca0 p * (Ca0 p)ᴴ * sigmaZ) * Ca0 p := by rw [hCaU']
    _ = (Cb0 p * Ca0 p) * ((Ca0 p)ᴴ * sigmaZ * Ca0 p) := by simp only [Matrix.mul_assoc]
    _ = G0 p * Kmat p := rfl

/-- Decomposition of `U12` into its `k`-dependent part and `k`-independent part
(Annex, Eq. 652-653). -/
theorem U12_eq_split (p : HomogeneousYParams) (θ k : ℝ) :
    U12 p θ k =
      (I * (k : ℂ)) •
        ((G0 p * TzMat θ + TzMat θ * G0 p) * G0 p + G0 p * (G0 p * Kmat p + Kmat p * G0 p)) +
      (-(I / 2)) •
        (G0 p * ((p.θa12 : ℂ) • (G0 p * JaMat p) + (p.θb12 : ℂ) • (JbMat p * G0 p)) +
          ((p.θa12 : ℂ) • (G0 p * JaMat p) + (p.θb12 : ℂ) • (JbMat p * G0 p)) * G0 p) := by
  have hCa12 : Cb0 p * Ca12 p = (-(I / 2)) • ((p.θa12 : ℂ) • (G0 p * JaMat p)) := by
    rw [Ca12, Matrix.mul_smul, ← Matrix.mul_assoc, ← G0, smul_smul]
    congr 1; ring
  have hCb12 : Cb12 p * Ca0 p = (-(I / 2)) • ((p.θb12 : ℂ) • (JbMat p * G0 p)) := by
    rw [Cb12, Matrix.smul_mul, Matrix.mul_assoc, ← G0, smul_smul]
    congr 1; ring
  rw [U12, G12, Cb0_mul_sigmaZ_mul_Ca0, hCa12, hCb12]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc, smul_add]
  abel

/-- Simplified `U12` decomposition under `(C_0) : U0 p = 1` (i.e. `(G^(0))² = 1`). -/
theorem U12_eq_split_of_U0 {p : HomogeneousYParams} (hU0 : U0 p = 1) (θ k : ℝ) :
    U12 p θ k =
      (I * (k : ℂ)) •
        ((G0 p * (TzMat θ + Kmat p) + (TzMat θ + Kmat p) * G0 p) * G0 p) +
      (-(I / 2)) •
        (G0 p * ((p.θa12 : ℂ) • (G0 p * JaMat p) + (p.θb12 : ℂ) • (JbMat p * G0 p)) +
          ((p.θa12 : ℂ) • (G0 p * JaMat p) + (p.θb12 : ℂ) • (JbMat p * G0 p)) * G0 p) := by
  have hG02 : G0 p * G0 p = 1 := by simpa [U0, sq] using hU0
  rw [U12_eq_split]
  congr 2
  calc (G0 p * TzMat θ + TzMat θ * G0 p) * G0 p + G0 p * (G0 p * Kmat p + Kmat p * G0 p)
      = G0 p * TzMat θ * G0 p + TzMat θ * (G0 p * G0 p) +
          (G0 p * G0 p) * Kmat p + G0 p * Kmat p * G0 p := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
    _ = G0 p * TzMat θ * G0 p + TzMat θ + Kmat p + G0 p * Kmat p * G0 p := by
        rw [hG02, mul_one, one_mul]
    _ = G0 p * (TzMat θ + Kmat p) * G0 p + (TzMat θ + Kmat p) * (G0 p * G0 p) := by
        rw [hG02, mul_one, Matrix.mul_add, Matrix.add_mul]; abel
    _ = (G0 p * (TzMat θ + Kmat p) + (TzMat θ + Kmat p) * G0 p) * G0 p := by
        simp only [Matrix.add_mul, Matrix.mul_assoc]

/-! ### Case 1: `δ = ℓ' π` (Annex, Subsection 5.2.2, `main.tex:666-769`) -/

/-- Any `2 × 2` matrix with `G² = 1` and `det G = 1` is `±1` (Annex, Eq. 672). -/
theorem eq_pm_one_of_sq_one_det_one {G : Matrix (Fin 2) (Fin 2) ℂ}
    (hsq : G ^ 2 = 1) (hdet : G.det = 1) : G = 1 ∨ G = -1 := by
  have hch := matrix_fin_two_sq G
  rw [hsq, hdet, one_smul] at hch
  have h2 : G.trace • G = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) hch
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
    linear_combination -this
  have htr_sq : G.trace ^ 2 = 4 := by
    have htr := congrArg Matrix.trace h2
    simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
    rw [sq]; linear_combination htr
  have htr_pm : G.trace = 2 ∨ G.trace = -2 := by
    have hfac : (G.trace - 2) * (G.trace + 2) = 0 := by linear_combination htr_sq
    rcases mul_eq_zero.mp hfac with h | h
    · left; linear_combination h
    · right; linear_combination h
  rcases htr_pm with h | h
  · left
    rw [h] at h2
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) h2
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    linear_combination hij / 2
  · right
    rw [h] at h2
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) h2
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    simp only [Matrix.neg_apply]
    linear_combination -hij / 2

/-- In Case 1 (`δ_α + δ_β = ℓ' π`), for a fixed twist angle `θ`, `(C_0)` and `∀ k, U12 p θ k = 0`
force `TzMat θ + Kmat p = 0`, which is equivalent to Annex Eq. 677-679:
`cos θ = -cos θ_α^(0)`, `sin θ = -sin θ_α^(0) cos φ_α`, `sin θ_α^(0) sin φ_α = 0`. -/
theorem case1_fixed_theta_constraints {p : HomogeneousYParams} {ℓ' : ℤ} {θ : ℝ}
    (hδ : p.δa + p.δb = (ℓ' : ℝ) * Real.pi)
    (hU0 : U0 p = 1) (hU12 : ∀ k, U12 p θ k = 0) :
    TzMat θ + Kmat p = 0 ∧
      Real.cos θ = -Real.cos p.θa0 ∧
      Real.sin θ = -Real.sin p.θa0 * Real.cos p.φa ∧
      Real.sin p.θa0 * Real.sin p.φa = 0 := by
  have hdet : (G0 p).det = 1 := by
    rw [det_G0, hδ, Complex.exp_eq_one_iff]
    refine ⟨ℓ', ?_⟩; push_cast; ring
  have hpm := eq_pm_one_of_sq_one_det_one hU0 hdet
  have hdiff : U12 p θ 1 - U12 p θ 0 = 0 := by rw [hU12 1, hU12 0, sub_self]
  rw [U12_eq_split_of_U0 hU0, U12_eq_split_of_U0 hU0] at hdiff
  have hTK : TzMat θ + Kmat p = 0 := by
    rcases hpm with hG | hG
    · simp only [hG, mul_one, one_mul, Complex.ofReal_one, Complex.ofReal_zero, mul_zero,
        zero_smul, zero_add, add_sub_cancel_right] at hdiff
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) hdiff
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
      have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
      exact (mul_eq_zero.mp (show (2 * I) * (TzMat θ i j + Kmat p i j) = 0 by
        linear_combination hij)).resolve_left h2I
    · simp only [hG, neg_mul, mul_neg, mul_one, one_mul, neg_add_rev, neg_neg,
        Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_smul, zero_add,
        add_sub_cancel_right] at hdiff
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) hdiff
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
      have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
      exact (mul_eq_zero.mp (show (2 * I) * (TzMat θ i j + Kmat p i j) = 0 by
        linear_combination hij)).resolve_left h2I
  refine ⟨hTK, ?_, ?_, ?_⟩
  · have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) hTK
    rw [TzMat, rotY_neg_mul_sigmaZ_mul_rotY, Kmat_eq] at h00
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, sigmaZ_entries, sigmaX_entries,
      sigmaY_entries] at h00
    linarith
  · have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).re) hTK
    rw [TzMat, rotY_neg_mul_sigmaZ_mul_rotY, Kmat_eq] at h01
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, sigmaZ_entries, sigmaX_entries,
      sigmaY_entries] at h01
    linarith
  · have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 1 0).im) hTK
    rw [TzMat, rotY_neg_mul_sigmaZ_mul_rotY, Kmat_eq] at h10
    simpa [-Complex.ofReal_cos, -Complex.ofReal_sin, -mul_eq_zero, sigmaZ_entries, sigmaX_entries,
      sigmaY_entries] using h10

/-- In Case 1 (`δ_α + δ_β = ℓ' π`), `(C_0)` forces `G^(0) = ±1`, so no free-`θ` continuous limit
can exist (Annex, line 672). -/
theorem case1_no_free_theta {p : HomogeneousYParams} {ℓ' : ℤ}
    (hδ : p.δa + p.δb = (ℓ' : ℝ) * Real.pi)
    (hU0 : U0 p = 1) (hfree : ∀ θ k, U12 p θ k = 0) : False := by
  have h0 := (case1_fixed_theta_constraints hδ hU0 (hfree 0)).2.1
  have hpi := (case1_fixed_theta_constraints hδ hU0 (hfree Real.pi)).2.1
  rw [Real.cos_zero] at h0
  rw [Real.cos_pi] at hpi
  linarith

/-- Counterexample to the literal first branch of Annex Case 1 Eq. 688 / 742
(`θ_α^(0) = n π ∧ θ = -θ_α^(0) + 2 t π`): at `n = 0, t = 0` (`θ_α^(0) = 0, θ = 0`),
`cos θ = 1 ≠ -1 = -cos θ_α^(0)`. The repaired branch requires `θ = -θ_α^(0) + π + 2 t π`. -/
theorem case1_literal_branch1_false :
    let θa0 : ℝ := 0
    let θ : ℝ := -θa0 + 2 * (0 : ℤ) * Real.pi
    Real.cos θ ≠ -Real.cos θa0 := by
  simp
  norm_num

/-- Repaired exact angle equivalence for Annex Case 1 Eq. 677-679 (adding the missing `+ π` in
branch 1 of Eq. 688 / 742). -/
theorem case1_angle_constraints_iff (θ θa0 φa : ℝ) :
    (Real.cos θ = -Real.cos θa0 ∧
      Real.sin θ = -Real.sin θa0 * Real.cos φa ∧
      Real.sin θa0 * Real.sin φa = 0) ↔
    (∃ n t : ℤ, θa0 = (n : ℝ) * Real.pi ∧ θ = -θa0 + Real.pi + 2 * (t : ℝ) * Real.pi) ∨
    (∃ n t : ℤ, φa = (n : ℝ) * Real.pi ∧
      θ = (-1 : ℝ) ^ n * θa0 + Real.pi + 2 * (t : ℝ) * Real.pi) := by
  constructor
  · rintro ⟨hcos, hsin, hprod⟩
    rcases mul_eq_zero.mp hprod with hs0 | hsp
    · left
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs0
      have hce : Real.cos θ = Real.cos (-θa0 + Real.pi) := by
        rw [Real.cos_add_pi, Real.cos_neg]; exact hcos
      have hse : Real.sin θ = Real.sin (-θa0 + Real.pi) := by
        rw [Real.sin_add_pi, Real.sin_neg, neg_neg, hs0]
        rw [hs0] at hsin
        simpa using hsin
      have hexp : Complex.exp (I * (θ : ℂ)) = Complex.exp (I * ((-θa0 + Real.pi : ℝ) : ℂ)) := by
        rw [mul_comm I, mul_comm I, Complex.exp_mul_I, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          hce, hse]
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp
      obtain ⟨t, ht⟩ := hexp
      refine ⟨n, t, hn.symm, ?_⟩
      have him := congrArg Complex.im ht
      simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, add_zero, zero_add,
        mul_one, one_mul] at him
      linarith
    · right
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsp
      have hcp : Real.cos φa = (-1 : ℝ) ^ n := by rw [← hn, Real.cos_int_mul_pi]
      have hce : Real.cos θ = Real.cos ((-1 : ℝ) ^ n * θa0 + Real.pi) := by
        rw [Real.cos_add_pi]
        rcases Int.even_or_odd n with hev | hodd
        · rw [hev.neg_one_zpow, one_mul]; exact hcos
        · rw [hodd.neg_one_zpow, neg_one_mul, Real.cos_neg]; exact hcos
      have hse : Real.sin θ = Real.sin ((-1 : ℝ) ^ n * θa0 + Real.pi) := by
        rw [Real.sin_add_pi]
        rw [hcp] at hsin
        rcases Int.even_or_odd n with hev | hodd
        · rw [hev.neg_one_zpow] at hsin ⊢
          rw [one_mul]; linarith
        · rw [hodd.neg_one_zpow] at hsin ⊢
          rw [neg_one_mul, Real.sin_neg]; linarith
      have hexp : Complex.exp (I * (θ : ℂ)) =
          Complex.exp (I * (((-1 : ℝ) ^ n * θa0 + Real.pi : ℝ) : ℂ)) := by
        rw [mul_comm I, mul_comm I, Complex.exp_mul_I, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          hce, hse]
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp
      obtain ⟨t, ht⟩ := hexp
      refine ⟨n, t, hn.symm, ?_⟩
      have him := congrArg Complex.im ht
      simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, add_zero, zero_add,
        mul_one, one_mul] at him
      linarith
  · rintro (⟨n, t, hθa, hθ⟩ | ⟨n, t, hφa, hθ⟩)
    · have hs0 : Real.sin θa0 = 0 := by rw [hθa]; exact Real.sin_int_mul_pi n
      refine ⟨?_, ?_, by rw [hs0, zero_mul]⟩
      · rw [hθ, show -θa0 + Real.pi + 2 * (t : ℝ) * Real.pi =
            (-θa0 + Real.pi) + (t : ℝ) * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi, Real.cos_add_pi, Real.cos_neg]
      · rw [hθ, show -θa0 + Real.pi + 2 * (t : ℝ) * Real.pi =
            (-θa0 + Real.pi) + (t : ℝ) * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi, Real.sin_add_pi, Real.sin_neg, hs0]
        ring
    · have hsp : Real.sin φa = 0 := by rw [hφa]; exact Real.sin_int_mul_pi n
      have hcp : Real.cos φa = (-1 : ℝ) ^ n := by rw [hφa]; exact Real.cos_int_mul_pi n
      refine ⟨?_, ?_, by rw [hsp, mul_zero]⟩
      · rw [hθ, show (-1 : ℝ) ^ n * θa0 + Real.pi + 2 * (t : ℝ) * Real.pi =
            ((-1 : ℝ) ^ n * θa0 + Real.pi) + (t : ℝ) * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
        rcases Int.even_or_odd n with hev | hodd
        · rw [hev.neg_one_zpow, one_mul]
        · rw [hodd.neg_one_zpow, neg_one_mul, Real.cos_neg]
      · rw [hθ, hcp, show (-1 : ℝ) ^ n * θa0 + Real.pi + 2 * (t : ℝ) * Real.pi =
            ((-1 : ℝ) ^ n * θa0 + Real.pi) + (t : ℝ) * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi, Real.sin_add_pi]
        rcases Int.even_or_odd n with hev | hodd
        · rw [hev.neg_one_zpow, one_mul]; ring
        · rw [hodd.neg_one_zpow, neg_one_mul, Real.sin_neg]; ring

/-- In Case 1 (`G^(0) = ±1`, `TzMat θ + Kmat p = 0`, and `Cb12 * Ca0 + Cb0 * Ca12 = 0`),
the `k²` dispersion term vanishes identically and the continuous-limit Hamiltonian is purely
linear (Dirac-like), matching Annex Eq. 766 (up to the overall sign convention `+(i/2) U1` vs
`-(i/2) U1`). -/
theorem case1_hamiltonian_dirac {p : HomogeneousYParams} {θ k : ℝ}
    (hpm : G0 p = 1 ∨ G0 p = -1)
    (hTK : TzMat θ + Kmat p = 0)
    (hC12 : Cb12 p * Ca0 p + Cb0 p * Ca12 p = 0) :
    (I / 2) • U1 p θ k =
      ((p.θa12 * k : ℝ) : ℂ) •
        (((Real.cos p.φa * Real.cos p.θa0 : ℝ) : ℂ) • sigmaX -
          ((Real.sin p.φa * Real.cos p.θa0 : ℝ) : ℂ) • sigmaY +
          (Real.sin p.θa0 : ℂ) • sigmaZ) := by
  have hK := Cb0_mul_sigmaZ_mul_Ca0 p
  have hTz : TzMat θ = -Kmat p := eq_neg_of_add_eq_zero_left hTK
  have hG12_zero : G12 p θ k = 0 := by
    rw [G12, hK, hTz]
    rcases hpm with hG | hG
    · simp only [hG, mul_one, one_mul]
      calc (I * (k : ℂ)) • (-Kmat p) + Cb12 p * Ca0 p + (I * (k : ℂ)) • Kmat p + Cb0 p * Ca12 p
          = (Cb12 p * Ca0 p + Cb0 p * Ca12 p) +
            ((I * (k : ℂ)) • (-Kmat p) + (I * (k : ℂ)) • Kmat p) := by abel
        _ = 0 := by rw [hC12, zero_add, ← smul_add, neg_add_cancel, smul_zero]
    · simp only [hG, mul_neg, neg_mul, mul_one, one_mul, neg_neg]
      calc (I * (k : ℂ)) • Kmat p + Cb12 p * Ca0 p + (I * (k : ℂ)) • (-Kmat p) + Cb0 p * Ca12 p
          = (Cb12 p * Ca0 p + Cb0 p * Ca12 p) +
            ((I * (k : ℂ)) • Kmat p + (I * (k : ℂ)) • (-Kmat p)) := by abel
        _ = 0 := by rw [hC12, zero_add, ← smul_add, add_neg_cancel, smul_zero]
  have hCb12_eq : Cb12 p * Ca0 p = -(Cb0 p * Ca12 p) := eq_neg_of_add_eq_zero_left hC12
  have hCa0_inv : Ca0 p * (Ca0 p)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (coinOp_mem_unitaryGroup _ _ _ _)
  have hCaU : (Ca0 p)ᴴ * Ca0 p = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp (coinOp_mem_unitaryGroup _ _ _ _)
  have hCb12_mul : Cb12 p = -(Cb0 p * Ca12 p * (Ca0 p)ᴴ) := by
    calc Cb12 p = Cb12 p * Ca0 p * (Ca0 p)ᴴ := by rw [Matrix.mul_assoc, hCa0_inv, mul_one]
      _ = -(Cb0 p * Ca12 p) * (Ca0 p)ᴴ := by rw [hCb12_eq]
      _ = -(Cb0 p * Ca12 p * (Ca0 p)ᴴ) := by rw [neg_mul]
  have hCa12_sq : Cb12 p * Ca12 p = (((p.θa12 ^ 2 / 4 : ℝ) : ℂ)) • G0 p := by
    rw [hCb12_mul, neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, Ca12]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hJa2 : JaMat p * JaMat p = 1 := by
      rw [JaMat_eq]
      have hcs : (Real.cos p.φa : ℂ) ^ 2 + (Real.sin p.φa : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq p.φa
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [-Complex.ofReal_cos, -Complex.ofReal_sin, sigmaY_entries, sigmaX_entries,
          Matrix.mul_apply, Fin.sum_univ_two] <;>
        linear_combination (I_sq * (-(Real.cos p.φa : ℂ) ^ 2) + hcs)
    have hmat : Cb0 p * (Ca0 p * JaMat p * ((Ca0 p)ᴴ * (Ca0 p * JaMat p))) = G0 p := by
      rw [← Matrix.mul_assoc (Ca0 p)ᴴ, hCaU, one_mul, Matrix.mul_assoc (Ca0 p), hJa2, mul_one]
      rfl
    rw [hmat, ← neg_smul]
    congr 1
    push_cast
    calc -(-(I * (p.θa12 : ℂ) / 2) * -(I * (p.θa12 : ℂ) / 2))
        = -(I ^ 2) * ((p.θa12 : ℂ) ^ 2 / 4) := by ring
      _ = (p.θa12 : ℂ) ^ 2 / 4 := by rw [I_sq]; ring
  have hθb_sq : p.θb12 ^ 2 = p.θa12 ^ 2 := by
    have hdet1 := congrArg Matrix.det hCb12_eq
    have hdetJa : (JaMat p).det = -1 := by
      rw [JaMat, Matrix.det_mul, det_rotZ, det_sigmaY, one_mul]
    have hdetJb : (JbMat p).det = -1 := by
      rw [JbMat, Matrix.det_mul, det_sigmaY, det_rotZ, mul_one]
    simp only [Cb12, Ca12, Matrix.smul_mul, Matrix.mul_smul, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_neg, Matrix.det_mul, hdetJa, hdetJb] at hdet1
    have hdetG0 : (Cb0 p).det * (Ca0 p).det ≠ 0 := by
      rw [← Matrix.det_mul, ← G0]
      rcases hpm with hG | hG
      · simp [hG]
      · rw [hG, Matrix.det_neg, Matrix.det_one]; norm_num
    have hmul : (-(I * (p.θb12 : ℂ) / 2)) ^ 2 = (-(I * (p.θa12 : ℂ) / 2)) ^ 2 := by
      have : (-(I * (p.θb12 : ℂ) / 2)) ^ 2 * (-1 * ((Cb0 p).det * (Ca0 p).det)) =
          (-(I * (p.θa12 : ℂ) / 2)) ^ 2 * (-1 * ((Cb0 p).det * (Ca0 p).det)) := by
        linear_combination hdet1
      have hnz : (-1 : ℂ) * ((Cb0 p).det * (Ca0 p).det) ≠ 0 := by
        exact mul_ne_zero (by norm_num) hdetG0
      exact mul_right_cancel₀ hnz this
    have hsqc : (p.θb12 : ℂ) ^ 2 = (p.θa12 : ℂ) ^ 2 := by
      have h1 : (-(I * (p.θb12 : ℂ) / 2)) ^ 2 = -((p.θb12 : ℂ) ^ 2 / 4) := by
        calc (-(I * (p.θb12 : ℂ) / 2)) ^ 2 = I ^ 2 * ((p.θb12 : ℂ) ^ 2 / 4) := by ring
          _ = -((p.θb12 : ℂ) ^ 2 / 4) := by rw [I_sq]; ring
      have h2 : (-(I * (p.θa12 : ℂ) / 2)) ^ 2 = -((p.θa12 : ℂ) ^ 2 / 4) := by
        calc (-(I * (p.θa12 : ℂ) / 2)) ^ 2 = I ^ 2 * ((p.θa12 : ℂ) ^ 2 / 4) := by ring
          _ = -((p.θa12 : ℂ) ^ 2 / 4) := by rw [I_sq]; ring
      rw [h1, h2] at hmul
      linear_combination -4 * hmul
    exact_mod_cast hsqc
  have hK2 : Kmat p * Kmat p = 1 := by
    calc Kmat p * Kmat p
        = (Ca0 p)ᴴ * sigmaZ * (Ca0 p * (Ca0 p)ᴴ) * sigmaZ * Ca0 p := by
          simp only [Kmat, Matrix.mul_assoc]
      _ = (Ca0 p)ᴴ * (sigmaZ * sigmaZ) * Ca0 p := by
          rw [hCa0_inv, mul_one]; simp only [Matrix.mul_assoc]
      _ = (Ca0 p)ᴴ * Ca0 p := by rw [sigmaZ_mul_self, mul_one]
      _ = 1 := hCaU
  have hU1 : U1 p θ k = (2 : ℂ) • (G0 p * G1 p θ k) := by
    rw [U1, hG12_zero, sq, mul_zero, add_zero]
    rcases hpm with hG | hG <;> simp [hG, two_smul]
  have hG0G1 : G0 p * G1 p θ k = (I * (k : ℂ)) • ((-(I * (p.θa12 : ℂ) / 2)) •
      (Kmat p * JaMat p - JaMat p * Kmat p)) := by
    have hG02 : G0 p * G0 p = 1 := by rcases hpm with hG | hG <;> simp [hG]
    have hCb1 : Cb1 p * Ca0 p = ((-(p.θa12 ^ 2 / 8) : ℝ) : ℂ) • G0 p := by
      rw [Cb1, hθb_sq, Matrix.smul_mul, G0]
    have hCa1 : Cb0 p * Ca1 p = ((-(p.θa12 ^ 2 / 8) : ℝ) : ℂ) • G0 p := by
      rw [Ca1, Matrix.mul_smul, G0]
    have hG1_simp : G1 p θ k =
        (I * (k : ℂ)) • ((Cb0 p * sigmaZ * Ca12 p) + (Cb12 p * sigmaZ * Ca0 p)) := by
      rw [G1, hCb1, hCa1, hCa12_sq, hTz, hK, hCb12_eq]
      have hk2_cancel :
          ((-(k ^ 2 / 2) : ℝ) : ℂ) • G0 p + ((-(k ^ 2 / 2) : ℝ) : ℂ) • G0 p +
            (-(k ^ 2 : ℝ) : ℂ) • (-Kmat p * (G0 p * Kmat p)) = 0 := by
        have hcomm : -Kmat p * (G0 p * Kmat p) = -G0 p := by
          rcases hpm with hG | hG <;> simp [hG, hK2]
        rw [hcomm, smul_neg, ← neg_smul, ← add_smul, ← add_smul]
        have : ((-(k ^ 2 / 2) : ℝ) : ℂ) + ((-(k ^ 2 / 2) : ℝ) : ℂ) +
            -((-(k ^ 2 : ℝ) : ℂ)) = 0 := by
          push_cast; ring
        rw [this, zero_smul]
      have h0_cancel :
          ((-(p.θa12 ^ 2 / 8) : ℝ) : ℂ) • G0 p + ((-(p.θa12 ^ 2 / 8) : ℝ) : ℂ) • G0 p +
            ((p.θa12 ^ 2 / 4 : ℝ) : ℂ) • G0 p = 0 := by
        rw [← add_smul, ← add_smul]
        have : ((-(p.θa12 ^ 2 / 8) : ℝ) : ℂ) + ((-(p.θa12 ^ 2 / 8) : ℝ) : ℂ) +
            ((p.θa12 ^ 2 / 4 : ℝ) : ℂ) = 0 := by push_cast; ring
        rw [this, zero_smul]
      have hk1_cancel :
          (I * (k : ℂ)) • (-Kmat p * -(Cb0 p * Ca12 p)) +
            (I * (k : ℂ)) • (-Kmat p * (Cb0 p * Ca12 p)) = 0 := by
        rw [← smul_add, ← mul_add, neg_add_cancel, mul_zero, smul_zero]
      calc ((-(k ^ 2 / 2) : ℝ) : ℂ) • G0 p + ((-(p.θa12 ^ 2 / 8) : ℝ) : ℂ) • G0 p +
              ((-(k ^ 2 / 2) : ℝ) : ℂ) • G0 p + ((-(p.θa12 ^ 2 / 8) : ℝ) : ℂ) • G0 p +
              (I * (k : ℂ)) • (-Kmat p * -(Cb0 p * Ca12 p)) +
              (-(k ^ 2 : ℝ) : ℂ) • (-Kmat p * (G0 p * Kmat p)) +
              (I * (k : ℂ)) • (-Kmat p * (Cb0 p * Ca12 p)) +
              (I * (k : ℂ)) • (Cb12 p * sigmaZ * Ca0 p) +
              (I * (k : ℂ)) • (Cb0 p * sigmaZ * Ca12 p) +
              ((p.θa12 ^ 2 / 4 : ℝ) : ℂ) • G0 p
          = (((-(k ^ 2 / 2) : ℝ) : ℂ) • G0 p + ((-(k ^ 2 / 2) : ℝ) : ℂ) • G0 p +
              (-(k ^ 2 : ℝ) : ℂ) • (-Kmat p * (G0 p * Kmat p))) +
            (((-(p.θa12 ^ 2 / 8) : ℝ) : ℂ) • G0 p + ((-(p.θa12 ^ 2 / 8) : ℝ) : ℂ) • G0 p +
              ((p.θa12 ^ 2 / 4 : ℝ) : ℂ) • G0 p) +
            ((I * (k : ℂ)) • (-Kmat p * -(Cb0 p * Ca12 p)) +
              (I * (k : ℂ)) • (-Kmat p * (Cb0 p * Ca12 p))) +
            (I * (k : ℂ)) • (Cb0 p * sigmaZ * Ca12 p + Cb12 p * sigmaZ * Ca0 p) := by
              rw [smul_add]; abel
        _ = (I * (k : ℂ)) • (Cb0 p * sigmaZ * Ca12 p + Cb12 p * sigmaZ * Ca0 p) := by
              rw [hk2_cancel, h0_cancel, hk1_cancel, zero_add, zero_add, zero_add]
    rw [hG1_simp, Matrix.mul_smul, Matrix.mul_add]
    congr 1
    have ht1 : G0 p * (Cb0 p * sigmaZ * Ca12 p) =
        (-(I * (p.θa12 : ℂ) / 2)) • (Kmat p * JaMat p) := by
      rw [Ca12, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc (Cb0 p * sigmaZ), hK,
        ← Matrix.mul_assoc (G0 p), ← Matrix.mul_assoc (G0 p), hG02, one_mul]
    have ht2 : G0 p * (Cb12 p * sigmaZ * Ca0 p) =
        -((-(I * (p.θa12 : ℂ) / 2)) • (JaMat p * Kmat p)) := by
      rw [hCb12_mul, neg_mul, neg_mul, mul_neg, Ca12]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      have hinner : G0 p * (Cb0 p * (Ca0 p * (JaMat p * ((Ca0 p)ᴴ * (sigmaZ * Ca0 p))))) =
          JaMat p * Kmat p := by
        rw [← Matrix.mul_assoc (Cb0 p) (Ca0 p), ← G0, ← Matrix.mul_assoc (G0 p) (G0 p), hG02,
          one_mul, ← Matrix.mul_assoc (Ca0 p)ᴴ, ← Kmat]
      rw [hinner]
    rw [ht1, ht2, ← sub_eq_add_neg, ← smul_sub]
  rw [hU1, hG0G1, smul_smul, smul_smul, smul_smul]
  have hcomm_KJ : Kmat p * JaMat p - JaMat p * Kmat p =
      (-(2 * I)) • (((Real.cos p.φa * Real.cos p.θa0 : ℝ) : ℂ) • sigmaX -
        ((Real.sin p.φa * Real.cos p.θa0 : ℝ) : ℂ) • sigmaY +
        (Real.sin p.θa0 : ℂ) • sigmaZ) := by
    rw [Kmat_eq, JaMat_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.mul_apply, sigmaX_entries, sigmaY_entries, sigmaZ_entries, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, sub_zero, zero_sub,
        Complex.ofReal_mul]
    · have hcs : (Real.cos p.φa : ℂ) ^ 2 + (Real.sin p.φa : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq p.φa
      linear_combination -2 * I * (Real.sin p.θa0 : ℂ) * hcs
    · linear_combination 2 * (Real.cos p.θa0 : ℂ) * (Real.sin p.φa : ℂ) * I_sq
    · linear_combination -2 * (Real.cos p.θa0 : ℂ) * (Real.sin p.φa : ℂ) * I_sq
    · have hcs : (Real.cos p.φa : ℂ) ^ 2 + (Real.sin p.φa : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq p.φa
      linear_combination 2 * I * (Real.sin p.θa0 : ℂ) * hcs
  rw [hcomm_KJ, smul_smul]
  congr 1
  push_cast
  calc I / 2 * 2 * (I * (k : ℂ)) * -(I * (p.θa12 : ℂ) / 2) * -(2 * I)
      = (I ^ 2) ^ 2 * ((p.θa12 : ℂ) * (k : ℂ)) := by ring
    _ = (p.θa12 : ℂ) * (k : ℂ) := by rw [I_sq]; ring

end Papers.arxiv_2212_13859
