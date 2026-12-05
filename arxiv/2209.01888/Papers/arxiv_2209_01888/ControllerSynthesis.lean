module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerald Gebhardt, Hamideh Saadabadi, Herbert
   Werner, "Event-Triggered l2-Optimal Formation Control with State-Estimation for Agents
   Modeled as LPV Systems", arXiv:2209.01888 (v1), https://arxiv.org/abs/2209.01888. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01888.PlantAndNetwork
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import PaperLib.Optimization.Conic.Dualization

/-!
# Single-Agent Synthesis LMI, Controller Extraction, and Convexity over Eigenvalues and Polytope

This module formalizes Section IV (Assumption 1, synthesis LMI eqs. `e:M4i1`–`e:M4i3`, and
controller extraction) and the algebraic/convexity steps of the Appendix proof of Theorem 1 in
Gebhardt, Saadabadi, and Werner (`arXiv:2209.01888v1`):

1. **Homogeneous scheduling and single-agent modal system matrices**:
   - `IsHomogeneousScheduling`: all agents share a common scheduling parameter vector at every
     step $k$.
   - Single-agent modal system matrices (`modeAOL`, `modeBF`, `modeBe`, `modeBf`, `modeCeta`,
     `modeDetae`, `modeDetaf`, `modeCz`, `modeF`, `modeACL`) parameterized by simplex coordinates
     $\alpha$ and Laplacian eigenvalue $\lambda$.
2. **Synthesis LMI blocks, controller extraction, and slack invertibility**:
   - Block-diagonal slack matrix `slackG`, lifted gain `liftGainK`, synthesis LMI blocks
     (`synthesisLMITopLeft`, `synthesisLMIBotLeft`, `synthesisLMIBotRight`, `synthesisLMIMatrix`),
     gain-scheduled controller extraction `controllerOfLMI`
     ($[F_x^l \; F_\zeta^l] = K_1^l (G_1^l)^{-1}$), and slack invertibility
     `isUnit_slackG_of_synthesisLMI`, `isUnit_G1_of_synthesisLMI`, and
     `posDef_topLeft_of_synthesisLMIMatrix`.
3. **Schur complement dissipation step and convexity in $\lambda$ and $\alpha$**:
   - `SynthesisLMICertificate` (with vertex-indexed slack blocks $G_1^l, G_2^l$ and common control
     input matrix $B_u^l = B_{u0}$), extreme-eigenvalue-to-interval positive-definiteness
     `synthesisLMIMatrix_vertex_posDef_of_certificate`, and the polytopic single-mode quadratic
     dissipation step `mode_dissipation_of_synthesisLMIMatrix`.

## Main declarations

- `IsHomogeneousScheduling`, `AgentStateIdx`, `AgentInnerIdx`, `AgentExogIdx`, `LMIInputIdx`,
  `LMIOutputIdx`.
- `modeAOL`, `modeBF`, `modeBe`, `modeBf`, `modeCeta`, `modeDetae`, `modeDetaf`, `modeCz`,
  `modeF`, `modeACL`, `slackG`, `liftGainK`.
- `synthesisLMITopLeft`, `synthesisLMIBotLeft`, `synthesisLMIBotRight`, `synthesisLMIMatrix`,
  `controllerOfLMI`, `isUnit_slackG_of_synthesisLMI`, `isUnit_G1_of_synthesisLMI`,
  `posDef_topLeft_of_synthesisLMIMatrix`.
- `SynthesisLMICertificate`, `synthesisLMIMatrix_vertex_posDef_of_certificate`,
  `mode_dissipation_of_synthesisLMIMatrix`, `modeTransition_mulVec`,
  `exists_strict_mode_dissipation_of_certificate`, `sigma_mul_lamMax_sq_lt_one_of_certificate`,
  `synthesisLMIMatrix_scalar_posDef`.

## Source correspondence

Corresponds to `sample.tex` (`arXiv:2209.01888v1`), Section IV
(lines 602–695) and Appendix (`Proof of Theorem 1`, lines 1152–1268).

## Formalization Notes

See `README.md#formalization-notes` for the common-$B_u$ synthesis hypothesis (`Bu_const`)
required for polytopic convexity of the closed-loop transition across simplex coordinates.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2209_01888

/-! ### 1. Homogeneous Scheduling and Single-Agent Synthesis LMI -/

section SynthesisLMI

/-- Homogeneous scheduling assumption: at every step $k$, all agents $u, v \in V$ share the same
polytopic scheduling coordinates $\alpha_k^u = \alpha_k^v$. -/
def IsHomogeneousScheduling {V : Type*} {s : ℕ} (α : ℕ → V → Fin s → ℝ) : Prop :=
  ∀ k u v, α k u = α k v

/-- Definitional unfolding of `IsHomogeneousScheduling`. -/
theorem isHomogeneousScheduling_def {V : Type*} {s : ℕ} (α : ℕ → V → Fin s → ℝ) :
    IsHomogeneousScheduling α ↔ ∀ k u v, α k u = α k v :=
  by rfl

/-- Single-agent augmented state index type `Fin nx ⊕ Fin ny ⊕ Fin ny`. -/
abbrev AgentStateIdx (nx ny : ℕ) :=
  Fin nx ⊕ Fin ny ⊕ Fin ny

/-- Single-agent inner state-integrator index type `Fin nx ⊕ Fin ny`. -/
abbrev AgentInnerIdx (nx ny : ℕ) :=
  Fin nx ⊕ Fin ny

/-- Single-agent exogenous input index type `Fin ny ⊕ Fin nw`. -/
abbrev AgentExogIdx (ny nw : ℕ) :=
  Fin ny ⊕ Fin nw

/-- Synthesis LMI input block index type `AgentStateIdx nx ny ⊕ Fin ny ⊕ AgentExogIdx ny nw`. -/
abbrev LMIInputIdx (nx ny nw : ℕ) :=
  AgentStateIdx nx ny ⊕ Fin ny ⊕ AgentExogIdx ny nw

/-- Synthesis LMI output block index type `AgentStateIdx nx ny ⊕ Fin ny ⊕ Fin ny`. -/
abbrev LMIOutputIdx (nx ny : ℕ) :=
  AgentStateIdx nx ny ⊕ Fin ny ⊕ Fin ny

/-- Single-agent open-loop state matrix $A_{\mathrm{OL}}(\alpha, \lambda)$ at Laplacian eigenvalue
$\lambda$. -/
def modeAOL {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : Fin s → ℝ) (αz βz lam : ℝ) :
    Matrix (AgentStateIdx nx ny) (AgentStateIdx nx ny) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl i, Sum.inl j => plant.evalA α i j
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr (Sum.inl i), Sum.inl j => (-lam • plant.evalCy α) i j
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => (1 : Matrix (Fin ny) (Fin ny) ℝ) i j
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
    | Sum.inr (Sum.inr i), Sum.inl j => (-βz • plant.evalCy α) i j
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) =>
        ((-αz) • (1 : Matrix (Fin ny) (Fin ny) ℝ)) i j

/-- Single-agent control input matrix $B_F(\alpha) = [B_u(\alpha)^\top \;\; 0 \;\; 0]^\top$. -/
def modeBF {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : Fin s → ℝ) :
    Matrix (AgentStateIdx nx ny) (Fin nu) ℝ :=
  Matrix.of fun r c ↦ match r with
    | Sum.inl i => plant.evalBu α i c
    | Sum.inr _ => 0

/-- Single-agent estimation-error input matrix $B_e(\lambda) = [0 \;\; -\lambda I \;\; 0]^\top$. -/
def modeBe (nx ny : ℕ) (lam : ℝ) :
    Matrix (AgentStateIdx nx ny) (Fin ny) ℝ :=
  Matrix.of fun r c ↦ match r with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl i) => (-lam • (1 : Matrix (Fin ny) (Fin ny) ℝ)) i c
    | Sum.inr (Sum.inr _) => 0

/-- Single-agent exogenous input matrix $B_f(\alpha, \lambda)$. -/
def modeBf {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : Fin s → ℝ) (βz lam : ℝ) :
    Matrix (AgentStateIdx nx ny) (AgentExogIdx ny nw) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inl i, Sum.inr j => plant.evalBw α i j
    | Sum.inr (Sum.inl i), Sum.inl j => (lam • (1 : Matrix (Fin ny) (Fin ny) ℝ)) i j
    | Sum.inr (Sum.inl _), Sum.inr _ => 0
    | Sum.inr (Sum.inr i), Sum.inl j => (βz • (1 : Matrix (Fin ny) (Fin ny) ℝ)) i j
    | Sum.inr (Sum.inr _), Sum.inr _ => 0

/-- Single-agent estimated formation error output matrix
$C_{\hat{\eta}}(\alpha, \lambda) = [-\lambda C_y(\alpha) \;\; 0 \;\; 0]$. -/
def modeCeta {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : Fin s → ℝ) (lam : ℝ) :
    Matrix (Fin ny) (AgentStateIdx nx ny) ℝ :=
  Matrix.of fun r c ↦ match c with
    | Sum.inl j => (-lam • plant.evalCy α) r j
    | Sum.inr _ => 0

/-- Single-agent estimation-error feedthrough $D_{\hat{\eta}e}(\lambda) = -\lambda I_{n_y}$. -/
def modeDetae (ny : ℕ) (lam : ℝ) : Matrix (Fin ny) (Fin ny) ℝ :=
  -lam • (1 : Matrix (Fin ny) (Fin ny) ℝ)

/-- Single-agent exogenous feedthrough $D_{\hat{\eta}f}(\lambda) = [\lambda I_{n_y} \;\; 0]$. -/
def modeDetaf (ny nw : ℕ) (lam : ℝ) : Matrix (Fin ny) (AgentExogIdx ny nw) ℝ :=
  Matrix.of fun r c ↦ match c with
    | Sum.inl j => (lam • (1 : Matrix (Fin ny) (Fin ny) ℝ)) r j
    | Sum.inr _ => 0

/-- Single-agent performance output matrix $C_z(\lambda) = [0 \;\; 0 \;\; \lambda I_{n_y}]$. -/
def modeCz (nx ny : ℕ) (lam : ℝ) : Matrix (Fin ny) (AgentStateIdx nx ny) ℝ :=
  Matrix.of fun r c ↦ match c with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr j) => (lam • (1 : Matrix (Fin ny) (Fin ny) ℝ)) r j

/-- Single-agent scheduled feedback matrix
$F(\alpha) = [F_x(\alpha) \;\; F_\zeta(\alpha) \;\; 0]$. -/
def modeF {nx nu ny s : ℕ}
    (ctrl : GainScheduledController nx nu ny s) (α : Fin s → ℝ) :
    Matrix (Fin nu) (AgentStateIdx nx ny) ℝ :=
  Matrix.of fun r c ↦ match c with
    | Sum.inl j => ctrl.evalFx α r j
    | Sum.inr (Sum.inl j) => ctrl.evalFzeta α r j
    | Sum.inr (Sum.inr _) => 0

/-- Single-agent closed-loop state matrix
$A_{\mathrm{CL}}(\alpha, \lambda) = A_{\mathrm{OL}}(\alpha, \lambda) +
B_F(\alpha) F(\alpha)$. -/
def modeACL {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s) (α : Fin s → ℝ) (αz βz lam : ℝ) :
    Matrix (AgentStateIdx nx ny) (AgentStateIdx nx ny) ℝ :=
  modeAOL plant α αz βz lam + modeBF plant α * modeF ctrl α

/-- Block-diagonal slack matrix $G = \mathrm{diag}(G_1, G_2)$ on `AgentStateIdx nx ny`. -/
def slackG {nx ny : ℕ}
    (G1 : Matrix (AgentInnerIdx nx ny) (AgentInnerIdx nx ny) ℝ)
    (G2 : Matrix (Fin ny) (Fin ny) ℝ) :
    Matrix (AgentStateIdx nx ny) (AgentStateIdx nx ny) ℝ :=
  Matrix.reindex (Equiv.sumAssoc (Fin nx) (Fin ny) (Fin ny))
    (Equiv.sumAssoc (Fin nx) (Fin ny) (Fin ny)) (Matrix.fromBlocks G1 0 0 G2)

/-- Lifted gain matrix $K = [K_1 \;\; 0_{n_u \times n_y}]$ on `AgentStateIdx nx ny`. -/
def liftGainK {nx nu ny : ℕ}
    (K1 : Matrix (Fin nu) (AgentInnerIdx nx ny) ℝ) :
    Matrix (Fin nu) (AgentStateIdx nx ny) ℝ :=
  Matrix.of fun r c ↦ match c with
    | Sum.inl j => K1 r (Sum.inl j)
    | Sum.inr (Sum.inl j) => K1 r (Sum.inr j)
    | Sum.inr (Sum.inr _) => 0

/-- Top-left block $\mathrm{diag}(G^\top + G - S, I_{n_y}, t I_{n_f})$ of the single-agent
synthesis LMI. -/
def synthesisLMITopLeft {nx ny nw : ℕ}
    (S G : Matrix (AgentStateIdx nx ny) (AgentStateIdx nx ny) ℝ) (t : ℝ) :
    Matrix (LMIInputIdx nx ny nw) (LMIInputIdx nx ny nw) ℝ :=
  Matrix.fromBlocks (Gᵀ + G - S) 0 0
    (Matrix.fromBlocks (1 : Matrix (Fin ny) (Fin ny) ℝ) 0 0
      (t • (1 : Matrix (AgentExogIdx ny nw) (AgentExogIdx ny nw) ℝ)))

/-- Bottom-left block of the single-agent synthesis LMI. -/
def synthesisLMIBotLeft {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : Fin s → ℝ) (αz βz lam : ℝ)
    (G : Matrix (AgentStateIdx nx ny) (AgentStateIdx nx ny) ℝ)
    (K : Matrix (Fin nu) (AgentStateIdx nx ny) ℝ) :
    Matrix (LMIOutputIdx nx ny) (LMIInputIdx nx ny nw) ℝ :=
  Matrix.fromBlocks
    (modeAOL plant α αz βz lam * G + modeBF plant α * K)
    (Matrix.of fun r c ↦ Sum.elim (modeBe nx ny lam r) (modeBf plant α βz lam r) c)
    (Matrix.of fun r c ↦
      Sum.elim (fun i ↦ (modeCeta plant α lam * G) i c)
        (fun i ↦ (modeCz nx ny lam * G) i c) r)
    (Matrix.fromBlocks (modeDetae ny lam) (modeDetaf ny nw lam) 0 0)

/-- Bottom-right block $\mathrm{diag}(S, \sigma_x I_{n_y}, I_{n_y})$ of the single-agent
synthesis LMI. -/
def synthesisLMIBotRight {nx ny : ℕ}
    (S : Matrix (AgentStateIdx nx ny) (AgentStateIdx nx ny) ℝ) (σx : ℝ) :
    Matrix (LMIOutputIdx nx ny) (LMIOutputIdx nx ny) ℝ :=
  Matrix.fromBlocks S 0 0
    (Matrix.fromBlocks (σx • (1 : Matrix (Fin ny) (Fin ny) ℝ)) 0 0
      (1 : Matrix (Fin ny) (Fin ny) ℝ))

/-- Full symmetric $2 \times 2$ block matrix for the single-agent synthesis LMI. -/
def synthesisLMIMatrix {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : Fin s → ℝ) (αz βz lam : ℝ)
    (S G : Matrix (AgentStateIdx nx ny) (AgentStateIdx nx ny) ℝ)
    (K : Matrix (Fin nu) (AgentStateIdx nx ny) ℝ) (t σx : ℝ) :
    Matrix (LMIInputIdx nx ny nw ⊕ LMIOutputIdx nx ny)
      (LMIInputIdx nx ny nw ⊕ LMIOutputIdx nx ny) ℝ :=
  let topLeft := synthesisLMITopLeft S G t
  let botLeft := synthesisLMIBotLeft plant α αz βz lam G K
  let botRight := synthesisLMIBotRight S σx
  Matrix.fromBlocks topLeft botLeftᵀ botLeft botRight

/-- Gain-scheduled controller extraction $[F_x^l \;\; F_\zeta^l] = K_1^l (G_1^l)^{-1}$ from
vertex-indexed synthesis LMI variables. -/
noncomputable def controllerOfLMI {nx nu ny s : ℕ}
    (G1 : Fin s → Matrix (AgentInnerIdx nx ny) (AgentInnerIdx nx ny) ℝ)
    (K1 : Fin s → Matrix (Fin nu) (AgentInnerIdx nx ny) ℝ) :
    GainScheduledController nx nu ny s where
  Fx := fun l ↦ Matrix.of fun i j ↦ (K1 l * (G1 l)⁻¹) i (Sum.inl j)
  Fzeta := fun l ↦ Matrix.of fun i j ↦ (K1 l * (G1 l)⁻¹) i (Sum.inr j)

/-- Invertibility of $G = \mathrm{diag}(G_1, G_2)$ from $S > 0$ and $G^\top + G - S > 0$. -/
theorem isUnit_slackG_of_synthesisLMI {nx ny : ℕ}
    {S : Matrix (AgentStateIdx nx ny) (AgentStateIdx nx ny) ℝ}
    {G1 : Matrix (AgentInnerIdx nx ny) (AgentInnerIdx nx ny) ℝ}
    {G2 : Matrix (Fin ny) (Fin ny) ℝ}
    (hS : S.PosDef)
    (hSub : ((slackG G1 G2)ᵀ + slackG G1 G2 - S).PosDef) :
    IsUnit (slackG G1 G2) :=
  Matrix.isUnit_of_posDef_add_transpose_sub hS hSub

/-- Invertibility of $G_1$ from $S > 0$ and $G^\top + G - S > 0$ for $G = \mathrm{diag}(G_1, G_2)$.
-/
theorem isUnit_G1_of_synthesisLMI {nx ny : ℕ}
    {S : Matrix (AgentStateIdx nx ny) (AgentStateIdx nx ny) ℝ}
    {G1 : Matrix (AgentInnerIdx nx ny) (AgentInnerIdx nx ny) ℝ}
    {G2 : Matrix (Fin ny) (Fin ny) ℝ}
    (hS : S.PosDef)
    (hSub : ((slackG G1 G2)ᵀ + slackG G1 G2 - S).PosDef) :
    IsUnit G1 := by
  have hG : IsUnit (slackG G1 G2) := isUnit_slackG_of_synthesisLMI hS hSub
  rw [Matrix.isUnit_iff_isUnit_det] at hG ⊢
  have hdet : (slackG G1 G2).det = G1.det * G2.det := by
    rw [slackG, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
  rw [hdet] at hG
  exact isUnit_of_mul_isUnit_left hG

/-- Positive definiteness of the $(1, 1)$ block $G^\top + G - S$ extracted from a positive-definite
synthesis LMI matrix. -/
theorem posDef_topLeft_of_synthesisLMIMatrix {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s} {α : Fin s → ℝ} {αz βz lam : ℝ}
    {S G : Matrix (AgentStateIdx nx ny) (AgentStateIdx nx ny) ℝ}
    {K : Matrix (Fin nu) (AgentStateIdx nx ny) ℝ} {t σx : ℝ}
    (hM : (synthesisLMIMatrix plant α αz βz lam S G K t σx).PosDef) :
    (Gᵀ + G - S).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun ψ hψ ↦ ?_⟩
  · ext i j
    have hij := hM.isHermitian.apply (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j))
    simpa [synthesisLMIMatrix, synthesisLMITopLeft] using hij
  · let ξ : LMIInputIdx nx ny nw ⊕ LMIOutputIdx nx ny → ℝ :=
      Sum.elim (Sum.elim ψ (Sum.elim 0 0)) (Sum.elim 0 (Sum.elim 0 0))
    have hξ : ξ ≠ 0 := by
      intro h0
      apply hψ
      ext i
      exact congr_fun h0 (Sum.inl (Sum.inl i))
    have hpos := hM.dotProduct_mulVec_pos hξ
    simpa [ξ, synthesisLMIMatrix, synthesisLMITopLeft, Matrix.dotProduct_mulVec_fromBlocks]
      using hpos

private lemma modeF_controllerOfLMI_single_mul_slackG {nx nu ny s : ℕ}
    {G1 : Fin s → Matrix (AgentInnerIdx nx ny) (AgentInnerIdx nx ny) ℝ}
    {l : Fin s} (hG1 : IsUnit (G1 l))
    (G2 : Matrix (Fin ny) (Fin ny) ℝ)
    (K1 : Fin s → Matrix (Fin nu) (AgentInnerIdx nx ny) ℝ) :
    modeF (controllerOfLMI G1 K1) (Pi.single l 1) * slackG (G1 l) G2 = liftGainK (K1 l) := by
  let instG1 := hG1.invertible
  have hmulG1 : (K1 l * (G1 l)⁻¹) * G1 l = K1 l := by
    rw [Matrix.mul_assoc, ← Matrix.invOf_eq_nonsing_inv, invOf_mul_self, Matrix.mul_one]
  have hF : modeF (controllerOfLMI G1 K1) (Pi.single l 1) =
      Matrix.of fun r c ↦ match c with
        | Sum.inl j => (K1 l * (G1 l)⁻¹) r (Sum.inl j)
        | Sum.inr (Sum.inl j) => (K1 l * (G1 l)⁻¹) r (Sum.inr j)
        | Sum.inr (Sum.inr _) => 0 := by
    ext r c
    rcases c with j | (j | j)
    · rw [modeF, Matrix.of_apply, GainScheduledController.evalFx_single]; rfl
    · rw [modeF, Matrix.of_apply, GainScheduledController.evalFzeta_single]; rfl
    · rfl
  rw [hF]
  ext i c
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases c with j | (j | j)
  · have hcol := congr_fun (congr_fun hmulG1 i) (Sum.inl j)
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at hcol
    simpa [slackG, liftGainK] using hcol
  · have hcol := congr_fun (congr_fun hmulG1 i) (Sum.inr j)
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at hcol
    simpa [slackG, liftGainK] using hcol
  · simp [slackG, liftGainK]

private lemma synthesisLMITopLeft_dotProduct_mulVec {nx ny nw : ℕ}
    (S G : Matrix (AgentStateIdx nx ny) (AgentStateIdx nx ny) ℝ) (t : ℝ)
    (ψ : AgentStateIdx nx ny → ℝ) (e : Fin ny → ℝ) (f : AgentExogIdx ny nw → ℝ) :
    (Sum.elim ψ (Sum.elim e f)) ⬝ᵥ
        (synthesisLMITopLeft S G t *ᵥ Sum.elim ψ (Sum.elim e f)) =
      ψ ⬝ᵥ ((Gᵀ + G - S) *ᵥ ψ) + e ⬝ᵥ e + t * (f ⬝ᵥ f) := by
  simp only [synthesisLMITopLeft, Matrix.dotProduct_mulVec_fromBlocks, Matrix.zero_mulVec,
    dotProduct_zero, add_zero, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  ring

private lemma synthesisLMIBotLeft_mulVec {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : Fin s → ℝ) (αz βz lam : ℝ)
    (G : Matrix (AgentStateIdx nx ny) (AgentStateIdx nx ny) ℝ)
    (K : Matrix (Fin nu) (AgentStateIdx nx ny) ℝ)
    (ψ : AgentStateIdx nx ny → ℝ) (e : Fin ny → ℝ) (f : AgentExogIdx ny nw → ℝ) :
    synthesisLMIBotLeft plant α αz βz lam G K *ᵥ Sum.elim ψ (Sum.elim e f) =
      Sum.elim
        ((modeAOL plant α αz βz lam * G + modeBF plant α * K) *ᵥ ψ +
          modeBe nx ny lam *ᵥ e + modeBf plant α βz lam *ᵥ f)
        (Sum.elim
          ((modeCeta plant α lam * G) *ᵥ ψ + modeDetae ny lam *ᵥ e +
            modeDetaf ny nw lam *ᵥ f)
          ((modeCz nx ny lam * G) *ᵥ ψ)) := by
  ext r
  rcases r with r | (r | r)
  · simp [synthesisLMIBotLeft, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_assoc]
  · simp [synthesisLMIBotLeft, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_assoc]
  · simp [synthesisLMIBotLeft, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma inv_fromBlocks_diag {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m ℝ} {D : Matrix n n ℝ}
    (hA : IsUnit A) (hD : IsUnit D) :
    (Matrix.fromBlocks A (0 : Matrix m n ℝ) 0 D)⁻¹ =
      Matrix.fromBlocks A⁻¹ 0 0 D⁻¹ := by
  let instA := hA.invertible
  let instD := hD.invertible
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.fromBlocks_multiply]
  simp [← Matrix.invOf_eq_nonsing_inv, Matrix.fromBlocks_one]

private lemma synthesisLMIBotRight_posDef {nx ny : ℕ}
    {S : Matrix (AgentStateIdx nx ny) (AgentStateIdx nx ny) ℝ} (hS : S.PosDef)
    {σx : ℝ} (hσx : 0 < σx) :
    (synthesisLMIBotRight S σx).PosDef := by
  have h1 : (1 : Matrix (Fin ny) (Fin ny) ℝ).PosDef := Matrix.PosDef.one
  have h2 : (σx • (1 : Matrix (Fin ny) (Fin ny) ℝ)).PosDef := h1.smul hσx
  have h22 : (Matrix.fromBlocks (σx • (1 : Matrix (Fin ny) (Fin ny) ℝ))
      (0 : Matrix (Fin ny) (Fin ny) ℝ)
      (0 : Matrix (Fin ny) (Fin ny) ℝ)ᵀ
      (1 : Matrix (Fin ny) (Fin ny) ℝ)).PosDef := by
    rw [Matrix.fromBlocks_posDef_iff_of_posDef₂₂ _ _ h1]
    simpa using h2
  have h22' : (Matrix.fromBlocks (σx • (1 : Matrix (Fin ny) (Fin ny) ℝ)) 0 0
      (1 : Matrix (Fin ny) (Fin ny) ℝ)).PosDef := by simpa using h22
  have hfull : (Matrix.fromBlocks S 0 (0 : Matrix _ _ ℝ)ᵀ
      (Matrix.fromBlocks (σx • (1 : Matrix (Fin ny) (Fin ny) ℝ)) 0 0
        (1 : Matrix (Fin ny) (Fin ny) ℝ))).PosDef := by
    rw [Matrix.fromBlocks_posDef_iff_of_posDef₂₂ _ _ h22']
    simpa using hS
  simpa [synthesisLMIBotRight] using hfull

private lemma synthesisLMIBotRight_inv_dotProduct_mulVec {nx ny : ℕ}
    {S : Matrix (AgentStateIdx nx ny) (AgentStateIdx nx ny) ℝ} (hS : S.PosDef)
    {σx : ℝ} (hσx : 0 < σx)
    (ψ' : AgentStateIdx nx ny → ℝ) (η z : Fin ny → ℝ) :
    (Sum.elim ψ' (Sum.elim η z)) ⬝ᵥ
        ((synthesisLMIBotRight S σx)⁻¹ *ᵥ Sum.elim ψ' (Sum.elim η z)) =
      ψ' ⬝ᵥ (S⁻¹ *ᵥ ψ') + σx⁻¹ * (η ⬝ᵥ η) + z ⬝ᵥ z := by
  have h1 : IsUnit (1 : Matrix (Fin ny) (Fin ny) ℝ) := isUnit_one
  have h2 : IsUnit (σx • (1 : Matrix (Fin ny) (Fin ny) ℝ)) :=
    (Matrix.PosDef.one.smul hσx).isUnit
  have h22 : IsUnit (Matrix.fromBlocks (σx • (1 : Matrix (Fin ny) (Fin ny) ℝ)) 0 0
      (1 : Matrix (Fin ny) (Fin ny) ℝ)) := by
    have hp : (Matrix.fromBlocks (σx • (1 : Matrix (Fin ny) (Fin ny) ℝ))
        (0 : Matrix (Fin ny) (Fin ny) ℝ) (0 : Matrix (Fin ny) (Fin ny) ℝ)ᵀ
        (1 : Matrix (Fin ny) (Fin ny) ℝ)).PosDef := by
      rw [Matrix.fromBlocks_posDef_iff_of_posDef₂₂ _ _ Matrix.PosDef.one]
      simpa using Matrix.PosDef.one.smul hσx
    exact (by simpa using hp : (Matrix.fromBlocks _ 0 0 _).PosDef).isUnit
  have hsmul_inv : (σx • (1 : Matrix (Fin ny) (Fin ny) ℝ))⁻¹ =
      σx⁻¹ • (1 : Matrix (Fin ny) (Fin ny) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ hσx.ne', one_smul]
  have hinv22 : (Matrix.fromBlocks (σx • (1 : Matrix (Fin ny) (Fin ny) ℝ)) 0 0
      (1 : Matrix (Fin ny) (Fin ny) ℝ))⁻¹ =
      Matrix.fromBlocks (σx⁻¹ • (1 : Matrix (Fin ny) (Fin ny) ℝ)) 0 0
        (1 : Matrix (Fin ny) (Fin ny) ℝ) := by
    rw [inv_fromBlocks_diag h2 h1, hsmul_inv, inv_one]
  rw [synthesisLMIBotRight, inv_fromBlocks_diag hS.isUnit h22, hinv22]
  simp only [Matrix.dotProduct_mulVec_fromBlocks, Matrix.zero_mulVec, dotProduct_zero, add_zero,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  ring

private lemma modeAOL_affine_lam {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : Fin s → ℝ)
    (αz βz lam₀ lam₁ c : ℝ) :
    modeAOL plant α αz βz (lam₀ + c * (lam₁ - lam₀)) =
      modeAOL plant α αz βz lam₀ +
        c • (modeAOL plant α αz βz lam₁ - modeAOL plant α αz βz lam₀) := by
  ext r col
  rcases r with r | (r | r) <;> rcases col with col | (col | col) <;>
    simp only [modeAOL, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.one_apply, smul_eq_mul] <;> ring

private lemma add_fromBlocks {m₁ m₂ n₁ n₂ : Type*}
    (A₁ A₂ : Matrix m₁ n₁ ℝ) (B₁ B₂ : Matrix m₁ n₂ ℝ)
    (C₁ C₂ : Matrix m₂ n₁ ℝ) (D₁ D₂ : Matrix m₂ n₂ ℝ) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ + Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext r c
  rcases r with r | r <;> rcases c with c | c <;> simp

private lemma sub_fromBlocks {m₁ m₂ n₁ n₂ : Type*}
    (A₁ A₂ : Matrix m₁ n₁ ℝ) (B₁ B₂ : Matrix m₁ n₂ ℝ)
    (C₁ C₂ : Matrix m₂ n₁ ℝ) (D₁ D₂ : Matrix m₂ n₂ ℝ) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext r c
  rcases r with r | r <;> rcases c with c | c <;> simp

private lemma smul_fromBlocks {m₁ m₂ n₁ n₂ : Type*} (k : ℝ)
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₁ n₂ ℝ)
    (C : Matrix m₂ n₁ ℝ) (D : Matrix m₂ n₂ ℝ) :
    k • Matrix.fromBlocks A B C D =
      Matrix.fromBlocks (k • A) (k • B) (k • C) (k • D) := by
  ext r c
  rcases r with r | r <;> rcases c with c | c <;> simp

private lemma sum_fromBlocks {m₁ m₂ n₁ n₂ : Type*} {s : ℕ}
    (A : Fin s → Matrix m₁ n₁ ℝ) (B : Fin s → Matrix m₁ n₂ ℝ)
    (C : Fin s → Matrix m₂ n₁ ℝ) (D : Fin s → Matrix m₂ n₂ ℝ) :
    (∑ l : Fin s, Matrix.fromBlocks (A l) (B l) (C l) (D l)) =
      Matrix.fromBlocks (∑ l, A l) (∑ l, B l) (∑ l, C l) (∑ l, D l) := by
  ext r c
  rcases r with r | r <;> rcases c with c | c <;> simp [Matrix.sum_apply]

private lemma modeCeta_affine_lam {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : Fin s → ℝ)
    (lam₀ lam₁ c : ℝ) :
    modeCeta plant α (lam₀ + c * (lam₁ - lam₀)) =
      modeCeta plant α lam₀ +
        c • (modeCeta plant α lam₁ - modeCeta plant α lam₀) := by
  ext r col
  rcases col with col | col <;>
    simp only [modeCeta, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul] <;> ring

private lemma modeCz_affine_lam {nx ny : ℕ} (lam₀ lam₁ c : ℝ) :
    modeCz nx ny (lam₀ + c * (lam₁ - lam₀)) =
      modeCz nx ny lam₀ + c • (modeCz nx ny lam₁ - modeCz nx ny lam₀) := by
  ext r col
  rcases col with col | (col | col) <;>
    simp only [modeCz, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.one_apply, smul_eq_mul]
  · ring
  · ring
  · by_cases h : r = col <;> simp [h]

private lemma synthesisLMIBotLeft_affine_lam {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : Fin s → ℝ)
    (αz βz lam₀ lam₁ c : ℝ)
    (G : Matrix (AgentStateIdx nx ny) (AgentStateIdx nx ny) ℝ)
    (K : Matrix (Fin nu) (AgentStateIdx nx ny) ℝ) :
    synthesisLMIBotLeft plant α αz βz (lam₀ + c * (lam₁ - lam₀)) G K =
      synthesisLMIBotLeft plant α αz βz lam₀ G K +
        c • (synthesisLMIBotLeft plant α αz βz lam₁ G K -
          synthesisLMIBotLeft plant α αz βz lam₀ G K) := by
  dsimp only [synthesisLMIBotLeft]
  rw [sub_fromBlocks, smul_fromBlocks, add_fromBlocks]
  congr 1
  · rw [modeAOL_affine_lam, Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul]
    ext r col
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · ext r col
    rcases r with r | (r | r) <;> rcases col with col | (col | col) <;>
      simp only [modeBe, modeBf, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.one_apply, Sum.elim_inl, Sum.elim_inr, smul_eq_mul] <;> ring
  · rw [modeCeta_affine_lam, modeCz_affine_lam,
      Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul,
      Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul]
    ext r col
    rcases r with r | r <;>
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr, smul_eq_mul]
  · rw [sub_fromBlocks, smul_fromBlocks, add_fromBlocks]
    congr 1
    · ext r col
      by_cases h : r = col
      · simp [modeDetae, h]; ring
      · simp [modeDetae, h]
    · ext r col
      rcases col with col | col
      · by_cases h : r = col <;> simp [modeDetaf, h]
      · simp [modeDetaf]
    · ext r col; simp
    · ext r col; simp

private lemma synthesisLMIMatrix_affine_lam {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : Fin s → ℝ)
    (αz βz lam₀ lam₁ c : ℝ)
    (S G : Matrix (AgentStateIdx nx ny) (AgentStateIdx nx ny) ℝ)
    (K : Matrix (Fin nu) (AgentStateIdx nx ny) ℝ) (t σx : ℝ) :
    synthesisLMIMatrix plant α αz βz (lam₀ + c * (lam₁ - lam₀)) S G K t σx =
      synthesisLMIMatrix plant α αz βz lam₀ S G K t σx +
        c • (synthesisLMIMatrix plant α αz βz lam₁ S G K t σx -
          synthesisLMIMatrix plant α αz βz lam₀ S G K t σx) := by
  dsimp only [synthesisLMIMatrix]
  rw [synthesisLMIBotLeft_affine_lam, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_sub, sub_fromBlocks, smul_fromBlocks, add_fromBlocks]
  congr 1
  · ext r col; simp
  · ext r col; simp

private lemma evalBu_const_eq {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    {Bu0 : Matrix (Fin nx) (Fin nu) ℝ} (hBu : ∀ l : Fin s, plant.Bu l = Bu0)
    {α : Fin s → ℝ} (hα : IsSimplexCoord α) :
    plant.evalBu α = Bu0 := by
  rw [PolytopicLPVAgent.evalBu_def]
  simp [hBu, ← Finset.sum_smul, hα.2]

private lemma modeAOL_convex_alpha {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    {α : Fin s → ℝ} (hα : IsSimplexCoord α) (αz βz lam : ℝ) :
    modeAOL plant α αz βz lam =
      ∑ l : Fin s, α l • modeAOL plant (Pi.single l 1) αz βz lam := by
  ext r col
  rcases r with r | (r | r)
  · rcases col with col | col
    · simp only [modeAOL, PolytopicLPVAgent.evalA_single, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul]
      exact PolytopicLPVAgent.evalA_apply plant α r col
    · simp [modeAOL, Matrix.sum_apply]
  · rcases col with col | (col | col)
    · simp only [modeAOL, PolytopicLPVAgent.evalCy_single, PolytopicLPVAgent.evalCy_apply,
        Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    · by_cases hrc : r = col <;> simp [modeAOL, hrc, Matrix.sum_apply, hα.2]
    · simp [modeAOL, Matrix.sum_apply]
  · rcases col with col | (col | col)
    · simp only [modeAOL, PolytopicLPVAgent.evalCy_single, PolytopicLPVAgent.evalCy_apply,
        Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    · simp [modeAOL, Matrix.sum_apply]
    · by_cases hrc : r = col <;>
        simp [modeAOL, hrc, Matrix.sum_apply, ← Finset.sum_mul, hα.2]

private lemma modeCeta_convex_alpha {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (α : Fin s → ℝ) (lam : ℝ) :
    modeCeta plant α lam =
      ∑ l : Fin s, α l • modeCeta plant (Pi.single l 1) lam := by
  ext r col
  rcases col with col | col
  · simp only [modeCeta, PolytopicLPVAgent.evalCy_single, PolytopicLPVAgent.evalCy_apply,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  · simp [modeCeta, Matrix.sum_apply]

private lemma modeACL_convex_alpha {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    {Bu0 : Matrix (Fin nx) (Fin nu) ℝ} (hBu : ∀ l : Fin s, plant.Bu l = Bu0)
    (ctrl : GainScheduledController nx nu ny s)
    {α : Fin s → ℝ} (hα : IsSimplexCoord α) (αz βz lam : ℝ) :
    modeACL plant ctrl α αz βz lam =
      ∑ l : Fin s, α l • modeACL plant ctrl (Pi.single l 1) αz βz lam := by
  have hsingle : ∀ l : Fin s, IsSimplexCoord (Pi.single l (1 : ℝ)) := fun l ↦
    ⟨fun j ↦ by by_cases h : j = l <;> simp [h], by simp⟩
  have hBF_eq : ∀ β : Fin s → ℝ, IsSimplexCoord β →
      modeBF plant β = Matrix.of fun r c ↦ match r with
        | Sum.inl idx => Bu0 idx c
        | Sum.inr _ => 0 := by
    intro β hβ
    have hev := evalBu_const_eq plant hBu hβ
    ext r c
    rcases r with idx | (idx | idx)
    · simp only [modeBF, Matrix.of_apply, hev]
    · simp [modeBF]
    · simp [modeBF]
  have hF_conv : modeF ctrl α =
      ∑ l : Fin s, α l • modeF ctrl (Pi.single l 1) := by
    ext r c
    rcases c with j | (j | j)
    · simp only [modeF, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        GainScheduledController.evalFx_single]
      exact GainScheduledController.evalFx_apply _ α r j
    · simp only [modeF, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        GainScheduledController.evalFzeta_single]
      exact GainScheduledController.evalFzeta_apply _ α r j
    · simp [modeF, Matrix.sum_apply]
  dsimp only [modeACL]
  rw [modeAOL_convex_alpha plant hα, hBF_eq α hα, hF_conv, Matrix.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hBF_eq (Pi.single l 1) (hsingle l), Matrix.mul_smul, smul_add]

private lemma modeBf_convex_alpha {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    {α : Fin s → ℝ} (hα : IsSimplexCoord α) (βz lam : ℝ) :
    modeBf plant α βz lam =
      ∑ l : Fin s, α l • modeBf plant (Pi.single l 1) βz lam := by
  ext r col
  rcases r with r | (r | r) <;> rcases col with col | col
  · simp [modeBf, Matrix.sum_apply]
  · simp only [modeBf, PolytopicLPVAgent.evalBw_single, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    exact PolytopicLPVAgent.evalBw_apply plant α r col
  · by_cases h : r = col <;> simp [modeBf, h, Matrix.sum_apply, ← Finset.sum_mul, hα.2]
  · simp [modeBf, Matrix.sum_apply]
  · by_cases h : r = col <;> simp [modeBf, h, Matrix.sum_apply, ← Finset.sum_mul, hα.2]
  · simp [modeBf, Matrix.sum_apply]

/-- Synthesis LMI certificate for a polytopic LPV agent over eigenvalue interval
`[lamMin, lamMax]`, collecting $S > 0$, vertex-dependent slack blocks $(G_1^l, G_2^l)$, vertex gain
matrices $K_1^l$, common control input matrix $B_u^l = B_{u0}$, and positive-definiteness of the
synthesis LMI at every vertex $l \in \{1, \dots, s\}$ and both extreme eigenvalues
$\lambda_{\min}, \lambda_{\max}$. -/
structure SynthesisLMICertificate {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (αz βz σ γ lamMin lamMax : ℝ) where
  /-- Common control input matrix $B_{u0}$ across polytope vertices. -/
  Bu0 : Matrix (Fin nx) (Fin nu) ℝ
  /-- Vertex input matrix constancy $B_u^l = B_{u0}$ for all $l$. -/
  Bu_const : ∀ l : Fin s, plant.Bu l = Bu0
  /-- Common symmetric positive-definite matrix $S = P^{-1} \in \mathbb{R}^{n_\psi \times n_\psi}$.
  -/
  S : Matrix (AgentStateIdx nx ny) (AgentStateIdx nx ny) ℝ
  /-- Positive definiteness of $S$. -/
  S_posDef : S.PosDef
  /-- Vertex-dependent inner slack blocks $G_1^l \in \mathbb{R}^{(n_x + n_y) \times (n_x + n_y)}$.
  -/
  G1 : Fin s → Matrix (AgentInnerIdx nx ny) (AgentInnerIdx nx ny) ℝ
  /-- Vertex-dependent filter slack blocks $G_2^l \in \mathbb{R}^{n_y \times n_y}$. -/
  G2 : Fin s → Matrix (Fin ny) (Fin ny) ℝ
  /-- Vertex lifted controller gains $K_1^l \in \mathbb{R}^{n_u \times (n_x + n_y)}$. -/
  K1 : Fin s → Matrix (Fin nu) (AgentInnerIdx nx ny) ℝ
  /-- Synthesis LMI at minimum nonzero Laplacian eigenvalue $\lambda_{\min}$. -/
  lmi_min : ∀ l : Fin s,
    (synthesisLMIMatrix plant (Pi.single l 1) αz βz lamMin S (slackG (G1 l) (G2 l))
      (liftGainK (K1 l)) (γ ^ 2) σ⁻¹).PosDef
  /-- Synthesis LMI at maximum Laplacian eigenvalue $\lambda_{\max}$. -/
  lmi_max : ∀ l : Fin s,
    (synthesisLMIMatrix plant (Pi.single l 1) αz βz lamMax S (slackG (G1 l) (G2 l))
      (liftGainK (K1 l)) (γ ^ 2) σ⁻¹).PosDef

/-- Controller $[F_x^l \; F_\zeta^l] = K_1^l (G_1^l)^{-1}$ extracted from a
`SynthesisLMICertificate`. -/
noncomputable def SynthesisLMICertificate.controller {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s} {αz βz σ γ lamMin lamMax : ℝ}
    (cert : SynthesisLMICertificate plant αz βz σ γ lamMin lamMax) :
    GainScheduledController nx nu ny s :=
  controllerOfLMI cert.G1 cert.K1

/-- Definitional unfolding of `SynthesisLMICertificate.controller`. -/
theorem SynthesisLMICertificate.controller_def {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s} {αz βz σ γ lamMin lamMax : ℝ}
    (cert : SynthesisLMICertificate plant αz βz σ γ lamMin lamMax) :
    cert.controller = controllerOfLMI cert.G1 cert.K1 :=
  by rfl

/-- Lyapunov matrix $P = S^{-1}$ associated with a `SynthesisLMICertificate`. -/
noncomputable def SynthesisLMICertificate.lyapunovP {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s} {αz βz σ γ lamMin lamMax : ℝ}
    (cert : SynthesisLMICertificate plant αz βz σ γ lamMin lamMax) :
    Matrix (AgentStateIdx nx ny) (AgentStateIdx nx ny) ℝ :=
  cert.S⁻¹

/-- Positive definiteness of `cert.lyapunovP`. -/
theorem SynthesisLMICertificate.lyapunovP_posDef {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s} {αz βz σ γ lamMin lamMax : ℝ}
    (cert : SynthesisLMICertificate plant αz βz σ γ lamMin lamMax) :
    cert.lyapunovP.PosDef :=
  cert.S_posDef.inv

/-- Invertibility of `slackG (cert.G1 l) (cert.G2 l)` at every vertex `l : Fin s`. -/
theorem SynthesisLMICertificate.isUnit_slackG {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s} {αz βz σ γ lamMin lamMax : ℝ}
    (cert : SynthesisLMICertificate plant αz βz σ γ lamMin lamMax) (l : Fin s) :
    IsUnit (slackG (cert.G1 l) (cert.G2 l)) :=
  isUnit_slackG_of_synthesisLMI cert.S_posDef
    (posDef_topLeft_of_synthesisLMIMatrix (cert.lmi_min l))

/-- Invertibility of `cert.G1 l` at every vertex `l : Fin s`. -/
theorem SynthesisLMICertificate.isUnit_G1 {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s} {αz βz σ γ lamMin lamMax : ℝ}
    (cert : SynthesisLMICertificate plant αz βz σ γ lamMin lamMax) (l : Fin s) :
    IsUnit (cert.G1 l) :=
  isUnit_G1_of_synthesisLMI cert.S_posDef
    (posDef_topLeft_of_synthesisLMIMatrix (cert.lmi_min l))

/-- Per-vertex affine interpolation of the synthesis LMI across the eigenvalue interval:
`synthesisLMIMatrix` is positive definite at every vertex $l$ and every eigenvalue
$\lambda \in [\lambda_{\min}, \lambda_{\max}]$. -/
theorem synthesisLMIMatrix_vertex_posDef_of_certificate {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s} {αz βz σ γ lamMin lamMax : ℝ}
    (cert : SynthesisLMICertificate plant αz βz σ γ lamMin lamMax) (l : Fin s)
    {lam : ℝ} (hlam : lam ∈ Set.Icc lamMin lamMax) :
    (synthesisLMIMatrix plant (Pi.single l 1) αz βz lam cert.S (slackG (cert.G1 l) (cert.G2 l))
      (liftGainK (cert.K1 l)) (γ ^ 2) σ⁻¹).PosDef := by
  by_cases heq : lamMax = lamMin
  · have hlam_eq : lam = lamMin := le_antisymm (heq ▸ hlam.2) hlam.1
    rw [hlam_eq]
    exact cert.lmi_min l
  · have hsub_ne : lamMax - lamMin ≠ 0 := sub_ne_zero.mpr heq
    have hlin : lam = lamMin + ((lam - lamMin) / (lamMax - lamMin)) * (lamMax - lamMin) := by
      rw [div_mul_cancel₀ _ hsub_ne, add_sub_cancel]
    have haff := synthesisLMIMatrix_affine_lam plant (Pi.single l 1) αz βz lamMin lamMax
      ((lam - lamMin) / (lamMax - lamMin)) cert.S (slackG (cert.G1 l) (cert.G2 l))
      (liftGainK (cert.K1 l)) (γ ^ 2) σ⁻¹
    rw [← hlin] at haff
    rw [haff]
    exact Matrix.posDef_affine_Icc (cert.lmi_min l) (cert.lmi_max l) hlam

/-- Single-mode Schur-complement, congruence, and polytopic convexity dissipation inequality: given
`cert : SynthesisLMICertificate` (with `0 < σ`), for every simplex coordinate $\alpha$ and every
eigenvalue $\lambda \in [\lambda_{\min}, \lambda_{\max}]$, along any modal transition
$\psi_+ = A_{\mathrm{CL}}(\alpha, \lambda)\psi + B_e(\lambda)e + B_f(\alpha, \lambda)f$,
$\hat{\eta} = C_{\hat{\eta}}(\alpha, \lambda)\psi + D_{\hat{\eta}e}(\lambda)e +
D_{\hat{\eta}f}(\lambda)f$, and $z = C_z(\lambda)\psi$, the quadratic Lyapunov function
$V(\psi) = \psi^\top S^{-1} \psi$ satisfies
$V(\psi_+) - V(\psi) \le -z^\top z + \gamma^2 f^\top f - \sigma \hat{\eta}^\top \hat{\eta} +
e^\top e$. -/
theorem mode_dissipation_of_synthesisLMIMatrix {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s} {αz βz σ γ lamMin lamMax : ℝ}
    (hσ : 0 < σ)
    (cert : SynthesisLMICertificate plant αz βz σ γ lamMin lamMax)
    {α : Fin s → ℝ} (hα : IsSimplexCoord α)
    {lam : ℝ} (hlam : lam ∈ Set.Icc lamMin lamMax)
    (ψ : AgentStateIdx nx ny → ℝ) (e : Fin ny → ℝ) (f : AgentExogIdx ny nw → ℝ) :
    let ψNext := modeACL plant cert.controller α αz βz lam *ᵥ ψ +
      modeBe nx ny lam *ᵥ e + modeBf plant α βz lam *ᵥ f
    let η := modeCeta plant α lam *ᵥ ψ + modeDetae ny lam *ᵥ e + modeDetaf ny nw lam *ᵥ f
    let z := modeCz nx ny lam *ᵥ ψ
    ψNext ⬝ᵥ (cert.lyapunovP *ᵥ ψNext) - ψ ⬝ᵥ (cert.lyapunovP *ᵥ ψ) ≤
      -(z ⬝ᵥ z) + γ ^ 2 * (f ⬝ᵥ f) - σ * (η ⬝ᵥ η) + e ⬝ᵥ e := by
  intro ψNext η z
  have hσx : 0 < σ⁻¹ := inv_pos.mpr hσ
  have hD : (synthesisLMIBotRight cert.S σ⁻¹).PosDef :=
    synthesisLMIBotRight_posDef cert.S_posDef hσx
  -- Step 1: Eliminate vertex slack G^l at each vertex l via q_l = (G^l)⁻¹ ψ
  have hvert : ∀ l : Fin s,
      let ψl := modeACL plant cert.controller (Pi.single l 1) αz βz lam *ᵥ ψ +
        modeBe nx ny lam *ᵥ e + modeBf plant (Pi.single l 1) βz lam *ᵥ f
      let ηl := modeCeta plant (Pi.single l 1) lam *ᵥ ψ +
        modeDetae ny lam *ᵥ e + modeDetaf ny nw lam *ᵥ f
      ψl ⬝ᵥ (cert.lyapunovP *ᵥ ψl) + σ * (ηl ⬝ᵥ ηl) ≤
        ψ ⬝ᵥ (cert.lyapunovP *ᵥ ψ) - (z ⬝ᵥ z) + γ ^ 2 * (f ⬝ᵥ f) + e ⬝ᵥ e := by
    intro l ψl ηl
    have hM := synthesisLMIMatrix_vertex_posDef_of_certificate cert l hlam
    let Gl := slackG (cert.G1 l) (cert.G2 l)
    let instGl := (cert.isUnit_slackG l).invertible
    let q : AgentStateIdx nx ny → ℝ := Gl⁻¹ *ᵥ ψ
    have hGq : Gl *ᵥ q = ψ := by
      dsimp only [q]
      rw [Matrix.mulVec_mulVec, ← Matrix.invOf_eq_nonsing_inv, mul_invOf_self, Matrix.one_mulVec]
    have hFG : modeF cert.controller (Pi.single l 1) * Gl = liftGainK (cert.K1 l) :=
      modeF_controllerOfLMI_single_mul_slackG (cert.isUnit_G1 l) (cert.G2 l) cert.K1
    have hACL_q : (modeAOL plant (Pi.single l 1) αz βz lam * Gl +
        modeBF plant (Pi.single l 1) * liftGainK (cert.K1 l)) *ᵥ q =
        modeACL plant cert.controller (Pi.single l 1) αz βz lam *ᵥ ψ := by
      rw [← hFG, ← Matrix.mul_assoc, ← Matrix.add_mul, ← Matrix.mulVec_mulVec, hGq, modeACL]
    have hCeta_q : (modeCeta plant (Pi.single l 1) lam * Gl) *ᵥ q =
        modeCeta plant (Pi.single l 1) lam *ᵥ ψ := by
      rw [← Matrix.mulVec_mulVec, hGq]
    have hCz_q : (modeCz nx ny lam * Gl) *ᵥ q = z := by
      rw [← Matrix.mulVec_mulVec, hGq]
    let ξ : LMIInputIdx nx ny nw → ℝ := Sum.elim q (Sum.elim e f)
    have hM_blocks :
        (Matrix.fromBlocks (synthesisLMITopLeft cert.S Gl (γ ^ 2))
          (synthesisLMIBotLeft plant (Pi.single l 1) αz βz lam Gl (liftGainK (cert.K1 l)))ᵀ
          ((synthesisLMIBotLeft plant (Pi.single l 1) αz βz lam Gl (liftGainK (cert.K1 l)))ᵀ)ᵀ
          (synthesisLMIBotRight cert.S σ⁻¹)).PosDef := by
      simpa [synthesisLMIMatrix, Gl, Matrix.transpose_transpose] using hM
    have hschur := Matrix.dotProduct_mulVec_inv_mul_le_of_posDef_fromBlocks₂₂ hM_blocks hD ξ
    rw [Matrix.transpose_transpose] at hschur
    have hbot : synthesisLMIBotLeft plant (Pi.single l 1) αz βz lam Gl
        (liftGainK (cert.K1 l)) *ᵥ ξ =
        Sum.elim ψl (Sum.elim ηl z) := by
      dsimp only [ξ]
      rw [synthesisLMIBotLeft_mulVec, hACL_q, hCeta_q, hCz_q]
    rw [hbot] at hschur
    have hinv := synthesisLMIBotRight_inv_dotProduct_mulVec cert.S_posDef hσx ψl ηl z
    rw [inv_inv] at hinv
    have htop := synthesisLMITopLeft_dotProduct_mulVec cert.S Gl (γ ^ 2) q e f
    have hcong : q ⬝ᵥ ((Glᵀ + Gl - cert.S) *ᵥ q) ≤ ψ ⬝ᵥ (cert.S⁻¹ *ᵥ ψ) := by
      have hc := Matrix.dotProduct_mulVec_add_transpose_sub_le cert.S_posDef Gl q
      rwa [hGq] at hc
    dsimp only [SynthesisLMICertificate.lyapunovP]
    linarith [hschur, hinv, htop, hcong]
  -- Step 2: Convex combination across α using common S⁻¹ and Bu_const
  have hψ_conv : ψNext = ∑ l : Fin s, α l •
      (modeACL plant cert.controller (Pi.single l 1) αz βz lam *ᵥ ψ +
        modeBe nx ny lam *ᵥ e + modeBf plant (Pi.single l 1) βz lam *ᵥ f) := by
    dsimp only [ψNext]
    rw [modeACL_convex_alpha plant cert.Bu_const cert.controller hα,
      modeBf_convex_alpha plant hα, Matrix.sum_mulVec, Matrix.sum_mulVec]
    simp_rw [smul_add, Matrix.smul_mulVec]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_smul, hα.2, one_smul]
  have hη_conv : η = ∑ l : Fin s, α l •
      (modeCeta plant (Pi.single l 1) lam *ᵥ ψ +
        modeDetae ny lam *ᵥ e + modeDetaf ny nw lam *ᵥ f) := by
    dsimp only [η]
    rw [modeCeta_convex_alpha plant α lam, Matrix.sum_mulVec]
    simp_rw [smul_add, Matrix.smul_mulVec]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_smul, hα.2, one_smul,
      ← Finset.sum_smul, hα.2, one_smul]
  have hψ_jensen := Matrix.dotProduct_mulVec_sum_smul_le cert.lyapunovP_posDef.posSemidef
    (fun l ↦ modeACL plant cert.controller (Pi.single l 1) αz βz lam *ᵥ ψ +
      modeBe nx ny lam *ᵥ e + modeBf plant (Pi.single l 1) βz lam *ᵥ f)
    hα.1 hα.2
  have hη_jensen := Matrix.dotProduct_mulVec_sum_smul_le
    (Matrix.PosDef.one (n := Fin ny)).posSemidef
    (fun l ↦ modeCeta plant (Pi.single l 1) lam *ᵥ ψ +
      modeDetae ny lam *ᵥ e + modeDetaf ny nw lam *ᵥ f)
    hα.1 hα.2
  simp only [Matrix.one_mulVec] at hη_jensen
  have hη_jensen' := mul_le_mul_of_nonneg_left hη_jensen hσ.le
  rw [Finset.mul_sum] at hη_jensen'
  have hsum_vert : ∑ l : Fin s,
      (α l * ((modeACL plant cert.controller (Pi.single l 1) αz βz lam *ᵥ ψ +
          modeBe nx ny lam *ᵥ e + modeBf plant (Pi.single l 1) βz lam *ᵥ f) ⬝ᵥ
        (cert.lyapunovP *ᵥ (modeACL plant cert.controller (Pi.single l 1) αz βz lam *ᵥ ψ +
          modeBe nx ny lam *ᵥ e + modeBf plant (Pi.single l 1) βz lam *ᵥ f))) +
      σ * (α l * ((modeCeta plant (Pi.single l 1) lam *ᵥ ψ +
          modeDetae ny lam *ᵥ e + modeDetaf ny nw lam *ᵥ f) ⬝ᵥ
        (modeCeta plant (Pi.single l 1) lam *ᵥ ψ +
          modeDetae ny lam *ᵥ e + modeDetaf ny nw lam *ᵥ f)))) ≤
      ∑ l : Fin s, α l * (ψ ⬝ᵥ (cert.lyapunovP *ᵥ ψ) - (z ⬝ᵥ z) + γ ^ 2 * (f ⬝ᵥ f) + e ⬝ᵥ e) := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hl := mul_le_mul_of_nonneg_left (hvert l) (hα.1 l)
    linarith
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hα.2, one_mul] at hsum_vert
  rw [← hψ_conv] at hψ_jensen
  rw [← hη_conv] at hη_jensen'
  linarith [hψ_jensen, hη_jensen', hsum_vert]

/-- Modal matrix-vector transition formulas for `modeACL`, `modeBe`, `modeBf`, `modeCeta`,
`modeDetae`, `modeDetaf`, and `modeCz` on packed single-agent coordinates. -/
theorem modeTransition_mulVec {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s)
    (α : Fin s → ℝ) (αz βz lam : ℝ)
    (x : Fin nx → ℝ) (zeta ztilde e r : Fin ny → ℝ) (w : Fin nw → ℝ) :
    let ψ : AgentStateIdx nx ny → ℝ := Sum.elim x (Sum.elim zeta ztilde)
    let f : AgentExogIdx ny nw → ℝ := Sum.elim r w
    let eta : Fin ny → ℝ := lam • r - lam • (plant.evalCy α *ᵥ x) - lam • e
    modeACL plant ctrl α αz βz lam *ᵥ ψ +
        modeBe nx ny lam *ᵥ e +
        modeBf plant α βz lam *ᵥ f =
      Sum.elim
        ((plant.evalA α + plant.evalBu α * ctrl.evalFx α) *ᵥ x +
          (plant.evalBu α * ctrl.evalFzeta α) *ᵥ zeta +
          plant.evalBw α *ᵥ w)
        (Sum.elim (zeta + eta)
          ((-αz) • ztilde + βz • r + (-βz) • (plant.evalCy α *ᵥ x))) ∧
      modeCeta plant α lam *ᵥ ψ +
          modeDetae ny lam *ᵥ e +
          modeDetaf ny nw lam *ᵥ f = eta ∧
      modeCz nx ny lam *ᵥ ψ = lam • ztilde := by
  intro ψ f eta
  refine ⟨?_, ?_, ?_⟩
  · ext idx
    rcases idx with c | (c | c)
    · have hBF_F_x : ∀ a₁ : Fin nx,
          (modeBF plant α * modeF ctrl α) (Sum.inl c) (Sum.inl a₁) =
            (plant.evalBu α * ctrl.evalFx α) c a₁ := fun a₁ ↦ by
        simp [modeBF, modeF, Matrix.mul_apply]
      have hBF_F_zeta : ∀ a₁ : Fin ny,
          (modeBF plant α * modeF ctrl α) (Sum.inl c) (Sum.inr (Sum.inl a₁)) =
            (plant.evalBu α * ctrl.evalFzeta α) c a₁ := fun a₁ ↦ by
        simp [modeBF, modeF, Matrix.mul_apply]
      have hBF_F_ztilde : ∀ a₂ : Fin ny,
          (modeBF plant α * modeF ctrl α) (Sum.inl c) (Sum.inr (Sum.inr a₂)) = 0 := fun a₂ ↦ by
        simp [modeBF, modeF, Matrix.mul_apply]
      simp only [Sum.elim_inl, modeACL, ψ, f, Pi.add_apply, Matrix.add_mulVec]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        hBF_F_x, hBF_F_zeta, hBF_F_ztilde, modeAOL, modeBe, modeBf, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      ring
    · simp only [Sum.elim_inr, Sum.elim_inl, eta, modeACL, modeAOL, modeBF, modeF, modeBe,
        modeBf, ψ, f, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.add_apply,
        Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
        Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, smul_eq_mul]
      have h1 : ∑ a₁ : Fin nx, -lam * plant.evalCy α c a₁ * x a₁ =
          -(lam * ∑ a₁ : Fin nx, plant.evalCy α c a₁ * x a₁) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a₁ _ ↦ by ring
      have h2 : ∑ j : Fin ny, (if c = j then (1 : ℝ) else 0) * zeta j = zeta c := by simp
      have h3 : ∑ j : Fin ny, -lam * (if c = j then (1 : ℝ) else 0) * e j = -lam * e c := by simp
      have h4 : ∑ j : Fin ny, lam * (if c = j then (1 : ℝ) else 0) * r j = lam * r c := by simp
      rw [h1, h2, h3, h4]
      ring
    · simp only [Sum.elim_inr, modeACL, modeAOL, modeBF, modeF, modeBe, modeBf, ψ, f,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.add_apply,
        Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
        Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        smul_eq_mul]
      have h1 : ∑ a₁ : Fin nx, -βz * plant.evalCy α c a₁ * x a₁ =
          -βz * ∑ a₁ : Fin nx, plant.evalCy α c a₁ * x a₁ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₁ _ ↦ by ring
      have h2 : ∑ j : Fin ny, -αz * (if c = j then (1 : ℝ) else 0) * ztilde j =
          -αz * ztilde c := by simp
      have h3 : ∑ j : Fin ny, βz * (if c = j then (1 : ℝ) else 0) * r j = βz * r c := by simp
      rw [h1, h2, h3]
      ring
  · ext c
    simp only [eta, modeCeta, modeDetae, modeDetaf, ψ, f, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, add_zero, smul_eq_mul]
    have h1 : ∑ a₁ : Fin nx, -lam * plant.evalCy α c a₁ * x a₁ =
        -(lam * ∑ a₁ : Fin nx, plant.evalCy α c a₁ * x a₁) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a₁ _ ↦ by ring
    have h2 : ∑ j : Fin ny, -lam * (if c = j then (1 : ℝ) else 0) * e j = -lam * e c := by simp
    have h3 : ∑ j : Fin ny, lam * (if c = j then (1 : ℝ) else 0) * r j = lam * r c := by simp
    rw [h1, h2, h3]
    ring
  · ext c
    simp only [modeCz, ψ, Pi.smul_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, zero_add, smul_eq_mul]
    simp

/-- Uniform strict autonomous/event-triggered dissipation margin across a nonempty finite family
of eigenvalues in `[lamMin, lamMax]`: because `synthesisLMIMatrix` is strictly positive definite at
every vertex $l$ and eigenvalue $\lambda_i$, there exists $\mu > 0$ such that for all $i$, all
simplex coordinates $\alpha$, all modal states $\psi$, and all estimation errors $e$ (with zero
exogenous input $f = 0$),
$V(\psi_+) - V(\psi) \le -\mu \|\psi\|_2^2 - \sigma \|\hat{\eta}\|_2^2 + \|e\|_2^2$. -/
theorem exists_strict_mode_dissipation_of_certificate {ι : Type*} [Finite ι]
    {nθ nx nw nu ny s : ℕ} [NeZero s]
    {plant : PolytopicLPVAgent nθ nx nw nu ny s} {αz βz σ γ lamMin lamMax : ℝ}
    (hσ : 0 < σ)
    (cert : SynthesisLMICertificate plant αz βz σ γ lamMin lamMax)
    (lamFn : ι → ℝ) (hlam : ∀ i, lamFn i ∈ Set.Icc lamMin lamMax) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (i : ι) {α : Fin s → ℝ}, IsSimplexCoord α →
      ∀ (ψ : AgentStateIdx nx ny → ℝ) (e : Fin ny → ℝ),
        let lam := lamFn i
        let ψNext := modeACL plant cert.controller α αz βz lam *ᵥ ψ + modeBe nx ny lam *ᵥ e
        let η := modeCeta plant α lam *ᵥ ψ + modeDetae ny lam *ᵥ e
        ψNext ⬝ᵥ (cert.lyapunovP *ᵥ ψNext) - ψ ⬝ᵥ (cert.lyapunovP *ᵥ ψ) ≤
          -μ * (ψ ⬝ᵥ ψ) - σ * (η ⬝ᵥ η) + e ⬝ᵥ e := by
  classical
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · exact ⟨1, zero_lt_one, fun i ↦ (hEmpty.false i).elim⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · exact ⟨1, zero_lt_one, fun _ {α} hα ↦ False.elim (by simpa using hα.2)⟩
  have hNeZero_s : NeZero s := ⟨Nat.ne_of_gt hs_pos⟩
  have hσx : 0 < σ⁻¹ := inv_pos.mpr hσ
  have hD : (synthesisLMIBotRight cert.S σ⁻¹).PosDef :=
    synthesisLMIBotRight_posDef cert.S_posDef hσx
  let Gin : Fin s → Matrix (AgentStateIdx nx ny) (AgentStateIdx nx ny) ℝ :=
    fun l ↦ (slackG (cert.G1 l) (cert.G2 l))⁻¹
  let Emb : Fin s → Matrix (LMIInputIdx nx ny nw) (AgentStateIdx nx ny ⊕ Fin ny) ℝ :=
    fun l ↦ Matrix.of fun r c ↦ match r, c with
      | Sum.inl r', Sum.inl c' => Gin l r' c'
      | Sum.inr (Sum.inl r'), Sum.inr c' => (1 : Matrix (Fin ny) (Fin ny) ℝ) r' c'
      | _, _ => 0
  have hEmb_mulVec : ∀ (l : Fin s) (ψ : AgentStateIdx nx ny → ℝ) (e : Fin ny → ℝ),
      Emb l *ᵥ Sum.elim ψ e = Sum.elim (Gin l *ᵥ ψ) (Sum.elim e 0) := by
    intro l ψ e
    ext r
    rcases r with r | (r | r)
    · simp [Emb, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · simp [Emb, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    · simp [Emb, Matrix.mulVec, dotProduct]
  have hEmb_inj : ∀ (l : Fin s) {ζ : AgentStateIdx nx ny ⊕ Fin ny → ℝ},
      ζ ≠ 0 → Emb l *ᵥ ζ ≠ 0 := by
    intro l ζ hζ h0
    apply hζ
    let instGl := (cert.isUnit_slackG l).invertible
    have hsplit : ζ = Sum.elim (ζ ∘ Sum.inl) (ζ ∘ Sum.inr) := by
      ext x; rcases x with x | x <;> rfl
    rw [hsplit, hEmb_mulVec] at h0
    have h1 : Gin l *ᵥ (ζ ∘ Sum.inl) = 0 := by
      ext r; exact congr_fun h0 (Sum.inl r)
    have h2 : ζ ∘ Sum.inr = 0 := by
      ext r; exact congr_fun h0 (Sum.inr (Sum.inl r))
    have h1' : ζ ∘ Sum.inl = 0 := by
      calc ζ ∘ Sum.inl
          = slackG (cert.G1 l) (cert.G2 l) *ᵥ (Gin l *ᵥ (ζ ∘ Sum.inl)) := by
            dsimp only [Gin]
            rw [Matrix.mulVec_mulVec, ← Matrix.invOf_eq_nonsing_inv, mul_invOf_self,
              Matrix.one_mulVec]
        _ = 0 := by rw [h1, Matrix.mulVec_zero]
    rw [hsplit, h1', h2]
    ext x; rcases x with x | x <;> rfl
  let Q : Fin s × ι → Matrix (AgentStateIdx nx ny ⊕ Fin ny) (AgentStateIdx nx ny ⊕ Fin ny) ℝ :=
    fun ⟨l, i⟩ ↦
      let B := synthesisLMIBotLeft plant (Pi.single l 1) αz βz (lamFn i)
        (slackG (cert.G1 l) (cert.G2 l)) (liftGainK (cert.K1 l))
      let S := synthesisLMITopLeft (nw := nw) cert.S (slackG (cert.G1 l) (cert.G2 l)) (γ ^ 2) -
        Bᵀ * (synthesisLMIBotRight cert.S σ⁻¹)⁻¹ * B
      (Emb l)ᵀ * S * Emb l
  have hQ_posDef : ∀ p : Fin s × ι, (Q p).PosDef := by
    rintro ⟨l, i⟩
    have hM := synthesisLMIMatrix_vertex_posDef_of_certificate cert l (hlam i)
    have hM_blocks :
        (Matrix.fromBlocks (synthesisLMITopLeft cert.S (slackG (cert.G1 l) (cert.G2 l)) (γ ^ 2))
          (synthesisLMIBotLeft plant (Pi.single l 1) αz βz (lamFn i)
            (slackG (cert.G1 l) (cert.G2 l)) (liftGainK (cert.K1 l)))ᵀ
          ((synthesisLMIBotLeft plant (Pi.single l 1) αz βz (lamFn i)
            (slackG (cert.G1 l) (cert.G2 l)) (liftGainK (cert.K1 l)))ᵀ)ᵀ
          (synthesisLMIBotRight cert.S σ⁻¹)).PosDef := by
      simpa [synthesisLMIMatrix, Matrix.transpose_transpose] using hM
    have hS_pos : (synthesisLMITopLeft (nw := nw) cert.S (slackG (cert.G1 l) (cert.G2 l)) (γ ^ 2) -
        (synthesisLMIBotLeft plant (Pi.single l 1) αz βz (lamFn i)
          (slackG (cert.G1 l) (cert.G2 l)) (liftGainK (cert.K1 l)))ᵀ *
          (synthesisLMIBotRight cert.S σ⁻¹)⁻¹ *
        synthesisLMIBotLeft plant (Pi.single l 1) αz βz (lamFn i)
          (slackG (cert.G1 l) (cert.G2 l)) (liftGainK (cert.K1 l))).PosDef := by
      have hp := (Matrix.fromBlocks_posDef_iff_of_posDef₂₂ _ _ hD).mp hM_blocks
      simpa [Matrix.transpose_transpose] using hp
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun ζ hζ ↦ ?_⟩
    · dsimp only [Q]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        (hS_pos.posSemidef.conjTranspose_mul_mul_same (Emb l)).isHermitian
    · have hpos := hS_pos.dotProduct_mulVec_pos (hEmb_inj l hζ)
      have hquad : ζ ⬝ᵥ (Q (l, i) *ᵥ ζ) = (Emb l *ᵥ ζ) ⬝ᵥ
          ((synthesisLMITopLeft (nw := nw) cert.S (slackG (cert.G1 l) (cert.G2 l)) (γ ^ 2) -
            (synthesisLMIBotLeft plant (Pi.single l 1) αz βz (lamFn i)
              (slackG (cert.G1 l) (cert.G2 l)) (liftGainK (cert.K1 l)))ᵀ *
              (synthesisLMIBotRight cert.S σ⁻¹)⁻¹ *
            synthesisLMIBotLeft plant (Pi.single l 1) αz βz (lamFn i)
              (slackG (cert.G1 l) (cert.G2 l)) (liftGainK (cert.K1 l))) *ᵥ (Emb l *ᵥ ζ)) := by
        dsimp only [Q]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      rw [star_trivial] at hpos ⊢
      rwa [hquad]
  let instTop : TopologicalSpace (Fin s × ι) := ⊥
  have instDisc : DiscreteTopology (Fin s × ι) := ⟨rfl⟩
  obtain ⟨μ, _, hμ_pos, _, hQ_bds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds Q continuous_of_discreteTopology hQ_posDef
  refine ⟨μ, hμ_pos, fun i {α} hα ψ e ↦ ?_⟩
  let lam := lamFn i
  -- Vertex step bound for each l
  have hvert : ∀ l : Fin s,
      let ψl := modeACL plant cert.controller (Pi.single l 1) αz βz lam *ᵥ ψ + modeBe nx ny lam *ᵥ e
      let ηl := modeCeta plant (Pi.single l 1) lam *ᵥ ψ + modeDetae ny lam *ᵥ e
      ψl ⬝ᵥ (cert.lyapunovP *ᵥ ψl) + σ * (ηl ⬝ᵥ ηl) ≤
        ψ ⬝ᵥ (cert.lyapunovP *ᵥ ψ) + e ⬝ᵥ e - μ * (ψ ⬝ᵥ ψ) := by
    intro l ψl ηl
    let Gl := slackG (cert.G1 l) (cert.G2 l)
    let instGl := (cert.isUnit_slackG l).invertible
    let q := Gin l *ᵥ ψ
    have hGq : Gl *ᵥ q = ψ := by
      dsimp only [q, Gin, Gl]
      rw [Matrix.mulVec_mulVec, ← Matrix.invOf_eq_nonsing_inv, mul_invOf_self, Matrix.one_mulVec]
    let ζ : AgentStateIdx nx ny ⊕ Fin ny → ℝ := Sum.elim ψ e
    have hnorm_sq : ‖(WithLp.toLp 2 ζ : EuclideanSpace ℝ (AgentStateIdx nx ny ⊕ Fin ny))‖ ^ 2 =
        ψ ⬝ᵥ ψ + e ⬝ᵥ e := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [ζ, dotProduct, sq, Fintype.sum_sum_type]
    have hlow : μ * (ψ ⬝ᵥ ψ + e ⬝ᵥ e) ≤ ζ ⬝ᵥ (Q (l, i) *ᵥ ζ) := by
      simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using
        (hQ_bds (l, i) (WithLp.toLp 2 ζ)).1
    have he_nn : 0 ≤ μ * (e ⬝ᵥ e) := mul_nonneg hμ_pos.le (vecNormSq_nonneg e)
    let Bl := synthesisLMIBotLeft (nw := nw) plant (Pi.single l 1) αz βz lam
      Gl (liftGainK (cert.K1 l))
    let ξ : LMIInputIdx nx ny nw → ℝ := Sum.elim q (Sum.elim e 0)
    have hEmb_ζ : Emb l *ᵥ ζ = ξ := hEmb_mulVec l ψ e
    have hQ_eval : ζ ⬝ᵥ (Q (l, i) *ᵥ ζ) =
        ξ ⬝ᵥ (synthesisLMITopLeft cert.S Gl (γ ^ 2) *ᵥ ξ) -
          (Bl *ᵥ ξ) ⬝ᵥ ((synthesisLMIBotRight cert.S σ⁻¹)⁻¹ *ᵥ (Bl *ᵥ ξ)) := by
      dsimp only [Q]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, hEmb_ζ,
        Matrix.sub_mulVec, dotProduct_sub]
      congr 1
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    have hFG : modeF cert.controller (Pi.single l 1) * Gl = liftGainK (cert.K1 l) :=
      modeF_controllerOfLMI_single_mul_slackG (cert.isUnit_G1 l) (cert.G2 l) cert.K1
    have hACL_q : (modeAOL plant (Pi.single l 1) αz βz lam * Gl +
        modeBF plant (Pi.single l 1) * liftGainK (cert.K1 l)) *ᵥ q =
        modeACL plant cert.controller (Pi.single l 1) αz βz lam *ᵥ ψ := by
      rw [← hFG, ← Matrix.mul_assoc, ← Matrix.add_mul, ← Matrix.mulVec_mulVec, hGq, modeACL]
    have hCeta_q : (modeCeta plant (Pi.single l 1) lam * Gl) *ᵥ q =
        modeCeta plant (Pi.single l 1) lam *ᵥ ψ := by
      rw [← Matrix.mulVec_mulVec, hGq]
    have hCz_q : (modeCz nx ny lam * Gl) *ᵥ q = modeCz nx ny lam *ᵥ ψ := by
      rw [← Matrix.mulVec_mulVec, hGq]
    have hBl : Bl *ᵥ ξ = Sum.elim ψl (Sum.elim ηl (modeCz nx ny lam *ᵥ ψ)) := by
      dsimp only [Bl, ξ]
      rw [synthesisLMIBotLeft_mulVec, hACL_q, hCeta_q, hCz_q]
      simp [ψl, ηl]
    have hinv := synthesisLMIBotRight_inv_dotProduct_mulVec cert.S_posDef hσx ψl ηl
      (modeCz nx ny lam *ᵥ ψ)
    rw [inv_inv] at hinv
    have htop := synthesisLMITopLeft_dotProduct_mulVec (nw := nw) cert.S Gl (γ ^ 2) q e 0
    simp only [dotProduct_zero, mul_zero, add_zero] at htop
    have hcong : q ⬝ᵥ ((Glᵀ + Gl - cert.S) *ᵥ q) ≤ ψ ⬝ᵥ (cert.lyapunovP *ᵥ ψ) := by
      have hc := Matrix.dotProduct_mulVec_add_transpose_sub_le cert.S_posDef Gl q
      rwa [hGq] at hc
    have hz_nn : 0 ≤ (modeCz nx ny lam *ᵥ ψ) ⬝ᵥ (modeCz nx ny lam *ᵥ ψ) :=
      vecNormSq_nonneg _
    rw [hQ_eval, hBl, hinv] at hlow
    dsimp only [ξ] at hlow
    rw [htop] at hlow
    dsimp only [SynthesisLMICertificate.lyapunovP] at hcong ⊢
    linarith [hlow, he_nn, hcong, hz_nn]
  -- Convex combination across α
  have hψ_conv : modeACL plant cert.controller α αz βz lam *ᵥ ψ + modeBe nx ny lam *ᵥ e =
      ∑ l : Fin s, α l •
        (modeACL plant cert.controller (Pi.single l 1) αz βz lam *ᵥ ψ +
          modeBe nx ny lam *ᵥ e) := by
    rw [modeACL_convex_alpha plant cert.Bu_const cert.controller hα, Matrix.sum_mulVec]
    simp_rw [smul_add, Matrix.smul_mulVec]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, hα.2, one_smul]
  have hη_conv : modeCeta plant α lam *ᵥ ψ + modeDetae ny lam *ᵥ e =
      ∑ l : Fin s, α l •
        (modeCeta plant (Pi.single l 1) lam *ᵥ ψ + modeDetae ny lam *ᵥ e) := by
    rw [modeCeta_convex_alpha plant α lam, Matrix.sum_mulVec]
    simp_rw [smul_add, Matrix.smul_mulVec]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, hα.2, one_smul]
  have hψ_jensen := Matrix.dotProduct_mulVec_sum_smul_le cert.lyapunovP_posDef.posSemidef
    (fun l ↦ modeACL plant cert.controller (Pi.single l 1) αz βz lam *ᵥ ψ + modeBe nx ny lam *ᵥ e)
    hα.1 hα.2
  have hη_jensen := Matrix.dotProduct_mulVec_sum_smul_le
    (Matrix.PosDef.one (n := Fin ny)).posSemidef
    (fun l ↦ modeCeta plant (Pi.single l 1) lam *ᵥ ψ + modeDetae ny lam *ᵥ e)
    hα.1 hα.2
  simp only [Matrix.one_mulVec] at hη_jensen
  have hη_jensen' := mul_le_mul_of_nonneg_left hη_jensen hσ.le
  rw [Finset.mul_sum] at hη_jensen'
  have hsum_vert : ∑ l : Fin s,
      (α l * ((modeACL plant cert.controller (Pi.single l 1) αz βz lam *ᵥ ψ +
          modeBe nx ny lam *ᵥ e) ⬝ᵥ
        (cert.lyapunovP *ᵥ (modeACL plant cert.controller (Pi.single l 1) αz βz lam *ᵥ ψ +
          modeBe nx ny lam *ᵥ e))) +
      σ * (α l * ((modeCeta plant (Pi.single l 1) lam *ᵥ ψ + modeDetae ny lam *ᵥ e) ⬝ᵥ
        (modeCeta plant (Pi.single l 1) lam *ᵥ ψ + modeDetae ny lam *ᵥ e)))) ≤
      ∑ l : Fin s, α l * (ψ ⬝ᵥ (cert.lyapunovP *ᵥ ψ) + e ⬝ᵥ e - μ * (ψ ⬝ᵥ ψ)) := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hl := mul_le_mul_of_nonneg_left (hvert l) (hα.1 l)
    linarith
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hα.2, one_mul] at hsum_vert
  rw [← hψ_conv] at hψ_jensen
  rw [← hη_conv] at hη_jensen'
  linarith [hψ_jensen, hη_jensen', hsum_vert]

/-- Any `SynthesisLMICertificate` with `0 < ny` and `0 < σ` enforces $\sigma \lambda_{\max}^2 < 1$
via the $(e, \hat{\eta})$ Schur-complement diagonal block. -/
theorem sigma_mul_lamMax_sq_lt_one_of_certificate {nθ nx nw nu ny s : ℕ} [NeZero s]
    {plant : PolytopicLPVAgent nθ nx nw nu ny s} {αz βz σ γ lamMin lamMax : ℝ}
    (hny : 0 < ny) (hσ : 0 < σ)
    (cert : SynthesisLMICertificate plant αz βz σ γ lamMin lamMax) :
    σ * lamMax ^ 2 < 1 := by
  let e : Fin ny → ℝ := Pi.single ⟨0, hny⟩ 1
  let ξ : LMIInputIdx nx ny nw → ℝ := Sum.elim 0 (Sum.elim e 0)
  have he_dot : e ⬝ᵥ e = 1 := by simp [e]
  have hξ : ξ ≠ 0 := fun h0 ↦ by simpa [ξ, e] using congr_fun h0 (Sum.inr (Sum.inl ⟨0, hny⟩))
  have hD := synthesisLMIBotRight_posDef cert.S_posDef (inv_pos.mpr hσ)
  let G0 := slackG (cert.G1 0) (cert.G2 0)
  let B0 := synthesisLMIBotLeft (nw := nw) plant (Pi.single 0 1) αz βz lamMax G0
    (liftGainK (cert.K1 0))
  have hM_blocks : (Matrix.fromBlocks (synthesisLMITopLeft cert.S G0 (γ ^ 2))
      B0ᵀ B0ᵀᵀ (synthesisLMIBotRight cert.S σ⁻¹)).PosDef := by
    simpa [B0, G0, synthesisLMIMatrix, Matrix.transpose_transpose] using cert.lmi_max 0
  have hlt := Matrix.dotProduct_mulVec_inv_mul_lt_of_posDef_fromBlocks₂₂ hM_blocks hD hξ
  dsimp only [ξ, B0] at hlt
  rw [Matrix.transpose_transpose, synthesisLMITopLeft_dotProduct_mulVec, synthesisLMIBotLeft_mulVec,
    synthesisLMIBotRight_inv_dotProduct_mulVec cert.S_posDef (inv_pos.mpr hσ)] at hlt
  simp only [Matrix.mulVec_zero, zero_add, add_zero, dotProduct_zero, mul_zero,
    inv_inv, he_dot] at hlt
  have hnn : 0 ≤ (modeBe nx ny lamMax *ᵥ e) ⬝ᵥ
      (cert.S⁻¹ *ᵥ (modeBe nx ny lamMax *ᵥ e)) := by
    simpa [star_trivial] using
      cert.S_posDef.inv.posSemidef.dotProduct_mulVec_nonneg (modeBe nx ny lamMax *ᵥ e)
  have hdet : (modeDetae ny lamMax *ᵥ e) ⬝ᵥ (modeDetae ny lamMax *ᵥ e) = lamMax ^ 2 := by
    rw [modeDetae, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, he_dot]
    ring
  rw [hdet] at hlt
  linarith

/-- Scalar $2 \times 2$ symmetric inner slack matrix
$G_1 = \begin{bmatrix} g_{xx} & g_{xz} \\ g_{xz} & g_{zz} \end{bmatrix}$ on
`AgentInnerIdx 1 1`. -/
def scalarG12 (gxx gxz gzz : ℝ) : Matrix (AgentInnerIdx 1 1) (AgentInnerIdx 1 1) ℝ :=
  Matrix.fromBlocks (gxx • 1) (gxz • 1) (gxz • 1) (gzz • 1)

private lemma scalarG12_mul_adj (gxx gxz gzz : ℝ) :
    scalarG12 gxx gxz gzz * scalarG12 gzz (-gxz) gxx = (gxx * gzz - gxz ^ 2) • 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [scalarG12, Matrix.mul_apply, Fintype.sum_sum_type] <;> ring

private lemma scalarG12_inv {gxx gxz gzz : ℝ} (hdet : 0 < gxx * gzz - gxz ^ 2) :
    (scalarG12 gxx gxz gzz)⁻¹ =
      (gxx * gzz - gxz ^ 2)⁻¹ • scalarG12 gzz (-gxz) gxx := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, scalarG12_mul_adj, smul_smul, inv_mul_cancel₀ hdet.ne', one_smul]

/-- Explicit formula for `(controllerOfLMI G1 K1).Fx l` when `G1 l = scalarG12 gxx gxz gzz` and
$\det G_1^l = g_{xx} g_{zz} - g_{xz}^2 > 0$. -/
theorem controllerOfLMI_scalarG12_fx {s : ℕ}
    {G1 : Fin s → Matrix (AgentInnerIdx 1 1) (AgentInnerIdx 1 1) ℝ}
    {gxx gxz gzz : ℝ} {l : Fin s} (hG1 : G1 l = scalarG12 gxx gxz gzz)
    (hdet : 0 < gxx * gzz - gxz ^ 2)
    (K1 : Fin s → Matrix (Fin 1) (AgentInnerIdx 1 1) ℝ) :
    (controllerOfLMI G1 K1).Fx l 0 0 =
      (K1 l 0 (Sum.inl 0) * gzz - K1 l 0 (Sum.inr 0) * gxz) / (gxx * gzz - gxz ^ 2) := by
  change (K1 l * (G1 l)⁻¹) 0 (Sum.inl 0) = _
  rw [hG1, scalarG12_inv hdet]
  simp [scalarG12, Matrix.mul_apply, Fintype.sum_sum_type]
  ring

/-- Explicit formula for `(controllerOfLMI G1 K1).Fzeta l` when `G1 l = scalarG12 gxx gxz gzz` and
$\det G_1^l = g_{xx} g_{zz} - g_{xz}^2 > 0$. -/
theorem controllerOfLMI_scalarG12_fzeta {s : ℕ}
    {G1 : Fin s → Matrix (AgentInnerIdx 1 1) (AgentInnerIdx 1 1) ℝ}
    {gxx gxz gzz : ℝ} {l : Fin s} (hG1 : G1 l = scalarG12 gxx gxz gzz)
    (hdet : 0 < gxx * gzz - gxz ^ 2)
    (K1 : Fin s → Matrix (Fin 1) (AgentInnerIdx 1 1) ℝ) :
    (controllerOfLMI G1 K1).Fzeta l 0 0 =
      (-K1 l 0 (Sum.inl 0) * gxz + K1 l 0 (Sum.inr 0) * gxx) / (gxx * gzz - gxz ^ 2) := by
  change (K1 l * (G1 l)⁻¹) 0 (Sum.inr 0) = _
  rw [hG1, scalarG12_inv hdet]
  simp [scalarG12, Matrix.mul_apply, Fintype.sum_sum_type]
  ring

/-- Scalar ($n_x = n_w = n_u = n_y = 1$) quadratic criterion for `synthesisLMIMatrix` with
symmetric $2 \times 2$ inner slack `G1 = scalarG12 gxx gxz gzz` ($g_{xx} > 0$,
$g_{xx} g_{zz} - g_{xz}^2 > 0$, $g_2 > 0$, $\sigma > 0$) and $S = G = \mathrm{diag}(G_1, g_2)$. -/
theorem synthesisLMIMatrix_scalar_posDef {nθ s : ℕ}
    (plant : PolytopicLPVAgent nθ 1 1 1 1 s) (α : Fin s → ℝ) (αz βz lam : ℝ)
    (K1 : Matrix (Fin 1) (AgentInnerIdx 1 1) ℝ) {gxx gxz gzz g2 t σ : ℝ}
    (hgxx : 0 < gxx) (hdet : 0 < gxx * gzz - gxz ^ 2) (hg2 : 0 < g2) (hσ : 0 < σ)
    (hsc : ∀ x zeta ztilde e r w : ℝ,
      (x ≠ 0 ∨ zeta ≠ 0 ∨ ztilde ≠ 0 ∨ e ≠ 0 ∨ r ≠ 0 ∨ w ≠ 0) →
      let a := plant.evalA α 0 0
      let bw := plant.evalBw α 0 0
      let bu := plant.evalBu α 0 0
      let cy := plant.evalCy α 0 0
      let kx := K1 0 (Sum.inl 0)
      let kz := K1 0 (Sum.inr 0)
      let p0 := a * (gxx * x + gxz * zeta) + bu * (kx * x + kz * zeta) + bw * w
      let p1 := (gxz * x + gzz * zeta) + lam * r - lam * cy * (gxx * x + gxz * zeta) - lam * e
      let p2 := -g2 * αz * ztilde + βz * r - βz * cy * (gxx * x + gxz * zeta)
      (gxx * gzz - gxz ^ 2)⁻¹ * (gzz * p0 ^ 2 - 2 * gxz * p0 * p1 + gxx * p1 ^ 2) +
        g2⁻¹ * p2 ^ 2 +
        σ * (lam * r - lam * cy * (gxx * x + gxz * zeta) - lam * e) ^ 2 +
        (lam * g2 * ztilde) ^ 2 <
        gxx * x ^ 2 + 2 * gxz * x * zeta + gzz * zeta ^ 2 + g2 * ztilde ^ 2 +
          e ^ 2 + t * (r ^ 2 + w ^ 2)) :
    let S : Matrix (AgentStateIdx 1 1) (AgentStateIdx 1 1) ℝ :=
      slackG (scalarG12 gxx gxz gzz) (g2 • 1)
    (synthesisLMIMatrix plant α αz βz lam S S (liftGainK K1) t σ⁻¹).PosDef ∧ S.PosDef := by
  let G1 := scalarG12 gxx gxz gzz
  let S : Matrix (AgentStateIdx 1 1) (AgentStateIdx 1 1) ℝ := slackG G1 (g2 • 1)
  have hS_quad : ∀ ψ : AgentStateIdx 1 1 → ℝ,
      ψ ⬝ᵥ (S *ᵥ ψ) = gxx * ψ (Sum.inl 0) ^ 2 +
        2 * gxz * ψ (Sum.inl 0) * ψ (Sum.inr (Sum.inl 0)) +
        gzz * ψ (Sum.inr (Sum.inl 0)) ^ 2 + g2 * ψ (Sum.inr (Sum.inr 0)) ^ 2 := fun ψ ↦ by
    simp [S, G1, scalarG12, slackG, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    ring
  have hS_pos : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun ψ hψ ↦ ?_⟩
    · ext i j; rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
        fin_cases i <;> fin_cases j <;> simp [S, G1, scalarG12, slackG]
    · rw [star_trivial, hS_quad ψ]
      have hsq : gxx * (gxx * ψ (Sum.inl 0) ^ 2 +
          2 * gxz * ψ (Sum.inl 0) * ψ (Sum.inr (Sum.inl 0)) +
          gzz * ψ (Sum.inr (Sum.inl 0)) ^ 2 + g2 * ψ (Sum.inr (Sum.inr 0)) ^ 2) =
          (gxx * ψ (Sum.inl 0) + gxz * ψ (Sum.inr (Sum.inl 0))) ^ 2 +
            (gxx * gzz - gxz ^ 2) * ψ (Sum.inr (Sum.inl 0)) ^ 2 +
            gxx * g2 * ψ (Sum.inr (Sum.inr 0)) ^ 2 := by ring
      by_contra hle
      have hnonpos : (gxx * ψ (Sum.inl 0) + gxz * ψ (Sum.inr (Sum.inl 0))) ^ 2 +
          (gxx * gzz - gxz ^ 2) * ψ (Sum.inr (Sum.inl 0)) ^ 2 +
          gxx * g2 * ψ (Sum.inr (Sum.inr 0)) ^ 2 ≤ 0 := by nlinarith [hsq]
      have hz2 : ψ (Sum.inr (Sum.inr 0)) = 0 := by
        by_contra hne
        nlinarith [mul_pos (mul_pos hgxx hg2) (sq_pos_of_ne_zero hne),
          sq_nonneg (gxx * ψ (Sum.inl 0) + gxz * ψ (Sum.inr (Sum.inl 0))),
          mul_nonneg hdet.le (sq_nonneg (ψ (Sum.inr (Sum.inl 0))))]
      have hz1 : ψ (Sum.inr (Sum.inl 0)) = 0 := by
        by_contra hne
        nlinarith [mul_pos hdet (sq_pos_of_ne_zero hne),
          sq_nonneg (gxx * ψ (Sum.inl 0) + gxz * ψ (Sum.inr (Sum.inl 0))),
          mul_nonneg (mul_pos hgxx hg2).le (sq_nonneg (ψ (Sum.inr (Sum.inr 0))))]
      have hz0 : ψ (Sum.inl 0) = 0 := by
        rw [hz1, hz2] at hnonpos
        simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] at hnonpos
        exact (mul_eq_zero.mp
          (sq_eq_zero_iff.mp (le_antisymm hnonpos (sq_nonneg _)))).resolve_left hgxx.ne'
      apply hψ; ext idx; rcases idx with i | (i | i) <;> fin_cases i
      · exact hz0
      · exact hz1
      · exact hz2
  have hS_symm : Sᵀ = S := Matrix.isHermitian_iff_isSymm.mp hS_pos.isHermitian
  have hS_inv : S⁻¹ = slackG ((gxx * gzz - gxz ^ 2)⁻¹ • scalarG12 gzz (-gxz) gxx) (g2⁻¹ • 1) := by
    refine Matrix.inv_eq_right_inv ?_
    have hmul : G1 * ((gxx * gzz - gxz ^ 2)⁻¹ • scalarG12 gzz (-gxz) gxx) = 1 := by
      dsimp only [G1]
      rw [Matrix.mul_smul, scalarG12_mul_adj, smul_smul, inv_mul_cancel₀ hdet.ne', one_smul]
    have hg2_mul : (g2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (g2⁻¹ • 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, mul_inv_cancel₀ hg2.ne', one_smul]
    ext i j; rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      fin_cases i <;> fin_cases j <;>
      simp [S, slackG, Matrix.mul_apply, Fintype.sum_sum_type]
    · simpa [S, slackG, Matrix.mul_apply, Fintype.sum_sum_type] using
        congr_fun₂ hmul (Sum.inl 0) (Sum.inl 0)
    · simpa [S, slackG, Matrix.mul_apply, Fintype.sum_sum_type] using
        congr_fun₂ hmul (Sum.inl 0) (Sum.inr 0)
    · simpa [S, slackG, Matrix.mul_apply, Fintype.sum_sum_type] using
        congr_fun₂ hmul (Sum.inr 0) (Sum.inl 0)
    · simpa [S, slackG, Matrix.mul_apply, Fintype.sum_sum_type] using
        congr_fun₂ hmul (Sum.inr 0) (Sum.inr 0)
    · simpa [S, slackG, Matrix.mul_apply, Fintype.sum_sum_type] using congr_fun₂ hg2_mul 0 0
  have hS_inv_quad : ∀ ψ : AgentStateIdx 1 1 → ℝ, ψ ⬝ᵥ (S⁻¹ *ᵥ ψ) = (gxx * gzz - gxz ^ 2)⁻¹ *
      (gzz * ψ (Sum.inl 0) ^ 2 - 2 * gxz * ψ (Sum.inl 0) * ψ (Sum.inr (Sum.inl 0)) +
        gxx * ψ (Sum.inr (Sum.inl 0)) ^ 2) + g2⁻¹ * ψ (Sum.inr (Sum.inr 0)) ^ 2 := fun ψ ↦ by
    rw [hS_inv]; simp [scalarG12, slackG, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; ring
  have hσx : 0 < σ⁻¹ := inv_pos.mpr hσ
  have hD : (synthesisLMIBotRight S σ⁻¹).PosDef := synthesisLMIBotRight_posDef hS_pos hσx
  have htop_symm : (synthesisLMITopLeft (nw := 1) S S t).IsHermitian := by
    ext i j; rcases i with (i | (i | i)) | (i | (i | i)) <;>
      rcases j with (j | (j | j)) | (j | (j | j)) <;>
      fin_cases i <;> fin_cases j <;> simp [synthesisLMITopLeft, S, G1, scalarG12, slackG]
  refine ⟨?_, hS_pos⟩
  have hM_eq : synthesisLMIMatrix plant α αz βz lam S S (liftGainK K1) t σ⁻¹ =
      Matrix.fromBlocks (synthesisLMITopLeft S S t)
        (synthesisLMIBotLeft plant α αz βz lam S (liftGainK K1))ᵀ
        ((synthesisLMIBotLeft plant α αz βz lam S (liftGainK K1))ᵀ)ᵀ
        (synthesisLMIBotRight S σ⁻¹) := by simp [synthesisLMIMatrix, Matrix.transpose_transpose]
  rw [hM_eq, Matrix.fromBlocks_posDef_iff_of_posDef₂₂ _ _ hD,
    Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨htop_symm.sub (by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        (hD.inv.posSemidef.conjTranspose_mul_mul_same
          (synthesisLMIBotLeft plant α αz βz lam S (liftGainK K1))).isHermitian), fun ξ hξ ↦ ?_⟩
  let ψ : AgentStateIdx 1 1 → ℝ := ξ ∘ Sum.inl
  let e : Fin 1 → ℝ := ξ ∘ Sum.inr ∘ Sum.inl
  let f : AgentExogIdx 1 1 → ℝ := ξ ∘ Sum.inr ∘ Sum.inr
  have hξ_eq : ξ = Sum.elim ψ (Sum.elim e f) := by ext x; rcases x with x | (x | x) <;> rfl
  rw [hξ_eq] at hξ ⊢
  have hne : ψ (Sum.inl 0) ≠ 0 ∨ ψ (Sum.inr (Sum.inl 0)) ≠ 0 ∨ ψ (Sum.inr (Sum.inr 0)) ≠ 0 ∨
      e 0 ≠ 0 ∨ f (Sum.inl 0) ≠ 0 ∨ f (Sum.inr 0) ≠ 0 := by
    by_contra h; push Not at h; apply hξ; ext idx
    rcases idx with (i | (i | i)) | (i | (i | i)) <;> fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2
  have hlt := hsc (ψ (Sum.inl 0)) (ψ (Sum.inr (Sum.inl 0))) (ψ (Sum.inr (Sum.inr 0)))
    (e 0) (f (Sum.inl 0)) (f (Sum.inr 0)) hne
  dsimp only at hlt
  have htop := synthesisLMITopLeft_dotProduct_mulVec S S t ψ e f
  rw [hS_symm, add_sub_cancel_right] at htop
  have hbot := synthesisLMIBotLeft_mulVec plant α αz βz lam S (liftGainK K1) ψ e f
  let ψ' := (modeAOL plant α αz βz lam * S + modeBF plant α * liftGainK K1) *ᵥ ψ +
    modeBe 1 1 lam *ᵥ e + modeBf plant α βz lam *ᵥ f
  let η' := (modeCeta plant α lam * S) *ᵥ ψ + modeDetae 1 lam *ᵥ e + modeDetaf 1 1 lam *ᵥ f
  let z' := (modeCz 1 1 lam * S) *ᵥ ψ
  have hinv := synthesisLMIBotRight_inv_dotProduct_mulVec hS_pos hσx ψ' η' z'
  rw [inv_inv, hS_inv_quad ψ'] at hinv
  have hsub : Sum.elim ψ (Sum.elim e f) ⬝ᵥ
      ((synthesisLMITopLeft S S t -
        (synthesisLMIBotLeft plant α αz βz lam S (liftGainK K1))ᵀ *
          (synthesisLMIBotRight S σ⁻¹)⁻¹ *
          ((synthesisLMIBotLeft plant α αz βz lam S (liftGainK K1))ᵀ)ᵀ) *ᵥ
        Sum.elim ψ (Sum.elim e f)) =
      Sum.elim ψ (Sum.elim e f) ⬝ᵥ (synthesisLMITopLeft S S t *ᵥ Sum.elim ψ (Sum.elim e f)) -
        (synthesisLMIBotLeft plant α αz βz lam S (liftGainK K1) *ᵥ Sum.elim ψ (Sum.elim e f)) ⬝ᵥ
          ((synthesisLMIBotRight S σ⁻¹)⁻¹ *ᵥ
            (synthesisLMIBotLeft plant α αz βz lam S (liftGainK K1) *ᵥ
              Sum.elim ψ (Sum.elim e f))) := by
    rw [Matrix.transpose_transpose, Matrix.sub_mulVec, dotProduct_sub]; congr 1
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  have he_dot : e ⬝ᵥ e = (e 0) ^ 2 := by simp [dotProduct, sq]
  have hf_dot : f ⬝ᵥ f = (f (Sum.inl 0)) ^ 2 + (f (Sum.inr 0)) ^ 2 := by
    simp [dotProduct, Fintype.sum_sum_type, sq]
  have hS_mulVec : S *ᵥ ψ =
      Sum.elim (fun _ ↦ gxx * ψ (Sum.inl 0) + gxz * ψ (Sum.inr (Sum.inl 0)))
        (Sum.elim (fun _ ↦ gxz * ψ (Sum.inl 0) + gzz * ψ (Sum.inr (Sum.inl 0)))
          (fun _ ↦ g2 * ψ (Sum.inr (Sum.inr 0)))) := by
    ext idx; rcases idx with i | (i | i) <;> fin_cases i <;>
      simp [S, G1, scalarG12, slackG, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hψ'0 : ψ' (Sum.inl 0) =
      plant.evalA α 0 0 * (gxx * ψ (Sum.inl 0) + gxz * ψ (Sum.inr (Sum.inl 0))) +
        plant.evalBu α 0 0 *
          (K1 0 (Sum.inl 0) * ψ (Sum.inl 0) + K1 0 (Sum.inr 0) * ψ (Sum.inr (Sum.inl 0))) +
        plant.evalBw α 0 0 * f (Sum.inr 0) := by
    simp only [ψ', Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hS_mulVec]
    simp [modeAOL, modeBF, liftGainK, modeBe, modeBf, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Fintype.sum_sum_type]; ring
  have hψ'1 : ψ' (Sum.inr (Sum.inl 0)) =
      (gxz * ψ (Sum.inl 0) + gzz * ψ (Sum.inr (Sum.inl 0))) + lam * f (Sum.inl 0) -
        lam * plant.evalCy α 0 0 * (gxx * ψ (Sum.inl 0) + gxz * ψ (Sum.inr (Sum.inl 0))) -
        lam * e 0 := by
    simp only [ψ', Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hS_mulVec]
    simp [modeAOL, modeBF, liftGainK, modeBe, modeBf, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Fintype.sum_sum_type]; ring
  have hψ'2 : ψ' (Sum.inr (Sum.inr 0)) =
      -g2 * αz * ψ (Sum.inr (Sum.inr 0)) + βz * f (Sum.inl 0) -
        βz * plant.evalCy α 0 0 * (gxx * ψ (Sum.inl 0) + gxz * ψ (Sum.inr (Sum.inl 0))) := by
    simp only [ψ', Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hS_mulVec]
    simp [modeAOL, modeBF, liftGainK, modeBe, modeBf, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Fintype.sum_sum_type]; ring
  have hη'_dot : η' ⬝ᵥ η' =
      (lam * f (Sum.inl 0) -
        lam * plant.evalCy α 0 0 * (gxx * ψ (Sum.inl 0) + gxz * ψ (Sum.inr (Sum.inl 0))) -
        lam * e 0) ^ 2 := by
    have hη'0 : η' 0 = lam * f (Sum.inl 0) -
        lam * plant.evalCy α 0 0 * (gxx * ψ (Sum.inl 0) + gxz * ψ (Sum.inr (Sum.inl 0))) -
        lam * e 0 := by
      simp only [η', ← Matrix.mulVec_mulVec, hS_mulVec]
      simp [modeCeta, modeDetae, modeDetaf, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; ring
    simp [dotProduct, hη'0, sq]
  have hz'_dot : z' ⬝ᵥ z' = (lam * g2 * ψ (Sum.inr (Sum.inr 0))) ^ 2 := by
    have hz'0 : z' 0 = lam * g2 * ψ (Sum.inr (Sum.inr 0)) := by
      simp only [z', ← Matrix.mulVec_mulVec, hS_mulVec]
      simp [modeCz, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; ring
    simp [dotProduct, hz'0, sq]
  rw [star_trivial, hsub, htop, hbot, hinv, hS_quad ψ, he_dot, hf_dot, hψ'0, hψ'1, hψ'2,
    hη'_dot, hz'_dot]
  linarith

end SynthesisLMI

end Papers.arxiv_2209_01888
