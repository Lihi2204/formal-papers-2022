module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Joseph Baader, Philipp Althaus,
   André Bardow, Manuel Dahmen, "Demand Response for Flat Nonlinear MIMO Processes using Dynamic
   Ramping Constraints", arXiv:2205.14598, https://arxiv.org/abs/2205.14598, DOI:
   https://doi.org/10.1016/j.compchemeng.2023.108171. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14598.ReactorDefs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Reactor-Separator Influence Digraph, Prolonged Solvability, and Steady-State Analysis

Formalization of the Jacobian influence digraph sparsity and 4-path input-output cover (Section 4.1,
Figure 5), the `13 × 13` prolonged structural solvability analysis (Supplementary Information
Section 3.1, Table S3), and the steady-state problem `(P_s)` feasibility and parameter-set analysis
(Section 4.2 and Supplementary Information Section 3.2) for Baader, Althaus, Bardow, and Dahmen,
*Demand Response for Flat Nonlinear MIMO Processes using Dynamic Ramping Constraints*
(`arXiv:2205.14598v1`), proved under standard Lean axioms.

## Main declarations

- **Figure 5 Jacobian influence digraph & sparsity (`ms.tex` Section 4.1, Fig. 5)**:
  `Papers.«arxiv-2205.14598».reactor_no_edge_T2_to_flashConc`,
  `Papers.«arxiv-2205.14598».reactor_no_edge_T2_to_reactorConc`,
  `Papers.«arxiv-2205.14598».reactor_no_edge_Q1_of_ne_T1`,
  `Papers.«arxiv-2205.14598».reactor_no_edge_Q1_to_flash`,
  `Papers.«arxiv-2205.14598».reactor_no_edge_Q2_of_ne_T2`,
  `Papers.«arxiv-2205.14598».reactor_no_edge_Q2_to_reactor`,
  `Papers.«arxiv-2205.14598».reactor_no_edge_Fp_to_flash`,
  `Papers.«arxiv-2205.14598».reactor_isInputOutputPathCover`,
  `Papers.«arxiv-2205.14598».caseStudy_isInputOutputPathCover_at_nominal`.
- **Table S3 prolonged structural solvability (`supplement.tex` Table S3)**:
  `Papers.«arxiv-2205.14598».tableS3Incidence`, `Papers.«arxiv-2205.14598».tableS3Perm`,
  `Papers.«arxiv-2205.14598».tableS3Incidence_isStructurallySolvable`.
- **Steady-state problem `(P_s)` (`ms.tex` §4.2, `supplement.tex` §3.2)**:
  `Papers.«arxiv-2205.14598».IsReactorSteadyState`,
  `Papers.«arxiv-2205.14598».reactorSteadyHeating`,
  `Papers.«arxiv-2205.14598».tableS1Process_steadyState_cA1_gt`,
  `Papers.«arxiv-2205.14598».not_exists_steadyState_tableS1Process`,
  `Papers.«arxiv-2205.14598».exists_steadyState_caseStudySimProcess_at_ρNom`,
  `Papers.«arxiv-2205.14598».exists_steadyState_caseStudySimProcess`,
  `Papers.«arxiv-2205.14598».caseStudy_steadyState_isInputOutputPathCover`.

## Source correspondence

- `ms.tex`: flat output selection and graph condition (`ll. 573–587`,
  `\label{fig:DRMIMO_graph_case_study}`), and operating strategy (`ll. 588–598`).
- `supplement.tex`: `13 × 13` structural incidence matrix
  (`ll. 273–303`, `\label{tab:DRMIMOSI_case_sudy_incidence}`), and steady-state optimization `(P_s)`
  (`ll. 305–363`, `\label{eq:DRMIMOSI_opt_ss_obj}`–`\label{eq:DRMIMOSI_opt_ss_5}`).
-/

public section

namespace Papers.arxiv_2205_14598

open Filter Set

/-! ### Figure 5 Jacobian influence digraph, sparsity, and 4-path cover (`ms.tex` Section 4.1) -/

private lemma differentiableAt_coord {n : ℕ} (j : Fin n) (x₀ : Fin n → ℝ) :
    DifferentiableAt ℝ (fun x : Fin n → ℝ ↦ x j) x₀ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).differentiableAt

private lemma fderiv_apply_single_eq_deriv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    {j : Fin n} {d : ℝ} (hf : DifferentiableAt ℝ f x₀)
    (hd : HasDerivAt (fun t : ℝ ↦ f (x₀ + t • Pi.single j (1 : ℝ))) d 0) :
    fderiv ℝ f x₀ (Pi.single j 1) = d := by
  have hcurve : HasDerivAt (fun t : ℝ ↦ x₀ + t • Pi.single j (1 : ℝ)) (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add x₀
  have hf' : HasFDerivAt f (fderiv ℝ f x₀) (x₀ + (0 : ℝ) • Pi.single j (1 : ℝ)) := by
    simpa using hf.hasFDerivAt
  exact ((hf'.comp_hasDerivAt 0 hcurve).deriv).symm.trans hd.deriv

private lemma fderiv_single_eq_zero_of_indep {n : ℕ} {f : (Fin n → ℝ) → ℝ} (x₀ : Fin n → ℝ)
    (j : Fin n) (hind : ∀ t : ℝ, f (x₀ + t • Pi.single j (1 : ℝ)) = f x₀) :
    fderiv ℝ f x₀ (Pi.single j 1) = 0 := by
  by_cases hf : DifferentiableAt ℝ f x₀
  · refine fderiv_apply_single_eq_deriv hf ?_
    rw [show (fun t : ℝ ↦ f (x₀ + t • Pi.single j (1 : ℝ))) = fun _ ↦ f x₀ from funext hind]
    exact hasDerivAt_const (0 : ℝ) (f x₀)
  · simp [fderiv_zero_of_not_differentiableAt hf]

private lemma fderiv_affine_u_single {g : (Fin 4 → ℝ) → ℝ} (c₀ c₁ c₂ c₃ d : ℝ)
    (hg : ∀ u', g u' = c₀ * u' 0 + c₁ * u' 1 + c₂ * u' 2 + c₃ * u' 3 + d)
    (u : Fin 4 → ℝ) (k : Fin 4) :
    fderiv ℝ g u (Pi.single k 1) = ![c₀, c₁, c₂, c₃] k := by
  let proj := fun j : Fin 4 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j
  let L : (Fin 4 → ℝ) →L[ℝ] ℝ := c₀ • proj 0 + c₁ • proj 1 + c₂ • proj 2 + c₃ • proj 3
  have hEq : g = fun u' ↦ L u' + d := by
    ext u'
    simp only [L, proj, add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact hg u'
  rw [hEq, (L.hasFDerivAt.add_const d).fderiv]
  fin_cases k <;> simp [L, proj]

private lemma differentiableAt_reactorRHS_four (p : ReactorProcess) (x₀ : Fin 6 → ℝ)
    (u₀ : Fin 4 → ℝ) (ρ : ℝ) (hDen : flashDenom p (x₀ 3) (x₀ 4) ≠ 0) :
    DifferentiableAt ℝ (fun x ↦ reactorRHS p x u₀ ρ 4) x₀ := by
  have h1 := differentiableAt_coord (1 : Fin 6) x₀
  have h3 := differentiableAt_coord (3 : Fin 6) x₀; have h4 := differentiableAt_coord (4 : Fin 6) x₀
  have hfd : DifferentiableAt ℝ (fun x : Fin 6 → ℝ ↦ flashDenom p (x 3) (x 4)) x₀ := by
    simp only [flashDenom_def]
    exact ((h3.const_mul p.αA).fun_add (h4.const_mul p.αB)).fun_add
      ((((differentiableAt_const (𝕜 := ℝ) (1 : ℝ)).fun_sub h3).fun_sub h4).const_mul p.αC)
  have hcbv : DifferentiableAt ℝ (fun x : Fin 6 → ℝ ↦ vaporCBv p (x 3) (x 4)) x₀ := by
    rw [show (fun x : Fin 6 → ℝ ↦ vaporCBv p (x 3) (x 4)) = fun x ↦
      (p.αB * x 4) * (flashDenom p (x 3) (x 4))⁻¹ by ext x; rw [vaporCBv_def, div_eq_mul_inv]]
    exact (h4.const_mul p.αB).fun_mul (hfd.inv hDen)
  simp only [reactorRHS_apply_four]
  exact ((h1.fun_sub h4).const_mul ((ρ + u₀ 0) / p.V₂)).fun_sub
    ((hcbv.fun_sub h4).const_mul (ρ / p.V₂))

private lemma differentiableAt_reactorRHS_zero (p : ReactorProcess) (x₀ : Fin 6 → ℝ)
    (u₀ : Fin 4 → ℝ) (ρ : ℝ) (hR : p.R ≠ 0) (hT1 : x₀ 2 ≠ 0) :
    DifferentiableAt ℝ (fun x ↦ reactorRHS p x u₀ ρ 0) x₀ := by
  have h0 := differentiableAt_coord (0 : Fin 6) x₀
  have h2 := differentiableAt_coord (2 : Fin 6) x₀; have h3 := differentiableAt_coord (3 : Fin 6) x₀
  have hexp : DifferentiableAt ℝ (fun x : Fin 6 → ℝ ↦ Real.exp (-p.E₁ / (p.R * x 2))) x₀ := by
    rw [show (fun x : Fin 6 → ℝ ↦ Real.exp (-p.E₁ / (p.R * x 2))) =
      fun x ↦ Real.exp (-p.E₁ * (p.R * x 2)⁻¹) by ext x; rw [div_eq_mul_inv]]
    exact (((h2.const_mul p.R).inv (mul_ne_zero hR hT1)).const_mul (-p.E₁)).exp
  have hr1 : DifferentiableAt ℝ (fun x : Fin 6 → ℝ ↦ reactionRate₁ p (x 0) (x 2)) x₀ := by
    simp only [reactionRate₁_def]; exact (h0.const_mul p.k₁).fun_mul hexp
  simp only [reactorRHS_apply_zero]
  exact ((((differentiableAt_const (𝕜 := ℝ) p.cA0).fun_sub h0).const_mul
    ((ρ + u₀ 1) / p.V₁)).fun_add ((h3.fun_sub h0).const_mul ((u₀ 0 - u₀ 1) / p.V₁))).fun_sub hr1

/-- **Figure 5 sparsity (`T₂` → flash concentrations)**: flash temperature `T₂` (`x 5`) has zero
partial derivative in both flash concentration balances `ẋ₃` (`c_{A2}`) and `ẋ₄` (`c_{B2}`). -/
theorem reactor_no_edge_T2_to_flashConc (p : ReactorProcess) (x : Fin 6 → ℝ) (u : Fin 4 → ℝ)
    (ρ : ℝ) :
    ¬ (Digraph.jacobianInfluenceDigraph (fun x u ↦ reactorRHS p x u ρ) x u).Adj (.inl 5) (.inl 3) ∧
    ¬ (Digraph.jacobianInfluenceDigraph (fun x u ↦ reactorRHS p x u ρ) x u).Adj (.inl 5) (.inl 4) :=
  ⟨by rw [Digraph.jacobianInfluenceDigraph_adj_inl_inl, not_not]
      exact fderiv_single_eq_zero_of_indep x 5 fun t ↦ by simp [reactorRHS_apply_three],
   by rw [Digraph.jacobianInfluenceDigraph_adj_inl_inl, not_not]
      exact fderiv_single_eq_zero_of_indep x 5 fun t ↦ by simp [reactorRHS_apply_four]⟩

/-- **Figure 5 sparsity (`T₂` → reactor concentrations)**: flash temperature `T₂` (`x 5`) has zero
partial derivative in both reactor concentration balances `ẋ₀` (`c_{A1}`) and `ẋ₁` (`c_{B1}`). -/
theorem reactor_no_edge_T2_to_reactorConc (p : ReactorProcess) (x : Fin 6 → ℝ) (u : Fin 4 → ℝ)
    (ρ : ℝ) :
    ¬ (Digraph.jacobianInfluenceDigraph (fun x u ↦ reactorRHS p x u ρ) x u).Adj (.inl 5) (.inl 0) ∧
    ¬ (Digraph.jacobianInfluenceDigraph (fun x u ↦ reactorRHS p x u ρ) x u).Adj (.inl 5) (.inl 1) :=
  ⟨by rw [Digraph.jacobianInfluenceDigraph_adj_inl_inl, not_not]
      exact fderiv_single_eq_zero_of_indep x 5 fun t ↦ by simp [reactorRHS_apply_zero],
   by rw [Digraph.jacobianInfluenceDigraph_adj_inl_inl, not_not]
      exact fderiv_single_eq_zero_of_indep x 5 fun t ↦ by simp [reactorRHS_apply_one]⟩

/-- **Figure 5 sparsity (`Q₁` affects only `T₁`)**: reactor heating `Q₁` (`u 2`) has zero partial
derivative in every state equation `ẋ_i` with `i ≠ 2`. -/
theorem reactor_no_edge_Q1_of_ne_T1 (p : ReactorProcess) (x : Fin 6 → ℝ) (u : Fin 4 → ℝ) (ρ : ℝ)
    {i : Fin 6} (hi : i ≠ 2) :
    ¬ (Digraph.jacobianInfluenceDigraph (fun x u ↦ reactorRHS p x u ρ) x u).Adj
      (.inr 2) (.inl i) := by
  rw [Digraph.jacobianInfluenceDigraph_adj_inr_inl, not_not]
  refine fderiv_single_eq_zero_of_indep u 2 fun t ↦ ?_
  fin_cases i <;> first | exact (hi rfl).elim | simp

/-- **Figure 5 sparsity (`Q₁` → flash)**: reactor heating `Q₁` (`u 2`) has no influence edge to any
flash state `(c_{A2}, c_{B2}, T₂)` (`i = 3, 4, 5`). -/
theorem reactor_no_edge_Q1_to_flash (p : ReactorProcess) (x : Fin 6 → ℝ) (u : Fin 4 → ℝ) (ρ : ℝ) :
    ¬ (Digraph.jacobianInfluenceDigraph (fun x u ↦ reactorRHS p x u ρ) x u).Adj (.inr 2) (.inl 3) ∧
    ¬ (Digraph.jacobianInfluenceDigraph (fun x u ↦ reactorRHS p x u ρ) x u).Adj (.inr 2) (.inl 4) ∧
    ¬ (Digraph.jacobianInfluenceDigraph (fun x u ↦ reactorRHS p x u ρ) x u).Adj (.inr 2) (.inl 5) :=
  ⟨reactor_no_edge_Q1_of_ne_T1 p x u ρ (by decide),
   reactor_no_edge_Q1_of_ne_T1 p x u ρ (by decide),
   reactor_no_edge_Q1_of_ne_T1 p x u ρ (by decide)⟩

/-- **Figure 5 sparsity (`Q₂` affects only `T₂`)**: flash heating `Q₂` (`u 3`) has zero partial
derivative in every state equation `ẋ_i` with `i ≠ 5`. -/
theorem reactor_no_edge_Q2_of_ne_T2 (p : ReactorProcess) (x : Fin 6 → ℝ) (u : Fin 4 → ℝ) (ρ : ℝ)
    {i : Fin 6} (hi : i ≠ 5) :
    ¬ (Digraph.jacobianInfluenceDigraph (fun x u ↦ reactorRHS p x u ρ) x u).Adj
      (.inr 3) (.inl i) := by
  rw [Digraph.jacobianInfluenceDigraph_adj_inr_inl, not_not]
  refine fderiv_single_eq_zero_of_indep u 3 fun t ↦ ?_
  fin_cases i <;> first | exact (hi rfl).elim | simp

/-- **Figure 5 sparsity (`Q₂` → reactor)**: flash heating `Q₂` (`u 3`) has no influence edge to any
reactor state `(c_{A1}, c_{B1}, T₁)` (`i = 0, 1, 2`). -/
theorem reactor_no_edge_Q2_to_reactor (p : ReactorProcess) (x : Fin 6 → ℝ) (u : Fin 4 → ℝ)
    (ρ : ℝ) :
    ¬ (Digraph.jacobianInfluenceDigraph (fun x u ↦ reactorRHS p x u ρ) x u).Adj (.inr 3) (.inl 0) ∧
    ¬ (Digraph.jacobianInfluenceDigraph (fun x u ↦ reactorRHS p x u ρ) x u).Adj (.inr 3) (.inl 1) ∧
    ¬ (Digraph.jacobianInfluenceDigraph (fun x u ↦ reactorRHS p x u ρ) x u).Adj (.inr 3) (.inl 2) :=
  ⟨reactor_no_edge_Q2_of_ne_T2 p x u ρ (by decide),
   reactor_no_edge_Q2_of_ne_T2 p x u ρ (by decide),
   reactor_no_edge_Q2_of_ne_T2 p x u ρ (by decide)⟩

/-- **Figure 5 sparsity (`F_p` → flash)**: purge stream `F_p` (`u 1`) has no direct influence edge
to any flash state `(c_{A2}, c_{B2}, T₂)` (`i = 3, 4, 5`). -/
theorem reactor_no_edge_Fp_to_flash (p : ReactorProcess) (x : Fin 6 → ℝ) (u : Fin 4 → ℝ) (ρ : ℝ) :
    ¬ (Digraph.jacobianInfluenceDigraph (fun x u ↦ reactorRHS p x u ρ) x u).Adj (.inr 1) (.inl 3) ∧
    ¬ (Digraph.jacobianInfluenceDigraph (fun x u ↦ reactorRHS p x u ρ) x u).Adj (.inr 1) (.inl 4) ∧
    ¬ (Digraph.jacobianInfluenceDigraph (fun x u ↦ reactorRHS p x u ρ) x u).Adj (.inr 1) (.inl 5) :=
  ⟨by rw [Digraph.jacobianInfluenceDigraph_adj_inr_inl, not_not]
      exact fderiv_single_eq_zero_of_indep u 1 fun t ↦ by simp [reactorRHS_apply_three],
   by rw [Digraph.jacobianInfluenceDigraph_adj_inr_inl, not_not]
      exact fderiv_single_eq_zero_of_indep u 1 fun t ↦ by simp [reactorRHS_apply_four],
   by rw [Digraph.jacobianInfluenceDigraph_adj_inr_inl, not_not]
      exact fderiv_single_eq_zero_of_indep u 1 fun t ↦ by simp [reactorRHS_apply_five]⟩

/-- **Necessary graph condition for candidate flat output `(cA2, cB2, T2, cA1)` (`ms.tex` Fig. 5).**
At any operating point `(x, u, ρ)` satisfying the physical nondegeneracy conditions (nonzero
volumes, heat capacity, density, gas constant, reaction constants `k₁, E₁`, nonzero `c_{A1}, T₁`,
`c_{A1} ≠ c_{A2}`, `c_{B0} ≠ c_{B2}`, nonzero flash feed `ρ + F_B`, and nonzero flash VLE
denominator `flashDenom`), the Fréchet Jacobian influence digraph of `reactorRHS` admits the 4
vertex-disjoint input-output paths `F_B → c_{A2}`, `F_p → c_{B1} → c_{B2}`, `Q₂ → T₂`, and
`Q₁ → T₁ → c_{A1}` covering all 6 state vertices. -/
theorem reactor_isInputOutputPathCover (p : ReactorProcess) (x : Fin 6 → ℝ)
    (u : Fin 4 → ℝ) (ρ : ℝ)
    (hV₁ : p.V₁ ≠ 0) (hV₂ : p.V₂ ≠ 0) (hϱF : p.ϱF ≠ 0) (hCp : p.Cp ≠ 0)
    (hR : p.R ≠ 0) (hk₁ : p.k₁ ≠ 0) (hE₁ : p.E₁ ≠ 0)
    (hcA1 : x 0 ≠ 0) (hcA12 : x 0 ≠ x 3) (hcB02 : p.cB0 ≠ x 4)
    (hFlow : ρ + u 0 ≠ 0) (hT1 : x 2 ≠ 0)
    (hDen : flashDenom p (x 3) (x 4) ≠ 0) :
    (Digraph.jacobianInfluenceDigraph (fun x u ↦ reactorRHS p x u ρ) x u).IsInputOutputPathCover
      ![3, 4, 5, 0] := by
  let G := Digraph.jacobianInfluenceDigraph (fun x u ↦ reactorRHS p x u ρ) x u
  have he_FB_cA2 : G.AdjHom (.inr 0) (.inl 3) := ⟨by
    rw [Digraph.jacobianInfluenceDigraph_adj_inr_inl,
      fderiv_affine_u_single ((x 0 - x 3) / p.V₂) 0 0 0
        (ρ / p.V₂ * (x 0 - x 3) - ρ / p.V₂ * (vaporCAv p (x 3) (x 4) - x 3))
        (fun u' ↦ by rw [reactorRHS_apply_three]; ring) u 0]
    exact div_ne_zero (sub_ne_zero.mpr hcA12) hV₂⟩
  have he_Fp_cB1 : G.AdjHom (.inr 1) (.inl 1) := ⟨by
    rw [Digraph.jacobianInfluenceDigraph_adj_inr_inl,
      fderiv_affine_u_single ((x 4 - x 1) / p.V₁) ((p.cB0 - x 4) / p.V₁) 0 0
        (ρ / p.V₁ * (p.cB0 - x 1) + reactionRate₁ p (x 0) (x 2) -
          reactionRate₂ p (x 1) (x 2))
        (fun u' ↦ by rw [reactorRHS_apply_one]; ring) u 1]
    exact div_ne_zero (sub_ne_zero.mpr hcB02) hV₁⟩
  have he_cB1_cB2 : G.AdjHom (.inl 1) (.inl 4) := ⟨by
    rw [Digraph.jacobianInfluenceDigraph_adj_inl_inl, fderiv_apply_single_eq_deriv
      (differentiableAt_reactorRHS_four p x u ρ hDen) (d := (ρ + u 0) / p.V₂) (by
        rw [show (fun t : ℝ ↦ reactorRHS p (x + t • Pi.single 1 1) u ρ 4) = fun t ↦ (ρ + u 0) /
          p.V₂ * ((x 1 + t) - x 4) - ρ / p.V₂ * (vaporCBv p (x 3) (x 4) - x 4) by
            ext t; rw [reactorRHS_apply_four]; simp]
        exact ((((hasDerivAt_id (0 : ℝ)).const_add (x 1)).sub_const (x 4)).const_mul
          ((ρ + u 0) / p.V₂) |>.sub_const _).congr_deriv (by ring))]
    exact div_ne_zero hFlow hV₂⟩
  have he_Q2_T2 : G.AdjHom (.inr 3) (.inl 5) := ⟨by
    rw [Digraph.jacobianInfluenceDigraph_adj_inr_inl,
      fderiv_affine_u_single ((x 2 - x 5) / p.V₂) 0 0 (1 / (p.ϱF * p.Cp * p.V₂))
        (ρ / p.V₂ * (x 2 - x 5) - p.ΔHV * (ρ / (p.ϱF * p.Cp * p.V₂)))
        (fun u' ↦ by rw [reactorRHS_apply_five]; ring) u 3]
    exact one_div_ne_zero (mul_ne_zero (mul_ne_zero hϱF hCp) hV₂)⟩
  have he_Q1_T1 : G.AdjHom (.inr 2) (.inl 2) := ⟨by
    rw [Digraph.jacobianInfluenceDigraph_adj_inr_inl,
      fderiv_affine_u_single ((x 5 - x 2) / p.V₁) ((p.T₀ - x 5) / p.V₁)
        (1 / (p.ϱF * p.Cp * p.V₁)) 0
        (ρ / p.V₁ * (p.T₀ - x 2) - p.ΔH₁ / p.Cp * reactionRate₁ p (x 0) (x 2) -
          p.ΔH₂ / p.Cp * reactionRate₂ p (x 1) (x 2))
        (fun u' ↦ by rw [reactorRHS_apply_two]; ring) u 2]
    exact one_div_ne_zero (mul_ne_zero (mul_ne_zero hϱF hCp) hV₁)⟩
  have he_T1_cA1 : G.AdjHom (.inl 2) (.inl 0) := ⟨by
    rw [Digraph.jacobianInfluenceDigraph_adj_inl_inl, fderiv_apply_single_eq_deriv
      (differentiableAt_reactorRHS_zero p x u ρ hR hT1) (d := -(p.k₁ * x 0 *
        Real.exp (-p.E₁ / (p.R * x 2)) * (p.E₁ / (p.R * x 2 ^ 2)))) (by
      rw [show (fun t : ℝ ↦ reactorRHS p (x + t • Pi.single 2 1) u ρ 0) =
          fun t ↦ (ρ + u 1) / p.V₁ * (p.cA0 - x 0) + (u 0 - u 1) / p.V₁ * (x 3 - x 0) -
            p.k₁ * x 0 * Real.exp (-p.E₁ / (p.R * (x 2 + t))) by
        ext t; rw [reactorRHS_apply_zero, reactionRate₁_def]; simp]
      have hdiv := (hasDerivAt_const (0 : ℝ) (-p.E₁)).fun_div
        (by simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x 2)).const_mul p.R)
        (by simpa using mul_ne_zero hR hT1)
      refine ((hdiv.exp.const_mul (p.k₁ * x 0)).const_sub _).congr_deriv ?_
      simp only [add_zero, zero_mul, zero_sub]; field_simp [hR, hT1])]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hk₁ hcA1)
      (Real.exp_ne_zero _)) (div_ne_zero hE₁ (mul_ne_zero hR (pow_ne_zero 2 hT1))))⟩
  let P0 := (TauCeti.ArrowWalk.nil (.inr 0 : Fin 6 ⊕ Fin 4)).cons he_FB_cA2
  let P1 := ((TauCeti.ArrowWalk.nil (.inr 1 : Fin 6 ⊕ Fin 4)).cons he_Fp_cB1).cons he_cB1_cB2
  let P2 := (TauCeti.ArrowWalk.nil (.inr 3 : Fin 6 ⊕ Fin 4)).cons he_Q2_T2
  let P3 := ((TauCeti.ArrowWalk.nil (.inr 2 : Fin 6 ⊕ Fin 4)).cons he_Q1_T1).cons he_T1_cA1
  let P : ∀ k : Fin 4,
      TauCeti.ArrowWalk G.AdjHom (.inr (Equiv.swap 2 3 k)) (.inl (![3, 4, 5, 0] k))
    | 0 => P0 | 1 => P1 | 2 => P2 | 3 => P3
  have hPV : ∀ k : Fin 4, (P k).vertices =
      ![[.inr 0, .inl 3], [.inr 1, .inl 1, .inl 4], [.inr 3, .inl 5],
        [.inr 2, .inl 2, .inl 0]] k := fun k ↦ by
    fin_cases k
    · change P0.vertices = _; simp [P0]
    · change P1.vertices = _; simp [P1]
    · change P2.vertices = _; simp [P2]
    · change P3.vertices = _; simp [P3]
  rw [Digraph.isInputOutputPathCover_iff]
  refine ⟨Equiv.swap 2 3, P, fun k ↦ ?_, fun j k hjk ↦ ?_, fun i ↦ ?_⟩
  · rw [TauCeti.ArrowWalk.isPath_def, hPV k]; fin_cases k <;> decide
  · dsimp only; rw [hPV j, hPV k, List.disjoint_iff_ne]
    fin_cases j <;> fin_cases k <;> first | exact (hjk rfl).elim | decide
  · fin_cases i
    all_goals first
      | exact ⟨0, by rw [hPV 0]; decide⟩ | exact ⟨1, by rw [hPV 1]; decide⟩
      | exact ⟨2, by rw [hPV 2]; decide⟩ | exact ⟨3, by rw [hPV 3]; decide⟩

private lemma reactor_isInputOutputPathCover_caseStudy {x : Fin 6 → ℝ} {u : Fin 4 → ℝ} {ρ : ℝ}
    (hcA1 : x 0 ≠ 0) (hcA12 : x 0 ≠ x 3) (hcB02 : caseStudySimProcess.cB0 ≠ x 4)
    (hFlow : ρ + u 0 ≠ 0) (hT1 : x 2 ≠ 0)
    (hDen : flashDenom caseStudySimProcess (x 3) (x 4) ≠ 0) :
    (Digraph.jacobianInfluenceDigraph
      (fun x u ↦ reactorRHS caseStudySimProcess x u ρ) x u).IsInputOutputPathCover
      ![3, 4, 5, 0] :=
  reactor_isInputOutputPathCover caseStudySimProcess x u ρ
    (by norm_num [caseStudySimProcess_def]) (by norm_num [caseStudySimProcess_def])
    (by norm_num [caseStudySimProcess_def]) (by norm_num [caseStudySimProcess_def])
    (by norm_num [caseStudySimProcess_def]) (by norm_num [caseStudySimProcess_def])
    (by norm_num [caseStudySimProcess_def]) hcA1 hcA12 hcB02 hFlow hT1 hDen

/-- Concrete instantiation of `reactor_isInputOutputPathCover` at the nominal operating point
`x = ![0.42, 0.5, 442, cA2Nom, cB2Nom, T2Nom]`, `u = ![20, 3, 2.5e6, 1.75e6]`, `ρ = ρNom` of
`caseStudySimProcess`. -/
theorem caseStudy_isInputOutputPathCover_at_nominal :
    let x : Fin 6 → ℝ := ![0.42, 0.5, 442, cA2Nom, cB2Nom, T2Nom]
    let u : Fin 4 → ℝ := ![20, 3, 2.5e6, 1.75e6]
    (Digraph.jacobianInfluenceDigraph
      (fun x u ↦ reactorRHS caseStudySimProcess x u ρNom) x u).IsInputOutputPathCover
      ![3, 4, 5, 0] := by
  intro x u
  exact reactor_isInputOutputPathCover_caseStudy (by norm_num [x]) (by norm_num [x, cA2Nom_def])
    (by norm_num [caseStudySimProcess_def, x, cB2Nom_def]) (by norm_num [ρNom_def, u])
    (by norm_num [x])
    (by norm_num [flashDenom_def, caseStudySimProcess_def, x, cA2Nom_def, cB2Nom_def])

/-! ### Table S3 `13 × 13` prolonged structural solvability (`supplement.tex` Table S3) -/

/-- Exact `13 × 13` structural incidence matrix of Table S3 (`supplement.tex`, `ll. 273–303`)
across columns `(cA1, cB1, T1, cA2, cB2, T2, FB, Fp, Q1, Q2, FB', Fp', FB'')` and rows
`(ξ₁, ξ₂, ξ₃, ξ₄, ξ₁', ξ₂', ξ₃', ξ₄', ξ₁'', ξ₂'', ξ₄'', ξ₁''', ξ₂''')`. -/
def tableS3Incidence : Matrix (Fin 13) (Fin 13) ℝ :=
  Matrix.of fun i j ↦
    let hit : Bool := match i.1 with
      | 0 => j.1 == 3 | 1 => j.1 == 4 | 2 => j.1 == 5 | 3 => j.1 == 0
      | 4 => j.1 ∈ [0, 3, 4, 6] | 5 => j.1 ∈ [1, 3, 4, 6] | 6 => j.1 ∈ [2, 5, 6, 9]
      | 7 => j.1 ∈ [0, 2, 3, 6, 7] | 8 | 9 => j.1 ∈ [0, 1, 2, 3, 4, 6, 7, 10]
      | 10 => j.1 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11]
      | 11 | 12 => j.1 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12] | _ => false
    if hit then 1 else 0

theorem tableS3Incidence_def (i j : Fin 13) :
    tableS3Incidence i j =
      if (match i.1 with
        | 0 => j.1 == 3 | 1 => j.1 == 4 | 2 => j.1 == 5 | 3 => j.1 == 0
        | 4 => j.1 ∈ [0, 3, 4, 6] | 5 => j.1 ∈ [1, 3, 4, 6] | 6 => j.1 ∈ [2, 5, 6, 9]
        | 7 => j.1 ∈ [0, 2, 3, 6, 7] | 8 | 9 => j.1 ∈ [0, 1, 2, 3, 4, 6, 7, 10]
        | 10 => j.1 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11]
        | 11 | 12 => j.1 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12] | _ => false) then
        1 else 0 := by rfl

/-- Exact circled permutation transversal `[3, 4, 5, 0, 6, 1, 9, 2, 10, 7, 8, 12, 11]` of Table S3
(`supplement.tex`, `ll. 283–301`). -/
def tableS3Perm : Equiv.Perm (Fin 13) where
  toFun := ![3, 4, 5, 0, 6, 1, 9, 2, 10, 7, 8, 12, 11]
  invFun := ![3, 5, 7, 0, 1, 2, 4, 9, 10, 6, 8, 12, 11]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp]
theorem tableS3Perm_apply (i : Fin 13) :
    tableS3Perm i = (![3, 4, 5, 0, 6, 1, 9, 2, 10, 7, 8, 12, 11] : Fin 13 → Fin 13) i := by rfl

/-- The `13 × 13` prolonged incidence matrix `tableS3Incidence` is structurally solvable via the
circled permutation transversal `tableS3Perm` (`supplement.tex`, Table S3). -/
theorem tableS3Incidence_isStructurallySolvable : tableS3Incidence.IsStructurallySolvable := by
  rw [Matrix.isStructurallySolvable_iff_exists_perm]
  refine ⟨tableS3Perm, fun i ↦ ?_⟩
  fin_cases i <;> simp [tableS3Incidence_def]

/-! ### Steady-state problem `(P_s)` feasibility vs. Table S1 infeasibility (`ms.tex` §4.2) -/

/-- Steady-state feasibility predicate for problem `(P_s)` (`supplement.tex`, `(P_sb)`–`(P_se)`). -/
def IsReactorSteadyState (p : ReactorProcess) (x : Fin 6 → ℝ) (u : Fin 4 → ℝ) (ρ : ℝ) : Prop :=
  reactorRHS p x u ρ = 0 ∧ x 3 = cA2Nom ∧ x 4 = cB2Nom ∧ x 5 = T2Nom ∧
    tableS4Bounds.Contains x u ρ

theorem isReactorSteadyState_def (p : ReactorProcess) (x : Fin 6 → ℝ) (u : Fin 4 → ℝ) (ρ : ℝ) :
    IsReactorSteadyState p x u ρ = (reactorRHS p x u ρ = 0 ∧ x 3 = cA2Nom ∧ x 4 = cB2Nom ∧
      x 5 = T2Nom ∧ tableS4Bounds.Contains x u ρ) := by rfl

@[simp, grind =]
theorem isReactorSteadyState_iff {p : ReactorProcess} {x : Fin 6 → ℝ} {u : Fin 4 → ℝ} {ρ : ℝ} :
    IsReactorSteadyState p x u ρ ↔ reactorRHS p x u ρ = 0 ∧ x 3 = cA2Nom ∧ x 4 = cB2Nom ∧
      x 5 = T2Nom ∧ tableS4Bounds.Contains x u ρ := Iff.rfl

/-- Total steady-state heating objective `Q₁ + Q₂` minimized in `(P_sa)` (`supplement.tex:314`). -/
def reactorSteadyHeating (u : Fin 4 → ℝ) : ℝ := u 2 + u 3

theorem reactorSteadyHeating_def (u : Fin 4 → ℝ) : reactorSteadyHeating u = u 2 + u 3 := by rfl

/-- Under the literal Table S1 parameters (`α_A = 0.5, α_B = 0.25, α_C = 1`), any steady state of
the flash component `A` balance with `(c_{A2}, c_{B2}) = (cA2Nom, cB2Nom)`, `ρ > 0`, and
`F_B ≥ 0` forces `cA2Nom < c_{A1}`. -/
theorem tableS1Process_steadyState_cA1_gt {x : Fin 6 → ℝ} {u : Fin 4 → ℝ} {ρ : ℝ}
    (hss : reactorRHS tableS1Process x u ρ 3 = 0)
    (hcA2 : x 3 = cA2Nom) (hcB2 : x 4 = cB2Nom) (hρ : 0 < ρ) (hFB : 0 ≤ u 0) :
    cA2Nom < x 0 := by
  have hV₂ : tableS1Process.V₂ = 30 := by rw [tableS1Process_def]
  rw [reactorRHS_apply_three, hcA2, hcB2, hV₂] at hss
  have hcAv : vaporCAv tableS1Process cA2Nom cB2Nom = 0.22695 / 0.4273 := by
    norm_num [vaporCAv_def, flashDenom_def, tableS1Process_def, cA2Nom_def, cB2Nom_def]
  have hcAv_gt : cA2Nom < vaporCAv tableS1Process cA2Nom cB2Nom := by
    rw [hcAv, cA2Nom_def]; norm_num
  nlinarith [show (ρ + u 0) * (x 0 - cA2Nom) =
      ρ * (vaporCAv tableS1Process cA2Nom cB2Nom - cA2Nom) by linarith,
    mul_pos hρ (sub_pos.mpr hcAv_gt), show 0 < ρ + u 0 by linarith]

/-- Under the literal Table S1 parameter values (`supplement.tex`, Table S1), steady-state problem
`(P_s)` admits no feasible solution `(x, u, ρ)` within `tableS4Bounds`. -/
theorem not_exists_steadyState_tableS1Process :
    ¬ ∃ x u ρ, IsReactorSteadyState tableS1Process x u ρ := by
  rintro ⟨x, u, ρ, hode, hcA2, hcB2, -, hbox⟩
  rw [ReactorBounds.contains_iff, tableS4Bounds_def] at hbox
  rcases hbox with ⟨-, -, hx2, hu0, hu1, -, -, hρ⟩
  have h3 : reactorRHS tableS1Process x u ρ 3 = 0 := by simpa using congrFun hode 3
  have h0 : reactorRHS tableS1Process x u ρ 0 = 0 := by simpa using congrFun hode 0
  have hcA1_gt : cA2Nom < x 0 :=
    tableS1Process_steadyState_cA1_gt h3 hcA2 hcB2 (lt_of_lt_of_le (by norm_num) hρ.1) hu0.1
  have hV₁ : tableS1Process.V₁ = 30 := by rw [tableS1Process_def]
  have hcA0 : tableS1Process.cA0 = 1 := by rw [tableS1Process_def]
  rw [reactorRHS_apply_zero, hcA2, hV₁, hcA0] at h0
  have hr1_ub : 30 * reactionRate₁ tableS1Process (x 0) (x 2) < 7.9 := by
    have hbal : 30 * reactionRate₁ tableS1Process (x 0) (x 2) =
        ρ * (1 - x 0) + u 1 * (1 - cA2Nom) + u 0 * (cA2Nom - x 0) := by linarith
    have hnn : (0 : ℝ) ≤ 1 - cA2Nom := by norm_num [cA2Nom_def]
    have hρ_ub : ρ * (1 - x 0) ≤ 6.3 * (1 - cA2Nom) := by nlinarith [hρ.1, hρ.2, hcA1_gt]
    have hu1_ub := mul_le_mul_of_nonneg_right hu1.2 hnn
    have hu0_ub := mul_nonpos_of_nonneg_of_nonpos hu0.1 (show cA2Nom - x 0 ≤ 0 by linarith)
    rw [cA2Nom_def] at *; linarith [show (14.3 : ℝ) * (1 - 0.4539) = 7.80923 by norm_num]
  have hexp_lb : (2.7182818286 : ℝ)⁻¹ ^ 15 <
      Real.exp (-tableS1Process.E₁ / (tableS1Process.R * x 2)) := by
    have he : Real.exp (-15 : ℝ) = (Real.exp 1)⁻¹ ^ 15 := by
      rw [Real.exp_neg, show (15 : ℝ) = (15 : ℕ) * 1 by norm_num, Real.exp_nat_mul, inv_pow]
    have hE₁ : tableS1Process.E₁ = 5e4 := by rw [tableS1Process_def]
    have hR : tableS1Process.R = 8.314 := by rw [tableS1Process_def]
    refine lt_of_lt_of_le (pow_lt_pow_left₀ (inv_strictAnti₀ (Real.exp_pos 1)
      Real.exp_one_lt_d9) (by positivity) (by norm_num)) (he ▸ Real.exp_le_exp.mpr ?_)
    rw [hE₁, hR, neg_div, neg_le_neg_iff, div_le_iff₀ (by linarith [hx2.1])]
    nlinarith [hx2.1]
  have hr1_lb : 7.9 < 30 * reactionRate₁ tableS1Process (x 0) (x 2) := by
    rw [reactionRate₁_def]
    have hk1 : tableS1Process.k₁ = 3.21e6 := by rw [tableS1Process_def]
    have hx0 : 0.4539 < x 0 := by simpa [cA2Nom_def] using hcA1_gt
    rw [hk1]
    nlinarith [mul_lt_mul_of_pos_left hexp_lb (show (0 : ℝ) < 3.21e6 * x 0 by nlinarith),
      show (7.9 : ℝ) < 30 * (3.21e6 * 0.4539 * (2.7182818286 : ℝ)⁻¹ ^ 15) by norm_num]
  linarith

private lemma exp_neg_mem_Icc_of_bounds (n : ℕ) {a b lo hi : ℝ}
    (hr0 : 0 ≤ a / b - n) (hr1 : a / b - n ≤ 1)
    (hlo : lo ≤ ((2.719 : ℝ) ^ n * (1 + (a / b - n) + (a / b - n) ^ 2 / 2 +
      (a / b - n) ^ 3 / 6 + (a / b - n) ^ 4 * (5 / 96)))⁻¹)
    (hhi : ((2.718 : ℝ) ^ n * (1 + (a / b - n) + (a / b - n) ^ 2 / 2 +
      (a / b - n) ^ 3 / 6 - (a / b - n) ^ 4 * (5 / 96)))⁻¹ ≤ hi) :
    Real.exp (-a / b) ∈ Set.Icc lo hi := by
  let r := a / b - n; let s := 1 + r + r ^ 2 / 2 + r ^ 3 / 6; let err := r ^ 4 * (5 / 96)
  have hbd := Real.exp_bound (x := r) (abs_le.mpr ⟨by linarith, hr1⟩) (n := 4) (by norm_num)
  rw [show ∑ m ∈ Finset.range 4, r ^ m / m.factorial = s by
      rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial]; dsimp [s]; ring,
    show |r| ^ 4 * ((4 : ℕ).succ / ((4 : ℕ).factorial * (4 : ℕ) : ℝ)) = err by
      rw [abs_of_nonneg hr0]; dsimp [err]; congr 1; norm_num [Nat.factorial]] at hbd
  obtain ⟨hlo_sub, hhi_sub⟩ := abs_sub_le_iff.mp hbd
  have hs : 0 < s - err := by
    have hr4 : r ^ 4 ≤ 1 := pow_le_one₀ hr0 hr1
    have herr : err ≤ 5 / 96 := by dsimp [err]; nlinarith
    have hs1 : 1 ≤ s := by dsimp [s]; nlinarith [sq_nonneg r, pow_nonneg hr0 3]
    linarith
  have hsplit : Real.exp ((n : ℝ) + r) = (Real.exp 1) ^ n * Real.exp r := by
    rw [Real.exp_add, show (n : ℝ) = (n : ℝ) * 1 by ring, Real.exp_nat_mul]
  rw [show -a / b = -((n : ℝ) + r) by dsimp [r]; ring, Real.exp_neg]
  exact ⟨hlo.trans (inv_anti₀ (Real.exp_pos _) (by
      rw [hsplit]; exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le
        (lt_trans Real.exp_one_lt_d9 (by norm_num)).le n) (by linarith : Real.exp r ≤ s + err)
        (Real.exp_pos r).le (by positivity))),
    (inv_anti₀ (mul_pos (by positivity) hs) (by
      rw [hsplit]; exact mul_le_mul (pow_le_pow_left₀ (by norm_num)
        (lt_trans (by norm_num) Real.exp_one_gt_d9).le n) (by linarith : s - err ≤ Real.exp r)
        hs.le (by positivity))).trans hhi⟩

private lemma caseStudy_exp_440_445 :
    Real.exp (-caseStudySimProcess.E₁ / (caseStudySimProcess.R * 440)) ∈ Set.Icc 1.15e-6 1.175e-6 ∧
    Real.exp (-caseStudySimProcess.E₂ / (caseStudySimProcess.R * 440)) ∈ Set.Icc 7.49e-8 7.56e-8 ∧
    Real.exp (-caseStudySimProcess.E₁ / (caseStudySimProcess.R * 445)) ∈ Set.Icc 1.345e-6 1.36e-6 ∧
    Real.exp (-caseStudySimProcess.E₂ / (caseStudySimProcess.R * 445)) ∈
      Set.Icc 9.01e-8 9.10e-8 := by
  have hE₁ : caseStudySimProcess.E₁ = 5e4 := by rw [caseStudySimProcess_def]
  have hE₂ : caseStudySimProcess.E₂ = 6e4 := by rw [caseStudySimProcess_def]
  have hR : caseStudySimProcess.R = 8.314 := by rw [caseStudySimProcess_def]
  rw [hE₁, hE₂, hR]
  exact ⟨exp_neg_mem_Icc_of_bounds 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    exp_neg_mem_Icc_of_bounds 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    exp_neg_mem_Icc_of_bounds 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    exp_neg_mem_Icc_of_bounds 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private noncomputable def csCA1 : ℝ :=
  (20 * cA2Nom + ρNom * vaporCAv caseStudySimProcess cA2Nom cB2Nom) / (ρNom + 20)

private noncomputable def csCB1 : ℝ :=
  (20 * cB2Nom + ρNom * vaporCBv caseStudySimProcess cA2Nom cB2Nom) / (ρNom + 20)

private lemma csCA1_eq : csCA1 = (20 * 0.4539 + 5.25 * (0.9078 / 2.8369)) / (5.25 + 20) := by
  norm_num [csCA1, vaporCAv_def, flashDenom_def, caseStudySimProcess_def,
    cA2Nom_def, cB2Nom_def, ρNom_def]

private lemma csCB1_eq : csCB1 = (20 * 0.4610 + 5.25 * (1.8440 / 2.8369)) / (5.25 + 20) := by
  norm_num [csCB1, vaporCBv_def, flashDenom_def, caseStudySimProcess_def,
    cA2Nom_def, cB2Nom_def, ρNom_def]

private noncomputable def csFp (T1 : ℝ) : ℝ :=
  (30 * reactionRate₁ caseStudySimProcess csCA1 T1 - ρNom * (1 - csCA1) -
    20 * (cA2Nom - csCA1)) / (1 - cA2Nom)

private noncomputable def csQ1 (T1 : ℝ) : ℝ :=
  -(caseStudySimProcess.ϱF * caseStudySimProcess.Cp * caseStudySimProcess.V₁) *
    ((ρNom + csFp T1) / caseStudySimProcess.V₁ * (caseStudySimProcess.T₀ - T1) +
      (20 - csFp T1) / caseStudySimProcess.V₁ * (T2Nom - T1) -
      caseStudySimProcess.ΔH₁ / caseStudySimProcess.Cp *
        reactionRate₁ caseStudySimProcess csCA1 T1 -
      caseStudySimProcess.ΔH₂ / caseStudySimProcess.Cp *
        reactionRate₂ caseStudySimProcess csCB1 T1)

private noncomputable def csQ2 (T1 : ℝ) : ℝ :=
  -(caseStudySimProcess.ϱF * caseStudySimProcess.Cp * caseStudySimProcess.V₂) *
    ((ρNom + 20) / caseStudySimProcess.V₂ * (T1 - T2Nom) - caseStudySimProcess.ΔHV *
      (ρNom / (caseStudySimProcess.ϱF * caseStudySimProcess.Cp * caseStudySimProcess.V₂)))

private lemma neg_div_mul_le {a r x y : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hx : 0 < r * x) (hxy : x ≤ y) : -a / (r * x) ≤ -a / (r * y) := by
  rw [neg_div, neg_div, neg_le_neg_iff]; gcongr

private lemma caseStudy_T1_root_exists :
    ∃ T1 ∈ Set.Icc (440 : ℝ) 445,
      (ρNom + csFp T1) / 30 * (0 - csCB1) + (20 - csFp T1) / 30 * (cB2Nom - csCB1) +
        reactionRate₁ caseStudySimProcess csCA1 T1 -
        reactionRate₂ caseStudySimProcess csCB1 T1 = 0 := by
  let dcB1Of : ℝ → ℝ := fun T1 ↦
    (ρNom + csFp T1) / 30 * (0 - csCB1) + (20 - csFp T1) / 30 * (cB2Nom - csCB1) +
      reactionRate₁ caseStudySimProcess csCA1 T1 - reactionRate₂ caseStudySimProcess csCB1 T1
  have hcont : ContinuousOn dcB1Of (Set.Icc 440 445) := by
    have hT_ne : ∀ T ∈ Set.Icc (440 : ℝ) 445, caseStudySimProcess.R * T ≠ 0 := fun T hT ↦
      mul_ne_zero (by norm_num [caseStudySimProcess_def]) (by linarith [hT.1])
    have hArr : ∀ k E c : ℝ,
        ContinuousOn (fun T ↦ k * c * Real.exp (-E / (caseStudySimProcess.R * T)))
          (Set.Icc 440 445) := fun k E c ↦ continuousOn_const.mul (ContinuousOn.rexp
      (continuousOn_const.div (continuousOn_const.mul continuousOn_id) hT_ne))
    have hr1 : ContinuousOn (fun T ↦ reactionRate₁ caseStudySimProcess csCA1 T)
        (Set.Icc 440 445) := by simpa only [reactionRate₁_def] using hArr _ _ _
    have hr2 : ContinuousOn (fun T ↦ reactionRate₂ caseStudySimProcess csCB1 T)
        (Set.Icc 440 445) := by simpa only [reactionRate₂_def] using hArr _ _ _
    have hFp : ContinuousOn csFp (Set.Icc 440 445) :=
      (((hr1.const_mul 30).sub continuousOn_const).sub continuousOn_const).div_const _
    exact (((((continuousOn_const.add hFp).div_const 30).mul continuousOn_const).add
      (((continuousOn_const.sub hFp).div_const 30).mul continuousOn_const)).add hr1).sub hr2
  have hdc_split : ∀ T : ℝ, dcB1Of T =
      ((1 - cB2Nom / (1 - cA2Nom)) * reactionRate₁ caseStudySimProcess csCA1 T -
        reactionRate₂ caseStudySimProcess csCB1 T) +
      ((ρNom * (0 - csCB1) + 20 * (cB2Nom - csCB1)) / 30 +
        cB2Nom / (30 * (1 - cA2Nom)) * (ρNom * (1 - csCA1) + 20 * (cA2Nom - csCA1))) := fun T ↦ by
    dsimp [dcB1Of, csFp]; field_simp [show (1 - cA2Nom : ℝ) ≠ 0 by norm_num [cA2Nom_def]]; ring
  rcases caseStudy_exp_440_445 with ⟨he1_440, he2_440, he1_445, he2_445⟩
  have hc1 : 0 ≤ (1 - cB2Nom / (1 - cA2Nom)) * (caseStudySimProcess.k₁ * csCA1) := by
    rw [cB2Nom_def, cA2Nom_def, csCA1_eq]; norm_num [caseStudySimProcess_def]
  have hc2 : 0 ≤ caseStudySimProcess.k₂ * csCB1 := by
    rw [csCB1_eq]; norm_num [caseStudySimProcess_def]
  refine intermediate_value_Icc (by norm_num : (440 : ℝ) ≤ 445) hcont ⟨?_, ?_⟩
  · rw [hdc_split, reactionRate₁_def, reactionRate₂_def]
    have h1 := mul_le_mul_of_nonneg_left he1_440.2 hc1
    have h2 := mul_le_mul_of_nonneg_left he2_440.1 hc2
    linarith [show (1 - cB2Nom / (1 - cA2Nom)) * (caseStudySimProcess.k₁ * csCA1) * 1.175e-6 -
        caseStudySimProcess.k₂ * csCB1 * 7.49e-8 + ((ρNom * (0 - csCB1) + 20 * (cB2Nom - csCB1)) /
          30 + cB2Nom / (30 * (1 - cA2Nom)) * (ρNom * (1 - csCA1) + 20 * (cA2Nom - csCA1))) ≤ 0 by
      rw [cB2Nom_def, cA2Nom_def, ρNom_def, csCA1_eq, csCB1_eq]
      norm_num [caseStudySimProcess_def]]
  · rw [hdc_split, reactionRate₁_def, reactionRate₂_def]
    have h1 := mul_le_mul_of_nonneg_left he1_445.1 hc1
    have h2 := mul_le_mul_of_nonneg_left he2_445.2 hc2
    linarith [show 0 ≤ (1 - cB2Nom / (1 - cA2Nom)) * (caseStudySimProcess.k₁ * csCA1) * 1.345e-6 -
        caseStudySimProcess.k₂ * csCB1 * 9.10e-8 + ((ρNom * (0 - csCB1) + 20 * (cB2Nom - csCB1)) /
          30 + cB2Nom / (30 * (1 - cA2Nom)) * (ρNom * (1 - csCA1) + 20 * (cA2Nom - csCA1))) by
      rw [cB2Nom_def, cA2Nom_def, ρNom_def, csCA1_eq, csCB1_eq]
      norm_num [caseStudySimProcess_def]]

private lemma caseStudy_steady_box_bounds {T1 : ℝ} (hT1_mem : T1 ∈ Set.Icc (440 : ℝ) 445) :
    tableS4Bounds.Contains ![csCA1, csCB1, T1, cA2Nom, cB2Nom, T2Nom]
      ![20, csFp T1, csQ1 T1, csQ2 T1] ρNom := by
  rcases caseStudy_exp_440_445 with ⟨he1_440, -, he1_445, he2_445⟩
  have hR : 0 < caseStudySimProcess.R := by norm_num [caseStudySimProcess_def]
  have hexp1_bd : 1.15e-6 ≤ Real.exp (-caseStudySimProcess.E₁ / (caseStudySimProcess.R * T1)) ∧
      Real.exp (-caseStudySimProcess.E₁ / (caseStudySimProcess.R * T1)) ≤ 1.36e-6 :=
    ⟨he1_440.1.trans (Real.exp_le_exp.mpr (neg_div_mul_le (by norm_num [caseStudySimProcess_def])
        hR.le (by positivity) hT1_mem.1)),
      (Real.exp_le_exp.mpr (neg_div_mul_le (by norm_num [caseStudySimProcess_def])
        hR.le (mul_pos hR (by linarith [hT1_mem.1])) hT1_mem.2)).trans he1_445.2⟩
  have hexp2_bd : Real.exp (-caseStudySimProcess.E₂ / (caseStudySimProcess.R * T1)) ≤ 9.10e-8 :=
    (Real.exp_le_exp.mpr (neg_div_mul_le (by norm_num [caseStudySimProcess_def])
      hR.le (mul_pos hR (by linarith [hT1_mem.1])) hT1_mem.2)).trans he2_445.2
  have hr1_bd : 0.157 ≤ reactionRate₁ caseStudySimProcess csCA1 T1 ∧
      reactionRate₁ caseStudySimProcess csCA1 T1 ≤ 0.187 := by
    have hcA1_bd : (0.426 : ℝ) ≤ csCA1 ∧ csCA1 ≤ 0.427 := by
      rw [csCA1_eq]; constructor <;> norm_num
    have hk₁ : caseStudySimProcess.k₁ = 3.21e5 := by rw [caseStudySimProcess_def]
    rw [reactionRate₁_def, hk₁]
    constructor <;> nlinarith [hexp1_bd.1, hexp1_bd.2, hcA1_bd.1, hcA1_bd.2]
  have hr2_bd : 0 ≤ reactionRate₂ caseStudySimProcess csCB1 T1 ∧
      reactionRate₂ caseStudySimProcess csCB1 T1 ≤ 0.02 := by
    have hcB1_bd : (0 : ℝ) ≤ csCB1 ∧ csCB1 ≤ 0.501 := by rw [csCB1_eq]; constructor <;> norm_num
    have hk₂ : caseStudySimProcess.k₂ = 3.21e5 := by rw [caseStudySimProcess_def]
    rw [reactionRate₂_def, hk₂]
    exact ⟨mul_nonneg (mul_nonneg (by norm_num) hcB1_bd.1) (Real.exp_pos _).le,
      by nlinarith [Real.exp_pos (-caseStudySimProcess.E₂ / (caseStudySimProcess.R * T1)),
        hexp2_bd, hcB1_bd.1, hcB1_bd.2]⟩
  have hFp_bd : 2 ≤ csFp T1 ∧ csFp T1 ≤ 4 := by
    have hden : (0 : ℝ) < 1 - 0.4539 := by norm_num
    dsimp [csFp]; rw [ρNom_def, cA2Nom_def]
    exact ⟨(le_div_iff₀ hden).mpr (by rw [csCA1_eq] at hr1_bd ⊢; linarith [hr1_bd.1]),
      (div_le_iff₀ hden).mpr (by rw [csCA1_eq] at hr1_bd ⊢; linarith [hr1_bd.2])⟩
  have hQ1_bd : 0 ≤ csQ1 T1 ∧ csQ1 T1 ≤ 1e7 := by
    rw [show csQ1 T1 = 4200 * (5.25 * (T1 - 300) + csFp T1 * (455 - 300) + 20 * (T1 - 455)) +
        30000 * (-261 * reactionRate₁ caseStudySimProcess csCA1 T1 -
          304 * reactionRate₂ caseStudySimProcess csCB1 T1) by
      dsimp [csQ1]; rw [caseStudySimProcess_def, ρNom_def, T2Nom_def]; ring]
    constructor <;> nlinarith [hT1_mem.1, hT1_mem.2, hFp_bd.1, hFp_bd.2,
      hr1_bd.1, hr1_bd.2, hr2_bd.1, hr2_bd.2]
  have hQ2_bd : 0 ≤ csQ2 T1 ∧ csQ2 T1 ≤ 4e6 := by
    rw [show csQ2 T1 = -4200 * 25.25 * (T1 - 455) + 72000 * 5.25 by
      dsimp [csQ2]; rw [caseStudySimProcess_def, ρNom_def, T2Nom_def]; ring]
    constructor <;> linarith [hT1_mem.1, hT1_mem.2]
  rw [ReactorBounds.contains_iff, tableS4Bounds_def]; dsimp
  refine ⟨⟨by rw [csCA1_eq]; norm_num, by rw [csCA1_eq]; norm_num⟩,
    ⟨by rw [csCB1_eq]; norm_num, by rw [csCB1_eq]; norm_num⟩,
    ⟨by linarith [hT1_mem.1], by linarith [hT1_mem.2]⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by linarith [hFp_bd.1], by linarith [hFp_bd.2]⟩, hQ1_bd, hQ2_bd,
    ⟨by rw [ρNom_def]; norm_num, by rw [ρNom_def]; norm_num⟩⟩

/-- Existence of a feasible steady state for `caseStudySimProcess` at the nominal production rate
`ρNom = 5.25` via the Intermediate Value Theorem on `T₁ ∈ [440, 445]`. -/
theorem exists_steadyState_caseStudySimProcess_at_ρNom :
    ∃ x u, IsReactorSteadyState caseStudySimProcess x u ρNom := by
  obtain ⟨T1, hT1_mem, hT1_root⟩ := caseStudy_T1_root_exists
  refine ⟨![csCA1, csCB1, T1, cA2Nom, cB2Nom, T2Nom], ![20, csFp T1, csQ1 T1, csQ2 T1],
    ?_, rfl, rfl, rfl, caseStudy_steady_box_bounds hT1_mem⟩
  have hV₁ : caseStudySimProcess.V₁ = 30 := by rw [caseStudySimProcess_def]
  have hV₂ : caseStudySimProcess.V₂ = 30 := by rw [caseStudySimProcess_def]
  have hcA0 : caseStudySimProcess.cA0 = 1 := by rw [caseStudySimProcess_def]
  have hcB0 : caseStudySimProcess.cB0 = 0 := by rw [caseStudySimProcess_def]
  ext i; fin_cases i
  · change reactorRHS _ _ _ _ 0 = 0; rw [reactorRHS_apply_zero, hV₁, hcA0]
    dsimp [csFp]; field_simp [show (1 - cA2Nom : ℝ) ≠ 0 by norm_num [cA2Nom_def]]; ring
  · change reactorRHS _ _ _ _ 1 = 0; rw [reactorRHS_apply_one, hV₁, hcB0]; exact hT1_root
  · change reactorRHS _ _ _ _ 2 = 0; rw [reactorRHS_apply_two]; dsimp [csQ1]
    rw [caseStudySimProcess_def]; ring
  · change reactorRHS _ _ _ _ 3 = 0; rw [reactorRHS_apply_three, hV₂]; dsimp [csCA1]
    field_simp [show (ρNom + 20 : ℝ) ≠ 0 by norm_num [ρNom_def]]; ring
  · change reactorRHS _ _ _ _ 4 = 0; rw [reactorRHS_apply_four, hV₂]; dsimp [csCB1]
    field_simp [show (ρNom + 20 : ℝ) ≠ 0 by norm_num [ρNom_def]]; ring
  · change reactorRHS _ _ _ _ 5 = 0; rw [reactorRHS_apply_five]; dsimp [csQ2]
    rw [caseStudySimProcess_def]; ring

/-- Steady-state problem `(P_s)` admits a feasible solution `(x, u, ρ)` under
`caseStudySimProcess`. -/
theorem exists_steadyState_caseStudySimProcess :
    ∃ x u ρ, IsReactorSteadyState caseStudySimProcess x u ρ :=
  let ⟨x, u, h⟩ := exists_steadyState_caseStudySimProcess_at_ρNom
  ⟨x, u, ρNom, h⟩

/-- Every steady state of `caseStudySimProcess` automatically satisfies all nondegeneracy
hypotheses of `reactor_isInputOutputPathCover` and hence admits the 4-path input-output cover for
`(cA2, cB2, T2, cA1)`. -/
theorem caseStudy_steadyState_isInputOutputPathCover {x : Fin 6 → ℝ} {u : Fin 4 → ℝ} {ρ : ℝ}
    (hss : IsReactorSteadyState caseStudySimProcess x u ρ) :
    (Digraph.jacobianInfluenceDigraph
      (fun x u ↦ reactorRHS caseStudySimProcess x u ρ) x u).IsInputOutputPathCover
      ![3, 4, 5, 0] := by
  rw [isReactorSteadyState_iff, ReactorBounds.contains_iff, tableS4Bounds_def] at hss
  rcases hss with ⟨hode, hcA2, hcB2, -, -, -, hx2, hu0, -, -, -, hρ⟩
  have h3 : reactorRHS caseStudySimProcess x u ρ 3 = 0 := by simpa using congrFun hode 3
  have hV₂ : caseStudySimProcess.V₂ = 30 := by rw [caseStudySimProcess_def]
  rw [reactorRHS_apply_three, hcA2, hcB2, hV₂] at h3
  have hden : flashDenom caseStudySimProcess cA2Nom cB2Nom = 2.8369 := by
    norm_num [flashDenom_def, caseStudySimProcess_def, cA2Nom_def, cB2Nom_def]
  have hcAv : vaporCAv caseStudySimProcess cA2Nom cB2Nom = 0.9078 / 2.8369 := by
    rw [vaporCAv_def, hden]; norm_num [caseStudySimProcess_def, cA2Nom_def]
  have hflow : 0 < ρ + u 0 := by linarith [hρ.1, hu0.1]
  have hx0_lt : x 0 < cA2Nom := by
    have hbal : (ρ + u 0) * (x 0 - cA2Nom) = ρ * (0.9078 / 2.8369 - cA2Nom) := by
      rw [← hcAv]; linarith
    nlinarith [mul_neg_of_pos_of_neg (lt_of_lt_of_le (by norm_num) hρ.1)
      (show (0.9078 : ℝ) / 2.8369 - cA2Nom < 0 by norm_num [cA2Nom_def])]
  have hx0_pos : 0 < x 0 := by
    have hbal : (ρ + u 0) * x 0 = u 0 * cA2Nom + ρ * (0.9078 / 2.8369) := by
      rw [← hcAv]; linarith
    nlinarith [mul_nonneg hu0.1 (show (0 : ℝ) ≤ cA2Nom by norm_num [cA2Nom_def]),
      mul_pos (lt_of_lt_of_le (by norm_num) hρ.1) (by norm_num : (0 : ℝ) < 0.9078 / 2.8369)]
  exact reactor_isInputOutputPathCover_caseStudy hx0_pos.ne' (hcA2 ▸ hx0_lt.ne)
    (by rw [hcB2]; norm_num [caseStudySimProcess_def, cB2Nom_def])
    hflow.ne' (by linarith [hx2.1]) (by rw [hcA2, hcB2, hden]; norm_num)

end Papers.arxiv_2205_14598

end
