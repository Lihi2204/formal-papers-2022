module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cody Karcher and Robert Haimes, "A Method of Sequential Log-Convex Programming for Engineering
Design", arXiv:2201.08436 (v1), https://arxiv.org/abs/2201.08436. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2201_08436.Algorithm

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hoburg UAV Conceptual Design Problem and Black-Box Drag Evolution

Formalization of Sections 6.4–6.7 of Cody Karcher and Robert Haimes,
*A Method of Sequential Log-Convex Programming for Engineering Design*
(`arXiv:2201.08436v1`, `slcp.tex`):

1. **NACA 24xx Profile-Drag Posynomial Fit (Equation `\ref{dragFit}` / `\ref{hoburg_drag}`)**:
   constructs `hoburgDragFitPosynomial`, proves global convexity of its log-space sublevel set
   (`convex_sublevel_hoburgDragFit`), strict monotone decrease in $C_{D_p}$
   (`hoburgDragFit_strictAnti_cdp`), unconditional existence and uniqueness of the implicit solution
   $C_{D_p} = f^*(C_L, \tau, Re)$ solving `hoburgDragFitPosynomial.eval ![C_L, τ, Re, C_{D_p}] = 1`
   (`existsUnique_hoburgDragFit_implicit`), a feasible witness (`hoburgDragFit_feasible_witness`),
   and exact equivalence between `hoburgDragFitPosynomial ≤ 1` and the black-box constraint
   `f^*(C_L, τ, Re) / C_{D_p} ≤ 1` (`hoburgDragFit_le_one_iff_blackBox`).
2. **Full Hoburg UAV Sizing Equations (Equations `\ref{hoburg_objective}`–`\ref{hoburg_struct}`)**:
   models positive physical parameters (`HoburgParams`), three flight segments (`HoburgLegVars`
   for outbound, return, and sprint), landing/sprint/weight/wing-structural relations
   (`HoburgUAVVars`, `HoburgParams.IsFeasible`), proves joint feasibility across all 30+ equations
   (`HoburgParams.exists_feasible_witness`), and proves exact feasibility equivalence for the
   one-black-box (`\ref{hoburgProblem1}`) and three-black-box (`\ref{hoburgProblem3}`) SLCP
   evolutions (`hoburg_oneBlackBox_iff`, `hoburg_threeBlackBox_iff`).

## Main declarations

- `Papers.arxiv_2201_08436.hoburgDragFitPosynomial`,
  `Papers.arxiv_2201_08436.convex_sublevel_hoburgDragFit`,
  `Papers.arxiv_2201_08436.hoburgDragFit_strictAnti_cdp`,
  `Papers.arxiv_2201_08436.existsUnique_hoburgDragFit_implicit`,
  `Papers.arxiv_2201_08436.hoburgDragFitImplicit`,
  `Papers.arxiv_2201_08436.hoburgDragFitImplicit_pos`,
  `Papers.arxiv_2201_08436.hoburgDragFitImplicit_spec`,
  `Papers.arxiv_2201_08436.hoburgDragFit_feasible_witness`,
  `Papers.arxiv_2201_08436.hoburgDragFit_le_one_iff_blackBox`,
  `Papers.arxiv_2201_08436.hoburgDragFit_le_one_iff_implicit`.
- `Papers.arxiv_2201_08436.HoburgLegVars`, `Papers.arxiv_2201_08436.HoburgParams`,
  `Papers.arxiv_2201_08436.HoburgUAVVars`, `Papers.arxiv_2201_08436.HoburgLegVars.IsPos`,
  `Papers.arxiv_2201_08436.HoburgLegVars.SatisfiesAeroProp`,
  `Papers.arxiv_2201_08436.HoburgLegVars.SatisfiesRange`,
  `Papers.arxiv_2201_08436.HoburgParams.IsFeasible`,
  `Papers.arxiv_2201_08436.HoburgUAVVars.objective`,
  `Papers.arxiv_2201_08436.HoburgParams.exists_feasible_witness`,
  `Papers.arxiv_2201_08436.hoburg_oneBlackBox_iff`,
  `Papers.arxiv_2201_08436.hoburg_threeBlackBox_iff`.

## Source correspondence

- `slcp.tex` (`arXiv:2201.08436v1`):
  - Sec. 6.4, Eqs. `\ref{hoburg_objective}`–`\ref{hoburg_struct}`: `HoburgLegVars`,
    `HoburgParams`, `HoburgUAVVars`, `HoburgParams.IsFeasible`, `HoburgUAVVars.objective`,
    `HoburgParams.exists_feasible_witness`.
  - Secs. 6.5–6.7, Eqs. `\ref{dragFit}`, `\ref{cdpAnalysis}`, `\ref{cdpCon}`,
    `\ref{hoburgProblem}`, `\ref{hoburgProblem1}`, `\ref{hoburgProblem3}`:
    `hoburgDragFitPosynomial`, `convex_sublevel_hoburgDragFit`,
    `hoburgDragFit_strictAnti_cdp`, `existsUnique_hoburgDragFit_implicit`,
    `hoburgDragFitImplicit`, `hoburgDragFitImplicit_pos`, `hoburgDragFitImplicit_spec`,
    `hoburgDragFit_feasible_witness`, `hoburgDragFit_le_one_iff_blackBox`,
    `hoburgDragFit_le_one_iff_implicit`, `hoburg_oneBlackBox_iff`, `hoburg_threeBlackBox_iff`.
-/

@[expose] public section

open Matrix Set BigOperators Optimization

namespace Papers.arxiv_2201_08436

section HoburgDragFit

/-- The 5-term NACA 24xx XFOIL profile-drag posynomial fit from Equation `\ref{dragFit}`
(Equation `\ref{hoburg_drag}`): variables ordered as `x = ![C_L, τ, Re, C_{D_p}]`. -/
noncomputable def hoburgDragFitPosynomial : Posynomial (Fin 4) (Fin 5) :=
  ⟨![⟨2.56, by norm_num, ![5.88, -3.32, -1.54, -2.26]⟩,
     ⟨3.80e-9, by norm_num, ![-0.92, 6.23, -1.38, -9.57]⟩,
     ⟨2.20e-3, by norm_num, ![-0.01, 0.03, 0.14, -0.73]⟩,
     ⟨1.19e4, by norm_num, ![9.78, 1.76, -1.00, -0.91]⟩,
     ⟨6.14e-6, by norm_num, ![6.53, -0.52, -0.99, -5.19]⟩]⟩

/-- The log-space sublevel set of the Hoburg profile-drag posynomial fit is convex. -/
theorem convex_sublevel_hoburgDragFit :
    Convex ℝ {y : Fin 4 → ℝ | Real.log (hoburgDragFitPosynomial.eval (coordExp y)) ≤ 0} :=
  hoburgDragFitPosynomial.convex_sublevel_log_eval_coordExp 0

/-- Every monomial term in `hoburgDragFitPosynomial` has a strictly negative exponent in
$C_{D_p}$ (coordinate `3`). -/
theorem hoburgDragFit_cdp_exp_neg (k : Fin 5) :
    (hoburgDragFitPosynomial.terms k).exp 3 < 0 := by
  fin_cases k <;> norm_num [hoburgDragFitPosynomial]

/-- **Strict monotonicity in $C_{D_p}$**: holding $C_L, \tau, Re > 0$ fixed, the posynomial
fit `hoburgDragFitPosynomial.eval ![C_L, τ, Re, C_{D_p}]` is strictly decreasing in
$C_{D_p} > 0$. -/
theorem hoburgDragFit_strictAnti_cdp {cL τ Re : ℝ} (hcL : 0 < cL) (hτ : 0 < τ) (hRe : 0 < Re)
    {cdp₁ cdp₂ : ℝ} (h1 : 0 < cdp₁) (hlt : cdp₁ < cdp₂) :
    hoburgDragFitPosynomial.eval ![cL, τ, Re, cdp₂] <
      hoburgDragFitPosynomial.eval ![cL, τ, Re, cdp₁] := by
  rw [Posynomial.eval_def, Posynomial.eval_def]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ ?_
  rw [Monomial.eval_def, Monomial.eval_def]
  refine mul_lt_mul_of_pos_left ?_ (hoburgDragFitPosynomial.terms k).coeff_pos
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three]
  have hpref : 0 < cL ^ (hoburgDragFitPosynomial.terms k).exp 0 *
      τ ^ (hoburgDragFitPosynomial.terms k).exp 1 *
      Re ^ (hoburgDragFitPosynomial.terms k).exp 2 :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hcL _) (Real.rpow_pos_of_pos hτ _))
      (Real.rpow_pos_of_pos hRe _)
  refine mul_lt_mul_of_pos_left ?_ hpref
  exact Real.rpow_lt_rpow_of_neg h1 hlt (hoburgDragFit_cdp_exp_neg k)

private lemma hoburgDragFit_eval_split (cL τ Re cdp : ℝ) :
    hoburgDragFitPosynomial.eval ![cL, τ, Re, cdp] =
      ∑ k : Fin 5, ((hoburgDragFitPosynomial.terms k).coeff *
        cL ^ (hoburgDragFitPosynomial.terms k).exp 0 *
        τ ^ (hoburgDragFitPosynomial.terms k).exp 1 *
        Re ^ (hoburgDragFitPosynomial.terms k).exp 2) *
        cdp ^ (hoburgDragFitPosynomial.terms k).exp 3 := by
  rw [Posynomial.eval_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Monomial.eval_def]
  simp only [Fin.prod_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma hoburgDragFit_cdp_exp_le_neg_half (k : Fin 5) :
    (hoburgDragFitPosynomial.terms k).exp 3 ≤ -(1 / 2 : ℝ) := by
  fin_cases k <;> norm_num [hoburgDragFitPosynomial]

/-- **Unconditional existence and uniqueness of the implicit Hoburg drag model**
(Section 6.6, Equation `\ref{cdpAnalysis}`): for every $C_L, \tau, Re > 0$, there exists a unique
$C_{D_p} = f^*(C_L, \tau, Re) > 0$ solving
`hoburgDragFitPosynomial.eval ![C_L, τ, Re, C_{D_p}] = 1`. -/
theorem existsUnique_hoburgDragFit_implicit {cL τ Re : ℝ} (hcL : 0 < cL) (hτ : 0 < τ)
    (hRe : 0 < Re) :
    ∃! fStar : ℝ, 0 < fStar ∧ hoburgDragFitPosynomial.eval ![cL, τ, Re, fStar] = 1 := by
  let w : Fin 5 → ℝ := fun k ↦ (hoburgDragFitPosynomial.terms k).coeff *
    cL ^ (hoburgDragFitPosynomial.terms k).exp 0 *
    τ ^ (hoburgDragFitPosynomial.terms k).exp 1 *
    Re ^ (hoburgDragFitPosynomial.terms k).exp 2
  have hw_pos : ∀ k : Fin 5, 0 < w k := fun k ↦
    mul_pos (mul_pos (mul_pos (hoburgDragFitPosynomial.terms k).coeff_pos
      (Real.rpow_pos_of_pos hcL _)) (Real.rpow_pos_of_pos hτ _)) (Real.rpow_pos_of_pos hRe _)
  let φ : ℝ → ℝ := fun cdp ↦ hoburgDragFitPosynomial.eval ![cL, τ, Re, cdp]
  have hφ_eq (cdp : ℝ) : φ cdp = ∑ k : Fin 5, w k * cdp ^ (hoburgDragFitPosynomial.terms k).exp 3 :=
    hoburgDragFit_eval_split cL τ Re cdp
  have hφ_cont : ContinuousOn φ (Set.Ioi 0) := by
    have heq : φ = fun cdp ↦ ∑ k : Fin 5, w k * cdp ^ (hoburgDragFitPosynomial.terms k).exp 3 :=
      funext hφ_eq
    rw [heq]
    refine continuousOn_finsetSum Finset.univ fun k _ ↦ ?_
    intro cdp hc
    refine ContinuousWithinAt.mul continuousWithinAt_const ?_
    have hne : cdp ≠ 0 := ne_of_gt hc
    exact (Real.continuousAt_rpow_const cdp _ (Or.inl hne)).continuousWithinAt
  let u₁ : ℝ := min 1 (w 0 / 2)
  have hu₁_pos : 0 < u₁ := lt_min zero_lt_one (half_pos (hw_pos 0))
  have hu₁_le_one : u₁ ≤ 1 := min_le_left _ _
  have hu₁_gt : 1 < φ u₁ := by
    rw [hφ_eq]
    have hexp0 : (hoburgDragFitPosynomial.terms 0).exp 3 = (-2.26 : ℝ) := by
      norm_num [hoburgDragFitPosynomial]
    have hrpow : u₁⁻¹ ≤ u₁ ^ (hoburgDragFitPosynomial.terms 0).exp 3 := by
      rw [hexp0, ← Real.rpow_neg_one u₁]
      exact Real.rpow_le_rpow_of_exponent_ge hu₁_pos hu₁_le_one (by norm_num)
    have hterm0 : 2 ≤ w 0 * u₁ ^ (hoburgDragFitPosynomial.terms 0).exp 3 := by
      have hw0_le : 2 ≤ w 0 * u₁⁻¹ := by
        have hle : u₁ ≤ w 0 / 2 := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hu₁_pos.le)
        rw [mul_inv_cancel₀ hu₁_pos.ne'] at hmul
        linarith
      exact hw0_le.trans (mul_le_mul_of_nonneg_left hrpow (hw_pos 0).le)
    have hrest_nn : 0 ≤ ∑ k ∈ Finset.univ.erase 0,
        w k * u₁ ^ (hoburgDragFitPosynomial.terms k).exp 3 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw_pos k).le (Real.rpow_nonneg hu₁_pos.le _)
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun k : Fin 5 ↦ w k * u₁ ^ (hoburgDragFitPosynomial.terms k).exp 3) (Finset.mem_univ 0)
    linarith
  let S : ℝ := ∑ k : Fin 5, w k
  have hS_pos : 0 < S := Finset.sum_pos (fun k _ ↦ hw_pos k) Finset.univ_nonempty
  let u₂ : ℝ := max 1 ((2 * S) ^ 2)
  have hu₂_ge_one : 1 ≤ u₂ := le_max_left _ _
  have hu₂_pos : 0 < u₂ := lt_of_lt_of_le zero_lt_one hu₂_ge_one
  have hu₂_lt : φ u₂ < 1 := by
    rw [hφ_eq]
    have hsqrt : 2 * S ≤ Real.sqrt u₂ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * S)]
      exact Real.sqrt_le_sqrt (le_max_right _ _)
    have hinv_half : u₂ ^ (-(1 / 2 : ℝ)) ≤ 1 / (2 * S) := by
      rw [Real.rpow_neg hu₂_pos.le, ← Real.sqrt_eq_rpow, one_div]
      exact inv_anti₀ (by positivity) hsqrt
    have hle_sum : ∑ k : Fin 5, w k * u₂ ^ (hoburgDragFitPosynomial.terms k).exp 3 ≤
        ∑ k : Fin 5, w k * (1 / (2 * S)) := by
      refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_pos k).le
      exact (Real.rpow_le_rpow_of_exponent_le hu₂_ge_one
        (hoburgDragFit_cdp_exp_le_neg_half k)).trans hinv_half
    have hval : ∑ k : Fin 5, w k * (1 / (2 * S)) = 1 / 2 := by
      rw [← Finset.sum_mul]
      change S * (1 / (2 * S)) = 1 / 2
      field_simp [hS_pos.ne']
    linarith
  have hu₁_le_u₂ : u₁ ≤ u₂ := by
    by_contra hlt
    push Not at hlt
    have hmono := hoburgDragFit_strictAnti_cdp hcL hτ hRe hu₂_pos hlt
    change φ u₁ < φ u₂ at hmono
    linarith
  have hIcc : Set.Icc u₁ u₂ ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le hu₁_pos hx.1
  have hmem : (1 : ℝ) ∈ Set.Icc (φ u₂) (φ u₁) := ⟨hu₂_lt.le, hu₁_gt.le⟩
  obtain ⟨fStar, hfStar_mem, hfStar_eq⟩ :=
    intermediate_value_Icc' hu₁_le_u₂ (hφ_cont.mono hIcc) hmem
  refine ⟨fStar, ⟨lt_of_lt_of_le hu₁_pos hfStar_mem.1, hfStar_eq⟩, fun y ⟨hy_pos, hy_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy y fStar with hlt | rfl | hgt
  · have hstrict := hoburgDragFit_strictAnti_cdp hcL hτ hRe hy_pos hlt
    linarith
  · rfl
  · have hstrict :=
      hoburgDragFit_strictAnti_cdp hcL hτ hRe (lt_of_lt_of_le hu₁_pos hfStar_mem.1) hgt
    linarith

/-- Non-vacuity witness for `hoburgDragFitPosynomial`: at $C_L = 1$, $\tau = 1$, $Re = 1$, and
$C_{D_p} = 10^{10}$, every term is bounded by $c_k \cdot 10^{-5}$ and the sum is strictly
below `1`. -/
theorem hoburgDragFit_feasible_witness :
    hoburgDragFitPosynomial.eval ![1, 1, 1, (10 : ℝ) ^ 10] ≤ 1 := by
  rw [hoburgDragFit_eval_split]
  simp only [Real.one_rpow, mul_one]
  have hcdp_ge : (1 : ℝ) ≤ (10 : ℝ) ^ 10 := by norm_num
  have hhalf : ((10 : ℝ) ^ 10) ^ (-(1 / 2 : ℝ)) = (10 : ℝ) ^ (-5 : ℤ) := by
    rw [show (10 : ℝ) ^ 10 = ((10 : ℝ) ^ (5 : ℕ)) ^ (2 : ℕ) by norm_num,
      Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    norm_num
  have hle_sum : ∑ k : Fin 5,
      (hoburgDragFitPosynomial.terms k).coeff *
        ((10 : ℝ) ^ 10) ^ (hoburgDragFitPosynomial.terms k).exp 3 ≤
      ∑ k : Fin 5, (hoburgDragFitPosynomial.terms k).coeff * ((10 : ℝ) ^ (-5 : ℤ)) := by
    refine Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left ?_ (hoburgDragFitPosynomial.terms k).coeff_pos.le
    rw [← hhalf]
    exact Real.rpow_le_rpow_of_exponent_le hcdp_ge (hoburgDragFit_cdp_exp_le_neg_half k)
  refine hle_sum.trans ?_
  simp only [hoburgDragFitPosynomial, Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Implicit black-box drag function $f^*(C_L, \tau, Re)$ defined as the unique positive root of
`hoburgDragFitPosynomial.eval ![C_L, τ, Re, C_{D_p}] = 1` (Equation `\ref{cdpAnalysis}`). -/
noncomputable def hoburgDragFitImplicit (cL τ Re : ℝ) (hcL : 0 < cL) (hτ : 0 < τ)
    (hRe : 0 < Re) : ℝ :=
  (existsUnique_hoburgDragFit_implicit hcL hτ hRe).choose

/-- Positivity of the implicit drag function `hoburgDragFitImplicit cL τ Re`. -/
theorem hoburgDragFitImplicit_pos {cL τ Re : ℝ} (hcL : 0 < cL) (hτ : 0 < τ) (hRe : 0 < Re) :
    0 < hoburgDragFitImplicit cL τ Re hcL hτ hRe :=
  (existsUnique_hoburgDragFit_implicit hcL hτ hRe).choose_spec.1.1

/-- Defining equation of the implicit drag function:
`hoburgDragFitPosynomial.eval ![cL, τ, Re, hoburgDragFitImplicit cL τ Re ...] = 1`. -/
theorem hoburgDragFitImplicit_spec {cL τ Re : ℝ} (hcL : 0 < cL) (hτ : 0 < τ) (hRe : 0 < Re) :
    hoburgDragFitPosynomial.eval ![cL, τ, Re, hoburgDragFitImplicit cL τ Re hcL hτ hRe] = 1 :=
  (existsUnique_hoburgDragFit_implicit hcL hτ hRe).choose_spec.1.2

/-- **Exact equivalence between the Hoburg posynomial constraint and its black-box reformulation**
(Sections 6.6–6.7, Equations `\ref{dragFit}` and `\ref{cdpCon}`): if $f^*(C_L, \tau, Re) > 0$ is
the implicit solution of `hoburgDragFitPosynomial.eval ![C_L, τ, Re, f*] = 1`, then for every
$C_{D_p} > 0$,
`hoburgDragFitPosynomial.eval ![C_L, τ, Re, C_{D_p}] ≤ 1 ↔ f* / C_{D_p} ≤ 1`. -/
theorem hoburgDragFit_le_one_iff_blackBox {cL τ Re fStar cdp : ℝ}
    (hcL : 0 < cL) (hτ : 0 < τ) (hRe : 0 < Re) (hfStar : 0 < fStar) (hcdp : 0 < cdp)
    (himpl : hoburgDragFitPosynomial.eval ![cL, τ, Re, fStar] = 1) :
    hoburgDragFitPosynomial.eval ![cL, τ, Re, cdp] ≤ 1 ↔ fStar / cdp ≤ 1 := by
  rw [div_le_one hcdp]
  constructor
  · intro hle
    by_contra hlt
    push Not at hlt
    have hgt := hoburgDragFit_strictAnti_cdp hcL hτ hRe hcdp hlt
    linarith
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact himpl.le
    · exact (hoburgDragFit_strictAnti_cdp hcL hτ hRe hfStar hlt).le.trans himpl.le

/-- **Black-box constraint equivalence specialized to `hoburgDragFitImplicit`**:
`hoburgDragFitPosynomial.eval ![C_L, τ, Re, C_{D_p}] ≤ 1` iff
`hoburgDragFitImplicit ... / C_{D_p} ≤ 1`. -/
theorem hoburgDragFit_le_one_iff_implicit {cL τ Re cdp : ℝ}
    (hcL : 0 < cL) (hτ : 0 < τ) (hRe : 0 < Re) (hcdp : 0 < cdp) :
    hoburgDragFitPosynomial.eval ![cL, τ, Re, cdp] ≤ 1 ↔
      hoburgDragFitImplicit cL τ Re hcL hτ hRe / cdp ≤ 1 :=
  hoburgDragFit_le_one_iff_blackBox hcL hτ hRe
    (hoburgDragFitImplicit_pos hcL hτ hRe) hcdp (hoburgDragFitImplicit_spec hcL hτ hRe)

end HoburgDragFit

section HoburgSystem

/-- A flight leg (`out`, `ret`, `sprint`) state for the Hoburg UAV sizing problem
(Equations `\ref{hoburg_slf}`, `\ref{hoburg_drag}`, `\ref{hoburg_prop}`, `\ref{hoburg_range}`). -/
@[ext]
structure HoburgLegVars where
  /-- Thrust $T > 0$. -/
  T : ℝ
  /-- Cruise / leg velocity $V > 0$. -/
  V : ℝ
  /-- Lift coefficient $C_L > 0$. -/
  CL : ℝ
  /-- Total drag coefficient $C_D > 0$. -/
  CD : ℝ
  /-- Profile drag coefficient $C_{D_p} > 0$. -/
  CDp : ℝ
  /-- Reynolds number $Re > 0$. -/
  Re : ℝ
  /-- Overall propulsive efficiency $\eta_0 > 0$. -/
  η0 : ℝ
  /-- Propeller efficiency $\eta_{\mathrm{prop}} > 0$. -/
  ηProp : ℝ
  /-- Ideal propeller efficiency $\eta_i > 0$. -/
  ηi : ℝ
  /-- Fuel weight burned on the leg $W_{\mathrm{fuel}} > 0$. -/
  Wfuel : ℝ
  /-- Breguet parameter $z_{\mathrm{bre}} > 0$. -/
  zBre : ℝ

/-- Strictly positive physical constants for the Hoburg UAV sizing problem
(Equations `\ref{hoburg_slf}`–`\ref{hoburg_struct}`). -/
@[ext]
structure HoburgParams where
  /-- Air density $\rho > 0$ on cruise legs. -/
  ρ : ℝ
  /-- Sea-level air density $\rho_{\mathrm{sl}} > 0$. -/
  ρsl : ℝ
  /-- Dynamic viscosity $\mu > 0$. -/
  μ : ℝ
  /-- Oswald span efficiency factor $e > 0$. -/
  e : ℝ
  /-- Engine efficiency $\eta_{\mathrm{eng}} > 0$. -/
  ηEng : ℝ
  /-- Viscous propeller efficiency $\eta_v > 0$. -/
  ηv : ℝ
  /-- Propeller disk area $A_{\mathrm{prop}} > 0$. -/
  aProp : ℝ
  /-- Gravitational acceleration $g > 0$. -/
  g : ℝ
  /-- Fuel heating value $h_{\mathrm{fuel}} > 0$. -/
  hFuel : ℝ
  /-- Mission leg range $R > 0$. -/
  R : ℝ
  /-- Fixed structural/systems weight $W_{\mathrm{fixed}} > 0$. -/
  Wfixed : ℝ
  /-- Wing weight factor $f_{\mathrm{wadd}} > 0$. -/
  fWadd : ℝ
  /-- Load factor $N_{\mathrm{lift}} > 0$. -/
  nLift : ℝ
  /-- Cap material density $\rho_{\mathrm{cap}} > 0$. -/
  ρCap : ℝ
  /-- Web material density $\rho_{\mathrm{web}} > 0$. -/
  ρWeb : ℝ
  /-- Cap width parameter $\bar{w} > 0$. -/
  wBar : ℝ
  /-- Spar box cap width $\tilde{w} > 0$. -/
  wTilde : ℝ
  /-- Spar web height ratio $r_h > 0$. -/
  rh : ℝ
  /-- Maximum normal stress $\sigma_{\max} > 0$. -/
  σMax : ℝ
  /-- Maximum shear stress $\sigma_{\max,\mathrm{shear}} > 0$. -/
  σMaxShear : ℝ
  /-- Stall lift coefficient $C_{L,\max} > 0$. -/
  cLMax : ℝ
  /-- Positivity of all physical parameters. -/
  hPos : 0 < ρ ∧ 0 < ρsl ∧ 0 < μ ∧ 0 < e ∧ 0 < ηEng ∧ 0 < ηv ∧ 0 < aProp ∧ 0 < g ∧
    0 < hFuel ∧ 0 < R ∧ 0 < Wfixed ∧ 0 < fWadd ∧ 0 < nLift ∧ 0 < ρCap ∧ 0 < ρWeb ∧
    0 < wBar ∧ 0 < wTilde ∧ 0 < rh ∧ 0 < σMax ∧ 0 < σMaxShear ∧ 0 < cLMax

/-- Design variables of the Hoburg UAV conceptual design problem
(Equations `\ref{hoburg_objective}`–`\ref{hoburg_struct}`). -/
@[ext]
structure HoburgUAVVars where
  /-- Wing area $S > 0$. -/
  S : ℝ
  /-- Wing aspect ratio $A > 0$. -/
  A : ℝ
  /-- Airfoil thickness-to-chord ratio $\tau > 0$. -/
  τ : ℝ
  /-- Maximum power $P_{\max} > 0$. -/
  Pmax : ℝ
  /-- Landing stall speed $V_{\mathrm{stall}} > 0$. -/
  Vstall : ℝ
  /-- Payload weight $W_{\mathrm{pay}} > 0$. -/
  Wpay : ℝ
  /-- Intermediate weight $\tilde{W} > 0$. -/
  Wtilde : ℝ
  /-- Zero-fuel weight $W_{\mathrm{zfw}} > 0$. -/
  Wzfw : ℝ
  /-- Engine weight $W_{\mathrm{eng}} > 0$. -/
  Weng : ℝ
  /-- Wing weight $W_{\mathrm{wing}} > 0$. -/
  Wwing : ℝ
  /-- Cap weight $W_{\mathrm{cap}} > 0$. -/
  Wcap : ℝ
  /-- Web weight $W_{\mathrm{web}} > 0$. -/
  Wweb : ℝ
  /-- Outbound leg takeoff weight $W_{\mathrm{out}} > 0$. -/
  Wout : ℝ
  /-- Return leg takeoff weight $W_{\mathrm{ret}} > 0$. -/
  Wret : ℝ
  /-- Maximum takeoff weight $W_{\mathrm{MTO}} > 0$. -/
  WMTO : ℝ
  /-- Sprint weight $W_{\mathrm{sprint}} > 0$. -/
  Wsprint : ℝ
  /-- Structural taper parameter $p > 0$. -/
  p : ℝ
  /-- Structural factor $q > 0$. -/
  q : ℝ
  /-- Structural factor $\nu > 0$. -/
  ν : ℝ
  /-- Normalized root bending moment $\bar{M}_r > 0$. -/
  MbarR : ℝ
  /-- Normalized cap thickness $\bar{t}_{\mathrm{cap}} > 0$. -/
  tBarCap : ℝ
  /-- Normalized cap moment of inertia $\bar{I}_{\mathrm{cap}} > 0$. -/
  IbarCap : ℝ
  /-- Normalized web thickness $\bar{t}_{\mathrm{web}} > 0$. -/
  tBarWeb : ℝ
  /-- Outbound flight leg variables. -/
  out : HoburgLegVars
  /-- Return flight leg variables. -/
  ret : HoburgLegVars
  /-- Sprint flight leg variables. -/
  sprint : HoburgLegVars

/-- Strict positivity of a flight leg's variables. -/
def HoburgLegVars.IsPos (L : HoburgLegVars) : Prop :=
  0 < L.T ∧ 0 < L.V ∧ 0 < L.CL ∧ 0 < L.CD ∧ 0 < L.CDp ∧ 0 < L.Re ∧
    0 < L.η0 ∧ 0 < L.ηProp ∧ 0 < L.ηi ∧ 0 < L.Wfuel ∧ 0 < L.zBre

/-- Flight-leg aerodynamics, drag-fit, and propulsive equations for a leg at weight `W`
(Equations `\ref{hoburg_slf}`, `\ref{hoburg_drag}`, `\ref{hoburg_prop}`), parameterized by
whether the profile drag constraint uses the explicit posynomial fit (`useBlackBox = false`) or
the implicit black-box constraint `f*(C_L, τ, Re) / C_{D_p} ≤ 1` (`useBlackBox = true`). -/
def HoburgLegVars.SatisfiesAeroProp (P : HoburgParams) (S A τ W : ℝ) (L : HoburgLegVars)
    (useBlackBox : Bool := false) : Prop :=
  (W = (1 / 2 : ℝ) * P.ρ * L.V ^ 2 * L.CL * S) ∧
  (L.T ≥ (1 / 2 : ℝ) * P.ρ * L.V ^ 2 * L.CD * S) ∧
  (L.Re = P.ρ * L.V * S ^ (1 / 2 : ℝ) / (A ^ (1 / 2 : ℝ) * P.μ)) ∧
  (L.CD ≥ (0.5 : ℝ) / S + L.CDp + L.CL ^ 2 / (Real.pi * P.e * A)) ∧
  (if useBlackBox then
      ∃ fStar : ℝ, 0 < fStar ∧
        hoburgDragFitPosynomial.eval ![L.CL, τ, L.Re, fStar] = 1 ∧ fStar / L.CDp ≤ 1
    else
      hoburgDragFitPosynomial.eval ![L.CL, τ, L.Re, L.CDp] ≤ 1) ∧
  (L.η0 ≤ P.ηEng * L.ηProp) ∧
  (L.ηProp ≤ L.ηi * P.ηv) ∧
  (4 * L.ηi + L.T * L.ηi ^ 2 / ((1 / 2 : ℝ) * P.ρ * L.V ^ 2 * P.aProp) ≤ 4)

/-- Breguet range constraints for a cruise leg (`out` or `ret`) at leg weight `W`
(Equation `\ref{hoburg_range}`). -/
def HoburgLegVars.SatisfiesRange (P : HoburgParams) (W : ℝ) (L : HoburgLegVars) : Prop :=
  (P.R ≥ 5000 * 10 ^ 3) ∧
  (L.zBre ≥ P.g * P.R * L.T / (P.hFuel * L.η0 * W)) ∧
  (L.Wfuel / W ≥ L.zBre + L.zBre ^ 2 / 2 + L.zBre ^ 3 / 6 + L.zBre ^ 4 / 24)

/-- Strict positivity of all 26 scalar and 3×11 flight-leg variables in `HoburgUAVVars`. -/
def HoburgUAVVars.IsPos (u : HoburgUAVVars) : Prop :=
  0 < u.S ∧ 0 < u.A ∧ 0 < u.τ ∧ 0 < u.Pmax ∧ 0 < u.Vstall ∧ 0 < u.Wpay ∧
    0 < u.Wtilde ∧ 0 < u.Wzfw ∧ 0 < u.Weng ∧ 0 < u.Wwing ∧ 0 < u.Wcap ∧ 0 < u.Wweb ∧
    0 < u.Wout ∧ 0 < u.Wret ∧ 0 < u.WMTO ∧ 0 < u.Wsprint ∧ 0 < u.p ∧ 0 < u.q ∧ 0 < u.ν ∧
    0 < u.MbarR ∧ 0 < u.tBarCap ∧ 0 < u.IbarCap ∧ 0 < u.tBarWeb ∧
    u.out.IsPos ∧ u.ret.IsPos ∧ u.sprint.IsPos

/-- Complete constraint system for the Hoburg UAV conceptual design problem
(Equations `\ref{hoburg_objective}`–`\ref{hoburg_struct}`): parameterized by flags
`(bbOut, bbRet, bbSprint)` selecting Hoburg-0 `(false, false, false)` (Section 6.5),
Hoburg-1 `(false, false, true)` (Section 6.6), or Hoburg-3 `(true, true, true)`
(Section 6.7). -/
def HoburgParams.IsFeasible (P : HoburgParams) (u : HoburgUAVVars)
    (bbOut bbRet bbSprint : Bool := false) : Prop :=
  u.IsPos ∧
  u.out.SatisfiesAeroProp P u.S u.A u.τ u.Wout bbOut ∧
  u.ret.SatisfiesAeroProp P u.S u.A u.τ u.Wret bbRet ∧
  u.sprint.SatisfiesAeroProp P u.S u.A u.τ u.Wsprint bbSprint ∧
  u.out.SatisfiesRange P u.Wout ∧
  u.ret.SatisfiesRange P u.Wret ∧
  (u.WMTO ≤ (1 / 2 : ℝ) * P.ρsl * u.Vstall ^ 2 * P.cLMax * u.S) ∧
  (u.Vstall ≤ 38) ∧
  (u.Pmax ≥ u.sprint.T * u.sprint.V / u.sprint.η0) ∧
  (u.sprint.V ≥ 150) ∧
  (u.Wpay ≥ 500 * P.g) ∧
  (u.Wtilde ≥ P.Wfixed + u.Wpay + u.Weng) ∧
  (u.Wzfw ≥ u.Wtilde + u.Wwing) ∧
  (u.Weng ≥ (0.0372 : ℝ) * u.Pmax ^ (0.803 : ℝ)) ∧
  (u.Wwing / P.fWadd ≥ u.Wweb + u.Wcap) ∧
  (u.Wout ≥ u.Wzfw + u.ret.Wfuel) ∧
  (u.WMTO ≥ u.Wout + u.out.Wfuel) ∧
  (u.Wsprint = u.Wout) ∧
  (2 * u.q ≥ 1 + u.p) ∧
  (u.p ≥ (1.9 : ℝ)) ∧
  (u.τ ≤ (0.15 : ℝ)) ∧
  (u.MbarR ≥ u.Wtilde * u.A * u.p / 24) ∧
  ((0.92 : ℝ) * P.wBar * u.τ * u.tBarCap ^ 2 + u.IbarCap ≤
    ((0.92 : ℝ) ^ 2 / 2) * P.wBar * u.τ ^ 2 * u.tBarCap) ∧
  (8 ≥ P.nLift * u.MbarR * u.A * u.q ^ 2 * u.τ / (u.S * u.IbarCap * P.σMax)) ∧
  (12 ≥ u.A * u.Wtilde * P.nLift * u.q ^ 2 /
    (u.τ * u.S * u.tBarWeb * P.σMaxShear)) ∧
  (u.ν ^ (3.94 : ℝ) ≥ (0.86 : ℝ) * u.p ^ (-2.38 : ℝ) + (0.14 : ℝ) * u.p ^ (0.56 : ℝ)) ∧
  (u.Wcap ≥ (8 : ℝ) * P.ρCap * P.g * P.wTilde * u.tBarCap * u.S ^ (3 / 2 : ℝ) * u.ν /
    (3 * u.A ^ (1 / 2 : ℝ))) ∧
  (u.Wweb ≥ (8 : ℝ) * P.ρWeb * P.g * P.rh * u.τ * u.tBarWeb * u.S ^ (3 / 2 : ℝ) * u.ν /
    (3 * u.A ^ (1 / 2 : ℝ)))

/-- Objective of the Hoburg UAV sizing problem (Equation `\ref{hoburg_objective}`):
total mission fuel weight `W_{fuel,out} + W_{fuel,ret}`. -/
def HoburgUAVVars.objective (u : HoburgUAVVars) : ℝ := u.out.Wfuel + u.ret.Wfuel

/-- Switching a single flight leg between its explicit posynomial drag fit and its implicit
black-box model preserves `SatisfiesAeroProp`. -/
theorem HoburgLegVars.satisfiesAeroProp_blackBox_iff (P : HoburgParams) (S A τ W : ℝ)
    (L : HoburgLegVars) (hCL : 0 < L.CL) (hτ : 0 < τ) (hRe : 0 < L.Re) (hCDp : 0 < L.CDp) :
    L.SatisfiesAeroProp P S A τ W true ↔ L.SatisfiesAeroProp P S A τ W false := by
  simp only [SatisfiesAeroProp, ↓reduceIte]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor
  · rintro ⟨fStar, hfPos, hfEq, hfLe⟩
    exact (hoburgDragFit_le_one_iff_blackBox hCL hτ hRe hfPos hCDp hfEq).mpr hfLe
  · intro hle
    exact ⟨hoburgDragFitImplicit L.CL τ L.Re hCL hτ hRe,
      hoburgDragFitImplicit_pos hCL hτ hRe,
      hoburgDragFitImplicit_spec hCL hτ hRe,
      (hoburgDragFit_le_one_iff_implicit hCL hτ hRe hCDp).mp hle⟩

private lemma HoburgUAVVars.IsPos.tau_pos {u : HoburgUAVVars} (h : u.IsPos) : 0 < u.τ :=
  h.2.2.1

private lemma HoburgLegVars.IsPos.cl_pos {L : HoburgLegVars} (h : L.IsPos) : 0 < L.CL :=
  h.2.2.1

private lemma HoburgLegVars.IsPos.cdp_pos {L : HoburgLegVars} (h : L.IsPos) : 0 < L.CDp :=
  h.2.2.2.2.1

private lemma HoburgLegVars.IsPos.re_pos {L : HoburgLegVars} (h : L.IsPos) : 0 < L.Re :=
  h.2.2.2.2.2.1

private lemma HoburgUAVVars.IsPos.out_pos {u : HoburgUAVVars} (h : u.IsPos) : u.out.IsPos :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma HoburgUAVVars.IsPos.ret_pos {u : HoburgUAVVars} (h : u.IsPos) : u.ret.IsPos :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma HoburgUAVVars.IsPos.sprint_pos {u : HoburgUAVVars} (h : u.IsPos) : u.sprint.IsPos :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- **Hoburg-1 equivalence (Section 6.6)**: replacing the sprint profile-drag posynomial constraint
with the implicit black-box function `f*(C_L, τ, Re) / C_{D_p} ≤ 1` leaves the feasible set and
optimal value unchanged. -/
theorem hoburg_oneBlackBox_iff (P : HoburgParams) (u : HoburgUAVVars) :
    P.IsFeasible u false false true ↔ P.IsFeasible u false false false := by
  refine and_congr_right fun hPos ↦ ?_
  have hs := u.sprint.satisfiesAeroProp_blackBox_iff P u.S u.A u.τ u.Wsprint
    hPos.sprint_pos.cl_pos hPos.tau_pos hPos.sprint_pos.re_pos hPos.sprint_pos.cdp_pos
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ hs

/-- **Hoburg-3 equivalence (Section 6.7)**: replacing all three profile-drag posynomial
constraints (`out`, `ret`, `sprint`) with implicit black-box functions leaves the feasible set and
optimal value unchanged. -/
theorem hoburg_threeBlackBox_iff (P : HoburgParams) (u : HoburgUAVVars) :
    P.IsFeasible u true true true ↔ P.IsFeasible u false false false := by
  refine and_congr_right fun hPos ↦ ?_
  have ho := u.out.satisfiesAeroProp_blackBox_iff P u.S u.A u.τ u.Wout
    hPos.out_pos.cl_pos hPos.tau_pos hPos.out_pos.re_pos hPos.out_pos.cdp_pos
  have hr := u.ret.satisfiesAeroProp_blackBox_iff P u.S u.A u.τ u.Wret
    hPos.ret_pos.cl_pos hPos.tau_pos hPos.ret_pos.re_pos hPos.ret_pos.cdp_pos
  have hs := u.sprint.satisfiesAeroProp_blackBox_iff P u.S u.A u.τ u.Wsprint
    hPos.sprint_pos.cl_pos hPos.tau_pos hPos.sprint_pos.re_pos hPos.sprint_pos.cdp_pos
  exact and_congr ho (and_congr hr (and_congr_left fun _ ↦ hs))

private lemma ten_pow_6_rpow_half : ((10 : ℝ) ^ 6) ^ (1 / 2 : ℝ) = (10 : ℝ) ^ 3 := by
  rw [show (10 : ℝ) ^ 6 = ((10 : ℝ) ^ (3 : ℕ)) ^ (2 : ℕ) by norm_num,
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]

private lemma ten_pow_6_rpow_three_half : ((10 : ℝ) ^ 6) ^ (3 / 2 : ℝ) = (10 : ℝ) ^ 9 := by
  rw [show (10 : ℝ) ^ 6 = ((10 : ℝ) ^ (3 : ℕ)) ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul (by positivity)]
  norm_num

private lemma one_tenth_rpow_le_one_tenth_pow (a b : ℝ) (n : ℕ) (h : (n : ℝ) ≤ a + b) :
    (1 / 10 : ℝ) ^ a * (1 / 10 : ℝ) ^ b ≤ (1 / 10 : ℝ) ^ n := by
  rw [← Real.rpow_add (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_pow,
    ← Real.rpow_natCast (10 : ℝ) n, ← Real.rpow_neg (by norm_num), ← Real.rpow_neg (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

private lemma hoburgDragFit_witness_le_one :
    hoburgDragFitPosynomial.eval ![1 / 10, 1 / 10, 1, 1] ≤ 1 := by
  rw [Posynomial.eval_def]
  simp only [hoburgDragFitPosynomial, Monomial.eval_def, Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.prod_univ_four,
    Real.one_rpow, mul_one]
  have hterm0 : (1 / 10 : ℝ) ^ (5.88 : ℝ) * (1 / 10 : ℝ) ^ (-3.32 : ℝ) ≤ (1 / 10 : ℝ) ^ 2 :=
    one_tenth_rpow_le_one_tenth_pow 5.88 (-3.32) 2 (by norm_num)
  have hterm1 : (1 / 10 : ℝ) ^ (-0.92 : ℝ) * (1 / 10 : ℝ) ^ (6.23 : ℝ) ≤ 1 := by
    rw [← Real.rpow_add (by norm_num), show (-0.92 : ℝ) + (6.23 : ℝ) = 5.31 by norm_num]
    exact Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  have hterm2 : (1 / 10 : ℝ) ^ (-0.01 : ℝ) * (1 / 10 : ℝ) ^ (0.03 : ℝ) ≤ 1 := by
    rw [← Real.rpow_add (by norm_num), show (-0.01 : ℝ) + (0.03 : ℝ) = 0.02 by norm_num]
    exact Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  have hterm3 : (1 / 10 : ℝ) ^ (9.78 : ℝ) * (1 / 10 : ℝ) ^ (1.76 : ℝ) ≤ (1 / 10 : ℝ) ^ 11 :=
    one_tenth_rpow_le_one_tenth_pow 9.78 1.76 11 (by norm_num)
  have hterm4 : (1 / 10 : ℝ) ^ (6.53 : ℝ) * (1 / 10 : ℝ) ^ (-0.52 : ℝ) ≤ 1 := by
    rw [← Real.rpow_add (by norm_num), show (6.53 : ℝ) + (-0.52 : ℝ) = 6.01 by norm_num]
    exact Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  have h0 : (2.56 : ℝ) * ((1 / 10 : ℝ) ^ (5.88 : ℝ) * (1 / 10 : ℝ) ^ (-3.32 : ℝ)) ≤
      (2.56 : ℝ) * (1 / 10 : ℝ) ^ 2 := by gcongr
  have h1 : (3.80e-9 : ℝ) * ((1 / 10 : ℝ) ^ (-0.92 : ℝ) * (1 / 10 : ℝ) ^ (6.23 : ℝ)) ≤
      3.80e-9 := by nlinarith
  have h2 : (2.20e-3 : ℝ) * ((1 / 10 : ℝ) ^ (-0.01 : ℝ) * (1 / 10 : ℝ) ^ (0.03 : ℝ)) ≤
      2.20e-3 := by nlinarith
  have h3 : (1.19e4 : ℝ) * ((1 / 10 : ℝ) ^ (9.78 : ℝ) * (1 / 10 : ℝ) ^ (1.76 : ℝ)) ≤
      (1.19e4 : ℝ) * (1 / 10 : ℝ) ^ 11 := by gcongr
  have h4 : (6.14e-6 : ℝ) * ((1 / 10 : ℝ) ^ (6.53 : ℝ) * (1 / 10 : ℝ) ^ (-0.52 : ℝ)) ≤
      6.14e-6 := by nlinarith
  linarith

/-- Joint non-vacuity witness for the complete Hoburg UAV sizing system
(Equations `\ref{hoburg_objective}`–`\ref{hoburg_struct}`). -/
theorem HoburgParams.exists_feasible_witness :
    ∃ (P : HoburgParams) (u : HoburgUAVVars), P.IsFeasible u false false false := by
  let P : HoburgParams :=
    { ρ := 1000, ρsl := 1, μ := 2 * 10 ^ 8, e := 1, ηEng := 1, ηv := 1, aProp := 10 ^ 12,
      g := 1, hFuel := 10 ^ 10, R := 5000 * 10 ^ 3, Wfixed := 1, fWadd := 1, nLift := 1,
      ρCap := 1, ρWeb := 1, wBar := 10 ^ 6, wTilde := 1, rh := 1,
      σMax := 10 ^ 15, σMaxShear := 10 ^ 15, cLMax := 10 ^ 8,
      hPos := by norm_num }
  let L : HoburgLegVars :=
    { T := 4 * 10 ^ 13, V := 200, CL := 1 / 10, CD := 2, CDp := 1,
      Re := 1, η0 := 4 / 5, ηProp := 4 / 5, ηi := 4 / 5,
      Wfuel := 10 ^ 12, zBre := 1 / 4 }
  let u : HoburgUAVVars :=
    { S := 10 ^ 6, A := 1, τ := 1 / 10, Pmax := 10 ^ 16, Vstall := 30,
      Wpay := 1000, Wtilde := 5 * 10 ^ 11, Wzfw := 7 * 10 ^ 11,
      Weng := 4 * 10 ^ 11, Wwing := 2 * 10 ^ 11,
      Wcap := 10 ^ 11, Wweb := 10 ^ 11,
      Wout := 2 * 10 ^ 12, Wret := 2 * 10 ^ 12,
      WMTO := 4 * 10 ^ 12, Wsprint := 2 * 10 ^ 12,
      p := 2, q := 2, ν := 2, MbarR := 10 ^ 12,
      tBarCap := 1 / 1000, IbarCap := 1 / 1000, tBarWeb := 1,
      out := L, ret := L, sprint := L }
  have hLeg : L.SatisfiesAeroProp P u.S u.A u.τ (2 * 10 ^ 12) false := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [P, L, u]; norm_num
    · dsimp only [P, L, u]; norm_num
    · dsimp only [P, L, u]
      rw [ten_pow_6_rpow_half, Real.one_rpow]
      norm_num
    · dsimp only [P, L, u]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hinv_pi : (1 / 10 : ℝ) ^ 2 / (Real.pi * 1 * 1) < 1 / 300 := by
        have hpos : (0 : ℝ) < Real.pi * 1 * 1 := by positivity
        rw [div_lt_div_iff₀ hpos (by norm_num)]
        linarith
      linarith
    · exact hoburgDragFit_witness_le_one
    · dsimp only [P, L]; norm_num
    · dsimp only [P, L]; norm_num
    · dsimp only [P, L]; norm_num
  have hRng : L.SatisfiesRange P (2 * 10 ^ 12) := by
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only [P, L] <;> norm_num
  have hWeng : (0.0372 : ℝ) * u.Pmax ^ (0.803 : ℝ) ≤ u.Weng := by
    dsimp only [u]
    have h16 : ((10 : ℝ) ^ 16) ^ (0.803 : ℝ) ≤ (10 : ℝ) ^ 13 := by
      have hle : ((10 : ℝ) ^ 16) ^ (0.803 : ℝ) ≤ ((10 : ℝ) ^ 16) ^ (13 / 16 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have heq : ((10 : ℝ) ^ 16) ^ (13 / 16 : ℝ) = (10 : ℝ) ^ 13 := by
        rw [← Real.rpow_natCast (10 : ℝ) 16, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (10 : ℝ) 13]
        norm_num
      linarith
    linarith
  have hNu : (0.86 : ℝ) * u.p ^ (-2.38 : ℝ) + (0.14 : ℝ) * u.p ^ (0.56 : ℝ) ≤
      u.ν ^ (3.94 : ℝ) := by
    dsimp only [u]
    have hp1 : (2 : ℝ) ^ (-2.38 : ℝ) ≤ 1 := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hp2 : (2 : ℝ) ^ (0.56 : ℝ) ≤ 2 := by
      nth_rw 2 [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hnu : (8 : ℝ) ≤ (2 : ℝ) ^ (3.94 : ℝ) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    linarith
  have hWcap : (8 : ℝ) * P.ρCap * P.g * P.wTilde * u.tBarCap * u.S ^ (3 / 2 : ℝ) * u.ν /
      (3 * u.A ^ (1 / 2 : ℝ)) ≤ u.Wcap := by
    dsimp only [P, u]
    rw [ten_pow_6_rpow_three_half, Real.one_rpow]
    norm_num
  have hWweb : (8 : ℝ) * P.ρWeb * P.g * P.rh * u.τ * u.tBarWeb * u.S ^ (3 / 2 : ℝ) * u.ν /
      (3 * u.A ^ (1 / 2 : ℝ)) ≤ u.Wweb := by
    dsimp only [P, u]
    rw [ten_pow_6_rpow_three_half, Real.one_rpow]
    norm_num
  refine ⟨P, u, ?_, hLeg, hLeg, hLeg, hRng, hRng, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hWeng, ?_, ?_,
    ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hNu, hWcap, hWweb⟩
  · refine ⟨by norm_num [u], by norm_num [u], by norm_num [u], by norm_num [u], by norm_num [u],
      by norm_num [u], by norm_num [u], by norm_num [u], by norm_num [u], by norm_num [u],
      by norm_num [u], by norm_num [u], by norm_num [u], by norm_num [u], by norm_num [u],
      by norm_num [u], by norm_num [u], by norm_num [u], by norm_num [u], by norm_num [u],
      by norm_num [u], by norm_num [u], by norm_num [u], ?_, ?_, ?_⟩ <;>
      · dsimp only [u, L, HoburgLegVars.IsPos]
        refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  all_goals (dsimp only [P, L, u]; norm_num)

end HoburgSystem

end Papers.arxiv_2201_08436
