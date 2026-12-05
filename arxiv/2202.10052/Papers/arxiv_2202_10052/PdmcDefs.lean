module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Ching-pei Lee,
   "Global convergence and acceleration of projection methods for feasibility problems involving
   union convex sets", arXiv:2202.10052, https://arxiv.org/abs/2202.10052. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Optimization.VariationalAnalysis.LyapunovIteration
public import PaperLib.Optimization.VariationalAnalysis.MinConvexProx

import TauCeti.Data.EReal.Operations

/-!
# Proximal Difference-of-Min-Convex Optimization: Problem Structure and Subsequential Convergence

Formalizes Section 5 (problem setup, Definition , Assumption
, Remark , operators
`T_PDMC^λ`, `T_FB^λ`, `T_PS^λ`) and Section 5.1 (Theorem , Remark
, Corollary ) of Jan Harold Alcantara and
Ching-pei Lee, *Global convergence and acceleration of projection methods for feasibility problems
involving union convex sets* (`arXiv:2202.10052v1`, `pm-lcp.tex`,
lines 2194–2636), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_10052.minConvexObj`,
  `Papers.arxiv_2202_10052.minConvexObj_ne_bot_of_isProper`,
  `Papers.arxiv_2202_10052.IsMinConvexBaseAssump`,
  `Papers.arxiv_2202_10052.IsMinConvexBaseAssump.lowerSemicontinuous_minConvexObj`,
  `Papers.arxiv_2202_10052.IsMinConvexBaseAssump.tendsto_minConvexObj_cocompact_top`,
  `Papers.arxiv_2202_10052.IsMinConvexBaseAssump.bddBelow_minConvexObj`,
  `Papers.arxiv_2202_10052.IsMinConvexAssump`,
  `Papers.arxiv_2202_10052.IsMinConvexAssump.toBaseAssump`.
- `Papers.arxiv_2202_10052.pdmcLipMax`, `Papers.arxiv_2202_10052.activeMinGrad`,
  `Papers.arxiv_2202_10052.activeMaxGrad`, `Papers.arxiv_2202_10052.pdmcOp`,
  `Papers.arxiv_2202_10052.fbOp`, `Papers.arxiv_2202_10052.psOp`,
  `Papers.arxiv_2202_10052.psOp_eq_metricProjSet`.
- `Papers.arxiv_2202_10052.pdmcDom`, `Papers.arxiv_2202_10052.pdmcComp`,
  `Papers.arxiv_2202_10052.pdmcOp_isUnionUscDecomp`,
  `Papers.arxiv_2202_10052.minConvexObj_step_descent`,
  `Papers.arxiv_2202_10052.apply_ne_top_of_mem_pdmcOp_of_isProper`,
  `Papers.arxiv_2202_10052.bounded_and_cluster_of_descent_of_isUnionUsc_of_base`,
  `Papers.arxiv_2202_10052.bounded_and_cluster_mem_fixedPoints_of_pdmcOp`,
  `Papers.arxiv_2202_10052.pdmcOp_isUnionUscDecomp_of_base_convex`,
  `Papers.arxiv_2202_10052.pdmcOp_isUnionUscDecomp_of_convex`,
  `Papers.arxiv_2202_10052.minConvexObj_step_descent_of_base_convex`,
  `Papers.arxiv_2202_10052.minConvexObj_step_descent_of_convex`,
  `Papers.arxiv_2202_10052.bounded_and_cluster_mem_fixedPoints_of_pdmcOp_of_convex`.

## Source correspondence

- , : re-exported via `Optimization.IsRhoConvex`
  and `Optimization.IsMinRhoConvex` (`IsMinConvexAssump.isMinRhoConvex`).
- , , ,
  , , : `minConvexObj`,
  `minConvexObj_ne_bot_of_isProper`, `IsMinConvexBaseAssump`, `IsMinConvexAssump`,
  `IsMinConvexAssump.toBaseAssump`, `IsMinConvexBaseAssump.isClosed_activeMinSet`,
  `IsMinConvexBaseAssump.isClosed_activeMaxSet`,
  `IsMinConvexAssump.iInf_sub_half_norm_sq_convexOn`,
  `IsMinConvexAssump.mem_subdifferential_h`,
  `IsMinConvexBaseAssump.lowerSemicontinuous_minConvexObj`,
  `IsMinConvexBaseAssump.tendsto_minConvexObj_cocompact_top`,
  `IsMinConvexBaseAssump.bddBelow_minConvexObj`.
- , , , : `pdmcLipMax`,
  `activeMinGrad`, `activeMaxGrad`, `pdmcOp`, `fbOp`, `psOp`, `psOp_eq_metricProjSet`.
- , , :
  `pdmcDom`, `pdmcComp`, `pdmcOp_isUnionUscDecomp`, `pdmcOp_isUnionUsc`,
  `minConvexObj_step_descent`, `isLyapunovFun_minConvexObj_of_continuousOn`,
  `bounded_and_cluster_mem_fixedPoints_of_pdmcOp`,
  `pdmcOp_isUnionUscDecomp_of_base_convex`, `pdmcOp_isUnionUscDecomp_of_convex`,
  `minConvexObj_step_descent_of_base_convex`, `minConvexObj_step_descent_of_convex`,
  `bounded_and_cluster_mem_fixedPoints_of_pdmcOp_of_convex` (sharpness and counterexample
  witnesses live in `Papers.arxiv_2202_10052.PdmcWitnesses`).

## Source notes

In Remark  (b) (`arXiv:2202.10052v1`, `pm-lcp.tex` lines
2282–2294), the active piece set $D_j(g) = \{w \in \mathrm{dom}(g) \mid g(w) = g_j(w)\}$ need not
be closed when pieces $g_{j_1}, g_{j_2}$ have distinct closed domains (witnessed on `ℝ` by
`not_isClosed_activeMinSet_g_witness` in `Papers.arxiv_2202_10052.PdmcWitnesses`). Closedness
holds when $\mathrm{dom}(g_j) = \mathrm{dom}(g)$, while $D_j(M_g^\lambda)$ is always closed and
all convergence theorems of Section 5 hold unconditionally under `IsMinConvexAssump`.

Corollary  (`pm-lcp.tex`, lines 2607–2613) assumes Assumption 5.2(a),
(b), (d), and (e) (`IsMinConvexBaseAssump`) together with convexity of $g = \inf_j g_j$,
omitting Assumption 5.2(c); its proof additionally relies on properness (`TauCeti.IsProper`) and
lower semicontinuity (`LowerSemicontinuous`) of $g$ (sharpness and counterexample witnesses —
`exists_pdmcOp_eq_obj_at_inv_lip`, `corPdmcGConvexWitness_log`,
`exists_counterexample_cor_pdmc_g_convex_without_isProper`, and
`exists_counterexample_cor_pdmc_g_convex_without_lsc` — live in
`Papers.arxiv_2202_10052.PdmcWitnesses`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_10052

open Filter Set Topology Optimization SetValuedMap
open scoped ENNReal NNReal RealInnerProductSpace

section ObjectiveDefs
variable {E ιI ιJ ιM : Type*}

/-- Structured composite objective $V(w) = \inf_i f_i(w) + \inf_j g_j(w) - \sup_m h_m(w)$. -/
def minConvexObj (fᵢ : ιI → E → ℝ) (gⱼ : ιJ → E → EReal) (hₘ : ιM → E → ℝ) (w : E) : EReal :=
  (((⨅ i, fᵢ i w) - (⨆ m, hₘ m w) : ℝ) : EReal) + (⨅ j, gⱼ j w)

/-- Definitional unfolding of `minConvexObj`. -/
theorem minConvexObj_def (fᵢ : ιI → E → ℝ) (gⱼ : ιJ → E → EReal) (hₘ : ιM → E → ℝ) (w : E) :
    minConvexObj fᵢ gⱼ hₘ w = (((⨅ i, fᵢ i w) - (⨆ m, hₘ m w) : ℝ) : EReal) + (⨅ j, gⱼ j w) := by
  rfl

@[simp, grind =]
theorem minConvexObj_eq_bot_iff {fᵢ : ιI → E → ℝ} {gⱼ : ιJ → E → EReal} {hₘ : ιM → E → ℝ}
    {w : E} : minConvexObj fᵢ gⱼ hₘ w = ⊥ ↔ (⨅ j, gⱼ j w) = ⊥ := by
  rw [minConvexObj_def, EReal.add_eq_bot_iff]; simp only [EReal.coe_ne_bot, false_or]

@[simp, grind =]
theorem minConvexObj_eq_top_iff {fᵢ : ιI → E → ℝ} {gⱼ : ιJ → E → EReal} {hₘ : ιM → E → ℝ}
    {w : E} : minConvexObj fᵢ gⱼ hₘ w = ⊤ ↔ (⨅ j, gⱼ j w) = ⊤ := by
  rw [minConvexObj_def]
  refine ⟨fun h ↦ ?_, fun hg ↦ by rw [hg, EReal.coe_add_top]⟩
  rcases eq_or_ne (⨅ j, gⱼ j w) ⊤ with hg | hg
  · exact hg
  · rcases eq_or_ne (⨅ j, gⱼ j w) ⊥ with hbot | hbot
    · rw [hbot, EReal.add_bot] at h; exact absurd h (by simp)
    · rw [← EReal.coe_toReal hg hbot, ← EReal.coe_add] at h; exact absurd h (EReal.coe_ne_top _)

@[simp, grind =]
theorem minConvexObj_zero_h [Nonempty ιM] (fᵢ : ιI → E → ℝ) (gⱼ : ιJ → E → EReal) (w : E) :
    minConvexObj fᵢ gⱼ (0 : ιM → E → ℝ) w = ((⨅ i, fᵢ i w : ℝ) : EReal) + (⨅ j, gⱼ j w) := by
  simp [minConvexObj_def]

/-- The composite objective `minConvexObj fᵢ gⱼ hₘ` never takes the value `⊥` when
$g = \inf_j g_j$ is proper. -/
theorem minConvexObj_ne_bot_of_isProper (fᵢ : ιI → E → ℝ) (gⱼ : ιJ → E → EReal)
    (hₘ : ιM → E → ℝ) (hg_prop : TauCeti.IsProper (fun w ↦ ⨅ j, gⱼ j w)) (w : E) :
    minConvexObj fᵢ gⱼ hₘ w ≠ ⊥ := by
  simp only [ne_eq, minConvexObj_eq_bot_iff]; exact hg_prop.ne_bot w

end ObjectiveDefs

section AssumpDefs
variable {E ιI ιJ ιM : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private lemma continuous_iInf_finite_real_aux {ι : Type*} [Finite ι] [Nonempty ι]
    [TopologicalSpace E] {φ : ι → E → ℝ} (hφ : ∀ k, Continuous (φ k)) :
    Continuous (fun w ↦ ⨅ k, φ k w) := by
  cases nonempty_fintype ι
  rw [show (fun w ↦ ⨅ k, φ k w) = fun w ↦ Finset.univ.inf' Finset.univ_nonempty (fun k ↦ φ k w)
    from funext fun w ↦ le_antisymm
      (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦
        ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) k)
      (le_ciInf fun k ↦ Finset.inf'_le (fun j ↦ φ j w) (Finset.mem_univ k))]
  have hcons (s : Finset ι) (hs : s.Nonempty) : Continuous (fun w ↦ s.inf' hs (fun k ↦ φ k w)) := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton k => simpa using hφ k
    | @cons k t hkt ht ih =>
      rw [show (fun w ↦ (Finset.cons k t hkt).inf' ⟨k, Finset.mem_cons_self k t⟩ (fun j ↦ φ j w)) =
        fun w ↦ min (φ k w) (t.inf' ht (fun j ↦ φ j w)) from funext fun w ↦ Finset.inf'_cons ht _]
      exact (hφ k).min ih
  exact hcons Finset.univ Finset.univ_nonempty

/-- Base assumptions (Assumption 5.2(a), (b), (d), and (e)) on the finite-piece
difference-of-min-convex problem, omitting Assumption 5.2(c) on the pieces $g_j$: $L_i$-smooth
$f_i$ ($L_i > 0$), $C^1$ convex $h_m$, and piecewise coercivity of $f_i + g_j - h_m$. -/
def IsMinConvexBaseAssump (fᵢ : ιI → E → ℝ) (gradfᵢ : ιI → E → E) (Lᵢ : ιI → ℝ)
    (gⱼ : ιJ → E → EReal) (hₘ : ιM → E → ℝ) (gradhₘ : ιM → E → E) : Prop :=
  (∀ i, 0 < Lᵢ i ∧ TauCeti.HasLipschitzGrad (Lᵢ i) (fᵢ i) (gradfᵢ i)) ∧
    (∀ m, ConvexOn ℝ Set.univ (hₘ m) ∧
      (∀ w, HasFDerivAt (hₘ m) (innerSL ℝ (gradhₘ m w)) w) ∧ Continuous (gradhₘ m)) ∧
    (∀ i j m, Tendsto (fun w ↦ (((fᵢ i w - hₘ m w : ℝ) : EReal) + gⱼ j w))
      (cocompact E) (𝓝 ⊤))

/-- Characterization of `IsMinConvexBaseAssump`. -/
theorem isMinConvexBaseAssump_iff {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {Lᵢ : ιI → ℝ}
    {gⱼ : ιJ → E → EReal} {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E} :
    IsMinConvexBaseAssump fᵢ gradfᵢ Lᵢ gⱼ hₘ gradhₘ ↔
      (∀ i, 0 < Lᵢ i ∧ TauCeti.HasLipschitzGrad (Lᵢ i) (fᵢ i) (gradfᵢ i)) ∧
        (∀ m, ConvexOn ℝ Set.univ (hₘ m) ∧
          (∀ w, HasFDerivAt (hₘ m) (innerSL ℝ (gradhₘ m w)) w) ∧ Continuous (gradhₘ m)) ∧
        (∀ i j m, Tendsto (fun w ↦ (((fᵢ i w - hₘ m w : ℝ) : EReal) + gⱼ j w))
          (cocompact E) (𝓝 ⊤)) := Iff.rfl

namespace IsMinConvexBaseAssump
variable {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {Lᵢ : ιI → ℝ} {gⱼ : ιJ → E → EReal}
  {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E}

/-- Positivity of each piece Lipschitz constant $L_i > 0$. -/
lemma lip_pos (h : IsMinConvexBaseAssump fᵢ gradfᵢ Lᵢ gⱼ hₘ gradhₘ) (i : ιI) : 0 < Lᵢ i := (h.1 i).1

/-- $L_i$-Lipschitz gradient property of $f_i$. -/
lemma hasLipschitzGrad (h : IsMinConvexBaseAssump fᵢ gradfᵢ Lᵢ gⱼ hₘ gradhₘ) (i : ιI) :
    TauCeti.HasLipschitzGrad (Lᵢ i) (fᵢ i) (gradfᵢ i) := (h.1 i).2

/-- Global convexity of $h_m$. -/
lemma convexOn_h (h : IsMinConvexBaseAssump fᵢ gradfᵢ Lᵢ gⱼ hₘ gradhₘ) (m : ιM) :
    ConvexOn ℝ Set.univ (hₘ m) := (h.2.1 m).1

/-- Fréchet differentiability of $h_m$ with gradient `gradhₘ m`. -/
lemma hasFDerivAt_h (h : IsMinConvexBaseAssump fᵢ gradfᵢ Lᵢ gⱼ hₘ gradhₘ) (m : ιM) (w : E) :
    HasFDerivAt (hₘ m) (innerSL ℝ (gradhₘ m w)) w := (h.2.1 m).2.1 w

/-- Continuity of `gradhₘ m`. -/
lemma continuous_grad_h (h : IsMinConvexBaseAssump fᵢ gradfᵢ Lᵢ gⱼ hₘ gradhₘ) (m : ιM) :
    Continuous (gradhₘ m) := (h.2.1 m).2.2

/-- Continuity of $h_m$. -/
lemma continuous_h (h : IsMinConvexBaseAssump fᵢ gradfᵢ Lᵢ gⱼ hₘ gradhₘ) (m : ιM) :
    Continuous (hₘ m) := continuous_iff_continuousAt.2 fun w ↦ (h.hasFDerivAt_h m w).continuousAt

/-- Continuity of $f_i$. -/
lemma continuous_f (h : IsMinConvexBaseAssump fᵢ gradfᵢ Lᵢ gⱼ hₘ gradhₘ) (i : ιI) :
    Continuous (fᵢ i) := (h.hasLipschitzGrad i).continuous

/-- Each active-minimum set $D_i(f)$ is closed. -/
theorem isClosed_activeMinSet [Finite ιI] (h : IsMinConvexBaseAssump fᵢ gradfᵢ Lᵢ gⱼ hₘ gradhₘ)
    (i : ιI) : IsClosed (activeMinLocus fᵢ i) :=
  Optimization.isClosed_activeMinLocus h.continuous_f i

/-- Each active-maximum set $D_m(h)$ is closed. -/
theorem isClosed_activeMaxSet [Finite ιM] (h : IsMinConvexBaseAssump fᵢ gradfᵢ Lᵢ gⱼ hₘ gradhₘ)
    (m : ιM) : IsClosed (activeMaxLocus hₘ m) :=
  Optimization.isClosed_activeMaxLocus h.continuous_h m

section FinitePieces
variable [Nonempty ιI] [Finite ιI] [Nonempty ιJ] [Finite ιJ] [Nonempty ιM] [Finite ιM]

omit [Nonempty ιJ] [Finite ιJ] in
/-- Continuity of the smooth-minus-convex real part `w ↦ (⨅ i, fᵢ i w) - (⨆ m, hₘ m w)`. -/
theorem continuous_f_sub_h (h : IsMinConvexBaseAssump fᵢ gradfᵢ Lᵢ gⱼ hₘ gradhₘ) :
    Continuous (fun w ↦ (⨅ i, fᵢ i w) - (⨆ m, hₘ m w)) := by
  have hh_eq : (fun w ↦ ⨆ m, hₘ m w) = fun w ↦ -⨅ m, (-hₘ m w) := by
    ext w; obtain ⟨m₀, hm₀⟩ := exists_eq_ciSup_of_finite (f := fun m ↦ hₘ m w)
    obtain ⟨m₁, hm₁⟩ := exists_eq_ciInf_of_finite (f := fun m ↦ -hₘ m w)
    exact le_antisymm
      (by rw [← hm₀]; linarith [ciInf_le (Set.Finite.bddBelow
        (Set.finite_range fun m ↦ -hₘ m w)) m₀])
      (by rw [← hm₁]; linarith [le_ciSup (Set.Finite.bddAbove
        (Set.finite_range fun m ↦ hₘ m w)) m₁])
  exact (continuous_iInf_finite_real_aux h.continuous_f).sub
    (by rw [hh_eq]; exact (continuous_iInf_finite_real_aux fun m ↦ (h.continuous_h m).neg).neg)

omit [Nonempty ιJ] [Finite ιJ] in
/-- The structured objective `minConvexObj fᵢ gⱼ hₘ` is lower semicontinuous on $E$ when
$g = \inf_j g_j$ is lower semicontinuous. -/
theorem lowerSemicontinuous_minConvexObj (h : IsMinConvexBaseAssump fᵢ gradfᵢ Lᵢ gⱼ hₘ gradhₘ)
    (hg_lsc : LowerSemicontinuous (fun w ↦ ⨅ j, gⱼ j w)) :
    LowerSemicontinuous (minConvexObj fᵢ gⱼ hₘ) := by
  rw [show minConvexObj fᵢ gⱼ hₘ =
      fun w ↦ (((⨅ i, fᵢ i w) - (⨆ m, hₘ m w) : ℝ) : EReal) + (⨅ j, gⱼ j w) from
    funext (minConvexObj_def fᵢ gⱼ hₘ)]
  exact ((continuous_coe_real_ereal.comp h.continuous_f_sub_h).lowerSemicontinuous).add' hg_lsc
    fun _ ↦ EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))

/-- Coercivity of the structured objective `minConvexObj fᵢ gⱼ hₘ` along `cocompact E`. -/
theorem tendsto_minConvexObj_cocompact_top (h : IsMinConvexBaseAssump fᵢ gradfᵢ Lᵢ gⱼ hₘ gradhₘ) :
    Tendsto (minConvexObj fᵢ gⱼ hₘ) (cocompact E) (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real]; intro M
  have hall : ∀ᶠ w in cocompact E, ∀ (i : ιI) (j : ιJ) (m : ιM),
      (M : EReal) < (((fᵢ i w - hₘ m w : ℝ) : EReal) + gⱼ j w) := by
    simp only [Filter.eventually_all]
    exact fun i j m ↦ (EReal.tendsto_nhds_top_iff_real.1 (h.2.2 i j m)) M
  refine hall.mono fun w hw ↦ ?_
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := fun i ↦ fᵢ i w)
  obtain ⟨j₀, hj₀⟩ := exists_eq_ciInf_of_finite (f := fun j ↦ gⱼ j w)
  obtain ⟨m₀, hm₀⟩ := exists_eq_ciSup_of_finite (f := fun m ↦ hₘ m w)
  rw [minConvexObj_def, ← hi₀, ← hj₀, ← hm₀]; exact hw i₀ j₀ m₀

/-- Global real lower bound on `minConvexObj fᵢ gⱼ hₘ`. -/
theorem bddBelow_minConvexObj (h : IsMinConvexBaseAssump fᵢ gradfᵢ Lᵢ gⱼ hₘ gradhₘ)
    (hg_prop : TauCeti.IsProper (fun w ↦ ⨅ j, gⱼ j w))
    (hg_lsc : LowerSemicontinuous (fun w ↦ ⨅ j, gⱼ j w)) :
    ∃ c : ℝ, ∀ w, (c : EReal) ≤ minConvexObj fᵢ gⱼ hₘ w := by
  obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.1
    ((EReal.tendsto_nhds_top_iff_real.1 h.tendsto_minConvexObj_cocompact_top) 0)
  rcases Set.eq_empty_or_nonempty K with hK_empty | hK_ne
  · exact ⟨0, fun w ↦ (hK_sub (by simp [hK_empty])).le⟩
  · obtain ⟨w₀, _, hw₀_min⟩ :=
      ((h.lowerSemicontinuous_minConvexObj hg_lsc).lowerSemicontinuousOn K).exists_isMinOn
        hK_ne hK_comp
    rcases eq_or_ne (minConvexObj fᵢ gⱼ hₘ w₀) ⊤ with htop | htop
    · refine ⟨0, fun w ↦ ?_⟩
      by_cases hwK : w ∈ K
      · exact le_trans le_top (htop ▸ hw₀_min hwK)
      · exact (hK_sub hwK).le
    · refine ⟨min (minConvexObj fᵢ gⱼ hₘ w₀).toReal 0, fun w ↦ ?_⟩
      by_cases hwK : w ∈ K
      · exact (EReal.coe_le_coe_iff.2 (min_le_left _ _)).trans
          ((EReal.coe_toReal htop
            (minConvexObj_ne_bot_of_isProper fᵢ gⱼ hₘ hg_prop w₀)).symm ▸ hw₀_min hwK)
      · exact (EReal.coe_le_coe_iff.2 (min_le_right _ _)).trans (hK_sub hwK).le

end FinitePieces
end IsMinConvexBaseAssump

/-- Standing assumptions on the finite-piece difference-of-min-convex problem: $L_i$-smooth
$f_i$ ($L_i > 0$), proper $\rho$-convex $g_j$ with closed effective domains on which they are
continuous, $C^1$ convex $h_m$, and piecewise coercivity of $f_i + g_j - h_m$. -/
def IsMinConvexAssump (fᵢ : ιI → E → ℝ) (gradfᵢ : ιI → E → E) (Lᵢ : ιI → ℝ)
    (gⱼ : ιJ → E → EReal) (ρ : ℝ) (hₘ : ιM → E → ℝ) (gradhₘ : ιM → E → E) : Prop :=
  (∀ i, 0 < Lᵢ i ∧ TauCeti.HasLipschitzGrad (Lᵢ i) (fᵢ i) (gradfᵢ i)) ∧
    (∀ j, IsClosed {w | gⱼ j w ≠ ⊤} ∧ IsRhoConvex ρ (gⱼ j) ∧
      ContinuousOn (fun w ↦ (gⱼ j w).toReal) {w | gⱼ j w ≠ ⊤}) ∧
    (∀ m, ConvexOn ℝ Set.univ (hₘ m) ∧
      (∀ w, HasFDerivAt (hₘ m) (innerSL ℝ (gradhₘ m w)) w) ∧ Continuous (gradhₘ m)) ∧
    (∀ i j m, Tendsto (fun w ↦ (((fᵢ i w - hₘ m w : ℝ) : EReal) + gⱼ j w))
      (cocompact E) (𝓝 ⊤))

theorem isMinConvexAssump_def (fᵢ : ιI → E → ℝ) (gradfᵢ : ιI → E → E) (Lᵢ : ιI → ℝ)
    (gⱼ : ιJ → E → EReal) (ρ : ℝ) (hₘ : ιM → E → ℝ) (gradhₘ : ιM → E → E) :
    IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ ↔
      (∀ i, 0 < Lᵢ i ∧ TauCeti.HasLipschitzGrad (Lᵢ i) (fᵢ i) (gradfᵢ i)) ∧
        (∀ j, IsClosed {w | gⱼ j w ≠ ⊤} ∧ IsRhoConvex ρ (gⱼ j) ∧
          ContinuousOn (fun w ↦ (gⱼ j w).toReal) {w | gⱼ j w ≠ ⊤}) ∧
        (∀ m, ConvexOn ℝ Set.univ (hₘ m) ∧
          (∀ w, HasFDerivAt (hₘ m) (innerSL ℝ (gradhₘ m w)) w) ∧ Continuous (gradhₘ m)) ∧
        (∀ i j m, Tendsto (fun w ↦ (((fᵢ i w - hₘ m w : ℝ) : EReal) + gⱼ j w))
          (cocompact E) (𝓝 ⊤)) := Iff.rfl

@[simp, grind =]
theorem isMinConvexAssump_iff {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {Lᵢ : ιI → ℝ}
    {gⱼ : ιJ → E → EReal} {ρ : ℝ} {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E} :
    IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ ↔
      (∀ i, 0 < Lᵢ i ∧ TauCeti.HasLipschitzGrad (Lᵢ i) (fᵢ i) (gradfᵢ i)) ∧
        (∀ j, IsClosed {w | gⱼ j w ≠ ⊤} ∧ IsRhoConvex ρ (gⱼ j) ∧
          ContinuousOn (fun w ↦ (gⱼ j w).toReal) {w | gⱼ j w ≠ ⊤}) ∧
        (∀ m, ConvexOn ℝ Set.univ (hₘ m) ∧
          (∀ w, HasFDerivAt (hₘ m) (innerSL ℝ (gradhₘ m w)) w) ∧ Continuous (gradhₘ m)) ∧
        (∀ i j m, Tendsto (fun w ↦ (((fᵢ i w - hₘ m w : ℝ) : EReal) + gⱼ j w))
          (cocompact E) (𝓝 ⊤)) := Iff.rfl

namespace IsMinConvexAssump
variable {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {Lᵢ : ιI → ℝ} {gⱼ : ιJ → E → EReal} {ρ : ℝ}
  {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E}

/-- Projection forgetting Assumption 5.2(c) (`IsMinConvexBaseAssump`). -/
lemma toBaseAssump (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) :
    IsMinConvexBaseAssump fᵢ gradfᵢ Lᵢ gⱼ hₘ gradhₘ := ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- Positivity of each piece Lipschitz constant $L_i > 0$. -/
lemma lip_pos (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) (i : ιI) : 0 < Lᵢ i :=
  h.toBaseAssump.lip_pos i

/-- $L_i$-Lipschitz gradient property of $f_i$. -/
lemma hasLipschitzGrad (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) (i : ιI) :
    TauCeti.HasLipschitzGrad (Lᵢ i) (fᵢ i) (gradfᵢ i) := h.toBaseAssump.hasLipschitzGrad i

/-- Closedness of the effective domain of $g_j$. -/
lemma isClosed_dom (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) (j : ιJ) :
    IsClosed {w | gⱼ j w ≠ ⊤} := (h.2.1 j).1

/-- $\rho$-convexity of $g_j$. -/
lemma isRhoConvex (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) (j : ιJ) :
    IsRhoConvex ρ (gⱼ j) := (h.2.1 j).2.1

/-- Continuity of $g_j$ on its effective domain. -/
lemma continuousOn (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) (j : ιJ) :
    ContinuousOn (fun w ↦ (gⱼ j w).toReal) {w | gⱼ j w ≠ ⊤} := (h.2.1 j).2.2

/-- Global convexity of $h_m$. -/
lemma convexOn_h (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) (m : ιM) :
    ConvexOn ℝ Set.univ (hₘ m) := h.toBaseAssump.convexOn_h m

/-- Fréchet differentiability of $h_m$ with gradient `gradhₘ m`. -/
lemma hasFDerivAt_h (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) (m : ιM) (w : E) :
    HasFDerivAt (hₘ m) (innerSL ℝ (gradhₘ m w)) w := h.toBaseAssump.hasFDerivAt_h m w

/-- Continuity of `gradhₘ m`. -/
lemma continuous_grad_h (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) (m : ιM) :
    Continuous (gradhₘ m) := h.toBaseAssump.continuous_grad_h m

/-- Continuity of $h_m$. -/
lemma continuous_h (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) (m : ιM) :
    Continuous (hₘ m) := h.toBaseAssump.continuous_h m

/-- Continuity of $f_i$. -/
lemma continuous_f (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) (i : ιI) :
    Continuous (fᵢ i) := h.toBaseAssump.continuous_f i

/-- Each piece $g_j$ is lower semicontinuous on $E$. -/
theorem lowerSemicontinuous_piece (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) (j : ιJ) :
    LowerSemicontinuous (gⱼ j) :=
  SetValuedMap.lowerSemicontinuous_of_isClosed_dom
    (h.isRhoConvex j).ne_bot (h.continuousOn j) (h.isClosed_dom j)

/-- Each active-minimum set $D_i(f)$ is closed. -/
theorem isClosed_activeMinSet [Finite ιI] (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ)
    (i : ιI) : IsClosed (activeMinLocus fᵢ i) := h.toBaseAssump.isClosed_activeMinSet i

/-- Each active-maximum set $D_m(h)$ is closed. -/
theorem isClosed_activeMaxSet [Finite ιM] (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ)
    (m : ιM) : IsClosed (activeMaxLocus hₘ m) := h.toBaseAssump.isClosed_activeMaxSet m

/-- When piece $g_j$ shares the common effective domain of $g = \inf_k g_k$ and all pieces share
that domain, $D_j(g) = \{w \mid g(w) \ne \top \wedge g(w) = g_j(w)\}$ is closed. -/
theorem isClosed_activeMinSet_g_of_common_dom [Finite ιJ] [Nonempty ιJ]
    (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) {D : Set E}
    (hdom : ∀ k, {w | gⱼ k w ≠ ⊤} = D) (j : ιJ) :
    IsClosed {w | (⨅ k, gⱼ k w) ≠ ⊤ ∧ (⨅ k, gⱼ k w) = gⱼ j w} := by
  cases nonempty_fintype ιJ
  have hD_closed : IsClosed D := hdom j ▸ h.isClosed_dom j
  have hcont_k : ∀ k, ContinuousOn (fun w ↦ (gⱼ k w).toReal) D :=
    fun k ↦ hdom k ▸ h.continuousOn k
  have hcont_inf : ContinuousOn (fun w ↦ Finset.univ.inf' Finset.univ_nonempty
      (fun k ↦ (gⱼ k w).toReal)) D := by
    have hcons : ∀ s : Finset ιJ, (hs : s.Nonempty) →
        ContinuousOn (fun w ↦ s.inf' hs (fun k ↦ (gⱼ k w).toReal)) D := fun s hs ↦ by
      induction hs using Finset.Nonempty.cons_induction with
      | singleton k => simpa using hcont_k k
      | @cons k t hkt ht ih =>
        rw [show (fun w ↦ (Finset.cons k t hkt).inf' ⟨k, Finset.mem_cons_self k t⟩
            (fun r ↦ (gⱼ r w).toReal)) =
          fun w ↦ min (gⱼ k w).toReal (t.inf' ht (fun r ↦ (gⱼ r w).toReal)) from
            funext fun w ↦ Finset.inf'_cons ht _]
        exact (hcont_k k).inf ih
    exact hcons Finset.univ Finset.univ_nonempty
  have heq : {w | (⨅ k, gⱼ k w) ≠ ⊤ ∧ (⨅ k, gⱼ k w) = gⱼ j w} =
      {w ∈ D | Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (gⱼ k w).toReal) =
        (gⱼ j w).toReal} := by
    ext w
    change ((⨅ k, gⱼ k w) ≠ ⊤ ∧ (⨅ k, gⱼ k w) = gⱼ j w) ↔
      (w ∈ D ∧ Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (gⱼ k w).toReal) = (gⱼ j w).toReal)
    constructor
    · rintro ⟨hne, heq_w⟩
      have hwj : gⱼ j w ≠ ⊤ := heq_w ▸ hne
      have hwD : w ∈ D := by rw [← hdom j]; exact hwj
      have hwk : ∀ k, gⱼ k w ≠ ⊤ := fun k ↦ by change w ∈ {z | gⱼ k z ≠ ⊤}; rwa [hdom k]
      refine ⟨hwD, le_antisymm (Finset.inf'_le (fun k ↦ (gⱼ k w).toReal) (Finset.mem_univ j)) ?_⟩
      refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
      have hle : gⱼ j w ≤ gⱼ k w := heq_w ▸ iInf_le (fun r ↦ gⱼ r w) k
      exact EReal.toReal_le_toReal hle ((h.isRhoConvex j).ne_bot w) (hwk k)
    · rintro ⟨hwD, heq_real⟩
      have hwk : ∀ k, gⱼ k w ≠ ⊤ := fun k ↦ by change w ∈ {z | gⱼ k z ≠ ⊤}; rwa [hdom k]
      have hinf_eq : (⨅ k, gⱼ k w) = gⱼ j w := by
        refine le_antisymm (iInf_le _ j) (le_iInf fun k ↦ ?_)
        rw [← EReal.coe_toReal (hwk j) ((h.isRhoConvex j).ne_bot w),
          ← EReal.coe_toReal (hwk k) ((h.isRhoConvex k).ne_bot w), EReal.coe_le_coe_iff, ← heq_real]
        exact Finset.inf'_le (fun r ↦ (gⱼ r w).toReal) (Finset.mem_univ k)
      exact ⟨hinf_eq ▸ hwk j, hinf_eq⟩
  let S : Set D := {x : D |
    Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (gⱼ k x.1).toReal) = (gⱼ j x.1).toReal}
  have hS : IsClosed S := isClosed_eq
    (continuousOn_iff_continuous_domRestrict.mp hcont_inf)
    (continuousOn_iff_continuous_domRestrict.mp (hcont_k j))
  have himg : Subtype.val '' S = {w ∈ D |
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (gⱼ k w).toReal) = (gⱼ j w).toReal} := by
    ext w; constructor
    · rintro ⟨⟨w, hwD⟩, hwS, rfl⟩; exact ⟨hwD, hwS⟩
    · rintro ⟨hwD, hwS⟩; exact ⟨⟨w, hwD⟩, hwS, rfl⟩
  rw [heq, ← himg]
  exact hD_closed.isClosedEmbedding_subtypeVal.isClosedMap S hS

/-- Quadratic shift convexity `(L / 2) * ‖w‖ ^ 2 - ⨅ i, fᵢ i w` (Remark 5.3(d)). -/
theorem iInf_sub_half_norm_sq_convexOn [Finite ιI] [Nonempty ιI]
    (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) :
    ConvexOn ℝ Set.univ (fun w ↦ ((⨆ k, Lᵢ k) / 2) * ‖w‖ ^ 2 - ⨅ i, fᵢ i w) :=
  Optimization.iInf_sub_half_norm_sq_convexOn_of_hasLipschitzGrad fun i ↦
    ⟨le_trans (h.lip_pos i).le (le_ciSup (Set.Finite.bddAbove (Set.finite_range Lᵢ)) i),
      (h.hasLipschitzGrad i).hasFDerivAt, fun x y ↦ ((h.hasLipschitzGrad i).lipschitz x y).trans
        (mul_le_mul_of_nonneg_right
          (le_ciSup (Set.Finite.bddAbove (Set.finite_range Lᵢ)) i) (norm_nonneg _))⟩

/-- Active-piece subgradient membership `gradhₘ m w ∈ ∂h(w)` (Remark 5.3(e)). -/
theorem mem_subdifferential_h [Finite ιM]
    (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) {m : ιM} {w : E}
    (hw : w ∈ activeMaxLocus hₘ m) :
    innerSL ℝ (gradhₘ m w) ∈ TauCeti.subdifferential (VariationalAnalysis.evalPairing E)
      (fun x ↦ ((⨆ k, hₘ k x : ℝ) : EReal)) w :=
  Optimization.mem_subdifferential_iSup_of_mem_activeMaxLocus h.convexOn_h (h.hasFDerivAt_h m w) hw

/-- The pointwise minimum $g = \inf_j g_j$ is min-$\rho$-convex. -/
theorem isMinRhoConvex [Nonempty ιJ] [Finite ιJ]
    (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) :
    IsMinRhoConvex ρ (fun w ↦ ⨅ j, gⱼ j w) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ιJ
  rw [isMinRhoConvex_iff]
  exact ⟨n, (e (Classical.arbitrary ιJ)).pos, fun k ↦ gⱼ (e.symm k),
    fun k ↦ ⟨h.isRhoConvex (e.symm k), h.lowerSemicontinuous_piece (e.symm k)⟩,
    fun w ↦ (e.symm.iInf_congr (g := fun j ↦ gⱼ j w) fun _ ↦ rfl).symm⟩

section FinitePieces
variable [Nonempty ιI] [Finite ιI] [Nonempty ιJ] [Finite ιJ] [Nonempty ιM] [Finite ιM]

omit [Nonempty ιI] [Finite ιI] [Nonempty ιM] [Finite ιM] in
/-- The composite objective `minConvexObj fᵢ gⱼ hₘ` never takes the value `⊥`. -/
theorem minConvexObj_ne_bot (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) (w : E) :
    minConvexObj fᵢ gⱼ hₘ w ≠ ⊥ :=
  minConvexObj_ne_bot_of_isProper fᵢ gⱼ hₘ h.isMinRhoConvex.isProper w

omit [Nonempty ιJ] [Finite ιJ] in
/-- Continuity of the smooth-minus-convex real part `w ↦ (⨅ i, fᵢ i w) - (⨆ m, hₘ m w)`. -/
theorem continuous_f_sub_h (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) :
    Continuous (fun w ↦ (⨅ i, fᵢ i w) - (⨆ m, hₘ m w)) :=
  h.toBaseAssump.continuous_f_sub_h

/-- The structured objective `minConvexObj fᵢ gⱼ hₘ` is lower semicontinuous on $E$. -/
theorem lowerSemicontinuous_minConvexObj (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) :
    LowerSemicontinuous (minConvexObj fᵢ gⱼ hₘ) :=
  h.toBaseAssump.lowerSemicontinuous_minConvexObj h.isMinRhoConvex.lowerSemicontinuous

/-- Coercivity of the structured objective `minConvexObj fᵢ gⱼ hₘ` along `cocompact E`. -/
theorem tendsto_minConvexObj_cocompact_top (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) :
    Tendsto (minConvexObj fᵢ gⱼ hₘ) (cocompact E) (𝓝 ⊤) :=
  h.toBaseAssump.tendsto_minConvexObj_cocompact_top

/-- Global real lower bound on `minConvexObj fᵢ gⱼ hₘ`. -/
theorem bddBelow_minConvexObj (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) :
    ∃ c : ℝ, ∀ w, (c : EReal) ≤ minConvexObj fᵢ gⱼ hₘ w :=
  h.toBaseAssump.bddBelow_minConvexObj h.isMinRhoConvex.isProper
    h.isMinRhoConvex.lowerSemicontinuous

end FinitePieces
end IsMinConvexAssump
end AssumpDefs

section AlgorithmicOperators

/-- Maximum gradient Lipschitz constant $L = \sup_{i \in I} L_i$. -/
def pdmcLipMax {ιI : Type*} (Lᵢ : ιI → ℝ) : ℝ := ⨆ i, Lᵢ i

theorem pdmcLipMax_def {ιI : Type*} (Lᵢ : ιI → ℝ) : pdmcLipMax Lᵢ = ⨆ i, Lᵢ i := by rfl

/-- Each piece constant $L_i$ is bounded above by `pdmcLipMax Lᵢ`. -/
lemma le_pdmcLipMax {ιI : Type*} [Finite ιI] (Lᵢ : ιI → ℝ) (i : ιI) : Lᵢ i ≤ pdmcLipMax Lᵢ := by
  rw [pdmcLipMax_def]; exact le_ciSup (Set.Finite.bddAbove (Set.finite_range Lᵢ)) i

/-- Positivity of `pdmcLipMax Lᵢ` when every $L_i > 0$. -/
lemma pdmcLipMax_pos {ιI : Type*} [Nonempty ιI] [Finite ιI] {Lᵢ : ιI → ℝ}
    (hL : ∀ i, 0 < Lᵢ i) : 0 < pdmcLipMax Lᵢ :=
  (hL (Classical.arbitrary ιI)).trans_le (le_pdmcLipMax Lᵢ _)

@[simp]
theorem pdmcLipMax_const {ιI : Type*} [Nonempty ιI] (c : ℝ) :
    pdmcLipMax (fun _ : ιI ↦ c) = c := by simp [pdmcLipMax_def]

/-- Active gradient set $f'(w) = \{ \nabla f_i(w) \mid w \in D_i(f) \}$. -/
def activeMinGrad {E ιI : Type*} (fᵢ : ιI → E → ℝ) (gradfᵢ : ιI → E → E) (w : E) : Set E :=
  {v | ∃ i, w ∈ activeMinLocus fᵢ i ∧ v = gradfᵢ i w}

theorem activeMinGrad_def {E ιI : Type*} (fᵢ : ιI → E → ℝ) (gradfᵢ : ιI → E → E) (w : E) :
    activeMinGrad fᵢ gradfᵢ w = {v | ∃ i, w ∈ activeMinLocus fᵢ i ∧ v = gradfᵢ i w} := by rfl

@[simp, grind =]
theorem mem_activeMinGrad_iff {E ιI : Type*} {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {w v : E} :
    v ∈ activeMinGrad fᵢ gradfᵢ w ↔ ∃ i, w ∈ activeMinLocus fᵢ i ∧ v = gradfᵢ i w := by rfl

/-- Nonemptiness of $f'(w)$ for a finite nonempty index type. -/
theorem nonempty_activeMinGrad {E ιI : Type*} [Finite ιI] [Nonempty ιI]
    (fᵢ : ιI → E → ℝ) (gradfᵢ : ιI → E → E) (w : E) : (activeMinGrad fᵢ gradfᵢ w).Nonempty :=
  let ⟨i, hi⟩ := exists_mem_activeMinLocus fᵢ w
  ⟨gradfᵢ i w, mem_activeMinGrad_iff.mpr ⟨i, hi, rfl⟩⟩

/-- Active gradient set $h'(w) = \{ \nabla h_m(w) \mid w \in D_m(h) \}$. -/
def activeMaxGrad {E ιM : Type*} (hₘ : ιM → E → ℝ) (gradhₘ : ιM → E → E) (w : E) : Set E :=
  {v | ∃ m, w ∈ activeMaxLocus hₘ m ∧ v = gradhₘ m w}

theorem activeMaxGrad_def {E ιM : Type*} (hₘ : ιM → E → ℝ) (gradhₘ : ιM → E → E) (w : E) :
    activeMaxGrad hₘ gradhₘ w = {v | ∃ m, w ∈ activeMaxLocus hₘ m ∧ v = gradhₘ m w} := by rfl

@[simp, grind =]
theorem mem_activeMaxGrad_iff {E ιM : Type*} {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E} {w v : E} :
    v ∈ activeMaxGrad hₘ gradhₘ w ↔ ∃ m, w ∈ activeMaxLocus hₘ m ∧ v = gradhₘ m w := by rfl

/-- Nonemptiness of $h'(w)$ for a finite nonempty index type. -/
theorem nonempty_activeMaxGrad {E ιM : Type*} [Finite ιM] [Nonempty ιM]
    (hₘ : ιM → E → ℝ) (gradhₘ : ιM → E → E) (w : E) : (activeMaxGrad hₘ gradhₘ w).Nonempty :=
  let ⟨m, hm⟩ := exists_mem_activeMaxLocus hₘ w
  ⟨gradhₘ m w, mem_activeMaxGrad_iff.mpr ⟨m, hm, rfl⟩⟩

section OperatorSpace
variable {E ιI ιJ ιM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Proximal difference-of-min-convex algorithmic operator $T_{\mathrm{PDMC}}^{\lambda}$. -/
def pdmcOp (fᵢ : ιI → E → ℝ) (gradfᵢ : ιI → E → E) (gⱼ : ιJ → E → EReal)
    (hₘ : ιM → E → ℝ) (gradhₘ : ιM → E → E) (lam : ℝ≥0) (w : E) : Set E :=
  ⋃ (y ∈ activeMinGrad fᵢ gradfᵢ w) (v ∈ activeMaxGrad hₘ gradhₘ w),
    TauCeti.moreauYosidaResolvent (fun x ↦ ⨅ j, gⱼ j x) lam (w - (lam : ℝ) • y + (lam : ℝ) • v)

theorem pdmcOp_def (fᵢ : ιI → E → ℝ) (gradfᵢ : ιI → E → E) (gⱼ : ιJ → E → EReal)
    (hₘ : ιM → E → ℝ) (gradhₘ : ιM → E → E) (lam : ℝ≥0) (w : E) :
    pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam w =
      ⋃ (y ∈ activeMinGrad fᵢ gradfᵢ w) (v ∈ activeMaxGrad hₘ gradhₘ w),
        TauCeti.moreauYosidaResolvent (fun x ↦ ⨅ j, gⱼ j x) lam
          (w - (lam : ℝ) • y + (lam : ℝ) • v) := by rfl

@[simp, grind =]
theorem mem_pdmcOp_iff {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {gⱼ : ιJ → E → EReal}
    {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E} {lam : ℝ≥0} {w wPlus : E} :
    wPlus ∈ pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam w ↔
      ∃ y ∈ activeMinGrad fᵢ gradfᵢ w, ∃ v ∈ activeMaxGrad hₘ gradhₘ w,
        wPlus ∈ TauCeti.moreauYosidaResolvent (fun x ↦ ⨅ j, gⱼ j x) lam
          (w - (lam : ℝ) • y + (lam : ℝ) • v) := by simp [pdmcOp_def]

/-- Active-index characterization of membership in `pdmcOp`. -/
theorem mem_pdmcOp_iff_exists_index {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E}
    {gⱼ : ιJ → E → EReal} {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E} {lam : ℝ≥0} {w wPlus : E} :
    wPlus ∈ pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam w ↔
      ∃ (i : ιI) (m : ιM), w ∈ activeMinLocus fᵢ i ∧ w ∈ activeMaxLocus hₘ m ∧
        wPlus ∈ TauCeti.moreauYosidaResolvent (fun x ↦ ⨅ j, gⱼ j x) lam
          (w - (lam : ℝ) • gradfᵢ i w + (lam : ℝ) • gradhₘ m w) := by
  rw [mem_pdmcOp_iff]
  exact ⟨fun ⟨_, hy, _, hv, hw⟩ ↦
      let ⟨i, hi, hy_eq⟩ := mem_activeMinGrad_iff.mp hy
      let ⟨m, hm, hv_eq⟩ := mem_activeMaxGrad_iff.mp hv
      ⟨i, m, hi, hm, hy_eq ▸ hv_eq ▸ hw⟩,
    fun ⟨i, m, hi, hm, hw⟩ ↦
      ⟨gradfᵢ i w, mem_activeMinGrad_iff.mpr ⟨i, hi, rfl⟩,
       gradhₘ m w, mem_activeMaxGrad_iff.mpr ⟨m, hm, rfl⟩, hw⟩⟩

/-- Forward–backward algorithmic operator $T_{\mathrm{FB}}^{\lambda}$ (`pdmcOp` with
$h_m \equiv 0$). -/
def fbOp (fᵢ : ιI → E → ℝ) (gradfᵢ : ιI → E → E) (gⱼ : ιJ → E → EReal) (lam : ℝ≥0) (w : E) :
    Set E :=
  pdmcOp fᵢ gradfᵢ gⱼ (0 : Fin 1 → E → ℝ) (0 : Fin 1 → E → E) lam w

theorem fbOp_def (fᵢ : ιI → E → ℝ) (gradfᵢ : ιI → E → E) (gⱼ : ιJ → E → EReal) (lam : ℝ≥0)
    (w : E) :
    fbOp fᵢ gradfᵢ gⱼ lam w =
      pdmcOp fᵢ gradfᵢ gⱼ (0 : Fin 1 → E → ℝ) (0 : Fin 1 → E → E) lam w := by rfl

@[simp, grind =]
theorem mem_fbOp_iff {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {gⱼ : ιJ → E → EReal}
    {lam : ℝ≥0} {w wPlus : E} :
    wPlus ∈ fbOp fᵢ gradfᵢ gⱼ lam w ↔
      ∃ y ∈ activeMinGrad fᵢ gradfᵢ w,
        wPlus ∈ TauCeti.moreauYosidaResolvent (fun x ↦ ⨅ j, gⱼ j x) lam (w - (lam : ℝ) • y) := by
  rw [fbOp_def, mem_pdmcOp_iff]
  constructor
  · rintro ⟨y, hy, v, hv, hw⟩
    obtain ⟨m, _, rfl⟩ := mem_activeMaxGrad_iff.mp hv
    exact ⟨y, hy, by simpa only [Pi.zero_apply, smul_zero, add_zero] using hw⟩
  · rintro ⟨y, hy, hw⟩
    refine ⟨y, hy, 0, mem_activeMaxGrad_iff.mpr ⟨0, by rw [mem_activeMaxLocus_iff]; simp, rfl⟩, ?_⟩
    simpa only [smul_zero, add_zero] using hw

/-- Projected subgradient operator $T_{\mathrm{PS}}^{\lambda}$ on $\bigcup_{j \in J} R_j$. -/
def psOp (fᵢ : ιI → E → ℝ) (gradfᵢ : ιI → E → E) (R : ιJ → Set E) (lam : ℝ≥0) (w : E) :
    Set E :=
  fbOp fᵢ gradfᵢ (fun j ↦ VariationalAnalysis.charIndicator (R j)) lam w

theorem psOp_def (fᵢ : ιI → E → ℝ) (gradfᵢ : ιI → E → E) (R : ιJ → Set E) (lam : ℝ≥0)
    (w : E) :
    psOp fᵢ gradfᵢ R lam w =
      fbOp fᵢ gradfᵢ (fun j ↦ VariationalAnalysis.charIndicator (R j)) lam w := by rfl

@[simp, grind =]
theorem mem_psOp_iff {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {R : ιJ → Set E}
    {lam : ℝ≥0} {w wPlus : E} :
    wPlus ∈ psOp fᵢ gradfᵢ R lam w ↔
      ∃ y ∈ activeMinGrad fᵢ gradfᵢ w,
        wPlus ∈ TauCeti.moreauYosidaResolvent
          (fun x ↦ ⨅ j, VariationalAnalysis.charIndicator (R j) x) lam (w - (lam : ℝ) • y) := by
  rw [psOp_def, mem_fbOp_iff]

end OperatorSpace

/-- Pointwise infimum of characteristic indicators equals the characteristic indicator of the
union. -/
theorem iInf_charIndicator_eq {E ιJ : Type*} (R : ιJ → Set E) (x : E) :
    (⨅ j, VariationalAnalysis.charIndicator (R j) x) =
      VariationalAnalysis.charIndicator (⋃ j, R j) x := by
  by_cases hx : x ∈ ⋃ j, R j
  · rw [VariationalAnalysis.charIndicator_of_mem hx]
    obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.1 hx
    exact le_antisymm ((iInf_le _ j₀).trans_eq (VariationalAnalysis.charIndicator_of_mem hj₀))
      (le_iInf fun j ↦ VariationalAnalysis.charIndicator_nonneg (R j) x)
  · rw [VariationalAnalysis.charIndicator_of_notMem hx]
    have hnot : ∀ j, x ∉ R j := fun j hj ↦ hx (Set.mem_iUnion.2 ⟨j, hj⟩)
    simp [hnot]

/-- When `⋃ j, R j` is nonempty and `0 < lam`, `psOp` equals the union of metric projections onto
`⋃ j, R j` over active gradient steps `w - lam • y` (`y ∈ activeMinGrad fᵢ gradfᵢ w`). -/
theorem psOp_eq_metricProjSet {E ιI ιJ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {R : ιJ → Set E}
    (hne : (⋃ j, R j).Nonempty) {lam : ℝ≥0} (hlam : 0 < lam) (w : E) :
    psOp fᵢ gradfᵢ R lam w =
      ⋃ y ∈ activeMinGrad fᵢ gradfᵢ w, Metric.metricProjSet (⋃ j, R j) (w - (lam : ℝ) • y) := by
  ext wPlus; simp only [mem_psOp_iff, Set.mem_iUnion, exists_prop]
  refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  rw [show (fun x ↦ ⨅ j, VariationalAnalysis.charIndicator (R j) x) =
      VariationalAnalysis.charIndicator (⋃ j, R j) from funext (iInf_charIndicator_eq R),
    Optimization.moreauYosidaResolvent_charIndicator_eq_metricProjSet hne hlam]

end AlgorithmicOperators

section UnionUscAndDescent

section DecompDefs
variable {E ιI ιJ ιM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Component domain $D_{(i,j,m)}$ of `pdmcOp` in the $\rho$-convex decomposition. -/
def pdmcDom (fᵢ : ιI → E → ℝ) (gradfᵢ : ιI → E → E) (gⱼ : ιJ → E → EReal)
    (hₘ : ιM → E → ℝ) (gradhₘ : ιM → E → E) (lam : ℝ≥0) (k : ιI × ιJ × ιM) : Set E :=
  activeMinLocus fᵢ k.1 ∩ activeMaxLocus hₘ k.2.2 ∩
    (fun w ↦ w - (lam : ℝ) • gradfᵢ k.1 w + (lam : ℝ) • gradhₘ k.2.2 w) ⁻¹'
      {z | TauCeti.moreauYosida (fun x ↦ ⨅ j, gⱼ j x) lam z =
        TauCeti.moreauYosida (gⱼ k.2.1) lam z}

theorem pdmcDom_def (fᵢ : ιI → E → ℝ) (gradfᵢ : ιI → E → E) (gⱼ : ιJ → E → EReal)
    (hₘ : ιM → E → ℝ) (gradhₘ : ιM → E → E) (lam : ℝ≥0) (k : ιI × ιJ × ιM) :
    pdmcDom fᵢ gradfᵢ gⱼ hₘ gradhₘ lam k =
      activeMinLocus fᵢ k.1 ∩ activeMaxLocus hₘ k.2.2 ∩
        (fun w ↦ w - (lam : ℝ) • gradfᵢ k.1 w + (lam : ℝ) • gradhₘ k.2.2 w) ⁻¹'
          {z | TauCeti.moreauYosida (fun x ↦ ⨅ j, gⱼ j x) lam z =
            TauCeti.moreauYosida (gⱼ k.2.1) lam z} := by rfl

@[simp, grind =]
theorem mem_pdmcDom_iff {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {gⱼ : ιJ → E → EReal}
    {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E} {lam : ℝ≥0} {k : ιI × ιJ × ιM} {w : E} :
    w ∈ pdmcDom fᵢ gradfᵢ gⱼ hₘ gradhₘ lam k ↔
      w ∈ activeMinLocus fᵢ k.1 ∧ w ∈ activeMaxLocus hₘ k.2.2 ∧
        TauCeti.moreauYosida (fun x ↦ ⨅ j, gⱼ j x) lam
            (w - (lam : ℝ) • gradfᵢ k.1 w + (lam : ℝ) • gradhₘ k.2.2 w) =
          TauCeti.moreauYosida (gⱼ k.2.1) lam
            (w - (lam : ℝ) • gradfᵢ k.1 w + (lam : ℝ) • gradhₘ k.2.2 w) := by
  simp only [pdmcDom_def, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, and_assoc]

/-- Component operator $T_{(i,j,m)}$ of `pdmcOp` in the $\rho$-convex decomposition. -/
def pdmcComp (gradfᵢ : ιI → E → E) (gⱼ : ιJ → E → EReal) (gradhₘ : ιM → E → E)
    (lam : ℝ≥0) (k : ιI × ιJ × ιM) (w : E) : Set E :=
  {TauCeti.proximalMap (gⱼ k.2.1) lam
    (w - (lam : ℝ) • gradfᵢ k.1 w + (lam : ℝ) • gradhₘ k.2.2 w)}

theorem pdmcComp_def (gradfᵢ : ιI → E → E) (gⱼ : ιJ → E → EReal) (gradhₘ : ιM → E → E)
    (lam : ℝ≥0) (k : ιI × ιJ × ιM) (w : E) :
    pdmcComp gradfᵢ gⱼ gradhₘ lam k w =
      {TauCeti.proximalMap (gⱼ k.2.1) lam
        (w - (lam : ℝ) • gradfᵢ k.1 w + (lam : ℝ) • gradhₘ k.2.2 w)} := by rfl

@[simp, grind =]
theorem mem_pdmcComp_iff {gradfᵢ : ιI → E → E} {gⱼ : ιJ → E → EReal} {gradhₘ : ιM → E → E}
    {lam : ℝ≥0} {k : ιI × ιJ × ιM} {w wPlus : E} :
    wPlus ∈ pdmcComp gradfᵢ gⱼ gradhₘ lam k w ↔
      wPlus = TauCeti.proximalMap (gⱼ k.2.1) lam
        (w - (lam : ℝ) • gradfᵢ k.1 w + (lam : ℝ) • gradhₘ k.2.2 w) := by simp [pdmcComp_def]

end DecompDefs

section FiniteDimDecomp
variable {E ιI ιJ ιM : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nonempty ιI] [Finite ιI] [Nonempty ιJ] [Finite ιJ] [Nonempty ιM] [Finite ιM]
  {fᵢ : ιI → E → ℝ} {gradfᵢ : ιI → E → E} {Lᵢ : ιI → ℝ} {gⱼ : ιJ → E → EReal} {ρ : ℝ}
  {hₘ : ιM → E → ℝ} {gradhₘ : ιM → E → E}

/-- Explicit `SetValuedMap.IsUnionUscDecomp` of `pdmcOp` over nonempty component domains when
`0 < lam` and `lam < rhoStepThreshold ρ`. -/
theorem pdmcOp_isUnionUscDecomp (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ)
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_rho : ((lam : ℝ) : EReal) < rhoStepThreshold ρ) :
    SetValuedMap.IsUnionUscDecomp (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam)
      (fun k : {k : ιI × ιJ × ιM // (pdmcDom fᵢ gradfᵢ gⱼ hₘ gradhₘ lam k).Nonempty} ↦
        pdmcDom fᵢ gradfᵢ gⱼ hₘ gradhₘ lam k.1)
      (fun k ↦ pdmcComp gradfᵢ gⱼ gradhₘ lam k.1) := by
  have hρlam : 0 < 1 + ρ * (lam : ℝ) := coe_lt_rhoStepThreshold_iff.1 hlam_rho
  have hstep_cont : ∀ i m,
      Continuous (fun w ↦ w - (lam : ℝ) • gradfᵢ i w + (lam : ℝ) • gradhₘ m w) := fun i m ↦
    (continuous_id.sub (continuous_const.smul (h.hasLipschitzGrad i).continuous_grad)).add
      (continuous_const.smul (h.continuous_grad_h m))
  rw [isUnionUscDecomp_iff]
  refine ⟨inferInstance, fun k ↦ ⟨?_, k.2⟩, ?_, fun k w hw ↦ ?_, fun w ↦ ?_⟩
  · rw [pdmcDom_def]
    exact ((h.isClosed_activeMinSet k.1.1).inter (h.isClosed_activeMaxSet k.1.2.2)).inter
      ((isClosed_activeMoreauSet (fun j ↦ ⟨h.lowerSemicontinuous_piece j, h.isRhoConvex j⟩)
        hlam_pos hρlam k.1.2.1).preimage (hstep_cont k.1.1 k.1.2.2))
  · ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Subtype.exists]
    obtain ⟨i, hi⟩ := exists_mem_activeMinLocus fᵢ w
    obtain ⟨m, hm⟩ := exists_mem_activeMaxLocus hₘ w
    obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun j' ↦
      TauCeti.moreauYosida (gⱼ j') lam (w - (lam : ℝ) • gradfᵢ i w + (lam : ℝ) • gradhₘ m w))
    have hmem : w ∈ pdmcDom fᵢ gradfᵢ gⱼ hₘ gradhₘ lam (i, j, m) :=
      mem_pdmcDom_iff.2 ⟨hi, hm, (moreauYosida_iInf gⱼ hlam_pos _).trans hj.symm⟩
    exact ⟨(i, j, m), ⟨w, hmem⟩, hmem⟩
  · have hprox_cont := (lipschitzWith_proximalMap_of_isRhoConvex (h.isRhoConvex k.1.2.1)
      (h.lowerSemicontinuous_piece k.1.2.1) hlam_pos hρlam).continuous
    let fcomp : E → E := fun x ↦ TauCeti.proximalMap (gⱼ k.1.2.1) lam
      (x - (lam : ℝ) • gradfᵢ k.1.1 x + (lam : ℝ) • gradhₘ k.1.2.2 x)
    have hcomp_eq : pdmcComp gradfᵢ gⱼ gradhₘ lam k.1 = fun x ↦ {fcomp x} :=
      funext (pdmcComp_def gradfᵢ gⱼ gradhₘ lam k.1)
    rw [hcomp_eq]
    exact ⟨SetValuedMap.isUscWithin_singleton_iff.2
      ⟨hw, (hprox_cont.comp (hstep_cont k.1.1 k.1.2.2)).continuousWithinAt⟩, isCompact_singleton⟩
  · ext wPlus
    simp only [Set.mem_iUnion, SetValuedMap.mem_activeIndices_iff, mem_pdmcDom_iff,
      mem_pdmcComp_iff, exists_prop, Subtype.exists, Prod.exists]
    rw [mem_pdmcOp_iff_exists_index]
    constructor
    · rintro ⟨i, m, hi, hm, hwPlus⟩; rw [moreauYosidaResolvent_iInf] at hwPlus
      obtain ⟨j, hj_eq, hwPlus_j⟩ := Set.mem_iUnion₂.1 hwPlus
      exact ⟨i, j, m, ⟨w, mem_pdmcDom_iff.2 ⟨hi, hm, hj_eq⟩⟩, ⟨hi, hm, hj_eq⟩,
        (eq_proximalMap_iff_mem_moreauYosidaResolvent_of_isRhoConvex
          (h.isRhoConvex j) (h.lowerSemicontinuous_piece j) hlam_pos hρlam).2 hwPlus_j⟩
    · rintro ⟨i, j, m, _, ⟨hi, hm, hj_eq⟩, rfl⟩
      refine ⟨i, m, hi, hm, ?_⟩; rw [moreauYosidaResolvent_iInf]
      exact Set.mem_iUnion₂.2 ⟨j, hj_eq, proximalMap_mem_moreauYosidaResolvent_of_isRhoConvex
        (h.isRhoConvex j) (h.lowerSemicontinuous_piece j) hlam_pos hρlam _⟩

/-- Under `IsMinConvexAssump`, `pdmcOp` is union upper semicontinuous whenever `0 < lam` and
`lam < rhoStepThreshold ρ`. -/
theorem pdmcOp_isUnionUsc (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ)
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_rho : ((lam : ℝ) : EReal) < rhoStepThreshold ρ) :
    SetValuedMap.IsUnionUsc (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam) :=
  (pdmcOp_isUnionUscDecomp h hlam_pos hlam_rho).isUnionUsc

omit [FiniteDimensional ℝ E] in
private lemma proximal_penalty_diff_eq {lam : ℝ≥0} (hlam_pos : 0 < lam) (w wPlus y v : E) :
    dist (w - (lam : ℝ) • y + (lam : ℝ) • v) wPlus ^ 2 / (2 * (lam : ℝ)) -
        dist (w - (lam : ℝ) • y + (lam : ℝ) • v) w ^ 2 / (2 * (lam : ℝ)) =
      ‖wPlus - w‖ ^ 2 / (2 * (lam : ℝ)) + ⟪y, wPlus - w⟫ - ⟪v, wPlus - w⟫ := by
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam_pos
  have hz1 : (w - (lam : ℝ) • y + (lam : ℝ) • v) - wPlus =
      -((wPlus - w) + (lam : ℝ) • (y - v)) := by rw [smul_sub]; module
  have hz0 : (w - (lam : ℝ) • y + (lam : ℝ) • v) - w = -((lam : ℝ) • (y - v)) := by
    rw [smul_sub]; module
  rw [dist_eq_norm, dist_eq_norm, hz1, hz0, norm_neg, norm_neg, norm_add_sq_real, norm_smul,
    Real.norm_of_nonneg hlam'.le, mul_pow, real_inner_smul_right, inner_sub_right,
    real_inner_comm (wPlus - w) y, real_inner_comm (wPlus - w) v]
  field_simp [hlam'.ne']; ring

omit [FiniteDimensional ℝ E] [Nonempty ιI] [Nonempty ιJ] [Finite ιJ] [Nonempty ιM] in
private lemma minConvexObj_step_descent_aux
    (h : IsMinConvexBaseAssump fᵢ gradfᵢ Lᵢ gⱼ hₘ gradhₘ)
    (hg_bot : ∀ w, (⨅ j, gⱼ j w) ≠ ⊥)
    {lam : ℝ≥0} (hlam_pos : 0 < lam) {w wPlus : E} {i : ιI} {m : ιM}
    (hi : w ∈ activeMinLocus fᵢ i) (hm : w ∈ activeMaxLocus hₘ m) {extra : ℝ}
    (hprox : (⨅ j, gⱼ j wPlus) + ((dist (w - (lam : ℝ) • gradfᵢ i w + (lam : ℝ) • gradhₘ m w)
        wPlus ^ 2 / (2 * (lam : ℝ)) : ℝ) : EReal) + (extra : EReal) ≤
      (⨅ j, gⱼ j w) + ((dist (w - (lam : ℝ) • gradfᵢ i w + (lam : ℝ) • gradhₘ m w)
        w ^ 2 / (2 * (lam : ℝ)) : ℝ) : EReal)) :
    minConvexObj fᵢ gⱼ hₘ wPlus +
        (((1 - (lam : ℝ) * pdmcLipMax Lᵢ) / (2 * (lam : ℝ)) * ‖wPlus - w‖ ^ 2 +
          extra : ℝ) : EReal) ≤
      minConvexObj fᵢ gⱼ hₘ w := by
  set g : E → EReal := fun x ↦ ⨅ j, gⱼ j x
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam_pos
  rcases eq_or_ne (g w) ⊤ with hg_top | hg_top
  · rw [minConvexObj_eq_top_iff.2 hg_top]; exact le_top
  have hg_bot_w : g w ≠ ⊥ := hg_bot w
  have hg_bot_wPlus : g wPlus ≠ ⊥ := hg_bot wPlus
  have hprox_top : g wPlus + ((dist (w - (lam : ℝ) • gradfᵢ i w + (lam : ℝ) • gradhₘ m w)
      wPlus ^ 2 / (2 * (lam : ℝ)) : ℝ) : EReal) + (extra : EReal) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.add_ne_top hg_top (EReal.coe_ne_top _)) hprox
  have hg_top_wPlus : (⨅ j, gⱼ j wPlus) ≠ ⊤ := fun ht ↦ hprox_top (by
    dsimp only [g]; rw [ht, EReal.top_add_coe, EReal.top_add_coe])
  dsimp only [g] at hprox hg_top hg_bot_w hg_bot_wPlus
  rw [← EReal.coe_toReal hg_top_wPlus hg_bot_wPlus, ← EReal.coe_toReal hg_top hg_bot_w,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hprox
  have hpen := proximal_penalty_diff_eq hlam_pos w wPlus (gradfᵢ i w) (gradhₘ m w)
  have hf_bound : (⨅ k, fᵢ k wPlus) ≤
      (⨅ k, fᵢ k w) + ⟪gradfᵢ i w, wPlus - w⟫ + (pdmcLipMax Lᵢ / 2) * ‖wPlus - w‖ ^ 2 := by
    have hinf := ciInf_le (Set.Finite.bddBelow (Set.finite_range fun k ↦ fᵢ k wPlus)) i
    have hdesc := (h.hasLipschitzGrad i).apply_le_add_inner_add_div_norm_sq w wPlus
    rw [mem_activeMinLocus_iff] at hi
    linarith [mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_pdmcLipMax Lᵢ i) (by norm_num : (0 : ℝ) ≤ 2))
      (sq_nonneg ‖wPlus - w‖)]
  have hh_bound : (⨆ k, hₘ k w) + ⟪gradhₘ m w, wPlus - w⟫ ≤ (⨆ k, hₘ k wPlus) := by
    rw [mem_activeMaxLocus_iff.1 hm]
    exact ((h.convexOn_h m).add_inner_le_of_hasFDerivAt (h.hasFDerivAt_h m w) wPlus).trans
      (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun k ↦ hₘ k wPlus)) m)
  have h1 : ‖wPlus - w‖ ^ 2 / (2 * (lam : ℝ)) - (pdmcLipMax Lᵢ / 2) * ‖wPlus - w‖ ^ 2 =
      (1 - (lam : ℝ) * pdmcLipMax Lᵢ) / (2 * (lam : ℝ)) * ‖wPlus - w‖ ^ 2 := by
    field_simp [hlam'.ne']
  rw [minConvexObj_def, minConvexObj_def,
    ← EReal.coe_toReal hg_top_wPlus hg_bot_wPlus, ← EReal.coe_toReal hg_top hg_bot_w,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

omit [FiniteDimensional ℝ E] [Nonempty ιI] [Nonempty ιM] in
/-- **One-step Lyapunov descent inequality for `pdmcOp`**: for `0 < lam` and
`wPlus ∈ pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam w`,
`V wPlus + ((1 - lam * L) / (2 * lam)) * ‖wPlus - w‖ ^ 2 ≤ V w`. -/
theorem minConvexObj_step_descent (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ)
    {lam : ℝ≥0} (hlam_pos : 0 < lam) {w wPlus : E}
    (hwPlus : wPlus ∈ pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam w) :
    minConvexObj fᵢ gⱼ hₘ wPlus +
        (((1 - (lam : ℝ) * pdmcLipMax Lᵢ) / (2 * (lam : ℝ)) * ‖wPlus - w‖ ^ 2 : ℝ) : EReal) ≤
      minConvexObj fᵢ gⱼ hₘ w := by
  obtain ⟨i, m, hi, hm, hres⟩ := mem_pdmcOp_iff_exists_index.1 hwPlus
  simpa using minConvexObj_step_descent_aux h.toBaseAssump h.isMinRhoConvex.isProper.ne_bot
    hlam_pos hi hm (extra := 0)
    (by simpa using TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hlam_pos hres w)

omit [FiniteDimensional ℝ E] [Nonempty ιI] [Finite ιI] [Nonempty ιJ] [Finite ιJ]
  [Nonempty ιM] [Finite ιM] in
/-- Every output of `pdmcOp` has finite composite objective value (`≠ ⊤`) whenever
$g = \inf_j g_j$ is proper. -/
theorem apply_ne_top_of_mem_pdmcOp_of_isProper
    (hg_prop : TauCeti.IsProper (fun x ↦ ⨅ j, gⱼ j x))
    {lam : ℝ≥0} (hlam_pos : 0 < lam) {w wPlus : E}
    (hwPlus : wPlus ∈ pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam w) :
    minConvexObj fᵢ gⱼ hₘ wPlus ≠ ⊤ := by
  obtain ⟨i, m, _, _, hres⟩ := mem_pdmcOp_iff_exists_index.1 hwPlus
  simp only [ne_eq, minConvexObj_eq_top_iff]
  exact TauCeti.apply_ne_top_of_mem_moreauYosidaResolvent (φ := fun x ↦ ⨅ j, gⱼ j x) hres
    (TauCeti.moreauYosida_ne_top_of_isProper hg_prop hlam_pos _)

omit [FiniteDimensional ℝ E] [Nonempty ιI] [Finite ιI] [Nonempty ιM] [Finite ιM] in
/-- Every output of `pdmcOp` has finite composite objective value (`≠ ⊤`). -/
theorem apply_ne_top_of_mem_pdmcOp (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ)
    {lam : ℝ≥0} (hlam_pos : 0 < lam) {w wPlus : E}
    (hwPlus : wPlus ∈ pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam w) :
    minConvexObj fᵢ gⱼ hₘ wPlus ≠ ⊤ :=
  apply_ne_top_of_mem_pdmcOp_of_isProper h.isMinRhoConvex.isProper hlam_pos hwPlus

/-- When $g = \inf_j g_j$ is continuous on its effective domain, `minConvexObj fᵢ gⱼ hₘ` is a
`SetValuedMap.IsLyapunovFun` for `pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam` whenever `0 < lam` and
`lam < min (rhoStepThreshold ρ) L⁻¹`. -/
theorem isLyapunovFun_minConvexObj_of_continuousOn
    (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) {lam : ℝ≥0} (hlam_pos : 0 < lam)
    (hlam_lt : ((lam : ℝ) : EReal) < min (rhoStepThreshold ρ) (((pdmcLipMax Lᵢ)⁻¹ : ℝ) : EReal))
    (hg_cont : ContinuousOn (fun w ↦ (⨅ j, gⱼ j w).toReal) {w | (⨅ j, gⱼ j w) ≠ ⊤}) :
    SetValuedMap.IsLyapunovFun (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam) (minConvexObj fᵢ gⱼ hₘ) := by
  have hlam_L : (lam : ℝ) < (pdmcLipMax Lᵢ)⁻¹ := EReal.coe_lt_coe_iff.1 (lt_min_iff.1 hlam_lt).2
  have hL_pos := pdmcLipMax_pos h.lip_pos
  have hcoeff_pos : 0 < (1 - (lam : ℝ) * pdmcLipMax Lᵢ) / (2 * (lam : ℝ)) :=
    div_pos (sub_pos.2 (by simpa [inv_mul_cancel₀ hL_pos.ne'] using
      mul_lt_mul_of_pos_right hlam_L hL_pos)) (mul_pos two_pos (NNReal.coe_pos.2 hlam_pos))
  have hV_cont : ContinuousOn (fun w ↦ (minConvexObj fᵢ gⱼ hₘ w).toReal)
      {w | minConvexObj fᵢ gⱼ hₘ w ≠ ⊤} := by
    rw [show {w | minConvexObj fᵢ gⱼ hₘ w ≠ ⊤} = {w | (⨅ j, gⱼ j w) ≠ ⊤} by
      ext w; simp [minConvexObj_eq_top_iff]]
    exact ((h.continuous_f_sub_h.continuousOn).add hg_cont).congr fun w hw ↦ by
      rw [minConvexObj_def, EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
        hw (h.isMinRhoConvex.isProper.ne_bot w), EReal.toReal_coe]; rfl
  refine SetValuedMap.IsLyapunovFun.of_isUnionUsc_of_strict_descent
    (pdmcOp_isUnionUsc h hlam_pos (lt_min_iff.1 hlam_lt).1) h.minConvexObj_ne_bot hV_cont
    h.bddBelow_minConvexObj (fun w wPlus hwPlus ↦ (le_add_of_nonneg_right (EReal.coe_nonneg.2
      (mul_nonneg hcoeff_pos.le (sq_nonneg _)))).trans
        (minConvexObj_step_descent h hlam_pos hwPlus))
    (fun w hw wPlus hwPlus ↦ ?_)
  by_cases hw_top : minConvexObj fᵢ gⱼ hₘ w = ⊤
  · exact hw_top ▸ lt_top_iff_ne_top.2 (apply_ne_top_of_mem_pdmcOp h hlam_pos hwPlus)
  · have hpos : 0 < (1 - (lam : ℝ) * pdmcLipMax Lᵢ) / (2 * (lam : ℝ)) * ‖wPlus - w‖ ^ 2 :=
      mul_pos hcoeff_pos (sq_pos_of_pos (norm_pos_iff.2
        (sub_ne_zero.2 fun heq ↦ hw (mem_fixedPoints_iff.mpr (heq ▸ hwPlus)))))
    have hdesc := minConvexObj_step_descent h hlam_pos hwPlus
    have hV_bot := h.minConvexObj_ne_bot wPlus
    have hV_top := apply_ne_top_of_mem_pdmcOp h hlam_pos hwPlus
    rw [← EReal.coe_toReal hV_top hV_bot, ← EReal.coe_toReal hw_top (h.minConvexObj_ne_bot w),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hdesc
    rw [← EReal.coe_toReal hV_top hV_bot, ← EReal.coe_toReal hw_top (h.minConvexObj_ne_bot w),
      EReal.coe_lt_coe_iff]
    linarith

omit [FiniteDimensional ℝ E] in
/-- Abstract sufficient-decrease convergence lemma for union usc operators with respect to
`minConvexObj` under `IsMinConvexBaseAssump` with proper lower semicontinuous $g = \inf_j g_j$. -/
theorem bounded_and_cluster_of_descent_of_isUnionUsc_of_base
    (h : IsMinConvexBaseAssump fᵢ gradfᵢ Lᵢ gⱼ hₘ gradhₘ)
    (hg_prop : TauCeti.IsProper (fun w ↦ ⨅ j, gⱼ j w))
    (hg_lsc : LowerSemicontinuous (fun w ↦ ⨅ j, gⱼ j w)) {T : E → Set E}
    (hT : SetValuedMap.IsUnionUsc T) {c : ℝ} (hc : 0 < c)
    (hfin : ∀ w wPlus, wPlus ∈ T w → minConvexObj fᵢ gⱼ hₘ wPlus ≠ ⊤)
    (hdesc : ∀ w wPlus, wPlus ∈ T w → minConvexObj fᵢ gⱼ hₘ wPlus +
      ((c * ‖wPlus - w‖ ^ 2 : ℝ) : EReal) ≤ minConvexObj fᵢ gⱼ hₘ w)
    {w : ℕ → E} (hw : SetValuedMap.IsFixedPtSeq T w) :
    Bornology.IsBounded (Set.range w) ∧
      Tendsto (fun k ↦ ‖w (k + 1) - w k‖) atTop (𝓝 0) ∧
      ∀ wStar, MapClusterPt wStar atTop w → wStar ∈ SetValuedMap.fixedPoints T := by
  have hw_step := isFixedPtSeq_iff.mp hw
  set V := minConvexObj fᵢ gⱼ hₘ
  have hanti : ∀ k, V (w (k + 1)) ≤ V (w k) := fun k ↦
    (le_add_of_nonneg_right (EReal.coe_nonneg.2 (mul_nonneg hc.le (sq_nonneg _)))).trans
      (hdesc (w k) (w (k + 1)) (hw_step k))
  have hw1_top : V (w 1) ≠ ⊤ := hfin (w 0) (w 1) (hw_step 0)
  have hle1 : ∀ k ≥ 1, V (w k) ≤ V (w 1) := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact (hanti m).trans ih
  have hne_top : ∀ k ≥ 1, V (w k) ≠ ⊤ := fun k hk htop ↦ hw1_top (top_le_iff.1 (htop ▸ hle1 k hk))
  have hbdd : Bornology.IsBounded (Set.range w) := by
    let M : ℝ := (V (w 1)).toReal
    have hM_eq : (M : EReal) = V (w 1) :=
      EReal.coe_toReal hw1_top (minConvexObj_ne_bot_of_isProper fᵢ gⱼ hₘ hg_prop (w 1))
    obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.1
      ((EReal.tendsto_nhds_top_iff_real.1 h.tendsto_minConvexObj_cocompact_top) M)
    refine (hK_comp.isBounded.insert (w 0)).subset fun x ⟨k, hk⟩ ↦ hk ▸ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · exact Set.mem_insert (w 0) K
    · exact Set.mem_insert_of_mem _ <| Classical.byContradiction fun hxK ↦
        not_lt_of_ge (hle1 k (Nat.one_le_iff_ne_zero.2 hk0)) (hM_eq ▸ hK_sub hxK)
  let v : ℕ → ℝ := fun k ↦ (V (w (k + 1))).toReal
  have hv_anti : Antitone v := antitone_nat_of_succ_le fun k ↦
    EReal.toReal_le_toReal (hanti (k + 1)) (minConvexObj_ne_bot_of_isProper fᵢ gⱼ hₘ hg_prop _)
      (hne_top (k + 1) (by omega))
  obtain ⟨c₀, hc₀⟩ := h.bddBelow_minConvexObj hg_prop hg_lsc
  have hv_bdd : BddBelow (Set.range v) := ⟨c₀, by
    rintro _ ⟨k, rfl⟩; have hck : (c₀ : EReal) ≤ V (w (k + 1)) := hc₀ (w (k + 1))
    rwa [← EReal.coe_toReal (hne_top (k + 1) (by omega))
      (minConvexObj_ne_bot_of_isProper fᵢ gⱼ hₘ hg_prop _), EReal.coe_le_coe_iff] at hck⟩
  have hv_lim := tendsto_atTop_ciInf hv_anti hv_bdd
  have hsq_lim : Tendsto (fun k ↦ ‖w (k + 2) - w (k + 1)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun k ↦ ?_) (by
        simpa only [Function.comp_def, sub_self, zero_div] using
          (hv_lim.sub (hv_lim.comp (tendsto_add_atTop_nat 1))).div_const c)
    have h2 := EReal.toReal_le_toReal (hdesc (w (k + 1)) (w (k + 2)) (hw_step (k + 1)))
      (EReal.add_ne_bot_iff.2
        ⟨minConvexObj_ne_bot_of_isProper fᵢ gⱼ hₘ hg_prop _, EReal.coe_ne_bot _⟩)
      (hne_top (k + 1) (by omega))
    rw [EReal.toReal_add (hne_top (k + 2) (by omega))
      (minConvexObj_ne_bot_of_isProper fᵢ gⱼ hₘ hg_prop _)
      (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe] at h2
    exact (le_div_iff₀' hc).2 (by linarith)
  have hnorm_lim : Tendsto (fun k ↦ ‖w (k + 1) - w k‖) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).1 <| by
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  refine ⟨hbdd, hnorm_lim, fun wStar hwStar ↦ ?_⟩
  obtain ⟨φ, hφ_mono, hwφ⟩ := hwStar.tendsto_subseq
  have hstep_lim : Tendsto (fun r ↦ w (φ r + 1)) atTop (𝓝 wStar) := by
    have hdiff0 := tendsto_zero_iff_norm_tendsto_zero.2 (hnorm_lim.comp hφ_mono.tendsto_atTop)
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using hdiff0.add hwφ
  exact mem_fixedPoints_iff.mpr <| (SetValuedMap.IsUscWithin.bounded_and_tendsto_mem
    ((hT.isUscAt wStar).isUscWithin (Set.mem_univ wStar)) (hT.isCompact_apply wStar)
    (fun _ ↦ Set.mem_univ _) hwφ (fun r ↦ hw_step (φ r))).2 wStar hstep_lim.mapClusterPt

omit [FiniteDimensional ℝ E] in
/-- Abstract sufficient-decrease convergence lemma for union usc operators with respect to
`minConvexObj` (valid without requiring `minConvexObj` to be continuous on its effective domain). -/
theorem bounded_and_cluster_of_descent_of_isUnionUsc
    (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) {T : E → Set E}
    (hT : SetValuedMap.IsUnionUsc T) {c : ℝ} (hc : 0 < c)
    (hfin : ∀ w wPlus, wPlus ∈ T w → minConvexObj fᵢ gⱼ hₘ wPlus ≠ ⊤)
    (hdesc : ∀ w wPlus, wPlus ∈ T w → minConvexObj fᵢ gⱼ hₘ wPlus +
      ((c * ‖wPlus - w‖ ^ 2 : ℝ) : EReal) ≤ minConvexObj fᵢ gⱼ hₘ w)
    {w : ℕ → E} (hw : SetValuedMap.IsFixedPtSeq T w) :
    Bornology.IsBounded (Set.range w) ∧
      Tendsto (fun k ↦ ‖w (k + 1) - w k‖) atTop (𝓝 0) ∧
      ∀ wStar, MapClusterPt wStar atTop w → wStar ∈ SetValuedMap.fixedPoints T :=
  bounded_and_cluster_of_descent_of_isUnionUsc_of_base h.toBaseAssump
    h.isMinRhoConvex.isProper h.isMinRhoConvex.lowerSemicontinuous hT hc hfin hdesc hw

/-- **Global subsequential convergence of PDMC**: under
`IsMinConvexAssump`, for `0 < lam` and `lam < min (rhoStepThreshold ρ) L⁻¹`, any
`IsFixedPtSeq (pdmcOp ... lam) w` is bounded and every cluster point belongs to
`fixedPoints (pdmcOp ... lam)`. -/
theorem bounded_and_cluster_mem_fixedPoints_of_pdmcOp
    (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ) {lam : ℝ≥0} (hlam_pos : 0 < lam)
    (hlam_lt : ((lam : ℝ) : EReal) < min (rhoStepThreshold ρ) (((pdmcLipMax Lᵢ)⁻¹ : ℝ) : EReal))
    {w : ℕ → E} (hw : SetValuedMap.IsFixedPtSeq (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam) w) :
    Bornology.IsBounded (Set.range w) ∧
      ∀ wStar, MapClusterPt wStar atTop w →
        wStar ∈ SetValuedMap.fixedPoints (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam) := by
  have hlam_L : (lam : ℝ) < (pdmcLipMax Lᵢ)⁻¹ := EReal.coe_lt_coe_iff.1 (lt_min_iff.1 hlam_lt).2
  have hL_pos := pdmcLipMax_pos h.lip_pos
  have hcoeff_pos : 0 < (1 - (lam : ℝ) * pdmcLipMax Lᵢ) / (2 * (lam : ℝ)) :=
    div_pos (sub_pos.2 (by simpa [inv_mul_cancel₀ hL_pos.ne'] using
      mul_lt_mul_of_pos_right hlam_L hL_pos)) (mul_pos two_pos (NNReal.coe_pos.2 hlam_pos))
  have hres := bounded_and_cluster_of_descent_of_isUnionUsc h
    (pdmcOp_isUnionUsc h hlam_pos (lt_min_iff.1 hlam_lt).1) hcoeff_pos
    (fun _ _ hwPlus ↦ apply_ne_top_of_mem_pdmcOp h hlam_pos hwPlus)
    (fun _ _ hwPlus ↦ minConvexObj_step_descent h hlam_pos hwPlus) hw
  exact ⟨hres.1, hres.2.2⟩

omit [Nonempty ιJ] [Finite ιJ] in
/-- Union upper semicontinuous decomposition of `pdmcOp` over nonempty intersections
`activeMinLocus fᵢ i ∩ activeMaxLocus hₘ m` under `IsMinConvexBaseAssump` when $g = \inf_j g_j$
is proper, lower semicontinuous, and has convex real epigraph with `0 < lam`. -/
theorem pdmcOp_isUnionUscDecomp_of_base_convex
    (h : IsMinConvexBaseAssump fᵢ gradfᵢ Lᵢ gⱼ hₘ gradhₘ)
    (hg_prop : TauCeti.IsProper (fun w ↦ ⨅ j, gⱼ j w))
    (hg_lsc : LowerSemicontinuous (fun w ↦ ⨅ j, gⱼ j w))
    (hconv : Convex ℝ {p : E × ℝ | (⨅ j, gⱼ j p.1) ≤ (p.2 : EReal)})
    {lam : ℝ≥0} (hlam_pos : 0 < lam) :
    SetValuedMap.IsUnionUscDecomp (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam)
      (fun k : {k : ιI × ιM // (activeMinLocus fᵢ k.1 ∩ activeMaxLocus hₘ k.2).Nonempty} ↦
        activeMinLocus fᵢ k.1.1 ∩ activeMaxLocus hₘ k.1.2)
      (fun k w ↦ Set.singleton (TauCeti.proximalMap (fun x ↦ ⨅ j, gⱼ j x) lam
        (w - (lam : ℝ) • gradfᵢ k.1.1 w + (lam : ℝ) • gradhₘ k.1.2 w))) := by
  set g : E → EReal := fun x ↦ ⨅ j, gⱼ j x
  have hprox_cont := (TauCeti.lipschitzWith_proximalMap hg_prop hconv hg_lsc hlam_pos).continuous
  rw [isUnionUscDecomp_iff]
  refine ⟨inferInstance, fun k ↦ ⟨(h.isClosed_activeMinSet k.1.1).inter
    (h.isClosed_activeMaxSet k.1.2), k.2⟩, ?_, fun k w hw ↦ ?_, fun w ↦ ?_⟩
  · ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Subtype.exists]
    obtain ⟨i, hi⟩ := exists_mem_activeMinLocus fᵢ w
    obtain ⟨m, hm⟩ := exists_mem_activeMaxLocus hₘ w
    exact ⟨(i, m), ⟨w, hi, hm⟩, hi, hm⟩
  · have hstep_cont : Continuous
        (fun x ↦ x - (lam : ℝ) • gradfᵢ k.1.1 x + (lam : ℝ) • gradhₘ k.1.2 x) :=
      (continuous_id.sub (continuous_const.smul (h.hasLipschitzGrad k.1.1).continuous_grad)).add
        (continuous_const.smul (h.continuous_grad_h k.1.2))
    let fcomp : E → E := fun x ↦ TauCeti.proximalMap g lam
      (x - (lam : ℝ) • gradfᵢ k.1.1 x + (lam : ℝ) • gradhₘ k.1.2 x)
    change SetValuedMap.IsUscWithin (fun x ↦ {fcomp x}) _ w ∧ IsCompact ({fcomp w} : Set E)
    exact ⟨SetValuedMap.isUscWithin_singleton_iff.2
      ⟨hw, (hprox_cont.comp hstep_cont).continuousWithinAt⟩, isCompact_singleton⟩
  · ext wPlus
    simp only [Set.mem_iUnion, SetValuedMap.mem_activeIndices_iff, Set.mem_inter_iff,
      exists_prop, Subtype.exists, Prod.exists]
    rw [mem_pdmcOp_iff_exists_index]
    constructor
    · rintro ⟨i, m, hi, hm, hwPlus⟩
      rw [TauCeti.moreauYosidaResolvent_eq_singleton_proximalMap hg_prop hconv hg_lsc hlam_pos,
        Set.mem_singleton_iff] at hwPlus
      exact ⟨i, m, ⟨w, hi, hm⟩, ⟨hi, hm⟩, hwPlus⟩
    · rintro ⟨i, m, _, ⟨hi, hm⟩, hmem⟩
      rw [show Set.singleton (TauCeti.proximalMap g lam
          (w - (lam : ℝ) • gradfᵢ i w + (lam : ℝ) • gradhₘ m w)) =
        {TauCeti.proximalMap g lam (w - (lam : ℝ) • gradfᵢ i w + (lam : ℝ) • gradhₘ m w)} from rfl,
        Set.mem_singleton_iff] at hmem
      exact ⟨i, m, hi, hm, hmem ▸
        TauCeti.proximalMap_mem_moreauYosidaResolvent hg_prop hconv hg_lsc hlam_pos _⟩

/-- Union upper semicontinuous decomposition of `pdmcOp` over nonempty intersections
`activeMinLocus fᵢ i ∩ activeMaxLocus hₘ m` when $g = \inf_j g_j$ has convex real epigraph and
`0 < lam`. -/
theorem pdmcOp_isUnionUscDecomp_of_convex (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ)
    (hconv : Convex ℝ {p : E × ℝ | (⨅ j, gⱼ j p.1) ≤ (p.2 : EReal)})
    {lam : ℝ≥0} (hlam_pos : 0 < lam) :
    SetValuedMap.IsUnionUscDecomp (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam)
      (fun k : {k : ιI × ιM // (activeMinLocus fᵢ k.1 ∩ activeMaxLocus hₘ k.2).Nonempty} ↦
        activeMinLocus fᵢ k.1.1 ∩ activeMaxLocus hₘ k.1.2)
      (fun k w ↦ Set.singleton (TauCeti.proximalMap (fun x ↦ ⨅ j, gⱼ j x) lam
        (w - (lam : ℝ) • gradfᵢ k.1.1 w + (lam : ℝ) • gradhₘ k.1.2 w))) :=
  pdmcOp_isUnionUscDecomp_of_base_convex h.toBaseAssump h.isMinRhoConvex.isProper
    h.isMinRhoConvex.lowerSemicontinuous hconv hlam_pos

omit [FiniteDimensional ℝ E] [Nonempty ιJ] [Finite ιJ] [Nonempty ιM] in
/-- Strong one-step Lyapunov descent for `pdmcOp` under `IsMinConvexBaseAssump` when
$g = \inf_j g_j$ is proper with convex real epigraph, `0 < lam`, and `lam ≤ L⁻¹`:
`V(w^+) + (2 * lam)⁻¹ * ‖w^+ - w‖^2 ≤ V(w)`. -/
theorem minConvexObj_step_descent_of_base_convex
    (h : IsMinConvexBaseAssump fᵢ gradfᵢ Lᵢ gⱼ hₘ gradhₘ)
    (hg_prop : TauCeti.IsProper (fun w ↦ ⨅ j, gⱼ j w))
    (hconv : Convex ℝ {p : E × ℝ | (⨅ j, gⱼ j p.1) ≤ (p.2 : EReal)})
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_le : (lam : ℝ) ≤ (pdmcLipMax Lᵢ)⁻¹)
    {w wPlus : E} (hwPlus : wPlus ∈ pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam w) :
    minConvexObj fᵢ gⱼ hₘ wPlus +
        (((2 * (lam : ℝ))⁻¹ * ‖wPlus - w‖ ^ 2 : ℝ) : EReal) ≤
      minConvexObj fᵢ gⱼ hₘ w := by
  have hL_pos := pdmcLipMax_pos h.lip_pos
  obtain ⟨i, m, hi, hm, hres⟩ := mem_pdmcOp_iff_exists_index.1 hwPlus
  have hprox := TauCeti.apply_add_add_le_apply_add_of_mem_moreauYosidaResolvent
    hg_prop hconv hlam_pos hres w
  have haux := minConvexObj_step_descent_aux h hg_prop.ne_bot hlam_pos hi hm
    (extra := ‖wPlus - w‖ ^ 2 / (2 * (lam : ℝ))) (by simpa [dist_eq_norm, norm_sub_rev] using hprox)
  have hmul : (lam : ℝ) * pdmcLipMax Lᵢ ≤ 1 := by
    simpa [inv_mul_cancel₀ hL_pos.ne'] using mul_le_mul_of_nonneg_right hlam_le hL_pos.le
  have hcoeff : 0 ≤ (1 - (lam : ℝ) * pdmcLipMax Lᵢ) / (2 * (lam : ℝ)) :=
    div_nonneg (sub_nonneg.2 hmul) (mul_nonneg two_pos.le lam.coe_nonneg)
  have hle : (((2 * (lam : ℝ))⁻¹ * ‖wPlus - w‖ ^ 2 : ℝ) : EReal) ≤
      (((1 - (lam : ℝ) * pdmcLipMax Lᵢ) / (2 * (lam : ℝ)) * ‖wPlus - w‖ ^ 2 +
        ‖wPlus - w‖ ^ 2 / (2 * (lam : ℝ)) : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.2 (by
      nlinarith [mul_nonneg hcoeff (sq_nonneg ‖wPlus - w‖),
        show ‖wPlus - w‖ ^ 2 / (2 * (lam : ℝ)) = (2 * (lam : ℝ))⁻¹ * ‖wPlus - w‖ ^ 2 by ring])
  exact (add_le_add_right hle (minConvexObj fᵢ gⱼ hₘ wPlus)).trans haux

omit [FiniteDimensional ℝ E] [Nonempty ιM] in
/-- Strong one-step Lyapunov descent for `pdmcOp` when $g = \inf_j g_j$ has convex real epigraph,
`0 < lam`, and `lam ≤ L⁻¹`: `V(w^+) + (2 * lam)⁻¹ * ‖w^+ - w‖^2 ≤ V(w)`. -/
theorem minConvexObj_step_descent_of_convex (h : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ hₘ gradhₘ)
    (hconv : Convex ℝ {p : E × ℝ | (⨅ j, gⱼ j p.1) ≤ (p.2 : EReal)})
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_le : (lam : ℝ) ≤ (pdmcLipMax Lᵢ)⁻¹)
    {w wPlus : E} (hwPlus : wPlus ∈ pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam w) :
    minConvexObj fᵢ gⱼ hₘ wPlus +
        (((2 * (lam : ℝ))⁻¹ * ‖wPlus - w‖ ^ 2 : ℝ) : EReal) ≤
      minConvexObj fᵢ gⱼ hₘ w :=
  minConvexObj_step_descent_of_base_convex h.toBaseAssump h.isMinRhoConvex.isProper hconv hlam_pos
    hlam_le hwPlus

/-- **Convex-$g$ PDMC convergence up to full step size**: under
`IsMinConvexBaseAssump` (Assumption 5.2(a), (b), (d), and (e)) together with properness, lower
semicontinuity, and convexity of $g = \inf_j g_j$, any fixed-point iteration sequence of `pdmcOp`
with `0 < lam` and `lam ≤ L⁻¹` (in particular `lam = L⁻¹`) is bounded and every cluster point
belongs to `fixedPoints (pdmcOp ... lam)`. -/
theorem bounded_and_cluster_mem_fixedPoints_of_pdmcOp_of_convex
    (h : IsMinConvexBaseAssump fᵢ gradfᵢ Lᵢ gⱼ hₘ gradhₘ)
    (hg_prop : TauCeti.IsProper (fun w ↦ ⨅ j, gⱼ j w))
    (hg_lsc : LowerSemicontinuous (fun w ↦ ⨅ j, gⱼ j w))
    (hconv : Convex ℝ {p : E × ℝ | (⨅ j, gⱼ j p.1) ≤ (p.2 : EReal)})
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_le : (lam : ℝ) ≤ (pdmcLipMax Lᵢ)⁻¹)
    {w : ℕ → E} (hw : SetValuedMap.IsFixedPtSeq (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam) w) :
    Bornology.IsBounded (Set.range w) ∧
      ∀ wStar, MapClusterPt wStar atTop w →
        wStar ∈ SetValuedMap.fixedPoints (pdmcOp fᵢ gradfᵢ gⱼ hₘ gradhₘ lam) := by
  have hres := bounded_and_cluster_of_descent_of_isUnionUsc_of_base h hg_prop hg_lsc
    (pdmcOp_isUnionUscDecomp_of_base_convex h hg_prop hg_lsc hconv hlam_pos).isUnionUsc
    (inv_pos.2 (by positivity))
    (fun _ _ hwPlus ↦ apply_ne_top_of_mem_pdmcOp_of_isProper hg_prop hlam_pos hwPlus)
    (fun _ _ hwPlus ↦
      minConvexObj_step_descent_of_base_convex h hg_prop hconv hlam_pos hlam_le hwPlus) hw
  exact ⟨hres.1, hres.2.2⟩

end FiniteDimDecomp

end UnionUscAndDescent

end Papers.arxiv_2202_10052

end
