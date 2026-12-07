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

public import Papers.arxiv_2202_10052.PdmcDefs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Proximal Difference-of-Min-Convex Optimization: Structural Witnesses and Counterexamples

Formalizes the sharpness and counterexample witnesses accompanying Section 5 and Section 5.1
(Remark (b), Remark , and
Corollary ) of Jan Harold Alcantara and Ching-pei Lee, *Global
convergence and acceleration of projection methods for feasibility problems involving union convex
sets* (`arXiv:2202.10052v4`, `pm-lcp.tex`, lines 2282–2613), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_10052.not_isClosed_activeMinSet_g_witness`
- `Papers.arxiv_2202_10052.exists_pdmcOp_eq_obj_at_inv_lip`
- `Papers.arxiv_2202_10052.corPdmcGConvexWitness_log`
- `Papers.arxiv_2202_10052.exists_counterexample_cor_pdmc_g_convex_without_isProper`
- `Papers.arxiv_2202_10052.exists_counterexample_cor_pdmc_g_convex_without_lsc`

## Source correspondence

- (b): `not_isClosed_activeMinSet_g_witness`.
- : `exists_pdmcOp_eq_obj_at_inv_lip`.
- : `corPdmcGConvexWitness_log`,
  `exists_counterexample_cor_pdmc_g_convex_without_isProper`,
  `exists_counterexample_cor_pdmc_g_convex_without_lsc`.

## Source notes

In Remark (b) (`arXiv:2202.10052v4`, `pm-lcp.tex` lines
2282–2294), the active piece set $D_j(g) = \{w \in \mathrm{dom}(g) \mid g(w) = g_j(w)\}$ need not
be closed when pieces $g_{j_1}, g_{j_2}$ have distinct closed domains (witnessed on `ℝ` by
`not_isClosed_activeMinSet_g_witness`).

Corollary  (`pm-lcp.tex`, lines 2607–2613) assumes Assumption 5.2(a),
(b), (d), and (e) (`IsMinConvexBaseAssump`) together with convexity of $g = \inf_j g_j$,
omitting Assumption 5.2(c); its proof additionally relies on properness (`TauCeti.IsProper`) and
lower semicontinuity (`LowerSemicontinuous`) of $g$ (witnessed as indispensable by
`exists_counterexample_cor_pdmc_g_convex_without_isProper` and
`exists_counterexample_cor_pdmc_g_convex_without_lsc`, while `corPdmcGConvexWitness_log`
witnesses strict generality beyond `IsMinConvexAssump`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_10052

open Filter Set Topology Optimization SetValuedMap
open scoped ENNReal NNReal RealInnerProductSpace

section StructuralWitnesses

/-- Counterexample witnessing that $D_j(g) = \{w \in \mathrm{dom}(g) \mid g(w) = g_j(w)\}$ need
not be closed under Assumption 5.2(c) alone: with $g_0 \equiv 1$ and $g_1 = \delta_{[0, \infty)}$,
$D_0(g) = (-\infty, 0)$ is not closed in $\mathbb{R}$. -/
theorem not_isClosed_activeMinSet_g_witness :
    let gⱼ : Fin 2 → ℝ → EReal :=
      fun j w ↦ if j.1 = 0 then (1 : EReal) else VariationalAnalysis.charIndicator (Set.Ici 0) w
    (∀ j, IsClosed {w | gⱼ j w ≠ ⊤} ∧ IsRhoConvex 0 (gⱼ j) ∧
      ContinuousOn (fun w ↦ (gⱼ j w).toReal) {w | gⱼ j w ≠ ⊤}) ∧
    ¬ IsClosed {w : ℝ | (⨅ j, gⱼ j w) ≠ ⊤ ∧ (⨅ j, gⱼ j w) = gⱼ 0 w} := by
  dsimp only
  let gⱼ : Fin 2 → ℝ → EReal :=
    fun j w ↦ if j.1 = 0 then (1 : EReal) else VariationalAnalysis.charIndicator (Set.Ici 0) w
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j
    · refine ⟨by convert isClosed_univ using 1; ext w; simp [← EReal.coe_one],
        isRhoConvex_zero_iff_convex_epigraph.2 ⟨TauCeti.isProper_coe _, fun p hp q hq a b _ _ _ ↦ by
          simp only [↓reduceIte, Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd,
            smul_eq_mul, ← EReal.coe_one, EReal.coe_le_coe_iff] at hp hq ⊢; nlinarith⟩,
        continuousOn_const⟩
    · refine ⟨by simpa only [one_ne_zero, ↓reduceIte,
          VariationalAnalysis.setOf_charIndicator_ne_top] using isClosed_Ici,
        isRhoConvex_charIndicator ⟨0, le_rfl⟩ (convex_Ici (0 : ℝ)), ?_⟩
      simp only [one_ne_zero, ↓reduceIte, VariationalAnalysis.setOf_charIndicator_ne_top]
      exact continuousOn_const.congr fun w hw ↦ by
        rw [VariationalAnalysis.charIndicator_of_mem hw, EReal.toReal_zero]
  · have hset : {w : ℝ | (⨅ j, gⱼ j w) ≠ ⊤ ∧ (⨅ j, gⱼ j w) = gⱼ 0 w} = Set.Iio 0 := by
      ext w
      have hmin : (⨅ j, gⱼ j w) = min (1 : EReal)
          (VariationalAnalysis.charIndicator (Set.Ici 0) w) :=
        le_antisymm (le_min (iInf_le _ 0) (iInf_le _ 1)) (le_iInf fun j ↦ by
          fin_cases j <;> simp [gⱼ])
      simp only [Set.mem_ofPred_eq, hmin, Set.mem_Iio, gⱼ, Fin.val_zero, ↓reduceIte]
      by_cases hw : (0 : ℝ) ≤ w
      · have hw' : w ∈ Set.Ici (0 : ℝ) := hw
        rw [VariationalAnalysis.charIndicator_of_mem hw']; simp [not_lt_of_ge hw]
      · have hw' : w ∉ Set.Ici (0 : ℝ) := hw
        rw [VariationalAnalysis.charIndicator_of_notMem hw']
        simp [← EReal.coe_one, lt_of_not_ge hw]
    rw [hset]; intro hcl
    have h0 : (0 : ℝ) ∈ Set.Iio (0 : ℝ) :=
      hcl.mem_of_tendsto (f := fun n : ℕ ↦ -1 / ((n : ℝ) + 1))
        (by convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg using 1
            · ext n; simp [div_eq_mul_inv]
            · simp)
        (Eventually.of_forall fun n ↦ div_neg_of_neg_of_pos (by norm_num) (by positivity))
    exact lt_irrefl (0 : ℝ) h0

private lemma hasLipschitzGrad_half_sq_real :
    TauCeti.HasLipschitzGrad 1 (fun w : ℝ ↦ (1 / 2) * w ^ 2) (fun w ↦ w) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp⟩
  have hd := ((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul (1 / 2 : ℝ)
  have hd' : HasDerivAt (fun w : ℝ ↦ (1 / 2) * w ^ 2) x x := by
    convert hd using 1 <;> [ext z; skip] <;> simp <;> ring
  exact hd'.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    simp [innerSL_apply_apply])

private lemma hasLipschitzGrad_quarter_sq_real :
    TauCeti.HasLipschitzGrad 1 (fun w : ℝ ↦ (1 / 4) * w ^ 2) (fun w ↦ w / 2) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd := ((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul (1 / 4 : ℝ)
    have hd' : HasDerivAt (fun w : ℝ ↦ (1 / 4) * w ^ 2) (x / 2) x := by
      convert hd using 1 <;> [ext z; skip] <;> simp <;> ring
    exact hd'.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp [innerSL_apply_apply])
  · rw [one_mul, ← sub_div, norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [norm_nonneg (x - y)]

private lemma zero_h_assump_real :
    ∀ m : Fin 1, ConvexOn ℝ Set.univ ((0 : Fin 1 → ℝ → ℝ) m) ∧
      (∀ w, HasFDerivAt ((0 : Fin 1 → ℝ → ℝ) m) (innerSL ℝ ((0 : Fin 1 → ℝ → ℝ) m w)) w) ∧
      Continuous ((0 : Fin 1 → ℝ → ℝ) m) := fun _ ↦
  ⟨convexOn_const 0 convex_univ, fun w ↦ by
    change HasFDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (innerSL ℝ 0) w
    simpa using hasFDerivAt_const (0 : ℝ) w, continuous_const⟩

/-- Boundary sharpness at $\lambda = 1 / L$: for nonconvex
min-convex $g = \delta_{\{-1, 1\}}$, $f(w) = \frac{1}{2} w^2$ ($L = 1$), $h = 0$, and $\lambda = 1$,
$-1 \in T_{\mathrm{PDMC}}^1(1)$ satisfies $V(-1) = V(1)$ with $-1 \neq 1$, and alternating between
$1$ and $-1$ fails to converge. -/
theorem exists_pdmcOp_eq_obj_at_inv_lip :
    let fᵢ : Fin 1 → ℝ → ℝ := fun _ w ↦ (1 / 2) * w ^ 2
    let gradfᵢ : Fin 1 → ℝ → ℝ := fun _ w ↦ w
    let Lᵢ : Fin 1 → ℝ := fun _ ↦ 1
    let R : Fin 2 → Set ℝ := fun j ↦ if j.1 = 0 then {-1} else {1}
    let gⱼ : Fin 2 → ℝ → EReal := fun j ↦ VariationalAnalysis.charIndicator (R j)
    IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ 0 (0 : Fin 1 → ℝ → ℝ) (0 : Fin 1 → ℝ → ℝ) ∧
      ((1 : ℝ≥0) : ℝ) = (pdmcLipMax Lᵢ)⁻¹ ∧
      (-1 : ℝ) ∈ pdmcOp fᵢ gradfᵢ gⱼ (0 : Fin 1 → ℝ → ℝ) (0 : Fin 1 → ℝ → ℝ) 1 1 ∧
      minConvexObj fᵢ gⱼ (0 : Fin 1 → ℝ → ℝ) (-1) = minConvexObj fᵢ gⱼ (0 : Fin 1 → ℝ → ℝ) 1 ∧
      (-1 : ℝ) ≠ 1 := by
  intro fᵢ gradfᵢ Lᵢ R gⱼ
  have hR_closed : ∀ j, IsClosed (R j) := fun j ↦ by
    fin_cases j <;> simp [R]
  have hR_ne : ∀ j, (R j).Nonempty := fun j ↦ by
    fin_cases j <;> simp [R]
  have hR_conv : ∀ j, Convex ℝ (R j) := fun j ↦ by
    fin_cases j <;> simp [R]
  have hassump : IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ 0
      (0 : Fin 1 → ℝ → ℝ) (0 : Fin 1 → ℝ → ℝ) := by
    refine isMinConvexAssump_iff.mpr ⟨fun _ ↦ ⟨zero_lt_one, hasLipschitzGrad_half_sq_real⟩,
      fun j ↦ ?_, zero_h_assump_real, fun _ j _ ↦ ?_⟩
    · rw [show gⱼ j = VariationalAnalysis.charIndicator (R j) from rfl,
        VariationalAnalysis.setOf_charIndicator_ne_top]
      exact ⟨hR_closed j, isRhoConvex_charIndicator (hR_ne j) (hR_conv j),
        continuousOn_const.congr fun w hw ↦ by
          dsimp only; rw [VariationalAnalysis.charIndicator_of_mem hw, EReal.toReal_zero]⟩
    · rw [EReal.tendsto_nhds_top_iff_real]; intro M
      have hmem_cocompact : (Set.Icc (-1 : ℝ) 1)ᶜ ∈ Filter.cocompact ℝ :=
        Filter.mem_cocompact.2 ⟨Set.Icc (-1 : ℝ) 1, isCompact_Icc, Subset.rfl⟩
      refine (Filter.eventually_mem_set.mpr hmem_cocompact).mono fun x hx ↦ ?_
      have hnot : x ∉ R j := by
        fin_cases j
        · intro h; rw [show R _ = {-1} from rfl, Set.mem_singleton_iff] at h
          subst h; exact hx (by norm_num)
        · intro h; rw [show R _ = {1} from rfl, Set.mem_singleton_iff] at h
          subst h; exact hx (by norm_num)
      rw [show gⱼ j x = VariationalAnalysis.charIndicator (R j) x from rfl,
        VariationalAnalysis.charIndicator_of_notMem hnot, EReal.coe_add_top]
      exact EReal.coe_lt_top M
  refine ⟨hassump, by simp [Lᵢ], ?_, ?_, by norm_num⟩
  · have hps : (-1 : ℝ) ∈ psOp fᵢ gradfᵢ R 1 1 := by
      rw [psOp_eq_metricProjSet ⟨-1, Set.mem_iUnion.2 ⟨0, by simp [R]⟩⟩ one_pos 1]
      refine Set.mem_biUnion (x := (1 : ℝ))
        (mem_activeMinGrad_iff.mpr ⟨0, by rw [mem_activeMinLocus_iff]; simp, rfl⟩) ?_
      have hunion : (⋃ j, R j) = ({-1, 1} : Set ℝ) := by
        ext z; simp [R, Fin.exists_fin_two]
      rw [hunion, NNReal.coe_one, one_smul, sub_self, Metric.mem_metricProjSet_iff]
      refine ⟨by simp, fun q hq ↦ ?_⟩
      rcases hq with rfl | rfl <;> norm_num
    simpa only [psOp_def, fbOp_def, gⱼ] using hps
  · have hg_neg : (⨅ j, gⱼ j (-1)) = 0 := by
      dsimp only [gⱼ]
      rw [iInf_charIndicator_eq, VariationalAnalysis.charIndicator_of_mem
        (Set.mem_iUnion.2 ⟨0, by simp [R]⟩)]
    have hg_pos : (⨅ j, gⱼ j 1) = 0 := by
      dsimp only [gⱼ]
      rw [iInf_charIndicator_eq, VariationalAnalysis.charIndicator_of_mem
        (Set.mem_iUnion.2 ⟨1, by simp [R]⟩)]
    rw [minConvexObj_def, minConvexObj_def, hg_neg, hg_pos]
    simp [fᵢ]

/-- Strict generality witness for Corollary : $g(x) = -\log x$ on
$(0, \infty)$ ($+\infty$ otherwise) with $f(x) = \frac{1}{2} x^2$ ($L = 1$) and $h = 0$ satisfies
`IsMinConvexBaseAssump`, `TauCeti.IsProper`, `LowerSemicontinuous`, convex epigraph, and
$\lambda = 1 = L^{-1}$, while its effective domain $(0, \infty)$ is not closed so Assumption 5.2(c)
(`IsMinConvexAssump`) fails for every $\rho \in \mathbb{R}$. -/
theorem corPdmcGConvexWitness_log :
    let fᵢ : Fin 1 → ℝ → ℝ := fun _ x ↦ (1 / 2) * x ^ 2
    let gradfᵢ : Fin 1 → ℝ → ℝ := fun _ x ↦ x
    let Lᵢ : Fin 1 → ℝ := fun _ ↦ 1
    let gⱼ : Fin 1 → ℝ → EReal :=
      fun _ x ↦ if 0 < x then ((-Real.log x : ℝ) : EReal) else ⊤
    IsMinConvexBaseAssump fᵢ gradfᵢ Lᵢ gⱼ (0 : Fin 1 → ℝ → ℝ) (0 : Fin 1 → ℝ → ℝ) ∧
      TauCeti.IsProper (fun x ↦ ⨅ j, gⱼ j x) ∧
      LowerSemicontinuous (fun x ↦ ⨅ j, gⱼ j x) ∧
      Convex ℝ {p : ℝ × ℝ | (⨅ j, gⱼ j p.1) ≤ (p.2 : EReal)} ∧
      ((1 : ℝ≥0) : ℝ) = (pdmcLipMax Lᵢ)⁻¹ ∧
      ¬ IsClosed {w : ℝ | gⱼ 0 w ≠ ⊤} ∧
      ¬ ∃ ρ : ℝ, IsMinConvexAssump fᵢ gradfᵢ Lᵢ gⱼ ρ
        (0 : Fin 1 → ℝ → ℝ) (0 : Fin 1 → ℝ → ℝ) := by
  intro fᵢ gradfᵢ Lᵢ gⱼ
  have hg_eq : ∀ x, (⨅ j, gⱼ j x) = gⱼ 0 x := fun _ ↦ ciInf_const
  have hnot_cl : ¬ IsClosed {w : ℝ | gⱼ 0 w ≠ ⊤} := by
    rw [show {w : ℝ | gⱼ 0 w ≠ ⊤} = Set.Ioi 0 from by
      ext w; by_cases hw : 0 < w <;> simp [gⱼ, hw]]
    intro hcl
    exact lt_irrefl (0 : ℝ) (hcl.mem_of_tendsto (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Eventually.of_forall fun n ↦ Set.mem_Ioi.2 (by positivity)))
  refine ⟨isMinConvexBaseAssump_iff.mpr ⟨fun _ ↦ ⟨zero_lt_one, hasLipschitzGrad_half_sq_real⟩,
      zero_h_assump_real, fun _ _ _ ↦ ?_⟩, ?_, ?_, ?_, by simp [Lᵢ], hnot_cl,
      fun ⟨_, hassump⟩ ↦ hnot_cl (hassump.isClosed_dom 0)⟩
  · rw [EReal.tendsto_nhds_top_iff_real]; intro M
    let R : ℝ := max 4 (M + 1)
    refine (Filter.eventually_mem_set.mpr
      (Filter.mem_cocompact.2 ⟨Set.Icc (-R) R, isCompact_Icc, Subset.rfl⟩)).mono fun w hw ↦ ?_
    rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hw
    dsimp only [fᵢ, gⱼ, Pi.zero_apply]; rw [sub_zero]
    split_ifs with hw_pos
    · have hw_gt : R < w := hw.elim (fun hlt ↦ by exfalso; linarith [le_max_left 4 (M + 1)]) id
      have hlog : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos hw_pos
      have hR_M : M + 1 ≤ R := le_max_right _ _
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; nlinarith [sq_nonneg (w - 2)]
    · rw [EReal.coe_add_top]; exact EReal.coe_lt_top M
  · simp_rw [hg_eq]
    exact TauCeti.isProper_iff.2
      ⟨fun x ↦ by by_cases hx : 0 < x <;> simp [gⱼ, hx], 1, by simp [gⱼ]⟩
  · simp_rw [hg_eq]; rw [lowerSemicontinuous_iff_isOpen_preimage]; intro y
    induction y using EReal.rec with
    | bot =>
      convert isOpen_univ; ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ,
        iff_true, gⱼ]; split_ifs
      · exact EReal.bot_lt_coe _
      · exact bot_lt_top
    | top => convert isOpen_empty; ext x; simp
    | coe r =>
      have hpre : (gⱼ 0) ⁻¹' Set.Ioi (r : EReal) = Set.Iio (Real.exp (-r)) := by
        ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio, gⱼ]
        by_cases hx : 0 < x
        · simp only [hx, ↓reduceIte, EReal.coe_lt_coe_iff, lt_neg, Real.log_lt_iff_lt_exp hx]
        · simp only [hx, ↓reduceIte, EReal.coe_lt_top, true_iff]
          exact (le_of_not_gt hx).trans_lt (Real.exp_pos _)
      rw [hpre]; exact isOpen_Iio
  · simp_rw [hg_eq]; intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, gⱼ] at hp hq ⊢
    by_cases hp_pos : 0 < p.1
    · by_cases hq_pos : 0 < q.1
      · simp only [hp_pos, hq_pos, ↓reduceIte, EReal.coe_le_coe_iff] at hp hq
        have hx_pos : 0 < a * p.1 + b * q.1 := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            rw [hb1, zero_mul, zero_add, one_mul]; exact hq_pos
          · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hp_pos) (mul_nonneg hb hq_pos.le)
        simp only [hx_pos, ↓reduceIte, EReal.coe_le_coe_iff]
        have hconc := strictConcaveOn_log_Ioi.concaveOn.2 hp_pos hq_pos ha hb hab
        simp only [smul_eq_mul] at hconc
        linarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]
      · simp only [hq_pos, ↓reduceIte] at hq; exact absurd hq (not_le_of_gt (EReal.coe_lt_top _))
    · simp only [hp_pos, ↓reduceIte] at hp; exact absurd hp (not_le_of_gt (EReal.coe_lt_top _))

/-- Necessity of properness (`TauCeti.IsProper`) in Corollary :
with $g \equiv \top$, $f(x) = \frac{1}{2} x^2$ ($L = 1$), $h = 0$, and $\lambda = 1$,
`IsMinConvexBaseAssump`, `LowerSemicontinuous`, and epigraph convexity of $g$ hold, and
$w_k = k$ is a fixed-point iteration sequence of `pdmcOp ... 1` that is unbounded. -/
theorem exists_counterexample_cor_pdmc_g_convex_without_isProper :
    let fᵢ : Fin 1 → ℝ → ℝ := fun _ x ↦ (1 / 2) * x ^ 2
    let gradfᵢ : Fin 1 → ℝ → ℝ := fun _ x ↦ x
    let Lᵢ : Fin 1 → ℝ := fun _ ↦ 1
    let gⱼ : Fin 1 → ℝ → EReal := fun _ _ ↦ ⊤
    let w : ℕ → ℝ := fun k ↦ (k : ℝ)
    IsMinConvexBaseAssump fᵢ gradfᵢ Lᵢ gⱼ (0 : Fin 1 → ℝ → ℝ) (0 : Fin 1 → ℝ → ℝ) ∧
      LowerSemicontinuous (fun x ↦ ⨅ j, gⱼ j x) ∧
      Convex ℝ {p : ℝ × ℝ | (⨅ j, gⱼ j p.1) ≤ (p.2 : EReal)} ∧
      ((1 : ℝ≥0) : ℝ) ≤ (pdmcLipMax Lᵢ)⁻¹ ∧
      SetValuedMap.IsFixedPtSeq
        (pdmcOp fᵢ gradfᵢ gⱼ (0 : Fin 1 → ℝ → ℝ) (0 : Fin 1 → ℝ → ℝ) 1) w ∧
      ¬ Bornology.IsBounded (Set.range w) := by
  intro fᵢ gradfᵢ Lᵢ gⱼ w
  have hg_eq : ∀ x, (⨅ j, gⱼ j x) = ⊤ := fun _ ↦ ciInf_const
  refine ⟨isMinConvexBaseAssump_iff.mpr ⟨fun _ ↦ ⟨zero_lt_one, hasLipschitzGrad_half_sq_real⟩,
      zero_h_assump_real, fun _ _ _ ↦ by simp [gⱼ]⟩,
    by simp_rw [hg_eq]; exact lowerSemicontinuous_const, ?_, by simp [Lᵢ], ?_, ?_⟩
  · have hemp : {p : ℝ × ℝ | (⨅ j, gⱼ j p.1) ≤ (p.2 : EReal)} = ∅ := by ext p; simp [gⱼ]
    rw [hemp]; exact convex_empty
  · rw [isFixedPtSeq_iff]; intro k; rw [mem_pdmcOp_iff_exists_index]
    refine ⟨0, 0, by rw [mem_activeMinLocus_iff]; simp, by rw [mem_activeMaxLocus_iff]; simp, ?_⟩
    rw [TauCeti.mem_moreauYosidaResolvent_iff]
    refine ⟨edist_ne_top _ _, fun y _ ↦ ?_⟩
    simp [gⱼ, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
  · intro hbdd
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    obtain ⟨k, hk⟩ := exists_nat_gt R
    have hk_mem := hR ⟨k, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_natCast, w] at hk_mem; linarith

/-- Necessity of lower semicontinuity (`LowerSemicontinuous`) in Corollary
: with $g = \delta_{(0, \infty)}$, $f(x) = \frac{1}{4} x^2$
($L = 1$), $h = 0$, and $\lambda = 1$, `IsMinConvexBaseAssump`, `TauCeti.IsProper`, convex
epigraph, and continuity on $\mathrm{dom}(g)$ all hold, and $w_k = 2^{-k}$ is a fixed-point
iteration sequence converging to $0$, yet $0 \notin \mathrm{Fix}(T_{\mathrm{PDMC}}^1)$. -/
theorem exists_counterexample_cor_pdmc_g_convex_without_lsc :
    let fᵢ : Fin 1 → ℝ → ℝ := fun _ x ↦ (1 / 4) * x ^ 2
    let gradfᵢ : Fin 1 → ℝ → ℝ := fun _ x ↦ x / 2
    let Lᵢ : Fin 1 → ℝ := fun _ ↦ 1
    let gⱼ : Fin 1 → ℝ → EReal := fun _ x ↦ VariationalAnalysis.charIndicator (Set.Ioi 0) x
    let w : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    IsMinConvexBaseAssump fᵢ gradfᵢ Lᵢ gⱼ (0 : Fin 1 → ℝ → ℝ) (0 : Fin 1 → ℝ → ℝ) ∧
      TauCeti.IsProper (fun x ↦ ⨅ j, gⱼ j x) ∧
      Convex ℝ {p : ℝ × ℝ | (⨅ j, gⱼ j p.1) ≤ (p.2 : EReal)} ∧
      ContinuousOn (fun x ↦ (⨅ j, gⱼ j x).toReal) {x | (⨅ j, gⱼ j x) ≠ ⊤} ∧
      ((1 : ℝ≥0) : ℝ) ≤ (pdmcLipMax Lᵢ)⁻¹ ∧
      SetValuedMap.IsFixedPtSeq
        (pdmcOp fᵢ gradfᵢ gⱼ (0 : Fin 1 → ℝ → ℝ) (0 : Fin 1 → ℝ → ℝ) 1) w ∧
      MapClusterPt (0 : ℝ) atTop w ∧
      (0 : ℝ) ∉ SetValuedMap.fixedPoints
        (pdmcOp fᵢ gradfᵢ gⱼ (0 : Fin 1 → ℝ → ℝ) (0 : Fin 1 → ℝ → ℝ) 1) := by
  intro fᵢ gradfᵢ Lᵢ gⱼ w
  have hg_eq : ∀ x, (⨅ j, gⱼ j x) = VariationalAnalysis.charIndicator (Set.Ioi 0) x :=
    fun _ ↦ ciInf_const
  have hne : (Set.Ioi (0 : ℝ)).Nonempty := ⟨1, zero_lt_one⟩
  refine ⟨isMinConvexBaseAssump_iff.mpr ⟨fun _ ↦ ⟨zero_lt_one, hasLipschitzGrad_quarter_sq_real⟩,
      zero_h_assump_real, fun _ _ _ ↦ ?_⟩, ?_, ?_, ?_, by simp [Lᵢ], ?_, ?_, ?_⟩
  · rw [EReal.tendsto_nhds_top_iff_real]; intro M
    let R : ℝ := |M| + 3
    refine (Filter.eventually_mem_set.mpr
      (Filter.mem_cocompact.2 ⟨Set.Icc (-R) R, isCompact_Icc, Subset.rfl⟩)).mono fun x hx ↦ ?_
    rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hx
    dsimp only [fᵢ, gⱼ, Pi.zero_apply]; rw [sub_zero]
    have hsq : R ^ 2 < x ^ 2 := by rcases hx with hlt | hgt <;> nlinarith [abs_nonneg M]
    have hquad : (M : EReal) < (((1 / 4) * x ^ 2 : ℝ) : EReal) := by
      rw [EReal.coe_lt_coe_iff]; nlinarith [sq_nonneg |M|, le_abs_self M, abs_nonneg M]
    exact hquad.trans_le
      (le_add_of_nonneg_right (VariationalAnalysis.charIndicator_nonneg (Set.Ioi 0) x))
  · simp_rw [hg_eq]
    exact TauCeti.isProper_iff.2 ⟨VariationalAnalysis.charIndicator_ne_bot _, 1, by simp⟩
  · simp_rw [hg_eq]; exact VariationalAnalysis.convex_epigraph_charIndicator_iff.2 (convex_Ioi 0)
  · simp_rw [hg_eq, VariationalAnalysis.setOf_charIndicator_ne_top]
    exact continuousOn_const.congr fun x hx ↦ by
      dsimp only; rw [VariationalAnalysis.charIndicator_of_mem hx, EReal.toReal_zero]
  · rw [isFixedPtSeq_iff]; intro k; rw [mem_pdmcOp_iff_exists_index]
    refine ⟨0, 0, by rw [mem_activeMinLocus_iff]; simp, by rw [mem_activeMaxLocus_iff]; simp, ?_⟩
    rw [show (fun x ↦ ⨅ j, gⱼ j x) = VariationalAnalysis.charIndicator (Set.Ioi 0) from
        funext hg_eq,
      Optimization.moreauYosidaResolvent_charIndicator_eq_metricProjSet hne one_pos]
    have hstep : w k - ((1 : ℝ≥0) : ℝ) • gradfᵢ 0 (w k) +
        ((1 : ℝ≥0) : ℝ) • (0 : Fin 1 → ℝ → ℝ) 0 (w k) = w (k + 1) := by
      simp [w, gradfᵢ, pow_succ]; ring
    rw [hstep]; exact Metric.self_mem_metricProjSet (by positivity : (0 : ℝ) < w (k + 1))
  · exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mapClusterPt
  · intro hfix; rw [mem_fixedPoints_iff, mem_pdmcOp_iff_exists_index] at hfix
    obtain ⟨_, _, _, _, hres⟩ := hfix
    rw [show (fun x ↦ ⨅ j, gⱼ j x) = VariationalAnalysis.charIndicator (Set.Ioi 0) from
        funext hg_eq,
      Optimization.moreauYosidaResolvent_charIndicator_eq_metricProjSet hne one_pos,
      Metric.mem_metricProjSet_iff] at hres
    exact lt_irrefl (0 : ℝ) hres.1

end StructuralWitnesses

end Papers.arxiv_2202_10052

end
