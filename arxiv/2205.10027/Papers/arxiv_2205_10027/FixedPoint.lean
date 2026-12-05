module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Shalom, Eran Treister, Irad Yavneh,
   "pISTA: Preconditioned Iterative Soft Thresholding Algorithm for Graphical Lasso",
   arXiv:2205.10027, https://arxiv.org/abs/2205.10027, DOI: https://doi.org/10.1137/22m1496128.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10027.PreconditionedSubproblem

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Barrier Invariance and Fixed-Point Optimality in Section 5.1

Formalizes Section 5.1 (`\ref{sec:analysis_fixed_point}`, `ex_article.tex` lines 383–440) of
Shalom, Treister, and Yavneh (`arXiv:2205.10027` v2), covering the $-\log\det$ barrier property,
barrier positive-definiteness invariance (`\ref{coro:dec_positive}`), first-order KKT optimality
(Eq. `\ref{eq:min_sub_zero}`), and the fixed-point characterization (`\ref{lemma:fixed}`):

1. **Barrier blow-up, positive-definiteness invariance, and minimizer lower bound**
   (`ex_article.tex` lines 387–394, `\ref{coro:dec_positive}`):
   - `tendsto_glassoObj_atTop_of_not_posDef` and `tendsto_glassoObj_atTop_of_boundary_posDef`
     prove `glassoObj S α (f x) → +∞` as `f x` approaches a non-positive-definite boundary
     matrix through `{X | X.PosDef}`.
   - `posDef_of_continuousOn_glassoObj_le` and `posDef_segment_of_glassoObj_le` prove that any
     continuous symmetric path (in particular, a line segment) starting at `(γ 0).PosDef` whose
     objective values on `{X | X.PosDef}` stay bounded above remains positive definite everywhere.
   - `sublevelLowerBound_smul_one_le_glassoMinimizer` shows `sublevelLowerBound S α A₀ • 1 ≤
     glassoMinimizer hS hα` (exhibiting `δ > 0` with `A* ⪰ δ I` as in line 387).
2. **KKT characterization** (Eq. `\ref{eq:min_sub_zero}`, `ex_article.tex` lines 388–390):
   `isMinOn_glassoObj_iff_exists_l1Subdiff` shows that for symmetric `S`, positive-definite `A`,
   and `0 < α`, `A` minimizes `glassoObj S α` over `{X | X.PosDef}` if and only if
   `0 ∈ ∇f(A) + α ∂‖A‖₁`.
3. **Fixed-point characterization** (`\ref{lemma:fixed}`, `ex_article.tex` lines 398–439):
   `pistaExactDir_eq_zero_iff_eq_glassoMinimizer` proves `pistaExactDir S A α t = 0 ↔
   A = glassoMinimizer hS hα`.
4. **Step-size independence at the optimum** (remark after `\ref{lemma:fixed}`, `ex_article.tex`
   line 440): `exists_pistaExactDir_eq_zero_iff_forall` proves
   `(∃ t > 0, pistaExactDir S A α t = 0) ↔ ∀ t > 0, pistaExactDir S A α t = 0`.

## Main declarations

- `Papers.arxiv_2205_10027.tendsto_glassoObj_atTop_of_not_posDef`,
  `Papers.arxiv_2205_10027.tendsto_glassoObj_atTop_of_boundary_posDef`,
  `Papers.arxiv_2205_10027.posDef_of_continuousOn_glassoObj_le`,
  `Papers.arxiv_2205_10027.posDef_segment_of_glassoObj_le`,
  `Papers.arxiv_2205_10027.sublevelLowerBound_smul_one_le_glassoMinimizer`.
- `Papers.arxiv_2205_10027.isMinOn_glassoObj_iff_exists_l1Subdiff`.
- `Papers.arxiv_2205_10027.pistaExactDir_eq_zero_iff_eq_glassoMinimizer`.
- `Papers.arxiv_2205_10027.exists_pistaExactDir_eq_zero_iff_forall`.

## Source correspondence

- `ex_article.tex`:
  - Section 5.1, barrier discussion (line 387): `tendsto_glassoObj_atTop_of_not_posDef`,
    `tendsto_glassoObj_atTop_of_boundary_posDef`, `sublevelLowerBound_smul_one_le_glassoMinimizer`.
  - Section 5.1, `\ref{coro:dec_positive}` (lines 391–394):
    `posDef_of_continuousOn_glassoObj_le`, `posDef_segment_of_glassoObj_le`.
  - Section 5.1, Eq. `\ref{eq:min_sub_zero}` (lines 388–390) & `\ref{lemma:fixed}` (lines
    398–439): `isMinOn_glassoObj_iff_exists_l1Subdiff`,
    `pistaExactDir_eq_zero_iff_eq_glassoMinimizer`.
  - Section 5.1, remark after `\ref{lemma:fixed}` (line 440):
    `exists_pistaExactDir_eq_zero_iff_forall`.

## Formalization notes

- Because `glassoObj S α` is totalized on all matrices (`-Real.log A.det + (S * A).trace +
  α * A.entryL1Norm`, where `Real.log 0 = 0` and `Real.log (-x) = Real.log x`), literal
  unconstrained decrease outside `{X | X.PosDef}` without remaining positive definite along a
  continuous path does not preserve positive definiteness; `posDef_of_continuousOn_glassoObj_le`
  and `posDef_segment_of_glassoObj_le` capture the continuous-path barrier invariance of
  `\ref{coro:dec_positive}`.
- Standard Lean axioms only.
-/

public section

noncomputable section

open Filter Matrix Set Topology
open scoped InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2205_10027

section L2PerturbHelper

open scoped Matrix.Norms.L2Operator

private lemma posDef_add_smul_of_symm {n : Type*} [Finite n]
    {A E : Matrix n n ℝ} (hA : A.PosDef) (hE : E.IsSymm) (s₀ : ℝ) (hs₀ : s₀ ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Ioo 0 (min 1 (δ / |s₀|)), (A + (u * s₀) • E).PosDef := by
  classical
  have _ := Fintype.ofFinite n
  have hAsymm : A.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
  by_cases hn : Nonempty n
  · have hE_norm : 0 ≤ ‖E‖ := norm_nonneg _
    let δ : ℝ := (1 / 2) * hA.isHermitian.minEigenvalue / (‖E‖ + 1)
    have hδ_pos : 0 < δ := div_pos (mul_pos (by norm_num) hA.minEigenvalue_pos) (by linarith)
    refine ⟨δ, hδ_pos, fun u ⟨hu0, hu1⟩ ↦ ?_⟩
    have hBh : (A + (u * s₀) • E).IsHermitian := by
      rw [isHermitian_iff_isSymm]
      exact hAsymm.add (hE.smul _)
    have hnorm_sub : ‖A - (A + (u * s₀) • E)‖ ≤ (1 / 2) * hA.isHermitian.minEigenvalue := by
      have hsub : A - (A + (u * s₀) • E) = -(u * s₀) • E := by
        rw [sub_add_cancel_left, neg_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hu0]
      have hu_lt : u < δ / |s₀| := lt_of_lt_of_le hu1 (min_le_right _ _)
      have h1 : u * |s₀| ≤ δ := ((lt_div_iff₀ (abs_pos.mpr hs₀)).mp hu_lt).le
      have h2 : δ * ‖E‖ ≤ (1 / 2) * hA.isHermitian.minEigenvalue := by
        dsimp [δ]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith [hA.minEigenvalue_pos, hE_norm]
      exact (mul_le_mul_of_nonneg_right h1 hE_norm).trans h2
    exact PosDef.posDef_of_l2_opNorm_sub_le hA hBh (b := 1 / 2) (by norm_num) hnorm_sub
  · have : IsEmpty n := not_nonempty_iff.mp hn
    refine ⟨1, zero_lt_one, fun u _ ↦ ?_⟩
    exact ⟨by rw [isHermitian_iff_isSymm]; exact hAsymm.add (hE.smul _),
      fun x hne ↦ False.elim (hne (Subsingleton.elim x 0))⟩

private lemma exists_l2_ball_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : Matrix n n ℝ, B.IsSymm → ‖A - B‖ ≤ δ → B.PosDef := by
  by_cases hn : Nonempty n
  · refine ⟨(1 / 2) * hA.isHermitian.minEigenvalue,
      mul_pos (by norm_num) hA.minEigenvalue_pos, fun B hB hnorm ↦ ?_⟩
    exact PosDef.posDef_of_l2_opNorm_sub_le hA (isHermitian_iff_isSymm.mpr hB)
      (b := 1 / 2) (by norm_num) hnorm
  · have : IsEmpty n := not_nonempty_iff.mp hn
    exact ⟨1, zero_lt_one, fun B hB _ ↦
      ⟨isHermitian_iff_isSymm.mpr hB, fun x hne ↦ False.elim (hne (Subsingleton.elim x 0))⟩⟩

end L2PerturbHelper

/-! ### 1. Log-Determinant Barrier and Positive-Definiteness Invariance -/

section LogDetBarrier

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Log-determinant barrier blow-up for `glassoObj`**: along any filter `l` converging to a
non-positive-definite matrix `A` through `{X | X.PosDef}`, `glassoObj S α (f x)` diverges to
`+∞` (Section 5.1, `ex_article.tex` line 387). -/
theorem tendsto_glassoObj_atTop_of_not_posDef {α_idx : Type*} {l : Filter α_idx}
    (S : Matrix n n ℝ) (α : ℝ) {f : α_idx → Matrix n n ℝ} {A : Matrix n n ℝ}
    (hf : Tendsto f l (𝓝 A)) (hpd : ∀ᶠ x in l, (f x).PosDef) (hA : ¬ A.PosDef) :
    Tendsto (fun x ↦ glassoObj S α (f x)) l atTop := by
  have hlog : Tendsto (fun x ↦ -Real.log (f x).det) l atTop :=
    Matrix.tendsto_neg_log_det_atTop_of_not_posDef hf hpd hA
  have hcont : Continuous (fun X : Matrix n n ℝ ↦ (S * X).trace + α * X.entryL1Norm) :=
    ((continuous_const.matrix_mul continuous_id).matrix_trace).add
      (continuous_const.mul continuous_entryL1Norm)
  have htail : Tendsto (fun x ↦ (S * f x).trace + α * (f x).entryL1Norm) l
      (𝓝 ((S * A).trace + α * A.entryL1Norm)) :=
    (hcont.tendsto A).comp hf
  have hsum : Tendsto (fun x ↦ -Real.log (f x).det +
      ((S * f x).trace + α * (f x).entryL1Norm)) l atTop :=
    hlog.atTop_add htail
  refine hsum.congr fun x ↦ ?_
  rw [glassoObj_def, glassoSmooth_def, add_assoc]

/-- **Boundary barrier blow-up for `glassoObj`**: as `X` approaches a non-positive-definite
matrix `A` within `{X | X.PosDef}`, `glassoObj S α X → +∞` (Section 5.1, `ex_article.tex`
lines 387–394). -/
theorem tendsto_glassoObj_atTop_of_boundary_posDef (S : Matrix n n ℝ) (α : ℝ)
    {A : Matrix n n ℝ} (hA : ¬ A.PosDef) :
    Tendsto (glassoObj S α) (𝓝[{X : Matrix n n ℝ | X.PosDef}] A) atTop :=
  tendsto_glassoObj_atTop_of_not_posDef S α continuousWithinAt_id self_mem_nhdsWithin hA

/-- **Barrier invariance along a continuous symmetric path** (`\ref{coro:dec_positive}`,
`ex_article.tex` lines 387–394): if `γ : ℝ → Matrix n n ℝ` is continuous on `[0, 1]` through
symmetric matrices, `(γ 0).PosDef`, and `glassoObj S α (γ s) ≤ M` whenever `s ∈ [0, 1]` and
`(γ s).PosDef`, then `(γ s).PosDef` for all `s ∈ [0, 1]`. -/
theorem posDef_of_continuousOn_glassoObj_le {S : Matrix n n ℝ} {α : ℝ}
    {γ : ℝ → Matrix n n ℝ} {M : ℝ} (hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hsymm : ∀ s ∈ Set.Icc (0 : ℝ) 1, (γ s).IsSymm) (h0 : (γ 0).PosDef)
    (hle : ∀ s ∈ Set.Icc (0 : ℝ) 1, (γ s).PosDef → glassoObj S α (γ s) ≤ M) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, (γ s).PosDef := by
  let T : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | ¬ (γ s).PosDef}
  have hopen_posDef : ∀ s ∈ Set.Icc (0 : ℝ) 1, (γ s).PosDef →
      ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - s| < ε → (γ t).PosDef := by
    intro s hs hspd
    obtain ⟨δ, hδ_pos, hball⟩ := exists_l2_ball_posDef hspd
    have htend : ∀ᶠ t in 𝓝[Set.Icc (0 : ℝ) 1] s, dist (γ t) (γ s) < δ :=
      Metric.tendsto_nhds.mp (hcont s hs) δ hδ_pos
    obtain ⟨u, hu_nhds, hu_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp htend
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp hu_nhds
    refine ⟨ε, hε_pos, fun t ht hts ↦ ?_⟩
    have hdist : dist (γ t) (γ s) < δ := hu_sub ⟨hε_ball (by simpa [Real.dist_eq] using hts), ht⟩
    have hl2 : @Norm.norm (Matrix n n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm (γ s - γ t) ≤
        δ :=
      (Matrix.l2_opNorm_le_frobenius (γ s - γ t)).trans
        (by simpa [dist_eq_norm, norm_sub_rev] using hdist.le)
    exact hball (γ t) (hsymm t ht) hl2
  have hT_closed : IsClosed T := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro s hs
    by_cases hs_icc : s ∈ Set.Icc (0 : ℝ) 1
    · have hspd : (γ s).PosDef := by
        by_contra hnot
        exact hs ⟨hs_icc, hnot⟩
      obtain ⟨ε, hε_pos, hpd_near⟩ := hopen_posDef s hs_icc hspd
      refine ⟨ε, hε_pos, fun t ht hmem ↦ ?_⟩
      apply hmem.2
      exact hpd_near t hmem.1 (by simpa [Real.dist_eq] using ht)
    · obtain ⟨ε, hε_pos, hε_ball⟩ :=
        Metric.isOpen_iff.mp isClosed_Icc.isOpen_compl s hs_icc
      exact ⟨ε, hε_pos, fun t ht hmem ↦ hε_ball ht hmem.1⟩
  by_contra hnot_all
  push Not at hnot_all
  obtain ⟨s₁, hs₁_mem, hs₁_not⟩ := hnot_all
  have hT_ne : T.Nonempty := ⟨s₁, hs₁_mem, hs₁_not⟩
  have hT_bdd : BddBelow T := ⟨0, fun s hs ↦ hs.1.1⟩
  set s₀ : ℝ := sInf T
  have hs₀ : s₀ ∈ T := hT_closed.csInf_mem hT_ne hT_bdd
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀.1.1 (fun h ↦ hs₀.2 (h ▸ h0))
  have hIco_sub : Set.Ico (0 : ℝ) s₀ ⊆ Set.Icc (0 : ℝ) 1 :=
    fun s hs ↦ ⟨hs.1, hs.2.le.trans hs₀.1.2⟩
  have hIco_pd : ∀ s ∈ Set.Ico (0 : ℝ) s₀, (γ s).PosDef := fun s hs ↦ by
    by_contra hnot
    exact notMem_of_lt_csInf hs.2 hT_bdd ⟨hIco_sub hs, hnot⟩
  have hIco_le : ∀ s ∈ Set.Ico (0 : ℝ) s₀, glassoObj S α (γ s) ≤ M :=
    fun s hs ↦ hle s (hIco_sub hs) (hIco_pd s hs)
  have : (𝓝[Set.Ico (0 : ℝ) s₀] s₀).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico (ne_of_lt hs₀_pos)]
    exact ⟨hs₀_pos.le, le_rfl⟩
  have hlim_γ : Tendsto γ (𝓝[Set.Ico (0 : ℝ) s₀] s₀) (𝓝 (γ s₀)) :=
    (hcont s₀ hs₀.1).mono_left (nhdsWithin_mono s₀ hIco_sub)
  have hev_pd : ∀ᶠ s in 𝓝[Set.Ico (0 : ℝ) s₀] s₀, (γ s).PosDef :=
    eventually_nhdsWithin_of_forall fun s hs ↦ hIco_pd s hs
  have hlim_obj : Tendsto (fun s ↦ glassoObj S α (γ s)) (𝓝[Set.Ico (0 : ℝ) s₀] s₀) atTop :=
    tendsto_glassoObj_atTop_of_not_posDef S α hlim_γ hev_pd hs₀.2
  have hev_gt : ∀ᶠ s in 𝓝[Set.Ico (0 : ℝ) s₀] s₀, M < glassoObj S α (γ s) :=
    hlim_obj.eventually_gt_atTop M
  have hev_le : ∀ᶠ s in 𝓝[Set.Ico (0 : ℝ) s₀] s₀, glassoObj S α (γ s) ≤ M :=
    eventually_nhdsWithin_of_forall fun s hs ↦ hIco_le s hs
  obtain ⟨s, hs_gt, hs_le⟩ := (hev_gt.and hev_le).exists
  linarith

/-- **Segment barrier invariance** (specialization of `posDef_of_continuousOn_glassoObj_le` to
the line segment `u ↦ (1 - u) • A₀ + u • A₁`): if `A₀.PosDef`, `A₁.IsSymm`, and
`glassoObj S α ((1 - u) • A₀ + u • A₁) ≤ glassoObj S α A₀` whenever `u ∈ [0, 1]` and
`((1 - u) • A₀ + u • A₁).PosDef`, then the entire segment and in particular `A₁` are positive
definite (`\ref{coro:dec_positive}`, `ex_article.tex` lines 391–394). -/
theorem posDef_segment_of_glassoObj_le {S A₀ A₁ : Matrix n n ℝ} {α : ℝ}
    (hA₀ : A₀.PosDef) (hA₁ : A₁.IsSymm)
    (hle : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ((1 - u) • A₀ + u • A₁).PosDef →
      glassoObj S α ((1 - u) • A₀ + u • A₁) ≤ glassoObj S α A₀) :
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ((1 - u) • A₀ + u • A₁).PosDef) ∧ A₁.PosDef := by
  let γ : ℝ → Matrix n n ℝ := fun u ↦ (1 - u) • A₀ + u • A₁
  have hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) :=
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn
  have hA₀_symm : A₀.IsSymm := isHermitian_iff_isSymm.mp hA₀.isHermitian
  have hsymm : ∀ u ∈ Set.Icc (0 : ℝ) 1, (γ u).IsSymm := fun u _ ↦
    (hA₀_symm.smul (1 - u)).add (hA₁.smul u)
  have h0 : (γ 0).PosDef := by simpa [γ] using hA₀
  have hseg : ∀ u ∈ Set.Icc (0 : ℝ) 1, (γ u).PosDef :=
    posDef_of_continuousOn_glassoObj_le hcont hsymm h0 hle
  refine ⟨hseg, ?_⟩
  simpa [γ] using hseg 1 ⟨zero_le_one, le_rfl⟩

/-- **Positive Loewner lower bound on the Graphical Lasso minimizer** (`ex_article.tex` line 387,
$\exists \delta > 0,\, A^* \succeq \delta I$): for `S.PosSemidef`, `0 < α`, and any `A₀.PosDef`,
the global minimizer `glassoMinimizer hS hα` satisfies
`sublevelLowerBound S α A₀ • 1 ≤ glassoMinimizer hS hα` (with `0 < sublevelLowerBound S α A₀` by
`sublevelLowerBound_pos`). -/
theorem sublevelLowerBound_smul_one_le_glassoMinimizer {S A₀ : Matrix n n ℝ}
    (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α) (hA₀ : A₀.PosDef) :
    sublevelLowerBound S α A₀ • (1 : Matrix n n ℝ) ≤ glassoMinimizer hS hα := by
  obtain ⟨hmin_pd, hmin_on⟩ := glassoMinimizer_spec hS hα
  have hmem_sub : glassoMinimizer hS hα ∈ glassoSublevel S α A₀ :=
    mem_glassoSublevel_iff.mpr ⟨hmin_pd, hmin_on hA₀⟩
  exact (mem_loewnerBox_iff.mp (glassoSublevel_subset_loewnerBox hS hα A₀ hmem_sub)).1

end LogDetBarrier

/-! ### 2. First-Order KKT and Fixed-Point Characterization (`lemma:fixed`) -/

section FixedPoint

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

private def symmBasis (i j : n) : Matrix n n ℝ :=
  if i = j then Matrix.single i i 1 else Matrix.single i j 1 + Matrix.single j i 1

omit [Fintype n] in
private lemma symmBasis_isSymm (i j : n) : (symmBasis i j).IsSymm := by
  have ite_iff : ∀ (P Q : Prop) [Decidable P] [Decidable Q], (P ↔ Q) →
      (if P then (1 : ℝ) else 0) = if Q then 1 else 0 := fun P Q _ _ h ↦ by
    by_cases hP : P
    · simp only [eq_true hP, eq_true (h.mp hP), ↓reduceIte]
    · simp only [eq_false hP, eq_false (mt h.mpr hP), ↓reduceIte]
  by_cases hij : i = j
  · subst hij
    ext a b
    simp only [symmBasis, ↓reduceIte, transpose_apply, Matrix.single_apply]
    exact ite_iff _ _ and_comm
  · ext a b
    simp only [symmBasis, hij, ↓reduceIte, transpose_apply, Matrix.add_apply, Matrix.single_apply]
    rw [ite_iff (i = b ∧ j = a) (j = a ∧ i = b) and_comm,
      ite_iff (j = b ∧ i = a) (i = a ∧ j = b) and_comm, add_comm]

private lemma inner_single_one (M : Matrix n n ℝ) (a b : n) :
    ⟪M, Matrix.single a b (1 : ℝ)⟫_ℝ = M a b := by
  rw [frobenius_real_inner_eq_sum_mul]
  rw [Finset.sum_eq_single a
    (fun p _ hp ↦ Finset.sum_eq_zero fun q _ ↦ by simp [Ne.symm hp])
    (fun h ↦ absurd (Finset.mem_univ a) h)]
  rw [Finset.sum_eq_single b
    (fun q _ hq ↦ by simp [Ne.symm hq])
    (fun h ↦ absurd (Finset.mem_univ b) h)]
  simp

private lemma inner_symmBasis {M : Matrix n n ℝ} (hM : M.IsSymm) (i j : n) :
    ⟪M, symmBasis i j⟫_ℝ = (if i = j then 1 else 2) * M i j := by
  by_cases hij : i = j
  · subst hij
    simp only [symmBasis, ↓reduceIte, inner_single_one, one_mul]
  · have hMji : M j i = M i j :=
      (congrFun (congrFun hM.eq j) i).symm
    simp only [symmBasis, hij, ↓reduceIte, inner_add_right, inner_single_one, hMji]
    ring

private lemma entryL1Norm_add_smul_symmBasis {A : Matrix n n ℝ} (hA : A.IsSymm) (i j : n)
    (s : ℝ) :
    (A + s • symmBasis i j).entryL1Norm - A.entryL1Norm =
      (if i = j then 1 else 2) * (|A i j + s| - |A i j|) := by
  rw [entryL1Norm_def, entryL1Norm_def, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  by_cases hij : i = j
  · subst hij
    simp only [symmBasis, ↓reduceIte, one_mul]
    rw [Finset.sum_eq_single i
      (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.add_apply, Ne.symm ha])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    rw [Finset.sum_eq_single i
      (fun b _ hb ↦ by simp [Matrix.add_apply, Ne.symm hb])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp [Matrix.add_apply]
  · have hAji : A j i = A i j := (congrFun (congrFun hA.eq j) i).symm
    simp only [symmBasis, hij, ↓reduceIte]
    have hterm : ∀ a b : n,
        (|(A + s • (Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ))) a b| - |A a b|) =
        (if a = i ∧ b = j then |A i j + s| - |A i j| else 0) +
        (if a = j ∧ b = i then |A i j + s| - |A i j| else 0) := fun a b ↦ by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      by_cases h1 : a = i ∧ b = j
      · rw [h1.1, h1.2]
        have hne1 : ¬(j = i ∧ i = j) := fun h ↦ hij h.1.symm
        have hne2 : ¬(i = j ∧ j = i) := fun h ↦ hij h.1
        simp [hne1, hne2]
      · by_cases h2 : a = j ∧ b = i
        · rw [h2.1, h2.2]
          have hne1 : ¬(i = j ∧ j = i) := fun h ↦ hij h.1
          have hne2 : ¬(j = i ∧ i = j) := fun h ↦ hij h.1.symm
          simp [hne1, hne2, hAji]
        · have h1' : ¬(i = a ∧ j = b) := fun ⟨ha, hb⟩ ↦ h1 ⟨ha.symm, hb.symm⟩
          have h2' : ¬(j = a ∧ i = b) := fun ⟨ha, hb⟩ ↦ h2 ⟨ha.symm, hb.symm⟩
          simp [h1, h2, h1', h2']
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs1 : (∑ x : n, ∑ x_1 : n, if x = i ∧ x_1 = j then |A i j + s| - |A i j| else 0) =
        |A i j + s| - |A i j| := by
      rw [Finset.sum_eq_single i
        (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      rw [Finset.sum_eq_single j
        (fun b _ hb ↦ by simp [hb])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp
    have hs2 : (∑ x : n, ∑ x_1 : n, if x = j ∧ x_1 = i then |A i j + s| - |A i j| else 0) =
        |A i j + s| - |A i j| := by
      rw [Finset.sum_eq_single j
        (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      rw [Finset.sum_eq_single i
        (fun b _ hb ↦ by simp [hb])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp
    rw [hs1, hs2]
    ring

private lemma directional_kkt_of_isMinOn {S A : Matrix n n ℝ} (hS : S.IsSymm) (hA : A.PosDef)
    {α : ℝ} (hα : 0 < α) (hmin : IsMinOn (glassoObj S α) {X : Matrix n n ℝ | X.PosDef} A)
    (i j : n) {s₀ : ℝ} (hs₀ : s₀ ≠ 0) :
    0 ≤ s₀ * glassoGrad S A i j + α * (|A i j + s₀| - |A i j|) := by
  have hAsymm : A.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
  have hgsymm : (glassoGrad S A).IsSymm := isSymm_glassoGrad hS hAsymm
  let E := symmBasis i j
  have hEsymm : E.IsSymm := symmBasis_isSymm i j
  let c : ℝ := if i = j then 1 else 2
  have hc_pos : 0 < c := by dsimp [c]; split_ifs <;> norm_num
  have hc_inner : ⟪glassoGrad S A, E⟫_ℝ = c * glassoGrad S A i j :=
    inner_symmBasis hgsymm i j
  obtain ⟨δ, hδ_pos, hbd_dir⟩ := posDef_add_smul_of_symm hA hEsymm s₀ hs₀
  have hf_fderiv := hasFDerivAt_glassoSmooth hS hA
  have htend : Tendsto (fun u : ℝ ↦
      (glassoSmooth S (A + (u * s₀) • E) - glassoSmooth S A) / u)
      (𝓝[>] 0) (𝓝 (⟪glassoGrad S A, s₀ • E⟫_ℝ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let K : ℝ := |s₀| * ‖E‖ + 1
    have hK_pos : 0 < K := by positivity
    have hlo := hf_fderiv.isLittleO.bound (div_pos hε hK_pos)
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.mp hlo
    let η : ℝ := ρ / K
    have hη_pos : 0 < η := div_pos hρ_pos hK_pos
    filter_upwards [Ioo_mem_nhdsGT hη_pos] with u hu
    have hu_pos : 0 < u := hu.1
    have hu_lt : u < η := hu.2
    have hdiff_norm : dist (A + (u * s₀) • E) A < ρ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos hu_pos]
      have h1 : u * K < ρ := (lt_div_iff₀ hK_pos).mp hu_lt
      have h2 : |s₀| * ‖E‖ ≤ K := by dsimp [K]; linarith
      have h3 : u * (|s₀| * ‖E‖) ≤ u * K := mul_le_mul_of_nonneg_left h2 hu_pos.le
      nlinarith
    have hbd := hρ hdiff_norm
    rw [add_sub_cancel_left, Real.norm_eq_abs] at hbd
    change |glassoSmooth S (A + (u * s₀) • E) - glassoSmooth S A -
        (glassoGrad S A * ((u * s₀) • E)).trace| ≤ (ε / K) * ‖(u * s₀) • E‖ at hbd
    have htr : (glassoGrad S A * ((u * s₀) • E)).trace = u * ⟪glassoGrad S A, s₀ • E⟫_ℝ := by
      rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
        hgsymm.eq, mul_smul_comm, trace_smul, smul_eq_mul, mul_smul_comm, trace_smul, smul_eq_mul]
      ring
    rw [htr, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hu_pos] at hbd
    rw [Real.dist_eq, show (glassoSmooth S (A + (u * s₀) • E) - glassoSmooth S A) / u -
        ⟪glassoGrad S A, s₀ • E⟫_ℝ =
        (glassoSmooth S (A + (u * s₀) • E) - glassoSmooth S A - u * ⟪glassoGrad S A, s₀ • E⟫_ℝ) /
          u by field_simp [hu_pos.ne'], abs_div, abs_of_pos hu_pos]
    rw [div_lt_iff₀ hu_pos]
    have hle_K : |s₀| * ‖E‖ < K := by dsimp [K]; linarith
    have hbd' : |glassoSmooth S (A + (u * s₀) • E) - glassoSmooth S A -
        u * ⟪glassoGrad S A, s₀ • E⟫_ℝ| ≤ (ε / K) * (u * (|s₀| * ‖E‖)) := by
      calc |glassoSmooth S (A + (u * s₀) • E) - glassoSmooth S A -
              u * ⟪glassoGrad S A, s₀ • E⟫_ℝ|
          ≤ (ε / K) * (u * |s₀| * ‖E‖) := hbd
        _ = (ε / K) * (u * (|s₀| * ‖E‖)) := by ring
    have hstrict : (ε / K) * (u * (|s₀| * ‖E‖)) < (ε / K) * (u * K) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hle_K hu_pos) (div_pos hε hK_pos)
    have hcancel : (ε / K) * (u * K) = ε * u := by field_simp [hK_pos.ne']
    linarith
  have hev_nonneg : ∀ᶠ u : ℝ in 𝓝[>] 0,
      0 ≤ (glassoSmooth S (A + (u * s₀) • E) - glassoSmooth S A) / u +
        α * c * (|A i j + s₀| - |A i j|) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (div_pos hδ_pos (abs_pos.mpr hs₀)))]
      with u hu
    have hpd := hbd_dir u hu
    have hle : glassoObj S α A ≤ glassoObj S α (A + (u * s₀) • E) := hmin hpd
    rw [glassoObj_def, glassoObj_def] at hle
    have hu_pos : 0 < u := hu.1
    have hu_le1 : u ≤ 1 := (lt_of_lt_of_le hu.2 (min_le_left _ _)).le
    have hconv : |A i j + u * s₀| - |A i j| ≤ u * (|A i j + s₀| - |A i j|) := by
      have hsp : A i j + u * s₀ = (1 - u) * A i j + u * (A i j + s₀) := by ring
      rw [hsp]
      have htri := abs_add_le ((1 - u) * A i j) (u * (A i j + s₀))
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu_le1), abs_of_nonneg hu_pos.le] at htri
      linarith
    have hl1_u : α * (A + (u * s₀) • E).entryL1Norm - α * A.entryL1Norm ≤
        u * (α * c * (|A i j + s₀| - |A i j|)) := by
      rw [← mul_sub, entryL1Norm_add_smul_symmBasis hAsymm i j (u * s₀)]
      have hm := mul_le_mul_of_nonneg_left hconv (mul_nonneg hα.le hc_pos.le)
      dsimp only [c]
      linarith
    have hcomb : 0 ≤ (glassoSmooth S (A + (u * s₀) • E) - glassoSmooth S A) +
        u * (α * c * (|A i j + s₀| - |A i j|)) := by linarith
    have hdiv_nn : 0 ≤ ((glassoSmooth S (A + (u * s₀) • E) - glassoSmooth S A) +
        u * (α * c * (|A i j + s₀| - |A i j|))) / u := div_nonneg hcomb hu_pos.le
    have heq_u : ((glassoSmooth S (A + (u * s₀) • E) - glassoSmooth S A) +
        u * (α * c * (|A i j + s₀| - |A i j|))) / u =
        (glassoSmooth S (A + (u * s₀) • E) - glassoSmooth S A) / u +
          α * c * (|A i j + s₀| - |A i j|) := by
      field_simp [hu_pos.ne']
    rwa [← heq_u]
  have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds (htend.add tendsto_const_nhds) hev_nonneg
  have hsmul_r : ⟪glassoGrad S A, s₀ • E⟫_ℝ = s₀ * ⟪glassoGrad S A, E⟫_ℝ := by
    rw [real_inner_comm, frobenius_inner_smul_left, conj_trivial, real_inner_comm]
  rw [hsmul_r, hc_inner] at hlim
  have hdiv := div_nonneg hlim hc_pos.le
  have heq : (s₀ * (c * glassoGrad S A i j) + α * c * (|A i j + s₀| - |A i j|)) / c =
      s₀ * glassoGrad S A i j + α * (|A i j + s₀| - |A i j|) := by
    field_simp [hc_pos.ne']
  rwa [heq] at hdiv

/-- First-order KKT optimality characterization for the Graphical Lasso objective `glassoObj S α`:
when `S.IsSymm`, `A.PosDef`, and `0 < α`, `A` minimizes `glassoObj S α` over `{X | X.PosDef}` iff
there exists `G ∈ l1SubdiffSet A 0` such that `glassoGrad S A + α • G = 0`. -/
theorem isMinOn_glassoObj_iff_exists_l1Subdiff {S A : Matrix n n ℝ} (hS : S.IsSymm)
    (hA : A.PosDef) {α : ℝ} (hα : 0 < α) :
    IsMinOn (glassoObj S α) {X : Matrix n n ℝ | X.PosDef} A ↔
      ∃ G ∈ l1SubdiffSet A 0, glassoGrad S A + α • G = 0 := by
  have hAsymm : A.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
  have hgsymm : (glassoGrad S A).IsSymm := isSymm_glassoGrad hS hAsymm
  constructor
  · intro hmin
    have hentry_kkt : ∀ i j : n,
        (A i j ≠ 0 → glassoGrad S A i j + α * Real.sign (A i j) = 0) ∧
          (A i j = 0 → |glassoGrad S A i j| ≤ α) := by
      intro i j
      refine ⟨fun hne ↦ ?_, fun h0 ↦ ?_⟩
      · rcases lt_trichotomy (A i j) 0 with hlt | h0' | hgt
        · have h1 := directional_kkt_of_isMinOn hS hA hα hmin i j (by linarith) (s₀ := -(A i j) / 2)
          have h2 := directional_kkt_of_isMinOn hS hA hα hmin i j (by linarith) (s₀ := A i j / 2)
          have hpos1 : A i j + -(A i j) / 2 < 0 := by linarith
          have hpos2 : A i j + A i j / 2 < 0 := by linarith
          rw [abs_of_neg hlt, abs_of_neg hpos1] at h1
          rw [abs_of_neg hlt, abs_of_neg hpos2] at h2
          rw [Real.sign_of_neg hlt]
          nlinarith
        · exact absurd h0' hne
        · have h1 := directional_kkt_of_isMinOn hS hA hα hmin i j (by linarith) (s₀ := -(A i j) / 2)
          have h2 := directional_kkt_of_isMinOn hS hA hα hmin i j (by linarith) (s₀ := A i j / 2)
          have hpos1 : 0 < A i j + -(A i j) / 2 := by linarith
          have hpos2 : 0 < A i j + A i j / 2 := by linarith
          rw [abs_of_pos hgt, abs_of_pos hpos1] at h1
          rw [abs_of_pos hgt, abs_of_pos hpos2] at h2
          rw [Real.sign_of_pos hgt]
          nlinarith
      · have h1 := directional_kkt_of_isMinOn hS hA hα hmin i j one_ne_zero
        have h2 := directional_kkt_of_isMinOn hS hA hα hmin i j (by norm_num : (-1 : ℝ) ≠ 0)
        simp only [h0, zero_add, abs_zero, sub_zero, abs_one, abs_neg] at h1 h2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    let G : Matrix n n ℝ := Matrix.of fun i j ↦
      if A i j ≠ 0 then Real.sign (A i j) else -(glassoGrad S A i j) / α
    refine ⟨G, ?_, ?_⟩
    · rw [mem_l1SubdiffSet_iff]
      intro i j
      simp only [Matrix.zero_apply, add_zero]
      refine ⟨fun hne ↦ by simp [G, hne], fun h0 ↦ ?_⟩
      simp only [G, Matrix.of_apply, h0, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [Set.mem_Icc, ← abs_le, abs_div, abs_neg, abs_of_pos hα]
      exact (div_le_one hα).mpr ((hentry_kkt i j).2 h0)
    · ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, G,
        Matrix.of_apply]
      split_ifs with hne
      · exact (hentry_kkt i j).1 hne
      · field_simp [hα.ne']; ring
  · rintro ⟨G, hG, hzero⟩ B hB
    change glassoObj S α A ≤ glassoObj S α B
    have hlog := log_det_le_add_trace_mul_sub hA hB
    have htr_inner : (glassoGrad S A * (B - A)).trace = ⟪glassoGrad S A, B - A⟫_ℝ := by
      rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
        hgsymm.eq]
    have hsm : glassoSmooth S A + ⟪glassoGrad S A, B - A⟫_ℝ ≤ glassoSmooth S B := by
      have hsub : (glassoGrad S A * (B - A)).trace =
          (S * (B - A)).trace - (A⁻¹ * (B - A)).trace := by
        rw [glassoGrad_def, Matrix.sub_mul, trace_sub]
      rw [← htr_inner, hsub, glassoSmooth_def, glassoSmooth_def, Matrix.mul_sub, trace_sub]
      linarith
    have hl1 : α * A.entryL1Norm + ⟪α • G, B - A⟫_ℝ ≤ α * B.entryL1Norm := by
      rw [entryL1Norm_def, entryL1Norm_def, frobenius_real_inner_eq_sum_mul, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1d := abs_add_subgrad_le hG (B - A) i j
      simp only [Matrix.zero_apply, add_zero, Matrix.sub_apply, sub_zero,
        add_sub_cancel] at h1d
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hm := mul_le_mul_of_nonneg_left h1d hα.le
      nlinarith
    have hpair_zero : ⟪glassoGrad S A, B - A⟫_ℝ + ⟪α • G, B - A⟫_ℝ = 0 := by
      rw [← inner_add_left, hzero, inner_zero_left]
    rw [glassoObj_def, glassoObj_def]
    linarith

/-- **Fixed-point characterization**: when `S.PosSemidef`, `A.PosDef`, `0 < α`, and `0 < t`,
`pistaExactDir S A α t = 0 ↔ A = glassoMinimizer hS hα`. -/
theorem pistaExactDir_eq_zero_iff_eq_glassoMinimizer {S A : Matrix n n ℝ} (hS : S.PosSemidef)
    (hA : A.PosDef) {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    pistaExactDir S A α t = 0 ↔ A = glassoMinimizer hS hα := by
  have hSsymm : S.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  have hunit := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hmin_iff : A = glassoMinimizer hS hα ↔
      IsMinOn (glassoObj S α) {X : Matrix n n ℝ | X.PosDef} A := by
    refine ⟨fun h ↦ h ▸ (glassoMinimizer_spec hS hα).2,
      fun h ↦ eq_glassoMinimizer_of_isMinOn hS hα hA h⟩
  rw [hmin_iff, isMinOn_glassoObj_iff_exists_l1Subdiff hSsymm hA hα]
  constructor
  · intro hzero
    obtain ⟨hG, hres⟩ := pistaExactSubgrad_spec (S := S) hA hα ht
    let G := pistaExactSubgrad S A α t
    change G ∈ l1SubdiffSet A (freeMask S A α ⊙ pistaExactDir S A α t) at hG
    change pistaResidual S A α t (pistaExactDir S A α t) G = 0 at hres
    rw [hzero, hadamard_zero] at hG
    rw [hzero, pistaResidual_def, smul_zero, zero_add] at hres
    have hinv_res : glassoGrad S A ⊙ freeMask S A α + α • (G ⊙ freeMask S A α) = 0 := by
      have hm := congrArg (fun X ↦ A⁻¹ * X * A⁻¹) hres
      rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul, mul_smul_comm,
        smul_mul_assoc] at hm
      have hcancel : ∀ X : Matrix n n ℝ, A⁻¹ * (A * X * A) * A⁻¹ = X := fun X ↦ by
        calc A⁻¹ * (A * X * A) * A⁻¹ = (A⁻¹ * A) * X * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
          _ = 1 * X * 1 := by rw [nonsing_inv_mul A hunit, mul_nonsing_inv A hunit]
          _ = X := by rw [one_mul, mul_one]
      rwa [hcancel, hcancel] at hm
    let GHat : Matrix n n ℝ := Matrix.of fun i j ↦
      if freeMask S A α i j ≠ 0 then G i j else -(glassoGrad S A i j) / α
    refine ⟨GHat, ?_, ?_⟩
    · rw [mem_l1SubdiffSet_iff] at hG ⊢
      intro i j
      by_cases hM : freeMask S A α i j ≠ 0
      · have hGHat : GHat i j = G i j := by
          simp only [GHat, Matrix.of_apply, ite_eq_left_iff]
          exact fun h ↦ False.elim (h hM)
        simpa only [hGHat] using hG i j
      · have hnot : (i, j) ∉ freeSet S A α := fun hmem ↦ hM (by
          rw [freeMask_apply_of_mem hmem]; exact one_ne_zero)
        rw [mem_freeSet_iff, not_or, not_not, not_lt] at hnot
        refine ⟨fun hne ↦ absurd hnot.1 (by simpa only [Matrix.zero_apply, add_zero] using hne),
          fun _ ↦ ?_⟩
        simp only [GHat, Matrix.of_apply, hM, ↓reduceIte]
        rw [Set.mem_Icc, ← abs_le, abs_div, abs_neg, abs_of_pos hα]
        exact (div_le_one hα).mpr hnot.2
    · ext i j
      have hij := congrFun (congrFun hinv_res i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hadamard_apply,
        Matrix.zero_apply, GHat, Matrix.of_apply] at hij ⊢
      split_ifs with hM
      · have hmem : (i, j) ∈ freeSet S A α := by
          by_contra hnot
          exact hM (freeMask_apply_of_notMem hnot)
        rw [freeMask_apply_of_mem hmem, mul_one, mul_one] at hij
        exact hij
      · field_simp [hα.ne']; ring
  · rintro ⟨G, hG, hzero⟩
    refine (eq_pistaExactDir_of_isPistaDir hA hα ht ?_).symm
    rw [isPistaDir_def]
    refine ⟨G, by simpa only [hadamard_zero] using hG, ?_⟩
    rw [pistaResidual_def, smul_zero, zero_add]
    have hm := congrArg (fun X ↦ A * (X ⊙ freeMask S A α) * A) hzero
    rw [zero_hadamard, Matrix.mul_zero, Matrix.zero_mul, add_hadamard, smul_hadamard,
      Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc] at hm
    exact hm

/-- Independence of step size `t > 0` at the fixed point:
`∃ t > 0, pistaExactDir S A α t = 0 ↔ ∀ t > 0, pistaExactDir S A α t = 0`. -/
theorem exists_pistaExactDir_eq_zero_iff_forall {S A : Matrix n n ℝ} (hS : S.PosSemidef)
    (hA : A.PosDef) {α : ℝ} (hα : 0 < α) :
    (∃ t : ℝ, 0 < t ∧ pistaExactDir S A α t = 0) ↔
      ∀ t : ℝ, 0 < t → pistaExactDir S A α t = 0 := by
  refine ⟨fun ⟨t₀, ht₀, h0⟩ t ht ↦ ?_, fun h ↦ ⟨1, zero_lt_one, h 1 zero_lt_one⟩⟩
  rw [pistaExactDir_eq_zero_iff_eq_glassoMinimizer hS hA hα ht]
  exact (pistaExactDir_eq_zero_iff_eq_glassoMinimizer hS hA hα ht₀).mp h0

end FixedPoint

end Papers.arxiv_2205_10027
