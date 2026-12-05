module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparajita Dasgupta, Anirudha Poria,
   "Localization Operators On Discrete Modulation Spaces", arXiv:2202.10791,
   https://arxiv.org/abs/2202.10791, DOI: https://doi.org/10.1007/s43037-023-00286-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10791.SchattenClass

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Berezin Symbol and Two-Sided Trace-Class Bounds (Theorem 4.9)

Formalizes Theorem 4.9 (`th4`, `main.tex:468-508`) of `arXiv:2202.10791v2`:
1. `berezinSymbol`: the Berezin symbol $\tilde{\varsigma} \in M^1(\mathbb{Z}^n \times
   \mathbb{T}^n)$ constructed via the trace-class singular-value decomposition of
   $\mathfrak{L}^{g,g}_\varsigma$ and characterized pointwise by `berezinSymbol_toPhaseFun`.
2. `berezinSymbol_norm_le` and `thm4_8_schatten_twoSided`: the strengthened two-sided $S_1$
   estimate with $M^1$ lower bound
   $\Vert g \Vert_{M^1}^{-2} \Vert \tilde{\varsigma} \Vert_{M^1} \le
   \Vert \mathfrak{L}^{g,g}_\varsigma \Vert_{S_1} \le
   \Vert g \Vert_{M^1}^2 \Vert \varsigma \Vert_{M^1}$.
3. `thm4_9_schatten_twoSided`: the exact verbatim $L^1$ statement of Theorem 4.9 (`th4`,
   `main.tex:468-475`),
   $\Vert g \Vert_{M^1}^{-2} \Vert \tilde{\varsigma} \Vert_{L^1} \le
   \Vert \mathfrak{L}^{g,g}_\varsigma \Vert_{S_1} \le
   \Vert g \Vert_{M^1}^2 \Vert \varsigma \Vert_{M^1}$.
4. `berezinSymbol_unit_ell2_counterexample`: for every $n \ge 1$, sharpness of the
   $\Vert g \Vert_{M^1}^2$ factor specifically for the strengthened $M^1$-norm lower bound
   `berezinSymbol_norm_le` / `thm4_8_schatten_twoSided`.
5. `schattenClass_nonvacuity`: joint non-degenerate witness for Section 4.2.
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace Topology lp

namespace Papers.arxiv_2202_10791

open InnerProductSpace (rankOne rankOne_apply)
open TauCeti.OperatorIdealFamily (schatten gauge_traceClass schatten_one)

/-! ### 1. Berezin Symbol Construction and Pointwise Formula -/

private lemma hcTwoTwoBerezin : (2 : ℝ≥0∞).HolderConjugate 2 :=
  ENNReal.HolderConjugate.of_toReal (by simp [Real.holderConjugate_iff]; norm_num)

private structure LocOpSVD {n : ℕ} (ς : ModPhase n 1) (g : ModSpace n 1) where
  ι : Type
  e : ι → ell2 n
  f : ι → ell2 n
  σ : ι → ℝ
  he : Orthonormal ℂ e
  hf : Orthonormal ℂ f
  hσ_pos : ∀ i, 0 < σ i
  hσ_zero : Tendsto σ cofinite (𝓝 0)
  hsum : HasSum (fun i ↦ (σ i : ℂ) • rankOne ℂ (f i) (e i)) (locOp ς g g)
  hsv : ∀ k : ℕ, ((locOp ς g g).singularValue k : ℝ) = TauCeti.decreasingRearrangement σ k

private def locOpSVD {n : ℕ} (ς : ModPhase n 1) (g : ModSpace n 1) : LocOpSVD ς g := by
  have h := IsCompactOperator.exists_orthonormal_hasSum_rankOne
    (thm4_5_isCompactOperator (by simp : (1 : ℝ≥0∞) ≠ ∞) ς g g)
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose_spec.2.1,
    h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1,
    h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1,
    h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1,
    h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1,
    h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2⟩

private lemma locOpSVD_summable_and_tsum {n : ℕ} (ς : ModPhase n 1) (g : ModSpace n 1) :
    let d := locOpSVD ς g
    Summable d.σ ∧
      ∑' i : d.ι, d.σ i =
        ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge (locOp ς g g)).toReal := by
  intro d
  have hlt : (locOp ς g g).nuclearENorm < ∞ := by
    rw [← gauge_traceClass, ← schatten_one]
    exact (locOp_gauge_traceClass_le ς g g).trans_lt ENNReal.ofReal_lt_top
  have hsum_sv : Summable fun k : ℕ ↦ ((locOp ς g g).singularValue k : ℝ) :=
    NNReal.summable_coe.mpr ((ContinuousLinearMap.nuclearENorm_ne_top_iff_summable _).mp hlt.ne)
  have hnn : ∀ i, 0 ≤ d.σ i := fun i ↦ (d.hσ_pos i).le
  refine ⟨(TauCeti.summable_decreasingRearrangement_iff hnn d.hσ_zero).mp
    (hsum_sv.congr d.hsv), ?_⟩
  rw [schatten_one, gauge_traceClass, ContinuousLinearMap.nuclearENorm_def,
    ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.coe_ne_top)]
  simp_rw [ENNReal.coe_toReal, d.hsv]
  exact (TauCeti.tsum_decreasingRearrangement hnn d.hσ_zero).symm

/-- Berezin symbol $\tilde{\varsigma} \in M^1(\mathbb{Z}^n \times \mathbb{T}^n)$ of
$\mathfrak{L}^{g,g}_\varsigma$ (`main.tex:474`), constructed via its trace-class singular-value
expansion and characterized pointwise by `berezinSymbol_toPhaseFun`. -/
def berezinSymbol {n : ℕ} (ς : ModPhase n 1) (g : ModSpace n 1) : ModPhase n 1 :=
  let d := locOpSVD ς g
  have : (2 : ℝ≥0∞).HolderConjugate 2 := hcTwoTwoBerezin
  ∑' i : d.ι, (d.σ i : ℂ) •
    stftProdModPhase g g ((ModSpace.toEllP n 2).symm (d.f i)) ((ModSpace.toEllP n 2).symm (d.e i))

private lemma berezinSymbol_term_norm_le {n : ℕ} (ς : ModPhase n 1) (g : ModSpace n 1)
    (i : (locOpSVD ς g).ι) :
    have : (2 : ℝ≥0∞).HolderConjugate 2 := hcTwoTwoBerezin
    let d := locOpSVD ς g
    ‖(d.σ i : ℂ) • stftProdModPhase g g ((ModSpace.toEllP n 2).symm (d.f i))
        ((ModSpace.toEllP n 2).symm (d.e i))‖ ≤ d.σ i * ‖g‖ ^ 2 := by
  intro _ d
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (d.hσ_pos i).le]
  refine mul_le_mul_of_nonneg_left ((stftProdModPhase_norm_le _ _ _ _).trans_eq ?_) (d.hσ_pos i).le
  rw [(ModSpace.toEllP n 2).symm.norm_map, (ModSpace.toEllP n 2).symm.norm_map,
    d.hf.1 i, d.he.1 i]; ring

private lemma berezinSymbol_summable_norm {n : ℕ} (ς : ModPhase n 1) (g : ModSpace n 1) :
    have : (2 : ℝ≥0∞).HolderConjugate 2 := hcTwoTwoBerezin
    let d := locOpSVD ς g
    Summable fun i : d.ι ↦
      ‖(d.σ i : ℂ) • stftProdModPhase g g ((ModSpace.toEllP n 2).symm (d.f i))
        ((ModSpace.toEllP n 2).symm (d.e i))‖ := by
  have : (2 : ℝ≥0∞).HolderConjugate 2 := hcTwoTwoBerezin
  exact ((locOpSVD_summable_and_tsum ς g).1.mul_right (‖g‖ ^ 2)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (berezinSymbol_term_norm_le ς g)

private def toPhaseFunCLM {n : ℕ} (z : Lat n × Torus n) : ModPhase n 1 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun η ↦ ModPhase.toPhaseFun η z
      map_add' := fun η₁ η₂ ↦ ModPhase.toPhaseFun_add η₁ η₂ z
      map_smul' := fun c η ↦ by simp [ModPhase.toPhaseFun_smul] }
    1 fun η ↦ by simpa [one_mul] using ModPhase.norm_toPhaseFun_le η z

/-- Exact $M^1$ upper bound for the Berezin symbol:
$\Vert \tilde{\varsigma} \Vert_{M^1} \le
\Vert g \Vert_{M^1}^2 \Vert \mathfrak{L}^{g,g}_\varsigma \Vert_{S_1}$ (`main.tex:506`). -/
theorem berezinSymbol_norm_le {n : ℕ} (ς : ModPhase n 1) (g : ModSpace n 1) :
    ‖berezinSymbol ς g‖ ≤
      ‖g‖ ^ 2 * ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge (locOp ς g g)).toReal := by
  have : (2 : ℝ≥0∞).HolderConjugate 2 := hcTwoTwoBerezin
  let d := locOpSVD ς g
  have hsum_σ := (locOpSVD_summable_and_tsum ς g).1
  rw [berezinSymbol]
  calc ‖∑' i : d.ι, (d.σ i : ℂ) • stftProdModPhase g g ((ModSpace.toEllP n 2).symm (d.f i))
          ((ModSpace.toEllP n 2).symm (d.e i))‖
      ≤ ∑' i : d.ι, ‖(d.σ i : ℂ) • stftProdModPhase g g ((ModSpace.toEllP n 2).symm (d.f i))
          ((ModSpace.toEllP n 2).symm (d.e i))‖ :=
        norm_tsum_le_tsum_norm (berezinSymbol_summable_norm ς g)
    _ ≤ ∑' i : d.ι, d.σ i * ‖g‖ ^ 2 :=
        (berezinSymbol_summable_norm ς g).tsum_le_tsum (berezinSymbol_term_norm_le ς g)
          (hsum_σ.mul_right _)
    _ = ‖g‖ ^ 2 * ((schatten ℂ 1 le_rfl).gauge (locOp ς g g)).toReal := by
        rw [tsum_mul_right, (locOpSVD_summable_and_tsum ς g).2, mul_comm]

/-- Pointwise characterization of the Berezin symbol (`main.tex:474`):
$\tilde{\varsigma}(m, w) = \langle \mathfrak{L}^{g,g}_\varsigma (M_w T_m g), M_w T_m g \rangle$
(in Mathlib's conjugate-linear-first inner product convention). -/
theorem berezinSymbol_toPhaseFun {n : ℕ} (ς : ModPhase n 1) (g : ModSpace n 1)
    (m : Lat n) (w : Torus n) :
    ModPhase.toPhaseFun (berezinSymbol ς g) (m, w) =
      ⟪modOp w (transOp m (m1ToEll2 n g)),
        locOp ς g g (modOp w (transOp m (m1ToEll2 n g)))⟫_ℂ := by
  have : (2 : ℝ≥0∞).HolderConjugate 2 := hcTwoTwoBerezin
  let d := locOpSVD ς g
  let x : ell2 n := modOp w (transOp m (m1ToEll2 n g))
  have hhas_b : HasSum (fun i : d.ι ↦ (d.σ i : ℂ) •
      stftProdModPhase g g ((ModSpace.toEllP n 2).symm (d.f i))
        ((ModSpace.toEllP n 2).symm (d.e i))) (berezinSymbol ς g) := by
    rw [berezinSymbol]; exact (berezinSymbol_summable_norm ς g).of_norm.hasSum
  have h1 := hhas_b.mapL (toPhaseFunCLM (m, w))
  have h2 := d.hsum.mapL ((innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ (ell2 n) x))
  have hst : ∀ v : ell2 n,
      stftFun (⇑(ModSpace.toEllP n 1 g)) (⇑(ModSpace.toEllP n 2 ((ModSpace.toEllP n 2).symm v)))
        (m, w) = ⟪x, v⟫_ℂ := fun v ↦ by
    rw [LinearIsometryEquiv.apply_symm_apply, ← stftFun_ell2_eq_inner (m1ToEll2 n g) v m w,
      stftFun_def, stftFun_def]
    exact tsum_congr fun k ↦ by simp only [modFun_apply, transFun_apply, m1ToEll2_apply]
  exact (h1.congr_fun fun i ↦ by
    change (innerSL ℂ x) (((d.σ i : ℂ) • rankOne ℂ (d.f i) (d.e i)) x) =
      ModPhase.toPhaseFun ((d.σ i : ℂ) • stftProdModPhase g g
        ((ModSpace.toEllP n 2).symm (d.f i)) ((ModSpace.toEllP n 2).symm (d.e i))) (m, w)
    rw [ModPhase.toPhaseFun_smul, stftProdModPhase_toPhaseFun, hst (d.f i), hst (d.e i),
      inner_conj_symm, innerSL_apply_apply, smul_apply, rankOne_apply, inner_smul_right,
      inner_smul_right]; ring).unique h2

/-! ### 2. Theorem 4.9 (`th4`, `main.tex:468-508`) -/

/-- **Theorem 4.9** (`th4`, `main.tex:468-508`, strengthened $M^1$-norm version): for
$\varsigma \in M^1(\mathbb{Z}^n \times \mathbb{T}^n)$ and nonzero $g \in M^1(\mathbb{Z}^n)$,
$\mathfrak{L}^{g,g}_\varsigma \in S_1$ satisfies the strengthened two-sided estimate with
$M^1$-norm lower bound
$\Vert g \Vert_{M^1}^{-2} \Vert \tilde{\varsigma} \Vert_{M^1} \le
\Vert \mathfrak{L}^{g,g}_\varsigma \Vert_{S_1} \le
\Vert g \Vert_{M^1}^2 \Vert \varsigma \Vert_{M^1}$. -/
theorem thm4_8_schatten_twoSided {n : ℕ} (ς : ModPhase n 1) {g : ModSpace n 1} (hg : g ≠ 0) :
    TauCeti.IsSchatten 1 le_rfl (locOp ς g g) ∧
      (‖g‖ ^ 2)⁻¹ * ‖berezinSymbol ς g‖ ≤
        ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge (locOp ς g g)).toReal ∧
      ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge (locOp ς g g)).toReal ≤
        ‖g‖ ^ 2 * ‖ς‖ := by
  have hg2_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  refine ⟨locOp_mem_traceClass ς g g, ?_,
    (locOp_gauge_traceClass_toReal_le ς g g).trans_eq (by ring)⟩
  rw [inv_mul_le_iff₀ hg2_pos]
  exact berezinSymbol_norm_le ς g

/-- **Theorem 4.9** (`th4`, `main.tex:468-475`, verbatim $L^1(\mathbb{Z}^n \times \mathbb{T}^n)$
statement): for $\varsigma \in M^1(\mathbb{Z}^n \times \mathbb{T}^n)$ and nonzero
$g \in M^1(\mathbb{Z}^n)$, $\mathfrak{L}^{g,g}_\varsigma \in S_1$ and
$\Vert g \Vert_{M^1}^{-2} \Vert \tilde{\varsigma} \Vert_{L^1(\mathbb{Z}^n \times \mathbb{T}^n)}
\le \Vert \mathfrak{L}^{g,g}_\varsigma \Vert_{S_1} \le
\Vert g \Vert_{M^1}^2 \Vert \varsigma \Vert_{M^1(\mathbb{Z}^n \times \mathbb{T}^n)}$.
By `berezinSymbol_toPhaseFun` and `ModPhase.toPhaseLpOne_ae`, `(berezinSymbol ς g).toPhaseLpOne`
is identified a.e. with
$(m, w) \mapsto \langle M_w T_m g, \mathfrak{L}^{g,g}_\varsigma (M_w T_m g) \rangle_{\mathbb{C}}$.
-/
theorem thm4_9_schatten_twoSided {n : ℕ} (ς : ModPhase n 1) {g : ModSpace n 1} (hg : g ≠ 0) :
    TauCeti.IsSchatten 1 le_rfl (locOp ς g g) ∧
      (‖g‖ ^ 2)⁻¹ * ‖(berezinSymbol ς g).toPhaseLpOne‖ ≤
        ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge (locOp ς g g)).toReal ∧
      ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge (locOp ς g g)).toReal ≤
        ‖g‖ ^ 2 * ‖ς‖ := by
  obtain ⟨hsc, hlo, hhi⟩ := thm4_8_schatten_twoSided ς hg
  have hg2_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  refine ⟨hsc, ?_, hhi⟩
  rw [inv_mul_le_iff₀ hg2_pos] at hlo ⊢
  exact (ModPhase.norm_toPhaseLpOne_le (berezinSymbol ς g)).trans hlo

/-! ### 3. Sharpness Counterexample for Unit $\ell^2$-Window -/

private lemma integral_mFourier_const_mul {n : ℕ} (a : ℂ) (k : Lat n) :
    (∫ w : Torus n, a * UnitAddTorus.mFourier k w) = if k = 0 then a else 0 := by
  rw [integral_const_mul, integral_mFourier_eq_ite k]
  rcases eq_or_ne k 0 with rfl | hk
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hk), ite_eq_right_of_eq_false _ _ (eq_false hk),
      mul_zero]

private lemma integrable_mFourier_const_mul {n : ℕ} (a : ℂ) (k : Lat n) :
    Integrable (fun w : Torus n ↦ a * UnitAddTorus.mFourier k w) (volume : Measure (Torus n)) :=
  (continuous_const.mul (UnitAddTorus.mFourier k).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma integral_three_mFourier_terms {n : ℕ} (a₀ a₁ a₂ : ℂ) (k₀ k₁ k₂ : Lat n) :
    (∫ w : Torus n, a₀ * UnitAddTorus.mFourier k₀ w + a₁ * UnitAddTorus.mFourier k₁ w +
        a₂ * UnitAddTorus.mFourier k₂ w) =
      (if k₀ = 0 then a₀ else 0) + (if k₁ = 0 then a₁ else 0) + (if k₂ = 0 then a₂ else 0) := by
  have h01 : Integrable (fun w : Torus n ↦
      a₀ * UnitAddTorus.mFourier k₀ w + a₁ * UnitAddTorus.mFourier k₁ w) :=
    (integrable_mFourier_const_mul a₀ k₀).add (integrable_mFourier_const_mul a₁ k₁)
  rw [integral_add h01 (integrable_mFourier_const_mul a₂ k₂),
    integral_add (integrable_mFourier_const_mul a₀ k₀) (integrable_mFourier_const_mul a₁ k₁),
    integral_mFourier_const_mul, integral_mFourier_const_mul, integral_mFourier_const_mul]

private lemma integral_five_mFourier_terms {n : ℕ} (a₀ a₁ a₂ a₃ a₄ : ℂ) (k₀ k₁ k₂ k₃ k₄ : Lat n) :
    (∫ w : Torus n, a₀ * UnitAddTorus.mFourier k₀ w + a₁ * UnitAddTorus.mFourier k₁ w +
        a₂ * UnitAddTorus.mFourier k₂ w + a₃ * UnitAddTorus.mFourier k₃ w +
        a₄ * UnitAddTorus.mFourier k₄ w) =
      (if k₀ = 0 then a₀ else 0) + (if k₁ = 0 then a₁ else 0) + (if k₂ = 0 then a₂ else 0) +
        (if k₃ = 0 then a₃ else 0) + (if k₄ = 0 then a₄ else 0) := by
  have h012 : Integrable (fun w : Torus n ↦ a₀ * UnitAddTorus.mFourier k₀ w +
      a₁ * UnitAddTorus.mFourier k₁ w + a₂ * UnitAddTorus.mFourier k₂ w) :=
    ((integrable_mFourier_const_mul a₀ k₀).add (integrable_mFourier_const_mul a₁ k₁)).add
      (integrable_mFourier_const_mul a₂ k₂)
  have h0123 : Integrable (fun w : Torus n ↦ a₀ * UnitAddTorus.mFourier k₀ w +
      a₁ * UnitAddTorus.mFourier k₁ w + a₂ * UnitAddTorus.mFourier k₂ w +
      a₃ * UnitAddTorus.mFourier k₃ w) :=
    h012.add (integrable_mFourier_const_mul a₃ k₃)
  rw [integral_add h0123 (integrable_mFourier_const_mul a₄ k₄),
    integral_add h012 (integrable_mFourier_const_mul a₃ k₃), integral_three_mFourier_terms,
    integral_mFourier_const_mul, integral_mFourier_const_mul]

/-- **Sharpness of the $\Vert g \Vert_{M^1}^2$ factor in the strengthened $M^1$-norm bound
`berezinSymbol_norm_le` / `thm4_8_schatten_twoSided`** (Theorem 4.9, `th4`, `main.tex:468-475`):
for every $n \ge 1$, there exist $\varsigma \in M^1(\mathbb{Z}^n \times \mathbb{T}^n)$ and
$g \in M^1(\mathbb{Z}^n)$ with $\Vert g \Vert_{\ell^2} = 1$ such that
$\Vert \mathfrak{L}^{g,g}_\varsigma \Vert_{S_1} < \Vert \tilde{\varsigma} \Vert_{M^1}$.
(By contrast, for the verbatim $L^1(\mathbb{Z}^n \times \mathbb{T}^n)$ lower bound in
`thm4_9_schatten_twoSided`, $\Vert \tilde{\varsigma} \Vert_{L^1} \le
\Vert g \Vert_{\ell^2}^2 \Vert \mathfrak{L}^{g,g}_\varsigma \Vert_{S_1}$ holds unconditionally.) -/
theorem berezinSymbol_unit_ell2_counterexample {n : ℕ} (hn : 1 ≤ n) :
    ∃ (ς : ModPhase n 1) (g : ModSpace n 1),
      ‖m1ToEll2 n g‖ = 1 ∧
        ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge (locOp ς g g)).toReal <
          ‖berezinSymbol ς g‖ := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e₁ : Lat n := fun i ↦ if i.val = 0 then (1 : ℤ) else 0
  have hne : ∀ {a b : Lat n}, a i₀ ≠ b i₀ → a ≠ b := fun h hab ↦ h (congrFun hab i₀)
  have he₁_ne0 : e₁ ≠ 0 := hne (by simp [e₁, i₀])
  have hne₁_ne0 : -e₁ ≠ 0 := hne (by simp [e₁, i₀])
  have hne₁_ne_e₁ : -e₁ ≠ e₁ := hne (by simp [e₁, i₀])
  have h2e₁_ne0 : e₁ + e₁ ≠ 0 := hne (by simp [e₁, i₀])
  have h2e₁_ne_e₁ : e₁ + e₁ ≠ e₁ := hne (by simp [e₁, i₀])
  have hn2e₁_ne0 : -e₁ + -e₁ ≠ 0 := hne (by simp [e₁, i₀])
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc_pos : 0 < c := by positivity
  have hc_sq : c ^ 2 = (2 : ℝ)⁻¹ := by
    dsimp only [c]; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcC_sq : (c : ℂ) * (c : ℂ) = (2⁻¹ : ℂ) := by
    rw [← sq, ← Complex.ofReal_pow, hc_sq]; norm_num
  let g : ModSpace n 1 := (c : ℂ) • (modSpaceSingle n 1 0 + modSpaceSingle n 1 e₁)
  let u : ell2 n := m1ToEll2 n g
  have hu_apply : ∀ k : Lat n, u k =
      (c : ℂ) * ((if k = 0 then (1 : ℂ) else 0) + (if k = e₁ then (1 : ℂ) else 0)) := fun k ↦ by
    dsimp only [u, g]; rw [m1ToEll2_apply, map_smul, map_add, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, lp.coeFn_add, Pi.add_apply, modSpaceSingle_toEllP, modSpaceSingle_toEllP]
  have hu0 : u 0 = (c : ℂ) := by
    rw [hu_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl),
      ite_eq_right_of_eq_false _ _ (eq_false he₁_ne0.symm), add_zero, mul_one]
  have hue₁ : u e₁ = (c : ℂ) := by
    rw [hu_apply, ite_eq_right_of_eq_false _ _ (eq_false he₁_ne0),
      ite_eq_left_of_eq_true _ _ (eq_true rfl), zero_add, mul_one]
  have hu_other : ∀ k : Lat n, k ≠ 0 → k ≠ e₁ → u k = 0 := fun k h0 h1 ↦ by
    rw [hu_apply, ite_eq_right_of_eq_false _ _ (eq_false h0),
      ite_eq_right_of_eq_false _ _ (eq_false h1), add_zero, mul_zero]
  have hu_norm : ‖u‖ = 1 := by
    rw [lp.norm_eq_tsum_rpow (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
    rw [tsum_eq_sum (s := ({0, e₁} : Finset (Lat n))) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hu_other k hk.1 hk.2, norm_zero, zero_pow two_ne_zero],
      Finset.sum_pair he₁_ne0.symm, hu0, hue₁, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
      hc_sq]; norm_num
  let ς : ModPhase n 1 :=
    modPhaseSingle n 1 (0, 0) + modPhaseSingle n 1 (0, e₁) + modPhaseSingle n 1 (0, -e₁)
  have hς_fun : ∀ m w, ModPhase.toPhaseFun ς (m, w) = if m = 0 then
      1 + UnitAddTorus.mFourier (-e₁) w + UnitAddTorus.mFourier e₁ w else 0 := fun m w ↦ by
    dsimp only [ς]; rw [ModPhase.toPhaseFun_add, ModPhase.toPhaseFun_add,
      modPhaseSingle_toPhaseFun, modPhaseSingle_toPhaseFun, modPhaseSingle_toPhaseFun]
    rcases eq_or_ne m 0 with rfl | hm
    · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl),
        ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl),
        neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.coe_one, Pi.one_apply, neg_neg]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm), ite_eq_right_of_eq_false _ _ (eq_false hm),
        ite_eq_right_of_eq_false _ _ (eq_false hm), ite_eq_right_of_eq_false _ _ (eq_false hm),
        add_zero, add_zero]
  have hst0 : ∀ (v : ell2 n) (w : Torus n),
      stftFun (⇑u) (⇑v) (0, w) =
        (c : ℂ) * (v 0 + v e₁ * UnitAddTorus.mFourier (-e₁) w) := fun v w ↦ by
    rw [stftFun_apply, tsum_eq_sum (s := ({0, e₁} : Finset (Lat n))) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [sub_zero, hu_other k hk.1 hk.2, map_zero, mul_zero, zero_mul],
      Finset.sum_pair he₁_ne0.symm, sub_zero, sub_zero, hu0, hue₁, Complex.conj_ofReal, neg_zero,
      UnitAddTorus.mFourier_zero, ContinuousMap.coe_one, Pi.one_apply]; ring
  have hinner_u : ∀ v : ell2 n, ⟪u, v⟫_ℂ = (c : ℂ) * (v 0 + v e₁) := fun v ↦ by
    rw [lp.inner_eq_tsum, tsum_eq_sum (s := ({0, e₁} : Finset (Lat n))) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp only [RCLike.inner_apply]; rw [hu_other k hk.1 hk.2, map_zero, mul_zero],
      Finset.sum_pair he₁_ne0.symm]
    simp only [RCLike.inner_apply]; rw [hu0, hue₁, Complex.conj_ofReal]; ring
  have hop : locOp ς g g = rankOne ℂ u u := by
    refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun h ↦ ?_
    rw [locOp_inner_M1, tsum_eq_single (0 : Lat n)]
    · have hexp : (fun w : Torus n ↦ ModPhase.toPhaseFun ς (0, w) * stftFun (⇑u) (⇑f) (0, w) *
          conj (stftFun (⇑u) (⇑h) (0, w))) = fun w ↦
          ((c : ℂ) * (f 0 + f e₁) * ((c : ℂ) * (conj (h 0) + conj (h e₁)))) *
            UnitAddTorus.mFourier 0 w +
          ((c : ℂ) ^ 2 * (f 0 * conj (h 0) + f e₁ * conj (h e₁) + f 0 * conj (h e₁))) *
            UnitAddTorus.mFourier e₁ w +
          ((c : ℂ) ^ 2 * (f 0 * conj (h 0) + f e₁ * conj (h e₁) + f e₁ * conj (h 0))) *
            UnitAddTorus.mFourier (-e₁) w +
          ((c : ℂ) ^ 2 * (f 0 * conj (h e₁))) * UnitAddTorus.mFourier (e₁ + e₁) w +
          ((c : ℂ) ^ 2 * (f e₁ * conj (h 0))) * UnitAddTorus.mFourier (-e₁ + -e₁) w := by
        funext w
        have hm1 : UnitAddTorus.mFourier e₁ w * UnitAddTorus.mFourier (-e₁) w = 1 := by
          rw [← UnitAddTorus.mFourier_add, add_neg_cancel, UnitAddTorus.mFourier_zero,
            ContinuousMap.coe_one, Pi.one_apply]
        have hm2 : UnitAddTorus.mFourier (e₁ + e₁) w =
            UnitAddTorus.mFourier e₁ w * UnitAddTorus.mFourier e₁ w := UnitAddTorus.mFourier_add
        have hm3 : UnitAddTorus.mFourier (-e₁ + -e₁) w =
            UnitAddTorus.mFourier (-e₁) w * UnitAddTorus.mFourier (-e₁) w :=
          UnitAddTorus.mFourier_add
        rw [hς_fun, ite_eq_left_of_eq_true _ _ (eq_true rfl), hst0 f w, hst0 h w, map_mul,
          Complex.conj_ofReal, map_add, map_mul, conj_mFourier, neg_neg,
          UnitAddTorus.mFourier_zero, ContinuousMap.coe_one, Pi.one_apply, hm2, hm3]
        linear_combination (c : ℂ) ^ 2 * (f e₁ * conj (h e₁) *
          (1 + UnitAddTorus.mFourier (-e₁) w + UnitAddTorus.mFourier e₁ w) +
          f 0 * conj (h e₁) + f e₁ * conj (h 0)) * hm1
      rw [show (fun w : Torus n ↦ ModPhase.toPhaseFun ς (0, w) *
          stftFun (⇑(m1ToEll2 n g)) (⇑f) (0, w) *
          conj (stftFun (⇑(m1ToEll2 n g)) (⇑h) (0, w))) = _ from hexp,
        integral_five_mFourier_terms, ite_eq_left_of_eq_true _ _ (eq_true rfl),
        ite_eq_right_of_eq_false _ _ (eq_false he₁_ne0),
        ite_eq_right_of_eq_false _ _ (eq_false hne₁_ne0),
        ite_eq_right_of_eq_false _ _ (eq_false h2e₁_ne0),
        ite_eq_right_of_eq_false _ _ (eq_false hn2e₁_ne0),
        add_zero, add_zero, add_zero, add_zero, rankOne_apply, inner_smul_right,
        ← inner_conj_symm h u, hinner_u f, hinner_u h, map_mul, Complex.conj_ofReal, map_add]
    · intro m hm
      rw [show (fun w : Torus n ↦ ModPhase.toPhaseFun ς (m, w) *
          stftFun (⇑(m1ToEll2 n g)) (⇑f) (m, w) *
          conj (stftFun (⇑(m1ToEll2 n g)) (⇑h) (m, w))) = fun _ ↦ 0 from funext fun w ↦ by
        rw [hς_fun, ite_eq_right_of_eq_false _ _ (eq_false hm), zero_mul, zero_mul], integral_zero]
  have hgauge : ((schatten ℂ 1 le_rfl).gauge (locOp ς g g)).toReal = 1 := by
    have hsm : rankOne ℂ u u = (innerSL ℂ u).smulRight u := by
      ext x; rw [rankOne_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    rw [hop, hsm, TauCeti.gauge_schatten_smulRight 1 le_rfl, ← ofReal_norm, hu_norm,
      ENNReal.ofReal_one, one_mul, ENNReal.toReal_one]
  have hber_eq : ∀ m w, ModPhase.toPhaseFun (berezinSymbol ς g) (m, w) =
      stftFun (⇑u) (⇑u) (m, w) * conj (stftFun (⇑u) (⇑u) (m, w)) := fun m w ↦ by
    rw [berezinSymbol_toPhaseFun, hop, rankOne_apply, inner_smul_right, ← inner_conj_symm,
      ← stftFun_ell2_eq_inner (m1ToEll2 n g) u m w, mul_comm]
  have hst_m : ∀ (m : Lat n) (w : Torus n), stftFun (⇑u) (⇑u) (m, w) =
      (c : ℂ) * conj (u (-m)) + (c : ℂ) * conj (u (e₁ - m)) * UnitAddTorus.mFourier (-e₁) w :=
    fun m w ↦ by
      rw [stftFun_apply, tsum_eq_sum (s := ({0, e₁} : Finset (Lat n))) fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [hu_other k hk.1 hk.2, zero_mul, zero_mul],
        Finset.sum_pair he₁_ne0.symm, hu0, hue₁, zero_sub, neg_zero, UnitAddTorus.mFourier_zero,
        ContinuousMap.coe_one, Pi.one_apply, mul_one]
  have hconj2 : conj (2⁻¹ : ℂ) = 2⁻¹ := by simp only [map_inv₀, map_ofNat]
  have hber_0 : ∀ w : Torus n, ModPhase.toPhaseFun (berezinSymbol ς g) (0, w) =
      (2⁻¹ : ℂ) * UnitAddTorus.mFourier 0 w + (4⁻¹ : ℂ) * UnitAddTorus.mFourier e₁ w +
        (4⁻¹ : ℂ) * UnitAddTorus.mFourier (-e₁) w := fun w ↦ by
    have hm1 : UnitAddTorus.mFourier (-e₁) w * UnitAddTorus.mFourier e₁ w = 1 := by
      rw [← UnitAddTorus.mFourier_add, neg_add_cancel, UnitAddTorus.mFourier_zero,
        ContinuousMap.coe_one, Pi.one_apply]
    rw [hber_eq, hst_m, neg_zero, sub_zero, hu0, hue₁, Complex.conj_ofReal, hcC_sq,
      map_add, map_mul, conj_mFourier, neg_neg, hconj2,
      UnitAddTorus.mFourier_zero, ContinuousMap.coe_one, Pi.one_apply]
    linear_combination (4⁻¹ : ℂ) * hm1
  have hber_e₁ : ∀ w : Torus n, ModPhase.toPhaseFun (berezinSymbol ς g) (e₁, w) = (4⁻¹ : ℂ) :=
    fun w ↦ by
      have hm1 : UnitAddTorus.mFourier (-e₁) w * UnitAddTorus.mFourier e₁ w = 1 := by
        rw [← UnitAddTorus.mFourier_add, neg_add_cancel, UnitAddTorus.mFourier_zero,
          ContinuousMap.coe_one, Pi.one_apply]
      rw [hber_eq, hst_m, sub_self, hu_other (-e₁) hne₁_ne0 hne₁_ne_e₁, hu0, map_zero, mul_zero,
        zero_add, Complex.conj_ofReal, hcC_sq, map_mul, conj_mFourier, neg_neg, hconj2]
      linear_combination (4⁻¹ : ℂ) * hm1
  have hber_ne₁ : ∀ w : Torus n, ModPhase.toPhaseFun (berezinSymbol ς g) (-e₁, w) = (4⁻¹ : ℂ) :=
    fun w ↦ by
      rw [hber_eq, hst_m, neg_neg, sub_neg_eq_add, hu_other (e₁ + e₁) h2e₁_ne0 h2e₁_ne_e₁,
        hue₁, map_zero, mul_zero, zero_mul, add_zero, Complex.conj_ofReal, hcC_sq, hconj2]
      norm_num
  have hcoeff0 : ∀ r : Lat n, ModPhase.toEllP n 1 (berezinSymbol ς g) (0, r) =
      (if r = 0 then (2⁻¹ : ℂ) else 0) + (if e₁ + r = 0 then (4⁻¹ : ℂ) else 0) +
        (if -e₁ + r = 0 then (4⁻¹ : ℂ) else 0) := fun r ↦ by
    rw [← ModPhase.integral_toPhaseFun_mul_mFourier]
    rw [show (fun w : Torus n ↦ ModPhase.toPhaseFun (berezinSymbol ς g) (0, w) *
        UnitAddTorus.mFourier r w) = fun w ↦
        (2⁻¹ : ℂ) * UnitAddTorus.mFourier r w + (4⁻¹ : ℂ) * UnitAddTorus.mFourier (e₁ + r) w +
          (4⁻¹ : ℂ) * UnitAddTorus.mFourier (-e₁ + r) w from funext fun w ↦ by
      rw [hber_0 w, UnitAddTorus.mFourier_zero, ContinuousMap.coe_one, Pi.one_apply,
        UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_add]; ring]
    exact integral_three_mFourier_terms _ _ _ _ _ _
  have hc00 : ModPhase.toEllP n 1 (berezinSymbol ς g) (0, 0) = (2⁻¹ : ℂ) := by
    rw [hcoeff0, add_zero, add_zero, ite_eq_left_of_eq_true _ _ (eq_true rfl),
      ite_eq_right_of_eq_false _ _ (eq_false he₁_ne0),
      ite_eq_right_of_eq_false _ _ (eq_false hne₁_ne0), add_zero, add_zero]
  have hc01 : ModPhase.toEllP n 1 (berezinSymbol ς g) (0, e₁) = (4⁻¹ : ℂ) := by
    rw [hcoeff0, neg_add_cancel, ite_eq_right_of_eq_false _ _ (eq_false he₁_ne0),
      ite_eq_right_of_eq_false _ _ (eq_false h2e₁_ne0),
      ite_eq_left_of_eq_true _ _ (eq_true rfl), zero_add, zero_add]
  have hc0n1 : ModPhase.toEllP n 1 (berezinSymbol ς g) (0, -e₁) = (4⁻¹ : ℂ) := by
    rw [hcoeff0, add_neg_cancel, ite_eq_right_of_eq_false _ _ (eq_false hne₁_ne0),
      ite_eq_left_of_eq_true _ _ (eq_true rfl),
      ite_eq_right_of_eq_false _ _ (eq_false hn2e₁_ne0), zero_add, add_zero]
  have hc10 : ModPhase.toEllP n 1 (berezinSymbol ς g) (e₁, 0) = (4⁻¹ : ℂ) := by
    rw [← ModPhase.integral_toPhaseFun_mul_mFourier]
    rw [show (fun w : Torus n ↦ ModPhase.toPhaseFun (berezinSymbol ς g) (e₁, w) *
        UnitAddTorus.mFourier (0 : Lat n) w) = fun _ ↦ (4⁻¹ : ℂ) from funext fun w ↦ by
      rw [hber_e₁ w, UnitAddTorus.mFourier_zero, ContinuousMap.coe_one, Pi.one_apply, mul_one],
      integral_const, Measure.real_def, MeasureTheory.measure_univ, ENNReal.toReal_one, one_smul]
  have hcn10 : ModPhase.toEllP n 1 (berezinSymbol ς g) (-e₁, 0) = (4⁻¹ : ℂ) := by
    rw [← ModPhase.integral_toPhaseFun_mul_mFourier]
    rw [show (fun w : Torus n ↦ ModPhase.toPhaseFun (berezinSymbol ς g) (-e₁, w) *
        UnitAddTorus.mFourier (0 : Lat n) w) = fun _ ↦ (4⁻¹ : ℂ) from funext fun w ↦ by
      rw [hber_ne₁ w, UnitAddTorus.mFourier_zero, ContinuousMap.coe_one, Pi.one_apply, mul_one],
      integral_const, Measure.real_def, MeasureTheory.measure_univ, ENNReal.toReal_one, one_smul]
  let S : Finset (Lat n × Lat n) := {(0, 0), (0, e₁), (0, -e₁), (e₁, 0), (-e₁, 0)}
  have hS_le : ∑ q ∈ S, ‖ModPhase.toEllP n 1 (berezinSymbol ς g) q‖ ≤ ‖berezinSymbol ς g‖ := by
    have hnorm : ‖berezinSymbol ς g‖ =
        ∑' q : Lat n × Lat n, ‖ModPhase.toEllP n 1 (berezinSymbol ς g) q‖ := by
      rw [← (ModPhase.toEllP n 1).norm_map, lp.norm_eq_tsum_rpow one_pos]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
    rw [hnorm]
    exact (berezinSymbol ς g).toPhaseFun_summable_prod.sum_le_tsum S fun _ _ ↦ norm_nonneg _
  have hS_val : ∑ q ∈ S, ‖ModPhase.toEllP n 1 (berezinSymbol ς g) q‖ = (3 / 2 : ℝ) := by
    dsimp only [S]
    rw [Finset.sum_insert (by simp [he₁_ne0.symm, hne₁_ne0.symm]),
      Finset.sum_insert (by simp [he₁_ne0, hne₁_ne_e₁.symm, hne₁_ne0.symm]),
      Finset.sum_insert (by simp [he₁_ne0.symm, hne₁_ne0.symm]),
      Finset.sum_pair (by simp [hne₁_ne_e₁.symm]), hc00, hc01, hc0n1, hc10, hcn10]
    norm_num
  exact ⟨ς, g, hu_norm, by rw [hgauge]; linarith⟩

/-! ### 4. Joint Non-Vacuity for Section 4.2 -/

/-- Joint non-vacuity witness for positivity, Proposition 4.7 (`pro3`), Theorem 4.8
(`thm4_8_locOp_schatten` / `locOp_schatten_Mp`), and Theorem 4.9 (`th4`,
`thm4_9_schatten_twoSided` / `thm4_8_schatten_twoSided`) on concrete nonzero symbols and
windows. -/
theorem schattenClass_nonvacuity (n : ℕ) :
    ∃ (ς : ModPhase n 1) (g : ModSpace n 1),
      g ≠ 0 ∧ locOp ς g g ≠ 0 ∧ (locOp ς g g).IsPositive ∧
        TauCeti.IsSchatten 1 le_rfl (locOp ς g g) ∧
        (‖g‖ ^ 2)⁻¹ * ‖berezinSymbol ς g‖ ≤
          ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge (locOp ς g g)).toReal ∧
        ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge (locOp ς g g)).toReal ≤
          ‖g‖ ^ 2 * ‖ς‖ := by
  let ς := modPhaseSingle n 1 (0, 0)
  let g := modSpaceSingle n 1 0
  have hg_ne : g ≠ 0 := by
    intro h; have h1 : ‖g‖ = 1 := norm_modSpaceSingle n 1 0
    rw [h, norm_zero] at h1; norm_num at h1
  have hre : ∀ z : Lat n × Torus n, 0 ≤ (ModPhase.toPhaseFun ς z).re := fun ⟨m, w⟩ ↦ by
    rw [modPhaseSingle_toPhaseFun]
    rcases eq_or_ne m 0 with rfl | hm
    · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), neg_zero, UnitAddTorus.mFourier_zero,
        ContinuousMap.coe_one, Pi.one_apply, Complex.one_re]; norm_num
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm), Complex.zero_re]
  have him : ∀ z : Lat n × Torus n, (ModPhase.toPhaseFun ς z).im = 0 := fun ⟨m, w⟩ ↦ by
    rw [modPhaseSingle_toPhaseFun]
    rcases eq_or_ne m 0 with rfl | hm
    · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), neg_zero, UnitAddTorus.mFourier_zero,
        ContinuousMap.coe_one, Pi.one_apply, Complex.one_im]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm), Complex.zero_im]
  have hop_ne : locOp ς g g ≠ 0 := by
    intro h0
    let u := m1ToEll2 n g
    have hin : ⟪u, locOp ς g g u⟫_ℂ = 0 := by rw [h0, zero_apply, inner_zero_right]
    have hval : ⟪u, locOp ς g g u⟫_ℂ = 1 := by
      have hst : ∀ w : Torus n, stftFun (⇑u) (⇑u) (0, w) = 1 := fun w ↦ by
        rw [stftFun_apply, tsum_eq_single (0 : Lat n) fun k hk ↦ by
          dsimp only [u, g]; rw [m1ToEll2_apply, modSpaceSingle_toEllP,
            ite_eq_right_of_eq_false _ _ (eq_false hk), zero_mul, zero_mul]]
        dsimp only [u, g]; rw [sub_zero, m1ToEll2_apply, modSpaceSingle_toEllP,
          ite_eq_left_of_eq_true _ _ (eq_true rfl), map_one, one_mul, neg_zero,
          UnitAddTorus.mFourier_zero, ContinuousMap.coe_one, Pi.one_apply, mul_one]
      rw [locOp_inner_M1, tsum_eq_single (0 : Lat n)]
      · rw [show (fun w : Torus n ↦ ModPhase.toPhaseFun ς (0, w) * stftFun (⇑u) (⇑u) (0, w) *
            conj (stftFun (⇑u) (⇑u) (0, w))) = fun _ ↦ (1 : ℂ) from funext fun w ↦ by
          rw [modPhaseSingle_toPhaseFun, ite_eq_left_of_eq_true _ _ (eq_true rfl), neg_zero,
            UnitAddTorus.mFourier_zero, ContinuousMap.coe_one, Pi.one_apply, hst w, map_one,
            one_mul, mul_one], integral_const, Measure.real_def, MeasureTheory.measure_univ,
          ENNReal.toReal_one, one_smul]
      · intro m hm; dsimp only [ς]
        simp only [modPhaseSingle_toPhaseFun, ite_eq_right_of_eq_false _ _ (eq_false hm),
          zero_mul, integral_zero]
    rw [hval] at hin; exact one_ne_zero hin
  obtain ⟨hsc, hlo, hhi⟩ := thm4_8_schatten_twoSided ς hg_ne
  exact ⟨ς, g, hg_ne, hop_ne, locOp_isPositive_of_nonneg hre him g, hsc, hlo, hhi⟩

end Papers.arxiv_2202_10791

end
