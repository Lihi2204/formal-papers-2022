module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On solutions of the distributional Bellman equation", arXiv:2202.00081 (v1),
   https://arxiv.org/abs/2202.00081. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00081.UnivariateRV
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.BorelCantelli
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Bellman Transition Matrices, Causal Series, and Thickening Estimates

Bellman transition matrices, iterated index trajectories, Euclidean norm decay bounds, almost-sure
summability and measurability of causal discounted Bellman return series, single-term tail
convergence, big-jump negligibility, tail truncation bounds, and continuity-preserving metric
thickening sequences for Gerstenberg, Neininger, and Spiegel (2022), *On solutions of the
distributional Bellman equation* (`arXiv:2202.00081v1`). All results in this module are proved in
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2202.00081».bellmanMatrix`,
  `Papers.«arxiv-2202.00081».bellmanMatrix_def`,
  `Papers.«arxiv-2202.00081».bellmanMatrix_apply`,
  `Papers.«arxiv-2202.00081».bellmanMatrixProd`,
  `Papers.«arxiv-2202.00081».bellmanMatrixProd_zero`,
  `Papers.«arxiv-2202.00081».bellmanMatrixProd_succ`,
  `Papers.«arxiv-2202.00081».bellmanIndex`,
  `Papers.«arxiv-2202.00081».bellmanIndex_zero`,
  `Papers.«arxiv-2202.00081».bellmanIndex_succ`,
  `Papers.«arxiv-2202.00081».prod_bellmanMatrix_mulVec`,
  `Papers.«arxiv-2202.00081».norm_prod_bellmanMatrix_mulVec_le`: Bellman transition matrices,
  ordered forward products, iterated index trajectories, exact matrix-vector product evaluation,
  and Euclidean $\ell^2$ contraction bounds.
- `Papers.«arxiv-2202.00081».bellmanSeries`,
  `Papers.«arxiv-2202.00081».bellmanSeries_def`,
  `Papers.«arxiv-2202.00081».bellmanTerm`,
  `Papers.«arxiv-2202.00081».ae_summable_bellmanSeries`,
  `Papers.«arxiv-2202.00081».aemeasurable_bellmanSeries`: infinite discounted Bellman return
  series, almost-sure summability via Potter bounds and Borel–Cantelli, and a.e.-measurability.
- `Papers.«arxiv-2202.00081».limsup_tail_bellmanSeries_le`,
  `Papers.«arxiv-2202.00081».tendsto_bellmanTerm_div`,
  `Papers.«arxiv-2202.00081».tendsto_pair_big_jump_div`,
  `Papers.«arxiv-2202.00081».exists_good_thickening_seq`: uniform tail truncation bounds,
  single-term multivariate regular variation limits, pairwise big-jump negligibility, and
  measure-zero-frontier inner/outer metric thickening sequences.

## Source correspondence

- `on_solutions_to_distributional_bellmann_equations_arxiv.tex`
  (`arXiv:2202.00081v1`):
  - Bellman transition matrices and causal return series: `bellmanMatrix`, `bellmanMatrixProd`,
    `bellmanIndex`, `prod_bellmanMatrix_mulVec`, `norm_prod_bellmanMatrix_mulVec_le`,
    `bellmanSeries`, `ae_summable_bellmanSeries`, `aemeasurable_bellmanSeries`.
  - Termwise limits, big-jump negligibility, tail truncation, and thickening approximations:
    `limsup_tail_bellmanSeries_le`, `tendsto_bellmanTerm_div`, `tendsto_pair_big_jump_div`,
    `exists_good_thickening_seq`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Matrix ProbabilityTheory Set WithLp
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2202_00081

/-! ### Bellman Transition Matrices, Causal Series, and Thickening Estimates -/

section BellmanSeries

/-- Bellman transition matrix $\mathbf{J}$ with entries $\mathbf{J}_{ij} = \gamma \cdot
\mathbf{1}_{\{J(i) = j\}}$. -/
def bellmanMatrix {d : ℕ} (γ : ℝ) (J : Fin d → Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of (fun i j ↦ if J i = j then γ else 0)

/-- Definitional unfolding of `bellmanMatrix`. -/
lemma bellmanMatrix_def {d : ℕ} (γ : ℝ) (J : Fin d → Fin d) :
    bellmanMatrix γ J = Matrix.of (fun i j ↦ if J i = j then γ else 0) := rfl

/-- Entrywise evaluation of `bellmanMatrix γ J`. -/
@[simp, grind =]
lemma bellmanMatrix_apply {d : ℕ} (γ : ℝ) (J : Fin d → Fin d) (i j : Fin d) :
    bellmanMatrix γ J i j = if J i = j then γ else 0 := rfl

/-- Ordered forward product $\prod_{s=0}^{t-1} \mathbf{J}^{(s)}$ of Bellman transition matrices. -/
def bellmanMatrixProd {d : ℕ} (γ : ℝ) (J_seq : ℕ → Fin d → Fin d) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 1
  | t + 1 => bellmanMatrixProd γ J_seq t * bellmanMatrix γ (J_seq t)

/-- Zeroth forward product `bellmanMatrixProd γ J_seq 0` equals the identity matrix `1`. -/
@[simp, grind =]
lemma bellmanMatrixProd_zero {d : ℕ} (γ : ℝ) (J_seq : ℕ → Fin d → Fin d) :
    bellmanMatrixProd γ J_seq 0 = 1 := rfl

/-- Inductive step for `bellmanMatrixProd γ J_seq (t + 1)`. -/
@[simp, grind =]
lemma bellmanMatrixProd_succ {d : ℕ} (γ : ℝ) (J_seq : ℕ → Fin d → Fin d) (t : ℕ) :
    bellmanMatrixProd γ J_seq (t + 1) =
      bellmanMatrixProd γ J_seq t * bellmanMatrix γ (J_seq t) := rfl

/-- Iterated index trajectory $I_{i, t}$ induced by transition maps $(J_s)_{s \in \mathbb{N}}$. -/
def bellmanIndex {d : ℕ} (J_seq : ℕ → Fin d → Fin d) : ℕ → Fin d → Fin d
  | 0, i => i
  | t + 1, i => J_seq t (bellmanIndex J_seq t i)

/-- Initial value `bellmanIndex J_seq 0 i = i`. -/
@[simp, grind =]
lemma bellmanIndex_zero {d : ℕ} (J_seq : ℕ → Fin d → Fin d) (i : Fin d) :
    bellmanIndex J_seq 0 i = i := rfl

/-- Recursive step `bellmanIndex J_seq (t + 1) i = J_seq t (bellmanIndex J_seq t i)`. -/
@[simp, grind =]
lemma bellmanIndex_succ {d : ℕ} (J_seq : ℕ → Fin d → Fin d) (t : ℕ) (i : Fin d) :
    bellmanIndex J_seq (t + 1) i = J_seq t (bellmanIndex J_seq t i) := rfl

/-- Exact formula for the action of a finite product of Bellman matrices on a vector:
$(\prod_{s=0}^{t-1} \mathbf{J}^{(s)}) v =
(\gamma^t v_{I_{i, t}})_{i \in \mathrm{Fin}\,d}$. -/
theorem prod_bellmanMatrix_mulVec {d : ℕ} (γ : ℝ) (J_seq : ℕ → Fin d → Fin d)
    (t : ℕ) (v : Fin d → ℝ) :
    bellmanMatrixProd γ J_seq t *ᵥ v = fun i ↦ γ ^ t * v (bellmanIndex J_seq t i) := by
  induction t generalizing v with
  | zero => ext i; simp
  | succ t ih =>
    rw [bellmanMatrixProd_succ, ← Matrix.mulVec_mulVec, ih]
    ext i
    simp only [bellmanIndex_succ, Matrix.mulVec, dotProduct, bellmanMatrix_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring

/-- Euclidean $\ell^2$ norm bound for a finite product of Bellman matrices acting on a vector:
$\|\mathrm{toLp}\,2\,(\prod_{s=0}^{t-1} \mathbf{J}^{(s)} v)\| \le
\sqrt{d}\,\gamma^t\,\|\mathrm{toLp}\,2\,v\|$ for $\gamma \ge 0$. -/
theorem norm_prod_bellmanMatrix_mulVec_le {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (J_seq : ℕ → Fin d → Fin d) (t : ℕ) (v : Fin d → ℝ) :
    ‖WithLp.toLp 2 (bellmanMatrixProd γ J_seq t *ᵥ v)‖ ≤
      Real.sqrt d * γ ^ t * ‖WithLp.toLp 2 v‖ := by
  have hcoord : ∀ i : Fin d,
      ‖(bellmanMatrixProd γ J_seq t *ᵥ v) i‖ ≤ γ ^ t * ‖WithLp.toLp 2 v‖ := fun i ↦ by
    rw [prod_bellmanMatrix_mulVec, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ t)]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (WithLp.toLp 2 v) _) (pow_nonneg hγ t)
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt d * γ ^ t * ‖WithLp.toLp 2 v‖)]
  refine Real.sqrt_le_sqrt ?_
  rw [PiLp.norm_sq_eq_of_L2]
  have h_nonneg : 0 ≤ γ ^ t * ‖WithLp.toLp 2 v‖ :=
    mul_nonneg (pow_nonneg hγ t) (norm_nonneg _)
  calc ∑ i : Fin d, ‖(bellmanMatrixProd γ J_seq t *ᵥ v) i‖ ^ 2
      ≤ ∑ _i : Fin d, (γ ^ t * ‖WithLp.toLp 2 v‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ sq_le_sq'
          (by linarith [norm_nonneg ((bellmanMatrixProd γ J_seq t *ᵥ v) i), h_nonneg]) (hcoord i)
    _ = (Real.sqrt d * γ ^ t * ‖WithLp.toLp 2 v‖) ^ 2 := by
        simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring

/-- Infinite discounted Bellman return series
$\mathbf{G}(\omega) = \sum_{t=0}^\infty \big(\prod_{s=0}^{t-1} \mathbf{J}^{(s)}(\omega)\big)
\mathbf{R}^{(t)}(\omega)$. -/
noncomputable def bellmanSeries {Ω : Type*} {d : ℕ} (γ : ℝ)
    (RJ : ℕ → Ω → (Fin d → ℝ) × (Fin d → Fin d)) (ω : Ω) : Fin d → ℝ :=
  ∑' t : ℕ, bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ (RJ t ω).1

/-- Definitional unfolding of `bellmanSeries`. -/
lemma bellmanSeries_def {Ω : Type*} {d : ℕ} (γ : ℝ)
    (RJ : ℕ → Ω → (Fin d → ℝ) × (Fin d → Fin d)) (ω : Ω) :
    bellmanSeries γ RJ ω =
      ∑' t : ℕ, bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ (RJ t ω).1 := rfl

/-- Single $t$-th summand $(\prod_{s=0}^{t-1} \mathbf{J}^{(s)}(\omega))\mathbf{R}^{(t)}(\omega)$
of `bellmanSeries γ RJ ω`. -/
def bellmanTerm {Ω : Type*} {d : ℕ} (γ : ℝ)
    (RJ : ℕ → Ω → (Fin d → ℝ) × (Fin d → Fin d)) (t : ℕ) (ω : Ω) : Fin d → ℝ :=
  bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ (RJ t ω).1

/-- Measurability of `bellmanMatrix γ` on finite transition maps `Fin d → Fin d`. -/
lemma measurable_bellmanMatrix {d : ℕ} (γ : ℝ) :
    Measurable (bellmanMatrix (d := d) γ) := by
  rw [Matrix.measurable_iff]; intro i j
  exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
    measurable_const measurable_const

/-- Measurability of pointwise matrix multiplication `fun x ↦ f x * g x`. -/
lemma measurable_matrix_mul {d : ℕ} {α : Type*} [MeasurableSpace α]
    {f g : α → Matrix (Fin d) (Fin d) ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f x * g x) :=
  Matrix.measurable_iff.mpr fun i j ↦ Finset.measurable_sum Finset.univ fun k _ ↦
    ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hf)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hg))

/-- Measurability of pointwise matrix-vector action `fun x ↦ M x *ᵥ v x`. -/
lemma measurable_mulVec {d : ℕ} {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Fin d) (Fin d) ℝ} {v : α → Fin d → ℝ}
    (hM : Measurable M) (hv : Measurable v) : Measurable (fun x ↦ M x *ᵥ v x) :=
  measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hM)).mul
      ((measurable_pi_apply j).comp hv)

/-- Almost-everywhere measurability of the finite Bellman transition matrix product
`fun ω ↦ bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t`. -/
lemma aemeasurable_bellmanProdMat {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} (γ : ℝ) {RJ : ℕ → Ω → (Fin d → ℝ) × (Fin d → Fin d)}
    (hMeas : ∀ s, AEMeasurable (RJ s) P) (t : ℕ) :
    AEMeasurable (fun ω ↦ bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t) P := by
  induction t with
  | zero => simp only [bellmanMatrixProd_zero]; exact aemeasurable_const
  | succ t ih =>
    simp only [bellmanMatrixProd_succ]
    exact (measurable_matrix_mul measurable_fst measurable_snd).comp_aemeasurable
      (ih.prodMk ((measurable_bellmanMatrix γ).comp_aemeasurable
        (measurable_snd.comp_aemeasurable (hMeas t))))

/-- Almost-everywhere measurability of the $t$-th summand `bellmanTerm γ RJ t`. -/
lemma aemeasurable_bellmanTerm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} (γ : ℝ) {RJ : ℕ → Ω → (Fin d → ℝ) × (Fin d → Fin d)}
    (hMeas : ∀ s, AEMeasurable (RJ s) P) (t : ℕ) : AEMeasurable (bellmanTerm γ RJ t) P :=
  (measurable_mulVec measurable_fst measurable_snd).comp_aemeasurable
    ((aemeasurable_bellmanProdMat P γ hMeas t).prodMk
      (measurable_fst.comp_aemeasurable (hMeas t)))

/-- Uniform two-sided Potter ratio bound for antitone regularly varying tail functions
$f : \mathbb{R} \to \mathbb{R}$ of index $-\alpha < 0$ bounded above by $1$. -/
lemma potter_ratio_bound {f : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hf : Asymptotics.IsRegularlyVarying f (-α)) (hanti : Antitone f) (hle1 : ∀ x, f x ≤ 1) :
    ∃ K > 0, ∃ T₀ > 0, (∀ x ≥ T₀, 0 < f x) ∧
      ∀ x ≥ T₀, ∀ c > 0, f (c * x) / f x ≤ K * max (c ^ (-3 * α / 2)) (c ^ (-α / 2)) := by
  obtain ⟨A₀, hA₀, T₀, hT₀, hpos, hpot⟩ :=
    hf.hasPotterBound hanti.measurable (α / 2) (half_pos hα)
  have hfT₀_pos : 0 < f T₀ := hpos T₀ le_rfl
  let K : ℝ := A₀ / f T₀
  have hK_pos : 0 < K := div_pos hA₀ hfT₀_pos
  have hA₀_le_K : A₀ ≤ K := le_div_self hA₀.le hfT₀_pos (hle1 T₀)
  refine ⟨K, hK_pos, T₀, hT₀, hpos, fun x hx c hc ↦ ?_⟩
  have hx_pos : 0 < x := hT₀.trans_le hx
  have hfx_pos : 0 < f x := hpos x hx
  rcases le_or_gt T₀ (c * x) with hcx | hcx
  · have hp := hpot x hx (c * x) hcx
    rw [mul_div_cancel_right₀ _ hx_pos.ne'] at hp
    have hexp : c ^ (-α) * max (c ^ (α / 2)) (c ^ (-(α / 2))) =
        max (c ^ (-3 * α / 2)) (c ^ (-α / 2)) := by
      rw [mul_max_of_nonneg _ _ (Real.rpow_nonneg hc.le _),
        ← Real.rpow_add hc, ← Real.rpow_add hc,
        show -α + α / 2 = -α / 2 by ring,
        show (-α : ℝ) + -(α / 2) = -3 * α / 2 by ring, max_comm]
    rw [mul_assoc, hexp] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right hA₀_le_K (by positivity))
  · have hp := hpot x hx T₀ le_rfl
    have hTx_pos : 0 < T₀ / x := div_pos hT₀ hx_pos
    rw [Asymptotics.max_rpow_eq_of_le_one hTx_pos ((div_le_one hx_pos).mpr hx) (half_pos hα),
      mul_assoc, ← Real.rpow_add hTx_pos,
      show (-α : ℝ) + -(α / 2) = -(3 * α / 2) by ring] at hp
    have hfx_inv : (f x)⁻¹ ≤ K * (x / T₀) ^ (3 * α / 2) := by
      rw [div_le_iff₀ hfx_pos] at hp
      have hp' : f T₀ ≤ A₀ * (x / T₀) ^ (3 * α / 2) * f x := by
        simpa [Real.rpow_neg hTx_pos.le, ← Real.inv_rpow hTx_pos.le, inv_div] using hp
      calc (f x)⁻¹ = f T₀ * (f x)⁻¹ / f T₀ := (mul_div_cancel_left₀ _ hfT₀_pos.ne').symm
        _ ≤ A₀ * (x / T₀) ^ (3 * α / 2) * f x * (f x)⁻¹ / f T₀ :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp' (inv_nonneg.mpr hfx_pos.le))
              hfT₀_pos.le
        _ = K * (x / T₀) ^ (3 * α / 2) := by
            rw [mul_assoc (A₀ * _), mul_inv_cancel₀ hfx_pos.ne', mul_one]; dsimp [K]; ring
    have hc1 : c < 1 := by
      by_contra h1
      exact not_lt.mpr ((mul_le_mul_of_nonneg_right (not_lt.mp h1) hx_pos.le).trans'
        (by simpa using hx)) hcx
    have hx_pow : x ^ (3 * α / 2) ≤ (T₀ / c) ^ (3 * α / 2) :=
      Real.rpow_le_rpow hx_pos.le
        ((lt_div_iff₀ hc).mpr (by simpa [mul_comm] using hcx)).le (by positivity)
    rw [max_eq_left (Real.rpow_le_rpow_of_exponent_ge hc hc1.le (by linarith))]
    calc f (c * x) / f x ≤ 1 / f x := div_le_div_of_nonneg_right (hle1 _) hfx_pos.le
      _ = (f x)⁻¹ := one_div _
      _ ≤ K * (x / T₀) ^ (3 * α / 2) := hfx_inv
      _ = K * (x ^ (3 * α / 2) / T₀ ^ (3 * α / 2)) := by rw [Real.div_rpow hx_pos.le hT₀.le]
      _ ≤ K * ((T₀ / c) ^ (3 * α / 2) / T₀ ^ (3 * α / 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx_pow (Real.rpow_nonneg hT₀.le _))
            hK_pos.le
      _ = K * c ^ (-3 * α / 2) := by
          rw [Real.div_rpow hT₀.le hc.le,
            div_div_cancel_left₀ (Real.rpow_pos_of_pos hT₀ _).ne',
            ← Real.rpow_neg hc.le, show -(3 * α / 2) = -3 * α / 2 by ring]

/-- Tail probability upper bound $P\{\|\mathbf{R}^{(t)}\| > c T_0\} \le
P\{\|\mathbf{R}^{(0)}\| > T_0\} K c^{-\alpha/2}$ for $c \ge 1$ under identical distribution
and a Potter ratio bound. -/
lemma prob_norm_gt_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {d : ℕ} {RJ : ℕ → Ω → (Fin d → ℝ) × (Fin d → Fin d)}
    (hIdent : ∀ t, IdentDistrib (RJ t) (RJ 0) P P)
    {α K T₀ : ℝ} (hα : 0 < α) (hpos : 0 < P.real {ω | T₀ < ‖WithLp.toLp 2 (RJ 0 ω).1‖})
    (hpot : ∀ x ≥ T₀, ∀ c > 0,
      P.real {ω | c * x < ‖WithLp.toLp 2 (RJ 0 ω).1‖} /
        P.real {ω | x < ‖WithLp.toLp 2 (RJ 0 ω).1‖} ≤
        K * max (c ^ (-3 * α / 2)) (c ^ (-α / 2)))
    (t : ℕ) {c : ℝ} (hc : 1 ≤ c) :
    P {ω | c * T₀ < ‖WithLp.toLp 2 (RJ t ω).1‖} ≤
      ENNReal.ofReal
        (P.real {ω | T₀ < ‖WithLp.toLp 2 (RJ 0 ω).1‖} * K * c ^ (-α / 2)) := by
  have hp := hpot T₀ le_rfl c (zero_lt_one.trans_le hc)
  rw [max_eq_right (Real.rpow_le_rpow_of_exponent_le hc (by linarith)),
    div_le_iff₀ hpos] at hp
  have hcont :
      Continuous (fun p : (Fin d → ℝ) × (Fin d → Fin d) ↦ ‖WithLp.toLp 2 p.1‖) :=
    continuous_norm.comp ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp continuous_fst)
  have hset : P {ω | c * T₀ < ‖WithLp.toLp 2 (RJ t ω).1‖} =
      P {ω | c * T₀ < ‖WithLp.toLp 2 (RJ 0 ω).1‖} :=
    ((hIdent t).comp hcont.measurable).measure_mem_eq measurableSet_Ioi
  rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal (by simpa [mul_comm, mul_assoc, mul_left_comm] using hp)

/-- Almost-sure summability of the infinite discounted Bellman return series `bellmanSeries`. -/
theorem ae_summable_bellmanSeries
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {RJ : ℕ → Ω → (Fin d → ℝ) × (Fin d → Fin d)}
    (hIdent : ∀ t, IdentDistrib (RJ t) (RJ 0) P P)
    {α : ℝ} (hα : 0 < α)
    (hRV : Asymptotics.IsRegularlyVarying
      (fun x ↦ P.real {ω | x < ‖WithLp.toLp 2 (RJ 0 ω).1‖}) (-α)) :
    ∀ᵐ ω ∂P, Summable (fun t : ℕ ↦
      bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ (RJ t ω).1) := by
  let f : ℝ → ℝ := fun x ↦ P.real {ω | x < ‖WithLp.toLp 2 (RJ 0 ω).1‖}
  have hle1 : ∀ x, f x ≤ 1 := fun x ↦ by
    simpa [f, measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
  obtain ⟨K, _, T₀, hT₀_pos, hpos, hpot⟩ := potter_ratio_bound hα hRV
    (fun _ _ hxy ↦ measureReal_mono (fun _ h ↦ lt_of_le_of_lt hxy h)) hle1
  let η : ℝ := (γ + 1) / 2
  have hη_gt : γ < η := by dsimp [η]; linarith
  have hη_lt : η < 1 := by dsimp [η]; linarith
  have hη_pos : 0 < η := hγ0.trans hη_gt
  let r : ℝ := η / γ
  have hr_gt1 : 1 < r := (one_lt_div hγ0).mpr hη_gt
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  let E : ℕ → Set Ω := fun t ↦ {ω | r ^ t < ‖WithLp.toLp 2 (RJ t ω).1‖}
  have hE_sum : ∑' t : ℕ, P (E t) ≠ ⊤ := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt hr_gt1).eventually_ge_atTop (max T₀ 1))
    have hq_lt1 : r ^ (-α / 2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hr_gt1 (by linarith)
    let C₀ : ℝ := f T₀ * K * T₀ ^ (α / 2)
    have hsum_real : Summable (fun t : ℕ ↦ C₀ * (r ^ (-α / 2)) ^ t) :=
      (summable_geometric_of_lt_one (Real.rpow_nonneg hr_pos.le _) hq_lt1).mul_left C₀
    rw [← Summable.tsum_add_tsum_compl (s := Finset.range N)
      (f := fun t ↦ P (E t)) CompleteLattice.summable CompleteLattice.summable]
    have h_sub_le :
        (∑' t : ↥(↑(Finset.range N) : Set ℕ)ᶜ, P (E t.1)) ≤
          ∑' t : ↥(↑(Finset.range N) : Set ℕ)ᶜ, ENNReal.ofReal (C₀ * (r ^ (-α / 2)) ^ t.1) := by
      refine tsum_le_tsum fun t ↦ ?_
      have ht : N ≤ t.1 := not_lt.mp (Finset.mem_range.not.mp t.2)
      have hrt_geT₀ : T₀ ≤ r ^ t.1 := (le_max_left T₀ 1).trans (hN t.1 ht)
      have hle := prob_norm_gt_mul_le hIdent hα (hpos T₀ le_rfl) hpot t.1
        ((one_le_div hT₀_pos).mpr hrt_geT₀)
      rw [div_mul_cancel₀ _ hT₀_pos.ne'] at hle
      refine hle.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      rw [div_eq_mul_inv,
        Real.mul_rpow (pow_nonneg hr_pos.le _) (inv_nonneg.mpr hT₀_pos.le),
        Real.inv_rpow hT₀_pos.le, ← Real.rpow_neg hT₀_pos.le, neg_div, neg_neg,
        ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, mul_comm (t.1 : ℝ) _,
        Real.rpow_mul hr_pos.le, Real.rpow_natCast]
      dsimp [C₀]; ring
    exact ENNReal.add_ne_top.mpr
      ⟨by rw [tsum_fintype]; exact (ENNReal.sum_lt_top.mpr fun t _ ↦ measure_lt_top P _).ne,
        ne_top_of_le_ne_top hsum_real.tsum_ofReal_ne_top
          (h_sub_le.trans (tsum_comp_le_tsum_of_injective Subtype.coe_injective
            (fun t : ℕ ↦ ENNReal.ofReal (C₀ * (r ^ (-α / 2)) ^ t))))⟩
  filter_upwards [ae_eventually_notMem hE_sum] with ω hω
  obtain ⟨M, hM⟩ := eventually_atTop.mp hω
  refine Pi.summable.mpr fun i ↦ Summable.of_norm_bounded_eventually
    (g := fun t : ℕ ↦ Real.sqrt d * η ^ t)
    ((summable_geometric_of_lt_one hη_pos.le hη_lt).mul_left (Real.sqrt d)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop M] with t ht
  calc ‖(bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ (RJ t ω).1) i‖
      ≤ ‖WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ (RJ t ω).1)‖ :=
        PiLp.norm_apply_le
          (WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ (RJ t ω).1)) i
    _ ≤ Real.sqrt d * γ ^ t * ‖WithLp.toLp 2 (RJ t ω).1‖ :=
        norm_prod_bellmanMatrix_mulVec_le hγ0.le _ t _
    _ ≤ Real.sqrt d * γ ^ t * r ^ t :=
        mul_le_mul_of_nonneg_left (not_lt.mp (hM t ht)) (by positivity)
    _ = Real.sqrt d * η ^ t := by
        dsimp [r]; rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hγ0.ne']

/-- Almost-everywhere measurability of the infinite discounted Bellman return series
`bellmanSeries γ RJ`. -/
lemma aemeasurable_bellmanSeries
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {RJ : ℕ → Ω → (Fin d → ℝ) × (Fin d → Fin d)}
    (hIdent : ∀ t, IdentDistrib (RJ t) (RJ 0) P P)
    {α : ℝ} (hα : 0 < α)
    (hRV : Asymptotics.IsRegularlyVarying
      (fun x ↦ P.real {ω | x < ‖WithLp.toLp 2 (RJ 0 ω).1‖}) (-α)) :
    AEMeasurable (bellmanSeries γ RJ) P := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (fun N ↦ Finset.aemeasurable_sum (Finset.range N) fun t _ ↦
      aemeasurable_bellmanTerm P γ (fun s ↦ (hIdent s).aemeasurable_fst) t) ?_
  filter_upwards [ae_summable_bellmanSeries hγ0 hγ1 hIdent hα hRV] with ω hω
  exact hω.hasSum.tendsto_sum_nat.congr fun n ↦
    (Finset.sum_apply ω (Finset.range n) (fun t ↦ bellmanTerm γ RJ t)).symm

/-- Uniform geometric tail bound on the relative tail probability of the post-$M$ remainder
$\sum_{t=0}^\infty \mathrm{bellmanTerm}\,\gamma\,RJ\,(M + t)$ for large thresholds $x$. -/
lemma limsup_tail_bellmanSeries_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {RJ : ℕ → Ω → (Fin d → ℝ) × (Fin d → Fin d)}
    (hIdent : ∀ t, IdentDistrib (RJ t) (RJ 0) P P)
    {α : ℝ} (hα : 0 < α)
    (hRV : Asymptotics.IsRegularlyVarying
      (fun x ↦ P.real {ω | x < ‖WithLp.toLp 2 (RJ 0 ω).1‖}) (-α))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C_tail > 0, ∃ M₀ : ℕ, ∃ T₀ > 0, ∀ M ≥ M₀, ∀ x ≥ T₀,
      P.real {ω | ε * x < ‖WithLp.toLp 2 (∑' t : ℕ, bellmanTerm γ RJ (M + t) ω)‖} /
        P.real {ω | x < ‖WithLp.toLp 2 (RJ 0 ω).1‖} ≤ C_tail * (γ ^ (α / 2)) ^ M := by
  let f : ℝ → ℝ := fun x ↦ P.real {ω | x < ‖WithLp.toLp 2 (RJ 0 ω).1‖}
  have hle1 : ∀ x, f x ≤ 1 := fun x ↦ by
    simpa [f, measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
  obtain ⟨K, hK_pos, T₀, hT₀_pos, hpos, hpot⟩ := potter_ratio_bound hα hRV
    (fun _ _ hxy ↦ measureReal_mono (fun _ h ↦ lt_of_le_of_lt hxy h)) hle1
  let η : ℝ := (γ + 1) / 2
  have hη_gt : γ < η := by dsimp [η]; linarith
  have hη_lt : η < 1 := by dsimp [η]; linarith
  have hη_pos : 0 < η := hγ0.trans hη_gt
  let ρ : ℝ := γ / η
  have hρ_pos : 0 < ρ := div_pos hγ0 hη_pos
  have hρ_lt1 : ρ < 1 := (div_lt_one hη_pos).mpr hη_gt
  have hd_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt1).eventually
      (Iic_mem_nhds (div_pos (mul_pos hε (sub_pos.mpr hρ_lt1)) hd_pos)))
  have hηα_lt1 : η ^ (α / 2) < 1 := Real.rpow_lt_one hη_pos.le hη_lt (half_pos hα)
  have hηα_pos : 0 < η ^ (α / 2) := Real.rpow_pos_of_pos hη_pos _
  let C_tail : ℝ := K * (ε * (1 - ρ) / Real.sqrt d) ^ (-α / 2) / (1 - η ^ (α / 2))
  refine ⟨C_tail, by positivity, M₀, T₀, hT₀_pos, fun M hM x hx ↦ ?_⟩
  have hfx_pos : 0 < f x := hpos x hx
  have hρM_pos : 0 < ρ ^ M := pow_pos hρ_pos M
  have hcM_ge1 : 1 ≤ ε * (1 - ρ) / (Real.sqrt d * ρ ^ M) := by
    rw [one_le_div (mul_pos hd_pos hρM_pos)]
    have hle : ρ ^ M ≤ ε * (1 - ρ) / Real.sqrt d := hM₀ M hM
    rw [le_div_iff₀ hd_pos, mul_comm (ρ ^ M) (Real.sqrt d)] at hle; exact hle
  let c : ℕ → ℝ := fun t ↦ (ε * (1 - ρ) / (Real.sqrt d * ρ ^ M)) * (η⁻¹) ^ (M + t)
  have hc_ge1 : ∀ t : ℕ, 1 ≤ c t := fun t ↦
    one_le_mul_of_one_le_of_one_le hcM_ge1 (one_le_pow₀ ((one_le_inv₀ hη_pos).mpr hη_lt.le))
  have hsub_ae : ∀ᵐ ω ∂P,
      ω ∈ {ω | ε * x < ‖WithLp.toLp 2 (∑' t : ℕ, bellmanTerm γ RJ (M + t) ω)‖} →
      ω ∈ ⋃ t : ℕ, {ω | c t * x < ‖WithLp.toLp 2 (RJ (M + t) ω).1‖} := by
    filter_upwards [ae_summable_bellmanSeries hγ0 hγ1 hIdent hα hRV] with ω hsum hlt
    by_contra hnot; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    have hsum_M : Summable (fun t : ℕ ↦ bellmanTerm γ RJ (M + t) ω) := by
      simpa only [bellmanTerm, add_comm] using (summable_nat_add_iff M).mpr hsum
    let toL2 : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap
    have hLp_sum : Summable (fun t : ℕ ↦ toL2 (bellmanTerm γ RJ (M + t) ω)) :=
      toL2.summable hsum_M
    have hle_sum : ‖toL2 (∑' t : ℕ, bellmanTerm γ RJ (M + t) ω)‖ ≤
        ∑' t : ℕ, (ε * x * (1 - ρ)) * ρ ^ t := by
      rw [toL2.map_tsum hsum_M]
      refine le_trans (norm_tsum_le_tsum_norm hLp_sum.norm)
        (Summable.tsum_le_tsum (fun t ↦ ?_) hLp_sum.norm
          ((summable_geometric_of_lt_one hρ_pos.le hρ_lt1).mul_left _))
      calc ‖toL2 (bellmanTerm γ RJ (M + t) ω)‖
          ≤ Real.sqrt d * γ ^ (M + t) * ‖WithLp.toLp 2 (RJ (M + t) ω).1‖ :=
            norm_prod_bellmanMatrix_mulVec_le hγ0.le _ (M + t) _
        _ ≤ Real.sqrt d * γ ^ (M + t) * (c t * x) :=
            mul_le_mul_of_nonneg_left (hnot t) (by positivity)
        _ = (ε * x * (1 - ρ)) * ρ ^ t := by
            dsimp [c, ρ]; rw [inv_pow, pow_add, pow_add]; simp_rw [div_pow]
            field_simp [hd_pos.ne', hη_pos.ne', hρM_pos.ne']
    rw [tsum_mul_left, tsum_geometric_of_lt_one hρ_pos.le hρ_lt1, mul_assoc,
      mul_inv_cancel₀ (sub_pos.mpr hρ_lt1).ne', mul_one] at hle_sum
    exact not_le_of_gt hlt hle_sum
  have hP_le : P {ω | ε * x < ‖WithLp.toLp 2 (∑' t : ℕ, bellmanTerm γ RJ (M + t) ω)‖} ≤
      ∑' t : ℕ, ENNReal.ofReal (f x * K * (c t) ^ (-α / 2)) :=
    (measure_mono_ae hsub_ae).trans ((measure_iUnion_le _).trans
      (tsum_le_tsum fun t ↦
        prob_norm_gt_mul_le hIdent hα hfx_pos
          (fun y hy c hc ↦ hpot y (hx.trans hy) c hc) (M + t) (hc_ge1 t)))
  have heq_c : (fun t : ℕ ↦ f x * K * (c t) ^ (-α / 2)) =
      fun t : ℕ ↦ (f x * K * (ε * (1 - ρ) / (Real.sqrt d * ρ ^ M)) ^ (-α / 2) *
        (η ^ (α / 2)) ^ M) * (η ^ (α / 2)) ^ t := by
    ext t; dsimp [c]
    rw [Real.mul_rpow (by positivity) (by positivity), inv_pow,
      Real.inv_rpow (pow_pos hη_pos _).le, ← Real.rpow_neg (pow_pos hη_pos _).le,
      ← neg_div, neg_neg, ← Real.rpow_natCast η (M + t), ← Real.rpow_mul hη_pos.le,
      Nat.cast_add, add_mul, Real.rpow_add hη_pos,
      mul_comm (M : ℝ) (α / 2), mul_comm (t : ℝ) (α / 2),
      Real.rpow_mul hη_pos.le, Real.rpow_natCast,
      Real.rpow_mul hη_pos.le, Real.rpow_natCast]
    ring
  have hsum_bound : Summable (fun t : ℕ ↦ f x * K * (c t) ^ (-α / 2)) := by
    rw [heq_c]; exact (summable_geometric_of_lt_one hηα_pos.le hηα_lt1).mul_left _
  have hreal_le : P.real {ω | ε * x < ‖WithLp.toLp 2 (∑' t : ℕ, bellmanTerm γ RJ (M + t) ω)‖} ≤
      ∑' t : ℕ, f x * K * (c t) ^ (-α / 2) := by
    have hto := ENNReal.toReal_mono hsum_bound.tsum_ofReal_ne_top hP_le
    rwa [← measureReal_def,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_bound,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity)] at hto
  rw [div_le_iff₀ hfx_pos]
  refine hreal_le.trans_eq ?_
  rw [heq_c, tsum_mul_left, tsum_geometric_of_lt_one hηα_pos.le hηα_lt1]
  have hρ_split : (ε * (1 - ρ) / (Real.sqrt d * ρ ^ M)) ^ (-α / 2) =
      (ε * (1 - ρ) / Real.sqrt d) ^ (-α / 2) * (ρ ^ (α / 2)) ^ M := by
    rw [← div_div (ε * (1 - ρ)) (Real.sqrt d) (ρ ^ M),
      div_eq_mul_inv (ε * (1 - ρ) / Real.sqrt d) (ρ ^ M),
      Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hρM_pos.le,
      ← Real.rpow_neg hρM_pos.le, ← neg_div, neg_neg, ← Real.rpow_natCast ρ M,
      ← Real.rpow_mul hρ_pos.le, mul_comm (M : ℝ) (α / 2), Real.rpow_mul hρ_pos.le,
      Real.rpow_natCast]
  rw [hρ_split]
  have hργ : (ρ ^ (α / 2)) ^ M * (η ^ (α / 2)) ^ M = (γ ^ (α / 2)) ^ M := by
    rw [← mul_pow, ← Real.mul_rpow hρ_pos.le hη_pos.le]; dsimp [ρ]
    rw [div_mul_cancel₀ _ hη_pos.ne']
  dsimp [C_tail]
  calc f x * K * ((ε * (1 - ρ) / Real.sqrt d) ^ (-α / 2) * (ρ ^ (α / 2)) ^ M) *
        (η ^ (α / 2)) ^ M * (1 - η ^ (α / 2))⁻¹
      = (K * (ε * (1 - ρ) / Real.sqrt d) ^ (-α / 2) / (1 - η ^ (α / 2))) *
          ((ρ ^ (α / 2)) ^ M * (η ^ (α / 2)) ^ M) * f x := by ring
    _ = C_tail * (γ ^ (α / 2)) ^ M * f x := by rw [hργ]

private def bellmanPrefixProd (d : ℕ) (γ : ℝ) (S : Finset ℕ) :
    ℕ → (Π _ : S, (Fin d → ℝ) × (Fin d → Fin d)) → Matrix (Fin d) (Fin d) ℝ
  | 0, _ => 1
  | k + 1, y =>
      bellmanPrefixProd d γ S k y * if h : k ∈ S then bellmanMatrix γ (y ⟨k, h⟩).2 else 1

/-- Independence between the prefix transition product
`fun ω ↦ bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t` and the innovation vector `(RJ t ·).1`. -/
lemma indepFun_bellmanProdMat_fst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (γ : ℝ) {RJ : ℕ → Ω → (Fin d → ℝ) × (Fin d → Fin d)}
    (hIndep : iIndepFun RJ P) (hIdent : ∀ s, IdentDistrib (RJ s) (RJ 0) P P) (t : ℕ) :
    IndepFun (fun ω ↦ bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t)
      (fun ω ↦ (RJ t ω).1) P := by
  let S : Finset ℕ := Finset.range t
  let T : Finset ℕ := {t}
  have hind := hIndep.indepFun_finset₀ S T
    (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self)
    (fun s ↦ (hIdent s).aemeasurable_fst)
  have hmeas_prefix : ∀ k : ℕ, Measurable (bellmanPrefixProd d γ S k) := fun k ↦ by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      refine measurable_matrix_mul ih ?_
      split_ifs with h
      · exact (measurable_bellmanMatrix γ).comp
          (measurable_snd.comp (measurable_pi_apply (⟨k, h⟩ : S)))
      · exact measurable_const
  have heq_prefix : ∀ k ≤ t, ∀ ω,
      bellmanPrefixProd d γ S k (fun s : S ↦ RJ s.1 ω) =
        bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) k := by
    intro k hk ω
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [bellmanPrefixProd, bellmanMatrixProd_succ]
      split_ifs with h
      · rw [ih (Nat.le_of_lt hk)]
      · exact absurd (Finset.mem_range.mpr hk) h
  exact (hind.comp (hmeas_prefix t)
    (measurable_fst.comp (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : T)))).congr
    (Eventually.of_forall fun ω ↦ heq_prefix t le_rfl ω) (Eventually.of_forall fun _ ↦ rfl)

/-- Continuity of matrix-vector multiplication `x ↦ WithLp.toLp 2 (A *ᵥ x.ofLp)` on
`EuclideanSpace ℝ (Fin d)`. -/
lemma continuous_mulVec_toLp {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (A *ᵥ x.ofLp)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  simp only [Matrix.mulVec, dotProduct]
  induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons j s' hj ih =>
    have h_term : Continuous (fun a : EuclideanSpace ℝ (Fin d) ↦ A i j * a.ofLp j) :=
      continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j)
    have h_add : Continuous (fun a : EuclideanSpace ℝ (Fin d) ↦
        A i j * a.ofLp j + ∑ x ∈ s', A i x * a.ofLp x) :=
      (h_term.add ih).congr fun _ ↦ rfl
    simpa only [Finset.sum_cons] using h_add

/-- Lower norm bound on preimages of closures of sets bounded away from the origin under
norm-contracting linear maps. -/
lemma norm_gt_ct_of_mem_closure {d : ℕ} [NeZero d] {γ : ℝ} (hγ : 0 < γ)
    (A : Matrix (Fin d) (Fin d) ℝ) (t : ℕ)
    (hA : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ Real.sqrt d * γ ^ t * ‖x‖)
    {B : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hr : 0 < r) (hB : ∀ z ∈ B, r ≤ ‖z‖)
    {x : EuclideanSpace ℝ (Fin d)} (hx : WithLp.toLp 2 (A *ᵥ x.ofLp) ∈ closure B) :
    r / (2 * Real.sqrt d * γ ^ t) < ‖x‖ := by
  have hr1 : r ≤ ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ :=
    (isClosed_le continuous_const continuous_norm).closure_subset_iff.mpr hB hx
  have hr2 := hA x
  have hd_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos hd_pos (pow_pos hγ t)]

/-- Single-term multivariate regular variation limit, integrability, and geometric upper bound
for the $t$-th summand `bellmanTerm γ RJ t` on sets $B$ bounded away from the origin whose
preimage boundary has zero expected limit measure. -/
lemma tendsto_bellmanTerm_div
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {γ : ℝ} (hγ : 0 < γ)
    {RJ : ℕ → Ω → (Fin d → ℝ) × (Fin d → Fin d)}
    (hIndep : iIndepFun RJ P) (hIdent : ∀ s, IdentDistrib (RJ s) (RJ 0) P P)
    {α : ℝ} (hMRV : IsMultivariateRegularlyVarying P (fun ω ↦ WithLp.toLp 2 (RJ 0 ω).1) α)
    {P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    [IsProbabilityMeasure P_Θ]
    (hSpec : ∀ s : ℝ, 0 < s →
      ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ,
        Tendsto (fun x ↦ (∫ ω in {ω | s * x < ‖WithLp.toLp 2 (RJ 0 ω).1‖},
            evalOnUnitDirection f (WithLp.toLp 2 (RJ 0 ω).1) ∂P) /
          P.real {ω | x < ‖WithLp.toLp 2 (RJ 0 ω).1‖}) atTop (𝓝 (s ^ (-α) * ∫ θ, f θ ∂P_Θ)))
    (t : ℕ) {B : Set (EuclideanSpace ℝ (Fin d))} (hB_meas : MeasurableSet B)
    {r : ℝ} (hr_pos : 0 < r) (hr_le : ∀ z ∈ B, r ≤ ‖z‖)
    (hB_cont : (∫ ω, ((mrvLimitMeasure α P_Θ) {x |
      WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ x.ofLp) ∈
        frontier B}).toReal ∂P) = 0) :
    Tendsto (fun x ↦ P.real {ω | x⁻¹ • WithLp.toLp 2 (bellmanTerm γ RJ t ω) ∈ B} /
        P.real {ω | x < ‖WithLp.toLp 2 (RJ 0 ω).1‖})
      atTop (𝓝 (∫ ω, (mrvLimitMeasure α P_Θ).real {x |
        WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ x.ofLp) ∈ B} ∂P)) ∧
    Integrable (fun ω ↦ (mrvLimitMeasure α P_Θ).real {x |
      WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ x.ofLp) ∈ B}) P ∧
    ∀ ω, 0 ≤ (mrvLimitMeasure α P_Θ).real {x |
      WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ x.ofLp) ∈ B} ∧
      (mrvLimitMeasure α P_Θ).real {x |
        WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ x.ofLp) ∈ B} ≤
        (2 * Real.sqrt d / r) ^ α * (γ ^ α) ^ t := by
  let μ_R := mrvLimitMeasure α P_Θ
  let V₀ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ WithLp.toLp 2 (RJ 0 ω).1
  have hV₀_ae : AEMeasurable V₀ P :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp_aemeasurable
      (measurable_fst.comp_aemeasurable (hIdent 0).aemeasurable_fst)
  let A_t : Ω → Matrix (Fin d) (Fin d) ℝ :=
    fun ω ↦ bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t
  have hA_ae : AEMeasurable A_t P :=
    aemeasurable_bellmanProdMat P γ (fun s ↦ (hIdent s).aemeasurable_fst) t
  have hR0_ae : AEMeasurable (fun ω ↦ (RJ 0 ω).1) P :=
    measurable_fst.comp_aemeasurable (hIdent 0).aemeasurable_fst
  have hR_ae : AEMeasurable (fun ω ↦ (RJ t ω).1) P :=
    measurable_fst.comp_aemeasurable (hIdent t).aemeasurable_fst
  have hmap_prod : P.map (fun ω ↦ (A_t ω, (RJ t ω).1)) =
      (P.map A_t).prod (P.map (fun ω ↦ (RJ 0 ω).1)) := by
    have hmap_R : P.map (fun ω ↦ (RJ t ω).1) = P.map (fun ω ↦ (RJ 0 ω).1) :=
      ((hIdent t).comp measurable_fst).map_eq
    rw [(indepFun_bellmanProdMat_fst γ hIndep hIdent t).map_prod_eq_prod_map_map hA_ae hR_ae,
      hmap_R]
  have : IsProbabilityMeasure (P.map (fun ω ↦ (RJ 0 ω).1)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hR0_ae MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hd_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  let c_t : ℝ := r / (2 * Real.sqrt d * γ ^ t)
  have hct_pos : 0 < c_t := by positivity
  let f : ℝ → ℝ := fun x ↦ P.real {ω | x < ‖V₀ ω‖}
  have hle1 : ∀ x, f x ≤ 1 := fun x ↦ by
    simpa [f, measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
  obtain ⟨K, hK_pos, T₀, hT₀_pos, hpos, hpot⟩ := potter_ratio_bound hMRV.α_pos
    hMRV.isRegularlyVarying_norm
    (fun _ _ hxy ↦ measureReal_mono (fun _ h ↦ lt_of_le_of_lt hxy h)) hle1
  let M_dom : ℝ := K * max (c_t ^ (-3 * α / 2)) (c_t ^ (-α / 2))
  let D : Ω → Set (EuclideanSpace ℝ (Fin d)) :=
    fun ω ↦ {x | WithLp.toLp 2 (A_t ω *ᵥ x.ofLp) ∈ B}
  have hD_meas : ∀ ω, MeasurableSet (D ω) := fun ω ↦
    hB_meas.preimage (continuous_mulVec_toLp (A_t ω)).measurable
  have hD_sub : ∀ ω, D ω ⊆ {x | c_t < ‖x‖} := fun ω x hx ↦
    norm_gt_ct_of_mem_closure hγ (A_t ω) t
      (fun y ↦ norm_prod_bellmanMatrix_mulVec_le hγ.le _ t y.ofLp)
      hr_pos hr_le (subset_closure hx)
  have hD_ae_cont : ∀ᵐ ω ∂P, μ_R (frontier (D ω)) = 0 := by
    have hfront_meas : AEMeasurable (fun ω ↦ (μ_R {x |
        WithLp.toLp 2 (A_t ω *ᵥ x.ofLp) ∈ frontier B}).toReal) P := by
      have : SigmaFinite μ_R := sigmaFinite_mrvLimitMeasure hMRV.α_pos P_Θ
      have hE_meas : MeasurableSet {p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) |
          WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp) ∈ frontier B} :=
        isClosed_frontier.measurableSet.preimage
          ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
            (measurable_mulVec measurable_fst
              ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp measurable_snd)))
      exact (((measurable_measure_prodMk_left hE_meas).comp
        hA_ae.measurable_mk).aemeasurable.congr
        (hA_ae.ae_eq_mk.mono fun ω hω ↦ by
          simp only [Function.comp_apply, ← hω]; rfl)).ennreal_toReal
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      (Integrable.of_bound hfront_meas.aestronglyMeasurable
        ((μ_R {x | c_t < ‖x‖}).toReal) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_mono (mrvLimitMeasure_norm_gt hMRV.α_pos P_Θ hct_pos ▸
            ENNReal.ofReal_lt_top).ne (measure_mono fun x hx ↦ norm_gt_ct_of_mem_closure hγ
              (A_t ω) t (fun y ↦ norm_prod_bellmanMatrix_mulVec_le hγ.le _ t y.ofLp) hr_pos
              hr_le (frontier_subset_closure hx))))).mp hB_cont
    filter_upwards [hae0] with ω hω
    have hlt_top : μ_R (frontier (D ω)) < ⊤ := lt_of_le_of_lt (measure_mono fun x hx ↦
      norm_gt_ct_of_mem_closure hγ (A_t ω) t
        (fun y ↦ norm_prod_bellmanMatrix_mulVec_le hγ.le _ t y.ofLp) hr_pos hr_le
        (frontier_subset_closure ((continuous_mulVec_toLp (A_t ω)).frontier_preimage_subset B hx)))
      (mrvLimitMeasure_norm_gt hMRV.α_pos P_Θ hct_pos ▸ ENNReal.ofReal_lt_top)
    have hto_le := ENNReal.toReal_mono (ne_top_of_le_ne_top (mrvLimitMeasure_norm_gt hMRV.α_pos P_Θ
      hct_pos ▸ ENNReal.ofReal_lt_top).ne (measure_mono fun x hx ↦ norm_gt_ct_of_mem_closure hγ
        (A_t ω) t (fun y ↦ norm_prod_bellmanMatrix_mulVec_le hγ.le _ t y.ofLp) hr_pos hr_le
        (frontier_subset_closure hx)))
      (measure_mono ((continuous_mulVec_toLp (A_t ω)).frontier_preimage_subset B))
    have hω' :
        (μ_R ((fun x ↦ WithLp.toLp 2 (A_t ω *ᵥ x.ofLp)) ⁻¹' frontier B)).toReal = 0 := hω
    have hto_eq : (μ_R (frontier (D ω))).toReal = 0 :=
      le_antisymm (hto_le.trans_eq hω') ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp hto_eq |>.resolve_right hlt_top.ne
  have h_ptwise : ∀ᵐ ω ∂P, Tendsto (fun x ↦ P.real {ω' | x⁻¹ • V₀ ω' ∈ D ω} / f x)
      atTop (𝓝 (μ_R.real (D ω))) :=
    hD_ae_cont.mono fun ω hω ↦ tendsto_mrvLimitMeasure_of_isMultivariateRegularlyVarying
      P hV₀_ae hMRV hSpec (hD_meas ω) ⟨c_t, hct_pos, fun _ hz ↦ (hD_sub ω hz).le⟩ hω
  let E_set : ℝ → Set (Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)) :=
    fun x ↦ {p | x⁻¹ • WithLp.toLp 2 (p.1 *ᵥ p.2) ∈ B}
  have hEx_meas : ∀ x : ℝ, MeasurableSet (E_set x) := fun x ↦ hB_meas.preimage
    (continuous_const_smul x⁻¹ |>.measurable.comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
        (measurable_mulVec measurable_fst measurable_snd)))
  have h_meas_set : ∀ x : ℝ, AEMeasurable (fun ω ↦ P {ω' | x⁻¹ • V₀ ω' ∈ D ω}) P := fun x ↦ by
    refine ((measurable_measure_prodMk_left (ν := P.map (fun ω' ↦ (RJ 0 ω').1))
      (hEx_meas x)).comp hA_ae.measurable_mk).aemeasurable.congr
      (hA_ae.ae_eq_mk.mono fun ω hω ↦ ?_)
    dsimp only [Function.comp_apply]
    have hs : MeasurableSet (Prod.mk (hA_ae.mk A_t ω) ⁻¹' E_set x) :=
      (hEx_meas x).preimage measurable_prodMk_left
    rw [Measure.map_apply_of_aemeasurable hR0_ae hs]
    congr 1; ext ω'; simp only [Set.mem_preimage, E_set, D, V₀, Set.mem_ofPred_eq, ← hω]
    have hv : x⁻¹ • WithLp.toLp 2 (A_t ω *ᵥ (RJ 0 ω').1) =
        WithLp.toLp 2 (A_t ω *ᵥ (x⁻¹ • WithLp.toLp 2 (RJ 0 ω').1).ofLp) := by
      ext i; simp [Matrix.mulVec_smul]
    rw [hv]
  have h_fubini : ∀ x : ℝ, 0 < x →
      P.real {ω | x⁻¹ • WithLp.toLp 2 (bellmanTerm γ RJ t ω) ∈ B} =
      ∫ ω, P.real {ω' | x⁻¹ • V₀ ω' ∈ D ω} ∂P := fun x _ ↦ by
    have hP_eq : P {ω | x⁻¹ • WithLp.toLp 2 (bellmanTerm γ RJ t ω) ∈ B} =
        ∫⁻ ω, P {ω' | x⁻¹ • V₀ ω' ∈ D ω} ∂P := by
      calc P {ω | x⁻¹ • WithLp.toLp 2 (bellmanTerm γ RJ t ω) ∈ B}
          = (P.map (fun ω ↦ (A_t ω, (RJ t ω).1))) (E_set x) :=
            (Measure.map_apply_of_aemeasurable (hA_ae.prodMk hR_ae) (hEx_meas x)).symm
        _ = ((P.map A_t).prod (P.map (fun ω ↦ (RJ 0 ω).1))) (E_set x) := by rw [hmap_prod]
        _ = ∫⁻ ω, (P.map (fun ω' ↦ (RJ 0 ω').1)) (Prod.mk (A_t ω) ⁻¹' E_set x) ∂P := by
            rw [Measure.prod_apply (hEx_meas x)]
            exact lintegral_map'
              (measurable_measure_prodMk_left (hEx_meas x)).aemeasurable hA_ae
        _ = ∫⁻ ω, P {ω' | x⁻¹ • V₀ ω' ∈ D ω} ∂P := lintegral_congr fun ω ↦ by
            have hs : MeasurableSet (Prod.mk (A_t ω) ⁻¹' E_set x) :=
              (hEx_meas x).preimage measurable_prodMk_left
            rw [Measure.map_apply_of_aemeasurable hR0_ae hs]
            congr 1; ext ω'; simp only [Set.mem_preimage, E_set, D, V₀, Set.mem_ofPred_eq]
            have hv : x⁻¹ • WithLp.toLp 2 (A_t ω *ᵥ (RJ 0 ω').1) =
                WithLp.toLp 2 (A_t ω *ᵥ (x⁻¹ • WithLp.toLp 2 (RJ 0 ω').1).ofLp) := by
              ext i; simp [Matrix.mulVec_smul]
            rw [hv]
    rw [measureReal_def, hP_eq, ← integral_toReal (h_meas_set x)
      (Eventually.of_forall fun _ ↦ measure_lt_top P _)]
    rfl
  have h_bound_F : ∀ᶠ x in atTop, ∀ᵐ ω ∂P,
      ‖P.real {ω' | x⁻¹ • V₀ ω' ∈ D ω} / f x‖ ≤ M_dom := by
    filter_upwards [eventually_ge_atTop T₀] with x hx
    have hx0 : 0 < x := hT₀_pos.trans_le hx
    refine Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_of_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)]
    have hsub_ω : {ω' | x⁻¹ • V₀ ω' ∈ D ω} ⊆ {ω' | c_t * x < ‖V₀ ω'‖} := fun ω' hω' ↦ by
      have hlt : c_t < ‖x⁻¹ • V₀ ω'‖ := hD_sub ω hω'
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx0, lt_inv_mul_iff₀ hx0,
        mul_comm] at hlt
      exact hlt
    exact (div_le_div_of_nonneg_right (measureReal_mono hsub_ω (measure_ne_top P _))
      measureReal_nonneg).trans (hpot x hx c_t hct_pos)
  have hdom := tendsto_integral_filter_of_dominated_convergence (μ := P) (fun _ ↦ M_dom)
    ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦
      ((h_meas_set x).ennreal_toReal.div_const (f x)).aestronglyMeasurable)
    h_bound_F (integrable_const M_dom) h_ptwise
  have h_bound_lim : ∀ ω, μ_R.real (D ω) ≤ (2 * Real.sqrt d / r) ^ α * (γ ^ α) ^ t := fun ω ↦ by
    calc μ_R.real (D ω)
        ≤ μ_R.real {x | c_t < ‖x‖} := measureReal_mono (hD_sub ω)
          (mrvLimitMeasure_norm_gt hMRV.α_pos P_Θ hct_pos ▸ ENNReal.ofReal_lt_top).ne
      _ = c_t ^ (-α) := by
          rw [measureReal_def, mrvLimitMeasure_norm_gt hMRV.α_pos P_Θ hct_pos,
            ENNReal.toReal_ofReal (Real.rpow_nonneg hct_pos.le _)]
      _ = (2 * Real.sqrt d / r) ^ α * (γ ^ α) ^ t := by
          dsimp [c_t]
          rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
            show 2 * Real.sqrt d * γ ^ t / r = (2 * Real.sqrt d / r) * γ ^ t by ring,
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul hγ.le, mul_comm (t : ℝ) α, Real.rpow_mul hγ.le, Real.rpow_natCast]
  have h_aesm_lim : AEStronglyMeasurable (fun ω ↦ μ_R.real (D ω)) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n : ℕ ↦
      ((h_meas_set ((n : ℝ) + 1)).ennreal_toReal.div_const
        (f ((n : ℝ) + 1))).aestronglyMeasurable)
      (h_ptwise.mono fun ω hω ↦ hω.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
  have h_int_lim : Integrable (fun ω ↦ μ_R.real (D ω)) P :=
    Integrable.of_bound h_aesm_lim ((2 * Real.sqrt d / r) ^ α * (γ ^ α) ^ t)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact h_bound_lim ω)
  refine ⟨hdom.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx0 ↦ ?_), h_int_lim,
    fun ω ↦ ⟨measureReal_nonneg, h_bound_lim ω⟩⟩
  simp_rw [← measureReal_def]; rw [integral_div, h_fubini x hx0]

/-- Tail probability $P\{\|V\| > y\}$ of an a.e.-measurable random vector $V$ vanishes as
$y \to +\infty$. -/
lemma tendsto_norm_gt_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {V : Ω → E} (hV : AEMeasurable V P) :
    Tendsto (fun y : ℝ ↦ P.real {ω | y < ‖V ω‖}) atTop (𝓝 0) := by
  have hi : ⋂ n : ℕ, {ω | (n : ℝ) < ‖V ω‖} = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_forall, not_lt]
    exact exists_nat_ge ‖V ω‖
  have hnat : Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) < ‖V ω‖}) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (μ := P)
      (fun n : ℕ ↦ hV.norm.nullMeasurable measurableSet_Ioi)
      (fun m n hmn ω (hω : (n : ℝ) < ‖V ω‖) ↦ lt_of_le_of_lt (Nat.cast_le.mpr hmn) hω)
      ⟨0, measure_ne_top P _⟩
    have hi' : (⋂ n : ℕ, (fun a ↦ ‖V a‖) ⁻¹' Set.Ioi (n : ℝ)) = ∅ := hi
    rw [hi', measure_empty] at ht
    exact ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht).congr fun _ ↦ rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hnat.comp tendsto_nat_floor_atTop) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
  exact measureReal_mono (fun ω hω ↦ lt_of_le_of_lt (Nat.floor_le hy) hω) (measure_ne_top P _)

/-- Pairwise big-jump negligibility: for distinct indices $t_1 \neq t_2$ and $\eta_1 > 0$,
$P\{\|\mathbf{R}^{(t_1)}\| > \eta_1 x,\, \|\mathbf{R}^{(t_2)}\| > \eta_1 x\} /
P\{\|\mathbf{R}^{(0)}\| > x\} \to 0$ as $x \to +\infty$. -/
lemma tendsto_pair_big_jump_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {RJ : ℕ → Ω → (Fin d → ℝ) × (Fin d → Fin d)}
    (hIndep : iIndepFun RJ P) (hIdent : ∀ t, IdentDistrib (RJ t) (RJ 0) P P)
    {α : ℝ} (hRV : Asymptotics.IsRegularlyVarying
      (fun x ↦ P.real {ω | x < ‖WithLp.toLp 2 (RJ 0 ω).1‖}) (-α))
    {t₁ t₂ : ℕ} (hne : t₁ ≠ t₂) {η₁ : ℝ} (hη₁ : 0 < η₁) :
    Tendsto (fun x ↦
        P.real {ω | η₁ * x < ‖WithLp.toLp 2 (RJ t₁ ω).1‖ ∧
          η₁ * x < ‖WithLp.toLp 2 (RJ t₂ ω).1‖} /
        P.real {ω | x < ‖WithLp.toLp 2 (RJ 0 ω).1‖}) atTop (𝓝 0) := by
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ WithLp.toLp 2 (RJ t ω).1
  have hcont :
      Continuous (fun p : (Fin d → ℝ) × (Fin d → Fin d) ↦ ‖WithLp.toLp 2 p.1‖) :=
    continuous_norm.comp ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp continuous_fst)
  have hind := (hIndep.indepFun hne).comp hcont.measurable hcont.measurable
  have hV₀_ae : AEMeasurable (V 0) P :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp_aemeasurable
      (measurable_fst.comp_aemeasurable (hIdent 0).aemeasurable_fst)
  have hlim : Tendsto (fun x ↦
      (P.real {ω | η₁ * x < ‖V 0 ω‖} / P.real {ω | x < ‖V 0 ω‖}) *
        P.real {ω | η₁ * x < ‖V 0 ω‖}) atTop (𝓝 (η₁ ^ (-α) * 0)) :=
    (hRV.tendsto_div hη₁).mul
      ((tendsto_norm_gt_zero hV₀_ae).comp (tendsto_id.const_mul_atTop hη₁))
  rw [mul_zero] at hlim
  refine hlim.congr (fun x ↦ ?_)
  have hinter : {ω | η₁ * x < ‖WithLp.toLp 2 (RJ t₁ ω).1‖ ∧
      η₁ * x < ‖WithLp.toLp 2 (RJ t₂ ω).1‖} =
      (((fun p : (Fin d → ℝ) × (Fin d → Fin d) ↦ ‖WithLp.toLp 2 p.1‖) ∘ RJ t₁) ⁻¹'
        Set.Ioi (η₁ * x)) ∩
      (((fun p : (Fin d → ℝ) × (Fin d → Fin d) ↦ ‖WithLp.toLp 2 p.1‖) ∘ RJ t₂) ⁻¹'
        Set.Ioi (η₁ * x)) := rfl
  rw [hinter]
  simp only [measureReal_def]
  rw [hind.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi,
    ENNReal.toReal_mul]
  have hid1 := ((hIdent t₁).comp hcont.measurable).measure_mem_eq measurableSet_Ioi
    (s := Set.Ioi (η₁ * x))
  have hid2 := ((hIdent t₂).comp hcont.measurable).measure_mem_eq measurableSet_Ioi
    (s := Set.Ioi (η₁ * x))
  have heq1 :
      (P (((fun p : (Fin d → ℝ) × (Fin d → Fin d) ↦ ‖WithLp.toLp 2 p.1‖) ∘ RJ t₁) ⁻¹'
        Set.Ioi (η₁ * x))).toReal = (P {ω | η₁ * x < ‖V 0 ω‖}).toReal :=
    congr_arg ENNReal.toReal hid1
  have heq2 :
      (P (((fun p : (Fin d → ℝ) × (Fin d → Fin d) ↦ ‖WithLp.toLp 2 p.1‖) ∘ RJ t₂) ⁻¹'
        Set.Ioi (η₁ * x))).toReal = (P {ω | η₁ * x < ‖V 0 ω‖}).toReal :=
    congr_arg ENNReal.toReal hid2
  rw [heq1, heq2, mul_div_right_comm]

/-- Existence of vanishing outer and inner metric thickening sequences around a nonempty set
$C$ bounded away from the origin that preserve expected boundary continuity and approximate the
series limit measure of $C$. -/
lemma exists_good_thickening_seq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {RJ : ℕ → Ω → (Fin d → ℝ) × (Fin d → Fin d)}
    (hIdent : ∀ s, IdentDistrib (RJ s) (RJ 0) P P)
    {α : ℝ} (hα : 0 < α)
    (P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    [IsProbabilityMeasure P_Θ]
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC_ne : C.Nonempty)
    {r : ℝ} (hr_pos : 0 < r) (hr_le : ∀ z ∈ C, r ≤ ‖z‖)
    (hC_cont : ∀ t : ℕ, (∫ ω, ((mrvLimitMeasure α P_Θ) {x |
      WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ x.ofLp) ∈
        frontier C}).toReal ∂P) = 0) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n ∧ δ n < r / 2) ∧
      (∀ n, MeasurableSet (Metric.thickening (δ n) C)) ∧
      (∀ n, ∀ z ∈ Metric.thickening (δ n) C, r / 2 ≤ ‖z‖) ∧
      (∀ n, MeasurableSet (Metric.thickening (δ n) Cᶜ)ᶜ) ∧
      (∀ n, (Metric.thickening (δ n) Cᶜ)ᶜ ⊆ C) ∧
      (∀ n t : ℕ, (∫ ω, ((mrvLimitMeasure α P_Θ) {x |
        WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ x.ofLp) ∈
          frontier (Metric.thickening (δ n) C)}).toReal ∂P) = 0) ∧
      (∀ n t : ℕ, (∫ ω, ((mrvLimitMeasure α P_Θ) {x |
        WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ x.ofLp) ∈
          frontier (Metric.thickening (δ n) Cᶜ)ᶜ}).toReal ∂P) = 0) ∧
      Tendsto (fun n ↦ ∑' t : ℕ, ∫ ω, (mrvLimitMeasure α P_Θ).real {x |
        WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ x.ofLp) ∈
          Metric.thickening (δ n) C} ∂P)
        atTop (𝓝 (∑' t : ℕ, ∫ ω, (mrvLimitMeasure α P_Θ).real {x |
          WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ x.ofLp) ∈ C} ∂P)) ∧
      Tendsto (fun n ↦ ∑' t : ℕ, ∫ ω, (mrvLimitMeasure α P_Θ).real {x |
        WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ x.ofLp) ∈
          (Metric.thickening (δ n) Cᶜ)ᶜ} ∂P)
        atTop (𝓝 (∑' t : ℕ, ∫ ω, (mrvLimitMeasure α P_Θ).real {x |
          WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ x.ofLp) ∈ C} ∂P)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ_R := mrvLimitMeasure α P_Θ
  have : SigmaFinite μ_R := sigmaFinite_mrvLimitMeasure hα P_Θ
  have hd_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  let A_t : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ :=
    fun t ω ↦ bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t
  have hA_ae : ∀ t, AEMeasurable (A_t t) P :=
    fun t ↦ aemeasurable_bellmanProdMat P γ (fun s ↦ (hIdent s).aemeasurable_fst) t
  let A'_t : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun t ↦ (hA_ae t).mk (A_t t)
  let Φ : ℕ → Ω × E → E := fun t p ↦ WithLp.toLp 2 (A'_t t p.1 *ᵥ p.2.ofLp)
  have hΦ_meas : ∀ t, Measurable (Φ t) := fun t ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
      (measurable_mulVec ((hA_ae t).measurable_mk.comp measurable_fst)
        ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp measurable_snd))
  let U_half : Set E := {z | r / 2 ≤ ‖z‖}
  have hU_half_meas : MeasurableSet U_half :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  let Λ : ℕ → Measure E := fun t ↦ ((P.prod μ_R).restrict (Φ t ⁻¹' U_half)).map (Φ t)
  have hΛ_fin : ∀ t, IsFiniteMeasure (Λ t) := fun t ↦ ⟨by
    rw [Measure.map_apply (hΦ_meas t) MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Measure.prod_apply ((hΦ_meas t) hU_half_meas)]
    let c_t : ℝ := (r / 2) / (2 * Real.sqrt d * γ ^ t)
    have hct_pos : 0 < c_t := by positivity
    have hae_le : ∀ᵐ ω ∂P, μ_R (Prod.mk ω ⁻¹' (Φ t ⁻¹' U_half)) ≤ μ_R {x | c_t < ‖x‖} :=
      (hA_ae t).ae_eq_mk.mono fun ω hω ↦ measure_mono fun x hx ↦
        norm_gt_ct_of_mem_closure hγ0 (A_t t ω) t
          (fun y ↦ norm_prod_bellmanMatrix_mulVec_le hγ0.le _ t y.ofLp) (half_pos hr_pos)
          (fun _ hz ↦ hz)
          (subset_closure (by
            simpa only [Set.mem_preimage, Φ, A'_t, U_half, ← hω] using hx))
    refine lt_of_le_of_lt (lintegral_mono_ae hae_le) ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact mrvLimitMeasure_norm_gt hα P_Θ hct_pos ▸ ENNReal.ofReal_lt_top⟩
  let Λ_tot : Measure E := Measure.sum Λ
  have hBad1 : {δ : ℝ | Λ_tot (frontier (Metric.thickening δ C)) ≠ 0}.Countable := by
    simpa only [← pos_iff_ne_zero] using
      Measure.countable_meas_pos_of_disjoint_iUnion (fun _ ↦ isClosed_frontier.measurableSet)
        (Metric.frontier_thickening_disjoint C)
  have hBad2 : {δ : ℝ | Λ_tot (frontier (Metric.thickening δ Cᶜ)) ≠ 0}.Countable := by
    simpa only [← pos_iff_ne_zero] using
      Measure.countable_meas_pos_of_disjoint_iUnion (fun _ ↦ isClosed_frontier.measurableSet)
        (Metric.frontier_thickening_disjoint Cᶜ)
  have hex : ∀ n : ℕ, ∃ δ ∈ Set.Ioo (0 : ℝ) (min (r / 2) (1 / ((n : ℝ) + 1))),
      Λ_tot (frontier (Metric.thickening δ C)) = 0 ∧
      Λ_tot (frontier (Metric.thickening δ Cᶜ)) = 0 := by
    intro n
    let b : ℝ := min (r / 2) (1 / ((n : ℝ) + 1))
    have hb_pos : 0 < b := lt_min (half_pos hr_pos) (by positivity)
    have hvol : 0 < volume (Set.Ioo (0 : ℝ) b \
        ({δ | Λ_tot (frontier (Metric.thickening δ C)) ≠ 0} ∪
          {δ | Λ_tot (frontier (Metric.thickening δ Cᶜ)) ≠ 0})) := by
      rw [measure_sdiff_null ((hBad1.union hBad2).measure_zero volume), Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hb_pos)
    obtain ⟨δ, hδ_mem, hδ_not⟩ := nonempty_of_measure_ne_zero hvol.ne'
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hδ_not
    exact ⟨δ, hδ_mem, hδ_not⟩
  choose δ hδ_mem hδ_null1 hδ_null2 using hex
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ (hδ_mem n).1
  have hδ_lt_r2 : ∀ n, δ n < r / 2 := fun n ↦ (hδ_mem n).2.trans_le (min_le_left _ _)
  have hδ_lim : Tendsto δ atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
    (fun n ↦ (hδ_pos n).le) (fun n ↦ (hδ_mem n).2.le.trans (min_le_right _ _))
  have hplus_sub : ∀ n, ∀ z ∈ Metric.thickening (δ n) C, r / 2 ≤ ‖z‖ := by
    intro n z hz
    obtain ⟨w, hwC, hzw⟩ := Metric.mem_thickening_iff.mp hz
    have hw_le := hr_le w hwC
    have htri : ‖w‖ ≤ ‖z‖ + dist w z := by
      simpa [dist_eq_norm] using norm_add_le z (w - z)
    rw [dist_comm] at htri
    linarith [hδ_lt_r2 n]
  have hminus_sub : ∀ n, (Metric.thickening (δ n) Cᶜ)ᶜ ⊆ C :=
    fun n ↦ compl_subset_comm.mp (Metric.self_subset_thickening (hδ_pos n) Cᶜ)
  have hΛ_zero_imp : ∀ {F : Set E}, MeasurableSet F → F ⊆ U_half →
      Λ_tot F = 0 → ∀ t : ℕ, (∫ ω, (μ_R {x |
        WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ F}).toReal ∂P) = 0 := by
    intro F hF hF_sub htot t
    have hΛt0 : Λ t F = 0 := le_antisymm
      ((Measure.le_sum Λ t F).trans (by rw [htot])) bot_le
    rw [Measure.map_apply (hΦ_meas t) hF, Measure.restrict_apply ((hΦ_meas t) hF),
      ← Set.preimage_inter, Set.inter_eq_self_of_subset_left hF_sub,
      Measure.prod_apply ((hΦ_meas t) hF)] at hΛt0
    have hae_enn :=
      (lintegral_eq_zero_iff (measurable_measure_prodMk_left ((hΦ_meas t) hF))).mp hΛt0
    refine integral_eq_zero_of_ae ((hae_enn.and (hA_ae t).ae_eq_mk).mono fun ω ⟨h1, h2⟩ ↦ ?_)
    have heq :
        {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ F} = Prod.mk ω ⁻¹' (Φ t ⁻¹' F) := by
      ext x; simp [Φ, A'_t, h2]
    have h1' : μ_R (Prod.mk ω ⁻¹' (Φ t ⁻¹' F)) = 0 := h1
    dsimp only
    rw [heq, h1', ENNReal.toReal_zero]
    rfl
  have h_front_plus_zero : ∀ n t : ℕ, (∫ ω, (μ_R {x |
      WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ frontier (Metric.thickening (δ n) C)}).toReal ∂P) =
      0 :=
    fun n t ↦ hΛ_zero_imp isClosed_frontier.measurableSet
      (((isClosed_le continuous_const continuous_norm).closure_subset_iff.mpr
        (hplus_sub n)).trans' frontier_subset_closure) (hδ_null1 n) t
  have h_front_minus_zero : ∀ n t : ℕ, (∫ ω, (μ_R {x |
      WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈
        frontier (Metric.thickening (δ n) Cᶜ)ᶜ}).toReal ∂P) = 0 := by
    intro n t
    rw [frontier_compl]
    refine hΛ_zero_imp isClosed_frontier.measurableSet (fun z hz ↦ ?_) (hδ_null2 n) t
    have hsub_c : {w : E | ‖w‖ < r / 2} ⊆ Cᶜ := fun w hw hwC ↦
      absurd (hr_le w hwC) (not_le_of_gt (lt_trans hw (half_lt_self hr_pos)))
    have hint : {w : E | ‖w‖ < r / 2} ⊆ interior (Metric.thickening (δ n) Cᶜ) :=
      (interior_maximal hsub_c (isOpen_lt continuous_norm continuous_const)).trans
        (interior_mono (Metric.self_subset_thickening (hδ_pos n) Cᶜ))
    exact not_lt.mp fun (hlt : ‖z‖ < r / 2) ↦ hz.2 (hint hlt)
  have hCc_ne : Cᶜ.Nonempty :=
    ⟨0, fun h0 ↦ by have := hr_le 0 h0; rw [norm_zero] at this; linarith⟩
  have h_pt_plus : ∀ z ∉ frontier C,
      Tendsto (fun n ↦ (Metric.thickening (δ n) C).indicator (fun _ ↦ (1 : ℝ)) z) atTop
        (𝓝 (C.indicator (fun _ ↦ (1 : ℝ)) z)) := by
    intro z hz_fr
    by_cases hzC : z ∈ C
    · simp only [Set.indicator_of_mem hzC,
        Set.indicator_of_mem (Metric.self_subset_thickening (hδ_pos _) C hzC), tendsto_const_nhds]
    · simp only [Set.indicator_of_notMem hzC]
      have hz_not_cl : z ∉ closure C :=
        fun hcl ↦ hz_fr ⟨hcl, fun hint ↦ hzC (interior_subset hint)⟩
      have hinf_pos : 0 < Metric.infDist z C :=
        lt_of_le_of_ne Metric.infDist_nonneg
          (Ne.symm ((Metric.mem_closure_iff_infDist_zero hC_ne).not.mp hz_not_cl))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hδ_lim.eventually (gt_mem_nhds hinf_pos)] with n hn
      rw [Set.indicator_of_notMem
        (fun hm ↦ not_le_of_gt ((Metric.mem_thickening_iff_infDist_lt hC_ne).mp hm) hn.le)]
  have h_pt_minus : ∀ z ∉ frontier C,
      Tendsto (fun n ↦ (Metric.thickening (δ n) Cᶜ)ᶜ.indicator (fun _ ↦ (1 : ℝ)) z) atTop
        (𝓝 (C.indicator (fun _ ↦ (1 : ℝ)) z)) := by
    intro z hz_fr
    by_cases hzC : z ∈ C
    · simp only [Set.indicator_of_mem hzC]
      have hz_int : z ∈ interior C := by
        by_contra hnot; exact hz_fr ⟨subset_closure hzC, hnot⟩
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_int
      have hinf_ge : ε ≤ Metric.infDist z Cᶜ := (Metric.le_infDist hCc_ne).mpr fun w hwC ↦ by
        by_contra hlt
        exact hwC (interior_subset
          (hε_sub (Metric.mem_ball.mpr (by rw [dist_comm]; exact not_le.mp hlt))))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards
        [hδ_lim.eventually (gt_mem_nhds (lt_of_lt_of_le hε_pos hinf_ge))] with n hn
      rw [Set.indicator_of_mem
        (fun hm ↦ not_le_of_gt ((Metric.mem_thickening_iff_infDist_lt hCc_ne).mp hm) hn.le)]
    · simp only [Set.indicator_of_notMem hzC,
        Set.indicator_of_notMem (fun hm ↦ hzC (hminus_sub _ hm)), tendsto_const_nhds]
  have h_term_conv : ∀ (S_seq : ℕ → Set E),
      (∀ n, MeasurableSet (S_seq n)) → (∀ n, ∀ z ∈ S_seq n, r / 2 ≤ ‖z‖) →
      (∀ z ∉ frontier C, Tendsto (fun n ↦ (S_seq n).indicator (fun _ ↦ (1 : ℝ)) z) atTop
        (𝓝 (C.indicator (fun _ ↦ (1 : ℝ)) z))) →
      ∀ t : ℕ,
        Tendsto (fun n ↦ ∫ ω, μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ S_seq n} ∂P)
          atTop (𝓝 (∫ ω, μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ C} ∂P)) ∧
        ∀ n, ‖∫ ω, μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ S_seq n} ∂P‖ ≤
          (4 * Real.sqrt d / r) ^ α * (γ ^ α) ^ t := by
    intro S_seq hS_meas hS_bdd hS_pt t
    let c_t : ℝ := (r / 2) / (2 * Real.sqrt d * γ ^ t)
    have hct_pos : 0 < c_t := by positivity
    let U_t : Set E := {x | c_t < ‖x‖}
    have hUt_meas : MeasurableSet U_t :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    have hUt_fin : μ_R U_t < ⊤ := mrvLimitMeasure_norm_gt hα P_Θ hct_pos ▸ ENNReal.ofReal_lt_top
    have hUt_int : Integrable (U_t.indicator (1 : E → ℝ)) μ_R :=
      (integrableOn_const (C := (1 : ℝ)) hUt_fin.ne).integrable_indicator hUt_meas
    have h_dom_t : ∀ (ω : Ω) (n : ℕ),
        μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ S_seq n} ≤
          (4 * Real.sqrt d / r) ^ α * (γ ^ α) ^ t := by
      intro ω n
      have hsub : {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ S_seq n} ⊆ U_t := fun x hx ↦
        norm_gt_ct_of_mem_closure hγ0 (A_t t ω) t
          (fun y ↦ norm_prod_bellmanMatrix_mulVec_le hγ0.le _ t y.ofLp)
          (half_pos hr_pos) (hS_bdd n) (subset_closure hx)
      calc μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ S_seq n}
          ≤ μ_R.real U_t := measureReal_mono hsub hUt_fin.ne
        _ = c_t ^ (-α) := by
            rw [measureReal_def, mrvLimitMeasure_norm_gt hα P_Θ hct_pos,
              ENNReal.toReal_ofReal (Real.rpow_nonneg hct_pos.le _)]
        _ = (4 * Real.sqrt d / r) ^ α * (γ ^ α) ^ t := by
            dsimp [c_t]
            rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
              show 2 * Real.sqrt d * γ ^ t / (r / 2) = (4 * Real.sqrt d / r) * γ ^ t by ring,
              Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
              ← Real.rpow_mul hγ0.le, mul_comm (t : ℝ) α, Real.rpow_mul hγ0.le, Real.rpow_natCast]
    have hae_ω : ∀ᵐ ω ∂P, μ_R {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ frontier C} = 0 := by
      have hfm : AEMeasurable (fun ω ↦
          (μ_R {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ frontier C}).toReal) P := by
        have hEm : MeasurableSet {p : Matrix (Fin d) (Fin d) ℝ × E |
            WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp) ∈ frontier C} :=
          isClosed_frontier.measurableSet.preimage
            ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
              (measurable_mulVec measurable_fst
                ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp measurable_snd)))
        exact (((measurable_measure_prodMk_left hEm).comp
          (hA_ae t).measurable_mk).aemeasurable.congr
          ((hA_ae t).ae_eq_mk.mono fun ω hω ↦ by
            simp only [Function.comp_apply, ← hω]; rfl)).ennreal_toReal
      have h0 := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        (Integrable.of_bound hfm.aestronglyMeasurable (μ_R.real U_t)
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
            exact ENNReal.toReal_mono hUt_fin.ne (measure_mono fun x hx ↦
              norm_gt_ct_of_mem_closure hγ0 (A_t t ω) t
                (fun y ↦ norm_prod_bellmanMatrix_mulVec_le hγ0.le _ t y.ofLp)
                (half_pos hr_pos) (fun _ hz ↦ (half_lt_self hr_pos).le.trans (hr_le _ hz))
                (frontier_subset_closure hx))))).mp (hC_cont t)
      filter_upwards [h0] with ω hω
      have hfin : μ_R {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ frontier C} < ⊤ :=
        lt_of_le_of_lt (measure_mono fun x hx ↦ norm_gt_ct_of_mem_closure hγ0 (A_t t ω) t
          (fun y ↦ norm_prod_bellmanMatrix_mulVec_le hγ0.le _ t y.ofLp) (half_pos hr_pos)
          (fun _ hz ↦ (half_lt_self hr_pos).le.trans (hr_le _ hz)) (frontier_subset_closure hx))
          hUt_fin
      exact (ENNReal.toReal_eq_zero_iff _).mp hω |>.resolve_right hfin.ne
    have h_pt_ω : ∀ᵐ ω ∂P,
        Tendsto (fun n ↦ μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ S_seq n})
          atTop (𝓝 (μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ C})) := by
      filter_upwards [hae_ω] with ω hω
      let g : E → E := fun x ↦ WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp)
      have hcont_ω : Continuous g := continuous_mulVec_toLp (A_t t ω)
      have h_int_open : MeasurableSet (g ⁻¹' interior C) :=
        (isOpen_interior.preimage hcont_ω).measurableSet
      have h_meas_eq : μ_R (g ⁻¹' C) = μ_R (g ⁻¹' interior C) := by
        refine le_antisymm ?_ (measure_mono (Set.preimage_mono interior_subset))
        calc μ_R (g ⁻¹' C)
            ≤ μ_R (g ⁻¹' interior C ∪ g ⁻¹' frontier C) := measure_mono fun x hxC ↦ by
                by_cases hint : g x ∈ interior C
                · exact Or.inl hint
                · exact Or.inr ⟨subset_closure hxC, hint⟩
          _ ≤ μ_R (g ⁻¹' interior C) + μ_R (g ⁻¹' frontier C) := measure_union_le _ _
          _ = μ_R (g ⁻¹' interior C) := by
              rw [show μ_R (g ⁻¹' frontier C) = 0 from hω, add_zero]
      have hae_not_fr : ∀ᵐ x : E ∂μ_R, g x ∉ frontier C :=
        ae_iff.mpr (by simpa only [not_not] using hω)
      have hdom_x := tendsto_integral_of_dominated_convergence (μ := μ_R)
        (F := fun n ↦ (g ⁻¹' S_seq n).indicator (1 : E → ℝ))
        (f := (g ⁻¹' interior C).indicator (1 : E → ℝ))
        (U_t.indicator (1 : E → ℝ))
        (fun n ↦ (integrableOn_const (C := (1 : ℝ)) (lt_of_le_of_lt (measure_mono fun x hx ↦
          norm_gt_ct_of_mem_closure hγ0 (A_t t ω) t
            (fun y ↦ norm_prod_bellmanMatrix_mulVec_le hγ0.le _ t y.ofLp)
            (half_pos hr_pos) (hS_bdd n) (subset_closure hx))
          hUt_fin).ne).integrable_indicator
          ((hS_meas n).preimage hcont_ω.measurable) |>.aestronglyMeasurable)
        hUt_int
        (fun n ↦ Eventually.of_forall fun x : E ↦ by
          by_cases hx : g x ∈ S_seq n
          · have hxU : x ∈ U_t := norm_gt_ct_of_mem_closure hγ0 (A_t t ω) t
              (fun y ↦ norm_prod_bellmanMatrix_mulVec_le hγ0.le _ t y.ofLp)
              (half_pos hr_pos) (hS_bdd n) (subset_closure hx)
            simp [hx, hxU]
          · simp [hx, Set.indicator_apply]; split_ifs <;> norm_num)
        (hae_not_fr.mono fun x hx ↦ by
          have hlim := hS_pt (g x) hx
          have hind_eq : C.indicator (fun _ ↦ (1 : ℝ)) (g x) =
              (interior C).indicator (fun _ ↦ (1 : ℝ)) (g x) := by
            by_cases hxC : g x ∈ C
            · have hx_int : g x ∈ interior C := by
                by_contra hnot; exact hx ⟨subset_closure hxC, hnot⟩
              simp [hxC, hx_int]
            · have hx_not_int : g x ∉ interior C := fun hint ↦ hxC (interior_subset hint)
              simp [hxC, hx_not_int]
          rw [hind_eq] at hlim
          exact hlim)
      have h_int_eq : ∀ n, ∫ a, (g ⁻¹' S_seq n).indicator (1 : E → ℝ) a ∂μ_R =
          μ_R.real (g ⁻¹' S_seq n) :=
        fun n ↦ integral_indicator_one ((hS_meas n).preimage hcont_ω.measurable)
      have h_int_C : ∫ a, (g ⁻¹' interior C).indicator (1 : E → ℝ) a ∂μ_R =
          μ_R.real (g ⁻¹' C) := by
        rw [integral_indicator_one h_int_open, measureReal_def, ← h_meas_eq]
        rfl
      rw [h_int_C] at hdom_x
      exact hdom_x.congr fun n ↦ h_int_eq n
    have h_meas_ω : ∀ B : Set E, MeasurableSet B →
        AEMeasurable (fun ω ↦ μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ B}) P :=
      fun B hB ↦ by
        have hEm : MeasurableSet {p : Matrix (Fin d) (Fin d) ℝ × E |
            WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp) ∈ B} :=
          hB.preimage ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
            (measurable_mulVec measurable_fst
              ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp measurable_snd)))
        exact (((measurable_measure_prodMk_left hEm).comp
          (hA_ae t).measurable_mk).aemeasurable.congr
          ((hA_ae t).ae_eq_mk.mono fun ω hω ↦ by
            simp only [Function.comp_apply, ← hω]; rfl)).ennreal_toReal
    have h_int_conv : Tendsto
        (fun n ↦ ∫ ω, μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ S_seq n} ∂P)
        atTop (𝓝 (∫ ω, μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ C} ∂P)) :=
      tendsto_integral_of_dominated_convergence (μ := P)
        (fun _ ↦ (4 * Real.sqrt d / r) ^ α * (γ ^ α) ^ t)
        (fun n ↦ (h_meas_ω (S_seq n) (hS_meas n)).aestronglyMeasurable)
        (integrable_const _)
        (fun n ↦ Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact h_dom_t ω n)
        h_pt_ω
    refine ⟨h_int_conv, fun n ↦ ?_⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ measureReal_nonneg)]
    calc ∫ ω, μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ S_seq n} ∂P
        ≤ ∫ _ : Ω, (4 * Real.sqrt d / r) ^ α * (γ ^ α) ^ t ∂P :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ measureReal_nonneg)
            (integrable_const _) (Eventually.of_forall fun ω ↦ h_dom_t ω n)
      _ = (4 * Real.sqrt d / r) ^ α * (γ ^ α) ^ t := by simp
  have h_sum_dom : Summable (fun t : ℕ ↦ (4 * Real.sqrt d / r) ^ α * (γ ^ α) ^ t) :=
    (summable_geometric_of_lt_one (Real.rpow_nonneg hγ0.le _)
      (Real.rpow_lt_one hγ0.le hγ1 hα)).mul_left _
  refine ⟨δ, fun n ↦ ⟨hδ_pos n, hδ_lt_r2 n⟩, fun _ ↦ Metric.isOpen_thickening.measurableSet,
    hplus_sub, fun _ ↦ Metric.isOpen_thickening.measurableSet.compl, hminus_sub,
    h_front_plus_zero, h_front_minus_zero, ?_, ?_⟩
  · exact tendsto_tsum_of_dominated_convergence h_sum_dom
      (fun t ↦ (h_term_conv (fun n ↦ Metric.thickening (δ n) C)
        (fun _ ↦ Metric.isOpen_thickening.measurableSet) hplus_sub h_pt_plus t).1)
      (Eventually.of_forall fun n t ↦ (h_term_conv (fun n ↦ Metric.thickening (δ n) C)
        (fun _ ↦ Metric.isOpen_thickening.measurableSet) hplus_sub h_pt_plus t).2 n)
  · exact tendsto_tsum_of_dominated_convergence h_sum_dom
      (fun t ↦ (h_term_conv (fun n ↦ (Metric.thickening (δ n) Cᶜ)ᶜ)
        (fun _ ↦ Metric.isOpen_thickening.measurableSet.compl)
        (fun n z hz ↦ (half_lt_self hr_pos).le.trans (hr_le z (hminus_sub n hz)))
        h_pt_minus t).1)
      (Eventually.of_forall fun n t ↦ (h_term_conv (fun n ↦ (Metric.thickening (δ n) Cᶜ)ᶜ)
        (fun _ ↦ Metric.isOpen_thickening.measurableSet.compl)
        (fun n z hz ↦ (half_lt_self hr_pos).le.trans (hr_le z (hminus_sub n hz)))
        h_pt_minus t).2 n)

end BellmanSeries

end Papers.arxiv_2202_00081
