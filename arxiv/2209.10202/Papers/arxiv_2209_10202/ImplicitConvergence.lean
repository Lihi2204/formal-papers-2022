module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramzi May, "Viscosity approximation method
   for a variational problem", arXiv:2209.10202 (v1), https://arxiv.org/abs/2209.10202. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10202.Preliminaries

import PaperLib.Analysis.Convex.AdjointRangeRepresenter
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Sequences
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Implicit Viscosity Approximation Method

Formalization of Section 3 of Ramzi May, *Viscosity approximation method for a variational
problem* (`arXiv:2209.10202v1`), verified under standard Lean axioms:

1. **Viscosity forward-backward operator (`viscosityOp`)**: definition
   `T_{t,\mu}(x) = t • f x + (1 - t) • S (P_Q(x - \mu • A x))`, self-mapping property on `Q`
   (`viscosityOp_mem`), and fixed-point evaluation `T_{t,\mu}(q) = t • f q + (1 - t) • q` on
   `commonSolSet Q S A` (`viscosityOp_eq_of_mem_commonSolSet`).
2. **Contraction estimate (`norm_viscosityOp_sub_le`, Lemma 3.1)**: for `t ∈ [0, 1]` and
   `\mu ∈ [0, 2\nu]`, `T_{t,\mu}` is Lipschitz on `Q` with constant `1 - (1 - \rho) * t`, which
   lies in `[0, 1)` whenever `t ∈ (0, 1]`.
3. **Implicit viscosity curve & strong convergence (`existsUnique_implicitViscosityStep`,
   `implicitViscosityCurve`, `tendsto_implicitViscosityCurve`, Theorem 3.1)**: for any
   `t ∈ (0, 1]` and `\mu ∈ [0, 2\nu]`, the implicit equation `x = T_{t,\mu}(x)` admits a unique
   solution `x ∈ Q` (covering both Introduction eq. `(1.6)` and Theorem 3.1). For any step-size
   function `\lambda : \mathbb{R} \to \mathbb{R}` mapping `(0, 1)` into `[a, b] \subset (0, 2\nu)`,
   the family `{x_t}_{0 < t < 1}` of solutions to `x_t = T_{t,\lambda(t)}(x_t)` is bounded and
   converges strongly in `H` as `t \to 0^+` to the unique solution `q* = variationalSol ...` of
   the variational problem `(VP)`.

## Main declarations

- `Papers.arxiv_2209_10202.viscosityOp`, `Papers.arxiv_2209_10202.viscosityOp_def`,
  `Papers.arxiv_2209_10202.viscosityOp_mem`,
  `Papers.arxiv_2209_10202.viscosityOp_eq_of_mem_commonSolSet`.
- `Papers.arxiv_2209_10202.norm_viscosityOp_sub_le`,
  `Papers.arxiv_2209_10202.viscosityContractionCoeff_nonneg`,
  `Papers.arxiv_2209_10202.viscosityContractionCoeff_lt_one`.
- `Papers.arxiv_2209_10202.existsUnique_implicitViscosityStep`,
  `Papers.arxiv_2209_10202.implicitViscosityCurve`,
  `Papers.arxiv_2209_10202.implicitViscosityCurve_mem`,
  `Papers.arxiv_2209_10202.implicitViscosityCurve_eq`,
  `Papers.arxiv_2209_10202.implicitViscosityCurve_unique`,
  `Papers.arxiv_2209_10202.norm_implicitViscosityCurve_sub_le`,
  `Papers.arxiv_2209_10202.tendsto_implicitViscosityCurve`.

## Source correspondence

Anchored to
`Viscosity_approximation_method_for_a_variational_prblem.tex`
(`arXiv:2209.10202v1`, Section 3):
- Lemma 3.1: `viscosityOp`, `viscosityOp_def`, `viscosityOp_mem`,
  `norm_viscosityOp_sub_le`, `viscosityContractionCoeff_nonneg`,
  `viscosityContractionCoeff_lt_one`.
- Identity: `viscosityOp_eq_of_mem_commonSolSet`.
- Introduction eq. `(1.6)` and Theorem 3.1:
  `existsUnique_implicitViscosityStep` (for `t ∈ (0, 1]`, `\mu ∈ [0, 2\nu]`),
  `implicitViscosityCurve`, `implicitViscosityCurve_mem`, `implicitViscosityCurve_eq`,
  `implicitViscosityCurve_unique`, `norm_implicitViscosityCurve_sub_le`,
  `tendsto_implicitViscosityCurve` (for `t ∈ (0, 1)`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_10202

open Filter Set Topology
open scoped InnerProductSpace NNReal

section ViscosityOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Viscosity forward-backward operator
`T_{t,\mu}(x) = t • f x + (1 - t) • S (P_Q(x - \mu • A x))`. -/
noncomputable def viscosityOp (Q : Set H) (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) (S A f : H → H) (t μ : ℝ) (x : H) : H :=
  t • f x + (1 - t) • S (projGradientStep Q hQ_ne hQ_cl hQ_conv A μ x)

/-- Definitional unfolding of `viscosityOp`. -/
theorem viscosityOp_def (Q : Set H) (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) (S A f : H → H) (t μ : ℝ) (x : H) :
    viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t μ x =
      t • f x + (1 - t) • S (projGradientStep Q hQ_ne hQ_cl hQ_conv A μ x) := rfl

/-- When `t ∈ [0, 1]` and both `S` and `f` map `Q` into `Q`, the convex combination
`viscosityOp ... t μ x` lies in `Q` for every `x ∈ Q`. -/
theorem viscosityOp_mem (Q : Set H) (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A f : H → H}
    (hS_maps : ∀ x ∈ Q, S x ∈ Q) (hf_maps : ∀ x ∈ Q, f x ∈ Q)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (μ : ℝ) {x : H} (hx : x ∈ Q) :
    viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t μ x ∈ Q := by
  rw [viscosityOp_def]
  exact hQ_conv (hf_maps x hx) (hS_maps _ (projGradientStep_mem Q hQ_ne hQ_cl hQ_conv A μ x))
    ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)

/-- For any common solution `q ∈ commonSolSet Q S A` and `0 < μ`,
`viscosityOp ... t μ q = t • f q + (1 - t) • q`. -/
theorem viscosityOp_eq_of_mem_commonSolSet {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A f : H → H} {q : H} (hq : q ∈ commonSolSet Q S A)
    (t : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t μ q = t • f q + (1 - t) • q := by
  obtain ⟨hqQ, hSq, hqVI⟩ := mem_commonSolSet_iff.mp hq
  have hq_vi : q ∈ viSolSet Q A := mem_viSolSet_iff.mpr ⟨hqQ, hqVI⟩
  rw [← fixedPointsOn_projGradientStep_eq_viSolSet hQ_ne hQ_cl hQ_conv hμ,
    mem_fixedPointsOn_iff] at hq_vi
  rw [viscosityOp_def, hq_vi.2, hSq]

/-- **Lemma 3.1**: for `t ∈ [0, 1]` and `μ ∈ [0, 2 * ν]`, `viscosityOp ... t μ` is Lipschitz on
`Q` with constant `1 - (1 - ρ) * t`. -/
theorem norm_viscosityOp_sub_le {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A f : H → H} (hS : IsNonexpansiveOn Q S)
    {ν : ℝ} (hA : MonotoneOperator.IsCocoerciveOn Q ν A)
    {ρ : ℝ} (hf : IsContractionOn Q ρ f)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) (2 * ν))
    {x y : H} (hx : x ∈ Q) (hy : y ∈ Q) :
    ‖viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t μ x -
        viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t μ y‖ ≤
      (1 - (1 - ρ) * t) * ‖x - y‖ := by
  have hrewrite :
      viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t μ x -
        viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t μ y =
      t • (f x - f y) +
        (1 - t) • (S (projGradientStep Q hQ_ne hQ_cl hQ_conv A μ x) -
          S (projGradientStep Q hQ_ne hQ_cl hQ_conv A μ y)) := by
    simp only [viscosityOp_def, smul_sub]
    abel
  rw [hrewrite]
  have h1 : ‖f x - f y‖ ≤ ρ * ‖x - y‖ := hf.2.2 hx hy
  have h2 :
      ‖S (projGradientStep Q hQ_ne hQ_cl hQ_conv A μ x) -
          S (projGradientStep Q hQ_ne hQ_cl hQ_conv A μ y)‖ ≤
        ‖projGradientStep Q hQ_ne hQ_cl hQ_conv A μ x -
          projGradientStep Q hQ_ne hQ_cl hQ_conv A μ y‖ :=
    hS (projGradientStep_mem Q hQ_ne hQ_cl hQ_conv A μ x)
      (projGradientStep_mem Q hQ_ne hQ_cl hQ_conv A μ y)
  have h3 :
      ‖projGradientStep Q hQ_ne hQ_cl hQ_conv A μ x -
          projGradientStep Q hQ_ne hQ_cl hQ_conv A μ y‖ ≤ ‖x - y‖ :=
    isNonexpansiveOn_projGradientStep hQ_ne hQ_cl hQ_conv hA hμ.1 hμ.2 hx hy
  have ht0 : 0 ≤ t := ht.1
  have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  calc
    ‖t • (f x - f y) +
        (1 - t) • (S (projGradientStep Q hQ_ne hQ_cl hQ_conv A μ x) -
          S (projGradientStep Q hQ_ne hQ_cl hQ_conv A μ y))‖
      ≤ ‖t • (f x - f y)‖ +
          ‖(1 - t) • (S (projGradientStep Q hQ_ne hQ_cl hQ_conv A μ x) -
            S (projGradientStep Q hQ_ne hQ_cl hQ_conv A μ y))‖ := norm_add_le _ _
    _ = t * ‖f x - f y‖ +
          (1 - t) * ‖S (projGradientStep Q hQ_ne hQ_cl hQ_conv A μ x) -
            S (projGradientStep Q hQ_ne hQ_cl hQ_conv A μ y)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ht0, abs_of_nonneg h1t0]
    _ ≤ t * (ρ * ‖x - y‖) + (1 - t) * ‖x - y‖ := by
        gcongr
        exact h2.trans h3
    _ = (1 - (1 - ρ) * t) * ‖x - y‖ := by ring

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Nonnegativity of the contraction coefficient `1 - (1 - ρ) * t` for `t ∈ (0, 1]` and
`0 ≤ ρ < 1`. -/
theorem viscosityContractionCoeff_nonneg {Q : Set H} {ρ : ℝ} {f : H → H}
    (hf : IsContractionOn Q ρ f) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ 1 - (1 - ρ) * t := by
  have h1 : 0 ≤ 1 - ρ := by linarith [hf.2.1]
  have h2 : 1 - ρ ≤ 1 := by linarith [hf.1]
  nlinarith [ht.1, ht.2]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Strict inequality `1 - (1 - ρ) * t < 1` for `t ∈ (0, 1]` and `0 ≤ ρ < 1`. -/
theorem viscosityContractionCoeff_lt_one {Q : Set H} {ρ : ℝ} {f : H → H}
    (hf : IsContractionOn Q ρ f) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    1 - (1 - ρ) * t < 1 := by
  have h1 : 0 < 1 - ρ := sub_pos.mpr hf.2.1
  have h2 : 0 < (1 - ρ) * t := mul_pos h1 ht.1
  linarith

end ViscosityOperator

section ImplicitConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Squared norm convexity inequality for convex combinations `t • u + (1 - t) • v` in an inner
product space when `t ∈ [0, 1]`. -/
private lemma norm_convexComb_sq_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (u v : H) :
    ‖t • u + (1 - t) • v‖ ^ 2 ≤ t * ‖u‖ ^ 2 + (1 - t) * ‖v‖ ^ 2 := by
  have ht0 : 0 ≤ t := ht.1
  have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hsq : 0 ≤ t * (1 - t) * ‖u - v‖ ^ 2 := by positivity
  rw [@norm_add_sq ℝ, @norm_sub_sq ℝ, norm_smul, norm_smul, inner_smul_left, inner_smul_right] at *
  simp only [RCLike.re_to_real, Real.norm_eq_abs, conj_trivial] at *
  nlinarith [sq_abs t, sq_abs (1 - t)]

omit [CompleteSpace H] in
/-- Upper bound for `‖u + v‖ ^ 2` via `‖u‖ ^ 2 + 2 * ⟪v, u + v⟫_ℝ`. -/
private lemma norm_add_sq_le_add_two_inner (u v : H) :
    ‖u + v‖ ^ 2 ≤ ‖u‖ ^ 2 + 2 * ⟪v, u + v⟫_ℝ := by
  rw [@norm_add_sq ℝ, inner_add_right, real_inner_comm v u]
  simp only [RCLike.re_to_real, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖v‖]

/-- **Existence & Uniqueness of Implicit Viscosity Step**: for every `t ∈ (0, 1]` and
`μ ∈ [0, 2 * ν]`, the implicit viscosity equation `x = T_{t, μ}(x)` has a unique solution
`x ∈ Q`. -/
theorem existsUnique_implicitViscosityStep {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A f : H → H}
    (hS_maps : ∀ x ∈ Q, S x ∈ Q) (hS : IsNonexpansiveOn Q S)
    {ν : ℝ} (hA : MonotoneOperator.IsCocoerciveOn Q ν A)
    (hf_maps : ∀ x ∈ Q, f x ∈ Q) {ρ : ℝ} (hf : IsContractionOn Q ρ f)
    {t μ : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) (2 * ν)) :
    ∃! x ∈ Q, x = viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t μ x := by
  have : Nonempty Q := hQ_ne.to_subtype
  have : CompleteSpace Q := hQ_cl.completeSpace_coe
  have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
  let Φ : Q → Q := fun x ↦
    ⟨viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t μ x.1,
      viscosityOp_mem Q hQ_ne hQ_cl hQ_conv hS_maps hf_maps ht_icc μ x.2⟩
  set k : ℝ := 1 - (1 - ρ) * t
  have hk0 : 0 ≤ k := viscosityContractionCoeff_nonneg hf ht
  have hk1 : k < 1 := viscosityContractionCoeff_lt_one hf ht
  have hΦ_lip : LipschitzWith ⟨k, hk0⟩ Φ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    change dist (viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t μ x.1)
      (viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t μ y.1) ≤ k * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_viscosityOp_sub_le hQ_ne hQ_cl hQ_conv hS hA hf ht_icc hμ x.2 y.2
  have hΦ_contr : ContractingWith ⟨k, hk0⟩ Φ := ⟨hk1, hΦ_lip⟩
  refine ⟨(hΦ_contr.fixedPoint Φ).1, ⟨(hΦ_contr.fixedPoint Φ).2, ?_⟩, ?_⟩
  · exact (congrArg Subtype.val hΦ_contr.fixedPoint_isFixedPt).symm
  · intro y ⟨hyQ, hy_eq⟩
    have hfix : Function.IsFixedPt Φ ⟨y, hyQ⟩ := Subtype.ext hy_eq.symm
    exact congrArg Subtype.val (hΦ_contr.fixedPoint_unique hfix)

/-- Implicit viscosity curve `t ↦ x_t` defined on `ℝ` by choosing the unique fixed point of
`T_{t, \lambda(t)}` on `Q` for `t ∈ (0, 1)` and a fixed element of `Q` outside `(0, 1)`. -/
noncomputable def implicitViscosityCurve {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A f : H → H}
    (hS_maps : ∀ x ∈ Q, S x ∈ Q) (hS : IsNonexpansiveOn Q S)
    {ν : ℝ} (hA : MonotoneOperator.IsCocoerciveOn Q ν A)
    (hf_maps : ∀ x ∈ Q, f x ∈ Q) {ρ : ℝ} (hf : IsContractionOn Q ρ f)
    {a b : ℝ} (ha : 0 < a) (hb : b < 2 * ν)
    {lam : ℝ → ℝ} (hlam : ∀ t ∈ Set.Ioo (0 : ℝ) 1, lam t ∈ Set.Icc a b) (t : ℝ) : H :=
  by
    classical
    exact if ht : t ∈ Set.Ioo (0 : ℝ) 1 then
      (existsUnique_implicitViscosityStep hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf
        ⟨ht.1, ht.2.le⟩ ⟨le_trans ha.le (hlam t ht).1, le_trans (hlam t ht).2 hb.le⟩).choose
    else hQ_ne.some

/-- Every value of `implicitViscosityCurve` lies in `Q`. -/
theorem implicitViscosityCurve_mem {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A f : H → H}
    (hS_maps : ∀ x ∈ Q, S x ∈ Q) (hS : IsNonexpansiveOn Q S)
    {ν : ℝ} (hA : MonotoneOperator.IsCocoerciveOn Q ν A)
    (hf_maps : ∀ x ∈ Q, f x ∈ Q) {ρ : ℝ} (hf : IsContractionOn Q ρ f)
    {a b : ℝ} (ha : 0 < a) (hb : b < 2 * ν)
    {lam : ℝ → ℝ} (hlam : ∀ t ∈ Set.Ioo (0 : ℝ) 1, lam t ∈ Set.Icc a b) (t : ℝ) :
    implicitViscosityCurve hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb hlam t ∈ Q := by
  classical
  dsimp [implicitViscosityCurve]
  split_ifs with ht
  · exact (existsUnique_implicitViscosityStep hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf
      ⟨ht.1, ht.2.le⟩ ⟨le_trans ha.le (hlam t ht).1, le_trans (hlam t ht).2 hb.le⟩).choose_spec.1.1
  · exact hQ_ne.some_mem

/-- Fixed-point identity `x_t = T_{t, \lambda(t)}(x_t)` for `t ∈ (0, 1)`. -/
theorem implicitViscosityCurve_eq {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A f : H → H}
    (hS_maps : ∀ x ∈ Q, S x ∈ Q) (hS : IsNonexpansiveOn Q S)
    {ν : ℝ} (hA : MonotoneOperator.IsCocoerciveOn Q ν A)
    (hf_maps : ∀ x ∈ Q, f x ∈ Q) {ρ : ℝ} (hf : IsContractionOn Q ρ f)
    {a b : ℝ} (ha : 0 < a) (hb : b < 2 * ν)
    {lam : ℝ → ℝ} (hlam : ∀ t ∈ Set.Ioo (0 : ℝ) 1, lam t ∈ Set.Icc a b)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    implicitViscosityCurve hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb hlam t =
      viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t (lam t)
        (implicitViscosityCurve hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb hlam t) := by
  classical
  have hval :
      implicitViscosityCurve hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb hlam t =
      (existsUnique_implicitViscosityStep hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf
        ⟨ht.1, ht.2.le⟩ ⟨le_trans ha.le (hlam t ht).1, le_trans (hlam t ht).2 hb.le⟩).choose := by
    simp only [implicitViscosityCurve, dite_eq_left ht]
  rw [hval]
  exact (existsUnique_implicitViscosityStep hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf
    ⟨ht.1, ht.2.le⟩ ⟨le_trans ha.le (hlam t ht).1, le_trans (hlam t ht).2 hb.le⟩).choose_spec.1.2

/-- Uniqueness of `implicitViscosityCurve` among fixed points in `Q` for `t ∈ (0, 1)`. -/
theorem implicitViscosityCurve_unique {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A f : H → H}
    (hS_maps : ∀ x ∈ Q, S x ∈ Q) (hS : IsNonexpansiveOn Q S)
    {ν : ℝ} (hA : MonotoneOperator.IsCocoerciveOn Q ν A)
    (hf_maps : ∀ x ∈ Q, f x ∈ Q) {ρ : ℝ} (hf : IsContractionOn Q ρ f)
    {a b : ℝ} (ha : 0 < a) (hb : b < 2 * ν)
    {lam : ℝ → ℝ} (hlam : ∀ t ∈ Set.Ioo (0 : ℝ) 1, lam t ∈ Set.Icc a b)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {y : H} (hyQ : y ∈ Q)
    (hy_eq : y = viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t (lam t) y) :
    y = implicitViscosityCurve hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb hlam t := by
  classical
  have hval :
      implicitViscosityCurve hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb hlam t =
      (existsUnique_implicitViscosityStep hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf
        ⟨ht.1, ht.2.le⟩ ⟨le_trans ha.le (hlam t ht).1, le_trans (hlam t ht).2 hb.le⟩).choose := by
    simp only [implicitViscosityCurve, dite_eq_left ht]
  rw [hval]
  exact (existsUnique_implicitViscosityStep hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf
    ⟨ht.1, ht.2.le⟩ ⟨le_trans ha.le (hlam t ht).1, le_trans (hlam t ht).2 hb.le⟩).choose_spec.2
    y ⟨hyQ, hy_eq⟩

/-- Uniform distance bound `‖x_t - q‖ ≤ ‖f q - q‖ / (1 - ρ)` for all `q ∈ commonSolSet Q S A`
and `t ∈ (0, 1)`. -/
theorem norm_implicitViscosityCurve_sub_le {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A f : H → H}
    (hS_maps : ∀ x ∈ Q, S x ∈ Q) (hS : IsNonexpansiveOn Q S)
    {ν : ℝ} (hA : MonotoneOperator.IsCocoerciveOn Q ν A)
    (hf_maps : ∀ x ∈ Q, f x ∈ Q) {ρ : ℝ} (hf : IsContractionOn Q ρ f)
    {a b : ℝ} (ha : 0 < a) (hb : b < 2 * ν)
    {lam : ℝ → ℝ} (hlam : ∀ t ∈ Set.Ioo (0 : ℝ) 1, lam t ∈ Set.Icc a b)
    {q : H} (hq : q ∈ commonSolSet Q S A) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ‖implicitViscosityCurve hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb hlam t - q‖ ≤
      ‖f q - q‖ / (1 - ρ) := by
  set x := implicitViscosityCurve hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb hlam t
  have hxQ : x ∈ Q :=
    implicitViscosityCurve_mem hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb hlam t
  have hqQ : q ∈ Q := (mem_commonSolSet_iff.mp hq).1
  have hlam__pos : 0 < lam t := lt_of_lt_of_le ha (hlam t ht).1
  have hlam__mem : lam t ∈ Set.Icc (0 : ℝ) (2 * ν) :=
    ⟨hlam__pos.le, le_trans (hlam t ht).2 hb.le⟩
  have hxeq : x = viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t (lam t) x :=
    implicitViscosityCurve_eq hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb hlam ht
  have hqeq : viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t (lam t) q = t • f q + (1 - t) • q :=
    viscosityOp_eq_of_mem_commonSolSet hQ_ne hQ_cl hQ_conv hq t hlam__pos
  have hsplit :
      x - q =
        (viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t (lam t) x -
          viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t (lam t) q) + t • (f q - q) := by
    rw [← hxeq, hqeq, smul_sub, sub_smul, one_smul]
    abel
  have hcontr := norm_viscosityOp_sub_le hQ_ne hQ_cl hQ_conv hS hA hf
    (Set.Ioo_subset_Icc_self ht) hlam__mem hxQ hqQ
  have hnorm : ‖x - q‖ ≤ (1 - (1 - ρ) * t) * ‖x - q‖ + t * ‖f q - q‖ := by
    calc
      ‖x - q‖ ≤
          ‖viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t (lam t) x -
              viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t (lam t) q‖ +
            ‖t • (f q - q)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ (1 - (1 - ρ) * t) * ‖x - q‖ + t * ‖f q - q‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
          gcongr
  have hσ : 0 < 1 - ρ := sub_pos.mpr hf.2.1
  have hmul : (1 - ρ) * ‖x - q‖ ≤ ‖f q - q‖ := by nlinarith [ht.1]
  rwa [le_div_iff₀' hσ]

/-- **Theorem 3.1 (Strong Convergence)**: as `t → 0⁺`, `implicitViscosityCurve ... t` converges
strongly in `H` to the unique solution `variationalSol ...` of the variational problem `(VP)`. -/
theorem tendsto_implicitViscosityCurve {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A f : H → H}
    (hS_maps : ∀ x ∈ Q, S x ∈ Q) (hS : IsNonexpansiveOn Q S)
    {ν : ℝ} (hν : 0 < ν) (hA : MonotoneOperator.IsCocoerciveOn Q ν A)
    (hf_maps : ∀ x ∈ Q, f x ∈ Q) {ρ : ℝ} (hf : IsContractionOn Q ρ f)
    (hΩ_ne : (commonSolSet Q S A).Nonempty)
    {a b : ℝ} (ha : 0 < a) (hb : b < 2 * ν)
    {lam : ℝ → ℝ} (hlam : ∀ t ∈ Set.Ioo (0 : ℝ) 1, lam t ∈ Set.Icc a b) :
    Tendsto (implicitViscosityCurve hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb hlam)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (variationalSol hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne)) := by
  set x : ℝ → H :=
    implicitViscosityCurve hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb hlam
  set z : ℝ → H := fun t ↦ projGradientStep Q hQ_ne hQ_cl hQ_conv A (lam t) (x t)
  set qStar : H := variationalSol hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne
  have hqΩ : qStar ∈ commonSolSet Q S A :=
    variationalSol_mem hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne
  obtain ⟨hqQ, hSq, hqVI⟩ := mem_commonSolSet_iff.mp hqΩ
  have hσ : 0 < 1 - ρ := sub_pos.mpr hf.2.1
  set B₀ : ℝ := ‖f qStar - qStar‖ / (1 - ρ)
  have hB₀ : 0 ≤ B₀ := div_nonneg (norm_nonneg _) hσ.le
  have hx_bdd : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 → ‖x t - qStar‖ ≤ B₀ := fun ht ↦
    norm_implicitViscosityCurve_sub_le hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb hlam
      hqΩ ht
  set M_fq : ℝ := ρ * B₀ + ‖f qStar - qStar‖
  have hM_fq : 0 ≤ M_fq := by have := hf.1; positivity
  have hfx_bdd : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 → ‖f (x t) - qStar‖ ≤ M_fq := by
    intro t ht
    have hxQ : x t ∈ Q :=
      implicitViscosityCurve_mem hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb hlam t
    calc
      ‖f (x t) - qStar‖ ≤ ‖f (x t) - f qStar‖ + ‖f qStar - qStar‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ρ * ‖x t - qStar‖ + ‖f qStar - qStar‖ := by gcongr; exact hf.2.2 hxQ hqQ
      _ ≤ M_fq := by have := hf.1; have := hx_bdd ht; dsimp [M_fq]; nlinarith
  have hz_bdd : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 → ‖z t - qStar‖ ≤ B₀ := by
    intro t ht
    have hxQ : x t ∈ Q :=
      implicitViscosityCurve_mem hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb hlam t
    have hlam__pos : 0 < lam t := lt_of_lt_of_le ha (hlam t ht).1
    have hlam__mem : lam t ∈ Set.Icc (0 : ℝ) (2 * ν) :=
      ⟨hlam__pos.le, le_trans (hlam t ht).2 hb.le⟩
    have hq_fix : projGradientStep Q hQ_ne hQ_cl hQ_conv A (lam t) qStar = qStar := by
      have hq_vi : qStar ∈ viSolSet Q A := mem_viSolSet_iff.mpr ⟨hqQ, hqVI⟩
      rw [← fixedPointsOn_projGradientStep_eq_viSolSet hQ_ne hQ_cl hQ_conv hlam__pos,
        mem_fixedPointsOn_iff] at hq_vi
      exact hq_vi.2
    calc
      ‖z t - qStar‖ = ‖projGradientStep Q hQ_ne hQ_cl hQ_conv A (lam t) (x t) -
          projGradientStep Q hQ_ne hQ_cl hQ_conv A (lam t) qStar‖ := by conv_lhs => rw [← hq_fix]
      _ ≤ ‖x t - qStar‖ :=
          isNonexpansiveOn_projGradientStep hQ_ne hQ_cl hQ_conv hA hlam__mem.1 hlam__mem.2 hxQ hqQ
      _ ≤ B₀ := hx_bdd ht
  have hA_lip : ∀ {u v : H}, u ∈ Q → v ∈ Q → ‖A u - A v‖ ≤ (1 / ν) * ‖u - v‖ := by
    intro u v hu hv
    have hcoco : ν * ‖A u - A v‖ ^ 2 ≤ ⟪A u - A v, u - v⟫_ℝ := hA hu hv
    have hcs : ⟪A u - A v, u - v⟫_ℝ ≤ ‖A u - A v‖ * ‖u - v‖ := real_inner_le_norm _ _
    have hsq : ν * ‖A u - A v‖ ^ 2 ≤ ‖A u - A v‖ * ‖u - v‖ := hcoco.trans hcs
    have hmul : ν * ‖A u - A v‖ ≤ ‖u - v‖ := by
      by_cases h0 : ‖A u - A v‖ = 0
      · simp [h0, norm_nonneg]
      · have hpos : 0 < ‖A u - A v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        exact le_of_mul_le_mul_left (by nlinarith) hpos
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hν]
    exact hmul
  set M_Ax : ℝ := (1 / ν) * B₀ + ‖A qStar‖
  have hAx_bdd : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 → ‖A (x t)‖ ≤ M_Ax := by
    intro t ht
    have hxQ : x t ∈ Q :=
      implicitViscosityCurve_mem hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb hlam t
    calc
      ‖A (x t)‖ = ‖(A (x t) - A qStar) + A qStar‖ := by rw [sub_add_cancel]
      _ ≤ ‖A (x t) - A qStar‖ + ‖A qStar‖ := norm_add_le _ _
      _ ≤ (1 / ν) * ‖x t - qStar‖ + ‖A qStar‖ := by gcongr; exact hA_lip hxQ hqQ
      _ ≤ M_Ax := by
          have : 0 ≤ (1 / ν) := by positivity
          have := hx_bdd ht
          dsimp [M_Ax]
          nlinarith
  have hIoo_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) 1 := by
    have h1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Iio (1 : ℝ) :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, h1] with t ht0 ht1
    exact ⟨ht0, ht1⟩
  have hN_bound : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
      ‖x t - qStar‖ ^ 2 ≤ t * M_fq ^ 2 + ‖z t - qStar‖ ^ 2 := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    have hxeq : x t = viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t (lam t) (x t) :=
      implicitViscosityCurve_eq hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb hlam ht
    have hsplit : x t - qStar = t • (f (x t) - qStar) + (1 - t) • (S (z t) - qStar) := by
      calc
        x t - qStar = (t • f (x t) + (1 - t) • S (z t)) - (t + (1 - t)) • qStar := by
          conv_lhs => rw [hxeq, viscosityOp_def]
          rw [add_sub_cancel, one_smul]
        _ = t • (f (x t) - qStar) + (1 - t) • (S (z t) - qStar) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
    have hS_le : ‖S (z t) - qStar‖ ≤ ‖z t - qStar‖ := by
      conv_lhs => rw [← hSq]
      exact hS (projGradientStep_mem Q hQ_ne hQ_cl hQ_conv A (lam t) (x t)) hqQ
    have hS_sq : ‖S (z t) - qStar‖ ^ 2 ≤ ‖z t - qStar‖ ^ 2 := by
      nlinarith [norm_nonneg (S (z t) - qStar)]
    have hfx_sq : ‖f (x t) - qStar‖ ^ 2 ≤ M_fq ^ 2 := by
      have := hfx_bdd ht
      nlinarith [norm_nonneg (f (x t) - qStar)]
    have h1t_le : 1 - t ≤ 1 := by linarith [ht.1]
    have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    calc
      ‖x t - qStar‖ ^ 2 ≤ t * ‖f (x t) - qStar‖ ^ 2 + (1 - t) * ‖S (z t) - qStar‖ ^ 2 := by
        rw [hsplit]; exact norm_convexComb_sq_le ht_icc _ _
      _ ≤ t * M_fq ^ 2 + 1 * ‖z t - qStar‖ ^ 2 := by nlinarith [ht.1]
      _ = t * M_fq ^ 2 + ‖z t - qStar‖ ^ 2 := by ring
  set c_step : ℝ := a * (2 * ν - b)
  have hc_step : 0 < c_step := mul_pos ha (sub_pos.mpr hb)
  have hid_nhdsW : Tendsto (fun t : ℝ ↦ t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hAx_tendsto :
      Tendsto (fun t ↦ ‖A (x t) - A qStar‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsq_le : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ‖A (x t) - A qStar‖ ^ 2 ≤ (M_fq ^ 2 / c_step) * t := by
      filter_upwards [hIoo_ev] with t ht
      have hxQ : x t ∈ Q :=
        implicitViscosityCurve_mem hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb hlam t
      have hlam__pos : 0 < lam t := lt_of_lt_of_le ha (hlam t ht).1
      have hq_fix : projGradientStep Q hQ_ne hQ_cl hQ_conv A (lam t) qStar = qStar := by
        have hq_vi : qStar ∈ viSolSet Q A := mem_viSolSet_iff.mpr ⟨hqQ, hqVI⟩
        rw [← fixedPointsOn_projGradientStep_eq_viSolSet hQ_ne hQ_cl hQ_conv hlam__pos,
          mem_fixedPointsOn_iff] at hq_vi
        exact hq_vi.2
      have hz_le : ‖z t - qStar‖ ≤ ‖(x t - lam t • A (x t)) - (qStar - lam t • A qStar)‖ := by
        calc
          ‖z t - qStar‖ = ‖projSet Q hQ_ne hQ_cl hQ_conv (x t - lam t • A (x t)) -
              projSet Q hQ_ne hQ_cl hQ_conv (qStar - lam t • A qStar)‖ := by
            conv_lhs => rw [← hq_fix]
            rfl
          _ ≤ ‖(x t - lam t • A (x t)) - (qStar - lam t • A qStar)‖ :=
            norm_projSet_sub_le Q hQ_ne hQ_cl hQ_conv _ _
      have hz_sq : ‖z t - qStar‖ ^ 2 ≤
          ‖(x t - lam t • A (x t)) - (qStar - lam t • A qStar)‖ ^ 2 := by
        nlinarith [norm_nonneg (z t - qStar)]
      have hcoco := norm_sub_smul_sq_le_of_cocoercive hA hlam__pos.le hxQ hqQ
      have hN := hN_bound ht
      have hprod : c_step ≤ lam t * (2 * ν - lam t) := by
        have h1 : a ≤ lam t := (hlam t ht).1
        have h2 : 2 * ν - b ≤ 2 * ν - lam t := by linarith [(hlam t ht).2]
        have h3 : 0 ≤ 2 * ν - b := by linarith
        dsimp [c_step]
        nlinarith
      have h1 : c_step * ‖A (x t) - A qStar‖ ^ 2 ≤ t * M_fq ^ 2 := by
        nlinarith [sq_nonneg ‖A (x t) - A qStar‖]
      rw [div_mul_eq_mul_div, le_div_iff₀' hc_step]
      linarith
    have hrhs : Tendsto (fun t : ℝ ↦ (M_fq ^ 2 / c_step) * t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := M_fq ^ 2 / c_step)).mul hid_nhdsW
    have hsq_tendsto :
        Tendsto (fun t ↦ ‖A (x t) - A qStar‖ ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_le
    have hsqrt := hsq_tendsto.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hxz_tendsto :
      Tendsto (fun t ↦ ‖x t - z t‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsq_le : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ‖x t - z t‖ ^ 2 ≤ t * M_fq ^ 2 + 2 * b * B₀ * ‖A (x t) - A qStar‖ := by
      filter_upwards [hIoo_ev] with t ht
      have hlam__pos : 0 < lam t := lt_of_lt_of_le ha (hlam t ht).1
      have hlam__b : lam t ≤ b := (hlam t ht).2
      have hb_nonneg : 0 ≤ b := le_trans hlam__pos.le hlam__b
      have hq_fix : projGradientStep Q hQ_ne hQ_cl hQ_conv A (lam t) qStar = qStar := by
        have hq_vi : qStar ∈ viSolSet Q A := mem_viSolSet_iff.mpr ⟨hqQ, hqVI⟩
        rw [← fixedPointsOn_projGradientStep_eq_viSolSet hQ_ne hQ_cl hQ_conv hlam__pos,
          mem_fixedPointsOn_iff] at hq_vi
        exact hq_vi.2
      have hfirm :
          ‖z t - qStar‖ ^ 2 ≤
            ⟪z t - qStar, (x t - lam t • A (x t)) - (qStar - lam t • A qStar)⟫_ℝ := by
        calc
          ‖z t - qStar‖ ^ 2 = ‖projSet Q hQ_ne hQ_cl hQ_conv (x t - lam t • A (x t)) -
              projSet Q hQ_ne hQ_cl hQ_conv (qStar - lam t • A qStar)‖ ^ 2 := by
            conv_lhs => rw [← hq_fix]
            rfl
          _ ≤ ⟪projSet Q hQ_ne hQ_cl hQ_conv (x t - lam t • A (x t)) -
                projSet Q hQ_ne hQ_cl hQ_conv (qStar - lam t • A qStar),
              (x t - lam t • A (x t)) - (qStar - lam t • A qStar)⟫_ℝ :=
            norm_projSet_sub_sq_le_inner Q hQ_ne hQ_cl hQ_conv _ _
          _ = ⟪z t - qStar, (x t - lam t • A (x t)) - (qStar - lam t • A qStar)⟫_ℝ := by
            congr 1
            exact congrArg₂ _ rfl hq_fix
      have hdiff :
          (x t - lam t • A (x t)) - (qStar - lam t • A qStar) =
            (x t - qStar) - lam t • (A (x t) - A qStar) := by
        rw [smul_sub]; abel
      rw [hdiff, inner_sub_right, inner_smul_right] at hfirm
      have hcs :
          -⟪z t - qStar, A (x t) - A qStar⟫_ℝ ≤ ‖z t - qStar‖ * ‖A (x t) - A qStar‖ := by
        rw [← inner_neg_left, neg_sub]
        calc
          ⟪qStar - z t, A (x t) - A qStar⟫_ℝ ≤ ‖qStar - z t‖ * ‖A (x t) - A qStar‖ :=
            real_inner_le_norm _ _
          _ = ‖z t - qStar‖ * ‖A (x t) - A qStar‖ := by rw [norm_sub_rev]
      have hzB := hz_bdd ht
      have hcs_mul :
          lam t * (-⟪z t - qStar, A (x t) - A qStar⟫_ℝ) ≤
            b * B₀ * ‖A (x t) - A qStar‖ := by
        have h1 : lam t * (-⟪z t - qStar, A (x t) - A qStar⟫_ℝ) ≤
            lam t * (‖z t - qStar‖ * ‖A (x t) - A qStar‖) :=
          mul_le_mul_of_nonneg_left hcs hlam__pos.le
        have h2 : lam t * (‖z t - qStar‖ * ‖A (x t) - A qStar‖) ≤
            b * (B₀ * ‖A (x t) - A qStar‖) :=
          mul_le_mul hlam__b (mul_le_mul_of_nonneg_right hzB (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hb_nonneg
        linarith
      have hpol :
          2 * ⟪z t - qStar, x t - qStar⟫_ℝ =
            ‖z t - qStar‖ ^ 2 + ‖x t - qStar‖ ^ 2 - ‖x t - z t‖ ^ 2 := by
        have hxz : x t - z t = (x t - qStar) - (z t - qStar) := by abel
        rw [hxz, norm_sub_sq_real (x t - qStar) (z t - qStar),
          real_inner_comm (x t - qStar) (z t - qStar)]
        ring
      have hN := hN_bound ht
      linarith
    have hrhs :
        Tendsto (fun t : ℝ ↦ t * M_fq ^ 2 + 2 * b * B₀ * ‖A (x t) - A qStar‖)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ t * M_fq ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa [zero_mul] using hid_nhdsW.mul (tendsto_const_nhds (x := M_fq ^ 2))
      have h2 : Tendsto (fun t : ℝ ↦ 2 * b * B₀ * ‖A (x t) - A qStar‖)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using tendsto_const_nhds.mul hAx_tendsto
      simpa using h1.add h2
    have hsq_tendsto :
        Tendsto (fun t ↦ ‖x t - z t‖ ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_le
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_tendsto.sqrt
  set M_fSz : ℝ := M_fq + B₀
  have hxS_tendsto :
      Tendsto (fun t ↦ ‖x t - S (x t)‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hle : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ‖x t - S (x t)‖ ≤ t * M_fSz + ‖x t - z t‖ := by
      filter_upwards [hIoo_ev] with t ht
      have hxQ : x t ∈ Q :=
        implicitViscosityCurve_mem hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb hlam t
      have hxeq : x t = viscosityOp Q hQ_ne hQ_cl hQ_conv S A f t (lam t) (x t) :=
        implicitViscosityCurve_eq hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb hlam ht
      have hsplit : x t - S (x t) = t • (f (x t) - S (z t)) + (S (z t) - S (x t)) := by
        have h1 : x t - S (z t) = t • (f (x t) - S (z t)) := by
          calc
            x t - S (z t) = (t • f (x t) + (1 - t) • S (z t)) - (t + (1 - t)) • S (z t) := by
              conv_lhs => rw [hxeq, viscosityOp_def]
              rw [add_sub_cancel, one_smul]
            _ = t • (f (x t) - S (z t)) := by
              rw [add_smul, smul_sub]
              abel
        calc
          x t - S (x t) = (x t - S (z t)) + (S (z t) - S (x t)) := by abel
          _ = t • (f (x t) - S (z t)) + (S (z t) - S (x t)) := by rw [h1]
      have hfSz : ‖f (x t) - S (z t)‖ ≤ M_fSz := by
        have hS_le : ‖S (z t) - qStar‖ ≤ B₀ := by
          conv_lhs => rw [← hSq]
          exact (hS (projGradientStep_mem Q hQ_ne hQ_cl hQ_conv A (lam t) (x t)) hqQ).trans
            (hz_bdd ht)
        calc
          ‖f (x t) - S (z t)‖ ≤ ‖f (x t) - qStar‖ + ‖qStar - S (z t)‖ :=
            norm_sub_le_norm_sub_add_norm_sub (f (x t)) qStar (S (z t))
          _ = ‖f (x t) - qStar‖ + ‖S (z t) - qStar‖ := by rw [norm_sub_rev qStar (S (z t))]
          _ ≤ M_fq + B₀ := add_le_add (hfx_bdd ht) hS_le
      have hS_xz : ‖S (z t) - S (x t)‖ ≤ ‖x t - z t‖ := by
        rw [norm_sub_rev (x t) (z t)]
        exact hS (projGradientStep_mem Q hQ_ne hQ_cl hQ_conv A (lam t) (x t)) hxQ
      have ht0 : 0 ≤ t := ht.1.le
      calc
        ‖x t - S (x t)‖ ≤ ‖t • (f (x t) - S (z t))‖ + ‖S (z t) - S (x t)‖ := by
          rw [hsplit]; exact norm_add_le _ _
        _ = t * ‖f (x t) - S (z t)‖ + ‖S (z t) - S (x t)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
        _ ≤ t * M_fSz + ‖x t - z t‖ := by gcongr
    have hrhs : Tendsto (fun t : ℝ ↦ t * M_fSz + ‖x t - z t‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ t * M_fSz) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa [zero_mul] using hid_nhdsW.mul (tendsto_const_nhds (x := M_fSz))
      simpa using h1.add hxz_tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hle
  rw [tendsto_iff_seq_tendsto]
  intro t ht_tendsto
  have ht_pos : ∀ᶠ n in atTop, t n ∈ Set.Ioi (0 : ℝ) := ht_tendsto self_mem_nhdsWithin
  have ht_lim0 : Tendsto t atTop (nhds 0) := ht_tendsto.mono_right nhdsWithin_le_nhds
  rw [Metric.tendsto_atTop]
  by_contra! hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ n in atTop, ε ≤ dist (x (t n)) qStar :=
    Filter.frequently_atTop.mpr hfreq
  obtain ⟨φ, hφ_mono, hφ_ge⟩ := extraction_of_frequently_atTop hfreq'
  have htφ_lim0 : Tendsto (fun k ↦ t (φ k)) atTop (nhds 0) :=
    ht_lim0.comp hφ_mono.tendsto_atTop
  have htφ_pos : ∀ᶠ k in atTop, t (φ k) ∈ Set.Ioi (0 : ℝ) :=
    hφ_mono.tendsto_atTop.eventually ht_pos
  have htφ_lt1 : ∀ᶠ k in atTop, t (φ k) < 1 := htφ_lim0 (Iio_mem_nhds zero_lt_one)
  have htφ_Ioo : ∀ᶠ k in atTop, t (φ k) ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [htφ_pos, htφ_lt1] with k hk0 hk1
    exact ⟨hk0, hk1⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp htφ_Ioo
  let u : ℕ → ℝ := fun k ↦ t (φ (k + k₀))
  have hu_Ioo : ∀ k, u k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ hk₀ (k + k₀) (Nat.le_add_left k₀ k)
  have hu_lim0 : Tendsto u atTop (nhds 0) :=
    htφ_lim0.comp (tendsto_add_atTop_nat k₀)
  have hu_nhdsW : Tendsto u atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim0
      (Eventually.of_forall fun k ↦ (hu_Ioo k).1)
  have hcomp_ball : IsCompact (toWeakSpace ℝ H '' Metric.closedBall qStar B₀) :=
    InnerProductSpace.isCompact_toWeakSpace_closedBall qStar B₀
  have hseq_comp := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcomp_ball
  obtain ⟨-, ⟨xInf, -, rfl⟩, ψ₁, hψ₁_mono, hψ₁_weak⟩ :=
    hseq_comp (x := fun k ↦ toWeakSpace ℝ H (x (u k))) fun k ↦
      mem_image_of_mem _ (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx_bdd (hu_Ioo k)))
  obtain ⟨lamStar, hlamStar_mem, ψ₂, hψ₂_mono, hψ₂_lam⟩ :=
    isCompact_Icc.tendsto_subseq (fun m ↦ hlam (u (ψ₁ m)) (hu_Ioo (ψ₁ m)))
  let w : ℕ → ℝ := fun m ↦ u (ψ₁ (ψ₂ m))
  have hw_Ioo : ∀ m, w m ∈ Set.Ioo (0 : ℝ) 1 := fun m ↦ hu_Ioo (ψ₁ (ψ₂ m))
  have hw_lim0 : Tendsto w atTop (nhds 0) := hu_lim0.comp (hψ₁_mono.comp hψ₂_mono).tendsto_atTop
  have hw_nhdsW : Tendsto w atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    hu_nhdsW.comp (hψ₁_mono.comp hψ₂_mono).tendsto_atTop
  have hw_weak :
      Tendsto (fun m ↦ toWeakSpace ℝ H (x (w m))) atTop (nhds (toWeakSpace ℝ H xInf)) :=
    hψ₁_weak.comp hψ₂_mono.tendsto_atTop
  have hxInf_Q : xInf ∈ Q :=
    hQ_conv.mem_of_tendsto_weak hQ_cl
      (fun m ↦ implicitViscosityCurve_mem hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb
        hlam (w m))
      hw_weak
  have hxInf_S : xInf ∈ fixedPointsOn Q S := by
    refine mem_fixedPointsOn_of_tendsto_weak_of_tendsto_sub_zero hQ_cl hQ_conv hS
      (fun m ↦ implicitViscosityCurve_mem hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb
        hlam (w m))
      hw_weak (tendsto_zero_iff_norm_tendsto_zero.mpr (hxS_tendsto.comp hw_nhdsW))
  have hxInf_VI : xInf ∈ viSolSet Q A := by
    have hlam_Star_pos : 0 < lamStar := lt_of_lt_of_le ha hlamStar_mem.1
    have hlam_Star_mem : lamStar ∈ Set.Icc (0 : ℝ) (2 * ν) :=
      ⟨hlam_Star_pos.le, le_trans hlamStar_mem.2 hb.le⟩
    rw [← fixedPointsOn_projGradientStep_eq_viSolSet hQ_ne hQ_cl hQ_conv hlam_Star_pos]
    refine mem_fixedPointsOn_of_tendsto_weak_of_tendsto_sub_zero hQ_cl hQ_conv
      (isNonexpansiveOn_projGradientStep hQ_ne hQ_cl hQ_conv hA hlam_Star_mem.1 hlam_Star_mem.2)
      (fun m ↦ implicitViscosityCurve_mem hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb
        hlam (w m))
      hw_weak ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ m, ‖x (w m) - projGradientStep Q hQ_ne hQ_cl hQ_conv A lamStar (x (w m))‖ ≤
        ‖x (w m) - z (w m)‖ + |lam (w m) - lamStar| * M_Ax := fun m ↦ by
      have h1 :
          ‖z (w m) - projGradientStep Q hQ_ne hQ_cl hQ_conv A lamStar (x (w m))‖ ≤
            |lam (w m) - lamStar| * M_Ax := by
        calc
          ‖projSet Q hQ_ne hQ_cl hQ_conv (x (w m) - lam (w m) • A (x (w m))) -
              projSet Q hQ_ne hQ_cl hQ_conv (x (w m) - lamStar • A (x (w m)))‖
            ≤ ‖(x (w m) - lam (w m) • A (x (w m))) - (x (w m) - lamStar • A (x (w m)))‖ :=
              norm_projSet_sub_le Q hQ_ne hQ_cl hQ_conv _ _
          _ = ‖(lamStar - lam (w m)) • A (x (w m))‖ := by
              congr 1; rw [sub_smul]; abel
          _ = |lam (w m) - lamStar| * ‖A (x (w m))‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
          _ ≤ |lam (w m) - lamStar| * M_Ax :=
              mul_le_mul_of_nonneg_left (hAx_bdd (hw_Ioo m)) (abs_nonneg _)
      calc
        ‖x (w m) - projGradientStep Q hQ_ne hQ_cl hQ_conv A lamStar (x (w m))‖
          ≤ ‖x (w m) - z (w m)‖ +
              ‖z (w m) - projGradientStep Q hQ_ne hQ_cl hQ_conv A lamStar (x (w m))‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ‖x (w m) - z (w m)‖ + |lam (w m) - lamStar| * M_Ax := by linarith
    have hrhs : Tendsto (fun m ↦ ‖x (w m) - z (w m)‖ + |lam (w m) - lamStar| * M_Ax)
        atTop (nhds 0) := by
      have h1 := hxz_tendsto.comp hw_nhdsW
      have h2 : Tendsto (fun m ↦ |lam (w m) - lamStar| * M_Ax) atTop (nhds 0) := by
        have hsub : Tendsto (fun m ↦ lam (w m) - lamStar) atTop (nhds 0) := by
          simpa [w, sub_self] using hψ₂_lam.sub (tendsto_const_nhds (x := lamStar))
        simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hsub).mul tendsto_const_nhds
      simpa using h1.add h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hle)
  have hxInf_Ω : xInf ∈ commonSolSet Q S A := ⟨hxInf_S, hxInf_VI⟩
  have hvp : ⟪f qStar - qStar, xInf - qStar⟫_ℝ ≤ 0 :=
    variationalSol_spec hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne hxInf_Ω
  have hinner_tendsto :
      Tendsto (fun m ↦ ⟪f qStar - qStar, x (w m) - qStar⟫_ℝ) atTop
        (nhds ⟪f qStar - qStar, xInf - qStar⟫_ℝ) := by
    have hev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_weak)
      (InnerProductSpace.toDual ℝ H (f qStar - qStar))
    simp only [InnerProductSpace.toDual_apply_apply] at hev
    have hsub := hev.sub (tendsto_const_nhds (x := ⟪f qStar - qStar, qStar⟫_ℝ))
    simpa only [inner_sub_right] using hsub
  have hsq_le_final : ∀ m,
      ‖x (w m) - qStar‖ ^ 2 ≤
        ((1 - ρ) / 2) * w m * B₀ ^ 2 + (1 / (1 - ρ)) * ⟪f qStar - qStar, x (w m) - qStar⟫_ℝ := by
    intro m
    have hwm := hw_Ioo m
    have hxQ : x (w m) ∈ Q :=
      implicitViscosityCurve_mem hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb hlam (w m)
    have hlam__pos : 0 < lam (w m) := lt_of_lt_of_le ha (hlam (w m) hwm).1
    have hlam__mem : lam (w m) ∈ Set.Icc (0 : ℝ) (2 * ν) :=
      ⟨hlam__pos.le, le_trans (hlam (w m) hwm).2 hb.le⟩
    have hxeq :=
      implicitViscosityCurve_eq hQ_ne hQ_cl hQ_conv hS_maps hS hA hf_maps hf ha hb hlam hwm
    have hqeq :
        viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (w m) (lam (w m)) qStar =
          w m • f qStar + (1 - w m) • qStar :=
      viscosityOp_eq_of_mem_commonSolSet hQ_ne hQ_cl hQ_conv hqΩ (w m) hlam__pos
    have hsplit :
        x (w m) - qStar =
          (viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (w m) (lam (w m)) (x (w m)) -
            viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (w m) (lam (w m)) qStar) +
          w m • (f qStar - qStar) := by
      rw [← hxeq, hqeq, smul_sub, sub_smul, one_smul]
      abel
    have hcontr := norm_viscosityOp_sub_le hQ_ne hQ_cl hQ_conv hS hA hf
      (Set.Ioo_subset_Icc_self hwm) hlam__mem hxQ hqQ
    have hcontr_sq :
        ‖viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (w m) (lam (w m)) (x (w m)) -
            viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (w m) (lam (w m)) qStar‖ ^ 2 ≤
          (1 - (1 - ρ) * w m) ^ 2 * ‖x (w m) - qStar‖ ^ 2 := by
      have h0 := viscosityContractionCoeff_nonneg hf (Set.Ioo_subset_Ioc_self hwm)
      nlinarith [norm_nonneg (viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (w m) (lam (w m)) (x (w m)) -
        viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (w m) (lam (w m)) qStar)]
    have hstep := norm_add_sq_le_add_two_inner
      (viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (w m) (lam (w m)) (x (w m)) -
        viscosityOp Q hQ_ne hQ_cl hQ_conv S A f (w m) (lam (w m)) qStar)
      (w m • (f qStar - qStar))
    rw [← hsplit, inner_smul_left] at hstep
    simp only [conj_trivial] at hstep
    have hB_sq : ‖x (w m) - qStar‖ ^ 2 ≤ B₀ ^ 2 := by
      have := hx_bdd hwm
      nlinarith [norm_nonneg (x (w m) - qStar)]
    have h2σw : 0 < 2 * (1 - ρ) * w m := by positivity [hwm.1]
    have hlin :
        2 * (1 - ρ) * w m * ‖x (w m) - qStar‖ ^ 2 ≤
          (1 - ρ) ^ 2 * (w m) ^ 2 * B₀ ^ 2 +
            2 * w m * ⟪f qStar - qStar, x (w m) - qStar⟫_ℝ := by
      have hsq_exp :
          (1 - (1 - ρ) * w m) ^ 2 * ‖x (w m) - qStar‖ ^ 2 =
            ‖x (w m) - qStar‖ ^ 2 - 2 * (1 - ρ) * w m * ‖x (w m) - qStar‖ ^ 2 +
              (1 - ρ) ^ 2 * (w m) ^ 2 * ‖x (w m) - qStar‖ ^ 2 := by ring
      have hcoeff : 0 ≤ (1 - ρ) ^ 2 * (w m) ^ 2 := by positivity
      nlinarith
    have hdiv :
        (2 * (1 - ρ) * w m) * ‖x (w m) - qStar‖ ^ 2 ≤
          (2 * (1 - ρ) * w m) *
            (((1 - ρ) / 2) * w m * B₀ ^ 2 +
              (1 / (1 - ρ)) * ⟪f qStar - qStar, x (w m) - qStar⟫_ℝ) := by
      have hrhs_eq :
          (2 * (1 - ρ) * w m) *
              (((1 - ρ) / 2) * w m * B₀ ^ 2 +
                (1 / (1 - ρ)) * ⟪f qStar - qStar, x (w m) - qStar⟫_ℝ) =
            (1 - ρ) ^ 2 * (w m) ^ 2 * B₀ ^ 2 +
              2 * w m * ⟪f qStar - qStar, x (w m) - qStar⟫_ℝ := by
        field_simp [hσ.ne']
      linarith
    exact le_of_mul_le_mul_left hdiv h2σw
  have hrhs_tendsto :
      Tendsto
        (fun m ↦ ((1 - ρ) / 2) * w m * B₀ ^ 2 +
          (1 / (1 - ρ)) * ⟪f qStar - qStar, x (w m) - qStar⟫_ℝ)
        atTop (nhds ((1 / (1 - ρ)) * ⟪f qStar - qStar, xInf - qStar⟫_ℝ)) := by
    have h1 : Tendsto (fun m ↦ ((1 - ρ) / 2) * w m * B₀ ^ 2) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hw_lim0).mul tendsto_const_nhds
    have h2 : Tendsto (fun m ↦ (1 / (1 - ρ)) * ⟪f qStar - qStar, x (w m) - qStar⟫_ℝ)
        atTop (nhds ((1 / (1 - ρ)) * ⟪f qStar - qStar, xInf - qStar⟫_ℝ)) :=
      tendsto_const_nhds.mul hinner_tendsto
    simpa using h1.add h2
  have hlim_nonpos : (1 / (1 - ρ)) * ⟪f qStar - qStar, xInf - qStar⟫_ℝ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hvp
  have hw_sq_tendsto : Tendsto (fun m ↦ ‖x (w m) - qStar‖ ^ 2) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hev : ∀ᶠ m in atTop,
        ((1 - ρ) / 2) * w m * B₀ ^ 2 +
          (1 / (1 - ρ)) * ⟪f qStar - qStar, x (w m) - qStar⟫_ℝ < δ :=
      hrhs_tendsto (Iio_mem_nhds (lt_of_le_of_lt hlim_nonpos hδ))
    obtain ⟨M, hM⟩ := eventually_atTop.mp hev
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    exact (hsq_le_final m).trans_lt (hM m hm)
  have hw_tendsto : Tendsto (fun m ↦ x (w m)) atTop (nhds qStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.sqrt_sq (norm_nonneg _)] using hw_sq_tendsto.sqrt
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hw_tendsto ε hε
  have hge := hφ_ge (ψ₁ (ψ₂ M) + k₀)
  have hlt := hM M le_rfl
  dsimp [w, u] at hlt
  linarith

end ImplicitConvergence

end Papers.arxiv_2209_10202
