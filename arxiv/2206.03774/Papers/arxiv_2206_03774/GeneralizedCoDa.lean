module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petre Birtea, Ioana Gavra, "Parametric Lie
   group structures on the probabilistic simplex and generalized Compositional Data",
   arXiv:2206.03774, https://arxiv.org/abs/2206.03774, DOI:
   https://doi.org/10.1016/j.geomphys.2023.105061. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03774.MetricIsometry

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Generalized Compositional Data Principles

This module formalizes Section 4 of Birtea and Gavra (`arXiv:2206.03774`, lines 448–487),
extending Aitchison's three compositional data principles to the parametric quotient structure
determined by the one-parameter subgroup `subgroupH a`:

1. **Generalized scale invariance** (lines 451–454):
   - Multiplicative power characterization `mem_subgroupH_iff_exists_rpow`
     ($v / w \in H_a \iff \exists \alpha > 0,\ v_i = w_i \alpha^{a_i}$).
   - Cross-ratio characterization `mem_subgroupH_iff_crossRatio` for $a \neq 0$ (and
     `mem_subgroupH_iff_crossRatio_of_hasSameSign` under `HasSameSign a`).
   - Logarithmic derivative `logDerivOrthant` in `(PositiveOrthant ι, *)`, verifying
     `logDerivOrthant_rayCurve` and proving the ODE converse `subgroupH_of_logDerivOrthant_eq`.
2. **Permutation invariance** (line 458):
   - Component permutation actions `permVec`, `permOrthant`, `permSimplex`, `permZeroSum`, and
     `permSimplexQuotient : SimplexQuotient ha ≃* SimplexQuotient (hasSameSign_perm ha σ)`.
   - Equivariance of `subgroupH`, `implicitTime`, `closureMap`, `neutralElem`, `simplexMul`,
     `simplexSmul`, `simplexLog`, `simplexExp`, `simplexInner`, `simplexNorm`, and isometry
     for `simplexDist`.
3. **Subcompositional coherence** (lines 460–487):
   - Subselection maps `selectOrthant` and `selectLinearMap` for any `f : κ → ι`, with
     `hasSameSign_comp : HasSameSign a → HasSameSign (a ∘ f)`.
   - Subcomposition operator `subcomp`, well-definiteness `closureMap_select_closureMap`,
     commutative diagram `subcomp_closureHom`, `ℝ`-linear map `subcompLinearMap`, and empirical
     arithmetic mean coherence `subcomp_simplexMean` and `subcomp_simplexSmul_prod`.

## Formalization Notes

None.
-/

public section

open Set Finset Filter Function

namespace Papers.arxiv_2206_03774

/-! ### 1. Generalized Scale Invariance (`BG_QuotientMetrics.tex`, lines 451–454) -/

section ScaleInvariance

variable {ι : Type*}

/-- Generalized scale invariance in multiplicative power form (`BG_QuotientMetrics.tex`, line 452):
$v / w \in H_a \iff \exists \alpha > 0,\ \forall i,\ v_i = w_i \alpha^{a_i}$. -/
theorem mem_subgroupH_iff_exists_rpow (a : ι → ℝ) (v w : PositiveOrthant ι) :
    v / w ∈ subgroupH a ↔ ∃ α > 0, ∀ i, v.1 i = w.1 i * (α ^ a i) := by
  rw [mem_subgroupH_iff]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨Real.exp t, Real.exp_pos t, fun i ↦ ?_⟩
    have hi := congrArg (fun y : PositiveOrthant ι ↦ y.1 i) ht
    rw [orthantExp_val, Pi.smul_apply, smul_eq_mul, PositiveOrthant.div_val] at hi
    have hrpow : (Real.exp t) ^ (a i) = Real.exp (t * a i) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp]
    rw [hrpow, hi]
    exact (mul_div_cancel₀ (v.1 i) (w.2 i).ne').symm
  · rintro ⟨α, hα, hvw⟩
    refine ⟨Real.log α, ?_⟩
    ext i
    rw [orthantExp_val, Pi.smul_apply, smul_eq_mul, PositiveOrthant.div_val, hvw i,
      ← Real.rpow_def_of_pos hα (a i), mul_div_cancel_left₀ _ (w.2 i).ne']

/-- Generalized scale invariance in cross-ratio form (`BG_QuotientMetrics.tex`, line 452):
when `a ≠ 0`, $v / w \in H_a$ iff $v_i^{a_j} / v_j^{a_i} = w_i^{a_j} / w_j^{a_i}$ for all `i, j`. -/
theorem mem_subgroupH_iff_crossRatio {a : ι → ℝ} (ha0 : a ≠ 0) (v w : PositiveOrthant ι) :
    v / w ∈ subgroupH a ↔
      ∀ i j, (v.1 i) ^ (a j) / (v.1 j) ^ (a i) = (w.1 i) ^ (a j) / (w.1 j) ^ (a i) := by
  constructor
  · intro hmem i j
    obtain ⟨α, hα, hvw⟩ := (mem_subgroupH_iff_exists_rpow a v w).mp hmem
    have hpow (k l : ι) : (v.1 k) ^ (a l) = (w.1 k) ^ (a l) * α ^ (a k * a l) := by
      rw [hvw k, Real.mul_rpow (w.2 k).le (Real.rpow_pos_of_pos hα _).le, ← Real.rpow_mul hα.le]
    have hαpos : 0 < α ^ (a i * a j) := Real.rpow_pos_of_pos hα (a i * a j)
    rw [hpow i j, hpow j i, mul_comm (a j) (a i), mul_div_mul_right _ _ hαpos.ne']
  · intro hcr
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, a j₀ ≠ 0 := by
      by_contra! hall
      exact ha0 (funext hall)
    rw [mem_subgroupH_iff]
    refine ⟨(Real.log (v.1 j₀) - Real.log (w.1 j₀)) / a j₀, ?_⟩
    ext i
    have hlog_cr :
        Real.log ((v.1 i) ^ (a j₀) / (v.1 j₀) ^ (a i)) =
          Real.log ((w.1 i) ^ (a j₀) / (w.1 j₀) ^ (a i)) :=
      congrArg Real.log (hcr i j₀)
    have hvi : 0 < v.1 i := v.2 i
    have hvj : 0 < v.1 j₀ := v.2 j₀
    have hwi : 0 < w.1 i := w.2 i
    have hwj : 0 < w.1 j₀ := w.2 j₀
    rw [Real.log_div (Real.rpow_pos_of_pos hvi _).ne' (Real.rpow_pos_of_pos hvj _).ne',
      Real.log_div (Real.rpow_pos_of_pos hwi _).ne' (Real.rpow_pos_of_pos hwj _).ne',
      Real.log_rpow hvi, Real.log_rpow hvj, Real.log_rpow hwi, Real.log_rpow hwj] at hlog_cr
    have hlin : a j₀ * (Real.log (v.1 i) - Real.log (w.1 i)) =
        a i * (Real.log (v.1 j₀) - Real.log (w.1 j₀)) := by
      linarith
    have hdiv : Real.log (v.1 i) - Real.log (w.1 i) =
        ((Real.log (v.1 j₀) - Real.log (w.1 j₀)) / a j₀) * a i := by
      field_simp [hj₀]
      linarith
    rw [orthantExp_val, Pi.smul_apply, smul_eq_mul, PositiveOrthant.div_val, ← hdiv,
      Real.exp_sub, Real.exp_log hvi, Real.exp_log hwi]

/-- Convenience cross-ratio characterization assuming `HasSameSign a` on a nonempty index type. -/
theorem mem_subgroupH_iff_crossRatio_of_hasSameSign [Nonempty ι] {a : ι → ℝ} (ha : HasSameSign a)
    (v w : PositiveOrthant ι) :
    v / w ∈ subgroupH a ↔
      ∀ i j, (v.1 i) ^ (a j) / (v.1 j) ^ (a i) = (w.1 i) ^ (a j) / (w.1 j) ^ (a i) :=
  mem_subgroupH_iff_crossRatio (hasSameSign_ne_zero ha) v w

/-- Logarithmic derivative $\frac{\delta}{\delta\tau} X(\tau) := X(\tau)^{-1} \dot{X}(\tau)$ of
a curve `X : ℝ → PositiveOrthant ι` in the Abelian Lie group `(PositiveOrthant ι, *)`
(`BG_QuotientMetrics.tex`, line 454). -/
noncomputable def logDerivOrthant (X : ℝ → PositiveOrthant ι) (τ : ℝ) : ι → ℝ :=
  fun i ↦ ((X τ).1 i)⁻¹ * deriv (fun s ↦ (X s).1 i) τ

/-- Definitional unfolding of `logDerivOrthant`. -/
lemma logDerivOrthant_def (X : ℝ → PositiveOrthant ι) (τ : ℝ) :
    logDerivOrthant X τ = fun i ↦ ((X τ).1 i)⁻¹ * deriv (fun s ↦ (X s).1 i) τ := by
  ext i; rfl

@[simp]
lemma logDerivOrthant_apply (X : ℝ → PositiveOrthant ι) (τ : ℝ) (i : ι) :
    logDerivOrthant X τ i = ((X τ).1 i)⁻¹ * deriv (fun s ↦ (X s).1 i) τ := by
  rw [logDerivOrthant_def]

/-- The logarithmic derivative of the coset curve `τ ↦ w * orthantExp (τ • a)` is `a`. -/
theorem logDerivOrthant_rayCurve (w : PositiveOrthant ι) (a : ι → ℝ) (τ : ℝ) :
    logDerivOrthant (fun s ↦ w * orthantExp (s • a)) τ = a := by
  ext i
  rw [logDerivOrthant_apply]
  have hfun : (fun s ↦ (w * orthantExp (s • a)).1 i) = fun s ↦ w.1 i * Real.exp (s * a i) := by
    ext s
    rw [PositiveOrthant.mul_val, orthantExp_val, Pi.smul_apply, smul_eq_mul]
  have hderiv : HasDerivAt (fun s ↦ w.1 i * Real.exp (s * a i))
      (w.1 i * (Real.exp (τ * a i) * a i)) τ := by
    simpa using (((hasDerivAt_id τ).mul_const (a i)).exp).const_mul (w.1 i)
  rw [hfun, hderiv.deriv, PositiveOrthant.mul_val, orthantExp_val, Pi.smul_apply, smul_eq_mul]
  have hwne : w.1 i ≠ 0 := (w.2 i).ne'
  have hexp : Real.exp (τ * a i) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hwne, hexp]

/-- Any coordinatewise differentiable curve `X : ℝ → PositiveOrthant ι` satisfying
`logDerivOrthant X τ = a` for all `τ` is of the form `X τ = X 0 * orthantExp (τ • a)`. -/
theorem eq_rayCurve_of_logDerivOrthant_eq {X : ℝ → PositiveOrthant ι} {a : ι → ℝ}
    (hdiff : ∀ i, Differentiable ℝ (fun τ ↦ (X τ).1 i))
    (hode : ∀ τ, logDerivOrthant X τ = a) (τ : ℝ) :
    X τ = X 0 * orthantExp (τ • a) := by
  have hconst : ∀ i τ₁ τ₂,
      Real.log ((X τ₁).1 i) - τ₁ * a i = Real.log ((X τ₂).1 i) - τ₂ * a i := by
    intro i τ₁ τ₂
    let g : ℝ → ℝ := fun s ↦ Real.log ((X s).1 i) - s * a i
    have hgdiff : Differentiable ℝ g := fun s ↦
      ((hdiff i s).log ((X s).2 i).ne').sub ((differentiableAt_id).mul_const (a i))
    have hgderiv : ∀ s, deriv g s = 0 := fun s ↦ by
      have hlog : HasDerivAt (fun t ↦ Real.log ((X t).1 i))
          (deriv (fun t ↦ (X t).1 i) s / (X s).1 i) s :=
        (hdiff i s).hasDerivAt.log ((X s).2 i).ne'
      have hlin : HasDerivAt (fun t ↦ t * a i) (a i) s := by
        simpa using (hasDerivAt_id s).mul_const (a i)
      have hsub : HasDerivAt g (deriv (fun t ↦ (X t).1 i) s / (X s).1 i - a i) s :=
        hlog.sub hlin
      have hode_i := congrFun (hode s) i
      rw [logDerivOrthant_apply] at hode_i
      rw [hsub.deriv, div_eq_inv_mul, hode_i, sub_self]
    exact is_const_of_deriv_eq_zero hgdiff hgderiv τ₁ τ₂
  ext i
  have hci := hconst i τ 0
  rw [zero_mul, sub_zero] at hci
  have hlog : Real.log ((X τ).1 i) = Real.log ((X 0).1 i) + τ * a i := by linarith
  rw [PositiveOrthant.mul_val, orthantExp_val, Pi.smul_apply, smul_eq_mul,
    ← Real.exp_log ((X τ).2 i), hlog, Real.exp_add, Real.exp_log ((X 0).2 i)]

/-- Converse logarithmic-derivative characterization (`BG_QuotientMetrics.tex`, line 454):
if `X : ℝ → PositiveOrthant ι` is coordinatewise differentiable and satisfies
`logDerivOrthant X τ = a` for all `τ`, then `X τ₁ / X τ₂ ∈ subgroupH a` for all `τ₁, τ₂`. -/
theorem subgroupH_of_logDerivOrthant_eq {X : ℝ → PositiveOrthant ι} {a : ι → ℝ}
    (hdiff : ∀ i, Differentiable ℝ (fun τ ↦ (X τ).1 i))
    (hode : ∀ τ, logDerivOrthant X τ = a) (τ₁ τ₂ : ℝ) :
    X τ₁ / X τ₂ ∈ subgroupH a := by
  rw [mem_subgroupH_iff]
  refine ⟨τ₁ - τ₂, ?_⟩
  rw [eq_rayCurve_of_logDerivOrthant_eq hdiff hode τ₁,
    eq_rayCurve_of_logDerivOrthant_eq hdiff hode τ₂]
  ext i
  simp only [orthantExp_val, Pi.smul_apply, smul_eq_mul, PositiveOrthant.div_val,
    PositiveOrthant.mul_val, sub_mul, Real.exp_sub]
  have hx0 : (X 0).1 i ≠ 0 := ((X 0).2 i).ne'
  have hexp : Real.exp (τ₂ * a i) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hx0, hexp]

end ScaleInvariance

/-! ### 2. Permutation Invariance (`BG_QuotientMetrics.tex`, line 458) -/

section PermutationInvariance

/-- Pulling back `HasSameSign` along an arbitrary index map `f : κ → ι`. -/
theorem hasSameSign_comp {ι κ : Type*} {a : ι → ℝ} (ha : HasSameSign a) (f : κ → ι) :
    HasSameSign (a ∘ f) := by
  rcases ha with hpos | hneg
  · exact Or.inl fun j ↦ hpos (f j)
  · exact Or.inr fun j ↦ hneg (f j)

variable {ι : Type*}

/-- Component permutation action on vectors `ι → ℝ`, given by `(σ, v) ↦ v ∘ σ.symm`. -/
def permVec (σ : Equiv.Perm ι) (v : ι → ℝ) : ι → ℝ :=
  fun i ↦ v (σ.symm i)

/-- Definitional unfolding of `permVec`. -/
lemma permVec_def (σ : Equiv.Perm ι) (v : ι → ℝ) : permVec σ v = fun i ↦ v (σ.symm i) := by
  ext i; rfl

@[simp]
lemma permVec_apply (σ : Equiv.Perm ι) (v : ι → ℝ) (i : ι) : permVec σ v i = v (σ.symm i) := by
  rw [permVec_def]

@[simp]
lemma permVec_one (v : ι → ℝ) : permVec (1 : Equiv.Perm ι) v = v := by
  ext i
  rw [permVec_apply]
  rfl

/-- Composition of permutation actions on vectors. -/
theorem permVec_mul (σ₁ σ₂ : Equiv.Perm ι) (v : ι → ℝ) :
    permVec (σ₁ * σ₂) v = permVec σ₁ (permVec σ₂ v) := by
  ext i
  rw [permVec_apply, permVec_apply, permVec_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply]

@[simp]
lemma permVec_symm_permVec (σ : Equiv.Perm ι) (v : ι → ℝ) :
    permVec σ.symm (permVec σ v) = v := by
  ext i; rw [permVec_apply, permVec_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

@[simp]
lemma permVec_permVec_symm (σ : Equiv.Perm ι) (v : ι → ℝ) :
    permVec σ (permVec σ.symm v) = v := by
  ext i; rw [permVec_apply, permVec_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

/-- Permuting the coordinates of `a` preserves `HasSameSign`. -/
theorem hasSameSign_perm {a : ι → ℝ} (ha : HasSameSign a) (σ : Equiv.Perm ι) :
    HasSameSign (permVec σ a) := by
  rw [permVec_def]; exact hasSameSign_comp ha σ.symm

@[simp]
theorem hasSameSign_perm_iff (σ : Equiv.Perm ι) (a : ι → ℝ) :
    HasSameSign (permVec σ a) ↔ HasSameSign a :=
  ⟨fun h ↦ by simpa [permVec_symm_permVec] using hasSameSign_perm h σ.symm,
    fun h ↦ hasSameSign_perm h σ⟩

/-- Component permutation automorphism of `(PositiveOrthant ι, *)`. -/
def permOrthant (σ : Equiv.Perm ι) : PositiveOrthant ι ≃* PositiveOrthant ι where
  toFun x := ⟨permVec σ x.1, fun i ↦ by rw [permVec_apply]; exact x.2 (σ.symm i)⟩
  invFun x := ⟨permVec σ.symm x.1, fun i ↦ by rw [permVec_apply, Equiv.symm_symm]; exact x.2 (σ i)⟩
  left_inv x := Subtype.ext (permVec_symm_permVec σ x.1)
  right_inv x := Subtype.ext (permVec_permVec_symm σ x.1)
  map_mul' _ _ := Subtype.ext (funext fun _ ↦ by
    simp only [PositiveOrthant.mul_val, permVec_apply])

@[simp]
lemma permOrthant_val (σ : Equiv.Perm ι) (x : PositiveOrthant ι) (i : ι) :
    (permOrthant σ x).1 i = x.1 (σ.symm i) := by
  rw [permOrthant]; exact permVec_apply σ x.1 i

@[simp]
lemma permOrthant_symm (σ : Equiv.Perm ι) :
    (permOrthant σ).symm = permOrthant σ.symm := by
  ext x i; rw [permOrthant]; exact permVec_apply σ.symm x.1 i

/-- Equivariance of `orthantExp` under component permutation. -/
theorem permOrthant_orthantExp (σ : Equiv.Perm ι) (ξ : ι → ℝ) :
    permOrthant σ (orthantExp ξ) = orthantExp (permVec σ ξ) := by
  ext i; rw [permOrthant_val, orthantExp_val, orthantExp_val, permVec_apply]

/-- Equivariance of `orthantLog` under component permutation. -/
theorem orthantLog_permOrthant (σ : Equiv.Perm ι) (x : PositiveOrthant ι) :
    orthantLog (permOrthant σ x) = permVec σ (orthantLog x) := by
  ext i; rw [orthantLog_apply, permOrthant_val, permVec_apply, orthantLog_apply]

/-- Equivariance of `orthantSmul` under component permutation. -/
theorem permOrthant_orthantSmul (σ : Equiv.Perm ι) (c : ℝ) (x : PositiveOrthant ι) :
    permOrthant σ (orthantSmul c x) = orthantSmul c (permOrthant σ x) := by
  rw [orthantSmul_def, orthantSmul_def, permOrthant_orthantExp, orthantLog_permOrthant,
    show c • permVec σ (orthantLog x) = permVec σ (c • orthantLog x) by
      ext i; simp only [Pi.smul_apply, smul_eq_mul, permVec_apply]]

/-- Permutation equivalence on membership in `subgroupH a` (`BG_QuotientMetrics.tex`, line 458). -/
theorem mem_subgroupH_perm_iff (a : ι → ℝ) (σ : Equiv.Perm ι) (x : PositiveOrthant ι) :
    permOrthant σ x ∈ subgroupH (permVec σ a) ↔ x ∈ subgroupH a := by
  simp only [mem_subgroupH_iff]
  refine exists_congr fun t ↦ ?_
  have hsmul : permVec σ (t • a) = t • permVec σ a := by
    ext i; rw [permVec_apply, Pi.smul_apply, Pi.smul_apply, permVec_apply]
  rw [← hsmul, ← permOrthant_orthantExp]
  exact (permOrthant σ).injective.eq_iff

/-- Image of `subgroupH a` under component permutation equals `subgroupH (permVec σ a)`. -/
theorem subgroupH_perm (a : ι → ℝ) (σ : Equiv.Perm ι) :
    subgroupH (permVec σ a) = Subgroup.map (permOrthant σ).toMonoidHom (subgroupH a) := by
  ext y
  rw [Subgroup.mem_map]
  constructor
  · intro hy
    refine ⟨(permOrthant σ).symm y, ?_, (permOrthant σ).apply_symm_apply y⟩
    rw [← mem_subgroupH_perm_iff a σ, (permOrthant σ).apply_symm_apply y]
    exact hy
  · rintro ⟨x, hx, rfl⟩
    exact (mem_subgroupH_perm_iff a σ x).mpr hx

section FinitePerm

variable [Fintype ι]

/-- Component permutation equivalence on the open probability simplex `OpenSimplexCarrier ι`. -/
def permSimplex (σ : Equiv.Perm ι) : OpenSimplexCarrier ι ≃ OpenSimplexCarrier ι where
  toFun π := ⟨permVec σ π.1, (Convexity.mem_openSimplex_iff).mpr
    ⟨fun i ↦ by rw [permVec_apply]; exact (Convexity.mem_openSimplex_iff.mp π.2).1 (σ.symm i),
      by
        simp only [permVec_apply]; rw [Equiv.sum_comp σ.symm π.1]
        exact (Convexity.mem_openSimplex_iff.mp π.2).2⟩⟩
  invFun π := ⟨permVec σ.symm π.1, (Convexity.mem_openSimplex_iff).mpr
    ⟨fun i ↦ by
        rw [permVec_apply, Equiv.symm_symm]
        exact (Convexity.mem_openSimplex_iff.mp π.2).1 (σ i),
      by
        simp only [permVec_apply]; rw [Equiv.sum_comp σ.symm.symm π.1]
        exact (Convexity.mem_openSimplex_iff.mp π.2).2⟩⟩
  left_inv π := Subtype.ext (permVec_symm_permVec σ π.1)
  right_inv π := Subtype.ext (permVec_permVec_symm σ π.1)

@[simp]
lemma permSimplex_val (σ : Equiv.Perm ι) (π : OpenSimplexCarrier ι) (i : ι) :
    (permSimplex σ π).1 i = π.1 (σ.symm i) := by
  rw [permSimplex]; exact permVec_apply σ π.1 i

@[simp]
lemma permSimplex_symm (σ : Equiv.Perm ι) :
    (permSimplex σ).symm = permSimplex σ.symm := by
  ext π i; rw [permSimplex]; exact permVec_apply σ.symm π.1 i

lemma permSimplex_toPositiveOrthant (σ : Equiv.Perm ι) (π : OpenSimplexCarrier ι) :
    (permSimplex σ π).toPositiveOrthant = permOrthant σ π.toPositiveOrthant := by
  ext i
  rw [OpenSimplexCarrier.toPositiveOrthant_val, permSimplex_val, permOrthant_val,
    OpenSimplexCarrier.toPositiveOrthant_val]

/-- Component permutation linear equivalence on `ZeroSumTangent ι`. -/
noncomputable def permZeroSum (σ : Equiv.Perm ι) : ZeroSumTangent ι ≃ₗ[ℝ] ZeroSumTangent ι where
  toFun ξ := ⟨permVec σ ξ.1, by
    rw [Convexity.mem_zeroSumHyperplane]; simp only [permVec_apply]
    rw [Equiv.sum_comp σ.symm ξ.1]; exact Convexity.mem_zeroSumHyperplane.mp ξ.2⟩
  invFun ξ := ⟨permVec σ.symm ξ.1, by
    rw [Convexity.mem_zeroSumHyperplane]; simp only [permVec_apply]
    rw [Equiv.sum_comp σ.symm.symm ξ.1]; exact Convexity.mem_zeroSumHyperplane.mp ξ.2⟩
  left_inv ξ := Subtype.ext (permVec_symm_permVec σ ξ.1)
  right_inv ξ := Subtype.ext (permVec_permVec_symm σ ξ.1)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ by
    simp only [Submodule.coe_add, Pi.add_apply, permVec_apply])
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ by
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, permVec_apply])

@[simp]
lemma permZeroSum_val (σ : Equiv.Perm ι) (ξ : ZeroSumTangent ι) (i : ι) :
    (permZeroSum σ ξ).1 i = ξ.1 (σ.symm i) := by
  rw [permZeroSum]; exact permVec_apply σ ξ.1 i

@[simp]
lemma permZeroSum_symm (σ : Equiv.Perm ι) :
    (permZeroSum σ).symm = permZeroSum σ.symm := by
  ext ξ i; rw [permZeroSum]; exact permVec_apply σ.symm ξ.1 i

variable [Nonempty ι] {a : ι → ℝ} (ha : HasSameSign a) (σ : Equiv.Perm ι)

/-- Invariance of the implicit intersection parameter `implicitTime` under permutation. -/
theorem implicitTime_perm (x : PositiveOrthant ι) :
    implicitTime (hasSameSign_perm ha σ) (permOrthant σ x) = implicitTime ha x := by
  symm
  refine implicitTime_eq_of_mem_openSimplex (hasSameSign_perm ha σ) ?_
  have hcurve :
      rayCurve (permOrthant σ x) (permVec σ a) (implicitTime ha x) =
        permOrthant σ (rayCurve x a (implicitTime ha x)) := by
    ext i; rw [rayCurve_val, permOrthant_val, permVec_apply, permOrthant_val, rayCurve_val]
  have hmem_orth :
      (permOrthant σ (rayCurve x a (implicitTime ha x))).1 =
        (permSimplex σ (closureMap ha x)).1 := by
    ext i; rw [permOrthant_val, rayCurve_val, permSimplex_val, closureMap_val]
  rw [hcurve, hmem_orth]
  exact (permSimplex σ (closureMap ha x)).2

/-- Equivariance of the closure map `closureMap` under permutation. -/
theorem closureMap_perm (x : PositiveOrthant ι) :
    closureMap (hasSameSign_perm ha σ) (permOrthant σ x) = permSimplex σ (closureMap ha x) := by
  ext i
  rw [closureMap_val, permOrthant_val, implicitTime_perm, permVec_apply, permSimplex_val,
    closureMap_val]

/-- Equivariance of the neutral element `neutralElem` under permutation. -/
theorem neutralElem_perm :
    neutralElem (hasSameSign_perm ha σ) = permSimplex σ (neutralElem ha) := by
  rw [neutralElem_def, neutralElem_def, ← map_one (permOrthant σ)]
  exact closureMap_perm ha σ 1

/-- Invariance of `weightSum` under component permutation. -/
theorem weightSum_perm : weightSum (hasSameSign_perm ha σ) = weightSum ha := by
  change ∑ k, permVec σ a k * (neutralElem (hasSameSign_perm ha σ)).1 k =
    ∑ k, a k * (neutralElem ha).1 k
  rw [neutralElem_perm ha σ]
  simp only [permVec_apply, permSimplex_val]
  exact Equiv.sum_comp σ.symm fun k ↦ a k * (neutralElem ha).1 k

private lemma simplexMul_eq_closureMap (π₁ π₂ : OpenSimplexCarrier ι) :
    simplexMul ha π₁ π₂ = closureMap ha (π₁.toPositiveOrthant * π₂.toPositiveOrthant) := by
  have h := (closureMap_mul_hom ha π₁.toPositiveOrthant π₂.toPositiveOrthant).symm
  rwa [closureMap_of_mem_openSimplex, closureMap_of_mem_openSimplex] at h

/-- Equivariance of the simplex perturbation `simplexMul` under component permutation. -/
theorem simplexMul_perm (π₁ π₂ : OpenSimplexCarrier ι) :
    simplexMul (hasSameSign_perm ha σ) (permSimplex σ π₁) (permSimplex σ π₂) =
      permSimplex σ (simplexMul ha π₁ π₂) := by
  rw [simplexMul_eq_closureMap (hasSameSign_perm ha σ), simplexMul_eq_closureMap ha,
    permSimplex_toPositiveOrthant, permSimplex_toPositiveOrthant, ← map_mul (permOrthant σ),
    closureMap_perm ha σ]

/-- Permutation group isomorphism
`SimplexQuotient ha ≃* SimplexQuotient (hasSameSign_perm ha σ)` (`BG_QuotientMetrics.tex`,
line 458). -/
noncomputable def permSimplexQuotient :
    SimplexQuotient ha ≃* SimplexQuotient (hasSameSign_perm ha σ) where
  toFun π := ⟨permSimplex σ π.toSimplex⟩
  invFun π := ⟨(permSimplex σ).symm π.toSimplex⟩
  left_inv π := SimplexQuotient.ext ((permSimplex σ).left_inv π.toSimplex)
  right_inv π := SimplexQuotient.ext ((permSimplex σ).right_inv π.toSimplex)
  map_mul' π₁ π₂ := SimplexQuotient.ext (simplexMul_perm ha σ π₁.toSimplex π₂.toSimplex).symm

@[simp]
lemma permSimplexQuotient_toSimplex (π : SimplexQuotient ha) :
    (permSimplexQuotient ha σ π).toSimplex = permSimplex σ π.toSimplex := by
  rw [permSimplexQuotient]; rfl

@[simp]
lemma permSimplexQuotient_symm_toSimplex (π : SimplexQuotient (hasSameSign_perm ha σ)) :
    ((permSimplexQuotient ha σ).symm π).toSimplex = permSimplex σ.symm π.toSimplex := by
  rw [permSimplexQuotient, ← permSimplex_symm]; rfl

/-- Equivariance of `closureHom` under component permutation. -/
theorem permSimplexQuotient_closureHom (x : PositiveOrthant ι) :
    permSimplexQuotient ha σ (closureHom ha x) =
      closureHom (hasSameSign_perm ha σ) (permOrthant σ x) := by
  ext i
  rw [permSimplexQuotient_toSimplex, permSimplex_val]
  change (closureMap ha x).1 (σ.symm i) =
    (closureMap (hasSameSign_perm ha σ) (permOrthant σ x)).1 i
  rw [closureMap_perm ha σ x, permSimplex_val]

/-- Equivariance of `simplexLog` under component permutation. -/
theorem simplexLog_perm (π : SimplexQuotient ha) :
    simplexLog (hasSameSign_perm ha σ) (permSimplexQuotient ha σ π) =
      permZeroSum σ (simplexLog ha π) := by
  have hsum :
      ∑ j, (permSimplex σ (neutralElem ha)).1 j * Real.log ((permSimplex σ π.toSimplex).1 j) =
        ∑ j, (neutralElem ha).1 j * Real.log (π.toSimplex.1 j) := by
    simp only [permSimplex_val]
    exact Equiv.sum_comp σ.symm fun j ↦ (neutralElem ha).1 j * Real.log (π.toSimplex.1 j)
  ext i
  rw [simplexLog_apply, permZeroSum_val, simplexLog_apply, neutralElem_perm ha σ,
    weightSum_perm ha σ, permSimplexQuotient_toSimplex, hsum, permSimplex_val, permVec_apply,
    permSimplex_val]

/-- Equivariance of `simplexExp` under component permutation. -/
theorem simplexExp_perm (ξ : ZeroSumTangent ι) :
    simplexExp (hasSameSign_perm ha σ) (permZeroSum σ ξ) =
      permSimplexQuotient ha σ (simplexExp ha ξ) := by
  apply simplexLog_injective (hasSameSign_perm ha σ)
  rw [simplexLog_simplexExp, simplexLog_perm, simplexLog_simplexExp]

/-- Equivariance of scalar multiplication `simplexSmul` under component permutation. -/
theorem simplexSmul_perm (c : ℝ) (π : SimplexQuotient ha) :
    simplexSmul (hasSameSign_perm ha σ) c (permSimplexQuotient ha σ π) =
      permSimplexQuotient ha σ (simplexSmul ha c π) := by
  rw [simplexSmul_def, simplexSmul_def, simplexLog_perm, ← map_smul (permZeroSum σ),
    simplexExp_perm]

/-- Invariance of the induced inner product `simplexInner` under component permutation. -/
theorem simplexInner_perm (π₁ π₂ : SimplexQuotient ha) :
    simplexInner (hasSameSign_perm ha σ) (permSimplexQuotient ha σ π₁)
        (permSimplexQuotient ha σ π₂) =
      simplexInner ha π₁ π₂ := by
  rw [simplexInner_apply, simplexInner_apply, simplexLog_perm, simplexLog_perm]
  simp only [permZeroSum_val]
  exact Equiv.sum_comp σ.symm fun i ↦ (simplexLog ha π₁).1 i * (simplexLog ha π₂).1 i

/-- Invariance of the induced norm `simplexNorm` under component permutation. -/
theorem simplexNorm_perm (π : SimplexQuotient ha) :
    simplexNorm (hasSameSign_perm ha σ) (permSimplexQuotient ha σ π) = simplexNorm ha π := by
  rw [simplexNorm_eq_sqrt, simplexNorm_eq_sqrt, simplexInner_perm]

/-- Invariance of the induced distance `simplexDist` under component permutation. -/
theorem simplexDist_perm (π₁ π₂ : SimplexQuotient ha) :
    simplexDist (hasSameSign_perm ha σ) (permSimplexQuotient ha σ π₁)
        (permSimplexQuotient ha σ π₂) =
      simplexDist ha π₁ π₂ := by
  rw [simplexDist_eq_norm_div, simplexDist_eq_norm_div, ← map_inv (permSimplexQuotient ha σ),
    ← map_mul (permSimplexQuotient ha σ), simplexNorm_perm]

/-- Component permutation is an isometry for the induced Euclidean quotient metrics on
`SimplexQuotient` (`BG_QuotientMetrics.tex`, line 458). -/
theorem isometry_permSimplexQuotient : Isometry (permSimplexQuotient ha σ) := by
  intro π₁ π₂
  rw [edist_dist, edist_dist, simplexDist_eq_dist, simplexDist_eq_dist, simplexDist_perm]

end FinitePerm

end PermutationInvariance

/-! ### 3. Subcompositional Coherence (`BG_QuotientMetrics.tex`, lines 460–487) -/

section SubcompositionalCoherence

section OrthantSelection

variable {ι κ : Type*}

/-- Component-selection homomorphism $A_k : \mathbb{R}^\iota_{>0} \to \mathbb{R}^\kappa_{>0}$
given by $A_k(x) = x \circ f$ (`BG_QuotientMetrics.tex`, line 471). -/
def selectOrthant (f : κ → ι) : PositiveOrthant ι →* PositiveOrthant κ where
  toFun x := ⟨fun j ↦ x.1 (f j), fun j ↦ x.2 (f j)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
lemma selectOrthant_val (f : κ → ι) (x : PositiveOrthant ι) (j : κ) :
    (selectOrthant f x).1 j = x.1 (f j) := by
  rw [selectOrthant]; rfl

/-- Compatibility of `selectOrthant` with `orthantExp`. -/
theorem selectOrthant_orthantExp (f : κ → ι) (ξ : ι → ℝ) :
    selectOrthant f (orthantExp ξ) = orthantExp (ξ ∘ f) := by
  ext j; rw [selectOrthant_val, orthantExp_val, orthantExp_val, Function.comp_apply]

/-- Compatibility of `selectOrthant` with `orthantLog`. -/
theorem orthantLog_selectOrthant (f : κ → ι) (x : PositiveOrthant ι) :
    orthantLog (selectOrthant f x) = orthantLog x ∘ f := by
  ext j; rw [orthantLog_apply, selectOrthant_val, Function.comp_apply, orthantLog_apply]

/-- Compatibility of `selectOrthant` with scalar multiplication `orthantSmul`. -/
theorem selectOrthant_orthantSmul (f : κ → ι) (c : ℝ) (x : PositiveOrthant ι) :
    selectOrthant f (orthantSmul c x) = orthantSmul c (selectOrthant f x) := by
  rw [orthantSmul_def, orthantSmul_def, selectOrthant_orthantExp, orthantLog_selectOrthant]
  rfl

/-- Component selection `selectOrthant f` viewed as an `ℝ`-linear map
`Additive (PositiveOrthant ι) →ₗ[ℝ] Additive (PositiveOrthant κ)`. -/
noncomputable def selectLinearMap (f : κ → ι) :
    Additive (PositiveOrthant ι) →ₗ[ℝ] Additive (PositiveOrthant κ) where
  toFun x := Additive.ofMul (selectOrthant f (Additive.toMul x))
  map_add' x y := map_mul (selectOrthant f) (Additive.toMul x) (Additive.toMul y)
  map_smul' c x := by
    change Additive.ofMul (selectOrthant f (orthantSmul c (Additive.toMul x))) =
      Additive.ofMul (orthantSmul c (selectOrthant f (Additive.toMul x)))
    rw [selectOrthant_orthantSmul]

@[simp]
lemma selectLinearMap_apply (f : κ → ι) (x : Additive (PositiveOrthant ι)) :
    selectLinearMap f x = Additive.ofMul (selectOrthant f (Additive.toMul x)) := by
  rw [selectLinearMap]; rfl

end OrthantSelection

section Subcomposition

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
variable (f : κ → ι) {a : ι → ℝ} (ha : HasSameSign a)

/-- Subcomposition map
$\mathrm{Sub}(\boldsymbol{\lambda}) := \mathcal{C}_{\mathbf{a}'}(A_k(\boldsymbol{\lambda}))$
from `SimplexQuotient ha` to `SimplexQuotient (hasSameSign_comp ha f)`
(`BG_QuotientMetrics.tex`, lines 472–474). -/
noncomputable def subcomp (π : SimplexQuotient ha) :
    SimplexQuotient (hasSameSign_comp ha f) :=
  closureHom (hasSameSign_comp ha f) (selectOrthant f π.toSimplex.toPositiveOrthant)

/-- Definitional unfolding of `subcomp`. -/
lemma subcomp_def :
    subcomp f ha = fun π ↦
      closureHom (hasSameSign_comp ha f) (selectOrthant f π.toSimplex.toPositiveOrthant) := by
  funext π; rfl

@[simp]
lemma subcomp_apply (π : SimplexQuotient ha) :
    subcomp f ha π =
      closureHom (hasSameSign_comp ha f) (selectOrthant f π.toSimplex.toPositiveOrthant) := by
  rw [subcomp_def]

lemma subcomp_toSimplex (π : SimplexQuotient ha) :
    (subcomp f ha π).toSimplex =
      closureMap (hasSameSign_comp ha f) (selectOrthant f π.toSimplex.toPositiveOrthant) := by
  rw [subcomp_apply]; rfl

variable [Nonempty ι]

private lemma closureHom_toPositiveOrthant (π : SimplexQuotient ha) :
    closureHom ha π.toSimplex.toPositiveOrthant = π := by
  ext i
  exact congrArg (fun p : OpenSimplexCarrier ι ↦ p.1 i)
    (closureMap_of_mem_openSimplex ha π.toSimplex)

/-- Well-definiteness of subcomposition (`BG_QuotientMetrics.tex`, lines 475–481):
$A_k(\mathcal{C}_a(x)) \in A_k(x) H_{a \circ f}$, so
$\mathcal{C}_{a \circ f}(A_k(\mathcal{C}_a(x))) = \mathcal{C}_{a \circ f}(A_k(x))$. -/
theorem closureMap_select_closureMap (x : PositiveOrthant ι) :
    closureMap (hasSameSign_comp ha f) (selectOrthant f (closureMap ha x).toPositiveOrthant) =
      closureMap (hasSameSign_comp ha f) (selectOrthant f x) := by
  rw [closureMap_eq_iff, mem_subgroupH_iff]
  refine ⟨implicitTime ha x, ?_⟩
  ext j
  simp only [orthantExp_val, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    PositiveOrthant.div_val, selectOrthant_val, OpenSimplexCarrier.toPositiveOrthant_val,
    closureMap_val]
  exact (mul_div_cancel_left₀ _ (x.2 (f j)).ne').symm

/-- Commutative diagram (`BG_QuotientMetrics.tex`, lines 467–469):
$\mathrm{Sub} \circ \mathcal{C}_a = \mathcal{C}_{a \circ f} \circ A_k$. -/
theorem subcomp_closureHom (x : PositiveOrthant ι) :
    subcomp f ha (closureHom ha x) =
      closureHom (hasSameSign_comp ha f) (selectOrthant f x) := by
  ext j
  rw [subcomp_toSimplex]
  exact congrArg (fun p : OpenSimplexCarrier κ ↦ p.1 j)
    (closureMap_select_closureMap f ha x)

/-- Subcomposition as a group homomorphism
`SimplexQuotient ha →* SimplexQuotient (hasSameSign_comp ha f)`. -/
noncomputable def subcompHom :
    SimplexQuotient ha →* SimplexQuotient (hasSameSign_comp ha f) where
  toFun := subcomp f ha
  map_one' := by
    rw [show (1 : SimplexQuotient ha) = closureHom ha 1 from rfl, subcomp_closureHom,
      map_one (selectOrthant f), map_one (closureHom (hasSameSign_comp ha f))]
  map_mul' π₁ π₂ := by
    have h₁ := closureHom_toPositiveOrthant ha π₁
    have h₂ := closureHom_toPositiveOrthant ha π₂
    calc subcomp f ha (π₁ * π₂)
      _ = subcomp f ha (closureHom ha
            (π₁.toSimplex.toPositiveOrthant * π₂.toSimplex.toPositiveOrthant)) := by
          conv_lhs => rw [← h₁, ← h₂, ← map_mul]
      _ = closureHom (hasSameSign_comp ha f)
            (selectOrthant f π₁.toSimplex.toPositiveOrthant *
              selectOrthant f π₂.toSimplex.toPositiveOrthant) := by
          rw [subcomp_closureHom, map_mul]
      _ = subcomp f ha π₁ * subcomp f ha π₂ := by
          rw [map_mul, ← subcomp_closureHom f ha, ← subcomp_closureHom f ha, h₁, h₂]

@[simp]
lemma subcompHom_apply (π : SimplexQuotient ha) : subcompHom f ha π = subcomp f ha π := by
  rw [subcompHom]; rfl

/-- Equivariance of scalar multiplication `simplexSmul` under subcomposition. -/
theorem subcomp_simplexSmul (c : ℝ) (π : SimplexQuotient ha) :
    subcomp f ha (simplexSmul ha c π) =
      simplexSmul (hasSameSign_comp ha f) c (subcomp f ha π) := by
  have hπ := closureHom_toPositiveOrthant ha π
  calc subcomp f ha (simplexSmul ha c π)
    _ = subcomp f ha (closureHom ha (orthantSmul c π.toSimplex.toPositiveOrthant)) := by
        rw [← hπ, ← closureHom_orthantSmul, hπ]
    _ = closureHom (hasSameSign_comp ha f)
          (orthantSmul c (selectOrthant f π.toSimplex.toPositiveOrthant)) := by
        rw [subcomp_closureHom, selectOrthant_orthantSmul]
    _ = simplexSmul (hasSameSign_comp ha f) c (subcomp f ha π) := by
        rw [closureHom_orthantSmul, ← subcomp_closureHom f ha, hπ]

/-- Subcomposition as an `ℝ`-linear map
`Additive (SimplexQuotient ha) →ₗ[ℝ] Additive (SimplexQuotient (hasSameSign_comp ha f))`
(`BG_QuotientMetrics.tex`, line 485). -/
noncomputable def subcompLinearMap :
    Additive (SimplexQuotient ha) →ₗ[ℝ] Additive (SimplexQuotient (hasSameSign_comp ha f)) where
  toFun π := Additive.ofMul (subcomp f ha (Additive.toMul π))
  map_add' π₁ π₂ := map_mul (subcompHom f ha) (Additive.toMul π₁) (Additive.toMul π₂)
  map_smul' c π := by
    rw [additive_simplexQuotient_smul, additive_simplexQuotient_smul, RingHom.id_apply]
    exact congrArg Additive.ofMul (subcomp_simplexSmul f ha c (Additive.toMul π))

@[simp]
lemma subcompLinearMap_apply (π : Additive (SimplexQuotient ha)) :
    subcompLinearMap f ha π = Additive.ofMul (subcomp f ha (Additive.toMul π)) := by
  rw [subcompLinearMap]; rfl

/-- Commutative diagram (`BG_QuotientMetrics.tex`, lines 467–469) in `ℝ`-linear map form. -/
theorem subcompLinearMap_comp_closureLinearMap :
    (subcompLinearMap f ha).comp (closureLinearMap ha) =
      (closureLinearMap (hasSameSign_comp ha f)).comp (selectLinearMap f) := by
  ext x j
  rw [LinearMap.comp_apply, LinearMap.comp_apply, closureLinearMap_apply, subcompLinearMap_apply,
    selectLinearMap_apply, closureLinearMap_apply]
  exact congrArg (fun p : SimplexQuotient (hasSameSign_comp ha f) ↦ p.toSimplex.1 j)
    (subcomp_closureHom f ha (Additive.toMul x))

/-- Subcompositional coherence of empirical arithmetic means on the simplex
(`BG_QuotientMetrics.tex`, line 487). -/
theorem subcomp_simplexMean (n : ℕ) (π : Fin n → SimplexQuotient ha) :
    subcompLinearMap f ha ((n : ℝ)⁻¹ • ∑ k : Fin n, Additive.ofMul (π k)) =
      (n : ℝ)⁻¹ • ∑ k : Fin n, Additive.ofMul (subcomp f ha (π k)) := by
  rw [map_smul, map_sum]
  rfl

/-- Multiplicative form of empirical arithmetic mean coherence under subcomposition
(`BG_QuotientMetrics.tex`, line 487):
$\mathrm{Sub}\left(\frac{1}{n}\odot_{C_a} \bigoplus_{k=1}^n \lambda_k\right) =
\frac{1}{n}\odot_{C_{a'}} \bigoplus_{k=1}^n \mathrm{Sub}(\lambda_k)$. -/
theorem subcomp_simplexSmul_prod (n : ℕ) (π : Fin n → SimplexQuotient ha) :
    subcomp f ha (simplexSmul ha (n : ℝ)⁻¹ (∏ k : Fin n, π k)) =
      simplexSmul (hasSameSign_comp ha f) (n : ℝ)⁻¹ (∏ k : Fin n, subcomp f ha (π k)) := by
  rw [subcomp_simplexSmul]
  congr 1
  exact map_prod (subcompHom f ha) π Finset.univ

omit [Nonempty ι] in
/-- Functoriality of subcomposition under composition of index selections. -/
theorem subcomp_comp {μ : Type*} [Fintype μ] [Nonempty μ] (g : μ → κ)
    (π : SimplexQuotient ha) :
    subcomp g (hasSameSign_comp ha f) (subcomp f ha π) = subcomp (f ∘ g) ha π := by
  ext j
  rw [subcomp_toSimplex, subcomp_toSimplex, subcomp_toSimplex,
    closureMap_select_closureMap g (hasSameSign_comp ha f)]
  have hsel : selectOrthant g (selectOrthant f π.toSimplex.toPositiveOrthant) =
      selectOrthant (f ∘ g) π.toSimplex.toPositiveOrthant := by
    ext k; simp only [selectOrthant_val, Function.comp_apply]
  rw [hsel]

/-- Compatibility between subcomposition along `σ.symm` and permutation invariance. -/
theorem subcomp_perm_symm (σ : Equiv.Perm ι) (π : SimplexQuotient ha) :
    (subcomp σ.symm ha π).toSimplex = (permSimplexQuotient ha σ π).toSimplex := by
  ext i
  rw [subcomp_toSimplex, permSimplexQuotient_toSimplex,
    show selectOrthant σ.symm π.toSimplex.toPositiveOrthant =
        (permSimplex σ π.toSimplex).toPositiveOrthant from
      Subtype.ext (funext fun j ↦ by
        rw [selectOrthant_val, OpenSimplexCarrier.toPositiveOrthant_val,
          OpenSimplexCarrier.toPositiveOrthant_val, permSimplex_val])]
  exact congrArg (fun p : OpenSimplexCarrier ι ↦ p.1 i)
    (closureMap_of_mem_openSimplex (hasSameSign_comp ha σ.symm) (permSimplex σ π.toSimplex))

end Subcomposition

end SubcompositionalCoherence

end Papers.arxiv_2206_03774
