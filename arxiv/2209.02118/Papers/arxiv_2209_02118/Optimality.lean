module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gulcin Dinc Yalcin and Refail Kasimbeyli,
   "On radially epidifferentiable functions and regularity conditions in nonconvex optimization",
   arXiv:2209.02118 (v1, 2022-09-05), https://arxiv.org/abs/2209.02118. Original paper copyright
   (c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_02118.WeakSubgradientExamples

/-!
# Optimality Conditions via Generalized Derivatives (`arXiv:2209.02118v1`, Section 6)

Formalization of the descent-direction theory, global optimality criterion, and first worked
piecewise example in Section 6 of Gulcin Dinc Yalcin and Refail Kasimbeyli,
*On radially epidifferentiable functions and regularity conditions in nonconvex optimization*
(`arXiv:2209.02118v1`,
`gdy_rk_radial_epiderivatives_05_09_2022.tex`), covering:

1. **Descent directions (`IsDescentDirection`) and radial epiderivatives**:
   - Definition `IsDescentDirection f x₀ h` (`f x₀` finite and `∃ t > 0, f (x₀ + t • h) < f x₀`)
     with API lemmas `isDescentDirection_def`, `isDescentDirection_iff`, and
     `isDescentDirection_coe_iff`.
   - Unconditional necessity `radialEpideriv_lt_zero_of_isDescentDirection` (and
     `radialEpideriv_coe_lt_zero_of_isDescentDirection`) in any real topological/normed vector
     space.
   - Repaired one-dimensional equivalence `isDescentDirection_iff_radialEpideriv_lt_zero_real`
     (and `isDescentDirection_coe_iff_radialEpideriv_lt_zero_real`) under
     `IsRadiallyEpidifferentiableAt`, plus global Lipschitz equivalence
     `isDescentDirection_coe_iff_radialEpideriv_lt_zero_of_lipschitz` in any real seminormed space.
   - General asymptotic conical descent characterization
     `radialEpideriv_lt_zero_iff_asymptotic_descent` (and
     `radialEpideriv_coe_lt_zero_iff_asymptotic_descent`).
   - Smooth two-dimensional counterexample `not_isDescentDirection_smoothRidgeFun_zero_e0` and
     `disproof_radepiderdescent_euclidean_two` on `EuclideanSpace ℝ (Fin 2)` via `smoothRidgeFun`.
2. **Global optimality condition**:
   - Unconditional equivalence `isMinOn_univ_iff_isMinOn_radialEpideriv` and its real-valued
     counterpart `isMinOn_univ_coe_iff_isMinOn_radialEpideriv` in any real topological/normed
     vector space with continuous scalar multiplication.
3. **Worked nonconvex piecewise example**:
   - Exact radial epiderivative `ex3Fun_at_neg_one_formula`, weak subdifferential
     `innerWeakSubdiff_ex3Fun_neg_one`, and global optimality `ex3Fun_globalMin_neg_one` of
     `ex3Fun` at `x₀ = -1`.
   - Local (non-global) optimality at `x₀ = 1`, failure of radial-epiderivative and
     weak-subdifferential global optimality at `1`, ray descent along `h = -1`, and exact line
     search `ex3Fun_scalar_lineSearch_at_one` attaining the global minimum `x = -1` uniquely at
     `t = 2` (`ex3Fun_localMin_not_globalMin_one`).

All declarations are proved under standard Lean axioms. The closing piecewise quadratic-linear
examples (, `ex8Fun` and `ex9Fun`) are formalized in
`Papers.arxiv_2209_02118.OptimalityExamples`.

## Main declarations

- **Descent direction definition and API**:
  `IsDescentDirection`, `isDescentDirection_def`, `isDescentDirection_iff`,
  `isDescentDirection_coe_iff`.
- **Descent direction characterizations and planar counterexample**:
  `radialEpideriv_lt_zero_of_isDescentDirection`,
  `radialEpideriv_coe_lt_zero_of_isDescentDirection`,
  `isDescentDirection_iff_radialEpideriv_lt_zero_real`,
  `isDescentDirection_coe_iff_radialEpideriv_lt_zero_real`,
  `isDescentDirection_coe_iff_radialEpideriv_lt_zero_of_lipschitz`,
  `radialEpideriv_lt_zero_iff_asymptotic_descent`,
  `radialEpideriv_coe_lt_zero_iff_asymptotic_descent`,
  `not_isDescentDirection_smoothRidgeFun_zero_e0`,
  `disproof_radepiderdescent_euclidean_two`.
- **Global optimality criterion**:
  `isMinOn_univ_iff_isMinOn_radialEpideriv`,
  `isMinOn_univ_coe_iff_isMinOn_radialEpideriv`.
- **Worked nonconvex piecewise example on `ex3Fun`**:
  `ex3Fun_at_neg_one_formula`, `innerWeakSubdiff_ex3Fun_neg_one`,
  `ex3Fun_globalMin_neg_one`, `ex3Fun_scalar_lineSearch_at_one`,
  `ex3Fun_localMin_not_globalMin_one`.

## Source correspondence

Anchored to `gdy_rk_radial_epiderivatives_05_09_2022.tex`
(`arXiv:2209.02118v1`, Section 6, , lines 1362–1464):

- Descent direction definition (line 1366):
  `IsDescentDirection`, `isDescentDirection_def`, `isDescentDirection_iff`,
  `isDescentDirection_coe_iff`.
- Theorem  (lines 1370–1391):
  `radialEpideriv_lt_zero_of_isDescentDirection`,
  `radialEpideriv_coe_lt_zero_of_isDescentDirection`,
  `isDescentDirection_iff_radialEpideriv_lt_zero_real`,
  `isDescentDirection_coe_iff_radialEpideriv_lt_zero_real`,
  `isDescentDirection_coe_iff_radialEpideriv_lt_zero_of_lipschitz`,
  `radialEpideriv_lt_zero_iff_asymptotic_descent`,
  `radialEpideriv_coe_lt_zero_iff_asymptotic_descent`,
  `not_isDescentDirection_smoothRidgeFun_zero_e0`,
  `disproof_radepiderdescent_euclidean_two`.
- Corollary  (lines 1398–1404):
  `isMinOn_univ_iff_isMinOn_radialEpideriv`,
  `isMinOn_univ_coe_iff_isMinOn_radialEpideriv`.
- Example  (lines 1412–1450):
  `ex3Fun_at_neg_one_formula`, `innerWeakSubdiff_ex3Fun_neg_one`,
  `ex3Fun_globalMin_neg_one`, `ex3Fun_scalar_lineSearch_at_one`,
  `ex3Fun_localMin_not_globalMin_one`.

## Formalization Notes

One statement discrepancy in lines 1362–1464 of `arXiv:2209.02118v1`:

- **Theorem  ("if" direction in dimension `≥ 2`)**:
  Every ray descent direction `h` satisfies `radialEpideriv f x₀ h < 0` in any real normed space
  (`radialEpideriv_lt_zero_of_isDescentDirection`), and the converse holds in dimension one under
  `IsRadiallyEpidifferentiableAt` (`isDescentDirection_iff_radialEpideriv_lt_zero_real`) and for
  globally Lipschitz functions
  (`isDescentDirection_coe_iff_radialEpideriv_lt_zero_of_lipschitz`). In dimension `≥ 2`, however,
  `radialEpideriv f x₀ h < 0` characterizes asymptotic conical descent across neighborhoods of `h`
  (`radialEpideriv_lt_zero_iff_asymptotic_descent`) rather than descent along the exact ray
  `x₀ + t • h`: on `EuclideanSpace ℝ (Fin 2)`, the `C^∞` function `smoothRidgeFun` is radially
  epidifferentiable at `0` with `radialEpideriv ... 0 e₀ = -1 < 0` along `e₀ = (1, 0)`, yet
  vanishes identically along `t • e₀` so `¬ IsDescentDirection ... 0 e₀`
  (`disproof_radepiderdescent_euclidean_two`). Corollary  holds
  unconditionally in every real normed space (`isMinOn_univ_iff_isMinOn_radialEpideriv`) directly
  from the global epigraph-cone minorant.
-/

public section

namespace Papers.arxiv_2209_02118

open VariationalAnalysis Set Filter
open scoped Topology NNReal

/-! ### Private Epigraph-Sequence Helper -/

private lemma exists_seq_of_mem_closedRadialCone_epigraph {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {x₀ h : E} {y : ℝ}
    (hy : (h, y) ∈ closedRadialCone (epigraph f) (x₀, (f x₀).toReal)) :
    ∃ (l : ℕ → ℝ) (p : ℕ → E × ℝ), (∀ n, 0 < l n) ∧
      (∀ n, f (p n).1 ≤ ((p n).2 : EReal)) ∧
      Tendsto (fun n ↦ l n • ((p n).1 - x₀)) atTop (𝓝 h) ∧
      Tendsto (fun n ↦ l n * ((p n).2 - (f x₀).toReal)) atTop (𝓝 y) := by
  rw [mem_closedRadialCone_iff_exists_seq] at hy
  rcases hy with ⟨l, p, hl, hp, hlim⟩
  exact ⟨l, p, hl, hp,
    ((continuous_fst.tendsto (h, y)).comp hlim).congr fun _ ↦ rfl,
    ((continuous_snd.tendsto (h, y)).comp hlim).congr fun _ ↦ rfl⟩

/-! ### Descent Direction Definition and API -/

section DescentDirectionDef

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A vector `h : E` is a descent direction for `f : E → EReal` at `x₀ : E` if `f x₀` is finite
and there exists `t > 0` such that `f (x₀ + t • h) < f x₀`. -/
def IsDescentDirection (f : E → EReal) (x₀ h : E) : Prop :=
  f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧ ∃ t : ℝ, 0 < t ∧ f (x₀ + t • h) < f x₀

/-- Unapplied definitional equation for `IsDescentDirection`. -/
theorem isDescentDirection_def :
    IsDescentDirection (E := E) = fun f x₀ h ↦
      f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧ ∃ t : ℝ, 0 < t ∧ f (x₀ + t • h) < f x₀ := by rfl

/-- Logical characterization of `IsDescentDirection`. -/
@[simp, grind =]
theorem isDescentDirection_iff {f : E → EReal} {x₀ h : E} :
    IsDescentDirection f x₀ h ↔
      f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧ ∃ t : ℝ, 0 < t ∧ f (x₀ + t • h) < f x₀ := by rfl

/-- Real-valued characterization of `IsDescentDirection` for `f : E → ℝ`. -/
theorem isDescentDirection_coe_iff {f : E → ℝ} {x₀ h : E} :
    IsDescentDirection (fun z ↦ (f z : EReal)) x₀ h ↔
      ∃ t : ℝ, 0 < t ∧ f (x₀ + t • h) < f x₀ := by
  simp only [isDescentDirection_iff, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, true_and, EReal.coe_lt_coe_iff]

end DescentDirectionDef

/-! ### Descent Directions via Radial Epiderivatives -/

section DescentDirections

/-- Unconditional necessity of negative radial epiderivative for ray descent: in any real
topological vector space `E`, if `h` is a descent direction for `f : E → EReal` at `x₀`, then
`radialEpideriv f x₀ h < 0`. -/
theorem radialEpideriv_lt_zero_of_isDescentDirection {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f : E → EReal} {x₀ h : E} (hd : IsDescentDirection f x₀ h) :
    radialEpideriv f x₀ h < 0 := by
  rw [isDescentDirection_iff] at hd
  rcases hd with ⟨hbot, htop, t, ht, hlt⟩
  obtain ⟨r, hfr, hr_lt⟩ := EReal.exists_between_coe_real hlt
  have hr_toReal : r < (f x₀).toReal := by
    rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal htop hbot]
    exact hr_lt
  have hmem : (h, (r - (f x₀).toReal) / t) ∈
      closedRadialCone (epigraph f) (x₀, (f x₀).toReal) := by
    rw [mem_closedRadialCone_iff]
    refine subset_closure ⟨t⁻¹, (x₀ + t • h, r), (inv_pos.mpr ht).le, hfr.le, ?_⟩
    ext
    · simp [smul_smul, inv_mul_cancel₀ ht.ne']
    · simp [smul_eq_mul, div_eq_inv_mul]
  exact ((radialEpideriv_le_iff hbot htop).mpr hmem).trans_lt
    (EReal.coe_neg'.mpr (div_neg_of_neg_of_pos (sub_neg.mpr hr_toReal) ht))

/-- Real-valued specialization of `radialEpideriv_lt_zero_of_isDescentDirection` for `f : E → ℝ`
in any real topological vector space `E`. -/
theorem radialEpideriv_coe_lt_zero_of_isDescentDirection {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] {f : E → ℝ} {x₀ h : E}
    (hd : ∃ t : ℝ, 0 < t ∧ f (x₀ + t • h) < f x₀) :
    radialEpideriv (fun z ↦ (f z : EReal)) x₀ h < 0 :=
  radialEpideriv_lt_zero_of_isDescentDirection
    ((isDescentDirection_coe_iff (f := f) (x₀ := x₀) (h := h)).mpr hd)

/-- One-dimensional (`E = ℝ`) descent characterization: when `f : ℝ → EReal` is radially
epidifferentiable at `x₀`, `h` is a descent direction for `f` at `x₀` if and only if
`radialEpideriv f x₀ h < 0`. -/
theorem isDescentDirection_iff_radialEpideriv_lt_zero_real {f : ℝ → EReal} {x₀ h : ℝ}
    (hf : IsRadiallyEpidifferentiableAt f x₀) :
    IsDescentDirection f x₀ h ↔ radialEpideriv f x₀ h < 0 := by
  refine ⟨radialEpideriv_lt_zero_of_isDescentDirection, fun hlt ↦ ?_⟩
  by_cases hh : h = 0
  · subst hh
    rw [radialEpideriv_zero_right_eq_zero hf] at hlt
    exact (lt_irrefl _ hlt).elim
  · obtain ⟨y, hy_rad, hy_neg⟩ := EReal.exists_between_coe_real hlt
    have hmem : (h, y) ∈ closedRadialCone (epigraph f) (x₀, (f x₀).toReal) :=
      (radialEpideriv_le_iff hf.ne_bot hf.ne_top).mp hy_rad.le
    obtain ⟨l, p, hl, hp, hp1, hp2⟩ := exists_seq_of_mem_closedRadialCone_epigraph hmem
    simp only [smul_eq_mul] at hp1
    have hr_lim : Tendsto (fun n ↦ (l n * ((p n).1 - x₀)) / h) atTop (𝓝 1) := by
      simpa [div_self hh] using hp1.div_const h
    obtain ⟨n, hrn, hyn⟩ :=
      ((hr_lim.eventually (Ioi_mem_nhds zero_lt_one)).and
        (hp2.eventually (Iio_mem_nhds (EReal.coe_neg'.mp hy_neg)))).exists
    let t : ℝ := ((p n).1 - x₀) / h
    have ht_pos : 0 < t := by
      have ht_eq : t = ((l n * ((p n).1 - x₀)) / h) / l n := by
        dsimp only [t]
        field_simp [(hl n).ne']
      rw [ht_eq]
      exact div_pos hrn (hl n)
    have hpn_lt : (p n).2 < (f x₀).toReal := by
      nlinarith [hl n, show l n * ((p n).2 - (f x₀).toReal) < 0 from hyn]
    have hx_eq : x₀ + t • h = (p n).1 := by
      dsimp only [t]
      rw [smul_eq_mul, div_mul_cancel₀ _ hh]
      ring
    rw [isDescentDirection_iff]
    refine ⟨hf.ne_bot, hf.ne_top, t, ht_pos, ?_⟩
    rw [hx_eq]
    exact (hp n).trans_lt
      (by rw [← EReal.coe_toReal hf.ne_top hf.ne_bot, EReal.coe_lt_coe_iff]; exact hpn_lt)

/-- Real-valued one-dimensional (`E = ℝ`) descent characterization under
`IsRadiallyEpidifferentiableAt`. -/
theorem isDescentDirection_coe_iff_radialEpideriv_lt_zero_real {f : ℝ → ℝ} {x₀ h : ℝ}
    (hf : IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) x₀) :
    (∃ t : ℝ, 0 < t ∧ f (x₀ + t * h) < f x₀) ↔
      radialEpideriv (fun z ↦ (f z : EReal)) x₀ h < 0 := by
  simpa only [smul_eq_mul] using
    (isDescentDirection_coe_iff (f := f) (x₀ := x₀) (h := h)).symm.trans
      (isDescentDirection_iff_radialEpideriv_lt_zero_real hf)

/-- Lipschitz descent characterization: in any real seminormed space `E`, for a globally
`K`-Lipschitz function `f : E → ℝ`, `h` is a descent direction at `x₀` if and only if
`radialEpideriv (fun z ↦ (f z : EReal)) x₀ h < 0`. -/
theorem isDescentDirection_coe_iff_radialEpideriv_lt_zero_of_lipschitz {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f)
    (x₀ h : E) :
    IsDescentDirection (fun z ↦ (f z : EReal)) x₀ h ↔
      radialEpideriv (fun z ↦ (f z : EReal)) x₀ h < 0 := by
  refine ⟨radialEpideriv_lt_zero_of_isDescentDirection, fun hlt ↦ ?_⟩
  rw [radialEpideriv_eq_iInf_of_lipschitz hf x₀ h, iInf_lt_iff] at hlt
  rcases hlt with ⟨⟨t, ht⟩, hquot⟩
  rw [isDescentDirection_coe_iff]
  refine ⟨t, ht, ?_⟩
  have hdiv : (f (x₀ + t • h) - f x₀) / t < 0 := EReal.coe_neg'.mp hquot
  have hsub : f (x₀ + t • h) - f x₀ < 0 := by
    have hmul := mul_lt_mul_of_pos_right hdiv ht
    rwa [div_mul_cancel₀ _ ht.ne', zero_mul] at hmul
  linarith

/-- General asymptotic conical descent characterization: at any finite point `f x₀` in a real
topological vector space `E`, `radialEpideriv f x₀ h < 0` if and only if there exists `ε > 0`
such that every neighborhood `U ∈ 𝓝 h` contains `l • (x - x₀)` with `l > 0` and
`(l : EReal) * (f x - f x₀) < ((-ε : ℝ) : EReal)`. -/
theorem radialEpideriv_lt_zero_iff_asymptotic_descent {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f : E → EReal} {x₀ h : E} (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤) :
    radialEpideriv f x₀ h < 0 ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ U ∈ 𝓝 h, ∃ (l : ℝ) (x : E), 0 < l ∧ l • (x - x₀) ∈ U ∧
        (l : EReal) * (f x - f x₀) < ((-ε : ℝ) : EReal) := by
  constructor
  · intro hlt
    obtain ⟨y, hy_rad, hy_neg⟩ := EReal.exists_between_coe_real hlt
    have hy_neg_real : y < 0 := EReal.coe_neg'.mp hy_neg
    refine ⟨-y / 2, half_pos (neg_pos.mpr hy_neg_real), fun U hU ↦ ?_⟩
    have hmem : (h, y) ∈ closedRadialCone (epigraph f) (x₀, (f x₀).toReal) :=
      (radialEpideriv_le_iff hbot htop).mp hy_rad.le
    rw [mem_closedRadialCone_iff, mem_closure_iff_nhds] at hmem
    obtain ⟨w, hw_mem, c, p, hc, hp, rfl⟩ :=
      hmem (U ×ˢ Iio (-(-y / 2))) (prod_mem_nhds hU (Iio_mem_nhds (by linarith)))
    have hc_mul_lt : c * (p.2 - (f x₀).toReal) < -(-y / 2) := hw_mem.2
    have hc_pos : 0 < c := lt_of_le_of_ne hc fun hc0 ↦ by
      rw [← hc0, zero_mul] at hc_mul_lt
      linarith
    refine ⟨c, p.1, hc_pos, hw_mem.1, ?_⟩
    have hmul : (c : EReal) * (f p.1 - f x₀) ≤ (c : EReal) * ((p.2 : EReal) - f x₀) :=
      mul_le_mul_of_nonneg_left (EReal.sub_le_sub hp le_rfl) (EReal.coe_nonneg.mpr hc_pos.le)
    refine hmul.trans_lt ?_
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
    exact hc_mul_lt
  · rintro ⟨ε, hε, hasymp⟩
    have hmem : (h, -ε) ∈ closedRadialCone (epigraph f) (x₀, (f x₀).toReal) := by
      rw [mem_closedRadialCone_iff, mem_closure_iff_nhds]
      intro W hW
      obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
      obtain ⟨l, x, hl, hxU, hfx_lt⟩ := hasymp U hU
      have hdiv : f x - f x₀ < ((-ε / l : ℝ) : EReal) := by
        have hl' : (0 : EReal) < (l : EReal) := EReal.coe_pos.mpr hl
        rw [EReal.coe_div, EReal.coe_neg, EReal.lt_div_iff hl' (EReal.coe_ne_top l), mul_comm]
        exact hfx_lt
      have hsub := (EReal.sub_lt_iff (.inl hbot) (.inl htop)).mp hdiv
      have hx_epi : (x, (f x₀).toReal - ε / l) ∈ epigraph f := by
        rw [mem_epigraph_iff]
        calc
          f x ≤ ((-ε / l : ℝ) : EReal) + ((f x₀).toReal : EReal) :=
            hsub.le.trans_eq (by rw [EReal.coe_toReal htop hbot])
          _ = (((f x₀).toReal - ε / l : ℝ) : EReal) := by
            rw [← EReal.coe_add]
            congr 1
            ring
      refine ⟨l • ((x, (f x₀).toReal - ε / l) - (x₀, (f x₀).toReal)), hUV ⟨hxU, ?_⟩,
        ⟨l, (x, (f x₀).toReal - ε / l), hl.le, hx_epi, rfl⟩⟩
      have hsnd : (l • ((x, (f x₀).toReal - ε / l) - (x₀, (f x₀).toReal))).2 = -ε := by
        change l * ((f x₀).toReal - ε / l - (f x₀).toReal) = -ε
        field_simp [hl.ne']
        ring
      rw [hsnd]
      exact mem_of_mem_nhds hV
    exact ((radialEpideriv_le_iff hbot htop).mpr hmem).trans_lt
      (EReal.coe_neg'.mpr (neg_lt_zero.mpr hε))

/-- Real-valued specialization of `radialEpideriv_lt_zero_iff_asymptotic_descent` in any real
topological vector space `E`. -/
theorem radialEpideriv_coe_lt_zero_iff_asymptotic_descent {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] {f : E → ℝ} {x₀ h : E} :
    radialEpideriv (fun z ↦ (f z : EReal)) x₀ h < 0 ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ U ∈ 𝓝 h, ∃ (l : ℝ) (x : E), 0 < l ∧ l • (x - x₀) ∈ U ∧
        l * (f x - f x₀) < -ε := by
  rw [radialEpideriv_lt_zero_iff_asymptotic_descent
    (f := fun z ↦ (f z : EReal)) (EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦ forall₂_congr fun U _ ↦
    exists_congr fun l ↦ exists_congr fun x ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_lt_coe_iff]

/-- Along the first coordinate axis `EuclideanSpace.single 0 1`, `smoothRidgeFun` has no ray
descent from `0`. -/
theorem not_isDescentDirection_smoothRidgeFun_zero_e0 :
    ¬ IsDescentDirection (fun p ↦ (smoothRidgeFun p : EReal)) 0
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  rw [isDescentDirection_coe_iff]
  rintro ⟨t, _, hlt⟩
  rw [zero_add, smoothRidgeFun_ray_zero, show smoothRidgeFun 0 = 0 by simp] at hlt
  exact lt_irrefl 0 hlt

/-- Smooth planar counterexample separating negative radial epiderivatives from ray descent: on
`EuclideanSpace ℝ (Fin 2)`, `smoothRidgeFun` is infinitely differentiable (`ContDiff ℝ (⊤ : ℕ∞)`)
and radially epidifferentiable at `0`, with
`radialEpideriv ... 0 (EuclideanSpace.single 0 1) = -1 < 0`, yet `EuclideanSpace.single 0 1` is
not a descent direction at `0`. -/
theorem disproof_radepiderdescent_euclidean_two :
    ContDiff ℝ (⊤ : ℕ∞) smoothRidgeFun ∧
      IsRadiallyEpidifferentiableAt (fun p ↦ (smoothRidgeFun p : EReal)) 0 ∧
      radialEpideriv (fun p ↦ (smoothRidgeFun p : EReal)) 0
        (EuclideanSpace.single 0 1) = (-1 : EReal) ∧
      radialEpideriv (fun p ↦ (smoothRidgeFun p : EReal)) 0
        (EuclideanSpace.single 0 1) < 0 ∧
      ¬ IsDescentDirection (fun p ↦ (smoothRidgeFun p : EReal)) 0
        (EuclideanSpace.single 0 1) :=
  ⟨contDiff_smoothRidgeFun, isRadiallyEpidifferentiableAt_smoothRidgeFun_zero,
    radialEpideriv_smoothRidgeFun_zero_e0,
    radialEpideriv_smoothRidgeFun_zero_e0_lt_zero,
    not_isDescentDirection_smoothRidgeFun_zero_e0⟩

end DescentDirections

/-! ### Global Optimality Condition -/

section GlobalOptimality

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousConstSMul ℝ E]

/-- Unconditional global optimality characterization via the radial epiderivative: for
`f : E → EReal` radially epidifferentiable at `x₀`, `f` attains its global minimum on `Set.univ`
at `x₀` if and only if `radialEpideriv f x₀` attains its global minimum on `Set.univ` at `0`. -/
theorem isMinOn_univ_iff_isMinOn_radialEpideriv {f : E → EReal} {x₀ : E}
    (hf : IsRadiallyEpidifferentiableAt f x₀) :
    IsMinOn f Set.univ x₀ ↔ IsMinOn (radialEpideriv f x₀) Set.univ 0 := by
  rw [isMinOn_univ_iff_forall_nonneg_radialEpideriv hf.ne_bot hf.ne_top, isMinOn_univ_iff,
    radialEpideriv_zero_right_eq_zero hf]

/-- Real-valued global optimality characterization via the radial epiderivative: for `f : E → ℝ`
radially epidifferentiable at `x₀`, `f` attains its global minimum on `Set.univ` at `x₀` if and
only if `radialEpideriv (fun z ↦ (f z : EReal)) x₀` attains its global minimum on `Set.univ` at
`0`. -/
theorem isMinOn_univ_coe_iff_isMinOn_radialEpideriv {f : E → ℝ} {x₀ : E}
    (hf : IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) x₀) :
    IsMinOn f Set.univ x₀ ↔
      IsMinOn (radialEpideriv (fun z ↦ (f z : EReal)) x₀) Set.univ 0 := by
  have hcoe : IsMinOn (fun z ↦ (f z : EReal)) Set.univ x₀ ↔ IsMinOn f Set.univ x₀ := by
    simp_rw [isMinOn_univ_iff, EReal.coe_le_coe_iff]
  exact hcoe.symm.trans (isMinOn_univ_iff_isMinOn_radialEpideriv hf)

end GlobalOptimality

/-! ### Worked Nonconvex Piecewise Example on `ex3Fun` -/

section Example13

/-- Value and radial epiderivative formula for `ex3Fun` at `x₀ = -1`: `ex3Fun (-1) = 0` and
`radialEpideriv ... (-1) h = if h ≤ 0 then -4 * h else h`. -/
theorem ex3Fun_at_neg_one_formula (h : ℝ) :
    ex3Fun (-1) = 0 ∧
      radialEpideriv (fun z ↦ (ex3Fun z : EReal)) (-1) h =
        if h ≤ 0 then ((-4 * h : ℝ) : EReal) else (h : EReal) := by
  refine ⟨by rw [ex3Fun_le_zero (by norm_num)]; norm_num, ?_⟩
  rcases radialEpideriv_ex3Fun (-1) h with
    ⟨_, hle, hpos, _, _, _, _, _, _, _, _, _, _, _, _⟩
  split_ifs with hh
  · exact hle ⟨rfl, hh⟩
  · exact hpos ⟨rfl, not_le.mp hh⟩

/-- Exact characterization of the weak subdifferential of `ex3Fun` at its global minimum
`x₀ = -1`: `innerWeakSubdiff ... (-1) = {(v, c) | 0 ≤ c ∧ -c - 4 ≤ v ≤ c + 1}`. -/
theorem innerWeakSubdiff_ex3Fun_neg_one :
    innerWeakSubdiff (fun z ↦ (ex3Fun z : EReal)) (-1) =
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ -p.2 - 4 ≤ p.1 ∧ p.1 ≤ p.2 + 1} := by
  rw [← innerWeakSubdiff_radialEpideriv_zero_eq]
  ext ⟨v, c⟩
  have h0 : radialEpideriv (fun z ↦ (ex3Fun z : EReal)) (-1) 0 = 0 :=
    radialEpideriv_zero_right_eq_zero (isRadiallyEpidifferentiableAt_ex3Fun (-1))
  rw [mem_innerWeakSubdiff_iff, mem_ofPred_eq]
  simp only [h0, ne_eq, EReal.zero_ne_bot, EReal.zero_ne_top, not_false_eq_true, true_and,
    EReal.toReal_zero, zero_add, sub_zero]
  constructor
  · rintro ⟨hc, hle⟩
    refine ⟨hc, ?_, ?_⟩
    · have hm := hle (-1)
      have hrad : radialEpideriv (fun z ↦ (ex3Fun z : EReal)) (-1) (-1) = ((4 : ℝ) : EReal) := by
        rw [(ex3Fun_at_neg_one_formula (-1)).2]
        have hle_neg : (-1 : ℝ) ≤ 0 := by norm_num
        simp only [hle_neg, ↓reduceIte]
        congr 1
        norm_num
      rw [hrad, EReal.coe_le_coe_iff, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs,
        abs_neg, abs_one, mul_one] at hm
      linarith
    · have hp := hle 1
      have hrad : radialEpideriv (fun z ↦ (ex3Fun z : EReal)) (-1) 1 = ((1 : ℝ) : EReal) := by
        rw [(ex3Fun_at_neg_one_formula 1).2]
        have hnot_le : ¬ (1 : ℝ) ≤ 0 := by norm_num
        simp only [hnot_le, ↓reduceIte]
      rw [hrad, EReal.coe_le_coe_iff, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs,
        abs_one, mul_one] at hp
      linarith
  · rintro ⟨hc, hlow, hhigh⟩
    refine ⟨hc, fun h ↦ ?_⟩
    rw [(ex3Fun_at_neg_one_formula h).2]
    split_ifs with hh
    · rw [EReal.coe_le_coe_iff, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs,
        abs_of_nonpos hh]
      nlinarith
    · have hh_pos : 0 < h := not_le.mp hh
      rw [EReal.coe_le_coe_iff, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs,
        abs_of_pos hh_pos]
      nlinarith

/-- Global optimality of `ex3Fun` at `x₀ = -1`: `0` is a global minimizer of
`radialEpideriv ... (-1)`, `-1` is a global minimizer of `ex3Fun`, and `(0, 0)` belongs to
`innerWeakSubdiff ... (-1)`. -/
theorem ex3Fun_globalMin_neg_one :
    IsMinOn ex3Fun Set.univ (-1) ∧
      ((0 : ℝ), (0 : ℝ)) ∈ innerWeakSubdiff (fun z ↦ (ex3Fun z : EReal)) (-1) ∧
      IsMinOn (radialEpideriv (fun z ↦ (ex3Fun z : EReal)) (-1)) Set.univ 0 := by
  have hmin_rad : IsMinOn (radialEpideriv (fun z ↦ (ex3Fun z : EReal)) (-1)) Set.univ 0 := by
    rw [isMinOn_univ_iff]
    intro h
    rw [radialEpideriv_zero_right_eq_zero (isRadiallyEpidifferentiableAt_ex3Fun (-1)),
      (ex3Fun_at_neg_one_formula h).2]
    split_ifs with hh
    · exact EReal.coe_nonneg.mpr (by linarith)
    · exact EReal.coe_nonneg.mpr (not_le.mp hh).le
  have hmin_f : IsMinOn ex3Fun Set.univ (-1) :=
    (isMinOn_univ_coe_iff_isMinOn_radialEpideriv
      (isRadiallyEpidifferentiableAt_ex3Fun (-1))).mpr hmin_rad
  have hzero_mem : ((0 : ℝ), (0 : ℝ)) ∈ innerWeakSubdiff (fun z ↦ (ex3Fun z : EReal)) (-1) := by
    rw [innerWeakSubdiff_ex3Fun_neg_one, mem_ofPred_eq]
    norm_num
  exact ⟨hmin_f, hzero_mem, hmin_rad⟩

/-- Scalar line-search problem along `h = -1` from `x₀ = 1` for `ex3Fun`: `t = 2` minimizes
`t ↦ ex3Fun (1 - t)` over `Ioi (0 : ℝ)` and is the unique positive step achieving `0`. -/
theorem ex3Fun_scalar_lineSearch_at_one :
    IsMinOn (fun t : ℝ ↦ ex3Fun (1 - t)) (Ioi 0) 2 ∧
      ∀ t : ℝ, 0 < t → (ex3Fun (1 - t) = 0 ↔ t = 2) := by
  have hneg1_val : ex3Fun (-1) = 0 := (ex3Fun_at_neg_one_formula 0).1
  have htwo_val : ex3Fun ((1 : ℝ) - 2) = 0 := by
    rw [show (1 : ℝ) - 2 = -1 by ring, hneg1_val]
  refine ⟨fun t (_ : 0 < t) ↦ ?_, fun t _ ↦ ?_⟩
  · change ex3Fun ((1 : ℝ) - 2) ≤ ex3Fun (1 - t)
    rw [htwo_val, ← hneg1_val]
    exact ex3Fun_globalMin_neg_one.1 (mem_univ _)
  · constructor
    · intro ht0
      rcases le_or_gt (1 - t) 0 with hle | hgt
      · rw [ex3Fun_le_zero hle] at ht0
        have habs : |1 - t + 1| = 0 := by linarith
        linarith [abs_eq_zero.mp habs]
      · rw [ex3Fun_gt_zero hgt] at ht0
        linarith [abs_nonneg (1 - t - 1)]
    · rintro rfl
      exact htwo_val

/-- Local (non-global) optimality and descent escape for `ex3Fun` at `x₀ = 1`: `1` is a local
minimizer of `ex3Fun`, not a global minimizer, `0` is not a minimizer of `radialEpideriv ... 1`,
`(0, 0) ∉ innerWeakSubdiff ... 1`, and `h = -1` is a descent direction at `1` realized at step
`t = 2` where `ex3Fun (1 + 2 * (-1)) = 0 < 3 = ex3Fun 1` attains the global minimum `-1`. -/
theorem ex3Fun_localMin_not_globalMin_one :
    IsLocalMin ex3Fun 1 ∧
      ¬ IsMinOn ex3Fun Set.univ 1 ∧
      ¬ IsMinOn (radialEpideriv (fun z ↦ (ex3Fun z : EReal)) 1) Set.univ 0 ∧
      ((0 : ℝ), (0 : ℝ)) ∉ innerWeakSubdiff (fun z ↦ (ex3Fun z : EReal)) 1 ∧
      IsDescentDirection (fun z ↦ (ex3Fun z : EReal)) 1 (-1) ∧
      ex3Fun (1 + 2 * (-1)) = 0 ∧
      ex3Fun 1 = 3 ∧
      IsMinOn ex3Fun Set.univ (1 + 2 * (-1)) := by
  have h1_val : ex3Fun 1 = 3 := (ex3Fun_at_one_formula 0).1
  have hneg1_val : ex3Fun (-1) = 0 := (ex3Fun_at_neg_one_formula 0).1
  have hstep_eq : (1 : ℝ) + 2 * (-1) = -1 := by ring
  have hloc : IsLocalMin ex3Fun 1 := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with x (hx : 0 < x)
    rw [h1_val, ex3Fun_gt_zero hx]
    linarith [abs_nonneg (x - 1)]
  have hnot_min_f : ¬ IsMinOn ex3Fun Set.univ 1 := by
    rw [isMinOn_univ_iff]
    intro hall
    have hle := hall (-1)
    rw [h1_val, hneg1_val] at hle
    linarith
  have hnot_min_rad : ¬ IsMinOn (radialEpideriv (fun z ↦ (ex3Fun z : EReal)) 1) Set.univ 0 :=
    fun hrad ↦ hnot_min_f
      ((isMinOn_univ_coe_iff_isMinOn_radialEpideriv
        (isRadiallyEpidifferentiableAt_ex3Fun 1)).mpr hrad)
  have hnot_weak : ((0 : ℝ), (0 : ℝ)) ∉ innerWeakSubdiff (fun z ↦ (ex3Fun z : EReal)) 1 :=
    ex3Fun_weakSubdiff_discrepancy_zero.2.2.2.2
  have hdesc : IsDescentDirection (fun z ↦ (ex3Fun z : EReal)) 1 (-1) := by
    rw [isDescentDirection_coe_iff]
    refine ⟨2, zero_lt_two, ?_⟩
    rw [smul_eq_mul, hstep_eq, hneg1_val, h1_val]
    norm_num
  refine ⟨hloc, hnot_min_f, hnot_min_rad, hnot_weak, hdesc, ?_, h1_val, ?_⟩
  · rw [hstep_eq, hneg1_val]
  · rw [hstep_eq]
    exact ex3Fun_globalMin_neg_one.1

end Example13

end Papers.arxiv_2209_02118
