module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Olivier Parisé, "Involutions of
   Bicomplex Numbers", arXiv:2207.06636, https://arxiv.org/abs/2207.06636. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06636.Classification
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Geometry of Bicomplex Involutions and Pseudo-Conjugates

Formalizes the four-dimensional Euclidean geometric interpretation of all six bicomplex conjugates
and both pseudo-conjugates in `EuclideanSpace ℝ (Fin 4)`:

- Orthogonal hyperplane reflections `hyperplaneRefl` via Mathlib's `(ℝ ∙ a)ᗮ.reflection`, the
  Householder reflection formula `hyperplaneRefl_apply` for nonzero normal vectors `a`, and the
  counterexample `errata_reflection_formula_counterexample` to the missing-factor-of-`2` reflection
  formula.
- The five normal vectors `normalI₁`, `normalI₂`, `normalJ₁`, `normalA₄`, `normalA₅` and their
  hyperplane reflections `reflI₁`, `reflI₂`, `reflJ₁`, `reflA₄`, `reflA₅`, together with exact
  coordinate evaluation formulas and fixed-point hyperplane characterizations.
- Coordinate formulas `realCoords_conj0` through `realCoords_pseudoConj7`, reflection-composition
  identities for `conj1`–`conj3`, single hyperplane reflection identities for `conj4`–`conj5`,
  dual triple-reflection decompositions for `pseudoConj6` and `pseudoConj7`, and Euclidean norm and
  inner-product preservation `norm_realCoords_map` and `orthogonalOfBijective` for all eight
  bijective `ℝ`-linear multiplicative maps.

## Main declarations

- `Papers.arxiv_2207_06636.hyperplaneRefl`, `Papers.arxiv_2207_06636.hyperplaneRefl_apply`,
  `Papers.arxiv_2207_06636.hyperplaneRefl_eq_self_iff`,
  `Papers.arxiv_2207_06636.errata_reflection_formula_counterexample`.
- `Papers.arxiv_2207_06636.normalI₁`, `Papers.arxiv_2207_06636.normalI₂`,
  `Papers.arxiv_2207_06636.normalJ₁`, `Papers.arxiv_2207_06636.normalA₄`,
  `Papers.arxiv_2207_06636.normalA₅`.
- `Papers.arxiv_2207_06636.reflI₁`, `Papers.arxiv_2207_06636.reflI₂`,
  `Papers.arxiv_2207_06636.reflJ₁`, `Papers.arxiv_2207_06636.reflA₄`,
  `Papers.arxiv_2207_06636.reflA₅`.
- `Papers.arxiv_2207_06636.realCoords_conj1` through
  `Papers.arxiv_2207_06636.realCoords_pseudoConj7`.
- `Papers.arxiv_2207_06636.realCoords_conj1_eq_comp` through
  `Papers.arxiv_2207_06636.realCoords_pseudoConj7_eq_comp₂`.
- `Papers.arxiv_2207_06636.norm_realCoords_map`,
  `Papers.arxiv_2207_06636.orthogonalOfBijective`,
  `Papers.arxiv_2207_06636.inner_realCoords_map`.

## Source correspondence

Formalizes Section 5 of Pierre-Olivier Parisé, *Involutions of
Bicomplex Numbers* (`comm_Alg.tex`).

## Formalization Notes

- Section 5's Householder reflection equation omits the factor of `2` in the numerator, writing
  `R_{\mathbf{a}}(\mathbf{s}) := \mathbf{s} - \frac{\mathbf{s} \cdot \mathbf{a}}{\mathbf{a}
  \cdot \mathbf{a}} \mathbf{a}` instead of `\mathbf{s} - \frac{2 (\mathbf{s} \cdot \mathbf{a})}
  {\mathbf{a} \cdot \mathbf{a}} \mathbf{a}`. Formalized in
  `errata_reflection_formula_counterexample` and repaired in `hyperplaneRefl_apply`.
-/

@[expose] public section

namespace Papers.arxiv_2207_06636

section HyperplaneReflections

private lemma inner_vec4 (u v : EuclideanSpace ℝ (Fin 4)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma ne_zero_of_coord_ne {a : EuclideanSpace ℝ (Fin 4)} (k : Fin 4) (hk : a k ≠ 0) :
    a ≠ 0 := by
  intro h
  apply hk
  rw [h, PiLp.zero_apply]

/-- Orthogonal reflection of `EuclideanSpace ℝ (Fin 4)` across the hyperplane orthogonal to `a`. -/
noncomputable def hyperplaneRefl (a : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (ℝ ∙ a)ᗮ.reflection

/-- `hyperplaneRefl a` is its own inverse. -/
@[simp] theorem hyperplaneRefl_symm (a : EuclideanSpace ℝ (Fin 4)) :
    (hyperplaneRefl a).symm = hyperplaneRefl a := rfl

/-- Applying `hyperplaneRefl a` twice returns the original vector. -/
@[simp] theorem hyperplaneRefl_involutive (a v : EuclideanSpace ℝ (Fin 4)) :
    hyperplaneRefl a (hyperplaneRefl a v) = v :=
  (ℝ ∙ a)ᗮ.reflection_reflection v

/-- `hyperplaneRefl a` preserves the Euclidean norm. -/
theorem norm_hyperplaneRefl (a v : EuclideanSpace ℝ (Fin 4)) :
    ‖hyperplaneRefl a v‖ = ‖v‖ :=
  (hyperplaneRefl a).norm_map v

/-- A vector is fixed by `hyperplaneRefl a` if and only if it is orthogonal to `a`. -/
theorem hyperplaneRefl_eq_self_iff (a v : EuclideanSpace ℝ (Fin 4)) :
    hyperplaneRefl a v = v ↔ inner ℝ v a = 0 := by
  rw [hyperplaneRefl, Submodule.reflection_eq_self_iff,
    Submodule.mem_orthogonal_singleton_iff_inner_left]

/-- Scaling a normal vector by a nonzero real scalar leaves `hyperplaneRefl` unchanged. -/
theorem hyperplaneRefl_smul {c : ℝ} (hc : c ≠ 0) (a : EuclideanSpace ℝ (Fin 4)) :
    hyperplaneRefl (c • a) = hyperplaneRefl a := by
  ext v
  simp [hyperplaneRefl, Submodule.span_singleton_smul_eq hc.isUnit a]

private lemma starProjection_span_singleton {a : EuclideanSpace ℝ (Fin 4)} (ha : a ≠ 0)
    (v : EuclideanSpace ℝ (Fin 4)) :
    (ℝ ∙ a).starProjection v = (inner ℝ v a / inner ℝ a a) • a := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)
  · intro w hw
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hnorm : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
    rw [inner_sub_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [inner_self_eq_norm_sq_to_K, conj_trivial]
    field_simp
    ring

/-- Explicit Householder reflection formula for `hyperplaneRefl a` when `a ≠ 0`. -/
theorem hyperplaneRefl_apply {a : EuclideanSpace ℝ (Fin 4)} (ha : a ≠ 0)
    (v : EuclideanSpace ℝ (Fin 4)) :
    hyperplaneRefl a v = v - ((2 * inner ℝ v a) / inner ℝ a a) • a := by
  rw [hyperplaneRefl, Submodule.reflection_orthogonal_apply, Submodule.reflection_apply,
    starProjection_span_singleton ha v, neg_sub, ← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul,
    mul_div_assoc']
  norm_num

/-- Counterexample showing that omitting the factor of `2` in the Householder reflection formula
produces `(0, 1/2, -1/2, 0)` instead of `(0, 0, -1, 0)` at `a₄ = (0, 1, 1, 0)` and
`v = (0, 1, 0, 0)`, whereas `hyperplaneRefl a₄ v` yields `(0, 0, -1, 0)`. -/
theorem errata_reflection_formula_counterexample :
    let a₄ : EuclideanSpace ℝ (Fin 4) := !₂[0, 1, 1, 0]
    let v : EuclideanSpace ℝ (Fin 4) := !₂[0, 1, 0, 0]
    v - (inner ℝ v a₄ / inner ℝ a₄ a₄) • a₄ ≠ !₂[0, 0, -1, 0] ∧
      hyperplaneRefl a₄ v = !₂[0, 0, -1, 0] := by
  intro a₄ v
  have ha₄ : a₄ ≠ 0 := ne_zero_of_coord_ne 1 (by simp [a₄])
  have hva : inner ℝ v a₄ = 1 := by rw [inner_vec4]; simp [v, a₄]
  have haa : inner ℝ a₄ a₄ = 2 := by rw [inner_vec4]; simp [a₄]; norm_num
  refine ⟨?_, ?_⟩
  · intro h
    rw [hva, haa] at h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1) h
    simp [v, a₄] at h1
    norm_num at h1
  · rw [hyperplaneRefl_apply ha₄ v, hva, haa]
    ext k
    fin_cases k <;> simp [v, a₄]

end HyperplaneReflections

section NormalVectorsAndReflections

/-- Unit normal vector `(0, 1, 0, 0)` orthogonal to the coordinate hyperplane `x_{i₁} = 0`. -/
noncomputable def normalI₁ : EuclideanSpace ℝ (Fin 4) := !₂[0, 1, 0, 0]

/-- Unit normal vector `(0, 0, 1, 0)` orthogonal to the coordinate hyperplane `x_{i₂} = 0`. -/
noncomputable def normalI₂ : EuclideanSpace ℝ (Fin 4) := !₂[0, 0, 1, 0]

/-- Unit normal vector `(0, 0, 0, 1)` orthogonal to the coordinate hyperplane `x_{j₁} = 0`. -/
noncomputable def normalJ₁ : EuclideanSpace ℝ (Fin 4) := !₂[0, 0, 0, 1]

/-- Normal vector `(0, 1, 1, 0)` orthogonal to the hyperplane `x_{i₁} + x_{i₂} = 0`. -/
noncomputable def normalA₄ : EuclideanSpace ℝ (Fin 4) := !₂[0, 1, 1, 0]

/-- Normal vector `(0, 1, -1, 0)` orthogonal to the hyperplane `x_{i₁} - x_{i₂} = 0`. -/
noncomputable def normalA₅ : EuclideanSpace ℝ (Fin 4) := !₂[0, 1, -1, 0]

private lemma normalI₁_ne_zero : normalI₁ ≠ 0 := ne_zero_of_coord_ne 1 (by simp [normalI₁])
private lemma normalI₂_ne_zero : normalI₂ ≠ 0 := ne_zero_of_coord_ne 2 (by simp [normalI₂])
private lemma normalJ₁_ne_zero : normalJ₁ ≠ 0 := ne_zero_of_coord_ne 3 (by simp [normalJ₁])
private lemma normalA₄_ne_zero : normalA₄ ≠ 0 := ne_zero_of_coord_ne 1 (by simp [normalA₄])
private lemma normalA₅_ne_zero : normalA₅ ≠ 0 := ne_zero_of_coord_ne 1 (by simp [normalA₅])

/-- Orthogonal reflection across the hyperplane `x_{i₁} = 0`. -/
noncomputable def reflI₁ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  hyperplaneRefl normalI₁

/-- Orthogonal reflection across the hyperplane `x_{i₂} = 0`. -/
noncomputable def reflI₂ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  hyperplaneRefl normalI₂

/-- Orthogonal reflection across the hyperplane `x_{j₁} = 0`. -/
noncomputable def reflJ₁ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  hyperplaneRefl normalJ₁

/-- Orthogonal reflection across the hyperplane `x_{i₁} + x_{i₂} = 0`. -/
noncomputable def reflA₄ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  hyperplaneRefl normalA₄

/-- Orthogonal reflection across the hyperplane `x_{i₁} - x_{i₂} = 0`. -/
noncomputable def reflA₅ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  hyperplaneRefl normalA₅

private lemma hyperplaneRefl_of_coords {a : EuclideanSpace ℝ (Fin 4)} (ha : a ≠ 0)
    (a₀ a₁ a₂ a₃ : ℝ) (h0 : a 0 = a₀) (h1 : a 1 = a₁) (h2 : a 2 = a₂) (h3 : a 3 = a₃)
    (x₁ xi₁ xi₂ xj₁ y₁ yi₁ yi₂ yj₁ : ℝ)
    (hy0 : x₁ - ((2 * (x₁ * a₀ + xi₁ * a₁ + xi₂ * a₂ + xj₁ * a₃)) /
      (a₀ * a₀ + a₁ * a₁ + a₂ * a₂ + a₃ * a₃)) * a₀ = y₁)
    (hy1 : xi₁ - ((2 * (x₁ * a₀ + xi₁ * a₁ + xi₂ * a₂ + xj₁ * a₃)) /
      (a₀ * a₀ + a₁ * a₁ + a₂ * a₂ + a₃ * a₃)) * a₁ = yi₁)
    (hy2 : xi₂ - ((2 * (x₁ * a₀ + xi₁ * a₁ + xi₂ * a₂ + xj₁ * a₃)) /
      (a₀ * a₀ + a₁ * a₁ + a₂ * a₂ + a₃ * a₃)) * a₂ = yi₂)
    (hy3 : xj₁ - ((2 * (x₁ * a₀ + xi₁ * a₁ + xi₂ * a₂ + xj₁ * a₃)) /
      (a₀ * a₀ + a₁ * a₁ + a₂ * a₂ + a₃ * a₃)) * a₃ = yj₁) :
    hyperplaneRefl a !₂[x₁, xi₁, xi₂, xj₁] = !₂[y₁, yi₁, yi₂, yj₁] := by
  let v : EuclideanSpace ℝ (Fin 4) := !₂[x₁, xi₁, xi₂, xj₁]
  have hva : inner ℝ v a = x₁ * a₀ + xi₁ * a₁ + xi₂ * a₂ + xj₁ * a₃ := by
    rw [inner_vec4, h0, h1, h2, h3]; rfl
  have haa : inner ℝ a a = a₀ * a₀ + a₁ * a₁ + a₂ * a₂ + a₃ * a₃ := by
    rw [inner_vec4, h0, h1, h2, h3]
  change hyperplaneRefl a v = !₂[y₁, yi₁, yi₂, yj₁]
  rw [hyperplaneRefl_apply ha v, hva, haa]
  ext k
  fin_cases k <;> simp [v, smul_eq_mul, h0, h1, h2, h3, hy0, hy1, hy2, hy3]

/-- Coordinate formula for `reflI₁`: negates the `i₁`-coordinate. -/
@[simp] theorem reflI₁_apply (x₁ xi₁ xi₂ xj₁ : ℝ) :
    reflI₁ !₂[x₁, xi₁, xi₂, xj₁] = !₂[x₁, -xi₁, xi₂, xj₁] :=
  hyperplaneRefl_of_coords normalI₁_ne_zero 0 1 0 0 rfl rfl rfl rfl
    x₁ xi₁ xi₂ xj₁ x₁ (-xi₁) xi₂ xj₁
    (by ring) (by ring) (by ring) (by ring)

/-- Coordinate formula for `reflI₂`: negates the `i₂`-coordinate. -/
@[simp] theorem reflI₂_apply (x₁ xi₁ xi₂ xj₁ : ℝ) :
    reflI₂ !₂[x₁, xi₁, xi₂, xj₁] = !₂[x₁, xi₁, -xi₂, xj₁] :=
  hyperplaneRefl_of_coords normalI₂_ne_zero 0 0 1 0 rfl rfl rfl rfl
    x₁ xi₁ xi₂ xj₁ x₁ xi₁ (-xi₂) xj₁
    (by ring) (by ring) (by ring) (by ring)

/-- Coordinate formula for `reflJ₁`: negates the `j₁`-coordinate. -/
@[simp] theorem reflJ₁_apply (x₁ xi₁ xi₂ xj₁ : ℝ) :
    reflJ₁ !₂[x₁, xi₁, xi₂, xj₁] = !₂[x₁, xi₁, xi₂, -xj₁] :=
  hyperplaneRefl_of_coords normalJ₁_ne_zero 0 0 0 1 rfl rfl rfl rfl
    x₁ xi₁ xi₂ xj₁ x₁ xi₁ xi₂ (-xj₁)
    (by ring) (by ring) (by ring) (by ring)

/-- Coordinate formula for `reflA₄`: sends `(x₁, x_{i₁}, x_{i₂}, x_{j₁})` to
`(x₁, -x_{i₂}, -x_{i₁}, x_{j₁})`. -/
@[simp] theorem reflA₄_apply (x₁ xi₁ xi₂ xj₁ : ℝ) :
    reflA₄ !₂[x₁, xi₁, xi₂, xj₁] = !₂[x₁, -xi₂, -xi₁, xj₁] :=
  hyperplaneRefl_of_coords normalA₄_ne_zero 0 1 1 0 rfl rfl rfl rfl
    x₁ xi₁ xi₂ xj₁ x₁ (-xi₂) (-xi₁) xj₁
    (by ring) (by ring) (by ring) (by ring)

/-- Coordinate formula for `reflA₅`: swaps the `i₁`- and `i₂`-coordinates. -/
@[simp] theorem reflA₅_apply (x₁ xi₁ xi₂ xj₁ : ℝ) :
    reflA₅ !₂[x₁, xi₁, xi₂, xj₁] = !₂[x₁, xi₂, xi₁, xj₁] :=
  hyperplaneRefl_of_coords normalA₅_ne_zero 0 1 (-1) 0 rfl rfl rfl rfl
    x₁ xi₁ xi₂ xj₁ x₁ xi₂ xi₁ xj₁
    (by ring) (by ring) (by ring) (by ring)

/-- Fixed-point hyperplane characterization for `reflI₁`: `reflI₁ v = v ↔ v 1 = 0`. -/
theorem reflI₁_eq_self_iff (v : EuclideanSpace ℝ (Fin 4)) : reflI₁ v = v ↔ v 1 = 0 := by
  rw [reflI₁, hyperplaneRefl_eq_self_iff, inner_vec4, normalI₁]
  simp

/-- Fixed-point hyperplane characterization for `reflI₂`: `reflI₂ v = v ↔ v 2 = 0`. -/
theorem reflI₂_eq_self_iff (v : EuclideanSpace ℝ (Fin 4)) : reflI₂ v = v ↔ v 2 = 0 := by
  rw [reflI₂, hyperplaneRefl_eq_self_iff, inner_vec4, normalI₂]
  simp

/-- Fixed-point hyperplane characterization for `reflJ₁`: `reflJ₁ v = v ↔ v 3 = 0`. -/
theorem reflJ₁_eq_self_iff (v : EuclideanSpace ℝ (Fin 4)) : reflJ₁ v = v ↔ v 3 = 0 := by
  rw [reflJ₁, hyperplaneRefl_eq_self_iff, inner_vec4, normalJ₁]
  simp

/-- Fixed-point hyperplane characterization for `reflA₄`: `reflA₄ v = v ↔ v 1 + v 2 = 0`. -/
theorem reflA₄_eq_self_iff (v : EuclideanSpace ℝ (Fin 4)) : reflA₄ v = v ↔ v 1 + v 2 = 0 := by
  rw [reflA₄, hyperplaneRefl_eq_self_iff, inner_vec4, normalA₄]
  simp

/-- Fixed-point hyperplane characterization for `reflA₅`: `reflA₅ v = v ↔ v 1 - v 2 = 0`. -/
theorem reflA₅_eq_self_iff (v : EuclideanSpace ℝ (Fin 4)) : reflA₅ v = v ↔ v 1 - v 2 = 0 := by
  rw [reflA₅, hyperplaneRefl_eq_self_iff, inner_vec4, normalA₅]
  simp [sub_eq_add_neg]

end NormalVectorsAndReflections

section GeometricInterpretations

private lemma mkReal_eq_linear (x₁ xi₁ xi₂ xj₁ : ℝ) :
    mkReal x₁ xi₁ xi₂ xj₁ = x₁ • 1 + xi₁ • i₁ + xi₂ • i₂ + xj₁ • j₁ := by
  apply ext_realCoords
  ext k
  fin_cases k <;> simp

private lemma realCoords_map_mkReal {f : Bicomplex → Bicomplex}
    (hf : IsRealLinearMul f) (hsurj : Function.Surjective f) (x₁ xi₁ xi₂ xj₁ : ℝ) :
    realCoords (f (mkReal x₁ xi₁ xi₂ xj₁)) =
      x₁ • !₂[1, 0, 0, 0] + xi₁ • realCoords (f i₁) +
        xi₂ • realCoords (f i₂) + xj₁ • realCoords (f j₁) := by
  rw [mkReal_eq_linear, hf.map_add, hf.map_add, hf.map_add,
    hf.map_smul, hf.map_smul, hf.map_smul, hf.map_smul,
    hf.map_one_of_surjective hsurj,
    realCoords_add, realCoords_add, realCoords_add,
    realCoords_smul, realCoords_smul, realCoords_smul, realCoords_smul, realCoords_one]

private lemma realCoords_eq_vec (s : Bicomplex) :
    realCoords s = !₂[realCoords s 0, realCoords s 1, realCoords s 2, realCoords s 3] := by
  ext k
  fin_cases k <;> rfl

private lemma vec4_eq_self (v : EuclideanSpace ℝ (Fin 4)) :
    !₂[v 0, v 1, v 2, v 3] = v := by
  ext k
  fin_cases k <;> rfl

/-- Real four-tuple coordinate formula for `conj0`. -/
theorem realCoords_conj0 (s : Bicomplex) : realCoords (conj0 s) = realCoords s := rfl

/-- Real four-tuple coordinate formula for `conj1`:
`(x₁, x_{i₁}, x_{i₂}, x_{j₁}) ↦ (x₁, x_{i₁}, -x_{i₂}, -x_{j₁})`. -/
theorem realCoords_conj1 (s : Bicomplex) :
    realCoords (conj1 s) =
      !₂[realCoords s 0, realCoords s 1, -realCoords s 2, -realCoords s 3] := by
  conv_lhs => rw [← mkReal_realCoords s]
  rw [realCoords_map_mkReal conj1_isRealLinearMul conj1_bijective.surjective]
  ext k; fin_cases k <;> simp

/-- Real four-tuple coordinate formula for `conj2`:
`(x₁, x_{i₁}, x_{i₂}, x_{j₁}) ↦ (x₁, -x_{i₁}, x_{i₂}, -x_{j₁})`. -/
theorem realCoords_conj2 (s : Bicomplex) :
    realCoords (conj2 s) =
      !₂[realCoords s 0, -realCoords s 1, realCoords s 2, -realCoords s 3] := by
  conv_lhs => rw [← mkReal_realCoords s]
  rw [realCoords_map_mkReal conj2_isRealLinearMul conj2_bijective.surjective]
  ext k; fin_cases k <;> simp

/-- Real four-tuple coordinate formula for `conj3`:
`(x₁, x_{i₁}, x_{i₂}, x_{j₁}) ↦ (x₁, -x_{i₁}, -x_{i₂}, x_{j₁})`. -/
theorem realCoords_conj3 (s : Bicomplex) :
    realCoords (conj3 s) =
      !₂[realCoords s 0, -realCoords s 1, -realCoords s 2, realCoords s 3] := by
  conv_lhs => rw [← mkReal_realCoords s]
  rw [realCoords_map_mkReal conj3_isRealLinearMul conj3_bijective.surjective]
  ext k; fin_cases k <;> simp

/-- Real four-tuple coordinate formula for `conj4`:
`(x₁, x_{i₁}, x_{i₂}, x_{j₁}) ↦ (x₁, -x_{i₂}, -x_{i₁}, x_{j₁})`. -/
theorem realCoords_conj4 (s : Bicomplex) :
    realCoords (conj4 s) =
      !₂[realCoords s 0, -realCoords s 2, -realCoords s 1, realCoords s 3] := by
  conv_lhs => rw [← mkReal_realCoords s]
  rw [realCoords_map_mkReal conj4_isRealLinearMul conj4_bijective.surjective]
  ext k; fin_cases k <;> simp

/-- Real four-tuple coordinate formula for `conj5`:
`(x₁, x_{i₁}, x_{i₂}, x_{j₁}) ↦ (x₁, x_{i₂}, x_{i₁}, x_{j₁})`. -/
theorem realCoords_conj5 (s : Bicomplex) :
    realCoords (conj5 s) =
      !₂[realCoords s 0, realCoords s 2, realCoords s 1, realCoords s 3] := by
  conv_lhs => rw [← mkReal_realCoords s]
  rw [realCoords_map_mkReal conj5_isRealLinearMul conj5_bijective.surjective]
  ext k; fin_cases k <;> simp

/-- Real four-tuple coordinate formula for `pseudoConj6`:
`(x₁, x_{i₁}, x_{i₂}, x_{j₁}) ↦ (x₁, -x_{i₂}, x_{i₁}, -x_{j₁})`. -/
theorem realCoords_pseudoConj6 (s : Bicomplex) :
    realCoords (pseudoConj6 s) =
      !₂[realCoords s 0, -realCoords s 2, realCoords s 1, -realCoords s 3] := by
  conv_lhs => rw [← mkReal_realCoords s]
  rw [realCoords_map_mkReal pseudoConj6_isRealLinearMul pseudoConj6_bijective.surjective]
  ext k; fin_cases k <;> simp

/-- Real four-tuple coordinate formula for `pseudoConj7`:
`(x₁, x_{i₁}, x_{i₂}, x_{j₁}) ↦ (x₁, x_{i₂}, -x_{i₁}, -x_{j₁})`. -/
theorem realCoords_pseudoConj7 (s : Bicomplex) :
    realCoords (pseudoConj7 s) =
      !₂[realCoords s 0, realCoords s 2, -realCoords s 1, -realCoords s 3] := by
  conv_lhs => rw [← mkReal_realCoords s]
  rw [realCoords_map_mkReal pseudoConj7_isRealLinearMul pseudoConj7_bijective.surjective]
  ext k; fin_cases k <;> simp

/-- Action of `conj0` on `mkReal x₁ xi₁ xi₂ xj₁`. -/
@[simp] theorem conj0_mkReal (x₁ xi₁ xi₂ xj₁ : ℝ) :
    conj0 (mkReal x₁ xi₁ xi₂ xj₁) = mkReal x₁ xi₁ xi₂ xj₁ := rfl

/-- Action of `conj1` on `mkReal x₁ xi₁ xi₂ xj₁`. -/
@[simp] theorem conj1_mkReal (x₁ xi₁ xi₂ xj₁ : ℝ) :
    conj1 (mkReal x₁ xi₁ xi₂ xj₁) = mkReal x₁ xi₁ (-xi₂) (-xj₁) := by
  apply ext_realCoords; rw [realCoords_conj1, realCoords_mkReal, realCoords_mkReal]; rfl

/-- Action of `conj2` on `mkReal x₁ xi₁ xi₂ xj₁`. -/
@[simp] theorem conj2_mkReal (x₁ xi₁ xi₂ xj₁ : ℝ) :
    conj2 (mkReal x₁ xi₁ xi₂ xj₁) = mkReal x₁ (-xi₁) xi₂ (-xj₁) := by
  apply ext_realCoords; rw [realCoords_conj2, realCoords_mkReal, realCoords_mkReal]; rfl

/-- Action of `conj3` on `mkReal x₁ xi₁ xi₂ xj₁`. -/
@[simp] theorem conj3_mkReal (x₁ xi₁ xi₂ xj₁ : ℝ) :
    conj3 (mkReal x₁ xi₁ xi₂ xj₁) = mkReal x₁ (-xi₁) (-xi₂) xj₁ := by
  apply ext_realCoords; rw [realCoords_conj3, realCoords_mkReal, realCoords_mkReal]; rfl

/-- Action of `conj4` on `mkReal x₁ xi₁ xi₂ xj₁`. -/
@[simp] theorem conj4_mkReal (x₁ xi₁ xi₂ xj₁ : ℝ) :
    conj4 (mkReal x₁ xi₁ xi₂ xj₁) = mkReal x₁ (-xi₂) (-xi₁) xj₁ := by
  apply ext_realCoords; rw [realCoords_conj4, realCoords_mkReal, realCoords_mkReal]; rfl

/-- Action of `conj5` on `mkReal x₁ xi₁ xi₂ xj₁`. -/
@[simp] theorem conj5_mkReal (x₁ xi₁ xi₂ xj₁ : ℝ) :
    conj5 (mkReal x₁ xi₁ xi₂ xj₁) = mkReal x₁ xi₂ xi₁ xj₁ := by
  apply ext_realCoords; rw [realCoords_conj5, realCoords_mkReal, realCoords_mkReal]; rfl

/-- Action of `pseudoConj6` on `mkReal x₁ xi₁ xi₂ xj₁`. -/
@[simp] theorem pseudoConj6_mkReal (x₁ xi₁ xi₂ xj₁ : ℝ) :
    pseudoConj6 (mkReal x₁ xi₁ xi₂ xj₁) = mkReal x₁ (-xi₂) xi₁ (-xj₁) := by
  apply ext_realCoords; rw [realCoords_pseudoConj6, realCoords_mkReal, realCoords_mkReal]; rfl

/-- Action of `pseudoConj7` on `mkReal x₁ xi₁ xi₂ xj₁`. -/
@[simp] theorem pseudoConj7_mkReal (x₁ xi₁ xi₂ xj₁ : ℝ) :
    pseudoConj7 (mkReal x₁ xi₁ xi₂ xj₁) = mkReal x₁ xi₂ (-xi₁) (-xj₁) := by
  apply ext_realCoords; rw [realCoords_pseudoConj7, realCoords_mkReal, realCoords_mkReal]; rfl

/-- Geometric interpretation of `conj1`: reflection across `x_{j₁} = 0` followed by reflection
across `x_{i₂} = 0`. -/
theorem realCoords_conj1_eq_comp (s : Bicomplex) :
    realCoords (conj1 s) = reflI₂ (reflJ₁ (realCoords s)) := by
  rw [realCoords_conj1 s]
  conv_rhs => rw [realCoords_eq_vec s, reflJ₁_apply, reflI₂_apply]

/-- Geometric interpretation of `conj2`: reflection across `x_{j₁} = 0` followed by reflection
across `x_{i₁} = 0`. -/
theorem realCoords_conj2_eq_comp (s : Bicomplex) :
    realCoords (conj2 s) = reflI₁ (reflJ₁ (realCoords s)) := by
  rw [realCoords_conj2 s]
  conv_rhs => rw [realCoords_eq_vec s, reflJ₁_apply, reflI₁_apply]

/-- Geometric interpretation of `conj3`: reflection across `x_{i₂} = 0` followed by reflection
across `x_{i₁} = 0`. -/
theorem realCoords_conj3_eq_comp (s : Bicomplex) :
    realCoords (conj3 s) = reflI₁ (reflI₂ (realCoords s)) := by
  rw [realCoords_conj3 s]
  conv_rhs => rw [realCoords_eq_vec s, reflI₂_apply, reflI₁_apply]

/-- Geometric interpretation of `conj4`: single orthogonal reflection across the hyperplane
`x_{i₁} + x_{i₂} = 0`. -/
theorem realCoords_conj4_eq_refl (s : Bicomplex) :
    realCoords (conj4 s) = reflA₄ (realCoords s) := by
  rw [realCoords_conj4 s]
  conv_rhs => rw [realCoords_eq_vec s, reflA₄_apply]

/-- Geometric interpretation of `conj5`: single orthogonal reflection across the hyperplane
`x_{i₁} - x_{i₂} = 0`. -/
theorem realCoords_conj5_eq_refl (s : Bicomplex) :
    realCoords (conj5 s) = reflA₅ (realCoords s) := by
  rw [realCoords_conj5 s]
  conv_rhs => rw [realCoords_eq_vec s, reflA₅_apply]

/-- First geometric interpretation of `pseudoConj6`: reflection across `x_{i₁} - x_{i₂} = 0`,
then across `x_{j₁} = 0`, then across `x_{i₁} = 0`. -/
theorem realCoords_pseudoConj6_eq_comp₁ (s : Bicomplex) :
    realCoords (pseudoConj6 s) = reflI₁ (reflJ₁ (reflA₅ (realCoords s))) := by
  rw [realCoords_pseudoConj6 s]
  conv_rhs => rw [realCoords_eq_vec s, reflA₅_apply, reflJ₁_apply, reflI₁_apply]

/-- Second geometric interpretation of `pseudoConj6`: reflection across `x_{i₁} + x_{i₂} = 0`,
then across `x_{j₁} = 0`, then across `x_{i₂} = 0`. -/
theorem realCoords_pseudoConj6_eq_comp₂ (s : Bicomplex) :
    realCoords (pseudoConj6 s) = reflI₂ (reflJ₁ (reflA₄ (realCoords s))) := by
  rw [realCoords_pseudoConj6 s]
  conv_rhs => rw [realCoords_eq_vec s, reflA₄_apply, reflJ₁_apply, reflI₂_apply, neg_neg]

/-- First geometric interpretation of `pseudoConj7`: reflection across `x_{i₁} + x_{i₂} = 0`,
then across `x_{j₁} = 0`, then across `x_{i₁} = 0`. -/
theorem realCoords_pseudoConj7_eq_comp₁ (s : Bicomplex) :
    realCoords (pseudoConj7 s) = reflI₁ (reflJ₁ (reflA₄ (realCoords s))) := by
  rw [realCoords_pseudoConj7 s]
  conv_rhs => rw [realCoords_eq_vec s, reflA₄_apply, reflJ₁_apply, reflI₁_apply, neg_neg]

/-- Second geometric interpretation of `pseudoConj7`: reflection across `x_{i₁} - x_{i₂} = 0`,
then across `x_{j₁} = 0`, then across `x_{i₂} = 0`. -/
theorem realCoords_pseudoConj7_eq_comp₂ (s : Bicomplex) :
    realCoords (pseudoConj7 s) = reflI₂ (reflJ₁ (reflA₅ (realCoords s))) := by
  rw [realCoords_pseudoConj7 s]
  conv_rhs => rw [realCoords_eq_vec s, reflA₅_apply, reflJ₁_apply, reflI₂_apply]

/-- `conj4 s = s` if and only if `s` lies in the reflecting hyperplane `x_{i₁} + x_{i₂} = 0`. -/
theorem conj4_eq_self_iff (s : Bicomplex) :
    conj4 s = s ↔ realCoords s 1 + realCoords s 2 = 0 := by
  rw [← reflA₄_eq_self_iff (realCoords s), ← realCoords_conj4_eq_refl s]
  exact ⟨fun h ↦ congrArg realCoords h, ext_realCoords⟩

/-- `conj5 s = s` if and only if `s` lies in the reflecting hyperplane `x_{i₁} - x_{i₂} = 0`. -/
theorem conj5_eq_self_iff (s : Bicomplex) :
    conj5 s = s ↔ realCoords s 1 - realCoords s 2 = 0 := by
  rw [← reflA₅_eq_self_iff (realCoords s), ← realCoords_conj5_eq_refl s]
  exact ⟨fun h ↦ congrArg realCoords h, ext_realCoords⟩

/-- Every bijective `ℝ`-linear multiplicative self-map of `Bicomplex` preserves the Euclidean
norm of `realCoords`. -/
theorem norm_realCoords_map {f : Bicomplex → Bicomplex}
    (hf : IsRealLinearMul f) (hbij : Function.Bijective f) (s : Bicomplex) :
    ‖realCoords (f s)‖ = ‖realCoords s‖ := by
  rcases (bijective_realLinearMul_iff f).mp ⟨hbij, hf⟩ with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rw [realCoords_conj1_eq_comp, reflI₂.norm_map, reflJ₁.norm_map]
  · rw [realCoords_conj2_eq_comp, reflI₁.norm_map, reflJ₁.norm_map]
  · rw [realCoords_conj3_eq_comp, reflI₁.norm_map, reflI₂.norm_map]
  · rw [realCoords_conj4_eq_refl, reflA₄.norm_map]
  · rw [realCoords_conj5_eq_refl, reflA₅.norm_map]
  · rw [realCoords_pseudoConj6_eq_comp₁, reflI₁.norm_map, reflJ₁.norm_map, reflA₅.norm_map]
  · rw [realCoords_pseudoConj7_eq_comp₁, reflI₁.norm_map, reflJ₁.norm_map, reflA₄.norm_map]

/-- Orthogonal transformation on `EuclideanSpace ℝ (Fin 4)` induced by a bijective `ℝ`-linear
multiplicative self-map of `Bicomplex`. -/
noncomputable def orthogonalOfBijective {f : Bicomplex → Bicomplex}
    (hf : IsRealLinearMul f) (hbij : Function.Bijective f) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toLinearEquiv :=
    realVecEquiv.symm.trans ((hf.toAlgEquiv hbij).toLinearEquiv.trans realVecEquiv)
  norm_map' v := by
    change ‖realCoords (f (realVecEquiv.symm v))‖ = ‖v‖
    rw [norm_realCoords_map hf hbij (realVecEquiv.symm v)]
    simp [vec4_eq_self]

/-- Action of `orthogonalOfBijective hf hbij` on `realCoords s`. -/
@[simp] theorem orthogonalOfBijective_realCoords {f : Bicomplex → Bicomplex}
    (hf : IsRealLinearMul f) (hbij : Function.Bijective f) (s : Bicomplex) :
    orthogonalOfBijective hf hbij (realCoords s) = realCoords (f s) := by
  change realCoords (f (realVecEquiv.symm (realVecEquiv s))) = realCoords (f s)
  rw [LinearEquiv.symm_apply_apply]

/-- Every bijective `ℝ`-linear multiplicative self-map of `Bicomplex` preserves the Euclidean
inner product on `realCoords`. -/
theorem inner_realCoords_map {f : Bicomplex → Bicomplex}
    (hf : IsRealLinearMul f) (hbij : Function.Bijective f) (s t : Bicomplex) :
    inner ℝ (realCoords (f s)) (realCoords (f t)) = inner ℝ (realCoords s) (realCoords t) := by
  rw [← orthogonalOfBijective_realCoords hf hbij s, ← orthogonalOfBijective_realCoords hf hbij t]
  exact (orthogonalOfBijective hf hbij).inner_map_map (realCoords s) (realCoords t)

/-- Every bijective `ℝ`-linear multiplicative self-map of `Bicomplex` preserves the Euclidean
distance on `realCoords`. -/
theorem dist_realCoords_map {f : Bicomplex → Bicomplex}
    (hf : IsRealLinearMul f) (hbij : Function.Bijective f) (s t : Bicomplex) :
    dist (realCoords (f s)) (realCoords (f t)) = dist (realCoords s) (realCoords t) := by
  rw [← orthogonalOfBijective_realCoords hf hbij s, ← orthogonalOfBijective_realCoords hf hbij t]
  exact (orthogonalOfBijective hf hbij).dist_map (realCoords s) (realCoords t)

private lemma orthogonalOfBijective_eq_of_forall {f : Bicomplex → Bicomplex}
    (hf : IsRealLinearMul f) (hbij : Function.Bijective f)
    (T : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (h : ∀ s, realCoords (f s) = T (realCoords s)) :
    orthogonalOfBijective hf hbij = T := by
  refine LinearIsometryEquiv.ext fun v ↦ ?_
  obtain ⟨s, rfl⟩ := realVecEquiv.surjective v
  rw [realVecEquiv_apply, orthogonalOfBijective_realCoords, h s]

/-- `orthogonalOfBijective` for `conj0` is the identity isometry. -/
theorem orthogonalOfBijective_conj0 :
    orthogonalOfBijective conj0_isRealLinearMul conj0_bijective =
      LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4)) :=
  orthogonalOfBijective_eq_of_forall _ _ _ (fun _ ↦ rfl)

/-- `orthogonalOfBijective` for `conj1` is the composition `reflJ₁.trans reflI₂`. -/
theorem orthogonalOfBijective_conj1 :
    orthogonalOfBijective conj1_isRealLinearMul conj1_bijective = reflJ₁.trans reflI₂ :=
  orthogonalOfBijective_eq_of_forall _ _ _ realCoords_conj1_eq_comp

/-- `orthogonalOfBijective` for `conj2` is the composition `reflJ₁.trans reflI₁`. -/
theorem orthogonalOfBijective_conj2 :
    orthogonalOfBijective conj2_isRealLinearMul conj2_bijective = reflJ₁.trans reflI₁ :=
  orthogonalOfBijective_eq_of_forall _ _ _ realCoords_conj2_eq_comp

/-- `orthogonalOfBijective` for `conj3` is the composition `reflI₂.trans reflI₁`. -/
theorem orthogonalOfBijective_conj3 :
    orthogonalOfBijective conj3_isRealLinearMul conj3_bijective = reflI₂.trans reflI₁ :=
  orthogonalOfBijective_eq_of_forall _ _ _ realCoords_conj3_eq_comp

/-- `orthogonalOfBijective` for `conj4` is the hyperplane reflection `reflA₄`. -/
theorem orthogonalOfBijective_conj4 :
    orthogonalOfBijective conj4_isRealLinearMul conj4_bijective = reflA₄ :=
  orthogonalOfBijective_eq_of_forall _ _ _ realCoords_conj4_eq_refl

/-- `orthogonalOfBijective` for `conj5` is the hyperplane reflection `reflA₅`. -/
theorem orthogonalOfBijective_conj5 :
    orthogonalOfBijective conj5_isRealLinearMul conj5_bijective = reflA₅ :=
  orthogonalOfBijective_eq_of_forall _ _ _ realCoords_conj5_eq_refl

/-- First `orthogonalOfBijective` decomposition for `pseudoConj6`. -/
theorem orthogonalOfBijective_pseudoConj6_eq₁ :
    orthogonalOfBijective pseudoConj6_isRealLinearMul pseudoConj6_bijective =
      reflA₅.trans (reflJ₁.trans reflI₁) :=
  orthogonalOfBijective_eq_of_forall _ _ _ realCoords_pseudoConj6_eq_comp₁

/-- Second `orthogonalOfBijective` decomposition for `pseudoConj6`. -/
theorem orthogonalOfBijective_pseudoConj6_eq₂ :
    orthogonalOfBijective pseudoConj6_isRealLinearMul pseudoConj6_bijective =
      reflA₄.trans (reflJ₁.trans reflI₂) :=
  orthogonalOfBijective_eq_of_forall _ _ _ realCoords_pseudoConj6_eq_comp₂

/-- First `orthogonalOfBijective` decomposition for `pseudoConj7`. -/
theorem orthogonalOfBijective_pseudoConj7_eq₁ :
    orthogonalOfBijective pseudoConj7_isRealLinearMul pseudoConj7_bijective =
      reflA₄.trans (reflJ₁.trans reflI₁) :=
  orthogonalOfBijective_eq_of_forall _ _ _ realCoords_pseudoConj7_eq_comp₁

/-- Second `orthogonalOfBijective` decomposition for `pseudoConj7`. -/
theorem orthogonalOfBijective_pseudoConj7_eq₂ :
    orthogonalOfBijective pseudoConj7_isRealLinearMul pseudoConj7_bijective =
      reflA₅.trans (reflJ₁.trans reflI₂) :=
  orthogonalOfBijective_eq_of_forall _ _ _ realCoords_pseudoConj7_eq_comp₂

end GeometricInterpretations

end Papers.arxiv_2207_06636
