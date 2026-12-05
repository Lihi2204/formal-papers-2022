module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Tyrone Vincent, Eilyan
   Bitar, "An Efficient Method for Quantifying the Aggregate Flexibility of Plug-in Electric
   Vehicle Populations", arXiv:2207.07067 (v1), https://arxiv.org/abs/2207.07067. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Volume Ratio, Affine Image Scaling, and Determinant Linearization

Formalizes the $T$-dimensional Lebesgue volume ratio, a posteriori approximation bounds,
exact recovery characterization, determinant ratio formula, and first-order Fréchet
derivatives of `det`, `|det|`, and `(det ·)⁻¹` at the identity from Feras Al Taha, Tyrone
Vincent, and Eilyan Bitar, *"An Efficient Method for Quantifying the Aggregate Flexibility of
Plug-in Electric Vehicle Populations"* (`arXiv:2207.07067v1`,
`{model,Inner_Approximation,Outer_Approximation}.tex`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `setVolume`, `setVolume_image_affine`, `setVolume_image_homothety_of_nonneg`,
  `setVolume_image_inv`, `setVolume_affineMatrixPolyhedron`: real-valued Lebesgue volume and
  affine transformation scaling formulas.
- `volumeRatio`, `volumeRatio_mem_Icc`, `volumeRatio_le_inner_accuracy`,
  `eq_of_subset_of_setVolume_eq`, `volumeRatio_eq_one_iff`: volume ratio bounds and full-dimensional
  exact recovery equivalence.
- `volumeRatio_affine_eq_abs_det_div`, `volumeRatio_affine_eq_abs_det_div_of_nonempty_interior`,
  `volumeRatio_affineMatrixPolyhedron_eq_abs_det_div`: determinant ratio formula for affine images
  of a common base set.
- `hasFDerivAt_abs_det_one`, `hasFDerivAt_abs_det`, `fderiv_abs_det_apply`,
  `hasFDerivAt_det_inv_one`, `hasFDerivAt_abs_det_inv_one`, `abs_det_first_order_at_one`,
  `abs_det_inv_first_order_at_one`: Fréchet derivatives and first-order Taylor expansions at `1`.

## Source correspondence

- `model.tex`: `\label{eq:volume ratio}`,
  lines 108--123.
- `Inner_Approximation.tex`: `\label{eq:linearization of det}`,
  lines 76, 119--124.
- `Outer_Approximation.tex`: line 63 (`|\det(Z⁻¹)|` linearization).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_07067

open Filter MeasureTheory Set
open scoped ENNReal Matrix Pointwise Topology

/-! ### 1. Lebesgue volume and affine image scaling -/

section SetVolume

variable {n : Type*} [Fintype n]

/-- Real-valued Lebesgue volume $\mathrm{Vol}(S)$ of a set $S \subseteq \mathbb{R}^n$. -/
@[expose] noncomputable def setVolume (S : Set (n → ℝ)) : ℝ :=
  (volume : Measure (n → ℝ)).real S

/-- Definitional equality for `setVolume`. -/
theorem setVolume_def :
    (setVolume : Set (n → ℝ) → ℝ) = fun S ↦ (volume : Measure (n → ℝ)).real S :=
  rfl

/-- Unfolding lemma for `setVolume S`. -/
@[simp, grind =]
theorem setVolume_apply (S : Set (n → ℝ)) :
    setVolume S = (volume : Measure (n → ℝ)).real S :=
  rfl

/-- The empty set has zero volume. -/
theorem setVolume_empty : setVolume (∅ : Set (n → ℝ)) = 0 := by
  simp [setVolume_apply]

/-- Lebesgue volume is nonnegative. -/
theorem setVolume_nonneg (S : Set (n → ℝ)) : 0 ≤ setVolume S := by
  simp only [setVolume_apply, measureReal_def]
  exact ENNReal.toReal_nonneg

/-- Lebesgue volume is monotone on bounded sets. -/
theorem setVolume_mono {S T : Set (n → ℝ)} (hST : S ⊆ T) (hT : Bornology.IsBounded T) :
    setVolume S ≤ setVolume T := by
  simp only [setVolume_apply]
  exact measureReal_mono hST hT.measure_lt_top.ne

/-- Any bounded set in $\mathbb{R}^n$ with nonempty interior has strictly positive volume. -/
theorem setVolume_pos_of_isBounded_of_nonempty_interior {S : Set (n → ℝ)}
    (hS_bd : Bornology.IsBounded S) (hS_int : (interior S).Nonempty) :
    0 < setVolume S := by
  have hpos_int : (0 : ℝ≥0∞) < (volume : Measure (n → ℝ)) (interior S) :=
    isOpen_interior.measure_pos (volume : Measure (n → ℝ)) hS_int
  have hpos_S : (0 : ℝ≥0∞) < (volume : Measure (n → ℝ)) S :=
    lt_of_lt_of_le hpos_int (measure_mono interior_subset)
  rw [setVolume_apply, measureReal_def]
  exact ENNReal.toReal_pos hpos_S.ne' hS_bd.measure_lt_top.ne

/-- Linear image scaling: $\mathrm{Vol}(A S) = |\det A|\,\mathrm{Vol}(S)$. -/
theorem setVolume_image_linear [DecidableEq n] (A : Matrix n n ℝ) (S : Set (n → ℝ)) :
    setVolume (A.mulVecLin '' S) = |A.det| * setVolume S := by
  have hlin : LinearMap.det A.mulVecLin = A.det := by
    rw [← Matrix.toLin'_apply']
    exact LinearMap.det_toLin' A
  have hmeas :
      (volume : Measure (n → ℝ)) (A.mulVecLin '' S) =
        ENNReal.ofReal |A.det| * (volume : Measure (n → ℝ)) S := by
    rw [Measure.addHaar_image_linearMap (volume : Measure (n → ℝ)) A.mulVecLin S, hlin]
  rw [setVolume_apply, measureReal_def, hmeas, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), setVolume_apply, measureReal_def]

/-- Affine image scaling: $\mathrm{Vol}(\overline{p} + A S) = |\det A|\,\mathrm{Vol}(S)$. -/
theorem setVolume_image_affine [DecidableEq n] (p : n → ℝ) (A : Matrix n n ℝ)
    (S : Set (n → ℝ)) :
    setVolume ((fun x ↦ p + A *ᵥ x) '' S) = |A.det| * setVolume S := by
  have himg :
      (fun x ↦ p + A *ᵥ x) '' S = (fun y : n → ℝ ↦ -p + y) ⁻¹' (A.mulVecLin '' S) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by simp⟩
    · rintro ⟨x, hx, hxz⟩
      rw [Matrix.mulVecLin_apply] at hxz
      exact ⟨x, hx, by dsimp only; rw [hxz]; simp⟩
  have htr :
      (volume : Measure (n → ℝ)) ((fun x ↦ p + A *ᵥ x) '' S) =
        (volume : Measure (n → ℝ)) (A.mulVecLin '' S) := by
    rw [himg, measure_preimage_add]
  rw [setVolume_apply, measureReal_def, htr, ← measureReal_def, ← setVolume_apply]
  exact setVolume_image_linear A S

/-- Affine image scaling with matrix action first:
$\mathrm{Vol}(\{A x + \overline{p} \mid x \in S\}) = |\det A|\,\mathrm{Vol}(S)$. -/
theorem setVolume_image_mulVec_add [DecidableEq n] (A : Matrix n n ℝ) (p : n → ℝ)
    (S : Set (n → ℝ)) :
    setVolume ((fun x ↦ A *ᵥ x + p) '' S) = |A.det| * setVolume S := by
  have heq : (fun x ↦ A *ᵥ x + p) = (fun x ↦ p + A *ᵥ x) := funext fun x ↦ add_comm _ _
  rw [heq]
  exact setVolume_image_affine p A S

/-- Homothety volume scaling:
$\mathrm{Vol}(\overline{p} + \alpha S) = |\alpha|^n\,\mathrm{Vol}(S)$. -/
theorem setVolume_image_homothety (p : n → ℝ) (α : ℝ) (S : Set (n → ℝ)) :
    setVolume ((fun x ↦ p + α • x) '' S) = |α| ^ Fintype.card n * setVolume S := by
  classical
  have hmat :
      (fun x : n → ℝ ↦ p + α • x) =
        fun x ↦ p + (Matrix.diagonal (fun _ : n ↦ α)) *ᵥ x := by
    funext x
    simp
  rw [hmat, setVolume_image_affine p (Matrix.diagonal (fun _ ↦ α)) S, Matrix.det_diagonal,
    Finset.prod_const, Finset.card_univ, abs_pow]

/-- Nonnegative homothety scaling: for $\alpha \ge 0$,
$\mathrm{Vol}(\overline{p} + \alpha S) = \alpha^n\,\mathrm{Vol}(S)$. -/
theorem setVolume_image_homothety_of_nonneg (p : n → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (S : Set (n → ℝ)) :
    setVolume ((fun x ↦ p + α • x) '' S) = α ^ Fintype.card n * setVolume S := by
  rw [setVolume_image_homothety p α S, abs_of_nonneg hα]

/-- Inverse-matrix affine volume scaling: for invertible $Z$,
$\mathrm{Vol}(\overline{q} + Z^{-1} S) = |\det Z|^{-1}\,\mathrm{Vol}(S)$. -/
theorem setVolume_image_inv [DecidableEq n] (q : n → ℝ) {Z : Matrix n n ℝ}
    (hZ : Z.det ≠ 0) (S : Set (n → ℝ)) :
    setVolume ((fun x ↦ q + Z⁻¹ *ᵥ x) '' S) = |Z.det|⁻¹ * setVolume S := by
  rw [setVolume_image_affine q Z⁻¹ S]
  have hdet : Z⁻¹.det = Z.det⁻¹ :=
    eq_inv_of_mul_eq_one_left (Matrix.det_nonsing_inv_mul_det Z hZ.isUnit)
  rw [hdet, abs_inv]

/-- Volume scaling for `Matrix.affineMatrixPolyhedron`:
$\mathrm{Vol}(\{P s + p \mid G s \le g\}) = |\det P|\,\mathrm{Vol}(\{s \mid G s \le g\})$. -/
theorem setVolume_affineMatrixPolyhedron {l : Type*} [DecidableEq n] (G : Matrix l n ℝ)
    (g : l → ℝ) (P : Matrix n n ℝ) (p : n → ℝ) :
    setVolume (Matrix.affineMatrixPolyhedron G g P p) =
      |P.det| * setVolume (Matrix.matrixPolyhedron G g) := by
  rw [Matrix.affineMatrixPolyhedron_def]
  exact setVolume_image_mulVec_add P p (Matrix.matrixPolyhedron G g)

end SetVolume

/-! ### 2. Volume ratio, bounds, exact recovery, and determinant ratio -/

section VolumeRatio

variable {n : Type*} [Fintype n]

/-- The a posteriori volume ratio $\rho(\mathcal{P}, \mathcal{Q}) :=
\mathrm{Vol}(\mathcal{P}) / \mathrm{Vol}(\mathcal{Q})$. -/
noncomputable def volumeRatio (P Q : Set (n → ℝ)) : ℝ :=
  setVolume P / setVolume Q

/-- Definitional equality for `volumeRatio`. -/
theorem volumeRatio_def :
    (volumeRatio : Set (n → ℝ) → Set (n → ℝ) → ℝ) = fun P Q ↦ setVolume P / setVolume Q := by
  rfl

/-- Unfolding lemma for `volumeRatio P Q`. -/
@[simp, grind =]
theorem volumeRatio_apply (P Q : Set (n → ℝ)) :
    volumeRatio P Q = setVolume P / setVolume Q := by
  rfl

/-- The volume ratio is always nonnegative. -/
theorem volumeRatio_nonneg (P Q : Set (n → ℝ)) : 0 ≤ volumeRatio P Q :=
  div_nonneg (setVolume_nonneg P) (setVolume_nonneg Q)

/-- If $\mathcal{P} \subseteq \mathcal{Q}$ with $\mathcal{Q}$ bounded, then
$\rho(\mathcal{P}, \mathcal{Q}) \le 1$. -/
theorem volumeRatio_le_one {P Q : Set (n → ℝ)} (hPQ : P ⊆ Q)
    (hQ_bd : Bornology.IsBounded Q) : volumeRatio P Q ≤ 1 :=
  div_le_one_of_le₀ (setVolume_mono hPQ hQ_bd) (setVolume_nonneg Q)

/-- If $\mathcal{P} \subseteq \mathcal{Q}$ with $\mathcal{Q}$ bounded, then
$\rho(\mathcal{P}, \mathcal{Q}) \in [0, 1]$. -/
theorem volumeRatio_mem_Icc {P Q : Set (n → ℝ)} (hPQ : P ⊆ Q)
    (hQ_bd : Bornology.IsBounded Q) : volumeRatio P Q ∈ Icc 0 1 :=
  ⟨volumeRatio_nonneg P Q, volumeRatio_le_one hPQ hQ_bd⟩

/-- A posteriori inner-approximation accuracy lower bound:
whenever $\mathcal{P} \subseteq \mathcal{U} \subseteq \mathcal{Q}$ with $\mathcal{Q}$ bounded,
$\rho(\mathcal{P}, \mathcal{Q}) \le \mathrm{Vol}(\mathcal{P}) / \mathrm{Vol}(\mathcal{U})$. -/
theorem volumeRatio_le_inner_accuracy {P U Q : Set (n → ℝ)} (hPU : P ⊆ U) (hUQ : U ⊆ Q)
    (hQ_bd : Bornology.IsBounded Q) : volumeRatio P Q ≤ volumeRatio P U := by
  rw [volumeRatio_apply, volumeRatio_apply]
  rcases eq_or_lt_of_le (setVolume_nonneg U) with hU0 | hU_pos
  · have hU_vol0 : (volume : Measure (n → ℝ)) U = 0 := by
      have hU_lt : (volume : Measure (n → ℝ)) U < ∞ := (hQ_bd.subset hUQ).measure_lt_top
      have hU0' : (volume : Measure (n → ℝ)) U = 0 ∨
          (volume : Measure (n → ℝ)) U = ∞ := by
        rw [← ENNReal.toReal_eq_zero_iff]
        exact hU0.symm
      exact hU0'.resolve_right hU_lt.ne
    have hP_vol0 : setVolume P = 0 := by
      have hP0 : (volume : Measure (n → ℝ)) P = 0 := measure_mono_null hPU hU_vol0
      simp [setVolume_apply, measureReal_def, hP0]
    rw [hP_vol0, zero_div, zero_div]
  · exact div_le_div_of_nonneg_left (setVolume_nonneg P) hU_pos (setVolume_mono hUQ hQ_bd)

/-- A closed subset $P$ of a bounded convex set $Q$ with nonempty interior and equal Lebesgue
volume satisfies $P = Q$. -/
theorem eq_of_subset_of_setVolume_eq {P Q : Set (n → ℝ)} (hPQ : P ⊆ Q)
    (hP_closed : IsClosed P) (hQ_conv : Convex ℝ Q) (hQ_bd : Bornology.IsBounded Q)
    (hQ_int : (interior Q).Nonempty) (hvol : setVolume P = setVolume Q) : P = Q := by
  have hQ_lt : (volume : Measure (n → ℝ)) Q < ∞ := hQ_bd.measure_lt_top
  have hP_lt : (volume : Measure (n → ℝ)) P < ∞ := (hQ_bd.subset hPQ).measure_lt_top
  have hvol_meas : (volume : Measure (n → ℝ)) P = (volume : Measure (n → ℝ)) Q := by
    rw [setVolume_apply, setVolume_apply, measureReal_def, measureReal_def] at hvol
    exact (ENNReal.toReal_eq_toReal_iff' hP_lt.ne hQ_lt.ne).mp hvol
  have hsdiff_zero : (volume : Measure (n → ℝ)) (Q \ P) = 0 := by
    rw [measure_sdiff hPQ hP_closed.nullMeasurableSet hP_lt.ne, hvol_meas, tsub_self]
  have hint_sub : interior Q ⊆ P := by
    intro x hx
    by_contra hxP
    have hopen : IsOpen (interior Q ∩ Pᶜ) := isOpen_interior.inter hP_closed.isOpen_compl
    have hpos : (0 : ℝ≥0∞) < (volume : Measure (n → ℝ)) (interior Q ∩ Pᶜ) :=
      hopen.measure_pos (volume : Measure (n → ℝ)) ⟨x, hx, hxP⟩
    have hsub : interior Q ∩ Pᶜ ⊆ Q \ P := fun y hy ↦ ⟨interior_subset hy.1, hy.2⟩
    have hle : (volume : Measure (n → ℝ)) (interior Q ∩ Pᶜ) ≤ 0 :=
      ((volume : Measure (n → ℝ)).mono hsub).trans_eq hsdiff_zero
    exact (not_le_of_gt hpos) hle
  have hQ_sub_P : Q ⊆ P := by
    calc
      Q ⊆ closure Q := subset_closure
      _ = closure (interior Q) :=
        (hQ_conv.closure_interior_eq_closure_of_nonempty_interior hQ_int).symm
      _ ⊆ closure P := closure_mono hint_sub
      _ = P := hP_closed.closure_eq
  exact Subset.antisymm hPQ hQ_sub_P

/-- Exact recovery characterization: when $\mathcal{P} \subseteq \mathcal{U}
\subseteq \mathcal{Q}$ with $\mathcal{P}$ closed and $\mathcal{Q}$ bounded, convex, and
full-dimensional, $\rho(\mathcal{P}, \mathcal{Q}) = 1 \iff \mathcal{P} = \mathcal{U} \land
\mathcal{U} = \mathcal{Q}$. -/
theorem volumeRatio_eq_one_iff {P U Q : Set (n → ℝ)} (hPU : P ⊆ U) (hUQ : U ⊆ Q)
    (hP_closed : IsClosed P) (hQ_conv : Convex ℝ Q) (hQ_bd : Bornology.IsBounded Q)
    (hQ_int : (interior Q).Nonempty) :
    volumeRatio P Q = 1 ↔ P = U ∧ U = Q := by
  have hQ_pos : 0 < setVolume Q :=
    setVolume_pos_of_isBounded_of_nonempty_interior hQ_bd hQ_int
  constructor
  · intro hrho
    rw [volumeRatio_apply, div_eq_one_iff_eq hQ_pos.ne'] at hrho
    have hPQ_eq : P = Q :=
      eq_of_subset_of_setVolume_eq (hPU.trans hUQ) hP_closed hQ_conv hQ_bd hQ_int hrho
    exact ⟨Subset.antisymm hPU (hPQ_eq ▸ hUQ), Subset.antisymm hUQ (hPQ_eq ▸ hPU)⟩
  · rintro ⟨rfl, rfl⟩
    rw [volumeRatio_apply, div_self hQ_pos.ne']

/-- Determinant ratio formula: for any base set $\mathcal{U}_0$ with nonzero finite
Lebesgue volume, $\rho(\overline{p} + P\mathcal{U}_0, \overline{q} + Q\mathcal{U}_0) =
|\det P| / |\det Q|$. -/
theorem volumeRatio_affine_eq_abs_det_div [DecidableEq n] (p q : n → ℝ)
    (P Q : Matrix n n ℝ) {U₀ : Set (n → ℝ)} (hU₀ : setVolume U₀ ≠ 0) :
    volumeRatio ((fun x ↦ p + P *ᵥ x) '' U₀) ((fun x ↦ q + Q *ᵥ x) '' U₀) =
      |P.det| / |Q.det| := by
  rw [volumeRatio_apply, setVolume_image_affine p P U₀, setVolume_image_affine q Q U₀]
  exact mul_div_mul_right |P.det| |Q.det| hU₀

/-- Determinant ratio formula for a bounded base set with nonempty interior. -/
theorem volumeRatio_affine_eq_abs_det_div_of_nonempty_interior [DecidableEq n]
    (p q : n → ℝ) (P Q : Matrix n n ℝ) {U₀ : Set (n → ℝ)}
    (hU₀_bd : Bornology.IsBounded U₀) (hU₀_int : (interior U₀).Nonempty) :
    volumeRatio ((fun x ↦ p + P *ᵥ x) '' U₀) ((fun x ↦ q + Q *ᵥ x) '' U₀) =
      |P.det| / |Q.det| :=
  volumeRatio_affine_eq_abs_det_div p q P Q
    (setVolume_pos_of_isBounded_of_nonempty_interior hU₀_bd hU₀_int).ne'

/-- Determinant ratio formula for `Matrix.affineMatrixPolyhedron`. -/
theorem volumeRatio_affineMatrixPolyhedron_eq_abs_det_div {l : Type*} [DecidableEq n]
    (G : Matrix l n ℝ) (g : l → ℝ)
    (hbd : Bornology.IsBounded (Matrix.matrixPolyhedron G g))
    (hint : (interior (Matrix.matrixPolyhedron G g)).Nonempty)
    (P Q : Matrix n n ℝ) (p q : n → ℝ) :
    volumeRatio (Matrix.affineMatrixPolyhedron G g P p)
        (Matrix.affineMatrixPolyhedron G g Q q) =
      |P.det| / |Q.det| := by
  have hU₀ : setVolume (Matrix.matrixPolyhedron G g) ≠ 0 :=
    (setVolume_pos_of_isBounded_of_nonempty_interior hbd hint).ne'
  rw [volumeRatio_apply, setVolume_affineMatrixPolyhedron, setVolume_affineMatrixPolyhedron]
  exact mul_div_mul_right |P.det| |Q.det| hU₀

end VolumeRatio

/-! ### 3. Fréchet derivatives of `det`, `|det|`, and `(det ·)⁻¹` at the identity -/

section DetFDeriv

open scoped Matrix.Norms.Operator

/-- The Fréchet derivative of `P ↦ |det P|` at the identity matrix is the trace functional. -/
theorem hasFDerivAt_abs_det_one (n : Type*) [Fintype n] [DecidableEq n] :
    HasFDerivAt (fun P : Matrix n n ℝ ↦ |P.det|)
      ⟨Matrix.traceLinearMap n ℝ ℝ, continuous_id.matrix_trace⟩ 1 := by
  have hcont : ContinuousAt (Matrix.det : Matrix n n ℝ → ℝ) 1 :=
    (Matrix.differentiable_det 1).continuousAt
  have hev : (fun P : Matrix n n ℝ ↦ |P.det|) =ᶠ[𝓝 1] (Matrix.det : Matrix n n ℝ → ℝ) := by
    have hpos : ∀ᶠ P : Matrix n n ℝ in 𝓝 1, 0 < P.det :=
      hcont.eventually (lt_mem_nhds (by simp : (0 : ℝ) < (1 : Matrix n n ℝ).det))
    filter_upwards [hpos] with P hP
    exact abs_of_pos hP
  exact (Matrix.hasFDerivAt_det_one (n := n) (𝕜 := ℝ)).congr_of_eventuallyEq hev

/-- At any invertible matrix $P$, the Fréchet derivative of $X \mapsto |\det X|$ is
$H \mapsto |\det P|\,\mathrm{Tr}(P^{-1} H)$. -/
theorem hasFDerivAt_abs_det {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℝ}
    (hP : P.det ≠ 0) :
    HasFDerivAt (fun X : Matrix n n ℝ ↦ |X.det|)
      (|P.det| • (⟨Matrix.traceLinearMap n ℝ ℝ, continuous_id.matrix_trace⟩ :
        Matrix n n ℝ →L[ℝ] ℝ).comp (ContinuousLinearMap.mul ℝ (Matrix n n ℝ) P⁻¹)) P := by
  have hdet := Matrix.hasFDerivAt_det hP.isUnit
  have habs := (hasDerivAt_abs hP).hasFDerivAt.comp P hdet
  refine habs.congr_fderiv ?_
  ext H
  rcases hP.lt_or_gt with hlt | hgt
  · simp [sign_neg hlt, abs_of_neg hlt]
  · simp [sign_pos hgt, abs_of_pos hgt]

/-- The matrix-gradient identity $\nabla_P |\det P| = |\det P|\,(P^{-1})^\top$ evaluated
against a direction $H$. -/
theorem fderiv_abs_det_apply {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℝ}
    (hP : P.det ≠ 0) (H : Matrix n n ℝ) :
    fderiv ℝ (fun X : Matrix n n ℝ ↦ |X.det|) P H =
      ∑ i, ∑ j, (|P.det| * P⁻¹ j i) * H i j := by
  have hf := congrArg (fun L : Matrix n n ℝ →L[ℝ] ℝ ↦ L H) (hasFDerivAt_abs_det hP).fderiv
  have hval :
      (|P.det| • (⟨Matrix.traceLinearMap n ℝ ℝ, continuous_id.matrix_trace⟩ :
        Matrix n n ℝ →L[ℝ] ℝ).comp (ContinuousLinearMap.mul ℝ (Matrix n n ℝ) P⁻¹)) H =
        |P.det| * (P⁻¹ * H).trace := rfl
  refine (hf.trans hval).trans ?_
  calc
    |P.det| * (P⁻¹ * H).trace
        = ∑ i, ∑ j, (|P.det| * P⁻¹ i j) * H j i := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    _ = ∑ i, ∑ j, (|P.det| * P⁻¹ j i) * H i j := Finset.sum_comm

/-- The Fréchet derivative of `Z ↦ (det Z)⁻¹` at the identity matrix is `-trace`. -/
theorem hasFDerivAt_det_inv_one (n : Type*) [Fintype n] [DecidableEq n] :
    HasFDerivAt (fun Z : Matrix n n ℝ ↦ (Z.det)⁻¹)
      (-(⟨Matrix.traceLinearMap n ℝ ℝ, continuous_id.matrix_trace⟩ :
        Matrix n n ℝ →L[ℝ] ℝ)) 1 := by
  have hinv :
      HasFDerivAt (fun y : ℝ ↦ y⁻¹) (ContinuousLinearMap.toSpanSingleton ℝ (-(1 ^ 2)⁻¹))
        ((1 : Matrix n n ℝ).det) := by
    rw [Matrix.det_one]
    exact hasFDerivAt_inv one_ne_zero
  refine (hinv.comp 1 (Matrix.hasFDerivAt_det_one (n := n) (𝕜 := ℝ))).congr_fderiv ?_
  ext H
  change H.trace * (-(1 ^ 2 : ℝ)⁻¹) = -H.trace
  ring

/-- The Fréchet derivative of `Z ↦ |det(Z⁻¹)|` at the identity matrix is `-trace`. -/
theorem hasFDerivAt_abs_det_inv_one (n : Type*) [Fintype n] [DecidableEq n] :
    HasFDerivAt (fun Z : Matrix n n ℝ ↦ |(Z⁻¹).det|)
      (-(⟨Matrix.traceLinearMap n ℝ ℝ, continuous_id.matrix_trace⟩ :
        Matrix n n ℝ →L[ℝ] ℝ)) 1 := by
  have hcont : ContinuousAt (Matrix.det : Matrix n n ℝ → ℝ) 1 :=
    (Matrix.differentiable_det 1).continuousAt
  have hev : (fun Z : Matrix n n ℝ ↦ |(Z⁻¹).det|) =ᶠ[𝓝 1] fun Z ↦ (Z.det)⁻¹ := by
    have hpos : ∀ᶠ Z : Matrix n n ℝ in 𝓝 1, 0 < Z.det :=
      hcont.eventually (lt_mem_nhds (by simp : (0 : ℝ) < (1 : Matrix n n ℝ).det))
    filter_upwards [hpos] with Z hZ
    have hdet : Z⁻¹.det = Z.det⁻¹ :=
      eq_inv_of_mul_eq_one_left (Matrix.det_nonsing_inv_mul_det Z hZ.ne'.isUnit)
    rw [hdet, abs_of_pos (inv_pos.mpr hZ)]
  exact (hasFDerivAt_det_inv_one n).congr_of_eventuallyEq hev

/-- First-order Taylor expansion of `|det P|` about the identity matrix:
$|\det P| = \mathrm{Tr}(P) + (1 - |n|) + o(\|P - I\|)$ as $P \to I$. -/
theorem abs_det_first_order_at_one (n : Type*) [Fintype n] [DecidableEq n] :
    (fun P : Matrix n n ℝ ↦ |P.det| - (P.trace + (1 - (Fintype.card n : ℝ)))) =o[𝓝 1]
      fun P ↦ P - 1 := by
  have ho := (hasFDerivAt_abs_det_one n).isLittleO
  refine ho.congr (fun P ↦ ?_) (fun _ ↦ rfl)
  change |P.det| - |Matrix.det (1 : Matrix n n ℝ)| - (P - 1).trace =
    |P.det| - (P.trace + (1 - (Fintype.card n : ℝ)))
  rw [Matrix.det_one, abs_one, Matrix.trace_sub, Matrix.trace_one]
  ring

/-- First-order Taylor expansion of `|det(Z⁻¹)|` about the identity matrix:
$|\det(Z^{-1})| = -\mathrm{Tr}(Z) + (1 + |n|) + o(\|Z - I\|)$ as $Z \to I$. -/
theorem abs_det_inv_first_order_at_one (n : Type*) [Fintype n] [DecidableEq n] :
    (fun Z : Matrix n n ℝ ↦ |(Z⁻¹).det| - (-Z.trace + (1 + (Fintype.card n : ℝ)))) =o[𝓝 1]
      fun Z ↦ Z - 1 := by
  have ho := (hasFDerivAt_abs_det_inv_one n).isLittleO
  refine ho.congr (fun Z ↦ ?_) (fun _ ↦ rfl)
  change |(Z⁻¹).det| - |((1 : Matrix n n ℝ)⁻¹).det| - -(Z - 1).trace =
    |(Z⁻¹).det| - (-Z.trace + (1 + (Fintype.card n : ℝ)))
  rw [inv_one, Matrix.det_one, abs_one, Matrix.trace_sub, Matrix.trace_one]
  ring

end DetFDeriv

end Papers.arxiv_2207_07067
