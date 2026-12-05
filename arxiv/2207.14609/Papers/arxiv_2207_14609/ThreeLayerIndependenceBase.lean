module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, Yurii
   Kolomoitsev, "Spline Representation and Redundancies of One-Dimensional ReLU Neural Network
   Models", arXiv:2207.14609, https://arxiv.org/abs/2207.14609. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14609.DeepRepresentation
public import Papers.arxiv_2207_14609.ParameterIndependence
public import Papers.arxiv_2207_14609.ThreeLayerKnots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Normalized Three-Hidden-Layer Coordinates and Width-One Independence

Defines the normalized coordinate indexing `ThreeHiddenRealCoord` for `\label{twol3}`
($n_1 + (n_1 + 1) n_2 + (n_2 + 1) n_3 + n_3 + 2$ real parameters), proves Part 1 of **Theorem 4.6**
(`threeHiddenSpace_eq_coordSpace`), provides the local slope-jump and cell-zero helper theorems,
and proves the width $n_2 = 1$ case (`exists_threeHidden_notMem_width_one`) for all $n_1 \ge 0$ and
$n_3 \ge 1$.

## Main declarations

* `ThreeHiddenRealCoord`, `card_threeHiddenRealCoord`, `threeHiddenCoordEval`,
  `threeHiddenRestrictedSpace`, `threeHiddenZeroRestrictedSpace`
* `threeHiddenSpace_eq_coordSpace`, `exists_threeHidden_notMem_width_one`

* **Source correspondence & errata**: `Relu_spline.tex`, lines 1354–1366. Errata: None.
-/

public section

namespace Papers.arxiv_2207_14609

open FreeKnotSpline Matrix
open scoped Topology

/-! ### Real Parameter Coordinate Indexing and Restricted Submodels -/

/-- Finite coordinate index type for the $n_1 + (n_1 + 1) n_2 + (n_2 + 1) n_3 + n_3 + 2$ real
parameters $(c^{(4)}, b^{(4)}, \mathbf{b}^{(1)}, \mathbf{A}^{(2)}, \mathbf{b}^{(2)},
\mathbf{A}^{(3)}, \mathbf{A}^{(4)}, \mathbf{b}^{(3)})$ of `\label{twol3}`. -/
abbrev ThreeHiddenRealCoord (n₁ n₂ n₃ : ℕ) : Type :=
  Bool ⊕ Fin n₁ ⊕ (Fin n₂ × Fin n₁) ⊕ Fin n₂ ⊕ (Fin n₃ × Fin n₂) ⊕ Fin n₃ ⊕ Fin n₃

/-- Exact real parameter count $n_1 + (n_1 + 1) n_2 + (n_2 + 1) n_3 + n_3 + 2$ of `\label{twol3}`
in Theorem 4.6. -/
theorem card_threeHiddenRealCoord (n₁ n₂ n₃ : ℕ) :
    Fintype.card (ThreeHiddenRealCoord n₁ n₂ n₃) =
      n₁ + (n₁ + 1) * n₂ + (n₂ + 1) * n₃ + n₃ + 2 := by
  simp only [ThreeHiddenRealCoord, Fintype.card_sum, Fintype.card_bool, Fintype.card_prod,
    Fintype.card_fin]; ring

/-- Evaluation of the normalized three-hidden-layer ReLU form `\label{twol3}` at real parameter
vector `θ : ThreeHiddenRealCoord n₁ n₂ n₃ → ℝ` and sign vectors `c₂`, `c₃`. -/
noncomputable def threeHiddenCoordEval {n₁ n₂ n₃ : ℕ} (θ : ThreeHiddenRealCoord n₁ n₂ n₃ → ℝ)
    (c₂ : Fin n₂ → ℝ) (c₃ : Fin n₃ → ℝ) (t : ℝ) : ℝ :=
  threeHiddenNormEval (θ (.inl false)) (θ (.inl true)) (fun k ↦ θ (.inr (.inl k)))
    (Matrix.of fun j k ↦ θ (.inr (.inr (.inl (j, k))))) c₂
    (fun j ↦ θ (.inr (.inr (.inr (.inl j)))))
    (Matrix.of fun r j ↦ θ (.inr (.inr (.inr (.inr (.inl (r, j)))))))
    (fun r ↦ θ (.inr (.inr (.inr (.inr (.inr (.inl r))))))) c₃
    (fun r ↦ θ (.inr (.inr (.inr (.inr (.inr (.inr r))))))) t

theorem threeHiddenCoordEval_def {n₁ n₂ n₃ : ℕ} (θ : ThreeHiddenRealCoord n₁ n₂ n₃ → ℝ)
    (c₂ : Fin n₂ → ℝ) (c₃ : Fin n₃ → ℝ) :
    threeHiddenCoordEval θ c₂ c₃ = threeHiddenNormEval (θ (.inl false)) (θ (.inl true))
      (fun k ↦ θ (.inr (.inl k))) (Matrix.of fun j k ↦ θ (.inr (.inr (.inl (j, k))))) c₂
      (fun j ↦ θ (.inr (.inr (.inr (.inl j)))))
      (Matrix.of fun r j ↦ θ (.inr (.inr (.inr (.inr (.inl (r, j)))))))
      (fun r ↦ θ (.inr (.inr (.inr (.inr (.inr (.inl r))))))) c₃
      (fun r ↦ θ (.inr (.inr (.inr (.inr (.inr (.inr r))))))) := by ext t; rfl

@[simp] theorem threeHiddenCoordEval_apply {n₁ n₂ n₃ : ℕ}
    (θ : ThreeHiddenRealCoord n₁ n₂ n₃ → ℝ) (c₂ : Fin n₂ → ℝ) (c₃ : Fin n₃ → ℝ) (t : ℝ) :
    threeHiddenCoordEval θ c₂ c₃ t = θ (.inl false) * t + θ (.inl true) +
      ∑ r : Fin n₃, θ (.inr (.inr (.inr (.inr (.inr (.inl r)))))) * relu (
        (∑ j : Fin n₂, θ (.inr (.inr (.inr (.inr (.inl (r, j)))))) *
          relu ((∑ k : Fin n₁, θ (.inr (.inr (.inl (j, k)))) * relu (t + θ (.inr (.inl k)))) +
            c₂ j * t + θ (.inr (.inr (.inr (.inl j)))))) +
          c₃ r * t + θ (.inr (.inr (.inr (.inr (.inr (.inr r))))))) := by
  simp [threeHiddenCoordEval, threeHiddenNormEval_apply]

/-- Restricted three-hidden-layer submodel $\tilde{\mathcal{Y}}_{n_1,n_2,n_3}$ obtained from
`\label{twol3}` by fixing all real coordinates in `S` to `θ₀`. -/
def threeHiddenRestrictedSpace (n₁ n₂ n₃ : ℕ) (S : Set (ThreeHiddenRealCoord n₁ n₂ n₃))
    (θ₀ : ThreeHiddenRealCoord n₁ n₂ n₃ → ℝ) : Set (ℝ → ℝ) :=
  {f | ∃ (θ : ThreeHiddenRealCoord n₁ n₂ n₃ → ℝ) (c₂ : Fin n₂ → ℝ) (c₃ : Fin n₃ → ℝ),
    IsSignVector c₂ ∧ IsSignVector c₃ ∧ (∀ i ∈ S, θ i = θ₀ i) ∧ f = threeHiddenCoordEval θ c₂ c₃}

theorem threeHiddenRestrictedSpace_def (n₁ n₂ n₃ : ℕ)
    (S : Set (ThreeHiddenRealCoord n₁ n₂ n₃)) (θ₀ : ThreeHiddenRealCoord n₁ n₂ n₃ → ℝ) :
    threeHiddenRestrictedSpace n₁ n₂ n₃ S θ₀ =
      {f | ∃ (θ : ThreeHiddenRealCoord n₁ n₂ n₃ → ℝ) (c₂ : Fin n₂ → ℝ) (c₃ : Fin n₃ → ℝ),
        IsSignVector c₂ ∧ IsSignVector c₃ ∧ (∀ i ∈ S, θ i = θ₀ i) ∧
          f = threeHiddenCoordEval θ c₂ c₃} := by rfl

@[simp] theorem mem_threeHiddenRestrictedSpace_iff {n₁ n₂ n₃ : ℕ}
    {S : Set (ThreeHiddenRealCoord n₁ n₂ n₃)} {θ₀ : ThreeHiddenRealCoord n₁ n₂ n₃ → ℝ}
    {f : ℝ → ℝ} : f ∈ threeHiddenRestrictedSpace n₁ n₂ n₃ S θ₀ ↔
      ∃ (θ : ThreeHiddenRealCoord n₁ n₂ n₃ → ℝ) (c₂ : Fin n₂ → ℝ) (c₃ : Fin n₃ → ℝ),
        IsSignVector c₂ ∧ IsSignVector c₃ ∧ (∀ i ∈ S, θ i = θ₀ i) ∧
          f = threeHiddenCoordEval θ c₂ c₃ := by rw [threeHiddenRestrictedSpace, Set.mem_ofPred_eq]

theorem threeHiddenRestrictedSpace_subset (n₁ n₂ n₃ : ℕ)
    (S : Set (ThreeHiddenRealCoord n₁ n₂ n₃)) (θ₀ : ThreeHiddenRealCoord n₁ n₂ n₃ → ℝ) :
    threeHiddenRestrictedSpace n₁ n₂ n₃ S θ₀ ⊆ threeHiddenSpace n₁ n₂ n₃ := by
  rintro _ hf; obtain ⟨θ, c₂, c₃, _, _, _, rfl⟩ := mem_threeHiddenRestrictedSpace_iff.mp hf
  rw [threeHiddenCoordEval_def, threeHiddenNormEval_def]
  exact mem_threeHiddenSpace_iff.mpr ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩

/-- Zero-restricted submodel $\tilde{\mathcal{Y}}_{n_1,n_2,n_3}$ in Theorem 4.6 (`\label{theored2}`,
`Relu_spline.tex`, lines 1364–1365), where the real coordinates in `S` are fixed to zero. -/
def threeHiddenZeroRestrictedSpace (n₁ n₂ n₃ : ℕ)
    (S : Set (ThreeHiddenRealCoord n₁ n₂ n₃)) : Set (ℝ → ℝ) :=
  threeHiddenRestrictedSpace n₁ n₂ n₃ S 0

theorem threeHiddenZeroRestrictedSpace_def (n₁ n₂ n₃ : ℕ)
    (S : Set (ThreeHiddenRealCoord n₁ n₂ n₃)) : threeHiddenZeroRestrictedSpace n₁ n₂ n₃ S =
      threeHiddenRestrictedSpace n₁ n₂ n₃ S 0 := by rfl

@[simp] theorem mem_threeHiddenZeroRestrictedSpace_iff {n₁ n₂ n₃ : ℕ}
    {S : Set (ThreeHiddenRealCoord n₁ n₂ n₃)} {f : ℝ → ℝ} :
    f ∈ threeHiddenZeroRestrictedSpace n₁ n₂ n₃ S ↔ ∃ (θ : ThreeHiddenRealCoord n₁ n₂ n₃ → ℝ)
      (c₂ : Fin n₂ → ℝ) (c₃ : Fin n₃ → ℝ), IsSignVector c₂ ∧ IsSignVector c₃ ∧
        (∀ i ∈ S, θ i = 0) ∧ f = threeHiddenCoordEval θ c₂ c₃ := by
  rw [threeHiddenZeroRestrictedSpace_def, mem_threeHiddenRestrictedSpace_iff]; rfl

/-- **Theorem 4.6, Part 1**: Every function
$f_4 \in \mathcal{Y}_{n_1,n_2,n_3}$ admits the normalized representation `\label{twol3}` with
$n_1 + (n_1 + 1) n_2 + (n_2 + 1) n_3 + n_3 + 2$ real coordinates (`ThreeHiddenRealCoord n₁ n₂ n₃`)
and two sign vectors $\mathbf{c}^{(2)} \in \{-1, 0, 1\}^{n_2}$ and
$\mathbf{c}^{(3)} \in \{-1, 0, 1\}^{n_3}$. -/
theorem threeHiddenSpace_eq_coordSpace (n₁ n₂ n₃ : ℕ) :
    threeHiddenSpace n₁ n₂ n₃ = threeHiddenRestrictedSpace n₁ n₂ n₃ ∅ 0 := by
  refine Set.Subset.antisymm (fun f hf ↦ ?_) (threeHiddenRestrictedSpace_subset n₁ n₂ n₃ ∅ 0)
  rw [threeHiddenSpace_eq_signNormalizedSpace] at hf
  rcases hf with ⟨c₄, b₄, b₁, A₂, c₂, b₂, A₃, A₄, c₃, b₃, hc₂, hc₃, rfl⟩
  let θ : ThreeHiddenRealCoord n₁ n₂ n₃ → ℝ := fun
    | .inl false => c₄ | .inl true => b₄ | .inr (.inl k) => b₁ k
    | .inr (.inr (.inl p)) => A₂ p.1 p.2 | .inr (.inr (.inr (.inl j))) => b₂ j
    | .inr (.inr (.inr (.inr (.inl q)))) => A₃ q.1 q.2
    | .inr (.inr (.inr (.inr (.inr (.inl r))))) => A₄ r
    | .inr (.inr (.inr (.inr (.inr (.inr r))))) => b₃ r
  refine mem_threeHiddenRestrictedSpace_iff.mpr
    ⟨θ, c₂, c₃, hc₂, hc₃, fun _ h ↦ False.elim h, ?_⟩
  ext t; simp [threeHiddenCoordEval_apply, threeHiddenNormEval_apply, θ]

/-! ### Shared Field-Rationality, Slope-Jump, and Cell-Zero Theorems -/

/-- Any `threeHiddenCoordEval θ c₂ c₃` with sign vectors `c₂`, `c₃` lies in `IsFieldSpline` over
`ℚ(range θ)`. -/
theorem isFieldSpline_threeHiddenCoordEval {n₁ n₂ n₃ : ℕ}
    (θ : ThreeHiddenRealCoord n₁ n₂ n₃ → ℝ) {c₂ : Fin n₂ → ℝ} {c₃ : Fin n₃ → ℝ}
    (hc₂ : IsSignVector c₂) (hc₃ : IsSignVector c₃) :
    IsFieldSpline (IntermediateField.adjoin ℚ (Set.range θ)) (threeHiddenCoordEval θ c₂ c₃) := by
  let F := IntermediateField.adjoin ℚ (Set.range θ)
  have hθ (i : ThreeHiddenRealCoord n₁ n₂ n₃) : θ i ∈ F :=
    IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
  have hhl (r : Fin n₃) : IsFieldSpline F (fun t ↦ relu (twoHiddenEval (c₃ r)
      (θ (.inr (.inr (.inr (.inr (.inr (.inr r))))))) (fun _ ↦ 1) (fun k ↦ θ (.inr (.inl k)))
      (Matrix.of fun j k ↦ θ (.inr (.inr (.inl (j, k)))))
      (fun j ↦ θ (.inr (.inr (.inr (.inr (.inl (r, j))))))) c₂
      (fun j ↦ θ (.inr (.inr (.inr (.inl j))))) t)) :=
    (isFieldSpline_twoHidden F (signVector_mem_field F hc₃ r) (hθ _) (fun _ ↦ hθ _)
      (fun _ _ ↦ hθ _) (fun _ ↦ hθ _) hc₂ (fun _ ↦ hθ _)).relu_comp
  have heq : threeHiddenCoordEval θ c₂ c₃ = fun t ↦ θ (.inl false) * t + θ (.inl true) +
      ∑ r : Fin n₃, θ (.inr (.inr (.inr (.inr (.inr (.inl r)))))) * relu (twoHiddenEval (c₃ r)
        (θ (.inr (.inr (.inr (.inr (.inr (.inr r))))))) (fun _ ↦ 1) (fun k ↦ θ (.inr (.inl k)))
        (Matrix.of fun j k ↦ θ (.inr (.inr (.inl (j, k)))))
        (fun j ↦ θ (.inr (.inr (.inr (.inr (.inl (r, j))))))) c₂
        (fun j ↦ θ (.inr (.inr (.inr (.inl j))))) t) := by
    ext t; rw [threeHiddenCoordEval_apply]; congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 2; rw [twoHiddenEval_apply]; simp [one_mul]; ring
  rw [heq]; exact IsFieldSpline.affine_sum (hθ _) (hθ _) (fun _ ↦ hθ _) hhl

/-- Local agreement in a neighborhood preserves `slopeJump`. -/
theorem slopeJump_eq_of_eventuallyEq {f g : ℝ → ℝ} {z : ℝ} (hev : f =ᶠ[𝓝 z] g) :
    slopeJump f z = slopeJump g z := by
  rw [slopeJump_def, rightSlope_def, leftSlope_def, hev.derivWithin_eq_of_nhds,
    hev.derivWithin_eq_of_nhds, ← leftSlope_def, ← rightSlope_def, ← slopeJump_def]

/-- Slope jump of an affine combination of `IsFieldSpline F` functions equals the linear combination
of their slope jumps. -/
theorem slopeJump_affine_sum {ι : Type*} [Fintype ι] {F : IntermediateField ℚ ℝ}
    (c b : ℝ) (A : ι → ℝ) {g : ι → ℝ → ℝ} (hg : ∀ j, IsFieldSpline F (g j)) (z : ℝ) :
    slopeJump (fun t ↦ c * t + b + ∑ j : ι, A j * g j t) z =
      ∑ j : ι, A j * slopeJump (g j) z := by
  simp only [isFieldSpline_def] at hg
  choose _ q₁ q₀ y w _ _ _ _ _ hgeq using hg
  have hd_aff : HasDerivAt (fun t : ℝ ↦ c * t + b) c z := by
    simpa [mul_one] using ((hasDerivAt_id z).const_mul c).add_const b
  have hR := hd_aff.hasDerivWithinAt.fun_add (HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦
    (by rw [hgeq j, rightSlope_cplSplineEval]; exact hasDerivWithinAt_Ioi_cplSplineEval _ _ _ _ z :
      HasDerivWithinAt (g j) (rightSlope (g j) z) (Set.Ioi z) z).const_mul (A j))
  have hL := hd_aff.hasDerivWithinAt.fun_add (HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦
    (by rw [hgeq j, leftSlope_cplSplineEval]; exact hasDerivWithinAt_Iio_cplSplineEval _ _ _ _ z :
      HasDerivWithinAt (g j) (leftSlope (g j) z) (Set.Iio z) z).const_mul (A j))
  rw [slopeJump_def, rightSlope_def, leftSlope_def, hR.derivWithin (uniqueDiffWithinAt_Ioi z),
    hL.derivWithin (uniqueDiffWithinAt_Iio z)]
  simp only [slopeJump_def, mul_sub, Finset.sum_sub_distrib, add_sub_add_left_eq_sub]

/-- Field membership of `prescribedCellSlope`. -/
theorem prescribedCellSlope_mem_field {n : ℕ} (F : IntermediateField ℚ ℝ)
    {c : ℝ} (hc : c ∈ F) {y : Fin n → ℝ} (hy : ∀ k, y k ∈ F) {z : Fin (n + 1) → ℝ}
    (hz : ∀ ν, z ν ∈ F) (ν : Fin (n + 1)) : prescribedCellSlope c y z ν ∈ F :=
  prescribedCellSlope_def c y z ν ▸
    mul_mem hc (prod_mem fun k _ ↦ div_mem (sub_mem (hy k) (hz k.castSucc))
      (sub_mem (hy k) (hz k.succ)))

private lemma prescribedCellSlope_zero' {n : ℕ} (c : ℝ) (y : Fin n → ℝ) (z : Fin (n + 1) → ℝ) :
    prescribedCellSlope c y z 0 = c := by simp [prescribedCellSlope_def]

private lemma prescribedCellSlope_succ' {n : ℕ} (c : ℝ) (y : Fin n → ℝ) (z : Fin (n + 1) → ℝ)
    (k : Fin n) :
    prescribedCellSlope c y z k.succ =
      prescribedCellSlope c y z k.castSucc * ((y k - z k.castSucc) / (y k - z k.succ)) := by
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.val < k.succ.val) =
      insert k (Finset.univ.filter (fun i : Fin n ↦ i.val < k.castSucc.val)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
  rw [prescribedCellSlope_def, prescribedCellSlope_def, hfilt, Finset.prod_insert (by simp)]; ring

/-- Nonvanishing of `prescribedCellSlope` whenever `c ≠ 0` and each knot lies in its cell. -/
theorem prescribedCellSlope_ne_zero' {n : ℕ} {c : ℝ} (hc : c ≠ 0) {y : Fin n → ℝ}
    {z : Fin (n + 1) → ℝ} (hz : ∀ ν, z ν ∈ knotCell y ν) (ν : Fin (n + 1)) :
    prescribedCellSlope c y z ν ≠ 0 := by
  refine Fin.induction (by simpa [prescribedCellSlope_zero'] using hc) (fun k ih ↦ ?_) ν
  rw [prescribedCellSlope_succ']
  exact mul_ne_zero ih (div_ne_zero
    (sub_pos.mpr ((mem_knotCell_iff.mp (hz k.castSucc)).2 k le_rfl)).ne'
    (sub_neg.mpr ((mem_knotCell_iff.mp (hz k.succ)).1 k (Nat.lt_succ_self k.val))).ne)

/-- Cell slope and intercept identities for prescribed-zero weights `w k = μ_{k+1} - μ_k`. -/
theorem splineSlope_and_intercept_prescribed {n : ℕ} (c : ℝ) {y : Fin n → ℝ}
    {z : Fin (n + 1) → ℝ} (hz : ∀ ν, z ν ∈ knotCell y ν)
    (w : Fin n → ℝ) (hw : ∀ k, w k = prescribedCellSlope c y z k.succ -
      prescribedCellSlope c y z k.castSucc) (ν : Fin (n + 1)) :
    splineSlope c w ν = prescribedCellSlope c y z ν ∧
      splineIntercept (-z 0 * c) y w ν = -prescribedCellSlope c y z ν * z ν := by
  have hsl : ∀ ν', splineSlope c w ν' = prescribedCellSlope c y z ν' :=
    Fin.induction (by simp [prescribedCellSlope_zero']) fun k ih ↦ by
      rw [splineSlope_succ, ih, hw]; ring
  refine ⟨hsl ν, Fin.induction (by simp [prescribedCellSlope_zero']; ring) (fun k ih ↦ ?_) ν⟩
  rw [splineIntercept_succ, ih, hw]
  have hden : y k - z k.succ ≠ 0 :=
    (sub_neg.mpr ((mem_knotCell_iff.mp (hz k.succ)).1 k (Nat.lt_succ_self k.val))).ne
  linarith [show prescribedCellSlope c y z k.succ * (y k - z k.succ) =
    prescribedCellSlope c y z k.castSucc * (y k - z k.castSucc) by
      rw [prescribedCellSlope_succ', mul_assoc, div_mul_cancel₀ _ hden]]

/-- Sign-switched ReLU identity `relu (s * u) = (if s = -1 then -u else 0) + relu u` for
`s ∈ {-1, 1}`. -/
theorem relu_pm_one_mul (s u : ℝ) (hs : s = -1 ∨ s = 1) :
    relu (s * u) = (if s = -1 then -u else 0) + relu u := by
  rcases hs with rfl | rfl
  · simp only [↓reduceIte, neg_one_mul]
    rcases le_total 0 u with hu | hu <;>
      [rw [relu_of_nonpos (by linarith), relu_of_nonneg hu];
       rw [relu_of_nonneg (by linarith), relu_of_nonpos hu]] <;> ring
  · simp [show (1 : ℝ) ≠ -1 by norm_num]

/-! ### Case 1: Width $n_2 = 1$, $n_3 \ge 1$, Arbitrary $n_1 \ge 0$ -/

/-- Width $n_2 = 1$ case of Theorem 4.6: for all $n_1 \ge 0$ and $m \ge 0$
($n_3 = m + 1$), fixing any nonempty subset `S` of real coordinates separates
`threeHiddenRestrictedSpace` from `threeHiddenSpace`. -/
theorem exists_threeHidden_notMem_width_one {n₁ m : ℕ}
    {S : Set (ThreeHiddenRealCoord n₁ 1 (m + 1))} (hS : S.Nonempty)
    (θ₀ : ThreeHiddenRealCoord n₁ 1 (m + 1) → ℝ) :
    ∃ f₄ ∈ threeHiddenSpace n₁ 1 (m + 1),
      f₄ ∉ threeHiddenRestrictedSpace n₁ 1 (m + 1) S θ₀ := by
  classical
  rcases hS with ⟨i₀, hi₀⟩
  let C : ℝ := 2 * ((m + 1 : ℕ) : ℝ) + 4
  have hC6 : (6 : ℝ) ≤ C := by dsimp only [C]; push_cast; linarith
  let Idx := Bool ⊕ Unit ⊕ Fin n₁ ⊕ Fin n₁ ⊕ Fin (m + 1) ⊕ Fin (m + 1) ⊕ Fin (m + 1)
  let B : Idx → ℝ × ℝ
    | .inl _ => (1, 2) | .inr (.inl ()) => (-1, 0)
    | .inr (.inr (.inl k)) => (2 * (k.val : ℝ) + 1, 2 * (k.val : ℝ) + 2)
    | .inr (.inr (.inr (.inl _))) => (1, 2)
    | .inr (.inr (.inr (.inr (.inl r)))) => (-(2 * (r.val : ℝ) + 4), -(2 * (r.val : ℝ) + 3))
    | .inr (.inr (.inr (.inr (.inr (.inl _))))) => (1, 2)
    | .inr (.inr (.inr (.inr (.inr (.inr r))))) => if r.val = 0 then (1, 2) else
        (C ^ (2 * r.val + 1) + 1, C ^ (2 * r.val + 1) + 2)
  obtain ⟨η, hη_mem, hη_ind⟩ := exists_algInd_Ioo_singleton (θ₀ i₀) (B := B) fun idx ↦ by
    rcases idx with b | ⟨⟩ | k | k | r | r | r <;> dsimp only [B]
    · norm_num
    · norm_num
    · linarith
    · norm_num
    · linarith
    · norm_num
    · split_ifs <;> norm_num
  let c₄ := η (.inl false); let b₄ := η (.inl true); let z₀ := η (.inr (.inl ()))
  let x : Fin n₁ → ℝ := fun k ↦ η (.inr (.inr (.inl k)))
  let a₂ : Fin n₁ → ℝ := fun k ↦ η (.inr (.inr (.inr (.inl k))))
  let w : Fin (m + 1) → ℝ := fun r ↦ η (.inr (.inr (.inr (.inr (.inl r)))))
  let a₄ : Fin (m + 1) → ℝ := fun r ↦ η (.inr (.inr (.inr (.inr (.inr (.inl r))))))
  let A₃ : Fin (m + 1) → ℝ := fun r ↦ η (.inr (.inr (.inr (.inr (.inr (.inr r))))))
  have hz₀_mem : z₀ ∈ Set.Ioo (-1 : ℝ) 0 := hη_mem (.inr (.inl ()))
  have hx_mem_Ioo k : x k ∈ Set.Ioo (2 * (k.val : ℝ) + 1) (2 * (k.val : ℝ) + 2) :=
    hη_mem (.inr (.inr (.inl k)))
  have ha₂_gt k : 1 < a₂ k := (hη_mem (.inr (.inr (.inr (.inl k))))).1
  have hw_mem_Ioo r : w r ∈ Set.Ioo (-(2 * (r.val : ℝ) + 4)) (-(2 * (r.val : ℝ) + 3)) :=
    hη_mem (.inr (.inr (.inr (.inr (.inl r)))))
  have ha₄_gt r : 1 < a₄ r := (hη_mem (.inr (.inr (.inr (.inr (.inr (.inl r))))))).1
  have hA₃_0 : A₃ 0 ∈ Set.Ioo (1 : ℝ) 2 := by
    simpa [B] using hη_mem (.inr (.inr (.inr (.inr (.inr (.inr 0))))))
  have hA₃_succ (r' : Fin m) : A₃ r'.succ ∈
      Set.Ioo (C ^ (2 * r'.succ.val + 1) + 1) (C ^ (2 * r'.succ.val + 1) + 2) := by
    have h := hη_mem (.inr (.inr (.inr (.inr (.inr (.inr r'.succ))))))
    simpa [B, Fin.succ_ne_zero] using h
  let u : Fin m → ℝ := fun r' ↦ (A₃ r'.succ * z₀ - w r'.succ) / (A₃ r'.succ - 1)
  have hA₃_succ_sub (r' : Fin m) : C ^ (2 * r'.succ.val + 1) < A₃ r'.succ - 1 ∧
      A₃ r'.succ - 1 < C ^ (2 * r'.succ.val + 1) + 1 :=
    ⟨by linarith [(hA₃_succ r').1], by linarith [(hA₃_succ r').2]⟩
  have hC_pow_pos (p : ℕ) : 0 < C ^ p := pow_pos (by linarith) p
  have hu_bounds (r' : Fin m) : z₀ < u r' ∧ u r' < 1 := by
    have hden_pos : 0 < A₃ r'.succ - 1 := lt_trans (hC_pow_pos _) (hA₃_succ_sub r').1
    have hnum_pos : 0 < z₀ - w r'.succ := by
      have hw := (hw_mem_Ioo r'.succ).2
      have hr : (1 : ℝ) ≤ r'.succ.val := by
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        linarith [show (0 : ℝ) ≤ r'.val from Nat.cast_nonneg _]
      linarith [hz₀_mem.1]
    have hnum_lt_C : z₀ - w r'.succ < C := by
      have hw := (hw_mem_Ioo r'.succ).1
      have hr : (r'.succ.val : ℝ) ≤ m := by
        exact_mod_cast Nat.le_of_lt_succ r'.succ.isLt
      dsimp only [C]; push_cast; linarith [hz₀_mem.2]
    have hden_gt_C : C < A₃ r'.succ - 1 := by
      have hp1 : C ^ 1 ≤ C ^ (2 * r'.succ.val + 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      rw [pow_one] at hp1; linarith [(hA₃_succ_sub r').1]
    have hu_eq : u r' = z₀ + (z₀ - w r'.succ) / (A₃ r'.succ - 1) := by
      dsimp only [u]; field_simp [hden_pos.ne']; ring
    rw [hu_eq]
    refine ⟨lt_add_of_pos_right z₀ (div_pos hnum_pos hden_pos), ?_⟩
    have hdiv_lt : (z₀ - w r'.succ) / (A₃ r'.succ - 1) < 1 :=
      (div_lt_one hden_pos).mpr (lt_trans hnum_lt_C hden_gt_C)
    linarith [hz₀_mem.2]
  have hu_anti : StrictAnti u := fun r₁ r₂ hr ↦ by
    have hden1_pos : 0 < A₃ r₁.succ - 1 := lt_trans (hC_pow_pos _) (hA₃_succ_sub r₁).1
    have hden2_pos : 0 < A₃ r₂.succ - 1 := lt_trans (hC_pow_pos _) (hA₃_succ_sub r₂).1
    have hnum1 : 4 < z₀ - w r₁.succ := by
      have hw := (hw_mem_Ioo r₁.succ).2
      have hr : (1 : ℝ) ≤ r₁.succ.val := by
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        linarith [show (0 : ℝ) ≤ r₁.val from Nat.cast_nonneg _]
      linarith [hz₀_mem.1]
    have hden1 : A₃ r₁.succ - 1 < 2 * C ^ (2 * r₁.succ.val + 1) := by
      have hge1 : 1 ≤ C ^ (2 * r₁.succ.val + 1) := one_le_pow₀ (by linarith)
      linarith [(hA₃_succ_sub r₁).2]
    have hnum2 : z₀ - w r₂.succ < C := by
      have hw := (hw_mem_Ioo r₂.succ).1
      have hr : (r₂.succ.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ r₂.succ.isLt
      dsimp only [C]; push_cast; linarith [hz₀_mem.2]
    have hden2 : 6 * C * C ^ (2 * r₁.succ.val + 1) < A₃ r₂.succ - 1 := by
      have hexp : 2 * r₁.succ.val + 3 ≤ 2 * r₂.succ.val + 1 := by
        change r₁.val < r₂.val at hr; simp only [Fin.val_succ]; omega
      have hp : C ^ (2 * r₁.succ.val + 3) ≤ C ^ (2 * r₂.succ.val + 1) :=
        pow_le_pow_right₀ (by linarith) hexp
      have h6 : 6 * C * C ^ (2 * r₁.succ.val + 1) ≤ C ^ (2 * r₁.succ.val + 3) := by
        conv_rhs => rw [show 2 * r₁.succ.val + 3 = 2 + (2 * r₁.succ.val + 1) by ring, pow_add]
        have h6C : 6 * C ≤ C ^ 2 := by nlinarith [hC6]
        exact mul_le_mul_of_nonneg_right h6C (le_of_lt (hC_pow_pos _))
      linarith [(hA₃_succ_sub r₂).1]
    have h1 : 2 / C ^ (2 * r₁.succ.val + 1) < (z₀ - w r₁.succ) / (A₃ r₁.succ - 1) := by
      rw [show (2 : ℝ) / C ^ (2 * r₁.succ.val + 1) = 4 / (2 * C ^ (2 * r₁.succ.val + 1)) by
          field_simp [(hC_pow_pos (2 * r₁.succ.val + 1)).ne']; ring,
        div_lt_div_iff₀ (by positivity) hden1_pos]
      nlinarith [hnum1, hden1, hC_pow_pos (2 * r₁.succ.val + 1)]
    have h2 : (z₀ - w r₂.succ) / (A₃ r₂.succ - 1) < 1 / (6 * C ^ (2 * r₁.succ.val + 1)) := by
      rw [show (1 : ℝ) / (6 * C ^ (2 * r₁.succ.val + 1)) =
        C / (6 * C * C ^ (2 * r₁.succ.val + 1)) by field_simp [(show (0 : ℝ) < C by linarith).ne'],
        div_lt_div_iff₀ hden2_pos (by positivity)]
      calc (z₀ - w r₂.succ) * (6 * C * C ^ (2 * r₁.succ.val + 1))
          < C * (6 * C * C ^ (2 * r₁.succ.val + 1)) := mul_lt_mul_of_pos_right hnum2 (by positivity)
        _ < C * (A₃ r₂.succ - 1) := mul_lt_mul_of_pos_left hden2 (by linarith [hC6])
    have hgap : (1 : ℝ) / (6 * C ^ (2 * r₁.succ.val + 1)) < 2 / C ^ (2 * r₁.succ.val + 1) := by
      field_simp [(hC_pow_pos (2 * r₁.succ.val + 1)).ne']; norm_num
    have hu_eq (r' : Fin m) : u r' = z₀ + (z₀ - w r'.succ) / (A₃ r'.succ - 1) := by
      dsimp only [u]; have hd : 0 < A₃ r'.succ - 1 := lt_trans (hC_pow_pos _) (hA₃_succ_sub r').1
      field_simp [hd.ne']; ring
    rw [hu_eq r₂, hu_eq r₁]; linarith
  have hw_anti : StrictAnti w := fun r₁ r₂ hr ↦ by
    have hle : (r₁.val : ℝ) + 1 ≤ r₂.val := by exact_mod_cast hr
    linarith [(hw_mem_Ioo r₁).1, (hw_mem_Ioo r₂).2]
  have hx_mono : StrictMono x := strictMono_Ioo_two_mul hx_mem_Ioo
  let A₂ : Matrix (Fin 1) (Fin n₁) ℝ := Matrix.of fun _ k ↦ a₂ k
  let c₂ : Fin 1 → ℝ := fun _ ↦ 1; let b₂ : Fin 1 → ℝ := fun _ ↦ -z₀
  let A₃m : Matrix (Fin (m + 1)) (Fin 1) ℝ := Matrix.of fun r _ ↦ A₃ r
  let c₃ : Fin (m + 1) → ℝ := fun r ↦ if r.val = 0 then 1 else -1
  let b₃ : Fin (m + 1) → ℝ := fun r ↦ if r.val = 0 then -w r else w r
  let f₄ := threeHiddenNormEval c₄ b₄ (-x) A₂ c₂ b₂ A₃m a₄ c₃ b₃
  have hinner (t : ℝ) : relu ((∑ k : Fin n₁, a₂ k * relu (t - x k)) + t - z₀) =
      relu (t - z₀) + ∑ k : Fin n₁, a₂ k * relu (t - x k) := by
    by_cases htz : t ≤ z₀
    · have hkx k : relu (t - x k) = 0 := relu_of_nonpos (by
        linarith [(hx_mem_Ioo k).1, hz₀_mem.2, (Nat.cast_nonneg k.val : (0:ℝ) ≤ _)])
      simp_rw [hkx, mul_zero, Finset.sum_const_zero, zero_add]
      rw [relu_of_nonpos (by linarith), add_zero]
    · push Not at htz
      have hnn : 0 ≤ ∑ k : Fin n₁, a₂ k * relu (t - x k) :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (by linarith [ha₂_gt k]) (relu_nonneg _)
      rw [relu_of_nonneg (by linarith), relu_of_nonneg (by linarith)]; ring
  have hr0 (t : ℝ) : relu (A₃ 0 * (relu (t - z₀) + ∑ k : Fin n₁, a₂ k * relu (t - x k)) +
      t - w 0) = relu (t - w 0) + A₃ 0 * relu (t - z₀) +
        ∑ k : Fin n₁, (A₃ 0 * a₂ k) * relu (t - x k) := by
    have hsum_nn : 0 ≤ relu (t - z₀) + ∑ k : Fin n₁, a₂ k * relu (t - x k) :=
      add_nonneg (relu_nonneg _)
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (by linarith [ha₂_gt k]) (relu_nonneg _))
    by_cases htw : t ≤ w 0
    · have hz : relu (t - z₀) = 0 := relu_of_nonpos (by linarith [(hw_mem_Ioo 0).2, hz₀_mem.1])
      have hx0 k : relu (t - x k) = 0 := relu_of_nonpos (by
        linarith [(hw_mem_Ioo 0).2, (hx_mem_Ioo k).1, (Nat.cast_nonneg k.val : (0:ℝ) ≤ _)])
      rw [hz]; simp_rw [hx0, mul_zero, Finset.sum_const_zero]
      simp only [add_zero, mul_zero, zero_add]
    · push Not at htw
      have hA₃_0_nn : 0 ≤ A₃ 0 := by linarith [hA₃_0.1]
      have hprod_nn := mul_nonneg hA₃_0_nn hsum_nn
      rw [relu_of_nonneg (by linarith :
          0 ≤ A₃ 0 * (relu (t - z₀) + ∑ k : Fin n₁, a₂ k * relu (t - x k)) + t - w 0),
        relu_of_nonneg (by linarith : 0 ≤ t - w 0), mul_add, Finset.mul_sum]
      simp_rw [← mul_assoc]; ring
  have hr_succ (r' : Fin m) (t : ℝ) :
      relu (A₃ r'.succ * (relu (t - z₀) + ∑ k : Fin n₁, a₂ k * relu (t - x k)) - t + w r'.succ) =
        -t + w r'.succ + relu (t - w r'.succ) + (A₃ r'.succ - 1) * relu (t - u r') +
          ∑ k : Fin n₁, (A₃ r'.succ * a₂ k) * relu (t - x k) := by
    have hA_gt2 : 2 < A₃ r'.succ := by
      have hp : (6 : ℝ) ≤ C ^ (2 * r'.succ.val + 1) := by
        have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ C)
          (show 1 ≤ 2 * r'.succ.val + 1 by omega)
        rw [pow_one] at this; linarith
      linarith [(hA₃_succ r').1]
    have hden_pos : 0 < A₃ r'.succ - 1 := by linarith
    have hu_def : (A₃ r'.succ - 1) * u r' = A₃ r'.succ * z₀ - w r'.succ := by
      dsimp only [u]; field_simp [hden_pos.ne']
    have h_zw : w r'.succ < z₀ := by
      have hw := (hw_mem_Ioo r'.succ).2
      have hr : (0 : ℝ) ≤ r'.succ.val := Nat.cast_nonneg _
      linarith [hz₀_mem.1]
    by_cases htw : t ≤ w r'.succ
    · have hz : relu (t - z₀) = 0 := relu_of_nonpos (by linarith)
      have hx0 k : relu (t - x k) = 0 := relu_of_nonpos (by
        linarith [(hx_mem_Ioo k).1, (Nat.cast_nonneg k.val : (0:ℝ) ≤ _), hz₀_mem.2])
      have hu0 : relu (t - u r') = 0 := relu_of_nonpos (by linarith [(hu_bounds r').1])
      rw [hz]; simp_rw [hx0, hu0, mul_zero, Finset.sum_const_zero, add_zero]
      rw [mul_zero, zero_sub, relu_of_nonneg (by linarith), relu_of_nonpos (by linarith)]; ring
    · push Not at htw
      rw [relu_of_nonneg (by linarith : 0 ≤ t - w r'.succ)]
      by_cases htz : t ≤ z₀
      · have hz0 : relu (t - z₀) = 0 := relu_of_nonpos (by linarith)
        have hx0 k : relu (t - x k) = 0 := relu_of_nonpos (by
          linarith [(hx_mem_Ioo k).1, (Nat.cast_nonneg k.val : (0:ℝ) ≤ _), hz₀_mem.2])
        have hu0 : relu (t - u r') = 0 := relu_of_nonpos (by linarith [(hu_bounds r').1])
        rw [hz0]; simp_rw [hx0, hu0, mul_zero, Finset.sum_const_zero, add_zero]
        rw [mul_zero, zero_sub, relu_of_nonpos (by linarith)]; ring
      · push Not at htz
        rw [relu_of_nonneg (by linarith : 0 ≤ t - z₀)]
        by_cases htu : t ≤ u r'
        · have hx0 k : relu (t - x k) = 0 := relu_of_nonpos (by
            linarith [(hu_bounds r').2, (hx_mem_Ioo k).1, (Nat.cast_nonneg k.val : (0:ℝ) ≤ _)])
          simp_rw [hx0, mul_zero, Finset.sum_const_zero, add_zero]
          have harg : A₃ r'.succ * (t - z₀) - t + w r'.succ ≤ 0 := by nlinarith [hu_def]
          rw [relu_of_nonpos harg, relu_of_nonpos (by linarith)]; ring
        · push Not at htu
          have hsum_nn : 0 ≤ ∑ k : Fin n₁, a₂ k * relu (t - x k) :=
            Finset.sum_nonneg fun k _ ↦ mul_nonneg (by linarith [ha₂_gt k]) (relu_nonneg _)
          have harg_pos : 0 < A₃ r'.succ * (t - z₀ + ∑ k : Fin n₁, a₂ k * relu (t - x k)) -
              t + w r'.succ := by
            have hp : 0 < (A₃ r'.succ - 1) * (t - u r') := mul_pos hden_pos (by linarith)
            nlinarith [hu_def, mul_nonneg (by linarith : 0 ≤ A₃ r'.succ) hsum_nn]
          rw [relu_of_nonneg (le_of_lt harg_pos), relu_of_nonneg (by linarith : 0 ≤ t - u r'),
            mul_add, Finset.mul_sum]; simp_rw [← mul_assoc]
          linarith [hu_def]
  let AllKnots := Fin (m + 1) ⊕ Unit ⊕ Fin m ⊕ Fin n₁
  let knot : AllKnots → ℝ := Sum.elim w (Sum.elim (fun _ ↦ z₀) (Sum.elim u x))
  let jmp : AllKnots → ℝ := Sum.elim a₄ (Sum.elim (fun _ ↦ a₄ 0 * A₃ 0)
    (Sum.elim (fun r' ↦ a₄ r'.succ * (A₃ r'.succ - 1)) (fun k ↦ (∑ r, a₄ r * A₃ r) * a₂ k)))
  have hknot_inj : Function.Injective knot := by
    have hw_lt (r : Fin (m + 1)) : w r < -3 := by
      have hr : (0 : ℝ) ≤ r.val := Nat.cast_nonneg _; linarith [(hw_mem_Ioo r).2]
    have hx_gt (k : Fin n₁) : 1 < x k := by
      have hk : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _; linarith [(hx_mem_Ioo k).1]
    rintro (r₁ | ⟨⟩ | r₁ | k₁) (r₂ | ⟨⟩ | r₂ | k₂) heq
    all_goals dsimp only [knot, Sum.elim_inl, Sum.elim_inr] at heq
    · exact congrArg Sum.inl (hw_anti.injective heq)
    · exfalso; linarith [hw_lt r₁, hz₀_mem.1]
    · exfalso; linarith [hw_lt r₁, hz₀_mem.1, (hu_bounds r₂).1]
    · exfalso; linarith [hw_lt r₁, hx_gt k₂]
    · exfalso; linarith [hw_lt r₂, hz₀_mem.1]
    · rfl
    · exfalso; linarith [(hu_bounds r₂).1]
    · exfalso; linarith [hz₀_mem.2, hx_gt k₂]
    · exfalso; linarith [hw_lt r₂, hz₀_mem.1, (hu_bounds r₁).1]
    · exfalso; linarith [(hu_bounds r₁).1]
    · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (hu_anti.injective heq)
    · exfalso; linarith [(hu_bounds r₁).2, hx_gt k₂]
    · exfalso; linarith [hw_lt r₂, hx_gt k₁]
    · exfalso; linarith [hz₀_mem.2, hx_gt k₁]
    · exfalso; linarith [(hu_bounds r₂).2, hx_gt k₁]
    · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (hx_mono.injective heq)
  have hC_pos : 0 < C := by linarith
  have hsum_A_pos : 0 < ∑ r : Fin (m + 1), a₄ r * A₃ r :=
    Finset.sum_pos (fun r _ ↦ mul_pos (by linarith [ha₄_gt r]) <| Fin.cases
      (by linarith [hA₃_0.1]) (fun r' ↦ lt_trans (add_pos (pow_pos hC_pos _) one_pos)
        (hA₃_succ r').1) r)
      Finset.univ_nonempty
  have hjmp_ne (i : AllKnots) : jmp i ≠ 0 := by
    rcases i with r | ⟨⟩ | r' | k <;> dsimp only [jmp, Sum.elim_inl, Sum.elim_inr]
    · linarith [ha₄_gt r]
    · exact (mul_pos (by linarith [ha₄_gt 0]) (by linarith [hA₃_0.1])).ne'
    · exact (mul_pos (by linarith [ha₄_gt r'.succ])
        (lt_trans (hC_pow_pos _) (hA₃_succ_sub r').1)).ne'
    · exact (mul_pos hsum_A_pos (by linarith [ha₂_gt k])).ne'
  let Q₁ : ℝ := c₄ - ∑ r' : Fin m, a₄ r'.succ
  let Q₀ : ℝ := b₄ + ∑ r' : Fin m, a₄ r'.succ * w r'.succ
  have hf₄_sum : f₄ = fun t ↦ Q₁ * t + Q₀ + ∑ i : AllKnots, jmp i * relu (t - knot i) := by
    ext t; simp only [f₄, threeHiddenNormEval_apply, Fin.sum_univ_one, Matrix.of_apply, one_mul,
      Pi.neg_apply, A₂, c₂, b₂, A₃m, c₃, b₃, ← sub_eq_add_neg]
    rw [hinner t, Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      one_mul, neg_one_mul, ← sub_eq_add_neg]
    rw [hr0 t]; simp_rw [hr_succ _ t]
    have hsplit : (∑ i : AllKnots, jmp i * relu (t - knot i)) =
        (a₄ 0 * relu (t - w 0) + ∑ r' : Fin m, a₄ r'.succ * relu (t - w r'.succ)) +
        (a₄ 0 * A₃ 0) * relu (t - z₀) +
        (∑ r' : Fin m, a₄ r'.succ * (A₃ r'.succ - 1) * relu (t - u r')) +
        ∑ k : Fin n₁, ((∑ r : Fin (m + 1), a₄ r * A₃ r) * a₂ k) * relu (t - x k) := by
      simp only [AllKnots, Fintype.sum_sum_type, knot, jmp, Sum.elim_inl, Sum.elim_inr,
        Fin.sum_univ_succ, Fintype.sum_unique]; ring
    rw [hsplit]; simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, ← mul_assoc]
    have hlin : (∑ r' : Fin m, a₄ r'.succ * -t) = -(∑ r' : Fin m, a₄ r'.succ) * t := by
      rw [← Finset.sum_mul]; ring
    have hx_sum : (∑ k : Fin n₁, (∑ r : Fin (m + 1), a₄ r * A₃ r) * a₂ k * relu (t - x k)) =
        (∑ k : Fin n₁, a₄ 0 * A₃ 0 * a₂ k * relu (t - x k)) +
        ∑ r' : Fin m, ∑ k : Fin n₁, a₄ r'.succ * A₃ r'.succ * a₂ k * relu (t - x k) := by
      simp_rw [Fin.sum_univ_succ, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1; rw [Finset.sum_comm]
    dsimp only [Q₁, Q₀]; linarith [hlin, hx_sum]
  let e := Fintype.equivFin AllKnots
  have hf₄_cpl : f₄ = cplSplineEval Q₁ Q₀ (knot ∘ e.symm) (jmp ∘ e.symm) := by
    rw [hf₄_sum]; ext t; rw [cplSplineEval_apply]
    exact congrArg (Q₁ * t + Q₀ + ·) (Equiv.sum_comp e.symm fun i ↦ jmp i * relu (t - knot i)).symm
  have hf₄_mem : f₄ ∈ threeHiddenSpace n₁ 1 (m + 1) := by
    dsimp only [f₄]; rw [threeHiddenNormEval_def]
    exact mem_threeHiddenSpace_iff.mpr ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩
  refine ⟨f₄, hf₄_mem, fun hf_res ↦ ?_⟩
  rcases mem_threeHiddenRestrictedSpace_iff.mp hf_res with ⟨θ, c₂', c₃', hc₂', hc₃', hθ_fix, hf_eq⟩
  let F := IntermediateField.adjoin ℚ (Set.range θ)
  have hf_field : IsFieldSpline F f₄ := hf_eq ▸ isFieldSpline_threeHiddenCoordEval θ hc₂' hc₃'
  have hknot_mem (i : AllKnots) : knot i ∈ F := hf_field.activeBreakpoint_mem <| by
    rw [hf₄_cpl, activeBreakpointSet_cplSplineEval Q₁ Q₀ (hknot_inj.comp e.symm.injective)]
    exact ⟨e i, by simp [hjmp_ne i], by simp⟩
  have hjmp_mem (i : AllKnots) : jmp i ∈ F := by
    have hj := slopeJump_cplSplineEval_knot Q₁ Q₀ (hknot_inj.comp e.symm.injective)
      (jmp ∘ e.symm) (e i)
    rw [← hf₄_cpl] at hj; simp only [Function.comp_apply, Equiv.symm_apply_apply] at hj
    exact hj ▸ hf_field.slopeJump_mem (knot i)
  have hQ_mem : Q₁ ∈ F ∧ Q₀ ∈ F := hf_field.asymptotic_mem (B := -C) fun t ht ↦ by
    rw [hf₄_cpl]; refine cplSplineEval_eq_affine_below Q₁ Q₀ _ _ fun idx ↦ ?_
    rcases hidx : e.symm idx with r | ⟨⟩ | r' | k <;>
      simp only [Function.comp_apply, hidx, knot, Sum.elim_inl, Sum.elim_inr]
    · have hw := (hw_mem_Ioo r).1
      have hr : (r.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ r.isLt
      dsimp only [C] at ht; push_cast at ht; linarith
    · linarith [hC6, hz₀_mem.1]
    · linarith [hC6, hz₀_mem.1, (hu_bounds r').1]
    · have hk : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _; linarith [hC6, (hx_mem_Ioo k).1]
  have hw_mem (r : Fin (m + 1)) : w r ∈ F := hknot_mem (.inl r)
  have ha₄_mem (r : Fin (m + 1)) : a₄ r ∈ F := hjmp_mem (.inl r)
  have hc₄_mem : c₄ ∈ F := by
    have hs : (∑ r' : Fin m, a₄ r'.succ) ∈ F := sum_mem fun r' _ ↦ ha₄_mem r'.succ
    simpa [Q₁, sub_add_cancel] using add_mem hQ_mem.1 hs
  have hb₄_mem : b₄ ∈ F := by
    have hs : (∑ r' : Fin m, a₄ r'.succ * w r'.succ) ∈ F :=
      sum_mem fun r' _ ↦ mul_mem (ha₄_mem r'.succ) (hw_mem r'.succ)
    simpa [Q₀, add_sub_cancel_right] using sub_mem hQ_mem.2 hs
  have hz₀_field : z₀ ∈ F := hknot_mem (.inr (.inl ()))
  have hx_field (k : Fin n₁) : x k ∈ F := hknot_mem (.inr (.inr (.inr k)))
  have hA₃_field (r : Fin (m + 1)) : A₃ r ∈ F := Fin.cases
    (by have h := hjmp_mem (.inr (.inl ())); dsimp only [jmp, Sum.elim_inr, Sum.elim_inl] at h
        have hdiv : a₄ 0 * A₃ 0 / a₄ 0 = A₃ 0 :=
          mul_div_cancel_left₀ (A₃ 0) (by linarith [ha₄_gt 0])
        rw [← hdiv]; exact div_mem h (ha₄_mem 0))
    (fun r' ↦ by
      have h := hjmp_mem (.inr (.inr (.inl r')))
      dsimp only [jmp, Sum.elim_inr, Sum.elim_inl] at h
      have hdiv : a₄ r'.succ * (A₃ r'.succ - 1) / a₄ r'.succ = A₃ r'.succ - 1 :=
        mul_div_cancel_left₀ (A₃ r'.succ - 1) (by linarith [ha₄_gt r'.succ])
      have hsub : A₃ r'.succ - 1 ∈ F := by rw [← hdiv]; exact div_mem h (ha₄_mem r'.succ)
      simpa [sub_add_cancel] using add_mem hsub (one_mem F)) r
  have ha₂_field (k : Fin n₁) : a₂ k ∈ F := by
    have h := hjmp_mem (.inr (.inr (.inr k))); dsimp only [jmp, Sum.elim_inr] at h
    have hsumF : (∑ r : Fin (m + 1), a₄ r * A₃ r) ∈ F :=
      sum_mem fun r _ ↦ mul_mem (ha₄_mem r) (hA₃_field r)
    have hdiv : (∑ r : Fin (m + 1), a₄ r * A₃ r) * a₂ k / (∑ r : Fin (m + 1), a₄ r * A₃ r) =
        a₂ k := mul_div_cancel_left₀ (a₂ k) hsum_A_pos.ne'
    rw [← hdiv]; exact div_mem h hsumF
  have hcard : Fintype.card (ThreeHiddenRealCoord n₁ 1 (m + 1)) = Fintype.card Idx := by
    rw [card_threeHiddenRealCoord]
    simp only [Idx, Fintype.card_sum, Fintype.card_bool, Fintype.card_unique, Fintype.card_fin]
    ring
  refine not_forall_mem_adjoin_of_fixed hη_ind hcard (hθ_fix i₀ hi₀) ?_
  rintro (b | ⟨⟩ | k | k | r | r | r)
  exacts [Bool.casesOn b hc₄_mem hb₄_mem, hz₀_field, hx_field k, ha₂_field k, hw_mem r,
    ha₄_mem r, hA₃_field r]

end Papers.arxiv_2207_14609
