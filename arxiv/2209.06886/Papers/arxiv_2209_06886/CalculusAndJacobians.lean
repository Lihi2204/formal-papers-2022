module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Cai, "Vectorized Adjoint Sensitivity
   Method for Graph Convolutional Neural Ordinary Differential Equations", arXiv:2209.06886
   (v1), https://arxiv.org/abs/2209.06886. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06886.Defs
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Jacobian Calculus and Matrix Derivatives for GCDE

Formalizes the multivariable calculus foundations, chain rule, unrolled linear map Jacobians,
and explicit matrix multiplication Jacobians from Jack Cai, *Vectorized Adjoint Sensitivity
Method for Graph Convolutional Neural Ordinary Differential Equations* (`arXiv:2209.06886v1`),
Sections 1.1, 1.4, 1.5, and 2.1–2.3.

## Main declarations

- `neuralODE_integral_form`: equivalence of the Neural ODE initial value problem (Equation (2))
  with the integral form $h(t_1) = h(t_0) + \int_{t_0}^{t_1} f(h(t), t, \theta)\,dt$
  (Equation (3)).
- `jacobian_comp`: multivariable Jacobian chain rule $J_{g \circ f}(x) = J_g(f(x)) J_f(x)$
  (Equation (9)).
- `gHatLinearMap`, `hHatLinearMap`, `fHatLinearMap`, `hasFDerivAt_gHat`, `hasFDerivAt_hHat`,
  `hasFDerivAt_fHat`: linearity, differentiability, and Fréchet derivatives of $\widehat{g}$,
  $\widehat{h}$, and $\widehat{f}$ (Equations (13)–(16) and Section 2).
- `jacobian_gHat`: explicit Jacobian matrix $J_{\widehat{g}} = \mathrm{jacLeftMulMat}(X, p)$
  for $g(A) = X A$ (Equation (17)).
- `jacobian_hHat`: explicit block-diagonal Jacobian matrix
  $J_{\widehat{h}} = I_m \otimes Y^T$ for $h(B) = B Y$ (Equation (18)).
- `jacRightMulMat_mul_jacLeftMulMat`, `jacobian_fHat`, `jacobian_hHat_comp_gHat`: block
  multiplication of $J_{\widehat{h}} \cdot J_{\widehat{g}}$ yielding `jacBilinearMat` and its
  identification with $J_{\widehat{h} \circ \widehat{g}}$ (Equations (19)–(21)).
- `hasDerivAt_relu_of_pos`, `hasDerivAt_relu_of_neg`, `hasFDerivAt_relu_vec_of_ne_zero`,
  `jacobian_relu_vec_of_ne_zero`: exact derivative of scalar and vector ReLU away from zero
  entries, matching the binary step function `step` (Equation (29)).

## Source correspondence

- `main.tex` (`arXiv:2209.06886v1`), Section 1.1 (Equations
  (2)–(3)), Section 1.4 (Equations (7)–(9)), Section 1.5 (Equations (10)–(12)), and Sections
  2.1–2.3 (Equations (13)–(21)).
-/

public section

namespace Papers.arxiv_2209_06886

open scoped Matrix

/-! ### Section 1.1: Integral Form of Neural ODEs (Equation (3)) -/

/-- The Neural ODE integral equation $h(t_1) = h(t_0) + \int_{t_0}^{t_1} f(h(t), t, \theta)\,dt$
holds whenever $h$ is a solution on $[t_0, t_1]$ with integrable right-hand side
(Equations (2)–(3)). -/
theorem neuralODE_integral_form {n p : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin p → ℝ) → (Fin n → ℝ)}
    {θ : Fin p → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {h : ℝ → (Fin n → ℝ)}
    (hh : IsNeuralODESolution f θ t₀ t₁ h)
    (hint : IntervalIntegrable (fun t ↦ f (h t) t θ) MeasureTheory.volume t₀ t₁) :
    h t₁ = h t₀ + ∫ t in t₀..t₁, f (h t) t θ := by
  have hderiv : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt h (f (h t) t θ) t := by
    intro t ht_mem
    rw [Set.uIcc_of_le ht] at ht_mem
    exact hh t ht_mem
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc]
  abel

/-! ### Section 1.4: Jacobian Matrix Chain Rule (Equation (9)) -/

/-- Multivariable Jacobian chain rule $J_{g \circ f}(x) = J_g(f(x)) \cdot J_f(x)$ whenever $f$ is
differentiable at $x$ and $g$ is differentiable at $f(x)$ (Equation (9)). -/
theorem jacobian_comp {n m p : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)} {x : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    jacobian (g ∘ f) x = jacobian g (f x) * jacobian f x := by
  rw [jacobian_def, jacobian_def, jacobian_def]
  rw [fderiv_comp x hg hf]
  exact LinearMap.toMatrix'_comp ((fderiv ℝ g (f x)).toLinearMap) ((fderiv ℝ f x).toLinearMap)

/-- Product-rule/chain-rule derivative of a composition via explicit Fréchet derivatives. -/
theorem hasFDerivAt_jacobian_comp {n m p : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)} {x : Fin n → ℝ}
    {f' : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)} {g' : (Fin m → ℝ) →L[ℝ] (Fin p → ℝ)}
    (hg : HasFDerivAt g g' (f x)) (hf : HasFDerivAt f f' x) :
    jacobian (g ∘ f) x =
      LinearMap.toMatrix' g'.toLinearMap * LinearMap.toMatrix' f'.toLinearMap := by
  rw [jacobian_def, (hg.comp x hf).fderiv]
  exact LinearMap.toMatrix'_comp g'.toLinearMap f'.toLinearMap

/-! ### Sections 1.5 & 2.1–2.3: Linear Maps and Jacobians for Matrix Multiplication -/

private lemma unrollRow_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    unrollRow (A + B) = unrollRow A + unrollRow B :=
  (Matrix.lexRowMatrixEquiv m n ℝ).map_add A B

private lemma unrollRow_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    unrollRow (c • A) = c • unrollRow A :=
  (Matrix.lexRowMatrixEquiv m n ℝ).map_smul c A

private lemma rollCol_add {m n : ℕ} (a b : Fin (n * m) → ℝ) :
    rollCol (m := m) (n := n) (a + b) = rollCol a + rollCol b :=
  (Matrix.lexColMatrixEquiv m n ℝ).symm.map_add a b

private lemma rollCol_smul {m n : ℕ} (c : ℝ) (a : Fin (n * m) → ℝ) :
    rollCol (m := m) (n := n) (c • a) = c • rollCol a :=
  (Matrix.lexColMatrixEquiv m n ℝ).symm.map_smul c a

private lemma rollRow_add {m n : ℕ} (a b : Fin (m * n) → ℝ) :
    rollRow (m := m) (n := n) (a + b) = rollRow a + rollRow b :=
  (Matrix.lexRowMatrixEquiv m n ℝ).symm.map_add a b

private lemma rollRow_smul {m n : ℕ} (c : ℝ) (a : Fin (m * n) → ℝ) :
    rollRow (m := m) (n := n) (c • a) = c • rollRow a :=
  (Matrix.lexRowMatrixEquiv m n ℝ).symm.map_smul c a

/-- Unrolled left matrix multiplication $\widehat{g}$ as an explicit `ℝ`-linear map
(Equations (13), (15)). -/
@[expose] def gHatLinearMap {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (p : ℕ) :
    (Fin (p * n) → ℝ) →ₗ[ℝ] (Fin (m * p) → ℝ) where
  toFun := gHat X p
  map_add' a b := by
    simp [gHat_def, rollCol_add, Matrix.mul_add, unrollRow_add]
  map_smul' c a := by
    rw [gHat_def, rollCol_smul, Matrix.mul_smul, unrollRow_smul]
    rfl

/-- Unrolled right matrix multiplication $\widehat{h}$ as an explicit `ℝ`-linear map
(Equations (14), (16)). -/
@[expose] def hHatLinearMap (m : ℕ) {p q : ℕ} (Y : Matrix (Fin p) (Fin q) ℝ) :
    (Fin (m * p) → ℝ) →ₗ[ℝ] (Fin (m * q) → ℝ) where
  toFun := hHat m Y
  map_add' b₁ b₂ := by
    simp [hHat_def, rollRow_add, Matrix.add_mul, unrollRow_add]
  map_smul' c b := by
    rw [hHat_def, rollRow_smul, Matrix.smul_mul, unrollRow_smul]
    rfl

/-- Unrolled three-matrix product $\widehat{f}$ as an explicit `ℝ`-linear map (Section 2). -/
@[expose] def fHatLinearMap {m n p q : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin p) (Fin q) ℝ) :
    (Fin (p * n) → ℝ) →ₗ[ℝ] (Fin (m * q) → ℝ) :=
  (hHatLinearMap m Y).comp (gHatLinearMap X p)

@[simp]
lemma gHatLinearMap_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (p : ℕ)
    (a : Fin (p * n) → ℝ) : gHatLinearMap X p a = gHat X p a := rfl

@[simp]
lemma hHatLinearMap_apply (m : ℕ) {p q : ℕ} (Y : Matrix (Fin p) (Fin q) ℝ)
    (b : Fin (m * p) → ℝ) : hHatLinearMap m Y b = hHat m Y b := rfl

@[simp]
lemma fHatLinearMap_apply {m n p q : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (Y : Matrix (Fin p) (Fin q) ℝ) (a : Fin (p * n) → ℝ) :
    fHatLinearMap X Y a = fHat X Y a := by
  simp [fHatLinearMap, hHat_def, gHat_def, fHat_def]

lemma differentiableAt_gHat {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (p : ℕ)
    (a : Fin (p * n) → ℝ) : DifferentiableAt ℝ (gHat X p) a :=
  (gHatLinearMap X p).toContinuousLinearMap.differentiableAt

lemma differentiableAt_hHat (m : ℕ) {p q : ℕ} (Y : Matrix (Fin p) (Fin q) ℝ)
    (b : Fin (m * p) → ℝ) : DifferentiableAt ℝ (hHat m Y) b :=
  (hHatLinearMap m Y).toContinuousLinearMap.differentiableAt

lemma differentiableAt_fHat {m n p q : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (Y : Matrix (Fin p) (Fin q) ℝ) (a : Fin (p * n) → ℝ) :
    DifferentiableAt ℝ (fHat X Y) a := by
  have hfun : (fHat X Y : (Fin (p * n) → ℝ) → Fin (m * q) → ℝ) =
      ⇑(fHatLinearMap X Y).toContinuousLinearMap := by
    ext a r
    simp
  rw [hfun]
  exact (fHatLinearMap X Y).toContinuousLinearMap.differentiableAt

lemma hasFDerivAt_gHat {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (p : ℕ)
    (a : Fin (p * n) → ℝ) :
    HasFDerivAt (gHat X p) (gHatLinearMap X p).toContinuousLinearMap a :=
  (gHatLinearMap X p).toContinuousLinearMap.hasFDerivAt

lemma hasFDerivAt_hHat (m : ℕ) {p q : ℕ} (Y : Matrix (Fin p) (Fin q) ℝ)
    (b : Fin (m * p) → ℝ) :
    HasFDerivAt (hHat m Y) (hHatLinearMap m Y).toContinuousLinearMap b :=
  (hHatLinearMap m Y).toContinuousLinearMap.hasFDerivAt

lemma hasFDerivAt_fHat {m n p q : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (Y : Matrix (Fin p) (Fin q) ℝ) (a : Fin (p * n) → ℝ) :
    HasFDerivAt (fHat X Y) (fHatLinearMap X Y).toContinuousLinearMap a := by
  have hfun : (fHat X Y : (Fin (p * n) → ℝ) → Fin (m * q) → ℝ) =
      ⇑(fHatLinearMap X Y).toContinuousLinearMap := by
    ext a r
    simp
  rw [hfun]
  exact (fHatLinearMap X Y).toContinuousLinearMap.hasFDerivAt

/-- Action of `gHat` on a single standard basis entry $\mathbf{e}_{(k', j)}$
(Section 2.1, partial derivatives of $\mathbf{x}_{i,:} \cdot \mathbf{a}_{:,k}$). -/
lemma gHat_single {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (p : ℕ)
    (k' : Fin p) (j : Fin n) (i : Fin m) (k : Fin p) :
    gHat X p (Pi.single (finProdFinEquiv (k', j)) 1) (finProdFinEquiv (i, k)) =
      if k = k' then X i j else 0 := by
  rw [gHat_def, unrollRow_finProdFinEquiv, Matrix.mul_apply]
  have hsingle :
      ∀ r : Fin n, rollCol (m := n) (n := p) (Pi.single (finProdFinEquiv (k', j)) 1) r k =
        if k = k' ∧ r = j then 1 else 0 := by
    intro r
    rw [rollCol_apply, Pi.single_apply]
    simp only [finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq, and_comm]
  simp_rw [hsingle]
  by_cases hkk : k = k'
  · subst hkk
    simp [Finset.sum_ite_eq']
  · simp [hkk]

/-- Explicit Jacobian matrix for $g(A) = X A$ (Equation (17)):
$$J_{\widehat{g}}(\mathbf{a}) = \mathrm{jacLeftMulMat}(X, p).$$ -/
theorem jacobian_gHat {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (p : ℕ)
    (a : Fin (p * n) → ℝ) :
    jacobian (gHat X p) a = jacLeftMulMat X p := by
  ext r c
  rcases finProdFinEquiv.surjective r with ⟨⟨i, k⟩, rfl⟩
  rcases finProdFinEquiv.surjective c with ⟨⟨k', j⟩, rfl⟩
  rw [jacobian_apply, (hasFDerivAt_gHat X p a).fderiv]
  change gHat X p (Pi.single (finProdFinEquiv (k', j)) 1) (finProdFinEquiv (i, k)) = _
  rw [gHat_single, jacLeftMulMat_finProdFinEquiv]

/-- Action of `hHat` on a single standard basis entry $\mathbf{e}_{(i', k)}$
(Section 2.2, partial derivatives of $\mathbf{b}_{i,:} \cdot \mathbf{y}_{:,l}$). -/
lemma hHat_single (m : ℕ) {p q : ℕ} (Y : Matrix (Fin p) (Fin q) ℝ)
    (i' : Fin m) (k : Fin p) (i : Fin m) (l : Fin q) :
    hHat m Y (Pi.single (finProdFinEquiv (i', k)) 1) (finProdFinEquiv (i, l)) =
      if i = i' then Y k l else 0 := by
  rw [hHat_def, unrollRow_finProdFinEquiv, Matrix.mul_apply]
  have hsingle :
      ∀ s : Fin p, rollRow (m := m) (n := p) (Pi.single (finProdFinEquiv (i', k)) 1) i s =
        if i = i' ∧ s = k then 1 else 0 := by
    intro s
    rw [rollRow_apply, Pi.single_apply]
    simp only [finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq]
  simp_rw [hsingle]
  by_cases hii : i = i'
  · subst hii
    simp [Finset.sum_ite_eq']
  · simp [hii]

/-- Explicit block-diagonal Kronecker Jacobian matrix for $h(B) = B Y$ (Equation (18)):
$$J_{\widehat{h}}(\mathbf{b}) = I_m \otimes Y^T.$$ -/
theorem jacobian_hHat (m : ℕ) {p q : ℕ} (Y : Matrix (Fin p) (Fin q) ℝ)
    (b : Fin (m * p) → ℝ) :
    jacobian (hHat m Y) b = jacRightMulMat m Y := by
  ext r c
  rcases finProdFinEquiv.surjective r with ⟨⟨i, l⟩, rfl⟩
  rcases finProdFinEquiv.surjective c with ⟨⟨i', k⟩, rfl⟩
  rw [jacobian_apply, (hasFDerivAt_hHat m Y b).fderiv]
  change hHat m Y (Pi.single (finProdFinEquiv (i', k)) 1) (finProdFinEquiv (i, l)) = _
  rw [hHat_single, jacRightMulMat_finProdFinEquiv]

/-- Block-matrix multiplication of $J_{\widehat{h}} = I_m \otimes Y^T$ and $J_{\widehat{g}}$
produces the explicit $mq \times pn$ bilinear Jacobian matrix `jacBilinearMat X Y` whose
$(i, k)$ block of size $q \times n$ is $\mathbf{y}_{k,:}^T \mathbf{x}_{i,:}$
(Equations (19)–(20)). -/
theorem jacRightMulMat_mul_jacLeftMulMat {m n p q : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin p) (Fin q) ℝ) :
    jacRightMulMat m Y * jacLeftMulMat X p = jacBilinearMat X Y := by
  ext r c
  rcases finProdFinEquiv.surjective r with ⟨⟨i, l⟩, rfl⟩
  rcases finProdFinEquiv.surjective c with ⟨⟨k, j⟩, rfl⟩
  rw [Matrix.mul_apply, jacBilinearMat_finProdFinEquiv]
  rw [← finProdFinEquiv.sum_comp]
  rw [Fintype.sum_prod_type]
  simp_rw [jacRightMulMat_finProdFinEquiv, jacLeftMulMat_finProdFinEquiv]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero]
  simp [Finset.sum_ite_eq']

/-- Explicit Jacobian matrix for the composition $\widehat{h} \circ \widehat{g} = \widehat{f}$
representing $f(A) = X A Y$ (Equations (20)–(21)). -/
theorem jacobian_hHat_comp_gHat {m n p q : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin p) (Fin q) ℝ)
    (a : Fin (p * n) → ℝ) :
    jacobian (hHat m Y ∘ gHat X p) a = jacBilinearMat X Y := by
  rw [jacobian_comp (differentiableAt_hHat m Y (gHat X p a)) (differentiableAt_gHat X p a)]
  rw [jacobian_hHat, jacobian_gHat, jacRightMulMat_mul_jacLeftMulMat]

/-- Explicit Jacobian matrix for $\widehat{f}(\mathbf{a}) =
\mathrm{unroll}_{\mathrm{row}}(X \cdot \mathrm{roll}_{\mathrm{col}}(\mathbf{a}) \cdot Y)$
(Equations (20)–(21)). -/
theorem jacobian_fHat {m n p q : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin p) (Fin q) ℝ)
    (a : Fin (p * n) → ℝ) :
    jacobian (fHat X Y) a = jacBilinearMat X Y := by
  rw [← hHat_comp_gHat]
  exact jacobian_hHat_comp_gHat X Y a

/-! ### ReLU Derivative and Diagonal Step Jacobian (Equation (29)) -/

/-- For $x > 0$, scalar `relu` has derivative $1 = \mathrm{step}(x)$ (Equation (29)). -/
lemma hasDerivAt_relu_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt relu (step x) x := by
  rw [step_of_pos hx]
  have h_ev : relu =ᶠ[nhds x] id := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact relu_of_pos hy
  exact (hasDerivAt_id x).congr_of_eventuallyEq h_ev

/-- For $x < 0$, scalar `relu` has derivative $0 = \mathrm{step}(x)$ (Equation (29)). -/
lemma hasDerivAt_relu_of_neg {x : ℝ} (hx : x < 0) :
    HasDerivAt relu (step x) x := by
  rw [step_of_nonpos (le_of_lt hx)]
  have h_ev : relu =ᶠ[nhds x] (fun _ ↦ 0) := by
    filter_upwards [eventually_lt_nhds hx] with y hy
    exact relu_of_nonpos (le_of_lt hy)
  exact (hasDerivAt_const x 0).congr_of_eventuallyEq h_ev

/-- At any $x \neq 0$, scalar `relu` has derivative `step x` (Equation (29)). -/
lemma hasDerivAt_relu_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt relu (step x) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact hasDerivAt_relu_of_neg hlt
  · exact hasDerivAt_relu_of_pos hgt

/-- Elementwise ReLU on `Fin d → ℝ` has diagonal Fréchet derivative given by entrywise
multiplication with `step` whenever all coordinates are nonzero (Equation (29)). -/
theorem hasFDerivAt_relu_vec_of_ne_zero {d : ℕ} {z : Fin d → ℝ} (hz : ∀ i, z i ≠ 0) :
    HasFDerivAt (fun v : Fin d → ℝ ↦ fun i ↦ relu (v i))
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (Matrix.diagonal fun i ↦ step (z i)))) z := by
  have hcoord : ∀ i, HasFDerivAt (fun v : Fin d → ℝ ↦ relu (v i))
      ((ContinuousLinearMap.toSpanSingleton ℝ (step (z i))).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)) z := by
    intro i
    exact (hasDerivAt_relu_of_ne_zero (hz i)).hasFDerivAt.comp z
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt
  have hpi := hasFDerivAt_pi.mpr hcoord
  have hlin : ContinuousLinearMap.pi (fun i ↦
      (ContinuousLinearMap.toSpanSingleton ℝ (step (z i))).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)) =
      LinearMap.toContinuousLinearMap
        (Matrix.toLin' (Matrix.diagonal fun i ↦ step (z i))) := by
    ext v i
    simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal, smul_eq_mul, mul_comm]
  rwa [hlin] at hpi

/-- The Jacobian matrix of elementwise ReLU on `Fin d → ℝ` at a point with all nonzero entries is
the diagonal matrix of `step (z i)` (Equation (29)). -/
theorem jacobian_relu_vec_of_ne_zero {d : ℕ} {z : Fin d → ℝ} (hz : ∀ i, z i ≠ 0) :
    jacobian (fun v : Fin d → ℝ ↦ fun i ↦ relu (v i)) z =
      Matrix.diagonal (fun i ↦ step (z i)) := by
  rw [jacobian_def, (hasFDerivAt_relu_vec_of_ne_zero hz).fderiv]
  ext i j
  rw [LinearMap.toMatrix'_apply]
  change (Matrix.diagonal (fun k ↦ step (z k)) *ᵥ Pi.single j 1) i =
    Matrix.diagonal (fun k ↦ step (z k)) i j
  rw [Matrix.mulVec_diagonal, Pi.single_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

end Papers.arxiv_2209_06886
