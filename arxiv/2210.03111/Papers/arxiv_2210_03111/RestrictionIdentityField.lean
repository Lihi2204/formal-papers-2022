module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maali Alkadhem, Misha Feigin,
   "Commutativity equations and their trigonometric solutions", arXiv:2210.03111,
   https://arxiv.org/abs/2210.03111, DOI: https://doi.org/10.1098/rspa.2024.0168. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03111.F4Projections

/-!
# Orthogonal Invariance and Mirror Restriction of the Identity Vector Field (Section 8)

This module formalizes **Lemma 8.1** (`\label{e under orthogonal transformation}`,
`main.tex:2416-2431`), **Proposition 8.2** (`\label{identity of rest F.1}`, `main.tex:2537-2555`),
and the general universal identity-field architecture (`\eqref{e for general root sys}`,
`\eqref{new identity for e}`, `main.tex:2633-2695`) of Maali Alkadhem and Misha Feigin,
*Commutativity equations and their trigonometric solutions* (`arXiv:2210.03111v1`), under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2210.03111».universalDenominator`,
  `Papers.«arxiv-2210.03111».universalIdentityField`,
  `Papers.«arxiv-2210.03111».isIdentityFieldAt_universalIdentityField_of_sum_identity`
- `Papers.«arxiv-2210.03111».isIdentityFieldAt_comp_orthogonal`: Lemma 8.1
  (`\label{e under orthogonal transformation}`, `main.tex:2416-2431`)
- `Papers.«arxiv-2210.03111».isIdentityFieldAt_comp_embedCoord`,
  `Papers.«arxiv-2210.03111».isIdentityFieldAt_restrictedConfig_of_tangent`: Proposition 8.2
  (`\label{identity of rest F.1}`, `main.tex:2537-2555`)
- `Papers.«arxiv-2210.03111».universalIdentityField_restrictedConfig_eq`,
  `Papers.«arxiv-2210.03111».universalIdentityField_f4Pos_mem_orthogonalSubspace`,
  `Papers.«arxiv-2210.03111».isIdentityFieldAt_f4GenSubsystem`
-/

public section

namespace Papers.arxiv_2210_03111

open Filter Topology
open scoped BigOperators Matrix

noncomputable section

/-! ### Universal Identity Field Architecture and Bridge to Metric WDVV -/

section UniversalIdentityArchitecture

/-- Denominator $H(x) = H_0 + \sum_{\alpha \in \mathcal{A}} \bar{c}_\alpha \sin^2(\alpha, x)$ in
Theorem 8.5 (`\eqref{e for general root sys}`, `main.tex:2641`). -/
@[expose]
def universalDenominator {N : ℕ} (H₀ : ℂ) (cBar : (Fin N → ℂ) → ℂ)
    (A : Finset (Fin N → ℂ)) (x : Fin N → ℂ) : ℂ :=
  H₀ + ∑ α ∈ A, cBar α * Complex.sin (stdComplexBilin N α x) ^ 2

@[simp]
theorem universalDenominator_apply {N : ℕ} (H₀ : ℂ) (cBar : (Fin N → ℂ) → ℂ)
    (A : Finset (Fin N → ℂ)) (x : Fin N → ℂ) :
    universalDenominator H₀ cBar A x =
      H₀ + ∑ α ∈ A, cBar α * Complex.sin (stdComplexBilin N α x) ^ 2 := by
  rfl

/-- Universal identity vector field
$e(x) = c_0 H(x)^{-1} \sum_{\alpha \in \mathcal{A}} \bar{c}_\alpha \sin(2(\alpha, x)) \alpha$
(`\eqref{e for general root sys}`, `main.tex:2638`). -/
@[expose]
def universalIdentityField {N : ℕ} (c₀ H₀ : ℂ) (cBar : (Fin N → ℂ) → ℂ)
    (A : Finset (Fin N → ℂ)) (x : Fin N → ℂ) : Fin N → ℂ :=
  (c₀ * (universalDenominator H₀ cBar A x)⁻¹) •
    ∑ α ∈ A, (cBar α * Complex.sin (2 * stdComplexBilin N α x)) • α

@[simp]
theorem universalIdentityField_apply {N : ℕ} (c₀ H₀ : ℂ) (cBar : (Fin N → ℂ) → ℂ)
    (A : Finset (Fin N → ℂ)) (x : Fin N → ℂ) :
    universalIdentityField c₀ H₀ cBar A x =
      (c₀ * (universalDenominator H₀ cBar A x)⁻¹) •
        ∑ α ∈ A, (cBar α * Complex.sin (2 * stdComplexBilin N α x)) • α := by
  rfl

private lemma continuous_sum_finset {X ι M : Type*} [TopologicalSpace X]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → X → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem continuous_universalDenominator {N : ℕ} (H₀ : ℂ) (cBar : (Fin N → ℂ) → ℂ)
    (A : Finset (Fin N → ℂ)) :
    Continuous (universalDenominator H₀ cBar A) := by
  unfold universalDenominator
  refine continuous_const.add (continuous_sum_finset A fun α _ ↦ by
    have hL : Continuous (stdComplexBilin N α) := LinearMap.continuous_of_finiteDimensional _
    exact continuous_const.mul ((Complex.continuous_sin.comp hL).pow 2))

theorem continuousAt_universalIdentityField {N : ℕ} (c₀ H₀ : ℂ) (cBar : (Fin N → ℂ) → ℂ)
    (A : Finset (Fin N → ℂ)) {x : Fin N → ℂ}
    (hH : universalDenominator H₀ cBar A x ≠ 0) :
    ContinuousAt (universalIdentityField c₀ H₀ cBar A) x := by
  unfold universalIdentityField
  have hden : ContinuousAt (fun y ↦ c₀ * (universalDenominator H₀ cBar A y)⁻¹) x :=
    continuousAt_const.mul ((continuous_universalDenominator H₀ cBar A).continuousAt.inv₀ hH)
  have hnum : Continuous (fun y : Fin N → ℂ ↦
      ∑ α ∈ A, (cBar α * Complex.sin (2 * stdComplexBilin N α y)) • α) := by
    refine continuous_sum_finset A fun α _ ↦ ?_
    have hL : Continuous (stdComplexBilin N α) := LinearMap.continuous_of_finiteDimensional _
    exact (continuous_const.mul
      (Complex.continuous_sin.comp (continuous_const.mul hL))).smul continuous_const
  exact hden.smul hnum.continuousAt

/-- Bridge lemma (`main.tex:2682-2687`): whenever identity `\eqref{new identity for e}` holds at
$x \in \mathrm{TrigAnalyticDomain}$ and $c_0 \neq 0$, $H(x) \neq 0$, `universalIdentityField` is
the identity vector field at $x$. -/
theorem isIdentityFieldAt_universalIdentityField_of_sum_identity {N : ℕ}
    {A : Finset (Fin N → ℂ)} {c cBar : (Fin N → ℂ) → ℂ} {c₀ H₀ : ℂ} {x : Fin N → ℂ}
    (hx : x ∈ TrigAnalyticDomain (stdComplexBilin N) A)
    (hc₀ : c₀ ≠ 0) (hH : universalDenominator H₀ cBar A x ≠ 0)
    (hsum : ∀ u v : Fin N → ℂ,
      (∑ α ∈ A, ∑ β ∈ A,
        cBar α * c β * stdComplexBilin N α β * stdComplexBilin N β u * stdComplexBilin N β v *
          Complex.sin (2 * stdComplexBilin N α x) * Complex.cot (stdComplexBilin N β x)) =
        (c₀⁻¹ * universalDenominator H₀ cBar A x) * stdComplexBilin N u v) :
    IsIdentityFieldAt (coordTrigPrepotential A c)
      (universalIdentityField c₀ H₀ cBar A) x := by
  rw [isIdentityFieldAt_iff]
  intro v
  have hdiff : ∀ u : Fin N → ℂ,
      stdComplexBilin N u
        (tangentMul (coordTrigPrepotential A c) x
          (universalIdentityField c₀ H₀ cBar A x) v - v) = 0 := by
    intro u
    rw [map_sub, sub_eq_zero, tangentMul_coordTrigPrepotential A c hx, map_sum]
    have hpair : ∀ β ∈ A,
        stdComplexBilin N β (universalIdentityField c₀ H₀ cBar A x) =
          (c₀ * (universalDenominator H₀ cBar A x)⁻¹) *
            ∑ α ∈ A, cBar α * stdComplexBilin N α β *
              Complex.sin (2 * stdComplexBilin N α x) := by
      intro β _
      rw [universalIdentityField_apply, map_smul, smul_eq_mul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_smul, smul_eq_mul, (stdComplexBilin_isSymm N).eq β α]; ring
    have hterm : (∑ β ∈ A,
        stdComplexBilin N u
          ((c β * stdComplexBilin N β (universalIdentityField c₀ H₀ cBar A x) *
            stdComplexBilin N β v * Complex.cot (stdComplexBilin N β x)) • β)) =
        (c₀ * (universalDenominator H₀ cBar A x)⁻¹) *
          ∑ α ∈ A, ∑ β ∈ A,
            cBar α * c β * stdComplexBilin N α β * stdComplexBilin N β u * stdComplexBilin N β v *
              Complex.sin (2 * stdComplexBilin N α x) * Complex.cot (stdComplexBilin N β x) := by
      calc (∑ β ∈ A,
            stdComplexBilin N u
              ((c β * stdComplexBilin N β (universalIdentityField c₀ H₀ cBar A x) *
                stdComplexBilin N β v * Complex.cot (stdComplexBilin N β x)) • β))
          = ∑ β ∈ A, ∑ α ∈ A,
              (c₀ * (universalDenominator H₀ cBar A x)⁻¹) *
                (cBar α * c β * stdComplexBilin N α β * stdComplexBilin N β u *
                  stdComplexBilin N β v * Complex.sin (2 * stdComplexBilin N α x) *
                  Complex.cot (stdComplexBilin N β x)) := by
            refine Finset.sum_congr rfl fun β hβ ↦ ?_
            rw [map_smul, smul_eq_mul, hpair β hβ, (stdComplexBilin_isSymm N).eq u β]
            have h1 : c β *
                (c₀ * (universalDenominator H₀ cBar A x)⁻¹ *
                  ∑ α ∈ A, cBar α * stdComplexBilin N α β *
                    Complex.sin (2 * stdComplexBilin N α x)) *
                stdComplexBilin N β v * Complex.cot (stdComplexBilin N β x) *
                stdComplexBilin N β u =
                (∑ α ∈ A, cBar α * stdComplexBilin N α β *
                  Complex.sin (2 * stdComplexBilin N α x)) *
                  ((c₀ * (universalDenominator H₀ cBar A x)⁻¹) *
                    (c β * stdComplexBilin N β u * stdComplexBilin N β v *
                      Complex.cot (stdComplexBilin N β x))) := by ring
            rw [h1, Finset.sum_mul]
            exact Finset.sum_congr rfl fun α _ ↦ by ring
        _ = _ := by
            rw [Finset.sum_comm, Finset.mul_sum]
            exact Finset.sum_congr rfl fun α _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hterm, hsum u v]
    field_simp [hc₀, hH]
  exact sub_eq_zero.mp ((stdComplexBilin_nondegenerate N).2 _ hdiff)

/-- Any prepotential $F$ on $\mathbb{C}^{n+1}$ satisfying both the commutativity equations and
`IsIdentityFieldAt F e x` has $\sum_k e^k(x) F_k(x) = I_{n+1}$ and therefore satisfies the metric
WDVV equations `\eqref{WDVV with metric B form}` with metric $B = I_{n+1}$. -/
theorem satisfiesMetricWDVVAt_one_of_commutativity_and_identityField {n : ℕ}
    {F : (Fin (n + 1) → ℂ) → ℂ} {e : (Fin (n + 1) → ℂ) → (Fin (n + 1) → ℂ)}
    {x : Fin (n + 1) → ℂ}
    (hcomm : SatisfiesCommutativityAt F x) (hid : IsIdentityFieldAt F e x) :
    SatisfiesMetricWDVVAt F 1 x ∧
      (∑ k : Fin (n + 1), e x k • thirdDerivMatrix F x k) = 1 := by
  rcases (satisfiesCommutativityAt_iff F x).mp hcomm with ⟨hC3, _⟩
  have hB1 : identityBMatrix F e x = 1 :=
    (identityBMatrix_eq_one_iff_isIdentityFieldAt hC3).mpr hid
  have hlin1 : (∑ k : Fin (n + 1), e x k • thirdDerivMatrix F x k) = 1 := by
    rw [← hB1]
    ext i j
    rw [Matrix.sum_apply, identityBMatrix_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_apply, thirdDerivMatrix_apply, smul_eq_mul,
      thirdPartial_comm₁₃ hC3 k i j, thirdPartial_comm₁₂ hC3 j i k]
  have hdet : IsUnit (∑ k : Fin (n + 1), e x k • thirdDerivMatrix F x k).det := by
    rw [hlin1, Matrix.det_one]
    exact isUnit_one
  have hm := satisfiesMetricWDVVAt_of_commutativity hcomm (e x) hdet
  rw [hlin1] at hm
  exact ⟨hm, hlin1⟩

end UniversalIdentityArchitecture

/-! ### Lemma 8.1 (`\label{e under orthogonal transformation}`) and Proposition 8.2 -/

section OrthogonalAndRestriction

/-- Transformation of `identityBMatrix` under an orthogonal coordinate change $\widetilde{x} = C x$
(`main.tex:2446-2482`). -/
theorem identityBMatrix_comp_orthogonal {N : ℕ} (F : (Fin N → ℂ) → ℂ)
    (e : (Fin N → ℂ) → (Fin N → ℂ)) {C : Matrix (Fin N) (Fin N) ℂ}
    (hCtC : Cᵀ * C = 1) (x : Fin N → ℂ) :
    identityBMatrix (fun y ↦ F (Cᵀ.mulVec y))
        (fun y ↦ C.mulVec (e (Cᵀ.mulVec y))) (C.mulVec x) =
      C * identityBMatrix F e x * Cᵀ := by
  have hCt_det : IsUnit Cᵀ.det :=
    isUnit_iff_exists_inv.mpr ⟨C.det, by rw [← Matrix.det_mul, hCtC, Matrix.det_one]⟩
  have hx_inv : Cᵀ.mulVec (C.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, hCtC, Matrix.one_mulVec]
  ext μ ν
  rw [identityBMatrix_apply]
  simp only [thirdPartial_comp_mulVec F hCt_det (C.mulVec x) μ ν, hx_inv,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, identityBMatrix_apply]
  have hlhs : (∑ k : Fin N, (∑ r : Fin N, C k r * e x r) *
      ∑ a : Fin N, ∑ b : Fin N, ∑ d : Fin N,
        C μ a * C ν b * C k d * thirdPartial F x a b d) =
      ∑ a : Fin N, ∑ b : Fin N, ∑ r : Fin N, ∑ d : Fin N,
        C μ a * C ν b * e x r * thirdPartial F x a b d *
          (∑ k : Fin N, C k r * C k d) := by
    calc (∑ k : Fin N, (∑ r : Fin N, C k r * e x r) *
          ∑ a : Fin N, ∑ b : Fin N, ∑ d : Fin N,
            C μ a * C ν b * C k d * thirdPartial F x a b d)
        = ∑ k : Fin N, ∑ r : Fin N, ∑ a : Fin N, ∑ b : Fin N, ∑ d : Fin N,
            C μ a * C ν b * e x r * thirdPartial F x a b d * (C k r * C k d) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ ↦ by ring
      _ = ∑ r : Fin N, ∑ a : Fin N, ∑ b : Fin N, ∑ d : Fin N, ∑ k : Fin N,
            C μ a * C ν b * e x r * thirdPartial F x a b d * (C k r * C k d) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun d _ ↦
              (Finset.mul_sum _ _ _).symm
  have horth : ∀ r d : Fin N, ∑ k : Fin N, C k r * C k d = if r = d then 1 else 0 := by
    intro r d
    have h := congrFun (congrFun hCtC r) d
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  rw [hlhs]
  simp only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hmul_rhs : (C μ a * ∑ k : Fin N, e x k * thirdPartial F x a b k) * C ν b =
      ∑ k : Fin N, C μ a * C ν b * e x k * thirdPartial F x a b k := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  exact hmul_rhs.symm

/-- **Lemma 8.1** (`\label{e under orthogonal transformation}`, `main.tex:2416-2431`): if $F$ is
$C^3$ at $x$, $C \in O(N, \mathbb{C})$, $\widetilde{F}(\widetilde{x}) = F(C^T \widetilde{x})$, and
$\widetilde{e}(\widetilde{x}) = C e(C^T \widetilde{x})$, then $e(F_{ij}) = \delta_{ij}$ at $x$
implies $\widetilde{e}(\widetilde{F}_{\mu\nu}) = \delta_{\mu\nu}$ (and `IsIdentityFieldAt`) at
$\widetilde{x} = C x$. -/
theorem isIdentityFieldAt_comp_orthogonal {N : ℕ} {F : (Fin N → ℂ) → ℂ}
    {e : (Fin N → ℂ) → (Fin N → ℂ)} {C : Matrix (Fin N) (Fin N) ℂ} {x : Fin N → ℂ}
    (hF : ContDiffAt ℂ 3 F x) (hCCt : C * Cᵀ = 1) (hCtC : Cᵀ * C = 1)
    (he : IsIdentityFieldAt F e x) :
    IsIdentityFieldAt (fun y ↦ F (Cᵀ.mulVec y))
        (fun y ↦ C.mulVec (e (Cᵀ.mulVec y))) (C.mulVec x) ∧
      (Matrix.of fun μ ν ↦
        directionalSecondPartial (fun y ↦ F (Cᵀ.mulVec y))
          (fun y ↦ C.mulVec (e (Cᵀ.mulVec y))) (C.mulVec x) μ ν) = 1 := by
  have hx_inv : Cᵀ.mulVec (C.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, hCtC, Matrix.one_mulVec]
  let L : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ) := (Matrix.mulVecLin Cᵀ).toContinuousLinearMap
  have hF_til : ContDiffAt ℂ 3 (fun y ↦ F (Cᵀ.mulVec y)) (C.mulVec x) := by
    have hL : ContDiffAt ℂ 3 L (C.mulVec x) := L.contDiff.contDiffAt
    have hFx : ContDiffAt ℂ 3 F (L (C.mulVec x)) := by
      change ContDiffAt ℂ 3 F (Cᵀ.mulVec (C.mulVec x))
      rwa [hx_inv]
    exact hFx.comp (C.mulVec x) hL
  have hB1 : identityBMatrix F e x = 1 :=
    (identityBMatrix_eq_one_iff_isIdentityFieldAt hF).mpr he
  have hB_til : identityBMatrix (fun y ↦ F (Cᵀ.mulVec y))
      (fun y ↦ C.mulVec (e (Cᵀ.mulVec y))) (C.mulVec x) = 1 := by
    rw [identityBMatrix_comp_orthogonal F e hCtC x, hB1, Matrix.mul_one, hCCt]
  have hid_til : IsIdentityFieldAt (fun y ↦ F (Cᵀ.mulVec y))
      (fun y ↦ C.mulVec (e (Cᵀ.mulVec y))) (C.mulVec x) :=
    (identityBMatrix_eq_one_iff_isIdentityFieldAt hF_til).mp hB_til
  exact ⟨hid_til, (directionalSecondPartial_eq_one_iff_isIdentityFieldAt hF_til).mpr hid_til⟩

/-- **Proposition 8.2 (Smooth $C^3$ Restriction)**: if $F$ is $C^3$ at
$x_0 = \sum_{p=1}^n \xi^p f_p$ for an orthonormal frame $f_1, \dots, f_n$, $e$ is the identity
vector field of $F$ at $x_0$, and $e(x_0) \in \mathrm{span}(f_1, \dots, f_n)$, then
$\widetilde{e}(\zeta) = \pi_f(e(\sum_p \zeta^p f_p))$ is the identity vector field of
$F(\sum_p \zeta^p f_p)$ at $\xi$. -/
theorem isIdentityFieldAt_comp_embedCoord {n N : ℕ} {F : (Fin N → ℂ) → ℂ}
    {e : (Fin N → ℂ) → (Fin N → ℂ)} {f : Fin n → (Fin N → ℂ)} {ξ : Fin n → ℂ}
    (hF : ContDiffAt ℂ 3 F (embedCoord f ξ))
    (hf_orth : IsOrthonormalFrame f)
    (he : IsIdentityFieldAt F e (embedCoord f ξ))
    (he_span : e (embedCoord f ξ) ∈ Submodule.span ℂ (Set.range f)) :
    IsIdentityFieldAt (fun ζ ↦ F (embedCoord f ζ))
        (fun ζ ↦ projCoord f (e (embedCoord f ζ))) ξ ∧
      (Matrix.of fun i j ↦
        directionalSecondPartial (fun ζ ↦ F (embedCoord f ζ))
          (fun ζ ↦ projCoord f (e (embedCoord f ζ))) ξ i j) = 1 := by
  let E_lin : (Fin n → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := embedCoord f
      map_add' := fun a b ↦ by ext i; simp [embedCoord_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by ext i; simp [embedCoord_apply, mul_assoc, Finset.mul_sum] }
  let E : (Fin n → ℂ) →L[ℂ] (Fin N → ℂ) := E_lin.toContinuousLinearMap
  have hF_sub : ContDiffAt ℂ 3 (fun ζ ↦ F (embedCoord f ζ)) ξ :=
    hF.comp ξ E.contDiff.contDiffAt
  have h3rd : ∀ p q r : Fin n,
      thirdPartial (fun ζ ↦ F (embedCoord f ζ)) ξ p q r =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          f p i * f q j * f r k * thirdPartial F (embedCoord f ξ) i j k := by
    intro p q r
    obtain ⟨u, hu, p_ser, hp_ser⟩ := contDiffWithinAt_nat.mp hF.contDiffWithinAt
    rw [Set.insert_eq_of_mem (Set.mem_univ _), nhdsWithin_univ] at hu
    let v := interior u
    have hv_open : IsOpen v := isOpen_interior
    have hxv : E ξ ∈ v := mem_interior_iff_mem_nhds.mpr hu
    have hF_on : ContDiffOn ℂ 3 F v := (hp_ser.mono interior_subset).contDiffOn
    have hfderiv := E.iteratedFDerivWithin_comp_right hF_on hv_open.uniqueDiffOn
      (hv_open.preimage E.continuous).uniqueDiffOn hxv (i := 3) le_rfl
    rw [iteratedFDerivWithin_of_isOpen 3 (hv_open.preimage E.continuous) hxv,
      iteratedFDerivWithin_of_isOpen 3 hv_open hxv] at hfderiv
    rw [thirdPartial_def]
    change iteratedFDeriv ℂ 3 (F ∘ E) ξ ![stdBasisVec p, stdBasisVec q, stdBasisVec r] = _
    rw [hfderiv, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have hE_basis : ∀ s : Fin n, E (stdBasisVec s) = ∑ m : Fin N, f s m • stdBasisVec m := by
      intro s; ext m
      change embedCoord f (stdBasisVec s) m = _
      simp [embedCoord_apply, stdBasisVec_apply]
    let T := (iteratedFDeriv ℂ 3 F (embedCoord f ξ)).toMultilinearMap
    have h0 : (fun s : Fin 3 ↦ E (![stdBasisVec p, stdBasisVec q, stdBasisVec r] s)) =
        Function.update (Function.update (Function.update (0 : Fin 3 → Fin N → ℂ)
          2 (∑ k, f r k • stdBasisVec k)) 1 (∑ j, f q j • stdBasisVec j))
          0 (∑ i, f p i • stdBasisVec i) := by
      ext s; fin_cases s <;> simp [hE_basis]
    have hT : iteratedFDeriv ℂ 3 F (E ξ)
        (fun s ↦ E (![stdBasisVec p, stdBasisVec q, stdBasisVec r] s)) =
        T (Function.update (Function.update (Function.update (0 : Fin 3 → Fin N → ℂ)
          2 (∑ k, f r k • stdBasisVec k)) 1 (∑ j, f q j • stdBasisVec j))
          0 (∑ i, f p i • stdBasisVec i)) := by rw [← h0]; rfl
    rw [hT, T.map_update_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [T.map_update_smul, Function.update_comm (by decide : (1 : Fin 3) ≠ 0),
      T.map_update_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [T.map_update_smul, Function.update_comm (by decide : (2 : Fin 3) ≠ 0),
      Function.update_comm (by decide : (2 : Fin 3) ≠ 1),
      T.map_update_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [T.map_update_smul]
    have htuple : Function.update (Function.update (Function.update (0 : Fin 3 → Fin N → ℂ)
        0 (stdBasisVec i)) 1 (stdBasisVec j)) 2 (stdBasisVec k) =
        ![stdBasisVec i, stdBasisVec j, stdBasisVec k] := by
      ext s; fin_cases s <;> rfl
    rw [htuple]
    simp only [T, ContinuousMultilinearMap.coe_coe, smul_eq_mul, thirdPartial_def, RingHom.id_apply]
    ring
  have hB1 : identityBMatrix F e (embedCoord f ξ) = 1 :=
    (identityBMatrix_eq_one_iff_isIdentityFieldAt hF).mpr he
  have he_rec : embedCoord f (projCoord f (e (embedCoord f ξ))) = e (embedCoord f ξ) :=
    embedCoord_projCoord_of_mem_span hf_orth he_span
  have hB_sub : identityBMatrix (fun ζ ↦ F (embedCoord f ζ))
      (fun ζ ↦ projCoord f (e (embedCoord f ζ))) ξ = 1 := by
    ext p q
    rw [identityBMatrix_apply, Matrix.one_apply]
    simp_rw [h3rd p q]
    have hswap : (∑ r : Fin n, projCoord f (e (embedCoord f ξ)) r *
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          f p i * f q j * f r k * thirdPartial F (embedCoord f ξ) i j k) =
        ∑ i : Fin N, ∑ j : Fin N,
          f p i * f q j *
            (∑ k : Fin N,
              (∑ r : Fin n, projCoord f (e (embedCoord f ξ)) r * f r k) *
                thirdPartial F (embedCoord f ξ) i j k) := by
      calc (∑ r : Fin n, projCoord f (e (embedCoord f ξ)) r *
            ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
              f p i * f q j * f r k * thirdPartial F (embedCoord f ξ) i j k)
          = ∑ r : Fin n, ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
              f p i * f q j *
                ((projCoord f (e (embedCoord f ξ)) r * f r k) *
                  thirdPartial F (embedCoord f ξ) i j k) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ r : Fin n,
              f p i * f q j *
                ((projCoord f (e (embedCoord f ξ)) r * f r k) *
                  thirdPartial F (embedCoord f ξ) i j k) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
    rw [hswap]
    have hk_rec : ∀ k : Fin N,
        (∑ r : Fin n, projCoord f (e (embedCoord f ξ)) r * f r k) =
          e (embedCoord f ξ) k := fun k ↦ by
      simpa [embedCoord_apply] using congrFun he_rec k
    simp only [hk_rec, ← identityBMatrix_apply F e (embedCoord f ξ), hB1, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simpa [stdComplexBilin_apply] using (isOrthonormalFrame_iff f).mp hf_orth p q
  have hid : IsIdentityFieldAt (fun ζ ↦ F (embedCoord f ζ))
      (fun ζ ↦ projCoord f (e (embedCoord f ζ))) ξ :=
    (identityBMatrix_eq_one_iff_isIdentityFieldAt hF_sub).mp hB_sub
  exact ⟨hid, (directionalSecondPartial_eq_one_iff_isIdentityFieldAt hF_sub).mpr hid⟩

/-- **Proposition 8.2 (`\label{identity of rest F.1}`, `main.tex:2537-2555`, Trigonometric Mirror
Restriction)**: if `e` is continuous at $x_0 = \sum_{p=1}^n \xi^p f_p \in W_{\mathcal{B}}$,
tangent to $W_{\mathcal{B}}$ at $x_0$, and satisfies `IsIdentityFieldAt (coordTrigPrepotential A c)
e x` for `TrigAnalyticDomain` points near $x_0$, then $\widetilde{e}(\zeta) = \pi_f(e(\sum_p
\zeta^p f_p))$ satisfies `IsIdentityFieldAt` and $\widetilde{e}((F_{\mathcal{B}})_{ij}) =
\delta_{ij}$ at $\xi \in \mathrm{TrigAnalyticDomain}(\widetilde{\mathcal{A}})$. -/
theorem isIdentityFieldAt_restrictedConfig_of_tangent {n N : ℕ}
    {A B : Finset (Fin N → ℂ)} {f : Fin n → (Fin N → ℂ)} {c : (Fin N → ℂ) → ℂ}
    {e : (Fin N → ℂ) → (Fin N → ℂ)} {ξ : Fin n → ℂ}
    (h0 : ∀ α ∈ A, α ≠ 0) (hBA : B ⊆ A)
    (hf_orth : IsOrthonormalFrame f)
    (hf_span : Submodule.span ℂ (Set.range f) = orthogonalSubspace B)
    (hξ : ξ ∈ TrigAnalyticDomain (stdComplexBilin n) (restrictedConfig A B f))
    (he_cont : ContinuousAt e (embedCoord f ξ))
    (he_tan : e (embedCoord f ξ) ∈ orthogonalSubspace B)
    (he_id : ∀ᶠ x in 𝓝 (embedCoord f ξ) ⊓ 𝓟 (TrigAnalyticDomain (stdComplexBilin N) A),
      IsIdentityFieldAt (coordTrigPrepotential A c) e x) :
    IsIdentityFieldAt
        (coordTrigPrepotential (restrictedConfig A B f) (restrictedMultiplicity A B f c))
        (fun ζ ↦ projCoord f (e (embedCoord f ζ))) ξ ∧
      (Matrix.of fun i j ↦
        directionalSecondPartial
          (coordTrigPrepotential (restrictedConfig A B f) (restrictedMultiplicity A B f c))
          (fun ζ ↦ projCoord f (e (embedCoord f ζ))) ξ i j) = 1 := by
  classical
  let x₀ := embedCoord f ξ
  have hf_in_B : ∀ p : Fin n, f p ∈ orthogonalSubspace B := fun p ↦ by
    rw [← hf_span]; exact Submodule.subset_span ⟨p, rfl⟩
  have hx₀_B : x₀ ∈ orthogonalSubspace B := embedCoord_mem_orthogonalSubspace hf_in_B ξ
  have hx₀_slit : ∀ α ∈ A \ B,
      1 - Complex.exp (-2 * Complex.I * stdComplexBilin N α x₀) ∈ Complex.slitPlane :=
    (mem_trigAnalyticDomain_restrictedConfig_iff A B f ξ).mp hξ
  have hx₀_reg : ∀ α ∈ A \ B, Complex.sin (stdComplexBilin N α x₀) ≠ 0 := fun α hα ↦ by
    have hm : x₀ ∈ TrigAnalyticDomain (stdComplexBilin N) (A \ B) :=
      mem_trigAnalyticDomain.mpr hx₀_slit
    exact mem_trigRegDomain.mp (trigAnalyticDomain_subset_trigRegDomain _ _ hm) α hα
  obtain ⟨η, hη_re⟩ := exists_forall_re_stdComplexBilin_ne_zero
    (A := B) (fun β hβ ↦ h0 β (hBA hβ))
  let x_t : ℝ → Fin N → ℂ := fun t ↦ x₀ + (t : ℂ) • η
  have hx_t_cont : Continuous x_t := by dsimp [x_t]; fun_prop
  have hx_t_lim : Tendsto x_t (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
    have hx0_eq : x_t 0 = x₀ := by simp [x_t]
    exact tendsto_nhdsWithin_of_tendsto_nhds (hx0_eq ▸ hx_t_cont.continuousAt.tendsto)
  have hev_dom : ∀ᶠ t : ℝ in 𝓝[>] 0, x_t t ∈ TrigAnalyticDomain (stdComplexBilin N) A := by
    have hAB_ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ α ∈ A \ B,
        1 - Complex.exp (-2 * Complex.I * stdComplexBilin N α (x_t t)) ∈ Complex.slitPlane :=
      (Filter.eventually_all_finset (A \ B)).mpr fun α hα ↦ by
        have hc : Continuous (fun t : ℝ ↦
            1 - Complex.exp (-2 * Complex.I * stdComplexBilin N α (x_t t))) := by
          have hL : Continuous (stdComplexBilin N α) :=
            LinearMap.continuous_of_finiteDimensional _
          fun_prop
        exact (Complex.isOpen_slitPlane.preimage hc).mem_nhds (by simpa [x_t] using hx₀_slit α hα)
    have hB_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ β ∈ B,
        1 - Complex.exp (-2 * Complex.I * stdComplexBilin N β (x_t t)) ∈ Complex.slitPlane :=
      (Filter.eventually_all_finset B).mpr fun β hβ ↦ by
        have hpos : 0 < Real.pi / (2 * |(stdComplexBilin N β η).re|) :=
          div_pos Real.pi_pos (mul_pos two_pos (abs_pos.mpr (hη_re β hβ)))
        filter_upwards [Ioo_mem_nhdsGT hpos] with t ⟨ht0, httop⟩
        rw [Complex.mem_slitPlane_iff]
        right
        have harg : -2 * Complex.I * stdComplexBilin N β (x_t t) =
            -2 * Complex.I * (t : ℂ) * stdComplexBilin N β η := by
          simp only [x_t, map_add, map_smul, mem_orthogonalSubspace.mp hx₀_B β hβ, zero_add,
            smul_eq_mul]; ring
        rw [harg]
        intro him0
        have hexp_im :
            (Complex.exp (-2 * Complex.I * (t : ℂ) * stdComplexBilin N β η)).im = 0 := by
          have h1 : (1 - Complex.exp (-2 * Complex.I * (t : ℂ) * stdComplexBilin N β η)).im =
              -(Complex.exp (-2 * Complex.I * (t : ℂ) * stdComplexBilin N β η)).im := by simp
          linarith
        rw [Complex.exp_im, mul_eq_zero] at hexp_im
        rcases Real.sin_eq_zero_iff.mp (hexp_im.resolve_left (Real.exp_ne_zero _)) with ⟨k, hk⟩
        have him_val : (-2 * Complex.I * (t : ℂ) * stdComplexBilin N β η).im =
            -(2 * t * (stdComplexBilin N β η).re) := by
          have h2 : -2 * Complex.I * (t : ℂ) * stdComplexBilin N β η =
              -((2 * t : ℝ) : ℂ) * (Complex.I * stdComplexBilin N β η) := by push_cast; ring
          rw [h2]; simp
        rw [him_val] at hk
        have habs_lt : |-(2 * t * (stdComplexBilin N β η).re)| < Real.pi := by
          rw [abs_neg, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos ht0]
          have hmul := (lt_div_iff₀ (mul_pos two_pos (abs_pos.mpr (hη_re β hβ)))).mp httop
          linarith
        by_cases hk0 : k = 0
        · rw [hk0, Int.cast_zero, zero_mul] at hk
          exact mul_ne_zero (mul_ne_zero two_ne_zero ht0.ne') (hη_re β hβ) (by linarith)
        · have hge1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
          have habs_ge : Real.pi ≤ |(k : ℝ) * Real.pi| := by
            rw [abs_mul, abs_of_pos Real.pi_pos]
            exact le_mul_of_one_le_left Real.pi_pos.le hge1
          rw [hk] at habs_ge
          linarith
    filter_upwards [nhdsWithin_le_nhds hAB_ev, hB_ev] with t h1 h2
    refine mem_trigAnalyticDomain.mpr fun α hα ↦ ?_
    by_cases hαB : α ∈ B
    · exact h2 α hαB
    · exact h1 α (Finset.mem_sdiff.mpr ⟨hα, hαB⟩)
  have hx_t_inf : Tendsto x_t (𝓝[>] 0)
      (𝓝 x₀ ⊓ 𝓟 (TrigAnalyticDomain (stdComplexBilin N) A)) :=
    tendsto_inf.mpr ⟨hx_t_lim, tendsto_principal.mpr hev_dom⟩
  have hev_id : ∀ᶠ t : ℝ in 𝓝[>] 0,
      IsIdentityFieldAt (coordTrigPrepotential A c) e (x_t t) :=
    hx_t_inf.eventually he_id
  have he_lim : Tendsto (fun t : ℝ ↦ e (x_t t)) (𝓝[>] 0) (𝓝 (e x₀)) :=
    he_cont.tendsto.comp hx_t_lim
  let F_til := coordTrigPrepotential (restrictedConfig A B f) (restrictedMultiplicity A B f c)
  have hC3_til : ContDiffAt ℂ 3 F_til ξ := contDiffAt_coordTrigPrepotential _ _ hξ
  have hid_til : IsIdentityFieldAt F_til (fun ζ ↦ projCoord f (e (embedCoord f ζ))) ξ := by
    rw [isIdentityFieldAt_iff]
    intro ξ₁
    let v := embedCoord f ξ₁
    have hvB : v ∈ orthogonalSubspace B := embedCoord_mem_orthogonalSubspace hf_in_B ξ₁
    have hcot_t : ∀ α ∈ A \ B,
        Tendsto (fun t : ℝ ↦ Complex.cot (stdComplexBilin N α (x_t t)))
          (𝓝[>] 0) (𝓝 (Complex.cot (stdComplexBilin N α x₀))) := fun α hα ↦ by
      have hL : Continuous (stdComplexBilin N α) := LinearMap.continuous_of_finiteDimensional _
      have hc : ContinuousAt (fun t : ℝ ↦ Complex.cot (stdComplexBilin N α (x_t t))) 0 := by
        have hfn : (fun t : ℝ ↦ Complex.cot (stdComplexBilin N α (x_t t))) =
            fun t ↦ Complex.cos (stdComplexBilin N α (x_t t)) /
              Complex.sin (stdComplexBilin N α (x_t t)) :=
          funext fun _ ↦ Complex.cot_eq_cos_div_sin _
        rw [hfn]
        exact (Complex.continuous_cos.comp (hL.comp hx_t_cont)).continuousAt.div
          (Complex.continuous_sin.comp (hL.comp hx_t_cont)).continuousAt
          (by simpa [x_t] using hx₀_reg α hα)
      have hx0_eq : Complex.cot (stdComplexBilin N α (x_t 0)) =
          Complex.cot (stdComplexBilin N α x₀) := by simp [x_t]
      exact tendsto_nhdsWithin_of_tendsto_nhds (hx0_eq ▸ hc.tendsto)
    have hsum_lim : Tendsto
        (fun t : ℝ ↦ ∑ α ∈ A \ B,
          (c α * stdComplexBilin N α (e (x_t t)) * stdComplexBilin N α v *
            Complex.cot (stdComplexBilin N α (x_t t))) • α)
        (𝓝[>] 0) (𝓝 (restrictedAmbientMul A B c x₀ (e x₀) v)) := by
      have hval : restrictedAmbientMul A B c x₀ (e x₀) v =
          ∑ α ∈ A \ B,
            (c α * stdComplexBilin N α (e x₀) * stdComplexBilin N α v *
              Complex.cot (stdComplexBilin N α x₀)) • α := by
        rw [restrictedAmbientMul_apply]
      rw [hval]
      refine tendsto_sum_finset (A \ B) fun α hα ↦ ?_
      have hL : Continuous (stdComplexBilin N α) := LinearMap.continuous_of_finiteDimensional _
      exact ((((tendsto_const_nhds.mul ((hL.tendsto (e x₀)).comp he_lim)).mul
        tendsto_const_nhds).mul (hcot_t α hα)).smul_const α)
    have hev_eq_v :
        (fun t : ℝ ↦ ∑ α ∈ A \ B,
          (c α * stdComplexBilin N α (e (x_t t)) * stdComplexBilin N α v *
            Complex.cot (stdComplexBilin N α (x_t t))) • α) =ᶠ[𝓝[>] 0]
        fun _ ↦ v := by
      filter_upwards [hev_dom, hev_id] with t ht hid_t
      rw [← tangentMul_eq_sum_sdiff_of_mem_orthogonalSubspace_right hBA c ht (e (x_t t)) hvB]
      exact (isIdentityFieldAt_iff _ _ _).mp hid_t v
    have hamb_eq : restrictedAmbientMul A B c x₀ (e x₀) v = v :=
      tendsto_nhds_unique hsum_lim (tendsto_const_nhds.congr' hev_eq_v.symm)
    have he_rec : embedCoord f (projCoord f (e x₀)) = e x₀ :=
      embedCoord_projCoord_of_mem_span hf_orth (hf_span.symm ▸ he_tan)
    have hproj := congrArg (projCoord f) hamb_eq
    dsimp only [x₀, v] at he_rec hproj
    rw [← he_rec,
      projCoord_restrictedAmbientMul_eq_tangentMul A B f c hξ (projCoord f (e (embedCoord f ξ))) ξ₁,
      projCoord_embedCoord hf_orth ξ₁] at hproj
    exact hproj
  exact ⟨hid_til, (directionalSecondPartial_eq_one_iff_isIdentityFieldAt hC3_til).mpr hid_til⟩

/-- Restriction of `universalDenominator` to $W_{\mathcal{B}}$ coincides identically with
`universalDenominator` of `(restrictedConfig A B f, restrictedMultiplicity A B f cBar)`
(`main.tex:2694-2695`). -/
theorem universalDenominator_embedCoord_eq {n N : ℕ}
    {A B : Finset (Fin N → ℂ)} (hBA : B ⊆ A) {f : Fin n → (Fin N → ℂ)}
    (hf_in : ∀ p : Fin n, f p ∈ orthogonalSubspace B)
    (H₀ : ℂ) (cBar : (Fin N → ℂ) → ℂ) (ξ : Fin n → ℂ) :
    universalDenominator H₀ cBar A (embedCoord f ξ) =
      universalDenominator H₀ (restrictedMultiplicity A B f cBar) (restrictedConfig A B f) ξ := by
  classical
  have hx₀_B : embedCoord f ξ ∈ orthogonalSubspace B := embedCoord_mem_orthogonalSubspace hf_in ξ
  have hunion : B ∪ (A \ B) = A := Finset.union_sdiff_of_subset hBA
  conv_lhs => rw [universalDenominator_apply, ← hunion, Finset.sum_union Finset.disjoint_sdiff]
  rw [universalDenominator_apply]
  have hB0 : (∑ α ∈ B, cBar α * Complex.sin (stdComplexBilin N α (embedCoord f ξ)) ^ 2) = 0 :=
    Finset.sum_eq_zero fun β hβ ↦ by
      rw [mem_orthogonalSubspace.mp hx₀_B β hβ, Complex.sin_zero, sq, mul_zero, mul_zero]
  rw [hB0, zero_add]
  congr 1
  have hmaps : ∀ α ∈ A \ B, projCoord f α ∈ (A \ B).image (projCoord f) :=
    fun α hα ↦ Finset.mem_image_of_mem _ hα
  have hcfg : restrictedConfig A B f = (A \ B).image (projCoord f) := by
    dsimp [restrictedConfig_def]
  simp_rw [stdComplexBilin_embedCoord]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← hcfg]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hmc : restrictedMultiplicity A B f cBar γ =
      ∑ α ∈ A \ B with projCoord f α = γ, cBar α := by dsimp [restrictedMultiplicity_def]
  rw [hmc, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α hα ↦ by rw [(Finset.mem_filter.mp hα).2]

/-- Restriction of `universalIdentityField` via `projCoord f` coincides identically with
`universalIdentityField` of `(restrictedConfig A B f, restrictedMultiplicity A B f cBar)`
(`main.tex:2694-2695`). -/
theorem universalIdentityField_restrictedConfig_eq {n N : ℕ}
    {A B : Finset (Fin N → ℂ)} (hBA : B ⊆ A) {f : Fin n → (Fin N → ℂ)}
    (hf_in : ∀ p : Fin n, f p ∈ orthogonalSubspace B)
    (c₀ H₀ : ℂ) (cBar : (Fin N → ℂ) → ℂ) (ξ : Fin n → ℂ) :
    projCoord f (universalIdentityField c₀ H₀ cBar A (embedCoord f ξ)) =
      universalIdentityField c₀ H₀ (restrictedMultiplicity A B f cBar)
        (restrictedConfig A B f) ξ := by
  classical
  have hx₀_B : embedCoord f ξ ∈ orthogonalSubspace B := embedCoord_mem_orthogonalSubspace hf_in ξ
  have hunion : B ∪ (A \ B) = A := Finset.union_sdiff_of_subset hBA
  rw [universalIdentityField_apply, universalIdentityField_apply,
    universalDenominator_embedCoord_eq hBA hf_in H₀ cBar ξ]
  ext p
  rw [projCoord_apply, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, Finset.sum_apply]
  congr 1
  conv_lhs => rw [← hunion, Finset.sum_union Finset.disjoint_sdiff, map_add]
  have hB0 : stdComplexBilin N
      (∑ α ∈ B, (cBar α * Complex.sin (2 * stdComplexBilin N α (embedCoord f ξ))) • α)
      (f p) = 0 := by
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun β hβ ↦ by
      rw [mem_orthogonalSubspace.mp hx₀_B β hβ, mul_zero, Complex.sin_zero, mul_zero,
        zero_smul, map_zero, LinearMap.zero_apply]
  rw [LinearMap.add_apply, hB0, zero_add, map_sum, LinearMap.sum_apply]
  have hmaps : ∀ α ∈ A \ B, projCoord f α ∈ (A \ B).image (projCoord f) :=
    fun α hα ↦ Finset.mem_image_of_mem _ hα
  have hcfg : restrictedConfig A B f = (A \ B).image (projCoord f) := by
    dsimp [restrictedConfig_def]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, stdComplexBilin_embedCoord,
    ← projCoord_apply f _ p, Pi.smul_apply]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← hcfg]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hmc : restrictedMultiplicity A B f cBar γ =
      ∑ α ∈ A \ B with projCoord f α = γ, cBar α := by dsimp [restrictedMultiplicity_def]
  rw [hmc, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α hα ↦ by rw [(Finset.mem_filter.mp hα).2]

private lemma f4SimpleQuadList_subset_f4PosList :
    ∀ b ∈ f4SimpleQuadList, b ∈ f4PosList := by decide

private lemma f4ReflectQuad_ne_self_of_simple :
    ∀ b ∈ f4SimpleQuadList, ∀ t ∈ f4PosList, t ≠ b → f4ReflectQuad b t ≠ b := by decide

/-- Mirror-tangency of `universalIdentityField` on $F_4^+$ along any subsystem generated by simple
roots (`main.tex:2619-2620, 2692`): for every $x \in W_{\mathcal{B}_S}$,
`universalIdentityField c₀ H₀ (f4Multiplicity qBar rBar) f4PosConfig x ∈ orthogonalSubspace
(f4GenSubsystem S)`. -/
theorem universalIdentityField_f4Pos_mem_orthogonalSubspace {S : Finset (Fin 4 → ℂ)}
    (hS_simple : ∀ β ∈ S, ∃ b ∈ f4SimpleQuadList, f4TupleVec b = β)
    (c₀ H₀ qBar rBar : ℂ) {x : Fin 4 → ℂ}
    (hx : x ∈ orthogonalSubspace (f4GenSubsystem S)) :
    universalIdentityField c₀ H₀ (f4Multiplicity qBar rBar) f4PosConfig x ∈
      orthogonalSubspace (f4GenSubsystem S) := by
  have hS_pos : S ⊆ f4PosConfig := by
    intro β hβ
    rcases hS_simple β hβ with ⟨b, hb, rfl⟩
    exact mem_f4PosConfig_iff.mpr ⟨b, f4SimpleQuadList_subset_f4PosList b hb, rfl⟩
  rw [orthogonalSubspace_f4GenSubsystem hS_pos] at hx ⊢
  rw [mem_orthogonalSubspace]
  intro β hβS
  rcases hS_simple β hβS with ⟨b, hb_sim, rfl⟩
  have hb_pos : b ∈ f4PosList := f4SimpleQuadList_subset_f4PosList b hb_sim
  have hb_full : b ∈ f4FullList := List.mem_append_left _ hb_pos
  have hbx0 : stdComplexBilin 4 (f4TupleVec b) x = 0 := mem_orthogonalSubspace.mp hx _ hβS
  rw [universalIdentityField_apply, map_smul, smul_eq_mul, map_sum]
  suffices hsum0 : (∑ α ∈ f4PosConfig,
      stdComplexBilin 4 (f4TupleVec b)
        ((f4Multiplicity qBar rBar α * Complex.sin (2 * stdComplexBilin 4 α x)) • α)) = 0 by
    rw [hsum0, mul_zero]
  classical
  have hb_cfg : f4TupleVec b ∈ f4PosConfig := mem_f4PosConfig_iff.mpr ⟨b, hb_pos, rfl⟩
  rw [← Finset.add_sum_erase _ _ hb_cfg]
  have hself : stdComplexBilin 4 (f4TupleVec b)
      ((f4Multiplicity qBar rBar (f4TupleVec b) *
        Complex.sin (2 * stdComplexBilin 4 (f4TupleVec b) x)) • f4TupleVec b) = 0 := by
    rw [hbx0, mul_zero, Complex.sin_zero, mul_zero, zero_smul, map_zero]
  rw [hself, zero_add]
  let E := f4PosConfig.erase (f4TupleVec b)
  let term : (Fin 4 → ℂ) → ℂ := fun α ↦
    stdComplexBilin 4 (f4TupleVec b)
      ((f4Multiplicity qBar rBar α * Complex.sin (2 * stdComplexBilin 4 α x)) • α)
  let s_b : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun α ↦
    α - (2 * stdComplexBilin 4 (f4TupleVec b) α /
      stdComplexBilin 4 (f4TupleVec b) (f4TupleVec b)) • f4TupleVec b
  have hs_tuple : ∀ t ∈ f4FullList, s_b (f4TupleVec t) = f4TupleVec (f4ReflectQuad b t) := by
    intro t ht
    have hdiv := f4ReflectCoeff_spec b hb_full t ht
    have hrat : 2 * stdComplexBilin 4 (f4TupleVec b) (f4TupleVec t) /
        stdComplexBilin 4 (f4TupleVec b) (f4TupleVec b) = (f4ReflectCoeff b t : ℂ) := by
      rw [stdComplexBilin_f4TupleVec, stdComplexBilin_f4TupleVec]
      have hpos : (quadDot b b : ℂ) ≠ 0 :=
        Int.cast_ne_zero.mpr (quadDot_self_pos b hb_full).ne'
      have hdiv_c : (2 : ℂ) * (quadDot b t : ℂ) =
          (f4ReflectCoeff b t : ℂ) * (quadDot b b : ℂ) := by exact_mod_cast hdiv
      field_simp [hpos]
      linear_combination hdiv_c
    dsimp only [s_b, f4ReflectQuad_def]
    rw [hrat, f4TupleVec_sub_zsmul, Int.cast_smul_eq_zsmul]
  have hs_inv : ∀ α ∈ E, s_b (s_b α) = α := by
    intro α hα
    rcases mem_f4PosConfig_iff.mp (Finset.mem_erase.mp hα).2 with ⟨t, ht, rfl⟩
    have htf : t ∈ f4FullList := List.mem_append_left _ ht
    have hp := f4ReflectQuad_props b hb_full t htf
    rw [hs_tuple t htf, hs_tuple _ hp.1, hp.2.1]
  have hs_mem : ∀ α ∈ E, s_b α ∈ E := by
    intro α hα
    rcases Finset.mem_erase.mp hα with ⟨hne, hα_pos⟩
    rcases mem_f4PosConfig_iff.mp hα_pos with ⟨t, ht, rfl⟩
    have htb : t ≠ b := fun h ↦ hne (h ▸ rfl)
    have htf : t ∈ f4FullList := List.mem_append_left _ ht
    rw [hs_tuple t htf]
    have href_pos : f4ReflectQuad b t ∈ f4PosList :=
      f4ReflectQuad_mem_f4PosList_of_simple b hb_sim t ht htb
    have href_ne_b : f4ReflectQuad b t ≠ b :=
      f4ReflectQuad_ne_self_of_simple b hb_sim t ht htb
    exact Finset.mem_erase.mpr ⟨fun h ↦ href_ne_b (f4TupleVec_injective h),
      mem_f4PosConfig_iff.mpr ⟨_, href_pos, rfl⟩⟩
  have hterm_neg : ∀ α ∈ E, term (s_b α) = -term α := by
    intro α hα
    rcases mem_f4PosConfig_iff.mp (Finset.mem_erase.mp hα).2 with ⟨t, ht, rfl⟩
    have htf : t ∈ f4FullList := List.mem_append_left _ ht
    have hp := f4ReflectQuad_props b hb_full t htf
    rw [hs_tuple t htf]
    have hmult : f4Multiplicity qBar rBar (f4TupleVec (f4ReflectQuad b t)) =
        f4Multiplicity qBar rBar (f4TupleVec t) := by
      rcases hp.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [f4Multiplicity_short h2, f4Multiplicity_short h1]
      · rw [f4Multiplicity_long h2, f4Multiplicity_long h1]
    have hx_eq : stdComplexBilin 4 (f4TupleVec (f4ReflectQuad b t)) x =
        stdComplexBilin 4 (f4TupleVec t) x := by
      have hsub := f4TupleVec_sub_zsmul t b (f4ReflectCoeff b t)
      change f4TupleVec (f4ReflectQuad b t) = _ at hsub
      rw [hsub, ← Int.cast_smul_eq_zsmul ℂ, map_sub, LinearMap.sub_apply, map_smul,
        LinearMap.smul_apply, hbx0, smul_zero, sub_zero]
    have hdot_neg : stdComplexBilin 4 (f4TupleVec b) (f4TupleVec (f4ReflectQuad b t)) =
        -stdComplexBilin 4 (f4TupleVec b) (f4TupleVec t) := by
      rw [stdComplexBilin_f4TupleVec, stdComplexBilin_f4TupleVec, hp.2.2.1]
      push_cast; ring
    dsimp only [term]
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hmult, hx_eq, hdot_neg]
    ring
  have hbij : ∑ α ∈ E, term (s_b α) = ∑ α ∈ E, term α :=
    Finset.sum_bij (fun α _ ↦ s_b α) hs_mem
      (fun α₁ h₁ α₂ h₂ heq ↦ by rw [← hs_inv α₁ h₁, heq, hs_inv α₂ h₂])
      (fun α hα ↦ ⟨s_b α, hs_mem α hα, hs_inv α hα⟩)
      (fun _ _ ↦ rfl)
  have hneg : ∑ α ∈ E, term α = -(∑ α ∈ E, term α) := by
    conv_lhs => rw [← hbij, Finset.sum_congr rfl hterm_neg, Finset.sum_neg_distrib]
  change ∑ α ∈ E, term α = 0
  linear_combination (1 / 2 : ℂ) * hneg

/-- General identity-field propagation to any simple-root projection of $F_4^+$
(`main.tex:2619-2620, 2689-2695`). -/
theorem isIdentityFieldAt_f4GenSubsystem {n : ℕ} {S : Finset (Fin 4 → ℂ)}
    {f : Fin n → (Fin 4 → ℂ)} {q r c₀ H₀ qBar rBar : ℂ} {ξ : Fin n → ℂ}
    (hS_simple : ∀ β ∈ S, ∃ b ∈ f4SimpleQuadList, f4TupleVec b = β)
    (hf_orth : IsOrthonormalFrame f)
    (hf_span : Submodule.span ℂ (Set.range f) = orthogonalSubspace (f4GenSubsystem S))
    (hid_F4 : ∀ x ∈ TrigAnalyticDomain (stdComplexBilin 4) f4PosConfig,
      universalDenominator H₀ (f4Multiplicity qBar rBar) f4PosConfig x ≠ 0 →
        IsIdentityFieldAt (coordTrigPrepotential f4PosConfig (f4Multiplicity q r))
          (universalIdentityField c₀ H₀ (f4Multiplicity qBar rBar) f4PosConfig) x)
    (hξ : ξ ∈ TrigAnalyticDomain (stdComplexBilin n)
      (restrictedConfig f4PosConfig (f4GenSubsystem S) f))
    (hH_ξ : universalDenominator H₀
      (restrictedMultiplicity f4PosConfig (f4GenSubsystem S) f (f4Multiplicity qBar rBar))
      (restrictedConfig f4PosConfig (f4GenSubsystem S) f) ξ ≠ 0) :
    IsIdentityFieldAt
      (coordTrigPrepotential (restrictedConfig f4PosConfig (f4GenSubsystem S) f)
        (restrictedMultiplicity f4PosConfig (f4GenSubsystem S) f (f4Multiplicity q r)))
      (universalIdentityField c₀ H₀
        (restrictedMultiplicity f4PosConfig (f4GenSubsystem S) f (f4Multiplicity qBar rBar))
        (restrictedConfig f4PosConfig (f4GenSubsystem S) f)) ξ := by
  have hBA : f4GenSubsystem S ⊆ f4PosConfig :=
    fun _ hβ ↦ (mem_subsystemOfSubspace.mp hβ).1
  have hf_in : ∀ p : Fin n, f p ∈ orthogonalSubspace (f4GenSubsystem S) := fun p ↦ by
    rw [← hf_span]; exact Submodule.subset_span ⟨p, rfl⟩
  have hH_x₀ :
      universalDenominator H₀ (f4Multiplicity qBar rBar) f4PosConfig (embedCoord f ξ) ≠ 0 := by
    rwa [universalDenominator_embedCoord_eq hBA hf_in H₀ _ ξ]
  have he_cont :=
    continuousAt_universalIdentityField c₀ H₀ (f4Multiplicity qBar rBar) f4PosConfig hH_x₀
  have he_tan := universalIdentityField_f4Pos_mem_orthogonalSubspace hS_simple c₀ H₀ qBar rBar
    (embedCoord_mem_orthogonalSubspace hf_in ξ)
  have hev_H : ∀ᶠ x in 𝓝 (embedCoord f ξ),
      universalDenominator H₀ (f4Multiplicity qBar rBar) f4PosConfig x ≠ 0 :=
    (continuous_universalDenominator H₀ (f4Multiplicity qBar rBar) f4PosConfig
      ).continuousAt.eventually_ne hH_x₀
  have he_id :
      ∀ᶠ x in 𝓝 (embedCoord f ξ) ⊓ 𝓟 (TrigAnalyticDomain (stdComplexBilin 4) f4PosConfig),
        IsIdentityFieldAt (coordTrigPrepotential f4PosConfig (f4Multiplicity q r))
          (universalIdentityField c₀ H₀ (f4Multiplicity qBar rBar) f4PosConfig) x := by
    filter_upwards [Filter.mem_inf_of_left hev_H,
      Filter.mem_inf_of_right (Filter.mem_principal_self _)] with x hHx hxA
    exact hid_F4 x hxA hHx
  have hres := (isIdentityFieldAt_restrictedConfig_of_tangent ne_zero_of_mem_f4PosConfig hBA
    hf_orth hf_span hξ he_cont he_tan he_id).1
  have hfun_eq : (fun ζ ↦ projCoord f
      (universalIdentityField c₀ H₀ (f4Multiplicity qBar rBar) f4PosConfig (embedCoord f ζ))) =
      universalIdentityField c₀ H₀
        (restrictedMultiplicity f4PosConfig (f4GenSubsystem S) f (f4Multiplicity qBar rBar))
        (restrictedConfig f4PosConfig (f4GenSubsystem S) f) :=
    funext fun ζ ↦ universalIdentityField_restrictedConfig_eq hBA hf_in c₀ H₀ _ ζ
  rwa [hfun_eq] at hres

/-- Any real angle $\theta \in \mathbb{R}$ with $\sin \theta \neq 0$ satisfies
$1 - e^{-2 i \theta} \in \mathrm{slitPlane}$. -/
theorem one_sub_exp_neg_two_I_ofReal_mem_slitPlane_of_sin_ne_zero {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) :
    1 - Complex.exp (-2 * Complex.I * (θ : ℂ)) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hexp : -2 * Complex.I * (θ : ℂ) = ((-2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_mul_I]
  have hre : (1 - (Complex.cos ((-2 * θ : ℝ)) + Complex.sin ((-2 * θ : ℝ)) * Complex.I)).re =
      1 - Real.cos (2 * θ) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_zero, add_zero]
    rw [show -2 * θ = -(2 * θ) by ring, Real.cos_neg]
  rw [hre]
  have hcos : 1 - Real.cos (2 * θ) = 2 * Real.sin θ ^ 2 := by
    rw [show 2 * θ = θ + θ by ring, Real.cos_add, ← sq, ← sq]
    linear_combination -Real.sin_sq_add_cos_sq θ
  rw [hcos]
  exact mul_pos two_pos (sq_pos_of_ne_zero hsin)

/-- General perturbation existence lemma: if $0 \notin \mathcal{A}$, $H$ is continuous at `xStar`
with $H(x_*) \neq 0$, and every $(\alpha, x_*)$ for $\alpha \in \mathcal{A}$ has zero imaginary
part, then there exists $x \in \mathrm{TrigAnalyticDomain}(\mathcal{A})$ with $H(x) \neq 0$. -/
theorem exists_mem_trigAnalyticDomain_and_ne_zero_of_im_eq_zero {N : ℕ}
    {A : Finset (Fin N → ℂ)} (h0 : ∀ α ∈ A, α ≠ 0)
    {H : (Fin N → ℂ) → ℂ} {xStar : Fin N → ℂ}
    (hH_cont : ContinuousAt H xStar) (hH_ne : H xStar ≠ 0)
    (him : ∀ α ∈ A, (stdComplexBilin N α xStar).im = 0) :
    ∃ x ∈ TrigAnalyticDomain (stdComplexBilin N) A, H x ≠ 0 := by
  obtain ⟨η, hη⟩ := exists_forall_re_stdComplexBilin_ne_zero h0
  let ray : ℝ → Fin N → ℂ := fun t ↦ xStar + (t : ℂ) • η
  have hray_cont : Continuous ray := by dsimp [ray]; fun_prop
  have hray0 : ray 0 = xStar := by simp [ray]
  have hev_H : ∀ᶠ t : ℝ in 𝓝[>] 0, H (ray t) ≠ 0 := by
    have hc0 : ContinuousAt (H ∘ ray) 0 := (hray0 ▸ hH_cont).comp hray_cont.continuousAt
    exact nhdsWithin_le_nhds (hc0.eventually_ne (by simpa [Function.comp_apply, hray0] using hH_ne))
  have hev_dom : ∀ᶠ t : ℝ in 𝓝[>] 0, ray t ∈ TrigAnalyticDomain (stdComplexBilin N) A := by
    have hall : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ α ∈ A,
        1 - Complex.exp (-2 * Complex.I * stdComplexBilin N α (ray t)) ∈ Complex.slitPlane :=
      (Filter.eventually_all_finset A).mpr fun α hα ↦ by
        let r₀ : ℝ := (stdComplexBilin N α xStar).re
        have hr₀ : stdComplexBilin N α xStar = (r₀ : ℂ) := by
          apply Complex.ext
          · rfl
          · simpa using him α hα
        by_cases hsin : Real.sin r₀ ≠ 0
        · have hslit0 :
              1 - Complex.exp (-2 * Complex.I * stdComplexBilin N α (ray 0)) ∈
                Complex.slitPlane := by
            rw [hray0, hr₀]
            exact one_sub_exp_neg_two_I_ofReal_mem_slitPlane_of_sin_ne_zero hsin
          have hc : Continuous (fun t : ℝ ↦
              1 - Complex.exp (-2 * Complex.I * stdComplexBilin N α (ray t))) := by
            have hL : Continuous (stdComplexBilin N α) :=
              LinearMap.continuous_of_finiteDimensional _
            fun_prop
          exact nhdsWithin_le_nhds ((Complex.isOpen_slitPlane.preimage hc).mem_nhds hslit0)
        · rw [Classical.not_not] at hsin
          rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
          have hpos : 0 < Real.pi / (2 * |(stdComplexBilin N α η).re|) :=
            div_pos Real.pi_pos (mul_pos two_pos (abs_pos.mpr (hη α hα)))
          filter_upwards [Ioo_mem_nhdsGT hpos] with t ⟨ht0, httop⟩
          rw [Complex.mem_slitPlane_iff]
          right
          have hexp_per :
              Complex.exp (-2 * Complex.I * stdComplexBilin N α (ray t)) =
                Complex.exp (-2 * Complex.I * (t : ℂ) * stdComplexBilin N α η) := by
            have hlin : -2 * Complex.I * stdComplexBilin N α (ray t) =
                -2 * Complex.I * (t : ℂ) * stdComplexBilin N α η +
                  (-k : ℤ) * (2 * Real.pi * Complex.I) := by
              simp only [ray, map_add, map_smul, smul_eq_mul, hr₀, ← hk]
              push_cast; ring
            rw [hlin, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-k), mul_one]
          rw [hexp_per]
          intro him0
          have hexp_im :
              (Complex.exp (-2 * Complex.I * (t : ℂ) * stdComplexBilin N α η)).im = 0 := by
            have h1 : (1 - Complex.exp (-2 * Complex.I * (t : ℂ) * stdComplexBilin N α η)).im =
                -(Complex.exp (-2 * Complex.I * (t : ℂ) * stdComplexBilin N α η)).im := by simp
            linarith
          rw [Complex.exp_im, mul_eq_zero] at hexp_im
          rcases Real.sin_eq_zero_iff.mp (hexp_im.resolve_left (Real.exp_ne_zero _)) with ⟨m, hm⟩
          have him_val : (-2 * Complex.I * (t : ℂ) * stdComplexBilin N α η).im =
              -(2 * t * (stdComplexBilin N α η).re) := by
            have h2 : -2 * Complex.I * (t : ℂ) * stdComplexBilin N α η =
                -((2 * t : ℝ) : ℂ) * (Complex.I * stdComplexBilin N α η) := by push_cast; ring
            rw [h2]; simp
          rw [him_val] at hm
          have habs_lt : |-(2 * t * (stdComplexBilin N α η).re)| < Real.pi := by
            rw [abs_neg, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos ht0]
            have hmul := (lt_div_iff₀ (mul_pos two_pos (abs_pos.mpr (hη α hα)))).mp httop
            linarith
          by_cases hm0 : m = 0
          · rw [hm0, Int.cast_zero, zero_mul] at hm
            exact mul_ne_zero (mul_ne_zero two_ne_zero ht0.ne') (hη α hα) (by linarith)
          · have hge1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
            have habs_ge : Real.pi ≤ |(m : ℝ) * Real.pi| := by
              rw [abs_mul, abs_of_pos Real.pi_pos]
              exact le_mul_of_one_le_left Real.pi_pos.le hge1
            rw [hm] at habs_ge; linarith
    filter_upwards [hall] with t ht using mem_trigAnalyticDomain.mpr ht
  obtain ⟨t, ht_dom, ht_H⟩ := (hev_dom.and hev_H).exists
  exact ⟨ray t, ht_dom, ht_H⟩

end OrthogonalAndRestriction

end

end Papers.arxiv_2210_03111
