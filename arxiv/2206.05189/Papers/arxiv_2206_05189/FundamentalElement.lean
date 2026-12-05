module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Barion, M. J. H. Anthonissen, J. H. M.
   ten Thije Boonkkamp, W. L. IJzerman, "Alternative computation of the Seidel aberration
   coefficients using the Lie algebraic method", arXiv:2206.05189 (v1),
   https://arxiv.org/abs/2206.05189, DOI: https://doi.org/10.1364/JOSAA.465900. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05189.LieOptics

/-!
# Fundamental Refractor Element

Formalizes Section 5 of Barion et al., `arXiv:2206.05189v1`:
- `FundamentalRefractor`: a single rotationally symmetric refractive (or reflective via $n' = -n$)
  surface with object distance $s_{\mathrm{o}}$, image distance $s_{\mathrm{i}}$, refractive
  indices $n, n'$, paraxial curvature parameter $\beta = (2R)^{-1}$, and fourth-order
  asphericity $\delta$ satisfying the Gaussian imaging condition
  $n / s_{\mathrm{o}} + n' / s_{\mathrm{i}} = (n' - n) / R$ (Eq. `\ref{eq::gaussianImaging}`).
- The Gaussian interface matrix factorization (Eqs. `\ref{eq::gaussianInterfaceMatrix3}` and
  `\ref{eq::GaussianInterface}`) into block-diagonal / lower-triangular form
  $\begin{pmatrix} mI & 0 \\ -\mathcal{D}I & m^{-1}I \end{pmatrix} \in \mathrm{Sp}(2, \mathbb{R})$.
- Conjugation of the fourth-order propagation and refraction generators through the Gaussian
  operators (`\ref{eq::modMapping1}`--`\ref{eq::t4}`) and the closed-form formulas for the
  six quartic aberration coefficients $(A^\ast, B^\ast, C^\ast, D^\ast, E^\ast, F^\ast)$ of
  $t_4$ (Eq. `\ref{eq::InterfaceAberrPolyCoeffGENERAL}`).

## Main declarations

- `Papers.arxiv_2206_05189.FundamentalRefractor`: structure bundling the geometric and
  paraxial parameters of a fundamental optical interface.
- `Papers.arxiv_2206_05189.FundamentalRefractor.gaussianMatrix_eq_fromBlocks`: proof of the
  Gaussian interface matrix identity (Eq. `\ref{eq::GaussianInterface}`).
- `Papers.arxiv_2206_05189.FundamentalRefractor.t4Poly`: the reordered fourth-order aberration
  generator $t_4 = -s_{\mathrm{o}}\widetilde{h}_4 + \widetilde{g}_4 - s_{\mathrm{i}}h'_4$
  (Eq. `\ref{eq::t4}`).
- `Papers.arxiv_2206_05189.FundamentalRefractor.t4Poly_eq_rotQuarticPoly`: exact identification
  of the six coefficients $(A^\ast, \ldots, F^\ast)$ of $t_4$
  (Eq. `\ref{eq::InterfaceAberrPolyCoeffGENERAL}`).

## Source correspondence

- `MAIN.tex`, Section 5,
  Eqs. (`\ref{eq::gaussianImaging}`)--(`\ref{eq::InterfaceAberrPolyCoeffGENERAL}`).

## Formalization Notes

- In Eq. (`\ref{eq::transformedPoly}`) (`MAIN.tex:714`), $\widetilde{h}_4$ is printed with
  a prefactor $-s_{\mathrm{o}}$ even though Eqs. (`\ref{eq::modMapping3}`) and (`\ref{eq::t4}`)
  already multiply $\widetilde{h}_4$ by $-s_{\mathrm{o}}$. Omitting the duplicate factor in
  `FundamentalRefractor.h4Tilde` yields
  $t_4 = -s_{\mathrm{o}}\widetilde{h}_4 + \widetilde{g}_4 - s_{\mathrm{i}}h'_4$ matching
  every coefficient of Eq. (`\ref{eq::InterfaceAberrPolyCoeffGENERAL}`).
-/

public section

namespace Papers.arxiv_2206_05189

open MvPolynomial

/-- A fundamental rotationally symmetric refractive element consisting of object-space
propagation by $s_{\mathrm{o}}$ in medium $n$, refraction at $z = \beta\lvert\mathbf{q}\rvert^2 +
\delta(\lvert\mathbf{q}\rvert^2)^2$, and image-space propagation by $s_{\mathrm{i}}$ in medium $n'$
subject to the Gaussian imaging condition $n / s_{\mathrm{o}} + n' / s_{\mathrm{i}} =
2\beta(n' - n)$ (Eq. `\ref{eq::gaussianImaging}`). -/
@[ext]
structure FundamentalRefractor where
  /-- Object-space refractive index $n$. -/
  n : ℝ
  /-- Image-space refractive index $n'$. -/
  n' : ℝ
  /-- Object distance $s_{\mathrm{o}}$. -/
  so : ℝ
  /-- Image distance $s_{\mathrm{i}}$. -/
  si : ℝ
  /-- Paraxial surface curvature parameter $\beta = (2R)^{-1}$. -/
  β : ℝ
  /-- Fourth-order surface asphericity coefficient $\delta$. -/
  δ : ℝ
  /-- Non-vanishing object-space refractive index. -/
  n_ne_zero : n ≠ 0
  /-- Non-vanishing image-space refractive index. -/
  n'_ne_zero : n' ≠ 0
  /-- Non-vanishing object distance. -/
  so_ne_zero : so ≠ 0
  /-- Non-vanishing image distance. -/
  si_ne_zero : si ≠ 0
  /-- Gaussian imaging condition $n / s_{\mathrm{o}} + n' / s_{\mathrm{i}} = 2\beta(n' - n)$
  (Eq. `\ref{eq::gaussianImaging}`). -/
  imaging_cond : n / so + n' / si = 2 * β * (n' - n)

namespace FundamentalRefractor

variable (E : FundamentalRefractor)

/-- Dioptric power $\mathcal{D} = (n' - n)/R = 2\beta(n' - n)$ of the interface. -/
def dioptricPower : ℝ :=
  2 * E.β * (E.n' - E.n)

/-- Lateral paraxial magnification $m = -n s_{\mathrm{i}} / (n' s_{\mathrm{o}})$. -/
noncomputable def magnification : ℝ :=
  -E.n * E.si / (E.n' * E.so)

theorem magnification_def : E.magnification = -E.n * E.si / (E.n' * E.so) := by
  unfold magnification; rfl

theorem magnification_ne_zero : E.magnification ≠ 0 := by
  unfold magnification
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr E.n_ne_zero) E.si_ne_zero)
    (mul_ne_zero E.n'_ne_zero E.so_ne_zero)

theorem inv_magnification : E.magnification⁻¹ = -E.n' * E.so / (E.n * E.si) := by
  unfold magnification
  field_simp [E.n_ne_zero, E.n'_ne_zero, E.so_ne_zero, E.si_ne_zero]

/-- Fundamental identity $1 + (s_{\mathrm{i}}/n') \cdot 2\beta(n - n') = m$ following from the
Gaussian imaging condition (Eq. `\ref{eq::gaussianImaging}`). -/
theorem one_add_si_div_n'_mul_refraction_eq_magnification :
    1 + (E.si / E.n') * (2 * E.β * (E.n - E.n')) = E.magnification := by
  have h := E.imaging_cond
  have hn : E.n ≠ 0 := E.n_ne_zero
  have hn' : E.n' ≠ 0 := E.n'_ne_zero
  have hso : E.so ≠ 0 := E.so_ne_zero
  have hsi : E.si ≠ 0 := E.si_ne_zero
  unfold magnification
  have hrel : 2 * E.β * (E.n - E.n') = -(E.n / E.so + E.n' / E.si) := by linarith
  rw [hrel]
  field_simp [hn, hn', hso, hsi]
  ring

/-- Fundamental identity $1 + (s_{\mathrm{o}}/n) \cdot 2\beta(n - n') = m^{-1}$ following from
the Gaussian imaging condition (Eq. `\ref{eq::gaussianImaging}`). -/
theorem one_add_so_div_n_mul_refraction_eq_inv_magnification :
    1 + (E.so / E.n) * (2 * E.β * (E.n - E.n')) = E.magnification⁻¹ := by
  rw [E.inv_magnification]
  have h := E.imaging_cond
  have hn : E.n ≠ 0 := E.n_ne_zero
  have hn' : E.n' ≠ 0 := E.n'_ne_zero
  have hso : E.so ≠ 0 := E.so_ne_zero
  have hsi : E.si ≠ 0 := E.si_ne_zero
  have hrel : 2 * E.β * (E.n - E.n') = -(E.n / E.so + E.n' / E.si) := by linarith
  rw [hrel]
  field_simp [hn, hn', hso, hsi]
  ring

/-- Fundamental identity $s_{\mathrm{o}}/n + (s_{\mathrm{i}}/n') m^{-1} = 0$ eliminating the
upper-right block of $\mathcal{M}_{\mathrm{G}}$ (Eq. `\ref{eq::GaussianInterface}`). -/
theorem so_div_n_add_si_div_n'_mul_inv_magnification :
    E.so / E.n + (E.si / E.n') * E.magnification⁻¹ = 0 := by
  rw [E.inv_magnification]
  field_simp [E.n_ne_zero, E.n'_ne_zero, E.so_ne_zero, E.si_ne_zero]
  ring

/-- Product of the three Gaussian propagation and refraction matrices for the fundamental
refractor element (Eq. `\ref{eq::gaussianInterfaceMatrix3}`). -/
noncomputable def gaussianMatrix : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  gaussianPropMatrix E.n' E.si * gaussianRefrMatrix E.β E.n E.n' * gaussianPropMatrix E.n E.so

theorem gaussianMatrix_mem_symplecticGroup :
    E.gaussianMatrix ∈ Matrix.symplecticGroup (Fin 2) ℝ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _
      (gaussianPropMatrix_mem_symplecticGroup E.n' E.si)
      (gaussianRefrMatrix_mem_symplecticGroup E.β E.n E.n'))
    (gaussianPropMatrix_mem_symplecticGroup E.n E.so)

/-- Gaussian interface matrix identity (Eq. `\ref{eq::GaussianInterface}`):
$\mathcal{M}_{\mathrm{G}} = \begin{pmatrix} mI & 0 \\ -\mathcal{D}I & m^{-1}I \end{pmatrix}$. -/
theorem gaussianMatrix_eq_fromBlocks :
    E.gaussianMatrix =
      Matrix.fromBlocks (E.magnification • 1) 0
        ((-E.dioptricPower) • 1) (E.magnification⁻¹ • 1) := by
  unfold gaussianMatrix
  rw [gaussianPropMatrix_def, gaussianRefrMatrix_def, gaussianPropMatrix_def]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_smul, smul_smul]
  have hb11 : 1 + (2 * E.β * (E.n - E.n')) * (E.si / E.n') = E.magnification := by
    linarith [E.one_add_si_div_n'_mul_refraction_eq_magnification]
  have hb21 : 2 * E.β * (E.n - E.n') = -E.dioptricPower := by
    unfold dioptricPower; ring
  have hb22 : (E.so / E.n) * (2 * E.β * (E.n - E.n')) + 1 = E.magnification⁻¹ := by
    linarith [E.one_add_so_div_n_mul_refraction_eq_inv_magnification]
  have hb12 : (E.so / E.n) * E.magnification + E.si / E.n' = 0 := by
    calc
      (E.so / E.n) * E.magnification + E.si / E.n'
          = E.magnification * (E.so / E.n + (E.si / E.n') * E.magnification⁻¹) := by
            field_simp [E.magnification_ne_zero]
      _ = 0 := by rw [E.so_div_n_add_si_div_n'_mul_inv_magnification, mul_zero]
  congr 1
  · conv_lhs => arg 1; rw [← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ)]
    rw [← add_smul, hb11]
  · conv_lhs =>
      arg 1; arg 2; arg 1; rw [← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ)]
    rw [← add_smul, hb11, smul_smul, ← add_smul, hb12, zero_smul]
  · rw [hb21]
  · conv_lhs => arg 2; rw [← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ)]
    rw [← add_smul, hb22]

/-- Polynomial substitution action of $\exp(d [h'_2, \cdot])$ on `OpticsPoly`, sending
$\mathbf{q} \mapsto \mathbf{q} - (d / n')\mathbf{p}$ and $\mathbf{p} \mapsto \mathbf{p}$
(Eq. `\ref{eq::jumpingIntoArgs}`). -/
noncomputable def propConjAlgHom (n' d : ℝ) : OpticsPoly →ₐ[ℝ] OpticsPoly :=
  aeval (fun w ↦ match w with
    | Sum.inl j => lieExpTrunc (Fin 2) ℝ 1 (d • freePropGen2 n') (qCoord j)
    | Sum.inr j => lieExpTrunc (Fin 2) ℝ 1 (d • freePropGen2 n') (pCoord j))

/-- Polynomial substitution action of $\exp(-[g_2, \cdot])$ on `OpticsPoly`, sending
$\mathbf{q} \mapsto \mathbf{q}$ and $\mathbf{p} \mapsto \mathbf{p} - 2\beta(n - n')\mathbf{q}$. -/
noncomputable def refrInvConjAlgHom (β n n' : ℝ) : OpticsPoly →ₐ[ℝ] OpticsPoly :=
  aeval (fun w ↦ match w with
    | Sum.inl j => lieExpTrunc (Fin 2) ℝ 1 (-gaussRefrGen β n n') (qCoord j)
    | Sum.inr j => lieExpTrunc (Fin 2) ℝ 1 (-gaussRefrGen β n n') (pCoord j))

/-- Conjugated fourth-order object-space propagation polynomial
$\widetilde{h}_4 = \exp(s_{\mathrm{i}}[h'_2, \cdot])\exp(-[g_2, \cdot]) h_4$
(Eqs. `\ref{eq::modMapping3}` and `\ref{eq::transformedPoly}`). -/
noncomputable def h4Tilde : OpticsPoly :=
  propConjAlgHom E.n' E.si (refrInvConjAlgHom E.β E.n E.n' (freePropGen4 E.n))

/-- Conjugated fourth-order refraction polynomial
$\widetilde{g}_4 = \exp(s_{\mathrm{i}}[h'_2, \cdot]) g_4$
(Eqs. `\ref{eq::modMapping3}` and `\ref{eq::transformedPoly}`). -/
noncomputable def g4Tilde : OpticsPoly :=
  propConjAlgHom E.n' E.si (refrQuarticPoly E.n E.n' E.β E.δ)

/-- Combined fourth-order aberration generator
$t_4 = -s_{\mathrm{o}}\widetilde{h}_4 + \widetilde{g}_4 - s_{\mathrm{i}}h'_4$
for the fundamental refractor element (Eq. `\ref{eq::t4}`). -/
noncomputable def t4Poly : OpticsPoly :=
  C (-E.so) * E.h4Tilde + E.g4Tilde + C (-E.si) * freePropGen4 E.n'

/-- Closed-form fourth-order coefficient $A^\ast$ of $t_4$
(Eq. `\ref{eq::InterfaceAberrPolyCoeffGENERAL}`, line 1). -/
noncomputable def coeffA : ℝ :=
  let D := ((E.β / 2) * (1 / E.n' - 1 / E.n));
  let E_ := (2 * E.β ^ 2 * (1 - E.n' / E.n));
  let F := (E.δ * (E.n - E.n') - 2 * E.β ^ 3 * (E.n - E.n') ^ 2 / E.n);
  -E.so / (8 * E.n ^ 3) * E.magnification ^ 4 +
    (E.si ^ 2 / E.n' ^ 2) * D -
    (E.si ^ 3 / E.n' ^ 3) * E_ +
    (E.si ^ 4 / E.n' ^ 4) * F -
    E.si / (8 * E.n' ^ 3)

/-- Closed-form fourth-order coefficient $B^\ast$ of $t_4$
(Eq. `\ref{eq::InterfaceAberrPolyCoeffGENERAL}`, line 2). -/
noncomputable def coeffB : ℝ :=
  let D := ((E.β / 2) * (1 / E.n' - 1 / E.n));
  let E_ := (2 * E.β ^ 2 * (1 - E.n' / E.n));
  let F := (E.δ * (E.n - E.n') - 2 * E.β ^ 3 * (E.n - E.n') ^ 2 / E.n);
  -E.so * E.dioptricPower / (2 * E.n ^ 3) * E.magnification ^ 3 -
    2 * (E.si / E.n') * D +
    3 * (E.si ^ 2 / E.n' ^ 2) * E_ -
    4 * (E.si ^ 3 / E.n' ^ 3) * F

/-- Closed-form fourth-order coefficient $C^\ast$ of $t_4$
(Eq. `\ref{eq::InterfaceAberrPolyCoeffGENERAL}`, line 3). -/
noncomputable def coeffC : ℝ :=
  let E_ := (2 * E.β ^ 2 * (1 - E.n' / E.n));
  let F := (E.δ * (E.n - E.n') - 2 * E.β ^ 3 * (E.n - E.n') ^ 2 / E.n);
  -E.so * E.dioptricPower ^ 2 / (2 * E.n ^ 3) * E.magnification ^ 2 -
    2 * (E.si / E.n') * E_ +
    4 * (E.si ^ 2 / E.n' ^ 2) * F

/-- Closed-form fourth-order coefficient $D^\ast$ of $t_4$
(Eq. `\ref{eq::InterfaceAberrPolyCoeffGENERAL}`, line 4). -/
noncomputable def coeffD : ℝ :=
  let D := ((E.β / 2) * (1 / E.n' - 1 / E.n));
  let E_ := (2 * E.β ^ 2 * (1 - E.n' / E.n));
  let F := (E.δ * (E.n - E.n') - 2 * E.β ^ 3 * (E.n - E.n') ^ 2 / E.n);
  -E.so * E.dioptricPower ^ 2 / (4 * E.n ^ 3) * E.magnification ^ 2 +
    D -
    (E.si / E.n') * E_ +
    2 * (E.si ^ 2 / E.n' ^ 2) * F

/-- Closed-form fourth-order coefficient $E^\ast$ of $t_4$
(Eq. `\ref{eq::InterfaceAberrPolyCoeffGENERAL}`, line 5). -/
noncomputable def coeffE : ℝ :=
  let E_ := (2 * E.β ^ 2 * (1 - E.n' / E.n));
  let F := (E.δ * (E.n - E.n') - 2 * E.β ^ 3 * (E.n - E.n') ^ 2 / E.n);
  -E.so * E.dioptricPower ^ 3 / (2 * E.n ^ 3) * E.magnification +
    E_ -
    4 * (E.si / E.n') * F

/-- Closed-form fourth-order coefficient $F^\ast$ of $t_4$
(Eq. `\ref{eq::InterfaceAberrPolyCoeffGENERAL}`, line 6). -/
noncomputable def coeffF : ℝ :=
  let F := (E.δ * (E.n - E.n') - 2 * E.β ^ 3 * (E.n - E.n') ^ 2 / E.n);
  -E.so * E.dioptricPower ^ 4 / (8 * E.n ^ 3) + F

private lemma propConjAlgHom_C (n' d r : ℝ) :
    propConjAlgHom n' d (C r) = C r :=
  aeval_C _ r

private lemma refrInvConjAlgHom_C (β n n' r : ℝ) :
    refrInvConjAlgHom β n n' (C r) = C r :=
  aeval_C _ r

private lemma propConjAlgHom_qCoord (n' d : ℝ) (j : Fin 2) :
    propConjAlgHom n' d (qCoord j) = qCoord j - C (d / n') * pCoord j := by
  unfold propConjAlgHom
  rw [qCoord_def, aeval_X]
  dsimp only
  rw [← qCoord_def]
  have h := (lieExpTrunc_freePropGen2 le_rfl n' (-d) j).1
  rw [neg_neg] at h
  rw [h, neg_div, map_neg, neg_mul, sub_eq_add_neg]

private lemma propConjAlgHom_pCoord (n' d : ℝ) (j : Fin 2) :
    propConjAlgHom n' d (pCoord j) = pCoord j := by
  unfold propConjAlgHom
  rw [pCoord_def, aeval_X]
  dsimp only
  rw [← pCoord_def]
  have h := (lieExpTrunc_freePropGen2 le_rfl n' (-d) j).2
  rw [neg_neg] at h
  exact h

private lemma refrInvConjAlgHom_qCoord (β n n' : ℝ) (j : Fin 2) :
    refrInvConjAlgHom β n n' (qCoord j) = qCoord j := by
  unfold refrInvConjAlgHom
  rw [qCoord_def, aeval_X]
  dsimp only
  rw [← qCoord_def]
  have h := (lieExpTrunc_gaussRefrGen le_rfl (-β) n n' j).1
  have hg : gaussRefrGen (-β) n n' = -gaussRefrGen β n n' := by
    rw [gaussRefrGen_def, gaussRefrGen_def, neg_mul, map_neg, neg_mul]
  rwa [hg] at h

private lemma refrInvConjAlgHom_pCoord (β n n' : ℝ) (j : Fin 2) :
    refrInvConjAlgHom β n n' (pCoord j) = pCoord j - C (2 * β * (n - n')) * qCoord j := by
  unfold refrInvConjAlgHom
  rw [pCoord_def, aeval_X]
  dsimp only
  rw [← pCoord_def]
  have h := (lieExpTrunc_gaussRefrGen le_rfl (-β) n n' j).2
  have hg : gaussRefrGen (-β) n n' = -gaussRefrGen β n n' := by
    rw [gaussRefrGen_def, gaussRefrGen_def, neg_mul, map_neg, neg_mul]
  have hsc : 2 * -β * (n - n') = -(2 * β * (n - n')) := by ring
  rw [hg, hsc] at h
  rw [h, map_neg, neg_mul, ← sub_eq_add_neg]

private lemma propConjAlgHom_qNormSq (n' d : ℝ) :
    propConjAlgHom n' d qNormSq =
      qNormSq - C (2 * (d / n')) * pqInner + C ((d / n') ^ 2) * pNormSq := by
  simp only [qNormSq_def, map_add, map_pow, propConjAlgHom_qCoord, pqInner_def, pNormSq_def,
    map_mul, map_ofNat]
  ring

private lemma propConjAlgHom_pNormSq (n' d : ℝ) :
    propConjAlgHom n' d pNormSq = pNormSq := by
  simp only [pNormSq_def, map_add, map_pow, propConjAlgHom_pCoord]

private lemma propConjAlgHom_pqInner (n' d : ℝ) :
    propConjAlgHom n' d pqInner = pqInner - C (d / n') * pNormSq := by
  simp only [pqInner_def, map_add, map_mul, propConjAlgHom_pCoord, propConjAlgHom_qCoord,
    pNormSq_def]
  ring

/-- Main theorem of Section 5 (Eq. `\ref{eq::InterfaceAberrPolyCoeffGENERAL}`): the fourth-order
aberration generator $t_4 = -s_{\mathrm{o}}\widetilde{h}_4 + \widetilde{g}_4 - s_{\mathrm{i}}h'_4$
of a fundamental refractor element has the exact closed-form coefficients
$(A^\ast, B^\ast, C^\ast, D^\ast, E^\ast, F^\ast)$. -/
theorem t4Poly_eq_rotQuarticPoly :
    E.t4Poly = rotQuarticPoly E.coeffA E.coeffB E.coeffC E.coeffD E.coeffE E.coeffF := by
  have hm := E.one_add_si_div_n'_mul_refraction_eq_magnification
  have hD : 2 * E.β * (E.n - E.n') = -E.dioptricPower := by
    unfold dioptricPower; ring
  have hLinP : propConjAlgHom E.n' E.si (refrInvConjAlgHom E.β E.n E.n' (pCoord 0)) =
      C E.magnification * pCoord 0 + C E.dioptricPower * qCoord 0 ∧
      propConjAlgHom E.n' E.si (refrInvConjAlgHom E.β E.n E.n' (pCoord 1)) =
      C E.magnification * pCoord 1 + C E.dioptricPower * qCoord 1 := by
    have hc : 1 + (2 * E.β * (E.n - E.n')) * (E.si / E.n') = E.magnification := by linarith
    constructor <;>
    · rw [refrInvConjAlgHom_pCoord, map_sub, map_mul, propConjAlgHom_C,
        propConjAlgHom_pCoord, propConjAlgHom_qCoord, ← hc, hD]
      simp only [map_add, map_mul, map_neg, map_one]
      ring
  have hLinPSq : propConjAlgHom E.n' E.si (refrInvConjAlgHom E.β E.n E.n' pNormSq) =
      C (E.magnification ^ 2) * pNormSq +
        C (2 * E.magnification * E.dioptricPower) * pqInner +
        C (E.dioptricPower ^ 2) * qNormSq := by
    simp only [pNormSq_def, map_add, map_pow, hLinP.1, hLinP.2, pqInner_def, qNormSq_def,
      map_mul, map_ofNat]
    ring
  have hh4 : E.h4Tilde = C (1 / (8 * E.n ^ 3)) *
      (C (E.magnification ^ 2) * pNormSq +
        C (2 * E.magnification * E.dioptricPower) * pqInner +
        C (E.dioptricPower ^ 2) * qNormSq) ^ 2 := by
    unfold h4Tilde
    rw [freePropGen4_def, map_mul, map_mul, refrInvConjAlgHom_C, propConjAlgHom_C,
      map_pow, map_pow, hLinPSq]
  let D0 := (E.β / 2) * (1 / E.n' - 1 / E.n)
  let E0 := 2 * E.β ^ 2 * (1 - E.n' / E.n)
  let F0 := E.δ * (E.n - E.n') - 2 * E.β ^ 3 * (E.n - E.n') ^ 2 / E.n
  have hg4 : E.g4Tilde =
      C D0 *
         (pNormSq * (qNormSq - C (2 * (E.si / E.n')) * pqInner + C ((E.si / E.n') ^ 2) * pNormSq)) +
      C E0 *
        ((pqInner - C (E.si / E.n') * pNormSq) *
          (qNormSq - C (2 * (E.si / E.n')) * pqInner + C ((E.si / E.n') ^ 2) * pNormSq)) +
      C F0 *
        (qNormSq - C (2 * (E.si / E.n')) * pqInner + C ((E.si / E.n') ^ 2) * pNormSq) ^ 2 := by
    unfold g4Tilde
    rw [refrQuarticPoly_def, rotQuarticPoly_def]
    dsimp [D0, E0, F0]
    simp only [map_add, map_sub, map_mul, map_ofNat, map_pow, propConjAlgHom_C,
      map_zero, zero_mul, zero_add, propConjAlgHom_pNormSq, propConjAlgHom_qNormSq,
      propConjAlgHom_pqInner]
  have hA_eq : -E.so * (1 / (8 * E.n ^ 3) * (E.magnification ^ 2) ^ 2) +
      D0 * ((E.si / E.n') ^ 2) + E0 * (-(E.si / E.n') * ((E.si / E.n') ^ 2)) +
      F0 * (((E.si / E.n') ^ 2) ^ 2) + -E.si * (1 / (8 * E.n' ^ 3)) = E.coeffA := by
    dsimp [coeffA, D0, E0, F0]; ring
  have hB_eq : -E.so * (1 / (8 * E.n ^ 3) * (2 * E.magnification ^ 2 *
        (2 * E.magnification * E.dioptricPower))) +
      D0 * (-2 * (E.si / E.n')) +
      E0 * (((E.si / E.n') ^ 2) + -(E.si / E.n') * (-2 * (E.si / E.n'))) +
      F0 * (2 * (-2 * (E.si / E.n')) * ((E.si / E.n') ^ 2)) = E.coeffB := by
    dsimp [coeffB, D0, E0, F0]; ring
  have hC_eq : -E.so * (1 / (8 * E.n ^ 3) * ((2 * E.magnification * E.dioptricPower) ^ 2)) +
      E0 * (-2 * (E.si / E.n')) +
      F0 * ((-2 * (E.si / E.n')) ^ 2) = E.coeffC := by
    dsimp [coeffC, E0, F0]; ring
  have hD_eq : -E.so * (1 / (8 * E.n ^ 3) * (2 * E.magnification ^ 2 * E.dioptricPower ^ 2)) +
      D0 + E0 * (-(E.si / E.n')) +
      F0 * (2 * ((E.si / E.n') ^ 2)) = E.coeffD := by
    dsimp [coeffD, D0, E0, F0]; ring
  have hE_eq : -E.so * (1 / (8 * E.n ^ 3) *
        (2 * (2 * E.magnification * E.dioptricPower) * E.dioptricPower ^ 2)) +
      E0 + F0 * (2 * (-2 * (E.si / E.n'))) = E.coeffE := by
    dsimp [coeffE, E0, F0]; ring
  have hF_eq : -E.so * (1 / (8 * E.n ^ 3) * (E.dioptricPower ^ 2) ^ 2) + F0 = E.coeffF := by
    dsimp [coeffF, F0]; ring
  unfold t4Poly
  rw [hh4, hg4, freePropGen4_def, rotQuarticPoly_def,
    ← hA_eq, ← hB_eq, ← hC_eq, ← hD_eq, ← hE_eq, ← hF_eq]
  simp only [map_add, map_mul, map_neg, map_pow, map_ofNat]
  ring

/-- Counterexample demonstrating that including the duplicate $-s_{\mathrm{o}}$ prefactor printed
in Eq. (`\ref{eq::transformedPoly}`) (`MAIN.tex:714`) and substituting into Eq. (`\ref{eq::t4}`)
violates Eq. (`\ref{eq::InterfaceAberrPolyCoeffGENERAL}`) on a non-degenerate refractive
element ($n = 1$, $n' = 3/2$, $s_{\mathrm{o}} = 20$, $s_{\mathrm{i}} = 10$, $\beta = 1/5$,
$\delta = 1/7$). -/
theorem printed_h4Tilde_counterexample :
    let E : FundamentalRefractor :=
      { n := 1, n' := 3 / 2, so := 20, si := 10, β := 1 / 5, δ := 1 / 7
        n_ne_zero := by norm_num, n'_ne_zero := by norm_num
        so_ne_zero := by norm_num, si_ne_zero := by norm_num
        imaging_cond := by norm_num }
    let h4TildePrinted := C (-E.so) * E.h4Tilde
    let t4Printed := C (-E.so) * h4TildePrinted + E.g4Tilde + C (-E.si) * freePropGen4 E.n'
    t4Printed ≠ rotQuarticPoly E.coeffA E.coeffB E.coeffC E.coeffD E.coeffE E.coeffF := by
  intro E h4TildePrinted t4Printed hEq
  rw [← E.t4Poly_eq_rotQuarticPoly] at hEq
  have heval := congrArg (eval (Sum.elim ![1, 0] ![0, 0])) hEq
  have hprop0 := propConjAlgHom_pCoord (3 / 2) 10 0
  have hprop1 := propConjAlgHom_pCoord (3 / 2) 10 1
  have hpropq0 := propConjAlgHom_qCoord (3 / 2) 10 0
  have hpropq1 := propConjAlgHom_qCoord (3 / 2) 10 1
  have hrefr0 := refrInvConjAlgHom_pCoord (1 / 5) 1 (3 / 2) 0
  have hrefr1 := refrInvConjAlgHom_pCoord (1 / 5) 1 (3 / 2) 1
  dsimp [t4Printed, h4TildePrinted, t4Poly, h4Tilde, E] at heval
  rw [freePropGen4_def] at heval
  simp only [map_add, map_mul, map_pow, eval_C, pNormSq_def] at heval
  simp only [hrefr0, hrefr1, map_sub, map_mul, hprop0, hprop1, hpropq0, hpropq1] at heval
  simp only [pCoord_def, qCoord_def, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one] at heval
  norm_num at heval

end FundamentalRefractor

end Papers.arxiv_2206_05189
