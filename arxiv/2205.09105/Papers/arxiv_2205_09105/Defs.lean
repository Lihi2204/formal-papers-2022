module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria T. Nowak, Paweł Sobolewski, and
   Andrzej Sołtysiak, "Schmidt subspaces of Hankel operators", arXiv:2205.09105v2,
   https://arxiv.org/abs/2205.09105v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.DeBrangesRovnyak.Basic
public import PaperLib.Analysis.DeBrangesRovnyak.OperatorRange
public import TauCeti.Analysis.Fourier.Hardy.Hankel.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Basic Definitions for Schmidt Subspaces of Hankel Operators

Defines the canonical operator-theoretic objects used throughout the formalization of
Nowak, Sobolewski, and Sołtysiak, *Schmidt subspaces of Hankel operators* (`arXiv:2205.09105`),
on top of the shared `TauCeti` Hardy/Toeplitz/Hankel API and `PaperLib` de Branges–Rovnyak
carriers:

- the anti-linear isometric conjugation $C : L^2(\mathbb{T}) \to L^2(\mathbb{T})$,
  $(Cf)(z) = \bar{z} \overline{f(z)}$, its restrictions between $H^2$ and $H^2{}^\perp$,
  its intertwining $C H_\psi = H_\psi^* C$, and the Introduction identity
  $H_{\overline{uz}}^* H_{\overline{uz}} = \widetilde{H}_u^2$;
- the Schmidt subspaces $E_s^+(H_\psi) = \ker(H_\psi^* H_\psi - s^2 I)$ and
  $E_s^-(H_\psi) = \ker(H_\psi H_\psi^* - s^2 I)$, singular values, and $s$-Schmidt pairs;
- nearly $S^*$-invariant closed subspaces of $H^2$;
- the complementary defect operator $I - T_b^* T_b$, the complementary de Branges–Rovnyak space
  $\mathcal{H}(\bar{b}) = \mathrm{Ran}((I - T_b^* T_b)^{1/2})$, and the difference quotients
  $Q_\lambda^b \in \mathcal{H}(b)$.

## Main declarations

- `Papers.«arxiv-2205.09105».hankelConjugation`,
  `Papers.«arxiv-2205.09105».hankelConjToOrth`,
  `Papers.«arxiv-2205.09105».hankelConjToHardy`: the conjugation $C$ on $L^2(\mathbb{T})$ and its
  restrictions between $H^2$ and $H^2{}^\perp$.
- `Papers.«arxiv-2205.09105».antilinearHankel`,
  `Papers.«arxiv-2205.09105».adjoint_hankel_comp_hankel_eq_antilinearHankel_sq`: the anti-linear
  Hankel operator $\widetilde{H}_u f = P_+(u \bar{f})$ and its quadratic identification with
  $H_{\overline{uz}}^* H_{\overline{uz}}$.
- `Papers.«arxiv-2205.09105».schmidtPlus`, `Papers.«arxiv-2205.09105».schmidtMinus`,
  `Papers.«arxiv-2205.09105».IsSingularValue`, `Papers.«arxiv-2205.09105».IsSchmidtPair`:
  Schmidt subspaces, singular values, and $s$-Schmidt pairs of $H_\psi$.
- `Papers.«arxiv-2205.09105».IsNearlyBackwardShiftInvariant`: nearly $S^*$-invariant closed
  subspaces of $H^2$.
- `Papers.«arxiv-2205.09105».coDefectOp`,
  `Papers.«arxiv-2205.09105».DeBrangesRovnyakCoSpace`,
  `Papers.«arxiv-2205.09105».diffQuotientSymbol`: complementary de Branges–Rovnyak space
  $\mathcal{H}(\bar{b})$ and difference quotients $Q_\lambda^b \in \mathcal{H}(b)$.

## Source correspondence

- `main.tex` (`arXiv:2205.09105`):
  - Section 1 (pp. 1–3, lines 129–178): `hankelConjugation`, `hankelConjToOrth`,
    `hankelConjToHardy`, `antilinearHankel`,
    `adjoint_hankel_comp_hankel_eq_antilinearHankel_sq`, `schmidtPlus`, `IsSingularValue`,
    `IsNearlyBackwardShiftInvariant`.
  - Section 2 (lines 220, 285): `coDefectOp`, `DeBrangesRovnyakCoSpace`, `diffQuotientSymbol`.
  - Section 3 (lines 309–322): `IsSchmidtPair`, `schmidtMinus`,
    `mem_schmidtPlus_iff_isSchmidtPair`, `mem_schmidtPlus_iff_hankelConjToOrth_mem_schmidtMinus`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap DeBrangesRovnyak MeasureTheory Metric Submodule TauCeti
open scoped ComplexConjugate ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal

namespace Papers.arxiv_2205_09105

private lemma star_smul_lp (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    star (a • f) = star a • star f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (a • f), Lp.multiplicationOperator_ae a f,
    Lp.multiplicationOperator_ae (star a) (star f), Lp.coeFn_star a, Lp.coeFn_star f]
    with t h1 h2 h3 h4 h5
  rw [Lp.multiplicationOperator_apply] at h2 h3
  simp only [Pi.star_apply, h1, h2, h3, h4, h5, smul_eq_mul, star_mul']

private lemma fourierLp_neg_one_smul_fourierLp_one
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    fourierLp (T := 1) ∞ (-1) • (fourierLp (T := 1) ∞ 1 • f) = f := by
  rw [TauCeti.fourierLp_smul_fourierLp_smul, neg_add_cancel, TauCeti.fourierLp_zero_smul]

private lemma inner_star_star_L2 (f g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    ⟪star f, star g⟫_ℂ = ⟪g, f⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star f, Lp.coeFn_star g] with t hf hg
  simp only [Pi.star_apply] at hf hg
  rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply]
  simp only [starRingEnd_apply, star_star, mul_comm]

private lemma inner_fourierLp_smul_left (n : ℤ)
    (f g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    ⟪fourierLp (T := 1) ∞ n • f, g⟫_ℂ = ⟪f, fourierLp (T := 1) ∞ (-n) • g⟫_ℂ := by
  rw [← Lp.multiplicationOperator_apply, ← ContinuousLinearMap.adjoint_inner_right,
    Lp.adjoint_multiplicationOperator, TauCeti.star_fourierLp, Lp.multiplicationOperator_apply]

/-! ### Conjugation `C` on `L²(𝕋)` -/

/-- The anti-linear isometric conjugation $C : L^2(\mathbb{T}) \to L^2(\mathbb{T})$ defined by
$(Cf)(z) = \bar{z} \overline{f(z)}$. -/
def hankelConjugation :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) ≃ₗᵢ⋆[ℂ]
      Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) where
  toFun f := fourierLp (T := 1) ∞ (-1) • star f
  map_add' f g := by
    rw [star_add, ← Lp.multiplicationOperator_apply, map_add,
      Lp.multiplicationOperator_apply, Lp.multiplicationOperator_apply]
  map_smul' c f := by
    rw [star_smul, ← Lp.multiplicationOperator_apply, map_smul,
      Lp.multiplicationOperator_apply]
    rfl
  invFun f := fourierLp (T := 1) ∞ (-1) • star f
  left_inv f := by
    dsimp only
    rw [star_smul_lp, TauCeti.star_fourierLp, neg_neg, star_star,
      fourierLp_neg_one_smul_fourierLp_one]
  right_inv f := by
    dsimp only
    rw [star_smul_lp, TauCeti.star_fourierLp, neg_neg, star_star,
      fourierLp_neg_one_smul_fourierLp_one]
  norm_map' f := by
    change ‖fourierLp (T := 1) ∞ (-1) • star f‖ = ‖f‖
    rw [← Lp.multiplicationOperator_apply,
      Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
        (TauCeti.ae_norm_fourierLp_eq_one ∞ (-1)), norm_star]

/-- Definitional unfolding of `hankelConjugation`. -/
theorem hankelConjugation_def (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    hankelConjugation f = fourierLp (T := 1) ∞ (-1) • star f := by rfl

@[simp]
theorem hankelConjugation_symm : hankelConjugation.symm = hankelConjugation := by rfl

@[simp]
theorem hankelConjugation_hankelConjugation
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    hankelConjugation (hankelConjugation f) = f :=
  hankelConjugation.left_inv f

/-- Pointwise a.e. action $(Cf)(t) = \overline{e^{2\pi i t}} \overline{f(t)}$. -/
theorem hankelConjugation_ae (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    hankelConjugation f =ᵐ[AddCircle.haarAddCircle (T := 1)] fun t ↦
      starRingEnd ℂ (AddCircle.toCircle t : ℂ) * starRingEnd ℂ (f t) := by
  rw [hankelConjugation_def]
  filter_upwards [Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ (-1)) (star f),
    coeFn_fourierLp (T := 1) ∞ (-1), Lp.coeFn_star f] with t hmul hf1 hsf
  rw [Lp.multiplicationOperator_apply] at hmul
  rw [hmul, smul_eq_mul, hf1, hsf]
  simp only [Pi.star_apply, starRingEnd_apply]
  congr 1
  have h1 : fourier (T := 1) (-1) t = star ((AddCircle.toCircle t : ℂ)) := by
    rw [fourier_apply, neg_one_zsmul, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj,
      Complex.star_def]
  exact h1

/-- `hankelConjugation` is anti-unitary: `⟪C f, C g⟫ = ⟪g, f⟫`. -/
@[simp]
theorem inner_hankelConjugation (f g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    ⟪hankelConjugation f, hankelConjugation g⟫_ℂ = ⟪g, f⟫_ℂ := by
  rw [hankelConjugation_def, hankelConjugation_def, inner_fourierLp_smul_left, neg_neg,
    TauCeti.fourierLp_smul_fourierLp_smul, add_neg_cancel, TauCeti.fourierLp_zero_smul,
    inner_star_star_L2]

/-- Fourier coefficients transform under $C$ by $\widehat{Cf}(n) = \overline{\hat{f}(-n-1)}$. -/
theorem fourierCoeff_hankelConjugation
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (n : ℤ) :
    fourierCoeff (hankelConjugation f : UnitAddCircle → ℂ) n =
      starRingEnd ℂ (fourierCoeff (f : UnitAddCircle → ℂ) (-n - 1)) := by
  rw [hankelConjugation_def, TauCeti.fourierCoeff_fourierLp_smul]
  have hst :
      fourierCoeff ((star f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ)
          (n - -1) =
        fourierCoeff (fun t ↦ star ((f : UnitAddCircle → ℂ) t)) (n - -1) :=
    integral_congr_ae ((Lp.coeFn_star f).mono fun t ht ↦ by dsimp only; rw [ht, Pi.star_apply])
  rw [hst, TauCeti.fourierCoeff_star]
  congr 2
  omega

/-- Action of $C$ on the Fourier basis: $C e_k = e_{-k-1}$. -/
theorem hankelConjugation_fourierBasis (k : ℤ) :
    hankelConjugation (fourierBasis (T := 1) k) = fourierBasis (T := 1) (-k - 1) := by
  rw [hankelConjugation_def]
  have hstar : star (fourierBasis (T := 1) k) = fourierBasis (T := 1) (-k) := by
    simpa only [coe_fourierBasis] using TauCeti.star_fourierLp (T := 1) 2 k
  rw [hstar, TauCeti.fourierLp_smul_fourierBasis]
  congr 1
  omega

/-- `hankelConjugation` maps `hardySubmodule` into `hardySubmoduleᗮ`. -/
theorem hankelConjugation_mem_hardySubmodule_orthogonal
    {f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))} (hf : f ∈ hardySubmodule) :
    hankelConjugation f ∈ hardySubmoduleᗮ := by
  rw [TauCeti.mem_hardySubmodule_orthogonal_iff]
  intro n
  rw [fourierCoeff_hankelConjugation,
    (TauCeti.mem_hardySubmodule_iff f).mp hf (-(n : ℤ) - 1) (by omega), map_zero]

/-- `hankelConjugation` maps `hardySubmoduleᗮ` into `hardySubmodule`. -/
theorem hankelConjugation_mem_hardySubmodule
    {f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))} (hf : f ∈ hardySubmoduleᗮ) :
    hankelConjugation f ∈ hardySubmodule := by
  rw [TauCeti.mem_hardySubmodule_iff]
  intro n hn
  rw [fourierCoeff_hankelConjugation]
  have hnn : 0 ≤ -n - 1 := by omega
  lift -n - 1 to ℕ using hnn with m hm
  rw [(TauCeti.mem_hardySubmodule_orthogonal_iff f).mp hf m, map_zero]

/-- Intertwining $C P_+ = P_- C$ on $L^2(\mathbb{T})$. -/
theorem hankelConjugation_starProjection_hardy
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    hankelConjugation (hardySubmodule.starProjection f) =
      hardySubmoduleᗮ.starProjection (hankelConjugation f) := by
  have hsplit : f = hardySubmodule.starProjection f + hardySubmoduleᗮ.starProjection f := by
    rw [Submodule.starProjection_orthogonal_val, add_sub_cancel]
  have hmem1 : hankelConjugation (hardySubmodule.starProjection f) ∈ hardySubmoduleᗮ :=
    hankelConjugation_mem_hardySubmodule_orthogonal (Submodule.starProjection_apply_mem _ _)
  have hmem2 : hankelConjugation (hardySubmoduleᗮ.starProjection f) ∈ hardySubmodule :=
    hankelConjugation_mem_hardySubmodule (Submodule.starProjection_apply_mem _ _)
  have h0 : hardySubmoduleᗮ.starProjection (hankelConjugation (hardySubmoduleᗮ.starProjection f)) =
      0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact hmem2
  calc hankelConjugation (hardySubmodule.starProjection f)
      = hardySubmoduleᗮ.starProjection (hankelConjugation (hardySubmodule.starProjection f)) :=
          (Submodule.starProjection_eq_self_iff.mpr hmem1).symm
    _ = hardySubmoduleᗮ.starProjection (hankelConjugation (hardySubmodule.starProjection f)) +
          hardySubmoduleᗮ.starProjection (hankelConjugation (hardySubmoduleᗮ.starProjection f)) :=
          by rw [h0, add_zero]
    _ = hardySubmoduleᗮ.starProjection (hankelConjugation f) := by
          rw [← map_add, ← map_add, ← hsplit]

/-- Intertwining $C P_- = P_+ C$ on $L^2(\mathbb{T})$. -/
theorem hankelConjugation_starProjection_hardyOrth
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    hankelConjugation (hardySubmoduleᗮ.starProjection f) =
      hardySubmodule.starProjection (hankelConjugation f) := by
  have h := congrArg hankelConjugation
    (hankelConjugation_starProjection_hardy (hankelConjugation f))
  simpa only [hankelConjugation_hankelConjugation] using h.symm

/-- Restriction of $C$ as a conjugate-linear isometric equivalence
$H^2 \simeq_{\mathbb{C}}^\star H^2{}^\perp$. -/
def hankelConjToOrth : HardySpace ≃ₗᵢ⋆[ℂ] ↥hardySubmoduleᗮ where
  toFun f := ⟨hankelConjugation f.1, hankelConjugation_mem_hardySubmodule_orthogonal f.2⟩
  map_add' f g := Subtype.ext (map_add hankelConjugation f.1 g.1)
  map_smul' c f := Subtype.ext (map_smulₛₗ hankelConjugation c f.1)
  invFun g := ⟨hankelConjugation g.1, hankelConjugation_mem_hardySubmodule g.2⟩
  left_inv f := Subtype.ext (hankelConjugation_hankelConjugation f.1)
  right_inv g := Subtype.ext (hankelConjugation_hankelConjugation g.1)
  norm_map' f := hankelConjugation.norm_map f.1

/-- Restriction of $C$ as a conjugate-linear isometric equivalence
$H^2{}^\perp \simeq_{\mathbb{C}}^\star H^2$. -/
def hankelConjToHardy : ↥hardySubmoduleᗮ ≃ₗᵢ⋆[ℂ] HardySpace :=
  hankelConjToOrth.symm

/-- Ambient value of `hankelConjToOrth`. -/
@[simp]
theorem coe_hankelConjToOrth (f : HardySpace) :
    (hankelConjToOrth f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      hankelConjugation (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by rfl

/-- Ambient value of `hankelConjToHardy`. -/
@[simp]
theorem coe_hankelConjToHardy (g : ↥hardySubmoduleᗮ) :
    (hankelConjToHardy g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      hankelConjugation (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by rfl

@[simp]
theorem hankelConjToHardy_hankelConjToOrth (f : HardySpace) :
    hankelConjToHardy (hankelConjToOrth f) = f :=
  hankelConjToOrth.left_inv f

@[simp]
theorem hankelConjToOrth_hankelConjToHardy (g : ↥hardySubmoduleᗮ) :
    hankelConjToOrth (hankelConjToHardy g) = g :=
  hankelConjToOrth.right_inv g

/-- Anti-unitarity of `hankelConjToOrth`. -/
theorem inner_hankelConjToOrth (f₁ f₂ : HardySpace) :
    ⟪hankelConjToOrth f₁, hankelConjToOrth f₂⟫_ℂ = ⟪f₂, f₁⟫_ℂ :=
  inner_hankelConjugation f₁.1 f₂.1

/-- Anti-unitarity of `hankelConjToHardy`. -/
theorem inner_hankelConjToHardy (g₁ g₂ : ↥hardySubmoduleᗮ) :
    ⟪hankelConjToHardy g₁, hankelConjToHardy g₂⟫_ℂ = ⟪g₂, g₁⟫_ℂ :=
  inner_hankelConjugation g₁.1 g₂.1

/-- Multiplicative commutation of $C$ with $L^\infty$ multiplication:
$C(a f) = \bar{a} (C f)$. -/
theorem hankelConjugation_smul (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    hankelConjugation (a • f) = star a • hankelConjugation f := by
  rw [hankelConjugation_def, hankelConjugation_def, star_smul_lp,
    ← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply,
    ← comp_apply, ← ContinuousLinearMap.mul_def, Lp.commute_multiplicationOperator,
    ContinuousLinearMap.mul_def, comp_apply,
    Lp.multiplicationOperator_apply, Lp.multiplicationOperator_apply]

/-- Fundamental intertwining $C H_\psi = H_\psi^* C$ on $H^2$. -/
theorem hankelConjToHardy_hankel (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : HardySpace) :
    hankelConjToHardy (hankel ψ f) = ((hankel ψ)†) (hankelConjToOrth f) := by
  apply Subtype.ext
  rw [coe_hankelConjToHardy, TauCeti.adjoint_hankel, TauCeti.hankel_apply]
  simp only [comp_apply, Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply,
    Lp.multiplicationOperator_apply, coe_hankelConjToOrth]
  rw [hankelConjugation_starProjection_hardyOrth, hankelConjugation_smul]

/-- Companion intertwining $C H_\psi^* = H_\psi C$ on $H^2{}^\perp$. -/
theorem hankelConjToOrth_adjoint_hankel (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (g : ↥hardySubmoduleᗮ) :
    hankelConjToOrth (((hankel ψ)†) g) = hankel ψ (hankelConjToHardy g) := by
  have h := congrArg hankelConjToOrth (hankelConjToHardy_hankel ψ (hankelConjToHardy g))
  simpa only [hankelConjToOrth_hankelConjToHardy] using h.symm

/-- Conjugation intertwines $H_\psi^* H_\psi$ and $H_\psi H_\psi^*$:
$H_\psi^* H_\psi f = C (H_\psi H_\psi^* (C f))$. -/
theorem adjoint_hankel_hankel_eq_conj (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : HardySpace) :
    ((hankel ψ)†) (hankel ψ f) =
      hankelConjToHardy (hankel ψ (((hankel ψ)†) (hankelConjToOrth f))) := by
  calc ((hankel ψ)†) (hankel ψ f)
      = ((hankel ψ)†) (hankelConjToOrth (hankelConjToHardy (hankel ψ f))) := by
          rw [hankelConjToOrth_hankelConjToHardy]
    _ = hankelConjToHardy (hankel ψ (hankelConjToHardy (hankel ψ f))) :=
          (hankelConjToHardy_hankel ψ _).symm
    _ = hankelConjToHardy (hankel ψ (((hankel ψ)†) (hankelConjToOrth f))) :=
          congrArg (fun x ↦ hankelConjToHardy (hankel ψ x)) (hankelConjToHardy_hankel ψ f)

/-! ### Anti-linear Hankel operator (Introduction) -/

/-- The anti-linear Hankel operator $\widetilde{H}_u : H^2 \to H^2$ with bounded symbol
$u \in L^\infty(\mathbb{T})$, given by $\widetilde{H}_u f = P_+(u \bar{f})$. -/
def antilinearHankel (u : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    HardySpace →ₛₗ[starRingEnd ℂ] HardySpace where
  toFun f := hardySubmodule.orthogonalProjectionOnto
    (u • star (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))))
  map_add' f g := by
    rw [Submodule.coe_add, star_add, ← Lp.multiplicationOperator_apply, map_add, map_add,
      Lp.multiplicationOperator_apply, Lp.multiplicationOperator_apply]
  map_smul' c f := by
    rw [Submodule.coe_smul, star_smul, ← Lp.multiplicationOperator_apply, map_smul, map_smul,
      Lp.multiplicationOperator_apply, RCLike.star_def]

/-- Definitional unfolding of `antilinearHankel`. -/
theorem antilinearHankel_def (u : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (f : HardySpace) :
    antilinearHankel u f = hardySubmodule.orthogonalProjectionOnto
      (u • star (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by rfl

/-- Introduction identity: $C H_{\overline{uz}} f = \widetilde{H}_u f$ for $u \in L^\infty$. -/
theorem hankelConjToHardy_hankel_conj_mul_z
    (u : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (f : HardySpace) :
    hankelConjToHardy (hankel (star (u * fourierLp (T := 1) ∞ 1)) f) =
      antilinearHankel u f := by
  apply Subtype.ext
  rw [coe_hankelConjToHardy, TauCeti.hankel_apply, antilinearHankel_def]
  simp only [comp_apply, Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply,
    Lp.multiplicationOperator_apply]
  rw [hankelConjugation_starProjection_hardyOrth, hankelConjugation_smul, star_star,
    hankelConjugation_def]
  congr 1
  rw [← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply,
    ← comp_apply, Lp.multiplicationOperator_comp_multiplicationOperator,
    Lp.multiplicationOperator_apply, mul_assoc]
  have hmul : fourierLp (T := 1) ∞ 1 * fourierLp (T := 1) ∞ (-1) = 1 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_mul (fourierLp (T := 1) ∞ 1) (fourierLp (T := 1) ∞ (-1)),
      coeFn_fourierLp (T := 1) ∞ 1, coeFn_fourierLp (T := 1) ∞ (-1),
      (Lp.coeFn_one (E := ℂ) (μ := AddCircle.haarAddCircle (T := 1)))] with t hprod h1 hm1 hone
    rw [hprod, Pi.mul_apply, h1, hm1, hone, Pi.one_apply, mul_comm]
    exact TauCeti.fourier_neg_mul_fourier 1 t
  rw [hmul, mul_one]

/-- Introduction identity: $H_{\overline{uz}}^* (C f) = \widetilde{H}_u f$ for $u \in L^\infty$. -/
theorem adjoint_hankel_conj_mul_z_hankelConjToOrth
    (u : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (f : HardySpace) :
    ((hankel (star (u * fourierLp (T := 1) ∞ 1)))†) (hankelConjToOrth f) =
      antilinearHankel u f := by
  rw [← hankelConjToHardy_hankel, hankelConjToHardy_hankel_conj_mul_z]

/-- Introduction identity: $H_{\overline{uz}}^* H_{\overline{uz}} = \widetilde{H}_u^2$. -/
theorem adjoint_hankel_comp_hankel_eq_antilinearHankel_sq
    (u : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (f : HardySpace) :
    ((hankel (star (u * fourierLp (T := 1) ∞ 1)))†)
        (hankel (star (u * fourierLp (T := 1) ∞ 1)) f) =
      antilinearHankel u (antilinearHankel u f) := by
  have h1 := hankelConjToHardy_hankel_conj_mul_z u f
  have h2 := adjoint_hankel_conj_mul_z_hankelConjToOrth u
    (hankelConjToHardy (hankel (star (u * fourierLp (T := 1) ∞ 1)) f))
  rw [hankelConjToOrth_hankelConjToHardy, h1] at h2
  exact h2

/-! ### Schmidt Subspaces, Singular Values, and $s$-Schmidt Pairs -/

/-- The positive Schmidt subspace $E_s^+(H_\psi) = \ker(H_\psi^* H_\psi - s^2 I) \subseteq H^2$. -/
def schmidtPlus (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (s : ℝ) :
    Submodule ℂ HardySpace :=
  LinearMap.ker (((hankel ψ)† ∘L hankel ψ -
    ((s ^ 2 : ℝ) : ℂ) • (1 : HardySpace →L[ℂ] HardySpace)) : HardySpace →ₗ[ℂ] HardySpace)

/-- The negative Schmidt subspace
$E_s^-(H_\psi) = \ker(H_\psi H_\psi^* - s^2 I) \subseteq H^2{}^\perp$. -/
def schmidtMinus (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (s : ℝ) :
    Submodule ℂ ↥hardySubmoduleᗮ :=
  LinearMap.ker ((hankel ψ ∘L (hankel ψ)† -
    ((s ^ 2 : ℝ) : ℂ) • (1 : ↥hardySubmoduleᗮ →L[ℂ] ↥hardySubmoduleᗮ)) :
      ↥hardySubmoduleᗮ →ₗ[ℂ] ↥hardySubmoduleᗮ)

/-- Definitional unfolding of `schmidtPlus`. -/
theorem schmidtPlus_def (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (s : ℝ) :
    schmidtPlus ψ s = LinearMap.ker (((hankel ψ)† ∘L hankel ψ -
      ((s ^ 2 : ℝ) : ℂ) • (1 : HardySpace →L[ℂ] HardySpace)) :
        HardySpace →ₗ[ℂ] HardySpace) := by rfl

/-- Definitional unfolding of `schmidtMinus`. -/
theorem schmidtMinus_def (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (s : ℝ) :
    schmidtMinus ψ s = LinearMap.ker ((hankel ψ ∘L (hankel ψ)† -
      ((s ^ 2 : ℝ) : ℂ) • (1 : ↥hardySubmoduleᗮ →L[ℂ] ↥hardySubmoduleᗮ)) :
        ↥hardySubmoduleᗮ →ₗ[ℂ] ↥hardySubmoduleᗮ) := by rfl

@[simp]
theorem mem_schmidtPlus_iff {ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {s : ℝ}
    {f : HardySpace} :
    f ∈ schmidtPlus ψ s ↔ ((hankel ψ)†) (hankel ψ f) = ((s ^ 2 : ℝ) : ℂ) • f := by
  change ((hankel ψ)† ∘L hankel ψ -
    ((s ^ 2 : ℝ) : ℂ) • (1 : HardySpace →L[ℂ] HardySpace)) f = 0 ↔ _
  simp only [sub_apply, comp_apply, smul_apply, one_apply_eq_self, sub_eq_zero]

@[simp]
theorem mem_schmidtMinus_iff {ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {s : ℝ}
    {g : ↥hardySubmoduleᗮ} :
    g ∈ schmidtMinus ψ s ↔ hankel ψ (((hankel ψ)†) g) = ((s ^ 2 : ℝ) : ℂ) • g := by
  change (hankel ψ ∘L (hankel ψ)† -
    ((s ^ 2 : ℝ) : ℂ) • (1 : ↥hardySubmoduleᗮ →L[ℂ] ↥hardySubmoduleᗮ)) g = 0 ↔ _
  simp only [sub_apply, comp_apply, smul_apply, one_apply_eq_self, sub_eq_zero]

/-- `schmidtPlus ψ s` is a closed subspace of `HardySpace`. -/
theorem isClosed_schmidtPlus (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (s : ℝ) :
    IsClosed (schmidtPlus ψ s : Set HardySpace) :=
  isClosed_eq ((hankel ψ)† ∘L hankel ψ -
    ((s ^ 2 : ℝ) : ℂ) • (1 : HardySpace →L[ℂ] HardySpace)).continuous continuous_const

/-- `schmidtMinus ψ s` is a closed subspace of `↥hardySubmoduleᗮ`. -/
theorem isClosed_schmidtMinus (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (s : ℝ) :
    IsClosed (schmidtMinus ψ s : Set ↥hardySubmoduleᗮ) :=
  isClosed_eq (hankel ψ ∘L (hankel ψ)† -
    ((s ^ 2 : ℝ) : ℂ) • (1 : ↥hardySubmoduleᗮ →L[ℂ] ↥hardySubmoduleᗮ)).continuous continuous_const

/-- A real number $s > 0$ is a *singular value* of $H_\psi$ if $s^2$ is an eigenvalue of
$H_\psi^* H_\psi$, i.e. $E_s^+(H_\psi) \neq \{0\}$. -/
def IsSingularValue (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (s : ℝ) : Prop :=
  0 < s ∧ schmidtPlus ψ s ≠ ⊥

/-- Definitional unfolding of `IsSingularValue`. -/
theorem isSingularValue_def (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (s : ℝ) :
    IsSingularValue ψ s = (0 < s ∧ schmidtPlus ψ s ≠ ⊥) := by rfl

@[simp]
theorem isSingularValue_iff {ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {s : ℝ} :
    IsSingularValue ψ s ↔ 0 < s ∧ schmidtPlus ψ s ≠ ⊥ := by rfl

/-- A pair $(f, g) \in H^2 \times H^2{}^\perp$ is an *$s$-Schmidt pair* ($s$-pair) of $H_\psi$
if $H_\psi f = s g$ and $H_\psi^* g = s f$. -/
def IsSchmidtPair (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (s : ℝ)
    (f : HardySpace) (g : ↥hardySubmoduleᗮ) : Prop :=
  hankel ψ f = (s : ℂ) • g ∧ ((hankel ψ)†) g = (s : ℂ) • f

/-- Definitional unfolding of `IsSchmidtPair`. -/
theorem isSchmidtPair_def (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (s : ℝ)
    (f : HardySpace) (g : ↥hardySubmoduleᗮ) :
    IsSchmidtPair ψ s f g =
      (hankel ψ f = (s : ℂ) • g ∧ ((hankel ψ)†) g = (s : ℂ) • f) := by rfl

@[simp]
theorem isSchmidtPair_iff {ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {s : ℝ}
    {f : HardySpace} {g : ↥hardySubmoduleᗮ} :
    IsSchmidtPair ψ s f g ↔ hankel ψ f = (s : ℂ) • g ∧ ((hankel ψ)†) g = (s : ℂ) • f := by rfl

/-- For $s > 0$, $f \in E_s^+(H_\psi)$ if and only if $(f, s^{-1} H_\psi f)$ is an
$s$-Schmidt pair. -/
theorem mem_schmidtPlus_iff_isSchmidtPair
    {ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {s : ℝ} (hs : 0 < s) (f : HardySpace) :
    f ∈ schmidtPlus ψ s ↔ IsSchmidtPair ψ s f (((s : ℂ)⁻¹) • hankel ψ f) := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hmul1 : (s : ℂ) * (s : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hs'
  have hmul2 : (s : ℂ)⁻¹ * ((s ^ 2 : ℝ) : ℂ) = (s : ℂ) := by
    rw [Complex.ofReal_pow, sq, inv_mul_cancel_left₀ hs']
  have hmul3 : (s : ℂ) * (s : ℂ) = ((s ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, sq]
  rw [mem_schmidtPlus_iff, isSchmidtPair_iff]
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · rw [smul_smul, hmul1, one_smul]
    · rw [ContinuousLinearMap.map_smul, hf, smul_smul, hmul2]
  · rintro ⟨_, h2⟩
    let T := (hankel ψ)†
    have h3 : T (hankel ψ f) = (s : ℂ) • T (((s : ℂ)⁻¹) • hankel ψ f) := by
      rw [T.map_smul, smul_smul, hmul1, one_smul]
    change T (hankel ψ f) = ((s ^ 2 : ℝ) : ℂ) • f
    rw [h3, show T (((s : ℂ)⁻¹) • hankel ψ f) = (s : ℂ) • f from h2, smul_smul, hmul3]

/-- Every $s$-Schmidt pair $(f, g)$ satisfies $f \in E_s^+(H_\psi)$. -/
theorem IsSchmidtPair.mem_schmidtPlus
    {ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {s : ℝ} {f : HardySpace}
    {g : ↥hardySubmoduleᗮ} (h : IsSchmidtPair ψ s f g) : f ∈ schmidtPlus ψ s := by
  have hmul3 : (s : ℂ) * (s : ℂ) = ((s ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_pow, sq]
  rw [mem_schmidtPlus_iff, h.1, ContinuousLinearMap.map_smul, h.2, smul_smul, hmul3]

/-- Every $s$-Schmidt pair $(f, g)$ satisfies $g \in E_s^-(H_\psi)$. -/
theorem IsSchmidtPair.mem_schmidtMinus
    {ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {s : ℝ} {f : HardySpace}
    {g : ↥hardySubmoduleᗮ} (h : IsSchmidtPair ψ s f g) : g ∈ schmidtMinus ψ s := by
  have hmul3 : (s : ℂ) * (s : ℂ) = ((s ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_pow, sq]
  rw [mem_schmidtMinus_iff, h.2, ContinuousLinearMap.map_smul, h.1, smul_smul, hmul3]

/-- The conjugation $C$ maps $E_s^+(H_\psi)$ onto $E_s^-(H_\psi)$:
$f \in E_s^+(H_\psi) \iff C f \in E_s^-(H_\psi)$. -/
theorem mem_schmidtPlus_iff_hankelConjToOrth_mem_schmidtMinus
    (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (s : ℝ) (f : HardySpace) :
    f ∈ schmidtPlus ψ s ↔ hankelConjToOrth f ∈ schmidtMinus ψ s := by
  have hconj : starRingEnd ℂ ((s ^ 2 : ℝ) : ℂ) = ((s ^ 2 : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [mem_schmidtPlus_iff, mem_schmidtMinus_iff, adjoint_hankel_hankel_eq_conj]
  constructor
  · intro h
    have h1 := congrArg hankelConjToOrth h
    rw [hankelConjToOrth_hankelConjToHardy] at h1
    refine h1.trans ?_
    apply Subtype.ext
    change hankelConjugation (((s ^ 2 : ℝ) : ℂ) • (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))))
      = ((s ^ 2 : ℝ) : ℂ) • hankelConjugation (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
    rw [hankelConjugation.map_smulₛₗ, hconj]
  · intro h
    rw [h]
    apply Subtype.ext
    change hankelConjugation (((s ^ 2 : ℝ) : ℂ) •
        hankelConjugation (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))))
      = ((s ^ 2 : ℝ) : ℂ) • (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
    rw [hankelConjugation.map_smulₛₗ, hconj, hankelConjugation_hankelConjugation]

/-- Equivalently, $g \in E_s^-(H_\psi) \iff C g \in E_s^+(H_\psi)$. -/
theorem mem_schmidtMinus_iff_hankelConjToHardy_mem_schmidtPlus
    (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (s : ℝ) (g : ↥hardySubmoduleᗮ) :
    g ∈ schmidtMinus ψ s ↔ hankelConjToHardy g ∈ schmidtPlus ψ s := by
  simpa only [hankelConjToOrth_hankelConjToHardy] using
    (mem_schmidtPlus_iff_hankelConjToOrth_mem_schmidtMinus ψ s (hankelConjToHardy g)).symm

/-! ### Nearly $S^*$-Invariant Subspaces -/

/-- A closed subspace $M \subseteq H^2$ is *nearly $S^*$-invariant* if whenever $f \in M$ satisfies
$f(0) = 0$, we have $S^* f \in M$. -/
def IsNearlyBackwardShiftInvariant (M : Submodule ℂ HardySpace) : Prop :=
  IsClosed (M : Set HardySpace) ∧
    ∀ f ∈ M, f.diskFunction 0 = 0 → hardyBackwardShift f ∈ M

/-- Definitional unfolding of `IsNearlyBackwardShiftInvariant`. -/
theorem isNearlyBackwardShiftInvariant_def (M : Submodule ℂ HardySpace) :
    IsNearlyBackwardShiftInvariant M =
      (IsClosed (M : Set HardySpace) ∧
        ∀ f ∈ M, f.diskFunction 0 = 0 → hardyBackwardShift f ∈ M) := by rfl

@[simp]
theorem isNearlyBackwardShiftInvariant_iff {M : Submodule ℂ HardySpace} :
    IsNearlyBackwardShiftInvariant M ↔
      IsClosed (M : Set HardySpace) ∧
        ∀ f ∈ M, f.diskFunction 0 = 0 → hardyBackwardShift f ∈ M := by rfl

/-! ### Complementary de Branges–Rovnyak Space $\mathcal{H}(\bar{b})$ and Difference Quotients -/

/-- The complementary defect operator $I - T_b^* T_b = I - T_{\bar{b}} T_b$ on $H^2$. -/
def coDefectOp (b : HInftyBanachAlg (ball (0 : ℂ) 1)) : HardySpace →L[ℂ] HardySpace :=
  1 - (analyticToeplitz b)† ∘L analyticToeplitz b

/-- Definitional unfolding of `coDefectOp`. -/
theorem coDefectOp_def (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    coDefectOp b = 1 - (analyticToeplitz b)† ∘L analyticToeplitz b := by rfl

/-- Positivity of `coDefectOp b` for $b \in \overline{B}_{H^\infty}(0, 1)$. -/
theorem coDefectOp_nonneg {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1) :
    0 ≤ coDefectOp b := by
  rw [coDefectOp_def]
  exact one_sub_adjoint_comp_nonneg
    ((norm_analyticToeplitz b).trans_le (mem_closedBall_zero_iff.mp hb))

/-- The complementary de Branges–Rovnyak space $\mathcal{H}(\bar{b})$, defined as the operator
range of $(I - T_{\bar{b}} T_b)^{1/2}$ equipped with its range norm $\|\cdot\|_{\bar{b}}$. -/
abbrev DeBrangesRovnyakCoSpace (b : HInftyBanachAlg (ball (0 : ℂ) 1)) : Type :=
  OperatorRange (CFC.sqrt (coDefectOp b))

/-- The bounded ambient inclusion $\mathcal{H}(\bar{b}) \hookrightarrow H^2$. -/
def toHardyCoSpace (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    DeBrangesRovnyakCoSpace b →L[ℂ] HardySpace :=
  OperatorRange.inclusionCLM (CFC.sqrt (coDefectOp b))

/-- Definitional unfolding of `toHardyCoSpace`. -/
theorem toHardyCoSpace_def (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    toHardyCoSpace b = OperatorRange.inclusionCLM (CFC.sqrt (coDefectOp b)) := by rfl

@[simp]
theorem toHardyCoSpace_apply (b : HInftyBanachAlg (ball (0 : ℂ) 1))
    (f : DeBrangesRovnyakCoSpace b) :
    toHardyCoSpace b f = f.val := by
  rw [toHardyCoSpace_def, OperatorRange.inclusionCLM_apply]

/-- Difference quotient $Q_\lambda^b = (I - \lambda X_b)^{-1} (S^* b) \in \mathcal{H}(b)$ for
$b \in \overline{B}_{H^\infty}(0, 1)$ and $\lambda \in \mathbb{D}$. -/
def diffQuotientSymbol (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (w : ball (0 : ℂ) 1) : DeBrangesRovnyakSpace b :=
  Ring.inverse ((1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b) -
    (w : ℂ) • DeBrangesRovnyakSpace.backwardShift b hb)
      (DeBrangesRovnyakSpace.shiftedSymbolVec b hb)

/-- Definitional unfolding of `diffQuotientSymbol`. -/
theorem diffQuotientSymbol_def (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (w : ball (0 : ℂ) 1) :
    diffQuotientSymbol b hb w =
      Ring.inverse ((1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b) -
        (w : ℂ) • DeBrangesRovnyakSpace.backwardShift b hb)
          (DeBrangesRovnyakSpace.shiftedSymbolVec b hb) := by rfl

/-- The difference quotient $Q_w^b$ satisfies $(1 - w X_b) Q_w^b = S^* b$ in $\mathcal{H}(b)$. -/
theorem one_sub_smul_backwardShift_diffQuotientSymbol (b : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (w : ball (0 : ℂ) 1) :
    ((1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b) -
      (w : ℂ) • DeBrangesRovnyakSpace.backwardShift b hb) (diffQuotientSymbol b hb w) =
        DeBrangesRovnyakSpace.shiftedSymbolVec b hb := by
  have hu := DeBrangesRovnyakSpace.isUnit_one_sub_smul_backwardShift b hb w.2
  have hmul : ((1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b) -
      (w : ℂ) • DeBrangesRovnyakSpace.backwardShift b hb) *
      Ring.inverse ((1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b) -
        (w : ℂ) • DeBrangesRovnyakSpace.backwardShift b hb) = 1 :=
    Ring.mul_inverse_cancel _ hu
  rw [diffQuotientSymbol_def, ← comp_apply, ← ContinuousLinearMap.mul_def, hmul,
    one_apply_eq_self]

/-- Pointwise disk-function identity $(z - w) Q_w^b(z) = b(z) - b(w)$ for $z, w \in \mathbb{D}$. -/
theorem mul_sub_diskFunction_diffQuotientSymbol (b : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (w : ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (z - (w : ℂ)) * (diffQuotientSymbol b hb w).diskFunction z =
      evalHInftyDisc b z - evalHInftyDisc b w := by
  have hident : ∀ u ∈ ball (0 : ℂ) 1,
      (u - (w : ℂ)) * (diffQuotientSymbol b hb w).diskFunction u +
        (w : ℂ) * (diffQuotientSymbol b hb w).diskFunction 0 =
          evalHInftyDisc b u - evalHInftyDisc b 0 := fun u hu ↦ by
    have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
    have h0 := congrArg (fun x : DeBrangesRovnyakSpace b ↦ x.diskFunction u)
      (one_sub_smul_backwardShift_diffQuotientSymbol b hb w)
    rw [sub_apply, one_apply_eq_self, smul_apply,
      DeBrangesRovnyakSpace.diskFunction_sub _ _ hu1,
      DeBrangesRovnyakSpace.diskFunction_smul] at h0
    have hmul := congrArg (u * ·) h0
    have hshift := DeBrangesRovnyakSpace.mul_diskFunction_backwardShift b hb
      (diffQuotientSymbol b hb w) hu1
    have hsym : u * (DeBrangesRovnyakSpace.shiftedSymbolVec b hb).diskFunction u =
        evalHInftyDisc b u - evalHInftyDisc b 0 := by
      rw [DeBrangesRovnyakSpace.diskFunction_def, DeBrangesRovnyakSpace.toHardy_shiftedSymbolVec,
        shiftedSymbolHardy_def, diskFunction_hardyBackwardShift _ hu1,
        diskFunction_symbolHardy b hu1, diskFunction_symbolHardy b (by simp)]
    rw [hsym] at hmul
    linear_combination hmul + (w : ℂ) * hshift
  have hw0 := hident w w.2
  rw [sub_self, zero_mul, zero_add] at hw0
  have hz0 := hident z hz
  linear_combination hz0 - hw0

/-- Difference-quotient formula $Q_w^b(z) = \frac{b(z) - b(w)}{z - w}$ for
$z \neq w \in \mathbb{D}$. -/
theorem diskFunction_diffQuotientSymbol (b : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (w : ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hzw : z ≠ (w : ℂ)) :
    (diffQuotientSymbol b hb w).diskFunction z =
      (evalHInftyDisc b z - evalHInftyDisc b w) / (z - (w : ℂ)) := by
  have hne : z - (w : ℂ) ≠ 0 := sub_ne_zero.mpr hzw
  rw [eq_div_iff hne, mul_comm]
  exact mul_sub_diskFunction_diffQuotientSymbol b hb w hz

end Papers.arxiv_2205_09105
