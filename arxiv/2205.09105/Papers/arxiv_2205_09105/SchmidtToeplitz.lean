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

public import Papers.arxiv_2205_09105.Defs
public import PaperLib.Analysis.Complex.HardySpace.Beurling

import PaperLib.Analysis.Complex.HardySpace.CanonicalFactorization
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Unimodular Symbols, Lemma 1, and Theorems 2–3 (Toeplitz-Kernel Characterizations)

Formalizes the first half of Section 3 of Nowak, Sobolewski, and Sołtysiak, *Schmidt subspaces of
Hankel operators* (`arXiv:2205.09105`, lines 307–461):

- the canonical unimodular symbol $\psi_s = g / f \in L^\infty(\mathbb{T})$ associated to a
  singular value $s > 0$ of $H_\psi$, together with its independence of the choice of nonzero
  $s$-Schmidt pair $(f, g)$ and the embedding $E_s^+(H_\psi) \subseteq E_s^+(H_{s\psi_s})$;
- **Lemma 1** (`mem_schmidtPlus_mul_of_isInnerMultiplier`): for any inner multiplier $\theta$,
  $\theta f \in E_s^+(H_\psi) \implies f \in E_s^+(H_{\theta\psi})$;
- **Theorem 2** (`schmidtPlus_eq_ker_toeplitz_of_norm_eq`): when $s = \|H_\psi\| > 0$ is a
  singular value of $H_\psi$, $E_s^+(H_\psi) = \ker T_\varphi$ for $\varphi = H_\psi f / f$,
  proved via norm-attainment equivalence, inner–outer factorization, and the identity
  $H_\varphi^* H_\varphi - s^2 I = -T_\varphi^* T_\varphi$;
- **Theorem 3** (`exists_inner_toeplitz_ker_sandwich`): for every singular value $s > 0$ of
  $H_\psi$, there exist an inner function $\theta$ and $\varphi \in L^\infty(\mathbb{T})$ such
  that $E_s^+(H_\psi) \subseteq \theta \ker T_\varphi \subseteq E_s^+(H_{s\psi_s})$.

## Main declarations

- `Papers.«arxiv-2205.09105».ae_mul_conj_eq_of_isSchmidtPair`,
  `Papers.«arxiv-2205.09105».ae_norm_eq_of_isSchmidtPair`: $g_1 \overline{g_2} =
  f_1 \overline{f_2}$ a.e. for $s$-Schmidt pairs.
- `Papers.«arxiv-2205.09105».schmidtUnimodularSymbol`,
  `Papers.«arxiv-2205.09105».ae_norm_schmidtUnimodularSymbol_eq_one`,
  `Papers.«arxiv-2205.09105».ae_schmidtUnimodularSymbol_eq_div`: canonical unimodular $\psi_s$.
- `Papers.«arxiv-2205.09105».mem_schmidtPlus_mul_of_isInnerMultiplier`: **Lemma 1**.
- `Papers.«arxiv-2205.09105».mem_schmidtPlus_iff_norm_hankel_eq`,
  `Papers.«arxiv-2205.09105».hankel_eq_hankel_smul_schmidtUnimodularSymbol_of_norm_eq`,
  `Papers.«arxiv-2205.09105».adjoint_hankel_comp_hankel_sub_sq_eq_neg_toeplitz`,
  `Papers.«arxiv-2205.09105».schmidtPlus_eq_ker_toeplitz_of_norm_eq`: **Theorem 2**.
- `Papers.«arxiv-2205.09105».schmidtPlus_le_schmidtPlus_unimodular`,
  `Papers.«arxiv-2205.09105».exists_inner_toeplitz_ker_sandwich`: **Theorem 3**.

## Source correspondence

- `main.tex` (`arXiv:2205.09105`), Section 3:
  - Line 312: `ae_mul_conj_eq_of_isSchmidtPair`, `ae_norm_eq_of_isSchmidtPair`,
    `schmidtUnimodularSymbol`, `ae_norm_schmidtUnimodularSymbol_eq_one`,
    `ae_schmidtUnimodularSymbol_eq_div`.
  - Lines 326–385 (**Theorem 2**): `mem_schmidtPlus_iff_norm_hankel_eq`,
    `mem_schmidtPlus_of_isInnerMultiplier_toeplitz_mem_of_norm_eq`,
    `hankel_eq_hankel_smul_schmidtUnimodularSymbol_of_norm_eq`,
    `adjoint_hankel_comp_hankel_sub_sq_eq_neg_toeplitz`, `schmidtPlus_eq_ker_toeplitz_of_norm_eq`.
  - Lines 401–411 (**Lemma 1**): `mem_schmidtPlus_mul_of_isInnerMultiplier`.
  - Lines 388–394, 413–460 (**Theorem 3**): `isSchmidtPair_smul_schmidtUnimodularSymbol`,
    `schmidtPlus_le_schmidtPlus_unimodular`, `exists_inner_toeplitz_ker_sandwich`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap MeasureTheory Metric Submodule TauCeti
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal

namespace Papers.arxiv_2205_09105

/-! ### Multiplicative Hankel Intertwining and Hardy Inner-Product Helpers -/

private lemma hardy_inner_smul_right (x y : HardySpace) (c : ℂ) :
    ⟪x, c • y⟫_ℂ = c * ⟪x, y⟫_ℂ :=
  inner_smul_right (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
    (y : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) c

private lemma hardy_inner_smul_left (x y : HardySpace) (c : ℂ) :
    ⟪c • x, y⟫_ℂ = starRingEnd ℂ c * ⟪x, y⟫_ℂ :=
  inner_smul_left (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
    (y : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) c

private lemma hardy_inner_self (x : HardySpace) :
    ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  simp [Complex.ofReal_pow]

private lemma hardyOrth_inner_self (x : ↥hardySubmoduleᗮ) :
    ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  simp [Complex.ofReal_pow]

private lemma schmidtPlus_congr_hankel {ψ₁ ψ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {s : ℝ} (h : hankel ψ₁ = hankel ψ₂) :
    schmidtPlus ψ₁ s = schmidtPlus ψ₂ s := by
  ext x
  rw [mem_schmidtPlus_iff, mem_schmidtPlus_iff]
  exact (congrArg (fun T : HardySpace →L[ℂ] ↥hardySubmoduleᗮ ↦
    (T†) (T x) = ((s ^ 2 : ℝ) : ℂ) • x) h).to_iff

private lemma smul_smul_lp (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    a • (b • f) = (a * b) • f := by
  rw [← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply, ← comp_apply,
    Lp.multiplicationOperator_comp_multiplicationOperator, Lp.multiplicationOperator_apply]

private lemma hankel_toeplitz_of_mem_hardyMultiplierAlgebra
    (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (ha : a ∈ hardyMultiplierAlgebra)
    (f : HardySpace) :
    hankel ψ (toeplitz a f) = hankel (a * ψ) f := by
  apply Subtype.ext
  rw [TauCeti.coe_hankel_apply, TauCeti.coe_hankel_apply,
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha, Lp.multiplicationOperator_apply,
    smul_smul_lp, mul_comm ψ a]

private lemma hankel_toeplitz_eq_proj_smul_hankel
    (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (ha : a ∈ hardyMultiplierAlgebra)
    (f : HardySpace) :
    hankel ψ (toeplitz a f) =
      hardySubmoduleᗮ.orthogonalProjectionOnto
        (a • (hankel ψ f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by
  apply Subtype.ext
  rw [TauCeti.coe_hankel_apply, ← Submodule.starProjection_orthogonal_val,
    Submodule.coe_orthogonalProjectionOnto_apply,
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha, Lp.multiplicationOperator_apply,
    smul_smul_lp, mul_comm ψ a, ← smul_smul_lp, ← TauCeti.coe_toeplitz_add_coe_hankel ψ f,
    ← Lp.multiplicationOperator_apply, map_add, map_add, Lp.multiplicationOperator_apply,
    Lp.multiplicationOperator_apply]
  have hmem : a • (toeplitz ψ f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) ∈ hardySubmodule := by
    rw [← Lp.multiplicationOperator_apply,
      ← TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha]
    exact (toeplitz a (toeplitz ψ f)).2
  have hzero : hardySubmoduleᗮ.starProjection
      (a • (toeplitz ψ f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact hmem
  rw [hzero, zero_add]

private lemma hankel_hardyShift_pow
    (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (n : ℕ) (f : HardySpace) :
    hankel ψ ((hardyShift ^ n) f) =
      hardySubmoduleᗮ.orthogonalProjectionOnto
        (fourierLp (T := 1) ∞ (n : ℤ) •
          (hankel ψ f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by
  rw [TauCeti.hardyShift_pow]
  exact hankel_toeplitz_eq_proj_smul_hankel ψ
    ((TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff (n : ℤ)).mpr (Int.natCast_nonneg n)) f

private lemma inner_toeplitz_eq_of_isInnerMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (f g : HardySpace) :
    ⟪toeplitz θ f, toeplitz θ g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (LinearIsometry.mk (toeplitz θ).toLinearMap
    (TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier hθ)).inner_map_map f g

/-! ### Unimodular Symbol $\psi_s = g / f$ and Independence of $s$-Pair -/

private lemma inner_fourierLp_smul_eq_fourierCoeff
    (u v : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (n : ℕ) :
    ⟪v, fourierLp (T := 1) ∞ (n : ℤ) • u⟫_ℂ =
      fourierCoeff (fun t ↦ u t * starRingEnd ℂ (v t)) (-(n : ℤ)) := by
  rw [L2.inner_def, fourierCoeff]
  refine integral_congr_ae ?_
  filter_upwards [Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ (n : ℤ)) u,
    coeFn_fourierLp (T := 1) ∞ (n : ℤ)] with t hmul hf
  rw [Lp.multiplicationOperator_apply] at hmul
  rw [hmul, smul_eq_mul, hf, RCLike.inner_apply, neg_neg, smul_eq_mul]
  ring

private lemma inner_fourierLp_smul_eq_of_isSchmidtPair
    {ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {s : ℝ} (hs : 0 < s)
    {f₁ f₂ : HardySpace} {g₁ g₂ : ↥hardySubmoduleᗮ}
    (h₁ : IsSchmidtPair ψ s f₁ g₁) (h₂ : IsSchmidtPair ψ s f₂ g₂) (n : ℕ) :
    ⟪(g₂ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
        fourierLp (T := 1) ∞ (n : ℤ) • (g₁ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))⟫_ℂ =
      ⟪(f₂ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
        fourierLp (T := 1) ∞ (n : ℤ) • (f₁ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))⟫_ℂ := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hlhs : ⟪g₂, hankel ψ ((hardyShift ^ n) f₁)⟫_ℂ =
      (s : ℂ) * ⟪(f₂ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
        fourierLp (T := 1) ∞ (n : ℤ) • (f₁ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, (isSchmidtPair_iff.mp h₂).2,
      hardy_inner_smul_left, Complex.conj_ofReal]
    congr 1
    change ⟪(f₂ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
      (((hardyShift ^ n) f₁ : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))⟫_ℂ = _
    rw [TauCeti.hardyShift_pow, TauCeti.coe_toeplitz_fourierLp_natCast_apply]
  have hrhs : ⟪g₂, hankel ψ ((hardyShift ^ n) f₁)⟫_ℂ =
      (s : ℂ) * ⟪(g₂ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
        fourierLp (T := 1) ∞ (n : ℤ) • (g₁ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))⟫_ℂ := by
    rw [hankel_hardyShift_pow, (isSchmidtPair_iff.mp h₁).1]
    change ⟪(g₂ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
      (hardySubmoduleᗮ.orthogonalProjectionOnto
        (fourierLp (T := 1) ∞ (n : ℤ) •
          ((s : ℂ) • (g₁ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))))) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))⟫_ℂ = _
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
      inner_sub_right,
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp g₂.2 _
        (Submodule.starProjection_apply_mem _ _)),
      sub_zero, ← Lp.multiplicationOperator_apply, map_smul, Lp.multiplicationOperator_apply,
      inner_smul_right]
  exact mul_left_cancel₀ hs' (hrhs.symm.trans hlhs)

/-- For any two $s$-Schmidt pairs $(f_1, g_1)$ and $(f_2, g_2)$ of $H_\psi$ ($s > 0$),
$g_1 \overline{g_2} = f_1 \overline{f_2}$ a.e. on $\mathbb{T}$. -/
theorem ae_mul_conj_eq_of_isSchmidtPair
    {ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {s : ℝ} (hs : 0 < s)
    {f₁ f₂ : HardySpace} {g₁ g₂ : ↥hardySubmoduleᗮ}
    (h₁ : IsSchmidtPair ψ s f₁ g₁) (h₂ : IsSchmidtPair ψ s f₂ g₂) :
    (fun t ↦ (g₁ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t *
        starRingEnd ℂ ((g₂ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t))
      =ᵐ[AddCircle.haarAddCircle (T := 1)]
    fun t ↦ (f₁ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t *
      starRingEnd ℂ ((f₂ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) := by
  have hint : ∀ u v : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)),
      Integrable (fun t ↦ u t * starRingEnd ℂ (v t)) (AddCircle.haarAddCircle (T := 1)) :=
    fun u v ↦ (Lp.memLp u).integrable_mul
      ((Lp.memLp (star v)).ae_eq (Lp.coeFn_star v))
  refine Integrable.ae_eq_of_forall_fourierCoeff_eq (hint g₁ g₂) (hint f₁ f₂) fun k ↦ ?_
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk with n
    have hswap := inner_fourierLp_smul_eq_of_isSchmidtPair hs h₂ h₁ n
    rw [inner_fourierLp_smul_eq_fourierCoeff, inner_fourierLp_smul_eq_fourierCoeff] at hswap
    have hconj := congrArg (starRingEnd ℂ) hswap
    have hstar : ∀ (u v : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
        starRingEnd ℂ (fourierCoeff (fun t ↦ v t * starRingEnd ℂ (u t)) (-(n : ℤ))) =
          fourierCoeff (fun t ↦ u t * starRingEnd ℂ (v t)) (n : ℤ) := fun u v ↦ by
      rw [fourierCoeff, fourierCoeff, ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [neg_neg, smul_eq_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [mul_comm ((starRingEnd ℂ) (v t))]
      congr 1
      rw [fourier_apply, fourier_apply, neg_zsmul, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
    rw [hstar g₁ g₂, hstar f₁ f₂] at hconj
    exact hconj
  · have hnn : 0 ≤ -k := by omega
    lift -k to ℕ using hnn with n hn
    have hk_eq : k = -(n : ℤ) := by omega
    rw [hk_eq]
    have hdirect := inner_fourierLp_smul_eq_of_isSchmidtPair hs h₁ h₂ n
    rwa [inner_fourierLp_smul_eq_fourierCoeff, inner_fourierLp_smul_eq_fourierCoeff] at hdirect

/-- Every $s$-Schmidt pair $(f, g)$ of $H_\psi$ ($s > 0$) satisfies $|g| = |f|$ a.e. on
$\mathbb{T}$. -/
theorem ae_norm_eq_of_isSchmidtPair
    {ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {s : ℝ} (hs : 0 < s)
    {f : HardySpace} {g : ↥hardySubmoduleᗮ} (h : IsSchmidtPair ψ s f g) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      ‖(g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖ =
        ‖(f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖ := by
  filter_upwards [ae_mul_conj_eq_of_isSchmidtPair hs h h] with t ht
  rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq] at ht
  have hsq : ‖(g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖ ^ 2 =
      ‖(f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖ ^ 2 := Complex.ofReal_injective ht
  nlinarith [norm_nonneg ((g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t),
    norm_nonneg ((f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)]

private lemma memLp_top_div_of_ae_norm_eq_one
    (u v : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
    (hnorm : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ‖u t / v t‖ = 1) :
    MemLp (fun t ↦ u t / v t) ∞ (AddCircle.haarAddCircle (T := 1)) :=
  memLp_top_of_bound
    (((Lp.aestronglyMeasurable u).aemeasurable.div
      (Lp.aestronglyMeasurable v).aemeasurable).aestronglyMeasurable)
    1 (hnorm.mono fun _ ht ↦ ht.le)

private lemma schmidtUnimodularSymbol_aux
    (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (s : ℝ) (hs : IsSingularValue ψ s) :
    ∃ (f₀ : HardySpace) (g₀ : ↥hardySubmoduleᗮ),
      IsSchmidtPair ψ s f₀ g₀ ∧ f₀ ≠ 0 ∧
        MemLp (fun t ↦ (g₀ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t /
          (f₀ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)
          ∞ (AddCircle.haarAddCircle (T := 1)) ∧
        ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
          ‖(g₀ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t /
            (f₀ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖ = 1 := by
  have ⟨hs_pos, hs_ne⟩ := isSingularValue_iff.mp hs
  obtain ⟨f₀, hf₀_mem, hf₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs_ne
  have hpair : IsSchmidtPair ψ s f₀ (((s : ℂ)⁻¹) • hankel ψ f₀) :=
    (mem_schmidtPlus_iff_isSchmidtPair hs_pos f₀).mp hf₀_mem
  have hnorm : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      ‖((((s : ℂ)⁻¹) • hankel ψ f₀ : ↥hardySubmoduleᗮ) :
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t /
        (f₀ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖ = 1 := by
    filter_upwards [ae_norm_eq_of_isSchmidtPair hs_pos hpair, HardySpace.ae_ne_zero hf₀_ne]
      with t hgn hfn
    rw [norm_div, hgn, div_self (norm_ne_zero_iff.mpr hfn)]
  exact ⟨f₀, ((s : ℂ)⁻¹) • hankel ψ f₀, hpair, hf₀_ne,
    memLp_top_div_of_ae_norm_eq_one _ _ hnorm, hnorm⟩

/-- The canonical unimodular symbol $\psi_s = g / f \in L^\infty(\mathbb{T})$ associated to a
singular value $s > 0$ of $H_\psi$, independent of the choice of nonzero $s$-Schmidt pair
$(f, g)$. -/
def schmidtUnimodularSymbol (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (s : ℝ)
    (hs : IsSingularValue ψ s) : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  (schmidtUnimodularSymbol_aux ψ s hs).choose_spec.choose_spec.2.2.1.toLp _

/-- The unimodular symbol $\psi_s$ satisfies $|\psi_s| = 1$ a.e. on $\mathbb{T}$. -/
theorem ae_norm_schmidtUnimodularSymbol_eq_one
    (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (s : ℝ) (hs : IsSingularValue ψ s) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ‖(schmidtUnimodularSymbol ψ s hs) t‖ = 1 := by
  have hspec := (schmidtUnimodularSymbol_aux ψ s hs).choose_spec.choose_spec
  filter_upwards [hspec.2.2.1.coeFn_toLp, hspec.2.2.2] with t ht h1
  rwa [schmidtUnimodularSymbol, ht]

/-- Every $s$-Schmidt pair $(f, g)$ of $H_\psi$ satisfies $\psi_s f = g$ a.e. on $\mathbb{T}$. -/
theorem ae_schmidtUnimodularSymbol_mul_eq
    (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (s : ℝ) (hs : IsSingularValue ψ s)
    {f : HardySpace} {g : ↥hardySubmoduleᗮ} (hfg : IsSchmidtPair ψ s f g) :
    (fun t ↦ (schmidtUnimodularSymbol ψ s hs) t *
        (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)
      =ᵐ[AddCircle.haarAddCircle (T := 1)]
    fun t ↦ (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t := by
  have hs_pos : 0 < s := (isSingularValue_iff.mp hs).1
  set f₀ := (schmidtUnimodularSymbol_aux ψ s hs).choose
  set g₀ := (schmidtUnimodularSymbol_aux ψ s hs).choose_spec.choose
  have hspec := (schmidtUnimodularSymbol_aux ψ s hs).choose_spec.choose_spec
  have hpair₀ : IsSchmidtPair ψ s f₀ g₀ := hspec.1
  have hf₀_ne : f₀ ≠ 0 := hspec.2.1
  filter_upwards [hspec.2.2.1.coeFn_toLp,
    ae_mul_conj_eq_of_isSchmidtPair hs_pos hfg hpair₀,
    ae_mul_conj_eq_of_isSchmidtPair hs_pos hpair₀ hpair₀,
    HardySpace.ae_ne_zero hf₀_ne] with t hψ h1 h2 hne
  rw [schmidtUnimodularSymbol, hψ]
  set a := (f₀ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t
  set b := (g₀ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t
  set c := (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t
  set d := (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t
  have hne' : a * starRingEnd ℂ a ≠ 0 :=
    mul_ne_zero hne ((map_ne_zero (starRingEnd ℂ)).mpr hne)
  apply mul_right_cancel₀ hne'
  calc (b / a * c) * (a * starRingEnd ℂ a)
      = b * (c * starRingEnd ℂ a) := by field_simp [hne]
    _ = b * (d * starRingEnd ℂ b) := by rw [← h1]
    _ = d * (b * starRingEnd ℂ b) := by ring
    _ = d * (a * starRingEnd ℂ a) := by rw [h2]

/-- Independence of $\psi_s$ from the choice of nonzero $s$-Schmidt pair: for any $s$-Schmidt pair
$(f, g)$ with $f \neq 0$, $\psi_s = g / f$ a.e. on $\mathbb{T}$. -/
theorem ae_schmidtUnimodularSymbol_eq_div
    (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (s : ℝ) (hs : IsSingularValue ψ s)
    {f : HardySpace} {g : ↥hardySubmoduleᗮ} (hfg : IsSchmidtPair ψ s f g) (hf : f ≠ 0) :
    (schmidtUnimodularSymbol ψ s hs : UnitAddCircle → ℂ)
      =ᵐ[AddCircle.haarAddCircle (T := 1)]
    fun t ↦ (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t /
      (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t := by
  filter_upwards [ae_schmidtUnimodularSymbol_mul_eq ψ s hs hfg, HardySpace.ae_ne_zero hf]
    with t hmul hne
  exact (eq_div_iff hne).mpr hmul

/-- In $L^2(\mathbb{T})$, every $s$-Schmidt pair $(f, g)$ satisfies $\psi_s \cdot f = g$. -/
theorem schmidtUnimodularSymbol_smul_eq
    (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (s : ℝ) (hs : IsSingularValue ψ s)
    {f : HardySpace} {g : ↥hardySubmoduleᗮ} (hfg : IsSchmidtPair ψ s f g) :
    schmidtUnimodularSymbol ψ s hs • (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
  apply Lp.ext
  filter_upwards [Lp.multiplicationOperator_ae (schmidtUnimodularSymbol ψ s hs)
      (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
    ae_schmidtUnimodularSymbol_mul_eq ψ s hs hfg] with t hmul heq
  rw [Lp.multiplicationOperator_apply] at hmul
  rw [hmul, smul_eq_mul, heq]

/-- In $L^2(\mathbb{T})$, every $s$-Schmidt pair $(f, g)$ satisfies $\overline{\psi_s} \cdot g = f$.
-/
theorem star_schmidtUnimodularSymbol_smul_eq
    (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (s : ℝ) (hs : IsSingularValue ψ s)
    {f : HardySpace} {g : ↥hardySubmoduleᗮ} (hfg : IsSchmidtPair ψ s f g) :
    star (schmidtUnimodularSymbol ψ s hs) • (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
  apply Lp.ext
  filter_upwards [Lp.multiplicationOperator_ae (star (schmidtUnimodularSymbol ψ s hs))
      (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
    Lp.coeFn_star (schmidtUnimodularSymbol ψ s hs),
    ae_schmidtUnimodularSymbol_mul_eq ψ s hs hfg,
    ae_norm_schmidtUnimodularSymbol_eq_one ψ s hs] with t hmul hstar hmul_fg hnorm
  rw [Lp.multiplicationOperator_apply] at hmul
  rw [hmul, smul_eq_mul, hstar, Pi.star_apply, ← hmul_fg, ← mul_assoc]
  have h1 : star ((schmidtUnimodularSymbol ψ s hs) t) * (schmidtUnimodularSymbol ψ s hs) t = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hnorm]
    norm_num
  rw [h1, one_mul]

/-- Every $s$-Schmidt pair of $H_\psi$ is also an $s$-Schmidt pair of $H_{s\psi_s}$. -/
theorem isSchmidtPair_smul_schmidtUnimodularSymbol
    {ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {s : ℝ} (hs : IsSingularValue ψ s)
    {f : HardySpace} {g : ↥hardySubmoduleᗮ} (hfg : IsSchmidtPair ψ s f g) :
    IsSchmidtPair ((s : ℂ) • schmidtUnimodularSymbol ψ s hs) s f g := by
  rw [isSchmidtPair_iff]
  refine ⟨?_, ?_⟩
  · apply Subtype.ext
    rw [TauCeti.coe_hankel_apply, ← Submodule.starProjection_orthogonal_val,
      ← Lp.multiplicationOperator_apply, Lp.multiplicationOperator_smul, smul_apply,
      Lp.multiplicationOperator_apply, schmidtUnimodularSymbol_smul_eq ψ s hs hfg,
      Submodule.coe_smul]
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.smul_mem _ _ g.2)
  · apply Subtype.ext
    rw [TauCeti.adjoint_hankel]
    simp only [comp_apply, Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply,
      Lp.multiplicationOperator_apply]
    have hstar : star ((s : ℂ) • schmidtUnimodularSymbol ψ s hs) =
        (s : ℂ) • star (schmidtUnimodularSymbol ψ s hs) := by
      rw [star_smul, Complex.star_def, Complex.conj_ofReal]
    rw [hstar, ← Lp.multiplicationOperator_apply, Lp.multiplicationOperator_smul, smul_apply,
      Lp.multiplicationOperator_apply, star_schmidtUnimodularSymbol_smul_eq ψ s hs hfg,
      Submodule.coe_smul]
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.smul_mem _ _ f.2)

/-- The Schmidt subspace inclusion $E_s^+(H_\psi) \subseteq E_s^+(H_{s\psi_s})$. -/
theorem schmidtPlus_le_schmidtPlus_unimodular
    (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) {s : ℝ} (hs : IsSingularValue ψ s) :
    schmidtPlus ψ s ≤ schmidtPlus ((s : ℂ) • schmidtUnimodularSymbol ψ s hs) s := by
  intro f hf
  exact (isSchmidtPair_smul_schmidtUnimodularSymbol hs
    ((mem_schmidtPlus_iff_isSchmidtPair (isSingularValue_iff.mp hs).1 f).mp hf)).mem_schmidtPlus

/-- On $E_s^+(H_\psi)$, the Hankel operators $H_\psi$ and $H_{s\psi_s}$ agree. -/
theorem hankel_eq_hankel_smul_schmidtUnimodularSymbol_of_mem_schmidtPlus
    {ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {s : ℝ} (hs : IsSingularValue ψ s)
    {f : HardySpace} (hf : f ∈ schmidtPlus ψ s) :
    hankel ψ f = hankel ((s : ℂ) • schmidtUnimodularSymbol ψ s hs) f := by
  have hs_pos : 0 < s := (isSingularValue_iff.mp hs).1
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hpair := isSchmidtPair_smul_schmidtUnimodularSymbol hs
    ((mem_schmidtPlus_iff_isSchmidtPair hs_pos f).mp hf)
  rw [(isSchmidtPair_iff.mp hpair).1, smul_smul, mul_inv_cancel₀ hs', one_smul]

/-! ### Lemma 1 -/

/-- **Lemma 1** (`arXiv:2205.09105`, Section 3): If $\theta$ is an inner multiplier and
$\theta f \in E_s^+(H_\psi)$, then $f \in E_s^+(H_{\theta\psi})$. -/
theorem mem_schmidtPlus_mul_of_isInnerMultiplier
    {ψ θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {s : ℝ} {f : HardySpace}
    (hθ : IsInnerMultiplier θ) (hf : toeplitz θ f ∈ schmidtPlus ψ s) :
    f ∈ schmidtPlus (θ * ψ) s := by
  rw [mem_schmidtPlus_iff] at hf ⊢
  apply ext_inner_left ℂ
  intro g
  calc ⟪g, ((hankel (θ * ψ))†) (hankel (θ * ψ) f)⟫_ℂ
      = ⟪hankel (θ * ψ) g, hankel (θ * ψ) f⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = ⟪hankel ψ (toeplitz θ g), hankel ψ (toeplitz θ f)⟫_ℂ := by
          rw [hankel_toeplitz_of_mem_hardyMultiplierAlgebra ψ hθ.mem_hardyMultiplierAlgebra g,
            hankel_toeplitz_of_mem_hardyMultiplierAlgebra ψ hθ.mem_hardyMultiplierAlgebra f]
    _ = ⟪toeplitz θ g, ((hankel ψ)†) (hankel ψ (toeplitz θ f))⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = ⟪toeplitz θ g, ((s ^ 2 : ℝ) : ℂ) • toeplitz θ f⟫_ℂ := by rw [hf]
    _ = ((s ^ 2 : ℝ) : ℂ) * ⟪toeplitz θ g, toeplitz θ f⟫_ℂ := hardy_inner_smul_right _ _ _
    _ = ((s ^ 2 : ℝ) : ℂ) * ⟪g, f⟫_ℂ := by rw [inner_toeplitz_eq_of_isInnerMultiplier hθ]
    _ = ⟪g, ((s ^ 2 : ℝ) : ℂ) • f⟫_ℂ := (hardy_inner_smul_right _ _ _).symm

/-! ### Theorem 2: Schmidt Space for $s = \|H_\psi\|$ as a Toeplitz Kernel -/

private lemma hardy_apply_eq_zero_of_nonneg_of_inner_eq_zero
    (A : HardySpace →L[ℂ] HardySpace)
    (hsa : ∀ x y : HardySpace, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ)
    (hnn : ∀ x : HardySpace, 0 ≤ (⟪x, A x⟫_ℂ).re)
    {f : HardySpace} (hf : ⟪f, A f⟫_ℂ = 0) : A f = 0 := by
  let u : HardySpace := A f
  let c : ℝ := (⟪u, A u⟫_ℂ).re
  have hc : 0 ≤ c := hnn u
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * ‖u‖ ^ 2 + t ^ 2 * c := fun t ↦ by
    have hpos := hnn (f + (t : ℂ) • u)
    have hexp : ⟪f + (t : ℂ) • u, A (f + (t : ℂ) • u)⟫_ℂ =
        (((2 * t * ‖u‖ ^ 2 : ℝ) : ℂ)) + (t : ℂ) ^ 2 * ⟪u, A u⟫_ℂ := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        hardy_inner_smul_left, hardy_inner_smul_right, hardy_inner_smul_left,
        hardy_inner_smul_right, Complex.conj_ofReal, hf, zero_add, ← hsa f u]
      change (t : ℂ) * ⟪u, u⟫_ℂ + ((t : ℂ) * ⟪u, u⟫_ℂ + (t : ℂ) * ((t : ℂ) * ⟪u, A u⟫_ℂ)) = _
      rw [hardy_inner_self]; push_cast; ring
    rwa [hexp, Complex.add_re, Complex.ofReal_re, ← Complex.ofReal_pow,
      Complex.re_ofReal_mul] at hpos
  by_contra hu_ne
  have ha : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  have hc1 : c + 1 ≠ 0 := by linarith
  have hmul : 0 ≤ (2 * (-(‖u‖ ^ 2) / (c + 1)) * ‖u‖ ^ 2 +
      (-(‖u‖ ^ 2) / (c + 1)) ^ 2 * c) * (c + 1) ^ 2 :=
    mul_nonneg (hquad (-(‖u‖ ^ 2) / (c + 1))) (sq_nonneg _)
  have hsimp : (2 * (-(‖u‖ ^ 2) / (c + 1)) * ‖u‖ ^ 2 +
      (-(‖u‖ ^ 2) / (c + 1)) ^ 2 * c) * (c + 1) ^ 2 = -(‖u‖ ^ 2) ^ 2 * (c + 2) := by
    field_simp [hc1]; ring
  rw [hsimp] at hmul
  nlinarith [sq_pos_of_pos ha]

/-- Equivalence (i) $\iff$ (ii) in the proof of Theorem 2: when $s = \|H_\psi\| > 0$,
$f \in E_s^+(H_\psi)$ if and only if $\|H_\psi f\| = s \|f\|$. -/
theorem mem_schmidtPlus_iff_norm_hankel_eq
    {ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {s : ℝ}
    (hs_pos : 0 < s) (hs_norm : ‖hankel ψ‖ = s) (f : HardySpace) :
    f ∈ schmidtPlus ψ s ↔ ‖hankel ψ f‖ = s * ‖f‖ := by
  constructor
  · intro hf
    rw [mem_schmidtPlus_iff] at hf
    have hle : ‖hankel ψ f‖ ≤ s * ‖f‖ := by
      simpa only [hs_norm] using (hankel ψ).le_opNorm f
    have hge : s ^ 2 * ‖f‖ ≤ s * ‖hankel ψ f‖ := by
      calc s ^ 2 * ‖f‖
          = ‖((s ^ 2 : ℝ) : ℂ) • f‖ := by
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg s)]
        _ = ‖((hankel ψ)†) (hankel ψ f)‖ := by rw [← hf]
        _ ≤ ‖(hankel ψ)†‖ * ‖hankel ψ f‖ := ((hankel ψ)†).le_opNorm _
        _ = s * ‖hankel ψ f‖ := by rw [ContinuousLinearMap.adjoint.norm_map, hs_norm]
    exact le_antisymm hle (by nlinarith)
  · intro hnorm
    rw [mem_schmidtPlus_iff]
    let A : HardySpace →L[ℂ] HardySpace :=
      ((s ^ 2 : ℝ) : ℂ) • (1 : HardySpace →L[ℂ] HardySpace) - (hankel ψ)† ∘L hankel ψ
    have hA_inner : ∀ g : HardySpace,
        ⟪g, A g⟫_ℂ = (((s ^ 2 * ‖g‖ ^ 2 - ‖hankel ψ g‖ ^ 2 : ℝ) : ℂ)) := fun g ↦ by
      have h1 : ⟪g, ((s ^ 2 : ℝ) : ℂ) • g⟫_ℂ = ((s ^ 2 * ‖g‖ ^ 2 : ℝ) : ℂ) := by
        rw [hardy_inner_smul_right, hardy_inner_self]; push_cast; ring
      have h2 : ⟪g, ((hankel ψ)†) (hankel ψ g)⟫_ℂ = ((‖hankel ψ g‖ ^ 2 : ℝ) : ℂ) := by
        rw [ContinuousLinearMap.adjoint_inner_right, hardyOrth_inner_self]
      have h3 : ⟪g, A g⟫_ℂ =
          ⟪g, ((s ^ 2 : ℝ) : ℂ) • g⟫_ℂ - ⟪g, ((hankel ψ)†) (hankel ψ g)⟫_ℂ := by
        simp only [A, sub_apply, smul_apply, one_apply_eq_self, comp_apply, inner_sub_right]
      exact h3.trans ((congrArg₂ (· - ·) h1 h2).trans (Complex.ofReal_sub _ _).symm)
    have hA_nonneg : ∀ g : HardySpace, 0 ≤ (⟪g, A g⟫_ℂ).re := fun g ↦ by
      rw [hA_inner, Complex.ofReal_re]
      have h1 : ‖hankel ψ g‖ ≤ s * ‖g‖ := by
        simpa only [hs_norm] using (hankel ψ).le_opNorm g
      nlinarith [norm_nonneg (hankel ψ g), mul_nonneg hs_pos.le (norm_nonneg g)]
    have hA_sa : ∀ x y : HardySpace, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := fun x y ↦ by
      have h1 : ⟪((s ^ 2 : ℝ) : ℂ) • x, y⟫_ℂ = ⟪x, ((s ^ 2 : ℝ) : ℂ) • y⟫_ℂ := by
        rw [hardy_inner_smul_left, hardy_inner_smul_right, Complex.conj_ofReal]
      have h2 : ⟪((hankel ψ)†) (hankel ψ x), y⟫_ℂ = ⟪x, ((hankel ψ)†) (hankel ψ y)⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left (hankel ψ) y (hankel ψ x)).trans
          (ContinuousLinearMap.adjoint_inner_right (hankel ψ) x (hankel ψ y)).symm
      simp only [A, sub_apply, smul_apply, one_apply_eq_self, comp_apply, inner_sub_left,
        inner_sub_right]
      exact congrArg₂ (· - ·) h1 h2
    have hAf_zero : ⟪f, A f⟫_ℂ = 0 := by rw [hA_inner, hnorm]; norm_cast; ring
    have hzero : A f = 0 :=
      hardy_apply_eq_zero_of_nonneg_of_inner_eq_zero A hA_sa hA_nonneg hAf_zero
    exact (sub_eq_zero.mp (show ((s ^ 2 : ℝ) : ℂ) • f - ((hankel ψ)†) (hankel ψ f) = 0 from
      hzero)).symm

/-- When $s = \|H_\psi\| > 0$ and $\theta$ is inner, dividing out $\theta$ preserves membership in
$E_s^+(H_\psi)$. -/
theorem mem_schmidtPlus_of_isInnerMultiplier_toeplitz_mem_of_norm_eq
    {ψ θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {s : ℝ}
    (hs_pos : 0 < s) (hs_norm : ‖hankel ψ‖ = s)
    (hθ : IsInnerMultiplier θ) {f : HardySpace}
    (hf : toeplitz θ f ∈ schmidtPlus ψ s) :
    f ∈ schmidtPlus ψ s := by
  rw [mem_schmidtPlus_iff_norm_hankel_eq hs_pos hs_norm] at hf ⊢
  have hle : ‖hankel ψ f‖ ≤ s * ‖f‖ := by
    simpa only [hs_norm] using (hankel ψ).le_opNorm f
  have hge : s * ‖f‖ ≤ ‖hankel ψ f‖ := by
    calc s * ‖f‖
        = s * ‖toeplitz θ f‖ := by
            rw [TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier hθ f]
      _ = ‖hankel ψ (toeplitz θ f)‖ := hf.symm
      _ = ‖hardySubmoduleᗮ.orthogonalProjectionOnto
            (θ • (hankel ψ f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))))‖ := by
            rw [hankel_toeplitz_eq_proj_smul_hankel ψ hθ.mem_hardyMultiplierAlgebra f]
      _ ≤ ‖θ • (hankel ψ f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))‖ :=
            hardySubmoduleᗮ.norm_orthogonalProjectionOnto_apply_le _
      _ = ‖hankel ψ f‖ := by
            rw [← Lp.multiplicationOperator_apply,
              Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one hθ.ae_norm_eq_one]
            rfl
  exact le_antisymm hle hge

/-- When $s = \|H_\psi\| > 0$ is a singular value of $H_\psi$, the Hankel operator $H_\psi$ agrees
with the constant-modulus-symbol Hankel operator $H_{s\psi_s}$. -/
theorem hankel_eq_hankel_smul_schmidtUnimodularSymbol_of_norm_eq
    {ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {s : ℝ}
    (hs : IsSingularValue ψ s) (hs_norm : ‖hankel ψ‖ = s) :
    hankel ψ = hankel ((s : ℂ) • schmidtUnimodularSymbol ψ s hs) := by
  have ⟨hs_pos, hs_ne⟩ := isSingularValue_iff.mp hs
  obtain ⟨f, hf_mem, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs_ne
  obtain ⟨b, u, F, hb, hu, hF_outer, hf_eq⟩ := TauCeti.exists_canonical_factorization hf_ne
  have hθ : IsInnerMultiplier (b * u) := hb.isInnerMultiplier.mul hu.isInnerMultiplier
  have hθF : toeplitz (b * u) F = f := by
    rw [hf_eq]
    apply Subtype.ext
    rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra,
      TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
        hb.isInnerMultiplier.mem_hardyMultiplierAlgebra,
      TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
        hu.isInnerMultiplier.mem_hardyMultiplierAlgebra,
      ← comp_apply, Lp.multiplicationOperator_comp_multiplicationOperator]
  have hF_mem : F ∈ schmidtPlus ψ s :=
    mem_schmidtPlus_of_isInnerMultiplier_toeplitz_mem_of_norm_eq hs_pos hs_norm hθ
      (hθF.symm ▸ hf_mem)
  let δ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
    ψ - (s : ℂ) • schmidtUnimodularSymbol ψ s hs
  let K : Submodule ℂ HardySpace :=
    LinearMap.ker (hankel δ : HardySpace →ₗ[ℂ] ↥hardySubmoduleᗮ)
  have hF_ker : F ∈ K := by
    change hankel δ F = 0
    simp only [δ, map_sub, sub_apply, sub_eq_zero]
    exact hankel_eq_hankel_smul_schmidtUnimodularSymbol_of_mem_schmidtPlus hs hF_mem
  have hK_pow : ∀ n : ℕ, (hardyShift ^ n) F ∈ K := fun n ↦ by
    change hankel δ ((hardyShift ^ n) F) = 0
    rw [hankel_hardyShift_pow, show hankel δ F = 0 from hF_ker, Submodule.coe_zero,
      ← Lp.multiplicationOperator_apply, map_zero, map_zero]
  have hspan_le : Submodule.span ℂ (Set.range fun n : ℕ ↦ (hardyShift ^ n) F) ≤ K :=
    Submodule.span_le.mpr (by rintro _ ⟨n, rfl⟩; exact hK_pow n)
  have hK_closed : IsClosed (K : Set HardySpace) :=
    isClosed_eq (hankel δ).continuous continuous_const
  have hK_top : K = ⊤ := eq_top_iff.mpr <|
    (TauCeti.isOuterHardy_iff.mp hF_outer).2 ▸
      Submodule.topologicalClosure_minimal _ hspan_le hK_closed
  ext1 x
  have hx_mem : x ∈ K := hK_top ▸ Submodule.mem_top
  have hx : hankel δ x = 0 := hx_mem
  simp only [δ, map_sub, sub_apply, sub_eq_zero] at hx
  exact hx

/-- Operator identity $H_\varphi^* H_\varphi - s^2 I = -T_\varphi^* T_\varphi$ for any
$\varphi \in L^\infty(\mathbb{T})$ with constant modulus $|\varphi| = s$ a.e. -/
theorem adjoint_hankel_comp_hankel_sub_sq_eq_neg_toeplitz
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {s : ℝ}
    (hφ : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ‖φ t‖ = s) :
    (hankel φ)† ∘L hankel φ - ((s ^ 2 : ℝ) : ℂ) • (1 : HardySpace →L[ℂ] HardySpace) =
      -((toeplitz φ)† ∘L toeplitz φ) := by
  have hprod : star φ * φ =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun _ ↦ ((s ^ 2 : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_mul (star φ) φ, Lp.coeFn_star φ, hφ] with t hmul hstar hn
    rw [hmul, Pi.mul_apply, hstar, Pi.star_apply, Complex.star_def, Complex.conj_mul', hn,
      Complex.ofReal_pow]
  have hsum : (hankel φ)† ∘L hankel φ + (toeplitz φ)† ∘L toeplitz φ =
      ((s ^ 2 : ℝ) : ℂ) • (1 : HardySpace →L[ℂ] HardySpace) := by
    ext1 f
    apply Subtype.ext
    simp only [add_apply, comp_apply, smul_apply, one_apply_eq_self, Submodule.coe_add,
      Submodule.coe_smul]
    rw [TauCeti.adjoint_hankel, TauCeti.adjoint_toeplitz, TauCeti.toeplitz_apply]
    simp only [comp_apply, Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply,
      Lp.multiplicationOperator_apply]
    have hmul : star φ • (φ • (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) =
        ((s ^ 2 : ℝ) : ℂ) • (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
      rw [smul_smul_lp, ← Lp.multiplicationOperator_apply,
        Lp.multiplicationOperator_of_ae_eq_const hprod, smul_apply, ContinuousLinearMap.id_apply]
    rw [← map_add, ← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply, ← map_add,
      Lp.multiplicationOperator_apply, add_comm, TauCeti.coe_toeplitz_add_coe_hankel, hmul]
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.smul_mem _ _ f.2)
  rw [← hsum]
  abel

/-- For any $\varphi \in L^\infty(\mathbb{T})$ with constant modulus $|\varphi| = s$ a.e.,
$E_s^+(H_\varphi) = \ker T_\varphi$. -/
theorem schmidtPlus_eq_ker_toeplitz_of_ae_norm_eq
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {s : ℝ}
    (hφ : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ‖φ t‖ = s) :
    schmidtPlus φ s = LinearMap.ker (toeplitz φ : HardySpace →ₗ[ℂ] HardySpace) := by
  ext f
  rw [schmidtPlus_def, LinearMap.mem_ker, LinearMap.mem_ker]
  change ((hankel φ)† ∘L hankel φ -
    ((s ^ 2 : ℝ) : ℂ) • (1 : HardySpace →L[ℂ] HardySpace)) f = 0 ↔ toeplitz φ f = 0
  rw [adjoint_hankel_comp_hankel_sub_sq_eq_neg_toeplitz hφ, neg_apply, neg_eq_zero, comp_apply]
  constructor
  · intro h
    have hinner : ⟪toeplitz φ f, toeplitz φ f⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, h, inner_zero_right]
    exact inner_self_eq_zero.mp hinner
  · intro h
    rw [h, map_zero]

/-- **Theorem 2** (`arXiv:2205.09105`, Section 3): If $s = \|H_\psi\| > 0$ is a singular value of
$H_\psi$ and $f \in E_s^+(H_\psi)$ is nonzero, then $E_s^+(H_\psi) = \ker T_\varphi$ for
$\varphi = H_\psi f / f \in L^\infty(\mathbb{T})$. -/
theorem schmidtPlus_eq_ker_toeplitz_of_norm_eq
    {ψ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {s : ℝ}
    (hs : IsSingularValue ψ s) (hs_norm : ‖hankel ψ‖ = s)
    {f : HardySpace} (hf_mem : f ∈ schmidtPlus ψ s) (hf_ne : f ≠ 0)
    (hφ : (φ : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ ((hankel ψ f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) /
        ((f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)) :
    schmidtPlus ψ s =
      LinearMap.ker (toeplitz φ : HardySpace →ₗ[ℂ] HardySpace) := by
  have hs_pos : 0 < s := (isSingularValue_iff.mp hs).1
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hpair : IsSchmidtPair ψ s f (((s : ℂ)⁻¹) • hankel ψ f) :=
    (mem_schmidtPlus_iff_isSchmidtPair hs_pos f).mp hf_mem
  have hφ_eq : φ = (s : ℂ) • schmidtUnimodularSymbol ψ s hs := by
    apply Lp.ext
    filter_upwards [hφ,
      Lp.coeFn_smul (s : ℂ) (schmidtUnimodularSymbol ψ s hs),
      ae_schmidtUnimodularSymbol_eq_div ψ s hs hpair hf_ne,
      Lp.coeFn_smul ((s : ℂ)⁻¹) (hankel ψ f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))]
      with t ht hsmul hdiv hg
    rw [ht, hsmul, Pi.smul_apply, smul_eq_mul, hdiv, Submodule.coe_smul, hg, Pi.smul_apply,
      smul_eq_mul, mul_div_assoc', ← mul_assoc, mul_inv_cancel₀ hs', one_mul]
  have hhankel : hankel ψ = hankel φ := by
    rw [hφ_eq]
    exact hankel_eq_hankel_smul_schmidtUnimodularSymbol_of_norm_eq hs hs_norm
  have hschmidt : schmidtPlus ψ s = schmidtPlus φ s := schmidtPlus_congr_hankel hhankel
  have hφ_norm : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ‖φ t‖ = s := by
    rw [hφ_eq]
    filter_upwards [Lp.coeFn_smul (s : ℂ) (schmidtUnimodularSymbol ψ s hs),
      ae_norm_schmidtUnimodularSymbol_eq_one ψ s hs] with t hsmul h1
    rw [hsmul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hs_pos.le, h1, mul_one]
  rw [hschmidt]
  exact schmidtPlus_eq_ker_toeplitz_of_ae_norm_eq hφ_norm

/-! ### Theorem 3: General Toeplitz-Kernel Sandwich -/

/-- **Theorem 3** (`arXiv:2205.09105`, Section 3): For every singular value $s > 0$ of $H_\psi$,
there exist an inner multiplier $\theta$ and a symbol $\varphi \in L^\infty(\mathbb{T})$ such that
$E_s^+(H_\psi) \subseteq \theta \ker T_\varphi \subseteq E_s^+(H_{s\psi_s})$. -/
theorem exists_inner_toeplitz_ker_sandwich
    (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) {s : ℝ}
    (hs : IsSingularValue ψ s) :
    ∃ (θ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))),
      IsInnerMultiplier θ ∧
        schmidtPlus ψ s ≤
          (LinearMap.ker (toeplitz φ : HardySpace →ₗ[ℂ] HardySpace)).map
            (toeplitz θ : HardySpace →ₗ[ℂ] HardySpace) ∧
        (LinearMap.ker (toeplitz φ : HardySpace →ₗ[ℂ] HardySpace)).map
            (toeplitz θ : HardySpace →ₗ[ℂ] HardySpace) ≤
          schmidtPlus ((s : ℂ) • schmidtUnimodularSymbol ψ s hs) s := by
  have ⟨hs_pos, hs_ne⟩ := isSingularValue_iff.mp hs
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  let ψs := schmidtUnimodularSymbol ψ s hs
  let δ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := ψ - (s : ℂ) • ψs
  let K : Submodule ℂ HardySpace :=
    LinearMap.ker (hankel δ : HardySpace →ₗ[ℂ] ↥hardySubmoduleᗮ)
  have hle_K : schmidtPlus ψ s ≤ K := fun f hf ↦ by
    change hankel δ f = 0
    simp only [δ, map_sub, sub_apply, sub_eq_zero]
    exact hankel_eq_hankel_smul_schmidtUnimodularSymbol_of_mem_schmidtPlus hs hf
  have hK_ne : K ≠ ⊥ := fun hbot ↦ hs_ne (le_bot_iff.mp (hbot ▸ hle_K))
  have hK_closed : IsClosed (K : Set HardySpace) :=
    isClosed_eq (hankel δ).continuous continuous_const
  have hK_inv : ∀ f ∈ K, hardyShift f ∈ K := fun f hf ↦ by
    change hankel δ (hardyShift f) = 0
    have h1 := hankel_hardyShift_pow δ 1 f
    rw [pow_one, show hankel δ f = 0 from hf, Submodule.coe_zero,
      ← Lp.multiplicationOperator_apply, map_zero, map_zero] at h1
    exact h1
  obtain ⟨θ, hθ_in, hθ_range⟩ :=
    TauCeti.exists_isInnerMultiplier_range_eq_of_hardyShift_invariant K hK_ne hK_closed hK_inv
  refine ⟨θ, θ * ψs, hθ_in, ?_, ?_⟩
  · have hhankel_eq : hankel (θ * ψ) = hankel ((s : ℂ) • (θ * ψs)) := by
      ext1 h
      have hmem : toeplitz θ h ∈ K := hθ_range ▸ LinearMap.mem_range_self _ h
      have hsub : hankel δ (toeplitz θ h) = 0 := hmem
      simp only [δ, map_sub, sub_apply, sub_eq_zero] at hsub
      rw [← hankel_toeplitz_of_mem_hardyMultiplierAlgebra ψ hθ_in.mem_hardyMultiplierAlgebra h,
        hsub, hankel_toeplitz_of_mem_hardyMultiplierAlgebra ((s : ℂ) • ψs)
          hθ_in.mem_hardyMultiplierAlgebra h, mul_smul_comm]
    have hnorm_sθψs : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        ‖((s : ℂ) • (θ * ψs)) t‖ = s := by
      filter_upwards [Lp.coeFn_smul (s : ℂ) (θ * ψs), Lp.coeFn_mul θ ψs, hθ_in.ae_norm_eq_one,
        ae_norm_schmidtUnimodularSymbol_eq_one ψ s hs] with t hsmul hmul hθ1 hψ1
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hmul, Pi.mul_apply, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hs_pos.le, hθ1, hψ1, mul_one, mul_one]
    have hschmidt_eq : schmidtPlus (θ * ψ) s = schmidtPlus ((s : ℂ) • (θ * ψs)) s :=
      schmidtPlus_congr_hankel hhankel_eq
    intro g hg
    obtain ⟨f, rfl⟩ : g ∈ (toeplitz θ).range := hθ_range.symm ▸ hle_K hg
    refine ⟨f, ?_, rfl⟩
    have hf_schmidt : f ∈ schmidtPlus ((s : ℂ) • (θ * ψs)) s :=
      hschmidt_eq ▸ mem_schmidtPlus_mul_of_isInnerMultiplier hθ_in hg
    rw [schmidtPlus_eq_ker_toeplitz_of_ae_norm_eq hnorm_sθψs, LinearMap.mem_ker] at hf_schmidt
    change toeplitz ((s : ℂ) • (θ * ψs)) f = 0 at hf_schmidt
    rw [map_smul, smul_apply] at hf_schmidt
    exact (smul_eq_zero.mp hf_schmidt).resolve_left hs'
  · have hnorm_sψs : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ‖((s : ℂ) • ψs) t‖ = s := by
      filter_upwards [Lp.coeFn_smul (s : ℂ) ψs, ae_norm_schmidtUnimodularSymbol_eq_one ψ s hs]
        with t hsmul hψ1
      rw [hsmul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hs_pos.le, hψ1, mul_one]
    rw [schmidtPlus_eq_ker_toeplitz_of_ae_norm_eq hnorm_sψs]
    rintro _ ⟨h, hh, rfl⟩
    change toeplitz ((s : ℂ) • ψs) (toeplitz θ h) = 0
    have hcomp : toeplitz ((s : ℂ) • ψs) (toeplitz θ h) = (s : ℂ) • toeplitz (θ * ψs) h := by
      apply Subtype.ext
      rw [TauCeti.coe_toeplitz_apply ((s : ℂ) • ψs), Submodule.coe_smul,
        TauCeti.coe_toeplitz_apply (θ * ψs),
        TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ_in.mem_hardyMultiplierAlgebra,
        Lp.multiplicationOperator_apply, ← map_smul, smul_smul_lp, smul_mul_assoc,
        ← Lp.multiplicationOperator_apply, Lp.multiplicationOperator_smul, smul_apply,
        Lp.multiplicationOperator_apply, mul_comm ψs θ]
    rw [hcomp, show toeplitz (θ * ψs) h = 0 from hh, smul_zero]

end Papers.arxiv_2205_09105
