module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jing-Mei Qiu, "A conservative low
   rank tensor method for the Vlasov dynamics", arXiv:2201.10397,
   https://arxiv.org/abs/2201.10397, DOI: https://doi.org/10.1137/22m1473960. Original paper
   copyright (c) 2022 Wei Guo, Jing-Mei Qiu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
public import Papers.arxiv_2201_10397.Discrete1D1V
public import Papers.arxiv_2201_10397.DiscreteProjection1D1V

/-!
# Conservative Weighted TSVD Truncation and Algorithm 1 (1D1V)

Weighted tolerance-truncated SVD truncation `weightedTruncSvd`, conservative 1D1V truncation
`consTrunc1D` / `consTrunc1DBy`, local moment conservation (`prop:conservation`, `rem:35`),
five-step Algorithm 1 (`alg: low_rank`) equivalence, and `Fin 3`/`Fin 4` separation witnesses
from Guo--Qiu (`algorithm.tex`, Section 3.3).

## Main declarations

- `weightedTruncSvd`, `weightedTruncSvd_mulVec_eq_zero`, `weightedTruncSvd_discInner_eq_zero`,
  `weightedTruncSvd_smul_weight_discInner_eq_zero`.
- `consTrunc1DBy`, `consTrunc1D`, `discInner_consTrunc1DBy_eq`, `consTrunc1DBy_P1_discRho`,
  `consTrunc1DBy_P2_moments`, `prop_conservation`.
- `alg1ConsTrunc`, `alg1ConsTrunc_eq_consTrunc1D`, `alg1ConsTrunc_moments`.
- `exists_consTrunc1D_separation_fin_three`, `exists_consTrunc1D_separation_fin_four`.

## Source correspondence

- `algorithm.tex`:
  - `\label{eq: cons_trun_f2}`, `\label{eq: Tc}`, `\label{prop:conservation}`, `\label{rem:35}`,
    `\label{alg: low_rank}`: `weightedTruncSvd`, `consTrunc1DBy`, `consTrunc1D`,
    `consTrunc1DBy_P1_discRho`, `consTrunc1DBy_P2_moments`, `prop_conservation`, `alg1ConsTrunc`,
    `alg1ConsTrunc_eq_consTrunc1D`, `alg1ConsTrunc_moments`.

## Source Notes

None (builds on the consistent pointwise weight convention in `Discrete1D1V` and projections in
`DiscreteProjection1D1V`).
-/

@[expose] public section

namespace Papers.arxiv_2201_10397

open scoped Matrix

/-! ### 1. Weighted TSVD Truncation, Conservation, and Algorithm 1 -/

section WeightedTruncation

variable {ιr ιx ιv : Type*} [Fintype ιx] [Fintype ιv] [DecidableEq ιv]

private lemma truncSvdProj_mulVec_eq_zero {A : Matrix ιx ιv ℝ} {tol : ℝ} {x : ιv → ℝ}
    (hx : A *ᵥ x = 0) : A.truncSvdProj tol *ᵥ x = 0 := by
  rw [← Matrix.truncSvdPinv_mul_self A tol, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

private lemma truncSvdTol_mulVec_eq_zero {A : Matrix ιx ιv ℝ} {tol : ℝ} {x : ιv → ℝ}
    (hx : A *ᵥ x = 0) : A.truncSvdTol tol *ᵥ x = 0 := by
  rw [Matrix.truncSvdTol_def, ← Matrix.mulVec_mulVec, truncSvdProj_mulVec_eq_zero hx,
    Matrix.mulVec_zero]

/-- Weighted tolerance-truncated SVD $\sqrt{\mathbf{w}} \star \mathcal{T}_{\varepsilon}
(\mathbf{w}^{-1/2} \star f_2)$. -/
noncomputable def weightedTruncSvd (w : ιv → ℝ) (f₂ : Matrix ιx ιv ℝ) (tol : ℝ) :
    Matrix ιx ιv ℝ :=
  Matrix.of fun i j ↦
    ((Matrix.of fun i' j' ↦ f₂ i' j' / Real.sqrt (w j')).truncSvdTol tol i j) * Real.sqrt (w j)
theorem weightedTruncSvd_def (w : ιv → ℝ) (f₂ : Matrix ιx ιv ℝ) (tol : ℝ) :
    weightedTruncSvd w f₂ tol = Matrix.of fun i j ↦
      ((Matrix.of fun i' j' ↦ f₂ i' j' / Real.sqrt (w j')).truncSvdTol tol i j) *
        Real.sqrt (w j) := rfl
@[simp, grind =] theorem weightedTruncSvd_apply (w : ιv → ℝ) (f₂ : Matrix ιx ιv ℝ) (tol : ℝ)
    (i : ιx) (j : ιv) : weightedTruncSvd w f₂ tol i j =
      ((Matrix.of fun i' j' ↦ f₂ i' j' / Real.sqrt (w j')).truncSvdTol tol i j) *
        Real.sqrt (w j) := rfl

theorem weightedTruncSvd_eq_mul_diagonal (w : ιv → ℝ) (f₂ : Matrix ιx ιv ℝ) (tol : ℝ) :
    weightedTruncSvd w f₂ tol =
      (f₂ * Matrix.diagonal (fun j ↦ (Real.sqrt (w j))⁻¹)).truncSvdTol tol *
        Matrix.diagonal (fun j ↦ Real.sqrt (w j)) := by
  have hS : (Matrix.of fun i j ↦ f₂ i j / Real.sqrt (w j)) =
      f₂ * Matrix.diagonal (fun j ↦ (Real.sqrt (w j))⁻¹) := by
    ext i j; simp [Matrix.mul_apply, Matrix.diagonal_apply, div_eq_mul_inv]
  ext i j; rw [weightedTruncSvd_apply, hS, Matrix.mul_apply]; simp [Matrix.diagonal_apply]

@[simp, grind =] theorem weightedTruncSvd_zero (w : ιv → ℝ) (tol : ℝ) :
    weightedTruncSvd w (0 : Matrix ιx ιv ℝ) tol = 0 := by
  rw [weightedTruncSvd_eq_mul_diagonal, Matrix.zero_mul, Matrix.truncSvdTol_zero, Matrix.zero_mul]

/-- Right-kernel preservation of `weightedTruncSvd`: if `∀ j, 0 < w j` and `f₂ *ᵥ g = 0`, then
`weightedTruncSvd w f₂ tol *ᵥ g = 0` for every tolerance `tol : ℝ`. -/
theorem weightedTruncSvd_mulVec_eq_zero {w : ιv → ℝ} (hw : ∀ j, 0 < w j) {f₂ : Matrix ιx ιv ℝ}
    {g : ιv → ℝ} (hg : f₂ *ᵥ g = 0) (tol : ℝ) : weightedTruncSvd w f₂ tol *ᵥ g = 0 := by
  let s : ιv → ℝ := fun j ↦ Real.sqrt (w j)
  let sg : ιv → ℝ := fun j ↦ s j * g j
  have hs_ne : ∀ j, s j ≠ 0 := fun j ↦ (Real.sqrt_pos.mpr (hw j)).ne'
  have hS_ker : (f₂ * Matrix.diagonal (fun j ↦ (s j)⁻¹)) *ᵥ sg = 0 := by
    rw [← Matrix.mulVec_mulVec]
    have hdiag : Matrix.diagonal (fun j ↦ (s j)⁻¹) *ᵥ sg = g := by
      ext j; simp only [sg, Matrix.mulVec_diagonal]
      rw [← mul_assoc, inv_mul_cancel₀ (hs_ne j), one_mul]
    rw [hdiag, hg]
  have hT_ker := truncSvdTol_mulVec_eq_zero hS_ker (tol := tol)
  rw [weightedTruncSvd_eq_mul_diagonal, ← Matrix.mulVec_mulVec]
  have hmul : Matrix.diagonal s *ᵥ g = sg := by ext j; simp [sg, Matrix.mulVec_diagonal]
  change (f₂ * Matrix.diagonal (fun j ↦ (s j)⁻¹)).truncSvdTol tol *ᵥ (Matrix.diagonal s *ᵥ g) = 0
  rw [hmul, hT_ker]

/-- **Kernel preservation for discrete moments under `weightedTruncSvd`**: if `∀ j, 0 < w j` and
`∀ i, discInner hv (f₂ i) g = 0`, then `∀ i, discInner hv (weightedTruncSvd w f₂ tol i) g = 0`
for every `tol : ℝ`. -/
theorem weightedTruncSvd_discInner_eq_zero (hv : ℝ) {w : ιv → ℝ} (hw : ∀ j, 0 < w j)
    {f₂ : Matrix ιx ιv ℝ} {g : ιv → ℝ} (hg : ∀ i : ιx, discInner hv (f₂ i) g = 0) (tol : ℝ)
    (i : ιx) : discInner hv (weightedTruncSvd w f₂ tol i) g = 0 := by
  by_cases hhv : hv = 0
  · subst hhv; simp [discInner_def]
  · have hker : f₂ *ᵥ g = 0 := by
      ext i'; have hi := hg i'; rw [discInner_def] at hi
      exact (mul_eq_zero.mp hi).resolve_left hhv
    have hT := congr_fun (weightedTruncSvd_mulVec_eq_zero hw hker tol) i
    rw [discInner_def]; change hv * (weightedTruncSvd w f₂ tol *ᵥ g) i = 0
    rw [hT, Pi.zero_apply, mul_zero]

/-- Identical kernel preservation when scaling by $\sqrt{h_v w_j}$ (including $h_v$ inside the
TSVD weight) whenever `0 < hv` and `∀ j, 0 < w j`. -/
theorem weightedTruncSvd_smul_weight_discInner_eq_zero {hv : ℝ} (hhv : 0 < hv)
    {w : ιv → ℝ} (hw : ∀ j, 0 < w j) {f₂ : Matrix ιx ιv ℝ} {g : ιv → ℝ}
    (hg : ∀ i : ιx, discInner hv (f₂ i) g = 0) (tol : ℝ) (i : ιx) :
    discInner hv (weightedTruncSvd (fun j ↦ hv * w j) f₂ tol i) g = 0 :=
  weightedTruncSvd_discInner_eq_zero hv (fun j ↦ mul_pos hhv (hw j)) hg tol i

/-- Conservative truncation parameterized by an arbitrary velocity projection `P`. -/
noncomputable def consTrunc1DBy (P : (ιv → ℝ) → (ιv → ℝ)) (w : ιv → ℝ)
    (f : Matrix ιx ιv ℝ) (tol : ℝ) : Matrix ιx ιv ℝ :=
  let f₁ := discLiftProj P w f
  f₁ + weightedTruncSvd w (f - f₁) tol
theorem consTrunc1DBy_def (P : (ιv → ℝ) → (ιv → ℝ)) (w : ιv → ℝ) (f : Matrix ιx ιv ℝ) (tol : ℝ) :
    consTrunc1DBy P w f tol =
      discLiftProj P w f + weightedTruncSvd w (f - discLiftProj P w f) tol := rfl
@[simp, grind =] theorem consTrunc1DBy_apply (P : (ιv → ℝ) → (ιv → ℝ)) (w : ιv → ℝ)
    (f : Matrix ιx ιv ℝ) (tol : ℝ) (i : ιx) (j : ιv) : consTrunc1DBy P w f tol i j =
      discLiftProj P w f i j + weightedTruncSvd w (f - discLiftProj P w f) tol i j := rfl

/-- Conservative low-rank truncation $T_c(\mathbf{f}) = \mathbf{f}_1 + \sqrt{\mathbf{w}} \star
\mathcal{T}_{\varepsilon}(\mathbf{w}^{-1/2} \star \mathbf{f}_2)$ with $P_3$. -/
noncomputable def consTrunc1D (hv : ℝ) (w v : ιv → ℝ) (f : Matrix ιx ιv ℝ) (tol : ℝ) :
    Matrix ιx ιv ℝ :=
  consTrunc1DBy (discProjP3 hv w v) w f tol
theorem consTrunc1D_def (hv : ℝ) (w v : ιv → ℝ) (f : Matrix ιx ιv ℝ) (tol : ℝ) :
    consTrunc1D hv w v f tol = discF1 hv w v f + weightedTruncSvd w (discF2 hv w v f) tol := rfl
@[simp, grind =] theorem consTrunc1D_apply (hv : ℝ) (w v : ιv → ℝ) (f : Matrix ιx ιv ℝ)
    (tol : ℝ) (i : ιx) (j : ιv) : consTrunc1D hv w v f tol i j =
      discF1 hv w v f i j + weightedTruncSvd w (discF2 hv w v f) tol i j := rfl

/-- General moment conservation of `consTrunc1DBy P` for any `g` preserved by `P` in
`discWeightedInner hv w`. -/
theorem discInner_consTrunc1DBy_eq {P : (ιv → ℝ) → (ιv → ℝ)} (hv : ℝ) {w : ιv → ℝ}
    (hw : ∀ j, 0 < w j) {g : ιv → ℝ}
    (hP : ∀ x : ιv → ℝ, discWeightedInner hv w (P x) g = discWeightedInner hv w x g)
    (f : Matrix ιx ιv ℝ) (tol : ℝ) (i : ιx) :
    discInner hv (consTrunc1DBy P w f tol i) g = discInner hv (f i) g := by
  have hw0 : ∀ j, w j ≠ 0 := fun j ↦ (hw j).ne'
  have hf1 : ∀ i', discInner hv (discLiftProj P w f i') g = discInner hv (f i') g :=
    discInner_discLiftProj_eq hv hw0 hP f
  have hf2 : ∀ i', discInner hv ((f - discLiftProj P w f) i') g = 0 := fun i' ↦ by
    change discInner hv (f i' - discLiftProj P w f i') g = 0
    rw [discInner_sub_left, hf1 i', sub_self]
  rw [consTrunc1DBy_def]
  change discInner hv (discLiftProj P w f i + weightedTruncSvd w (f - discLiftProj P w f) tol i) g =
    discInner hv (f i) g
  rw [discInner_add_left, hf1 i, weightedTruncSvd_discInner_eq_zero hv hw hf2 tol i, add_zero]

theorem consTrunc1DBy_P1_discRho {hv : ℝ} {w : ιv → ℝ} (hw : ∀ j, 0 < w j)
    (h11 : discWeightedInner hv w 1 1 ≠ 0) (f : Matrix ιx ιv ℝ) (tol : ℝ) :
    discRho hv (consTrunc1DBy (discProjP1 hv w) w f tol) = discRho hv f :=
  funext fun i ↦ discInner_consTrunc1DBy_eq hv hw
    (fun x ↦ discWeightedInner_discProjP1_eq h11 x (Submodule.subset_span (Set.mem_singleton 1)))
    f tol i

theorem consTrunc1DBy_P2_moments {hv : ℝ} {w v : ιv → ℝ} (hw : ∀ j, 0 < w j)
    (h11 : discWeightedInner hv w 1 1 ≠ 0) (hv22 : discWeightedInner hv w v v ≠ 0)
    (h1v : discWeightedInner hv w 1 v = 0) (f : Matrix ιx ιv ℝ) (tol : ℝ) :
    discRho hv (consTrunc1DBy (discProjP2 hv w v) w f tol) = discRho hv f ∧
    discJ hv v (consTrunc1DBy (discProjP2 hv w v) w f tol) = discJ hv v f :=
  ⟨funext fun i ↦ discInner_consTrunc1DBy_eq hv hw
      (fun x ↦ discWeightedInner_discProjP2_eq h11 hv22 h1v x
        (Submodule.subset_span (by simp))) f tol i,
   funext fun i ↦ discInner_consTrunc1DBy_eq hv hw
      (fun x ↦ discWeightedInner_discProjP2_eq h11 hv22 h1v x
        (Submodule.subset_span (by simp))) f tol i⟩

/-- **Local conservation of mass, momentum, and kinetic energy density under conservative
truncation** `consTrunc1D`: for every `tol : ℝ`, `consTrunc1D hv w v f tol` preserves `discRho`,
`discJ`, and `discKappa` identically at every spatial grid point. -/
theorem prop_conservation {hv : ℝ} {w v : ιv → ℝ}
    (hhv : 0 < hv) (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : ιv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (f : Matrix ιx ιv ℝ) (tol : ℝ) :
    discRho hv (consTrunc1D hv w v f tol) = discRho hv f ∧
    discJ hv v (consTrunc1D hv w v f tol) = discJ hv v f ∧
    discKappa hv v (consTrunc1D hv w v f tol) = discKappa hv v f := by
  have : Nonempty ιv := nonempty_of_sum_mul_sq_pos hsum
  have h11 : discWeightedInner hv w 1 1 ≠ 0 := (discWeightedNormSq_discV1_pos hhv hw).ne'
  have hv22 : discWeightedInner hv w v v ≠ 0 := (discWeightedNormSq_discV2_pos hhv hsum).ne'
  have hv33 : discWeightedInner hv w (discV3 hv w v) (discV3 hv w v) ≠ 0 := hv3.ne'
  refine ⟨funext fun i ↦ discInner_consTrunc1DBy_eq hv hw
      (fun x ↦ discWeightedInner_discProjP3_eq h11 hv22 hv33 h1v hv2v x
        (Submodule.subset_span (by simp))) f tol i,
    funext fun i ↦ discInner_consTrunc1DBy_eq hv hw
      (fun x ↦ discWeightedInner_discProjP3_eq h11 hv22 hv33 h1v hv2v x
        (Submodule.subset_span (by simp))) f tol i,
    funext fun i ↦ discInner_consTrunc1DBy_eq hv hw
      (fun x ↦ discWeightedInner_discProjP3_eq h11 hv22 hv33 h1v hv2v x
        (Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.subset_span (by simp)))) f tol i⟩

/-- Five-step conservative low-rank truncation procedure starting from `lowRankMat C U1 U2`. -/
noncomputable def alg1ConsTrunc [Fintype ιr] (hv : ℝ) (w v : ιv → ℝ) (C : ιr → ℝ)
    (U1 : ιr → ιx → ℝ) (U2 : ιr → ιv → ℝ) (tol : ℝ) : Matrix ιx ιv ℝ :=
  let ρ : ιx → ℝ := fun i ↦ ∑ l : ιr, C l * discInner hv (U2 l) 1 * U1 l i
  let J : ιx → ℝ := fun i ↦ ∑ l : ιr, C l * discInner hv (U2 l) v * U1 l i
  let κ : ιx → ℝ := fun i ↦ ∑ l : ιr, C l * discInner hv (U2 l) ((1 / 2 : ℝ) • v ^ 2) * U1 l i
  let m1 : ιx → ℝ := fun i ↦ ρ i / discWeightedInner hv w discV1 discV1
  let m2 : ιx → ℝ := fun i ↦ J i / discWeightedInner hv w (discV2 v) (discV2 v)
  let m3 : ιx → ℝ := fun i ↦ (2 * κ i - discOrthoConst hv w v * ρ i) /
    discWeightedInner hv w (discV3 hv w v) (discV3 hv w v)
  let f1 : Matrix ιx ιv ℝ := lowRankMat (fun _ : Fin 3 ↦ (1 : ℝ)) ![m1, m2, m3]
    ![fun j ↦ w j * discV1 j, fun j ↦ w j * discV2 v j, fun j ↦ w j * discV3 hv w v j]
  f1 + weightedTruncSvd w (lowRankMat C U1 U2 - f1) tol

theorem alg1ConsTrunc_def [Fintype ιr] (hv : ℝ) (w v : ιv → ℝ) (C : ιr → ℝ)
    (U1 : ιr → ιx → ℝ) (U2 : ιr → ιv → ℝ) (tol : ℝ) :
    alg1ConsTrunc hv w v C U1 U2 tol =
      let ρ : ιx → ℝ := fun i ↦ ∑ l : ιr, C l * discInner hv (U2 l) 1 * U1 l i
      let J : ιx → ℝ := fun i ↦ ∑ l : ιr, C l * discInner hv (U2 l) v * U1 l i
      let κ : ιx → ℝ := fun i ↦ ∑ l : ιr, C l * discInner hv (U2 l) ((1 / 2 : ℝ) • v ^ 2) * U1 l i
      let m1 : ιx → ℝ := fun i ↦ ρ i / discWeightedInner hv w discV1 discV1
      let m2 : ιx → ℝ := fun i ↦ J i / discWeightedInner hv w (discV2 v) (discV2 v)
      let m3 : ιx → ℝ := fun i ↦ (2 * κ i - discOrthoConst hv w v * ρ i) /
        discWeightedInner hv w (discV3 hv w v) (discV3 hv w v)
      let f1 : Matrix ιx ιv ℝ := lowRankMat (fun _ : Fin 3 ↦ (1 : ℝ)) ![m1, m2, m3]
        ![fun j ↦ w j * discV1 j, fun j ↦ w j * discV2 v j, fun j ↦ w j * discV3 hv w v j]
      f1 + weightedTruncSvd w (lowRankMat C U1 U2 - f1) tol := rfl

/-- Equivalence between `alg1ConsTrunc` and `consTrunc1D` on `lowRankMat C U1 U2` whenever
`∀ j, w j ≠ 0`. -/
theorem alg1ConsTrunc_eq_consTrunc1D [Fintype ιr] (hv : ℝ) {w : ιv → ℝ} (hw : ∀ j, w j ≠ 0)
    (v : ιv → ℝ) (C : ιr → ℝ) (U1 : ιr → ιx → ℝ) (U2 : ιr → ιv → ℝ) (tol : ℝ) :
    alg1ConsTrunc hv w v C U1 U2 tol = consTrunc1D hv w v (lowRankMat C U1 U2) tol := by
  obtain ⟨hrho, hJ, hkappa⟩ := disc_moments_lowRank hv v C U1 U2
  have hm1 : (fun i ↦ (∑ l : ιr, C l * discInner hv (U2 l) 1 * U1 l i) /
      discWeightedInner hv w discV1 discV1) = discMacroM1 hv w (lowRankMat C U1 U2) := by
    ext i; rw [discMacroM1_apply, hrho]; simp
  have hm2 : (fun i ↦ (∑ l : ιr, C l * discInner hv (U2 l) v * U1 l i) /
      discWeightedInner hv w (discV2 v) (discV2 v)) =
      discMacroM2 hv w v (lowRankMat C U1 U2) := by
    ext i; rw [discMacroM2_apply, hJ]; simp
  have hm3 : (fun i ↦ (2 * (∑ l : ιr, C l * discInner hv (U2 l) ((1 / 2 : ℝ) • v ^ 2) * U1 l i) -
      discOrthoConst hv w v * (∑ l : ιr, C l * discInner hv (U2 l) 1 * U1 l i)) /
      discWeightedInner hv w (discV3 hv w v) (discV3 hv w v)) =
      discMacroM3 hv w v (lowRankMat C U1 U2) := by
    ext i; rw [discMacroM3_apply, hkappa, hrho]; simp
  rw [alg1ConsTrunc_def, consTrunc1D_def, discF2_def]; dsimp only
  rw [hm1, hm2, hm3, ← discF1_eq_lowRankMat hv hw v (lowRankMat C U1 U2)]

/-- Algorithm 1 (`\label{alg: low_rank}`) preserves the discrete mass, momentum, and kinetic energy
densities of the pre-compressed low-rank state `lowRankMat C U1 U2`. -/
theorem alg1ConsTrunc_moments [Fintype ιr] {hv : ℝ} {w v : ιv → ℝ}
    (hhv : 0 < hv) (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : ιv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (C : ιr → ℝ) (U1 : ιr → ιx → ℝ) (U2 : ιr → ιv → ℝ) (tol : ℝ) :
    discRho hv (alg1ConsTrunc hv w v C U1 U2 tol) = discRho hv (lowRankMat C U1 U2) ∧
    discJ hv v (alg1ConsTrunc hv w v C U1 U2 tol) = discJ hv v (lowRankMat C U1 U2) ∧
    discKappa hv v (alg1ConsTrunc hv w v C U1 U2 tol) = discKappa hv v (lowRankMat C U1 U2) := by
  rw [alg1ConsTrunc_eq_consTrunc1D hv (fun j ↦ (hw j).ne')]
  exact prop_conservation hhv hw hsum hv3 h1v hv2v (lowRankMat C U1 U2) tol

end WeightedTruncation

/-! ### 2. Concrete `Fin 3` and `Fin 4` Separation Witnesses -/

section Witnesses

private lemma sq_inv_sqrt {a : ℝ} (ha : 0 ≤ a) : (Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹ = a⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt ha]

private lemma fin_three_v_neg (j : Fin 3) :
    (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) (Equiv.swap (0 : Fin 3) 2 j) =
      -(![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) j := by
  fin_cases j <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne]

private lemma fin_three_w_sym (j : Fin 3) :
    (![(1 : ℝ), 2, 1] : Fin 3 → ℝ) (Equiv.swap (0 : Fin 3) 2 j) =
      (![(1 : ℝ), 2, 1] : Fin 3 → ℝ) j := by
  fin_cases j <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne]

private lemma fin_three_witness_svd :
    let f : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![0, 3, 0], ![1, 0, 1]]
    let V : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun j k ↦ if k = 0 then (if j = 1 then 1 else 0)
        else (if j = 1 then 0 else (Real.sqrt 2)⁻¹)
    f = (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![3, Real.sqrt 2] * Vᴴ ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ)ᴴ * (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧ Vᴴ * V = 1 := by
  intro f V
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := sq_inv_sqrt (by norm_num)
  refine ⟨?_, by simp, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [f, V, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]; linarith [hsq]

private lemma fin_three_p2_svd :
    let S : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦
      (if i = 0 then (if j = 1 then 3 / 2 else -3 / 4) else (if j = 1 then -1 else 1 / 2)) /
        Real.sqrt (if j = 1 then 2 else 1)
    let U : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ (if i = 0 then -3 / 2 else 1) / Real.sqrt (13 / 4)
    let V : Matrix (Fin 3) (Fin 1) ℝ :=
      Matrix.of fun j _ ↦ if j = 1 then -(Real.sqrt 2)⁻¹ else 1 / 2
    S = U * Matrix.diagonal ![Real.sqrt (13 / 4)] * Vᴴ ∧ Uᴴ * U = 1 ∧ Vᴴ * V = 1 := by
  intro S U V
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := sq_inv_sqrt (by norm_num)
  have h13 : (Real.sqrt (13 / 4))⁻¹ * (Real.sqrt (13 / 4))⁻¹ = (13 / 4 : ℝ)⁻¹ :=
    sq_inv_sqrt (by norm_num)
  have h13ne : Real.sqrt (13 / 4) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply]; simp only [S, U, V, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_one, star_trivial,
      Matrix.cons_val_zero, ↓reduceIte]
    rw [div_mul_cancel₀ _ h13ne]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · ext i j; fin_cases i; fin_cases j
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.one_apply_eq, star_trivial, div_eq_mul_inv, ↓reduceIte, Fin.reduceEq]
    calc ((-3 / 2 : ℝ) * (Real.sqrt (13 / 4))⁻¹) * ((-3 / 2 : ℝ) * (Real.sqrt (13 / 4))⁻¹) +
          (1 * (Real.sqrt (13 / 4))⁻¹) * (1 * (Real.sqrt (13 / 4))⁻¹)
        = (13 / 4 : ℝ) * ((Real.sqrt (13 / 4))⁻¹ * (Real.sqrt (13 / 4))⁻¹) := by ring
      _ = 1 := by rw [h13]; norm_num
  · ext i j; fin_cases i; fin_cases j
    simp [V, Matrix.mul_apply, Fin.sum_univ_three]; linarith [h2]

/-- **Non-vacuous `Fin 3` separation witness**: on `v = ![-1, 0, 1]`, `hv = 1`, `w = ![1, 2, 1]`,
for `f = Matrix.of ![![0, 3, 0], ![1, 0, 1]]` and `tol = 2`, the basis `discOrthoBasisMat 1 w v`
is $Q$-orthonormal, `consTrunc1D` preserves `(discRho, discJ, discKappa)` identically, the
`P₂`-conservative remainder `f₂P₂ ≠ 0` is strictly compressed (`weightedTruncSvd w f₂P₂ 2 = 0 ≠
f₂P₂`) while preserving `(discRho, discJ)`, whereas naive `f.truncSvdTol 2` alters both `discRho`
and `discKappa`. -/
theorem exists_consTrunc1D_separation_fin_three :
    let v : Fin 3 → ℝ := ![-1, 0, 1]
    let w : Fin 3 → ℝ := ![1, 2, 1]
    let f : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![0, 3, 0], ![1, 0, 1]]
    let f2P2 : Matrix (Fin 2) (Fin 3) ℝ := f - discLiftProj (discProjP2 1 w v) w f
    Matrix.IsQOrthonormal ((1 : ℝ) • Matrix.diagonal w) (discOrthoBasisMat 1 w v) ∧
    discRho 1 (consTrunc1D 1 w v f 2) = discRho 1 f ∧
    discJ 1 v (consTrunc1D 1 w v f 2) = discJ 1 v f ∧
    discKappa 1 v (consTrunc1D 1 w v f 2) = discKappa 1 v f ∧
    f2P2 ≠ 0 ∧ weightedTruncSvd w f2P2 2 = 0 ∧ weightedTruncSvd w f2P2 2 ≠ f2P2 ∧
    discRho 1 (consTrunc1DBy (discProjP2 1 w v) w f 2) = discRho 1 f ∧
    discJ 1 v (consTrunc1DBy (discProjP2 1 w v) w f 2) = discJ 1 v f ∧
    f.truncSvdTol 2 ≠ 0 ∧ f.truncSvdTol 2 ≠ f ∧
    discRho 1 (f.truncSvdTol 2) ≠ discRho 1 f ∧
    discKappa 1 v (f.truncSvdTol 2) ≠ discKappa 1 v f := by
  dsimp only
  let v : Fin 3 → ℝ := ![-1, 0, 1]
  let w : Fin 3 → ℝ := ![1, 2, 1]
  let f : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![0, 3, 0], ![1, 0, 1]]
  let f2P2 : Matrix (Fin 2) (Fin 3) ℝ := f - discLiftProj (discProjP2 1 w v) w f
  have hw : ∀ j : Fin 3, 0 < w j := fun j ↦ by fin_cases j <;> norm_num [w]
  have hsum : 0 < ∑ j : Fin 3, w j * (v j) ^ 2 := by simp [Fin.sum_univ_three, w, v]
  have h1v := discWeightedInner_one_right_eq_zero_of_equiv 1 fin_three_w_sym fin_three_v_neg
  have hv2v := discWeightedInner_sq_right_eq_zero_of_equiv 1 fin_three_w_sym fin_three_v_neg
  have hc : discOrthoConst 1 w v = 1 / 2 := by
    rw [discOrthoConst_def, discWeightedInner_eq_sum, discWeightedInner_eq_sum]
    simp [Fin.sum_univ_three, w, v]; norm_num
  have hv3 : 0 < discWeightedInner 1 w (discV3 1 w v) (discV3 1 w v) := by
    rw [discWeightedInner_eq_sum]; simp [Fin.sum_univ_three, discV3_apply, hc, w, v]; norm_num
  have h11 : discWeightedInner 1 w 1 1 ≠ 0 := by
    rw [discWeightedInner_eq_sum]; simp [Fin.sum_univ_three, w]; norm_num
  have hv22 : discWeightedInner 1 w v v ≠ 0 := by
    rw [discWeightedInner_eq_sum]; simp [Fin.sum_univ_three, w, v]
  have hf2P2_eq : f2P2 = Matrix.of fun i j ↦ if i = 0 then (if j = 1 then 3 / 2 else -3 / 4)
      else (if j = 1 then -1 else 1 / 2) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [f2P2, f, discLiftProj_apply, discProjP2_apply, discProjP1_apply, discRescale_apply,
        discWeightedInner_eq_sum, Fin.sum_univ_three, w, v] <;> norm_num
  have hf2P2_ne : f2P2 ≠ 0 := fun h0 ↦ by
    have h01 := congr_fun₂ (hf2P2_eq.symm.trans h0) 0 1; norm_num at h01
  have htrunc_p2 : weightedTruncSvd w f2P2 2 = 0 := by
    obtain ⟨hsvd, hU, hV⟩ := fin_three_p2_svd
    have hS_eq : (Matrix.of fun i j ↦ f2P2 i j / Real.sqrt (w j)) = Matrix.of fun i j ↦
        (if i = 0 then (if j = 1 then 3 / 2 else -3 / 4) else (if j = 1 then -1 else 1 / 2)) /
          Real.sqrt (if j = 1 then 2 else 1) := by
      ext i j; fin_cases j <;> simp [hf2P2_eq, w]
    have hS0 : (Matrix.of fun i j ↦ f2P2 i j / Real.sqrt (w j)).truncSvdTol 2 = 0 := by
      refine Matrix.truncSvdTol_eq_zero_of_forall_lt fun s hs ↦ ?_
      rw [hS_eq, Matrix.posSingularValueSet_eq_of_svd (σ := ![Real.sqrt (13 / 4)]) hsvd hU hV
        (fun k ↦ by fin_cases k; exact Real.sqrt_nonneg _)] at hs
      rcases hs with ⟨_, k, rfl⟩; fin_cases k
      exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    ext i j; rw [weightedTruncSvd_apply, hS0]; simp
  have hf_trunc : f.truncSvdTol 2 = Matrix.of ![![0, 3, 0], ![0, 0, 0]] := by
    obtain ⟨hsvd, hU, hV⟩ := fin_three_witness_svd
    rw [Matrix.truncSvdTol_eq_of_svd (σ := ![3, Real.sqrt 2]) hsvd hU hV
      (fun k ↦ by fin_cases k <;> [norm_num; exact Real.sqrt_nonneg _])]
    have hlt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hdiag : (Matrix.diagonal fun k : Fin 2 ↦
        if 0 < ![3, Real.sqrt 2] k ∧ (2 : ℝ) ≤ ![3, Real.sqrt 2] k then
          ![3, Real.sqrt 2] k else 0) = Matrix.diagonal ![3, 0] := by
      congr 1; funext k; fin_cases k <;> [norm_num; simp [not_le_of_gt hlt]]
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hdiag ⊢
    rw [hdiag]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  have hrho_ne : discRho 1 (f.truncSvdTol 2) ≠ discRho 1 f := fun h ↦ by
    have h1 := congr_fun h 1; rw [hf_trunc] at h1
    simp [discRho_apply, discInner_eq_sum, Fin.sum_univ_three, f] at h1; norm_num at h1
  have hkappa_ne : discKappa 1 v (f.truncSvdTol 2) ≠ discKappa 1 v f := fun h ↦ by
    have h1 := congr_fun h 1; rw [hf_trunc] at h1
    simp [discKappa_apply, discInner_eq_sum, Fin.sum_univ_three, f, v] at h1; norm_num at h1
  obtain ⟨hr, hj, hk⟩ := prop_conservation zero_lt_one hw hsum hv3 h1v hv2v f 2
  obtain ⟨hr2, hj2⟩ := consTrunc1DBy_P2_moments hw h11 hv22 h1v f 2
  refine ⟨isQOrthonormal_discOrthoBasisMat_of_equiv zero_lt_one hw hsum hv3 fin_three_w_sym
      fin_three_v_neg, hr, hj, hk, hf2P2_ne, htrunc_p2, fun h ↦ hf2P2_ne (htrunc_p2 ▸ h).symm,
    hr2, hj2,
    fun h0 ↦ by have h01 := congr_fun₂ (hf_trunc.symm.trans h0) 0 1; norm_num at h01,
    fun hf0 ↦ by have h10 := congr_fun₂ (hf_trunc.symm.trans hf0) 1 0; norm_num [f] at h10,
    hrho_ne, hkappa_ne⟩

private def finFourSwap : Fin 4 ≃ Fin 4 :=
  (Equiv.swap (1 : Fin 4) 2).trans (Equiv.swap (0 : Fin 4) 3)

private lemma fin_four_v_neg (j : Fin 4) :
    (![(-2 : ℝ), -1, 1, 2] : Fin 4 → ℝ) (finFourSwap j) =
      -(![(-2 : ℝ), -1, 1, 2] : Fin 4 → ℝ) j := by
  fin_cases j <;> simp [finFourSwap, Equiv.swap_apply_def]

private lemma fin_four_f_svd :
    let f : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 1 then 3 else 0) else (if j = 2 then 1 else 0)
    let V : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun j k ↦
      if k = 0 then (if j = 1 then 1 else 0) else (if j = 2 then 1 else 0)
    f = (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![3, 1] * Vᴴ ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ)ᴴ * (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧ Vᴴ * V = 1 := by
  intro f V
  refine ⟨?_, by simp, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [f, V, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Function.swap]

private lemma fin_four_f2_svd :
    let a : Fin 4 → ℝ := fun j ↦ if j = 0 then -1 else if j = 1 then 2 else if j = 2 then -2 else 1
    let f2 : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i j ↦
      if i = 0 then (3 / 5 : ℝ) * a j else (-1 / 5 : ℝ) * a j
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦
      if i = 0 then (3 / 5 : ℝ) / Real.sqrt (2 / 5) else (-1 / 5 : ℝ) / Real.sqrt (2 / 5)
    let V : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun j _ ↦ a j / Real.sqrt 10
    f2 = U * Matrix.diagonal ![(2 : ℝ)] * Vᴴ ∧ Uᴴ * U = 1 ∧ Vᴴ * V = 1 := by
  intro a f2 U V
  have h25 : (Real.sqrt (2 / 5))⁻¹ * (Real.sqrt (2 / 5))⁻¹ = (2 / 5 : ℝ)⁻¹ :=
    sq_inv_sqrt (by norm_num)
  have h10 : (Real.sqrt 10)⁻¹ * (Real.sqrt 10)⁻¹ = (10 : ℝ)⁻¹ := sq_inv_sqrt (by norm_num)
  have hprod : Real.sqrt (2 / 5) * Real.sqrt 10 = 2 := by
    rw [← Real.sqrt_mul (by norm_num), show (2 / 5 : ℝ) * 10 = 4 by norm_num,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply]
    simp only [f2, U, V, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Fin.sum_univ_one, star_trivial, Matrix.cons_val_zero, ↓reduceIte]
    have hcoeff : ∀ c : ℝ, c * a j = (c / Real.sqrt (2 / 5)) * 2 * (a j / Real.sqrt 10) := by
      intro c
      calc c * a j = c * a j * (2 / (Real.sqrt (2 / 5) * Real.sqrt 10)) := by
            rw [hprod, div_self two_ne_zero, mul_one]
        _ = (c / Real.sqrt (2 / 5)) * 2 * (a j / Real.sqrt 10) := by ring
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]; exact hcoeff (3 / 5)
    · simp only [hi, ↓reduceIte]; exact hcoeff (-1 / 5)
  · ext i j; fin_cases i; fin_cases j
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.one_apply_eq, star_trivial, div_eq_mul_inv, ↓reduceIte, Fin.reduceEq]
    calc ((3 / 5 : ℝ) * (Real.sqrt (2 / 5))⁻¹) * ((3 / 5 : ℝ) * (Real.sqrt (2 / 5))⁻¹) +
          ((-1 / 5 : ℝ) * (Real.sqrt (2 / 5))⁻¹) * ((-1 / 5 : ℝ) * (Real.sqrt (2 / 5))⁻¹)
        = (2 / 5 : ℝ) * ((Real.sqrt (2 / 5))⁻¹ * (Real.sqrt (2 / 5))⁻¹) := by ring
      _ = 1 := by rw [h25]; norm_num
  · ext i j; fin_cases i; fin_cases j
    simp only [V, a, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.one_apply_eq, star_trivial, div_eq_mul_inv, ↓reduceIte, Fin.reduceEq]
    calc ((-1 : ℝ) * (Real.sqrt 10)⁻¹) * ((-1 : ℝ) * (Real.sqrt 10)⁻¹) +
          ((2 : ℝ) * (Real.sqrt 10)⁻¹) * ((2 : ℝ) * (Real.sqrt 10)⁻¹) +
          ((-2 : ℝ) * (Real.sqrt 10)⁻¹) * ((-2 : ℝ) * (Real.sqrt 10)⁻¹) +
          ((1 : ℝ) * (Real.sqrt 10)⁻¹) * ((1 : ℝ) * (Real.sqrt 10)⁻¹)
        = 10 * ((Real.sqrt 10)⁻¹ * (Real.sqrt 10)⁻¹) := by ring
      _ = 1 := by rw [h10]; norm_num

/-- **Non-vacuous `Fin 4` separation witness**: on `v = ![-2, -1, 1, 2]`, `hv = 1`, `w = 1`,
for `f = Matrix.of ![![0, 3, 0, 0], ![0, 0, 1, 0]]` and `tol = 5 / 2`, `discF2 1 w v f ≠ 0` is
strictly compressed (`weightedTruncSvd w (discF2 1 w v f) (5 / 2) = 0 ≠ discF2 1 w v f` and
`consTrunc1D 1 w v f (5 / 2) ≠ f`), `consTrunc1D` preserves `(discRho, discJ, discKappa)`
identically, whereas naive `f.truncSvdTol (5 / 2)` alters both `discRho` and `discKappa`. -/
theorem exists_consTrunc1D_separation_fin_four :
    let v : Fin 4 → ℝ := ![-2, -1, 1, 2]
    let w : Fin 4 → ℝ := 1
    let f : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 1 then 3 else 0) else (if j = 2 then 1 else 0)
    discF2 1 w v f ≠ 0 ∧
    weightedTruncSvd w (discF2 1 w v f) (5 / 2) = 0 ∧
    weightedTruncSvd w (discF2 1 w v f) (5 / 2) ≠ discF2 1 w v f ∧
    consTrunc1D 1 w v f (5 / 2) ≠ f ∧
    discRho 1 (consTrunc1D 1 w v f (5 / 2)) = discRho 1 f ∧
    discJ 1 v (consTrunc1D 1 w v f (5 / 2)) = discJ 1 v f ∧
    discKappa 1 v (consTrunc1D 1 w v f (5 / 2)) = discKappa 1 v f ∧
    f.truncSvdTol (5 / 2) ≠ 0 ∧
    discRho 1 (f.truncSvdTol (5 / 2)) ≠ discRho 1 f ∧
    discKappa 1 v (f.truncSvdTol (5 / 2)) ≠ discKappa 1 v f := by
  dsimp only
  let v : Fin 4 → ℝ := ![-2, -1, 1, 2]
  let w : Fin 4 → ℝ := 1
  let f : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 1 then 3 else 0) else (if j = 2 then 1 else 0)
  let a : Fin 4 → ℝ := fun j ↦ if j = 0 then -1 else if j = 1 then 2 else if j = 2 then -2 else 1
  have hw : ∀ j : Fin 4, 0 < w j := fun _ ↦ zero_lt_one
  have hsum : 0 < ∑ j : Fin 4, w j * (v j) ^ 2 := by simp [Fin.sum_univ_four, w, v]; norm_num
  have h1v := discWeightedInner_one_right_eq_zero_of_equiv (σ := finFourSwap) 1
    (fun j ↦ (rfl : w (finFourSwap j) = w j)) fin_four_v_neg
  have hv2v := discWeightedInner_sq_right_eq_zero_of_equiv (σ := finFourSwap) 1
    (fun j ↦ (rfl : w (finFourSwap j) = w j)) fin_four_v_neg
  have hc : discOrthoConst 1 w v = 5 / 2 := by
    rw [discOrthoConst_def, discWeightedInner_eq_sum, discWeightedInner_eq_sum]
    simp [Fin.sum_univ_four, w, v]; norm_num
  have hv3 : 0 < discWeightedInner 1 w (discV3 1 w v) (discV3 1 w v) := by
    rw [discWeightedInner_eq_sum]; simp [Fin.sum_univ_four, discV3_apply, hc, w, v]; norm_num
  have hf2_eq : discF2 1 w v f =
      Matrix.of fun i j ↦ if i = 0 then (3 / 5 : ℝ) * a j else (-1 / 5 : ℝ) * a j := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [discF2_apply, discF1_apply, discProjP3_apply, discProjP2_apply, discProjP1_apply,
        discRescale_apply, discWeightedInner_eq_sum, discV3_apply, hc, Fin.sum_univ_four,
        f, w, v, a] <;> norm_num
  have hf2_ne : discF2 1 w v f ≠ 0 := fun h0 ↦ by
    have h10 := congr_fun₂ (hf2_eq.symm.trans h0) 1 0; norm_num [a] at h10
  have htrunc_f2 : weightedTruncSvd w (discF2 1 w v f) (5 / 2) = 0 := by
    obtain ⟨hsvd, hU, hV⟩ := fin_four_f2_svd
    have hS_eq : (Matrix.of fun i j ↦ discF2 1 w v f i j / Real.sqrt (w j)) =
        Matrix.of fun i j ↦ if i = 0 then (3 / 5 : ℝ) * a j else (-1 / 5 : ℝ) * a j := by
      rw [hf2_eq]; ext i j; simp [w]
    have hS0 : (Matrix.of fun i j ↦ discF2 1 w v f i j / Real.sqrt (w j)).truncSvdTol (5 / 2) =
        0 := by
      refine Matrix.truncSvdTol_eq_zero_of_forall_lt fun s hs ↦ ?_
      rw [hS_eq, Matrix.posSingularValueSet_eq_of_svd (σ := ![(2 : ℝ)]) hsvd hU hV
        (fun k ↦ by fin_cases k; norm_num)] at hs
      rcases hs with ⟨_, k, rfl⟩; fin_cases k; norm_num
    ext i j; rw [weightedTruncSvd_apply, hS0]; simp
  have hcons_ne : consTrunc1D 1 w v f (5 / 2) ≠ f := fun h ↦ by
    have hcons_eq : consTrunc1D 1 w v f (5 / 2) = discF1 1 w v f := by
      rw [consTrunc1D_def, htrunc_f2, add_zero]
    rw [hcons_eq] at h; exact hf2_ne (by rw [discF2_def, h, sub_self])
  have hf_trunc : f.truncSvdTol (5 / 2) =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 3 else 0 := by
    obtain ⟨hsvd, hU, hV⟩ := fin_four_f_svd
    rw [Matrix.truncSvdTol_eq_of_svd (σ := ![3, 1]) hsvd hU hV
      (fun k ↦ by fin_cases k <;> norm_num)]
    have hdiag : (Matrix.diagonal fun k : Fin 2 ↦
        if 0 < ![(3 : ℝ), 1] k ∧ (5 / 2 : ℝ) ≤ ![(3 : ℝ), 1] k then
          ![(3 : ℝ), 1] k else 0) = Matrix.diagonal ![3, 0] := by
      congr 1; funext k; fin_cases k <;> [norm_num; (simp; norm_num)]
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hdiag ⊢
    rw [hdiag]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  have hrho_ne : discRho 1 (f.truncSvdTol (5 / 2)) ≠ discRho 1 f := fun h ↦ by
    have h1 := congr_fun h 1; rw [hf_trunc] at h1
    simp [discRho_apply, discInner_eq_sum, f] at h1
  have hkappa_ne : discKappa 1 v (f.truncSvdTol (5 / 2)) ≠ discKappa 1 v f := fun h ↦ by
    have h1 := congr_fun h 1; rw [hf_trunc] at h1
    simp [discKappa_apply, discInner_eq_sum, f, v] at h1
  obtain ⟨hr, hj, hk⟩ := prop_conservation zero_lt_one hw hsum hv3 h1v hv2v f (5 / 2)
  refine ⟨hf2_ne, htrunc_f2, fun h ↦ hf2_ne (htrunc_f2 ▸ h).symm, hcons_ne, hr, hj, hk,
    fun h0 ↦ by have h01 := congr_fun₂ (hf_trunc.symm.trans h0) 0 1; norm_num at h01,
    hrho_ne, hkappa_ne⟩

end Witnesses

end Papers.arxiv_2201_10397
