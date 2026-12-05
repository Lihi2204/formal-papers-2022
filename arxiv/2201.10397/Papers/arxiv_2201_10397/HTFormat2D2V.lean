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

public import Papers.arxiv_2201_10397.Discrete1D1V
public import Papers.arxiv_2201_10397.DiscreteProjection1D1V
public import Papers.arxiv_2201_10397.HTFormatDefs
public import Papers.arxiv_2201_10397.HTInner2D2V

/-!
# Conservative 2D2V HT Projection and Representation (`prop:2d2v`)

2D orthonormal velocity basis `htBasisV2D`, weighted orthogonal projection `discProj2D2V` and
scaled projection `htLiftProj2D2V`, explicit 4D hierarchical Tucker representation `htF1`, and
Proposition 4.1 (`prop_2d2v`) (`algorithm.tex`, Section 4.2),
building on `HTFormatDefs` and `HTInner2D2V`.

## Main declarations

- `htNormConsts`, `htB1_34`, `htBasisV2D`, `htBasisV2D_eq_contract`,
  `discWeightedInner2D_htBasisV2D`.
- `subspace2D2V`, `discProj2D2V`, `discProj2D2V_mem_span`, `discWeightedInner2D_discProj2D2V_eq`.
- `htLiftProj2D2V`, `htSmat`, `htSmat_eq_discInner2D`, `htB1_12`, `htB1_root`, `htF1`,
  `htF1_eval_eq_htLiftProj2D2V`, `htLiftProj2D2V_moments_eq`, `htF1_moments_formulas`,
  `prop_2d2v`.

## Source Notes

- Builds on the pointwise weight convention and explicit positivity/odd-moment symmetry
  hypotheses recorded in `Discrete1D1V` (`Source Notes 3–4`).
-/

@[expose] public section

namespace Papers.arxiv_2201_10397

open scoped Matrix

/-! ### 1. 2D2V Subspace Projection, HT Representation `htF1`, and `prop:2d2v` -/

section Prop2D2V

variable {N1 N2 Nv r1 r2 r3 r4 r12 r34 : ℕ}

/-- Normalization constants $c_l = \|V_l\|_{\mathbf{w}}$ (`l = 0, 1, 2` for $V_1, V_2, V_3$). -/
noncomputable def htNormConsts (hv : ℝ) (w v : Fin Nv → ℝ) (l : Fin 3) : ℝ :=
  discWeightedNorm hv w (discBasisVec hv w v l)
theorem htNormConsts_def (hv : ℝ) (w v : Fin Nv → ℝ) (l : Fin 3) :
    htNormConsts hv w v l = discWeightedNorm hv w (discBasisVec hv w v l) := rfl

private lemma htNormConsts_pos {hv : ℝ} {w v : Fin Nv → ℝ} (hhv : 0 < hv)
    (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v)) (l : Fin 3) :
    0 < htNormConsts hv w v l := by
  have : Nonempty (Fin Nv) := nonempty_of_sum_mul_sq_pos hsum
  rw [htNormConsts_def, discWeightedNorm_def, Real.sqrt_pos]
  fin_cases l <;> first | exact discWeightedNormSq_discV1_pos hhv hw |
    exact discWeightedNormSq_discV2_pos hhv hsum | exact hv3

/-- Transfer tensor $\mathbf{B}_1^{(3,4)} \in \mathbb{R}^{3 \times 3 \times 4}$ from
`\label{eq:B34f}`. -/
noncomputable def htB1_34 : Fin 3 → Fin 3 → Fin 4 → ℝ
  | 0, 0, 0 => 1 | 1, 0, 1 => 1 | 0, 1, 2 => 1
  | 2, 0, 3 => 1 / Real.sqrt 2 | 0, 2, 3 => 1 / Real.sqrt 2
  | _, _, _ => 0

/-- 2D orthonormal velocity basis $\{\mathbf{V}_1, \mathbf{V}_2, \mathbf{V}_3, \mathbf{V}_4\}$
(`Fin 4`-indexed) constructed in `\label{eq: V}`. -/
noncomputable def htBasisV2D (hv : ℝ) (w v : Fin Nv → ℝ) (k : Fin 4) (j1 j2 : Fin Nv) : ℝ :=
  let c (a : Fin 3) (j : Fin Nv) : ℝ := discOrthoBasisMat hv w v j a
  match k with
  | 0 => c 0 j1 * c 0 j2 | 1 => c 1 j1 * c 0 j2 | 2 => c 0 j1 * c 1 j2
  | 3 => (1 / Real.sqrt 2) * (c 2 j1 * c 0 j2) + (1 / Real.sqrt 2) * (c 0 j1 * c 2 j2)

@[simp] theorem htBasisV2D_zero (hv : ℝ) (w v : Fin Nv → ℝ) (j1 j2 : Fin Nv) :
    htBasisV2D hv w v 0 j1 j2 = discOrthoBasisMat hv w v j1 0 * discOrthoBasisMat hv w v j2 0 := rfl
@[simp] theorem htBasisV2D_one (hv : ℝ) (w v : Fin Nv → ℝ) (j1 j2 : Fin Nv) :
    htBasisV2D hv w v 1 j1 j2 = discOrthoBasisMat hv w v j1 1 * discOrthoBasisMat hv w v j2 0 := rfl
@[simp] theorem htBasisV2D_two (hv : ℝ) (w v : Fin Nv → ℝ) (j1 j2 : Fin Nv) :
    htBasisV2D hv w v 2 j1 j2 = discOrthoBasisMat hv w v j1 0 * discOrthoBasisMat hv w v j2 1 := rfl
@[simp] theorem htBasisV2D_three (hv : ℝ) (w v : Fin Nv → ℝ) (j1 j2 : Fin Nv) :
    htBasisV2D hv w v 3 j1 j2 =
      (1 / Real.sqrt 2) * (discOrthoBasisMat hv w v j1 2 * discOrthoBasisMat hv w v j2 0) +
      (1 / Real.sqrt 2) * (discOrthoBasisMat hv w v j1 0 * discOrthoBasisMat hv w v j2 2) := rfl

theorem htBasisV2D_eq_contract (hv : ℝ) (w v : Fin Nv → ℝ) (k : Fin 4) (j1 j2 : Fin Nv) :
    htBasisV2D hv w v k j1 j2 = ∑ l3 : Fin 3, ∑ l4 : Fin 3,
      htB1_34 l3 l4 k * (discOrthoBasisMat hv w v j1 l3 * discOrthoBasisMat hv w v j2 l4) := by
  fin_cases k <;> simp [htBasisV2D, Fin.sum_univ_three, htB1_34, add_comm]

private lemma discWeightedInner_orthoCol {hv : ℝ} {w v : Fin Nv → ℝ} (hhv : 0 < hv)
    (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (a b : Fin 3) : discWeightedInner hv w (fun j ↦ discOrthoBasisMat hv w v j a)
      (fun j ↦ discOrthoBasisMat hv w v j b) = if a = b then 1 else 0 := by
  have hQ := (Matrix.isQOrthonormal_def _ _).mp
    (isQOrthonormal_discOrthoBasisMat hhv hw hsum hv3 h1v hv2v)
  rw [show (if a = b then (1 : ℝ) else 0) = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b from
      Matrix.one_apply.symm, ← hQ, discWeightedInner_eq_qInner, Matrix.qInner_def,
    dotProduct, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]

/-- Orthonormality of `htBasisV2D hv w v` under `discWeightedInner2D hv hv w w`. -/
theorem discWeightedInner2D_htBasisV2D {hv : ℝ} {w v : Fin Nv → ℝ} (hhv : 0 < hv)
    (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (k k' : Fin 4) : discWeightedInner2D hv hv w w (htBasisV2D hv w v k)
      (htBasisV2D hv w v k') = if k = k' then 1 else 0 := by
  have ho := discWeightedInner_orthoCol hhv hw hsum hv3 h1v hv2v
  have hsq2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  let c : Fin 3 → Fin Nv → ℝ := fun a j ↦ discOrthoBasisMat hv w v j a
  have h0 : htBasisV2D hv w v 0 = fun j1 j2 ↦ c 0 j1 * c 0 j2 := rfl
  have h1 : htBasisV2D hv w v 1 = fun j1 j2 ↦ c 1 j1 * c 0 j2 := rfl
  have h2 : htBasisV2D hv w v 2 = fun j1 j2 ↦ c 0 j1 * c 1 j2 := rfl
  have h3 : htBasisV2D hv w v 3 = (1 / Real.sqrt 2) • (fun j1 j2 ↦ c 2 j1 * c 0 j2) +
      (1 / Real.sqrt 2) • (fun j1 j2 ↦ c 0 j1 * c 2 j2) := rfl
  fin_cases k <;> fin_cases k' <;>
    simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, h0, h1, h2, h3,
      discWeightedInner2D_add_left, discWeightedInner2D_add_right, discWeightedInner2D_smul_left,
      discWeightedInner2D_smul_right, discWeightedInner2D_sep] <;>
    simp only [c, ho, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
  nlinarith [hsq2]

/-- Macroscopic 2D2V conservation subspace
$\mathcal{N} = \mathrm{span}\{1\otimes 1, v\otimes 1, 1\otimes v, v^2\otimes 1 + 1\otimes v^2\}$
(`\label{eq: 2d2v_subspa}`). -/
def subspace2D2V (v : Fin Nv → ℝ) : Submodule ℝ (Fin Nv → Fin Nv → ℝ) :=
  Submodule.span ℝ {(fun _ _ ↦ 1), (fun j1 _ ↦ v j1), (fun _ j2 ↦ v j2),
    (fun j1 j2 ↦ (v j1) ^ 2 + (v j2) ^ 2)}

private lemma htBasisV2D_mem_subspace2D2V (hv : ℝ) (w v : Fin Nv → ℝ) (k : Fin 4) :
    htBasisV2D hv w v k ∈ subspace2D2V v := by
  let S := subspace2D2V v
  have hgen : (fun _ _ : Fin Nv ↦ (1 : ℝ)) ∈ S ∧ (fun j1 _ : Fin Nv ↦ v j1) ∈ S ∧
      (fun _ j2 : Fin Nv ↦ v j2) ∈ S ∧
      (fun j1 j2 : Fin Nv ↦ (v j1) ^ 2 + (v j2) ^ 2) ∈ S := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact Submodule.subset_span (by simp)
  fin_cases k <;> simp only [Fin.isValue, Fin.reduceFinMk]
  · convert S.smul_mem (htNormConsts hv w v 0 * htNormConsts hv w v 0)⁻¹ hgen.1
    ext; simp [htBasisV2D, discOrthoBasisMat_apply, discBasisVec_def, htNormConsts_def]
  · convert S.smul_mem (htNormConsts hv w v 0 * htNormConsts hv w v 1)⁻¹ hgen.2.1
    ext; simp [htBasisV2D, discOrthoBasisMat_apply, discBasisVec_def, htNormConsts_def]; ring
  · convert S.smul_mem (htNormConsts hv w v 0 * htNormConsts hv w v 1)⁻¹ hgen.2.2.1
    ext; simp [htBasisV2D, discOrthoBasisMat_apply, discBasisVec_def, htNormConsts_def]; ring
  · convert S.smul_mem (1 / Real.sqrt 2 * (htNormConsts hv w v 0 * htNormConsts hv w v 2)⁻¹)
      (S.sub_mem hgen.2.2.2 (S.smul_mem (2 * discOrthoConst hv w v) hgen.1))
    ext; simp [htBasisV2D, discOrthoBasisMat_apply, discBasisVec_def, htNormConsts_def]; ring

/-- Weighted orthogonal projection onto `subspace2D2V v`. -/
noncomputable def discProj2D2V (hv : ℝ) (w v : Fin Nv → ℝ) (g : Fin Nv → Fin Nv → ℝ) :
    Fin Nv → Fin Nv → ℝ := fun j1 j2 ↦ ∑ k : Fin 4,
  discWeightedInner2D hv hv w w g (htBasisV2D hv w v k) * htBasisV2D hv w v k j1 j2
theorem discProj2D2V_def (hv : ℝ) (w v : Fin Nv → ℝ) (g : Fin Nv → Fin Nv → ℝ) :
    discProj2D2V hv w v g = fun j1 j2 ↦ ∑ k : Fin 4,
      discWeightedInner2D hv hv w w g (htBasisV2D hv w v k) * htBasisV2D hv w v k j1 j2 := rfl
@[simp, grind =] theorem discProj2D2V_apply (hv : ℝ) (w v : Fin Nv → ℝ)
    (g : Fin Nv → Fin Nv → ℝ) (j1 j2 : Fin Nv) : discProj2D2V hv w v g j1 j2 = ∑ k : Fin 4,
      discWeightedInner2D hv hv w w g (htBasisV2D hv w v k) * htBasisV2D hv w v k j1 j2 := rfl

theorem discProj2D2V_mem_span (hv : ℝ) (w v : Fin Nv → ℝ) (g : Fin Nv → Fin Nv → ℝ) :
    discProj2D2V hv w v g ∈ subspace2D2V v := by
  rw [show discProj2D2V hv w v g = ∑ k : Fin 4,
      discWeightedInner2D hv hv w w g (htBasisV2D hv w v k) • htBasisV2D hv w v k by
    ext; simp [Finset.sum_apply]]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (htBasisV2D_mem_subspace2D2V hv w v k)

private lemma basis_generators_eq_htBasis {hv : ℝ} {w v : Fin Nv → ℝ}
    (hc0 : htNormConsts hv w v 0 ≠ 0) (hc1 : htNormConsts hv w v 1 ≠ 0)
    (hc2 : htNormConsts hv w v 2 ≠ 0) :
    (fun _ _ : Fin Nv ↦ (1 : ℝ)) = (htNormConsts hv w v 0 ^ 2) • htBasisV2D hv w v 0 ∧
    (fun j1 _ : Fin Nv ↦ v j1) =
      (htNormConsts hv w v 0 * htNormConsts hv w v 1) • htBasisV2D hv w v 1 ∧
    (fun _ j2 : Fin Nv ↦ v j2) =
      (htNormConsts hv w v 0 * htNormConsts hv w v 1) • htBasisV2D hv w v 2 ∧
    (fun j1 j2 : Fin Nv ↦ (1 / 2 : ℝ) * ((v j1) ^ 2 + (v j2) ^ 2)) =
      ((1 / Real.sqrt 2) * htNormConsts hv w v 0 * htNormConsts hv w v 2) • htBasisV2D hv w v 3 +
        (discOrthoConst hv w v * htNormConsts hv w v 0 ^ 2) • htBasisV2D hv w v 0 := by
  simp [htNormConsts_def, discBasisVec_def] at hc0 hc1 hc2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
    simp [htBasisV2D, discOrthoBasisMat_apply, discBasisVec_def, htNormConsts_def] <;>
    field_simp [hc0, hc1, hc2]
  rw [Real.sq_sqrt (by norm_num)]; ring

/-- Variational characterization of `discProj2D2V`:
`⟨discProj2D2V hv w v g, ψ⟩_w = ⟨g, ψ⟩_w` for every `ψ ∈ subspace2D2V v`. -/
theorem discWeightedInner2D_discProj2D2V_eq {hv : ℝ} {w v : Fin Nv → ℝ} (hhv : 0 < hv)
    (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (g : Fin Nv → Fin Nv → ℝ) {ψ : Fin Nv → Fin Nv → ℝ} (hψ : ψ ∈ subspace2D2V v) :
    discWeightedInner2D hv hv w w (discProj2D2V hv w v g) ψ =
      discWeightedInner2D hv hv w w g ψ := by
  have hbasis : ∀ m : Fin 4,
      discWeightedInner2D hv hv w w (discProj2D2V hv w v g) (htBasisV2D hv w v m) =
        discWeightedInner2D hv hv w w g (htBasisV2D hv w v m) := fun m ↦ by
    rw [show discProj2D2V hv w v g = ∑ k : Fin 4,
        discWeightedInner2D hv hv w w g (htBasisV2D hv w v k) • htBasisV2D hv w v k by
      ext; simp [Finset.sum_apply], discWeightedInner2D_comm, discWeightedInner2D_sum_right]
    simp [discWeightedInner2D_htBasisV2D hhv hw hsum hv3 h1v hv2v]
  obtain ⟨hg0, hg1, hg2, hg3⟩ := basis_generators_eq_htBasis
    (htNormConsts_pos hhv hw hsum hv3 0).ne' (htNormConsts_pos hhv hw hsum hv3 1).ne'
    (htNormConsts_pos hhv hw hsum hv3 2).ne'
  induction hψ using Submodule.span_induction with
  | mem _ hy =>
    rcases hy with rfl | rfl | rfl | rfl <;>
      try simp only [hg0, hg1, hg2, discWeightedInner2D_smul_right, hbasis]
    rw [show (fun j1 j2 : Fin Nv ↦ (v j1) ^ 2 + (v j2) ^ 2) =
        (2 : ℝ) • (fun j1 j2 : Fin Nv ↦ (1 / 2 : ℝ) * ((v j1) ^ 2 + (v j2) ^ 2))
        by ext; simp, hg3]
    simp only [discWeightedInner2D_smul_right, discWeightedInner2D_add_right, hbasis 3, hbasis 0]
  | zero => simp
  | add _ _ _ _ hy hz => simp [discWeightedInner2D_add_right, hy, hz]
  | smul _ _ _ hy => simp [discWeightedInner2D_smul_right, hy]

/-- Scaled orthogonal projection operator $\tilde{P}$ on `Tensor4D N1 N2 Nv Nv`. -/
noncomputable def htLiftProj2D2V (hv : ℝ) (w v : Fin Nv → ℝ)
    (f : Tensor4D N1 N2 Nv Nv) : Tensor4D N1 N2 Nv Nv :=
  fun x ↦ w (x 2) * w (x 3) *
    discProj2D2V hv w v (fun j1 j2 ↦ velSlice4D f (x 0) (x 1) j1 j2 / (w j1 * w j2)) (x 2) (x 3)
@[simp, grind =] theorem htLiftProj2D2V_apply (hv : ℝ) (w v : Fin Nv → ℝ)
    (f : Tensor4D N1 N2 Nv Nv) (x : (k : Fin 4) → Fin (shape4D N1 N2 Nv Nv k)) :
    htLiftProj2D2V hv w v f x = w (x 2) * w (x 3) *
      discProj2D2V hv w v (fun j1 j2 ↦ velSlice4D f (x 0) (x 1) j1 j2 / (w j1 * w j2))
        (x 2) (x 3) := rfl

/-- Dimension-by-dimension overlap matrix `S_{k, l34}` (`\label{eq: S}`) computed via 1D
`discInner` along nodes `3` and `4`. -/
noncomputable def htSmat (H : HTTensor4D N1 N2 Nv Nv r1 r2 r3 r4 r12 r34) (hv : ℝ)
    (w v : Fin Nv → ℝ) (k : Fin 4) (l34 : Fin r34) : ℝ :=
  let c (a : Fin 3) (j : Fin Nv) : ℝ := discOrthoBasisMat hv w v j a
  ∑ l3 : Fin r3, ∑ l4 : Fin r4, H.B34 l3 l4 l34 * match k with
    | 0 => discInner hv (fun j ↦ H.U3 j l3) (c 0) * discInner hv (fun j ↦ H.U4 j l4) (c 0)
    | 1 => discInner hv (fun j ↦ H.U3 j l3) (c 1) * discInner hv (fun j ↦ H.U4 j l4) (c 0)
    | 2 => discInner hv (fun j ↦ H.U3 j l3) (c 0) * discInner hv (fun j ↦ H.U4 j l4) (c 1)
    | 3 => (1 / Real.sqrt 2) *
        (discInner hv (fun j ↦ H.U3 j l3) (c 2) * discInner hv (fun j ↦ H.U4 j l4) (c 0) +
         discInner hv (fun j ↦ H.U3 j l3) (c 0) * discInner hv (fun j ↦ H.U4 j l4) (c 2))

/-- Equivalence between dimension-by-dimension `htSmat` and 2D velocity inner product
`⟨U^{(3,4)}_{l34}, V_k⟩`. -/
theorem htSmat_eq_discInner2D (H : HTTensor4D N1 N2 Nv Nv r1 r2 r3 r4 r12 r34) (hv : ℝ)
    (w v : Fin Nv → ℝ) (k : Fin 4) (l34 : Fin r34) :
    htSmat H hv w v k l34 = discInner2D hv hv (H.node34Frame l34) (htBasisV2D hv w v k) := by
  rw [show H.node34Frame l34 = ∑ l3 : Fin r3, ∑ l4 : Fin r4,
      H.B34 l3 l4 l34 • (fun j1 j2 ↦ H.U3 j1 l3 * H.U4 j2 l4) by
    ext; simp [HTTensor4D.node34Frame_apply, Finset.sum_apply], discInner2D_sum_left]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [discInner2D_sum_left]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [discInner2D_smul_left]; congr 1
  fin_cases k <;> simp only [Fin.isValue, Fin.reduceFinMk] <;>
    try exact (discInner2D_sep hv hv _ _ _ _).symm
  rw [show htBasisV2D hv w v 3 =
      (1 / Real.sqrt 2) • (fun j1 j2 ↦
          discOrthoBasisMat hv w v j1 2 * discOrthoBasisMat hv w v j2 0) +
      (1 / Real.sqrt 2) • (fun j1 j2 ↦
          discOrthoBasisMat hv w v j1 0 * discOrthoBasisMat hv w v j2 2) from rfl,
    discInner2D_add_right, discInner2D_smul_right, discInner2D_smul_right,
    discInner2D_sep, discInner2D_sep, mul_add]

/-- Projected spatial transfer tensor
$\mathbf{B}_1^{(1,2)} \in \mathbb{R}^{r_1 \times r_2 \times 4}$ (`\label{eq: B1_12}`). -/
noncomputable def htB1_12 (H : HTTensor4D N1 N2 Nv Nv r1 r2 r3 r4 r12 r34) (hv : ℝ)
    (w v : Fin Nv → ℝ) (l1 : Fin r1) (l2 : Fin r2) (k : Fin 4) : ℝ :=
  ∑ l12 : Fin r12, ∑ l34 : Fin r34, H.B12 l1 l2 l12 * htSmat H hv w v k l34 * H.B1234 l12 l34

/-- Root transfer matrix $\mathbf{B}_1^{(1,2,3,4)} = \mathbf{I}_{4 \times 4}$ (`\label{eq: B1}`). -/
def htB1_root : Matrix (Fin 4) (Fin 4) ℝ := 1

/-- Explicit conservative 4D HT component $\mathbf{f}_1$ (`\label{eq:htd_f1_nested}`,
`\label{fig:f1}`) with weighted leaf frames $w \star U_1^{(3)}, w \star U_1^{(4)}$ and ranks
$r_1, r_2, 3, 3, 4, 4$. -/
noncomputable def htF1 (H : HTTensor4D N1 N2 Nv Nv r1 r2 r3 r4 r12 r34) (hv : ℝ)
    (w v : Fin Nv → ℝ) : HTTensor4D N1 N2 Nv Nv r1 r2 3 3 4 4 where
  U1 := H.U1; U2 := H.U2
  U3 := Matrix.of fun j l ↦ w j * discOrthoBasisMat hv w v j l
  U4 := Matrix.of fun j l ↦ w j * discOrthoBasisMat hv w v j l
  B12 := htB1_12 H hv w v; B34 := htB1_34; B1234 := htB1_root

private lemma htF1_node34Frame_eq (H : HTTensor4D N1 N2 Nv Nv r1 r2 r3 r4 r12 r34)
    (hv : ℝ) (w v : Fin Nv → ℝ) (k : Fin 4) (j1 j2 : Fin Nv) :
    (htF1 H hv w v).node34Frame k j1 j2 = w j1 * w j2 * htBasisV2D hv w v k j1 j2 := by
  rw [HTTensor4D.node34Frame_apply, htBasisV2D_eq_contract, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [htF1]; ring

private lemma htF1_node12Frame_eq (H : HTTensor4D N1 N2 Nv Nv r1 r2 r3 r4 r12 r34)
    (hv : ℝ) (w v : Fin Nv → ℝ) (k : Fin 4) (i1 : Fin N1) (i2 : Fin N2) :
    (htF1 H hv w v).node12Frame k i1 i2 = ∑ l12 : Fin r12, ∑ l34 : Fin r34,
      H.B1234 l12 l34 * htSmat H hv w v k l34 * H.node12Frame l12 i1 i2 := by
  simp only [HTTensor4D.node12Frame_apply, htF1, htB1_12, Finset.sum_mul, Finset.mul_sum]
  calc ∑ l1 : Fin r1, ∑ l2 : Fin r2, ∑ l12 : Fin r12, ∑ l34 : Fin r34,
        H.B12 l1 l2 l12 * htSmat H hv w v k l34 * H.B1234 l12 l34 * (H.U1 i1 l1 * H.U2 i2 l2)
      = ∑ p : Fin r1 × Fin r2, ∑ q : Fin r12 × Fin r34, H.B12 p.1 p.2 q.1 *
          htSmat H hv w v k q.2 * H.B1234 q.1 q.2 * (H.U1 i1 p.1 * H.U2 i2 p.2) := by
        simp [Fintype.sum_prod_type]
    _ = _ := by
        rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma htF1_eval_apply_eq (H : HTTensor4D N1 N2 Nv Nv r1 r2 r3 r4 r12 r34)
    (hv : ℝ) (w v : Fin Nv → ℝ) (x : (k : Fin 4) → Fin (shape4D N1 N2 Nv Nv k)) :
    (htF1 H hv w v).eval x = w (x 2) * w (x 3) *
      ∑ k : Fin 4, (htF1 H hv w v).node12Frame k (x 0) (x 1) *
        htBasisV2D hv w v k (x 2) (x 3) := by
  rw [HTTensor4D.eval_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [show (htF1 H hv w v).B1234 = htB1_root from rfl, htB1_root, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    htF1_node34Frame_eq]; ring

/-- Explicit HT representation `(htF1 H hv w v).eval = htLiftProj2D2V hv w v H.eval`
(`\label{eq:htd_f1_nested}`, `\label{eq:htd_f1_nested_b}`). -/
theorem htF1_eval_eq_htLiftProj2D2V (H : HTTensor4D N1 N2 Nv Nv r1 r2 r3 r4 r12 r34)
    (hv : ℝ) {w : Fin Nv → ℝ} (hw : ∀ j, w j ≠ 0) (v : Fin Nv → ℝ) :
    (htF1 H hv w v).eval = htLiftProj2D2V hv w v H.eval := by
  ext x; rw [htF1_eval_apply_eq, htLiftProj2D2V_apply, discProj2D2V_apply]
  congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_; congr 1
  rw [htF1_node12Frame_eq, discWeightedInner2D_div_left hv hv hw hw,
    show velSlice4D H.eval (x 0) (x 1) = ∑ l12 : Fin r12, ∑ l34 : Fin r34,
      (H.B1234 l12 l34 * H.node12Frame l12 (x 0) (x 1)) • H.node34Frame l34 by
      ext; simp [velSlice4D_apply, HTTensor4D.eval_apply, Finset.sum_apply, mul_assoc],
    discInner2D_sum_left]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [discInner2D_sum_left]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [discInner2D_smul_left, htSmat_eq_discInner2D]; ring

/-- Moment preservation of `htLiftProj2D2V` on `(discRho2D, discJ1_2D, discJ2_2D, discKappa2D)`. -/
theorem htLiftProj2D2V_moments_eq {hv : ℝ} {w v : Fin Nv → ℝ} (hhv : 0 < hv)
    (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (f : Tensor4D N1 N2 Nv Nv) :
    discRho2D hv hv (htLiftProj2D2V hv w v f) = discRho2D hv hv f ∧
    discJ1_2D hv hv v (htLiftProj2D2V hv w v f) = discJ1_2D hv hv v f ∧
    discJ2_2D hv hv v (htLiftProj2D2V hv w v f) = discJ2_2D hv hv v f ∧
    discKappa2D hv hv v v (htLiftProj2D2V hv w v f) = discKappa2D hv hv v v f := by
  have hm : ∀ (g : Fin Nv → Fin Nv → ℝ), g ∈ subspace2D2V v → ∀ i1 i2,
      discInner2D hv hv (velSlice4D (htLiftProj2D2V hv w v f) i1 i2) g =
        discInner2D hv hv (velSlice4D f i1 i2) g := fun g hg i1 i2 ↦ by
    change discInner2D hv hv (fun j1 j2 ↦ w j1 * w j2 *
        discProj2D2V hv w v (fun a b ↦ velSlice4D f i1 i2 a b / (w a * w b)) j1 j2) g = _
    rw [← discWeightedInner2D_eq_discInner2D_mul,
      discWeightedInner2D_discProj2D2V_eq hhv hw hsum hv3 h1v hv2v _ hg,
      discWeightedInner2D_div_left hv hv (fun j ↦ (hw j).ne') (fun j ↦ (hw j).ne')]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i1 i2
  · exact hm _ (Submodule.subset_span (by simp)) i1 i2
  · exact hm _ (Submodule.subset_span (by simp)) i1 i2
  · exact hm _ (Submodule.subset_span (by simp)) i1 i2
  · exact hm _ (Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.subset_span (by simp))) i1 i2

/-- Explicit macroscopic moment formulas `\label{eq: rho1}`–`\label{eq: kappa1}` for
`(htF1 H hv w v).eval` in terms of `(htF1 H hv w v).node12Frame`. -/
theorem htF1_moments_formulas (H : HTTensor4D N1 N2 Nv Nv r1 r2 r3 r4 r12 r34)
    {hv : ℝ} {w v : Fin Nv → ℝ} (hhv : 0 < hv) (hw : ∀ j, 0 < w j)
    (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (i1 : Fin N1) (i2 : Fin N2) :
    discRho2D hv hv (htF1 H hv w v).eval i1 i2 =
      htNormConsts hv w v 0 ^ 2 * (htF1 H hv w v).node12Frame 0 i1 i2 ∧
    discJ1_2D hv hv v (htF1 H hv w v).eval i1 i2 =
      htNormConsts hv w v 0 * htNormConsts hv w v 1 * (htF1 H hv w v).node12Frame 1 i1 i2 ∧
    discJ2_2D hv hv v (htF1 H hv w v).eval i1 i2 =
      htNormConsts hv w v 0 * htNormConsts hv w v 1 * (htF1 H hv w v).node12Frame 2 i1 i2 ∧
    discKappa2D hv hv v v (htF1 H hv w v).eval i1 i2 =
      (1 / Real.sqrt 2) * htNormConsts hv w v 0 * htNormConsts hv w v 2 *
          (htF1 H hv w v).node12Frame 3 i1 i2 +
        discOrthoConst hv w v * discRho2D hv hv (htF1 H hv w v).eval i1 i2 := by
  obtain ⟨hg0, hg1, hg2, hg3⟩ := basis_generators_eq_htBasis
    (htNormConsts_pos hhv hw hsum hv3 0).ne' (htNormConsts_pos hhv hw hsum hv3 1).ne'
    (htNormConsts_pos hhv hw hsum hv3 2).ne'
  have horth := discWeightedInner2D_htBasisV2D hhv hw hsum hv3 h1v hv2v
  have hpair : ∀ m : Fin 4,
      discInner2D hv hv (velSlice4D (htF1 H hv w v).eval i1 i2) (htBasisV2D hv w v m) =
        (htF1 H hv w v).node12Frame m i1 i2 := fun m ↦ by
    rw [show velSlice4D (htF1 H hv w v).eval i1 i2 = fun j1 j2 ↦ w j1 * w j2 *
        (∑ k : Fin 4, (htF1 H hv w v).node12Frame k i1 i2 • htBasisV2D hv w v k) j1 j2 by
        ext j1 j2; rw [velSlice4D_apply, htF1_eval_apply_eq]; simp [Finset.sum_apply, smul_eq_mul],
      ← discWeightedInner2D_eq_discInner2D_mul, discWeightedInner2D_comm,
      discWeightedInner2D_sum_right]; simp [horth]
  refine ⟨by rw [discRho2D_apply, hg0, discInner2D_smul_right, hpair 0],
    by rw [discJ1_2D_apply, hg1, discInner2D_smul_right, hpair 1],
    by rw [discJ2_2D_apply, hg2, discInner2D_smul_right, hpair 2], ?_⟩
  rw [discKappa2D_apply, hg3, discInner2D_add_right, discInner2D_smul_right,
    discInner2D_smul_right, hpair 3, hpair 0, discRho2D_apply, hg0,
    discInner2D_smul_right, hpair 0]; ring

/-- **Proposition 4.1 (`\label{prop:2d2v}`)**: Under the Source Note 4 hypotheses,
`(htF1 H hv w v).eval` equals `htLiftProj2D2V hv w v H.eval`, satisfies
`\label{eq: rho1}`–`\label{eq: kappa1}`, preserves `(discRho2D, discJ1_2D, discJ2_2D, discKappa2D)`
(`\label{eq:rho_j_kappa_2d2v}`), and has zero macroscopic moments for
`H.eval - (htF1 H hv w v).eval`. -/
theorem prop_2d2v (H : HTTensor4D N1 N2 Nv Nv r1 r2 r3 r4 r12 r34) {hv : ℝ} {w v : Fin Nv → ℝ}
    (hhv : 0 < hv) (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0) :
    (htF1 H hv w v).eval = htLiftProj2D2V hv w v H.eval ∧
    (∀ i1 i2,
      discRho2D hv hv (htF1 H hv w v).eval i1 i2 =
        htNormConsts hv w v 0 ^ 2 * (htF1 H hv w v).node12Frame 0 i1 i2 ∧
      discJ1_2D hv hv v (htF1 H hv w v).eval i1 i2 =
        htNormConsts hv w v 0 * htNormConsts hv w v 1 * (htF1 H hv w v).node12Frame 1 i1 i2 ∧
      discJ2_2D hv hv v (htF1 H hv w v).eval i1 i2 =
        htNormConsts hv w v 0 * htNormConsts hv w v 1 * (htF1 H hv w v).node12Frame 2 i1 i2 ∧
      discKappa2D hv hv v v (htF1 H hv w v).eval i1 i2 =
        (1 / Real.sqrt 2) * htNormConsts hv w v 0 * htNormConsts hv w v 2 *
            (htF1 H hv w v).node12Frame 3 i1 i2 +
          discOrthoConst hv w v * discRho2D hv hv (htF1 H hv w v).eval i1 i2) ∧
    discRho2D hv hv (htF1 H hv w v).eval = discRho2D hv hv H.eval ∧
    discJ1_2D hv hv v (htF1 H hv w v).eval = discJ1_2D hv hv v H.eval ∧
    discJ2_2D hv hv v (htF1 H hv w v).eval = discJ2_2D hv hv v H.eval ∧
    discKappa2D hv hv v v (htF1 H hv w v).eval = discKappa2D hv hv v v H.eval ∧
    (∀ i1 i2,
      discRho2D hv hv H.eval i1 i2 = ∑ l12 : Fin r12, ∑ l34 : Fin r34,
        H.B1234 l12 l34 * (htSmat H hv w v 0 l34 * htNormConsts hv w v 0 ^ 2) *
          H.node12Frame l12 i1 i2 ∧
      discJ1_2D hv hv v H.eval i1 i2 = ∑ l12 : Fin r12, ∑ l34 : Fin r34, H.B1234 l12 l34 *
        (htSmat H hv w v 1 l34 * (htNormConsts hv w v 0 * htNormConsts hv w v 1)) *
          H.node12Frame l12 i1 i2 ∧
      discJ2_2D hv hv v H.eval i1 i2 = ∑ l12 : Fin r12, ∑ l34 : Fin r34, H.B1234 l12 l34 *
        (htSmat H hv w v 2 l34 * (htNormConsts hv w v 0 * htNormConsts hv w v 1)) *
          H.node12Frame l12 i1 i2 ∧
      discKappa2D hv hv v v H.eval i1 i2 = ∑ l12 : Fin r12, ∑ l34 : Fin r34, H.B1234 l12 l34 *
        (htSmat H hv w v 3 l34 *
            ((1 / Real.sqrt 2) * htNormConsts hv w v 0 * htNormConsts hv w v 2) +
          htSmat H hv w v 0 l34 * htNormConsts hv w v 0 ^ 2 * discOrthoConst hv w v) *
        H.node12Frame l12 i1 i2) ∧
    discRho2D hv hv (H.eval - (htF1 H hv w v).eval) = 0 ∧
    discJ1_2D hv hv v (H.eval - (htF1 H hv w v).eval) = 0 ∧
    discJ2_2D hv hv v (H.eval - (htF1 H hv w v).eval) = 0 ∧
    discKappa2D hv hv v v (H.eval - (htF1 H hv w v).eval) = 0 := by
  have heval := htF1_eval_eq_htLiftProj2D2V H hv (fun j ↦ (hw j).ne') v
  obtain ⟨hrho, hJ1, hJ2, hkappa⟩ := htLiftProj2D2V_moments_eq hhv hw hsum hv3 h1v hv2v H.eval
  rw [← heval] at hrho hJ1 hJ2 hkappa
  have hforms := htF1_moments_formulas H hhv hw hsum hv3 h1v hv2v
  refine ⟨heval, hforms, hrho, hJ1, hJ2, hkappa, fun i1 i2 ↦ ?_,
    by rw [discRho2D_sub, hrho, sub_self], by rw [discJ1_2D_sub, hJ1, sub_self],
    by rw [discJ2_2D_sub, hJ2, sub_self], by rw [discKappa2D_sub, hkappa, sub_self]⟩
  obtain ⟨hr1, hj1, hj2, hk1⟩ := hforms i1 i2
  rw [← hrho, ← hJ1, ← hJ2, ← hkappa]
  simp_rw [htF1_node12Frame_eq] at hr1 hj1 hj2 hk1
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    first | rw [hk1, hr1] | rw [hr1] | rw [hj1] | rw [hj2]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end Prop2D2V

end Papers.arxiv_2201_10397
