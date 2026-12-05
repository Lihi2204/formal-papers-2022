module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyin Chen, Marjan Sheibani, "Group
   inverse for anti-triangular block operator matrices", arXiv:2203.09086v1,
   https://arxiv.org/abs/2203.09086. Original paper copyright (c) 2022 Huanyin Chen, Marjan
   Sheibani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2203_09086.AntiTriangular

/-!
# Section 2 Corollaries 2.4–2.5, Counterexamples, and Banach-Space Specializations

This module continues the formalization of Section 2 of Huanyin Chen and Marjan Sheibani,
*"Group inverse for anti-triangular block operator matrices"* (`arXiv:2203.09086v1`), proving
Corollary 2.4 (together with the Banach-space unilateral-shift counterexample showing that the
hypothesis `IsDrazinInvertible (E * drazinSpectralIdempotent F)` cannot be omitted), Corollary 2.5
(under $E F = \lambda F E$ and under $E F^2 = F E F$, together with the $3 \times 3$ complex
nilpotent matrix and Banach-operator counterexample when $F$ has Drazin index $2$), and
Banach-space bounded linear operator specializations on $X \times X$.
-/

@[expose] public section

namespace Papers.arxiv_2203_09086

open Matrix MulOpposite

/-! ### 1. Corollary 2.4: $\begin{pmatrix} E & I \\ F & 0 \end{pmatrix}$ Under $F^{\pi} E F = 0$ -/

section Corollary24
variable {R : Type*} [Ring R]

private lemma antiTriangularLeftId_def (E F : R) :
    antiTriangularLeftId E F = !![E, F; 1, 0] := rfl

/-- Block $\Gamma = F^{\pi} E^D F^{\pi}$ of Corollary 2.4 (line 454 of `arXiv:2203.09086v1`). -/
noncomputable def cor24Gamma (E F : R) : R :=
  drazinSpectralIdempotent F * drazinInverse E * drazinSpectralIdempotent F
/-- Block $\Delta = F^{\#} + (F^{\pi} E^D)^2 - F^{\#} E F^{\pi} E^D$ of Corollary 2.4 (line 455). -/
noncomputable def cor24Delta (E F : R) : R :=
  drazinInverse F + (drazinSpectralIdempotent F * drazinInverse E) ^ 2 -
    drazinInverse F * E * drazinSpectralIdempotent F * drazinInverse E
/-- Block $\Lambda = I - E F^{\pi} E^D F^{\pi}$ of Corollary 2.4 (line 456). -/
noncomputable def cor24Lambda (E F : R) : R :=
  1 - E * drazinSpectralIdempotent F * drazinInverse E * drazinSpectralIdempotent F
/-- Block $\Xi = F^{\pi} E^D - E F^{\#} - E (F^{\pi} E^D)^2 + E F^{\#} E F^{\pi} E^D$ (line 457). -/
noncomputable def cor24Xi (E F : R) : R :=
  drazinSpectralIdempotent F * drazinInverse E - E * drazinInverse F -
    E * (drazinSpectralIdempotent F * drazinInverse E) ^ 2 +
    E * drazinInverse F * E * drazinSpectralIdempotent F * drazinInverse E
/-- Explicit group-inverse matrix for Corollary 2.4 (lines 447–458 of `arXiv:2203.09086v1`). -/
noncomputable def antiTriangularRightIdGroupInvLeft (E F : R) : Matrix (Fin 2) (Fin 2) R :=
  !![cor24Gamma E F, cor24Delta E F; cor24Lambda E F, cor24Xi E F]
/-- **Corollary 2.4 of `arXiv:2203.09086v1`** (lines 436–446, with the standing hypothesis
`IsDrazinInvertible (E * drazinSpectralIdempotent F)` required by its proof on line 474). -/
theorem corollary_2_4 {E F : R} (hE : IsDrazinInvertible E) (hF : IsDrazinInvertible F)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : drazinSpectralIdempotent F * E * F = 0) :
    IsGroupInvertible (antiTriangularRightId E F) ↔
      IsGroupInvertible F ∧ drazinSpectralIdempotent F * drazinSpectralIdempotent E = 0 := by
  rw [antiTriangularRightId_eq_mul_antiTriangularLeftId_mul_inv E F]
  exact (isGroupInvertible_conj (antiTriangularSimUnit E) (antiTriangularLeftId E F)).trans
    (theorem_2_3 hE hF hEF hFEF)
/-- **Corollary 2.4 explicit group-inverse representation** (lines 447–500). -/
theorem corollary_2_4_drazinInverse {E F : R} (hE : IsDrazinInvertible E)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : drazinSpectralIdempotent F * E * F = 0) (hF : IsGroupInvertible F)
    (hFE_pi : drazinSpectralIdempotent F * drazinSpectralIdempotent E = 0) :
    drazinInverse (antiTriangularRightId E F) = antiTriangularRightIdGroupInvLeft E F := by
  have hFE_eq : drazinSpectralIdempotent F * drazinInverse E * E =
      drazinSpectralIdempotent F := by
    have h0 := hFE_pi
    rw [drazinSpectralIdempotent_def E, (commute_drazinInverse E).eq, mul_sub, mul_one,
      ← mul_assoc, sub_eq_zero] at h0; exact h0.symm
  have hF_pi : F * drazinInverse F = 1 - drazinSpectralIdempotent F :=
    (one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse F).symm
  have hsq_E : (drazinSpectralIdempotent F * drazinInverse E) ^ 2 * E = cor24Gamma E F := by
    calc (drazinSpectralIdempotent F * drazinInverse E) ^ 2 * E
        = drazinSpectralIdempotent F * drazinInverse E *
            (drazinSpectralIdempotent F * drazinInverse E * E) := by rw [sq]; simp only [mul_assoc]
      _ = cor24Gamma E F := by rw [hFE_eq, cor24Gamma]
  have hcancel_E : drazinInverse F * E * drazinSpectralIdempotent F * drazinInverse E * E =
      drazinInverse F * E * drazinSpectralIdempotent F := by
    calc drazinInverse F * E * drazinSpectralIdempotent F * drazinInverse E * E
        = drazinInverse F * E * (drazinSpectralIdempotent F * drazinInverse E * E) := by
          simp only [mul_assoc]
      _ = drazinInverse F * E * drazinSpectralIdempotent F := by rw [hFE_eq]
  have hright : antiTriangularLeftIdGroupInv E F *
      (↑(antiTriangularSimUnit E)⁻¹ : Matrix (Fin 2) (Fin 2) R) =
      !![1, drazinSpectralIdempotent F * drazinInverse E; cor24Gamma E F, cor24Delta E F] := by
    rw [antiTriangularLeftIdGroupInv_def, antiTriangularSimUnit_inv_val, mul_eta_fin2]
    refine matrix_fin2_ext ?_ (by simp) ?_ (by simp [cor24Delta])
    · change drazinSpectralIdempotent F * drazinInverse E * E + F * drazinInverse F * 1 = 1
      rw [hFE_eq, mul_one, hF_pi, add_sub_cancel]
    · calc (drazinInverse F + (drazinSpectralIdempotent F * drazinInverse E) ^ 2 -
            drazinInverse F * E * drazinSpectralIdempotent F * drazinInverse E) * E +
          -(drazinInverse F * E * F * drazinInverse F) * 1
          = drazinInverse F * E + (drazinSpectralIdempotent F * drazinInverse E) ^ 2 * E -
              drazinInverse F * E * drazinSpectralIdempotent F * drazinInverse E * E -
              drazinInverse F * E * F * drazinInverse F := by noncomm_ring
        _ = cor24Gamma E F := by
            rw [hsq_E, hcancel_E, drazinSpectralIdempotent_def F]; noncomm_ring
  rw [antiTriangularRightId_eq_mul_antiTriangularLeftId_mul_inv E F,
    drazinInverse_conj (antiTriangularSimUnit E) (antiTriangularLeftId E F),
    theorem_2_3_drazinInverse hE hEF hFEF hF hFE_pi, Matrix.mul_assoc, hright,
    antiTriangularSimUnit_val, mul_eta_fin2, antiTriangularRightIdGroupInvLeft]
  refine matrix_fin2_ext (by simp) (by simp) ?_ ?_
  · dsimp [cor24Lambda, cor24Gamma]; noncomm_ring
  · dsimp [cor24Xi, cor24Delta]; noncomm_ring
end Corollary24

/-! ### 2. Banach-Space Shift Counterexample for Corollary 2.4 -/

section Corollary24Counterexample

/-- The complex Banach space $\ell^{\infty}(\mathbb{N}, \mathbb{C}) \times
\ell^{\infty}(\mathbb{N}, \mathbb{C})$, realized via `BoundedContinuousFunction ℕ ℂ`. -/
abbrev BanachShiftSpace : Type :=
  BoundedContinuousFunction ℕ ℂ × BoundedContinuousFunction ℕ ℂ

/-- `BanachShiftSpace` is a complete complex normed space (a complex Banach space). -/
theorem completeSpace_banachShiftSpace : CompleteSpace BanachShiftSpace := inferInstance

/-- Bounded unilateral right shift $S \in \mathcal{B}(\ell^{\infty}(\mathbb{N}, \mathbb{C}))$. -/
noncomputable def boundedRightShift :
    BoundedContinuousFunction ℕ ℂ →L[ℂ] BoundedContinuousFunction ℕ ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun n : ℕ ↦ match n with | 0 => (0 : ℂ) | k + 1 => f k)
          continuous_of_discreteTopology ‖f‖ fun n ↦ by
            cases n with
            | zero => simp
            | succ k => exact f.norm_coe_le_norm k
      map_add' := fun f g ↦ by ext n; cases n <;> simp
      map_smul' := fun c f ↦ by ext n; cases n <;> simp }
    1 fun f ↦ by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun n ↦ ?_
      cases n with
      | zero => simp
      | succ k => simpa using f.norm_coe_le_norm k

/-- Bounded unilateral left shift $L \in \mathcal{B}(\ell^{\infty}(\mathbb{N}, \mathbb{C}))$. -/
noncomputable def boundedLeftShift :
    BoundedContinuousFunction ℕ ℂ →L[ℂ] BoundedContinuousFunction ℕ ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun n : ℕ ↦ f (n + 1)) continuous_of_discreteTopology ‖f‖
          fun n ↦ f.norm_coe_le_norm (n + 1)
      map_add' := fun f g ↦ by ext n; rfl
      map_smul' := fun c f ↦ by ext n; rfl }
    1 fun f ↦ by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun n ↦ ?_
      simpa using f.norm_coe_le_norm (n + 1)

@[simp] theorem boundedRightShift_apply_zero (f : BoundedContinuousFunction ℕ ℂ) :
    boundedRightShift f 0 = 0 := rfl

@[simp] theorem boundedRightShift_apply_succ (f : BoundedContinuousFunction ℕ ℂ) (k : ℕ) :
    boundedRightShift f (k + 1) = f k := rfl

@[simp] theorem boundedLeftShift_apply (f : BoundedContinuousFunction ℕ ℂ) (n : ℕ) :
    boundedLeftShift f n = f (n + 1) := rfl

/-- `boundedLeftShift * boundedRightShift = 1` in
$\mathcal{B}(\ell^{\infty}(\mathbb{N}, \mathbb{C}))$. -/
theorem boundedLeftShift_mul_boundedRightShift :
    boundedLeftShift * boundedRightShift = 1 := by
  apply ContinuousLinearMap.ext; intro f; ext n; simp

/-- Bounded projection $P_0 = 1 - S L$ onto the $0$-th coordinate in
$\mathcal{B}(\ell^{\infty}(\mathbb{N}, \mathbb{C}))$. -/
noncomputable def boundedZeroProj :
    BoundedContinuousFunction ℕ ℂ →L[ℂ] BoundedContinuousFunction ℕ ℂ :=
  1 - boundedRightShift * boundedLeftShift

private lemma boundedLeftShift_mul_boundedZeroProj :
    boundedLeftShift * boundedZeroProj = 0 := by
  rw [boundedZeroProj, mul_sub, mul_one, ← mul_assoc,
    boundedLeftShift_mul_boundedRightShift, one_mul, sub_self]

private lemma boundedZeroProj_mul_boundedRightShift :
    boundedZeroProj * boundedRightShift = 0 := by
  rw [boundedZeroProj, sub_mul, one_mul, mul_assoc,
    boundedLeftShift_mul_boundedRightShift, mul_one, sub_self]

private lemma boundedZeroProj_mul_self :
    boundedZeroProj * boundedZeroProj = boundedZeroProj := by
  calc boundedZeroProj * boundedZeroProj
      = boundedZeroProj - boundedRightShift * (boundedLeftShift * boundedZeroProj) := by
        change (1 - boundedRightShift * boundedLeftShift) * boundedZeroProj = _
        noncomm_ring
    _ = boundedZeroProj := by rw [boundedLeftShift_mul_boundedZeroProj, mul_zero, sub_zero]

/-- Underlying $2 \times 2$ block operator matrix for `cor24CounterexampleE`. -/
noncomputable def cor24MatE :
    Matrix (Fin 2) (Fin 2) (BoundedContinuousFunction ℕ ℂ →L[ℂ] BoundedContinuousFunction ℕ ℂ) :=
  !![boundedRightShift, boundedZeroProj; 0, boundedLeftShift]

private noncomputable def cor24MatEUnit :
    (Matrix (Fin 2) (Fin 2)
      (BoundedContinuousFunction ℕ ℂ →L[ℂ] BoundedContinuousFunction ℕ ℂ))ˣ where
  val := cor24MatE
  inv := !![boundedLeftShift, 0; boundedZeroProj, boundedRightShift]
  val_inv := by
    rw [cor24MatE, mul_eta_fin2, one_eta_fin2]
    refine matrix_fin2_ext ?_ (by simp [boundedZeroProj_mul_boundedRightShift])
      (by simp [boundedLeftShift_mul_boundedZeroProj])
      (by simp [boundedLeftShift_mul_boundedRightShift])
    change boundedRightShift * boundedLeftShift + boundedZeroProj * boundedZeroProj = 1
    rw [boundedZeroProj_mul_self, boundedZeroProj, add_sub_cancel]
  inv_val := by
    rw [cor24MatE, mul_eta_fin2, one_eta_fin2]
    refine matrix_fin2_ext (by simp [boundedLeftShift_mul_boundedRightShift])
      (by simp [boundedLeftShift_mul_boundedZeroProj])
      (by simp [boundedZeroProj_mul_boundedRightShift]) ?_
    change boundedZeroProj * boundedZeroProj + boundedRightShift * boundedLeftShift = 1
    rw [boundedZeroProj_mul_self, boundedZeroProj, sub_add_cancel]

/-- Underlying $2 \times 2$ idempotent block operator matrix for `cor24CounterexampleF`. -/
noncomputable def cor24MatF :
    Matrix (Fin 2) (Fin 2) (BoundedContinuousFunction ℕ ℂ →L[ℂ] BoundedContinuousFunction ℕ ℂ) :=
  !![1, 0; 0, 0]

/-- Invertible bounded linear operator $E = \begin{pmatrix} S & 1 - S L \\ 0 & L \end{pmatrix}$
on the complex Banach space `BanachShiftSpace`. -/
noncomputable def cor24CounterexampleE : BanachShiftSpace →L[ℂ] BanachShiftSpace :=
  toProdCLM cor24MatE

/-- Idempotent bounded linear operator $F = \begin{pmatrix} I & 0 \\ 0 & 0 \end{pmatrix}$ on the
complex Banach space `BanachShiftSpace`. -/
noncomputable def cor24CounterexampleF : BanachShiftSpace →L[ℂ] BanachShiftSpace :=
  toProdCLM cor24MatF

private lemma isIdempotentElem_cor24MatF : IsIdempotentElem cor24MatF := by
  rw [IsIdempotentElem, cor24MatF, mul_eta_fin2]
  exact matrix_fin2_ext (by simp) (by simp) (by simp) (by simp)

theorem isIdempotentElem_cor24CounterexampleF : IsIdempotentElem cor24CounterexampleF := by
  change IsIdempotentElem (prodCLMRingEquiv cor24MatF)
  exact isIdempotentElem_cor24MatF.map prodCLMRingEquiv

theorem drazinSpectralIdempotent_cor24CounterexampleF :
    drazinSpectralIdempotent cor24CounterexampleF = toProdCLM !![0, 0; 0, 1] := by
  rw [isIdempotentElem_cor24CounterexampleF.drazinSpectralIdempotent_eq_one_sub]
  change 1 - prodCLMRingEquiv (𝕜 := ℂ) (X := BoundedContinuousFunction ℕ ℂ) cor24MatF =
    prodCLMRingEquiv (𝕜 := ℂ) (X := BoundedContinuousFunction ℕ ℂ) !![0, 0; 0, 1]
  rw [← map_one (prodCLMRingEquiv (𝕜 := ℂ) (X := BoundedContinuousFunction ℕ ℂ)), ← map_sub]
  congr 1
  rw [cor24MatF, one_eta_fin2]
  exact matrix_fin2_ext (by simp) (by simp) (by simp) (by simp)

/-- **Banach-space counterexample to Corollary 2.4 without `IsDrazinInvertible (E * F^π)`**:
on the complex Banach space `BanachShiftSpace`, the bounded operators `cor24CounterexampleE` and
`cor24CounterexampleF` satisfy every hypothesis printed in Corollary 2.4 (`E, F` Drazin invertible,
$F^{\pi} E F = 0$, $F$ group invertible, and $F^{\pi} E^{\pi} = 0$), yet the product Banach-space
operator `toProdCLM (antiTriangularRightId cor24CounterexampleE cor24CounterexampleF)` is not
group invertible. -/
theorem corollary_2_4_counterexample :
    CompleteSpace BanachShiftSpace ∧
      IsDrazinInvertible cor24CounterexampleE ∧ IsDrazinInvertible cor24CounterexampleF ∧
      drazinSpectralIdempotent cor24CounterexampleF *
        cor24CounterexampleE * cor24CounterexampleF = 0 ∧
      IsGroupInvertible cor24CounterexampleF ∧
      drazinSpectralIdempotent cor24CounterexampleF *
        drazinSpectralIdempotent cor24CounterexampleE = 0 ∧
      ¬ IsGroupInvertible
          (toProdCLM (antiTriangularRightId cor24CounterexampleE cor24CounterexampleF)) := by
  have hE_unit : IsUnit cor24CounterexampleE := by
    change IsUnit (prodCLMRingEquiv cor24MatE)
    exact (show IsUnit cor24MatE from ⟨cor24MatEUnit, rfl⟩).map prodCLMRingEquiv
  refine ⟨inferInstance, hE_unit.isDrazinInvertible,
    isIdempotentElem_cor24CounterexampleF.isDrazinInvertible, ?_,
    isIdempotentElem_cor24CounterexampleF.isGroupInvertible,
    by rw [hE_unit.drazinSpectralIdempotent_eq_zero, mul_zero], ?_⟩
  · rw [drazinSpectralIdempotent_cor24CounterexampleF]
    change prodCLMRingEquiv !![0, 0; 0, 1] * prodCLMRingEquiv cor24MatE *
      prodCLMRingEquiv cor24MatF = 0
    rw [← map_mul, ← map_mul, ← map_zero prodCLMRingEquiv]
    congr 1
    rw [cor24MatE, cor24MatF, mul_eta_fin2, mul_eta_fin2]
    exact matrix_fin2_ext (by simp) (by simp) (by simp) (by simp)
  · change ¬ IsGroupInvertible
      (prodCLMRingEquiv (𝕜 := ℂ) (X := BanachShiftSpace)
        (antiTriangularRightId cor24CounterexampleE cor24CounterexampleF))
    rw [isGroupInvertible_map_iff (prodCLMRingEquiv (𝕜 := ℂ) (X := BanachShiftSpace))]
    rintro ⟨X, hX⟩
    obtain ⟨_, hXE1, _, _, hX00F⟩ := antiTriangularRightId_groupInv_entries hX
    let Y := ofProdCLM (X 0 0); let Z := ofProdCLM (X 0 1)
    have hY_eq : prodCLMRingEquiv Y = X 0 0 := prodCLMRingEquiv.right_inv (X 0 0)
    have hZ_eq : prodCLMRingEquiv Z = X 0 1 := prodCLMRingEquiv.right_inv (X 0 1)
    have hYF : Y * cor24MatF = 0 := prodCLMRingEquiv.injective (by
      rw [map_mul, hY_eq, map_zero]; exact hX00F)
    have hYEZF : Y * cor24MatE + Z * cor24MatF = 1 := prodCLMRingEquiv.injective (by
      rw [map_add, map_mul, map_mul, hY_eq, hZ_eq, map_one]; exact hXE1)
    have hY : Y = !![Y 0 0, Y 0 1; Y 1 0, Y 1 1] := matrix_fin2_ext rfl rfl rfl rfl
    have hZ : Z = !![Z 0 0, Z 0 1; Z 1 0, Z 1 1] := matrix_fin2_ext rfl rfl rfl rfl
    have hY10 : Y 1 0 = 0 := by
      have h : (Y * cor24MatF) 1 0 = 0 := congr_fun (congr_fun hYF 1) 0
      rw [cor24MatF] at h; conv_lhs at h => rw [hY, mul_eta_fin2]
      simpa using h
    have hBD : Y 1 1 * boundedLeftShift = 1 := by
      have h : (Y * cor24MatE + Z * cor24MatF) 1 1 = 1 := congr_fun (congr_fun hYEZF 1) 1
      rw [cor24MatE, cor24MatF] at h
      conv_lhs at h => rw [hY, hZ, mul_eta_fin2, mul_eta_fin2]
      simpa [hY10] using h
    have hP0 : boundedZeroProj = 0 := by
      calc boundedZeroProj = Y 1 1 * (boundedLeftShift * boundedZeroProj) := by
            rw [← mul_assoc, hBD, one_mul]
        _ = 0 := by rw [boundedLeftShift_mul_boundedZeroProj, mul_zero]
    have happ := congrArg
      (fun T : BoundedContinuousFunction ℕ ℂ →L[ℂ] BoundedContinuousFunction ℕ ℂ ↦
        T (BoundedContinuousFunction.const ℕ (1 : ℂ)) 0) hP0
    simp [boundedZeroProj] at happ

end Corollary24Counterexample

/-! ### 3. Corollary 2.5 and $3 \times 3$ Nilpotent Counterexample Under $E F^2 = F E F$ -/

section Corollary25
variable {R : Type*} [Ring R]
/-- **Corollary 2.5 of `arXiv:2203.09086v1` under $E F = \lambda F E$** (lines 504–514). -/
theorem corollary_2_5_smul {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 R] {E F : R} {c : 𝕜}
    (hE : IsDrazinInvertible E) (hF : IsDrazinInvertible F)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F)) (hcomm : E * F = c • (F * E)) :
    IsGroupInvertible (antiTriangularLeftId E F) ↔
      IsGroupInvertible F ∧ drazinSpectralIdempotent F * drazinSpectralIdempotent E = 0 := by
  have hFEF_of_grp : IsGroupInvertible F → drazinSpectralIdempotent F * E * F = 0 := fun hFg ↦ by
    calc drazinSpectralIdempotent F * E * F
        = c • ((drazinSpectralIdempotent F * F) * E) := by
          rw [mul_assoc, hcomm, mul_smul_comm, ← mul_assoc]
      _ = 0 := by rw [drazinSpectralIdempotent_mul_eq_zero hFg, zero_mul, smul_zero]
  refine ⟨fun ⟨X, hX⟩ ↦ ?_,
    fun ⟨hFg, hFE_pi⟩ ↦ (theorem_2_3 hE hF hEF (hFEF_of_grp hFg)).mpr ⟨hFg, hFE_pi⟩⟩
  have hX_eta : X = !![X 0 0, X 0 1; X 1 0, X 1 1] := matrix_fin2_ext rfl rfl rfl rfl
  have hMX_eq : antiTriangularLeftId E F * X =
      !![E * X 0 0 + F * X 1 0, E * X 0 1 + F * X 1 1; X 0 0, X 0 1] := by
    conv_lhs => rw [antiTriangularLeftId_def, hX_eta, mul_eta_fin2]
    exact matrix_fin2_ext (by simp) (by simp) (by simp) (by simp)
  have hXM_eq : X * antiTriangularLeftId E F =
      !![X 0 0 * E + X 0 1, X 0 0 * F; X 1 0 * E + X 1 1, X 1 0 * F] := by
    conv_lhs => rw [hX_eta, antiTriangularLeftId_def, mul_eta_fin2]
    exact matrix_fin2_ext (by simp) (by simp) (by simp) (by simp)
  have h11 : X 0 1 = X 1 0 * F := by
    have h := congr_fun (congr_fun hX.commute 1) 1; rwa [hMX_eq, hXM_eq] at h
  have hMXM : antiTriangularLeftId E F * (X * antiTriangularLeftId E F) =
      antiTriangularLeftId E F := by
    rw [← Matrix.mul_assoc]; simpa only [pow_one] using hX.pow_mul_self
  have h10 : X 0 0 * E + X 0 1 = 1 := by
    have h := congr_fun (congr_fun hMXM 1) 0
    rw [hXM_eq, antiTriangularLeftId_def, mul_eta_fin2] at h; simpa using h
  have hX00F : X 0 0 * F = 0 := by
    have h := congr_fun (congr_fun hMXM 1) 1
    rw [hXM_eq, antiTriangularLeftId_def, mul_eta_fin2] at h; simpa using h
  have hF_sq : F = X 1 0 * F ^ 2 := by
    calc F = (X 0 0 * E + X 0 1) * F := by rw [h10, one_mul]
      _ = X 0 0 * (E * F) + X 0 1 * F := by noncomm_ring
      _ = c • ((X 0 0 * F) * E) + X 1 0 * F ^ 2 := by
          rw [hcomm, mul_smul_comm, h11, sq]; simp only [mul_assoc]
      _ = X 1 0 * F ^ 2 := by rw [hX00F, zero_mul, smul_zero, zero_add]
  exact (theorem_2_3 hE hF hEF (hFEF_of_grp (isGroupInvertible_of_eq_mul_sq hF hF_sq))).mp ⟨X, hX⟩
/-- **Corollary 2.5 explicit group-inverse representation under $E F = \lambda F E$**. -/
theorem corollary_2_5_smul_drazinInverse {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 R] {E F : R} {c : 𝕜}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hcomm : E * F = c • (F * E)) (hF : IsGroupInvertible F)
    (hFE_pi : drazinSpectralIdempotent F * drazinSpectralIdempotent E = 0) :
    drazinInverse (antiTriangularLeftId E F) = antiTriangularLeftIdGroupInv E F := by
  have hFEF : drazinSpectralIdempotent F * E * F = 0 := by
    calc drazinSpectralIdempotent F * E * F
        = c • ((drazinSpectralIdempotent F * F) * E) := by
          rw [mul_assoc, hcomm, mul_smul_comm, ← mul_assoc]
      _ = 0 := by rw [drazinSpectralIdempotent_mul_eq_zero hF, zero_mul, smul_zero]
  exact theorem_2_3_drazinInverse hE hEF hFEF hF hFE_pi
private lemma drazinSpectralIdempotent_mul_mul_eq_zero_of_sq {E F : R} (hF : IsGroupInvertible F)
    (hcomm : E * F ^ 2 = F * E * F) : drazinSpectralIdempotent F * E * F = 0 := by
  calc drazinSpectralIdempotent F * E * F
      = drazinSpectralIdempotent F * E * (F ^ 2 * drazinInverse F) := by
        rw [sq_mul_drazinInverse_eq_self hF]
    _ = drazinSpectralIdempotent F * (E * F ^ 2) * drazinInverse F := by simp only [mul_assoc]
    _ = (drazinSpectralIdempotent F * F) * E * F * drazinInverse F := by
        rw [hcomm]; simp only [mul_assoc]
    _ = 0 := by rw [drazinSpectralIdempotent_mul_eq_zero hF, zero_mul, zero_mul, zero_mul]
/-- **Corollary 2.5 of `arXiv:2203.09086v1` under $E F^2 = F E F$ and `IsGroupInvertible F`**. -/
theorem corollary_2_5_sq_of_isGroupInvertible {E F : R} (hE : IsDrazinInvertible E)
    (hF : IsGroupInvertible F) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hcomm : E * F ^ 2 = F * E * F) :
    IsGroupInvertible (antiTriangularLeftId E F) ↔
      drazinSpectralIdempotent F * drazinSpectralIdempotent E = 0 := by
  rw [theorem_2_3 hE hF.isDrazinInvertible hEF
    (drazinSpectralIdempotent_mul_mul_eq_zero_of_sq hF hcomm)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hF, h⟩⟩
/-- **Corollary 2.5 explicit group-inverse representation under $E F^2 = F E F$**. -/
theorem corollary_2_5_sq_drazinInverse_of_isGroupInvertible {E F : R} (hE : IsDrazinInvertible E)
    (hF : IsGroupInvertible F) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hcomm : E * F ^ 2 = F * E * F)
    (hFE_pi : drazinSpectralIdempotent F * drazinSpectralIdempotent E = 0) :
    drazinInverse (antiTriangularLeftId E F) = antiTriangularLeftIdGroupInv E F :=
  theorem_2_3_drazinInverse hE hEF (drazinSpectralIdempotent_mul_mul_eq_zero_of_sq hF hcomm) hF
    hFE_pi
end Corollary25

/-! ### 4. $3 \times 3$ Complex Matrix Counterexample to Corollary 2.5 Under $E F^2 = F E F$ -/

section Corollary25Counterexample
/-- Nilpotent $3 \times 3$ lower-shift matrix $E \in M_3(\mathbb{C})$ of index $3$. -/
def cor25CounterexampleE : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 1, 0, 0; 0, 1, 0]
/-- Nilpotent $3 \times 3$ corner matrix $F \in M_3(\mathbb{C})$ of index $2$. -/
def cor25CounterexampleF : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 0, 0; 0, 0, 0]
theorem cor25CounterexampleE_pow_three : cor25CounterexampleE ^ 3 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cor25CounterexampleE, pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_three]
theorem cor25CounterexampleF_sq : cor25CounterexampleF ^ 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cor25CounterexampleF, sq, Matrix.mul_apply, Fin.sum_univ_three]
theorem cor25CounterexampleF_ne_zero : cor25CounterexampleF ≠ 0 := by
  intro h; have h02 := congr_fun (congr_fun h 0) 2; simp [cor25CounterexampleF] at h02
/-- **Counterexample to $(1) \Rightarrow (2)$ in Corollary 2.5 under $E F^2 = F E F$**. -/
theorem corollary_2_5_sq_counterexample :
    IsDrazinInvertible cor25CounterexampleE ∧ IsDrazinInvertible cor25CounterexampleF ∧
      IsDrazinInvertible (cor25CounterexampleE * drazinSpectralIdempotent cor25CounterexampleF) ∧
      cor25CounterexampleE * cor25CounterexampleF ^ 2 =
        cor25CounterexampleF * cor25CounterexampleE * cor25CounterexampleF ∧
      IsGroupInvertible (antiTriangularLeftId cor25CounterexampleE cor25CounterexampleF) ∧
      ¬ IsGroupInvertible cor25CounterexampleF ∧
      drazinSpectralIdempotent cor25CounterexampleF *
        drazinSpectralIdempotent cor25CounterexampleE ≠ 0 := by
  have hE_nil : IsNilpotent cor25CounterexampleE := ⟨3, cor25CounterexampleE_pow_three⟩
  have hF_nil : IsNilpotent cor25CounterexampleF := ⟨2, cor25CounterexampleF_sq⟩
  have hE_pi : drazinSpectralIdempotent cor25CounterexampleE = 1 :=
    hE_nil.drazinSpectralIdempotent_eq_one
  have hF_pi : drazinSpectralIdempotent cor25CounterexampleF = 1 :=
    hF_nil.drazinSpectralIdempotent_eq_one
  refine ⟨hE_nil.isDrazinInvertible, hF_nil.isDrazinInvertible,
    by rw [hF_pi, mul_one]; exact hE_nil.isDrazinInvertible, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [cor25CounterexampleE, cor25CounterexampleF, sq, Matrix.mul_apply, Fin.sum_univ_three]
  · let M := antiTriangularLeftId cor25CounterexampleE cor25CounterexampleF
    have hM5 : M ^ 5 = M := by
      ext a b i j; fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
        simp [M, antiTriangularLeftId_def, cor25CounterexampleE, cor25CounterexampleF,
          pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
    refine ⟨M ^ 3, (Commute.refl M).pow_right 3, ?_, ?_⟩
    · rw [← pow_succ M 3, ← pow_add M 4 3, show (4 + 3 : ℕ) = 5 + 2 from rfl,
        pow_add M 5 2, hM5, ← pow_succ' M 2]
    · rw [pow_one, ← pow_succ' M 3, ← pow_succ M 4, hM5]
  · intro hF_grp
    have h0 := mul_drazinSpectralIdempotent_eq_zero hF_grp
    rw [hF_pi, mul_one] at h0; exact cor25CounterexampleF_ne_zero h0
  · rw [hF_pi, hE_pi, mul_one]; exact one_ne_zero

/-- **Banach-space operator counterexample to $(1) \Rightarrow (2)$ in Corollary 2.5 under
$E F^2 = F E F$**: transporting `cor25CounterexampleE` and `cor25CounterexampleF` to bounded linear
operators on the complex Banach space `Fin 3 → ℂ` via `matrixToCLM`. -/
theorem corollary_2_5_sq_banach_counterexample :
    let E : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) := matrixToCLM cor25CounterexampleE
    let F : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) := matrixToCLM cor25CounterexampleF
    CompleteSpace (Fin 3 → ℂ) ∧
      IsDrazinInvertible E ∧ IsDrazinInvertible F ∧
      IsDrazinInvertible (E * drazinSpectralIdempotent F) ∧
      E * F ^ 2 = F * E * F ∧
      IsGroupInvertible (toProdCLM (antiTriangularLeftId E F)) ∧
      ¬ IsGroupInvertible F ∧
      drazinSpectralIdempotent F * drazinSpectralIdempotent E ≠ 0 := by
  dsimp only
  obtain ⟨hE, hF, hEF, hsq, hM, hF_ng, hFE_ne⟩ := corollary_2_5_sq_counterexample
  let e := matrixToCLMRingEquiv (𝕜 := ℂ) 3
  change CompleteSpace (Fin 3 → ℂ) ∧
    IsDrazinInvertible (e cor25CounterexampleE) ∧ IsDrazinInvertible (e cor25CounterexampleF) ∧
    IsDrazinInvertible (e cor25CounterexampleE *
      drazinSpectralIdempotent (e cor25CounterexampleF)) ∧
    e cor25CounterexampleE * (e cor25CounterexampleF) ^ 2 =
      e cor25CounterexampleF * e cor25CounterexampleE * e cor25CounterexampleF ∧
    IsGroupInvertible (prodCLMRingEquiv
      (antiTriangularLeftId (e cor25CounterexampleE) (e cor25CounterexampleF))) ∧
    ¬ IsGroupInvertible (e cor25CounterexampleF) ∧
    drazinSpectralIdempotent (e cor25CounterexampleF) *
      drazinSpectralIdempotent (e cor25CounterexampleE) ≠ 0
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_,
    fun h ↦ hF_ng ((isGroupInvertible_map_iff e).mp h), ?_⟩
  · rcases hE with ⟨x, k, hx⟩
    exact ⟨e x, k, (isDrazinInverseOf_map_iff_of_injective e.injective).mpr hx⟩
  · rcases hF with ⟨x, k, hx⟩
    exact ⟨e x, k, (isDrazinInverseOf_map_iff_of_injective e.injective).mpr hx⟩
  · rw [← e.map_drazinSpectralIdempotent, ← map_mul]
    rcases hEF with ⟨x, k, hx⟩
    exact ⟨e x, k, (isDrazinInverseOf_map_iff_of_injective e.injective).mpr hx⟩
  · rw [← map_pow, ← map_mul, ← map_mul, ← map_mul, hsq]
  · rw [isGroupInvertible_map_iff (prodCLMRingEquiv (𝕜 := ℂ) (X := Fin 3 → ℂ))]
    let e2 : Matrix (Fin 2) (Fin 2) (Matrix (Fin 3) (Fin 3) ℂ) ≃+*
        Matrix (Fin 2) (Fin 2) ((Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) :=
      { toFun := fun M ↦ M.map e
        invFun := fun M ↦ M.map e.symm
        left_inv := fun M ↦ by ext i j; simp
        right_inv := fun M ↦ by ext i j; simp
        map_mul' := fun M N ↦ by
          ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
        map_add' := fun M N ↦ by ext i j; simp }
    have hmap : antiTriangularLeftId (e cor25CounterexampleE) (e cor25CounterexampleF) =
        e2 (antiTriangularLeftId cor25CounterexampleE cor25CounterexampleF) := by
      refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
        simp only [e2, RingEquiv.coe_mk, Equiv.coe_fn_mk, Matrix.map_apply,
          antiTriangularLeftId_def, of_apply, cons_val', cons_val_zero, cons_val_one,
          cons_val_fin_one, map_one, map_zero]
    rw [hmap, isGroupInvertible_map_iff e2]
    exact hM
  · rw [← e.map_drazinSpectralIdempotent, ← e.map_drazinSpectralIdempotent, ← map_mul]
    intro h0; exact hFE_ne (e.injective (by rwa [map_zero]))
end Corollary25Counterexample

/-! ### 5. Banach-Space Bounded Linear Operator Specializations -/

section BanachOperatorSpecializations
variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
/-- **Theorem 2.1 for bounded linear operators on $X \times X$**. -/
theorem theorem_2_1_banach {E F : X →L[𝕜] X}
    (hE : IsDrazinInvertible E) (hF : IsDrazinInvertible F)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : F * E * drazinSpectralIdempotent F = 0) :
    IsGroupInvertible (toProdCLM (antiTriangularRightId E F)) ↔
      IsGroupInvertible F ∧ drazinSpectralIdempotent E * drazinSpectralIdempotent F = 0 :=
  (isGroupInvertible_map_iff prodCLMRingEquiv).trans (theorem_2_1 hE hF hEF hFEF)
/-- **Theorem 2.1 explicit group-inverse operator formula on $X \times X$**. -/
theorem theorem_2_1_banach_drazinInverse {E F : X →L[𝕜] X}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : F * E * drazinSpectralIdempotent F = 0) (hF : IsGroupInvertible F)
    (hEF_pi : drazinSpectralIdempotent E * drazinSpectralIdempotent F = 0) :
    drazinInverse (toProdCLM (antiTriangularRightId E F)) =
      toProdCLM (antiTriangularRightIdGroupInv E F) := by
  change drazinInverse (prodCLMRingEquiv (antiTriangularRightId E F)) =
    prodCLMRingEquiv (antiTriangularRightIdGroupInv E F)
  rw [← prodCLMRingEquiv.map_drazinInverse (antiTriangularRightId E F),
    theorem_2_1_drazinInverse hE hEF hFEF hF hEF_pi]
/-- **Corollary 2.2 for bounded linear operators on $X \times X$**. -/
theorem corollary_2_2_banach {E F : X →L[𝕜] X}
    (hE : IsDrazinInvertible E) (hF : IsDrazinInvertible F)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : F * E * drazinSpectralIdempotent F = 0) :
    IsGroupInvertible (toProdCLM (antiTriangularLeftId E F)) ↔
      IsGroupInvertible F ∧ drazinSpectralIdempotent E * drazinSpectralIdempotent F = 0 :=
  (isGroupInvertible_map_iff prodCLMRingEquiv).trans (corollary_2_2 hE hF hEF hFEF)
/-- **Corollary 2.2 explicit group-inverse operator formula on $X \times X$**. -/
theorem corollary_2_2_banach_drazinInverse {E F : X →L[𝕜] X}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : F * E * drazinSpectralIdempotent F = 0) (hF : IsGroupInvertible F)
    (hEF_pi : drazinSpectralIdempotent E * drazinSpectralIdempotent F = 0) :
    drazinInverse (toProdCLM (antiTriangularLeftId E F)) =
      toProdCLM (antiTriangularLeftIdGroupInvRight E F) := by
  change drazinInverse (prodCLMRingEquiv (antiTriangularLeftId E F)) =
    prodCLMRingEquiv (antiTriangularLeftIdGroupInvRight E F)
  rw [← prodCLMRingEquiv.map_drazinInverse (antiTriangularLeftId E F),
    corollary_2_2_drazinInverse hE hEF hFEF hF hEF_pi]
/-- **Theorem 2.3 for bounded linear operators on $X \times X$**. -/
theorem theorem_2_3_banach {E F : X →L[𝕜] X}
    (hE : IsDrazinInvertible E) (hF : IsDrazinInvertible F)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : drazinSpectralIdempotent F * E * F = 0) :
    IsGroupInvertible (toProdCLM (antiTriangularLeftId E F)) ↔
      IsGroupInvertible F ∧ drazinSpectralIdempotent F * drazinSpectralIdempotent E = 0 :=
  (isGroupInvertible_map_iff prodCLMRingEquiv).trans (theorem_2_3 hE hF hEF hFEF)
/-- **Theorem 2.3 explicit group-inverse operator formula on $X \times X$**. -/
theorem theorem_2_3_banach_drazinInverse {E F : X →L[𝕜] X}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : drazinSpectralIdempotent F * E * F = 0) (hF : IsGroupInvertible F)
    (hFE_pi : drazinSpectralIdempotent F * drazinSpectralIdempotent E = 0) :
    drazinInverse (toProdCLM (antiTriangularLeftId E F)) =
      toProdCLM (antiTriangularLeftIdGroupInv E F) := by
  change drazinInverse (prodCLMRingEquiv (antiTriangularLeftId E F)) =
    prodCLMRingEquiv (antiTriangularLeftIdGroupInv E F)
  rw [← prodCLMRingEquiv.map_drazinInverse (antiTriangularLeftId E F),
    theorem_2_3_drazinInverse hE hEF hFEF hF hFE_pi]
/-- **Corollary 2.4 for bounded linear operators on $X \times X$**. -/
theorem corollary_2_4_banach {E F : X →L[𝕜] X}
    (hE : IsDrazinInvertible E) (hF : IsDrazinInvertible F)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : drazinSpectralIdempotent F * E * F = 0) :
    IsGroupInvertible (toProdCLM (antiTriangularRightId E F)) ↔
      IsGroupInvertible F ∧ drazinSpectralIdempotent F * drazinSpectralIdempotent E = 0 :=
  (isGroupInvertible_map_iff prodCLMRingEquiv).trans (corollary_2_4 hE hF hEF hFEF)
/-- **Corollary 2.4 explicit group-inverse operator formula on $X \times X$**. -/
theorem corollary_2_4_banach_drazinInverse {E F : X →L[𝕜] X}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : drazinSpectralIdempotent F * E * F = 0) (hF : IsGroupInvertible F)
    (hFE_pi : drazinSpectralIdempotent F * drazinSpectralIdempotent E = 0) :
    drazinInverse (toProdCLM (antiTriangularRightId E F)) =
      toProdCLM (antiTriangularRightIdGroupInvLeft E F) := by
  change drazinInverse (prodCLMRingEquiv (antiTriangularRightId E F)) =
    prodCLMRingEquiv (antiTriangularRightIdGroupInvLeft E F)
  rw [← prodCLMRingEquiv.map_drazinInverse (antiTriangularRightId E F),
    corollary_2_4_drazinInverse hE hEF hFEF hF hFE_pi]
/-- **Corollary 2.5 for bounded linear operators on $X \times X$ under $E F = c \cdot (F E)$**. -/
theorem corollary_2_5_smul_banach {E F : X →L[𝕜] X} {c : 𝕜}
    (hE : IsDrazinInvertible E) (hF : IsDrazinInvertible F)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hcomm : E * F = c • (F * E)) :
    IsGroupInvertible (toProdCLM (antiTriangularLeftId E F)) ↔
      IsGroupInvertible F ∧ drazinSpectralIdempotent F * drazinSpectralIdempotent E = 0 :=
  (isGroupInvertible_map_iff prodCLMRingEquiv).trans (corollary_2_5_smul hE hF hEF hcomm)
/-- **Corollary 2.5 explicit group-inverse operator formula on $X \times X$ under
$E F = c \cdot (F E)$**. -/
theorem corollary_2_5_smul_banach_drazinInverse {E F : X →L[𝕜] X} {c : 𝕜}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hcomm : E * F = c • (F * E)) (hF : IsGroupInvertible F)
    (hFE_pi : drazinSpectralIdempotent F * drazinSpectralIdempotent E = 0) :
    drazinInverse (toProdCLM (antiTriangularLeftId E F)) =
      toProdCLM (antiTriangularLeftIdGroupInv E F) := by
  change drazinInverse (prodCLMRingEquiv (antiTriangularLeftId E F)) =
    prodCLMRingEquiv (antiTriangularLeftIdGroupInv E F)
  rw [← prodCLMRingEquiv.map_drazinInverse (antiTriangularLeftId E F),
    corollary_2_5_smul_drazinInverse hE hEF hcomm hF hFE_pi]
/-- **Corollary 2.5 for bounded linear operators on $X \times X$ under $E F^2 = F E F$**. -/
theorem corollary_2_5_sq_banach {E F : X →L[𝕜] X}
    (hE : IsDrazinInvertible E) (hF : IsGroupInvertible F)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hcomm : E * F ^ 2 = F * E * F) :
    IsGroupInvertible (toProdCLM (antiTriangularLeftId E F)) ↔
      drazinSpectralIdempotent F * drazinSpectralIdempotent E = 0 :=
  (isGroupInvertible_map_iff prodCLMRingEquiv).trans
    (corollary_2_5_sq_of_isGroupInvertible hE hF hEF hcomm)
/-- **Corollary 2.5 explicit group-inverse operator formula on $X \times X$ under
$E F^2 = F E F$**. -/
theorem corollary_2_5_sq_banach_drazinInverse {E F : X →L[𝕜] X}
    (hE : IsDrazinInvertible E) (hF : IsGroupInvertible F)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hcomm : E * F ^ 2 = F * E * F)
    (hFE_pi : drazinSpectralIdempotent F * drazinSpectralIdempotent E = 0) :
    drazinInverse (toProdCLM (antiTriangularLeftId E F)) =
      toProdCLM (antiTriangularLeftIdGroupInv E F) := by
  change drazinInverse (prodCLMRingEquiv (antiTriangularLeftId E F)) =
    prodCLMRingEquiv (antiTriangularLeftIdGroupInv E F)
  rw [← prodCLMRingEquiv.map_drazinInverse (antiTriangularLeftId E F),
    corollary_2_5_sq_drazinInverse_of_isGroupInvertible hE hF hEF hcomm hFE_pi]
end BanachOperatorSpecializations

end Papers.arxiv_2203_09086
