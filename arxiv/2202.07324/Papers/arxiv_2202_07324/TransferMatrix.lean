module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard V Craster, Bryn Davies, "Asymptotic
   characterisation of localised defect modes: Su-Schrieffer-Heeger and related models",
   arXiv:2202.07324v2, https://arxiv.org/abs/2202.07324. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07324.HelmholtzODE

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Helmholtz Transfer Matrices, Wronskian, and Symmetry Relations

Construction of the `2 × 2` real Helmholtz transfer matrix `helmholtzTransferMatrix c ω a b`,
constancy of the Wronskian, unimodularity (`det T = 1`, Lemma 2), state propagation, cocycle and
translation laws, and reflection symmetry conjugation `S T S = T⁻¹`.

## Main declarations

* `Papers.arxiv_2202_07324.helmholtzTransferMatrix`,
  `Papers.arxiv_2202_07324.helmholtzTransferMatrix_self`,
  `Papers.arxiv_2202_07324.wronskian_eq_of_isRealHelmholtzSolOn`,
  `Papers.arxiv_2202_07324.det_helmholtzTransferMatrix`.
* `Papers.arxiv_2202_07324.helmholtzTransferMatrix_mulVec`,
  `Papers.arxiv_2202_07324.helmholtzTransferMatrix_mulVec_of_ge`,
  `Papers.arxiv_2202_07324.IsRealHelmholtzSol.helmholtzTransferMatrix_mulVec`,
  `Papers.arxiv_2202_07324.helmholtzTransferMatrix_map_ofReal_mulVec`,
  `Papers.arxiv_2202_07324.IsHelmholtzSol.helmholtzTransferMatrix_map_ofReal_mulVec`.
* `Papers.arxiv_2202_07324.helmholtzTransferMatrix_cocycle`,
  `Papers.arxiv_2202_07324.helmholtzTransferMatrix_inv`,
  `Papers.arxiv_2202_07324.helmholtzTransferMatrix_congr_ae`,
  `Papers.arxiv_2202_07324.helmholtzTransferMatrix_shift`.
* `Papers.arxiv_2202_07324.helmholtzSymmetryMat`,
  `Papers.arxiv_2202_07324.helmholtzTransferMatrix_symm_rel`.

## Source correspondence

Formalization of `SSH_HFH-arXiv.tex` (`arXiv:2202.07324v2`),
Section 2.2 (equations `\eqref{eq:transfer_left}`, `\eqref{eq:transfer_right}`, and Lemma 2,
lines 139–156).

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2202_07324

section TransferMatrix

private noncomputable def helmholtzFundSol1 (c : ℝ → ℝ) (ω a : ℝ) :
    {p : (ℝ → ℝ) × (ℝ → ℝ) // IsInvSqLocIntegrable c →
      IsRealHelmholtzSol c ω p.1 p.2 ∧ p.1 a = 1 ∧ p.2 a = 0} :=
  by classical
  exact if hc : IsInvSqLocIntegrable c then
    let h := exists_isRealHelmholtzSol_ivp hc ω a 1 0
    ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h)),
      fun _ ↦ Classical.choose_spec (Classical.choose_spec h)⟩
  else ⟨(fun _ ↦ 1, fun _ ↦ 0), fun h ↦ absurd h hc⟩

private noncomputable def helmholtzFundSol2 (c : ℝ → ℝ) (ω a : ℝ) :
    {p : (ℝ → ℝ) × (ℝ → ℝ) // IsInvSqLocIntegrable c →
      IsRealHelmholtzSol c ω p.1 p.2 ∧ p.1 a = 0 ∧ p.2 a = 1} :=
  by classical
  exact if hc : IsInvSqLocIntegrable c then
    let h := exists_isRealHelmholtzSol_ivp hc ω a 0 1
    ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h)),
      fun _ ↦ Classical.choose_spec (Classical.choose_spec h)⟩
  else ⟨(fun _ ↦ 0, fun _ ↦ 1), fun h ↦ absurd h hc⟩

/-- The `2 × 2` real Helmholtz transfer matrix `M(ω; a → b)` mapping `(u a, u' a)ᵀ` to
`(u b, u' b)ᵀ` for any Carathéodory solution on `[min a b, max a b]`. -/
noncomputable def helmholtzTransferMatrix (c : ℝ → ℝ) (ω a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let s1 := (helmholtzFundSol1 c ω a).1
  let s2 := (helmholtzFundSol2 c ω a).1
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => s1.1 b
    | 0, 1 => s2.1 b
    | 1, 0 => s1.2 b
    | 1, 1 => s2.2 b

/-- At coinciding endpoints `a = b`, the transfer matrix is the identity. -/
@[simp] theorem helmholtzTransferMatrix_self (c : ℝ → ℝ) (ω a : ℝ) :
    helmholtzTransferMatrix c ω a a = 1 := by
  by_cases hc : IsInvSqLocIntegrable c
  · have h1 := ((helmholtzFundSol1 c ω a).2 hc).2
    have h2 := ((helmholtzFundSol2 c ω a).2 hc).2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [helmholtzTransferMatrix, h1.1, h1.2, h2.1, h2.2]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [helmholtzTransferMatrix, helmholtzFundSol1, helmholtzFundSol2,
        dite_eq_right_of_eq_false (eq_false hc)]

/-- Constancy of the Wronskian `u₁ v₂ - v₁ u₂` of two real Carathéodory Helmholtz solutions. -/
theorem wronskian_eq_of_isRealHelmholtzSolOn {c : ℝ → ℝ} {ω a b : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hc : IsInvSqLocIntegrable c) (hab : a ≤ b) (h₁ : IsRealHelmholtzSolOn c ω a b u₁ v₁)
    (h₂ : IsRealHelmholtzSolOn c ω a b u₂ v₂) {t : ℝ} (ht : t ∈ Icc a b) :
    u₁ t * v₂ t - v₁ t * u₂ t = u₁ a * v₂ a - v₁ a * u₂ a := by
  obtain ⟨hu₁, hv₁, hd₁⟩ := h₁.absolutelyContinuous_and_ae_hasDerivAt hc hab
  obtain ⟨hu₂, hv₂, hd₂⟩ := h₂.absolutelyContinuous_and_ae_hasDerivAt hc hab
  obtain ⟨C, hC⟩ := ((hu₁.mul hv₂).sub (hv₁.mul hu₂)).const_of_ae_hasDerivAt_zero (by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hd₁,
      (ae_restrict_iff' measurableSet_Icc).mp hd₂] with s hs₁ hs₂ hs
    rw [uIcc_of_le hab] at hs
    exact (((hs₁ hs).1.mul (hs₂ hs).2).sub ((hs₁ hs).2.mul (hs₂ hs).1)).congr_deriv (by ring))
  exact (hC t (uIcc_of_le hab ▸ ht)).trans (hC a left_mem_uIcc).symm

/-- **Unimodularity (Lemma 2).** Every Helmholtz transfer matrix has determinant `1`. -/
theorem det_helmholtzTransferMatrix {c : ℝ → ℝ} (hc : IsInvSqLocIntegrable c) (ω a b : ℝ) :
    (helmholtzTransferMatrix c ω a b).det = 1 := by
  let s1 := helmholtzFundSol1 c ω a
  let s2 := helmholtzFundSol2 c ω a
  have h1 : IsRealHelmholtzSolOn c ω (min a b) (max a b) s1.1.1 s1.1.2 :=
    (s1.2 hc).1 (min a b) (max a b) min_le_max
  have h2 : IsRealHelmholtzSolOn c ω (min a b) (max a b) s2.1.1 s2.1.2 :=
    (s2.2 hc).1 (min a b) (max a b) min_le_max
  have hw_b := wronskian_eq_of_isRealHelmholtzSolOn hc min_le_max h1 h2
    ⟨min_le_right a b, le_max_right a b⟩
  have hw_a := wronskian_eq_of_isRealHelmholtzSolOn hc min_le_max h1 h2
    ⟨min_le_left a b, le_max_left a b⟩
  rw [helmholtzTransferMatrix, Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  have ha0 : s1.1.1 a * s2.1.2 a - s1.1.2 a * s2.1.1 a = 1 := by
    rw [(s1.2 hc).2.1, (s1.2 hc).2.2, (s2.2 hc).2.1, (s2.2 hc).2.2]; ring
  linarith

/-- State propagation on `[a, b]` (`a ≤ b`) for a real Carathéodory Helmholtz solution. -/
theorem helmholtzTransferMatrix_mulVec {c : ℝ → ℝ} {ω a b : ℝ} {u v : ℝ → ℝ}
    (hab : a ≤ b) (hc : IsInvSqLocIntegrable c) (hsol : IsRealHelmholtzSolOn c ω a b u v) :
    (fun i : Fin 2 ↦ if i = 0 then u b else v b) =
      helmholtzTransferMatrix c ω a b *ᵥ (fun i : Fin 2 ↦ if i = 0 then u a else v a) := by
  let s1 := helmholtzFundSol1 c ω a
  let s2 := helmholtzFundSol2 c ω a
  have hlin := ((s1.2 hc).1 a b hab).smul (u a) |>.add hc (((s2.2 hc).1 a b hab).smul (v a))
  have hEq := eqOn_of_isRealHelmholtzSolOn_eq_at hc hsol hlin (left_mem_Icc.mpr hab)
    (by simp [(s1.2 hc).2.1, (s2.2 hc).2.1]) (by simp [(s1.2 hc).2.2, (s2.2 hc).2.2])
  have hub := hEq.1 (right_mem_Icc.mpr hab)
  have hvb := hEq.2 (right_mem_Icc.mpr hab)
  ext i; fin_cases i
  · simp [helmholtzTransferMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hub]; ring
  · simp [helmholtzTransferMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hvb]; ring

/-- Global state propagation for a real Carathéodory Helmholtz solution between arbitrary `a, b`. -/
theorem IsRealHelmholtzSol.helmholtzTransferMatrix_mulVec {c : ℝ → ℝ} {ω : ℝ} {u v : ℝ → ℝ}
    (hc : IsInvSqLocIntegrable c) (hsol : IsRealHelmholtzSol c ω u v) (a b : ℝ) :
    (fun i : Fin 2 ↦ if i = 0 then u b else v b) =
      helmholtzTransferMatrix c ω a b *ᵥ (fun i : Fin 2 ↦ if i = 0 then u a else v a) := by
  let s1 := helmholtzFundSol1 c ω a
  let s2 := helmholtzFundSol2 c ω a
  have hlin := ((s1.2 hc).1 (min a b) (max a b) min_le_max).smul (u a) |>.add hc
    (((s2.2 hc).1 (min a b) (max a b) min_le_max).smul (v a))
  have hEq := eqOn_of_isRealHelmholtzSolOn_eq_at hc (hsol (min a b) (max a b) min_le_max) hlin
    ⟨min_le_left a b, le_max_left a b⟩
    (by simp [(s1.2 hc).2.1, (s2.2 hc).2.1]) (by simp [(s1.2 hc).2.2, (s2.2 hc).2.2])
  have hub := hEq.1 ⟨min_le_right a b, le_max_right a b⟩
  have hvb := hEq.2 ⟨min_le_right a b, le_max_right a b⟩
  ext i; fin_cases i
  · simp [helmholtzTransferMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hub]; ring
  · simp [helmholtzTransferMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hvb]; ring

/-- Backward state propagation (`b ≤ a`) for a real Carathéodory Helmholtz solution on `[b, a]`. -/
theorem helmholtzTransferMatrix_mulVec_of_ge {c : ℝ → ℝ} {ω a b : ℝ} {u v : ℝ → ℝ}
    (hba : b ≤ a) (hc : IsInvSqLocIntegrable c) (hsol : IsRealHelmholtzSolOn c ω b a u v) :
    (fun i : Fin 2 ↦ if i = 0 then u b else v b) =
      helmholtzTransferMatrix c ω a b *ᵥ (fun i : Fin 2 ↦ if i = 0 then u a else v a) := by
  let s1 := helmholtzFundSol1 c ω a
  let s2 := helmholtzFundSol2 c ω a
  have hlin := ((s1.2 hc).1 b a hba).smul (u a) |>.add hc (((s2.2 hc).1 b a hba).smul (v a))
  have hEq := eqOn_of_isRealHelmholtzSolOn_eq_at hc hsol hlin (right_mem_Icc.mpr hba)
    (by simp [(s1.2 hc).2.1, (s2.2 hc).2.1]) (by simp [(s1.2 hc).2.2, (s2.2 hc).2.2])
  have hub := hEq.1 (left_mem_Icc.mpr hba)
  have hvb := hEq.2 (left_mem_Icc.mpr hba)
  ext i; fin_cases i
  · simp [helmholtzTransferMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hub]; ring
  · simp [helmholtzTransferMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hvb]; ring

private lemma complex_mulVec_of_re_im {M : Matrix (Fin 2) (Fin 2) ℝ} {u v : ℝ → ℂ} {a b : ℝ}
    (hre : (fun i : Fin 2 ↦ if i = 0 then (u b).re else (v b).re) =
      M *ᵥ (fun i : Fin 2 ↦ if i = 0 then (u a).re else (v a).re))
    (him : (fun i : Fin 2 ↦ if i = 0 then (u b).im else (v b).im) =
      M *ᵥ (fun i : Fin 2 ↦ if i = 0 then (u a).im else (v a).im)) :
    (fun i : Fin 2 ↦ if i = 0 then u b else v b) =
      M.map Complex.ofReal *ᵥ (fun i : Fin 2 ↦ if i = 0 then u a else v a) := by
  ext i; have hre_i := congrFun hre i; have him_i := congrFun him i
  fin_cases i <;> apply Complex.ext <;>
    first | simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hre_i
          | simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using him_i

/-- State propagation on `[a, b]` (`a ≤ b`) for a complex solution when `ω.im = 0`. -/
theorem helmholtzTransferMatrix_map_ofReal_mulVec {c : ℝ → ℝ} {ω : ℂ} {a b : ℝ} {u v : ℝ → ℂ}
    (hab : a ≤ b) (hc : IsInvSqLocIntegrable c) (hω : ω.im = 0)
    (hsol : IsHelmholtzSolOn c ω a b u v) :
    (fun i : Fin 2 ↦ if i = 0 then u b else v b) =
      (helmholtzTransferMatrix c ω.re a b).map Complex.ofReal *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then u a else v a) :=
  complex_mulVec_of_re_im (helmholtzTransferMatrix_mulVec hab hc (hsol.re hc hω))
    (helmholtzTransferMatrix_mulVec hab hc (hsol.im hc hω))

/-- Global state propagation for a complex solution with `ω.im = 0`. -/
theorem IsHelmholtzSol.helmholtzTransferMatrix_map_ofReal_mulVec {c : ℝ → ℝ} {ω : ℂ}
    {u v : ℝ → ℂ} (hc : IsInvSqLocIntegrable c) (hω : ω.im = 0) (hsol : IsHelmholtzSol c ω u v)
    (a b : ℝ) : (fun i : Fin 2 ↦ if i = 0 then u b else v b) =
      (helmholtzTransferMatrix c ω.re a b).map Complex.ofReal *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then u a else v a) :=
  complex_mulVec_of_re_im
    (IsRealHelmholtzSol.helmholtzTransferMatrix_mulVec hc (hsol.re hc hω) a b)
    (IsRealHelmholtzSol.helmholtzTransferMatrix_mulVec hc (hsol.im hc hω) a b)

/-- **Transfer matrix cocycle law.** `M(ω; a → d) = M(ω; b → d) * M(ω; a → b)`. -/
theorem helmholtzTransferMatrix_cocycle {c : ℝ → ℝ} (hc : IsInvSqLocIntegrable c) (ω a b d : ℝ) :
    helmholtzTransferMatrix c ω a d =
      helmholtzTransferMatrix c ω b d * helmholtzTransferMatrix c ω a b := by
  obtain ⟨u₁, v₁, h1, hu1, hv1⟩ := exists_isRealHelmholtzSol_ivp hc ω a 1 0
  obtain ⟨u₂, v₂, h2, hu2, hv2⟩ := exists_isRealHelmholtzSol_ivp hc ω a 0 1
  have hcol : ∀ {u v : ℝ → ℝ}, IsRealHelmholtzSol c ω u v → ∀ α β : ℝ, u a = α → v a = β →
      helmholtzTransferMatrix c ω a d *ᵥ (fun i : Fin 2 ↦ if i = 0 then α else β) =
      (helmholtzTransferMatrix c ω b d * helmholtzTransferMatrix c ω a b) *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then α else β) := fun hs α β hua hva ↦ by
    have had := IsRealHelmholtzSol.helmholtzTransferMatrix_mulVec hc hs a d
    have hbd := IsRealHelmholtzSol.helmholtzTransferMatrix_mulVec hc hs b d
    have hab := IsRealHelmholtzSol.helmholtzTransferMatrix_mulVec hc hs a b
    rw [hua, hva] at had hab; rw [← had, hbd, hab, Matrix.mulVec_mulVec]
  ext i j; fin_cases j
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hcol h1 1 0 hu1 hv1) i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hcol h2 0 1 hu2 hv2) i

/-- Reversing the endpoints inverts the Helmholtz transfer matrix. -/
theorem helmholtzTransferMatrix_inv {c : ℝ → ℝ} (hc : IsInvSqLocIntegrable c) (ω a b : ℝ) :
    helmholtzTransferMatrix c ω b a = (helmholtzTransferMatrix c ω a b)⁻¹ :=
  (Matrix.inv_eq_left_inv (by
    rw [← helmholtzTransferMatrix_cocycle hc ω a b a, helmholtzTransferMatrix_self])).symm

private lemma intervalIntegral_congr_Icc_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ} {f g : ℝ → E} (hat : a ≤ t) (htb : t ≤ b)
    (h : ∀ᵐ s ∂volume.restrict (Icc a b), f s = g s) : ∫ s in a..t, f s = ∫ s in a..t, g s := by
  refine intervalIntegral.integral_congr_ae ?_
  have h' := (ae_restrict_iff' measurableSet_Ioc).mp (h.filter_mono (ae_mono
    (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right htb)) le_rfl)))
  filter_upwards [h'] with s hs hm; rw [uIoc_of_le hat] at hm; exact hs hm

private lemma isRealHelmholtzSolOn_congr_ae {c c' : ℝ → ℝ} {ω a b : ℝ} {u v : ℝ → ℝ}
    (h : ∀ᵐ x ∂volume.restrict (Icc a b), (c x)⁻¹ ^ 2 = (c' x)⁻¹ ^ 2)
    (hsol : IsRealHelmholtzSolOn c ω a b u v) : IsRealHelmholtzSolOn c' ω a b u v :=
  ⟨hsol.1, hsol.2.1, fun t ht ↦ ⟨(hsol.2.2 t ht).1, by
    rw [(hsol.2.2 t ht).2]; congr 2
    exact intervalIntegral_congr_Icc_ae ht.1 ht.2 (h.mono fun s hs ↦ by simp [hs])⟩⟩

/-- The transfer matrix depends only on `(c x)⁻¹ ^ 2` a.e. on `[min a b, max a b]`. -/
theorem helmholtzTransferMatrix_congr_ae {c c' : ℝ → ℝ} (hc : IsInvSqLocIntegrable c)
    (hc' : IsInvSqLocIntegrable c') (ω a b : ℝ)
    (h : ∀ᵐ x ∂volume.restrict (Icc (min a b) (max a b)), (c x)⁻¹ ^ 2 = (c' x)⁻¹ ^ 2) :
    helmholtzTransferMatrix c ω a b = helmholtzTransferMatrix c' ω a b := by
  let s1 := helmholtzFundSol1 c' ω a
  let s2 := helmholtzFundSol2 c' ω a
  have h1 : IsRealHelmholtzSolOn c ω (min a b) (max a b) s1.1.1 s1.1.2 :=
    isRealHelmholtzSolOn_congr_ae (h.mono fun _ hx ↦ hx.symm)
      ((s1.2 hc').1 (min a b) (max a b) min_le_max)
  have h2 : IsRealHelmholtzSolOn c ω (min a b) (max a b) s2.1.1 s2.1.2 :=
    isRealHelmholtzSolOn_congr_ae (h.mono fun _ hx ↦ hx.symm)
      ((s2.2 hc').1 (min a b) (max a b) min_le_max)
  have hEq1 := eqOn_of_isRealHelmholtzSolOn_eq_at hc
    (((helmholtzFundSol1 c ω a).2 hc).1 (min a b) (max a b) min_le_max) h1
    ⟨min_le_left a b, le_max_left a b⟩
    (((helmholtzFundSol1 c ω a).2 hc).2.1.trans (s1.2 hc').2.1.symm)
    (((helmholtzFundSol1 c ω a).2 hc).2.2.trans (s1.2 hc').2.2.symm)
  have hEq2 := eqOn_of_isRealHelmholtzSolOn_eq_at hc
    (((helmholtzFundSol2 c ω a).2 hc).1 (min a b) (max a b) min_le_max) h2
    ⟨min_le_left a b, le_max_left a b⟩
    (((helmholtzFundSol2 c ω a).2 hc).2.1.trans (s2.2 hc').2.1.symm)
    (((helmholtzFundSol2 c ω a).2 hc).2.2.trans (s2.2 hc').2.2.symm)
  have hb : b ∈ Icc (min a b) (max a b) := ⟨min_le_right a b, le_max_right a b⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [helmholtzTransferMatrix, s1, s2, hEq1.1 hb, hEq1.2 hb, hEq2.1 hb, hEq2.2 hb]

/-- Translation invariance of the transfer matrix on `[a, b]` (`a ≤ b`). -/
theorem helmholtzTransferMatrix_shift {c c' : ℝ → ℝ} (hc : IsInvSqLocIntegrable c)
    (hc' : IsInvSqLocIntegrable c') (ω : ℝ) {a b : ℝ} (δ : ℝ) (hab : a ≤ b)
    (h : ∀ᵐ x ∂volume.restrict (Icc a b), (c (x + δ))⁻¹ ^ 2 = (c' x)⁻¹ ^ 2) :
    helmholtzTransferMatrix c ω (a + δ) (b + δ) = helmholtzTransferMatrix c' ω a b := by
  have hmp_inv : MeasurePreserving (fun x ↦ x - δ) (volume.restrict (Icc (a + δ) (b + δ)))
      (volume.restrict (Icc a b)) := by
    simpa [show (fun x ↦ x - δ) ⁻¹' Icc a b = Icc (a + δ) (b + δ) by
      ext x; simp only [mem_preimage, mem_Icc]; exact ⟨fun hx ↦ ⟨by linarith [hx.1],
        by linarith [hx.2]⟩, fun hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩] using
      (measurePreserving_sub_right (volume : Measure ℝ) δ).restrict_preimage (s := Icc a b)
        measurableSet_Icc
  have hshift_sol : ∀ {u v : ℝ → ℝ}, IsRealHelmholtzSolOn c' ω a b u v →
      IsRealHelmholtzSolOn c ω (a + δ) (b + δ) (fun t ↦ u (t - δ)) (fun t ↦ v (t - δ)) :=
    fun {u v} hs ↦
      ⟨hs.1.comp (continuous_id.sub continuous_const).continuousOn
          fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        hs.2.1.comp (continuous_id.sub continuous_const).continuousOn
          fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        fun t ht ↦ ⟨by
          have h1 := (hs.2.2 (t - δ) ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
          have hcmp := intervalIntegral.integral_comp_sub_right v δ (a := a + δ) (b := t)
          rw [add_sub_cancel_right] at hcmp; dsimp only; rw [add_sub_cancel_right]; linarith,
          by
          have h2 := (hs.2.2 (t - δ) ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
          have hcmp := intervalIntegral.integral_comp_sub_right
            (fun s ↦ (c' s)⁻¹ ^ 2 * u s) δ (a := a + δ) (b := t)
          rw [add_sub_cancel_right] at hcmp
          have hae : (∫ s in a + δ..t, (c s)⁻¹ ^ 2 * u (s - δ)) =
              ∫ s in a + δ..t, (c' (s - δ))⁻¹ ^ 2 * u (s - δ) :=
            intervalIntegral_congr_Icc_ae ht.1 ht.2 ((hmp_inv.quasiMeasurePreserving.ae h).mono
              fun s hs' ↦ by rw [sub_add_cancel] at hs'; rw [hs'])
          dsimp only; rw [add_sub_cancel_right, hae, hcmp]; exact h2⟩⟩
  have habd : a + δ ≤ b + δ := by linarith
  let s1 := helmholtzFundSol1 c' ω a
  let s2 := helmholtzFundSol2 c' ω a
  have hm1 := helmholtzTransferMatrix_mulVec habd hc (hshift_sol ((s1.2 hc').1 a b hab))
  have hm2 := helmholtzTransferMatrix_mulVec habd hc (hshift_sol ((s2.2 hc').1 a b hab))
  simp only [add_sub_cancel_right, (s1.2 hc').2.1, (s1.2 hc').2.2, (s2.2 hc').2.1,
    (s2.2 hc').2.2] at hm1 hm2
  ext i j; fin_cases j
  · have hc0 := congrFun hm1 i
    fin_cases i <;> simpa [helmholtzTransferMatrix, s1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      using hc0.symm
  · have hc1 := congrFun hm2 i
    fin_cases i <;> simpa [helmholtzTransferMatrix, s2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      using hc1.symm

/-- Reflection symmetry matrix `S = diag(1, -1)` reversing the derivative coordinate `u' ↦ -u'`. -/
@[expose] def helmholtzSymmetryMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0

/-- Definitional unfolding of `Papers.arxiv_2202_07324.helmholtzSymmetryMat`. -/
theorem helmholtzSymmetryMat_def : helmholtzSymmetryMat =
    Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then 1 else -1) else 0 := rfl

@[simp] theorem helmholtzSymmetryMat_sq : helmholtzSymmetryMat * helmholtzSymmetryMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [helmholtzSymmetryMat, Matrix.mul_apply]

@[simp] theorem det_helmholtzSymmetryMat : helmholtzSymmetryMat.det = -1 := by
  rw [helmholtzSymmetryMat, Matrix.det_fin_two]; simp

/-- **Reflection symmetry of transfer matrices.** -/
theorem helmholtzTransferMatrix_symm_rel {c : ℝ → ℝ} (hc : IsInvSqLocIntegrable c) (ω : ℝ)
    {a b : ℝ} (hab : a ≤ b)
    (hsymm : ∀ᵐ t ∂volume.restrict (Ioo 0 (b - a)), (c (a + t))⁻¹ ^ 2 = (c (b - t))⁻¹ ^ 2) :
    let M := helmholtzTransferMatrix c ω a b
    helmholtzSymmetryMat * M * helmholtzSymmetryMat = M⁻¹ ∧
    M * helmholtzSymmetryMat * M * helmholtzSymmetryMat = 1 ∧ M 0 0 = M 1 1 := by
  intro M
  have hdet_M : M.det = 1 := det_helmholtzTransferMatrix hc ω a b
  have h_ae : ∀ᵐ s ∂volume.restrict (Icc a b), (c s)⁻¹ ^ 2 = (c (a + b - s))⁻¹ ^ 2 := by
    have hm := (measurePreserving_sub_right (volume : Measure ℝ) a).restrict_preimage
      (s := Ioo 0 (b - a)) measurableSet_Ioo
    rw [show (fun s ↦ s - a) ⁻¹' Ioo 0 (b - a) = Ioo a b by
      ext s; simp only [mem_preimage, mem_Ioo]
      exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
        fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩] at hm
    have hIoo := hm.quasiMeasurePreserving.ae hsymm
    rw [Measure.restrict_congr_set (μ := volume) Ioo_ae_eq_Icc] at hIoo
    filter_upwards [hIoo] with s hs
    rwa [show a + (s - a) = s by ring, show b - (s - a) = a + b - s by ring] at hs
  have hmul_rev : M * helmholtzSymmetryMat * M = helmholtzSymmetryMat := by
    have hrev_col : ∀ u₀ v₀ : ℝ, helmholtzSymmetryMat *ᵥ (fun i ↦ if i = 0 then u₀ else v₀) =
        (M * helmholtzSymmetryMat * M) *ᵥ (fun i ↦ if i = 0 then u₀ else v₀) := fun u₀ v₀ ↦ by
      obtain ⟨u, v, hsol, hua, hva⟩ := exists_isRealHelmholtzSol_ivp hc ω a u₀ v₀
      have ho := hsol a b hab
      have hmaps : MapsTo (fun r ↦ a + b - r) (Icc a b) (Icc a b) :=
        fun _ hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have hrev : IsRealHelmholtzSolOn c ω a b (fun t ↦ u (a + b - t))
          (fun t ↦ -v (a + b - t)) :=
        ⟨ho.1.comp (continuous_const.sub continuous_id).continuousOn hmaps,
          (ho.2.1.comp (continuous_const.sub continuous_id).continuousOn hmaps).neg, fun t ht ↦
          ⟨by have hc1 := intervalIntegral.integral_comp_sub_left v (a + b) (a := a) (b := t)
              rw [add_sub_cancel_left] at hc1
              have h1 := (ho.2.2 (a + b - t) (hmaps ht)).1
              have h2 := (ho.2.2 b (right_mem_Icc.mpr hab)).1
              have hsv := intervalIntegral.integral_add_adjacent_intervals
                (ho.2.1.mono (Icc_subset_Icc_right (hmaps ht).2) |>.intervalIntegrable_of_Icc
                  (μ := volume) (hmaps ht).1)
                (ho.2.1.mono (Icc_subset_Icc_left (hmaps ht).1) |>.intervalIntegrable_of_Icc
                  (μ := volume) (hmaps ht).2)
              dsimp only; rw [add_sub_cancel_left, intervalIntegral.integral_neg,
                hc1, h1, h2, ← hsv]; ring,
            by have hc2 := intervalIntegral.integral_comp_sub_left
                (fun s ↦ (c s)⁻¹ ^ 2 * u s) (a + b) (a := a) (b := t)
               rw [add_sub_cancel_left] at hc2
               have hcg : (∫ s in a..t, (c s)⁻¹ ^ 2 * u (a + b - s)) =
                  ∫ s in a..t, (c (a + b - s))⁻¹ ^ 2 * u (a + b - s) :=
                intervalIntegral_congr_Icc_ae ht.1 ht.2 (h_ae.mono fun s hs ↦ by rw [hs])
               have h1 := (ho.2.2 (a + b - t) (hmaps ht)).2
               have h2 := (ho.2.2 b (right_mem_Icc.mpr hab)).2
               have hsu : (∫ s in a..a + b - t, (c s)⁻¹ ^ 2 * u s) +
                   (∫ s in a + b - t..b, (c s)⁻¹ ^ 2 * u s) =
                   ∫ s in a..b, (c s)⁻¹ ^ 2 * u s := by
                 have hint_ab : IntegrableOn (fun s ↦ (c s)⁻¹ ^ 2 * u s) (Icc a b) volume := by
                   obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn ho.1
                   refine ((hc.integrableOn a b).mul_const (max K 0)).mono'
                     ((hc.aestronglyMeasurable a b).mul
                       (ho.1.aestronglyMeasurable measurableSet_Icc)) ?_
                   filter_upwards [ae_restrict_mem measurableSet_Icc]
                     with s hs
                   rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
                   exact mul_le_mul_of_nonneg_left
                     ((hK s hs).trans (le_max_left K 0)) (sq_nonneg _)
                 have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume)
                   (hmaps ht).1).mpr (hint_ab.mono_set (Icc_subset_Icc_right (hmaps ht).2))
                 have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume)
                   (hmaps ht).2).mpr (hint_ab.mono_set (Icc_subset_Icc_left (hmaps ht).1))
                 exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
               dsimp only at h1 h2 hsu hc2 hcg ⊢
               rw [add_sub_cancel_left, hcg, hc2, h1, h2, ← hsu]; ring⟩⟩
      have hm_rev := helmholtzTransferMatrix_mulVec hab hc hrev
      have hm_fwd := helmholtzTransferMatrix_mulVec hab hc ho
      have hS : ∀ x y' : ℝ, (fun i : Fin 2 ↦ if i = 0 then x else -y') = helmholtzSymmetryMat *ᵥ
          (fun i : Fin 2 ↦ if i = 0 then x else y') := fun x y' ↦ by
        ext i; fin_cases i <;> simp [helmholtzSymmetryMat, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
      simp only [add_sub_cancel_right, add_sub_cancel_left] at hm_rev
      change _ = M *ᵥ _ at hm_rev; change _ = M *ᵥ _ at hm_fwd
      rw [hS (u a) (v a), hS (u b) (v b), hm_fwd, hua, hva] at hm_rev
      simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc] using hm_rev
    ext i j; fin_cases j
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun (hrev_col 1 0) i).symm
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun (hrev_col 0 1) i).symm
  have hprod2 : helmholtzSymmetryMat * M * helmholtzSymmetryMat = M⁻¹ := (Matrix.inv_eq_left_inv
    (by rw [show helmholtzSymmetryMat * M * helmholtzSymmetryMat * M = helmholtzSymmetryMat *
      (M * helmholtzSymmetryMat * M) by simp [Matrix.mul_assoc], hmul_rev,
      helmholtzSymmetryMat_sq])).symm
  refine ⟨hprod2, by rw [hmul_rev, helmholtzSymmetryMat_sq], ?_⟩
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) (hprod2.trans (by
    rw [Matrix.inv_def, hdet_M, Ring.inverse_one, one_smul]))
  rw [Matrix.adjugate_fin_two] at h00
  simpa [helmholtzSymmetryMat, Matrix.mul_apply, Fin.sum_univ_two] using h00

end TransferMatrix

end Papers.arxiv_2202_07324
