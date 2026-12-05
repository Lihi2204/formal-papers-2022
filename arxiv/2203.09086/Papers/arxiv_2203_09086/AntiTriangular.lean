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

public import Papers.arxiv_2203_09086.CornerReduction

/-!
# Section 2 (Part 1): Group Inverse for Anti-Triangular Block Operator Matrices

This module formalizes the first part of Section 2 of Huanyin Chen and Marjan Sheibani,
*"Group inverse for anti-triangular block operator matrices"* (`arXiv:2203.09086v1`): Theorem 2.1
(with its Peirce decomposition blocks $a, b, c, d$ relative to the idempotent $e$), Corollary 2.2,
and Theorem 2.3. Corollaries 2.4 and 2.5, their counterexamples, and the Banach-space bounded
linear operator specializations are formalized in
`Papers.«arxiv-2203.09086».AntiTriangularCorollaries`.
-/

@[expose] public section

namespace Papers.arxiv_2203_09086

open Matrix MulOpposite

/-! ### 1. Ring Equivalence, Unit Conjugation, and Block Entry Helpers -/

section GroupInverseConj
variable {A B : Type*} [Semiring A] [Semiring B]
/-- Any ring isomorphism preserves and reflects `IsGroupInvertible`. -/
theorem isGroupInvertible_map_iff (e : A ≃+* B) {a : A} :
    IsGroupInvertible (e a) ↔ IsGroupInvertible a :=
  ⟨fun h ↦ by simpa using h.map e.symm, fun h ↦ h.map e⟩
/-- Unit conjugation preserves and reflects `IsGroupInvertible`. -/
theorem isGroupInvertible_conj (u : Aˣ) (a : A) :
    IsGroupInvertible ((u : A) * a * (↑u⁻¹ : A)) ↔ IsGroupInvertible a :=
  isGroupInvertible_map_iff (Units.conjRingEquiv u)
end GroupInverseConj

section EntryExtraction
variable {R : Type*} [Ring R]
private lemma antiTriangularRightId_def (E F : R) :
    antiTriangularRightId E F = !![E, 1; F, 0] := rfl
private lemma antiTriangularLeftId_def (E F : R) :
    antiTriangularLeftId E F = !![E, F; 1, 0] := rfl
omit [Ring R] in
private lemma opTranspose_def (M : Matrix (Fin 2) (Fin 2) R) :
    opTranspose M = !![op (M 0 0), op (M 1 0); op (M 0 1), op (M 1 1)] := rfl

/-- Block-entry identities satisfied by any index-$1$ Drazin inverse $X$ of
`antiTriangularRightId E F` (lines 281–289 of `arXiv:2203.09086v1`). -/
theorem antiTriangularRightId_groupInv_entries {E F : R} {X : Matrix (Fin 2) (Fin 2) R}
    (hX : IsDrazinInverseOf (antiTriangularRightId E F) X 1) :
    (E * X 0 0 + X 1 0 = 1) ∧ (X 0 0 * E + X 0 1 * F = 1) ∧
      (F * X 0 1 = X 1 0) ∧ (F * X 0 0 = 0) ∧ (X 0 0 * F = 0) := by
  have hX_eta : X = !![X 0 0, X 0 1; X 1 0, X 1 1] := matrix_fin2_ext rfl rfl rfl rfl
  have hMX : antiTriangularRightId E F * X =
      !![E * X 0 0 + X 1 0, E * X 0 1 + X 1 1; F * X 0 0, F * X 0 1] := by
    conv_lhs => rw [antiTriangularRightId_def, hX_eta, mul_eta_fin2]
    exact matrix_fin2_ext (by simp) (by simp) (by simp) (by simp)
  have hXM : X * antiTriangularRightId E F =
      !![X 0 0 * E + X 0 1 * F, X 0 0; X 1 0 * E + X 1 1 * F, X 1 0] := by
    conv_lhs => rw [hX_eta, antiTriangularRightId_def, mul_eta_fin2]
    exact matrix_fin2_ext (by simp) (by simp) (by simp) (by simp)
  have hMXM : antiTriangularRightId E F * X * antiTriangularRightId E F =
      antiTriangularRightId E F := by simpa only [pow_one] using hX.pow_mul_self
  have h00 : E * X 0 0 + X 1 0 = X 0 0 * E + X 0 1 * F := by
    have h := congr_fun (congr_fun hX.commute 0) 0; rwa [hMX, hXM] at h
  have h01 : E * X 0 1 + X 1 1 = X 0 0 := by
    have h := congr_fun (congr_fun hX.commute 0) 1; rwa [hMX, hXM] at h
  have h11 : F * X 0 1 = X 1 0 := by
    have h := congr_fun (congr_fun hX.commute 1) 1; rwa [hMX, hXM] at h
  have hEX1 : E * X 0 0 + X 1 0 = 1 := by
    have h := congr_fun (congr_fun hMXM 0) 1
    rw [hMX, antiTriangularRightId_def, mul_eta_fin2] at h; simpa using h
  have hFX00 : F * X 0 0 = 0 := by
    have h := congr_fun (congr_fun hMXM 1) 1
    rw [hMX, antiTriangularRightId_def, mul_eta_fin2] at h; simpa using h
  have hX00F : X 0 0 * F = 0 := by
    have h := congr_fun (congr_fun hMXM 0) 0
    rw [hMX, antiTriangularRightId_def, mul_eta_fin2] at h
    change (E * X 0 0 + X 1 0) * E + (E * X 0 1 + X 1 1) * F = E at h
    rwa [hEX1, h01, one_mul, add_eq_left] at h
  exact ⟨hEX1, h00.symm.trans hEX1, h11, hFX00, hX00F⟩
end EntryExtraction

/-! ### 2. Theorem 2.1: $\begin{pmatrix} E & I \\ F & 0 \end{pmatrix}$ Under $F E F^{\pi} = 0$ -/

section Theorem21
variable {R : Type*} [Ring R]
/-- Explicit group-inverse candidate for Theorem 2.1 (line 110 of `arXiv:2203.09086v1`). -/
noncomputable def antiTriangularRightIdGroupInv (E F : R) : Matrix (Fin 2) (Fin 2) R :=
  !![drazinInverse E * drazinSpectralIdempotent F,
     drazinInverse F + (drazinInverse E * drazinSpectralIdempotent F) ^ 2 -
       drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F;
     F * drazinInverse F, -(F * drazinInverse F * E * drazinInverse F)]
/-- The Peirce idempotent $e = \begin{pmatrix} F F^D & 0 \\ 0 & I \end{pmatrix}$ (line 116). -/
noncomputable def thm21Idempotent (F : R) : Matrix (Fin 2) (Fin 2) R :=
  !![F * drazinInverse F, 0; 0, 1]
/-- `thm21Idempotent F` is an idempotent $2 \times 2$ block matrix. -/
theorem isIdempotentElem_thm21Idempotent (F : R) : IsIdempotentElem (thm21Idempotent F) := by
  rw [IsIdempotentElem, thm21Idempotent, mul_eta_fin2]
  have hF := (isIdempotentElem_mul_of_mul_self (drazinInverse_mul_self F)).eq
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> simp [hF]
/-- The $(1, 1)$ Peirce block $a$ (line 129 of `arXiv:2203.09086v1`). -/
noncomputable def thm21BlockA (E F : R) : Matrix (Fin 2) (Fin 2) R :=
  !![F * drazinInverse F * E, F * drazinInverse F; F ^ 2 * drazinInverse F, 0]
/-- The $(1, 2)$ Peirce block $b$ (line 134 of `arXiv:2203.09086v1`). -/
noncomputable def thm21BlockB (F : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, 0; F * drazinSpectralIdempotent F, 0]
/-- The $(2, 1)$ Peirce block $c$ (line 140 of `arXiv:2203.09086v1`). -/
noncomputable def thm21BlockC (E F : R) : Matrix (Fin 2) (Fin 2) R :=
  !![drazinSpectralIdempotent F * E * F * drazinInverse F, drazinSpectralIdempotent F; 0, 0]
/-- The $(2, 2)$ Peirce block $d$ (line 145 of `arXiv:2203.09086v1`). -/
noncomputable def thm21BlockD (E F : R) : Matrix (Fin 2) (Fin 2) R :=
  !![E * drazinSpectralIdempotent F, 0; 0, 0]
/-- Explicit group inverse $a^{\#}$ of `thm21BlockA E F` (line 153 of `arXiv:2203.09086v1`). -/
noncomputable def thm21BlockAGroupInv (E F : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, drazinInverse F; F * drazinInverse F, -(F * drazinInverse F * E * drazinInverse F)]
/-- Under $F E F^{\pi} = 0$, `antiTriangularRightId E F` decomposes into the four Peirce blocks. -/
theorem antiTriangularRightId_eq_thm21Blocks {E F : R}
    (hFEF : F * E * drazinSpectralIdempotent F = 0) :
    antiTriangularRightId E F =
      thm21BlockA E F + thm21BlockB F + thm21BlockC E F + thm21BlockD E F := by
  have h1 := mul_drazinInverse_mul_mul_drazinSpectralIdempotent_eq_zero hFEF
  have h00 : F * drazinInverse F * E + drazinSpectralIdempotent F * E * F * drazinInverse F +
      E * drazinSpectralIdempotent F = E := by
    calc F * drazinInverse F * E + drazinSpectralIdempotent F * E * F * drazinInverse F +
          E * drazinSpectralIdempotent F
        = E + F * drazinInverse F * E * drazinSpectralIdempotent F := by
          simp only [drazinSpectralIdempotent_def]; noncomm_ring
      _ = E := by rw [h1, add_zero]
  refine matrix_fin2_ext
    (by simpa [antiTriangularRightId_def, thm21BlockA, thm21BlockB, thm21BlockC, thm21BlockD,
      add_assoc] using h00.symm)
    (by simp [antiTriangularRightId_def, thm21BlockA, thm21BlockB, thm21BlockC, thm21BlockD,
      drazinSpectralIdempotent_def])
    (by simp [antiTriangularRightId_def, thm21BlockA, thm21BlockB, thm21BlockC, thm21BlockD,
      mul_drazinSpectralIdempotent_eq_sub_sq_mul_drazinInverse])
    (by simp [antiTriangularRightId_def, thm21BlockA, thm21BlockB, thm21BlockC, thm21BlockD])
/-- When $F$ is group invertible, `thm21BlockB F = 0` (line 174 of `arXiv:2203.09086v1`). -/
theorem thm21BlockB_eq_zero_of_isGroupInvertible {F : R} (hF : IsGroupInvertible F) :
    thm21BlockB F = 0 := by
  rw [thm21BlockB, mul_drazinSpectralIdempotent_eq_zero hF]; exact matrix_fin2_ext rfl rfl rfl rfl
/-- When $F$ is group invertible and $F E F^{\pi} = 0$, `thm21BlockAGroupInv E F` is the index-$1$
Drazin inverse (group inverse) of `thm21BlockA E F` (line 153 of `arXiv:2203.09086v1`). -/
theorem isDrazinInverseOf_thm21BlockA {E F : R} (hF : IsGroupInvertible F)
    (hFEF : F * E * drazinSpectralIdempotent F = 0) :
    IsDrazinInverseOf (thm21BlockA E F) (thm21BlockAGroupInv E F) 1 := by
  let r := F * drazinInverse F; have hsq : F ^ 2 * drazinInverse F = F :=
    sq_mul_drazinInverse_eq_self hF
  have hrr : r * r = r := (isIdempotentElem_mul_of_mul_self (drazinInverse_mul_self F)).eq
  have hFDF : drazinInverse F * F = r := (commute_drazinInverse F).symm.eq
  have hrFD : r * drazinInverse F = drazinInverse F := by rw [← hFDF, drazinInverse_mul_self]
  have h10 : r * E - r * E * drazinInverse F * F = 0 := by
    calc r * E - r * E * drazinInverse F * F = r * E * drazinSpectralIdempotent F := by
          rw [drazinSpectralIdempotent_def, mul_assoc (r * E), hFDF]; noncomm_ring
      _ = 0 := mul_drazinInverse_mul_mul_drazinSpectralIdempotent_eq_zero hFEF
  have hAX : thm21BlockA E F * thm21BlockAGroupInv E F = !![r, 0; 0, r] := by
    rw [thm21BlockA, thm21BlockAGroupInv, hsq, mul_eta_fin2]
    refine matrix_fin2_ext (by simp [r, hrr]) ?_ (by simp) (by simp [r])
    calc r * E * drazinInverse F + r * -(r * E * drazinInverse F)
        = (r - r * r) * E * drazinInverse F := by noncomm_ring
      _ = 0 := by rw [hrr, sub_self, zero_mul, zero_mul]
  have hXA : thm21BlockAGroupInv E F * thm21BlockA E F = !![r, 0; 0, r] := by
    rw [thm21BlockA, thm21BlockAGroupInv, hsq, mul_eta_fin2]
    refine matrix_fin2_ext (by simp [r, hFDF]) (by simp) ?_ (by simp [r, hrr])
    calc r * (r * E) + -(r * E * drazinInverse F) * F
        = (r * r) * E - r * E * drazinInverse F * F := by noncomm_ring
      _ = 0 := by rw [hrr, h10]
  refine ⟨hAX.trans hXA.symm, ?_, ?_⟩
  · rw [hXA, thm21BlockAGroupInv, mul_eta_fin2]
    refine matrix_fin2_ext (by simp) (by simp [r, hrFD]) (by simp [r, hrr]) ?_
    calc 0 * drazinInverse F + r * -(r * E * drazinInverse F)
        = -((r * r) * E * drazinInverse F) := by noncomm_ring
      _ = -(r * E * drazinInverse F) := by rw [hrr]
  · rw [pow_one, hAX, thm21BlockA, hsq, mul_eta_fin2]
    refine matrix_fin2_ext ?_ (by simp [r, hrr]) (by simp [r, mul_drazinInverse_mul_eq_self hF])
      (by simp)
    calc r * (r * E) + 0 * F = (r * r) * E := by noncomm_ring
      _ = r * E := by rw [hrr]
/-- Explicit index-$1$ Drazin inverse verification for Theorem 2.1. -/
theorem isDrazinInverseOf_antiTriangularRightIdGroupInv {E F : R}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : F * E * drazinSpectralIdempotent F = 0) (hF : IsGroupInvertible F)
    (hEF_pi : drazinSpectralIdempotent E * drazinSpectralIdempotent F = 0) :
    IsDrazinInverseOf (antiTriangularRightId E F) (antiTriangularRightIdGroupInv E F) 1 := by
  let p := drazinSpectralIdempotent F; let q := drazinInverse E * p; let r := F * drazinInverse F
  have hEq : E * q = p := by
    have h0 := hEF_pi; rw [drazinSpectralIdempotent_def E, sub_mul, one_mul, sub_eq_zero] at h0
    simpa [p, q, mul_assoc] using h0.symm
  have hr_eq : r = 1 - p := (one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse F).symm
  have hFDF : drazinInverse F * F = 1 - p := by rw [(commute_drazinInverse F).symm.eq]; exact hr_eq
  have hp_FDF : p = 1 - drazinInverse F * F := by rw [hFDF, sub_sub_cancel]
  have hpq : p * q = q := by
    simpa [p, q, mul_assoc] using
      drazinSpectralIdempotent_mul_drazinInverse_mul_drazinSpectralIdempotent_eq hE hEF hFEF
  have hpEp : p * E * p = E * p := drazinSpectralIdempotent_mul_mul_drazinSpectralIdempotent_eq hFEF
  have hFq : F * q = 0 := by
    simpa [p, q, mul_assoc] using
      mul_drazinInverse_mul_drazinSpectralIdempotent_eq_zero hF hE hEF hFEF
  have hpF : p * F = 0 := drazinSpectralIdempotent_mul_eq_zero hF
  have hrEp : r * E * p = 0 := mul_drazinInverse_mul_mul_drazinSpectralIdempotent_eq_zero hFEF
  have hrq : r * q = 0 := by
    simpa [p, q, r, mul_assoc] using
      mul_drazinInverse_mul_drazinInverse_mul_drazinSpectralIdempotent_eq_zero hE hEF hFEF
  have hEq2 : E * q ^ 2 = q := by rw [sq, ← mul_assoc E q q, hEq, hpq]
  have hEqE : E * (q * E * drazinInverse F) = p * E * drazinInverse F := by
    calc E * (q * E * drazinInverse F) = (E * q) * E * drazinInverse F := by simp only [mul_assoc]
      _ = p * E * drazinInverse F := by rw [hEq]
  have hMX : antiTriangularRightId E F * antiTriangularRightIdGroupInv E F = !![1, q; 0, r] := by
    change !![E, 1; F, 0] *
      !![q, drazinInverse F + q ^ 2 - q * E * drazinInverse F; r, -(r * E * drazinInverse F)] =
      !![1, q; 0, r]
    rw [mul_eta_fin2]; refine matrix_fin2_ext ?_ ?_ ?_ ?_
    · change E * q + 1 * r = 1; rw [one_mul, hEq, hr_eq, add_sub_cancel]
    · calc E * (drazinInverse F + q ^ 2 - q * E * drazinInverse F) + 1 * -(r * E * drazinInverse F)
          = E * drazinInverse F + E * q ^ 2 - E * (q * E * drazinInverse F) -
              r * E * drazinInverse F := by noncomm_ring
        _ = q := by rw [hEq2, hEqE, hr_eq]; noncomm_ring
    · change F * q + 0 * r = 0; rw [zero_mul, add_zero, hFq]
    · change F * (drazinInverse F + q ^ 2 - q * E * drazinInverse F) +
        0 * -(r * E * drazinInverse F) = r
      have hFq2 : F * q ^ 2 = 0 := by rw [sq, ← mul_assoc F q q, hFq, zero_mul]
      have hFqE : F * (q * E * drazinInverse F) = 0 := by
        rw [← mul_assoc F (q * E) (drazinInverse F), ← mul_assoc F q E, hFq, zero_mul, zero_mul]
      rw [zero_mul, add_zero, mul_sub, mul_add, hFq2, hFqE, add_zero, sub_zero]
  have hXM : antiTriangularRightIdGroupInv E F * antiTriangularRightId E F = !![1, q; 0, r] := by
    change !![q, drazinInverse F + q ^ 2 - q * E * drazinInverse F;
              r, -(r * E * drazinInverse F)] * !![E, 1; F, 0] = !![1, q; 0, r]
    rw [mul_eta_fin2]; refine matrix_fin2_ext ?_ (by simp) ?_ (by simp)
    · have hq2F : q ^ 2 * F = 0 := by
        calc q ^ 2 * F = q * drazinInverse E * (p * F) := by rw [sq]; simp only [q, mul_assoc]
          _ = 0 := by rw [hpF, mul_zero]
      have hqEp : q * E - q * E * drazinInverse F * F = p := by
        calc q * E - q * E * drazinInverse F * F
            = drazinInverse E * (p * E * (1 - drazinInverse F * F)) := by dsimp [q]; noncomm_ring
          _ = drazinInverse E * (p * E * p) := by rw [← hp_FDF]
          _ = p := by
              rw [hpEp, ← mul_assoc (drazinInverse E) E p, ← (commute_drazinInverse E).eq,
                mul_assoc E (drazinInverse E) p]; exact hEq
      calc q * E + (drazinInverse F + q ^ 2 - q * E * drazinInverse F) * F
          = (q * E - q * E * drazinInverse F * F) + drazinInverse F * F + q ^ 2 * F := by
            noncomm_ring
        _ = 1 := by rw [hqEp, hFDF, hq2F, add_zero, add_sub_cancel]
    · calc r * E + -(r * E * drazinInverse F) * F
          = r * E * (1 - drazinInverse F * F) := by noncomm_ring
        _ = 0 := by rw [← hp_FDF, hrEp]
  refine ⟨hMX.trans hXM.symm, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hMX]
    change !![q, drazinInverse F + q ^ 2 - q * E * drazinInverse F;
              r, -(r * E * drazinInverse F)] * !![1, q; 0, r] = _
    rw [mul_eta_fin2, antiTriangularRightIdGroupInv]
    have hFDr : drazinInverse F * r = drazinInverse F := by
      dsimp [r]; rw [← mul_assoc, drazinInverse_mul_self]
    refine matrix_fin2_ext (by simp [q, p]) ?_ (by simp [r]) ?_
    · have hq2r : q ^ 2 * r = 0 := by
        calc q ^ 2 * r = q * drazinInverse E * (p * F) * drazinInverse F := by
              rw [sq]; simp only [q, r, mul_assoc]
          _ = 0 := by rw [hpF, mul_zero, zero_mul]
      calc q * q + (drazinInverse F + q ^ 2 - q * E * drazinInverse F) * r
          = q ^ 2 + drazinInverse F * r + q ^ 2 * r - q * E * (drazinInverse F * r) := by
            rw [← sq]; noncomm_ring
        _ = drazinInverse F + q ^ 2 - q * E * drazinInverse F := by rw [hFDr, hq2r]; noncomm_ring
    · calc r * q + -(r * E * drazinInverse F) * r
          = r * q - r * E * (drazinInverse F * r) := by noncomm_ring
        _ = -(r * E * drazinInverse F) := by rw [hrq, hFDr, zero_sub]
  · rw [pow_one, hMX, antiTriangularRightId_def, mul_eta_fin2]
    refine matrix_fin2_ext ?_ (by simp) ?_ (by simp)
    · change 1 * E + q * F = E; rw [one_mul, show q * F = drazinInverse E * (p * F) by
        dsimp [q]; rw [mul_assoc], hpF, mul_zero, add_zero]
    · change 0 * E + r * F = F; rw [zero_mul, zero_add, mul_drazinInverse_mul_eq_self hF]
/-- **Theorem 2.1 of `arXiv:2203.09086v1`** (lines 99–109). -/
theorem theorem_2_1 {E F : R} (hE : IsDrazinInvertible E) (hF : IsDrazinInvertible F)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : F * E * drazinSpectralIdempotent F = 0) :
    IsGroupInvertible (antiTriangularRightId E F) ↔
      IsGroupInvertible F ∧ drazinSpectralIdempotent E * drazinSpectralIdempotent F = 0 := by
  refine ⟨fun ⟨X, hX⟩ ↦ ?_, fun ⟨hF_grp, hEF_pi⟩ ↦ ⟨antiTriangularRightIdGroupInv E F,
    isDrazinInverseOf_antiTriangularRightIdGroupInv hE hEF hFEF hF_grp hEF_pi⟩⟩
  obtain ⟨hEX1, hXE1, h11, hFX00, _⟩ := antiTriangularRightId_groupInv_entries hX
  have hFEX00 : F * E * X 0 0 = 0 := by
    have hFE : F * E = F * E * drazinInverse F * F := by
      have h0 := hFEF
      rw [drazinSpectralIdempotent_def F, mul_sub, mul_one,
        ← mul_assoc (F * E) F (drazinInverse F),
        mul_assoc (F * E) F (drazinInverse F), (commute_drazinInverse F).eq,
        ← mul_assoc (F * E), sub_eq_zero] at h0; exact h0
    calc F * E * X 0 0 = F * E * drazinInverse F * (F * X 0 0) := by
          conv_lhs => rw [hFE]
          simp only [mul_assoc]
      _ = 0 := by rw [hFX00, mul_zero]
  have hF_sq : F = F ^ 2 * X 0 1 := by
    calc F = F * (E * X 0 0 + X 1 0) := by rw [hEX1, mul_one]
      _ = F * E * X 0 0 + F * X 1 0 := by noncomm_ring
      _ = F ^ 2 * X 0 1 := by rw [hFEX00, zero_add, ← h11, sq, mul_assoc]
  have hF_grp : IsGroupInvertible F := isGroupInvertible_of_eq_sq_mul hF hF_sq
  refine ⟨hF_grp, ?_⟩
  let p := drazinSpectralIdempotent F; let y := E * p; let x := X 0 0 * p
  have hFpX : p * X 0 0 = X 0 0 := by
    change (1 - F * drazinInverse F) * X 0 0 = X 0 0
    rw [sub_mul, one_mul, (commute_drazinInverse F).eq, mul_assoc, hFX00, mul_zero, sub_zero]
  have hpx : p * x = x := by change p * (X 0 0 * p) = X 0 0 * p; rw [← mul_assoc, hFpX]
  have hpy : p * y = y := by
    change drazinSpectralIdempotent F * (E * drazinSpectralIdempotent F) =
      E * drazinSpectralIdempotent F
    rw [← mul_assoc]; exact drazinSpectralIdempotent_mul_mul_drazinSpectralIdempotent_eq hFEF
  have hxy : x * y = p := by
    calc x * y = X 0 0 * (p * y) := by simp only [x, mul_assoc]
      _ = (1 - X 0 1 * F) * p := by rw [hpy, ← mul_assoc, eq_sub_of_add_eq hXE1]
      _ = p := by
          rw [sub_mul, one_mul, mul_assoc, mul_drazinSpectralIdempotent_eq_zero hF_grp,
            mul_zero, sub_zero]
  have hyx : y * x = p := by
    have hEX1' : E * X 0 0 + F * X 0 1 = 1 := by rwa [h11]
    calc y * x = (p * y) * x := by rw [hpy]
      _ = p * (E * (p * X 0 0)) * p := by simp only [y, x, mul_assoc]
      _ = p * (1 - F * X 0 1) * p := by rw [hFpX, eq_sub_of_add_eq hEX1']
      _ = p := by
          rw [mul_sub, mul_one, ← mul_assoc p F, drazinSpectralIdempotent_mul_eq_zero hF_grp,
            zero_mul, sub_zero, (isIdempotentElem_drazinSpectralIdempotent F).eq]
  have hdy : IsDrazinInverseOf y x 1 :=
    ⟨hyx.trans hxy.symm, by rw [hxy, hpx], by rw [pow_one, hyx, hpy]⟩
  have hx_eq : x = drazinInverse E * p :=
    hdy.eq_drazinInverse.trans (drazinInverse_mul_drazinSpectralIdempotent_eq hE hEF hFEF)
  have hp_eq : p = E * drazinInverse E * p := by
    calc p = y * x := hyx.symm
      _ = (E * p) * (drazinInverse E * p) := by rw [hx_eq]
      _ = E * drazinInverse E * p :=
          mul_drazinSpectralIdempotent_mul_drazinInverse_mul_drazinSpectralIdempotent_eq hE hEF hFEF
  calc drazinSpectralIdempotent E * drazinSpectralIdempotent F
      = p - E * drazinInverse E * p := by rw [drazinSpectralIdempotent_def E, sub_mul, one_mul]
    _ = 0 := sub_eq_zero.mpr hp_eq
/-- **Theorem 2.1 explicit group-inverse representation** (line 110 of `arXiv:2203.09086v1`). -/
theorem theorem_2_1_drazinInverse {E F : R} (hE : IsDrazinInvertible E)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : F * E * drazinSpectralIdempotent F = 0) (hF : IsGroupInvertible F)
    (hEF_pi : drazinSpectralIdempotent E * drazinSpectralIdempotent F = 0) :
    drazinInverse (antiTriangularRightId E F) = antiTriangularRightIdGroupInv E F :=
  (isDrazinInverseOf_antiTriangularRightIdGroupInv hE hEF hFEF hF hEF_pi).eq_drazinInverse.symm
end Theorem21

/-! ### 3. Corollary 2.2: $\begin{pmatrix} E & F \\ I & 0 \end{pmatrix}$ Under $F E F^{\pi} = 0$ -/

section Corollary22
variable {R : Type*} [Ring R]
/-- Block $\Gamma = F^{\pi} E^D F^{\pi}$ of Corollary 2.2 (line 344 of `arXiv:2203.09086v1`). -/
noncomputable def cor22Gamma (E F : R) : R :=
  drazinSpectralIdempotent F * drazinInverse E * drazinSpectralIdempotent F
/-- Block $\Delta = I - F^{\pi} E^D F^{\pi} E$ of Corollary 2.2 (line 345). -/
noncomputable def cor22Delta (E F : R) : R :=
  1 - drazinSpectralIdempotent F * drazinInverse E * drazinSpectralIdempotent F * E
/-- Block $\Lambda = F^{\#} + (E^D F^{\pi})^2 - E^D F^{\pi} E F^{\#}$ of Corollary 2.2. -/
noncomputable def cor22Lambda (E F : R) : R :=
  drazinInverse F + (drazinInverse E * drazinSpectralIdempotent F) ^ 2 -
    drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F
/-- Block $\Xi = E^D F^{\pi} - F^{\#} E - (E^D F^{\pi})^2 E + E^D F^{\pi} E F^{\#} E$ (line 347). -/
noncomputable def cor22Xi (E F : R) : R :=
  drazinInverse E * drazinSpectralIdempotent F - drazinInverse F * E -
    (drazinInverse E * drazinSpectralIdempotent F) ^ 2 * E +
    drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F * E
/-- Explicit group-inverse matrix for Corollary 2.2 (lines 337–348 of `arXiv:2203.09086v1`). -/
noncomputable def antiTriangularLeftIdGroupInvRight (E F : R) : Matrix (Fin 2) (Fin 2) R :=
  !![cor22Gamma E F, cor22Delta E F; cor22Lambda E F, cor22Xi E F]
/-- **Corollary 2.2 of `arXiv:2203.09086v1`** (lines 326–336). -/
theorem corollary_2_2 {E F : R} (hE : IsDrazinInvertible E) (hF : IsDrazinInvertible F)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : F * E * drazinSpectralIdempotent F = 0) :
    IsGroupInvertible (antiTriangularLeftId E F) ↔
      IsGroupInvertible F ∧ drazinSpectralIdempotent E * drazinSpectralIdempotent F = 0 := by
  rw [antiTriangularLeftId_eq_inv_mul_antiTriangularRightId_mul E F]
  exact (isGroupInvertible_conj (antiTriangularSimUnit E)⁻¹ (antiTriangularRightId E F)).trans
    (theorem_2_1 hE hF hEF hFEF)
/-- **Corollary 2.2 explicit group-inverse representation** (lines 337–396). -/
theorem corollary_2_2_drazinInverse {E F : R} (hE : IsDrazinInvertible E)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : F * E * drazinSpectralIdempotent F = 0) (hF : IsGroupInvertible F)
    (hEF_pi : drazinSpectralIdempotent E * drazinSpectralIdempotent F = 0) :
    drazinInverse (antiTriangularLeftId E F) = antiTriangularLeftIdGroupInvRight E F := by
  have hEE_pi : E * drazinInverse E * drazinSpectralIdempotent F =
      drazinSpectralIdempotent F := by
    have h0 := hEF_pi
    rw [drazinSpectralIdempotent_def E, sub_mul, one_mul, sub_eq_zero] at h0; exact h0.symm
  have hF_pi : F * drazinInverse F = 1 - drazinSpectralIdempotent F :=
    (one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse F).symm
  have hE_sq : E * (drazinInverse E * drazinSpectralIdempotent F) ^ 2 = cor22Gamma E F := by
    calc E * (drazinInverse E * drazinSpectralIdempotent F) ^ 2
        = (E * drazinInverse E * drazinSpectralIdempotent F) *
            drazinInverse E * drazinSpectralIdempotent F := by rw [sq]; simp only [mul_assoc]
      _ = cor22Gamma E F := by rw [hEE_pi, cor22Gamma]
  have hE_cancel : E * (drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F) =
      drazinSpectralIdempotent F * E * drazinInverse F := by
    calc E * (drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F)
        = (E * drazinInverse E * drazinSpectralIdempotent F) * E * drazinInverse F := by
          simp only [mul_assoc]
      _ = drazinSpectralIdempotent F * E * drazinInverse F := by rw [hEE_pi]
  have hleft : (↑(antiTriangularSimUnit E)⁻¹ : Matrix (Fin 2) (Fin 2) R) *
      antiTriangularRightIdGroupInv E F =
      !![1, cor22Gamma E F; drazinInverse E * drazinSpectralIdempotent F, cor22Lambda E F] := by
    rw [antiTriangularSimUnit_inv_val, antiTriangularRightIdGroupInv, mul_eta_fin2]
    refine matrix_fin2_ext ?_ ?_ (by simp) (by simp [cor22Lambda])
    · change E * (drazinInverse E * drazinSpectralIdempotent F) + 1 * (F * drazinInverse F) = 1
      rw [one_mul, ← mul_assoc, hEE_pi, hF_pi, add_sub_cancel]
    · calc E * (drazinInverse F + (drazinInverse E * drazinSpectralIdempotent F) ^ 2 -
            drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F) +
          1 * -(F * drazinInverse F * E * drazinInverse F)
          = E * drazinInverse F + E * (drazinInverse E * drazinSpectralIdempotent F) ^ 2 -
              E * (drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F) -
              F * drazinInverse F * E * drazinInverse F := by noncomm_ring
        _ = cor22Gamma E F := by
            rw [hE_sq, hE_cancel, drazinSpectralIdempotent_def F]; noncomm_ring
  rw [antiTriangularLeftId_eq_inv_mul_antiTriangularRightId_mul E F]
  have hconj := drazinInverse_conj (antiTriangularSimUnit E)⁻¹ (antiTriangularRightId E F)
  simp only [inv_inv] at hconj
  rw [hconj, theorem_2_1_drazinInverse hE hEF hFEF hF hEF_pi, hleft, antiTriangularSimUnit_val,
    mul_eta_fin2, antiTriangularLeftIdGroupInvRight]
  refine matrix_fin2_ext (by simp) ?_ (by simp) ?_
  · dsimp [cor22Delta, cor22Gamma]; noncomm_ring
  · dsimp [cor22Xi, cor22Lambda]; noncomm_ring
end Corollary22

/-! ### 4. Theorem 2.3: $\begin{pmatrix} E & F \\ I & 0 \end{pmatrix}$ Under $F^{\pi} E F = 0$ -/

section Theorem23
variable {R : Type*} [Ring R]
/-- Explicit group-inverse candidate for Theorem 2.3 (lines 411–415 of `arXiv:2203.09086v1`). -/
noncomputable def antiTriangularLeftIdGroupInv (E F : R) : Matrix (Fin 2) (Fin 2) R :=
  !![drazinSpectralIdempotent F * drazinInverse E, F * drazinInverse F;
     drazinInverse F + (drazinSpectralIdempotent F * drazinInverse E) ^ 2 -
       drazinInverse F * E * drazinSpectralIdempotent F * drazinInverse E,
     -(drazinInverse F * E * F * drazinInverse F)]
theorem antiTriangularLeftIdGroupInv_def (E F : R) :
    antiTriangularLeftIdGroupInv E F =
      !![drazinSpectralIdempotent F * drazinInverse E, F * drazinInverse F;
         drazinInverse F + (drazinSpectralIdempotent F * drazinInverse E) ^ 2 -
           drazinInverse F * E * drazinSpectralIdempotent F * drazinInverse E,
         -(drazinInverse F * E * F * drazinInverse F)] := rfl
/-- `opTranspose` maps `antiTriangularLeftIdGroupInv E F` to
`antiTriangularRightIdGroupInv (op E) (op F)` (lines 426–433 of `arXiv:2203.09086v1`). -/
theorem opTranspose_antiTriangularLeftIdGroupInv (E F : R) :
    opTranspose (antiTriangularLeftIdGroupInv E F) =
      antiTriangularRightIdGroupInv (op E) (op F) := by
  have hcommF : drazinInverse F * F = F * drazinInverse F := (commute_drazinInverse F).symm.eq
  rw [antiTriangularLeftIdGroupInv, opTranspose_def, antiTriangularRightIdGroupInv]
  refine matrix_fin2_ext (by simp) (by simp [sq, mul_assoc]) ?_ ?_
  · change op (F * drazinInverse F) = op F * drazinInverse (op F)
    rw [drazinInverse_op, ← op_mul, hcommF]
  · change op (-(drazinInverse F * E * F * drazinInverse F)) =
      -(op F * drazinInverse (op F) * op E * drazinInverse (op F))
    rw [drazinInverse_op, ← op_mul, ← op_mul, ← op_mul, ← op_neg]
    congr 2; rw [mul_assoc (drazinInverse F * E), ← hcommF, mul_assoc]
private lemma isDrazinInvertible_op_mul_drazinSpectralIdempotent {E F : R}
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F)) :
    IsDrazinInvertible (op E * drazinSpectralIdempotent (op F)) := by
  rwa [drazinSpectralIdempotent_op, ← op_mul, isDrazinInvertible_op_iff,
    isDrazinInvertible_mul_comm_iff]
/-- **Theorem 2.3 of `arXiv:2203.09086v1`** (lines 400–410). -/
theorem theorem_2_3 {E F : R} (hE : IsDrazinInvertible E) (hF : IsDrazinInvertible F)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : drazinSpectralIdempotent F * E * F = 0) :
    IsGroupInvertible (antiTriangularLeftId E F) ↔
      IsGroupInvertible F ∧ drazinSpectralIdempotent F * drazinSpectralIdempotent E = 0 := by
  have hFEF_op : op F * op E * drazinSpectralIdempotent (op F) = 0 := by
    rw [drazinSpectralIdempotent_op, ← op_mul, ← op_mul, ← mul_assoc, hFEF, op_zero]
  rw [← isGroupInvertible_opTranspose_iff, opTranspose_antiTriangularLeftId,
    theorem_2_1 (isDrazinInvertible_op_iff.mpr hE) (isDrazinInvertible_op_iff.mpr hF)
      (isDrazinInvertible_op_mul_drazinSpectralIdempotent hEF) hFEF_op,
    isGroupInvertible_op_iff, drazinSpectralIdempotent_op, drazinSpectralIdempotent_op,
    ← op_mul, op_eq_zero_iff]
/-- **Theorem 2.3 explicit group-inverse representation** (lines 411–434). -/
theorem theorem_2_3_drazinInverse {E F : R} (hE : IsDrazinInvertible E)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : drazinSpectralIdempotent F * E * F = 0) (hF : IsGroupInvertible F)
    (hFE_pi : drazinSpectralIdempotent F * drazinSpectralIdempotent E = 0) :
    drazinInverse (antiTriangularLeftId E F) = antiTriangularLeftIdGroupInv E F := by
  have hFEF_op : op F * op E * drazinSpectralIdempotent (op F) = 0 := by
    rw [drazinSpectralIdempotent_op, ← op_mul, ← op_mul, ← mul_assoc, hFEF, op_zero]
  have hFE_pi_op : drazinSpectralIdempotent (op E) * drazinSpectralIdempotent (op F) = 0 := by
    rw [drazinSpectralIdempotent_op, drazinSpectralIdempotent_op, ← op_mul, hFE_pi, op_zero]
  have h1 : opTranspose (drazinInverse (antiTriangularLeftId E F)) =
      opTranspose (antiTriangularLeftIdGroupInv E F) := by
    rw [← drazinInverse_opTranspose, opTranspose_antiTriangularLeftId,
      opTranspose_antiTriangularLeftIdGroupInv,
      theorem_2_1_drazinInverse (isDrazinInvertible_op_iff.mpr hE)
        (isDrazinInvertible_op_mul_drazinSpectralIdempotent hEF) hFEF_op
        (isGroupInvertible_op_iff.mpr hF) hFE_pi_op]
  exact opTransposeRingEquiv.injective (congrArg op h1)
end Theorem23

end Papers.arxiv_2203_09086
