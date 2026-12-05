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
# Section 3 (Part 1): Block Operator Matrices with Identical Subblocks (Theorem 3.1)

This module formalizes Theorem 3.1 and its intermediate proof constructions from Section 3 of
Huanyin Chen and Marjan Sheibani, *"Group inverse for anti-triangular block operator matrices"*
(`arXiv:2203.09086v1`), studying the group invertibility and explicit group-inverse representation
of the $2 \times 2$ block operator matrix with identical off-diagonal subblocks
$$M = \begin{pmatrix} E & F \\ F & 0 \end{pmatrix}$$
under $F E F^{\pi} = 0$, where $E$ and $E F^{\pi}$ are Drazin invertible and $F$ is group
invertible:

1. **Verbatim Theorem 3.1 blocks and candidate matrix**: `thm31Gamma`, `thm31Delta`, `thm31Lambda`,
   `thm31Xi`, and `identicalSubblockGroupInvRight` matching lines 540–554 of `arXiv:2203.09086v1`.
2. **Auxiliary matrix $N = \begin{pmatrix} E & I \\ F^2 & 0 \end{pmatrix}$ and Cline
   factorization**: `thm31Alpha`, `thm31Beta`, `thm31GammaAux`, `thm31DeltaAux`, `thm31AuxMatrix`,
   `thm31AuxGroupInv`, the factorizations of $M$ and $M^2$ (lines 559–580), and the Cline product
   representation `antiTriangularRightId_mul_thm31AuxGroupInv_sq_mul_eq` (lines 752–861).
3. **Theorem 3.1** (`theorem_3_1`, `theorem_3_1_drazinInverse`): $M$ is group invertible if and
   only if $E E^{\pi} F^{\pi} = 0$, in which case
   `drazinInverse (identicalSubblockMatrix E F) = identicalSubblockGroupInvRight E F`.

Corollaries 3.2–3.4, Example 3.5, and the Banach-space bounded linear operator specializations are
developed in `Papers.«arxiv-2203.09086».IdenticalCorollaries`.
-/

@[expose] public section

namespace Papers.arxiv_2203_09086

open Matrix

/-! ### Theorem 3.1: Group Inverse of $\begin{pmatrix} E & F \\ F & 0 \end{pmatrix}$ Under
$F E F^{\pi} = 0$ -/

section Theorem31

variable {R : Type*} [Ring R]

/-- The $(0, 0)$ block $\Gamma$ of $M^{\#}$ in Theorem 3.1 (line 547 of `arXiv:2203.09086`):
$$\Gamma = (1 - E^{\pi} F^{\pi})(E^D F^{\pi} + E^{\pi} F^{\pi} E (F^{\#})^2) +
  E^{\pi} F^{\pi} E (F^{\#})^2.$$ -/
noncomputable def thm31Gamma (E F : R) : R :=
  (1 - drazinSpectralIdempotent E * drazinSpectralIdempotent F) *
    (drazinInverse E * drazinSpectralIdempotent F +
      drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2) +
  drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2

/-- The $(0, 1)$ block $\Delta$ of $M^{\#}$ in Theorem 3.1 (lines 548–549 of `arXiv:2203.09086`):
$$\Delta = (1 - E^{\pi} F^{\pi})(F^{\#} - E^{\pi} F^{\pi} E (F^{\#})^2 E F^{\#} -
  E^D F^{\pi} E F^{\#}) - E^{\pi} F^{\pi} E (F^{\#})^2 E F^{\#}.$$ -/
noncomputable def thm31Delta (E F : R) : R :=
  (1 - drazinSpectralIdempotent E * drazinSpectralIdempotent F) *
    (drazinInverse F -
      drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
        drazinInverse F ^ 2 * E * drazinInverse F -
      drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F) -
  drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
    drazinInverse F ^ 2 * E * drazinInverse F

/-- The $(1, 0)$ block $\Lambda$ of $M^{\#}$ in Theorem 3.1 (lines 550–551 of `arXiv:2203.09086`):
$$\Lambda = F (E^D F^{\pi} + E^{\pi} F^{\pi} E (F^{\#})^2)^2 + F^{\#} -
  F E^{\pi} F^{\pi} (E (F^{\#})^2)^2 - F E^D F^{\pi} E (F^{\#})^2.$$ -/
noncomputable def thm31Lambda (E F : R) : R :=
  F * (drazinInverse E * drazinSpectralIdempotent F +
    drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2) ^ 2 +
  drazinInverse F -
  F * drazinSpectralIdempotent E * drazinSpectralIdempotent F *
    (E * drazinInverse F ^ 2) ^ 2 -
  F * drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2

/-- The $(1, 1)$ block $\Xi$ of $M^{\#}$ in Theorem 3.1 (lines 552–554 of `arXiv:2203.09086`):
$$\Xi = (F E^D F^{\pi} + F E^{\pi} F^{\pi} E (F^{\#})^2)
  (F^{\#} - E^{\pi} F^{\pi} E (F^{\#})^2 E F^{\#} - E^D F^{\pi} E F^{\#}) -
  (F^{\#} - F E^{\pi} F^{\pi} E (F^{\#})^2 E (F^{\#})^2 - F E^D F^{\pi} E (F^{\#})^2)
  E F^{\#}.$$ -/
noncomputable def thm31Xi (E F : R) : R :=
  (F * drazinInverse E * drazinSpectralIdempotent F +
    F * drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2) *
  (drazinInverse F -
    drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
      drazinInverse F ^ 2 * E * drazinInverse F -
    drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F) -
  (drazinInverse F -
    F * drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
      drazinInverse F ^ 2 * E * drazinInverse F ^ 2 -
    F * drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2) *
  E * drazinInverse F

/-- The $2 \times 2$ block candidate group inverse
$M^{\#} = \begin{pmatrix} \Gamma & \Delta \\ \Lambda & \Xi \end{pmatrix}$ of
$M = \begin{pmatrix} E & F \\ F & 0 \end{pmatrix}$ in Theorem 3.1 (lines 540–554). -/
noncomputable def identicalSubblockGroupInvRight (E F : R) : Matrix (Fin 2) (Fin 2) R :=
  !![thm31Gamma E F, thm31Delta E F; thm31Lambda E F, thm31Xi E F]

theorem thm31Gamma_def (E F : R) : thm31Gamma E F =
    (1 - drazinSpectralIdempotent E * drazinSpectralIdempotent F) *
      (drazinInverse E * drazinSpectralIdempotent F +
        drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2) +
    drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2 := rfl

theorem thm31Delta_def (E F : R) : thm31Delta E F =
    (1 - drazinSpectralIdempotent E * drazinSpectralIdempotent F) *
      (drazinInverse F -
        drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
          drazinInverse F ^ 2 * E * drazinInverse F -
        drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F) -
    drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
      drazinInverse F ^ 2 * E * drazinInverse F := rfl

theorem thm31Lambda_def (E F : R) : thm31Lambda E F =
    F * (drazinInverse E * drazinSpectralIdempotent F +
      drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2) ^ 2 +
    drazinInverse F -
    F * drazinSpectralIdempotent E * drazinSpectralIdempotent F *
      (E * drazinInverse F ^ 2) ^ 2 -
    F * drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2 := rfl

theorem thm31Xi_def (E F : R) : thm31Xi E F =
    (F * drazinInverse E * drazinSpectralIdempotent F +
      F * drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2) *
    (drazinInverse F -
      drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
        drazinInverse F ^ 2 * E * drazinInverse F -
      drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F) -
    (drazinInverse F -
      F * drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
        drazinInverse F ^ 2 * E * drazinInverse F ^ 2 -
      F * drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2) *
    E * drazinInverse F := rfl

theorem identicalSubblockGroupInvRight_def (E F : R) :
    identicalSubblockGroupInvRight E F =
      !![thm31Gamma E F, thm31Delta E F; thm31Lambda E F, thm31Xi E F] := rfl

private theorem identicalSubblockMatrix_def (E F : R) :
    identicalSubblockMatrix E F = !![E, F; F, 0] := rfl

private theorem antiTriangularRightId_def (E F : R) :
    antiTriangularRightId E F = !![E, 1; F, 0] := rfl

/-- The $(0, 0)$ block $\alpha = E^D F^{\pi} + E^{\pi} F^{\pi} E (F^{\#})^2$ of $N^{\#}$ for
$N = \begin{pmatrix} E & I \\ F^2 & 0 \end{pmatrix}$ in the proof of Theorem 3.1 (line 707). -/
noncomputable def thm31Alpha (E F : R) : R :=
  drazinInverse E * drazinSpectralIdempotent F +
    drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2

/-- The $(0, 1)$ block
$\beta = (F^{\#})^2 + (E^D F^{\pi})^2 - E^{\pi} F^{\pi} E (F^{\#})^2 E (F^{\#})^2 -
  E^D F^{\pi} E (F^{\#})^2$ of $N^{\#}$ in the proof of Theorem 3.1 (line 708). -/
noncomputable def thm31Beta (E F : R) : R :=
  drazinInverse F ^ 2 + (drazinInverse E * drazinSpectralIdempotent F) ^ 2 -
    drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
      drazinInverse F ^ 2 * E * drazinInverse F ^ 2 -
    drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2

/-- The $(1, 0)$ block $\gamma = F F^{\#}$ of $N^{\#}$ in the proof of Theorem 3.1 (line 709). -/
noncomputable def thm31GammaAux (F : R) : R := F * drazinInverse F

/-- The $(1, 1)$ block $\delta = -F F^{\#} E (F^{\#})^2$ of $N^{\#}$ in Theorem 3.1 (line 710). -/
noncomputable def thm31DeltaAux (E F : R) : R := -(F * drazinInverse F * E * drazinInverse F ^ 2)

/-- The auxiliary matrix $N = \begin{pmatrix} E & I \\ F^2 & 0 \end{pmatrix}$ in the proof of
Theorem 3.1 (line 614). -/
def thm31AuxMatrix (E F : R) : Matrix (Fin 2) (Fin 2) R := antiTriangularRightId E (F ^ 2)

/-- The group inverse $N^{\#} = \begin{pmatrix} \alpha & \beta \\ \gamma & \delta \end{pmatrix}$ of
$N = \begin{pmatrix} E & I \\ F^2 & 0 \end{pmatrix}$ in Theorem 3.1 (lines 700–711). -/
noncomputable def thm31AuxGroupInv (E F : R) : Matrix (Fin 2) (Fin 2) R :=
  !![thm31Alpha E F, thm31Beta E F; thm31GammaAux F, thm31DeltaAux E F]

/-- Factorization $M = \begin{pmatrix} F^{\pi} E & F \\ F & 0 \end{pmatrix}
\begin{pmatrix} I & 0 \\ F^{\#} E & I \end{pmatrix}$ (lines 559–569 of `arXiv:2203.09086`). -/
theorem identicalSubblockMatrix_eq_mul_unit (E F : R) :
    identicalSubblockMatrix E F =
      !![drazinSpectralIdempotent F * E, F; F, 0] * !![1, 0; drazinInverse F * E, 1] := by
  rw [identicalSubblockMatrix_def, mul_eta_fin2, drazinSpectralIdempotent_def]
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> noncomm_ring

/-- Factorization $M^2 = \begin{pmatrix} E F^{\pi} E + F^2 & E F \\ 0 & F^2 \end{pmatrix}
\begin{pmatrix} I & 0 \\ F^{\#} E & I \end{pmatrix}$ when $F$ is group invertible
(lines 570–580 of `arXiv:2203.09086`). -/
theorem identicalSubblockMatrix_sq_eq_mul_unit {E F : R} (hF : IsGroupInvertible F) :
    identicalSubblockMatrix E F ^ 2 =
      !![E * drazinSpectralIdempotent F * E + F ^ 2, E * F; 0, F ^ 2] *
        !![1, 0; drazinInverse F * E, 1] := by
  have hF2 : F ^ 2 * (drazinInverse F * E) = F * E := by
    rw [← mul_assoc, sq_mul_drazinInverse_eq_self hF]
  rw [sq (identicalSubblockMatrix E F), identicalSubblockMatrix_def,
    mul_eta_fin2, mul_eta_fin2, drazinSpectralIdempotent_def]
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> dsimp
  · rw [sq F]; noncomm_ring
  · noncomm_ring
  · rw [hF2]; noncomm_ring
  · rw [sq F]; noncomm_ring

/-- **Theorem 3.1, $(1) \Rightarrow (2)$** (lines 557–610 of `arXiv:2203.09086`): if $E$ and
$E F^{\pi}$ are Drazin invertible, $F$ is group invertible, $F E F^{\pi} = 0$, and
$M = \begin{pmatrix} E & F \\ F & 0 \end{pmatrix}$ is group invertible, then
$E E^{\pi} F^{\pi} = 0$. -/
theorem theorem_3_1_imp {E F : R}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hF : IsGroupInvertible F) (hFEF : F * E * drazinSpectralIdempotent F = 0)
    (hM : IsGroupInvertible (identicalSubblockMatrix E F)) :
    E * drazinSpectralIdempotent E * drazinSpectralIdempotent F = 0 := by
  rcases hM with ⟨X, hX⟩
  have hXM2 : X * identicalSubblockMatrix E F ^ 2 = identicalSubblockMatrix E F := by
    simpa only [pow_one] using hX.mul_pow_succ_eq_pow le_rfl
  have hcancel : !![1, 0; drazinInverse F * E, 1] * !![1, 0; -(drazinInverse F * E), 1] =
      (1 : Matrix (Fin 2) (Fin 2) R) := by
    rw [mul_eta_fin2, one_eta_fin2]; refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> noncomm_ring
  have hred : X * !![E * drazinSpectralIdempotent F * E + F ^ 2, E * F; 0, F ^ 2] =
      !![drazinSpectralIdempotent F * E, F; F, 0] := by
    have h1 := congrArg (· * !![1, 0; -(drazinInverse F * E), 1]) hXM2
    rw [identicalSubblockMatrix_sq_eq_mul_unit hF, identicalSubblockMatrix_eq_mul_unit E F] at h1
    simpa only [mul_assoc, hcancel, mul_one] using h1
  have h00 : X 0 0 * (E * drazinSpectralIdempotent F * E + F ^ 2) =
      drazinSpectralIdempotent F * E := by
    have hentry := congrArg (fun A : Matrix (Fin 2) (Fin 2) R ↦ A 0 0) hred
    have hXeta : X = !![X 0 0, X 0 1; X 1 0, X 1 1] := matrix_fin2_ext rfl rfl rfl rfl
    conv_lhs at hentry => rw [hXeta, mul_eta_fin2]
    simpa using hentry
  have hF2pi : F ^ 2 * drazinSpectralIdempotent F = 0 := by
    rw [sq, mul_assoc, mul_drazinSpectralIdempotent_eq_zero hF, mul_zero]
  have hsq : E * drazinSpectralIdempotent F = X 0 0 * (E * drazinSpectralIdempotent F) ^ 2 := by
    have h1 := congrArg (· * drazinSpectralIdempotent F) h00
    calc E * drazinSpectralIdempotent F
        = drazinSpectralIdempotent F * E * drazinSpectralIdempotent F :=
          (drazinSpectralIdempotent_mul_mul_drazinSpectralIdempotent_eq hFEF).symm
      _ = X 0 0 * (E * drazinSpectralIdempotent F * E + F ^ 2) * drazinSpectralIdempotent F :=
          h1.symm
      _ = X 0 0 * ((E * drazinSpectralIdempotent F) * (E * drazinSpectralIdempotent F)) +
            X 0 0 * (F ^ 2 * drazinSpectralIdempotent F) := by noncomm_ring
      _ = X 0 0 * (E * drazinSpectralIdempotent F) ^ 2 := by rw [hF2pi, mul_zero, add_zero, sq]
  exact (isGroupInvertible_mul_drazinSpectralIdempotent_iff hE hEF hFEF).mp
    (isGroupInvertible_of_eq_mul_sq hEF hsq)

/-- Under $F E F^{\pi} = 0$ with $E, E F^{\pi}$ Drazin invertible,
$F^{\pi} E^{\pi} F^{\pi} = E^{\pi} F^{\pi}$. -/
theorem drazinSpectralIdempotent_mul_drazinSpectralIdempotent_mul_drazinSpectralIdempotent_eq
    {E F : R} (hE : IsDrazinInvertible E)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : F * E * drazinSpectralIdempotent F = 0) :
    drazinSpectralIdempotent F * drazinSpectralIdempotent E * drazinSpectralIdempotent F =
      drazinSpectralIdempotent E * drazinSpectralIdempotent F := by
  have h1 := drazinSpectralIdempotent_mul_drazinInverse_mul_drazinSpectralIdempotent_eq hE hEF hFEF
  have h2 := drazinSpectralIdempotent_mul_mul_drazinSpectralIdempotent_eq hFEF
  calc drazinSpectralIdempotent F * drazinSpectralIdempotent E * drazinSpectralIdempotent F
      = drazinSpectralIdempotent F * drazinSpectralIdempotent F -
          drazinSpectralIdempotent F * E * (drazinInverse E * drazinSpectralIdempotent F) := by
        rw [drazinSpectralIdempotent_def E]; noncomm_ring
    _ = drazinSpectralIdempotent F -
          (drazinSpectralIdempotent F * E * drazinSpectralIdempotent F) *
            (drazinInverse E * drazinSpectralIdempotent F) := by
        rw [(isIdempotentElem_drazinSpectralIdempotent F).eq]; conv_lhs => rw [← h1]
        noncomm_ring
    _ = drazinSpectralIdempotent E * drazinSpectralIdempotent F := by
        rw [h2, mul_drazinSpectralIdempotent_mul_drazinInverse_mul_drazinSpectralIdempotent_eq
          hE hEF hFEF, drazinSpectralIdempotent_def E]; noncomm_ring

/-- Under $F E F^{\pi} = 0$ with $E, E F^{\pi}$ Drazin invertible, $E^{\pi} F^{\pi}$ is idempotent:
$(E^{\pi} F^{\pi}) (E^{\pi} F^{\pi}) = E^{\pi} F^{\pi}$. -/
theorem isIdempotentElem_drazinSpectralIdempotent_mul_drazinSpectralIdempotent {E F : R}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : F * E * drazinSpectralIdempotent F = 0) :
    IsIdempotentElem (drazinSpectralIdempotent E * drazinSpectralIdempotent F) := by
  change (drazinSpectralIdempotent E * drazinSpectralIdempotent F) *
    (drazinSpectralIdempotent E * drazinSpectralIdempotent F) =
    drazinSpectralIdempotent E * drazinSpectralIdempotent F
  calc (drazinSpectralIdempotent E * drazinSpectralIdempotent F) *
        (drazinSpectralIdempotent E * drazinSpectralIdempotent F)
      = drazinSpectralIdempotent E *
          (drazinSpectralIdempotent F * drazinSpectralIdempotent E *
            drazinSpectralIdempotent F) := by simp only [mul_assoc]
    _ = drazinSpectralIdempotent E * drazinSpectralIdempotent F := by
        rw [drazinSpectralIdempotent_mul_drazinSpectralIdempotent_mul_drazinSpectralIdempotent_eq
          hE hEF hFEF, ← mul_assoc, (isIdempotentElem_drazinSpectralIdempotent E).eq]

/-- Under $F E F^{\pi} = 0$ with $E, E F^{\pi}$ Drazin invertible,
$(E^{\pi} F^{\pi}) (E^D F^{\pi}) = 0$. -/
theorem drazinSpectralIdempotent_mul_drazinSpectralIdempotent_mul_drazinInverse_eq_zero {E F : R}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : F * E * drazinSpectralIdempotent F = 0) :
    drazinSpectralIdempotent E * drazinSpectralIdempotent F *
      (drazinInverse E * drazinSpectralIdempotent F) = 0 := by
  calc drazinSpectralIdempotent E * drazinSpectralIdempotent F *
        (drazinInverse E * drazinSpectralIdempotent F)
      = drazinSpectralIdempotent E *
          (drazinSpectralIdempotent F * drazinInverse E * drazinSpectralIdempotent F) := by
        simp only [mul_assoc]
    _ = (drazinSpectralIdempotent E * drazinInverse E) * drazinSpectralIdempotent F := by
        rw [drazinSpectralIdempotent_mul_drazinInverse_mul_drazinSpectralIdempotent_eq hE hEF hFEF,
          ← mul_assoc]
    _ = 0 := by rw [drazinSpectralIdempotent_mul_drazinInverse, zero_mul]

/-- Under the hypotheses of Theorem 3.1, $\Gamma$ simplifies to
$\alpha = E^D F^{\pi} + E^{\pi} F^{\pi} E (F^{\#})^2$. -/
theorem thm31Gamma_eq_simplified {E F : R}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : F * E * drazinSpectralIdempotent F = 0) :
    thm31Gamma E F = drazinInverse E * drazinSpectralIdempotent F +
      drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2 := by
  have hp :=
    (isIdempotentElem_drazinSpectralIdempotent_mul_drazinSpectralIdempotent hE hEF hFEF).eq
  have hpA :=
    drazinSpectralIdempotent_mul_drazinSpectralIdempotent_mul_drazinInverse_eq_zero hE hEF hFEF
  have hring : thm31Gamma E F =
      drazinInverse E * drazinSpectralIdempotent F +
        drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2 -
        drazinSpectralIdempotent E * drazinSpectralIdempotent F *
          (drazinInverse E * drazinSpectralIdempotent F) -
        ((drazinSpectralIdempotent E * drazinSpectralIdempotent F) *
          (drazinSpectralIdempotent E * drazinSpectralIdempotent F) -
          drazinSpectralIdempotent E * drazinSpectralIdempotent F) *
          (E * drazinInverse F ^ 2) := by dsimp [thm31Gamma]; noncomm_ring
  rw [hring, hpA, hp, sub_self, zero_mul, sub_zero, sub_zero]

/-- Under the hypotheses of Theorem 3.1, $\Delta$ simplifies to
$F^{\#} - E^{\pi} F^{\pi} E (F^{\#})^2 E F^{\#} - E^D F^{\pi} E F^{\#}$. -/
theorem thm31Delta_eq_simplified {E F : R}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : F * E * drazinSpectralIdempotent F = 0) :
    thm31Delta E F =
      drazinInverse F - drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
        drazinInverse F ^ 2 * E * drazinInverse F -
        drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F := by
  have hp :=
    (isIdempotentElem_drazinSpectralIdempotent_mul_drazinSpectralIdempotent hE hEF hFEF).eq
  have hpA :=
    drazinSpectralIdempotent_mul_drazinSpectralIdempotent_mul_drazinInverse_eq_zero hE hEF hFEF
  have hpF : (drazinSpectralIdempotent E * drazinSpectralIdempotent F) * drazinInverse F = 0 := by
    rw [mul_assoc, drazinSpectralIdempotent_mul_drazinInverse, mul_zero]
  have hring : thm31Delta E F =
      drazinInverse F - drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
        drazinInverse F ^ 2 * E * drazinInverse F -
        drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F -
        (drazinSpectralIdempotent E * drazinSpectralIdempotent F) * drazinInverse F +
        ((drazinSpectralIdempotent E * drazinSpectralIdempotent F) *
          (drazinSpectralIdempotent E * drazinSpectralIdempotent F) -
          drazinSpectralIdempotent E * drazinSpectralIdempotent F) *
          (E * drazinInverse F ^ 2 * E * drazinInverse F) +
        (drazinSpectralIdempotent E * drazinSpectralIdempotent F *
          (drazinInverse E * drazinSpectralIdempotent F)) * (E * drazinInverse F) := by
    dsimp [thm31Delta]; noncomm_ring
  rw [hring, hpF, hp, sub_self, zero_mul, hpA, zero_mul, sub_zero, add_zero, add_zero]

/-- Under the hypotheses of Theorem 3.1, $\Lambda$ simplifies to $F^{\#}$. -/
theorem thm31Lambda_eq_simplified {E F : R}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hF : IsGroupInvertible F) (hFEF : F * E * drazinSpectralIdempotent F = 0) :
    thm31Lambda E F = drazinInverse F := by
  have h1 := mul_drazinInverse_mul_drazinSpectralIdempotent_eq_zero hF hE hEF hFEF
  have h2 := mul_drazinSpectralIdempotent_mul_drazinSpectralIdempotent_eq_zero hF hE hEF hFEF
  dsimp [thm31Lambda]
  have hsum : F * (drazinInverse E * drazinSpectralIdempotent F +
      drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2) = 0 := by
    calc F * (drazinInverse E * drazinSpectralIdempotent F +
          drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2)
        = (F * drazinInverse E * drazinSpectralIdempotent F) +
            (F * drazinSpectralIdempotent E * drazinSpectralIdempotent F) *
              (E * drazinInverse F ^ 2) := by noncomm_ring
      _ = 0 := by rw [h1, h2, zero_mul, add_zero]
  rw [sq (drazinInverse E * drazinSpectralIdempotent F + _), ← mul_assoc F, hsum, zero_mul,
    zero_add, h2, zero_mul, sub_zero, h1, zero_mul, zero_mul, sub_zero]

/-- Under the hypotheses of Theorem 3.1, $\Xi$ simplifies to $-F^{\#} E F^{\#}$. -/
theorem thm31Xi_eq_simplified {E F : R}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hF : IsGroupInvertible F) (hFEF : F * E * drazinSpectralIdempotent F = 0) :
    thm31Xi E F = -(drazinInverse F * E * drazinInverse F) := by
  have h1 := mul_drazinInverse_mul_drazinSpectralIdempotent_eq_zero hF hE hEF hFEF
  have h2 := mul_drazinSpectralIdempotent_mul_drazinSpectralIdempotent_eq_zero hF hE hEF hFEF
  dsimp [thm31Xi]; rw [h1, h2]; noncomm_ring

/-- Cline factorization $M = \begin{pmatrix} E & I \\ F & 0 \end{pmatrix}
\begin{pmatrix} I & 0 \\ 0 & F \end{pmatrix}$ in Theorem 3.1 (lines 752–761). -/
theorem identicalSubblockMatrix_eq_antiTriangularRightId_mul (E F : R) :
    identicalSubblockMatrix E F = antiTriangularRightId E F * !![1, 0; 0, F] := by
  rw [identicalSubblockMatrix_def, antiTriangularRightId_def, mul_eta_fin2]
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> noncomm_ring

/-- Cline factorization $N = \begin{pmatrix} I & 0 \\ 0 & F \end{pmatrix}
\begin{pmatrix} E & I \\ F & 0 \end{pmatrix}$ in Theorem 3.1 (lines 763–773). -/
theorem thm31AuxMatrix_eq_mul_antiTriangularRightId (E F : R) :
    thm31AuxMatrix E F = !![1, 0; 0, F] * antiTriangularRightId E F := by
  dsimp [thm31AuxMatrix]
  rw [antiTriangularRightId_def, antiTriangularRightId_def, mul_eta_fin2, sq]
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> noncomm_ring

/-- Cline product representation of `identicalSubblockGroupInvRight E F` from the auxiliary matrix
group inverse `thm31AuxGroupInv E F` (lines 822–861 of `arXiv:2203.09086`):
$$\begin{pmatrix} E & I \\ F & 0 \end{pmatrix} (N^{\#})^2
  \begin{pmatrix} I & 0 \\ 0 & F \end{pmatrix} =
  \begin{pmatrix} \Gamma & \Delta \\ \Lambda & \Xi \end{pmatrix}.$$ -/
theorem antiTriangularRightId_mul_thm31AuxGroupInv_sq_mul_eq {E F : R}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hF : IsGroupInvertible F) (hFEF : F * E * drazinSpectralIdempotent F = 0)
    (hEE_pi : E * drazinSpectralIdempotent E * drazinSpectralIdempotent F = 0) :
    antiTriangularRightId E F * thm31AuxGroupInv E F ^ 2 * !![1, 0; 0, F] =
      identicalSubblockGroupInvRight E F := by
  have hpiF : drazinSpectralIdempotent F * F = 0 := drazinSpectralIdempotent_mul_eq_zero hF
  have hFsq : drazinInverse F ^ 2 * F = drazinInverse F := (drazinInverse_eq_sq_mul F).symm
  have hFFsq : F * drazinInverse F ^ 2 = drazinInverse F := (drazinInverse_eq_mul_sq F).symm
  have hEalpha : E * thm31Alpha E F + thm31GammaAux F =
      1 - drazinSpectralIdempotent E * drazinSpectralIdempotent F := by
    have h1 : E * thm31Alpha E F + thm31GammaAux F =
        (E * drazinInverse E) * drazinSpectralIdempotent F +
          (E * drazinSpectralIdempotent E * drazinSpectralIdempotent F) *
            (E * drazinInverse F ^ 2) + F * drazinInverse F := by
      dsimp [thm31Alpha, thm31GammaAux]; noncomm_ring
    rw [h1, ← one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse E,
      ← one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse F, hEE_pi, zero_mul, add_zero]
    noncomm_ring
  have hEED : E * (drazinInverse E * drazinSpectralIdempotent F) ^ 2 =
      drazinInverse E * drazinSpectralIdempotent F := by
    calc E * (drazinInverse E * drazinSpectralIdempotent F) ^ 2
        = (E * drazinInverse E) *
            (drazinSpectralIdempotent F * drazinInverse E * drazinSpectralIdempotent F) := by
          rw [sq]; simp only [mul_assoc]
      _ = (E * drazinInverse E ^ 2) * drazinSpectralIdempotent F := by
          rw [drazinSpectralIdempotent_mul_drazinInverse_mul_drazinSpectralIdempotent_eq
            hE hEF hFEF, sq]; simp only [mul_assoc]
      _ = drazinInverse E * drazinSpectralIdempotent F := by rw [← drazinInverse_eq_mul_sq E]
  have hEbeta : E * thm31Beta E F + thm31DeltaAux E F =
      drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2 +
        drazinInverse E * drazinSpectralIdempotent F := by
    have h1 : E * thm31Beta E F + thm31DeltaAux E F =
        (1 - F * drazinInverse F) * E * drazinInverse F ^ 2 +
          E * (drazinInverse E * drazinSpectralIdempotent F) ^ 2 -
          (E * drazinSpectralIdempotent E * drazinSpectralIdempotent F) *
            (E * drazinInverse F ^ 2 * E * drazinInverse F ^ 2) -
          (E * drazinInverse E) * drazinSpectralIdempotent F * E * drazinInverse F ^ 2 := by
      dsimp [thm31Beta, thm31DeltaAux]; noncomm_ring
    rw [h1, ← drazinSpectralIdempotent_def F, hEED, hEE_pi, zero_mul, sub_zero,
      ← one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse E]; noncomm_ring
  have hFsq_gamma : drazinInverse F ^ 2 * thm31GammaAux F = drazinInverse F ^ 2 := by
    dsimp [thm31GammaAux]; rw [← mul_assoc, hFsq, ← sq]
  have hED_gamma : (drazinInverse E * drazinSpectralIdempotent F) * thm31GammaAux F = 0 := by
    dsimp [thm31GammaAux]
    rw [mul_assoc (drazinInverse E), ← mul_assoc (drazinSpectralIdempotent F), hpiF, zero_mul,
      mul_zero]
  have hbeta_ring (X : R) : thm31Beta E F * X =
      drazinInverse F ^ 2 * X + (drazinInverse E * drazinSpectralIdempotent F) ^ 2 * X -
        drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
          drazinInverse F ^ 2 * E * (drazinInverse F ^ 2 * X) -
        drazinInverse E * drazinSpectralIdempotent F * E * (drazinInverse F ^ 2 * X) := by
    dsimp [thm31Beta]; noncomm_ring
  have hbeta_F : thm31Beta E F * F =
      drazinInverse F - drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
        drazinInverse F ^ 2 * E * drazinInverse F -
        drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F := by
    have hED2_F : (drazinInverse E * drazinSpectralIdempotent F) ^ 2 * F = 0 := by
      calc (drazinInverse E * drazinSpectralIdempotent F) ^ 2 * F
          = drazinInverse E * drazinSpectralIdempotent F * drazinInverse E *
              (drazinSpectralIdempotent F * F) := by rw [sq]; simp only [mul_assoc]
        _ = 0 := by rw [hpiF, mul_zero]
    rw [hbeta_ring F, hFsq, hED2_F, add_zero]
  have hbeta_gamma : thm31Beta E F * thm31GammaAux F =
      drazinInverse F ^ 2 - drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
        drazinInverse F ^ 2 * E * drazinInverse F ^ 2 -
        drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2 := by
    have hED2_g : (drazinInverse E * drazinSpectralIdempotent F) ^ 2 * thm31GammaAux F = 0 := by
      rw [sq, mul_assoc, hED_gamma, mul_zero]
    rw [hbeta_ring (thm31GammaAux F), hFsq_gamma, hED2_g, add_zero]
  have hdelta_F : thm31DeltaAux E F * F = -(thm31GammaAux F * E * drazinInverse F) := by
    dsimp [thm31DeltaAux, thm31GammaAux]; rw [neg_mul, mul_assoc (F * drazinInverse F * E), hFsq]
  have hassoc : antiTriangularRightId E F * thm31AuxGroupInv E F ^ 2 * !![1, 0; 0, F] =
      (antiTriangularRightId E F * thm31AuxGroupInv E F) *
        (thm31AuxGroupInv E F * !![1, 0; 0, F]) := by rw [sq]; simp only [mul_assoc]
  have hL : antiTriangularRightId E F * thm31AuxGroupInv E F =
      !![E * thm31Alpha E F + thm31GammaAux F, E * thm31Beta E F + thm31DeltaAux E F;
         F * thm31Alpha E F, F * thm31Beta E F] := by
    rw [antiTriangularRightId_def]; dsimp [thm31AuxGroupInv]; rw [mul_eta_fin2]
    refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> noncomm_ring
  have hR : thm31AuxGroupInv E F * !![1, 0; 0, F] =
      !![thm31Alpha E F, thm31Beta E F * F; thm31GammaAux F, thm31DeltaAux E F * F] := by
    dsimp [thm31AuxGroupInv]; rw [mul_eta_fin2]
    refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> noncomm_ring
  rw [hassoc, hL, hR, mul_eta_fin2]; dsimp [identicalSubblockGroupInvRight]
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> dsimp
  · rw [hEalpha, hEbeta]
    have h1 : (1 - drazinSpectralIdempotent E * drazinSpectralIdempotent F) * thm31Alpha E F +
        (drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2 +
          drazinInverse E * drazinSpectralIdempotent F) * thm31GammaAux F =
        (1 - drazinSpectralIdempotent E * drazinSpectralIdempotent F) * thm31Alpha E F +
          drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
            (drazinInverse F ^ 2 * thm31GammaAux F) +
          (drazinInverse E * drazinSpectralIdempotent F) * thm31GammaAux F := by noncomm_ring
    rw [h1, hFsq_gamma, hED_gamma, add_zero]; rfl
  · rw [hEalpha, hEbeta, hdelta_F]
    have h1 : (1 - drazinSpectralIdempotent E * drazinSpectralIdempotent F) * (thm31Beta E F * F) +
        (drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2 +
          drazinInverse E * drazinSpectralIdempotent F) *
          -(thm31GammaAux F * E * drazinInverse F) =
        (1 - drazinSpectralIdempotent E * drazinSpectralIdempotent F) * (thm31Beta E F * F) -
          drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
            (drazinInverse F ^ 2 * thm31GammaAux F) * E * drazinInverse F -
          ((drazinInverse E * drazinSpectralIdempotent F) * thm31GammaAux F) *
            (E * drazinInverse F) := by noncomm_ring
    rw [h1, hbeta_F, hFsq_gamma, hED_gamma, zero_mul, sub_zero]; rfl
  · rw [mul_assoc F (thm31Alpha E F), ← sq (thm31Alpha E F), mul_assoc F (thm31Beta E F),
      hbeta_gamma]
    have h1 : F * thm31Alpha E F ^ 2 +
        F * (drazinInverse F ^ 2 - drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
          drazinInverse F ^ 2 * E * drazinInverse F ^ 2 -
          drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2) =
        F * thm31Alpha E F ^ 2 + F * drazinInverse F ^ 2 -
          F * drazinSpectralIdempotent E * drazinSpectralIdempotent F *
            (E * drazinInverse F ^ 2) ^ 2 -
          F * drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2 := by
      rw [sq (E * drazinInverse F ^ 2)]; noncomm_ring
    rw [h1, hFFsq]; rfl
  · rw [hdelta_F]
    have h1 : F * thm31Alpha E F * (thm31Beta E F * F) +
        F * thm31Beta E F * -(thm31GammaAux F * E * drazinInverse F) =
        (F * thm31Alpha E F) * (thm31Beta E F * F) -
          F * (thm31Beta E F * thm31GammaAux F) * E * drazinInverse F := by noncomm_ring
    rw [h1, hbeta_gamma, hbeta_F]
    have h2 : (F * thm31Alpha E F) *
        (drazinInverse F - drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
          drazinInverse F ^ 2 * E * drazinInverse F -
          drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F) -
        F * (drazinInverse F ^ 2 - drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
          drazinInverse F ^ 2 * E * drazinInverse F ^ 2 -
          drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2) *
          E * drazinInverse F =
        (F * thm31Alpha E F) *
          (drazinInverse F - drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
            drazinInverse F ^ 2 * E * drazinInverse F -
            drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F) -
          (F * drazinInverse F ^ 2 -
            F * drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
              drazinInverse F ^ 2 * E * drazinInverse F ^ 2 -
            F * drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2) *
            E * drazinInverse F := by noncomm_ring
    rw [h2, hFFsq]; dsimp [thm31Alpha, thm31Xi]; noncomm_ring

/-- Product formula $M X = \begin{pmatrix} 1 - E^{\pi} F^{\pi} & E^{\pi} F^{\pi} E F^{\#} \\
0 & F F^{\#} \end{pmatrix}$ for $M = \begin{pmatrix} E & F \\ F & 0 \end{pmatrix}$ and
$X = \text{identicalSubblockGroupInvRight } E F$ under the hypotheses of Theorem 3.1. -/
theorem identicalSubblockMatrix_mul_groupInvRight {E F : R}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hF : IsGroupInvertible F) (hFEF : F * E * drazinSpectralIdempotent F = 0)
    (hEE_pi : E * drazinSpectralIdempotent E * drazinSpectralIdempotent F = 0) :
    identicalSubblockMatrix E F * identicalSubblockGroupInvRight E F =
      !![1 - drazinSpectralIdempotent E * drazinSpectralIdempotent F,
         drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F;
         0, F * drazinInverse F] := by
  have hFE_D := mul_drazinInverse_mul_drazinSpectralIdempotent_eq_zero hF hE hEF hFEF
  have hFE_pi := mul_drazinSpectralIdempotent_mul_drazinSpectralIdempotent_eq_zero hF hE hEF hFEF
  rw [identicalSubblockMatrix_def]; dsimp [identicalSubblockGroupInvRight]
  rw [thm31Gamma_eq_simplified hE hEF hFEF, thm31Delta_eq_simplified hE hEF hFEF,
    thm31Lambda_eq_simplified hE hEF hF hFEF, thm31Xi_eq_simplified hE hEF hF hFEF, mul_eta_fin2]
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> dsimp
  · have h1 : E * (drazinInverse E * drazinSpectralIdempotent F +
        drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2) +
        F * drazinInverse F =
        (E * drazinInverse E) * drazinSpectralIdempotent F +
          (E * drazinSpectralIdempotent E * drazinSpectralIdempotent F) *
            (E * drazinInverse F ^ 2) + F * drazinInverse F := by noncomm_ring
    rw [h1, ← one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse E,
      ← one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse F, hEE_pi, zero_mul, add_zero]
    noncomm_ring
  · have h1 : E * (drazinInverse F - drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
        drazinInverse F ^ 2 * E * drazinInverse F -
        drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F) +
        F * -(drazinInverse F * E * drazinInverse F) =
        (1 - F * drazinInverse F) * E * drazinInverse F -
          (E * drazinSpectralIdempotent E * drazinSpectralIdempotent F) *
            (E * drazinInverse F ^ 2 * E * drazinInverse F) -
          (E * drazinInverse E) * drazinSpectralIdempotent F * E * drazinInverse F := by
      noncomm_ring
    rw [h1, ← drazinSpectralIdempotent_def F, hEE_pi, zero_mul, sub_zero,
      ← one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse E]; noncomm_ring
  · have h1 : F * (drazinInverse E * drazinSpectralIdempotent F +
        drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2) +
        0 * drazinInverse F =
        (F * drazinInverse E * drazinSpectralIdempotent F) +
          (F * drazinSpectralIdempotent E * drazinSpectralIdempotent F) *
            (E * drazinInverse F ^ 2) := by noncomm_ring
    rw [h1, hFE_D, hFE_pi, zero_mul, add_zero]
  · have h1 : F * (drazinInverse F - drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
        drazinInverse F ^ 2 * E * drazinInverse F -
        drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F) +
        0 * -(drazinInverse F * E * drazinInverse F) =
        F * drazinInverse F -
          (F * drazinSpectralIdempotent E * drazinSpectralIdempotent F) *
            (E * drazinInverse F ^ 2 * E * drazinInverse F) -
          (F * drazinInverse E * drazinSpectralIdempotent F) * (E * drazinInverse F) := by
      noncomm_ring
    rw [h1, hFE_pi, hFE_D, zero_mul, zero_mul, sub_zero, sub_zero]

/-- Commuted product formula $X M = \begin{pmatrix} 1 - E^{\pi} F^{\pi} &
E^{\pi} F^{\pi} E F^{\#} \\ 0 & F F^{\#} \end{pmatrix}$ under the hypotheses of Theorem 3.1. -/
theorem groupInvRight_mul_identicalSubblockMatrix {E F : R}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hF : IsGroupInvertible F) (hFEF : F * E * drazinSpectralIdempotent F = 0) :
    identicalSubblockGroupInvRight E F * identicalSubblockMatrix E F =
      !![1 - drazinSpectralIdempotent E * drazinSpectralIdempotent F,
         drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F;
         0, F * drazinInverse F] := by
  have hpiF : drazinSpectralIdempotent F * F = 0 := drazinSpectralIdempotent_mul_eq_zero hF
  have hFsq : drazinInverse F ^ 2 * F = drazinInverse F := (drazinInverse_eq_sq_mul F).symm
  have hF_DE_pi : drazinInverse F * E * drazinSpectralIdempotent F = 0 :=
    drazinInverse_mul_mul_drazinSpectralIdempotent_eq_zero hFEF
  have hpiEpi : drazinSpectralIdempotent F * E * drazinSpectralIdempotent F =
      E * drazinSpectralIdempotent F :=
    drazinSpectralIdempotent_mul_mul_drazinSpectralIdempotent_eq hFEF
  have hFF : drazinInverse F * F = 1 - drazinSpectralIdempotent F := by
    rw [(commute_drazinInverse F).symm.eq, ← one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse]
  rw [identicalSubblockMatrix_def]; dsimp [identicalSubblockGroupInvRight]
  rw [thm31Gamma_eq_simplified hE hEF hFEF, thm31Delta_eq_simplified hE hEF hFEF,
    thm31Lambda_eq_simplified hE hEF hF hFEF, thm31Xi_eq_simplified hE hEF hF hFEF, mul_eta_fin2]
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> dsimp
  · have h1 : (drazinInverse E * drazinSpectralIdempotent F +
        drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2) * E +
        (drazinInverse F - drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
          drazinInverse F ^ 2 * E * drazinInverse F -
          drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F) * F =
        (drazinInverse F * F) +
          drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F *
            (drazinInverse F * E * (1 - drazinInverse F * F)) +
          drazinInverse E * (drazinSpectralIdempotent F * E * (1 - drazinInverse F * F)) := by
      rw [sq (drazinInverse F)]; noncomm_ring
    rw [h1, hFF, sub_sub_cancel, hF_DE_pi, mul_zero, add_zero, hpiEpi, ← mul_assoc,
      (commute_drazinInverse E).symm.eq, ← one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse E]
    noncomm_ring
  · have h1 : (drazinInverse E * drazinSpectralIdempotent F +
        drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F ^ 2) * F +
        (drazinInverse F - drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
          drazinInverse F ^ 2 * E * drazinInverse F -
          drazinInverse E * drazinSpectralIdempotent F * E * drazinInverse F) * 0 =
        drazinInverse E * (drazinSpectralIdempotent F * F) +
          drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
            (drazinInverse F ^ 2 * F) := by noncomm_ring
    rw [h1, hpiF, mul_zero, zero_add, hFsq]
  · calc drazinInverse F * E + -(drazinInverse F * E * drazinInverse F) * F
        = drazinInverse F * E - drazinInverse F * E * (drazinInverse F * F) := by noncomm_ring
      _ = drazinInverse F * E * drazinSpectralIdempotent F := by rw [hFF]; noncomm_ring
      _ = 0 := hF_DE_pi
  · rw [mul_zero, add_zero, (commute_drazinInverse F).symm.eq]

/-- **Theorem 3.1, $(2) \Rightarrow (1)$ and explicit group inverse** (lines 612–862 of
`arXiv:2203.09086`): if $E$ and $E F^{\pi}$ are Drazin invertible, $F$ is group invertible,
$F E F^{\pi} = 0$, and $E E^{\pi} F^{\pi} = 0$, then `identicalSubblockGroupInvRight E F` is a
Drazin inverse of `identicalSubblockMatrix E F` of index $1$. -/
theorem isDrazinInverseOf_identicalSubblockGroupInvRight {E F : R}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hF : IsGroupInvertible F) (hFEF : F * E * drazinSpectralIdempotent F = 0)
    (hEE_pi : E * drazinSpectralIdempotent E * drazinSpectralIdempotent F = 0) :
    IsDrazinInverseOf (identicalSubblockMatrix E F) (identicalSubblockGroupInvRight E F) 1 := by
  have hMX := identicalSubblockMatrix_mul_groupInvRight hE hEF hF hFEF hEE_pi
  have hXM := groupInvRight_mul_identicalSubblockMatrix hE hEF hF hFEF
  have hcomm : Commute (identicalSubblockMatrix E F) (identicalSubblockGroupInvRight E F) :=
    hMX.trans hXM.symm
  have hpiF : drazinSpectralIdempotent F * F = 0 := drazinSpectralIdempotent_mul_eq_zero hF
  have hpiEpi : drazinSpectralIdempotent F * E * drazinSpectralIdempotent F =
      E * drazinSpectralIdempotent F :=
    drazinSpectralIdempotent_mul_mul_drazinSpectralIdempotent_eq hFEF
  have hFF : drazinInverse F * F = 1 - drazinSpectralIdempotent F := by
    rw [(commute_drazinInverse F).symm.eq,
      ← one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse]
  refine ⟨hcomm, ?_, ?_⟩
  · rw [hXM]; dsimp [identicalSubblockGroupInvRight]; rw [mul_eta_fin2]
    refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> dsimp
    · rw [thm31Lambda_eq_simplified hE hEF hF hFEF, mul_assoc _ (drazinInverse F), ← sq]
      conv_lhs => rw [thm31Gamma_eq_simplified hE hEF hFEF]
      rfl
    · rw [thm31Xi_eq_simplified hE hEF hF hFEF]
      have h1 : (1 - drazinSpectralIdempotent E * drazinSpectralIdempotent F) * thm31Delta E F +
          drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F *
            -(drazinInverse F * E * drazinInverse F) =
          (1 - drazinSpectralIdempotent E * drazinSpectralIdempotent F) * thm31Delta E F -
            drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
              drazinInverse F ^ 2 * E * drazinInverse F := by
        rw [sq (drazinInverse F)]; noncomm_ring
      rw [h1]
      conv_lhs => rw [thm31Delta_eq_simplified hE hEF hFEF]
      rfl
    · rw [thm31Lambda_eq_simplified hE hEF hF hFEF, zero_mul, zero_add,
        (commute_drazinInverse F).eq, drazinInverse_mul_self]
    · rw [thm31Xi_eq_simplified hE hEF hF hFEF, zero_mul, zero_add]
      calc F * drazinInverse F * -(drazinInverse F * E * drazinInverse F)
          = -((F * drazinInverse F * drazinInverse F) * E * drazinInverse F) := by noncomm_ring
        _ = -(drazinInverse F * E * drazinInverse F) := by
            rw [(commute_drazinInverse F).eq, drazinInverse_mul_self]
  · rw [pow_one, hMX, identicalSubblockMatrix_def, mul_eta_fin2]
    refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> dsimp
    · calc (1 - drazinSpectralIdempotent E * drazinSpectralIdempotent F) * E +
            drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F * F
          = (1 - drazinSpectralIdempotent E * drazinSpectralIdempotent F) * E +
              drazinSpectralIdempotent E * drazinSpectralIdempotent F * E *
                (drazinInverse F * F) := by noncomm_ring
        _ = E - drazinSpectralIdempotent E *
              (drazinSpectralIdempotent F * E * drazinSpectralIdempotent F) := by
            rw [hFF]; noncomm_ring
        _ = E - E * drazinSpectralIdempotent E * drazinSpectralIdempotent F := by
            rw [hpiEpi, ← mul_assoc, (commute_drazinSpectralIdempotent E).eq]
        _ = E := by rw [hEE_pi, sub_zero]
    · calc (1 - drazinSpectralIdempotent E * drazinSpectralIdempotent F) * F +
            drazinSpectralIdempotent E * drazinSpectralIdempotent F * E * drazinInverse F * 0
          = F - drazinSpectralIdempotent E * (drazinSpectralIdempotent F * F) := by noncomm_ring
        _ = F := by rw [hpiF, mul_zero, sub_zero]
    · rw [zero_mul, zero_add, mul_drazinInverse_mul_eq_self hF]
    · noncomm_ring

/-- **Theorem 3.1** of `arXiv:2203.09086` (lines 529–539): if $E$ and $E F^{\pi}$ are Drazin
invertible, $F$ is group invertible, and $F E F^{\pi} = 0$, then
$M = \begin{pmatrix} E & F \\ F & 0 \end{pmatrix}$ is group invertible if and only if
$E E^{\pi} F^{\pi} = 0$. -/
theorem theorem_3_1 {E F : R}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hF : IsGroupInvertible F) (hFEF : F * E * drazinSpectralIdempotent F = 0) :
    IsGroupInvertible (identicalSubblockMatrix E F) ↔
      E * drazinSpectralIdempotent E * drazinSpectralIdempotent F = 0 :=
  ⟨theorem_3_1_imp hE hEF hF hFEF,
   fun hEE_pi ↦ ⟨identicalSubblockGroupInvRight E F,
     isDrazinInverseOf_identicalSubblockGroupInvRight hE hEF hF hFEF hEE_pi⟩⟩

/-- **Theorem 3.1 (Explicit group-inverse representation, lines 540–555 of `arXiv:2203.09086`)**:
under the hypotheses of Theorem 3.1 and $E E^{\pi} F^{\pi} = 0$,
`drazinInverse (identicalSubblockMatrix E F) = identicalSubblockGroupInvRight E F`. -/
theorem theorem_3_1_drazinInverse {E F : R}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hF : IsGroupInvertible F) (hFEF : F * E * drazinSpectralIdempotent F = 0)
    (hEE_pi : E * drazinSpectralIdempotent E * drazinSpectralIdempotent F = 0) :
    drazinInverse (identicalSubblockMatrix E F) = identicalSubblockGroupInvRight E F :=
  (isDrazinInverseOf_identicalSubblockGroupInvRight hE hEF hF hFEF hEE_pi).eq_drazinInverse.symm

end Theorem31

end Papers.arxiv_2203_09086
