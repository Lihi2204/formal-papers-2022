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
public import Papers.arxiv_2203_09086.IdenticalSubblocks

/-!
# Section 3 (Part 2): Corollaries 3.2–3.4, Example 3.5, and Banach-Space Operators

This module formalizes Corollaries 3.2, 3.3, and 3.4, Example 3.5, and the Banach-space bounded
linear operator specializations of Section 3 of Huanyin Chen and Marjan Sheibani,
*"Group inverse for anti-triangular block operator matrices"* (`arXiv:2203.09086v1`):

1. **Corollary 3.2** (`corollary_3_2`, `corollary_3_2_drazinInverse`): dual characterization of the
   group inverse of $M = \begin{pmatrix} E & F \\ F & 0 \end{pmatrix}$ under $F^{\pi} E F = 0$ via
   opposite-ring transpose (`opTranspose`), establishing
   `IsGroupInvertible (identicalSubblockMatrix E F) ↔
   drazinSpectralIdempotent F * drazinSpectralIdempotent E * E = 0` and the block-transposed
   group-inverse formula `!![cor32Gamma E F, cor32Lambda E F; cor32Delta E F, cor32Xi E F]`.
2. **Corollaries 3.3 and 3.4** (`corollary_3_3_isGroupInvertible`,
   `corollary_3_3_drazinInverse_of_left`, `corollary_3_3_drazinInverse_of_right`,
   `corollary_3_4_smul_isGroupInvertible`, `corollary_3_4_sq_isGroupInvertible`,
   `corollary_3_4_right_smul_isGroupInvertible`, `corollary_3_4_right_sq_isGroupInvertible`, and
   the explicit $2 \times 2$ matrix counterexample `corollary_3_3_formula_counterexample`).
3. **Example 3.5** (`example_3_5_drazinInverse`): complete verification for
   $E = \begin{pmatrix} 1 & 2 \\ 0 & -1 \end{pmatrix}$ and
   $F = \begin{pmatrix} i & i \\ 0 & 0 \end{pmatrix}$ in $M_2(\mathbb{C})$.
4. **Banach-space bounded linear operator specializations** (`theorem_3_1_banach_operator`,
   `corollary_3_2_banach_operator`, `corollary_3_3_banach_operator`) on
   $X \to_L[\mathbb{k}] X$ and $(X \times X) \to_L[\mathbb{k}] (X \times X)$.
-/

@[expose] public section

namespace Papers.arxiv_2203_09086

open Matrix MulOpposite

/-! ### 1. Corollary 3.2: Group Inverse of $\begin{pmatrix} E & F \\ F & 0 \end{pmatrix}$ Under
$F^{\pi} E F = 0$ -/

section Corollary32

variable {R : Type*} [Ring R]

/-- The block $\Gamma$ in Corollary 3.2 (line 881 of `arXiv:2203.09086`):
$$\Gamma = (F^{\pi} E^D + (F^{\#})^2 E F^{\pi} E^{\pi})(1 - F^{\pi} E^{\pi}) +
  (F^{\#})^2 E F^{\pi} E^{\pi}.$$ -/
noncomputable def cor32Gamma (E F : R) : R :=
  (drazinSpectralIdempotent F * drazinInverse E +
    drazinInverse F ^ 2 * E * drazinSpectralIdempotent F * drazinSpectralIdempotent E) *
  (1 - drazinSpectralIdempotent F * drazinSpectralIdempotent E) +
  drazinInverse F ^ 2 * E * drazinSpectralIdempotent F * drazinSpectralIdempotent E

/-- The block $\Delta$ in Corollary 3.2 (lines 882–883 of `arXiv:2203.09086`), which is the
opposite-ring dual of `thm31Delta`:
$$\Delta = (F^{\#} - F^{\#} E (F^{\#})^2 E F^{\pi} E^{\pi} - F^{\#} E F^{\pi} E^D)
  (1 - F^{\pi} E^{\pi}) - F^{\#} E (F^{\#})^2 E F^{\pi} E^{\pi}.$$ -/
noncomputable def cor32Delta (E F : R) : R :=
  (drazinInverse F -
    drazinInverse F * E * drazinInverse F ^ 2 * E *
      drazinSpectralIdempotent F * drazinSpectralIdempotent E -
    drazinInverse F * E * drazinSpectralIdempotent F * drazinInverse E) *
  (1 - drazinSpectralIdempotent F * drazinSpectralIdempotent E) -
  drazinInverse F * E * drazinInverse F ^ 2 * E *
    drazinSpectralIdempotent F * drazinSpectralIdempotent E

/-- The block $\Lambda$ in Corollary 3.2 (lines 884–885 of `arXiv:2203.09086`), which is the
opposite-ring dual of `thm31Lambda`:
$$\Lambda = (F^{\pi} E^D + (F^{\#})^2 E F^{\pi} E^{\pi})^2 F + F^{\#} -
  ((F^{\#})^2 E)^2 F^{\pi} E^{\pi} F - (F^{\#})^2 E F^{\pi} E^D F.$$ -/
noncomputable def cor32Lambda (E F : R) : R :=
  (drazinSpectralIdempotent F * drazinInverse E +
    drazinInverse F ^ 2 * E * drazinSpectralIdempotent F * drazinSpectralIdempotent E) ^ 2 * F +
  drazinInverse F -
  (drazinInverse F ^ 2 * E) ^ 2 * drazinSpectralIdempotent F * drazinSpectralIdempotent E * F -
  drazinInverse F ^ 2 * E * drazinSpectralIdempotent F * drazinInverse E * F

/-- The block $\Xi$ in Corollary 3.2 (lines 886–888 of `arXiv:2203.09086`):
$$\Xi = (F^{\#} - F^{\#} E (F^{\#})^2 E F^{\pi} E^{\pi} - F^{\#} E F^{\pi} E^D)
  (F^{\pi} E^D F + (F^{\#})^2 E F^{\pi} E^{\pi} F) -
  F^{\#} E (F^{\#} - (F^{\#})^2 E (F^{\#})^2 E F^{\pi} E^{\pi} F -
    (F^{\#})^2 E F^{\pi} E^D F).$$ -/
noncomputable def cor32Xi (E F : R) : R :=
  (drazinInverse F -
    drazinInverse F * E * drazinInverse F ^ 2 * E *
      drazinSpectralIdempotent F * drazinSpectralIdempotent E -
    drazinInverse F * E * drazinSpectralIdempotent F * drazinInverse E) *
  (drazinSpectralIdempotent F * drazinInverse E * F +
    drazinInverse F ^ 2 * E * drazinSpectralIdempotent F * drazinSpectralIdempotent E * F) -
  drazinInverse F * E *
    (drazinInverse F -
      drazinInverse F ^ 2 * E * drazinInverse F ^ 2 * E *
        drazinSpectralIdempotent F * drazinSpectralIdempotent E * F -
      drazinInverse F ^ 2 * E * drazinSpectralIdempotent F * drazinInverse E * F)

/-- The verbatim $2 \times 2$ block matrix
$\begin{pmatrix} \Gamma & \Delta \\ \Lambda & \Xi \end{pmatrix}$ printed in Corollary 3.2
(lines 874–888 of `arXiv:2203.09086`), in which each individual block $\Gamma, \Delta, \Lambda, \Xi$
is transposed from Theorem 3.1 without swapping the $(0, 1)$ and $(1, 0)$ block positions. -/
noncomputable def identicalSubblockGroupInvLeft (E F : R) : Matrix (Fin 2) (Fin 2) R :=
  !![cor32Gamma E F, cor32Delta E F; cor32Lambda E F, cor32Xi E F]

/-- The block-transposed $2 \times 2$ matrix
$\begin{pmatrix} \Gamma & \Lambda \\ \Delta & \Xi \end{pmatrix}$ obtained by applying Theorem 3.1 to
$M^T$ and transposing the resulting $2 \times 2$ block matrix (which swaps the off-diagonal blocks
$\Delta$ and $\Lambda$). -/
noncomputable def identicalSubblockGroupInvLeftTranspose (E F : R) : Matrix (Fin 2) (Fin 2) R :=
  !![cor32Gamma E F, cor32Lambda E F; cor32Delta E F, cor32Xi E F]

theorem op_cor32Gamma (E F : R) : op (cor32Gamma E F) = thm31Gamma (op E) (op F) := by
  dsimp [cor32Gamma]; rw [thm31Gamma_def]
  simp only [drazinInverse_op, drazinSpectralIdempotent_op, mul_assoc]

theorem op_cor32Delta (E F : R) : op (cor32Delta E F) = thm31Delta (op E) (op F) := by
  dsimp [cor32Delta]; rw [thm31Delta_def]
  simp only [drazinInverse_op, drazinSpectralIdempotent_op, mul_assoc]

theorem op_cor32Lambda (E F : R) : op (cor32Lambda E F) = thm31Lambda (op E) (op F) := by
  dsimp [cor32Lambda]; rw [thm31Lambda_def]
  simp only [drazinInverse_op, drazinSpectralIdempotent_op, mul_assoc]

theorem op_cor32Xi (E F : R) : op (cor32Xi E F) = thm31Xi (op E) (op F) := by
  dsimp [cor32Xi]; rw [thm31Xi_def]
  simp only [drazinInverse_op, drazinSpectralIdempotent_op, mul_assoc]

/-- Under `opTranspose`, the block-transposed matrix
`!![cor32Gamma E F, cor32Lambda E F; cor32Delta E F, cor32Xi E F]` maps to
`identicalSubblockGroupInvRight (op E) (op F)`. -/
@[simp]
theorem opTranspose_identicalSubblockGroupInvLeftTranspose (E F : R) :
    opTranspose !![cor32Gamma E F, cor32Lambda E F; cor32Delta E F, cor32Xi E F] =
      identicalSubblockGroupInvRight (op E) (op F) :=
  matrix_fin2_ext (op_cor32Gamma E F) (op_cor32Delta E F) (op_cor32Lambda E F) (op_cor32Xi E F)

/-- **Corollary 3.2** of `arXiv:2203.09086` (lines 864–873): if $E$ and $E F^{\pi}$ are Drazin
invertible, $F$ is group invertible, and $F^{\pi} E F = 0$, then
$M = \begin{pmatrix} E & F \\ F & 0 \end{pmatrix}$ is group invertible if and only if
$F^{\pi} E^{\pi} E = 0$. -/
theorem corollary_3_2 {E F : R}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hF : IsGroupInvertible F) (hFEF : drazinSpectralIdempotent F * E * F = 0) :
    IsGroupInvertible (identicalSubblockMatrix E F) ↔
      drazinSpectralIdempotent F * drazinSpectralIdempotent E * E = 0 := by
  have hE' : IsDrazinInvertible (op E) := isDrazinInvertible_op_iff.mpr hE
  have hEF' : IsDrazinInvertible (op E * drazinSpectralIdempotent (op F)) := by
    rw [drazinSpectralIdempotent_op, ← op_mul, isDrazinInvertible_op_iff,
      isDrazinInvertible_mul_comm_iff]
    exact hEF
  have hF' : IsGroupInvertible (op F) := isGroupInvertible_op_iff.mpr hF
  have hFEF' : op F * op E * drazinSpectralIdempotent (op F) = 0 := by
    rw [drazinSpectralIdempotent_op, ← op_mul, ← op_mul, ← mul_assoc, hFEF, op_zero]
  rw [← isGroupInvertible_opTranspose_iff, opTranspose_identicalSubblockMatrix,
    theorem_3_1 hE' hEF' hF' hFEF', drazinSpectralIdempotent_op, drazinSpectralIdempotent_op,
    ← op_mul, ← op_mul, ← mul_assoc, op_eq_zero_iff]

/-- **Corollary 3.2 (Explicit group-inverse representation, lines 874–895 of `arXiv:2203.09086`)**:
under the hypotheses of Corollary 3.2 and $F^{\pi} E^{\pi} E = 0$, transposing Theorem 3.1 yields
$$M^{\#} = \begin{pmatrix} \text{cor32Gamma } E F & \text{cor32Lambda } E F \\
\text{cor32Delta } E F & \text{cor32Xi } E F \end{pmatrix}.$$ -/
theorem corollary_3_2_drazinInverse {E F : R}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hF : IsGroupInvertible F) (hFEF : drazinSpectralIdempotent F * E * F = 0)
    (hFE_pi : drazinSpectralIdempotent F * drazinSpectralIdempotent E * E = 0) :
    drazinInverse (identicalSubblockMatrix E F) =
      !![cor32Gamma E F, cor32Lambda E F; cor32Delta E F, cor32Xi E F] := by
  have hE' : IsDrazinInvertible (op E) := isDrazinInvertible_op_iff.mpr hE
  have hEF' : IsDrazinInvertible (op E * drazinSpectralIdempotent (op F)) := by
    rw [drazinSpectralIdempotent_op, ← op_mul, isDrazinInvertible_op_iff,
      isDrazinInvertible_mul_comm_iff]
    exact hEF
  have hF' : IsGroupInvertible (op F) := isGroupInvertible_op_iff.mpr hF
  have hFEF' : op F * op E * drazinSpectralIdempotent (op F) = 0 := by
    rw [drazinSpectralIdempotent_op, ← op_mul, ← op_mul, ← mul_assoc, hFEF, op_zero]
  have hEE_pi' : op E * drazinSpectralIdempotent (op E) * drazinSpectralIdempotent (op F) = 0 := by
    rw [drazinSpectralIdempotent_op, drazinSpectralIdempotent_op, ← op_mul, ← op_mul,
      ← mul_assoc, hFE_pi, op_zero]
  have hop := theorem_3_1_drazinInverse hE' hEF' hF' hFEF' hEE_pi'
  rw [← opTranspose_identicalSubblockMatrix, drazinInverse_opTranspose,
    ← opTranspose_identicalSubblockGroupInvLeftTranspose] at hop
  exact opTransposeRingEquiv.injective (congrArg op hop)

/-- Under the hypotheses of Corollary 3.2 and $F^{\pi} E^{\pi} E = 0$, the unswapped display matrix
`identicalSubblockGroupInvLeft E F` equals `drazinInverse (identicalSubblockMatrix E F)` if and only
if `cor32Delta E F = cor32Lambda E F`. -/
theorem corollary_3_2_drazinInverse_eq_identicalSubblockGroupInvLeft_iff {E F : R}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hF : IsGroupInvertible F) (hFEF : drazinSpectralIdempotent F * E * F = 0)
    (hFE_pi : drazinSpectralIdempotent F * drazinSpectralIdempotent E * E = 0) :
    drazinInverse (identicalSubblockMatrix E F) = identicalSubblockGroupInvLeft E F ↔
      cor32Delta E F = cor32Lambda E F := by
  rw [corollary_3_2_drazinInverse hE hEF hF hFEF hFE_pi]
  dsimp [identicalSubblockGroupInvLeft]
  constructor
  · intro h
    exact (congrArg (fun A : Matrix (Fin 2) (Fin 2) R ↦ A 0 1) h).symm
  · intro h
    rw [h]

end Corollary32

/-! ### 2. Corollaries 3.3 and 3.4 and Counterexample -/

section Corollaries33And34

variable {R : Type*} [Ring R]

/-- **Corollary 3.3 (Group invertibility, lines 897–902 of `arXiv:2203.09086`)**: if $E$ and $F$
are group invertible, $E F^{\pi}$ is Drazin invertible, and $F^{\pi} E F = 0$, then
$M = \begin{pmatrix} E & F \\ F & 0 \end{pmatrix}$ is group invertible. -/
theorem corollary_3_3_isGroupInvertible {E F : R}
    (hE : IsGroupInvertible E) (hF : IsGroupInvertible F)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : drazinSpectralIdempotent F * E * F = 0) :
    IsGroupInvertible (identicalSubblockMatrix E F) := by
  rw [corollary_3_2 hE.isDrazinInvertible hEF hF hFEF, mul_assoc,
    drazinSpectralIdempotent_mul_eq_zero hE, mul_zero]

/-- **Corollary 3.3 (Group inverse under $F^{\pi} E F = 0$)**: under the hypotheses of
Corollary 3.3 (`drazinSpectralIdempotent F * E * F = 0`), the group inverse of
$M = \begin{pmatrix} E & F \\ F & 0 \end{pmatrix}$ is given by the Corollary 3.2 formula
`!![cor32Gamma E F, cor32Lambda E F; cor32Delta E F, cor32Xi E F]`. -/
theorem corollary_3_3_drazinInverse_of_left {E F : R}
    (hE : IsGroupInvertible E) (hF : IsGroupInvertible F)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : drazinSpectralIdempotent F * E * F = 0) :
    drazinInverse (identicalSubblockMatrix E F) =
      !![cor32Gamma E F, cor32Lambda E F; cor32Delta E F, cor32Xi E F] := by
  refine corollary_3_2_drazinInverse hE.isDrazinInvertible hEF hF hFEF ?_
  rw [mul_assoc, drazinSpectralIdempotent_mul_eq_zero hE, mul_zero]

/-- **Corollary 3.3 (Group invertibility and Theorem 3.1 representation under $F E F^{\pi} = 0$,
lines 903–919 of `arXiv:2203.09086`)**: when $E$ and $F$ are group invertible, $E F^{\pi}$ is
Drazin invertible, and $F E F^{\pi} = 0$ (matching the Theorem 3.1 reduction cited in the proof on
line 919), $M$ is group invertible and its group inverse is `identicalSubblockGroupInvRight E F`
(matching lines 909–917). -/
theorem corollary_3_3_drazinInverse_of_right {E F : R}
    (hE : IsGroupInvertible E) (hF : IsGroupInvertible F)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : F * E * drazinSpectralIdempotent F = 0) :
    drazinInverse (identicalSubblockMatrix E F) = identicalSubblockGroupInvRight E F := by
  refine theorem_3_1_drazinInverse hE.isDrazinInvertible hEF hF hFEF ?_
  rw [mul_drazinSpectralIdempotent_eq_zero hE, zero_mul]

/-- If $F$ is group invertible and $E F = c \cdot (F E)$, then $F^{\pi} E F = 0$. -/
theorem drazinSpectralIdempotent_mul_mul_eq_zero_of_smul {α : Type*}
    [SMulZeroClass α R] [SMulCommClass α R R]
    {E F : R} {c : α} (hF : IsGroupInvertible F) (hcomm : E * F = c • (F * E)) :
    drazinSpectralIdempotent F * E * F = 0 := by
  calc drazinSpectralIdempotent F * E * F
      = drazinSpectralIdempotent F * (E * F) := by rw [mul_assoc]
    _ = drazinSpectralIdempotent F * (c • (F * E)) := by rw [hcomm]
    _ = c • ((drazinSpectralIdempotent F * F) * E) := by
        rw [mul_smul_comm, mul_assoc]
    _ = 0 := by rw [drazinSpectralIdempotent_mul_eq_zero hF, zero_mul, smul_zero]

/-- If $F$ is group invertible and $E F^2 = F E F$, then $F^{\pi} E F = 0$. -/
theorem drazinSpectralIdempotent_mul_mul_eq_zero_of_mul_sq {E F : R}
    (hF : IsGroupInvertible F) (hsq : E * F ^ 2 = F * E * F) :
    drazinSpectralIdempotent F * E * F = 0 := by
  calc drazinSpectralIdempotent F * E * F
      = drazinSpectralIdempotent F * E * (F ^ 2 * drazinInverse F) := by
        rw [sq_mul_drazinInverse_eq_self hF]
    _ = drazinSpectralIdempotent F * (E * F ^ 2) * drazinInverse F := by
        simp only [mul_assoc]
    _ = (drazinSpectralIdempotent F * F) * (E * F * drazinInverse F) := by
        rw [hsq]; simp only [mul_assoc]
    _ = 0 := by rw [drazinSpectralIdempotent_mul_eq_zero hF, zero_mul]

/-- **Corollary 3.4 under $E F = \lambda F E$** (lines 923–945 of `arXiv:2203.09086`): if $E$ and
$F$ are group invertible, $E F^{\pi}$ is Drazin invertible, and $E F = c \cdot (F E)$, then
$M = \begin{pmatrix} E & F \\ F & 0 \end{pmatrix}$ is group invertible and its group inverse is
`!![cor32Gamma E F, cor32Lambda E F; cor32Delta E F, cor32Xi E F]`. -/
theorem corollary_3_4_smul_isGroupInvertible {α : Type*}
    [SMulZeroClass α R] [SMulCommClass α R R]
    {E F : R} {c : α}
    (hE : IsGroupInvertible E) (hF : IsGroupInvertible F)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hcomm : E * F = c • (F * E)) :
    IsGroupInvertible (identicalSubblockMatrix E F) ∧
      drazinInverse (identicalSubblockMatrix E F) =
        !![cor32Gamma E F, cor32Lambda E F; cor32Delta E F, cor32Xi E F] := by
  have hFEF := drazinSpectralIdempotent_mul_mul_eq_zero_of_smul hF hcomm
  exact ⟨corollary_3_3_isGroupInvertible hE hF hEF hFEF,
    corollary_3_3_drazinInverse_of_left hE hF hEF hFEF⟩

/-- **Corollary 3.4 under $E F^2 = F E F$** (lines 923–945 of `arXiv:2203.09086`): if $E$ and $F$
are group invertible, $E F^{\pi}$ is Drazin invertible, and $E F^2 = F E F$, then
$M = \begin{pmatrix} E & F \\ F & 0 \end{pmatrix}$ is group invertible and its group inverse is
`!![cor32Gamma E F, cor32Lambda E F; cor32Delta E F, cor32Xi E F]`. -/
theorem corollary_3_4_sq_isGroupInvertible {E F : R}
    (hE : IsGroupInvertible E) (hF : IsGroupInvertible F)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hsq : E * F ^ 2 = F * E * F) :
    IsGroupInvertible (identicalSubblockMatrix E F) ∧
      drazinInverse (identicalSubblockMatrix E F) =
        !![cor32Gamma E F, cor32Lambda E F; cor32Delta E F, cor32Xi E F] := by
  have hFEF := drazinSpectralIdempotent_mul_mul_eq_zero_of_mul_sq hF hsq
  exact ⟨corollary_3_3_isGroupInvertible hE hF hEF hFEF,
    corollary_3_3_drazinInverse_of_left hE hF hEF hFEF⟩

/-- **Corollary 3.4 under $F E = \lambda E F$ (yielding the display formula on lines 935–943 of
`arXiv:2203.09086`)**: if $E$ and $F$ are group invertible, $E F^{\pi}$ is Drazin invertible, and
$F E = c \cdot (E F)$, then $F E F^{\pi} = 0$, $M$ is group invertible, and
`drazinInverse (identicalSubblockMatrix E F) = identicalSubblockGroupInvRight E F`. -/
theorem corollary_3_4_right_smul_isGroupInvertible {α : Type*}
    [SMulZeroClass α R] [IsScalarTower α R R]
    {E F : R} {c : α}
    (hE : IsGroupInvertible E) (hF : IsGroupInvertible F)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hcomm : F * E = c • (E * F)) :
    IsGroupInvertible (identicalSubblockMatrix E F) ∧
      drazinInverse (identicalSubblockMatrix E F) = identicalSubblockGroupInvRight E F := by
  have hFEF : F * E * drazinSpectralIdempotent F = 0 := by
    rw [hcomm, smul_mul_assoc, mul_assoc, mul_drazinSpectralIdempotent_eq_zero hF, mul_zero,
      smul_zero]
  have hEE_pi : E * drazinSpectralIdempotent E * drazinSpectralIdempotent F = 0 := by
    rw [mul_drazinSpectralIdempotent_eq_zero hE, zero_mul]
  exact ⟨(theorem_3_1 hE.isDrazinInvertible hEF hF hFEF).mpr hEE_pi,
    corollary_3_3_drazinInverse_of_right hE hF hEF hFEF⟩

/-- **Corollary 3.4 under $F^2 E = F E F$ (yielding the display formula on lines 935–943 of
`arXiv:2203.09086`)**: if $E$ and $F$ are group invertible, $E F^{\pi}$ is Drazin invertible, and
$F^2 E = F E F$, then $F E F^{\pi} = 0$, $M$ is group invertible, and
`drazinInverse (identicalSubblockMatrix E F) = identicalSubblockGroupInvRight E F`. -/
theorem corollary_3_4_right_sq_isGroupInvertible {E F : R}
    (hE : IsGroupInvertible E) (hF : IsGroupInvertible F)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hsq : F ^ 2 * E = F * E * F) :
    IsGroupInvertible (identicalSubblockMatrix E F) ∧
      drazinInverse (identicalSubblockMatrix E F) = identicalSubblockGroupInvRight E F := by
  have hFEF : F * E * drazinSpectralIdempotent F = 0 := by
    calc F * E * drazinSpectralIdempotent F
        = (drazinInverse F * F ^ 2) * E * drazinSpectralIdempotent F := by
          rw [drazinInverse_mul_sq_eq_self hF]
      _ = drazinInverse F * (F ^ 2 * E) * drazinSpectralIdempotent F := by simp only [mul_assoc]
      _ = drazinInverse F * F * E * (F * drazinSpectralIdempotent F) := by
          rw [hsq]; simp only [mul_assoc]
      _ = 0 := by rw [mul_drazinSpectralIdempotent_eq_zero hF, mul_zero]
  have hEE_pi : E * drazinSpectralIdempotent E * drazinSpectralIdempotent F = 0 := by
    rw [mul_drazinSpectralIdempotent_eq_zero hE, zero_mul]
  exact ⟨(theorem_3_1 hE.isDrazinInvertible hEF hF hFEF).mpr hEE_pi,
    corollary_3_3_drazinInverse_of_right hE hF hEF hFEF⟩

/-- Explicit $2 \times 2$ complex matrix $E = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ for the
Corollary 3.2/3.3/3.4 formula counterexample. -/
def cor33CounterexampleE : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]

/-- Explicit $2 \times 2$ complex matrix $F = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ for the
Corollary 3.2/3.3/3.4 formula counterexample. -/
def cor33CounterexampleF : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

theorem isDrazinInverseOf_cor33CounterexampleE :
    IsDrazinInverseOf cor33CounterexampleE (!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) 1 := by
  dsimp [cor33CounterexampleE]; rw [isDrazinInverseOf_iff, pow_one, Commute, SemiconjBy]
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [mul_eta_fin2]; refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> norm_num)

theorem drazinInverse_cor33CounterexampleE :
    drazinInverse cor33CounterexampleE = !![1, -1; 0, 1] :=
  isDrazinInverseOf_cor33CounterexampleE.eq_drazinInverse.symm

theorem drazinSpectralIdempotent_cor33CounterexampleE :
    drazinSpectralIdempotent cor33CounterexampleE = 0 := by
  rw [drazinSpectralIdempotent_def, drazinInverse_cor33CounterexampleE]
  dsimp [cor33CounterexampleE]; rw [mul_eta_fin2, one_eta_fin2]
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> norm_num

theorem isDrazinInverseOf_cor33CounterexampleF :
    IsDrazinInverseOf cor33CounterexampleF cor33CounterexampleF 1 := by
  dsimp [cor33CounterexampleF]; rw [isDrazinInverseOf_iff, pow_one, Commute, SemiconjBy]
  refine ⟨rfl, ?_, ?_⟩ <;>
    (simp only [mul_eta_fin2]; refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> norm_num)

theorem drazinInverse_cor33CounterexampleF :
    drazinInverse cor33CounterexampleF = !![1, 0; 0, 0] :=
  isDrazinInverseOf_cor33CounterexampleF.eq_drazinInverse.symm

theorem drazinSpectralIdempotent_cor33CounterexampleF :
    drazinSpectralIdempotent cor33CounterexampleF = !![0, 0; 0, 1] := by
  rw [drazinSpectralIdempotent_def, drazinInverse_cor33CounterexampleF]
  dsimp [cor33CounterexampleF]; rw [mul_eta_fin2, one_eta_fin2]
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> norm_num

theorem isDrazinInvertible_cor33Counterexample_mul_spectralIdempotent :
    IsDrazinInvertible
      (cor33CounterexampleE * drazinSpectralIdempotent cor33CounterexampleF) := by
  refine ⟨!![0, 1; 0, 1], 1, ?_⟩
  rw [drazinSpectralIdempotent_cor33CounterexampleF]; dsimp [cor33CounterexampleE]
  rw [isDrazinInverseOf_iff, pow_one, Commute, SemiconjBy]
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [mul_eta_fin2]; refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> norm_num)

/-- **Counterexample for the display formulas in Corollaries 3.2, 3.3, and 3.4**:
for $E = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and
$F = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ in $M_2(\mathbb{C})$, all hypotheses of
Corollaries 3.2, 3.3, and 3.4 hold ($E$ and $F$ are group invertible, $E F^{\pi}$ is Drazin
invertible, $F^{\pi} E F = 0$, $F^{\pi} E^{\pi} E = 0$, and $E F^2 = F E F$), and:
1. `drazinInverse (identicalSubblockMatrix E F) =
   !![cor32Gamma E F, cor32Lambda E F; cor32Delta E F, cor32Xi E F]`;
2. `drazinInverse (identicalSubblockMatrix E F) ≠ identicalSubblockGroupInvLeft E F` (because the
   off-diagonal blocks `cor32Delta E F = !![1, -1; 0, 0]` and `cor32Lambda E F = !![1, 0; 0, 0]`
   are distinct and swap under block transpose);
3. `drazinInverse (identicalSubblockMatrix E F) ≠ identicalSubblockGroupInvRight E F` (because
   Corollaries 3.3 and 3.4 assume $F^{\pi} E F = 0$ rather than $F E F^{\pi} = 0$). -/
theorem corollary_3_3_formula_counterexample :
    let E := cor33CounterexampleE
    let F := cor33CounterexampleF
    IsGroupInvertible E ∧ IsGroupInvertible F ∧
      IsDrazinInvertible (E * drazinSpectralIdempotent F) ∧
      drazinSpectralIdempotent F * E * F = 0 ∧
      drazinSpectralIdempotent F * drazinSpectralIdempotent E * E = 0 ∧
      E * F ^ 2 = F * E * F ∧
      drazinInverse (identicalSubblockMatrix E F) =
        !![cor32Gamma E F, cor32Lambda E F; cor32Delta E F, cor32Xi E F] ∧
      drazinInverse (identicalSubblockMatrix E F) ≠ identicalSubblockGroupInvLeft E F ∧
      drazinInverse (identicalSubblockMatrix E F) ≠ identicalSubblockGroupInvRight E F := by
  dsimp only
  have hE : IsGroupInvertible cor33CounterexampleE :=
    ⟨!![1, -1; 0, 1], isDrazinInverseOf_cor33CounterexampleE⟩
  have hF : IsGroupInvertible cor33CounterexampleF :=
    ⟨cor33CounterexampleF, isDrazinInverseOf_cor33CounterexampleF⟩
  have hEF := isDrazinInvertible_cor33Counterexample_mul_spectralIdempotent
  have hFEF : drazinSpectralIdempotent cor33CounterexampleF *
      cor33CounterexampleE * cor33CounterexampleF = 0 := by
    rw [drazinSpectralIdempotent_cor33CounterexampleF]
    dsimp [cor33CounterexampleE, cor33CounterexampleF]; simp only [mul_eta_fin2]
    refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> norm_num
  have hFE_pi : drazinSpectralIdempotent cor33CounterexampleF *
      drazinSpectralIdempotent cor33CounterexampleE * cor33CounterexampleE = 0 := by
    rw [drazinSpectralIdempotent_cor33CounterexampleE, mul_zero, zero_mul]
  have hsq : cor33CounterexampleE * cor33CounterexampleF ^ 2 =
      cor33CounterexampleF * cor33CounterexampleE * cor33CounterexampleF := by
    dsimp [cor33CounterexampleE, cor33CounterexampleF]; rw [sq]; simp only [mul_eta_fin2]
    refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> norm_num
  have hd := corollary_3_3_drazinInverse_of_left hE hF hEF hFEF
  refine ⟨hE, hF, hEF, hFEF, hFE_pi, hsq, hd, ?_, ?_⟩
  · rw [hd]; intro hEq
    have h01 := congrArg (fun M ↦ M 0 1 0 1) hEq
    dsimp [identicalSubblockGroupInvLeft, cor32Lambda, cor32Delta] at h01
    rw [drazinInverse_cor33CounterexampleE, drazinSpectralIdempotent_cor33CounterexampleE,
      drazinInverse_cor33CounterexampleF, drazinSpectralIdempotent_cor33CounterexampleF] at h01
    simp [cor33CounterexampleE, cor33CounterexampleF, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · rw [hd, identicalSubblockGroupInvRight_def]; intro hEq
    have h00 := congrArg (fun M ↦ M 0 0 0 1) hEq
    dsimp [cor32Gamma] at h00
    rw [thm31Gamma_def, drazinInverse_cor33CounterexampleE,
      drazinSpectralIdempotent_cor33CounterexampleE, drazinInverse_cor33CounterexampleF,
      drazinSpectralIdempotent_cor33CounterexampleF] at h00
    simp [cor33CounterexampleE, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Explicit $2 \times 2$ complex matrix $E = \begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}$ for the
$\lambda = 0$ branch ($E F = 0 \cdot (F E)$) of the Corollary 3.4 formula counterexample. -/
def cor34SmulCounterexampleE : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 1]

/-- **Counterexample for the $\lambda = 0$ ($E F = \lambda F E$) branch of Corollary 3.4**:
for idempotents $E = \begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}$ and
$F = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ in $M_2(\mathbb{C})$ (and hence as bounded
linear operators on `Fin 2 → ℂ`), $E F = 0 \cdot (F E)$, all hypotheses of Corollary 3.4 hold,
yet the printed Theorem 3.1 formula `identicalSubblockGroupInvRight E F` does not equal
`drazinInverse (identicalSubblockMatrix E F)`. -/
theorem corollary_3_4_smul_formula_counterexample :
    let E := cor34SmulCounterexampleE
    let F := cor33CounterexampleF
    IsGroupInvertible E ∧ IsGroupInvertible F ∧
      IsDrazinInvertible (E * drazinSpectralIdempotent F) ∧
      E * F = (0 : ℂ) • (F * E) ∧
      drazinInverse (identicalSubblockMatrix E F) =
        !![cor32Gamma E F, cor32Lambda E F; cor32Delta E F, cor32Xi E F] ∧
      drazinInverse (identicalSubblockMatrix E F) ≠ identicalSubblockGroupInvRight E F := by
  dsimp only
  have hE_idem : IsIdempotentElem cor34SmulCounterexampleE := by
    rw [IsIdempotentElem, cor34SmulCounterexampleE, mul_eta_fin2]
    refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> norm_num
  have hE : IsGroupInvertible cor34SmulCounterexampleE := hE_idem.isGroupInvertible
  have hF : IsGroupInvertible cor33CounterexampleF :=
    ⟨cor33CounterexampleF, isDrazinInverseOf_cor33CounterexampleF⟩
  have hEF_eq : cor34SmulCounterexampleE * drazinSpectralIdempotent cor33CounterexampleF =
      cor34SmulCounterexampleE := by
    rw [drazinSpectralIdempotent_cor33CounterexampleF]
    dsimp [cor34SmulCounterexampleE]; rw [mul_eta_fin2]
    refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> norm_num
  have hEF : IsDrazinInvertible
      (cor34SmulCounterexampleE * drazinSpectralIdempotent cor33CounterexampleF) := by
    rw [hEF_eq]; exact hE.isDrazinInvertible
  have hcomm : cor34SmulCounterexampleE * cor33CounterexampleF =
      (0 : ℂ) • (cor33CounterexampleF * cor34SmulCounterexampleE) := by
    rw [zero_smul]; dsimp [cor34SmulCounterexampleE, cor33CounterexampleF]; rw [mul_eta_fin2]
    refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> norm_num
  have hd := (corollary_3_4_smul_isGroupInvertible hE hF hEF hcomm).2
  refine ⟨hE, hF, hEF, hcomm, hd, ?_⟩
  rw [hd, identicalSubblockGroupInvRight_def]; intro hEq
  have h00 := congrArg (fun M ↦ M 0 0 0 1) hEq
  dsimp [cor32Gamma] at h00
  rw [thm31Gamma_def, hE_idem.drazinInverse_eq_self, hE_idem.drazinSpectralIdempotent_eq_one_sub,
    drazinInverse_cor33CounterexampleF, drazinSpectralIdempotent_cor33CounterexampleF] at h00
  simp [cor34SmulCounterexampleE, one_eta_fin2, sq, Matrix.mul_apply, Fin.sum_univ_two] at h00
  norm_num at h00

end Corollaries33And34

/-! ### 3. Example 3.5 (Lines 947–1013 of `arXiv:2203.09086`) -/

section Example35

/-- The matrix $E = \begin{pmatrix} 1 & 2 \\ 0 & -1 \end{pmatrix} \in M_2(\mathbb{C})$ in
Example 3.5 (lines 952–956 of `arXiv:2203.09086`). -/
def example35E : Matrix (Fin 2) (Fin 2) ℂ := !![1, 2; 0, -1]

/-- The matrix $F = \begin{pmatrix} i & i \\ 0 & 0 \end{pmatrix} \in M_2(\mathbb{C})$ in
Example 3.5 (lines 957–961 of `arXiv:2203.09086`). -/
def example35F : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, Complex.I; 0, 0]

/-- In Example 3.5, $E^2 = I$. -/
theorem example35E_mul_self : example35E * example35E = 1 := by
  dsimp [example35E]; rw [mul_eta_fin2, one_eta_fin2]
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> norm_num

/-- In Example 3.5, $E$ is its own group inverse (lines 971–975 of `arXiv:2203.09086`). -/
theorem isDrazinInverseOf_example35E : IsDrazinInverseOf example35E example35E 1 := by
  rw [isDrazinInverseOf_iff, pow_one]
  refine ⟨Commute.refl _, ?_, ?_⟩ <;> rw [example35E_mul_self, one_mul]

theorem isGroupInvertible_example35E : IsGroupInvertible example35E :=
  ⟨example35E, isDrazinInverseOf_example35E⟩

/-- In Example 3.5, $E^{\#} = \begin{pmatrix} 1 & 2 \\ 0 & -1 \end{pmatrix}$ (line 971 of
`arXiv:2203.09086`). -/
theorem drazinInverse_example35E : drazinInverse example35E = !![1, 2; 0, -1] :=
  isDrazinInverseOf_example35E.eq_drazinInverse.symm

/-- In Example 3.5, $E^{\pi} = 0$ (line 976 of `arXiv:2203.09086`). -/
theorem drazinSpectralIdempotent_example35E : drazinSpectralIdempotent example35E = 0 := by
  rw [drazinSpectralIdempotent_def, isDrazinInverseOf_example35E.eq_drazinInverse.symm,
    example35E_mul_self, sub_self]

/-- In Example 3.5, $F^{\#} = \begin{pmatrix} -i & -i \\ 0 & 0 \end{pmatrix}$ is a Drazin inverse
of $F$ of index $1$ (lines 977–981 of `arXiv:2203.09086`). -/
theorem isDrazinInverseOf_example35F :
    IsDrazinInverseOf example35F
      (!![-Complex.I, -Complex.I; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) 1 := by
  dsimp [example35F]; rw [isDrazinInverseOf_iff, pow_one, Commute, SemiconjBy]
  refine ⟨?_, ?_, ?_⟩ <;> · simp only [mul_eta_fin2]; refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> simp

theorem isGroupInvertible_example35F : IsGroupInvertible example35F :=
  ⟨!![-Complex.I, -Complex.I; 0, 0], isDrazinInverseOf_example35F⟩

/-- In Example 3.5, $F^{\#} = \begin{pmatrix} -i & -i \\ 0 & 0 \end{pmatrix}$ (lines 977–981 of
`arXiv:2203.09086`). -/
theorem drazinInverse_example35F :
    drazinInverse example35F = !![-Complex.I, -Complex.I; 0, 0] :=
  isDrazinInverseOf_example35F.eq_drazinInverse.symm

/-- In Example 3.5, $F^{\pi} = \begin{pmatrix} 0 & -1 \\ 0 & 1 \end{pmatrix}$ (lines 982–986 of
`arXiv:2203.09086`). -/
theorem drazinSpectralIdempotent_example35F :
    drazinSpectralIdempotent example35F = !![0, -1; 0, 1] := by
  rw [drazinSpectralIdempotent_def, drazinInverse_example35F]
  dsimp [example35F]; rw [mul_eta_fin2, one_eta_fin2]
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> simp

/-- In Example 3.5, $E F^{\pi} = \begin{pmatrix} 0 & 1 \\ 0 & -1 \end{pmatrix}$ satisfies
$(E F^{\pi})^2 = -E F^{\pi}$, so $E F^{\pi}$ is group invertible with group inverse $E F^{\pi}$. -/
theorem isDrazinInvertible_example35E_mul_spectralIdempotent :
    IsDrazinInvertible (example35E * drazinSpectralIdempotent example35F) := by
  refine ⟨!![0, 1; 0, -1], 1, ?_⟩
  rw [drazinSpectralIdempotent_example35F]; dsimp [example35E]
  rw [isDrazinInverseOf_iff, pow_one, Commute, SemiconjBy]
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [mul_eta_fin2]; refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> norm_num

/-- In Example 3.5, $F E F^{\pi} = 0$ and $E E^{\pi} F^{\pi} = 0$ (line 988 of
`arXiv:2203.09086`). -/
theorem example35_conditions :
    example35F * example35E * drazinSpectralIdempotent example35F = 0 ∧
      example35E * drazinSpectralIdempotent example35E *
        drazinSpectralIdempotent example35F = 0 := by
  refine ⟨?_, by rw [drazinSpectralIdempotent_example35E, mul_zero, zero_mul]⟩
  rw [drazinSpectralIdempotent_example35F]; dsimp [example35E, example35F]
  simp only [mul_eta_fin2]
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> · dsimp; ring

/-- In Example 3.5, the four Theorem 3.1 blocks evaluate to
$\Gamma = \begin{pmatrix} 0 & 1 \\ 0 & -1 \end{pmatrix}$,
$\Delta = \begin{pmatrix} -i & -i \\ 0 & 0 \end{pmatrix}$,
$\Lambda = \begin{pmatrix} -i & -i \\ 0 & 0 \end{pmatrix}$, and
$\Xi = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$ (lines 990–1011 of `arXiv:2203.09086`). -/
theorem example35_blocks :
    thm31Gamma example35E example35F = !![0, 1; 0, -1] ∧
      thm31Delta example35E example35F = !![-Complex.I, -Complex.I; 0, 0] ∧
      thm31Lambda example35E example35F = !![-Complex.I, -Complex.I; 0, 0] ∧
      thm31Xi example35E example35F = !![1, 1; 0, 0] := by
  have hE := isGroupInvertible_example35E.isDrazinInvertible
  have hEF := isDrazinInvertible_example35E_mul_spectralIdempotent
  have hF := isGroupInvertible_example35F
  have hFEF := example35_conditions.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [thm31Gamma_eq_simplified hE hEF hFEF, drazinInverse_example35E,
      drazinSpectralIdempotent_example35E, drazinSpectralIdempotent_example35F, zero_mul,
      zero_mul, zero_mul, add_zero, mul_eta_fin2]
    refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> norm_num
  · rw [thm31Delta_eq_simplified hE hEF hFEF, drazinInverse_example35E,
      drazinSpectralIdempotent_example35E, drazinInverse_example35F,
      drazinSpectralIdempotent_example35F, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul,
      sub_zero]
    dsimp [example35E]; simp only [mul_eta_fin2]
    refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> simp
  · rw [thm31Lambda_eq_simplified hE hEF hF hFEF, drazinInverse_example35F]
  · rw [thm31Xi_eq_simplified hE hEF hF hFEF, drazinInverse_example35F]
    dsimp [example35E]; simp only [mul_eta_fin2]
    refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> simp

/-- **Example 3.5** of `arXiv:2203.09086` (lines 947–1013):
for $E = \begin{pmatrix} 1 & 2 \\ 0 & -1 \end{pmatrix}$ and
$F = \begin{pmatrix} i & i \\ 0 & 0 \end{pmatrix}$ in $M_2(\mathbb{C})$, the block matrix
$M = \begin{pmatrix} E & F \\ F & 0 \end{pmatrix}$ is group invertible with
$$M^{\#} = \begin{pmatrix}
  \begin{pmatrix} 0 & 1 \\ 0 & -1 \end{pmatrix} &
  \begin{pmatrix} -i & -i \\ 0 & 0 \end{pmatrix} \\
  \begin{pmatrix} -i & -i \\ 0 & 0 \end{pmatrix} &
  \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}
\end{pmatrix}.$$ -/
theorem example_3_5_drazinInverse :
    IsGroupInvertible (identicalSubblockMatrix example35E example35F) ∧
      drazinInverse (identicalSubblockMatrix example35E example35F) =
        !![(!![0, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ),
           !![-Complex.I, -Complex.I; 0, 0];
           !![-Complex.I, -Complex.I; 0, 0],
           !![1, 1; 0, 0]] := by
  have hE := isGroupInvertible_example35E.isDrazinInvertible
  have hEF := isDrazinInvertible_example35E_mul_spectralIdempotent
  have hF := isGroupInvertible_example35F
  have hcond := example35_conditions
  have hbl := example35_blocks
  refine ⟨(theorem_3_1 hE hEF hF hcond.1).mpr hcond.2, ?_⟩
  rw [theorem_3_1_drazinInverse hE hEF hF hcond.1 hcond.2, identicalSubblockGroupInvRight_def,
    hbl.1, hbl.2.1, hbl.2.2.1, hbl.2.2.2]

end Example35

/-! ### 4. Banach-Space Bounded Linear Operator Specializations -/

section BanachSpaceOperators

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem isDrazinInverseOf_toProdCLM_iff
    {M N : Matrix (Fin 2) (Fin 2) (X →L[𝕜] X)} {k : ℕ} :
    IsDrazinInverseOf (toProdCLM M) (toProdCLM N) k ↔ IsDrazinInverseOf M N k :=
  isDrazinInverseOf_map_iff_of_injective prodCLMRingEquiv.injective

theorem isGroupInvertible_toProdCLM_iff (M : Matrix (Fin 2) (Fin 2) (X →L[𝕜] X)) :
    IsGroupInvertible (toProdCLM M) ↔ IsGroupInvertible M :=
  ⟨fun ⟨T, hT⟩ ↦
    have hTN : toProdCLM (ofProdCLM T) = T := prodCLMRingEquiv.right_inv T
    ⟨ofProdCLM T, isDrazinInverseOf_toProdCLM_iff.mp (by rwa [hTN])⟩,
   fun ⟨N, hN⟩ ↦ ⟨toProdCLM N, isDrazinInverseOf_toProdCLM_iff.mpr hN⟩⟩

/-- **Theorem 3.1 for bounded linear operators $E, F \in \mathcal{B}(X)$ on a Banach space $X$**:
both the $2 \times 2$ block operator matrix `identicalSubblockMatrix E F` and the induced product
Banach-space operator `toProdCLM (identicalSubblockMatrix E F) : (X × X) →L[𝕜] (X × X)` are group
invertible if and only if $E E^{\pi} F^{\pi} = 0$, with explicit group inverse
`toProdCLM (identicalSubblockGroupInvRight E F)`. -/
theorem theorem_3_1_banach_operator (E F : X →L[𝕜] X)
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hF : IsGroupInvertible F) (hFEF : F * E * drazinSpectralIdempotent F = 0) :
    (IsGroupInvertible (toProdCLM (identicalSubblockMatrix E F)) ↔
      E * drazinSpectralIdempotent E * drazinSpectralIdempotent F = 0) ∧
    (E * drazinSpectralIdempotent E * drazinSpectralIdempotent F = 0 →
      drazinInverse (toProdCLM (identicalSubblockMatrix E F)) =
        toProdCLM (identicalSubblockGroupInvRight E F)) := by
  refine ⟨(isGroupInvertible_toProdCLM_iff _).trans (theorem_3_1 hE hEF hF hFEF),
    fun hEE_pi ↦ ?_⟩
  have hd := isDrazinInverseOf_identicalSubblockGroupInvRight hE hEF hF hFEF hEE_pi
  exact (isDrazinInverseOf_toProdCLM_iff.mpr hd).eq_drazinInverse.symm

/-- **Corollary 3.2 for bounded linear operators $E, F \in \mathcal{B}(X)$ on a Banach space
$X$**: under $F^{\pi} E F = 0$, `toProdCLM (identicalSubblockMatrix E F)` is group invertible if
and only if $F^{\pi} E^{\pi} E = 0$, with group inverse
`toProdCLM !![cor32Gamma E F, cor32Lambda E F; cor32Delta E F, cor32Xi E F]`. -/
theorem corollary_3_2_banach_operator (E F : X →L[𝕜] X)
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hF : IsGroupInvertible F) (hFEF : drazinSpectralIdempotent F * E * F = 0) :
    (IsGroupInvertible (toProdCLM (identicalSubblockMatrix E F)) ↔
      drazinSpectralIdempotent F * drazinSpectralIdempotent E * E = 0) ∧
    (drazinSpectralIdempotent F * drazinSpectralIdempotent E * E = 0 →
      drazinInverse (toProdCLM (identicalSubblockMatrix E F)) =
        toProdCLM !![cor32Gamma E F, cor32Lambda E F; cor32Delta E F, cor32Xi E F]) := by
  refine ⟨(isGroupInvertible_toProdCLM_iff _).trans (corollary_3_2 hE hEF hF hFEF),
    fun hFE_pi ↦ ?_⟩
  have hM : IsGroupInvertible (identicalSubblockMatrix E F) :=
    (corollary_3_2 hE hEF hF hFEF).mpr hFE_pi
  have hd : IsDrazinInverseOf (identicalSubblockMatrix E F)
      !![cor32Gamma E F, cor32Lambda E F; cor32Delta E F, cor32Xi E F] 1 := by
    rw [← corollary_3_2_drazinInverse hE hEF hF hFEF hFE_pi]
    exact isDrazinInverseOf_drazinInverse_one hM
  exact (isDrazinInverseOf_toProdCLM_iff.mpr hd).eq_drazinInverse.symm

/-- **Corollary 3.3 for bounded linear operators $E, F \in \mathcal{B}(X)$ on a Banach space
$X$**: if $E$ and $F$ are group invertible, $E F^{\pi}$ is Drazin invertible, and
$F^{\pi} E F = 0$, then `toProdCLM (identicalSubblockMatrix E F)` is group invertible with group
inverse `toProdCLM !![cor32Gamma E F, cor32Lambda E F; cor32Delta E F, cor32Xi E F]`. -/
theorem corollary_3_3_banach_operator (E F : X →L[𝕜] X)
    (hE : IsGroupInvertible E) (hF : IsGroupInvertible F)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hFEF : drazinSpectralIdempotent F * E * F = 0) :
    IsGroupInvertible (toProdCLM (identicalSubblockMatrix E F)) ∧
      drazinInverse (toProdCLM (identicalSubblockMatrix E F)) =
        toProdCLM !![cor32Gamma E F, cor32Lambda E F; cor32Delta E F, cor32Xi E F] := by
  have hcor := corollary_3_2_banach_operator E F hE.isDrazinInvertible hEF hF hFEF
  have hFE_pi : drazinSpectralIdempotent F * drazinSpectralIdempotent E * E = 0 := by
    rw [mul_assoc, drazinSpectralIdempotent_mul_eq_zero hE, mul_zero]
  exact ⟨hcor.1.mpr hFE_pi, hcor.2 hFE_pi⟩

/-- **Corollary 3.4 for bounded linear operators $E, F \in \mathcal{B}(X)$ on a Banach space $X$
under $E F = c \cdot (F E)$**. -/
theorem corollary_3_4_smul_banach_operator (E F : X →L[𝕜] X) (c : 𝕜)
    (hE : IsGroupInvertible E) (hF : IsGroupInvertible F)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hcomm : E * F = c • (F * E)) :
    IsGroupInvertible (toProdCLM (identicalSubblockMatrix E F)) ∧
      drazinInverse (toProdCLM (identicalSubblockMatrix E F)) =
        toProdCLM !![cor32Gamma E F, cor32Lambda E F; cor32Delta E F, cor32Xi E F] :=
  corollary_3_3_banach_operator E F hE hF hEF
    (drazinSpectralIdempotent_mul_mul_eq_zero_of_smul hF hcomm)

/-- **Corollary 3.4 for bounded linear operators $E, F \in \mathcal{B}(X)$ on a Banach space $X$
under $E F^2 = F E F$**. -/
theorem corollary_3_4_sq_banach_operator (E F : X →L[𝕜] X)
    (hE : IsGroupInvertible E) (hF : IsGroupInvertible F)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (hsq : E * F ^ 2 = F * E * F) :
    IsGroupInvertible (toProdCLM (identicalSubblockMatrix E F)) ∧
      drazinInverse (toProdCLM (identicalSubblockMatrix E F)) =
        toProdCLM !![cor32Gamma E F, cor32Lambda E F; cor32Delta E F, cor32Xi E F] :=
  corollary_3_3_banach_operator E F hE hF hEF
    (drazinSpectralIdempotent_mul_mul_eq_zero_of_mul_sq hF hsq)

end BanachSpaceOperators

private lemma toProdCLM_injective {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {M N : Matrix (Fin 2) (Fin 2) (X →L[𝕜] X)}
    (h : toProdCLM M = toProdCLM N) : M = N :=
  prodCLMRingEquiv.injective h

private lemma cor33_formula_transport {S : Type*} [Ring S]
    (e : Matrix (Fin 2) (Fin 2) ℂ ≃+* S) :
    (IsGroupInvertible (e cor33CounterexampleE) ∧ IsGroupInvertible (e cor33CounterexampleF)) ∧
      (IsDrazinInvertible
          (e cor33CounterexampleE * drazinSpectralIdempotent (e cor33CounterexampleF)) ∧
        drazinSpectralIdempotent (e cor33CounterexampleF) *
          e cor33CounterexampleE * e cor33CounterexampleF = 0) ∧
      (drazinSpectralIdempotent (e cor33CounterexampleF) *
          drazinSpectralIdempotent (e cor33CounterexampleE) * e cor33CounterexampleE = 0 ∧
        e cor33CounterexampleE * (e cor33CounterexampleF) ^ 2 =
          e cor33CounterexampleF * e cor33CounterexampleE * e cor33CounterexampleF) ∧
      !![cor32Gamma (e cor33CounterexampleE) (e cor33CounterexampleF),
         cor32Lambda (e cor33CounterexampleE) (e cor33CounterexampleF);
         cor32Delta (e cor33CounterexampleE) (e cor33CounterexampleF),
         cor32Xi (e cor33CounterexampleE) (e cor33CounterexampleF)] ≠
        identicalSubblockGroupInvLeft (e cor33CounterexampleE) (e cor33CounterexampleF) ∧
      !![cor32Gamma (e cor33CounterexampleE) (e cor33CounterexampleF),
         cor32Lambda (e cor33CounterexampleE) (e cor33CounterexampleF);
         cor32Delta (e cor33CounterexampleE) (e cor33CounterexampleF),
         cor32Xi (e cor33CounterexampleE) (e cor33CounterexampleF)] ≠
        identicalSubblockGroupInvRight (e cor33CounterexampleE) (e cor33CounterexampleF) := by
  obtain ⟨hE, hF, hEF, hFEF, hFE_pi, hsq, hd_base, hneL, hneR⟩ :=
    corollary_3_3_formula_counterexample
  have hE' : IsGroupInvertible (e cor33CounterexampleE) := by
    rcases hE with ⟨x, hx⟩
    exact ⟨e x, (isDrazinInverseOf_map_iff_of_injective e.injective).mpr hx⟩
  have hF' : IsGroupInvertible (e cor33CounterexampleF) := by
    rcases hF with ⟨x, hx⟩
    exact ⟨e x, (isDrazinInverseOf_map_iff_of_injective e.injective).mpr hx⟩
  have hEF' : IsDrazinInvertible
      (e cor33CounterexampleE * drazinSpectralIdempotent (e cor33CounterexampleF)) := by
    rw [← e.map_drazinSpectralIdempotent, ← map_mul]
    rcases hEF with ⟨x, k, hx⟩
    exact ⟨e x, k, (isDrazinInverseOf_map_iff_of_injective e.injective).mpr hx⟩
  have hFEF' : drazinSpectralIdempotent (e cor33CounterexampleF) *
      e cor33CounterexampleE * e cor33CounterexampleF = 0 := by
    rw [← e.map_drazinSpectralIdempotent, ← map_mul, ← map_mul, hFEF, map_zero]
  have hFE_pi' : drazinSpectralIdempotent (e cor33CounterexampleF) *
      drazinSpectralIdempotent (e cor33CounterexampleE) * e cor33CounterexampleE = 0 := by
    rw [← e.map_drazinSpectralIdempotent, ← e.map_drazinSpectralIdempotent,
      ← map_mul, ← map_mul, hFE_pi, map_zero]
  have hsq' : e cor33CounterexampleE * (e cor33CounterexampleF) ^ 2 =
      e cor33CounterexampleF * e cor33CounterexampleE * e cor33CounterexampleF := by
    rw [← map_pow, ← map_mul, ← map_mul, ← map_mul, hsq]
  have hcor32G : cor32Gamma (e cor33CounterexampleE) (e cor33CounterexampleF) =
      e (cor32Gamma cor33CounterexampleE cor33CounterexampleF) := by
    simp only [cor32Gamma, ← e.map_drazinInverse, ← e.map_drazinSpectralIdempotent,
      map_add, map_sub, map_mul, map_pow, map_one]
  have hcor32D : cor32Delta (e cor33CounterexampleE) (e cor33CounterexampleF) =
      e (cor32Delta cor33CounterexampleE cor33CounterexampleF) := by
    simp only [cor32Delta, ← e.map_drazinInverse, ← e.map_drazinSpectralIdempotent,
      map_sub, map_mul, map_pow, map_one]
  have hcor32L : cor32Lambda (e cor33CounterexampleE) (e cor33CounterexampleF) =
      e (cor32Lambda cor33CounterexampleE cor33CounterexampleF) := by
    simp only [cor32Lambda, ← e.map_drazinInverse, ← e.map_drazinSpectralIdempotent,
      map_add, map_sub, map_mul, map_pow]
  have hthm31G : thm31Gamma (e cor33CounterexampleE) (e cor33CounterexampleF) =
      e (thm31Gamma cor33CounterexampleE cor33CounterexampleF) := by
    simp only [thm31Gamma_def, ← e.map_drazinInverse, ← e.map_drazinSpectralIdempotent,
      map_add, map_sub, map_mul, map_pow, map_one]
  refine ⟨⟨hE', hF'⟩, ⟨hEF', hFEF'⟩, ⟨hFE_pi', hsq'⟩, ?_, ?_⟩
  · intro hmat
    have h01 : cor32Lambda (e cor33CounterexampleE) (e cor33CounterexampleF) =
        cor32Delta (e cor33CounterexampleE) (e cor33CounterexampleF) :=
      congr_fun (congr_fun hmat 0) 1
    rw [hcor32L, hcor32D] at h01
    have h01' := e.injective h01
    apply hneL; rw [hd_base, identicalSubblockGroupInvLeft]
    exact matrix_fin2_ext rfl h01' h01'.symm rfl
  · intro hmat
    have h00 : cor32Gamma (e cor33CounterexampleE) (e cor33CounterexampleF) =
        thm31Gamma (e cor33CounterexampleE) (e cor33CounterexampleF) := by
      have h := congr_fun (congr_fun hmat 0) 0
      simpa [identicalSubblockGroupInvRight_def] using h
    rw [hcor32G, hthm31G] at h00
    have h00' := e.injective h00
    have h00_entry := congr_fun (congr_fun h00' 0) 1
    dsimp [cor32Gamma] at h00_entry
    rw [thm31Gamma_def, drazinInverse_cor33CounterexampleE,
      drazinSpectralIdempotent_cor33CounterexampleE, drazinInverse_cor33CounterexampleF,
      drazinSpectralIdempotent_cor33CounterexampleF] at h00_entry
    simp [cor33CounterexampleE, Matrix.mul_apply, Fin.sum_univ_two] at h00_entry

/-- **Banach-space operator counterexample for the display formulas in Corollaries 3.2, 3.3, and
3.4**: transporting `cor33CounterexampleE` and `cor33CounterexampleF` to bounded linear operators
on the complex Banach space `Fin 2 → ℂ` via `matrixToCLM`. -/
theorem corollary_3_3_formula_banach_counterexample :
    let E : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := matrixToCLM cor33CounterexampleE
    let F : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := matrixToCLM cor33CounterexampleF
    CompleteSpace (Fin 2 → ℂ) ∧
      IsGroupInvertible E ∧ IsGroupInvertible F ∧
      IsDrazinInvertible (E * drazinSpectralIdempotent F) ∧
      drazinSpectralIdempotent F * E * F = 0 ∧
      drazinSpectralIdempotent F * drazinSpectralIdempotent E * E = 0 ∧
      E * F ^ 2 = F * E * F ∧
      drazinInverse (toProdCLM (identicalSubblockMatrix E F)) =
        toProdCLM !![cor32Gamma E F, cor32Lambda E F; cor32Delta E F, cor32Xi E F] ∧
      drazinInverse (toProdCLM (identicalSubblockMatrix E F)) ≠
        toProdCLM (identicalSubblockGroupInvLeft E F) ∧
      drazinInverse (toProdCLM (identicalSubblockMatrix E F)) ≠
        toProdCLM (identicalSubblockGroupInvRight E F) := by
  dsimp only
  obtain ⟨⟨hE', hF'⟩, ⟨hEF', hFEF'⟩, ⟨hFE_pi', hsq'⟩, hneL', hneR'⟩ :=
    cor33_formula_transport (matrixToCLMRingEquiv (𝕜 := ℂ) 2)
  have hd_prod := (corollary_3_3_banach_operator _ _ hE' hF' hEF' hFEF').2
  refine ⟨inferInstance, hE', hF', hEF', hFEF', hFE_pi', hsq', hd_prod,
    fun hEq ↦ hneL' (toProdCLM_injective (hd_prod.symm.trans hEq)),
    fun hEq ↦ hneR' (toProdCLM_injective (hd_prod.symm.trans hEq))⟩

end Papers.arxiv_2203_09086
