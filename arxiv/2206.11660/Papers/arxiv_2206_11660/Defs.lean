module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Aguilera, C. Cabrelli, D. Carbajal, V.
   Paternostro, "Frames by orbits of two operators that commute", arXiv:2206.11660,
   https://arxiv.org/abs/2206.11660, DOI: https://doi.org/10.1016/j.acha.2023.04.006. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.VectorHardyShift
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

/-!
# Commuting Operator Orbit Systems, Similarity, and Frame Preservation

Formalizes Section 2 and the opening framework
and lemmas of Section 3 of Aguilera, Cabrelli, Carbajal, and
Paternostro, *Frames by orbits of two operators that commute* (`arXiv:2206.11660`), under standard
Lean axioms.

All objects are formulated on canonical shared carriers from `Mathlib`, `TauCeti`, and
`PaperLib`: `InnerProductSpace.IsBesselFamily`, `InnerProductSpace.IsHilbertFrame`,
`InnerProductSpace.IsParsevalFrame`, and `InnerProductSpace.IsRieszBasis` for frame theory;
`Submodule.IsReducing` for reducing subspaces; and `VectorHardy.HardySpace`,
`VectorHardy.bilateralShift`, and `VectorHardy.hardyShift` for multiplicity shift models.

## Main declarations

* `Papers.arxiv_2206_11660.zpowCLM`: integer powers $T^k$ ($k \in \mathbb{Z}$) of a boundedly
  invertible operator $T \in \mathcal{B}(E)$.
* `Papers.arxiv_2206_11660.compression`, `Papers.arxiv_2206_11660.restrictClosed`: compression
  $P_{\mathcal{M}} T|_{\mathcal{M}}$ and invariant/reducing subspace restrictions.
* `Papers.arxiv_2206_11660.seqBasis`: canonical orthonormal Hilbert basis
  $\{\varepsilon_i\}_{i \in I}$ of $\ell^2(I)$.
* `Papers.arxiv_2206_11660.unilateralOrbit`, `Papers.arxiv_2206_11660.bilateralOrbit`:
  iterated orbit families $\{T^k L^j w_i\}_{k \in \mathbb{Z}, j \in \mathbb{N}_0, i \in I}$ and
  $\{T^k L^j w_i\}_{k \in \mathbb{Z}, j \in \mathbb{Z}, i \in I}$.
* `Papers.arxiv_2206_11660.AreSimilar`, `Papers.arxiv_2206_11660.AreUnitarilyEquivalent`:
  similarity and unitary equivalence of operator-generator systems.
* `Papers.arxiv_2206_11660.IsUnilateralBessel`, `Papers.arxiv_2206_11660.IsUnilateralFrame`,
  `Papers.arxiv_2206_11660.IsUnilateralParseval`, `Papers.arxiv_2206_11660.IsUnilateralRiesz`,
  `Papers.arxiv_2206_11660.IsBilateralBessel`, `Papers.arxiv_2206_11660.IsBilateralFrame`,
  `Papers.arxiv_2206_11660.IsBilateralParseval`, `Papers.arxiv_2206_11660.IsBilateralRiesz`.

## Source correspondence

* `main.tex` (`arXiv:2206.11660`):
  * `\label{sec:preliminaries}`, `\label{def:U}` (L301–307),
    `\label{def:S}` (L309–311): `VectorHardy.bilateralShift`, `VectorHardy.hardyShift`,
    `Papers.arxiv_2206_11660.seqBasis`, `Papers.arxiv_2206_11660.compression`,
    `Papers.arxiv_2206_11660.restrictClosed`.
  * `\label{model_space}` (L354–373): `Papers.arxiv_2206_11660.unilateralOrbit`,
    `Papers.arxiv_2206_11660.bilateralOrbit`, `Papers.arxiv_2206_11660.AreSimilar`,
    `Papers.arxiv_2206_11660.AreUnitarilyEquivalent`,
    `Papers.arxiv_2206_11660.IsUnilateralFrame`, `Papers.arxiv_2206_11660.IsBilateralFrame`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11660

open MeasureTheory Filter Submodule InnerProductSpace TauCeti
open VectorHardy hiding hardySubmodule HardySpace mem_hardySubmodule_iff isClosed_hardySubmodule
open scoped ComplexConjugate ENNReal InnerProductSpace

/-! ### 1. Integer Operator Powers, Compressions, and Unitary Reducing Restrictions -/

section OperatorPreliminaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The $k$-th integer power $T^k \in \mathcal{B}(E)$ ($k \in \mathbb{Z}$) of a boundedly
invertible operator $T \in \mathcal{B}(E)$. -/
def zpowCLM (T : E →L[ℂ] E) (hT : IsUnit T) (k : ℤ) : E →L[ℂ] E :=
  ↑(hT.unit ^ k)

theorem zpowCLM_def (T : E →L[ℂ] E) (hT : IsUnit T) (k : ℤ) :
    zpowCLM T hT k = ↑(hT.unit ^ k) := by
  rfl

theorem zpowCLM_irrel (T : E →L[ℂ] E) (h₁ h₂ : IsUnit T) (k : ℤ) :
    zpowCLM T h₁ k = zpowCLM T h₂ k := by
  have hu : h₁.unit = h₂.unit := Units.ext (by simp)
  simp [zpowCLM_def, hu]

@[simp]
theorem zpowCLM_zero (T : E →L[ℂ] E) (hT : IsUnit T) :
    zpowCLM T hT 0 = 1 := by
  simp [zpowCLM_def]

@[simp]
theorem zpowCLM_one (T : E →L[ℂ] E) (hT : IsUnit T) :
    zpowCLM T hT 1 = T := by
  simp [zpowCLM_def]

theorem zpowCLM_natCast (T : E →L[ℂ] E) (hT : IsUnit T) (n : ℕ) :
    zpowCLM T hT (n : ℤ) = T ^ n := by
  rw [zpowCLM_def, zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec]

theorem zpowCLM_add (T : E →L[ℂ] E) (hT : IsUnit T) (m n : ℤ) :
    zpowCLM T hT (m + n) = zpowCLM T hT m ∘L zpowCLM T hT n := by
  rw [zpowCLM_def, zpowCLM_def, zpowCLM_def, zpow_add, Units.val_mul, ContinuousLinearMap.mul_def]

theorem zpowCLM_comp_neg (T : E →L[ℂ] E) (hT : IsUnit T) (k : ℤ) :
    zpowCLM T hT k ∘L zpowCLM T hT (-k) = 1 := by
  rw [← zpowCLM_add, add_neg_cancel, zpowCLM_zero]

theorem zpowCLM_neg_comp (T : E →L[ℂ] E) (hT : IsUnit T) (k : ℤ) :
    zpowCLM T hT (-k) ∘L zpowCLM T hT k = 1 := by
  rw [← zpowCLM_add, neg_add_cancel, zpowCLM_zero]

theorem isUnit_zpowCLM (T : E →L[ℂ] E) (hT : IsUnit T) (k : ℤ) :
    IsUnit (zpowCLM T hT k) :=
  ⟨hT.unit ^ k, rfl⟩

theorem commute_zpowCLM_left {T L : E →L[ℂ] E} (hT : IsUnit T) (hTL : Commute T L) (k : ℤ) :
    Commute (zpowCLM T hT k) L := by
  induction k using Int.induction_on with
  | zero => rw [zpowCLM_zero]; exact Commute.one_left L
  | succ m ih =>
      rw [zpowCLM_add, zpowCLM_one, ← ContinuousLinearMap.mul_def]
      exact ih.mul_left hTL
  | pred m ih =>
      have hinv : Commute (zpowCLM T hT (-1)) L := by
        have h1 : zpowCLM T hT (-1) * (T * L) * zpowCLM T hT (-1) =
            zpowCLM T hT (-1) * (L * T) * zpowCLM T hT (-1) := by rw [hTL.eq]
        have hL1 : zpowCLM T hT (-1) * T = 1 := by
          simpa [ContinuousLinearMap.mul_def] using zpowCLM_neg_comp T hT 1
        have hR1 : T * zpowCLM T hT (-1) = 1 := by
          simpa [ContinuousLinearMap.mul_def] using zpowCLM_comp_neg T hT 1
        calc zpowCLM T hT (-1) * L
            = zpowCLM T hT (-1) * L * (T * zpowCLM T hT (-1)) := by rw [hR1, mul_one]
          _ = zpowCLM T hT (-1) * (L * T) * zpowCLM T hT (-1) := by simp [mul_assoc]
          _ = zpowCLM T hT (-1) * (T * L) * zpowCLM T hT (-1) := h1.symm
          _ = (zpowCLM T hT (-1) * T) * L * zpowCLM T hT (-1) := by simp [mul_assoc]
          _ = L * zpowCLM T hT (-1) := by rw [hL1, one_mul]
      rw [sub_eq_add_neg, zpowCLM_add, ← ContinuousLinearMap.mul_def]
      exact ih.mul_left hinv

theorem commute_zpowCLM {T L : E →L[ℂ] E} (hT : IsUnit T) (hL : IsUnit L) (hTL : Commute T L)
    (k j : ℤ) : Commute (zpowCLM T hT k) (zpowCLM L hL j) :=
  (commute_zpowCLM_left hL (commute_zpowCLM_left hT hTL k).symm j).symm

theorem intertwine_pow {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {L₁ : E₁ →L[ℂ] E₁} {L₂ : E₂ →L[ℂ] E₂}
    (C : E₁ →L[ℂ] E₂) (hC : L₂ ∘L C = C ∘L L₁) (j : ℕ) :
    (L₂ ^ j) ∘L C = C ∘L (L₁ ^ j) := by
  induction j with
  | zero => ext x; simp
  | succ n ih =>
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_assoc, ih, ← ContinuousLinearMap.comp_assoc, hC,
        ContinuousLinearMap.comp_assoc]

theorem intertwine_zpowCLM {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {T₁ : E₁ →L[ℂ] E₁} {T₂ : E₂ →L[ℂ] E₂}
    (hT₁ : IsUnit T₁) (hT₂ : IsUnit T₂) (C : E₁ →L[ℂ] E₂)
    (hC : T₂ ∘L C = C ∘L T₁) (k : ℤ) :
    zpowCLM T₂ hT₂ k ∘L C = C ∘L zpowCLM T₁ hT₁ k := by
  induction k using Int.induction_on with
  | zero =>
      ext x
      simp
  | succ m ih =>
      rw [zpowCLM_add, zpowCLM_add, zpowCLM_one, zpowCLM_one, ContinuousLinearMap.comp_assoc, hC,
        ← ContinuousLinearMap.comp_assoc, ih, ContinuousLinearMap.comp_assoc]
  | pred m ih =>
      have hneg : zpowCLM T₂ hT₂ (-1) ∘L C = C ∘L zpowCLM T₁ hT₁ (-1) := by
        have hR1 : T₁ ∘L zpowCLM T₁ hT₁ (-1) = 1 := by
          simpa using zpowCLM_comp_neg T₁ hT₁ 1
        have hL2 : zpowCLM T₂ hT₂ (-1) ∘L T₂ = 1 := by
          simpa using zpowCLM_neg_comp T₂ hT₂ 1
        have hcomp1 : C ∘L (1 : E₁ →L[ℂ] E₁) = C := by ext x; simp
        have hcomp2 : (1 : E₂ →L[ℂ] E₂) ∘L C = C := by ext x; simp
        calc zpowCLM T₂ hT₂ (-1) ∘L C
            = zpowCLM T₂ hT₂ (-1) ∘L (C ∘L (T₁ ∘L zpowCLM T₁ hT₁ (-1))) := by
                rw [hR1, hcomp1]
          _ = zpowCLM T₂ hT₂ (-1) ∘L (C ∘L T₁) ∘L zpowCLM T₁ hT₁ (-1) := by
                simp [ContinuousLinearMap.comp_assoc]
          _ = (zpowCLM T₂ hT₂ (-1) ∘L T₂) ∘L C ∘L zpowCLM T₁ hT₁ (-1) := by
                rw [← hC]; simp [ContinuousLinearMap.comp_assoc]
          _ = C ∘L zpowCLM T₁ hT₁ (-1) := by
                rw [hL2, ← ContinuousLinearMap.comp_assoc, hcomp2]
      rw [sub_eq_add_neg, zpowCLM_add, zpowCLM_add, ContinuousLinearMap.comp_assoc, hneg,
        ← ContinuousLinearMap.comp_assoc, ih, ContinuousLinearMap.comp_assoc]

end OperatorPreliminaries

section SubspaceOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The compression $P_{\mathcal{M}} T|_{\mathcal{M}} : \mathcal{M} \to \mathcal{M}$ of a bounded
linear operator $T \in \mathcal{B}(\mathcal{H})$ to a closed subspace $\mathcal{M} \subseteq
\mathcal{H}$. -/
def compression (M : ClosedSubmodule ℂ H) (T : H →L[ℂ] H) : M →L[ℂ] M :=
  M.toSubmodule.orthogonalProjectionOnto ∘L T ∘L M.toSubmodule.subtypeL

theorem compression_def (M : ClosedSubmodule ℂ H) (T : H →L[ℂ] H) :
    compression M T = M.toSubmodule.orthogonalProjectionOnto ∘L T ∘L M.toSubmodule.subtypeL := by
  rfl

@[simp]
theorem coe_compression_apply (M : ClosedSubmodule ℂ H) (T : H →L[ℂ] H) (x : M) :
    (compression M T x : H) = M.toSubmodule.starProjection (T x) := by
  rfl

/-- If $\mathcal{M}$ is $T^*$-invariant, then $(P_{\mathcal{M}} T|_{\mathcal{M}})^j
(P_{\mathcal{M}} x) = P_{\mathcal{M}} (T^j x)$. -/
theorem compression_pow_orthogonalProjectionOnto {M : ClosedSubmodule ℂ H} {T : H →L[ℂ] H}
    (hM : ∀ y ∈ M, T.adjoint y ∈ M) (j : ℕ) (x : H) :
    ((compression M T) ^ j) (M.toSubmodule.orthogonalProjectionOnto x) =
      M.toSubmodule.orthogonalProjectionOnto ((T ^ j) x) := by
  have hstep : ∀ z : H,
      M.toSubmodule.orthogonalProjectionOnto (T (M.toSubmodule.starProjection z)) =
        M.toSubmodule.orthogonalProjectionOnto (T z) := fun z ↦ by
    apply Subtype.ext
    change M.toSubmodule.starProjection (T (M.toSubmodule.starProjection z)) =
      M.toSubmodule.starProjection (T z)
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    have horth : T (M.toSubmodule.starProjection z - z) ∈ M.toSubmoduleᗮ := by
      rw [Submodule.mem_orthogonal]
      intro m hm
      rw [← ContinuousLinearMap.adjoint_inner_left]
      have hz : M.toSubmodule.starProjection z - z ∈ M.toSubmoduleᗮ := by
        rw [← neg_sub, neg_mem_iff]
        exact Submodule.sub_starProjection_mem_orthogonal z
      exact (Submodule.mem_orthogonal _ _).mp hz _ (hM m hm)
    exact Submodule.eq_starProjection_of_mem_orthogonal (zero_mem _) (by simpa using horth)
  induction j with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
      exact hstep ((T ^ n) x)

/-- Restriction $T|_{\mathcal{M}} : \mathcal{M} \to \mathcal{M}$ of a bounded operator $T$ to a
closed $T$-invariant subspace $\mathcal{M}$. -/
def restrictClosed (M : ClosedSubmodule ℂ H) (T : H →L[ℂ] H) (_hM : ∀ x ∈ M, T x ∈ M) :
    M →L[ℂ] M :=
  compression M T

theorem restrictClosed_def (M : ClosedSubmodule ℂ H) (T : H →L[ℂ] H) (hM : ∀ x ∈ M, T x ∈ M) :
    restrictClosed M T hM = compression M T := by
  rfl

@[simp]
theorem coe_restrictClosed_apply (M : ClosedSubmodule ℂ H) (T : H →L[ℂ] H)
    (hM : ∀ x ∈ M, T x ∈ M) (x : M) :
    (restrictClosed M T hM x : H) = T x :=
  Submodule.starProjection_eq_self_iff.mpr (hM x x.2)

theorem isUnit_restrictClosed_of_isReducing_unitary {M : ClosedSubmodule ℂ H} {U : H →L[ℂ] H}
    (hRed : M.toSubmodule.IsReducing U.toLinearMap)
    (hU₁ : U ∘L U.adjoint = 1) (hU₂ : U.adjoint ∘L U = 1) :
    IsUnit (restrictClosed M U (fun _ hx ↦ hRed.mem_invtSubmodule hx)) := by
  have hAdjRed := ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp hRed
  let uM := restrictClosed M U (fun _ hx ↦ hAdjRed.1 hx)
  let vM := restrictClosed M U.adjoint (fun _ hx ↦ hAdjRed.2 hx)
  refine ⟨⟨uM, vM, ?_, ?_⟩, rfl⟩
  · apply ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
    have hx := congrArg (fun A : H →L[ℂ] H ↦ A x) hU₁
    simpa [uM, vM, mul_apply_eq_comp] using hx
  · apply ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
    have hx := congrArg (fun A : H →L[ℂ] H ↦ A x) hU₂
    simpa [uM, vM, mul_apply_eq_comp] using hx

theorem zpowCLM_restrictClosed_orthogonalProjectionOnto {M : ClosedSubmodule ℂ H} {U : H →L[ℂ] H}
    (hU : IsUnit U) (hRed : M.toSubmodule.IsReducing U.toLinearMap)
    (hUM : IsUnit (restrictClosed M U (fun _ hx ↦ hRed.mem_invtSubmodule hx))) (k : ℤ) (x : H) :
    zpowCLM (restrictClosed M U (fun _ hx ↦ hRed.mem_invtSubmodule hx)) hUM k
        (M.toSubmodule.orthogonalProjectionOnto x) =
      M.toSubmodule.orthogonalProjectionOnto (zpowCLM U hU k x) := by
  have hcomm : Commute M.toSubmodule.starProjection U :=
    Submodule.isReducing_coe_iff_commute_starProjection.mp hRed
  have hcomm_zpow : Commute (zpowCLM U hU k) M.toSubmodule.starProjection :=
    commute_zpowCLM_left hU hcomm.symm k
  let hInvM : ∀ y ∈ M, U y ∈ M := fun _ hx ↦ hRed.mem_invtSubmodule hx
  let uM := restrictClosed M U hInvM
  have hcoe : ∀ (j : ℤ) (m : M), (zpowCLM uM hUM j m : H) = zpowCLM U hU j (m : H) := by
    have hinv : ∀ m : M, (zpowCLM uM hUM (-1) m : H) = zpowCLM U hU (-1) (m : H) := fun m ↦ by
      have h1 : U (zpowCLM uM hUM (-1) m : H) = U (zpowCLM U hU (-1) (m : H)) := by
        have hm : uM (zpowCLM uM hUM (-1) m) = m := by
          have h := congrArg (fun A : M →L[ℂ] M ↦ A m) (zpowCLM_comp_neg uM hUM 1)
          rwa [zpowCLM_one, ContinuousLinearMap.comp_apply, one_apply_eq_self] at h
        have hUm : U (zpowCLM U hU (-1) (m : H)) = (m : H) := by
          have h := congrArg (fun A : H →L[ℂ] H ↦ A (m : H)) (zpowCLM_comp_neg U hU 1)
          rwa [zpowCLM_one, ContinuousLinearMap.comp_apply, one_apply_eq_self] at h
        rw [← coe_restrictClosed_apply M U hInvM, hm, hUm]
      have hinj := congrArg (fun v ↦ zpowCLM U hU (-1) v) h1
      have hL : zpowCLM U hU (-1) ∘L U = 1 := by
        simpa using zpowCLM_neg_comp U hU 1
      have hinj' : (zpowCLM U hU (-1) ∘L U) (zpowCLM uM hUM (-1) m : H) =
          (zpowCLM U hU (-1) ∘L U) (zpowCLM U hU (-1) (m : H)) := hinj
      rwa [hL, one_apply_eq_self, one_apply_eq_self] at hinj'
    intro j
    induction j using Int.induction_on with
    | zero => intro m; simp
    | succ n ih =>
        intro m
        rw [zpowCLM_add, zpowCLM_add, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, zpowCLM_one, zpowCLM_one, ih, coe_restrictClosed_apply]
    | pred n ih =>
        intro m
        rw [sub_eq_add_neg, zpowCLM_add, zpowCLM_add, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, ih, hinv]
  apply Subtype.ext
  rw [hcoe k]
  change zpowCLM U hU k (M.toSubmodule.starProjection x) =
    M.toSubmodule.starProjection (zpowCLM U hU k x)
  exact congrArg (fun A : H →L[ℂ] H ↦ A x) hcomm_zpow.eq

/-- Orthogonal projection of any `HilbertBasis` onto a closed subspace $\mathcal{M}$ forms a
Parseval frame of $\mathcal{M}$. -/
theorem isParsevalFrame_orthogonalProjectionOnto_hilbertBasis {ι : Type*}
    (M : ClosedSubmodule ℂ H) (b : HilbertBasis ι ℂ H) :
    IsParsevalFrame ℂ (fun i ↦ M.toSubmodule.orthogonalProjectionOnto (b i)) := by
  have hb := b.isParsevalFrame
  rw [isParsevalFrame_iff, isHilbertFrame_iff] at hb ⊢
  refine ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩
  have hinner : (fun i ↦ ‖⟪M.toSubmodule.orthogonalProjectionOnto (b i), x⟫_ℂ‖ ^ 2) =
      fun i ↦ ‖⟪b i, (x : H)⟫_ℂ‖ ^ 2 := by
    ext i
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right x (b i)]
  rw [hinner]
  simpa only [Submodule.norm_coe] using hb.2.2 (x : H)

end SubspaceOperators

/-! ### 2. Orbits, Similarity, Unitary Equivalence, and Frame-Tuple Predicates -/

/-- Canonical orthonormal Hilbert basis $\{\varepsilon_i\}_{i \in I}$ of $\ell^2(I)$ sending $i$
to `lp.single 2 i 1`. -/
def seqBasis (I : Type*) : HilbertBasis I ℂ (lp (fun _ : I ↦ ℂ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : I ↦ ℂ) 2))

theorem seqBasis_def (I : Type*) :
    seqBasis I = HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : I ↦ ℂ) 2)) := by
  rfl

@[simp]
theorem seqBasis_repr (I : Type*) :
    (seqBasis I).repr = LinearIsometryEquiv.refl ℂ (lp (fun _ : I ↦ ℂ) 2) := by
  rfl

theorem seqBasis_apply (I : Type*) [DecidableEq I] (i : I) :
    seqBasis I i = lp.single 2 i (1 : ℂ) := by
  rw [← (seqBasis I).repr_symm_single i, seqBasis_repr]
  rfl

/-- Unilateral iteration family $\{T^k L^j w_i\}_{(k, j, i) \in \mathbb{Z} \times \mathbb{N} \times
I}$ for an invertible operator $T$ and bounded operator $L$. -/
def unilateralOrbit {H I : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (w : I → H) : ℤ × ℕ × I → H :=
  fun p ↦ zpowCLM T hT p.1 ((L ^ p.2.1) (w p.2.2))

theorem unilateralOrbit_def {H I : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (w : I → H) :
    unilateralOrbit T hT L w = fun p ↦ zpowCLM T hT p.1 ((L ^ p.2.1) (w p.2.2)) := by
  rfl

@[simp]
theorem unilateralOrbit_apply {H I : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (w : I → H) (k : ℤ) (j : ℕ) (i : I) :
    unilateralOrbit T hT L w (k, j, i) = zpowCLM T hT k ((L ^ j) (w i)) := by
  rfl

/-- Bilateral iteration family $\{T^k L^j w_i\}_{(k, j, i) \in \mathbb{Z} \times \mathbb{Z} \times
I}$ for invertible operators $T$ and $L$. -/
def bilateralOrbit {H I : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (hL : IsUnit L) (w : I → H) :
    ℤ × ℤ × I → H :=
  fun p ↦ zpowCLM T hT p.1 (zpowCLM L hL p.2.1 (w p.2.2))

theorem bilateralOrbit_def {H I : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (hL : IsUnit L) (w : I → H) :
    bilateralOrbit T hT L hL w = fun p ↦ zpowCLM T hT p.1 (zpowCLM L hL p.2.1 (w p.2.2)) := by
  rfl

@[simp]
theorem bilateralOrbit_apply {H I : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (hL : IsUnit L) (w : I → H)
    (k j : ℤ) (i : I) :
    bilateralOrbit T hT L hL w (k, j, i) = zpowCLM T hT k (zpowCLM L hL j (w i)) := by
  rfl

section SimilarityPredicates

variable {H₁ H₂ H₃ H I : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
variable [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Two operator-generator systems $(\mathcal{H}_1, T_1, L_1, \{v_i\}_{i \in I})$ and
$(\mathcal{H}_2, T_2, L_2, \{w_i\}_{i \in I})$ are *similar* if a bounded linear isomorphism
$C : \mathcal{H}_1 \simeq_L \mathcal{H}_2$ maps each $v_i$ to $w_i$ and intertwines $(T_1, L_1)$
with $(T_2, L_2)$. -/
def AreSimilar (T₁ L₁ : H₁ →L[ℂ] H₁) (v : I → H₁) (T₂ L₂ : H₂ →L[ℂ] H₂) (w : I → H₂) : Prop :=
  ∃ C : H₁ ≃L[ℂ] H₂, (∀ i, C (v i) = w i) ∧
    T₂ ∘L C.toContinuousLinearMap = C.toContinuousLinearMap ∘L T₁ ∧
    L₂ ∘L C.toContinuousLinearMap = C.toContinuousLinearMap ∘L L₁

theorem areSimilar_def (T₁ L₁ : H₁ →L[ℂ] H₁) (v : I → H₁) (T₂ L₂ : H₂ →L[ℂ] H₂) (w : I → H₂) :
    AreSimilar T₁ L₁ v T₂ L₂ w =
      (∃ C : H₁ ≃L[ℂ] H₂, (∀ i, C (v i) = w i) ∧
        T₂ ∘L C.toContinuousLinearMap = C.toContinuousLinearMap ∘L T₁ ∧
        L₂ ∘L C.toContinuousLinearMap = C.toContinuousLinearMap ∘L L₁) := by
  rfl

@[simp, grind =]
theorem areSimilar_iff {T₁ L₁ : H₁ →L[ℂ] H₁} {v : I → H₁} {T₂ L₂ : H₂ →L[ℂ] H₂} {w : I → H₂} :
    AreSimilar T₁ L₁ v T₂ L₂ w ↔
      ∃ C : H₁ ≃L[ℂ] H₂, (∀ i, C (v i) = w i) ∧
        T₂ ∘L C.toContinuousLinearMap = C.toContinuousLinearMap ∘L T₁ ∧
        L₂ ∘L C.toContinuousLinearMap = C.toContinuousLinearMap ∘L L₁ :=
  Iff.rfl

/-- Two operator-generator systems are *unitarily equivalent* if a surjective linear isometry
$U : \mathcal{H}_1 \simeq_{\ell i} \mathcal{H}_2$ maps each $v_i$ to $w_i$ and intertwines
$(T_1, L_1)$ with $(T_2, L_2)$. -/
def AreUnitarilyEquivalent (T₁ L₁ : H₁ →L[ℂ] H₁) (v : I → H₁)
    (T₂ L₂ : H₂ →L[ℂ] H₂) (w : I → H₂) : Prop :=
  ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, (∀ i, U (v i) = w i) ∧
    T₂ ∘L U.toContinuousLinearEquiv.toContinuousLinearMap =
      U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T₁ ∧
    L₂ ∘L U.toContinuousLinearEquiv.toContinuousLinearMap =
      U.toContinuousLinearEquiv.toContinuousLinearMap ∘L L₁

theorem areUnitarilyEquivalent_def (T₁ L₁ : H₁ →L[ℂ] H₁) (v : I → H₁)
    (T₂ L₂ : H₂ →L[ℂ] H₂) (w : I → H₂) :
    AreUnitarilyEquivalent T₁ L₁ v T₂ L₂ w =
      (∃ U : H₁ ≃ₗᵢ[ℂ] H₂, (∀ i, U (v i) = w i) ∧
        T₂ ∘L U.toContinuousLinearEquiv.toContinuousLinearMap =
          U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T₁ ∧
        L₂ ∘L U.toContinuousLinearEquiv.toContinuousLinearMap =
          U.toContinuousLinearEquiv.toContinuousLinearMap ∘L L₁) := by
  rfl

@[simp, grind =]
theorem areUnitarilyEquivalent_iff {T₁ L₁ : H₁ →L[ℂ] H₁} {v : I → H₁}
    {T₂ L₂ : H₂ →L[ℂ] H₂} {w : I → H₂} :
    AreUnitarilyEquivalent T₁ L₁ v T₂ L₂ w ↔
      ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, (∀ i, U (v i) = w i) ∧
        T₂ ∘L U.toContinuousLinearEquiv.toContinuousLinearMap =
          U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T₁ ∧
        L₂ ∘L U.toContinuousLinearEquiv.toContinuousLinearMap =
          U.toContinuousLinearEquiv.toContinuousLinearMap ∘L L₁ :=
  Iff.rfl

/-- Reflexivity of `AreSimilar`. -/
theorem AreSimilar.refl (T L : H →L[ℂ] H) (w : I → H) :
    AreSimilar T L w T L w :=
  ⟨ContinuousLinearEquiv.refl ℂ H, fun _ ↦ rfl, by ext; rfl, by ext; rfl⟩

/-- Symmetry of `AreSimilar`. -/
theorem AreSimilar.symm {T₁ L₁ : H₁ →L[ℂ] H₁} {v : I → H₁} {T₂ L₂ : H₂ →L[ℂ] H₂} {w : I → H₂}
    (h : AreSimilar T₁ L₁ v T₂ L₂ w) : AreSimilar T₂ L₂ w T₁ L₁ v := by
  rcases h with ⟨C, hv, hT, hL⟩
  refine ⟨C.symm, fun i ↦ by rw [← hv i]; simp, ?_, ?_⟩
  · ext x
    have hx := congrArg (fun A : H₁ →L[ℂ] H₂ ↦ C.symm (A (C.symm x))) hT
    simpa using hx.symm
  · ext x
    have hx := congrArg (fun A : H₁ →L[ℂ] H₂ ↦ C.symm (A (C.symm x))) hL
    simpa using hx.symm

/-- Transitivity of `AreSimilar`. -/
theorem AreSimilar.trans {T₁ L₁ : H₁ →L[ℂ] H₁} {v : I → H₁} {T₂ L₂ : H₂ →L[ℂ] H₂} {w : I → H₂}
    {T₃ L₃ : H₃ →L[ℂ] H₃} {u : I → H₃} (h₁₂ : AreSimilar T₁ L₁ v T₂ L₂ w)
    (h₂₃ : AreSimilar T₂ L₂ w T₃ L₃ u) : AreSimilar T₁ L₁ v T₃ L₃ u := by
  rcases h₁₂ with ⟨C₁, hv₁, hT₁, hL₁⟩
  rcases h₂₃ with ⟨C₂, hv₂, hT₂, hL₂⟩
  refine ⟨C₁.trans C₂, fun i ↦ by simp [hv₁ i, hv₂ i], ?_, ?_⟩
  · ext x
    have hx₁ := congrArg (fun A : H₁ →L[ℂ] H₂ ↦ C₂ (A x)) hT₁
    have hx₂ := congrArg (fun A : H₂ →L[ℂ] H₃ ↦ A (C₁ x)) hT₂
    simpa using hx₂.trans hx₁
  · ext x
    have hx₁ := congrArg (fun A : H₁ →L[ℂ] H₂ ↦ C₂ (A x)) hL₁
    have hx₂ := congrArg (fun A : H₂ →L[ℂ] H₃ ↦ A (C₁ x)) hL₂
    simpa using hx₂.trans hx₁

/-- Unitary equivalence implies similarity. -/
theorem AreUnitarilyEquivalent.areSimilar {T₁ L₁ : H₁ →L[ℂ] H₁} {v : I → H₁}
    {T₂ L₂ : H₂ →L[ℂ] H₂} {w : I → H₂} (h : AreUnitarilyEquivalent T₁ L₁ v T₂ L₂ w) :
    AreSimilar T₁ L₁ v T₂ L₂ w := by
  rcases h with ⟨U, hv, hT, hL⟩
  exact ⟨U.toContinuousLinearEquiv, hv, hT, hL⟩

/-- Reflexivity of `AreUnitarilyEquivalent`. -/
theorem AreUnitarilyEquivalent.refl (T L : H →L[ℂ] H) (w : I → H) :
    AreUnitarilyEquivalent T L w T L w :=
  ⟨LinearIsometryEquiv.refl ℂ H, fun _ ↦ rfl, by ext; rfl, by ext; rfl⟩

/-- Symmetry of `AreUnitarilyEquivalent`. -/
theorem AreUnitarilyEquivalent.symm {T₁ L₁ : H₁ →L[ℂ] H₁} {v : I → H₁}
    {T₂ L₂ : H₂ →L[ℂ] H₂} {w : I → H₂} (h : AreUnitarilyEquivalent T₁ L₁ v T₂ L₂ w) :
    AreUnitarilyEquivalent T₂ L₂ w T₁ L₁ v := by
  rcases h with ⟨U, hv, hT, hL⟩
  refine ⟨U.symm, fun i ↦ by rw [← hv i]; simp, ?_, ?_⟩
  · ext x
    have hx := congrArg (fun A : H₁ →L[ℂ] H₂ ↦ U.symm (A (U.symm x))) hT
    simpa using hx.symm
  · ext x
    have hx := congrArg (fun A : H₁ →L[ℂ] H₂ ↦ U.symm (A (U.symm x))) hL
    simpa using hx.symm

/-- Transitivity of `AreUnitarilyEquivalent`. -/
theorem AreUnitarilyEquivalent.trans {T₁ L₁ : H₁ →L[ℂ] H₁} {v : I → H₁}
    {T₂ L₂ : H₂ →L[ℂ] H₂} {w : I → H₂} {T₃ L₃ : H₃ →L[ℂ] H₃} {u : I → H₃}
    (h₁₂ : AreUnitarilyEquivalent T₁ L₁ v T₂ L₂ w)
    (h₂₃ : AreUnitarilyEquivalent T₂ L₂ w T₃ L₃ u) :
    AreUnitarilyEquivalent T₁ L₁ v T₃ L₃ u := by
  rcases h₁₂ with ⟨U₁, hv₁, hT₁, hL₁⟩
  rcases h₂₃ with ⟨U₂, hv₂, hT₂, hL₂⟩
  refine ⟨U₁.trans U₂, fun i ↦ by simp [hv₁ i, hv₂ i], ?_, ?_⟩
  · ext x
    have hx₁ := congrArg (fun A : H₁ →L[ℂ] H₂ ↦ U₂ (A x)) hT₁
    have hx₂ := congrArg (fun A : H₂ →L[ℂ] H₃ ↦ A (U₁ x)) hT₂
    simpa using hx₂.trans hx₁
  · ext x
    have hx₁ := congrArg (fun A : H₁ →L[ℂ] H₂ ↦ U₂ (A x)) hL₁
    have hx₂ := congrArg (fun A : H₂ →L[ℂ] H₃ ↦ A (U₁ x)) hL₂
    simpa using hx₂.trans hx₁

/-- A unilateral system $(\mathcal{H}, T, L, \{w_i\}_{i \in I})$ is Bessel if
$\{T^k L^j w_i\}_{k \in \mathbb{Z}, j \in \mathbb{N}, i \in I}$ is a Bessel sequence. -/
def IsUnilateralBessel (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (w : I → H) : Prop :=
  ∃ B : ℝ, IsBesselFamily ℂ (unilateralOrbit T hT L w) B

theorem isUnilateralBessel_def (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (w : I → H) :
    IsUnilateralBessel T hT L w = ∃ B : ℝ, IsBesselFamily ℂ (unilateralOrbit T hT L w) B := by
  rfl

@[simp, grind =]
theorem isUnilateralBessel_iff {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {w : I → H} :
    IsUnilateralBessel T hT L w ↔ ∃ B : ℝ, IsBesselFamily ℂ (unilateralOrbit T hT L w) B :=
  Iff.rfl

/-- $(\mathcal{H}, T, L, \{w_i\}_{i \in I})$ is a *unilateral frame-tuple* if
$\{T^k L^j w_i\}_{k \in \mathbb{Z}, j \in \mathbb{N}, i \in I}$ forms a frame of $\mathcal{H}$. -/
def IsUnilateralFrame (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (w : I → H) : Prop :=
  ∃ A B : ℝ, IsHilbertFrame ℂ (unilateralOrbit T hT L w) A B

theorem isUnilateralFrame_def (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (w : I → H) :
    IsUnilateralFrame T hT L w = ∃ A B : ℝ, IsHilbertFrame ℂ (unilateralOrbit T hT L w) A B := by
  rfl

@[simp, grind =]
theorem isUnilateralFrame_iff {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {w : I → H} :
    IsUnilateralFrame T hT L w ↔ ∃ A B : ℝ, IsHilbertFrame ℂ (unilateralOrbit T hT L w) A B :=
  Iff.rfl

/-- $(\mathcal{H}, T, L, \{w_i\}_{i \in I})$ is a *unilateral Parseval-tuple* if
$\{T^k L^j w_i\}_{k \in \mathbb{Z}, j \in \mathbb{N}, i \in I}$ forms a Parseval frame. -/
def IsUnilateralParseval (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (w : I → H) : Prop :=
  IsParsevalFrame ℂ (unilateralOrbit T hT L w)

theorem isUnilateralParseval_def (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (w : I → H) :
    IsUnilateralParseval T hT L w = IsParsevalFrame ℂ (unilateralOrbit T hT L w) := by
  rfl

@[simp, grind =]
theorem isUnilateralParseval_iff {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {w : I → H} :
    IsUnilateralParseval T hT L w ↔ IsParsevalFrame ℂ (unilateralOrbit T hT L w) :=
  Iff.rfl

/-- $(\mathcal{H}, T, L, \{w_i\}_{i \in I})$ is a *unilateral Riesz-tuple* if
$\{T^k L^j w_i\}_{k \in \mathbb{Z}, j \in \mathbb{N}, i \in I}$ forms a Riesz basis. -/
def IsUnilateralRiesz (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (w : I → H) : Prop :=
  ∃ A B : ℝ, IsRieszBasis ℂ (unilateralOrbit T hT L w) A B

theorem isUnilateralRiesz_def (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (w : I → H) :
    IsUnilateralRiesz T hT L w = ∃ A B : ℝ, IsRieszBasis ℂ (unilateralOrbit T hT L w) A B := by
  rfl

@[simp, grind =]
theorem isUnilateralRiesz_iff {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {w : I → H} :
    IsUnilateralRiesz T hT L w ↔ ∃ A B : ℝ, IsRieszBasis ℂ (unilateralOrbit T hT L w) A B :=
  Iff.rfl

/-- A bilateral system $(\mathcal{H}, T, L, \{w_i\}_{i \in I})$ is Bessel if
$\{T^k L^j w_i\}_{k, j \in \mathbb{Z}, i \in I}$ is a Bessel sequence. -/
def IsBilateralBessel (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (hL : IsUnit L)
    (w : I → H) : Prop :=
  ∃ B : ℝ, IsBesselFamily ℂ (bilateralOrbit T hT L hL w) B

theorem isBilateralBessel_def (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (hL : IsUnit L)
    (w : I → H) :
    IsBilateralBessel T hT L hL w = ∃ B : ℝ, IsBesselFamily ℂ (bilateralOrbit T hT L hL w) B := by
  rfl

@[simp, grind =]
theorem isBilateralBessel_iff {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {hL : IsUnit L}
    {w : I → H} :
    IsBilateralBessel T hT L hL w ↔ ∃ B : ℝ, IsBesselFamily ℂ (bilateralOrbit T hT L hL w) B :=
  Iff.rfl

/-- $(\mathcal{H}, T, L, \{w_i\}_{i \in I})$ is a *bilateral frame-tuple* if
$\{T^k L^j w_i\}_{k, j \in \mathbb{Z}, i \in I}$ forms a frame of $\mathcal{H}$. -/
def IsBilateralFrame (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (hL : IsUnit L)
    (w : I → H) : Prop :=
  ∃ A B : ℝ, IsHilbertFrame ℂ (bilateralOrbit T hT L hL w) A B

theorem isBilateralFrame_def (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (hL : IsUnit L)
    (w : I → H) :
    IsBilateralFrame T hT L hL w =
      ∃ A B : ℝ, IsHilbertFrame ℂ (bilateralOrbit T hT L hL w) A B := by
  rfl

@[simp, grind =]
theorem isBilateralFrame_iff {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {hL : IsUnit L}
    {w : I → H} :
    IsBilateralFrame T hT L hL w ↔
      ∃ A B : ℝ, IsHilbertFrame ℂ (bilateralOrbit T hT L hL w) A B :=
  Iff.rfl

/-- $(\mathcal{H}, T, L, \{w_i\}_{i \in I})$ is a *bilateral Parseval-tuple* if
$\{T^k L^j w_i\}_{k, j \in \mathbb{Z}, i \in I}$ forms a Parseval frame of $\mathcal{H}$. -/
def IsBilateralParseval (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (hL : IsUnit L)
    (w : I → H) : Prop :=
  IsParsevalFrame ℂ (bilateralOrbit T hT L hL w)

theorem isBilateralParseval_def (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (hL : IsUnit L)
    (w : I → H) :
    IsBilateralParseval T hT L hL w = IsParsevalFrame ℂ (bilateralOrbit T hT L hL w) := by
  rfl

@[simp, grind =]
theorem isBilateralParseval_iff {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {hL : IsUnit L}
    {w : I → H} :
    IsBilateralParseval T hT L hL w ↔ IsParsevalFrame ℂ (bilateralOrbit T hT L hL w) :=
  Iff.rfl

/-- $(\mathcal{H}, T, L, \{w_i\}_{i \in I})$ is a *bilateral Riesz-tuple* if
$\{T^k L^j w_i\}_{k, j \in \mathbb{Z}, i \in I}$ forms a Riesz basis of $\mathcal{H}$. -/
def IsBilateralRiesz (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (hL : IsUnit L)
    (w : I → H) : Prop :=
  ∃ A B : ℝ, IsRieszBasis ℂ (bilateralOrbit T hT L hL w) A B

theorem isBilateralRiesz_def (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (hL : IsUnit L)
    (w : I → H) :
    IsBilateralRiesz T hT L hL w = ∃ A B : ℝ, IsRieszBasis ℂ (bilateralOrbit T hT L hL w) A B := by
  rfl

@[simp, grind =]
theorem isBilateralRiesz_iff {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {hL : IsUnit L}
    {w : I → H} :
    IsBilateralRiesz T hT L hL w ↔ ∃ A B : ℝ, IsRieszBasis ℂ (bilateralOrbit T hT L hL w) A B :=
  Iff.rfl

end SimilarityPredicates

section OrbitIntertwining

variable {E₁ E₂ I : Type*}
variable [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
variable [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]

/-- Intertwining operators map unilateral orbits to unilateral orbits. -/
theorem map_unilateralOrbit {T₁ L₁ : E₁ →L[ℂ] E₁} {T₂ L₂ : E₂ →L[ℂ] E₂}
    (hT₁ : IsUnit T₁) (hT₂ : IsUnit T₂) {v : I → E₁} {w : I → E₂} (C : E₁ →L[ℂ] E₂)
    (hv : ∀ i, C (v i) = w i) (hT : T₂ ∘L C = C ∘L T₁) (hL : L₂ ∘L C = C ∘L L₁)
    (p : ℤ × ℕ × I) :
    C (unilateralOrbit T₁ hT₁ L₁ v p) = unilateralOrbit T₂ hT₂ L₂ w p := by
  rcases p with ⟨k, j, i⟩
  simp only [unilateralOrbit_apply]
  have hk := congrArg (fun A : E₁ →L[ℂ] E₂ ↦ A ((L₁ ^ j) (v i)))
    (intertwine_zpowCLM hT₁ hT₂ C hT k)
  have hj := congrArg (fun A : E₁ →L[ℂ] E₂ ↦ zpowCLM T₂ hT₂ k (A (v i)))
    (intertwine_pow C hL j)
  simpa [hv i] using hk.symm.trans hj.symm

/-- Intertwining operators map bilateral orbits to bilateral orbits. -/
theorem map_bilateralOrbit {T₁ L₁ : E₁ →L[ℂ] E₁} {T₂ L₂ : E₂ →L[ℂ] E₂}
    (hT₁ : IsUnit T₁) (hL₁ : IsUnit L₁) (hT₂ : IsUnit T₂) (hL₂ : IsUnit L₂)
    {v : I → E₁} {w : I → E₂} (C : E₁ →L[ℂ] E₂) (hv : ∀ i, C (v i) = w i)
    (hT : T₂ ∘L C = C ∘L T₁) (hL : L₂ ∘L C = C ∘L L₁) (p : ℤ × ℤ × I) :
    C (bilateralOrbit T₁ hT₁ L₁ hL₁ v p) = bilateralOrbit T₂ hT₂ L₂ hL₂ w p := by
  rcases p with ⟨k, j, i⟩
  simp only [bilateralOrbit_apply]
  have hk := congrArg (fun A : E₁ →L[ℂ] E₂ ↦ A (zpowCLM L₁ hL₁ j (v i)))
    (intertwine_zpowCLM hT₁ hT₂ C hT k)
  have hj := congrArg (fun A : E₁ →L[ℂ] E₂ ↦ zpowCLM T₂ hT₂ k (A (v i)))
    (intertwine_zpowCLM hL₁ hL₂ C hL j)
  simpa [hv i] using hk.symm.trans hj.symm

end OrbitIntertwining

end Papers.arxiv_2206_11660

