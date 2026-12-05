module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sibaprasad Barik, Bappa Bisai, "A
   generalization of Ando's dilation, and isometric dilations for a class of tuples of
   $q$-commuting contractions", arXiv:2210.10617, https://arxiv.org/abs/2210.10617. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorDilation.BrehmerDilation
public import PaperLib.Analysis.OperatorDilation.HardyMultidisk

import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Definitions for $Q$-Commuting Pairs and $q$-Commuting Operator Tuples

This module formalizes the foundational definitions, operator classes, defect operators, and
Hardy-space rotational shifts from `arXiv:2210.10617v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_10617.IsQSystem`, `Papers.arxiv_2210_10617.IsQCommuting`,
  `Papers.arxiv_2210_10617.antiCommutingSystem`, `Papers.arxiv_2210_10617.IsAntiCommuting`:
  unimodular conjugate-symmetric commutation matrices $q$, $q$-commuting tuples, and
  anti-commuting tuples.
- `Papers.arxiv_2210_10617.IsOpQCommuting`, `Papers.arxiv_2210_10617.contractionDefect`:
  operator $Q$-commuting pairs $(T_1, T_2)$ and single-contraction defect operators
  $D_T = (I - T^* T)^{1/2}$.
- `Papers.arxiv_2210_10617.qContractionClass`, `Papers.arxiv_2210_10617.orderedSubsetProd`,
  `Papers.arxiv_2210_10617.orderedTuplePow`, `Papers.arxiv_2210_10617.subtupleSzegoInv`,
  `Papers.arxiv_2210_10617.szegoInv`, `Papers.arxiv_2210_10617.SatisfiesSzegoPositivity`,
  `Papers.arxiv_2210_10617.IsDoublyQCommuting`,
  `Papers.arxiv_2210_10617.SatisfiesBrehmerPositivity`,
  `Papers.arxiv_2210_10617.brehmerQClass`, `Papers.arxiv_2210_10617.szegoDefectOp`,
  `Papers.arxiv_2210_10617.szegoDefectSpace`, `Papers.arxiv_2210_10617.subtupleDefectOp`,
  `Papers.arxiv_2210_10617.subtupleDefectSpace`: the classes $\mathcal{T}^{q,n}(\mathcal{H})$
  and $\mathfrak{B}^{q,n}(\mathcal{H})$, ordered operator products $T_F$ and $T^{\bm{k}}$,
  Szegő and Brehmer defect operators, and defect spaces.
- `Papers.arxiv_2210_10617.qSqrt`, `Papers.arxiv_2210_10617.monomialWeight`,
  `Papers.arxiv_2210_10617.hardyRotation`, `Papers.arxiv_2210_10617.rotationalOp`,
  `Papers.arxiv_2210_10617.rotationalShift`, `Papers.arxiv_2210_10617.hardyCoeffCLM`:
  conjugate-symmetric unimodular square roots $[q]_m$, diagonal rotation unitaries $R_{[q]_m}$,
  rotational shifts $M_{z_m} R_{[q]_m}$, and coefficient operators $I \otimes A$ on
  vector-valued multidisk Hardy spaces.

## Source correspondence

- `main.tex` (`arXiv:2210.10617v1`):
  - `\label{qcommute}` (lines 216–218): `IsQSystem`, `IsQCommuting`, `antiCommutingSystem`,
    `IsAntiCommuting`.
  - `\label{Q com}` (lines 227–231): `IsOpQCommuting`.
  - Lines 528–530, 558–572, 601–617, 720, 725–727, 779, 793–808: `qContractionClass`,
    `orderedSubsetProd`, `orderedTuplePow`, `szegoInv`, `SatisfiesSzegoPositivity`,
    `IsDoublyQCommuting`, `qSqrt`, `rotationalOp`, `rotationalShift`,
    `SatisfiesBrehmerPositivity`, `brehmerQClass`, `subtupleSzegoInv`, `subtupleDefectOp`,
    `subtupleDefectSpace`.

## Formalization Notes

- Definition of doubly $q$-commuting tuples (`main.tex` lines 570–572): `IsDoublyQCommuting`
  requires $T_i T_j^* = \overline{q(i,j)} T_j^* T_i$ for $i \neq j$, matching standard operator
  theory and Proposition 3.3(iv); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2210_10617

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace InnerProduct ENNReal

universe u

/-! ### Section 1: $q$-commuting tuples and $Q$-commuting pairs -/

/-- A function $q : \{1,\dots,n\} \times \{1,\dots,n\} \to \mathbb{C}$ is a unimodular
conjugate-symmetric commutation matrix if $|q(i,j)| = 1$, $q(i,i) = 1$, and
$q(i,j) = \overline{q(j,i)}$ for all $i, j$. -/
def IsQSystem {n : ℕ} (q : Fin n → Fin n → ℂ) : Prop :=
  (∀ i j, ‖q i j‖ = 1) ∧ (∀ i, q i i = 1) ∧ ∀ i j, q i j = starRingEnd ℂ (q j i)

theorem isQSystem_def {n : ℕ} (q : Fin n → Fin n → ℂ) :
    IsQSystem q =
      ((∀ i j, ‖q i j‖ = 1) ∧ (∀ i, q i i = 1) ∧ ∀ i j, q i j = starRingEnd ℂ (q j i)) := by
  rfl

@[simp]
theorem isQSystem_iff {n : ℕ} {q : Fin n → Fin n → ℂ} :
    IsQSystem q ↔
      (∀ i j, ‖q i j‖ = 1) ∧ (∀ i, q i i = 1) ∧ ∀ i j, q i j = starRingEnd ℂ (q j i) := by
  rfl

theorem IsQSystem.norm_eq_one {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q) (i j : Fin n) :
    ‖q i j‖ = 1 := by
  exact hq.1 i j

theorem IsQSystem.diag {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q) (i : Fin n) :
    q i i = 1 := by
  exact hq.2.1 i

theorem IsQSystem.symm_conj {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q) (i j : Fin n) :
    q i j = starRingEnd ℂ (q j i) := by
  exact hq.2.2 i j

theorem IsQSystem.conj_eq_symm {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q) (i j : Fin n) :
    starRingEnd ℂ (q i j) = q j i := by
  have h := congrArg (starRingEnd ℂ) (hq.symm_conj i j)
  rw [Complex.conj_conj] at h
  exact h

theorem IsQSystem.ne_zero {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q) (i j : Fin n) :
    q i j ≠ 0 := by
  intro h0
  have hn := hq.norm_eq_one i j
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

theorem IsQSystem.mul_conj_self {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q) (i j : Fin n) :
    q i j * starRingEnd ℂ (q i j) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hq.norm_eq_one i j, one_pow, Complex.ofReal_one]

theorem IsQSystem.conj_mul_self {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q) (i j : Fin n) :
    starRingEnd ℂ (q i j) * q i j = 1 := by
  rw [mul_comm, hq.mul_conj_self i j]

theorem IsQSystem.mul_symm {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q) (i j : Fin n) :
    q i j * q j i = 1 := by
  rw [← hq.conj_eq_symm i j, hq.mul_conj_self i j]

/-- Restricting a unimodular conjugate-symmetric commutation matrix along any index map preserves
`IsQSystem`. -/
theorem IsQSystem.comp_map {n r : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q)
    (f : Fin r → Fin n) :
    IsQSystem (fun a b ↦ q (f a) (f b)) := by
  exact ⟨fun a b ↦ hq.norm_eq_one (f a) (f b), fun a ↦ hq.diag (f a),
    fun a b ↦ hq.symm_conj (f a) (f b)⟩

/-- An $n$-tuple of bounded operators $T = (T_1,\dots,T_n)$ on a complex Hilbert space $H$ is
$q$-commuting if $T_i T_j = q(i,j) T_j T_i$ for all $i, j$. -/
def IsQCommuting {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    (q : Fin n → Fin n → ℂ) (T : Fin n → H →L[ℂ] H) : Prop :=
  ∀ i j, T i ∘L T j = q i j • (T j ∘L T i)

theorem isQCommuting_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    (q : Fin n → Fin n → ℂ) (T : Fin n → H →L[ℂ] H) :
    IsQCommuting q T = ∀ i j, T i ∘L T j = q i j • (T j ∘L T i) := by
  rfl

@[simp]
theorem isQCommuting_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    {q : Fin n → Fin n → ℂ} {T : Fin n → H →L[ℂ] H} :
    IsQCommuting q T ↔ ∀ i j, T i ∘L T j = q i j • (T j ∘L T i) := by
  rfl

/-- The anti-commuting parameter matrix with $q(i,i) = 1$ and $q(i,j) = -1$ for $i \neq j$. -/
def antiCommutingSystem (n : ℕ) : Fin n → Fin n → ℂ :=
  fun i j ↦ if i = j then 1 else -1

theorem antiCommutingSystem_def (n : ℕ) :
    antiCommutingSystem n = fun i j ↦ if i = j then 1 else -1 := by
  rfl

@[simp]
theorem antiCommutingSystem_self {n : ℕ} (i : Fin n) : antiCommutingSystem n i i = 1 := by
  simp [antiCommutingSystem]

theorem antiCommutingSystem_of_ne {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    antiCommutingSystem n i j = -1 := by
  simp [antiCommutingSystem, h]

/-- `antiCommutingSystem n` is a valid unimodular conjugate-symmetric commutation matrix. -/
theorem isQSystem_antiCommutingSystem (n : ℕ) : IsQSystem (antiCommutingSystem n) := by
  refine isQSystem_iff.mpr ⟨fun i j ↦ ?_, fun i ↦ by simp, fun i j ↦ ?_⟩
  · by_cases hij : i = j <;> simp [antiCommutingSystem, hij]
  · by_cases hij : i = j
    · subst hij; simp [antiCommutingSystem]
    · have hji : j ≠ i := Ne.symm hij
      simp [antiCommutingSystem, hij, hji]

/-- An $n$-tuple of bounded operators $T$ on $H$ is anti-commuting if $T_i T_j = -T_j T_i$
whenever $i \neq j$. -/
def IsAntiCommuting {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    (T : Fin n → H →L[ℂ] H) : Prop :=
  ∀ i j, i ≠ j → T i ∘L T j = -(T j ∘L T i)

theorem isAntiCommuting_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    (T : Fin n → H →L[ℂ] H) :
    IsAntiCommuting T = ∀ i j, i ≠ j → T i ∘L T j = -(T j ∘L T i) := by
  rfl

@[simp]
theorem isAntiCommuting_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    {T : Fin n → H →L[ℂ] H} :
    IsAntiCommuting T ↔ ∀ i j, i ≠ j → T i ∘L T j = -(T j ∘L T i) := by
  rfl

/-- An $n$-tuple is `antiCommutingSystem n`-commuting if and only if it is anti-commuting. -/
theorem isQCommuting_antiCommutingSystem_iff {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} {T : Fin n → H →L[ℂ] H} :
    IsQCommuting (antiCommutingSystem n) T ↔ IsAntiCommuting T := by
  rw [isQCommuting_iff, isAntiCommuting_iff]
  constructor
  · intro h i j hij
    simpa [antiCommutingSystem_of_ne hij] using h i j
  · intro h i j
    by_cases hij : i = j
    · subst hij; simp
    · simpa [antiCommutingSystem_of_ne hij] using h i j hij

/-- Given a bounded operator $Q$ on $H$, a pair $(T_1, T_2)$ of bounded operators on $H$ is
$Q$-commuting if $T_1 T_2 = Q T_2 T_1$, $T_1 T_2 = T_2 Q T_1$, or $T_1 T_2 = T_2 T_1 Q$. -/
def IsOpQCommuting {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Q T₁ T₂ : H →L[ℂ] H) : Prop :=
  T₁ ∘L T₂ = Q ∘L T₂ ∘L T₁ ∨ T₁ ∘L T₂ = T₂ ∘L Q ∘L T₁ ∨ T₁ ∘L T₂ = T₂ ∘L T₁ ∘L Q

theorem isOpQCommuting_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Q T₁ T₂ : H →L[ℂ] H) :
    IsOpQCommuting Q T₁ T₂ =
      (T₁ ∘L T₂ = Q ∘L T₂ ∘L T₁ ∨ T₁ ∘L T₂ = T₂ ∘L Q ∘L T₁ ∨ T₁ ∘L T₂ = T₂ ∘L T₁ ∘L Q) := by
  rfl

@[simp]
theorem isOpQCommuting_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Q T₁ T₂ : H →L[ℂ] H} :
    IsOpQCommuting Q T₁ T₂ ↔
      T₁ ∘L T₂ = Q ∘L T₂ ∘L T₁ ∨ T₁ ∘L T₂ = T₂ ∘L Q ∘L T₁ ∨ T₁ ∘L T₂ = T₂ ∘L T₁ ∘L Q := by
  rfl

/-- For a scalar multiple $Q = q I_H$, all three $Q$-commuting relations coincide with
$T_1 T_2 = q T_2 T_1$. -/
theorem isOpQCommuting_smul_one_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (q : ℂ) (T₁ T₂ : H →L[ℂ] H) :
    IsOpQCommuting (q • (1 : H →L[ℂ] H)) T₁ T₂ ↔ T₁ ∘L T₂ = q • (T₂ ∘L T₁) := by
  rw [isOpQCommuting_iff]
  have h1 : (q • (1 : H →L[ℂ] H)) ∘L T₂ ∘L T₁ = q • (T₂ ∘L T₁) := by ext x; simp
  have h2 : T₂ ∘L (q • (1 : H →L[ℂ] H)) ∘L T₁ = q • (T₂ ∘L T₁) := by ext x; simp
  have h3 : T₂ ∘L T₁ ∘L (q • (1 : H →L[ℂ] H)) = q • (T₂ ∘L T₁) := by ext x; simp
  rw [h1, h2, h3, or_self, or_self]

/-- The single-contraction defect operator $D_T = (I - T^* T)^{1/2}$ on a Hilbert space $H$. -/
noncomputable def contractionDefect {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) : H →L[ℂ] H :=
  ((1 : H →L[ℂ] H) - T† ∘L T).posSqrt

theorem contractionDefect_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) :
    contractionDefect T = ((1 : H →L[ℂ] H) - T† ∘L T).posSqrt := by
  rfl

theorem isSelfAdjoint_contractionDefect {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) :
    IsSelfAdjoint (contractionDefect T) := by
  exact isSelfAdjoint_posSqrt _

@[simp]
theorem adjoint_contractionDefect {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) :
    (contractionDefect T)† = contractionDefect T := by
  exact adjoint_posSqrt _

private lemma one_sub_adjoint_comp_self_nonneg {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    0 ≤ (1 : H →L[ℂ] H) - T† ∘L T := by
  have h1 : IsSelfAdjoint ((1 : H →L[ℂ] H) - T† ∘L T) := by
    rw [isSelfAdjoint_iff', map_sub, show (1 : H →L[ℂ] H)† = 1 from star_one _, adjoint_comp,
      adjoint_adjoint]
  refine nonneg_iff_isPositive.mpr (isPositive_def'.mpr ⟨h1, fun x ↦ ?_⟩)
  have hnx : ‖T x‖ ≤ ‖x‖ := (T.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hT)
  have hsq : ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnx
  have heval : ((1 : H →L[ℂ] H) - T† ∘L T).reApplyInnerSelf x = ‖x‖ ^ 2 - ‖T x‖ ^ 2 := by
    change RCLike.re ⟪x - (T†) (T x), x⟫_ℂ = _
    rw [inner_sub_left, map_sub, adjoint_inner_left,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [heval]
  linarith

/-- For a contraction $T$, $D_T^2 = I - T^* T$. -/
theorem contractionDefect_comp_self {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    contractionDefect T ∘L contractionDefect T = (1 : H →L[ℂ] H) - T† ∘L T := by
  exact posSqrt_comp_posSqrt (one_sub_adjoint_comp_self_nonneg hT)

/-- For a contraction $T$, $\|D_T h\|^2 = \|h\|^2 - \|T h\|^2$ for every $h \in H$. -/
theorem norm_contractionDefect_sq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) (h : H) :
    ‖contractionDefect T h‖ ^ 2 = ‖h‖ ^ 2 - ‖T h‖ ^ 2 := by
  rw [contractionDefect, norm_posSqrt_apply_sq (one_sub_adjoint_comp_self_nonneg hT)]
  change RCLike.re ⟪h - (T†) (T h), h⟫_ℂ = _
  rw [inner_sub_left, map_sub, adjoint_inner_left,
    ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]

/-! ### Section 2: Classes $\mathcal{T}^{q,n}(\mathcal{H})$ and $\mathfrak{B}^{q,n}(\mathcal{H})$ -/

/-- The class $\mathcal{T}^{q,n}(H)$ of $n$-tuples of $q$-commuting contractions on $H$. -/
def qContractionClass {n : ℕ} (q : Fin n → Fin n → ℂ) (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : Set (Fin n → H →L[ℂ] H) :=
  {T | (∀ i, ‖T i‖ ≤ 1) ∧ IsQCommuting q T}

theorem qContractionClass_def {n : ℕ} (q : Fin n → Fin n → ℂ) (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    qContractionClass q H = {T | (∀ i, ‖T i‖ ≤ 1) ∧ IsQCommuting q T} := by
  rfl

@[simp]
theorem mem_qContractionClass_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} {q : Fin n → Fin n → ℂ} {T : Fin n → H →L[ℂ] H} :
    T ∈ qContractionClass q H ↔ (∀ i, ‖T i‖ ≤ 1) ∧ IsQCommuting q T := by
  rfl

/-- Ordered subset product $T_F = T_{k_1} \cdots T_{k_r}$ for an ordered subset
$F = \{k_1 < \dots < k_r\} \subseteq \{1,\dots,n\}$. Its adjoint $(T_F)^* = T_{k_r}^* \cdots
T_{k_1}^*$ agrees with the reverse-ordered adjoint product $T_F^*$. -/
noncomputable def orderedSubsetProd {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (T : Fin n → H →L[ℂ] H) (F : Finset (Fin n)) : H →L[ℂ] H :=
  ((F.sort (· ≤ ·)).map T).prod

theorem orderedSubsetProd_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    (T : Fin n → H →L[ℂ] H) (F : Finset (Fin n)) :
    orderedSubsetProd T F = ((F.sort (· ≤ ·)).map T).prod := by
  rfl

@[simp]
theorem orderedSubsetProd_empty {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (T : Fin n → H →L[ℂ] H) :
    orderedSubsetProd T ∅ = 1 := by
  simp [orderedSubsetProd]

@[simp]
theorem orderedSubsetProd_singleton {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (T : Fin n → H →L[ℂ] H) (i : Fin n) :
    orderedSubsetProd T {i} = T i := by
  simp [orderedSubsetProd]

/-- Inserting a minimum element $a$ strictly below all elements of $F$ prepends $T_a$ on the left
of $T_F$. -/
theorem orderedSubsetProd_insert_of_lt {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (T : Fin n → H →L[ℂ] H) {a : Fin n} {F : Finset (Fin n)} (hlt : ∀ m ∈ F, a < m) :
    orderedSubsetProd T (insert a F) = T a ∘L orderedSubsetProd T F := by
  have ha : a ∉ F := fun h ↦ lt_irrefl a (hlt a h)
  have hperm : ((insert a F).sort (· ≤ ·)).Perm (a :: F.sort (· ≤ ·)) :=
    (Finset.sort_perm_toList (insert a F) (· ≤ ·)).trans
      ((Finset.toList_insert ha).trans (List.Perm.cons a (Finset.sort_perm_toList F (· ≤ ·)).symm))
  have hp1 : List.Pairwise (· ≤ ·) ((insert a F).sort (· ≤ ·)) :=
    Finset.pairwise_sort (insert a F) (· ≤ ·)
  have hp2 : List.Pairwise (· ≤ ·) (a :: F.sort (· ≤ ·)) :=
    List.pairwise_cons.mpr ⟨fun b hb ↦ le_of_lt (hlt b ((Finset.mem_sort _).mp hb)),
      Finset.pairwise_sort F (· ≤ ·)⟩
  have hsort : (insert a F).sort (· ≤ ·) = a :: F.sort (· ≤ ·) :=
    hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂) hp1 hp2
  rw [orderedSubsetProd, orderedSubsetProd, hsort, List.map_cons, List.prod_cons,
    ContinuousLinearMap.mul_def]

private lemma norm_list_prod_le_one {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (L : List (H →L[ℂ] H)) (hL : ∀ A ∈ L, ‖A‖ ≤ 1) : ‖L.prod‖ ≤ 1 := by
  induction L with
  | nil => rw [List.prod_nil]; exact norm_id_le
  | cons A L ih =>
    rw [List.prod_cons, ContinuousLinearMap.mul_def]
    have hA : ‖A‖ ≤ 1 := hL A List.mem_cons_self
    have hrest : ‖L.prod‖ ≤ 1 := ih fun B hB ↦ hL B (List.mem_cons_of_mem A hB)
    exact (opNorm_comp_le A L.prod).trans (by nlinarith [norm_nonneg A, norm_nonneg L.prod])

/-- If every $T_i$ is a contraction, then $T_F$ is a contraction for every subset $F$. -/
theorem norm_orderedSubsetProd_le_one {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} {T : Fin n → H →L[ℂ] H} (hT : ∀ i, ‖T i‖ ≤ 1) (F : Finset (Fin n)) :
    ‖orderedSubsetProd T F‖ ≤ 1 := by
  rw [orderedSubsetProd]
  refine norm_list_prod_le_one _ ?_
  rintro A hA
  rcases List.mem_map.mp hA with ⟨i, -, rfl⟩
  exact hT i

/-- Ordered multi-index power $T^{\bm{k}} = T_1^{k_1} \cdots T_n^{k_n}$ for $\bm{k} \in
\mathbb{N}_0^n$, so $(T^{\bm{k}})^* = T_n^{* k_n} \cdots T_1^{* k_1} = T^{*\bm{k}}$. -/
noncomputable def orderedTuplePow {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (T : Fin n → H →L[ℂ] H) (k : Fin n →₀ ℕ) : H →L[ℂ] H :=
  ((List.finRange n).map fun i ↦ T i ^ k i).prod

theorem orderedTuplePow_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    (T : Fin n → H →L[ℂ] H) (k : Fin n →₀ ℕ) :
    orderedTuplePow T k = ((List.finRange n).map fun i ↦ T i ^ k i).prod := by
  rfl

@[simp]
theorem orderedTuplePow_zero {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    (T : Fin n → H →L[ℂ] H) :
    orderedTuplePow T 0 = 1 := by
  rw [orderedTuplePow]
  have h1 : (List.finRange n).map (fun i ↦ T i ^ (0 : Fin n →₀ ℕ) i) =
      List.replicate n (1 : H →L[ℂ] H) := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun A hA ↦ ?_⟩
    rcases List.mem_map.mp hA with ⟨i, -, rfl⟩
    simp
  rw [h1, List.prod_replicate, one_pow]

@[simp]
theorem orderedTuplePow_single {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    (T : Fin n → H →L[ℂ] H) (i : Fin n) (m : ℕ) :
    orderedTuplePow T (Finsupp.single i m) = T i ^ m := by
  rw [orderedTuplePow]
  have aux : ∀ (L : List (Fin n)), L.Nodup → i ∈ L →
      (L.map fun j ↦ T j ^ (Finsupp.single i m) j).prod = T i ^ m := by
    intro L hnodup hi
    induction L with
    | nil => cases hi
    | cons a L ih =>
      rw [List.nodup_cons] at hnodup
      rw [List.map_cons, List.prod_cons]
      by_cases hai : a = i
      · subst hai
        have hrest : (L.map fun j ↦ T j ^ (Finsupp.single a m) j).prod = 1 := by
          have hrep : (L.map fun j ↦ T j ^ (Finsupp.single a m) j) =
              List.replicate L.length (1 : H →L[ℂ] H) := by
            rw [List.eq_replicate_iff]
            refine ⟨by simp, fun B hB ↦ ?_⟩
            rcases List.mem_map.mp hB with ⟨j, hjL, rfl⟩
            have hne : j ≠ a := fun hja ↦ hnodup.1 (hja ▸ hjL)
            rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, pow_zero]
          rw [hrep, List.prod_replicate, one_pow]
        rw [hrest, mul_one, Finsupp.single_eq_same]
      · have hiL : i ∈ L := (List.mem_cons.mp hi).resolve_left (Ne.symm hai)
        have ha0 : (Finsupp.single i m) a = 0 := by
          rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hai]
        rw [ha0, pow_zero, one_mul, ih hnodup.2 hiL]
  exact aux (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)

/-- If every $T_i$ is a contraction, then $T^{\bm{k}}$ is a contraction for every $\bm{k}$. -/
theorem norm_orderedTuplePow_le_one {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} {T : Fin n → H →L[ℂ] H} (hT : ∀ i, ‖T i‖ ≤ 1) (k : Fin n →₀ ℕ) :
    ‖orderedTuplePow T k‖ ≤ 1 := by
  rw [orderedTuplePow]
  refine norm_list_prod_le_one _ ?_
  rintro A hA
  rcases List.mem_map.mp hA with ⟨i, -, rfl⟩
  induction k i with
  | zero => rw [pow_zero]; exact norm_id_le
  | succ m ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def]
    exact (opNorm_comp_le _ _).trans (by nlinarith [norm_nonneg (T i ^ m), norm_nonneg (T i), hT i])

/-- Sub-tuple Szegő inverse polynomial operator $\mathbb{S}_{|G|}^{-1}(T(G), T(G)^*) =
\sum_{F \subseteq G} (-1)^{|F|} T_F T_F^*$. -/
noncomputable def subtupleSzegoInv {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) (G : Finset (Fin n)) : H →L[ℂ] H :=
  ∑ F ∈ G.powerset, ((-1 : ℂ) ^ F.card) • (orderedSubsetProd T F ∘L (orderedSubsetProd T F)†)

theorem subtupleSzegoInv_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) (G : Finset (Fin n)) :
    subtupleSzegoInv T G =
      ∑ F ∈ G.powerset,
        ((-1 : ℂ) ^ F.card) • (orderedSubsetProd T F ∘L (orderedSubsetProd T F)†) := by
  rfl

@[simp]
theorem subtupleSzegoInv_empty {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) :
    subtupleSzegoInv T ∅ = 1 := by
  simp [subtupleSzegoInv, show (1 : H →L[ℂ] H)† = 1 from star_one _,
    show (1 : H →L[ℂ] H) ∘L 1 = 1 from one_mul 1]

theorem isSelfAdjoint_subtupleSzegoInv {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) (G : Finset (Fin n)) :
    IsSelfAdjoint (subtupleSzegoInv T G) := by
  rw [subtupleSzegoInv, isSelfAdjoint_iff']
  change (∑ F ∈ G.powerset,
      ((-1 : ℂ) ^ F.card) • (orderedSubsetProd T F ∘L (orderedSubsetProd T F)†))† =
    ∑ F ∈ G.powerset,
      ((-1 : ℂ) ^ F.card) • (orderedSubsetProd T F ∘L (orderedSubsetProd T F)†)
  rw [map_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [← star_eq_adjoint, star_smul, star_eq_adjoint, adjoint_comp, adjoint_adjoint]
  have hsign : star ((-1 : ℂ) ^ F.card) = (-1 : ℂ) ^ F.card := by simp
  rw [hsign]

/-- Full-tuple Szegő inverse polynomial operator $\mathbb{S}_n^{-1}(T, T^*) =
\sum_{F \subseteq \{1,\dots,n\}} (-1)^{|F|} T_F T_F^*$. -/
noncomputable def szegoInv {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) : H →L[ℂ] H :=
  subtupleSzegoInv T Finset.univ

theorem szegoInv_eq_subtupleSzegoInv_univ {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) :
    szegoInv T = subtupleSzegoInv T Finset.univ := by
  rfl

theorem szegoInv_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {n : ℕ} (T : Fin n → H →L[ℂ] H) :
    szegoInv T =
      ∑ F : Finset (Fin n), ((-1 : ℂ) ^ F.card) •
        (orderedSubsetProd T F ∘L (orderedSubsetProd T F)†) := by
  simp [szegoInv, subtupleSzegoInv]

theorem isSelfAdjoint_szegoInv {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) :
    IsSelfAdjoint (szegoInv T) :=
  isSelfAdjoint_subtupleSzegoInv T Finset.univ

/-- An $n$-tuple $T$ satisfies Szegő positivity if $\mathbb{S}_n^{-1}(T, T^*) \ge 0$. -/
def SatisfiesSzegoPositivity {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) : Prop :=
  0 ≤ szegoInv T

theorem satisfiesSzegoPositivity_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) :
    SatisfiesSzegoPositivity T = (0 ≤ szegoInv T) := by
  rfl

@[simp]
theorem satisfiesSzegoPositivity_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} {T : Fin n → H →L[ℂ] H} :
    SatisfiesSzegoPositivity T ↔ 0 ≤ szegoInv T := by
  rfl

/-- An $n$-tuple $T$ on $H$ is doubly $q$-commuting if $T_i T_j = q(i,j) T_j T_i$ for all $i, j$
and $T_i T_j^* = \overline{q(i,j)} T_j^* T_i$ for all $i \neq j$. -/
def IsDoublyQCommuting {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (q : Fin n → Fin n → ℂ) (T : Fin n → H →L[ℂ] H) : Prop :=
  IsQCommuting q T ∧ ∀ i j, i ≠ j → T i ∘L (T j)† = starRingEnd ℂ (q i j) • ((T j)† ∘L T i)

theorem isDoublyQCommuting_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (q : Fin n → Fin n → ℂ) (T : Fin n → H →L[ℂ] H) :
    IsDoublyQCommuting q T =
      (IsQCommuting q T ∧
        ∀ i j, i ≠ j → T i ∘L (T j)† = starRingEnd ℂ (q i j) • ((T j)† ∘L T i)) := by
  rfl

@[simp]
theorem isDoublyQCommuting_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ} {T : Fin n → H →L[ℂ] H} :
    IsDoublyQCommuting q T ↔
      IsQCommuting q T ∧
        ∀ i j, i ≠ j → T i ∘L (T j)† = starRingEnd ℂ (q i j) • ((T j)† ∘L T i) := by
  rfl

/-- An $n$-tuple $T$ satisfies Brehmer positivity if $\sum_{F \subseteq G} (-1)^{|F|} T_F T_F^*
\ge 0$ for every subset $G \subseteq \{1,\dots,n\}$. -/
def SatisfiesBrehmerPositivity {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) : Prop :=
  ∀ G : Finset (Fin n), 0 ≤ subtupleSzegoInv T G

theorem satisfiesBrehmerPositivity_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) :
    SatisfiesBrehmerPositivity T = ∀ G : Finset (Fin n), 0 ≤ subtupleSzegoInv T G := by
  rfl

@[simp]
theorem satisfiesBrehmerPositivity_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} {T : Fin n → H →L[ℂ] H} :
    SatisfiesBrehmerPositivity T ↔ ∀ G : Finset (Fin n), 0 ≤ subtupleSzegoInv T G := by
  rfl

theorem SatisfiesBrehmerPositivity.satisfiesSzegoPositivity {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hB : SatisfiesBrehmerPositivity T) : SatisfiesSzegoPositivity T := by
  exact hB Finset.univ

/-- The Brehmer $q$-commuting class $\mathfrak{B}^{q,n}(H)$ of $q$-commuting contraction tuples
satisfying Brehmer positivity. -/
def brehmerQClass {n : ℕ} (q : Fin n → Fin n → ℂ) (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : Set (Fin n → H →L[ℂ] H) :=
  {T ∈ qContractionClass q H | SatisfiesBrehmerPositivity T}

theorem brehmerQClass_def {n : ℕ} (q : Fin n → Fin n → ℂ) (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    brehmerQClass q H = {T ∈ qContractionClass q H | SatisfiesBrehmerPositivity T} := by
  rfl

@[simp]
theorem mem_brehmerQClass_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} {q : Fin n → Fin n → ℂ} {T : Fin n → H →L[ℂ] H} :
    T ∈ brehmerQClass q H ↔ T ∈ qContractionClass q H ∧ SatisfiesBrehmerPositivity T := by
  rfl

/-- Sub-tuple adjoint defect operator $D_{T(G)^*} = \mathbb{S}_{|G|}^{-1}(T(G), T(G)^*)^{1/2}$. -/
noncomputable def subtupleDefectOp {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) (G : Finset (Fin n)) : H →L[ℂ] H :=
  (subtupleSzegoInv T G).posSqrt

theorem subtupleDefectOp_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) (G : Finset (Fin n)) :
    subtupleDefectOp T G = (subtupleSzegoInv T G).posSqrt := by
  rfl

/-- Sub-tuple adjoint defect space $\mathcal{D}_{T(G)^*} = \overline{\mathrm{ran}}\, D_{T(G)^*}$. -/
noncomputable def subtupleDefectSpace {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) (G : Finset (Fin n)) : Submodule ℂ H :=
  (subtupleDefectOp T G).range.topologicalClosure

theorem subtupleDefectSpace_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) (G : Finset (Fin n)) :
    subtupleDefectSpace T G = (subtupleDefectOp T G).range.topologicalClosure := by
  rfl

instance completeSpace_subtupleDefectSpace {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H)
    (G : Finset (Fin n)) : CompleteSpace (subtupleDefectSpace T G) := by
  exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Full-tuple adjoint defect operator $D_{T^*} = \mathbb{S}_n^{-1}(T, T^*)^{1/2}$. -/
noncomputable def szegoDefectOp {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) : H →L[ℂ] H :=
  (szegoInv T).posSqrt

theorem szegoDefectOp_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) :
    szegoDefectOp T = (szegoInv T).posSqrt := by
  rfl

theorem szegoDefectOp_eq_subtupleDefectOp_univ {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) :
    szegoDefectOp T = subtupleDefectOp T Finset.univ := by
  rfl

/-- Full-tuple adjoint defect space $\mathcal{D}_{T^*} = \overline{\mathrm{ran}}\,
\mathbb{S}_n^{-1}(T, T^*)$. -/
noncomputable def szegoDefectSpace {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) : Submodule ℂ H :=
  (szegoInv T).range.topologicalClosure

theorem szegoDefectSpace_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) :
    szegoDefectSpace T = (szegoInv T).range.topologicalClosure := by
  rfl

instance completeSpace_szegoDefectSpace {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) :
    CompleteSpace (szegoDefectSpace T) := by
  exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Under Szegő positivity, $\overline{\mathrm{ran}}\, \mathbb{S}_n^{-1}(T, T^*) =
\overline{\mathrm{ran}}\, D_{T^*}$, so every value $D_{T^*} x$ lies in $\mathcal{D}_{T^*}$. -/
theorem szegoDefectSpace_eq_range_szegoDefectOp {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hpos : SatisfiesSzegoPositivity T) :
    szegoDefectSpace T = (szegoDefectOp T).range.topologicalClosure := by
  rw [szegoDefectSpace, szegoDefectOp, topologicalClosure_range_posSqrt hpos]
  have hsa : (szegoInv T)† = szegoInv T := isSelfAdjoint_iff'.mp (isSelfAdjoint_szegoInv T)
  rw [← hsa, ← ContinuousLinearMap.orthogonal_ker, hsa]

theorem szegoDefectOp_apply_mem {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} {T : Fin n → H →L[ℂ] H} (hpos : SatisfiesSzegoPositivity T)
    (h : H) : szegoDefectOp T h ∈ szegoDefectSpace T := by
  rw [szegoDefectSpace_eq_range_szegoDefectOp hpos]
  exact Submodule.le_topologicalClosure _ ⟨h, rfl⟩

theorem subtupleDefectOp_apply_mem {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (T : Fin n → H →L[ℂ] H) (G : Finset (Fin n)) (h : H) :
    subtupleDefectOp T G h ∈ subtupleDefectSpace T G := by
  exact Submodule.le_topologicalClosure _ ⟨h, rfl⟩

/-! ### Section 3: Conjugate-symmetric square roots and Hardy-space rotational shifts -/

private lemma cpow_half_sq {z : ℂ} (hz : z ≠ 0) : (z ^ ((1 / 2 : ℝ) : ℂ)) ^ 2 = z := by
  rw [sq, Complex.cpow_def_of_ne_zero hz, ← Complex.exp_add]
  have hlog : Complex.log z * ↑(1 / 2 : ℝ) + Complex.log z * ↑(1 / 2 : ℝ) = Complex.log z := by
    push_cast; ring
  rw [hlog, Complex.exp_log hz]

private lemma norm_cpow_half_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z ^ ((1 / 2 : ℝ) : ℂ)‖ = 1 := by
  have hne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; exact zero_ne_one hz
  have hsq : ‖z ^ ((1 / 2 : ℝ) : ℂ)‖ ^ 2 = 1 ^ 2 := by
    rw [← norm_pow, cpow_half_sq hne, hz, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Canonical conjugate-symmetric unimodular square root $q(i,j)^{1/2}$ of a commutation matrix
$q : \mathrm{Fin}\,n \to \mathrm{Fin}\,n \to \mathbb{C}$, defined by the principal square root for
$i < j$, its complex conjugate for $j < i$, and $1$ on the diagonal $i = j$. -/
noncomputable def qSqrt {n : ℕ} (q : Fin n → Fin n → ℂ) (i j : Fin n) : ℂ :=
  if i < j then q i j ^ ((1 / 2 : ℝ) : ℂ)
  else if j < i then starRingEnd ℂ (q j i ^ ((1 / 2 : ℝ) : ℂ))
  else 1

theorem qSqrt_def {n : ℕ} (q : Fin n → Fin n → ℂ) (i j : Fin n) :
    qSqrt q i j =
      if i < j then q i j ^ ((1 / 2 : ℝ) : ℂ)
      else if j < i then starRingEnd ℂ (q j i ^ ((1 / 2 : ℝ) : ℂ))
      else 1 := by
  rfl

@[simp]
theorem qSqrt_self {n : ℕ} (q : Fin n → Fin n → ℂ) (i : Fin n) : qSqrt q i i = 1 := by
  simp [qSqrt]

theorem IsQSystem.sq_qSqrt {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q) (i j : Fin n) :
    qSqrt q i j ^ 2 = q i j := by
  rw [qSqrt]
  split_ifs with hij hji
  · exact cpow_half_sq (hq.ne_zero i j)
  · rw [← map_pow, cpow_half_sq (hq.ne_zero j i), hq.conj_eq_symm j i]
  · have heq : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
    subst heq; simp [hq.diag i]

theorem IsQSystem.norm_qSqrt {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q) (i j : Fin n) :
    ‖qSqrt q i j‖ = 1 := by
  rw [qSqrt]
  split_ifs with hij hji
  · exact norm_cpow_half_of_norm_eq_one (hq.norm_eq_one i j)
  · rw [RCLike.norm_conj]
    exact norm_cpow_half_of_norm_eq_one (hq.norm_eq_one j i)
  · simp

theorem qSqrt_symm_conj {n : ℕ} (q : Fin n → Fin n → ℂ) (i j : Fin n) :
    qSqrt q j i = starRingEnd ℂ (qSqrt q i j) := by
  rw [qSqrt, qSqrt]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hnot : ¬ j < i := asymm hij
    simp [hij, hnot]
  · simp
  · have hnot : ¬ i < j := asymm hji
    simp [hji, hnot]

theorem conj_qSqrt {n : ℕ} (q : Fin n → Fin n → ℂ) (i j : Fin n) :
    starRingEnd ℂ (qSqrt q i j) = qSqrt q j i :=
  (qSqrt_symm_conj q i j).symm

theorem IsQSystem.qSqrt_mul_conj_self {n : ℕ} {q : Fin n → Fin n → ℂ} (hq : IsQSystem q)
    (i j : Fin n) : qSqrt q i j * starRingEnd ℂ (qSqrt q i j) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hq.norm_qSqrt i j, one_pow, Complex.ofReal_one]

/-- Monomial scalar weight $w^{\bm{k}} = \prod_{t} w(t)^{k_t}$ for $w : \iota \to \mathbb{C}$ and
$\bm{k} \in \mathbb{N}_0^{(\iota)}$. -/
noncomputable def monomialWeight {ι : Type*} (w : ι → ℂ) (k : ι →₀ ℕ) : ℂ :=
  k.prod fun t e ↦ w t ^ e

theorem monomialWeight_def {ι : Type*} (w : ι → ℂ) (k : ι →₀ ℕ) :
    monomialWeight w k = k.prod fun t e ↦ w t ^ e := by
  rfl

@[simp]
theorem monomialWeight_zero {ι : Type*} (w : ι → ℂ) : monomialWeight w 0 = 1 := by
  simp [monomialWeight]

@[simp]
theorem monomialWeight_single {ι : Type*} (w : ι → ℂ) (t : ι) (e : ℕ) :
    monomialWeight w (Finsupp.single t e) = w t ^ e := by
  simp [monomialWeight]

theorem monomialWeight_add {ι : Type*} (w : ι → ℂ) (k₁ k₂ : ι →₀ ℕ) :
    monomialWeight w (k₁ + k₂) = monomialWeight w k₁ * monomialWeight w k₂ := by
  rw [monomialWeight, monomialWeight, monomialWeight]
  exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

theorem conj_monomialWeight {ι : Type*} (w : ι → ℂ) (k : ι →₀ ℕ) :
    starRingEnd ℂ (monomialWeight w k) = monomialWeight (fun t ↦ starRingEnd ℂ (w t)) k := by
  classical
  simp only [monomialWeight, Finsupp.prod]
  rw [map_prod]
  exact Finset.prod_congr rfl fun t _ ↦ map_pow (starRingEnd ℂ) (w t) (k t)

theorem monomialWeight_mul {ι : Type*} (w₁ w₂ : ι → ℂ) (k : ι →₀ ℕ) :
    monomialWeight w₁ k * monomialWeight w₂ k = monomialWeight (fun t ↦ w₁ t * w₂ t) k := by
  classical
  simp only [monomialWeight, Finsupp.prod]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun t _ ↦ (mul_pow (w₁ t) (w₂ t) (k t)).symm

theorem norm_monomialWeight_le_one {ι : Type*} {w : ι → ℂ} (hw : ∀ t, ‖w t‖ ≤ 1) (k : ι →₀ ℕ) :
    ‖monomialWeight w k‖ ≤ 1 := by
  classical
  simp only [monomialWeight, Finsupp.prod, norm_prod]
  refine (Finset.prod_induction (fun t ↦ ‖w t ^ k t‖) (fun x ↦ 0 ≤ x ∧ x ≤ 1)
    (fun a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ↦ ⟨mul_nonneg ha0 hb0, by nlinarith⟩)
    ⟨zero_le_one, le_rfl⟩ (fun t _ ↦ ?_)).2
  rw [norm_pow]
  exact ⟨pow_nonneg (norm_nonneg _) _, pow_le_one₀ (norm_nonneg _) (hw t)⟩

theorem norm_monomialWeight_eq_one {ι : Type*} {w : ι → ℂ} (hw : ∀ t, ‖w t‖ = 1) (k : ι →₀ ℕ) :
    ‖monomialWeight w k‖ = 1 := by
  classical
  simp only [monomialWeight, Finsupp.prod, norm_prod]
  exact Finset.prod_eq_one fun t _ ↦ by rw [norm_pow, hw t, one_pow]

private lemma lp_norm_le_of_pointwise_le {α E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (g : lp (fun _ : α ↦ F) 2) (f : lp (fun _ : α ↦ E) 2) {C : ℝ}
    (hC : 0 ≤ C) (hle : ∀ a, ‖g a‖ ≤ C * ‖f a‖) : ‖g‖ ≤ C * ‖f‖ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hg := lp.norm_rpow_eq_tsum hp g
  have hf := lp.norm_rpow_eq_tsum hp f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hg hf
  have hsum_g : Summable (fun a ↦ ‖g a‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp g).summable hp
  have hsum_f : Summable (fun a ↦ ‖f a‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp f).summable hp
  have hsq : ‖g‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
    calc ‖g‖ ^ 2 = ∑' a, ‖g a‖ ^ 2 := hg
      _ ≤ ∑' a, C ^ 2 * ‖f a‖ ^ 2 :=
          hsum_g.tsum_le_tsum (fun a ↦ by
            have h1 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr (hle a)
            linarith) (hsum_f.mul_left (C ^ 2))
      _ = C ^ 2 * ∑' a, ‖f a‖ ^ 2 := tsum_mul_left
      _ = (C * ‖f‖) ^ 2 := by rw [← hf]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq

private lemma memℓp_monomialWeight_smul {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {w : ι → ℂ} (hw : ∀ t, ‖w t‖ ≤ 1)
    (f : HardyMultidisk.HardySpace ι E) :
    Memℓp (fun k : ι →₀ ℕ ↦ monomialWeight w k • f k) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine memℓp_gen ?_
  have hsum_f : Summable (fun k ↦ ‖f k‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp f).summable hp
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum_f
  rw [norm_smul]
  have hle : ‖monomialWeight w k‖ * ‖f k‖ ≤ ‖f k‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (norm_monomialWeight_le_one hw k)
  exact (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mpr hle

/-- Diagonal rotation operator $R_w$ on `HardyMultidisk.HardySpace ι E` multiplying the $\bm{k}$-th
Taylor coefficient by $w^{\bm{k}}$ whenever $\sup_t \|w(t)\| \le 1$ (and defaulting to $0$
otherwise). -/
noncomputable def hardyRotation (ι : Type*) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (w : ι → ℂ) :
    HardyMultidisk.HardySpace ι E →L[ℂ] HardyMultidisk.HardySpace ι E := by
  classical
  exact if hw : ∀ t, ‖w t‖ ≤ 1 then
    LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨fun k ↦ monomialWeight w k • f k, memℓp_monomialWeight_smul hw f⟩
        map_add' := fun f g ↦ by
          ext k; simp only [lp.coeFn_add, Pi.add_apply, smul_add]
        map_smul' := fun c f ↦ by
          ext k; simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, smul_comm c] }
      1 fun f ↦
        lp_norm_le_of_pointwise_le _ f zero_le_one fun k ↦ by
          change ‖monomialWeight w k • f k‖ ≤ 1 * ‖f k‖
          rw [norm_smul, one_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (norm_monomialWeight_le_one hw k)
  else 0

theorem hardyRotation_apply_of_norm_le_one {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {w : ι → ℂ} (hw : ∀ t, ‖w t‖ ≤ 1)
    (f : HardyMultidisk.HardySpace ι E) (k : ι →₀ ℕ) :
    hardyRotation ι E w f k = monomialWeight w k • f k := by
  classical
  let L : HardyMultidisk.HardySpace ι E →L[ℂ] HardyMultidisk.HardySpace ι E :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ⟨fun j ↦ monomialWeight w j • g j, memℓp_monomialWeight_smul hw g⟩
        map_add' := fun f g ↦ by ext j; simp only [lp.coeFn_add, Pi.add_apply, smul_add]
        map_smul' := fun c g ↦ by
          ext j; simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, smul_comm c] }
      1 (fun g ↦ lp_norm_le_of_pointwise_le _ g zero_le_one fun j ↦ by
        change ‖monomialWeight w j • g j‖ ≤ 1 * ‖g j‖
        rw [norm_smul, one_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_monomialWeight_le_one hw j))
  have h1 : hardyRotation ι E w = L := by
    change (if _ : ∀ t, ‖w t‖ ≤ 1 then _ else 0) = L
    split_ifs
    rfl
  rw [h1]
  rfl

theorem hardyRotation_comp_of_norm_le_one {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {w₁ w₂ : ι → ℂ} (hw₁ : ∀ t, ‖w₁ t‖ ≤ 1) (hw₂ : ∀ t, ‖w₂ t‖ ≤ 1) :
    hardyRotation ι E w₁ ∘L hardyRotation ι E w₂ =
      hardyRotation ι E (fun t ↦ w₁ t * w₂ t) := by
  have hw12 : ∀ t, ‖w₁ t * w₂ t‖ ≤ 1 := fun t ↦ by
    rw [norm_mul]; nlinarith [norm_nonneg (w₁ t), norm_nonneg (w₂ t), hw₁ t, hw₂ t]
  ext f k
  rw [comp_apply, hardyRotation_apply_of_norm_le_one hw₁,
    hardyRotation_apply_of_norm_le_one hw₂, hardyRotation_apply_of_norm_le_one hw12,
    smul_smul, monomialWeight_mul]

theorem hardyRotation_one (ι E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    hardyRotation ι E (fun _ ↦ 1) = 1 := by
  have hw : ∀ _ : ι, ‖(1 : ℂ)‖ ≤ 1 := fun _ ↦ by simp
  ext f k
  have hm : monomialWeight (fun _ : ι ↦ (1 : ℂ)) k = 1 := by
    simp [monomialWeight, Finsupp.prod]
  simp [hardyRotation_apply_of_norm_le_one hw, hm]

theorem adjoint_hardyRotation_of_norm_le_one {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {w : ι → ℂ} (hw : ∀ t, ‖w t‖ ≤ 1) :
    (hardyRotation ι E w)† = hardyRotation ι E (fun t ↦ starRingEnd ℂ (w t)) := by
  have hwc : ∀ t, ‖starRingEnd ℂ (w t)‖ ≤ 1 := fun t ↦ by simpa using hw t
  refine ((eq_adjoint_iff _ _).mpr fun f g ↦ ?_).symm
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  have hcc : (fun t ↦ starRingEnd ℂ (starRingEnd ℂ (w t))) = w := by
    ext t; exact Complex.conj_conj (w t)
  have h1 : hardyRotation ι E (fun t ↦ starRingEnd ℂ (w t)) f k =
      monomialWeight (fun t ↦ starRingEnd ℂ (w t)) k • f k :=
    hardyRotation_apply_of_norm_le_one hwc f k
  have h2 : hardyRotation ι E w g k = monomialWeight w k • g k :=
    hardyRotation_apply_of_norm_le_one hw g k
  change ⟪hardyRotation ι E (fun t ↦ starRingEnd ℂ (w t)) f k, g k⟫_ℂ =
    ⟪f k, hardyRotation ι E w g k⟫_ℂ
  rw [h1, h2, inner_smul_left, inner_smul_right, conj_monomialWeight, hcc]

theorem isometry_hardyRotation {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {w : ι → ℂ} (hw : ∀ t, ‖w t‖ = 1) :
    Isometry (hardyRotation ι E w) := by
  have hw_le : ∀ t, ‖w t‖ ≤ 1 := fun t ↦ (hw t).le
  refine AddMonoidHomClass.isometry_of_norm _ fun f ↦ ?_
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp (hardyRotation ι E w f)
  have h2 := lp.norm_rpow_eq_tsum hp f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  have hsq : ‖hardyRotation ι E w f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [h1, h2]
    refine tsum_congr fun k ↦ ?_
    rw [hardyRotation_apply_of_norm_le_one hw_le, norm_smul, norm_monomialWeight_eq_one hw, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem mem_unitary_hardyRotation {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {w : ι → ℂ} (hw : ∀ t, ‖w t‖ = 1) :
    hardyRotation ι E w ∈ unitary (HardyMultidisk.HardySpace ι E →L[ℂ]
      HardyMultidisk.HardySpace ι E) := by
  have hw_le : ∀ t, ‖w t‖ ≤ 1 := fun t ↦ (hw t).le
  have hwc_le : ∀ t, ‖starRingEnd ℂ (w t)‖ ≤ 1 := fun t ↦ by simp [hw t]
  have hmul1 : (fun t ↦ starRingEnd ℂ (w t) * w t) = fun _ ↦ 1 := by
    ext t; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw t, one_pow,
      Complex.ofReal_one]
  have hmul2 : (fun t ↦ w t * starRingEnd ℂ (w t)) = fun _ ↦ 1 := by
    ext t; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw t, one_pow, Complex.ofReal_one]
  rw [Unitary.mem_iff]
  change (hardyRotation ι E w)† ∘L hardyRotation ι E w = 1 ∧
    hardyRotation ι E w ∘L (hardyRotation ι E w)† = 1
  rw [adjoint_hardyRotation_of_norm_le_one hw_le,
    hardyRotation_comp_of_norm_le_one hwc_le hw_le,
    hardyRotation_comp_of_norm_le_one hw_le hwc_le, hmul1, hmul2, hardyRotation_one]
  exact ⟨rfl, rfl⟩

/-- The $m$-th rotation operator $R_{[q]_m}$ on $H^2_E(\mathbb{D}^n)$. -/
noncomputable def rotationalOp {n : ℕ} (q : Fin n → Fin n → ℂ) (E : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (m : Fin n) :
    HardyMultidisk.HardySpace (Fin n) E →L[ℂ] HardyMultidisk.HardySpace (Fin n) E :=
  hardyRotation (Fin n) E (qSqrt q m)

theorem rotationalOp_def {n : ℕ} (q : Fin n → Fin n → ℂ) (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (m : Fin n) :
    rotationalOp q E m = hardyRotation (Fin n) E (qSqrt q m) := by
  rfl

/-- The $m$-th rotational shift $M_{z_m} R_{[q]_m}$ on $H^2_E(\mathbb{D}^n)$. -/
noncomputable def rotationalShift {n : ℕ} (q : Fin n → Fin n → ℂ) (E : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (m : Fin n) :
    HardyMultidisk.HardySpace (Fin n) E →L[ℂ] HardyMultidisk.HardySpace (Fin n) E :=
  HardyMultidisk.coordShift (Fin n) E m ∘L rotationalOp q E m

theorem rotationalShift_def {n : ℕ} (q : Fin n → Fin n → ℂ) (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (m : Fin n) :
    rotationalShift q E m = HardyMultidisk.coordShift (Fin n) E m ∘L rotationalOp q E m := by
  rfl

private lemma memℓp_coeffCLM {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (A : E →L[ℂ] F)
    (f : HardyMultidisk.HardySpace ι E) :
    Memℓp (fun k : ι →₀ ℕ ↦ A (f k)) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine memℓp_gen ?_
  have hsum_f : Summable (fun k ↦ ‖f k‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp f).summable hp
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hsum_f.mul_left (‖A‖ ^ 2))
  have hle : ‖A (f k)‖ ≤ ‖A‖ * ‖f k‖ := A.le_opNorm (f k)
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg _))).mpr hle
  linarith

/-- Coefficient operator $I \otimes A$ on `HardyMultidisk.HardySpace ι E` induced entrywise by a
bounded linear operator $A : E \to F$. -/
noncomputable def hardyCoeffCLM (ι : Type*) {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] (A : E →L[ℂ] F) :
    HardyMultidisk.HardySpace ι E →L[ℂ] HardyMultidisk.HardySpace ι F :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun k ↦ A (f k), memℓp_coeffCLM A f⟩
      map_add' := fun f g ↦ by ext k; simp only [lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := fun c f ↦ by
        ext k; simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, map_smul] }
    ‖A‖ fun f ↦ lp_norm_le_of_pointwise_le _ f (norm_nonneg A) fun k ↦ A.le_opNorm (f k)

@[simp]
theorem hardyCoeffCLM_apply {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (A : E →L[ℂ] F)
    (f : HardyMultidisk.HardySpace ι E) (k : ι →₀ ℕ) :
    hardyCoeffCLM ι A f k = A (f k) := by
  rfl

theorem hardyCoeffCLM_comp {ι E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (B : F →L[ℂ] G) (A : E →L[ℂ] F) :
    hardyCoeffCLM ι B ∘L hardyCoeffCLM ι A = hardyCoeffCLM ι (B ∘L A) := by
  ext f k; rfl

@[simp]
theorem hardyCoeffCLM_id (ι E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    hardyCoeffCLM ι (1 : E →L[ℂ] E) = 1 := by
  ext f k; simp

@[simp]
theorem adjoint_hardyCoeffCLM {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] F) :
    (hardyCoeffCLM ι A)† = hardyCoeffCLM ι (A†) := by
  refine ((eq_adjoint_iff _ _).mpr fun f g ↦ ?_).symm
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  change ⟪hardyCoeffCLM ι (A†) f k, g k⟫_ℂ = ⟪f k, hardyCoeffCLM ι A g k⟫_ℂ
  rw [hardyCoeffCLM_apply, hardyCoeffCLM_apply, adjoint_inner_left]

theorem isometry_hardyCoeffCLM {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {A : E →L[ℂ] F} (hA : Isometry A) :
    Isometry (hardyCoeffCLM ι A) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun f ↦ ?_
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp (hardyCoeffCLM ι A f)
  have h2 := lp.norm_rpow_eq_tsum hp f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  have hsq : ‖hardyCoeffCLM ι A f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [h1, h2]
    refine tsum_congr fun k ↦ ?_
    rw [hardyCoeffCLM_apply, hA.norm_map_of_map_zero (map_zero A)]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end Papers.arxiv_2210_10617
