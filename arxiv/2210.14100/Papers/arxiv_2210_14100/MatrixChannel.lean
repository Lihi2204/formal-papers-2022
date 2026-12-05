module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, Jessica Claridge, "The
   Capacity of a Finite Field Matrix Channel", arXiv:2210.14100,
   https://arxiv.org/abs/2210.14100, DOI: https://doi.org/10.1109/tit.2025.3536077. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SubspaceCode
public import PaperLib.InformationTheory.Entropy.ChannelCapacity
public import Papers.arxiv_2210_14100.RowSpaceRank

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Additive-Multiplicative Matrix Channel and Rank-Conditioning Sandwich (`arXiv:2210.14100`)

This module formalizes the Additive-Multiplicative Matrix Channel (AMMC), its rank-$k$ input
restriction ($k$-AMMC), the joint-law probability bridge under uniform rank-$k$ input,
field-isomorphism invariance of channel capacities, the counterexample showing that $k$-AMMC
transition probabilities are not determined solely by subspace distance, Gallager weak symmetry of
the $k$-AMMC, the rank-conditioning capacity sandwich, and the discrete quadratic maximizer
determining the AMMC asymptotic capacity. All results in this module are proved under standard Lean
axioms.

Uniform posterior symmetry and the posterior fiber conditional-entropy sandwich bounds are
established in `Papers.arxiv_2210_14100.PosteriorUniformity`.

## Main declarations

- `Papers.arxiv_2210_14100.ammcChannel`, `Papers.arxiv_2210_14100.ammcChannel_def`,
  `Papers.arxiv_2210_14100.kAmmcChannel`, `Papers.arxiv_2210_14100.kAmmcChannel_def`,
  `Papers.arxiv_2210_14100.kAmmcChannel_apply`,
  `Papers.arxiv_2210_14100.toReal_toOuterMeasure_channelJoint_uniform_kAmmcChannel`:
  canonical AMMC and $k$-AMMC discrete memoryless channels and joint-law bridge.
- `Papers.arxiv_2210_14100.channelCapacity_ammcChannel_equiv`,
  `Papers.arxiv_2210_14100.channelCapacityBase_ammcChannel_equiv`,
  `Papers.arxiv_2210_14100.channelCapacity_kAmmcChannel_equiv`,
  `Papers.arxiv_2210_14100.channelCapacityBase_kAmmcChannel_equiv`: invariance of AMMC and
  $k$-AMMC capacities under finite-field ring isomorphisms.
- `Papers.arxiv_2210_14100.exists_kAmmcChannel_ne_of_subspaceDist_eq`: counterexample over
  $\mathbb{F}_2$ ($n = m = 4, k = 2, t = 1$) for subspace distance vs. $k$-AMMC transition
  probabilities.
- `Papers.arxiv_2210_14100.ammcChannel_gl_mul_gl`,
  `Papers.arxiv_2210_14100.isWeaklySymmetricChannel_kAmmcChannel`,
  `Papers.arxiv_2210_14100.channelCapacity_kAmmcChannel_eq_uniform`,
  `Papers.arxiv_2210_14100.channelCapacityBase_kAmmcChannel_eq_uniform`: two-sided general-linear
  invariance of AMMC transition probabilities, Gallager weak symmetry, and uniform
  capacity-achieving input distribution for the $k$-AMMC.
- `Papers.arxiv_2210_14100.channelCapacityBase_kAmmcChannel_le_ammcChannel`,
  `Papers.arxiv_2210_14100.channelCapacityBase_ammcChannel_le_sup_add_logb`,
  `Papers.arxiv_2210_14100.kAmmcAsymptoticFormula`,
  `Papers.arxiv_2210_14100.kAmmcAsymptoticFormula_def`,
  `Papers.arxiv_2210_14100.ammcAsymptoticFormula`,
  `Papers.arxiv_2210_14100.ammcAsymptoticFormula_def`,
  `Papers.arxiv_2210_14100.kAmmcAsymptoticFormula_le_ammcAsymptoticFormula`,
  `Papers.arxiv_2210_14100.exists_kAmmcAsymptoticFormula_eq_ammcAsymptoticFormula`,
  `Papers.arxiv_2210_14100.sup_kAmmcAsymptoticFormula_eq_ammcAsymptoticFormula`:
  rank-conditioning capacity sandwich and discrete quadratic maximization for the AMMC capacity.

## Source correspondence

- `main.tex`:
  - Section 1: `Papers.arxiv_2210_14100.ammcChannel`.
  - Section 3:
    `Papers.arxiv_2210_14100.exists_kAmmcChannel_ne_of_subspaceDist_eq`.
  - Section 5, Lemma 5:
    `Papers.arxiv_2210_14100.ammcChannel_gl_mul_gl`,
    `Papers.arxiv_2210_14100.isWeaklySymmetricChannel_kAmmcChannel`,
    `Papers.arxiv_2210_14100.channelCapacity_kAmmcChannel_eq_uniform`,
    `Papers.arxiv_2210_14100.channelCapacityBase_kAmmcChannel_eq_uniform`.
  - Section 6:
    `Papers.arxiv_2210_14100.channelCapacityBase_kAmmcChannel_le_ammcChannel`,
    `Papers.arxiv_2210_14100.channelCapacityBase_ammcChannel_le_sup_add_logb`,
    `Papers.arxiv_2210_14100.kAmmcAsymptoticFormula`,
    `Papers.arxiv_2210_14100.ammcAsymptoticFormula`,
    `Papers.arxiv_2210_14100.kAmmcAsymptoticFormula_le_ammcAsymptoticFormula`,
    `Papers.arxiv_2210_14100.exists_kAmmcAsymptoticFormula_eq_ammcAsymptoticFormula`,
    `Papers.arxiv_2210_14100.sup_kAmmcAsymptoticFormula_eq_ammcAsymptoticFormula`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_14100

open InformationTheory SubspaceCode MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix

/-! ### 1. Canonical AMMC and $k$-AMMC Channels, Joint Law, and Field Isomorphism Invariance -/

section ChannelDefinitions

/-- Canonical `Fintype` structure on `Matrix.GeneralLinearGroup (Fin n) F` over a finite field
$F$. -/
noncomputable scoped instance instFintypeGeneralLinearGroup {F : Type*} [Field F] [Fintype F]
    {n : ℕ} : Fintype (Matrix.GeneralLinearGroup (Fin n) F) := by
  classical exact inferInstance

/-- Canonical `Nonempty` structure on `Matrix.GeneralLinearGroup (Fin n) F`. -/
scoped instance instNonemptyGeneralLinearGroup {F : Type*} [Field F] {n : ℕ} :
    Nonempty (Matrix.GeneralLinearGroup (Fin n) F) :=
  ⟨1⟩

/-- The Additive-Multiplicative Matrix Channel (AMMC) over a finite field $F$ with parameters
$n, m, t$ satisfying $t \le \min\{n, m\}$: on input $X \in M_{n \times m}(F)$, outputs
$Y = A(X + W)$ where $A \in \mathrm{GL}_n(F)$ and $W \in M_{n \times m}(F)$ with
$\mathrm{rank}(W) = t$ are chosen uniformly and independently at random. -/
noncomputable def ammcChannel (F : Type*) [Field F] [Fintype F] (n m t : ℕ)
    (ht : t ≤ min n m) (X : Matrix (Fin n) (Fin m) F) : PMF (Matrix (Fin n) (Fin m) F) :=
  let _ : Nonempty {W : Matrix (Fin n) (Fin m) F // W.rank = t} := nonempty_matrix_rank_eq ht
  (PMF.uniformFintype (Matrix.GeneralLinearGroup (Fin n) F)).bind fun A ↦
    (PMF.uniformFintype {W : Matrix (Fin n) (Fin m) F // W.rank = t}).map fun W ↦
      (A : Matrix (Fin n) (Fin n) F) * (X + W.1)

/-- Definitional unfolding of `ammcChannel`. -/
theorem ammcChannel_def (F : Type*) [Field F] [Fintype F] (n m t : ℕ)
    (ht : t ≤ min n m) (X : Matrix (Fin n) (Fin m) F) :
    ammcChannel F n m t ht X =
      let _ : Nonempty {W : Matrix (Fin n) (Fin m) F // W.rank = t} := nonempty_matrix_rank_eq ht
      (PMF.uniformFintype (Matrix.GeneralLinearGroup (Fin n) F)).bind fun A ↦
        (PMF.uniformFintype {W : Matrix (Fin n) (Fin m) F // W.rank = t}).map fun W ↦
          (A : Matrix (Fin n) (Fin n) F) * (X + W.1) := by
  rfl

/-- The rank-$k$ input Additive-Multiplicative Matrix Channel ($k$-AMMC): restriction of
`ammcChannel F n m t ht` to input matrices $X \in M_{n \times m}(F)$ of rank $k$. -/
noncomputable def kAmmcChannel (F : Type*) [Field F] [Fintype F] (n m k t : ℕ)
    (ht : t ≤ min n m) (X : {M : Matrix (Fin n) (Fin m) F // M.rank = k}) :
    PMF (Matrix (Fin n) (Fin m) F) :=
  ammcChannel F n m t ht X.1

/-- Definitional unfolding of `kAmmcChannel`. -/
theorem kAmmcChannel_def (F : Type*) [Field F] [Fintype F] (n m k t : ℕ)
    (ht : t ≤ min n m) (X : {M : Matrix (Fin n) (Fin m) F // M.rank = k}) :
    kAmmcChannel F n m k t ht X = ammcChannel F n m t ht X.1 := by
  rfl

/-- Pointwise evaluation of `kAmmcChannel` in terms of `ammcChannel`. -/
@[simp, grind =]
theorem kAmmcChannel_apply (F : Type*) [Field F] [Fintype F] (n m k t : ℕ)
    (ht : t ≤ min n m) (X : {M : Matrix (Fin n) (Fin m) F // M.rank = k})
    (Y : Matrix (Fin n) (Fin m) F) :
    kAmmcChannel F n m k t ht X Y = ammcChannel F n m t ht X.1 Y := by
  rfl

private lemma toOuterMeasure_uniform_kAmmcChannel_eq (F : Type*) [Field F] [Fintype F]
    (n m k t : ℕ) (hk : k ≤ min n m) (ht : t ≤ min n m)
    (S : Set ({M : Matrix (Fin n) (Fin m) F // M.rank = k} × Matrix (Fin n) (Fin m) F)) :
    let _ : Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = k} := nonempty_matrix_rank_eq hk
    let _ : Nonempty {W : Matrix (Fin n) (Fin m) F // W.rank = t} := nonempty_matrix_rank_eq ht
    (channelJointPMF
      (PMF.uniformFintype {M : Matrix (Fin n) (Fin m) F // M.rank = k})
      (kAmmcChannel F n m k t ht)).toOuterMeasure S =
      (PMF.uniformFintype
        ({M : Matrix (Fin n) (Fin m) F // M.rank = k} ×
          {W : Matrix (Fin n) (Fin m) F // W.rank = t} ×
          Matrix.GeneralLinearGroup (Fin n) F)).toOuterMeasure
        {p | (p.1, (p.2.2 : Matrix (Fin n) (Fin n) F) * (p.1.1 + p.2.1.1)) ∈ S} := by
  intro _ _
  classical
  let α := {M : Matrix (Fin n) (Fin m) F // M.rank = k}
  let β := {W : Matrix (Fin n) (Fin m) F // W.rank = t}
  let γ := Matrix.GeneralLinearGroup (Fin n) F
  let f : α × β × γ → α × Matrix (Fin n) (Fin m) F :=
    fun p ↦ (p.1, (p.2.2 : Matrix (Fin n) (Fin n) F) * (p.1.1 + p.2.1.1))
  have hjoint :
      channelJointPMF (PMF.uniformFintype α) (kAmmcChannel F n m k t ht) =
        (PMF.uniformFintype (α × β × γ)).map f := by
    ext ⟨X, Y⟩
    rw [channelJointPMF_apply, kAmmcChannel_apply, ammcChannel_def, PMF.bind_apply,
      tsum_fintype]
    simp only [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply,
      Fintype.card_prod, Nat.cast_mul]
    have hinv :
        (Fintype.card α : ℝ≥0∞)⁻¹ * ((Fintype.card β : ℝ≥0∞)⁻¹ * (Fintype.card γ : ℝ≥0∞)⁻¹) =
          (Fintype.card α * (Fintype.card β * Fintype.card γ) : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _)),
        ← ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _))]
    have hsum_A :
        (∑ A : γ, (Fintype.card γ : ℝ≥0∞)⁻¹ *
            ∑ W : β, if Y = (A : Matrix (Fin n) (Fin n) F) * (X.1 + W.1)
              then (Fintype.card β : ℝ≥0∞)⁻¹ else 0) =
          (Fintype.card β : ℝ≥0∞)⁻¹ * (Fintype.card γ : ℝ≥0∞)⁻¹ *
            ∑ p : β × γ, if (X, Y) = (X, (p.2 : Matrix (Fin n) (Fin n) F) * (X.1 + p.1.1))
              then 1 else 0 := by
      simp_rw [Finset.mul_sum, Fintype.sum_prod_type,
        Finset.sum_comm (s := (Finset.univ : Finset γ)),
        mul_ite, mul_one, mul_zero, Prod.mk.injEq, true_and]
      refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun A _ ↦ ?_
      by_cases hEq : Y = (A : Matrix (Fin n) (Fin n) F) * (X.1 + W.1)
      · simp [hEq, mul_comm]
      · simp [hEq]
    have hsum_X :
        (∑ p : α × β × γ, if (X, Y) = f p then
            (Fintype.card α * (Fintype.card β * Fintype.card γ) : ℝ≥0∞)⁻¹ else 0) =
          (Fintype.card α : ℝ≥0∞)⁻¹ * ((Fintype.card β : ℝ≥0∞)⁻¹ * (Fintype.card γ : ℝ≥0∞)⁻¹) *
            ∑ p : β × γ, if (X, Y) = (X, (p.2 : Matrix (Fin n) (Fin n) F) * (X.1 + p.1.1))
              then 1 else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single X]
      · simp_rw [Fintype.sum_prod_type, Finset.mul_sum, f, Prod.mk.injEq, true_and, hinv]
        refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun A _ ↦ ?_
        split_ifs <;> ring
      · intro X' _ hX'
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        simp [f, Prod.mk.injEq, Ne.symm hX']
      · simp
    have hgoal :
        (Fintype.card α : ℝ≥0∞)⁻¹ *
            (∑ A : γ, (Fintype.card γ : ℝ≥0∞)⁻¹ *
              ∑ W : β, if Y = (A : Matrix (Fin n) (Fin n) F) * (X.1 + W.1)
                then (Fintype.card β : ℝ≥0∞)⁻¹ else 0) =
          ∑ p : α × β × γ, if (X, Y) = f p then
            (Fintype.card α * (Fintype.card β * Fintype.card γ) : ℝ≥0∞)⁻¹ else 0 := by
      rw [hsum_A, hsum_X, ← mul_assoc]
    convert hgoal
  rw [hjoint, PMF.toOuterMeasure_map_apply]
  rfl

/-- **Joint-law bridge**: for uniform rank-$k$ input over $F$, the joint input–output probability
of any event $S$ under `kAmmcChannel` equals the uniform probability over triples $(X, W, A)$
such that $(X, A(X + W)) \in S$. -/
theorem toReal_toOuterMeasure_channelJoint_uniform_kAmmcChannel (F : Type*) [Field F] [Fintype F]
    (n m k t : ℕ) (hk : k ≤ min n m) (ht : t ≤ min n m)
    (S : Set ({M : Matrix (Fin n) (Fin m) F // M.rank = k} × Matrix (Fin n) (Fin m) F)) :
    let _ : Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = k} := nonempty_matrix_rank_eq hk
    let _ : Nonempty {W : Matrix (Fin n) (Fin m) F // W.rank = t} := nonempty_matrix_rank_eq ht
    ((channelJointPMF
      (PMF.uniformFintype {M : Matrix (Fin n) (Fin m) F // M.rank = k})
      (kAmmcChannel F n m k t ht)).toOuterMeasure S).toReal =
      ((PMF.uniformFintype
        ({M : Matrix (Fin n) (Fin m) F // M.rank = k} ×
          {W : Matrix (Fin n) (Fin m) F // W.rank = t} ×
          Matrix.GeneralLinearGroup (Fin n) F)).toOuterMeasure
        {p | (p.1, (p.2.2 : Matrix (Fin n) (Fin n) F) * (p.1.1 + p.2.1.1)) ∈ S}).toReal := by
  intro _ _
  rw [toOuterMeasure_uniform_kAmmcChannel_eq F n m k t hk ht S]

end ChannelDefinitions

section FieldIsomorphismInvariance

private lemma rank_mapMatrix_le_of_ringEquiv {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    (f : K₁ ≃+* K₂) {n m : ℕ} (A : Matrix (Fin n) (Fin m) K₁) :
    (A.map f).rank ≤ A.rank := by
  classical
  set r := A.rank
  have hdim : Module.finrank K₁ (rowSpace A) = r := finrank_rowSpace A
  let b := Module.finBasis K₁ (rowSpace A)
  let v : Fin r → (Fin m → K₁) := fun i ↦ (b (Fin.cast hdim.symm i) : Fin m → K₁)
  have hspan : Submodule.span K₁ (Set.range v) = rowSpace A := by
    have h1' := Submodule.map_span (rowSpace A).subtype (Set.range b)
    rw [b.span_eq, Submodule.map_top, Submodule.range_subtype] at h1'
    have hr : Set.range v = Subtype.val '' Set.range b := by
      ext x
      simp only [v, Set.mem_range, Set.mem_image, exists_exists_eq_and]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hdim.symm i, hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨Fin.cast hdim i, by simpa using hi⟩⟩
    rw [hr]
    exact h1'.symm
  let mapVec : (Fin m → K₁) → (Fin m → K₂) := fun w j ↦ f (w j)
  have hmem : ∀ i : Fin n,
      (A.map f).row i ∈ Submodule.span K₂ (Set.range fun l : Fin r ↦ mapVec (v l)) := by
    intro i
    have hi : A.row i ∈ Submodule.span K₁ (Set.range v) := by
      rw [hspan]; exact row_mem_rowSpace A i
    rw [Submodule.mem_span_range_iff_exists_fun] at hi ⊢
    obtain ⟨c, hc⟩ := hi
    refine ⟨fun l ↦ f (c l), ?_⟩
    ext j
    have hcj := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
      Matrix.map_apply, mapVec] at hcj ⊢
    rw [← hcj, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ (map_mul f _ _).symm
  have hle : rowSpace (A.map f) ≤ Submodule.span K₂ (Set.range fun l : Fin r ↦ mapVec (v l)) := by
    rw [rowSpace_eq_span_row, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hmem i
  have hfin := (Submodule.finrank_mono hle).trans (finrank_span_le_card _)
  rw [finrank_rowSpace] at hfin
  exact hfin.trans (by
    simpa [Set.toFinset_card] using Finset.card_image_le (s := (Finset.univ : Finset (Fin r))))

private lemma rank_mapMatrix_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂] (e : F₁ ≃+* F₂)
    {n m : ℕ} (M : Matrix (Fin n) (Fin m) F₁) :
    (M.map e).rank = M.rank := by
  have hback : (M.map e).map e.symm = M := by ext i j; simp
  refine le_antisymm (rank_mapMatrix_le_of_ringEquiv e M) ?_
  have h2 := rank_mapMatrix_le_of_ringEquiv e.symm (M.map e)
  rwa [hback] at h2

private lemma pmf_map_equiv_uniform {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  ext y
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm y)]
  · simp [PMF.uniformFintype_apply, Fintype.card_congr e]
  · intro x _ hx
    split_ifs with h
    · exact absurd (e.injective (by simpa using h.symm)) hx
    · rfl
  · simp

private def matrixMapEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂] (e : F₁ ≃+* F₂) (n m : ℕ) :
    Matrix (Fin n) (Fin m) F₁ ≃ Matrix (Fin n) (Fin m) F₂ where
  toFun M := M.map e
  invFun M := M.map e.symm
  left_inv M := by ext i j; simp
  right_inv M := by ext i j; simp

private def rankMatrixMapEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂] (e : F₁ ≃+* F₂)
    (n m r : ℕ) :
    {M : Matrix (Fin n) (Fin m) F₁ // M.rank = r} ≃
      {M : Matrix (Fin n) (Fin m) F₂ // M.rank = r} where
  toFun M := ⟨matrixMapEquiv e n m M.1, (rank_mapMatrix_ringEquiv e M.1).trans M.2⟩
  invFun M := ⟨(matrixMapEquiv e n m).symm M.1, (rank_mapMatrix_ringEquiv e.symm M.1).trans M.2⟩
  left_inv M := Subtype.ext ((matrixMapEquiv e n m).left_inv M.1)
  right_inv M := Subtype.ext ((matrixMapEquiv e n m).right_inv M.1)

private lemma mapMatrix_ammcChannel {F₁ F₂ : Type*} [Field F₁] [Fintype F₁] [Field F₂] [Fintype F₂]
    (e : F₁ ≃+* F₂) {n m t : ℕ} (ht : t ≤ min n m) (X : Matrix (Fin n) (Fin m) F₁) :
    (ammcChannel F₁ n m t ht X).map (fun M ↦ M.map e) =
      ammcChannel F₂ n m t ht (X.map e) := by
  let _ : Nonempty {W : Matrix (Fin n) (Fin m) F₁ // W.rank = t} := nonempty_matrix_rank_eq ht
  let _ : Nonempty {W : Matrix (Fin n) (Fin m) F₂ // W.rank = t} := nonempty_matrix_rank_eq ht
  let eW := rankMatrixMapEquiv e n m t
  let eA : Matrix.GeneralLinearGroup (Fin n) F₁ ≃ Matrix.GeneralLinearGroup (Fin n) F₂ :=
    (Matrix.GeneralLinearGroup.mapEquiv (Fin n) e).toEquiv
  have he_uniform_A :
      (PMF.uniformFintype (Matrix.GeneralLinearGroup (Fin n) F₁)).map eA =
        PMF.uniformFintype (Matrix.GeneralLinearGroup (Fin n) F₂) :=
    pmf_map_equiv_uniform eA
  have he_uniform_W :
      (PMF.uniformFintype {W : Matrix (Fin n) (Fin m) F₁ // W.rank = t}).map eW =
        PMF.uniformFintype {W : Matrix (Fin n) (Fin m) F₂ // W.rank = t} :=
    pmf_map_equiv_uniform eW
  rw [ammcChannel_def, ammcChannel_def]
  change ((PMF.uniformFintype (Matrix.GeneralLinearGroup (Fin n) F₁)).bind fun A ↦
      (PMF.uniformFintype {W : Matrix (Fin n) (Fin m) F₁ // W.rank = t}).map fun W ↦
        (A : Matrix (Fin n) (Fin n) F₁) * (X + W.1)).map (fun M ↦ M.map e) =
    (PMF.uniformFintype (Matrix.GeneralLinearGroup (Fin n) F₂)).bind fun A ↦
      (PMF.uniformFintype {W : Matrix (Fin n) (Fin m) F₂ // W.rank = t}).map fun W ↦
        (A : Matrix (Fin n) (Fin n) F₂) * (X.map e + W.1)
  rw [← he_uniform_A, PMF.map_bind, PMF.bind_map]
  refine congrArg ((PMF.uniformFintype (Matrix.GeneralLinearGroup (Fin n) F₁)).bind)
    (funext fun A₁ ↦ ?_)
  rw [← he_uniform_W]
  dsimp only [Function.comp_apply]
  rw [PMF.map_comp, PMF.map_comp]
  refine congrArg (fun f ↦ (PMF.uniformFintype _).map f) (funext fun W₁ ↦ ?_)
  ext i j
  simp only [Function.comp_apply, eW, rankMatrixMapEquiv, matrixMapEquiv, eA, Equiv.coe_fn_mk,
    MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, Matrix.GeneralLinearGroup.coe_mapEquiv_apply,
    RingEquiv.mapMatrix_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_mul, map_add]

/-- Capacity of `ammcChannel` (in bits) is invariant under finite-field ring isomorphisms. -/
theorem channelCapacity_ammcChannel_equiv {F₁ F₂ : Type*} [Field F₁] [Fintype F₁]
    [Field F₂] [Fintype F₂] (e : F₁ ≃+* F₂) (n m t : ℕ) (ht : t ≤ min n m) :
    infoCapacity (ammcChannel F₁ n m t ht) =
      infoCapacity (ammcChannel F₂ n m t ht) := by
  let eM := matrixMapEquiv e n m
  have hchan :
      (fun X : Matrix (Fin n) (Fin m) F₂ ↦
        (ammcChannel F₁ n m t ht (eM.symm X)).map eM) =
        ammcChannel F₂ n m t ht := by
    ext X Y
    have hmap := mapMatrix_ammcChannel e ht (eM.symm X)
    have hX : (eM.symm X).map e = X := eM.apply_symm_apply X
    rw [hX] at hmap
    exact congrArg (fun p : PMF _ ↦ p Y) hmap
  rw [← hchan]
  exact (infoCapacity_equiv eM.symm eM (ammcChannel F₁ n m t ht)).symm

/-- Base-$b$ capacity of `ammcChannel` is invariant under finite-field ring isomorphisms. -/
theorem channelCapacityBase_ammcChannel_equiv {F₁ F₂ : Type*} [Field F₁] [Fintype F₁]
    [Field F₂] [Fintype F₂] (e : F₁ ≃+* F₂) (b : ℝ) (n m t : ℕ) (ht : t ≤ min n m) :
    infoCapacityBase b (ammcChannel F₁ n m t ht) =
      infoCapacityBase b (ammcChannel F₂ n m t ht) := by
  rw [infoCapacityBase_def, infoCapacityBase_def,
    channelCapacity_ammcChannel_equiv e n m t ht]

/-- Capacity of `kAmmcChannel` (in bits) is invariant under finite-field ring isomorphisms. -/
theorem channelCapacity_kAmmcChannel_equiv {F₁ F₂ : Type*} [Field F₁] [Fintype F₁]
    [Field F₂] [Fintype F₂] (e : F₁ ≃+* F₂) (n m k t : ℕ) (ht : t ≤ min n m) :
    infoCapacity (kAmmcChannel F₁ n m k t ht) =
      infoCapacity (kAmmcChannel F₂ n m k t ht) := by
  let eM := matrixMapEquiv e n m
  let eX := rankMatrixMapEquiv e n m k
  have hchan :
      (fun X : {M : Matrix (Fin n) (Fin m) F₂ // M.rank = k} ↦
        (kAmmcChannel F₁ n m k t ht (eX.symm X)).map eM) =
        kAmmcChannel F₂ n m k t ht := by
    ext X Y
    have hmap := mapMatrix_ammcChannel e ht (eX.symm X).1
    have hX : (eX.symm X).1.map e = X.1 := eM.apply_symm_apply X.1
    rw [hX] at hmap
    exact congrArg (fun p : PMF _ ↦ p Y) hmap
  rw [← hchan]
  exact (infoCapacity_equiv eX.symm eM (kAmmcChannel F₁ n m k t ht)).symm

/-- Base-$b$ capacity of `kAmmcChannel` is invariant under finite-field ring isomorphisms. -/
theorem channelCapacityBase_kAmmcChannel_equiv {F₁ F₂ : Type*} [Field F₁] [Fintype F₁]
    [Field F₂] [Fintype F₂] (e : F₁ ≃+* F₂) (b : ℝ) (n m k t : ℕ) (ht : t ≤ min n m) :
    infoCapacityBase b (kAmmcChannel F₁ n m k t ht) =
      infoCapacityBase b (kAmmcChannel F₂ n m k t ht) := by
  rw [infoCapacityBase_def, infoCapacityBase_def,
    channelCapacity_kAmmcChannel_equiv e n m k t ht]

end FieldIsomorphismInvariance

/-! ### 2. Subspace Distance Counterexample -/

section SubspaceCounterexample

/-- Over $\mathbb{F}_2$ with $n = m = 4$, $k = 2$, and $t = 1$, there exist a rank-$2$ matrix $X$
and two output matrices $Y_1, Y_2$ with equal subspace distance
$d(\mathrm{row}(X), \mathrm{row}(Y_1)) = d(\mathrm{row}(X), \mathrm{row}(Y_2)) = 2$ such that
$k\text{-AMMC}(X)(Y_2) \ne 0$ while $k\text{-AMMC}(X)(Y_1) = 0$. -/
theorem exists_kAmmcChannel_ne_of_subspaceDist_eq :
    ∃ (X : Matrix (Fin 4) (Fin 4) (ZMod 2)) (hX : X.rank = 2)
      (Y₁ Y₂ : Matrix (Fin 4) (Fin 4) (ZMod 2)),
      subspaceDist (rowSpace X) (rowSpace Y₁) = 2 ∧
      subspaceDist (rowSpace X) (rowSpace Y₂) = 2 ∧
      kAmmcChannel (ZMod 2) 4 4 2 1 (by decide) ⟨X, hX⟩ Y₂ ≠ 0 ∧
      kAmmcChannel (ZMod 2) 4 4 2 1 (by decide) ⟨X, hX⟩ Y₁ = 0 := by
  let X : Matrix (Fin 4) (Fin 4) (ZMod 2) := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 1 else 0
  let Y₁ : Matrix (Fin 4) (Fin 4) (ZMod 2) := 0
  let Y₂ : Matrix (Fin 4) (Fin 4) (ZMod 2) := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 2 then 1 else 0
  let W₀ : Matrix (Fin 4) (Fin 4) (ZMod 2) := Matrix.of fun i j ↦
    if i = 1 ∧ (j = 1 ∨ j = 2) then 1 else 0
  let e₀ : Fin 4 → ZMod 2 := Pi.single (0 : Fin 4) (1 : ZMod 2)
  let e₁ : Fin 4 → ZMod 2 := Pi.single (1 : Fin 4) (1 : ZMod 2)
  let e₂ : Fin 4 → ZMod 2 := Pi.single (2 : Fin 4) (1 : ZMod 2)
  have hX_row0 : X.row 0 = e₀ := by ext j; fin_cases j <;> simp [X, e₀]
  have hX_row1 : X.row 1 = e₁ := by ext j; fin_cases j <;> simp [X, e₁]
  have hX_row2 : X.row 2 = 0 := by ext j; fin_cases j <;> simp [X]
  have hX_row3 : X.row 3 = 0 := by ext j; fin_cases j <;> simp [X]
  have hY2_row0 : Y₂.row 0 = e₀ := by ext j; fin_cases j <;> simp [Y₂, e₀]
  have hY2_row1 : Y₂.row 1 = e₂ := by ext j; fin_cases j <;> simp [Y₂, e₂]
  have hY2_row2 : Y₂.row 2 = 0 := by ext j; fin_cases j <;> simp [Y₂]
  have hY2_row3 : Y₂.row 3 = 0 := by ext j; fin_cases j <;> simp [Y₂]
  have hW0_row0 : W₀.row 0 = 0 := by ext j; fin_cases j <;> simp [W₀]
  have hW0_row1 : W₀.row 1 = e₁ + e₂ := by ext j; fin_cases j <;> simp [W₀, e₁, e₂]
  have hW0_row2 : W₀.row 2 = 0 := by ext j; fin_cases j <;> simp [W₀]
  have hW0_row3 : W₀.row 3 = 0 := by ext j; fin_cases j <;> simp [W₀]
  have hX_space : rowSpace X = Submodule.span (ZMod 2) {e₀, e₁} := by
    rw [rowSpace_eq_span_row]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · change X.row 0 ∈ _; rw [hX_row0]; exact Submodule.subset_span (by simp)
      · change X.row 1 ∈ _; rw [hX_row1]; exact Submodule.subset_span (by simp)
      · change X.row 2 ∈ _; rw [hX_row2]; exact Submodule.zero_mem _
      · change X.row 3 ∈ _; rw [hX_row3]; exact Submodule.zero_mem _
    · intro v hv
      rcases hv with rfl | rfl
      · exact hX_row0 ▸ Submodule.subset_span ⟨0, rfl⟩
      · exact hX_row1 ▸ Submodule.subset_span ⟨1, rfl⟩
  have hY2_space : rowSpace Y₂ = Submodule.span (ZMod 2) {e₀, e₂} := by
    rw [rowSpace_eq_span_row]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · change Y₂.row 0 ∈ _; rw [hY2_row0]; exact Submodule.subset_span (by simp)
      · change Y₂.row 1 ∈ _; rw [hY2_row1]; exact Submodule.subset_span (by simp)
      · change Y₂.row 2 ∈ _; rw [hY2_row2]; exact Submodule.zero_mem _
      · change Y₂.row 3 ∈ _; rw [hY2_row3]; exact Submodule.zero_mem _
    · intro v hv
      rcases hv with rfl | rfl
      · exact hY2_row0 ▸ Submodule.subset_span ⟨0, rfl⟩
      · exact hY2_row1 ▸ Submodule.subset_span ⟨1, rfl⟩
  have hX_ind : LinearIndependent (ZMod 2) (![e₀, e₁]) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, e₀, e₁] at h0 h1
    fin_cases i
    · simpa using h0
    · simpa using h1
  have hY2_ind : LinearIndependent (ZMod 2) (![e₀, e₂]) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    have h2 := congrFun hg 2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, e₀, e₂] at h0 h2
    fin_cases i
    · simpa using h0
    · simpa using h2
  have hX_rank : X.rank = 2 := by
    rw [← finrank_rowSpace, hX_space,
      show ({e₀, e₁} : Set (Fin 4 → ZMod 2)) = Set.range (![e₀, e₁]) by
        ext v; simp; tauto,
      finrank_span_eq_card hX_ind, Fintype.card_fin]
  have hY2_rank : Y₂.rank = 2 := by
    rw [← finrank_rowSpace, hY2_space,
      show ({e₀, e₂} : Set (Fin 4 → ZMod 2)) = Set.range (![e₀, e₂]) by
        ext v; simp; tauto,
      finrank_span_eq_card hY2_ind, Fintype.card_fin]
  have hinf_XY2 : rowSpace X ⊓ rowSpace Y₂ = Submodule.span (ZMod 2) {e₀} := by
    refine le_antisymm ?_ (le_inf ?_ ?_)
    · intro v ⟨hvX, hvY⟩
      change v ∈ rowSpace X at hvX
      change v ∈ rowSpace Y₂ at hvY
      rw [hX_space, Submodule.mem_span_pair] at hvX
      rw [hY2_space, Submodule.mem_span_pair] at hvY
      obtain ⟨a, b, rfl⟩ := hvX
      obtain ⟨c, d, hcd⟩ := hvY
      have h1 : b = 0 := by
        have hv1 := congrFun hcd 1
        simp [e₀, e₁, e₂] at hv1
        exact hv1.symm
      rw [h1, zero_smul, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [hX_space]; exact Submodule.span_mono (by simp)
    · rw [hY2_space]; exact Submodule.span_mono (by simp)
  have hdist1 : subspaceDist (rowSpace X) (rowSpace Y₁) = 2 := by
    rw [show rowSpace Y₁ = ⊥ from rowSpace_zero, subspaceDist_bot_right, finrank_rowSpace, hX_rank]
  have hdist2 : subspaceDist (rowSpace X) (rowSpace Y₂) = 2 := by
    rw [subspaceDist_eq_add_sub_two_mul, finrank_rowSpace, finrank_rowSpace, hX_rank,
      hY2_rank, hinf_XY2,
      finrank_span_singleton (by intro h; have := congrFun h 0; simp [e₀] at this)]
  have hW0_space : rowSpace W₀ = Submodule.span (ZMod 2) {e₁ + e₂} := by
    rw [rowSpace_eq_span_row]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · change W₀.row 0 ∈ _; rw [hW0_row0]; exact Submodule.zero_mem _
      · change W₀.row 1 ∈ _; rw [hW0_row1]; exact Submodule.subset_span rfl
      · change W₀.row 2 ∈ _; rw [hW0_row2]; exact Submodule.zero_mem _
      · change W₀.row 3 ∈ _; rw [hW0_row3]; exact Submodule.zero_mem _
    · rintro v rfl
      exact hW0_row1 ▸ Submodule.subset_span ⟨1, rfl⟩
  have hW0_rank : W₀.rank = 1 := by
    rw [← finrank_rowSpace, hW0_space,
      finrank_span_singleton (by intro h; have := congrFun h 1; simp [e₁, e₂] at this)]
  have hXW0 : (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) * (X + W₀) = Y₂ := by
    rw [Matrix.one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [Matrix.add_apply, Matrix.of_apply, X, W₀, Y₂]
        decide
  have hY2_ne : kAmmcChannel (ZMod 2) 4 4 2 1 (by decide) ⟨X, hX_rank⟩ Y₂ ≠ 0 := by
    let _ : Nonempty {W : Matrix (Fin 4) (Fin 4) (ZMod 2) // W.rank = 1} :=
      nonempty_matrix_rank_eq (by decide : 1 ≤ min 4 4)
    rw [kAmmcChannel_apply, ammcChannel_def, ← PMF.mem_support_iff, PMF.mem_support_bind_iff]
    refine ⟨1, by simp, ?_⟩
    rw [PMF.mem_support_map_iff]
    exact ⟨⟨W₀, hW0_rank⟩, by simp, by simpa using hXW0⟩
  have hY1_eq : kAmmcChannel (ZMod 2) 4 4 2 1 (by decide) ⟨X, hX_rank⟩ Y₁ = 0 := by
    let _ : Nonempty {W : Matrix (Fin 4) (Fin 4) (ZMod 2) // W.rank = 1} :=
      nonempty_matrix_rank_eq (by decide : 1 ≤ min 4 4)
    rw [kAmmcChannel_apply, ammcChannel_def, PMF.bind_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun A _ ↦ ?_
    have hzero : ((PMF.uniformFintype {W : Matrix (Fin 4) (Fin 4) (ZMod 2) // W.rank = 1}).map
        fun W ↦ (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) * (X + W.1)) Y₁ = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun W _ ↦ ?_
      have hne : Y₁ ≠ (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) * (X + W.1) := by
        intro hEq
        have hsum0 : X + W.1 = 0 := by
          have hmul := congrArg ((↑A⁻¹ : Matrix (Fin 4) (Fin 4) (ZMod 2)) * ·) hEq.symm
          simpa [Y₁, ← Matrix.mul_assoc] using hmul
        have hW_eq : W.1 = -X := eq_neg_of_add_eq_zero_right hsum0
        have hrk : W.1.rank = (-X).rank := congrArg Matrix.rank hW_eq
        rw [← finrank_rowSpace (-X), rowSpace_neg, finrank_rowSpace, hX_rank, W.2] at hrk
        omega
      split_ifs with h
      · exact absurd h hne
      · rfl
    rw [hzero, mul_zero]
  exact ⟨X, hX_rank, Y₁, Y₂, hdist1, hdist2, hY2_ne, hY1_eq⟩

end SubspaceCounterexample

/-! ### 3. Gallager Weak Symmetry of the $k$-AMMC -/

section SymmetricChannel

/-- Two-sided general-linear invariance of AMMC transition probabilities:
$\mathrm{ammcChannel}(P X Q)(P Y Q) = \mathrm{ammcChannel}(X)(Y)$ for all
$P \in \mathrm{GL}_n(F)$ and $Q \in \mathrm{GL}_m(F)$. -/
theorem ammcChannel_gl_mul_gl {F : Type*} [Field F] [Fintype F] {n m t : ℕ}
    (ht : t ≤ min n m) (P : Matrix.GeneralLinearGroup (Fin n) F)
    (Q : Matrix.GeneralLinearGroup (Fin m) F) (X Y : Matrix (Fin n) (Fin m) F) :
    ammcChannel F n m t ht ((P : Matrix (Fin n) (Fin n) F) * X * (Q : Matrix (Fin m) (Fin m) F))
      ((P : Matrix (Fin n) (Fin n) F) * Y * (Q : Matrix (Fin m) (Fin m) F)) =
      ammcChannel F n m t ht X Y := by
  classical
  let _ : Nonempty {W : Matrix (Fin n) (Fin m) F // W.rank = t} := nonempty_matrix_rank_eq ht
  let eA : Matrix.GeneralLinearGroup (Fin n) F ≃ Matrix.GeneralLinearGroup (Fin n) F :=
    (Equiv.mulLeft P).trans (Equiv.mulRight P⁻¹)
  let eW : {W : Matrix (Fin n) (Fin m) F // W.rank = t} ≃
      {W : Matrix (Fin n) (Fin m) F // W.rank = t} :=
    { toFun := fun W ↦
        ⟨(P : Matrix (Fin n) (Fin n) F) * W.1 * (Q : Matrix (Fin m) (Fin m) F), by
          rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _
              ((Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit),
            Matrix.rank_mul_eq_right_of_isUnit_det _ _
              ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit), W.2]⟩
      invFun := fun W ↦
        ⟨(↑P⁻¹ : Matrix (Fin n) (Fin n) F) * W.1 * (↑Q⁻¹ : Matrix (Fin m) (Fin m) F), by
          rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _
              ((Matrix.isUnit_iff_isUnit_det _).mp Q⁻¹.isUnit),
            Matrix.rank_mul_eq_right_of_isUnit_det _ _
              ((Matrix.isUnit_iff_isUnit_det _).mp P⁻¹.isUnit), W.2]⟩
      left_inv := fun W ↦ Subtype.ext (by simp [Matrix.mul_assoc])
      right_inv := fun W ↦ Subtype.ext (by simp [Matrix.mul_assoc]) }
  rw [ammcChannel_def, ammcChannel_def, PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype,
    ← eA.sum_comp]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp only [PMF.uniformFintype_apply, PMF.map_apply, tsum_fintype]
  congr 1
  rw [← eW.sum_comp]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  have heq :
      ((P : Matrix (Fin n) (Fin n) F) * Y * (Q : Matrix (Fin m) (Fin m) F) =
          (eA A : Matrix (Fin n) (Fin n) F) *
            ((P : Matrix (Fin n) (Fin n) F) * X * (Q : Matrix (Fin m) (Fin m) F) + (eW W).1)) ↔
        (Y = (A : Matrix (Fin n) (Fin n) F) * (X + W.1)) := by
    have hmul :
        (eA A : Matrix (Fin n) (Fin n) F) *
            ((P : Matrix (Fin n) (Fin n) F) * X * (Q : Matrix (Fin m) (Fin m) F) + (eW W).1) =
          (P : Matrix (Fin n) (Fin n) F) * ((A : Matrix (Fin n) (Fin n) F) * (X + W.1)) *
            (Q : Matrix (Fin m) (Fin m) F) := by
      simp only [eA, eW, Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight,
        Equiv.coe_fn_mk, Units.val_mul]
      calc (P : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F) *
            (↑P⁻¹ : Matrix (Fin n) (Fin n) F) *
            ((P : Matrix (Fin n) (Fin n) F) * X * (Q : Matrix (Fin m) (Fin m) F) +
              (P : Matrix (Fin n) (Fin n) F) * W.1 * (Q : Matrix (Fin m) (Fin m) F))
          = (P : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F) *
              (↑P⁻¹ : Matrix (Fin n) (Fin n) F) *
              ((P : Matrix (Fin n) (Fin n) F) * (X + W.1) * (Q : Matrix (Fin m) (Fin m) F)) := by
            rw [← Matrix.add_mul, ← Matrix.mul_add]
        _ = (P : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F) *
              ((↑P⁻¹ : Matrix (Fin n) (Fin n) F) * (P : Matrix (Fin n) (Fin n) F)) *
              (X + W.1) * (Q : Matrix (Fin m) (Fin m) F) := by
            simp only [Matrix.mul_assoc]
        _ = (P : Matrix (Fin n) (Fin n) F) * ((A : Matrix (Fin n) (Fin n) F) * (X + W.1)) *
              (Q : Matrix (Fin m) (Fin m) F) := by
            rw [Units.inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul]
    constructor
    · intro h
      have h1 := congrArg
        ((↑P⁻¹ : Matrix (Fin n) (Fin n) F) * · * (↑Q⁻¹ : Matrix (Fin m) (Fin m) F)) h
      simpa [Matrix.mul_assoc] using h1
    · intro h; rw [h]
  simp [heq]

/-- For every finite field $F$ and parameters $k, t \le \min\{n, m\}$, the $k$-AMMC is weakly
symmetric in the sense of Gallager. -/
theorem isWeaklySymmetricChannel_kAmmcChannel (F : Type*) [Field F] [Fintype F]
    {n m k t : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m) :
    let _ : Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = k} := nonempty_matrix_rank_eq hk
    IsWeaklySymmetricChannel (kAmmcChannel F n m k t ht) := by
  intro _
  let G := Matrix.GeneralLinearGroup (Fin n) F × Matrix.GeneralLinearGroup (Fin m) F
  let _ : MulAction G (Matrix (Fin n) (Fin m) F) :=
    { smul := fun g M ↦
        (g.1 : Matrix (Fin n) (Fin n) F) * M * (↑g.2⁻¹ : Matrix (Fin m) (Fin m) F)
      one_smul := fun M ↦ by
        change (1 : Matrix (Fin n) (Fin n) F) * M * (1 : Matrix (Fin m) (Fin m) F) = M
        simp
      mul_smul := fun g₁ g₂ M ↦ by
        change (↑(g₁ * g₂).1 : Matrix (Fin n) (Fin n) F) * M *
            (↑(g₁ * g₂).2⁻¹ : Matrix (Fin m) (Fin m) F) =
          (g₁.1 : Matrix (Fin n) (Fin n) F) *
            ((g₂.1 : Matrix (Fin n) (Fin n) F) * M * (↑g₂.2⁻¹ : Matrix (Fin m) (Fin m) F)) *
            (↑g₁.2⁻¹ : Matrix (Fin m) (Fin m) F)
        rw [Prod.fst_mul, Prod.snd_mul, mul_inv_rev, Units.val_mul, Units.val_mul]
        simp only [Matrix.mul_assoc] }
  let _ : MulAction G {M : Matrix (Fin n) (Fin m) F // M.rank = k} :=
    { smul := fun g M ↦
        ⟨g • M.1, by
          change ((g.1 : Matrix (Fin n) (Fin n) F) * M.1 *
            (↑g.2⁻¹ : Matrix (Fin m) (Fin m) F)).rank = k
          rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _
              ((Matrix.isUnit_iff_isUnit_det _).mp g.2⁻¹.isUnit),
            Matrix.rank_mul_eq_right_of_isUnit_det _ _
              ((Matrix.isUnit_iff_isUnit_det _).mp g.1.isUnit), M.2]⟩
      one_smul := fun M ↦ Subtype.ext (one_smul G M.1)
      mul_smul := fun g₁ g₂ M ↦ Subtype.ext (mul_smul g₁ g₂ M.1) }
  have htrans : MulAction.IsPretransitive G {M : Matrix (Fin n) (Fin m) F // M.rank = k} := by
    refine ⟨fun X₁ X₂ ↦ ?_⟩
    obtain ⟨P, Q, hPQ⟩ := rank_eq_iff_exists_gl_mul_gl.mp (X₁.2.trans X₂.2.symm)
    refine ⟨(P, Q⁻¹), Subtype.ext ?_⟩
    change (P : Matrix (Fin n) (Fin n) F) * X₁.1 * (↑(Q⁻¹)⁻¹ : Matrix (Fin m) (Fin m) F) = X₂.1
    rw [inv_inv]
    exact hPQ
  refine isWeaklySymmetricChannel_of_mulAction (G := G) fun g X Y ↦ ?_
  change ammcChannel F n m t ht
      ((g.1 : Matrix (Fin n) (Fin n) F) * X.1 * (↑g.2⁻¹ : Matrix (Fin m) (Fin m) F))
      ((g.1 : Matrix (Fin n) (Fin n) F) * Y * (↑g.2⁻¹ : Matrix (Fin m) (Fin m) F)) =
    ammcChannel F n m t ht X.1 Y
  exact ammcChannel_gl_mul_gl ht g.1 g.2⁻¹ X.1 Y

/-- Capacity (in bits) of the $k$-AMMC is achieved by the uniform input distribution on rank-$k$
matrices. -/
theorem channelCapacity_kAmmcChannel_eq_uniform (F : Type*) [Field F] [Fintype F]
    {n m k t : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m) :
    let _ : Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = k} := nonempty_matrix_rank_eq hk
    infoCapacity (kAmmcChannel F n m k t ht) =
      channelMutualInfo (PMF.uniformFintype {M : Matrix (Fin n) (Fin m) F // M.rank = k})
        (kAmmcChannel F n m k t ht) := by
  intro _
  exact (isWeaklySymmetricChannel_kAmmcChannel F hk ht).infoCapacity_eq_uniform

/-- Base-$b$ capacity of the $k$-AMMC is achieved by the uniform input distribution on rank-$k$
matrices. -/
theorem channelCapacityBase_kAmmcChannel_eq_uniform (F : Type*) [Field F] [Fintype F]
    (b : ℝ) {n m k t : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m) :
    let _ : Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = k} := nonempty_matrix_rank_eq hk
    infoCapacityBase b (kAmmcChannel F n m k t ht) =
      channelMutualInfoBase b
        (PMF.uniformFintype {M : Matrix (Fin n) (Fin m) F // M.rank = k})
        (kAmmcChannel F n m k t ht) := by
  intro _
  exact (isWeaklySymmetricChannel_kAmmcChannel F hk ht).infoCapacityBase_eq_uniform b

end SymmetricChannel

/-! ### 4. Rank-Conditioning Capacity Sandwich and Discrete Quadratic Maximizer -/

section CapacitySandwichAndMaximizer

/-- Monotonicity of channel capacity from $k$-AMMC to AMMC: for every $k \le \min\{n, m\}$,
$C_{|F|}(k\text{-AMMC}) \le C_{|F|}(\text{AMMC})$. -/
theorem channelCapacityBase_kAmmcChannel_le_ammcChannel (F : Type*) [Field F] [Fintype F]
    {n m k t : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m) :
    let _ : Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = k} := nonempty_matrix_rank_eq hk
    infoCapacityBase (Fintype.card F) (kAmmcChannel F n m k t ht) ≤
      infoCapacityBase (Fintype.card F) (ammcChannel F n m t ht) := by
  intro _
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  exact infoCapacityBase_comp_le hq1 Subtype.val (ammcChannel F n m t ht)

/-- Rank-conditioning upper bound on AMMC capacity:
$C_{|F|}(\text{AMMC}) \le \max_{0 \le k \le \min\{n, m\}} C_{|F|}(k\text{-AMMC}) +
\log_{|F|}(\min\{n, m\} + 1)$. -/
theorem channelCapacityBase_ammcChannel_le_sup_add_logb (F : Type*) [Field F] [Fintype F]
    {n m t : ℕ} (ht : t ≤ min n m) :
    infoCapacityBase (Fintype.card F) (ammcChannel F n m t ht) ≤
      ((Finset.range (min n m + 1)).attach.sup' (by simp) fun ⟨k, hk⟩ ↦
        let _ : Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = k} :=
          nonempty_matrix_rank_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        infoCapacityBase (Fintype.card F) (kAmmcChannel F n m k t ht)) +
        Real.logb (Fintype.card F) (min n m + 1) := by
  classical
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hlog_pos : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos hq1
  set S_cap : ℝ := (Finset.range (min n m + 1)).attach.sup' (by simp) fun ⟨k, hk⟩ ↦
    let _ : Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = k} :=
      nonempty_matrix_rank_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    infoCapacityBase (Fintype.card F) (kAmmcChannel F n m k t ht)
  refine (infoCapacityBase_le_iff hq1).mpr fun p ↦ ?_
  let f : Matrix (Fin n) (Fin m) F → Fin (min n m + 1) :=
    fun M ↦ ⟨M.rank, Nat.lt_succ_of_le (le_min M.rank_le_height M.rank_le_width)⟩
  have hgrain := channelMutualInfoNat_le_map_add_sum_fiberCond p (ammcChannel F n m t ht) f
  have hmap_bd : pmfShannonEntropyReal (p.map f) ≤ Real.log (min n m + 1) := by
    simpa [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
      pmfShannonEntropyReal_le_log_card (p.map f)
  have hfib_bd : ∀ k : Fin (min n m + 1),
      (if hk_nz : p.map f k ≠ 0 then
        (p.map f k).toReal * channelMutualInfoNat (p.fiberCond f k hk_nz) (ammcChannel F n m t ht)
      else 0) ≤
        (p.map f k).toReal * (S_cap * Real.log (Fintype.card F : ℝ)) := by
    intro ⟨k, hk_lt⟩
    have hk_le : k ≤ min n m := Nat.lt_succ_iff.mp hk_lt
    let _ : Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = k} := nonempty_matrix_rank_eq hk_le
    split_ifs with hk_nz
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      let qk : PMF {M : Matrix (Fin n) (Fin m) F // M.rank = k} :=
        PMF.ofFintype (fun M ↦ p.fiberCond f ⟨k, hk_lt⟩ hk_nz M.1) (by
          have hsupp := PMF.support_fiberCond p f ⟨k, hk_lt⟩ hk_nz
          rw [← (p.fiberCond f ⟨k, hk_lt⟩ hk_nz).tsum_coe, tsum_fintype]
          let S_k := Finset.univ.filter fun M : Matrix (Fin n) (Fin m) F ↦ M.rank = k
          have hzero : ∀ M : Matrix (Fin n) (Fin m) F, M ∉ S_k →
              p.fiberCond f ⟨k, hk_lt⟩ hk_nz M = 0 := fun M hM ↦ by
            rw [PMF.apply_eq_zero_iff]
            intro hmem
            rw [hsupp] at hmem
            exact hM (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              congrArg Fin.val hmem.1⟩)
          rw [← Finset.sum_subset (Finset.subset_univ S_k) (fun M _ hM ↦ hzero M hM)]
          let e : {M : Matrix (Fin n) (Fin m) F // M.rank = k} ≃ S_k :=
            { toFun := fun M ↦ ⟨M.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.2⟩⟩
              invFun := fun M ↦ ⟨M.1, (Finset.mem_filter.mp M.2).2⟩
              left_inv := fun ⟨_, _⟩ ↦ rfl
              right_inv := fun ⟨_, _⟩ ↦ rfl }
          rw [← Finset.sum_coe_sort S_k]
          exact Equiv.sum_comp e fun M ↦ p.fiberCond f ⟨k, hk_lt⟩ hk_nz M.1)
      have hmap_qk : qk.map Subtype.val = p.fiberCond f ⟨k, hk_lt⟩ hk_nz := by
        ext M
        rw [PMF.map_apply, tsum_fintype]
        by_cases hM : M.rank = k
        · rw [Finset.sum_eq_single ⟨M, hM⟩]
          · simp [qk]
          · intro M' _ hne
            split_ifs with h
            · exact absurd (Subtype.ext h.symm) hne
            · rfl
          · simp
        · have h0_rhs : p.fiberCond f ⟨k, hk_lt⟩ hk_nz M = 0 := by
            rw [PMF.apply_eq_zero_iff, PMF.support_fiberCond]
            rintro ⟨hf, _⟩
            exact hM (congrArg Fin.val hf)
          rw [h0_rhs]
          refine Finset.sum_eq_zero fun M' _ ↦ ?_
          split_ifs with h
          · exact absurd (h ▸ M'.2) hM
          · rfl
      have hmi_eq :
          channelMutualInfoNat (p.fiberCond f ⟨k, hk_lt⟩ hk_nz) (ammcChannel F n m t ht) =
            channelMutualInfoNat qk (kAmmcChannel F n m k t ht) := by
        rw [← hmap_qk, channelMutualInfoNat_eq_log_two_mul_channelMutualInfo,
          channelMutualInfoNat_eq_log_two_mul_channelMutualInfo,
          ← channelMutualInfo_comp_left qk (ammcChannel F n m t ht) Subtype.val]
        rfl
      have hcap_le : channelMutualInfoNat qk (kAmmcChannel F n m k t ht) ≤
          infoCapacityBase (Fintype.card F) (kAmmcChannel F n m k t ht) *
            Real.log (Fintype.card F : ℝ) := by
        rw [infoCapacityBase_def, div_mul_cancel₀ _ hlog_pos.ne',
          channelMutualInfoNat_eq_log_two_mul_channelMutualInfo]
        exact mul_le_mul_of_nonneg_left
          (channelMutualInfo_le_infoCapacity qk (kAmmcChannel F n m k t ht))
          (Real.log_pos (by norm_num)).le
      have hsup_le :
          infoCapacityBase (Fintype.card F) (kAmmcChannel F n m k t ht) ≤ S_cap := by
        dsimp only [S_cap]
        exact Finset.le_sup' (f := fun x : {x // x ∈ Finset.range (min n m + 1)} ↦
          let _ : Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = x.1} :=
            nonempty_matrix_rank_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp x.2))
          infoCapacityBase (Fintype.card F) (kAmmcChannel F n m x.1 t ht))
          (Finset.mem_attach _ ⟨k, Finset.mem_range.mpr hk_lt⟩)
      rw [hmi_eq]
      exact hcap_le.trans (mul_le_mul_of_nonneg_right hsup_le hlog_pos.le)
    · have hp0 : (p.map f ⟨k, hk_lt⟩).toReal = 0 := by
        push Not at hk_nz; simp [hk_nz]
      rw [hp0, zero_mul]
  have hsum_bd :
      (∑ k : Fin (min n m + 1),
        if hk_nz : p.map f k ≠ 0 then
          (p.map f k).toReal * channelMutualInfoNat (p.fiberCond f k hk_nz) (ammcChannel F n m t ht)
        else 0) ≤ S_cap * Real.log (Fintype.card F : ℝ) := by
    calc _ ≤ ∑ k : Fin (min n m + 1),
            (p.map f k).toReal * (S_cap * Real.log (Fintype.card F : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ hfib_bd k
      _ = (∑ k : Fin (min n m + 1), (p.map f k).toReal) *
            (S_cap * Real.log (Fintype.card F : ℝ)) := by rw [← Finset.sum_mul]
      _ = S_cap * Real.log (Fintype.card F : ℝ) := by
          rw [PMF.sum_toReal_eq_one (p.map f), one_mul]
  rw [channelMutualInfoBase_def, div_le_iff₀ hlog_pos, add_mul,
    show Real.logb (Fintype.card F) (min n m + 1) * Real.log (Fintype.card F : ℝ) =
      Real.log (min n m + 1) by rw [Real.logb, div_mul_cancel₀ _ hlog_pos.ne']]
  exact hgrain.trans ((add_le_add hmap_bd hsum_bd).trans_eq (add_comm _ _))

/-- Asymptotic base-$q$ capacity formula for the $k$-AMMC:
$(m + s - k - r)s$ where $\delta = \max\{0, k + t - m\}$, $r = \min\{t + k, m, n\}$, and
$s = \min\{k, n + \delta - t\}$. -/
def kAmmcAsymptoticFormula (n m k t : ℕ) : ℝ :=
  let δ : ℤ := max 0 ((k : ℤ) + t - m)
  let r : ℤ := min ((t : ℤ) + k) (min m n)
  let s : ℤ := min k ((n : ℤ) + δ - t)
  (((m : ℤ) + s - k - r) * s : ℝ)

/-- Definitional unfolding of `kAmmcAsymptoticFormula`. -/
theorem kAmmcAsymptoticFormula_def (n m k t : ℕ) :
    kAmmcAsymptoticFormula n m k t =
      let δ : ℤ := max 0 ((k : ℤ) + t - m)
      let r : ℤ := min ((t : ℤ) + k) (min m n)
      let s : ℤ := min k ((n : ℤ) + δ - t)
      (((m : ℤ) + s - k - r) * s : ℝ) := by
  rfl

/-- Asymptotic base-$q$ capacity formula for the AMMC:
$(m - n)(n - t)$ if $2n \le m + t$, and $\lceil (m - t)/2 \rceil \lfloor (m - t)/2 \rfloor$
otherwise. -/
noncomputable def ammcAsymptoticFormula (n m t : ℕ) : ℝ :=
  if 2 * n ≤ m + t then (((m : ℤ) - n) * ((n : ℤ) - t) : ℝ)
  else (⌈((m : ℝ) - t) / 2⌉ : ℝ) * (⌊((m : ℝ) - t) / 2⌋ : ℝ)

/-- Definitional unfolding of `ammcAsymptoticFormula`. -/
theorem ammcAsymptoticFormula_def (n m t : ℕ) :
    ammcAsymptoticFormula n m t =
      if 2 * n ≤ m + t then (((m : ℤ) - n) * ((n : ℤ) - t) : ℝ)
      else (⌈((m : ℝ) - t) / 2⌉ : ℝ) * (⌊((m : ℝ) - t) / 2⌋ : ℝ) := by
  rfl

private lemma floor_mul_ceil_half_eq_nat (d : ℕ) :
    (⌈(d : ℝ) / 2⌉ : ℝ) * (⌊(d : ℝ) / 2⌋ : ℝ) = (((d - d / 2) * (d / 2) : ℕ) : ℝ) := by
  rcases Nat.even_or_odd' d with ⟨a, rfl | rfl⟩
  · have hhalf : ((2 * a : ℕ) : ℝ) / 2 = (a : ℝ) := by push_cast; ring
    rw [hhalf, Int.ceil_natCast, Int.floor_natCast]
    have hnat : 2 * a - (2 * a) / 2 = a := by omega
    have hdiv : (2 * a) / 2 = a := by omega
    rw [hnat, hdiv]
    push_cast
    ring
  · have hceil : ⌈((2 * a + 1 : ℕ) : ℝ) / 2⌉ = ((a + 1 : ℕ) : ℤ) := by
      rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    have hfloor : ⌊((2 * a + 1 : ℕ) : ℝ) / 2⌋ = (a : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [hceil, hfloor]
    have hnat : 2 * a + 1 - (2 * a + 1) / 2 = a + 1 := by omega
    have hdiv : (2 * a + 1) / 2 = a := by omega
    rw [hnat, hdiv]
    push_cast
    ring

private lemma quadratic_nat_le_floor_mul_ceil {d k : ℕ} (hk : k ≤ d) :
    (((d : ℤ) - k) * k : ℝ) ≤ (⌈(d : ℝ) / 2⌉ : ℝ) * (⌊(d : ℝ) / 2⌋ : ℝ) := by
  rw [floor_mul_ceil_half_eq_nat]
  have h1 : (((d : ℤ) - k) * k : ℝ) = (((d - k) * k : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hk]
    push_cast
    ring
  rw [h1]
  have hnat : (d - k) * k ≤ (d - d / 2) * (d / 2) := by
    have hq : 2 * (d / 2) ≤ d := Nat.mul_div_le d 2
    have hr : d ≤ 2 * (d / 2) + 1 := by omega
    have hdiff_le : ((d - d / 2 : ℕ) : ℤ) = (d : ℤ) - (d / 2 : ℕ) := by omega
    have hprod_le : (((d - k : ℕ) : ℤ) * (k : ℤ)) ≤
        (((d - d / 2 : ℕ) : ℤ) * ((d / 2 : ℕ) : ℤ)) := by
      rw [show ((d - k : ℕ) : ℤ) = (d : ℤ) - k by omega, hdiff_le]
      have hz1 : (2 : ℤ) * (d / 2 : ℕ) ≤ d := by exact_mod_cast hq
      have hz2 : (d : ℤ) ≤ 2 * (d / 2 : ℕ) + 1 := by exact_mod_cast hr
      have hsq : (0 : ℤ) ≤ ((k : ℤ) - (d / 2 : ℕ)) ^ 2 := sq_nonneg _
      have hdiff : ((d : ℤ) - (d / 2 : ℕ)) * (d / 2 : ℕ) - ((d : ℤ) - k) * k =
          ((k : ℤ) - (d / 2 : ℕ)) ^ 2 + (2 * (d / 2 : ℕ) - d) * ((k : ℤ) - (d / 2 : ℕ)) := by
        ring
      have hrem : (2 * (d / 2 : ℕ) - d : ℤ) = 0 ∨ (2 * (d / 2 : ℕ) - d : ℤ) = -1 := by omega
      rcases hrem with h0 | h1
      · rw [h0, zero_mul, add_zero] at hdiff; linarith
      · have h2 : (k : ℤ) - (d / 2 : ℕ) ≤ ((k : ℤ) - (d / 2 : ℕ)) ^ 2 := by
          nlinarith [sq_nonneg ((k : ℤ) - (d / 2 : ℕ) - 1),
            sq_nonneg ((k : ℤ) - (d / 2 : ℕ))]
        rw [h1] at hdiff; linarith
    exact_mod_cast hprod_le
  exact_mod_cast hnat

/-- Upper bound in the discrete quadratic maximization for the AMMC asymptotic capacity:
for all $0 \le k \le \min\{n, m\}$ and $t \le \min\{n, m\}$,
`kAmmcAsymptoticFormula n m k t ≤ ammcAsymptoticFormula n m t`. -/
theorem kAmmcAsymptoticFormula_le_ammcAsymptoticFormula {n m k t : ℕ}
    (hk : k ≤ min n m) (ht : t ≤ min n m) :
    kAmmcAsymptoticFormula n m k t ≤ ammcAsymptoticFormula n m t := by
  have htn : t ≤ n := ht.trans (Nat.min_le_left n m)
  have htm : t ≤ m := ht.trans (Nat.min_le_right n m)
  have hkn : k ≤ n := hk.trans (Nat.min_le_left n m)
  have hkm : k ≤ m := hk.trans (Nat.min_le_right n m)
  have hammc_nn : 0 ≤ ammcAsymptoticFormula n m t := by
    rw [ammcAsymptoticFormula_def]
    split_ifs with h2n
    · have hmn : n ≤ m := by omega
      exact mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ (m : ℤ) - n))
        (by exact_mod_cast (by omega : (0 : ℤ) ≤ (n : ℤ) - t))
    · rw [show ((m : ℝ) - t) = ((m - t : ℕ) : ℝ) by rw [Nat.cast_sub htm],
        floor_mul_ceil_half_eq_nat]
      positivity
  rcases le_or_gt (k + t) m with hkt | hkt
  · have hk_val : kAmmcAsymptoticFormula n m k t =
        (((m : ℤ) - t - k) * min (k : ℤ) ((n : ℤ) - t) : ℝ) := by
      rw [kAmmcAsymptoticFormula_def]; dsimp only
      have hδ : max (0 : ℤ) ((k : ℤ) + t - m) = 0 := max_eq_left (by omega)
      have hr : min ((t : ℤ) + k) (min (m : ℤ) n) = (t : ℤ) + min (k : ℤ) ((n : ℤ) - t) := by
        omega
      have hs : min (k : ℤ) ((n : ℤ) + max (0 : ℤ) ((k : ℤ) + t - m) - t) =
          min (k : ℤ) ((n : ℤ) - t) := by rw [hδ]; omega
      rw [hr, hs]; push_cast; ring
    rw [hk_val]
    have hstep1 : (((m : ℤ) - t - k) * min (k : ℤ) ((n : ℤ) - t) : ℝ) ≤
        (((m : ℤ) - t - min (k : ℤ) ((n : ℤ) - t)) * min (k : ℤ) ((n : ℤ) - t) : ℝ) := by
      have hmin_nn : (0 : ℝ) ≤ (min (k : ℤ) ((n : ℤ) - t) : ℤ) := by
        exact_mod_cast le_min (Int.natCast_nonneg k) (by omega : (0 : ℤ) ≤ (n : ℤ) - t)
      have hle : ((m : ℤ) - t - k : ℝ) ≤ ((m : ℤ) - t - min (k : ℤ) ((n : ℤ) - t) : ℝ) := by
        exact_mod_cast show (m : ℤ) - t - k ≤ (m : ℤ) - t - min (k : ℤ) ((n : ℤ) - t) by omega
      exact mul_le_mul_of_nonneg_right hle hmin_nn
    refine hstep1.trans ?_
    set k' : ℕ := min k (n - t)
    have hk'_cast : (min (k : ℤ) ((n : ℤ) - t) : ℤ) = (k' : ℤ) := by omega
    have hmin_eq : (((m : ℤ) - t - min (k : ℤ) ((n : ℤ) - t)) * min (k : ℤ) ((n : ℤ) - t) : ℝ) =
        (((m - t : ℕ) : ℝ) - k') * k' := by
      have h1 : (((m : ℤ) - t - min (k : ℤ) ((n : ℤ) - t)) * min (k : ℤ) ((n : ℤ) - t) : ℤ) =
          ((m : ℤ) - t - k') * k' := by rw [hk'_cast]
      have h2 : (((((m : ℤ) - t - min (k : ℤ) ((n : ℤ) - t)) * min (k : ℤ) ((n : ℤ) - t) :
          ℤ) : ℝ)) = (((m : ℤ) - t - k') * k' : ℤ) := congrArg Int.cast h1
      rw [Nat.cast_sub htm]
      push_cast at h2 ⊢
      exact h2
    rw [hmin_eq, ammcAsymptoticFormula_def]
    split_ifs with h2n
    · have hk'_le : k' ≤ n - t := Nat.min_le_right k (n - t)
      have h1 : (((m : ℤ) - n) * ((n : ℤ) - t) : ℤ) - (((m : ℤ) - t - k') * k') =
          (((n : ℤ) - t) - k') * (((m : ℤ) + t - 2 * n) + ((n : ℤ) - t - k')) := by ring
      have hfac1 : (0 : ℤ) ≤ (n : ℤ) - t - k' := by omega
      have hfac2 : (0 : ℤ) ≤ (m : ℤ) + t - 2 * n + ((n : ℤ) - t - k') := by omega
      have hnn : (((m : ℤ) - t - k') * k' : ℤ) ≤ ((m : ℤ) - n) * ((n : ℤ) - t) := by
        linarith [mul_nonneg hfac1 hfac2]
      have hnn_r : ((((m : ℤ) - t - k') * k' : ℤ) : ℝ) ≤
          ((((m : ℤ) - n) * ((n : ℤ) - t) : ℤ) : ℝ) := by exact_mod_cast hnn
      rw [Nat.cast_sub htm]; push_cast at hnn_r ⊢; exact hnn_r
    · have hk'_le : k' ≤ m - t := (Nat.min_le_left k (n - t)).trans (by omega)
      rw [show ((m : ℝ) - t) = ((m - t : ℕ) : ℝ) by rw [Nat.cast_sub htm]]
      have hq := quadratic_nat_le_floor_mul_ceil (d := m - t) hk'_le
      push_cast at hq; exact hq
  · have hzero : kAmmcAsymptoticFormula n m k t = 0 := by
      rw [kAmmcAsymptoticFormula_def]; dsimp only
      have hδ : max (0 : ℤ) ((k : ℤ) + t - m) = (k : ℤ) + t - m := max_eq_right (by omega)
      have hmr : (m : ℤ) + min (k : ℤ) ((n : ℤ) + max (0 : ℤ) ((k : ℤ) + t - m) - t) - k -
          min ((t : ℤ) + k) (min (m : ℤ) n) = 0 := by rw [hδ]; omega
      have hmr_r : (((m : ℤ) + min (k : ℤ) ((n : ℤ) + max (0 : ℤ) ((k : ℤ) + t - m) - t) - k -
          min ((t : ℤ) + k) (min (m : ℤ) n) : ℤ) : ℝ) = 0 := by exact_mod_cast hmr
      push_cast at hmr_r ⊢
      rw [hmr_r, zero_mul]
    rw [hzero]; exact hammc_nn

/-- Attainment in the discrete quadratic maximization for the AMMC asymptotic capacity:
for $t \le \min\{n, m\}$, `ammcAsymptoticFormula n m t` is achieved at $k = n - t$
when $2n \le m + t$ and at $k = (m - t)/2$ when $m + t < 2n$. -/
theorem exists_kAmmcAsymptoticFormula_eq_ammcAsymptoticFormula {n m t : ℕ}
    (ht : t ≤ min n m) :
    ∃ k ≤ min n m, kAmmcAsymptoticFormula n m k t = ammcAsymptoticFormula n m t := by
  have htn : t ≤ n := ht.trans (Nat.min_le_left n m)
  have htm : t ≤ m := ht.trans (Nat.min_le_right n m)
  by_cases h2n : 2 * n ≤ m + t
  · refine ⟨n - t, by omega, ?_⟩
    rw [kAmmcAsymptoticFormula_def, ammcAsymptoticFormula_def]
    split_ifs
    dsimp only
    have hδ : max (0 : ℤ) (((n - t : ℕ) : ℤ) + t - m) = 0 := max_eq_left (by omega)
    have hr : min ((t : ℤ) + (n - t : ℕ)) (min (m : ℤ) n) = n := by omega
    have hs : min ((n - t : ℕ) : ℤ) ((n : ℤ) + max (0 : ℤ) (((n - t : ℕ) : ℤ) + t - m) - t) =
        (n : ℤ) - t := by rw [hδ]; omega
    rw [hr, hs]; push_cast; rw [Nat.cast_sub htn]; ring
  · refine ⟨(m - t) / 2, by omega, ?_⟩
    rw [kAmmcAsymptoticFormula_def, ammcAsymptoticFormula_def]
    split_ifs
    dsimp only
    have hδ : max (0 : ℤ) ((((m - t) / 2 : ℕ) : ℤ) + t - m) = 0 := max_eq_left (by omega)
    have hr : min ((t : ℤ) + ((m - t) / 2 : ℕ)) (min (m : ℤ) n) =
        (t : ℤ) + ((m - t) / 2 : ℕ) := by omega
    have hs : min (((m - t) / 2 : ℕ) : ℤ)
        ((n : ℤ) + max (0 : ℤ) ((((m - t) / 2 : ℕ) : ℤ) + t - m) - t) = ((m - t) / 2 : ℕ) := by
      rw [hδ]; omega
    rw [hr, hs, show ((m : ℝ) - t) = ((m - t : ℕ) : ℝ) by rw [Nat.cast_sub htm],
      floor_mul_ceil_half_eq_nat]
    have h1 : (m : ℤ) + ((m - t) / 2 : ℕ) - ((m - t) / 2 : ℕ) - ((t : ℤ) + ((m - t) / 2 : ℕ)) =
        ((m - t - (m - t) / 2 : ℕ) : ℤ) := by omega
    have h1r :
        ((((m : ℤ) + ((m - t) / 2 : ℕ) - ((m - t) / 2 : ℕ) -
          ((t : ℤ) + ((m - t) / 2 : ℕ))) * ((m - t) / 2 : ℕ) : ℤ) : ℝ) =
        ((((m - t - (m - t) / 2 : ℕ) * ((m - t) / 2 : ℕ) : ℕ) : ℝ)) := by
      rw [h1]; push_cast; rfl
    push_cast at h1r ⊢; exact h1r

/-- Exact discrete quadratic maximization for the AMMC asymptotic capacity:
$\max_{0 \le k \le \min\{n, m\}} \mathrm{kAmmcAsymptoticFormula}(n, m, k, t) =
\mathrm{ammcAsymptoticFormula}(n, m, t)$ for $t \le \min\{n, m\}$. -/
theorem sup_kAmmcAsymptoticFormula_eq_ammcAsymptoticFormula {n m t : ℕ}
    (ht : t ≤ min n m) :
    ((Finset.range (min n m + 1)).attach.sup' (by simp) fun ⟨k, _⟩ ↦
      kAmmcAsymptoticFormula n m k t) = ammcAsymptoticFormula n m t := by
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro ⟨k, hk⟩ _
    exact kAmmcAsymptoticFormula_le_ammcAsymptoticFormula
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) ht
  · obtain ⟨k, hk_le, hk_eq⟩ := exists_kAmmcAsymptoticFormula_eq_ammcAsymptoticFormula ht
    rw [← hk_eq]
    exact Finset.le_sup' (f := fun x : {x // x ∈ Finset.range (min n m + 1)} ↦
      kAmmcAsymptoticFormula n m x.1 t) (Finset.mem_attach _ ⟨k, Finset.mem_range.mpr
        (Nat.lt_succ_of_le hk_le)⟩)

end CapacitySandwichAndMaximizer

end Papers.arxiv_2210_14100

end
