module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umberto Martínez-Peñas, "Doubly and triply
   extended MSRD codes", arXiv:2212.05528 (v1), https://arxiv.org/abs/2212.05528. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_05528.ExtendedMoore
public import Papers.arxiv_2212_05528.MultiplyExtended

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Doubly Extended MSRD Codes (Corollary 2) and Triply Extended MSRD Codes (Section 5)

This module formalizes Section 4 Corollary 2 and all of Section 5 of Umberto Martínez-Peñas,
*Doubly and triply extended MSRD codes* (`arXiv:2212.05528v1`), proved under standard Lean axioms:

1. **Corollary 2 (`\label{cor doubly extended msrd codes}`, `main.tex:325-333`)**:
   - `doublyExtEmb`, `doublyExtendedMooreMatrix_eq_multiplyExtendedMatrixEmb`,
     `doublyExtendedMooreCode_eq_multiplyExtendedCodeEmb`: realizes $M^e_k(\mathbf{a},
     \boldsymbol\beta)$ and $\mathcal{C}^e_k(\mathbf{a}, \boldsymbol\beta)$ as a $2$-fold
     extension on rows $\{0, k - 1\}$.
   - Subcode identifications `subcodeEmb_doublyExtEmb_{univ,singleton_zero,singleton_one,empty}`
     matching $\mathcal{C}_k$, $\mathcal{C}_{k-1}$, $\mathcal{D}_{k-1}$, and $\mathcal{D}_{k-2}$.
   - `linearIndependent_row_extendedMooreMatrix_of_isBlockExtendedMSRD`: automatic row linear
     independence from the doubly extended MSRD property.
   - `isBlockExtendedMSRD_doublyExtendedMooreCode_iff_mooreMSRDConditions`,
     `isBlockExtendedMSRD_doublyExtendedMooreCode_iff`, and the linearized Reed–Solomon
     specialization `isBlockExtendedMSRD_doublyExtendedMooreCode_lrs` ($\mu = 1$).
2. **Theorem 3 (`\label{th triply extended LRS}`, `main.tex:344-367`)**:
   - Unconditional rank and non-triviality: `linearIndependent_row_triplyExtendedMooreMatrix`,
     `finrank_triplyExtendedMooreCode`, `triplyExtendedMooreCode_ne_bot`,
     `triplyExtendedMooreMatrix_eq_multiplyExtendedMatrix`.
   - Characteristic-$2$ squaring injectivity `sq_injective_of_even_card`, norm formula
     `fieldNorm_pow_card_add_one`, and the $2$-row lower bound
     `le_blockSumRankWeight_twoRow_of_even_card_odd_finrank`.
   - `isBlockExtendedMSRD_triplyExtendedMooreCode`: for odd $m = [L : K]$ and even $q = |K|$,
     the triply extended code $\mathcal{C}_e$ is MSRD for the extended sum-rank metric.
3. **Proposition 2 (`\label{prop triply extended never msrd}`, `main.tex:371-408`) and Remark 2
   (`main.tex:410-412`)**:
   - `quadFixedSubspace` and `finrank_quadFixedSubspace_of_even`: the quadratic subfield
     $\mathbb{F}_{q^2} \le L$ when $m = [L : K]$ is even.
   - `not_isBlockExtendedMSRD_triplyExtendedMooreCode_of_even_finrank`,
     `not_isBlockExtendedMSRD_triplyExtendedMooreCode_of_odd_card_odd_finrank`,
     `not_isBlockExtendedMSRD_triplyExtendedMooreCode_general` (Remark 2), and
     `not_isBlockExtendedMSRD_triplyExtendedMooreCode_lrs` (Proposition 2).
-/

public section

noncomputable section

open scoped Matrix BigOperators

namespace Papers.arxiv_2212_05528

open scoped Papers.arxiv_2212_05528

/-! ### Part 1: Corollary 2 (`\label{cor doubly extended msrd codes}`, `main.tex:325-333`) -/

section DoublyExtendedMatrix

/-- Embedding of the $2$ extension columns into rows $\{0, k - 1\}$ of a $k$-row matrix ($k \ge 2$),
mapping $0 \mapsto 0$ and $1 \mapsto k - 1$ (`main.tex:312-318`). -/
def doublyExtEmb {k : ℕ} (hk : 2 ≤ k) : Fin 2 ↪ Fin k where
  toFun j := if j = 0 then ⟨0, by omega⟩ else ⟨k - 1, by omega⟩
  inj' j₁ j₂ h := by
    rcases j₁ with ⟨j₁, hj₁⟩
    rcases j₂ with ⟨j₂, hj₂⟩
    have hval := congrArg Fin.val h
    interval_cases j₁ <;> interval_cases j₂
    · rfl
    · simp only [Fin.mk_zero', ↓reduceIte] at hval
      have hne : (⟨1, hj₂⟩ : Fin 2) ≠ 0 := by simp
      simp only [hne, ↓reduceIte] at hval
      omega
    · simp only [Fin.mk_zero', ↓reduceIte] at hval
      have hne : (⟨1, hj₁⟩ : Fin 2) ≠ 0 := by simp
      simp only [hne, ↓reduceIte] at hval
      omega
    · rfl

/-- Evaluation of `doublyExtEmb` at `0`. -/
@[simp]
theorem doublyExtEmb_zero {k : ℕ} (hk : 2 ≤ k) :
    doublyExtEmb hk 0 = ⟨0, by omega⟩ := by
  rfl

/-- Evaluation of `doublyExtEmb` at `1`. -/
@[simp]
theorem doublyExtEmb_one {k : ℕ} (hk : 2 ≤ k) :
    doublyExtEmb hk 1 = ⟨k - 1, by omega⟩ := by
  rfl

variable (K L : Type*) [Field L] [Fintype K]

/-- `doublyExtendedMooreMatrix` coincides with `multiplyExtendedMatrixEmb` along `doublyExtEmb`. -/
theorem doublyExtendedMooreMatrix_eq_multiplyExtendedMatrixEmb {ℓ μ r k : ℕ} (hk : 2 ≤ k)
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    doublyExtendedMooreMatrix K L k a β =
      multiplyExtendedMatrixEmb (extendedMooreMatrix K L k a β).row (doublyExtEmb hk) := by
  ext s col
  cases col with
  | inl p => simp [Matrix.row_apply]
  | inr j =>
    fin_cases j
    · simp only [Fin.zero_eta, doublyExtendedMooreMatrix_inr_zero, multiplyExtendedMatrixEmb_inr,
        doublyExtEmb_zero, Fin.ext_iff]
    · simp only [Fin.mk_one, doublyExtendedMooreMatrix_inr_one, multiplyExtendedMatrixEmb_inr,
        doublyExtEmb_one, Fin.ext_iff]
      have hs : (s : ℕ) < k := s.isLt
      split_ifs with h₁ h₂ h₂
      · rfl
      · omega
      · omega
      · rfl

/-- `doublyExtendedMooreCode` coincides with `multiplyExtendedCodeEmb` along `doublyExtEmb`. -/
theorem doublyExtendedMooreCode_eq_multiplyExtendedCodeEmb {ℓ μ r k : ℕ} (hk : 2 ≤ k)
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    doublyExtendedMooreCode K L k a β =
      multiplyExtendedCodeEmb (extendedMooreMatrix K L k a β).row (doublyExtEmb hk) := by
  rw [doublyExtendedMooreCode_def, multiplyExtendedCodeEmb_def,
    doublyExtendedMooreMatrix_eq_multiplyExtendedMatrixEmb]

/-- For $I = \{0, 1\} = \mathrm{univ}$, the subcode is $\mathcal{C}_k(\mathbf{a},
\boldsymbol\beta)$. -/
theorem subcodeEmb_doublyExtEmb_univ {ℓ μ r k : ℕ} (hk : 2 ≤ k)
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    subcodeEmb (extendedMooreMatrix K L k a β).row (doublyExtEmb hk) Finset.univ =
      extendedMooreCode K L k a β := by
  rw [subcodeEmb_def, subcodeIndexSetEmb_univ, Finset.coe_univ, Set.image_univ,
    extendedMooreCode_def, Matrix.generatedBy_eq_span_rows]

/-- For $I = \{0\}$, the subcode is $\mathcal{C}_{k - 1}(\mathbf{a}, \boldsymbol\beta)$. -/
theorem subcodeEmb_doublyExtEmb_singleton_zero {ℓ μ r k : ℕ} (hk : 2 ≤ k)
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    subcodeEmb (extendedMooreMatrix K L k a β).row (doublyExtEmb hk) {0} =
      extendedMooreCode K L (k - 1) a β := by
  rw [subcodeEmb_def, extendedMooreCode_def, Matrix.generatedBy_eq_span_rows]
  congr 1; ext x
  simp only [Set.mem_image, Finset.mem_coe, mem_subcodeIndexSetEmb, Finset.mem_map,
    Finset.mem_singleton, Finset.mem_univ, true_and, Set.mem_range]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hslt : (s : ℕ) < k - 1 := by
      rcases hs with ⟨j, rfl, hje⟩ | hnot
      · simp only [doublyExtEmb_zero] at hje
        have : (s : ℕ) = 0 := congrArg Fin.val hje.symm
        omega
      · have hne1 : s ≠ ⟨k - 1, by omega⟩ := fun h ↦ hnot ⟨1, h.symm⟩
        have hne1' : (s : ℕ) ≠ k - 1 := fun h ↦ hne1 (Fin.ext h)
        omega
    refine ⟨⟨(s : ℕ), hslt⟩, ?_⟩
    ext ⟨⟨i, u⟩, v⟩; simp
  · rintro ⟨s, rfl⟩
    refine ⟨⟨(s : ℕ), by omega⟩, ?_, ?_⟩
    · by_cases hs0 : (s : ℕ) = 0
      · left; exact ⟨0, rfl, Fin.ext hs0.symm⟩
      · right; rintro ⟨j, hj⟩
        fin_cases j
        · exact hs0 (congrArg Fin.val hj.symm)
        · have : k - 1 = (s : ℕ) := congrArg Fin.val hj
          omega
    · ext ⟨⟨i, u⟩, v⟩; simp

/-- For $I = \{1\}$, the subcode is $\mathcal{D}_{k - 1}(\mathbf{a}, \boldsymbol\beta)$. -/
theorem subcodeEmb_doublyExtEmb_singleton_one {ℓ μ r k : ℕ} (hk : 2 ≤ k)
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    subcodeEmb (extendedMooreMatrix K L k a β).row (doublyExtEmb hk) {1} =
      shiftedMooreCode K L (k - 1) a β := by
  rw [subcodeEmb_def, shiftedMooreCode_def, Matrix.generatedBy_eq_span_rows]
  congr 1; ext x
  simp only [Set.mem_image, Finset.mem_coe, mem_subcodeIndexSetEmb, Finset.mem_map,
    Finset.mem_singleton, Finset.mem_univ, true_and, Set.mem_range]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hspos : 1 ≤ (s : ℕ) := by
      rcases hs with ⟨j, rfl, hje⟩ | hnot
      · simp only [doublyExtEmb_one] at hje
        have : (s : ℕ) = k - 1 := congrArg Fin.val hje.symm
        omega
      · have hne0 : s ≠ ⟨0, by omega⟩ := fun h ↦ hnot ⟨0, h.symm⟩
        have hne0' : (s : ℕ) ≠ 0 := fun h ↦ hne0 (Fin.ext h)
        omega
    refine ⟨⟨(s : ℕ) - 1, by omega⟩, ?_⟩
    ext ⟨⟨i, u⟩, v⟩
    simp only [Matrix.row_apply, shiftedMooreMatrix_apply, extendedMooreMatrix_apply]
    have hsub : (s : ℕ) - 1 + 1 = (s : ℕ) := by omega
    rw [hsub]
  · rintro ⟨s, rfl⟩
    refine ⟨⟨(s : ℕ) + 1, by omega⟩, ?_, ?_⟩
    · by_cases hslast : (s : ℕ) + 1 = k - 1
      · left; exact ⟨1, rfl, Fin.ext hslast.symm⟩
      · right; rintro ⟨j, hj⟩
        fin_cases j
        · have : 0 = (s : ℕ) + 1 := congrArg Fin.val hj
          omega
        · exact hslast (congrArg Fin.val hj).symm
    · ext ⟨⟨i, u⟩, v⟩; simp

/-- For $I = \emptyset$, the subcode is $\mathcal{D}_{k - 2}(\mathbf{a}, \boldsymbol\beta)$
(which equals $\bot$ when $k = 2$). -/
theorem subcodeEmb_doublyExtEmb_empty {ℓ μ r k : ℕ} (hk : 2 ≤ k)
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    subcodeEmb (extendedMooreMatrix K L k a β).row (doublyExtEmb hk) ∅ =
      shiftedMooreCode K L (k - 2) a β := by
  rw [subcodeEmb_def, shiftedMooreCode_def, Matrix.generatedBy_eq_span_rows]
  congr 1; ext x
  simp only [Set.mem_image, Finset.mem_coe, mem_subcodeIndexSetEmb, Finset.map_empty,
    Finset.notMem_empty, false_or, Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range]
  constructor
  · rintro ⟨s, hnot, rfl⟩
    have hne0 : (s : ℕ) ≠ 0 := fun h ↦ hnot ⟨0, Fin.ext h.symm⟩
    have hne1 : (s : ℕ) ≠ k - 1 := fun h ↦ hnot ⟨1, Fin.ext h.symm⟩
    refine ⟨⟨(s : ℕ) - 1, by omega⟩, ?_⟩
    ext ⟨⟨i, u⟩, v⟩
    simp only [Matrix.row_apply, shiftedMooreMatrix_apply, extendedMooreMatrix_apply]
    have hsub : (s : ℕ) - 1 + 1 = (s : ℕ) := by omega
    rw [hsub]
  · rintro ⟨s, rfl⟩
    refine ⟨⟨(s : ℕ) + 1, by omega⟩, ?_, ?_⟩
    · rintro ⟨j, hj⟩
      fin_cases j
      · have : 0 = (s : ℕ) + 1 := congrArg Fin.val hj
        omega
      · have : k - 1 = (s : ℕ) + 1 := congrArg Fin.val hj
        omega
    · ext ⟨⟨i, u⟩, v⟩; simp

/-- `shiftedMooreCode` with $0$ rows is $\bot$. -/
private lemma shiftedMooreCode_zero_eq_bot {ℓ μ r : ℕ} (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    shiftedMooreCode K L 0 a β = ⊥ := by
  rw [shiftedMooreCode_def, Matrix.generatedBy_eq_span_rows, Set.range_eq_empty,
    Submodule.span_empty]

end DoublyExtendedMatrix

section CorollaryTwo

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Fintype K]

/-- Automatic row linear independence: if $\mathcal{C}^e_k(\mathbf{a}, \boldsymbol\beta)$ is MSRD
for the doubly extended sum-rank metric ($2 \le k \le \ell \mu r$ and $a_i \neq 0$), then the rows
of $M_k(\mathbf{a}, \boldsymbol\beta)$ are $L$-linearly independent. -/
theorem linearIndependent_row_extendedMooreMatrix_of_isBlockExtendedMSRD [Finite L] [DecidableEq L]
    {ℓ μ r k : ℕ} (hk : 2 ≤ k) (hkle : k ≤ ℓ * μ * r)
    {a : Fin ℓ → L} (ha_ne : ∀ i, a i ≠ 0) {β : Fin μ × Fin r → L}
    (hmsrd : IsBlockExtendedMSRD K L ℓ μ r 2 (doublyExtendedMooreCode K L k a β)) :
    LinearIndependent L (extendedMooreMatrix K L k a β).row := by
  classical
  by_contra hdep
  have hex : ∃ c : Fin k → L, c ᵥ* extendedMooreMatrix K L k a β = 0 ∧ ∃ s : Fin k, c s ≠ 0 := by
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    rcases hdep with ⟨c, hc, s, hs⟩
    refine ⟨c, ?_, s, hs⟩
    ext p
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun hc p
  let P : ℕ → Prop := fun s₀ ↦
    ∃ c : Fin k → L, c ᵥ* extendedMooreMatrix K L k a β = 0 ∧ ∃ h : s₀ < k, c ⟨s₀, h⟩ ≠ 0
  have hPex : ∃ s₀, P s₀ := by
    rcases hex with ⟨c, hc, s, hs⟩
    exact ⟨s.1, c, hc, s.isLt, hs⟩
  let s₀ := Nat.find hPex
  obtain ⟨c, hc, hs₀_lt, hc_s₀⟩ := Nat.find_spec hPex
  have hs₀_min : ∀ t : Fin k, (t : ℕ) < s₀ → c t = 0 := by
    intro t ht
    by_contra hne
    exact Nat.find_min hPex ht ⟨c, hc, t.isLt, hne⟩
  have hs₀_zero : s₀ = 0 := by
    by_contra hs₀_ne
    have hs₀_pos : 1 ≤ s₀ := Nat.pos_of_ne_zero hs₀_ne
    have hc0 : c ⟨0, by omega⟩ = 0 := hs₀_min ⟨0, by omega⟩ hs₀_pos
    let φ := semilinearShiftEquiv K L (μ := μ) (r := r) a ha_ne
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic K L
    let c' : Fin k → L := fun t ↦ if h : (t : ℕ) + 1 < k then σ.symm (c ⟨(t : ℕ) + 1, h⟩) else 0
    have hrow_shift : ∀ (t : Fin k) (ht : (t : ℕ) + 1 < k),
        φ ((extendedMooreMatrix K L k a β).row t) =
          (extendedMooreMatrix K L k a β).row ⟨(t : ℕ) + 1, ht⟩ := by
      intro t ht
      ext ⟨⟨i, u⟩, v⟩
      simp only [φ, Matrix.row_apply, semilinearShiftEquiv_apply, extendedMooreMatrix_apply]
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_succ, mul_assoc, ← pow_succ,
        mul_comm (qGeomSum _ _), ← qGeomSum_succ]
    have hφc' : φ (c' ᵥ* extendedMooreMatrix K L k a β) = 0 := by
      have hvec_sum : c' ᵥ* extendedMooreMatrix K L k a β =
          ∑ t : Fin k, c' t • (extendedMooreMatrix K L k a β).row t := by
        ext p; simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hvec_sum, map_sum]
      have hterm : ∀ t : Fin k,
          φ (c' t • (extendedMooreMatrix K L k a β).row t) =
            if h : (t : ℕ) + 1 < k then
              c ⟨(t : ℕ) + 1, h⟩ • (extendedMooreMatrix K L k a β).row ⟨(t : ℕ) + 1, h⟩
            else 0 := by
        intro t
        rw [LinearEquiv.map_smulₛₗ]
        by_cases ht : (t : ℕ) + 1 < k
        · simp only [c', ht, ↓reduceDIte]
          have hσ : (FiniteField.frobeniusAlgHom K L).toRingHom
              (σ.symm (c ⟨(t : ℕ) + 1, ht⟩)) = c ⟨(t : ℕ) + 1, ht⟩ :=
            σ.apply_symm_apply _
          rw [hσ, hrow_shift t ht]
        · simp only [c', ht, ↓reduceDIte, map_zero, zero_smul]
      simp_rw [hterm]
      have hsum_eq :
          (∑ t : Fin k, if h : (t : ℕ) + 1 < k then
              c ⟨(t : ℕ) + 1, h⟩ • (extendedMooreMatrix K L k a β).row ⟨(t : ℕ) + 1, h⟩
            else 0) = ∑ s : Fin k, c s • (extendedMooreMatrix K L k a β).row s := by
        let emb : Fin (k - 1) → Fin k := fun t ↦ ⟨(t : ℕ) + 1, by omega⟩
        have hL : (∑ t : Fin k, if h : (t : ℕ) + 1 < k then
              c ⟨(t : ℕ) + 1, h⟩ • (extendedMooreMatrix K L k a β).row ⟨(t : ℕ) + 1, h⟩
            else 0) =
            ∑ t : Fin (k - 1), c (emb t) • (extendedMooreMatrix K L k a β).row (emb t) := by
          let inc : Fin (k - 1) → Fin k := Fin.castLE (by omega)
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image inc))]
          · rw [Finset.sum_image fun _ _ _ _ h ↦
              Fin.ext (by simpa [inc] using congrArg Fin.val h)]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have ht' : (t : ℕ) + 1 < k := by omega
            simp [inc, emb, ht']
          · intro t _ ht
            have hnot : ¬ (t : ℕ) + 1 < k := fun hlt ↦
              ht (Finset.mem_image.mpr ⟨⟨(t : ℕ), by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp [hnot]
        have hR : ∑ s : Fin k, c s • (extendedMooreMatrix K L k a β).row s =
            ∑ t : Fin (k - 1), c (emb t) • (extendedMooreMatrix K L k a β).row (emb t) := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
          · rw [Finset.sum_image fun _ _ _ _ h ↦
              Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)]
          · intro s _ hs
            have hs0 : s = ⟨0, by omega⟩ := by
              apply Fin.ext; dsimp only; by_contra hne
              exact hs (Finset.mem_image.mpr ⟨⟨(s : ℕ) - 1, by omega⟩, Finset.mem_univ _,
                Fin.ext (by dsimp [emb]; omega)⟩)
            rw [hs0, hc0, zero_smul]
        rw [hL, hR]
      rw [hsum_eq]
      ext p
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congrFun hc p
    have hc'_zero : c' ᵥ* extendedMooreMatrix K L k a β = 0 :=
      φ.injective (hφc'.trans (map_zero φ).symm)
    have hc'_ne : c' ⟨s₀ - 1, by omega⟩ ≠ 0 := by
      have hlt : (s₀ - 1) + 1 < k := by omega
      simp only [c', hlt, ↓reduceDIte]
      have heq : (⟨(s₀ - 1) + 1, hlt⟩ : Fin k) = ⟨s₀, hs₀_lt⟩ :=
        Fin.ext (Nat.sub_add_cancel hs₀_pos)
      rw [heq]
      exact (map_ne_zero_iff σ.symm σ.symm.injective).mpr hc_s₀
    exact Nat.find_min hPex (by omega : s₀ - 1 < s₀) ⟨c', hc'_zero, by omega, hc'_ne⟩
  have hc0_ne : c ⟨0, by omega⟩ ≠ 0 := by
    have hidx : (⟨0, by omega⟩ : Fin k) = ⟨s₀, hs₀_lt⟩ := Fin.ext hs₀_zero.symm
    rw [hidx]; exact hc_s₀
  let w := c ᵥ* doublyExtendedMooreMatrix K L k a β
  have hw_mem : w ∈ doublyExtendedMooreCode K L k a β := by
    rw [doublyExtendedMooreCode_def, Matrix.mem_generatedBy_iff]
    exact ⟨c, rfl⟩
  have hw_inl : (w ∘ Sum.inl) = 0 := by
    ext p
    have hp := congrFun hc p
    simpa [w, Matrix.vecMul, dotProduct, doublyExtendedMooreMatrix_inl] using hp
  have hw_inr0 : w (Sum.inr 0) = c ⟨0, by omega⟩ := by
    simp only [w, Matrix.vecMul, dotProduct, doublyExtendedMooreMatrix_inr_zero]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro s _ hs
      have hs0 : (s : ℕ) ≠ 0 := fun h ↦ hs (Fin.ext h)
      simp [hs0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hw_ne : w ≠ 0 := fun h0 ↦ hc0_ne (hw_inr0.symm.trans (congrFun h0 (Sum.inr 0)))
  have hwt_le : extWeight (blockSumRankWeight K L ℓ μ r) w ≤ 2 := by
    rw [extWeight_apply, hw_inl, (isWeightFn_blockSumRankWeight K L ℓ μ r).map_zero, zero_add]
    exact hammingNorm_le_card_fintype.trans (by simp)
  have hmin_le : minWeight (extWeight (blockSumRankWeight K L ℓ μ r))
      (doublyExtendedMooreCode K L k a β) ≤ 2 :=
    (minWeight_le hw_mem hw_ne).trans hwt_le
  have hdim_le : Module.finrank L (doublyExtendedMooreCode K L k a β) ≤ k := by
    rw [doublyExtendedMooreCode_def, Matrix.generatedBy_eq_span_rows]
    exact (finrank_span_le_card _).trans (by
      simpa using Finset.card_image_le (f := (doublyExtendedMooreMatrix K L k a β).row)
        (s := Finset.univ))
  rw [isBlockExtendedMSRD_iff, attainsSingletonBound_iff] at hmsrd
  have hcard : Fintype.card (((Fin ℓ × Fin μ) × Fin r) ⊕ Fin 2) = ℓ * μ * r + 2 := by
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [hcard] at hmsrd
  omega

/-- **Corollary 2** (`\label{cor doubly extended msrd codes}`, `main.tex:325-329`, conditions
form): $\mathcal{C}^e_k(\mathbf{a}, \boldsymbol\beta)$ is MSRD for the extended sum-rank metric
if and only if $\boldsymbol\beta$ satisfies Conditions 1 and 2 of Theorem 2. -/
theorem isBlockExtendedMSRD_doublyExtendedMooreCode_iff_mooreMSRDConditions [Finite L]
    [DecidableEq L] {ℓ μ r k : ℕ} (hℓ : 1 ≤ ℓ) (hμ : 1 ≤ μ) (hr : 1 ≤ r) (hk : 2 ≤ k)
    (hkle : k ≤ ℓ * μ * r) {a : Fin ℓ → L} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i)) {β : Fin μ × Fin r → L} :
    IsBlockExtendedMSRD K L ℓ μ r 2 (doublyExtendedMooreCode K L k a β) ↔
      MooreMSRDConditions K L k β := by
  have hwt := isWeightFn_blockSumRankWeight K L ℓ μ r
  have hs := satisfiesSingletonBound_blockSumRankWeight K L ℓ μ r
  constructor
  · intro hmsrd
    have hli := linearIndependent_row_extendedMooreMatrix_of_isBlockExtendedMSRD K L hk hkle ha_ne
      hmsrd
    rw [isBlockExtendedMSRD_iff, doublyExtendedMooreCode_eq_multiplyExtendedCodeEmb K L hk,
      attainsSingletonBound_multiplyExtendedCodeEmb_iff_ne_bot (by omega) hli (doublyExtEmb hk)
        hwt hs] at hmsrd
    have hmsrd_C : IsBlockMSRD K L ℓ μ r (extendedMooreCode K L k a β) := by
      have hne := subcodeEmb_univ_ne_bot (by omega) hli (doublyExtEmb hk)
      have hu := hmsrd Finset.univ hne
      rw [subcodeEmb_doublyExtEmb_univ K L hk] at hu
      exact (isBlockMSRD_iff K L ℓ μ r _).mpr hu
    have hdim_C : Module.finrank L (extendedMooreCode K L k a β) = k := by
      have hcard := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        (Matrix.isGeneratorMatrix_generatedBy (extendedMooreMatrix K L k a β)) hli
      rw [extendedMooreCode_def, ← hcard, Fintype.card_fin]
    exact mooreMSRDConditions_of_isBlockMSRD_extendedMooreCode K L hℓ hμ hr (by omega) hkle
      hdim_C hmsrd_C
  · intro hcond
    have hli := linearIndependent_row_extendedMooreMatrix_of_mooreMSRDConditions K L (by omega)
      hkle ha_ne ha_norm hcond
    rw [isBlockExtendedMSRD_iff, doublyExtendedMooreCode_eq_multiplyExtendedCodeEmb K L hk,
      attainsSingletonBound_multiplyExtendedCodeEmb_iff_ne_bot (by omega) hli (doublyExtEmb hk)
        hwt hs]
    intro I hIne
    rw [← isBlockMSRD_iff]
    by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
    · have hI : I = Finset.univ := by
        ext j; fin_cases j <;> simp [h0, h1]
      rw [hI, subcodeEmb_doublyExtEmb_univ K L hk]
      exact isBlockMSRD_extendedMooreCode_of_mooreMSRDConditions K L (by omega) hkle ha_ne
        ha_norm hcond
    · have hI : I = {0} := by
        ext j; fin_cases j <;> simp [h0, h1]
      rw [hI, subcodeEmb_doublyExtEmb_singleton_zero K L hk]
      exact isBlockMSRD_extendedMooreCode_of_mooreMSRDConditions K L (by omega)
        ((Nat.sub_le k 1).trans hkle) ha_ne ha_norm
        (mooreMSRDConditions_mono K L (Nat.sub_le k 1) hcond)
    · have hI : I = {1} := by
        ext j; fin_cases j <;> simp [h0, h1]
      rw [hI, subcodeEmb_doublyExtEmb_singleton_one K L hk]
      rw [← isBlockMSRD_extendedMooreCode_iff_shiftedMooreCode K L a ha_ne β]
      exact isBlockMSRD_extendedMooreCode_of_mooreMSRDConditions K L (by omega)
        ((Nat.sub_le k 1).trans hkle) ha_ne ha_norm
        (mooreMSRDConditions_mono K L (Nat.sub_le k 1) hcond)
    · have hI : I = ∅ := by
        ext j; fin_cases j <;> simp [h0, h1]
      rw [hI, subcodeEmb_doublyExtEmb_empty K L hk] at hIne ⊢
      by_cases hk2 : k = 2
      · subst hk2
        exact (hIne (shiftedMooreCode_zero_eq_bot K L a β)).elim
      · rw [← isBlockMSRD_extendedMooreCode_iff_shiftedMooreCode K L a ha_ne β]
        exact isBlockMSRD_extendedMooreCode_of_mooreMSRDConditions K L (by omega)
          ((Nat.sub_le k 2).trans hkle) ha_ne ha_norm
          (mooreMSRDConditions_mono K L (Nat.sub_le k 2) hcond)

/-- **Corollary 2** (`\label{cor doubly extended msrd codes}`, `main.tex:325-329`): for
$2 \le k \le \ell \mu r$, $\mathcal{C}_k(\mathbf{a}, \boldsymbol\beta)$ is a $k$-dimensional MSRD
code if and only if the doubly extended code $\mathcal{C}^e_k(\mathbf{a}, \boldsymbol\beta)$ is
MSRD for the extended sum-rank metric. -/
theorem isBlockExtendedMSRD_doublyExtendedMooreCode_iff [Finite L] [DecidableEq L]
    {ℓ μ r k : ℕ} (hℓ : 1 ≤ ℓ) (hμ : 1 ≤ μ) (hr : 1 ≤ r) (hk : 2 ≤ k) (hkle : k ≤ ℓ * μ * r)
    {a : Fin ℓ → L} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i)) {β : Fin μ × Fin r → L} :
    (Module.finrank L (extendedMooreCode K L k a β) = k ∧
      IsBlockMSRD K L ℓ μ r (extendedMooreCode K L k a β)) ↔
      IsBlockExtendedMSRD K L ℓ μ r 2 (doublyExtendedMooreCode K L k a β) :=
  (isBlockMSRD_extendedMooreCode_iff K L hℓ hμ hr (by omega) hkle ha_ne ha_norm).trans
    (isBlockExtendedMSRD_doublyExtendedMooreCode_iff_mooreMSRDConditions K L hℓ hμ hr hk hkle
      ha_ne ha_norm).symm

/-- Linearized Reed–Solomon specialization of Corollary 2 (`main.tex:333`, $\mu = 1$): if
$\beta_1, \ldots, \beta_r \in L$ are $K$-linearly independent, then the doubly extended linearized
Reed–Solomon code $\mathcal{C}^e_k(\mathbf{a}, \boldsymbol\beta)$ is MSRD for the extended
sum-rank metric. -/
theorem isBlockExtendedMSRD_doublyExtendedMooreCode_lrs [Finite L] [DecidableEq L]
    {ℓ r k : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (hk : 2 ≤ k) (hkle : k ≤ ℓ * r)
    {a : Fin ℓ → L} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i))
    {β : Fin 1 × Fin r → L} (hβ : LinearIndependent K fun v : Fin r ↦ β (0, v)) :
    IsBlockExtendedMSRD K L ℓ 1 r 2 (doublyExtendedMooreCode K L k a β) := by
  have hcond : MooreMSRDConditions K L k β :=
    { finrank_eq := fun u ↦ by
        rw [Fin.eq_zero u, blockSubspace_def, finrank_span_eq_card hβ, Fintype.card_fin]
      disjoint_sup := fun u Γ _ hcard ↦ by
        have hΓ : Γ = ∅ := Finset.card_eq_zero.mp (by omega)
        simp [hΓ] }
  exact (isBlockExtendedMSRD_doublyExtendedMooreCode_iff_mooreMSRDConditions K L hℓ le_rfl hr hk
    (by simpa using hkle) ha_ne ha_norm).mpr hcond

end CorollaryTwo

/-! ### Part 2: Theorem 3 (`\label{th triply extended LRS}`, `main.tex:344-367`) -/

section TriplyExtendedBasic

variable (K L : Type*) [Field L] [Fintype K]

/-- `triplyExtendedMooreMatrix` equals `multiplyExtendedMatrix` on the $3$ rows of
$M_3(\mathbf{a}, \boldsymbol\beta)$. -/
theorem triplyExtendedMooreMatrix_eq_multiplyExtendedMatrix {ℓ μ r : ℕ}
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    triplyExtendedMooreMatrix K L a β =
      multiplyExtendedMatrix (extendedMooreMatrix K L 3 a β).row 3 le_rfl := by
  ext s col
  cases col with
  | inl p => simp [Matrix.row_apply]
  | inr j => simp [Fin.ext_iff]

/-- `triplyExtendedMooreCode` equals `multiplyExtendedCode` on the $3$ rows of
$M_3(\mathbf{a}, \boldsymbol\beta)$. -/
theorem triplyExtendedMooreCode_eq_multiplyExtendedCode {ℓ μ r : ℕ}
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    triplyExtendedMooreCode K L a β =
      multiplyExtendedCode (extendedMooreMatrix K L 3 a β).row 3 le_rfl := by
  rw [triplyExtendedMooreCode_def, multiplyExtendedCode_def, multiplyExtendedCodeEmb_def,
    triplyExtendedMooreMatrix_eq_multiplyExtendedMatrix, multiplyExtendedMatrix_def]

/-- Unconditional row linear independence of `triplyExtendedMooreMatrix` (from the $I_3$ block). -/
theorem linearIndependent_row_triplyExtendedMooreMatrix {ℓ μ r : ℕ}
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    LinearIndependent L (triplyExtendedMooreMatrix K L a β).row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  have h := congrFun hc (Sum.inr s)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
    triplyExtendedMooreMatrix_inr, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at h
  exact h

/-- `triplyExtendedMooreCode` unconditionally has $L$-dimension $3$. -/
theorem finrank_triplyExtendedMooreCode {ℓ μ r : ℕ}
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    Module.finrank L (triplyExtendedMooreCode K L a β) = 3 := by
  have hcard := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy (triplyExtendedMooreMatrix K L a β))
    (linearIndependent_row_triplyExtendedMooreMatrix K L a β)
  rw [triplyExtendedMooreCode_def, ← hcard, Fintype.card_fin]

/-- `triplyExtendedMooreCode` is unconditionally nonzero. -/
theorem triplyExtendedMooreCode_ne_bot {ℓ μ r : ℕ}
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    triplyExtendedMooreCode K L a β ≠ ⊥ := by
  intro h
  have hdim := finrank_triplyExtendedMooreCode K L a β
  rw [h, finrank_bot] at hdim
  omega

end TriplyExtendedBasic

section TheoremThree

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Fintype K]

/-- Multiplicativity of `fieldNorm` on natural powers. -/
private lemma fieldNorm_pow (a : L) (n : ℕ) :
    fieldNorm K L (a ^ n) = (fieldNorm K L a) ^ n := by
  rw [fieldNorm_eq_pow_qGeomSum, fieldNorm_eq_pow_qGeomSum, ← pow_mul, ← pow_mul, mul_comm]

/-- A finite field of even cardinality has characteristic $2$. -/
private lemma charP_two_of_even_card (hq : Even (Fintype.card K)) : CharP K 2 := by
  obtain ⟨p, hp⟩ := CharP.exists K
  have hne0 : p ≠ 0 := by
    intro h0
    subst h0
    have : CharZero K := CharP.charP_to_charZero K
    have : Finite ℕ := Finite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
    exact not_finite ℕ
  obtain ⟨n, hprime, hcard⟩ := FiniteField.card K p
  have h2dvd : 2 ∣ p ^ (n : ℕ) := by
    rw [← hcard]
    exact even_iff_two_dvd.mp hq
  have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp
    (Nat.prime_two.dvd_of_dvd_pow h2dvd)).symm
  rwa [hp2] at hp

/-- In an algebra over a finite field $K$ of even cardinality, squaring on $L$ is injective
(`main.tex:363`). -/
theorem sq_injective_of_even_card (hq : Even (Fintype.card K)) :
    Function.Injective (fun x : L ↦ x ^ 2) := by
  have hcharK : CharP K 2 := charP_two_of_even_card K hq
  have hcharL : CharP L 2 := charP_of_injective_algebraMap (algebraMap K L).injective 2
  have h2 : (2 : L) = 0 := by simpa using (CharP.cast_eq_zero_iff L 2 2).mpr dvd_rfl
  intro x y hxy
  dsimp only at hxy
  have hsub : (x - y) ^ 2 = 0 := by
    calc
      (x - y) ^ 2 = x ^ 2 - 2 * x * y + y ^ 2 := by ring
      _ = x ^ 2 + y ^ 2 := by rw [h2, zero_mul, zero_mul, sub_zero]
      _ = y ^ 2 + y ^ 2 := by rw [hxy]
      _ = 2 * y ^ 2 := by ring
      _ = 0 := by rw [h2, zero_mul]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)

/-- Relative norm of a $(q + 1)$-st power: $N_{L/K}(a^{q + 1}) = N_{L/K}(a)^2$
(`main.tex:364, 394`). -/
theorem fieldNorm_pow_card_add_one [Finite L] (a : L) :
    fieldNorm K L (a ^ (Fintype.card K + 1)) = (fieldNorm K L a) ^ 2 := by
  have hfix : (fieldNorm K L a) ^ Fintype.card K = fieldNorm K L a :=
    (pow_card_eq_self_iff_mem_range_algebraMap K L _).mpr (fieldNorm_mem_range_algebraMap K L a)
  rw [fieldNorm_pow, pow_succ, hfix, sq]

/-- When $|K|$ is even and $i \mapsto N_{L/K}(a_i)$ is injective, $i \mapsto N_{L/K}(a_i^{q + 1})$
is also injective (`main.tex:363-364`). -/
theorem fieldNorm_pow_card_add_one_injective [Finite L] {ℓ : ℕ}
    (hq : Even (Fintype.card K)) {a : Fin ℓ → L}
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i)) :
    Function.Injective fun i ↦ fieldNorm K L (a i ^ (Fintype.card K + 1)) := by
  intro i j hij
  simp only [fieldNorm_pow_card_add_one] at hij
  exact ha_norm (sq_injective_of_even_card K L hq hij)

/-- Evaluation formula for a $2$-row combination $c_0 \cdot \mathrm{row}_0 + c_2 \cdot
\mathrm{row}_2$ of $M_3(\mathbf{a}, \boldsymbol\beta)$. -/
private lemma evalTwistedQPoly_twoRow (a c₀ c₂ x : L) :
    evalTwistedQPoly K L a (polyOfVec K L ![c₀, 0, c₂]) x =
      c₀ * x + c₂ * a ^ (Fintype.card K + 1) * x ^ (Fintype.card K ^ 2) := by
  simp only [polyOfVec_def, Fin.sum_univ_three, Fin.val_zero, Fin.val_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_add,
    LinearMap.add_apply, evalTwistedQPoly_monomial, qGeomSum_zero, qGeomSum_two, pow_zero, pow_one,
    mul_one, zero_mul, add_zero]

/-- Kernel-drop conservation identity: for any $f : \mathrm{Fin}\,k \to L$ and constant-dimension
block subspaces $\dim_K \mathcal{H}_u = r$, the block sum-rank weight plus the total kernel drop
equals $\ell \mu r$. -/
private lemma blockSumRankWeight_add_sum_ker_eq [Finite L] {ℓ μ r k : ℕ}
    (a : Fin ℓ → L) {β : Fin μ × Fin r → L}
    (hdim : ∀ u : Fin μ, Module.finrank K (blockSubspace K L β u) = r)
    (f : Fin k → L) :
    blockSumRankWeight K L ℓ μ r (f ᵥ* extendedMooreMatrix K L k a β) +
      ∑ p : Fin ℓ × Fin μ,
        Module.finrank K
          ((LinearMap.ker (evalTwistedQPoly K L (a p.1) (polyOfVec K L f)) ⊓
            blockSubspace K L β p.2 : Submodule K L)) =
      ℓ * μ * r := by
  rw [blockSumRankWeight_vecMul_extendedMooreMatrix, ← Fintype.sum_prod_type',
    ← Finset.sum_add_distrib]
  have hpt : ∀ p : Fin ℓ × Fin μ,
      (Module.finrank K (blockSubspace K L β p.2) -
        Module.finrank K
          ((LinearMap.ker (evalTwistedQPoly K L (a p.1) (polyOfVec K L f)) ⊓
            blockSubspace K L β p.2 : Submodule K L))) +
      Module.finrank K
        ((LinearMap.ker (evalTwistedQPoly K L (a p.1) (polyOfVec K L f)) ⊓
          blockSubspace K L β p.2 : Submodule K L)) = r := fun p ↦ by
    rw [Nat.sub_add_cancel (Submodule.finrank_mono inf_le_right), hdim p.2]
  simp [hpt, mul_assoc]

/-- Key $2$-row weight lower bound for rows $\{0, 2\}$ of $M_3(\mathbf{a}, \boldsymbol\beta)$
(`main.tex:356-366`): when $[L : K]$ is odd and $|K|$ is even, any combination
$c_0 \cdot \mathrm{row}_0 + c_2 \cdot \mathrm{row}_2$ with $c_2 \neq 0$ has block sum-rank weight
at least $\ell \mu r - 1$. -/
theorem le_blockSumRankWeight_twoRow_of_even_card_odd_finrank [Finite L] {ℓ μ r : ℕ}
    (hm : Odd (Module.finrank K L)) (hq : Even (Fintype.card K))
    {a : Fin ℓ → L} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i))
    {β : Fin μ × Fin r → L} (hcond : MooreMSRDConditions K L 2 β)
    {c₀ c₂ : L} (hc₂ : c₂ ≠ 0) :
    ℓ * μ * r - 1 ≤
      blockSumRankWeight K L ℓ μ r
        (![c₀, 0, c₂] ᵥ* extendedMooreMatrix K L 3 a β) := by
  classical
  let q := Fintype.card K
  have hq1 : 1 ≤ q := Fintype.card_pos
  have hq2_pos : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq1
  let f : Fin 3 → L := ![c₀, 0, c₂]
  let T : Fin ℓ → (L →ₗ[K] L) := fun i ↦ evalTwistedQPoly K L (a i) (polyOfVec K L f)
  have hT_eq : ∀ i x, T i x = c₀ * x + c₂ * a i ^ (q + 1) * x ^ (q ^ 2) := fun i x ↦
    evalTwistedQPoly_twoRow K L (a i) c₀ c₂ x
  have hker_sum_le : ∑ i : Fin ℓ, Module.finrank K (LinearMap.ker (T i)) ≤ 1 := by
    by_cases hall : ∀ i : Fin ℓ, LinearMap.ker (T i) = ⊥
    · rw [Finset.sum_eq_zero fun i _ ↦ by rw [hall i, finrank_bot]]
      exact Nat.zero_le 1
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    obtain ⟨x, hx_mem, hx_ne⟩ := (Submodule.ne_bot_iff _).mp hi₀
    rw [LinearMap.mem_ker, hT_eq] at hx_mem
    have hrel : ∀ (i : Fin ℓ) (y : L), y ∈ LinearMap.ker (T i) → y ≠ 0 →
        a i ^ (q + 1) * y ^ (q ^ 2 - 1) = a i₀ ^ (q + 1) * x ^ (q ^ 2 - 1) := by
      intro i y hy_mem hy_ne
      rw [LinearMap.mem_ker, hT_eq] at hy_mem
      have hpow : ∀ z : L, z ^ (q ^ 2) = z ^ (q ^ 2 - 1) * z := fun z ↦ by
        rw [← pow_succ, Nat.sub_add_cancel hq2_pos]
      have hx' : c₂ * (a i₀ ^ (q + 1) * x ^ (q ^ 2 - 1)) * x = (-c₀) * x := by
        rw [hpow x] at hx_mem
        linear_combination hx_mem
      have hy' : c₂ * (a i ^ (q + 1) * y ^ (q ^ 2 - 1)) * y = (-c₀) * y := by
        rw [hpow y] at hy_mem
        linear_combination hy_mem
      have hx'' := mul_right_cancel₀ hx_ne hx'
      have hy'' := mul_right_cancel₀ hy_ne hy'
      exact mul_left_cancel₀ hc₂ (hy''.trans hx''.symm)
    have hnorm_pow : ∀ z : L, z ≠ 0 → fieldNorm K L (z ^ (q ^ 2 - 1)) = 1 := by
      intro z hz
      have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by zify [hq1, hq2_pos]; ring
      rw [hfac, pow_mul, fieldNorm_pow, fieldNorm_pow_card_sub_one K L hz, one_pow]
    have hinj := fieldNorm_pow_card_add_one_injective K L hq ha_norm
    rw [Finset.sum_eq_single i₀]
    · have hle : LinearMap.ker (T i₀) ≤ Submodule.span K ({x} : Set L) := by
        intro y hy
        by_cases hy0 : y = 0
        · subst hy0; exact Submodule.zero_mem _
        · have heq := hrel i₀ y hy hy0
          have hpow_eq : y ^ (q ^ 2 - 1) = x ^ (q ^ 2 - 1) :=
            mul_left_cancel₀ (pow_ne_zero (q + 1) (ha_ne i₀)) heq
          have hfix : (y * x⁻¹) ^ (q ^ 2) = y * x⁻¹ := by
            rw [show q ^ 2 = (q ^ 2 - 1) + 1 from (Nat.sub_add_cancel hq2_pos).symm,
              pow_succ, mul_pow, inv_pow, hpow_eq, mul_inv_cancel₀ (pow_ne_zero _ hx_ne), one_mul]
          rcases (pow_card_sq_eq_self_iff_mem_range_algebraMap_of_odd K L hm (y * x⁻¹)).mp hfix
            with ⟨c, hc⟩
          rw [Submodule.mem_span_singleton]
          exact ⟨c, by rw [Algebra.smul_def, hc, inv_mul_cancel_right₀ hx_ne]⟩
      exact (Submodule.finrank_mono hle).trans (finrank_span_singleton hx_ne).le
    · intro i _ hne
      have hbot : LinearMap.ker (T i) = ⊥ := by
        rw [eq_bot_iff]; intro y hy
        by_contra hy0
        rw [Submodule.mem_bot] at hy0
        have heq := congrArg (fieldNorm K L) (hrel i y hy hy0)
        rw [fieldNorm_mul, fieldNorm_mul, hnorm_pow y hy0, hnorm_pow x hx_ne, mul_one, mul_one]
          at heq
        exact hne (hinj heq)
      rw [hbot, finrank_bot]
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  have hinner : ∀ i : Fin ℓ,
      ∑ u : Fin μ,
        Module.finrank K ((LinearMap.ker (T i) ⊓ blockSubspace K L β u : Submodule K L)) ≤
      Module.finrank K (LinearMap.ker (T i)) := by
    intro i
    have hdim_le : Module.finrank K (LinearMap.ker (T i)) ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hker_sum_le
    by_cases hall_u : ∀ u : Fin μ, LinearMap.ker (T i) ⊓ blockSubspace K L β u = ⊥
    · rw [Finset.sum_eq_zero fun u _ ↦ by rw [hall_u u, finrank_bot]]
      exact Nat.zero_le _
    push Not at hall_u
    obtain ⟨u₀, hu₀⟩ := hall_u
    obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := (Submodule.ne_bot_iff _).mp hu₀
    have hspan_eq : LinearMap.ker (T i) = Submodule.span K ({x₀} : Set L) := by
      have hle : Submodule.span K ({x₀} : Set L) ≤ LinearMap.ker (T i) :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx₀_mem.1)
      have hfin : Module.finrank K (Submodule.span K ({x₀} : Set L)) =
          Module.finrank K (LinearMap.ker (T i)) := by
        have h1 := finrank_span_singleton (K := K) hx₀_ne
        have h2 := Submodule.finrank_mono hle
        omega
      exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm
    rw [Finset.sum_eq_single u₀]
    · exact Submodule.finrank_mono inf_le_left
    · intro u _ hu_ne
      have hμ2 : 2 ≤ μ := by
        have hcard : 2 ≤ Fintype.card (Fin μ) := by
          have : ({u, u₀} : Finset (Fin μ)).card ≤ Fintype.card (Fin μ) := Finset.card_le_univ _
          rw [Finset.card_pair hu_ne] at this; exact this
        simpa using hcard
      have hdisj := hcond.disjoint_sup u {u₀} (by simp [hu_ne]) (by simp; omega)
      simp only [Finset.sup_singleton] at hdisj
      have hbot : LinearMap.ker (T i) ⊓ blockSubspace K L β u = ⊥ := by
        rw [eq_bot_iff]; intro y hy
        have hy_span : y ∈ Submodule.span K ({x₀} : Set L) := hspan_eq ▸ hy.1
        rcases Submodule.mem_span_singleton.mp hy_span with ⟨c, rfl⟩
        have hc_mem : c • x₀ ∈ blockSubspace K L β u ⊓ blockSubspace K L β u₀ :=
          ⟨hy.2, Submodule.smul_mem _ c hx₀_mem.2⟩
        rw [hdisj] at hc_mem
        exact hc_mem
      rw [hbot, finrank_bot]
    · intro h; exact (h (Finset.mem_univ u₀)).elim
  have hdrop :
      ∑ p : Fin ℓ × Fin μ,
        Module.finrank K
          ((LinearMap.ker (T p.1) ⊓ blockSubspace K L β p.2 : Submodule K L)) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_le_sum fun i _ ↦ hinner i).trans hker_sum_le
  have hcons := blockSumRankWeight_add_sum_ker_eq K L a hcond.finrank_eq f
  change ℓ * μ * r - 1 ≤ blockSumRankWeight K L ℓ μ r (f ᵥ* extendedMooreMatrix K L 3 a β)
  dsimp only [T] at hdrop
  omega

/-- **Theorem 3** (`\label{th triply extended LRS}`, `main.tex:344-367`): for odd $m = [L : K]$,
even $q = |K|$, positive integers $\mu, r$, and $(\mathbf{a}, \boldsymbol\beta)$ satisfying
distinct relative norms and Conditions 1–2 of Theorem 2 ($k = 3$), the triply extended code
$\mathcal{C}_e$ is MSRD for the extended sum-rank metric. -/
theorem isBlockExtendedMSRD_triplyExtendedMooreCode [Finite L] [DecidableEq L] {μ r : ℕ}
    (hm : Odd (Module.finrank K L)) (hq : Even (Fintype.card K))
    (hμ : 1 ≤ μ) (hr : 1 ≤ r)
    {a : Fin (Fintype.card K - 1) → L} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i))
    {β : Fin μ × Fin r → L} (hcond : MooreMSRDConditions K L 3 β) :
    IsBlockExtendedMSRD K L (Fintype.card K - 1) μ r 3 (triplyExtendedMooreCode K L a β) := by
  have hℓ : 1 ≤ Fintype.card K - 1 := by
    have : 2 ≤ Fintype.card K := Fintype.one_lt_card
    omega
  have hn1 : 1 ≤ (Fintype.card K - 1) * μ * r := Nat.mul_pos (Nat.mul_pos hℓ hμ) hr
  have hne : triplyExtendedMooreCode K L a β ≠ ⊥ := triplyExtendedMooreCode_ne_bot K L a β
  have hdim : Module.finrank L (triplyExtendedMooreCode K L a β) = 3 :=
    finrank_triplyExtendedMooreCode K L a β
  have hs_ext :
      SatisfiesSingletonBound
        (extWeight (t := 3) (blockSumRankWeight K L (Fintype.card K - 1) μ r)) :=
    satisfiesSingletonBound_extWeight (t := 3)
      (isWeightFn_blockSumRankWeight K L (Fintype.card K - 1) μ r)
      (satisfiesSingletonBound_blockSumRankWeight K L (Fintype.card K - 1) μ r)
  have hcard : Fintype.card (((Fin (Fintype.card K - 1) × Fin μ) × Fin r) ⊕ Fin 3) =
      (Fintype.card K - 1) * μ * r + 3 := by
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hmin_le :
      minWeight (extWeight (t := 3) (blockSumRankWeight K L (Fintype.card K - 1) μ r))
          (triplyExtendedMooreCode K L a β) ≤ (Fintype.card K - 1) * μ * r + 1 := by
    have hsb := hs_ext.minWeight_le hne
    rw [hdim, hcard] at hsb
    omega
  have hmin_ge :
      (Fintype.card K - 1) * μ * r + 1 ≤
        minWeight (extWeight (t := 3) (blockSumRankWeight K L (Fintype.card K - 1) μ r))
          (triplyExtendedMooreCode K L a β) := by
    rw [le_minWeight_iff hne]
    intro w hw hw0
    rw [triplyExtendedMooreCode_def, Matrix.mem_generatedBy_iff] at hw
    rcases hw with ⟨c, rfl⟩
    have hw_inl : ((c ᵥ* triplyExtendedMooreMatrix K L a β) ∘ Sum.inl) =
        c ᵥ* extendedMooreMatrix K L 3 a β := by
      ext p; simp [Matrix.vecMul, dotProduct]
    have hw_inr : ((c ᵥ* triplyExtendedMooreMatrix K L a β) ∘ Sum.inr) = c := by
      ext j; simp [Matrix.vecMul, dotProduct, triplyExtendedMooreMatrix_inr]
    rw [extWeight_apply, hw_inl, hw_inr]
    have hcard_base : Fintype.card ((Fin (Fintype.card K - 1) × Fin μ) × Fin r) =
        (Fintype.card K - 1) * μ * r := by
      simp [Fintype.card_prod, Fintype.card_fin]
    have hwt_row0 : blockSumRankWeight K L (Fintype.card K - 1) μ r
        ((extendedMooreMatrix K L 3 a β).row 0) = (Fintype.card K - 1) * μ * r := by
      have h1 := isBlockMSRD_extendedMooreCode_of_mooreMSRDConditions K L (k := 1) le_rfl hn1 ha_ne
        ha_norm (mooreMSRDConditions_mono K L (by omega) hcond)
      have hdim1 := finrank_extendedMooreCode_of_mooreMSRDConditions K L (k := 1) le_rfl hn1 ha_ne
        ha_norm (mooreMSRDConditions_mono K L (by omega) hcond)
      have hrow_eq : (extendedMooreMatrix K L 3 a β).row 0 =
          (extendedMooreMatrix K L 1 a β).row 0 := by ext ⟨⟨i, u⟩, v⟩; simp
      have hmem1 : (extendedMooreMatrix K L 3 a β).row 0 ∈ extendedMooreCode K L 1 a β := by
        rw [hrow_eq, extendedMooreCode_def]; exact Matrix.row_mem_generatedBy _ _
      have hne1 : (extendedMooreMatrix K L 3 a β).row 0 ≠ 0 := by
        intro h0
        have hli1 := linearIndependent_row_extendedMooreMatrix_of_mooreMSRDConditions K L (k := 1)
          le_rfl hn1 ha_ne ha_norm (mooreMSRDConditions_mono K L (by omega) hcond)
        exact hli1.ne_zero 0 (hrow_eq.symm.trans h0)
      rw [isBlockMSRD_iff, attainsSingletonBound_iff, hdim1, hcard_base] at h1
      have hmin := minWeight_le (wt := blockSumRankWeight K L (Fintype.card K - 1) μ r) hmem1 hne1
      have hge_wt : blockSumRankWeight K L (Fintype.card K - 1) μ r
          ((extendedMooreMatrix K L 3 a β).row 0) ≤ (Fintype.card K - 1) * μ * r :=
        (blockSumRankWeight_le_hammingNorm K L (Fintype.card K - 1) μ r _).trans
          (hammingNorm_le_card_fintype.trans hcard_base.le)
      omega
    let φ := semilinearShiftEquiv K L (μ := μ) (r := r) a ha_ne
    have hrow1 : (extendedMooreMatrix K L 3 a β).row 1 =
        φ ((extendedMooreMatrix K L 3 a β).row 0) := by
      ext ⟨⟨i, u⟩, v⟩
      simp only [φ, Matrix.row_apply, semilinearShiftEquiv_apply, extendedMooreMatrix_apply]
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_succ, mul_assoc, ← pow_succ,
        mul_comm (qGeomSum _ _), ← qGeomSum_succ]
      rfl
    have hrow2 : (extendedMooreMatrix K L 3 a β).row 2 =
        φ ((extendedMooreMatrix K L 3 a β).row 1) := by
      ext ⟨⟨i, u⟩, v⟩
      simp only [φ, Matrix.row_apply, semilinearShiftEquiv_apply, extendedMooreMatrix_apply]
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_succ, mul_assoc, ← pow_succ,
        mul_comm (qGeomSum _ _), ← qGeomSum_succ]
      rfl
    have hvec3 : c ᵥ* extendedMooreMatrix K L 3 a β =
        c 0 • (extendedMooreMatrix K L 3 a β).row 0 +
          c 1 • (extendedMooreMatrix K L 3 a β).row 1 +
          c 2 • (extendedMooreMatrix K L 3 a β).row 2 := by
      ext p; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, add_assoc]
    have hham_eq : hammingNorm c =
        (if c 0 ≠ 0 then 1 else 0) + (if c 1 ≠ 0 then 1 else 0) + (if c 2 ≠ 0 then 1 else 0) := by
      simp [hammingNorm, Finset.card_filter, Fin.sum_univ_three]
    by_cases hc0 : c 0 = 0 <;> by_cases hc1 : c 1 = 0 <;> by_cases hc2 : c 2 = 0
    · exfalso; apply hw0; ext col
      have hc_zero : c = 0 := by ext s; fin_cases s <;> simp [hc0, hc1, hc2]
      simp [hc_zero]
    · rw [hvec3, hc0, hc1, zero_smul, zero_smul, zero_add, zero_add,
        (isWeightFn_blockSumRankWeight K L (Fintype.card K - 1) μ r).smul_of_ne_zero _ _ hc2,
        hrow2, blockSumRankWeight_semilinearShiftEquiv,
        hrow1, blockSumRankWeight_semilinearShiftEquiv, hwt_row0, hham_eq]
      simp [hc0, hc1, hc2]
    · rw [hvec3, hc0, hc2, zero_smul, zero_smul, zero_add, add_zero,
        (isWeightFn_blockSumRankWeight K L (Fintype.card K - 1) μ r).smul_of_ne_zero _ _ hc1,
        hrow1, blockSumRankWeight_semilinearShiftEquiv, hwt_row0, hham_eq]
      simp [hc0, hc1, hc2]
    · rw [hham_eq]; simp only [hc0, hc1, hc2, ne_eq, not_true_eq_false, ↓reduceIte,
        not_false_eq_true, zero_add]
      by_cases hn2 : 2 ≤ (Fintype.card K - 1) * μ * r
      · have hmsrd2 := (isBlockMSRD_extendedMooreCode_iff_shiftedMooreCode K L a ha_ne β).mp
          (isBlockMSRD_extendedMooreCode_of_mooreMSRDConditions K L (k := 2) (by omega) hn2 ha_ne
            ha_norm (mooreMSRDConditions_mono K L (by omega) hcond))
        have hdim2 : Module.finrank L (shiftedMooreCode K L 2 a β) = 2 := by
          rw [finrank_shiftedMooreCode_eq K L a ha_ne β]
          exact finrank_extendedMooreCode_of_mooreMSRDConditions K L (by omega) hn2 ha_ne ha_norm
            (mooreMSRDConditions_mono K L (by omega) hcond)
        have hcode_eq : c ᵥ* extendedMooreMatrix K L 3 a β =
            ![c 1, c 2] ᵥ* shiftedMooreMatrix K L 2 a β := by
          ext ⟨⟨i, u⟩, v⟩
          simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, hc0]
        have hmem2 : c ᵥ* extendedMooreMatrix K L 3 a β ∈ shiftedMooreCode K L 2 a β := by
          rw [hcode_eq, shiftedMooreCode_def, Matrix.mem_generatedBy_iff]
          exact ⟨![c 1, c 2], rfl⟩
        have hne2 : c ᵥ* extendedMooreMatrix K L 3 a β ≠ 0 := by
          intro h0
          rw [hcode_eq] at h0
          have hli2 := linearIndependent_row_extendedMooreMatrix_of_mooreMSRDConditions K L (k := 2)
            (by omega) hn2 ha_ne ha_norm (mooreMSRDConditions_mono K L (by omega) hcond)
          let σ := FiniteField.frobeniusAlgEquivOfAlgebraic K L
          have hφ_eq : φ (![σ.symm (c 1), σ.symm (c 2)] ᵥ* extendedMooreMatrix K L 2 a β) =
              ![c 1, c 2] ᵥ* shiftedMooreMatrix K L 2 a β := by
            have hsum : ![σ.symm (c 1), σ.symm (c 2)] ᵥ* extendedMooreMatrix K L 2 a β =
                σ.symm (c 1) • (extendedMooreMatrix K L 2 a β).row 0 +
                  σ.symm (c 2) • (extendedMooreMatrix K L 2 a β).row 1 := by
              ext p; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
            rw [hsum, map_add, LinearEquiv.map_smulₛₗ, LinearEquiv.map_smulₛₗ]
            have hσ1 : (FiniteField.frobeniusAlgHom K L).toRingHom (σ.symm (c 1)) = c 1 :=
              σ.apply_symm_apply _
            have hσ2 : (FiniteField.frobeniusAlgHom K L).toRingHom (σ.symm (c 2)) = c 2 :=
              σ.apply_symm_apply _
            rw [hσ1, hσ2,
              ← shiftedMooreMatrix_row_eq_semilinearShiftEquiv K L a ha_ne β 0,
              ← shiftedMooreMatrix_row_eq_semilinearShiftEquiv K L a ha_ne β 1]
            ext p; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
          have hzero2 : ![σ.symm (c 1), σ.symm (c 2)] ᵥ* extendedMooreMatrix K L 2 a β = 0 :=
            φ.injective (hφ_eq.trans (h0.trans (map_zero φ).symm))
          have hsum0 : ∑ s : Fin 2,
              (![σ.symm (c 1), σ.symm (c 2)] s) • (extendedMooreMatrix K L 2 a β).row s = 0 := by
            ext p; simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              using congrFun hzero2 p
          have h0_val := Fintype.linearIndependent_iff.mp hli2 _ hsum0 0
          simp only [Matrix.cons_val_zero] at h0_val
          exact hc1 (σ.symm.injective (h0_val.trans (map_zero σ.symm).symm))
        rw [isBlockMSRD_iff, attainsSingletonBound_iff, hdim2, hcard_base] at hmsrd2
        have hmin2 :=
          minWeight_le (wt := blockSumRankWeight K L (Fintype.card K - 1) μ r) hmem2 hne2
        omega
      · omega
    · rw [hvec3, hc1, hc2, zero_smul, zero_smul, add_zero, add_zero,
        (isWeightFn_blockSumRankWeight K L (Fintype.card K - 1) μ r).smul_of_ne_zero _ _ hc0,
        hwt_row0, hham_eq]
      simp [hc0, hc1, hc2]
    · rw [hham_eq]; simp only [hc0, hc1, hc2, ne_eq, not_false_eq_true, ↓reduceIte,
        not_true_eq_false, add_zero]
      have hc_eq : c = ![c 0, 0, c 2] := by
        ext s; fin_cases s <;> simp [hc1]
      rw [hc_eq]
      have hlb := le_blockSumRankWeight_twoRow_of_even_card_odd_finrank K L hm hq ha_ne ha_norm
        (mooreMSRDConditions_mono K L (by omega) hcond) (c₀ := c 0) hc2
      omega
    · rw [hham_eq]; simp only [hc0, hc1, hc2, ne_eq, not_false_eq_true, ↓reduceIte,
        not_true_eq_false, add_zero]
      by_cases hn2 : 2 ≤ (Fintype.card K - 1) * μ * r
      · have hmsrd2 := isBlockMSRD_extendedMooreCode_of_mooreMSRDConditions K L (k := 2) (by omega)
          hn2 ha_ne ha_norm (mooreMSRDConditions_mono K L (by omega) hcond)
        have hdim2 := finrank_extendedMooreCode_of_mooreMSRDConditions K L (k := 2) (by omega) hn2
          ha_ne ha_norm (mooreMSRDConditions_mono K L (by omega) hcond)
        have hcode_eq : c ᵥ* extendedMooreMatrix K L 3 a β =
            ![c 0, c 1] ᵥ* extendedMooreMatrix K L 2 a β := by
          ext ⟨⟨i, u⟩, v⟩
          simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, hc2]
        have hmem2 : c ᵥ* extendedMooreMatrix K L 3 a β ∈ extendedMooreCode K L 2 a β := by
          rw [hcode_eq, extendedMooreCode_def, Matrix.mem_generatedBy_iff]
          exact ⟨![c 0, c 1], rfl⟩
        have hne2 : c ᵥ* extendedMooreMatrix K L 3 a β ≠ 0 := by
          intro h0
          rw [hcode_eq] at h0
          have hli2 := linearIndependent_row_extendedMooreMatrix_of_mooreMSRDConditions K L (k := 2)
            (by omega) hn2 ha_ne ha_norm (mooreMSRDConditions_mono K L (by omega) hcond)
          have hsum0 : ∑ s : Fin 2,
              (![c 0, c 1] s) • (extendedMooreMatrix K L 2 a β).row s = 0 := by
            ext p; simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              using congrFun h0 p
          have h0_val := Fintype.linearIndependent_iff.mp hli2 _ hsum0 0
          simp only [Matrix.cons_val_zero] at h0_val
          exact hc0 h0_val
        rw [isBlockMSRD_iff, attainsSingletonBound_iff, hdim2, hcard_base] at hmsrd2
        have hmin2 :=
          minWeight_le (wt := blockSumRankWeight K L (Fintype.card K - 1) μ r) hmem2 hne2
        omega
      · omega
    · rw [hham_eq]; simp only [hc0, hc1, hc2, ne_eq, not_false_eq_true, ↓reduceIte]
      by_cases hn3 : 3 ≤ (Fintype.card K - 1) * μ * r
      · have hmsrd3 := isBlockMSRD_extendedMooreCode_of_mooreMSRDConditions K L (k := 3) (by omega)
          hn3 ha_ne ha_norm hcond
        have hdim3 := finrank_extendedMooreCode_of_mooreMSRDConditions K L (k := 3) (by omega) hn3
          ha_ne ha_norm hcond
        have hmem3 : c ᵥ* extendedMooreMatrix K L 3 a β ∈ extendedMooreCode K L 3 a β := by
          rw [extendedMooreCode_def, Matrix.mem_generatedBy_iff]
          exact ⟨c, rfl⟩
        have hne3 : c ᵥ* extendedMooreMatrix K L 3 a β ≠ 0 := by
          intro h0
          have hli3 := linearIndependent_row_extendedMooreMatrix_of_mooreMSRDConditions K L (k := 3)
            (by omega) hn3 ha_ne ha_norm hcond
          have hsum0 : ∑ s : Fin 3, c s • (extendedMooreMatrix K L 3 a β).row s = 0 := by
            ext p; simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              using congrFun h0 p
          exact hc0 (Fintype.linearIndependent_iff.mp hli3 c hsum0 0)
        rw [isBlockMSRD_iff, attainsSingletonBound_iff, hdim3, hcard_base] at hmsrd3
        have hmin3 :=
          minWeight_le (wt := blockSumRankWeight K L (Fintype.card K - 1) μ r) hmem3 hne3
        omega
      · omega
  rw [isBlockExtendedMSRD_iff, attainsSingletonBound_iff, hdim, hcard]
  exact ⟨hne, by omega⟩

end TheoremThree

/-! ### Part 3: Proposition 2 & Remark 2 -/

section PropositionTwoAndRemarkTwo

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Fintype K]

/-- The $K$-subspace $\{x \in L \mid x^{q^2} = x\} \le L$, equal to the quadratic subfield
$\mathbb{F}_{q^2} \le L$ when $[L : K]$ is even (`main.tex:383, 411`). -/
def quadFixedSubspace : Submodule K L where
  carrier := {x : L | x ^ (Fintype.card K ^ 2) = x}
  zero_mem' := zero_pow (pow_ne_zero 2 Fintype.card_ne_zero)
  add_mem' {x y} hx hy := by
    have hq : ∀ a b : L, (a + b) ^ Fintype.card K = a ^ Fintype.card K + b ^ Fintype.card K :=
      fun a b ↦ by
        simpa [FiniteField.coe_frobeniusAlgHom] using
          map_add (FiniteField.frobeniusAlgHom K L) a b
    change (x + y) ^ (Fintype.card K ^ 2) = x + y
    rw [sq, pow_mul, hq, hq, ← pow_mul, ← pow_mul, ← sq, hx, hy]
  smul_mem' c {x} hx := by
    change (c • x) ^ (Fintype.card K ^ 2) = c • x
    rw [Algebra.smul_def, mul_pow, ← map_pow, sq, pow_mul, FiniteField.pow_card,
      FiniteField.pow_card, ← sq, hx]

/-- Membership characterization for `quadFixedSubspace`. -/
@[simp]
theorem mem_quadFixedSubspace (x : L) :
    x ∈ quadFixedSubspace K L ↔ x ^ (Fintype.card K ^ 2) = x := Iff.rfl

/-- When $m = [L : K]$ is even, `quadFixedSubspace K L` has $K$-dimension $2$
(`main.tex:383`). -/
theorem finrank_quadFixedSubspace_of_even [Finite L] (hm : Even (Module.finrank K L)) :
    Module.finrank K (quadFixedSubspace K L) = 2 := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let q := Fintype.card K
  have hq1 : 1 ≤ q := Fintype.card_pos
  have hq2 : 1 < q := Fintype.one_lt_card
  have hq2_pos : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq1
  have hcard_le : Fintype.card (quadFixedSubspace K L) ≤ q ^ 2 := by
    let f : Polynomial L := Polynomial.X ^ (q ^ 2) - Polynomial.X
    have hf_ne : f ≠ 0 := by
      intro h0
      have h1 : f.coeff 1 = 0 := by simp [h0]
      have hq2_ne1 : q ^ 2 ≠ 1 := by nlinarith
      simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_one] at h1
      split_ifs at h1 with h
      · exact hq2_ne1 h.symm
      · simp at h1
    have hdeg : f.natDegree ≤ q ^ 2 := (Polynomial.natDegree_sub_le _ _).trans (by simp [hq2_pos])
    let Z : Finset L := Finset.univ.image (fun x : quadFixedSubspace K L ↦ (x : L))
    have hZ_card : Z.card = Fintype.card (quadFixedSubspace K L) := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
    have hle : Z.card ≤ f.natDegree := by
      refine Polynomial.card_le_degree_of_subset_roots (p := f) (Z := Z) fun w hw ↦ ?_
      rw [Polynomial.mem_roots hf_ne]
      rcases Finset.mem_image.mp hw with ⟨⟨x, hx⟩, _, rfl⟩
      simp only [f, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      exact sub_eq_zero.mpr hx
    exact hZ_card ▸ hle.trans hdeg
  have hcard_ge : q ^ 2 ≤ Fintype.card (quadFixedSubspace K L) := by
    rcases hm with ⟨d, hd⟩
    let k := qGeomSum (q ^ 2) d
    have hmul : (q ^ 2 - 1) * k = Fintype.card L - 1 := by
      rw [mul_qGeomSum_eq_pow_sub_one hq2_pos d, ← pow_mul,
        Module.card_eq_pow_finrank (K := K) (V := L), hd]
      congr 2; ring
    have hk_pos : 0 < k := by
      have hL : 1 < Fintype.card L := Fintype.one_lt_card
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hmul
      omega
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
    have hord : orderOf g = Fintype.card L - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    let φ : Fin (q ^ 2 - 1) → quadFixedSubspace K L := fun t ↦
      ⟨((g ^ ((t : ℕ) * k) : Lˣ) : L), by
        rw [mem_quadFixedSubspace]
        change ((g ^ ((t : ℕ) * k) : Lˣ) : L) ^ (q ^ 2) = _
        have hpow_eq : ((g ^ ((t : ℕ) * k) : Lˣ) : L) ^ (q ^ 2) =
            ((g ^ ((t : ℕ) * k) : Lˣ) : L) ^ (q ^ 2 - 1) * ((g ^ ((t : ℕ) * k) : Lˣ) : L) := by
          rw [← pow_succ, Nat.sub_add_cancel hq2_pos]
        rw [hpow_eq, ← Units.val_pow_eq_pow_val, ← pow_mul]
        have hexp : (t : ℕ) * k * (q ^ 2 - 1) = orderOf g * (t : ℕ) := by
          rw [hord, ← hmul]; ring
        rw [hexp, pow_mul, pow_orderOf_eq_one, one_pow, Units.val_one, one_mul]⟩
    have hφ_inj : Function.Injective φ := by
      intro t₁ t₂ h
      have hu : g ^ ((t₁ : ℕ) * k) = g ^ ((t₂ : ℕ) * k) := Units.ext (congrArg Subtype.val h)
      have hle_case : ∀ a b : Fin (q ^ 2 - 1), (a : ℕ) ≤ (b : ℕ) →
          g ^ ((a : ℕ) * k) = g ^ ((b : ℕ) * k) → a = b := by
        intro a b hab heq
        have h1 : g ^ (((b : ℕ) - (a : ℕ)) * k) = 1 := by
          have : g ^ ((a : ℕ) * k) * g ^ (((b : ℕ) - (a : ℕ)) * k) = g ^ ((a : ℕ) * k) * 1 := by
            rw [← pow_add, ← add_mul, Nat.add_sub_cancel' hab, mul_one]; exact heq.symm
          exact mul_left_cancel this
        have hdvd : orderOf g ∣ ((b : ℕ) - (a : ℕ)) * k := orderOf_dvd_iff_pow_eq_one.mpr h1
        rw [hord, ← hmul] at hdvd
        have hdvd' : q ^ 2 - 1 ∣ (b : ℕ) - (a : ℕ) := Nat.dvd_of_mul_dvd_mul_right hk_pos hdvd
        have hlt : (b : ℕ) - (a : ℕ) < q ^ 2 - 1 := by omega
        have h0 : (b : ℕ) - (a : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
        exact Fin.ext (by omega)
      rcases le_total (t₁ : ℕ) (t₂ : ℕ) with hle | hle
      · exact hle_case t₁ t₂ hle hu
      · exact (hle_case t₂ t₁ hle hu.symm).symm
    let S : Finset (quadFixedSubspace K L) := Finset.univ.image φ
    have h0_not : (0 : quadFixedSubspace K L) ∉ S := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
      exact Units.ne_zero (g ^ ((t : ℕ) * k)) (congrArg Subtype.val ht)
    have hS_card : S.card = q ^ 2 - 1 := by
      rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]
    have hins : (insert (0 : quadFixedSubspace K L) S).card ≤
        Fintype.card (quadFixedSubspace K L) := Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem h0_not, hS_card] at hins
    omega
  have hcard_eq : Fintype.card (quadFixedSubspace K L) = q ^ 2 := le_antisymm hcard_le hcard_ge
  rw [Module.card_eq_pow_finrank (K := K) (V := quadFixedSubspace K L)] at hcard_eq
  exact Nat.pow_right_injective hq2 hcard_eq

/-- Common non-MSRD refutation step for `triplyExtendedMooreCode`: if a $2$-row combination
$f = (c_0, 0, -1)$ ($c_0 \neq 0$) has total kernel drop at least $2$, then the triply extended
code is not MSRD. -/
private lemma not_isBlockExtendedMSRD_triplyExtendedMooreCode_of_kernel_drop [Finite L]
    [DecidableEq L] {ℓ μ r : ℕ} {a : Fin ℓ → L} {β : Fin μ × Fin r → L}
    (hdim : ∀ u : Fin μ, Module.finrank K (blockSubspace K L β u) = r)
    {c₀ : L} (hc₀ : c₀ ≠ 0)
    (hdrop :
      2 ≤ ∑ p : Fin ℓ × Fin μ,
        Module.finrank K
          ((LinearMap.ker (evalTwistedQPoly K L (a p.1) (polyOfVec K L ![c₀, 0, -1])) ⊓
            blockSubspace K L β p.2 : Submodule K L))) :
    ¬ IsBlockExtendedMSRD K L ℓ μ r 3 (triplyExtendedMooreCode K L a β) := by
  intro hmsrd
  let f : Fin 3 → L := ![c₀, 0, -1]
  let w := f ᵥ* triplyExtendedMooreMatrix K L a β
  have hw_mem : w ∈ triplyExtendedMooreCode K L a β := by
    rw [triplyExtendedMooreCode_def, Matrix.mem_generatedBy_iff]
    exact ⟨f, rfl⟩
  have hw_inl : (w ∘ Sum.inl) = f ᵥ* extendedMooreMatrix K L 3 a β := by
    ext p; simp [w, Matrix.vecMul, dotProduct]
  have hw_inr : (w ∘ Sum.inr) = f := by
    ext j; simp [w, Matrix.vecMul, dotProduct, triplyExtendedMooreMatrix_inr]
  have hw_ne : w ≠ 0 := by
    intro h0
    have h00 := congrFun h0 (Sum.inr 0)
    have hf0 : w (Sum.inr 0) = f 0 := congrFun hw_inr 0
    rw [hf0] at h00
    exact hc₀ h00
  have hham_le : hammingNorm (w ∘ Sum.inr) ≤ 2 := by
    rw [hw_inr]
    simp [hammingNorm, Finset.card_filter, Fin.sum_univ_three, f, hc₀]
  have hcons := blockSumRankWeight_add_sum_ker_eq K L a hdim f
  dsimp only [f] at hcons
  have hmin_le := minWeight_le (wt := extWeight (blockSumRankWeight K L ℓ μ r)) hw_mem hw_ne
  rw [extWeight_apply, hw_inl] at hmin_le
  dsimp only [f] at hmin_le
  rw [isBlockExtendedMSRD_iff, attainsSingletonBound_iff,
    finrank_triplyExtendedMooreCode K L a β] at hmsrd
  have hcard : Fintype.card (((Fin ℓ × Fin μ) × Fin r) ⊕ Fin 3) = ℓ * μ * r + 3 := by
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [hcard] at hmsrd
  omega

/-- **Remark 2, Case 1** (`main.tex:383-391, 411`): when $m = [L : K]$ is even and some block
subspace $\mathcal{H}_{u_0}$ contains $\mathbb{F}_{q^2}$, the triply extended code is not MSRD. -/
theorem not_isBlockExtendedMSRD_triplyExtendedMooreCode_of_even_finrank [Finite L] [DecidableEq L]
    {μ r : ℕ} (hm : Even (Module.finrank K L))
    {a : Fin (Fintype.card K - 1) → L} (ha_ne : ∀ i, a i ≠ 0)
    {β : Fin μ × Fin r → L} (hdim : ∀ u : Fin μ, Module.finrank K (blockSubspace K L β u) = r)
    (hquad : ∃ u₀ : Fin μ, quadFixedSubspace K L ≤ blockSubspace K L β u₀) :
    ¬ IsBlockExtendedMSRD K L (Fintype.card K - 1) μ r 3 (triplyExtendedMooreCode K L a β) := by
  have hℓ : 1 ≤ Fintype.card K - 1 := by
    have : 2 ≤ Fintype.card K := Fintype.one_lt_card
    omega
  let i₀ : Fin (Fintype.card K - 1) := ⟨0, hℓ⟩
  obtain ⟨u₀, hu₀⟩ := hquad
  obtain ⟨c₀, hc₀_eq⟩ : ∃ c₀ : L, c₀ = a i₀ ^ (Fintype.card K + 1) := ⟨_, rfl⟩
  have hc₀ : c₀ ≠ 0 := by rw [hc₀_eq]; exact pow_ne_zero _ (ha_ne i₀)
  refine not_isBlockExtendedMSRD_triplyExtendedMooreCode_of_kernel_drop K L hdim hc₀ ?_
  have hquad_le_ker :
      quadFixedSubspace K L ≤
        LinearMap.ker (evalTwistedQPoly K L (a i₀) (polyOfVec K L ![c₀, 0, -1])) := by
    intro x hx
    rw [LinearMap.mem_ker, evalTwistedQPoly_twoRow]
    have hx' : x ^ (Fintype.card K ^ 2) = x := (mem_quadFixedSubspace K L x).mp hx
    rw [hx', hc₀_eq]; ring
  let d : Fin (Fintype.card K - 1) × Fin μ → ℕ := fun p ↦
    Module.finrank K
      ((LinearMap.ker (evalTwistedQPoly K L (a p.1) (polyOfVec K L ![c₀, 0, -1])) ⊓
        blockSubspace K L β p.2 : Submodule K L))
  have h2_le : 2 ≤ d (i₀, u₀) :=
    calc
      2 = Module.finrank K (quadFixedSubspace K L) :=
        (finrank_quadFixedSubspace_of_even K L hm).symm
      _ ≤ d (i₀, u₀) := Submodule.finrank_mono (le_inf hquad_le_ker hu₀)
  exact h2_le.trans (Finset.single_le_sum (f := d) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))

/-- In a field extension $L / K$ where $|K|$ is odd, $1 \neq -1$ in $L$. -/
private lemma one_ne_neg_one_of_odd_card (hq : Odd (Fintype.card K)) : (1 : L) ≠ -1 := by
  intro h1
  have h2L : ((2 : ℕ) : L) = 0 := by
    push_cast
    linear_combination h1
  have h2K : ((2 : ℕ) : K) = 0 := (algebraMap K L).injective (by
    rw [map_natCast, map_zero]; exact h2L)
  obtain ⟨p, hp⟩ := CharP.exists K
  have hne0 : p ≠ 0 := by
    intro h0; subst h0
    have : CharZero K := CharP.charP_to_charZero K
    have : Finite ℕ := Finite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
    exact not_finite ℕ
  obtain ⟨n, hprime, hcard⟩ := FiniteField.card K p
  have hp_dvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp h2K
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hp_dvd
  rw [hp2] at hcard
  have heven : Even (Fintype.card K) := by
    rw [hcard, even_iff_two_dvd]
    exact dvd_pow_self 2 n.pos.ne'
  exact (Nat.not_odd_iff_even.mpr heven) hq

/-- For odd $q$ and odd $m$, `qGeomSum q m` is odd. -/
private lemma odd_qGeomSum_of_odd {q m : ℕ} (hq : Odd q) (hm : Odd m) : Odd (qGeomSum q m) := by
  rw [Nat.odd_iff] at hq hm ⊢
  have hmod : ∀ s : ℕ, q ^ s % 2 = 1 := fun s ↦ by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, Nat.mul_mod, ih, hq]
  have hsum : ∀ n : ℕ, qGeomSum q n % 2 = n % 2 := fun n ↦ by
    induction n with
    | zero => simp [qGeomSum_zero]
    | succ n ih =>
      rw [qGeomSum_add_one, Nat.add_mod, ih, hmod n]
      omega
  rw [hsum m, hm]

/-- **Remark 2, Case 2** (`main.tex:393-408, 411`): when $|K|$ and $[L : K]$ are both odd and
$\bigcup_{u} \mathcal{H}_u = L$, the triply extended code is not MSRD. -/
theorem not_isBlockExtendedMSRD_triplyExtendedMooreCode_of_odd_card_odd_finrank [Finite L]
    [DecidableEq L] {μ r : ℕ}
    (hq : Odd (Fintype.card K)) (hm : Odd (Module.finrank K L))
    {a : Fin (Fintype.card K - 1) → L} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i))
    {β : Fin μ × Fin r → L} (hdim : ∀ u : Fin μ, Module.finrank K (blockSubspace K L β u) = r)
    (hcov : ∀ x : L, ∃ u : Fin μ, x ∈ blockSubspace K L β u) :
    ¬ IsBlockExtendedMSRD K L (Fintype.card K - 1) μ r 3 (triplyExtendedMooreCode K L a β) := by
  have h1_ne : (1 : L) ≠ -1 := one_ne_neg_one_of_odd_card K L hq
  obtain ⟨i₁, hi₁⟩ := fieldNorm_surjective_of_card_sub_one K L ha_ne ha_norm 1 one_ne_zero
  rw [fieldNorm_one] at hi₁
  obtain ⟨i₂, hi₂⟩ := fieldNorm_surjective_of_card_sub_one K L ha_ne ha_norm (-1)
    (neg_ne_zero.mpr one_ne_zero)
  have hnorm_neg1 : fieldNorm K L (-1 : L) = -1 := by
    rw [fieldNorm_eq_pow_qGeomSum]
    exact (odd_qGeomSum_of_odd hq hm).neg_one_pow
  rw [hnorm_neg1] at hi₂
  have hi_ne : i₁ ≠ i₂ := fun h ↦
    h1_ne (hi₁.symm.trans ((congrArg (fun i ↦ fieldNorm K L (a i)) h).trans hi₂))
  have hnorm_eq :
      fieldNorm K L (a i₂ ^ (Fintype.card K + 1)) =
        fieldNorm K L (a i₁ ^ (Fintype.card K + 1)) := by
    rw [fieldNorm_pow_card_add_one, fieldNorm_pow_card_add_one, hi₁, hi₂]
    ring
  obtain ⟨x, hx0, hx_eq⟩ := exists_pow_sq_eq_mul_of_fieldNorm_eq_of_odd K L hm
    (pow_ne_zero _ (ha_ne i₂)) (pow_ne_zero _ (ha_ne i₁)) hnorm_eq
  obtain ⟨u₁, hu₁⟩ := hcov 1
  obtain ⟨u₂, hu₂⟩ := hcov x
  let c₀ : L := a i₁ ^ (Fintype.card K + 1)
  have hc₀ : c₀ ≠ 0 := pow_ne_zero _ (ha_ne i₁)
  refine not_isBlockExtendedMSRD_triplyExtendedMooreCode_of_kernel_drop K L hdim hc₀ ?_
  let d : Fin (Fintype.card K - 1) × Fin μ → ℕ := fun p ↦
    Module.finrank K
      ((LinearMap.ker (evalTwistedQPoly K L (a p.1) (polyOfVec K L ![c₀, 0, -1])) ⊓
        blockSubspace K L β p.2 : Submodule K L))
  have hker1 : (1 : L) ∈
      LinearMap.ker (evalTwistedQPoly K L (a i₁) (polyOfVec K L ![c₀, 0, -1])) ⊓
        blockSubspace K L β u₁ := by
    rw [Submodule.mem_inf]
    refine ⟨?_, hu₁⟩
    rw [LinearMap.mem_ker, evalTwistedQPoly_twoRow, one_pow]
    dsimp only [c₀]; ring
  have hker2 : x ∈
      LinearMap.ker (evalTwistedQPoly K L (a i₂) (polyOfVec K L ![c₀, 0, -1])) ⊓
        blockSubspace K L β u₂ := by
    rw [Submodule.mem_inf]
    refine ⟨?_, hu₂⟩
    rw [LinearMap.mem_ker, evalTwistedQPoly_twoRow]
    dsimp only [c₀]; linear_combination -hx_eq
  have hd1 : 1 ≤ d (i₁, u₁) := by
    have hle : Submodule.span K ({(1 : L)} : Set L) ≤
        LinearMap.ker (evalTwistedQPoly K L (a i₁) (polyOfVec K L ![c₀, 0, -1])) ⊓
          blockSubspace K L β u₁ :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hker1)
    calc
      1 = Module.finrank K (Submodule.span K ({(1 : L)} : Set L)) :=
        (finrank_span_singleton (K := K) (one_ne_zero : (1 : L) ≠ 0)).symm
      _ ≤ d (i₁, u₁) := Submodule.finrank_mono hle
  have hd2 : 1 ≤ d (i₂, u₂) := by
    have hle : Submodule.span K ({x} : Set L) ≤
        LinearMap.ker (evalTwistedQPoly K L (a i₂) (polyOfVec K L ![c₀, 0, -1])) ⊓
          blockSubspace K L β u₂ :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hker2)
    calc
      1 = Module.finrank K (Submodule.span K ({x} : Set L)) :=
        (finrank_span_singleton (K := K) hx0).symm
      _ ≤ d (i₂, u₂) := Submodule.finrank_mono hle
  have hp_ne : (i₁, u₁) ≠ (i₂, u₂) := fun h ↦ hi_ne (congrArg Prod.fst h)
  have hle := Finset.sum_le_sum_of_subset (f := d)
    (Finset.subset_univ ({(i₁, u₁), (i₂, u₂)} : Finset (Fin (Fintype.card K - 1) × Fin μ)))
  rw [Finset.sum_pair hp_ne] at hle
  change 2 ≤ ∑ p : Fin (Fintype.card K - 1) × Fin μ, d p
  omega

/-- **Remark 2** (`main.tex:410-412`): the triply extended code is not MSRD whenever either
(1) $[L : K]$ is even and $\mathbb{F}_{q^2} \subseteq \mathcal{H}_{u_0}$ for some $u_0$, or
(2) $|K|$ and $[L : K]$ are odd and $\bigcup_u \mathcal{H}_u = L$. -/
theorem not_isBlockExtendedMSRD_triplyExtendedMooreCode_general [Finite L] [DecidableEq L]
    {μ r : ℕ} {a : Fin (Fintype.card K - 1) → L} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i))
    {β : Fin μ × Fin r → L} (hdim : ∀ u : Fin μ, Module.finrank K (blockSubspace K L β u) = r)
    (hcase :
      (Even (Module.finrank K L) ∧ ∃ u₀ : Fin μ, quadFixedSubspace K L ≤ blockSubspace K L β u₀) ∨
      (Odd (Fintype.card K) ∧ Odd (Module.finrank K L) ∧
        ∀ x : L, ∃ u : Fin μ, x ∈ blockSubspace K L β u)) :
    ¬ IsBlockExtendedMSRD K L (Fintype.card K - 1) μ r 3 (triplyExtendedMooreCode K L a β) := by
  rcases hcase with ⟨hm, hquad⟩ | ⟨hq, hm, hcov⟩
  · exact not_isBlockExtendedMSRD_triplyExtendedMooreCode_of_even_finrank K L hm ha_ne hdim hquad
  · exact not_isBlockExtendedMSRD_triplyExtendedMooreCode_of_odd_card_odd_finrank K L hq hm ha_ne
      ha_norm hdim hcov

/-- **Proposition 2** (`\label{prop triply extended never msrd}`, `main.tex:371-381`): when
$[L : K]$ is even or $|K|$ is odd, a full-length triply extended linearized Reed–Solomon code
($\mu = 1$, $r = [L : K]$) is never MSRD for the extended sum-rank metric. -/
theorem not_isBlockExtendedMSRD_triplyExtendedMooreCode_lrs [Finite L] [DecidableEq L]
    {a : Fin (Fintype.card K - 1) → L} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i))
    {β : Fin 1 × Fin (Module.finrank K L) → L}
    (hβ : LinearIndependent K fun v : Fin (Module.finrank K L) ↦ β (0, v))
    (hpar : Even (Module.finrank K L) ∨ Odd (Fintype.card K)) :
    ¬ IsBlockExtendedMSRD K L (Fintype.card K - 1) 1 (Module.finrank K L) 3
        (triplyExtendedMooreCode K L a β) := by
  have htop : blockSubspace K L β 0 = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [blockSubspace_def, finrank_span_eq_card hβ, Fintype.card_fin]
  have hdim : ∀ u : Fin 1, Module.finrank K (blockSubspace K L β u) = Module.finrank K L := by
    intro u; rw [Fin.eq_zero u, htop, finrank_top]
  apply not_isBlockExtendedMSRD_triplyExtendedMooreCode_general K L ha_ne ha_norm hdim
  rcases hpar with hm | hq
  · exact Or.inl ⟨hm, 0, by rw [htop]; exact le_top⟩
  · rcases Nat.even_or_odd (Module.finrank K L) with hm | hm
    · exact Or.inl ⟨hm, 0, by rw [htop]; exact le_top⟩
    · exact Or.inr ⟨hq, hm, fun x ↦ ⟨0, by rw [htop]; trivial⟩⟩

end PropositionTwoAndRemarkTwo

end Papers.arxiv_2212_05528
