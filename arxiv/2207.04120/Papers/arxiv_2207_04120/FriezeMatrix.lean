module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Pablo Maldonado, "Frieze matrices and
   friezes with coefficients", arXiv:2207.04120 (v3),
   https://arxiv.org/abs/2207.04120. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04120.Defs
public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Frieze Matrices, Ptolemy Relation, and Triangulation

Basic properties of frieze matrices, superdiagonal uniqueness, the Ptolemy (Plücker) relation
(Lemma 2.2), auxiliary elimination matrices `M_0, ..., M_{n-1}`, and row reduction to the
upper-triangular form `T_M` with `det T_M = -det M` (Proposition 2.3), proved under standard Lean
axioms.

## Source correspondence

* Definition 2.1 and Equation (1) ->
  `IsFriezeMatrix.symm_apply`, `IsFriezeMatrix.diag_zero`, `IsFriezeMatrix.ne_zero_of_ne`,
  `IsFriezeMatrix.subdiagX_ne_zero`, `IsFriezeMatrix.subdiagY_ne_zero`, `IsFriezeMatrix.neg`,
  `isFriezeMatrix_map_iff_of_injective`, `IsFriezeMatrix.map_of_injective`,
  `IsFriezeMatrix.ext_subdiag`
* Lemma 2.2 and Equation `(E_{i,j,k,l})` -> `IsFriezeMatrix.ptolemy_domain`,
  `IsFriezeMatrix.ptolemy`
* Auxiliary matrices `M_0, ..., M_{n-1}`, Equation (3), and Lemma 3.2 ->
  `elimMatrix`, `elimMatrix_eq_sum`, `IsFriezeMatrix.elimMatrix_two_eq_zero`,
  `elimMatrix_eq_two_of_lt`, `IsFriezeMatrix.elimMatrix_eq_zero_of_le_min`,
  `IsFriezeMatrix.elimMatrix_eq_triangulated_of_le`, `elimMatrix_eq_sum_of_gt`,
  `IsFriezeMatrix.elimMatrix_lemma_mk`, `IsFriezeMatrix.elimMatrix_pred_eq_triangulatedForm`
* Proposition 2.3 -> `IsFriezeMatrix.triangulatedForm_blockTriangular`,
  `IsFriezeMatrix.rowEquivalent_triangulatedForm`, `IsFriezeMatrix.det_triangulatedForm`,
  `IsFriezeMatrix.triangulatedForm_spec`
-/

public section

namespace Papers.arxiv_2207_04120

/-! ### Basic Properties and Superdiagonal Uniqueness -/

section CommRing

variable {S : Type*} [CommRing S] {n : ℕ}

/-- Symmetry of entries of a frieze matrix. -/
theorem IsFriezeMatrix.symm_apply {M : Matrix (Fin n) (Fin n) S}
    (hM : IsFriezeMatrix M) (i j : Fin n) : M i j = M j i :=
  hM.isSymm.apply j i

/-- Diagonal entries of a frieze matrix vanish. -/
theorem IsFriezeMatrix.diag_zero {M : Matrix (Fin n) (Fin n) S}
    (hM : IsFriezeMatrix M) (i : Fin n) : M i i = 0 :=
  (hM.eq_zero_iff i i).mpr rfl

/-- Off-diagonal entries of a frieze matrix are non-zero. -/
theorem IsFriezeMatrix.ne_zero_of_ne {M : Matrix (Fin n) (Fin n) S}
    (hM : IsFriezeMatrix M) {i j : Fin n} (hij : i ≠ j) : M i j ≠ 0 :=
  fun h ↦ hij ((hM.eq_zero_iff i j).mp h)

/-- Every entry `x_i = M_{i, i+1}` of the first superdiagonal of a frieze matrix is non-zero. -/
theorem IsFriezeMatrix.subdiagX_ne_zero {M : Matrix (Fin n) (Fin n) S}
    (hM : IsFriezeMatrix M) (i : Fin (n - 1)) : subdiagX M i ≠ 0 := by
  rw [subdiagX_apply]; exact hM.ne_zero_of_ne (by simp [Fin.ext_iff])

/-- Every entry `y_i = M_{i, i+2}` of the second superdiagonal of a frieze matrix is non-zero. -/
theorem IsFriezeMatrix.subdiagY_ne_zero {M : Matrix (Fin n) (Fin n) S}
    (hM : IsFriezeMatrix M) (i : Fin (n - 2)) : subdiagY M i ≠ 0 := by
  rw [subdiagY_apply]; exact hM.ne_zero_of_ne (by simp [Fin.ext_iff])

/-- Negation preserves the frieze matrix property. -/
theorem IsFriezeMatrix.neg {M : Matrix (Fin n) (Fin n) S}
    (hM : IsFriezeMatrix M) : IsFriezeMatrix (-M) where
  isSymm := hM.isSymm.neg
  eq_zero_iff i j := by simp [hM.eq_zero_iff]
  diamond i i' j j' hi' hj' hij := by
    simp only [Matrix.neg_apply, neg_mul_neg]; exact hM.diamond i i' j j' hi' hj' hij

/-- Pushing forward a matrix along an injective ring homomorphism preserves and reflects
`IsFriezeMatrix`. -/
theorem isFriezeMatrix_map_iff_of_injective {T : Type*} [CommRing T]
    {f : S →+* T} (hf : Function.Injective f) {M : Matrix (Fin n) (Fin n) S} :
    IsFriezeMatrix (M.map f) ↔ IsFriezeMatrix M where
  mp h :=
    { isSymm := Matrix.IsSymm.ext fun i j ↦ hf (by simpa using h.symm_apply j i)
      eq_zero_iff := fun i j ↦ by
        rw [← hf.eq_iff, map_zero]
        exact h.eq_zero_iff i j
      diamond := fun i i' j j' hi' hj' hij ↦ hf <| by
        simpa only [Matrix.map_apply, map_sub, map_mul] using h.diamond i i' j j' hi' hj' hij }
  mpr h :=
    { isSymm := h.isSymm.map f
      eq_zero_iff := fun i j ↦ by
        rw [Matrix.map_apply, ← map_zero f, hf.eq_iff]; exact h.eq_zero_iff i j
      diamond := fun i i' j j' hi' hj' hij ↦ by
        simp only [Matrix.map_apply, ← map_mul, ← map_sub]
        exact congr_arg f (h.diamond i i' j j' hi' hj' hij) }

/-- Image of a frieze matrix under an injective ring homomorphism is a frieze matrix. -/
theorem IsFriezeMatrix.map_of_injective {T : Type*} [CommRing T]
    {M : Matrix (Fin n) (Fin n) S} (hM : IsFriezeMatrix M)
    {f : S →+* T} (hf : Function.Injective f) :
    IsFriezeMatrix (M.map f) :=
  (isFriezeMatrix_map_iff_of_injective hf).mpr hM

end CommRing

/-- Over an integral domain, a frieze matrix is uniquely determined by its first two superdiagonals
`subdiagX` and `subdiagY`. -/
theorem IsFriezeMatrix.ext_subdiag {S : Type*} [CommRing S] [IsDomain S] {n : ℕ}
    {M₁ M₂ : Matrix (Fin n) (Fin n) S} (hM₁ : IsFriezeMatrix M₁) (hM₂ : IsFriezeMatrix M₂)
    (hX : subdiagX M₁ = subdiagX M₂) (hY : subdiagY M₁ = subdiagY M₂) :
    M₁ = M₂ := by
  suffices hle : ∀ d : ℕ, ∀ i j : Fin n, i ≤ j → (j : ℕ) - (i : ℕ) = d → M₁ i j = M₂ i j by
    ext i j
    rcases le_total i j with hij | hji
    · exact hle ((j : ℕ) - (i : ℕ)) i j hij rfl
    · rw [hM₁.symm_apply, hM₂.symm_apply]; exact hle ((i : ℕ) - (j : ℕ)) j i hji rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro i j hij hd
      have hij_nat : (i : ℕ) ≤ (j : ℕ) := hij
      rcases eq_or_ne d 0 with rfl | hd0
      · rw [show i = j from Fin.ext (by omega), hM₁.diag_zero, hM₂.diag_zero]
      rcases eq_or_ne d 1 with rfl | hd1
      · rw [show j = ⟨i.1 + 1, by omega⟩ from Fin.ext (by simp; omega)]
        simpa [subdiagX_apply] using congr_fun hX ⟨i.1, by omega⟩
      rcases eq_or_ne d 2 with rfl | hd2
      · rw [show j = ⟨i.1 + 2, by omega⟩ from Fin.ext (by simp; omega)]
        simpa [subdiagY_apply] using congr_fun hY ⟨i.1, by omega⟩
      have hd3 : 3 ≤ d := by omega
      let i' : Fin n := ⟨i.1 + 1, by omega⟩
      let j₀ : Fin n := ⟨j.1 - 1, by omega⟩
      have hi'_val : (i' : ℕ) = i.1 + 1 := rfl
      have hj₀_val : (j₀ : ℕ) = j.1 - 1 := rfl
      have hij₀ : i < j₀ := Fin.mk_lt_mk.mpr (by omega)
      have hi'j₀ : i' < j₀ := Fin.mk_lt_mk.mpr (by omega)
      have h1 := hM₁.diamond i i' j₀ j hi'_val (by omega) hij₀
      have h2 := hM₂.diamond i i' j₀ j hi'_val (by omega) hij₀
      have e_i'j₀ : M₁ i' j₀ = M₂ i' j₀ := ih (j₀.1 - i'.1) (by omega) i' j₀ hi'j₀.le rfl
      rw [ih (j₀.1 - i.1) (by omega) i j₀ hij₀.le rfl,
        ih (j.1 - i'.1) (by omega) i' j (Fin.mk_le_mk.mpr (by omega)) rfl, e_i'j₀,
        ih (i'.1 - i.1) (by omega) i i' (Fin.mk_le_mk.mpr (by omega)) rfl,
        ih (j.1 - j₀.1) (by omega) j₀ j (Fin.mk_le_mk.mpr (by omega)) rfl] at h1
      have hmul : M₂ i' j₀ * M₁ i j = M₂ i' j₀ * M₂ i j := by linear_combination h2 - h1
      rw [← e_i'j₀] at hmul
      exact mul_left_cancel₀ (hM₁.ne_zero_of_ne (ne_of_lt hi'j₀)) hmul

/-! ### Ptolemy Relation -/

/-- The Ptolemy (Plücker) relation for a frieze matrix over any integral domain:
`M i k * M j l = M i j * M k l + M i l * M j k` for `i ≤ j ≤ k ≤ l`. -/
theorem IsFriezeMatrix.ptolemy_domain {S : Type*} [CommRing S] [IsDomain S] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) S} (hM : IsFriezeMatrix M) {i j k l : Fin n}
    (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) :
    M i k * M j l = M i j * M k l + M i l * M j k := by
  suffices hall : ∀ d : ℕ, ∀ a b c e : Fin n, a ≤ b → b ≤ c → c ≤ e → (e : ℕ) - (a : ℕ) = d →
      M a c * M b e = M a b * M c e + M a e * M b c by
    exact hall ((l : ℕ) - (i : ℕ)) i j k l hij hjk hkl rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro a b c e hab hbc hce hd
      rcases eq_or_lt_of_le hab with rfl | hab'
      · simp [hM.diag_zero, mul_comm]
      rcases eq_or_lt_of_le hbc with rfl | hbc'
      · simp [hM.diag_zero]
      rcases eq_or_lt_of_le hce with rfl | hce'
      · simp [hM.diag_zero]
      have hab_nat : a.1 < b.1 := hab'
      have hbc_nat : b.1 < c.1 := hbc'
      have hce_nat : c.1 < e.1 := hce'
      have hd3 : 3 ≤ d := by omega
      let a' : Fin n := ⟨a.1 + 1, by omega⟩
      let e₀ : Fin n := ⟨e.1 - 1, by omega⟩
      have ha'_val : (a' : ℕ) = a.1 + 1 := rfl
      have he₀_val : (e₀ : ℕ) = e.1 - 1 := rfl
      have ha'b : a' ≤ b := Fin.mk_le_mk.mpr (by omega)
      have hce₀ : c ≤ e₀ := Fin.mk_le_mk.mpr (by omega)
      have ha'e₀ : a' < e₀ := lt_of_le_of_lt ha'b (lt_of_lt_of_le hbc' hce₀)
      have hdiam := hM.diamond a a' e₀ e ha'_val (by omega)
        (lt_of_lt_of_le hab' (le_trans hbc hce₀))
      have h1 := ih (e₀.1 - a.1) (by omega) a b c e₀ hab hbc hce₀ rfl
      have h2 := ih (e.1 - a'.1) (by omega) a' c e₀ e (le_trans ha'b hbc) hce₀
        (Fin.mk_le_mk.mpr (by omega)) rfl
      have h3 := ih (c.1 - a.1) (by omega) a a' b c (Fin.mk_le_mk.mpr (by omega)) ha'b hbc rfl
      have h4 := ih (e.1 - a'.1) (by omega) a' b e₀ e ha'b (le_trans hbc hce₀)
        (Fin.mk_le_mk.mpr (by omega)) rfl
      refine mul_left_cancel₀ (hM.ne_zero_of_ne (ne_of_lt ha'e₀)) ?_
      linear_combination M a c * h4 - M a b * h2 + M b c * hdiam - M e₀ e * h3 + M a' e * h1

/-- The Ptolemy (Plücker) relation for a frieze matrix over `FractionRing R`. -/
theorem IsFriezeMatrix.ptolemy {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (FractionRing R)} (hM : IsFriezeMatrix M)
    {i j k l : Fin n} (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) :
    M i k * M j l = M i j * M k l + M i l * M j k :=
  hM.ptolemy_domain hij hjk hkl

/-! ### Auxiliary Elimination Matrices `M_0, ..., M_{n-1}` -/

section FractionRing

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}

/-- Auxiliary elimination matrices `M_k` (`k : ℕ`) transforming `M` into `triangulatedForm M hn`. -/
noncomputable def elimMatrix
    (M : Matrix (Fin n) (Fin n) (FractionRing R)) (hn : 2 ≤ n) :
    ℕ → Matrix (Fin n) (Fin n) (FractionRing R)
  | 0 => fun (i j : Fin n) ↦
      if (i : ℕ) = 0 then M ⟨1, by omega⟩ j
      else if (i : ℕ) = 1 then M ⟨0, by omega⟩ j
      else M i j
  | 1 => fun (i j : Fin n) ↦
      if (i : ℕ) < 2 then elimMatrix M hn 0 i j
      else M i j - (M ⟨0, by omega⟩ i / M ⟨0, by omega⟩ ⟨1, by omega⟩) * M ⟨1, by omega⟩ j
  | 2 => fun (i j : Fin n) ↦
      if (i : ℕ) < 2 then elimMatrix M hn 0 i j
      else M i j - (M ⟨0, by omega⟩ i / M ⟨0, by omega⟩ ⟨1, by omega⟩) * M ⟨1, by omega⟩ j -
        (M ⟨1, by omega⟩ i / M ⟨0, by omega⟩ ⟨1, by omega⟩) * M ⟨0, by omega⟩ j
  | k + 3 => fun (i j : Fin n) ↦
      if hk : k + 3 ≤ (i : ℕ) then
        elimMatrix M hn (k + 2) i j -
          (M ⟨0, by omega⟩ i / M ⟨0, by omega⟩ ⟨k + 2, by omega⟩) *
            elimMatrix M hn (k + 2) ⟨k + 2, by omega⟩ j
      else elimMatrix M hn (k + 2) i j

/-- Entry formula for `elimMatrix M hn 0`. -/
@[simp, grind =]
theorem elimMatrix_zero_apply
    (M : Matrix (Fin n) (Fin n) (FractionRing R)) (hn : 2 ≤ n) (i j : Fin n) :
    elimMatrix M hn 0 i j =
      if (i : ℕ) = 0 then M ⟨1, by omega⟩ j
      else if (i : ℕ) = 1 then M ⟨0, by omega⟩ j
      else M i j := by
  conv_lhs => unfold elimMatrix

/-- Entry formula for `elimMatrix M hn 1`. -/
@[simp, grind =]
theorem elimMatrix_one_apply
    (M : Matrix (Fin n) (Fin n) (FractionRing R)) (hn : 2 ≤ n) (i j : Fin n) :
    elimMatrix M hn 1 i j =
      if (i : ℕ) < 2 then elimMatrix M hn 0 i j
      else M i j - (M ⟨0, by omega⟩ i / M ⟨0, by omega⟩ ⟨1, by omega⟩) * M ⟨1, by omega⟩ j := by
  conv_lhs => unfold elimMatrix

/-- Entry formula for `elimMatrix M hn 2`. -/
@[simp, grind =]
theorem elimMatrix_two_apply
    (M : Matrix (Fin n) (Fin n) (FractionRing R)) (hn : 2 ≤ n) (i j : Fin n) :
    elimMatrix M hn 2 i j =
      if (i : ℕ) < 2 then elimMatrix M hn 0 i j
      else M i j - (M ⟨0, by omega⟩ i / M ⟨0, by omega⟩ ⟨1, by omega⟩) * M ⟨1, by omega⟩ j -
        (M ⟨1, by omega⟩ i / M ⟨0, by omega⟩ ⟨1, by omega⟩) * M ⟨0, by omega⟩ j := by
  conv_lhs => unfold elimMatrix

/-- Entry formula for `elimMatrix M hn (k + 3)`. -/
@[simp, grind =]
theorem elimMatrix_add_three_apply
    (M : Matrix (Fin n) (Fin n) (FractionRing R)) (hn : 2 ≤ n) (k : ℕ) (i j : Fin n) :
    elimMatrix M hn (k + 3) i j =
      if hk : k + 3 ≤ (i : ℕ) then
        elimMatrix M hn (k + 2) i j -
          (M ⟨0, by omega⟩ i / M ⟨0, by omega⟩ ⟨k + 2, by omega⟩) *
            elimMatrix M hn (k + 2) ⟨k + 2, by omega⟩ j
      else elimMatrix M hn (k + 2) i j := by
  conv_lhs => unfold elimMatrix

/-- Recursive entry formula for `elimMatrix M hn k` when `3 ≤ k`. -/
theorem elimMatrix_of_three_le
    (M : Matrix (Fin n) (Fin n) (FractionRing R)) (hn : 2 ≤ n) {k : ℕ} (hk : 3 ≤ k)
    (i j : Fin n) :
    elimMatrix M hn k i j =
      if hki : k ≤ (i : ℕ) then
        elimMatrix M hn (k - 1) i j -
          (M ⟨0, by omega⟩ i / M ⟨0, by omega⟩ ⟨k - 1, by omega⟩) *
            elimMatrix M hn (k - 1) ⟨k - 1, by omega⟩ j
      else elimMatrix M hn (k - 1) i j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact elimMatrix_add_three_apply M hn m i j

/-- Entries of `elimMatrix M hn 2` in the first two columns strictly below the diagonal vanish. -/
theorem IsFriezeMatrix.elimMatrix_two_eq_zero
    {M : Matrix (Fin n) (Fin n) (FractionRing R)} (hM : IsFriezeMatrix M) (hn : 2 ≤ n)
    {i j : Fin n} (hj : (j : ℕ) < 2) (hji : j < i) :
    elimMatrix M hn 2 i j = 0 := by
  have h01 : M ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 := hM.ne_zero_of_ne (by simp)
  have hji_nat : (j : ℕ) < (i : ℕ) := hji
  rw [elimMatrix_two_apply]
  split_ifs with hi2
  · rw [show j = ⟨0, by omega⟩ from Fin.ext (by simp; omega), elimMatrix_zero_apply]
    simp [show (i : ℕ) = 1 by omega, hM.diag_zero]
  · rcases eq_or_ne (j : ℕ) 0 with hj0 | hj0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext (by simp [hj0]), hM.diag_zero, mul_zero, sub_zero,
        hM.symm_apply i ⟨0, by omega⟩, hM.symm_apply ⟨1, by omega⟩ ⟨0, by omega⟩,
        div_mul_cancel₀ _ h01, sub_self]
    · rw [show j = ⟨1, by omega⟩ from Fin.ext (by simp; omega), hM.diag_zero, mul_zero, sub_zero,
        hM.symm_apply i ⟨1, by omega⟩, div_mul_cancel₀ _ h01, sub_self]

private theorem elimMatrix_eq_filter_sum
    (M : Matrix (Fin n) (Fin n) (FractionRing R)) (hn : 2 ≤ n) {k : ℕ} (hk : 2 ≤ k)
    (i j : Fin n) :
    elimMatrix M hn k i j = elimMatrix M hn 2 i j -
      ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ 2 ≤ (r : ℕ) ∧ (r : ℕ) < min (i : ℕ) k),
        (M ⟨0, by omega⟩ i / M ⟨0, by omega⟩ r) * elimMatrix M hn (r : ℕ) r j := by
  induction k, hk using Nat.le_induction with
  | base =>
      have hemp : Finset.univ.filter (fun r : Fin n ↦ 2 ≤ (r : ℕ) ∧ (r : ℕ) < min (i : ℕ) 2) =
          ∅ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [hemp, Finset.sum_empty, sub_zero]
  | succ k hk ih =>
      rw [elimMatrix_of_three_le M hn (by omega)]
      simp only [Nat.add_sub_cancel]
      split_ifs with hki
      · rw [ih]
        let r₀ : Fin n := ⟨k, by omega⟩
        have hfilt :
            Finset.univ.filter (fun r : Fin n ↦ 2 ≤ (r : ℕ) ∧ (r : ℕ) < min (i : ℕ) (k + 1)) =
            insert r₀ (Finset.univ.filter
              (fun r : Fin n ↦ 2 ≤ (r : ℕ) ∧ (r : ℕ) < min (i : ℕ) k)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, r₀]; omega
        rw [hfilt, Finset.sum_insert (by simp [r₀])]
        change elimMatrix M hn 2 i j - _ -
          (M ⟨0, _⟩ i / M ⟨0, _⟩ r₀) * elimMatrix M hn (r₀ : ℕ) r₀ j = _
        ring
      · rw [ih, show min (i : ℕ) (k + 1) = min (i : ℕ) k by omega]

/-- Summation expansion of `elimMatrix M hn k` in terms of `elimMatrix M hn 2` for `3 ≤ k ≤ n`. -/
theorem elimMatrix_eq_sum
    (M : Matrix (Fin n) (Fin n) (FractionRing R)) (hn : 2 ≤ n) {k : ℕ}
    (hk3 : 3 ≤ k) (hkn : k ≤ n) (i j : Fin n) :
    elimMatrix M hn k i j =
      if (i : ℕ) < 3 then elimMatrix M hn 2 i j
      else elimMatrix M hn 2 i j -
        ∑ r ∈ Finset.Icc (⟨2, by omega⟩ : Fin n) ⟨min ((i : ℕ) - 1) (k - 1), by omega⟩,
          (M ⟨0, by omega⟩ i / M ⟨0, by omega⟩ r) * elimMatrix M hn (r : ℕ) r j := by
  rw [elimMatrix_eq_filter_sum M hn (by omega) i j]
  split_ifs with hi
  · have hemp : Finset.univ.filter (fun r : Fin n ↦ 2 ≤ (r : ℕ) ∧ (r : ℕ) < min (i : ℕ) k) =
        ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    rw [hemp, Finset.sum_empty, sub_zero]
  · congr 2
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Fin.le_def]
    omega

private theorem elimMatrix_succ_of_gt
    {M : Matrix (Fin n) (Fin n) (FractionRing R)} (hM : IsFriezeMatrix M) (hn : 2 ≤ n)
    {k : ℕ} (hk : 2 ≤ k) {i : Fin n} (hki : k < (i : ℕ)) (j : Fin n) :
    elimMatrix M hn (k + 1) i j =
      elimMatrix M hn 2 i j -
        (M ⟨0, by omega⟩ i / M ⟨0, by omega⟩ ⟨k, by omega⟩) *
          elimMatrix M hn 2 ⟨k, by omega⟩ j := by
  let p : Fin n := ⟨k, by omega⟩
  have h0p : M ⟨0, by omega⟩ p ≠ 0 := hM.ne_zero_of_ne (by simp [p, Fin.ext_iff]; omega)
  rw [elimMatrix_of_three_le M hn (by omega), dite_eq_left (by omega)]
  change elimMatrix M hn k i j - (M ⟨0, by omega⟩ i / M ⟨0, by omega⟩ p) * elimMatrix M hn k p j = _
  rw [elimMatrix_eq_filter_sum M hn hk i j, elimMatrix_eq_filter_sum M hn hk p j]
  have hfilt :
      Finset.univ.filter (fun r : Fin n ↦ 2 ≤ (r : ℕ) ∧ (r : ℕ) < min (i : ℕ) k) =
        Finset.univ.filter (fun r : Fin n ↦ 2 ≤ (r : ℕ) ∧ (r : ℕ) < min (p : ℕ) k) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, p]; omega
  rw [hfilt, mul_sub, Finset.mul_sum]
  have hsum_eq :
      (∑ x ∈ Finset.univ.filter (fun r : Fin n ↦ 2 ≤ (r : ℕ) ∧ (r : ℕ) < min (p : ℕ) k),
        (M ⟨0, by omega⟩ i / M ⟨0, by omega⟩ p) *
          ((M ⟨0, by omega⟩ p / M ⟨0, by omega⟩ x) * elimMatrix M hn (x : ℕ) x j)) =
      ∑ x ∈ Finset.univ.filter (fun r : Fin n ↦ 2 ≤ (r : ℕ) ∧ (r : ℕ) < min (p : ℕ) k),
        (M ⟨0, by omega⟩ i / M ⟨0, by omega⟩ x) * elimMatrix M hn (x : ℕ) x j := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_assoc]; congr 1; field_simp [h0p]
  rw [hsum_eq]; ring

private theorem elimMatrix_eq_of_lt_step
    (M : Matrix (Fin n) (Fin n) (FractionRing R)) (hn : 2 ≤ n) {m k : ℕ}
    (hm2 : 2 ≤ m) (hmk : m ≤ k) {i : Fin n} (hi : (i : ℕ) ≤ m) (j : Fin n) :
    elimMatrix M hn k i j = elimMatrix M hn m i j := by
  induction k, hmk using Nat.le_induction with
  | base => rfl
  | succ k hmk ih =>
      rw [elimMatrix_of_three_le M hn (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [dite_eq_right (by omega), ih]

/-- First two rows of `elimMatrix M hn k` agree with `elimMatrix M hn 2` for `3 ≤ k`. -/
theorem elimMatrix_eq_two_of_lt
    (M : Matrix (Fin n) (Fin n) (FractionRing R)) (hn : 2 ≤ n)
    {k : ℕ} (hk3 : 3 ≤ k) {i : Fin n} (hi : (i : ℕ) < 2) (j : Fin n) :
    elimMatrix M hn k i j = elimMatrix M hn 2 i j :=
  elimMatrix_eq_of_lt_step M hn (le_refl 2) (by omega) (by omega) j

private theorem elimMatrix_zero_below_diag_aux
    {M : Matrix (Fin n) (Fin n) (FractionRing R)} (hM : IsFriezeMatrix M) (hn : 2 ≤ n) :
    ∀ k : ℕ, 2 ≤ k → ∀ i j : Fin n, 2 ≤ (i : ℕ) → (j : ℕ) < min (i : ℕ) k →
      elimMatrix M hn k i j = 0 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
      intro i j _ hj
      exact hM.elimMatrix_two_eq_zero hn (by omega) (Fin.lt_def.mpr (by omega))
  | succ k hk ih =>
      intro i j hi hj
      rcases lt_or_eq_of_le (show (j : ℕ) ≤ k by omega) with hjk | hj_eq
      · rw [elimMatrix_of_three_le M hn (by omega)]
        simp only [Nat.add_sub_cancel]
        split_ifs with hki
        · rw [ih i j hi (by omega), ih ⟨k, by omega⟩ j (by simp [hk]) (by simp; omega)]; ring
        · exact ih i j hi (by omega)
      · have hki : k < (i : ℕ) := by omega
        let p : Fin n := ⟨k, by omega⟩
        have hjp : j = p := Fin.ext hj_eq
        rw [hjp]
        rw [elimMatrix_succ_of_gt hM hn hk hki p]
        change elimMatrix M hn 2 i p -
            (M ⟨0, by omega⟩ i / M ⟨0, by omega⟩ p) * elimMatrix M hn 2 p p = 0
        rw [elimMatrix_two_apply, ite_eq_right (by omega),
          elimMatrix_two_apply, ite_eq_right (by simp [p]; omega)]
        have h01 : M ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 := hM.ne_zero_of_ne (by simp)
        have h0p : M ⟨0, by omega⟩ p ≠ 0 := hM.ne_zero_of_ne (by simp [p, Fin.ext_iff]; omega)
        have hptol := hM.ptolemy (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (k := p) (l := i)
          (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega)) (Fin.le_def.mpr hki.le)
        rw [hM.diag_zero p, hM.symm_apply i p]
        field_simp [h01, h0p]
        linear_combination -M ⟨0, by omega⟩ p * hptol

/-- Subdiagonal entries of `elimMatrix M hn k` in the first `k` columns vanish (`3 ≤ k`). -/
theorem IsFriezeMatrix.elimMatrix_eq_zero_of_le_min
    {M : Matrix (Fin n) (Fin n) (FractionRing R)} (hM : IsFriezeMatrix M) (hn : 2 ≤ n)
    {k : ℕ} (hk3 : 3 ≤ k) {i j : Fin n} (hi : 2 ≤ (i : ℕ))
    (hj : (j : ℕ) < min (i : ℕ) k) :
    elimMatrix M hn k i j = 0 :=
  elimMatrix_zero_below_diag_aux hM hn k (by omega) i j hi hj

/-- Upper-triangular entries of `elimMatrix M hn k` in rows `2 ≤ i ≤ k` match
`triangulatedForm M hn`. -/
theorem IsFriezeMatrix.elimMatrix_eq_triangulated_of_le
    {M : Matrix (Fin n) (Fin n) (FractionRing R)} (hM : IsFriezeMatrix M) (hn : 2 ≤ n)
    {k : ℕ} {i j : Fin n} (hi : 2 ≤ (i : ℕ)) (hik : (i : ℕ) ≤ k) (hij : i ≤ j) :
    elimMatrix M hn k i j =
      (-2 * M ⟨0, by omega⟩ j / M ⟨0, by omega⟩ ⟨(i : ℕ) - 1, by omega⟩) *
        M ⟨(i : ℕ) - 1, by omega⟩ i := by
  rw [elimMatrix_eq_of_lt_step M hn hi hik (le_refl _) j]
  have h01 : M ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 := hM.ne_zero_of_ne (by simp)
  rcases eq_or_lt_of_le hi with hi2 | hi3
  · have hi_eq : (i : ℕ) = 2 := hi2.symm
    have hp_eq : (⟨(i : ℕ) - 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext (by simp [hi_eq])
    rw [hp_eq, hi_eq, elimMatrix_two_apply, ite_eq_right (by omega)]
    have hptol := hM.ptolemy (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (k := i) (l := j)
      (Fin.mk_le_mk.mpr (by omega)) (Fin.le_def.mpr (by simp [hi_eq])) hij
    field_simp [h01]
    linear_combination -hptol
  · let m : ℕ := (i : ℕ) - 1
    let p : Fin n := ⟨m, by omega⟩
    have hpi : m < (i : ℕ) := by omega
    rw [show elimMatrix M hn (i : ℕ) i j = elimMatrix M hn (m + 1) i j by congr 1; omega,
      elimMatrix_succ_of_gt hM hn (by omega) hpi j]
    change elimMatrix M hn 2 i j -
        (M ⟨0, by omega⟩ i / M ⟨0, by omega⟩ p) * elimMatrix M hn 2 p j =
      (-2 * M ⟨0, by omega⟩ j / M ⟨0, by omega⟩ p) * M p i
    rw [elimMatrix_two_apply, ite_eq_right (by omega),
      elimMatrix_two_apply, ite_eq_right (by simp [p]; omega)]
    have h0p : M ⟨0, by omega⟩ p ≠ 0 := hM.ne_zero_of_ne (by simp [p, Fin.ext_iff]; omega)
    have hptol1 := hM.ptolemy (i := ⟨0, by omega⟩) (j := p) (k := i) (l := j)
      (Fin.mk_le_mk.mpr (by omega)) (Fin.le_def.mpr hpi.le) hij
    have hptol2 := hM.ptolemy (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (k := p) (l := i)
      (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega)) (Fin.le_def.mpr hpi.le)
    field_simp [h01, h0p]
    linear_combination -M ⟨0, by omega⟩ ⟨1, by omega⟩ * hptol1 - M ⟨0, by omega⟩ j * hptol2

/-- Remaining entries of `elimMatrix M hn k` (`k < i`, `3 ≤ k ≤ n`) expand as a sum over rows
`2 ≤ r ≤ k - 1`. -/
theorem elimMatrix_eq_sum_of_gt
    (M : Matrix (Fin n) (Fin n) (FractionRing R)) (hn : 2 ≤ n)
    {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) {i : Fin n} (hik : k < (i : ℕ)) (j : Fin n) :
    elimMatrix M hn k i j = elimMatrix M hn 2 i j -
      ∑ r ∈ Finset.Icc (⟨2, by omega⟩ : Fin n) ⟨k - 1, by omega⟩,
        (M ⟨0, by omega⟩ i / M ⟨0, by omega⟩ r) * elimMatrix M hn (r : ℕ) r j := by
  rw [elimMatrix_eq_sum M hn hk3 hkn i j, ite_eq_right (by omega)]
  have hmin : (⟨min ((i : ℕ) - 1) (k - 1), by omega⟩ : Fin n) = ⟨k - 1, by omega⟩ :=
    Fin.ext (by simp; omega)
  rw [hmin]

/-- Bundled four-part entry characterization of the auxiliary elimination matrices `M_k`
(`3 ≤ k ≤ n`). -/
theorem IsFriezeMatrix.elimMatrix_lemma_mk
    {M : Matrix (Fin n) (Fin n) (FractionRing R)} (hM : IsFriezeMatrix M) (hn : 2 ≤ n)
    {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) (i j : Fin n) :
    ((i : ℕ) < 2 → elimMatrix M hn k i j = elimMatrix M hn 2 i j) ∧
    (2 ≤ (i : ℕ) → (j : ℕ) < min (i : ℕ) k → elimMatrix M hn k i j = 0) ∧
    (2 ≤ (i : ℕ) → (i : ℕ) ≤ k → i ≤ j →
      elimMatrix M hn k i j =
        (-2 * M ⟨0, by omega⟩ j / M ⟨0, by omega⟩ ⟨(i : ℕ) - 1, by omega⟩) *
          M ⟨(i : ℕ) - 1, by omega⟩ i) ∧
    (k < (i : ℕ) → k ≤ (j : ℕ) →
      elimMatrix M hn k i j = elimMatrix M hn 2 i j -
        ∑ r ∈ Finset.Icc (⟨2, by omega⟩ : Fin n) ⟨k - 1, by omega⟩,
          (M ⟨0, by omega⟩ i / M ⟨0, by omega⟩ r) * elimMatrix M hn (r : ℕ) r j) :=
  ⟨fun hi ↦ elimMatrix_eq_two_of_lt M hn hk3 hi j,
   fun hi hj ↦ hM.elimMatrix_eq_zero_of_le_min hn hk3 hi hj,
   fun hi hik hij ↦ hM.elimMatrix_eq_triangulated_of_le hn hi hik hij,
   fun hik _ ↦ elimMatrix_eq_sum_of_gt M hn hk3 hkn hik j⟩

/-- At step `n - 1`, the elimination matrix `elimMatrix M hn (n - 1)` coincides with
`triangulatedForm M hn`. -/
theorem IsFriezeMatrix.elimMatrix_pred_eq_triangulatedForm
    {M : Matrix (Fin n) (Fin n) (FractionRing R)} (hM : IsFriezeMatrix M) (hn : 2 ≤ n) :
    elimMatrix M hn (n - 1) = triangulatedForm M hn := by
  ext i j
  rcases eq_or_lt_of_le hn with rfl | hn3
  · change elimMatrix M hn 1 i j = triangulatedForm M hn i j
    have hi2 : (i : ℕ) < 2 := i.2
    rw [elimMatrix_one_apply, ite_eq_left hi2, elimMatrix_zero_apply]
    rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
    · simp [hi0]
    · simp [show (i : ℕ) = 1 by omega]
  · by_cases hi2 : (i : ℕ) < 2
    · rw [elimMatrix_eq_of_lt_step M hn (le_refl 2) (by omega) (by omega) j,
        elimMatrix_two_apply, ite_eq_left hi2, elimMatrix_zero_apply]
      rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
      · simp [hi0]
      · simp [show (i : ℕ) = 1 by omega]
    · have hi_ge : 2 ≤ (i : ℕ) := by omega
      rcases lt_or_ge j i with hji | hij
      · rw [elimMatrix_zero_below_diag_aux hM hn (n - 1) (by omega) i j hi_ge
          (by have : (j : ℕ) < (i : ℕ) := hji; omega), triangulatedForm_of_lt M hn hi_ge hji]
      · rw [hM.elimMatrix_eq_triangulated_of_le hn hi_ge (by omega) hij,
          triangulatedForm_of_le M hn hi_ge hij]

end FractionRing

/-! ### Row Equivalence and Determinant of `T_M` -/

private theorem rowEquivalent_batch_elim_list {S : Type*} [CommRing S] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) S) (p : Fin n) (c : Fin n → S) :
    ∀ L : List (Fin n), L.Nodup → p ∉ L →
      let B_L : Matrix (Fin n) (Fin n) S :=
        fun i j ↦ B i j + (if i ∈ L then c i else 0) * B p j
      Matrix.RowEquivalent B B_L ∧ B_L.det = B.det := by
  intro L hnodup hp
  induction L with
  | nil =>
      have hnil :
          (fun i j ↦ B i j + (if i ∈ ([] : List (Fin n)) then c i else 0) * B p j) = B := by
        ext i j; simp
      refine ⟨?_, congr_arg Matrix.det hnil⟩
      rw [hnil]; exact Matrix.RowEquivalent.refl B
  | cons r rs ih =>
      rw [List.nodup_cons] at hnodup
      rw [List.mem_cons, not_or] at hp
      rcases ih hnodup.2 hp.2 with ⟨hreq, hdet⟩
      let B_rs : Matrix (Fin n) (Fin n) S :=
        fun i j ↦ B i j + (if i ∈ rs then c i else 0) * B p j
      have hrp : r ≠ p := Ne.symm hp.1
      have hstep : Matrix.transvection r p (c r) * B_rs =
          fun i j ↦ B i j + (if i ∈ r :: rs then c i else 0) * B p j := by
        ext i j
        by_cases hir : i = r
        · subst hir; rw [Matrix.transvection_mul_apply_same]; simp [B_rs, hnodup.1, hp.2]
        · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hir]; simp [B_rs, hir]
      refine ⟨hreq.trans (hstep ▸ Matrix.rowEquivalent_transvection B_rs r p hrp (c r)), ?_⟩
      rw [← hstep, Matrix.det_mul, Matrix.det_transvection_of_ne r p hrp, one_mul, hdet]

private theorem rowEquivalent_batch_elim {S : Type*} [CommRing S] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) S) (p : Fin n) (c : Fin n → S) (hcp : c p = 0) :
    let B' : Matrix (Fin n) (Fin n) S := fun i j ↦ B i j + c i * B p j
    Matrix.RowEquivalent B B' ∧ B'.det = B.det := by
  let L := (List.finRange n).erase p
  rcases rowEquivalent_batch_elim_list B p c L ((List.nodup_finRange n).erase p)
    ((List.nodup_finRange n).not_mem_erase) with ⟨hreq, hdet⟩
  have hB' : (fun i j ↦ B i j + (if i ∈ L then c i else 0) * B p j) =
      fun i j ↦ B i j + c i * B p j := by
    ext i j
    by_cases hip : i = p
    · subst hip; simp [L, hcp]
    · simp [L, List.mem_erase_of_ne hip]
  rw [hB'] at hreq hdet
  exact ⟨hreq, hdet⟩

private theorem elimMatrix_step_rowEquivalent {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (FractionRing R)) (hn : 2 ≤ n) (k : ℕ)
    (p : Fin n) (c : Fin n → FractionRing R) (hcp : c p = 0)
    (heq : ∀ i j, elimMatrix M hn k i j + c i * elimMatrix M hn k p j =
      elimMatrix M hn (k + 1) i j) :
    Matrix.RowEquivalent (elimMatrix M hn k) (elimMatrix M hn (k + 1)) ∧
      (elimMatrix M hn (k + 1)).det = (elimMatrix M hn k).det := by
  have hmat : (fun i j ↦ elimMatrix M hn k i j + c i * elimMatrix M hn k p j) =
      elimMatrix M hn (k + 1) := funext fun i ↦ funext (heq i)
  have h := rowEquivalent_batch_elim (elimMatrix M hn k) p c hcp
  rw [hmat] at h
  exact h

private theorem elimMatrix_rowEquivalent_and_det {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (FractionRing R)) (hn : 2 ≤ n) :
    ∀ k : ℕ, Matrix.RowEquivalent M (elimMatrix M hn k) ∧ (elimMatrix M hn k).det = -M.det := by
  intro k
  induction k with
  | zero =>
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have hswap : elimMatrix M hn 0 = Matrix.swap (FractionRing R) i0 i1 * M := by
        ext i j; rw [elimMatrix_zero_apply]
        rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
        · rw [show i = i0 from Fin.ext hi0, Matrix.swap_mul_apply_left]; simp [i0, i1]
        · rcases eq_or_ne (i : ℕ) 1 with hi1 | hi1
          · rw [show i = i1 from Fin.ext hi1, Matrix.swap_mul_apply_right]; simp [i0, i1]
          · rw [Matrix.swap_mul_of_ne (fun h ↦ hi0 (congr_arg Fin.val h))
              (fun h ↦ hi1 (congr_arg Fin.val h))]; simp [hi0, hi1]
      rw [hswap]
      refine ⟨Matrix.rowEquivalent_swap M i0 i1, ?_⟩
      have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      rw [Matrix.det_mul, Matrix.swap, Matrix.det_permutation, Equiv.Perm.sign_swap hne]; simp
  | succ k ih =>
      rcases k with _ | _ | m
      · obtain ⟨hreq, hdet⟩ := elimMatrix_step_rowEquivalent M hn 0 ⟨0, by omega⟩
          (fun i ↦ if (i : ℕ) < 2 then 0 else -(M ⟨0, by omega⟩ i / M ⟨0, by omega⟩ ⟨1, by omega⟩))
          (by simp) fun i j ↦ by
            rw [elimMatrix_one_apply]
            by_cases hi2 : (i : ℕ) < 2
            · rw [ite_eq_left hi2, zero_mul, add_zero, ite_eq_left hi2]
            · rw [ite_eq_right hi2, ite_eq_right hi2, elimMatrix_zero_apply, elimMatrix_zero_apply]
              have hi0 : (i : ℕ) ≠ 0 := by omega
              have hi1 : (i : ℕ) ≠ 1 := by omega
              simp [hi0, hi1]; ring
        exact ⟨ih.1.trans hreq, hdet.trans ih.2⟩
      · obtain ⟨hreq, hdet⟩ := elimMatrix_step_rowEquivalent M hn 1 ⟨1, by omega⟩
          (fun i ↦ if (i : ℕ) < 2 then 0 else -(M ⟨1, by omega⟩ i / M ⟨0, by omega⟩ ⟨1, by omega⟩))
          (by simp) fun i j ↦ by
            rw [elimMatrix_two_apply]
            nth_rw 1 [elimMatrix_one_apply]
            by_cases hi2 : (i : ℕ) < 2
            · simp [hi2]
            · rw [ite_eq_right hi2, ite_eq_right hi2, ite_eq_right hi2,
                elimMatrix_one_apply, ite_eq_left (by simp), elimMatrix_zero_apply]
              simp; ring
        exact ⟨ih.1.trans hreq, hdet.trans ih.2⟩
      · by_cases hmn : m + 2 < n
        · let p : Fin n := ⟨m + 2, hmn⟩
          obtain ⟨hreq, hdet⟩ := elimMatrix_step_rowEquivalent M hn (m + 2) p
            (fun i ↦ if m + 3 ≤ (i : ℕ) then -(M ⟨0, by omega⟩ i / M ⟨0, by omega⟩ p) else 0)
            (by simp [p]) fun i j ↦ by
              rw [elimMatrix_add_three_apply]
              by_cases hki : m + 3 ≤ (i : ℕ)
              · rw [ite_eq_left hki, dite_eq_left hki]; ring
              · rw [ite_eq_right hki, dite_eq_right hki, zero_mul, add_zero]
          exact ⟨ih.1.trans hreq, hdet.trans ih.2⟩
        · have heq : elimMatrix M hn (m + 3) = elimMatrix M hn (m + 2) := by
            ext i j; rw [elimMatrix_add_three_apply, dite_eq_right (by omega)]
          rw [heq]; exact ih

section Proposition

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}

/-- For a frieze matrix `M`, `triangulatedForm M hn` is upper triangular. -/
theorem IsFriezeMatrix.triangulatedForm_blockTriangular
    {M : Matrix (Fin n) (Fin n) (FractionRing R)} (hM : IsFriezeMatrix M) (hn : 2 ≤ n) :
    (triangulatedForm M hn).BlockTriangular id := by
  intro i j hji
  have hjilt : (j : ℕ) < (i : ℕ) := hji
  rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
  · omega
  rcases eq_or_ne (i : ℕ) 1 with hi1 | hi1
  · rw [show j = ⟨0, by omega⟩ from Fin.ext (by simp; omega), triangulatedForm_one M hn hi1]
    exact hM.diag_zero _
  · exact triangulatedForm_of_lt M hn (by omega) hji

/-- Every frieze matrix `M` of size `n ≥ 2` is row-equivalent to `triangulatedForm M hn`. -/
theorem IsFriezeMatrix.rowEquivalent_triangulatedForm
    {M : Matrix (Fin n) (Fin n) (FractionRing R)} (hM : IsFriezeMatrix M) (hn : 2 ≤ n) :
    Matrix.RowEquivalent M (triangulatedForm M hn) := by
  rw [← hM.elimMatrix_pred_eq_triangulatedForm hn]
  exact (elimMatrix_rowEquivalent_and_det M hn (n - 1)).1

/-- The determinant of `triangulatedForm M hn` is `-M.det` for any frieze matrix `M` (`n ≥ 2`). -/
theorem IsFriezeMatrix.det_triangulatedForm
    {M : Matrix (Fin n) (Fin n) (FractionRing R)} (hM : IsFriezeMatrix M) (hn : 2 ≤ n) :
    (triangulatedForm M hn).det = -M.det := by
  rw [← hM.elimMatrix_pred_eq_triangulatedForm hn]
  exact (elimMatrix_rowEquivalent_and_det M hn (n - 1)).2

/-- Combined specification of `triangulatedForm M hn`: upper triangularity, elementary row
equivalence with `M`, and `det (triangulatedForm M hn) = -M.det`. -/
theorem IsFriezeMatrix.triangulatedForm_spec
    {M : Matrix (Fin n) (Fin n) (FractionRing R)} (hM : IsFriezeMatrix M) (hn : 2 ≤ n) :
    (triangulatedForm M hn).BlockTriangular id ∧
      Matrix.RowEquivalent M (triangulatedForm M hn) ∧
      (triangulatedForm M hn).det = -M.det :=
  ⟨hM.triangulatedForm_blockTriangular hn, hM.rowEquivalent_triangulatedForm hn,
    hM.det_triangulatedForm hn⟩

end Proposition

end Papers.arxiv_2207_04120
