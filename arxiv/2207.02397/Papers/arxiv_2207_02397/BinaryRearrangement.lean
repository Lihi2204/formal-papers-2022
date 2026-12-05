module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahim Rahim, Nicholas J. Cavenagh,
   "Row-column factorial designs with strength at least 2", arXiv:2207.02397,
   https://arxiv.org/abs/2207.02397, DOI: https://doi.org/10.1016/j.laa.2023.02.018. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.OrthogonalArray.Hadamard
public import Papers.arxiv_2207_02397.Abelian
public import Papers.arxiv_2207_02397.Closure

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Non-Abelian Column-Rearrangement Constructions and Binary Doubling

Section 5 non-abelian column-rearrangement constructions (`I_7(12, 32, 2, 2)`, Example 3,
coset cyclic shifts, Sylvester / Plotkin doubling, and $I_{k + \alpha}(2^\alpha b, 2^k, 2, 2)$)
for `arXiv:2207.02397`, under standard Lean axioms.

## Main declarations

Under `namespace Papers.arxiv_2207_02397`:
- `RowColFactorialDesign.vecAppend`, `isStrengthOA_two_vecAppend_of_antipodal`,
  `isStrengthOA_two_of_finset_vecAppend_two`, `existsOA_of_finset_vecAppend_two`.
- `exists_rearrangeCols_four_isStrengthOA_two`, `RowColFactorialDesign.example3W`,
  `RowColFactorialDesign.example3X`, `RowColFactorialDesign.example3Y`,
  `RowColFactorialDesign.example3Z`, `linearIndependent_example3`,
  `RowColFactorialDesign.example3H`, `RowColFactorialDesign.example3HPrime`,
  `exists_rearrangeCols_example3`.
- `exists_rearrangeCols_isRCFD_of_four_blocks`, `existsRCFD_of_four_blocks`,
  `RowColFactorialDesign.tableOA12`, `isStrengthOA_tableOA12`,
  `existsRCFD_seven_twelve_thirtyTwo_two_two`.
- `exists_rearrangeCols_two_pow_isStrengthOA_two`,
  `existsRCFD_of_oa_two_and_suffix_oa`, `existsRCFD_symm_of_oa_two_and_suffix_oa`.
- `RowColFactorialDesign.oaDouble`, `isStrengthOA_two_oaDouble`,
  `isStrengthOA_suffix_oaDouble`, `exists_oa_two_and_suffix_oa_of_existsHadamardMatrix`,
  `existsRCFD_of_existsHadamardMatrix_four_mul`,
  `existsRCFD_symm_of_existsHadamardMatrix_four_mul`.

## Source correspondence

`main.tex` (`lines 908–1245`):
- Vector concatenation & Lemma 13 (, `lines 910–927`):
  `RowColFactorialDesign.vecAppend`, `isStrengthOA_two_vecAppend_of_antipodal`,
  `isStrengthOA_two_of_finset_vecAppend_two`, `existsOA_of_finset_vecAppend_two`.
- Lemma 14 (`lines 932–1008`) & Example 3 (`lines 1010–1047`):
  `exists_rearrangeCols_four_isStrengthOA_two`, `RowColFactorialDesign.example3W`,
  `RowColFactorialDesign.example3X`, `RowColFactorialDesign.example3Y`,
  `RowColFactorialDesign.example3Z`, `linearIndependent_example3`,
  `RowColFactorialDesign.example3H`, `RowColFactorialDesign.example3HPrime`,
  `exists_rearrangeCols_example3`.
- Corollary 7 (, `lines 1049–1067`):
  `exists_rearrangeCols_isRCFD_of_four_blocks`, `existsRCFD_of_four_blocks`.
- Corollary 8 (, `lines 1069–1104`, Table ):
  `RowColFactorialDesign.tableOA12`, `isStrengthOA_tableOA12`,
  `existsRCFD_seven_twelve_thirtyTwo_two_two`.
- Lemma 15 (`lines 1113–1159`): `exists_rearrangeCols_two_pow_isStrengthOA_two`.
- Corollary 9 (, `lines 1163–1197`):
  `existsRCFD_of_oa_two_and_suffix_oa`, `existsRCFD_symm_of_oa_two_and_suffix_oa`.
- Lemma 16 (`lines 1201–1229`): `RowColFactorialDesign.oaDouble`,
  `isStrengthOA_two_oaDouble`, `isStrengthOA_suffix_oaDouble`,
  `exists_oa_two_and_suffix_oa_of_existsHadamardMatrix`.
- Theorem 7 (, `lines 1238–1245`):
  `existsRCFD_of_existsHadamardMatrix_four_mul`,
  `existsRCFD_symm_of_existsHadamardMatrix_four_mul`.

## Formalization Notes

None (all theorem statements hold as stated). Minor proof typos in `main.tex`
(`lines 1006, 1140, 1177, 1212, 1228`): `line 1006` writes `[K_0 | ... | K_\alpha]` instead
of `[K_0 | ... | K_{\alpha - 1}]`; `line 1140` writes `K` for `K_0`; `line 1177` writes
$I_{k+\alpha}(2^\alpha b, k, 2, 2)$ for $I_{k+\alpha}(2^\alpha b, 2^k, 2, 2)$; and `lines 1212,
1228` overstate full-array strength `\alpha` / `\alpha + 1` where strength `2` on all columns
together with strength `\alpha` / `\alpha + 1` on the final suffix columns is used and proved.
-/

public section

namespace Papers.arxiv_2207_02397

open OrthogonalArray Matrix RowColFactorialDesign

/-! ### Vector concatenation `vecAppend` -/

namespace RowColFactorialDesign

/-- Concatenation `a ⊕ b` of `a : Fin r → α` and `b : Fin s → α` into `Fin (r + s) → α`. -/
def vecAppend {α : Type*} {r s : ℕ} (a : Fin r → α) (b : Fin s → α) : Fin (r + s) → α :=
  Fin.append a b

lemma vecAppend_def {α : Type*} {r s : ℕ} (a : Fin r → α) (b : Fin s → α) :
    vecAppend a b = Fin.append a b := by rfl

@[grind =] lemma vecAppend_castAdd {α : Type*} {r s : ℕ} (a : Fin r → α) (b : Fin s → α)
    (i : Fin r) : vecAppend a b (Fin.castAdd s i) = a i := by rw [vecAppend_def, Fin.append_left]

@[grind =] lemma vecAppend_natAdd {α : Type*} {r s : ℕ} (a : Fin r → α) (b : Fin s → α)
    (j : Fin s) : vecAppend a b (Fin.natAdd r j) = b j := by rw [vecAppend_def, Fin.append_right]

@[simp, grind =] lemma vecAppend_apply {α : Type*} {r s : ℕ} (a : Fin r → α) (b : Fin s → α)
    (c : Fin (r + s)) :
    vecAppend a b c = if hc : c.val < r then a ⟨c.val, hc⟩ else b ⟨c.val - r, by omega⟩ := by
  by_cases hc : c.val < r
  · rw [show c = Fin.castAdd s ⟨c.val, hc⟩ from Fin.ext rfl, vecAppend_castAdd]; simp [hc]
  · rw [show c = Fin.natAdd r ⟨c.val - r, by omega⟩ from Fin.ext (by dsimp; omega),
      vecAppend_natAdd]; simp

/-- Coordinatewise addition commutes with `vecAppend`. -/
@[simp] theorem vecAppend_add {α : Type*} [Add α] {r s : ℕ}
    (a₁ a₂ : Fin r → α) (b₁ b₂ : Fin s → α) :
    vecAppend (a₁ + a₂) (b₁ + b₂) = vecAppend a₁ b₁ + vecAppend a₂ b₂ := by
  ext c; by_cases hc : c.val < r <;> simp [vecAppend_apply, hc]

/-- Concatenating two zero vectors yields the zero vector. -/
@[simp] theorem vecAppend_zero {α : Type*} [Zero α] {r s : ℕ} :
    vecAppend (0 : Fin r → α) (0 : Fin s → α) = 0 := by
  ext c; by_cases hc : c.val < r <;> simp [vecAppend_apply, hc]

/-- Injectivity of `vecAppend` in both arguments. -/
theorem vecAppend_inj {α : Type*} {r s : ℕ} {a₁ a₂ : Fin r → α} {b₁ b₂ : Fin s → α} :
    vecAppend a₁ b₁ = vecAppend a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨funext fun i ↦ by simpa using congrFun h (Fin.castAdd s i),
    funext fun j ↦ by simpa using congrFun h (Fin.natAdd r j)⟩, fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ rfl⟩

/-- Every `x : Fin (r + s) → α` is `vecAppend` of its prefix and suffix. -/
theorem vecAppend_eta {α : Type*} {r s : ℕ} (x : Fin (r + s) → α) :
    vecAppend (fun i ↦ x (Fin.castAdd s i)) (fun j ↦ x (Fin.natAdd r j)) = x := by
  ext c; by_cases hc : c.val < r
  · simp [vecAppend_apply, hc]
  · simp only [vecAppend_apply, hc, ↓reduceDIte]; congr 1; ext; dsimp; omega

end RowColFactorialDesign

/-! ### Antipodal suffix criterion for binary strength-`2` orthogonal arrays -/

private lemma zmod2_cases (a b : ZMod 2) : a = b ∨ a = b + 1 := by revert a b; decide
private lemma zmod2_add_one_self (a : ZMod 2) : a + 1 + 1 = a := by revert a; decide
private lemma vec_zmod2_add_self {n : ℕ} (v : Fin n → ZMod 2) : v + v = 0 :=
  funext fun i ↦ (by generalize v i = x; revert x; decide : v i + v i = 0)

private lemma isOA2_of_lt {N k : ℕ} {M : Fin N → Fin k → ZMod 2} (hN : 0 < N) (hk : 2 ≤ k)
    (hpair : ∀ c₁ c₂ : Fin k, c₁ < c₂ → ∀ s₁ s₂ : ZMod 2,
      (Finset.univ.filter (fun i : Fin N ↦ M i c₁ = s₁ ∧ M i c₂ = s₂)).card * 4 = N) :
    IsStrengthOA 2 M := by
  refine isStrengthOA_iff.mpr ⟨by simpa using hN, by simp, by simpa using hk, fun e w ↦ ?_⟩
  rw [subtupleFiberCount_eq_card_filter, ZMod.card 2, Fintype.card_fin,
    show (Finset.univ.filter (fun i : Fin N ↦ ∀ j : Fin 2, M i (e j) = w j)).card =
      (Finset.univ.filter (fun i : Fin N ↦ M i (e 0) = w 0 ∧ M i (e 1) = w 1)).card from
      congrArg Finset.card (by ext i; simp [Fin.forall_fin_two]), show (2 ^ 2 : ℕ) = 4 by decide]
  rcases lt_or_gt_of_ne (e.injective.ne (by decide : (0 : Fin 2) ≠ 1)) with h | h
  · exact hpair (e 0) (e 1) h (w 0) (w 1)
  · rw [show (Finset.univ.filter (fun i : Fin N ↦ M i (e 0) = w 0 ∧ M i (e 1) = w 1)).card =
      (Finset.univ.filter (fun i : Fin N ↦ M i (e 1) = w 1 ∧ M i (e 0) = w 0)).card from
      congrArg Finset.card (by ext i; simp [and_comm])]
    exact hpair (e 1) (e 0) h (w 1) (w 0)

private lemma card_vec_coord_eq {n : ℕ} (hn : 1 ≤ n) (i₀ : Fin n) (s : ZMod 2) :
    Nat.card {v : Fin n → ZMod 2 // v i₀ = s} * 2 = 2 ^ n := by
  classical
  have h := ((isStrengthOA_fullFactorialArray (Fin n) (ZMod 2)).mono
    (by simpa using hn)).card_filter_col_mul_eq i₀ s
  simp only [ZMod.card 2, Fintype.card_fun, Fintype.card_fin] at h
  rwa [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma card_vec_pair_eq {n : ℕ} (hn : 2 ≤ n) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂)
    (s₁ s₂ : ZMod 2) : Nat.card {v : Fin n → ZMod 2 // v i₁ = s₁ ∧ v i₂ = s₂} * 4 = 2 ^ n := by
  classical
  have h := ((isStrengthOA_fullFactorialArray (Fin n) (ZMod 2)).mono
    (by simpa using hn)).card_filter_pair_mul_eq hne s₁ s₂
  simp only [ZMod.card 2, Fintype.card_fun, Fintype.card_fin] at h
  rwa [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma card_fiber_comp_eq {A B : Type*} [Finite A] [Finite B] (u : A → B)
    (P : B → Prop) {d : ℕ} (hf : ∀ b, P b → Nat.card {a // u a = b} = d) :
    Nat.card {a // P (u a)} = Nat.card {b // P b} * d := by
  classical
  have := Fintype.ofFinite A; have := Fintype.ofFinite B
  rw [Nat.card_congr (⟨fun ⟨a, ha⟩ ↦ ⟨⟨u a, ha⟩, ⟨a, rfl⟩⟩,
      fun ⟨⟨_, hb⟩, ⟨a, ha⟩⟩ ↦ ⟨a, ha ▸ hb⟩, fun ⟨_, _⟩ ↦ rfl,
      fun ⟨⟨_, _⟩, ⟨_, ha⟩⟩ ↦ by cases ha; rfl⟩ : _ ≃ (b : {b // P b}) × {a // u a = b.1}),
    Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card]
  simp [fun b : {b // P b} ↦ Nat.card_eq_fintype_card.symm.trans (hf b.1 b.2)]

private lemma card_filter_vec_antipodal {k : ℕ} {α : Type*} (u : (Fin k → ZMod 2) → α)
    (hu : ∀ v, u (v + 1) = u v) (P : α → Prop) (i₀ : Fin k) (b₁ : ZMod 2) :
    Nat.card {v : Fin k → ZMod 2 // v i₀ = b₁ ∧ P (u v)} * 2 = Nat.card {v // P (u v)} := by
  classical
  have heq2 : ∀ v : Fin k → ZMod 2, v + 1 + 1 = v := fun v ↦ funext fun c ↦ zmod2_add_one_self _
  have hne : b₁ + 1 ≠ b₁ := by revert b₁; decide
  have h1 := Nat.card_congr (⟨fun ⟨v, hv⟩ ↦ ⟨v + 1, congrArg (· + 1) hv.1, hu v ▸ hv.2⟩,
    fun ⟨v, hv⟩ ↦ ⟨v + 1, (congrArg (· + 1) hv.1).trans (zmod2_add_one_self b₁), hu v ▸ hv.2⟩,
    fun ⟨v, _⟩ ↦ Subtype.ext (heq2 v), fun ⟨v, _⟩ ↦ Subtype.ext (heq2 v)⟩ :
    {v : Fin k → ZMod 2 // v i₀ = b₁ ∧ P (u v)} ≃
      {v : Fin k → ZMod 2 // v i₀ = b₁ + 1 ∧ P (u v)})
  have h2 := Nat.card_congr (⟨Sum.elim (fun ⟨v, h⟩ ↦ ⟨v, h.2⟩) (fun ⟨v, h⟩ ↦ ⟨v, h.2⟩),
    fun ⟨v, hv⟩ ↦ if hx : v i₀ = b₁ then Sum.inl ⟨v, hx, hv⟩
      else Sum.inr ⟨v, (zmod2_cases (v i₀) b₁).resolve_left hx, hv⟩,
    fun z ↦ by
      rcases z with ⟨v, h⟩ | ⟨v, h⟩
      · simp [h.1]
      · have hne' : v i₀ ≠ b₁ := by rw [h.1]; exact hne
        simp [hne'],
    fun ⟨v, hv⟩ ↦ by by_cases hx : v i₀ = b₁ <;> simp [hx]⟩ :
    {v : Fin k → ZMod 2 // v i₀ = b₁ ∧ P (u v)} ⊕
      {v : Fin k → ZMod 2 // v i₀ = b₁ + 1 ∧ P (u v)} ≃ {v // P (u v)})
  rw [Nat.card_sum, ← h1] at h2; omega

/-- General $\alpha$-suffix antipodal criterion: if `α ≤ k`, `2 ≤ k`, and a suffix map
`u : (Fin k → ZMod 2) → Fin α → ZMod 2` has uniform fibers of size `2 ^ (k - α)` and satisfies
`u (v + 1) = u v`, then `v ↦ vecAppend v (u v)` is an `OA(2 ^ k, k + α, 2, 2)`. -/
theorem isStrengthOA_two_vecAppend_of_antipodal {k α : ℕ}
    (hαk : α ≤ k) (hk₂ : 2 ≤ k)
    {u : (Fin k → ZMod 2) → (Fin α → ZMod 2)}
    (hfiber : ∀ w : Fin α → ZMod 2, Nat.card {v : Fin k → ZMod 2 // u v = w} = 2 ^ (k - α))
    (hantipodal : ∀ v : Fin k → ZMod 2, u (v + 1) = u v) :
    IsStrengthOA 2 (fun v : Fin k → ZMod 2 ↦ vecAppend v (u v)) := by
  classical
  let M : (Fin k → ZMod 2) → Fin (k + α) → ZMod 2 := fun v ↦ vecAppend v (u v)
  have hpow : 2 ^ α * 2 ^ (k - α) = 2 ^ k := by rw [← pow_add, Nat.add_sub_of_le hαk]
  have hmix (i₀ : Fin k) (j₀ : Fin α) (b₁ b₂ : ZMod 2) :
      Nat.card {v : Fin k → ZMod 2 // v i₀ = b₁ ∧ u v j₀ = b₂} * 4 = 2 ^ k := by
    have hα₁ : 1 ≤ α := j₀.pos
    have h1 := card_filter_vec_antipodal u hantipodal (fun w ↦ w j₀ = b₂) i₀ b₁
    have h2 := card_fiber_comp_eq u (fun w ↦ w j₀ = b₂) (fun w _ ↦ hfiber w)
    calc Nat.card {v : Fin k → ZMod 2 // v i₀ = b₁ ∧ u v j₀ = b₂} * 4
        = (Nat.card {v : Fin k → ZMod 2 // v i₀ = b₁ ∧ u v j₀ = b₂} * 2) * 2 := by ring
      _ = (Nat.card {w : Fin α → ZMod 2 // w j₀ = b₂} * 2) * 2 ^ (k - α) := by rw [h1, h2]; ring
      _ = 2 ^ k := by rw [card_vec_coord_eq hα₁ j₀ b₂, hpow]
  refine isStrengthOA_iff.mpr ⟨by simp, by simp, by simp; omega, fun e w ↦ ?_⟩
  simp only [subtupleFiberCount_def, Fintype.card_fun, Fintype.card_fin, ZMod.card 2]
  rw [show (2 ^ 2 : ℕ) = 4 by decide,
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Fin.forall_fin_two)]
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  obtain ⟨x₁, hx₁⟩ := finSumFinEquiv.surjective (e 0)
  obtain ⟨x₂, hx₂⟩ := finSumFinEquiv.surjective (e 1)
  have hne' : x₁ ≠ x₂ := fun h ↦ hne (hx₁.symm.trans ((congrArg finSumFinEquiv h).trans hx₂))
  have rew (Q : (Fin k → ZMod 2) → Prop)
      (h : ∀ v, (M v (finSumFinEquiv x₁) = w 0 ∧ M v (finSumFinEquiv x₂) = w 1) ↔ Q v) :
      Nat.card {v : Fin k → ZMod 2 // M v (e 0) = w 0 ∧ M v (e 1) = w 1} = Nat.card {v // Q v} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ by rw [← hx₁, ← hx₂]; exact h v)
  rcases x₁ with i₁ | j₁ <;> rcases x₂ with i₂ | j₂
  · rw [rew (fun v ↦ v i₁ = w 0 ∧ v i₂ = w 1) (fun v ↦ by simp [M])]
    exact card_vec_pair_eq hk₂ (fun h ↦ hne' (congrArg Sum.inl h)) (w 0) (w 1)
  · rw [rew (fun v ↦ v i₁ = w 0 ∧ u v j₂ = w 1) (fun v ↦ by simp [M])]
    exact hmix i₁ j₂ (w 0) (w 1)
  · rw [rew (fun v ↦ v i₂ = w 1 ∧ u v j₁ = w 0) (fun v ↦ by simp [M, and_comm])]
    exact hmix i₂ j₁ (w 1) (w 0)
  · have hj : j₁ ≠ j₂ := fun h ↦ hne' (congrArg Sum.inr h)
    have hα₂ : 2 ≤ α := by
      by_contra hlt; exact hj (@Subsingleton.elim (Fin α) ⟨fun _ _ ↦ Fin.ext (by omega)⟩ j₁ j₂)
    rw [rew (fun v ↦ u v j₁ = w 0 ∧ u v j₂ = w 1) (fun v ↦ by simp [M]),
      card_fiber_comp_eq u (fun x ↦ x j₁ = w 0 ∧ x j₂ = w 1) (fun x _ ↦ hfiber x),
      mul_assoc, mul_comm (2 ^ (k - α)) 4, ← mul_assoc, card_vec_pair_eq hα₂ hj (w 0) (w 1),
      hpow]

/-- Lemma 13: set-based binary strength-`2` criterion for dimension
`k + 2`. -/
theorem isStrengthOA_two_of_finset_vecAppend_two {k : ℕ}
    {S : Finset (Fin (k + 2) → ZMod 2)} (hcard : S.card = 2 ^ k)
    (hexists : ∀ v : Fin k → ZMod 2, ∃ i j : ZMod 2, vecAppend v ![i, j] ∈ S)
    (hfiber : ∀ i j : ZMod 2,
      (S.filter (fun x ↦ ∃ v : Fin k → ZMod 2, x = vecAppend v ![i, j])).card = 2 ^ (k - 2))
    (hantipodal : ∀ (v : Fin k → ZMod 2) (i j : ZMod 2),
      vecAppend v ![i, j] ∈ S ↔ vecAppend (1 + v) ![i, j] ∈ S) :
    IsStrengthOA 2 (fun (x : S) (c : Fin (k + 2)) ↦ x.1 c) := by
  classical
  have hk₂ : 2 ≤ k := by
    have h4 : 4 ≤ S.card := by
      let f (p : ZMod 2 × ZMod 2) : S :=
        let hx := Finset.card_pos.mp (by rw [hfiber p.1 p.2]; exact pow_pos (by decide) _)
        ⟨hx.choose, (Finset.mem_filter.mp hx.choose_spec).1⟩
      have hinj : Function.Injective f := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h ↦ by
        obtain ⟨_, v₁, h₁⟩ := Finset.mem_filter.mp
          (Finset.card_pos.mp (by rw [hfiber i₁ j₁]; exact pow_pos (by decide) _)).choose_spec
        obtain ⟨_, v₂, h₂⟩ := Finset.mem_filter.mp
          (Finset.card_pos.mp (by rw [hfiber i₂ j₂]; exact pow_pos (by decide) _)).choose_spec
        have := (vecAppend_inj.mp (h₁.symm.trans ((congrArg Subtype.val h).trans h₂))).2
        exact Prod.ext (congrFun this 0) (congrFun this 1)
      simpa [ZMod.card 2] using Fintype.card_le_of_injective f hinj
    rw [hcard] at h4; by_contra hlt; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> omega
  let pref (x : S) : Fin k → ZMod 2 := fun c ↦ x.1 (Fin.castAdd 2 c)
  let eS : S ≃ (Fin k → ZMod 2) := Equiv.ofBijective pref
    ((Fintype.bijective_iff_surjective_and_card pref).mpr
      ⟨fun v ↦ let ⟨i, j, hm⟩ := hexists v
         ⟨⟨vecAppend v ![i, j], hm⟩, funext fun c ↦ by simp [pref]⟩,
       by simp [Fintype.card_coe, hcard, ZMod.card 2]⟩)
  let u (v : Fin k → ZMod 2) : Fin 2 → ZMod 2 := fun j ↦ (eS.symm v).1 (Fin.natAdd k j)
  have hM_eq (x : S) : x.1 = vecAppend (eS x) (u (eS x)) := by
    dsimp only [u]; rw [eS.symm_apply_apply]; exact (vecAppend_eta x.1).symm
  have hu_mem (v : Fin k → ZMod 2) (w : Fin 2 → ZMod 2) : vecAppend v w ∈ S ↔ u v = w :=
    ⟨fun hm ↦ (vecAppend_inj.mp (by simpa [eS, pref] using hM_eq ⟨vecAppend v w, hm⟩)).2.symm,
     fun h ↦ h ▸ (by simpa [eS.apply_symm_apply] using hM_eq (eS.symm v)) ▸ (eS.symm v).2⟩
  have hu_fib (w : Fin 2 → ZMod 2) : Nat.card {v : Fin k → ZMod 2 // u v = w} = 2 ^ (k - 2) := by
    have hw : w = ![w 0, w 1] := by ext j; fin_cases j <;> rfl
    rw [hw, ← hfiber (w 0) (w 1), Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun ⟨v, hv⟩ ↦ ⟨vecAppend v ![w 0, w 1],
        Finset.mem_filter.mpr ⟨(hu_mem v _).mpr hv, ⟨v, rfl⟩⟩⟩,
      fun ⟨x, hx⟩ ↦ ⟨fun c ↦ x (Fin.castAdd 2 c), by
        rcases (Finset.mem_filter.mp hx).2 with ⟨v, rfl⟩
        simpa [show (fun c ↦ vecAppend v ![w 0, w 1] (Fin.castAdd 2 c)) = v from
          funext fun c ↦ by simp] using (hu_mem v _).mp (Finset.mem_filter.mp hx).1⟩,
      fun _ ↦ Subtype.ext <| funext fun _ ↦ by simp,
      fun ⟨_, hx⟩ ↦ Subtype.ext <| by rcases (Finset.mem_filter.mp hx).2 with ⟨v, rfl⟩; simp⟩
  have hu_anti (v : Fin k → ZMod 2) : u (v + 1) = u v := by
    have hw : u v = ![u v 0, u v 1] := by ext j; fin_cases j <;> rfl
    exact (hu_mem (v + 1) (u v)).mp <| add_comm v 1 ▸ hw ▸
      (hantipodal v (u v 0) (u v 1)).mp (hw ▸ (hu_mem v (u v)).mpr rfl)
  rw [show (fun (x : S) (c : Fin (k + 2)) ↦ x.1 c) = fun x ↦ vecAppend (eS x) (u (eS x)) from
    funext hM_eq]
  exact (isStrengthOA_comp_row_equiv_iff eS).mpr
    (isStrengthOA_two_vecAppend_of_antipodal (α := 2) hk₂ hk₂ hu_fib hu_anti)

/-- Parameter existence `ExistsOA S.card (k + 2) 2 2` from Lemma 13. -/
theorem existsOA_of_finset_vecAppend_two {k : ℕ} {S : Finset (Fin (k + 2) → ZMod 2)}
    (hcard : S.card = 2 ^ k)
    (hexists : ∀ v : Fin k → ZMod 2, ∃ i j : ZMod 2, vecAppend v ![i, j] ∈ S)
    (hfiber : ∀ i j : ZMod 2,
      (S.filter (fun x ↦ ∃ v : Fin k → ZMod 2, x = vecAppend v ![i, j])).card = 2 ^ (k - 2))
    (hantipodal : ∀ (v : Fin k → ZMod 2) (i j : ZMod 2),
      vecAppend v ![i, j] ∈ S ↔ vecAppend (1 + v) ![i, j] ∈ S) :
    ExistsOA S.card (k + 2) 2 2 :=
  (isStrengthOA_two_of_finset_vecAppend_two hcard hexists hfiber
    hantipodal).existsOA_of_card_eq (Fintype.card_coe S) (Fintype.card_fin _) (ZMod.card 2)

/-! ### Four-row linearly independent rearrangement and Example 3 -/

private def kleinRaw4 (a b : ZMod 2) : Fin 4 → Fin 4 :=
  match a.val, b.val with
  | 0, 0 => ![0, 3, 1, 2] | 1, 0 => ![3, 0, 2, 1]
  | 0, _ => ![1, 2, 0, 3] | _, _ => ![2, 1, 3, 0]

private def markPerm5 (c : Fin 5 → ZMod 2) : Equiv.Perm (Fin 4) :=
  ⟨kleinRaw4 (c 1 + c 3) (c 2 + c 3),
   fun y ↦ ((List.finRange 4).find? (fun x ↦ kleinRaw4 (c 1 + c 3) (c 2 + c 3) x == y)).getD 0,
   by revert c; decide, by revert c; decide⟩

private def base5 (i : Fin 4) : Fin 5 → ZMod 2 :=
  match i.val with
  | 0 => ![1, 0, 0, 0, 0] | 1 => ![0, 1, 0, 0, 0]
  | 2 => ![0, 0, 1, 0, 0] | _ => ![0, 0, 0, 1, 0]

private def one5 : Fin 5 → ZMod 2 := ![0, 0, 0, 0, 1]

private def pack5 (c : Fin 5 → ZMod 2) : Fin 32 :=
  ⟨(c 0).val + 2 * (c 1).val + 4 * (c 2).val + 8 * (c 3).val + 16 * (c 4).val, by
    have := (c 0).val_lt; have := (c 1).val_lt; have := (c 2).val_lt
    have := (c 3).val_lt; have := (c 4).val_lt; omega⟩

private lemma bijective_of_card_image_pack5 {f : (Fin 5 → ZMod 2) → (Fin 5 → ZMod 2)}
    (himg : (Finset.univ.image (fun c ↦ pack5 (f c))).card = 32) : Function.Bijective f := by
  have heq : Finset.univ.image (fun c ↦ pack5 (f c)) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [himg])
  have hsurj : Function.Surjective (pack5 ∘ f) := fun b ↦
    (Finset.mem_image.mp (heq ▸ Finset.mem_univ b)).imp fun _ h ↦ h.2
  exact (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨((Fintype.bijective_iff_surjective_and_card (pack5 ∘ f)).mpr
      ⟨hsurj, by simp [ZMod.card 2]⟩).injective.of_comp, rfl⟩

private noncomputable def phi5Perm (i : Fin 4) : Equiv.Perm (Fin 5 → ZMod 2) :=
  Equiv.ofBijective (fun c ↦ base5 (markPerm5 c i) + c)
    (bijective_of_card_image_pack5 (by fin_cases i <;> decide))

private lemma markPerm5_add_one5 (c : Fin 5 → ZMod 2) :
    markPerm5 (c + one5) = markPerm5 c := by ext i; simp [markPerm5, one5]

private lemma phi5Perm_symm_add_one5 (i : Fin 4) (c : Fin 5 → ZMod 2) :
    (phi5Perm i).symm (c + one5) = (phi5Perm i).symm c + one5 := (phi5Perm i).injective <| by
  have h1 : phi5Perm i ((phi5Perm i).symm c + one5) =
      base5 (markPerm5 ((phi5Perm i).symm c + one5) i) + ((phi5Perm i).symm c + one5) := rfl
  have h2 : phi5Perm i ((phi5Perm i).symm c) =
      base5 (markPerm5 ((phi5Perm i).symm c) i) + (phi5Perm i).symm c := rfl
  rw [(phi5Perm i).apply_symm_apply, h1, markPerm5_add_one5, ← add_assoc, ← h2,
    (phi5Perm i).apply_symm_apply]

private lemma card_markPerm5 (i s : Fin 4) :
    Nat.card {c : Fin 5 → ZMod 2 // markPerm5 c i = s} = 8 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  fin_cases i <;> fin_cases s <;> decide

private def suffixFourEquiv : Fin 4 ≃ (Fin 2 → ZMod 2) :=
  ⟨![![0, 0], ![0, 1], ![1, 0], ![1, 1]],
   fun w ↦ ⟨2 * (w 0).val + (w 1).val, by have := (w 0).val_lt; have := (w 1).val_lt; omega⟩,
   by decide, fun w ↦ funext (by
     have h : ∀ a b : ZMod 2, ∀ j : Fin 2,
         ![![0, 0], ![0, 1], ![1, 0], ![1, 1]] ⟨2 * a.val + b.val, by
           have := a.val_lt; have := b.val_lt; omega⟩ j = ![a, b] j := by decide
     intro j; exact (h (w 0) (w 1) j).trans (by fin_cases j <;> rfl))⟩

private lemma card_fiber_of_leftInverse {k n : ℕ} (hnk : n ≤ k)
    {L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)}
    {π : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)} (hπL : ∀ c, π (L c) = c)
    (c : Fin n → ZMod 2) : Nat.card {r : Fin k → ZMod 2 // π r = c} = 2 ^ (k - n) := by
  classical
  have ht := Fintype.card_congr (⟨fun r ↦ (π r, ⟨r - L (π r), by
      rw [LinearMap.mem_ker, map_sub, hπL, sub_self]⟩), fun p ↦ L p.1 + p.2.1,
    fun r ↦ by simp [add_sub_cancel], fun ⟨p1, p2, hp⟩ ↦ Prod.ext
      (by dsimp; rw [map_add, hπL, LinearMap.mem_ker.mp hp, add_zero])
      (Subtype.ext <| by dsimp; rw [map_add, hπL, LinearMap.mem_ker.mp hp, add_zero]; abel)⟩ :
    (Fin k → ZMod 2) ≃ (Fin n → ZMod 2) × LinearMap.ker π)
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card 2, Fintype.card_fin] at ht
  rw [show 2 ^ k = 2 ^ n * 2 ^ (k - n) from by rw [← pow_add, Nat.add_sub_of_le hnk]] at ht
  rw [Nat.card_congr (⟨fun ⟨r, hr⟩ ↦
        ⟨r - L c, by rw [LinearMap.mem_ker, map_sub, hr, hπL, sub_self]⟩,
      fun ⟨z, hz⟩ ↦ ⟨L c + z, by rw [map_add, hπL, hz, add_zero]⟩,
      fun ⟨_, _⟩ ↦ Subtype.ext <| add_sub_cancel _ _,
      fun ⟨_, _⟩ ↦ Subtype.ext <| add_sub_cancel_left _ _⟩ : _ ≃ LinearMap.ker π),
    Nat.card_eq_fintype_card]
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) n) ht.symm

private lemma four_row_rearrange_row {k : ℕ} {w x y z : Fin k → ZMod 2}
    (L : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2))
    (π : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin 5 → ZMod 2)) (hπL : ∀ c, π (L c) = c)
    (hL_base : ∀ s : Fin 4, L (base5 s) = (![w, x, y, z] : Fin 4 → Fin k → ZMod 2) s)
    (hL_one : L one5 = 1) (hk : 5 ≤ k) (i : Fin 4) :
    let C : Fin 4 → Fin (k + 2) → ZMod 2 :=
      ![vecAppend w ![0, 0], vecAppend x ![0, 1], vecAppend y ![1, 0], vecAppend z ![1, 1]]
    let R : (Fin k → ZMod 2) → Fin (k + 2) → ZMod 2 := fun v ↦ vecAppend v 0
    IsStrengthOA 2 (rearrangeCols (boxplus C R) (fun r ↦ markPerm5 (π r)) i) := by
  classical
  intro C R
  let σ (r : Fin k → ZMod 2) := markPerm5 (π r)
  let pref (r : Fin k → ZMod 2) := L (base5 (σ r i)) + r
  let invPref (v : Fin k → ZMod 2) := v + L (base5 (markPerm5 ((phi5Perm i).symm (π v)) i))
  have hπ_pref (r) : π (pref r) = phi5Perm i (π r) := by
    dsimp only [pref, σ]; rw [map_add, hπL]; rfl
  let ePref : (Fin k → ZMod 2) ≃ (Fin k → ZMod 2) :=
    ⟨pref, invPref,
     fun r ↦ by
       dsimp only [invPref]; rw [hπ_pref, (phi5Perm i).symm_apply_apply]
       dsimp only [pref, σ]; rw [add_comm _ r, add_assoc, vec_zmod2_add_self, add_zero],
     fun v ↦ by
       let c := (phi5Perm i).symm (π v)
       have hc : base5 (markPerm5 c i) + c = π v := (phi5Perm i).apply_symm_apply (π v)
       have hπ_inv : π (invPref v) = c := by
         change π (v + L (base5 (markPerm5 c i))) = c
         rw [map_add, hπL, ← hc, add_comm (base5 _) c, add_assoc, vec_zmod2_add_self, add_zero]
       dsimp only [pref, σ]; rw [hπ_inv]
       change L (base5 (markPerm5 c i)) + (v + L (base5 (markPerm5 c i))) = v
       rw [add_comm v _, ← add_assoc, vec_zmod2_add_self, zero_add]⟩
  have hπ_symm (v) : π (ePref.symm v) = (phi5Perm i).symm (π v) :=
    (Equiv.eq_symm_apply (phi5Perm i)).mpr
      (by rw [← hπ_pref]; exact congrArg π (ePref.apply_symm_apply v))
  let u (v : Fin k → ZMod 2) : Fin 2 → ZMod 2 := suffixFourEquiv (σ (ePref.symm v) i)
  have hu_anti (v) : u (v + 1) = u v := by
    have hπ1 : π (v + 1) = π v + one5 := by rw [← hL_one, map_add, hπL]
    dsimp only [u, σ]; rw [hπ_symm, hπ_symm, hπ1, phi5Perm_symm_add_one5, markPerm5_add_one5]
  have hu_fib (sfx) : Nat.card {v : Fin k → ZMod 2 // u v = sfx} = 2 ^ (k - 2) := by
    let s := suffixFourEquiv.symm sfx
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ by
          change suffixFourEquiv (markPerm5 (π (ePref.symm v)) i) = sfx ↔ _
          rw [hπ_symm v, ← suffixFourEquiv.eq_symm_apply]),
      card_fiber_comp_eq π (fun c ↦ markPerm5 ((phi5Perm i).symm c) i = s)
        (fun c _ ↦ card_fiber_of_leftInverse hk hπL c),
      Nat.card_congr (⟨fun ⟨c, hc⟩ ↦ ⟨(phi5Perm i).symm c, hc⟩,
        fun ⟨c, hc⟩ ↦ ⟨phi5Perm i c, by simpa using hc⟩,
        fun ⟨c, _⟩ ↦ Subtype.ext ((phi5Perm i).apply_symm_apply c),
        fun ⟨c, _⟩ ↦ Subtype.ext ((phi5Perm i).symm_apply_apply c)⟩ :
        _ ≃ {c : Fin 5 → ZMod 2 // markPerm5 c i = s}),
      card_markPerm5, show (8 : ℕ) = 2 ^ 3 from by decide, ← pow_add]; congr 1; omega
  have hrow_eq : rearrangeCols (boxplus C R) σ i = fun r ↦ vecAppend (ePref r) (u (ePref r)) := by
    ext r d
    have hC (q : Fin 4) : C q = vecAppend ((![w, x, y, z] : Fin 4 → Fin k → ZMod 2) q)
        (suffixFourEquiv q) := by fin_cases q <;> rfl
    have h1 : rearrangeCols (boxplus C R) σ i r = C (σ r i) + R r :=
      funext fun c ↦ by rw [rearrangeCols_apply, boxplus_apply, Pi.add_apply]
    rw [h1, hC (σ r i), ← vecAppend_add, add_zero, ← hL_base]
    dsimp only [u]; rw [ePref.symm_apply_apply]; exact congrFun (congrArg _ rfl) d
  rw [hrow_eq]
  exact ((isStrengthOA_comp_row_equiv_iff ePref).mpr
    (isStrengthOA_two_vecAppend_of_antipodal (by omega) (by omega)
      hu_fib hu_anti) : _)

/-- Lemma 14: for `5 ≤ k` and linearly independent `![w, x, y, z, 1]`, the columns of
`![w ⊕ 00, x ⊕ 01, y ⊕ 10, z ⊕ 11] ⊞ (v ↦ v ⊕ 00)` can be rearranged so each row is an
`OA(2 ^ k, k + 2, 2, 2)`. -/
theorem exists_rearrangeCols_four_isStrengthOA_two {k : ℕ} (hk : 5 ≤ k)
    {w x y z : Fin k → ZMod 2}
    (hlin : LinearIndependent (ZMod 2) ![w, x, y, z, (1 : Fin k → ZMod 2)]) :
    let C : Fin 4 → Fin (k + 2) → ZMod 2 :=
      ![vecAppend w ![0, 0], vecAppend x ![0, 1], vecAppend y ![1, 0], vecAppend z ![1, 1]]
    let R : (Fin k → ZMod 2) → Fin (k + 2) → ZMod 2 := fun v ↦ vecAppend v 0
    ∃ σ : (Fin k → ZMod 2) → Equiv.Perm (Fin 4),
      ∀ i : Fin 4, IsStrengthOA 2 (rearrangeCols (boxplus C R) σ i) := by
  classical
  let B : Matrix (Fin 5) (Fin k) (ZMod 2) := Matrix.of ![w, x, y, z, (1 : Fin k → ZMod 2)]
  let L : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) := B.vecMulLinear
  obtain ⟨π, hπL⟩ := LinearMap.exists_leftInverse_of_injective L
    (LinearMap.ker_eq_bot.mpr (Matrix.vecMul_injective_iff.mpr
      ((show B.row = ![w, x, y, z, 1] from by ext j c; rfl) ▸ hlin)))
  exact ⟨fun r ↦ markPerm5 (π r), fun i ↦ four_row_rearrange_row L π
    (fun c ↦ congrFun (congrArg DFunLike.coe hπL) c)
    (fun s ↦ by
      change B.vecMul (base5 s) = _; ext c
      simp only [Matrix.vecMul, dotProduct, B, Matrix.of_apply]
      fin_cases s <;> simp [base5, Fin.sum_univ_five])
    (by change B.vecMul one5 = 1
        ext c; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_five, B, one5])
    hk i⟩

namespace RowColFactorialDesign

/-- Benchmark vector `w = 10000` in `Fin 5 → ZMod 2`. -/
def example3W : Fin 5 → ZMod 2 := ![1, 0, 0, 0, 0]
lemma example3W_def : example3W = ![1, 0, 0, 0, 0] := by rfl

/-- Benchmark vector `x = 10111` in `Fin 5 → ZMod 2`. -/
def example3X : Fin 5 → ZMod 2 := ![1, 0, 1, 1, 1]
lemma example3X_def : example3X = ![1, 0, 1, 1, 1] := by rfl

/-- Benchmark vector `y = 01101` in `Fin 5 → ZMod 2`. -/
def example3Y : Fin 5 → ZMod 2 := ![0, 1, 1, 0, 1]
lemma example3Y_def : example3Y = ![0, 1, 1, 0, 1] := by rfl

/-- Benchmark vector `z = 01011` in `Fin 5 → ZMod 2`. -/
def example3Z : Fin 5 → ZMod 2 := ![0, 1, 0, 1, 1]
lemma example3Z_def : example3Z = ![0, 1, 0, 1, 1] := by rfl

/-- The `4 × 8` subarray `H` of `C ⊞ R` in Example 3. -/
def example3H (i : Fin 4) (j : Fin 8) : Fin 7 → ZMod 2 :=
  (![vecAppend example3W ![0, 0], vecAppend example3X ![0, 1],
     vecAppend example3Y ![1, 0], vecAppend example3Z ![1, 1]] : Fin 4 → Fin 7 → ZMod 2) i +
    vecAppend ((![0, example3W + example3X, example3W + example3Y, example3W + example3Z,
      example3X + example3Y, example3X + example3Z, example3Y + example3Z,
      example3W + example3X + example3Y + example3Z] : Fin 8 → Fin 5 → ZMod 2) j)
      (0 : Fin 2 → ZMod 2)

lemma example3H_def : example3H = fun i j ↦
    (![vecAppend example3W ![0, 0], vecAppend example3X ![0, 1],
       vecAppend example3Y ![1, 0], vecAppend example3Z ![1, 1]] : Fin 4 → Fin 7 → ZMod 2) i +
      vecAppend ((![0, example3W + example3X, example3W + example3Y, example3W + example3Z,
        example3X + example3Y, example3X + example3Z, example3Y + example3Z,
        example3W + example3X + example3Y + example3Z] : Fin 8 → Fin 5 → ZMod 2) j)
        (0 : Fin 2 → ZMod 2) := by rfl

/-- Antipodal `4 × 8` subarray `H' = H + (1 ⊕ 00)` in Example 3. -/
def example3HPrime (i : Fin 4) (j : Fin 8) : Fin 7 → ZMod 2 :=
  example3H i j + vecAppend (1 : Fin 5 → ZMod 2) (0 : Fin 2 → ZMod 2)

lemma example3HPrime_def : example3HPrime = fun i j ↦
    example3H i j + vecAppend (1 : Fin 5 → ZMod 2) (0 : Fin 2 → ZMod 2) := by rfl

@[simp, grind =] lemma example3HPrime_apply (i : Fin 4) (j : Fin 8) (c : Fin 7) :
    example3HPrime i j c =
      example3H i j c + vecAppend (1 : Fin 5 → ZMod 2) (0 : Fin 2 → ZMod 2) c := by rfl

end RowColFactorialDesign

private lemma linearIndependent_five_of_card_pack5 {B : Fin 5 → Fin 5 → ZMod 2}
    (himg : (Finset.univ.image (fun c : Fin 5 → ZMod 2 ↦
      pack5 ((Matrix.of B).vecMul c))).card = 32) : LinearIndependent (ZMod 2) B :=
  (show (Matrix.of B).row = B from by ext i j; rfl) ▸
    Matrix.vecMul_injective_iff.mp (bijective_of_card_image_pack5 himg).injective

/-- Linear independence of `![example3W, example3X, example3Y, example3Z, 1]` over `ZMod 2`. -/
theorem linearIndependent_example3 :
    LinearIndependent (ZMod 2)
      ![example3W, example3X, example3Y, example3Z, (1 : Fin 5 → ZMod 2)] :=
  linearIndependent_five_of_card_pack5 (by decide)

/-- Rearranged `4 × 32` rows of `C ⊞ R` in Example 3 form orthogonal arrays `OA(32, 7, 2, 2)`. -/
theorem exists_rearrangeCols_example3 :
    ∃ σ : (Fin 5 → ZMod 2) → Equiv.Perm (Fin 4),
      ∀ i : Fin 4, IsStrengthOA 2
        (rearrangeCols
          (boxplus ![vecAppend example3W ![0, 0], vecAppend example3X ![0, 1],
                     vecAppend example3Y ![1, 0], vecAppend example3Z ![1, 1]]
            (fun v : Fin 5 → ZMod 2 ↦ vecAppend v 0)) σ i) :=
  exists_rearrangeCols_four_isStrengthOA_two le_rfl linearIndependent_example3

/-! ### Block-partitioned `4m × 2^k` binary rearrangement and `I_7(12, 32, 2, 2)` -/

private lemma isRowColFactorialDesign_boxplus_vecAppend_zero {M k α : ℕ}
    {G : Fin M → Fin (k + α) → ZMod 2}
    (hlast : IsStrengthOA α (fun r (j : Fin α) ↦ G r (Fin.natAdd k j))) :
    IsRowColFactorialDesign (boxplus G (fun v : Fin k → ZMod 2 ↦ vecAppend v 0)) := by
  have hNk : k ≤ k + α := Nat.le_add_right k α
  have hBox : boxplus G (fun v : Fin k → ZMod 2 ↦ vecAppend v 0) =
      boxplus (fun r c ↦ (Matrix.of G) r c)
        (sysMatrix hNk (0 : Matrix (Fin k) (Fin (k + α - k)) (ZMod 2))).rowspaceEval := by
    ext r v c
    rw [boxplus_apply, boxplus_apply, Matrix.of_apply, rowspaceEval_sysMatrix_zero_apply,
      vecAppend_apply]
    by_cases hc : c.val < k <;> simp [hc]
  rw [hBox, isRowColFactorialDesign_boxplus_sysMatrix_iff (Matrix.of G) hNk 0]
  let eSub : Fin (k + α - k) ≃ Fin α := finCongr (Nat.add_sub_cancel_left k α)
  change IsStrengthOA (k + α - k) (fun r j ↦
    (Matrix.of G * sysNullMatrix hNk (0 : Matrix (Fin k) (Fin (k + α - k)) (ZMod 2))) r j)
  rw [show (fun r (j : Fin (k + α - k)) ↦
      (Matrix.of G * sysNullMatrix hNk (0 : Matrix (Fin k) (Fin (k + α - k)) (ZMod 2))) r j) =
      fun r j ↦ G r (Fin.natAdd k (eSub j)) from by
      ext r j; rw [mul_sysNullMatrix_zero_apply, Matrix.of_apply]; rfl]
  simpa [Nat.add_sub_cancel_left] using (isStrengthOA_comp_col_equiv_iff eSub).mpr hlast

/-- Corollary 7: rearranging `G ⊞ R` across `m` four-row linearly independent
blocks yields an `IsRCFD 2` design of type $I_{k + 2}(4m, 2^k, 2, 2)$. -/
theorem exists_rearrangeCols_isRCFD_of_four_blocks {m k : ℕ}
    {G : Fin (4 * m) → Fin (k + 2) → ZMod 2} (hG : IsStrengthOA 2 G)
    (π : Fin m × Fin 4 ≃ Fin (4 * m)) (w x y z : Fin m → Fin k → ZMod 2)
    (hblk0 : ∀ b : Fin m, G (π (b, 0)) = vecAppend (w b) ![0, 0])
    (hblk1 : ∀ b : Fin m, G (π (b, 1)) = vecAppend (x b) ![0, 1])
    (hblk2 : ∀ b : Fin m, G (π (b, 2)) = vecAppend (y b) ![1, 0])
    (hblk3 : ∀ b : Fin m, G (π (b, 3)) = vecAppend (z b) ![1, 1])
    (hlin : ∀ b : Fin m,
      LinearIndependent (ZMod 2) ![w b, x b, y b, z b, (1 : Fin k → ZMod 2)]) :
    ∃ σ : (Fin k → ZMod 2) → Equiv.Perm (Fin (4 * m)),
      IsRCFD 2 (rearrangeCols (boxplus G (fun v : Fin k → ZMod 2 ↦ vecAppend v 0)) σ) := by
  classical
  have hm_pos : 0 < m :=
    Nat.pos_of_mul_pos_left (Fintype.card_fin (4 * m) ▸ hG.card_rows_pos)
  have hk : 5 ≤ k := by
    simpa [Module.finrank_fin_fun] using (hlin ⟨0, hm_pos⟩).fintype_card_le_finrank
  let R : (Fin k → ZMod 2) → Fin (k + 2) → ZMod 2 := fun v ↦ vecAppend v 0
  let C (b : Fin m) : Fin 4 → Fin (k + 2) → ZMod 2 :=
    ![vecAppend (w b) ![0, 0], vecAppend (x b) ![0, 1],
      vecAppend (y b) ![1, 0], vecAppend (z b) ![1, 1]]
  have hGC (b i) : G (π (b, i)) = C b i := by
    fin_cases i <;> first | exact hblk0 b | exact hblk1 b | exact hblk2 b | exact hblk3 b
  choose σb hσb using fun b ↦ exists_rearrangeCols_four_isStrengthOA_two hk (hlin b)
  let pProd (v : Fin k → ZMod 2) : Equiv.Perm (Fin m × Fin 4) :=
    ⟨fun p ↦ (p.1, σb p.1 v p.2), fun p ↦ (p.1, (σb p.1 v).symm p.2),
      fun ⟨_, i⟩ ↦ Prod.ext rfl ((σb _ v).symm_apply_apply i),
      fun ⟨_, i⟩ ↦ Prod.ext rfl ((σb _ v).apply_symm_apply i)⟩
  let σ' (v : Fin k → ZMod 2) : Equiv.Perm (Fin (4 * m)) := π.symm.trans ((pProd v).trans π)
  refine ⟨σ', IsRowColFactorialDesign.isRCFD_rearrangeCols
    (isRowColFactorialDesign_boxplus_vecAppend_zero
      (hG.comp_col ⟨Fin.natAdd k, Fin.natAdd_injective 2 k⟩ (by decide)))
    (isStrengthOA_col_boxplus hG R) fun r ↦ ?_⟩
  obtain ⟨⟨b, i⟩, rfl⟩ := π.surjective r
  rw [show rearrangeCols (boxplus G R) σ' (π (b, i)) = rearrangeCols (boxplus (C b) R) (σb b) i
    from by ext v c; simp [rearrangeCols_apply, boxplus_apply, σ', pProd, hGC]]
  exact hσb b i

/-- Parameter existence `ExistsRCFD (k + 2) (4 * m) (2 ^ k) 2 2` from Corollary 7. -/
theorem existsRCFD_of_four_blocks {m k : ℕ}
    {G : Fin (4 * m) → Fin (k + 2) → ZMod 2} (hG : IsStrengthOA 2 G)
    (π : Fin m × Fin 4 ≃ Fin (4 * m)) (w x y z : Fin m → Fin k → ZMod 2)
    (hblk0 : ∀ b : Fin m, G (π (b, 0)) = vecAppend (w b) ![0, 0])
    (hblk1 : ∀ b : Fin m, G (π (b, 1)) = vecAppend (x b) ![0, 1])
    (hblk2 : ∀ b : Fin m, G (π (b, 2)) = vecAppend (y b) ![1, 0])
    (hblk3 : ∀ b : Fin m, G (π (b, 3)) = vecAppend (z b) ![1, 1])
    (hlin : ∀ b : Fin m,
      LinearIndependent (ZMod 2) ![w b, x b, y b, z b, (1 : Fin k → ZMod 2)]) :
    ExistsRCFD (k + 2) (4 * m) (2 ^ k) 2 2 :=
  (exists_rearrangeCols_isRCFD_of_four_blocks hG π w x y z hblk0 hblk1 hblk2 hblk3
    hlin).choose_spec.existsRCFD_of_card_eq (Fintype.card_fin _) (by simp [ZMod.card 2])
    (ZMod.card 2)

namespace RowColFactorialDesign

/-- Table 2: explicit `12 × 7` orthogonal array `OA(12, 7, 2, 2)`. -/
def tableOA12 (i : Fin 12) : Fin 7 → ZMod 2 :=
  match i.val with
  | 0 => ![1, 0, 0, 0, 0, 0, 0] | 1 => ![0, 1, 1, 0, 1, 0, 1]
  | 2 => ![0, 1, 0, 1, 1, 1, 0] | 3 => ![1, 0, 1, 1, 1, 1, 1]
  | 4 => ![1, 0, 1, 1, 1, 0, 0] | 5 => ![0, 0, 0, 0, 1, 0, 1]
  | 6 => ![0, 0, 1, 0, 0, 1, 0] | 7 => ![1, 1, 1, 0, 0, 1, 1]
  | 8 => ![0, 1, 1, 1, 0, 0, 0] | 9 => ![1, 1, 0, 1, 0, 0, 1]
  | 10 => ![1, 1, 0, 0, 1, 1, 0] | _ => ![0, 0, 0, 1, 0, 1, 1]

lemma tableOA12_def : tableOA12 = fun i ↦
    match i.val with
    | 0 => ![1, 0, 0, 0, 0, 0, 0] | 1 => ![0, 1, 1, 0, 1, 0, 1]
    | 2 => ![0, 1, 0, 1, 1, 1, 0] | 3 => ![1, 0, 1, 1, 1, 1, 1]
    | 4 => ![1, 0, 1, 1, 1, 0, 0] | 5 => ![0, 0, 0, 0, 1, 0, 1]
    | 6 => ![0, 0, 1, 0, 0, 1, 0] | 7 => ![1, 1, 1, 0, 0, 1, 1]
    | 8 => ![0, 1, 1, 1, 0, 0, 0] | 9 => ![1, 1, 0, 1, 0, 0, 1]
    | 10 => ![1, 1, 0, 0, 1, 1, 0] | _ => ![0, 0, 0, 1, 0, 1, 1] := by rfl

end RowColFactorialDesign

/-- `tableOA12` is a binary orthogonal array `OA(12, 7, 2, 2)`. -/
theorem isStrengthOA_tableOA12 : IsStrengthOA 2 tableOA12 :=
  isOA2_of_lt (by decide) (by decide) (by decide)

/-- Corollary 8: existence of $I_7(12, 32, 2, 2)$. -/
theorem existsRCFD_seven_twelve_thirtyTwo_two_two : ExistsRCFD 7 12 32 2 2 := by
  let π : Fin 3 × Fin 4 ≃ Fin (4 * 3) :=
    ⟨fun p ↦ ⟨4 * p.1.val + p.2.val, by omega⟩,
     fun r ↦ (⟨r.val / 4, by omega⟩, ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩),
     fun ⟨_, _⟩ ↦ Prod.ext (by ext; dsimp; omega) (by ext; dsimp; omega),
     fun _ ↦ by ext; dsimp; omega⟩
  let pref (b : Fin 3) (i : Fin 4) (c : Fin 5) : ZMod 2 := tableOA12 (π (b, i)) (Fin.castAdd 2 c)
  have hblk (i : Fin 4) (s : Fin 2 → ZMod 2)
      (hs : ∀ b, tableOA12 (π (b, i)) (Fin.natAdd 5 (0 : Fin 2)) = s 0 ∧
                 tableOA12 (π (b, i)) (Fin.natAdd 5 (1 : Fin 2)) = s 1) (b : Fin 3) :
      tableOA12 (π (b, i)) = vecAppend (pref b i) s := by
    ext c; by_cases hc : c.val < 5
    · simp [vecAppend_apply, hc, pref]
    · simp only [vecAppend_apply, hc, ↓reduceDIte]
      rcases (by omega : c.val - 5 = 0 ∨ c.val - 5 = 1) with h0 | h1
      · rw [show (⟨c.val - 5, by omega⟩ : Fin 2) = 0 from Fin.ext h0,
          show c = Fin.natAdd 5 (0 : Fin 2) from Fin.ext (by dsimp; omega)]; exact (hs b).1
      · rw [show (⟨c.val - 5, by omega⟩ : Fin 2) = 1 from Fin.ext h1,
          show c = Fin.natAdd 5 (1 : Fin 2) from Fin.ext (by dsimp; omega)]; exact (hs b).2
  simpa using existsRCFD_of_four_blocks (m := 3) (k := 5)
    isStrengthOA_tableOA12 π (fun b ↦ pref b 0) (fun b ↦ pref b 1)
    (fun b ↦ pref b 2) (fun b ↦ pref b 3)
    (hblk 0 ![0, 0] (by decide)) (hblk 1 ![0, 1] (by decide))
    (hblk 2 ![1, 0] (by decide)) (hblk 3 ![1, 1] (by decide))
    (fun b ↦ linearIndependent_five_of_card_pack5 (by fin_cases b <;> decide))

/-! ### General `2^α`-row coset cyclic-shift rearrangement without linear independence -/

private def cycPerm {m : ℕ} (hm : 0 < m) (s : ℕ) : Equiv.Perm (Fin m) :=
  have hc : ∀ (a b : ℕ) (i : Fin m), ((i.val + a) % m + b) % m = (i.val + (a + b)) % m :=
    fun a b i ↦ by rw [Nat.add_mod ((i.val + a) % m), Nat.mod_mod, ← Nat.add_mod, add_assoc]
  have h1 : s + (m - s % m) = (s / m + 1) * m := by
    have hlt := Nat.mod_lt s hm; have hdiv := Nat.div_add_mod s m
    rw [Nat.add_one_mul, mul_comm (s / m) m]; omega
  ⟨fun i ↦ ⟨(i.val + s) % m, Nat.mod_lt _ hm⟩,
   fun j ↦ ⟨(j.val + (m - s % m)) % m, Nat.mod_lt _ hm⟩,
   fun i ↦ Fin.ext <| by dsimp; rw [hc, h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt],
   fun j ↦ Fin.ext <| by
     dsimp; rw [hc, add_comm (m - s % m) s, h1, Nat.add_mul_mod_self_right,
       Nat.mod_eq_of_lt j.isLt]⟩

@[simp] private lemma cycPerm_apply {m : ℕ} (hm : 0 < m) (s : ℕ) (i : Fin m) :
    cycPerm hm s i = ⟨(i.val + s) % m, Nat.mod_lt _ hm⟩ := rfl

/-- Lemma 15: general coset cyclic-shift rearrangement without linear independence. -/
theorem exists_rearrangeCols_two_pow_isStrengthOA_two {α m k : ℕ}
    (hm : m = 2 ^ α) (e : Fin m ≃ (Fin α → ZMod 2)) (hk : α + m + 1 ≤ k)
    (v : Fin m → Fin k → ZMod 2) :
    let C : Fin m → Fin (k + α) → ZMod 2 := fun i ↦ vecAppend (v i) (e i)
    let R : (Fin k → ZMod 2) → Fin (k + α) → ZMod 2 := fun u ↦ vecAppend u 0
    ∃ σ : (Fin k → ZMod 2) → Equiv.Perm (Fin m),
      ∀ i : Fin m, IsStrengthOA 2 (rearrangeCols (boxplus C R) σ i) := by
  classical
  intro C R
  have hm_pos : 0 < m := hm ▸ pow_pos (by decide) α
  let gen : Option (Fin m) → (Fin k → ZMod 2) | none => 1 | some i => v i
  let G : Submodule (ZMod 2) (Fin k → ZMod 2) := Submodule.span (ZMod 2) (Set.range gen)
  have hv_mem (i : Fin m) : v i ∈ G := Submodule.subset_span ⟨some i, rfl⟩
  have hone_mem : (1 : Fin k → ZMod 2) ∈ G := Submodule.subset_span ⟨none, rfl⟩
  let ℓ := Module.finrank (ZMod 2) G
  have hℓ_le : ℓ ≤ m + 1 := (finrank_span_le_card (Set.range gen)).trans <| by
    rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
  have hα_sub : α ≤ k - ℓ := by omega
  let Q := (Fin k → ZMod 2) ⧸ G
  have hfin_Q : Module.finrank (ZMod 2) Q = k - ℓ := by
    have hsum := Submodule.finrank_quotient_add_finrank G
    rw [Module.finrank_fin_fun] at hsum; change Module.finrank (ZMod 2) Q + ℓ = k at hsum; omega
  have hcard_Q : Fintype.card Q = 2 ^ (k - ℓ) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := Q), ZMod.card 2, hfin_Q]
  have hcard_G : Fintype.card G = 2 ^ ℓ := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := G), ZMod.card 2]
  let eQ : Q ≃ Fin (2 ^ (k - ℓ)) := Fintype.equivFinOfCardEq hcard_Q
  let qFun (u : Fin k → ZMod 2) : Fin (2 ^ (k - ℓ)) := eQ (Submodule.Quotient.mk u)
  have hqFun_add (u g) (hg : g ∈ G) : qFun (u + g) = qFun u := by
    dsimp only [qFun]; rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero G).mpr hg,
      add_zero]
  let σ (u : Fin k → ZMod 2) : Equiv.Perm (Fin m) := cycPerm hm_pos (qFun u).val
  refine ⟨σ, fun i ↦ ?_⟩
  let pref (u : Fin k → ZMod 2) : Fin k → ZMod 2 := v (σ u i) + u
  have hσ_add (u g) (hg : g ∈ G) : σ (u + g) = σ u := by simp [σ, hqFun_add u g hg]
  let ePref : (Fin k → ZMod 2) ≃ (Fin k → ZMod 2) :=
    ⟨pref, fun w ↦ w + v (σ w i),
     fun u ↦ by
       have hσ_eq : σ (pref u) = σ u := by
         change σ (v (σ u i) + u) = σ u; rw [add_comm]; exact hσ_add u _ (hv_mem _)
       dsimp only [pref]
       rw [hσ_eq, add_comm (v (σ u i)) u, add_assoc, vec_zmod2_add_self, add_zero],
     fun w ↦ by
       have hσ_eq : σ (w + v (σ w i)) = σ w := hσ_add w _ (hv_mem _)
       dsimp only [pref]; rw [hσ_eq, add_comm (v (σ w i)), add_assoc, vec_zmod2_add_self, add_zero]⟩
  let sfx (w : Fin k → ZMod 2) : Fin α → ZMod 2 := e (σ w i)
  have hrow_eq : rearrangeCols (boxplus C R) σ i = fun u ↦ vecAppend (ePref u) (sfx (ePref u)) := by
    ext u c
    have hb : rearrangeCols (boxplus C R) σ i u = vecAppend (pref u) (e (σ u i)) := by
      have h1 : rearrangeCols (boxplus C R) σ i u = C (σ u i) + R u :=
        funext fun d ↦ by rw [rearrangeCols_apply, boxplus_apply, Pi.add_apply]
      rw [h1, ← vecAppend_add, add_zero]
    have hσ_eq : σ (ePref u) = σ u := by
      change σ (v (σ u i) + u) = σ u; rw [add_comm]; exact hσ_add u _ (hv_mem _)
    rw [hb]; dsimp only [sfx]; rw [hσ_eq]; rfl
  have hsfx_fib (y) : Nat.card {w : Fin k → ZMod 2 // sfx w = y} = 2 ^ (k - α) := by
    let t : Fin m := (cycPerm hm_pos i.val).symm (e.symm y)
    have hcond (w) : sfx w = y ↔ (qFun w).val % m = t.val := by
      have hc : cycPerm hm_pos (qFun w).val i =
          cycPerm hm_pos i.val ⟨(qFun w).val % m, Nat.mod_lt _ hm_pos⟩ := by
        ext; dsimp; rw [Nat.add_comm i.val (qFun w).val, ← Nat.mod_add_mod]
      rw [show sfx w = y ↔ cycPerm hm_pos (qFun w).val i = e.symm y from e.eq_symm_apply.symm,
        hc, ← (cycPerm hm_pos i.val).eq_symm_apply]
      exact ⟨fun h ↦ congrArg Fin.val h, fun h ↦ Fin.ext h⟩
    let d := 2 ^ (k - ℓ - α)
    have hmd : m * d = 2 ^ (k - ℓ) := by rw [hm, ← pow_add, Nat.add_sub_of_le hα_sub]
    let eMod : Fin d ≃ {q : Fin (2 ^ (k - ℓ)) // q.val % m = t.val} :=
      ⟨fun r ↦ ⟨⟨m * r.val + t.val, by
          calc m * r.val + t.val < m * r.val + m := Nat.add_lt_add_left t.isLt _
            _ = m * (r.val + 1) := by ring
            _ ≤ m * d := Nat.mul_le_mul_left m r.isLt
            _ = 2 ^ (k - ℓ) := hmd⟩,
          by dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]⟩,
       fun ⟨q, _⟩ ↦ ⟨q.val / m, Nat.div_lt_of_lt_mul (hmd.symm ▸ q.isLt)⟩,
       fun _ ↦ Fin.ext <| by dsimp; rw [Nat.mul_add_div hm_pos, Nat.div_eq_of_lt t.isLt, add_zero],
       fun ⟨_, hq⟩ ↦ Subtype.ext <| Fin.ext <| by dsimp; rw [← hq, Nat.div_add_mod]⟩
    have hfib_q (q₀ : Fin (2 ^ (k - ℓ))) :
        Nat.card {w : Fin k → ZMod 2 // qFun w = q₀} = 2 ^ ℓ := by
      let rep := Quot.out (eQ.symm q₀)
      have hrep : (Submodule.Quotient.mk rep : Q) = eQ.symm q₀ := Quot.out_eq _
      rw [Nat.card_congr (⟨fun ⟨w, hw⟩ ↦ ⟨w - rep, (Submodule.Quotient.eq G).mp <| by
           rw [hrep, show (Submodule.Quotient.mk w : Q) = eQ.symm q₀ by
             simpa [qFun] using congrArg eQ.symm hw]⟩,
         fun ⟨g, hg⟩ ↦ ⟨rep + g, by
           dsimp only [qFun]; rw [Submodule.Quotient.mk_add,
             (Submodule.Quotient.mk_eq_zero G).mpr hg, add_zero, hrep, eQ.apply_symm_apply]⟩,
         fun ⟨_, _⟩ ↦ Subtype.ext (add_sub_cancel _ _),
         fun ⟨_, _⟩ ↦ Subtype.ext (add_sub_cancel_left _ _)⟩ : _ ≃ G),
        Nat.card_eq_fintype_card, hcard_G]
    rw [Nat.card_congr (Equiv.subtypeEquivRight hcond),
      card_fiber_comp_eq qFun (fun q ↦ q.val % m = t.val) (fun q _ ↦ hfib_q q),
      Nat.card_congr eMod.symm, Nat.card_fin]
    dsimp only [d]; rw [← pow_add]; congr 1; omega
  rw [hrow_eq]
  exact (isStrengthOA_comp_row_equiv_iff ePref).mpr
    (isStrengthOA_two_vecAppend_of_antipodal (by omega) (by omega) hsfx_fib
      fun w ↦ by dsimp only [sfx]; rw [hσ_add w 1 hone_mem])

/-- Corollary 9: block-partitioned rearrangement from an
`OA(2 ^ α * b, k + α, 2, 2)` whose final `α` columns form an `OA(2 ^ α * b, α, 2, α)`. -/
theorem existsRCFD_of_oa_two_and_suffix_oa {α b k : ℕ}
    (hk : 2 ^ α + α + 1 ≤ k) {C : Fin (2 ^ α * b) → Fin (k + α) → ZMod 2}
    (hC : IsStrengthOA 2 C)
    (hsuff : IsStrengthOA α (fun r (j : Fin α) ↦ C r (Fin.natAdd k j))) :
    ExistsRCFD (k + α) (2 ^ α * b) (2 ^ k) 2 2 := by
  classical
  let m := 2 ^ α
  let suff (r : Fin (m * b)) : Fin α → ZMod 2 := fun j ↦ C r (Fin.natAdd k j)
  have hfib_b (u : Fin α → ZMod 2) : Fintype.card {r : Fin (m * b) // suff r = u} = b := by
    have hmul := (isStrengthOA_iff.mp hsuff).2.2.2 (Equiv.refl (Fin α)).toEmbedding u
    simp only [ZMod.card 2, Fintype.card_fin] at hmul
    have hsub : subtupleFiberCount suff (Equiv.refl (Fin α)).toEmbedding u = b :=
      Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) α) (by simpa [m, mul_comm] using hmul)
    have hcard : Fintype.card {r : Fin (m * b) // suff r = u} =
        subtupleFiberCount suff (Equiv.refl (Fin α)).toEmbedding u := by
      rw [subtupleFiberCount_def, Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun r ↦ by simp [funext_iff])
    exact hcard.trans hsub
  let eu (u : Fin α → ZMod 2) : Fin b ≃ {r : Fin (m * b) // suff r = u} :=
    (Fintype.equivFinOfCardEq (hfib_b u)).symm
  let eα : Fin m ≃ (Fin α → ZMod 2) := (Fintype.equivFinOfCardEq (by simp [m, ZMod.card 2])).symm
  have heu_cast : ∀ {u u'} (h : u = u') (x : {r // suff r = u}),
      (eu u').symm ⟨x.1, h ▸ x.2⟩ = (eu u).symm x := by rintro _ _ rfl _; rfl
  let π : Fin b × Fin m ≃ Fin (m * b) :=
    ⟨fun p ↦ (eu (eα p.2) p.1).1, fun r ↦ ((eu (suff r)).symm ⟨r, rfl⟩, eα.symm (suff r)),
     fun ⟨q, i⟩ ↦ by
       have hs : suff (eu (eα i) q).1 = eα i := (eu (eα i) q).2
       refine Prod.ext ?_ (by simp [hs])
       dsimp; rw [heu_cast hs.symm ⟨(eu (eα i) q).1, hs⟩]; exact (eu (eα i)).symm_apply_apply q,
     fun r ↦ by dsimp; rw [eα.apply_symm_apply, (eu (suff r)).apply_symm_apply]⟩
  let v (q : Fin b) (i : Fin m) : Fin k → ZMod 2 := fun c ↦ C (π (q, i)) (Fin.castAdd α c)
  have hC_blk (q i) : C (π (q, i)) = RowColFactorialDesign.vecAppend (v q i) (eα i) :=
    (vecAppend_eta (C (π (q, i)))).symm.trans
      (congrArg (RowColFactorialDesign.vecAppend _) (eu (eα i) q).2)
  let R : (Fin k → ZMod 2) → Fin (k + α) → ZMod 2 := fun u ↦ vecAppend u 0
  choose σq hσq using fun q ↦
    exists_rearrangeCols_two_pow_isStrengthOA_two rfl eα (by omega) (v q)
  let pProd (u : Fin k → ZMod 2) : Equiv.Perm (Fin b × Fin m) :=
    ⟨fun p ↦ (p.1, σq p.1 u p.2), fun p ↦ (p.1, (σq p.1 u).symm p.2),
      fun ⟨_, i⟩ ↦ Prod.ext rfl ((σq _ u).symm_apply_apply i),
      fun ⟨_, i⟩ ↦ Prod.ext rfl ((σq _ u).apply_symm_apply i)⟩
  let σ (u : Fin k → ZMod 2) : Equiv.Perm (Fin (m * b)) := π.symm.trans ((pProd u).trans π)
  have hRCFD : IsRCFD 2 (rearrangeCols (boxplus C R) σ) :=
    IsRowColFactorialDesign.isRCFD_rearrangeCols
      (isRowColFactorialDesign_boxplus_vecAppend_zero hsuff)
      (isStrengthOA_col_boxplus hC R) fun r ↦ by
        obtain ⟨⟨q, i⟩, rfl⟩ := π.surjective r
        have hrow : rearrangeCols (boxplus C R) σ (π (q, i)) =
            rearrangeCols (boxplus (fun i' ↦ vecAppend (v q i') (eα i')) R) (σq q) i := by
          ext u c; simp [rearrangeCols_apply, boxplus_apply, σ, pProd, hC_blk]
        exact hrow ▸ hσq q i
  exact hRCFD.existsRCFD_of_card_eq (Fintype.card_fin _) (by simp [ZMod.card 2]) (ZMod.card 2)

/-- Transpose form `ExistsRCFD (k + α) (2 ^ k) (2 ^ α * b) 2 2` of Corollary 9. -/
theorem existsRCFD_symm_of_oa_two_and_suffix_oa {α b k : ℕ}
    (hk : 2 ^ α + α + 1 ≤ k) {C : Fin (2 ^ α * b) → Fin (k + α) → ZMod 2}
    (hC : IsStrengthOA 2 C)
    (hsuff : IsStrengthOA α (fun r (j : Fin α) ↦ C r (Fin.natAdd k j))) :
    ExistsRCFD (k + α) (2 ^ k) (2 ^ α * b) 2 2 :=
  (existsRCFD_of_oa_two_and_suffix_oa hk hC hsuff).symm

/-! ### Sylvester / Plotkin binary doubling and Theorem 7 -/

namespace RowColFactorialDesign

/-- Sylvester / Plotkin doubling `L' = [[L, L, 1], [L + 1, L, 0]]`. -/
def oaDouble {N M : ℕ} (L : Fin N → Fin M → ZMod 2) (r : Fin (2 * N)) (c : Fin (2 * M + 1)) :
    ZMod 2 :=
  if hr : r.val < N then
    if hc₁ : c.val < M then L ⟨r.val, hr⟩ ⟨c.val, hc₁⟩
    else if hc₂ : c.val < 2 * M then L ⟨r.val, hr⟩ ⟨c.val - M, by omega⟩ else 1
  else if hc₁ : c.val < M then L ⟨r.val - N, by omega⟩ ⟨c.val, hc₁⟩ + 1
  else if hc₂ : c.val < 2 * M then L ⟨r.val - N, by omega⟩ ⟨c.val - M, by omega⟩ else 0

lemma oaDouble_def {N M : ℕ} (L : Fin N → Fin M → ZMod 2) :
    oaDouble L = fun r c ↦ if hr : r.val < N then
        if hc₁ : c.val < M then L ⟨r.val, hr⟩ ⟨c.val, hc₁⟩
        else if hc₂ : c.val < 2 * M then L ⟨r.val, hr⟩ ⟨c.val - M, by omega⟩ else 1
      else if hc₁ : c.val < M then L ⟨r.val - N, by omega⟩ ⟨c.val, hc₁⟩ + 1
      else if hc₂ : c.val < 2 * M then L ⟨r.val - N, by omega⟩ ⟨c.val - M, by omega⟩ else 0 := by
  rfl

@[simp, grind =] lemma oaDouble_apply {N M : ℕ} (L : Fin N → Fin M → ZMod 2)
    (r : Fin (2 * N)) (c : Fin (2 * M + 1)) :
    oaDouble L r c = if hr : r.val < N then
        if hc₁ : c.val < M then L ⟨r.val, hr⟩ ⟨c.val, hc₁⟩
        else if hc₂ : c.val < 2 * M then L ⟨r.val, hr⟩ ⟨c.val - M, by omega⟩ else 1
      else if hc₁ : c.val < M then L ⟨r.val - N, by omega⟩ ⟨c.val, hc₁⟩ + 1
      else if hc₂ : c.val < 2 * M then L ⟨r.val - N, by omega⟩ ⟨c.val - M, by omega⟩ else 0 := by
  rfl

end RowColFactorialDesign

private lemma fin_two_mul_split_card {N : ℕ} (P : Fin (2 * N) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun i : Fin N ↦ P ⟨i.val, by omega⟩)).card +
      (Finset.univ.filter (fun i : Fin N ↦ P ⟨N + i.val, by omega⟩)).card := by
  let e : Fin N ⊕ Fin N ≃ Fin (2 * N) := finSumFinEquiv.trans (finCongr (two_mul N).symm)
  let f : {x : Fin N ⊕ Fin N // P (e x)} ≃
      {i : Fin N // P ⟨i.val, by omega⟩} ⊕ {i : Fin N // P ⟨N + i.val, by omega⟩} :=
    ⟨fun ⟨x, hx⟩ ↦ match x with | Sum.inl i => Sum.inl ⟨i, hx⟩ | Sum.inr i => Sum.inr ⟨i, hx⟩,
     Sum.elim (fun ⟨i, hi⟩ ↦ ⟨Sum.inl i, hi⟩) (fun ⟨i, hi⟩ ↦ ⟨Sum.inr i, hi⟩),
     fun ⟨x, _⟩ ↦ by cases x <;> rfl, fun y ↦ by cases y <;> rfl⟩
  rw [← Fintype.card_subtype P, Fintype.card_congr (Equiv.subtypeEquiv e (fun _ ↦ Iff.rfl)).symm,
    Fintype.card_congr f, Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype]

private lemma card_filter_oaDouble_same_col {N : ℕ} {f : Fin N → ZMod 2}
    (h1 : ∀ s : ZMod 2, (Finset.univ.filter (fun i : Fin N ↦ f i = s)).card * 4 = 2 * N)
    {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) (s₁ s₂ : ZMod 2) :
    ((Finset.univ.filter (fun i : Fin N ↦ f i = s₁ ∧ f i = s₂)).card +
     (Finset.univ.filter (fun i : Fin N ↦
       f i + (if b₁ then 1 else 0) = s₁ ∧ f i + (if b₂ then 1 else 0) = s₂)).card) * 4 =
      2 * N := by
  by_cases hs : s₁ = s₂
  · subst hs
    have hshift : (if b₁ then (1 : ZMod 2) else 0) ≠ (if b₂ then 1 else 0) := by
      cases b₁ <;> cases b₂ <;> simp_all
    have ht : Finset.univ.filter (fun i : Fin N ↦ f i = s₁ ∧ f i = s₁) =
        Finset.univ.filter (fun i : Fin N ↦ f i = s₁) := by ext i; simp
    have hf : (Finset.univ.filter (fun i : Fin N ↦
        f i + (if b₁ then 1 else 0) = s₁ ∧ f i + (if b₂ then 1 else 0) = s₁)).card = 0 :=
      Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun i _ ⟨h₁, h₂⟩ ↦
        hshift (add_left_cancel (h₁.trans h₂.symm))
    rw [ht, hf, add_zero]; exact h1 s₁
  · have hdiff :
        s₁ - (if b₁ then (1 : ZMod 2) else 0) = s₂ - (if b₂ then (1 : ZMod 2) else 0) := by
      cases b₁ <;> cases b₂ <;> first | exact absurd rfl hb | (revert s₁ s₂ hs; decide)
    have ht : (Finset.univ.filter (fun i : Fin N ↦ f i = s₁ ∧ f i = s₂)).card = 0 :=
      Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun _ _ ⟨h₁, h₂⟩ ↦
        hs (h₁.symm.trans h₂)
    have hf : Finset.univ.filter (fun i : Fin N ↦
        f i + (if b₁ then 1 else 0) = s₁ ∧ f i + (if b₂ then 1 else 0) = s₂) =
        Finset.univ.filter (fun i : Fin N ↦ f i = s₁ - (if b₁ then 1 else 0)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h, _⟩ ↦ eq_sub_of_add_eq h,
        fun h ↦ ⟨add_eq_of_eq_sub h, add_eq_of_eq_sub (h.trans hdiff)⟩⟩
    rw [ht, zero_add, hf]; exact h1 (s₁ - if b₁ then 1 else 0)

private lemma card_filter_oaDouble_col_const {N : ℕ} {f : Fin N → ZMod 2}
    (h1 : ∀ s : ZMod 2, (Finset.univ.filter (fun i : Fin N ↦ f i = s)).card * 4 = 2 * N)
    (b : Bool) (s₁ s₂ : ZMod 2) :
    ((Finset.univ.filter (fun i : Fin N ↦ f i = s₁ ∧ (1 : ZMod 2) = s₂)).card +
     (Finset.univ.filter (fun i : Fin N ↦
       f i + (if b then 1 else 0) = s₁ ∧ (0 : ZMod 2) = s₂)).card) * 4 = 2 * N := by
  rcases zmod2_cases s₂ 0 with rfl | h
  · have ht : (Finset.univ.filter (fun i : Fin N ↦ f i = s₁ ∧ (1 : ZMod 2) = 0)).card = 0 := by
      simp [show (1 : ZMod 2) ≠ 0 by decide]
    have hf : Finset.univ.filter (fun i : Fin N ↦
        f i + (if b then 1 else 0) = s₁ ∧ (0 : ZMod 2) = 0) =
        Finset.univ.filter (fun i : Fin N ↦ f i = s₁ - (if b then 1 else 0)) := by
      ext i; simp [eq_sub_iff_add_eq]
    rw [ht, zero_add, hf]; exact h1 (s₁ - if b then 1 else 0)
  · have hs2 : s₂ = 1 := by rw [h]; decide
    subst hs2
    have hf : (Finset.univ.filter (fun i : Fin N ↦
        f i + (if b then 1 else 0) = s₁ ∧ (0 : ZMod 2) = 1)).card = 0 := by
      simp [show (0 : ZMod 2) ≠ 1 by decide]
    have ht : Finset.univ.filter (fun i : Fin N ↦ f i = s₁ ∧ (1 : ZMod 2) = 1) =
        Finset.univ.filter (fun i : Fin N ↦ f i = s₁) := by ext i; simp
    rw [hf, add_zero, ht]; exact h1 s₁

private def oaDoubleColEquiv (M : ℕ) : (Bool × Fin M) ⊕ Unit ≃ Fin (2 * M + 1) :=
  ⟨Sum.elim (fun p ↦ if p.1 then ⟨p.2.val, by omega⟩ else ⟨M + p.2.val, by omega⟩)
     (fun _ ↦ ⟨2 * M, by omega⟩),
   fun c ↦ if hc₁ : c.val < M then Sum.inl (true, ⟨c.val, hc₁⟩)
     else if hc₂ : c.val < 2 * M then Sum.inl (false, ⟨c.val - M, by omega⟩) else Sum.inr (),
   fun x ↦ by
     rcases x with ⟨b, a⟩ | ⟨⟩
     · cases b
       · simp [show ¬ M + a.val < M by omega, show M + a.val < 2 * M by omega]
       · simp [a.isLt]
     · simp [show ¬ 2 * M < M by omega],
   fun c ↦ by
     by_cases hc₁ : c.val < M
     · simp [hc₁]
     · by_cases hc₂ : c.val < 2 * M
       · simp only [hc₁, hc₂, ↓reduceDIte, Sum.elim_inl, Bool.false_eq_true, ↓reduceIte]
         exact Fin.ext (by dsimp; omega)
       · simp only [hc₁, hc₂, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by dsimp; omega)⟩

private lemma oaDouble_top_col {N M : ℕ} (L : Fin N → Fin M → ZMod 2) (i : Fin N)
    (x : (Bool × Fin M) ⊕ Unit) :
    oaDouble L ⟨i.val, by omega⟩ (oaDoubleColEquiv M x) =
      match x with | Sum.inl p => L i p.2 | Sum.inr () => 1 := by
  rcases x with ⟨b, a⟩ | ⟨⟩
  · cases b
    · simp only [oaDouble_apply, oaDoubleColEquiv, Equiv.coe_fn_mk, Sum.elim_inl,
        Bool.false_eq_true, ↓reduceIte, i.isLt, ↓reduceDIte,
        show ¬ M + a.val < M by omega, show M + a.val < 2 * M by omega]
      exact congrArg (L i) (Fin.ext (by dsimp; omega))
    · simp [oaDouble_apply, oaDoubleColEquiv, i.isLt, a.isLt]
  · simp [oaDouble_apply, oaDoubleColEquiv, i.isLt, show ¬ 2 * M < M by omega]

private lemma oaDouble_bot_col {N M : ℕ} (L : Fin N → Fin M → ZMod 2) (i : Fin N)
    (x : (Bool × Fin M) ⊕ Unit) :
    oaDouble L ⟨N + i.val, by omega⟩ (oaDoubleColEquiv M x) =
      match x with | Sum.inl p => L i p.2 + (if p.1 then 1 else 0) | Sum.inr () => 0 := by
  have hN : ¬ N + i.val < N := by omega
  rcases x with ⟨b, a⟩ | ⟨⟩
  · cases b
    · simp only [oaDouble_apply, oaDoubleColEquiv, Equiv.coe_fn_mk, Sum.elim_inl,
        Bool.false_eq_true, ↓reduceIte, hN, ↓reduceDIte, show ¬ M + a.val < M by omega,
        show M + a.val < 2 * M by omega, add_zero]
      exact congr (congrArg L (Fin.ext (by dsimp; omega))) (Fin.ext (by dsimp; omega))
    · simp only [oaDouble_apply, oaDoubleColEquiv, Equiv.coe_fn_mk, Sum.elim_inl, ↓reduceIte, hN,
        ↓reduceDIte, a.isLt]
      exact congrArg (fun r ↦ L r _ + 1) (Fin.ext (by dsimp; omega))
  · simp [oaDouble_apply, oaDoubleColEquiv, hN, show ¬ 2 * M < M by omega]

/-- Sylvester / Plotkin doubling preserves binary orthogonal-array strength `2`. -/
theorem isStrengthOA_two_oaDouble {N M : ℕ} {L : Fin N → Fin M → ZMod 2}
    (hL : IsStrengthOA 2 L) : IsStrengthOA 2 (oaDouble L) := by
  classical
  have hN_pos : 0 < N := by simpa using hL.card_rows_pos
  have hM_two : 2 ≤ M := by simpa using hL.le_card_cols
  have hN_half (c s) : (Finset.univ.filter (fun i : Fin N ↦ L i c = s)).card * 4 = 2 * N := by
    have h := (hL.mono (by decide)).card_filter_col_mul_eq c s
    simp [ZMod.card 2] at h; omega
  have hcol2 {c₁ c₂ : Fin M} (hne : c₁ ≠ c₂) (s₁ s₂) :
      (Finset.univ.filter (fun i : Fin N ↦ L i c₁ = s₁ ∧ L i c₂ = s₂)).card * 4 = N := by
    simpa [ZMod.card 2] using hL.card_filter_pair_mul_eq hne s₁ s₂
  refine isOA2_of_lt (by omega) (by omega) fun c₁ c₂ hlt s₁ s₂ ↦ ?_
  have hne : c₁ ≠ c₂ := hlt.ne
  obtain ⟨x₁, rfl⟩ := (oaDoubleColEquiv M).surjective c₁
  obtain ⟨x₂, rfl⟩ := (oaDoubleColEquiv M).surjective c₂
  rw [fin_two_mul_split_card]; simp only [oaDouble_top_col, oaDouble_bot_col]
  rcases x₁ with ⟨b₁, a₁⟩ | ⟨⟩ <;> rcases x₂ with ⟨b₂, a₂⟩ | ⟨⟩
  · by_cases ha : a₁ = a₂
    · subst ha
      exact card_filter_oaDouble_same_col (hN_half a₁)
        (fun hb ↦ hne (congrArg (oaDoubleColEquiv M) (congrArg (fun b ↦ Sum.inl (b, a₁)) hb)))
        s₁ s₂
    · have h1 := hcol2 ha s₁ s₂
      have h2 : (Finset.univ.filter (fun i : Fin N ↦
          L i a₁ + (if b₁ then 1 else 0) = s₁ ∧ L i a₂ + (if b₂ then 1 else 0) = s₂)).card * 4 =
          N := by
        rw [show Finset.univ.filter (fun i : Fin N ↦
            L i a₁ + (if b₁ then 1 else 0) = s₁ ∧ L i a₂ + (if b₂ then 1 else 0) = s₂) =
            Finset.univ.filter (fun i : Fin N ↦
              L i a₁ = s₁ - (if b₁ then 1 else 0) ∧ L i a₂ = s₂ - (if b₂ then 1 else 0)) from by
            ext i; simp [eq_sub_iff_add_eq]]
        exact hcol2 ha _ _
      linarith
  · exact card_filter_oaDouble_col_const (hN_half a₁) b₁ s₁ s₂
  · rw [show (Finset.univ.filter (fun i : Fin N ↦ (1 : ZMod 2) = s₁ ∧ L i a₂ = s₂)).card =
        (Finset.univ.filter (fun i : Fin N ↦ L i a₂ = s₂ ∧ (1 : ZMod 2) = s₁)).card from
          congrArg Finset.card (by ext i; simp [and_comm]),
      show (Finset.univ.filter (fun i : Fin N ↦
        (0 : ZMod 2) = s₁ ∧ L i a₂ + (if b₂ then 1 else 0) = s₂)).card =
        (Finset.univ.filter (fun i : Fin N ↦
          L i a₂ + (if b₂ then 1 else 0) = s₂ ∧ (0 : ZMod 2) = s₁)).card from
          congrArg Finset.card (by ext i; simp [and_comm])]
    exact card_filter_oaDouble_col_const (hN_half a₂) b₂ s₂ s₁
  · exact absurd rfl hne

/-- The final `α + 1` columns of `oaDouble L` form an `OA(2 * N, α + 1, 2, α + 1)` whenever the
final `α` columns of `L` form an `OA(N, α, 2, α)`. -/
theorem isStrengthOA_suffix_oaDouble {N M α : ℕ} (hα : α ≤ M)
    {L : Fin N → Fin M → ZMod 2}
    (hsuff : IsStrengthOA α (fun i (j : Fin α) ↦ L i ⟨M - α + j.val, by omega⟩)) :
    IsStrengthOA (α + 1)
      (fun r (j : Fin (α + 1)) ↦ oaDouble L r ⟨(2 * M + 1) - (α + 1) + j.val, by omega⟩) := by
  classical
  have hN_pos : 0 < N := by simpa using hsuff.card_rows_pos
  let suffL (i : Fin N) (j : Fin α) : ZMod 2 := L i ⟨M - α + j.val, by omega⟩
  let S (r : Fin (2 * N)) (j : Fin (α + 1)) : ZMod 2 :=
    oaDouble L r ⟨(2 * M + 1) - (α + 1) + j.val, by omega⟩
  refine isStrengthOA_iff.mpr ⟨by simp; omega, by simp, by simp, fun e w ↦ ?_⟩
  let τ : Fin (α + 1) ≃ Fin (α + 1) :=
    Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective, rfl⟩)
  let w' : Fin (α + 1) → ZMod 2 := w ∘ τ.symm
  rw [subtupleFiberCount_eq_card_filter,
    show (Finset.univ.filter (fun r : Fin (2 * N) ↦ ∀ j : Fin (α + 1), S r (e j) = w j)).card =
      (Finset.univ.filter (fun r : Fin (2 * N) ↦ ∀ j : Fin (α + 1), S r j = w' j)).card from by
      congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w',
        Function.comp_apply]
      exact ⟨fun h j ↦ by have ht := h (τ.symm j); rwa [show e (τ.symm j) = j from
          τ.apply_symm_apply j] at ht,
        fun h j ↦ by have ht := h (e j); rwa [show τ.symm (e j) = j from
          τ.symm_apply_apply j] at ht⟩,
    fin_two_mul_split_card]
  let w0 : Fin α → ZMod 2 := fun j ↦ w' ⟨j.val, by omega⟩
  let last : Fin (α + 1) := ⟨α, Nat.lt_succ_self α⟩
  let cnt := (Finset.univ.filter (fun i : Fin N ↦ ∀ j : Fin α, suffL i j = w0 j)).card
  have hsub_fib : cnt * 2 ^ α = N := by
    simpa [cnt, subtupleFiberCount_eq_card_filter, ZMod.card 2, Fintype.card_fin] using
      (isStrengthOA_iff.mp hsuff).2.2.2 (Equiv.refl (Fin α)).toEmbedding w0
  have hhalf (b : ZMod 2) :
      (Finset.univ.filter (fun i : Fin N ↦ ∀ j : Fin (α + 1),
        (if hj : j.val < α then suffL i ⟨j.val, hj⟩ else b) = w' j)).card =
        if w' last = b then cnt else 0 := by
    by_cases hb : w' last = b
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb h)]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h j ↦ by simpa [j.isLt] using h ⟨j.val, by omega⟩, fun h j ↦ ?_⟩
      by_cases hj : j.val < α
      · simp only [hj, ↓reduceDIte]; exact h ⟨j.val, hj⟩
      · have hj_eq : j = last := Fin.ext (by dsimp [last]; omega)
        subst hj_eq; simp [hj, hb]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]
      exact Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun i _ h ↦
        hb (by simpa [last] using (h last).symm)
  have hS_top (i : Fin N) (j : Fin (α + 1)) :
      S ⟨i.val, by omega⟩ j = if hj : j.val < α then suffL i ⟨j.val, hj⟩ else 1 := by
    dsimp only [S, suffL]; by_cases hj : j.val < α
    · simp only [oaDouble_apply, i.isLt, ↓reduceDIte,
        show ¬ (2 * M + 1) - (α + 1) + j.val < M by omega,
        show (2 * M + 1) - (α + 1) + j.val < 2 * M by omega, hj]
      exact congrArg (L i) (Fin.ext (by dsimp; omega))
    · simp only [oaDouble_apply, i.isLt, ↓reduceDIte,
        show ¬ (2 * M + 1) - (α + 1) + j.val < M by omega,
        show ¬ (2 * M + 1) - (α + 1) + j.val < 2 * M by omega, hj]
  have hS_bot (i : Fin N) (j : Fin (α + 1)) :
      S ⟨N + i.val, by omega⟩ j = if hj : j.val < α then suffL i ⟨j.val, hj⟩ else 0 := by
    dsimp only [S, suffL]; have hN : ¬ N + i.val < N := by omega
    by_cases hj : j.val < α
    · simp only [oaDouble_apply, hN, ↓reduceDIte,
        show ¬ (2 * M + 1) - (α + 1) + j.val < M by omega,
        show (2 * M + 1) - (α + 1) + j.val < 2 * M by omega, hj]
      exact congr (congrArg L (Fin.ext (by dsimp; omega))) (Fin.ext (by dsimp; omega))
    · simp only [oaDouble_apply, hN, ↓reduceDIte,
        show ¬ (2 * M + 1) - (α + 1) + j.val < M by omega,
        show ¬ (2 * M + 1) - (α + 1) + j.val < 2 * M by omega, hj]
  have hsum : (if w' last = 1 then cnt else 0) + (if w' last = 0 then cnt else 0) = cnt := by
    have h01 : (0 : ZMod 2) + 1 = 1 := rfl
    have hne : (1 : ZMod 2) ≠ 0 := by decide
    rcases zmod2_cases (w' last) 0 with hw | hw <;> simp [hw, h01, hne, hne.symm]
  rw [show (Finset.univ.filter (fun i : Fin N ↦
        ∀ j : Fin (α + 1), S ⟨i.val, by omega⟩ j = w' j)).card
      = if w' last = 1 then cnt else 0 by simpa only [hS_top] using hhalf 1,
    show (Finset.univ.filter (fun i : Fin N ↦
        ∀ j : Fin (α + 1), S ⟨N + i.val, by omega⟩ j = w' j)).card
      = if w' last = 0 then cnt else 0 by simpa only [hS_bot] using hhalf 0,
    hsum, ZMod.card 2, Fintype.card_fin]
  calc cnt * 2 ^ (α + 1) = (cnt * 2 ^ α) * 2 := by rw [pow_succ]; ring
    _ = 2 * N := by rw [hsub_fib]; ring

private lemma two_add_le_pow {α : ℕ} (hα : 2 ≤ α) : α + 1 ≤ 2 ^ α := by
  induction α, hα using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ]; omega

private lemma exists_full_oa_two_and_suffix {b : ℕ} (hb : 1 ≤ b)
    (hH : ExistsHadamardMatrix (4 * b)) (α : ℕ) (hα : 2 ≤ α) :
    ∃ L : Fin (2 ^ α * b) → Fin (2 ^ α * b - 1) → ZMod 2,
      IsStrengthOA 2 L ∧
        IsStrengthOA α (fun r (j : Fin α) ↦ L r ⟨(2 ^ α * b - 1) - α + j.val, by
          have := two_add_le_pow hα; have := Nat.le_mul_of_pos_right (2 ^ α) hb; omega⟩) := by
  induction α, hα using Nat.le_induction with
  | base =>
    obtain ⟨A, hA⟩ := (existsHadamardMatrix_four_mul_iff_existsOA_two hb).mp hH
    let eα : ZMod 2 ≃ Fin 2 := Fintype.equivFinOfCardEq (ZMod.card 2)
    let eR : Fin (2 ^ 2 * b) ≃ Fin (4 * b) := finCongr (by ring)
    let eC : Fin (2 ^ 2 * b - 1) ≃ Fin (4 * b - 1) :=
      finCongr (by rw [show (2 ^ 2 : ℕ) = 4 by decide])
    let L : Fin (2 ^ 2 * b) → Fin (2 ^ 2 * b - 1) → ZMod 2 := fun r c ↦ eα.symm (A (eR r) (eC c))
    have hL : IsStrengthOA 2 L := (isStrengthOA_map_equiv_iff eR eC eα.symm).mpr hA
    have h4b : 4 ≤ 2 ^ 2 * b := by rw [show (2 ^ 2 : ℕ) = 4 by decide]; omega
    refine ⟨L, hL, hL.comp_col ⟨fun j : Fin 2 ↦ ⟨(2 ^ 2 * b - 1) - 2 + j.val, by omega⟩,
      fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩ (by simp)⟩
  | succ n hn ih =>
    obtain ⟨L, hL2, hLsuff⟩ := ih
    have := two_add_le_pow hn; have := Nat.le_mul_of_pos_right (2 ^ n) hb
    have hpow_mul : 2 ^ (n + 1) * b = 2 * (2 ^ n * b) := by rw [pow_succ]; ring
    let eR : Fin (2 ^ (n + 1) * b) ≃ Fin (2 * (2 ^ n * b)) := finCongr hpow_mul
    let eC : Fin (2 ^ (n + 1) * b - 1) ≃ Fin (2 * (2 ^ n * b - 1) + 1) :=
      finCongr (by rw [hpow_mul]; omega)
    let L' : Fin (2 ^ (n + 1) * b) → Fin (2 ^ (n + 1) * b - 1) → ZMod 2 :=
      fun r c ↦ oaDouble L (eR r) (eC c)
    have hcomp : (fun r (j : Fin (n + 1)) ↦
        L' r ⟨(2 ^ (n + 1) * b - 1) - (n + 1) + j.val, by rw [hpow_mul]; omega⟩) =
        fun r (j : Fin (n + 1)) ↦
          oaDouble L (eR r) ⟨(2 * (2 ^ n * b - 1) + 1) - (n + 1) + j.val, by omega⟩ := by
      ext r j; dsimp only [L', eC]; exact congrArg (oaDouble L (eR r)) (Fin.ext (by dsimp; omega))
    exact ⟨L', (isStrengthOA_comp_row_equiv_iff eR).mpr
        ((isStrengthOA_comp_col_equiv_iff eC).mpr (isStrengthOA_two_oaDouble hL2)),
      hcomp ▸ (isStrengthOA_comp_row_equiv_iff eR).mpr
        (isStrengthOA_suffix_oaDouble (show n ≤ 2 ^ n * b - 1 by omega) hLsuff)⟩

/-- Lemma 16: recursive Hadamard doubling yields an `OA(2 ^ α * b, k + α, 2, 2)` whose final `α`
columns form an `OA(2 ^ α * b, α, 2, α)` for `2 ≤ α` and `k + α < 2 ^ α * b`. -/
theorem exists_oa_two_and_suffix_oa_of_existsHadamardMatrix {b : ℕ} (hb : 1 ≤ b)
    (hH : ExistsHadamardMatrix (4 * b)) {α : ℕ} (hα : 2 ≤ α) :
    ∀ {k : ℕ}, k + α < 2 ^ α * b →
      ∃ C : Fin (2 ^ α * b) → Fin (k + α) → ZMod 2,
        IsStrengthOA 2 C ∧
          IsStrengthOA α (fun r (j : Fin α) ↦ C r (Fin.natAdd k j)) := by
  intro k hk_lt
  obtain ⟨L, hL2, hLsuff⟩ := exists_full_oa_two_and_suffix hb hH α hα
  have hle_cols : k + α ≤ 2 ^ α * b - 1 := by omega
  let eCol (c : Fin (k + α)) : Fin (2 ^ α * b - 1) :=
    if hc : c.val < k then ⟨c.val, by omega⟩ else ⟨(2 ^ α * b - 1) - α + (c.val - k), by omega⟩
  have heCol_inj : Function.Injective eCol := fun c₁ c₂ h ↦ by
    dsimp only [eCol] at h
    by_cases h1 : c₁.val < k <;> by_cases h2 : c₂.val < k <;>
      simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at h
    · exact Fin.ext h
    · omega
    · omega
    · exact Fin.ext (by omega)
  let C : Fin (2 ^ α * b) → Fin (k + α) → ZMod 2 := fun r c ↦ L r (eCol c)
  have hCsuff : (fun r (j : Fin α) ↦ C r (Fin.natAdd k j)) =
      fun r (j : Fin α) ↦ L r ⟨(2 ^ α * b - 1) - α + j.val, by
        have := two_add_le_pow hα; have := Nat.le_mul_of_pos_right (2 ^ α) hb; omega⟩ := by
    ext r j; dsimp only [C, eCol, Fin.natAdd]
    rw [dite_eq_right (show ¬ k + j.val < k by omega)]
    exact congrArg (L r) (Fin.ext (by dsimp; omega))
  exact ⟨C, hL2.comp_col ⟨eCol, heCol_inj⟩ (by simp; omega), hCsuff ▸ hLsuff⟩

/-- Theorem 7: if `1 ≤ b` and a Hadamard matrix of order `4 * b` exists,
then `ExistsRCFD (k + α) (2 ^ α * b) (2 ^ k) 2 2` for `2 ≤ α` and
`2 ^ α + α + 1 ≤ k < 2 ^ α * b - α`. -/
theorem existsRCFD_of_existsHadamardMatrix_four_mul {b α k : ℕ}
    (hb : 1 ≤ b) (hH : ExistsHadamardMatrix (4 * b))
    (hα : 2 ≤ α) (hk₁ : 2 ^ α + α + 1 ≤ k) (hk₂ : k < 2 ^ α * b - α) :
    ExistsRCFD (k + α) (2 ^ α * b) (2 ^ k) 2 2 := by
  obtain ⟨C, hC2, hCsuff⟩ :=
    exists_oa_two_and_suffix_oa_of_existsHadamardMatrix hb hH hα (show k + α < 2 ^ α * b by omega)
  exact existsRCFD_of_oa_two_and_suffix_oa hk₁ hC2 hCsuff

/-- Transpose form of Theorem 7:
`ExistsRCFD (k + α) (2 ^ k) (2 ^ α * b) 2 2`. -/
theorem existsRCFD_symm_of_existsHadamardMatrix_four_mul {b α k : ℕ}
    (hb : 1 ≤ b) (hH : ExistsHadamardMatrix (4 * b))
    (hα : 2 ≤ α) (hk₁ : 2 ^ α + α + 1 ≤ k) (hk₂ : k < 2 ^ α * b - α) :
    ExistsRCFD (k + α) (2 ^ k) (2 ^ α * b) 2 2 :=
  (existsRCFD_of_existsHadamardMatrix_four_mul hb hH hα hk₁ hk₂).symm

end Papers.arxiv_2207_02397
