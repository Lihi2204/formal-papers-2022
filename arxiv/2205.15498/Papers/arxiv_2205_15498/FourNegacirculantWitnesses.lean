module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makoto Araya, Masaaki Harada, Koji
   Momihara, "Hadamard matrices related to a certain series of ternary self-dual codes",
   arXiv:2205.15498v1, https://arxiv.org/abs/2205.15498, DOI:
   https://doi.org/10.1007/s10623-022-01127-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.Negacirculant
public import PaperLib.InformationTheory.Coding.TernarySelfDual
public import Papers.arxiv_2205_15498.NebeVillarCode

/-!
# Four-Negacirculant Witnesses for Length-60 Ternary Extremal Self-Dual Codes

Formalizes Section 5 generator data `rAᵢ, rBᵢ`, four-negacirculant codes `codeC₁, codeC₂, codeC₃`,
coordinate bijections `equivFin60QR, equivFin60P, equivFin60NV`, verified monomial equivalence
witnesses `(perm, signs, matTᵢ, matTᵢInv)`, Gram identities `A * Aᵀ + B * Bᵀ = -1`, and column
non-proportionality for `C₁, C₂, C₃` from `arXiv:2205.15498v1` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_15498

open scoped Matrix OnePoint

local instance instFactPrime59Witness : Fact (Nat.Prime 59) := ⟨by decide⟩
local instance instFactPrime29Witness : Fact (Nat.Prime 29) := ⟨by decide⟩

/-! ### 1. Four-Negacirculant Codes, Gram Identities, and Column Checks -/

private def rA₁L : List ℕ := [1, 1, 0, 2, 1, 1, 1, 2, 2, 2, 0, 1, 0, 0, 2]
private def rB₁L : List ℕ := [2, 0, 0, 2, 1, 0, 0, 1, 2, 2, 0, 1, 0, 2, 2]
private def rA₂L : List ℕ := [1, 1, 2, 2, 1, 2, 2, 1, 1, 1, 2, 1, 2, 1, 2]
private def rB₂L : List ℕ := [2, 2, 1, 2, 2, 0, 2, 2, 1, 2, 2, 2, 2, 1, 1]
private def rA₃L : List ℕ := [1, 0, 0, 1, 1, 2, 2, 0, 2, 1, 1, 0, 0, 0, 2]
private def rB₃L : List ℕ := [1, 2, 0, 0, 2, 2, 1, 1, 0, 0, 0, 0, 2, 2, 0]

/-- First negacirculant row `r_A` for `C₁`. -/
@[expose] def rA₁ : Fin 15 → ZMod 3 := ![1, 1, 0, 2, 1, 1, 1, 2, 2, 2, 0, 1, 0, 0, 2]
/-- Second negacirculant row `r_B` for `C₁`. -/
@[expose] def rB₁ : Fin 15 → ZMod 3 := ![2, 0, 0, 2, 1, 0, 0, 1, 2, 2, 0, 1, 0, 2, 2]
/-- First negacirculant row `r_A` for `C₂`. -/
@[expose] def rA₂ : Fin 15 → ZMod 3 := ![1, 1, 2, 2, 1, 2, 2, 1, 1, 1, 2, 1, 2, 1, 2]
/-- Second negacirculant row `r_B` for `C₂`. -/
@[expose] def rB₂ : Fin 15 → ZMod 3 := ![2, 2, 1, 2, 2, 0, 2, 2, 1, 2, 2, 2, 2, 1, 1]
/-- First negacirculant row `r_A` for `C₃`. -/
@[expose] def rA₃ : Fin 15 → ZMod 3 := ![1, 0, 0, 1, 1, 2, 2, 0, 2, 1, 1, 0, 0, 0, 2]
/-- Second negacirculant row `r_B` for `C₃`. -/
@[expose] def rB₃ : Fin 15 → ZMod 3 := ![1, 2, 0, 0, 2, 2, 1, 1, 0, 0, 0, 0, 2, 2, 0]

/-- Systematic `30 × 60` generator matrix of `C₁`. -/
@[expose] def genMatrixC₁ : Matrix (Fin 30) (Fin 60) (ZMod 3) :=
  CodingTheory.fourNegacirculantMatrix (Matrix.negacirculant rA₁) (Matrix.negacirculant rB₁)
/-- Systematic `30 × 60` generator matrix of `C₂`. -/
@[expose] def genMatrixC₂ : Matrix (Fin 30) (Fin 60) (ZMod 3) :=
  CodingTheory.fourNegacirculantMatrix (Matrix.negacirculant rA₂) (Matrix.negacirculant rB₂)
/-- Systematic `30 × 60` generator matrix of `C₃`. -/
@[expose] def genMatrixC₃ : Matrix (Fin 30) (Fin 60) (ZMod 3) :=
  CodingTheory.fourNegacirculantMatrix (Matrix.negacirculant rA₃) (Matrix.negacirculant rB₃)
/-- Four-negacirculant ternary code `C₁` of length `60`. -/
@[expose] def codeC₁ : TauCeti.LinearCode (ZMod 3) (Fin 60) :=
  CodingTheory.fourNegacirculantCode (Matrix.negacirculant rA₁) (Matrix.negacirculant rB₁)
/-- Four-negacirculant ternary code `C₂` of length `60`. -/
@[expose] def codeC₂ : TauCeti.LinearCode (ZMod 3) (Fin 60) :=
  CodingTheory.fourNegacirculantCode (Matrix.negacirculant rA₂) (Matrix.negacirculant rB₂)
/-- Four-negacirculant ternary code `C₃` of length `60`. -/
@[expose] def codeC₃ : TauCeti.LinearCode (ZMod 3) (Fin 60) :=
  CodingTheory.fourNegacirculantCode (Matrix.negacirculant rA₃) (Matrix.negacirculant rB₃)

theorem genMatrixC₁_def : genMatrixC₁ = CodingTheory.fourNegacirculantMatrix
    (Matrix.negacirculant rA₁) (Matrix.negacirculant rB₁) := rfl
theorem genMatrixC₂_def : genMatrixC₂ = CodingTheory.fourNegacirculantMatrix
    (Matrix.negacirculant rA₂) (Matrix.negacirculant rB₂) := rfl
theorem genMatrixC₃_def : genMatrixC₃ = CodingTheory.fourNegacirculantMatrix
    (Matrix.negacirculant rA₃) (Matrix.negacirculant rB₃) := rfl
theorem codeC₁_def : codeC₁ = genMatrixC₁.generatedBy := rfl
theorem codeC₂_def : codeC₂ = genMatrixC₂.generatedBy := rfl
theorem codeC₃_def : codeC₃ = genMatrixC₃.generatedBy := rfl

private def dotNatList : List ℕ → List ℕ → ℕ
  | a :: as, b :: bs => a * b + dotNatList as bs
  | _, _ => 0

private lemma dotNatList_eq_sum {n : ℕ} {la lb : List ℕ} (hla : la.length = n)
    (hlb : lb.length = n) (f g : Fin n → ℕ) (hf : ∀ i : Fin n, la.getD i.1 0 = f i)
    (hg : ∀ i : Fin n, lb.getD i.1 0 = g i) :
    dotNatList la lb = ∑ i : Fin n, f i * g i := by
  induction n generalizing la lb with
  | zero =>
    rcases List.length_eq_zero_iff.mp hla with rfl
    rcases List.length_eq_zero_iff.mp hlb with rfl; rfl
  | succ m ih =>
    rcases la with _ | ⟨a, as⟩; · simp at hla
    rcases lb with _ | ⟨b, bs⟩; · simp at hlb
    rw [dotNatList, show a = f 0 from by simpa using hf 0,
      show b = g 0 from by simpa using hg 0, Fin.sum_univ_succ,
      ih (by simpa using hla) (by simpa using hlb) (fun i ↦ f i.succ) (fun i ↦ g i.succ)
        (fun i ↦ by simpa using hf i.succ) (fun i ↦ by simpa using hg i.succ)]

private lemma getD_ofFn {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    (List.ofFn f).getD i.1 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), List.getElem_ofFn]; rfl

private def negaNat (l : List ℕ) (i j : ℕ) : ℕ :=
  if i ≤ j then l.getD (j - i) 0 else (3 - l.getD (j + 15 - i) 0) % 3

private def fourNegaNat (lA lB : List ℕ) (i j : ℕ) : ℕ :=
  if j < 30 then if i = j then 1 else 0
  else if j < 45 then
    if i < 15 then negaNat lA i (j - 30) else (3 - negaNat lB (j - 30) (i - 15)) % 3
  else if i < 15 then negaNat lB i (j - 45) else negaNat lA (j - 45) (i - 15)

private lemma zmod3_neg_cast {x : ℕ} (hx : x < 3) : (-(x : ZMod 3)) = ((3 - x : ℕ) : ZMod 3) := by
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;> decide

private lemma negaNat_lt (l : List ℕ) (hl : ∀ k : Fin 15, l.getD k.1 0 < 3) {i j : ℕ}
    (hi : i < 15) (hj : j < 15) : negaNat l i j < 3 := by
  by_cases h : i ≤ j
  · simpa [negaNat, h] using hl ⟨j - i, by omega⟩
  · simp [negaNat, h, Nat.mod_lt]

private lemma negaNat_cast (l : List ℕ) (hl : ∀ k : Fin 15, l.getD k.1 0 < 3) (i j : Fin 15) :
    Matrix.negacirculant (fun k ↦ (l.getD k.1 0 : ZMod 3)) i j =
      (negaNat l i.1 j.1 : ZMod 3) := by
  rw [Matrix.negacirculant_apply, negaNat]
  by_cases h : i ≤ j
  · have h1 : i.1 ≤ j.1 := h; simp [h, h1, Fin.sub_val_of_le h]
  · have h1 : ¬i.1 ≤ j.1 := h
    have hsub : (j - i).1 = j.1 + 15 - i.1 := by
      rw [Fin.coe_sub_iff_lt.mpr (lt_of_not_ge h)]; omega
    simp only [h, h1, ↓reduceIte, hsub, ZMod.natCast_mod]
    exact zmod3_neg_cast (hl ⟨_, by omega⟩)

private lemma fourNegaNat_lt (lA lB : List ℕ) (hlA : ∀ k : Fin 15, lA.getD k.1 0 < 3)
    (hlB : ∀ k : Fin 15, lB.getD k.1 0 < 3) {i j : ℕ} (hi : i < 30) (hj : j < 60) :
    fourNegaNat lA lB i j < 3 := by
  dsimp [fourNegaNat]; split_ifs
  · decide
  · decide
  · exact negaNat_lt _ hlA (by omega) (by omega)
  · exact Nat.mod_lt _ (by decide)
  · exact negaNat_lt _ hlB (by omega) (by omega)
  · exact negaNat_lt _ hlA (by omega) (by omega)

private lemma fourNegaNat_cast (lA lB : List ℕ) (rA rB : Fin 15 → ZMod 3)
    (hrA : ∀ k, rA k = (lA.getD k.1 0 : ZMod 3)) (hrB : ∀ k, rB k = (lB.getD k.1 0 : ZMod 3))
    (hlA : ∀ k : Fin 15, lA.getD k.1 0 < 3) (hlB : ∀ k : Fin 15, lB.getD k.1 0 < 3)
    (i : Fin 30) (j : Fin 60) :
    CodingTheory.fourNegacirculantMatrix (Matrix.negacirculant rA)
      (Matrix.negacirculant rB) i j = (fourNegaNat lA lB i.1 j.1 : ZMod 3) := by
  obtain rfl := funext hrA; obtain rfl := funext hrB; dsimp [fourNegaNat]
  by_cases hj30 : j.1 < 30
  · rw [CodingTheory.fourNegacirculantMatrix_apply_left _ _ _ hj30]
    simp only [hj30, ↓reduceIte]; split_ifs <;> simp [*]
  · by_cases hj45 : j.1 < 45 <;> by_cases hi15 : i.1 < 15
    · rw [CodingTheory.fourNegacirculantMatrix_apply_topLeft _ _ hi15 (by omega) hj45,
        negaNat_cast lA hlA]; simp [hj30, hj45, hi15]
    · rw [CodingTheory.fourNegacirculantMatrix_apply_botLeft _ _ (by omega) (by omega) hj45,
        negaNat_cast lB hlB]
      simp only [hj30, hj45, hi15, ↓reduceIte, ZMod.natCast_mod]
      exact zmod3_neg_cast (negaNat_lt _ hlB (by omega) (by omega))
    · rw [CodingTheory.fourNegacirculantMatrix_apply_topRight _ _ hi15 (by omega),
        negaNat_cast lB hlB]; simp [hj30, hj45, hi15]
    · rw [CodingTheory.fourNegacirculantMatrix_apply_botRight _ _ (by omega) (by omega),
        negaNat_cast lA hlA]; simp [hj30, hj45, hi15]

private lemma gram_eq_neg_one_of_check (lA lB : List ℕ) (rA rB : Fin 15 → ZMod 3)
    (hrA : ∀ k, rA k = (lA.getD k.1 0 : ZMod 3)) (hrB : ∀ k, rB k = (lB.getD k.1 0 : ZMod 3))
    (hlA_len : lA.length = 15) (hlB_len : lB.length = 15)
    (hlA : ∀ k : Fin 15, lA.getD k.1 0 < 3) (hlB : ∀ k : Fin 15, lB.getD k.1 0 < 3)
    (hchk : (List.finRange 15).all (fun j ↦ (dotNatList lA (List.ofFn fun k : Fin 15 ↦
      negaNat lA j.1 k.1) + dotNatList lB (List.ofFn fun k : Fin 15 ↦ negaNat lB j.1 k.1)) % 3
        == if j.1 = 0 then 2 else 0) = true) :
    Matrix.negacirculant rA * (Matrix.negacirculant rA)ᵀ +
      Matrix.negacirculant rB * (Matrix.negacirculant rB)ᵀ = -1 := by
  obtain rfl := funext hrA; obtain rfl := funext hrB
  rw [Matrix.negacirculant_transpose, Matrix.negacirculant_transpose,
    Matrix.negacirculant_mul_negacirculant, Matrix.negacirculant_mul_negacirculant,
    ← Matrix.negacirculant_add, ← Matrix.negacirculant_ite_one 15 (ZMod 3),
    ← Matrix.negacirculant_neg, Matrix.negacirculant_inj]
  ext j
  have hj := beq_iff_eq.mp (List.all_eq_true.mp hchk j (List.mem_finRange j))
  have hA := dotNatList_eq_sum hlA_len List.length_ofFn (fun k ↦ lA.getD k.1 0)
    (fun k ↦ negaNat lA j.1 k.1) (fun _ ↦ rfl) (fun k ↦ getD_ofFn _ k)
  have hB := dotNatList_eq_sum hlB_len List.length_ofFn (fun k ↦ lB.getD k.1 0)
    (fun k ↦ negaNat lB j.1 k.1) (fun _ ↦ rfl) (fun k ↦ getD_ofFn _ k)
  simp only [Pi.add_apply, Pi.neg_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
    ← Matrix.negacirculant_transpose]
  have hsum : ∑ k : Fin 15, (lA.getD k.1 0 : ZMod 3) * Matrix.negacirculant
      (fun m ↦ (lA.getD m.1 0 : ZMod 3)) j k + ∑ k : Fin 15, (lB.getD k.1 0 : ZMod 3) *
      Matrix.negacirculant (fun m ↦ (lB.getD m.1 0 : ZMod 3)) j k = ((dotNatList lA (List.ofFn
      fun k : Fin 15 ↦ negaNat lA j.1 k.1) + dotNatList lB (List.ofFn fun k : Fin 15 ↦
      negaNat lB j.1 k.1) : ℕ) : ZMod 3) := by
    rw [hA, hB]; push_cast
    simp only [negaNat_cast _ hlA, negaNat_cast _ hlB]
  rw [hsum, ← ZMod.natCast_mod, hj]
  by_cases hj0 : j = 0
  · simp only [hj0, Fin.val_zero, ↓reduceIte, Nat.cast_ofNat]; decide
  · simp [hj0]

theorem negacirculant_gram_eq_neg_one_C₁ : Matrix.negacirculant rA₁ * (Matrix.negacirculant rA₁)ᵀ
    + Matrix.negacirculant rB₁ * (Matrix.negacirculant rB₁)ᵀ = -1 :=
  gram_eq_neg_one_of_check rA₁L rB₁L rA₁ rB₁ (by decide) (by decide) rfl rfl (by decide)
    (by decide) (by decide +kernel)
theorem negacirculant_gram_eq_neg_one_C₂ : Matrix.negacirculant rA₂ * (Matrix.negacirculant rA₂)ᵀ
    + Matrix.negacirculant rB₂ * (Matrix.negacirculant rB₂)ᵀ = -1 :=
  gram_eq_neg_one_of_check rA₂L rB₂L rA₂ rB₂ (by decide) (by decide) rfl rfl (by decide)
    (by decide) (by decide +kernel)
theorem negacirculant_gram_eq_neg_one_C₃ : Matrix.negacirculant rA₃ * (Matrix.negacirculant rA₃)ᵀ
    + Matrix.negacirculant rB₃ * (Matrix.negacirculant rB₃)ᵀ = -1 :=
  gram_eq_neg_one_of_check rA₃L rB₃L rA₃ rB₃ (by decide) (by decide) rfl rfl (by decide)
    (by decide) (by decide +kernel)

private lemma col_ne_zero_of_rA0 {rA rB : Fin 15 → ZMod 3} (hr0 : rA 0 = 1) (j : Fin 60) :
    (CodingTheory.fourNegacirculantMatrix (n := 15) (Matrix.negacirculant rA)
      (Matrix.negacirculant rB)).col j ≠ 0 := by
  intro hz
  by_cases hj30 : j.1 < 30
  · have he := congrFun hz ⟨j.1, hj30⟩
    simp only [Matrix.col_apply, Pi.zero_apply] at he
    rw [CodingTheory.fourNegacirculantMatrix_apply_left (n := 15) _ _ _ hj30] at he
    simp at he
  · let r : Fin 30 := ⟨j.1 - 30, by omega⟩
    have hr30 : r.1 = j.1 - 30 := rfl
    have he := congrFun hz r
    simp only [Matrix.col_apply, Pi.zero_apply] at he
    by_cases hj45 : j.1 < 45
    · have hr15 : r.1 < 15 := by rw [hr30]; omega
      rw [CodingTheory.fourNegacirculantMatrix_apply_topLeft (n := 15) _ _ hr15
        (by omega) hj45] at he
      have hidx : (⟨r.1, hr15⟩ : Fin 15) = ⟨j.1 - 30, by omega⟩ := Fin.ext hr30
      simp [hidx, Matrix.negacirculant_apply, sub_self, hr0] at he
    · have hr15 : 15 ≤ r.1 := by rw [hr30]; omega
      rw [CodingTheory.fourNegacirculantMatrix_apply_botRight (n := 15) _ _ hr15 (by omega)] at he
      have hidx : (⟨j.1 - 45, by omega⟩ : Fin 15) = ⟨r.1 - 15, by omega⟩ :=
        Fin.ext (by dsimp [r]; omega)
      simp [hidx, Matrix.negacirculant_apply, sub_self, hr0] at he

theorem col_ne_zero_C₁ (j : Fin 60) : genMatrixC₁.col j ≠ 0 := col_ne_zero_of_rA0 rfl j
theorem col_ne_zero_C₂ (j : Fin 60) : genMatrixC₂.col j ≠ 0 := col_ne_zero_of_rA0 rfl j
theorem col_ne_zero_C₃ (j : Fin 60) : genMatrixC₃.col j ≠ 0 := col_ne_zero_of_rA0 rfl j

private def packCol4 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => f k + 4 * packCol4 f k

private lemma packCol4_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) :
    packCol4 f n = packCol4 g n := by
  induction n with
  | zero => rfl
  | succ m ih => rw [packCol4, packCol4, h m (Nat.lt_succ_self m), ih (fun i hi ↦ h i (by omega))]

private def colKeyNat (lA lB : List ℕ) (j : ℕ) : ℕ :=
  min (packCol4 (fun i ↦ fourNegaNat lA lB i j) 30)
      (packCol4 (fun i ↦ (2 * fourNegaNat lA lB i j) % 3) 30)

private lemma no_col_proportional_of_check (lA lB : List ℕ) (rA rB : Fin 15 → ZMod 3)
    (hrA : ∀ k, rA k = (lA.getD k.1 0 : ZMod 3)) (hrB : ∀ k, rB k = (lB.getD k.1 0 : ZMod 3))
    (hlA : ∀ k : Fin 15, lA.getD k.1 0 < 3) (hlB : ∀ k : Fin 15, lB.getD k.1 0 < 3)
    (hnz : ∀ j : Fin 60, (CodingTheory.fourNegacirculantMatrix (n := 15)
      (Matrix.negacirculant rA) (Matrix.negacirculant rB)).col j ≠ 0)
    (hpw : (List.ofFn fun j : Fin 60 ↦ colKeyNat lA lB j.1).Nodup) {j₁ j₂ : Fin 60}
    {c : ZMod 3} (h : (CodingTheory.fourNegacirculantMatrix (n := 15) (Matrix.negacirculant rA)
      (Matrix.negacirculant rB)).col j₁ = c • (CodingTheory.fourNegacirculantMatrix (n := 15)
      (Matrix.negacirculant rA) (Matrix.negacirculant rB)).col j₂) : j₁ = j₂ := by
  have hc : c ≠ 0 := fun hc0 ↦ hnz j₁ (by simpa [hc0] using h)
  have heq (i : ℕ) (hi : i < 30) : fourNegaNat lA lB i j₁.1 =
      (c.val * fourNegaNat lA lB i j₂.1) % 3 := by
    have hhi := congr_arg ZMod.val (congrFun h ⟨i, hi⟩)
    simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul,
      fourNegaNat_cast lA lB rA rB hrA hrB hlA hlB] at hhi
    rwa [ZMod.val_natCast_of_lt (fourNegaNat_lt _ _ hlA hlB hi j₁.2),
      ZMod.val_mul, ZMod.val_natCast_of_lt (fourNegaNat_lt _ _ hlA hlB hi j₂.2)] at hhi
  have hk : colKeyNat lA lB j₁.1 = colKeyNat lA lB j₂.1 := by
    rcases (by decide : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = 2) c hc with rfl | rfl
    · have hf (i : ℕ) (hi : i < 30) : fourNegaNat lA lB i j₁.1 = fourNegaNat lA lB i j₂.1 := by
        have h1 := heq i hi; rw [show (1 : ZMod 3).val = 1 from rfl, Nat.one_mul,
          Nat.mod_eq_of_lt (fourNegaNat_lt _ _ hlA hlB hi j₂.2)] at h1; exact h1
      simp only [colKeyNat, packCol4_congr hf,
        packCol4_congr (fun i hi ↦ congrArg (fun x ↦ (2 * x) % 3) (hf i hi))]
    · have hf1 (i : ℕ) (hi : i < 30) :
          fourNegaNat lA lB i j₁.1 = (2 * fourNegaNat lA lB i j₂.1) % 3 := heq i hi
      have hf2 (i : ℕ) (hi : i < 30) :
          (2 * fourNegaNat lA lB i j₁.1) % 3 = fourNegaNat lA lB i j₂.1 := by
        rw [hf1 i hi]; have := fourNegaNat_lt _ _ hlA hlB hi j₂.2; omega
      simp only [colKeyNat, packCol4_congr hf1, packCol4_congr hf2, min_comm]
  have hk_get : (List.ofFn fun j : Fin 60 ↦ colKeyNat lA lB j.1)[j₁.1]'(by simp) =
      (List.ofFn fun j : Fin 60 ↦ colKeyNat lA lB j.1)[j₂.1]'(by simp) := by
    rw [List.getElem_ofFn, List.getElem_ofFn]; exact hk
  exact Fin.ext ((hpw.getElem_inj_iff (hi := by simp) (hj := by simp)).mp hk_get)

theorem no_col_proportional_C₁ {j₁ j₂ : Fin 60} {c : ZMod 3}
    (h : genMatrixC₁.col j₁ = c • genMatrixC₁.col j₂) : j₁ = j₂ :=
  no_col_proportional_of_check rA₁L rB₁L rA₁ rB₁ (by decide) (by decide) (by decide) (by decide)
    col_ne_zero_C₁ (by decide +kernel) h
theorem no_col_proportional_C₂ {j₁ j₂ : Fin 60} {c : ZMod 3}
    (h : genMatrixC₂.col j₁ = c • genMatrixC₂.col j₂) : j₁ = j₂ :=
  no_col_proportional_of_check rA₂L rB₂L rA₂ rB₂ (by decide) (by decide) (by decide) (by decide)
    col_ne_zero_C₂ (by decide +kernel) h
theorem no_col_proportional_C₃ {j₁ j₂ : Fin 60} {c : ZMod 3}
    (h : genMatrixC₃.col j₁ = c • genMatrixC₃.col j₂) : j₁ = j₂ :=
  no_col_proportional_of_check rA₃L rB₃L rA₃ rB₃ (by decide) (by decide) (by decide) (by decide)
    col_ne_zero_C₃ (by decide +kernel) h

/-! ### 2. Index Bijections and Basis Row Selections -/

/-- Canonical bijection `OnePoint (ZMod n) ≃ Fin (n + 1)` (`coe x ↦ x.val`, `∞ ↦ n`). -/
@[expose] def equivFinOnePointLast (n : ℕ) [NeZero n] : OnePoint (ZMod n) ≃ Fin (n + 1) where
  toFun | ∞ => ⟨n, Nat.lt_succ_self n⟩ | (x : ZMod n) => ⟨x.val, by have := x.val_lt; omega⟩
  invFun j := if hj : j.1 < n then ((j.1 : ZMod n) : OnePoint (ZMod n)) else ∞
  left_inv z := by cases z using OnePoint.rec with | infty => simp | coe x => simp [x.val_lt]
  right_inv j := Fin.ext (by
    by_cases hj : j.1 < n
    · simp [hj, ZMod.val_natCast_of_lt hj]
    · simp [hj]; omega)

/-- Canonical bijection `OnePoint (ZMod 59) ≃ Fin 60` (`coe x ↦ x.val`, `∞ ↦ 59`). -/
@[expose] def equivFin60QR : OnePoint (ZMod 59) ≃ Fin 60 := equivFinOnePointLast 59

@[simp, grind =] theorem equivFin60QR_infty : equivFin60QR ∞ = 59 := rfl
@[simp, grind =] theorem equivFin60QR_coe (x : ZMod 59) :
    (equivFin60QR (x : OnePoint (ZMod 59))).1 = x.val := rfl
@[simp, grind =] theorem equivFin60QR_symm_last : equivFin60QR.symm 59 = ∞ := rfl
@[simp, grind =] theorem equivFin60QR_symm_of_lt {j : Fin 60} (hj : j.1 < 59) :
    equivFin60QR.symm j = ((j.1 : ZMod 59) : OnePoint (ZMod 59)) := by
  simp [equivFin60QR, equivFinOnePointLast, hj]

/-- Canonical bijection `OnePoint (ZMod 29) ≃ Fin 30` (`coe x ↦ x.val`, `∞ ↦ 29`). -/
@[expose] def equivFin30P : OnePoint (ZMod 29) ≃ Fin 30 := equivFinOnePointLast 29

/-- Canonical bijection `OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29) ≃ Fin 60`. -/
@[expose] def equivFin60P : OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29) ≃ Fin 60 where
  toFun | Sum.inl z => ⟨(equivFin30P z).1, by omega⟩
        | Sum.inr z => ⟨30 + (equivFin30P z).1, by omega⟩
  invFun j := if hj : j.1 < 30 then Sum.inl (equivFin30P.symm ⟨j.1, hj⟩)
    else Sum.inr (equivFin30P.symm ⟨j.1 - 30, by omega⟩)
  left_inv x := by rcases x with z | z <;> simp [(equivFin30P z).isLt]
  right_inv j := Fin.ext (by by_cases hj : j.1 < 30 <;> simp [hj]; omega)

@[simp, grind =] theorem equivFin60P_inl (z : OnePoint (ZMod 29)) :
    (equivFin60P (Sum.inl z)).1 = (equivFin30P z).1 := rfl
@[simp, grind =] theorem equivFin60P_inr (z : OnePoint (ZMod 29)) :
    (equivFin60P (Sum.inr z)).1 = 30 + (equivFin30P z).1 := rfl

/-- Canonical bijection `OnePoint (ZMod 29) ≃ Fin 30` (`∞ ↦ 0`, `coe x ↦ 1 + x.val`). -/
@[expose] def equivFin30NV : OnePoint (ZMod 29) ≃ Fin 30 where
  toFun | ∞ => ⟨0, by omega⟩ | (x : ZMod 29) => ⟨x.val + 1, by have := x.val_lt; omega⟩
  invFun i := if i.1 = 0 then ∞ else (((i.1 - 1 : ℕ) : ZMod 29) : OnePoint (ZMod 29))
  left_inv z := by cases z using OnePoint.rec with | infty => simp | coe x => simp
  right_inv i := Fin.ext (by
    by_cases hi : i.1 = 0 <;> simp [hi, ZMod.val_natCast_of_lt (by omega : i.1 - 1 < 29)]; omega)

/-- Canonical bijection `Bool × OnePoint (ZMod 29) ≃ Fin 60` (`false ↦ 0..29`). -/
@[expose] def equivFin60NV : Bool × OnePoint (ZMod 29) ≃ Fin 60 where
  toFun | (false, z) => ⟨(equivFin30NV z).1, by omega⟩
        | (true, z) => ⟨30 + (equivFin30NV z).1, by omega⟩
  invFun j := if hj : j.1 < 30 then (false, equivFin30NV.symm ⟨j.1, hj⟩)
    else (true, equivFin30NV.symm ⟨j.1 - 30, by omega⟩)
  left_inv x := by rcases x with ⟨_ | _, z⟩ <;> simp [(equivFin30NV z).isLt]
  right_inv j := Fin.ext (by by_cases hj : j.1 < 30 <;> simp [hj]; omega)

/-- Basis row selection `0..29` for `extendedQRMatrix (ZMod 59)`. -/
@[expose] def rowsQR (i : Fin 30) : OnePoint (ZMod 59) := equivFin60QR.symm ⟨i.1, by omega⟩
/-- Basis row selection `0..29` (`coe 0..28, ∞`) for `plessSymmetryMatrix (ZMod 29)`. -/
@[expose] def rowsP (i : Fin 30) : OnePoint (ZMod 29) := equivFin30P.symm i
/-- Basis row selection `1..30` for `nvGenMatrix 29 1`. -/
@[expose] def rowsNV (i : Fin 30) : Bool × OnePoint (ZMod 29) :=
  equivFin60NV.symm ⟨i.1 + 1, by omega⟩

/-! ### 3. Fast Pure-List Matrix Checker and Character Lookup Tables -/

private def unpack4 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => (n % 4) :: unpack4 k (n / 4)

private lemma length_unpack4 (k n : ℕ) : (unpack4 k n).length = k := by
  induction k generalizing n <;> simp [unpack4, *]

private lemma getD_unpack4 {k i : ℕ} (n : ℕ) (hi : i < k) :
    (unpack4 k n).getD i 0 = (n / 4 ^ i) % 4 := by
  induction k generalizing n i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero => simp [unpack4]
    | succ j =>
      rw [unpack4, List.getD_cons_succ, ih (n / 4) (by omega), Nat.div_div_eq_div_mul, pow_succ']

private def checkRowCols (ra : List ℕ) : List (List ℕ) → List ℕ → Bool
  | cb :: cbs, c :: cs => (dotNatList ra cb % 3 == c % 3) && checkRowCols ra cbs cs
  | [], [] => true
  | _, _ => false

private def checkMatLists : List (List ℕ) → List (List ℕ) → List (List ℕ) → Bool
  | ra :: ras, colsB, rc :: rcs => checkRowCols ra colsB rc && checkMatLists ras colsB rcs
  | [], _, [] => true
  | _, _, _ => false

private lemma checkRowCols_sound (ra : List ℕ) (colsB : List (List ℕ)) (rc : List ℕ)
    (h : checkRowCols ra colsB rc = true) (j : ℕ) (hj1 : j < colsB.length)
    (hj2 : j < rc.length) : dotNatList ra colsB[j] % 3 = rc[j] % 3 := by
  induction colsB generalizing rc j with
  | nil => simp at hj1
  | cons cb cbs ih =>
    rcases rc with _ | ⟨c, cs⟩; · simp at hj2
    simp only [checkRowCols, Bool.and_eq_true, beq_iff_eq] at h
    cases j with
    | zero => exact h.1
    | succ j' => exact ih cs h.2 j' (by simpa using hj1) (by simpa using hj2)

private lemma checkMatLists_sound (rA colsB rC : List (List ℕ))
    (h : checkMatLists rA colsB rC = true) (i : ℕ) (hi1 : i < rA.length)
    (hi2 : i < rC.length) : checkRowCols rA[i] colsB rC[i] = true := by
  induction rA generalizing rC i with
  | nil => simp at hi1
  | cons ra ras ih =>
    rcases rC with _ | ⟨rc, rcs⟩; · simp at hi2
    simp only [checkMatLists, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i' => exact ih rcs h.2 i' (by simpa using hi1) (by simpa using hi2)

private lemma matrix_mul_eq_of_checkNat {m : ℕ}
    (A : Matrix (Fin 30) (Fin 30) (ZMod 3)) (B C : Matrix (Fin 30) (Fin m) (ZMod 3))
    (rowA : ℕ → List ℕ) (fA fB fC : ℕ → ℕ → ℕ)
    (hA_len : ∀ i < 30, (rowA i).length = 30)
    (hA_get : ∀ i k : Fin 30, (rowA i.1).getD k.1 0 = fA i.1 k.1)
    (hA : ∀ i k : Fin 30, A i k = (fA i.1 k.1 : ZMod 3))
    (hB : ∀ (k : Fin 30) (j : Fin m), B k j = (fB k.1 j.1 : ZMod 3))
    (hC : ∀ (i : Fin 30) (j : Fin m), C i j = (fC i.1 j.1 : ZMod 3))
    (hchk : checkMatLists (List.ofFn fun i : Fin 30 ↦ rowA i.1)
      (List.ofFn fun j : Fin m ↦ List.ofFn fun k : Fin 30 ↦ fB k.1 j.1)
      (List.ofFn fun i : Fin 30 ↦ List.ofFn fun j : Fin m ↦ fC i.1 j.1) = true) : A * B = C := by
  ext i j
  have hi1 : i.1 < (List.ofFn fun i : Fin 30 ↦ rowA i.1).length := by
    rw [List.length_ofFn]; exact i.2
  have hi2 : i.1 < (List.ofFn fun i : Fin 30 ↦ List.ofFn fun j : Fin m ↦ fC i.1 j.1).length := by
    rw [List.length_ofFn]; exact i.2
  have hrow := checkMatLists_sound _ _ _ hchk i.1 hi1 hi2
  rw [List.getElem_ofFn, List.getElem_ofFn] at hrow
  have hj1 : j.1 < (List.ofFn fun j : Fin m ↦ List.ofFn fun k : Fin 30 ↦ fB k.1 j.1).length := by
    rw [List.length_ofFn]; exact j.2
  have hj2 : j.1 < (List.ofFn fun j : Fin m ↦ fC i.1 j.1).length := by
    rw [List.length_ofFn]; exact j.2
  have hij := checkRowCols_sound _ _ _ hrow j.1 hj1 hj2
  rw [List.getElem_ofFn, List.getElem_ofFn] at hij
  rw [dotNatList_eq_sum (hA_len i.1 i.2) List.length_ofFn (fun k ↦ fA i.1 k.1)
    (fun k ↦ fB k.1 j.1) (hA_get i) (fun k ↦ getD_ofFn _ k)] at hij
  rw [Matrix.mul_apply, hC i j]
  have hcast : ∑ k : Fin 30, A i k * B k j =
      ((∑ k : Fin 30, fA i.1 k.1 * fB k.1 j.1 : ℕ) : ZMod 3) := by
    push_cast; exact Finset.sum_congr rfl fun k _ ↦ by rw [hA i k, hB k j]
  rw [hcast, ← ZMod.natCast_mod, hij, ZMod.natCast_mod]

/-- Decode `30` base-4 digits from `rows.getD i.1 0` as a `30 × 30` matrix over `ZMod 3`. -/
@[expose] def matOfPackedRows30 (rows : List ℕ) : Matrix (Fin 30) (Fin 30) (ZMod 3) :=
  Matrix.of fun i j ↦ (((rows.getD i.1 0 / 4 ^ j.1) % 4 : ℕ) : ZMod 3)

/-- Construct `Equiv.Perm (Fin 60)` from paired forward and inverse `List ℕ` lookup tables. -/
@[expose] def permOfLists60 (fwd inv : List ℕ)
    (hL : ∀ j : Fin 60, (inv.getD (fwd.getD j.1 0 % 60) 0) % 60 = j.1)
    (hR : ∀ j : Fin 60, (fwd.getD (inv.getD j.1 0 % 60) 0) % 60 = j.1) :
    Equiv.Perm (Fin 60) where
  toFun j := ⟨fwd.getD j.1 0 % 60, Nat.mod_lt _ (by decide)⟩
  invFun j := ⟨inv.getD j.1 0 % 60, Nat.mod_lt _ (by decide)⟩
  left_inv j := Fin.ext (hL j)
  right_inv j := Fin.ext (hR j)

/-- Decode a 60-bit sign mask into `Fin 60 → (ZMod 3)ˣ` (`1` bit ↦ `-1`, `0` bit ↦ `1`). -/
@[expose] def signsOfMask60 (mask : ℕ) (j : Fin 60) : (ZMod 3)ˣ :=
  if mask.testBit j.1 then -1 else 1

private def qr59Table : List ℕ :=
  [0, 1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 1, 1, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1,
    2, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 2, 1, 2, 2, 2, 1, 2]
private def qr29Table : List ℕ :=
  [0, 1, 2, 2, 1, 1, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 1, 2, 1, 1, 1, 1, 2, 2, 1]
private def nv29Table : List ℕ :=
  [0, 1, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 1, 0, 2, 1, 1, 1, 0, 0, 2]

private lemma nv29Table_lt : ∀ k : Fin 29, nv29Table.getD k.1 0 < 3 := by decide

private lemma quadraticChar_zmod_eq_ite_pow {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (x : ZMod p) :
    quadraticChar (ZMod p) x = if x = 0 then 0 else if x ^ (p / 2) = 1 then 1 else -1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    have hpow := quadraticChar_eq_pow_of_char_ne_two' hchar x; rw [ZMod.card p] at hpow
    have hne : (-1 : ZMod p) ≠ 1 := Ring.neg_one_ne_one_of_char_ne_two hchar
    rcases quadraticChar_dichotomy hx with h1 | hm1
    · rw [h1] at hpow ⊢; simp [← hpow]
    · rw [hm1] at hpow ⊢; simp [show x ^ (p / 2) ≠ 1 from by rw [← hpow]; simpa using hne]

private lemma quadraticChar_59_cast (x : ZMod 59) :
    (quadraticChar (ZMod 59) x : ZMod 3) = ((qr59Table.getD x.val 0 : ℕ) : ZMod 3) := by
  rw [quadraticChar_zmod_eq_ite_pow (by decide : (59 : ℕ) ≠ 2)]
  exact (by decide +kernel : ∀ y : ZMod 59,
    ((if y = 0 then (0 : ℤ) else if y ^ 29 = 1 then 1 else -1 : ℤ) : ZMod 3) =
      ((qr59Table.getD y.val 0 : ℕ) : ZMod 3)) x

private lemma quadraticChar_29_cast (x : ZMod 29) :
    (quadraticChar (ZMod 29) x : ZMod 3) = ((qr29Table.getD x.val 0 : ℕ) : ZMod 3) := by
  rw [quadraticChar_zmod_eq_ite_pow (by decide : (29 : ℕ) ≠ 2)]
  exact (by decide +kernel : ∀ y : ZMod 29,
    ((if y = 0 then (0 : ℤ) else if y ^ 14 = 1 then 1 else -1 : ℤ) : ZMod 3) =
      ((qr29Table.getD y.val 0 : ℕ) : ZMod 3)) x

private lemma quarticEntry_29_cast (x : ZMod 29) :
    (quarticEntry 29 x : ZMod 3) = ((nv29Table.getD x.val 0 : ℕ) : ZMod 3) := by
  rw [quarticEntry_eq_ite_pow (by decide : 29 % 8 = 5)]
  exact (by decide +kernel : ∀ y : ZMod 29,
    ((if y = 0 then (0 : ℤ) else if y ^ 7 = 1 then 1 else if y ^ 7 = -1 then -1 else 0 : ℤ) :
      ZMod 3) = ((nv29Table.getD y.val 0 : ℕ) : ZMod 3)) x

/-! ### 4. Equivalence Witnesses `(perm, signs, T, T⁻¹)` and Matrix Verifications -/

/-- Forward permutation lookup list for `permQRToC₁`. -/
@[expose] def fwdPerm1List : List ℕ := [59, 49, 55, 5, 37, 41, 13, 58, 50, 36, 8, 12, 44,
  53, 0, 3, 29, 51, 27, 14, 11, 6, 39, 52, 7, 32, 25, 23, 31, 9, 43, 38, 35, 22, 57, 20, 46,
  40, 18, 26, 24, 17, 42, 56, 10, 4, 34, 16, 1, 48, 33, 15, 45, 28, 30, 47, 54, 2, 19, 21]
/-- Inverse permutation lookup list for `permQRToC₁`. -/
@[expose] def invPerm1List : List ℕ := [14, 48, 57, 15, 45, 3, 21, 24, 10, 29, 44, 20, 11,
  6, 19, 51, 47, 41, 38, 58, 35, 59, 33, 27, 40, 26, 39, 18, 53, 16, 54, 28, 25, 50, 46, 32,
  9, 4, 31, 22, 37, 5, 42, 30, 12, 52, 36, 55, 49, 1, 8, 17, 23, 13, 56, 2, 43, 34, 7, 0]
/-- Packed base-4 rows of `matT₁`. -/
@[expose] def matT₁Rows : List ℕ := [
  0x5012195956580a8, 0x1042a640a6525a4, 0x1905a1888186811, 0x66612628a261022, 0x41550a6614625aa,
  0x280882a1aa09916, 0x19a8894692a6125, 0x9142464941a1998, 0x886242229569186, 0x0489942a102958a,
  0x245a20985081981, 0x691890509256024, 0x148992424111599, 0x404862098665251, 0x1621849588a6a69,
  0x1a051548946a9a5, 0x0199a941a840469, 0x025a50988590a58, 0x842028204491829, 0x0295a0412286446,
  0x909800a5600a98a, 0x8119a0664241665, 0x90a549110122520, 0x4889058024449a0, 0xaaa1546012a8284,
  0x642449962a6a045, 0x088111952046942, 0x25081020151a559, 0x095068561a69802, 0x508515a18092a14]
/-- Packed base-4 rows of `matT₁Inv`. -/
@[expose] def matT₁InvRows : List ℕ := [
  0x95a555999695696, 0x5a99955659aa996, 0xaaa5a9999a659aa, 0x696a969a6555a56, 0xa96a66569966aa6,
  0xa55599aa956969a, 0xa969a5a55a5666a, 0x5a6969569599aaa, 0x9995a555a596956, 0xa5a55a5a66aa96a,
  0x65566995599a96a, 0xaa5a6969569599a, 0x66569556965a55a, 0x55666a595a5a696, 0x6a969a5955a5666,
  0xa66555a66aa659a, 0x69599aaa699559a, 0x966aa65aaa9995a, 0x59a65565a55599a, 0xaa96a66669966aa,
  0x996699565695566, 0x55a5666a59a6556, 0xa99669966569556, 0x9a5a55a5666aa96, 0x659aa995aaa6656,
  0x59696a96a66555a, 0x6699559a955666a, 0xa55a596aaa96a66, 0x66555a56aa659a6, 0x5a55a5966aa96a6]
/-- Column permutation witness on `Fin 60` for `QR₆₀ → C₁`. -/
@[expose] def permQRToC₁ : Equiv.Perm (Fin 60) :=
  permOfLists60 fwdPerm1List invPerm1List (by decide) (by decide)
/-- Column sign mask witness for `QR₆₀ → C₁`. -/
@[expose] def signsQRToC₁ : Fin 60 → (ZMod 3)ˣ := signsOfMask60 0x82d3cea39fab3cd
/-- Coordinate equivalence `OnePoint (ZMod 59) ≃ Fin 60` for `QR₆₀ ≃ C₁`. -/
@[expose] def equivQRToC₁ : OnePoint (ZMod 59) ≃ Fin 60 := equivFin60QR.trans permQRToC₁.symm
/-- Unit scaling witness `OnePoint (ZMod 59) → (ZMod 3)ˣ` for `QR₆₀ ≃ C₁`. -/
@[expose] def unitQRToC₁ (x : OnePoint (ZMod 59)) : (ZMod 3)ˣ := signsQRToC₁ (equivQRToC₁ x)
/-- Invertible `30 × 30` left basis change matrix `T₁` for `QR₆₀ → C₁`. -/
@[expose] def matT₁ : Matrix (Fin 30) (Fin 30) (ZMod 3) := matOfPackedRows30 matT₁Rows
/-- Precomputed inverse `T₁⁻¹` of `matT₁` over `ZMod 3`. -/
@[expose] def matT₁Inv : Matrix (Fin 30) (Fin 30) (ZMod 3) := matOfPackedRows30 matT₁InvRows

/-- Forward permutation lookup list for `permPToC₂`. -/
@[expose] def fwdPerm2List : List ℕ := [29, 8, 28, 11, 0, 9, 4, 3, 18, 17, 12, 21, 10, 22,
  13, 16, 23, 27, 5, 6, 14, 24, 20, 2, 25, 19, 1, 26, 7, 15, 44, 54, 50, 32, 55, 49, 31, 56,
  37, 45, 46, 53, 57, 35, 36, 42, 51, 40, 52, 43, 59, 38, 58, 41, 30, 39, 34, 33, 48, 47]
/-- Inverse permutation lookup list for `permPToC₂`. -/
@[expose] def invPerm2List : List ℕ := [4, 26, 23, 7, 6, 18, 19, 28, 1, 5, 12, 3, 10, 14,
  20, 29, 15, 9, 8, 25, 22, 11, 13, 16, 21, 24, 27, 17, 2, 0, 54, 36, 33, 57, 56, 43, 44, 38,
  51, 55, 47, 53, 45, 49, 30, 39, 40, 59, 58, 35, 32, 46, 48, 41, 31, 34, 37, 42, 52, 50]
/-- Packed base-4 rows of `matT₂`. -/
@[expose] def matT₂Rows : List ℕ := [0x400000000000000, 0x10000, 0x100000000000000,
  0x800000, 0x1, 0x40000, 0x100, 0x40, 0x2000000000, 0x800000000, 0x2000000, 0x80000000000,
  0x100000, 0x200000000000, 0x8000000, 0x200000000, 0x400000000000, 0x80000000000000, 0x400,
  0x2000, 0x20000000, 0x2000000000000, 0x10000000000, 0x10, 0x8000000000000, 0x4000000000, 0x4,
  0x20000000000000, 0x8000, 0x80000000]
/-- Packed base-4 rows of `matT₂Inv`. -/
@[expose] def matT₂InvRows : List ℕ := [0x100, 0x10000000000000, 0x400000000000, 0x4000,
  0x1000, 0x1000000000, 0x8000000000, 0x200000000000000, 0x4, 0x400, 0x1000000, 0x80, 0x200000,
  0x20000000, 0x20000000000, 0x800000000000000, 0x80000000, 0x80000, 0x20000, 0x4000000000000,
  0x100000000000, 0x800000, 0x8000000, 0x100000000, 0x80000000000, 0x2000000000000,
  0x80000000000000, 0x800000000, 0x10, 0x1]
/-- Column permutation witness on `Fin 60` for `P₆₀ → C₂`. -/
@[expose] def permPToC₂ : Equiv.Perm (Fin 60) :=
  permOfLists60 fwdPerm2List invPerm2List (by decide) (by decide)
/-- Column sign mask witness for `P₆₀ → C₂`. -/
@[expose] def signsPToC₂ : Fin 60 → (ZMod 3)ˣ := signsOfMask60 0x3df751b393aef08
/-- Coordinate equivalence `OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29) ≃ Fin 60` for `P₆₀ ≃ C₂`. -/
@[expose] def equivPToC₂ : OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29) ≃ Fin 60 :=
  equivFin60P.trans permPToC₂.symm
/-- Unit scaling witness `OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29) → (ZMod 3)ˣ` for `P₆₀ ≃ C₂`. -/
@[expose] def unitPToC₂ (x : OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29)) : (ZMod 3)ˣ :=
  signsPToC₂ (equivPToC₂ x)
/-- Invertible `30 × 30` left basis change matrix `T₂` for `P₆₀ → C₂`. -/
@[expose] def matT₂ : Matrix (Fin 30) (Fin 30) (ZMod 3) := matOfPackedRows30 matT₂Rows
/-- Precomputed inverse `T₂⁻¹` of `matT₂` over `ZMod 3`. -/
@[expose] def matT₂Inv : Matrix (Fin 30) (Fin 30) (ZMod 3) := matOfPackedRows30 matT₂InvRows

/-- Forward permutation lookup list for `permNVToC₃`. -/
@[expose] def fwdPerm3List : List ℕ := [21, 6, 16, 50, 25, 28, 38, 56, 45, 24, 27, 33, 7,
  17, 2, 58, 8, 26, 15, 54, 57, 3, 37, 47, 32, 51, 36, 46, 20, 55, 31, 30, 52, 4, 42, 14, 13,
  35, 59, 53, 48, 10, 9, 41, 19, 29, 23, 18, 40, 39, 11, 49, 1, 0, 22, 34, 12, 44, 43, 5]
/-- Inverse permutation lookup list for `permNVToC₃`. -/
@[expose] def invPerm3List : List ℕ := [53, 52, 14, 21, 33, 59, 1, 12, 16, 42, 41, 50, 56,
  36, 35, 18, 2, 13, 47, 44, 28, 0, 54, 46, 9, 4, 17, 10, 5, 45, 31, 30, 24, 11, 55, 37, 26,
  22, 6, 49, 48, 43, 34, 58, 57, 8, 27, 23, 40, 51, 3, 25, 32, 39, 19, 29, 7, 20, 15, 38]
/-- Packed base-4 rows of `matT₃`. -/
@[expose] def matT₃Rows : List ℕ := [
  0x095066891514651, 0xa82429241909a81, 0x810529881424519, 0x218128429911a96, 0x168925a462aa459,
  0x156914a5699a492, 0x402040a49422a9a, 0x66818294aa5a448, 0x9190454105126aa, 0x0a65a01594925a5,
  0x8266154a0410845, 0x829421a4418a649, 0x589004a19194844, 0x46a508459a9506a, 0x10a61298401560a,
  0x0551562154a8a58, 0x622015282121184, 0x9494a069889256a, 0x256682894181580, 0x1501a86a1262461,
  0x90a65a29919a264, 0x990a1552549182a, 0x495854698029609, 0x5454020468a9645, 0x194865941580558,
  0x2659a2164a42959, 0x06881a0a4451869, 0x062426465214818, 0x965a5a1160955a2, 0xa112146a098a592]
/-- Packed base-4 rows of `matT₃Inv`. -/
@[expose] def matT₃InvRows : List ℕ := [
  0x080010999460245, 0x048482a91280284, 0x014884a21210550, 0x59a240604260400, 0x042604000916689,
  0x48482a812802848, 0xa08484152214014, 0x4a00a1115048482, 0x02459a260004260, 0x809166888001098,
  0x604002056689018, 0x00109810602459a, 0x946024586420004, 0x651809141908001, 0xa00a1121048482a,
  0x2120aa08a00a122, 0x821210548850052, 0x0981000a459a240, 0x18a651800081908, 0x121401482a82121,
  0x212105508500521, 0x4002064289018a6, 0x426040009166890, 0x154121214844a00, 0x120aa08600a1221,
  0x140148868212105, 0xaa0848421221401, 0x84154120014844a, 0x109810002459a24, 0x459a24040426040]
/-- Column permutation witness on `Fin 60` for `NV₆₀ → C₃`. -/
@[expose] def permNVToC₃ : Equiv.Perm (Fin 60) :=
  permOfLists60 fwdPerm3List invPerm3List (by decide) (by decide)
/-- Column sign mask witness for `NV₆₀ → C₃`. -/
@[expose] def signsNVToC₃ : Fin 60 → (ZMod 3)ˣ := signsOfMask60 0x9931003ad2abc9e
/-- Coordinate equivalence `Bool × OnePoint (ZMod 29) ≃ Fin 60` for `NV₆₀ ≃ C₃`. -/
@[expose] def equivNVToC₃ : Bool × OnePoint (ZMod 29) ≃ Fin 60 :=
  equivFin60NV.trans permNVToC₃.symm
/-- Unit scaling witness `Bool × OnePoint (ZMod 29) → (ZMod 3)ˣ` for `NV₆₀ ≃ C₃`. -/
@[expose] def unitNVToC₃ (x : Bool × OnePoint (ZMod 29)) : (ZMod 3)ˣ :=
  signsNVToC₃ (equivNVToC₃ x)
/-- Invertible `30 × 30` left basis change matrix `T₃` for `NV₆₀ → C₃`. -/
@[expose] def matT₃ : Matrix (Fin 30) (Fin 30) (ZMod 3) := matOfPackedRows30 matT₃Rows
/-- Precomputed inverse `T₃⁻¹` of `matT₃` over `ZMod 3`. -/
@[expose] def matT₃Inv : Matrix (Fin 30) (Fin 30) (ZMod 3) := matOfPackedRows30 matT₃InvRows

private lemma packedRows_mul_eq (rA rB : List ℕ)
    (hchk : checkMatLists (List.ofFn fun i : Fin 30 ↦ unpack4 30 (rA.getD i.1 0))
      (List.ofFn fun j : Fin 30 ↦ List.ofFn fun k : Fin 30 ↦ (rB.getD k.1 0 / 4 ^ j.1) % 4)
      (List.ofFn fun i : Fin 30 ↦ List.ofFn fun j : Fin 30 ↦ if i.1 = j.1 then 1 else 0) =
        true) : matOfPackedRows30 rA * matOfPackedRows30 rB = 1 :=
  matrix_mul_eq_of_checkNat (matOfPackedRows30 rA) (matOfPackedRows30 rB) 1
    (fun i ↦ unpack4 30 (rA.getD i 0)) (fun i k ↦ (rA.getD i 0 / 4 ^ k) % 4)
    (fun k j ↦ (rB.getD k 0 / 4 ^ j) % 4) (fun i j ↦ if i = j then 1 else 0)
    (fun _ _ ↦ length_unpack4 30 _) (fun i k ↦ getD_unpack4 _ k.2) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun i j ↦ by simp [Matrix.one_apply, Fin.ext_iff]) hchk

theorem matT₁_mul_inv : matT₁ * matT₁Inv = 1 :=
  packedRows_mul_eq matT₁Rows matT₁InvRows (by decide +kernel)
theorem matT₁Inv_mul : matT₁Inv * matT₁ = 1 :=
  packedRows_mul_eq matT₁InvRows matT₁Rows (by decide +kernel)
theorem isUnit_matT₁ : IsUnit matT₁ := ⟨⟨matT₁, matT₁Inv, matT₁_mul_inv, matT₁Inv_mul⟩, rfl⟩
theorem matT₂_mul_inv : matT₂ * matT₂Inv = 1 :=
  packedRows_mul_eq matT₂Rows matT₂InvRows (by decide +kernel)
theorem matT₂Inv_mul : matT₂Inv * matT₂ = 1 :=
  packedRows_mul_eq matT₂InvRows matT₂Rows (by decide +kernel)
theorem isUnit_matT₂ : IsUnit matT₂ := ⟨⟨matT₂, matT₂Inv, matT₂_mul_inv, matT₂Inv_mul⟩, rfl⟩
theorem matT₃_mul_inv : matT₃ * matT₃Inv = 1 :=
  packedRows_mul_eq matT₃Rows matT₃InvRows (by decide +kernel)
theorem matT₃Inv_mul : matT₃Inv * matT₃ = 1 :=
  packedRows_mul_eq matT₃InvRows matT₃Rows (by decide +kernel)
theorem isUnit_matT₃ : IsUnit matT₃ := ⟨⟨matT₃, matT₃Inv, matT₃_mul_inv, matT₃Inv_mul⟩, rfl⟩

private def qrMonomialEntry (i j : ℕ) : ℕ :=
  let c := fwdPerm1List.getD j 0 % 60
  let v := if c = 59 then 1 else if i = c then 1 else qr59Table.getD ((c + 59 - i) % 59) 0
  ((if (0x82d3cea39fab3cd : ℕ).testBit j then 2 else 1) * v) % 3

private def pMonomialEntry (i j : ℕ) : ℕ :=
  let c := fwdPerm2List.getD j 0 % 60
  let v := if c < 30 then (if i = c then 1 else 0)
    else let c' := c - 30
      if i = 29 ∧ c' = 29 then 0 else if i = 29 ∨ c' = 29 then 1
      else qr29Table.getD ((c' + 29 - i) % 29) 0
  ((if (0x3df751b393aef08 : ℕ).testBit j then 2 else 1) * v) % 3

private def nvEntryNat (r c : ℕ) : ℕ :=
  let b1 := r / 30; let u := r % 30; let b2 := c / 30; let v := c % 30
  let diag := if r = c then 1 else 0
  let blk := if b1 = 0 ∧ b2 = 0 then
      if u = 0 ∧ v = 0 then 0 else if u = 0 then 1 else if v = 0 then 2
      else nv29Table.getD ((v + 29 - u) % 29) 0
    else if b1 = 0 ∧ b2 = 1 then
      if u = 0 ∨ v = 0 then 0 else nv29Table.getD ((2 * (v + 29 - u)) % 29) 0
    else if b1 = 1 ∧ b2 = 0 then
      if u = 0 ∨ v = 0 then 0 else (3 - nv29Table.getD ((2 * (u + 29 - v)) % 29) 0) % 3
    else if u = 0 ∧ v = 0 then 0 else if v = 0 then 1 else if u = 0 then 2
      else nv29Table.getD ((u + 29 - v) % 29) 0
  (diag + blk) % 3

private def nvMonomialEntry (i j : ℕ) : ℕ :=
  let v := nvEntryNat (i + 1) (fwdPerm3List.getD j 0 % 60)
  ((if (0x9931003ad2abc9e : ℕ).testBit j then 2 else 1) * v) % 3

private lemma units_zmod3_cast_ite (b : Bool) :
    ((if b then (-1 : (ZMod 3)ˣ) else 1 : (ZMod 3)ˣ) : ZMod 3) =
      ((if b then 2 else 1 : ℕ) : ZMod 3) := by cases b <;> decide

private lemma zmod_sub_val {p : ℕ} {a b : ℕ} (ha : a < p) (_hb : b < p) :
    ((b : ZMod p) - (a : ZMod p)).val = (b + p - a) % p := by
  rw [show (b : ZMod p) - (a : ZMod p) = ((b + p - a : ℕ) : ZMod p) from by
    push_cast [Nat.cast_sub (by omega : a ≤ b + p)]; simp]
  exact ZMod.val_natCast p (b + p - a)

private lemma zmod29_pred_sub {u v : ℕ} (hu0 : u ≠ 0) (hu : u < 30) (hv0 : v ≠ 0)
    (hv : v < 30) :
    ((v - 1 : ℕ) : ZMod 29) - ((u - 1 : ℕ) : ZMod 29) = ((v + 29 - u : ℕ) : ZMod 29) := by
  push_cast [Nat.cast_sub (by omega : u ≤ v + 29), Nat.cast_sub (by omega : 1 ≤ u),
    Nat.cast_sub (by omega : 1 ≤ v)]
  rw [show (29 : ZMod 29) = 0 from ZMod.natCast_self 29]; ring

private lemma zmod29_two_mul_val (k : ℕ) :
    ((2 : ZMod 29) * (k : ZMod 29)).val = (2 * k) % 29 := by
  rw [show (2 : ZMod 29) * (k : ZMod 29) = ((2 * k : ℕ) : ZMod 29) from by push_cast; rfl,
    ZMod.val_natCast]

private lemma nvGenMatrix_29_1_cast (r c : ℕ) (hr : r < 60) (hc : c < 60) :
    nvGenMatrix 29 1 (equivFin60NV.symm ⟨r, hr⟩) (equivFin60NV.symm ⟨c, hc⟩) =
      ((nvEntryNat r c : ℕ) : ZMod 3) := by
  have hpair (k : ℕ) (hk : k < 60) : equivFin60NV.symm ⟨k, hk⟩ = (decide (30 ≤ k),
      if k % 30 = 0 then ∞ else (((k % 30 - 1 : ℕ) : ZMod 29) : OnePoint (ZMod 29))) := by
    by_cases hk30 : k < 30
    · simp [equivFin60NV, equivFin30NV, hk30, Nat.mod_eq_of_lt hk30, not_le.mpr hk30]
    · simp [equivFin60NV, equivFin30NV, hk30, show k % 30 = k - 30 by omega, not_lt.mp hk30]
  rw [nvGenMatrix_apply, nvGenMatrixInt_of_mod_24_eq_five (by decide : 29 % 24 = 5),
    Matrix.add_apply, Int.cast_add]
  have h1 : (((1 : ℤ) • (1 : Matrix (Bool × OnePoint (ZMod 29)) (Bool × OnePoint (ZMod 29)) ℤ))
      (equivFin60NV.symm ⟨r, hr⟩) (equivFin60NV.symm ⟨c, hc⟩) : ZMod 3) =
      ((if r = c then 1 else 0 : ℕ) : ZMod 3) := by
    by_cases hrc : r = c
    · subst hrc; simp
    · have hne : equivFin60NV.symm ⟨r, hr⟩ ≠ equivFin60NV.symm ⟨c, hc⟩ :=
        fun h ↦ hrc (by simpa [Fin.ext_iff] using equivFin60NV.symm.injective h)
      simp [hne, hrc]
  rw [h1, nvEntryNat, ZMod.natCast_mod, Nat.cast_add]; congr 1; rw [hpair r hr, hpair c hc]
  have hu30 : r % 30 < 30 := Nat.mod_lt _ (by decide)
  have hv30 : c % 30 < 30 := Nat.mod_lt _ (by decide)
  by_cases hr30 : r < 30 <;> by_cases hc30 : c < 30
  · have hb : r / 30 = 0 ∧ c / 30 = 0 := ⟨Nat.div_eq_of_lt hr30, Nat.div_eq_of_lt hc30⟩
    by_cases hr0 : r % 30 = 0 <;> by_cases hc0 : c % 30 = 0
    · simp [not_le.mpr hr30, not_le.mpr hc30, hb, hr0, hc0]
    · simp [not_le.mpr hr30, not_le.mpr hc30, hb, hr0, hc0]
    · simpa [not_le.mpr hr30, not_le.mpr hc30, hb, hr0, hc0] using
        (by decide : (-1 : ZMod 3) = ((2 : ℕ) : ZMod 3))
    · simp [not_le.mpr hr30, not_le.mpr hc30, hb, hr0, hc0, quarticEntry_29_cast,
        zmod29_pred_sub hr0 hu30 hc0 hv30, ZMod.val_natCast]
  · have hb : r / 30 = 0 ∧ c / 30 = 1 := ⟨Nat.div_eq_of_lt hr30, by omega⟩
    by_cases hr0 : r % 30 = 0 <;> by_cases hc0 : c % 30 = 0
    · simp [not_le.mpr hr30, not_lt.mp hc30, hb, hr0, hc0]
    · simp [not_le.mpr hr30, not_lt.mp hc30, hb, hr0, hc0]
    · simp [not_le.mpr hr30, not_lt.mp hc30, hb, hr0, hc0]
    · simp [not_le.mpr hr30, not_lt.mp hc30, hb, hr0, hc0, quarticEntry_29_cast,
        zmod29_pred_sub hr0 hu30 hc0 hv30, zmod29_two_mul_val]
  · have hb : r / 30 = 1 ∧ c / 30 = 0 := ⟨by omega, Nat.div_eq_of_lt hc30⟩
    by_cases hr0 : r % 30 = 0 <;> by_cases hc0 : c % 30 = 0
    · simp [not_lt.mp hr30, not_le.mpr hc30, hb, hr0, hc0]
    · simp [not_lt.mp hr30, not_le.mpr hc30, hb, hr0, hc0]
    · simp [not_lt.mp hr30, not_le.mpr hc30, hb, hr0, hc0]
    · have hz := zmod3_neg_cast
        (nv29Table_lt ⟨2 * (r % 30 + 29 - c % 30) % 29, Nat.mod_lt _ (by decide)⟩)
      simpa [not_lt.mp hr30, not_le.mpr hc30, hb, hr0, hc0, quarticEntry_29_cast,
        zmod29_pred_sub hc0 hv30 hr0 hu30, zmod29_two_mul_val] using hz
  · have hb : r / 30 = 1 ∧ c / 30 = 1 := ⟨by omega, by omega⟩
    by_cases hr0 : r % 30 = 0 <;> by_cases hc0 : c % 30 = 0
    · simp [not_lt.mp hr30, not_lt.mp hc30, hb, hr0, hc0]
    · simpa [not_lt.mp hr30, not_lt.mp hc30, hb, hr0, hc0] using
        (by decide : (-1 : ZMod 3) = ((2 : ℕ) : ZMod 3))
    · simp [not_lt.mp hr30, not_lt.mp hc30, hb, hr0, hc0]
    · simp [not_lt.mp hr30, not_lt.mp hc30, hb, hr0, hc0, quarticEntry_29_cast,
        zmod29_pred_sub hc0 hv30 hr0 hu30, ZMod.val_natCast]

private lemma qrEntry_eq (i : Fin 30) (c : ℕ) (hc60 : c < 60) :
    CodingTheory.extendedQRMatrix (ZMod 59) (rowsQR i) (equivFin60QR.symm ⟨c, hc60⟩) =
      ((if c = 59 then 1 else if i.1 = c then 1
        else qr59Table.getD ((c + 59 - i.1) % 59) 0 : ℕ) : ZMod 3) := by
  rw [rowsQR, equivFin60QR_symm_of_lt (by omega : i.1 < 59)]
  by_cases hc59 : c = 59
  · have hcol : equivFin60QR.symm ⟨c, hc60⟩ = ∞ := by
      rw [show (⟨c, hc60⟩ : Fin 60) = 59 from Fin.ext hc59, equivFin60QR_symm_last]
    rw [hcol]; simp [hc59]
  · have hc_lt : c < 59 := by omega
    rw [equivFin60QR_symm_of_lt hc_lt, CodingTheory.extendedQRMatrix_coe_coe]
    have hce : ((i.1 : ZMod 59) = (c : ZMod 59)) ↔ i.1 = c := by
      simp [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : i.1 < 59),
        Nat.mod_eq_of_lt hc_lt]
    by_cases hic : i.1 = c
    · simp [hc59, hic]
    · have hne : (i.1 : ZMod 59) ≠ (c : ZMod 59) := fun h ↦ hic (hce.mp h)
      simp only [hc59, ↓reduceIte, hic, hne]
      rw [quadraticChar_59_cast, zmod_sub_val (by omega : i.1 < 59) hc_lt]

theorem matT₁_mul_monomial_QR :
    matT₁ * Matrix.of (fun i j ↦ (signsQRToC₁ j : ZMod 3) * CodingTheory.extendedQRMatrix
      (ZMod 59) (rowsQR i) (equivFin60QR.symm (permQRToC₁ j))) = genMatrixC₁ := by
  refine matrix_mul_eq_of_checkNat matT₁ _ genMatrixC₁ (fun i ↦ unpack4 30 (matT₁Rows.getD i 0))
    (fun i k ↦ (matT₁Rows.getD i 0 / 4 ^ k) % 4) qrMonomialEntry (fourNegaNat rA₁L rB₁L)
    (fun _ _ ↦ length_unpack4 30 _) (fun i k ↦ getD_unpack4 _ k.2) (fun _ _ ↦ rfl) ?_
    (fun i j ↦ fourNegaNat_cast rA₁L rB₁L rA₁ rB₁ (by decide) (by decide) (by decide)
      (by decide) i j) (by decide +kernel)
  intro i j
  simp only [Matrix.of_apply, qrMonomialEntry, signsQRToC₁, signsOfMask60, permQRToC₁,
    permOfLists60, Equiv.coe_fn_mk, units_zmod3_cast_ite]
  rw [qrEntry_eq i _ (Nat.mod_lt _ (by decide)), ← Nat.cast_mul, ZMod.natCast_mod]

private lemma pEntry_eq (i : Fin 30) (c : ℕ) (hc60 : c < 60) :
    CodingTheory.plessSymmetryMatrix (ZMod 29) (rowsP i) (equivFin60P.symm ⟨c, hc60⟩) =
      ((if c < 30 then if i.1 = c then 1 else 0
        else if i.1 = 29 ∧ c - 30 = 29 then 0 else if i.1 = 29 ∨ c - 30 = 29 then 1
        else qr29Table.getD ((c - 30 + 29 - i.1) % 29) 0 : ℕ) : ZMod 3) := by
  by_cases hc30 : c < 30
  · have hcol : equivFin60P.symm ⟨c, hc60⟩ = Sum.inl (equivFin30P.symm ⟨c, hc30⟩) := by
      apply equivFin60P.injective; ext; simp
    rw [rowsP, hcol, CodingTheory.plessSymmetryMatrix_apply_inl]; simp only [hc30, ↓reduceIte]
    by_cases hic : i.1 = c
    · obtain rfl : i = ⟨c, hc30⟩ := Fin.ext hic; simp
    · have hne : equivFin30P.symm i ≠ equivFin30P.symm ⟨c, hc30⟩ :=
        fun h ↦ hic (by simpa [Fin.ext_iff] using equivFin30P.symm.injective h)
      simp [hne, hic]
  · have hc30' : c - 30 < 30 := by omega
    have hcol : equivFin60P.symm ⟨c, hc60⟩ = Sum.inr (equivFin30P.symm ⟨c - 30, hc30'⟩) := by
      apply equivFin60P.injective; ext; simp; omega
    have hrowP (k : Fin 30) : equivFin30P.symm k =
        if k.1 < 29 then ((k.1 : ZMod 29) : OnePoint (ZMod 29)) else ∞ := by
      simp [equivFin30P, equivFinOnePointLast]
    rw [rowsP, hcol, CodingTheory.plessSymmetryMatrix_apply_inr, hrowP i, hrowP ⟨c - 30, hc30'⟩]
    simp only [hc30, ↓reduceIte]
    by_cases hi29 : i.1 < 29 <;> by_cases hc29 : c - 30 < 29
    · simp only [hi29, hc29, ↓reduceIte, FiniteField.paleyConfMatrix_coe_coe]
      rw [quadraticChar_29_cast, zmod_sub_val hi29 hc29]
      simp [show i.1 ≠ 29 by omega, show c - 30 ≠ 29 by omega]
    · simp [hi29, show i.1 ≠ 29 by omega, show c - 30 = 29 by omega]
    · simp [hc29, show i.1 = 29 by omega, show c - 30 ≠ 29 by omega]
    · simp [show i.1 = 29 by omega, show c - 30 = 29 by omega]

theorem matT₂_mul_monomial_P :
    matT₂ * Matrix.of (fun i j ↦ (signsPToC₂ j : ZMod 3) * CodingTheory.plessSymmetryMatrix
      (ZMod 29) (rowsP i) (equivFin60P.symm (permPToC₂ j))) = genMatrixC₂ := by
  refine matrix_mul_eq_of_checkNat matT₂ _ genMatrixC₂ (fun i ↦ unpack4 30 (matT₂Rows.getD i 0))
    (fun i k ↦ (matT₂Rows.getD i 0 / 4 ^ k) % 4) pMonomialEntry (fourNegaNat rA₂L rB₂L)
    (fun _ _ ↦ length_unpack4 30 _) (fun i k ↦ getD_unpack4 _ k.2) (fun _ _ ↦ rfl) ?_
    (fun i j ↦ fourNegaNat_cast rA₂L rB₂L rA₂ rB₂ (by decide) (by decide) (by decide)
      (by decide) i j) (by decide +kernel)
  intro i j
  simp only [Matrix.of_apply, pMonomialEntry, signsPToC₂, signsOfMask60, permPToC₂,
    permOfLists60, Equiv.coe_fn_mk, units_zmod3_cast_ite]
  rw [pEntry_eq i _ (Nat.mod_lt _ (by decide)), ← Nat.cast_mul, ZMod.natCast_mod]

theorem matT₃_mul_monomial_NV :
    matT₃ * Matrix.of (fun i j ↦ (signsNVToC₃ j : ZMod 3) * nvGenMatrix 29 1 (rowsNV i)
      (equivFin60NV.symm (permNVToC₃ j))) = genMatrixC₃ := by
  refine matrix_mul_eq_of_checkNat matT₃ _ genMatrixC₃ (fun i ↦ unpack4 30 (matT₃Rows.getD i 0))
    (fun i k ↦ (matT₃Rows.getD i 0 / 4 ^ k) % 4) nvMonomialEntry (fourNegaNat rA₃L rB₃L)
    (fun _ _ ↦ length_unpack4 30 _) (fun i k ↦ getD_unpack4 _ k.2) (fun _ _ ↦ rfl) ?_
    (fun i j ↦ fourNegaNat_cast rA₃L rB₃L rA₃ rB₃ (by decide) (by decide) (by decide)
      (by decide) i j) (by decide +kernel)
  intro i j
  simp only [Matrix.of_apply, nvMonomialEntry, signsNVToC₃, signsOfMask60, permNVToC₃,
    permOfLists60, Equiv.coe_fn_mk, rowsNV, units_zmod3_cast_ite]
  rw [ZMod.natCast_mod, Nat.cast_mul]; congr 1
  exact nvGenMatrix_29_1_cast (i.1 + 1) (fwdPerm3List.getD j.1 0 % 60) (by omega)
    (Nat.mod_lt _ (by decide))

theorem matT₁_mul_monomialEquiv_QR :
    matT₁ * Matrix.of (fun i ↦ TauCeti.monomialEquiv unitQRToC₁ equivQRToC₁
      ((CodingTheory.extendedQRMatrix (ZMod 59)).row (rowsQR i))) = genMatrixC₁ := by
  convert matT₁_mul_monomial_QR using 2; ext i j
  simp [TauCeti.monomialEquiv_apply, equivQRToC₁, unitQRToC₁]

theorem matT₂_mul_monomialEquiv_P :
    matT₂ * Matrix.of (fun i ↦ TauCeti.monomialEquiv unitPToC₂ equivPToC₂
      ((CodingTheory.plessSymmetryMatrix (ZMod 29)).row (rowsP i))) = genMatrixC₂ := by
  convert matT₂_mul_monomial_P using 2; ext i j
  simp [TauCeti.monomialEquiv_apply, equivPToC₂, unitPToC₂]

theorem matT₃_mul_monomialEquiv_NV :
    matT₃ * Matrix.of (fun i ↦ TauCeti.monomialEquiv unitNVToC₃ equivNVToC₃
      ((nvGenMatrix 29 1).row (rowsNV i))) = genMatrixC₃ := by
  convert matT₃_mul_monomial_NV using 2; ext i j
  simp [TauCeti.monomialEquiv_apply, equivNVToC₃, unitNVToC₃]

end Papers.arxiv_2205_15498
