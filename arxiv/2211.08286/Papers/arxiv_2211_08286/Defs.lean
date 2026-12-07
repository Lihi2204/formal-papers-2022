module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Sun, "U-duality and Courant Algebroid
   in Exceptional Field Theory", arXiv:2211.08286 (v2), https://arxiv.org/abs/2211.08286.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Shared Carriers for Exceptional Field Theory and U-Duality (`arXiv:2211.08286v2`)

Foundational finite-dimensional index, Levi-Civita, exterior-square matrix, and positive-definite
congruence infrastructure shared across all sections of Rui Sun, *U-duality and Courant Algebroid
in Exceptional Field Theory* (`arXiv:2211.08286v2`):

1. **Antisymmetric pair indices**: `Papers.«arxiv-2211.08286».AntisymmPair d` indexing strictly
   increasing pairs `i < j` in `Fin d`, of cardinality `d.choose 2` (`6` for `SL(5)` internal
   2-forms, `10` for `SL(5)` extended coordinates and `SO(5,5)` 2-forms, `15` for `E₆`, and `21`
   for `E₇`).
2. **Levi-Civita alternating symbol**: `Papers.«arxiv-2211.08286».leviCivita` defined via
   `Matrix.detRowAlternating` on standard basis vectors, with permutation-sign and swap laws.
3. **Functorial exterior-square matrix (`wedgeTwoMatrix`)**: the `(d.choose 2) × (d.choose 2)`
   matrix of `2 × 2` minors `A_{i₁ j₁} A_{i₂ j₂} - A_{i₁ j₂} A_{i₂ j₁}`, satisfying the
   Cauchy–Binet homomorphism law `wedgeTwoMatrix (A * B) = wedgeTwoMatrix A * wedgeTwoMatrix B`,
   transpose compatibility, invertibility preservation, and positive-definiteness preservation.
4. **Positive-definite congruence**: `PosDef` invariance under invertible congruence `Uᵀ * P * U`
   and factorizations `Uᵀ * U`.

## Main declarations

- `Papers.«arxiv-2211.08286».AntisymmPair`, `Papers.«arxiv-2211.08286».AntisymmPair.mk'`,
  `Papers.«arxiv-2211.08286».card_antisymmPair`.
- `Papers.«arxiv-2211.08286».leviCivita`, `Papers.«arxiv-2211.08286».leviCivita_id`,
  `Papers.«arxiv-2211.08286».leviCivita_swap`, `Papers.«arxiv-2211.08286».leviCivita_perm`.
- `Papers.«arxiv-2211.08286».wedgeTwoMatrix`, `Papers.«arxiv-2211.08286».wedgeTwoMatrix_one`,
  `Papers.«arxiv-2211.08286».wedgeTwoMatrix_transpose`,
  `Papers.«arxiv-2211.08286».wedgeTwoMatrix_mul`,
  `Papers.«arxiv-2211.08286».metricPairTensor`,
  `Papers.«arxiv-2211.08286».posDef_wedgeTwoMatrix`.
- `Papers.«arxiv-2211.08286».posDef_transpose_mul_mul`,
  `Papers.«arxiv-2211.08286».posDef_transpose_mul_self`.

## Source correspondence

- `main-M.tex`: Table 1 (`\label{tab1}`, lines 191–208), Section 3
  (`\label{genmet}`, `\label{genm}`, lines 486–515), Section 4 (eq. 4.3, lines 555–558), Section 5
  (`\label{SO55m}`, `\label{SO55m-inverse}`, lines 873–958), and Section 6 (`\label{bein6}`,
  `\label{bein7}`, lines 1150–1208).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_08286

open Matrix BigOperators Finset

/-! ### 1. Strictly ordered antisymmetric index pairs `AntisymmPair d` -/

/-- Strictly ordered index pairs `(i, j)` in `Fin d` with `i < j`, indexing a canonical basis of
`Λ²(ℝ^d)` of dimension `d.choose 2`. -/
abbrev AntisymmPair (d : ℕ) : Type :=
  { p : Fin d × Fin d // p.1 < p.2 }

/-- Smart constructor for `AntisymmPair d` from `i j : Fin d` with `h : i < j`. -/
def AntisymmPair.mk' {d : ℕ} (i j : Fin d) (h : i < j) : AntisymmPair d :=
  ⟨(i, j), h⟩

@[simp, grind =] theorem AntisymmPair.mk'_fst {d : ℕ} (i j : Fin d) (h : i < j) :
    (AntisymmPair.mk' i j h).1.1 = i := by rfl

@[simp, grind =] theorem AntisymmPair.mk'_snd {d : ℕ} (i j : Fin d) (h : i < j) :
    (AntisymmPair.mk' i j h).1.2 = j := by rfl

/-- Equivalence between `AntisymmPair d` and `{ s : Finset (Fin d) // s.card = 2 }`, mapping
`(i < j)` to `{i, j}`. -/
def antisymmPairEquivPowersetCard (d : ℕ) :
    AntisymmPair d ≃ { s : Finset (Fin d) // s.card = 2 } where
  toFun p := ⟨{p.1.1, p.1.2}, Finset.card_pair p.2.ne⟩
  invFun s :=
    let hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
    ⟨(s.1.min' hne, s.1.max' hne), by
      rcases Finset.card_eq_two.mp s.2 with ⟨x, y, hxy, hs⟩
      have hx : x ∈ s.1 := by simp [hs]
      have hy : y ∈ s.1 := by simp [hs]
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact lt_of_le_of_lt (Finset.min'_le s.1 x hx)
          (lt_of_lt_of_le hlt (Finset.le_max' s.1 y hy))
      · exact absurd rfl hxy
      · exact lt_of_le_of_lt (Finset.min'_le s.1 y hy)
          (lt_of_lt_of_le hgt (Finset.le_max' s.1 x hx))⟩
  left_inv p := by
    ext <;> dsimp only
    · have hmin : ({p.1.1, p.1.2} : Finset (Fin d)).min' (by simp) = p.1.1 := by
        apply le_antisymm
        · exact Finset.min'_le _ p.1.1 (by simp)
        · refine Finset.le_min' _ _ _ fun z hz ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact le_rfl
          · exact p.2.le
      exact congrArg Fin.val hmin
    · have hmax : ({p.1.1, p.1.2} : Finset (Fin d)).max' (by simp) = p.1.2 := by
        apply le_antisymm
        · refine Finset.max'_le _ _ _ fun z hz ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact p.2.le
          · exact le_rfl
        · exact Finset.le_max' _ p.1.2 (by simp)
      exact congrArg Fin.val hmax
  right_inv s := by
    rcases s with ⟨s, hs⟩
    refine Subtype.ext ?_
    dsimp only
    rcases Finset.card_eq_two.mp hs with ⟨x, y, hxy, rfl⟩
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · have hmin : ({x, y} : Finset (Fin d)).min' (by simp) = x := by
        apply le_antisymm (Finset.min'_le _ x (by simp))
        refine Finset.le_min' _ _ _ fun z hz ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> [exact le_rfl; exact hlt.le]
      have hmax : ({x, y} : Finset (Fin d)).max' (by simp) = y := by
        refine le_antisymm ?_ (Finset.le_max' _ y (by simp))
        refine Finset.max'_le _ _ _ fun z hz ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> [exact hlt.le; exact le_rfl]
      rw [hmin, hmax]
    · exact absurd rfl hxy
    · have hmin : ({x, y} : Finset (Fin d)).min' (by simp) = y := by
        apply le_antisymm (Finset.min'_le _ y (by simp))
        refine Finset.le_min' _ _ _ fun z hz ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> [exact hgt.le; exact le_rfl]
      have hmax : ({x, y} : Finset (Fin d)).max' (by simp) = x := by
        refine le_antisymm ?_ (Finset.le_max' _ x (by simp))
        refine Finset.max'_le _ _ _ fun z hz ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> [exact le_rfl; exact hgt.le]
      rw [hmin, hmax, Finset.pair_comm]

/-- `AntisymmPair d` has cardinality `d.choose 2`. -/
@[simp] theorem card_antisymmPair (d : ℕ) :
    Fintype.card (AntisymmPair d) = d.choose 2 := by
  rw [Fintype.card_congr (antisymmPairEquivPowersetCard d)]
  have hpow : Fintype.card { s : Finset (Fin d) // s.card = 2 } =
      ((Finset.univ : Finset (Fin d)).powersetCard 2).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
        invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Summation of a symmetric zero-diagonal function over `AntisymmPair d` equals half the double sum
over `Fin d × Fin d`. -/
theorem sum_antisymmPair_eq_half_sum {d : ℕ} (f : Fin d → Fin d → ℝ)
    (hsym : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    ∑ p : AntisymmPair d, f p.1.1 p.1.2 = (2⁻¹ : ℝ) * ∑ i : Fin d, ∑ j : Fin d, f i j := by
  have hsplit : ∑ i : Fin d, ∑ j : Fin d, f i j =
      ∑ x : Fin d × Fin d, f x.1 x.2 :=
    (Fintype.sum_prod_type fun x : Fin d × Fin d ↦ f x.1 x.2).symm
  rw [hsplit]
  have hpart : (Finset.univ : Finset (Fin d × Fin d)) =
      Finset.univ.filter (fun x : Fin d × Fin d ↦ x.1 < x.2) ∪
      (Finset.univ.filter (fun x : Fin d × Fin d ↦ x.2 < x.1) ∪
       Finset.univ.filter (fun x : Fin d × Fin d ↦ x.1 = x.2)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hdisj₁ : Disjoint (Finset.univ.filter fun x : Fin d × Fin d ↦ x.1 < x.2)
      (Finset.univ.filter (fun x : Fin d × Fin d ↦ x.2 < x.1) ∪
       Finset.univ.filter (fun x : Fin d × Fin d ↦ x.1 = x.2)) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hdisj₂ : Disjoint (Finset.univ.filter fun x : Fin d × Fin d ↦ x.2 < x.1)
      (Finset.univ.filter fun x : Fin d × Fin d ↦ x.1 = x.2) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [hpart, Finset.sum_union hdisj₁, Finset.sum_union hdisj₂]
  have hzero : ∑ x ∈ Finset.univ.filter (fun x : Fin d × Fin d ↦ x.1 = x.2), f x.1 x.2 = 0 := by
    refine Finset.sum_eq_zero fun ⟨i, j⟩ h ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    rw [h, hdiag]
  have hswap : ∑ x ∈ Finset.univ.filter (fun x : Fin d × Fin d ↦ x.2 < x.1), f x.1 x.2 =
      ∑ x ∈ Finset.univ.filter (fun x : Fin d × Fin d ↦ x.1 < x.2), f x.1 x.2 := by
    refine Finset.sum_bij (fun x _ ↦ (x.2, x.1)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ h; simpa using h
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro ⟨i, j⟩ h
      exact ⟨(j, i), by simpa using h, rfl⟩
    · intro ⟨i, j⟩ _; exact hsym i j
  have hsub : ∑ p : AntisymmPair d, f p.1.1 p.1.2 =
      ∑ x ∈ Finset.univ.filter (fun x : Fin d × Fin d ↦ x.1 < x.2), f x.1 x.2 :=
    (Finset.sum_subtype (Finset.univ.filter fun x : Fin d × Fin d ↦ x.1 < x.2)
      (fun x ↦ by simp) (fun x : Fin d × Fin d ↦ f x.1 x.2)).symm
  rw [hzero, add_zero, hswap, ← hsub]
  ring

/-! ### 2. Levi-Civita alternating symbol on `Fin d` -/

/-- Canonical `d`-dimensional Levi-Civita alternating symbol `ε(i₁, …, i_d) ∈ {-1, 0, 1}` defined
by evaluating `Matrix.detRowAlternating` on standard basis vectors `Pi.single (idx r) 1`. -/
def leviCivita {d : ℕ} (idx : Fin d → Fin d) : ℝ :=
  Matrix.detRowAlternating (fun r : Fin d ↦ (Pi.single (idx r) (1 : ℝ) : Fin d → ℝ))

/-- Definitional formula for `leviCivita`. -/
theorem leviCivita_def {d : ℕ} (idx : Fin d → Fin d) :
    leviCivita idx =
      Matrix.detRowAlternating (fun r : Fin d ↦ (Pi.single (idx r) (1 : ℝ) : Fin d → ℝ)) := by
  rfl

/-- `leviCivita id = 1` (`ε_{1 2 … d} = 1`). -/
@[simp] theorem leviCivita_id (d : ℕ) : leviCivita (id : Fin d → Fin d) = 1 := by
  rw [leviCivita_def]
  change Matrix.det (Matrix.of fun r c : Fin d ↦ (Pi.single r (1 : ℝ) : Fin d → ℝ) c) = 1
  have h1 : (Matrix.of fun r c : Fin d ↦ (Pi.single r (1 : ℝ) : Fin d → ℝ) c) = 1 := by
    ext r c
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [h1, Matrix.det_one]

/-- `leviCivita` of a permutation `σ : Equiv.Perm (Fin d)` equals `(Equiv.Perm.sign σ : ℝ)`. -/
@[simp] theorem leviCivita_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    leviCivita (σ : Fin d → Fin d) = (Equiv.Perm.sign σ : ℤ) := by
  have h := Matrix.detRowAlternating.map_perm
    (fun r : Fin d ↦ (Pi.single r (1 : ℝ) : Fin d → ℝ)) σ
  simp only [Function.comp_def] at h
  have hid : Matrix.detRowAlternating
      (fun r : Fin d ↦ (Pi.single r (1 : ℝ) : Fin d → ℝ)) = 1 := leviCivita_id d
  rw [leviCivita_def, h, hid, Units.smul_def, zsmul_eq_mul, mul_one]

/-- Swapping two slots negates `leviCivita`. -/
theorem leviCivita_swap {d : ℕ} (idx : Fin d → Fin d) {r s : Fin d} (hrs : r ≠ s) :
    leviCivita (idx ∘ Equiv.swap r s) = -leviCivita idx := by
  simpa only [leviCivita_def, Function.comp_def] using
    Matrix.detRowAlternating.map_swap
      (fun k : Fin d ↦ (Pi.single (idx k) (1 : ℝ) : Fin d → ℝ)) hrs

/-- `leviCivita` vanishes whenever two distinct slots carry the same index. -/
theorem leviCivita_eq_zero_of_eq {d : ℕ} {idx : Fin d → Fin d} {r s : Fin d}
    (hrs : r ≠ s) (heq : idx r = idx s) : leviCivita idx = 0 := by
  refine Matrix.detRowAlternating.map_eq_zero_of_eq
    (fun k : Fin d ↦ (Pi.single (idx k) (1 : ℝ) : Fin d → ℝ)) ?_ hrs
  rw [heq]

/-! ### 3. Exterior-square (`2 × 2` minor) matrix and Cauchy–Binet functoriality -/

/-- Exterior-square matrix `Λ²(A)` on `AntisymmPair d` with entries
`A_{i₁ j₁} A_{i₂ j₂} - A_{i₁ j₂} A_{i₂ j₁}`. -/
def wedgeTwoMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (AntisymmPair d) (AntisymmPair d) ℝ :=
  Matrix.of fun p q ↦
    A p.1.1 q.1.1 * A p.1.2 q.1.2 - A p.1.1 q.1.2 * A p.1.2 q.1.1

@[simp, grind =] theorem wedgeTwoMatrix_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (p q : AntisymmPair d) :
    wedgeTwoMatrix A p q =
      A p.1.1 q.1.1 * A p.1.2 q.1.2 - A p.1.1 q.1.2 * A p.1.2 q.1.1 := by rfl

/-- Tensor-convention pair metric
`g_{m₁ m₂, n₁ n₂} = (1 / 2) (g_{m₁ n₁} g_{m₂ n₂} - g_{m₁ n₂} g_{m₂ n₁})` appearing in equations
`(3.12)`, `(5.6)`, `(5.13)`, and `(5.17)` of the paper. -/
def metricPairTensor {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m₁ m₂ n₁ n₂ : Fin d) : ℝ :=
  (2⁻¹ : ℝ) * (A m₁ n₁ * A m₂ n₂ - A m₁ n₂ * A m₂ n₁)

@[simp, grind =] theorem metricPairTensor_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (m₁ m₂ n₁ n₂ : Fin d) :
    metricPairTensor A m₁ m₂ n₁ n₂ =
      (2⁻¹ : ℝ) * (A m₁ n₁ * A m₂ n₂ - A m₁ n₂ * A m₂ n₁) := by rfl

/-- On strictly ordered pairs, `wedgeTwoMatrix A` equals `2 * metricPairTensor A`. -/
theorem wedgeTwoMatrix_eq_two_mul_metricPairTensor {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (p q : AntisymmPair d) :
    wedgeTwoMatrix A p q = 2 * metricPairTensor A p.1.1 p.1.2 q.1.1 q.1.2 := by
  rw [wedgeTwoMatrix_apply, metricPairTensor_apply]
  ring

/-- `wedgeTwoMatrix` sends the identity matrix to the identity matrix. -/
@[simp] theorem wedgeTwoMatrix_one (d : ℕ) :
    wedgeTwoMatrix (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  ext ⟨⟨i₁, i₂⟩, hi⟩ ⟨⟨j₁, j₂⟩, hj⟩
  rw [wedgeTwoMatrix_apply]
  simp only [Matrix.one_apply, Subtype.mk.injEq, Prod.mk.injEq]
  by_cases h11 : i₁ = j₁
  · subst h11
    have h12 : i₁ ≠ j₂ := ne_of_lt hj
    by_cases h22 : i₂ = j₂
    · subst h22; simp [h12]
    · simp [h12, h22]
  · by_cases h12 : i₁ = j₂
    · subst h12
      by_cases h21 : i₂ = j₁
      · subst h21; exact absurd (lt_trans hi hj) (lt_irrefl _)
      · simp [h11, h21]
    · simp [h11, h12]

/-- `wedgeTwoMatrix` commutes with matrix transposition. -/
@[simp] theorem wedgeTwoMatrix_transpose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (wedgeTwoMatrix A)ᵀ = wedgeTwoMatrix Aᵀ := by
  ext p q
  simp only [Matrix.transpose_apply, wedgeTwoMatrix_apply]
  ring

/-- `wedgeTwoMatrix` preserves symmetric matrices. -/
theorem isSymm_wedgeTwoMatrix {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    (wedgeTwoMatrix A).IsSymm := by
  rw [Matrix.IsSymm, wedgeTwoMatrix_transpose, hA.eq]

/-- **Cauchy–Binet Multiplicativity for `wedgeTwoMatrix`**:
`wedgeTwoMatrix (A * B) = wedgeTwoMatrix A * wedgeTwoMatrix B`. -/
theorem wedgeTwoMatrix_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    wedgeTwoMatrix (A * B) = wedgeTwoMatrix A * wedgeTwoMatrix B := by
  ext p q
  rw [Matrix.mul_apply, wedgeTwoMatrix_apply]
  have hrew : (∑ k : AntisymmPair d, wedgeTwoMatrix A p k * wedgeTwoMatrix B k q) =
      ∑ k : AntisymmPair d,
        (A p.1.1 k.1.1 * A p.1.2 k.1.2 - A p.1.1 k.1.2 * A p.1.2 k.1.1) *
        (B k.1.1 q.1.1 * B k.1.2 q.1.2 - B k.1.1 q.1.2 * B k.1.2 q.1.1) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [wedgeTwoMatrix_apply, wedgeTwoMatrix_apply]
  rw [hrew, sum_antisymmPair_eq_half_sum
    (fun k₁ k₂ ↦ (A p.1.1 k₁ * A p.1.2 k₂ - A p.1.1 k₂ * A p.1.2 k₁) *
      (B k₁ q.1.1 * B k₂ q.1.2 - B k₁ q.1.2 * B k₂ q.1.1))
    (fun k₁ k₂ ↦ by ring) (fun k ↦ by ring)]
  simp only [Matrix.mul_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  have hsum_prod : ∀ (u v w z : Fin d → ℝ),
      ∑ k₁ : Fin d, ∑ k₂ : Fin d, u k₁ * v k₂ * (w k₁ * z k₂) =
        (∑ k₁ : Fin d, u k₁ * w k₁) * (∑ k₂ : Fin d, v k₂ * z k₂) := by
    intro u v w z
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k₂ _ ↦ by ring
  have hsum_swap : ∀ (u v w z : Fin d → ℝ),
      ∑ k₁ : Fin d, ∑ k₂ : Fin d, u k₂ * v k₁ * (w k₁ * z k₂) =
        (∑ k₂ : Fin d, u k₂ * z k₂) * (∑ k₁ : Fin d, v k₁ * w k₁) := by
    intro u v w z
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun k₂ _ ↦
      Finset.sum_congr rfl fun k₁ _ ↦ by ring) (hsum_prod u v z w)
  rw [hsum_prod (A p.1.1) (A p.1.2) (fun k ↦ B k q.1.1) (fun k ↦ B k q.1.2),
    hsum_prod (A p.1.1) (A p.1.2) (fun k ↦ B k q.1.2) (fun k ↦ B k q.1.1),
    hsum_swap (A p.1.1) (A p.1.2) (fun k ↦ B k q.1.1) (fun k ↦ B k q.1.2),
    hsum_swap (A p.1.1) (A p.1.2) (fun k ↦ B k q.1.2) (fun k ↦ B k q.1.1)]
  ring

/-- If `A` has invertible determinant, `wedgeTwoMatrix A` is invertible with inverse
`wedgeTwoMatrix A⁻¹`. -/
theorem wedgeTwoMatrix_mul_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det) :
    wedgeTwoMatrix A * wedgeTwoMatrix A⁻¹ = 1 := by
  rw [← wedgeTwoMatrix_mul, Matrix.mul_nonsing_inv A hA, wedgeTwoMatrix_one]

/-- Left inverse identity `wedgeTwoMatrix A⁻¹ * wedgeTwoMatrix A = 1` for invertible `A`. -/
theorem inv_mul_wedgeTwoMatrix {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det) :
    wedgeTwoMatrix A⁻¹ * wedgeTwoMatrix A = 1 := by
  rw [← wedgeTwoMatrix_mul, Matrix.nonsing_inv_mul A hA, wedgeTwoMatrix_one]

/-- If `A` has invertible determinant, `wedgeTwoMatrix A` also has invertible determinant. -/
theorem isUnit_det_wedgeTwoMatrix {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det) :
    IsUnit (wedgeTwoMatrix A).det := by
  refine isUnit_iff_exists_inv.mpr ⟨(wedgeTwoMatrix A⁻¹).det, ?_⟩
  rw [← Matrix.det_mul, wedgeTwoMatrix_mul_inv hA, Matrix.det_one]

/-! ### 4. Positive-definite congruence and Gram matrices -/

/-- Diagonal matrix `Matrix.diagonal w` over `ℝ` is positive definite whenever `∀ i, 0 < w i`. -/
theorem posDef_diagonal_of_pos {n : Type*} [DecidableEq n] {w : n → ℝ}
    (hw : ∀ i, 0 < w i) : (Matrix.diagonal w).PosDef := by
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.diagonal_transpose], fun x hx ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hx
  have hinner : ∀ i ∈ x.support,
      (x.sum fun j xj ↦ star (x i) * Matrix.diagonal w i j * xj) = w i * (x i * x i) := by
    intro i _
    rw [Finsupp.sum, Finset.sum_eq_single i]
    · simp only [star_trivial, Matrix.diagonal_apply_eq]; ring
    · intro j _ hji; simp [Matrix.diagonal_apply_ne' _ hji]
    · intro hi_not; simp [Finsupp.notMem_support_iff.mp hi_not]
  rw [Finsupp.sum, Finset.sum_congr rfl hinner]
  refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw i).le (mul_self_nonneg (x i)))
    ⟨i₀, hi₀, mul_pos (hw i₀) (mul_self_pos.mpr (Finsupp.mem_support_iff.mp hi₀))⟩

/-- The real identity matrix `1 : Matrix n n ℝ` is positive definite. -/
theorem posDef_one_real (n : Type*) [DecidableEq n] :
    (1 : Matrix n n ℝ).PosDef := by
  rw [← Matrix.diagonal_one]
  exact posDef_diagonal_of_pos fun _ ↦ one_pos

/-- For any square matrix `U` over `ℝ` with invertible determinant and any positive-definite
matrix `P`, the congruence `Uᵀ * P * U` is positive definite. -/
theorem posDef_transpose_mul_mul {n : Type*} [Fintype n] [DecidableEq n]
    {P U : Matrix n n ℝ} (hP : P.PosDef) (hU : IsUnit U.det) :
    (Uᵀ * P * U).PosDef := by
  have hker : LinearMap.ker (Matrix.mulVecLin U) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    have hzero : (U⁻¹ * U) *ᵥ x = 0 := by rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    rwa [Matrix.nonsing_inv_mul U hU, Matrix.one_mulVec] at hzero
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hP.conjTranspose_mul_mul_same (LinearMap.ker_eq_bot.mp hker)

/-- For any square matrix `U` over `ℝ` with invertible determinant, `Uᵀ * U` is positive
definite. -/
theorem posDef_transpose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (hU : IsUnit U.det) :
    (Uᵀ * U).PosDef := by
  simpa only [Matrix.mul_one] using
    posDef_transpose_mul_mul (posDef_one_real n) hU

/-- For any square matrix `U` over `ℝ` with invertible determinant, `U * Uᵀ` is positive
definite. -/
theorem posDef_mul_transpose_self {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (hU : IsUnit U.det) :
    (U * Uᵀ).PosDef := by
  have hUt : IsUnit Uᵀ.det := by rwa [Matrix.det_transpose]
  simpa only [Matrix.transpose_transpose] using posDef_transpose_mul_self hUt

/-- Positive definiteness is preserved by `wedgeTwoMatrix`: if `P` is `PosDef`, then
`wedgeTwoMatrix P` is `PosDef`. -/
theorem posDef_wedgeTwoMatrix {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef) :
    (wedgeTwoMatrix P).PosDef := by
  classical
  let u := hP.isHermitian.eigenvectorUnitary
  let U : Matrix (Fin d) (Fin d) ℝ := u.1
  have hspec : P = U * Matrix.diagonal hP.isHermitian.eigenvalues * Uᵀ := by
    have h := hP.isHermitian.spectral_theorem
    simpa only [U, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hev_pos : ∀ i, 0 < hP.isHermitian.eigenvalues i := hP.eigenvalues_pos
  have hU_unit : IsUnit U.det := by
    have hUU : U * Uᵀ = 1 := by
      have hm := (Unitary.mem_iff.mp u.2).2
      simpa only [U, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hm
    refine isUnit_iff_exists_inv.mpr ⟨Uᵀ.det, ?_⟩
    rw [← Matrix.det_mul, hUU, Matrix.det_one]
  have hD_pos : (wedgeTwoMatrix (Matrix.diagonal hP.isHermitian.eigenvalues)).PosDef := by
    have hdiag_eq : wedgeTwoMatrix (Matrix.diagonal hP.isHermitian.eigenvalues) =
        Matrix.diagonal (fun p : AntisymmPair d ↦
          hP.isHermitian.eigenvalues p.1.1 * hP.isHermitian.eigenvalues p.1.2) := by
      ext ⟨⟨i₁, i₂⟩, hi⟩ ⟨⟨j₁, j₂⟩, hj⟩
      by_cases hpq : (⟨(i₁, i₂), hi⟩ : AntisymmPair d) = ⟨(j₁, j₂), hj⟩
      · cases hpq
        have h12 : i₁ ≠ i₂ := ne_of_lt hi
        rw [wedgeTwoMatrix_apply, Matrix.diagonal_apply_eq]
        simp [h12, h12.symm]
      · rw [wedgeTwoMatrix_apply, Matrix.diagonal_apply_ne _ hpq]
        have hne : ¬(i₁ = j₁ ∧ i₂ = j₂) := fun ⟨e1, e2⟩ ↦ hpq (by subst e1; subst e2; rfl)
        by_cases h1 : i₁ = j₁
        · subst h1
          have h2 : i₂ ≠ j₂ := fun e2 ↦ hne ⟨rfl, e2⟩
          have h12 : i₁ ≠ j₂ := ne_of_lt hj
          simp [Matrix.diagonal_apply, h2, h12]
        · by_cases h12 : i₁ = j₂
          · subst h12
            have h21 : i₂ ≠ j₁ := fun e21 ↦ absurd (lt_trans hi (e21 ▸ hj)) (lt_irrefl _)
            simp [Matrix.diagonal_apply, h1, h21]
          · simp [Matrix.diagonal_apply, h1, h12]
    rw [hdiag_eq]
    exact posDef_diagonal_of_pos fun p ↦ mul_pos (hev_pos p.1.1) (hev_pos p.1.2)
  have hWV_unit : IsUnit (wedgeTwoMatrix U)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_det_wedgeTwoMatrix hU_unit
  rw [hspec, wedgeTwoMatrix_mul, wedgeTwoMatrix_mul, ← wedgeTwoMatrix_transpose]
  have h1 : wedgeTwoMatrix U * wedgeTwoMatrix (Matrix.diagonal hP.isHermitian.eigenvalues) *
      (wedgeTwoMatrix U)ᵀ =
      ((wedgeTwoMatrix U)ᵀ)ᵀ * wedgeTwoMatrix (Matrix.diagonal hP.isHermitian.eigenvalues) *
        (wedgeTwoMatrix U)ᵀ := by
    rw [Matrix.transpose_transpose]
  rw [h1]
  exact posDef_transpose_mul_mul hD_pos hWV_unit

end Papers.arxiv_2211_08286

end
