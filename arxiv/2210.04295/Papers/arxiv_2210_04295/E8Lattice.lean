module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Absolute Minima of
   Potentials of Certain Regular Spherical Configurations", arXiv:2210.04295,
   https://arxiv.org/abs/2210.04295, DOI: https://doi.org/10.1016/j.jat.2023.105930. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04295.Defs
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Plus

/-!
# Geometry, Lattice Bridge, and Symmetries of the $E_8$ Configuration

Cardinalities, coordinate characterizations, `TauCeti` $D_8^+$ lattice bridge, minimal-vector
properties, signed-permutation symmetries, and universal dot-product summation for
$\overline{\omega}_{240}, \overline{\omega}_{2160} \subset S^7$.

## Source correspondence

* `main.tex` (`arXiv:2210.04295v1`):
  - `main.tex:269-272`: coordinate $E_8$ lattice, minimal vectors $\overline{\omega}_{240}$, and
    dual configuration $\overline{\omega}_{2160}$.
-/

public section
noncomputable section
open Finset Polynomial Quadrature
open scoped RealInnerProductSpace
namespace Papers.arxiv_2210_04295

/-! ### 1. Sign Helpers and Parity Bijections -/

private lemma sgn_ne (b : Bool) : (if b then (-1 : ℝ) else 1) ≠ 0 := by cases b <;> norm_num
private lemma abs_sgn (b : Bool) : |(if b then (-1 : ℝ) else 1)| = 1 := by cases b <;> norm_num
private lemma abs_sgn_mul (b : Bool) {c : ℝ} (hc : 0 ≤ c) :
    |(if b then (-1 : ℝ) else 1) * c| = c := by cases b <;> simp [abs_of_nonneg hc]
private lemma abs_sgn_mul_r (b : Bool) (r : ℝ) : |(if b then (-1 : ℝ) else 1) * r| = |r| := by
  cases b <;> simp
private lemma sgn_eq_iff {a b : Bool} :
    (if a then (-1 : ℝ) else 1) = (if b then (-1 : ℝ) else 1) ↔ a = b := by
  cases a <;> cases b <;> norm_num
private lemma sgn_dec_mul {r c : ℝ} (hr : |r| = c) :
    (if decide (r < 0) = true then (-1 : ℝ) else 1) * c = r := by
  by_cases h : r < 0 <;> simp [h, ← hr, abs_of_neg, abs_of_nonneg (not_lt.mp h)]
/-- Product of the sign indicator of $r$ and $r$ itself equals $|r|$. -/
theorem abs_eq_sgn_mul (r : ℝ) :
    (if decide (r < 0) = true then (-1 : ℝ) else 1) * r = |r| := by
  by_cases h : r < 0 <;> simp [h, abs_of_neg, abs_of_nonneg (not_lt.mp h)]
private lemma sgn_lt_iff (b : Bool) {c : ℝ} (hc : 0 < c) :
    (if b then (-1 : ℝ) else 1) * c < 0 ↔ b = true := by cases b <;> simp [hc, not_lt.mpr hc.le]
private lemma card_true_fin8 (f : Fin 8 → Bool) :
    (univ.filter fun i : Fin 8 ↦ f i = true).card =
      (univ.filter fun j : Fin 7 ↦ f j.castSucc = true).card +
        (if f (Fin.last 7) = true then 1 else 0) := by
  simp only [card_filter, Fin.sum_univ_castSucc]
private def fin8ParityEquiv (P : ℕ → Prop) [DecidablePred P] (hP : ∀ n, P (n + 1) ↔ ¬ P n) :
    {f : Fin 8 → Bool // P (univ.filter fun i : Fin 8 ↦ f i = true).card} ≃ (Fin 7 → Bool) where
  toFun f j := f.1 j.castSucc
  invFun g := ⟨Fin.snoc g (decide (¬ P (univ.filter fun j : Fin 7 ↦ g j = true).card)), by
    rw [card_true_fin8]; simp only [Fin.snoc_castSucc, Fin.snoc_last, decide_eq_true_eq]
    split_ifs with h <;> [exact h; exact (hP _).mpr h]⟩
  left_inv f := by
    ext i; induction i using Fin.lastCases with
    | cast j => simp
    | last => have hf := f.2; rw [card_true_fin8] at hf; simp only [Fin.snoc_last]
              cases h : f.1 (Fin.last 7) <;> simp_all
  right_inv g := by ext j; simp
/-- Explicit bijection between `EvenBoolVec8` and `Fin 7 → Bool`. -/
def evenBoolVec8Equiv : EvenBoolVec8 ≃ (Fin 7 → Bool) :=
  fin8ParityEquiv Even fun _ ↦ Nat.even_add_one
/-- Explicit bijection between `OddBoolVec8` and `Fin 7 → Bool`. -/
def oddBoolVec8Equiv : OddBoolVec8 ≃ (Fin 7 → Bool) :=
  fin8ParityEquiv Odd fun _ ↦ Nat.odd_add_one
/-- Cardinality of `EvenBoolVec8` is $2^7 = 128$. -/
@[simp] theorem card_EvenBoolVec8 : Fintype.card EvenBoolVec8 = 128 := by
  rw [Fintype.card_congr evenBoolVec8Equiv, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]; norm_num
/-- Cardinality of `OddBoolVec8` is $2^7 = 128$. -/
@[simp] theorem card_OddBoolVec8 : Fintype.card OddBoolVec8 = 128 := by
  rw [Fintype.card_congr oddBoolVec8Equiv, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]; norm_num

/-! ### 2. Cardinalities and Disjointness of $\overline{\omega}_{240}$ and
$\overline{\omega}_{2160}$ -/

private lemma card_ordered_pairs_fin8 : Fintype.card {q : Fin 8 × Fin 8 // q.1 < q.2} = 28 := by
  rw [Fintype.card_subtype]; decide
/-- Cardinality of $\widetilde{\omega}_{112} \subset S^7$ is $112$. -/
@[simp] theorem card_e8Type1Set : e8Type1Set.card = 112 := by
  rw [e8Type1Set_def, card_image_of_injective _ e8Type1Point_injective, card_univ,
    Fintype.card_prod, Fintype.card_prod, card_ordered_pairs_fin8, Fintype.card_bool]
/-- Cardinality of $\widetilde{\omega}_{128} \subset S^7$ is $128$. -/
@[simp] theorem card_e8Type2Set : e8Type2Set.card = 128 := by
  rw [e8Type2Set_def, card_image_of_injective _ e8Type2Point_injective, card_univ,
    card_EvenBoolVec8]
/-- Cardinality of $\overline{\omega}_{240} \subset S^7$ is $240$. -/
@[simp] theorem card_e8Set : e8Set.card = 240 := by
  rw [e8Set_def, card_union_of_disjoint disjoint_e8Type1Set_e8Type2Set,
    card_e8Type1Set, card_e8Type2Set]
/-- Injectivity of the $1120$-point parametrization of $\overline{\omega}_{2160}$. -/
theorem e8DualType1Point_injective : Function.Injective e8DualType1Point := by
  intro ⟨⟨S₁, _⟩, f₁⟩ ⟨⟨S₂, _⟩, f₂⟩ h
  have hv (i : Fin 8) := congrArg (fun u : UnitSphere 7 ↦ u.1 i) h
  have hS : S₁ = S₂ := by
    ext i; have hi := hv i; rw [e8DualType1Point_apply, e8DualType1Point_apply] at hi
    constructor <;> intro hm <;> by_contra hn <;> simp only [hm, hn, ↓reduceDIte] at hi
    · exact div_ne_zero (sgn_ne _) (by norm_num) hi
    · exact div_ne_zero (sgn_ne _) (by norm_num) hi.symm
  subst hS; have hf : f₁ = f₂ := by
    funext ⟨i, hi⟩; have hvi := hv i; rw [e8DualType1Point_apply, e8DualType1Point_apply] at hvi
    simp only [hi, ↓reduceDIte] at hvi; exact sgn_eq_iff.mp (by linarith)
  subst hf; rfl
/-- Injectivity of the $16$-point parametrization of $\overline{\omega}_{2160}$. -/
theorem e8DualType2Point_injective : Function.Injective e8DualType2Point := by
  intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  have hv (k : Fin 8) := congrArg (fun u : UnitSphere 7 ↦ u.1 k) h
  have hi : i₁ = i₂ := by
    by_contra hne; have h1 := hv i₁; rw [e8DualType2Point_apply, e8DualType2Point_apply] at h1
    simp only [↓reduceIte, hne] at h1; exact sgn_ne b₁ h1
  subst hi; have h1 := hv i₁; rw [e8DualType2Point_apply, e8DualType2Point_apply] at h1
  simp only [↓reduceIte] at h1; obtain rfl := sgn_eq_iff.mp h1; rfl
/-- Injectivity of the $1024$-point parametrization of $\overline{\omega}_{2160}$. -/
theorem e8DualType3Point_injective : Function.Injective e8DualType3Point := by
  intro ⟨i₁, f₁⟩ ⟨i₂, f₂⟩ h
  have hv (k : Fin 8) := congrArg (fun u : UnitSphere 7 ↦ u.1 k) h
  have hi : i₁ = i₂ := by
    by_contra hne; have h1 := congrArg abs (hv i₁)
    rw [e8DualType3Point_apply, e8DualType3Point_apply] at h1
    simp only [↓reduceIte, hne, abs_mul, abs_sgn, one_mul] at h1; norm_num at h1
  subst hi; have hf : f₁ = f₂ := by
    ext k; have hk := hv k; rw [e8DualType3Point_apply, e8DualType3Point_apply] at hk
    exact sgn_eq_iff.mp (mul_right_cancel₀ (by split_ifs <;> norm_num) hk)
  subst hf; rfl
/-- Coordinate characterization of the $1120$-point subset of $\overline{\omega}_{2160}$. -/
theorem mem_e8DualType1Set_iff (u : UnitSphere 7) :
    u ∈ e8DualType1Set ↔ ∃ S : Finset (Fin 8), S.card = 4 ∧
      (∀ i ∈ S, |(u : EuclideanSpace ℝ (Fin 8)) i| = 1 / 2) ∧
      (∀ i ∉ S, (u : EuclideanSpace ℝ (Fin 8)) i = 0) := by
  rw [e8DualType1Set_def]; simp only [mem_image, mem_univ, true_and]; constructor
  · rintro ⟨⟨⟨S, hS⟩, f⟩, rfl⟩; refine ⟨S, hS, fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;>
      rw [e8DualType1Point_apply]
    · simp only [hi, ↓reduceDIte, abs_div, abs_sgn]; norm_num
    · simp only [hi, ↓reduceDIte]
  · rintro ⟨S, hS, hin, hout⟩; refine ⟨⟨⟨S, hS⟩, fun i ↦ decide (u.1 i.1 < 0)⟩, ?_⟩
    ext i; rw [e8DualType1Point_apply]; by_cases hi : i ∈ S
    · simp only [hi, ↓reduceDIte]; rw [div_eq_mul_one_div]; exact sgn_dec_mul (hin i hi)
    · simp only [hi, ↓reduceDIte]; exact (hout i hi).symm
private lemma abs_e8DualType2_mem {u : UnitSphere 7} (hu : u ∈ e8DualType2Set) :
    (∃ i : Fin 8, |u.1 i| = 1) ∧ (∀ k : Fin 8, |u.1 k| = 0 ∨ |u.1 k| = 1) := by
  rw [e8DualType2Set_def, mem_image] at hu; rcases hu with ⟨⟨i, b⟩, -, rfl⟩
  exact ⟨⟨i, by rw [e8DualType2Point_apply]; simp [abs_sgn]⟩, fun k ↦ by
    rw [e8DualType2Point_apply]; by_cases hk : k = i <;> [right; left] <;> simp [hk, abs_sgn]⟩
private lemma abs_e8DualType3_mem {u : UnitSphere 7} (hu : u ∈ e8DualType3Set) (k : Fin 8) :
    |u.1 k| = 3 / 4 ∨ |u.1 k| = 1 / 4 := by
  rw [e8DualType3Set_def, mem_image] at hu; rcases hu with ⟨p, -, rfl⟩
  rw [e8DualType3Point_apply, abs_mul, abs_sgn, one_mul]
  by_cases hk : k = p.1 <;> [left; right] <;> simp only [hk, ↓reduceIte] <;> norm_num
/-- Type 1 ($1120$) and Type 2 ($16$) subsets of $\overline{\omega}_{2160}$ are disjoint. -/
theorem disjoint_e8DualType1Set_e8DualType2Set : Disjoint e8DualType1Set e8DualType2Set := by
  rw [disjoint_left]; simp only [mem_e8DualType1Set_iff]; rintro u ⟨S, -, hin, hout⟩ hu2
  rcases (abs_e8DualType2_mem hu2).1 with ⟨i, hi⟩; by_cases hm : i ∈ S
  · linarith [hin i hm]
  · rw [hout i hm, abs_zero] at hi; norm_num at hi
/-- Type 1 ($1120$) and Type 3 ($1024$) subsets of $\overline{\omega}_{2160}$ are disjoint. -/
theorem disjoint_e8DualType1Set_e8DualType3Set : Disjoint e8DualType1Set e8DualType3Set := by
  rw [disjoint_left]; simp only [mem_e8DualType1Set_iff]; rintro u ⟨S, -, hin, hout⟩ hu3
  rcases abs_e8DualType3_mem hu3 0 with h | h <;> by_cases hm : (0 : Fin 8) ∈ S <;>
    first | linarith [hin 0 hm] | (rw [hout 0 hm, abs_zero] at h; norm_num at h)
/-- Type 2 ($16$) and Type 3 ($1024$) subsets of $\overline{\omega}_{2160}$ are disjoint. -/
theorem disjoint_e8DualType2Set_e8DualType3Set : Disjoint e8DualType2Set e8DualType3Set := by
  rw [disjoint_left]; intro u hu2 hu3; rcases (abs_e8DualType2_mem hu2).2 0 with h2 | h2 <;>
    rcases abs_e8DualType3_mem hu3 0 with h3 | h3 <;> linarith
/-- Cardinality of the $1120$-point subset of $\overline{\omega}_{2160}$. -/
@[simp] theorem card_e8DualType1Set : e8DualType1Set.card = 1120 := by
  rw [e8DualType1Set_def, card_image_of_injective _ e8DualType1Point_injective, card_univ,
    Fintype.card_sigma]
  have ht (S : {S : Finset (Fin 8) // S.card = 4}) : Fintype.card (S.1 → Bool) = 16 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, S.2]; norm_num
  have hs : Fintype.card {S : Finset (Fin 8) // S.card = 4} =
      (powersetCard 4 (univ : Finset (Fin 8))).card := by
    rw [← Fintype.card_coe]; exact Fintype.card_congr
      ⟨fun S ↦ ⟨S.1, mem_powersetCard_univ.mpr S.2⟩,
       fun S ↦ ⟨S.1, mem_powersetCard_univ.mp S.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  simp_rw [ht, sum_const, card_univ]; rw [hs, card_powersetCard, card_univ, Fintype.card_fin]
  norm_num [Nat.choose]
/-- Cardinality of the $16$-point subset of $\overline{\omega}_{2160}$. -/
@[simp] theorem card_e8DualType2Set : e8DualType2Set.card = 16 := by
  rw [e8DualType2Set_def, card_image_of_injective _ e8DualType2Point_injective, card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
/-- Cardinality of the $1024$-point subset of $\overline{\omega}_{2160}$. -/
@[simp] theorem card_e8DualType3Set : e8DualType3Set.card = 1024 := by
  rw [e8DualType3Set_def, card_image_of_injective _ e8DualType3Point_injective, card_univ,
    Fintype.card_prod, Fintype.card_fin, card_OddBoolVec8]
/-- Cardinality of $\overline{\omega}_{2160} \subset S^7$ is $2160$. -/
@[simp] theorem card_e8DualSet : e8DualSet.card = 2160 := by
  rw [e8DualSet_def, card_union_of_disjoint, card_union_of_disjoint, card_e8DualType1Set,
    card_e8DualType2Set, card_e8DualType3Set]
  · exact disjoint_e8DualType1Set_e8DualType2Set
  · exact disjoint_union_left.mpr
      ⟨disjoint_e8DualType1Set_e8DualType3Set, disjoint_e8DualType2Set_e8DualType3Set⟩

/-! ### 3. Membership Characterizations, `TauCeti` Lattice Bridge, and Minimal Vectors -/

/-- Coordinate characterization of $\widetilde{\omega}_{112}$. -/
theorem mem_e8Type1Set_iff (u : UnitSphere 7) :
    u ∈ e8Type1Set ↔ ∃ i j : Fin 8, i ≠ j ∧
      |(u : EuclideanSpace ℝ (Fin 8)) i| = 1 / Real.sqrt 2 ∧
      |(u : EuclideanSpace ℝ (Fin 8)) j| = 1 / Real.sqrt 2 ∧
      ∀ k : Fin 8, k ≠ i → k ≠ j → (u : EuclideanSpace ℝ (Fin 8)) k = 0 := by
  rw [e8Type1Set_def, mem_image]; constructor
  · have hc : 0 ≤ 1 / Real.sqrt 2 := by positivity
    rintro ⟨⟨⟨⟨i, j⟩, hij⟩, a, b⟩, -, rfl⟩; refine ⟨i, j, hij.ne, ?_, ?_, fun k h1 h2 ↦ ?_⟩ <;>
      rw [e8Type1Point_apply]
    · simp only [↓reduceIte]; exact abs_sgn_mul a hc
    · simp only [hij.ne.symm, ↓reduceIte]; exact abs_sgn_mul b hc
    · simp only [h1, ↓reduceIte, h2]
  · rintro ⟨i, j, hij, hi, hj, hz⟩; wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hj hi (fun k h1 h2 ↦ hz k h2 h1)
        (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    refine ⟨(⟨(i, j), hlt⟩, decide (u.1 i < 0), decide (u.1 j < 0)), mem_univ _, ?_⟩
    ext k; rw [e8Type1Point_apply]; by_cases hki : k = i
    · subst hki; simp only [↓reduceIte]; exact sgn_dec_mul hi
    · by_cases hkj : k = j
      · subst hkj; simp only [hki, ↓reduceIte]; exact sgn_dec_mul hj
      · simp only [hki, hkj, ↓reduceIte]; exact (hz k hki hkj).symm
/-- Coordinate characterization of $\widetilde{\omega}_{128}$. -/
theorem mem_e8Type2Set_iff (u : UnitSphere 7) :
    u ∈ e8Type2Set ↔
      (∀ i : Fin 8, |(u : EuclideanSpace ℝ (Fin 8)) i| = 1 / (2 * Real.sqrt 2)) ∧
      Even (Finset.univ.filter fun i : Fin 8 ↦ (u : EuclideanSpace ℝ (Fin 8)) i < 0).card := by
  rw [e8Type2Set_def, mem_image]; have hc : 0 < 1 / (2 * Real.sqrt 2) := by positivity
  constructor
  · rintro ⟨f, -, rfl⟩; exact ⟨fun i ↦ by rw [e8Type2Point_apply]; exact abs_sgn_mul _ hc.le,
      by simp_rw [e8Type2Point_apply, sgn_lt_iff _ hc]; exact f.2⟩
  · rintro ⟨habs, hev⟩
    refine ⟨⟨fun i ↦ decide (u.1 i < 0), by simpa using hev⟩, mem_univ _, ?_⟩
    ext i; rw [e8Type2Point_apply]; exact sgn_dec_mul (habs i)
/-- Coordinate characterization of $\overline{\omega}_{240}$. -/
theorem mem_e8Set_iff (u : UnitSphere 7) :
    u ∈ e8Set ↔
      (∃ i j : Fin 8, i ≠ j ∧ |(u : EuclideanSpace ℝ (Fin 8)) i| = 1 / Real.sqrt 2 ∧
        |(u : EuclideanSpace ℝ (Fin 8)) j| = 1 / Real.sqrt 2 ∧
        ∀ k : Fin 8, k ≠ i → k ≠ j → (u : EuclideanSpace ℝ (Fin 8)) k = 0) ∨
      ((∀ i : Fin 8, |(u : EuclideanSpace ℝ (Fin 8)) i| = 1 / (2 * Real.sqrt 2)) ∧
        Even (Finset.univ.filter fun i : Fin 8 ↦
          (u : EuclideanSpace ℝ (Fin 8)) i < 0).card) := by
  rw [e8Set_def, mem_union, mem_e8Type1Set_iff, mem_e8Type2Set_iff]
/-- Coordinate characterization of the $16$-point subset of $\overline{\omega}_{2160}$. -/
theorem mem_e8DualType2Set_iff (u : UnitSphere 7) :
    u ∈ e8DualType2Set ↔ ∃ i : Fin 8, |(u : EuclideanSpace ℝ (Fin 8)) i| = 1 ∧
      ∀ k : Fin 8, k ≠ i → (u : EuclideanSpace ℝ (Fin 8)) k = 0 := by
  rw [e8DualType2Set_def, mem_image]; constructor
  · rintro ⟨⟨i, b⟩, -, rfl⟩; exact ⟨i, by rw [e8DualType2Point_apply]; simp [abs_sgn],
      fun k hk ↦ by rw [e8DualType2Point_apply]; simp [hk]⟩
  · rintro ⟨i, hi, hz⟩; refine ⟨(i, decide (u.1 i < 0)), mem_univ _, ?_⟩
    ext k; rw [e8DualType2Point_apply]; by_cases hk : k = i
    · subst hk; simp only [↓reduceIte]; simpa only [mul_one] using sgn_dec_mul hi
    · simp only [hk, ↓reduceIte]; exact (hz k hk).symm
/-- Coordinate characterization of the $1024$-point subset of $\overline{\omega}_{2160}$. -/
theorem mem_e8DualType3Set_iff (u : UnitSphere 7) :
    u ∈ e8DualType3Set ↔
      (∃ i : Fin 8, |(u : EuclideanSpace ℝ (Fin 8)) i| = 3 / 4 ∧
        ∀ k : Fin 8, k ≠ i → |(u : EuclideanSpace ℝ (Fin 8)) k| = 1 / 4) ∧
      Odd (Finset.univ.filter fun i : Fin 8 ↦ (u : EuclideanSpace ℝ (Fin 8)) i < 0).card := by
  rw [e8DualType3Set_def, mem_image]; constructor
  · rintro ⟨⟨i, f⟩, -, rfl⟩
    have hc (k : Fin 8) : 0 < (if k = i then (3 / 4 : ℝ) else 1 / 4) := by
      split_ifs <;> norm_num
    refine ⟨⟨i, ?_, fun k hk ↦ ?_⟩, ?_⟩
    · rw [e8DualType3Point_apply]; simp only [↓reduceIte]; exact abs_sgn_mul (f.1 i) (by norm_num)
    · rw [e8DualType3Point_apply]; simp only [hk, ↓reduceIte]
      exact abs_sgn_mul (f.1 k) (by norm_num)
    · simp_rw [e8DualType3Point_apply, fun k ↦ sgn_lt_iff (f.1 k) (hc k)]; exact f.2
  · rintro ⟨⟨i, hi, hother⟩, hodd⟩
    refine ⟨(i, ⟨fun k ↦ decide (u.1 k < 0), by simpa using hodd⟩), mem_univ _, ?_⟩
    ext k; rw [e8DualType3Point_apply]; by_cases hk : k = i
    · subst hk; simp only [↓reduceIte]; exact sgn_dec_mul hi
    · simp only [hk, ↓reduceIte]; exact sgn_dec_mul (hother k hk)
/-- Coordinate characterization of $\overline{\omega}_{2160}$. -/
theorem mem_e8DualSet_iff (u : UnitSphere 7) :
    u ∈ e8DualSet ↔
      (∃ S : Finset (Fin 8), S.card = 4 ∧
        (∀ i ∈ S, |(u : EuclideanSpace ℝ (Fin 8)) i| = 1 / 2) ∧
        (∀ i ∉ S, (u : EuclideanSpace ℝ (Fin 8)) i = 0)) ∨
      (∃ i : Fin 8, |(u : EuclideanSpace ℝ (Fin 8)) i| = 1 ∧
        ∀ k : Fin 8, k ≠ i → (u : EuclideanSpace ℝ (Fin 8)) k = 0) ∨
      ((∃ i : Fin 8, |(u : EuclideanSpace ℝ (Fin 8)) i| = 3 / 4 ∧
        ∀ k : Fin 8, k ≠ i → |(u : EuclideanSpace ℝ (Fin 8)) k| = 1 / 4) ∧
        Odd (Finset.univ.filter fun i : Fin 8 ↦ (u : EuclideanSpace ℝ (Fin 8)) i < 0).card) := by
  rw [e8DualSet_def, mem_union, mem_union, mem_e8DualType1Set_iff, mem_e8DualType2Set_iff,
    mem_e8DualType3Set_iff, or_assoc]
/-- Canonical `TauCeti` lattice bridge: `e8CoordLattice` coincides with the $\mathbb{R}$-embedding
of the even unimodular lattice $D_8^+$ (`TauCeti.IntegralLattice.checkerboardPlusLattice 8`). -/
theorem mem_e8CoordLattice_iff_exists_checkerboardPlusLattice (v : EuclideanSpace ℝ (Fin 8)) :
    v ∈ e8CoordLattice ↔
      ∃ q ∈ (TauCeti.IntegralLattice.checkerboardPlusLattice 8 (by decide)).carrier,
        ∀ i : Fin 8, v i = (q i : ℝ) := by
  rw [mem_e8CoordLattice_iff]
  simp only [TauCeti.IntegralLattice.checkerboardPlusLattice_carrier,
    TauCeti.IntegralLattice.mem_checkerboardPlusCarrier_iff 8 (by decide : Even 8),
    TauCeti.IntegralLattice.mem_checkerboardLattice_carrier_iff]
  constructor
  · rintro ⟨hint | hhalf, m, hm⟩
    · choose k hk using hint
      refine ⟨fun i ↦ (k i : ℚ), Or.inl ⟨fun i ↦ ⟨k i, rfl⟩, m, ?_⟩, fun i ↦ by simp [hk i]⟩
      dsimp only; exact_mod_cast Int.cast_injective (α := ℝ) (by simpa [hk] using hm)
    · choose k hk using hhalf
      have hsum_k : (∑ i : Fin 8, k i) = 2 * (m - 2) := Int.cast_injective (α := ℝ) (by
        have hsum_r : (∑ i : Fin 8, v i) = (∑ i : Fin 8, (k i : ℝ)) + 4 := by
          simp_rw [hk, sum_add_distrib, sum_const, card_univ, Fintype.card_fin]; norm_num
        push_cast; linarith [hm, hsum_r])
      refine ⟨fun i ↦ (k i : ℚ) + 1 / 2, Or.inr ⟨fun i ↦ ⟨k i, ?_⟩, m - 2, ?_⟩,
        fun i ↦ by simp [hk i]⟩
      · simp [Pi.sub_apply, TauCeti.IntegralLattice.checkerboardSpinor_apply]
      · simp only [Pi.sub_apply, TauCeti.IntegralLattice.checkerboardSpinor_apply,
          add_sub_cancel_right]; exact_mod_cast hsum_k
  · rintro ⟨q, (⟨hz, m, hm⟩ | ⟨hz, m, hm⟩), hvq⟩
    · choose z hzq using hz
      refine ⟨Or.inl fun i ↦ ⟨z i, by simp [hvq i, hzq i]⟩, m, ?_⟩
      simpa [hvq] using (by exact_mod_cast hm : (∑ i : Fin 8, (q i : ℝ)) = 2 * (m : ℝ))
    · choose z hzq using hz
      have hq_eq (i : Fin 8) : q i = (z i : ℚ) + 1 / 2 := by
        have hi := hzq i
        simp only [Pi.sub_apply, TauCeti.IntegralLattice.checkerboardSpinor_apply] at hi; linarith
      refine ⟨Or.inr fun i ↦ ⟨z i, by simp [hvq i, hq_eq i]⟩, m + 2, ?_⟩
      have h4 : (∑ i : Fin 8, (q i - 1 / 2)) = (∑ i : Fin 8, q i) - 4 := by
        simp [sum_sub_distrib]; norm_num
      have hsum_sub : (∑ i : Fin 8, (q i - 1 / 2)) = 2 * (m : ℚ) := by
        simpa [Pi.sub_apply, TauCeti.IntegralLattice.checkerboardSpinor_apply] using hm
      have hsum_q : (∑ i : Fin 8, q i) = 2 * ((m + 2 : ℤ) : ℚ) := by push_cast; linarith
      simpa [hvq] using (by exact_mod_cast hsum_q :
        (∑ i : Fin 8, (q i : ℝ)) = 2 * ((m + 2 : ℤ) : ℝ))
private lemma half_int_sq_ge_quarter (k : ℤ) : (1 / 4 : ℝ) ≤ ((k : ℝ) + 1 / 2) ^ 2 := by
  have h1 : (1 : ℝ) ≤ |(2 * (k : ℝ) + 1)| :=
    by exact_mod_cast Int.one_le_abs (show (2 * k + 1 : ℤ) ≠ 0 by omega)
  nlinarith [sq_abs (2 * (k : ℝ) + 1), abs_nonneg (2 * (k : ℝ) + 1)]
/-- Every nonzero vector in the $E_8$ coordinate lattice has squared norm at least $2$. -/
theorem e8CoordLattice_norm_sq_ge_two {v : EuclideanSpace ℝ (Fin 8)}
    (hv : v ∈ e8CoordLattice) (hv0 : v ≠ 0) : 2 ≤ ‖v‖ ^ 2 := by
  rw [mem_e8CoordLattice_iff] at hv; rcases hv with ⟨hint | hhalf, m, hm⟩
  · choose k hk using hint
    have hsum_k : (∑ i : Fin 8, k i) = 2 * m :=
      Int.cast_injective (α := ℝ) (by simpa [hk] using hm)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 8, k i₀ ≠ 0 := by
      by_contra! hall; exact hv0 (by ext i; simp [hk i, hall i])
    have hpos : (1 : ℤ) ≤ ∑ i : Fin 8, k i ^ 2 :=
      le_trans (by have := Int.one_le_abs hi₀; nlinarith [abs_nonneg (k i₀), sq_abs (k i₀)])
        (single_le_sum (fun j _ ↦ sq_nonneg (k j)) (mem_univ i₀))
    have hev : Even (∑ i : Fin 8, k i ^ 2) := by
      rw [show (∑ i : Fin 8, k i ^ 2) = (∑ i : Fin 8, (k i ^ 2 - k i)) + 2 * m by
        rw [← hsum_k, sum_sub_distrib]; ring]
      refine (even_sum _ fun i _ ↦ ?_).add ⟨m, by ring⟩
      rw [show k i ^ 2 - k i = k i * (k i - 1) by ring]
      rcases Int.even_or_odd (k i) with he | ho <;>
        [exact he.mul_right _; exact (ho.sub_odd odd_one).mul_left _]
    rcases hev with ⟨r, hr⟩
    have hsq : ∑ i : Fin 8, ‖v i‖ ^ 2 = ((∑ i : Fin 8, k i ^ 2 : ℤ) : ℝ) := by
      simp_rw [hk, Real.norm_eq_abs, sq_abs]; push_cast; rfl
    rw [EuclideanSpace.norm_sq_eq, hsq]; exact_mod_cast (show (2 : ℤ) ≤ ∑ i, k i ^ 2 by omega)
  · choose k hk using hhalf
    have hle : ∑ _i : Fin 8, (1 / 4 : ℝ) ≤ ∑ i : Fin 8, ‖v i‖ ^ 2 := sum_le_sum fun i _ ↦ by
      rw [hk i, Real.norm_eq_abs, sq_abs]; exact half_int_sq_ge_quarter _
    rw [EuclideanSpace.norm_sq_eq]; simp only [sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hle; linarith
private lemma sqrt2_mul_eq {r c : ℝ} (hr : |r| = c) :
    Real.sqrt 2 * r = if r < 0 then -(Real.sqrt 2 * c) else Real.sqrt 2 * c := by
  by_cases h : r < 0
  · simp only [h, ↓reduceIte]; rw [show r = -c by linarith [abs_of_neg h, hr]]; ring
  · simp only [h, ↓reduceIte]; rw [show r = c by linarith [abs_of_nonneg (not_lt.mp h), hr]]
private lemma sum_ite_half_fin8 (p : Fin 8 → Prop) [DecidablePred p] :
    (∑ i : Fin 8, if p i then (-1 / 2 : ℝ) else 1 / 2) = 4 - ((univ.filter p).card : ℝ) := by
  simp_rw [fun i : Fin 8 ↦ show (if p i then (-1 / 2 : ℝ) else 1 / 2) =
      (1 / 2 : ℝ) - if p i then (1 : ℝ) else 0 by split_ifs <;> norm_num,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, sum_boole]; norm_num
/-- Minimal-vector characterization: $u \in S^7$ belongs to $\overline{\omega}_{240}$ iff
$\sqrt{2} u$ belongs to the $E_8$ coordinate lattice. -/
theorem mem_e8Set_iff_sqrt_two_smul_mem_e8CoordLattice (u : UnitSphere 7) :
    u ∈ e8Set ↔ (Real.sqrt 2 • (u : EuclideanSpace ℝ (Fin 8))) ∈ e8CoordLattice := by
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsr2_1 : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 := by field_simp
  have hsr2_2 : Real.sqrt 2 * (1 / (2 * Real.sqrt 2)) = 1 / 2 := by field_simp
  constructor
  · intro hu; rw [mem_e8Set_iff] at hu; rw [mem_e8CoordLattice_iff]
    rcases hu with ⟨i, j, hij, hi, hj, hz⟩ | ⟨habs, hev⟩
    · let a : ℤ := if u.1 i < 0 then -1 else 1; let b : ℤ := if u.1 j < 0 then -1 else 1
      let c (r : Fin 8) : ℤ := if r = i then a else if r = j then b else 0
      have hcr (r : Fin 8) : (Real.sqrt 2 • u.1) r = (c r : ℝ) := by
        simp only [PiLp.smul_apply, smul_eq_mul, c, a, b]; by_cases hri : r = i
        · subst hri; simp only [↓reduceIte]; rw [sqrt2_mul_eq hi, hsr2_1]; split_ifs <;> norm_num
        · by_cases hrj : r = j
          · subst hrj; simp only [hri, ↓reduceIte]; rw [sqrt2_mul_eq hj, hsr2_1]
            split_ifs <;> norm_num
          · simp [hri, hrj, hz r hri hrj]
      refine ⟨Or.inl fun r ↦ ⟨c r, hcr r⟩, (a + b) / 2, ?_⟩
      have hsp (r : Fin 8) : (c r : ℝ) =
          (if r = i then (a : ℝ) else 0) + (if r = j then (b : ℝ) else 0) := by
        by_cases hri : r = i
        · subst hri; simp [c, hij]
        · by_cases hrj : r = j
          · subst hrj; simp [c, hij.symm]
          · simp [c, hri, hrj]
      simp_rw [hcr, hsp, sum_add_distrib, sum_ite_eq']
      simp only [mem_univ, ↓reduceIte]; dsimp [a, b]; split_ifs <;> norm_num
    · have hc (i : Fin 8) :
          (Real.sqrt 2 • u.1) i = if u.1 i < 0 then (-1 / 2 : ℝ) else 1 / 2 := by
        simpa [PiLp.smul_apply, smul_eq_mul, hsr2_2, neg_div] using sqrt2_mul_eq (habs i)
      refine ⟨Or.inr fun i ↦ by rw [hc i]; split_ifs <;> [exact ⟨-1, by norm_num⟩;
        exact ⟨0, by norm_num⟩], ?_⟩
      rcases hev with ⟨t, ht⟩; refine ⟨2 - (t : ℤ), ?_⟩; simp_rw [hc, sum_ite_half_fin8]
      rw [show (univ.filter fun i : Fin 8 ↦ u.1 i < 0).card = t + t from ht]; push_cast; ring
  · intro hv; rw [mem_e8CoordLattice_iff] at hv
    have hvnorm : ∑ i : Fin 8, ‖(Real.sqrt 2 • u.1) i‖ ^ 2 = 2 := by
      rw [← EuclideanSpace.norm_sq_eq, norm_smul, Real.norm_of_nonneg hs2pos.le,
        mem_sphere_zero_iff_norm.mp u.2, mul_one, Real.sq_sqrt (by norm_num)]
    rw [mem_e8Set_iff]; rcases hv with ⟨hint | hhalf, m, hm⟩
    · left; choose k hk using hint
      have hsq : (∑ i : Fin 8, k i ^ 2) = 2 := Int.cast_injective (α := ℝ) (by
        push_cast; exact (sum_congr rfl fun i _ ↦ by rw [hk i, Real.norm_eq_abs, sq_abs]).trans
          hvnorm)
      have hu (i : Fin 8) : k i = 0 ∨ k i ^ 2 = 1 := by
        have hle := hsq ▸ single_le_sum (fun j _ ↦ sq_nonneg (k j)) (mem_univ i)
        have : -1 ≤ k i ∧ k i ≤ 1 := ⟨by nlinarith, by nlinarith⟩
        rcases (by omega : k i = 0 ∨ k i = 1 ∨ k i = -1) with h | h | h <;> simp [h]
      let S := univ.filter fun i : Fin 8 ↦ k i ≠ 0
      have hSc : S.card = 2 := by
        have hite : (∑ i : Fin 8, k i ^ 2) = ∑ i : Fin 8, if k i ≠ 0 then (1 : ℤ) else 0 :=
          sum_congr rfl fun i _ ↦ by
            by_cases h : k i ≠ 0 <;> [simp [h, (hu i).resolve_left h]; simp [not_not.mp h]]
        rw [hite, sum_boole] at hsq; change ((S.card : ℕ) : ℤ) = 2 at hsq; omega
      rcases card_eq_two.mp hSc with ⟨i, j, hij, hSij⟩
      have habs (r : Fin 8) (hr : r ∈ S) : |u.1 r| = 1 / Real.sqrt 2 := by
        have hk1 : |(k r : ℝ)| = 1 := by
          rcases sq_eq_one_iff.mp ((hu r).resolve_left (mem_filter.mp hr).2) with h | h <;>
            simp [h]
        have hr' := congrArg abs (hk r)
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs2pos, hk1] at hr'
        exact eq_one_div_of_mul_eq_one_right hr'
      have hz (r : Fin 8) (hri : r ≠ i) (hrj : r ≠ j) : u.1 r = 0 := by
        have hk0 : k r = 0 := by simpa [S] using show r ∉ S by rw [hSij]; simp [hri, hrj]
        have hr' := hk r; simp only [PiLp.smul_apply, smul_eq_mul, hk0, Int.cast_zero] at hr'
        exact (mul_eq_zero.mp hr').resolve_left hs2pos.ne'
      exact ⟨i, j, hij, habs i (by rw [hSij]; simp), habs j (by rw [hSij]; simp), hz⟩
    · right; choose k hk using hhalf
      have hteq : ∀ i ∈ (univ : Finset (Fin 8)), (1 / 4 : ℝ) = ‖(Real.sqrt 2 • u.1) i‖ ^ 2 :=
        (sum_eq_sum_iff_of_le fun i _ ↦ by
          rw [hk i, Real.norm_eq_abs, sq_abs]; exact half_int_sq_ge_quarter (k i)).mp
          (by rw [hvnorm]; norm_num)
      have habs (i : Fin 8) : |u.1 i| = 1 / (2 * Real.sqrt 2) := by
        have hi := hteq i (mem_univ i); rw [Real.norm_eq_abs, sq_abs] at hi
        have ha : |(Real.sqrt 2 • u.1) i| = 1 / 2 :=
          (sq_eq_sq₀ (abs_nonneg _) (by norm_num)).mp (by rw [sq_abs]; linarith)
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs2pos] at ha
        rw [eq_div_iff (by positivity)]; linarith
      have hsum_neg : (∑ i : Fin 8, (Real.sqrt 2 • u.1) i) =
          4 - ((univ.filter fun i : Fin 8 ↦ u.1 i < 0).card : ℝ) := by
        simp_rw [fun i ↦ show (Real.sqrt 2 • u.1) i =
            if u.1 i < 0 then (-1 / 2 : ℝ) else 1 / 2 by
          simpa [PiLp.smul_apply, smul_eq_mul, hsr2_2, neg_div] using sqrt2_mul_eq (habs i)]
        exact sum_ite_half_fin8 _
      have hm_int : (4 - ((univ.filter fun i : Fin 8 ↦ u.1 i < 0).card : ℤ)) = 2 * m :=
        Int.cast_injective (α := ℝ) (by push_cast; linarith [hm, hsum_neg])
      exact ⟨habs, ⟨(2 - m).toNat, by omega⟩⟩

/-! ### 4. Signed-Permutation Symmetries and Dot-Product Summation on $\overline{\omega}_{240}$ -/

private lemma card_symmDiff_eq {α : Type*} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  rw [symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := card_sdiff_add_card_inter A B; have h2 := card_sdiff_add_card_inter B A
  rw [inter_comm] at h2; omega
/-- Symmetric difference of two finite sets of equal parity has even cardinality. -/
theorem parity_symmDiff {α : Type*} [DecidableEq α] {A B : Finset α}
    (h : (Even A.card ∧ Even B.card) ∨ (Odd A.card ∧ Odd B.card)) :
    Even (symmDiff A B).card := by
  have hcs := card_symmDiff_eq A B
  have h1 := card_le_card (inter_subset_left (s₁ := A) (s₂ := B))
  rcases h with ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ | ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ <;>
    [exact ⟨r + s - (A ∩ B).card, by omega⟩; exact ⟨r + s + 1 - (A ∩ B).card, by omega⟩]
/-- Inserting an element `j ∉ A` when `A.card` is odd produces an even-cardinality filter. -/
theorem even_insert_parity {A : Finset (Fin 8)} {j : Fin 8} (hj : j ∉ A) :
    Even (univ.filter fun k : Fin 8 ↦
      decide (k ∈ if Odd A.card then insert j A else A) = true).card := by
  rw [show (univ.filter fun k : Fin 8 ↦
      decide (k ∈ if Odd A.card then insert j A else A) = true) =
      if Odd A.card then insert j A else A by ext k; simp]
  split_ifs with ho
  · rw [card_insert_of_notMem hj]; exact ho.add_one
  · exact Nat.not_odd_iff_even.mp ho
/-- Cardinality of a `Fin 8` filter is invariant under coordinate permutation. -/
theorem card_filter_perm (σ : Equiv.Perm (Fin 8)) (P : Fin 8 → Prop) [DecidablePred P] :
    (univ.filter fun i ↦ P (σ i)).card = (univ.filter P).card :=
  card_bij (fun i _ ↦ σ i) (fun _ hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ σ.injective h) (fun j hj ↦ ⟨σ⁻¹ j, by simpa using hj, by simp⟩)
/-- Signed coordinate permutation on $\mathbb{R}^8$. -/
def signedPerm (σ : Equiv.Perm (Fin 8)) (ε : Fin 8 → Bool)
    (v : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun i ↦ (if ε i then (-1 : ℝ) else 1) * v (σ i)
/-- Coordinate evaluation of `signedPerm`. -/
theorem signedPerm_apply (σ : Equiv.Perm (Fin 8)) (ε : Fin 8 → Bool)
    (v : EuclideanSpace ℝ (Fin 8)) (i : Fin 8) :
    signedPerm σ ε v i = (if ε i then (-1 : ℝ) else 1) * v (σ i) := by rfl
/-- Signed coordinate permutations preserve the Euclidean inner product on $\mathbb{R}^8$. -/
theorem inner_signedPerm (σ : Equiv.Perm (Fin 8)) (ε : Fin 8 → Bool)
    (x y : EuclideanSpace ℝ (Fin 8)) : ⟪signedPerm σ ε x, signedPerm σ ε y⟫ = ⟪x, y⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, signedPerm_apply]
  simp_rw [fun i : Fin 8 ↦ show ((if ε i then (-1 : ℝ) else 1) * y (σ i)) *
    ((if ε i then (-1 : ℝ) else 1) * x (σ i)) = y (σ i) * x (σ i) by cases ε i <;> simp]
  exact Equiv.sum_comp σ fun j ↦ y j * x j
/-- Signed coordinate permutation restricted to the unit sphere $S^7$. -/
def signedPermSphere (σ : Equiv.Perm (Fin 8)) (ε : Fin 8 → Bool)
    (u : UnitSphere 7) : UnitSphere 7 :=
  ⟨signedPerm σ ε u.1, mem_sphere_zero_iff_norm.mpr (by
    have hsq : ‖signedPerm σ ε u.1‖ ^ 2 = ‖u.1‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, inner_signedPerm]
    rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]
    exact mem_sphere_zero_iff_norm.mp u.2)⟩
/-- Coordinate evaluation of `signedPermSphere`. -/
theorem signedPermSphere_apply (σ : Equiv.Perm (Fin 8)) (ε : Fin 8 → Bool)
    (u : UnitSphere 7) (i : Fin 8) :
    (signedPermSphere σ ε u).1 i = (if ε i then (-1 : ℝ) else 1) * u.1 (σ i) := by rfl
/-- Even-sign signed permutations preserve $\overline{\omega}_{240}$. -/
theorem signedPermSphere_mem_e8Set {σ : Equiv.Perm (Fin 8)} {ε : Fin 8 → Bool}
    (hε : Even (univ.filter fun i ↦ ε i = true).card) {u : UnitSphere 7} (hu : u ∈ e8Set) :
    signedPermSphere σ ε u ∈ e8Set := by
  rw [mem_e8Set_iff] at hu ⊢; rcases hu with ⟨i, j, hij, hi, hj, hz⟩ | ⟨habs, hev⟩
  · refine Or.inl ⟨σ⁻¹ i, σ⁻¹ j, σ⁻¹.injective.ne hij, ?_, ?_, fun k h1 h2 ↦ ?_⟩ <;>
      simp only [signedPermSphere_apply, show (σ⁻¹ : Equiv.Perm (Fin 8)) = σ.symm from rfl,
        Equiv.apply_symm_apply]
    · rwa [abs_sgn_mul_r]
    · rwa [abs_sgn_mul_r]
    · rw [hz (σ k) (fun h ↦ h1 (σ.injective (by simpa using h)))
        (fun h ↦ h2 (σ.injective (by simpa using h))), mul_zero]
  · refine Or.inr ⟨fun i ↦ by rw [signedPermSphere_apply, abs_sgn_mul_r]; exact habs (σ i), ?_⟩
    have hB : Even (univ.filter fun i : Fin 8 ↦ u.1 (σ i) < 0).card := by
      rwa [card_filter_perm σ fun j ↦ u.1 j < 0]
    have hsymm : (univ.filter fun i : Fin 8 ↦ (signedPermSphere σ ε u).1 i < 0) =
        symmDiff (univ.filter fun i ↦ ε i = true) (univ.filter fun i ↦ u.1 (σ i) < 0) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_symmDiff, signedPermSphere_apply]
      have hne : u.1 (σ i) ≠ 0 := fun h ↦ by
        have := habs (σ i); rw [h, abs_zero] at this; norm_num at this
      by_cases hlt : u.1 (σ i) < 0
      · cases hεi : ε i <;> simp [hlt, not_lt.mpr hlt.le]
      · have hgt : 0 < u.1 (σ i) := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        cases hεi : ε i <;> simp [hlt, hgt]
    rw [hsymm]; exact parity_symmDiff (Or.inl ⟨hε, hB⟩)
private lemma even_perm_comp {σ : Equiv.Perm (Fin 8)} {ε : Fin 8 → Bool}
    (hε : Even (univ.filter fun i ↦ ε i = true).card) :
    Even (univ.filter fun j : Fin 8 ↦ ε (σ⁻¹ j) = true).card := by
  rwa [card_filter_perm σ⁻¹ fun i ↦ ε i = true]
private lemma signedPermSphere_left_inv (σ : Equiv.Perm (Fin 8)) (ε : Fin 8 → Bool)
    (y : UnitSphere 7) :
    signedPermSphere σ⁻¹ (fun j ↦ ε (σ⁻¹ j)) (signedPermSphere σ ε y) = y := by
  ext i; simp only [signedPermSphere_apply, show (σ⁻¹ : Equiv.Perm (Fin 8)) = σ.symm from rfl,
    Equiv.apply_symm_apply]; cases ε (σ.symm i) <;> simp
private lemma signedPermSphere_right_inv (σ : Equiv.Perm (Fin 8)) (ε : Fin 8 → Bool)
    (y : UnitSphere 7) :
    signedPermSphere σ ε (signedPermSphere σ⁻¹ (fun j ↦ ε (σ⁻¹ j)) y) = y := by
  ext i; simp only [signedPermSphere_apply, show (σ⁻¹ : Equiv.Perm (Fin 8)) = σ.symm from rfl,
    Equiv.symm_apply_apply]; cases ε i <;> simp
private lemma sum_e8Set_signedPerm {σ : Equiv.Perm (Fin 8)} {ε : Fin 8 → Bool}
    (hε : Even (univ.filter fun i ↦ ε i = true).card) (u : UnitSphere 7) (g : ℝ → ℝ) :
    ∑ y ∈ e8Set, g ⟪u.1, y.1⟫ = ∑ z ∈ e8Set, g ⟪(signedPermSphere σ ε u).1, z.1⟫ :=
  sum_bij (fun y _ ↦ signedPermSphere σ ε y) (fun _ hy ↦ signedPermSphere_mem_e8Set hε hy)
    (fun y₁ _ y₂ _ h ↦ by
      have h' := congrArg (signedPermSphere σ⁻¹ (fun j ↦ ε (σ⁻¹ j))) h
      rwa [signedPermSphere_left_inv, signedPermSphere_left_inv] at h')
    (fun z hz ↦ ⟨signedPermSphere σ⁻¹ (fun j ↦ ε (σ⁻¹ j)) z,
      signedPermSphere_mem_e8Set (even_perm_comp hε) hz, signedPermSphere_right_inv σ ε z⟩)
    (fun y _ ↦ by
      change g ⟪u.1, y.1⟫ = g ⟪signedPerm σ ε u.1, signedPerm σ ε y.1⟫; rw [inner_signedPerm])
/-- Even-sign signed permutations preserve the dot-product set $D(u, \overline{\omega}_{240})$. -/
theorem dotProductSetFinset_signedPerm {σ : Equiv.Perm (Fin 8)} {ε : Fin 8 → Bool}
    (hε : Even (univ.filter fun i ↦ ε i = true).card) (u : UnitSphere 7) :
    dotProductSetFinset (signedPermSphere σ ε u) e8Set = dotProductSetFinset u e8Set := by
  ext t; simp only [mem_dotProductSetFinset_iff]; constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨signedPermSphere σ⁻¹ (fun j ↦ ε (σ⁻¹ j)) z,
      signedPermSphere_mem_e8Set (even_perm_comp hε) hz, ?_⟩
    conv_rhs => rw [← signedPermSphere_right_inv σ ε z]
    exact (inner_signedPerm σ ε u.1 _).symm
  · rintro ⟨y, hy, rfl⟩
    exact ⟨signedPermSphere σ ε y, signedPermSphere_mem_e8Set hε hy,
      inner_signedPerm σ ε u.1 y.1⟩
/-- Antipodality of $\overline{\omega}_{240}$: if $u \in \overline{\omega}_{240}$, then
$-u \in \overline{\omega}_{240}$. -/
theorem e8Set_isAntipodal (u : UnitSphere 7) (hu : u ∈ e8Set) :
    (⟨-(u : EuclideanSpace ℝ (Fin 8)), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp u.2)⟩ : UnitSphere 7) ∈ e8Set := by
  have heq : (⟨-u.1, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp u.2)⟩ : UnitSphere 7) =
      signedPermSphere (Equiv.refl _) (fun _ ↦ true) u := by
    ext i; simp [signedPermSphere_apply]
  rw [heq]; exact signedPermSphere_mem_e8Set (by decide) hu
/-- Additive splitting of coordinates of `e8Type1Point`. -/
theorem e8Type1Point_split {i j : Fin 8} (hij : i < j) (a b : Bool) (k : Fin 8) :
    (e8Type1Point (⟨(i, j), hij⟩, a, b)).1 k =
      (if k = i then (if a then (-1 : ℝ) else 1) / Real.sqrt 2 else 0) +
      (if k = j then (if b then (-1 : ℝ) else 1) / Real.sqrt 2 else 0) := by
  rw [e8Type1Point_apply]; by_cases h1 : k = i
  · subst h1; simp only [↓reduceIte, hij.ne, add_zero]; ring
  · by_cases h2 : k = j
    · subst h2; simp only [h1, ↓reduceIte, zero_add]; ring
    · simp only [h1, h2, ↓reduceIte, add_zero]
/-- Coordinate sum of `e8Type1Point`. -/
theorem e8Type1Point_sum {i j : Fin 8} (hij : i < j) (a b : Bool) :
    ∑ r : Fin 8, (e8Type1Point (⟨(i, j), hij⟩, a, b)).1 r =
      ((if a then (-1 : ℝ) else 1) + (if b then (-1 : ℝ) else 1)) / Real.sqrt 2 := by
  simp_rw [e8Type1Point_split hij, sum_add_distrib, sum_ite_eq']
  simp only [mem_univ, ↓reduceIte]; ring
/-- Coordinate sum of `e8Type2Point`. -/
theorem e8Type2Point_sum (f : EvenBoolVec8) :
    ∑ i : Fin 8, (e8Type2Point f).1 i =
      (4 - ((univ.filter fun i : Fin 8 ↦ f.1 i = true).card : ℝ)) / Real.sqrt 2 := by
  simp_rw [e8Type2Point_apply, ← sum_mul,
    fun i : Fin 8 ↦ show (if f.1 i then (-1 : ℝ) else 1) =
      2 * (if f.1 i = true then (-1 / 2 : ℝ) else 1 / 2) by cases f.1 i <;> norm_num,
    ← mul_sum, sum_ite_half_fin8]; ring
private def e8U1 : UnitSphere 7 := e8Type1Point (⟨(0, 1), by decide⟩, false, false)
private def e8U2 : UnitSphere 7 := e8Type2Point ⟨fun _ ↦ false, by decide⟩
/-- The configuration $\overline{\omega}_{240}$ is non-empty. -/
theorem e8Set_nonempty : e8Set.Nonempty :=
  ⟨e8U1, e8Set_def ▸ mem_union_left _ (e8Type1Set_def ▸ mem_image_of_mem _ (mem_univ _))⟩
private lemma inner_e8U1 (v : EuclideanSpace ℝ (Fin 8)) :
    ⟪e8U1.1, v⟫ = (v 0 + v 1) / Real.sqrt 2 := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, e8U1, e8Type1Point_apply]
  rw [Fin.sum_univ_eight]; norm_num; ring
private lemma inner_e8U2 (v : EuclideanSpace ℝ (Fin 8)) :
    ⟪e8U2.1, v⟫ = (∑ i : Fin 8, v i) / (2 * Real.sqrt 2) := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, e8U2, e8Type2Point_apply]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, ← sum_mul]; ring
private lemma sum_e8Set_split (u : UnitSphere 7) (g : ℝ → ℝ) :
    ∑ y ∈ e8Set, g ⟪u.1, y.1⟫ =
      (∑ p : {q : Fin 8 × Fin 8 // q.1 < q.2} × Bool × Bool, g ⟪u.1, (e8Type1Point p).1⟫) +
      ∑ f : EvenBoolVec8, g ⟪u.1, (e8Type2Point f).1⟫ := by
  rw [e8Set_def, sum_union disjoint_e8Type1Set_e8Type2Set, e8Type1Set_def,
    sum_image (fun _ _ _ _ h ↦ e8Type1Point_injective h), e8Type2Set_def,
    sum_image (fun _ _ _ _ h ↦ e8Type2Point_injective h)]
private lemma inner_e8U1_type1 {i j : Fin 8} (hij : i < j) (a b : Bool) :
    ⟪e8U1.1, (e8Type1Point (⟨(i, j), hij⟩, a, b)).1⟫ =
      ((if i = 0 then (if a then (-1 : ℝ) else 1) else 0) +
       (if i = 1 then (if a then (-1 : ℝ) else 1)
        else if j = 1 then (if b then (-1 : ℝ) else 1) else 0)) / 2 := by
  have hd (x : ℝ) : x * (1 / Real.sqrt 2) / Real.sqrt 2 = x / 2 := by
    rw [mul_div_assoc, div_div, Real.mul_self_sqrt (by norm_num)]; ring
  rw [inner_e8U1, e8Type1Point_apply, e8Type1Point_apply]
  by_cases hi0 : i = 0
  · subst hi0; have h01 : (0 : Fin 8) ≠ 1 := by decide
    by_cases hj1 : j = 1
    · subst hj1; simp only [↓reduceIte, h01, h01.symm, add_div, hd]
    · simp only [↓reduceIte, h01, h01.symm, Ne.symm hj1, add_zero, hj1, hd]
  · have hj1 : j ≠ 1 := fun h ↦ hi0 (Fin.ext (by
      have : i.1 < j.1 := hij; have : j.1 = 1 := congrArg Fin.val h; omega))
    have h0j : (0 : Fin 8) ≠ j := (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)).symm
    by_cases hi1 : i = 1
    · subst hi1; simp only [hi0, Ne.symm hi0, ↓reduceIte, h0j, zero_add, hd]
    · simp only [Ne.symm hi0, Ne.symm hi1, Ne.symm hj1, h0j, hi0, hi1, hj1, ↓reduceIte,
        zero_add, zero_div]
private lemma sum_e8Set_e8U1 (g : ℝ → ℝ) :
    ∑ y ∈ e8Set, g ⟪e8U1.1, y.1⟫ =
      g 1 + g (-1) + 56 * g (1 / 2) + 56 * g (-1 / 2) + 126 * g 0 := by
  rw [sum_e8Set_split]; have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : (∑ p : {q : Fin 8 × Fin 8 // q.1 < q.2} × Bool × Bool,
      g ⟪e8U1.1, (e8Type1Point p).1⟫) =
      g 1 + g (-1) + 24 * g (1 / 2) + 24 * g (-1 / 2) + 62 * g 0 := by
    rw [Fintype.sum_prod_type]
    have hq (q : {q : Fin 8 × Fin 8 // q.1 < q.2}) :
        (∑ x : Bool × Bool, g ⟪e8U1.1, (e8Type1Point (q, x)).1⟫) =
          if q.1 = (0, 1) then g 1 + g (-1) + 2 * g 0
          else if q.1.1 = 0 ∨ q.1.1 = 1 then 2 * g (1 / 2) + 2 * g (-1 / 2) else 4 * g 0 := by
      rcases q with ⟨⟨i, j⟩, hij⟩
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
      simp_rw [inner_e8U1_type1 hij]
      by_cases hi0 : i = 0
      · subst hi0; by_cases hj1 : j = 1
        · subst hj1; simp; ring
        · simp [hj1, Prod.ext_iff]; ring
      · have hj1 : j ≠ 1 := fun h ↦ hi0 (Fin.ext (by
          have : i.1 < j.1 := hij; have : j.1 = 1 := congrArg Fin.val h; omega))
        by_cases hi1 : i = 1 <;> simp [hi0, hi1, hj1, Prod.ext_iff] <;> ring
    simp_rw [hq]
    have hc1 : (univ.filter fun q : {q : Fin 8 × Fin 8 // q.1 < q.2} ↦
        q.1 = (0, 1)).card = 1 := by decide
    have hc2 : (univ.filter fun q : {q : Fin 8 × Fin 8 // q.1 < q.2} ↦
        ¬ q.1 = (0, 1) ∧ (q.1.1 = 0 ∨ q.1.1 = 1)).card = 12 := by decide
    have hc3 : (univ.filter fun q : {q : Fin 8 × Fin 8 // q.1 < q.2} ↦
        ¬ q.1 = (0, 1) ∧ ¬ (q.1.1 = 0 ∨ q.1.1 = 1)).card = 15 := by decide
    rw [sum_ite, sum_const, hc1, nsmul_eq_mul, Nat.cast_one, one_mul, sum_ite, sum_const,
      sum_const, filter_filter, filter_filter, hc2, hc3, nsmul_eq_mul, nsmul_eq_mul]
    push_cast; ring
  have h2 : (∑ f : EvenBoolVec8, g ⟪e8U1.1, (e8Type2Point f).1⟫) =
      32 * g (1 / 2) + 32 * g (-1 / 2) + 64 * g 0 := by
    let e7 : (Fin 7 → Bool) ≃ Bool × Bool × (Fin 5 → Bool) :=
      { toFun := fun h ↦ (h 0, h 1, fun i ↦ h i.succ.succ)
        invFun := fun ⟨a, b, r⟩ ↦ Fin.cons a (Fin.cons b r)
        left_inv := fun h ↦ by
          ext j; exact Fin.cases rfl (fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k) j
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    have hs1 := Equiv.sum_comp evenBoolVec8Equiv.symm
      (fun f : EvenBoolVec8 ↦ g ⟪e8U1.1, (e8Type2Point f).1⟫)
    have hs3 :
        (∑ h : Fin 7 → Bool, g ⟪e8U1.1, (e8Type2Point (evenBoolVec8Equiv.symm h)).1⟫) =
        ∑ p : Bool × Bool × (Fin 5 → Bool),
          g (((if p.1 then (-1 : ℝ) else 1) + (if p.2.1 then (-1 : ℝ) else 1)) / 4) := by
      refine (Equiv.sum_comp e7.symm _).symm.trans (sum_congr rfl fun ⟨a, b, r⟩ _ ↦ ?_)
      have h0 : (evenBoolVec8Equiv.symm (e7.symm (a, b, r))).1 0 = a := by
        dsimp [evenBoolVec8Equiv, fin8ParityEquiv, e7]
        rw [show (0 : Fin 8) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]; rfl
      have h1' : (evenBoolVec8Equiv.symm (e7.symm (a, b, r))).1 1 = b := by
        dsimp [evenBoolVec8Equiv, fin8ParityEquiv, e7]
        rw [show (1 : Fin 8) = Fin.castSucc 1 from rfl, Fin.snoc_castSucc]; rfl
      rw [inner_e8U1, e8Type2Point_apply, e8Type2Point_apply, h0, h1']
      congr 1; cases a <;> cases b <;> field_simp <;> rw [hs2sq] <;> ring
    rw [← hs1, hs3, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    norm_num; ring
  rw [h1, h2]; ring
private lemma sum_e8Set_e8U2 (g : ℝ → ℝ) :
    ∑ y ∈ e8Set, g ⟪e8U2.1, y.1⟫ =
      g 1 + g (-1) + 56 * g (1 / 2) + 56 * g (-1 / 2) + 126 * g 0 := by
  rw [sum_e8Set_split]; have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : (∑ p : {q : Fin 8 × Fin 8 // q.1 < q.2} × Bool × Bool,
      g ⟪e8U2.1, (e8Type1Point p).1⟫) =
      28 * g (1 / 2) + 28 * g (-1 / 2) + 56 * g 0 := by
    rw [Fintype.sum_prod_type]
    have hq (q : {q : Fin 8 × Fin 8 // q.1 < q.2}) :
        (∑ x : Bool × Bool, g ⟪e8U2.1, (e8Type1Point (q, x)).1⟫) =
          g (1 / 2) + g (-1 / 2) + 2 * g 0 := by
      rcases q with ⟨⟨i, j⟩, hij⟩; rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hs (a b : Bool) : ⟪e8U2.1, (e8Type1Point (⟨(i, j), hij⟩, a, b)).1⟫ =
          ((if a then (-1 : ℝ) else 1) + (if b then (-1 : ℝ) else 1)) / 4 := by
        rw [inner_e8U2, e8Type1Point_sum hij]
        cases a <;> cases b <;> field_simp <;> rw [hs2sq] <;> ring
      simp_rw [hs, Fintype.sum_bool]; simp; norm_num; ring
    simp_rw [hq, sum_const, card_univ, card_ordered_pairs_fin8, nsmul_eq_mul]; push_cast; ring
  have h2 : (∑ f : EvenBoolVec8, g ⟪e8U2.1, (e8Type2Point f).1⟫) =
      g 1 + g (-1) + 28 * g (1 / 2) + 28 * g (-1 / 2) + 70 * g 0 := by
    have hdot (f : EvenBoolVec8) : ⟪e8U2.1, (e8Type2Point f).1⟫ =
        1 - ((univ.filter fun i : Fin 8 ↦ f.1 i = true).card : ℝ) / 4 := by
      rw [inner_e8U2, e8Type2Point_sum]; field_simp; rw [hs2sq]; ring
    simp_rw [hdot]
    let cnt : EvenBoolVec8 → ℕ := fun f ↦ (univ.filter fun i : Fin 8 ↦ f.1 i = true).card
    have hmap : ∀ f ∈ (univ : Finset EvenBoolVec8),
        cnt f ∈ ({0, 2, 4, 6, 8} : Finset ℕ) := fun f _ ↦ by
      rcases f.2 with ⟨t, ht⟩; have ht' : cnt f = t + t := ht
      have hle : cnt f ≤ 8 := (card_filter_le _ _).trans (by simp)
      rcases (by omega : cnt f = 0 ∨ cnt f = 2 ∨ cnt f = 4 ∨ cnt f = 6 ∨ cnt f = 8) with
        h | h | h | h | h <;> simp [h]
    rw [← sum_fiberwise_of_maps_to hmap]
    have hfib (k : ℕ) (hk : k ∈ ({0, 2, 4, 6, 8} : Finset ℕ)) :
        (∑ f ∈ univ.filter (fun f : EvenBoolVec8 ↦ cnt f = k), g (1 - (cnt f : ℝ) / 4)) =
          (Nat.choose 8 k : ℝ) * g (1 - (k : ℝ) / 4) := by
      rw [sum_congr rfl (fun f hf ↦ by rw [(mem_filter.mp hf).2]), sum_const, nsmul_eq_mul]
      congr 1; norm_cast
      have hevk : Even k := by
        simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide
      rw [show Nat.choose 8 k = (powersetCard k (univ : Finset (Fin 8))).card by
        rw [card_powersetCard, card_univ, Fintype.card_fin]]
      exact card_bij (fun f _ ↦ univ.filter fun i ↦ f.1 i = true)
        (fun f hf ↦ mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hf).2⟩)
        (fun f₁ _ f₂ _ h ↦ by
          ext i; have hi := Finset.ext_iff.mp h i; simp only [mem_filter, mem_univ] at hi
          cases h1 : f₁.1 i <;> cases h2 : f₂.1 i <;> simp_all)
        (fun S hS ↦ by
          have hSk := (mem_powersetCard.mp hS).2
          have hflt : (univ.filter fun i : Fin 8 ↦ decide (i ∈ S) = true) = S := by ext i; simp
          exact ⟨⟨fun i ↦ decide (i ∈ S), by simpa [hflt, hSk] using hevk⟩,
            mem_filter.mpr ⟨mem_univ _, by simpa [cnt, hflt] using hSk⟩, hflt⟩)
    rw [sum_congr rfl hfib]; simp only [sum_insert, mem_insert, mem_singleton,
      OfNat.zero_ne_ofNat, or_self, not_false_eq_true]; norm_num [Nat.choose]; ring
  rw [h1, h2]; ring
private lemma perm_zero_one {i j : Fin 8} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 8), σ 0 = i ∧ σ 1 = j := by
  let σ₁ := Equiv.swap (0 : Fin 8) i
  have hne : σ₁.symm j ≠ 0 := fun h ↦ hij (by simpa [σ₁] using congrArg σ₁ h.symm)
  exact ⟨(Equiv.swap (1 : Fin 8) (σ₁.symm j)).trans σ₁, by
    simp only [Equiv.trans_apply]; rw [Equiv.swap_apply_of_ne_of_ne (by decide) hne.symm]
    simp [σ₁], by simp [σ₁]⟩
private lemma exists_signedPerm_e8Type1 {u : UnitSphere 7} (hu : u ∈ e8Type1Set) :
    ∃ σ ε, Even (univ.filter fun i ↦ ε i = true).card ∧ signedPermSphere σ ε u = e8U1 := by
  rcases (mem_e8Type1Set_iff u).mp hu with ⟨i, j, hij, hi, hj, hzero⟩
  rcases perm_zero_one hij with ⟨σ, hσ0, hσ1⟩
  let a := decide (u.1 i < 0); let b := decide (u.1 j < 0)
  let ε : Fin 8 → Bool :=
    fun k ↦ if k = 0 then a else if k = 1 then b else if k = 2 then xor a b else false
  have hε : Even (univ.filter fun k ↦ ε k = true).card := by
    cases ha : a <;> cases hb : b <;> simp only [ε, ha, hb] <;> decide
  refine ⟨σ, ε, hε, ?_⟩; ext k; simp only [signedPermSphere_apply, e8U1, e8Type1Point_apply]
  by_cases hk0 : k = 0
  · subst hk0; simp only [hσ0, ε, ↓reduceIte, Bool.false_eq_true, one_mul, a]
    rw [abs_eq_sgn_mul, hi]
  · by_cases hk1 : k = 1
    · subst hk1; simp only [hσ1, ε, hk0, ↓reduceIte, Bool.false_eq_true, one_mul, b]
      rw [abs_eq_sgn_mul, hj]
    · have hσki : σ k ≠ i := fun h ↦ hk0 (σ.injective (h.trans hσ0.symm))
      have hσkj : σ k ≠ j := fun h ↦ hk1 (σ.injective (h.trans hσ1.symm))
      simp only [hk0, hk1, ↓reduceIte, hzero (σ k) hσki hσkj, mul_zero]
private lemma exists_signedPerm_e8Type2 {u : UnitSphere 7} (hu : u ∈ e8Type2Set) :
    ∃ σ ε, Even (univ.filter fun i ↦ ε i = true).card ∧ signedPermSphere σ ε u = e8U2 := by
  rw [e8Type2Set_def, mem_image] at hu; rcases hu with ⟨f, -, rfl⟩
  refine ⟨Equiv.refl _, f.1, f.2, ?_⟩
  ext i; simp only [signedPermSphere_apply, Equiv.refl_apply, e8U2, e8Type2Point_apply]
  cases f.1 i <;> simp
/-- Universal dot-product summation identity on $\overline{\omega}_{240}$. -/
theorem sum_e8Set_dotProduct {u : UnitSphere 7} (hu : u ∈ e8Set) (g : ℝ → ℝ) :
    ∑ y ∈ e8Set, g ⟪(u : EuclideanSpace ℝ (Fin 8)), (y : EuclideanSpace ℝ (Fin 8))⟫ =
      g 1 + g (-1) + 56 * g (1 / 2) + 56 * g (-1 / 2) + 126 * g 0 := by
  rw [e8Set_def, mem_union] at hu; rcases hu with hu1 | hu2
  · rcases exists_signedPerm_e8Type1 hu1 with ⟨σ, ε, hε, heq⟩
    rw [sum_e8Set_signedPerm hε u g, heq, sum_e8Set_e8U1]
  · rcases exists_signedPerm_e8Type2 hu2 with ⟨σ, ε, hε, heq⟩
    rw [sum_e8Set_signedPerm hε u g, heq, sum_e8Set_e8U2]
/-- Dot-product spectrum $D(u, \overline{\omega}_{240}) = \{-1, -1/2, 0, 1/2, 1\}$ for every
$u \in \overline{\omega}_{240}$. -/
theorem dotProductSetFinset_e8Set_of_mem_e8Set {u : UnitSphere 7} (hu : u ∈ e8Set) :
    dotProductSetFinset u e8Set = {-1, -1 / 2, 0, 1 / 2, 1} := by
  ext t; rw [mem_dotProductSetFinset_iff]
  have hsum := sum_e8Set_dotProduct hu (fun s ↦ if s = t then (1 : ℝ) else 0)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨y, hy, rfl⟩; by_contra hnot; push Not at hnot
    rcases hnot with ⟨h1, h2, h3, h4, h5⟩
    have hle : (1 : ℝ) ≤ ∑ z ∈ e8Set, if ⟪u.1, z.1⟫ = ⟪u.1, y.1⟫ then (1 : ℝ) else 0 := by
      simpa only [↓reduceIte] using single_le_sum (f := fun z ↦ if ⟪u.1, z.1⟫ = ⟪u.1, y.1⟫
        then (1 : ℝ) else 0) (fun z _ ↦ by split_ifs <;> norm_num) hy
    have h0 : ∑ z ∈ e8Set, (if ⟪u.1, z.1⟫ = ⟪u.1, y.1⟫ then (1 : ℝ) else 0) = 0 := by
      rw [hsum]; simp only [h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, ↓reduceIte]; norm_num
    linarith
  · intro ht
    have hpos : 0 < ∑ y ∈ e8Set, if ⟪u.1, y.1⟫ = t then (1 : ℝ) else 0 := by
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> (rw [hsum]; norm_num)
    by_contra! hall
    linarith [sum_eq_zero (s := e8Set) (f := fun y ↦ if ⟪u.1, y.1⟫ = t then (1 : ℝ) else 0)
      fun y hy ↦ by simp [hall y hy]]

end Papers.arxiv_2210_04295
