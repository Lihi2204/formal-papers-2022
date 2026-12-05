module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kentaro Mikami, Tadayoshi Mizutani, Hajime
   Sato, "Application of superalgebra homology groups to distinguish Engel-like structures",
   arXiv:2212.14495, https://arxiv.org/abs/2212.14495. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14495.ExteriorOps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tangent Lie Superalgebra `⊕_{ℓ=1}^4 Λ^ℓ g` and Table 1 Chain-Space Dimensions

This module constructs the tangent `ℤ`-graded Lie superalgebra `tangentSuper c hc` on
`⊕_{ℓ=1}^4 Λ^ℓ g` (`engel-like-w3.tex`, Section 2) equipped with the Schouten–Nijenhuis
bracket and degree `ℓ - 1 ∈ {0, 1, 2, 3}`. It proves functoriality (`tangentSuperEquiv`,
`tangentSuper_kerDim_eq`, `tangentSuper_betti_eq`) under `Lie4` isomorphisms, a reusable
word-counting recursion `countPairs` for `SuperWord` bases (`card_superWord_eq_countPairs`,
`spaceDim_eq_countPairs`), and the universal Table 1 chain-space dimensions
(`tangentSuper_spaceDim_wt0`, `tangentSuper_spaceDim_wt1`, `tangentSuper_spaceDim_wt2`).
All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_14495

section TangentSuperalgebra

/-! ### Bitmask and Pure-Grade Exterior Helpers -/

private lemma extInteriorSign_singleton (p q : Fin 4) :
    extInteriorSign p (extSingleton q) = if p = q then 1 else 0 := by decide +revert
private lemma extInteriorRem_singleton (p : Fin 4) :
    extInteriorRem p (extSingleton p) = 0 := by decide +revert
private lemma extCard_singleton (p : Fin 4) : extCard (extSingleton p) = 1 := by decide +revert
private lemma extCard_interiorRem_of_ne_zero (p : Fin 4) (I : Fin 16)
    (h : extInteriorSign p I ≠ 0) : extCard (extInteriorRem p I) + 1 = extCard I := by
  revert p I h; decide
private lemma extCard_pos_of_succ (i : Fin 15) : 1 ≤ extCard i.succ := by revert i; decide
private lemma extCard_eq_one_exists (I : Fin 16) (h : extCard I = 1) :
    ∃ p : Fin 4, I = extSingleton p := by revert I h; decide
private lemma extCard_split_succ (I : Fin 16) (h : 2 ≤ extCard I) :
    ∃ p : Fin 4, extCard (extInteriorRem p I) + 1 = extCard I ∧
      extWedgeUnion (extSingleton p) (extInteriorRem p I) = I ∧
      extWedgeSign (extSingleton p) (extInteriorRem p I) *
        extWedgeSign (extSingleton p) (extInteriorRem p I) = 1 := by revert I h; decide
private lemma superSign_coe_nat (a b : ℕ) : superSign (a : ℤ) (b : ℤ) = (-1 : ℤ) ^ (a * b) := by
  have h0 : ∀ n : ℕ, superSign (0 : ℤ) (n : ℤ) = 1 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.cast_succ, superSign_add_right, ih, show superSign 0 1 = 1 from rfl, one_mul]
  have h1 : ∀ n : ℕ, superSign (1 : ℤ) (n : ℤ) = (-1 : ℤ) ^ n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.cast_succ, superSign_add_right, ih, show superSign 1 1 = -1 from rfl, pow_succ]
  induction a with
  | zero => simpa using h0 b
  | succ a ih => rw [Nat.cast_succ, superSign_add_left, ih, h1, ← pow_add, Nat.succ_mul]
private lemma neg_one_pow_add_two_mul (a b : ℕ) : (-1 : ℤ) ^ (a + 2 * b) = (-1 : ℤ) ^ a := by
  rw [pow_add, pow_mul]; norm_num

variable {K : Type*} [CommRing K]

private lemma fin16_eq_sum_single (a : Fin 16 → K) : a = ∑ I : Fin 16, a I • Pi.single I 1 := by
  ext L; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
private lemma fin16_eq_sum_succ {x : Fin 16 → K} (hx : x 0 = 0) :
    x = ∑ a : Fin 15, x a.succ • Pi.single a.succ 1 := by
  conv_lhs => rw [fin16_eq_sum_single x, Fin.sum_univ_succ, hx, zero_smul, zero_add]
private lemma single_grade {I L : Fin 16} (h : (Pi.single I (1 : K) : Fin 16 → K) L ≠ 0) :
    extCard L = extCard I := by
  rw [Pi.single_apply] at h; split_ifs at h with hEq; exacts [congrArg extCard hEq, (h rfl).elim]
private lemma extVec_neg (v : Fin 4 → K) : extVec (-v) = -extVec v := by
  simpa using extVec_smul (-1 : K) v
private lemma extVec_grade (v : Fin 4 → K) {L : Fin 16} (h : extVec v L ≠ 0) : extCard L = 1 := by
  by_contra hne; apply h; rw [extVec_def, Finset.sum_apply]
  refine Finset.sum_eq_zero fun p _ ↦ ?_; rw [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with hp; exacts [(hne (hp ▸ extCard_singleton p)).elim, by simp]
private lemma pure_bilinear_eq {M : Type*} [AddCommMonoid M] [Module K M]
    (f g : (Fin 16 → K) →ₗ[K] (Fin 16 → K) →ₗ[K] M) {k₁ k₂ : ℕ} {a b : Fin 16 → K}
    (ha : ∀ I, a I ≠ 0 → extCard I = k₁) (hb : ∀ J, b J ≠ 0 → extCard J = k₂)
    (h : ∀ I J : Fin 16, extCard I = k₁ → extCard J = k₂ →
      f (Pi.single I 1) (Pi.single J 1) = g (Pi.single I 1) (Pi.single J 1)) : f a b = g a b := by
  rw [fin16_eq_sum_single a]; simp only [map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun I _ ↦ ?_; by_cases haI : a I = 0; · simp [haI]
  rw [fin16_eq_sum_single b]; simp only [map_sum, map_smul]
  refine congrArg (a I • ·) (Finset.sum_congr rfl fun J _ ↦ ?_)
  by_cases hbJ : b J = 0; · simp [hbJ]
  rw [h I J (ha I haI) (hb J hbJ)]
private lemma extMul_comm_pure {k₁ k₂ : ℕ} {a b : Fin 16 → K}
    (ha : ∀ I, a I ≠ 0 → extCard I = k₁) (hb : ∀ J, b J ≠ 0 → extCard J = k₂) :
    extMul b a = ((-1 : ℤ) ^ (k₁ * k₂)) • extMul a b := by
  rw [← Int.cast_smul_eq_zsmul K]
  exact pure_bilinear_eq extMul.flip (((((-1 : ℤ) ^ (k₁ * k₂)) : ℤ) : K) • extMul) ha hb
    fun I J hI hJ ↦ by simp only [LinearMap.flip_apply, LinearMap.smul_apply,
      extMul_single_comm I J, hI, hJ, Int.cast_smul_eq_zsmul K]
private lemma split_single_of_two_le {I : Fin 16} (h : 2 ≤ extCard I) : ∃ p : Fin 4, ∃ s : ℤ,
    extCard (extInteriorRem p I) + 1 = extCard I ∧ (Pi.single I (1 : K) : Fin 16 → K) =
      (s : K) • extMul (Pi.single (extSingleton p) 1) (Pi.single (extInteriorRem p I) 1) := by
  rcases extCard_split_succ I h with ⟨p, hcard, hunion, hsq⟩
  refine ⟨p, extWedgeSign (extSingleton p) (extInteriorRem p I), hcard, ?_⟩
  rw [extMul_single, hunion, smul_smul, ← Int.cast_mul, hsq, Int.cast_one, one_smul]

/-! ### Schouten–Nijenhuis Bracket and `tangentSuper` -/

/-- Primary weight `(extCard i.succ : ℤ) - 1 ∈ {0, 1, 2, 3}` on nonzero bitmasks `i : Fin 15`. -/
@[expose] def tangentSuperDeg (i : Fin 15) : ℤ := (extCard i.succ : ℤ) - 1
lemma tangentSuperDeg_def (i : Fin 15) : tangentSuperDeg i = (extCard i.succ : ℤ) - 1 := rfl

/-- Schouten–Nijenhuis bracket on basis multivectors `e_I, e_J` (`I, J : Fin 16`). -/
def schoutenBasis (c : StructConst4 K) (I J : Fin 16) : Fin 16 → K :=
  ∑ p : Fin 4, ∑ q : Fin 4, ((extInteriorSign p I * extInteriorSign q J : ℤ) : K) •
    extMul (extVec (c.basisBracket p q))
      (extMul (Pi.single (extInteriorRem p I) 1) (Pi.single (extInteriorRem q J) 1))
lemma schoutenBasis_def (c : StructConst4 K) (I J : Fin 16) : schoutenBasis c I J =
    ∑ p : Fin 4, ∑ q : Fin 4, ((extInteriorSign p I * extInteriorSign q J : ℤ) : K) •
      extMul (extVec (c.basisBracket p q))
        (extMul (Pi.single (extInteriorRem p I) 1) (Pi.single (extInteriorRem q J) 1)) := by
  unfold schoutenBasis; rfl

/-- `K`-bilinear Schouten–Nijenhuis bracket on `Λ•(K⁴)` (`Fin 16 → K`). -/
def schouten (c : StructConst4 K) : (Fin 16 → K) →ₗ[K] (Fin 16 → K) →ₗ[K] (Fin 16 → K) :=
  LinearMap.mk₂ K (fun a b ↦ ∑ p : Fin 4, ∑ q : Fin 4, extMul (extVec (c.basisBracket p q))
      (extMul (extInterior (stdVec p) a) (extInterior (stdVec q) b)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, Finset.smul_sum])
    (fun _ _ _ ↦ by simp only [map_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [map_smul, Finset.smul_sum])
lemma schouten_apply (c : StructConst4 K) (a b : Fin 16 → K) : schouten c a b =
    ∑ p : Fin 4, ∑ q : Fin 4, extMul (extVec (c.basisBracket p q))
      (extMul (extInterior (stdVec p) a) (extInterior (stdVec q) b)) := by unfold schouten; rfl

@[simp] theorem schouten_single (c : StructConst4 K) (I J : Fin 16) :
    schouten c (Pi.single I 1) (Pi.single J 1) = schoutenBasis c I J := by
  rw [schouten_apply, schoutenBasis_def]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [extInterior_stdVec_single, map_smul, LinearMap.smul_apply, smul_smul, ← Int.cast_mul,
    mul_comm (extInteriorSign q J)]
@[simp] theorem schouten_extOne_left (c : StructConst4 K) (b : Fin 16 → K) :
    schouten c extOne b = 0 := by
  rw [schouten_apply]; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp
@[simp] theorem schouten_extOne_right (c : StructConst4 K) (a : Fin 16 → K) :
    schouten c a extOne = 0 := by
  rw [schouten_apply]; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp
@[simp] theorem schoutenBasis_singleton (c : StructConst4 K) (p q : Fin 4) :
    schoutenBasis c (extSingleton p) (extSingleton q) = extVec (c.basisBracket p q) := by
  rw [schoutenBasis_def, Finset.sum_eq_single_of_mem p (Finset.mem_univ p)
      fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [extInteriorSign_singleton, h],
    Finset.sum_eq_single_of_mem q (Finset.mem_univ q)
      fun _ _ h ↦ by simp [extInteriorSign_singleton, h]]
  simp [extInteriorSign_singleton, extInteriorRem_singleton, ← extOne_def]
@[simp] theorem schouten_extVec (c : StructConst4 K) (x y : Fin 4 → K) :
    schouten c (extVec x) (extVec y) = extVec (c.bracket x y) := by
  have hsum : ∀ v : Fin 4 → K, v = ∑ p : Fin 4, v p • stdVec p := fun v ↦ by
    ext k; simp [stdVec_apply]
  conv_lhs => rw [extVec_def x, map_sum, LinearMap.sum_apply]
  conv_rhs => rw [hsum x, Fin.sum_univ_four, c.bracket_add_left, c.bracket_add_left,
    c.bracket_add_left, extVec_add, extVec_add, extVec_add]
  rw [Fin.sum_univ_four]; refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    ?_ ?_) ?_) ?_ <;>
  · simp only [map_smul, LinearMap.smul_apply, c.bracket_smul_left, extVec_smul]; congr 1
    rw [extVec_def y, map_sum]; simp only [map_smul, schouten_single, schoutenBasis_singleton]
    conv_rhs => rw [hsum y, Fin.sum_univ_four, c.bracket_add_right, c.bracket_add_right,
      c.bracket_add_right, extVec_add, extVec_add, extVec_add]
    rw [Fin.sum_univ_four]; simp only [c.bracket_smul_right, c.bracket_stdVec, extVec_smul]

/-- Degree shift of `schoutenBasis`: `[e_I, e_J]_S` has exterior degree `|I| + |J| - 1`. -/
theorem schoutenBasis_grade (c : StructConst4 K) {I J L : Fin 16} (h : schoutenBasis c I J L ≠ 0) :
    1 ≤ extCard I ∧ 1 ≤ extCard J ∧ extCard L + 1 = extCard I + extCard J := by
  by_contra hne; apply h; rw [schoutenBasis_def, Finset.sum_apply]
  refine Finset.sum_eq_zero fun p _ ↦ ?_; rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun q _ ↦ ?_; rw [Pi.smul_apply, smul_eq_mul]
  by_cases hp : extInteriorSign p I = 0; · simp [hp]
  by_cases hq : extInteriorSign q J = 0; · simp [hq]
  have hIp := extCard_interiorRem_of_ne_zero p I hp
  have hJq := extCard_interiorRem_of_ne_zero q J hq
  by_cases hm : extMul (extVec (c.basisBracket p q))
      (extMul (Pi.single (extInteriorRem p I) 1) (Pi.single (extInteriorRem q J) 1)) L = 0
  · rw [hm, mul_zero]
  · exfalso; apply hne; have hgr := extMul_grade (fun _ ↦ extVec_grade (c.basisBracket p q))
      (fun _ hR ↦ extMul_grade (fun _ hA ↦ single_grade hA) (fun _ hB ↦ single_grade hB) hR) hm
    omega
theorem schouten_grade (c : StructConst4 K) {k₁ k₂ : ℕ} {a b : Fin 16 → K}
    (ha : ∀ I, a I ≠ 0 → extCard I = k₁) (hb : ∀ J, b J ≠ 0 → extCard J = k₂) {L : Fin 16}
    (hL : schouten c a b L ≠ 0) : 1 ≤ k₁ ∧ 1 ≤ k₂ ∧ extCard L + 1 = k₁ + k₂ := by
  by_contra hne; apply hL; rw [fin16_eq_sum_single a, map_sum, LinearMap.sum_apply,
    Finset.sum_apply]; refine Finset.sum_eq_zero fun I _ ↦ ?_
  by_cases haI : a I = 0; · simp [haI]
  rw [fin16_eq_sum_single b, map_smul, LinearMap.smul_apply, map_sum, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]
  refine mul_eq_zero_of_right (a I) (Finset.sum_eq_zero fun J _ ↦ ?_)
  by_cases hbJ : b J = 0; · simp [hbJ]
  rw [map_smul, schouten_single, Pi.smul_apply, smul_eq_mul]
  by_cases hs : schoutenBasis c I J L = 0; · simp [hs]
  exfalso; apply hne; have hg := schoutenBasis_grade c hs; rw [← ha I haI, ← hb J hbJ]; exact hg

/-- Graded skew-symmetry of `schoutenBasis`. -/
theorem schoutenBasis_skew (c : StructConst4 K) (I J : Fin 16) : schoutenBasis c J I =
    -(superSign ((extCard I : ℤ) - 1) ((extCard J : ℤ) - 1) : K) • schoutenBasis c I J := by
  rw [schoutenBasis_def, schoutenBasis_def, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hp : extInteriorSign p I = 0; · simp [hp]
  by_cases hq : extInteriorSign q J = 0; · simp [hq]
  have hIp := extCard_interiorRem_of_ne_zero p I hp
  have hJq := extCard_interiorRem_of_ne_zero q J hq
  rw [c.basisBracket_skew p q, extVec_neg, map_neg, LinearMap.neg_apply, extMul_single_comm
    (extInteriorRem p I) (extInteriorRem q J), map_zsmul, smul_neg, ← Int.cast_smul_eq_zsmul K,
    smul_smul, smul_smul, ← neg_smul]; congr 1
  have hcard : extCard (extInteriorRem p I) * extCard (extInteriorRem q J) =
      (extCard I - 1) * (extCard J - 1) := by
    rw [show extCard (extInteriorRem p I) = extCard I - 1 by omega,
      show extCard (extInteriorRem q J) = extCard J - 1 by omega]
  rw [hcard, ← superSign_coe_nat, show ((extCard I - 1 : ℕ) : ℤ) = (extCard I : ℤ) - 1 by omega,
    show ((extCard J - 1 : ℕ) : ℤ) = (extCard J : ℤ) - 1 by omega]; simp only [Int.cast_mul]; ring
theorem schouten_skew (c : StructConst4 K) {k₁ k₂ : ℕ} {a b : Fin 16 → K}
    (ha : ∀ I, a I ≠ 0 → extCard I = k₁) (hb : ∀ J, b J ≠ 0 → extCard J = k₂) :
    schouten c b a = -(superSign ((k₁ : ℤ) - 1) ((k₂ : ℤ) - 1) : K) • schouten c a b :=
  pure_bilinear_eq (schouten c).flip (-(superSign ((k₁ : ℤ) - 1) ((k₂ : ℤ) - 1) : K) •
    schouten c) ha hb fun I J hI hJ ↦ by simp [schoutenBasis_skew c I J, hI, hJ]

private lemma schouten_extMul_single (c : StructConst4 K) (I J : Fin 16) (d : Fin 16 → K) :
    schouten c (Pi.single I 1) (extMul (Pi.single J 1) d) =
      extMul (schouten c (Pi.single I 1) (Pi.single J 1)) d +
        ((-1 : ℤ) ^ ((extCard I - 1) * extCard J)) •
          extMul (Pi.single J 1) (schouten c (Pi.single I 1) d) := by
  rcases Nat.eq_zero_or_pos (extCard I) with hI0 | hIpos
  · obtain rfl : I = 0 := by revert I hI0; decide
    simp [← extOne_def]
  · simp only [schouten_apply, extInterior_extMul, map_add, map_zsmul, Finset.sum_add_distrib]
    congr 1
    · rw [map_sum, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_sum, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← extMul_assoc (extInterior (stdVec p) (Pi.single I 1)), ← extMul_assoc (extVec _)]
    · rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [extInterior_stdVec_single]; by_cases hp : extInteriorSign p I = 0; · simp [hp]
      have hIp := extCard_interiorRem_of_ne_zero p I hp
      have hu_grade : ∀ L, extMul (extVec (c.basisBracket p q))
          (Pi.single (extInteriorRem p I) 1) L ≠ 0 → extCard L = extCard I := fun L hL ↦ by
        have := extMul_grade (fun _ ↦ extVec_grade (c.basisBracket p q))
          (fun _ hR ↦ single_grade hR) hL; omega
      have hswap : extMul (extVec (c.basisBracket p q)) (extMul (Pi.single (extInteriorRem p I) 1)
            (extMul (Pi.single J 1) (extInterior (stdVec q) d))) =
          ((-1 : ℤ) ^ (extCard I * extCard J)) • extMul (Pi.single J 1)
            (extMul (extVec (c.basisBracket p q))
              (extMul (Pi.single (extInteriorRem p I) 1) (extInterior (stdVec q) d))) := by
        rw [← extMul_assoc (extVec _), ← extMul_assoc (extMul _ _), extMul_comm_pure
            (fun _ hR ↦ single_grade hR) hu_grade, mul_comm (extCard J), map_zsmul,
          LinearMap.smul_apply, extMul_assoc (Pi.single J 1), extMul_assoc (extVec _)]
      simp only [map_smul, LinearMap.smul_apply]
      rw [hswap, ← Int.cast_smul_eq_zsmul K, ← Int.cast_smul_eq_zsmul K,
        ← Int.cast_smul_eq_zsmul K, smul_smul, smul_smul, smul_smul]; congr 1
      have hmul : extCard I * extCard J = (extCard I - 1) * extCard J + extCard J := by
        have hI1 : extCard I = (extCard I - 1) + 1 := by omega
        conv_lhs => rw [hI1, add_mul, one_mul]
      have hz : ((-1 : ℤ) ^ extCard J) * extInteriorSign p I *
          ((-1 : ℤ) ^ (extCard I * extCard J)) =
          ((-1 : ℤ) ^ ((extCard I - 1) * extCard J)) * extInteriorSign p I := by
        rw [mul_right_comm, ← pow_add, hmul, show extCard J + ((extCard I - 1) * extCard J +
          extCard J) = (extCard I - 1) * extCard J + 2 * extCard J by ring,
          neg_one_pow_add_two_mul]
      simpa [Int.cast_mul] using congrArg (Int.cast (R := K)) hz

/-- Graded Leibniz rule for the Schouten–Nijenhuis bracket. -/
theorem schouten_extMul (c : StructConst4 K) {k₁ k₂ : ℕ} {a b : Fin 16 → K}
    (ha : ∀ I, a I ≠ 0 → extCard I = k₁) (hb : ∀ J, b J ≠ 0 → extCard J = k₂) (d : Fin 16 → K) :
    schouten c a (extMul b d) =
      extMul (schouten c a b) d + ((-1 : ℤ) ^ ((k₁ - 1) * k₂)) • extMul b (schouten c a d) := by
  conv_lhs => rw [fin16_eq_sum_single a]
  conv_rhs => rw [fin16_eq_sum_single a]
  simp only [map_sum, LinearMap.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ ↦ ?_; by_cases haI : a I = 0; · simp [haI]
  conv_lhs => rw [fin16_eq_sum_single b]
  conv_rhs => rw [fin16_eq_sum_single b]
  simp only [map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ ↦ ?_; by_cases hbJ : b J = 0; · simp [hbJ]
  rw [schouten_extMul_single, ha I haI, hb J hbJ, smul_add, smul_add]
  simp only [← Int.cast_smul_eq_zsmul K, smul_smul]; congr 1; ring

private lemma superSign_sub_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    superSign ((a : ℤ) - 1) ((b : ℤ) - 1) = (-1 : ℤ) ^ ((a - 1) * (b - 1)) := by
  rw [← superSign_coe_nat, show ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 by omega,
    show ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 by omega]
private def schoutenCycJac (c : StructConst4 K) (ka kb kd : ℕ) (a b d : Fin 16 → K) :
    Fin 16 → K := schouten c (schouten c a b) d + (superSign ((ka : ℤ) - 1) (((kb : ℤ) - 1) +
      ((kd : ℤ) - 1)) : K) • schouten c (schouten c b d) a + (superSign ((kd : ℤ) - 1)
      (((ka : ℤ) - 1) + ((kb : ℤ) - 1)) : K) • schouten c (schouten c d a) b
private lemma schoutenCycJac_cyclic (c : StructConst4 K) (ka kb kd : ℕ) (a b d : Fin 16 → K)
    (h : schoutenCycJac c ka kb kd a b d = 0) : schoutenCycJac c kb kd ka b d a = 0 := by
  have hm := congrArg ((superSign ((ka : ℤ) - 1) (((kb : ℤ) - 1) + ((kd : ℤ) - 1)) : K) • ·) h
  rw [smul_zero] at hm; rw [← hm]; simp only [schoutenCycJac, smul_add, smul_smul, ← Int.cast_mul]
  set A : ℤ := (ka : ℤ) - 1; set B : ℤ := (kb : ℤ) - 1; set D : ℤ := (kd : ℤ) - 1
  have hs1 : superSign A (B + D) * superSign A (B + D) = 1 := superSign_mul_self _ _
  have hs2 : superSign A (B + D) * superSign D (A + B) = superSign B (D + A) := by
    rw [superSign_add_right, superSign_add_right, superSign_add_right, superSign_symm D A,
      superSign_symm D B, superSign_symm B A]
    calc (superSign A B * superSign A D) * (superSign A D * superSign B D)
        = (superSign A D * superSign A D) * (superSign A B * superSign B D) := by ring
      _ = superSign B D * superSign A B := by rw [superSign_mul_self, one_mul]; ring
  rw [hs1, hs2, Int.cast_one, one_smul]; abel
private lemma schoutenCycJac_iff_derivation (c : StructConst4 K) {ka kb kd : ℕ}
    (hka : 1 ≤ ka) (hkb : 1 ≤ kb) (hkd : 1 ≤ kd) {a b d : Fin 16 → K}
    (ha : ∀ I, a I ≠ 0 → extCard I = ka) (hb : ∀ J, b J ≠ 0 → extCard J = kb)
    (hd : ∀ L, d L ≠ 0 → extCard L = kd) : schoutenCycJac c ka kb kd a b d = 0 ↔
      schouten c a (schouten c b d) = schouten c (schouten c a b) d +
        (superSign ((ka : ℤ) - 1) ((kb : ℤ) - 1) : K) • schouten c b (schouten c a d) := by
  have hbd : ∀ L, schouten c b d L ≠ 0 → extCard L = kb + kd - 1 := fun _ hL ↦ by
    have := schouten_grade c hb hd hL; omega
  have had : ∀ L, schouten c a d L ≠ 0 → extCard L = ka + kd - 1 := fun _ hL ↦ by
    have := schouten_grade c ha hd hL; omega
  set A : ℤ := (ka : ℤ) - 1; set B : ℤ := (kb : ℤ) - 1; set D : ℤ := (kd : ℤ) - 1
  have h1 : (superSign A (B + D) : K) • schouten c (schouten c b d) a =
      -schouten c a (schouten c b d) := by
    rw [schouten_skew c ha hbd, show ((kb + kd - 1 : ℕ) : ℤ) - 1 = B + D by omega,
      show (ka : ℤ) - 1 = A from rfl, neg_smul, smul_neg, smul_smul, ← Int.cast_mul,
      superSign_mul_self, Int.cast_one, one_smul]
  have h2 : (superSign D (A + B) : K) • schouten c (schouten c d a) b =
      (superSign A B : K) • schouten c b (schouten c a d) := by
    rw [schouten_skew c ha hd, map_smul, LinearMap.smul_apply, schouten_skew c hb had,
      show ((ka + kd - 1 : ℕ) : ℤ) - 1 = A + D by omega, show (ka : ℤ) - 1 = A from rfl,
      show (kb : ℤ) - 1 = B from rfl, show (kd : ℤ) - 1 = D from rfl,
      show (superSign D (A + B) : K) • (-(superSign A D : K) • (-(superSign B (A + D) : K) •
        schouten c b (schouten c a d))) = ((superSign D (A + B) * superSign A D *
          superSign B (A + D) : ℤ) : K) • schouten c b (schouten c a d) by
      rw [neg_smul, smul_neg, neg_smul, smul_neg, smul_neg, neg_neg, smul_smul, smul_smul,
        ← Int.cast_mul, ← Int.cast_mul, mul_assoc]]
    congr 2; rw [superSign_add_right, superSign_add_right, superSign_symm D A, superSign_symm D B]
    calc superSign A D * superSign B D * superSign A D * (superSign B A * superSign B D)
        = (superSign A D * superSign A D) * (superSign B D * superSign B D) * superSign B A := by
          ring
      _ = superSign A B := by
        rw [superSign_mul_self, superSign_mul_self, one_mul, one_mul, superSign_symm]
  rw [schoutenCycJac, h1, h2, add_right_comm, add_neg_eq_zero]; exact eq_comm
private lemma schouten_derivation_mul (c : StructConst4 K) {ka kb ku kv : ℕ}
    (hka : 1 ≤ ka) (hkb : 1 ≤ kb) (hku : 1 ≤ ku) {a b u v : Fin 16 → K}
    (ha : ∀ I, a I ≠ 0 → extCard I = ka) (hb : ∀ J, b J ≠ 0 → extCard J = kb)
    (hu : ∀ L, u L ≠ 0 → extCard L = ku) (_hv : ∀ R, v R ≠ 0 → extCard R = kv)
    (hdu : schouten c a (schouten c b u) = schouten c (schouten c a b) u +
      (superSign ((ka : ℤ) - 1) ((kb : ℤ) - 1) : K) • schouten c b (schouten c a u))
    (hdv : schouten c a (schouten c b v) = schouten c (schouten c a b) v +
      (superSign ((ka : ℤ) - 1) ((kb : ℤ) - 1) : K) • schouten c b (schouten c a v)) :
    schouten c a (schouten c b (extMul u v)) = schouten c (schouten c a b) (extMul u v) +
      (superSign ((ka : ℤ) - 1) ((kb : ℤ) - 1) : K) • schouten c b (schouten c a (extMul u v)) := by
  have hab : ∀ L, schouten c a b L ≠ 0 → extCard L = ka + kb - 1 := fun _ hL ↦ by
    have := schouten_grade c ha hb hL; omega
  have hbu : ∀ L, schouten c b u L ≠ 0 → extCard L = kb + ku - 1 := fun _ hL ↦ by
    have := schouten_grade c hb hu hL; omega
  have hau : ∀ L, schouten c a u L ≠ 0 → extCard L = ka + ku - 1 := fun _ hL ↦ by
    have := schouten_grade c ha hu hL; omega
  rw [schouten_extMul c hb hu v, map_add, map_zsmul, schouten_extMul c ha hbu v,
    schouten_extMul c ha hu, schouten_extMul c hab hu v, schouten_extMul c ha hu v,
    map_add, map_zsmul, schouten_extMul c hb hau v, schouten_extMul c hb hu,
    smul_add, hdu, hdv, superSign_sub_one hka hkb]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_add,
    ← Int.cast_smul_eq_zsmul K, smul_smul, ← Int.cast_mul, ← pow_add]
  have hexp : ka + kb - 1 - 1 = (ka - 1) + (kb - 1) := by omega
  have h1 : (ka - 1) * (kb - 1) + (ka - 1) * ku = (ka - 1) * (kb + ku - 1) := by
    rw [← mul_add, show kb - 1 + ku = kb + ku - 1 by omega]
  have h2 : (ka - 1) * (kb - 1) + (kb - 1) * (ka + ku - 1) = (kb - 1) * ku +
      2 * ((ka - 1) * (kb - 1)) := by rw [show ka + ku - 1 = (ka - 1) + ku by omega, mul_add]; ring
  have h3 : (kb - 1) * ku + (ka - 1) * ku = (ka + kb - 1 - 1) * ku := by rw [hexp, add_mul]; ring
  have h4 : (kb - 1) * ku + ((ka - 1) * ku + (ka - 1) * (kb - 1)) = (ka - 1) * (kb - 1) +
      (ka + kb - 1 - 1) * ku := by rw [hexp, add_mul]; ring
  have h5 : (ka - 1) * (kb - 1) + ((ka - 1) * ku + (kb - 1) * ku) = (ka - 1) * (kb - 1) +
      (ka + kb - 1 - 1) * ku := by rw [hexp, add_mul]
  rw [h1, h2, neg_one_pow_add_two_mul, h3, h4, h5]; abel
private lemma schoutenCycJac_base (c : StructConst4 K) (hc : c.IsJacobi) (p q r : Fin 4) :
    schoutenCycJac c 1 1 1 (Pi.single (extSingleton p) 1) (Pi.single (extSingleton q) 1)
      (Pi.single (extSingleton r) 1) = 0 := by
  have hs : superSign ((1 : ℕ) - 1 : ℤ) (((1 : ℕ) - 1 : ℤ) + ((1 : ℕ) - 1 : ℤ)) = 1 := rfl
  rw [schoutenCycJac, hs, Int.cast_one, one_smul, one_smul]
  simp only [← extVec_stdVec, schouten_extVec, ← extVec_add]
  rw [c.jacobi_stdVec hc p q r, extVec_def]; simp
private lemma schoutenCycJac_smul_third (c : StructConst4 K) (ka kb kd : ℕ) (s : K)
    (a b d : Fin 16 → K) : schoutenCycJac c ka kb kd a b (s • d) = s • schoutenCycJac c ka kb kd
      a b d := by simp only [schoutenCycJac, map_smul, LinearMap.smul_apply, smul_add, smul_comm s]
private lemma schoutenCycJac_ind_third (c : StructConst4 K) {ka kb : ℕ}
    (hka : 1 ≤ ka) (hkb : 1 ≤ kb) {a b : Fin 16 → K}
    (ha : ∀ I, a I ≠ 0 → extCard I = ka) (hb : ∀ J, b J ≠ 0 → extCard J = kb)
    (hbase : ∀ r : Fin 4, schoutenCycJac c ka kb 1 a b (Pi.single (extSingleton r) 1) = 0) :
    ∀ (kd : ℕ), 1 ≤ kd → ∀ d : Fin 16 → K, (∀ L, d L ≠ 0 → extCard L = kd) →
      schoutenCycJac c ka kb kd a b d = 0 := by
  have hsingle : ∀ (kd : ℕ), 1 ≤ kd → ∀ L : Fin 16, extCard L = kd →
      schoutenCycJac c ka kb kd a b (Pi.single L 1) = 0 := by
    intro kd; induction kd with
    | zero => intro h0; omega
    | succ kd ih =>
      intro hkd L hL; rcases Nat.eq_or_lt_of_le hkd with hk1 | hk2
      · rw [← hk1] at hL; rcases extCard_eq_one_exists L hL with ⟨r, rfl⟩
        simpa [← hk1] using hbase r
      · rcases split_single_of_two_le (K := K) (by omega : 2 ≤ extCard L) with ⟨p, s, hp, hsplit⟩
        have hL' : extCard (extInteriorRem p L) = kd := by omega
        have hd1 := (schoutenCycJac_iff_derivation c hka hkb le_rfl ha hb
          (fun _ hR ↦ by rw [single_grade hR, extCard_singleton])).mp (hbase p)
        have hd2 := (schoutenCycJac_iff_derivation c hka hkb (by omega) ha hb
          (fun _ hR ↦ by rw [single_grade hR, hL'])).mp (ih (by omega) (extInteriorRem p L) hL')
        have hdm := schouten_derivation_mul c hka hkb le_rfl ha hb (fun _ hR ↦ by
          rw [single_grade hR, extCard_singleton]) (fun _ hR ↦ by
          rw [single_grade hR, hL']) hd1 hd2
        have hds : schoutenCycJac c ka kb (kd + 1) a b (extMul (Pi.single (extSingleton p) 1)
            (Pi.single (extInteriorRem p L) 1)) = 0 := (schoutenCycJac_iff_derivation c hka hkb
          (by omega) ha hb (fun _ hR ↦ (extMul_grade (fun _ hA ↦ by rw [single_grade hA,
            extCard_singleton]) (fun _ hB ↦ by rw [single_grade hB, hL']) hR).trans
            (by omega))).mpr hdm
        rw [hsplit, schoutenCycJac_smul_third, hds, smul_zero]
  intro kd hkd d hd; rw [fin16_eq_sum_single d]
  simp only [schoutenCycJac, map_sum, LinearMap.sum_apply, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun L _ ↦ ?_; by_cases hdL : d L = 0
  · rw [hdL, zero_smul]; simp
  · change schoutenCycJac c ka kb kd a b _ = 0
    rw [schoutenCycJac_smul_third, hsingle kd hkd L (hd L hdL), smul_zero]
private lemma schouten_jacobi_step1 {c : StructConst4 K} (hc : c.IsJacobi) (p q : Fin 4)
    {kd : ℕ} (hkd : 1 ≤ kd) {d : Fin 16 → K} (hd : ∀ L, d L ≠ 0 → extCard L = kd) :
    schoutenCycJac c 1 1 kd (Pi.single (extSingleton p) 1) (Pi.single (extSingleton q) 1) d = 0 :=
  schoutenCycJac_ind_third c le_rfl le_rfl (fun _ hI ↦ by rw [single_grade hI, extCard_singleton])
    (fun _ hJ ↦ by rw [single_grade hJ, extCard_singleton]) (fun r ↦ schoutenCycJac_base c hc p q r)
    kd hkd d hd
private lemma schouten_jacobi_step2 {c : StructConst4 K} (hc : c.IsJacobi) (q : Fin 4)
    {kd kb : ℕ} (hkd : 1 ≤ kd) (hkb : 1 ≤ kb) {d b : Fin 16 → K}
    (hd : ∀ L, d L ≠ 0 → extCard L = kd) (hb : ∀ J, b J ≠ 0 → extCard J = kb) :
    schoutenCycJac c 1 kd kb (Pi.single (extSingleton q) 1) d b = 0 :=
  schoutenCycJac_ind_third c le_rfl hkd (fun _ hI ↦ by rw [single_grade hI, extCard_singleton]) hd
    (fun p ↦ schoutenCycJac_cyclic c 1 1 kd _ _ _ (schouten_jacobi_step1 hc p q hkd hd)) kb hkb b hb

/-- Graded Jacobi identity for the Schouten–Nijenhuis bracket on pure-grade multivectors. -/
theorem schouten_jacobi {c : StructConst4 K} (hc : c.IsJacobi) {ka kb kd : ℕ}
    (hka : 1 ≤ ka) (hkb : 1 ≤ kb) (hkd : 1 ≤ kd) {a b d : Fin 16 → K}
    (ha : ∀ I, a I ≠ 0 → extCard I = ka) (hb : ∀ J, b J ≠ 0 → extCard J = kb)
    (hd : ∀ L, d L ≠ 0 → extCard L = kd) : schouten c (schouten c a b) d +
      (superSign ((ka : ℤ) - 1) (((kb : ℤ) - 1) + ((kd : ℤ) - 1)) : K) •
        schouten c (schouten c b d) a + (superSign ((kd : ℤ) - 1) (((ka : ℤ) - 1) +
        ((kb : ℤ) - 1)) : K) • schouten c (schouten c d a) b = 0 := by
  change schoutenCycJac c ka kb kd a b d = 0
  have h1 : schoutenCycJac c kb kd ka b d a = 0 := schoutenCycJac_ind_third c hkb hkd hb hd
    (fun q ↦ schoutenCycJac_cyclic c 1 kb kd _ _ _ (schouten_jacobi_step2 hc q hkb hkd hb hd))
    ka hka a ha
  exact schoutenCycJac_cyclic c kd ka kb d a b (schoutenCycJac_cyclic c kb kd ka b d a h1)
private lemma schouten_eval_of_zero (c : StructConst4 K) {x y : Fin 16 → K}
    (hx : x 0 = 0) (hy : y 0 = 0) (l : Fin 15) : schouten c x y l.succ =
      ∑ a : Fin 15, ∑ b : Fin 15, x a.succ * y b.succ * schoutenBasis c a.succ b.succ l.succ := by
  conv_lhs =>
    rw [fin16_eq_sum_succ hx, fin16_eq_sum_succ hy]
    simp only [map_sum, LinearMap.sum_apply, Finset.sum_apply, map_smul, LinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [schouten_single]; ring

end TangentSuperalgebra

section TangentSuperStruct

variable {K : Type*} [Field K]

private lemma schoutenBasis_succ_zero (c : StructConst4 K) (u v : Fin 15) :
    schoutenBasis c u.succ v.succ 0 = 0 := by
  by_contra h0; have := schoutenBasis_grade c h0; have := extCard_pos_of_succ u
  have := extCard_pos_of_succ v; have h00 : extCard (0 : Fin 16) = 0 := rfl; omega
private lemma sum_schoutenBasis_eq (c : StructConst4 K) (u v w r : Fin 15) :
    (∑ p : Fin 15, schoutenBasis c u.succ v.succ p.succ * schoutenBasis c p.succ w.succ r.succ) =
      schouten c (schouten c (Pi.single u.succ 1) (Pi.single v.succ 1))
        (Pi.single w.succ 1) r.succ := by
  rw [schouten_single]; conv_rhs => rw [fin16_eq_sum_succ (schoutenBasis_succ_zero c u v), map_sum]
  simp [LinearMap.sum_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The tangent `ℤ`-graded Lie superalgebra `⊕_{ℓ=1}^4 Λ^ℓ g` (`engel-like-w3.tex`, Section 2)
with basis `i : Fin 15` (`i.succ : Fin 16`), degree `extCard i.succ - 1`, and Schouten bracket. -/
def tangentSuper (c : StructConst4 K) (hc : c.IsJacobi) : ZGradedLieSuper K 15 where
  deg := tangentSuperDeg
  sc i j k := schoutenBasis c i.succ j.succ k.succ
  sc_grade i j k h := by
    have hg := (schoutenBasis_grade c h).2.2; simp only [tangentSuperDeg]; omega
  sc_skew i j k := by
    have hsk := congrFun (schoutenBasis_skew c i.succ j.succ) k.succ
    simpa [tangentSuperDeg, Pi.smul_apply, smul_eq_mul] using hsk
  sc_jacobi i j l r := by
    simp only [sum_schoutenBasis_eq, tangentSuperDeg]
    have hj := congrFun (schouten_jacobi hc (extCard_pos_of_succ i) (extCard_pos_of_succ j)
      (extCard_pos_of_succ l) (fun _ hI ↦ single_grade hI) (fun _ hJ ↦ single_grade hJ)
      (fun _ hL ↦ single_grade hL)) r.succ
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hj

@[simp] theorem tangentSuper_deg (c : StructConst4 K) (hc : c.IsJacobi) :
    (tangentSuper c hc).deg = tangentSuperDeg := by unfold tangentSuper; rfl
@[simp] theorem tangentSuper_sc (c : StructConst4 K) (hc : c.IsJacobi) (i j k : Fin 15) :
    (tangentSuper c hc).sc i j k = schoutenBasis c i.succ j.succ k.succ := by
      unfold tangentSuper; rfl

end TangentSuperStruct

/-! ### Functoriality under Lie Algebra Isomorphisms -/

section TangentFunctoriality

variable {K : Type*} [CommRing K]

private lemma extLift_schouten_ind_right {c₁ c₂ : StructConst4 K} (M : Matrix (Fin 4) (Fin 4) K)
    {k₁ : ℕ} {a : Fin 16 → K} (ha : ∀ I, a I ≠ 0 → extCard I = k₁)
    (h1 : ∀ p : Fin 4, extLift M (schouten c₁ a (Pi.single (extSingleton p) 1)) =
      schouten c₂ (extLift M a) (extLift M (Pi.single (extSingleton p) 1))) :
    ∀ (k₂ : ℕ), 1 ≤ k₂ → ∀ J : Fin 16, extCard J = k₂ →
      extLift M (schouten c₁ a (Pi.single J 1)) =
        schouten c₂ (extLift M a) (extLift M (Pi.single J 1)) := by
  intro k₂; induction k₂ with
  | zero => intro h0; omega
  | succ k₂ ih =>
    intro hk₂ J hJ; rcases Nat.eq_or_lt_of_le hk₂ with hk1 | hkgt
    · rw [← hk1] at hJ; rcases extCard_eq_one_exists J hJ with ⟨p, rfl⟩; exact h1 p
    · rcases split_single_of_two_le (K := K) (by omega : 2 ≤ extCard J) with ⟨p, s, hp, hsplit⟩
      have hJ' : extCard (extInteriorRem p J) = k₂ := by omega
      have haM : ∀ L, extLift M a L ≠ 0 → extCard L = k₁ := fun L hL ↦ by
        by_contra hne; apply hL; rw [fin16_eq_sum_single a, map_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun I _ ↦ ?_; rw [map_smul, Pi.smul_apply, smul_eq_mul]
        by_cases haI : a I = 0; · simp [haI]
        by_cases hM : extLift M (Pi.single I 1) L = 0; · simp [hM]
        exact (hne ((extLift_grade M hM).trans (ha I haI))).elim
      have hpM : ∀ L, extLift M (Pi.single (extSingleton p) 1) L ≠ 0 → extCard L = 1 :=
        fun _ hL ↦ (extLift_grade M hL).trans (extCard_singleton p)
      rw [hsplit, map_smul, map_smul, map_smul, map_smul, schouten_extMul c₁ ha (fun _ hR ↦ by
          rw [single_grade hR, extCard_singleton]), extLift_extMul, map_add, map_zsmul,
        extLift_extMul, extLift_extMul, schouten_extMul c₂ haM hpM, h1 p,
        ih (by omega) (extInteriorRem p J) hJ']

/-- Functoriality of the Schouten bracket: `extLift M` preserves `schouten` whenever `M` is a Lie
algebra homomorphism from `c₁` to `c₂`. -/
theorem extLift_schouten {c₁ c₂ : StructConst4 K} (M : Matrix (Fin 4) (Fin 4) K)
    (hbr : ∀ x y : Fin 4 → K, c₂.bracket (M.mulVec x) (M.mulVec y) = M.mulVec (c₁.bracket x y))
    (a b : Fin 16 → K) : extLift M (schouten c₁ a b) = schouten c₂ (extLift M a) (extLift M b) := by
  have h11 : ∀ p q : Fin 4, extLift M (schouten c₁ (Pi.single (extSingleton p) 1)
      (Pi.single (extSingleton q) 1)) = schouten c₂ (extLift M (Pi.single (extSingleton p) 1))
      (extLift M (Pi.single (extSingleton q) 1)) := fun p q ↦ by
    simp only [← extVec_stdVec, schouten_extVec, extLift_extVec, hbr]
  have h1J : ∀ (p : Fin 4) (J : Fin 16), 1 ≤ extCard J → extLift M (schouten c₁
      (Pi.single (extSingleton p) 1) (Pi.single J 1)) =
      schouten c₂ (extLift M (Pi.single (extSingleton p) 1)) (extLift M (Pi.single J 1)) :=
    fun p J hJ ↦ extLift_schouten_ind_right M (fun _ hI ↦ by
      rw [single_grade hI, extCard_singleton]) (h11 p) _ hJ J rfl
  have hI1 : ∀ (I : Fin 16) (p : Fin 4), 1 ≤ extCard I → extLift M (schouten c₁ (Pi.single I 1)
      (Pi.single (extSingleton p) 1)) = schouten c₂ (extLift M (Pi.single I 1))
      (extLift M (Pi.single (extSingleton p) 1)) := fun I p hI ↦ by
    have hsk1 := schouten_skew c₁ (fun _ hA ↦ by rw [single_grade hA, extCard_singleton])
      (fun _ hB ↦ single_grade hB) (a := Pi.single (extSingleton p) 1) (b := Pi.single I 1)
    have hsk2 := schouten_skew c₂ (fun _ hA ↦ (extLift_grade M hA).trans (extCard_singleton p))
      (fun _ hB ↦ extLift_grade M hB)
      (a := extLift M (Pi.single (extSingleton p) 1)) (b := extLift M (Pi.single I 1))
    rw [hsk1, hsk2, map_smul, h1J p I hI]
  have hIJ : ∀ I J : Fin 16, extLift M (schouten c₁ (Pi.single I 1) (Pi.single J 1)) =
      schouten c₂ (extLift M (Pi.single I 1)) (extLift M (Pi.single J 1)) := fun I J ↦ by
    rcases Nat.eq_zero_or_pos (extCard I) with hI0 | hIpos
    · obtain rfl : I = 0 := by revert I hI0; decide
      simp [← extOne_def]
    · rcases Nat.eq_zero_or_pos (extCard J) with hJ0 | hJpos
      · obtain rfl : J = 0 := by revert J hJ0; decide
        simp [← extOne_def]
      · exact extLift_schouten_ind_right M (fun _ hA ↦ single_grade hA)
          (fun p ↦ hI1 I p hIpos) _ hJpos J rfl
  rw [fin16_eq_sum_single a, fin16_eq_sum_single b]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hIJ]

end TangentFunctoriality

section TangentEquiv

variable {K : Type*} [Field K]

/-- Matrix of a Lie equivalence `e : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂` in `(y₁, y₂, y₃, y₄)`. -/
def lie4EquivMatrix {c₁ c₂ : StructConst4 K} {hc₁ : c₁.IsJacobi} {hc₂ : c₂.IsJacobi}
    (e : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂) : Matrix (Fin 4) (Fin 4) K :=
  fun i j ↦ (e ⟨stdVec j⟩).val i
@[simp] theorem lie4EquivMatrix_apply {c₁ c₂ : StructConst4 K} {hc₁ : c₁.IsJacobi}
    {hc₂ : c₂.IsJacobi} (e : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂) (i j : Fin 4) :
    lie4EquivMatrix e i j = (e ⟨stdVec j⟩).val i := by unfold lie4EquivMatrix; rfl

theorem lie4EquivMatrix_mulVec {c₁ c₂ : StructConst4 K} {hc₁ : c₁.IsJacobi}
    {hc₂ : c₂.IsJacobi} (e : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂) (v : Fin 4 → K) :
    (lie4EquivMatrix e).mulVec v = (e ⟨v⟩).val := by
  have hv : (⟨v⟩ : Lie4 c₁ hc₁) = ∑ j : Fin 4, v j • (⟨stdVec j⟩ : Lie4 c₁ hc₁) := by
    ext i; simp only [Fin.sum_univ_four, Lie4.val_add, Lie4.val_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, stdVec_apply]; fin_cases i <;> simp
  ext i; rw [hv, Fin.sum_univ_four, map_add, map_add, map_add, map_smul, map_smul, map_smul,
    map_smul]
  simp only [Lie4.val_add, Lie4.val_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, lie4EquivMatrix_apply]; ring

theorem lie4EquivMatrix_mul_symm {c₁ c₂ : StructConst4 K} {hc₁ : c₁.IsJacobi}
    {hc₂ : c₂.IsJacobi} (e : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂) :
    lie4EquivMatrix e * lie4EquivMatrix e.symm = 1 := by
  ext i j
  have h1 : (lie4EquivMatrix e * lie4EquivMatrix e.symm).mulVec (stdVec j) i =
      (lie4EquivMatrix e * lie4EquivMatrix e.symm) i j := by simp [Matrix.mulVec, dotProduct,
    stdVec_apply]
  rw [← h1, ← Matrix.mulVec_mulVec, lie4EquivMatrix_mulVec, lie4EquivMatrix_mulVec,
    e.apply_symm_apply]; simp [stdVec_apply, Matrix.one_apply]
theorem lie4EquivMatrix_symm_mul {c₁ c₂ : StructConst4 K} {hc₁ : c₁.IsJacobi}
    {hc₂ : c₂.IsJacobi} (e : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂) :
    lie4EquivMatrix e.symm * lie4EquivMatrix e = 1 := lie4EquivMatrix_mul_symm e.symm
theorem lie4EquivMatrix_bracket {c₁ c₂ : StructConst4 K} {hc₁ : c₁.IsJacobi}
    {hc₂ : c₂.IsJacobi} (e : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂) (x y : Fin 4 → K) :
    c₂.bracket ((lie4EquivMatrix e).mulVec x) ((lie4EquivMatrix e).mulVec y) =
      (lie4EquivMatrix e).mulVec (c₁.bracket x y) := by
  rw [lie4EquivMatrix_mulVec, lie4EquivMatrix_mulVec, lie4EquivMatrix_mulVec]
  change ⁅e ⟨x⟩, e ⟨y⟩⁆.val = (e ⁅(⟨x⟩ : Lie4 c₁ hc₁), ⟨y⟩⁆).val; rw [e.map_lie]
private lemma extLift_succ_zero (M : Matrix (Fin 4) (Fin 4) K) (i : Fin 15) :
    extLift M (Pi.single i.succ 1) 0 = 0 := by
  by_contra h0; have := extLift_grade M h0; have := extCard_pos_of_succ i
  have h00 : extCard (0 : Fin 16) = 0 := rfl; omega

/-- Induced `ℤ`-graded Lie superalgebra homomorphism `tangentSuper c₁ hc₁ → tangentSuper c₂ hc₂`
from a Lie algebra homomorphism matrix `M`. -/
def tangentSuperHom {c₁ c₂ : StructConst4 K} (hc₁ : c₁.IsJacobi) (hc₂ : c₂.IsJacobi)
    (M : Matrix (Fin 4) (Fin 4) K)
    (hbr : ∀ x y : Fin 4 → K, c₂.bracket (M.mulVec x) (M.mulVec y) = M.mulVec (c₁.bracket x y)) :
    ZGradedLieSuperHom (tangentSuper c₁ hc₁) (tangentSuper c₂ hc₂) where
  mat i j := extLift M (Pi.single i.succ 1) j.succ
  map_deg i j h := by simp only [tangentSuper_deg, tangentSuperDeg]; rw [extLift_grade M h]
  map_bracket i j l := by
    simp only [tangentSuper_sc]
    have hL : (∑ k : Fin 15, schoutenBasis c₁ i.succ j.succ k.succ *
        extLift M (Pi.single k.succ 1) l.succ) =
        extLift M (schouten c₁ (Pi.single i.succ 1) (Pi.single j.succ 1)) l.succ := by
      rw [schouten_single]
      conv_rhs => rw [fin16_eq_sum_succ (schoutenBasis_succ_zero c₁ i j), map_sum]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hL, (schouten_eval_of_zero c₂ (extLift_succ_zero M i) (extLift_succ_zero M j) l).symm,
      extLift_schouten M hbr]

private lemma extLift_comp_mat (M N : Matrix (Fin 4) (Fin 4) K) (hMN : N * M = 1) (i k : Fin 15) :
    ∑ j : Fin 15, extLift M (Pi.single i.succ 1) j.succ *
      extLift N (Pi.single j.succ 1) k.succ = if i = k then 1 else 0 := by
  have hc : (∑ j : Fin 15, extLift M (Pi.single i.succ 1) j.succ *
      extLift N (Pi.single j.succ 1) k.succ) = extLift (N * M) (Pi.single i.succ 1) k.succ := by
    rw [extLift_mul, LinearMap.comp_apply]
    conv_rhs => rw [fin16_eq_sum_succ (extLift_succ_zero M i), map_sum, Finset.sum_apply]
    simp [Pi.smul_apply, smul_eq_mul]
  rw [hc, hMN, extLift_one, LinearMap.id_apply]; simp only [Pi.single_apply, Fin.succ_inj, eq_comm]

/-- Functorial `ℤ`-graded Lie superalgebra isomorphism `tangentSuper c₁ hc₁ ≃ tangentSuper c₂ hc₂`
induced by a Lie algebra isomorphism `e : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂`. -/
noncomputable def tangentSuperEquiv {c₁ c₂ : StructConst4 K} {hc₁ : c₁.IsJacobi}
    {hc₂ : c₂.IsJacobi} (e : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂) :
    ZGradedLieSuperEquiv (tangentSuper c₁ hc₁) (tangentSuper c₂ hc₂) where
  toHom := tangentSuperHom hc₁ hc₂ (lie4EquivMatrix e) (lie4EquivMatrix_bracket e)
  invHom := tangentSuperHom hc₂ hc₁ (lie4EquivMatrix e.symm) (lie4EquivMatrix_bracket e.symm)
  left_inv i k := by
    simpa [tangentSuperHom] using extLift_comp_mat _ _ (lie4EquivMatrix_symm_mul e) i k
  right_inv i k := by
    simpa [tangentSuperHom] using extLift_comp_mat _ _ (lie4EquivMatrix_mul_symm e) i k

/-- Cycle dimensions of `tangentSuper` are invariant under Lie algebra isomorphisms. -/
theorem tangentSuper_kerDim_eq {c₁ c₂ : StructConst4 K} {hc₁ : c₁.IsJacobi}
    {hc₂ : c₂.IsJacobi} (e : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂) (h2 : (2 : K) ≠ 0) (m : ℕ) (w : ℤ) :
    kerDim (tangentSuper c₁ hc₁) m w = kerDim (tangentSuper c₂ hc₂) m w :=
  kerDim_eq_of_equiv (tangentSuperEquiv e) h2 m w
/-- Super-CE Betti numbers of `tangentSuper` are invariant under Lie algebra isomorphisms. -/
theorem tangentSuper_betti_eq {c₁ c₂ : StructConst4 K} {hc₁ : c₁.IsJacobi}
    {hc₂ : c₂.IsJacobi} (e : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂) (h2 : (2 : K) ≠ 0) (m : ℕ) (w : ℤ) :
    betti (tangentSuper c₁ hc₁) m w = betti (tangentSuper c₂ hc₂) m w :=
  betti_eq_of_equiv (tangentSuperEquiv e) h2 m w

end TangentEquiv

/-! ### Reusable `SuperWord` Counting and Table 1 Dimensions -/

section WordCount

/-- `SuperWord` tuples restricted to basis indices `≥ lo`. -/
abbrev WordFrom {n : ℕ} (deg : Fin n → ℤ) (m : ℕ) (w : ℤ) (lo : ℕ) :=
  { v : Fin m → Fin n // (∀ r : Fin m, lo ≤ (v r).1) ∧ IsValidWord deg v ∧ ∑ r, deg (v r) = w }

private def countStepTrue (d : ℕ) (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, W => if W == 0 then 1 else 0
  | m + 1, W => f (m + 1) W + if d ≤ W then countStepTrue d f m (W - d) else 0

/-- Pure-`ℕ` count of valid monomials from a suffix list of `(shiftedDeg, canRepeat)` pairs. -/
def countPairs : List (ℕ × Bool) → ℕ → ℕ → ℕ
  | [], 0, W => if W == 0 then 1 else 0
  | [], _ + 1, _ => 0
  | (d, true) :: rest, m, W => countStepTrue d (countPairs rest) m W
  | (_, false) :: _, 0, W => if W == 0 then 1 else 0
  | (d, false) :: rest, m + 1, W =>
    countPairs rest (m + 1) W + if d ≤ W then countPairs rest m (W - d) else 0
private lemma countPairs_zero (ps : List (ℕ × Bool)) (W : ℕ) :
    countPairs ps 0 W = if W == 0 then 1 else 0 := by
  cases ps with | nil => rfl | cons p _ => rcases p with ⟨_, rep⟩; cases rep <;> rfl
private lemma countPairs_cons_succ (d : ℕ) (rep : Bool) (rest : List (ℕ × Bool)) (m W : ℕ) :
    countPairs ((d, rep) :: rest) (m + 1) W = countPairs rest (m + 1) W +
      if d ≤ W then countPairs (if rep then (d, rep) :: rest else rest) m (W - d) else 0 := by
  cases rep <;> rfl
private def degPairs {n : ℕ} (deg : Fin n → ℤ) (minD : ℤ) : List (ℕ × Bool) :=
  (List.finRange n).map fun i ↦ ((deg i - minD).toNat, decide (shiftParity (deg i) = 0))

private lemma wordFrom_card_zero {n : ℕ} (deg : Fin n → ℤ) (w : ℤ) (lo : ℕ) :
    Fintype.card (WordFrom deg 0 w lo) = if w = 0 then 1 else 0 := by
  split_ifs with hw
  · subst hw; exact Fintype.card_eq_one_iff.mpr ⟨⟨Fin.elim0, fun r ↦ Fin.elim0 r,
      ⟨fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩, by simp⟩,
      fun _ ↦ Subtype.ext (funext fun r ↦ Fin.elim0 r)⟩
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun v ↦ hw (by simpa using v.2.2.2.symm)⟩
private lemma wordFrom_card_step {n : ℕ} (deg : Fin n → ℤ) (m : ℕ) (w : ℤ) {lo : ℕ}
    (hlo : lo < n) : Fintype.card (WordFrom deg (m + 1) w lo) =
      Fintype.card (WordFrom deg (m + 1) w (lo + 1)) +
        Fintype.card (WordFrom deg m (w - deg ⟨lo, hlo⟩)
          (if shiftParity (deg ⟨lo, hlo⟩) = 0 then lo else lo + 1)) := by
  let i0 : Fin n := ⟨lo, hlo⟩
  let nextLo := if shiftParity (deg i0) = 0 then lo else lo + 1
  let e : WordFrom deg (m + 1) w lo ≃
      WordFrom deg (m + 1) w (lo + 1) ⊕ WordFrom deg m (w - deg i0) nextLo :=
    { toFun := fun v ↦ if h0 : v.1 0 = i0 then Sum.inr ⟨Fin.tail v.1, fun s ↦ by
        dsimp [Fin.tail]; have hle := v.2.2.1.1 0 s.succ (Fin.succ_pos s); rw [h0] at hle
        dsimp [nextLo]; split_ifs with hp
        · exact Fin.le_def.mp hle
        · have hne : i0 ≠ v.1 s.succ := fun heq ↦ hp (by
            have h2 := v.2.2.1.2 0 s.succ (Fin.succ_pos s) (h0.trans heq); rwa [h0] at h2)
          exact Fin.lt_def.mp (lt_of_le_of_ne hle hne),
        ⟨fun s₁ s₂ hs ↦ v.2.2.1.1 s₁.succ s₂.succ (Fin.succ_lt_succ_iff.mpr hs),
          fun s₁ s₂ hs heq ↦ v.2.2.1.2 s₁.succ s₂.succ (Fin.succ_lt_succ_iff.mpr hs) heq⟩,
        by have hs := v.2.2.2; rw [Fin.sum_univ_succ, h0] at hs; simp [Fin.tail]; omega⟩
      else Sum.inl ⟨v.1, fun r ↦ by
        have h0le : lo + 1 ≤ (v.1 0).1 := by
          have := v.2.1 0; have hne : (v.1 0).1 ≠ lo := fun heq ↦ h0 (Fin.ext heq); omega
        exact Fin.cases h0le (fun s ↦ le_trans h0le (Fin.le_def.mp
          (v.2.2.1.1 0 s.succ (Fin.succ_pos s)))) r, v.2.2⟩
      invFun := fun
        | Sum.inl v => ⟨v.1, fun r ↦ le_trans (Nat.le_succ _) (v.2.1 r), v.2.2⟩
        | Sum.inr u => ⟨Fin.cons i0 u.1, fun r ↦ Fin.cases le_rfl (fun s ↦ by
            have := u.2.1 s; dsimp [nextLo] at this; split_ifs at this <;> simp <;> omega) r,
          ⟨fun a b hab ↦ by
            rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨s₁, rfl⟩ <;>
              rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨s₂, rfl⟩
            · exact (lt_irrefl _ hab).elim
            · simp only [Fin.cons_zero, Fin.cons_succ]; have := u.2.1 s₂
              dsimp [nextLo] at this
              split_ifs at this <;> exact Fin.le_def.mpr (by dsimp [i0]; omega)
            · exact (Fin.not_lt_zero _ hab).elim
            · exact u.2.2.1.1 s₁ s₂ (Fin.succ_lt_succ_iff.mp hab),
          fun a b hab heq ↦ by
            rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨s₁, rfl⟩ <;>
              rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨s₂, rfl⟩
            · exact (lt_irrefl _ hab).elim
            · simp only [Fin.cons_zero, Fin.cons_succ] at heq ⊢; have := u.2.1 s₂
              rw [← heq] at this; dsimp [nextLo] at this
              split_ifs at this with h0 <;> first | exact h0 | (dsimp [i0] at this; omega)
            · exact (Fin.not_lt_zero _ hab).elim
            · exact u.2.2.1.2 s₁ s₂ (Fin.succ_lt_succ_iff.mp hab) heq⟩,
          by rw [Fin.sum_univ_succ]; simp [u.2.2.2]⟩
      left_inv := fun v ↦ by
        by_cases h0 : v.1 0 = i0 <;> simp only [h0, ↓reduceDIte]
        exact Subtype.ext (funext (Fin.cases h0.symm fun _ ↦ rfl))
      right_inv := fun
        | Sum.inl v => by
          have hne : v.1 0 ≠ i0 := fun h ↦ by have := h ▸ v.2.1 0; dsimp [i0] at this; omega
          simp only [hne, ↓reduceDIte]
        | Sum.inr _ => by simp only [Fin.cons_zero, ↓reduceDIte]; rfl }
  rw [Fintype.card_congr e, Fintype.card_sum]
private lemma wordFrom_card_eq_countPairs {n : ℕ} (deg : Fin n → ℤ) (minD : ℤ)
    (hmin : ∀ i, minD ≤ deg i) : ∀ (m : ℕ) (w : ℤ) (k lo : ℕ), lo + k = n →
      Fintype.card (WordFrom deg m w lo) = if (m : ℤ) * minD ≤ w then
        countPairs ((degPairs deg minD).drop lo) m (w - (m : ℤ) * minD).toNat else 0
  | 0, w, _, _, _ => by
    rw [wordFrom_card_zero, countPairs_zero]; simp only [Nat.cast_zero, zero_mul, sub_zero]
    by_cases hw : w = 0
    · subst hw; simp
    · simp only [hw, ↓reduceIte]; split_ifs with h0 h1 <;> first | rfl | (simp at h1; omega)
  | m + 1, w, 0, lo, hk => by
    have : IsEmpty (WordFrom deg (m + 1) w lo) := ⟨fun v ↦ by
      have := v.2.1 0; have := (v.1 0).2; omega⟩
    rw [Fintype.card_eq_zero, List.drop_of_length_le (by simp [degPairs]; omega)]
    split_ifs <;> simp [countPairs]
  | m + 1, w, k + 1, lo, hk => by
    have hlo : lo < n := by omega
    let i0 : Fin n := ⟨lo, hlo⟩
    let d := (deg i0 - minD).toNat; let rep := decide (shiftParity (deg i0) = 0)
    have hdrop : (degPairs deg minD).drop lo =
        (d, rep) :: ((degPairs deg minD).drop (lo + 1)) := by
      rw [List.drop_eq_getElem_cons (by simp [degPairs]; omega)]; simp [degPairs, d, rep, i0]
    rw [wordFrom_card_step deg m w hlo, hdrop,
      wordFrom_card_eq_countPairs deg minD hmin (m + 1) w k (lo + 1) (by omega)]
    have hnext : Fintype.card (WordFrom deg m (w - deg i0)
          (if shiftParity (deg i0) = 0 then lo else lo + 1)) =
        if (m : ℤ) * minD ≤ w - deg i0 then countPairs (if rep then (d, rep) ::
          (degPairs deg minD).drop (lo + 1) else (degPairs deg minD).drop (lo + 1)) m
          (w - deg i0 - (m : ℤ) * minD).toNat else 0 := by
      by_cases hp : shiftParity (deg i0) = 0
      · simpa [hp, show rep = true by simp [rep, hp], hdrop] using
          wordFrom_card_eq_countPairs deg minD hmin m (w - deg i0) (k + 1) lo (by omega)
      · simpa [hp, show rep = false by simp [rep, hp]] using
          wordFrom_card_eq_countPairs deg minD hmin m (w - deg i0) k (lo + 1) (by omega)
    rw [hnext]; clear hnext
    have hdi : (d : ℤ) = deg i0 - minD := Int.toNat_of_nonneg (by have := hmin i0; omega)
    have hcast : ((m + 1 : ℕ) : ℤ) * minD = (m : ℤ) * minD + minD := by push_cast; ring
    by_cases hw : ((m + 1 : ℕ) : ℤ) * minD ≤ w
    · simp only [hw, ↓reduceIte, countPairs_cons_succ]
      have hle_d : d ≤ (w - ((m + 1 : ℕ) : ℤ) * minD).toNat ↔ (m : ℤ) * minD ≤ w - deg i0 := by
        rw [hcast]; omega
      by_cases hd : d ≤ (w - ((m + 1 : ℕ) : ℤ) * minD).toNat <;> simp only [hd, ↓reduceIte]
      · simp only [hle_d.mp hd, ↓reduceIte]
        rw [show (w - ((m + 1 : ℕ) : ℤ) * minD).toNat - d =
          (w - deg i0 - (m : ℤ) * minD).toNat by rw [hcast]; omega]
      · simp only [mt hle_d.mpr hd, ↓reduceIte]
    · have hno : ¬ (m : ℤ) * minD ≤ w - deg i0 := by have := hmin i0; rw [hcast] at hw; omega
      simp only [hw, hno, ↓reduceIte, add_zero]

/-- Cardinality of `SuperWord deg m w` via `countPairs`. -/
theorem card_superWord_eq_countPairs {n : ℕ} (deg : Fin n → ℤ) (minD : ℤ)
    (hmin : ∀ i, minD ≤ deg i) {m : ℕ} {w : ℤ} (hw0 : (m : ℤ) * minD ≤ w) :
    Fintype.card (SuperWord deg m w) = countPairs ((List.finRange n).map fun i ↦
      ((deg i - minD).toNat, decide (shiftParity (deg i) = 0))) m (w - (m : ℤ) * minD).toNat := by
  let e : SuperWord deg m w ≃ WordFrom deg m w 0 :=
    ⟨fun u ↦ ⟨u.1, fun _ ↦ Nat.zero_le _, u.2.1, u.2.2⟩, fun v ↦ ⟨v.1, v.2.2.1, v.2.2.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, wordFrom_card_eq_countPairs deg minD hmin m w n 0 (zero_add n),
    ite_eq_left_iff.mpr (fun h ↦ (h hw0).elim), List.drop_zero]; rfl

/-- Chain-space dimension `spaceDim S m w` via `countPairs`. -/
theorem spaceDim_eq_countPairs {K : Type*} [Field K] {n : ℕ} (S : ZGradedLieSuper K n)
    (minD : ℤ) (hmin : ∀ i, minD ≤ S.deg i) {m : ℕ} {w : ℤ} (hw0 : (m : ℤ) * minD ≤ w) :
    spaceDim S m w = countPairs ((List.finRange n).map fun i ↦
      ((S.deg i - minD).toNat, decide (shiftParity (S.deg i) = 0))) m
      (w - (m : ℤ) * minD).toNat := by
  rw [spaceDim_eq_card]; exact card_superWord_eq_countPairs S.deg minD hmin hw0

end WordCount

/-! ### Exact Table 1 Chain-Space Dimensions (`engel-like-w3.tex:451-475`) -/

section Table1Dimensions

variable {K : Type*} [Field K]

private lemma tangentSuperDeg_nonneg (i : Fin 15) : 0 ≤ tangentSuperDeg i := by revert i; decide
private def tangentSuperPairs : List (ℕ × Bool) :=
  [(0, false), (0, false), (1, true), (0, false), (1, true), (1, true), (2, false),
    (0, false), (1, true), (1, true), (2, false), (1, true), (2, false), (2, false), (3, true)]
private lemma tangentSuperPairs_eq : ((List.finRange 15).map fun i ↦
    ((tangentSuperDeg i).toNat, decide (shiftParity (tangentSuperDeg i) = 0))) =
    tangentSuperPairs := by decide
private lemma tangentSuper_spaceDim_eval (c : StructConst4 K) (hc : c.IsJacobi) (m W : ℕ) :
    spaceDim (tangentSuper c hc) m (W : ℤ) = countPairs tangentSuperPairs m W := by
  have h := spaceDim_eq_countPairs (tangentSuper c hc) 0
    (fun i ↦ by rw [tangentSuper_deg]; exact tangentSuperDeg_nonneg i) (m := m) (w := W) (by simp)
  simpa [tangentSuper_deg, tangentSuperPairs_eq] using h

/-- Table 1, Weight 0 (`engel-like-w3.tex:451-458`): `spaceDim (tangentSuper c hc) m 0` equals
`1, 4, 6, 4, 1, 0` for `m = 0, 1, 2, 3, 4, 5` over any field `K`. -/
theorem tangentSuper_spaceDim_wt0 (c : StructConst4 K) (hc : c.IsJacobi) :
    spaceDim (tangentSuper c hc) 0 0 = 1 ∧ spaceDim (tangentSuper c hc) 1 0 = 4 ∧
    spaceDim (tangentSuper c hc) 2 0 = 6 ∧ spaceDim (tangentSuper c hc) 3 0 = 4 ∧
    spaceDim (tangentSuper c hc) 4 0 = 1 ∧ spaceDim (tangentSuper c hc) 5 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact (tangentSuper_spaceDim_eval c hc _ _).trans rfl

/-- Table 1, Weight 1 (`engel-like-w3.tex:459-467`): `spaceDim (tangentSuper c hc) m 1` equals
`0, 6, 24, 36, 24, 6, 0` for `m = 0, 1, 2, 3, 4, 5, 6` over any field `K`. -/
theorem tangentSuper_spaceDim_wt1 (c : StructConst4 K) (hc : c.IsJacobi) :
    spaceDim (tangentSuper c hc) 0 1 = 0 ∧ spaceDim (tangentSuper c hc) 1 1 = 6 ∧
    spaceDim (tangentSuper c hc) 2 1 = 24 ∧ spaceDim (tangentSuper c hc) 3 1 = 36 ∧
    spaceDim (tangentSuper c hc) 4 1 = 24 ∧ spaceDim (tangentSuper c hc) 5 1 = 6 ∧
    spaceDim (tangentSuper c hc) 6 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact (tangentSuper_spaceDim_eval c hc _ _).trans rfl

/-- Table 1, Weight 2 (`engel-like-w3.tex:468-475`): `spaceDim (tangentSuper c hc) m 2` equals
`0, 4, 37, 108, 142, 88, 21, 0` for `m = 0, 1, 2, 3, 4, 5, 6, 7` over any field `K`. -/
theorem tangentSuper_spaceDim_wt2 (c : StructConst4 K) (hc : c.IsJacobi) :
    spaceDim (tangentSuper c hc) 0 2 = 0 ∧ spaceDim (tangentSuper c hc) 1 2 = 4 ∧
    spaceDim (tangentSuper c hc) 2 2 = 37 ∧ spaceDim (tangentSuper c hc) 3 2 = 108 ∧
    spaceDim (tangentSuper c hc) 4 2 = 142 ∧ spaceDim (tangentSuper c hc) 5 2 = 88 ∧
    spaceDim (tangentSuper c hc) 6 2 = 21 ∧ spaceDim (tangentSuper c hc) 7 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact (tangentSuper_spaceDim_eval c hc _ _).trans rfl

end Table1Dimensions

end Papers.arxiv_2212_14495
