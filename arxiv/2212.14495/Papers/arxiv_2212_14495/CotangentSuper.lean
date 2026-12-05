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
public import Papers.arxiv_2212_14495.SixTypes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Cotangent-Type `ℤ`-Graded Lie Superalgebra on `Λ•(K⁴)*`

Constructs the 16-dimensional cotangent-type `ℤ`-graded Lie superalgebra
`cotangentSuper c hc : ZGradedLieSuper K 16` on `⊕_{ℓ=0}^4 Λ^ℓ(g*)` (`engel-like-w3.tex`,
Abstract and Section 3), with primary weight `-(ℓ + 1)` on `ℓ`-forms and superbracket
`[A, B] = (-1)^|A| d(A ∧ B)`. Proves functoriality under Lie algebra isomorphisms
(`cotangentSuperEquiv`, `cotangentSuper_kerDim_eq`, `cotangentSuper_betti_eq`), general Section 3
chain-space and homology properties (`cotangentSuper_spaceDim_nonneg`,
`cotangentSuper_spaceDim_neg_top`), exact `spaceDim` tables and Euler characteristics for weights
`-5`, `-6`, and `-7` (including the refutation `table2_wt7_spaceDim3_printed_false` of the printed
`SpaD = 76` entry at weight `-7`, `m = 3` in Table 2), and explicit `dz₁ .. dz₄` formulas matching
`DualEngel-wt5kk1, 3, 4, 5, 6.pdf`. All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_14495

open Matrix

/-! ### Cotangent-Type `ℤ`-Graded Lie Superalgebra -/

section CotangentSuperalgebra

variable {K : Type*} [Field K]

/-- Primary weight `-(|I| + 1) ∈ {-1, -2, -3, -4, -5}` of a basis form `e_I ∈ Λ•(K⁴)*`. -/
@[expose] def cotangentDeg (I : Fin 16) : ℤ := -((extCard I : ℤ) + 1)

/-- Structure constants of the cotangent superbracket `[e_I, e_J] = (-1)^|I| d(e_I ∧ e_J)`. -/
def cotangentSc (c : StructConst4 K) (I J L : Fin 16) : K :=
  (((-1 : ℤ) ^ extCard I : ℤ) : K) * ceDeriv c (extMul (Pi.single I 1) (Pi.single J 1)) L

lemma cotangentSc_def (c : StructConst4 K) (I J L : Fin 16) :
    cotangentSc c I J L =
      (((-1 : ℤ) ^ extCard I : ℤ) : K) *
        ceDeriv c (extMul (Pi.single I 1) (Pi.single J 1)) L := by
  unfold cotangentSc; rfl

private lemma fin16_sum_single (a : Fin 16 → K) : a = ∑ I : Fin 16, a I • Pi.single I 1 := by
  ext L
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma neg_one_pow_mod2 {a b : ℕ} (h : a % 2 = b % 2) :
    ((-1 : ℤ) ^ a : ℤ) = (-1 : ℤ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add, pow_mul, pow_mul]
  norm_num

private lemma neg_one_pow_mod2_cast {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : K) ^ a = (-1 : K) ^ b := by
  have heq := congrArg (Int.cast (R := K)) (neg_one_pow_mod2 h)
  simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one] using heq

private lemma superSign_cotangentDeg (a b : ℕ) :
    superSign (-((a : ℤ) + 1)) (-((b : ℤ) + 1)) = (-1 : ℤ) ^ ((a + 1) * (b + 1)) := by
  change (if (-((a : ℤ) + 1)) % 2 ≠ 0 ∧ (-((b : ℤ) + 1)) % 2 ≠ 0 then (-1 : ℤ) else 1) = _
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · rw [ite_eq_left_iff.mpr (by omega),
      neg_one_pow_mod2 (b := 1) (by simp [Nat.mul_mod, Nat.add_mod, ha, hb])]; norm_num
  · rw [ite_eq_right_iff.mpr (by omega),
      neg_one_pow_mod2 (b := 0) (by simp [Nat.mul_mod, Nat.add_mod, ha, hb])]; norm_num
  · rw [ite_eq_right_iff.mpr (by omega),
      neg_one_pow_mod2 (b := 0) (by simp [Nat.mul_mod, Nat.add_mod, ha, hb])]; norm_num
  · rw [ite_eq_right_iff.mpr (by omega),
      neg_one_pow_mod2 (b := 0) (by simp [Nat.mul_mod, Nat.add_mod, ha, hb])]; norm_num

private lemma superSign_cotangentDeg_add (a b c : ℕ) :
    superSign (-((a : ℤ) + 1)) (-((b : ℤ) + 1) + -((c : ℤ) + 1)) =
      (-1 : ℤ) ^ ((a + 1) * (b + c)) := by
  rw [superSign_add_right, superSign_cotangentDeg, superSign_cotangentDeg, ← pow_add]
  refine neg_one_pow_mod2 ?_
  have h : (a + 1) * (b + 1) + (a + 1) * (c + 1) = (a + 1) * (b + c) + 2 * (a + 1) := by ring
  omega

private lemma extMul_pure_comm {k₁ k₂ : ℕ} {a b : Fin 16 → K}
    (ha : ∀ I, a I ≠ 0 → extCard I = k₁) (hb : ∀ J, b J ≠ 0 → extCard J = k₂) :
    extMul b a = ((-1 : ℤ) ^ (k₁ * k₂)) • extMul a b := by
  rw [fin16_sum_single a, fin16_sum_single b]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
  by_cases haI : a I = 0; · simp [haI]
  by_cases hbJ : b J = 0; · simp [hbJ]
  rw [extMul_single_comm I J, ha I haI, hb J hbJ, smul_comm (b J) ((-1 : ℤ) ^ (k₁ * k₂)),
    smul_comm (a I) ((-1 : ℤ) ^ (k₁ * k₂)), smul_comm (a I) (b J)]

private lemma ceDeriv_extMul_pure (c : StructConst4 K) {k : ℕ} {a : Fin 16 → K}
    (ha : ∀ I, a I ≠ 0 → extCard I = k) (b : Fin 16 → K) :
    ceDeriv c (extMul a b) =
      extMul (ceDeriv c a) b + ((-1 : ℤ) ^ k) • extMul a (ceDeriv c b) := by
  rw [fin16_sum_single a]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  by_cases haI : a I = 0; · simp [haI]
  rw [ceDeriv_extMul, ha I haI, smul_add, smul_comm (a I)]

private lemma ceDeriv_grade_pure (c : StructConst4 K) {k : ℕ} {a : Fin 16 → K}
    (ha : ∀ I, a I ≠ 0 → extCard I = k) {L : Fin 16} (hL : ceDeriv c a L ≠ 0) :
    extCard L = k + 1 := by
  by_contra hne; apply hL; rw [fin16_sum_single a, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun I _ ↦ ?_; rw [map_smul, Pi.smul_apply, smul_eq_mul]
  by_cases haI : a I = 0; · simp [haI]
  by_cases hd : ceDeriv c (Pi.single I 1) L = 0; · simp [hd]
  exact (hne (by rw [ceDeriv_grade c hd, ha I haI])).elim

private lemma single_grade (I : Fin 16) : ∀ L : Fin 16, (Pi.single I (1 : K) : Fin 16 → K) L ≠ 0 →
    extCard L = extCard I := fun L hL ↦ by
  rw [Pi.single_apply] at hL
  split_ifs at hL with hEq
  · exact congrArg extCard hEq
  · exact (hL rfl).elim

private lemma cotangentSc_grade (c : StructConst4 K) (I J L : Fin 16)
    (h : cotangentSc c I J L ≠ 0) :
    cotangentDeg L = cotangentDeg I + cotangentDeg J := by
  rw [cotangentSc_def] at h
  have hcard : extCard L = extCard I + extCard J + 1 :=
    ceDeriv_grade_pure c (fun _ ↦ extMul_grade (single_grade I) (single_grade J))
      (right_ne_zero_of_mul h)
  simp only [cotangentDeg, hcard]; omega

private lemma cotangentSc_skew (c : StructConst4 K) (I J L : Fin 16) :
    cotangentSc c J I L =
      -(superSign (cotangentDeg I) (cotangentDeg J) : K) * cotangentSc c I J L := by
  simp only [cotangentSc_def, cotangentDeg, superSign_cotangentDeg]
  rw [extMul_single_comm I J, map_zsmul, Pi.smul_apply, zsmul_eq_mul, ← mul_assoc, ← mul_assoc,
    ← Int.cast_mul, ← Int.cast_neg, ← Int.cast_mul]
  congr 2
  rw [← pow_add, neg_mul, ← pow_add]
  have hpar : ((extCard I + 1) * (extCard J + 1) + extCard I) % 2 =
      (extCard J + extCard I * extCard J + 1) % 2 := by
    have h : (extCard I + 1) * (extCard J + 1) + extCard I =
        extCard J + extCard I * extCard J + 1 + 2 * extCard I := by ring
    omega
  rw [neg_one_pow_mod2 hpar, pow_succ]; ring

private lemma cotangentSc_iter {c : StructConst4 K} (hc : c.IsJacobi) (I J L R : Fin 16) :
    (∑ P : Fin 16, cotangentSc c I J P * cotangentSc c P L R) =
      (((-1 : ℤ) ^ extCard I) •
          extMul (extMul (ceDeriv c (Pi.single I 1)) (Pi.single J 1))
            (ceDeriv c (Pi.single L 1)) +
        extMul (extMul (Pi.single I 1) (ceDeriv c (Pi.single J 1)))
          (ceDeriv c (Pi.single L 1))) R := by
  set a := extCard I; set b := extCard J
  set w : Fin 16 → K := ceDeriv c (extMul (Pi.single I 1) (Pi.single J 1))
  have hw_grade : ∀ P, w P ≠ 0 → extCard P = a + b + 1 :=
    fun _ ↦ ceDeriv_grade_pure c (fun _ ↦ extMul_grade (single_grade I) (single_grade J))
  have hsum : (∑ P : Fin 16, cotangentSc c I J P * cotangentSc c P L R) =
      (((-1 : ℤ) ^ (b + 1) : ℤ) : K) * ceDeriv c (extMul w (Pi.single L 1)) R := by
    have hrew : ∀ P : Fin 16, cotangentSc c I J P * cotangentSc c P L R =
        (((-1 : ℤ) ^ (b + 1) : ℤ) : K) *
          (w P * ceDeriv c (extMul (Pi.single P 1) (Pi.single L 1)) R) := fun P ↦ by
      rw [cotangentSc_def, cotangentSc_def]
      change (((-1 : ℤ) ^ a : ℤ) : K) * w P *
          ((((-1 : ℤ) ^ extCard P : ℤ) : K) *
            ceDeriv c (extMul (Pi.single P 1) (Pi.single L 1)) R) = _
      by_cases hP : w P = 0; · simp [hP]
      · rw [hw_grade P hP]
        have hs : (((-1 : ℤ) ^ a : ℤ) : K) * (((-1 : ℤ) ^ (a + b + 1) : ℤ) : K) =
            (((-1 : ℤ) ^ (b + 1) : ℤ) : K) := by
          rw [← Int.cast_mul, ← pow_add]; congr 1; exact neg_one_pow_mod2 (by omega)
        calc _ = (((-1 : ℤ) ^ a : ℤ) : K) * (((-1 : ℤ) ^ (a + b + 1) : ℤ) : K) *
                (w P * ceDeriv c (extMul (Pi.single P 1) (Pi.single L 1)) R) := by ring
          _ = _ := by rw [hs]
    simp_rw [hrew, ← Finset.mul_sum]; congr 1
    conv_rhs => rw [fin16_sum_single w]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [hsum, ceDeriv_extMul_pure c hw_grade]
  have hdw0 : ceDeriv c w = 0 := congrArg
    (fun f : (Fin 16 → K) →ₗ[K] (Fin 16 → K) ↦ f (extMul (Pi.single I 1) (Pi.single J 1)))
    (ceDeriv_comp_ceDeriv hc)
  rw [hdw0, map_zero, LinearMap.zero_apply, zero_add, Pi.smul_apply, zsmul_eq_mul, ← mul_assoc,
    ← Int.cast_mul, ← pow_add, neg_one_pow_mod2 (b := a) (by omega), ← zsmul_eq_mul,
    ← Pi.smul_apply]
  simp only [w, ceDeriv_extMul, map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply,
    smul_add, smul_smul, ← pow_add, show a + extCard I = 2 * a by omega,
    show (-1 : ℤ) ^ (2 * a) = 1 by rw [pow_mul]; norm_num, one_smul]

private lemma cotangentSc_jacobi {c : StructConst4 K} (hc : c.IsJacobi) (I J L R : Fin 16) :
    (∑ P, cotangentSc c I J P * cotangentSc c P L R) +
    (superSign (cotangentDeg I) (cotangentDeg J + cotangentDeg L) : K) *
      (∑ P, cotangentSc c J L P * cotangentSc c P I R) +
    (superSign (cotangentDeg L) (cotangentDeg I + cotangentDeg J) : K) *
      (∑ P, cotangentSc c L I P * cotangentSc c P J R) = 0 := by
  set a := extCard I; set b := extCard J; set d := extCard L
  set eI : Fin 16 → K := Pi.single I 1; set eJ : Fin 16 → K := Pi.single J 1
  set eL : Fin 16 → K := Pi.single L 1
  set dI := ceDeriv c eI; set dJ := ceDeriv c eJ; set dL := ceDeriv c eL
  have heI : ∀ P, eI P ≠ 0 → extCard P = a := single_grade I
  have heJ : ∀ P, eJ P ≠ 0 → extCard P = b := single_grade J
  have heL : ∀ P, eL P ≠ 0 → extCard P = d := single_grade L
  have hdI : ∀ P, dI P ≠ 0 → extCard P = a + 1 := fun _ ↦ ceDeriv_grade c
  have hdJ : ∀ P, dJ P ≠ 0 → extCard P = b + 1 := fun _ ↦ ceDeriv_grade c
  have hdL : ∀ P, dL P ≠ 0 → extCard P = d + 1 := fun _ ↦ ceDeriv_grade c
  have h1 : extMul (extMul dJ eL) dI =
      ((-1 : ℤ) ^ ((a + 1) * (b + d + 1))) • extMul (extMul dI dJ) eL := by
    rw [extMul_pure_comm hdI (fun _ ↦ extMul_grade hdJ heL), extMul_assoc]; congr 2; ring
  have h2 : extMul (extMul eJ dL) dI =
      ((-1 : ℤ) ^ ((a + 1) * (b + d + 1))) • extMul (extMul dI eJ) dL := by
    rw [extMul_pure_comm hdI (fun _ ↦ extMul_grade heJ hdL), extMul_assoc]; rfl
  have h3 : extMul (extMul dL eI) dJ =
      ((-1 : ℤ) ^ ((a + b + 1) * (d + 1))) • extMul (extMul eI dJ) dL := by
    rw [extMul_assoc, extMul_pure_comm (fun _ ↦ extMul_grade heI hdJ) hdL]; rfl
  have h4 : extMul (extMul eL dI) dJ =
      ((-1 : ℤ) ^ ((a + b + 2) * d)) • extMul (extMul dI dJ) eL := by
    rw [extMul_assoc, extMul_pure_comm (fun _ ↦ extMul_grade hdI hdJ) heL]; congr 2; ring
  rw [cotangentSc_iter hc I J L R, cotangentSc_iter hc J L I R, cotangentSc_iter hc L I J R]
  change (((-1 : ℤ) ^ a) • extMul (extMul dI eJ) dL + extMul (extMul eI dJ) dL) R +
      (superSign (cotangentDeg I) (cotangentDeg J + cotangentDeg L) : K) *
        (((-1 : ℤ) ^ b) • extMul (extMul dJ eL) dI + extMul (extMul eJ dL) dI) R +
      (superSign (cotangentDeg L) (cotangentDeg I + cotangentDeg J) : K) *
        (((-1 : ℤ) ^ d) • extMul (extMul dL eI) dJ + extMul (extMul eL dI) dJ) R = 0
  rw [h1, h2, h3, h4]
  simp only [cotangentDeg, superSign_cotangentDeg_add, Pi.add_apply, zsmul_eq_mul, Pi.mul_apply,
    Pi.pow_apply, Pi.neg_apply, Pi.one_apply, Int.cast_pow, Int.cast_neg, Int.cast_one]
  set X := extMul (extMul dI eJ) dL R
  set Y := extMul (extMul eI dJ) dL R
  set Z := extMul (extMul dI dJ) eL R
  have sX : (-1 : K) ^ a + (-1 : K) ^ ((a + 1) * (b + d)) * (-1 : K) ^ ((a + 1) * (b + d + 1)) =
      0 := by
    rw [← pow_add, neg_one_pow_mod2_cast (a := (a + 1) * (b + d) + (a + 1) * (b + d + 1))
      (b := a + 1) (by
        have h : (a + 1) * (b + d) + (a + 1) * (b + d + 1) =
            a + 1 + 2 * ((a + 1) * (b + d)) := by ring
        omega), pow_succ]; ring
  have sY : (1 : K) + (-1 : K) ^ ((d + 1) * (a + b)) *
      ((-1 : K) ^ d * (-1 : K) ^ ((a + b + 1) * (d + 1))) = 0 := by
    rw [← pow_add, ← pow_add,
      neg_one_pow_mod2_cast (a := (d + 1) * (a + b) + (d + (a + b + 1) * (d + 1))) (b := 1) (by
        have h : (d + 1) * (a + b) + (d + (a + b + 1) * (d + 1)) =
            1 + 2 * ((d + 1) * (a + b) + d) := by ring
        omega), pow_one]; ring
  have sZ : (-1 : K) ^ ((a + 1) * (b + d)) * ((-1 : K) ^ b * (-1 : K) ^ ((a + 1) * (b + d + 1))) +
      (-1 : K) ^ ((d + 1) * (a + b)) * (-1 : K) ^ ((a + b + 2) * d) = 0 := by
    rw [← pow_add, ← pow_add, ← pow_add,
      neg_one_pow_mod2_cast (a := (a + 1) * (b + d) + (b + (a + 1) * (b + d + 1)))
        (b := a + b + 1) (by
          have h : (a + 1) * (b + d) + (b + (a + 1) * (b + d + 1)) =
              a + b + 1 + 2 * ((a + 1) * (b + d)) := by ring
          omega),
      neg_one_pow_mod2_cast (a := (d + 1) * (a + b) + (a + b + 2) * d) (b := a + b) (by
        have h : (d + 1) * (a + b) + (a + b + 2) * d =
            a + b + 2 * ((a + b + 1) * d) := by ring
        omega), pow_succ]; ring
  linear_combination X * sX + Y * sY + Z * sZ

/-- The 16-dimensional cotangent-type `ℤ`-graded Lie superalgebra `⊕_{ℓ=0}^4 Λ^ℓ(g*)` attached
to a 4-dimensional Lie algebra with structure constants `c` (`engel-like-w3.tex`, Section 3). -/
def cotangentSuper (c : StructConst4 K) (hc : c.IsJacobi) : ZGradedLieSuper K 16 where
  deg := cotangentDeg
  sc := cotangentSc c
  sc_grade := cotangentSc_grade c
  sc_skew := cotangentSc_skew c
  sc_jacobi := cotangentSc_jacobi hc

@[simp] lemma cotangentSuper_deg (c : StructConst4 K) (hc : c.IsJacobi) (I : Fin 16) :
    (cotangentSuper c hc).deg I = cotangentDeg I := by
  unfold cotangentSuper; rfl

@[simp] lemma cotangentSuper_sc (c : StructConst4 K) (hc : c.IsJacobi) (I J L : Fin 16) :
    (cotangentSuper c hc).sc I J L = cotangentSc c I J L := by
  unfold cotangentSuper; rfl

end CotangentSuperalgebra

/-! ### Functoriality under Lie Algebra Isomorphisms -/

section Functoriality

variable {K : Type*} [Field K]

private def lie4EquivMat {c₁ c₂ : StructConst4 K} {hc₁ : c₁.IsJacobi} {hc₂ : c₂.IsJacobi}
    (e : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂) : Matrix (Fin 4) (Fin 4) K :=
  fun i j ↦ (e ⟨stdVec j⟩).val i

private lemma lie4EquivMat_mulVec {c₁ c₂ : StructConst4 K} {hc₁ : c₁.IsJacobi} {hc₂ : c₂.IsJacobi}
    (e : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂) (x : Fin 4 → K) :
    (lie4EquivMat e).mulVec x = (e ⟨x⟩).val := by
  have hx : (⟨x⟩ : Lie4 c₁ hc₁) = ∑ j : Fin 4, x j • (⟨stdVec j⟩ : Lie4 c₁ hc₁) := by
    ext i
    simp only [Lie4.val_add, Lie4.val_smul, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, stdVec_apply]
    fin_cases i <;> simp
  conv_rhs => rw [hx, map_sum]
  ext i
  simp only [Matrix.mulVec, dotProduct, lie4EquivMat, Fin.sum_univ_four, map_smul, Lie4.val_add,
    Lie4.val_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma lie4EquivMat_mul_symm {c₁ c₂ : StructConst4 K} {hc₁ : c₁.IsJacobi}
    {hc₂ : c₂.IsJacobi} (e : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂) :
    lie4EquivMat e * lie4EquivMat e.symm = 1 := by
  ext i j
  have h1 : (lie4EquivMat e * lie4EquivMat e.symm).mulVec (stdVec j) i =
      (lie4EquivMat e * lie4EquivMat e.symm) i j := by
    simp [Matrix.mulVec, dotProduct, stdVec_apply]
  rw [← h1, ← Matrix.mulVec_mulVec, lie4EquivMat_mulVec, lie4EquivMat_mulVec, e.apply_symm_apply]
  simp [Matrix.one_apply, stdVec_apply]

private lemma lie4EquivMat_symm_mul {c₁ c₂ : StructConst4 K} {hc₁ : c₁.IsJacobi}
    {hc₂ : c₂.IsJacobi} (e : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂) :
    lie4EquivMat e.symm * lie4EquivMat e = 1 := by
  simpa using lie4EquivMat_mul_symm e.symm

private lemma lie4EquivMat_bracket {c₁ c₂ : StructConst4 K} {hc₁ : c₁.IsJacobi}
    {hc₂ : c₂.IsJacobi} (e : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂) (x y : Fin 4 → K) :
    c₂.bracket ((lie4EquivMat e).mulVec x) ((lie4EquivMat e).mulVec y) =
      (lie4EquivMat e).mulVec (c₁.bracket x y) := by
  rw [lie4EquivMat_mulVec, lie4EquivMat_mulVec, lie4EquivMat_mulVec]
  exact (congrArg Lie4.val (e.map_lie ⟨x⟩ ⟨y⟩)).symm

private def cotangentSuperHomOfMat {c₁ c₂ : StructConst4 K} (hc₁ : c₁.IsJacobi)
    (hc₂ : c₂.IsJacobi) (M N : Matrix (Fin 4) (Fin 4) K)
    (hMN : M * N = 1) (hNM : N * M = 1)
    (hbr : ∀ x y : Fin 4 → K, c₂.bracket (M.mulVec x) (M.mulVec y) = M.mulVec (c₁.bracket x y)) :
    ZGradedLieSuperHom (cotangentSuper c₁ hc₁) (cotangentSuper c₂ hc₂) where
  mat I J := extLift Nᵀ (Pi.single I 1) J
  map_deg I J h := by simp only [cotangentSuper_deg, cotangentDeg, extLift_grade Nᵀ h]
  map_bracket I J L := by
    simp only [cotangentSuper_sc, cotangentSc_def]
    have hnat : ∀ a : Fin 16 → K, extLift Nᵀ (ceDeriv c₁ a) = ceDeriv c₂ (extLift Nᵀ a) :=
      fun a ↦ congrArg (fun f ↦ f a) (ceDeriv_natural hMN hNM hbr)
    have hlhs : (∑ P : Fin 16, (((-1 : ℤ) ^ extCard I : ℤ) : K) *
          ceDeriv c₁ (extMul (Pi.single I 1) (Pi.single J 1)) P *
          extLift Nᵀ (Pi.single P 1) L) =
        (((-1 : ℤ) ^ extCard I : ℤ) : K) *
          ceDeriv c₂ (extMul (extLift Nᵀ (Pi.single I 1)) (extLift Nᵀ (Pi.single J 1))) L := by
      simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
      rw [← extLift_extMul, ← hnat]
      conv_rhs => rw [fin16_sum_single (ceDeriv c₁ (extMul (Pi.single I 1) (Pi.single J 1)))]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hlhs]
    conv_lhs =>
      rw [fin16_sum_single (extLift Nᵀ (Pi.single I 1)),
        fin16_sum_single (extLift Nᵀ (Pi.single J 1))]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
    by_cases hA : extLift Nᵀ (Pi.single I 1) A = 0; · simp [hA]
    · rw [extLift_grade Nᵀ hA]; ring

private lemma extLift_mat_comp {A B : Matrix (Fin 4) (Fin 4) K} (hBA : B * A = 1) (I L : Fin 16) :
    (∑ J : Fin 16, extLift Bᵀ (Pi.single I 1) J * extLift Aᵀ (Pi.single J 1) L) =
      if I = L then 1 else 0 := by
  have hcomp : extLift Aᵀ (extLift Bᵀ (Pi.single I 1)) = Pi.single I 1 := by
    have hmul := congrArg (fun f ↦ f (Pi.single I (1 : K))) (extLift_mul (K := K) Aᵀ Bᵀ)
    simp only [LinearMap.comp_apply] at hmul
    rw [← hmul, ← Matrix.transpose_mul, hBA, Matrix.transpose_one, extLift_one, LinearMap.id_apply]
  have hsum : (∑ J : Fin 16, extLift Bᵀ (Pi.single I 1) J * extLift Aᵀ (Pi.single J 1) L) =
      extLift Aᵀ (extLift Bᵀ (Pi.single I 1)) L := by
    conv_rhs => rw [fin16_sum_single (extLift Bᵀ (Pi.single I 1))]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsum, hcomp, Pi.single_apply]
  by_cases h : I = L <;> simp [h, Ne.symm]

/-- Functorial isomorphism of cotangent-type `ℤ`-graded Lie superalgebras induced by a Lie algebra
isomorphism `e : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂`. -/
noncomputable def cotangentSuperEquiv {c₁ c₂ : StructConst4 K} {hc₁ : c₁.IsJacobi}
    {hc₂ : c₂.IsJacobi} (e : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂) :
    ZGradedLieSuperEquiv (cotangentSuper c₁ hc₁) (cotangentSuper c₂ hc₂) where
  toHom := cotangentSuperHomOfMat hc₁ hc₂ (lie4EquivMat e) (lie4EquivMat e.symm)
    (lie4EquivMat_mul_symm e) (lie4EquivMat_symm_mul e) (lie4EquivMat_bracket e)
  invHom := cotangentSuperHomOfMat hc₂ hc₁ (lie4EquivMat e.symm) (lie4EquivMat e)
    (lie4EquivMat_symm_mul e) (lie4EquivMat_mul_symm e) (lie4EquivMat_bracket e.symm)
  left_inv I L := by
    simp only [ZGradedLieSuperHom.comp_mat, ZGradedLieSuperHom.id_mat, cotangentSuperHomOfMat]
    exact extLift_mat_comp (lie4EquivMat_symm_mul e) I L
  right_inv I L := by
    simp only [ZGradedLieSuperHom.comp_mat, ZGradedLieSuperHom.id_mat, cotangentSuperHomOfMat]
    exact extLift_mat_comp (lie4EquivMat_mul_symm e) I L

/-- Cycle dimensions of the cotangent superalgebra are invariant under Lie algebra isomorphisms. -/
theorem cotangentSuper_kerDim_eq {c₁ c₂ : StructConst4 K} {hc₁ : c₁.IsJacobi}
    {hc₂ : c₂.IsJacobi} (e : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂) (h2 : (2 : K) ≠ 0)
    (m : ℕ) (w : ℤ) :
    kerDim (cotangentSuper c₁ hc₁) m w = kerDim (cotangentSuper c₂ hc₂) m w :=
  kerDim_eq_of_equiv (cotangentSuperEquiv e) h2 m w

/-- Betti numbers of the cotangent superalgebra are invariant under Lie algebra isomorphisms. -/
theorem cotangentSuper_betti_eq {c₁ c₂ : StructConst4 K} {hc₁ : c₁.IsJacobi}
    {hc₂ : c₂.IsJacobi} (e : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂) (h2 : (2 : K) ≠ 0)
    (m : ℕ) (w : ℤ) :
    betti (cotangentSuper c₁ hc₁) m w = betti (cotangentSuper c₂ hc₂) m w :=
  betti_eq_of_equiv (cotangentSuperEquiv e) h2 m w

end Functoriality

/-! ### General Section 3 Chain-Space and Homology Properties -/

section GeneralProperties

variable {K : Type*} [Field K]

private lemma cotangentDeg_le_neg_one (I : Fin 16) : cotangentDeg I ≤ -1 := by
  simp only [cotangentDeg]; omega

private lemma cotangentDeg_eq_neg_one_iff (I : Fin 16) : cotangentDeg I = -1 ↔ I = 0 := by
  fin_cases I <;> decide

private lemma cotangentSc_zero_zero (c : StructConst4 K) (L : Fin 16) :
    cotangentSc c 0 0 L = 0 := by
  rw [cotangentSc_def, ← extOne_def, extMul_one_left, ceDeriv_extOne, Pi.zero_apply, mul_zero]

private lemma cotangentDeg_zero : cotangentDeg 0 = -1 := rfl

private lemma shiftParity_neg_one : shiftParity (-1) = 0 := rfl

private def trivialNegOneSuper : ZGradedLieSuper K 1 where
  deg _ := -1
  sc _ _ _ := 0
  sc_grade _ _ _ h := (h rfl).elim
  sc_skew _ _ _ := by simp
  sc_jacobi _ _ _ _ := by simp

private def unitInclusionHom (c : StructConst4 K) (hc : c.IsJacobi) :
    ZGradedLieSuperHom (trivialNegOneSuper (K := K)) (cotangentSuper c hc) where
  mat _ J := if J = 0 then 1 else 0
  map_deg _ J h := by
    split_ifs at h with hJ
    · subst hJ; exact cotangentDeg_zero
    · exact (h rfl).elim
  map_bracket _ _ L := by simp [trivialNegOneSuper, cotangentSc_zero_zero]

/-- Whenever `w > -m`, the degree-`m` weight-`w` chain space of `cotangentSuper` vanishes. -/
theorem cotangentSuper_spaceDim_gt_neg (c : StructConst4 K) (hc : c.IsJacobi)
    {m : ℕ} {w : ℤ} (h : -(m : ℤ) < w) :
    spaceDim (cotangentSuper c hc) m w = 0 := by
  rw [spaceDim_eq_card]
  have hEmpty : IsEmpty (SuperWord (cotangentSuper c hc).deg m w) := ⟨fun u ↦ by
    have hle : ∑ r : Fin m, (cotangentSuper c hc).deg (u.1 r) ≤ ∑ _r : Fin m, (-1 : ℤ) :=
      Finset.sum_le_sum fun r _ ↦ by rw [cotangentSuper_deg]; exact cotangentDeg_le_neg_one (u.1 r)
    rw [u.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle; omega⟩
  exact @Fintype.card_eq_zero _ _ hEmpty

/-- For non-negative primary weight `w ≥ 0` and chain degree `m ≥ 1`, the chain space of
`cotangentSuper` is empty (`engel-like-w3.tex:871-872`). -/
theorem cotangentSuper_spaceDim_nonneg (c : StructConst4 K) (hc : c.IsJacobi)
    {m : ℕ} {w : ℤ} (hm : 1 ≤ m) (hw : 0 ≤ w) :
    spaceDim (cotangentSuper c hc) m w = 0 :=
  cotangentSuper_spaceDim_gt_neg c hc (by omega)

/-- Top-degree properties in negative weight `-k` (`k ≥ 1`, `engel-like-w3.tex:872-875`):
`dim C_k^{[-k]} = 1`, `dim C_{k+1}^{[-k]} = 0`, `dim Z_k^{[-k]} = 1`, and `b_{k,-k} = 1`,
generated by the unique cycle `1 ∧ ⋯ ∧ 1`. -/
theorem cotangentSuper_spaceDim_neg_top (c : StructConst4 K) (hc : c.IsJacobi) (h2 : (2 : K) ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    spaceDim (cotangentSuper c hc) k (-(k : ℤ)) = 1 ∧
    spaceDim (cotangentSuper c hc) (k + 1) (-(k : ℤ)) = 0 ∧
    kerDim (cotangentSuper c hc) k (-(k : ℤ)) = 1 ∧
    betti (cotangentSuper c hc) k (-(k : ℤ)) = 1 := by
  let u0 : SuperWord (cotangentSuper c hc).deg k (-(k : ℤ)) :=
    ⟨fun _ ↦ 0,
      ⟨⟨fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ by
          rw [cotangentSuper_deg, cotangentDeg_zero]; exact shiftParity_neg_one⟩,
       by simp [cotangentDeg_zero]⟩⟩
  have huniq : ∀ u : SuperWord (cotangentSuper c hc).deg k (-(k : ℤ)), u = u0 := fun u ↦ by
    apply Subtype.ext; funext r
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin k)),
        ((-1 : ℤ) - (cotangentSuper c hc).deg (u.1 i)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, u.2.2]; omega
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        0 ≤ (-1 : ℤ) - (cotangentSuper c hc).deg (u.1 i) := fun i _ ↦ by
      rw [cotangentSuper_deg]; have := cotangentDeg_le_neg_one (u.1 i); omega
    have hr0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum r (Finset.mem_univ r)
    exact (cotangentDeg_eq_neg_one_iff (u.1 r)).mp (by rw [← cotangentSuper_deg c hc]; omega)
  have hsp : spaceDim (cotangentSuper c hc) k (-(k : ℤ)) = 1 := by
    rw [spaceDim_eq_card, Fintype.card_eq_one_iff]; exact ⟨u0, huniq⟩
  have hsp_next : spaceDim (cotangentSuper c hc) (k + 1) (-(k : ℤ)) = 0 :=
    cotangentSuper_spaceDim_gt_neg c hc (by omega)
  have hker : kerDim (cotangentSuper c hc) k (-(k : ℤ)) = 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [kerDim_succ]
    let v0 : SuperWord (trivialNegOneSuper (K := K)).deg (m + 1) (-((m + 1 : ℕ) : ℤ)) :=
      ⟨fun _ ↦ 0,
        ⟨⟨fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ shiftParity_neg_one⟩,
         by simp [trivialNegOneSuper]⟩⟩
    have hmap_v0 : mapChain (unitInclusionHom c hc) (m + 1) (-((m + 1 : ℕ) : ℤ))
        (Pi.single v0 1) = Pi.single u0 1 := by
      rw [mapChain_apply_single, mapTuple_def,
        Finset.sum_eq_single (fun _ : Fin (m + 1) ↦ (0 : Fin 16))]
      · split_ifs with hww
        · simp only [unitInclusionHom, ↓reduceIte, Finset.prod_const_one, one_smul]
          exact wordEval_superWord (cotangentSuper c hc) u0
        · exact (hww u0.2.2).elim
      · intro w _ hwne
        split_ifs with hww
        · obtain ⟨r, hr⟩ : ∃ r : Fin (m + 1), w r ≠ 0 := by
            by_contra hall; push Not at hall; exact hwne (funext hall)
          rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [unitInclusionHom, hr]), zero_smul]
        · rfl
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hbd_triv : boundary (trivialNegOneSuper (K := K)) m (-((m + 1 : ℕ) : ℤ))
        (Pi.single v0 1) = 0 := by
      ext z; exfalso; have hz := z.2.2
      simp only [trivialNegOneSuper, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hz; omega
    have hnat := congrArg (fun f ↦ f (Pi.single v0 1))
      (mapChain_comp_boundary (unitInclusionHom c hc) h2 m (-((m + 1 : ℕ) : ℤ)))
    simp only [LinearMap.comp_apply, hbd_triv, map_zero, hmap_v0] at hnat
    have hbd0 : boundary (cotangentSuper c hc) m (-((m + 1 : ℕ) : ℤ)) = 0 :=
      LinearMap.ext fun x ↦ by
        rw [show x = x u0 • Pi.single u0 1 by ext v; rw [huniq v]; simp,
          map_smul, ← hnat, smul_zero, LinearMap.zero_apply]
    rw [hbd0, LinearMap.ker_zero, finrank_top, ← spaceDim_def, hsp]
  exact ⟨hsp, hsp_next, hker, by rw [betti_eq_sub_kerDim, hker, hsp_next]; omega⟩

end GeneralProperties

/-! ### Exact `spaceDim` Tables for Weights `-5`, `-6`, `-7` and Table 2 Refutation -/

section SpaceDimTables

variable {K : Type*} [Field K]

private def cotPosDeg (I : Fin 16) : ℕ := extCard I + 1

private lemma length_le_sum_cotPosDeg : ∀ l : List (Fin 16), l.length ≤ (l.map cotPosDeg).sum
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [List.length_cons, List.map_cons, List.sum_cons, cotPosDeg]
    have := length_le_sum_cotPosDeg xs; omega

private def isValidCotList : List (Fin 16) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest =>
      a ≤ b ∧ (a = b → shiftParity (cotangentDeg a) = 0) ∧ isValidCotList (b :: rest)

private lemma isValidCotList_cons_iff (I : Fin 16) (t : List (Fin 16)) :
    isValidCotList (I :: t) ↔
      (∀ x ∈ t, (if shiftParity (cotangentDeg I) = 1 then I.1 + 1 else I.1) ≤ x.1) ∧
      isValidCotList t := by
  cases t with
  | nil => simp [isValidCotList]
  | cons J rest =>
    have hmon : ∀ (L : List (Fin 16)) (a : Fin 16),
        isValidCotList (a :: L) → ∀ x ∈ L, a.1 ≤ x.1 := by
      intro L; induction L with
      | nil => intro _ _ _ hx; simp at hx
      | cons b L' ih =>
        intro a h x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact h.1
        · exact le_trans h.1 (ih b h.2.2 x hx')
    constructor
    · intro h
      refine ⟨fun x hx ↦ ?_, h.2.2⟩
      have hJx : J.1 ≤ x.1 := by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_rfl
        · exact hmon rest J h.2.2 x hx'
      split_ifs with hpar
      · have hne : I ≠ J := fun heq ↦ by have := h.2.1 heq; omega
        have hlt : I.1 < J.1 := lt_of_le_of_ne h.1 (Fin.val_ne_of_ne hne); omega
      · exact le_trans h.1 hJx
    · rintro ⟨hall, hrest⟩
      have hIJ := hall J (List.mem_cons_self ..)
      refine ⟨by change I.1 ≤ J.1; split_ifs at hIJ <;> omega, fun heq ↦ ?_, hrest⟩
      have hlt := shiftParity_lt_two (cotangentDeg I)
      split_ifs at hIJ with hpar
      · have : I.1 = J.1 := congrArg Fin.val heq; omega
      · omega

private def validCotLists : (m : ℕ) → (W : ℕ) → (lb : ℕ) → List (List (Fin 16))
  | 0, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | m + 1, W, lb =>
    if W < m + 1 then []
    else
      ((List.finRange 16).filter fun I ↦ decide (lb ≤ I.1 ∧ cotPosDeg I ≤ W)).flatMap fun I ↦
        let nextLb := if shiftParity (cotangentDeg I) = 1 then I.1 + 1 else I.1
        (validCotLists m (W - cotPosDeg I) nextLb).map (I :: ·)

private lemma mem_validCotLists_iff : ∀ (m W lb : ℕ) (l : List (Fin 16)),
    l ∈ validCotLists m W lb ↔
      l.length = m ∧ (∀ x ∈ l, lb ≤ x.1) ∧ isValidCotList l ∧ (l.map cotPosDeg).sum = W
  | 0, 0, _, l => by cases l <;> simp [validCotLists, isValidCotList]
  | 0, W + 1, _, l => by cases l <;> simp [validCotLists]
  | m + 1, W, lb, l => by
    unfold validCotLists; split_ifs with hlt
    · simp only [List.not_mem_nil, false_iff, not_and]
      intro hlen _ _ hsum; have := length_le_sum_cotPosDeg l; omega
    · cases l with
      | nil => simp
      | cons I t =>
        simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, List.mem_map, List.cons.injEq, List.length_cons,
          Nat.add_right_cancel_iff, List.mem_cons, forall_eq_or_imp, isValidCotList_cons_iff,
          List.map_cons, List.sum_cons]
        constructor
        · rintro ⟨I', ⟨hI'lb, hI'W⟩, t', ht', rfl, rfl⟩
          rw [mem_validCotLists_iff m (W - cotPosDeg I') _ t'] at ht'
          rcases ht' with ⟨hlen, hlb, hval, hsum⟩
          refine ⟨hlen, ⟨hI'lb, fun x hx ↦ ?_⟩, ⟨hlb, hval⟩, by omega⟩
          have hx' := hlb x hx; split_ifs at hx' <;> omega
        · rintro ⟨hlen, ⟨hIlb, _⟩, ⟨hnext, hval⟩, hsum⟩
          refine ⟨I, ⟨hIlb, by omega⟩, t, ?_, rfl, rfl⟩
          rw [mem_validCotLists_iff m (W - cotPosDeg I) _ t]; exact ⟨hlen, hnext, hval, by omega⟩

private lemma validCotLists_nodup : ∀ (m W lb : ℕ), (validCotLists m W lb).Nodup
  | 0, 0, _ => List.nodup_singleton []
  | 0, _ + 1, _ => List.nodup_nil
  | m + 1, W, lb => by
    unfold validCotLists; split_ifs with hlt
    · exact List.nodup_nil
    · refine List.nodup_flatMap.mpr ⟨fun I _ ↦ (validCotLists_nodup m (W - cotPosDeg I) _).map
        List.cons_injective, ((List.nodup_finRange 16).filter _).imp_of_mem fun {I J} _ _ hne l
          hlI hlJ ↦ ?_⟩
      simp only [List.mem_map] at hlI hlJ
      rcases hlI with ⟨_, _, rfl⟩; rcases hlJ with ⟨_, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

private lemma isValidWord_iff_isValidCotList {m : ℕ} (u : Fin m → Fin 16) :
    IsValidWord cotangentDeg u ↔ isValidCotList (List.ofFn u) := by
  induction m with
  | zero => exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩⟩
  | succ m ih =>
    rw [List.ofFn_succ, isValidCotList_cons_iff, ← ih (fun i ↦ u i.succ)]
    constructor
    · rintro ⟨hmon, hrep⟩
      refine ⟨fun x hx ↦ ?_, fun a b hab ↦ hmon a.succ b.succ (Fin.succ_lt_succ_iff.mpr hab),
        fun a b hab heq ↦ hrep a.succ b.succ (Fin.succ_lt_succ_iff.mpr hab) heq⟩
      rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
      have hle : (u 0).1 ≤ (u i.succ).1 := hmon 0 i.succ (Fin.succ_pos i)
      split_ifs with hpar
      · have hne : u 0 ≠ u i.succ := fun heq ↦ by
          have := hrep 0 i.succ (Fin.succ_pos i) heq; omega
        have hlt : (u 0).1 < (u i.succ).1 := lt_of_le_of_ne hle (Fin.val_ne_of_ne hne); omega
      · exact hle
    · rintro ⟨hhead, hmon, hrep⟩
      refine ⟨fun a b hab ↦ ?_, fun a b hab heq ↦ ?_⟩
      · refine Fin.cases ?_ (fun a' ↦ Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _))
          (fun b' h ↦ hmon a' b' (Fin.succ_lt_succ_iff.mp h)) b) a hab
        intro hb; obtain ⟨b', rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Fin.ne_of_gt hb)
        have h := hhead (u b'.succ) (List.mem_ofFn.mpr ⟨b', rfl⟩)
        change (u 0).1 ≤ (u b'.succ).1; split_ifs at h <;> omega
      · refine Fin.cases ?_ (fun a' ↦ Fin.cases (fun h _ ↦ absurd h (Fin.not_lt_zero _))
          (fun b' h he ↦ hrep a' b' (Fin.succ_lt_succ_iff.mp h) he) b) a hab heq
        intro hb he; obtain ⟨b', rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Fin.ne_of_gt hb)
        have h := hhead (u b'.succ) (List.mem_ofFn.mpr ⟨b', rfl⟩)
        have hlt := shiftParity_lt_two (cotangentDeg (u 0))
        split_ifs at h with hpar
        · have : (u 0).1 = (u b'.succ).1 := congrArg Fin.val he; omega
        · omega

private lemma sum_cotangentDeg_iff {m W : ℕ} (u : Fin m → Fin 16) :
    (∑ r : Fin m, cotangentDeg (u r) = -(W : ℤ)) ↔ ((List.ofFn u).map cotPosDeg).sum = W := by
  rw [show ((List.ofFn u).map cotPosDeg).sum = ∑ r : Fin m, cotPosDeg (u r) by
    rw [List.map_ofFn, List.sum_ofFn]; rfl]
  simp_rw [show ∀ I : Fin 16, cotangentDeg I = -(cotPosDeg I : ℤ) from fun I ↦ by
    simp only [cotangentDeg, cotPosDeg]; omega, Finset.sum_neg_distrib, neg_inj, ← Nat.cast_sum,
    Nat.cast_inj]

private lemma cotangentSuper_spaceDim_neg_eq (c : StructConst4 K) (hc : c.IsJacobi) (m W : ℕ) :
    spaceDim (cotangentSuper c hc) m (-(W : ℤ)) = (validCotLists m W 0).length := by
  rw [spaceDim_eq_card]
  let e : SuperWord (cotangentSuper c hc).deg m (-(W : ℤ)) ≃
      { l : List (Fin 16) // l ∈ validCotLists m W 0 } :=
    { toFun := fun u ↦ ⟨List.ofFn u.1, (mem_validCotLists_iff m W 0 _).mpr
        ⟨List.length_ofFn, fun _ _ ↦ Nat.zero_le _,
          (isValidWord_iff_isValidCotList u.1).mp u.2.1,
          (sum_cotangentDeg_iff u.1).mp u.2.2⟩⟩
      invFun := fun l ↦
        have hl := (mem_validCotLists_iff m W 0 l.1).mp l.2
        ⟨fun r ↦ l.1.get (r.cast hl.1.symm), by
          have hof : List.ofFn (fun r : Fin m ↦ l.1.get (r.cast hl.1.symm)) = l.1 :=
            List.ext_get (by simp [hl.1]) fun _ _ _ ↦ by simp
          exact ⟨(isValidWord_iff_isValidCotList _).mpr (hof.symm ▸ hl.2.2.1),
            (sum_cotangentDeg_iff _).mpr (hof.symm ▸ hl.2.2.2)⟩⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
      right_inv := fun l ↦ Subtype.ext (List.ext_get
        (by simp [((mem_validCotLists_iff m W 0 l.1).mp l.2).1]) fun _ _ _ ↦ by simp) }
  rw [Fintype.card_congr e,
    show Fintype.card { l : List (Fin 16) // l ∈ validCotLists m W 0 } =
        (validCotLists m W 0).toFinset.card by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ List.mem_toFinset.symm),
    List.toFinset_card_of_nodup (validCotLists_nodup m W 0)]

/-- Exact chain-space dimensions for `cotangentSuper` at weight `-5` (`engel-like-w3.tex:880-885`,
`DualEngel-wt5k0.pdf`): `m = 0..6` gives `0, 1, 28, 12, 4, 1, 0`. -/
theorem cotangentSuper_spaceDim_wtNeg5 (c : StructConst4 K) (hc : c.IsJacobi) :
    spaceDim (cotangentSuper c hc) 0 (-5) = 0 ∧ spaceDim (cotangentSuper c hc) 1 (-5) = 1 ∧
    spaceDim (cotangentSuper c hc) 2 (-5) = 28 ∧ spaceDim (cotangentSuper c hc) 3 (-5) = 12 ∧
    spaceDim (cotangentSuper c hc) 4 (-5) = 4 ∧ spaceDim (cotangentSuper c hc) 5 (-5) = 1 ∧
    spaceDim (cotangentSuper c hc) 6 (-5) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (cotangentSuper_spaceDim_neg_eq c hc _ 5).trans (by decide)

/-- Exact chain-space dimensions for `cotangentSuper` at weight `-6` (Table 2,
`engel-like-w3.tex:1118-1123`): `m = 0..7` gives `0, 0, 38, 32, 12, 4, 1, 0`. -/
theorem cotangentSuper_spaceDim_wtNeg6 (c : StructConst4 K) (hc : c.IsJacobi) :
    spaceDim (cotangentSuper c hc) 0 (-6) = 0 ∧ spaceDim (cotangentSuper c hc) 1 (-6) = 0 ∧
    spaceDim (cotangentSuper c hc) 2 (-6) = 38 ∧ spaceDim (cotangentSuper c hc) 3 (-6) = 32 ∧
    spaceDim (cotangentSuper c hc) 4 (-6) = 12 ∧ spaceDim (cotangentSuper c hc) 5 (-6) = 4 ∧
    spaceDim (cotangentSuper c hc) 6 (-6) = 1 ∧ spaceDim (cotangentSuper c hc) 7 (-6) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (cotangentSuper_spaceDim_neg_eq c hc _ 6).trans (by decide)

/-- Exact chain-space dimensions for `cotangentSuper` at weight `-7` (corrected Table 2,
`engel-like-w3.tex:1126-1130`): `m = 0..8` gives `0, 0, 28, 74, 32, 12, 4, 1, 0`. -/
theorem cotangentSuper_spaceDim_wtNeg7 (c : StructConst4 K) (hc : c.IsJacobi) :
    spaceDim (cotangentSuper c hc) 0 (-7) = 0 ∧ spaceDim (cotangentSuper c hc) 1 (-7) = 0 ∧
    spaceDim (cotangentSuper c hc) 2 (-7) = 28 ∧ spaceDim (cotangentSuper c hc) 3 (-7) = 74 ∧
    spaceDim (cotangentSuper c hc) 4 (-7) = 32 ∧ spaceDim (cotangentSuper c hc) 5 (-7) = 12 ∧
    spaceDim (cotangentSuper c hc) 6 (-7) = 4 ∧ spaceDim (cotangentSuper c hc) 7 (-7) = 1 ∧
    spaceDim (cotangentSuper c hc) 8 (-7) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (cotangentSuper_spaceDim_neg_eq c hc _ 7).trans (by decide)

/-- Refutation of the printed `SpaD = 76` entry at weight `-7`, `m = 3` in Table 2
(`engel-like-w3.tex:1129`): the true chain-space dimension is `74` (giving Euler characteristic
`-23`, matching all Betti rows in Table 2). -/
theorem table2_wt7_spaceDim3_printed_false (c : StructConst4 K) (hc : c.IsJacobi) :
    spaceDim (cotangentSuper c hc) 3 (-7) ≠ 76 := by
  rw [(cotangentSuper_spaceDim_wtNeg7 c hc).2.2.2.1]; decide

/-- Weight-`-5` Euler characteristic of `cotangentSuper` is `18`. -/
theorem cotangentSuper_euler_wtNeg5 (c : StructConst4 K) (hc : c.IsJacobi) (h2 : (2 : K) ≠ 0) :
    ∑ m ∈ Finset.range 6, ((-1 : ℤ) ^ m) * (betti (cotangentSuper c hc) m (-5) : ℤ) = 18 := by
  have h := cotangentSuper_spaceDim_wtNeg5 c hc
  rw [euler_eq_alternating_spaceDim _ h2 (-5) 5 h.2.2.2.2.2.2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, h.1, h.2.1, h.2.2.1,
    h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1]; norm_num

/-- Weight-`-6` Euler characteristic of `cotangentSuper` is `15`. -/
theorem cotangentSuper_euler_wtNeg6 (c : StructConst4 K) (hc : c.IsJacobi) (h2 : (2 : K) ≠ 0) :
    ∑ m ∈ Finset.range 7, ((-1 : ℤ) ^ m) * (betti (cotangentSuper c hc) m (-6) : ℤ) = 15 := by
  have h := cotangentSuper_spaceDim_wtNeg6 c hc
  rw [euler_eq_alternating_spaceDim _ h2 (-6) 6 h.2.2.2.2.2.2.2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, h.1, h.2.1, h.2.2.1,
    h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1]; norm_num

/-- Weight-`-7` Euler characteristic of `cotangentSuper` is `-23`. -/
theorem cotangentSuper_euler_wtNeg7 (c : StructConst4 K) (hc : c.IsJacobi) (h2 : (2 : K) ≠ 0) :
    ∑ m ∈ Finset.range 8, ((-1 : ℤ) ^ m) * (betti (cotangentSuper c hc) m (-7) : ℤ) = -23 := by
  have h := cotangentSuper_spaceDim_wtNeg7 c hc
  rw [euler_eq_alternating_spaceDim _ h2 (-7) 7 h.2.2.2.2.2.2.2.2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, h.1, h.2.1, h.2.2.1,
    h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1]; norm_num

end SpaceDimTables

/-! ### Explicit `dz₁ .. dz₄` Formulas for the Six Families -/

section ExplicitCoboundaries

variable {K : Type*} [Field K]

local notation "ζ[" i "," j "]" =>
  extMul (Pi.single (extSingleton i) (1 : K)) (Pi.single (extSingleton j) 1)

private lemma ceDerivOne_expand (c : StructConst4 K) (k : Fin 4) :
    ceDerivOne c k =
      (-c.c12 k) • ζ[0, 1] + (-c.c13 k) • ζ[0, 2] + (-c.c14 k) • ζ[0, 3] +
      (-c.c23 k) • ζ[1, 2] + (-c.c24 k) • ζ[1, 3] + (-c.c34 k) • ζ[2, 3] := by
  have hlt : ∀ f : Fin 4 → Fin 4 → (Fin 16 → K),
      (∑ i : Fin 4, ∑ j : Fin 4, if i < j then f i j else 0) =
        f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3 := fun f ↦ by
    simp only [Fin.sum_univ_four, Fin.lt_def]; norm_num; abel
  have hbr : c.basisBracket 0 1 = c.c12 ∧ c.basisBracket 0 2 = c.c13 ∧
      c.basisBracket 0 3 = c.c14 ∧ c.basisBracket 1 2 = c.c23 ∧
      c.basisBracket 1 3 = c.c24 ∧ c.basisBracket 2 3 = c.c34 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ceDerivOne_def, hlt, hbr.1, hbr.2.1, hbr.2.2.1, hbr.2.2.2.1, hbr.2.2.2.2.1, hbr.2.2.2.2.2]
  simp only [neg_add, neg_smul]

/-- Explicit Chevalley–Eilenberg coboundary `dz₁ .. dz₄` for Type 1 (`DualEngel-wt5kk1.pdf`). -/
theorem ceDerivOne_type1 (c143 c144 c234 c244 : K) :
    ceDerivOne (type1Struct c143 c144 c234 c244) 0 = 0 ∧
    ceDerivOne (type1Struct c143 c144 c234 c244) 1 = 0 ∧
    ceDerivOne (type1Struct c143 c144 c234 c244) 2 =
      (-1 : K) • ζ[0, 1] + (-c143) • ζ[0, 3] +
        (c144 * c234 - c244) • ζ[1, 2] + (-(c143 * c234)) • ζ[1, 3] ∧
    ceDerivOne (type1Struct c143 c144 c234 c244) 3 =
      (-1 : K) • ζ[0, 2] + (-c144) • ζ[0, 3] +
        (-c234) • ζ[1, 2] + (-c244) • ζ[1, 3] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [ceDerivOne_expand]
    simp only [type1Struct_c12, type1Struct_c13, type1Struct_c14, type1Struct_c23,
      type1Struct_c24, type1Struct_c34, stdVec_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.head_cons, neg_zero, zero_smul, add_zero, zero_add]
  rw [show -(-c144 * c234 + c244) = c144 * c234 - c244 by ring]

/-- Explicit Chevalley–Eilenberg coboundary `dz₁ .. dz₄` for Type 3 (`DualEngel-wt5kk3.pdf`). -/
theorem ceDerivOne_type3 (c142 c143 c144 c244 : K) :
    ceDerivOne (type3Struct c142 c143 c144 c244) 0 =
      (c142 * c244 / c144) • ζ[0, 3] + (c142 * c244 ^ 2 / c144 ^ 2) • ζ[1, 3] ∧
    ceDerivOne (type3Struct c142 c143 c144 c244) 1 =
      (-c142) • ζ[0, 3] + (-(c142 * c244 / c144)) • ζ[1, 3] ∧
    ceDerivOne (type3Struct c142 c143 c144 c244) 2 =
      (-1 : K) • ζ[0, 1] + (-c143) • ζ[0, 3] + (-(c143 * c244 / c144)) • ζ[1, 3] ∧
    ceDerivOne (type3Struct c142 c143 c144 c244) 3 =
      (-1 : K) • ζ[0, 2] + (-c144) • ζ[0, 3] +
        (-(c244 / c144)) • ζ[1, 2] + (-c244) • ζ[1, 3] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [ceDerivOne_expand]
    simp only [type3Struct_c12, type3Struct_c13, type3Struct_c14, type3Struct_c23,
      type3Struct_c24, type3Struct_c34, stdVec_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.head_cons, neg_zero, zero_smul, add_zero, zero_add]
  rw [show -(-c142 * c244 / c144) = c142 * c244 / c144 by ring,
    show -(-c142 * c244 ^ 2 / c144 ^ 2) = c142 * c244 ^ 2 / c144 ^ 2 by ring]

/-- Explicit Chevalley–Eilenberg coboundary `dz₁ .. dz₄` for Type 4 (`DualEngel-wt5kk4.pdf`). -/
theorem ceDerivOne_type4 (c231 c234 c244 : K) :
    ceDerivOne (type4Struct c231 c234 c244) 0 = (-c231) • ζ[1, 2] ∧
    ceDerivOne (type4Struct c231 c234 c244) 1 = 0 ∧
    ceDerivOne (type4Struct c231 c234 c244) 2 = (-1 : K) • ζ[0, 1] + (-c244) • ζ[1, 2] ∧
    ceDerivOne (type4Struct c231 c234 c244) 3 =
      (-1 : K) • ζ[0, 2] + (-c234) • ζ[1, 2] + (-c244) • ζ[1, 3] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [ceDerivOne_expand]
    simp only [type4Struct_c12, type4Struct_c13, type4Struct_c14, type4Struct_c23,
      type4Struct_c24, type4Struct_c34, stdVec_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.head_cons, neg_zero, zero_smul, add_zero, zero_add]

/-- Explicit Chevalley–Eilenberg coboundary `dz₁ .. dz₄` for Type 5 (`DualEngel-wt5kk5.pdf`). -/
theorem ceDerivOne_type5 (c142 c143 c234 : K) :
    ceDerivOne (type5Struct c142 c143 c234) 0 =
      (c142 * c234) • ζ[0, 3] + (c142 * c234 ^ 2) • ζ[1, 3] ∧
    ceDerivOne (type5Struct c142 c143 c234) 1 =
      (-c142) • ζ[0, 3] + (-(c142 * c234)) • ζ[1, 3] ∧
    ceDerivOne (type5Struct c142 c143 c234) 2 =
      (-1 : K) • ζ[0, 1] + (-c143) • ζ[0, 3] + (-(c143 * c234)) • ζ[1, 3] ∧
    ceDerivOne (type5Struct c142 c143 c234) 3 =
      (-1 : K) • ζ[0, 2] + (-c234) • ζ[1, 2] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [ceDerivOne_expand]
    simp only [type5Struct_c12, type5Struct_c13, type5Struct_c14, type5Struct_c23,
      type5Struct_c24, type5Struct_c34, stdVec_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.head_cons, neg_zero, zero_smul, add_zero, zero_add]
  rw [show -(-c142 * c234) = c142 * c234 by ring,
    show -(-c142 * c234 ^ 2) = c142 * c234 ^ 2 by ring]

/-- Explicit Chevalley–Eilenberg coboundary `dz₁ .. dz₄` for Type 6 (`DualEngel-wt5kk6.pdf`). -/
theorem ceDerivOne_type6 (c143 c231 c234 c344 : K) :
    ceDerivOne (type6Struct c143 c231 c234 c344) 0 =
      (-c231) • ζ[1, 2] + (c143 * c231) • ζ[2, 3] ∧
    ceDerivOne (type6Struct c143 c231 c234 c344) 1 =
      (-c344) • ζ[1, 2] + (c143 * c344) • ζ[2, 3] ∧
    ceDerivOne (type6Struct c143 c231 c234 c344) 2 =
      (-1 : K) • ζ[0, 1] + (-c143) • ζ[0, 3] + (-(c143 * c234 + c344)) • ζ[1, 3] ∧
    ceDerivOne (type6Struct c143 c231 c234 c344) 3 =
      (-1 : K) • ζ[0, 2] + (-c234) • ζ[1, 2] + (-c344) • ζ[2, 3] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [ceDerivOne_expand]
    simp only [type6Struct_c12, type6Struct_c13, type6Struct_c14, type6Struct_c23,
      type6Struct_c24, type6Struct_c34, stdVec_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.head_cons, neg_zero, zero_smul, add_zero, zero_add]
  · rw [show -(-c143 * c231) = c143 * c231 by ring]
  · rw [show -(-c143 * c344) = c143 * c344 by ring]

end ExplicitCoboundaries

end Papers.arxiv_2212_14495
