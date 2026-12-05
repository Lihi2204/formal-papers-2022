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
public import Papers.arxiv_2212_14495.IsomorphismClassification
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Extended Superalgebra `⊕_{ℓ=0}^4 Λ^ℓ g* ⊕ g`, Functoriality, and Table 3 Refutation

Constructs the 20-dimensional `ℤ`-graded Lie superalgebra `extendedSuper c hc` (`ZGradedLieSuper`)
associated to any 4-dimensional Lie algebra `Lie4 c hc` (`engel-like-w3.tex`, Section 4), proves its
functoriality under Lie algebra isomorphisms (`extendedSuperEquiv`, `extendedSuper_kerDim_eq`,
`extendedSuper_betti_eq`), computes the exact Table 3 chain-space dimensions in weights `-2` and
`-3` (`extendedSuper_spaceDim_wtNeg2`, `extendedSuper_spaceDim_wtNeg3`), and establishes the
refutation of the Table 3 `wt = -3` Type 2 vs. Type 4 distinction
(`extendedSuper_type2_kerDim_eq_type4`, `extendedSuper_type2_betti_eq_type4`,
`table3_wt3_type2_vs_type4_impossible`). All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_14495

open Matrix

/-! ### Index Partition and Structure Constants on `Fin 20` -/

section ExtendedSuperDef
variable {K : Type*} [Field K]

/-- Embedding of the 4 vector basis indices `g` into `Fin 20` (`0..3`). -/
@[expose] def vecIdx (p : Fin 4) : Fin 20 := ⟨p.1, by omega⟩
/-- Embedding of the 16 exterior-form basis indices `Λ• g*` into `Fin 20` (`4..19`). -/
@[expose] def formIdx (I : Fin 16) : Fin 20 := ⟨I.1 + 4, by omega⟩
/-- Degree `-(extCard I + 1)` of a basis `ℓ`-form `e_I ∈ Λ^ℓ g*`. -/
@[expose] def formDeg (I : Fin 16) : ℤ := -((extCard I : ℤ) + 1)
/-- `ℤ`-grading on `Fin 20`: degree `0` on `g` and degree `-(extCard I + 1)` on `Λ• g*`. -/
@[expose] def extendedDeg (i : Fin 20) : ℤ :=
  if h : i.1 < 4 then 0 else formDeg ⟨i.1 - 4, by omega⟩

@[simp] lemma extendedDeg_vecIdx (p : Fin 4) : extendedDeg (vecIdx p) = 0 := by
  simp [extendedDeg, vecIdx, p.2]
@[simp] lemma extendedDeg_formIdx (I : Fin 16) :
    extendedDeg (formIdx I) = -((extCard I : ℤ) + 1) := by simp [extendedDeg, formIdx, formDeg]

private lemma fin20_eq (i : Fin 20) :
    (∃ p : Fin 4, i = vecIdx p) ∨ (∃ I : Fin 16, i = formIdx I) :=
  if h : i.1 < 4 then Or.inl ⟨⟨i.1, h⟩, Fin.ext rfl⟩
  else Or.inr ⟨⟨i.1 - 4, by omega⟩, Fin.ext (by dsimp [formIdx]; omega)⟩
private def sumEquivFin20 : (Fin 4 ⊕ Fin 16) ≃ Fin 20 where
  toFun := Sum.elim vecIdx formIdx
  invFun i := if h : i.1 < 4 then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - 4, by omega⟩
  left_inv s := by cases s with | inl p => simp [vecIdx, p.2] | inr I => simp [formIdx]
  right_inv i := by ext; by_cases h : i.1 < 4 <;> simp [vecIdx, formIdx, h]; omega
private lemma sum_fin20 {M : Type*} [AddCommMonoid M] (f : Fin 20 → M) :
    (∑ i : Fin 20, f i) = (∑ p : Fin 4, f (vecIdx p)) + (∑ I : Fin 16, f (formIdx I)) := by
  rw [← Fintype.sum_equiv sumEquivFin20 (fun s ↦ f (sumEquivFin20 s)) f (fun _ ↦ rfl),
    Fintype.sum_sum_type]; rfl

/-- Structure constants of the extended `ℤ`-graded Lie superalgebra `g ⊕ Λ• g*` on `Fin 20`. -/
def extendedSc (c : StructConst4 K) (i j k : Fin 20) : K :=
  if hi : i.1 < 4 then
    if hj : j.1 < 4 then
      if hk : k.1 < 4 then c.basisBracket ⟨i.1, hi⟩ ⟨j.1, hj⟩ ⟨k.1, hk⟩ else 0
    else if hk : k.1 < 4 then 0
      else lieDeriv c (stdVec ⟨i.1, hi⟩) (Pi.single ⟨j.1 - 4, by omega⟩ 1) ⟨k.1 - 4, by omega⟩
  else
    if hj : j.1 < 4 then
      if hk : k.1 < 4 then 0
      else -lieDeriv c (stdVec ⟨j.1, hj⟩) (Pi.single ⟨i.1 - 4, by omega⟩ 1) ⟨k.1 - 4, by omega⟩
    else if hk : k.1 < 4 then 0
      else (((-1 : ℤ) ^ extCard ⟨i.1 - 4, by omega⟩ : ℤ) : K) *
        ceDeriv c (extMul (Pi.single ⟨i.1 - 4, by omega⟩ 1)
          (Pi.single ⟨j.1 - 4, by omega⟩ 1)) ⟨k.1 - 4, by omega⟩

@[simp] lemma extendedSc_vec_vec_vec (c : StructConst4 K) (p q r : Fin 4) :
    extendedSc c (vecIdx p) (vecIdx q) (vecIdx r) = c.basisBracket p q r := by
  simp [extendedSc, vecIdx, p.2, q.2, r.2]
@[simp] lemma extendedSc_vec_vec_form (c : StructConst4 K) (p q : Fin 4) (L : Fin 16) :
    extendedSc c (vecIdx p) (vecIdx q) (formIdx L) = 0 := by
  simp [extendedSc, vecIdx, formIdx, p.2, q.2]
@[simp] lemma extendedSc_vec_form_vec (c : StructConst4 K) (p : Fin 4) (J : Fin 16) (r : Fin 4) :
    extendedSc c (vecIdx p) (formIdx J) (vecIdx r) = 0 := by
  simp [extendedSc, vecIdx, formIdx, p.2, r.2]
@[simp] lemma extendedSc_vec_form_form (c : StructConst4 K) (p : Fin 4) (J L : Fin 16) :
    extendedSc c (vecIdx p) (formIdx J) (formIdx L) = lieDeriv c (stdVec p) (Pi.single J 1) L := by
  simp [extendedSc, vecIdx, formIdx, p.2]
@[simp] lemma extendedSc_form_vec_vec (c : StructConst4 K) (I : Fin 16) (q r : Fin 4) :
    extendedSc c (formIdx I) (vecIdx q) (vecIdx r) = 0 := by
  simp [extendedSc, vecIdx, formIdx, q.2, r.2]
@[simp] lemma extendedSc_form_vec_form (c : StructConst4 K) (I : Fin 16) (q : Fin 4) (L : Fin 16) :
    extendedSc c (formIdx I) (vecIdx q) (formIdx L) = -lieDeriv c (stdVec q) (Pi.single I 1) L := by
  simp [extendedSc, vecIdx, formIdx, q.2]
@[simp] lemma extendedSc_form_form_vec (c : StructConst4 K) (I J : Fin 16) (r : Fin 4) :
    extendedSc c (formIdx I) (formIdx J) (vecIdx r) = 0 := by
  simp [extendedSc, vecIdx, formIdx, r.2]
@[simp] lemma extendedSc_form_form_form (c : StructConst4 K) (I J L : Fin 16) :
    extendedSc c (formIdx I) (formIdx J) (formIdx L) =
      (((-1 : ℤ) ^ extCard I : ℤ) : K) * ceDeriv c (extMul (Pi.single I 1) (Pi.single J 1)) L := by
  simp [extendedSc, formIdx]
end ExtendedSuperDef

/-! ### Verification of `ZGradedLieSuper` Axioms -/

section ExtendedSuperAxioms
variable {K : Type*} [Field K]
private lemma neg_one_pow_mod2 {R : Type*} [Ring R] {m n : ℕ} (h : m % 2 = n % 2) :
    (-1 : R) ^ m = (-1 : R) ^ n := by
  rw [← Nat.div_add_mod m 2, ← Nat.div_add_mod n 2, h]; simp [pow_add, pow_mul]
private lemma neg_one_pow_add_zero {a b : ℕ} (h : (a + b) % 2 = 1) :
    (((-1 : ℤ) ^ a : ℤ) : K) + (((-1 : ℤ) ^ b : ℤ) : K) = 0 := by
  rw [← Int.cast_add, neg_one_pow_mod2 (m := b) (n := a + 1) (by omega), pow_succ, mul_neg_one,
    add_neg_cancel, Int.cast_zero]
private lemma superSign_zero_l (d : ℤ) : superSign 0 d = 1 :=
  show (if (0 : ℤ) % 2 ≠ 0 ∧ d % 2 ≠ 0 then (-1 : ℤ) else 1) = 1 by simp
private lemma superSign_zero_r (d : ℤ) : superSign d 0 = 1 :=
  (superSign_symm d 0).trans (superSign_zero_l d)
private lemma superSign_formDeg (a b : ℕ) :
    superSign (-((a : ℤ) + 1)) (-((b : ℤ) + 1)) = (-1 : ℤ) ^ ((a + 1) * (b + 1)) := by
  change (if (-((a : ℤ) + 1)) % 2 ≠ 0 ∧ (-((b : ℤ) + 1)) % 2 ≠ 0 then (-1 : ℤ) else 1) = _
  rcases (by omega : (a + 1) % 2 = 0 ∨ (a + 1) % 2 = 1) with ha | ha <;>
    rcases (by omega : (b + 1) % 2 = 0 ∨ (b + 1) % 2 = 1) with hb | hb
  · rw [ite_eq_right_iff.mpr (by omega),
      neg_one_pow_mod2 (n := 0) (by rw [Nat.mul_mod, ha]; norm_num), pow_zero]
  · rw [ite_eq_right_iff.mpr (by omega),
      neg_one_pow_mod2 (n := 0) (by rw [Nat.mul_mod, ha]; norm_num), pow_zero]
  · rw [ite_eq_right_iff.mpr (by omega),
      neg_one_pow_mod2 (n := 0) (by rw [Nat.mul_mod, hb]; norm_num), pow_zero]
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨by omega, by omega⟩).elim),
      neg_one_pow_mod2 (n := 1) (by rw [Nat.mul_mod, ha, hb]), pow_one]
private lemma superSign_formDeg_add (a b d : ℕ) :
    superSign (-((a : ℤ) + 1)) (-((b : ℤ) + 1) + -((d : ℤ) + 1)) =
      (-1 : ℤ) ^ ((a + 1) * (b + d)) := by
  rw [superSign_add_right, superSign_formDeg, superSign_formDeg, ← pow_add]
  refine neg_one_pow_mod2 ?_
  have : (a + 1) * (b + 1) + (a + 1) * (d + 1) = (a + 1) * (b + d) + 2 * (a + 1) := by ring
  omega
private lemma single_grade (M A : Fin 16) (h : (Pi.single M (1 : K) : Fin 16 → K) A ≠ 0) :
    extCard A = extCard M := by
  rw [Pi.single_apply] at h; split_ifs at h with hEq; · exact congrArg extCard hEq
  · exact (h rfl).elim
private lemma fin16_sum_single (a : Fin 16 → K) : a = ∑ I : Fin 16, a I • Pi.single I (1 : K) := by
  ext L; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
private lemma fin16_linear_sum (f : (Fin 16 → K) →ₗ[K] (Fin 16 → K)) (a : Fin 16 → K)
    (L : Fin 16) : ∑ M : Fin 16, a M * f (Pi.single M 1) L = f a L := by
  conv_rhs => rw [fin16_sum_single a, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun M _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
private lemma extInterior_linear_vec (v : Fin 4 → K) (a : Fin 16 → K) :
    extInterior v a = ∑ p : Fin 4, v p • extInterior (stdVec p) a := by
  calc extInterior v a = ∑ I : Fin 16, a I • extInterior v (Pi.single I 1) := by
          conv_lhs => rw [fin16_sum_single a, map_sum]
          exact Finset.sum_congr rfl fun I _ ↦ map_smul _ _ _
    _ = ∑ I : Fin 16, ∑ p : Fin 4, (a I * v p) • extInterior (stdVec p) (Pi.single I 1) := by
          refine Finset.sum_congr rfl fun I _ ↦ ?_; rw [extInterior_single, Finset.smul_sum]
          exact Finset.sum_congr rfl fun p _ ↦ by
            rw [extInterior_stdVec_single, smul_smul, smul_smul]; congr 1; ring
    _ = ∑ p : Fin 4, v p • extInterior (stdVec p) a := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
          conv_rhs => rw [fin16_sum_single a, map_sum, Finset.smul_sum]
          exact Finset.sum_congr rfl fun I _ ↦ by rw [map_smul, smul_smul, mul_comm]
private lemma lieDeriv_linear_vec (c : StructConst4 K) (v : Fin 4 → K) (a : Fin 16 → K) :
    lieDeriv c v a = ∑ p : Fin 4, v p • lieDeriv c (stdVec p) a := by
  rw [lieDeriv_apply, extInterior_linear_vec v a, extInterior_linear_vec v (ceDeriv c a), map_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, ← smul_add, lieDeriv_apply]
private lemma extMul_comm_pure {k₁ k₂ : ℕ} {a b : Fin 16 → K}
    (ha : ∀ I, a I ≠ 0 → extCard I = k₁) (hb : ∀ J, b J ≠ 0 → extCard J = k₂) :
    extMul b a = ((-1 : ℤ) ^ (k₁ * k₂)) • extMul a b := by
  calc extMul b a
      = ∑ I : Fin 16, ∑ J : Fin 16, a I • b J • extMul (Pi.single J 1) (Pi.single I 1) := by
          conv_lhs => rw [fin16_sum_single b, fin16_sum_single a]
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
    _ = ∑ I : Fin 16, ∑ J : Fin 16,
          ((-1 : ℤ) ^ (k₁ * k₂)) • b J • a I • extMul (Pi.single I 1) (Pi.single J 1) := by
          refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
          by_cases haI : a I = 0; · simp [haI]
          by_cases hbJ : b J = 0; · simp [hbJ]
          rw [extMul_single_comm I J, ha I haI, hb J hbJ, smul_comm (a I) (b J),
            smul_comm (a I) ((-1 : ℤ) ^ (k₁ * k₂)), smul_comm (b J) ((-1 : ℤ) ^ (k₁ * k₂))]
    _ = ((-1 : ℤ) ^ (k₁ * k₂)) • extMul a b := by
          conv_rhs => rw [fin16_sum_single a, fin16_sum_single b]
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
          rw [Finset.sum_comm]
private lemma ceDeriv_extMul_pure (c : StructConst4 K) {k : ℕ} {a : Fin 16 → K}
    (ha : ∀ I, a I ≠ 0 → extCard I = k) (b : Fin 16 → K) :
    ceDeriv c (extMul a b) = extMul (ceDeriv c a) b + ((-1 : ℤ) ^ k) • extMul a (ceDeriv c b) := by
  conv_lhs => rw [fin16_sum_single a]
  conv_rhs => rw [fin16_sum_single a]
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
private lemma extendedSc_grade (c : StructConst4 K) (i j k : Fin 20)
    (h : extendedSc c i j k ≠ 0) : extendedDeg k = extendedDeg i + extendedDeg j := by
  rcases fin20_eq i with ⟨p, rfl⟩ | ⟨I, rfl⟩ <;> rcases fin20_eq j with ⟨q, rfl⟩ | ⟨J, rfl⟩ <;>
    rcases fin20_eq k with ⟨r, rfl⟩ | ⟨L, rfl⟩ <;>
    simp only [extendedSc_vec_vec_vec, extendedSc_vec_vec_form, extendedSc_vec_form_vec,
      extendedSc_vec_form_form, extendedSc_form_vec_vec, extendedSc_form_vec_form,
      extendedSc_form_form_vec, extendedSc_form_form_form, extendedDeg_vecIdx, extendedDeg_formIdx,
      ne_eq, not_true_eq_false, neg_ne_zero, zero_add, add_zero] at h ⊢
  · rw [lieDeriv_grade c (stdVec p) h]
  · rw [lieDeriv_grade c (stdVec q) h]
  · have := ceDeriv_grade_pure c (fun _ ↦ extMul_grade (single_grade I) (single_grade J))
      (right_ne_zero_of_mul h); omega
private lemma extendedSc_skew (c : StructConst4 K) (i j k : Fin 20) :
    extendedSc c j i k = -(superSign (extendedDeg i) (extendedDeg j) : K) * extendedSc c i j k := by
  rcases fin20_eq i with ⟨p, rfl⟩ | ⟨I, rfl⟩ <;> rcases fin20_eq j with ⟨q, rfl⟩ | ⟨J, rfl⟩ <;>
    rcases fin20_eq k with ⟨r, rfl⟩ | ⟨L, rfl⟩ <;>
    try (simp [superSign_zero_l, superSign_zero_r]; done)
  · simp only [extendedSc_vec_vec_vec, extendedDeg_vecIdx, superSign_zero_l, Int.cast_one, neg_mul,
      one_mul, c.basisBracket_skew p q, Pi.neg_apply]
  · simp only [extendedSc_form_form_form, extendedDeg_formIdx, superSign_formDeg]
    rw [extMul_single_comm I J, map_zsmul, Pi.smul_apply, ← Int.cast_smul_eq_zsmul K, smul_eq_mul,
      ← mul_assoc, ← mul_assoc, ← Int.cast_mul, ← Int.cast_neg, ← Int.cast_mul]; congr 2
    rw [← pow_add, show -(-1 : ℤ) ^ ((extCard I + 1) * (extCard J + 1)) * (-1) ^ extCard I =
        (-1 : ℤ) ^ ((extCard I + 1) * (extCard J + 1) + extCard I + 1) by
      rw [pow_succ, mul_neg_one, neg_mul, ← pow_add]]
    refine neg_one_pow_mod2 ?_
    have : (extCard I + 1) * (extCard J + 1) + extCard I + 1 =
        extCard J + extCard I * extCard J + 2 * (extCard I + 1) := by ring
    omega
private def jacTerm (c : StructConst4 K) (i j l r : Fin 20) : K :=
  (∑ p, extendedSc c i j p * extendedSc c p l r) +
  (superSign (extendedDeg i) (extendedDeg j + extendedDeg l) : K) *
    (∑ p, extendedSc c j l p * extendedSc c p i r) +
  (superSign (extendedDeg l) (extendedDeg i + extendedDeg j) : K) *
    (∑ p, extendedSc c l i p * extendedSc c p j r)
private lemma jacTerm_cycle (c : StructConst4 K) (i j l r : Fin 20) :
    jacTerm c j l i r =
      (superSign (extendedDeg i) (extendedDeg j + extendedDeg l) : K) * jacTerm c i j l r := by
  unfold jacTerm
  have h1 : (superSign (extendedDeg i) (extendedDeg j + extendedDeg l) : K) *
      (superSign (extendedDeg i) (extendedDeg j + extendedDeg l) : K) = 1 := by
    rw [← Int.cast_mul, superSign_mul_self, Int.cast_one]
  have h2 : (superSign (extendedDeg i) (extendedDeg j + extendedDeg l) : K) *
      (superSign (extendedDeg l) (extendedDeg i + extendedDeg j) : K) =
      (superSign (extendedDeg j) (extendedDeg l + extendedDeg i) : K) := by
    rw [← Int.cast_mul]; congr 1
    rw [superSign_add_right, superSign_add_right, superSign_add_right,
      superSign_symm (extendedDeg l) (extendedDeg i),
      superSign_symm (extendedDeg j) (extendedDeg l),
      superSign_symm (extendedDeg j) (extendedDeg i)]
    calc _ = (superSign (extendedDeg i) (extendedDeg l) *
          superSign (extendedDeg i) (extendedDeg l)) *
        (superSign (extendedDeg l) (extendedDeg j) * superSign (extendedDeg i) (extendedDeg j)) :=
          by ring
      _ = _ := by rw [superSign_mul_self, one_mul]
  rw [mul_add, mul_add, ← mul_assoc, h1, one_mul, ← mul_assoc, h2, add_comm (extendedDeg l)]; ring
private lemma jacTerm_vvv {c : StructConst4 K} (hc : c.IsJacobi) (p q s : Fin 4) (r : Fin 20) :
    jacTerm c (vecIdx p) (vecIdx q) (vecIdx s) r = 0 := by
  rcases fin20_eq r with ⟨t, rfl⟩ | ⟨R, rfl⟩
  · unfold jacTerm
    simp only [sum_fin20, extendedSc_vec_vec_vec, extendedSc_vec_vec_form, extendedSc_form_vec_vec,
      zero_mul, Finset.sum_const_zero, add_zero, extendedDeg_vecIdx, superSign_zero_l, Int.cast_one,
      one_mul]
    have hbr (a b d : Fin 4) : ∑ u : Fin 4, c.basisBracket a b u * c.basisBracket u d t =
        c.bracket (c.bracket (stdVec a) (stdVec b)) (stdVec d) t := by
      rw [c.bracket_stdVec]
      conv_rhs => rw [show c.basisBracket a b = ∑ u : Fin 4, c.basisBracket a b u • stdVec u by
        ext m; simp [stdVec_apply]]
      simp only [Fin.sum_univ_four, c.bracket_add_left, c.bracket_smul_left, c.bracket_stdVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hbr p q s, hbr q s p, hbr s p q]; exact congrFun (StructConst4.jacobi_stdVec hc p q s) t
  · unfold jacTerm; simp [sum_fin20]
private lemma jacTerm_vvf {c : StructConst4 K} (hc : c.IsJacobi) (p q : Fin 4) (I : Fin 16)
    (r : Fin 20) : jacTerm c (vecIdx p) (vecIdx q) (formIdx I) r = 0 := by
  rcases fin20_eq r with ⟨t, rfl⟩ | ⟨R, rfl⟩
  · unfold jacTerm; simp [sum_fin20]
  · unfold jacTerm
    simp only [sum_fin20, extendedSc_vec_vec_vec, extendedSc_vec_vec_form, extendedSc_vec_form_vec,
      extendedSc_vec_form_form, extendedSc_form_vec_vec, extendedSc_form_vec_form, zero_mul,
      mul_zero, Finset.sum_const_zero, add_zero, zero_add, extendedDeg_vecIdx, superSign_zero_l,
      superSign_zero_r, Int.cast_one, one_mul, mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib]
    have h1 : ∑ u : Fin 4, c.basisBracket p q u * lieDeriv c (stdVec u) (Pi.single I 1) R =
        lieDeriv c (c.bracket (stdVec p) (stdVec q)) (Pi.single I 1) R := by
      rw [c.bracket_stdVec, lieDeriv_linear_vec, Finset.sum_apply]
      exact Finset.sum_congr rfl fun u _ ↦ by simp
    rw [h1, fin16_linear_sum (lieDeriv c (stdVec p)), fin16_linear_sum (lieDeriv c (stdVec q))]
    have hrep := congrFun (congrArg (· (Pi.single I (1 : K)))
      (lieDeriv_bracket hc (stdVec p) (stdVec q))) R
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply] at hrep; rw [hrep]; ring

private lemma sum_pure_sign {k : ℕ} {a : Fin 16 → K} (ha : ∀ M, a M ≠ 0 → extCard M = k)
    (f : (Fin 16 → K) →ₗ[K] (Fin 16 → K)) (R : Fin 16) :
    (∑ M : Fin 16, a M * ((((-1 : ℤ) ^ extCard M : ℤ) : K) * f (Pi.single M 1) R)) =
      (((-1 : ℤ) ^ k : ℤ) : K) * f a R := by
  rw [← fin16_linear_sum f a R, Finset.mul_sum]; refine Finset.sum_congr rfl fun M _ ↦ ?_
  by_cases hM : a M = 0; · simp [hM]
  · rw [ha M hM]; ring
private lemma neg_one_pow_cancel3 {a b c d e : ℕ} (h : (a + b + c + d + e) % 2 = 1) :
    (((-1 : ℤ) ^ a : ℤ) : K) * (((-1 : ℤ) ^ b : ℤ) : K) * (((-1 : ℤ) ^ c : ℤ) : K) +
    (((-1 : ℤ) ^ d : ℤ) : K) * (((-1 : ℤ) ^ e : ℤ) : K) = 0 := by
  rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_mul, ← pow_add, ← pow_add, ← pow_add]
  exact neg_one_pow_add_zero (by omega)
private lemma jacTerm_vff {c : StructConst4 K} (hc : c.IsJacobi) (p : Fin 4) (I J : Fin 16)
    (r : Fin 20) : jacTerm c (vecIdx p) (formIdx I) (formIdx J) r = 0 := by
  rcases fin20_eq r with ⟨t, rfl⟩ | ⟨R, rfl⟩
  · unfold jacTerm; simp [sum_fin20]
  · unfold jacTerm
    simp only [sum_fin20, extendedSc_vec_form_vec, extendedSc_vec_form_form,
      extendedSc_form_vec_vec, extendedSc_form_vec_form, extendedSc_form_form_vec,
      extendedSc_form_form_form, zero_mul, Finset.sum_const_zero, zero_add, extendedDeg_vecIdx,
      extendedDeg_formIdx, superSign_zero_l, Int.cast_one, one_mul]
    have hL (A B : Fin 16) := sum_pure_sign (fun _ ↦ lieDeriv_grade c (stdVec p))
      ((ceDeriv c).comp (extMul.flip (Pi.single B 1))) (a :=
        lieDeriv c (stdVec p) (Pi.single A 1)) R
    simp only [LinearMap.comp_apply, LinearMap.flip_apply] at hL
    have h2 : (∑ M : Fin 16, (((-1 : ℤ) ^ extCard I : ℤ) : K) *
        ceDeriv c (extMul (Pi.single I 1) (Pi.single J 1)) M *
        -lieDeriv c (stdVec p) (Pi.single M 1) R) =
        -((((-1 : ℤ) ^ extCard I : ℤ) : K) *
          lieDeriv c (stdVec p) (ceDeriv c (extMul (Pi.single I 1) (Pi.single J 1))) R) := by
      simp_rw [mul_neg, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum, fin16_linear_sum]
    have h3 : (superSign (-((extCard J : ℤ) + 1)) (-((extCard I : ℤ) + 1)) : K) *
        (∑ M : Fin 16, -lieDeriv c (stdVec p) (Pi.single J 1) M *
          ((((-1 : ℤ) ^ extCard M : ℤ) : K) *
            ceDeriv c (extMul (Pi.single M 1) (Pi.single I 1)) R)) =
        (((-1 : ℤ) ^ extCard I : ℤ) : K) *
          ceDeriv c (extMul (Pi.single I 1) (lieDeriv c (stdVec p) (Pi.single J 1))) R := by
      simp_rw [neg_mul, Finset.sum_neg_distrib, hL J I]
      rw [extMul_comm_pure (single_grade I) (fun _ ↦ lieDeriv_grade c (stdVec p)), map_zsmul,
        Pi.smul_apply, ← Int.cast_smul_eq_zsmul K, smul_eq_mul, superSign_formDeg, mul_neg,
        ← mul_assoc, ← mul_assoc, ← neg_mul, ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_neg]
      congr 2; rw [← pow_add, ← pow_add, ← neg_one_mul, ← pow_succ']
      refine neg_one_pow_mod2 ?_
      have : (extCard J + 1) * (extCard I + 1) + extCard J + extCard I * extCard J + 1 =
          extCard I + 2 * (extCard I * extCard J + extCard J + 1) := by ring
      omega
    rw [hL I J, h2, h3]
    have hcomm := congrFun (congrArg (· (extMul (Pi.single I (1 : K)) (Pi.single J 1)))
      (lieDeriv_comp_ceDeriv hc (stdVec p))) R
    simp only [LinearMap.comp_apply, lieDeriv_extMul, map_add, Pi.add_apply] at hcomm
    rw [hcomm]; ring
private lemma bracket_fff_eval {c : StructConst4 K} (hc : c.IsJacobi) (I J L R : Fin 16) :
    (∑ M : Fin 16,
        ((((-1 : ℤ) ^ extCard I : ℤ) : K) * ceDeriv c (extMul (Pi.single I 1) (Pi.single J 1)) M) *
        ((((-1 : ℤ) ^ extCard M : ℤ) : K) * ceDeriv c (extMul (Pi.single M 1) (Pi.single L 1)) R)) =
      ((((-1 : ℤ) ^ extCard I : ℤ) : K) *
        extMul (extMul (ceDeriv c (Pi.single I 1)) (Pi.single J 1)) (ceDeriv c (Pi.single L 1)) R) +
      extMul (extMul (Pi.single I 1) (ceDeriv c (Pi.single J 1)))
        (ceDeriv c (Pi.single L 1)) R := by
  have hd_grade : ∀ M, ceDeriv c (extMul (Pi.single I (1 : K)) (Pi.single J 1)) M ≠ 0 →
      extCard M = extCard I + extCard J + 1 :=
    fun _ ↦ ceDeriv_grade_pure c (fun _ ↦ extMul_grade (single_grade I) (single_grade J))
  have hsum : (∑ M : Fin 16,
      ((((-1 : ℤ) ^ extCard I : ℤ) : K) * ceDeriv c (extMul (Pi.single I 1) (Pi.single J 1)) M) *
      ((((-1 : ℤ) ^ extCard M : ℤ) : K) * ceDeriv c (extMul (Pi.single M 1) (Pi.single L 1)) R)) =
      (((-1 : ℤ) ^ (extCard J + 1) : ℤ) : K) *
        ceDeriv c (extMul (ceDeriv c (extMul (Pi.single I 1) (Pi.single J 1)))
          (Pi.single L 1)) R := by
    have hsp := sum_pure_sign hd_grade ((ceDeriv c).comp (extMul.flip (Pi.single L 1))) R
    simp only [LinearMap.comp_apply, LinearMap.flip_apply] at hsp
    simp_rw [mul_assoc, ← Finset.mul_sum, hsp, ← mul_assoc, ← Int.cast_mul, ← pow_add]
    rw [neg_one_pow_mod2 (n := extCard J + 1) (by omega)]
  have hs1 : (-1 : ℤ) ^ (extCard J + 1 + (extCard I + extCard J + 1)) = (-1 : ℤ) ^ extCard I :=
    neg_one_pow_mod2 (by omega)
  have hs2 : (-1 : ℤ) ^ (extCard J + 1 + (extCard I + extCard J + 1 + extCard I)) = 1 := by
    rw [neg_one_pow_mod2 (n := 0) (by omega), pow_zero]
  rw [hsum, ceDeriv_extMul_pure c hd_grade,
    show ceDeriv c (ceDeriv c (extMul (Pi.single I (1 : K)) (Pi.single J 1))) = 0 from
      congrArg (· (extMul (Pi.single I (1 : K)) (Pi.single J 1))) (ceDeriv_comp_ceDeriv hc),
    map_zero, LinearMap.zero_apply, zero_add, ceDeriv_extMul, map_add, map_zsmul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, ← Int.cast_smul_eq_zsmul K, ← Int.cast_smul_eq_zsmul K, smul_eq_mul, smul_eq_mul,
    mul_add, ← mul_assoc, ← mul_assoc, ← Int.cast_mul, ← Int.cast_mul, ← pow_add, ← pow_add,
    ← pow_add, hs1, hs2, Int.cast_one, one_mul]
private lemma jacTerm_fff {c : StructConst4 K} (hc : c.IsJacobi) (I J L : Fin 16) (r : Fin 20) :
    jacTerm c (formIdx I) (formIdx J) (formIdx L) r = 0 := by
  rcases fin20_eq r with ⟨t, rfl⟩ | ⟨R, rfl⟩
  · unfold jacTerm; simp [sum_fin20]
  · unfold jacTerm
    simp only [sum_fin20, extendedSc_form_form_vec, extendedSc_form_form_form, zero_mul,
      Finset.sum_const_zero, zero_add, extendedDeg_formIdx, superSign_formDeg_add]
    rw [bracket_fff_eval hc I J L R, bracket_fff_eval hc J L I R, bracket_fff_eval hc L I J R]
    set a := extCard I; set b := extCard J; set d := extCard L
    set dI := ceDeriv c (Pi.single I (1 : K)); set dJ := ceDeriv c (Pi.single J (1 : K))
    set dL := ceDeriv c (Pi.single L (1 : K)); set eI : Fin 16 → K := Pi.single I 1
    set eJ : Fin 16 → K := Pi.single J 1; set eL : Fin 16 → K := Pi.single L 1
    have h2a : extMul (extMul dJ eL) dI =
        ((-1 : ℤ) ^ ((a + 1) * (b + 1 + d))) • extMul (extMul dI dJ) eL := by
      rw [extMul_comm_pure (fun _ ↦ ceDeriv_grade c)
        (fun _ ↦ extMul_grade (fun _ ↦ ceDeriv_grade c) (single_grade L)), extMul_assoc]
    have h2b : extMul (extMul eJ dL) dI =
        ((-1 : ℤ) ^ ((a + 1) * (b + (d + 1)))) • extMul (extMul dI eJ) dL := by
      rw [extMul_comm_pure (fun _ ↦ ceDeriv_grade c)
        (fun _ ↦ extMul_grade (single_grade J) (fun _ ↦ ceDeriv_grade c)), extMul_assoc]
    have h3a : extMul (extMul dL eI) dJ =
        ((-1 : ℤ) ^ ((a + (b + 1)) * (d + 1))) • extMul (extMul eI dJ) dL := by
      rw [extMul_assoc, extMul_comm_pure
        (fun _ ↦ extMul_grade (single_grade I) (fun _ ↦ ceDeriv_grade c)) (fun _ ↦ ceDeriv_grade c)]
    have h3b : extMul (extMul eL dI) dJ =
        ((-1 : ℤ) ^ ((a + 1 + (b + 1)) * d)) • extMul (extMul dI dJ) eL := by
      rw [extMul_assoc, extMul_comm_pure
        (fun _ ↦ extMul_grade (fun _ ↦ ceDeriv_grade c) (fun _ ↦ ceDeriv_grade c)) (single_grade L)]
    rw [congrFun h2a R, congrFun h2b R, congrFun h3a R, congrFun h3b R]
    simp only [Pi.smul_apply, ← Int.cast_smul_eq_zsmul K, smul_eq_mul]
    have hX := neg_one_pow_cancel3 (K := K) (a := a) (b := 0) (c := 0)
      (d := (a + 1) * (b + d)) (e := (a + 1) * (b + (d + 1))) (by
        have : a + 0 + 0 + (a + 1) * (b + d) + (a + 1) * (b + (d + 1)) =
            1 + 2 * (a + (a + 1) * (b + d)) := by ring
        omega)
    have hY := neg_one_pow_cancel3 (K := K) (a := (d + 1) * (a + b)) (b := d)
      (c := (a + (b + 1)) * (d + 1)) (d := 0) (e := 0) (by
        have : (d + 1) * (a + b) + d + (a + (b + 1)) * (d + 1) + 0 + 0 =
            1 + 2 * ((d + 1) * (a + b) + d) := by ring
        omega)
    have hZ := neg_one_pow_cancel3 (K := K) (a := (a + 1) * (b + d)) (b := b)
      (c := (a + 1) * (b + 1 + d)) (d := (d + 1) * (a + b)) (e := (a + 1 + (b + 1)) * d) (by
        have : (a + 1) * (b + d) + b + (a + 1) * (b + 1 + d) + (d + 1) * (a + b) +
            (a + 1 + (b + 1)) * d =
            1 + 2 * (a + b + (a + 1) * (b + d) + d * (a + b + 1)) := by ring
        omega)
    simp only [pow_zero, Int.cast_one, mul_one] at hX hY
    linear_combination extMul (extMul dI eJ) dL R * hX + extMul (extMul eI dJ) dL R * hY +
      extMul (extMul dI dJ) eL R * hZ
private lemma extendedSc_jacobi {c : StructConst4 K} (hc : c.IsJacobi) (i j l r : Fin 20) :
    jacTerm c i j l r = 0 := by
  rcases fin20_eq i with ⟨p, rfl⟩ | ⟨I, rfl⟩ <;> rcases fin20_eq j with ⟨q, rfl⟩ | ⟨J, rfl⟩ <;>
    rcases fin20_eq l with ⟨s, rfl⟩ | ⟨L, rfl⟩
  · exact jacTerm_vvv hc p q s r
  · exact jacTerm_vvf hc p q L r
  · rw [jacTerm_cycle, jacTerm_vvf hc s p J r, mul_zero]
  · exact jacTerm_vff hc p J L r
  · rw [jacTerm_cycle, jacTerm_cycle, jacTerm_vvf hc q s I r, mul_zero, mul_zero]
  · rw [jacTerm_cycle, jacTerm_cycle, jacTerm_vff hc q L I r, mul_zero, mul_zero]
  · rw [jacTerm_cycle, jacTerm_vff hc s I J r, mul_zero]
  · exact jacTerm_fff hc I J L r

/-- The 20-dimensional extended `ℤ`-graded Lie superalgebra `⊕_{ℓ=0}^4 Λ^ℓ g* ⊕ g` associated
to a 4-dimensional Lie algebra `Lie4 c hc`. -/
def extendedSuper (c : StructConst4 K) (hc : c.IsJacobi) : ZGradedLieSuper K 20 where
  deg := extendedDeg; sc := extendedSc c
  sc_grade := extendedSc_grade c; sc_skew := extendedSc_skew c; sc_jacobi := extendedSc_jacobi hc

@[simp] lemma extendedSuper_deg (c : StructConst4 K) (hc : c.IsJacobi) (i : Fin 20) :
    (extendedSuper c hc).deg i = extendedDeg i := by unfold extendedSuper; rfl
@[simp] lemma extendedSuper_sc (c : StructConst4 K) (hc : c.IsJacobi) (i j k : Fin 20) :
    (extendedSuper c hc).sc i j k = extendedSc c i j k := by unfold extendedSuper; rfl
end ExtendedSuperAxioms

/-! ### Functoriality under Lie Algebra Isomorphisms -/

section Functoriality
variable {K : Type*} [Field K]
private def extendedMat (M N : Matrix (Fin 4) (Fin 4) K) (i j : Fin 20) : K :=
  if hi : i.1 < 4 then if hj : j.1 < 4 then M ⟨j.1, hj⟩ ⟨i.1, hi⟩ else 0
  else if hj : j.1 < 4 then 0
  else extLift Nᵀ (Pi.single ⟨i.1 - 4, by omega⟩ 1) ⟨j.1 - 4, by omega⟩
private lemma extendedMat_vv (M N : Matrix (Fin 4) (Fin 4) K) (p q : Fin 4) :
    extendedMat M N (vecIdx p) (vecIdx q) = M q p := by simp [extendedMat, vecIdx, p.2, q.2]
private lemma extendedMat_vf (M N : Matrix (Fin 4) (Fin 4) K) (p : Fin 4) (J : Fin 16) :
    extendedMat M N (vecIdx p) (formIdx J) = 0 := by simp [extendedMat, vecIdx, formIdx, p.2]
private lemma extendedMat_fv (M N : Matrix (Fin 4) (Fin 4) K) (I : Fin 16) (q : Fin 4) :
    extendedMat M N (formIdx I) (vecIdx q) = 0 := by simp [extendedMat, vecIdx, formIdx, q.2]
private lemma extendedMat_ff (M N : Matrix (Fin 4) (Fin 4) K) (I J : Fin 16) :
    extendedMat M N (formIdx I) (formIdx J) = extLift Nᵀ (Pi.single I 1) J := by
  simp [extendedMat, formIdx]
private lemma extendedMat_comp_id {M N : Matrix (Fin 4) (Fin 4) K} (hNM : N * M = 1)
    (i k : Fin 20) : ∑ j : Fin 20, extendedMat M N i j * extendedMat N M j k =
      if i = k then 1 else 0 := by
  rw [sum_fin20]
  rcases fin20_eq i with ⟨p, rfl⟩ | ⟨I, rfl⟩ <;> rcases fin20_eq k with ⟨r, rfl⟩ | ⟨L, rfl⟩
  · simp only [extendedMat_vv, extendedMat_vf, zero_mul, Finset.sum_const_zero, add_zero]
    have hnm := congrFun (congrFun hNM r) p; simp only [Matrix.mul_apply, Matrix.one_apply] at hnm
    rw [show ∑ q : Fin 4, M q p * N r q = ∑ q : Fin 4, N r q * M q p from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, hnm]
    by_cases hpr : p = r; · subst hpr; simp
    · have hrp : r ≠ p := fun h ↦ hpr h.symm
      have hne : vecIdx p ≠ vecIdx r := fun h ↦ hpr (Fin.ext (congrArg (fun x : Fin 20 ↦ x.1) h))
      simp [hrp, hne]
  · have hne : vecIdx p ≠ formIdx L := fun h ↦ by
      have := congrArg Fin.val h; dsimp [vecIdx, formIdx] at this; omega
    simp [extendedMat_vf, hne]
  · have hne : formIdx I ≠ vecIdx r := fun h ↦ by
      have := congrArg Fin.val h; dsimp [vecIdx, formIdx] at this; omega
    simp [extendedMat_fv, hne]
  · simp only [extendedMat_fv, extendedMat_ff, zero_mul, Finset.sum_const_zero, zero_add]
    rw [fin16_linear_sum (extLift Mᵀ), show extLift Mᵀ (extLift Nᵀ (Pi.single I (1 : K))) =
      Pi.single I 1 by
      have hcomp := congrArg (· (Pi.single I (1 : K))) (extLift_mul Mᵀ Nᵀ)
      simp only [LinearMap.comp_apply] at hcomp
      rw [← hcomp, ← Matrix.transpose_mul, hNM, Matrix.transpose_one, extLift_one,
        LinearMap.id_apply], Pi.single_apply]
    by_cases hIL : I = L; · subst hIL; simp
    · have hLI : L ≠ I := fun h ↦ hIL h.symm
      have hne : formIdx I ≠ formIdx L := fun h ↦ hIL (Fin.ext (by
        have := congrArg Fin.val h; dsimp [formIdx] at this; omega))
      simp [hLI, hne]
private def extendedSuperHomOfMatrix {c₁ c₂ : StructConst4 K} (hc₁ : c₁.IsJacobi)
    (hc₂ : c₂.IsJacobi) (M N : Matrix (Fin 4) (Fin 4) K) (hMN : M * N = 1) (hNM : N * M = 1)
    (hbr : ∀ x y : Fin 4 → K, c₂.bracket (M.mulVec x) (M.mulVec y) = M.mulVec (c₁.bracket x y)) :
    ZGradedLieSuperHom (extendedSuper c₁ hc₁) (extendedSuper c₂ hc₂) where
  mat := extendedMat M N
  map_deg i j h := by
    rcases fin20_eq i with ⟨p, rfl⟩ | ⟨I, rfl⟩ <;> rcases fin20_eq j with ⟨q, rfl⟩ | ⟨J, rfl⟩ <;>
      try (simp [extendedMat_vf, extendedMat_fv] at h ⊢; done)
    simp only [extendedMat_ff, extendedSuper_deg, extendedDeg_formIdx] at h ⊢
    rw [extLift_grade Nᵀ h]
  map_bracket i j l := by
    have hmv (p : Fin 4) : M.mulVec (stdVec p) = fun a ↦ M a p := by
      ext a; simp [Matrix.mulVec, dotProduct, stdVec_apply]
    have hnat_d (α : Fin 16 → K) : extLift Nᵀ (ceDeriv c₁ α) = ceDeriv c₂ (extLift Nᵀ α) :=
      congrArg (· α) (ceDeriv_natural hMN hNM hbr)
    have hnat_L (v : Fin 4 → K) (α : Fin 16 → K) :
        extLift Nᵀ (lieDeriv c₁ v α) = lieDeriv c₂ (M.mulVec v) (extLift Nᵀ α) :=
      congrArg (· α) (lieDeriv_natural hMN hNM hbr v)
    have hvf (p : Fin 4) (J L : Fin 16) :
        ∑ M : Fin 16, lieDeriv c₁ (stdVec p) (Pi.single J 1) M * extLift Nᵀ (Pi.single M 1) L =
          ∑ a : Fin 4, ∑ B : Fin 16, M a p * extLift Nᵀ (Pi.single J 1) B *
            lieDeriv c₂ (stdVec a) (Pi.single B 1) L := by
      rw [fin16_linear_sum (extLift Nᵀ), hnat_L (stdVec p) (Pi.single J 1), lieDeriv_linear_vec,
        Finset.sum_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, hmv, ← fin16_linear_sum (lieDeriv c₂ (stdVec a)),
        Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rcases fin20_eq i with ⟨p, rfl⟩ | ⟨I, rfl⟩ <;> rcases fin20_eq j with ⟨q, rfl⟩ | ⟨J, rfl⟩ <;>
      rcases fin20_eq l with ⟨r, rfl⟩ | ⟨L, rfl⟩ <;>
      try (simp [sum_fin20, extendedMat_vf, extendedMat_fv]; done)
    · simp only [sum_fin20, extendedSuper_sc, extendedSc_vec_vec_vec, extendedSc_vec_vec_form,
        extendedMat_vv, extendedMat_vf, extendedMat_fv, zero_mul, mul_zero, Finset.sum_const_zero,
        add_zero]
      rw [show ∑ k : Fin 4, c₁.basisBracket p q k * M r k =
          M.mulVec (c₁.bracket (stdVec p) (stdVec q)) r by
          rw [c₁.bracket_stdVec]; simp [Matrix.mulVec, dotProduct, mul_comm], ← hbr]
      conv_lhs => rw [show M.mulVec (stdVec p) = ∑ a : Fin 4, M a p • stdVec a by
          ext m; simp [hmv, stdVec_apply],
        show M.mulVec (stdVec q) = ∑ b : Fin 4, M b q • stdVec b by
          ext m; simp [hmv, stdVec_apply]]
      simp only [Fin.sum_univ_four, c₂.bracket_add_left, c₂.bracket_add_right,
        c₂.bracket_smul_left, c₂.bracket_smul_right, c₂.bracket_stdVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, mul_assoc]
    · simp only [sum_fin20, extendedSuper_sc, extendedSc_vec_form_vec, extendedSc_vec_form_form,
        extendedMat_vv, extendedMat_vf, extendedMat_fv, extendedMat_ff, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add]; exact hvf p J L
    · simp only [sum_fin20, extendedSuper_sc, extendedSc_form_vec_vec, extendedSc_form_vec_form,
        extendedMat_vv, extendedMat_vf, extendedMat_fv, extendedMat_ff, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add, neg_mul, mul_neg, Finset.sum_neg_distrib]
      rw [Finset.sum_comm, hvf q I L]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp only [sum_fin20, extendedSuper_sc, extendedSc_form_form_vec, extendedSc_form_form_form,
        extendedMat_fv, extendedMat_ff, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
      rw [show (∑ M : Fin 16, (((-1 : ℤ) ^ extCard I : ℤ) : K) *
          ceDeriv c₁ (extMul (Pi.single I 1) (Pi.single J 1)) M * extLift Nᵀ (Pi.single M 1) L) =
          (((-1 : ℤ) ^ extCard I : ℤ) : K) *
          extLift Nᵀ (ceDeriv c₁ (extMul (Pi.single I 1) (Pi.single J 1))) L by
          simp_rw [mul_assoc, ← Finset.mul_sum, fin16_linear_sum], hnat_d, extLift_extMul]
      have hB : ∀ A : Fin 16, (∑ B : Fin 16, extLift Nᵀ (Pi.single I 1) A *
          extLift Nᵀ (Pi.single J 1) B * ((((-1 : ℤ) ^ extCard A : ℤ) : K) *
          ceDeriv c₂ (extMul (Pi.single A 1) (Pi.single B 1)) L)) =
          extLift Nᵀ (Pi.single I 1) A * ((((-1 : ℤ) ^ extCard A : ℤ) : K) *
            ((ceDeriv c₂).comp (extMul.flip (extLift Nᵀ (Pi.single J 1)))) (Pi.single A 1) L) :=
        fun A ↦ by
          have hi := fin16_linear_sum ((ceDeriv c₂).comp (extMul (Pi.single A 1)))
            (extLift Nᵀ (Pi.single J 1)) L
          simp only [LinearMap.comp_apply, LinearMap.flip_apply] at hi ⊢
          rw [← hi, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hB]
      exact (sum_pure_sign (fun _ ↦ extLift_grade Nᵀ)
        ((ceDeriv c₂).comp (extMul.flip (extLift Nᵀ (Pi.single J 1)))) L).symm
private lemma lie4Equiv_matrix_mulVec {c₁ c₂ : StructConst4 K} {hc₁ : c₁.IsJacobi}
    {hc₂ : c₂.IsJacobi} (e : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂) (x : Fin 4 → K) :
    (Matrix.of fun i j : Fin 4 ↦ (e ⟨stdVec j⟩).val i).mulVec x = (e ⟨x⟩).val := by
  have hx : (⟨x⟩ : Lie4 c₁ hc₁) = ∑ j : Fin 4, x j • (⟨stdVec j⟩ : Lie4 c₁ hc₁) := by
    ext i; simp only [Fin.sum_univ_four, Lie4.val_add, Lie4.val_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, stdVec_apply]; fin_cases i <;> simp
  conv_rhs => rw [hx, map_sum]
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_four, Lie4.val_add,
    map_smul, Lie4.val_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Every Lie algebra isomorphism `Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂` functorially induces an
isomorphism of their 20-dimensional extended superalgebras. -/
noncomputable def extendedSuperEquiv {c₁ c₂ : StructConst4 K} {hc₁ : c₁.IsJacobi}
    {hc₂ : c₂.IsJacobi} (e : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂) :
    ZGradedLieSuperEquiv (extendedSuper c₁ hc₁) (extendedSuper c₂ hc₂) := by
  let M : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j ↦ (e ⟨stdVec j⟩).val i
  let N : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j ↦ (e.symm ⟨stdVec j⟩).val i
  have hM := lie4Equiv_matrix_mulVec e; have hN := lie4Equiv_matrix_mulVec e.symm
  have hinv (A B : Matrix (Fin 4) (Fin 4) K) (h : ∀ j, (A * B).mulVec (stdVec j) = stdVec j) :
      A * B = 1 := by
    ext i j; simpa [Matrix.mulVec, dotProduct, stdVec_apply, Matrix.one_apply, eq_comm] using
      congrFun (h j) i
  have hMN : M * N = 1 :=
    hinv M N fun j ↦ by rw [← Matrix.mulVec_mulVec, hN, hM, e.apply_symm_apply]
  have hNM : N * M = 1 :=
    hinv N M fun j ↦ by rw [← Matrix.mulVec_mulVec, hM, hN, e.symm_apply_apply]
  have hbr12 : ∀ x y, c₂.bracket (M.mulVec x) (M.mulVec y) = M.mulVec (c₁.bracket x y) :=
    fun x y ↦ by rw [hM, hM, hM]; exact (congrArg Lie4.val (e.map_lie ⟨x⟩ ⟨y⟩)).symm
  have hbr21 : ∀ x y, c₁.bracket (N.mulVec x) (N.mulVec y) = N.mulVec (c₂.bracket x y) :=
    fun x y ↦ by rw [hN, hN, hN]; exact (congrArg Lie4.val (e.symm.map_lie ⟨x⟩ ⟨y⟩)).symm
  exact
    { toHom := extendedSuperHomOfMatrix hc₁ hc₂ M N hMN hNM hbr12
      invHom := extendedSuperHomOfMatrix hc₂ hc₁ N M hNM hMN hbr21
      left_inv := fun i k ↦ by
        simp only [ZGradedLieSuperHom.comp_mat, ZGradedLieSuperHom.id_mat, extendedSuperHomOfMatrix]
        exact extendedMat_comp_id hNM i k
      right_inv := fun i k ↦ by
        simp only [ZGradedLieSuperHom.comp_mat, ZGradedLieSuperHom.id_mat, extendedSuperHomOfMatrix]
        exact extendedMat_comp_id hMN i k }

/-- Cycle dimensions `kerDim` of `extendedSuper` are Lie algebra isomorphism invariants. -/
theorem extendedSuper_kerDim_eq {c₁ c₂ : StructConst4 K} {hc₁ : c₁.IsJacobi} {hc₂ : c₂.IsJacobi}
    (e : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂) (h2 : (2 : K) ≠ 0) (m : ℕ) (w : ℤ) :
    kerDim (extendedSuper c₁ hc₁) m w = kerDim (extendedSuper c₂ hc₂) m w :=
  kerDim_eq_of_equiv (extendedSuperEquiv e) h2 m w

/-- Betti numbers `betti` of `extendedSuper` are Lie algebra isomorphism invariants. -/
theorem extendedSuper_betti_eq {c₁ c₂ : StructConst4 K} {hc₁ : c₁.IsJacobi} {hc₂ : c₂.IsJacobi}
    (e : Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂) (h2 : (2 : K) ≠ 0) (m : ℕ) (w : ℤ) :
    betti (extendedSuper c₁ hc₁) m w = betti (extendedSuper c₂ hc₂) m w :=
  betti_eq_of_equiv (extendedSuperEquiv e) h2 m w
end Functoriality

/-! ### Exact Table 3 Chain-Space Dimensions (`w = -2` and `w = -3`) -/

section Table3SpaceDims
variable {K : Type*} [Field K]
private abbrev WordsFrom (a m : ℕ) (w : ℤ) :=
  { u : Fin m → Fin 20 // IsValidWord extendedDeg u ∧ (∀ r, a ≤ (u r).1) ∧
    ∑ r, extendedDeg (u r) = w }
private def pascal (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, m => f m
  | _ + 1, 0 => f 0
  | k + 1, m + 1 => pascal f k m + pascal f k (m + 1)
private lemma card_wordsFrom_four (m : ℕ) (w : ℤ) :
    Fintype.card (WordsFrom 4 m w) = Fintype.card (SuperWord formDeg m w) :=
  Fintype.card_congr
    { toFun := fun u ↦ ⟨fun r ↦ ⟨(u.1 r).1 - 4, by omega⟩,
        ⟨fun a b hab ↦ Fin.le_def.mpr (Nat.sub_le_sub_right (Fin.le_def.mp (u.2.1.1 a b hab)) 4),
         fun a b hab heq ↦ by
          have h1 : u.1 a = u.1 b := Fin.ext (by
            have ha := u.2.2.1 a; have hb := u.2.2.1 b
            have hval := congrArg Fin.val heq; dsimp only at hval; omega)
          have hsp := u.2.1.2 a b hab h1
          have hfa : formIdx ⟨(u.1 a).1 - 4, by omega⟩ = u.1 a :=
            Fin.ext (by dsimp [formIdx]; have := u.2.2.1 a; omega)
          rw [← hfa, extendedDeg_formIdx] at hsp; exact hsp⟩, by
        refine Eq.trans (Finset.sum_congr rfl fun r _ ↦ ?_) u.2.2.2
        have hfr : formIdx ⟨(u.1 r).1 - 4, by omega⟩ = u.1 r :=
          Fin.ext (by dsimp [formIdx]; have := u.2.2.1 r; omega)
        rw [← hfr, extendedDeg_formIdx]; rfl⟩
      invFun := fun v ↦ ⟨fun r ↦ formIdx (v.1 r),
        ⟨fun a b hab ↦ Fin.le_def.mpr (Nat.add_le_add_right (v.2.1.1 a b hab) 4),
         fun a b hab heq ↦ by
          rw [extendedDeg_formIdx]; refine v.2.1.2 a b hab (Fin.ext ?_)
          have := congrArg Fin.val heq; dsimp [formIdx] at this; omega⟩,
        fun r ↦ by dsimp [formIdx]; omega,
        by simpa only [extendedDeg_formIdx, formDeg] using v.2.2⟩
      left_inv := fun u ↦ by ext r; dsimp [formIdx]; have := u.2.2.1 r; omega
      right_inv := fun v ↦ by ext r; dsimp [formIdx]; omega }
private lemma card_wordsFrom_step {a m : ℕ} (ha : a < 4) (w : ℤ) :
    Fintype.card (WordsFrom a (m + 1) w) =
      Fintype.card (WordsFrom (a + 1) m w) + Fintype.card (WordsFrom (a + 1) (m + 1) w) := by
  rw [← Fintype.card_sum]
  refine Fintype.card_congr
    { toFun := fun u ↦
        if h0 : (u.1 0).1 = a then
          Sum.inl ⟨Fin.tail u.1,
            ⟨fun i j hij ↦ u.2.1.1 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij),
             fun i j hij heq ↦ u.2.1.2 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) heq⟩,
            fun r ↦ by
              rcases eq_or_lt_of_le (u.2.1.1 0 r.succ (Fin.succ_pos r)) with heq | hlt
              · exfalso; have hsp := u.2.1.2 0 r.succ (Fin.succ_pos r) heq
                rw [show extendedDeg (u.1 0) = 0 by simp [extendedDeg, h0, ha],
                  (shiftParity_eq_one_iff 0).mpr rfl] at hsp; exact Nat.one_ne_zero hsp
              · exact Nat.succ_le_of_lt (lt_of_eq_of_lt h0.symm hlt),
            by have h := u.2.2.2; rw [Fin.sum_univ_succ, show extendedDeg (u.1 0) = 0 by
                simp [extendedDeg, h0, ha], zero_add] at h; exact h⟩
        else
          Sum.inr ⟨u.1, u.2.1, fun r ↦ by
            have hle := u.2.1.monotone (Fin.zero_le r); have hge := u.2.2.1 0; omega, u.2.2.2⟩
      invFun := Sum.elim
        (fun v ↦ ⟨Fin.cons ⟨a, by omega⟩ v.1,
          ⟨fun i j hij ↦ by
              refine Fin.cases ?_ (fun i' ↦ Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _))
                (fun j' hij' ↦ v.2.1.1 i' j' (Fin.succ_lt_succ_iff.mp hij')) j) i hij
              refine Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _)) (fun j' _ ↦ ?_) j
              exact Fin.le_def.mpr (by have := v.2.2.1 j'; simp; omega),
           fun i j hij heq ↦ by
              refine Fin.cases ?_ (fun i' ↦ Fin.cases (fun h _ ↦ absurd h (Fin.not_lt_zero _))
                (fun j' hij' heq' ↦ v.2.1.2 i' j' (Fin.succ_lt_succ_iff.mp hij') heq') j) i hij heq
              refine Fin.cases (fun h _ ↦ absurd h (Fin.not_lt_zero _)) (fun j' _ heq' ↦ ?_) j
              have := v.2.2.1 j'; have := congrArg Fin.val heq'; simp at this; omega⟩,
          fun r ↦ Fin.cases (by simp) (fun r' ↦ by have := v.2.2.1 r'; simp; omega) r,
          by rw [Fin.sum_univ_succ, Fin.cons_zero, show extendedDeg ⟨a, by omega⟩ = 0 by
              simp [extendedDeg, ha], zero_add]; exact v.2.2.2⟩)
        (fun u ↦ ⟨u.1, u.2.1, fun r ↦ Nat.le_of_succ_le (u.2.2.1 r), u.2.2.2⟩)
      left_inv := fun u ↦ by
        dsimp only; split_ifs with h0
        · ext r; exact Fin.cases (by simp [h0]) (fun _ ↦ rfl) r
        · rfl
      right_inv := fun s ↦ by
        cases s with
        | inl v => simp only [Sum.elim_inl, Fin.cons_zero, ↓reduceDIte]; congr 1
        | inr u =>
          have hne : (u.1 0).1 ≠ a := by have := u.2.2.1 0; omega
          simp [hne] }
private lemma card_wordsFrom_pascal (k : ℕ) (hk : k ≤ 4) (m : ℕ) (w : ℤ) :
    Fintype.card (WordsFrom (4 - k) m w) =
      pascal (fun l ↦ Fintype.card (SuperWord formDeg l w)) k m := by
  induction k generalizing m with
  | zero => exact card_wordsFrom_four m w
  | succ k ih =>
    cases m with
    | zero =>
      rw [pascal, ← card_wordsFrom_four 0 w]
      exact Fintype.card_congr
        { toFun := fun u ↦ ⟨u.1, u.2.1, fun r ↦ Fin.elim0 r, u.2.2.2⟩
          invFun := fun u ↦ ⟨u.1, u.2.1, fun r ↦ Fin.elim0 r, u.2.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    | succ m =>
      rw [card_wordsFrom_step (by omega), show 4 - (k + 1) + 1 = 4 - k by omega,
        ih (by omega) m, ih (by omega) (m + 1), pascal]
private lemma extendedSuper_spaceDim_eq (c : StructConst4 K) (hc : c.IsJacobi) (m : ℕ) (w : ℤ) :
    spaceDim (extendedSuper c hc) m w =
      pascal (fun l ↦ Fintype.card (SuperWord formDeg l w)) 4 m := by
  rw [spaceDim_eq_card, show (extendedSuper c hc).deg = extendedDeg from rfl,
    ← card_wordsFrom_pascal 4 le_rfl m w]
  exact Fintype.card_congr
    { toFun := fun u ↦ ⟨u.1, u.2.1, fun _ ↦ Nat.zero_le _, u.2.2⟩
      invFun := fun u ↦ ⟨u.1, u.2.1, u.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
private lemma formDeg_le_neg_one (I : Fin 16) : formDeg I ≤ -1 := by unfold formDeg; omega
private lemma formDeg_eq_neg_one_iff (I : Fin 16) : formDeg I = -1 ↔ I = 0 := by revert I; decide
private lemma card_formDeg_neg2 : Fintype.card { I : Fin 16 // formDeg I = -2 } = 4 := by decide
private lemma card_formDeg_neg3 : Fintype.card { I : Fin 16 // formDeg I = -3 } = 6 := by decide
private lemma card_superWord_formDeg_gt {l : ℕ} {w : ℤ} (h : -(l : ℤ) < w) :
    Fintype.card (SuperWord formDeg l w) = 0 := by
  rw [Fintype.card_eq_zero_iff]; refine ⟨fun u ↦ ?_⟩
  have hsum : ∑ r : Fin l, formDeg (u.1 r) ≤ -(l : ℤ) :=
    (Finset.sum_le_sum fun r _ ↦ formDeg_le_neg_one (u.1 r)).trans (by simp)
  omega
private lemma card_superWord_formDeg_diag (l : ℕ) :
    Fintype.card (SuperWord formDeg l (-(l : ℤ))) = 1 := by
  refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ ↦ 0,
    ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ by dsimp; decide⟩, by simp [show formDeg 0 = -1 by decide]⟩,
    fun u ↦ ?_⟩
  ext i; apply congrArg Fin.val; rw [← formDeg_eq_neg_one_iff]; by_contra hne
  have hsum : ∑ r : Fin l, formDeg (u.1 r) < ∑ _r : Fin l, (-1 : ℤ) :=
    Finset.sum_lt_sum (fun r _ ↦ formDeg_le_neg_one (u.1 r))
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (formDeg_le_neg_one _) hne⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one,
    u.2.2] at hsum; omega
private lemma card_superWord_formDeg_one (w : ℤ) :
    Fintype.card (SuperWord formDeg 1 w) = Fintype.card { I : Fin 16 // formDeg I = w } :=
  Fintype.card_congr
    { toFun := fun u ↦ ⟨u.1 0, by simpa using u.2.2⟩
      invFun := fun I ↦ ⟨fun _ ↦ I.1,
        ⟨fun a b hab ↦ by omega, fun a b hab _ ↦ by omega⟩, by simpa using I.2⟩
      left_inv := fun u ↦ by ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl }
private def neg2Count : ℕ → ℕ | 1 => 4 | 2 => 1 | _ => 0
private def neg3Count : ℕ → ℕ | 1 => 6 | 2 => 4 | 3 => 1 | _ => 0
private lemma card_superWord_formDeg_neg2 (l : ℕ) :
    Fintype.card (SuperWord formDeg l (-2)) = neg2Count l := by
  match l with
  | 0 =>
    change Fintype.card (SuperWord formDeg 0 (-2)) = 0; rw [Fintype.card_eq_zero_iff]
    exact ⟨fun u ↦ (by decide : (-2 : ℤ) ≠ 0) (by simpa using u.2.2.symm)⟩
  | 1 => rw [neg2Count, card_superWord_formDeg_one, card_formDeg_neg2]
  | 2 => exact card_superWord_formDeg_diag 2
  | l + 3 => exact card_superWord_formDeg_gt (by omega)
private lemma card_superWord_formDeg_neg3 (l : ℕ) :
    Fintype.card (SuperWord formDeg l (-3)) = neg3Count l := by
  match l with
  | 0 =>
    change Fintype.card (SuperWord formDeg 0 (-3)) = 0; rw [Fintype.card_eq_zero_iff]
    exact ⟨fun u ↦ (by decide : (-3 : ℤ) ≠ 0) (by simpa using u.2.2.symm)⟩
  | 1 => rw [neg3Count, card_superWord_formDeg_one, card_formDeg_neg3]
  | 2 =>
    have hkey : ∀ u : SuperWord formDeg 2 (-3), u.1 0 = 0 ∧ formDeg (u.1 1) = -2 := fun u ↦ by
      have hsum : formDeg (u.1 0) + formDeg (u.1 1) = -3 := by simpa [Fin.sum_univ_two] using u.2.2
      have hle : u.1 0 ≤ u.1 1 := u.2.1.1 0 1 (by decide)
      have h0 := formDeg_le_neg_one (u.1 0); have h1 := formDeg_le_neg_one (u.1 1)
      have hne1 : formDeg (u.1 1) ≠ -1 := fun hf1 ↦ by
        have hz1 : u.1 1 = 0 := (formDeg_eq_neg_one_iff _).mp hf1
        have hz0 : u.1 0 = 0 := Fin.ext (by have := Fin.le_def.mp hle; rw [hz1] at this; omega)
        have := (formDeg_eq_neg_one_iff _).mpr hz0; omega
      exact ⟨(formDeg_eq_neg_one_iff _).mp (by omega), by omega⟩
    rw [neg3Count, ← card_formDeg_neg2]
    exact Fintype.card_congr
      { toFun := fun u ↦ ⟨u.1 1, (hkey u).2⟩
        invFun := fun I ↦ ⟨![0, I.1],
          ⟨fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all,
           fun a b hab heq ↦ by
            fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) |
              (change (0 : Fin 16) = I.1 at heq;
               exact absurd (by rw [heq]; exact I.2 : formDeg 0 = -2) (by decide))⟩,
          by simp [Fin.sum_univ_two, show formDeg 0 = -1 from by decide, I.2]⟩
        left_inv := fun u ↦ by ext i; fin_cases i <;> simp [(hkey u).1]
        right_inv := fun _ ↦ rfl }
  | 3 => exact card_superWord_formDeg_diag 3
  | l + 4 => exact card_superWord_formDeg_gt (by omega)

/-- Exact weight `-2` common chain-space dimensions of the 20-dimensional extended superalgebra:
`m = 1, 2, 3, 4, 5, 6 ↦ 4, 17, 28, 22, 8, 1` (and `0` for `m = 0, 7`). -/
theorem extendedSuper_spaceDim_wtNeg2 (c : StructConst4 K) (hc : c.IsJacobi) :
    spaceDim (extendedSuper c hc) 0 (-2) = 0 ∧ spaceDim (extendedSuper c hc) 1 (-2) = 4 ∧
    spaceDim (extendedSuper c hc) 2 (-2) = 17 ∧ spaceDim (extendedSuper c hc) 3 (-2) = 28 ∧
    spaceDim (extendedSuper c hc) 4 (-2) = 22 ∧ spaceDim (extendedSuper c hc) 5 (-2) = 8 ∧
    spaceDim (extendedSuper c hc) 6 (-2) = 1 ∧ spaceDim (extendedSuper c hc) 7 (-2) = 0 := by
  simp only [extendedSuper_spaceDim_eq, card_superWord_formDeg_neg2]; decide

/-- Exact weight `-3` common chain-space dimensions of the 20-dimensional extended superalgebra:
`m = 1, 2, 3, 4, 5, 6, 7 ↦ 6, 28, 53, 52, 28, 8, 1` (and `0` for `m = 0, 8`). -/
theorem extendedSuper_spaceDim_wtNeg3 (c : StructConst4 K) (hc : c.IsJacobi) :
    spaceDim (extendedSuper c hc) 0 (-3) = 0 ∧ spaceDim (extendedSuper c hc) 1 (-3) = 6 ∧
    spaceDim (extendedSuper c hc) 2 (-3) = 28 ∧ spaceDim (extendedSuper c hc) 3 (-3) = 53 ∧
    spaceDim (extendedSuper c hc) 4 (-3) = 52 ∧ spaceDim (extendedSuper c hc) 5 (-3) = 28 ∧
    spaceDim (extendedSuper c hc) 6 (-3) = 8 ∧ spaceDim (extendedSuper c hc) 7 (-3) = 1 ∧
    spaceDim (extendedSuper c hc) 8 (-3) = 0 := by
  simp only [extendedSuper_spaceDim_eq, card_superWord_formDeg_neg3]; decide
end Table3SpaceDims

/-! ### Refutation of Weight `-3` Type 2 vs. Type 4 Distinction -/

section Table3Refutation
variable {K : Type*} [Field K]

/-- Every generic Type 2 Lie algebra (`c144 ≠ 0`, `c144 * c234 - c244 ≠ 0`) has identical
extended-superalgebra cycle dimensions `kerDim` in every degree `m` and every weight `w` to its
isomorphic Type 4 image. -/
theorem extendedSuper_type2_kerDim_eq_type4 (c143 c144 c234 c244 : K)
    (h2 : (2 : K) ≠ 0) (hc144 : c144 ≠ 0) (hA : c144 * c234 - c244 ≠ 0) (m : ℕ) (w : ℤ) :
    kerDim (extendedSuper (type2Struct c143 c144 c234 c244)
      (type2_isJacobi c143 c144 c234 c244 h2 hc144)) m w =
    kerDim (extendedSuper
      (type4Struct (-(c144 ^ 2 + 4 * c143) / c144 ^ 2) (1 / (c144 * c234 - c244)) 1)
      (type4_isJacobi _ _ _)) m w :=
  extendedSuper_kerDim_eq (type2_iso_type4 c143 c144 c234 c244 h2 hc144 hA) h2 m w

/-- Every generic Type 2 Lie algebra (`c144 ≠ 0`, `c144 * c234 - c244 ≠ 0`) has identical
extended-superalgebra Betti numbers `betti` in every degree `m` and every weight `w` to its
isomorphic Type 4 image. -/
theorem extendedSuper_type2_betti_eq_type4 (c143 c144 c234 c244 : K)
    (h2 : (2 : K) ≠ 0) (hc144 : c144 ≠ 0) (hA : c144 * c234 - c244 ≠ 0) (m : ℕ) (w : ℤ) :
    betti (extendedSuper (type2Struct c143 c144 c234 c244)
      (type2_isJacobi c143 c144 c234 c244 h2 hc144)) m w =
    betti (extendedSuper
      (type4Struct (-(c144 ^ 2 + 4 * c143) / c144 ^ 2) (1 / (c144 * c234 - c244)) 1)
      (type4_isJacobi _ _ _)) m w :=
  extendedSuper_betti_eq (type2_iso_type4 c143 c144 c234 c244 h2 hc144 hA) h2 m w

/-- Refutation of the claimed weight `-3` Type 2 vs. Type 4 homology distinction: over any field
`K` with `(2 : K) ≠ 0` and any generic Type 2 parameters (`c144 ≠ 0`, `c144 * c234 - c244 ≠ 0`),
Type 2 and its isomorphic Type 4 image cannot attain the distinct `kerDim` (`28` vs. `29` at
`m = 3`) or `betti` (`0` vs. `1` at `m = 2`, or `1` vs. `2` at `m = 3`) entries in weight `-3`. -/
theorem table3_wt3_type2_vs_type4_impossible (c143 c144 c234 c244 : K)
    (h2 : (2 : K) ≠ 0) (hc144 : c144 ≠ 0) (hA : c144 * c234 - c244 ≠ 0) :
    ¬ (kerDim (extendedSuper (type2Struct c143 c144 c234 c244)
          (type2_isJacobi c143 c144 c234 c244 h2 hc144)) 3 (-3) = 28 ∧
        kerDim (extendedSuper
          (type4Struct (-(c144 ^ 2 + 4 * c143) / c144 ^ 2) (1 / (c144 * c234 - c244)) 1)
          (type4_isJacobi _ _ _)) 3 (-3) = 29) ∧
    ¬ (betti (extendedSuper (type2Struct c143 c144 c234 c244)
          (type2_isJacobi c143 c144 c234 c244 h2 hc144)) 2 (-3) = 0 ∧
        betti (extendedSuper
          (type4Struct (-(c144 ^ 2 + 4 * c143) / c144 ^ 2) (1 / (c144 * c234 - c244)) 1)
          (type4_isJacobi _ _ _)) 2 (-3) = 1) ∧
    ¬ (betti (extendedSuper (type2Struct c143 c144 c234 c244)
          (type2_isJacobi c143 c144 c234 c244 h2 hc144)) 3 (-3) = 1 ∧
        betti (extendedSuper
          (type4Struct (-(c144 ^ 2 + 4 * c143) / c144 ^ 2) (1 / (c144 * c234 - c244)) 1)
          (type4_isJacobi _ _ _)) 3 (-3) = 2) := by
  refine ⟨fun ⟨h1, h2'⟩ ↦ ?_, fun ⟨h1, h2'⟩ ↦ ?_, fun ⟨h1, h2'⟩ ↦ ?_⟩
  · have := extendedSuper_type2_kerDim_eq_type4 c143 c144 c234 c244 h2 hc144 hA 3 (-3); omega
  · have := extendedSuper_type2_betti_eq_type4 c143 c144 c234 c244 h2 hc144 hA 2 (-3); omega
  · have := extendedSuper_type2_betti_eq_type4 c143 c144 c234 c244 h2 hc144 hA 3 (-3); omega
end Table3Refutation

end Papers.arxiv_2212_14495
