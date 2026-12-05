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

public import Papers.arxiv_2212_14495.Defs
public import Papers.arxiv_2212_14495.SuperHomology
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Concrete Exterior Algebra, Chevalley–Eilenberg Coboundary, and Lie Derivative on `K⁴`
Constructs the concrete 16-dimensional exterior algebra `Λ•(K⁴)` (and `Λ•(K⁴)*`) indexed by 4-bit
masks `I : Fin 16`, with wedge product `extMul`, interior product `extInterior`, functorial
exterior power `extLift`, Chevalley–Eilenberg coboundary `ceDeriv` (`d² = 0`, naturality), and
Lie derivative `lieDeriv` (`L_v = d ∘ ι_v + ι_v ∘ d`, grading, derivation, `L_v ∘ d = d ∘ L_v`,
`L_{[v, w]} = [L_v, L_w]`, naturality). All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_14495

open Matrix

/-! ### Bitmask Combinatorics on `Fin 16` -/
section BitmaskCombinatorics
/-- Bit `p ∈ {0, 1, 2, 3}` of a 4-bit basis mask `I : Fin 16`. -/
@[expose] def extMem (p : Fin 4) (I : Fin 16) : Bool := (I.1 >>> p.1) % 2 == 1
/-- Degree (number of set bits, `0..4`) of a basis mask `I : Fin 16`. -/
@[expose] def extCard (I : Fin 16) : ℕ :=
  (if extMem 0 I then 1 else 0) + (if extMem 1 I then 1 else 0) +
  (if extMem 2 I then 1 else 0) + (if extMem 3 I then 1 else 0)
/-- Singleton basis mask `{p}` corresponding to the basis 1-vector/1-form `e_p` / `z_p`. -/
@[expose] def extSingleton (p : Fin 4) : Fin 16 := ⟨1 <<< p.1, by fin_cases p <;> decide⟩
/-- Number of inversion pairs `p > q` with `p ∈ I` and `q ∈ J`. -/
@[expose] def extInvCount (I J : Fin 16) : ℕ :=
  (if extMem 1 I && extMem 0 J then 1 else 0) + (if extMem 2 I && extMem 0 J then 1 else 0) +
  (if extMem 2 I && extMem 1 J then 1 else 0) + (if extMem 3 I && extMem 0 J then 1 else 0) +
  (if extMem 3 I && extMem 1 J then 1 else 0) + (if extMem 3 I && extMem 2 J then 1 else 0)
/-- Sign of `e_I ∧ e_J`: `0` if `I` and `J` overlap, else `(-1)^(extInvCount I J)`. -/
@[expose] def extWedgeSign (I J : Fin 16) : ℤ :=
  if (I.1 &&& J.1) ≠ 0 then 0 else if extInvCount I J % 2 = 0 then 1 else -1
/-- Bitwise union of two 4-bit basis masks `I, J : Fin 16`. -/
@[expose] def extWedgeUnion (I J : Fin 16) : Fin 16 :=
  ⟨I.1 ||| J.1, Nat.or_lt_two_pow (n := 4) I.2 J.2⟩
/-- Sign of `ι_{e_p}(e_I)`: `(-1)^(#{q < p | q ∈ I})` if `p ∈ I`, else `0`. -/
@[expose] def extInteriorSign (p : Fin 4) (I : Fin 16) : ℤ :=
  if !extMem p I then 0
  else if ((if (0 : ℕ) < p.1 && extMem 0 I then 1 else 0) +
      (if (1 : ℕ) < p.1 && extMem 1 I then 1 else 0) +
      (if (2 : ℕ) < p.1 && extMem 2 I then 1 else 0)) % 2 = 0 then 1 else -1
/-- Remove bit `p` from a 4-bit basis mask `I : Fin 16`. -/
@[expose] def extInteriorRem (p : Fin 4) (I : Fin 16) : Fin 16 :=
  ⟨I.1 &&& (15 ^^^ (1 <<< p.1)), Nat.lt_of_le_of_lt Nat.and_le_left I.2⟩
private lemma extWedgeUnion_assoc (I J L : Fin 16) :
    extWedgeUnion (extWedgeUnion I J) L = extWedgeUnion I (extWedgeUnion J L) :=
  Fin.ext (Nat.or_assoc I.1 J.1 L.1)
private lemma extWedgeUnion_comm (I J : Fin 16) : extWedgeUnion I J = extWedgeUnion J I :=
  Fin.ext (Nat.or_comm I.1 J.1)
private lemma extWedgeUnion_zero_left (I : Fin 16) : extWedgeUnion 0 I = I :=
    Fin.ext (Nat.zero_or _)
private lemma extWedgeUnion_zero_right (I : Fin 16) : extWedgeUnion I 0 = I :=
    Fin.ext (Nat.or_zero _)
private lemma extWedgeSign_assoc (I J L : Fin 16) :
    extWedgeSign I J * extWedgeSign (extWedgeUnion I J) L =
      extWedgeSign J L * extWedgeSign I (extWedgeUnion J L) := by fin_cases I <;> decide +revert
private lemma extWedgeSign_comm (I J : Fin 16) :
    extWedgeSign J I = (-1 : ℤ) ^ (extCard I * extCard J) * extWedgeSign I J := by decide +revert
private lemma extCard_wedgeUnion_of_ne_zero (I J : Fin 16) (h : extWedgeSign I J ≠ 0) :
    extCard (extWedgeUnion I J) = extCard I + extCard J := by revert I J h; decide
private lemma extCard_interiorRem_of_ne_zero (p : Fin 4) (I : Fin 16)
    (h : extInteriorSign p I ≠ 0) : extCard (extInteriorRem p I) + 1 = extCard I := by
  revert p I h; decide
private lemma extInterior_comm_sign (p q : Fin 4) (I : Fin 16) :
    extInteriorSign p I * extInteriorSign q (extInteriorRem p I) =
      -(extInteriorSign q I * extInteriorSign p (extInteriorRem q I)) := by decide +revert
private lemma extInteriorRem_comm (p q : Fin 4) (I : Fin 16) :
    extInteriorRem q (extInteriorRem p I) = extInteriorRem p (extInteriorRem q I) := by
  decide +revert
private lemma extInteriorSign_singleton (p q : Fin 4) :
    extInteriorSign p (extSingleton q) = if p = q then 1 else 0 := by decide +revert
private lemma extInteriorRem_singleton (p : Fin 4) : extInteriorRem p (extSingleton p) = 0 := by
  decide +revert
private lemma extCard_singleton (p : Fin 4) : extCard (extSingleton p) = 1 := by decide +revert
private lemma extWedgeSign_singleton_comm (p q : Fin 4) :
    extWedgeSign (extSingleton q) (extSingleton p) =
      -extWedgeSign (extSingleton p) (extSingleton q) := by decide +revert
private lemma extInterior_extMul_coeff (p : Fin 4) (I J L : Fin 16) :
    (if L = extInteriorRem p (extWedgeUnion I J) then
      extWedgeSign I J * extInteriorSign p (extWedgeUnion I J) else 0) =
    (if L = extWedgeUnion (extInteriorRem p I) J then
      extInteriorSign p I * extWedgeSign (extInteriorRem p I) J else 0) +
    (-1 : ℤ) ^ extCard I * (if L = extWedgeUnion I (extInteriorRem p J) then
      extInteriorSign p J * extWedgeSign I (extInteriorRem p J) else 0) := by
  fin_cases p <;> fin_cases I <;> decide +revert
end BitmaskCombinatorics

/-! ### Exterior Algebra `Λ•(K⁴)` on `Fin 16 → K` -/
section ExteriorAlgebra
variable {K : Type*} [CommRing K]
private lemma fin4_eq_sum_stdVec (v : Fin 4 → K) : v = ∑ p : Fin 4, v p • stdVec p := by
  ext q; simp [stdVec_apply]
private lemma sum_fin4_skew {V : Type*} [AddCommGroup V] (f : Fin 4 → Fin 4 → V)
    (hd : ∀ p, f p p = 0) (hs : ∀ p q, f p q + f q p = 0) :
    ∑ p : Fin 4, ∑ q : Fin 4, f p q = 0 := by
  simp only [Fin.sum_univ_four, hd, zero_add, add_zero]
  calc _ = (f 0 1 + f 1 0) + (f 0 2 + f 2 0) + (f 0 3 + f 3 0) +
           (f 1 2 + f 2 1) + (f 1 3 + f 3 1) + (f 2 3 + f 3 2) := by abel
    _ = 0 := by rw [hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3]; abel
private lemma sum_fin4_lt {V : Type*} [AddCommMonoid V] (f : Fin 4 → Fin 4 → V) :
    (∑ i : Fin 4, ∑ j : Fin 4, if i < j then f i j else 0) =
      f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3 := by
  simp only [Fin.sum_univ_four, Fin.lt_def]; norm_num; simp only [add_assoc]
/-- Unit `1 = e_∅` of the exterior algebra `Fin 16 → K`. -/
def extOne : Fin 16 → K := Pi.single 0 1
lemma extOne_def : (extOne : Fin 16 → K) = Pi.single 0 1 := by unfold extOne; rfl
@[simp] lemma extOne_apply (I : Fin 16) : (extOne : Fin 16 → K) I = if I = 0 then 1 else 0 := by
  rw [extOne_def, Pi.single_apply]
/-- Canonical embedding of `K⁴` as degree-1 elements of `Fin 16 → K`. -/
def extVec (v : Fin 4 → K) : Fin 16 → K := ∑ p : Fin 4, v p • Pi.single (extSingleton p) 1
lemma extVec_def (v : Fin 4 → K) : extVec v = ∑ p : Fin 4, v p • Pi.single (extSingleton p) 1 := by
  unfold extVec; rfl
lemma extVec_add (v w : Fin 4 → K) : extVec (v + w) = extVec v + extVec w := by
  simp only [extVec_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]
lemma extVec_smul (a : K) (v : Fin 4 → K) : extVec (a • v) = a • extVec v := by
  simp only [extVec_def, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
@[simp] lemma extVec_stdVec (p : Fin 4) :
    extVec (stdVec p : Fin 4 → K) = Pi.single (extSingleton p) 1 := by
  rw [extVec_def, Finset.sum_eq_single_of_mem p (Finset.mem_univ p)
    fun _ _ h ↦ by simp [stdVec_apply, h]]; simp [stdVec_apply]
/-- `K`-bilinear exterior (wedge) product on `Fin 16 → K`. -/
def extMul : (Fin 16 → K) →ₗ[K] (Fin 16 → K) →ₗ[K] (Fin 16 → K) :=
  LinearMap.mk₂ K
    (fun a b ↦ ∑ I : Fin 16, ∑ J : Fin 16,
      (a I * b J * (extWedgeSign I J : K)) • Pi.single (extWedgeUnion I J) 1)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.smul_sum, smul_smul])
    (fun _ _ _ ↦ by simp only [Pi.add_apply, mul_add, add_mul, add_smul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring)
lemma extMul_apply (a b : Fin 16 → K) :
    extMul a b = ∑ I : Fin 16, ∑ J : Fin 16,
      (a I * b J * (extWedgeSign I J : K)) • Pi.single (extWedgeUnion I J) 1 := by
  unfold extMul; rfl
@[simp] lemma extMul_single (I J : Fin 16) :
    extMul (Pi.single I (1 : K)) (Pi.single J 1) =
      (extWedgeSign I J : K) • Pi.single (extWedgeUnion I J) 1 := by
  rw [extMul_apply, Finset.sum_eq_single_of_mem I (Finset.mem_univ I)
      (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Pi.single_eq_of_ne h]),
    Finset.sum_eq_single_of_mem J (Finset.mem_univ J) fun _ _ h ↦ by simp [Pi.single_eq_of_ne h]]
  simp
private lemma fin16_eq_sum_single (a : Fin 16 → K) : a = ∑ I : Fin 16, a I • Pi.single I 1 := by
  ext L; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
private lemma linearMap_ext_single {V : Type*} [AddCommGroup V] [Module K V]
    {f g : (Fin 16 → K) →ₗ[K] V}
    (h : ∀ I : Fin 16, f (Pi.single I 1) = g (Pi.single I 1)) : f = g :=
  LinearMap.ext fun a ↦ by
    conv_lhs => rw [fin16_eq_sum_single a, map_sum]
    conv_rhs => rw [fin16_eq_sum_single a, map_sum]
    exact Finset.sum_congr rfl fun I _ ↦ by rw [map_smul, map_smul, h I]
private lemma pure_grade_map {f : (Fin 16 → K) →ₗ[K] (Fin 16 → K)} {k₁ k₂ : ℕ}
    (hf : ∀ I J, extCard I = k₁ → f (Pi.single I 1) J ≠ 0 → extCard J = k₂)
    {a : Fin 16 → K} (ha : ∀ I, a I ≠ 0 → extCard I = k₁) {J : Fin 16} (hJ : f a J ≠ 0) :
    extCard J = k₂ := by
  by_contra hne; apply hJ; rw [fin16_eq_sum_single a, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun I _ ↦ ?_; rw [map_smul, Pi.smul_apply, smul_eq_mul]
  by_cases haI : a I = 0; · simp [haI]
  by_cases hfI : f (Pi.single I 1) J = 0; · simp [hfI]
  exact (hne (hf I J (ha I haI) hfI)).elim
private lemma graded_leibniz_pure {D : (Fin 16 → K) →ₗ[K] (Fin 16 → K)}
    (hD : ∀ I y, D (extMul (Pi.single I 1) y) =
      extMul (D (Pi.single I 1)) y + ((-1 : ℤ) ^ extCard I) • extMul (Pi.single I 1) (D y))
    {k : ℕ} {a : Fin 16 → K} (ha : ∀ I, a I ≠ 0 → extCard I = k) (b : Fin 16 → K) :
    D (extMul a b) = extMul (D a) b + ((-1 : ℤ) ^ k) • extMul a (D b) := by
  rw [fin16_eq_sum_single a]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  by_cases haI : a I = 0; · simp [haI]
  rw [hD, ha I haI, smul_add, smul_comm (a I)]
/-- Associativity of the wedge product `extMul`. -/
theorem extMul_assoc (a b c : Fin 16 → K) : extMul (extMul a b) c = extMul a (extMul b c) := by
  have h0 (I J L : Fin 16) : extMul (extMul (Pi.single I (1 : K)) (Pi.single J 1)) (Pi.single L 1) =
      extMul (Pi.single I 1) (extMul (Pi.single J 1) (Pi.single L 1)) := by
    simp only [extMul_single, map_smul, LinearMap.smul_apply, smul_smul, extWedgeUnion_assoc,
      ← Int.cast_mul, extWedgeSign_assoc]
  have h1 (I J : Fin 16) (c : Fin 16 → K) := congrArg (· c) (linearMap_ext_single
    (f := extMul (extMul (Pi.single I 1) (Pi.single J 1)))
    (g := (extMul (Pi.single I 1)).comp (extMul (Pi.single J 1))) (h0 I J))
  have h2 (I : Fin 16) (b c : Fin 16 → K) := congrArg (· b) (linearMap_ext_single
    (f := (extMul.flip c).comp (extMul (Pi.single I 1)))
    (g := (extMul (Pi.single I 1)).comp (extMul.flip c)) (fun J ↦ h1 I J c))
  exact congrArg (· a) (linearMap_ext_single (f := (extMul.flip c).comp (extMul.flip b))
    (g := extMul.flip (extMul b c)) (fun I ↦ h2 I b c))
/-- Left unit law for `extMul`. -/
@[simp] theorem extMul_one_left (a : Fin 16 → K) : extMul extOne a = a :=
  congrArg (· a) (linearMap_ext_single (f := extMul extOne) (g := LinearMap.id) fun I ↦ by
    simp [extOne_def, (by decide : ∀ I : Fin 16, extWedgeSign 0 I = 1) I, extWedgeUnion_zero_left])
/-- Right unit law for `extMul`. -/
@[simp] theorem extMul_one_right (a : Fin 16 → K) : extMul a extOne = a :=
  congrArg (· a) (linearMap_ext_single (f := extMul.flip extOne) (g := LinearMap.id) fun I ↦ by
    simp [extOne_def, (by decide : ∀ I : Fin 16, extWedgeSign I 0 = 1) I, extWedgeUnion_zero_right])
/-- Graded commutativity of `extMul` on basis elements. -/
theorem extMul_single_comm (I J : Fin 16) :
    extMul (Pi.single J (1 : K)) (Pi.single I 1) =
      ((-1 : ℤ) ^ (extCard I * extCard J)) • extMul (Pi.single I (1 : K)) (Pi.single J 1) := by
  simp only [extMul_single, extWedgeUnion_comm J I]
  rw [extWedgeSign_comm I J, Int.cast_mul, mul_smul, Int.cast_smul_eq_zsmul]
/-- Skew-symmetry of `extMul` on degree-1 vectors `extVec`. -/
theorem extMul_extVec_comm (v w : Fin 4 → K) :
    extMul (extVec w) (extVec v) = -extMul (extVec v) (extVec w) := by
  simp only [extVec_def, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Finset.smul_sum, extMul_single, smul_smul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [extWedgeUnion_comm (extSingleton q), extWedgeSign_singleton_comm p q, Int.cast_neg,
    ← neg_smul]; congr 1; ring
/-- Alternating property `extVec v ∧ extVec v = 0` over any commutative ring `K`. -/
theorem extMul_extVec_self (v : Fin 4 → K) : extMul (extVec v) (extVec v) = 0 := by
  simp only [extVec_def, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Finset.smul_sum, extMul_single, smul_smul]
  refine sum_fin4_skew (V := Fin 16 → K) _ (fun p ↦ by
      simp [(by decide : ∀ p : Fin 4, extWedgeSign (extSingleton p) (extSingleton p) = 0) p])
    fun p q ↦ ?_
  rw [extWedgeUnion_comm (extSingleton q), extWedgeSign_singleton_comm p q, Int.cast_neg,
    ← add_smul,
    show v p * (v q * -(extWedgeSign (extSingleton p) (extSingleton q) : K)) +
      v q * (v p * (extWedgeSign (extSingleton p) (extSingleton q) : K)) = 0 by ring, zero_smul]
/-- Grading compatibility of `extMul`: wedging pure degree `k₁` and `k₂` yields degree `k₁ + k₂`. -/
lemma extMul_grade {k₁ k₂ : ℕ} {a b : Fin 16 → K}
    (ha : ∀ I, a I ≠ 0 → extCard I = k₁) (hb : ∀ J, b J ≠ 0 → extCard J = k₂)
    {L : Fin 16} (hL : extMul a b L ≠ 0) : extCard L = k₁ + k₂ := by
  by_contra hne; apply hL; rw [extMul_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
    mul_zero]
  refine Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun J _ ↦ ?_; split_ifs with hIJ
  · by_cases haI : a I = 0; · simp [haI]
    by_cases hbJ : b J = 0; · simp [hbJ]
    by_cases hs : extWedgeSign I J = 0; · simp [hs]
    exact (hne (by rw [hIJ, extCard_wedgeUnion_of_ne_zero I J hs, ha I haI, hb J hbJ])).elim
  · rfl
/-- Interior product (contraction) `ι_v : Λ•(K⁴)* →ₗ[K] Λ•(K⁴)*` with `v ∈ K⁴`. -/
def extInterior (v : Fin 4 → K) : (Fin 16 → K) →ₗ[K] (Fin 16 → K) where
  toFun a := ∑ I : Fin 16, ∑ p : Fin 4,
    (a I * v p * (extInteriorSign p I : K)) • Pi.single (extInteriorRem p I) 1
  map_add' _ _ := by simp only [Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.smul_sum, smul_smul]
lemma extInterior_apply (v : Fin 4 → K) (a : Fin 16 → K) :
    extInterior v a = ∑ I : Fin 16, ∑ p : Fin 4,
      (a I * v p * (extInteriorSign p I : K)) • Pi.single (extInteriorRem p I) 1 := by
  unfold extInterior; rfl
@[simp] lemma extInterior_single (v : Fin 4 → K) (I : Fin 16) :
    extInterior v (Pi.single I 1) =
      ∑ p : Fin 4, (v p * (extInteriorSign p I : K)) • Pi.single (extInteriorRem p I) 1 := by
  rw [extInterior_apply, Finset.sum_eq_single_of_mem I (Finset.mem_univ I)
    fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Pi.single_eq_of_ne h]]; simp
lemma extInterior_stdVec_single (p : Fin 4) (I : Fin 16) :
    extInterior (stdVec p : Fin 4 → K) (Pi.single I 1) =
      (extInteriorSign p I : K) • Pi.single (extInteriorRem p I) 1 := by
  rw [extInterior_single, Finset.sum_eq_single_of_mem p (Finset.mem_univ p)
    fun _ _ h ↦ by simp [stdVec_apply, h]]; simp [stdVec_apply]
@[simp] lemma extInterior_extOne (v : Fin 4 → K) : extInterior v extOne = 0 := by
  rw [extOne_def, extInterior_single]
  exact Finset.sum_eq_zero fun p _ ↦ by simp [(by decide : ∀ p : Fin 4, extInteriorSign p 0 = 0) p]
/-- Interior product of a vector with a 1-form equals their dot product times `extOne`. -/
theorem extInterior_extVec (v w : Fin 4 → K) :
    extInterior v (extVec w) = (∑ p : Fin 4, v p * w p) • extOne := by
  rw [extVec_def, map_sum, Finset.sum_smul]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, extInterior_single, Finset.sum_eq_single_of_mem q (Finset.mem_univ q)
    fun _ _ h ↦ by simp [extInteriorSign_singleton, h]]
  simp only [extInteriorSign_singleton, ↓reduceIte, Int.cast_one, mul_one,
    extInteriorRem_singleton, extOne_def, smul_smul, mul_comm (w q) (v q)]
/-- Grading shift of `extInterior`: lowers pure degree by `1`. -/
lemma extInterior_grade (v : Fin 4 → K) {I J : Fin 16}
    (h : extInterior v (Pi.single I 1) J ≠ 0) : extCard J + 1 = extCard I := by
  by_contra hne; apply h; rw [extInterior_single]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
    mul_zero]
  refine Finset.sum_eq_zero fun p _ ↦ ?_; split_ifs with hp
  · by_cases hs : extInteriorSign p I = 0; · simp [hs]
    exact (hne (hp ▸ extCard_interiorRem_of_ne_zero p I hs)).elim
  · rfl
private lemma extInterior_stdVec_addBit (p : Fin 4) (I : Fin 16) (h : extMem p I = false)
    (ω : Fin 16 → K) : extInterior (stdVec p) ω I =
      (extInteriorSign p (extWedgeUnion (extSingleton p) I) : K) *
        ω (extWedgeUnion (extSingleton p) I) := by
  conv_lhs => rw [fin16_eq_sum_single ω]
  simp only [map_sum, map_smul, extInterior_stdVec_single, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single_of_mem (extWedgeUnion (extSingleton p) I) (Finset.mem_univ _)
      (fun J _ hJ ↦ by
        split_ifs with hrem
        · simp [(by decide : ∀ p : Fin 4, ∀ I J : Fin 16, extMem p I = false →
            J ≠ extWedgeUnion (extSingleton p) I → I = extInteriorRem p J →
            extInteriorSign p J = 0) p I J h hJ hrem]
        · rfl),
    ite_eq_left_iff.mpr fun hn ↦ (hn (show I = extInteriorRem p
      (extWedgeUnion (extSingleton p) I) by revert p I h; decide)).elim, mul_comm]
private lemma extInterior_eval1 (ω : Fin 16 → K) (m : Fin 4) :
    extInterior (stdVec m) ω 0 = ω (extSingleton m) := by
  have h := (by decide : ∀ p : Fin 4, extMem p 0 = false ∧ extInteriorSign p (extSingleton p) = 1) m
  rw [extInterior_stdVec_addBit m 0 h.1, extWedgeUnion_zero_right, h.2]; simp
private lemma extInterior_eval2 (ω : Fin 16 → K) {a b : Fin 4} (hab : a < b) :
    extInterior (stdVec b) (extInterior (stdVec a) ω) 0 =
      ω (extWedgeUnion (extSingleton a) (extSingleton b)) := by
  have h := (by decide : ∀ a b : Fin 4, a < b → extMem a (extSingleton b) = false ∧
    extInteriorSign a (extWedgeUnion (extSingleton a) (extSingleton b)) = 1) a b hab
  rw [extInterior_eval1, extInterior_stdVec_addBit a _ h.1, h.2]; simp
private lemma extInterior_eval3 (ω : Fin 16 → K) {a b d : Fin 4} (hab : a < b) (hbd : b < d) :
    extInterior (stdVec d) (extInterior (stdVec b) (extInterior (stdVec a) ω)) 0 =
      ω (extWedgeUnion (extSingleton a) (extWedgeUnion (extSingleton b) (extSingleton d))) := by
  have h := (by decide : ∀ a b d : Fin 4, a < b → b < d →
    extMem a (extWedgeUnion (extSingleton b) (extSingleton d)) = false ∧
    extInteriorSign a (extWedgeUnion (extSingleton a)
      (extWedgeUnion (extSingleton b) (extSingleton d))) = 1) a b d hab hbd
  rw [extInterior_eval2 _ hbd, extInterior_stdVec_addBit a _ h.1, h.2]; simp
/-- Graded Leibniz rule for `extInterior`. -/
theorem extInterior_extMul (v : Fin 4 → K) (I : Fin 16) (y : Fin 16 → K) :
    extInterior v (extMul (Pi.single I 1) y) =
      extMul (extInterior v (Pi.single I 1)) y +
        ((-1 : ℤ) ^ extCard I) • extMul (Pi.single I 1) (extInterior v y) := by
  refine congrArg (· y) (linearMap_ext_single
    (f := (extInterior v).comp (extMul (Pi.single I 1)))
    (g := extMul (extInterior v (Pi.single I 1)) +
      ((-1 : ℤ) ^ extCard I) • (extMul (Pi.single I 1)).comp (extInterior v)) fun J ↦ ?_)
  ext L; simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, extMul_single,
    map_smul, extInterior_single, LinearMap.sum_apply, map_sum, Pi.add_apply, Finset.sum_apply,
    ← Int.cast_smul_eq_zsmul K, Int.cast_pow, Int.cast_neg, Int.cast_one, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hc := congrArg (Int.cast (R := K)) (extInterior_extMul_coeff p I J L)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ite, Int.cast_zero, Int.cast_pow, Int.cast_neg,
    Int.cast_one] at hc
  split_ifs at hc ⊢ <;> linear_combination v p * hc
/-- Interior product squares to zero: `ι_v ∘ ι_v = 0`. -/
theorem extInterior_comp_self (v : Fin 4 → K) : extInterior v ∘ₗ extInterior v = 0 :=
  linearMap_ext_single fun I ↦ by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, extInterior_single, map_sum, map_smul,
      Finset.smul_sum, smul_smul]
    refine sum_fin4_skew (V := Fin 16 → K) _ (fun p ↦ ?_) (fun p q ↦ ?_)
    · rw [show v p * (extInteriorSign p I : K) * (v p * (extInteriorSign p (extInteriorRem p I) :
        K)) = v p * v p * ((extInteriorSign p I * extInteriorSign p (extInteriorRem p I) : ℤ) : K)
        by push_cast; ring, show extInteriorSign p I * extInteriorSign p (extInteriorRem p I) = 0
        by have := extInterior_comm_sign p p I; omega, Int.cast_zero, mul_zero, zero_smul]
    · rw [extInteriorRem_comm p q I, ← add_smul, show v p * (extInteriorSign p I : K) * (v q *
        (extInteriorSign q (extInteriorRem p I) : K)) + v q * (extInteriorSign q I : K) * (v p *
        (extInteriorSign p (extInteriorRem q I) : K)) = v p * v q * (((extInteriorSign p I *
        extInteriorSign q (extInteriorRem p I) + extInteriorSign q I * extInteriorSign p
        (extInteriorRem q I) : ℤ) : K)) by push_cast; ring, extInterior_comm_sign p q I,
        neg_add_cancel, Int.cast_zero, mul_zero, zero_smul]
end ExteriorAlgebra

/-! ### Functorial Exterior Power `extLift` -/
section FunctorialLift
variable {K : Type*} [CommRing K]
private def extFactor (u : Fin 4 → Fin 4 → K) (p : Fin 4) (I : Fin 16) : Fin 16 → K :=
  if extMem p I then extVec (u p) else extOne
/-- Ordered exterior product `⋀_{p ∈ I} extVec (u p)` in increasing order `p = 0, 1, 2, 3`. -/
def extProd (u : Fin 4 → Fin 4 → K) (I : Fin 16) : Fin 16 → K :=
  extMul (extFactor u 0 I)
    (extMul (extFactor u 1 I) (extMul (extFactor u 2 I) (extFactor u 3 I)))
private lemma extFactor_grade (u : Fin 4 → Fin 4 → K) (p : Fin 4) (I L : Fin 16)
    (hL : extFactor u p I L ≠ 0) : extCard L = if extMem p I then 1 else 0 := by
  unfold extFactor at hL; split_ifs at hL with hm
  · by_contra hne; apply hL; rw [extVec_def]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero]
    exact Finset.sum_eq_zero fun q _ ↦ by
      split_ifs with hq; · exact (hne (by rw [hq, extCard_singleton]; simp [hm])).elim
      · rfl
  · rw [extOne_apply] at hL; split_ifs at hL with h0
    · rw [h0, show extCard 0 = 0 from rfl]; simp [hm]
    · exact (hL rfl).elim
private lemma extMul_extVec_swap (u : Fin 4 → Fin 4 → K) (p q : Fin 4) (J : Fin 16)
    (a : Fin 16 → K) : extMul (extVec (u p)) (extMul (extFactor u q J) a) =
      (if extMem q J then (-1 : K) else 1) • extMul (extFactor u q J) (extMul (extVec (u p)) a)
        := by
  unfold extFactor; split_ifs
  · rw [← extMul_assoc, extMul_extVec_comm, map_neg, LinearMap.neg_apply, neg_one_smul,
    extMul_assoc]
  · rw [extMul_one_left, extMul_one_left, one_smul]
private lemma extFactor_union (u : Fin 4 → Fin 4 → K) (p q : Fin 4) (J : Fin 16) :
    extFactor u q (extWedgeUnion (extSingleton p) J) =
      if q = p then extVec (u p) else extFactor u q J := by
  split_ifs with h
  · subst h; simp only [extFactor, show extMem q (extWedgeUnion (extSingleton q) J) = true by
      revert q J; decide, ↓reduceIte]
  · simp only [extFactor, show extMem q (extWedgeUnion (extSingleton p) J) = extMem q J by
      revert p q J h; decide]
private lemma extWedgeSign_singleton_cast (p : Fin 4) (J : Fin 16) (h : extMem p J ≠ true) :
    (extWedgeSign (extSingleton p) J : K) =
      (if (0 : ℕ) < p.1 && extMem 0 J then (-1 : K) else 1) *
      (if (1 : ℕ) < p.1 && extMem 1 J then -1 else 1) *
      (if (2 : ℕ) < p.1 && extMem 2 J then -1 else 1) := by
  rw [(by revert p J h; decide : extWedgeSign (extSingleton p) J =
    (if (0 : ℕ) < p.1 && extMem 0 J then (-1 : ℤ) else 1) *
      (if (1 : ℕ) < p.1 && extMem 1 J then -1 else 1) *
      (if (2 : ℕ) < p.1 && extMem 2 J then -1 else 1)), Int.cast_mul, Int.cast_mul]
  split_ifs <;> simp
private lemma extMul_extVec_extProd (u : Fin 4 → Fin 4 → K) (p : Fin 4) (J : Fin 16) :
    extMul (extVec (u p)) (extProd u J) =
      (extWedgeSign (extSingleton p) J : K) • extProd u (extWedgeUnion (extSingleton p) J) := by
  unfold extProd; by_cases h : extMem p J = true
  · rw [(by revert p J h; decide : extWedgeSign (extSingleton p) J = 0), Int.cast_zero, zero_smul]
    rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
    · simp [extFactor, h, ← extMul_assoc, extMul_extVec_self]
    · rw [extMul_extVec_swap u 1 0 J]; simp [extFactor, h, ← extMul_assoc, extMul_extVec_self]
    · rw [extMul_extVec_swap u 2 0 J, extMul_extVec_swap u 2 1 J]
      simp [extFactor, h, ← extMul_assoc, extMul_extVec_self]
    · rw [extMul_extVec_swap u 3 0 J, extMul_extVec_swap u 3 1 J, extMul_extVec_swap u 3 2 J]
      simp [extFactor, h, extMul_extVec_self]
  · rw [extWedgeSign_singleton_cast p J h]; simp_rw [extFactor_union]
    rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
    · simp [extFactor, h]
    · rw [extMul_extVec_swap u 1 0 J]; simp [extFactor, h]
    · rw [extMul_extVec_swap u 2 0 J, extMul_extVec_swap u 2 1 J, map_smul, smul_smul]
      simp [extFactor, h]
    · rw [extMul_extVec_swap u 3 0 J, extMul_extVec_swap u 3 1 J, map_smul, smul_smul,
        extMul_extVec_swap u 3 2 J, map_smul, map_smul, smul_smul]; simp [extFactor, h]
private def stepMask (p : Fin 4) (I J : Fin 16) : Fin 16 :=
  if extMem p I then extWedgeUnion (extSingleton p) J else J
private def stepSign (p : Fin 4) (I J : Fin 16) : ℤ :=
  if extMem p I then extWedgeSign (extSingleton p) J else 1
private lemma extMul_extFactor_extProd (u : Fin 4 → Fin 4 → K) (p : Fin 4) (I J : Fin 16) :
    extMul (extFactor u p I) (extProd u J) = (stepSign p I J : K) • extProd u (stepMask p I J) := by
  unfold extFactor stepSign stepMask; split_ifs; · exact extMul_extVec_extProd u p J
  · rw [extMul_one_left, Int.cast_one, one_smul]
private lemma extMul_extProd (u : Fin 4 → Fin 4 → K) (I J : Fin 16) :
    extMul (extProd u I) (extProd u J) =
      (extWedgeSign I J : K) • extProd u (extWedgeUnion I J) := by
  conv_lhs => arg 1; arg 2; unfold extProd
  rw [extMul_assoc, extMul_assoc, extMul_assoc, extMul_extFactor_extProd u 3 I J]
  simp only [map_smul]; rw [extMul_extFactor_extProd u 2 I _]; simp only [map_smul]
  rw [extMul_extFactor_extProd u 1 I _]; simp only [map_smul]
  rw [extMul_extFactor_extProd u 0 I _, smul_smul, smul_smul, smul_smul,
    show stepMask 0 I (stepMask 1 I (stepMask 2 I (stepMask 3 I J))) = extWedgeUnion I J by
      revert I J; decide, ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_mul,
    show stepSign 3 I J * stepSign 2 I (stepMask 3 I J) * stepSign 1 I (stepMask 2 I
      (stepMask 3 I J)) * stepSign 0 I (stepMask 1 I (stepMask 2 I (stepMask 3 I J))) =
      extWedgeSign I J by revert I J; decide]
private lemma extProd_stdVec (I : Fin 16) :
    extProd (fun p ↦ (stdVec p : Fin 4 → K)) I = Pi.single I 1 := by
  simp only [extProd, extFactor, extVec_stdVec, extOne_def]
  fin_cases I <;> simp [extMem, extSingleton, extWedgeSign, extWedgeUnion, extInvCount]
private lemma linearMap_eq_of_leibniz (s : ℕ → ℤ) {Φ L₁ L₂ : (Fin 16 → K) →ₗ[K] (Fin 16 → K)}
    (hL₁ : ∀ {k} {a : Fin 16 → K}, (∀ I, a I ≠ 0 → extCard I = k) → ∀ b,
      L₁ (extMul a b) = extMul (L₁ a) (Φ b) + s k • extMul (Φ a) (L₁ b))
    (hL₂ : ∀ {k} {a : Fin 16 → K}, (∀ I, a I ≠ 0 → extCard I = k) → ∀ b,
      L₂ (extMul a b) = extMul (L₂ a) (Φ b) + s k • extMul (Φ a) (L₂ b))
    (h0 : L₁ extOne = L₂ extOne)
    (h1 : ∀ p : Fin 4, L₁ (Pi.single (extSingleton p) 1) = L₂ (Pi.single (extSingleton p) 1)) :
    L₁ = L₂ :=
  linearMap_ext_single fun I ↦ by
    rw [← extProd_stdVec I, extProd]
    have hs {k} {a b} (ha : ∀ J, a J ≠ 0 → extCard J = k) (ea : L₁ a = L₂ a) (eb : L₁ b = L₂ b) :
        L₁ (extMul a b) = L₂ (extMul a b) := by rw [hL₁ ha, hL₂ ha, ea, eb]
    have hf (p : Fin 4) : L₁ (extFactor (fun q ↦ (stdVec q : Fin 4 → K)) p I) =
        L₂ (extFactor (fun q ↦ (stdVec q : Fin 4 → K)) p I) := by
      unfold extFactor; split_ifs; · rw [extVec_stdVec]; exact h1 p
      · exact h0
    exact hs (extFactor_grade _ 0 I) (hf 0) (hs (extFactor_grade _ 1 I) (hf 1)
      (hs (extFactor_grade _ 2 I) (hf 2) (hf 3)))
/-- Functorial lift `Λ•(M) : (Fin 16 → K) →ₗ[K] (Fin 16 → K)` of a `4 × 4` matrix `M`. -/
def extLift (M : Matrix (Fin 4) (Fin 4) K) : (Fin 16 → K) →ₗ[K] (Fin 16 → K) where
  toFun a := ∑ I : Fin 16, a I • extProd (fun p ↦ M.mulVec (stdVec p)) I
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
lemma extLift_apply (M : Matrix (Fin 4) (Fin 4) K) (a : Fin 16 → K) :
    extLift M a = ∑ I : Fin 16, a I • extProd (fun p ↦ M.mulVec (stdVec p)) I := by
  unfold extLift; rfl
@[simp] lemma extLift_single (M : Matrix (Fin 4) (Fin 4) K) (I : Fin 16) :
    extLift M (Pi.single I 1) = extProd (fun p ↦ M.mulVec (stdVec p)) I := by
  rw [extLift_apply, Finset.sum_eq_single_of_mem I (Finset.mem_univ I)
    fun _ _ h ↦ by simp [Pi.single_eq_of_ne h]]; simp
@[simp] lemma extLift_extOne (M : Matrix (Fin 4) (Fin 4) K) : extLift M extOne = extOne := by
  conv_lhs => rw [extOne_def]
  rw [extLift_single]; simp [extProd, extFactor, extMem]
@[simp] lemma extLift_extVec (M : Matrix (Fin 4) (Fin 4) K) (v : Fin 4 → K) :
    extLift M (extVec v) = extVec (M.mulVec v) := by
  rw [extVec_def, map_sum]
  have hs (p : Fin 4) : extLift M (Pi.single (extSingleton p) 1) = extVec (M.mulVec (stdVec p)) :=
    by rw [extLift_single]; fin_cases p <;> simp [extProd, extFactor, extMem, extSingleton]
  rw [show M.mulVec v = ∑ p : Fin 4, v p • M.mulVec (stdVec p) by
    conv_lhs => rw [fin4_eq_sum_stdVec v]
    simp only [Fin.sum_univ_four, Matrix.mulVec_add, Matrix.mulVec_smul]]
  simp only [Fin.sum_univ_four, map_smul, hs, extVec_add, extVec_smul]
/-- `extLift 1` is the identity map. -/
theorem extLift_one : extLift (1 : Matrix (Fin 4) (Fin 4) K) = LinearMap.id :=
  linearMap_ext_single fun _ ↦ by
    simp only [LinearMap.id_apply, extLift_single, Matrix.one_mulVec, extProd_stdVec]
/-- `extLift M` is an exterior algebra homomorphism. -/
theorem extLift_extMul (M : Matrix (Fin 4) (Fin 4) K) (a b : Fin 16 → K) :
    extLift M (extMul a b) = extMul (extLift M a) (extLift M b) := by
  have h1 (I : Fin 16) (b : Fin 16 → K) := congrArg (· b) (linearMap_ext_single
    (f := (extLift M).comp (extMul (Pi.single I 1)))
    (g := (extMul (extLift M (Pi.single I 1))).comp (extLift M)) fun J ↦ by
      simp only [LinearMap.comp_apply, extMul_single, map_smul, extLift_single, extMul_extProd])
  exact congrArg (· a) (linearMap_ext_single (f := (extLift M).comp (extMul.flip b))
    (g := (extMul.flip (extLift M b)).comp (extLift M)) (fun I ↦ h1 I b))
/-- Functoriality of `extLift`: `extLift (M * N) = extLift M ∘ₗ extLift N`. -/
theorem extLift_mul (M N : Matrix (Fin 4) (Fin 4) K) :
    extLift (M * N) = extLift M ∘ₗ extLift N :=
  linearMap_ext_single fun I ↦ by
    simp only [LinearMap.comp_apply, extLift_single, extProd, extLift_extMul]
    have hf (p : Fin 4) : extLift M (extFactor (fun q ↦ N.mulVec (stdVec q)) p I) =
        extFactor (fun q ↦ (M * N).mulVec (stdVec q)) p I := by
      unfold extFactor; split_ifs; · rw [extLift_extVec, Matrix.mulVec_mulVec]
      · exact extLift_extOne M
    simp only [hf]
/-- `extLift M` preserves the exterior degree `extCard`. -/
theorem extLift_grade (M : Matrix (Fin 4) (Fin 4) K) {I J : Fin 16}
    (h : extLift M (Pi.single I 1) J ≠ 0) : extCard J = extCard I := by
  rw [extLift_single] at h
  have h0123 := extMul_grade (extFactor_grade _ 0 I) (fun _ ↦ extMul_grade (extFactor_grade _ 1 I)
    (fun _ ↦ extMul_grade (extFactor_grade _ 2 I) (extFactor_grade _ 3 I))) h
  rw [h0123, extCard]; omega
private lemma extLift_grade_pure (M : Matrix (Fin 4) (Fin 4) K) {k : ℕ} {a : Fin 16 → K}
    (ha : ∀ I, a I ≠ 0 → extCard I = k) {J : Fin 16} (hJ : extLift M a J ≠ 0) : extCard J = k :=
  pure_grade_map (fun _ _ hI hL ↦ (extLift_grade M hL).trans hI) ha hJ
/-- Contragredient intertwining of `extLift` and `extInterior`:
if `M * N = 1`, then `Λ•(Nᵀ) (ι_v α) = ι_{Mv} (Λ•(Nᵀ) α)`. -/
theorem extLift_interior_dual {M N : Matrix (Fin 4) (Fin 4) K} (hMN : M * N = 1)
    (v : Fin 4 → K) (α : Fin 16 → K) :
    extLift Nᵀ (extInterior v α) = extInterior (M.mulVec v) (extLift Nᵀ α) := by
  have hdet : IsUnit M.det := isUnit_iff_exists_inv.mpr
    ⟨N.det, by rw [← Matrix.det_mul, hMN, Matrix.det_one]⟩
  have hNM : N * M = 1 := by
    rw [show N = M⁻¹ by rw [← one_mul N, ← Matrix.nonsing_inv_mul M hdet, Matrix.mul_assoc, hMN,
      mul_one], Matrix.nonsing_inv_mul M hdet]
  refine congrArg (· α) (linearMap_eq_of_leibniz ((-1 : ℤ) ^ ·) (Φ := extLift Nᵀ)
    (L₁ := extLift Nᵀ ∘ₗ extInterior v) (L₂ := extInterior (M.mulVec v) ∘ₗ extLift Nᵀ)
    (fun ha b ↦ by simp only [LinearMap.comp_apply, graded_leibniz_pure (extInterior_extMul v) ha b,
      map_add, map_zsmul, extLift_extMul])
    (fun ha b ↦ by simp only [LinearMap.comp_apply, extLift_extMul,
      graded_leibniz_pure (extInterior_extMul (M.mulVec v)) (fun _ ↦ extLift_grade_pure Nᵀ ha)])
    (by simp) fun p ↦ by
      simp only [LinearMap.comp_apply, ← extVec_stdVec p, extInterior_extVec, map_smul,
        extLift_extOne, extLift_extVec]; congr 1; symm
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      calc ∑ q, (∑ i, M q i * v i) * (∑ r, N r q * stdVec p r)
          = ∑ i, ∑ r, v i * stdVec p r * (∑ q, N r q * M q i) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
        _ = ∑ i, ∑ r, v i * stdVec p r * (if r = i then 1 else 0) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by
                rw [show (∑ q, N r q * M q i) = (N * M) r i from rfl, hNM, Matrix.one_apply]
        _ = ∑ i, v i * stdVec p i := Finset.sum_congr rfl fun i _ ↦ by simp)
end FunctorialLift

/-! ### Chevalley–Eilenberg Coboundary `ceDeriv` and Lie Derivative `lieDeriv` -/
section ChevalleyEilenbergAndLie
variable {K : Type*} [CommRing K]
private lemma extInterior_singleton (u : Fin 4 → K) (r : Fin 4) :
    extInterior u (Pi.single (extSingleton r) (1 : K)) = u r • extOne := by
  simpa [extVec_stdVec] using extInterior_extVec u (stdVec r)
/-- Chevalley–Eilenberg coboundary on the basis 1-form `z_k`:
`d z_k = -∑_{i < j} C_{i,j,k} z_i ∧ z_j`. -/
def ceDerivOne (c : StructConst4 K) (k : Fin 4) : Fin 16 → K :=
  -∑ i : Fin 4, ∑ j : Fin 4, if i < j then
    c.basisBracket i j k • extMul (Pi.single (extSingleton i) 1) (Pi.single (extSingleton j) 1)
  else 0
lemma ceDerivOne_def (c : StructConst4 K) (k : Fin 4) :
    ceDerivOne c k = -∑ i : Fin 4, ∑ j : Fin 4, if i < j then
      c.basisBracket i j k • extMul (Pi.single (extSingleton i) 1) (Pi.single (extSingleton j) 1)
    else 0 := by unfold ceDerivOne; rfl
lemma ceDerivOne_grade (c : StructConst4 K) (k : Fin 4) {J : Fin 16}
    (h : ceDerivOne c k J ≠ 0) : extCard J = 2 := by
  by_contra hne; apply h; rw [ceDerivOne_def, Pi.neg_apply, neg_eq_zero]
  simp only [Finset.sum_apply]; refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with hij
  · rw [Pi.smul_apply, smul_eq_mul, extMul_single, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with hJ
    · by_cases hs : extWedgeSign (extSingleton i) (extSingleton j) = 0; · simp [hs]
      exact (hne (by rw [hJ, extCard_wedgeUnion_of_ne_zero _ _ hs, extCard_singleton,
        extCard_singleton])).elim
    · simp
  · rfl
private lemma extMul_ceDerivOne_comm (c : StructConst4 K) (k : Fin 4) (I : Fin 16) :
    extMul (ceDerivOne c k) (Pi.single I 1) = extMul (Pi.single I 1) (ceDerivOne c k) := by
  rw [fin16_eq_sum_single (ceDerivOne c k)]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  by_cases hJ : ceDerivOne c k J = 0; · simp [hJ]
  rw [extMul_single_comm J I, ceDerivOne_grade c k hJ,
    show (-1 : ℤ) ^ (2 * extCard I) = 1 by rw [pow_mul]; norm_num, one_smul]
/-- Chevalley–Eilenberg coboundary operator `d : Λ•(K⁴)* →ₗ[K] Λ•(K⁴)*`. -/
def ceDeriv (c : StructConst4 K) : (Fin 16 → K) →ₗ[K] (Fin 16 → K) :=
  ∑ p : Fin 4, (extMul (ceDerivOne c p)).comp (extInterior (stdVec p))
lemma ceDeriv_apply (c : StructConst4 K) (a : Fin 16 → K) :
    ceDeriv c a = ∑ p : Fin 4, extMul (ceDerivOne c p) (extInterior (stdVec p) a) := by
  unfold ceDeriv; simp only [LinearMap.sum_apply, LinearMap.comp_apply]
@[simp] lemma ceDeriv_single (c : StructConst4 K) (I : Fin 16) :
    ceDeriv c (Pi.single I 1) = ∑ p : Fin 4, (extInteriorSign p I : K) •
      extMul (ceDerivOne c p) (Pi.single (extInteriorRem p I) 1) := by
  rw [ceDeriv_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [extInterior_stdVec_single, map_smul]
@[simp] lemma ceDeriv_extOne (c : StructConst4 K) : ceDeriv c extOne = 0 := by
  rw [ceDeriv_apply]; exact Finset.sum_eq_zero fun _ _ ↦ by rw [extInterior_extOne, map_zero]
lemma ceDeriv_singleton (c : StructConst4 K) (k : Fin 4) :
    ceDeriv c (Pi.single (extSingleton k) 1) = ceDerivOne c k := by
  rw [ceDeriv_single, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)
    fun _ _ h ↦ by simp [extInteriorSign_singleton, h]]
  simp [extInteriorSign_singleton, extInteriorRem_singleton, ← extOne_def]
/-- `ceDeriv c` raises exterior degree `extCard` by `1` (and vanishes on degree `0` and `4`). -/
theorem ceDeriv_grade (c : StructConst4 K) {I J : Fin 16}
    (h : ceDeriv c (Pi.single I 1) J ≠ 0) : extCard J = extCard I + 1 := by
  by_contra hne; apply h; rw [ceDeriv_single, Finset.sum_apply]
  refine Finset.sum_eq_zero fun p _ ↦ ?_; rw [Pi.smul_apply, smul_eq_mul]
  by_cases hs : extInteriorSign p I = 0; · simp [hs]
  by_cases hm : extMul (ceDerivOne c p) (Pi.single (extInteriorRem p I) 1) J = 0; · simp [hm]
  have := extCard_interiorRem_of_ne_zero p I hs
  have := extMul_grade (fun _ ↦ ceDerivOne_grade c p) (fun _ hL ↦ by
    rw [Pi.single_apply] at hL; split_ifs at hL with hEq
    · exact congrArg extCard hEq
    · exact (hL rfl).elim) hm
  omega
/-- `ceDeriv c` vanishes on top-degree 4-forms. -/
theorem ceDeriv_top (c : StructConst4 K) {I : Fin 16} (hI : extCard I = 4) :
    ceDeriv c (Pi.single I 1) = 0 := by
  ext J; by_contra hJ
  have := ceDeriv_grade c hJ; have := (by decide : ∀ L : Fin 16, extCard L ≤ 4) J; omega
/-- Graded Leibniz rule for the Chevalley–Eilenberg coboundary `ceDeriv`. -/
theorem ceDeriv_extMul (c : StructConst4 K) (I : Fin 16) (y : Fin 16 → K) :
    ceDeriv c (extMul (Pi.single I 1) y) =
      extMul (ceDeriv c (Pi.single I 1)) y +
        ((-1 : ℤ) ^ extCard I) • extMul (Pi.single I 1) (ceDeriv c y) := by
  simp only [ceDeriv_apply, extInterior_extMul, map_add, map_zsmul, Finset.sum_add_distrib,
    Finset.smul_sum, LinearMap.sum_apply, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ (extMul_assoc _ _ _).symm
  · exact Finset.sum_congr rfl fun _ _ ↦ by
      congr 1; rw [← extMul_assoc, extMul_ceDerivOne_comm, extMul_assoc]
private lemma basisBracket_rfl (c : StructConst4 K) :
    (c.basisBracket 0 1 = c.c12 ∧ c.basisBracket 0 2 = c.c13 ∧ c.basisBracket 0 3 = c.c14 ∧
     c.basisBracket 1 2 = c.c23 ∧ c.basisBracket 1 3 = c.c24 ∧ c.basisBracket 2 3 = c.c34) ∧
    (c.basisBracket 0 0 = 0 ∧ c.basisBracket 1 1 = 0 ∧ c.basisBracket 2 2 = 0 ∧
     c.basisBracket 3 3 = 0 ∧ c.basisBracket 1 0 = -c.c12 ∧ c.basisBracket 2 0 = -c.c13 ∧
     c.basisBracket 3 0 = -c.c14 ∧ c.basisBracket 2 1 = -c.c23 ∧ c.basisBracket 3 1 = -c.c24 ∧
     c.basisBracket 3 2 = -c.c34) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
private lemma extInterior_ceDerivOne (c : StructConst4 K) (v w : Fin 4 → K) (k : Fin 4) :
    extInterior w (extInterior v (ceDerivOne c k)) = -(c.bracket v w k) • extOne := by
  rw [ceDerivOne_def, map_neg, map_neg, neg_smul]; congr 1; rw [sum_fin4_lt]
  have hp (i j : Fin 4) : extInterior w (extInterior v (extMul (Pi.single (extSingleton i) 1)
      (Pi.single (extSingleton j) 1))) = (v i * w j - v j * w i) • extOne := by
    rw [extInterior_extMul, extCard_singleton, pow_one, neg_one_smul, extInterior_singleton,
      extInterior_singleton, map_smul, LinearMap.smul_apply, extMul_one_left, map_smul,
      extMul_one_right, map_add, map_neg, map_smul, map_smul, extInterior_singleton,
      extInterior_singleton, smul_smul, smul_smul, ← sub_eq_add_neg, ← sub_smul, mul_comm (v j)]
  simp only [map_add, map_smul, hp, smul_smul, ← add_smul, StructConst4.bracket_apply,
    (basisBracket_rfl c).1]; congr 1; ring
private lemma ceDeriv_ceDerivOne {c : StructConst4 K} (hc : c.IsJacobi) (k : Fin 4) :
    ceDeriv c (ceDerivOne c k) = 0 := by
  have h3 (r s : Fin 4) (u₁ u₂ u₃ : Fin 4 → K) :
      extInterior u₃ (extInterior u₂ (extInterior u₁ (extMul (ceDerivOne c r)
        (Pi.single (extSingleton s) 1)))) =
      (-(u₃ s * c.bracket u₁ u₂ r) + u₂ s * c.bracket u₁ u₃ r -
        u₁ s * c.bracket u₂ u₃ r) • extOne := by
    have hg1 : ∀ J, extInterior u₁ (ceDerivOne c r) J ≠ 0 → extCard J = 1 :=
      fun _ ↦ pure_grade_map (k₂ := 1) (fun _ _ hI hi ↦ by have := extInterior_grade u₁ hi; omega)
        (fun _ ↦ ceDerivOne_grade c r)
    rw [graded_leibniz_pure (extInterior_extMul u₁) (fun _ ↦ ceDerivOne_grade c r),
      show (-1 : ℤ) ^ 2 = 1 by norm_num, one_smul, extInterior_singleton, map_smul,
      extMul_one_right, map_add, map_smul, graded_leibniz_pure (extInterior_extMul u₂) hg1,
      pow_one, neg_one_smul, extInterior_singleton, map_smul, extMul_one_right,
      extInterior_ceDerivOne, map_add, map_add, map_neg, map_smul, map_smul, map_smul,
      LinearMap.smul_apply, extMul_one_left, map_smul, extInterior_singleton,
      extInterior_ceDerivOne, extInterior_ceDerivOne, smul_smul, smul_smul, smul_smul, ← neg_smul,
      ← add_smul, ← add_smul]; congr 1; ring
  have h2 : ceDeriv c (ceDerivOne c k) = -∑ r : Fin 4, ∑ s : Fin 4,
      c.basisBracket r s k • extMul (ceDerivOne c r) (Pi.single (extSingleton s) 1) := by
    have hp (i j : Fin 4) : ceDeriv c (extMul (Pi.single (extSingleton i) 1)
        (Pi.single (extSingleton j) 1)) = extMul (ceDerivOne c i) (Pi.single (extSingleton j) 1) -
        extMul (ceDerivOne c j) (Pi.single (extSingleton i) 1) := by
      rw [ceDeriv_extMul, extCard_singleton, pow_one, neg_one_smul, ceDeriv_singleton,
        ceDeriv_singleton, ← extMul_ceDerivOne_comm, sub_eq_add_neg]
    rw [ceDerivOne_def, map_neg, sum_fin4_lt]; congr 1
    simp only [map_add, map_smul, hp, Fin.sum_univ_four, (basisBracket_rfl c).1,
      (basisBracket_rfl c).2, Pi.zero_apply, zero_smul, Pi.neg_apply, neg_smul, smul_sub,
      zero_add, add_zero]; abel
  have hint3 (u₁ u₂ u₃ : Fin 4 → K) :
      extInterior u₃ (extInterior u₂ (extInterior u₁ (ceDeriv c (ceDerivOne c k)))) = 0 := by
    have hbr (x y : Fin 4 → K) :
        (∑ r : Fin 4, ∑ s : Fin 4, c.basisBracket r s k * (y s * x r)) = c.bracket x y k := by
      conv_rhs => rw [fin4_eq_sum_stdVec x, fin4_eq_sum_stdVec y]
      simp only [Fin.sum_univ_four, c.bracket_add_left, c.bracket_add_right, c.bracket_smul_left,
        c.bracket_smul_right, c.bracket_stdVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h2, map_neg, map_neg, map_neg, neg_eq_zero]
    simp only [map_sum, map_smul, h3, smul_smul, ← Finset.sum_smul]
    rw [show ∑ r : Fin 4, ∑ s : Fin 4, c.basisBracket r s k *
        (-(u₃ s * c.bracket u₁ u₂ r) + u₂ s * c.bracket u₁ u₃ r - u₁ s * c.bracket u₂ u₃ r) = 0 by
      simp only [mul_sub, mul_add, mul_neg, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, hbr]
      have hj := congrFun (StructConst4.jacobi hc u₁ u₂ u₃) k
      have hsk1 := congrFun (c.bracket_skew u₁ (c.bracket u₂ u₃)) k
      have hsk2 := congrFun (c.bracket_skew u₂ (c.bracket u₁ u₃)) k
      simp only [Pi.add_apply, Pi.neg_apply] at hj hsk1 hsk2; linear_combination hj - hsk1 + hsk2,
      zero_smul]
  ext L; rw [Pi.zero_apply]; by_cases hL : extCard L = 3
  · rcases (by decide : ∀ L : Fin 16, extCard L = 3 → ∃ a b d : Fin 4, a < b ∧ b < d ∧
        L = extWedgeUnion (extSingleton a) (extWedgeUnion (extSingleton b) (extSingleton d))) L hL
      with ⟨a, b, d, hab, hbd, rfl⟩
    simpa [extInterior_eval3 _ hab hbd] using congrFun (hint3 (stdVec a) (stdVec b) (stdVec d)) 0
  · by_contra hc0; exact hL (pure_grade_map (fun _ _ hI hd ↦ by have := ceDeriv_grade c hd; omega)
      (fun _ ↦ ceDerivOne_grade c k) hc0)
private lemma neg_one_pow_zsmul_sq (n : ℕ) (x : Fin 16 → K) :
    ((-1 : ℤ) ^ n) • (((-1 : ℤ) ^ n) • x) = x := by
  rw [smul_smul, ← pow_add, show n + n = 2 * n by omega,
    show (-1 : ℤ) ^ (2 * n) = 1 by rw [pow_mul]; norm_num, one_smul]
/-- Under the Jacobi identity, the Chevalley–Eilenberg coboundary satisfies `d ∘ d = 0`. -/
theorem ceDeriv_comp_ceDeriv {c : StructConst4 K} (hc : c.IsJacobi) :
    ceDeriv c ∘ₗ ceDeriv c = 0 :=
  linearMap_eq_of_leibniz (fun _ ↦ 1) (Φ := LinearMap.id)
    (fun {k} {a} _ b ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, one_smul]; rw [fin16_eq_sum_single a]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ ↦ ?_; rw [← smul_add]; congr 1
      rw [ceDeriv_extMul, map_add, map_zsmul, ceDeriv_extMul,
        graded_leibniz_pure (ceDeriv_extMul c) (fun _ ↦ ceDeriv_grade c), pow_succ, mul_neg_one,
        neg_smul, smul_add, neg_one_pow_zsmul_sq]; abel)
    (fun _ _ ↦ by simp) (by simp) fun p ↦ by
      rw [LinearMap.comp_apply, LinearMap.zero_apply, ceDeriv_singleton, ceDeriv_ceDerivOne hc]
/-- Naturality of `ceDeriv` under a Lie algebra isomorphism `M` (`N = M⁻¹`). -/
theorem ceDeriv_natural {c₁ c₂ : StructConst4 K} {M N : Matrix (Fin 4) (Fin 4) K}
    (hMN : M * N = 1) (hNM : N * M = 1)
    (hbr : ∀ x y : Fin 4 → K, c₂.bracket (M.mulVec x) (M.mulVec y) = M.mulVec (c₁.bracket x y)) :
    extLift Nᵀ ∘ₗ ceDeriv c₁ = ceDeriv c₂ ∘ₗ extLift Nᵀ := by
  have hbr_inv (v w : Fin 4 → K) :
      c₁.bracket (N.mulVec v) (N.mulVec w) = N.mulVec (c₂.bracket v w) := by
    simpa only [Matrix.mulVec_mulVec, hMN, hNM, Matrix.one_mulVec] using
      (congrArg N.mulVec (hbr (N.mulVec v) (N.mulVec w))).symm
  refine linearMap_eq_of_leibniz ((-1 : ℤ) ^ ·) (Φ := extLift Nᵀ)
    (fun ha b ↦ by simp only [LinearMap.comp_apply, graded_leibniz_pure (ceDeriv_extMul c₁) ha b,
      map_add, map_zsmul, extLift_extMul])
    (fun ha b ↦ by simp only [LinearMap.comp_apply, extLift_extMul,
      graded_leibniz_pure (ceDeriv_extMul c₂) (fun _ ↦ extLift_grade_pure Nᵀ ha)])
    (by simp) fun k ↦ by
      simp only [LinearMap.comp_apply, ceDeriv_singleton]
      have hrhs : ceDeriv c₂ (extLift Nᵀ (Pi.single (extSingleton k) 1)) =
          ∑ r : Fin 4, N k r • ceDerivOne c₂ r := by
        rw [← extVec_stdVec k, extLift_extVec, extVec_def, map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by
          rw [map_smul, ceDeriv_singleton,
            show Nᵀ.mulVec (stdVec k) r = N k r by simp [Matrix.mulVec, dotProduct, stdVec_apply]]
      have h2eq (v w : Fin 4 → K) : extInterior w (extInterior v (extLift Nᵀ (ceDerivOne c₁ k))) =
          extInterior w (extInterior v (ceDeriv c₂ (extLift Nᵀ (Pi.single (extSingleton k) 1)))) :=
        by
        have hint (u : Fin 4 → K) (α : Fin 16 → K) :
            extInterior u (extLift Nᵀ α) = extLift Nᵀ (extInterior (N.mulVec u) α) := by
          simpa only [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec] using
            (extLift_interior_dual hMN (N.mulVec u) α).symm
        rw [hint v, hint w, extInterior_ceDerivOne, map_smul, extLift_extOne, hrhs, map_sum,
          map_sum]
        simp only [map_smul, extInterior_ceDerivOne, smul_smul, ← Finset.sum_smul]
        congr 1; rw [hbr_inv v w]
        simp only [Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib]
      ext L; by_cases hL : extCard L = 2
      · rcases (by decide : ∀ L : Fin 16, extCard L = 2 → ∃ a b : Fin 4, a < b ∧
            L = extWedgeUnion (extSingleton a) (extSingleton b)) L hL with ⟨a, b, hab, rfl⟩
        simpa [extInterior_eval2 _ hab] using congrFun (h2eq (stdVec a) (stdVec b)) 0
      · rw [show extLift Nᵀ (ceDerivOne c₁ k) L = 0 by
            by_contra hc; exact hL (extLift_grade_pure Nᵀ (fun _ ↦ ceDerivOne_grade c₁ k) hc),
          show ceDeriv c₂ (extLift Nᵀ (Pi.single (extSingleton k) 1)) L = 0 by
            rw [hrhs, Finset.sum_apply]; refine Finset.sum_eq_zero fun r _ ↦ ?_
            by_cases h0 : ceDerivOne c₂ r L = 0; · simp [h0]
            exact (hL (ceDerivOne_grade c₂ r h0)).elim]
/-- Lie derivative `L_v = d ∘ ι_v + ι_v ∘ d` on `Λ•(K⁴)*` via Cartan's magic formula. -/
def lieDeriv (c : StructConst4 K) (v : Fin 4 → K) : (Fin 16 → K) →ₗ[K] (Fin 16 → K) :=
  ceDeriv c ∘ₗ extInterior v + extInterior v ∘ₗ ceDeriv c
lemma lieDeriv_def (c : StructConst4 K) (v : Fin 4 → K) :
    lieDeriv c v = ceDeriv c ∘ₗ extInterior v + extInterior v ∘ₗ ceDeriv c := by
      unfold lieDeriv; rfl
@[simp] lemma lieDeriv_apply (c : StructConst4 K) (v : Fin 4 → K) (a : Fin 16 → K) :
    lieDeriv c v a = ceDeriv c (extInterior v a) + extInterior v (ceDeriv c a) := by
  rw [lieDeriv_def]; rfl
lemma lieDeriv_extOne (c : StructConst4 K) (v : Fin 4 → K) : lieDeriv c v extOne = 0 := by
  rw [lieDeriv_apply, extInterior_extOne, ceDeriv_extOne, map_zero, map_zero, add_zero]
/-- `lieDeriv c v` preserves the exterior degree `extCard`. -/
theorem lieDeriv_grade (c : StructConst4 K) (v : Fin 4 → K) {I J : Fin 16}
    (h : lieDeriv c v (Pi.single I 1) J ≠ 0) : extCard J = extCard I := by
  by_contra hne; apply h; rw [lieDeriv_apply, Pi.add_apply]
  rw [show ceDeriv c (extInterior v (Pi.single I 1)) J = 0 by
      by_contra h0; have hpos : 0 < extCard I := by
        by_contra hz; have hI0 := (by decide : ∀ I : Fin 16, ¬0 < extCard I → I = 0) I hz
        subst hI0; exact h0 (by rw [← extOne_def, extInterior_extOne, map_zero]; rfl)
      exact hne (pure_grade_map (k₁ := extCard I - 1) (k₂ := extCard I)
        (fun _ _ hL hd ↦ by have := ceDeriv_grade c hd; omega)
        (fun _ hL ↦ by have := extInterior_grade v hL; omega) h0),
    show extInterior v (ceDeriv c (Pi.single I 1)) J = 0 by
      by_contra h0; exact hne (pure_grade_map (k₁ := extCard I + 1) (k₂ := extCard I)
        (fun _ _ hL hi ↦ by have := extInterior_grade v hi; omega) (fun _ ↦ ceDeriv_grade c) h0),
    add_zero]
/-- `lieDeriv c v` is a degree-0 derivation of the exterior product `extMul`. -/
theorem lieDeriv_extMul (c : StructConst4 K) (v : Fin 4 → K) (a b : Fin 16 → K) :
    lieDeriv c v (extMul a b) = extMul (lieDeriv c v a) b + extMul a (lieDeriv c v b) := by
  refine congrArg (· a) (linearMap_ext_single (f := (lieDeriv c v).comp (extMul.flip b))
    (g := (extMul.flip b).comp (lieDeriv c v) + extMul.flip (lieDeriv c v b)) fun I ↦ ?_)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.flip_apply, lieDeriv_apply,
    extInterior_extMul, ceDeriv_extMul, map_add, map_zsmul]
  have h1 : ceDeriv c (extMul (extInterior v (Pi.single I 1)) b) =
      extMul (ceDeriv c (extInterior v (Pi.single I 1))) b -
        ((-1 : ℤ) ^ extCard I) • extMul (extInterior v (Pi.single I 1)) (ceDeriv c b) := by
    cases hcard : extCard I with
    | zero => obtain rfl : I = 0 := by revert I hcard; decide
              simp [← extOne_def]
    | succ k => rw [graded_leibniz_pure (ceDeriv_extMul c) (k := k)
        (fun _ hJ ↦ by have := extInterior_grade v hJ; omega),
        pow_succ, mul_neg_one, neg_smul, sub_neg_eq_add]
  have h2 : extInterior v (extMul (ceDeriv c (Pi.single I 1)) b) =
      extMul (extInterior v (ceDeriv c (Pi.single I 1))) b -
        ((-1 : ℤ) ^ extCard I) • extMul (ceDeriv c (Pi.single I 1)) (extInterior v b) := by
    rw [graded_leibniz_pure (extInterior_extMul v) (fun _ ↦ ceDeriv_grade c), pow_succ,
      mul_neg_one, neg_smul, ← sub_eq_add_neg]
  rw [h1, h2, smul_add, smul_add, neg_one_pow_zsmul_sq, neg_one_pow_zsmul_sq]; abel
/-- Under the Jacobi identity, the Lie derivative commutes with `ceDeriv`. -/
theorem lieDeriv_comp_ceDeriv {c : StructConst4 K} (hc : c.IsJacobi) (v : Fin 4 → K) :
    lieDeriv c v ∘ₗ ceDeriv c = ceDeriv c ∘ₗ lieDeriv c v :=
  LinearMap.ext fun a ↦ by
    have h0 (x : Fin 16 → K) : ceDeriv c (ceDeriv c x) = 0 :=
      congrArg (· x) (ceDeriv_comp_ceDeriv hc)
    simp only [lieDeriv_apply, LinearMap.comp_apply, map_add, h0, map_zero, add_zero, zero_add]
private lemma lieDeriv_singleton (c : StructConst4 K) (v : Fin 4 → K) (k : Fin 4) :
    lieDeriv c v (Pi.single (extSingleton k) 1) =
      -∑ m : Fin 4, c.bracket v (stdVec m) k • Pi.single (extSingleton m) 1 := by
  have h1 : lieDeriv c v (Pi.single (extSingleton k) 1) = extInterior v (ceDerivOne c k) := by
    rw [lieDeriv_apply, ceDeriv_singleton, extInterior_singleton, map_smul, ceDeriv_extOne,
      smul_zero, zero_add]
  rw [h1]; ext L; by_cases hL : extCard L = 1
  · rcases (by decide : ∀ L : Fin 16, extCard L = 1 → ∃ m : Fin 4, L = extSingleton m) L hL
      with ⟨m, rfl⟩
    have hm := congrFun (extInterior_ceDerivOne c v (stdVec m) k) 0
    rw [extInterior_eval1] at hm; rw [hm]
    simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, extOne_apply, ↓reduceIte,
      mul_one, Pi.single_apply, mul_ite, mul_zero]
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _) fun r _ hrm ↦ by
      simp [show extSingleton m ≠ extSingleton r from fun h ↦
        hrm ((by decide : ∀ a b : Fin 4, extSingleton a = extSingleton b → a = b) m r h).symm]]
    simp
  · rw [show extInterior v (ceDerivOne c k) L = 0 by
        by_contra hc; rw [← h1] at hc; exact hL (by rw [lieDeriv_grade c v hc, extCard_singleton]),
      Pi.neg_apply, eq_comm, neg_eq_zero, Finset.sum_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_; rw [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with hEq; · exact (hL (hEq ▸ extCard_singleton m)).elim
    · simp
/-- Lie algebra representation identity: `L_{[v, w]} = [L_v, L_w] = L_v ∘ L_w - L_w ∘ L_v`. -/
theorem lieDeriv_bracket {c : StructConst4 K} (hc : c.IsJacobi) (v w : Fin 4 → K) :
    lieDeriv c (c.bracket v w) = lieDeriv c v ∘ₗ lieDeriv c w - lieDeriv c w ∘ₗ lieDeriv c v :=
  linearMap_eq_of_leibniz (fun _ ↦ 1) (Φ := LinearMap.id)
    (fun _ b ↦ by simp only [LinearMap.id_apply, one_smul]; exact lieDeriv_extMul c _ _ b)
    (fun _ b ↦ by simp only [LinearMap.id_apply, one_smul, LinearMap.sub_apply,
      LinearMap.comp_apply, lieDeriv_extMul, map_add, map_sub]; abel)
    (by simp) fun k ↦ by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, lieDeriv_singleton, map_neg, map_sum,
        map_smul, smul_neg, Finset.sum_neg_distrib, neg_neg, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm (f := fun m r ↦ (c.bracket w (stdVec m) k * c.bracket v (stdVec r) m) •
          Pi.single (extSingleton r) 1),
        Finset.sum_comm (f := fun m r ↦ (c.bracket v (stdVec m) k * c.bracket w (stdVec r) m) •
          Pi.single (extSingleton r) 1), ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_smul, ← Finset.sum_smul, ← sub_smul, ← neg_smul]; congr 1
      have hbr (u x : Fin 4 → K) : (∑ m : Fin 4, c.bracket u (stdVec m) k * x m) =
          c.bracket u x k := by
        conv_rhs => rw [fin4_eq_sum_stdVec x]
        simp only [Fin.sum_univ_four, c.bracket_add_right, c.bracket_smul_right, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hbr w (c.bracket v (stdVec r)), hbr v (c.bracket w (stdVec r))]
      have hj := congrFun (StructConst4.jacobi hc v w (stdVec r)) k
      simp only [Pi.add_apply] at hj; linear_combination hj
/-- Naturality of the Lie derivative under a Lie algebra isomorphism `M` (`N = M⁻¹`). -/
theorem lieDeriv_natural {c₁ c₂ : StructConst4 K} {M N : Matrix (Fin 4) (Fin 4) K}
    (hMN : M * N = 1) (hNM : N * M = 1)
    (hbr : ∀ x y : Fin 4 → K, c₂.bracket (M.mulVec x) (M.mulVec y) = M.mulVec (c₁.bracket x y))
    (v : Fin 4 → K) : extLift Nᵀ ∘ₗ lieDeriv c₁ v = lieDeriv c₂ (M.mulVec v) ∘ₗ extLift Nᵀ :=
  LinearMap.ext fun α ↦ by
    have hd (x : Fin 16 → K) : extLift Nᵀ (ceDeriv c₁ x) = ceDeriv c₂ (extLift Nᵀ x) :=
      congrArg (· x) (ceDeriv_natural hMN hNM hbr)
    simp only [lieDeriv_apply, LinearMap.comp_apply, map_add, hd, extLift_interior_dual hMN v]
end ChevalleyEilenbergAndLie

end Papers.arxiv_2212_14495
