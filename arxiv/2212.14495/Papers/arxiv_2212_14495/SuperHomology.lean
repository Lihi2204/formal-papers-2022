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

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import PaperLib.Algebra.LieSuperalgebra.Morphism
public import Papers.arxiv_2212_14495.SuperComplex
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Super Chevalley–Eilenberg Boundary Operator, Homology, and Lie Superalgebra Bridge

Connects `ZGradedLieSuper` to `LieSuperalgebra` (`PaperLib.Algebra.LieSuperalgebra.Basic`),
constructs the weighted super Chevalley–Eilenberg boundary operator `∂` (`∂² = 0`, chain-map
naturality), proves isomorphism invariance of `kerDim`/`betti` and the Euler–Poincaré identity,
and provides triangular rank/nullity certificates. All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_14495

open scoped LieSuperalgebra

/-! ### Bridge to `PaperLib.Algebra.LieSuperalgebra` -/

section LieSuperalgebraBridge

variable {K : Type*} [Field K] {n n₁ n₂ : ℕ}

private theorem zmod2_eq_one_iff (a : ℤ) : ((a : ZMod 2) = 1) ↔ a % 2 ≠ 0 :=
  ⟨fun h h0 => zero_ne_one (((ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mpr
      (Int.dvd_of_emod_eq_zero h0)).symm.trans h),
   fun h => (Superalgebra.eq_zero_or_eq_one (a : ZMod 2)).resolve_left fun hz =>
      h (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp hz))⟩
private theorem superSign_eq_koszulSign_coe (a b : ℤ) :
    (superSign a b : K) = ((Superalgebra.koszulSign (a : ZMod 2) (b : ZMod 2) : ℤ) : K) := by
  rw [Superalgebra.coe_koszulSign, superSign]; simp only [zmod2_eq_one_iff]; split_ifs <;> simp
private theorem units_smul_eq_intCast_mul (u : ℤˣ) (x : K) : u • x = ((u : ℤ) : K) * x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private theorem sum_comm3 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid δ]
    (f : α → β → γ → δ) : (∑ c, ∑ a, ∑ b, f a b c) = ∑ a, ∑ b, ∑ c, f a b c := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The `ZMod 2`-grading on `Fin n → K` induced by reducing the `ℤ`-degrees of `S` modulo `2`. -/
def ZGradedLieSuper.zmod2Grading (S : ZGradedLieSuper K n) :
    ZMod 2 → Submodule K (Fin n → K) := fun i =>
  { carrier := {v | ∀ r, (S.deg r : ZMod 2) ≠ i → v r = 0}
    zero_mem' := fun _ _ => rfl
    add_mem' := fun hx hy r hr => by simp [hx r hr, hy r hr]
    smul_mem' := fun _ _ hx r hr => by simp [hx r hr] }

/-- Membership characterization for `ZGradedLieSuper.zmod2Grading`. -/
@[simp] theorem ZGradedLieSuper.mem_zmod2Grading_iff (S : ZGradedLieSuper K n) (i : ZMod 2)
    {v : Fin n → K} : v ∈ S.zmod2Grading i ↔ ∀ r, (S.deg r : ZMod 2) ≠ i → v r = 0 := by
  unfold ZGradedLieSuper.zmod2Grading; rfl

/-- Internal `ZMod 2` direct-sum decomposition of `Fin n → K` along `S.zmod2Grading`. -/
instance ZGradedLieSuper.instDecompositionZMod2 (S : ZGradedLieSuper K n) :
    DirectSum.Decomposition S.zmod2Grading :=
  let p (i : ZMod 2) : (Fin n → K) →ₗ[K] ↥(S.zmod2Grading i) :=
    { toFun := fun v => ⟨fun r => if (S.deg r : ZMod 2) = i then v r else 0,
        (S.mem_zmod2Grading_iff i).mpr fun r hr => by simp [hr]⟩
      map_add' := fun _ _ => Subtype.ext <| funext fun _ => by dsimp; split_ifs <;> simp
      map_smul' := fun _ _ => Subtype.ext <| funext fun _ => by dsimp; split_ifs <;> simp }
  have hp_self : ∀ i (y : ↥(S.zmod2Grading i)), p i (y : Fin n → K) = y := fun i y =>
    Subtype.ext <| funext fun r => by
      dsimp [p]; split_ifs with h
      · rfl
      · exact ((S.mem_zmod2Grading_iff i).mp y.2 r h).symm
  have hp_ne : ∀ {i j : ZMod 2}, i ≠ j → ∀ (y : ↥(S.zmod2Grading i)),
      p j (y : Fin n → K) = 0 := fun {i j} hij y =>
    Subtype.ext <| funext fun r => by
      dsimp [p]; split_ifs with h
      · exact (S.mem_zmod2Grading_iff i).mp y.2 r (h ▸ hij.symm)
      · rfl
  DirectSum.Decomposition.ofLinearMap S.zmod2Grading
    ((DirectSum.lof K (ZMod 2) (fun i => ↥(S.zmod2Grading i)) 0).comp (p 0) +
      (DirectSum.lof K (ZMod 2) (fun i => ↥(S.zmod2Grading i)) 1).comp (p 1))
    (LinearMap.ext fun v => funext fun r => by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply, Pi.add_apply, p]
      change (if (S.deg r : ZMod 2) = 0 then v r else 0) +
        (if (S.deg r : ZMod 2) = 1 then v r else 0) = v r
      rcases Superalgebra.eq_zero_or_eq_one (S.deg r : ZMod 2) with h | h <;> simp [h])
    (DirectSum.linearMap_ext K fun i => LinearMap.ext fun y => by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
      · rw [hp_self 0 y, hp_ne (by decide : (0 : ZMod 2) ≠ 1) y, map_zero, add_zero]
      · rw [hp_ne (by decide : (1 : ZMod 2) ≠ 0) y, hp_self 1 y, map_zero, zero_add])
private theorem sc_jacobi_left (S : ZGradedLieSuper K n) (i j l r : Fin n) :
    ∑ t, S.sc j l t * S.sc i t r = (∑ t, S.sc i j t * S.sc t l r) +
      (superSign (S.deg i) (S.deg j) : K) * ∑ t, S.sc i l t * S.sc j t r := by
  have hjac := S.sc_jacobi i j l r
  have h2 : (superSign (S.deg i) (S.deg j + S.deg l) : K) * ∑ t, S.sc j l t * S.sc t i r =
      -∑ t, S.sc j l t * S.sc i t r := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h0 : S.sc j l t = 0; · simp [h0]
    · have hsk := S.sc_skew i t r; rw [S.sc_grade j l t h0] at hsk; rw [hsk]
      trans -(((superSign (S.deg i) (S.deg j + S.deg l) : K) *
        (superSign (S.deg i) (S.deg j + S.deg l) : K)) * (S.sc j l t * S.sc i t r))
      · ring
      · rw [← Int.cast_mul, superSign_mul_self, Int.cast_one, one_mul]
  have h3 : (superSign (S.deg l) (S.deg i + S.deg j) : K) * ∑ t, S.sc l i t * S.sc t j r =
      (superSign (S.deg i) (S.deg j) : K) * ∑ t, S.sc i l t * S.sc j t r := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h0 : S.sc l i t = 0
    · have h0' : S.sc i l t = 0 := by have hs := S.sc_skew l i t; rw [h0, mul_zero] at hs; exact hs
      simp [h0, h0']
    · have hsign : (superSign (S.deg l) (S.deg i + S.deg j) : K) *
          (superSign (S.deg i) (S.deg l) : K) * (superSign (S.deg j) (S.deg l + S.deg i) : K) =
          (superSign (S.deg i) (S.deg j) : K) := by
        rw [← Int.cast_mul, ← Int.cast_mul]; congr 1
        rw [superSign_add_right, superSign_add_right, superSign_symm (S.deg l) (S.deg i),
          superSign_symm (S.deg j) (S.deg l), superSign_symm (S.deg j) (S.deg i)]
        trans (superSign (S.deg i) (S.deg l) * superSign (S.deg i) (S.deg l)) *
          (superSign (S.deg l) (S.deg j) * superSign (S.deg l) (S.deg j)) *
          superSign (S.deg i) (S.deg j)
        · ring
        · rw [superSign_mul_self, superSign_mul_self, one_mul, one_mul]
      have hsk2 := S.sc_skew j t r; rw [S.sc_grade l i t h0] at hsk2; rw [S.sc_skew i l t, hsk2]
      trans ((superSign (S.deg l) (S.deg i + S.deg j) : K) * (superSign (S.deg i) (S.deg l) : K) *
        (superSign (S.deg j) (S.deg l + S.deg i) : K)) * (S.sc i l t * S.sc j t r)
      · ring
      · rw [hsign]
  rw [h2, h3] at hjac; refine eq_of_sub_eq_zero ?_
  trans -((∑ t, S.sc i j t * S.sc t l r) + (-∑ t, S.sc j l t * S.sc i t r) +
    (superSign (S.deg i) (S.deg j) : K) * ∑ t, S.sc i l t * S.sc j t r)
  · ring
  · rw [hjac, neg_zero]

/-- Every `ZGradedLieSuper K n` defines a canonical `LieSuperalgebra K S.zmod2Grading` on
`Fin n → K`. -/
instance ZGradedLieSuper.toLieSuperalgebra (S : ZGradedLieSuper K n) :
    LieSuperalgebra K S.zmod2Grading where
  bracket := LinearMap.mk₂ K (fun x y k => ∑ i, ∑ j, x i * y j * S.sc i j k)
    (fun _ _ _ => funext fun _ => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ => funext fun _ => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun _ _ _ => funext fun _ => by
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ => funext fun _ => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  bracket_mem_grading := fun {p q x y} hx hy => (S.mem_zmod2Grading_iff (p + q)).mpr fun k hk => by
    change (∑ i, ∑ j, x i * y j * S.sc i j k) = 0
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hi : (S.deg i : ZMod 2) = p
    · by_cases hj : (S.deg j : ZMod 2) = q
      · have hsc : S.sc i j k = 0 := by
          by_contra hne; exact hk (by rw [S.sc_grade i j k hne, Int.cast_add, hi, hj])
        simp [hsc]
      · simp [(S.mem_zmod2Grading_iff q).mp hy j hj]
    · simp [(S.mem_zmod2Grading_iff p).mp hx i hi]
  bracket_skew := fun {p q x y} hx hy => funext fun k => by
    change (∑ i, ∑ j, x i * y j * S.sc i j k) =
      -((Superalgebra.koszulSign p q • fun k => ∑ i, ∑ j, y i * x j * S.sc i j k) k)
    rw [Pi.smul_apply, units_smul_eq_intCast_mul, Finset.sum_comm, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : (S.deg i : ZMod 2) = p
    · by_cases hj : (S.deg j : ZMod 2) = q
      · rw [S.sc_skew j i k, superSign_eq_koszulSign_coe, hj, hi,
          Superalgebra.koszulSign_comm]; ring
      · simp [(S.mem_zmod2Grading_iff q).mp hy j hj]
    · simp [(S.mem_zmod2Grading_iff p).mp hx i hi]
  bracket_jacobi := fun {p q x y} z hx hy => funext fun r => by
    change (∑ i, ∑ t, x i * (∑ j, ∑ l, y j * z l * S.sc j l t) * S.sc i t r) =
      (∑ t, ∑ l, (∑ i, ∑ j, x i * y j * S.sc i j t) * z l * S.sc t l r) +
      (Superalgebra.koszulSign p q •
        fun r => ∑ j, ∑ t, y j * (∑ i, ∑ l, x i * z l * S.sc i l t) * S.sc j t r) r
    rw [Pi.smul_apply, units_smul_eq_intCast_mul]
    have h3 : ∀ (a b c : Fin n → K),
        (∑ i, ∑ t, a i * (∑ j, ∑ l, b j * c l * S.sc j l t) * S.sc i t r) =
        ∑ i, ∑ j, ∑ l, a i * b j * c l * ∑ t, S.sc j l t * S.sc i t r := fun _ _ _ =>
      Finset.sum_congr rfl fun _ _ => by
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [sum_comm3]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    have hrhs1 : (∑ t, ∑ l, (∑ i, ∑ j, x i * y j * S.sc i j t) * z l * S.sc t l r) =
        ∑ i, ∑ j, ∑ l, x i * y j * z l * ∑ t, S.sc i j t * S.sc t l r := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      simp_rw [sum_comm3 (fun i j t => x i * y j * S.sc i j t * z _ * S.sc t _ r)]
      rw [sum_comm3]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hrhs2 : ((Superalgebra.koszulSign p q : ℤ) : K) *
        (∑ j, ∑ t, y j * (∑ i, ∑ l, x i * z l * S.sc i l t) * S.sc j t r) =
        ∑ i, ∑ j, ∑ l, x i * y j * z l *
          (((Superalgebra.koszulSign p q : ℤ) : K) * ∑ t, S.sc i l t * S.sc j t r) := by
      rw [h3 y x z, Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h3 x y z, hrhs1, hrhs2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hi : (S.deg i : ZMod 2) = p
    · by_cases hj : (S.deg j : ZMod 2) = q
      · rw [sc_jacobi_left S i j l r, superSign_eq_koszulSign_coe, hi, hj, mul_add]
      · simp [(S.mem_zmod2Grading_iff q).mp hy j hj]
    · simp [(S.mem_zmod2Grading_iff p).mp hx i hi]

@[simp] theorem ZGradedLieSuper.toLieSuperalgebra_bracket_apply (S : ZGradedLieSuper K n)
    (x y : Fin n → K) (k : Fin n) :
    LieSuperalgebra.bracket S.zmod2Grading x y k = ∑ i, ∑ j, x i * y j * S.sc i j k := by
  unfold ZGradedLieSuper.toLieSuperalgebra; rfl

/-- Every `ZGradedLieSuperHom` induces a Lie superalgebra homomorphism
`S₁.zmod2Grading →ₗₛ[K] S₂.zmod2Grading`. -/
def ZGradedLieSuperHom.toLieSuperalgebraHom {S₁ : ZGradedLieSuper K n₁}
    {S₂ : ZGradedLieSuper K n₂} (Φ : ZGradedLieSuperHom S₁ S₂) :
    S₁.zmod2Grading →ₗₛ[K] S₂.zmod2Grading where
  toFun x j := ∑ i, x i * Φ.mat i j
  map_add' _ _ := funext fun _ => by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]
  map_mem' := fun {p x} hx => (S₂.mem_zmod2Grading_iff p).mpr fun j hj =>
    Finset.sum_eq_zero fun i _ => by
      by_cases h0 : Φ.mat i j = 0; · simp [h0]
      · rw [Φ.map_deg i j h0] at hj; simp [(S₁.mem_zmod2Grading_iff p).mp hx i hj]
  map_bracket' x y := funext fun l => by
    simp only [ZGradedLieSuper.toLieSuperalgebra_bracket_apply]
    calc ∑ k, (∑ i, ∑ j, x i * y j * S₁.sc i j k) * Φ.mat k l
        = ∑ i, ∑ j, x i * y j * ∑ k, S₁.sc i j k * Φ.mat k l := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact sum_comm3 _
      _ = ∑ i, ∑ j, x i * y j * ∑ a, ∑ b, Φ.mat i a * Φ.mat j b * S₂.sc a b l := by
          simp_rw [Φ.map_bracket]
      _ = ∑ a, ∑ b, (∑ i, x i * Φ.mat i a) * (∑ j, y j * Φ.mat j b) * S₂.sc a b l := by
          have h1 : ∀ i, (∑ j, x i * y j * ∑ a, ∑ b, Φ.mat i a * Φ.mat j b * S₂.sc a b l) =
              ∑ a, ∑ b, ∑ j, (x i * Φ.mat i a) * (y j * Φ.mat j b) * S₂.sc a b l := fun i => by
            simp_rw [Finset.mul_sum]; rw [sum_comm3]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring
          simp_rw [h1]; rw [sum_comm3]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]

@[simp] theorem ZGradedLieSuperHom.toLieSuperalgebraHom_apply {S₁ : ZGradedLieSuper K n₁}
    {S₂ : ZGradedLieSuper K n₂} (Φ : ZGradedLieSuperHom S₁ S₂) (x : Fin n₁ → K) (j : Fin n₂) :
    Φ.toLieSuperalgebraHom x j = ∑ i, x i * Φ.mat i j := by
  unfold ZGradedLieSuperHom.toLieSuperalgebraHom; rfl

end LieSuperalgebraBridge

/-! ### Super Chevalley–Eilenberg Boundary Operator -/

section SuperBoundary

variable {K : Type*} [Field K] {n n₁ n₂ : ℕ}

private theorem shiftParity_eq_ite (a : ℤ) : shiftParity a = if a % 2 = 0 then 1 else 0 := by
  split_ifs with h
  · exact (shiftParity_eq_one_iff a).mpr h
  · exact (shiftParity_eq_zero_iff a).mpr h
private theorem chainSwapSign_eq_ite (a b : ℤ) :
    chainSwapSign a b = if a % 2 = 0 ∧ b % 2 = 0 then -1 else 1 := by
  rw [chainSwapSign_eq_neg_one_pow, shiftParity_eq_ite, shiftParity_eq_ite]; split_ifs <;> simp_all
private theorem chainSwapSign_mul_self (a b : ℤ) : chainSwapSign a b * chainSwapSign a b = 1 := by
  rw [chainSwapSign_eq_ite]; split_ifs <;> norm_num

/-- Parity sign `(-1)^{|d|}` placed in front of the superbracket in the boundary formula. -/
def bracketSign (d : ℤ) : K := if d % 2 ≠ 0 then (-1 : K) else 1
private def epsSign (d : ℤ) : K := if d % 2 = 0 then (-1 : K) else 1
private def actSign (a b : ℤ) : K := if a % 2 ≠ 0 ∧ b % 2 = 0 then (-1 : K) else 1
private theorem sign_identities (a b c : ℤ) :
    (bracketSign (K := K) b * (-(superSign a b : K)) =
      (chainSwapSign a b : K) * bracketSign (K := K) a) ∧
    ((chainSwapSign a b : K) * (chainSwapSign a c : K) * (chainSwapSign (b + c) a : K) =
      epsSign (K := K) a) ∧
    ((chainSwapSign b c : K) * (chainSwapSign (a + c) b : K) = actSign (K := K) a b) ∧
    (actSign (K := K) a b = (chainSwapSign a b : K) * epsSign (K := K) b) ∧
    (actSign (K := K) a (b + c) = (superSign a b : K) * actSign (K := K) a c) ∧
    (actSign (K := K) (a + b) c = actSign (K := K) a c * actSign (K := K) b c) ∧
    (bracketSign (K := K) a * bracketSign (K := K) b = bracketSign (K := K) (a + b)) ∧
    (epsSign (K := K) (a + b) = -(epsSign (K := K) a * epsSign (K := K) b)) ∧
    (epsSign (K := K) a = -bracketSign (K := K) a) ∧
    (actSign (K := K) a b = bracketSign (K := K) a * (superSign a b : K)) ∧
    (actSign (K := K) a b * actSign (K := K) a b = 1) := by
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
    rcases Int.emod_two_eq_zero_or_one c with hc | hc <;>
    simp [bracketSign, epsSign, actSign, superSign, chainSwapSign_eq_ite, Int.add_emod, ha, hb, hc]

/-- Koszul sign accrued by moving entries `a < b` to the front of a tuple `u`. -/
def koszulPrefix (S : ZGradedLieSuper K n) {m : ℕ} (u : Fin (m + 1) → Fin n)
    (a b : Fin (m + 1)) : ℤ :=
  (∏ t ∈ Finset.univ.filter (· < a), chainSwapSign (S.deg (u t)) (S.deg (u a))) *
  (∏ t ∈ Finset.univ.filter (fun t => t < b ∧ t ≠ a), chainSwapSign (S.deg (u t)) (S.deg (u b)))
private def skipTwo {m : ℕ} {a b : Fin (m + 1)} (_hab : a < b)
    (t : Fin m) (_ht : t.1 ≠ 0) : Fin (m + 1) :=
  if t.1 - 1 < a.1 then ⟨t.1 - 1, by omega⟩
  else if t.1 < b.1 then ⟨t.1, by omega⟩ else ⟨t.1 + 1, by omega⟩
private def unskipTwo {m : ℕ} {a b : Fin (m + 1)} (hab : a < b)
    (r : Fin (m + 1)) (ha : r ≠ a) (hb : r ≠ b) : Fin m :=
  if _ : r.1 < a.1 then ⟨r.1 + 1, by have := Fin.lt_def.mp hab; omega⟩
  else if _ : r.1 < b.1 then ⟨r.1, by have := Fin.lt_def.mp hab; omega⟩
  else ⟨r.1 - 1, by
    have := Fin.lt_def.mp hab; have := Fin.val_ne_of_ne ha; have := Fin.val_ne_of_ne hb; omega⟩

/-- Contract a tuple `u : Fin (m + 1) → Fin n` at `a < b` by placing `k` at index `0` and the
remaining entries of `u` in order at indices `1 .. m - 1`. -/
def contractTuple {m : ℕ} (u : Fin (m + 1) → Fin n) {a b : Fin (m + 1)} (hab : a < b)
    (k : Fin n) : Fin m → Fin n := fun t => if ht : t.1 = 0 then k else u (skipTwo hab t ht)
lemma sum_deg_contractTuple_of_deg (S : ZGradedLieSuper K n) {m : ℕ} {w : ℤ}
    (u : Fin (m + 1) → Fin n) (hw : ∑ r, S.deg (u r) = w)
    {a b : Fin (m + 1)} (hab : a < b) {k : Fin n} (hdeg : S.deg k = S.deg (u a) + S.deg (u b)) :
    ∑ t : Fin m, S.deg (contractTuple u hab k t) = w := by
  have hm : 0 < m := by have := Fin.lt_def.mp hab; omega
  have hlt : a.1 < b.1 := Fin.lt_def.mp hab
  have hne : ∀ (t : Fin m) (ht : t.1 ≠ 0), skipTwo hab t ht ≠ a ∧ skipTwo hab t ht ≠ b :=
    fun t ht => ⟨by unfold skipTwo; split_ifs <;>
        (intro h; have := congrArg Fin.val h; dsimp at *; omega),
      by unfold skipTwo; split_ifs <;> (intro h; have := congrArg Fin.val h; dsimp at *; omega)⟩
  have hpos : ∀ r ha hb, (unskipTwo hab r ha hb).1 ≠ 0 := fun r ha hb => by
    unfold unskipTwo; have := Fin.val_ne_of_ne ha; have := Fin.val_ne_of_ne hb
    split_ifs <;> dsimp <;> omega
  have hlr : ∀ r ha hb, skipTwo hab (unskipTwo hab r ha hb) (hpos r ha hb) = r := fun r ha hb => by
    have := Fin.val_ne_of_ne ha; have := Fin.val_ne_of_ne hb
    unfold unskipTwo; split_ifs <;>
      (unfold skipTwo; dsimp only; split_ifs <;> (apply Fin.ext; dsimp only) <;> omega)
  have hrl : ∀ t ht, unskipTwo hab (skipTwo hab t ht) (hne t ht).1 (hne t ht).2 = t :=
    fun t ht => by
      unfold skipTwo; split_ifs <;>
        (unfold unskipTwo; dsimp only; split_ifs <;> (apply Fin.ext; dsimp only) <;> omega)
  let z : Fin m := ⟨0, hm⟩; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
  have hrest : (∑ t ∈ Finset.univ.erase z, S.deg (contractTuple u hab k t)) =
      ∑ r ∈ (Finset.univ.erase a).erase b, S.deg (u r) :=
    Finset.sum_bij (fun t ht => skipTwo hab t (fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)))
      (fun t _ => Finset.mem_erase.mpr ⟨(hne t _).2,
        Finset.mem_erase.mpr ⟨(hne t _).1, Finset.mem_univ _⟩⟩)
      (fun t₁ h1 t₂ h2 heq => by
        rw [← hrl t₁ (fun h => (Finset.mem_erase.mp h1).1 (Fin.ext h)),
          ← hrl t₂ (fun h => (Finset.mem_erase.mp h2).1 (Fin.ext h))]; simp_rw [heq])
      (fun r hr => by
        have hrb := (Finset.mem_erase.mp hr).1
        have hra := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        exact ⟨unskipTwo hab r hra hrb, Finset.mem_erase.mpr
          ⟨fun hz => hpos r hra hrb (congrArg Fin.val hz), Finset.mem_univ _⟩, hlr r hra hrb⟩)
      (fun t ht => by
        have ht0 : t.1 ≠ 0 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
        simp [contractTuple, ht0])
  rw [show S.deg (contractTuple u hab k z) = S.deg (u a) + S.deg (u b) by
    simp [contractTuple, z, hdeg], hrest]
  have h1 := Finset.add_sum_erase (Finset.univ.erase a) (fun r => S.deg (u r))
    (Finset.mem_erase.mpr ⟨hab.ne', Finset.mem_univ _⟩)
  have h2 := Finset.add_sum_erase Finset.univ (fun r => S.deg (u r)) (Finset.mem_univ a); omega

private theorem sum_deg_contractTuple (S : ZGradedLieSuper K n) {m : ℕ} {w : ℤ}
    (u : Fin (m + 1) → Fin n) (hw : ∑ r, S.deg (u r) = w)
    {a b : Fin (m + 1)} (hab : a < b) {k : Fin n} (hk : S.sc (u a) (u b) k ≠ 0) :
    ∑ t : Fin m, S.deg (contractTuple u hab k t) = w :=
  sum_deg_contractTuple_of_deg S u hw hab (S.sc_grade (u a) (u b) k hk)

/-- Super Chevalley–Eilenberg boundary operator evaluated on an arbitrary weight-`w` tuple `u`. -/
noncomputable def boundaryTuple (S : ZGradedLieSuper K n) {m : ℕ} {w : ℤ} (u : Fin (m + 1) → Fin n)
    (hw : ∑ r, S.deg (u r) = w) : ChainSpace S m w :=
  ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), if hab : a < b then
    ∑ k : Fin n, @dite _ (S.sc (u a) (u b) k ≠ 0) (Classical.propDecidable _)
      (fun hk => ((koszulPrefix S u a b : K) * bracketSign (S.deg (u a)) * S.sc (u a) (u b) k) •
        wordEval S (contractTuple u hab k) (sum_deg_contractTuple S u hw hab hk))
      (fun _ => 0) else 0

lemma bracketSign_def (d : ℤ) :
    bracketSign (K := K) d = if d % 2 ≠ 0 then (-1 : K) else 1 := by unfold bracketSign; rfl

lemma koszulPrefix_def (S : ZGradedLieSuper K n) {m : ℕ} (u : Fin (m + 1) → Fin n)
    (a b : Fin (m + 1)) :
    koszulPrefix S u a b =
      (∏ t ∈ Finset.univ.filter (· < a), chainSwapSign (S.deg (u t)) (S.deg (u a))) *
      (∏ t ∈ Finset.univ.filter (fun t => t < b ∧ t ≠ a),
        chainSwapSign (S.deg (u t)) (S.deg (u b))) := by unfold koszulPrefix; rfl

lemma contractTuple_apply {m : ℕ} (u : Fin (m + 1) → Fin n) {a b : Fin (m + 1)} (hab : a < b)
    (k : Fin n) (t : Fin m) :
    contractTuple u hab k t =
      if t.1 = 0 then k else if _ : t.1 - 1 < a.1 then u ⟨t.1 - 1, by omega⟩
      else if _ : t.1 < b.1 then u ⟨t.1, by omega⟩ else u ⟨t.1 + 1, by omega⟩ := by
  unfold contractTuple skipTwo; split_ifs <;> rfl

theorem boundaryTuple_apply_dec (S : ZGradedLieSuper K n) {m : ℕ} {w : ℤ}
    (u : Fin (m + 1) → Fin n) (hw : ∑ r, S.deg (u r) = w) (y : SuperWord S.deg m w) :
    boundaryTuple S u hw y =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), if hab : a < b then
        ∑ k : Fin n, if hdeg : S.deg k = S.deg (u a) + S.deg (u b) then
          (koszulPrefix S u a b : K) * bracketSign (S.deg (u a)) * S.sc (u a) (u b) k *
            wordEval S (contractTuple u hab k) (sum_deg_contractTuple_of_deg S u hw hab hdeg) y
        else 0
      else 0 := by
  unfold boundaryTuple; simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hab
  · simp only [Finset.sum_apply]; refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hsc : S.sc (u a) (u b) k = 0
    · by_cases hdeg : S.deg k = S.deg (u a) + S.deg (u b) <;> simp [hsc, hdeg]
    · have hdeg := S.sc_grade (u a) (u b) k hsc; simp [hsc, hdeg]
  · rfl
private abbrev consFin {m : ℕ} (x : Fin n) (v : Fin m → Fin n) : Fin (m + 1) → Fin n :=
  Fin.cons (α := fun _ => Fin n) x v
private theorem sum_deg_consFin (S : ZGradedLieSuper K n) {m : ℕ} (x : Fin n) (v : Fin m → Fin n) :
    ∑ r, S.deg (consFin x v r) = S.deg x + ∑ r, S.deg (v r) := by rw [Fin.sum_univ_succ]; rfl
private theorem consFin_tail {m : ℕ} (u : Fin (m + 1) → Fin n) :
    consFin (u 0) (Fin.tail u) = u := funext fun t => Fin.cases rfl (fun _ => rfl) t
private theorem consFin_swap01 {m : ℕ} (y z : Fin n) (v : Fin m → Fin n)
    (h1 : (0 : Fin (m + 2)).1 + 1 < m + 2) :
    consFin y (consFin z v) ∘ Equiv.swap (0 : Fin (m + 2)) ⟨(0 : Fin (m + 2)).1 + 1, h1⟩ =
      consFin z (consFin y v) := funext fun t =>
  Fin.cases (by rw [Function.comp_apply, Equiv.swap_apply_left]; rfl) (fun s =>
    Fin.cases (by
      rw [Function.comp_apply, show (0 : Fin (m + 1)).succ = ⟨(0 : Fin (m + 2)).1 + 1, h1⟩ from
        Fin.ext rfl, Equiv.swap_apply_right]; rfl) (fun r => by
      have h1' : r.succ.succ ≠ ⟨(0 : Fin (m + 2)).1 + 1, h1⟩ := fun h => by
        have := congrArg Fin.val h; simp only [Fin.val_succ, Fin.val_zero] at this; omega
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h1']; rfl) s) t
private theorem filter_lt_succ {m : ℕ} (i : Fin m) :
    Finset.univ.filter (· < i.succ) = insert 0 ((Finset.univ.filter (· < i)).image Fin.succ) := by
  ext t; exact Fin.cases (by simp) (fun _ => by simp [Fin.succ_lt_succ_iff]) t
private theorem neg_one_pow_eq_of_mod_two_eq {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add, pow_mul, pow_mul]
  norm_num
private noncomputable def evalW (S : ZGradedLieSuper K n) {m : ℕ} (w : ℤ) (u : Fin m → Fin n) :
    ChainSpace S m w := if hw : ∑ r, S.deg (u r) = w then wordEval S u hw else 0
private theorem evalW_eq (S : ZGradedLieSuper K n) {m : ℕ} {w : ℤ} (u : Fin m → Fin n)
    (hw : ∑ r, S.deg (u r) = w) : evalW S w u = wordEval S u hw := by unfold evalW; split_ifs; rfl
private theorem evalW_eq_zero (S : ZGradedLieSuper K n) {m : ℕ} {w : ℤ} (u : Fin m → Fin n)
    (hw : ∑ r, S.deg (u r) ≠ w) : evalW S w u = 0 := by
  unfold evalW; exact dite_eq_right_iff.mpr fun h => (hw h).elim
private theorem evalW_comp_adjSwap (S : ZGradedLieSuper K n) {m : ℕ} (w : ℤ) (u : Fin m → Fin n)
    (r : Fin m) (hr : r.1 + 1 < m) :
    evalW S w (u ∘ Equiv.swap r ⟨r.1 + 1, hr⟩) =
      chainSwapSign (S.deg (u r)) (S.deg (u ⟨r.1 + 1, hr⟩)) • evalW S w u := by
  have hsum : ∑ t, S.deg ((u ∘ Equiv.swap r ⟨r.1 + 1, hr⟩) t) = ∑ t, S.deg (u t) :=
    Equiv.sum_comp (Equiv.swap r ⟨r.1 + 1, hr⟩) (fun t => S.deg (u t))
  by_cases hw : ∑ t, S.deg (u t) = w
  · rw [evalW_eq S _ (hsum.trans hw), evalW_eq S u hw]; exact wordEval_comp_adjSwap S u r hr hw
  · rw [evalW_eq_zero S _ (by rwa [hsum]), evalW_eq_zero S u hw, smul_zero]
private theorem evalW_comp_perm (S : ZGradedLieSuper K n) {m : ℕ} (w : ℤ) (u : Fin m → Fin n)
    (σ : Equiv.Perm (Fin m)) :
    evalW S w (u ∘ σ) = ((-1 : ℤ) ^ permParity S.deg u σ) • evalW S w u := by
  have hsum : ∑ t, S.deg ((u ∘ σ) t) = ∑ t, S.deg (u t) := Equiv.sum_comp σ (fun t => S.deg (u t))
  by_cases hw : ∑ t, S.deg (u t) = w
  · rw [evalW_eq S _ (hsum.trans hw), evalW_eq S u hw]; exact wordEval_comp_perm S u σ hw
  · rw [evalW_eq_zero S _ (by rwa [hsum]), evalW_eq_zero S u hw, smul_zero]
private theorem evalW_cons_swap (S : ZGradedLieSuper K n) {m : ℕ} (w : ℤ) (x y : Fin n)
    (u : Fin m → Fin n) :
    evalW S w (consFin x (consFin y u)) =
      chainSwapSign (S.deg x) (S.deg y) • evalW S w (consFin y (consFin x u)) := by
  have h01 : (0 : Fin (m + 2)).1 + 1 < m + 2 := Nat.succ_lt_succ (Nat.succ_pos m)
  rw [← consFin_swap01 y x u h01, evalW_comp_adjSwap,
    show consFin y (consFin x u) 0 = y from rfl,
    show consFin y (consFin x u) ⟨(0 : Fin (m + 2)).1 + 1, h01⟩ = x from rfl, chainSwapSign_symm]
private theorem isValidWord_sort_of_not_hasEvenRepeat (deg : Fin n → ℤ) {m : ℕ}
    (v : Fin m → Fin n) (hno : ¬ HasEvenRepeat deg v) : IsValidWord deg (v ∘ Tuple.sort v) := by
  refine ⟨fun _ _ hab => Tuple.monotone_sort v (le_of_lt hab), fun a b hab hveq => ?_⟩
  by_contra hne
  have h1 : shiftParity (deg ((v ∘ Tuple.sort v) a)) = 1 := by
    have := shiftParity_lt_two (deg ((v ∘ Tuple.sort v) a)); omega
  rcases lt_or_gt_of_ne ((Tuple.sort v).injective.ne hab.ne) with hlt | hlt
  · exact hno ⟨Tuple.sort v a, Tuple.sort v b, hlt, hveq, h1⟩
  · exact hno ⟨Tuple.sort v b, Tuple.sort v a, hlt, hveq.symm, by
      change shiftParity (deg ((v ∘ Tuple.sort v) b)) = 1; rw [← hveq]; exact h1⟩
private theorem neg_one_pow_permParity_adjSwap_of_not_hasEvenRepeat (deg : Fin n → ℤ)
    {m : ℕ} (v : Fin m → Fin n) (hno : ¬ HasEvenRepeat deg v) (r : Fin m) (hr : r.1 + 1 < m) :
    ((-1 : ℤ) ^ permParity deg v (Equiv.swap r ⟨r.1 + 1, hr⟩)) =
      chainSwapSign (deg (v r)) (deg (v ⟨r.1 + 1, hr⟩)) := by
  let S₀ : ZGradedLieSuper ℚ n :=
    { deg := deg, sc := fun _ _ _ => 0, sc_grade := fun _ _ _ h => (h rfl).elim,
      sc_skew := fun _ _ _ => by simp, sc_jacobi := fun _ _ _ _ => by simp }
  have heq := (wordEval_comp_perm S₀ v (Equiv.swap r ⟨r.1 + 1, hr⟩) rfl).symm.trans
    (wordEval_comp_adjSwap S₀ v r hr rfl)
  let vs : SuperWord S₀.deg m (∑ t, S₀.deg (v t)) :=
    ⟨v ∘ Tuple.sort v, isValidWord_sort_of_not_hasEvenRepeat deg v hno,
      Equiv.sum_comp (Tuple.sort v) (fun t => S₀.deg (v t))⟩
  have hv_ne : wordEval S₀ v rfl ≠ 0 := fun hz => by
    have hsort := wordEval_comp_perm S₀ v (Tuple.sort v) rfl; rw [hz, smul_zero] at hsort
    have hval := congrFun ((wordEval_superWord S₀ vs).symm.trans hsort) vs; simp at hval
  have hzero : (((-1 : ℤ) ^ permParity deg v (Equiv.swap r ⟨r.1 + 1, hr⟩) -
      chainSwapSign (deg (v r)) (deg (v ⟨r.1 + 1, hr⟩)) : ℤ) : ℚ) = 0 := by
    by_contra hc; apply hv_ne; ext x
    have hx := congrFun (show (((-1 : ℤ) ^ permParity deg v (Equiv.swap r ⟨r.1 + 1, hr⟩) -
        chainSwapSign (deg (v r)) (deg (v ⟨r.1 + 1, hr⟩))) : ℤ) • wordEval S₀ v rfl = 0 by
      rw [sub_smul, heq, sub_self]) x
    rw [Pi.smul_apply, zsmul_eq_mul, Pi.zero_apply] at hx
    exact (mul_eq_zero.mp hx).resolve_left hc
  exact sub_eq_zero.mp (Int.cast_eq_zero.mp hzero)
private theorem equivariant_zero_of_hasEvenRepeat {V : Type*} [AddCommGroup V] [Module K V]
    (h2 : (2 : K) ≠ 0) (deg : Fin n → ℤ) {m : ℕ} (F : (Fin m → Fin n) → V)
    (hadj : ∀ u r hr, F (u ∘ Equiv.swap r ⟨r.1 + 1, hr⟩) =
      chainSwapSign (deg (u r)) (deg (u ⟨r.1 + 1, hr⟩)) • F u)
    {u : Fin m → Fin n} (hrep : HasEvenRepeat deg u) : F u = 0 := by
  have hsign : ∀ (v : Fin m → Fin n) (σ : Equiv.Perm (Fin m)),
      ∃ s : ℤ, s * s = 1 ∧ F (v ∘ σ) = s • F v := fun v σ => by
    induction σ using perm_adjSwap_induction with
    | hone => exact ⟨1, by norm_num, by simp⟩
    | hadj σ r hr ih =>
      rcases ih with ⟨s, hs, hih⟩
      refine ⟨chainSwapSign (deg (v (σ r))) (deg (v (σ ⟨r.1 + 1, hr⟩))) * s, ?_, ?_⟩
      · trans (chainSwapSign (deg (v (σ r))) (deg (v (σ ⟨r.1 + 1, hr⟩))) *
          chainSwapSign (deg (v (σ r))) (deg (v (σ ⟨r.1 + 1, hr⟩)))) * (s * s)
        · ring
        · rw [chainSwapSign_mul_self, hs, one_mul]
      · have h := hadj (v ∘ σ) r hr; simp only [Function.comp_apply] at h
        change F ((v ∘ σ) ∘ Equiv.swap r ⟨r.1 + 1, hr⟩) = _; rw [h, hih, smul_smul]
  rcases hrep with ⟨a, b, hab, heq, hpar⟩
  have hm : 1 < m := by have := Fin.lt_def.mp hab; omega
  let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, hm⟩
  let σ₁ := Equiv.swap i0 a; let σ := σ₁ * Equiv.swap i1 (σ₁.symm b)
  have hσ0 : σ i0 = a := by
    have hne : i0 ≠ σ₁.symm b := fun h => hab.ne' (by simpa [σ₁] using (congrArg σ₁ h).symm)
    have hne01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
    change σ₁ (Equiv.swap i1 (σ₁.symm b) i0) = a
    rw [Equiv.swap_apply_of_ne_of_ne hne01 hne]; simp [σ₁]
  let u' := u ∘ σ
  have hu'01 : u' i0 = u' i1 := by simp [u', hσ0, show σ i1 = b by simp [σ], heq]
  have hfix : u' ∘ Equiv.swap i0 i1 = u' := funext fun t => by
    by_cases h0 : t = i0; · subst h0; simp [hu'01]
    · by_cases h1 : t = i1; · subst h1; simp [hu'01]
      · simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
  have hneg : F u' = -F u' := by
    have h := hadj u' i0 hm
    rw [show (⟨i0.1 + 1, hm⟩ : Fin m) = i1 from Fin.ext rfl, hfix, ← hu'01,
      show chainSwapSign (deg (u' i0)) (deg (u' i0)) = -1 by
        rw [chainSwapSign_eq_neg_one_pow]; simp [u', hσ0, hpar]] at h
    simpa using h
  have hu'0 : F u' = 0 := (smul_eq_zero.mp (by
    rw [two_smul]; conv_lhs => rhs; rw [hneg]
    exact add_neg_cancel (F u') : (2 : K) • F u' = 0)).resolve_left h2
  rcases hsign u σ with ⟨s, hs, hperm⟩; change F u' = s • F u at hperm; rw [hu'0] at hperm
  calc F u = (s * s) • F u := by rw [hs, one_smul]
    _ = 0 := by rw [mul_smul, ← hperm, smul_zero]
private theorem equivariant_comp_perm {V : Type*} [AddCommGroup V] [Module K V]
    (h2 : (2 : K) ≠ 0) (deg : Fin n → ℤ) {m : ℕ} (F : (Fin m → Fin n) → V)
    (hadj : ∀ u r hr, F (u ∘ Equiv.swap r ⟨r.1 + 1, hr⟩) =
      chainSwapSign (deg (u r)) (deg (u ⟨r.1 + 1, hr⟩)) • F u)
    (u : Fin m → Fin n) (σ : Equiv.Perm (Fin m)) :
    F (u ∘ σ) = ((-1 : ℤ) ^ permParity deg u σ) • F u := by
  by_cases hrep : HasEvenRepeat deg u
  · have hrep' : HasEvenRepeat deg (u ∘ σ) := by
      rcases hrep with ⟨a, b, hab, heq, hpar⟩
      rcases lt_or_gt_of_ne (σ.symm.injective.ne hab.ne) with hlt | hlt
      · exact ⟨σ.symm a, σ.symm b, hlt, by simpa using heq, by simpa using hpar⟩
      · exact ⟨σ.symm b, σ.symm a, hlt, by simpa using heq.symm, by
          simp only [Function.comp_apply, Equiv.apply_symm_apply]; rw [← heq]; exact hpar⟩
    rw [equivariant_zero_of_hasEvenRepeat h2 deg F hadj hrep',
      equivariant_zero_of_hasEvenRepeat h2 deg F hadj hrep, smul_zero]
  · induction σ using perm_adjSwap_induction with
    | hone => simp [permParity_one]
    | hadj σ r hr ih =>
      have hnoσ : ¬ HasEvenRepeat deg (u ∘ σ) := by
        rintro ⟨a, b, hab, heq, hpar⟩
        rcases lt_or_gt_of_ne (σ.injective.ne hab.ne) with hlt | hlt
        · exact hrep ⟨σ a, σ b, hlt, heq, hpar⟩
        · exact hrep ⟨σ b, σ a, hlt, heq.symm, by
            change shiftParity (deg ((u ∘ σ) b)) = 1; rw [← heq]; exact hpar⟩
      have hsign := neg_one_pow_permParity_adjSwap_of_not_hasEvenRepeat deg (u ∘ σ) hnoσ r hr
      simp only [Function.comp_apply] at hsign
      have hpow := neg_one_pow_eq_of_mod_two_eq (permParity_mul deg u σ (Equiv.swap r ⟨r.1 +
        1, hr⟩))
      have h := hadj (u ∘ σ) r hr; simp only [Function.comp_apply] at h
      change F ((u ∘ σ) ∘ Equiv.swap r ⟨r.1 + 1, hr⟩) = _
      rw [h, ← hsign, ih, smul_smul, ← pow_add, ← hpow]
private noncomputable def linOfEquiv {V : Type*} [AddCommGroup V] [Module K V]
    (S : ZGradedLieSuper K n) {m : ℕ} {w : ℤ} (F : (Fin m → Fin n) → V) :
    ChainSpace S m w →ₗ[K] V where
  toFun c := ∑ u : SuperWord S.deg m w, c u • F u.1
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, smul_smul]
private theorem linOfEquiv_evalW {V : Type*} [AddCommGroup V] [Module K V]
    (S : ZGradedLieSuper K n) (h2 : (2 : K) ≠ 0) {m : ℕ} {w : ℤ} (F : (Fin m → Fin n) → V)
    (hzero : ∀ u, ∑ r, S.deg (u r) ≠ w → F u = 0)
    (hadj : ∀ u r hr, F (u ∘ Equiv.swap r ⟨r.1 + 1, hr⟩) =
      chainSwapSign (S.deg (u r)) (S.deg (u ⟨r.1 + 1, hr⟩)) • F u)
    (u : Fin m → Fin n) : linOfEquiv S (w := w) F (evalW S w u) = F u := by
  by_cases hw : ∑ r, S.deg (u r) = w
  · rw [evalW_eq S u hw]
    by_cases hno : HasEvenRepeat S.deg u
    · rw [wordEval_eq_zero_of_hasEvenRepeat S hw hno, map_zero,
        equivariant_zero_of_hasEvenRepeat h2 S.deg F hadj hno]
    · set v := u ∘ Tuple.sort u
      have hsum : ∑ r, S.deg (v r) = w := (Equiv.sum_comp (Tuple.sort u) _).trans hw
      have hu_eq : u = v ∘ (Tuple.sort u).symm := funext fun r => by simp [v]
      let vs : SuperWord S.deg m w := ⟨v, isValidWord_sort_of_not_hasEvenRepeat S.deg u hno, hsum⟩
      have hwe : wordEval S u hw =
          ((-1 : ℤ) ^ permParity S.deg v (Tuple.sort u).symm) • Pi.single vs 1 := by
        conv_lhs => rw [← evalW_eq S u hw, hu_eq]
        rw [evalW_comp_perm, evalW_eq S v hsum, wordEval_superWord S vs]
      rw [hwe, map_zsmul]; simp only [linOfEquiv, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply,
        ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hp := equivariant_comp_perm h2 S.deg F hadj v (Tuple.sort u).symm
      rw [← hu_eq] at hp; exact hp.symm
  · rw [evalW_eq_zero S u hw, map_zero, hzero u hw]
private theorem consFin_comp_adjSwap_succ {m : ℕ} (x : Fin n) (v : Fin m → Fin n)
    (r : Fin m) (hr : r.1 + 1 < m) :
    consFin x v ∘ Equiv.swap r.succ ⟨r.succ.1 + 1, Nat.succ_lt_succ hr⟩ =
      consFin x (v ∘ Equiv.swap r ⟨r.1 + 1, hr⟩) := by
  have hreq : (⟨r.succ.1 + 1, Nat.succ_lt_succ hr⟩ : Fin (m + 1)) = (⟨r.1 + 1, hr⟩ : Fin m).succ :=
    Fin.ext rfl
  funext t; refine Fin.cases ?_ (fun s => ?_) t
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero r).symm
      (by rw [hreq]; exact (Fin.succ_ne_zero _).symm)]; rfl
  · by_cases h1 : s = r
    · subst h1; rw [Function.comp_apply, Equiv.swap_apply_left, hreq]
      simp only [consFin, Fin.cons_succ, Function.comp_apply, Equiv.swap_apply_left]
    · by_cases h2 : s = ⟨r.1 + 1, hr⟩
      · subst h2; rw [Function.comp_apply, ← hreq, Equiv.swap_apply_right, hreq]
        simp only [consFin, Fin.cons_succ, Function.comp_apply, Equiv.swap_apply_right]
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne h1)
          (by rw [hreq]; exact (Fin.succ_injective _).ne h2)]
        simp only [consFin, Fin.cons_succ, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
private noncomputable def consW (S : ZGradedLieSuper K n) (x : Fin n) {m : ℕ} {w' w : ℤ} :
    ChainSpace S m w' →ₗ[K] ChainSpace S (m + 1) w :=
  linOfEquiv S fun u => evalW S w (consFin x u)
private theorem consW_evalW (S : ZGradedLieSuper K n) (h2 : (2 : K) ≠ 0) (x : Fin n)
    {m : ℕ} {w' w : ℤ} (hw : S.deg x + w' = w) (v : Fin m → Fin n) :
    consW S x (w' := w') (w := w) (evalW S w' v) = evalW S w (consFin x v) :=
  linOfEquiv_evalW S h2 _
    (fun u hu => evalW_eq_zero S _ (by rw [sum_deg_consFin S]; omega))
    (fun u r hr => by
      rw [← consFin_comp_adjSwap_succ, evalW_comp_adjSwap,
        show (⟨r.succ.1 + 1, Nat.succ_lt_succ hr⟩ : Fin (m + 1)) = (⟨r.1 + 1, hr⟩ : Fin m).succ from
          Fin.ext rfl]; rfl) v
private theorem consW_eq_zero_of_ne (S : ZGradedLieSuper K n) (x : Fin n) {m : ℕ} {w' w : ℤ}
    (hw : S.deg x + w' ≠ w) (c : ChainSpace S m w') : consW S x (w := w) c = 0 :=
  Finset.sum_eq_zero fun u _ => by
    dsimp only; rw [evalW_eq_zero S _ (by rw [sum_deg_consFin S, u.2.2]; exact hw), smul_zero]
private theorem chain_ext_evalW {V : Type*} [AddCommGroup V] [Module K V]
    (S : ZGradedLieSuper K n) {m : ℕ} {w : ℤ} (L₁ L₂ : ChainSpace S m w →ₗ[K] V)
    (h : ∀ u : Fin m → Fin n, L₁ (evalW S w u) = L₂ (evalW S w u)) : L₁ = L₂ :=
  LinearMap.ext fun c => by
    have hc : c = ∑ u : SuperWord S.deg m w, c u • evalW S w u.1 := by
      ext z; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single z
        (fun u _ hu => by
          rw [evalW_eq S u.1 u.2.2, wordEval_superWord, Pi.single_eq_of_ne (Ne.symm hu), mul_zero])
        (fun h' => (h' (Finset.mem_univ _)).elim),
        evalW_eq S z.1 z.2.2, wordEval_superWord, Pi.single_eq_same, mul_one]
    rw [hc, map_sum, map_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [map_smul, map_smul, h u.1]
private theorem chain_ext_cons {V : Type*} [AddCommGroup V] [Module K V]
    (S : ZGradedLieSuper K n) (h2 : (2 : K) ≠ 0) {m : ℕ} {w : ℤ}
    (L₁ L₂ : ChainSpace S (m + 1) w →ₗ[K] V)
    (h : ∀ (x : Fin n) (w' : ℤ) (c : ChainSpace S m w'), S.deg x + w' = w →
      L₁ (consW S x (w' := w') (w := w) c) = L₂ (consW S x (w' := w') (w := w) c)) : L₁ = L₂ :=
  chain_ext_evalW S L₁ L₂ fun u => by
    have hu : evalW S w u = consW S (u 0) (w' := w - S.deg (u 0)) (w := w)
        (evalW S (w - S.deg (u 0)) (Fin.tail u)) := by
      rw [consW_evalW S h2 (u 0) (by omega), consFin_tail]
    rw [hu]; exact h (u 0) (w - S.deg (u 0)) _ (by omega)
private theorem consW_comm (S : ZGradedLieSuper K n) (h2 : (2 : K) ≠ 0) (x y : Fin n)
    {m : ℕ} {w'' w : ℤ} (c : ChainSpace S m w'') :
    consW S x (w' := S.deg y + w'') (w := w) (consW S y (w' := w'') c) =
      chainSwapSign (S.deg x) (S.deg y) •
        consW S y (w' := S.deg x + w'') (w := w) (consW S x (w' := w'') c) := by
  by_cases hw : S.deg x + S.deg y + w'' = w
  · have hlin := chain_ext_evalW S
      ((consW S x (m := m + 1) (w' := S.deg y + w'') (w := w)).comp (consW S y (m := m) (w' :=
        w'')))
      ((chainSwapSign (S.deg x) (S.deg y) : K) •
        ((consW S y (m := m + 1) (w' := S.deg x + w'') (w := w)).comp
          (consW S x (m := m) (w' := w'')))) fun u => by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply]
      rw [consW_evalW S h2 y rfl, consW_evalW S h2 x (by omega), consW_evalW S h2 x rfl,
        consW_evalW S h2 y (by omega), evalW_cons_swap, Int.cast_smul_eq_zsmul]
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, Int.cast_smul_eq_zsmul] using
      congrArg (fun f => f c) hlin
  · rw [consW_eq_zero_of_ne S x (by omega), consW_eq_zero_of_ne S y (by omega), smul_zero]
private theorem consW_comm_sub (S : ZGradedLieSuper K n) (h2 : (2 : K) ≠ 0) (y z : Fin n)
    {m : ℕ} {w0 w : ℤ} (a b : K) (c : ChainSpace S m w0)
    (hz : w - S.deg z = S.deg y + w0) (hy : w - S.deg y = S.deg z + w0) :
    (a * b) • consW S z (w' := w - S.deg z) (w := w) (consW S y (w' := w0) (w := w - S.deg z) c) =
      ((chainSwapSign (S.deg y) (S.deg z) : K) * (b * a)) • consW S y (w' := w - S.deg y) (w := w)
        (consW S z (w' := w0) (w := w - S.deg y) c) := by
  rw [hz, hy, consW_comm S h2 z y, ← Int.cast_smul_eq_zsmul K, smul_smul,
    chainSwapSign_symm (S.deg z) (S.deg y)]; congr 1; ring
private noncomputable def adTupleW (S : ZGradedLieSuper K n) (x : Fin n) :
    ∀ {m : ℕ} (w : ℤ), (Fin m → Fin n) → ChainSpace S m w
  | 0, _, _ => 0
  | _ + 1, w, u => ∑ j, ∑ k : Fin n,
      ((∏ t ∈ Finset.univ.filter (· < j), (chainSwapSign (S.deg (u t)) (S.deg (u j)) : K)) *
        bracketSign (S.deg x) * S.sc x (u j) k) • evalW S w (consFin k (u ∘ j.succAbove))
private theorem adTupleW_eq_zero (S : ZGradedLieSuper K n) (x : Fin n) :
    ∀ {m : ℕ} {w : ℤ} (u : Fin m → Fin n), S.deg x + ∑ r, S.deg (u r) ≠ w → adTupleW S x w u = 0
  | 0, _, _, _ => rfl
  | _ + 1, w, u, hw => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by
      by_cases hk : S.sc x (u j) k = 0; · simp [hk]
      · rw [evalW_eq_zero S _ (by
          rw [sum_deg_consFin S, S.sc_grade x (u j) k hk]; simp only [Function.comp_apply]
          have := Fin.sum_univ_succAbove (fun r => S.deg (u r)) j; omega), smul_zero]
private theorem adTupleW_cons (S : ZGradedLieSuper K n) (h2 : (2 : K) ≠ 0) (x y : Fin n)
    {m : ℕ} (w : ℤ) (v : Fin m → Fin n) :
    adTupleW S x w (consFin y v) =
      (∑ k : Fin n, (bracketSign (S.deg x) * S.sc x y k) •
        consW S k (w' := w - S.deg x - S.deg y) (evalW S (w - S.deg x - S.deg y) v)) +
      actSign (K := K) (S.deg x) (S.deg y) •
        consW S y (w' := w - S.deg y) (adTupleW S x (w - S.deg y) v) := by
  have hhead : ∀ k, ((∏ t ∈ Finset.univ.filter (· < (0 : Fin (m + 1))),
        (chainSwapSign (S.deg (consFin y v t)) (S.deg (consFin y v 0)) : K)) *
        bracketSign (S.deg x) * S.sc x (consFin y v 0) k) •
        evalW S w (consFin k (consFin y v ∘ (0 : Fin (m + 1)).succAbove)) =
      (bracketSign (S.deg x) * S.sc x y k) •
        consW S k (w' := w - S.deg x - S.deg y) (evalW S (w - S.deg x - S.deg y) v) := fun k => by
    by_cases hk : S.sc x y k = 0; · simp [consFin, hk]
    · rw [show Finset.univ.filter (· < (0 : Fin (m + 1))) = ∅ by ext t; simp, Finset.prod_empty,
        one_mul, consW_evalW S h2 k (by rw [S.sc_grade x y k hk]; omega),
        show consFin y v ∘ (0 : Fin (m + 1)).succAbove = v from funext fun _ => by simp [consFin]]
      rfl
  cases m with
  | zero =>
    dsimp only [adTupleW]; rw [Fin.sum_univ_one, map_zero, smul_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ => hhead k
  | succ m =>
    dsimp only [adTupleW]; rw [Fin.sum_univ_succ]; congr 1
    · exact Finset.sum_congr rfl fun k _ => hhead k
    · rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : S.sc x (v i) k = 0; · simp [consFin, hk]
      · rw [map_smul, consW_evalW S h2 y (by omega), smul_smul]
        have hprod : (∏ t ∈ Finset.univ.filter (· < i.succ),
            (chainSwapSign (S.deg (consFin y v t)) (S.deg (v i)) : K)) =
            (chainSwapSign (S.deg y) (S.deg (v i)) : K) *
            ∏ t ∈ Finset.univ.filter (· < i), (chainSwapSign (S.deg (v t)) (S.deg (v i)) : K) := by
          rw [filter_lt_succ, Finset.prod_insert (by simp),
            Finset.prod_image (fun _ _ _ _ h => Fin.succ_injective _ h)]; rfl
        have heq : consFin k (consFin y v ∘ i.succ.succAbove) =
            consFin k (consFin y (v ∘ i.succAbove)) := funext fun t =>
          Fin.cases rfl (fun s => Fin.cases (by simp [consFin])
            (fun _ => by simp [consFin, Fin.removeNth]) s) t
        rw [heq, evalW_cons_swap, smul_comm, ← Int.cast_smul_eq_zsmul K, smul_smul]
        congr 1; simp only [consFin, Fin.cons_succ]; rw [hprod, S.sc_grade x (v i) k hk]
        trans ((chainSwapSign (S.deg y) (S.deg (v i)) : K) *
          (chainSwapSign (S.deg x + S.deg (v i)) (S.deg y) : K)) *
          ((∏ t ∈ Finset.univ.filter (· < i), (chainSwapSign (S.deg (v t)) (S.deg (v i)) : K)) *
            bracketSign (S.deg x) * S.sc x (v i) k)
        · ring
        · rw [(sign_identities (K := K) (S.deg x) (S.deg y) (S.deg (v i))).2.2.1]
private noncomputable def bTupleW (S : ZGradedLieSuper K n) {m : ℕ} (w : ℤ)
    (u : Fin (m + 1) → Fin n) : ChainSpace S m w :=
  ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), if hab : a < b then
    ∑ k : Fin n, ((koszulPrefix S u a b : K) * bracketSign (S.deg (u a)) * S.sc (u a) (u b) k) •
      evalW S w (contractTuple u hab k) else 0
private theorem bTupleW_eq (S : ZGradedLieSuper K n) {m : ℕ} {w : ℤ} (u : Fin (m + 1) → Fin n)
    (hw : ∑ r, S.deg (u r) = w) : bTupleW S w u = boundaryTuple S u hw :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    split_ifs with hab
    · refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk; · rw [evalW_eq S _ (sum_deg_contractTuple S u hw hab hk)]
      · rw [not_ne_iff.mp hk, mul_zero, zero_smul]
    · rfl
private theorem bTupleW_eq_zero (S : ZGradedLieSuper K n) {m : ℕ} {w : ℤ}
    (u : Fin (m + 1) → Fin n) (hw : ∑ r, S.deg (u r) ≠ w) : bTupleW S w u = 0 :=
  Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
    split_ifs with hab
    · exact Finset.sum_eq_zero fun k _ => by
        by_cases hk : S.sc (u a) (u b) k = 0; · simp [hk]
        · rw [evalW_eq_zero S _ (by have := sum_deg_contractTuple S u rfl hab hk; omega), smul_zero]
    · rfl
private theorem bTupleW_cons (S : ZGradedLieSuper K n) (h2 : (2 : K) ≠ 0) (x : Fin n)
    {m : ℕ} (w : ℤ) (v : Fin (m + 1) → Fin n) :
    bTupleW S w (consFin x v) = adTupleW S x w v +
      epsSign (K := K) (S.deg x) • consW S x (w' := w - S.deg x) (bTupleW S (w - S.deg x) v) := by
  unfold bTupleW; rw [Fin.sum_univ_succ]; congr 1
  · rw [Fin.sum_univ_succ]; simp only [lt_irrefl, ↓reduceDIte, zero_add, Fin.succ_pos]
    dsimp only [adTupleW]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have hkp : koszulPrefix S (consFin x v) 0 j.succ =
        ∏ t ∈ Finset.univ.filter (· < j), chainSwapSign (S.deg (v t)) (S.deg (v j)) := by
      unfold koszulPrefix
      have h1 : Finset.univ.filter (fun t : Fin (m + 2) => t < j.succ ∧ t ≠ 0) =
          (Finset.univ.filter (· < j)).image Fin.succ := by
        ext t; exact Fin.cases (by simp) (fun _ => by simp [Fin.succ_lt_succ_iff]) t
      rw [show Finset.univ.filter (· < (0 : Fin (m + 2))) = ∅ by ext t; simp, Finset.prod_empty,
        one_mul, h1, Finset.prod_image (fun _ _ _ _ h => Fin.succ_injective _ h)]; rfl
    have hct : contractTuple (consFin x v) (Fin.succ_pos j) k = consFin k (v ∘ j.succAbove) :=
      funext fun t => Fin.cases (by simp [contractTuple]) (fun s => by
        have hs : s.succ.1 ≠ 0 := Nat.succ_ne_zero s.1
        simp only [contractTuple, hs, ↓reduceDIte, consFin, Fin.cons_succ, Function.comp_apply]
        have hsk : skipTwo (Fin.succ_pos j) s.succ hs = (j.succAbove s).succ := by
          unfold skipTwo Fin.succAbove; apply Fin.ext
          split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ,
            Fin.val_zero] at * <;>
            omega
        rw [hsk]; rfl) t
    rw [hkp, Int.cast_prod, hct]; rfl
  · rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_succ, map_sum, Finset.smul_sum,
      dite_eq_right_iff.mpr (fun h => (not_lt.mpr (Fin.zero_le a.succ) h).elim), zero_add]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a < b
    · cases m with
      | zero => exact absurd hab (by omega)
      | succ m =>
        have hab' : a.succ < b.succ := Fin.succ_lt_succ_iff.mpr hab
        simp only [hab, hab', ↓reduceDIte, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : S.sc (v a) (v b) k = 0; · simp [consFin, hk]
        · rw [map_smul, consW_evalW S h2 x (by omega), smul_smul]
          have hkp : koszulPrefix S (consFin x v) a.succ b.succ =
              chainSwapSign (S.deg x) (S.deg (v a)) * chainSwapSign (S.deg x) (S.deg (v b)) *
                koszulPrefix S v a b := by
            unfold koszulPrefix
            have hfb : Finset.univ.filter (fun t => t < b.succ ∧ t ≠ a.succ) =
                insert 0 ((Finset.univ.filter (fun t => t < b ∧ t ≠ a)).image Fin.succ) := by
              ext t; exact Fin.cases (by simp [(Fin.succ_ne_zero a).symm])
                (fun _ => by simp [Fin.succ_lt_succ_iff]) t
            rw [filter_lt_succ, hfb, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
              Finset.prod_image (fun _ _ _ _ h => Fin.succ_injective _ h),
              Finset.prod_image (fun _ _ _ _ h => Fin.succ_injective _ h)]
            simp only [consFin, Fin.cons_zero, Fin.cons_succ]; ring
          have hct : contractTuple (consFin x v) hab' k =
              consFin k (consFin x (Fin.tail (contractTuple v hab k))) := funext fun t =>
            Fin.cases (by simp [contractTuple]) (fun s => Fin.cases (by
              have h1ne : (0 : Fin (m + 1)).succ.1 ≠ 0 := Nat.succ_ne_zero 0
              simp only [contractTuple, h1ne, ↓reduceDIte]; unfold skipTwo
              simp only [Fin.val_succ]; rfl) (fun r => by
              have hss : r.succ.succ.1 ≠ 0 := Nat.succ_ne_zero _
              have hrs : r.succ.1 ≠ 0 := Nat.succ_ne_zero _
              simp only [consFin, Fin.cons_succ, Fin.tail, contractTuple, hss, hrs, ↓reduceDIte]
              have hsk : skipTwo hab' r.succ.succ hss = (skipTwo hab r.succ hrs).succ := by
                unfold skipTwo; apply Fin.ext; split_ifs <;> simp only [Fin.val_succ] at * <;> omega
              rw [hsk]; rfl) s) t
          have hct_tail : consFin x (consFin k (Fin.tail (contractTuple v hab k))) =
              consFin x (contractTuple v hab k) := by
            congr 1; simpa [contractTuple] using consFin_tail (contractTuple v hab k)
          rw [hct, evalW_cons_swap, hct_tail, smul_comm, ← Int.cast_smul_eq_zsmul K, smul_smul]
          congr 1; simp only [consFin, Fin.cons_succ, hkp, Int.cast_mul,
            S.sc_grade (v a) (v b) k hk]
          trans ((chainSwapSign (S.deg x) (S.deg (v a)) : K) *
            (chainSwapSign (S.deg x) (S.deg (v b)) : K) *
            (chainSwapSign (S.deg (v a) + S.deg (v b)) (S.deg x) : K)) *
            ((koszulPrefix S v a b : K) * bracketSign (S.deg (v a)) * S.sc (v a) (v b) k)
          · ring
          · rw [(sign_identities (K := K) (S.deg x) (S.deg (v a)) (S.deg (v b))).2.1]
    · simp [hab, Fin.succ_lt_succ_iff]
private theorem adTupleW_comp_adjSwap (S : ZGradedLieSuper K n) (h2 : (2 : K) ≠ 0) (x : Fin n) :
    ∀ {m : ℕ} (w : ℤ) (u : Fin m → Fin n) (r : Fin m) (hr : r.1 + 1 < m),
      adTupleW S x w (u ∘ Equiv.swap r ⟨r.1 + 1, hr⟩) =
        chainSwapSign (S.deg (u r)) (S.deg (u ⟨r.1 + 1, hr⟩)) • adTupleW S x w u
  | 0, _, _, r, _ => Fin.elim0 r
  | 1, _, _, r, hr => by omega
  | m + 2, w, u, r, hr => by
    refine Fin.cases ?_ (fun s => ?_) r hr
    · intro hr0
      set y := u 0; set z := u ⟨1, by omega⟩; set v := Fin.tail (Fin.tail u)
      have hu : u = consFin y (consFin z v) := by
        rw [show z = Fin.tail u 0 from rfl, consFin_tail (Fin.tail u), consFin_tail u]
      rw [hu, consFin_swap01 y z v hr0]; simp only [consFin]
      rw [show Fin.cons (α := fun _ => Fin n) y (consFin z v) ⟨(0 : Fin (m + 2)).1 + 1, hr0⟩ = z
          from rfl, adTupleW_cons S h2 x z, adTupleW_cons S h2 x y, adTupleW_cons S h2 x y,
        adTupleW_cons S h2 x z, map_add, map_add, map_smul, map_smul, smul_add, smul_add,
        map_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
      simp only [← Int.cast_smul_eq_zsmul K, smul_add, Finset.smul_sum, smul_smul]
      have hswap : ∀ (a b k : Fin n),
          (bracketSign (S.deg x) * S.sc x b k) • consW S k (w' := w - S.deg x - S.deg b) (w := w)
            (evalW S (w - S.deg x - S.deg b) (consFin a v)) =
          ((chainSwapSign (S.deg a) (S.deg b) : K) * actSign (S.deg x) (S.deg a)) •
            consW S a (w' := w - S.deg a) (w := w) ((bracketSign (S.deg x) * S.sc x b k) •
              consW S k (w' := w - S.deg a - S.deg x - S.deg b) (w := w - S.deg a)
                (evalW S (w - S.deg a - S.deg x - S.deg b) v)) := fun a b k => by
        by_cases hk : S.sc x b k = 0; · simp [hk]
        · rw [map_smul, smul_smul, consW_evalW S h2 k (by rw [S.sc_grade x b k hk]; omega),
            consW_evalW S h2 k (by rw [S.sc_grade x b k hk]; omega),
            consW_evalW S h2 a (by omega), evalW_cons_swap S w a k, ← Int.cast_smul_eq_zsmul K,
            smul_smul]; congr 1
          rw [S.sc_grade x b k hk, chainSwapSign_symm (S.deg a) (S.deg x + S.deg b)]
          have h1 := (sign_identities (K := K) (S.deg x) (S.deg a) (S.deg b)).2.2.1
          have h2' := (sign_identities (K := K) (S.deg x) (S.deg a) 0).2.2.2.2.2.2.2.2.2.2
          rw [show (chainSwapSign (S.deg a) (S.deg b) : K) * actSign (S.deg x) (S.deg a) *
            (bracketSign (S.deg x) * S.sc x b k) *
            (chainSwapSign (S.deg x + S.deg b) (S.deg a) : K) =
            (actSign (S.deg x) (S.deg a) * ((chainSwapSign (S.deg a) (S.deg b) : K) *
              (chainSwapSign (S.deg x + S.deg b) (S.deg a) : K))) *
              (bracketSign (S.deg x) * S.sc x b k) by ring, h1, h2', one_mul]
      have hB : ∀ k, actSign (K := K) (S.deg x) (S.deg z) • consW S z (w' := w - S.deg z) (w := w)
            ((bracketSign (S.deg x) * S.sc x y k) • consW S k
              (w' := w - S.deg z - S.deg x - S.deg y) (w := w - S.deg z)
              (evalW S (w - S.deg z - S.deg x - S.deg y) v)) =
          ((chainSwapSign (S.deg y) (S.deg z) : K) * (bracketSign (S.deg x) * S.sc x y k)) •
            consW S k (w' := w - S.deg x - S.deg y) (w := w)
              (evalW S (w - S.deg x - S.deg y) (consFin z v)) := fun k => by
        conv_rhs => rw [← smul_smul, hswap z y k, smul_smul]
        congr 1; rw [chainSwapSign_symm (S.deg z) (S.deg y), ← mul_assoc, ← Int.cast_mul,
          chainSwapSign_mul_self, Int.cast_one, one_mul]
      simp_rw [hswap y z, hB]
      rw [show w - S.deg z - S.deg y = w - S.deg y - S.deg z by omega,
        consW_comm_sub S h2 y z (actSign (S.deg x) (S.deg z)) (actSign (S.deg x) (S.deg y))
          (adTupleW S x (w - S.deg y - S.deg z) v) (by omega) (by omega)]; abel
    · intro hrs
      have hrs' : s.1 + 1 < m + 1 := Nat.lt_of_succ_lt_succ hrs
      conv_lhs => rw [← consFin_tail u]
      rw [consFin_comp_adjSwap_succ (u 0) (Fin.tail u) s hrs', adTupleW_cons S h2 x (u 0)]
      conv_rhs => rw [← consFin_tail u, adTupleW_cons S h2 x (u 0)]
      rw [adTupleW_comp_adjSwap S h2 x (w - S.deg (u 0)) (Fin.tail u) s hrs',
        smul_add, Finset.smul_sum, map_zsmul, smul_comm (actSign (S.deg x) (S.deg (u 0))),
        show (⟨s.succ.1 + 1, hrs⟩ : Fin (m + 2)) = (⟨s.1 + 1, hrs'⟩ : Fin (m + 1)).succ from
          Fin.ext rfl]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => (by rw [evalW_comp_adjSwap, map_zsmul, smul_comm]; rfl)
private theorem bTupleW_comp_adjSwap (S : ZGradedLieSuper K n) (h2 : (2 : K) ≠ 0) :
    ∀ {m : ℕ} (w : ℤ) (u : Fin (m + 1) → Fin n) (r : Fin (m + 1)) (hr : r.1 + 1 < m + 1),
      bTupleW S w (u ∘ Equiv.swap r ⟨r.1 + 1, hr⟩) =
        chainSwapSign (S.deg (u r)) (S.deg (u ⟨r.1 + 1, hr⟩)) • bTupleW S w u
  | 0, _, _, r, hr => by omega
  | m + 1, w, u, r, hr => by
    refine Fin.cases ?_ (fun s => ?_) r hr
    · intro hr0
      set y := u 0; set z := u ⟨1, by omega⟩; set v := Fin.tail (Fin.tail u)
      have hu : u = consFin y (consFin z v) := by
        rw [show z = Fin.tail u 0 from rfl, consFin_tail (Fin.tail u), consFin_tail u]
      rw [hu, consFin_swap01 y z v hr0]; simp only [consFin]
      rw [show Fin.cons (α := fun _ => Fin n) y (consFin z v) ⟨(0 : Fin (m + 2)).1 + 1, hr0⟩ = z
          from rfl, bTupleW_cons S h2 z, bTupleW_cons S h2 y, adTupleW_cons S h2 z y,
        adTupleW_cons S h2 y z]
      have h1 : (∑ k : Fin n, (bracketSign (S.deg z) * S.sc z y k) •
            consW S k (w' := w - S.deg z - S.deg y) (w := w) (evalW S (w - S.deg z - S.deg y) v)) =
          ∑ k : Fin n, ((chainSwapSign (S.deg y) (S.deg z) : K) *
            (bracketSign (S.deg y) * S.sc y z k)) •
            consW S k (w' := w - S.deg y - S.deg z) (w := w) (evalW S (w - S.deg y - S.deg z) v) :=
        Finset.sum_congr rfl fun k _ => by
          rw [show w - S.deg z - S.deg y = w - S.deg y - S.deg z by omega]; congr 1
          rw [S.sc_skew y z k, show bracketSign (S.deg z) * (-(superSign (S.deg y) (S.deg z) : K) *
            S.sc y z k) = (bracketSign (S.deg z) * -(superSign (S.deg y) (S.deg z) : K)) *
            S.sc y z k by ring, (sign_identities (K := K) (S.deg y) (S.deg z) 0).1, mul_assoc]
      cases m with
      | zero =>
        have hb0 : ∀ (w' : ℤ) (t : Fin 1 → Fin n), bTupleW S w' t = 0 := fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            dite_eq_right_iff.mpr fun _ => by omega
        have had0 : ∀ (a : Fin n) (w' : ℤ) (t : Fin 0 → Fin n), adTupleW S a w' t = 0 :=
          fun _ _ _ => rfl
        simp only [hb0, had0, map_zero, smul_zero, add_zero, ← Int.cast_smul_eq_zsmul K,
          Finset.smul_sum, smul_smul]; exact h1
      | succ m =>
        rw [bTupleW_cons S h2 y, bTupleW_cons S h2 z, map_add, map_add, map_smul, map_smul,
          smul_add, smul_add]
        simp only [← Int.cast_smul_eq_zsmul K, smul_add, Finset.smul_sum, smul_smul]
        have h2' : actSign (K := K) (S.deg z) (S.deg y) =
            (chainSwapSign (S.deg y) (S.deg z) : K) * epsSign (S.deg y) := by
          rw [chainSwapSign_symm]; exact (sign_identities (K := K) (S.deg z) (S.deg y) 0).2.2.2.1
        have h3 : epsSign (K := K) (S.deg z) =
            (chainSwapSign (S.deg y) (S.deg z) : K) * actSign (S.deg y) (S.deg z) := by
          rw [(sign_identities (K := K) (S.deg y) (S.deg z) 0).2.2.2.1, ← mul_assoc, ← Int.cast_mul,
            chainSwapSign_mul_self, Int.cast_one, one_mul]
        rw [h1, show w - S.deg z - S.deg y = w - S.deg y - S.deg z by omega,
          consW_comm_sub S h2 y z (epsSign (S.deg z)) (epsSign (S.deg y))
            (bTupleW S (w - S.deg y - S.deg z) v) (by omega) (by omega), h2', h3]; abel
    · intro hrs
      have hrs' : s.1 + 1 < m + 1 := Nat.lt_of_succ_lt_succ hrs
      conv_lhs => rw [← consFin_tail u]
      rw [consFin_comp_adjSwap_succ (u 0) (Fin.tail u) s hrs', bTupleW_cons S h2 (u 0)]
      conv_rhs => rw [← consFin_tail u, bTupleW_cons S h2 (u 0)]
      rw [adTupleW_comp_adjSwap S h2 (u 0) w (Fin.tail u) s hrs',
        bTupleW_comp_adjSwap S h2 (w - S.deg (u 0)) (Fin.tail u) s hrs',
        map_zsmul, smul_comm (epsSign (S.deg (u 0))), ← smul_add,
        show (⟨s.succ.1 + 1, hrs⟩ : Fin (m + 2)) = (⟨s.1 + 1, hrs'⟩ : Fin (m + 1)).succ from
          Fin.ext rfl]; rfl

/-- `boundaryTuple` vanishes on tuples with a repeated even-degree generator (when `2 ≠ 0`). -/
theorem boundaryTuple_eq_zero_of_hasEvenRepeat (S : ZGradedLieSuper K n) (h2 : (2 : K) ≠ 0)
    {m : ℕ} {w : ℤ} {u : Fin (m + 1) → Fin n} (hw : ∑ r, S.deg (u r) = w)
    (hrep : HasEvenRepeat S.deg u) : boundaryTuple S u hw = 0 := by
  rw [← bTupleW_eq S u hw]
  exact equivariant_zero_of_hasEvenRepeat h2 S.deg (bTupleW S w) (bTupleW_comp_adjSwap S h2 w) hrep

/-- `boundaryTuple` is equivariant under arbitrary permutations of the tuple entries. -/
theorem boundaryTuple_comp_perm (S : ZGradedLieSuper K n) (h2 : (2 : K) ≠ 0)
    {m : ℕ} {w : ℤ} (u : Fin (m + 1) → Fin n) (σ : Equiv.Perm (Fin (m + 1)))
    (hw : ∑ r, S.deg (u r) = w) :
    boundaryTuple S (u ∘ σ) ((Equiv.sum_comp σ (fun r => S.deg (u r))).trans hw) =
      ((-1 : ℤ) ^ permParity S.deg u σ) • boundaryTuple S u hw := by
  rw [← bTupleW_eq S (u ∘ σ), ← bTupleW_eq S u hw]
  exact equivariant_comp_perm h2 S.deg (bTupleW S w) (bTupleW_comp_adjSwap S h2 w) u σ

/-- The linear super Chevalley–Eilenberg boundary operator `∂ : C_{m+1,w}(S) →ₗ[K] C_{m,w}(S)`. -/
noncomputable def boundary (S : ZGradedLieSuper K n) (m : ℕ) (w : ℤ) :
    ChainSpace S (m + 1) w →ₗ[K] ChainSpace S m w := linOfEquiv S fun u => bTupleW S w u

@[simp] theorem boundary_apply_single (S : ZGradedLieSuper K n) {m : ℕ} {w : ℤ}
    (u : SuperWord S.deg (m + 1) w) :
    boundary S m w (Pi.single u 1) = boundaryTuple S u.1 u.2.2 := by
  simp only [boundary, linOfEquiv, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact bTupleW_eq S u.1 u.2.2

/-- `boundary` sends `wordEval S u hw` to `boundaryTuple S u hw` (when `2 ≠ 0`). -/
theorem boundary_wordEval (S : ZGradedLieSuper K n) (h2 : (2 : K) ≠ 0)
    {m : ℕ} {w : ℤ} (u : Fin (m + 1) → Fin n) (hw : ∑ r, S.deg (u r) = w) :
    boundary S m w (wordEval S u hw) = boundaryTuple S u hw := by
  rw [← evalW_eq S u hw, ← bTupleW_eq S u hw]
  exact linOfEquiv_evalW S h2 (bTupleW S w) (bTupleW_eq_zero S) (bTupleW_comp_adjSwap S h2 w) u
private theorem boundary_evalW (S : ZGradedLieSuper K n) (h2 : (2 : K) ≠ 0) {m : ℕ} (w : ℤ)
    (u : Fin (m + 1) → Fin n) : boundary S m w (evalW S w u) = bTupleW S w u :=
  linOfEquiv_evalW S h2 (bTupleW S w) (bTupleW_eq_zero S) (bTupleW_comp_adjSwap S h2 w) u
private noncomputable def adW (S : ZGradedLieSuper K n) (x : Fin n) (m : ℕ) (w' w : ℤ) :
    ChainSpace S m w' →ₗ[K] ChainSpace S m w := linOfEquiv S fun u => adTupleW S x w u
private theorem adW_evalW (S : ZGradedLieSuper K n) (h2 : (2 : K) ≠ 0) (x : Fin n)
    {m : ℕ} {w' w : ℤ} (hw : S.deg x + w' = w) (u : Fin m → Fin n) :
    adW S x m w' w (evalW S w' u) = adTupleW S x w u :=
  linOfEquiv_evalW S h2 (adTupleW S x w)
    (fun v hv => adTupleW_eq_zero S x v (by omega)) (adTupleW_comp_adjSwap S h2 x w) u
private theorem adW_consW (S : ZGradedLieSuper K n) (h2 : (2 : K) ≠ 0) (x y : Fin n)
    {m : ℕ} {w'' w : ℤ} (hw : S.deg x + S.deg y + w'' = w) (c : ChainSpace S m w'') :
    adW S x (m + 1) (S.deg y + w'') w (consW S y (w' := w'') c) =
      (∑ k : Fin n, (bracketSign (S.deg x) * S.sc x y k) • consW S k (w' := w'') (w := w) c) +
      actSign (K := K) (S.deg x) (S.deg y) •
        consW S y (w' := S.deg x + w'') (w := w) (adW S x m w'' (S.deg x + w'') c) := by
  have hlin := chain_ext_evalW S ((adW S x (m + 1) (S.deg y + w'') w).comp (consW S y (w' := w'')))
    ((∑ k : Fin n, (bracketSign (S.deg x) * S.sc x y k) • consW S k (w' := w'') (w := w)) +
      actSign (K := K) (S.deg x) (S.deg y) •
        ((consW S y (w' := S.deg x + w'') (w :=
          w)).comp (adW S x m w'' (S.deg x + w'')))) fun u => by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [consW_evalW S h2 y rfl, adW_evalW S h2 x (by omega), adW_evalW S h2 x rfl,
      adTupleW_cons S h2 x y w u, show w - S.deg x - S.deg y = w'' by omega,
      show w - S.deg y = S.deg x + w'' by omega]
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    using congrArg (fun f => f c) hlin
private theorem boundary_consW (S : ZGradedLieSuper K n) (h2 : (2 : K) ≠ 0) (x : Fin n)
    {m : ℕ} {w' w : ℤ} (hw : S.deg x + w' = w) (c : ChainSpace S (m + 1) w') :
    boundary S (m + 1) w (consW S x (w' := w') (w := w) c) =
      adW S x (m + 1) w' w c + epsSign (K := K) (S.deg x) •
        consW S x (w' := w') (w := w) (boundary S m w' c) := by
  have hlin := chain_ext_evalW S ((boundary S (m + 1) w).comp (consW S x (w' := w') (w := w)))
    (adW S x (m + 1) w' w + epsSign (K := K) (S.deg x) •
      ((consW S x (w' := w') (w := w)).comp (boundary S m w'))) fun u => by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply]
    rw [consW_evalW S h2 x hw, boundary_evalW S h2 w, boundary_evalW S h2 w',
      bTupleW_cons S h2 x w u, show w - S.deg x = w' by omega, adW_evalW S h2 x hw]
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply]
    using congrArg (fun f => f c) hlin
private theorem adW_comm (S : ZGradedLieSuper K n) (h2 : (2 : K) ≠ 0) (x y : Fin n) :
    ∀ (m : ℕ) (w'' : ℤ) (c : ChainSpace S m w''),
      adW S x m (S.deg y + w'') (S.deg x + S.deg y + w'') (adW S y m w'' (S.deg y + w'') c) =
        (∑ t : Fin n, S.sc x y t • adW S t m w'' (S.deg x + S.deg y + w'') c) +
        (superSign (S.deg x) (S.deg y) : K) •
          adW S y m (S.deg x + w'') (S.deg x + S.deg y + w'') (adW S x m w'' (S.deg x + w'') c)
  | 0, _, _ => by
    simp only [adW, linOfEquiv, LinearMap.coe_mk, AddHom.coe_mk, adTupleW, smul_zero,
      Finset.sum_const_zero, add_zero]
  | m + 1, w'', c => by
    have hlin := chain_ext_cons S h2
      ((adW S x (m + 1) (S.deg y + w'') (S.deg x + S.deg y + w'')).comp
        (adW S y (m + 1) w'' (S.deg y + w'')))
      ((∑ t : Fin n, S.sc x y t • adW S t (m + 1) w'' (S.deg x + S.deg y + w'')) +
        (superSign (S.deg x) (S.deg y) : K) •
          ((adW S y (m + 1) (S.deg x + w'') (S.deg x + S.deg y + w'')).comp
            (adW S x (m + 1) w'' (S.deg x + w'')))) fun z w3 c' hw3 => by
      subst hw3; set w0 := S.deg x + S.deg y + (S.deg z + w3)
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply]
      rw [adW_consW S h2 y z (by omega), map_add, map_sum, map_smul,
        adW_consW S h2 x z (by omega), map_add, map_sum, map_smul,
        show S.deg y + (S.deg z + w3) = S.deg z + (S.deg y + w3) by omega,
        adW_consW S h2 x z (by omega),
        show S.deg x + (S.deg z + w3) = S.deg z + (S.deg x + w3) by omega,
        adW_consW S h2 y z (by omega),
        show S.deg z + (S.deg y + w3) = S.deg y + (S.deg z + w3) by omega,
        show S.deg z + (S.deg x + w3) = S.deg x + (S.deg z + w3) by omega]
      have hstep : ∀ (a b : Fin n) (hw0 : S.deg a + S.deg b + (S.deg z + w3) = w0) (k : Fin n),
          adW S a (m + 1) (S.deg b + (S.deg z + w3)) w0
            ((bracketSign (S.deg b) * S.sc b z k) • consW S k (w' := w3) c') =
          (∑ r, (bracketSign (S.deg b) * bracketSign (S.deg a) * S.sc b z k * S.sc a k r) •
            consW S r (w' := w3) (w := w0) c') +
          (bracketSign (S.deg b) * S.sc b z k * actSign (S.deg a) (S.deg b + S.deg z)) •
            consW S k (w' := S.deg a + w3) (w := w0) (adW S a m w3 (S.deg a + w3) c') :=
        fun a b hw0 k => by
          by_cases hk : S.sc b z k = 0; · simp [hk]
          · rw [map_smul, show S.deg b + (S.deg z + w3) = S.deg k + w3 by
                rw [S.sc_grade b z k hk]; omega,
              adW_consW S h2 a k (by rw [S.sc_grade b z k hk]; omega),
              smul_add, Finset.smul_sum, smul_smul, S.sc_grade b z k hk]
            congr 1; exact Finset.sum_congr rfl fun _ _ => by rw [smul_smul]; congr 1; ring
      have hR1 : ∀ t, S.sc x y t • adW S t (m + 1) (S.deg z + w3) w0 (consW S z (w' := w3) c') =
          (∑ r, (S.sc x y t * bracketSign (S.deg x + S.deg y) * S.sc t z r) •
            consW S r (w' := w3) (w := w0) c') +
          (S.sc x y t * actSign (S.deg x + S.deg y) (S.deg z)) •
            consW S z (w' := S.deg x + S.deg y + w3) (w := w0)
              (adW S t m w3 (S.deg x + S.deg y + w3) c') := fun t => by
        by_cases ht : S.sc x y t = 0; · simp [ht]
        · rw [adW_consW S h2 t z (by rw [S.sc_grade x y t ht]; omega), smul_add, Finset.smul_sum,
            smul_smul, S.sc_grade x y t ht]
          congr 1; exact Finset.sum_congr rfl fun _ _ => by rw [smul_smul]; congr 1; ring
      simp_rw [hstep x y (by omega), hstep y x (by omega), hR1, Finset.sum_add_distrib, smul_add,
        Finset.smul_sum, smul_smul]
      rw [show S.deg x + (S.deg y + w3) = S.deg x + S.deg y + w3 by omega,
        show S.deg y + (S.deg x + w3) = S.deg x + S.deg y + w3 by omega,
        adW_comm S h2 x y m w3 c', map_add, map_sum, map_smul, smul_add, Finset.smul_sum, smul_smul]
      have hA : (∑ k, ∑ r, (bracketSign (S.deg y) * bracketSign (S.deg x) *
            S.sc y z k * S.sc x k r) • consW S r (w' := w3) (w := w0) c') =
          (∑ t, ∑ r, (S.sc x y t * bracketSign (S.deg x + S.deg y) * S.sc t z r) •
            consW S r (w' := w3) (w := w0) c') +
          (∑ k, ∑ r, ((superSign (S.deg x) (S.deg y) : K) *
            (bracketSign (S.deg x) * bracketSign (S.deg y) * S.sc x z k * S.sc y k r)) •
            consW S r (w' := w3) (w := w0) c') := by
        conv_lhs => rw [Finset.sum_comm]
        conv_rhs => arg 1; rw [Finset.sum_comm]
        conv_rhs => arg 2; rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_smul, ← add_smul]; congr 1
        have hbr := (sign_identities (K := K) (S.deg x) (S.deg y) 0).2.2.2.2.2.2.1
        calc _ = (bracketSign (S.deg x) * bracketSign (S.deg y)) * ∑ t,
          S.sc y z t * S.sc x t r := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = (bracketSign (S.deg x) * bracketSign (S.deg y)) *
              ((∑ t, S.sc x y t * S.sc t z r) +
                (superSign (S.deg x) (S.deg y) : K) * ∑ t, S.sc x z t * S.sc y t r) := by
              rw [sc_jacobi_left]
          _ = _ := by
              rw [mul_add, ← hbr, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
      have hB : ∀ k, bracketSign (K := K) (S.deg y) * S.sc y z k *
            actSign (S.deg x) (S.deg y + S.deg z) = (superSign (S.deg x) (S.deg y) : K) *
            (actSign (S.deg x) (S.deg z) * (bracketSign (S.deg y) * S.sc y z k)) := fun _ => by
        rw [(sign_identities (K := K) (S.deg x) (S.deg y) (S.deg z)).2.2.2.2.1]; ring
      have hC : ∀ k, actSign (K := K) (S.deg y) (S.deg z) * (bracketSign (S.deg x) * S.sc x z k) =
          (superSign (S.deg x) (S.deg y) : K) *
            (bracketSign (S.deg x) * S.sc x z k * actSign (S.deg y) (S.deg x + S.deg z)) :=
              fun k => by
        rw [(sign_identities (K := K) (S.deg y) (S.deg x) (S.deg z)).2.2.2.2.1,
          superSign_symm (S.deg y) (S.deg x)]
        trans ((superSign (S.deg x) (S.deg y) : K) * (superSign (S.deg x) (S.deg y) : K)) *
          (actSign (S.deg y) (S.deg z) * (bracketSign (S.deg x) * S.sc x z k))
        · rw [← Int.cast_mul, superSign_mul_self, Int.cast_one, one_mul]
        · ring
      have hD1 : ∀ t, actSign (K := K) (S.deg y) (S.deg z) * actSign (S.deg x) (S.deg z) *
          S.sc x y t = S.sc x y t * actSign (S.deg x + S.deg y) (S.deg z) := fun _ => by
        rw [(sign_identities (K := K) (S.deg x) (S.deg y) (S.deg z)).2.2.2.2.2.1]; ring
      have hD2 : actSign (K := K) (S.deg y) (S.deg z) * actSign (S.deg x) (S.deg z) *
          (superSign (S.deg x) (S.deg y) : K) = (superSign (S.deg x) (S.deg y) : K) *
            (actSign (S.deg x) (S.deg z) * actSign (S.deg y) (S.deg z)) := by ring
      simp_rw [map_smul, smul_smul, hA, hB, hC, hD1, hD2]; abel
    simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply]
      using congrArg (fun f => f c) hlin
private theorem boundary_zero_eq_zero (S : ZGradedLieSuper K n) (w : ℤ) :
    boundary S 0 w = 0 := LinearMap.ext fun c => by
  have hb0 : ∀ v : Fin 1 → Fin n, bTupleW S w v = 0 := fun _ =>
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      dite_eq_right_iff.mpr fun _ => by omega
  simp [boundary, linOfEquiv, hb0]
private theorem boundary_adW (S : ZGradedLieSuper K n) (h2 : (2 : K) ≠ 0) (x : Fin n) :
    ∀ (m : ℕ) (w' : ℤ) (c : ChainSpace S (m + 1) w'),
      boundary S m (S.deg x + w') (adW S x (m + 1) w' (S.deg x + w') c) =
        bracketSign (K := K) (S.deg x) • adW S x m w' (S.deg x + w') (boundary S m w' c)
  | 0, w', c => by
    rw [boundary_zero_eq_zero S, boundary_zero_eq_zero S, LinearMap.zero_apply,
      LinearMap.zero_apply, map_zero, smul_zero]
  | m + 1, w', c => by
    have hlin := chain_ext_cons S h2
      ((boundary S (m + 1) (S.deg x + w')).comp (adW S x (m + 2) w' (S.deg x + w')))
      (bracketSign (K := K) (S.deg x) •
        ((adW S x (m + 1) w' (S.deg x + w')).comp (boundary S (m + 1) w'))) fun y w3 c' hw' => by
      subst hw'; simp only [LinearMap.comp_apply, LinearMap.smul_apply]
      rw [adW_consW S h2 x y (by omega), map_add, map_sum, map_smul,
        boundary_consW S h2 y (by omega), boundary_consW S h2 y (by omega),
        map_add, map_smul, smul_add, smul_smul]
      have hL1 : ∀ k, boundary S (m + 1) (S.deg x + (S.deg y + w3))
            ((bracketSign (S.deg x) * S.sc x y k) • consW S k (w' := w3) c') =
          (bracketSign (S.deg x) * S.sc x y k) • adW S k (m + 1) w3 (S.deg x + (S.deg y + w3)) c' +
          (bracketSign (S.deg x) * S.sc x y k * epsSign (S.deg x + S.deg y)) •
            consW S k (w' := w3) (boundary S m w3 c') := fun k => by
        by_cases hk : S.sc x y k = 0; · simp [hk]
        · rw [map_smul, boundary_consW S h2 k (by rw [S.sc_grade x y k hk]; omega), smul_add,
            smul_smul, S.sc_grade x y k hk]
      simp_rw [hL1, Finset.sum_add_distrib]
      rw [boundary_adW S h2 x m w3 c', map_smul, smul_add, smul_smul, adW_consW S h2 x y (by omega),
        smul_add, Finset.smul_sum, smul_smul,
        show S.deg x + (S.deg y + w3) = S.deg x + S.deg y + w3 by omega,
        adW_comm S h2 x y (m + 1) w3 c', smul_add, Finset.smul_sum, smul_smul,
        smul_add, Finset.smul_sum]
      simp only [smul_smul]
      have hB : ∀ k, bracketSign (K := K) (S.deg x) * S.sc x y k * epsSign (S.deg x + S.deg y) =
          bracketSign (S.deg x) * (epsSign (S.deg y) * (bracketSign (S.deg x) * S.sc x y k)) :=
            fun _ => by
        rw [(sign_identities (K := K) (S.deg x) (S.deg y) 0).2.2.2.2.2.2.2.1,
          (sign_identities (K := K) (S.deg x) (S.deg y) 0).2.2.2.2.2.2.2.2.1]; ring
      have hC : actSign (K := K) (S.deg x) (S.deg y) * epsSign (S.deg y) * bracketSign (S.deg x) =
          bracketSign (S.deg x) * (epsSign (S.deg y) * actSign (S.deg x) (S.deg y)) := by ring
      simp_rw [hB, hC, (sign_identities (K := K) (S.deg x) (S.deg y) 0).2.2.2.2.2.2.2.2.2.1]; abel
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply] using congrArg (fun f => f c) hlin

/-- Fundamental chain-complex identity `∂_m ∘ ∂_{m+1} = 0` (when `2 ≠ 0` in `K`). -/
theorem boundary_comp_boundary (S : ZGradedLieSuper K n) (h2 : (2 : K) ≠ 0) :
    ∀ (m : ℕ) (w : ℤ), boundary S m w ∘ₗ boundary S (m + 1) w = 0
  | 0, w => by rw [boundary_zero_eq_zero, LinearMap.zero_comp]
  | m + 1, w => chain_ext_cons S h2 _ _ fun x w' c' hw => by
      subst hw; simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      rw [boundary_consW S h2 x rfl, map_add, map_smul, boundary_adW S h2 x (m + 1) w' c',
        boundary_consW S h2 x rfl, smul_add, smul_smul,
        show boundary S m w' (boundary S (m + 1) w' c') = 0 from
          congrArg (fun f => f c') (boundary_comp_boundary S h2 m w'),
        map_zero, smul_zero, add_zero, ← add_smul,
        (sign_identities (K := K) (S.deg x) 0 0).2.2.2.2.2.2.2.2.1, add_neg_cancel, zero_smul]
private theorem mapChain_evalW {S₁ : ZGradedLieSuper K n₁} {S₂ : ZGradedLieSuper K n₂}
    (Φ : ZGradedLieSuperHom S₁ S₂) (h2 : (2 : K) ≠ 0) {m : ℕ} (w : ℤ) (u : Fin m → Fin n₁) :
    mapChain Φ m w (evalW S₁ w u) =
      ∑ v : Fin m → Fin n₂, (∏ r, Φ.mat (u r) (v r)) • evalW S₂ w v := by
  by_cases hw : ∑ r, S₁.deg (u r) = w
  · rw [evalW_eq S₁ u hw, mapChain_wordEval h2 Φ u hw, mapTuple_def]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hv
    · rw [evalW_eq S₂ v hv]
    · rw [evalW_eq_zero S₂ v hv, smul_zero]
  · rw [evalW_eq_zero S₁ u hw, map_zero]
    symm; refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hp : ∏ r, Φ.mat (u r) (v r) = 0; · rw [hp, zero_smul]
    · rw [evalW_eq_zero S₂ v (by
        have hdeg : ∀ r, S₂.deg (v r) = S₁.deg (u r) := fun r =>
          Φ.map_deg (u r) (v r) (Finset.prod_ne_zero_iff.mp hp r (Finset.mem_univ r))
        simp_rw [hdeg]; exact hw), smul_zero]
private theorem mapChain_consW {S₁ : ZGradedLieSuper K n₁} {S₂ : ZGradedLieSuper K n₂}
    (Φ : ZGradedLieSuperHom S₁ S₂) (h2 : (2 : K) ≠ 0) (x : Fin n₁)
    {m : ℕ} {w' w : ℤ} (hw : S₁.deg x + w' = w) (c : ChainSpace S₁ m w') :
    mapChain Φ (m + 1) w (consW S₁ x (w' := w') (w := w) c) =
      ∑ y : Fin n₂, Φ.mat x y • consW S₂ y (w' := w') (w := w) (mapChain Φ m w' c) := by
  have hlin := chain_ext_evalW S₁ ((mapChain Φ (m + 1) w).comp (consW S₁ x (w' := w') (w := w)))
    (∑ y : Fin n₂, Φ.mat x y • ((consW S₂ y (w' := w') (w :=
      w)).comp (mapChain Φ m w'))) fun u => by
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      consW_evalW S₁ h2 x hw, mapChain_evalW Φ h2 w, mapChain_evalW Φ h2 w']
    let e : (Fin n₂ × (Fin m → Fin n₂)) ≃ (Fin (m + 1) → Fin n₂) :=
      { toFun := fun p => consFin p.1 p.2, invFun := fun v => (v 0, Fin.tail v),
        left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl), right_inv := consFin_tail }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hxy : Φ.mat x y = 0; · simp [e, Fin.prod_univ_succ, consFin, hxy]
    · rw [map_smul, smul_smul, consW_evalW S₂ h2 y (by rw [Φ.map_deg x y hxy]; exact hw)]
      simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, consFin, Fin.cons_zero, Fin.cons_succ]
  simpa only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply] using
    congrArg (fun f => f c) hlin
private theorem mapChain_adW {S₁ : ZGradedLieSuper K n₁} {S₂ : ZGradedLieSuper K n₂}
    (Φ : ZGradedLieSuperHom S₁ S₂) (h2 : (2 : K) ≠ 0) (x : Fin n₁) :
    ∀ (m : ℕ) (w' : ℤ) (c : ChainSpace S₁ m w'),
      mapChain Φ m (S₁.deg x + w') (adW S₁ x m w' (S₁.deg x + w') c) =
        ∑ y : Fin n₂, Φ.mat x y • adW S₂ y m w' (S₁.deg x + w') (mapChain Φ m w' c)
  | 0, _, _ => by
    simp only [adW, linOfEquiv, LinearMap.coe_mk, AddHom.coe_mk, adTupleW, smul_zero,
      Finset.sum_const_zero, map_zero]
  | m + 1, w', c => by
    have hlin := chain_ext_cons S₁ h2
      ((mapChain Φ (m + 1) (S₁.deg x + w')).comp (adW S₁ x (m + 1) w' (S₁.deg x + w')))
      (∑ y : Fin n₂, Φ.mat x y •
        ((adW S₂ y (m + 1) w' (S₁.deg x + w')).comp (mapChain Φ (m + 1) w'))) fun z w3 c' hw' => by
      subst hw'; set w0 := S₁.deg x + (S₁.deg z + w3); set mc := mapChain Φ m w3 c'
      let f0 (l : Fin n₂) := consW S₂ l (w' := w3) (w := w0) mc
      let f1 (y' y : Fin n₂) := consW S₂ y' (w' := S₁.deg x + w3) (w := w0)
        (adW S₂ y m w3 (S₁.deg x + w3) mc)
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [adW_consW S₁ h2 x z (by omega), map_add, map_sum, map_smul,
        mapChain_consW Φ h2 z rfl, mapChain_consW Φ h2 z (by omega), mapChain_adW Φ h2 x m w3 c']
      have hL1 : (∑ k, mapChain Φ (m + 1) w0
            ((bracketSign (S₁.deg x) * S₁.sc x z k) • consW S₁ k (w' := w3) c')) =
          ∑ l, (bracketSign (S₁.deg x) * ∑ k, S₁.sc x z k * Φ.mat k l) • f0 l := by
        have hk : ∀ k, mapChain Φ (m + 1) w0
              ((bracketSign (S₁.deg x) * S₁.sc x z k) • consW S₁ k (w' := w3) c') =
            ∑ l, (bracketSign (S₁.deg x) * (S₁.sc x z k * Φ.mat k l)) • f0 l := fun k => by
          by_cases hsc : S₁.sc x z k = 0; · simp [hsc]
          · rw [map_smul, mapChain_consW Φ h2 k (by rw [S₁.sc_grade x z k hsc]; omega),
              Finset.smul_sum]
            exact Finset.sum_congr rfl fun _ _ => by rw [smul_smul]; congr 1; ring
        simp_rw [hk]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_smul, Finset.mul_sum]
      have hterm : ∀ y, Φ.mat x y • adW S₂ y (m + 1) (S₁.deg z + w3) w0
            (∑ y', Φ.mat z y' • consW S₂ y' (w' := w3) (w := S₁.deg z + w3) mc) =
          (∑ y', ∑ l, (bracketSign (S₁.deg x) * (Φ.mat x y * Φ.mat z y' * S₂.sc y y' l)) • f0 l) +
          (∑ y', (actSign (S₁.deg x) (S₁.deg z) * Φ.mat z y' * Φ.mat x y) • f1 y' y) := fun y => by
        by_cases hxy : Φ.mat x y = 0; · simp [hxy]
        · have hdy := Φ.map_deg x y hxy
          rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y' _ => ?_
          by_cases hzy : Φ.mat z y' = 0; · simp [hzy]
          · have hdz := Φ.map_deg z y' hzy
            rw [map_smul, show S₁.deg z + w3 = S₂.deg y' + w3 by rw [hdz],
              adW_consW S₂ h2 y y' (by omega), smul_add, smul_add, Finset.smul_sum,
              Finset.smul_sum, smul_smul, smul_smul, hdy, hdz]
            congr 1
            · exact Finset.sum_congr rfl fun _ _ => by rw [smul_smul, smul_smul]; congr 1; ring
            · congr 1; ring
      rw [hL1, Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_add_distrib]; congr 1
      · symm; rw [Finset.sum_comm, ← sum_comm3 (fun y' y l => (bracketSign (S₁.deg x) *
          (Φ.mat x y * Φ.mat z y' * S₂.sc y y' l)) • f0 l)]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]
        rw [Φ.map_bracket x z l]; simp_rw [Finset.mul_sum]
      · rw [Finset.sum_comm, Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [map_sum, Finset.smul_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ => by rw [map_smul, smul_smul, smul_smul]
    simpa only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply] using
      congrArg (fun f => f c) hlin

/-- Chain-map naturality: every `ZGradedLieSuperHom` commutes with the boundary operator. -/
theorem mapChain_comp_boundary {S₁ : ZGradedLieSuper K n₁} {S₂ : ZGradedLieSuper K n₂}
    (Φ : ZGradedLieSuperHom S₁ S₂) (h2 : (2 : K) ≠ 0) :
    ∀ (m : ℕ) (w : ℤ),
      mapChain Φ m w ∘ₗ boundary S₁ m w = boundary S₂ m w ∘ₗ mapChain Φ (m + 1) w
  | 0, w => by simp [boundary_zero_eq_zero]
  | m + 1, w => chain_ext_cons S₁ h2 _ _ fun x w' c' hw => by
      subst hw; simp only [LinearMap.comp_apply]
      rw [boundary_consW S₁ h2 x rfl, map_add, map_smul, mapChain_adW Φ h2 x (m + 1) w' c',
        mapChain_consW Φ h2 x rfl, mapChain_consW Φ h2 x rfl, map_sum, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : Φ.mat x y = 0; · simp [hxy]
      · have hdx := Φ.map_deg x y hxy
        rw [map_smul, boundary_consW S₂ h2 y (by rw [hdx]), smul_add, smul_smul, smul_smul,
          hdx, mul_comm (epsSign (S₁.deg x)) (Φ.mat x y),
          show mapChain Φ m w' (boundary S₁ m w' c') =
              boundary S₂ m w' (mapChain Φ (m + 1) w' c') from
            congrArg (fun f => f c') (mapChain_comp_boundary Φ h2 m w')]

end SuperBoundary

/-! ### Homology Dimensions, Betti Numbers, and Euler Characteristic -/

section HomologyInvariants

variable {K : Type*} [Field K] {n n₁ n₂ : ℕ}

/-- Dimension of the space of `m`-cycles in weight `w`: `dim C_{0,w}` for `m = 0`, and
`dim ker(∂_{m-1,w})` for `m ≥ 1`. -/
noncomputable def kerDim (S : ZGradedLieSuper K n) (m : ℕ) (w : ℤ) : ℕ :=
  match m with | 0 => spaceDim S 0 w | k + 1 => Module.finrank K (LinearMap.ker (boundary S k w))

@[simp] theorem kerDim_zero (S : ZGradedLieSuper K n) (w : ℤ) :
    kerDim S 0 w = spaceDim S 0 w := by unfold kerDim; rfl

@[simp] theorem kerDim_succ (S : ZGradedLieSuper K n) (m : ℕ) (w : ℤ) :
    kerDim S (m + 1) w = Module.finrank K (LinearMap.ker (boundary S m w)) := by unfold kerDim; rfl

/-- The `(m, w)`-Betti number `b_{m,w}(S) = dim Z_{m,w} - dim B_{m,w}`. -/
noncomputable def betti (S : ZGradedLieSuper K n) (m : ℕ) (w : ℤ) : ℕ :=
  kerDim S m w - Module.finrank K (LinearMap.range (boundary S m w))

/-- Rank-nullity formula expressing `b_{m,w}(S)` in terms of `kerDim` and `spaceDim`. -/
theorem betti_eq_sub_kerDim (S : ZGradedLieSuper K n) (m : ℕ) (w : ℤ) :
    betti S m w = kerDim S m w - (spaceDim S (m + 1) w - kerDim S (m + 1) w) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (boundary S m w)
  rw [← spaceDim_def] at hrn; rw [betti]
  rw [show Module.finrank K (LinearMap.range (boundary S m w)) =
    spaceDim S (m + 1) w - kerDim S (m + 1) w by rw [kerDim_succ]; omega]

/-- Cycle dimensions `kerDim` are invariant under graded Lie superalgebra isomorphisms. -/
theorem kerDim_eq_of_equiv {S₁ : ZGradedLieSuper K n₁} {S₂ : ZGradedLieSuper K n₂}
    (e : ZGradedLieSuperEquiv S₁ S₂) (h2 : (2 : K) ≠ 0) (m : ℕ) (w : ℤ) :
    kerDim S₁ m w = kerDim S₂ m w := by
  cases m with
  | zero =>
    rw [kerDim_zero, kerDim_zero, spaceDim_def,
      spaceDim_def]; exact (chainEquiv h2 e 0 w).finrank_eq
  | succ k =>
    let mkKer {m₁ m₂} {T₁ : ZGradedLieSuper K m₁} {T₂ : ZGradedLieSuper K m₂}
        (Φ : ZGradedLieSuperHom T₁ T₂) :
        LinearMap.ker (boundary T₁ k w) →ₗ[K] LinearMap.ker (boundary T₂ k w) :=
      { toFun := fun x => ⟨mapChain Φ (k + 1) w x.1, by
          rw [LinearMap.mem_ker]
          have h1 := congrArg (fun g => g x.1) (mapChain_comp_boundary Φ h2 k w)
          simp only [LinearMap.comp_apply] at h1; rw [← h1, LinearMap.mem_ker.mp x.2, map_zero]⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    exact (LinearEquiv.ofLinearMap (mkKer e.toHom) (mkKer e.invHom)
      (LinearMap.ext fun y => Subtype.ext (by
        simpa [mkKer, chainEquiv_apply, chainEquiv_symm_apply] using
          (chainEquiv h2 e (k + 1) w).apply_symm_apply y.1))
      (LinearMap.ext fun x => Subtype.ext (by
        simpa [mkKer, chainEquiv_apply, chainEquiv_symm_apply] using
          (chainEquiv h2 e (k + 1) w).symm_apply_apply x.1))).finrank_eq

/-- Betti numbers `betti S m w` are invariant under graded Lie superalgebra isomorphisms. -/
theorem betti_eq_of_equiv {S₁ : ZGradedLieSuper K n₁} {S₂ : ZGradedLieSuper K n₂}
    (e : ZGradedLieSuperEquiv S₁ S₂) (h2 : (2 : K) ≠ 0) (m : ℕ) (w : ℤ) :
    betti S₁ m w = betti S₂ m w := by
  have hsp : spaceDim S₁ (m + 1) w = spaceDim S₂ (m + 1) w := by
    rw [spaceDim_def, spaceDim_def]; exact (chainEquiv h2 e (m + 1) w).finrank_eq
  rw [betti_eq_sub_kerDim, betti_eq_sub_kerDim, kerDim_eq_of_equiv e h2 m w,
    kerDim_eq_of_equiv e h2 (m + 1) w, hsp]

/-- Weight-`w` Euler–Poincaré identity: when `C_{N+1,w}(S) = 0`, the alternating sum of Betti
numbers equals the alternating sum of chain-space dimensions. -/
theorem euler_eq_alternating_spaceDim (S : ZGradedLieSuper K n) (h2 : (2 : K) ≠ 0)
    (w : ℤ) (N : ℕ) (hN : spaceDim S (N + 1) w = 0) :
    ∑ m ∈ Finset.range (N + 1), ((-1 : ℤ) ^ m) * (betti S m w : ℤ) =
      ∑ m ∈ Finset.range (N + 1), ((-1 : ℤ) ^ m) * (spaceDim S m w : ℤ) := by
  have hle : ∀ m, Module.finrank K (LinearMap.range (boundary S m w)) ≤ kerDim S m w := fun m => by
    cases m with
    | zero => rw [kerDim_zero, spaceDim_def]; exact Submodule.finrank_le _
    | succ k =>
      rw [kerDim_succ]; refine Submodule.finrank_mono ?_
      rintro x ⟨y, rfl⟩; rw [LinearMap.mem_ker]
      exact congrArg (fun f => f y) (boundary_comp_boundary S h2 k w)
  have hbettiZ : ∀ m, (betti S m w : ℤ) =
      (kerDim S m w : ℤ) - (spaceDim S (m + 1) w : ℤ) + (kerDim S (m + 1) w : ℤ) := fun m => by
    have hrn := LinearMap.finrank_range_add_finrank_ker (boundary S m w)
    rw [← spaceDim_def] at hrn; rw [betti, Int.ofNat_sub (hle m), kerDim_succ]; omega
  have htel : ∀ M, ∑ m ∈ Finset.range (M + 1), ((-1 : ℤ) ^ m) * (betti S m w : ℤ) =
      (∑ m ∈ Finset.range (M + 1), ((-1 : ℤ) ^ m) * (spaceDim S m w : ℤ)) +
      ((-1 : ℤ) ^ M) * ((kerDim S (M + 1) w : ℤ) - (spaceDim S (M + 1) w : ℤ)) := fun M => by
    induction M with
    | zero => simp [hbettiZ 0, kerDim_zero]; ring
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, hbettiZ (M + 1)]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [pow_succ]; ring
  have hkerN : kerDim S (N + 1) w = 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (boundary S N w)
    rw [← spaceDim_def, hN] at hrn; rw [kerDim_succ]; omega
  rw [htel N, hkerN, hN]; simp

end HomologyInvariants

/-! ### Triangular Linear-Independence and Rank-Nullity Certificates -/

section TriangularCertificates

variable {K : Type*} [Field K]

/-- Columns indexed by `Fin r` are linearly independent if there exist test coordinates
`row : Fin r → κ` where the matrix is upper triangular with nonzero diagonal. -/
theorem linearIndependent_of_triangular {κ : Type*} {r : ℕ}
    (v : Fin r → κ → K) (row : Fin r → κ) (hdiag : ∀ i : Fin r, v i (row i) ≠ 0)
    (htri : ∀ i j : Fin r, i < j → v j (row i) = 0) : LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  suffices h : ∀ k (i : Fin r), i.1 = k → c i = 0 from h i.1 i rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hi
    have heval := congrFun hc (row i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
    have hsingle : ∑ j : Fin r, c j * v j (row i) = c i * v i (row i) := by
      refine Finset.sum_eq_single i (fun j _ hji => ?_) (fun h => (h (Finset.mem_univ _)).elim)
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · rw [ih j.1 (hi ▸ Fin.lt_def.mp hlt) j rfl, zero_mul]
      · rw [htri i j hgt, mul_zero]
    rw [hsingle] at heval; exact (mul_eq_zero.mp heval).resolve_right (hdiag i)

/-- Lower-triangular variant: linearly independent when `v j (row i) = 0` for `j < i`. -/
theorem linearIndependent_of_lowerTriangular {κ : Type*} {r : ℕ}
    (v : Fin r → κ → K) (row : Fin r → κ) (hdiag : ∀ i : Fin r, v i (row i) ≠ 0)
    (htri : ∀ i j : Fin r, j < i → v j (row i) = 0) : LinearIndependent K v := by
  have hrev := linearIndependent_of_triangular (fun i => v i.rev) (fun i => row i.rev)
    (fun i => hdiag i.rev) (fun i j hij => htri i.rev j.rev (Fin.rev_lt_rev.mpr hij))
  simpa [Function.comp_def] using hrev.comp Fin.rev Fin.rev_injective

/-- Fast triangular rank-nullity certificate: `r` upper-triangular range pivots and
`card ι - r` upper-triangular kernel witnesses certify both `finrank (range f) = r` and
`finrank (ker f) = card ι - r`. -/
theorem finrank_range_and_ker_of_triangular {ι κ : Type*} [Fintype ι]
    (f : (ι → K) →ₗ[K] (κ → K)) (r : ℕ) (pivCols : Fin r → ι → K) (pivRows : Fin r → κ)
    (hpiv_diag : ∀ i : Fin r, f (pivCols i) (pivRows i) ≠ 0)
    (hpiv_tri : ∀ i j : Fin r, i < j → f (pivCols j) (pivRows i) = 0)
    (kerVecs : Fin (Fintype.card ι - r) → ι → K) (hker_mem : ∀ j, f (kerVecs j) = 0)
    (kerRows : Fin (Fintype.card ι - r) → ι) (hker_diag : ∀ j, kerVecs j (kerRows j) ≠ 0)
    (hker_tri : ∀ i j, i < j → kerVecs j (kerRows i) = 0) :
    Module.finrank K (LinearMap.range f) = r ∧
      Module.finrank K (LinearMap.ker f) = Fintype.card ι - r := by
  let rv : Fin r → LinearMap.range f := fun i => ⟨f (pivCols i), ⟨pivCols i, rfl⟩⟩
  let kv : Fin (Fintype.card ι - r) → LinearMap.ker f :=
    fun j => ⟨kerVecs j, LinearMap.mem_ker.mpr (hker_mem j)⟩
  have hrg_ge : r ≤ Module.finrank K (LinearMap.range f) := by
    simpa [Fintype.card_fin] using ((linearIndependent_of_triangular (fun i => f (pivCols i))
      pivRows hpiv_diag hpiv_tri).of_comp (LinearMap.range f).subtype :
      LinearIndependent K rv).fintype_card_le_finrank
  have hker_ge : Fintype.card ι - r ≤ Module.finrank K (LinearMap.ker f) := by
    simpa [Fintype.card_fin] using ((linearIndependent_of_triangular kerVecs kerRows hker_diag
      hker_tri).of_comp (LinearMap.ker f).subtype : LinearIndependent K kv).fintype_card_le_finrank
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [Module.finrank_pi] at hrn; exact ⟨by omega, by omega⟩

end TriangularCertificates

end Papers.arxiv_2212_14495
