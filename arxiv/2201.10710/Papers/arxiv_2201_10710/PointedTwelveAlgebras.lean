module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihua Wang, Gongxiang Liu, Libin Li,
   "Invariants from the Sweedler power maps on integrals", arXiv:2201.10710v1,
   https://arxiv.org/abs/2201.10710, DOI: https://doi.org/10.1016/j.jalgebra.2022.05.022.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Algebra.Bialgebra.SweedlerFour
public import PaperLib.Algebra.HopfAlgebra.Maschke
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! # Twelve-Dimensional Pointed Nonsemisimple Hopf Algebras (`arXiv:2201.10710v1`, Section 4)
Algebras $\mathcal{A}_0, \mathcal{A}_1, \mathcal{B}_0, \mathcal{B}_1$ over a field $k$. -/
@[expose] public section
open scoped TensorProduct
namespace Papers.arxiv_2201_10710
open Coalgebra Bialgebra HopfAlgebra
/-- Commutative $6$-dimensional cyclic group algebra $k[\mathbb{Z}/6\mathbb{Z}]$. -/
@[ext] structure CyclicSix (k : Type*) where
  /-- Coordinate function along $(1, g_0, g_0^2, g_0^3, g_0^4, g_0^5)$. -/
  coeff : ZMod 6 → k
namespace CyclicSix
instance instSMul {k S : Type*} [SMul S k] : SMul S (CyclicSix k) := ⟨fun s u ↦ ⟨s • u.coeff⟩⟩
@[simp] theorem smul_coeff {k S : Type*} [SMul S k] (s : S) (u : CyclicSix k) (i : ZMod 6) :
    (s • u).coeff i = s • u.coeff i := rfl
section CommAlgebra
variable {k : Type*} [CommRing k]
instance instZero : Zero (CyclicSix k) := ⟨⟨0⟩⟩
instance instOne : One (CyclicSix k) := ⟨⟨fun i ↦ if i = 0 then 1 else 0⟩⟩
instance instAdd : Add (CyclicSix k) := ⟨fun u v ↦ ⟨u.coeff + v.coeff⟩⟩
instance instNeg : Neg (CyclicSix k) := ⟨fun u ↦ ⟨-u.coeff⟩⟩
instance instSub : Sub (CyclicSix k) := ⟨fun u v ↦ ⟨u.coeff - v.coeff⟩⟩
instance instMul : Mul (CyclicSix k) := ⟨fun u v ↦ ⟨fun i ↦ ∑ j, u.coeff j * v.coeff (i - j)⟩⟩
@[simp] theorem zero_coeff (i : ZMod 6) : (0 : CyclicSix k).coeff i = 0 := rfl
@[simp] theorem one_coeff (i : ZMod 6) : (1 : CyclicSix k).coeff i = if i = 0 then 1 else 0 := rfl
@[simp] theorem add_coeff (u v : CyclicSix k) (i) : (u + v).coeff i = u.coeff i + v.coeff i := rfl
@[simp] theorem neg_coeff (u : CyclicSix k) (i) : (-u).coeff i = -u.coeff i := rfl
@[simp] theorem sub_coeff (u v : CyclicSix k) (i) : (u - v).coeff i = u.coeff i - v.coeff i := rfl
@[simp] theorem mul_coeff (u v : CyclicSix k) (i : ZMod 6) :
    (u * v).coeff i = ∑ j : ZMod 6, u.coeff j * v.coeff (i - j) := rfl
instance instAddCommGroup : AddCommGroup (CyclicSix k) :=
  Function.Injective.addCommGroup coeff (fun _ _ ↦ CyclicSix.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
@[simp] theorem sum_coeff {ι : Type*} (s : Finset ι) (f : ι → CyclicSix k) (i : ZMod 6) :
    (∑ x ∈ s, f x).coeff i = ∑ x ∈ s, (f x).coeff i :=
  map_sum (AddMonoidHom.mk' (fun u : CyclicSix k ↦ u.coeff i) fun _ _ ↦ rfl) f s
instance instCommRing : CommRing (CyclicSix k) :=
  { instAddCommGroup with
    left_distrib _ _ _ := by ext i; simp [mul_add, Finset.sum_add_distrib]
    right_distrib _ _ _ := by ext i; simp [add_mul, Finset.sum_add_distrib]
    zero_mul _ := by ext i; simp, mul_zero _ := by ext i; simp
    mul_assoc u v w := by
      ext i; simp only [mul_coeff, Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Fintype.sum_equiv (Equiv.subRight l) _ _ fun m ↦ ?_
      simp only [Equiv.subRight_apply]; rw [show i - m = i - l - (m - l) by abel]
    one_mul _ := by ext i; simp, mul_one _ := by ext i; simp [sub_eq_zero]
    mul_comm u v := by
      ext i; simp only [mul_coeff]; refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun j ↦ ?_
      simp only [Equiv.subLeft_apply, sub_sub_self, mul_comm] }
instance instModule : Module k (CyclicSix k) :=
  Function.Injective.module k ⟨⟨coeff, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ CyclicSix.ext) fun _ _ ↦ rfl
instance instAlgebra : Algebra k (CyclicSix k) :=
  Algebra.ofModule (fun _ _ _ ↦ by ext i; simp [smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun _ _ _ ↦ by ext i; simp [smul_eq_mul, Finset.mul_sum, mul_left_comm])
/-- Basis monomial $s \cdot g_0^i \in \mathrm{CyclicSix}\,k$. -/
def single (i : ZMod 6) (s : k) : CyclicSix k := ⟨fun j ↦ if j = i then s else 0⟩
@[simp] theorem single_coeff (i j) (s : k) : (single i s).coeff j = if j = i then s else 0 := rfl
theorem single_mul_single (i j : ZMod 6) (s t : k) :
    single i s * single j t = single (i + j) (s * t) := by
  ext l; simp only [mul_coeff, single_coeff, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]; simp only [mul_ite, mul_zero, sub_eq_iff_eq_add']
theorem decomp_single (a : CyclicSix k) : ∑ i, a.coeff i • single i 1 = a := by ext; simp [mul_ite]
lemma pow_val_add {M : Type*} [Monoid M] {u : M} (hu : u ^ 6 = 1) (a b : ZMod 6) :
    u ^ (a + b).val = u ^ a.val * u ^ b.val := by
  rw [← pow_add]; conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) 6]
  rw [pow_add, pow_mul, hu, one_pow, mul_one]; rfl
/-- Diagonal character-twist operation scaling $g_0^i$ by $s^i$. -/
def twistFun (s : k) (u : CyclicSix k) : CyclicSix k := ⟨fun i ↦ s ^ i.val * u.coeff i⟩
@[simp] theorem twistFun_coeff (s : k) (u : CyclicSix k) (i : ZMod 6) :
    (twistFun s u).coeff i = s ^ i.val * u.coeff i := rfl
theorem twistFun_add (s : k) (u v : CyclicSix k) :
    twistFun s (u + v) = twistFun s u + twistFun s v := by ext i; simp [mul_add]
theorem twistFun_zero (s : k) : twistFun s (0 : CyclicSix k) = 0 := by ext i; simp
theorem twistFun_one (s : k) : twistFun s (1 : CyclicSix k) = 1 := by
  ext i; by_cases h : i = 0 <;> simp [h]
theorem twistFun_smul (s r : k) (u : CyclicSix k) :
    twistFun s (r • u) = r • twistFun s u := by ext i; simp [mul_left_comm]
theorem twistFun_mul {s : k} (hs : s ^ 6 = 1) (u v : CyclicSix k) :
    twistFun s (u * v) = twistFun s u * twistFun s v := by
  ext i; simp only [twistFun_coeff, mul_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [show s ^ i.val = s ^ j.val * s ^ (i - j).val by
    rw [← add_sub_cancel j i, pow_val_add hs, add_sub_cancel]]; ring
/-- Element $c \cdot (1 - g_0^2) \in \mathrm{CyclicSix}\,k$. -/
def wElem (c : k) : CyclicSix k := single 0 c - single 2 c
@[simp] theorem wElem_zero : wElem (0 : k) = 0 := by ext i; simp [wElem]
/-- Underlying $k$-linear map of `CyclicSix.liftAlgHom`. -/
def liftLinear {A : Type*} [Ring A] [Algebra k A] (ug : A) : CyclicSix k →ₗ[k] A where
  toFun a := ∑ i : ZMod 6, a.coeff i • ug ^ i.val
  map_add' _ _ := (by simp [add_smul, Finset.sum_add_distrib])
  map_smul' _ _ := by simp [smul_eq_mul, mul_smul, Finset.smul_sum]
@[simp] theorem liftLinear_apply {A : Type*} [Ring A] [Algebra k A] (ug : A) (a : CyclicSix k) :
    liftLinear ug a = ∑ i : ZMod 6, a.coeff i • ug ^ i.val := rfl
theorem liftLinear_single {A : Type*} [Ring A] [Algebra k A] (ug : A) (i) (s : k) :
    liftLinear ug (single i s) = s • ug ^ i.val := by simp
theorem liftLinear_one {A : Type*} [Ring A] [Algebra k A] (ug : A) :
    liftLinear ug (1 : CyclicSix k) = 1 := by
  rw [show (1 : CyclicSix k) = single 0 1 from rfl, liftLinear_single]; simp
/-- Universal $k$-algebra lift out of `CyclicSix k` to any element $u$ with $u^6 = 1$. -/
def liftAlgHom {A : Type*} [Ring A] [Algebra k A] (ug : A) (hug : ug ^ 6 = 1) :
    CyclicSix k →ₐ[k] A :=
  AlgHom.ofLinearMap (liftLinear ug) (liftLinear_one ug) fun a b ↦ by
    rw [liftLinear_apply, liftLinear_apply, liftLinear_apply, Finset.sum_mul]
    simp only [mul_coeff, Finset.sum_smul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← pow_val_add hug, mul_comm (b.coeff _)]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Fintype.sum_equiv (Equiv.subRight j) _ _ fun i ↦ ?_
    simp only [Equiv.subRight_apply, add_sub_cancel]
end CommAlgebra
end CyclicSix
/-- Parameter bundle for the four $12$-dimensional pointed nonsemisimple Hopf algebras. -/
class PointedTwelveParams {k : Type*} [Field k] (q c : k) (r : ℕ) : Prop where
  /-- Order-$6$, non-triviality, linking-scalar, sign, and odd-exponent conditions. -/
  (q_pow_six : q ^ 6 = 1) (q_ne_one : q ≠ 1) (c_comul : c = 0 ∨ (c = 1 ∧ r = 1))
  (q_pow_r_eq_neg_one : q ^ r = -1) (r_odd : r = 1 ∨ r = 3)
/-- Carrier of the $12$-dimensional pointed Hopf algebra with parameters $(q, c, r)$. -/
@[ext] structure PointedTwelve (k : Type*) (q c : k) (r : ℕ) where
  /-- Group-algebra and skew-primitive components over `CyclicSix k`. -/
  (e0 e1 : CyclicSix k)
namespace PointedTwelve
instance instSMul {k S : Type*} [SMul S k] {q c : k} {r : ℕ} : SMul S (PointedTwelve k q c r) :=
  ⟨fun s u ↦ ⟨s • u.e0, s • u.e1⟩⟩
@[simp] theorem smul_e0 {k S} [SMul S k] {q c : k} {r} (s : S) (u : PointedTwelve k q c r) :
    (s • u).e0 = s • u.e0 := rfl
@[simp] theorem smul_e1 {k S} [SMul S k] {q c : k} {r} (s : S) (u : PointedTwelve k q c r) :
    (s • u).e1 = s • u.e1 := rfl
section CarrierAndBasis
variable {k : Type*} [Field k] {q c : k} {r : ℕ}
instance instZero : Zero (PointedTwelve k q c r) := ⟨⟨0, 0⟩⟩
instance instOne : One (PointedTwelve k q c r) := ⟨⟨1, 0⟩⟩
instance instAdd : Add (PointedTwelve k q c r) := ⟨fun u v ↦ ⟨u.e0 + v.e0, u.e1 + v.e1⟩⟩
instance instNeg : Neg (PointedTwelve k q c r) := ⟨fun u ↦ ⟨-u.e0, -u.e1⟩⟩
instance instSub : Sub (PointedTwelve k q c r) := ⟨fun u v ↦ ⟨u.e0 - v.e0, u.e1 - v.e1⟩⟩
instance instMul : Mul (PointedTwelve k q c r) :=
  ⟨fun u v ↦ ⟨u.e0 * v.e0 + u.e1 * CyclicSix.twistFun q⁻¹ v.e1 * CyclicSix.wElem c,
              u.e0 * v.e1 + u.e1 * CyclicSix.twistFun q⁻¹ v.e0⟩⟩
@[simp] theorem zero_e0 : (0 : PointedTwelve k q c r).e0 = 0 := rfl
@[simp] theorem zero_e1 : (0 : PointedTwelve k q c r).e1 = 0 := rfl
@[simp] theorem one_e0 : (1 : PointedTwelve k q c r).e0 = 1 := rfl
@[simp] theorem one_e1 : (1 : PointedTwelve k q c r).e1 = 0 := rfl
@[simp] theorem add_e0 (u v : PointedTwelve k q c r) : (u + v).e0 = u.e0 + v.e0 := rfl
@[simp] theorem add_e1 (u v : PointedTwelve k q c r) : (u + v).e1 = u.e1 + v.e1 := rfl
@[simp] theorem sub_e0 (u v : PointedTwelve k q c r) : (u - v).e0 = u.e0 - v.e0 := rfl
@[simp] theorem sub_e1 (u v : PointedTwelve k q c r) : (u - v).e1 = u.e1 - v.e1 := rfl
@[simp] theorem neg_e0 (u : PointedTwelve k q c r) : (-u).e0 = -u.e0 := rfl
@[simp] theorem neg_e1 (u : PointedTwelve k q c r) : (-u).e1 = -u.e1 := rfl
@[simp] theorem mul_e0 (u v : PointedTwelve k q c r) :
    (u * v).e0 = u.e0 * v.e0 + u.e1 * CyclicSix.twistFun q⁻¹ v.e1 * CyclicSix.wElem c := rfl
@[simp] theorem mul_e1 (u v : PointedTwelve k q c r) :
    (u * v).e1 = u.e0 * v.e1 + u.e1 * CyclicSix.twistFun q⁻¹ v.e0 := rfl
instance instAddCommGroup : AddCommGroup (PointedTwelve k q c r) :=
  Function.Injective.addCommGroup (fun u ↦ (u.e0, u.e1))
    (fun _ _ h ↦ PointedTwelve.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
@[simp] theorem sum_e0 {ι : Type*} (s : Finset ι) (f : ι → PointedTwelve k q c r) :
    (∑ x ∈ s, f x).e0 = ∑ x ∈ s, (f x).e0 := map_sum (AddMonoidHom.mk' e0 fun _ _ ↦ rfl) f s
@[simp] theorem sum_e1 {ι : Type*} (s : Finset ι) (f : ι → PointedTwelve k q c r) :
    (∑ x ∈ s, f x).e1 = ∑ x ∈ s, (f x).e1 := map_sum (AddMonoidHom.mk' e1 fun _ _ ↦ rfl) f s
instance instModule : Module k (PointedTwelve k q c r) :=
  Function.Injective.module k ⟨⟨fun u ↦ (u.e0, u.e1), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ PointedTwelve.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) (fun _ _ ↦ rfl)
/-- Group-like generator $g$ of order $6$ in `PointedTwelve k q c r`. -/
def g : PointedTwelve k q c r := ⟨CyclicSix.single 1 1, 0⟩
/-- Skew-primitive generator $x$ in `PointedTwelve k q c r`. -/
def x : PointedTwelve k q c r := ⟨0, 1⟩
@[simp] theorem g_e0 : (g : PointedTwelve k q c r).e0 = CyclicSix.single 1 1 := rfl
@[simp] theorem g_e1 : (g : PointedTwelve k q c r).e1 = 0 := rfl
@[simp] theorem x_e0 : (x : PointedTwelve k q c r).e0 = 0 := rfl
@[simp] theorem x_e1 : (x : PointedTwelve k q c r).e1 = 1 := rfl
/-- Coordinate $k$-linear equivalence `PointedTwelve k q c r ≃ₗ[k] (Fin 12 → k)`. -/
def finEquiv : PointedTwelve k q c r ≃ₗ[k] (Fin 12 → k) where
  toFun u i := if i.val < 6 then u.e0.coeff i.val else u.e1.coeff (i.val - 6 : ℕ)
  invFun f := ⟨⟨fun i ↦ f ⟨i.val, by have := i.val_lt; omega⟩⟩,
               ⟨fun i ↦ f ⟨i.val + 6, by have := i.val_lt; omega⟩⟩⟩
  map_add' _ _ := by ext; dsimp; split_ifs <;> rfl
  map_smul' _ _ := by ext; dsimp; split_ifs <;> rfl
  left_inv _ := (by ext i <;> fin_cases i <;> rfl); right_inv _ := by ext i; fin_cases i <;> rfl
@[simp] lemma finEquiv_even (u : PointedTwelve k q c r) (i : Fin 6) :
    finEquiv u ⟨i.val, by omega⟩ = u.e0.coeff i.val := by simp [finEquiv, i.isLt]
@[simp] lemma finEquiv_odd (u : PointedTwelve k q c r) (i : Fin 6) :
    finEquiv u ⟨i.val + 6, by omega⟩ = u.e1.coeff i.val := by
  simp [finEquiv, Nat.not_lt.mpr (Nat.le_add_left 6 i.val)]
/-- Ordered $12$-element $k$-basis `{1, g, ..., g^5, x, g x, ..., g^5 x}` of `PointedTwelve`. -/
noncomputable def basis : Module.Basis (Fin 12) k (PointedTwelve k q c r) :=
  Module.Basis.ofRepr (finEquiv.trans (Finsupp.linearEquivFunOnFinite k k (Fin 12)).symm)
instance instFiniteDimensional : FiniteDimensional k (PointedTwelve k q c r) :=
  Module.Finite.of_basis (basis (k := k) (q := q) (c := c) (r := r))
/-- Dimension of `PointedTwelve k q c r` over $k$ is $12$. -/
@[simp] theorem finrank_eq : Module.finrank k (PointedTwelve k q c r) = 12 := by
  rw [Module.finrank_eq_card_basis (basis (k := k) (q := q) (c := c) (r := r)), Fintype.card_fin]
/-- Underlying $k$-linear map of `PointedTwelve.liftAlgHom`. -/
def liftLinear {A : Type*} [Ring A] [Algebra k A] (ug ux : A) : PointedTwelve k q c r →ₗ[k] A where
  toFun u := CyclicSix.liftLinear ug u.e0 + CyclicSix.liftLinear ug u.e1 * ux
  map_add' _ _ := (by simp only [add_e0, add_e1, map_add, add_mul]; abel)
  map_smul' _ _ := by simp only [smul_e0, smul_e1, map_smul, smul_add, smul_mul_assoc]; rfl
@[simp] theorem liftLinear_apply {A : Type*} [Ring A] [Algebra k A] (ug ux : A)
    (u : PointedTwelve k q c r) :
    liftLinear ug ux u = CyclicSix.liftLinear ug u.e0 + CyclicSix.liftLinear ug u.e1 * ux := rfl
lemma q_ne_zero (hp : PointedTwelveParams q c r) : q ≠ 0 := by
  rintro rfl; have h := hp.q_pow_six; norm_num at h
lemma c_eq_zero_or_q_neg_one (hp : PointedTwelveParams q c r) :
    c = 0 ∨ (c = 1 ∧ q = -1 ∧ r = 1) :=
  hp.c_comul.imp id fun ⟨hc, hr⟩ ↦ ⟨hc, by subst hr; simpa using hp.q_pow_r_eq_neg_one, hr⟩
lemma twist_sq_sub_mul_wElem (hp : PointedTwelveParams q c r) (a : CyclicSix k) :
    CyclicSix.twistFun q⁻¹ (CyclicSix.twistFun q⁻¹ a) * CyclicSix.wElem c =
      a * CyclicSix.wElem c := by
  rcases c_eq_zero_or_q_neg_one hp with rfl | ⟨rfl, rfl, -⟩; · simp
  congr 1; ext i; simp only [CyclicSix.twistFun_coeff, inv_neg, inv_one]
  rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
lemma twist_wElem (hp : PointedTwelveParams q c r) :
    CyclicSix.twistFun q⁻¹ (CyclicSix.wElem c) = CyclicSix.wElem c := by
  rcases c_eq_zero_or_q_neg_one hp with rfl | ⟨rfl, rfl, -⟩; · simp [CyclicSix.twistFun_zero]
  ext i; by_cases h0 : i = 0; · subst h0; simp [CyclicSix.wElem, show (0 : ZMod 6).val = 0 from rfl]
  by_cases h2 : i = 2; · subst h2; simp [CyclicSix.wElem, show (2 : ZMod 6).val = 2 from rfl]
  simp [CyclicSix.wElem, h0, h2]
/-- Inverted skew-commutation relation $x g = q^{-1} (g x)$ in `PointedTwelve k q c r`. -/
theorem x_mul_g : (x : PointedTwelve k q c r) * g = q⁻¹ • (g * x) := by
  ext i; · simp [CyclicSix.twistFun_zero]
  · by_cases h1 : i = 1
    · subst h1; simp [CyclicSix.twistFun_zero, CyclicSix.single, show (1 : ZMod 6).val = 1 from rfl]
    · simp [CyclicSix.twistFun_zero, CyclicSix.single, h1]
end CarrierAndBasis
section Hopf
variable {k : Type*} [Field k] {q c : k} {r : ℕ} [hp : PointedTwelveParams q c r]
instance instRing : Ring (PointedTwelve k q c r) :=
  { instAddCommGroup with
    left_distrib _ _ _ := by
      ext1 <;> simp only [mul_e0, mul_e1, add_e0, add_e1, CyclicSix.twistFun_add] <;> ring
    right_distrib _ _ _ := by ext1 <;> simp only [mul_e0, mul_e1, add_e0, add_e1] <;> ring
    zero_mul _ := by ext1 <;> simp, mul_zero _ := by ext1 <;> simp [CyclicSix.twistFun_zero]
    mul_assoc u v w := by
      have hmul := CyclicSix.twistFun_mul (s := q⁻¹) (by rw [inv_pow, hp.q_pow_six, inv_one]); ext1
      · simp only [mul_e0, mul_e1, CyclicSix.twistFun_add, hmul]
        linear_combination -(u.e1 * CyclicSix.twistFun q⁻¹ v.e1) * twist_sq_sub_mul_wElem hp w.e0
      · simp only [mul_e0, mul_e1, CyclicSix.twistFun_add, hmul, twist_wElem hp]
        linear_combination -(u.e1 * CyclicSix.twistFun q⁻¹ v.e1) * twist_sq_sub_mul_wElem hp w.e1
    one_mul _ := by ext1 <;> simp
    mul_one _ := by ext1 <;> simp [CyclicSix.twistFun_zero, CyclicSix.twistFun_one] }
instance instAlgebra : Algebra k (PointedTwelve k q c r) :=
  Algebra.ofModule
    (fun _ _ _ ↦ by ext1 <;> simp only [mul_e0, mul_e1, smul_e0, smul_e1, smul_add, smul_mul_assoc])
    (fun _ _ _ ↦ by ext1 <;> simp only [mul_e0, mul_e1, smul_e0, smul_e1, CyclicSix.twistFun_smul,
      smul_add, mul_smul_comm, smul_mul_assoc])
instance instNontrivial : Nontrivial (PointedTwelve k q c r) :=
  ⟨⟨1, 0, fun h ↦ one_ne_zero (α := k) (by simpa using congrArg (fun u ↦ u.e0.coeff 0) h)⟩⟩
lemma g_pow_eq (m : ℕ) :
    (g : PointedTwelve k q c r) ^ m = ⟨CyclicSix.single (m : ZMod 6) 1, 0⟩ := by
  induction m with | zero => rfl | succ m ih =>
    rw [pow_succ, ih]; ext1 <;> simp [CyclicSix.twistFun_zero, CyclicSix.single_mul_single]
lemma g_pow_mul_x_coords (m : ℕ) :
    (g : PointedTwelve k q c r) ^ m * x = ⟨0, CyclicSix.single (m : ZMod 6) 1⟩ := by
  rw [g_pow_eq]; ext1 <;> simp [CyclicSix.twistFun_one, CyclicSix.twistFun_zero]
/-- Defining relation $g^6 = 1$ in `PointedTwelve k q c r`. -/
@[simp] theorem g_pow_six : (g : PointedTwelve k q c r) ^ 6 = 1 := by rw [g_pow_eq]; congr 1
lemma g_pow_mod (m : ℕ) : (g : PointedTwelve k q c r) ^ m = g ^ (m % 6) := by
  conv_lhs => rw [← Nat.mod_add_div m 6]; rw [pow_add, pow_mul, g_pow_six, one_pow, mul_one]
/-- Defining skew-commutation relation $g x = q (x g)$ in `PointedTwelve k q c r`. -/
theorem g_mul_x : (g : PointedTwelve k q c r) * x = q • (x * g) := by
  rw [x_mul_g, smul_smul, mul_inv_cancel₀ (q_ne_zero hp), one_smul]
/-- Defining square relation $x^2 = c (1 - g^2)$ in `PointedTwelve k q c r`. -/
theorem x_sq : (x : PointedTwelve k q c r) ^ 2 = c • (1 - g ^ 2) := by
  rw [sq, g_pow_eq]; ext i
  · simp [CyclicSix.twistFun_one, CyclicSix.wElem, CyclicSix.single, sub_eq_add_neg]
  · simp [CyclicSix.twistFun_zero]
/-- Basis decomposition of any element of `PointedTwelve k q c r` in $\{g^i x^j\}$. -/
theorem basis_decomp (u : PointedTwelve k q c r) :
    (∑ i : ZMod 6, u.e0.coeff i • (g : PointedTwelve k q c r) ^ i.val) +
      (∑ i : ZMod 6, u.e1.coeff i • (g : PointedTwelve k q c r) ^ i.val) * x = u := by
  have he (a : CyclicSix k) :
      (∑ i : ZMod 6, a.coeff i • (g : PointedTwelve k q c r) ^ i.val) = ⟨a, 0⟩ := by
    ext1; · simpa [g_pow_eq] using CyclicSix.decomp_single a
    · simp [g_pow_eq]
  rw [he u.e0, he u.e1]; ext1 <;> simp [CyclicSix.twistFun_zero]
/-- Universal $k$-algebra homomorphism out of `PointedTwelve k q c r`. -/
def liftAlgHom {A : Type*} [Ring A] [Algebra k A] (ug ux : A)
    (hug : ug ^ 6 = 1) (hgx : ug * ux = q • (ux * ug)) (hux : ux ^ 2 = c • (1 - ug ^ 2)) :
    PointedTwelve k q c r →ₐ[k] A :=
  AlgHom.ofLinearMap (liftLinear ug ux) (by simp) fun u v ↦ by
    let φ₀ := CyclicSix.liftAlgHom (k := k) ug hug
    have hxg : ux * ug = q⁻¹ • (ug * ux) := by
      rw [hgx, smul_smul, inv_mul_cancel₀ (q_ne_zero hp), one_smul]
    have hxg_pow (m : ℕ) : ux * ug ^ m = (q⁻¹) ^ m • (ug ^ m * ux) := by
      induction m with | zero => simp | succ m ih =>
        rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, hxg, mul_smul_comm, smul_smul,
          ← pow_succ, ← mul_assoc]
    have htwist (a : CyclicSix k) : ux * φ₀ a = φ₀ (CyclicSix.twistFun q⁻¹ a) * ux := by
      change ux * CyclicSix.liftLinear ug a = CyclicSix.liftLinear ug _ * ux
      simp only [CyclicSix.liftLinear_apply, CyclicSix.twistFun_coeff, Finset.mul_sum,
        Finset.sum_mul, mul_smul_comm, smul_mul_assoc, hxg_pow, smul_smul, mul_comm (a.coeff _)]
    have hw : φ₀ (CyclicSix.wElem c) = ux ^ 2 := by
      rw [hux]; change CyclicSix.liftLinear ug (CyclicSix.single 0 c - CyclicSix.single 2 c) = _
      rw [map_sub, CyclicSix.liftLinear_single, CyclicSix.liftLinear_single,
        show (0 : ZMod 6).val = 0 from rfl, show (2 : ZMod 6).val = 2 from rfl, pow_zero, smul_sub]
    change φ₀ (u * v).e0 + φ₀ (u * v).e1 * ux =
      (φ₀ u.e0 + φ₀ u.e1 * ux) * (φ₀ v.e0 + φ₀ v.e1 * ux)
    simp only [mul_e0, mul_e1, map_add, map_mul, add_mul, mul_add]
    rw [show φ₀ u.e1 * ux * φ₀ v.e0 = φ₀ u.e1 * φ₀ (CyclicSix.twistFun q⁻¹ v.e0) * ux by
          rw [mul_assoc (φ₀ u.e1), htwist, mul_assoc],
        show φ₀ u.e1 * ux * (φ₀ v.e1 * ux) =
            φ₀ u.e1 * φ₀ (CyclicSix.twistFun q⁻¹ v.e1) * φ₀ (CyclicSix.wElem c) by
          rw [mul_assoc (φ₀ u.e1), ← mul_assoc ux, htwist, mul_assoc (φ₀ _), ← sq, hw, ← mul_assoc],
        mul_assoc (φ₀ u.e0)]; abel
@[simp] theorem liftAlgHom_g {A : Type*} [Ring A] [Algebra k A] (ug ux : A)
    (hug : ug ^ 6 = 1) (hgx : ug * ux = q • (ux * ug)) (hux : ux ^ 2 = c • (1 - ug ^ 2)) :
    liftAlgHom ug ux hug hgx hux (g : PointedTwelve k q c r) = ug := by
  change liftLinear ug ux g = ug; simp [liftLinear_apply, g, show (1 : ZMod 6).val = 1 from rfl]
@[simp] theorem liftAlgHom_x {A : Type*} [Ring A] [Algebra k A] (ug ux : A)
    (hug : ug ^ 6 = 1) (hgx : ug * ux = q • (ux * ug)) (hux : ux ^ 2 = c • (1 - ug ^ 2)) :
    liftAlgHom ug ux hug hgx hux (x : PointedTwelve k q c r) = ux := by
  change liftLinear ug ux x = ux; simp [liftLinear_apply, x]
/-- Two $k$-algebra homomorphisms out of `PointedTwelve` agree iff they agree on `g` and `x`. -/
@[ext] theorem algHom_ext {A : Type*} [Ring A] [Algebra k A]
    {f₁ f₂ : PointedTwelve k q c r →ₐ[k] A} (hg : f₁ g = f₂ g) (hx : f₁ x = f₂ x) : f₁ = f₂ := by
  ext u; rw [← basis_decomp u]; simp only [map_add, map_mul, map_sum, map_smul, map_pow, hg, hx]
lemma g_pow_mul_x (m : ℕ) : (g : PointedTwelve k q c r) ^ m * x = (q ^ m) • (x * g ^ m) := by
  induction m with | zero => simp | succ m ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, g_mul_x, smul_mul_assoc, smul_smul,
      ← pow_succ, mul_assoc, ← pow_succ']
lemma x_mul_g_pow (m : ℕ) : (x : PointedTwelve k q c r) * g ^ m = ((q⁻¹) ^ m) • (g ^ m * x) := by
  rw [g_pow_mul_x, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero m (q_ne_zero hp)), one_smul]
/-- Counit $\varepsilon : H \to k$ sending $g \mapsto 1, x \mapsto 0$. -/
def counitAlgHomPT : PointedTwelve k q c r →ₐ[k] k := liftAlgHom 1 0 (one_pow 6) (by simp) (by simp)
/-- Comultiplication $\Delta : H \to H \otimes_k H$ on `PointedTwelve k q c r`. -/
noncomputable def comulAlgHomPT :
    PointedTwelve k q c r →ₐ[k] PointedTwelve k q c r ⊗[k] PointedTwelve k q c r :=
  liftAlgHom ((g : PointedTwelve k q c r) ⊗ₜ[k] g)
    ((x : PointedTwelve k q c r) ⊗ₜ[k] (1 : PointedTwelve k q c r) +
      ((g : PointedTwelve k q c r) ^ r) ⊗ₜ[k] x)
    (by rw [Algebra.TensorProduct.tmul_pow, g_pow_six]; rfl)
    (by rw [mul_add, add_mul]; simp only [Algebra.TensorProduct.tmul_mul_tmul, g_mul_x, mul_one,
          one_mul, ← pow_succ', ← pow_succ, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
          smul_add])
    (by
      rw [sq, add_mul, mul_add, mul_add]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]; rw [← sq x, ← pow_add]
      have hmid : (x : PointedTwelve k q c r) * g ^ r + g ^ r * x = 0 := by
        rw [x_mul_g_pow, inv_pow, hp.q_pow_r_eq_neg_one, inv_neg, inv_one, neg_one_smul,
          neg_add_cancel]
      rw [add_assoc (((x : PointedTwelve k q c r) ^ 2) ⊗ₜ[k] _),
        ← add_assoc ((x * g ^ r) ⊗ₜ[k] _), ← TensorProduct.add_tmul, hmid, TensorProduct.zero_tmul,
        zero_add]
      rcases c_eq_zero_or_q_neg_one hp with rfl | ⟨rfl, -, rfl⟩
      · rw [x_sq, zero_smul, zero_smul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
      · rw [x_sq, one_smul, one_smul, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
          Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.one_def]; abel)
/-- Canonical $k$-bialgebra structure on `PointedTwelve k q c r`. -/
noncomputable instance instBialgebra : Bialgebra k (PointedTwelve k q c r) :=
  Bialgebra.ofAlgHom comulAlgHomPT counitAlgHomPT
    (algHom_ext (by simp [comulAlgHomPT]) (by
      simp only [AlgHom.comp_apply, comulAlgHomPT, liftAlgHom_x, map_add, map_pow,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, liftAlgHom_g, map_one,
        Algebra.TensorProduct.one_def, Algebra.TensorProduct.tmul_pow, TensorProduct.add_tmul,
        TensorProduct.tmul_add]; abel))
    (algHom_ext (by simp [comulAlgHomPT, counitAlgHomPT]) (by simp [comulAlgHomPT, counitAlgHomPT]))
    (algHom_ext (by simp [comulAlgHomPT, counitAlgHomPT]) (by simp [comulAlgHomPT, counitAlgHomPT]))
@[simp] theorem comul_g : comul (R := k) (g : PointedTwelve k q c r) = g ⊗ₜ[k] g := by
  change comulAlgHomPT g = _; unfold comulAlgHomPT; exact liftAlgHom_g _ _ _ _ _
@[simp] theorem comul_x : comul (R := k) (x : PointedTwelve k q c r) = x ⊗ₜ 1 + (g ^ r) ⊗ₜ x := by
  change comulAlgHomPT x = _; unfold comulAlgHomPT; exact liftAlgHom_x _ _ _ _ _
@[simp] theorem counit_g : counit (R := k) (g : PointedTwelve k q c r) = 1 := by
  change counitAlgHomPT g = _; unfold counitAlgHomPT; exact liftAlgHom_g _ _ _ _ _
@[simp] theorem counit_x : counit (R := k) (x : PointedTwelve k q c r) = 0 := by
  change counitAlgHomPT x = _; unfold counitAlgHomPT; exact liftAlgHom_x _ _ _ _ _
lemma r_le_six (hp' : PointedTwelveParams q c r) : r ≤ 6 := by
  rcases hp'.r_odd with rfl | rfl <;> omega
/-- Antipode lifted as an algebra homomorphism into `(PointedTwelve k q c r)ᵐᵒᵖ`. -/
def antipodeOp : PointedTwelve k q c r →ₐ[k] (PointedTwelve k q c r)ᵐᵒᵖ :=
  liftAlgHom (MulOpposite.op ((g : PointedTwelve k q c r) ^ 5))
    (MulOpposite.op (-((g : PointedTwelve k q c r) ^ (6 - r) * x)))
    (by rw [← MulOpposite.op_pow, ← pow_mul, mul_comm, pow_mul, g_pow_six, one_pow]; rfl)
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul]; congr 1
      have hq5 : (q⁻¹) ^ 5 = q := mul_left_cancel₀ (pow_ne_zero 5 (q_ne_zero hp)) (by
        rw [← mul_pow, mul_inv_cancel₀ (q_ne_zero hp), one_pow, ← pow_succ, hp.q_pow_six])
      rw [neg_mul, mul_assoc, x_mul_g_pow 5, hq5, mul_smul_comm, ← mul_assoc, ← pow_add,
        mul_neg, smul_neg, ← mul_assoc, ← pow_add, add_comm (6 - r) 5])
    (by
      rw [← MulOpposite.op_pow, ← MulOpposite.op_pow, ← MulOpposite.op_one, ← MulOpposite.op_sub,
        ← MulOpposite.op_smul]; congr 1
      rw [neg_sq, sq, mul_assoc, ← mul_assoc x, x_mul_g_pow, smul_mul_assoc, mul_smul_comm,
        mul_assoc (g ^ (6 - r)) x x, ← mul_assoc (g ^ (6 - r)) (g ^ (6 - r)), ← pow_add, ← sq, x_sq]
      rcases c_eq_zero_or_q_neg_one hp with rfl | ⟨rfl, hq, rfl⟩; · simp
      subst hq; rw [show 6 - 1 = 5 from rfl, show ((-1 : k)⁻¹) ^ 5 = -1 by norm_num, neg_one_smul,
        one_smul, one_smul, ← pow_mul, g_pow_mod (5 + 5), mul_sub, mul_one, ← pow_add, g_pow_six,
        neg_sub])
/-- Underlying $k$-linear antipode map on `PointedTwelve k q c r`. -/
def antipodeLinear : PointedTwelve k q c r →ₗ[k] PointedTwelve k q c r :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ antipodeOp.toLinearMap
lemma antipodeLinear_mul (a b : PointedTwelve k q c r) :
    antipodeLinear (a * b) = antipodeLinear b * antipodeLinear a :=
  congrArg MulOpposite.unop (map_mul antipodeOp a b)
lemma antipodeLinear_pow (a : PointedTwelve k q c r) (m : ℕ) :
    antipodeLinear (a ^ m) = (antipodeLinear a) ^ m := by
  induction m with | zero => exact congrArg MulOpposite.unop (map_one antipodeOp) | succ m ih =>
    rw [pow_succ, antipodeLinear_mul, ih, pow_succ']
lemma antipodeLinear_g : antipodeLinear (g : PointedTwelve k q c r) = g ^ 5 := by
  dsimp [antipodeLinear, antipodeOp]; rw [liftAlgHom_g]; rfl
lemma antipodeLinear_x : antipodeLinear (x : PointedTwelve k q c r) = -(g ^ (6 - r) * x) := by
  dsimp [antipodeLinear, antipodeOp]; rw [liftAlgHom_x]; rfl
lemma comul_g_pow (m : ℕ) :
    comul (R := k) ((g : PointedTwelve k q c r) ^ m) = (g ^ m) ⊗ₜ[k] (g ^ m) := by
  rw [← comulAlgHom_apply, map_pow, comulAlgHom_apply, comul_g, Algebra.TensorProduct.tmul_pow]
lemma linearMap_eq_of_basis {f₁ f₂ : PointedTwelve k q c r →ₗ[k] PointedTwelve k q c r}
    (hg : ∀ m : ℕ, f₁ (g ^ m) = f₂ (g ^ m)) (hgx : ∀ m : ℕ, f₁ (g ^ m * x) = f₂ (g ^ m * x)) :
    f₁ = f₂ := by
  apply LinearMap.ext; intro u; rw [← basis_decomp u]
  simp only [Finset.sum_mul, smul_mul_assoc, map_add, map_sum, map_smul, hg, hgx]
/-- Canonical $k$-Hopf algebra structure on `PointedTwelve k q c r`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra k (PointedTwelve k q c r) where
  antipode := antipodeLinear
  mul_antipode_rTensor_comul := by
    have hSg (m : ℕ) : antipodeLinear ((g : PointedTwelve k q c r) ^ m) * g ^ m = 1 := by
      rw [antipodeLinear_pow, antipodeLinear_g, ← (Commute.pow_left rfl 5).mul_pow m, ← pow_succ,
        g_pow_six, one_pow]
    have hSr : antipodeLinear ((g : PointedTwelve k q c r) ^ r) = g ^ (6 - r) := by
      rcases hp.r_odd with rfl | rfl <;> rw [antipodeLinear_pow, antipodeLinear_g, ← pow_mul,
        g_pow_mod]
    refine linearMap_eq_of_basis (fun m ↦ by simp [hSg]) fun m ↦ ?_
    simp only [LinearMap.comp_apply, comul_mul, comul_g_pow, comul_x, counit_mul, counit_x,
      mul_zero, map_zero, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_add,
      LinearMap.rTensor_tmul, LinearMap.mul'_apply, antipodeLinear_mul]
    rw [mul_assoc (antipodeLinear x), hSg, mul_one, mul_assoc (antipodeLinear (g ^ r)),
      ← mul_assoc (antipodeLinear (g ^ m)), hSg, one_mul, antipodeLinear_x, hSr, neg_add_cancel]
  mul_antipode_lTensor_comul := by
    have hSg (m : ℕ) : (g : PointedTwelve k q c r) ^ m * antipodeLinear (g ^ m) = 1 := by
      rw [antipodeLinear_pow, antipodeLinear_g, ← (Commute.pow_right rfl 5).mul_pow m, ← pow_succ',
        g_pow_six, one_pow]
    have hr : (g : PointedTwelve k q c r) ^ r * g ^ (6 - r) = 1 := by
      rw [← pow_add, Nat.add_sub_of_le (r_le_six hp), g_pow_six]
    refine linearMap_eq_of_basis (fun m ↦ by simp [hSg]) fun m ↦ ?_
    simp only [LinearMap.comp_apply, comul_mul, comul_g_pow, comul_x, counit_mul, counit_x,
      mul_zero, map_zero, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_add,
      LinearMap.lTensor_tmul, LinearMap.mul'_apply, antipodeLinear_mul, antipodeLinear_x]
    rw [neg_mul, mul_neg, ← mul_assoc (g ^ m * g ^ r), mul_assoc (g ^ m) (g ^ r),
      ← mul_assoc (g ^ r), hr, one_mul, add_neg_cancel]
@[simp] theorem antipode_g : antipode k (g : PointedTwelve k q c r) = g ^ 5 := antipodeLinear_g
@[simp] theorem antipode_x : antipode k (x : PointedTwelve k q c r) = -(g ^ (6 - r) * x) :=
  antipodeLinear_x
lemma antipode_pow (a : PointedTwelve k q c r) (m : ℕ) :
    antipode k (a ^ m) = (antipode k a) ^ m := antipodeLinear_pow a m
/-- Nonzero left integral $\Lambda = (1 + g + g^2 + g^3 + g^4 + g^5) x$ of `PointedTwelve`. -/
def leftInt : PointedTwelve k q c r := (1 + g + g ^ 2 + g ^ 3 + g ^ 4 + g ^ 5) * x
/-- `leftInt` is nonzero in `PointedTwelve k q c r`. -/
theorem leftInt_ne_zero : (leftInt : PointedTwelve k q c r) ≠ 0 := fun h ↦ by
  have h0 : (leftInt : PointedTwelve k q c r).e1.coeff 0 = 1 := by
    simp only [leftInt, mul_e1, x_e0, x_e1, mul_one, CyclicSix.twistFun_zero, mul_zero, add_zero,
      add_e0, one_e0, g_e0, g_pow_eq, CyclicSix.add_coeff, CyclicSix.one_coeff,
      CyclicSix.single_coeff, ↓reduceIte, Nat.cast_ofNat]
    rw [ite_eq_right (by decide : (0 : ZMod 6) ≠ 1), ite_eq_right (by decide : (0 : ZMod 6) ≠ 2),
      ite_eq_right (by decide : (0 : ZMod 6) ≠ 3), ite_eq_right (by decide : (0 : ZMod 6) ≠ 4),
      ite_eq_right (by decide : (0 : ZMod 6) ≠ 5)]; norm_num
  exact (one_ne_zero (α := k)) (h0.symm.trans (by simpa using congrArg (fun u ↦ u.e1.coeff 0) h))
/-- `leftInt` belongs to `TauCeti.leftIntegral k (PointedTwelve k q c r)`. -/
theorem leftInt_mem_leftIntegral :
    (leftInt : PointedTwelve k q c r) ∈ TauCeti.leftIntegral k (PointedTwelve k q c r) := by
  have hgL : (g : PointedTwelve k q c r) * leftInt = leftInt := by
    rw [leftInt, ← mul_assoc]; congr 1
    simp only [mul_add, mul_one, (sq g).symm, ← pow_succ', Nat.reduceAdd, g_pow_six]; abel
  have hgLp (m : ℕ) : (g : PointedTwelve k q c r) ^ m * leftInt = leftInt := by
    induction m with | zero => simp | succ m ih => rw [pow_succ', mul_assoc, ih, hgL]
  have hxL : (x : PointedTwelve k q c r) * leftInt = 0 := by
    rw [leftInt, ← mul_assoc]
    simp only [mul_add, mul_one, x_mul_g, x_mul_g_pow, add_mul, smul_mul_assoc, mul_assoc, ← sq]
    rcases c_eq_zero_or_q_neg_one hp with rfl | ⟨rfl, rfl, -⟩; · simp [x_sq]
    norm_num; simp only [x_sq, one_smul, mul_sub, mul_one, ← pow_succ', ← pow_add,
      Nat.reduceAdd, g_pow_six, (g_pow_mod 7).trans (pow_one g)]; abel
  refine TauCeti.mem_leftIntegral_iff.mpr fun h ↦ ?_
  rw [← counitAlgHom_apply, ← basis_decomp h, add_mul, mul_assoc, hxL, mul_zero, add_zero,
    Finset.sum_mul]
  simp only [smul_mul_assoc, hgLp, map_add, map_mul, map_sum, map_smul, map_pow, counitAlgHom_apply,
    counit_g, counit_x, one_pow, smul_eq_mul, mul_one, mul_zero, add_zero, Finset.sum_smul]
/-- Right multiplication by $g$ scales `leftInt` by $q^{-1}$. -/
theorem leftInt_mul_g : (leftInt : PointedTwelve k q c r) * g = q⁻¹ • leftInt := by
  rw [leftInt, mul_assoc, x_mul_g, mul_smul_comm, ← mul_assoc]; congr 2
  simp only [add_mul, one_mul, (sq g).symm, ← pow_succ, Nat.reduceAdd, g_pow_six]; abel
/-- The distinguished modular character of `PointedTwelve k q c r` sends $g$ to $q^{-1}$. -/
@[simp] theorem modularChar_g : modularChar k (PointedTwelve k q c r) g = q⁻¹ :=
  (eq_modularChar_apply_of_mul_eq_smul leftInt_mem_leftIntegral leftInt_ne_zero leftInt_mul_g).symm
/-- `PointedTwelve k q c r` is not unimodular. -/
theorem not_isUnimodular : ¬ IsUnimodular k (PointedTwelve k q c r) := fun h ↦ hp.q_ne_one <|
  inv_eq_one.mp (by simpa using congrArg (· g) (isUnimodular_iff_modularChar_eq_counitAlgHom.mp h))
/-- `PointedTwelve k q c r` is not semisimple. -/
theorem not_isSemisimpleRing : ¬ IsSemisimpleRing (PointedTwelve k q c r) := fun _ ↦
  not_isUnimodular (isUnimodular_of_isSemisimpleRing k (PointedTwelve k q c r))
/-- Square of the antipode negates `leftInt`: $S^2(\Lambda) = -\Lambda$ (`main.tex` L403). -/
@[simp] theorem antipode_sq_leftInt :
    antipode k (antipode k (leftInt : PointedTwelve k q c r)) = -leftInt := by
  have hS2_g : antipode k (antipode k (g : PointedTwelve k q c r)) = g := by
    rw [antipode_g, antipode_pow, antipode_g, ← pow_mul, g_pow_mod, pow_one]
  have hS2_x : antipode k (antipode k (x : PointedTwelve k q c r)) = -x := by
    rw [antipode_x, map_neg, antipode_mul_antidistrib, antipode_x, antipode_pow, antipode_g,
      neg_mul, neg_neg, mul_assoc, show ((g : PointedTwelve k q c r) ^ 5) ^ (6 - r) = g ^ r by
        rcases hp.r_odd with rfl | rfl <;> rw [← pow_mul, g_pow_mod],
      x_mul_g_pow, mul_smul_comm, ← mul_assoc (g ^ (6 - r)), ← pow_add,
      Nat.sub_add_cancel (r_le_six hp), g_pow_six, one_mul, inv_pow, hp.q_pow_r_eq_neg_one,
      inv_neg, inv_one, neg_one_smul]
  rw [leftInt, antipode_mul_antidistrib, antipode_mul_antidistrib]
  simp only [map_add, antipode_one, antipode_pow, hS2_g, hS2_x, mul_neg]
/-- Trace of the antipode on `PointedTwelve k q c r` equals $2$ (`main.tex` L403). -/
@[simp] theorem trace_antipode :
    LinearMap.trace k (PointedTwelve k q c r) (antipode k) = 2 := by
  let b := basis (k := k) (q := q) (c := c) (r := r); rw [LinearMap.trace_eq_matrix_trace k b _]
  have hrepr (u : PointedTwelve k q c r) (j : Fin 12) : b.repr u j = finEquiv u j := rfl
  have hb_even (i : Fin 6) : b ⟨i.val, by omega⟩ = g ^ i.val := finEquiv.injective <|
    funext fun l ↦ by
      change b.repr (b _) l = _; rw [Module.Basis.repr_self, Finsupp.single_apply, g_pow_eq]
      dsimp [finEquiv]; by_cases hl : l.val < 6
      · rw [ite_eq_left hl]; exact if_congr (by revert hl; fin_cases i <;> fin_cases l <;> decide)
          rfl rfl
      · rw [ite_eq_right hl, ite_eq_right fun h ↦ hl (congrArg Fin.val h ▸ i.isLt)]
  have hb_odd (i : Fin 6) : b ⟨i.val + 6, by omega⟩ = g ^ i.val * x := finEquiv.injective <|
    funext fun l ↦ by
      change b.repr (b _) l = _; rw [Module.Basis.repr_self, Finsupp.single_apply]
      rw [g_pow_mul_x_coords]; dsimp [finEquiv]; by_cases hl : l.val < 6
      · rw [ite_eq_left hl,
          ite_eq_right fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega]
      · rw [ite_eq_right hl]; exact if_congr (by revert hl; fin_cases i <;> fin_cases l <;> decide)
          rfl rfl
  have hsum12 (f : Fin 12 → k) : (∑ j : Fin 12, f j) =
      (∑ i : Fin 6, f ⟨i.val, by omega⟩) + (∑ i : Fin 6, f ⟨i.val + 6, by omega⟩) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; dsimp; abel
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, hrepr, hsum12, hb_even,
    hb_odd]
  have heven_t (i : Fin 6) : finEquiv (antipode k ((g : PointedTwelve k q c r) ^ i.val))
      ⟨i.val, by omega⟩ = if i = 0 ∨ i = 3 then 1 else 0 := by
    rw [antipode_pow, antipode_g, ← pow_mul, g_pow_eq, finEquiv_even, CyclicSix.single_coeff]
    fin_cases i <;> first | exact ite_eq_left (by decide) | exact ite_eq_right (by decide)
  have hodd_t (i : Fin 6) : finEquiv (antipode k ((g : PointedTwelve k q c r) ^ i.val * x))
      ⟨i.val + 6, by omega⟩ = 0 := by
    rw [antipode_mul_antidistrib, antipode_x, antipode_pow, antipode_g, ← pow_mul, neg_mul,
      mul_assoc, x_mul_g_pow, mul_smul_comm, ← mul_assoc, ← pow_add, g_pow_mul_x_coords,
      finEquiv_odd, neg_e1, smul_e1, CyclicSix.neg_coeff, CyclicSix.smul_coeff,
      CyclicSix.single_coeff, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rcases hp.r_odd with rfl | rfl <;> fin_cases i <;> rw [ite_eq_right (by decide), neg_zero]
  simp only [heven_t, hodd_t, Finset.sum_const_zero, add_zero, Fin.sum_univ_six]; norm_num
end Hopf
end PointedTwelve
/-- The $12$-dimensional pointed Hopf algebra $\mathcal{A}_0$ (`q = -1`, `c = 0`, `r = 1`). -/
abbrev PointedA0 (k : Type*) [Field k] := PointedTwelve k (-1) 0 1
/-- The $12$-dimensional pointed Hopf algebra $\mathcal{A}_1$ (`q = -1`, `c = 1`, `r = 1`). -/
abbrev PointedA1 (k : Type*) [Field k] := PointedTwelve k (-1) 1 1
/-- The $12$-dimensional pointed Hopf algebra $\mathcal{B}_0$ (`q = -1`, `c = 0`, `r = 3`). -/
abbrev PointedB0 (k : Type*) [Field k] := PointedTwelve k (-1) 0 3
/-- The $12$-dimensional pointed Hopf algebra $\mathcal{B}_1$ (`q = ω`, `c = 0`, `r = 3`). -/
abbrev PointedB1 (k : Type*) [Field k] (ω : k) := PointedTwelve k ω 0 3
section Specializations
variable {k : Type*} [Field k] [CharZero k]
lemma neg_one_ne_one : (-1 : k) ≠ 1 := fun h ↦ two_ne_zero (by linear_combination -h : (2 : k) = 0)
instance instPointedTwelveParamsA0 : PointedTwelveParams (-1 : k) (0 : k) 1 :=
  ⟨by norm_num, neg_one_ne_one, Or.inl rfl, by norm_num, Or.inl rfl⟩
instance instPointedTwelveParamsA1 : PointedTwelveParams (-1 : k) (1 : k) 1 :=
  ⟨by norm_num, neg_one_ne_one, Or.inr ⟨rfl, rfl⟩, by norm_num, Or.inl rfl⟩
instance instPointedTwelveParamsB0 : PointedTwelveParams (-1 : k) (0 : k) 3 :=
  ⟨by norm_num, neg_one_ne_one, Or.inl rfl, by norm_num, Or.inr rfl⟩
instance instPointedTwelveParamsB1 (ω : k) [Fact (IsPrimitiveRoot ω 6)] :
    PointedTwelveParams ω (0 : k) 3 :=
  have hω : IsPrimitiveRoot ω 6 := Fact.out
  ⟨hω.pow_eq_one, hω.ne_one (by decide), Or.inl rfl,
   (sq_eq_one_iff.mp (by rw [← pow_mul]; exact hω.pow_eq_one)).resolve_left
     (hω.pow_ne_one_of_pos_of_lt (by decide) (by decide)), Or.inr rfl⟩
/-- Every commutator in `PointedA0 k` has square zero. -/
theorem commutator_sq_eq_zero_pointedA0 (u v : PointedA0 k) : (u * v - v * u) ^ 2 = 0 := by
  have he0 : (u * v - v * u).e0 = 0 := by
    simp only [PointedTwelve.sub_e0, PointedTwelve.mul_e0, CyclicSix.wElem_zero, mul_zero, add_zero,
      mul_comm u.e0 v.e0, sub_self]
  rw [sq]; ext1 <;> simp [PointedTwelve.mul_e0, PointedTwelve.mul_e1, he0, CyclicSix.twistFun_zero]
/-- `PointedA1 k` admits elements whose commutator has nonzero square (`u = g`, `v = x`). -/
theorem exists_commutator_sq_ne_zero_pointedA1 :
    ∃ u v : PointedA1 k, (u * v - v * u) ^ 2 ≠ 0 := by
  refine ⟨PointedTwelve.g, PointedTwelve.x, fun h ↦ ?_⟩
  have hsq : ((PointedTwelve.g : PointedA1 k) * PointedTwelve.x) ^ 2 =
      PointedTwelve.g ^ 4 - PointedTwelve.g ^ 2 := by
    rw [sq, mul_assoc PointedTwelve.g, ← mul_assoc PointedTwelve.x, PointedTwelve.x_mul_g, inv_neg,
      inv_one, neg_one_smul, neg_mul, mul_neg, mul_assoc PointedTwelve.g PointedTwelve.x,
      ← mul_assoc PointedTwelve.g PointedTwelve.g, ← sq, ← sq, PointedTwelve.x_sq, one_smul,
      mul_sub, mul_one, ← pow_add, neg_sub]
  rw [PointedTwelve.x_mul_g, inv_neg, inv_one, neg_one_smul, sub_neg_eq_add, ← two_smul k _,
    smul_pow, hsq, PointedTwelve.g_pow_eq, PointedTwelve.g_pow_eq] at h
  have hc := congrArg (fun w : PointedA1 k ↦ w.e0.coeff 4) h
  simp only [PointedTwelve.smul_e0, PointedTwelve.sub_e0, PointedTwelve.zero_e0,
    CyclicSix.smul_coeff, CyclicSix.sub_coeff, CyclicSix.zero_coeff, CyclicSix.single_coeff,
    smul_eq_mul] at hc
  rw [ite_eq_left (by decide), ite_eq_right (by decide)] at hc; norm_num at hc
/-- `PointedA0 k` and `PointedA1 k` are not isomorphic as $k$-algebras. -/
theorem isEmpty_pointedA0_algEquiv_pointedA1 : IsEmpty (PointedA0 k ≃ₐ[k] PointedA1 k) :=
  ⟨fun e ↦ by
    obtain ⟨u, v, huv⟩ := exists_commutator_sq_ne_zero_pointedA1 (k := k)
    exact huv (by simpa using congrArg e (commutator_sq_eq_zero_pointedA0 (e.symm u) (e.symm v)))⟩
/-- Symmetric non-isomorphism `IsEmpty (PointedA1 k ≃ₐ[k] PointedA0 k)`. -/
theorem isEmpty_pointedA1_algEquiv_pointedA0 : IsEmpty (PointedA1 k ≃ₐ[k] PointedA0 k) :=
  ⟨fun e ↦ (isEmpty_pointedA0_algEquiv_pointedA1 (k := k)).false e.symm⟩
lemma exists_prim_sixth [IsAlgClosed k] : ∃ ω : k, ω ^ 2 = ω - 1 ∧ ω ^ 6 = 1 ∧ ω ≠ 0 := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C 1 : Polynomial k).degree = 2 := by
    rw [Polynomial.degree_add_C, Polynomial.degree_sub_eq_left_of_degree_lt (by simp)]; · simp
    · rw [Polynomial.degree_sub_eq_left_of_degree_lt (by simp)]; simp
  obtain ⟨ω, hω0'⟩ := IsAlgClosed.exists_aeval_eq_zero k _ (by rw [hdeg]; decide)
  simp only [map_add, map_sub, map_pow, map_one, Polynomial.aeval_X] at hω0'
  have hω : ω ^ 2 = ω - 1 := by linear_combination hω0'
  exact ⟨ω, hω, by linear_combination (ω ^ 3 - 1) * (ω + 1) * hω,
    fun h ↦ by subst h; norm_num at hω⟩
lemma vandermonde_three {ω : k} (u0 u1 u2 : k) (hω : ω ^ 2 = ω - 1) (h0 : u0 + u1 + u2 = 0)
    (h1 : u0 + ω ^ 2 * u1 + ω ^ 4 * u2 = 0) (h2 : u0 + ω ^ 4 * u1 + ω ^ 8 * u2 = 0) :
    u0 = 0 ∧ u1 = 0 ∧ u2 = 0 := by
  have h3 : (3 : k) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  have hω4 : ω ^ 4 = -ω := by linear_combination (ω ^ 2 + ω) * hω
  rw [hω, hω4] at h1
  rw [hω4, show ω ^ 8 = ω - 1 by linear_combination (ω ^ 4 - ω) * hω4 + hω] at h2
  exact ⟨mul_left_cancel₀ h3 (by linear_combination h0 + h1 + h2),
    mul_left_cancel₀ h3 (by linear_combination h0 - ω * h1 + (ω - 1) * h2 + (2 * u1 - 2 * u2) * hω),
    mul_left_cancel₀ h3 (by linear_combination h0 + (ω - 1) * h1 - ω * h2 + (2 * u2 - 2 * u1) * hω)⟩
lemma cyclicSix_eq_zero_of_eval {ω : k} (hω : ω ^ 2 = ω - 1) (hω0 : ω ≠ 0) (a : CyclicSix k)
    (he : ∀ s : k, s = 1 ∨ s = ω ∨ s = ω ^ 2 →
      a.coeff 0 + s ^ 2 * a.coeff 2 + s ^ 4 * a.coeff 4 = 0 ∧
      a.coeff 1 * s + a.coeff 3 * s ^ 3 + a.coeff 5 * s ^ 5 = 0) : a = 0 := by
  have c0 := he 1 (Or.inl rfl); have c1 := he ω (Or.inr (Or.inl rfl))
  have c2 := he (ω ^ 2) (Or.inr (Or.inr rfl))
  rcases vandermonde_three _ _ _ hω (by linear_combination c0.1) c1.1
      (by linear_combination c2.1) with ⟨e0, e2, e4⟩
  rcases vandermonde_three (a.coeff 1) (a.coeff 3) (a.coeff 5) hω (by linear_combination c0.2)
      (mul_left_cancel₀ hω0 (by linear_combination c1.2))
      (mul_left_cancel₀ (pow_ne_zero 2 hω0) (by linear_combination c2.2)) with ⟨o1, o3, o5⟩
  ext i; fin_cases i <;> assumption
omit [CharZero k] in
lemma liftLinear_invol {A : Type*} [Ring A] [Algebra k A]
    {U : A} (hU : U ^ 2 = 1) (s : k) (a : CyclicSix k) :
    CyclicSix.liftLinear (s • U) a = (a.coeff 0 + s ^ 2 * a.coeff 2 + s ^ 4 * a.coeff 4) • 1 +
        (a.coeff 1 * s + a.coeff 3 * s ^ 3 + a.coeff 5 * s ^ 5) • U := by
  have hU3 : U ^ 3 = U := by rw [pow_succ, hU, one_mul]
  have hU4 : U ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hU, one_pow]
  rw [CyclicSix.liftLinear_apply, show (∑ i : ZMod 6, a.coeff i • (s • U) ^ i.val) =
      a.coeff 0 • (s • U) ^ 0 + a.coeff 1 • (s • U) ^ 1 + a.coeff 2 • (s • U) ^ 2 +
        a.coeff 3 • (s • U) ^ 3 + a.coeff 4 • (s • U) ^ 4 + a.coeff 5 • (s • U) ^ 5 from
    Fin.sum_univ_six fun i : Fin 6 ↦ a.coeff i • (s • U) ^ i.val]
  simp only [pow_zero, pow_one, smul_pow, hU, hU3, hU4,
    show U ^ 5 = U by rw [pow_succ, hU4, one_mul], smul_smul, add_smul, mul_comm (a.coeff 2),
    mul_comm (a.coeff 4)]; abel
/-- Four-dimensional block presentation data `(U, V)` inside a $k$-algebra `B`. -/
structure FourBlock {B : Type*} [Ring B] [Algebra k B] (c s : k) (U V : B) : Prop where
  /-- Involution, anticommutation, square, and $4$-element linear independence conditions. -/
  (u_sq : U ^ 2 = 1) (uv : U * V = -(V * U)) (v_sq : V ^ 2 = (c * (1 - s ^ 2)) • 1)
  (indep : ∀ {p q r t : k}, (p • (1 : B) + q • U) + (r • (1 : B) + t • U) * V = 0 →
    p = 0 ∧ q = 0 ∧ r = 0 ∧ t = 0)
omit [CharZero k] in
lemma fourBlock_sweedler {c s : k} (hcs : c * (1 - s ^ 2) = 0) :
    FourBlock c s (SweedlerFour.g : SweedlerFour k) SweedlerFour.x :=
  ⟨by rw [sq, SweedlerFour.g_mul_g], by simp, by rw [sq, SweedlerFour.x_mul_x, hcs, zero_smul],
   fun h ↦ ⟨by simpa using congrArg SweedlerFour.c1 h, by simpa using congrArg SweedlerFour.cg h,
     by simpa using congrArg SweedlerFour.cx h, by simpa using congrArg SweedlerFour.cgx h⟩⟩
lemma fourBlock_matrix {s α : k} (hα : 1 - s ^ 2 = α * α) (hα0 : α ≠ 0) :
    FourBlock (1 : k) s (!![(1 : k), 0; 0, -1] : Matrix (Fin 2) (Fin 2) k)
      (α • !![(0 : k), 1; 1, 0]) := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    by rw [smul_pow, show (!![(0 : k), 1; 1, 0] : Matrix (Fin 2) (Fin 2) k) ^ 2 = 1 by
         ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply],
         sq, ← hα, one_mul], fun {p q r t} h ↦ ?_⟩
  have m (i j : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M i j) h
  have m00 : p + q = 0 := by simpa [Matrix.mul_apply] using m 0 0
  have m11 : p - q = 0 := by simpa [Matrix.mul_apply, sub_eq_add_neg] using m 1 1
  have m01 : (r + t) * α = 0 := by simpa [Matrix.mul_apply] using m 0 1
  have m10 : (r - t) * α = 0 := by simpa [Matrix.mul_apply, sub_eq_add_neg] using m 1 0
  have h2a : (2 : k) * α ≠ 0 := mul_ne_zero two_ne_zero hα0
  exact ⟨mul_left_cancel₀ two_ne_zero (by linear_combination m00 + m11),
    mul_left_cancel₀ two_ne_zero (by linear_combination m00 - m11),
    mul_left_cancel₀ h2a (by linear_combination m01 + m10),
    mul_left_cancel₀ h2a (by linear_combination m01 - m10)⟩
/-- Single-block $k$-algebra projection `PointedTwelve k (-1) c 1 →ₐ[k] D`. -/
def blockHom {D : Type*} [Ring D] [Algebra k D] {c s : k} [PointedTwelveParams (-1 : k) c 1]
    (hs : s ^ 6 = 1) {U' V' : D} (hb : FourBlock c s U' V') : PointedTwelve k (-1) c 1 →ₐ[k] D :=
  PointedTwelve.liftAlgHom (s • U') V'
    (by rw [smul_pow, hs, show U' ^ 6 = 1 by rw [show 6 = 2 * 3 from rfl, pow_mul, hb.u_sq,
          one_pow], one_smul])
    (by rw [neg_one_smul, smul_mul_assoc, hb.uv, mul_smul_comm, smul_neg])
    (by rw [hb.v_sq, smul_pow, hb.u_sq,
          show (1 : D) - s ^ 2 • 1 = (1 - s ^ 2) • 1 by rw [sub_smul, one_smul], smul_smul])
/-- Unified $k$-algebra block decomposition for `PointedTwelve k (-1) c 1`. -/
noncomputable def pointedMinusOneAlgEquiv {B : Type*} [Ring B] [Algebra k B]
    [Module.Finite k B] (c : k) [PointedTwelveParams (-1 : k) c 1] {ω : k} (hω : ω ^ 2 = ω - 1)
    (hω6 : ω ^ 6 = 1) (hω0 : ω ≠ 0) {U V₁ V₂ : B} (hb₁ : FourBlock c ω U V₁)
    (hb₂ : FourBlock c (ω ^ 2) U V₂) (hd : Module.finrank k B = 4) :
    PointedTwelve k (-1) c 1 ≃ₐ[k] SweedlerFour k × B × B := by
  have hb₀ : FourBlock c (1 : k) (SweedlerFour.g : SweedlerFour k) SweedlerFour.x :=
    fourBlock_sweedler (by simp)
  let fwd := (blockHom (one_pow 6) hb₀).prod ((blockHom hω6 hb₁).prod
    (blockHom (by rw [← pow_mul, mul_comm 2 6, pow_mul, hω6, one_pow]) hb₂))
  have hinj : Function.Injective fwd := by
    intro u₁ u₂ huv; suffices h0 : u₁ - u₂ = 0 from sub_eq_zero.mp h0
    have hu : fwd (u₁ - u₂) = 0 := by rw [map_sub, huv, sub_self]
    have e0 : PointedTwelve.liftLinear ((1 : k) • SweedlerFour.g) SweedlerFour.x (u₁ - u₂) = 0 :=
      congrArg Prod.fst hu
    have e1 : PointedTwelve.liftLinear (ω • U) V₁ (u₁ - u₂) = 0 := congrArg (Prod.fst ∘ Prod.snd) hu
    have e2 : PointedTwelve.liftLinear (ω ^ 2 • U) V₂ (u₁ - u₂) = 0 :=
      congrArg (Prod.snd ∘ Prod.snd) hu
    rw [PointedTwelve.liftLinear_apply, liftLinear_invol hb₀.u_sq, liftLinear_invol hb₀.u_sq] at e0
    rw [PointedTwelve.liftLinear_apply, liftLinear_invol hb₁.u_sq, liftLinear_invol hb₁.u_sq]
      at e1 e2
    have c0 := hb₀.indep e0; have c1 := hb₁.indep e1; have c2 := hb₂.indep e2; ext1
    · exact cyclicSix_eq_zero_of_eval hω hω0 _ fun s hs ↦ by
        rcases hs with rfl | rfl | rfl; exacts [⟨c0.1, c0.2.1⟩, ⟨c1.1, c1.2.1⟩, ⟨c2.1, c2.2.1⟩]
    · exact cyclicSix_eq_zero_of_eval hω hω0 _ fun s hs ↦ by
        rcases hs with rfl | rfl | rfl
        exacts [⟨c0.2.2.1, c0.2.2.2⟩, ⟨c1.2.2.1, c1.2.2.2⟩, ⟨c2.2.2.1, c2.2.2.2⟩]
  exact AlgEquiv.ofBijective fwd ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod, SweedlerFour.finrank_eq_four, hd])).mp
    (show Function.Injective fwd.toLinearMap from hinj)⟩
/-- Block decomposition $\mathcal{A}_0 \simeq_k H_4(k) \times H_4(k) \times H_4(k)$. -/
noncomputable def pointedA0AlgEquiv [IsAlgClosed k] :
    PointedA0 k ≃ₐ[k] SweedlerFour k × SweedlerFour k × SweedlerFour k := by
  obtain ⟨hω, hω6, hω0⟩ := (exists_prim_sixth (k := k)).choose_spec
  exact pointedMinusOneAlgEquiv 0 hω hω6 hω0 (fourBlock_sweedler (zero_mul _))
    (fourBlock_sweedler (zero_mul _)) SweedlerFour.finrank_eq_four
/-- Block decomposition $\mathcal{A}_1 \simeq_k H_4(k) \times M_2(k) \times M_2(k)$. -/
noncomputable def pointedA1AlgEquiv [IsAlgClosed k] :
    PointedA1 k ≃ₐ[k] SweedlerFour k × Matrix (Fin 2) (Fin 2) k × Matrix (Fin 2) (Fin 2) k := by
  let ω := (exists_prim_sixth (k := k)).choose
  obtain ⟨hω, hω6, hω0⟩ : ω ^ 2 = ω - 1 ∧ ω ^ 6 = 1 ∧ ω ≠ 0 :=
    (exists_prim_sixth (k := k)).choose_spec
  have h3 : (3 : k) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  have hα₁ := (IsAlgClosed.isSquare (1 - ω ^ 2)).choose_spec
  have hα₂ := (IsAlgClosed.isSquare (1 - (ω ^ 2) ^ 2)).choose_spec
  exact pointedMinusOneAlgEquiv 1 hω hω6 hω0
    (fourBlock_matrix hα₁ fun h0 ↦ h3 (by
      rw [h0, mul_zero] at hα₁; linear_combination (ω + 2) * hω + (ω + 1) * hα₁))
    (fourBlock_matrix hα₂ fun h0 ↦ h3 (by
      rw [h0, mul_zero] at hα₂
      linear_combination (-ω ^ 3 + ω ^ 2 + 2 * ω + 1) * hω - (ω - 2) * hα₂))
    (by simp [Module.finrank_matrix])
end Specializations
end Papers.arxiv_2201_10710
