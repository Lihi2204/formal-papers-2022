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

public import PaperLib.Algebra.HopfAlgebra.Maschke
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Eight-Dimensional Masuoka–Kac Semisimple Hopf Algebra $K_8$

Formalization of the $8$-dimensional semisimple Masuoka–Kac Hopf algebra $K_8$ (`KacEight k`) over
a field $k$ with $(2 : k) \neq 0$, following Section 4 of Wang, Liu, and Li (`arXiv:2201.10710v1`,
`main.tex` lines 454–465): explicit $8$-element basis, defining relations, universal algebra lift,
`Bialgebra` and `HopfAlgebra` instances, idempotent integral, and `IsSemisimpleRing (KacEight k)`.
-/

@[expose] public section

open scoped TensorProduct
namespace Papers.arxiv_2201_10710
open Coalgebra Bialgebra HopfAlgebra

/-- Commutative $4$-dimensional Klein-four subalgebra $k[x_0, y_0] / (x_0^2 - 1, y_0^2 - 1)$
underlying the even $\mathbb{Z}/2\mathbb{Z}$-graded piece of `KacEight k`. -/
@[ext]
structure KacEightEven (k : Type*) where
  /-- Coordinate of $1$. -/
  c1 : k
  /-- Coordinate of $x$. -/
  cx : k
  /-- Coordinate of $y$. -/
  cy : k
  /-- Coordinate of $x y$. -/
  cxy : k

namespace KacEightEven
section SMul
variable {k S : Type*} [SMul S k]
instance instSMul : SMul S (KacEightEven k) := ⟨fun s u ↦ ⟨s • u.c1, s • u.cx, s • u.cy, s • u.cxy⟩⟩
@[simp] theorem smul_c1 (s : S) (u : KacEightEven k) : (s • u).c1 = s • u.c1 := rfl
@[simp] theorem smul_cx (s : S) (u : KacEightEven k) : (s • u).cx = s • u.cx := rfl
@[simp] theorem smul_cy (s : S) (u : KacEightEven k) : (s • u).cy = s • u.cy := rfl
@[simp] theorem smul_cxy (s : S) (u : KacEightEven k) : (s • u).cxy = s • u.cxy := rfl
end SMul

section CommAlgebra
variable {k : Type*} [CommRing k]
instance instZero : Zero (KacEightEven k) := ⟨⟨0, 0, 0, 0⟩⟩
instance instOne : One (KacEightEven k) := ⟨⟨1, 0, 0, 0⟩⟩
instance instAdd : Add (KacEightEven k) :=
  ⟨fun u v ↦ ⟨u.c1 + v.c1, u.cx + v.cx, u.cy + v.cy, u.cxy + v.cxy⟩⟩
instance instNeg : Neg (KacEightEven k) := ⟨fun u ↦ ⟨-u.c1, -u.cx, -u.cy, -u.cxy⟩⟩
instance instSub : Sub (KacEightEven k) :=
  ⟨fun u v ↦ ⟨u.c1 - v.c1, u.cx - v.cx, u.cy - v.cy, u.cxy - v.cxy⟩⟩
instance instMul : Mul (KacEightEven k) where
  mul u v :=
    ⟨u.c1 * v.c1 + u.cx * v.cx + u.cy * v.cy + u.cxy * v.cxy,
     u.c1 * v.cx + u.cx * v.c1 + u.cy * v.cxy + u.cxy * v.cy,
     u.c1 * v.cy + u.cy * v.c1 + u.cx * v.cxy + u.cxy * v.cx,
     u.c1 * v.cxy + u.cxy * v.c1 + u.cx * v.cy + u.cy * v.cx⟩
@[simp] theorem zero_c1 : (0 : KacEightEven k).c1 = 0 := rfl
@[simp] theorem zero_cx : (0 : KacEightEven k).cx = 0 := rfl
@[simp] theorem zero_cy : (0 : KacEightEven k).cy = 0 := rfl
@[simp] theorem zero_cxy : (0 : KacEightEven k).cxy = 0 := rfl
@[simp] theorem one_c1 : (1 : KacEightEven k).c1 = 1 := rfl
@[simp] theorem one_cx : (1 : KacEightEven k).cx = 0 := rfl
@[simp] theorem one_cy : (1 : KacEightEven k).cy = 0 := rfl
@[simp] theorem one_cxy : (1 : KacEightEven k).cxy = 0 := rfl
@[simp] theorem add_c1 (u v : KacEightEven k) : (u + v).c1 = u.c1 + v.c1 := rfl
@[simp] theorem add_cx (u v : KacEightEven k) : (u + v).cx = u.cx + v.cx := rfl
@[simp] theorem add_cy (u v : KacEightEven k) : (u + v).cy = u.cy + v.cy := rfl
@[simp] theorem add_cxy (u v : KacEightEven k) : (u + v).cxy = u.cxy + v.cxy := rfl
@[simp] theorem sub_c1 (u v : KacEightEven k) : (u - v).c1 = u.c1 - v.c1 := rfl
@[simp] theorem sub_cx (u v : KacEightEven k) : (u - v).cx = u.cx - v.cx := rfl
@[simp] theorem sub_cy (u v : KacEightEven k) : (u - v).cy = u.cy - v.cy := rfl
@[simp] theorem sub_cxy (u v : KacEightEven k) : (u - v).cxy = u.cxy - v.cxy := rfl
@[simp] theorem neg_c1 (u : KacEightEven k) : (-u).c1 = -u.c1 := rfl
@[simp] theorem neg_cx (u : KacEightEven k) : (-u).cx = -u.cx := rfl
@[simp] theorem neg_cy (u : KacEightEven k) : (-u).cy = -u.cy := rfl
@[simp] theorem neg_cxy (u : KacEightEven k) : (-u).cxy = -u.cxy := rfl
@[simp] theorem mul_c1 (u v : KacEightEven k) :
    (u * v).c1 = u.c1 * v.c1 + u.cx * v.cx + u.cy * v.cy + u.cxy * v.cxy := rfl
@[simp] theorem mul_cx (u v : KacEightEven k) :
    (u * v).cx = u.c1 * v.cx + u.cx * v.c1 + u.cy * v.cxy + u.cxy * v.cy := rfl
@[simp] theorem mul_cy (u v : KacEightEven k) :
    (u * v).cy = u.c1 * v.cy + u.cy * v.c1 + u.cx * v.cxy + u.cxy * v.cx := rfl
@[simp] theorem mul_cxy (u v : KacEightEven k) :
    (u * v).cxy = u.c1 * v.cxy + u.cxy * v.c1 + u.cx * v.cy + u.cy * v.cx := rfl
instance instAddCommGroup : AddCommGroup (KacEightEven k) where
  add_assoc _ _ _ := (by ext <;> exact add_assoc _ _ _)
  add_comm _ _ := (by ext <;> exact add_comm _ _)
  zero_add _ := (by ext <;> exact zero_add _); add_zero _ := (by ext <;> exact add_zero _)
  neg_add_cancel _ := (by ext <;> exact neg_add_cancel _)
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul n u := n • u; nsmul_zero _ := (by ext <;> exact zero_smul ℕ _)
  nsmul_succ n _ := by ext <;> exact succ_nsmul _ n
  zsmul z u := z • u; zsmul_zero' _ := (by ext <;> exact zero_smul ℤ _)
  zsmul_succ' n _ := (by ext <;> exact SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
instance instCommRing : CommRing (KacEightEven k) :=
  { instAddCommGroup with
    left_distrib _ _ _ := by ext <;> simp only [mul_c1, mul_cx, mul_cy, mul_cxy, add_c1, add_cx,
      add_cy, add_cxy] <;> ring
    right_distrib _ _ _ := by ext <;> simp only [mul_c1, mul_cx, mul_cy, mul_cxy, add_c1, add_cx,
      add_cy, add_cxy] <;> ring
    zero_mul _ := by ext <;> simp, mul_zero _ := by ext <;> simp
    mul_assoc _ _ _ := by ext <;> simp only [mul_c1, mul_cx, mul_cy, mul_cxy] <;> ring
    one_mul _ := by ext <;> simp, mul_one _ := by ext <;> simp
    mul_comm _ _ := by ext <;> simp only [mul_c1, mul_cx, mul_cy, mul_cxy] <;> ring }
instance instModule : Module k (KacEightEven k) where
  one_smul _ := (by ext <;> exact one_smul k _); mul_smul _ _ _ := (by ext <;> exact mul_smul _ _ _)
  smul_zero _ := (by ext <;> exact smul_zero _); smul_add _ _ _ := (by ext <;> exact smul_add _ _ _)
  add_smul _ _ _ := (by ext <;> exact add_smul _ _ _); zero_smul _ := by ext <;> exact zero_smul k _
instance instAlgebra : Algebra k (KacEightEven k) :=
  Algebra.ofModule (fun _ _ _ ↦ by ext <;> simp [smul_eq_mul] <;> ring)
    (fun _ _ _ ↦ by ext <;> simp [smul_eq_mul] <;> ring)
/-- Involutive $k$-algebra automorphism swapping $x \leftrightarrow y$ on `KacEightEven k`. -/
def swap : KacEightEven k →ₐ[k] KacEightEven k where
  toFun u := ⟨u.c1, u.cy, u.cx, u.cxy⟩
  map_one' := rfl; map_zero' := rfl; map_add' _ _ := rfl
  map_mul' _ _ := by ext <;> simp only [mul_c1, mul_cx, mul_cy, mul_cxy] <;> ring
  commutes' _ := by rw [Algebra.algebraMap_eq_smul_one]; ext <;> simp
@[simp] theorem swap_c1 (u : KacEightEven k) : (swap u).c1 = u.c1 := rfl
@[simp] theorem swap_cx (u : KacEightEven k) : (swap u).cx = u.cy := rfl
@[simp] theorem swap_cy (u : KacEightEven k) : (swap u).cy = u.cx := rfl
@[simp] theorem swap_cxy (u : KacEightEven k) : (swap u).cxy = u.cxy := rfl
@[simp] theorem swap_swap (u : KacEightEven k) : swap (swap u) = u := rfl
/-- Underlying $k$-linear map of `KacEightEven.liftAlgHom`. -/
def liftLinear {A : Type*} [Ring A] [Algebra k A] (ux uy : A) : KacEightEven k →ₗ[k] A where
  toFun u := u.c1 • 1 + u.cx • ux + u.cy • uy + u.cxy • (ux * uy)
  map_add' _ _ := by simp only [add_c1, add_cx, add_cy, add_cxy, add_smul]; abel
  map_smul' _ _ := by
    simp only [smul_c1, smul_cx, smul_cy, smul_cxy, smul_eq_mul, mul_smul, RingHom.id_apply,
      smul_add]
/-- Universal $k$-algebra lift out of `KacEightEven k` to any pair of commuting involutions. -/
def liftAlgHom {A : Type*} [Ring A] [Algebra k A] (ux uy : A)
    (hx2 : ux ^ 2 = 1) (hy2 : uy ^ 2 = 1) (hxy : ux * uy = uy * ux) : KacEightEven k →ₐ[k] A :=
  AlgHom.ofLinearMap (liftLinear ux uy) (by simp [liftLinear]) fun u v ↦ by
    have hux : ux * ux = 1 := by simpa [sq] using hx2
    have huy : uy * uy = 1 := by simpa [sq] using hy2
    have hux_xy : ux * (ux * uy) = uy := by rw [← mul_assoc, hux, one_mul]
    have huy_xy : uy * (ux * uy) = ux := by rw [← mul_assoc, ← hxy, mul_assoc, huy, mul_one]
    have hxy_ux : (ux * uy) * ux = uy := by rw [mul_assoc, ← hxy, ← mul_assoc, hux, one_mul]
    have hxy_uy : (ux * uy) * uy = ux := by rw [mul_assoc, huy, mul_one]
    have hxy_xy : (ux * uy) * (ux * uy) = 1 := by rw [← mul_assoc, hxy_ux, huy]
    dsimp [liftLinear]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, add_smul,
      mul_one, one_mul, hux, huy, hux_xy, huy_xy, hxy_ux, hxy_uy, hxy_xy, ← hxy, mul_comm v.c1,
      mul_comm v.cx, mul_comm v.cy, mul_comm v.cxy]
    abel
end CommAlgebra
/-- The element $w_0 = \frac{1}{2}(1 + x + y - x y) \in \mathrm{KacEightEven}\,k$. -/
def wElem {k : Type*} [Field k] : KacEightEven k := ⟨(2 : k)⁻¹, (2 : k)⁻¹, (2 : k)⁻¹, -(2 : k)⁻¹⟩
@[simp] theorem wElem_c1 {k : Type*} [Field k] : (wElem : KacEightEven k).c1 = (2 : k)⁻¹ := rfl
@[simp] theorem wElem_cx {k : Type*} [Field k] : (wElem : KacEightEven k).cx = (2 : k)⁻¹ := rfl
@[simp] theorem wElem_cy {k : Type*} [Field k] : (wElem : KacEightEven k).cy = (2 : k)⁻¹ := rfl
@[simp] theorem wElem_cxy {k : Type*} [Field k] : (wElem : KacEightEven k).cxy = -(2 : k)⁻¹ := rfl
@[simp] theorem swap_wElem {k : Type*} [Field k] : swap (wElem : KacEightEven k) = wElem := rfl
end KacEightEven

/-- The $8$-dimensional Masuoka–Kac semisimple Hopf algebra $K_8$ over $k$, represented as
`e0 + e1 * z` with `e0 e1 : KacEightEven k`. -/
@[ext]
structure KacEight (k : Type*) where
  /-- Even $\mathbb{Z}/2\mathbb{Z}$-graded coordinate (`1, x, y, x * y`). -/
  e0 : KacEightEven k
  /-- Odd $\mathbb{Z}/2\mathbb{Z}$-graded coordinate (`z, x * z, y * z, x * y * z`). -/
  e1 : KacEightEven k

namespace KacEight
section SMul
variable {k S : Type*} [SMul S k]
instance instSMul : SMul S (KacEight k) := ⟨fun s u ↦ ⟨s • u.e0, s • u.e1⟩⟩
@[simp] theorem smul_e0 (s : S) (u : KacEight k) : (s • u).e0 = s • u.e0 := rfl
@[simp] theorem smul_e1 (s : S) (u : KacEight k) : (s • u).e1 = s • u.e1 := rfl
end SMul

section AlgebraAndBasis
variable {k : Type*} [Field k]
instance instZero : Zero (KacEight k) := ⟨⟨0, 0⟩⟩
instance instOne : One (KacEight k) := ⟨⟨1, 0⟩⟩
instance instAdd : Add (KacEight k) := ⟨fun u v ↦ ⟨u.e0 + v.e0, u.e1 + v.e1⟩⟩
instance instNeg : Neg (KacEight k) := ⟨fun u ↦ ⟨-u.e0, -u.e1⟩⟩
instance instSub : Sub (KacEight k) := ⟨fun u v ↦ ⟨u.e0 - v.e0, u.e1 - v.e1⟩⟩
instance instMul : Mul (KacEight k) where
  mul u v := ⟨u.e0 * v.e0 + u.e1 * KacEightEven.swap v.e1 * KacEightEven.wElem,
              u.e0 * v.e1 + u.e1 * KacEightEven.swap v.e0⟩
@[simp] theorem zero_e0 : (0 : KacEight k).e0 = 0 := rfl
@[simp] theorem zero_e1 : (0 : KacEight k).e1 = 0 := rfl
@[simp] theorem one_e0 : (1 : KacEight k).e0 = 1 := rfl
@[simp] theorem one_e1 : (1 : KacEight k).e1 = 0 := rfl
@[simp] theorem add_e0 (u v : KacEight k) : (u + v).e0 = u.e0 + v.e0 := rfl
@[simp] theorem add_e1 (u v : KacEight k) : (u + v).e1 = u.e1 + v.e1 := rfl
@[simp] theorem sub_e0 (u v : KacEight k) : (u - v).e0 = u.e0 - v.e0 := rfl
@[simp] theorem sub_e1 (u v : KacEight k) : (u - v).e1 = u.e1 - v.e1 := rfl
@[simp] theorem mul_e0 (u v : KacEight k) :
    (u * v).e0 = u.e0 * v.e0 + u.e1 * KacEightEven.swap v.e1 * KacEightEven.wElem := rfl
@[simp] theorem mul_e1 (u v : KacEight k) :
    (u * v).e1 = u.e0 * v.e1 + u.e1 * KacEightEven.swap v.e0 := rfl
instance instAddCommGroup : AddCommGroup (KacEight k) where
  add_assoc _ _ _ := (by ext <;> exact add_assoc _ _ _)
  add_comm _ _ := (by ext <;> exact add_comm _ _)
  zero_add _ := (by ext <;> exact zero_add _); add_zero _ := (by ext <;> exact add_zero _)
  neg_add_cancel _ := (by ext <;> exact neg_add_cancel _)
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul n u := n • u; nsmul_zero _ := (by ext <;> exact zero_smul ℕ _)
  nsmul_succ n _ := by ext <;> exact succ_nsmul _ n
  zsmul z u := z • u; zsmul_zero' _ := (by ext <;> exact zero_smul ℤ _)
  zsmul_succ' n _ := (by ext <;> exact SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
instance instRing : Ring (KacEight k) :=
  { instAddCommGroup with
    left_distrib _ _ _ := by ext1 <;> simp only [mul_e0, mul_e1, add_e0, add_e1, map_add] <;> ring
    right_distrib _ _ _ := by ext1 <;> simp only [mul_e0, mul_e1, add_e0, add_e1] <;> ring
    zero_mul _ := by ext1 <;> simp, mul_zero _ := by ext1 <;> simp
    mul_assoc _ _ _ := by
      ext1 <;> simp only [mul_e0, mul_e1, map_add, map_mul, KacEightEven.swap_swap,
        KacEightEven.swap_wElem] <;> ring
    one_mul _ := by ext1 <;> simp, mul_one _ := by ext1 <;> simp }
instance instModule : Module k (KacEight k) where
  one_smul _ := (by ext <;> exact one_smul k _); mul_smul _ _ _ := (by ext <;> exact mul_smul _ _ _)
  smul_zero _ := (by ext <;> exact smul_zero _); smul_add _ _ _ := (by ext <;> exact smul_add _ _ _)
  add_smul _ _ _ := (by ext <;> exact add_smul _ _ _); zero_smul _ := by ext <;> exact zero_smul k _
instance instAlgebra : Algebra k (KacEight k) :=
  Algebra.ofModule
    (fun _ _ _ ↦ by ext1 <;> simp only [mul_e0, mul_e1, smul_e0, smul_e1, smul_add, smul_mul_assoc])
    (fun _ _ _ ↦ by
      ext1 <;> simp only [mul_e0, mul_e1, smul_e0, smul_e1, map_smul, smul_add, mul_smul_comm,
        smul_mul_assoc])
instance instNontrivial : Nontrivial (KacEight k) :=
  ⟨⟨1, 0, fun h ↦ one_ne_zero (congrArg (fun u ↦ u.e0.c1) h)⟩⟩
/-- Canonical $k$-algebra inclusion of the even Klein-four subalgebra into `KacEight k`. -/
def inlEven : KacEightEven k →ₐ[k] KacEight k where
  toFun a := ⟨a, 0⟩; map_one' := rfl; map_zero' := rfl
  map_mul' _ _ := (by ext1 <;> simp); map_add' _ _ := (by ext1 <;> simp)
  commutes' _ := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; ext <;> simp
/-- Group-like generator $x \in K_8$. -/
def x : KacEight k := ⟨⟨0, 1, 0, 0⟩, 0⟩
/-- Group-like generator $y \in K_8$. -/
def y : KacEight k := ⟨⟨0, 0, 1, 0⟩, 0⟩
/-- Non-group-like generator $z \in K_8$. -/
def z : KacEight k := ⟨0, 1⟩
@[simp] theorem x_e0 : (x : KacEight k).e0 = ⟨0, 1, 0, 0⟩ := rfl
@[simp] theorem x_e1 : (x : KacEight k).e1 = 0 := rfl
@[simp] theorem y_e0 : (y : KacEight k).e0 = ⟨0, 0, 1, 0⟩ := rfl
@[simp] theorem y_e1 : (y : KacEight k).e1 = 0 := rfl
@[simp] theorem z_e0 : (z : KacEight k).e0 = 0 := rfl
@[simp] theorem z_e1 : (z : KacEight k).e1 = 1 := rfl
/-- Normalized idempotent integral $\Lambda = \frac{1}{8}(1+x+y+xy)(1+z)$ of `KacEight k`. -/
def idempotentIntegral : KacEight k :=
  (8 : k)⁻¹ • ((1 + x + y + x * y) + (1 + x + y + x * y) * z)
theorem idempotentIntegral_def : (idempotentIntegral : KacEight k) =
    (8 : k)⁻¹ • ((1 + x + y + x * y) + (1 + x + y + x * y) * z) := rfl
private lemma idempotentIntegral_coords : (idempotentIntegral : KacEight k) =
    ⟨⟨(8 : k)⁻¹, (8 : k)⁻¹, (8 : k)⁻¹, (8 : k)⁻¹⟩,
     ⟨(8 : k)⁻¹, (8 : k)⁻¹, (8 : k)⁻¹, (8 : k)⁻¹⟩⟩ := by
  ext <;> simp [idempotentIntegral, smul_eq_mul]
@[simp] theorem x_mul_x : (x : KacEight k) * x = 1 := by ext <;> simp
/-- Defining relation $x^2 = 1$ in $K_8$. -/
@[simp] theorem x_sq : (x : KacEight k) ^ 2 = 1 := by rw [sq, x_mul_x]
@[simp] theorem y_mul_y : (y : KacEight k) * y = 1 := by ext <;> simp
/-- Defining relation $y^2 = 1$ in $K_8$. -/
@[simp] theorem y_sq : (y : KacEight k) ^ 2 = 1 := by rw [sq, y_mul_y]
/-- Defining commutation relation $x y = y x$ in $K_8$. -/
theorem x_mul_y : (x : KacEight k) * y = y * x := by ext <;> simp
@[simp] theorem y_mul_x : (y : KacEight k) * x = x * y := x_mul_y.symm
/-- Defining skew-commutation relation $x z = z y$ in $K_8$. -/
theorem x_mul_z : (x : KacEight k) * z = z * y := by ext <;> simp
/-- Defining skew-commutation relation $y z = z x$ in $K_8$. -/
theorem y_mul_z : (y : KacEight k) * z = z * x := by ext <;> simp
@[simp] theorem z_mul_x : (z : KacEight k) * x = y * z := y_mul_z.symm
@[simp] theorem z_mul_y : (z : KacEight k) * y = x * z := x_mul_z.symm
theorem z_mul_z : (z : KacEight k) * z = (2 : k)⁻¹ • (1 + x + y - x * y) := by ext <;> simp
/-- Defining relation $z^2 = \frac{1}{2}(1 + x + y - x y)$ in $K_8$. -/
theorem z_sq : (z : KacEight k) ^ 2 = (2 : k)⁻¹ • (1 + x + y - x * y) := by rw [sq, z_mul_z]
/-- Coordinate $k$-linear equivalence `KacEight k ≃ₗ[k] (Fin 8 → k)`. -/
def finEquiv : KacEight k ≃ₗ[k] (Fin 8 → k) where
  toFun u i := match i with
    | 0 => u.e0.c1 | 1 => u.e0.cx | 2 => u.e0.cy | 3 => u.e0.cxy
    | 4 => u.e1.c1 | 5 => u.e1.cx | 6 => u.e1.cy | 7 => u.e1.cxy
  invFun f := ⟨⟨f 0, f 1, f 2, f 3⟩, ⟨f 4, f 5, f 6, f 7⟩⟩
  map_add' _ _ := (by ext i; fin_cases i <;> rfl); map_smul' _ _ := (by ext i; fin_cases i <;> rfl)
  left_inv _ := rfl; right_inv f := by ext i; fin_cases i <;> rfl
/-- Ordered $8$-element $k$-basis `{1, x, y, x * y, z, x * z, y * z, x * y * z}` of `KacEight k`. -/
noncomputable def basis : Module.Basis (Fin 8) k (KacEight k) :=
  Module.Basis.ofRepr (finEquiv.trans (Finsupp.linearEquivFunOnFinite k k (Fin 8)).symm)
@[simp] theorem basis_zero : basis (k := k) 0 = 1 := by ext <;> simp [basis, finEquiv]
@[simp] theorem basis_one : basis (k := k) 1 = x := by ext <;> simp [basis, finEquiv]
@[simp] theorem basis_two : basis (k := k) 2 = y := by ext <;> simp [basis, finEquiv]
@[simp] theorem basis_three : basis (k := k) 3 = x * y := by ext <;> simp [basis, finEquiv]
@[simp] theorem basis_four : basis (k := k) 4 = z := by ext <;> simp [basis, finEquiv]
@[simp] theorem basis_five : basis (k := k) 5 = x * z := by ext <;> simp [basis, finEquiv]
@[simp] theorem basis_six : basis (k := k) 6 = y * z := by ext <;> simp [basis, finEquiv]
@[simp] theorem basis_seven : basis (k := k) 7 = x * y * z := by ext <;> simp [basis, finEquiv]
/-- Every element of `KacEight k` decomposes uniquely in `{1, x, y, x*y, z, x*z, y*z, x*y*z}`. -/
theorem basis_decomp (u : KacEight k) :
    u.e0.c1 • (1 : KacEight k) + u.e0.cx • x + u.e0.cy • y + u.e0.cxy • (x * y) +
      u.e1.c1 • z + u.e1.cx • (x * z) + u.e1.cy • (y * z) + u.e1.cxy • (x * y * z) = u := by
  ext <;> simp
instance instFiniteDimensional : FiniteDimensional k (KacEight k) :=
  Module.Finite.of_basis (basis (k := k))
/-- The Masuoka–Kac Hopf algebra $K_8$ has dimension $8$ over $k$. -/
@[simp] theorem finrank_eq : Module.finrank k (KacEight k) = 8 := by
  rw [Module.finrank_eq_card_basis (basis (k := k)), Fintype.card_fin]
/-- Underlying $k$-linear map of `KacEight.liftAlgHom`. -/
def liftLinear {A : Type*} [Ring A] [Algebra k A] (ux uy uz : A) : KacEight k →ₗ[k] A where
  toFun u := KacEightEven.liftLinear ux uy u.e0 + KacEightEven.liftLinear ux uy u.e1 * uz
  map_add' _ _ := by simp only [add_e0, add_e1, map_add, add_mul]; abel
  map_smul' _ _ := by simp only [smul_e0, smul_e1, map_smul, smul_add, smul_mul_assoc]; rfl
/-- Universal $k$-algebra homomorphism out of `KacEight k` to any triple `(ux, uy, uz)` in a
$k$-algebra $A$ satisfying the defining relations of $K_8$. -/
def liftAlgHom {A : Type*} [Ring A] [Algebra k A] (ux uy uz : A)
    (hx2 : ux ^ 2 = 1) (hy2 : uy ^ 2 = 1) (hxy : ux * uy = uy * ux)
    (hxz : ux * uz = uz * uy) (hyz : uy * uz = uz * ux)
    (hz2 : uz ^ 2 = (2 : k)⁻¹ • (1 + ux + uy - ux * uy)) : KacEight k →ₐ[k] A :=
  AlgHom.ofLinearMap (liftLinear ux uy uz) (by simp [liftLinear, KacEightEven.liftLinear])
    fun u v ↦ by
      let φ₀ := KacEightEven.liftAlgHom (k := k) ux uy hx2 hy2 hxy
      have hswap (a : KacEightEven k) : uz * φ₀ a = φ₀ (KacEightEven.swap a) * uz := by
        have huz_xy : uz * (ux * uy) = ux * uy * uz := by
          rw [← mul_assoc, ← hyz, mul_assoc, ← hxz, ← mul_assoc, hxy]
        change uz * KacEightEven.liftLinear ux uy a =
          KacEightEven.liftLinear ux uy (KacEightEven.swap a) * uz
        dsimp [KacEightEven.liftLinear, KacEightEven.swap]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
          ← hyz, ← hxz, huz_xy]
        abel
      have hw : φ₀ KacEightEven.wElem = uz ^ 2 := by
        rw [hz2]; change KacEightEven.liftLinear ux uy KacEightEven.wElem = _
        dsimp [KacEightEven.liftLinear, KacEightEven.wElem]
        simp [smul_add, neg_smul, sub_eq_add_neg, add_assoc]
      change φ₀ (u * v).e0 + φ₀ (u * v).e1 * uz =
        (φ₀ u.e0 + φ₀ u.e1 * uz) * (φ₀ v.e0 + φ₀ v.e1 * uz)
      simp only [mul_e0, mul_e1, map_add, map_mul, add_mul, mul_add]
      have h1 : φ₀ u.e1 * uz * φ₀ v.e0 = φ₀ u.e1 * φ₀ (KacEightEven.swap v.e0) * uz := by
        rw [mul_assoc (φ₀ u.e1), hswap, mul_assoc]
      have h2 : φ₀ u.e1 * uz * (φ₀ v.e1 * uz) =
          φ₀ u.e1 * φ₀ (KacEightEven.swap v.e1) * φ₀ KacEightEven.wElem := by
        rw [mul_assoc (φ₀ u.e1), ← mul_assoc uz, hswap, mul_assoc (φ₀ _), ← sq, hw, ← mul_assoc]
      rw [h1, h2, mul_assoc (φ₀ u.e0)]; abel
section LiftSimp
variable {A : Type*} [Ring A] [Algebra k A] (ux uy uz : A)
  (hx2 : ux ^ 2 = 1) (hy2 : uy ^ 2 = 1) (hxy : ux * uy = uy * ux)
  (hxz : ux * uz = uz * uy) (hyz : uy * uz = uz * ux)
  (hz2 : uz ^ 2 = (2 : k)⁻¹ • (1 + ux + uy - ux * uy))
@[simp] theorem liftAlgHom_x :
    liftAlgHom ux uy uz hx2 hy2 hxy hxz hyz hz2 (x : KacEight k) = ux :=
  by change liftLinear ux uy uz x = ux; simp [liftLinear, KacEightEven.liftLinear]
@[simp] theorem liftAlgHom_y :
    liftAlgHom ux uy uz hx2 hy2 hxy hxz hyz hz2 (y : KacEight k) = uy :=
  by change liftLinear ux uy uz y = uy; simp [liftLinear, KacEightEven.liftLinear]
@[simp] theorem liftAlgHom_z :
    liftAlgHom ux uy uz hx2 hy2 hxy hxz hyz hz2 (z : KacEight k) = uz :=
  by change liftLinear ux uy uz z = uz; simp [liftLinear, KacEightEven.liftLinear]
end LiftSimp
/-- Two $k$-algebra homomorphisms out of `KacEight k` coincide iff they agree on `x`, `y`, `z`. -/
@[ext]
theorem algHom_ext {A : Type*} [Ring A] [Algebra k A] {f₁ f₂ : KacEight k →ₐ[k] A}
    (hx : f₁ x = f₂ x) (hy : f₁ y = f₂ y) (hz : f₁ z = f₂ z) : f₁ = f₂ := by
  ext u; rw [← basis_decomp u]; simp only [map_add, map_smul, map_one, map_mul, hx, hy, hz]
/-- Underlying $k$-linear antipode map on `KacEight k` (`S(e0 + e1 z) = e0 + swap(e1) z`). -/
def antipodeLinear : KacEight k →ₗ[k] KacEight k where
  toFun u := ⟨u.e0, KacEightEven.swap u.e1⟩
  map_add' _ _ := (by ext1 <;> simp); map_smul' _ _ := by ext1 <;> simp
private lemma antipodeLinear_mul (a b : KacEight k) :
    antipodeLinear (a * b) = antipodeLinear b * antipodeLinear a := by
  ext1 <;> simp only [antipodeLinear, LinearMap.coe_mk, AddHom.coe_mk, mul_e0, mul_e1, map_add,
    map_mul, KacEightEven.swap_swap] <;> ring
@[simp] theorem antipodeLinear_one : antipodeLinear (1 : KacEight k) = 1 := rfl
@[simp] theorem antipodeLinear_x : antipodeLinear (x : KacEight k) = x := rfl
@[simp] theorem antipodeLinear_y : antipodeLinear (y : KacEight k) = y := rfl
@[simp] theorem antipodeLinear_z : antipodeLinear (z : KacEight k) = z := rfl
end AlgebraAndBasis

section HopfStructureAndIntegral
private def phi (k : Type*) [Field k] {R : Type*} [Ring R] [Algebra k R] (a b : R) : R :=
  (2 : k)⁻¹ • (1 + a + b - a * b)
private lemma map_phi {k R S : Type*} [Field k] [Ring R] [Algebra k R] [Ring S] [Algebra k S]
    (f : R →ₐ[k] S) (a b : R) : f (phi k a b) = phi k (f a) (f b) := by simp [phi]
private lemma phi_mul_phi {k R : Type*} [Field k] [NeZero (2 : k)] [CommRing R] [Algebra k R]
    {a : R} (ha : a ^ 2 = 1) (b c : R) : phi k a b * phi k a c = phi k a (b * c) := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  have hpoly : (1 + a + b - a * b) * (1 + a + c - a * c) =
      (2 : k) • (1 + a + b * c - a * (b * c)) := by
    rw [Algebra.smul_def, map_ofNat]; linear_combination (1 - b) * (1 - c) * ha
  dsimp [phi]; rw [smul_mul_smul_comm, hpoly, smul_smul]; congr 1; field_simp
private lemma phi_uz_sq {k R : Type*} [Field k] [NeZero (2 : k)] [CommRing R] [Algebra k R]
    {x₁ y₁ x₂ y₂ : R} (hx₁ : x₁ ^ 2 = 1) (hy₁ : y₁ ^ 2 = 1)
    (hx₂ : x₂ ^ 2 = 1) (hy₂ : y₂ ^ 2 = 1) :
    phi k x₂ y₁ * phi k y₂ x₁ * phi k x₁ y₁ * phi k x₂ y₂ = phi k (x₁ * x₂) (y₁ * y₂) := by
  have hsym (u v : R) : phi k u v = phi k v u := by dsimp [phi]; congr 1; ring
  have hy12 : (y₁ * y₂) ^ 2 = 1 := by linear_combination y₂ ^ 2 * hy₁ + hy₂
  calc phi k x₂ y₁ * phi k y₂ x₁ * phi k x₁ y₁ * phi k x₂ y₂
      = (phi k x₁ y₂ * phi k x₁ y₁) * (phi k x₂ y₁ * phi k x₂ y₂) := by rw [hsym y₂ x₁]; ring
    _ = phi k (x₁ * x₂) (y₁ * y₂) := by
        rw [phi_mul_phi hx₁, phi_mul_phi hx₂, mul_comm y₂ y₁, hsym x₁, hsym x₂,
          phi_mul_phi hy12, hsym]
private lemma phi_coassoc {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    {a c d : R} (ha : a ^ 2 = 1) (hd : d ^ 2 = 1) (b : R) :
    phi k d (a * b) * phi k c a = phi k (c * d) a * phi k d b := by
  dsimp [phi]; rw [smul_mul_smul_comm, smul_mul_smul_comm]; congr 1
  linear_combination (b * c * d - b * c - b * d + b) * ha + (-a * b * c + a * c + b * c - c) * hd
private def ex {k : Type*} [Field k] : KacEightEven k := ⟨0, 1, 0, 0⟩
private def ey {k : Type*} [Field k] : KacEightEven k := ⟨0, 0, 1, 0⟩
private lemma ex_sq {k} [Field k] : (ex : KacEightEven k) ^ 2 = 1 := by ext <;> simp [sq, ex]
private lemma ey_sq {k} [Field k] : (ey : KacEightEven k) ^ 2 = 1 := by ext <;> simp [sq, ey]

variable {k : Type*} [Field k] [NeZero (2 : k)]

/-- Counit $k$-algebra homomorphism $\varepsilon : K_8 \to k$ sending $x, y, z \mapsto 1$. -/
def counitAlgHomKac : KacEight k →ₐ[k] k :=
  liftAlgHom 1 1 1 (one_pow 2) (one_pow 2) rfl rfl rfl (by
    rw [one_pow, mul_one, add_sub_cancel_right, smul_eq_mul, ← two_mul, mul_one,
      inv_mul_cancel₀ (NeZero.ne (2 : k))])
@[simp] theorem counitAlgHomKac_x : counitAlgHomKac (x : KacEight k) = 1 := liftAlgHom_x ..
@[simp] theorem counitAlgHomKac_y : counitAlgHomKac (y : KacEight k) = 1 := liftAlgHom_y ..
@[simp] theorem counitAlgHomKac_z : counitAlgHomKac (z : KacEight k) = 1 := liftAlgHom_z ..

lemma comul_z_rel_sq :
    (((2 : k)⁻¹ • ((1 : KacEight k) ⊗ₜ[k] (1 : KacEight k) + 1 ⊗ₜ[k] x + y ⊗ₜ[k] 1 - y ⊗ₜ[k] x)) *
      (z ⊗ₜ[k] z)) ^ 2 = (2 : k)⁻¹ • (1 + x ⊗ₜ[k] x + y ⊗ₜ[k] y - (x ⊗ₜ[k] x) * (y ⊗ₜ[k] y)) := by
  let J : KacEight k ⊗[k] KacEight k :=
    (2 : k)⁻¹ • ((1 : KacEight k) ⊗ₜ[k] (1 : KacEight k) + 1 ⊗ₜ[k] x + y ⊗ₜ[k] 1 - y ⊗ₜ[k] x)
  let J' : KacEight k ⊗[k] KacEight k :=
    (2 : k)⁻¹ • ((1 : KacEight k) ⊗ₜ[k] (1 : KacEight k) + 1 ⊗ₜ[k] y + x ⊗ₜ[k] 1 - x ⊗ₜ[k] y)
  have hzz_J : (z ⊗ₜ[k] z : KacEight k ⊗[k] KacEight k) * J = J' * (z ⊗ₜ[k] z) := by
    dsimp [J, J']; simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, z_mul_x, z_mul_y]
  change (J * (z ⊗ₜ[k] z)) ^ 2 = phi k (x ⊗ₜ[k] x) (y ⊗ₜ[k] y)
  rw [sq, mul_assoc J, ← mul_assoc (z ⊗ₜ[k] z), hzz_J, mul_assoc J', ← mul_assoc J,
    Algebra.TensorProduct.tmul_mul_tmul, z_mul_z]
  let ι₂ := Algebra.TensorProduct.map (inlEven (k := k)) (inlEven (k := k))
  let x₁ : KacEightEven k ⊗[k] KacEightEven k := ex ⊗ₜ[k] 1
  let y₁ : KacEightEven k ⊗[k] KacEightEven k := ey ⊗ₜ[k] 1
  let x₂ : KacEightEven k ⊗[k] KacEightEven k := 1 ⊗ₜ[k] ex
  let y₂ : KacEightEven k ⊗[k] KacEightEven k := 1 ⊗ₜ[k] ey
  have hιx : inlEven (k := k) ex = x := rfl; have hιy : inlEven (k := k) ey = y := rfl
  have hw1 : (phi k (ex : KacEightEven k) ey ⊗ₜ[k] (1 : KacEightEven k)) = phi k x₁ y₁ :=
    map_phi Algebra.TensorProduct.includeLeft ex ey
  have hw2 : ((1 : KacEightEven k) ⊗ₜ[k] phi k (ex : KacEightEven k) ey) = phi k x₂ y₂ := by
    simpa using map_phi (Algebra.TensorProduct.includeRight (R := k) (A := KacEightEven k)) ex ey
  have hzw : ((2 : k)⁻¹ • (1 + (x : KacEight k) + y - x * y)) ⊗ₜ[k]
      ((2 : k)⁻¹ • (1 + (x : KacEight k) + y - x * y)) = ι₂ (phi k x₁ y₁ * phi k x₂ y₂) := by
    rw [← hw1, ← hw2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      Algebra.TensorProduct.map_tmul, map_phi, hιx, hιy]; rfl
  have hJ : J = ι₂ (phi k x₂ y₁) := by
    simp [J, ι₂, phi, x₂, y₁, Algebra.TensorProduct.one_def, Algebra.TensorProduct.tmul_mul_tmul,
      hιx, hιy]
  have hJ' : J' = ι₂ (phi k y₂ x₁) := by
    simp [J', ι₂, phi, y₂, x₁, Algebra.TensorProduct.one_def, Algebra.TensorProduct.tmul_mul_tmul,
      hιx, hιy, mul_comm y₂ x₁]
  have hRHS : phi k (x ⊗ₜ[k] x : KacEight k ⊗[k] KacEight k) (y ⊗ₜ[k] y) =
      ι₂ (phi k (x₁ * x₂) (y₁ * y₂)) := by
    rw [map_phi]; simp [ι₂, x₁, x₂, y₁, y₂, Algebra.TensorProduct.tmul_mul_tmul, hιx, hιy]
  rw [hJ, hJ', hzw, hRHS, ← map_mul, ← map_mul, ← mul_assoc]
  exact congrArg ι₂ (phi_uz_sq (k := k)
    (by rw [Algebra.TensorProduct.tmul_pow, ex_sq, one_pow]; rfl)
    (by rw [Algebra.TensorProduct.tmul_pow, ey_sq, one_pow]; rfl)
    (by rw [Algebra.TensorProduct.tmul_pow, one_pow, ex_sq]; rfl)
    (by rw [Algebra.TensorProduct.tmul_pow, one_pow, ey_sq]; rfl))

/-- Comultiplication $k$-algebra homomorphism $\Delta : K_8 \to K_8 \otimes_k K_8$. -/
noncomputable def comulAlgHomKac : KacEight k →ₐ[k] KacEight k ⊗[k] KacEight k :=
  liftAlgHom (x ⊗ₜ[k] x) (y ⊗ₜ[k] y)
    (((2 : k)⁻¹ • ((1 : KacEight k) ⊗ₜ[k] (1 : KacEight k) + 1 ⊗ₜ[k] x + y ⊗ₜ[k] 1 - y ⊗ₜ[k] x)) *
      (z ⊗ₜ[k] z))
    (by rw [sq, Algebra.TensorProduct.tmul_mul_tmul, x_mul_x]; rfl)
    (by rw [sq, Algebra.TensorProduct.tmul_mul_tmul, y_mul_y]; rfl)
    (by rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, y_mul_x])
    (by
      have hxx : (x ⊗ₜ[k] x : KacEight k ⊗[k] KacEight k) *
          ((2 : k)⁻¹ • ((1 : KacEight k) ⊗ₜ[k] (1 : KacEight k) + 1 ⊗ₜ[k] x + y ⊗ₜ[k] 1 -
            y ⊗ₜ[k] x)) =
          ((2 : k)⁻¹ • ((1 : KacEight k) ⊗ₜ[k] (1 : KacEight k) + 1 ⊗ₜ[k] x + y ⊗ₜ[k] 1 -
            y ⊗ₜ[k] x)) * (x ⊗ₜ[k] x) := by
        simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, x_mul_x, y_mul_x]
      rw [← mul_assoc, hxx, mul_assoc, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, x_mul_z])
    (by
      have hyy : (y ⊗ₜ[k] y : KacEight k ⊗[k] KacEight k) *
          ((2 : k)⁻¹ • ((1 : KacEight k) ⊗ₜ[k] (1 : KacEight k) + 1 ⊗ₜ[k] x + y ⊗ₜ[k] 1 -
            y ⊗ₜ[k] x)) =
          ((2 : k)⁻¹ • ((1 : KacEight k) ⊗ₜ[k] (1 : KacEight k) + 1 ⊗ₜ[k] x + y ⊗ₜ[k] 1 -
            y ⊗ₜ[k] x)) * (y ⊗ₜ[k] y) := by
        simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, y_mul_y, y_mul_x]
      rw [← mul_assoc, hyy, mul_assoc, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, y_mul_z])
    comul_z_rel_sq
@[simp] theorem comulAlgHomKac_x : comulAlgHomKac (x : KacEight k) = x ⊗ₜ[k] x := liftAlgHom_x ..
@[simp] theorem comulAlgHomKac_y : comulAlgHomKac (y : KacEight k) = y ⊗ₜ[k] y := liftAlgHom_y ..
@[simp] theorem comulAlgHomKac_z : comulAlgHomKac (z : KacEight k) =
    (2 : k)⁻¹ • ((1 ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x + y ⊗ₜ[k] 1 - y ⊗ₜ[k] x) * (z ⊗ₜ[k] z)) := by
  rw [show comulAlgHomKac (z : KacEight k) = _ from liftAlgHom_z .., smul_mul_assoc]

/-- Canonical $k$-bialgebra structure on the Masuoka–Kac algebra `KacEight k`. -/
noncomputable instance instBialgebra : Bialgebra k (KacEight k) :=
  Bialgebra.ofAlgHom comulAlgHomKac counitAlgHomKac
    (algHom_ext (by simp) (by simp) (by
      let ι₃ := Algebra.TensorProduct.map (inlEven (k := k))
        (Algebra.TensorProduct.map (inlEven (k := k)) (inlEven (k := k)))
      let a : KacEightEven k ⊗[k] (KacEightEven k ⊗[k] KacEightEven k) := ey ⊗ₜ[k] (1 ⊗ₜ[k] 1)
      let b : KacEightEven k ⊗[k] (KacEightEven k ⊗[k] KacEightEven k) := 1 ⊗ₜ[k] (ey ⊗ₜ[k] 1)
      let c : KacEightEven k ⊗[k] (KacEightEven k ⊗[k] KacEightEven k) := 1 ⊗ₜ[k] (ex ⊗ₜ[k] 1)
      let d : KacEightEven k ⊗[k] (KacEightEven k ⊗[k] KacEightEven k) := 1 ⊗ₜ[k] (1 ⊗ₜ[k] ex)
      have hcoc := congrArg (fun w ↦ ι₃ w * (z ⊗ₜ[k] (z ⊗ₜ[k] z))) (phi_coassoc (k := k)
        (a := a) (c := c) (d := d)
        (by
          rw [Algebra.TensorProduct.tmul_pow, ey_sq, Algebra.TensorProduct.tmul_pow, one_pow]; rfl)
        (by rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_pow, one_pow,
              ex_sq]; rfl) b)
      have hιx : inlEven (k := k) ex = x := rfl; have hιy : inlEven (k := k) ey = y := rfl
      refine Eq.trans ?_ (hcoc.trans ?_)
      · simp only [AlgHom.comp_apply, comulAlgHomKac_z, map_smul, map_mul, map_sub, map_add,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, comulAlgHomKac_y]
        have splitz : (((2 : k)⁻¹ • (((1 : KacEight k) ⊗ₜ[k] (1 : KacEight k) + 1 ⊗ₜ[k] x +
            y ⊗ₜ[k] 1 - y ⊗ₜ[k] x) * (z ⊗ₜ[k] z))) ⊗ₜ[k] (z : KacEight k)) =
            (((2 : k)⁻¹ • ((1 : KacEight k) ⊗ₜ[k] (1 : KacEight k) + 1 ⊗ₜ[k] x + y ⊗ₜ[k] 1 -
              y ⊗ₜ[k] x)) ⊗ₜ[k] (1 : KacEight k)) * ((z ⊗ₜ[k] z) ⊗ₜ[k] z) := by
          rw [← smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rw [splitz, map_mul, ← mul_assoc, ← smul_mul_assoc]; congr 1
        simp [ι₃, phi, a, b, c, d, Algebra.TensorProduct.one_def,
          Algebra.TensorProduct.tmul_mul_tmul, ← TensorProduct.smul_tmul', TensorProduct.add_tmul,
          TensorProduct.sub_tmul, hιx, hιy]
      · symm
        simp only [AlgHom.comp_apply, comulAlgHomKac_z, map_smul, map_mul, map_sub, map_add,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, comulAlgHomKac_x]
        have splitz : ((z : KacEight k) ⊗ₜ[k]
            ((2 : k)⁻¹ • (((1 : KacEight k) ⊗ₜ[k] (1 : KacEight k) + 1 ⊗ₜ[k] x + y ⊗ₜ[k] 1 -
              y ⊗ₜ[k] x) * (z ⊗ₜ[k] z)))) =
            ((1 : KacEight k) ⊗ₜ[k] ((2 : k)⁻¹ • ((1 : KacEight k) ⊗ₜ[k] (1 : KacEight k) +
              1 ⊗ₜ[k] x + y ⊗ₜ[k] 1 - y ⊗ₜ[k] x))) * (z ⊗ₜ[k] (z ⊗ₜ[k] z)) := by
          rw [← smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rw [splitz, ← mul_assoc, ← smul_mul_assoc]; congr 1
        simp [ι₃, phi, a, b, c, d, Algebra.TensorProduct.one_def,
          Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_add,
          TensorProduct.tmul_sub, hιx, hιy]))
    (algHom_ext (by simp) (by simp) (by
      simp only [AlgHom.comp_apply, comulAlgHomKac_z, map_smul, map_mul, map_sub, map_add,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, counitAlgHomKac_y,
        counitAlgHomKac_z]
      rw [show (Algebra.TensorProduct.lid k (KacEight k)).symm.toAlgHom (z : KacEight k) =
            (1 : k) ⊗ₜ[k] z from rfl, add_right_comm, add_sub_cancel_right, add_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        ← two_smul k ((1 : k) ⊗ₜ[k] (z : KacEight k)), smul_smul,
        inv_mul_cancel₀ (NeZero.ne (2 : k)), one_smul]))
    (algHom_ext (by simp) (by simp) (by
      simp only [AlgHom.comp_apply, comulAlgHomKac_z, map_smul, map_mul, map_sub, map_add,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, counitAlgHomKac_x,
        counitAlgHomKac_z]
      rw [show (Algebra.TensorProduct.rid k k (KacEight k)).symm.toAlgHom (z : KacEight k) =
            z ⊗ₜ[k] (1 : k) from rfl, add_sub_cancel_right, add_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        ← two_smul k ((z : KacEight k) ⊗ₜ[k] (1 : k)), smul_smul,
        inv_mul_cancel₀ (NeZero.ne (2 : k)), one_smul]))
@[simp] theorem comul_x : Coalgebra.comul (R := k) (x : KacEight k) = x ⊗ₜ[k] x := comulAlgHomKac_x
@[simp] theorem comul_y : Coalgebra.comul (R := k) (y : KacEight k) = y ⊗ₜ[k] y := comulAlgHomKac_y
@[simp] theorem comul_z : Coalgebra.comul (R := k) (z : KacEight k) =
    (2 : k)⁻¹ • ((1 ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x + y ⊗ₜ[k] 1 - y ⊗ₜ[k] x) * (z ⊗ₜ[k] z)) :=
  comulAlgHomKac_z
/-- Expanded pure-tensor formula for $\Delta(z)$ in `KacEight k`. -/
theorem comul_z_expanded : Coalgebra.comul (R := k) (z : KacEight k) =
    (2 : k)⁻¹ • (z ⊗ₜ[k] z + z ⊗ₜ[k] (x * z) + (y * z) ⊗ₜ[k] z - (y * z) ⊗ₜ[k] (x * z)) := by
  rw [comul_z]; simp only [add_mul, sub_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
@[simp] theorem counit_x : Coalgebra.counit (R := k) (x : KacEight k) = 1 := counitAlgHomKac_x
@[simp] theorem counit_y : Coalgebra.counit (R := k) (y : KacEight k) = 1 := counitAlgHomKac_y
@[simp] theorem counit_z : Coalgebra.counit (R := k) (z : KacEight k) = 1 := counitAlgHomKac_z

private def rAntipodeProp (a : KacEight k) : Prop :=
  LinearMap.mul' k _ (antipodeLinear.rTensor _ (Coalgebra.comul a)) =
    algebraMap k _ (Coalgebra.counit a)
private def lAntipodeProp (a : KacEight k) : Prop :=
  LinearMap.mul' k _ (antipodeLinear.lTensor _ (Coalgebra.comul a)) =
    algebraMap k _ (Coalgebra.counit a)
private lemma rTensor_groupLike_mul {g a : KacEight k}
    (hg : Coalgebra.comul (R := k) g = g ⊗ₜ[k] g) (hε : Coalgebra.counit (R := k) g = 1)
    (hS : antipodeLinear g = g) (hg2 : g * g = 1) (ha : rAntipodeProp a) :
    rAntipodeProp (g * a) := by
  classical
  dsimp [rAntipodeProp] at ha ⊢; let ra := ℛ k a
  rw [Bialgebra.comul_mul, hg, ← ra.eq, Finset.mul_sum, Bialgebra.counit_mul, hε, one_mul, ← ha,
    ← ra.eq]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, map_sum, LinearMap.rTensor_tmul,
    LinearMap.mul'_apply, antipodeLinear_mul, hS]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_assoc (antipodeLinear (ra.left i)), ← mul_assoc g g, hg2, one_mul]
private lemma lTensor_mul_groupLike {a g : KacEight k}
    (hg : Coalgebra.comul (R := k) g = g ⊗ₜ[k] g) (hε : Coalgebra.counit (R := k) g = 1)
    (hS : antipodeLinear g = g) (hg2 : g * g = 1) (ha : lAntipodeProp a) :
    lAntipodeProp (a * g) := by
  classical
  dsimp [lAntipodeProp] at ha ⊢; let ra := ℛ k a
  rw [Bialgebra.comul_mul, hg, ← ra.eq, Finset.sum_mul, Bialgebra.counit_mul, hε, mul_one, ← ha,
    ← ra.eq]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, map_sum, LinearMap.lTensor_tmul,
    LinearMap.mul'_apply, antipodeLinear_mul, hS]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_assoc (ra.left i), ← mul_assoc g g, hg2, one_mul]
private lemma z_quad_eq_one :
    (2 : k)⁻¹ • ((z : KacEight k) * z + z * (x * z) + (x * z) * z - (x * z) * (x * z)) = 1 := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  have hscalar : (2 : k)⁻¹ * ((2 : k)⁻¹ + (2 : k)⁻¹ + (2 : k)⁻¹ + (2 : k)⁻¹) = 1 := by
    field_simp; ring
  ext <;> simp [smul_eq_mul, hscalar]

/-- Canonical $k$-Hopf algebra structure on the Masuoka–Kac algebra `KacEight k`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra k (KacEight k) where
  antipode := antipodeLinear
  mul_antipode_rTensor_comul := by
    have h1 : rAntipodeProp (1 : KacEight k) := by
      simp [rAntipodeProp, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    have hx : rAntipodeProp (x : KacEight k) := by simp [rAntipodeProp]
    have hy : rAntipodeProp (y : KacEight k) := by simp [rAntipodeProp]
    have hz : rAntipodeProp (z : KacEight k) := by
      dsimp [rAntipodeProp]; rw [comul_z_expanded, counit_z, map_one]
      simp only [map_smul, map_sub, map_add, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
        antipodeLinear_mul, antipodeLinear_y, antipodeLinear_z, z_mul_y]
      exact z_quad_eq_one
    have hxy := rTensor_groupLike_mul comul_x counit_x antipodeLinear_x x_mul_x hy
    have hxz := rTensor_groupLike_mul comul_x counit_x antipodeLinear_x x_mul_x hz
    have hyz := rTensor_groupLike_mul comul_y counit_y antipodeLinear_y y_mul_y hz
    have hxyz : rAntipodeProp ((x : KacEight k) * y * z) := by
      rw [mul_assoc]; exact rTensor_groupLike_mul comul_x counit_x antipodeLinear_x x_mul_x hyz
    dsimp [rAntipodeProp] at h1 hx hy hz hxy hxz hyz hxyz
    apply LinearMap.ext; intro u; rw [← basis_decomp u]
    simp only [LinearMap.comp_apply, map_add, map_smul, Algebra.linearMap_apply, h1, hx, hy, hz,
      hxy, hxz, hyz, hxyz]
  mul_antipode_lTensor_comul := by
    have h1 : lAntipodeProp (1 : KacEight k) := by
      simp [lAntipodeProp, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    have hx : lAntipodeProp (x : KacEight k) := by simp [lAntipodeProp]
    have hy : lAntipodeProp (y : KacEight k) := by simp [lAntipodeProp]
    have hz : lAntipodeProp (z : KacEight k) := by
      dsimp [lAntipodeProp]; rw [comul_z_expanded, counit_z, map_one]
      simp only [map_smul, map_sub, map_add, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
        antipodeLinear_mul, antipodeLinear_x, antipodeLinear_z, z_mul_x]
      have h1' : (z : KacEight k) * (y * z) = (x * z) * z := by rw [← mul_assoc, z_mul_y]
      have h2' : (y : KacEight k) * z * z = z * (x * z) := by rw [← z_mul_x, mul_assoc]
      have h3' : (y : KacEight k) * z * (y * z) = (x * z) * (x * z) := by
        calc (y : KacEight k) * z * (y * z) = y * ((z * y) * z) := by simp only [mul_assoc]
          _ = (y * x) * z * z := by rw [z_mul_y]; simp only [mul_assoc]
          _ = (x * z) * (x * z) := by rw [y_mul_x, mul_assoc x y z, y_mul_z]; simp only [mul_assoc]
      rw [h1', h2', h3', add_assoc (z * z), add_comm (x * z * z), ← add_assoc]
      exact z_quad_eq_one
    have hxy := lTensor_mul_groupLike comul_y counit_y antipodeLinear_y y_mul_y hx
    have hxz : lAntipodeProp ((x : KacEight k) * z) := by
      rw [x_mul_z]; exact lTensor_mul_groupLike comul_y counit_y antipodeLinear_y y_mul_y hz
    have hyz : lAntipodeProp ((y : KacEight k) * z) := by
      rw [y_mul_z]; exact lTensor_mul_groupLike comul_x counit_x antipodeLinear_x x_mul_x hz
    have hxyz : lAntipodeProp ((x : KacEight k) * y * z) := by
      rw [mul_assoc, y_mul_z, ← mul_assoc]
      exact lTensor_mul_groupLike comul_x counit_x antipodeLinear_x x_mul_x hxz
    dsimp [lAntipodeProp] at h1 hx hy hz hxy hxz hyz hxyz
    apply LinearMap.ext; intro u; rw [← basis_decomp u]
    simp only [LinearMap.comp_apply, map_add, map_smul, Algebra.linearMap_apply, h1, hx, hy, hz,
      hxy, hxz, hyz, hxyz]
@[simp] theorem antipode_x : HopfAlgebra.antipode k (x : KacEight k) = x := antipodeLinear_x
@[simp] theorem antipode_y : HopfAlgebra.antipode k (y : KacEight k) = y := antipodeLinear_y
@[simp] theorem antipode_z : HopfAlgebra.antipode k (z : KacEight k) = z := antipodeLinear_z
/-- The antipode of `KacEight k` is involutive: $S(S(u)) = u$ for all $u \in K_8$. -/
@[simp] theorem antipode_antipode (u : KacEight k) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k u) = u := by
  change antipodeLinear (antipodeLinear u) = u; ext <;> rfl
private lemma eight_ne_zero : (8 : k) ≠ 0 := by
  rw [show (8 : k) = 2 ^ 3 by norm_num]; exact pow_ne_zero 3 (NeZero.ne (2 : k))
/-- `idempotentIntegral` is a left integral in `KacEight k`. -/
theorem idempotentIntegral_mem_leftIntegral :
    (idempotentIntegral : KacEight k) ∈ TauCeti.leftIntegral k (KacEight k) := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  have hxL : (x : KacEight k) * idempotentIntegral = idempotentIntegral := by
    rw [idempotentIntegral_coords]; ext <;> simp
  have hyL : (y : KacEight k) * idempotentIntegral = idempotentIntegral := by
    rw [idempotentIntegral_coords]; ext <;> simp
  have hzL : (z : KacEight k) * idempotentIntegral = idempotentIntegral := by
    have h8 : (8 : k) ≠ 0 := eight_ne_zero (k := k)
    rw [idempotentIntegral_coords]
    ext <;> simp only [mul_e0, mul_e1, z_e0, z_e1, zero_mul, zero_add, one_mul,
      KacEightEven.mul_c1, KacEightEven.mul_cx, KacEightEven.mul_cy, KacEightEven.mul_cxy,
      KacEightEven.swap_c1, KacEightEven.swap_cx, KacEightEven.swap_cy, KacEightEven.swap_cxy,
      KacEightEven.wElem_c1, KacEightEven.wElem_cx, KacEightEven.wElem_cy,
      KacEightEven.wElem_cxy] <;> (field_simp; ring)
  let S : Subalgebra k (KacEight k) :=
    { carrier := {h | h * idempotentIntegral = Coalgebra.counit (R := k) h • idempotentIntegral}
      mul_mem' := fun {a b} ha hb ↦ by
        dsimp at ha hb ⊢; rw [mul_assoc, hb, mul_smul_comm, ha, Bialgebra.counit_mul, smul_smul,
          mul_comm]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by dsimp at ha hb ⊢; rw [add_mul, ha, hb, map_add, add_smul]
      algebraMap_mem' := fun s ↦ by
        dsimp; rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
          Bialgebra.counit_one, smul_eq_mul, mul_one] }
  refine TauCeti.mem_leftIntegral_iff.mpr fun h ↦ ?_
  change h ∈ S
  have hxS : (x : KacEight k) ∈ S := by dsimp [S]; simp [hxL]
  have hyS : (y : KacEight k) ∈ S := by dsimp [S]; simp [hyL]
  have hzS : (z : KacEight k) ∈ S := by dsimp [S]; simp [hzL]
  rw [← basis_decomp h]
  exact S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
    (Subalgebra.smul_mem S S.one_mem _) (Subalgebra.smul_mem S hxS _))
    (Subalgebra.smul_mem S hyS _)) (Subalgebra.smul_mem S (S.mul_mem hxS hyS) _))
    (Subalgebra.smul_mem S hzS _)) (Subalgebra.smul_mem S (S.mul_mem hxS hzS) _))
    (Subalgebra.smul_mem S (S.mul_mem hyS hzS) _))
    (Subalgebra.smul_mem S (S.mul_mem (S.mul_mem hxS hyS) hzS) _)
/-- `idempotentIntegral` is nonzero in `KacEight k`. -/
theorem idempotentIntegral_ne_zero : (idempotentIntegral : KacEight k) ≠ 0 := fun h ↦
  inv_ne_zero eight_ne_zero
    (congrArg (fun u : KacEight k ↦ u.e0.c1) (idempotentIntegral_coords.symm.trans h))
/-- `idempotentIntegral` has counit $1$ in `KacEight k`. -/
@[simp] theorem counit_idempotentIntegral :
    Coalgebra.counit (R := k) (idempotentIntegral : KacEight k) = 1 := by
  have h8 : (8 : k) ≠ 0 := eight_ne_zero (k := k)
  rw [idempotentIntegral_def, map_smul]
  simp only [map_add, Bialgebra.counit_one, Bialgebra.counit_mul, counit_x, counit_y, counit_z,
    mul_one, smul_eq_mul]
  field_simp; ring
/-- `idempotentIntegral` is an idempotent element ($\Lambda^2 = \Lambda$) of `KacEight k`. -/
theorem isIdempotentElem_idempotentIntegral :
    IsIdempotentElem (idempotentIntegral : KacEight k) := by
  rw [IsIdempotentElem, TauCeti.mem_leftIntegral_iff.mp idempotentIntegral_mem_leftIntegral
    idempotentIntegral, counit_idempotentIntegral, one_smul]
/-- `KacEight k` is semisimple over any field $k$ with $(2 : k) \neq 0$. -/
instance instIsSemisimpleRing : IsSemisimpleRing (KacEight k) :=
  (HopfAlgebra.isSemisimpleRing_iff_exists_leftIntegral_counit_eq_one k).mpr
    ⟨idempotentIntegral, idempotentIntegral_mem_leftIntegral, counit_idempotentIntegral⟩
/-- The Masuoka–Kac Hopf algebra `KacEight k` is unimodular. -/
instance instIsUnimodular : Bialgebra.IsUnimodular k (KacEight k) :=
  HopfAlgebra.isUnimodular_of_isSemisimpleRing k (KacEight k)
/-- `idempotentIntegral` is also a right integral in `KacEight k`. -/
theorem idempotentIntegral_mem_rightIntegral :
    (idempotentIntegral : KacEight k) ∈ TauCeti.rightIntegral k (KacEight k) := by
  rw [← Bialgebra.IsUnimodular.leftIntegral_eq_rightIntegral]
  exact idempotentIntegral_mem_leftIntegral
end HopfStructureAndIntegral
end KacEight
end Papers.arxiv_2201_10710
