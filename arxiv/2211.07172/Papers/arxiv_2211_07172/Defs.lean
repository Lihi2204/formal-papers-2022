module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikshapathi Gouda, Italo Atzeni, Antti
   Tölli, "Pilot-Aided Distributed Multi-Group Multicast Precoding Design for Cell-Free Massive
   MIMO", arXiv:2211.07172 (v1), https://arxiv.org/abs/2211.07172. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# System Model, Aggregation, Objectives, and Lagrangians

This module defines the cell-free massive MIMO multi-group multicast system model, aggregated
channels and precoders, selection matrices, SINR, sum-group rate, mean squared error (MSE), and
optimization Lagrangians.

## Main declarations

- `groupMembers`: set of UEs belonging to a given multicast group.
- `outerProd`: Hermitian rank-one outer product `x xᴴ` of a complex Euclidean vector.
- `selectionMatrix`: BS selection matrix `E_b` extracting BS `b`'s block from an aggregated vector.
- `stackBsVec`, `unstackBsVec`, `aggChannel`, `aggPrecoder`, `splitPrecoder`: vertical aggregation
  and block splitting across base stations.
- `effDownlinkChannel`, `effUplinkChannel`, `aggEffUplinkChannel`, `groupEffUplinkChannel`:
  effective downlink, UE-specific uplink, and group-specific uplink channels.
- `sinr`, `groupRate`, `sumGroupRate`: UE SINR, multicast group rate, and sum-group rate.
- `mse`, `sumGroupMse`, `weightedSumMse`, `perBsPowerFeasible`: per-UE MSE, sum-group MSE,
  weighted sum MSE, and per-BS transmit power constraint.
- `combinerLagrangian`, `sumGroupPrecoderLagrangian`, `weightedSumMseLagrangian`: optimization
  Lagrangians for combiner optimization, sum-group MSE precoder optimization, and weighted sum MSE
  precoder optimization.

## Source correspondence

Corresponds to Section II (`sec:SM`, equations `eq:y_k`–`eq:R`) and Section III (`sec:problem`,
equations `eq:probForHi`–`eq:lagbsmse`) of `arXiv:2211.07172v1` (`JournalSC.tex`).

## Formalization Notes

None in the core definitions of this module; see `README.md#formalization-notes` for
discrepancies in downstream sections.
-/

public section

namespace Papers.arxiv_2211_07172

open scoped BigOperators ComplexOrder InnerProductSpace Matrix

private lemma toEuclideanLin_ofLp {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := rfl

section GroupPartition

variable {K G : ℕ}

/-- The set `K_g` of UEs belonging to multicast group `g`. -/
def groupMembers (groupOf : Fin K → Fin G) (g : Fin G) : Finset (Fin K) :=
  Finset.univ.filter fun k ↦ groupOf k = g

/-- Definitional unfolding of `groupMembers`. -/
theorem groupMembers_def (groupOf : Fin K → Fin G) (g : Fin G) :
    groupMembers groupOf g = Finset.univ.filter fun k ↦ groupOf k = g := by rfl

/-- Membership characterization for `groupMembers`. -/
@[simp]
theorem mem_groupMembers (groupOf : Fin K → Fin G) (g : Fin G) (k : Fin K) :
    k ∈ groupMembers groupOf g ↔ groupOf k = g := by
  simp [groupMembers]

/-- Summing over multicast groups and their member UEs equals summing over all UEs. -/
theorem sum_groupMembers {α : Type*} [AddCommMonoid α] (groupOf : Fin K → Fin G) (f : Fin K → α) :
    ∑ g : Fin G, ∑ k ∈ groupMembers groupOf g, f k = ∑ k : Fin K, f k := by
  simpa [groupMembers] using
    (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := groupOf)
      (fun _ _ ↦ Finset.mem_univ _) f)

end GroupPartition

section OuterProd

variable {ι : Type*}

/-- The Hermitian rank-one outer product `x xᴴ` of a complex Euclidean vector `x`. -/
def outerProd (x : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.vecMulVec x.ofLp (star x.ofLp)

/-- Definitional unfolding of `outerProd`. -/
theorem outerProd_def (x : EuclideanSpace ℂ ι) :
    outerProd x = Matrix.vecMulVec x.ofLp (star x.ofLp) := by rfl

/-- Entrywise formula for `outerProd`. -/
@[simp]
theorem outerProd_apply (x : EuclideanSpace ℂ ι) (i j : ι) :
    outerProd x i j = x i * star (x j) := by rfl

/-- Every rank-one outer product `x xᴴ` is Hermitian. -/
theorem outerProd_isHermitian (x : EuclideanSpace ℂ ι) : (outerProd x).IsHermitian := by
  ext i j
  simp [outerProd_apply, mul_comm]

/-- Every rank-one outer product `x xᴴ` is positive semidefinite. -/
theorem outerProd_posSemidef [Finite ι] (x : EuclideanSpace ℂ ι) : (outerProd x).PosSemidef := by
  simpa [outerProd] using Matrix.posSemidef_vecMulVec_self_star x.ofLp

variable [Fintype ι] [DecidableEq ι]

/-- Action of the outer product `x xᴴ` on a vector `y`: `(x xᴴ) y = ⟪x, y⟫ • x`. -/
@[simp]
theorem outerProd_toEuclideanLin (x y : EuclideanSpace ℂ ι) :
    (outerProd x).toEuclideanLin y = ⟪x, y⟫_ℂ • x := by
  ext i
  have happ : ((outerProd x).toEuclideanLin y).ofLp i = (outerProd x *ᵥ y.ofLp) i :=
    congrFun (toEuclideanLin_ofLp (outerProd x) y) i
  rw [happ]
  simp only [Matrix.mulVec, dotProduct, outerProd_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Quadratic form of the outer product `x xᴴ`: `yᴴ (x xᴴ) y = |⟪x, y⟫|²`. -/
theorem inner_outerProd_toEuclideanLin (x y : EuclideanSpace ℂ ι) :
    ⟪y, (outerProd x).toEuclideanLin y⟫_ℂ = ((‖⟪x, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [outerProd_toEuclideanLin, inner_smul_right, ← inner_conj_symm x y]
  have h := Complex.mul_conj ⟪x, y⟫_ℂ
  rw [Complex.normSq_eq_norm_sq] at h
  simpa [mul_comm] using h

/-- Real part of the quadratic form of `x xᴴ`: `Re(yᴴ (x xᴴ) y) = |⟪x, y⟫|²`. -/
theorem re_inner_outerProd_toEuclideanLin (x y : EuclideanSpace ℂ ι) :
    Complex.re ⟪y, (outerProd x).toEuclideanLin y⟫_ℂ = ‖⟪x, y⟫_ℂ‖ ^ 2 := by
  rw [inner_outerProd_toEuclideanLin, Complex.ofReal_re]

end OuterProd

section Aggregation

variable {B K G M N : ℕ}

/-- The BS selection matrix `E_b ∈ ℂ^{M × BM}` extracting BS `b`'s antennas from an aggregated
vector indexed by `Fin M × Fin B`. -/
def selectionMatrix (B M : ℕ) (b : Fin B) : Matrix (Fin M) (Fin M × Fin B) ℂ :=
  Matrix.of fun i jb ↦ if i = jb.1 ∧ b = jb.2 then 1 else 0

/-- Definitional unfolding of `selectionMatrix`. -/
theorem selectionMatrix_def (B M : ℕ) (b : Fin B) :
    selectionMatrix B M b = Matrix.of fun i jb ↦ if i = jb.1 ∧ b = jb.2 then 1 else 0 := by rfl

/-- Entrywise formula for `selectionMatrix`. -/
@[simp]
theorem selectionMatrix_apply (b : Fin B) (i : Fin M) (jb : Fin M × Fin B) :
    selectionMatrix B M b i jb = if i = jb.1 ∧ b = jb.2 then 1 else 0 := by rfl

/-- Applying `E_b` to an aggregated vector extracts its `b`-th BS block. -/
theorem selectionMatrix_toEuclideanLin_apply (b : Fin B)
    (w : EuclideanSpace ℂ (Fin M × Fin B)) (i : Fin M) :
    (selectionMatrix B M b).toEuclideanLin w i = w (i, b) := by
  have happ : ((selectionMatrix B M b).toEuclideanLin w).ofLp i =
      (selectionMatrix B M b *ᵥ w.ofLp) i :=
    congrFun (toEuclideanLin_ofLp (selectionMatrix B M b) w) i
  rw [happ]
  simp only [Matrix.mulVec, dotProduct, selectionMatrix_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [hb'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro m _ hm
    refine Finset.sum_eq_zero fun b' _ ↦ ?_
    simp [hm.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Product `E_bᴴ E_b` projects onto the `b`-th diagonal block. -/
theorem conjTranspose_selectionMatrix_mul_apply (b : Fin B) (p q : Fin M × Fin B) :
    ((selectionMatrix B M b)ᴴ * selectionMatrix B M b) p q =
      if p.1 = q.1 ∧ p.2 = b ∧ q.2 = b then 1 else 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, selectionMatrix_apply]
  split_ifs with h
  · rcases h with ⟨hpq, hpb, hqb⟩
    rw [Finset.sum_eq_single p.1]
    · simp [hpq, hpb, hqb]
    · intro m _ hm; simp [hm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun m _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd ⟨h1.1.symm.trans h2.1, h1.2.symm, h2.2.symm⟩ h
    · simp
    · simp
    · simp

/-- Weighted sum `∑_b λ_b E_bᴴ E_b` equals the block-diagonal matrix `blkdiag(λ_b I_M)`. -/
theorem sum_smul_conjTranspose_selectionMatrix_mul (lam : Fin B → ℝ) :
    ∑ b : Fin B, (lam b : ℂ) • ((selectionMatrix B M b)ᴴ * selectionMatrix B M b) =
      Matrix.blockDiagonal (fun b ↦ (lam b : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    conjTranspose_selectionMatrix_mul_apply, Matrix.blockDiagonal_apply, Matrix.one_apply]
  by_cases h2 : p.2 = q.2
  · by_cases h1 : p.1 = q.1
    · rw [Finset.sum_eq_single p.2]
      · simp [h1, h2]
      · intro b _ hb
        have : ¬(p.1 = q.1 ∧ p.2 = b ∧ q.2 = b) := fun h ↦ hb h.2.1.symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [h1, h2]
  · simp only [h2, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have : ¬(p.1 = q.1 ∧ p.2 = b ∧ q.2 = b) := fun h ↦ h2 (h.2.1.trans h.2.2.symm)
    simp [this]

/-- Stack BS-specific vectors `{x_b}_{b ∈ B}` into an aggregated vector in `ℂ^{M × B}`. -/
def stackBsVec (x : Fin B → EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M × Fin B) :=
  WithLp.toLp 2 fun mb ↦ x mb.2 mb.1

/-- Definitional unfolding of `stackBsVec`. -/
theorem stackBsVec_def (x : Fin B → EuclideanSpace ℂ (Fin M)) :
    stackBsVec x = WithLp.toLp 2 fun mb ↦ x mb.2 mb.1 := by rfl

/-- Coordinate evaluation of `stackBsVec`. -/
@[simp]
theorem stackBsVec_apply (x : Fin B → EuclideanSpace ℂ (Fin M)) (m : Fin M) (b : Fin B) :
    stackBsVec x (m, b) = x b m := by rfl

/-- Extract BS `b`'s component vector from an aggregated vector in `ℂ^{M × B}`. -/
def unstackBsVec (X : EuclideanSpace ℂ (Fin M × Fin B)) (b : Fin B) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun m ↦ X (m, b)

/-- Definitional unfolding of `unstackBsVec`. -/
theorem unstackBsVec_def (X : EuclideanSpace ℂ (Fin M × Fin B)) (b : Fin B) :
    unstackBsVec X b = WithLp.toLp 2 fun m ↦ X (m, b) := by rfl

/-- Coordinate evaluation of `unstackBsVec`. -/
@[simp]
theorem unstackBsVec_apply (X : EuclideanSpace ℂ (Fin M × Fin B)) (b : Fin B) (m : Fin M) :
    unstackBsVec X b m = X (m, b) := by rfl

/-- Re-stacking the unstacked BS blocks recovers the aggregated vector. -/
@[simp]
theorem stackBsVec_unstackBsVec (X : EuclideanSpace ℂ (Fin M × Fin B)) :
    stackBsVec (unstackBsVec X) = X := by
  ext ⟨m, b⟩
  simp

/-- Unstacking a stacked BS family recovers each BS block. -/
@[simp]
theorem unstackBsVec_stackBsVec (x : Fin B → EuclideanSpace ℂ (Fin M)) (b : Fin B) :
    unstackBsVec (stackBsVec x) b = x b := by
  ext m
  simp

/-- Stacking across base stations is injective. -/
theorem stackBsVec_injective : Function.Injective (stackBsVec (B := B) (M := M)) := by
  intro x y h
  funext b
  have := congrArg (fun X ↦ unstackBsVec X b) h
  simpa using this

/-- Addition commutes with `stackBsVec`. -/
@[simp]
theorem stackBsVec_add (x y : Fin B → EuclideanSpace ℂ (Fin M)) :
    stackBsVec (fun b ↦ x b + y b) = stackBsVec x + stackBsVec y := by
  ext ⟨m, b⟩; simp

/-- Subtraction commutes with `stackBsVec`. -/
@[simp]
theorem stackBsVec_sub (x y : Fin B → EuclideanSpace ℂ (Fin M)) :
    stackBsVec (fun b ↦ x b - y b) = stackBsVec x - stackBsVec y := by
  ext ⟨m, b⟩; simp

/-- Negation commutes with `stackBsVec`. -/
@[simp]
theorem stackBsVec_neg (x : Fin B → EuclideanSpace ℂ (Fin M)) :
    stackBsVec (fun b ↦ -x b) = -stackBsVec x := by
  ext ⟨m, b⟩; simp

/-- Complex scalar multiplication commutes with `stackBsVec`. -/
@[simp]
theorem stackBsVec_smul (c : ℂ) (x : Fin B → EuclideanSpace ℂ (Fin M)) :
    stackBsVec (fun b ↦ c • x b) = c • stackBsVec x := by
  ext ⟨m, b⟩; simp

/-- Real scalar multiplication commutes with `stackBsVec`. -/
@[simp]
theorem stackBsVec_real_smul (r : ℝ) (x : Fin B → EuclideanSpace ℂ (Fin M)) :
    stackBsVec (fun b ↦ r • x b) = r • stackBsVec x := by
  ext ⟨m, b⟩; simp

/-- Selection matrix `E_b` extracts BS `b`'s block from `stackBsVec x`. -/
@[simp]
theorem selectionMatrix_toEuclideanLin_stackBsVec (b : Fin B)
    (x : Fin B → EuclideanSpace ℂ (Fin M)) :
    (selectionMatrix B M b).toEuclideanLin (stackBsVec x) = x b := by
  ext m
  rw [selectionMatrix_toEuclideanLin_apply, stackBsVec_apply]

/-- Inner product of stacked BS vectors splits as a sum over BSs. -/
theorem inner_stackBsVec (x y : Fin B → EuclideanSpace ℂ (Fin M)) :
    ⟪stackBsVec x, stackBsVec y⟫_ℂ = ∑ b : Fin B, ⟪x b, y b⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
  rw [Fintype.sum_prod_type_right]
  rfl

/-- Squared Euclidean norm of a stacked BS vector equals the sum of BS-wise squared norms. -/
theorem norm_sq_stackBsVec (x : Fin B → EuclideanSpace ℂ (Fin M)) :
    ‖stackBsVec x‖ ^ 2 = ∑ b : Fin B, ‖x b‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [Fintype.sum_prod_type_right]
  rfl

/-- The aggregated uplink channel matrix `H_k = [H_{1,k}ᵀ, ..., H_{B,k}ᵀ]ᵀ ∈ ℂ^{(M×B) × N}`. -/
def aggChannel (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (k : Fin K) :
    Matrix (Fin M × Fin B) (Fin N) ℂ :=
  Matrix.of fun mb n ↦ H mb.2 k mb.1 n

/-- Definitional unfolding of `aggChannel`. -/
theorem aggChannel_def (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (k : Fin K) :
    aggChannel H k = Matrix.of fun mb n ↦ H mb.2 k mb.1 n := by rfl

/-- Entrywise formula for `aggChannel`. -/
@[simp]
theorem aggChannel_apply (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (k : Fin K)
    (mb : Fin M × Fin B) (n : Fin N) :
    aggChannel H k mb n = H mb.2 k mb.1 n := by rfl

/-- The aggregated precoder `w_g = [w_{1,g}ᵀ, ..., w_{B,g}ᵀ]ᵀ ∈ ℂ^{M×B}` for group `g`. -/
def aggPrecoder (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (g : Fin G) :
    EuclideanSpace ℂ (Fin M × Fin B) :=
  stackBsVec fun b ↦ w b g

/-- Definitional unfolding of `aggPrecoder`. -/
theorem aggPrecoder_def (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (g : Fin G) :
    aggPrecoder w g = stackBsVec fun b ↦ w b g := by rfl

/-- Coordinate evaluation of `aggPrecoder`. -/
@[simp]
theorem aggPrecoder_apply (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (g : Fin G)
    (m : Fin M) (b : Fin B) :
    aggPrecoder w g (m, b) = w b g m := by rfl

/-- Recover BS-specific precoders `{w_{b,g}}` from aggregated precoders `{w_g}`. -/
def splitPrecoder (W : Fin G → EuclideanSpace ℂ (Fin M × Fin B)) (b : Fin B) (g : Fin G) :
    EuclideanSpace ℂ (Fin M) :=
  unstackBsVec (W g) b

/-- Definitional unfolding of `splitPrecoder`. -/
theorem splitPrecoder_def (W : Fin G → EuclideanSpace ℂ (Fin M × Fin B)) (b : Fin B) (g : Fin G) :
    splitPrecoder W b g = unstackBsVec (W g) b := by rfl

/-- Coordinate evaluation of `splitPrecoder`. -/
@[simp]
theorem splitPrecoder_apply (W : Fin G → EuclideanSpace ℂ (Fin M × Fin B)) (b : Fin B) (g : Fin G)
    (m : Fin M) :
    splitPrecoder W b g m = W g (m, b) := by rfl

/-- Aggregating split precoders recovers the aggregated precoder family. -/
@[simp]
theorem aggPrecoder_splitPrecoder (W : Fin G → EuclideanSpace ℂ (Fin M × Fin B)) (g : Fin G) :
    aggPrecoder (splitPrecoder W) g = W g := by
  ext ⟨m, b⟩; simp

/-- Splitting aggregated precoders recovers each BS-specific precoder. -/
@[simp]
theorem splitPrecoder_aggPrecoder (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (b : Fin B) (g : Fin G) :
    splitPrecoder (aggPrecoder w) b g = w b g := by
  ext m; simp

/-- Selection matrix `E_b` extracts `w_{b,g}` from `aggPrecoder w g`. -/
@[simp]
theorem selectionMatrix_toEuclideanLin_aggPrecoder
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (b : Fin B) (g : Fin G) :
    (selectionMatrix B M b).toEuclideanLin (aggPrecoder w g) = w b g :=
  selectionMatrix_toEuclideanLin_stackBsVec b (fun b' ↦ w b' g)

/-- Squared norm identity `‖w_g‖² = ∑_{b ∈ B} ‖w_{b,g}‖²`. -/
theorem norm_sq_aggPrecoder (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (g : Fin G) :
    ‖aggPrecoder w g‖ ^ 2 = ∑ b : Fin B, ‖w b g‖ ^ 2 :=
  norm_sq_stackBsVec fun b ↦ w b g

/-- Fundamental aggregation identity `H_kᴴ w_g = ∑_{b ∈ B} H_{b,k}ᴴ w_{b,g}` (Section II). -/
theorem aggChannel_conjTranspose_toEuclideanLin_aggPrecoder
    (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (k : Fin K) (g : Fin G) :
    (aggChannel H k)ᴴ.toEuclideanLin (aggPrecoder w g) =
      ∑ b : Fin B, (H b k)ᴴ.toEuclideanLin (w b g) := by
  ext n
  have hlhs : ((aggChannel H k)ᴴ.toEuclideanLin (aggPrecoder w g)).ofLp n =
      ((aggChannel H k)ᴴ *ᵥ (aggPrecoder w g).ofLp) n :=
    congrFun (toEuclideanLin_ofLp _ _) n
  have hrhs : (∑ b : Fin B, (H b k)ᴴ.toEuclideanLin (w b g)).ofLp n =
      ∑ b : Fin B, ((H b k)ᴴ *ᵥ (w b g).ofLp) n := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ congrFun (toEuclideanLin_ofLp _ _) n
  rw [hlhs, hrhs]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, aggChannel_apply]
  rw [Fintype.sum_prod_type_right]
  rfl

/-- Vertical stacking of uplink effective channels: `H_k v_k = stackBsVec (fun b ↦ H_{b,k} v_k)`. -/
theorem aggChannel_toEuclideanLin_eq_stackBsVec
    (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (v : EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    (aggChannel H k).toEuclideanLin v = stackBsVec fun b ↦ (H b k).toEuclideanLin v := by
  ext ⟨m, b⟩
  have hlhs : ((aggChannel H k).toEuclideanLin v).ofLp (m, b) =
      (aggChannel H k *ᵥ v.ofLp) (m, b) :=
    congrFun (toEuclideanLin_ofLp _ _) (m, b)
  have hrhs : (stackBsVec fun b' ↦ (H b' k).toEuclideanLin v).ofLp (m, b) =
      (H b k *ᵥ v.ofLp) m :=
    congrFun (toEuclideanLin_ofLp _ _) m
  rw [hlhs, hrhs]
  simp [Matrix.mulVec, dotProduct]

/-- Inner product identity `⟪v, H_kᴴ w_g⟫ = ⟪H_k v, w_g⟫ = ∑_b ⟪H_{b,k} v, w_{b,g}⟫`. -/
theorem inner_aggChannel_conjTranspose_aggPrecoder
    (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : EuclideanSpace ℂ (Fin N)) (k : Fin K) (g : Fin G) :
    ⟪v, (aggChannel H k)ᴴ.toEuclideanLin (aggPrecoder w g)⟫_ℂ =
      ∑ b : Fin B, ⟪(H b k).toEuclideanLin v, w b g⟫_ℂ := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    aggChannel_toEuclideanLin_eq_stackBsVec, aggPrecoder_def, inner_stackBsVec]

/-- Effective downlink channel `∑_b H_{b,k}ᴴ w_{b,g} = H_kᴴ w_g ∈ ℂ^N`. -/
noncomputable def effDownlinkChannel (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (k : Fin K) (g : Fin G) :
    EuclideanSpace ℂ (Fin N) :=
  (aggChannel H k)ᴴ.toEuclideanLin (aggPrecoder w g)

/-- Definitional unfolding of `effDownlinkChannel`. -/
theorem effDownlinkChannel_def (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (k : Fin K) (g : Fin G) :
    effDownlinkChannel H w k g = (aggChannel H k)ᴴ.toEuclideanLin (aggPrecoder w g) := by rfl

/-- Decomposition of `effDownlinkChannel` as a sum over base stations. -/
theorem effDownlinkChannel_eq_sum (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (k : Fin K) (g : Fin G) :
    effDownlinkChannel H w k g = ∑ b : Fin B, (H b k)ᴴ.toEuclideanLin (w b g) :=
  aggChannel_conjTranspose_toEuclideanLin_aggPrecoder H w k g

/-- UE-specific effective uplink channel `h_{b,k} = H_{b,k} v_k ∈ ℂ^M` (Section II-A, UL-1). -/
noncomputable def effUplinkChannel (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (b : Fin B) (k : Fin K) :
    EuclideanSpace ℂ (Fin M) :=
  (H b k).toEuclideanLin (v k)

/-- Definitional unfolding of `effUplinkChannel`. -/
theorem effUplinkChannel_def (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (b : Fin B) (k : Fin K) :
    effUplinkChannel H v b k = (H b k).toEuclideanLin (v k) := by rfl

/-- Aggregated effective uplink channel `H_k v_k ∈ ℂ^{M×B}`. -/
noncomputable def aggEffUplinkChannel (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    EuclideanSpace ℂ (Fin M × Fin B) :=
  (aggChannel H k).toEuclideanLin (v k)

/-- Definitional unfolding of `aggEffUplinkChannel`. -/
theorem aggEffUplinkChannel_def (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    aggEffUplinkChannel H v k = (aggChannel H k).toEuclideanLin (v k) := by rfl

/-- Stacking formula expressing `aggEffUplinkChannel` in terms of BS-specific effective channels. -/
theorem aggEffUplinkChannel_eq_stackBsVec (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    aggEffUplinkChannel H v k = stackBsVec fun b ↦ effUplinkChannel H v b k :=
  aggChannel_toEuclideanLin_eq_stackBsVec H (v k) k

/-- Group-specific effective uplink channel `f_{b,g} = ∑_{k ∈ K_g} ω_k H_{b,k} v_k ∈ ℂ^M`
(Section II-A, UL-2). -/
noncomputable def groupEffUplinkChannel (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (ω : Fin K → ℝ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (b : Fin B) (g : Fin G) :
    EuclideanSpace ℂ (Fin M) :=
  ∑ k ∈ groupMembers groupOf g, (ω k : ℂ) • effUplinkChannel H v b k

/-- Definitional unfolding of `groupEffUplinkChannel`. -/
theorem groupEffUplinkChannel_def (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (ω : Fin K → ℝ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (b : Fin B) (g : Fin G) :
    groupEffUplinkChannel H groupOf ω v b g =
      ∑ k ∈ groupMembers groupOf g, (ω k : ℂ) • effUplinkChannel H v b k := by rfl

end Aggregation

section MetricsAndObjectives

variable {B K G M N : ℕ}

/-- Per-BS transmit power feasibility `∑_{g ∈ G} ‖w_{b,g}‖² ≤ ρ_BS` for all `b ∈ B`. -/
def perBsPowerFeasible (ρBs : ℝ) (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) : Prop :=
  ∀ b : Fin B, ∑ g : Fin G, ‖w b g‖ ^ 2 ≤ ρBs

/-- Characterization of `perBsPowerFeasible`. -/
theorem perBsPowerFeasible_iff (ρBs : ℝ) (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) :
    perBsPowerFeasible ρBs w ↔ ∀ b : Fin B, ∑ g : Fin G, ‖w b g‖ ^ 2 ≤ ρBs := by rfl

/-- Signal-to-interference-plus-noise ratio `γ_k` of UE `k` (`eq:SINR_k`). -/
noncomputable def sinr (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (σSq : ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) : ℝ :=
  ‖⟪v k, effDownlinkChannel H w k (groupOf k)⟫_ℂ‖ ^ 2 /
    ((∑ g ∈ Finset.univ.erase (groupOf k), ‖⟪v k, effDownlinkChannel H w k g⟫_ℂ‖ ^ 2) +
      σSq * ‖v k‖ ^ 2)

/-- Definitional unfolding of `sinr`. -/
theorem sinr_def (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (σSq : ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    sinr H groupOf σSq w v k =
      ‖⟪v k, effDownlinkChannel H w k (groupOf k)⟫_ℂ‖ ^ 2 /
        ((∑ g ∈ Finset.univ.erase (groupOf k), ‖⟪v k, effDownlinkChannel H w k g⟫_ℂ‖ ^ 2) +
          σSq * ‖v k‖ ^ 2) := by rfl

/-- Multicast rate `R_g = min_{k ∈ K_g} log₂(1 + γ_k)` of group `g` (`eq:R`), defaulting to `0`
when `K_g` is empty. -/
noncomputable def groupRate (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (σSq : ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (g : Fin G) : ℝ :=
  if h : (groupMembers groupOf g).Nonempty then
    (groupMembers groupOf g).inf' h fun k ↦ Real.logb 2 (1 + sinr H groupOf σSq w v k)
  else 0

/-- Simplification of `groupRate` when group `g` is nonempty. -/
theorem groupRate_of_nonempty (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (σSq : ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (g : Fin G)
    (hg : (groupMembers groupOf g).Nonempty) :
    groupRate H groupOf σSq w v g =
      (groupMembers groupOf g).inf' hg fun k ↦ Real.logb 2 (1 + sinr H groupOf σSq w v k) := by
  simp [groupRate, hg]

/-- Sum-group rate `R = ∑_{g ∈ G} R_g` (Section II). -/
noncomputable def sumGroupRate (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (σSq : ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) : ℝ :=
  ∑ g : Fin G, groupRate H groupOf σSq w v g

/-- Definitional unfolding of `sumGroupRate`. -/
theorem sumGroupRate_def (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (σSq : ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) :
    sumGroupRate H groupOf σSq w v = ∑ g : Fin G, groupRate H groupOf σSq w v g := by rfl

/-- Mean squared error `MSE_k` of UE `k` (`eq:MSE_k`). -/
noncomputable def mse (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (σSq : ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) : ℝ :=
  (∑ g : Fin G, ‖⟪v k, effDownlinkChannel H w k g⟫_ℂ‖ ^ 2) -
    2 * Complex.re ⟪v k, effDownlinkChannel H w k (groupOf k)⟫_ℂ +
    σSq * ‖v k‖ ^ 2 + 1

/-- Definitional unfolding of `mse`. -/
theorem mse_def (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (σSq : ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    mse H groupOf σSq w v k =
      (∑ g : Fin G, ‖⟪v k, effDownlinkChannel H w k g⟫_ℂ‖ ^ 2) -
        2 * Complex.re ⟪v k, effDownlinkChannel H w k (groupOf k)⟫_ℂ +
        σSq * ‖v k‖ ^ 2 + 1 := by rfl

/-- Rewrite `MSE_k` using the aggregated effective uplink channel `H_k v_k` and aggregated precoders
`w_g`. -/
theorem mse_eq_agg_precoder (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (σSq : ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    mse H groupOf σSq w v k =
      (∑ g : Fin G, ‖⟪aggEffUplinkChannel H v k, aggPrecoder w g⟫_ℂ‖ ^ 2) -
        2 * Complex.re ⟪aggEffUplinkChannel H v k, aggPrecoder w (groupOf k)⟫_ℂ +
        σSq * ‖v k‖ ^ 2 + 1 := by
  have hinner : ∀ g : Fin G,
      ⟪v k, effDownlinkChannel H w k g⟫_ℂ = ⟪aggEffUplinkChannel H v k, aggPrecoder w g⟫_ℂ := by
    intro g
    rw [effDownlinkChannel_def, aggEffUplinkChannel_def,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  simp [mse_def, hinner]

/-- Sum-group MSE objective `∑_{g ∈ G} max_{k ∈ K_g} MSE_k` (`eq:probForHi`), defaulting to `0` on
empty groups. -/
noncomputable def sumGroupMse (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (σSq : ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) : ℝ :=
  ∑ g : Fin G,
    if h : (groupMembers groupOf g).Nonempty then
      (groupMembers groupOf g).sup' h fun k ↦ mse H groupOf σSq w v k
    else 0

/-- Simplification of `sumGroupMse` when every multicast group is nonempty. -/
theorem sumGroupMse_of_nonempty (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (σSq : ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N))
    (hG : ∀ g : Fin G, (groupMembers groupOf g).Nonempty) :
    sumGroupMse H groupOf σSq w v =
      ∑ g : Fin G, (groupMembers groupOf g).sup' (hG g) fun k ↦ mse H groupOf σSq w v k := by
  unfold sumGroupMse
  refine Finset.sum_congr rfl fun g _ ↦ by simp [hG g]

/-- Weighted sum MSE objective `∑_{k ∈ K} ω_k MSE_k` (`eq:EqvprobForHi`). -/
noncomputable def weightedSumMse (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (σSq : ℝ) (ω : Fin K → ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) : ℝ :=
  ∑ k : Fin K, ω k * mse H groupOf σSq w v k

/-- Definitional unfolding of `weightedSumMse`. -/
theorem weightedSumMse_def (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (σSq : ℝ) (ω : Fin K → ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) :
    weightedSumMse H groupOf σSq ω w v = ∑ k : Fin K, ω k * mse H groupOf σSq w v k := by rfl

/-- Lagrangian of the combiner subproblem (`eq:lag_ue`). -/
noncomputable def combinerLagrangian (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (σSq : ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N))
    (t : Fin G → ℝ) (μ : Fin K → ℝ) : ℝ :=
  (∑ g : Fin G, t g) + ∑ k : Fin K, μ k * (mse H groupOf σSq w v k - t (groupOf k))

/-- Definitional unfolding of `combinerLagrangian`. -/
theorem combinerLagrangian_def (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (σSq : ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N))
    (t : Fin G → ℝ) (μ : Fin K → ℝ) :
    combinerLagrangian H groupOf σSq w v t μ =
      (∑ g : Fin G, t g) + ∑ k : Fin K, μ k * (mse H groupOf σSq w v k - t (groupOf k)) := by rfl

/-- Lagrangian of the sum-group MSE precoder subproblem (`eq:lagr_bs`). -/
noncomputable def sumGroupPrecoderLagrangian (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (σSq ρBs : ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N))
    (t : Fin G → ℝ) (μ : Fin K → ℝ) (lam : Fin B → ℝ) : ℝ :=
  (∑ g : Fin G, t g) +
    (∑ k : Fin K, μ k * (mse H groupOf σSq w v k - t (groupOf k))) +
    ∑ b : Fin B, lam b * ((∑ g : Fin G, ‖w b g‖ ^ 2) - ρBs)

/-- Definitional unfolding of `sumGroupPrecoderLagrangian`. -/
theorem sumGroupPrecoderLagrangian_def (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (σSq ρBs : ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N))
    (t : Fin G → ℝ) (μ : Fin K → ℝ) (lam : Fin B → ℝ) :
    sumGroupPrecoderLagrangian H groupOf σSq ρBs w v t μ lam =
      (∑ g : Fin G, t g) +
        (∑ k : Fin K, μ k * (mse H groupOf σSq w v k - t (groupOf k))) +
        ∑ b : Fin B, lam b * ((∑ g : Fin G, ‖w b g‖ ^ 2) - ρBs) := by rfl

/-- Lagrangian of the weighted sum MSE precoder subproblem (`eq:lagbsmse`). -/
noncomputable def weightedSumMseLagrangian (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (σSq ρBs : ℝ) (ω : Fin K → ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (lam : Fin B → ℝ) : ℝ :=
  weightedSumMse H groupOf σSq ω w v +
    ∑ b : Fin B, lam b * ((∑ g : Fin G, ‖w b g‖ ^ 2) - ρBs)

/-- Definitional unfolding of `weightedSumMseLagrangian`. -/
theorem weightedSumMseLagrangian_def (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (σSq ρBs : ℝ) (ω : Fin K → ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (lam : Fin B → ℝ) :
    weightedSumMseLagrangian H groupOf σSq ρBs ω w v lam =
      weightedSumMse H groupOf σSq ω w v +
        ∑ b : Fin B, lam b * ((∑ g : Fin G, ‖w b g‖ ^ 2) - ρBs) := by rfl

end MetricsAndObjectives

end Papers.arxiv_2211_07172

end
