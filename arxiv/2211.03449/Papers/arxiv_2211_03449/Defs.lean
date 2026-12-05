module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Ali Sedaghat, Ali Bereyhi, Saba
   Asaad, Ralf R. Mueller, "How to Coordinate Edge Devices for Over-the-Air Federated
   Learning?", arXiv:2211.03449 (v1), https://arxiv.org/abs/2211.03449. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.PosDef

/-!
# Core Definitions for Over-the-Air Federated Learning Device Coordination

Core mathematical objects and optimality formulations for device coordination in multi-antenna
over-the-air federated learning (OTA-FL), formalized on `EuclideanSpace ℂ (Fin N)` and
`Matrix (Fin N) (Fin L) ℂ`.

## Main declarations

* `Papers.«arxiv-2211.03449».conjVec`, `Papers.«arxiv-2211.03449».bilinearPair`: entrywise
  complex conjugation and the transpose bilinear pairing `mᵀ h` on `EuclideanSpace ℂ (Fin N)`.
* `Papers.«arxiv-2211.03449».channelMatrix`, `Papers.«arxiv-2211.03449».subChannelMatrix`,
  `Papers.«arxiv-2211.03449».gramConj`: channel matrix `H`, column-restricted submatrix `H_S`, and
  the conjugated Gram matrix `H_Sᵀ H_S*`.
* `Papers.«arxiv-2211.03449».PowerFeasible`, `Papers.«arxiv-2211.03449».maxPowerSet`,
  `Papers.«arxiv-2211.03449».aggrError`: transmit power constraint, maximum-power device subset,
  and deterministic MSE aggregation error `‖B Hᵀ m - φ‖² + σ² ‖m‖²`.
* `Papers.«arxiv-2211.03449».IsMMSEOptimal`, `Papers.«arxiv-2211.03449».IsZFFeasible`,
  `Papers.«arxiv-2211.03449».IsZFOptimal`: MMSE coordination, feasible zero-forcing setting, and
  optimal zero-forcing coordination.
* `Papers.«arxiv-2211.03449».subsetReceiver`, `Papers.«arxiv-2211.03449».mmseSubsetReceiver`,
  `Papers.«arxiv-2211.03449».zfSubsetReceiver`,
  `Papers.«arxiv-2211.03449».IsMMSEFeasibleSetting`: subset-induced receivers and feasible MMSE
  settings.

## Source correspondence

Corresponds to `CoordinationOTAFL.tex` (`arXiv:2211.03449v1`),
Sections II–VI (`eq:Aggr_Err1`, `eq:Aggr_error`, `MMSE_problem`, `ZF_problem`, `def:1`, `def:2`).
-/

public section

namespace Papers.arxiv_2211_03449

open Matrix
open scoped ComplexOrder InnerProductSpace

section VectorAlgebra

variable {N : ℕ}

/-- Entrywise complex conjugate on `EuclideanSpace ℂ (Fin N)`. -/
noncomputable def conjVec (x : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (star (WithLp.ofLp x))

lemma conjVec_def :
    conjVec (N := N) = fun x ↦ WithLp.toLp 2 (star (WithLp.ofLp x)) := by
  rfl

@[simp]
lemma conjVec_apply (x : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    conjVec x i = star (x i) := by
  rfl

@[simp]
lemma conjVec_conjVec (x : EuclideanSpace ℂ (Fin N)) :
    conjVec (conjVec x) = x := by
  ext i
  simp

@[simp]
lemma conjVec_zero : conjVec (0 : EuclideanSpace ℂ (Fin N)) = 0 := by
  ext i
  simp

@[simp]
lemma conjVec_add (x y : EuclideanSpace ℂ (Fin N)) :
    conjVec (x + y) = conjVec x + conjVec y := by
  ext i
  simp

@[simp]
lemma conjVec_sub (x y : EuclideanSpace ℂ (Fin N)) :
    conjVec (x - y) = conjVec x - conjVec y := by
  ext i
  simp

@[simp]
lemma conjVec_neg (x : EuclideanSpace ℂ (Fin N)) :
    conjVec (-x) = -conjVec x := by
  ext i
  simp

@[simp]
lemma conjVec_smul (c : ℂ) (x : EuclideanSpace ℂ (Fin N)) :
    conjVec (c • x) = star c • conjVec x := by
  ext i
  simp

@[simp]
lemma norm_conjVec (x : EuclideanSpace ℂ (Fin N)) :
    ‖conjVec x‖ = ‖x‖ := by
  simp only [EuclideanSpace.norm_eq, conjVec_apply, norm_star]

lemma norm_sq_conjVec (x : EuclideanSpace ℂ (Fin N)) :
    ‖conjVec x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_conjVec]

lemma conjVec_inj {x y : EuclideanSpace ℂ (Fin N)} :
    conjVec x = conjVec y ↔ x = y :=
  ⟨fun h ↦ by simpa using congrArg conjVec h, congrArg conjVec⟩

/-- Transpose bilinear pairing `mᵀ h = ∑ i, m i * h i` on `EuclideanSpace ℂ (Fin N)`. -/
def bilinearPair (m h : EuclideanSpace ℂ (Fin N)) : ℂ :=
  ∑ i : Fin N, m i * h i

lemma bilinearPair_def (m h : EuclideanSpace ℂ (Fin N)) :
    bilinearPair m h = ∑ i : Fin N, m i * h i := by
  rfl

lemma bilinearPair_eq_dotProduct (m h : EuclideanSpace ℂ (Fin N)) :
    bilinearPair m h = WithLp.ofLp m ⬝ᵥ WithLp.ofLp h := by
  rfl

lemma bilinearPair_comm (m h : EuclideanSpace ℂ (Fin N)) :
    bilinearPair m h = bilinearPair h m := by
  simp only [bilinearPair_def, mul_comm]

lemma bilinearPair_eq_inner_conjVec_left (m h : EuclideanSpace ℂ (Fin N)) :
    bilinearPair m h = ⟪conjVec m, h⟫_ℂ := by
  simp only [bilinearPair_def, PiLp.inner_apply, RCLike.inner_apply, conjVec_apply,
    starRingEnd_apply, star_star, mul_comm]

lemma bilinearPair_eq_inner_conjVec_right (m h : EuclideanSpace ℂ (Fin N)) :
    bilinearPair m h = ⟪conjVec h, m⟫_ℂ := by
  rw [bilinearPair_comm, bilinearPair_eq_inner_conjVec_left]

@[simp]
lemma bilinearPair_conjVec_left (x y : EuclideanSpace ℂ (Fin N)) :
    bilinearPair (conjVec x) y = ⟪x, y⟫_ℂ := by
  rw [bilinearPair_eq_inner_conjVec_left, conjVec_conjVec]

lemma bilinearPair_conjVec_self (x : EuclideanSpace ℂ (Fin N)) :
    bilinearPair (conjVec x) x = (‖x‖ ^ 2 : ℂ) := by
  rw [bilinearPair_conjVec_left, inner_self_eq_norm_sq_to_K]
  simp

@[simp]
lemma bilinearPair_zero_left (h : EuclideanSpace ℂ (Fin N)) :
    bilinearPair 0 h = 0 := by
  simp [bilinearPair_def]

@[simp]
lemma bilinearPair_zero_right (m : EuclideanSpace ℂ (Fin N)) :
    bilinearPair m 0 = 0 := by
  simp [bilinearPair_def]

@[simp]
lemma bilinearPair_add_left (m₁ m₂ h : EuclideanSpace ℂ (Fin N)) :
    bilinearPair (m₁ + m₂) h = bilinearPair m₁ h + bilinearPair m₂ h := by
  simp [bilinearPair_def, add_mul, Finset.sum_add_distrib]

@[simp]
lemma bilinearPair_add_right (m h₁ h₂ : EuclideanSpace ℂ (Fin N)) :
    bilinearPair m (h₁ + h₂) = bilinearPair m h₁ + bilinearPair m h₂ := by
  simp [bilinearPair_def, mul_add, Finset.sum_add_distrib]

@[simp]
lemma bilinearPair_sub_left (m₁ m₂ h : EuclideanSpace ℂ (Fin N)) :
    bilinearPair (m₁ - m₂) h = bilinearPair m₁ h - bilinearPair m₂ h := by
  simp [bilinearPair_def, sub_mul, Finset.sum_sub_distrib]

@[simp]
lemma bilinearPair_sub_right (m h₁ h₂ : EuclideanSpace ℂ (Fin N)) :
    bilinearPair m (h₁ - h₂) = bilinearPair m h₁ - bilinearPair m h₂ := by
  simp [bilinearPair_def, mul_sub, Finset.sum_sub_distrib]

@[simp]
lemma bilinearPair_neg_left (m h : EuclideanSpace ℂ (Fin N)) :
    bilinearPair (-m) h = -bilinearPair m h := by
  simp [bilinearPair_def]

@[simp]
lemma bilinearPair_neg_right (m h : EuclideanSpace ℂ (Fin N)) :
    bilinearPair m (-h) = -bilinearPair m h := by
  simp [bilinearPair_def]

@[simp]
lemma bilinearPair_smul_left (c : ℂ) (m h : EuclideanSpace ℂ (Fin N)) :
    bilinearPair (c • m) h = c * bilinearPair m h := by
  simp [bilinearPair_def, mul_assoc, Finset.mul_sum]

@[simp]
lemma bilinearPair_smul_right (c : ℂ) (m h : EuclideanSpace ℂ (Fin N)) :
    bilinearPair m (c • h) = c * bilinearPair m h := by
  rw [bilinearPair_comm, bilinearPair_smul_left, bilinearPair_comm]

lemma bilinearPair_sum_left {ι : Type*} (s : Finset ι)
    (v : ι → EuclideanSpace ℂ (Fin N)) (h : EuclideanSpace ℂ (Fin N)) :
    bilinearPair (∑ i ∈ s, v i) h = ∑ i ∈ s, bilinearPair (v i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

lemma bilinearPair_sum_right {ι : Type*} (m : EuclideanSpace ℂ (Fin N))
    (s : Finset ι) (v : ι → EuclideanSpace ℂ (Fin N)) :
    bilinearPair m (∑ i ∈ s, v i) = ∑ i ∈ s, bilinearPair m (v i) := by
  rw [bilinearPair_comm, bilinearPair_sum_left]
  simp_rw [bilinearPair_comm]

lemma norm_bilinearPair_le (m h : EuclideanSpace ℂ (Fin N)) :
    ‖bilinearPair m h‖ ≤ ‖m‖ * ‖h‖ := by
  rw [bilinearPair_eq_inner_conjVec_left]
  calc
    ‖⟪conjVec m, h⟫_ℂ‖ ≤ ‖conjVec m‖ * ‖h‖ := norm_inner_le_norm _ _
    _ = ‖m‖ * ‖h‖ := by rw [norm_conjVec]

end VectorAlgebra

section ChannelMatrices

variable {N L : ℕ}

/-- The `N × L` complex channel matrix `H = [h₁, …, h_L]` with columns `h ℓ`. -/
def channelMatrix (h : Fin L → EuclideanSpace ℂ (Fin N)) : Matrix (Fin N) (Fin L) ℂ :=
  Matrix.of fun i ℓ ↦ h ℓ i

lemma channelMatrix_def (h : Fin L → EuclideanSpace ℂ (Fin N)) :
    channelMatrix h = Matrix.of fun i ℓ ↦ h ℓ i := by
  rfl

@[simp]
lemma channelMatrix_apply (h : Fin L → EuclideanSpace ℂ (Fin N)) (i : Fin N) (ℓ : Fin L) :
    channelMatrix h i ℓ = h ℓ i := by
  rfl

/-- The column-restricted channel matrix `H_S : Matrix (Fin N) S ℂ` for a subset `S`. -/
def subChannelMatrix (h : Fin L → EuclideanSpace ℂ (Fin N)) (S : Finset (Fin L)) :
    Matrix (Fin N) S ℂ :=
  Matrix.of fun i ℓ ↦ h ℓ.1 i

lemma subChannelMatrix_def (h : Fin L → EuclideanSpace ℂ (Fin N)) (S : Finset (Fin L)) :
    subChannelMatrix h S = Matrix.of fun i ℓ ↦ h ℓ.1 i := by
  rfl

@[simp]
lemma subChannelMatrix_apply (h : Fin L → EuclideanSpace ℂ (Fin N)) (S : Finset (Fin L))
    (i : Fin N) (ℓ : S) :
    subChannelMatrix h S i ℓ = h ℓ.1 i := by
  rfl

/-- The conjugated Gram matrix `H_Sᵀ H_S*` on subset `S`. -/
def gramConj (h : Fin L → EuclideanSpace ℂ (Fin N)) (S : Finset (Fin L)) : Matrix S S ℂ :=
  (subChannelMatrix h S)ᵀ * (subChannelMatrix h S).map star

lemma gramConj_def (h : Fin L → EuclideanSpace ℂ (Fin N)) (S : Finset (Fin L)) :
    gramConj h S = (subChannelMatrix h S)ᵀ * (subChannelMatrix h S).map star := by
  rfl

@[simp]
lemma gramConj_apply (h : Fin L → EuclideanSpace ℂ (Fin N)) (S : Finset (Fin L)) (i j : S) :
    gramConj h S i j = ∑ n : Fin N, h i.1 n * star (h j.1 n) := by
  simp [gramConj_def, Matrix.mul_apply]

lemma gramConj_eq_transpose_gram (h : Fin L → EuclideanSpace ℂ (Fin N)) (S : Finset (Fin L)) :
    gramConj h S = (Matrix.gram ℂ (fun x : S ↦ h x.1))ᵀ := by
  ext i j
  simp [gramConj_apply, Matrix.gram_apply, PiLp.inner_apply, RCLike.inner_apply]

lemma posSemidef_gramConj (h : Fin L → EuclideanSpace ℂ (Fin N)) (S : Finset (Fin L)) :
    (gramConj h S).PosSemidef := by
  rw [gramConj_eq_transpose_gram]
  exact (Matrix.posSemidef_gram ℂ (fun x : S ↦ h x.1)).transpose

lemma posDef_gramConj_iff (h : Fin L → EuclideanSpace ℂ (Fin N)) (S : Finset (Fin L)) :
    (gramConj h S).PosDef ↔ LinearIndependent ℂ (fun x : S ↦ h x.1) := by
  rw [gramConj_eq_transpose_gram, Matrix.PosDef.transpose_iff,
    Matrix.posDef_gram_iff_linearIndependent]

lemma isUnit_gramConj_of_linearIndependent {h : Fin L → EuclideanSpace ℂ (Fin N)}
    {S : Finset (Fin L)} (hli : LinearIndependent ℂ (fun x : S ↦ h x.1)) :
    IsUnit (gramConj h S) :=
  ((posDef_gramConj_iff h S).mpr hli).isUnit

lemma posDef_gramConj_add_smul (h : Fin L → EuclideanSpace ℂ (Fin N)) (S : Finset (Fin L))
    {reg : ℝ} (hreg : 0 < reg) :
    (gramConj h S + (reg : ℂ) • (1 : Matrix S S ℂ)).PosDef := by
  have hregC : (0 : ℂ) < (reg : ℂ) := by
    rw [RCLike.pos_iff]
    exact ⟨by simpa using hreg, rfl⟩
  have h1 : ((reg : ℂ) • (1 : Matrix S S ℂ)).PosDef := Matrix.PosDef.one.smul hregC
  exact h1.posSemidef_add (posSemidef_gramConj h S)

lemma isUnit_gramConj_add_smul (h : Fin L → EuclideanSpace ℂ (Fin N)) (S : Finset (Fin L))
    {reg : ℝ} (hreg : 0 < reg) :
    IsUnit (gramConj h S + (reg : ℂ) • (1 : Matrix S S ℂ)) :=
  (posDef_gramConj_add_smul h S hreg).isUnit

lemma bilinearPair_subChannelConj_mulVec (h : Fin L → EuclideanSpace ℂ (Fin N))
    (S : Finset (Fin L)) (v : S → ℂ) (ℓ : Fin L) :
    bilinearPair (WithLp.toLp 2 (((subChannelMatrix h S).map star) *ᵥ v)) (h ℓ) =
      ∑ j : S, v j * ⟪h j.1, h ℓ⟫_ℂ := by
  simp only [bilinearPair_def, Matrix.mulVec, dotProduct, Matrix.map_apply,
    subChannelMatrix_apply, PiLp.inner_apply, RCLike.inner_apply]
  calc
    ∑ i : Fin N, (∑ j : S, star (h j.1 i) * v j) * h ℓ i
      = ∑ i : Fin N, ∑ j : S, (v j * (star (h j.1 i) * h ℓ i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = ∑ j : S, ∑ i : Fin N, v j * (star (h j.1 i) * h ℓ i) := Finset.sum_comm
    _ = ∑ j : S, v j * ∑ i : Fin N, star (h j.1 i) * h ℓ i := by
        refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]
    _ = ∑ j : S, v j * ∑ i : Fin N, h ℓ i * star (h j.1 i) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

lemma subChannelMatrix_transpose_mulVec (h : Fin L → EuclideanSpace ℂ (Fin N))
    (S : Finset (Fin L)) (m : EuclideanSpace ℂ (Fin N)) (i : S) :
    ((subChannelMatrix h S)ᵀ *ᵥ WithLp.ofLp m) i = bilinearPair m (h i.1) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, subChannelMatrix_apply,
    bilinearPair_def]
  refine Finset.sum_congr rfl fun n _ ↦ mul_comm _ _

lemma norm_sq_subChannelConj_mulVec (h : Fin L → EuclideanSpace ℂ (Fin N))
    (S : Finset (Fin L)) (v : S → ℂ) :
    ‖WithLp.toLp 2 (((subChannelMatrix h S).map star) *ᵥ v)‖ ^ 2 =
      (star v ⬝ᵥ (gramConj h S *ᵥ v)).re := by
  have hinner :
      ((‖(WithLp.toLp 2 (((subChannelMatrix h S).map star) *ᵥ v) :
        EuclideanSpace ℂ (Fin N))‖ ^ 2 : ℝ) : ℂ) =
        star v ⬝ᵥ (gramConj h S *ᵥ v) := by
    let w : EuclideanSpace ℂ (Fin N) :=
      WithLp.toLp 2 (((subChannelMatrix h S).map star) *ᵥ v)
    have hnorm : ((‖w‖ ^ 2 : ℝ) : ℂ) = ⟪w, w⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w]
      simp [Complex.ofReal_pow]
    change ((‖w‖ ^ 2 : ℝ) : ℂ) = _
    rw [hnorm, PiLp.inner_apply]
    simp only [w, RCLike.inner_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      subChannelMatrix_apply, gramConj_apply, Pi.star_apply]
    have hstar :
        ∀ i : Fin N,
          star (∑ j : S, star (h j.1 i) * v j) = ∑ j : S, h j.1 i * star (v j) := by
      intro i
      simp [mul_comm]
    calc
      ∑ i : Fin N, (∑ j : S, star (h j.1 i) * v j) *
          star (∑ k : S, star (h k.1 i) * v k)
        = ∑ i : Fin N, ∑ k : S, ∑ j : S,
            star (v k) * (h k.1 i * star (h j.1 i)) * v j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hstar i, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = ∑ k : S, star (v k) * ∑ j : S, (∑ i : Fin N, h k.1 i * star (h j.1 i)) * v j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
  simpa only [Complex.ofReal_re] using congrArg Complex.re hinner

end ChannelMatrices

section CoordinationFormulations

variable {N L : ℕ}

/-- Transmit power constraint: `|b_ℓ|² ≤ P` for every edge device `ℓ`. -/
def PowerFeasible (P : ℝ) (b : Fin L → ℂ) : Prop :=
  ∀ ℓ : Fin L, ‖b ℓ‖ ^ 2 ≤ P

lemma powerFeasible_def (P : ℝ) (b : Fin L → ℂ) :
    PowerFeasible P b = ∀ ℓ : Fin L, ‖b ℓ‖ ^ 2 ≤ P := by
  rfl

@[simp]
lemma powerFeasible_iff {P : ℝ} {b : Fin L → ℂ} :
    PowerFeasible P b ↔ ∀ ℓ : Fin L, ‖b ℓ‖ ^ 2 ≤ P := by
  rfl

/-- The subset of devices transmitting at maximum power `P`. -/
noncomputable def maxPowerSet (P : ℝ) (b : Fin L → ℂ) : Finset (Fin L) := by
  classical
  exact Finset.univ.filter fun ℓ ↦ ‖b ℓ‖ ^ 2 = P

lemma maxPowerSet_def (P : ℝ) (b : Fin L → ℂ) :
    maxPowerSet P b = @Finset.filter (Fin L) (fun ℓ ↦ ‖b ℓ‖ ^ 2 = P)
      (Classical.decPred _) Finset.univ := by
  rfl

@[simp]
lemma mem_maxPowerSet {P : ℝ} {b : Fin L → ℂ} {ℓ : Fin L} :
    ℓ ∈ maxPowerSet P b ↔ ‖b ℓ‖ ^ 2 = P := by
  classical
  simp [maxPowerSet]

/-- Deterministic aggregation MSE:
`ε(m, b) = ∑ ℓ, |mᵀ h_ℓ b_ℓ - φ_ℓ|² + σ² ‖m‖²`. -/
noncomputable def aggrError (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (σSq : ℝ) (m : EuclideanSpace ℂ (Fin N)) (b : Fin L → ℂ) : ℝ :=
  ∑ ℓ : Fin L, ‖bilinearPair m (h ℓ) * b ℓ - phi ℓ‖ ^ 2 + σSq * ‖m‖ ^ 2

lemma aggrError_def (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (σSq : ℝ) (m : EuclideanSpace ℂ (Fin N)) (b : Fin L → ℂ) :
    aggrError h phi σSq m b =
      ∑ ℓ : Fin L, ‖bilinearPair m (h ℓ) * b ℓ - phi ℓ‖ ^ 2 + σSq * ‖m‖ ^ 2 := by
  rfl

@[simp]
lemma aggrError_apply (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (σSq : ℝ) (m : EuclideanSpace ℂ (Fin N)) (b : Fin L → ℂ) :
    aggrError h phi σSq m b =
      ∑ ℓ : Fin L, ‖bilinearPair m (h ℓ) * b ℓ - phi ℓ‖ ^ 2 + σSq * ‖m‖ ^ 2 := by
  rfl

lemma aggrError_nonneg {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ}
    {σSq : ℝ} (hσ : 0 ≤ σSq) (m : EuclideanSpace ℂ (Fin N)) (b : Fin L → ℂ) :
    0 ≤ aggrError h phi σSq m b := by
  rw [aggrError_def]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg hσ (sq_nonneg _))

/-- Matrix-norm representation `‖B Hᵀ m - φ‖² + σ² ‖m‖²` of `aggrError`. -/
lemma aggrError_eq_matrix_norm_sq (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (σSq : ℝ) (m : EuclideanSpace ℂ (Fin N)) (b : Fin L → ℂ) :
    aggrError h phi σSq m b =
      ‖(WithLp.toLp 2 ((Matrix.diagonal b * (channelMatrix h)ᵀ) *ᵥ WithLp.ofLp m - phi) :
        EuclideanSpace ℂ (Fin L))‖ ^ 2 + σSq * ‖m‖ ^ 2 := by
  let vec : EuclideanSpace ℂ (Fin L) :=
    WithLp.toLp 2 ((Matrix.diagonal b * (channelMatrix h)ᵀ) *ᵥ WithLp.ofLp m - phi)
  change aggrError h phi σSq m b = ‖vec‖ ^ 2 + σSq * ‖m‖ ^ 2
  rw [aggrError_def, EuclideanSpace.norm_sq_eq vec]
  refine congrArg (· + σSq * ‖m‖ ^ 2) (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
  have hrow : ((Matrix.diagonal b * (channelMatrix h)ᵀ) *ᵥ WithLp.ofLp m) ℓ =
      bilinearPair m (h ℓ) * b ℓ := by
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
      bilinearPair_def, mul_comm, mul_left_comm, ← Finset.mul_sum]
  simp [vec, hrow]

/-- MMSE coordination: `(m, b)` minimizes `aggrError` subject to `PowerFeasible P b`. -/
def IsMMSEOptimal (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P σSq : ℝ) (m : EuclideanSpace ℂ (Fin N)) (b : Fin L → ℂ) : Prop :=
  PowerFeasible P b ∧
    ∀ (m' : EuclideanSpace ℂ (Fin N)) (b' : Fin L → ℂ),
      PowerFeasible P b' → aggrError h phi σSq m b ≤ aggrError h phi σSq m' b'

lemma isMMSEOptimal_def (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P σSq : ℝ) (m : EuclideanSpace ℂ (Fin N)) (b : Fin L → ℂ) :
    IsMMSEOptimal h phi P σSq m b =
      (PowerFeasible P b ∧
        ∀ (m' : EuclideanSpace ℂ (Fin N)) (b' : Fin L → ℂ),
          PowerFeasible P b' → aggrError h phi σSq m b ≤ aggrError h phi σSq m' b') := by
  rfl

@[simp]
lemma isMMSEOptimal_iff {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ}
    {P σSq : ℝ} {m : EuclideanSpace ℂ (Fin N)} {b : Fin L → ℂ} :
    IsMMSEOptimal h phi P σSq m b ↔
      PowerFeasible P b ∧
        ∀ (m' : EuclideanSpace ℂ (Fin N)) (b' : Fin L → ℂ),
          PowerFeasible P b' → aggrError h phi σSq m b ≤ aggrError h phi σSq m' b' := by
  rfl

/-- Feasible zero-forcing (ZF) setting: `|b_ℓ|² ≤ P` and `mᵀ h_ℓ b_ℓ = φ_ℓ` for all `ℓ`. -/
def IsZFFeasible (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P : ℝ) (m : EuclideanSpace ℂ (Fin N)) (b : Fin L → ℂ) : Prop :=
  PowerFeasible P b ∧ ∀ ℓ : Fin L, bilinearPair m (h ℓ) * b ℓ = phi ℓ

lemma isZFFeasible_def (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P : ℝ) (m : EuclideanSpace ℂ (Fin N)) (b : Fin L → ℂ) :
    IsZFFeasible h phi P m b =
      (PowerFeasible P b ∧ ∀ ℓ : Fin L, bilinearPair m (h ℓ) * b ℓ = phi ℓ) := by
  rfl

@[simp]
lemma isZFFeasible_iff {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ}
    {P : ℝ} {m : EuclideanSpace ℂ (Fin N)} {b : Fin L → ℂ} :
    IsZFFeasible h phi P m b ↔
      PowerFeasible P b ∧ ∀ ℓ : Fin L, bilinearPair m (h ℓ) * b ℓ = phi ℓ := by
  rfl

lemma aggrError_of_isZFFeasible {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ}
    {P : ℝ} {m : EuclideanSpace ℂ (Fin N)} {b : Fin L → ℂ}
    (hzf : IsZFFeasible h phi P m b) (σSq : ℝ) :
    aggrError h phi σSq m b = σSq * ‖m‖ ^ 2 := by
  rw [aggrError_def]
  have hzero : ∀ ℓ : Fin L, ‖bilinearPair m (h ℓ) * b ℓ - phi ℓ‖ ^ 2 = 0 := by
    intro ℓ
    rw [hzf.2 ℓ, sub_self, norm_zero, sq, mul_zero]
  simp [hzero]

/-- Optimal ZF coordination: feasible ZF setting minimizing `‖m‖²`. -/
def IsZFOptimal (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P : ℝ) (m : EuclideanSpace ℂ (Fin N)) (b : Fin L → ℂ) : Prop :=
  IsZFFeasible h phi P m b ∧
    ∀ (m' : EuclideanSpace ℂ (Fin N)) (b' : Fin L → ℂ),
      IsZFFeasible h phi P m' b' → ‖m‖ ^ 2 ≤ ‖m'‖ ^ 2

lemma isZFOptimal_def (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P : ℝ) (m : EuclideanSpace ℂ (Fin N)) (b : Fin L → ℂ) :
    IsZFOptimal h phi P m b =
      (IsZFFeasible h phi P m b ∧
        ∀ (m' : EuclideanSpace ℂ (Fin N)) (b' : Fin L → ℂ),
          IsZFFeasible h phi P m' b' → ‖m‖ ^ 2 ≤ ‖m'‖ ^ 2) := by
  rfl

@[simp]
lemma isZFOptimal_iff {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ}
    {P : ℝ} {m : EuclideanSpace ℂ (Fin N)} {b : Fin L → ℂ} :
    IsZFOptimal h phi P m b ↔
      IsZFFeasible h phi P m b ∧
        ∀ (m' : EuclideanSpace ℂ (Fin N)) (b' : Fin L → ℂ),
          IsZFFeasible h phi P m' b' → ‖m‖ ^ 2 ≤ ‖m'‖ ^ 2 := by
  rfl

end CoordinationFormulations

section SubsetReceivers

variable {N L : ℕ}

/-- General subset-induced receiver `(1 / √P) H_S* (H_Sᵀ H_S* + reg · I_S)⁻¹ (U_S* φ_S)`. -/
noncomputable def subsetReceiver (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P reg : ℝ) (S : Finset (Fin L)) (u : S → ℂ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2
    (((1 / (Real.sqrt P : ℂ))) •
      (((subChannelMatrix h S).map star) *ᵥ
        ((gramConj h S + (reg : ℂ) • (1 : Matrix S S ℂ))⁻¹ *ᵥ
          fun ℓ : S ↦ star (u ℓ) * phi ℓ.1)))

lemma subsetReceiver_def (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P reg : ℝ) (S : Finset (Fin L)) (u : S → ℂ) :
    subsetReceiver h phi P reg S u =
      WithLp.toLp 2
        (((1 / (Real.sqrt P : ℂ))) •
          (((subChannelMatrix h S).map star) *ᵥ
            ((gramConj h S + (reg : ℂ) • (1 : Matrix S S ℂ))⁻¹ *ᵥ
              fun ℓ : S ↦ star (u ℓ) * phi ℓ.1))) := by
  rfl

/-- Fixed-phase (`b_ℓ = √P` on `S`) MMSE subset receiver with `reg = σ² / P`. -/
noncomputable def mmseSubsetReceiver (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P σSq : ℝ) (S : Finset (Fin L)) : EuclideanSpace ℂ (Fin N) :=
  subsetReceiver h phi P (σSq / P) S (fun _ ↦ 1)

lemma mmseSubsetReceiver_def (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P σSq : ℝ) (S : Finset (Fin L)) :
    mmseSubsetReceiver h phi P σSq S =
      subsetReceiver h phi P (σSq / P) S (fun _ ↦ 1) := by
  rfl

/-- Fixed-phase (`b_ℓ = √P` on `S`) ZF subset receiver (`reg = 0`). -/
noncomputable def zfSubsetReceiver (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P : ℝ) (S : Finset (Fin L)) : EuclideanSpace ℂ (Fin N) :=
  subsetReceiver h phi P 0 S (fun _ ↦ 1)

lemma zfSubsetReceiver_def (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P : ℝ) (S : Finset (Fin L)) :
    zfSubsetReceiver h phi P S = subsetReceiver h phi P 0 S (fun _ ↦ 1) := by
  rfl

/-- Fixed-phase feasible MMSE setting for subset `S`: uses `m = mmseSubsetReceiver`,
`b_ℓ = √P` for `ℓ ∈ S`, and `mᵀ h_ℓ b_ℓ = φ_ℓ`, `|b_ℓ|² < P` for `ℓ ∉ S`. -/
def IsMMSEFeasibleSetting (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P σSq : ℝ) (S : Finset (Fin L)) (b : Fin L → ℂ) : Prop :=
  let m := mmseSubsetReceiver h phi P σSq S
  (∀ ℓ ∈ S, b ℓ = (Real.sqrt P : ℂ)) ∧
    ∀ ℓ ∉ S, bilinearPair m (h ℓ) * b ℓ = phi ℓ ∧ ‖b ℓ‖ ^ 2 < P

lemma isMMSEFeasibleSetting_def (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P σSq : ℝ) (S : Finset (Fin L)) (b : Fin L → ℂ) :
    IsMMSEFeasibleSetting h phi P σSq S b =
      ((∀ ℓ ∈ S, b ℓ = (Real.sqrt P : ℂ)) ∧
        ∀ ℓ ∉ S, bilinearPair (mmseSubsetReceiver h phi P σSq S) (h ℓ) * b ℓ = phi ℓ ∧
          ‖b ℓ‖ ^ 2 < P) := by
  rfl

@[simp]
lemma isMMSEFeasibleSetting_iff {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ}
    {P σSq : ℝ} {S : Finset (Fin L)} {b : Fin L → ℂ} :
    IsMMSEFeasibleSetting h phi P σSq S b ↔
      (∀ ℓ ∈ S, b ℓ = (Real.sqrt P : ℂ)) ∧
        ∀ ℓ ∉ S, bilinearPair (mmseSubsetReceiver h phi P σSq S) (h ℓ) * b ℓ = phi ℓ ∧
          ‖b ℓ‖ ^ 2 < P := by
  rfl

/-- Phase-indexed feasible MMSE setting for subset `S` and unit phases `u : S → ℂ`:
uses `m = subsetReceiver h phi P (σSq / P) S u`, `b_ℓ = √P * u_ℓ` on `S`, and
`mᵀ h_ℓ b_ℓ = φ_ℓ`, `|b_ℓ|² < P` outside `S`. -/
def IsMMSEPhaseFeasibleSetting (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P σSq : ℝ) (S : Finset (Fin L)) (u : S → ℂ) (b : Fin L → ℂ) : Prop :=
  let m := subsetReceiver h phi P (σSq / P) S u
  (∀ ℓ : S, ‖u ℓ‖ = 1 ∧ b ℓ.1 = (Real.sqrt P : ℂ) * u ℓ) ∧
    ∀ ℓ ∉ S, bilinearPair m (h ℓ) * b ℓ = phi ℓ ∧ ‖b ℓ‖ ^ 2 < P

lemma isMMSEPhaseFeasibleSetting_def (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P σSq : ℝ) (S : Finset (Fin L)) (u : S → ℂ) (b : Fin L → ℂ) :
    IsMMSEPhaseFeasibleSetting h phi P σSq S u b =
      ((∀ ℓ : S, ‖u ℓ‖ = 1 ∧ b ℓ.1 = (Real.sqrt P : ℂ) * u ℓ) ∧
        ∀ ℓ ∉ S,
          bilinearPair (subsetReceiver h phi P (σSq / P) S u) (h ℓ) * b ℓ = phi ℓ ∧
            ‖b ℓ‖ ^ 2 < P) := by
  rfl

@[simp]
lemma isMMSEPhaseFeasibleSetting_iff {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ}
    {P σSq : ℝ} {S : Finset (Fin L)} {u : S → ℂ} {b : Fin L → ℂ} :
    IsMMSEPhaseFeasibleSetting h phi P σSq S u b ↔
      (∀ ℓ : S, ‖u ℓ‖ = 1 ∧ b ℓ.1 = (Real.sqrt P : ℂ) * u ℓ) ∧
        ∀ ℓ ∉ S,
          bilinearPair (subsetReceiver h phi P (σSq / P) S u) (h ℓ) * b ℓ = phi ℓ ∧
            ‖b ℓ‖ ^ 2 < P := by
  rfl

end SubsetReceivers

end Papers.arxiv_2211_03449
