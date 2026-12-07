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

public import Papers.arxiv_2211_07172.Defs
public import Papers.arxiv_2211_07172.ProblemFormulation
public import Papers.arxiv_2211_07172.BestResponse
public import Papers.arxiv_2211_07172.GradientBased
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Pilot-Aided Channel Estimation, OTA Reconstructions, and Training Overhead

Formalizes the five pilot-aided channel estimation models (UL, UL-1, UL-2, DL, UL-3), pilot-based
MMSE combiner, Local MMSE/MF precoders, Distributed BR/BR-GS/GB over-the-air reconstructions with
exact orthogonal-pilot recovery under standard Lean axioms, orthogonal pilot overhead lower bounds,
and the effective sum-group rate.

## Main declarations
- `colRow`, `ulLsEst`, `ul1LsEst`, `ul2LsEst`, `dlLsEst`, `ul3LsEst`, `fullNetworkTerm`.
- `rxMmseCombiner`, `localMmsePilotPrecoder`, `localMfPilotPrecoder`, `distBrPilotStep`,
  `distBrGsPilotStep`, `distGbPilotGrad`, and their orthogonal-pilot exact recovery theorems.
- `card_le_dim_of_pairwise_orthogonal`, `centralized_pilot_overhead_lower_bound`,
  `bidirectional_pilot_overhead_lower_bounds`, `effectiveSumGroupRate`.

## Source correspondence & errata
Sections II-A, III-C, V (`eq:Disultx3`–`eq:bfgdstep`, Algorithms 1–4, Remark lines 901–903, Table I
`tab:pilots`), and VI (line 1000) of `arXiv:2211.07172v2` (`JournalSC.tex`). Fixes `eq:cr_re`
(`fullNetworkTerm` vs `crossTerms`, `Z_b^{UL-3}`, `√β^{UL-3}`), `(p_g^{DL})ᴴ → p_g^{DL}` in
`eq:bsbflocal`/`eq:bsbflocalgs`, and `τ^{UL-1} = K` for non-uniform `Ω`.
-/

public section
namespace Papers.arxiv_2211_07172
open scoped BigOperators ComplexOrder InnerProductSpace Matrix

section RankOnePilotHelpers
/-- Rank-one matrix `x yᴴ` formed from complex Euclidean vectors `x` and `y`. -/
def colRow {m n : Type*} (x : EuclideanSpace ℂ m) (y : EuclideanSpace ℂ n) : Matrix m n ℂ :=
  Matrix.vecMulVec x.ofLp (star y.ofLp)
/-- Entrywise evaluation of `colRow`. -/
@[simp] theorem colRow_apply {m n : Type*} (x : EuclideanSpace ℂ m) (y : EuclideanSpace ℂ n)
    (i : m) (j : n) : colRow x y i j = x i * star (y j) := by rfl
/-- When both vectors coincide, `colRow x x` equals `outerProd x`. -/
@[simp] theorem colRow_self_eq_outerProd {n : Type*} (x : EuclideanSpace ℂ n) :
    colRow x x = outerProd x := by ext i j; simp [colRow_apply, outerProd_apply]
variable {l m n : Type*}
private lemma toEuclideanLin_ofLp_pe [Fintype n] [DecidableEq n] (A : Matrix m n ℂ)
    (x : EuclideanSpace ℂ n) : (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := rfl
private lemma smul_toEuclideanLin_pe [Fintype n] [DecidableEq n] (c : ℂ) (A : Matrix m n ℂ)
    (x : EuclideanSpace ℂ n) : (c • A).toEuclideanLin x = c • A.toEuclideanLin x := by
  ext i; simp only [PiLp.smul_apply]; rw [congrFun (toEuclideanLin_ofLp_pe (c • A) x) i,
    Matrix.smul_mulVec, Pi.smul_apply, congrFun (toEuclideanLin_ofLp_pe A x) i]
private lemma mul_colRow [Fintype m] [DecidableEq m] (A : Matrix l m ℂ) (x : EuclideanSpace ℂ m)
    (y : EuclideanSpace ℂ n) : A * colRow x y = colRow (A.toEuclideanLin x) y := by
  ext i j; simp only [Matrix.mul_apply, colRow_apply, congrFun (toEuclideanLin_ofLp_pe A x) i,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
private lemma conjTranspose_colRow (x : EuclideanSpace ℂ m) (y : EuclideanSpace ℂ n) :
    (colRow x y)ᴴ = colRow y x := by
  ext j i; simp [Matrix.conjTranspose_apply, colRow_apply, mul_comm]
private lemma colRow_mul_colRow [Fintype m] (x₁ : EuclideanSpace ℂ l) (y₁ x₂ : EuclideanSpace ℂ m)
    (y₂ : EuclideanSpace ℂ n) : colRow x₁ y₁ * colRow x₂ y₂ = ⟪y₁, x₂⟫_ℂ • colRow x₁ y₂ := by
  ext i k; simp only [Matrix.mul_apply, colRow_apply, Matrix.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma colRow_toEuclideanLin [Fintype n] [DecidableEq n] (x : EuclideanSpace ℂ m)
    (y z : EuclideanSpace ℂ n) : (colRow x y).toEuclideanLin z = ⟪y, z⟫_ℂ • x := by
  ext i; rw [congrFun (toEuclideanLin_ofLp_pe (colRow x y) z) i]; simp only [Matrix.mulVec,
    dotProduct, colRow_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct,
    Pi.star_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma colRow_smul_left (c : ℂ) (x : EuclideanSpace ℂ m) (y : EuclideanSpace ℂ n) :
    colRow (c • x) y = c • colRow x y := by ext i j; simp [colRow_apply, mul_assoc]
private lemma colRow_smul_right (c : ℝ) (x : EuclideanSpace ℂ m) (y : EuclideanSpace ℂ n) :
    colRow x ((c : ℂ) • y) = (c : ℂ) • colRow x y := by ext i j; simp [colRow_apply]; ring
private lemma colRow_sum_left {κ : Type*} (s : Finset κ) (x : κ → EuclideanSpace ℂ m)
    (y : EuclideanSpace ℂ n) : colRow (∑ k ∈ s, x k) y = ∑ k ∈ s, colRow (x k) y := by
  ext i j; simp [colRow_apply, Matrix.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_mul]
private lemma colRow_single_mul_diagonal {K : ℕ} (x : EuclideanSpace ℂ m) (d : Fin K → ℂ)
    (k : Fin K) : colRow x (EuclideanSpace.single k 1) * Matrix.diagonal d =
      d k • colRow x (EuclideanSpace.single k 1) := by
  ext i j; rw [Matrix.mul_diagonal]; by_cases h : j = k <;> simp [colRow_apply, h, mul_comm]
private lemma inner_self_eq_tau [Fintype n] {τ : ℕ} {p : EuclideanSpace ℂ n}
    (hp : ‖p‖ ^ 2 = (τ : ℝ)) : ⟪p, p⟫_ℂ = (τ : ℂ) := by
  simpa [inner_self_eq_norm_sq_to_K] using congrArg Complex.ofReal hp
private lemma colRow_sum_toEuclideanLin_orth {ι : Type*} [Fintype ι] {τ : ℕ} (c : ℂ)
    (x : ι → EuclideanSpace ℂ m) (p : ι → EuclideanSpace ℂ (Fin τ)) (Z : Matrix m (Fin τ) ℂ)
    (i₀ : ι) (hp_norm : ‖p i₀‖ ^ 2 = τ) (hp_orth : ∀ i, i ≠ i₀ → ⟪p i, p i₀⟫_ℂ = 0)
    (hZ : Z.toEuclideanLin (p i₀) = 0) :
    (c • (∑ i, colRow (x i) (p i)) + Z).toEuclideanLin (p i₀) = (c * (τ : ℂ)) • x i₀ := by
  rw [map_add, LinearMap.add_apply, hZ, add_zero, smul_toEuclideanLin_pe, map_sum,
    LinearMap.sum_apply, Finset.sum_eq_single i₀
      (fun i _ hi ↦ by rw [colRow_toEuclideanLin, hp_orth i hi, zero_smul])
      (fun hm ↦ absurd (Finset.mem_univ i₀) hm), colRow_toEuclideanLin,
    inner_self_eq_tau hp_norm, smul_smul]
private lemma lsEst_vec_decomp {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ℕ} (hτ : τ ≠ 0)
    {s : ℂ} (hs : s ≠ 0) (x : ι → EuclideanSpace ℂ m) (p : ι → EuclideanSpace ℂ (Fin τ))
    (R : Matrix m (Fin τ) ℂ) (i₀ : ι) (hp : ‖p i₀‖ ^ 2 = (τ : ℝ)) :
    (((τ : ℂ) * s)⁻¹ • (s • (∑ i : ι, colRow (x i) (p i)) + R).toEuclideanLin (p i₀)) =
      x i₀ + (τ : ℂ)⁻¹ • ∑ i ∈ Finset.univ.erase i₀, ⟪p i, p i₀⟫_ℂ • x i +
        ((τ : ℂ) * s)⁻¹ • R.toEuclideanLin (p i₀) := by
  have hτc : (τ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hτ
  rw [map_add, LinearMap.add_apply, smul_add, smul_toEuclideanLin_pe, map_sum, LinearMap.sum_apply]
  simp only [colRow_toEuclideanLin]
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ⟪p i, p i₀⟫_ℂ • x i) (Finset.mem_univ i₀),
    inner_self_eq_tau hp, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    show ((τ : ℂ) * s)⁻¹ * s * (τ : ℂ) = 1 by
      rw [mul_assoc, mul_comm s, inv_mul_cancel₀ (mul_ne_zero hτc hs)], one_smul,
    show ((τ : ℂ) * s)⁻¹ * s = (τ : ℂ)⁻¹ by rw [mul_inv, mul_assoc, inv_mul_cancel₀ hs, mul_one],
    add_assoc]
private lemma sum_colRow_mul_gram_orth {ι : Type*} [Fintype ι] {τ : ℕ} (c : ℝ)
    (x : ι → EuclideanSpace ℂ m) (p : ι → EuclideanSpace ℂ (Fin τ)) (Ω : Matrix (Fin τ) (Fin τ) ℂ)
    (d : ι → ℂ) (Z : Matrix m (Fin τ) ℂ) (hΩH : Ωᴴ = Ω)
    (hΩp : ∀ i, colRow (x i) (p i) * Ω = d i • colRow (x i) (p i)) (hp_norm : ∀ i, ‖p i‖ ^ 2 = τ)
    (hp_orth : ∀ i j, i ≠ j → ⟪p i, p j⟫_ℂ = 0) (hZ_orth : ∀ i, (Z * Ω).toEuclideanLin (p i) = 0) :
    ((c : ℂ) • (∑ i, colRow (x i) (p i)) + Z) * Ω * ((c : ℂ) • (∑ i, colRow (x i) (p i)) + Z)ᴴ =
      (((τ : ℝ) * c ^ 2 : ℝ) : ℂ) • (∑ i, d i • outerProd (x i)) + Z * Ω * Zᴴ := by
  classical
  let S : Matrix m (Fin τ) ℂ := ∑ i, colRow (x i) (p i)
  have hZS : Z * Ω * Sᴴ = 0 := by
    dsimp [S]; rw [Matrix.conjTranspose_sum, Matrix.mul_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [conjTranspose_colRow, mul_colRow, hZ_orth i]; ext a b; simp [colRow_apply]
  have hSZ : S * Ω * Zᴴ = 0 := by
    rw [← Matrix.conjTranspose_zero, ← hZS, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hΩH, Matrix.mul_assoc]
  have hSS : S * Ω * Sᴴ = (τ : ℂ) • ∑ i, d i • outerProd (x i) := by
    dsimp [S]; rw [Matrix.sum_mul, Matrix.conjTranspose_sum, Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hΩp i, Matrix.mul_sum, Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [conjTranspose_colRow, Matrix.smul_mul, colRow_mul_colRow,
        hp_orth i j hji.symm, zero_smul, smul_zero])
      (fun hm ↦ absurd (Finset.mem_univ i) hm), conjTranspose_colRow, Matrix.smul_mul,
      colRow_mul_colRow, inner_self_eq_tau (hp_norm i), colRow_self_eq_outerProd, smul_smul,
      mul_comm, ← smul_smul]
  change ((c : ℂ) • S + Z) * Ω * ((c : ℂ) • S + Z)ᴴ = _
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hSS, Matrix.smul_mul, hSZ, smul_zero,
    Matrix.mul_smul, hZS, smul_zero, add_zero, zero_add, smul_smul]; congr 2; push_cast; ring
private lemma sum_colRow_gram_orth {ι : Type*} [Fintype ι] {τ : ℕ} (c : ℝ)
    (x : ι → EuclideanSpace ℂ m) (p : ι → EuclideanSpace ℂ (Fin τ)) (Z : Matrix m (Fin τ) ℂ)
    (hp_norm : ∀ i, ‖p i‖ ^ 2 = τ) (hp_orth : ∀ i j, i ≠ j → ⟪p i, p j⟫_ℂ = 0)
    (hZ_orth : ∀ i, Z.toEuclideanLin (p i) = 0) :
    ((c : ℂ) • (∑ i, colRow (x i) (p i)) + Z) * ((c : ℂ) • (∑ i, colRow (x i) (p i)) + Z)ᴴ =
      (((τ : ℝ) * c ^ 2 : ℝ) : ℂ) • (∑ i, outerProd (x i)) + Z * Zᴴ := by
  simpa [Matrix.mul_one] using sum_colRow_mul_gram_orth c x p 1 (fun _ ↦ 1) Z
    Matrix.conjTranspose_one (fun _ ↦ by simp) hp_norm hp_orth
    (fun i ↦ by simpa [Matrix.mul_one] using hZ_orth i)
private lemma smul_posDef_inv_toEuclideanLin [Fintype m] [DecidableEq m] {Q : Matrix m m ℂ}
    (hQ : Q.PosDef) {c : ℂ} (hc : c ≠ 0) (a : EuclideanSpace ℂ m) :
    (c • Q)⁻¹.toEuclideanLin (c • a) = Q⁻¹.toEuclideanLin a := by
  have hinv : (c • Q)⁻¹ = c⁻¹ • Q⁻¹ := Matrix.inv_eq_left_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Q.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit)])
  rw [hinv, smul_toEuclideanLin_pe, map_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
end RankOnePilotHelpers

section PilotEstimatorsAndOperators
variable {B K G M N : ℕ}
/-- Least-squares channel estimate `(τ^{UL} √β^{UL})⁻¹ Y_b^{UL} P_k^{UL}` at BS `b`. -/
noncomputable def ulLsEst (τUl : ℕ) (βUl : ℝ) (Y : Matrix (Fin M) (Fin τUl) ℂ)
    (P : Fin K → Matrix (Fin τUl) (Fin N) ℂ) (k : Fin K) : Matrix (Fin M) (Fin N) ℂ :=
  (((τUl : ℝ) * Real.sqrt βUl : ℝ) : ℂ)⁻¹ • (Y * P k)
/-- Least-squares UE-specific effective uplink channel estimate at BS `b`. -/
noncomputable def ul1LsEst (τUl1 : ℕ) (βUl1 : ℝ) (Y : Matrix (Fin M) (Fin τUl1) ℂ)
    (p : Fin K → EuclideanSpace ℂ (Fin τUl1)) (k : Fin K) : EuclideanSpace ℂ (Fin M) :=
  (((τUl1 : ℝ) * Real.sqrt βUl1 : ℝ) : ℂ)⁻¹ • Y.toEuclideanLin (p k)
/-- Least-squares group-specific effective uplink channel estimate at BS `b`. -/
noncomputable def ul2LsEst (τUl2 : ℕ) (βUl2 : ℝ) (Y : Matrix (Fin M) (Fin τUl2) ℂ)
    (p : Fin G → EuclideanSpace ℂ (Fin τUl2)) (g : Fin G) : EuclideanSpace ℂ (Fin M) :=
  (((τUl2 : ℝ) * Real.sqrt βUl2 : ℝ) : ℂ)⁻¹ • Y.toEuclideanLin (p g)
/-- Least-squares effective downlink channel estimate `(τ^{DL})⁻¹ Y_k^{DL} p_g^{DL}`. -/
noncomputable def dlLsEst (τDl : ℕ) (Y : Matrix (Fin N) (Fin τDl) ℂ)
    (p : Fin G → EuclideanSpace ℂ (Fin τDl)) (g : Fin G) : EuclideanSpace ℂ (Fin N) :=
  (τDl : ℂ)⁻¹ • Y.toEuclideanLin (p g)
/-- Least-squares over-the-air uplink estimate `(τ^{DL} √β^{UL-3})⁻¹ Y_b^{UL-3} p_g^{DL}`. -/
noncomputable def ul3LsEst (τDl : ℕ) (βUl3 : ℝ) (Y : Matrix (Fin M) (Fin τDl) ℂ)
    (p : Fin G → EuclideanSpace ℂ (Fin τDl)) (g : Fin G) : EuclideanSpace ℂ (Fin M) :=
  (((τDl : ℝ) * Real.sqrt βUl3 : ℝ) : ℂ)⁻¹ • Y.toEuclideanLin (p g)
/-- Pilot-based Local MF precoder `(λ_b τ^{UL-2} √β^{UL-2})⁻¹ Y_b^{UL-2} p_g^{UL-2}`. -/
noncomputable def localMfPilotPrecoder (τUl2 : ℕ) (βUl2 lamB : ℝ)
    (Yul2 : Matrix (Fin M) (Fin τUl2) ℂ) (pUl2 : Fin G → EuclideanSpace ℂ (Fin τUl2))
    (g : Fin G) : EuclideanSpace ℂ (Fin M) :=
  (((lamB * ((τUl2 : ℝ) * Real.sqrt βUl2) : ℝ) : ℂ)⁻¹) • Yul2.toEuclideanLin (pUl2 g)
/-- Pilot-based Distributed GB local sum-MSE gradient from `ul3LsEst` and `ul2LsEst`. -/
noncomputable def distGbPilotGrad (τDl : ℕ) (βUl3 : ℝ) (Yul3 : Matrix (Fin M) (Fin τDl) ℂ)
    (pDl : Fin G → EuclideanSpace ℂ (Fin τDl)) (τUl2 : ℕ) (βUl2 : ℝ)
    (Yul2 : Matrix (Fin M) (Fin τUl2) ℂ) (pUl2 : Fin G → EuclideanSpace ℂ (Fin τUl2))
    (g : Fin G) : EuclideanSpace ℂ (Fin M) :=
  (2 : ℝ) • ul3LsEst τDl βUl3 Yul3 pDl g - (2 : ℝ) • ul2LsEst τUl2 βUl2 Yul2 pUl2 g
/-- Pilot-based receiver MMSE combiner `(Y_k^{DL} (Y_k^{DL})ᴴ)⁻¹ Y_k^{DL} p_g^{DL}`. -/
noncomputable def rxMmseCombiner {τDl : ℕ} (Ydl : Matrix (Fin N) (Fin τDl) ℂ)
    (p : Fin G → EuclideanSpace ℂ (Fin τDl)) (g : Fin G) : EuclideanSpace ℂ (Fin N) :=
  (Ydl * Ydlᴴ)⁻¹.toEuclideanLin (Ydl.toEuclideanLin (p g))
/-- Regularized pilot-domain UL-1 covariance matrix at BS `b`. -/
noncomputable def ul1PilotCovMatrix {τUl1 : ℕ} (Yul1 : Matrix (Fin M) (Fin τUl1) ℂ)
    (Ωmat : Matrix (Fin τUl1) (Fin τUl1) ℂ) (βUl1 lamB σBsSq : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Yul1 * Ωmat * Yul1ᴴ + (((τUl1 : ℝ) * (βUl1 * lamB - σBsSq) : ℝ) : ℂ) • 1
/-- Pilot-based Local MMSE precoder reconstructed from `Y_b^{UL-1}`. -/
noncomputable def localMmsePilotPrecoder {τUl1 : ℕ} (groupOf : Fin K → Fin G) (βUl1 lamB σBsSq : ℝ)
    (ω : Fin K → ℝ) (Ωmat : Matrix (Fin τUl1) (Fin τUl1) ℂ) (Yul1 : Matrix (Fin M) (Fin τUl1) ℂ)
    (pUl1 : Fin K → EuclideanSpace ℂ (Fin τUl1)) (g : Fin G) : EuclideanSpace ℂ (Fin M) :=
  (ul1PilotCovMatrix Yul1 Ωmat βUl1 lamB σBsSq)⁻¹.toEuclideanLin
    ((Real.sqrt βUl1 : ℂ) • ∑ k ∈ groupMembers groupOf g, (ω k : ℂ) • Yul1.toEuclideanLin (pUl1 k))
/-- Pilot-based Distributed BR step reconstruction at BS `b` from `Y_b^{UL-1}` and `Y_b^{UL-3}`. -/
noncomputable def distBrPilotStep {τUl1 τDl : ℕ} (groupOf : Fin K → Fin G) (βUl1 : ℝ)
    (ω : Fin K → ℝ) (Ωmat : Matrix (Fin τUl1) (Fin τUl1) ℂ) (Yul1 : Matrix (Fin M) (Fin τUl1) ℂ)
    (pUl1 : Fin K → EuclideanSpace ℂ (Fin τUl1)) (βUl3 : ℝ) (Yul3 : Matrix (Fin M) (Fin τDl) ℂ)
    (pDl : Fin G → EuclideanSpace ℂ (Fin τDl)) (lamB σBsSq : ℝ) (wPrev : EuclideanSpace ℂ (Fin M))
    (g : Fin G) : EuclideanSpace ℂ (Fin M) :=
  -(ul1PilotCovMatrix Yul1 Ωmat βUl1 lamB σBsSq)⁻¹.toEuclideanLin
    (((Real.sqrt βUl1 : ℂ) • ∑ k ∈ groupMembers groupOf g, (ω k : ℂ) • Yul1.toEuclideanLin (pUl1 k))
      - ((((τUl1 : ℝ) * βUl1) / ((τDl : ℝ) * Real.sqrt βUl3) : ℝ) : ℂ) • Yul3.toEuclideanLin (pDl g)
      - (((τUl1 : ℝ) * βUl1 * lamB : ℝ) : ℂ) • wPrev)
/-- Pilot-based Distributed BR-GS step reconstruction from `Y_b^{UL-2}` and `Y_b^{UL-3}`. -/
noncomputable def distBrGsPilotStep {τUl2 τDl : ℕ} (βUl2 : ℝ) (Yul2 : Matrix (Fin M) (Fin τUl2) ℂ)
    (pUl2 : Fin G → EuclideanSpace ℂ (Fin τUl2)) (βUl3 : ℝ) (Yul3 : Matrix (Fin M) (Fin τDl) ℂ)
    (pDl : Fin G → EuclideanSpace ℂ (Fin τDl)) (lamB σBsSq : ℝ) (wPrev : EuclideanSpace ℂ (Fin M))
    (g : Fin G) : EuclideanSpace ℂ (Fin M) :=
  -(Yul2 * Yul2ᴴ + (((τUl2 : ℝ) * (βUl2 * lamB - σBsSq) : ℝ) : ℂ) • 1)⁻¹.toEuclideanLin
    (((Real.sqrt βUl2 : ℂ) • Yul2.toEuclideanLin (pUl2 g)) -
      (((βUl2 * (τUl2 : ℝ)) / (Real.sqrt βUl3 * (τDl : ℝ)) : ℝ) : ℂ) •
        Yul3.toEuclideanLin (pDl g) - ((βUl2 * (τUl2 : ℝ) * lamB : ℝ) : ℂ) • wPrev)
end PilotEstimatorsAndOperators

section ChannelAndRecovery
variable {B K G M N τUl τUl1 τUl2 τDl : ℕ} (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
  (groupOf : Fin K → Fin G) (βUl βUl1 βUl2 βUl3 σBsSq : ℝ) (ω : Fin K → ℝ)
  (v : Fin K → EuclideanSpace ℂ (Fin N)) (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
  (lam : Fin B → ℝ) (Ydl : Fin K → Matrix (Fin N) (Fin τDl) ℂ)
  (P : Fin K → Matrix (Fin τUl) (Fin N) ℂ) (pUl1 : Fin K → EuclideanSpace ℂ (Fin τUl1))
  (pUl2 : Fin G → EuclideanSpace ℂ (Fin τUl2)) (pDl : Fin G → EuclideanSpace ℂ (Fin τDl))
  (Zul : Fin B → Matrix (Fin M) (Fin τUl) ℂ) (Zul1 : Fin B → Matrix (Fin M) (Fin τUl1) ℂ)
  (Zul2 : Fin B → Matrix (Fin M) (Fin τUl2) ℂ) (Zdl : Fin K → Matrix (Fin N) (Fin τDl) ℂ)
  (Zul3 : Fin B → Matrix (Fin M) (Fin τDl) ℂ)

/-- Antenna-specific uplink pilot signal `X_k^{UL} = √β^{UL} (P_k^{UL})ᴴ` of UE `k`. -/
noncomputable def ulTxSignal (k : Fin K) : Matrix (Fin N) (Fin τUl) ℂ :=
  (Real.sqrt βUl : ℂ) • (P k)ᴴ
/-- Antenna-specific uplink pilot signal `Y_b^{UL}` received at BS `b`. -/
noncomputable def ulRxSignal (b : Fin B) : Matrix (Fin M) (Fin τUl) ℂ :=
  (∑ k : Fin K, H b k * ulTxSignal βUl P k) + Zul b
/-- Exact decomposition of `ulLsEst` into channel `H_{b,k}`, pilot contamination, and noise. -/
theorem ulLsEst_eq_decomp (b : Fin B) (k : Fin K) (hτ : τUl ≠ 0) (hβ : 0 < βUl)
    (hPk : (P k)ᴴ * P k = (τUl : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) :
    ulLsEst τUl βUl (ulRxSignal H βUl P Zul b) P k = H b k +
      (τUl : ℂ)⁻¹ • ∑ k' ∈ Finset.univ.erase k, H b k' * (P k')ᴴ * P k +
      (((τUl : ℝ) * Real.sqrt βUl : ℝ) : ℂ)⁻¹ • (Zul b * P k) := by
  have hτc : (τUl : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hτ
  have hβc : (Real.sqrt βUl : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hβ))
  rw [ulLsEst, ulRxSignal, Matrix.add_mul, smul_add, Matrix.sum_mul]; congr 1
  have hsum : ∑ x : Fin K, H b x * ulTxSignal βUl P x * P k = (Real.sqrt βUl : ℂ) •
      ((τUl : ℂ) • H b k + ∑ k' ∈ Finset.univ.erase k, H b k' * (P k')ᴴ * P k) := by
    simp only [ulTxSignal, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]; congr 1
    rw [← Finset.add_sum_erase Finset.univ (fun x ↦ H b x * (P x)ᴴ * P k) (Finset.mem_univ k),
      Matrix.mul_assoc, hPk, Matrix.mul_smul, Matrix.mul_one]
  rw [hsum, Complex.ofReal_mul, Complex.ofReal_natCast, smul_add, smul_add, smul_smul, smul_smul,
    smul_smul, show ((τUl : ℂ) * (Real.sqrt βUl : ℂ))⁻¹ * (Real.sqrt βUl : ℂ) * (τUl : ℂ) = 1 by
      rw [mul_assoc, mul_comm (Real.sqrt βUl : ℂ), inv_mul_cancel₀ (mul_ne_zero hτc hβc)],
    one_smul, show ((τUl : ℂ) * (Real.sqrt βUl : ℂ))⁻¹ * (Real.sqrt βUl : ℂ) = (τUl : ℂ)⁻¹ by
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ hβc, mul_one]]
/-- Exact noiseless recovery of `H_{b,k}` under pairwise orthogonal antenna-specific pilots. -/
theorem ulLsEst_exact_of_orth_noiseless (b : Fin B) (k : Fin K) (hτ : τUl ≠ 0) (hβ : 0 < βUl)
    (hZ : Zul b = 0) (hP : ∀ k', (P k')ᴴ * P k =
      if k' = k then (τUl : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) else 0) :
    ulLsEst τUl βUl (ulRxSignal H βUl P Zul b) P k = H b k := by
  rw [ulLsEst_eq_decomp H βUl P Zul b k hτ hβ (by simpa using hP k), hZ, Matrix.zero_mul, smul_zero,
    add_zero, Finset.sum_eq_zero fun k' hk' ↦ by rw [Matrix.mul_assoc, hP k', ite_eq_right_iff.mpr
      fun h ↦ absurd h (Finset.ne_of_mem_erase hk'), Matrix.mul_zero], smul_zero, add_zero]
/-- UE-specific precoded uplink pilot signal `X_k^{UL-1} = √β^{UL-1} v_k (p_k^{UL-1})ᴴ`. -/
noncomputable def ul1TxSignal (k : Fin K) : Matrix (Fin N) (Fin τUl1) ℂ :=
  (Real.sqrt βUl1 : ℂ) • colRow (v k) (pUl1 k)
/-- UE-specific uplink pilot signal `Y_b^{UL-1}` received at BS `b`. -/
noncomputable def ul1RxSignal (b : Fin B) : Matrix (Fin M) (Fin τUl1) ℂ :=
  (∑ k : Fin K, H b k * ul1TxSignal βUl1 v pUl1 k) + Zul1 b
/-- Representation of `ul1RxSignal` via UE-specific effective uplink channels `h_{b,k}`. -/
theorem ul1RxSignal_eq_effUplink_sum (b : Fin B) : ul1RxSignal H βUl1 v pUl1 Zul1 b =
    (Real.sqrt βUl1 : ℂ) • (∑ k : Fin K, colRow (effUplinkChannel H v b k) (pUl1 k)) + Zul1 b := by
  rw [ul1RxSignal, Finset.smul_sum]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [ul1TxSignal, Matrix.mul_smul, mul_colRow, ← effUplinkChannel_def]
/-- Exact decomposition of `ul1LsEst` into `effUplinkChannel`, pilot contamination, and noise. -/
theorem ul1LsEst_eq_decomp (b : Fin B) (k : Fin K) (hτ : τUl1 ≠ 0) (hβ : 0 < βUl1)
    (hp : ‖pUl1 k‖ ^ 2 = τUl1) : ul1LsEst τUl1 βUl1 (ul1RxSignal H βUl1 v pUl1 Zul1 b) pUl1 k =
      effUplinkChannel H v b k + (τUl1 : ℂ)⁻¹ •
        ∑ k' ∈ Finset.univ.erase k, ⟪pUl1 k', pUl1 k⟫_ℂ • effUplinkChannel H v b k' +
        (((τUl1 : ℝ) * Real.sqrt βUl1 : ℝ) : ℂ)⁻¹ • (Zul1 b).toEuclideanLin (pUl1 k) := by
  rw [ul1LsEst, ul1RxSignal_eq_effUplink_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  exact lsEst_vec_decomp hτ (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hβ)))
    (effUplinkChannel H v b) pUl1 (Zul1 b) k hp
/-- Exact noiseless recovery of `effUplinkChannel` under pairwise orthogonal UL-1 pilots. -/
theorem ul1LsEst_exact_of_orth_noiseless (b : Fin B) (k : Fin K) (hτ : τUl1 ≠ 0) (hβ : 0 < βUl1)
    (hZ : Zul1 b = 0) (hp_norm : ‖pUl1 k‖ ^ 2 = τUl1)
    (hp_orth : ∀ k', k' ≠ k → ⟪pUl1 k', pUl1 k⟫_ℂ = 0) :
    ul1LsEst τUl1 βUl1 (ul1RxSignal H βUl1 v pUl1 Zul1 b) pUl1 k = effUplinkChannel H v b k := by
  rw [ul1LsEst_eq_decomp H βUl1 v pUl1 Zul1 b k hτ hβ hp_norm, Finset.sum_eq_zero fun k' hk' ↦ by
    rw [hp_orth k' (Finset.ne_of_mem_erase hk'), zero_smul], hZ]; simp
/-- Group-specific precoded uplink pilot `X_k^{UL-2} = √β^{UL-2} ω_k v_k (p_{g_k}^{UL-2})ᴴ`. -/
noncomputable def ul2TxSignal (k : Fin K) : Matrix (Fin N) (Fin τUl2) ℂ :=
  (Real.sqrt βUl2 : ℂ) • ((ω k : ℂ) • colRow (v k) (pUl2 (groupOf k)))
/-- Group-specific uplink pilot signal `Y_b^{UL-2}` received at BS `b`. -/
noncomputable def ul2RxSignal (b : Fin B) : Matrix (Fin M) (Fin τUl2) ℂ :=
  (∑ k : Fin K, H b k * ul2TxSignal groupOf βUl2 ω v pUl2 k) + Zul2 b
/-- Group-wise superposition `Y_b^{UL-2} = √β^{UL-2} ∑_g f_{b,g} (p_g^{UL-2})ᴴ + Z_b^{UL-2}`. -/
theorem ul2RxSignal_eq_group_sum (b : Fin B) : ul2RxSignal H groupOf βUl2 ω v pUl2 Zul2 b =
    (Real.sqrt βUl2 : ℂ) •
      (∑ g : Fin G, colRow (groupEffUplinkChannel H groupOf ω v b g) (pUl2 g)) + Zul2 b := by
  rw [ul2RxSignal, ← sum_groupMembers groupOf, Finset.smul_sum]; congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_; rw [groupEffUplinkChannel_def, colRow_sum_left,
    Finset.smul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by
    rw [ul2TxSignal, (mem_groupMembers groupOf g k).mp hk, Matrix.mul_smul, Matrix.mul_smul,
      mul_colRow, ← effUplinkChannel_def, colRow_smul_left]
/-- Exact decomposition of `ul2LsEst` into `groupEffUplinkChannel`, contamination, and noise. -/
theorem ul2LsEst_eq_decomp (b : Fin B) (g : Fin G) (hτ : τUl2 ≠ 0) (hβ : 0 < βUl2)
    (hp : ‖pUl2 g‖ ^ 2 = τUl2) :
    ul2LsEst τUl2 βUl2 (ul2RxSignal H groupOf βUl2 ω v pUl2 Zul2 b) pUl2 g =
      groupEffUplinkChannel H groupOf ω v b g + (τUl2 : ℂ)⁻¹ • ∑ g' ∈ Finset.univ.erase g,
        ⟪pUl2 g', pUl2 g⟫_ℂ • groupEffUplinkChannel H groupOf ω v b g' +
      (((τUl2 : ℝ) * Real.sqrt βUl2 : ℝ) : ℂ)⁻¹ • (Zul2 b).toEuclideanLin (pUl2 g) := by
  rw [ul2LsEst, ul2RxSignal_eq_group_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  exact lsEst_vec_decomp hτ (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hβ)))
    (groupEffUplinkChannel H groupOf ω v b) pUl2 (Zul2 b) g hp
/-- Exact noiseless recovery of `groupEffUplinkChannel` under orthogonal UL-2 pilots. -/
theorem ul2LsEst_exact_of_orth_noiseless (b : Fin B) (g : Fin G) (hτ : τUl2 ≠ 0) (hβ : 0 < βUl2)
    (hZ : Zul2 b = 0) (hp_norm : ‖pUl2 g‖ ^ 2 = τUl2)
    (hp_orth : ∀ g', g' ≠ g → ⟪pUl2 g', pUl2 g⟫_ℂ = 0) :
    ul2LsEst τUl2 βUl2 (ul2RxSignal H groupOf βUl2 ω v pUl2 Zul2 b) pUl2 g =
      groupEffUplinkChannel H groupOf ω v b g := by
  rw [ul2LsEst_eq_decomp H groupOf βUl2 ω v pUl2 Zul2 b g hτ hβ hp_norm, Finset.sum_eq_zero
    fun g' hg' ↦ by rw [hp_orth g' (Finset.ne_of_mem_erase hg'), zero_smul], hZ]; simp
/-- Precoded downlink pilot signal `X_b^{DL} = ∑_g w_{b,g} (p_g^{DL})ᴴ` transmitted by BS `b`. -/
noncomputable def dlTxSignal (b : Fin B) : Matrix (Fin M) (Fin τDl) ℂ := ∑ g, colRow (w b g) (pDl g)
/-- Downlink pilot signal `Y_k^{DL}` received at UE `k`. -/
noncomputable def dlRxSignal (k : Fin K) : Matrix (Fin N) (Fin τDl) ℂ :=
  (∑ b : Fin B, (H b k)ᴴ * dlTxSignal w pDl b) + Zdl k
/-- Expansion of `dlRxSignal` in terms of `effDownlinkChannel H w k g`. -/
theorem dlRxSignal_eq_effDownlink_sum (k : Fin K) :
    dlRxSignal H w pDl Zdl k = (∑ g : Fin G, colRow (effDownlinkChannel H w k g) (pDl g)) + Zdl k :=
  by rw [dlRxSignal]; congr 1; simp only [dlTxSignal, Matrix.mul_sum, mul_colRow]
     rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun g _ ↦ by
       rw [effDownlinkChannel_eq_sum, colRow_sum_left]
/-- Exact decomposition of `dlLsEst` into `effDownlinkChannel`, pilot contamination, and noise. -/
theorem dlLsEst_eq_decomp (k : Fin K) (g : Fin G) (hτ : τDl ≠ 0) (hp : ‖pDl g‖ ^ 2 = τDl) :
    dlLsEst τDl (dlRxSignal H w pDl Zdl k) pDl g = effDownlinkChannel H w k g +
      (τDl : ℂ)⁻¹ • ∑ g' ∈ Finset.univ.erase g, ⟪pDl g', pDl g⟫_ℂ • effDownlinkChannel H w k g' +
      (τDl : ℂ)⁻¹ • (Zdl k).toEuclideanLin (pDl g) := by
  simpa [dlLsEst, dlRxSignal_eq_effDownlink_sum] using
    lsEst_vec_decomp hτ one_ne_zero (effDownlinkChannel H w k) pDl (Zdl k) g hp
/-- Exact noiseless recovery of `effDownlinkChannel` for UE `k`'s group under orthogonal pilots. -/
theorem dlLsEst_exact_of_orth_noiseless (k : Fin K) (hτ : τDl ≠ 0) (hZ : Zdl k = 0)
    (hp_norm : ‖pDl (groupOf k)‖ ^ 2 = τDl)
    (hp_orth : ∀ g', g' ≠ groupOf k → ⟪pDl g', pDl (groupOf k)⟫_ℂ = 0) :
    dlLsEst τDl (dlRxSignal H w pDl Zdl k) pDl (groupOf k) =
      effDownlinkChannel H w k (groupOf k) := by
  rw [dlLsEst_eq_decomp H w pDl Zdl k (groupOf k) hτ hp_norm, Finset.sum_eq_zero fun g' hg' ↦ by
    rw [hp_orth g' (Finset.ne_of_mem_erase hg'), zero_smul], hZ]; simp
/-- Group-specific over-the-air uplink training signal `X_k^{UL-3} = √β^{UL-3} ω_k v_k v_kᴴ Y_k`. -/
noncomputable def ul3TxSignal (k : Fin K) : Matrix (Fin N) (Fin τDl) ℂ :=
  (Real.sqrt βUl3 : ℂ) • ((ω k : ℂ) • (outerProd (v k) * Ydl k))
/-- Group-specific over-the-air uplink signal `Y_b^{UL-3}` received at BS `b`. -/
noncomputable def ul3RxSignal (b : Fin B) : Matrix (Fin M) (Fin τDl) ℂ :=
  (∑ k : Fin K, H b k * ul3TxSignal βUl3 ω v Ydl k) + Zul3 b
/-- Full-network sum `∑_{b'} ∑_k ω_k h_{b,k} h_{b',k}ᴴ w_{b',g}` including `b' = b` and `b' ≠ b`. -/
noncomputable def fullNetworkTerm (b : Fin B) (g : Fin G) : EuclideanSpace ℂ (Fin M) :=
  ∑ b' : Fin B, ∑ k : Fin K,
    (ω k : ℂ) • (⟪effUplinkChannel H v b' k, w b' g⟫_ℂ • effUplinkChannel H v b k)
/-- Decomposition of `fullNetworkTerm` into `crossTerms` plus the local self-BS term at `b`. -/
theorem fullNetworkTerm_eq_crossTerms_add_self (b : Fin B) (g : Fin G) :
    fullNetworkTerm H ω v w b g = crossTerms H ω v w b g +
      ∑ k : Fin K, (ω k : ℂ) • (⟪effUplinkChannel H v b k, w b g⟫_ℂ • effUplinkChannel H v b k) :=
  by rw [fullNetworkTerm, crossTerms_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ b), add_comm]
/-- Expansion of `ul3RxSignal` when `Ydl = dlRxSignal H w pDl Zdl` in terms of `fullNetworkTerm`. -/
theorem ul3RxSignal_eq_fullNetworkTerm_sum (b : Fin B) :
    ul3RxSignal H βUl3 ω v (dlRxSignal H w pDl Zdl) Zul3 b =
      (Real.sqrt βUl3 : ℂ) • (∑ g : Fin G, colRow (fullNetworkTerm H ω v w b g) (pDl g)) +
        ((Real.sqrt βUl3 : ℂ) • (∑ k : Fin K, (ω k : ℂ) • (H b k * outerProd (v k) * Zdl k)) +
          Zul3 b) := by
  rw [ul3RxSignal, ← add_assoc]; congr 1
  simp only [ul3TxSignal, dlRxSignal_eq_effDownlink_sum, Matrix.mul_smul, Matrix.mul_add,
    smul_add, Finset.sum_add_distrib, ← Finset.smul_sum, Matrix.mul_assoc]; congr 2
  have hterm : ∀ k : Fin K,
      H b k * (outerProd (v k) * ∑ g : Fin G, colRow (effDownlinkChannel H w k g) (pDl g)) =
        ∑ g : Fin G, ∑ b' : Fin B,
          ⟪effUplinkChannel H v b' k, w b' g⟫_ℂ • colRow (effUplinkChannel H v b k) (pDl g) := by
    intro k; rw [Matrix.mul_sum, Matrix.mul_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← colRow_self_eq_outerProd, colRow_mul_colRow, Matrix.mul_smul, mul_colRow,
      ← effUplinkChannel_def, effDownlinkChannel_def, inner_aggChannel_conjTranspose_aggPrecoder]
    simp only [← effUplinkChannel_def, Finset.sum_smul]
  simp only [hterm, Finset.smul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.sum_comm, fullNetworkTerm, colRow_sum_left]; refine Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [colRow_sum_left]; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [colRow_smul_left, colRow_smul_left]
/-- Exact decomposition of `ul3LsEst` into `fullNetworkTerm`, contamination, and DL/UL-3 noise. -/
theorem ul3LsEst_eq_decomp_corrected (b : Fin B) (g : Fin G) (hτ : τDl ≠ 0) (hβ : 0 < βUl3)
    (hp : ‖pDl g‖ ^ 2 = τDl) :
    ul3LsEst τDl βUl3 (ul3RxSignal H βUl3 ω v (dlRxSignal H w pDl Zdl) Zul3 b) pDl g =
      fullNetworkTerm H ω v w b g +
        (τDl : ℂ)⁻¹ • ∑ g' ∈ Finset.univ.erase g, ⟪pDl g', pDl g⟫_ℂ • fullNetworkTerm H ω v w b g' +
        (τDl : ℂ)⁻¹ • ∑ k : Fin K, (ω k : ℂ) •
          (H b k * outerProd (v k) * Zdl k).toEuclideanLin (pDl g) +
        (((τDl : ℝ) * Real.sqrt βUl3 : ℝ) : ℂ)⁻¹ • (Zul3 b).toEuclideanLin (pDl g) := by
  have hs : (Real.sqrt βUl3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hβ))
  rw [ul3LsEst, ul3RxSignal_eq_fullNetworkTerm_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    lsEst_vec_decomp hτ hs (fullNetworkTerm H ω v w b) pDl _ g hp, map_add, LinearMap.add_apply,
    smul_add, smul_toEuclideanLin_pe, smul_smul,
    show ((τDl : ℂ) * (Real.sqrt βUl3 : ℂ))⁻¹ * (Real.sqrt βUl3 : ℂ) = (τDl : ℂ)⁻¹ by
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ hs, mul_one],
    map_sum, LinearMap.sum_apply, ← add_assoc]; congr 2; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ smul_toEuclideanLin_pe _ _ _
/-- Exact noiseless recovery of `fullNetworkTerm` by `ul3LsEst` under orthogonal DL pilots. -/
theorem ul3LsEst_exact_of_orth_noiseless (b : Fin B) (g : Fin G) (hτ : τDl ≠ 0) (hβ : 0 < βUl3)
    (hZdl : ∀ k, Zdl k = 0) (hZul3 : Zul3 b = 0) (hp_norm : ‖pDl g‖ ^ 2 = τDl)
    (hp_orth : ∀ g', g' ≠ g → ⟪pDl g', pDl g⟫_ℂ = 0) :
    ul3LsEst τDl βUl3 (ul3RxSignal H βUl3 ω v (dlRxSignal H w pDl Zdl) Zul3 b) pDl g =
      fullNetworkTerm H ω v w b g := by
  have h2 : ∑ k : Fin K, (ω k : ℂ) • (H b k * outerProd (v k) * Zdl k).toEuclideanLin (pDl g) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [hZdl k, Matrix.mul_zero, map_zero, LinearMap.zero_apply, smul_zero]
  rw [ul3LsEst_eq_decomp_corrected H βUl3 ω v w pDl Zdl Zul3 b g hτ hβ hp_norm, Finset.sum_eq_zero
    fun g' hg' ↦ by rw [hp_orth g' (Finset.ne_of_mem_erase hg'), zero_smul], h2, hZul3]; simp
/-- Group-specific effective uplink channels `f_{b,g}` do not uniquely determine `crossTerms`. -/
theorem crossTerms_not_determined_by_groupEffUplinkChannel :
    ∃ (H₁ H₂ : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) ℂ) (groupOf : Fin 2 → Fin 1)
      (ω : Fin 2 → ℝ) (v : Fin 2 → EuclideanSpace ℂ (Fin 1))
      (w : Fin 2 → Fin 1 → EuclideanSpace ℂ (Fin 1)),
      groupEffUplinkChannel H₁ groupOf ω v = groupEffUplinkChannel H₂ groupOf ω v ∧
      crossTerms H₁ ω v w 0 0 ≠ crossTerms H₂ ω v w 0 0 := by
  let e : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
  let H₁ : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun _ k ↦ if k = 0 then 1 else 0
  let H₂ : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun b k ↦ if b = k then 1 else 0
  refine ⟨H₁, H₂, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ e, fun _ _ ↦ e, ?_, ?_⟩
  · funext b g; have hg : groupMembers (fun _ : Fin 2 ↦ (0 : Fin 1)) g = Finset.univ := by
      ext k; simp [Subsingleton.elim g 0]
    rw [groupEffUplinkChannel_def, groupEffUplinkChannel_def, hg, Fin.sum_univ_two,
      Fin.sum_univ_two]
    by_cases hb : b = 0
    · subst hb; simp [H₁, H₂, effUplinkChannel_def]
    · obtain rfl : b = 1 := by omega
      simp [H₁, H₂, effUplinkChannel_def]
  · intro h; have heval := congrArg (fun x : EuclideanSpace ℂ (Fin 1) ↦ x 0) h
    rw [crossTerms_def, crossTerms_def, show (Finset.univ.erase (0 : Fin 2)) = {1} by decide,
      Finset.sum_singleton, Finset.sum_singleton, Fin.sum_univ_two, Fin.sum_univ_two] at heval
    simp [H₁, H₂, effUplinkChannel_def, e] at heval
/-- Perfect-CSI Local MMSE reference precoder `(∑_k ω_k h_{b,k} h_{b,k}ᴴ + λ_b I_M)⁻¹ f_{b,g}`. -/
noncomputable def localMmsePrecoder (b : Fin B) (g : Fin G) : EuclideanSpace ℂ (Fin M) :=
  (distBrLocalMatrix H ω v lam b)⁻¹.toEuclideanLin (groupEffUplinkChannel H groupOf ω v b g)
/-- Perfect-CSI Local MF reference precoder `λ_b⁻¹ f_{b,g}`. -/
noncomputable def localMfPrecoder (b : Fin B) (g : Fin G) : EuclideanSpace ℂ (Fin M) :=
  (lam b : ℂ)⁻¹ • groupEffUplinkChannel H groupOf ω v b g
/-- Exact recovery of `mmseCombiner` by `rxMmseCombiner` under orthogonal DL pilots. -/
theorem rxMmseCombiner_eq_mmseCombiner {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) (hτ : τDl ≠ 0)
    (hp_norm : ∀ g, ‖pDl g‖ ^ 2 = τDl) (hp_orth : ∀ g₁ g₂, g₁ ≠ g₂ → ⟪pDl g₁, pDl g₂⟫_ℂ = 0)
    (hZ_orth : ∀ g, (Zdl k).toEuclideanLin (pDl g) = 0)
    (hZ_cov : Zdl k * (Zdl k)ᴴ = (((τDl : ℝ) * σSq : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) :
    rxMmseCombiner (dlRxSignal H w pDl Zdl k) pDl (groupOf k) = mmseCombiner H groupOf σSq w k := by
  have hcov : dlRxSignal H w pDl Zdl k * (dlRxSignal H w pDl Zdl k)ᴴ =
      (τDl : ℂ) • combinerCovMatrix H w σSq k := by
    have h1 := sum_colRow_gram_orth 1 (effDownlinkChannel H w k) pDl (Zdl k) hp_norm hp_orth hZ_orth
    rw [dlRxSignal_eq_effDownlink_sum, ← one_smul ℂ (∑ g, colRow _ (pDl g)), ← Complex.ofReal_one,
      h1, hZ_cov, combinerCovMatrix_def, smul_add, smul_smul]; simp [Complex.ofReal_mul]
  have hvec : (dlRxSignal H w pDl Zdl k).toEuclideanLin (pDl (groupOf k)) =
      (τDl : ℂ) • effDownlinkChannel H w k (groupOf k) := by
    rw [dlRxSignal_eq_effDownlink_sum, ← one_smul ℂ (∑ g, colRow _ _),
      colRow_sum_toEuclideanLin_orth 1 _ pDl (Zdl k) (groupOf k) (hp_norm _)
        (fun g hg ↦ hp_orth g _ hg) (hZ_orth _), one_mul]
  rw [rxMmseCombiner, hcov, hvec, smul_posDef_inv_toEuclideanLin
    (combinerCovMatrix_posDef H w hσ k) (Nat.cast_ne_zero.mpr hτ), mmseCombiner_def]
private lemma timeOrthPilot_norm_and_orth (K : ℕ) :
    let pStd : Fin K → EuclideanSpace ℂ (Fin K) :=
      fun k ↦ (Real.sqrt (K : ℝ) : ℂ) • EuclideanSpace.single k 1
    (∀ k, ‖pStd k‖ ^ 2 = K) ∧ ∀ k₁ k₂, k₁ ≠ k₂ → ⟪pStd k₁, pStd k₂⟫_ℂ = 0 := by
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin K)
  refine ⟨fun k ↦ ?_, fun k₁ k₂ hne ↦ ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), horth.1 k, mul_one,
      Real.sq_sqrt (Nat.cast_nonneg K)]
  · rw [inner_smul_left, inner_smul_right, horth.2 hne, mul_zero, mul_zero]
private lemma ul1PilotCovMatrix_unit_eq (b : Fin B) (hβ : 0 ≤ βUl1)
    (hp_norm : ∀ k, ‖pUl1 k‖ ^ 2 = τUl1) (hp_orth : ∀ k₁ k₂, k₁ ≠ k₂ → ⟪pUl1 k₁, pUl1 k₂⟫_ℂ = 0)
    (hZ_orth : ∀ k, (Zul1 b).toEuclideanLin (pUl1 k) = 0) (hZ_cov : Zul1 b * (Zul1 b)ᴴ =
      (((τUl1 : ℝ) * σBsSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) :
    ul1PilotCovMatrix (ul1RxSignal H βUl1 v pUl1 Zul1 b) 1 βUl1 (lam b) σBsSq =
      (((τUl1 : ℝ) * βUl1 : ℝ) : ℂ) • distBrLocalMatrix H (fun _ ↦ 1) v lam b := by
  rw [ul1PilotCovMatrix, Matrix.mul_one, ul1RxSignal_eq_effUplink_sum,
    sum_colRow_gram_orth (Real.sqrt βUl1) (effUplinkChannel H v b) pUl1 (Zul1 b) hp_norm hp_orth
      hZ_orth, Real.sq_sqrt hβ, hZ_cov, distBrLocalMatrix_def]
  simp only [Complex.ofReal_one, one_smul, smul_add, add_assoc, smul_smul]
  congr 1; rw [← add_smul]; congr 1; push_cast; ring
private lemma ul1PilotCovMatrix_timeOrth_eq (b : Fin B) (hβ : 0 ≤ βUl1) :
    let pStd : Fin K → EuclideanSpace ℂ (Fin K) :=
      fun k ↦ (Real.sqrt (K : ℝ) : ℂ) • EuclideanSpace.single k 1
    ul1PilotCovMatrix (ul1RxSignal H βUl1 v pStd 0 b) (Matrix.diagonal fun k ↦ (ω k : ℂ))
        βUl1 (lam b) 0 = (((K : ℝ) * βUl1 : ℝ) : ℂ) • distBrLocalMatrix H ω v lam b := by
  intro pStd; obtain ⟨hp_norm, hp_orth⟩ := timeOrthPilot_norm_and_orth K
  have hΩH : (Matrix.diagonal fun k : Fin K ↦ (ω k : ℂ))ᴴ = Matrix.diagonal fun k ↦ (ω k : ℂ) := by
    ext i j; by_cases h : i = j; · subst h; simp
    · simp [h, Ne.symm h]
  have hΩp : ∀ k : Fin K, colRow (effUplinkChannel H v b k) (pStd k) *
      Matrix.diagonal (fun j ↦ (ω j : ℂ)) =
        (ω k : ℂ) • colRow (effUplinkChannel H v b k) (pStd k) := fun k ↦ by
    change colRow _ ((Real.sqrt (K : ℝ) : ℂ) • EuclideanSpace.single k 1) * _ = _
    rw [colRow_smul_right, Matrix.smul_mul, colRow_single_mul_diagonal, smul_smul, mul_comm,
      ← smul_smul]
  rw [ul1PilotCovMatrix, ul1RxSignal_eq_effUplink_sum, Pi.zero_apply,
    sum_colRow_mul_gram_orth (Real.sqrt βUl1) (effUplinkChannel H v b) pStd _ _ 0 hΩH hΩp hp_norm
      hp_orth (fun _ ↦ by simp), Real.sq_sqrt hβ, Matrix.zero_mul, Matrix.zero_mul, add_zero,
    distBrLocalMatrix_def, smul_add, sub_zero, smul_smul]; congr 2; push_cast; ring
private lemma ul1RxSignal_weighted_sum_orth (b : Fin B) (g : Fin G) (hβ : 0 ≤ βUl1)
    (hp_norm : ∀ k, ‖pUl1 k‖ ^ 2 = τUl1) (hp_orth : ∀ k₁ k₂, k₁ ≠ k₂ → ⟪pUl1 k₁, pUl1 k₂⟫_ℂ = 0)
    (hZ_orth : ∀ k, (Zul1 b).toEuclideanLin (pUl1 k) = 0) :
    (Real.sqrt βUl1 : ℂ) • ∑ k ∈ groupMembers groupOf g,
        (ω k : ℂ) • (ul1RxSignal H βUl1 v pUl1 Zul1 b).toEuclideanLin (pUl1 k) =
      (((τUl1 : ℝ) * βUl1 : ℝ) : ℂ) • groupEffUplinkChannel H groupOf ω v b g := by
  have hk_eval : ∀ k : Fin K, (ul1RxSignal H βUl1 v pUl1 Zul1 b).toEuclideanLin (pUl1 k) =
      ((Real.sqrt βUl1 : ℂ) * (τUl1 : ℂ)) • effUplinkChannel H v b k := fun k ↦ by
    rw [ul1RxSignal_eq_effUplink_sum]; exact colRow_sum_toEuclideanLin_orth _ _ pUl1 (Zul1 b) k
      (hp_norm k) (fun k' hk' ↦ hp_orth k' k hk') (hZ_orth k)
  simp only [hk_eval, smul_smul, groupEffUplinkChannel_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  exact_mod_cast ((by ring : Real.sqrt βUl1 * (ω k * (Real.sqrt βUl1 * (τUl1 : ℝ))) =
    (τUl1 : ℝ) * Real.sqrt βUl1 ^ 2 * ω k).trans (by rw [Real.sq_sqrt hβ]))
private lemma localMmsePilotPrecoder_eq_of_cov (Ωmat : Matrix (Fin τUl1) (Fin τUl1) ℂ) (b : Fin B)
    (g : Fin G) (hτ : τUl1 ≠ 0) (hβ : 0 < βUl1) (hω : ∀ k, 0 ≤ ω k) (hlam : 0 < lam b)
    (hp_norm : ∀ k, ‖pUl1 k‖ ^ 2 = τUl1) (hp_orth : ∀ k₁ k₂, k₁ ≠ k₂ → ⟪pUl1 k₁, pUl1 k₂⟫_ℂ = 0)
    (hZ_orth : ∀ k, (Zul1 b).toEuclideanLin (pUl1 k) = 0)
    (hcov : ul1PilotCovMatrix (ul1RxSignal H βUl1 v pUl1 Zul1 b) Ωmat βUl1 (lam b) σBsSq =
      (((τUl1 : ℝ) * βUl1 : ℝ) : ℂ) • distBrLocalMatrix H ω v lam b) :
    localMmsePilotPrecoder groupOf βUl1 (lam b) σBsSq ω Ωmat (ul1RxSignal H βUl1 v pUl1 Zul1 b)
        pUl1 g = localMmsePrecoder H groupOf ω v lam b g := by
  rw [localMmsePilotPrecoder, hcov, ul1RxSignal_weighted_sum_orth H groupOf βUl1 ω v pUl1 Zul1 b g
    hβ.le hp_norm hp_orth hZ_orth, smul_posDef_inv_toEuclideanLin
    (distBrLocalMatrix_posDef H ω v lam b hω hlam) (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (Nat.cast_ne_zero.mpr hτ) (ne_of_gt hβ))), localMmsePrecoder]
/-- Exact recovery of `localMmsePrecoder` by `localMmsePilotPrecoder` for uniform weights. -/
theorem localMmsePilotPrecoder_unit_weights_eq_localMmsePrecoder (b : Fin B) (g : Fin G)
    (hτ : τUl1 ≠ 0) (hβ : 0 < βUl1) (hlam : 0 < lam b) (hp_norm : ∀ k, ‖pUl1 k‖ ^ 2 = τUl1)
    (hp_orth : ∀ k₁ k₂, k₁ ≠ k₂ → ⟪pUl1 k₁, pUl1 k₂⟫_ℂ = 0)
    (hZ_orth : ∀ k, (Zul1 b).toEuclideanLin (pUl1 k) = 0) (hZ_cov : Zul1 b * (Zul1 b)ᴴ =
      (((τUl1 : ℝ) * σBsSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) :
    localMmsePilotPrecoder groupOf βUl1 (lam b) σBsSq (fun _ ↦ 1) 1
        (ul1RxSignal H βUl1 v pUl1 Zul1 b) pUl1 g =
      localMmsePrecoder H groupOf (fun _ ↦ 1) v lam b g :=
  localMmsePilotPrecoder_eq_of_cov H groupOf βUl1 σBsSq (fun _ ↦ 1) v lam pUl1 Zul1 1 b g hτ hβ
    (fun _ ↦ zero_le_one) hlam hp_norm hp_orth hZ_orth
    (ul1PilotCovMatrix_unit_eq H βUl1 σBsSq v lam pUl1 Zul1 b hβ.le hp_norm hp_orth hZ_orth hZ_cov)
/-- Exact recovery of `localMmsePrecoder` for arbitrary weights `ω` under noiseless
(`σBsSq = 0`, `Zul1 = 0`) time-orthogonal pilots. -/
theorem localMmsePilotPrecoder_timeOrth_eq_localMmsePrecoder (b : Fin B) (g : Fin G) (hK : K ≠ 0)
    (hβ : 0 < βUl1) (hω : ∀ k, 0 ≤ ω k) (hlam : 0 < lam b) :
    let pStd : Fin K → EuclideanSpace ℂ (Fin K) :=
      fun k ↦ (Real.sqrt (K : ℝ) : ℂ) • EuclideanSpace.single k 1
    localMmsePilotPrecoder groupOf βUl1 (lam b) 0 ω (Matrix.diagonal fun k ↦ (ω k : ℂ))
        (ul1RxSignal H βUl1 v pStd 0 b) pStd g = localMmsePrecoder H groupOf ω v lam b g := by
  intro pStd; obtain ⟨hp_norm, hp_orth⟩ := timeOrthPilot_norm_and_orth K
  exact localMmsePilotPrecoder_eq_of_cov H groupOf βUl1 0 ω v lam pStd 0
    (Matrix.diagonal fun k ↦ (ω k : ℂ)) b g hK hβ hω hlam hp_norm hp_orth (fun _ ↦ by simp)
    (ul1PilotCovMatrix_timeOrth_eq H βUl1 ω v lam b hβ.le)
/-- Exact noiseless recovery of `localMfPrecoder` by `localMfPilotPrecoder` for arbitrary `ω`. -/
theorem localMfPilotPrecoder_eq_localMfPrecoder (b : Fin B) (g : Fin G) (hτ : τUl2 ≠ 0)
    (hβ : 0 < βUl2) (hZ : Zul2 b = 0) (hp_norm : ‖pUl2 g‖ ^ 2 = τUl2)
    (hp_orth : ∀ g', g' ≠ g → ⟪pUl2 g', pUl2 g⟫_ℂ = 0) :
    localMfPilotPrecoder τUl2 βUl2 (lam b) (ul2RxSignal H groupOf βUl2 ω v pUl2 Zul2 b) pUl2 g =
      localMfPrecoder H groupOf ω v lam b g := by
  rw [localMfPilotPrecoder, show (((lam b * ((τUl2 : ℝ) * Real.sqrt βUl2) : ℝ) : ℂ)⁻¹) •
      (ul2RxSignal H groupOf βUl2 ω v pUl2 Zul2 b).toEuclideanLin (pUl2 g) = (lam b : ℂ)⁻¹ •
      ul2LsEst τUl2 βUl2 (ul2RxSignal H groupOf βUl2 ω v pUl2 Zul2 b) pUl2 g by
      rw [ul2LsEst, smul_smul, Complex.ofReal_mul, mul_inv],
    ul2LsEst_exact_of_orth_noiseless H groupOf βUl2 ω v pUl2 Zul2 b g hτ hβ hZ hp_norm hp_orth,
    localMfPrecoder]
private lemma distBrPilotStep_eq_of_cov (Ωmat : Matrix (Fin τUl1) (Fin τUl1) ℂ) (b : Fin B)
    (g : Fin G) (hτ1 : τUl1 ≠ 0) (hβ1 : 0 < βUl1) (hτDl : τDl ≠ 0) (hβ3 : 0 < βUl3)
    (hω : ∀ k, 0 ≤ ω k) (hlam : 0 < lam b) (hp1_norm : ∀ k, ‖pUl1 k‖ ^ 2 = τUl1)
    (hp1_orth : ∀ k₁ k₂, k₁ ≠ k₂ → ⟪pUl1 k₁, pUl1 k₂⟫_ℂ = 0) (hpDl_norm : ‖pDl g‖ ^ 2 = τDl)
    (hpDl_orth : ∀ g', g' ≠ g → ⟪pDl g', pDl g⟫_ℂ = 0)
    (hZ1_orth : ∀ k, (Zul1 b).toEuclideanLin (pUl1 k) = 0)
    (hcov : ul1PilotCovMatrix (ul1RxSignal H βUl1 v pUl1 Zul1 b) Ωmat βUl1 (lam b) σBsSq =
      (((τUl1 : ℝ) * βUl1 : ℝ) : ℂ) • distBrLocalMatrix H ω v lam b)
    (hZdl : ∀ k, Zdl k = 0) (hZul3 : Zul3 b = 0) :
    distBrPilotStep groupOf βUl1 ω Ωmat (ul1RxSignal H βUl1 v pUl1 Zul1 b) pUl1 βUl3
        (ul3RxSignal H βUl3 ω v (dlRxSignal H w pDl Zdl) Zul3 b) pDl (lam b) σBsSq (w b g) g =
      distBrStep H groupOf ω v w lam b g := by
  have hc : (((τUl1 : ℝ) * βUl1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hτ1) (ne_of_gt hβ1))
  have hul3 : ((((τUl1 : ℝ) * βUl1) / ((τDl : ℝ) * Real.sqrt βUl3) : ℝ) : ℂ) •
        (ul3RxSignal H βUl3 ω v (dlRxSignal H w pDl Zdl) Zul3 b).toEuclideanLin (pDl g) =
      (((τUl1 : ℝ) * βUl1 : ℝ) : ℂ) • fullNetworkTerm H ω v w b g := by
    rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, ← smul_smul, ← ul3LsEst,
      ul3LsEst_exact_of_orth_noiseless H βUl3 ω v w pDl Zdl Zul3 b g hτDl hβ3 hZdl hZul3
        hpDl_norm hpDl_orth]
  rw [distBrPilotStep, hcov, ul1RxSignal_weighted_sum_orth H groupOf βUl1 ω v pUl1 Zul1 b g hβ1.le
    hp1_norm hp1_orth hZ1_orth, hul3, show (((τUl1 : ℝ) * βUl1 * lam b : ℝ) : ℂ) • w b g =
      (((τUl1 : ℝ) * βUl1 : ℝ) : ℂ) • ((lam b : ℂ) • w b g) by rw [smul_smul, Complex.ofReal_mul],
    ← smul_sub, ← smul_sub, smul_posDef_inv_toEuclideanLin
      (distBrLocalMatrix_posDef H ω v lam b hω hlam) hc,
    distBrStep_eq_explicit H groupOf ω v w lam b g hω hlam, fullNetworkTerm]
/-- Exact recovery of `distBrStep` by `distBrPilotStep` for uniform weights `ω = 1`. -/
theorem distBrPilotStep_unit_weights_eq_distBrStep (b : Fin B) (g : Fin G) (hτ1 : τUl1 ≠ 0)
    (hβ1 : 0 < βUl1) (hτDl : τDl ≠ 0) (hβ3 : 0 < βUl3) (hlam : 0 < lam b)
    (hp1_norm : ∀ k, ‖pUl1 k‖ ^ 2 = τUl1) (hp1_orth : ∀ k₁ k₂, k₁ ≠ k₂ → ⟪pUl1 k₁, pUl1 k₂⟫_ℂ = 0)
    (hpDl_norm : ‖pDl g‖ ^ 2 = τDl) (hpDl_orth : ∀ g', g' ≠ g → ⟪pDl g', pDl g⟫_ℂ = 0)
    (hZ1_orth : ∀ k, (Zul1 b).toEuclideanLin (pUl1 k) = 0) (hZ1_cov : Zul1 b * (Zul1 b)ᴴ =
      (((τUl1 : ℝ) * σBsSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))
    (hZdl : ∀ k, Zdl k = 0) (hZul3 : Zul3 b = 0) :
    distBrPilotStep groupOf βUl1 (fun _ ↦ 1) 1 (ul1RxSignal H βUl1 v pUl1 Zul1 b) pUl1 βUl3
        (ul3RxSignal H βUl3 (fun _ ↦ 1) v (dlRxSignal H w pDl Zdl) Zul3 b) pDl
        (lam b) σBsSq (w b g) g = distBrStep H groupOf (fun _ ↦ 1) v w lam b g :=
  distBrPilotStep_eq_of_cov H groupOf βUl1 βUl3 σBsSq (fun _ ↦ 1) v w lam pUl1 pDl Zul1 Zdl Zul3 1
    b g hτ1 hβ1 hτDl hβ3 (fun _ ↦ zero_le_one) hlam hp1_norm hp1_orth hpDl_norm hpDl_orth hZ1_orth
    (ul1PilotCovMatrix_unit_eq H βUl1 σBsSq v lam pUl1 Zul1 b hβ1.le hp1_norm hp1_orth hZ1_orth
      hZ1_cov) hZdl hZul3
/-- Exact recovery of `distBrStep` for arbitrary `ω` under noiseless (`σBsSq = 0`, `Zul1 = 0`)
time-orthogonal UL-1 pilots. -/
theorem distBrPilotStep_timeOrth_eq_distBrStep (b : Fin B) (g : Fin G) (hK : K ≠ 0)
    (hβ1 : 0 < βUl1) (hτDl : τDl ≠ 0) (hβ3 : 0 < βUl3) (hω : ∀ k, 0 ≤ ω k) (hlam : 0 < lam b)
    (hpDl_norm : ‖pDl g‖ ^ 2 = τDl) (hpDl_orth : ∀ g', g' ≠ g → ⟪pDl g', pDl g⟫_ℂ = 0)
    (hZdl : ∀ k, Zdl k = 0) (hZul3 : Zul3 b = 0) :
    let pStd : Fin K → EuclideanSpace ℂ (Fin K) :=
      fun k ↦ (Real.sqrt (K : ℝ) : ℂ) • EuclideanSpace.single k 1
    distBrPilotStep groupOf βUl1 ω (Matrix.diagonal fun k ↦ (ω k : ℂ))
        (ul1RxSignal H βUl1 v pStd 0 b) pStd βUl3
        (ul3RxSignal H βUl3 ω v (dlRxSignal H w pDl Zdl) Zul3 b) pDl (lam b) 0 (w b g) g =
      distBrStep H groupOf ω v w lam b g := by
  intro pStd; obtain ⟨hp_norm, hp_orth⟩ := timeOrthPilot_norm_and_orth K
  exact distBrPilotStep_eq_of_cov H groupOf βUl1 βUl3 0 ω v w lam pStd pDl 0 Zdl Zul3
    (Matrix.diagonal fun k ↦ (ω k : ℂ)) b g hK hβ1 hτDl hβ3 hω hlam hp_norm hp_orth hpDl_norm
    hpDl_orth (fun _ ↦ by simp) (ul1PilotCovMatrix_timeOrth_eq H βUl1 ω v lam b hβ1.le) hZdl hZul3
/-- Exact recovery of `distBrGsStep` by `distBrGsPilotStep` under orthogonal UL-2 and DL pilots. -/
theorem distBrGsPilotStep_eq_distBrGsStep (b : Fin B) (g : Fin G) (hτ2 : τUl2 ≠ 0)
    (hβ2 : 0 < βUl2) (hτDl : τDl ≠ 0) (hβ3 : 0 < βUl3) (hlam : 0 < lam b)
    (hp2_norm : ∀ g', ‖pUl2 g'‖ ^ 2 = τUl2)
    (hp2_orth : ∀ g₁ g₂, g₁ ≠ g₂ → ⟪pUl2 g₁, pUl2 g₂⟫_ℂ = 0)
    (hpDl_norm : ‖pDl g‖ ^ 2 = τDl) (hpDl_orth : ∀ g', g' ≠ g → ⟪pDl g', pDl g⟫_ℂ = 0)
    (hZ2_orth : ∀ g', (Zul2 b).toEuclideanLin (pUl2 g') = 0) (hZ2_cov : Zul2 b * (Zul2 b)ᴴ =
      (((τUl2 : ℝ) * σBsSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))
    (hZdl : ∀ k, Zdl k = 0) (hZul3 : Zul3 b = 0) :
    distBrGsPilotStep βUl2 (ul2RxSignal H groupOf βUl2 ω v pUl2 Zul2 b) pUl2 βUl3
        (ul3RxSignal H βUl3 ω v (dlRxSignal H w pDl Zdl) Zul3 b) pDl (lam b) σBsSq (w b g) g =
      distBrGsStep H groupOf ω v w lam b g := by
  have hc : (((τUl2 : ℝ) * βUl2 * (1 / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hτ2) (ne_of_gt hβ2)) (by norm_num))
  have hcov : ul2RxSignal H groupOf βUl2 ω v pUl2 Zul2 b *
        (ul2RxSignal H groupOf βUl2 ω v pUl2 Zul2 b)ᴴ +
        (((τUl2 : ℝ) * (βUl2 * lam b - σBsSq) : ℝ) : ℂ) • 1 =
      (((τUl2 : ℝ) * βUl2 * (1 / 2) : ℝ) : ℂ) • brGsLocalCovMatrix H groupOf ω v lam b := by
    rw [ul2RxSignal_eq_group_sum, sum_colRow_gram_orth (Real.sqrt βUl2)
      (groupEffUplinkChannel H groupOf ω v b) pUl2 (Zul2 b) hp2_norm hp2_orth hZ2_orth,
      Real.sq_sqrt hβ2.le, hZ2_cov, brGsLocalCovMatrix_def, smul_smul, add_assoc,
      show (((τUl2 : ℝ) * βUl2 * (1 / 2) : ℝ) : ℂ) * (2 : ℂ) = (((τUl2 : ℝ) * βUl2 : ℝ) : ℂ) by
        push_cast; ring, smul_add, smul_smul]; congr 1; rw [← add_smul]; congr 1; push_cast; ring
  have hy2_vec : (Real.sqrt βUl2 : ℂ) •
        (ul2RxSignal H groupOf βUl2 ω v pUl2 Zul2 b).toEuclideanLin (pUl2 g) =
      (((τUl2 : ℝ) * βUl2 : ℝ) : ℂ) • groupEffUplinkChannel H groupOf ω v b g := by
    rw [ul2RxSignal_eq_group_sum, colRow_sum_toEuclideanLin_orth _ _ pUl2 (Zul2 b) g (hp2_norm g)
      (fun g' hg' ↦ hp2_orth g' g hg') (hZ2_orth g), smul_smul]; congr 1
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    exact_mod_cast ((by ring : Real.sqrt βUl2 * (Real.sqrt βUl2 * (τUl2 : ℝ)) =
      (τUl2 : ℝ) * Real.sqrt βUl2 ^ 2).trans (by rw [Real.sq_sqrt hβ2.le]))
  have hy3_vec : (((βUl2 * (τUl2 : ℝ)) / (Real.sqrt βUl3 * (τDl : ℝ)) : ℝ) : ℂ) •
        (ul3RxSignal H βUl3 ω v (dlRxSignal H w pDl Zdl) Zul3 b).toEuclideanLin (pDl g) =
      (((τUl2 : ℝ) * βUl2 : ℝ) : ℂ) • fullNetworkTerm H ω v w b g := by
    rw [mul_comm βUl2, mul_comm (Real.sqrt βUl3), div_eq_mul_inv, Complex.ofReal_mul,
      Complex.ofReal_inv, ← smul_smul, ← ul3LsEst, ul3LsEst_exact_of_orth_noiseless H βUl3 ω v w
        pDl Zdl Zul3 b g hτDl hβ3 hZdl hZul3 hpDl_norm hpDl_orth]
  rw [distBrGsPilotStep, hcov, hy2_vec, hy3_vec, show ((βUl2 * (τUl2 : ℝ) * lam b : ℝ) : ℂ) • w b g
      = (((τUl2 : ℝ) * βUl2 : ℝ) : ℂ) • ((lam b : ℂ) • w b g) by
      rw [mul_comm βUl2, smul_smul, Complex.ofReal_mul], ← smul_sub, ← smul_sub, ← map_neg]
  have hrhs : -((((τUl2 : ℝ) * βUl2 : ℝ) : ℂ) • (groupEffUplinkChannel H groupOf ω v b g -
        fullNetworkTerm H ω v w b g - (lam b : ℂ) • w b g)) =
      (((τUl2 : ℝ) * βUl2 * (1 / 2) : ℝ) : ℂ) • lagrangianGradBs H groupOf ω v w lam b g := by
    rw [lagrangianGradBs_def, ← fullNetworkTerm, smul_smul, ← neg_smul]; congr 1; push_cast; ring
  rw [hrhs, smul_posDef_inv_toEuclideanLin (brGsLocalCovMatrix_posDef H groupOf ω v lam b hlam) hc,
    distBrGsStep_def]
/-- Exact noiseless recovery of `sumMseGradBs` by `distGbPilotGrad` for arbitrary weights `ω`. -/
theorem distGbPilotGrad_eq_sumMseGradBs (b : Fin B) (g : Fin G) (hτ2 : τUl2 ≠ 0)
    (hβ2 : 0 < βUl2) (hτDl : τDl ≠ 0) (hβ3 : 0 < βUl3)
    (hp2_norm : ‖pUl2 g‖ ^ 2 = τUl2) (hp2_orth : ∀ g', g' ≠ g → ⟪pUl2 g', pUl2 g⟫_ℂ = 0)
    (hpDl_norm : ‖pDl g‖ ^ 2 = τDl) (hpDl_orth : ∀ g', g' ≠ g → ⟪pDl g', pDl g⟫_ℂ = 0)
    (hZ2 : Zul2 b = 0) (hZdl : ∀ k, Zdl k = 0) (hZul3 : Zul3 b = 0) :
    distGbPilotGrad τDl βUl3 (ul3RxSignal H βUl3 ω v (dlRxSignal H w pDl Zdl) Zul3 b) pDl
        τUl2 βUl2 (ul2RxSignal H groupOf βUl2 ω v pUl2 Zul2 b) pUl2 g =
      sumMseGradBs H groupOf ω v w b g := by
  rw [distGbPilotGrad, ul3LsEst_exact_of_orth_noiseless H βUl3 ω v w pDl Zdl Zul3 b g hτDl hβ3 hZdl
    hZul3 hpDl_norm hpDl_orth, ul2LsEst_exact_of_orth_noiseless H groupOf βUl2 ω v pUl2 Zul2 b g
    hτ2 hβ2 hZ2 hp2_norm hp2_orth, sumMseGradBs_def, ← fullNetworkTerm, neg_smul, smul_sub, neg_sub]
/-- Projecting the `distGbPilotGrad` update onto the per-BS power ball recovers `distGbStep`. -/
theorem distGbPilotStep_eq_distGbStep (ρBs α : ℝ) (b : Fin B) (hτ2 : τUl2 ≠ 0) (hβ2 : 0 < βUl2)
    (hτDl : τDl ≠ 0) (hβ3 : 0 < βUl3) (hp2_norm : ∀ g, ‖pUl2 g‖ ^ 2 = τUl2)
    (hp2_orth : ∀ g₁ g₂, g₁ ≠ g₂ → ⟪pUl2 g₁, pUl2 g₂⟫_ℂ = 0) (hpDl_norm : ∀ g, ‖pDl g‖ ^ 2 = τDl)
    (hpDl_orth : ∀ g₁ g₂, g₁ ≠ g₂ → ⟪pDl g₁, pDl g₂⟫_ℂ = 0)
    (hZ2 : Zul2 b = 0) (hZdl : ∀ k, Zdl k = 0) (hZul3 : Zul3 b = 0) :
    projBsPowerBall ρBs (fun g ↦ w b g - α •
        distGbPilotGrad τDl βUl3 (ul3RxSignal H βUl3 ω v (dlRxSignal H w pDl Zdl) Zul3 b) pDl
          τUl2 βUl2 (ul2RxSignal H groupOf βUl2 ω v pUl2 Zul2 b) pUl2 g) =
      distGbStep H groupOf ω v ρBs α w b := by
  rw [distGbStep_def]; congr 1; funext g
  rw [distGbUnprojStep_def, distGbPilotGrad_eq_sumMseGradBs H groupOf βUl2 βUl3 ω v w pUl2 pDl Zul2
    Zdl Zul3 b g hτ2 hβ2 hτDl hβ3 (hp2_norm g) (fun g' hg' ↦ hp2_orth g' g hg') (hpDl_norm g)
    (fun g' hg' ↦ hpDl_orth g' g hg') hZ2 hZdl hZul3]
end ChannelAndRecovery
section PilotOverheadAndEffectiveRate
/-- Nonzero pairwise orthogonal pilot vectors in `EuclideanSpace ℂ (Fin τ)` have card `≤ τ`. -/
theorem card_le_dim_of_pairwise_orthogonal {ι : Type*} [Fintype ι] {τ : ℕ}
    (p : ι → EuclideanSpace ℂ (Fin τ)) (hp_ne : ∀ i, p i ≠ 0)
    (hp_orth : ∀ i j, i ≠ j → ⟪p i, p j⟫_ℂ = 0) : Fintype.card ι ≤ τ := by
  simpa [finrank_euclideanSpace_fin] using
    (linearIndependent_of_ne_zero_of_inner_eq_zero hp_ne hp_orth (𝕜 := ℂ)).fintype_card_le_finrank
/-- Pairwise orthogonal antenna-specific UL pilot matrices satisfy `K * N ≤ τUl`. -/
theorem ul_pilot_len_ge_mul {K N τUl : ℕ} (P : Fin K → Matrix (Fin τUl) (Fin N) ℂ) (hτ : τUl ≠ 0)
    (hP : ∀ k' k, (P k')ᴴ * P k =
      if k' = k then (τUl : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) else 0) : K * N ≤ τUl := by
  let col : Fin K × Fin N → EuclideanSpace ℂ (Fin τUl) := fun kn ↦ WithLp.toLp 2 (P kn.1 · kn.2)
  have hinner : ∀ a b : Fin K × Fin N, ⟪col a, col b⟫_ℂ = ((P a.1)ᴴ * P b.1) a.2 b.2 := fun a b ↦ by
    simp only [col, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Pi.star_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hne : ∀ a : Fin K × Fin N, col a ≠ 0 := fun a ha ↦ by
    have h0 : ⟪col a, col a⟫_ℂ = 0 := by rw [ha, inner_zero_left]
    rw [hinner, hP a.1 a.1] at h0; simp [Nat.cast_ne_zero.mpr hτ] at h0
  have horth : ∀ a b : Fin K × Fin N, a ≠ b → ⟪col a, col b⟫_ℂ = 0 := fun a b hab ↦ by
    rw [hinner, hP a.1 b.1]; by_cases hk : a.1 = b.1
    · simp [hk, show a.2 ≠ b.2 from fun hn ↦ hab (Prod.ext hk hn)]
    · simp [hk]
  simpa [Fintype.card_prod] using card_le_dim_of_pairwise_orthogonal col hne horth
/-- Orthogonal pilot overhead lower bound `K * N + G ≤ τUl + τDl` for the centralized scheme. -/
theorem centralized_pilot_overhead_lower_bound {K G N τUl τDl : ℕ}
    (P : Fin K → Matrix (Fin τUl) (Fin N) ℂ) (pDl : Fin G → EuclideanSpace ℂ (Fin τDl))
    (hτUl : τUl ≠ 0) (hP : ∀ k' k, (P k')ᴴ * P k =
      if k' = k then (τUl : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) else 0)
    (hpDl_ne : ∀ g, pDl g ≠ 0) (hpDl_orth : ∀ g₁ g₂, g₁ ≠ g₂ → ⟪pDl g₁, pDl g₂⟫_ℂ = 0) :
    K * N ≤ τUl ∧ G ≤ τDl ∧ K * N + G ≤ τUl + τDl := by
  have h2 : G ≤ τDl := by simpa using card_le_dim_of_pairwise_orthogonal pDl hpDl_ne hpDl_orth
  exact ⟨ul_pilot_len_ge_mul P hτUl hP, h2, Nat.add_le_add (ul_pilot_len_ge_mul P hτUl hP) h2⟩
/-- Orthogonal pilot overhead lower bounds across `I` bi-directional training iterations. -/
theorem bidirectional_pilot_overhead_lower_bounds {K G τUl1 τUl2 τDl : ℕ} (I : ℕ)
    (pUl1 : Fin K → EuclideanSpace ℂ (Fin τUl1)) (pUl2 : Fin G → EuclideanSpace ℂ (Fin τUl2))
    (pDl : Fin G → EuclideanSpace ℂ (Fin τDl)) (hp1_ne : ∀ k, pUl1 k ≠ 0)
    (hp1_orth : ∀ k₁ k₂, k₁ ≠ k₂ → ⟪pUl1 k₁, pUl1 k₂⟫_ℂ = 0) (hp2_ne : ∀ g, pUl2 g ≠ 0)
    (hp2_orth : ∀ g₁ g₂, g₁ ≠ g₂ → ⟪pUl2 g₁, pUl2 g₂⟫_ℂ = 0) (hpDl_ne : ∀ g, pDl g ≠ 0)
    (hpDl_orth : ∀ g₁ g₂, g₁ ≠ g₂ → ⟪pDl g₁, pDl g₂⟫_ℂ = 0) :
    (K + G) * I ≤ (τUl1 + τDl) * I ∧ 2 * G * I ≤ (τUl2 + τDl) * I ∧
      (K + 2 * G) * I ≤ (τUl1 + τDl + τDl) * I ∧ 3 * G * I ≤ (τUl2 + τDl + τDl) * I := by
  have hK : K ≤ τUl1 := by simpa using card_le_dim_of_pairwise_orthogonal pUl1 hp1_ne hp1_orth
  have hG2 : G ≤ τUl2 := by simpa using card_le_dim_of_pairwise_orthogonal pUl2 hp2_ne hp2_orth
  have hGDl : G ≤ τDl := by simpa using card_le_dim_of_pairwise_orthogonal pDl hpDl_ne hpDl_orth
  exact ⟨Nat.mul_le_mul_right I (by omega), Nat.mul_le_mul_right I (by omega),
    Nat.mul_le_mul_right I (by omega), Nat.mul_le_mul_right I (by omega)⟩
/-- Effective sum-group rate `(1 - i (r_ce / r_t)) R` across `i` training iterations. -/
noncomputable def effectiveSumGroupRate (i : ℕ) (rCe rT R : ℝ) : ℝ :=
  (1 - (i : ℝ) * (rCe / rT)) * R
/-- Positivity of `effectiveSumGroupRate` when `0 < rT`, `(i : ℝ) * rCe < rT`, and `0 < R`. -/
theorem effectiveSumGroupRate_pos {i : ℕ} {rCe rT R : ℝ} (hrT : 0 < rT)
    (hovh : (i : ℝ) * rCe < rT) (hR : 0 < R) : 0 < effectiveSumGroupRate i rCe rT R := by
  rw [effectiveSumGroupRate]
  exact mul_pos (sub_pos.mpr (by rw [← mul_div_assoc, div_lt_one hrT]; exact hovh)) hR
/-- Strict decrease of `effectiveSumGroupRate` in `rCe` when `0 < i`, `0 < rT`, and `0 < R`. -/
theorem effectiveSumGroupRate_lt_of_rCe_lt {i : ℕ} {rCe₁ rCe₂ rT R : ℝ} (hi : 0 < i)
    (hrT : 0 < rT) (hR : 0 < R) (hrCe : rCe₁ < rCe₂) :
    effectiveSumGroupRate i rCe₂ rT R < effectiveSumGroupRate i rCe₁ rT R := by
  have h := mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hrCe hrT) (Nat.cast_pos.mpr hi)
  rw [effectiveSumGroupRate, effectiveSumGroupRate]; exact mul_lt_mul_of_pos_right (by linarith) hR
/-- Group-specific pilot designs strictly lower pilot overhead and raise `effectiveSumGroupRate`. -/
theorem distGroup_overhead_and_effectiveSumGroupRate_lt {G K I : ℕ} {rT R : ℝ}
    (hGK : G < K) (hI : 0 < I) (hrT : 0 < rT) (hR : 0 < R) :
    2 * G < K + G ∧ 3 * G * I < (K + 2 * G) * I ∧ 2 * G * I < (K + G) * I ∧
      effectiveSumGroupRate I ((K + 2 * G : ℕ) : ℝ) rT R <
        effectiveSumGroupRate I ((3 * G : ℕ) : ℝ) rT R := by
  have h2 : 3 * G < K + 2 * G := by omega
  refine ⟨by omega, Nat.mul_lt_mul_of_pos_right h2 hI, Nat.mul_lt_mul_of_pos_right (by omega) hI,
    effectiveSumGroupRate_lt_of_rCe_lt hI hrT hR (by exact_mod_cast h2)⟩
end PilotOverheadAndEffectiveRate
end Papers.arxiv_2211_07172
end
