module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. R. Horsley, "Tutorial: Topology,
   waves, and the refractive index", arXiv:2202.08643 (v1), https://arxiv.org/abs/2202.08643,
   DOI: https://doi.org/10.1007/s10773-023-05368-y. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08643.Defs
public import Papers.arxiv_2202_08643.VolovikFaceLimits
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2202_08643.CoordCalculus
import Papers.arxiv_2202_08643.VolovikBandIntegrals
import Papers.arxiv_2202_08643.VolovikModeCounting
import Papers.arxiv_2202_08643.VolovikResolventAlgebra
import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Concrete Non-Degenerate Witness for Volovik Mode Counting

Provides an explicit smooth $2 \times 2$ Dirac/Pauli slab model with periodic momentum directions,
gapped asymptotic regions at $X_{A'} = -1$ and $X_A = 1$, an interior gap closing inside
$(-1, 1)$, and matching band eigenbases, establishing joint non-vacuity of the hypotheses of
`spectralAsymmetry_eq_nuBar_diff` and `interfaceModeCount_eq_chern_diff` from
`VolovikModeCounting`.

## Main declarations

* `volovikBulkEdge_nondegenerate`.
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Matrix Filter Electromagnetism
open scoped Matrix Topology

private noncomputable def vec3Norm (d : Vec3R) : ℝ :=
  Real.sqrt (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)

private lemma vec3Norm_sq (d : Vec3R) : vec3Norm d ^ 2 = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma vec3Norm_pos {d : Vec3R} (hd : d ≠ 0) : 0 < vec3Norm d := by
  refine Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) fun h0 ↦ hd ?_)
  have h00 : d 0 = 0 := by nlinarith
  have h01 : d 1 = 0 := by nlinarith
  have h02 : d 2 = 0 := by nlinarith
  ext k; fin_cases k <;> simp [h00, h01, h02]

private noncomputable def pauliEigVec (d : Vec3R) : Fin 2 → Fin 2 → ℂ :=
  let r := vec3Norm d
  let w : ℂ := (d 0 : ℂ) + (d 1 : ℂ) * Complex.I
  let wc : ℂ := (d 0 : ℂ) - (d 1 : ℂ) * Complex.I
  if 0 ≤ d 2 then
    let s := Real.sqrt (2 * r * (r + d 2))
    ![((s : ℝ) : ℂ)⁻¹ • ![-wc, ((r + d 2 : ℝ) : ℂ)],
      ((s : ℝ) : ℂ)⁻¹ • ![((r + d 2 : ℝ) : ℂ), w]]
  else
    let s := Real.sqrt (2 * r * (r - d 2))
    ![((s : ℝ) : ℂ)⁻¹ • ![((r - d 2 : ℝ) : ℂ), -w],
      ((s : ℝ) : ℂ)⁻¹ • ![wc, ((r - d 2 : ℝ) : ℂ)]]

private lemma sqrt_ofReal_ne_zero {x : ℝ} (hx : 0 < x) : (Real.sqrt x : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne'

private lemma hermitianInner_smul_self {s : ℝ} (hs : (s : ℂ) ≠ 0) {a b : ℂ}
    (h : star a * a + star b * b = ((s * s : ℝ) : ℂ)) :
    hermitianInner ((s : ℂ)⁻¹ • ![a, b]) ((s : ℂ)⁻¹ • ![a, b]) = 1 := by
  rw [hermitianInner_apply, Fin.sum_univ_two]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.star_def]
  calc
    (s : ℂ)⁻¹ * star a * ((s : ℂ)⁻¹ * a) + (s : ℂ)⁻¹ * star b * ((s : ℂ)⁻¹ * b)
        = ((s : ℂ) * (s : ℂ))⁻¹ * (star a * a + star b * b) := by ring
    _ = ((s : ℂ) * (s : ℂ))⁻¹ * ((s : ℂ) * (s : ℂ)) := by rw [h]; push_cast; rfl
    _ = 1 := inv_mul_cancel₀ (mul_ne_zero hs hs)

private lemma hermitianInner_smul_zero (c : ℂ) {a₁ b₁ a₂ b₂ : ℂ}
    (h : star a₁ * a₂ + star b₁ * b₂ = 0) :
    hermitianInner (c • ![a₁, b₁]) (c • ![a₂, b₂]) = 0 := by
  rw [hermitianInner_apply, Fin.sum_univ_two]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_mul, ← Complex.star_def]
  calc
    star c * star a₁ * (c * a₂) + star c * star b₁ * (c * b₂)
        = star c * c * (star a₁ * a₂ + star b₁ * b₂) := by ring
    _ = 0 := by rw [h, mul_zero]

private lemma pauliEigVec_ortho {d : Vec3R} (hd : d ≠ 0) (m n : Fin 2) :
    hermitianInner (pauliEigVec d m) (pauliEigVec d n) = if m = n then 1 else 0 := by
  have hr : 0 < vec3Norm d := vec3Norm_pos hd
  have hr2 : vec3Norm d * vec3Norm d = d 0 * d 0 + d 1 * d 1 + d 2 * d 2 := by
    simpa [sq] using vec3Norm_sq d
  by_cases h2 : 0 ≤ d 2
  · have hq : 0 < 2 * vec3Norm d * (vec3Norm d + d 2) := mul_pos (by positivity) (by linarith)
    set s := Real.sqrt (2 * vec3Norm d * (vec3Norm d + d 2))
    have hs2 : s * s = 2 * vec3Norm d * (vec3Norm d + d 2) := by
      simpa [sq] using Real.sq_sqrt hq.le
    have hs : (s : ℂ) ≠ 0 := sqrt_ofReal_ne_zero hq
    have h01 : star (-((d 0 : ℂ) - (d 1 : ℂ) * Complex.I)) * ((vec3Norm d + d 2 : ℝ) : ℂ) +
        star ((vec3Norm d + d 2 : ℝ) : ℂ) * ((d 0 : ℂ) + (d 1 : ℂ) * Complex.I) = 0 := by
      simp only [Complex.star_def, map_neg, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have h10 : star ((vec3Norm d + d 2 : ℝ) : ℂ) * (-((d 0 : ℂ) - (d 1 : ℂ) * Complex.I)) +
        star ((d 0 : ℂ) + (d 1 : ℂ) * Complex.I) * ((vec3Norm d + d 2 : ℝ) : ℂ) = 0 := by
      simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hn0 : star (-((d 0 : ℂ) - (d 1 : ℂ) * Complex.I)) *
          (-((d 0 : ℂ) - (d 1 : ℂ) * Complex.I)) +
        star ((vec3Norm d + d 2 : ℝ) : ℂ) * ((vec3Norm d + d 2 : ℝ) : ℂ) = ((s * s : ℝ) : ℂ) := by
      calc
        star (-((d 0 : ℂ) - (d 1 : ℂ) * Complex.I)) * (-((d 0 : ℂ) - (d 1 : ℂ) * Complex.I)) +
            star ((vec3Norm d + d 2 : ℝ) : ℂ) * ((vec3Norm d + d 2 : ℝ) : ℂ)
            = ((d 0 * d 0 + d 1 * d 1 + (vec3Norm d + d 2) ^ 2 : ℝ) : ℂ) := by
                simp only [Complex.star_def, map_neg, map_sub, map_mul, Complex.conj_ofReal,
                  Complex.conj_I]
                push_cast; ring_nf; rw [Complex.I_sq]; ring
        _ = ((s * s : ℝ) : ℂ) := congrArg Complex.ofReal (by linarith [hr2, hs2])
    have hn1 : star ((vec3Norm d + d 2 : ℝ) : ℂ) * ((vec3Norm d + d 2 : ℝ) : ℂ) +
        star ((d 0 : ℂ) + (d 1 : ℂ) * Complex.I) * ((d 0 : ℂ) + (d 1 : ℂ) * Complex.I) =
        ((s * s : ℝ) : ℂ) := by
      calc
        star ((vec3Norm d + d 2 : ℝ) : ℂ) * ((vec3Norm d + d 2 : ℝ) : ℂ) +
            star ((d 0 : ℂ) + (d 1 : ℂ) * Complex.I) * ((d 0 : ℂ) + (d 1 : ℂ) * Complex.I)
            = ((d 0 * d 0 + d 1 * d 1 + (vec3Norm d + d 2) ^ 2 : ℝ) : ℂ) := by
                simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
                push_cast; ring_nf; rw [Complex.I_sq]; ring
        _ = ((s * s : ℝ) : ℂ) := congrArg Complex.ofReal (by linarith [hr2, hs2])
    simp only [pauliEigVec, h2, ↓reduceIte]
    fin_cases m <;> fin_cases n <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact hermitianInner_smul_self hs hn0
    · exact hermitianInner_smul_zero _ h01
    · exact hermitianInner_smul_zero _ h10
    · exact hermitianInner_smul_self hs hn1
  · have hq : 0 < 2 * vec3Norm d * (vec3Norm d - d 2) :=
      mul_pos (by positivity) (by linarith [lt_of_not_ge h2])
    set s := Real.sqrt (2 * vec3Norm d * (vec3Norm d - d 2))
    have hs2 : s * s = 2 * vec3Norm d * (vec3Norm d - d 2) := by
      simpa [sq] using Real.sq_sqrt hq.le
    have hs : (s : ℂ) ≠ 0 := sqrt_ofReal_ne_zero hq
    have h01 : star ((vec3Norm d - d 2 : ℝ) : ℂ) * ((d 0 : ℂ) - (d 1 : ℂ) * Complex.I) +
        star (-((d 0 : ℂ) + (d 1 : ℂ) * Complex.I)) * ((vec3Norm d - d 2 : ℝ) : ℂ) = 0 := by
      simp only [Complex.star_def, map_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have h10 : star ((d 0 : ℂ) - (d 1 : ℂ) * Complex.I) * ((vec3Norm d - d 2 : ℝ) : ℂ) +
        star ((vec3Norm d - d 2 : ℝ) : ℂ) * (-((d 0 : ℂ) + (d 1 : ℂ) * Complex.I)) = 0 := by
      simp only [Complex.star_def, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hn0 : star ((vec3Norm d - d 2 : ℝ) : ℂ) * ((vec3Norm d - d 2 : ℝ) : ℂ) +
        star (-((d 0 : ℂ) + (d 1 : ℂ) * Complex.I)) * (-((d 0 : ℂ) + (d 1 : ℂ) * Complex.I)) =
        ((s * s : ℝ) : ℂ) := by
      calc
        star ((vec3Norm d - d 2 : ℝ) : ℂ) * ((vec3Norm d - d 2 : ℝ) : ℂ) +
            star (-((d 0 : ℂ) + (d 1 : ℂ) * Complex.I)) * (-((d 0 : ℂ) + (d 1 : ℂ) * Complex.I))
            = ((d 0 * d 0 + d 1 * d 1 + (vec3Norm d - d 2) ^ 2 : ℝ) : ℂ) := by
                simp only [Complex.star_def, map_neg, map_add, map_mul, Complex.conj_ofReal,
                  Complex.conj_I]
                push_cast; ring_nf; rw [Complex.I_sq]; ring
        _ = ((s * s : ℝ) : ℂ) := congrArg Complex.ofReal (by linarith [hr2, hs2])
    have hn1 : star ((d 0 : ℂ) - (d 1 : ℂ) * Complex.I) * ((d 0 : ℂ) - (d 1 : ℂ) * Complex.I) +
        star ((vec3Norm d - d 2 : ℝ) : ℂ) * ((vec3Norm d - d 2 : ℝ) : ℂ) = ((s * s : ℝ) : ℂ) := by
      calc
        star ((d 0 : ℂ) - (d 1 : ℂ) * Complex.I) * ((d 0 : ℂ) - (d 1 : ℂ) * Complex.I) +
            star ((vec3Norm d - d 2 : ℝ) : ℂ) * ((vec3Norm d - d 2 : ℝ) : ℂ)
            = ((d 0 * d 0 + d 1 * d 1 + (vec3Norm d - d 2) ^ 2 : ℝ) : ℂ) := by
                simp only [Complex.star_def, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
                push_cast; ring_nf; rw [Complex.I_sq]; ring
        _ = ((s * s : ℝ) : ℂ) := congrArg Complex.ofReal (by linarith [hr2, hs2])
    simp only [pauliEigVec, h2, ↓reduceIte]
    fin_cases m <;> fin_cases n <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact hermitianInner_smul_self hs hn0
    · exact hermitianInner_smul_zero _ h01
    · exact hermitianInner_smul_zero _ h10
    · exact hermitianInner_smul_self hs hn1

private lemma pauli_mulVec_apply (d : Vec3R) (a b : ℂ) :
    TauCeti.pauli d *ᵥ ![a, b] =
      ![(d 2 : ℂ) * a + ((d 0 : ℂ) - (d 1 : ℂ) * Complex.I) * b,
        ((d 0 : ℂ) + (d 1 : ℂ) * Complex.I) * a - (d 2 : ℂ) * b] := by
  ext i; fin_cases i
  · simp [TauCeti.pauli_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [TauCeti.pauli_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

private lemma pauli_eig_check (d : Vec3R) (a b μ : ℂ)
    (h0 : (d 2 : ℂ) * a + ((d 0 : ℂ) - (d 1 : ℂ) * Complex.I) * b = μ * a)
    (h1 : ((d 0 : ℂ) + (d 1 : ℂ) * Complex.I) * a - (d 2 : ℂ) * b = μ * b) :
    TauCeti.pauli d *ᵥ ![a, b] = μ • ![a, b] := by
  rw [pauli_mulVec_apply]
  ext i; fin_cases i <;> simp [h0, h1]

private lemma pauli_mulVec_smul_eq (d : Vec3R) (c μ : ℂ) (u : Fin 2 → ℂ)
    (h : TauCeti.pauli d *ᵥ u = μ • u) :
    TauCeti.pauli d *ᵥ (c • u) = μ • (c • u) := by
  rw [Matrix.mulVec_smul, h, smul_comm]

private lemma pauliEigVec_eig {d : Vec3R} (_hd : d ≠ 0) (n : Fin 2) :
    TauCeti.pauli d *ᵥ pauliEigVec d n =
      ((![-vec3Norm d, vec3Norm d] n : ℝ) : ℂ) • pauliEigVec d n := by
  have hr2 : vec3Norm d * vec3Norm d = d 0 * d 0 + d 1 * d 1 + d 2 * d 2 := by
    simpa [sq] using vec3Norm_sq d
  have hr2c : (d 0 : ℂ) * d 0 + (d 1 : ℂ) * d 1 + (d 2 : ℂ) ^ 2 =
      (vec3Norm d : ℂ) * vec3Norm d := by
    exact_mod_cast (show d 0 * d 0 + d 1 * d 1 + d 2 ^ 2 = vec3Norm d * vec3Norm d by
      rw [sq, ← hr2])
  by_cases h2 : 0 ≤ d 2
  · have h0 : TauCeti.pauli d *ᵥ pauliEigVec d 0 = (-vec3Norm d : ℂ) • pauliEigVec d 0 := by
      simp only [pauliEigVec, h2, ↓reduceIte, Matrix.cons_val_zero]
      refine pauli_mulVec_smul_eq d _ _ _ (pauli_eig_check d _ _ _ (by push_cast; ring) (by
        calc
          ((d 0 : ℂ) + (d 1 : ℂ) * Complex.I) * (-((d 0 : ℂ) - (d 1 : ℂ) * Complex.I)) -
              (d 2 : ℂ) * ((vec3Norm d + d 2 : ℝ) : ℂ)
              = -((d 0 : ℂ) * d 0 + (d 1 : ℂ) * d 1 + (d 2 : ℂ) ^ 2 +
                  (d 2 : ℂ) * vec3Norm d) := by
                push_cast; ring_nf; rw [Complex.I_sq]; ring
          _ = (-vec3Norm d : ℂ) * ((vec3Norm d + d 2 : ℝ) : ℂ) := by
                rw [hr2c]; push_cast; ring))
    have h1 : TauCeti.pauli d *ᵥ pauliEigVec d 1 = (vec3Norm d : ℂ) • pauliEigVec d 1 := by
      simp only [pauliEigVec, h2, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine pauli_mulVec_smul_eq d _ _ _ (pauli_eig_check d _ _ _ (by
        calc
          (d 2 : ℂ) * ((vec3Norm d + d 2 : ℝ) : ℂ) +
              ((d 0 : ℂ) - (d 1 : ℂ) * Complex.I) * ((d 0 : ℂ) + (d 1 : ℂ) * Complex.I)
              = (d 0 : ℂ) * d 0 + (d 1 : ℂ) * d 1 + (d 2 : ℂ) ^ 2 +
                  (d 2 : ℂ) * vec3Norm d := by
                push_cast; ring_nf; rw [Complex.I_sq]; ring
          _ = (vec3Norm d : ℂ) * ((vec3Norm d + d 2 : ℝ) : ℂ) := by
                rw [hr2c]; push_cast; ring) (by push_cast; ring))
    fin_cases n
    · simpa using h0
    · simpa using h1
  · have h0 : TauCeti.pauli d *ᵥ pauliEigVec d 0 = (-vec3Norm d : ℂ) • pauliEigVec d 0 := by
      simp only [pauliEigVec, h2, ↓reduceIte, Matrix.cons_val_zero]
      refine pauli_mulVec_smul_eq d _ _ _ (pauli_eig_check d _ _ _ (by
        calc
          (d 2 : ℂ) * ((vec3Norm d - d 2 : ℝ) : ℂ) +
              ((d 0 : ℂ) - (d 1 : ℂ) * Complex.I) * (-((d 0 : ℂ) + (d 1 : ℂ) * Complex.I))
              = -((d 0 : ℂ) * d 0 + (d 1 : ℂ) * d 1 + (d 2 : ℂ) ^ 2) +
                  (d 2 : ℂ) * vec3Norm d := by
                push_cast; ring_nf; rw [Complex.I_sq]; ring
          _ = (-vec3Norm d : ℂ) * ((vec3Norm d - d 2 : ℝ) : ℂ) := by
                rw [hr2c]; push_cast; ring) (by push_cast; ring))
    have h1 : TauCeti.pauli d *ᵥ pauliEigVec d 1 = (vec3Norm d : ℂ) • pauliEigVec d 1 := by
      simp only [pauliEigVec, h2, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine pauli_mulVec_smul_eq d _ _ _ (pauli_eig_check d _ _ _ (by push_cast; ring) (by
        calc
          ((d 0 : ℂ) + (d 1 : ℂ) * Complex.I) * ((d 0 : ℂ) - (d 1 : ℂ) * Complex.I) -
              (d 2 : ℂ) * ((vec3Norm d - d 2 : ℝ) : ℂ)
              = (d 0 : ℂ) * d 0 + (d 1 : ℂ) * d 1 + (d 2 : ℂ) ^ 2 -
                  (d 2 : ℂ) * vec3Norm d := by
                push_cast; ring_nf; rw [Complex.I_sq]; ring
          _ = (vec3Norm d : ℂ) * ((vec3Norm d - d 2 : ℝ) : ℂ) := by
                rw [hr2c]; push_cast; ring))
    fin_cases n
    · simpa using h0
    · simpa using h1

private lemma trace_proj_comm (r : ℝ) (M A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (((r : ℂ) • 1 - M) * A * ((r : ℂ) • 1 + M) * B -
      ((r : ℂ) • 1 - M) * B * ((r : ℂ) • 1 + M) * A).trace =
      2 * (r : ℂ) * ((M * B * A).trace - (M * A * B).trace) := by
  have h1 : (((r : ℂ) • 1 - M) * A * ((r : ℂ) • 1 + M) * B).trace =
      (r : ℂ) ^ 2 * (A * B).trace + (r : ℂ) * (A * M * B).trace -
        (r : ℂ) * (M * A * B).trace - (M * A * M * B).trace := by
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul]
    ring
  have h2 : (((r : ℂ) • 1 - M) * B * ((r : ℂ) • 1 + M) * A).trace =
      (r : ℂ) ^ 2 * (B * A).trace + (r : ℂ) * (B * M * A).trace -
        (r : ℂ) * (M * B * A).trace - (M * B * M * A).trace := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul]
    ring
  have hab : (A * B).trace = (B * A).trace := Matrix.trace_mul_comm A B
  have hm : (M * A * M * B).trace = (M * B * M * A).trace := by
    rw [Matrix.mul_assoc (M * A) M B, Matrix.trace_mul_comm (M * A) (M * B),
      ← Matrix.mul_assoc]
  have hca : (A * M * B).trace = (M * B * A).trace := by
    rw [Matrix.mul_assoc A M B, Matrix.trace_mul_comm A (M * B)]
  have hcb : (B * M * A).trace = (M * A * B).trace := by
    rw [Matrix.mul_assoc B M A, Matrix.trace_mul_comm B (M * A)]
  rw [Matrix.trace_sub, h1, h2, hab, hm, hca, hcb]
  ring

private lemma trace_pauli_triple (d a b : Vec3R) :
    (TauCeti.pauli d * TauCeti.pauli a * TauCeti.pauli b).trace =
      2 * Complex.I * ((d ⬝ᵥ (a ⨯₃ b) : ℝ) : ℂ) := by
  simp [Matrix.trace, Matrix.diag_apply, TauCeti.pauli_apply,
    Fin.sum_univ_two, dotProduct, cross_apply, Fin.sum_univ_three]
  ring

private lemma bandOperatorCurvature_pauli_eq {d a b : Vec3R} {v : Fin 2 → Fin 2 → ℂ}
    (hd : d ≠ 0) (hortho : ∀ m n : Fin 2, hermitianInner (v m) (v n) = if m = n then 1 else 0)
    (heig : ∀ n : Fin 2,
      TauCeti.pauli d *ᵥ v n = ((![-vec3Norm d, vec3Norm d] n : ℝ) : ℂ) • v n) (n : Fin 2) :
    (bandOperatorCurvature ![-vec3Norm d, vec3Norm d] v (TauCeti.pauli a)
      (TauCeti.pauli b) n).re =
      (if n = 0 then -1 else 1) * (d ⬝ᵥ (a ⨯₃ b)) / (2 * vec3Norm d ^ 3) := by
  let r := vec3Norm d; have hr_pos : 0 < r := vec3Norm_pos hd
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have h2r : (2 * (r : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hr_ne
  let U := eigenbasisMatrix v; have hUU := eigenbasisMatrix_mul_conjTranspose hortho
  let Δ₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
  let Δ₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
  let P₀ := U * Δ₀ * Uᴴ; let P₁ := U * Δ₁ * Uᴴ
  have hLU i k : (TauCeti.pauli d * U) i k = (![-r, r] k : ℂ) * U i k := by
    rw [show (TauCeti.pauli d * U) i k = (TauCeti.pauli d *ᵥ v k) i by
      simp [U, eigenbasisMatrix_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct], heig k]; rfl
  have hP01 (s : ℂ) (Δ : Matrix (Fin 2) (Fin 2) ℂ)
      (h : ((r : ℂ) • 1 + s • TauCeti.pauli d) * U = U * ((2 * (r : ℂ)) • Δ)) :
      U * Δ * Uᴴ = (2 * (r : ℂ))⁻¹ • ((r : ℂ) • 1 + s • TauCeti.pauli d) := by
    rw [show U * Δ * Uᴴ = (2 * (r : ℂ))⁻¹ • (U * ((2 * (r : ℂ)) • Δ) * Uᴴ) by
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ h2r, one_smul],
      ← h, Matrix.mul_assoc, hUU, Matrix.mul_one]
  have hP0 : P₀ = (2 * (r : ℂ))⁻¹ • ((r : ℂ) • 1 - TauCeti.pauli d) := by
    have h0 := hP01 (-1) Δ₀ (by
      ext i k; dsimp only [Δ₀]
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
        Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, hLU i k, Matrix.mul_diagonal]
      fin_cases k
      · dsimp; simp only [Complex.ofReal_neg]; ring
      · dsimp; ring)
    simpa [P₀, sub_eq_add_neg] using h0
  have hP1 : P₁ = (2 * (r : ℂ))⁻¹ • ((r : ℂ) • 1 + TauCeti.pauli d) := by
    have h1 := hP01 1 Δ₁ (by
      ext i k; dsimp only [Δ₁]
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
        Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, hLU i k, Matrix.mul_diagonal]
      fin_cases k
      · dsimp; simp only [Complex.ofReal_neg]; ring
      · dsimp; ring)
    simpa [P₁] using h1
  have hB M i j : (Uᴴ * M * U) i j = hermitianInner (v i) (M *ᵥ v j) := by
    simp only [U, eigenbasisMatrix_apply, hermitianInner_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct]
    simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]; rfl
  have hP D₁ D₂ : (P₀ * D₁ * P₁ * D₂).trace =
      hermitianInner (v 0) (D₁ *ᵥ v 1) * hermitianInner (v 1) (D₂ *ᵥ v 0) := by
    rw [show P₀ * D₁ * P₁ * D₂ = U * (Δ₀ * (Uᴴ * D₁ * U) * Δ₁ * (Uᴴ * D₂)) by
        simp [P₀, P₁, Matrix.mul_assoc], Matrix.trace_mul_comm,
      show (Δ₀ * (Uᴴ * D₁ * U) * Δ₁ * (Uᴴ * D₂)) * U =
        (Δ₀ * (Uᴴ * D₁ * U)) * (Δ₁ * (Uᴴ * D₂ * U)) by simp only [Matrix.mul_assoc]]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Δ₀, Δ₁, Fin.sum_univ_two, hB]
  have htr : (P₀ * TauCeti.pauli a * P₁ * TauCeti.pauli b -
      P₀ * TauCeti.pauli b * P₁ * TauCeti.pauli a).trace =
      -((2 * Complex.I * ((d ⬝ᵥ (a ⨯₃ b) : ℝ) : ℂ)) / (r : ℂ)) := by
    rw [hP0, hP1]
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.trace_smul, smul_eq_mul]
    rw [trace_proj_comm, trace_pauli_triple, trace_pauli_triple]
    rw [show d ⬝ᵥ (b ⨯₃ a) = -(d ⬝ᵥ (a ⨯₃ b)) by
      simp [dotProduct, cross_apply, Fin.sum_univ_three]; ring]
    push_cast; field_simp [h2r, hr_ne]; ring
  have hval0 : bandOperatorCurvature ![-r, r] v (TauCeti.pauli a) (TauCeti.pauli b) 0 =
      ((-(d ⬝ᵥ (a ⨯₃ b)) / (2 * r ^ 3) : ℝ) : ℂ) := by
    simp only [bandOperatorCurvature_def, Fin.sum_univ_two, Fin.isValue, ne_eq,
      not_true_eq_false, ↓reduceIte, one_ne_zero, not_false_eq_true, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← hP _ _, ← hP _ _, ← Matrix.trace_sub, htr, show (-r - r) ^ 2 = 4 * r ^ 2 by ring]
    push_cast; field_simp [hr_ne]; ring_nf; rw [Complex.I_sq]; ring
  match n with
  | 0 =>
    change (bandOperatorCurvature ![-r, r] v (TauCeti.pauli a) (TauCeti.pauli b) 0).re = _
    rw [hval0, Complex.ofReal_re]; simp [r]
  | 1 =>
    change (bandOperatorCurvature ![-r, r] v (TauCeti.pauli a) (TauCeti.pauli b) 1).re = _
    have hsum := sum_bandOperatorCurvature_eq_zero ![-r, r] v (TauCeti.pauli a) (TauCeti.pauli b)
      fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          [exact absurd rfl hij; exact fun h ↦ hr_pos.ne' (by dsimp at h; linarith);
           exact fun h ↦ hr_pos.ne' (by dsimp at h; linarith); exact absurd rfl hij]
    rw [Fin.sum_univ_two] at hsum
    rw [eq_neg_of_add_eq_zero_right hsum, Complex.neg_re, hval0, Complex.ofReal_re]; simp [r]; ring

private noncomputable def witnessVec (q : Vec3R) : Vec3R :=
  let χ : ℝ := (4 - q 0 ^ 2) / 3
  ![Real.sin (q 1), -χ * Real.sin (q 2), -Real.cos (q 1) + (q 0 + 2) - χ * Real.cos (q 2)]

private noncomputable def witnessL (q : Vec3R) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (witnessVec q)

private noncomputable def witnessEig (X kx k : ℝ) : Fin 2 → ℝ :=
  ![-vec3Norm (witnessVec ![X, kx, k]), vec3Norm (witnessVec ![X, kx, k])]

private noncomputable def witnessEigVec (X kx k : ℝ) : Fin 2 → Fin 2 → ℂ :=
  pauliEigVec (witnessVec ![X, kx, k])

private lemma witnessL_contDiff (q : Vec3R) (a b : Fin 2) :
    ContDiffAt ℝ 2 (fun y ↦ witnessL y a b) q := by
  have hp (i : Fin 3) : ContDiff ℝ 2 (fun y : Vec3R ↦ y i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff
  have hχ : ContDiff ℝ 2 (fun y : Vec3R ↦ (4 - y 0 ^ 2) / 3) :=
    (contDiff_const.sub ((hp 0).pow 2)).div_const 3
  have hv (k : Fin 3) : ContDiff ℝ 2 (fun y : Vec3R ↦ (witnessVec y k : ℂ)) := by
    fin_cases k <;> refine Complex.ofRealCLM.contDiff.comp ?_
    · exact (hp 1).sin
    · exact hχ.neg.mul (hp 2).sin
    · exact ((hp 1).cos.neg.add ((hp 0).add contDiff_const)).sub (hχ.mul (hp 2).cos)
  fin_cases a <;> fin_cases b <;> simp only [witnessL, TauCeti.pauli_apply, Matrix.of_apply]
  exacts [(hv 2).contDiffAt, ((hv 0).sub ((hv 1).mul contDiff_const)).contDiffAt,
    ((hv 0).add ((hv 1).mul contDiff_const)).contDiffAt, (hv 2).neg.contDiffAt]

private lemma witnessL_det_ne_zero {q : Vec3R} (hq : witnessVec q ≠ 0) : (witnessL q).det ≠ 0 := by
  rw [witnessL, TauCeti.det_pauli]
  refine neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt ?_))
  have hpos : 0 < vec3Norm (witnessVec q) ^ 2 := sq_pos_iff.mpr (vec3Norm_pos hq).ne'
  rw [vec3Norm_sq] at hpos
  simpa [dotProduct, Fin.sum_univ_three, sq] using hpos

private lemma matCoordDeriv_witnessL_12 (q : Vec3R) :
    matCoordDeriv 1 witnessL q = TauCeti.pauli ![Real.cos (q 1), 0, Real.sin (q 1)] ∧
    matCoordDeriv 2 witnessL q = TauCeti.pauli
      ![0, -((4 - q 0 ^ 2) / 3) * Real.cos (q 2), ((4 - q 0 ^ 2) / 3) * Real.sin (q 2)] := by
  let χ : ℝ := (4 - q 0 ^ 2) / 3
  have hsin a : HasDerivAt (fun t : ℝ ↦ Real.sin (a + t)) (Real.cos a) 0 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (a + 0)).comp 0 ((hasDerivAt_id 0).const_add a)
  have hcos a : HasDerivAt (fun t : ℝ ↦ Real.cos (a + t)) (-Real.sin a) 0 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_cos (a + 0)).comp 0 ((hasDerivAt_id 0).const_add a)
  have hCD (i : Fin 3) (v : Vec3R)
      (hv : ∀ k : Fin 3, HasDerivAt (fun t : ℝ ↦ witnessVec (q + t • stdBasis i) k) (v k) 0) :
      matCoordDeriv i witnessL q = TauCeti.pauli v := by
    ext a b; rw [matCoordDeriv_apply]
    have hc (k : Fin 3) : HasDerivAt
        (fun t : ℝ ↦ (witnessVec (q + t • stdBasis i) k : ℂ)) (v k : ℂ) 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hv k)
    refine coordDeriv_eq_of_hasDerivAt_line
      ((witnessL_contDiff q a b).differentiableAt (by norm_num)) i ?_
    fin_cases a <;> fin_cases b <;> simp only [witnessL, TauCeti.pauli_apply, Matrix.of_apply]
    · exact hc 2
    · exact ((hc 0).sub ((hc 1).mul_const Complex.I)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    · exact ((hc 0).add ((hc 1).mul_const Complex.I)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    · exact (hc 2).neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  let ev {f g : ℝ → ℝ} (h : ∀ t, f t = g t) : f =ᶠ[𝓝 0] g := Eventually.of_forall h
  refine ⟨hCD 1 _ fun k ↦ ?_, hCD 2 _ fun k ↦ ?_⟩
  · fin_cases k
    · exact (hsin (q 1)).congr_of_eventuallyEq (ev fun _ ↦ by simp [witnessVec, stdBasis_apply])
    · simpa [witnessVec, stdBasis_apply] using hasDerivAt_const 0 (witnessVec q 1)
    · exact (((hcos (q 1)).neg.add_const (q 0 +
        2)).sub_const (χ * Real.cos (q 2))).congr_of_eventuallyEq
          (ev fun _ ↦ by simp [witnessVec, stdBasis_apply, χ]) |>.congr_deriv (by simp)
  · fin_cases k
    · simpa [witnessVec, stdBasis_apply] using hasDerivAt_const 0 (witnessVec q 0)
    · exact ((hsin (q 2)).const_mul (-χ)).congr_of_eventuallyEq
        (ev fun _ ↦ by simp [witnessVec, stdBasis_apply, χ])
    · exact (((hcos (q 2)).const_mul χ).const_sub (-Real.cos (q 1) + (q 0 +
        2))).congr_of_eventuallyEq
          (ev fun _ ↦ by simp [witnessVec, stdBasis_apply, χ]) |>.congr_deriv (by dsimp [χ]; ring)

private lemma witnessNorm_cont (X₀ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ vec3Norm (witnessVec ![X₀, p.1, p.2])) := by
  have hd i : Continuous (fun p : ℝ × ℝ ↦ witnessVec ![X₀, p.1, p.2] i) := by
    fin_cases i <;> dsimp [witnessVec] <;> fun_prop
  exact (((hd 0).pow 2).add ((hd 1).pow 2) |>.add ((hd 2).pow 2)).sqrt

private lemma witnessCurv_cont {X₀ : ℝ} (hne : ∀ kx k : ℝ, witnessVec ![X₀, kx, k] ≠ 0)
    (n : Fin 2) : ContinuousOn (fun p : ℝ × ℝ ↦ (bandOperatorCurvature (witnessEig X₀ p.1 p.2)
      (witnessEigVec X₀ p.1 p.2) (matCoordDeriv 1 witnessL ![X₀, p.1, p.2])
      (matCoordDeriv 2 witnessL ![X₀, p.1, p.2]) n).re)
      (Set.uIcc (-Real.pi) Real.pi ×ˢ Set.uIcc (-Real.pi) Real.pi) := by
  have hnum : Continuous (fun p : ℝ × ℝ ↦ (if n = 0 then (-1 : ℝ) else 1) *
      (witnessVec ![X₀, p.1, p.2] ⬝ᵥ (![Real.cos p.1, 0, Real.sin p.1] ⨯₃
        ![0, -((4 - X₀ ^ 2) / 3) * Real.cos p.2, ((4 - X₀ ^ 2) / 3) * Real.sin p.2]))) := by
    dsimp [witnessVec, dotProduct, cross_apply, Fin.sum_univ_three]; fun_prop
  refine (hnum.div (continuous_const.mul ((witnessNorm_cont X₀).pow 3)) fun p ↦ (mul_pos two_pos
    (pow_pos (vec3Norm_pos (hne p.1 p.2)) 3)).ne').continuousOn.congr fun p _ ↦ ?_
  rw [(matCoordDeriv_witnessL_12 ![X₀, p.1, p.2]).1, (matCoordDeriv_witnessL_12 _).2]
  exact bandOperatorCurvature_pauli_eq (hne p.1 p.2)
    (pauliEigVec_ortho (hne p.1 p.2)) (pauliEigVec_eig (hne p.1 p.2)) n

private lemma witnessL_box_ok {X₀ X₁ k₀ k₁ : ℝ} (hX : X₀ ≤ X₁) (hk : k₀ ≤ k₁)
    (hdet : ∀ X ∈ Set.Icc X₀ X₁, ∀ kx : ℝ, ∀ k ∈ Set.Icc k₀ k₁, witnessVec ![X, kx, k] ≠ 0) :
    ∀ p ∈ (Set.uIcc X₀ X₁ ×ˢ Set.uIcc (-Real.pi) Real.pi) ×ˢ Set.uIcc k₀ k₁,
      (∀ a b, ContDiffAt ℝ 2 (fun q ↦ witnessL q a b) ![p.1.1, p.1.2, p.2]) ∧
      (witnessL ![p.1.1, p.1.2, p.2]).IsHermitian ∧ (witnessL ![p.1.1, p.1.2, p.2]).det ≠ 0 :=
  fun p hp ↦ ⟨witnessL_contDiff _, TauCeti.isHermitian_pauli _, witnessL_det_ne_zero
    (hdet p.1.1 (Set.uIcc_of_le hX ▸ hp.1.1) p.1.2 p.2 (Set.uIcc_of_le hk ▸ hp.2))⟩

private lemma witness_hgap : ∃ X ∈ Set.Ioo (-1 : ℝ) 1, (witnessL ![X, 0, 0]).det = 0 := by
  have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have := Real.sqrt_nonneg 13
  have hw0 : witnessVec ![(-3 + Real.sqrt 13) / 2, 0, 0] = 0 := by
    ext i; fin_cases i
    · simp [witnessVec]
    · simp [witnessVec]
    · dsimp [witnessVec]; simp only [Real.cos_zero]; ring_nf; linarith [hsq13]
  exact ⟨(-3 + Real.sqrt 13) / 2, ⟨by nlinarith, by nlinarith⟩,
    by rw [witnessL, hw0, TauCeti.det_pauli]; simp [dotProduct]⟩

private lemma witness_sin_k_eq {X kx k : ℝ} (hv : witnessVec ![X, kx, k] = 0)
    (hχ : (4 - X ^ 2) / 3 ≠ 0) : Real.cos k ^ 2 = 1 := by
  have hsk : Real.sin k = 0 := (mul_eq_zero.mp (by simpa [witnessVec] using congrFun hv 1)).elim
    (fun h ↦ absurd (by linarith) hχ) id
  nlinarith [Real.sin_sq_add_cos_sq k]

private lemma witness_h1 :
    ∀ p ∈ (Set.uIcc (-2 : ℝ) (-1) ×ˢ Set.uIcc (-Real.pi) Real.pi) ×ˢ
        Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
      (∀ a b, ContDiffAt ℝ 2 (fun q ↦ witnessL q a b) ![p.1.1, p.1.2, p.2]) ∧
      (witnessL ![p.1.1, p.1.2, p.2]).IsHermitian ∧ (witnessL ![p.1.1, p.1.2, p.2]).det ≠ 0 :=
  witnessL_box_ok (by norm_num : (-2 : ℝ) ≤ -1) (by linarith [Real.pi_pos])
    fun X hX kx k hk hv ↦ by
      have h0 := congrFun hv 0; have h2v := congrFun hv 2; dsimp [witnessVec] at h0 h2v
      have hcx : Real.cos kx ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq kx, h0]
      by_cases hχ : (4 - X ^ 2) / 3 = 0
      · have hXm2 : X = -2 := by nlinarith [hX.1, hX.2]
        subst hXm2; norm_num at h2v; nlinarith [hcx]
      · have hck : Real.cos k = 1 := by
          nlinarith [witness_sin_k_eq hv hχ, Real.cos_nonneg_of_mem_Icc hk]
        rw [hck] at h2v; nlinarith [hcx, show Real.cos kx ≤ 0 by nlinarith [hX.1, hX.2],
          show -1 < Real.cos kx by nlinarith [sq_nonneg (2 * X + 3)]]

private lemma witness_h2 :
    ∀ p ∈ (Set.uIcc (1 : ℝ) 2 ×ˢ Set.uIcc (-Real.pi) Real.pi) ×ˢ
        Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
      (∀ a b, ContDiffAt ℝ 2 (fun q ↦ witnessL q a b) ![p.1.1, p.1.2, p.2]) ∧
      (witnessL ![p.1.1, p.1.2, p.2]).IsHermitian ∧ (witnessL ![p.1.1, p.1.2, p.2]).det ≠ 0 :=
  witnessL_box_ok (by norm_num : (1 : ℝ) ≤ 2) (by linarith [Real.pi_pos])
    fun X hX kx k _ hv ↦ by
      have h2v := congrFun hv 2; dsimp [witnessVec] at h2v
      have hub := (mul_le_of_le_one_right (by nlinarith [hX.1, hX.2]) (Real.cos_le_one k)).trans
        (by nlinarith [hX.1, hX.2] : (4 - X ^ 2) / 3 ≤ 1)
      linarith [Real.cos_le_one kx, hX.1, hub]

private lemma witness_h34 {X kx k : ℝ} (hX : X ∈ Set.Icc (-1 : ℝ) 1) (hcos : Real.cos k ≤ 0) :
    witnessVec ![X, kx, k] ≠ 0 := fun hv ↦ by
  have h2v := congrFun hv 2; dsimp [witnessVec] at h2v
  have hck : Real.cos k = -1 := by
    nlinarith [witness_sin_k_eq hv (by nlinarith [hX.1, hX.2])]
  rw [hck] at h2v; nlinarith [Real.cos_le_one kx, hX.1, hX.2]

private lemma witness_h3 :
    ∀ p ∈ (Set.uIcc (-1 : ℝ) 1 ×ˢ Set.uIcc (-Real.pi) Real.pi) ×ˢ
        Set.uIcc (-Real.pi) (-(Real.pi / 2)),
      (∀ a b, ContDiffAt ℝ 2 (fun q ↦ witnessL q a b) ![p.1.1, p.1.2, p.2]) ∧
      (witnessL ![p.1.1, p.1.2, p.2]).IsHermitian ∧ (witnessL ![p.1.1, p.1.2, p.2]).det ≠ 0 :=
  witnessL_box_ok (by norm_num : (-1 : ℝ) ≤ 1) (by linarith [Real.pi_pos])
    fun _ hX _ k hk ↦ witness_h34 hX (by
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hk.2])
        (by linarith [hk.1, Real.pi_pos]))

private lemma witness_h4 :
    ∀ p ∈ (Set.uIcc (-1 : ℝ) 1 ×ˢ Set.uIcc (-Real.pi) Real.pi) ×ˢ
        Set.uIcc (Real.pi / 2) Real.pi,
      (∀ a b, ContDiffAt ℝ 2 (fun q ↦ witnessL q a b) ![p.1.1, p.1.2, p.2]) ∧
      (witnessL ![p.1.1, p.1.2, p.2]).IsHermitian ∧ (witnessL ![p.1.1, p.1.2, p.2]).det ≠ 0 :=
  witnessL_box_ok (by norm_num : (-1 : ℝ) ≤ 1) (by linarith [Real.pi_pos])
    fun _ hX _ k hk ↦ witness_h34 hX
      (Real.cos_nonpos_of_pi_div_two_le_of_le hk.1 (by linarith [hk.2, Real.pi_pos]))

private lemma witness_hcore :
    ∀ p ∈ (Set.uIcc (-1 : ℝ) 1 ×ˢ Set.uIcc (-Real.pi) Real.pi) ×ˢ
        Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
      (∀ a b, ContDiffAt ℝ 1 (fun q ↦ witnessL q a b) ![p.1.1, p.1.2, p.2]) ∧
      (witnessL ![p.1.1, p.1.2, p.2]).IsHermitian := fun _ _ ↦
  ⟨fun a b ↦ (witnessL_contDiff _ a b).of_le (by norm_num), TauCeti.isHermitian_pauli _⟩

private lemma witness_hkx_wall :
    ∀ c ∈ ({-Real.pi, Real.pi} : Set ℝ), ∀ X ∈ Set.uIcc (-1 : ℝ) 1,
      ∀ k ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2), (witnessL ![X, c, k]).det ≠ 0 :=
  fun c hc X hX k hk ↦ witnessL_det_ne_zero fun hv ↦ by
    have hX' := Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ hX
    have h2v := congrFun hv 2; dsimp [witnessVec] at h2v
    have hK : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have hck_nn : 0 ≤ Real.cos k := Real.cos_nonneg_of_mem_Icc (Set.uIcc_of_le hK ▸ hk)
    have hck : Real.cos k = 1 := by
      nlinarith [witness_sin_k_eq hv (by nlinarith [hX'.1, hX'.2]), hck_nn]
    rw [show Real.cos c = -1 by rcases hc with rfl | rfl <;> simp, hck] at h2v
    nlinarith [hX'.1, hX'.2]

private lemma witness_hper_kx (q : Vec3R) :
    witnessL (q + ![0, Real.pi - -Real.pi, 0]) = witnessL q := by
  have h2pi : Real.pi - -Real.pi = 2 * Real.pi := by ring
  exact congrArg TauCeti.pauli (by ext i; fin_cases i <;>
    [simp [witnessVec, h2pi, Real.sin_add_two_pi]; simp [witnessVec];
     simp [witnessVec, h2pi, Real.cos_add_two_pi]])

private lemma witness_hper_k (q : Vec3R) :
    witnessL (q + ![0, 0, Real.pi - -Real.pi]) = witnessL q := by
  have h2pi : Real.pi - -Real.pi = 2 * Real.pi := by ring
  exact congrArg TauCeti.pauli (by ext i; fin_cases i <;>
    [simp [witnessVec]; simp [witnessVec, h2pi, Real.sin_add_two_pi];
     simp [witnessVec, h2pi, Real.cos_add_two_pi]])

private lemma witness_hX_deriv_k :
    ∀ c ∈ ({-2, 2} : Set ℝ), ∀ kx ∈ Set.uIcc (-Real.pi) Real.pi,
      ∀ k ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2), matCoordDeriv 2 witnessL ![c, kx, k] = 0 :=
  fun c hc kx _ k _ ↦ by
    have hvec : ![0, -((4 - ![c, kx, k] 0 ^ 2) / 3) * Real.cos (![c, kx, k] 2),
        ((4 - ![c, kx, k] 0 ^ 2) / 3) * Real.sin (![c, kx, k] 2)] = 0 := by
      ext i; rcases hc with rfl | rfl <;> fin_cases i <;> norm_num
    rw [(matCoordDeriv_witnessL_12 ![c, kx, k]).2, hvec, map_zero]

private lemma witness_hne_neg (kx k : ℝ) : witnessVec ![-1, kx, k] ≠ 0 := fun h ↦ by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  dsimp [witnessVec] at h0 h1 h2; norm_num at h1 h2
  have hcx : Real.cos kx ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq kx, h0]
  have hck : Real.cos k ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq k, h1]
  rw [show Real.cos k = 1 - Real.cos kx by linarith [h2]] at hck
  nlinarith [hcx, show Real.cos kx = 1 / 2 by ring_nf at hck; linarith [hcx]]

private lemma witness_hne_pos (kx k : ℝ) : witnessVec ![1, kx, k] ≠ 0 := fun h ↦ by
  have h2 := congrFun h 2; dsimp [witnessVec] at h2; norm_num at h2
  linarith [Real.cos_le_one kx, Real.cos_le_one k]

private lemma witness_hdist {X₀ : ℝ} (hne : ∀ kx k, witnessVec ![X₀, kx, k] ≠ 0)
    (p : ℝ × ℝ) (_ : p ∈ Set.uIcc (-Real.pi) Real.pi ×ˢ Set.uIcc (-Real.pi) Real.pi)
    (m n : Fin 2) (hmn : m ≠ n) : witnessEig X₀ p.1 p.2 m ≠ witnessEig X₀ p.1 p.2 n := by
  have hp := vec3Norm_pos (hne p.1 p.2)
  fin_cases m <;> fin_cases n
  · exact absurd rfl hmn
  · dsimp [witnessEig]; linarith
  · dsimp [witnessEig]; linarith
  · exact absurd rfl hmn

private lemma witness_hcont (X₀ : ℝ) (n : Fin 2) :
    ContinuousOn (fun p : ℝ × ℝ ↦ witnessEig X₀ p.1 p.2 n)
      (Set.uIcc (-Real.pi) Real.pi ×ˢ Set.uIcc (-Real.pi) Real.pi) := by
  fin_cases n <;>
    [exact (witnessNorm_cont X₀).neg.continuousOn; exact (witnessNorm_cont X₀).continuousOn]

private lemma witness_hsame (n : Fin 2) :
    witnessEig (-1) (-Real.pi) (-Real.pi) n < 0 ↔ witnessEig 1 (-Real.pi) (-Real.pi) n < 0 := by
  have := vec3Norm_pos (witness_hne_neg (-Real.pi) (-Real.pi))
  have := vec3Norm_pos (witness_hne_pos (-Real.pi) (-Real.pi))
  fin_cases n <;> dsimp [witnessEig] <;> constructor <;> intro _ <;> linarith

/-- Concrete non-degenerate $N = 2$ joint-hypothesis instance satisfying all hypotheses of
`spectralAsymmetry_eq_nuBar_diff` and `interfaceModeCount_eq_chern_diff` together with an
interior gap closing inside $(-1, 1)$. -/
theorem volovikBulkEdge_nondegenerate :
    ∃ (L : Vec3R → Matrix (Fin 2) (Fin 2) ℂ) (eigA' eigA : ℝ → ℝ → Fin 2 → ℝ)
      (vA' vA : ℝ → ℝ → Fin 2 → Fin 2 → ℂ),
      (-2 : ℝ) < -1 ∧ (-1 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ -Real.pi < Real.pi ∧
      -Real.pi < -(Real.pi / 2) ∧ -(Real.pi / 2) < 0 ∧ (0 : ℝ) < Real.pi / 2 ∧
      Real.pi / 2 < Real.pi ∧ (∃ X ∈ Set.Ioo (-1 : ℝ) 1, (L ![X, 0, 0]).det = 0) ∧
      (spectralAsymmetrySlab L (-2) 2 (-Real.pi) Real.pi (Real.pi / 2) -
          spectralAsymmetrySlab L (-2) 2 (-Real.pi) Real.pi (-(Real.pi / 2)) =
        (∑ n : Fin 2, if eigA' (-Real.pi) (-Real.pi) n < 0 then operatorBandChern
          L eigA' vA' (-1) (-Real.pi) Real.pi (-Real.pi) Real.pi n else 0) -
        (∑ n : Fin 2, if eigA (-Real.pi) (-Real.pi) n < 0 then operatorBandChern
          L eigA vA 1 (-Real.pi) Real.pi (-Real.pi) Real.pi n else 0)) ∧
      (spectralAsymmetrySlab L (-2) 2 (-Real.pi) Real.pi (Real.pi / 2) -
          spectralAsymmetrySlab L (-2) 2 (-Real.pi) Real.pi (-(Real.pi / 2)) =
        ∑ n : Fin 2, if eigA' (-Real.pi) (-Real.pi) n < 0 then operatorBandChern
          L eigA' vA' (-1) (-Real.pi) Real.pi (-Real.pi) Real.pi n -
          operatorBandChern L eigA vA 1 (-Real.pi) Real.pi (-Real.pi) Real.pi n else 0) := by
  have hpi := Real.pi_pos
  refine ⟨witnessL, witnessEig (-1), witnessEig 1, witnessEigVec (-1), witnessEigVec 1,
    by norm_num, by norm_num, by norm_num, by linarith [hpi], by linarith [hpi],
    by linarith [hpi], by linarith [hpi], by linarith [hpi], witness_hgap, ?_, ?_⟩
  · exact spectralAsymmetry_eq_nuBar_diff witnessL (-2) (-1) 1 2 (-Real.pi) Real.pi (-Real.pi)
      (Real.pi / 2) Real.pi (witnessEig (-1)) (witnessEig 1) (witnessEigVec (-1)) (witnessEigVec 1)
      witness_h1 witness_h2 witness_h3 witness_h4 witness_hcore witness_hkx_wall
      (fun _ _ _ _ ↦ Eventually.of_forall witness_hper_kx)
      (fun _ _ _ _ ↦ Eventually.of_forall witness_hper_kx)
      (fun _ _ _ _ ↦ Eventually.of_forall witness_hper_k) witness_hX_deriv_k
      (fun p _ ↦ pauliEigVec_ortho (witness_hne_neg p.1 p.2))
      (fun p _ ↦ pauliEigVec_eig (witness_hne_neg p.1 p.2))
      (witness_hdist witness_hne_neg) (witness_hcont (-1)) (witnessCurv_cont witness_hne_neg)
      (fun p _ ↦ pauliEigVec_ortho (witness_hne_pos p.1 p.2))
      (fun p _ ↦ pauliEigVec_eig (witness_hne_pos p.1 p.2))
      (witness_hdist witness_hne_pos) (witness_hcont 1) (witnessCurv_cont witness_hne_pos)
  · exact interfaceModeCount_eq_chern_diff witnessL (-2) (-1) 1 2 (-Real.pi) Real.pi (-Real.pi)
      (Real.pi / 2) Real.pi (witnessEig (-1)) (witnessEig 1) (witnessEigVec (-1)) (witnessEigVec 1)
      witness_h1 witness_h2 witness_h3 witness_h4 witness_hcore witness_hkx_wall
      (fun _ _ _ _ ↦ Eventually.of_forall witness_hper_kx)
      (fun _ _ _ _ ↦ Eventually.of_forall witness_hper_kx)
      (fun _ _ _ _ ↦ Eventually.of_forall witness_hper_k) witness_hX_deriv_k
      (fun p _ ↦ pauliEigVec_ortho (witness_hne_neg p.1 p.2))
      (fun p _ ↦ pauliEigVec_eig (witness_hne_neg p.1 p.2))
      (witness_hdist witness_hne_neg) (witness_hcont (-1)) (witnessCurv_cont witness_hne_neg)
      (fun p _ ↦ pauliEigVec_ortho (witness_hne_pos p.1 p.2))
      (fun p _ ↦ pauliEigVec_eig (witness_hne_pos p.1 p.2))
      (witness_hdist witness_hne_pos) (witness_hcont 1) (witnessCurv_cont witness_hne_pos)
      witness_hsame

end Papers.arxiv_2202_08643
