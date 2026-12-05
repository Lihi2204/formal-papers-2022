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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2202_08643.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Shared Coordinate Calculus, Hermitian Inner Product, and Orthonormal Frame Lemmas

Shared calculus rules for `coordDeriv` and `matCoordDeriv`, Hermitian inner-product linearity,
matrix orthogonality, and 3D orthonormal tangent-frame algebra used across the formalization of
S. A. R. Horsley, *Tutorial: Topology, waves, and the refractive index* (`arXiv:2202.08643v1`),
under standard Lean axioms.

## Source correspondence

Supports differential-geometric, characteristic-class, and wave-operator proofs across
`topology-book.tex` (`arXiv:2202.08643v1`).
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Electromagnetism Filter Matrix MeasureTheory Topology
open scoped ContDiff Matrix

/-! ### Coordinate Partial Derivatives on `Fin d → ℝ` -/

/-- Compute `coordDeriv i f x` from a directional `HasDerivAt` along the $i$-th coordinate axis. -/
lemma coordDeriv_eq_of_hasDerivAt_line {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (Fin d → ℝ) → E} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin d) {v : E}
    (hv : HasDerivAt (fun t : ℝ ↦ f (x + t • stdBasis i)) v 0) :
    coordDeriv i f x = v := by
  rw [coordDeriv_apply]
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • stdBasis i) (stdBasis i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (stdBasis i)).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • stdBasis i) := by
    simpa using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt 0 hline).unique hv

lemma coordDeriv_congr_nhds {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin d) {f g : (Fin d → ℝ) → E} {x : Fin d → ℝ} (h : f =ᶠ[𝓝 x] g) :
    coordDeriv i f x = coordDeriv i g x := by
  simp only [coordDeriv_apply, h.fderiv_eq]

lemma coordDeriv_const {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin d) (c : E) (x : Fin d → ℝ) : coordDeriv i (fun _ ↦ c) x = 0 := by
  simp [coordDeriv_apply]

lemma coordDeriv_comp_proj {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j k : Fin d) {g : ℝ → E} {g' : E} (x : Fin d → ℝ) (hg : HasDerivAt g g' (x k)) :
    coordDeriv j (fun y : Fin d → ℝ ↦ g (y k)) x = if k = j then g' else 0 := by
  rw [coordDeriv_apply]
  let L : (Fin d → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k
  have hc : (g ∘ L) = fun y ↦ g (y k) := rfl
  rw [← hc, (hg.hasFDerivAt.comp x L.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  change (stdBasis j k) • g' = _
  rw [stdBasis_apply]; split_ifs <;> simp

lemma coordDeriv_pi_apply {d m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (i : Fin d) {v : (Fin d → ℝ) → Fin m → 𝕜} {x : Fin d → ℝ}
    (hv : DifferentiableAt ℝ v x) (k : Fin m) :
    coordDeriv i (fun y ↦ v y k) x = coordDeriv i v x k := by
  rw [coordDeriv_apply, coordDeriv_apply]
  have hpi : v = fun y a ↦ v y a := rfl
  conv_rhs => rw [hpi, fderiv_pi fun a ↦ (differentiableAt_pi.mp hv) a]
  rfl

lemma coordDeriv_add {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin d) {f g : (Fin d → ℝ) → E} {x : Fin d → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    coordDeriv i (fun y ↦ f y + g y) x = coordDeriv i f x + coordDeriv i g x := by
  rw [coordDeriv_apply, coordDeriv_apply, coordDeriv_apply]
  change fderiv ℝ (f + g) x (stdBasis i) = _
  rw [fderiv_add hf hg, add_apply]

lemma coordDeriv_sub {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin d) {f g : (Fin d → ℝ) → E} {x : Fin d → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    coordDeriv i (fun y ↦ f y - g y) x = coordDeriv i f x - coordDeriv i g x := by
  rw [coordDeriv_apply, coordDeriv_apply, coordDeriv_apply]
  change fderiv ℝ (f - g) x (stdBasis i) = _
  rw [fderiv_sub hf hg, sub_apply]

lemma coordDeriv_neg {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin d) (f : (Fin d → ℝ) → E) (x : Fin d → ℝ) :
    coordDeriv i (fun y ↦ -f y) x = -coordDeriv i f x := by
  rw [coordDeriv_apply, coordDeriv_apply]
  change fderiv ℝ (-f) x (stdBasis i) = _
  rw [fderiv_neg, neg_apply]

lemma coordDeriv_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin d) {c : (Fin d → ℝ) → ℝ} {f : (Fin d → ℝ) → E} {x : Fin d → ℝ}
    (hc : DifferentiableAt ℝ c x) (hf : DifferentiableAt ℝ f x) :
    coordDeriv i (fun y ↦ c y • f y) x = coordDeriv i c x • f x + c x • coordDeriv i f x := by
  rw [coordDeriv_apply, coordDeriv_apply, coordDeriv_apply]
  change fderiv ℝ (c • f) x (stdBasis i) = _
  rw [fderiv_smul hc hf, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  exact add_comm _ _

lemma coordDeriv_const_smul_C {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (i : Fin d) (a : ℂ) {f : (Fin d → ℝ) → E}
    {x : Fin d → ℝ} (hf : DifferentiableAt ℝ f x) :
    coordDeriv i (fun y ↦ a • f y) x = a • coordDeriv i f x := by
  have hfun : (fun y ↦ a • f y) = a • f := rfl
  rw [coordDeriv_apply, hfun, (hf.hasFDerivAt.const_smul a).fderiv, smul_apply, ← coordDeriv_apply]

lemma coordDeriv_mul_real {d : ℕ} (i : Fin d) {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordDeriv i (fun y ↦ f y * g y) x = coordDeriv i f x * g x + f x * coordDeriv i g x := by
  simpa [smul_eq_mul] using coordDeriv_smul i hf hg

lemma coordDeriv_const_mul {d : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] (i : Fin d) (c : 𝕜) {f : (Fin d → ℝ) → 𝕜} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    coordDeriv i (fun y ↦ c * f y) x = c * coordDeriv i f x := by
  have hfun : (fun y ↦ c * f y) = c • f := rfl
  rw [coordDeriv_apply, hfun, (hf.hasFDerivAt.const_smul c).fderiv, smul_apply, smul_eq_mul,
    ← coordDeriv_apply]

lemma coordDeriv_mul_complex {d : ℕ} (i : Fin d) {f g : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordDeriv i (fun y ↦ f y * g y) x = coordDeriv i f x * g x + f x * coordDeriv i g x := by
  rw [coordDeriv_apply, coordDeriv_apply, coordDeriv_apply]
  change fderiv ℝ (f * g) x (stdBasis i) = _
  rw [fderiv_mul hf hg, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

lemma coordDeriv_finset_sum {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (i : Fin d) {f : ι → (Fin d → ℝ) → E} {x : Fin d → ℝ}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    coordDeriv i (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, coordDeriv i (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coordDeriv_apply]
  | @insert a s ha ih =>
    have hs : ∀ k ∈ s, DifferentiableAt ℝ (f k) x := fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    simp_rw [Finset.sum_insert ha]
    rw [coordDeriv_add i (hf a (Finset.mem_insert_self a s)) (DifferentiableAt.fun_sum hs), ih hs]

lemma coordDeriv_star {d : ℕ} (i : Fin d) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    coordDeriv i (fun y ↦ starRingEnd ℂ (f y)) x = starRingEnd ℂ (coordDeriv i f x) := by
  rw [coordDeriv_apply, coordDeriv_apply]
  change fderiv ℝ (fun y ↦ star (f y)) x (stdBasis i) = star (fderiv ℝ f x (stdBasis i))
  rw [fderiv_star]; rfl

lemma differentiableAt_ofReal {d : ℕ} {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) : DifferentiableAt ℝ (fun y ↦ (f y : ℂ)) x :=
  (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).differentiableAt

lemma coordDeriv_ofReal {d : ℕ} (i : Fin d) {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    coordDeriv i (fun y ↦ (f y : ℂ)) x = Complex.ofReal (coordDeriv i f x) := by
  have hc : (Complex.ofRealCLM ∘ f) = fun y ↦ (f y : ℂ) := rfl
  have hcomp := Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt
  rw [coordDeriv_apply, ← hc, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, ← coordDeriv_apply]

lemma coordDeriv_realToComplexVec {d : ℕ} (i : Fin d) {v : (Fin d → ℝ) → Vec3R}
    {x : Fin d → ℝ} (hv : DifferentiableAt ℝ v x) :
    coordDeriv i (fun y ↦ realToComplexVec (v y)) x =
      realToComplexVec (coordDeriv i v x) := by
  have hv' := differentiableAt_pi.mp hv
  have hvc : DifferentiableAt ℝ (fun y ↦ realToComplexVec (v y)) x :=
    differentiableAt_pi.mpr fun k ↦ differentiableAt_ofReal (hv' k)
  ext k
  rw [← coordDeriv_pi_apply i hvc k, realToComplexVec_apply, ← coordDeriv_pi_apply i hv k]
  exact coordDeriv_ofReal i (hv' k)

lemma coordDeriv_sin {d : ℕ} (j : Fin d) {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    coordDeriv j (fun y ↦ Real.sin (f y)) x = Real.cos (f x) * coordDeriv j f x := by
  have hc : (Real.sin ∘ f) = fun y ↦ Real.sin (f y) := rfl
  have h := ((Real.hasDerivAt_sin (f x)).comp_hasFDerivAt x hf.hasFDerivAt).fderiv
  rw [coordDeriv_apply, coordDeriv_apply, ← hc, h]; simp [smul_eq_mul]

lemma coordDeriv_cos {d : ℕ} (j : Fin d) {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    coordDeriv j (fun y ↦ Real.cos (f y)) x = -Real.sin (f x) * coordDeriv j f x := by
  have hc : (Real.cos ∘ f) = fun y ↦ Real.cos (f y) := rfl
  have h := ((Real.hasDerivAt_cos (f x)).comp_hasFDerivAt x hf.hasFDerivAt).fderiv
  rw [coordDeriv_apply, coordDeriv_apply, ← hc, h]; simp [smul_eq_mul]

lemma differentiableAt_coordDeriv_of_contDiffAt {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (i : Fin d) {f : (Fin d → ℝ) → E}
    {x : Fin d → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (coordDeriv i f) x := by
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [coordDeriv_def]
  exact ((ContinuousLinearMap.apply ℝ E (stdBasis i)).differentiableAt).comp x hdf

lemma coordDeriv_comm {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i j : Fin d) {f : (Fin d → ℝ) → E} {x : Fin d → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    coordDeriv i (coordDeriv j f) x = coordDeriv j (coordDeriv i f) x := by
  simp only [coordDeriv_def, coordDeriv_apply]
  exact TauCeti.fderiv_fderiv_apply_comm hf (by simp) (stdBasis j) (stdBasis i)

lemma coordDeriv_dotProduct3 {d : ℕ} (i : Fin d) {u v : (Fin d → ℝ) → Vec3R}
    {x : Fin d → ℝ} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    coordDeriv i (fun y ↦ u y ⬝ᵥ v y) x =
      coordDeriv i u x ⬝ᵥ v x + u x ⬝ᵥ coordDeriv i v x := by
  have hu' := differentiableAt_pi.mp hu
  have hv' := differentiableAt_pi.mp hv
  simp only [dotProduct]
  rw [coordDeriv_finset_sum Finset.univ i (f := fun k y ↦ u y k * v y k)
      (fun k _ ↦ (hu' k).mul (hv' k)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coordDeriv_mul_real i (hu' k) (hv' k), coordDeriv_pi_apply i hu k,
    coordDeriv_pi_apply i hv k]

lemma coordDeriv_crossProduct {d : ℕ} (i : Fin d) {u v : (Fin d → ℝ) → Vec3R}
    {x : Fin d → ℝ} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    coordDeriv i (fun y ↦ u y ⨯₃ v y) x =
      coordDeriv i u x ⨯₃ v x + u x ⨯₃ coordDeriv i v x := by
  have hu' := differentiableAt_pi.mp hu
  have hv' := differentiableAt_pi.mp hv
  have hm (a b : Fin 3) : DifferentiableAt ℝ (fun y ↦ u y a * v y b) x := (hu' a).mul (hv' b)
  have hcross : DifferentiableAt ℝ (fun y ↦ u y ⨯₃ v y) x :=
    differentiableAt_pi.mpr fun k ↦ by
      fin_cases k
      · exact (hm 1 2).sub (hm 2 1)
      · exact (hm 2 0).sub (hm 0 2)
      · exact (hm 0 1).sub (hm 1 0)
  have hdet (a b : Fin 3) :
      coordDeriv i (fun y ↦ u y a * v y b - u y b * v y a) x =
        (coordDeriv i u x a * v x b - coordDeriv i u x b * v x a) +
          (u x a * coordDeriv i v x b - u x b * coordDeriv i v x a) := by
    rw [coordDeriv_sub i (hm a b) (hm b a), coordDeriv_mul_real i (hu' a) (hv' b),
      coordDeriv_mul_real i (hu' b) (hv' a), coordDeriv_pi_apply i hu a,
      coordDeriv_pi_apply i hu b, coordDeriv_pi_apply i hv a, coordDeriv_pi_apply i hv b]
    ring
  ext k; rw [← coordDeriv_pi_apply i hcross k, Pi.add_apply]
  fin_cases k
  · simpa [cross_apply] using hdet 1 2
  · simpa [cross_apply] using hdet 2 0
  · simpa [cross_apply] using hdet 0 1

/-! ### Matrix Coordinate Derivatives and Hermitian Inner-Product Identities -/

lemma matCoordDeriv_const {d m n : ℕ} (i : Fin d) (C : Matrix (Fin m) (Fin n) ℂ)
    (x : Fin d → ℝ) : matCoordDeriv i (fun _ ↦ C) x = 0 := by
  ext a b; simp [matCoordDeriv_apply, coordDeriv_apply]

lemma matCoordDeriv_congr_nhds {d m n : ℕ} (i : Fin d)
    {M N : (Fin d → ℝ) → Matrix (Fin m) (Fin n) ℂ} {x : Fin d → ℝ}
    (h : M =ᶠ[𝓝 x] N) : matCoordDeriv i M x = matCoordDeriv i N x := by
  ext a b; rw [matCoordDeriv_apply, matCoordDeriv_apply]
  exact coordDeriv_congr_nhds i (h.mono fun y hy ↦ congr_fun (congr_fun hy a) b)

lemma matCoordDeriv_add {d m n : ℕ} (i : Fin d)
    {M N : (Fin d → ℝ) → Matrix (Fin m) (Fin n) ℂ} {x : Fin d → ℝ}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y ↦ M y a b) x)
    (hN : ∀ a b, DifferentiableAt ℝ (fun y ↦ N y a b) x) :
    matCoordDeriv i (fun y ↦ M y + N y) x = matCoordDeriv i M x + matCoordDeriv i N x := by
  ext a b; simp only [matCoordDeriv_apply, Matrix.add_apply]
  exact coordDeriv_add i (hM a b) (hN a b)

lemma matCoordDeriv_finset_sum {d m n : ℕ} {ι : Type*} (s : Finset ι) (i : Fin d)
    {M : ι → (Fin d → ℝ) → Matrix (Fin m) (Fin n) ℂ} {x : Fin d → ℝ}
    (hM : ∀ k ∈ s, ∀ a b, DifferentiableAt ℝ (fun y ↦ M k y a b) x) :
    matCoordDeriv i (fun y ↦ ∑ k ∈ s, M k y) x = ∑ k ∈ s, matCoordDeriv i (M k) x := by
  ext a b; simp only [matCoordDeriv_apply, Matrix.sum_apply]
  exact coordDeriv_finset_sum s i fun k hk ↦ hM k hk a b

lemma matCoordDeriv_smul {d m n : ℕ} (i : Fin d) (c : ℂ)
    {M : (Fin d → ℝ) → Matrix (Fin m) (Fin n) ℂ} {x : Fin d → ℝ}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y ↦ M y a b) x) :
    matCoordDeriv i (fun y ↦ c • M y) x = c • matCoordDeriv i M x := by
  ext a b; simp only [matCoordDeriv_apply, Matrix.smul_apply, smul_eq_mul]
  exact coordDeriv_const_mul i c (hM a b)

lemma matCoordDeriv_conjTranspose {d m n : ℕ} (i : Fin d)
    (M : (Fin d → ℝ) → Matrix (Fin m) (Fin n) ℂ) (x : Fin d → ℝ) :
    matCoordDeriv i (fun y ↦ (M y)ᴴ) x = (matCoordDeriv i M x)ᴴ := by
  ext a b; simp only [matCoordDeriv_apply, Matrix.conjTranspose_apply, star_def]
  exact coordDeriv_star i (fun y ↦ M y b a) x

lemma matCoordDeriv_mul {d l m n : ℕ} (i : Fin d)
    {M : (Fin d → ℝ) → Matrix (Fin l) (Fin m) ℂ}
    {N : (Fin d → ℝ) → Matrix (Fin m) (Fin n) ℂ} {x : Fin d → ℝ}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y ↦ M y a b) x)
    (hN : ∀ b c, DifferentiableAt ℝ (fun y ↦ N y b c) x) :
    matCoordDeriv i (fun y ↦ M y * N y) x =
      matCoordDeriv i M x * N x + M x * matCoordDeriv i N x := by
  ext a c; simp only [matCoordDeriv_apply, Matrix.mul_apply, Matrix.add_apply]
  rw [coordDeriv_finset_sum Finset.univ i fun k _ ↦ DifferentiableAt.fun_mul (hM a k) (hN k c),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ coordDeriv_mul_complex i (hM a k) (hN k c)

lemma matCoordDeriv_comm {d m n : ℕ} (i j : Fin d)
    {M : (Fin d → ℝ) → Matrix (Fin m) (Fin n) ℂ} {x : Fin d → ℝ}
    (hM : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ M y a b) x) :
    matCoordDeriv i (matCoordDeriv j M) x = matCoordDeriv j (matCoordDeriv i M) x := by
  ext a b; simp only [matCoordDeriv_apply]; exact coordDeriv_comm i j (hM a b)

lemma differentiableAt_matCoordDeriv_entry {d m n : ℕ} (j : Fin d)
    {M : (Fin d → ℝ) → Matrix (Fin m) (Fin n) ℂ} {x : Fin d → ℝ}
    (hM : ∀ a b, ContDiffAt ℝ 2 (fun y ↦ M y a b) x) (a : Fin m) (b : Fin n) :
    DifferentiableAt ℝ (fun y ↦ matCoordDeriv j M y a b) x := by
  have h : (fun y ↦ matCoordDeriv j M y a b) =
      fun y ↦ fderiv ℝ (fun z ↦ M z a b) y (stdBasis j) := by
    ext y; simp [matCoordDeriv_apply, coordDeriv_apply]
  rw [h]
  exact (ContinuousLinearMap.apply ℝ ℂ (stdBasis j)).differentiableAt.comp x
    (((hM a b).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

lemma coordDeriv_matrix_trace {d N : ℕ} (i : Fin d)
    {M : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y ↦ M y a b) x) :
    coordDeriv i (fun y ↦ (M y).trace) x = (matCoordDeriv i M x).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, matCoordDeriv_apply]
  exact coordDeriv_finset_sum Finset.univ i fun a _ ↦ hM a a

lemma hermitianInner_sum_right {n : ℕ} {ι : Type*} (s : Finset ι) (u : Fin n → ℂ)
    (c : ι → ℂ) (v : ι → Fin n → ℂ) :
    hermitianInner u (∑ a ∈ s, c a • v a) = ∑ a ∈ s, c a * hermitianInner u (v a) := by
  simp only [hermitianInner_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

lemma hermitianInner_sum_left {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (u : ι → Fin n → ℂ) (v : Fin n → ℂ) :
    hermitianInner (∑ a ∈ s, c a • u a) v =
      ∑ a ∈ s, starRingEnd ℂ (c a) * hermitianInner (u a) v := by
  simp only [hermitianInner_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
    map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

lemma hermitianInner_conj_symm {n : ℕ} (u v : Fin n → ℂ) :
    starRingEnd ℂ (hermitianInner u v) = hermitianInner v u := by
  simp only [hermitianInner_apply, map_sum, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply, mul_comm]

lemma hermitianInner_hermitian_mulVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) (u v : Fin n → ℂ) :
    hermitianInner u (M *ᵥ v) = hermitianInner (M *ᵥ u) v := by
  simp only [hermitianInner_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul,
    map_sum, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hkl : M l k = starRingEnd ℂ (M k l) := by
    have h := congr_fun (congr_fun hM.eq l) k
    simpa [Matrix.conjTranspose_apply] using h.symm
  rw [hkl]; ring

lemma orthonormal_basis_complete {N : ℕ} {b : Fin N → Fin N → ℂ}
    (hb : ∀ n m, hermitianInner (b n) (b m) = if n = m then 1 else 0) (w : Fin N → ℂ) :
    ∑ n : Fin N, hermitianInner (b n) w • b n = w := by
  let U : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun k n ↦ b n k
  have hU : Uᴴ * U = 1 := by
    ext n m; simpa [U, Matrix.mul_apply, hermitianInner_apply, Matrix.one_apply] using hb n m
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  ext k
  rw [← show ((U * Uᴴ) *ᵥ w) k = w k by rw [hU', Matrix.one_mulVec]]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hermitianInner_apply, Matrix.mulVec,
    dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, star_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only [U]; simp only [Matrix.of_apply]; ring

/-! ### 3D Orthonormal Tangent Frame Algebra and Interval Integrals -/

lemma intervalIntegrable_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t ↦ L (f t)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

lemma dot_eq_C {u v : Vec3R} {c : ℝ} (h : u ⬝ᵥ v = c) :
    (u 0 : ℂ) * v 0 + (u 1 : ℂ) * v 1 + (u 2 : ℂ) * v 2 = (c : ℂ) := by
  simp only [dotProduct, Fin.sum_univ_three] at h; exact_mod_cast h

lemma frame_cross_dot_self {u₁ u₂ : Vec3R}
    (h11 : u₁ ⬝ᵥ u₁ = 1) (h22 : u₂ ⬝ᵥ u₂ = 1) (h12 : u₁ ⬝ᵥ u₂ = 0) :
    (u₁ ⨯₃ u₂) ⬝ᵥ (u₁ ⨯₃ u₂) = 1 := by
  rw [cross_dot_cross, h11, h22, h12]; ring

lemma frame_orth_matrix_transpose_mul {u₁ u₂ : Vec3R}
    (h11 : u₁ ⬝ᵥ u₁ = 1) (h22 : u₂ ⬝ᵥ u₂ = 1) (h12 : u₁ ⬝ᵥ u₂ = 0) :
    let Q : Mat3R := Matrix.of ![u₁, u₂, u₁ ⨯₃ u₂]; Qᵀ * Q = 1 := by
  intro Q
  have hQ : Q * Qᵀ = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Q, Matrix.of_apply, Matrix.transpose_apply, Matrix.cons_val,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    · exact h11
    · exact h12
    · exact dot_self_cross u₁ u₂
    · exact (dotProduct_comm u₂ u₁).trans h12
    · exact h22
    · exact dot_cross_self u₁ u₂
    · exact (dotProduct_comm (u₁ ⨯₃ u₂) u₁).trans (dot_self_cross u₁ u₂)
    · exact (dotProduct_comm (u₁ ⨯₃ u₂) u₂).trans (dot_cross_self u₁ u₂)
    · exact frame_cross_dot_self h11 h22 h12
  exact (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 3))).mp hQ

lemma frame_vec_expand {u₁ u₂ : Vec3R}
    (h11 : u₁ ⬝ᵥ u₁ = 1) (h22 : u₂ ⬝ᵥ u₂ = 1) (h12 : u₁ ⬝ᵥ u₂ = 0) (v : Vec3R) :
    v = (u₁ ⬝ᵥ v) • u₁ + (u₂ ⬝ᵥ v) • u₂ + ((u₁ ⨯₃ u₂) ⬝ᵥ v) • (u₁ ⨯₃ u₂) := by
  let Q : Mat3R := Matrix.of ![u₁, u₂, u₁ ⨯₃ u₂]
  have hv : Qᵀ *ᵥ (Q *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, frame_orth_matrix_transpose_mul h11 h22 h12, Matrix.one_mulVec]
  ext k; rw [← congr_fun hv k]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Q, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma frame_dot_expand {u₁ u₂ : Vec3R}
    (h11 : u₁ ⬝ᵥ u₁ = 1) (h22 : u₂ ⬝ᵥ u₂ = 1) (h12 : u₁ ⬝ᵥ u₂ = 0) (v w : Vec3R) :
    v ⬝ᵥ w = (u₁ ⬝ᵥ v) * (u₁ ⬝ᵥ w) + (u₂ ⬝ᵥ v) * (u₂ ⬝ᵥ w) +
      ((u₁ ⨯₃ u₂) ⬝ᵥ v) * ((u₁ ⨯₃ u₂) ⬝ᵥ w) := by
  conv_lhs => rw [frame_vec_expand h11 h22 h12 v]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]

lemma frame_cross_n_e1 {u₁ u₂ : Vec3R} (h11 : u₁ ⬝ᵥ u₁ = 1) (h12 : u₁ ⬝ᵥ u₂ = 0) :
    (u₁ ⨯₃ u₂) ⨯₃ u₁ = u₂ := by
  ext k; simp only [dotProduct, Fin.sum_univ_three] at h11 h12
  fin_cases k <;> simp only [cross_apply, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  · linear_combination u₂ 0 * h11 - u₁ 0 * h12
  · linear_combination u₂ 1 * h11 - u₁ 1 * h12
  · linear_combination u₂ 2 * h11 - u₁ 2 * h12

lemma frame_cross_n_e2 {u₁ u₂ : Vec3R} (h22 : u₂ ⬝ᵥ u₂ = 1) (h12 : u₁ ⬝ᵥ u₂ = 0) :
    (u₁ ⨯₃ u₂) ⨯₃ u₂ = -u₁ := by
  ext k; simp only [dotProduct, Fin.sum_univ_three] at h22 h12
  fin_cases k <;> simp only [cross_apply, Pi.neg_apply, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  · linear_combination -u₁ 0 * h22 + u₂ 0 * h12
  · linear_combination -u₁ 1 * h22 + u₂ 1 * h12
  · linear_combination -u₁ 2 * h22 + u₂ 2 * h12

end Papers.arxiv_2202_08643
