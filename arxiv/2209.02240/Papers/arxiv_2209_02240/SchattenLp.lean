module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Gao, Nengkun Yu, "Sample optimal
   tomography of quantum Markov chains", arXiv:2209.02240, https://arxiv.org/abs/2209.02240,
   DOI: https://doi.org/10.1109/TIT.2025.3584694. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_02240.PetzContinuity

import TauCeti.Analysis.Convex.Majorization
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten

/-!
# Schatten-`p` Inequalities, Bhatia Theorem X.1.6, and Lemma 3.5

Formalizes the Schatten-`p` matrix inequalities (`1 ≤ p ≤ ∞`) used in Section 3 of Li Gao and
Nengkun Yu, *Sample optimal tomography of quantum Markov chains* (`arXiv:2209.02240`):

* Basic algebraic properties of `schattenNorm` (`schattenNorm_neg`, `schattenNorm_smul`,
  `schattenNorm_sum_le`, `schattenNorm_mul_le_left`, `schattenNorm_mul_le_right`,
  `schattenNorm_conj_unitary`, `schattenNorm_le_schattenNorm_one`).
* Singular-value squaring identities (`singularValues_conjTranspose_mul_self`,
  `schattenNorm_sq_eq_conjTranspose_mul`, `schattenNorm_sq_eq_mul_conjTranspose`,
  `schattenNorm_mul_conjTranspose_eq_conjTranspose_mul`).
* **Schatten Cauchy–Schwarz** (`schattenNorm_mul_le_two_mul`): `‖A B‖_p ≤ ‖A‖_{2p} ‖B‖_{2p}` for
  all `1 ≤ p ≤ ∞`, proved via Ky Fan sums, AM–GM, and weak majorization.
* **Bhatia Theorem X.1.6** (`bhatia_X_1_6`): `‖P - Q‖_{2p}² ≤ ‖P² - Q²‖_p` for positive
  semidefinite matrices `P, Q` and all `1 ≤ p ≤ ∞`.
* **Lemma 3.5** (`lemma:4to2`, `main.tex` L697–708):
  `‖|X| - |Y|‖_{2p}² ≤ ‖Xᴴ X - Yᴴ Y‖_p ≤ 2 ‖X - Y‖_{2p}` for `‖X‖_{2p}, ‖Y‖_{2p} ≤ 1`, and its
  symmetric counterpart `schattenNorm_mul_conjTranspose_sub_le` for `X Xᴴ - Y Yᴴ`.
-/

public section

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder ENNReal Kronecker MatrixOrder InnerProductSpace

namespace Papers.arxiv_2209_02240

/-- `Matrix.toEuclideanLin` preserves matrix multiplication. -/
theorem toEuclideanLin_mul {m n r : Type*} [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    (A : Matrix m n ℂ) (B : Matrix n r ℂ) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B := by
  ext x i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

section SchattenMachinery

variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]

/-- For `1 ≤ p`, we also have `1 ≤ 2 * p`. -/
theorem one_le_two_mul_of_one_le {p : ℝ≥0∞} (hp : 1 ≤ p) : 1 ≤ 2 * p := by
  calc (1 : ℝ≥0∞) = 1 * 1 := (one_mul 1).symm
    _ ≤ 2 * p := mul_le_mul' (by norm_num) hp

local instance instFactOneLeTwoMul {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] : Fact (1 ≤ 2 * p) :=
  ⟨one_le_two_mul_of_one_le hp.out⟩

/-- Negation invariance of the Schatten `p`-norm. -/
theorem schattenNorm_neg [DecidableEq n] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : Matrix m n ℂ) : schattenNorm p (-A) = schattenNorm p A := by
  rw [schattenNorm_eq_schatten, schattenNorm_eq_schatten, map_neg]
  exact map_neg_eq_map _ _

/-- Scalar homogeneity of the Schatten `p`-norm. -/
theorem schattenNorm_smul [DecidableEq n] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℂ) (A : Matrix m n ℂ) : schattenNorm p (c • A) = ‖c‖ * schattenNorm p A := by
  rw [schattenNorm_eq_schatten, schattenNorm_eq_schatten, map_smul]
  exact map_smul_eq_mul _ _ _

/-- Finite-sum triangle inequality for the Schatten `p`-norm. -/
theorem schattenNorm_sum_le [DecidableEq n] {ι : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (s : Finset ι) (f : ι → Matrix m n ℂ) :
    schattenNorm p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, schattenNorm p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, schattenNorm_zero]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := schattenNorm_add_le p (f a) (∑ i ∈ t, f i)
    linarith

/-- Left multiplication by an operator of norm `≤ c` scales Schatten `p`-norm by at most `c`. -/
theorem schattenNorm_mul_le_left [DecidableEq n] [DecidableEq r]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (C : Matrix m n ℂ) (A : Matrix n r ℂ) {c : ℝ}
    (hC : ∀ y : EuclideanSpace ℂ n, ‖Matrix.toEuclideanLin C y‖ ≤ c * ‖y‖) :
    schattenNorm p (C * A) ≤ c * schattenNorm p A := by
  rw [schattenNorm_eq_schatten, schattenNorm_eq_schatten, toEuclideanLin_mul]
  exact TauCeti.UnitarilyInvariantSeminorm.schatten_comp_le_left p _ _ hC

/-- Right multiplication by an operator of norm `≤ c` scales Schatten `p`-norm by at most `c`. -/
theorem schattenNorm_mul_le_right [DecidableEq n] [DecidableEq r]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix m n ℂ) (C : Matrix n r ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hC : ∀ x : EuclideanSpace ℂ r, ‖Matrix.toEuclideanLin C x‖ ≤ c * ‖x‖) :
    schattenNorm p (A * C) ≤ c * schattenNorm p A := by
  rw [schattenNorm_eq_schatten, schattenNorm_eq_schatten, toEuclideanLin_mul]
  exact TauCeti.UnitarilyInvariantSeminorm.schatten_comp_le_right p _ _ hc hC

/-- Orthogonal projections (`Pᴴ = P`, `P² = P`) have operator norm `≤ 1`. -/
theorem norm_toEuclideanLin_proj_le [DecidableEq n] {P : Matrix n n ℂ}
    (hPh : Pᴴ = P) (hPid : P * P = P) (x : EuclideanSpace ℂ n) :
    ‖Matrix.toEuclideanLin P x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  have h1 : ‖Matrix.toEuclideanLin P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hcomp : Matrix.toEuclideanLin Pᴴ (Matrix.toEuclideanLin P x) =
        Matrix.toEuclideanLin (Pᴴ * P) x :=
      (congrArg (fun f => f x) (toEuclideanLin_mul Pᴴ P)).symm
    have hinner : ((‖Matrix.toEuclideanLin P x‖ ^ 2 : ℝ) : ℂ) =
        ⟪x, Matrix.toEuclideanLin P x⟫_ℂ := by
      calc ((‖Matrix.toEuclideanLin P x‖ ^ 2 : ℝ) : ℂ)
          = ⟪Matrix.toEuclideanLin P x, Matrix.toEuclideanLin P x⟫_ℂ := by
            rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl
        _ = ⟪x, Matrix.toEuclideanLin Pᴴ (Matrix.toEuclideanLin P x)⟫_ℂ := by
            rw [← LinearMap.adjoint_inner_right, adjoint_toEuclideanLin]
        _ = ⟪x, Matrix.toEuclideanLin (Pᴴ * P) x⟫_ℂ := by rw [hcomp]
        _ = ⟪x, Matrix.toEuclideanLin P x⟫_ℂ := by rw [hPh, hPid]
    have hre : ‖Matrix.toEuclideanLin P x‖ ^ 2 = (⟪x, Matrix.toEuclideanLin P x⟫_ℂ).re := by
      have h := congrArg Complex.re hinner
      rw [Complex.ofReal_re] at h
      exact h
    have hcs : (⟪x, Matrix.toEuclideanLin P x⟫_ℂ).re ≤ ‖x‖ * ‖Matrix.toEuclideanLin P x‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    nlinarith [norm_nonneg x, norm_nonneg (Matrix.toEuclideanLin P x)]
  nlinarith [norm_nonneg x, norm_nonneg (Matrix.toEuclideanLin P x)]

/-- Isometries (`Vᴴ * V = 1`) preserve Euclidean norm. -/
theorem norm_toEuclideanLin_isometry [DecidableEq n]
    {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) (x : EuclideanSpace ℂ n) :
    ‖Matrix.toEuclideanLin V x‖ = ‖x‖ := by
  classical
  have hcomp : Matrix.toEuclideanLin Vᴴ (Matrix.toEuclideanLin V x) =
      Matrix.toEuclideanLin (Vᴴ * V) x :=
    (congrArg (fun f => f x) (toEuclideanLin_mul Vᴴ V)).symm
  have h1x : Matrix.toEuclideanLin (1 : Matrix n n ℂ) x = x := by
    ext i
    simp [Matrix.toEuclideanLin]
  have hsq : ((‖Matrix.toEuclideanLin V x‖ ^ 2 : ℝ) : ℂ) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    calc ((‖Matrix.toEuclideanLin V x‖ ^ 2 : ℝ) : ℂ)
        = ⟪Matrix.toEuclideanLin V x, Matrix.toEuclideanLin V x⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl
      _ = ⟪x, Matrix.toEuclideanLin (Vᴴ * V) x⟫_ℂ := by
          rw [← LinearMap.adjoint_inner_right, adjoint_toEuclideanLin, hcomp]
      _ = ⟪x, x⟫_ℂ := by rw [hV, h1x]
      _ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl
  have hsq' : ‖Matrix.toEuclideanLin V x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast hsq
  nlinarith [norm_nonneg (Matrix.toEuclideanLin V x), norm_nonneg x]

/-- Unitary conjugation preserves every Schatten `p`-norm. -/
theorem schattenNorm_conj_unitary [DecidableEq n] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    schattenNorm p (U * A * Uᴴ) = schattenNorm p A := by
  have hUh : Uᴴ ∈ unitaryGroup n ℂ := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hU
  have hle : ∀ {V : Matrix n n ℂ}, V ∈ unitaryGroup n ℂ → ∀ M : Matrix n n ℂ,
      schattenNorm p (V * M * Vᴴ) ≤ schattenNorm p M := by
    intro V hV M
    have hV1 : Vᴴ * V = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
    have hVh1 : Vᴴᴴ * Vᴴ = 1 := by
      rw [conjTranspose_conjTranspose]
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
    calc schattenNorm p (V * M * Vᴴ)
        ≤ 1 * schattenNorm p (V * M) :=
          schattenNorm_mul_le_right p (V * M) Vᴴ zero_le_one fun x => by
            rw [one_mul, norm_toEuclideanLin_isometry hVh1]
      _ = schattenNorm p (V * M) := one_mul _
      _ ≤ 1 * schattenNorm p M :=
          schattenNorm_mul_le_left p V M fun y => by
            rw [one_mul, norm_toEuclideanLin_isometry hV1]
      _ = schattenNorm p M := one_mul _
  refine le_antisymm (hle hU A) ?_
  have hback := hle hUh (U * A * Uᴴ)
  have hU1 : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have heq : Uᴴ * (U * A * Uᴴ) * Uᴴᴴ = A := by
    rw [conjTranspose_conjTranspose]
    calc Uᴴ * (U * A * Uᴴ) * U
        = (Uᴴ * U) * A * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
  rwa [heq] at hback

/-- Monotonicity of Schatten norms: `‖A‖_p ≤ ‖A‖₁` for every `1 ≤ p ≤ ∞`. -/
theorem schattenNorm_le_schattenNorm_one [DecidableEq n]
    (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (A : Matrix m n ℂ) :
    schattenNorm p A ≤ schattenNorm 1 A := by
  let T := Matrix.toEuclideanLin A
  let N := Module.finrank ℂ (EuclideanSpace ℂ n)
  rw [schattenNorm_eq_schatten, schattenNorm_eq_schatten,
    TauCeti.UnitarilyInvariantSeminorm.schatten_apply,
    TauCeti.UnitarilyInvariantSeminorm.schatten_apply]
  have h1 : ‖WithLp.toLp 1 (fun i : Fin N => T.singularValues i)‖ =
      ∑ i : Fin N, T.singularValues i := by
    rw [PiLp.norm_eq_sum (by norm_num)]
    simp only [Real.norm_eq_abs, ENNReal.toReal_one, Real.rpow_one, div_one]
    exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (LinearMap.singularValues_nonneg T i)
  rw [h1]
  by_cases htop : p = ∞
  · subst htop
    rw [PiLp.norm_eq_ciSup]
    have hcongr : (⨆ i : Fin N, ‖(WithLp.toLp ⊤ (fun i : Fin N => T.singularValues i)) i‖) =
        ⨆ i : Fin N, T.singularValues i := by
      congr 1
      funext i
      exact (Real.norm_eq_abs _).trans (abs_of_nonneg (LinearMap.singularValues_nonneg T i))
    rw [hcongr]
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · have : IsEmpty (Fin N) := ⟨fun i => by have := i.2; omega⟩
      simp
    · have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
      exact ciSup_le fun i =>
        Finset.single_le_sum (f := fun j : Fin N => T.singularValues j)
          (fun j _ => LinearMap.singularValues_nonneg T j) (Finset.mem_univ i)
  · have hp_ge1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp1.out
    have hp_pos : 0 < p.toReal := by linarith
    rw [PiLp.norm_eq_sum hp_pos]
    have hcongr : (∑ i : Fin N, ‖(WithLp.toLp p (fun i : Fin N => T.singularValues i)) i‖ ^
        p.toReal) = ∑ i : Fin N, T.singularValues i ^ p.toReal :=
      Finset.sum_congr rfl fun i _ => by
        rw [Real.norm_eq_abs]
        exact congrArg (· ^ p.toReal) (abs_of_nonneg (LinearMap.singularValues_nonneg T i))
    rw [hcongr]
    set S := ∑ i : Fin N, T.singularValues i
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => LinearMap.singularValues_nonneg T i
    rcases eq_or_lt_of_le hS0 with hSzero | hSpos
    · have hall0 : ∀ i : Fin N, T.singularValues i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (f := fun j : Fin N => T.singularValues j)
          fun j _ => LinearMap.singularValues_nonneg T j).mp
          hSzero.symm i (Finset.mem_univ i)
      simp [hall0, Real.zero_rpow hp_pos.ne', Real.zero_rpow (inv_pos.mpr hp_pos).ne', ← hSzero]
    · have hsum_le : ∑ i : Fin N, T.singularValues i ^ p.toReal ≤ S ^ p.toReal := by
        have hdiv : ∑ i : Fin N, (T.singularValues i / S) ^ p.toReal ≤ 1 := by
          calc ∑ i : Fin N, (T.singularValues i / S) ^ p.toReal
              ≤ ∑ i : Fin N, (T.singularValues i / S) := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hnn : 0 ≤ T.singularValues i / S :=
                  div_nonneg (LinearMap.singularValues_nonneg T i) hS0
                have hle1 : T.singularValues i / S ≤ 1 := by
                  rw [div_le_one hSpos]
                  exact Finset.single_le_sum (f := fun j : Fin N => T.singularValues j)
                    (fun j _ => LinearMap.singularValues_nonneg T j) (Finset.mem_univ i)
                rcases eq_or_lt_of_le hnn with h0 | hpos
                · rw [← h0, Real.zero_rpow hp_pos.ne']
                · simpa [Real.rpow_one] using
                    Real.rpow_le_rpow_of_exponent_ge hpos hle1 hp_ge1
            _ = (∑ i : Fin N, T.singularValues i) / S := (Finset.sum_div ..).symm
            _ = 1 := div_self hSpos.ne'
        have hmul := mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hS0 p.toReal)
        rw [one_mul, Finset.sum_mul] at hmul
        refine le_trans ?_ hmul
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Real.div_rpow (LinearMap.singularValues_nonneg T i) hS0,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hSpos p.toReal).ne']
      calc (∑ i : Fin N, T.singularValues i ^ p.toReal) ^ (1 / p.toReal)
          ≤ (S ^ p.toReal) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun i _ =>
              Real.rpow_nonneg (LinearMap.singularValues_nonneg T i) _) hsum_le
              (one_div_nonneg.mpr hp_pos.le)
        _ = S := by
            rw [← Real.rpow_mul hS0, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- `ℓ_p` norm of entrywise squares equals the square of the `ℓ_{2p}` norm for nonnegative
vectors. -/
private theorem piLp_norm_sq {k : ℕ} (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)]
    (s : Fin k → ℝ) (hs : ∀ i, 0 ≤ s i) :
    ‖WithLp.toLp p (fun i => s i ^ 2)‖ = ‖WithLp.toLp (2 * p) s‖ ^ 2 := by
  by_cases htop : p = ∞
  · subst htop
    have h2top : (2 : ℝ≥0∞) * ∞ = ∞ := ENNReal.mul_top (by norm_num)
    rw [h2top, PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    simp only [Real.norm_eq_abs, abs_sq]
    have habs : ∀ i, |s i| = s i := fun i => abs_of_nonneg (hs i)
    simp_rw [habs]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
      have hsup1 : (⨆ i : Fin k, s i) = s j₀ :=
        le_antisymm (ciSup_le fun i => hj₀ i (Finset.mem_univ i))
          (le_ciSup (Set.finite_range s).bddAbove j₀)
      have hsup2 : (⨆ i : Fin k, s i ^ 2) = s j₀ ^ 2 := by
        refine le_antisymm (ciSup_le fun i => ?_)
          (le_ciSup (f := fun i : Fin k => s i ^ 2) (Set.finite_range _).bddAbove j₀)
        exact pow_le_pow_left₀ (hs i) (hj₀ i (Finset.mem_univ i)) 2
      rw [hsup1, hsup2]
  · have hp_pos : 0 < p.toReal := by
      have h1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp1.out
      linarith
    have h2p_real : (2 * p).toReal = 2 * p.toReal := by
      rw [ENNReal.toReal_mul]
      norm_num
    have h2p_pos : 0 < (2 * p).toReal := by rw [h2p_real]; positivity
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum h2p_pos]
    simp only [Real.norm_eq_abs, abs_sq]
    have habs : ∀ i, |s i| = s i := fun i => abs_of_nonneg (hs i)
    simp_rw [habs]
    have hpow : ∀ i : Fin k, (s i ^ 2) ^ p.toReal = s i ^ (2 * p).toReal := fun i => by
      rw [h2p_real, ← Real.rpow_natCast (s i) 2, ← Real.rpow_mul (hs i)]
      norm_num
    simp_rw [hpow]
    have hsum_nn : 0 ≤ ∑ i : Fin k, s i ^ (2 * p).toReal :=
      Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs i) _
    rw [← Real.rpow_natCast ((∑ i : Fin k, s i ^ (2 * p).toReal) ^ (1 / (2 * p).toReal)) 2,
      ← Real.rpow_mul hsum_nn, h2p_real, Nat.cast_ofNat]
    congr 1
    field_simp [hp_pos.ne']

/-- For any `A : Matrix m n ℂ`, the singular values of `Aᴴ * A` are the squares of the singular
values of `A`. -/
theorem singularValues_conjTranspose_mul_self [DecidableEq n]
    (A : Matrix m n ℂ) (i : ℕ) :
    (Matrix.toEuclideanLin (Aᴴ * A)).singularValues i =
      (Matrix.toEuclideanLin A).singularValues i ^ 2 := by
  classical
  let T : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ m := Matrix.toEuclideanLin A
  have hS : Matrix.toEuclideanLin (Aᴴ * A) = LinearMap.adjoint T ∘ₗ T := by
    rw [toEuclideanLin_mul, adjoint_toEuclideanLin]
  rw [hS]
  let S : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n := LinearMap.adjoint T ∘ₗ T
  have hSym : S.IsSymmetric := T.isSymmetric_adjoint_comp_self
  let N := Module.finrank ℂ (EuclideanSpace ℂ n)
  let e : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ n) := hSym.eigenvectorBasis rfl
  let μ : Fin N → ℝ := hSym.eigenvalues rfl
  have hμ_anti : Antitone μ := hSym.eigenvalues_antitone rfl
  have hμ_nn : ∀ k : Fin N, 0 ≤ μ k := fun k => by
    have hev : S (e k) = (μ k : ℂ) • e k := hSym.apply_eigenvectorBasis rfl k
    have h1 : (⟪e k, S (e k)⟫_ℂ).re = μ k := by
      rw [hev, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), e.orthonormal.1 k]
      simp
    have h2 : (⟪e k, S (e k)⟫_ℂ).re = ‖T (e k)‖ ^ 2 := by
      have : ⟪e k, S (e k)⟫_ℂ = ⟪T (e k), T (e k)⟫_ℂ := by
        simp only [S, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      rw [this]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (T (e k))
    rw [← h1, h2]
    exact sq_nonneg _
  by_cases hi : i < N
  · let k : Fin N := ⟨i, hi⟩
    have hTsq : T.singularValues k ^ 2 = μ k :=
      LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis T e hμ_anti
        (fun j => hSym.apply_eigenvectorBasis rfl j) k
    have hSsq : S.singularValues k ^ 2 = μ k ^ 2 := by
      have hμ2_anti : Antitone (fun j : Fin N => μ j ^ 2) := fun a b hab =>
        pow_le_pow_left₀ (hμ_nn b) (hμ_anti hab) 2
      have hSeig : ∀ j : Fin N, (LinearMap.adjoint S ∘ₗ S) (e j) =
          ((μ j ^ 2 : ℝ) : ℂ) • e j := fun j => by
        rw [LinearMap.comp_apply, hSym.adjoint_eq]
        have hev : S (e j) = (μ j : ℂ) • e j := hSym.apply_eigenvectorBasis rfl j
        rw [hev, map_smul, hev, smul_smul]
        congr 1
        push_cast
        rw [sq]
      exact LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis S e hμ2_anti hSeig k
    have hSeq : S.singularValues k = μ k := by
      nlinarith [LinearMap.singularValues_nonneg S k, hμ_nn k]
    exact hSeq.trans hTsq.symm
  · have hiN : N ≤ i := not_lt.mp hi
    have hT0 : T.singularValues i = 0 := by
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
      exact (LinearMap.finrank_range_le T).trans hiN
    have hS0 : S.singularValues i = 0 := by
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
      exact (LinearMap.finrank_range_le S).trans hiN
    rw [hT0, hS0, zero_pow two_ne_zero]

/-- Squaring the Schatten `2p`-norm gives the Schatten `p`-norm of `Aᴴ * A`. -/
theorem schattenNorm_sq_eq_conjTranspose_mul [DecidableEq n]
    (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (A : Matrix m n ℂ) :
    schattenNorm (2 * p) A ^ 2 = schattenNorm p (Aᴴ * A) := by
  classical
  rw [schattenNorm_eq_schatten, schattenNorm_eq_schatten,
    TauCeti.UnitarilyInvariantSeminorm.schatten_apply,
    TauCeti.UnitarilyInvariantSeminorm.schatten_apply,
    ← piLp_norm_sq p (fun i : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)) =>
      (Matrix.toEuclideanLin A).singularValues i)
      (fun i => LinearMap.singularValues_nonneg _ _)]
  congr 2
  funext i
  exact (singularValues_conjTranspose_mul_self A i).symm

/-- Squaring the Schatten `2p`-norm also gives the Schatten `p`-norm of `A * Aᴴ`. -/
theorem schattenNorm_sq_eq_mul_conjTranspose [DecidableEq m] [DecidableEq n]
    (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (A : Matrix m n ℂ) :
    schattenNorm (2 * p) A ^ 2 = schattenNorm p (A * Aᴴ) := by
  have h := schattenNorm_sq_eq_conjTranspose_mul p Aᴴ
  rw [conjTranspose_conjTranspose, schattenNorm_conjTranspose] at h
  exact h

/-- `‖A * Aᴴ‖_p = ‖Aᴴ * A‖_p` for all rectangular matrices `A` and all `1 ≤ p ≤ ∞`. -/
theorem schattenNorm_mul_conjTranspose_eq_conjTranspose_mul [DecidableEq m] [DecidableEq n]
    (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (A : Matrix m n ℂ) :
    schattenNorm p (A * Aᴴ) = schattenNorm p (Aᴴ * A) := by
  let _ : Fact (1 ≤ 2 * p) := ⟨one_le_two_mul_of_one_le hp1.out⟩
  rw [← schattenNorm_sq_eq_mul_conjTranspose p A, schattenNorm_sq_eq_conjTranspose_mul p A]

/-- Padding a singular value vector of `A` to any larger `Fin N` preserves its `ℓ_p` norm. -/
theorem schattenNorm_eq_piLp_of_le [DecidableEq n]
    (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (A : Matrix m n ℂ) {N : ℕ}
    (hN : Module.finrank ℂ (EuclideanSpace ℂ n) ≤ N) :
    schattenNorm p A =
      ‖WithLp.toLp p (fun i : Fin N => (Matrix.toEuclideanLin A).singularValues i)‖ := by
  let M := Module.finrank ℂ (EuclideanSpace ℂ n)
  let T := Matrix.toEuclideanLin A
  have hzero : ∀ i : Fin N, M ≤ (i : ℕ) → T.singularValues i = 0 := fun i hi => by
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
    exact (LinearMap.finrank_range_le T).trans hi
  rw [schattenNorm_eq_schatten, TauCeti.UnitarilyInvariantSeminorm.schatten_apply]
  by_cases htop : p = ∞
  · subst htop
    rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    have hcongr1 : (⨆ i : Fin M, ‖(WithLp.toLp ⊤ (fun i : Fin M => T.singularValues i)) i‖) =
        ⨆ i : Fin M, T.singularValues i := by
      congr 1; funext i
      exact (Real.norm_eq_abs _).trans (abs_of_nonneg (LinearMap.singularValues_nonneg T i))
    have hcongr2 : (⨆ i : Fin N, ‖(WithLp.toLp ⊤ (fun i : Fin N => T.singularValues i)) i‖) =
        ⨆ i : Fin N, T.singularValues i := by
      congr 1; funext i
      exact (Real.norm_eq_abs _).trans (abs_of_nonneg (LinearMap.singularValues_nonneg T i))
    rw [hcongr1, hcongr2]
    rcases Nat.eq_zero_or_pos M with hM0 | hMpos
    · have h0 : ∀ i : ℕ, T.singularValues i = 0 := fun i => by
        rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
        exact (LinearMap.finrank_range_le T).trans (by omega)
      simp [h0]
    · have : Nonempty (Fin M) := ⟨⟨0, hMpos⟩⟩
      have : Nonempty (Fin N) := ⟨⟨0, lt_of_lt_of_le hMpos hN⟩⟩
      refine le_antisymm ?_ ?_
      · exact ciSup_le fun i =>
          le_ciSup_of_le (Set.finite_range _).bddAbove (Fin.castLE hN i) le_rfl
      · refine ciSup_le fun i => ?_
        by_cases hi : (i : ℕ) < M
        · exact le_ciSup_of_le (Set.finite_range _).bddAbove ⟨i.1, hi⟩ le_rfl
        · rw [hzero i (not_lt.mp hi)]
          exact le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, hMpos⟩
            (LinearMap.singularValues_nonneg T 0)
  · have hp_pos : 0 < p.toReal := by
      have h1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp1.out
      linarith
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
    congr 1
    have hcongr1 : (∑ i : Fin M, ‖(WithLp.toLp p (fun i : Fin M => T.singularValues i)) i‖ ^
        p.toReal) = ∑ i : Fin M, T.singularValues i ^ p.toReal :=
      Finset.sum_congr rfl fun i _ => by
        rw [Real.norm_eq_abs]
        exact congrArg (· ^ p.toReal) (abs_of_nonneg (LinearMap.singularValues_nonneg T i))
    have hcongr2 : (∑ i : Fin N, ‖(WithLp.toLp p (fun i : Fin N => T.singularValues i)) i‖ ^
        p.toReal) = ∑ i : Fin N, T.singularValues i ^ p.toReal :=
      Finset.sum_congr rfl fun i _ => by
        rw [Real.norm_eq_abs]
        exact congrArg (· ^ p.toReal) (abs_of_nonneg (LinearMap.singularValues_nonneg T i))
    rw [hcongr1, hcongr2]
    have hsplit : ∑ i : Fin N, T.singularValues i ^ p.toReal =
        ∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < M),
          T.singularValues i ^ p.toReal := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      rw [hzero i hi, Real.zero_rpow hp_pos.ne']
    rw [hsplit]
    refine Finset.sum_nbij (fun i : Fin M => Fin.castLE hN i)
      (fun i _ => by simp [i.2])
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.1, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
      (fun _ _ => rfl)

/-- **Schatten Cauchy–Schwarz inequality** (`1 ≤ p ≤ ∞`):
`‖A * B‖_p ≤ ‖A‖_{2p} * ‖B‖_{2p}` for arbitrary complex matrices `A : Matrix m n ℂ` and
`B : Matrix n r ℂ`. -/
theorem schattenNorm_mul_le_two_mul [DecidableEq n] [DecidableEq r]
    (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (A : Matrix m n ℂ) (B : Matrix n r ℂ) :
    schattenNorm p (A * B) ≤ schattenNorm (2 * p) A * schattenNorm (2 * p) B := by
  classical
  by_cases hA0 : A = 0
  · subst hA0
    rw [Matrix.zero_mul, schattenNorm_zero, schattenNorm_zero, zero_mul]
  by_cases hB0 : B = 0
  · subst hB0
    rw [Matrix.mul_zero, schattenNorm_zero, schattenNorm_zero, mul_zero]
  have ha_pos : 0 < schattenNorm (2 * p) A := by
    refine lt_of_le_of_ne (schattenNorm_nonneg (2 * p) A) ?_
    intro h0
    rw [schattenNorm_eq_schatten, eq_comm,
      TauCeti.UnitarilyInvariantSeminorm.schatten_apply_eq_zero_iff] at h0
    exact hA0 ((Matrix.toEuclideanLin.map_eq_zero_iff).mp h0)
  have hb_pos : 0 < schattenNorm (2 * p) B := by
    refine lt_of_le_of_ne (schattenNorm_nonneg (2 * p) B) ?_
    intro h0
    rw [schattenNorm_eq_schatten, eq_comm,
      TauCeti.UnitarilyInvariantSeminorm.schatten_apply_eq_zero_iff] at h0
    exact hB0 ((Matrix.toEuclideanLin.map_eq_zero_iff).mp h0)
  set t : ℝ := schattenNorm (2 * p) B / schattenNorm (2 * p) A
  have ht_pos : 0 < t := div_pos hb_pos ha_pos
  let N := max (Module.finrank ℂ (EuclideanSpace ℂ m))
    (max (Module.finrank ℂ (EuclideanSpace ℂ n)) (Module.finrank ℂ (EuclideanSpace ℂ r)))
  let z : Fin N → ℝ := fun i => (Matrix.toEuclideanLin (A * B)).singularValues i
  let yA : Fin N → ℝ := fun i => (Matrix.toEuclideanLin A).singularValues i ^ 2
  let yB : Fin N → ℝ := fun i => (Matrix.toEuclideanLin B).singularValues i ^ 2
  let y : Fin N → ℝ := fun i => (t / 2) * yA i + (t⁻¹ / 2) * yB i
  have hpref : ∀ k : ℕ, TauCeti.prefixSum k z ≤ TauCeti.prefixSum k y := by
    intro k
    let k' := min k (min (Module.finrank ℂ (EuclideanSpace ℂ m))
      (Module.finrank ℂ (EuclideanSpace ℂ r)))
    have hAB_pref : TauCeti.prefixSum k z = (Matrix.toEuclideanLin (A * B)).kyFanSum k' := by
      rw [TauCeti.prefixSum_eq_sum_range, LinearMap.kyFanSum_def]
      have hk'_le : k' ≤ min k N := le_min (min_le_left _ _)
        ((min_le_right _ _).trans ((min_le_left _ _).trans (le_max_left _ _)))
      symm
      refine Finset.sum_subset (Finset.range_mono hk'_le) fun i hi hi' => ?_
      simp only [Finset.mem_range, not_lt] at hi hi'
      have hge : min (Module.finrank ℂ (EuclideanSpace ℂ m))
          (Module.finrank ℂ (EuclideanSpace ℂ r)) ≤ i := by omega
      by_cases hm : Module.finrank ℂ (EuclideanSpace ℂ m) ≤ i
      · exact LinearMap.singularValues_of_finrank_le_right _ hm
      · have hr : Module.finrank ℂ (EuclideanSpace ℂ r) ≤ i := by omega
        rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
        exact (LinearMap.finrank_range_le _).trans hr
    have hk'm : k' ≤ Module.finrank ℂ (EuclideanSpace ℂ m) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hk'r : k' ≤ Module.finrank ℂ (EuclideanSpace ℂ r) :=
      (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨u, v, hu, hv, huv⟩ :=
      LinearMap.exists_orthonormal_sum_inner_eq_kyFanSum (Matrix.toEuclideanLin (A * B)) hk'r hk'm
    have hky_re : (Matrix.toEuclideanLin (A * B)).kyFanSum k' =
        ∑ i : Fin k', (⟪u i, Matrix.toEuclideanLin (A * B) (v i)⟫_ℂ).re := by
      have := congrArg Complex.re huv
      simpa [Complex.re_sum] using this.symm
    have hterm_le : ∀ i : Fin k',
        (⟪u i, Matrix.toEuclideanLin (A * B) (v i)⟫_ℂ).re ≤
          (t / 2) * (⟪u i, Matrix.toEuclideanLin (A * Aᴴ) (u i)⟫_ℂ).re +
            (t⁻¹ / 2) * (⟪v i, Matrix.toEuclideanLin (Bᴴ * B) (v i)⟫_ℂ).re := by
      intro i
      have hAB_app : Matrix.toEuclideanLin (A * B) (v i) =
          Matrix.toEuclideanLin A (Matrix.toEuclideanLin B (v i)) :=
        congrArg (fun f => f (v i)) (toEuclideanLin_mul A B)
      have hAA_app : Matrix.toEuclideanLin (A * Aᴴ) (u i) =
          Matrix.toEuclideanLin A (Matrix.toEuclideanLin Aᴴ (u i)) :=
        congrArg (fun f => f (u i)) (toEuclideanLin_mul A Aᴴ)
      have hBB_app : Matrix.toEuclideanLin (Bᴴ * B) (v i) =
          Matrix.toEuclideanLin Bᴴ (Matrix.toEuclideanLin B (v i)) :=
        congrArg (fun f => f (v i)) (toEuclideanLin_mul Bᴴ B)
      have hcs : (⟪u i, Matrix.toEuclideanLin (A * B) (v i)⟫_ℂ).re ≤
          ‖Matrix.toEuclideanLin Aᴴ (u i)‖ * ‖Matrix.toEuclideanLin B (v i)‖ := by
        rw [hAB_app, ← LinearMap.adjoint_inner_left, adjoint_toEuclideanLin]
        exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      have hnA : (⟪u i, Matrix.toEuclideanLin (A * Aᴴ) (u i)⟫_ℂ).re =
          ‖Matrix.toEuclideanLin Aᴴ (u i)‖ ^ 2 := by
        rw [hAA_app, ← LinearMap.adjoint_inner_left, adjoint_toEuclideanLin]
        exact inner_self_eq_norm_sq (𝕜 := ℂ) _
      have hnB : (⟪v i, Matrix.toEuclideanLin (Bᴴ * B) (v i)⟫_ℂ).re =
          ‖Matrix.toEuclideanLin B (v i)‖ ^ 2 := by
        rw [hBB_app, ← LinearMap.adjoint_inner_left, adjoint_toEuclideanLin,
          conjTranspose_conjTranspose]
        exact inner_self_eq_norm_sq (𝕜 := ℂ) _
      rw [hnA, hnB]
      have hamgm : ‖Matrix.toEuclideanLin Aᴴ (u i)‖ * ‖Matrix.toEuclideanLin B (v i)‖ ≤
          (t / 2) * ‖Matrix.toEuclideanLin Aᴴ (u i)‖ ^ 2 +
            (t⁻¹ / 2) * ‖Matrix.toEuclideanLin B (v i)‖ ^ 2 := by
        set a := ‖Matrix.toEuclideanLin Aᴴ (u i)‖
        set b := ‖Matrix.toEuclideanLin B (v i)‖
        have hsq : 0 ≤ (Real.sqrt t * a - (Real.sqrt t)⁻¹ * b) ^ 2 := sq_nonneg _
        have hst : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.sqrt_pos.mpr ht_pos).ne'
        have hsq1 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
        have hsq2 : (Real.sqrt t)⁻¹ ^ 2 = t⁻¹ := by rw [inv_pow, hsq1]
        have hexp : (Real.sqrt t * a - (Real.sqrt t)⁻¹ * b) ^ 2 =
            t * a ^ 2 + t⁻¹ * b ^ 2 - 2 * (a * b) := by
          rw [sub_sq, mul_pow, mul_pow, hsq1, hsq2]
          have hmid : 2 * (Real.sqrt t * a) * ((Real.sqrt t)⁻¹ * b) = 2 * (a * b) := by
            calc 2 * (Real.sqrt t * a) * ((Real.sqrt t)⁻¹ * b)
                = 2 * ((Real.sqrt t * (Real.sqrt t)⁻¹) * (a * b)) := by ring
              _ = 2 * (a * b) := by rw [hst, one_mul]
          linarith
        linarith
      exact hcs.trans hamgm
    have hsumA : ∑ i : Fin k', (⟪u i, Matrix.toEuclideanLin (A * Aᴴ) (u i)⟫_ℂ).re ≤
        (Matrix.toEuclideanLin (A * Aᴴ)).kyFanSum k' := by
      simpa using LinearMap.sum_re_inner_apply_le_kyFanSum
        (Matrix.toEuclideanLin (A * Aᴴ)) u u hu hu
    have hsumB : ∑ i : Fin k', (⟪v i, Matrix.toEuclideanLin (Bᴴ * B) (v i)⟫_ℂ).re ≤
        (Matrix.toEuclideanLin (Bᴴ * B)).kyFanSum k' := by
      simpa using LinearMap.sum_re_inner_apply_le_kyFanSum
        (Matrix.toEuclideanLin (Bᴴ * B)) v v hv hv
    have hkyA : (Matrix.toEuclideanLin (A * Aᴴ)).kyFanSum k' =
        ∑ i ∈ Finset.range k', (Matrix.toEuclideanLin A).singularValues i ^ 2 := by
      rw [LinearMap.kyFanSum_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := singularValues_conjTranspose_mul_self Aᴴ i
      rw [conjTranspose_conjTranspose, ← adjoint_toEuclideanLin,
        LinearMap.singularValues_adjoint] at this
      exact this
    have hkyB : (Matrix.toEuclideanLin (Bᴴ * B)).kyFanSum k' =
        ∑ i ∈ Finset.range k', (Matrix.toEuclideanLin B).singularValues i ^ 2 := by
      rw [LinearMap.kyFanSum_def]
      exact Finset.sum_congr rfl fun i _ => singularValues_conjTranspose_mul_self B i
    have hk'_le : k' ≤ min k N := le_min (min_le_left _ _)
      ((min_le_right _ _).trans ((min_le_left _ _).trans (le_max_left _ _)))
    calc TauCeti.prefixSum k z
        = ∑ i : Fin k', (⟪u i, Matrix.toEuclideanLin (A * B) (v i)⟫_ℂ).re := by
          rw [hAB_pref, hky_re]
      _ ≤ ∑ i : Fin k', ((t / 2) * (⟪u i, Matrix.toEuclideanLin (A * Aᴴ) (u i)⟫_ℂ).re +
            (t⁻¹ / 2) * (⟪v i, Matrix.toEuclideanLin (Bᴴ * B) (v i)⟫_ℂ).re) :=
          Finset.sum_le_sum fun i _ => hterm_le i
      _ = (t / 2) * (∑ i : Fin k', (⟪u i, Matrix.toEuclideanLin (A * Aᴴ) (u i)⟫_ℂ).re) +
            (t⁻¹ / 2) * (∑ i : Fin k', (⟪v i, Matrix.toEuclideanLin (Bᴴ * B) (v i)⟫_ℂ).re) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (t / 2) * (∑ i ∈ Finset.range k', (Matrix.toEuclideanLin A).singularValues i ^ 2) +
            (t⁻¹ / 2) *
              (∑ i ∈ Finset.range k', (Matrix.toEuclideanLin B).singularValues i ^ 2) := by
          rw [← hkyA, ← hkyB]
          have ht1 : 0 ≤ t / 2 := by positivity
          have ht2 : 0 ≤ t⁻¹ / 2 := by positivity
          gcongr
      _ = ∑ i ∈ Finset.range k',
            ((t / 2) * (Matrix.toEuclideanLin A).singularValues i ^ 2 +
              (t⁻¹ / 2) * (Matrix.toEuclideanLin B).singularValues i ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.range (min k N),
            ((t / 2) * (Matrix.toEuclideanLin A).singularValues i ^ 2 +
              (t⁻¹ / 2) * (Matrix.toEuclideanLin B).singularValues i ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk'_le)
            fun i _ _ => by positivity
      _ = TauCeti.prefixSum k y := (TauCeti.prefixSum_eq_sum_range k _).symm
  let g : Seminorm ℝ (Fin N → ℝ) :=
    (normSeminorm ℝ (PiLp p fun _ : Fin N => ℝ)).comp
      (WithLp.linearEquiv p ℝ (Fin N → ℝ)).symm.toLinearMap
  have hg : g.IsSymmetricGauge := Seminorm.isSymmetricGauge_piLp p
  have hz_anti : Antitone z := fun a b hab => LinearMap.singularValues_antitone _ hab
  have hz_nn : 0 ≤ z := fun i => LinearMap.singularValues_nonneg _ i
  have hgauge := hg.apply_le_of_prefixSum_le hz_anti hz_nn hpref
  have hy_eq : y = (t / 2) • yA + (t⁻¹ / 2) • yB := by ext i; rfl
  have hgy : g y ≤ (t / 2) * g yA + (t⁻¹ / 2) * g yB := by
    rw [hy_eq]
    have h1 := map_add_le_add g ((t / 2) • yA) ((t⁻¹ / 2) • yB)
    have h2 : g ((t / 2) • yA) = (t / 2) * g yA := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    have h3 : g ((t⁻¹ / 2) • yB) = (t⁻¹ / 2) * g yB := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    linarith
  have hgz : g z = schattenNorm p (A * B) := by
    change ‖WithLp.toLp p z‖ = schattenNorm p (A * B)
    exact (schattenNorm_eq_piLp_of_le p (A * B) ((le_max_right _ _).trans (le_max_right _ _))).symm
  have hgyA : g yA = schattenNorm (2 * p) A ^ 2 := by
    change ‖WithLp.toLp p yA‖ = schattenNorm (2 * p) A ^ 2
    rw [piLp_norm_sq p (fun i : Fin N => (Matrix.toEuclideanLin A).singularValues i)
        (fun i => LinearMap.singularValues_nonneg _ _),
      ← schattenNorm_eq_piLp_of_le (2 * p) A ((le_max_left _ _).trans (le_max_right _ _))]
  have hgyB : g yB = schattenNorm (2 * p) B ^ 2 := by
    change ‖WithLp.toLp p yB‖ = schattenNorm (2 * p) B ^ 2
    rw [piLp_norm_sq p (fun i : Fin N => (Matrix.toEuclideanLin B).singularValues i)
        (fun i => LinearMap.singularValues_nonneg _ _),
      ← schattenNorm_eq_piLp_of_le (2 * p) B ((le_max_right _ _).trans (le_max_right _ _))]
  have hval : (t / 2) * schattenNorm (2 * p) A ^ 2 + (t⁻¹ / 2) * schattenNorm (2 * p) B ^ 2 =
      schattenNorm (2 * p) A * schattenNorm (2 * p) B := by
    simp only [t]
    field_simp [ha_pos.ne', hb_pos.ne']
    ring
  rw [hgz] at hgauge
  rw [hgyA, hgyB, hval] at hgy
  exact hgauge.trans hgy

/-- **Bhatia Theorem X.1.6** (`1 ≤ p ≤ ∞`): For any two positive semidefinite matrices `P, Q`,
`‖P - Q‖_{2p}² ≤ ‖P² - Q²‖_p`. -/
theorem bhatia_X_1_6 [DecidableEq n] (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)]
    {P Q : Matrix n n ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    schattenNorm (2 * p) (P - Q) ^ 2 ≤ schattenNorm p (P * P - Q * Q) := by
  let D : Matrix n n ℂ := P - Q
  have hDh : D.IsHermitian := hP.isHermitian.sub hQ.isHermitian
  let N := Fintype.card n
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ n) = N := finrank_euclideanSpace
  let e0 : OrthonormalBasis n ℂ (EuclideanSpace ℂ n) := hDh.eigenvectorBasis
  let ev : n → ℝ := hDh.eigenvalues
  let π0 : Fin N ≃ n := (Fintype.equivFin n).symm
  let perm := Tuple.sort (fun k : Fin N => OrderDual.toDual |ev (π0 k)|)
  let π : Fin N ≃ n := perm.trans π0
  have hanti : Antitone (fun k : Fin N => |ev (π k)|) := by
    intro a b hab
    exact Tuple.monotone_sort (fun k : Fin N => OrderDual.toDual |ev (π0 k)|) hab
  let e : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ n) := e0.reindex π.symm
  have he_apply : ∀ k : Fin N, Matrix.toEuclideanLin D (e k) = (ev (π k) : ℂ) • e k := by
    intro k
    have hv := hDh.mulVec_eigenvectorBasis (π k)
    ext i
    have h1 := congrFun hv i
    simpa [e, e0, ev, Matrix.toEuclideanLin, Matrix.toLpLin_apply, OrthonormalBasis.reindex_apply]
      using h1
  have hsvD : ∀ k : Fin N, (Matrix.toEuclideanLin D).singularValues k = |ev (π k)| := by
    intro k
    have hanti2 : Antitone (fun j : Fin N => |ev (π j)| ^ 2) := fun a b hab =>
      pow_le_pow_left₀ (abs_nonneg _) (hanti hab) 2
    have hsq := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      (Matrix.toEuclideanLin D) e hanti2 (fun j => by
        rw [LinearMap.comp_apply, adjoint_toEuclideanLin, hDh.eq, he_apply j, map_smul,
          he_apply j, smul_smul]
        congr 1
        rw [sq_abs, sq]
        push_cast
        rfl) k
    have hnn : 0 ≤ (Matrix.toEuclideanLin D).singularValues k := LinearMap.singularValues_nonneg _ _
    nlinarith [abs_nonneg (ev (π k))]
  let sgn : Fin N → ℂ := fun k => if 0 ≤ ev (π k) then (1 : ℂ) else -1
  let u : Fin N → EuclideanSpace ℂ n := fun k => sgn k • e k
  have hu : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro a b
    simp only [u, inner_smul_left, inner_smul_right]
    by_cases hab : a = b
    · subst hab
      have h1 : sgn a * starRingEnd ℂ (sgn a) = 1 := by
        simp only [sgn]; split_ifs <;> norm_num
      simp only [↓reduceIte, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), e.orthonormal.1 a, map_one,
        one_pow, mul_one, h1]
    · simp only [hab, ↓reduceIte, e.orthonormal.2 hab, mul_zero]
  have hpoint : ∀ k : Fin N,
      |ev (π k)| ^ 2 ≤ (⟪u k, Matrix.toEuclideanLin (P * P - Q * Q) (e k)⟫_ℂ).re := by
    intro k
    have halg : P * P - Q * Q = (1 / 2 : ℂ) • ((P + Q) * D + D * (P + Q)) := by
      simp only [D, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    have hlin : Matrix.toEuclideanLin (P * P - Q * Q) (e k) =
        (1 / 2 : ℂ) • (Matrix.toEuclideanLin (P + Q) (Matrix.toEuclideanLin D (e k)) +
          Matrix.toEuclideanLin D (Matrix.toEuclideanLin (P + Q) (e k))) := by
      rw [halg, map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply,
        toEuclideanLin_mul, toEuclideanLin_mul, LinearMap.comp_apply, LinearMap.comp_apply]
    have hinner_eq : ⟪e k, Matrix.toEuclideanLin (P * P - Q * Q) (e k)⟫_ℂ =
        (ev (π k) : ℂ) * ⟪e k, Matrix.toEuclideanLin (P + Q) (e k)⟫_ℂ := by
      rw [hlin, inner_smul_right, inner_add_right, he_apply k, map_smul, inner_smul_right]
      have h2 : ⟪e k, Matrix.toEuclideanLin D (Matrix.toEuclideanLin (P + Q) (e k))⟫_ℂ =
          (ev (π k) : ℂ) * ⟪e k, Matrix.toEuclideanLin (P + Q) (e k)⟫_ℂ := by
        rw [← LinearMap.adjoint_inner_left, adjoint_toEuclideanLin, hDh.eq, he_apply k,
          inner_smul_left]
        simp [Complex.conj_ofReal]
      rw [h2]
      ring
    have hre_u : (⟪u k, Matrix.toEuclideanLin (P * P - Q * Q) (e k)⟫_ℂ).re =
        |ev (π k)| * (⟪e k, Matrix.toEuclideanLin (P + Q) (e k)⟫_ℂ).re := by
      simp only [u, inner_smul_left, hinner_eq]
      have hsgn : starRingEnd ℂ (sgn k) * (ev (π k) : ℂ) = ((|ev (π k)| : ℝ) : ℂ) := by
        simp only [sgn]
        split_ifs with h0
        · rw [abs_of_nonneg h0, map_one, one_mul]
        · rw [abs_of_neg (not_le.mp h0), map_neg, map_one, neg_one_mul, Complex.ofReal_neg]
      rw [← mul_assoc, hsgn, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
    rw [hre_u]
    have hPnn : 0 ≤ (⟪e k, Matrix.toEuclideanLin P (e k)⟫_ℂ).re := by
      have h1 : ⟪e k, Matrix.toEuclideanLin P (e k)⟫_ℂ = star (e k).ofLp ⬝ᵥ P *ᵥ (e k).ofLp := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          dotProduct_comm]
      rw [h1]
      exact (Complex.nonneg_iff.mp (hP.dotProduct_mulVec_nonneg (e k).ofLp)).1
    have hQnn : 0 ≤ (⟪e k, Matrix.toEuclideanLin Q (e k)⟫_ℂ).re := by
      have h1 : ⟪e k, Matrix.toEuclideanLin Q (e k)⟫_ℂ = star (e k).ofLp ⬝ᵥ Q *ᵥ (e k).ofLp := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          dotProduct_comm]
      rw [h1]
      exact (Complex.nonneg_iff.mp (hQ.dotProduct_mulVec_nonneg (e k).ofLp)).1
    have hadd : (⟪e k, Matrix.toEuclideanLin (P + Q) (e k)⟫_ℂ).re =
        (⟪e k, Matrix.toEuclideanLin P (e k)⟫_ℂ).re +
          (⟪e k, Matrix.toEuclideanLin Q (e k)⟫_ℂ).re := by
      rw [map_add, LinearMap.add_apply, inner_add_right, Complex.add_re]
    have hsub : (⟪e k, Matrix.toEuclideanLin P (e k)⟫_ℂ).re -
        (⟪e k, Matrix.toEuclideanLin Q (e k)⟫_ℂ).re = ev (π k) := by
      have h1 : ⟪e k, Matrix.toEuclideanLin D (e k)⟫_ℂ = (ev (π k) : ℂ) := by
        rw [he_apply k, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), e.orthonormal.1 k]
        simp
      have h2 : ⟪e k, Matrix.toEuclideanLin D (e k)⟫_ℂ =
          ⟪e k, Matrix.toEuclideanLin P (e k)⟫_ℂ - ⟪e k, Matrix.toEuclideanLin Q (e k)⟫_ℂ := by
        simp only [D, map_sub, LinearMap.sub_apply, inner_sub_right]
      have h3 := congrArg Complex.re (h2.symm.trans h1)
      simpa [Complex.sub_re] using h3
    have habs_le : |ev (π k)| ≤ (⟪e k, Matrix.toEuclideanLin (P + Q) (e k)⟫_ℂ).re := by
      rw [hadd, abs_le]
      constructor <;> linarith
    calc |ev (π k)| ^ 2 = |ev (π k)| * |ev (π k)| := sq _
      _ ≤ |ev (π k)| * (⟪e k, Matrix.toEuclideanLin (P + Q) (e k)⟫_ℂ).re :=
          mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)
  let z : Fin N → ℝ := fun k => (Matrix.toEuclideanLin D).singularValues k ^ 2
  let y : Fin N → ℝ := fun k => (Matrix.toEuclideanLin (P * P - Q * Q)).singularValues k
  have hpref : ∀ m : ℕ, TauCeti.prefixSum m z ≤ TauCeti.prefixSum m y := by
    intro m
    let k := min m N
    have hkN : k ≤ N := min_le_right m N
    have hpk : TauCeti.prefixSum m z = ∑ j : Fin k, z (Fin.castLE hkN j) := by
      rw [← TauCeti.prefixSum_min m z, TauCeti.prefixSum_eq_sum_castLE hkN]
    have hpy : TauCeti.prefixSum m y = (Matrix.toEuclideanLin (P * P - Q * Q)).kyFanSum k := by
      rw [TauCeti.prefixSum_eq_sum_range, LinearMap.kyFanSum_def]
    rw [hpk, hpy]
    let uk : Fin k → EuclideanSpace ℂ n := fun j => u (Fin.castLE hkN j)
    let ek : Fin k → EuclideanSpace ℂ n := fun j => e (Fin.castLE hkN j)
    have huk : Orthonormal ℂ uk := hu.comp _ (Fin.castLE_injective hkN)
    have hek : Orthonormal ℂ ek := e.orthonormal.comp _ (Fin.castLE_injective hkN)
    have hky := LinearMap.sum_re_inner_apply_le_kyFanSum (Matrix.toEuclideanLin (P * P - Q * Q))
      uk ek huk hek
    simp only [Fintype.card_fin] at hky
    calc ∑ j : Fin k, z (Fin.castLE hkN j)
        = ∑ j : Fin k, |ev (π (Fin.castLE hkN j))| ^ 2 :=
          Finset.sum_congr rfl fun j _ => by simp only [z, hsvD]
      _ ≤ ∑ j : Fin k, (⟪uk j, Matrix.toEuclideanLin (P * P - Q * Q) (ek j)⟫_ℂ).re :=
          Finset.sum_le_sum fun j _ => hpoint (Fin.castLE hkN j)
      _ ≤ (Matrix.toEuclideanLin (P * P - Q * Q)).kyFanSum k := by simpa using hky
  let g : Seminorm ℝ (Fin N → ℝ) :=
    (normSeminorm ℝ (PiLp p fun _ : Fin N => ℝ)).comp
      (WithLp.linearEquiv p ℝ (Fin N → ℝ)).symm.toLinearMap
  have hg : g.IsSymmetricGauge := Seminorm.isSymmetricGauge_piLp p
  have hz_anti : Antitone z := fun a b hab =>
    pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _)
      (LinearMap.singularValues_antitone _ hab) 2
  have hz_nn : 0 ≤ z := fun k => sq_nonneg _
  have hgauge := hg.apply_le_of_prefixSum_le hz_anti hz_nn hpref
  have hgz : g z = schattenNorm (2 * p) D ^ 2 := by
    change ‖WithLp.toLp p z‖ = schattenNorm (2 * p) D ^ 2
    rw [piLp_norm_sq p (fun k : Fin N => (Matrix.toEuclideanLin D).singularValues k)
        (fun k => LinearMap.singularValues_nonneg _ _),
      ← schattenNorm_eq_piLp_of_le (2 * p) D hfin.le]
  have hgy : g y = schattenNorm p (P * P - Q * Q) := by
    change ‖WithLp.toLp p y‖ = schattenNorm p (P * P - Q * Q)
    exact (schattenNorm_eq_piLp_of_le p (P * P - Q * Q) hfin.le).symm
  rwa [hgz, hgy] at hgauge

/-- **Lemma 3.5** (`lemma:4to2`, `main.tex` L697–708): For any `1 ≤ p ≤ ∞` and operators
`X, Y : Matrix m n ℂ` with `‖X‖_{2p} ≤ 1` and `‖Y‖_{2p} ≤ 1`,
`‖|X| - |Y|‖_{2p}² ≤ ‖Xᴴ X - Yᴴ Y‖_p ≤ 2 ‖X - Y‖_{2p}`, where `|X| = (Xᴴ X)^{1/2}`. -/
theorem lemma_3_5_schatten_4to2 [DecidableEq n]
    (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] {X Y : Matrix m n ℂ}
    (hX : schattenNorm (2 * p) X ≤ 1)
    (hY : schattenNorm (2 * p) Y ≤ 1) :
    schattenNorm (2 * p) (CFC.sqrt (Xᴴ * X) - CFC.sqrt (Yᴴ * Y)) ^ 2 ≤
        schattenNorm p (Xᴴ * X - Yᴴ * Y) ∧
      schattenNorm p (Xᴴ * X - Yᴴ * Y) ≤ 2 * schattenNorm (2 * p) (X - Y) := by
  classical
  constructor
  · have hP : (CFC.sqrt (Xᴴ * X)).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hQ : (CFC.sqrt (Yᴴ * Y)).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hb := bhatia_X_1_6 p hP hQ
    rw [CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self X).nonneg,
      CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self Y).nonneg] at hb
    exact hb
  · have hsplit : Xᴴ * X - Yᴴ * Y = (X - Y)ᴴ * X + Yᴴ * (X - Y) := by
      rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [hsplit]
    have h1 := schattenNorm_add_le p ((X - Y)ᴴ * X) (Yᴴ * (X - Y))
    have h2 := schattenNorm_mul_le_two_mul p (X - Y)ᴴ X
    have h3 := schattenNorm_mul_le_two_mul p Yᴴ (X - Y)
    rw [schattenNorm_conjTranspose] at h2 h3
    have hnn := schattenNorm_nonneg (2 * p) (X - Y)
    nlinarith

/-- Symmetric form of the upper bound in Lemma 3.5 for `X Xᴴ - Y Yᴴ`:
if `‖X‖_{2p} ≤ 1` and `‖Y‖_{2p} ≤ 1`, then `‖X Xᴴ - Y Yᴴ‖_p ≤ 2 ‖X - Y‖_{2p}`. -/
theorem schattenNorm_mul_conjTranspose_sub_le [DecidableEq m] [DecidableEq n]
    (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] {X Y : Matrix m n ℂ}
    (hX : schattenNorm (2 * p) X ≤ 1)
    (hY : schattenNorm (2 * p) Y ≤ 1) :
    schattenNorm p (X * Xᴴ - Y * Yᴴ) ≤ 2 * schattenNorm (2 * p) (X - Y) := by
  have hX' : schattenNorm (2 * p) Xᴴ ≤ 1 := by rwa [schattenNorm_conjTranspose]
  have hY' : schattenNorm (2 * p) Yᴴ ≤ 1 := by rwa [schattenNorm_conjTranspose]
  have h := (lemma_3_5_schatten_4to2 p hX' hY').2
  rw [conjTranspose_conjTranspose, conjTranspose_conjTranspose, ← conjTranspose_sub,
    schattenNorm_conjTranspose] at h
  exact h

end SchattenMachinery

end Papers.arxiv_2209_02240
