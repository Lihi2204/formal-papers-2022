module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolin Ren, Yang Zheng, Maryam Fazel, Na
   Li, "On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds",
   arXiv:2211.16291 (v1), https://arxiv.org/abs/2211.16291. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16291.TransferAlgebra
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Stability Space Closure, Frequency Norms, and Matrix Inequalities

This module develops closure properties of `HasNoClosedRHPPole`, `HasNoImagPole`, `MemRHInf`,
`MemRLInf`, and `MemRH2`, unit inversion of `1 - F` for strictly proper matrices, pointwise
`evalTransfer` homomorphisms, and the Euclidean `ℓ₂` operator norm, Frobenius norm, `L_∞`/`H_∞`
norms, and `L_2`/`H_2` norms (`arxiv.tex` Section 1.3 and Appendix B).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Polynomial
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### 1. Unit Inversion of `1 - F` for Strictly Proper Matrices -/

section StrictlyProperInversion

variable {p : Type*}

private lemma isProperEntry_zsmul_units (u : ℤˣ) {f : RatFunc ℝ} (hf : IsProperEntry f) :
    IsProperEntry (u • f) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa [Units.smul_def] using hf
  · simpa [Units.smul_def] using isProperEntry_neg hf

private lemma isStrictlyProperEntry_zsmul_units (u : ℤˣ) {f : RatFunc ℝ}
    (hf : IsStrictlyProperEntry f) : IsStrictlyProperEntry (u • f) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa [Units.smul_def] using hf
  · simpa [Units.smul_def] using isStrictlyProperEntry_neg hf

private lemma isProperEntry_det_of_isProper [Fintype p] [DecidableEq p]
    {M : Matrix p p (RatFunc ℝ)} (hM : IsProper M) : IsProperEntry M.det := by
  rw [Matrix.det_apply]
  have hsum : ∀ S : Finset (Equiv.Perm p),
      IsProperEntry (∑ σ ∈ S, Equiv.Perm.sign σ • ∏ k : p, M (σ k) k) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert σ S hσ ih =>
      rw [Finset.sum_insert hσ]
      refine isProperEntry_add (isProperEntry_zsmul_units _ ?_) ih
      have hprod : ∀ t : Finset p, IsProperEntry (∏ k ∈ t, M (σ k) k) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert k t hk iht =>
          rw [Finset.prod_insert hk]
          exact isProperEntry_mul (hM (σ k) k) iht
      exact hprod Finset.univ
  exact hsum Finset.univ

private lemma isProperEntry_finset_prod {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℝ)
    (hf : ∀ i ∈ s, IsProperEntry (f i)) : IsProperEntry (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isProperEntry_mul (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma isStrictlyProperEntry_finset_sum_units {ι : Type*} (S : Finset ι)
    (u : ι → ℤˣ) (f : ι → RatFunc ℝ)
    (hf : ∀ x ∈ S, IsStrictlyProperEntry (f x)) :
    IsStrictlyProperEntry (∑ x ∈ S, u x • f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact isStrictlyProperEntry_add
      (isStrictlyProperEntry_zsmul_units (u a) (hf a (Finset.mem_insert_self a S)))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- For any strictly proper square matrix `F : Matrix p p (RatFunc ℝ)`, `1 - F` is invertible and
`(1 - F)⁻¹` is proper. -/
theorem isUnit_one_sub_and_isProper_inv_of_isStrictlyProper [Fintype p] [DecidableEq p]
    {F : Matrix p p (RatFunc ℝ)} (hF : IsStrictlyProper F) :
    IsUnit (1 - F) ∧ IsProper (1 - F)⁻¹ := by
  have h1F_prop : IsProper (1 - F) := isProper_sub isProper_one hF.isProper
  have hdet_sub : IsStrictlyProperEntry ((1 - F).det - 1) := by
    rw [Matrix.det_apply]
    have hsplit : (∑ σ : Equiv.Perm p, Equiv.Perm.sign σ • ∏ i : p, (1 - F) (σ i) i) - 1 =
        (∏ i : p, (1 - F i i) - 1) +
          ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm p),
            Equiv.Perm.sign σ • ∏ i : p, (1 - F) (σ i) i := by
      have hmem : (1 : Equiv.Perm p) ∈ (Finset.univ : Finset (Equiv.Perm p)) := Finset.mem_univ 1
      rw [← Finset.add_sum_erase Finset.univ _ hmem]
      simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq,
        Matrix.sub_apply, Matrix.one_apply_eq]
      ring
    rw [hsplit]
    refine isStrictlyProperEntry_add ?_ ?_
    · clear hsplit
      have hprod_id : ∀ s : Finset p,
          IsStrictlyProperEntry ((∏ i ∈ s, (1 - F i i)) - 1) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have hid : (1 - F a a) * (∏ i ∈ s, (1 - F i i)) - 1 =
              ((∏ i ∈ s, (1 - F i i)) - 1) + (-F a a) * (∏ i ∈ s, (1 - F i i)) := by ring
          rw [hid]
          refine isStrictlyProperEntry_add ih (isStrictlyProperEntry_mul_proper
            (isStrictlyProperEntry_neg (hF a a)) (isProperEntry_finset_prod s (fun i ↦ 1 - F i i)
              fun b _ ↦ ?_))
          rw [sub_eq_add_neg]
          exact isProperEntry_add isProperEntry_one (isProperEntry_neg (hF b b).isProperEntry)
      exact hprod_id Finset.univ
    · refine isStrictlyProperEntry_finset_sum_units _ _ _ fun σ hσ ↦ ?_
      have hσ1 : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : p, σ i₀ ≠ i₀ := by
        by_contra hall; push Not at hall; exact hσ1 (Equiv.Perm.ext hall)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      refine isStrictlyProperEntry_mul_proper ?_
        (isProperEntry_finset_prod _ _ fun j _ ↦ h1F_prop (σ j) j)
      have hij : (1 - F) (σ i₀) i₀ = -F (σ i₀) i₀ := by
        rw [Matrix.sub_apply, Matrix.one_apply_ne hi₀, zero_sub]
      rw [hij]
      exact isStrictlyProperEntry_neg (hF (σ i₀) i₀)
  have hdet_info := intDegree_one_add_strictlyProper hdet_sub
  have hdet_eq : (1 - F).det = 1 + ((1 - F).det - 1) := by ring
  have hdet_ne : (1 - F).det ≠ 0 := by rw [hdet_eq]; exact hdet_info.1
  have hdet_deg : (1 - F).det.intDegree = 0 := by rw [hdet_eq]; exact hdet_info.2
  have hunit : IsUnit (1 - F) :=
    (Matrix.isUnit_iff_isUnit_det (1 - F)).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  refine ⟨hunit, fun i j ↦ ?_⟩
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hdet_inv_prop : IsProperEntry ((1 - F).det)⁻¹ := by
    rw [isProperEntry_iff, RatFunc.intDegree_inv, hdet_deg, neg_zero]
  refine isProperEntry_mul hdet_inv_prop ?_
  rw [Matrix.adjugate_apply]
  refine isProperEntry_det_of_isProper fun a b ↦ ?_
  by_cases ha : a = j
  · subst ha; rw [Matrix.updateRow_self]
    by_cases hb : b = i <;> simp [hb]
  · rw [Matrix.updateRow_ne ha]
    exact h1F_prop a b

end StrictlyProperInversion

/-! ### 2. Closure of `RH_∞`, `RL_∞`, `RH_2`, `RL_2` and Evaluation Homomorphisms -/

section PoleClosure

variable {m p q : Type*}

private lemma hasNoClosedRHPPole_of_add {f g : RatFunc ℝ} {s : ℂ}
    (hf : (denomPolyℂ f).eval s ≠ 0) (hg : (denomPolyℂ g).eval s ≠ 0) :
    (denomPolyℂ (f + g)).eval s ≠ 0 :=
  evalEntry_denom_dvd (RatFunc.denom_add_dvd f g) fun h0 ↦ by
    rw [Polynomial.map_mul, Polynomial.eval_mul] at h0
    exact (mul_ne_zero hf hg) h0

private lemma hasNoClosedRHPPole_of_mul {f g : RatFunc ℝ} {s : ℂ}
    (hf : (denomPolyℂ f).eval s ≠ 0) (hg : (denomPolyℂ g).eval s ≠ 0) :
    (denomPolyℂ (f * g)).eval s ≠ 0 :=
  evalEntry_denom_dvd (RatFunc.denom_mul_dvd f g) fun h0 ↦ by
    rw [Polynomial.map_mul, Polynomial.eval_mul] at h0
    exact (mul_ne_zero hf hg) h0

theorem hasNoClosedRHPPole_zero : HasNoClosedRHPPole (0 : Matrix p m (RatFunc ℝ)) :=
  fun _ _ _ _ ↦ by simp

theorem hasNoClosedRHPPole_one [DecidableEq p] : HasNoClosedRHPPole (1 : Matrix p p (RatFunc ℝ)) :=
  fun i j _ _ ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem hasNoClosedRHPPole_neg {F : Matrix p m (RatFunc ℝ)} (hF : HasNoClosedRHPPole F) :
    HasNoClosedRHPPole (-F) := fun i j s hs ↦ by
  simpa using hF i j s hs

theorem hasNoClosedRHPPole_add {F G : Matrix p m (RatFunc ℝ)}
    (hF : HasNoClosedRHPPole F) (hG : HasNoClosedRHPPole G) :
    HasNoClosedRHPPole (F + G) :=
  fun i j s hs ↦ hasNoClosedRHPPole_of_add (hF i j s hs) (hG i j s hs)

theorem hasNoClosedRHPPole_sub {F G : Matrix p m (RatFunc ℝ)}
    (hF : HasNoClosedRHPPole F) (hG : HasNoClosedRHPPole G) :
    HasNoClosedRHPPole (F - G) := by
  rw [sub_eq_add_neg]; exact hasNoClosedRHPPole_add hF (hasNoClosedRHPPole_neg hG)

theorem hasNoClosedRHPPole_mul [Fintype q]
    {F : Matrix p q (RatFunc ℝ)} {G : Matrix q m (RatFunc ℝ)}
    (hF : HasNoClosedRHPPole F) (hG : HasNoClosedRHPPole G) :
    HasNoClosedRHPPole (F * G) := by
  classical
  intro i j s hs
  rw [Matrix.mul_apply]
  induction (Finset.univ : Finset q) using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    rw [Finset.sum_insert hk]
    exact hasNoClosedRHPPole_of_add (hasNoClosedRHPPole_of_mul (hF i k s hs) (hG k j s hs)) ih

theorem hasNoImagPole_zero : HasNoImagPole (0 : Matrix p m (RatFunc ℝ)) :=
  fun _ _ _ ↦ by simp

theorem hasNoImagPole_one [DecidableEq p] : HasNoImagPole (1 : Matrix p p (RatFunc ℝ)) :=
  fun i j _ ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem hasNoImagPole_neg {F : Matrix p m (RatFunc ℝ)} (hF : HasNoImagPole F) :
    HasNoImagPole (-F) := fun i j ω ↦ by
  simpa using hF i j ω

theorem hasNoImagPole_add {F G : Matrix p m (RatFunc ℝ)}
    (hF : HasNoImagPole F) (hG : HasNoImagPole G) :
    HasNoImagPole (F + G) :=
  fun i j ω ↦ hasNoClosedRHPPole_of_add (hF i j ω) (hG i j ω)

theorem hasNoImagPole_sub {F G : Matrix p m (RatFunc ℝ)}
    (hF : HasNoImagPole F) (hG : HasNoImagPole G) :
    HasNoImagPole (F - G) := by
  rw [sub_eq_add_neg]; exact hasNoImagPole_add hF (hasNoImagPole_neg hG)

theorem hasNoImagPole_mul [Fintype q]
    {F : Matrix p q (RatFunc ℝ)} {G : Matrix q m (RatFunc ℝ)}
    (hF : HasNoImagPole F) (hG : HasNoImagPole G) :
    HasNoImagPole (F * G) := by
  classical
  intro i j ω
  rw [Matrix.mul_apply]
  induction (Finset.univ : Finset q) using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    rw [Finset.sum_insert hk]
    exact hasNoClosedRHPPole_of_add (hasNoClosedRHPPole_of_mul (hF i k ω) (hG k j ω)) ih

theorem memRHInf_zero : MemRHInf (0 : Matrix p m (RatFunc ℝ)) :=
  ⟨isProper_zero, hasNoClosedRHPPole_zero⟩

theorem memRHInf_one [DecidableEq p] : MemRHInf (1 : Matrix p p (RatFunc ℝ)) :=
  ⟨isProper_one, hasNoClosedRHPPole_one⟩

theorem memRHInf_neg {F : Matrix p m (RatFunc ℝ)} (hF : MemRHInf F) : MemRHInf (-F) :=
  ⟨isProper_neg hF.1, hasNoClosedRHPPole_neg hF.2⟩

theorem memRHInf_add {F G : Matrix p m (RatFunc ℝ)} (hF : MemRHInf F) (hG : MemRHInf G) :
    MemRHInf (F + G) :=
  ⟨isProper_add hF.1 hG.1, hasNoClosedRHPPole_add hF.2 hG.2⟩

theorem memRHInf_sub {F G : Matrix p m (RatFunc ℝ)} (hF : MemRHInf F) (hG : MemRHInf G) :
    MemRHInf (F - G) :=
  ⟨isProper_sub hF.1 hG.1, hasNoClosedRHPPole_sub hF.2 hG.2⟩

theorem memRHInf_mul [Fintype q] {F : Matrix p q (RatFunc ℝ)} {G : Matrix q m (RatFunc ℝ)}
    (hF : MemRHInf F) (hG : MemRHInf G) : MemRHInf (F * G) :=
  ⟨isProper_mul hF.1 hG.1, hasNoClosedRHPPole_mul hF.2 hG.2⟩

theorem memRLInf_add {F G : Matrix p m (RatFunc ℝ)} (hF : MemRLInf F) (hG : MemRLInf G) :
    MemRLInf (F + G) :=
  ⟨isProper_add hF.1 hG.1, hasNoImagPole_add hF.2 hG.2⟩

theorem memRLInf_sub {F G : Matrix p m (RatFunc ℝ)} (hF : MemRLInf F) (hG : MemRLInf G) :
    MemRLInf (F - G) :=
  ⟨isProper_sub hF.1 hG.1, hasNoImagPole_sub hF.2 hG.2⟩

theorem memRLInf_mul [Fintype q] {F : Matrix p q (RatFunc ℝ)} {G : Matrix q m (RatFunc ℝ)}
    (hF : MemRLInf F) (hG : MemRLInf G) : MemRLInf (F * G) :=
  ⟨isProper_mul hF.1 hG.1, hasNoImagPole_mul hF.2 hG.2⟩

theorem memRH2_add {F G : Matrix p m (RatFunc ℝ)} (hF : MemRH2 F) (hG : MemRH2 G) :
    MemRH2 (F + G) :=
  ⟨isStrictlyProper_add hF.1 hG.1, hasNoClosedRHPPole_add hF.2 hG.2⟩

theorem memRH2_sub {F G : Matrix p m (RatFunc ℝ)} (hF : MemRH2 F) (hG : MemRH2 G) :
    MemRH2 (F - G) :=
  ⟨isStrictlyProper_sub hF.1 hG.1, hasNoClosedRHPPole_sub hF.2 hG.2⟩

theorem memRH2_mul_left [Fintype q] {F : Matrix p q (RatFunc ℝ)} {G : Matrix q m (RatFunc ℝ)}
    (hF : MemRHInf F) (hG : MemRH2 G) : MemRH2 (F * G) :=
  ⟨isProper_mul_isStrictlyProper hF.1 hG.1, hasNoClosedRHPPole_mul hF.2 hG.2⟩

theorem memRH2_mul_right [Fintype q] {F : Matrix p q (RatFunc ℝ)} {G : Matrix q m (RatFunc ℝ)}
    (hF : MemRH2 F) (hG : MemRHInf G) : MemRH2 (F * G) :=
  ⟨isStrictlyProper_mul_isProper hF.1 hG.1, hasNoClosedRHPPole_mul hF.2 hG.2⟩

theorem evalTransfer_neg {F : Matrix p m (RatFunc ℝ)} (s : ℂ) :
    evalTransfer (-F) s = -evalTransfer F s := by
  ext i j; simp

theorem evalTransfer_add {F G : Matrix p m (RatFunc ℝ)} {s : ℂ}
    (hF : ∀ i j, (denomPolyℂ (F i j)).eval s ≠ 0)
    (hG : ∀ i j, (denomPolyℂ (G i j)).eval s ≠ 0) :
    evalTransfer (F + G) s = evalTransfer F s + evalTransfer G s := by
  ext i j; exact evalEntry_add (hF i j) (hG i j)

theorem evalTransfer_sub {F G : Matrix p m (RatFunc ℝ)} {s : ℂ}
    (hF : ∀ i j, (denomPolyℂ (F i j)).eval s ≠ 0)
    (hG : ∀ i j, (denomPolyℂ (G i j)).eval s ≠ 0) :
    evalTransfer (F - G) s = evalTransfer F s - evalTransfer G s := by
  ext i j; exact evalEntry_sub (hF i j) (hG i j)

theorem evalTransfer_mul [Fintype q] {F : Matrix p q (RatFunc ℝ)} {G : Matrix q m (RatFunc ℝ)}
    {s : ℂ} (hF : ∀ i k, (denomPolyℂ (F i k)).eval s ≠ 0)
    (hG : ∀ k j, (denomPolyℂ (G k j)).eval s ≠ 0) :
    evalTransfer (F * G) s = evalTransfer F s * evalTransfer G s := by
  classical
  ext i j
  rw [evalTransfer_apply, Matrix.mul_apply, Matrix.mul_apply]
  induction (Finset.univ : Finset q) using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    have hprod_denom : ∀ T : Finset q,
        (denomPolyℂ (∑ t ∈ T, F i t * G t j)).eval s ≠ 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ihT =>
        rw [Finset.sum_insert ha]
        exact hasNoClosedRHPPole_of_add (hasNoClosedRHPPole_of_mul (hF i a) (hG a j)) ihT
    rw [evalEntry_add (hasNoClosedRHPPole_of_mul (hF i k) (hG k j)) (hprod_denom S),
      evalEntry_mul (hF i k) (hG k j), ih]
    rfl

theorem evalTransfer_one [DecidableEq p] (s : ℂ) :
    evalTransfer (1 : Matrix p p (RatFunc ℝ)) s = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem evalTransfer_inv_eq [Fintype p] [DecidableEq p] {F : Matrix p p (RatFunc ℝ)} {s : ℂ}
    (hU : IsUnit F) (hF : ∀ i j, (denomPolyℂ (F i j)).eval s ≠ 0)
    (hFinv : ∀ i j, (denomPolyℂ (F⁻¹ i j)).eval s ≠ 0) :
    IsUnit (evalTransfer F s).det ∧ evalTransfer F⁻¹ s = (evalTransfer F s)⁻¹ := by
  have hmul : evalTransfer F s * evalTransfer F⁻¹ s = 1 := by
    rw [← evalTransfer_mul hF hFinv]
    have hdet : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hU
    rw [Matrix.mul_nonsing_inv F hdet, evalTransfer_one]
  have hdet_unit : IsUnit (evalTransfer F s).det := Matrix.isUnit_det_of_right_inverse hmul
  have hinv_eq : evalTransfer F⁻¹ s = (evalTransfer F s)⁻¹ := by
    calc evalTransfer F⁻¹ s = 1 * evalTransfer F⁻¹ s := (Matrix.one_mul _).symm
      _ = ((evalTransfer F s)⁻¹ * evalTransfer F s) * evalTransfer F⁻¹ s := by
            rw [Matrix.nonsing_inv_mul _ hdet_unit]
      _ = (evalTransfer F s)⁻¹ * (evalTransfer F s * evalTransfer F⁻¹ s) := Matrix.mul_assoc _ _ _
      _ = (evalTransfer F s)⁻¹ := by rw [hmul, Matrix.mul_one]
  exact ⟨hdet_unit, hinv_eq⟩

end PoleClosure

/-! ### 3. Operator 2-Norm, Frobenius Norm, and `L_∞`/`H_∞`/`L_2`/`H_2` Norms -/

section FrequencyNorms

open scoped Matrix.Norms.L2Operator

variable {p m q : Type*} [Fintype p] [Fintype m]

/-- The Euclidean `ℓ₂` operator norm `σ_max(M)` on `Matrix p m ℂ`. -/
def matrixOpNorm [DecidableEq m] (M : Matrix p m ℂ) : ℝ :=
  ‖M‖

theorem matrixOpNorm_def [DecidableEq m] (M : Matrix p m ℂ) :
    matrixOpNorm M = ‖M‖ :=
  rfl

/-- The squared Frobenius norm `∑ i j, ‖M i j‖ ^ 2` on `Matrix p m ℂ`. -/
def matrixFrobNormSq (M : Matrix p m ℂ) : ℝ :=
  ∑ i : p, ∑ j : m, ‖M i j‖ ^ 2

theorem matrixFrobNormSq_def (M : Matrix p m ℂ) :
    matrixFrobNormSq M = ∑ i : p, ∑ j : m, ‖M i j‖ ^ 2 :=
  rfl

/-- The `L_∞` norm `⨆ ω : ℝ, σ_max(F(jω))` of a transfer matrix `F : Matrix p m (RatFunc ℝ)`. -/
def lInfNorm [DecidableEq m] (F : Matrix p m (RatFunc ℝ)) : ℝ :=
  ⨆ ω : ℝ, matrixOpNorm (evalTransfer F (Complex.I * ω))

theorem lInfNorm_def [DecidableEq m] (F : Matrix p m (RatFunc ℝ)) :
    lInfNorm F = ⨆ ω : ℝ, matrixOpNorm (evalTransfer F (Complex.I * ω)) :=
  rfl

/-- The `H_∞` norm (equal to `lInfNorm` on `RH_∞`). -/
abbrev hInfNorm [DecidableEq m] (F : Matrix p m (RatFunc ℝ)) : ℝ :=
  lInfNorm F

/-- The squared `L_2` norm `(2π)⁻¹ ∫_{-∞}^∞ ‖F(jω)‖_F^2 dω`. -/
def l2NormSq (F : Matrix p m (RatFunc ℝ)) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ ω : ℝ, matrixFrobNormSq (evalTransfer F (Complex.I * ω))

theorem l2NormSq_def (F : Matrix p m (RatFunc ℝ)) :
    l2NormSq F = (2 * Real.pi)⁻¹ * ∫ ω : ℝ, matrixFrobNormSq (evalTransfer F (Complex.I * ω)) :=
  rfl

/-- The `L_2` norm `√((2π)⁻¹ ∫_{-∞}^∞ tr(F(jω)* F(jω)) dω)`. -/
def l2Norm (F : Matrix p m (RatFunc ℝ)) : ℝ :=
  Real.sqrt (l2NormSq F)

theorem l2Norm_def (F : Matrix p m (RatFunc ℝ)) :
    l2Norm F = Real.sqrt (l2NormSq F) :=
  rfl

/-- The `H_2` norm (equal to `l2Norm` on `RH_2`). -/
abbrev h2Norm (F : Matrix p m (RatFunc ℝ)) : ℝ :=
  l2Norm F

@[simp]
theorem matrixOpNorm_nonneg [DecidableEq m] (M : Matrix p m ℂ) : 0 ≤ matrixOpNorm M :=
  norm_nonneg M

@[simp]
theorem matrixOpNorm_zero [DecidableEq m] : matrixOpNorm (0 : Matrix p m ℂ) = 0 :=
  norm_zero

theorem matrixOpNorm_add_le [DecidableEq m] (A B : Matrix p m ℂ) :
    matrixOpNorm (A + B) ≤ matrixOpNorm A + matrixOpNorm B :=
  norm_add_le A B

theorem matrixOpNorm_neg [DecidableEq m] (A : Matrix p m ℂ) : matrixOpNorm (-A) = matrixOpNorm A :=
  norm_neg A

theorem matrixOpNorm_sub_le [DecidableEq m] (A B : Matrix p m ℂ) :
    matrixOpNorm (A - B) ≤ matrixOpNorm A + matrixOpNorm B :=
  norm_sub_le A B

theorem matrixOpNorm_mul_le [Fintype q] [DecidableEq q] [DecidableEq m]
    (A : Matrix p q ℂ) (B : Matrix q m ℂ) :
    matrixOpNorm (A * B) ≤ matrixOpNorm A * matrixOpNorm B :=
  Matrix.l2_opNorm_mul A B

theorem matrixOpNorm_conjTranspose [DecidableEq p] [DecidableEq m] (A : Matrix p m ℂ) :
    matrixOpNorm Aᴴ = matrixOpNorm A :=
  Matrix.l2_opNorm_conjTranspose A

theorem matrixOpNorm_one_le [DecidableEq p] : matrixOpNorm (1 : Matrix p p ℂ) ≤ 1 :=
  Matrix.l2_opNorm_one_le

theorem matrixOpNorm_one [DecidableEq p] [Nonempty p] : matrixOpNorm (1 : Matrix p p ℂ) = 1 :=
  norm_one

theorem norm_apply_le_matrixOpNorm [DecidableEq m] (A : Matrix p m ℂ) (i : p) (j : m) :
    ‖A i j‖ ≤ matrixOpNorm A :=
  Matrix.norm_apply_le_l2_opNorm A i j

theorem matrixFrobNormSq_nonneg (M : Matrix p m ℂ) : 0 ≤ matrixFrobNormSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem matrixFrobNormSq_conjTranspose (M : Matrix p m ℂ) :
    matrixFrobNormSq Mᴴ = matrixFrobNormSq M := by
  simp only [matrixFrobNormSq, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp

theorem matrixFrobNormSq_eq_trace (M : Matrix p m ℂ) :
    matrixFrobNormSq M = ((Mᴴ * M).trace).re := by
  simp only [matrixFrobNormSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm (f := fun i j ↦ ‖M i j‖ ^ 2)]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : (star (M i j) * M i j).re = ‖M i j‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sq_norm, Complex.normSq_apply]
    ring
  exact hmul.symm

theorem matrixFrobNormSq_mul_left_le [Fintype q] [DecidableEq q]
    (A : Matrix p q ℂ) (B : Matrix q m ℂ) :
    matrixFrobNormSq (A * B) ≤ matrixOpNorm A ^ 2 * matrixFrobNormSq B := by
  have hcol (j : m) : ∑ i : p, ‖(A * B) i j‖ ^ 2 ≤
      matrixOpNorm A ^ 2 * ∑ k : q, ‖B k j‖ ^ 2 := by
    let v : EuclideanSpace ℂ q := WithLp.toLp 2 fun k ↦ B k j
    let w : EuclideanSpace ℂ p := WithLp.toLp 2 (A *ᵥ v.ofLp)
    have hmul : ‖w‖ ≤ matrixOpNorm A * ‖v‖ := by
      simpa [matrixOpNorm, w] using Matrix.l2_opNorm_mulVec A v
    have hw_sq : ‖w‖ ^ 2 = ∑ i : p, ‖(A * B) i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [w, v, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    have hv_sq : ‖v‖ ^ 2 = ∑ k : q, ‖B k j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    rw [← hw_sq, ← hv_sq, ← mul_pow]
    have hnn : 0 ≤ ‖w‖ + matrixOpNorm A * ‖v‖ :=
      add_nonneg (norm_nonneg w) (mul_nonneg (matrixOpNorm_nonneg A) (norm_nonneg v))
    exact sq_le_sq' (by linarith) hmul
  calc matrixFrobNormSq (A * B)
      = ∑ j : m, ∑ i : p, ‖(A * B) i j‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ j : m, matrixOpNorm A ^ 2 * ∑ k : q, ‖B k j‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hcol j
    _ = matrixOpNorm A ^ 2 * ∑ j : m, ∑ k : q, ‖B k j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = matrixOpNorm A ^ 2 * matrixFrobNormSq B := by
        rw [Finset.sum_comm (f := fun j k ↦ ‖B k j‖ ^ 2)]; rfl

theorem matrixFrobNormSq_mul_right_le [Fintype q] [DecidableEq m]
    (A : Matrix p q ℂ) (B : Matrix q m ℂ) :
    matrixFrobNormSq (A * B) ≤ matrixFrobNormSq A * matrixOpNorm B ^ 2 := by
  classical
  rw [← matrixFrobNormSq_conjTranspose (A * B), Matrix.conjTranspose_mul]
  calc matrixFrobNormSq (Bᴴ * Aᴴ)
      ≤ matrixOpNorm Bᴴ ^ 2 * matrixFrobNormSq Aᴴ := matrixFrobNormSq_mul_left_le Bᴴ Aᴴ
    _ = matrixFrobNormSq A * matrixOpNorm B ^ 2 := by
        rw [matrixOpNorm_conjTranspose, matrixFrobNormSq_conjTranspose, mul_comm]

theorem matrixFrobNormSq_add_sqrt_le (A B : Matrix p m ℂ) :
    Real.sqrt (matrixFrobNormSq (A + B)) ≤
      Real.sqrt (matrixFrobNormSq A) + Real.sqrt (matrixFrobNormSq B) := by
  let vA : EuclideanSpace ℂ (p × m) := WithLp.toLp 2 fun ij ↦ A ij.1 ij.2
  let vB : EuclideanSpace ℂ (p × m) := WithLp.toLp 2 fun ij ↦ B ij.1 ij.2
  let vAB : EuclideanSpace ℂ (p × m) := WithLp.toLp 2 fun ij ↦ (A + B) ij.1 ij.2
  have hv : vAB = vA + vB := by ext ⟨i, j⟩; rfl
  have hnorm (M : Matrix p m ℂ) :
      ‖(WithLp.toLp 2 (fun ij : p × m ↦ M ij.1 ij.2) : EuclideanSpace ℂ (p × m))‖ =
        Real.sqrt (matrixFrobNormSq M) := by
    rw [EuclideanSpace.norm_eq, matrixFrobNormSq, Fintype.sum_prod_type]
  calc Real.sqrt (matrixFrobNormSq (A + B))
      = ‖vAB‖ := (hnorm (A + B)).symm
    _ = ‖vA + vB‖ := by rw [hv]
    _ ≤ ‖vA‖ + ‖vB‖ := norm_add_le vA vB
    _ = Real.sqrt (matrixFrobNormSq A) + Real.sqrt (matrixFrobNormSq B) := by
        rw [hnorm A, hnorm B]

@[simp]
theorem lInfNorm_zero [DecidableEq m] : lInfNorm (0 : Matrix p m (RatFunc ℝ)) = 0 := by
  have hev :
      (fun ω : ℝ ↦ matrixOpNorm (evalTransfer (0 : Matrix p m (RatFunc ℝ)) (Complex.I * ω))) =
      fun _ ↦ 0 := by
    ext ω
    have hz : evalTransfer (0 : Matrix p m (RatFunc ℝ)) (Complex.I * ω) = 0 := by
      ext i j; simp
    rw [hz, matrixOpNorm_zero]
  rw [lInfNorm, hev, ciSup_const]

@[simp]
theorem l2NormSq_zero : l2NormSq (0 : Matrix p m (RatFunc ℝ)) = 0 := by
  have hev : (fun ω : ℝ ↦
      matrixFrobNormSq (evalTransfer (0 : Matrix p m (RatFunc ℝ)) (Complex.I * ω))) =
      fun _ ↦ 0 := by
    ext ω
    have hz : evalTransfer (0 : Matrix p m (RatFunc ℝ)) (Complex.I * ω) = 0 := by
      ext i j; simp
    rw [hz]
    simp [matrixFrobNormSq]
  rw [l2NormSq, hev, integral_zero, mul_zero]

@[simp]
theorem l2Norm_zero : l2Norm (0 : Matrix p m (RatFunc ℝ)) = 0 := by
  simp [l2Norm]

theorem l2NormSq_nonneg (F : Matrix p m (RatFunc ℝ)) : 0 ≤ l2NormSq F :=
  mul_nonneg (inv_nonneg.mpr (by positivity))
    (integral_nonneg fun _ ↦ matrixFrobNormSq_nonneg _)

theorem l2Norm_nonneg (F : Matrix p m (RatFunc ℝ)) : 0 ≤ l2Norm F :=
  Real.sqrt_nonneg _

theorem l2Norm_sq (F : Matrix p m (RatFunc ℝ)) : l2Norm F ^ 2 = l2NormSq F :=
  Real.sq_sqrt (l2NormSq_nonneg F)

end FrequencyNorms

end Papers.arxiv_2211_16291
