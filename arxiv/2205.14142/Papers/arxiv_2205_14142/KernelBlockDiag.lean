module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfred Salmon, Sergii Strelchuk, David R. M.
   Arvidsson-Shukur, "Only Classical Parameterised States have Optimal Measurements under Least
   Squares Loss", arXiv:2205.14142, https://arxiv.org/abs/2205.14142, DOI:
   https://doi.org/10.22331/q-2023-05-11-998. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2205_14142.FullRankCommute
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefKernel
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Subspace Projections and Kernel Block-Diagonalization

This module provides orthonormal subspace isometries, kernel projections, and the core
block-diagonalization step (`kernel_block_diag_step`) used in the proof of Lemma B.5
(`lem:states_commute`) of `arXiv:2205.14142`.

## Main definitions

* `subspaceIsometry`: matrix whose columns form an orthonormal basis of a subspace `S`.
* `matKer`: kernel subspace `{v | A *ᵥ v.ofLp = 0}` inside `EuclideanSpace ℂ ι`.

## Main results

* `kernel_block_diag_step`: on a space with `ker(ρ₁) ∩ ker(ρ₂) = 0`, an optimal measurement
  splits block-diagonally across `ker(ρ₂) ⊕ ker(ρ₂)⊥` and `ρ₁` commutes with the projection
  onto `ker(ρ₂)`.
-/

public section

namespace Papers.arxiv_2205_14142

open Matrix Finset MeasureTheory Filter Cslib.Quantum
open scoped ComplexOrder Topology RealInnerProductSpace

/-! ### Subspace isometry and orthogonal projection helpers for Lemma B.5 -/

/-- Isometric matrix whose columns form an orthonormal basis (`stdOrthonormalBasis`) of a subspace
`S ≤ EuclideanSpace ℂ ι`. -/
@[expose] noncomputable def subspaceIsometry {ι : Type*} [Fintype ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    Matrix ι (Fin (Module.finrank ℂ S)) ℂ :=
  Matrix.of fun i j => ((stdOrthonormalBasis ℂ S j : S) : EuclideanSpace ℂ ι).ofLp i

theorem subspaceIsometry_conjTranspose_mul {ι : Type*} [Fintype ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    (subspaceIsometry S)ᴴ * subspaceIsometry S = 1 := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, subspaceIsometry, Matrix.of_apply,
    Matrix.one_apply]
  let b := stdOrthonormalBasis ℂ S
  have hin := orthonormal_iff_ite.mp b.orthonormal j k
  have hinner : inner ℂ (b j) (b k) =
      ∑ i : ι, star (((b j : S) : EuclideanSpace ℂ ι).ofLp i) *
        ((b k : S) : EuclideanSpace ℂ ι).ofLp i := by
    change inner ℂ ((b j : S) : EuclideanSpace ℂ ι) ((b k : S) : EuclideanSpace ℂ ι) = _
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [← hinner]
  simpa [eq_comm] using hin

theorem subspaceProj_mulVec_mem {ι : Type*} [Fintype ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) (x : ι → ℂ) :
    WithLp.toLp 2 ((subspaceIsometry S * (subspaceIsometry S)ᴴ) *ᵥ x) ∈ S := by
  let b := stdOrthonormalBasis ℂ S
  let c : Fin (Module.finrank ℂ S) → ℂ := (subspaceIsometry S)ᴴ *ᵥ x
  have heq : WithLp.toLp 2 ((subspaceIsometry S * (subspaceIsometry S)ᴴ) *ᵥ x) =
      ∑ j, c j • ((b j : S) : EuclideanSpace ℂ ι) := by
    ext i
    simp only [← Matrix.mulVec_mulVec]
    change (subspaceIsometry S *ᵥ c) i = (∑ j, c j • ((b j : S) : EuclideanSpace ℂ ι)).ofLp i
    simp only [mulVec, dotProduct, subspaceIsometry, Matrix.of_apply]
    have hsum : (∑ j, c j • ((b j : S) : EuclideanSpace ℂ ι)).ofLp i =
        ∑ j, c j * ((b j : S) : EuclideanSpace ℂ ι).ofLp i := by
      simp [WithLp.ofLp_sum, WithLp.ofLp_smul]
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [heq]
  exact Submodule.sum_mem S fun j _ => S.smul_mem (c j) (b j).prop

theorem subspaceProj_mulVec_of_mem {ι : Type*} [Fintype ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) {v : EuclideanSpace ℂ ι} (hv : v ∈ S) :
    (subspaceIsometry S * (subspaceIsometry S)ᴴ) *ᵥ v.ofLp = v.ofLp := by
  let b := stdOrthonormalBasis ℂ S
  have hrepr : ∑ j, inner ℂ (b j) ⟨v, hv⟩ • ((b j : S) : EuclideanSpace ℂ ι) = v := by
    have h := b.sum_repr' ⟨v, hv⟩
    simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val h
  have hcoeff : ∀ j, ((subspaceIsometry S)ᴴ *ᵥ v.ofLp) j = inner ℂ (b j) ⟨v, hv⟩ := fun j => by
    simp only [mulVec, dotProduct, Matrix.conjTranspose_apply, subspaceIsometry, Matrix.of_apply]
    change ∑ x, star (((b j : S) : EuclideanSpace ℂ ι).ofLp x) * v.ofLp x =
      inner ℂ ((b j : S) : EuclideanSpace ℂ ι) v
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  ext i
  rw [← Matrix.mulVec_mulVec]
  simp only [mulVec, dotProduct, subspaceIsometry, Matrix.of_apply, Matrix.conjTranspose_apply]
  have hi := congrArg (fun u : EuclideanSpace ℂ ι => u.ofLp i) hrepr
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hi
  rw [← hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc := hcoeff j
  simp only [mulVec, dotProduct, Matrix.conjTranspose_apply, subspaceIsometry, Matrix.of_apply]
    at hc
  rw [hc, mul_comm]

theorem subspaceProj_mulVec_of_mem_orthogonal {ι : Type*} [Fintype ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) {v : EuclideanSpace ℂ ι} (hv : v ∈ Sᗮ) :
    (subspaceIsometry S * (subspaceIsometry S)ᴴ) *ᵥ v.ofLp = 0 := by
  let b := stdOrthonormalBasis ℂ S
  rw [← Matrix.mulVec_mulVec]
  have h0 : (subspaceIsometry S)ᴴ *ᵥ v.ofLp = 0 := by
    ext j
    simp only [mulVec, dotProduct, Matrix.conjTranspose_apply, subspaceIsometry, Matrix.of_apply,
      Pi.zero_apply]
    have horth : inner ℂ ((b j : S) : EuclideanSpace ℂ ι) v = 0 :=
      Submodule.inner_right_of_mem_orthogonal (b j).prop hv
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using horth
  rw [h0, Matrix.mulVec_zero]

theorem posSemidef_one_sub_subspaceProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    (1 - subspaceIsometry S * (subspaceIsometry S)ᴴ).PosSemidef := by
  let V := subspaceIsometry S
  let P := V * Vᴴ
  have hP_H : P.IsHermitian := (posSemidef_self_mul_conjTranspose V).isHermitian
  have hP2 : P * P = P := by
    dsimp only [P]
    calc V * Vᴴ * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * Vᴴ := by rw [subspaceIsometry_conjTranspose_mul, Matrix.mul_one]
  have hsq : 1 - P = (1 - P)ᴴ * (1 - P) := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_H.eq, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP2]
    abel
  rw [show 1 - subspaceIsometry S * (subspaceIsometry S)ᴴ = 1 - P from rfl, hsq]
  exact posSemidef_conjTranspose_mul_self _

/-- Kernel subspace `{v | A *ᵥ v.ofLp = 0}` inside `EuclideanSpace ℂ ι`. -/
@[expose] def matKer {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    Submodule ℂ (EuclideanSpace ℂ ι) where
  carrier := {v | A *ᵥ v.ofLp = 0}
  add_mem' {u v} hu hv := by
    change A *ᵥ (u.ofLp + v.ofLp) = 0
    rw [Matrix.mulVec_add, hu, hv, add_zero]
  zero_mem' := by change A *ᵥ 0 = 0; exact Matrix.mulVec_zero A
  smul_mem' c {v} hv := by
    change A *ᵥ (c • v.ofLp) = 0
    rw [Matrix.mulVec_smul, hv, smul_zero]

theorem mul_subspaceProj_of_ker_eq_zero {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} {S : Submodule ℂ (EuclideanSpace ℂ ι)}
    (hker : Sᗮ ≤ matKer A) :
    A * (subspaceIsometry S * (subspaceIsometry S)ᴴ) = A := by
  classical
  let P := subspaceIsometry S * (subspaceIsometry S)ᴴ
  have hcol : ∀ v : EuclideanSpace ℂ ι, A *ᵥ (P *ᵥ v.ofLp) = A *ᵥ v.ofLp := fun v => by
    have hdiff : WithLp.toLp 2 ((1 - P) *ᵥ v.ofLp) ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have huP := subspaceProj_mulVec_of_mem S hu
      have h1 : inner ℂ u (WithLp.toLp 2 ((1 - P) *ᵥ v.ofLp)) =
          star u.ofLp ⬝ᵥ ((1 - P) *ᵥ v.ofLp) := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      have h1P_H : (1 - P).IsHermitian :=
        Matrix.isHermitian_one.sub (posSemidef_self_mul_conjTranspose _).isHermitian
      rw [h1, Matrix.dotProduct_mulVec, ← h1P_H.eq, ← Matrix.star_mulVec, Matrix.sub_mulVec,
        Matrix.one_mulVec, huP, sub_self, star_zero, zero_dotProduct]
    have hA0 : A *ᵥ ((1 - P) *ᵥ v.ofLp) = 0 := hker hdiff
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, sub_eq_zero] at hA0
    exact hA0.symm
  ext i j
  have := congrFun (hcol (WithLp.toLp 2 (Pi.single j 1))) i
  rw [Matrix.mulVec_mulVec] at this
  simpa [mulVec_single, Matrix.col_apply] using this

/-! ### Lemma B.5 (`lem:states_commute`), Lemma B.6 (`lem:single_param_case`), and Theorem 3.2 -/

private theorem tendsto_finset_sum' {α ι : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α} {a : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact (hf k (Finset.mem_insert_self k s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Helper for Lemma B.5: on a space where `ker(ρ₁) ∩ ker(ρ₂) = 0`, if `M` is optimal on
`{θ₁, θ₂}` for `Θ`-valued estimators (with `Convex ℝ Θ`), then `ρ₁` commutes with the orthogonal
projection onto `ker(ρ₂)` and `M` splits block-diagonally across `ker(ρ₂) ⊕ ker(ρ₂)⊥`. -/
theorem kernel_block_diag_step {A : Type*} {κ : Type} [Fintype A] [Fintype κ] [DecidableEq κ]
    {Θ : Set ℝ} (hΘ : Convex ℝ Θ) {θ₁ θ₂ : ℝ} (h1 : θ₁ ∈ Θ) (h2 : θ₂ ∈ Θ) (hne : θ₁ ≠ θ₂)
    {ρ₁ ρ₂ : Matrix κ κ ℂ} (hρ₁ : IsDensityMatrix ρ₁) (hρ₂ : IsDensityMatrix ρ₂)
    (hjoint : ∀ v : κ → ℂ, ρ₁ *ᵥ v = 0 → ρ₂ *ᵥ v = 0 → v = 0)
    (M : POVM A κ)
    (hopt : ∀ {B : Type} [Fintype B] (F : POVM B κ) (estF : B → ℝ), (∀ b, estF b ∈ Θ) →
      ∃ estM : A → ℝ, (∀ a, estM a ∈ Θ) ∧
        (∑ a, M.densityProb ρ₁ a * (estM a - θ₁) ^ 2 ≤
          ∑ b, F.densityProb ρ₁ b * (estF b - θ₁) ^ 2) ∧
        (∑ a, M.densityProb ρ₂ a * (estM a - θ₂) ^ 2 ≤
          ∑ b, F.densityProb ρ₂ b * (estF b - θ₂) ^ 2)) :
    let K := matKer ρ₂
    let PK := subspaceIsometry K * (subspaceIsometry K)ᴴ
    let I := Finset.univ.filter fun a : A => M.densityProb ρ₂ a = 0
    (∑ a ∈ I, M.effect a = PK) ∧
    (∀ a ∈ I, PK * M.effect a = M.effect a) ∧
    (∀ a ∉ I, (1 - PK) * M.effect a = M.effect a) ∧
    Commute ρ₁ PK := by
  classical
  let K := matKer ρ₂
  let PK := subspaceIsometry K * (subspaceIsometry K)ᴴ
  let PKp := 1 - PK
  let I := Finset.univ.filter fun a : A => M.densityProb ρ₂ a = 0
  have hPK_H : PK.IsHermitian := (posSemidef_self_mul_conjTranspose _).isHermitian
  have hPK_psd : PK.PosSemidef := posSemidef_self_mul_conjTranspose _
  have hPKp_psd : PKp.PosSemidef := posSemidef_one_sub_subspaceProj K
  have hPK2 : PK * PK = PK := by
    dsimp only [PK]
    calc subspaceIsometry K * (subspaceIsometry K)ᴴ *
          (subspaceIsometry K * (subspaceIsometry K)ᴴ)
        = subspaceIsometry K * ((subspaceIsometry K)ᴴ * subspaceIsometry K) *
            (subspaceIsometry K)ᴴ := by simp only [Matrix.mul_assoc]
      _ = subspaceIsometry K * (subspaceIsometry K)ᴴ := by
            rw [subspaceIsometry_conjTranspose_mul, Matrix.mul_one]
  have hρ₂_PK : ρ₂ * PK = 0 := by
    ext i j
    have hcol : WithLp.toLp 2 (PK *ᵥ Pi.single j 1) ∈ K := subspaceProj_mulVec_mem K _
    have h0 : ρ₂ *ᵥ (PK *ᵥ Pi.single j 1) = 0 := hcol
    rw [Matrix.mulVec_mulVec] at h0
    simpa [mulVec_single, Matrix.col_apply] using congrFun h0 i
  -- Step 1: Compare `M` against the two-outcome projective POVM `E = {PK, 1 - PK}`
  let E : POVM Bool κ :=
    { effect := fun b => bif b then PKp else PK
      posSemidef := fun b => by cases b <;> assumption
      sum_effect := by rw [Fintype.sum_bool]; simp [PKp] }
  let estE : Bool → ℝ := fun b => bif b then θ₂ else θ₁
  have hestE_mem : ∀ b, estE b ∈ Θ := fun b => by cases b <;> assumption
  obtain ⟨estM, _, hle₁, hle₂⟩ := hopt E estE hestE_mem
  have hE₂ : ∑ b : Bool, E.densityProb ρ₂ b * (estE b - θ₂) ^ 2 = 0 := by
    rw [Fintype.sum_bool]
    have h0 : E.densityProb ρ₂ false = 0 := by
      simp only [POVM.densityProb, E, Bool.cond_false]
      rw [Matrix.trace_mul_comm, hρ₂_PK, Matrix.trace_zero, Complex.zero_re]
    simp [estE, h0]
  have hE₁ : ∑ b : Bool, E.densityProb ρ₁ b * (estE b - θ₁) ^ 2 =
      (θ₁ - θ₂) ^ 2 * (1 - (PK * ρ₁).trace.re) := by
    rw [Fintype.sum_bool]
    have hsum1 : E.densityProb ρ₁ false + E.densityProb ρ₁ true = 1 := by
      have h := E.sum_densityProb ρ₁
      rw [Fintype.sum_bool, hρ₁.trace_eq_one, Complex.one_re] at h
      linarith
    have hfalse : E.densityProb ρ₁ false = (PK * ρ₁).trace.re := rfl
    simp only [estE, Bool.cond_true, Bool.cond_false, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero]
    have htrue : E.densityProb ρ₁ true = 1 - (PK * ρ₁).trace.re := by linarith
    rw [htrue]
    ring
  have hM₂_zero : ∑ a, M.densityProb ρ₂ a * (estM a - θ₂) ^ 2 = 0 :=
    le_antisymm (hle₂.trans_eq hE₂)
      (Finset.sum_nonneg fun a _ =>
        mul_nonneg (M.densityProb_nonneg hρ₂.posSemidef a) (sq_nonneg _))
  have hestM_notI : ∀ a ∉ I, estM a = θ₂ := by
    intro a ha
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      mul_nonneg (M.densityProb_nonneg hρ₂.posSemidef b) (sq_nonneg _)).mp hM₂_zero a
      (Finset.mem_univ a)
    have hne0 : M.densityProb ρ₂ a ≠ 0 := by simpa [I] using ha
    have hsq0 : (estM a - θ₂) ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left hne0
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hPK_Mi : ∀ a ∈ I, PK * M.effect a = M.effect a := by
    intro a ha
    have hp0 : M.densityProb ρ₂ a = 0 := (Finset.mem_filter.mp ha).2
    have htr0 : (M.effect a * ρ₂).trace = 0 := by
      apply Complex.ext
      · simpa [POVM.densityProb] using hp0
      · exact (Complex.nonneg_iff.mp ((M.posSemidef a).trace_mul_nonneg hρ₂.posSemidef)).2.symm
    have hmul0 : M.effect a * ρ₂ = 0 :=
      ((M.posSemidef a).trace_mul_eq_zero_iff hρ₂.posSemidef).mp htr0
    have hρM0 : ρ₂ * M.effect a = 0 := by
      have := congrArg Matrix.conjTranspose hmul0
      rwa [Matrix.conjTranspose_mul, (M.posSemidef a).isHermitian.eq,
        hρ₂.posSemidef.isHermitian.eq, Matrix.conjTranspose_zero] at this
    ext i j
    have hcol : WithLp.toLp 2 (M.effect a *ᵥ Pi.single j 1) ∈ K := by
      change ρ₂ *ᵥ (M.effect a *ᵥ Pi.single j 1) = 0
      rw [Matrix.mulVec_mulVec, hρM0, Matrix.zero_mulVec]
    have hPcol := subspaceProj_mulVec_of_mem K hcol
    rw [Matrix.mulVec_mulVec] at hPcol
    simpa [mulVec_single, Matrix.col_apply] using congrFun hPcol i
  have hMi_PK : ∀ a ∈ I, M.effect a * PK = M.effect a := fun a ha => by
    have := congrArg Matrix.conjTranspose (hPK_Mi a ha)
    rwa [Matrix.conjTranspose_mul, hPK_H.eq, (M.posSemidef a).isHermitian.eq] at this
  let S_I : Matrix κ κ ℂ := ∑ a ∈ I, M.effect a
  have hΔ_eq : PK - S_I = PK * (∑ a ∈ Iᶜ, M.effect a) * PK := by
    have hsum_all : S_I + ∑ a ∈ Iᶜ, M.effect a = 1 := Finset.sum_add_sum_compl I M.effect |>.trans
      M.sum_effect
    have hPK_SI : PK * S_I * PK = S_I := by
      simp only [S_I, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => by rw [hPK_Mi a ha, hMi_PK a ha]
    calc
      PK - S_I = PK * 1 * PK - PK * S_I * PK := by rw [Matrix.mul_one, hPK2, hPK_SI]
      _ = PK * (1 - S_I) * PK := by simp only [Matrix.mul_sub, Matrix.sub_mul]
      _ = PK * (∑ a ∈ Iᶜ, M.effect a) * PK := by
            have : 1 - S_I = ∑ a ∈ Iᶜ, M.effect a := (eq_sub_of_add_eq' hsum_all).symm
            rw [this]
  have hΔ_psd : (PK - S_I).PosSemidef := by
    rw [hΔ_eq]
    have hc_psd : (∑ a ∈ Iᶜ, M.effect a).PosSemidef :=
      Finset.sum_induction _ (fun X : Matrix κ κ ℂ => X.PosSemidef) (fun _ _ ha hb => ha.add hb)
        Matrix.PosSemidef.zero fun a _ => M.posSemidef a
    simpa [hPK_H.eq] using hc_psd.conjTranspose_mul_mul_same PK
  have htrΔ_nn : 0 ≤ ((PK - S_I) * ρ₁).trace.re :=
    (Complex.nonneg_iff.mp (hΔ_psd.trace_mul_nonneg hρ₁.posSemidef)).1
  have hM₁_lb : (θ₁ - θ₂) ^ 2 * (1 - (S_I * ρ₁).trace.re) ≤
      ∑ a, M.densityProb ρ₁ a * (estM a - θ₁) ^ 2 := by
    have hsplit := (Finset.sum_add_sum_compl I fun a => M.densityProb ρ₁ a * (estM a - θ₁) ^ 2).symm
    rw [hsplit]
    have hI_nn : 0 ≤ ∑ a ∈ I, M.densityProb ρ₁ a * (estM a - θ₁) ^ 2 :=
      Finset.sum_nonneg fun a _ => mul_nonneg (M.densityProb_nonneg hρ₁.posSemidef a) (sq_nonneg _)
    have hIc_eq : ∑ a ∈ Iᶜ, M.densityProb ρ₁ a * (estM a - θ₁) ^ 2 =
        (θ₁ - θ₂) ^ 2 * (1 - (S_I * ρ₁).trace.re) := by
      have hterm : ∀ a ∈ Iᶜ, M.densityProb ρ₁ a * (estM a - θ₁) ^ 2 =
          (θ₁ - θ₂) ^ 2 * M.densityProb ρ₁ a := fun a ha => by
        rw [hestM_notI a (Finset.mem_compl.mp ha)]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      have htot : ∑ a ∈ I, M.densityProb ρ₁ a + ∑ a ∈ Iᶜ, M.densityProb ρ₁ a = 1 := by
        rw [Finset.sum_add_sum_compl, M.sum_densityProb, hρ₁.trace_eq_one, Complex.one_re]
      have hSI_tr : ∑ a ∈ I, M.densityProb ρ₁ a = (S_I * ρ₁).trace.re := by
        simp only [S_I, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, POVM.densityProb]
      linarith
    linarith
  have htrΔ_zero : ((PK - S_I) * ρ₁).trace.re = 0 := by
    rw [hE₁] at hle₁
    have hsq_pos : 0 < (θ₁ - θ₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hsub : (PK * ρ₁).trace.re - (S_I * ρ₁).trace.re = ((PK - S_I) * ρ₁).trace.re := by
      rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    nlinarith
  have htrΔ_C : ((PK - S_I) * ρ₁).trace = 0 := by
    apply Complex.ext
    · simpa using htrΔ_zero
    · exact (Complex.nonneg_iff.mp (hΔ_psd.trace_mul_nonneg hρ₁.posSemidef)).2.symm
  have hΔρ₁ : (PK - S_I) * ρ₁ = 0 := (hΔ_psd.trace_mul_eq_zero_iff hρ₁.posSemidef).mp htrΔ_C
  have hρ₁Δ : ρ₁ * (PK - S_I) = 0 := by
    have := congrArg Matrix.conjTranspose hΔρ₁
    rwa [Matrix.conjTranspose_mul, hΔ_psd.isHermitian.eq, hρ₁.posSemidef.isHermitian.eq,
      Matrix.conjTranspose_zero] at this
  have hSI_eq_PK : S_I = PK := by
    have hΔ0 : PK - S_I = 0 := by
      ext i j
      let v : κ → ℂ := (PK - S_I) *ᵥ Pi.single j 1
      have hv1 : ρ₁ *ᵥ v = 0 := by
        dsimp only [v]; rw [Matrix.mulVec_mulVec, hρ₁Δ, Matrix.zero_mulVec]
      have hv2 : ρ₂ *ᵥ v = 0 := by
        have hmemK : WithLp.toLp 2 v ∈ K := by
          have : v = PK *ᵥ (((∑ a ∈ Iᶜ, M.effect a) * PK) *ᵥ Pi.single j 1) := by
            dsimp only [v]
            rw [hΔ_eq, Matrix.mulVec_mulVec, ← Matrix.mul_assoc PK (∑ a ∈ Iᶜ, M.effect a) PK]
          rw [this]
          exact subspaceProj_mulVec_mem K _
        exact hmemK
      have hv0 : v = 0 := hjoint v hv1 hv2
      simpa [v, mulVec_single, Matrix.col_apply] using congrFun hv0 i
    exact (sub_eq_zero.mp hΔ0).symm
  have hnotI_PK : ∀ a ∉ I, PK * M.effect a = 0 := by
    intro a ha
    have hsum0 : ∑ b ∈ Iᶜ, PK * M.effect b * PK = 0 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← hΔ_eq, hSI_eq_PK, sub_self]
    have hpsd_b : ∀ b ∈ Iᶜ, (PK * M.effect b * PK).PosSemidef := fun b _ => by
      simpa [hPK_H.eq] using (M.posSemidef b).conjTranspose_mul_mul_same PK
    have h0 : PK * M.effect a * PK = 0 := by
      ext i j
      have hquad : ∀ v : κ → ℂ, star v ⬝ᵥ ((PK * M.effect a * PK) *ᵥ v) = 0 := fun v => by
        have htot : ∑ b ∈ Iᶜ, star v ⬝ᵥ ((PK * M.effect b * PK) *ᵥ v) = 0 := by
          rw [← dotProduct_sum, ← Matrix.sum_mulVec, hsum0, Matrix.zero_mulVec, dotProduct_zero]
        exact (Finset.sum_eq_zero_iff_of_nonneg fun b hb =>
          (hpsd_b b hb).dotProduct_mulVec_nonneg v).mp htot a (Finset.mem_compl.mpr ha)
      have hmv := (hpsd_b a (Finset.mem_compl.mpr ha)).dotProduct_mulVec_zero_iff.mp
        (hquad (Pi.single j 1))
      simpa [mulVec_single, Matrix.col_apply] using congrFun hmv i
    have hMaPK : M.effect a * PK = 0 := by
      ext i j
      have hq : star (PK *ᵥ Pi.single j 1) ⬝ᵥ (M.effect a *ᵥ (PK *ᵥ Pi.single j 1)) = 0 := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hPK_H.eq,
          h0, Matrix.zero_mulVec, dotProduct_zero]
      have hmv := (M.posSemidef a).dotProduct_mulVec_zero_iff.mp hq
      rw [Matrix.mulVec_mulVec] at hmv
      simpa [mulVec_single, Matrix.col_apply] using congrFun hmv i
    have := congrArg Matrix.conjTranspose hMaPK
    rwa [Matrix.conjTranspose_mul, hPK_H.eq, (M.posSemidef a).isHermitian.eq,
      Matrix.conjTranspose_zero] at this
  have hnotI_PKp : ∀ a ∉ I, PKp * M.effect a = M.effect a := fun a ha => by
    simp only [PKp, Matrix.sub_mul, Matrix.one_mul, hnotI_PK a ha, sub_zero]
  -- Step 2: Use 2-point Bayes priors `p → 0⁺` to show `PKp * ρ₁ * PK = 0`
  let ρ2pt : ℝ → Matrix κ κ ℂ := fun θ => if θ = θ₁ then ρ₁ else ρ₂
  have hρ2pt_d : ∀ θ ∈ ({θ₁, θ₂} : Set ℝ), IsDensityMatrix (ρ2pt θ) := by
    intro θ hθ
    rcases hθ with rfl | rfl
    · simp [ρ2pt, hρ₁]
    · simp [ρ2pt, hne.symm, hρ₂]
  have hcomm_ρ₁ : Commute ρ₁ PK := by
    have hoff : PKp * ρ₁ * PK = 0 := by
      -- For every `n : ℕ`, let `p = 1/(n+2)` and get Bayes estimator `est_n` for `M`
      have hstep : ∀ n : ℕ, ∃ est : A → ℝ,
          (∀ a, opLambda M est * M.effect a = (est a : ℂ) • M.effect a) ∧
          anticommutator (opLambda M est)
            (((n : ℝ) + 2)⁻¹ • ρ₁ + (1 - ((n : ℝ) + 2)⁻¹) • ρ₂) =
            (2 : ℂ) • ((((n : ℝ) + 2)⁻¹ * θ₁) • ρ₁ +
              ((1 - ((n : ℝ) + 2)⁻¹) * θ₂) • ρ₂) ∧
          (∀ a ∈ I, M.effect a ≠ 0 → est a = θ₁) ∧
          (∀ a ∉ I, (est a - θ₂) ^ 2 ≤
            ((n : ℝ) + 2)⁻¹ / ((1 - ((n : ℝ) + 2)⁻¹) * M.densityProb ρ₂ a) * (θ₂ - θ₁) ^ 2) := by
        intro n
        set p : ℝ := ((n : ℝ) + 2)⁻¹
        have hp : p ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨inv_pos.mpr (by positivity), by rw [inv_lt_one_iff₀]; right; linarith⟩
        let μ := twoPointPrior θ₁ θ₂ p
        have : IsProbabilityMeasure μ := isProbabilityMeasure_twoPointPrior θ₁ θ₂ hp
        have hμΘ : μ Θᶜ = 0 := twoPointPrior_compl_eq_zero h1 h2
        have hρ2pt₁ : ρ2pt θ₁ = ρ₁ := by simp [ρ2pt]
        have hρ2pt₂ : ρ2pt θ₂ = ρ₂ := by simp [ρ2pt, Ne.symm hne]
        have havg_eq : avgState ρ2pt μ = p • ρ₁ + (1 - p) • ρ₂ := by
          rw [avgState_twoPointPrior ρ2pt θ₁ θ₂ hp, hρ2pt₁, hρ2pt₂]
        have havgW_eq : avgWeightedState ρ2pt μ = (p * θ₁) • ρ₁ + ((1 - p) * θ₂) • ρ₂ := by
          rw [avgWeightedState_twoPointPrior ρ2pt θ₁ θ₂ hp, hρ2pt₁, hρ2pt₂]
        have havg_pd : (avgState ρ2pt μ).PosDef := by
          rw [havg_eq, Matrix.posDef_iff_posSemidef_and_mulVec_injective]
          refine ⟨(hρ₁.posSemidef.smul hp.1.le).add (hρ₂.posSemidef.smul (sub_pos.mpr hp.2).le),
            fun u v huv => sub_eq_zero.mp ?_⟩
          have h0 : (p • ρ₁ + (1 - p) • ρ₂) *ᵥ (u - v) = 0 := by
            rw [Matrix.mulVec_sub, huv, sub_self]
          have hsum_eq : p • ρ₁ + (1 - p) • ρ₂ =
              ∑ b : Bool, (bif b then 1 - p else p) • (bif b then ρ₂ else ρ₁) := by
            simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
            rw [add_comm]
          rw [hsum_eq] at h0
          have hall := (Matrix.mulVec_sum_smul_eq_zero_iff Finset.univ
            (fun b : Bool => bif b then 1 - p else p)
            (fun b : Bool => bif b then ρ₂ else ρ₁)
            (fun b _ => by cases b <;> [exact hp.1.le; exact (sub_pos.mpr hp.2).le])
            (fun b _ => by cases b <;> [exact hρ₁.posSemidef; exact hρ₂.posSemidef]) (u - v)).mp h0
          exact hjoint (u - v)
            (hall false (Finset.mem_univ _) hp.1.ne')
            (hall true (Finset.mem_univ _) (sub_pos.mpr hp.2).ne')
        -- Check `avgState` & `avgWeightedState` with a dummy extension to `Θ`
        have hρ2_all : ∀ θ ∈ Θ, IsDensityMatrix (ρ2pt θ) := fun θ _ => by
          dsimp only [ρ2pt]; split_ifs <;> assumption
        have hmeas : ∀ i j, AEStronglyMeasurable (fun θ => ρ2pt θ i j) μ := fun i j =>
          (integrable_twoPointPrior θ₁ θ₂ _).aestronglyMeasurable
        have hθ2 : Integrable (fun θ : ℝ => θ ^ 2) μ := integrable_twoPointPrior θ₁ θ₂ _
        obtain ⟨Λstar, ⟨hΛstar_H, hΛstar_eq⟩, _⟩ :=
          existsUnique_hermitian_anticommutator_eq havg_pd
            (avgWeightedState_isHermitian hμΘ hρ2_all)
        have hstar_bayes : IsBayesMeasurement ρ2pt Θ leastSquaresLoss μ
            (basisPOVM hΛstar_H.eigenvectorBasis) := by
          rw [isBayesMeasurement_iff_spectral_and_anticommutator hΘ hμΘ hρ2_all hmeas hθ2 havg_pd]
          refine ⟨Λstar, hΛstar_H, hΛstar_eq, hΛstar_H.eigenvalues, fun k => ?_⟩
          ext i j
          have hmv : Λstar *ᵥ (hΛstar_H.eigenvectorBasis k).ofLp =
              (hΛstar_H.eigenvalues k : ℂ) • (hΛstar_H.eigenvectorBasis k).ofLp :=
            hΛstar_H.mulVec_eigenvectorBasis k
          simp only [basisPOVM_effect, Matrix.mul_apply, pureState_apply, Matrix.smul_apply,
            smul_eq_mul]
          have hsum : ∑ x, Λstar i x * ((hΛstar_H.eigenvectorBasis k).ofLp x *
              star ((hΛstar_H.eigenvectorBasis k).ofLp j)) =
              (Λstar *ᵥ (hΛstar_H.eigenvectorBasis k).ofLp) i *
                star ((hΛstar_H.eigenvectorBasis k).ofLp j) := by
            simp only [mulVec, dotProduct, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hsum, hmv, Pi.smul_apply, smul_eq_mul, mul_assoc]
        obtain ⟨estStar, hpairStar⟩ := hstar_bayes
        -- `M` beats `(basisPOVM ..., estStar)` on `{θ₁, θ₂}`, hence is Bayes for `μ`
        obtain ⟨est, hest_mem, hle1, hle2⟩ := hopt (basisPOVM hΛstar_H.eigenvectorBasis) estStar
          hpairStar.1
        have hM_pair : IsBayesPair ρ2pt Θ leastSquaresLoss μ M est := by
          refine ⟨hest_mem, fun m G estG hG => ?_⟩
          have hle_star : quantumBayesRisk ρ2pt leastSquaresLoss μ M est ≤
              quantumBayesRisk ρ2pt leastSquaresLoss μ (basisPOVM hΛstar_H.eigenvectorBasis)
                estStar := by
            simp only [quantumBayesRisk_eq_integral, μ, integral_twoPointPrior θ₁ θ₂ hp,
              smul_eq_mul,
              quantumRisk_eq_sum, leastSquaresLoss_real, hρ2pt₁, hρ2pt₂]
            nlinarith [hp.1, sub_pos.mpr hp.2]
          exact hle_star.trans (hpairStar.2 m G estG hG)
        obtain ⟨_, heig, hanti⟩ :=
          (isBayesPair_iff_spectral_and_anticommutator hΘ hμΘ hρ2_all hmeas hθ2 havg_pd M est).mp
            hM_pair
        rw [havg_eq, havgW_eq] at hanti
        -- Bound `est a` for `a ∈ I` (`est a = θ₁`) and `a ∉ I` (`est a → θ₂`)
        have hI_val : ∀ a ∈ I, M.effect a ≠ 0 → est a = θ₁ := by
          intro a ha hane
          -- Compare against `est'` with `est' a = θ₁`
          let est' : A → ℝ := Function.update est a θ₁
          have hest'_mem : ∀ b, est' b ∈ Θ := fun b => by
            dsimp only [est']; by_cases hba : b = a
            · subst hba; simp [h1]
            · simp [hba, hest_mem b]
          have hle_upd := hM_pair.le_any M est' hest'_mem
          simp only [quantumBayesRisk_eq_integral, μ, integral_twoPointPrior θ₁ θ₂ hp, smul_eq_mul,
            quantumRisk_eq_sum, leastSquaresLoss_real, hρ2pt₁, hρ2pt₂] at hle_upd
          have hp2_0 : M.densityProb ρ₂ a = 0 := (Finset.mem_filter.mp ha).2
          have hp1_pos : 0 < M.densityProb ρ₁ a := by
            have hnn := M.densityProb_nonneg hρ₁.posSemidef a
            refine lt_of_le_of_ne hnn fun h0 => hane ?_
            have htr0 : (M.effect a * ρ₁).trace = 0 :=
              Complex.ext (by simpa [POVM.densityProb] using h0.symm)
                (Complex.nonneg_iff.mp
                  ((M.posSemidef a).trace_mul_nonneg hρ₁.posSemidef)).2.symm
            have hmul0 : M.effect a * ρ₁ = 0 :=
              ((M.posSemidef a).trace_mul_eq_zero_iff hρ₁.posSemidef).mp htr0
            have hρM0 : ρ₁ * M.effect a = 0 := by
              have := congrArg Matrix.conjTranspose hmul0
              rwa [Matrix.conjTranspose_mul, (M.posSemidef a).isHermitian.eq,
                hρ₁.posSemidef.isHermitian.eq, Matrix.conjTranspose_zero] at this
            ext r c
            let v := M.effect a *ᵥ Pi.single c 1
            have hv1 : ρ₁ *ᵥ v = 0 := by
              dsimp only [v]; rw [Matrix.mulVec_mulVec, hρM0, Matrix.zero_mulVec]
            have hv2 : ρ₂ *ᵥ v = 0 := by
              have hmemK : WithLp.toLp 2 v ∈ K := by
                dsimp only [v]; rw [← hPK_Mi a ha, ← Matrix.mulVec_mulVec]
                exact subspaceProj_mulVec_mem K _
              exact hmemK
            simpa [v, mulVec_single, Matrix.col_apply] using congrFun (hjoint v hv1 hv2) r
          have hdiff : p * (M.densityProb ρ₁ a * (est a - θ₁) ^ 2) ≤ 0 := by
            have hsum1 : ∑ b : A, M.densityProb ρ₁ b * (est b - θ₁) ^ 2 -
                ∑ b : A, M.densityProb ρ₁ b * (est' b - θ₁) ^ 2 =
                M.densityProb ρ₁ a * (est a - θ₁) ^ 2 := by
              rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a]
              · simp [est']
              · intro b _ hba; simp [est', hba]
              · intro hna; exact absurd (Finset.mem_univ a) hna
            have hsum2 : ∑ b : A, M.densityProb ρ₂ b * (est b - θ₂) ^ 2 =
                ∑ b : A, M.densityProb ρ₂ b * (est' b - θ₂) ^ 2 := by
              refine Finset.sum_congr rfl fun b _ => ?_
              by_cases hba : b = a
              · subst hba; simp [hp2_0]
              · simp [est', hba]
            have hp1 := congrArg (p * ·) hsum1
            rw [mul_sub] at hp1
            rw [hsum2] at hle_upd
            linarith
          have hsq0 : (est a - θ₁) ^ 2 = 0 := by
            have hmul_pos : 0 < p * M.densityProb ρ₁ a := mul_pos hp.1 hp1_pos
            nlinarith [hmul_pos, sq_nonneg (est a - θ₁)]
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        have hnotI_bound : ∀ a ∉ I, (est a - θ₂) ^ 2 ≤
            p / ((1 - p) * M.densityProb ρ₂ a) * (θ₂ - θ₁) ^ 2 := by
          intro a ha
          have hconst := hM_pair.le_any M (fun _ => θ₂) (fun _ => h2)
          simp only [quantumBayesRisk_eq_integral, μ, integral_twoPointPrior θ₁ θ₂ hp, smul_eq_mul,
            quantumRisk_eq_sum, leastSquaresLoss_real, hρ2pt₁, hρ2pt₂, sub_self,
            ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            Finset.sum_const_zero, add_zero] at hconst
          have hsum1 : ∑ b, M.densityProb ρ₁ b * (θ₂ - θ₁) ^ 2 = (θ₂ - θ₁) ^ 2 := by
            rw [← Finset.sum_mul, M.sum_densityProb, hρ₁.trace_eq_one, Complex.one_re, one_mul]
          rw [hsum1] at hconst
          have ht1_nn : 0 ≤ p * ∑ b, M.densityProb ρ₁ b * (est b - θ₁) ^ 2 :=
            mul_nonneg hp.1.le (Finset.sum_nonneg fun b _ =>
              mul_nonneg (M.densityProb_nonneg hρ₁.posSemidef b) (sq_nonneg _))
          have hsingle : M.densityProb ρ₂ a * (est a - θ₂) ^ 2 ≤
              ∑ b, M.densityProb ρ₂ b * (est b - θ₂) ^ 2 :=
            Finset.single_le_sum (f := fun b => M.densityProb ρ₂ b * (est b - θ₂) ^ 2)
              (fun b _ => mul_nonneg (M.densityProb_nonneg hρ₂.posSemidef b) (sq_nonneg _))
              (Finset.mem_univ a)
          have hprob_pos : 0 < M.densityProb ρ₂ a :=
            lt_of_le_of_ne (M.densityProb_nonneg hρ₂.posSemidef a)
              (Ne.symm (by simpa [I] using ha))
          have hden_pos : 0 < (1 - p) * M.densityProb ρ₂ a :=
            mul_pos (sub_pos.mpr hp.2) hprob_pos
          have hmul : ((1 - p) * M.densityProb ρ₂ a) * (est a - θ₂) ^ 2 ≤ p * (θ₂ - θ₁) ^ 2 := by
            nlinarith [sub_pos.mpr hp.2]
          rw [div_mul_eq_mul_div, le_div_iff₀' hden_pos]
          exact hmul
        exact ⟨est, heig, hanti, hI_val, hnotI_bound⟩
      -- Extract `est n` and pass to `n → ∞` in `PKp * Λ_n * ρ₁ * PK = θ₁ • PKp * ρ₁ * PK`
      let estSeq : ℕ → A → ℝ := fun n => (hstep n).choose
      have hΛK : ∀ n, opLambda M (estSeq n) * PK = (θ₁ : ℂ) • PK := fun n => by
        have hI_val := (hstep n).choose_spec.2.2.1
        calc
          opLambda M (estSeq n) * PK
              = ∑ a, (estSeq n a : ℂ) • (M.effect a * PK) := by
                  simp only [opLambda_eq_sum, Finset.sum_mul, Matrix.smul_mul]
          _ = ∑ a ∈ I, (estSeq n a : ℂ) • M.effect a := by
                rw [← Finset.sum_add_sum_compl I]
                have hIc : ∑ a ∈ Iᶜ, (estSeq n a : ℂ) • (M.effect a * PK) = 0 := by
                  refine Finset.sum_eq_zero fun a ha => ?_
                  have h0 : M.effect a * PK = 0 := by
                    have h := congrArg Matrix.conjTranspose (hnotI_PK a (Finset.mem_compl.mp ha))
                    rwa [Matrix.conjTranspose_mul, hPK_H.eq, (M.posSemidef a).isHermitian.eq,
                      Matrix.conjTranspose_zero] at h
                  simp [h0]
                rw [hIc, add_zero]
                refine Finset.sum_congr rfl fun a ha => by rw [hMi_PK a ha]
          _ = ∑ a ∈ I, (θ₁ : ℂ) • M.effect a := by
                refine Finset.sum_congr rfl fun a ha => ?_
                by_cases h0 : M.effect a = 0
                · simp [h0]
                · dsimp only [estSeq]; rw [hI_val a ha h0]
          _ = (θ₁ : ℂ) • PK := by rw [← Finset.smul_sum]; exact congrArg ((θ₁ : ℂ) • ·) hSI_eq_PK
      have hΛKp : ∀ n, PKp * opLambda M (estSeq n) = ∑ a ∈ Iᶜ, (estSeq n a : ℂ) • M.effect a := by
        intro n
        simp only [opLambda_eq_sum, Finset.mul_sum, Matrix.mul_smul]
        rw [← Finset.sum_add_sum_compl I]
        have hI0 : ∑ a ∈ I, (estSeq n a : ℂ) • (PKp * M.effect a) = 0 := by
          refine Finset.sum_eq_zero fun a ha => ?_
          have h0 : PKp * M.effect a = 0 := by
            simp only [PKp, Matrix.sub_mul, Matrix.one_mul, hPK_Mi a ha, sub_self]
          simp [h0]
        rw [hI0, zero_add]
        refine Finset.sum_congr rfl fun a ha => by rw [hnotI_PKp a (Finset.mem_compl.mp ha)]
      have heq_off : ∀ n : ℕ, (PKp * opLambda M (estSeq n)) * (ρ₁ * PK) =
          (θ₁ : ℂ) • (PKp * ρ₁ * PK) := by
        intro n
        set p : ℝ := ((n : ℝ) + 2)⁻¹
        have hp_pos : (0 : ℝ) < p := inv_pos.mpr (by positivity)
        have hanti : anticommutator (opLambda M (estSeq n)) (p • ρ₁ + (1 - p) • ρ₂) =
            (2 : ℂ) • ((p * θ₁) • ρ₁ + ((1 - p) * θ₂) • ρ₂) := (hstep n).choose_spec.2.1
        have hmul := congrArg (fun X => PKp * X * PK) hanti
        have hsmC (c : ℝ) (X : Matrix κ κ ℂ) : c • X = (c : ℂ) • X := by
          ext r c'; simp [Complex.real_smul]
        simp only [anticommutator_eq_add, Matrix.mul_add, Matrix.add_mul, hsmC, Matrix.mul_smul,
          Matrix.smul_mul] at hmul
        have h1 : PKp * (opLambda M (estSeq n) * ρ₂) * PK = 0 := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hρ₂_PK, Matrix.mul_zero, Matrix.mul_zero]
        have h2 : PKp * (ρ₂ * opLambda M (estSeq n)) * PK = 0 := by
          calc PKp * (ρ₂ * opLambda M (estSeq n)) * PK
              = PKp * ρ₂ * (opLambda M (estSeq n) * PK) := by simp only [Matrix.mul_assoc]
            _ = (θ₁ : ℂ) • (PKp * (ρ₂ * PK)) := by
                  rw [hΛK n, Matrix.mul_smul, Matrix.mul_assoc]
            _ = 0 := by rw [hρ₂_PK, Matrix.mul_zero, smul_zero]
        have h3 : PKp * ρ₂ * PK = 0 := by rw [Matrix.mul_assoc, hρ₂_PK, Matrix.mul_zero]
        simp only [h1, h2, h3, smul_zero, add_zero] at hmul
        have h4 : PKp * (ρ₁ * opLambda M (estSeq n)) * PK = (θ₁ : ℂ) • (PKp * ρ₁ * PK) := by
          calc PKp * (ρ₁ * opLambda M (estSeq n)) * PK
              = PKp * ρ₁ * (opLambda M (estSeq n) * PK) := by simp only [Matrix.mul_assoc]
            _ = (θ₁ : ℂ) • (PKp * ρ₁ * PK) := by rw [hΛK n, Matrix.mul_smul]
        rw [h4] at hmul
        have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
        have hsim : (p : ℂ) • ((PKp * opLambda M (estSeq n)) * (ρ₁ * PK)) =
            (p : ℂ) • ((θ₁ : ℂ) • (PKp * ρ₁ * PK)) := by
          simp only [Matrix.mul_assoc] at hmul ⊢
          push_cast at hmul
          have h2eq : (2 : ℂ) • (((p : ℂ) * (θ₁ : ℂ)) • (PKp * (ρ₁ * PK))) =
              (p : ℂ) • ((θ₁ : ℂ) • (PKp * (ρ₁ * PK))) +
                (p : ℂ) • ((θ₁ : ℂ) • (PKp * (ρ₁ * PK))) := by module
          rw [h2eq] at hmul
          exact add_right_cancel hmul
        exact smul_right_injective _ hp_ne hsim
      -- Limit `n → ∞`: `PKp * opLambda M (estSeq n) → θ₂ • PKp`
      have htend_est : ∀ a ∈ Iᶜ, Tendsto (fun n => (estSeq n a : ℂ)) atTop (𝓝 (θ₂ : ℂ)) := by
        intro a ha
        have hprob_pos : 0 < M.densityProb ρ₂ a :=
          lt_of_le_of_ne (M.densityProb_nonneg hρ₂.posSemidef a)
            (Ne.symm (by simpa [I] using Finset.mem_compl.mp ha))
        have hreal : Tendsto (fun n => estSeq n a) atTop (𝓝 θ₂) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          have ht0 : Tendsto (fun n : ℕ =>
              ((n : ℝ) + 2)⁻¹ / ((1 - ((n : ℝ) + 2)⁻¹) * M.densityProb ρ₂ a) * (θ₂ - θ₁) ^ 2)
              atTop (𝓝 0) := by
            have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            have hden : Tendsto (fun n : ℕ => (1 - ((n : ℝ) + 2)⁻¹) * M.densityProb ρ₂ a)
                atTop (𝓝 (1 * M.densityProb ρ₂ a)) := by
              simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const
                (M.densityProb ρ₂ a)
            have hdiv := hinv.div hden (by simp [hprob_pos.ne'])
            simpa using hdiv.mul_const ((θ₂ - θ₁) ^ 2)
          obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht0) (ε ^ 2) (sq_pos_of_pos hε)
          refine ⟨N, fun n hn => ?_⟩
          have hb := (hstep n).choose_spec.2.2.2 a (Finset.mem_compl.mp ha)
          have h1 := hN n hn
          have hp_lt1 : ((n : ℝ) + 2)⁻¹ < 1 := by
            rw [inv_lt_one_iff₀]; right; linarith
          have hnn : 0 ≤ ((n : ℝ) + 2)⁻¹ / ((1 - ((n : ℝ) + 2)⁻¹) * M.densityProb ρ₂ a) *
              (θ₂ - θ₁) ^ 2 := by
            have h1p : 0 < 1 - ((n : ℝ) + 2)⁻¹ := sub_pos.mpr hp_lt1
            positivity
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
          rw [Real.dist_eq]
          have hsq : |estSeq n a - θ₂| ^ 2 < ε ^ 2 := by rw [sq_abs]; exact hb.trans_lt h1
          nlinarith [abs_nonneg (estSeq n a - θ₂), hε]
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      have htend_L : ∀ i j, Tendsto (fun n => (PKp * opLambda M (estSeq n)) i j) atTop
          (𝓝 (((θ₂ : ℂ) • PKp) i j)) := by
        intro i j
        have hsum_Ic : ∑ a ∈ Iᶜ, M.effect a = PKp := by
          have h := Finset.sum_add_sum_compl I M.effect
          rw [M.sum_effect] at h
          change S_I + ∑ a ∈ Iᶜ, M.effect a = 1 at h
          rw [hSI_eq_PK] at h
          exact eq_sub_of_add_eq' h
        have hlim : ((θ₂ : ℂ) • PKp) i j = ∑ a ∈ Iᶜ, (θ₂ : ℂ) * M.effect a i j := by
          rw [← hsum_Ic, Finset.smul_sum, Matrix.sum_apply]
          simp [Matrix.smul_apply, smul_eq_mul]
        rw [hlim]
        have hfn : (fun n => (PKp * opLambda M (estSeq n)) i j) =
            fun n => ∑ a ∈ Iᶜ, (estSeq n a : ℂ) * M.effect a i j := by
          ext n
          rw [hΛKp n, Matrix.sum_apply]
          simp [Matrix.smul_apply, smul_eq_mul]
        rw [hfn]
        exact tendsto_finset_sum' Iᶜ fun a ha => (htend_est a ha).mul_const (M.effect a i j)
      ext i j
      have ht_lhs : Tendsto (fun n => ((PKp * opLambda M (estSeq n)) * (ρ₁ * PK)) i j) atTop
          (𝓝 ((((θ₂ : ℂ) • PKp) * (ρ₁ * PK)) i j)) := by
        simp only [Matrix.mul_apply]
        exact tendsto_finset_sum' Finset.univ fun k _ => (htend_L i k).mul_const _
      have ht_const : Tendsto (fun n => ((PKp * opLambda M (estSeq n)) * (ρ₁ * PK)) i j) atTop
          (𝓝 (((θ₁ : ℂ) • (PKp * ρ₁ * PK)) i j)) := by
        refine tendsto_const_nhds.congr fun n => ?_
        exact (congrFun (congrFun (heq_off n) i) j).symm
      have heq_ij := tendsto_nhds_unique ht_lhs ht_const
      simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc] at heq_ij
      have hneC : (θ₂ : ℂ) - (θ₁ : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (fun h => hne (Complex.ofReal_injective h).symm)
      have hzero : ((θ₂ : ℂ) - (θ₁ : ℂ)) * (PKp * (ρ₁ * PK)) i j = 0 := by
        linear_combination heq_ij
      simpa [Matrix.mul_assoc] using (mul_eq_zero.mp hzero).resolve_left hneC
    -- From `PKp * ρ₁ * PK = 0` and Hermiticity, `ρ₁ * PK = PK * ρ₁`
    have h1 : ρ₁ * PK = PK * ρ₁ * PK := by
      have h : (1 - PK) * (ρ₁ * PK) = 0 := by simpa [PKp, Matrix.mul_assoc] using hoff
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
      simpa [Matrix.mul_assoc] using h
    have h2 : PK * ρ₁ = PK * ρ₁ * PK := by
      have hconj := congrArg Matrix.conjTranspose h1
      calc
        PK * ρ₁ = (ρ₁ * PK)ᴴ := by
          rw [Matrix.conjTranspose_mul, hPK_H.eq, hρ₁.posSemidef.isHermitian.eq]
        _ = (PK * ρ₁ * PK)ᴴ := hconj
        _ = PK * (PK * ρ₁)ᴴ := by rw [Matrix.conjTranspose_mul, hPK_H.eq]
        _ = PK * ρ₁ * PK := by
          rw [Matrix.conjTranspose_mul, hPK_H.eq, hρ₁.posSemidef.isHermitian.eq,
            ← Matrix.mul_assoc]
    exact h1.trans h2.symm
  exact ⟨hSI_eq_PK, hPK_Mi, hnotI_PKp, hcomm_ρ₁⟩


end Papers.arxiv_2205_14142
