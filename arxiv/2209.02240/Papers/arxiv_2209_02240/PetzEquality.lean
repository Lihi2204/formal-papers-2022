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

public import Papers.arxiv_2209_02240.Prelims

import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyConvexity
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyResolvent
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Petz's Equality Theorem for Relative Entropy (Lemma 2.5 of `arXiv:2209.02240`)

Formalizes **Lemma 2.5** (Petz 1996, `main.tex` L513–529) under standard Lean axioms using the
variational resolvent integral representation of Umegaki relative entropy from
`CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyConvexity`:

* `generalPetzMap_apply_self`: `Φ̂_σ(Φ(σ)) = σ` unconditionally for positive semidefinite `σ`.
* `generalPetzChannel` and `generalPetzChannel_apply_of_support`: trace-preserving CPTP extension
  of `generalPetzMap Φ σ` agreeing with `generalPetzMap Φ σ` on `supp(Φ(σ))`.
* `lemma_2_5_petz_equality`: for density matrices `ρ, σ` with finite relative entropy
  (`SupportLE ρ σ`), `S(ρ ‖ σ) = S(Φ(ρ) ‖ Φ(σ))` holds iff there exists a recovery channel `Ψ`
  with `Ψ(Φ(ρ)) = ρ` and `Ψ(Φ(σ)) = σ`, and equality implies recovery by `generalPetzMap Φ σ`.
* `lemma_2_5_infinite_counterexample`: explicit 3-dimensional counterexample showing that the
  literal unrestricted `iff` fails when `S(ρ ‖ σ) = S(Φ(ρ) ‖ Φ(σ)) = ∞`.
-/

public section

open Matrix Finset Cslib.Quantum Filter Topology MeasureTheory
open scoped ComplexOrder ENNReal MatrixOrder

namespace Papers.arxiv_2209_02240

section PetzEquality

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α] [DecidableEq ι] [DecidableEq κ]

/-- Finite-sum helper for `Filter.Tendsto`. -/
private theorem tendsto_sum_finset {γ α' E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α'} (s : Finset γ) {f : γ → α' → E} {L : γ → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using h1.add h2

/-- Finite-sum helper for `Continuous`. -/
private theorem continuous_sum_finset {γ X E : Type*} [AddCommMonoid E] [TopologicalSpace X]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset γ) {f : γ → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    convert h1.add h2 using 1
    funext x
    exact Finset.sum_insert ha

/-- Finite-sum helper for `ContinuousOn`. -/
private theorem continuousOn_sum_finset {γ X E : Type*} [AddCommMonoid E] [TopologicalSpace X]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset γ) {S : Set X} {f : γ → X → E}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) : ContinuousOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    convert h1.add h2 using 1
    funext x
    exact Finset.sum_insert ha

/-- Finite-sum helper for `IntervalIntegrable`. -/
private theorem intervalIntegrable_sum_finset {γ E : Type*} [NormedAddCommGroup E]
    (s : Finset γ) {a b : ℝ} {f : γ → ℝ → E}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c t hc ih =>
    have h1 := hf c (Finset.mem_insert_self c t)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    convert h1.add h2 using 1
    funext x
    exact Finset.sum_insert hc

/-- Explicit Sylvester solution `Y_t` satisfying `σ * Y_t + t • (Y_t * ρ) = ρ` for PSD `ρ, σ`. -/
private noncomputable def sylvesterSol (t : ℝ) {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) : Matrix n n ℂ :=
  let U : Matrix n n ℂ := hρ.isHermitian.eigenvectorUnitary
  let V : Matrix n n ℂ := hσ.isHermitian.eigenvectorUnitary
  let a := hρ.isHermitian.eigenvalues
  let b := hσ.isHermitian.eigenvalues
  let C : Matrix n n ℂ := Vᴴ * ρ * U
  let M : Matrix n n ℂ := Matrix.of fun i j =>
    if b i + t * a j = 0 then 0 else C i j / ((b i + t * a j : ℝ) : ℂ)
  V * M * Uᴴ

/-- Eigenbasis right-multiplication identity `A * U = U * D` for Hermitian `A`. -/
private theorem mul_eigenvectorUnitary_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A * (hA.eigenvectorUnitary : Matrix n n ℂ) =
      (hA.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hU' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hA.spectral_theorem
  calc A * U = (U * D * Uᴴ) * U := by rw [hspec]
    _ = U * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = U * D := by rw [hU', Matrix.mul_one]

/-- Eigenbasis left-multiplication identity `Uᴴ * A = D * Uᴴ` for Hermitian `A`. -/
private theorem conjTranspose_eigenvectorUnitary_mul_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * A =
      Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hU' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hA.spectral_theorem
  calc Uᴴ * A = Uᴴ * (U * D * Uᴴ) := by rw [hspec]
    _ = (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = D * Uᴴ := by rw [hU', Matrix.one_mul]

/-- Entry identity `(Vᴴ * ρ * U) i j = a j * (Vᴴ * U) i j` in the eigenbases of `σ` and `ρ`. -/
private theorem eigenbasis_cross_entry {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (V : Matrix n n ℂ) (i j : n) :
    (Vᴴ * ρ * (hρ.eigenvectorUnitary : Matrix n n ℂ)) i j =
      ((hρ.eigenvalues j : ℝ) : ℂ) * (Vᴴ * (hρ.eigenvectorUnitary : Matrix n n ℂ)) i j := by
  rw [Matrix.mul_assoc, mul_eigenvectorUnitary_eq hρ, ← Matrix.mul_assoc, Matrix.mul_diagonal]
  simp [mul_comm]

/-- `sylvesterSol t hρ hσ` solves the Sylvester equation `σ Y + t (Y ρ) = ρ`. -/
private theorem sylvesterSol_eq {t : ℝ} (ht : 0 < t) {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    σ * sylvesterSol t hρ hσ + t • (sylvesterSol t hρ hσ * ρ) = ρ := by
  let U : Matrix n n ℂ := hρ.isHermitian.eigenvectorUnitary
  let V : Matrix n n ℂ := hσ.isHermitian.eigenvectorUnitary
  let a := hρ.isHermitian.eigenvalues
  let b := hσ.isHermitian.eigenvalues
  let D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ a)
  let E : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ b)
  let C : Matrix n n ℂ := Vᴴ * ρ * U
  let M : Matrix n n ℂ := Matrix.of fun i j =>
    if b i + t * a j = 0 then 0 else C i j / ((b i + t * a j : ℝ) : ℂ)
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hρ.isHermitian.eigenvectorUnitary
  have hV : V * Vᴴ = 1 := Unitary.coe_mul_star_self hσ.isHermitian.eigenvectorUnitary
  have hσV : σ * V = V * E := mul_eigenvectorUnitary_eq hσ.isHermitian
  have hUρ : Uᴴ * ρ = D * Uᴴ := conjTranspose_eigenvectorUnitary_mul_eq hρ.isHermitian
  have hCentry : ∀ i j, C i j = ((a j : ℝ) : ℂ) * (Vᴴ * U) i j := fun i j =>
    eigenbasis_cross_entry hρ.isHermitian V i j
  have hEM : E * M + t • (M * D) = C := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      E, D, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.real_smul, M, of_apply]
    by_cases hd : b i + t * a j = 0
    · have ha : a j = 0 := by nlinarith [hσ.eigenvalues_nonneg i, hρ.eigenvalues_nonneg j]
      simp [hCentry i j, ha]
    · simp only [hd, ite_false]
      have hnum : ((b i : ℂ) + (t : ℂ) * (a j : ℂ)) = ((b i + t * a j : ℝ) : ℂ) := by
        push_cast; rfl
      have hfactor : ((b i : ℂ) * (C i j / ((b i + t * a j : ℝ) : ℂ)) +
          (t : ℂ) * (C i j / ((b i + t * a j : ℝ) : ℂ) * (a j : ℂ))) =
          C i j * (((b i : ℂ) + (t : ℂ) * (a j : ℂ)) / ((b i + t * a j : ℝ) : ℂ)) := by
        ring
      rw [hfactor, hnum, div_self (Complex.ofReal_ne_zero.mpr hd), mul_one]
  calc σ * (V * M * Uᴴ) + t • (V * M * Uᴴ * ρ)
      = V * (E * M + t • (M * D)) * Uᴴ := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc σ V, hσV, hUρ]
        simp only [Matrix.mul_assoc]
    _ = V * (Vᴴ * ρ * U) * Uᴴ := by rw [hEM]
    _ = ρ := by
        simp only [← Matrix.mul_assoc, hV, Matrix.one_mul]
        rw [Matrix.mul_assoc, hU, Matrix.mul_one]

/-- `sylvesterSol t hρ hσ` attains `relativeEntropyResolvent t ρ σ`. -/
private theorem sylvesterSol_attains {t : ℝ} (ht : 0 < t) {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    2 * ((sylvesterSol t hρ hσ)ᴴ * ρ).trace.re -
      ((sylvesterSol t hρ hσ)ᴴ * (σ * sylvesterSol t hρ hσ +
        t • (sylvesterSol t hρ hσ * ρ))).trace.re =
      relativeEntropyResolvent t ρ σ := by
  let Y := sylvesterSol t hρ hσ
  have hYeq : σ * Y + t • (Y * ρ) = ρ := sylvesterSol_eq ht hρ hσ
  have hobj : 2 * (Yᴴ * ρ).trace.re - (Yᴴ * (σ * Y + t • (Y * ρ))).trace.re =
      (Yᴴ * ρ).trace.re := by
    rw [hYeq]; ring
  rw [hobj]
  let U : Matrix n n ℂ := hρ.isHermitian.eigenvectorUnitary
  let V : Matrix n n ℂ := hσ.isHermitian.eigenvectorUnitary
  let a := hρ.isHermitian.eigenvalues
  let b := hσ.isHermitian.eigenvalues
  let C : Matrix n n ℂ := Vᴴ * ρ * U
  let M : Matrix n n ℂ := Matrix.of fun i j =>
    if b i + t * a j = 0 then 0 else C i j / ((b i + t * a j : ℝ) : ℂ)
  have hYdef : Y = V * M * Uᴴ := rfl
  have htr : (Yᴴ * ρ).trace = (Mᴴ * C).trace := by
    have h1 : Yᴴ = U * Mᴴ * Vᴴ := by
      rw [hYdef, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    calc (Yᴴ * ρ).trace
        = (U * (Mᴴ * Vᴴ * ρ)).trace := by rw [h1]; simp only [Matrix.mul_assoc]
      _ = ((Mᴴ * Vᴴ * ρ) * U).trace := trace_mul_comm U _
      _ = (Mᴴ * C).trace := by simp only [C, Matrix.mul_assoc]
  rw [htr, relativeEntropyResolvent_eq_sum ht hρ hσ]
  have hCentry : ∀ i j, C i j = ((a j : ℝ) : ℂ) * (Vᴴ * U) i j := fun i j =>
    eigenbasis_cross_entry hρ.isHermitian V i j
  have htr_re : (Mᴴ * C).trace.re = ∑ j : n, ∑ i : n, (star (M i j) * C i j).re := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  rw [htr_re]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hW : (Uᴴ * V) j i = star ((Vᴴ * U) i j) := by
    have : Uᴴ * V = (Vᴴ * U)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [this, conjTranspose_apply]
  change (star (M i j) * C i j).re =
    a j ^ 2 * Complex.normSq ((Uᴴ * V) j i) / (b i + t * a j)
  by_cases hd : b i + t * a j = 0
  · have ha : a j = 0 := by nlinarith [hσ.eigenvalues_nonneg i, hρ.eigenvalues_nonneg j]
    have hM0 : M i j = 0 := by simp [M, hd]
    rw [hM0, ha]
    simp
  · have hMval : M i j = C i j / ((b i + t * a j : ℝ) : ℂ) := by simp [M, hd]
    rw [hMval]
    have hconj : star (C i j / ((b i + t * a j : ℝ) : ℂ)) * C i j =
        ((Complex.normSq (C i j) / (b i + t * a j) : ℝ) : ℂ) := by
      rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul',
        Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    rw [hconj, Complex.ofReal_re, hCentry i j, Complex.normSq_mul, Complex.normSq_ofReal, hW,
      Complex.star_def, Complex.normSq_conj, pow_two]

/-- First-order optimality: any maximizer `X` of the resolvent quadratic objective satisfies
`σ * X + t • (X * ρ) = ρ`. -/
private theorem sylvester_of_maximizes_resolvent {t : ℝ} (ht : 0 < t) {n : Type*} [Fintype n]
    [DecidableEq n] {ρ σ X : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hmax : 2 * (Xᴴ * ρ).trace.re - (Xᴴ * (σ * X + t • (X * ρ))).trace.re =
      relativeEntropyResolvent t ρ σ) :
    σ * X + t • (X * ρ) = ρ := by
  let R : Matrix n n ℂ := ρ - (σ * X + t • (X * ρ))
  have hQ_le : ∀ Z : Matrix n n ℂ, ∀ ε : ℝ,
      2 * ((X + ε • Z)ᴴ * ρ).trace.re -
        ((X + ε • Z)ᴴ * (σ * (X + ε • Z) + t • ((X + ε • Z) * ρ))).trace.re ≤
      2 * (Xᴴ * ρ).trace.re - (Xᴴ * (σ * X + t • (X * ρ))).trace.re := by
    intro Z ε
    rw [hmax]
    exact (relativeEntropyResolvent_isGreatest ht hρ hσ).2 ⟨X + ε • Z, rfl⟩
  have hzero : ∀ Z : Matrix n n ℂ, (Zᴴ * R).trace.re = 0 := by
    intro Z
    let a : ℝ := (Zᴴ * (σ * Z + t • (Z * ρ))).trace.re
    let b : ℝ := (Zᴴ * R).trace.re
    have hpoly : ∀ ε : ℝ, 2 * ε * b - ε ^ 2 * a ≤ 0 := by
      intro ε
      have hle := hQ_le Z ε
      have hsym1 : (Xᴴ * (σ * Z)).trace.re = (Zᴴ * (σ * X)).trace.re := by
        have h := congrArg Complex.re (trace_conjTranspose (Xᴴ * (σ * Z)))
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          hσ.isHermitian.eq, Complex.star_def, Complex.conj_re, Matrix.mul_assoc] at h
        exact h.symm
      have hsym2 : (Xᴴ * (Z * ρ)).trace.re = (Zᴴ * (X * ρ)).trace.re := by
        have h := congrArg Complex.re (trace_conjTranspose (Xᴴ * (Z * ρ)))
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          hρ.isHermitian.eq, Complex.star_def, Complex.conj_re] at h
        have htr2 : (ρ * Zᴴ * X).trace = (Zᴴ * (X * ρ)).trace := by
          calc (ρ * Zᴴ * X).trace = (ρ * (Zᴴ * X)).trace := by rw [Matrix.mul_assoc]
            _ = (Zᴴ * X * ρ).trace := trace_mul_comm ρ _
            _ = (Zᴴ * (X * ρ)).trace := by rw [Matrix.mul_assoc]
        rw [htr2] at h
        exact h.symm
      have hexp :
          2 * ((X + ε • Z)ᴴ * ρ).trace.re -
            ((X + ε • Z)ᴴ * (σ * (X + ε • Z) + t • ((X + ε • Z) * ρ))).trace.re -
          (2 * (Xᴴ * ρ).trace.re - (Xᴴ * (σ * X + t • (X * ρ))).trace.re) =
          2 * ε * b - ε ^ 2 * a := by
        have hsmul : ∀ (r : ℝ) (M : Matrix n n ℂ), (r • M).trace.re = r * M.trace.re :=
          fun r M => by rw [trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
        have hct : (X + ε • Z)ᴴ = Xᴴ + ε • Zᴴ := by
          ext i j; simp [conjTranspose_apply, Complex.real_smul]
        rw [hct]
        simp only [b, a, R, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul,
          Matrix.mul_smul, trace_add, trace_sub, Complex.add_re, Complex.sub_re, hsmul]
        rw [hsym1, hsym2]
        ring
      linarith
    by_contra hb
    have hε : ∃ ε : ℝ, 0 < 2 * ε * b - ε ^ 2 * a := by
      by_cases ha : a ≤ 0
      · refine ⟨b, ?_⟩
        nlinarith [sq_pos_of_ne_zero hb]
      · push Not at ha
        refine ⟨b / a, ?_⟩
        have hval : 2 * (b / a) * b - (b / a) ^ 2 * a = b ^ 2 / a := by
          field_simp [ha.ne']
          ring
        rw [hval]
        exact div_pos (sq_pos_of_ne_zero hb) ha
    rcases hε with ⟨ε, hε⟩
    linarith [hpoly ε]
  have hR0 : (Rᴴ * R).trace.re = 0 := hzero R
  have hhs : hilbertSchmidtNorm R = 0 := by
    have hsq : hilbertSchmidtNorm R ^ 2 = 0 := by rw [hilbertSchmidtNorm_sq, hR0]
    nlinarith [hilbertSchmidtNorm_nonneg R]
  have hReq : R = 0 := (hilbertSchmidtNorm_eq_zero_iff R).mp hhs
  exact (sub_eq_zero.mp hReq).symm

/-- Scalar integral evaluation `(2 / π) ∫_0^R a / (b + u^2 a) du → √(a / b)` as `R → ∞`
for `a ≥ 0, b > 0`. -/
private theorem tendsto_integral_resolvent_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Tendsto (fun R : ℝ => (2 / Real.pi) * ∫ u in (0 : ℝ)..R, a / (b + u ^ 2 * a))
      atTop (𝓝 (invSqrtFn b * Real.sqrt a)) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_div, intervalIntegral.integral_zero, mul_zero, Real.sqrt_zero]
    exact tendsto_const_nhds
  · let c : ℝ := Real.sqrt (a / b)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos ha_pos hb)
    have hceq : invSqrtFn b * Real.sqrt a = c := by
      simp only [c]
      rw [invSqrtFn_of_pos hb, Real.sqrt_div ha_pos.le, div_eq_inv_mul]
    rw [hceq]
    have hF : ∀ R : ℝ, ∫ u in (0 : ℝ)..R, a / (b + u ^ 2 * a) = c * Real.arctan (c * R) := by
      intro R
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt (fun x => c * Real.arctan (c * x)) (a / (b + u ^ 2 * a)) u := by
        intro u _
        have h1 : HasDerivAt (fun x => c * x) c u := by
          simpa using (hasDerivAt_id u).const_mul c
        have h2 : HasDerivAt (fun x => Real.arctan (c * x)) (1 / (1 + (c * u) ^ 2) * c) u :=
          (Real.hasDerivAt_arctan (c * u)).comp u h1
        have h3 : HasDerivAt (fun x => c * Real.arctan (c * x))
            (c * (1 / (1 + (c * u) ^ 2) * c)) u := h2.const_mul c
        have hval : c * (1 / (1 + (c * u) ^ 2) * c) = a / (b + u ^ 2 * a) := by
          have hcsq : c ^ 2 = a / b := Real.sq_sqrt (div_nonneg ha_pos.le hb.le)
          have hden : b + u ^ 2 * a ≠ 0 := by positivity
          have hden2 : 1 + (c * u) ^ 2 ≠ 0 := by positivity
          field_simp [hden, hden2, hb.ne']
          rw [hcsq]
          field_simp [hb.ne']
        rwa [hval] at h3
      have hcont : Continuous (fun u : ℝ => a / (b + u ^ 2 * a)) := by
        refine continuous_const.div
          (continuous_const.add ((continuous_pow 2).mul continuous_const)) ?_
        intro u
        positivity
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable _ _)
      simpa using hint
    simp_rw [hF]
    have hmul_top : Tendsto (fun R : ℝ => c * R) atTop atTop :=
      Tendsto.const_mul_atTop hc_pos tendsto_id
    have harctan : Tendsto (fun R : ℝ => Real.arctan (c * R)) atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hmul_top
    have hlim := harctan.const_mul ((2 / Real.pi) * c)
    convert hlim using 1
    · funext R; ring
    · field_simp [Real.pi_ne_zero]

/-- Entrywise limit `(2 / π) ∫_0^R sylvesterSol (u^2) hρ hσ du → σ^{-1/2} ρ^{1/2}` as `R → ∞`
whenever `SupportLE ρ σ`. -/
private theorem tendsto_integral_sylvesterSol {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hs : SupportLE ρ σ) (p q : n) :
    Tendsto (fun R : ℝ =>
        (2 / Real.pi : ℂ) * ∫ u in (0 : ℝ)..R, sylvesterSol (u ^ 2) hρ hσ p q)
      atTop (𝓝 ((matrixInvSqrt σ * CFC.sqrt ρ) p q)) := by
  let U : Matrix n n ℂ := hρ.isHermitian.eigenvectorUnitary
  let V : Matrix n n ℂ := hσ.isHermitian.eigenvectorUnitary
  let a := hρ.isHermitian.eigenvalues
  let b := hσ.isHermitian.eigenvalues
  have hCentry : ∀ i j, (Vᴴ * ρ * U) i j = ((a j : ℝ) : ℂ) * (Vᴴ * U) i j := fun i j =>
    eigenbasis_cross_entry hρ.isHermitian V i j
  have hspec_σ : matrixInvSqrt σ =
      V * Matrix.diagonal (RCLike.ofReal ∘ fun i => invSqrtFn (b i)) * Vᴴ :=
    matrixInvSqrt_spectral hσ.isHermitian
  have hspec_ρ : CFC.sqrt ρ =
      U * Matrix.diagonal (RCLike.ofReal ∘ fun j => Real.sqrt (a j)) * Uᴴ :=
    cfcSqrt_spectral hρ
  have hrhs : (matrixInvSqrt σ * CFC.sqrt ρ) p q =
      ∑ j : n, ∑ i : n,
        V p i * (Vᴴ * U) i j * Uᴴ j q * ((invSqrtFn (b i) * Real.sqrt (a j) : ℝ) : ℂ) := by
    let D1 : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ fun i => invSqrtFn (b i))
    let D2 : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ fun j => Real.sqrt (a j))
    let Mid : Matrix n n ℂ := D1 * (Vᴴ * U) * D2
    have hprod : matrixInvSqrt σ * CFC.sqrt ρ = V * Mid * Uᴴ := by
      rw [hspec_σ, hspec_ρ]
      simp only [Mid, D1, D2, Matrix.mul_assoc]
    rw [hprod]
    change ∑ j : n, (∑ i : n, V p i * Mid i j) * Uᴴ j q = _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hent : Mid i j =
        ((invSqrtFn (b i) : ℝ) : ℂ) * (Vᴴ * U) i j * ((Real.sqrt (a j) : ℝ) : ℂ) := by
      simp [Mid, D1, D2, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [hent]
    push_cast
    ring
  have hlhs_entry : ∀ u : ℝ, sylvesterSol (u ^ 2) hρ hσ p q =
      ∑ j : n, ∑ i : n,
        V p i * (Vᴴ * U) i j * Uᴴ j q *
          (((if b i = 0 then (0 : ℝ) else a j / (b i + u ^ 2 * a j)) : ℝ) : ℂ) := by
    intro u
    let M : Matrix n n ℂ := Matrix.of fun i j =>
      if b i + u ^ 2 * a j = 0 then 0 else (Vᴴ * ρ * U) i j / ((b i + u ^ 2 * a j : ℝ) : ℂ)
    change ∑ j : n, (∑ i : n, V p i * M i j) * Uᴴ j q = _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hMij : M i j =
        if b i + u ^ 2 * a j = 0 then 0 else (Vᴴ * ρ * U) i j / ((b i + u ^ 2 * a j : ℝ) : ℂ) :=
      rfl
    rw [hMij, hCentry i j]
    by_cases hbi : b i = 0
    · have hzero : a j * Complex.normSq ((Uᴴ * V) j i) = 0 :=
        eigenvalue_mul_overlap_eq_zero_of_supportLE hρ.isHermitian hσ.isHermitian hs j i hbi
      have hVU : (Vᴴ * U) i j = star ((Uᴴ * V) j i) := by
        have : Vᴴ * U = (Uᴴ * V)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
        rw [this, conjTranspose_apply]
      rcases mul_eq_zero.mp hzero with haj | hov
      · simp [hbi, haj]
      · have hUV0 : (Uᴴ * V) j i = 0 := Complex.normSq_eq_zero.mp hov
        simp [hbi, hVU, hUV0]
    · have hbi_pos : 0 < b i := lt_of_le_of_ne (hσ.eigenvalues_nonneg i) (Ne.symm hbi)
      have hden_pos : 0 < b i + u ^ 2 * a j := by
        have := hρ.eigenvalues_nonneg j
        positivity
      simp only [hbi, ite_false, hden_pos.ne']
      push_cast
      ring
  have hint_term : ∀ (i j : n) (R : ℝ),
      IntervalIntegrable (fun u : ℝ =>
        V p i * (Vᴴ * U) i j * Uᴴ j q *
          (((if b i = 0 then (0 : ℝ) else a j / (b i + u ^ 2 * a j)) : ℝ) : ℂ)) volume 0 R := by
    intro i j R
    by_cases hbi : b i = 0
    · simp only [hbi, ite_true, Complex.ofReal_zero, mul_zero]
      exact intervalIntegrable_const
    · simp only [hbi, ite_false]
      have hbi_pos : 0 < b i := lt_of_le_of_ne (hσ.eigenvalues_nonneg i) (Ne.symm hbi)
      have hcont : Continuous (fun u : ℝ => a j / (b i + u ^ 2 * a j)) := by
        refine continuous_const.div
          (continuous_const.add ((continuous_pow 2).mul continuous_const)) ?_
        intro u
        have := hρ.eigenvalues_nonneg j
        positivity
      exact ((Complex.continuous_ofReal.comp hcont).const_mul _).intervalIntegrable _ _
  have hsum_int : ∀ R : ℝ,
      (2 / Real.pi : ℂ) * ∫ u in (0 : ℝ)..R, sylvesterSol (u ^ 2) hρ hσ p q =
      ∑ j : n, ∑ i : n, V p i * (Vᴴ * U) i j * Uᴴ j q *
        (((2 / Real.pi) * ∫ u in (0 : ℝ)..R,
          if b i = 0 then (0 : ℝ) else a j / (b i + u ^ 2 * a j) : ℝ) : ℂ) := by
    intro R
    simp_rw [hlhs_entry]
    have h1 : (∫ u in (0 : ℝ)..R, ∑ j : n, ∑ i : n,
        V p i * (Vᴴ * U) i j * Uᴴ j q *
          (((if b i = 0 then (0 : ℝ) else a j / (b i + u ^ 2 * a j)) : ℝ) : ℂ)) =
        ∑ j : n, ∫ u in (0 : ℝ)..R, ∑ i : n,
          V p i * (Vᴴ * U) i j * Uᴴ j q *
            (((if b i = 0 then (0 : ℝ) else a j / (b i + u ^ 2 * a j)) : ℝ) : ℂ) :=
      intervalIntegral.integral_finsetSum fun j _ =>
        intervalIntegrable_sum_finset Finset.univ fun i _ => hint_term i j R
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : (∫ u in (0 : ℝ)..R, ∑ i : n,
        V p i * (Vᴴ * U) i j * Uᴴ j q *
          (((if b i = 0 then (0 : ℝ) else a j / (b i + u ^ 2 * a j)) : ℝ) : ℂ)) =
        ∑ i : n, ∫ u in (0 : ℝ)..R,
          V p i * (Vᴴ * U) i j * Uᴴ j q *
            (((if b i = 0 then (0 : ℝ) else a j / (b i + u ^ 2 * a j)) : ℝ) : ℂ) :=
      intervalIntegral.integral_finsetSum fun i _ => hint_term i j R
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    push_cast
    ring
  simp_rw [hsum_int]
  rw [hrhs]
  refine tendsto_sum_finset Finset.univ fun j _ => tendsto_sum_finset Finset.univ fun i _ => ?_
  by_cases hbi : b i = 0
  · simp only [hbi, ite_true, intervalIntegral.integral_zero, mul_zero, Complex.ofReal_zero]
    rw [invSqrtFn_of_nonpos (le_refl 0)]
    simp only [zero_mul, Complex.ofReal_zero, mul_zero]
    exact tendsto_const_nhds
  · simp only [hbi, ite_false]
    have hbi_pos : 0 < b i := lt_of_le_of_ne (hσ.eigenvalues_nonneg i) (Ne.symm hbi)
    have hreal := tendsto_integral_resolvent_sqrt (hρ.eigenvalues_nonneg j) hbi_pos
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).const_mul _

/-- Support inclusion implies `P_{supp(σ)} * ρ^{1/2} = ρ^{1/2}`. -/
theorem supportProj_mul_sqrt_of_supportLE {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hs : SupportLE ρ σ) :
    supportProj σ * CFC.sqrt ρ = CFC.sqrt ρ := by
  let U : Matrix n n ℂ := hρ.isHermitian.eigenvectorUnitary
  let V : Matrix n n ℂ := hσ.isHermitian.eigenvectorUnitary
  let a := hρ.isHermitian.eigenvalues
  let b := hσ.isHermitian.eigenvalues
  have hspec_P : supportProj σ =
      V * Matrix.diagonal (RCLike.ofReal ∘ fun i => supportFn (b i)) * Vᴴ :=
    supportProj_spectral hσ.isHermitian
  have hspec_ρ : CFC.sqrt ρ =
      U * Matrix.diagonal (RCLike.ofReal ∘ fun j => Real.sqrt (a j)) * Uᴴ :=
    cfcSqrt_spectral hρ
  have hV : V * Vᴴ = 1 := Unitary.coe_mul_star_self hσ.isHermitian.eigenvectorUnitary
  have hmid : Matrix.diagonal (RCLike.ofReal ∘ fun i => supportFn (b i)) *
      (Vᴴ * U * Matrix.diagonal (RCLike.ofReal ∘ fun j => Real.sqrt (a j))) =
      Vᴴ * U * Matrix.diagonal (RCLike.ofReal ∘ fun j => Real.sqrt (a j)) := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal]
    by_cases hbi : 0 < b i
    · rw [supportFn_of_pos hbi]; simp
    · have hbi0 : b i = 0 := le_antisymm (not_lt.mp hbi) (hσ.eigenvalues_nonneg i)
      rw [supportFn_of_nonpos hbi0.le]
      have hzero : a j * Complex.normSq ((Uᴴ * V) j i) = 0 :=
        eigenvalue_mul_overlap_eq_zero_of_supportLE hρ.isHermitian hσ.isHermitian hs j i hbi0
      have hVU : (Vᴴ * U) i j = star ((Uᴴ * V) j i) := by
        have : Vᴴ * U = (Uᴴ * V)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
        rw [this, conjTranspose_apply]
      rcases mul_eq_zero.mp hzero with haj | hov
      · simp [haj]
      · have hUV0 : (Uᴴ * V) j i = 0 := Complex.normSq_eq_zero.mp hov
        simp [hVU, hUV0]
  calc supportProj σ * CFC.sqrt ρ
      = V * (Matrix.diagonal (RCLike.ofReal ∘ fun i => supportFn (b i)) *
          (Vᴴ * U * Matrix.diagonal (RCLike.ofReal ∘ fun j => Real.sqrt (a j)))) * Uᴴ := by
        rw [hspec_P, hspec_ρ]; simp only [Matrix.mul_assoc]
    _ = V * (Vᴴ * U * Matrix.diagonal (RCLike.ofReal ∘ fun j => Real.sqrt (a j))) * Uᴴ := by
        rw [hmid]
    _ = (V * Vᴴ) * (U * Matrix.diagonal (RCLike.ofReal ∘ fun j => Real.sqrt (a j)) * Uᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = CFC.sqrt ρ := by rw [hV, Matrix.one_mul, ← hspec_ρ]

/-- Any solution `X` of `σ X + t (X ρ) = ρ` agrees with `sylvesterSol t hρ hσ` after left
multiplication by `supportProj σ`. -/
private theorem supportProj_mul_eq_sylvesterSol {t : ℝ} (ht : 0 < t) {n : Type*} [Fintype n]
    [DecidableEq n] {ρ σ X : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hs : SupportLE ρ σ) (hX : σ * X + t • (X * ρ) = ρ) :
    supportProj σ * X = sylvesterSol t hρ hσ := by
  let U : Matrix n n ℂ := hρ.isHermitian.eigenvectorUnitary
  let V : Matrix n n ℂ := hσ.isHermitian.eigenvectorUnitary
  let a := hρ.isHermitian.eigenvalues
  let b := hσ.isHermitian.eigenvalues
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hρ.isHermitian.eigenvectorUnitary
  have hVσ : Vᴴ * σ = Matrix.diagonal (RCLike.ofReal ∘ b) * Vᴴ :=
    conjTranspose_eigenvectorUnitary_mul_eq hσ.isHermitian
  have hρU : ρ * U = U * Matrix.diagonal (RCLike.ofReal ∘ a) :=
    mul_eigenvectorUnitary_eq hρ.isHermitian
  have hspec_P : supportProj σ =
      V * Matrix.diagonal (RCLike.ofReal ∘ fun i => supportFn (b i)) * Vᴴ :=
    supportProj_spectral hσ.isHermitian
  have hconj : Vᴴ * (σ * X + t • (X * ρ)) * U = Vᴴ * ρ * U := by rw [hX]
  have hentry : ∀ i j, ((b i + t * a j : ℝ) : ℂ) * (Vᴴ * X * U) i j = (Vᴴ * ρ * U) i j := by
    intro i j
    have hij := congrFun (congrFun hconj i) j
    have hrew : Vᴴ * (σ * X + t • (X * ρ)) * U =
        Matrix.diagonal (RCLike.ofReal ∘ b) * (Vᴴ * X * U) +
          t • ((Vᴴ * X * U) * Matrix.diagonal (RCLike.ofReal ∘ a)) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᴴ σ, hVσ, hρU]
      simp only [Matrix.mul_assoc]
    rw [hrew] at hij
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.real_smul] at hij
    convert hij using 1
    push_cast
    ring
  have hMeq : Matrix.diagonal (RCLike.ofReal ∘ fun i => supportFn (b i)) * (Vᴴ * X * U) =
      Matrix.of fun i j =>
        if b i + t * a j = 0 then 0 else (Vᴴ * ρ * U) i j / ((b i + t * a j : ℝ) : ℂ) := by
    ext i j
    simp only [Matrix.diagonal_mul, of_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    by_cases hbi : 0 < b i
    · have hden : 0 < b i + t * a j := by
        have := hρ.eigenvalues_nonneg j
        positivity
      rw [supportFn_of_pos hbi]
      simp only [Complex.ofReal_one, one_mul, hden.ne', ite_false]
      rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hden.ne'), mul_comm]
      exact hentry i j
    · have hbi0 : b i = 0 := le_antisymm (not_lt.mp hbi) (hσ.eigenvalues_nonneg i)
      rw [supportFn_of_nonpos hbi0.le]
      simp only [Complex.ofReal_zero, zero_mul]
      have hC0 : (Vᴴ * ρ * U) i j = 0 := by
        rw [eigenbasis_cross_entry hρ.isHermitian V i j]
        have hzero : a j * Complex.normSq ((Uᴴ * V) j i) = 0 :=
          eigenvalue_mul_overlap_eq_zero_of_supportLE hρ.isHermitian hσ.isHermitian hs j i hbi0
        have hVU : (Vᴴ * U) i j = star ((Uᴴ * V) j i) := by
          have : Vᴴ * U = (Uᴴ * V)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
          rw [this, conjTranspose_apply]
        rcases mul_eq_zero.mp hzero with haj | hov
        · change ((a j : ℝ) : ℂ) * (Vᴴ * U) i j = 0
          simp [haj]
        · have hUV0 : (Uᴴ * V) j i = 0 := Complex.normSq_eq_zero.mp hov
          change ((a j : ℝ) : ℂ) * (Vᴴ * U) i j = 0
          simp [hVU, hUV0]
      split_ifs <;> simp [hC0]
  calc supportProj σ * X
      = supportProj σ * X * (U * Uᴴ) := by rw [hU, Matrix.mul_one]
    _ = V * (Matrix.diagonal (RCLike.ofReal ∘ fun i => supportFn (b i)) * (Vᴴ * X * U)) * Uᴴ := by
        rw [hspec_P]; simp only [Matrix.mul_assoc]
    _ = sylvesterSol t hρ hσ := by
        rw [hMeq]; rfl

/-- Continuity of `s ↦ relativeEntropyResolvent (s / (1 - s)) A B` on `(0, 1)`. -/
private theorem continuousOn_resolvent_Ioo {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ContinuousOn (fun s : ℝ => relativeEntropyResolvent (s / (1 - s)) A B) (Set.Ioo 0 1) := by
  let F : ℝ → ℝ := fun s =>
    ∑ j, ∑ i, hA.isHermitian.eigenvalues j ^ 2 *
      Complex.normSq (((hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
        (hB.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) j i) /
      (hB.isHermitian.eigenvalues i + (s / (1 - s)) * hA.isHermitian.eigenvalues j)
  have hF_eq : Set.EqOn (fun s => relativeEntropyResolvent (s / (1 - s)) A B) F
      (Set.Ioo 0 1) := fun s hs_mem =>
    relativeEntropyResolvent_eq_sum (div_pos hs_mem.1 (sub_pos.mpr hs_mem.2)) hA hB
  refine ContinuousOn.congr ?_ hF_eq
  refine continuousOn_sum_finset Finset.univ fun j _ =>
    continuousOn_sum_finset Finset.univ fun i _ => ?_
  by_cases haj : hA.isHermitian.eigenvalues j = 0
  · simp only [haj, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div]
    exact continuousOn_const
  · have haj_pos : 0 < hA.isHermitian.eigenvalues j :=
      lt_of_le_of_ne (hA.eigenvalues_nonneg j) (Ne.symm haj)
    refine continuousOn_const.div ?_ ?_
    · refine continuousOn_const.add ?_
      refine (continuousOn_id.div (continuousOn_const.sub continuousOn_id) ?_).mul
        continuousOn_const
      intro s hs_mem
      dsimp
      linarith [hs_mem.2]
    · intro s hs_mem
      have ht : 0 < s / (1 - s) := div_pos hs_mem.1 (sub_pos.mpr hs_mem.2)
      have hbi := hB.eigenvalues_nonneg i
      positivity

/-- A positive semidefinite matrix with trace zero is zero. -/
private theorem eq_zero_of_posSemidef_trace_eq_zero {n : Type*} [Fintype n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (htr : M.trace = 0) : M = 0 := by
  classical
  have h0 := hM.isHermitian.trace_eq_sum_eigenvalues
  rw [htr] at h0
  have hsum0 : ∑ i : n, hM.isHermitian.eigenvalues i = 0 := by
    have hre := congrArg Complex.re h0
    simpa [Complex.re_sum] using hre.symm
  have heig0 : ∀ i : n, hM.isHermitian.eigenvalues i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hM.eigenvalues_nonneg j).mp hsum0 i
      (Finset.mem_univ i)
  have hsp := hM.isHermitian.spectral_theorem
  have hdiag0 :
      Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hM.isHermitian.eigenvalues) =
        (0 : Matrix n n ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [h, heig0]
  rw [hdiag0] at hsp
  simpa using hsp

/-- The general Petz recovery map `generalPetzMap Φ σ` always recovers `σ`: `Φ̂_σ(Φ(σ)) = σ`. -/
theorem generalPetzMap_apply_self (Φ : QuantumChannel ι κ α) {σ : Matrix ι ι ℂ}
    (hσ : σ.PosSemidef) :
    generalPetzMap Φ σ (Φ.apply σ) = σ := by
  rw [generalPetzMap_eq]
  have hΦσ : (Φ.apply σ).PosSemidef := Φ.posSemidef_apply hσ
  rw [matrixInvSqrt_mul_self_mul_matrixInvSqrt hΦσ]
  have hle : CFC.sqrt σ * Φ.adjoint (supportProj (Φ.apply σ)) * CFC.sqrt σ ≤ σ := by
    have h1 : Φ.adjoint (supportProj (Φ.apply σ)) ≤ 1 := by
      simpa only [Φ.adjoint_one] using Φ.adjoint_mono (supportProj_le_one hΦσ)
    have hdiff : (1 - Φ.adjoint (supportProj (Φ.apply σ))).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h1)
    have hconj := hdiff.mul_mul_conjTranspose_same (CFC.sqrt σ)
    have hσs : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
    rw [hσs, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      CFC.sqrt_mul_sqrt_self σ hσ.nonneg] at hconj
    exact sub_nonneg.mp hconj.nonneg
  have hdiff : (σ - CFC.sqrt σ * Φ.adjoint (supportProj (Φ.apply σ)) * CFC.sqrt σ).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hle)
  have htr : (σ - CFC.sqrt σ * Φ.adjoint (supportProj (Φ.apply σ)) * CFC.sqrt σ).trace = 0 := by
    rw [trace_sub]
    have htr2 : (CFC.sqrt σ * Φ.adjoint (supportProj (Φ.apply σ)) * CFC.sqrt σ).trace =
        σ.trace := by
      calc (CFC.sqrt σ * Φ.adjoint (supportProj (Φ.apply σ)) * CFC.sqrt σ).trace
          = (CFC.sqrt σ * CFC.sqrt σ * Φ.adjoint (supportProj (Φ.apply σ))).trace := by
            rw [trace_mul_comm _ (CFC.sqrt σ), Matrix.mul_assoc]
        _ = (σ * Φ.adjoint (supportProj (Φ.apply σ))).trace := by
            rw [CFC.sqrt_mul_sqrt_self σ hσ.nonneg]
        _ = (Φ.apply σ * supportProj (Φ.apply σ)).trace := (Φ.trace_apply_mul _ _).symm
        _ = (Φ.apply σ).trace := by rw [self_mul_supportProj_eq hΦσ]
        _ = σ.trace := Φ.trace_apply σ
    rw [htr2, sub_self]
  exact (sub_eq_zero.mp (eq_zero_of_posSemidef_trace_eq_zero hdiff htr)).symm

/-- Canonical witness element of `ι` whenever `ι` carries a density matrix. -/
private noncomputable def witnessOfDensity {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) : ι :=
  Classical.choice (by
    by_contra h
    rw [not_nonempty_iff] at h
    have htr := hσ.trace_eq_one
    simp [Matrix.trace] at htr)

/-- Extend the general Petz map `generalPetzMap Φ σ` outside `supp(Φ(σ))` to a genuine
trace-preserving `QuantumChannel κ ι (α ⊕ κ)` that agrees with `generalPetzMap Φ σ` on all
matrices supported in `supp(Φ(σ))`. -/
noncomputable def generalPetzChannel (Φ : QuantumChannel ι κ α) {σ : Matrix ι ι ℂ}
    (hσ : IsDensityMatrix σ) : QuantumChannel κ ι (α ⊕ κ) where
  kraus
    | Sum.inl a => CFC.sqrt σ * (Φ.kraus a)ᴴ * matrixInvSqrt (Φ.apply σ)
    | Sum.inr k =>
      Matrix.of fun i j => if i = witnessOfDensity hσ then (1 - supportProj (Φ.apply σ)) k j else 0
  trace_preserving := by
    have hΦσ : (Φ.apply σ).PosSemidef := Φ.posSemidef_apply hσ.posSemidef
    have hP_proj : (1 - supportProj (Φ.apply σ))ᴴ * (1 - supportProj (Φ.apply σ)) =
        1 - supportProj (Φ.apply σ) := by
      have hPh : (supportProj (Φ.apply σ))ᴴ = supportProj (Φ.apply σ) :=
        (posSemidef_supportProj _).isHermitian.eq
      rw [conjTranspose_sub, conjTranspose_one, hPh, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_one, supportProj_mul_self hΦσ]
      abel
    rw [Fintype.sum_sum_type]
    have hleft : ∑ a : α,
        (CFC.sqrt σ * (Φ.kraus a)ᴴ * matrixInvSqrt (Φ.apply σ))ᴴ *
          (CFC.sqrt σ * (Φ.kraus a)ᴴ * matrixInvSqrt (Φ.apply σ)) =
        supportProj (Φ.apply σ) := by
      have hσs : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
      have hinv : (matrixInvSqrt (Φ.apply σ))ᴴ = matrixInvSqrt (Φ.apply σ) :=
        (isHermitian_matrixInvSqrt _).eq
      calc ∑ a : α,
              (CFC.sqrt σ * (Φ.kraus a)ᴴ * matrixInvSqrt (Φ.apply σ))ᴴ *
                (CFC.sqrt σ * (Φ.kraus a)ᴴ * matrixInvSqrt (Φ.apply σ))
          = ∑ a : α,
              matrixInvSqrt (Φ.apply σ) * (Φ.kraus a * σ * (Φ.kraus a)ᴴ) *
                matrixInvSqrt (Φ.apply σ) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, hσs, hinv, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (CFC.sqrt σ) (CFC.sqrt σ),
              CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg]
        _ = matrixInvSqrt (Φ.apply σ) * Φ.apply σ * matrixInvSqrt (Φ.apply σ) := by
            rw [Φ.apply_eq_sum, Matrix.mul_sum, Finset.sum_mul]
        _ = supportProj (Φ.apply σ) := matrixInvSqrt_mul_self_mul_matrixInvSqrt hΦσ
    have hright : ∑ k : κ,
        (Matrix.of fun i j =>
          if i = witnessOfDensity hσ then (1 - supportProj (Φ.apply σ)) k j else 0)ᴴ *
        (Matrix.of fun i j =>
          if i = witnessOfDensity hσ then (1 - supportProj (Φ.apply σ)) k j else 0) =
        1 - supportProj (Φ.apply σ) := by
      conv_rhs => rw [← hP_proj]
      ext j₁ j₂
      let Q : Matrix κ κ ℂ := 1 - supportProj (Φ.apply σ)
      change (∑ k : κ,
          (Matrix.of fun i j => if i = witnessOfDensity hσ then Q k j else 0)ᴴ *
          (Matrix.of fun i j => if i = witnessOfDensity hσ then Q k j else 0)) j₁ j₂ =
        (Qᴴ * Q) j₁ j₂
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single (witnessOfDensity hσ)]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    rw [hleft, hright, add_sub_cancel]

/-- `generalPetzChannel Φ hσ` agrees with `generalPetzMap Φ σ` on any matrix `X` supported inside
`supp(Φ(σ))` (i.e., satisfying `supportProj (Φ.apply σ) * X = X`). -/
theorem generalPetzChannel_apply_of_support (Φ : QuantumChannel ι κ α) {σ : Matrix ι ι ℂ}
    (hσ : IsDensityMatrix σ) {X : Matrix κ κ ℂ}
    (hX : supportProj (Φ.apply σ) * X = X) :
    (generalPetzChannel Φ hσ).apply X = generalPetzMap Φ σ X := by
  rw [QuantumChannel.apply_eq_sum, generalPetzMap_eq, QuantumChannel.adjoint_eq_sum]
  rw [Fintype.sum_sum_type]
  have hzero : ∀ k : κ,
      (Matrix.of fun i j =>
        if i = witnessOfDensity hσ then (1 - supportProj (Φ.apply σ)) k j else 0) * X = 0 := by
    intro k
    have hP0 : (1 - supportProj (Φ.apply σ)) * X = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hX, sub_self]
    ext i j
    simp only [Matrix.mul_apply, of_apply, Matrix.zero_apply]
    split_ifs with hi
    · simpa [Matrix.mul_apply] using congrFun (congrFun hP0 k) j
    · simp
  have hright0 : ∑ k : κ,
      (generalPetzChannel Φ hσ).kraus (Sum.inr k) * X *
        ((generalPetzChannel Φ hσ).kraus (Sum.inr k))ᴴ = 0 :=
    Finset.sum_eq_zero fun k _ => by
      change (Matrix.of fun i j =>
          if i = witnessOfDensity hσ then (1 - supportProj (Φ.apply σ)) k j else 0) * X * _ = 0
      rw [hzero k, Matrix.zero_mul]
  rw [hright0, add_zero]
  have hσs : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
  have hinv : (matrixInvSqrt (Φ.apply σ))ᴴ = matrixInvSqrt (Φ.apply σ) :=
    (isHermitian_matrixInvSqrt _).eq
  rw [Matrix.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (CFC.sqrt σ * (Φ.kraus a)ᴴ * matrixInvSqrt (Φ.apply σ)) * X *
      (CFC.sqrt σ * (Φ.kraus a)ᴴ * matrixInvSqrt (Φ.apply σ))ᴴ = _
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hσs, hinv, Matrix.mul_assoc]

/-- **Lemma 2.5** (Petz 1996, `main.tex` L513–529):
For density matrices `ρ, σ` with finite relative entropy (`SupportLE ρ σ`) and any quantum channel
`Φ`, `S(ρ ‖ σ) = S(Φ(ρ) ‖ Φ(σ))` holds if and only if there exists a recovery channel `Ψ` with
`Ψ(Φ(ρ)) = ρ` and `Ψ(Φ(σ)) = σ`. Moreover, when equality holds, the explicit Petz recovery map
`generalPetzMap Φ σ` (extended to `generalPetzChannel Φ hσ`) recovers both `ρ` and `σ`. -/
theorem lemma_2_5_petz_equality (Φ : QuantumChannel ι κ α) {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hs : SupportLE ρ σ) :
    (relativeEntropy ρ σ = relativeEntropy (Φ.apply ρ) (Φ.apply σ) ↔
      ∃ (β : Type) (_ : Fintype β) (Ψ : QuantumChannel κ ι β),
        Ψ.apply (Φ.apply ρ) = ρ ∧ Ψ.apply (Φ.apply σ) = σ) ∧
    (relativeEntropy ρ σ = relativeEntropy (Φ.apply ρ) (Φ.apply σ) →
      generalPetzMap Φ σ (Φ.apply ρ) = ρ ∧ generalPetzMap Φ σ (Φ.apply σ) = σ) := by
  have hΦρ : IsDensityMatrix (Φ.apply ρ) := Φ.isDensityMatrix_apply hρ
  have hΦσ : IsDensityMatrix (Φ.apply σ) := Φ.isDensityMatrix_apply hσ
  have hΦs : SupportLE (Φ.apply ρ) (Φ.apply σ) := supportLE_apply Φ hs hσ.posSemidef
  have hforward : relativeEntropy ρ σ = relativeEntropy (Φ.apply ρ) (Φ.apply σ) →
      generalPetzMap Φ σ (Φ.apply ρ) = ρ ∧ generalPetzMap Φ σ (Φ.apply σ) = σ := by
    intro heq
    refine ⟨?_, generalPetzMap_apply_self Φ hσ.posSemidef⟩
    have hreal_eq : relativeEntropyReal ρ σ = relativeEntropyReal (Φ.apply ρ) (Φ.apply σ) := by
      rw [relativeEntropy_of_supportLE hs, relativeEntropy_of_supportLE hΦs] at heq
      exact WithTop.coe_injective heq
    obtain ⟨hi1, he1⟩ := relativeEntropyReal_resolventIntegral hρ.posSemidef hσ.posSemidef hs
    obtain ⟨hi2, he2⟩ := relativeEntropyReal_resolventIntegral hΦρ.posSemidef hΦσ.posSemidef hΦs
    let g : ℝ → ℝ := fun s =>
      (relativeEntropyResolvent (s / (1 - s)) ρ σ -
        relativeEntropyResolvent (s / (1 - s)) (Φ.apply ρ) (Φ.apply σ)) / (1 - s) ^ 2
    have hg_int_zero : (∫ s in (0 : ℝ)..1, g s) = 0 := by
      have hsub : (∫ s in (0 : ℝ)..1,
          ((relativeEntropyResolvent (s / (1 - s)) ρ σ - (1 - s) * ρ.trace.re) / (1 - s) ^ 2 -
          (relativeEntropyResolvent (s / (1 - s)) (Φ.apply ρ) (Φ.apply σ) -
            (1 - s) * (Φ.apply ρ).trace.re) / (1 - s) ^ 2)) = 0 := by
        rw [intervalIntegral.integral_sub hi1 hi2, he1, he2, hreal_eq, sub_self]
      have hcongr : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          ((relativeEntropyResolvent (s / (1 - s)) ρ σ - (1 - s) * ρ.trace.re) / (1 - s) ^ 2 -
            (relativeEntropyResolvent (s / (1 - s)) (Φ.apply ρ) (Φ.apply σ) -
              (1 - s) * (Φ.apply ρ).trace.re) / (1 - s) ^ 2) = g s := by
        intro s _
        rw [Φ.trace_apply ρ]
        simp only [g]
        ring
      rw [← intervalIntegral.integral_congr_Ioo_of_le zero_le_one hcongr]
      exact hsub
    have hR_le : ∀ t : ℝ, 0 < t →
        relativeEntropyResolvent t (Φ.apply ρ) (Φ.apply σ) ≤ relativeEntropyResolvent t ρ σ := by
      intro t ht
      obtain ⟨hmem, _⟩ :=
        relativeEntropyResolvent_isGreatest ht hΦρ.posSemidef hΦσ.posSemidef
      rcases hmem with ⟨Y, hY⟩
      rw [← hY]
      exact (resolvent_objective_le_adjoint Φ ht hρ.posSemidef hσ.posSemidef Y).trans
        ((relativeEntropyResolvent_isGreatest ht hρ.posSemidef hσ.posSemidef).2 ⟨Φ.adjoint Y, rfl⟩)
    have hg_nonneg : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g s := by
      intro s hs_mem
      have ht : 0 < s / (1 - s) := div_pos hs_mem.1 (sub_pos.mpr hs_mem.2)
      exact div_nonneg (sub_nonneg.mpr (hR_le _ ht)) (sq_nonneg _)
    have hg_cont : ContinuousOn g (Set.Ioo 0 1) := by
      refine ((continuousOn_resolvent_Ioo hρ.posSemidef hσ.posSemidef).sub
        (continuousOn_resolvent_Ioo hΦρ.posSemidef hΦσ.posSemidef)).div ?_ ?_
      · exact (continuousOn_const.sub continuousOn_id).pow 2
      · intro s hs_mem; exact pow_ne_zero 2 (by linarith [hs_mem.2])
    have hg_zero_on : ∀ s ∈ Set.Ioo (0 : ℝ) 1, g s = 0 := by
      intro s hs_mem
      by_contra hne
      have hpos : 0 < g s := lt_of_le_of_ne (hg_nonneg s hs_mem) (Ne.symm hne)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_Ioo s hs_mem
      have hcont_at : ContinuousAt g s := hg_cont.continuousAt (isOpen_Ioo.mem_nhds hs_mem)
      obtain ⟨η, hη_pos, hη_gt⟩ := Metric.continuousAt_iff.mp hcont_at (g s / 2) (half_pos hpos)
      let r : ℝ := min (δ / 2) (η / 2)
      have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos hη_pos)
      have hsub_Ioo : Set.Icc (s - r) (s + r) ⊆ Set.Ioo 0 1 := by
        intro x hx
        refine hδ_sub ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have : r ≤ δ / 2 := min_le_left _ _
        constructor <;> linarith [hx.1, hx.2]
      have hg_int : IntervalIntegrable g volume 0 1 := by
        have h12 := hi1.sub hi2
        refine (intervalIntegrable_congr_uIoo ?_).mp h12
        rw [Set.uIoo_of_le zero_le_one]
        intro x _
        rw [Φ.trace_apply ρ]
        simp only [g]; ring
      have hsr0 : (0 : ℝ) ≤ s - r := (hsub_Ioo ⟨le_refl _, by linarith⟩).1.le
      have hsr1 : s + r ≤ 1 := (hsub_Ioo ⟨by linarith, le_refl _⟩).2.le
      have hmem_l : s - r ∈ Set.uIcc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le zero_le_one]; exact ⟨hsr0, by linarith⟩
      have hmem_r : s + r ∈ Set.uIcc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le zero_le_one]; exact ⟨by linarith, hsr1⟩
      have hi_0l : IntervalIntegrable g volume 0 (s - r) :=
        hg_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem_l)
      have hi_lr : IntervalIntegrable g volume (s - r) (s + r) :=
        hg_int.mono_set (Set.uIcc_subset_uIcc hmem_l hmem_r)
      have hi_0r : IntervalIntegrable g volume 0 (s + r) :=
        hg_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem_r)
      have hi_r1 : IntervalIntegrable g volume (s + r) 1 :=
        hg_int.mono_set (Set.uIcc_subset_uIcc hmem_r Set.right_mem_uIcc)
      have hsplit1 : (∫ x in (0 : ℝ)..(s - r), g x) + (∫ x in (s - r)..(s + r), g x) =
          ∫ x in (0 : ℝ)..(s + r), g x :=
        intervalIntegral.integral_add_adjacent_intervals hi_0l hi_lr
      have hsplit2 : (∫ x in (0 : ℝ)..(s + r), g x) + (∫ x in (s + r)..1, g x) =
          ∫ x in (0 : ℝ)..1, g x :=
        intervalIntegral.integral_add_adjacent_intervals hi_0r hi_r1
      have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..(s - r), g x := by
        have h0 := intervalIntegral.integral_mono_on_of_le_Ioo hsr0 intervalIntegrable_const hi_0l
          (fun x hx => hg_nonneg x ⟨hx.1, by linarith [hx.2]⟩)
        simpa using h0
      have hnn3 : 0 ≤ ∫ x in (s + r)..1, g x := by
        have h0 := intervalIntegral.integral_mono_on_of_le_Ioo hsr1 intervalIntegrable_const hi_r1
          (fun x hx => hg_nonneg x ⟨by linarith [hx.1], hx.2⟩)
        simpa using h0
      have hmid_pos : (g s / 2) * (2 * r) ≤ ∫ x in (s - r)..(s + r), g x := by
        have hlo : ∀ x ∈ Set.Ioo (s - r) (s + r), g s / 2 ≤ g x := by
          intro x hx
          have hdist : dist x s < η := by
            rw [Real.dist_eq, abs_lt]
            have : r ≤ η / 2 := min_le_right _ _
            constructor <;> linarith [hx.1, hx.2]
          have hgx := hη_gt hdist
          rw [Real.dist_eq, abs_lt] at hgx
          linarith
        have hle := intervalIntegral.integral_mono_on_of_le_Ioo (by linarith)
          intervalIntegrable_const hi_lr hlo
        calc (g s / 2) * (2 * r) = ∫ _ in (s - r)..(s + r), g s / 2 := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          _ ≤ ∫ x in (s - r)..(s + r), g x := hle
      linarith [mul_pos (half_pos hpos) (mul_pos two_pos hr_pos)]
    have hR_eq : ∀ t : ℝ, 0 < t →
        relativeEntropyResolvent t (Φ.apply ρ) (Φ.apply σ) = relativeEntropyResolvent t ρ σ := by
      intro t ht
      let s : ℝ := t / (1 + t)
      have hs_mem : s ∈ Set.Ioo (0 : ℝ) 1 := by
        refine ⟨div_pos ht (by linarith), ?_⟩
        rw [div_lt_one (by linarith)]
        linarith
      have hst : s / (1 - s) = t := by
        simp only [s]
        have h1t : 1 + t ≠ 0 := by linarith
        field_simp [h1t]
        ring
      have hg0 := hg_zero_on s hs_mem
      simp only [g, hst] at hg0
      have hden : (1 - s) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hs_mem.2])
      have hsub0 : relativeEntropyResolvent t ρ σ -
          relativeEntropyResolvent t (Φ.apply ρ) (Φ.apply σ) = 0 :=
        (div_eq_zero_iff.mp hg0).resolve_right hden
      linarith
    have hsol_eq : ∀ t : ℝ, 0 < t →
        supportProj σ * Φ.adjoint (sylvesterSol t hΦρ.posSemidef hΦσ.posSemidef) =
          sylvesterSol t hρ.posSemidef hσ.posSemidef := by
      intro t ht
      let Yt := sylvesterSol t hΦρ.posSemidef hΦσ.posSemidef
      have h1 : 2 * (Ytᴴ * Φ.apply ρ).trace.re -
          (Ytᴴ * (Φ.apply σ * Yt + t • (Yt * Φ.apply ρ))).trace.re =
          relativeEntropyResolvent t ρ σ := by
        rw [sylvesterSol_attains ht hΦρ.posSemidef hΦσ.posSemidef, hR_eq t ht]
      have h2 := resolvent_objective_le_adjoint Φ ht hρ.posSemidef hσ.posSemidef Yt
      have h3 := (relativeEntropyResolvent_isGreatest ht hρ.posSemidef hσ.posSemidef).2
        ⟨Φ.adjoint Yt, rfl⟩
      have hmax : 2 * ((Φ.adjoint Yt)ᴴ * ρ).trace.re -
          ((Φ.adjoint Yt)ᴴ * (σ * Φ.adjoint Yt + t • (Φ.adjoint Yt * ρ))).trace.re =
          relativeEntropyResolvent t ρ σ := le_antisymm h3 (h1 ▸ h2)
      have hsylv := sylvester_of_maximizes_resolvent ht hρ.posSemidef hσ.posSemidef hmax
      exact supportProj_mul_eq_sylvesterSol ht hρ.posSemidef hσ.posSemidef hs hsylv
    let K : Matrix κ κ ℂ := matrixInvSqrt (Φ.apply σ) * CFC.sqrt (Φ.apply ρ)
    have hPK : supportProj σ * Φ.adjoint K = matrixInvSqrt σ * CFC.sqrt ρ := by
      ext p q
      have hlim_rhs := tendsto_integral_sylvesterSol hρ.posSemidef hσ.posSemidef hs p q
      let coeff (k₁ k₂ : κ) : ℂ :=
        ∑ r : ι, supportProj σ p r * ∑ a : α, (Φ.kraus a)ᴴ r k₁ * Φ.kraus a k₂ q
      have hlin_entry : ∀ M : Matrix κ κ ℂ,
          (supportProj σ * Φ.adjoint M) p q = ∑ k₁ : κ, ∑ k₂ : κ, coeff k₁ k₂ * M k₁ k₂ := by
        intro M
        rw [Φ.adjoint_eq_sum]
        simp only [Matrix.mul_apply, Matrix.sum_apply, coeff]
        calc ∑ r : ι, supportProj σ p r *
                ∑ a : α, ∑ k₂ : κ, (∑ k₁ : κ, (Φ.kraus a)ᴴ r k₁ * M k₁ k₂) * Φ.kraus a k₂ q
            = ∑ r : ι, ∑ a : α, ∑ k₂ : κ, ∑ k₁ : κ,
                supportProj σ p r * ((Φ.kraus a)ᴴ r k₁ * Φ.kraus a k₂ q) * M k₁ k₂ := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k₂ _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k₁ _ => by ring
          _ = ∑ k₁ : κ, ∑ k₂ : κ,
                (∑ r : ι, supportProj σ p r * ∑ a : α, (Φ.kraus a)ᴴ r k₁ * Φ.kraus a k₂ q) *
                  M k₁ k₂ := by
              have h1 : ∀ r : ι, ∀ a : α,
                  ∑ k₂ : κ, ∑ k₁ : κ,
                    supportProj σ p r * ((Φ.kraus a)ᴴ r k₁ * Φ.kraus a k₂ q) * M k₁ k₂ =
                  ∑ k₁ : κ, ∑ k₂ : κ,
                    supportProj σ p r * ((Φ.kraus a)ᴴ r k₁ * Φ.kraus a k₂ q) * M k₁ k₂ :=
                fun _ _ => Finset.sum_comm
              simp_rw [h1]
              calc ∑ r : ι, ∑ a : α, ∑ k₁ : κ, ∑ k₂ : κ,
                      supportProj σ p r * ((Φ.kraus a)ᴴ r k₁ * Φ.kraus a k₂ q) * M k₁ k₂
                  = ∑ r : ι, ∑ k₁ : κ, ∑ a : α, ∑ k₂ : κ,
                      supportProj σ p r * ((Φ.kraus a)ᴴ r k₁ * Φ.kraus a k₂ q) * M k₁ k₂ :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ k₁ : κ, ∑ r : ι, ∑ a : α, ∑ k₂ : κ,
                      supportProj σ p r * ((Φ.kraus a)ᴴ r k₁ * Φ.kraus a k₂ q) * M k₁ k₂ :=
                    Finset.sum_comm
                _ = ∑ k₁ : κ, ∑ r : ι, ∑ k₂ : κ, ∑ a : α,
                      supportProj σ p r * ((Φ.kraus a)ᴴ r k₁ * Φ.kraus a k₂ q) * M k₁ k₂ :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ k₁ : κ, ∑ k₂ : κ, ∑ r : ι, ∑ a : α,
                      supportProj σ p r * ((Φ.kraus a)ᴴ r k₁ * Φ.kraus a k₂ q) * M k₁ k₂ :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ k₁ : κ, ∑ k₂ : κ,
                      (∑ r : ι, supportProj σ p r * ∑ a : α, (Φ.kraus a)ᴴ r k₁ * Φ.kraus a k₂ q) *
                        M k₁ k₂ := by
                    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun r _ => ?_
                    rw [Finset.mul_sum, Finset.sum_mul]
      have hint_Y : ∀ (k₁ k₂ : κ) (R : ℝ),
          IntervalIntegrable (fun u : ℝ =>
            sylvesterSol (u ^ 2) hΦρ.posSemidef hΦσ.posSemidef k₁ k₂) volume 0 R := by
        intro k₁ k₂ R
        let U : Matrix κ κ ℂ := hΦρ.posSemidef.isHermitian.eigenvectorUnitary
        let V : Matrix κ κ ℂ := hΦσ.posSemidef.isHermitian.eigenvectorUnitary
        let a := hΦρ.posSemidef.isHermitian.eigenvalues
        let b := hΦσ.posSemidef.isHermitian.eigenvalues
        have hcont : Continuous (fun u : ℝ =>
            sylvesterSol (u ^ 2) hΦρ.posSemidef hΦσ.posSemidef k₁ k₂) := by
          have hC : ∀ i j, (Vᴴ * Φ.apply ρ * U) i j = ((a j : ℝ) : ℂ) * (Vᴴ * U) i j :=
            fun i j => eigenbasis_cross_entry hΦρ.posSemidef.isHermitian V i j
          have hrew : (fun u : ℝ => sylvesterSol (u ^ 2) hΦρ.posSemidef hΦσ.posSemidef k₁ k₂) =
              fun u : ℝ => ∑ j : κ, ∑ i : κ, V k₁ i * (Vᴴ * U) i j * Uᴴ j k₂ *
                (((if b i = 0 then (0 : ℝ) else a j / (b i + u ^ 2 * a j)) : ℝ) : ℂ) := by
            funext u
            let M : Matrix κ κ ℂ := Matrix.of fun i j =>
              if b i + u ^ 2 * a j = 0 then 0
              else (Vᴴ * Φ.apply ρ * U) i j / ((b i + u ^ 2 * a j : ℝ) : ℂ)
            change ∑ j : κ, (∑ i : κ, V k₁ i * M i j) * Uᴴ j k₂ = _
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hMij : M i j =
                if b i + u ^ 2 * a j = 0 then 0
                else (Vᴴ * Φ.apply ρ * U) i j / ((b i + u ^ 2 * a j : ℝ) : ℂ) := rfl
            rw [hMij, hC i j]
            by_cases hbi : b i = 0
            · have hzero : a j * Complex.normSq ((Uᴴ * V) j i) = 0 :=
                eigenvalue_mul_overlap_eq_zero_of_supportLE
                  hΦρ.posSemidef.isHermitian hΦσ.posSemidef.isHermitian hΦs j i hbi
              have hVU : (Vᴴ * U) i j = star ((Uᴴ * V) j i) := by
                have : Vᴴ * U = (Uᴴ * V)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
                rw [this, conjTranspose_apply]
              rcases mul_eq_zero.mp hzero with haj | hov
              · simp [hbi, haj]
              · have hUV0 : (Uᴴ * V) j i = 0 := Complex.normSq_eq_zero.mp hov
                simp [hbi, hVU, hUV0]
            · have hbi_pos : 0 < b i :=
                lt_of_le_of_ne (hΦσ.posSemidef.eigenvalues_nonneg i) (Ne.symm hbi)
              have hden_pos : 0 < b i + u ^ 2 * a j := by
                have := hΦρ.posSemidef.eigenvalues_nonneg j
                positivity
              simp only [hbi, ite_false, hden_pos.ne']
              push_cast; ring
          rw [hrew]
          refine continuous_sum_finset Finset.univ fun j _ =>
            continuous_sum_finset Finset.univ fun i _ => ?_
          by_cases hbi : b i = 0
          · simp only [hbi, ite_true, Complex.ofReal_zero, mul_zero]; exact continuous_const
          · simp only [hbi, ite_false]
            have hbi_pos : 0 < b i :=
              lt_of_le_of_ne (hΦσ.posSemidef.eigenvalues_nonneg i) (Ne.symm hbi)
            refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
            refine continuous_const.div
              (continuous_const.add ((continuous_pow 2).mul continuous_const)) ?_
            intro u
            have := hΦρ.posSemidef.eigenvalues_nonneg j
            positivity
        exact hcont.intervalIntegrable _ _
      have hlim_lhs : Tendsto (fun R : ℝ =>
          (2 / Real.pi : ℂ) *
            ∫ u in (0 : ℝ)..R, sylvesterSol (u ^ 2) hρ.posSemidef hσ.posSemidef p q)
          atTop (𝓝 ((supportProj σ * Φ.adjoint K) p q)) := by
        have hstep : ∀ᶠ R : ℝ in atTop,
            (2 / Real.pi : ℂ) *
              ∫ u in (0 : ℝ)..R, sylvesterSol (u ^ 2) hρ.posSemidef hσ.posSemidef p q =
            ∑ k₁ : κ, ∑ k₂ : κ, coeff k₁ k₂ *
              ((2 / Real.pi : ℂ) *
                ∫ u in (0 : ℝ)..R, sylvesterSol (u ^ 2) hΦρ.posSemidef hΦσ.posSemidef k₁ k₂) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
          have hcongr : ∀ u ∈ Set.Ioo (0 : ℝ) R,
              sylvesterSol (u ^ 2) hρ.posSemidef hσ.posSemidef p q =
              ∑ k₁ : κ, ∑ k₂ : κ, coeff k₁ k₂ *
                sylvesterSol (u ^ 2) hΦρ.posSemidef hΦσ.posSemidef k₁ k₂ := by
            intro u hu
            rw [← hlin_entry, hsol_eq (u ^ 2) (sq_pos_of_pos hu.1)]
          rw [intervalIntegral.integral_congr_Ioo_of_le hR.le hcongr]
          have h1 : (∫ u in (0 : ℝ)..R, ∑ k₁ : κ, ∑ k₂ : κ,
              coeff k₁ k₂ * sylvesterSol (u ^ 2) hΦρ.posSemidef hΦσ.posSemidef k₁ k₂) =
              ∑ k₁ : κ, ∫ u in (0 : ℝ)..R, ∑ k₂ : κ,
                coeff k₁ k₂ * sylvesterSol (u ^ 2) hΦρ.posSemidef hΦσ.posSemidef k₁ k₂ :=
            intervalIntegral.integral_finsetSum fun k₁ _ =>
              intervalIntegrable_sum_finset Finset.univ fun k₂ _ => (hint_Y k₁ k₂ R).const_mul _
          rw [h1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          have h2 : (∫ u in (0 : ℝ)..R, ∑ k₂ : κ,
              coeff k₁ k₂ * sylvesterSol (u ^ 2) hΦρ.posSemidef hΦσ.posSemidef k₁ k₂) =
              ∑ k₂ : κ, ∫ u in (0 : ℝ)..R,
                coeff k₁ k₂ * sylvesterSol (u ^ 2) hΦρ.posSemidef hΦσ.posSemidef k₁ k₂ :=
            intervalIntegral.integral_finsetSum fun k₂ _ => (hint_Y k₁ k₂ R).const_mul _
          rw [h2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          rw [intervalIntegral.integral_const_mul]
          ring
        rw [hlin_entry K]
        refine Tendsto.congr' (hstep.mono fun _ h => h.symm) ?_
        refine tendsto_sum_finset Finset.univ fun k₁ _ =>
          tendsto_sum_finset Finset.univ fun k₂ _ => ?_
        exact (tendsto_integral_sylvesterSol hΦρ.posSemidef hΦσ.posSemidef hΦs k₁ k₂).const_mul _
      exact tendsto_nhds_unique hlim_lhs hlim_rhs
    have hsqrt_eq : CFC.sqrt σ * Φ.adjoint K = CFC.sqrt ρ := by
      calc CFC.sqrt σ * Φ.adjoint K
          = CFC.sqrt σ * (supportProj σ * Φ.adjoint K) := by
            have h1 : CFC.sqrt σ * supportProj σ = CFC.sqrt σ := by
              have h := congrArg Matrix.conjTranspose (supportProj_mul_sqrt_eq hσ.posSemidef)
              rw [conjTranspose_mul, (posSemidef_supportProj σ).isHermitian.eq,
                (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq] at h
              exact h
            rw [← Matrix.mul_assoc, h1]
        _ = CFC.sqrt σ * (matrixInvSqrt σ * CFC.sqrt ρ) := by rw [hPK]
        _ = supportProj σ * CFC.sqrt ρ := by
            rw [← Matrix.mul_assoc, sqrt_mul_matrixInvSqrt hσ.posSemidef]
        _ = CFC.sqrt ρ := supportProj_mul_sqrt_of_supportLE hρ.posSemidef hσ.posSemidef hs
    have hle : ρ ≤ generalPetzMap Φ σ (Φ.apply ρ) := by
      have hks := kadison_schwarz_adjoint_right Φ K
      have hKK : K * Kᴴ = matrixInvSqrt (Φ.apply σ) * Φ.apply ρ * matrixInvSqrt (Φ.apply σ) := by
        have hΦρs : (CFC.sqrt (Φ.apply ρ))ᴴ = CFC.sqrt (Φ.apply ρ) :=
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
        have hinv : (matrixInvSqrt (Φ.apply σ))ᴴ = matrixInvSqrt (Φ.apply σ) :=
          (isHermitian_matrixInvSqrt _).eq
        simp only [K, conjTranspose_mul, hΦρs, hinv, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (CFC.sqrt (Φ.apply ρ)) (CFC.sqrt (Φ.apply ρ)),
          CFC.sqrt_mul_sqrt_self _ hΦρ.posSemidef.nonneg]
      have hdiff : (Φ.adjoint (K * Kᴴ) - Φ.adjoint K * (Φ.adjoint K)ᴴ).PosSemidef :=
        Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hks)
      have hconj := hdiff.mul_mul_conjTranspose_same (CFC.sqrt σ)
      have hσs : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
      have hρs : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
      have hleft_sq : CFC.sqrt σ * (Φ.adjoint K * (Φ.adjoint K)ᴴ) * CFC.sqrt σ = ρ := by
        calc CFC.sqrt σ * (Φ.adjoint K * (Φ.adjoint K)ᴴ) * CFC.sqrt σ
            = (CFC.sqrt σ * Φ.adjoint K) * (CFC.sqrt σ * Φ.adjoint K)ᴴ := by
              rw [conjTranspose_mul, hσs]; simp only [Matrix.mul_assoc]
          _ = CFC.sqrt ρ * (CFC.sqrt ρ)ᴴ := by rw [hsqrt_eq]
          _ = ρ := by rw [hρs, CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg]
      rw [hσs, Matrix.mul_sub, Matrix.sub_mul, hleft_sq, hKK, ← generalPetzMap_eq] at hconj
      exact sub_nonneg.mp hconj.nonneg
    have hdiff : (generalPetzMap Φ σ (Φ.apply ρ) - ρ).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hle)
    have htr : (generalPetzMap Φ σ (Φ.apply ρ) - ρ).trace = 0 := by
      rw [trace_sub]
      have htr_petz : (generalPetzMap Φ σ (Φ.apply ρ)).trace = ρ.trace := by
        rw [generalPetzMap_eq]
        calc (CFC.sqrt σ *
                Φ.adjoint (matrixInvSqrt (Φ.apply σ) * Φ.apply ρ * matrixInvSqrt (Φ.apply σ)) *
                CFC.sqrt σ).trace
            = (σ * Φ.adjoint (matrixInvSqrt (Φ.apply σ) * Φ.apply ρ *
                matrixInvSqrt (Φ.apply σ))).trace := by
              rw [trace_mul_comm _ (CFC.sqrt σ), ← Matrix.mul_assoc (CFC.sqrt σ) (CFC.sqrt σ),
                CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg]
          _ = (Φ.apply σ * (matrixInvSqrt (Φ.apply σ) * Φ.apply ρ *
                matrixInvSqrt (Φ.apply σ))).trace := (Φ.trace_apply_mul _ _).symm
          _ = (matrixInvSqrt (Φ.apply σ) * Φ.apply σ * matrixInvSqrt (Φ.apply σ) *
                Φ.apply ρ).trace := by
              calc (Φ.apply σ * (matrixInvSqrt (Φ.apply σ) * Φ.apply ρ *
                      matrixInvSqrt (Φ.apply σ))).trace
                  = ((Φ.apply σ * matrixInvSqrt (Φ.apply σ) * Φ.apply ρ) *
                      matrixInvSqrt (Φ.apply σ)).trace := by simp only [Matrix.mul_assoc]
                _ = (matrixInvSqrt (Φ.apply σ) * (Φ.apply σ * matrixInvSqrt (Φ.apply σ) *
                      Φ.apply ρ)).trace := trace_mul_comm _ (matrixInvSqrt (Φ.apply σ))
                _ = _ := by simp only [Matrix.mul_assoc]
          _ = (supportProj (Φ.apply σ) * Φ.apply ρ).trace := by
              rw [matrixInvSqrt_mul_self_mul_matrixInvSqrt hΦσ.posSemidef]
          _ = (Φ.apply ρ).trace := by
              have hP : supportProj (Φ.apply σ) * Φ.apply ρ = Φ.apply ρ := by
                calc supportProj (Φ.apply σ) * Φ.apply ρ
                    = supportProj (Φ.apply σ) * (CFC.sqrt (Φ.apply ρ) * CFC.sqrt (Φ.apply ρ)) := by
                      rw [CFC.sqrt_mul_sqrt_self _ hΦρ.posSemidef.nonneg]
                  _ = (supportProj (Φ.apply σ) * CFC.sqrt (Φ.apply ρ)) * CFC.sqrt (Φ.apply ρ) := by
                      rw [Matrix.mul_assoc]
                  _ = CFC.sqrt (Φ.apply ρ) * CFC.sqrt (Φ.apply ρ) := by
                      rw [supportProj_mul_sqrt_of_supportLE hΦρ.posSemidef hΦσ.posSemidef hΦs]
                  _ = Φ.apply ρ := CFC.sqrt_mul_sqrt_self _ hΦρ.posSemidef.nonneg
              rw [hP]
          _ = ρ.trace := Φ.trace_apply ρ
      rw [htr_petz, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_posSemidef_trace_eq_zero hdiff htr)
  refine ⟨⟨?_, ?_⟩, hforward⟩
  · intro heq
    obtain ⟨hrec_ρ, hrec_σ⟩ := hforward heq
    let Ψ := generalPetzChannel Φ hσ
    have hPρ : supportProj (Φ.apply σ) * Φ.apply ρ = Φ.apply ρ := by
      calc supportProj (Φ.apply σ) * Φ.apply ρ
          = supportProj (Φ.apply σ) * (CFC.sqrt (Φ.apply ρ) * CFC.sqrt (Φ.apply ρ)) := by
            rw [CFC.sqrt_mul_sqrt_self _ hΦρ.posSemidef.nonneg]
        _ = (supportProj (Φ.apply σ) * CFC.sqrt (Φ.apply ρ)) * CFC.sqrt (Φ.apply ρ) := by
            rw [Matrix.mul_assoc]
        _ = CFC.sqrt (Φ.apply ρ) * CFC.sqrt (Φ.apply ρ) := by
            rw [supportProj_mul_sqrt_of_supportLE hΦρ.posSemidef hΦσ.posSemidef hΦs]
        _ = Φ.apply ρ := CFC.sqrt_mul_sqrt_self _ hΦρ.posSemidef.nonneg
    have hPσ : supportProj (Φ.apply σ) * Φ.apply σ = Φ.apply σ :=
      supportProj_mul_self_eq hΦσ.posSemidef
    let Ψ' : QuantumChannel κ ι (Fin (Fintype.card (α ⊕ κ))) := {
      kraus := fun b => Ψ.kraus ((Fintype.equivFin (α ⊕ κ)).symm b)
      trace_preserving := by
        rw [← Ψ.trace_preserving]
        exact Fintype.sum_equiv (Fintype.equivFin (α ⊕ κ)).symm _ _ (fun _ => rfl) }
    refine ⟨Fin (Fintype.card (α ⊕ κ)), inferInstance, Ψ', ?_, ?_⟩
    · have hsum : Ψ'.apply (Φ.apply ρ) = Ψ.apply (Φ.apply ρ) := by
        rw [Ψ'.apply_eq_sum, Ψ.apply_eq_sum]
        exact Fintype.sum_equiv (Fintype.equivFin (α ⊕ κ)).symm _ _ (fun _ => rfl)
      rw [hsum, generalPetzChannel_apply_of_support Φ hσ hPρ, hrec_ρ]
    · have hsum : Ψ'.apply (Φ.apply σ) = Ψ.apply (Φ.apply σ) := by
        rw [Ψ'.apply_eq_sum, Ψ.apply_eq_sum]
        exact Fintype.sum_equiv (Fintype.equivFin (α ⊕ κ)).symm _ _ (fun _ => rfl)
      rw [hsum, generalPetzChannel_apply_of_support Φ hσ hPσ, hrec_σ]
  · rintro ⟨β, _, Ψ, hΨρ, hΨσ⟩
    have h1 := relativeEntropy_apply_le Φ hρ.posSemidef hσ.posSemidef
    have h2 := relativeEntropy_apply_le Ψ hΦρ.posSemidef hΦσ.posSemidef
    rw [hΨρ, hΨσ] at h2
    exact le_antisymm h2 h1

/-- Counterexample showing that the literal unrestricted `iff` of Lemma 2.5 (`main.tex` L516)
fails when `S(ρ ‖ σ) = S(Φ(ρ) ‖ Φ(σ)) = ∞` (without `SupportLE ρ σ`): for the classical coarsening
channel `Φ : M₃(ℂ) → M₂(ℂ)` merging `{0, 1}` and states `ρ = diag(1/2, 0, 1/2)`,
`σ = diag(0, 1, 0)`, both relative entropies equal `⊤` yet `‖Φ(ρ) - Φ(σ)‖₁ = 1 < 2 = ‖ρ - σ‖₁`,
so no quantum channel can recover both states. -/
theorem lemma_2_5_infinite_counterexample :
    ∃ (ρ σ : Matrix (Fin 3) (Fin 3) ℂ) (Φ : QuantumChannel (Fin 3) (Fin 2) (Fin 3)),
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧
      relativeEntropy ρ σ = relativeEntropy (Φ.apply ρ) (Φ.apply σ) ∧
      ∀ (β : Type) (_ : Fintype β) (Ψ : QuantumChannel (Fin 2) (Fin 3) β),
        ¬ (Ψ.apply (Φ.apply ρ) = ρ ∧ Ψ.apply (Φ.apply σ) = σ) := by
  let ρ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(1 / 2 : ℂ), 0, (1 / 2 : ℂ)]
  let σ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![0, (1 : ℂ), 0]
  let Φ : QuantumChannel (Fin 3) (Fin 2) (Fin 3) := {
    kraus := fun a => Matrix.of fun i j =>
      if j = a ∧ i = (if a = 2 then 1 else 0) then 1 else 0
    trace_preserving := by
      ext j₁ j₂
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, of_apply,
        Matrix.one_apply]
      fin_cases j₁ <;> fin_cases j₂ <;> simp [Fin.sum_univ_three, Fin.sum_univ_two] }
  have hρ : IsDensityMatrix ρ := by
    refine ⟨Matrix.PosSemidef.diagonal fun i => by fin_cases i <;> simp, ?_⟩
    simp [ρ, Matrix.trace, Fin.sum_univ_three]; norm_num
  have hσ : IsDensityMatrix σ := by
    refine ⟨Matrix.PosSemidef.diagonal fun i => by fin_cases i <;> simp, ?_⟩
    simp [σ, Matrix.trace, Fin.sum_univ_three]
  have hΦρ : Φ.apply ρ = Matrix.diagonal ![(1 / 2 : ℂ), (1 / 2 : ℂ)] := by
    rw [Φ.apply_eq_sum]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Φ, ρ, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three]
  have hΦσ : Φ.apply σ = Matrix.diagonal ![(1 : ℂ), 0] := by
    rw [Φ.apply_eq_sum]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Φ, σ, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three]
  have hns1 : ¬ SupportLE ρ σ := by
    intro h
    let v : Fin 3 → ℂ := ![1, 0, 0]
    have hv : σ *ᵥ v = 0 := by
      ext i; fin_cases i <;> simp [σ, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hρv : ρ *ᵥ v = 0 := h v hv
    have h0 := congrFun hρv 0
    simp [ρ, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
  have hns2 : ¬ SupportLE (Φ.apply ρ) (Φ.apply σ) := by
    intro h
    let v : Fin 2 → ℂ := ![0, 1]
    have hv : (Φ.apply σ) *ᵥ v = 0 := by
      ext i; fin_cases i <;> simp [hΦσ, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hρv : (Φ.apply ρ) *ᵥ v = 0 := h v hv
    have h1 := congrFun hρv 1
    simp [hΦρ, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
  refine ⟨ρ, σ, Φ, hρ, hσ, ?_, ?_⟩
  · rw [relativeEntropy_of_not_supportLE hns1, relativeEntropy_of_not_supportLE hns2]
  · intro β _ Ψ ⟨h1, h2⟩
    have hdp := traceNorm_apply_sub_le Ψ (Φ.apply ρ) (Φ.apply σ)
    rw [h1, h2] at hdp
    have hnorm3 : (ρ - σ).traceNorm = 2 := by
      have hH : (ρ - σ).IsHermitian := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ρ, σ, conjTranspose_apply]
      have hdiag : ρ - σ =
          Matrix.diagonal (fun i : Fin 3 => (((![(1 / 2 : ℝ), -1, 1 / 2] i) : ℝ) : ℂ)) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ρ, σ]
      unfold Matrix.traceNorm
      have hsq : (ρ - σ)ᴴ * (ρ - σ) =
          Matrix.diagonal (fun i : Fin 3 => (((![(1 / 4 : ℝ), 1, 1 / 4] i) : ℝ) : ℂ)) := by
        rw [hH.eq, hdiag]
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
      rw [hsq]
      have hD : (Matrix.diagonal fun i : Fin 3 =>
          (((![(1 / 2 : ℝ), 1, 1 / 2] i) : ℝ) : ℂ)).PosSemidef :=
        Matrix.PosSemidef.diagonal fun i => by fin_cases i <;> simp
      have hDsq : (Matrix.diagonal fun i : Fin 3 => (((![(1 / 2 : ℝ), 1, 1 / 2] i) : ℝ) : ℂ)) *
          (Matrix.diagonal fun i : Fin 3 => (((![(1 / 2 : ℝ), 1, 1 / 2] i) : ℝ) : ℂ)) =
          Matrix.diagonal fun i : Fin 3 => (((![(1 / 4 : ℝ), 1, 1 / 4] i) : ℝ) : ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
      have hrt := CFC.sqrt_mul_self _ hD.nonneg
      rw [hDsq] at hrt
      rw [hrt]
      simp [Matrix.trace, Fin.sum_univ_three]
      norm_num
    have hnorm2 : (Φ.apply ρ - Φ.apply σ).traceNorm = 1 := by
      have hdiag : Φ.apply ρ - Φ.apply σ =
          Matrix.diagonal (fun i : Fin 2 => (((![-(1 / 2 : ℝ), 1 / 2] i) : ℝ) : ℂ)) := by
        rw [hΦρ, hΦσ]
        ext i j; fin_cases i <;> fin_cases j <;> simp; ring
      unfold Matrix.traceNorm
      have hsq : (Φ.apply ρ - Φ.apply σ)ᴴ * (Φ.apply ρ - Φ.apply σ) =
          Matrix.diagonal (fun i : Fin 2 => (((![(1 / 4 : ℝ), 1 / 4] i) : ℝ) : ℂ)) := by
        rw [hdiag]
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
      rw [hsq]
      have hD : (Matrix.diagonal fun i : Fin 2 =>
          (((![(1 / 2 : ℝ), 1 / 2] i) : ℝ) : ℂ)).PosSemidef :=
        Matrix.PosSemidef.diagonal fun i => by fin_cases i <;> simp
      have hDsq : (Matrix.diagonal fun i : Fin 2 => (((![(1 / 2 : ℝ), 1 / 2] i) : ℝ) : ℂ)) *
          (Matrix.diagonal fun i : Fin 2 => (((![(1 / 2 : ℝ), 1 / 2] i) : ℝ) : ℂ)) =
          Matrix.diagonal fun i : Fin 2 => (((![(1 / 4 : ℝ), 1 / 4] i) : ℝ) : ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
      have hrt := CFC.sqrt_mul_self _ hD.nonneg
      rw [hDsq] at hrt
      rw [hrt]
      simp [Matrix.trace, Fin.sum_univ_two]
      norm_num
    linarith

end PetzEquality

end Papers.arxiv_2209_02240
