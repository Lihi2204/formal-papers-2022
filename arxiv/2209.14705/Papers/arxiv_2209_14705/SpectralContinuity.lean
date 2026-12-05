module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Vassena, "Structural conditions for
   saddle-node bifurcations in chemical reaction networks", arXiv:2209.14705,
   https://arxiv.org/abs/2209.14705v2, DOI: https://doi.org/10.1137/22M1527933. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Algebra.DualNumber.Matrix
import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic

/-!
# Saddle-Node Spectral Conditions and Eigenvalue Crossing

This module defines the saddle-node hypotheses `(SN1)`, `(SN2)`, `(SN3)` from `arXiv:2209.14705`,
establishes spectral multiplicity and eigenvector pairing properties under `(SN1)`, and proves
`exists_critical_eigenvalue_crossing`: a continuous matrix family passing through an `(SN1)` matrix
with determinants of opposite sign on the two sides of `0` is spectrally hyperbolic away from `0`
with negative-real-part eigenvalue counts `κ` and `κ + 1`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2209.14705».IsSN1`, `IsSN2`, `IsSN3`: spectral, parameter-transversality, and
  quadratic nondegeneracy hypotheses for a saddle-node bifurcation.
- `Papers.«arxiv-2209.14705».rootMultiplicity_charpoly_zero_eq_one_iff`: simple-zero
  characteristic polynomial criterion `det = 0 ∧ trace adjugate ≠ 0`.
- `Papers.«arxiv-2209.14705».IsSN1.rank_add_one_eq_card`, `IsSN1.card_ge`,
  `IsSN1.dotProduct_ne_zero`: corank `1`, dimension bound, and non-orthogonality of eigenvectors.
- `Papers.«arxiv-2209.14705».exists_critical_eigenvalue_crossing`: hyperbolicity and `κ`/`κ + 1`
  spectral dimension jump across a simple zero eigenvalue crossing.
-/

public section

open Filter Metric Polynomial Set Topology
open scoped Matrix

namespace Papers.arxiv_2209_14705

section SaddleNodeConditions

section NoDec

variable {M : Type*} [Fintype M]

/-- Parameter-transversality condition `(SN2)`: `w ⬝ᵥ ∂_λ g(x₀, λ₀) ≠ 0`. -/
@[expose] def IsSN2 (g : (M → ℝ) → ℝ → (M → ℝ)) (x₀ : M → ℝ) (lam₀ : ℝ) (w : M → ℝ) : Prop :=
  w ⬝ᵥ deriv (fun lam ↦ g x₀ lam) lam₀ ≠ 0

/-- Definitional unfolding of `IsSN2`. -/
theorem isSN2_def (g : (M → ℝ) → ℝ → (M → ℝ)) (x₀ : M → ℝ) (lam₀ : ℝ) (w : M → ℝ) :
    IsSN2 g x₀ lam₀ w = (w ⬝ᵥ deriv (fun lam ↦ g x₀ lam) lam₀ ≠ 0) := rfl

/-- Characterization of `IsSN2`. -/
theorem isSN2_iff {g : (M → ℝ) → ℝ → (M → ℝ)} {x₀ : M → ℝ} {lam₀ : ℝ} {w : M → ℝ} :
    IsSN2 g x₀ lam₀ w ↔ w ⬝ᵥ deriv (fun lam ↦ g x₀ lam) lam₀ ≠ 0 := Iff.rfl

/-- Quadratic nondegeneracy condition `(SN3)`: `w ⬝ᵥ D²_x g(x₀, λ₀)[v, v] ≠ 0`. -/
@[expose] def IsSN3 (g : (M → ℝ) → ℝ → (M → ℝ)) (x₀ : M → ℝ) (lam₀ : ℝ)
    (v w : M → ℝ) : Prop :=
  w ⬝ᵥ fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ g y lam₀) x) x₀ v v ≠ 0

/-- Definitional unfolding of `IsSN3`. -/
theorem isSN3_def (g : (M → ℝ) → ℝ → (M → ℝ)) (x₀ : M → ℝ) (lam₀ : ℝ) (v w : M → ℝ) :
    IsSN3 g x₀ lam₀ v w =
      (w ⬝ᵥ fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ g y lam₀) x) x₀ v v ≠ 0) := rfl

/-- Characterization of `IsSN3`. -/
theorem isSN3_iff {g : (M → ℝ) → ℝ → (M → ℝ)} {x₀ : M → ℝ} {lam₀ : ℝ} {v w : M → ℝ} :
    IsSN3 g x₀ lam₀ v w ↔
      w ⬝ᵥ fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ g y lam₀) x) x₀ v v ≠ 0 := Iff.rfl

end NoDec

section Dec

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- Spectral saddle-node condition `(SN1)`: `G` has algebraically simple eigenvalue `0` with right
eigenvector `v` and left eigenvector `w`, all other eigenvalues have nonzero real part, with `κ`
eigenvalues having negative real part and `Fintype.card M - κ - 1` having positive real part. -/
@[expose] def IsSN1 (G : Matrix M M ℝ) (κ : ℕ) (v w : M → ℝ) : Prop :=
  G.charpoly.rootMultiplicity 0 = 1 ∧ v ≠ 0 ∧ G *ᵥ v = 0 ∧ w ≠ 0 ∧ w ᵥ* G = 0 ∧
    (∀ z : ℂ, Polynomial.aeval z G.charpoly = 0 → z ≠ 0 → z.re ≠ 0) ∧
    (G.charpoly.map (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ z.re < 0) = κ ∧
    (G.charpoly.map (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ 0 < z.re) =
      Fintype.card M - κ - 1

/-- Definitional unfolding of `IsSN1`. -/
theorem isSN1_def (G : Matrix M M ℝ) (κ : ℕ) (v w : M → ℝ) :
    IsSN1 G κ v w = (G.charpoly.rootMultiplicity 0 = 1 ∧ v ≠ 0 ∧ G *ᵥ v = 0 ∧ w ≠ 0 ∧
      w ᵥ* G = 0 ∧ (∀ z : ℂ, Polynomial.aeval z G.charpoly = 0 → z ≠ 0 → z.re ≠ 0) ∧
      (G.charpoly.map (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ z.re < 0) = κ ∧
      (G.charpoly.map (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ 0 < z.re) =
        Fintype.card M - κ - 1) := rfl

/-- Characterization of `IsSN1`. -/
theorem isSN1_iff {G : Matrix M M ℝ} {κ : ℕ} {v w : M → ℝ} :
    IsSN1 G κ v w ↔ G.charpoly.rootMultiplicity 0 = 1 ∧ v ≠ 0 ∧ G *ᵥ v = 0 ∧ w ≠ 0 ∧
      w ᵥ* G = 0 ∧ (∀ z : ℂ, Polynomial.aeval z G.charpoly = 0 → z ≠ 0 → z.re ≠ 0) ∧
      (G.charpoly.map (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ z.re < 0) = κ ∧
      (G.charpoly.map (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ 0 < z.re) =
        Fintype.card M - κ - 1 := Iff.rfl

end Dec

end SaddleNodeConditions

section SpectralMultiplicity

open TrivSqZeroExt

variable {M : Type*} [Fintype M] [DecidableEq M]

private lemma dual_eval_polynomial (p : ℝ[X]) :
    Polynomial.eval₂RingHom (inlHom ℝ ℝ) (DualNumber.eps : DualNumber ℝ) p =
      inl (p.coeff 0) + inr (p.coeff 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    simp only [Polynomial.coeff_add, inl_add, inr_add]
    abel
  | monomial n a =>
    rw [Polynomial.C_mul_X_pow_eq_monomial.symm, map_mul]
    rcases n with _ | _ | n
    · simp
    · simp only [zero_add, pow_one, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.eval₂_X, inlHom_apply, DualNumber.eps]
      ext <;> simp
    · have he : (DualNumber.eps : DualNumber ℝ) ^ (n + 2) = 0 := by
        rw [pow_add, DualNumber.eps_pow_two, mul_zero]
      simp [he]

/-- Zero is an algebraically simple root of `G.charpoly` iff `G.det = 0` and
`G.adjugate.trace ≠ 0`. -/
theorem rootMultiplicity_charpoly_zero_eq_one_iff (G : Matrix M M ℝ) :
    G.charpoly.rootMultiplicity 0 = 1 ↔ G.det = 0 ∧ G.adjugate.trace ≠ 0 := by
  let φ := Polynomial.eval₂RingHom (inlHom ℝ ℝ) (DualNumber.eps : DualNumber ℝ)
  have hchar : φ.mapMatrix (Matrix.charmatrix G) =
      (-G).map inl + (1 : Matrix M M ℝ).map inr := by
    ext i j : 2 <;>
    · simp only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply,
        Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply, Matrix.one_apply,
        coe_eval₂RingHom]
      split_ifs <;> simp
  have hdet : φ G.charpoly = inl (-G).det + inr (-G).adjugate.trace := by
    rw [Matrix.charpoly, RingHom.map_det, hchar, Matrix.det_map_inl_add_map_inr, Matrix.mul_one]
  have hc0 : G.charpoly.coeff 0 = (-G).det := by
    have h := congrArg fst (dual_eval_polynomial G.charpoly)
    simpa [φ, hdet] using h.symm
  have hc1 : G.charpoly.coeff 1 = (-G).adjugate.trace := by
    have h := congrArg snd (dual_eval_polynomial G.charpoly)
    simpa [φ, hdet] using h.symm
  have hmonic : G.charpoly ≠ 0 := (Matrix.charpoly_monic G).ne_zero
  have hrm : G.charpoly.rootMultiplicity 0 = 1 ↔
      G.charpoly.coeff 0 = 0 ∧ G.charpoly.coeff 1 ≠ 0 := by
    rw [Polynomial.rootMultiplicity_eq_natTrailingDegree']
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · by_contra hne
        have : G.charpoly.natTrailingDegree = 0 :=
          Polynomial.natTrailingDegree_eq_zero.mpr (.inr hne)
        omega
      · rw [← h]
        exact Polynomial.trailingCoeff_ne_zero.mpr hmonic
    · rintro ⟨h0, h1⟩
      have hne0 : G.charpoly.natTrailingDegree ≠ 0 := by
        intro hz
        rcases Polynomial.natTrailingDegree_eq_zero.mp hz with hp | hc
        · exact hmonic hp
        · exact hc h0
      have hle : G.charpoly.natTrailingDegree ≤ 1 := Polynomial.natTrailingDegree_le_of_ne_zero h1
      omega
  rw [hrm, hc0, hc1, Matrix.det_neg, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)),
    show -G = (-1 : ℝ) • G by simp, Matrix.adjugate_smul, Matrix.trace_smul, smul_eq_mul,
    ne_eq, mul_eq_zero, or_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]

/-- An `(SN1)` matrix has corank `1`. -/
theorem IsSN1.rank_add_one_eq_card {G : Matrix M M ℝ} {κ : ℕ} {v w : M → ℝ}
    (h : IsSN1 G κ v w) : G.rank + 1 = Fintype.card M := by
  have ⟨hdet, htr⟩ := (rootMultiplicity_charpoly_zero_eq_one_iff G).mp h.1
  refine Matrix.rank_add_one_eq_card_iff_det_eq_zero_and_adjugate_ne_zero.mpr ⟨hdet, ?_⟩
  intro hadj
  simp [hadj] at htr

/-- An `(SN1)` matrix satisfies `κ + 1 ≤ Fintype.card M`. -/
theorem IsSN1.card_ge {G : Matrix M M ℝ} {κ : ℕ} {v w : M → ℝ} (h : IsSN1 G κ v w) :
    κ + 1 ≤ Fintype.card M := by
  classical
  have hcard : (G.charpoly.map (algebraMap ℝ ℂ)).roots.card = Fintype.card M := by
    have hs : (G.charpoly.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
    rw [hs.natDegree_eq_card_roots.symm, (Matrix.charpoly_monic G).natDegree_map,
      Matrix.charpoly_natDegree_eq_dim]
  have hroot0 : G.charpoly.IsRoot 0 := by
    rw [← Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic G).ne_zero, h.1]
    exact one_pos
  have hmem : (0 : ℂ) ∈ (G.charpoly.map (algebraMap ℝ ℂ)).roots := by
    rw [Polynomial.mem_roots ((Matrix.charpoly_monic G).map _).ne_zero, Polynomial.IsRoot,
      Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.IsRoot.eq_zero hroot0, map_zero]
  have hcount : κ ≤ (G.charpoly.map (algebraMap ℝ ℂ)).roots.card - 1 := by
    rw [← h.2.2.2.2.2.2.1]
    have hcons := Multiset.cons_erase hmem
    conv_lhs => rw [← hcons]
    rw [Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ z.re < 0) _
      (show ¬ ((0 : ℂ).re < 0) by norm_num)]
    calc ((G.charpoly.map (algebraMap ℝ ℂ)).roots.erase 0).countP (fun z : ℂ ↦ z.re < 0)
        ≤ ((G.charpoly.map (algebraMap ℝ ℂ)).roots.erase 0).card := Multiset.countP_le_card _ _
      _ = (G.charpoly.map (algebraMap ℝ ℂ)).roots.card - 1 := Multiset.card_erase_of_mem hmem
  have hpos : 0 < (G.charpoly.map (algebraMap ℝ ℂ)).roots.card :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨0, hmem⟩
  omega

/-- Under `(SN1)`, the left and right zero eigenvectors satisfy `w ⬝ᵥ v ≠ 0`. -/
theorem IsSN1.dotProduct_ne_zero {G : Matrix M M ℝ} {κ : ℕ} {v w : M → ℝ}
    (h : IsSN1 G κ v w) : w ⬝ᵥ v ≠ 0 := by
  have hrank : G.rank + 1 = Fintype.card M := h.rank_add_one_eq_card
  have htr : G.adjugate.trace ≠ 0 := (rootMultiplicity_charpoly_zero_eq_one_iff G).mp h.1 |>.2
  obtain ⟨u₀, w₀, hu₀_ne, hw₀_ne, hu₀, hw₀, hadj⟩ :=
    Matrix.exists_adjugate_eq_vecMulVec_of_rank_add_one_eq_card hrank
  have hker_dim : Module.finrank ℝ (LinearMap.ker G.mulVecLin) = 1 := by
    have hbal := G.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at hbal
    omega
  have hkerT_dim : Module.finrank ℝ (LinearMap.ker Gᵀ.mulVecLin) = 1 := by
    have hbal := Gᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Matrix.rank_transpose, Module.finrank_fintype_fun_eq_card] at hbal
    omega
  have hu_span : LinearMap.ker G.mulVecLin = Submodule.span ℝ {u₀} := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_ |>.symm
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hu₀
    · rw [finrank_span_singleton hu₀_ne, hker_dim]
  have hw_span : LinearMap.ker Gᵀ.mulVecLin = Submodule.span ℝ {w₀} := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_ |>.symm
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hw₀
    · rw [finrank_span_singleton hw₀_ne, hkerT_dim]
  have hv_mem : v ∈ Submodule.span ℝ {u₀} := hu_span ▸ h.2.2.1
  have hw_mem : w ∈ Submodule.span ℝ {w₀} := by
    rw [← hw_span, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
    exact h.2.2.2.2.1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv_mem
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hw_mem
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact h.2.1 (by simp [← ha])
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact h.2.2.2.1 (by simp [← hb])
  have htr0 : w₀ ⬝ᵥ u₀ ≠ 0 := by
    simpa [hadj, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct, mul_comm] using htr
  rw [← ha, ← hb, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  exact mul_ne_zero ha0 (mul_ne_zero hb0 htr0)

end SpectralMultiplicity

section SpectralContinuity

variable {M : Type*} [Fintype M] [DecidableEq M]

private lemma finset_sum_coeff {R ι : Type*} [CommSemiring R]
    (s : Finset ι) (p : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, p i).coeff k = ∑ i ∈ s, (p i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

private lemma continuousAt_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) {x₀ : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_finset_prod_coeff {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} {f : ι → α → ℝ[X]} {x₀ : α}
    (hf : ∀ i ∈ s, ∀ k : ℕ, ContinuousAt (fun x ↦ (f i x).coeff k) x₀) :
    ∀ k : ℕ, ContinuousAt (fun x ↦ (∏ i ∈ s, f i x).coeff k) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simpa using continuousAt_const
  | @insert a s ha ih =>
    intro k
    have hfa : ∀ j, ContinuousAt (fun x ↦ (f a x).coeff j) x₀ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ j, ContinuousAt (fun x ↦ (∏ i ∈ s, f i x).coeff j) x₀ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ (∏ i ∈ insert a s, f i x).coeff k) =
        fun x ↦ ∑ p ∈ Finset.antidiagonal k, (f a x).coeff p.1 * (∏ i ∈ s, f i x).coeff p.2 := by
      funext x
      rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    rw [heq]
    exact continuousAt_finset_sum' _ _ fun p _ ↦ (hfa p.1).mul (hfs p.2)

private lemma continuousAt_charpoly_coeff {α : Type*} [TopologicalSpace α]
    {G : α → Matrix M M ℝ} {s₀ : α} (hG : ContinuousAt G s₀) (k : ℕ) :
    ContinuousAt (fun s ↦ (G s).charpoly.coeff k) s₀ := by
  have heq : (fun s ↦ (G s).charpoly.coeff k) =
      fun s ↦ ∑ σ : Equiv.Perm M,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ j : M, (Matrix.charmatrix (G s)) (σ j) j).coeff k := by
    funext s
    rw [Matrix.charpoly, Matrix.det_apply, finset_sum_coeff]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul]
  rw [heq]
  refine continuousAt_finset_sum' _ _ fun σ _ ↦ continuousAt_const.mul ?_
  refine continuousAt_finset_prod_coeff (fun j _ m ↦ ?_) k
  have hcomp : ContinuousAt (fun s ↦ (G s) (σ j) j) s₀ :=
    (continuous_apply j |>.continuousAt.comp
      ((continuous_apply (σ j)).continuousAt.comp hG))
  by_cases h : σ j = j
  · have h0 : (fun s ↦ ((Matrix.charmatrix (G s)) (σ j) j).coeff m) =
        if m = 0 then fun s ↦ -(G s) j j else fun _ ↦ (Polynomial.X : ℝ[X]).coeff m := by
      funext s
      rcases m with _ | m <;> simp [h]
    rw [h0]
    split_ifs
    · exact (by simpa [h] using hcomp.neg)
    · exact continuousAt_const
  · have h0 : (fun s ↦ ((Matrix.charmatrix (G s)) (σ j) j).coeff m) =
        if m = 0 then fun s ↦ -(G s) (σ j) j else fun _ ↦ 0 := by
      funext s
      rcases m with _ | m <;> simp [h]
    rw [h0]
    split_ifs
    · exact hcomp.neg
    · exact continuousAt_const

private lemma det_eq_roots_prod_complex (A : Matrix M M ℝ) :
    (A.det : ℂ) = (A.charpoly.map (algebraMap ℝ ℂ)).roots.prod := by
  let p : ℂ[X] := A.charpoly.map (algebraMap ℝ ℂ)
  have hps : p.Splits := IsAlgClosed.splits p
  have hpm : p.Monic := (Matrix.charpoly_monic A).map _
  have h0 : p.coeff 0 = (A.charpoly.coeff 0 : ℂ) := by simp [p]
  rw [Matrix.det_eq_sign_charpoly_coeff A]
  push_cast
  rw [← h0, hps.coeff_zero_eq_prod_roots_of_monic hpm,
    (Matrix.charpoly_monic A).natDegree_map, Matrix.charpoly_natDegree_eq_dim,
    ← mul_assoc, ← pow_two, pow_right_comm, neg_one_sq, one_pow, one_mul]

private lemma multiset_rel_countP_eq {α β : Type*} {r : α → β → Prop}
    {m₁ : Multiset α} {m₂ : Multiset β} (hrel : m₁.Rel r m₂)
    {p : α → Prop} {q : β → Prop} [DecidablePred p] [DecidablePred q]
    (hpq : ∀ a ∈ m₁, ∀ b ∈ m₂, r a b → (p a ↔ q b)) :
    m₁.countP p = m₂.countP q := by
  obtain ⟨k, a, b, hm₁, hm₂, hab⟩ := Multiset.rel_iff_exists_fin.mp hrel
  rw [hm₁, hm₂, Multiset.countP_map, Multiset.countP_map]
  congr 1
  refine Multiset.filter_congr fun i _ ↦ ?_
  have ha : a i ∈ m₁ := hm₁ ▸ Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  have hb : b i ∈ m₂ := hm₂ ▸ Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  simp [hpq (a i) ha (b i) hb (hab i)]

private lemma multiset_prod_sub_lt_of_rel {m₁ m₂ : Multiset ℂ} {δ C : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hC : ∀ z ∈ m₁, ‖z‖ ≤ C)
    (hrel : m₁.Rel (fun z w ↦ ‖z - w‖ < δ) m₂) :
    ‖m₂.prod - m₁.prod‖ ≤ m₁.card * (C + 1) ^ m₁.card * δ := by
  obtain ⟨k, a, b, hm₁, hm₂, hab⟩ := Multiset.rel_iff_exists_fin.mp hrel
  have hC' : ∀ i : Fin k, ‖a i‖ ≤ C :=
    fun i ↦ hC (a i) (hm₁ ▸ Multiset.mem_map.mpr ⟨i, by simp, rfl⟩)
  have hb_prod : ∀ t : Finset (Fin k), ‖∏ j ∈ t, b j‖ ≤ (C + 1) ^ t.card := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t hj iht =>
      rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, norm_mul, pow_succ']
      have hC0 : 0 ≤ C := (norm_nonneg (a j)).trans (hC' j)
      have hbj : ‖b j‖ ≤ C + 1 := by
        calc ‖b j‖ = ‖a j - (a j - b j)‖ := by ring_nf
          _ ≤ ‖a j‖ + ‖a j - b j‖ := norm_sub_le _ _
          _ ≤ C + δ := add_le_add (hC' j) (hab j).le
          _ ≤ C + 1 := by linarith
      exact mul_le_mul hbj iht (norm_nonneg _) (by linarith)
  have hprod : ∀ s : Finset (Fin k),
      ‖∏ i ∈ s, b i - ∏ i ∈ s, a i‖ ≤ s.card * (C + 1) ^ s.card * δ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      have hC0 : 0 ≤ C := (norm_nonneg (a i)).trans (hC' i)
      have hbs := hb_prod s
      have hid : b i * ∏ j ∈ s, b j - a i * ∏ j ∈ s, a j =
          (b i - a i) * ∏ j ∈ s, b j + a i * (∏ j ∈ s, b j - ∏ j ∈ s, a j) := by ring
      calc ‖b i * ∏ j ∈ s, b j - a i * ∏ j ∈ s, a j‖
          ≤ ‖(b i - a i) * ∏ j ∈ s, b j‖ + ‖a i * (∏ j ∈ s, b j - ∏ j ∈ s, a j)‖ := by
            rw [hid]; exact norm_add_le _ _
        _ = ‖a i - b i‖ * ‖∏ j ∈ s, b j‖ + ‖a i‖ * ‖∏ j ∈ s, b j - ∏ j ∈ s, a j‖ := by
            rw [norm_mul, norm_mul, norm_sub_rev]
        _ ≤ δ * (C + 1) ^ s.card + C * (s.card * (C + 1) ^ s.card * δ) := by
            gcongr
            · exact (hab i).le
            · exact hC' i
        _ ≤ 1 * (C + 1) ^ (s.card + 1) * δ + (C + 1) * (s.card * (C + 1) ^ s.card * δ) := by
            have h1 : 1 ≤ C + 1 := by linarith
            have hpow : (C + 1) ^ s.card ≤ (C + 1) ^ (s.card + 1) :=
              pow_le_pow_right₀ h1 (Nat.le_succ s.card)
            have hmul1 : δ * (C + 1) ^ s.card ≤ 1 * (C + 1) ^ (s.card + 1) * δ := by
              nlinarith
            have hmul2 : C * (s.card * (C + 1) ^ s.card * δ) ≤
                (C + 1) * (s.card * (C + 1) ^ s.card * δ) := by
              have : 0 ≤ (s.card : ℝ) * (C + 1) ^ s.card * δ := by positivity
              nlinarith
            exact add_le_add hmul1 hmul2
        _ = ((s.card + 1 : ℕ) : ℝ) * (C + 1) ^ (s.card + 1) * δ := by
            push_cast
            rw [pow_succ']
            ring
  have h1 : m₁.prod = ∏ i : Fin k, a i := by
    rw [hm₁]
    exact (Finset.prod_eq_multiset_prod Finset.univ a).symm
  have h2 : m₂.prod = ∏ i : Fin k, b i := by
    rw [hm₂]
    exact (Finset.prod_eq_multiset_prod Finset.univ b).symm
  have hcard : m₁.card = k := by simp [hm₁]
  rw [h1, h2, hcard]
  simpa using hprod Finset.univ

private lemma real_mul_pos_of_norm_sub_lt {x₁ x₂ : ℝ} {y : ℂ} (_hy : y ≠ 0)
    (h₁ : ‖(x₁ : ℂ) - y‖ < ‖y‖) (h₂ : ‖(x₂ : ℂ) - y‖ < ‖y‖) : 0 < x₁ * x₂ := by
  have hsq (x : ℝ) (hx : ‖(x : ℂ) - y‖ < ‖y‖) : 0 < x * y.re := by
    have hlt : ‖(x : ℂ) - y‖ ^ 2 < ‖y‖ ^ 2 := by
      nlinarith [hx, norm_nonneg ((x : ℂ) - y), norm_nonneg y]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at hlt
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
      mul_neg, neg_mul, neg_neg] at hlt
    nlinarith [sq_nonneg x]
  have h1 := hsq x₁ h₁
  have h2 := hsq x₂ h₂
  have hyre : 0 < y.re ^ 2 := sq_pos_of_ne_zero (fun h0 ↦ by simp [h0] at h1)
  have hmul : 0 < (x₁ * x₂) * y.re ^ 2 := by nlinarith
  exact (mul_pos_iff_of_pos_right hyre).mp hmul

/-- **Critical eigenvalue crossing along a continuous matrix family**: if `G` is continuous at `0`,
`G 0` satisfies `(SN1)` with `κ` eigenvalues of negative real part, and `det (G s₁)` and
`det (G s₂)` have opposite signs for `s₁ ∈ (-ε₀, 0)` and `s₂ ∈ (0, ε₀)`, then on a neighborhood
`(-ε, ε)` both `G s₁` and `G s₂` are spectrally hyperbolic with negative-real-part root counts `κ`
and `κ + 1` (in one of the two orders). -/
theorem exists_critical_eigenvalue_crossing {G : ℝ → Matrix M M ℝ} {κ : ℕ}
    {v w : M → ℝ} (hGc : ContinuousAt G 0) (hSN1 : IsSN1 (G 0) κ v w)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hdet_opp : ∀ s₁ ∈ Ioo (-ε₀) 0, ∀ s₂ ∈ Ioo 0 ε₀, (G s₁).det * (G s₂).det < 0) :
    ∃ ε ∈ Ioo 0 ε₀, ∀ s₁ ∈ Ioo (-ε) 0, ∀ s₂ ∈ Ioo 0 ε,
      (G s₁).IsSpectrallyHyperbolic ∧ (G s₂).IsSpectrallyHyperbolic ∧
      ((((G s₁).charpoly.map (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ z.re < 0) = κ ∧
        ((G s₂).charpoly.map (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ z.re < 0) = κ + 1) ∨
       (((G s₁).charpoly.map (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ z.re < 0) = κ + 1 ∧
        ((G s₂).charpoly.map (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ z.re < 0) = κ)) := by
  classical
  let P : ℝ → ℂ[X] := fun s ↦ (G s).charpoly.map (algebraMap ℝ ℂ)
  let roots₀ := (P 0).roots
  have hroot0 : (G 0).charpoly.IsRoot 0 := by
    rw [← Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic (G 0)).ne_zero, hSN1.1]
    exact one_pos
  have hmem0 : (0 : ℂ) ∈ roots₀ := by
    rw [Polynomial.mem_roots ((Matrix.charpoly_monic (G 0)).map _).ne_zero, Polynomial.IsRoot,
      Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.IsRoot.eq_zero hroot0, map_zero]
  let roots₀' := roots₀.erase 0
  have hcons0 : 0 ::ₘ roots₀' = roots₀ := Multiset.cons_erase hmem0
  have hcount0 : roots₀.count 0 = 1 := by
    rw [Polynomial.count_roots,
      show (0 : ℂ) = algebraMap ℝ ℂ 0 from (map_zero _).symm,
      ← Polynomial.eq_rootMultiplicity_map (FaithfulSMul.algebraMap_injective ℝ ℂ), hSN1.1]
  have h0_not_mem : (0 : ℂ) ∉ roots₀' := by
    intro h
    have he := Multiset.count_erase_self (0 : ℂ) roots₀
    have hc : 0 < roots₀'.count 0 := Multiset.count_pos.mpr h
    rw [hcount0] at he
    change roots₀'.count 0 = 1 - 1 at he
    omega
  have hnz_roots₀' : ∀ z ∈ roots₀', z ≠ 0 ∧ z.re ≠ 0 := fun z hz ↦ by
    have hne : z ≠ 0 := fun h0 ↦ h0_not_mem (h0 ▸ hz)
    have hmem : z ∈ roots₀ := hcons0 ▸ Multiset.mem_cons_of_mem hz
    rw [Polynomial.mem_roots ((Matrix.charpoly_monic (G 0)).map _).ne_zero, Polynomial.IsRoot,
      Polynomial.eval_map] at hmem
    exact ⟨hne, hSN1.2.2.2.2.2.1 z hmem hne⟩
  let C : ℝ := 1 + ∑ z ∈ roots₀'.toFinset, ‖z‖
  have hC_pos : 0 ≤ C := by positivity
  have hC_bound : ∀ z ∈ roots₀', ‖z‖ ≤ C := fun z hz ↦ by
    have hle := Finset.single_le_sum (fun w _ ↦ norm_nonneg w) (Multiset.mem_toFinset.mpr hz)
    linarith
  have hprod0_ne : roots₀'.prod ≠ 0 := fun h0 ↦
    h0_not_mem (Multiset.prod_eq_zero_iff.mp h0)
  let r_sep : ℝ :=
    if hne : roots₀'.toFinset.Nonempty then roots₀'.toFinset.inf' hne (fun z ↦ |z.re| / 3) else 1
  have hr_sep_pos : 0 < r_sep := by
    dsimp only [r_sep]
    split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun z hz ↦
        div_pos (abs_pos.mpr (hnz_roots₀' z (Multiset.mem_toFinset.mp hz)).2) (by norm_num)
    · exact one_pos
  have hr_sep_bound : ∀ z ∈ roots₀', 3 * r_sep ≤ |z.re| := fun z hz ↦ by
    have hmem := Multiset.mem_toFinset.mpr hz
    have hinf : r_sep ≤ |z.re| / 3 := by
      dsimp only [r_sep]
      split_ifs with hne
      · exact Finset.inf'_le (fun w ↦ |w.re| / 3) hmem
      · exact absurd ⟨z, hmem⟩ hne
    linarith
  let den : ℝ := (roots₀'.card + 1 : ℝ) * (C + 1) ^ roots₀'.card
  have hden_pos : 0 < den := by positivity
  let δ : ℝ := min r_sep (min (1 / 2) (‖roots₀'.prod‖ / (2 * den)))
  have hδ_pos : 0 < δ := lt_min hr_sep_pos (lt_min (by norm_num)
    (div_pos (norm_pos_iff.mpr hprod0_ne) (by positivity)))
  have hP_cont : ∀ i ≤ Fintype.card M, ContinuousAt (fun s ↦ (P s).coeff i) 0 := fun i _ ↦ by
    have heq : (fun s ↦ (P s).coeff i) = fun s ↦ Complex.ofReal ((G s).charpoly.coeff i) := by
      funext s; simp [P]
    rw [heq]
    exact Complex.continuous_ofReal.continuousAt.comp (continuousAt_charpoly_coeff hGc i)
  have hP_deg : ∀ᶠ s in 𝓝 (0 : ℝ), (P s).degree = Fintype.card M := Filter.Eventually.of_forall
    fun s ↦ by
      rw [show P s = (G s).charpoly.map (algebraMap ℝ ℂ) from rfl,
        (Matrix.charpoly_monic (G s)).degree_map, Matrix.charpoly_degree_eq_dim]
  have hev_rel := Polynomial.eventually_rel_roots_norm_sub_lt hP_cont hP_deg hδ_pos
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.mem_nhds_iff.mp hev_rel
  refine ⟨min (ε₀ / 2) ε₁, ⟨lt_min (half_pos hε₀) hε₁,
    (min_le_left _ _).trans_lt (half_lt_self hε₀)⟩, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  have hs₁0 : s₁ ∈ Ioo (-ε₀) 0 :=
    ⟨by linarith [hs₁.1, min_le_left (ε₀ / 2) ε₁], hs₁.2⟩
  have hs₂0 : s₂ ∈ Ioo 0 ε₀ :=
    ⟨hs₂.1, by linarith [hs₂.2, min_le_left (ε₀ / 2) ε₁]⟩
  have hdet_mul := hdet_opp s₁ hs₁0 s₂ hs₂0
  have hdet₁_ne : (G s₁).det ≠ 0 := fun h0 ↦ by simp [h0] at hdet_mul
  have hdet₂_ne : (G s₂).det ≠ 0 := fun h0 ↦ by simp [h0] at hdet_mul
  have hrel (s : ℝ) (hs : s ∈ Ioo (-(min (ε₀ / 2) ε₁)) (min (ε₀ / 2) ε₁)) :
      ∃ (μ : ℂ) (rs' : Multiset ℂ), (P s).roots = μ ::ₘ rs' ∧ ‖μ‖ < δ ∧
        roots₀'.Rel (fun z w ↦ ‖z - w‖ < δ) rs' := by
    have hmem_ball : s ∈ Metric.ball (0 : ℝ) ε₁ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hs.1, min_le_right (ε₀ / 2) ε₁],
        by linarith [hs.2, min_le_right (ε₀ / 2) ε₁]⟩
    have hrel0 := hball hmem_ball
    change Multiset.Rel (fun z w ↦ ‖z - w‖ < δ) roots₀ (P s).roots at hrel0
    rw [← hcons0] at hrel0
    obtain ⟨μ, rs', hμ, hrs', heq_rs⟩ := Multiset.rel_cons_left.mp hrel0
    exact ⟨μ, rs', heq_rs, by simpa using hμ, hrs'⟩
  have analyze (s : ℝ) (hs : s ∈ Ioo (-(min (ε₀ / 2) ε₁)) (min (ε₀ / 2) ε₁))
      (hdet_ne : (G s).det ≠ 0) :
      ∃ (μ : ℝ) (rs' : Multiset ℂ), (P s).roots = (μ : ℂ) ::ₘ rs' ∧ μ ≠ 0 ∧
        ‖rs'.prod - roots₀'.prod‖ < ‖roots₀'.prod‖ ∧
        (∀ w ∈ rs', w.re ≠ 0) ∧
        rs'.countP (fun z : ℂ ↦ z.re < 0) = κ ∧
        ((G s).det : ℂ) = (μ : ℂ) * rs'.prod := by
    obtain ⟨μc, rs', hroots, hμ_norm, hrel'⟩ := hrel s hs
    have hnorm_rs' : ∀ z ∈ roots₀', ∀ w ∈ rs', ‖z - w‖ < δ →
        (z.re < 0 ↔ w.re < 0) ∧ w.re ≠ 0 ∧ 2 * δ < ‖w‖ := by
      intro z hz w _ hzw
      have hre : |w.re - z.re| < δ := by
        calc |w.re - z.re| = |(w - z).re| := by simp
          _ ≤ ‖w - z‖ := Complex.abs_re_le_norm _
          _ = ‖z - w‖ := norm_sub_rev _ _
          _ < δ := hzw
      have hδ_le_r : δ ≤ r_sep := min_le_left _ _
      have hz_re := hr_sep_bound z hz
      have hle_abs : 2 * δ < |w.re| := by
        have := abs_sub_abs_le_abs_sub z.re w.re
        rw [abs_sub_comm] at this
        linarith
      have hw_nz : w.re ≠ 0 := fun h0 ↦ by simp [h0] at hle_abs; linarith
      have hw_norm : 2 * δ < ‖w‖ := hle_abs.trans_le (Complex.abs_re_le_norm w)
      refine ⟨⟨fun hz_neg ↦ ?_, fun hw_neg ↦ ?_⟩, hw_nz, hw_norm⟩
      · have : |z.re| = -z.re := abs_of_neg hz_neg
        linarith [abs_lt.mp hre]
      · by_contra hz_not
        have : |z.re| = z.re := abs_of_nonneg (not_lt.mp hz_not)
        linarith [abs_lt.mp hre]
    have hw_big : ∀ w ∈ rs', 2 * δ < ‖w‖ ∧ w.re ≠ 0 := by
      intro w hw
      obtain ⟨k, a, b, ha, hb, hab⟩ := Multiset.rel_iff_exists_fin.mp hrel'
      rw [hb] at hw
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hw
      have hz : a i ∈ roots₀' := ha ▸ Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
      have hb_mem : b i ∈ rs' := hb ▸ Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
      have h3 := hnorm_rs' (a i) hz (b i) hb_mem (hab i)
      exact ⟨h3.2.2, h3.2.1⟩
    have hconj : starRingEnd ℂ μc = μc := by
      have hmem_μ : μc ∈ (P s).roots := hroots ▸ Multiset.mem_cons_self _ _
      rw [Polynomial.mem_roots ((Matrix.charpoly_monic (G s)).map _).ne_zero, Polynomial.IsRoot,
        Polynomial.eval_map] at hmem_μ
      have hmem_star : starRingEnd ℂ μc ∈ (P s).roots := by
        rw [Polynomial.mem_roots ((Matrix.charpoly_monic (G s)).map _).ne_zero, Polynomial.IsRoot,
          Polynomial.eval_map]
        have hst : starRingEnd ℂ (Polynomial.eval₂ (algebraMap ℝ ℂ) μc (G s).charpoly) =
            Polynomial.eval₂ (algebraMap ℝ ℂ) (starRingEnd ℂ μc) (G s).charpoly := by
          rw [Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
            Polynomial.sum_def, map_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [map_mul, map_pow]
          change (starRingEnd ℂ) (((G s).charpoly.coeff n : ℝ) : ℂ) * (starRingEnd ℂ) μc ^ n =
            (((G s).charpoly.coeff n : ℝ) : ℂ) * (starRingEnd ℂ) μc ^ n
          rw [Complex.conj_ofReal]
        rw [← hst, hmem_μ, map_zero]
      rw [hroots, Multiset.mem_cons] at hmem_star
      rcases hmem_star with h | h
      · exact h
      · exfalso
        have h1 := (hw_big (starRingEnd ℂ μc) h).1
        have h2 : ‖starRingEnd ℂ μc‖ = ‖μc‖ := Complex.norm_conj μc
        linarith
    let μ : ℝ := μc.re
    have hμc_eq : (μ : ℂ) = μc := Complex.conj_eq_iff_re.mp hconj
    have hdet_eq : ((G s).det : ℂ) = (μ : ℂ) * rs'.prod := by
      rw [det_eq_roots_prod_complex, hroots, hμc_eq, Multiset.prod_cons]
    have hμ_ne : μ ≠ 0 := by
      intro h0
      rw [h0, Complex.ofReal_zero, zero_mul] at hdet_eq
      exact hdet_ne (Complex.ofReal_inj.mp hdet_eq)
    have hprod_lt : ‖rs'.prod - roots₀'.prod‖ < ‖roots₀'.prod‖ := by
      have hδ1 : δ ≤ 1 := by
        have := (min_le_right r_sep (min (1 / 2) (‖roots₀'.prod‖ / (2 * den)))).trans
          (min_le_left (1 / 2) (‖roots₀'.prod‖ / (2 * den)))
        linarith
      have h1 := multiset_prod_sub_lt_of_rel hδ_pos.le hδ1 hC_bound hrel'
      have hδ_le : δ ≤ ‖roots₀'.prod‖ / (2 * den) :=
        (min_le_right _ _).trans (min_le_right _ _)
      calc ‖rs'.prod - roots₀'.prod‖
          ≤ roots₀'.card * (C + 1) ^ roots₀'.card * δ := h1
        _ ≤ den * (‖roots₀'.prod‖ / (2 * den)) := by
            have : (roots₀'.card : ℝ) * (C + 1) ^ roots₀'.card ≤ den := by
              dsimp only [den]
              have : 0 ≤ (C + 1) ^ roots₀'.card := by positivity
              nlinarith
            exact mul_le_mul this hδ_le hδ_pos.le hden_pos.le
        _ = ‖roots₀'.prod‖ / 2 := by field_simp
        _ < ‖roots₀'.prod‖ := half_lt_self (norm_pos_iff.mpr hprod0_ne)
    have hcount_neg : rs'.countP (fun z : ℂ ↦ z.re < 0) = κ := by
      have heq_p := multiset_rel_countP_eq hrel' (p := fun z : ℂ ↦ z.re < 0)
        (q := fun z : ℂ ↦ z.re < 0) fun z hz w hw hzw ↦ (hnorm_rs' z hz w hw hzw).1
      rw [← heq_p]
      have hk_eq := hSN1.2.2.2.2.2.2.1
      change roots₀.countP (fun z : ℂ ↦ z.re < 0) = κ at hk_eq
      rw [← hcons0, Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ z.re < 0) roots₀'
        (show ¬ ((0 : ℂ).re < 0) by norm_num)] at hk_eq
      exact hk_eq
    exact ⟨μ, rs', hμc_eq ▸ hroots, hμ_ne, hprod_lt, fun w hw ↦ (hw_big w hw).2, hcount_neg,
      hdet_eq⟩
  obtain ⟨μ₁, rs₁', hroots₁, hμ₁_ne, hprod₁, hrs₁_nz, hc₁, hdet₁_eq⟩ :=
    analyze s₁ ⟨hs₁.1, hs₁.2.trans (lt_min (half_pos hε₀) hε₁)⟩ hdet₁_ne
  obtain ⟨μ₂, rs₂', hroots₂, hμ₂_ne, hprod₂, hrs₂_nz, hc₂, hdet₂_eq⟩ :=
    analyze s₂ ⟨(neg_lt_zero.mpr (lt_min (half_pos hε₀) hε₁)).trans hs₂.1, hs₂.2⟩ hdet₂_ne
  have hhyp (s : ℝ) (μ : ℝ) (rs' : Multiset ℂ) (hroots : (P s).roots = (μ : ℂ) ::ₘ rs')
      (hμ : μ ≠ 0) (hrs : ∀ w ∈ rs', w.re ≠ 0) : (G s).IsSpectrallyHyperbolic := by
    rw [Matrix.isSpectrallyHyperbolic_iff]
    intro z hz
    have hz_mem : z ∈ (P s).roots := by
      rw [Polynomial.mem_roots ((Matrix.charpoly_monic (G s)).map _).ne_zero, Polynomial.IsRoot,
        Polynomial.eval_map]
      exact hz
    rw [hroots, Multiset.mem_cons] at hz_mem
    rcases hz_mem with rfl | hz'
    · simpa using hμ
    · exact hrs z hz'
  have hq₁_eq : (((G s₁).det / μ₁ : ℝ) : ℂ) = rs₁'.prod := by
    have hμ₁_c : (μ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₁_ne
    rw [Complex.ofReal_div, hdet₁_eq, mul_div_cancel_left₀ _ hμ₁_c]
  have hq₂_eq : (((G s₂).det / μ₂ : ℝ) : ℂ) = rs₂'.prod := by
    have hμ₂_c : (μ₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₂_ne
    rw [Complex.ofReal_div, hdet₂_eq, mul_div_cancel_left₀ _ hμ₂_c]
  have hq_pos : 0 < ((G s₁).det / μ₁) * ((G s₂).det / μ₂) :=
    real_mul_pos_of_norm_sub_lt hprod0_ne (hq₁_eq ▸ hprod₁) (hq₂_eq ▸ hprod₂)
  have hμ_opp : μ₁ * μ₂ < 0 := by
    have hmul_eq :
        (G s₁).det * (G s₂).det = (μ₁ * μ₂) * (((G s₁).det / μ₁) * ((G s₂).det / μ₂)) := by
      field_simp
    nlinarith
  refine ⟨hhyp s₁ μ₁ rs₁' hroots₁ hμ₁_ne hrs₁_nz, hhyp s₂ μ₂ rs₂' hroots₂ hμ₂_ne hrs₂_nz, ?_⟩
  rcases lt_or_gt_of_ne hμ₁_ne with h1n | h1p
  · have h2p : 0 < μ₂ := by nlinarith
    right
    refine ⟨?_, ?_⟩
    · change (P s₁).roots.countP (fun z : ℂ ↦ z.re < 0) = κ + 1
      rw [hroots₁, Multiset.countP_cons_of_pos (p := fun z : ℂ ↦ z.re < 0) rs₁'
        (by simpa using h1n), hc₁]
    · change (P s₂).roots.countP (fun z : ℂ ↦ z.re < 0) = κ
      rw [hroots₂, Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ z.re < 0) rs₂'
        (by simpa using not_lt.mpr h2p.le), hc₂]
  · have h2n : μ₂ < 0 := by nlinarith
    left
    refine ⟨?_, ?_⟩
    · change (P s₁).roots.countP (fun z : ℂ ↦ z.re < 0) = κ
      rw [hroots₁, Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ z.re < 0) rs₁'
        (by simpa using not_lt.mpr h1p.le), hc₁]
    · change (P s₂).roots.countP (fun z : ℂ ↦ z.re < 0) = κ + 1
      rw [hroots₂, Multiset.countP_cons_of_pos (p := fun z : ℂ ↦ z.re < 0) rs₂'
        (by simpa using h2n), hc₂]

end SpectralContinuity

end Papers.arxiv_2209_14705
