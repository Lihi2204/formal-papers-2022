module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kaminaga, "Perturbation of
   discriminant for one-dimensional discrete Schr\"odinger operator with sparse periodic
   potential", arXiv:2211.03326 (v1), https://arxiv.org/abs/2211.03326. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03326.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.Complex.ContinuousRoots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Spectral Characterization and Floquet Theory for Complex Periodic Potentials

Bloch–Floquet spectral characterization for whole-line one-dimensional discrete Schrödinger
operators with complex $L$-periodic potentials, Floquet spectrum decomposition, continuous
Floquet eigenvalue branches, free-Laplacian spectrum, Cauchy–Riemann orthogonality of level
curves, the $L = 3$, $v = 2i$ spectral curve example, and pure-imaginary symmetry.

## Main declarations

- `latticeEquiv1D`, `blochTransform1D`, `complexBlochMatrix`, `complexBlochTwistMap`,
  `complexFiberMatrixOp`: 1D unitary Bloch–Floquet transform, boundary-twisted Bloch matrix,
  and fiberwise multiplication operator on $L^2(\mathbb{R}/\mathbb{Z}; \mathbb{C})^L$.
- `blochTransform1D_conj_complexDiscreteSchrodinger`, `mem_spectrum_complexFiberMatrixOp_iff`,
  `det_complexBlochMatrix_sub_eq_zero_iff`: unitary conjugation to the Bloch fiber operator,
  approximate-eigenvector spectral criterion, and determinant-discriminant equivalence.
- `mem_spectrum_complexDiscreteSchrodinger_iff`, `spectrum_complexDiscreteSchrodinger_eq`,
  `mem_spectrum_sparseSchrodinger_iff`, `spectrum_sparseSchrodinger_eq`: characterization
  $\sigma(H) = \{ E \in \mathbb{C} : \Delta_L(E) \in [-2, 2] \}$.
- `spectrum_complex_sparseSchrodinger_zero`: free-Laplacian spectrum $\sigma(H_0) = [-2, 2]$.
- `spectrum_complexDiscreteSchrodinger_eq_iUnion_floquetSpectrum`, `disjoint_floquetSpectrum`,
  `spectrum_sparseSchrodinger_eq_iUnion_sparseFloquetSpectrum`, `disjoint_sparseFloquetSpectrum`,
  `mem_floquetSpectrum_iff_charpoly_eq`, `exists_continuousOn_floquetEigenvalues`:
  Floquet spectrum disjoint union, monodromy eigenvalue equivalence, and continuous branches.
- `cauchyRiemann_grad_orthogonal`, `hillDiscriminant_grad_orthogonal`,
  `discriminant_three_eq`, `discriminant_three_two_mul_I_re`,
  `discriminant_three_two_mul_I_im`, `mem_sparseFloquetSpectrum_three_two_mul_I_iff`:
  Cauchy–Riemann orthogonality and the $L = 3, v = 2i$ example.
- `discriminant_neg_conj_of_re_eq_zero`, `neg_conj_mem_spectrum_iff_of_re_eq_zero`:
  symmetry of the discriminant and spectrum about the imaginary axis when $\Re(v) = 0$.

## Source correspondence

Corresponds to `SparsePeriodicPotentialArXiv.tex`
(`arXiv:2211.03326v1`), Section 2 (lines 249–300): spectral characterization, free Laplacian
remark, Floquet spectrum disjoint union (`\label{eq:union}`), Cauchy–Riemann orthogonality,
Example `\label{ex:L3}` / Figure `\label{fig:L3a2explain}` (`L3a2explain.png`), and
pure-imaginary symmetry remark.
-/

public section

noncomputable section

open scoped ComplexConjugate ENNReal Matrix
open Polynomial

namespace Papers.arxiv_2211_03326

/-! ### 1. 1D Complex Bloch–Floquet Conjugation & Spectral Characterization -/

/-- Euclidean decomposition $\mathbb{Z} \simeq \mathbb{Z} \times \mathrm{Fin}\,L$ sending
$n \mapsto (\lfloor n / L \rfloor, n \bmod L)$ for $1 \le L$. -/
def latticeEquiv1D (L : ℕ) (hL : 1 ≤ L) : ℤ ≃ ℤ × Fin L where
  toFun n :=
    (n / (L : ℤ), ⟨(n % (L : ℤ)).toNat, Int.ofNat_lt.mp <| by
      have hLpos : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hL
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hLpos.ne')]
      exact Int.emod_lt_of_pos _ hLpos⟩)
  invFun kr := (L : ℤ) * kr.1 + (kr.2 : ℤ)
  left_inv n := by
    have hLpos : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hL
    dsimp only
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hLpos.ne'), Int.mul_ediv_add_emod]
  right_inv kr := by
    have hLpos : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hL
    ext <;> dsimp only
    · rw [Int.mul_add_ediv_left _ _ hLpos.ne',
        Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr kr.2.isLt), add_zero]
    · rw [Int.mul_add_emod_self_left,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr kr.2.isLt), Int.toNat_natCast]

/-- Evaluation of `(latticeEquiv1D L hL).symm (k, r)`. -/
@[simp] lemma latticeEquiv1D_symm_apply (L : ℕ) (hL : 1 ≤ L) (k : ℤ) (r : Fin L) :
    (latticeEquiv1D L hL).symm (k, r) = (L : ℤ) * k + (r : ℤ) := by rfl

private lemma latticeEquiv1D_eq_add (L : ℕ) (hL : 1 ≤ L) (n : ℤ) :
    n = (L : ℤ) * (latticeEquiv1D L hL n).1 + ((latticeEquiv1D L hL n).2 : ℤ) :=
  ((latticeEquiv1D L hL).left_inv n).symm

private def stepPlus1D (L : ℕ) (hL : 1 ≤ L) (r : Fin L) : Fin L :=
  ⟨((r : ℕ) + 1) % L, Nat.mod_lt _ hL⟩

private def stepMinus1D (L : ℕ) (hL : 1 ≤ L) (r : Fin L) : Fin L :=
  ⟨((r : ℕ) + L - 1) % L, Nat.mod_lt _ hL⟩

@[simp] private lemma stepMinus1D_stepPlus1D {L : ℕ} (hL : 1 ≤ L) (r : Fin L) :
    stepMinus1D L hL (stepPlus1D L hL r) = r := by
  ext; simp only [stepMinus1D, stepPlus1D, Fin.val_mk]; have hlt := r.isLt
  by_cases hw : (r : ℕ) + 1 = L
  · rw [hw, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]; omega
  · rw [Nat.mod_eq_of_lt (by omega : (r : ℕ) + 1 < L),
      show (r : ℕ) + 1 + L - 1 = (r : ℕ) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

@[simp] private lemma stepPlus1D_stepMinus1D {L : ℕ} (hL : 1 ≤ L) (r : Fin L) :
    stepPlus1D L hL (stepMinus1D L hL r) = r := by
  ext; simp only [stepPlus1D, stepMinus1D, Fin.val_mk]; have hlt := r.isLt
  by_cases hz : (r : ℕ) = 0
  · rw [hz, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
      show L - 1 + 1 = L by omega, Nat.mod_self]
  · rw [show (r : ℕ) + L - 1 = (r : ℕ) - 1 + L by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : (r : ℕ) - 1 < L),
      show (r : ℕ) - 1 + 1 = (r : ℕ) by omega, Nat.mod_eq_of_lt hlt]

private lemma stepPlus1D_eq_iff {L : ℕ} (hL : 1 ≤ L) (r r' : Fin L) :
    stepPlus1D L hL r = r' ↔ r = stepMinus1D L hL r' :=
  ⟨fun h ↦ by rw [← h, stepMinus1D_stepPlus1D], fun h ↦ by rw [h, stepPlus1D_stepMinus1D]⟩

private lemma wrapPlus1D_iff {L : ℕ} (hL : 1 ≤ L) (r : Fin L) :
    (r : ℕ) + 1 = L ↔ (stepPlus1D L hL r : ℕ) = 0 := by
  simp only [stepPlus1D, Fin.val_mk]; have hlt := r.isLt
  refine ⟨fun h ↦ by rw [h, Nat.mod_self], fun h ↦ ?_⟩
  by_contra hne; rw [Nat.mod_eq_of_lt (by omega : (r : ℕ) + 1 < L)] at h; omega

private def cellSliceEquiv1D (L : ℕ) (hL : 1 ≤ L) :
    lp (fun _ : ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin L ↦ lp (fun _ : ℤ ↦ ℂ) 2) :=
  let e := latticeEquiv1D L hL
  have hslice : ∀ f : PiLp 2 (fun _ : Fin L ↦ lp (fun _ : ℤ ↦ ℂ) 2),
      Summable (fun n ↦ ‖f (e n).2 (-(e n).1)‖ ^ (2 : ℝ)) ∧
      ∑' n, ‖f (e n).2 (-(e n).1)‖ ^ (2 : ℝ) = ‖f‖ ^ (2 : ℝ) := fun f ↦ by
    let Φ : ℤ ≃ (Σ _ : Fin L, ℤ) :=
      e.trans ⟨fun kr ↦ ⟨kr.2, -kr.1⟩, fun rk ↦ (-rk.2, rk.1),
        fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
    have hsig : Summable fun x : Σ _ : Fin L, ℤ ↦ ‖f x.1 x.2‖ ^ (2 : ℝ) :=
      (summable_sigma_of_nonneg (fun _ ↦ by positivity)).2
        ⟨fun r ↦ by simpa using (lp.memℓp (f r)).summable (by norm_num), Summable.of_finite⟩
    refine ⟨(Φ.summable_iff (f := fun x : Σ _ : Fin L, ℤ ↦ ‖f x.1 x.2‖ ^ (2 : ℝ))).mpr hsig, ?_⟩
    calc ∑' n : ℤ, ‖f (e n).2 (-(e n).1)‖ ^ (2 : ℝ)
        = ∑' x : Σ _ : Fin L, ℤ, ‖f x.1 x.2‖ ^ (2 : ℝ) :=
          Φ.tsum_eq fun x : Σ _ : Fin L, ℤ ↦ ‖f x.1 x.2‖ ^ (2 : ℝ)
      _ = ∑ r : Fin L, ∑' k : ℤ, ‖f r k‖ ^ (2 : ℝ) := by rw [hsig.tsum_sigma, tsum_fintype]
      _ = ∑ r : Fin L, ‖f r‖ ^ (2 : ℝ) := Finset.sum_congr rfl fun r _ ↦ by
          simpa using (lp.norm_rpow_eq_tsum (by norm_num) (f r)).symm
      _ = ‖f‖ ^ (2 : ℝ) := by rw [Real.rpow_two, PiLp.norm_sq_eq_of_L2]; simp
  let toFun : lp (fun _ : ℤ ↦ ℂ) 2 → PiLp 2 (fun _ : Fin L ↦ lp (fun _ : ℤ ↦ ℂ) 2) := fun ψ ↦
    WithLp.toLp 2 fun r ↦ ⟨fun k ↦ ψ (e.symm (-k, r)), by
      have h := Memℓp.indicator_comp (s := Set.univ) (g := fun k ↦ e.symm (-k, r))
        (lp.memℓp ψ) fun _ _ _ _ heq ↦ by simpa using congrArg (fun n ↦ (e n).1) heq
      rwa [Set.indicator_univ] at h⟩
  let invFun : PiLp 2 (fun _ : Fin L ↦ lp (fun _ : ℤ ↦ ℂ) 2) → lp (fun _ : ℤ ↦ ℂ) 2 := fun f ↦
    ⟨fun n ↦ f (e n).2 (-(e n).1), memℓp_gen (by simpa using (hslice f).1)⟩
  have hinv_norm : ∀ f, ‖invFun f‖ = ‖f‖ := fun f ↦ by
    have h1 : ‖invFun f‖ ^ (2 : ℝ) = ∑' i : ℤ, ‖invFun f i‖ ^ (2 : ℝ) := by
      simpa [ENNReal.toReal_ofNat] using
        lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (invFun f)
    exact Real.rpow_left_injOn (by norm_num : (2 : ℝ) ≠ 0) (norm_nonneg _) (norm_nonneg _)
      (h1.trans (hslice f).2)
  LinearIsometryEquiv.ofBounds
    { toFun := toFun, invFun := invFun, left_inv := fun _ ↦ by ext; simp [toFun, invFun]
      right_inv := fun _ ↦ by ext; simp [toFun, invFun]
      map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl }
    (fun ψ ↦ le_of_eq ((hinv_norm (toFun ψ)).symm.trans
      (congrArg norm (by ext; simp [toFun, invFun]))))
    (fun f ↦ le_of_eq (hinv_norm f))

/-- One-dimensional unitary Bloch–Floquet Fourier transform
$\ell^2(\mathbb{Z}; \mathbb{C}) \simeq L^2(\mathbb{R}/\mathbb{Z}; \mathbb{C})^L$
for period $1 \le L$. -/
def blochTransform1D (L : ℕ) (hL : 1 ≤ L) :
    lp (fun _ : ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ]
      PiLp 2 (fun _ : Fin L ↦ MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :=
  (cellSliceEquiv1D L hL).trans
    (LinearIsometryEquiv.piLpCongrRight 2 fun _ ↦ (fourierBasis (T := (1 : ℝ))).repr.symm)

/-- Action of `blochTransform1D` on a single-site basis vector. -/
lemma blochTransform1D_single (L : ℕ) (hL : 1 ≤ L) (k : ℤ) (r' : Fin L) :
    blochTransform1D L hL (lp.single 2 ((latticeEquiv1D L hL).symm (k, r')) (1 : ℂ)) =
      PiLp.single 2 r' (fourierLp (T := (1 : ℝ)) 2 (-k)) := by
  let e := latticeEquiv1D L hL
  have hs : cellSliceEquiv1D L hL (lp.single 2 (e.symm (k, r')) (1 : ℂ)) =
      PiLp.single 2 r' (lp.single 2 (-k) (1 : ℂ)) := by
    ext r m
    change lp.single (E := fun _ : ℤ ↦ ℂ) 2 (e.symm (k, r')) (1 : ℂ) (e.symm (-m, r)) = _
    by_cases hrr' : r = r'
    · subst hrr'; rw [PiLp.single_eq_same]
      by_cases hmk : m = -k
      · subst hmk; simp
      · rw [lp.single_apply_ne (E := fun _ : ℤ ↦ ℂ) 2 _ _ fun h ↦
            hmk (neg_eq_iff_eq_neg.mp (congrArg Prod.fst (e.symm.injective h))),
          lp.single_apply_ne (E := fun _ : ℤ ↦ ℂ) 2 _ _ hmk]
    · rw [PiLp.single_eq_of_ne (p := 2) hrr', lp.single_apply_ne (E := fun _ : ℤ ↦ ℂ)
        2 _ _ fun h ↦ hrr' (congrArg Prod.snd (e.symm.injective h))]; rfl
  rw [blochTransform1D, LinearIsometryEquiv.trans_apply, hs,
    LinearIsometryEquiv.piLpCongrRight_single, HilbertBasis.repr_symm_single, coe_fourierBasis]

/-- Boundary-twisted 1D Bloch–Floquet matrix $M_V(\alpha) \in M_L(\mathbb{C})$ for a complex
potential $V : \mathbb{Z} \to \mathbb{C}$ and twist $\alpha \in \mathbb{R} / \mathbb{Z}$. -/
def complexBlochMatrix (V : ℤ → ℂ) (L : ℕ) (α : UnitAddCircle) :
    Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun r r' ↦
    (if r = r' then V (r : ℤ) else 0) +
      (if ((r : ℕ) + 1) % L = (r' : ℕ) then
        (if (r : ℕ) + 1 = L then fourier (T := (1 : ℝ)) 1 α else 1) else 0) +
      (if ((r : ℕ) + L - 1) % L = (r' : ℕ) then
        (if (r : ℕ) = 0 then fourier (T := (1 : ℝ)) (-1) α else 1) else 0)

/-- Definitional equality for `complexBlochMatrix`. -/
lemma complexBlochMatrix_def (V : ℤ → ℂ) (L : ℕ) (α : UnitAddCircle) :
    complexBlochMatrix V L α = Matrix.of fun (r r' : Fin L) ↦
      (if r = r' then V (r : ℤ) else 0) +
        (if ((r : ℕ) + 1) % L = (r' : ℕ) then
          (if (r : ℕ) + 1 = L then fourier (T := (1 : ℝ)) 1 α else 1) else 0) +
        (if ((r : ℕ) + L - 1) % L = (r' : ℕ) then
          (if (r : ℕ) = 0 then fourier (T := (1 : ℝ)) (-1) α else 1) else 0) := by rfl

/-- Entrywise evaluation of `complexBlochMatrix`. -/
@[simp, grind =] lemma complexBlochMatrix_apply (V : ℤ → ℂ) (L : ℕ) (α : UnitAddCircle)
    (r r' : Fin L) :
    complexBlochMatrix V L α r r' =
      (if r = r' then V (r : ℤ) else 0) +
        (if ((r : ℕ) + 1) % L = (r' : ℕ) then
          (if (r : ℕ) + 1 = L then fourier (T := (1 : ℝ)) 1 α else 1) else 0) +
        (if ((r : ℕ) + L - 1) % L = (r' : ℕ) then
          (if (r : ℕ) = 0 then fourier (T := (1 : ℝ)) (-1) α else 1) else 0) := by rfl

/-- Specialization of `complexBlochMatrix` at period $L = 1$. -/
lemma complexBlochMatrix_one (V : ℤ → ℂ) (α : UnitAddCircle) :
    complexBlochMatrix V 1 α =
      Matrix.of fun _ _ ↦ V 0 + fourier (T := (1 : ℝ)) 1 α + fourier (T := (1 : ℝ)) (-1) α := by
  ext r r'
  obtain rfl : r = 0 := Subsingleton.elim r 0
  obtain rfl : r' = 0 := Subsingleton.elim r' 0
  simp

/-- Continuity of the boundary-twisted Bloch matrix $\alpha \mapsto M_V(\alpha)$. -/
theorem continuous_complexBlochMatrix (V : ℤ → ℂ) (L : ℕ) :
    Continuous (complexBlochMatrix V L) := by
  refine continuous_matrix fun r r' ↦ Continuous.add (Continuous.add continuous_const ?_) ?_
  · split_ifs
    · exact (fourier (T := (1 : ℝ)) 1).continuous
    · exact continuous_const
    · exact continuous_const
  · split_ifs
    · exact (fourier (T := (1 : ℝ)) (-1)).continuous
    · exact continuous_const
    · exact continuous_const

/-- Continuous family of 1D Bloch–Floquet matrices on `UnitAddCircle`. -/
def complexBlochTwistMap (V : ℤ → ℂ) (L : ℕ) :
    C(UnitAddCircle, Matrix (Fin L) (Fin L) ℂ) :=
  ⟨complexBlochMatrix V L, continuous_complexBlochMatrix V L⟩

/-- Pointwise evaluation of `complexBlochTwistMap`. -/
@[simp, grind =] lemma complexBlochTwistMap_apply (V : ℤ → ℂ) (L : ℕ) (α : UnitAddCircle) :
    complexBlochTwistMap V L α = complexBlochMatrix V L α := by rfl

private abbrev L2Fin1D (L : ℕ) :=
  PiLp 2 (fun _ : Fin L ↦ MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))))

private abbrev complexMatEntry {L : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin L) (Fin L) ℂ)) (r r' : Fin L) :
    MeasureTheory.Lp ℂ ⊤ (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
  ContinuousMap.toLp ⊤ (AddCircle.haarAddCircle (T := (1 : ℝ))) ℂ
    ⟨fun α ↦ A α r r', A.continuous.matrix_elem r r'⟩

/-- Fiberwise matrix multiplication operator on $L^2(\mathbb{R}/\mathbb{Z}; \mathbb{C})^L$
induced by a continuous family $A \in C(\mathbb{R}/\mathbb{Z}, M_L(\mathbb{C}))$. -/
def complexFiberMatrixOp {L : ℕ} (A : C(UnitAddCircle, Matrix (Fin L) (Fin L) ℂ)) :
    PiLp 2 (fun _ : Fin L ↦ MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) →L[ℂ]
      PiLp 2 (fun _ : Fin L ↦ MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun r : Fin L ↦ ∑ r' : Fin L,
      (MeasureTheory.Lp.multiplicationOperator (complexMatEntry A r r')) ∘L
        (PiLp.proj 2 (fun _ : Fin L ↦
          MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) r'))

private lemma complexFiberMatrixOp_apply_ae {L : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin L) (Fin L) ℂ)) (f : L2Fin1D L) (r : Fin L) :
    ⇑(complexFiberMatrixOp A f r) =ᵐ[AddCircle.haarAddCircle (T := (1 : ℝ))]
      fun α ↦ ∑ r' : Fin L, A α r r' * f r' α := by
  classical
  let μ := AddCircle.haarAddCircle (T := (1 : ℝ))
  have hsum : ∀ (t : Finset (Fin L)) (g : Fin L → MeasureTheory.Lp ℂ 2 μ),
      ⇑(∑ i ∈ t, g i) =ᵐ[μ] fun α ↦ ∑ i ∈ t, g i α := fun t g ↦ by
    induction t using Finset.induction_on with
    | empty =>
      filter_upwards [MeasureTheory.Lp.coeFn_zero ℂ 2 μ] with α h
      rw [Finset.sum_empty, h, Pi.zero_apply, Finset.sum_empty]
    | insert a b ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [MeasureTheory.Lp.coeFn_add (g a) (∑ x ∈ b, g x), ih] with α h1 h2
      rw [h1, Pi.add_apply, h2]
  have hmul : ∀ r' : Fin L,
      ⇑(MeasureTheory.Lp.multiplicationOperator (complexMatEntry A r r') (f r')) =ᵐ[μ]
        fun α ↦ A α r r' * f r' α := fun r' ↦ by
    filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae (complexMatEntry A r r') (f r'),
      ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) μ
        ⟨fun α ↦ A α r r', A.continuous.matrix_elem r r'⟩] with α h1 h2
    rw [h1, smul_eq_mul, h2]; rfl
  rw [show complexFiberMatrixOp A f r = ∑ r' : Fin L,
      MeasureTheory.Lp.multiplicationOperator (complexMatEntry A r r') (f r') by
    simp [complexFiberMatrixOp]]
  filter_upwards [hsum Finset.univ _, MeasureTheory.ae_all_iff.mpr hmul] with α h1 h2
  rw [h1]; exact Finset.sum_congr rfl fun r' _ ↦ h2 r'

/-- **1D Complex Bloch–Floquet Unitary Conjugation**: `blochTransform1D` conjugates
`complexDiscreteSchrodinger (periodicComplexPotentialLp V hV)` to
`complexFiberMatrixOp (complexBlochTwistMap V L)`. -/
theorem blochTransform1D_conj_complexDiscreteSchrodinger {L : ℕ} {V : ℤ → ℂ}
    (hV : IsComplexPeriodicPotential L V) :
    (blochTransform1D L hV.one_le).conjStarAlgEquiv
        (complexDiscreteSchrodinger (periodicComplexPotentialLp V hV)) =
      complexFiberMatrixOp (complexBlochTwistMap V L) := by
  let hL := hV.one_le
  let e := latticeEquiv1D L hL
  let μ := AddCircle.haarAddCircle (T := (1 : ℝ))
  let F : ℤ → MeasureTheory.Lp ℂ 2 μ := fourierLp (T := (1 : ℝ)) 2
  have hadd : ∀ (k : ℤ) (r : Fin L), e.symm (k, r) + 1 =
      e.symm (if (r : ℕ) + 1 = L then k + 1 else k, stepPlus1D L hL r) := fun k r ↦ by
    simp only [e, latticeEquiv1D_symm_apply, stepPlus1D]
    by_cases hw : (r : ℕ) + 1 = L
    · simp only [hw, ↓reduceIte, Nat.mod_self, Nat.cast_zero, add_zero]
      have h' : ((r : ℕ) : ℤ) + 1 = (L : ℤ) := by exact_mod_cast hw
      linear_combination h'
    · simp only [hw, ↓reduceIte,
        Nat.mod_eq_of_lt (by omega : (r : ℕ) + 1 < L), Nat.cast_add, Nat.cast_one]; ring
  have hsub : ∀ (k : ℤ) (r : Fin L), e.symm (k, r) - 1 =
      e.symm (if (r : ℕ) = 0 then k - 1 else k, stepMinus1D L hL r) := fun k r ↦ by
    simp only [e, latticeEquiv1D_symm_apply, stepMinus1D]; have hlt := r.isLt
    by_cases hz : (r : ℕ) = 0
    · simp only [hz, ↓reduceIte, zero_add,
        Nat.mod_eq_of_lt (by omega : L - 1 < L), Nat.cast_zero]
      have h' : ((L - 1 : ℕ) : ℤ) = (L : ℤ) - 1 := by omega
      linear_combination -h'
    · simp only [hz, ↓reduceIte, show (r : ℕ) + L - 1 = (r : ℕ) - 1 + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (r : ℕ) - 1 < L)]
      have h' : (((r : ℕ) - 1 : ℕ) : ℤ) = ((r : ℕ) : ℤ) - 1 := by omega
      linear_combination -h'
  have hclm : ((blochTransform1D L hL).toLinearIsometry.toContinuousLinearMap ∘L
        complexDiscreteSchrodinger (periodicComplexPotentialLp V hV)) =
      (complexFiberMatrixOp (complexBlochTwistMap V L) ∘L
        (blochTransform1D L hL).toLinearIsometry.toContinuousLinearMap) := by
    refine lp.ext_continuousLinearMap (ENNReal.ofNat_ne_top (n := 2)) fun n ↦
      ContinuousLinearMap.ext_ring ?_
    obtain ⟨⟨k, r'⟩, rfl⟩ := e.symm.surjective n
    let a : ℤ := if (r' : ℕ) = 0 then k - 1 else k
    let b : ℤ := if (r' : ℕ) + 1 = L then k + 1 else k
    change blochTransform1D L hL
        (complexDiscreteSchrodinger (periodicComplexPotentialLp V hV)
          (lp.single 2 (e.symm (k, r')) (1 : ℂ))) =
      complexFiberMatrixOp (complexBlochTwistMap V L)
        (blochTransform1D L hL (lp.single 2 (e.symm (k, r')) (1 : ℂ)))
    have hHsingle : complexDiscreteSchrodinger (periodicComplexPotentialLp V hV)
          (lp.single 2 (e.symm (k, r')) (1 : ℂ)) =
        V (r' : ℤ) • lp.single 2 (e.symm (k, r')) (1 : ℂ) +
        lp.single 2 (e.symm (a, stepMinus1D L hL r')) (1 : ℂ) +
        lp.single 2 (e.symm (b, stepPlus1D L hL r')) (1 : ℂ) := by
      ext m
      rw [complexDiscreteSchrodinger_apply, periodicComplexPotentialLp_apply, lp.coeFn_add,
        lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : (lp.single (E := fun _ : ℤ ↦ ℂ) 2 (e.symm (k, r')) (1 : ℂ)) (m + 1) =
          (lp.single (E := fun _ : ℤ ↦ ℂ) 2 (e.symm (a, stepMinus1D L hL r')) (1 : ℂ)) m := by
        rw [← hsub k r']; simp only [lp.single_apply, Pi.single_apply]
        split_ifs <;> first | rfl | omega
      have h2 : (lp.single (E := fun _ : ℤ ↦ ℂ) 2 (e.symm (k, r')) (1 : ℂ)) (m - 1) =
          (lp.single (E := fun _ : ℤ ↦ ℂ) 2 (e.symm (b, stepPlus1D L hL r')) (1 : ℂ)) m := by
        rw [← hadd k r']; simp only [lp.single_apply, Pi.single_apply]
        split_ifs <;> first | rfl | omega
      have h3 : V m * (lp.single (E := fun _ : ℤ ↦ ℂ) 2 (e.symm (k, r')) (1 : ℂ)) m =
          V (r' : ℤ) * (lp.single (E := fun _ : ℤ ↦ ℂ) 2 (e.symm (k, r')) (1 : ℂ)) m := by
        by_cases hm : m = e.symm (k, r')
        · subst hm
          rw [latticeEquiv1D_symm_apply, add_comm, mul_comm (L : ℤ) k, hV.add_int_mul (r' : ℤ) k]
        · rw [lp.single_apply_ne (E := fun _ : ℤ ↦ ℂ) 2 _ _ hm, mul_zero, mul_zero]
      rw [h1, h2, h3]; ring
    rw [hHsingle, map_add, map_add, map_smul, blochTransform1D_single, blochTransform1D_single,
      blochTransform1D_single]
    refine PiLp.ext fun r ↦ ?_
    simp only [PiLp.add_apply, PiLp.smul_apply]
    have hF : ∀ m : ℤ, F m = ContinuousMap.toLp 2 μ ℂ (fourier (T := (1 : ℝ)) m) := fun _ ↦ rfl
    have hlhs : V (r' : ℤ) • (PiLp.single 2 r' (F (-k)) : L2Fin1D L) r +
          (PiLp.single 2 (stepMinus1D L hL r') (F (-a)) : L2Fin1D L) r +
          (PiLp.single 2 (stepPlus1D L hL r') (F (-b)) : L2Fin1D L) r =
        ContinuousMap.toLp 2 μ ℂ
          ((if r = r' then V (r' : ℤ) • fourier (T := (1 : ℝ)) (-k) else 0) +
           (if r = stepMinus1D L hL r' then fourier (T := (1 : ℝ)) (-a) else 0) +
           (if r = stepPlus1D L hL r' then fourier (T := (1 : ℝ)) (-b) else 0)) := by
      simp only [map_add, apply_ite (ContinuousMap.toLp 2 μ ℂ), map_zero, map_smul, hF]
      congr 1
      · congr 1
        · by_cases h : r = r' <;> simp [h]
        · by_cases h : r = stepMinus1D L hL r' <;> simp [h]
      · by_cases h : r = stepPlus1D L hL r' <;> simp [h]
    let cM : C(UnitAddCircle, ℂ) := ⟨fun α ↦ complexBlochTwistMap V L α r r',
      (complexBlochTwistMap V L).continuous.matrix_elem r r'⟩
    have hrhs : complexFiberMatrixOp (complexBlochTwistMap V L) (PiLp.single 2 r' (F (-k))) r =
        ContinuousMap.toLp 2 μ ℂ (cM * fourier (T := (1 : ℝ)) (-k)) := by
      rw [show complexFiberMatrixOp (complexBlochTwistMap V L) (PiLp.single 2 r' (F (-k))) r =
          MeasureTheory.Lp.multiplicationOperator (ContinuousMap.toLp ⊤ μ ℂ cM) (F (-k)) by
        simp only [complexFiberMatrixOp, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
          ContinuousLinearMap.pi_apply, sum_apply, PiLp.proj_apply]
        rw [Finset.sum_eq_single r' (fun x _ hx ↦ by
            rw [PiLp.single_eq_of_ne (p := 2) hx, map_zero]) (by simp), PiLp.single_eq_same]]
      apply MeasureTheory.Lp.ext
      filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae (ContinuousMap.toLp ⊤ μ ℂ cM)
          (F (-k)),
        ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) μ cM,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (fourier (T := (1 : ℝ)) (-k)),
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (cM * fourier (T := (1 : ℝ)) (-k))]
        with α h1 h2 h3 h4
      rw [h1, smul_eq_mul, h2, h4]; exact congrArg (cM α * ·) h3
    rw [hlhs, hrhs]
    refine congrArg (ContinuousMap.toLp 2 μ ℂ) (ContinuousMap.ext fun α ↦ ?_)
    simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, cM, ContinuousMap.coe_mk,
      complexBlochTwistMap_apply, complexBlochMatrix_apply, add_mul]
    congr 1
    · congr 1
      · by_cases hrr' : r = r'
        · subst hrr'; simp [ContinuousMap.smul_apply]
        · simp [hrr']
      · have hcond : ((r : ℕ) + 1) % L = (r' : ℕ) ↔ r = stepMinus1D L hL r' := by
          rw [← stepPlus1D_eq_iff hL r r', Fin.ext_iff]; rfl
        by_cases hsp : stepPlus1D L hL r = r'
        · have hrm : r = stepMinus1D L hL r' := (stepPlus1D_eq_iff hL r r').mp hsp
          rw [ite_eq_left hrm, ite_eq_left (hcond.mpr hrm)]; subst hsp
          dsimp only [a]; simp only [← wrapPlus1D_iff hL r]
          by_cases hw : (r : ℕ) + 1 = L
          · simp only [hw, ↓reduceIte]; rw [show -(k - 1) = 1 + -k by ring, fourier_add]
          · simp [hw]
        · have hrm : r ≠ stepMinus1D L hL r' := fun h ↦ hsp ((stepPlus1D_eq_iff hL r r').mpr h)
          simp [hrm, mt hcond.mp hrm]
    · have hcond : ((r : ℕ) + L - 1) % L = (r' : ℕ) ↔ r = stepPlus1D L hL r' := by
        rw [eq_comm (a := r), stepPlus1D_eq_iff hL r' r, eq_comm (a := r'), Fin.ext_iff]; rfl
      by_cases hsm : stepMinus1D L hL r = r'
      · have hrp : r = stepPlus1D L hL r' := ((stepPlus1D_eq_iff hL r' r).mpr hsm.symm).symm
        rw [ite_eq_left hrp, ite_eq_left (hcond.mpr hrp)]; subst hsm
        have hr0 : (r : ℕ) = 0 ↔ (stepMinus1D L hL r : ℕ) + 1 = L := by
          simpa [stepPlus1D_stepMinus1D] using (wrapPlus1D_iff hL (stepMinus1D L hL r)).symm
        dsimp only [b]
        by_cases hz : (r : ℕ) = 0
        · simp only [hz, ↓reduceIte, hr0.mp hz]
          rw [show -(k + 1) = -1 + -k by ring, fourier_add]
        · simp [hz, mt hr0.mpr hz]
      · have hrp : r ≠ stepPlus1D L hL r' := fun h ↦
          hsm (((stepPlus1D_eq_iff hL r' r).mp h.symm).symm)
        simp [hrp, mt hcond.mp hrp]
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simpa [LinearIsometryEquiv.conjStarAlgEquiv_apply] using
    congrArg (fun T ↦ T ((blochTransform1D L hL).symm f)) hclm

private lemma complexFiberMatrixOp_sub_scalar {L : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin L) (Fin L) ℂ)) (c : ℂ) :
    complexFiberMatrixOp A - c • ContinuousLinearMap.id ℂ (L2Fin1D L) =
      complexFiberMatrixOp ⟨fun α ↦ A α - c • 1, A.continuous.sub continuous_const⟩ := by
  refine ContinuousLinearMap.ext fun f ↦ PiLp.ext fun r ↦ MeasureTheory.Lp.ext ?_
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, PiLp.sub_apply, PiLp.smul_apply]
  filter_upwards [MeasureTheory.Lp.coeFn_sub (complexFiberMatrixOp A f r) (c • f r),
    MeasureTheory.Lp.coeFn_smul c (f r), complexFiberMatrixOp_apply_ae A f r,
    complexFiberMatrixOp_apply_ae ⟨fun α ↦ A α - c • 1, A.continuous.sub continuous_const⟩ f r]
    with α hsub hsmul hA hAc
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hA, hAc]
  simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib]

/-- **Spectral Characterization of Fiberwise Matrix Multiplication**: for any continuous family
$A \in C(\mathbb{R}/\mathbb{Z}, M_L(\mathbb{C}))$, $E \in \sigma(\mathrm{Op}(A))$ if and only
if $\det(A(\alpha) - E I) = 0$ for some $\alpha \in \mathbb{R}/\mathbb{Z}$. -/
theorem mem_spectrum_complexFiberMatrixOp_iff {L : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin L) (Fin L) ℂ)) (E : ℂ) :
    E ∈ spectrum ℂ (complexFiberMatrixOp A) ↔ ∃ α : UnitAddCircle, (A α - E • 1).det = 0 := by
  classical
  let μ := AddCircle.haarAddCircle (T := (1 : ℝ))
  let D : C(UnitAddCircle, Matrix (Fin L) (Fin L) ℂ) :=
    ⟨fun α ↦ A α - E • 1, A.continuous.sub continuous_const⟩
  have hneg : E • (1 : L2Fin1D L →L[ℂ] L2Fin1D L) - complexFiberMatrixOp A =
      -(complexFiberMatrixOp D) := by
    change E • ContinuousLinearMap.id ℂ _ - _ = _
    rw [← neg_sub, complexFiberMatrixOp_sub_scalar]
  constructor
  · intro hE; by_contra hnot; push Not at hnot
    let B : C(UnitAddCircle, Matrix (Fin L) (Fin L) ℂ) := ⟨fun α ↦ (D α)⁻¹, by
      rw [show (fun α ↦ (D α)⁻¹) = fun α ↦ ((D α).det)⁻¹ • (D α).adjugate by
        ext α r r'; rw [Matrix.inv_def, Ring.inverse_eq_inv]]
      exact (D.continuous.matrix_det.inv₀ hnot).smul D.continuous.matrix_adjugate⟩
    have hmul : ∀ (X Y : C(UnitAddCircle, Matrix (Fin L) (Fin L) ℂ)),
        (∀ α, X α * Y α = 1) →
        complexFiberMatrixOp X ∘L complexFiberMatrixOp Y = ContinuousLinearMap.id ℂ _ := by
      intro X Y hXY; refine ContinuousLinearMap.ext fun f ↦ PiLp.ext fun r ↦ MeasureTheory.Lp.ext ?_
      filter_upwards [complexFiberMatrixOp_apply_ae X (complexFiberMatrixOp Y f) r,
        MeasureTheory.ae_all_iff.mpr fun r' ↦ complexFiberMatrixOp_apply_ae Y f r'] with α h1 h2
      rw [ContinuousLinearMap.comp_apply, h1]; simp_rw [h2]
      calc ∑ r' : Fin L, X α r r' * ∑ r'' : Fin L, Y α r' r'' * f r'' α
          = ∑ r'' : Fin L, (∑ r' : Fin L, X α r r' * Y α r' r'') * f r'' α := by
            simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
        _ = f r α := by
            simp [← Matrix.mul_apply, hXY α, Matrix.one_apply]
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, hneg, IsUnit.neg_iff] at hE
    exact hE (isUnit_iff_exists.mpr ⟨complexFiberMatrixOp B,
      hmul D B fun α ↦ Matrix.mul_nonsing_inv (D α) (isUnit_iff_ne_zero.mpr (hnot α)),
      hmul B D fun α ↦ Matrix.nonsing_inv_mul (D α) (isUnit_iff_ne_zero.mpr (hnot α))⟩)
  · rintro ⟨α₀, hdet⟩
    obtain ⟨u, hu_ne, hu_eig⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := D α₀)).mpr hdet
    let uLp : PiLp 2 (fun _ : Fin L ↦ ℂ) := WithLp.toLp 2 u
    have huLp_ne : uLp ≠ 0 := fun h ↦ hu_ne (funext fun r ↦ congrFun (congrArg WithLp.ofLp h) r)
    have huLp_norm : ‖uLp‖ ≠ 0 := norm_ne_zero_iff.mpr huLp_ne
    let v : Fin L → ℂ := (‖uLp‖⁻¹ : ℂ) • u
    have hv_norm : ∑ r : Fin L, ‖v r‖ ^ 2 = 1 := by
      have hsq : ∑ r : Fin L, ‖u r‖ ^ 2 = ‖uLp‖ ^ 2 := by
        simpa [uLp, Real.rpow_two] using (PiLp.norm_sq_eq_of_L2 (fun _ : Fin L ↦ ℂ) uLp).symm
      calc ∑ r : Fin L, ‖v r‖ ^ 2
          = (‖uLp‖⁻¹) ^ 2 * ∑ r : Fin L, ‖u r‖ ^ 2 := by
            simp [v, mul_pow, Finset.mul_sum]
        _ = 1 := by rw [hsq]; field_simp [huLp_norm]
    have hv_eig : D α₀ *ᵥ v = 0 := by dsimp [v]; rw [Matrix.mulVec_smul, hu_eig, smul_zero]
    by_contra hnot
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_not] at hnot
    obtain ⟨U, hU⟩ := hnot
    let R : L2Fin1D L →L[ℂ] L2Fin1D L := -(↑(U⁻¹) : L2Fin1D L →L[ℂ] L2Fin1D L)
    have hRD : R ∘L complexFiberMatrixOp D = ContinuousLinearMap.id ℂ _ := by
      change (-(↑(U⁻¹) : L2Fin1D L →L[ℂ] L2Fin1D L)) * complexFiberMatrixOp D = 1
      rw [neg_mul, ← mul_neg, ← show (↑U : L2Fin1D L →L[ℂ] L2Fin1D L) = -(complexFiberMatrixOp D)
        from hU.trans hneg, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    let N : ℝ := (L : ℝ).sqrt
    let ε : ℝ := 1 / (2 * (‖R‖ + 1) * (N + 1))
    have hε_pos : 0 < ε := by positivity
    let s : Set UnitAddCircle := {α | ∀ r : Fin L, ‖(D α *ᵥ v) r‖ < ε}
    have hs_open : IsOpen s := by
      simpa [s, Set.ofPred_forall] using isOpen_iInter_of_finite fun r : Fin L ↦
        isOpen_lt (((continuous_apply r).comp (D.continuous.matrix_mulVec continuous_const)).norm)
          continuous_const
    have hfin := MeasureTheory.measure_ne_top μ s
    let μs : ℝ := μ.real s
    have hμs_pos : 0 < μs := ENNReal.toReal_pos (by
      rw [show μ = MeasureTheory.volume by simp [μ, AddCircle.volume_eq_smul_haarAddCircle]]
      exact hs_open.measure_ne_zero _ ⟨α₀, fun r ↦ by
        simpa [show (D α₀ *ᵥ v) r = 0 from congrFun hv_eig r] using hε_pos⟩) hfin
    let f : L2Fin1D L := WithLp.toLp 2 fun r : Fin L ↦
      MeasureTheory.indicatorConstLp 2 hs_open.measurableSet hfin (v r)
    have hf_norm : ‖f‖ = μs.sqrt := by
      rw [← Real.sqrt_sq (norm_nonneg f)]; congr 1; rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ r : Fin L, ‖f r‖ ^ 2 = ‖v r‖ ^ 2 * μs := fun r ↦ by
        change ‖MeasureTheory.indicatorConstLp 2 hs_open.measurableSet hfin (v r)‖ ^ 2 = _
        rw [MeasureTheory.norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, mul_pow,
          show (1 : ℝ) / (2 : ℝ≥0∞).toReal = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt MeasureTheory.measureReal_nonneg]
      simp_rw [hterm, ← Finset.sum_mul, hv_norm, one_mul]
    have hDf_le : ‖complexFiberMatrixOp D f‖ ≤ N * ε * μs.sqrt := by
      have hcomp : ∀ r : Fin L, ‖complexFiberMatrixOp D f r‖ ^ 2 ≤ ε ^ 2 * μs := fun r ↦ by
        have hae : ∀ᵐ α ∂μ, ‖complexFiberMatrixOp D f r α‖ ≤
            ‖MeasureTheory.indicatorConstLp 2 hs_open.measurableSet hfin (ε : ℂ) α‖ := by
          filter_upwards [complexFiberMatrixOp_apply_ae D f r,
            MeasureTheory.ae_all_iff.mpr fun r' : Fin L ↦
              MeasureTheory.indicatorConstLp_coeFn (p := 2) (μ := μ)
                (hs := hs_open.measurableSet) (hμs := hfin) (c := v r'),
            MeasureTheory.indicatorConstLp_coeFn (p := 2) (μ := μ)
                (hs := hs_open.measurableSet) (hμs := hfin) (c := (ε : ℂ))] with α hD hv hεind
          rw [hD, Finset.sum_congr rfl fun r' _ ↦ congrArg (D α r r' * ·) (hv r'), hεind]
          by_cases hα : α ∈ s
          · rw [Set.indicator_of_mem hα, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg hε_pos.le, show ∑ r' : Fin L,
                D α r r' * s.indicator (fun _ ↦ v r') α = (D α *ᵥ v) r by
                simp [Set.indicator_of_mem hα, Matrix.mulVec, dotProduct]]
            exact (hα r).le
          · rw [Set.indicator_of_notMem hα, norm_zero, Finset.sum_eq_zero fun r' _ ↦ by
              rw [Set.indicator_of_notMem hα, mul_zero], norm_zero]
        have hle : ‖complexFiberMatrixOp D f r‖ ≤ ε * μs.sqrt :=
          (MeasureTheory.Lp.norm_le_norm_of_ae_le hae).trans_eq <| by
            dsimp only [μs]
            rw [MeasureTheory.norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε_pos.le, Real.sqrt_eq_rpow]
            norm_num
        exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq
          (by rw [mul_pow, Real.sq_sqrt MeasureTheory.measureReal_nonneg])
      refine le_of_sq_le_sq ?_ (by positivity); rw [PiLp.norm_sq_eq_of_L2]
      exact (Finset.sum_le_sum fun r _ ↦ hcomp r).trans_eq <| by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
          N, μs, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt MeasureTheory.measureReal_nonneg]
        ring
    have h1 : μs.sqrt ≤ ‖R‖ * (N * ε * μs.sqrt) := by
      have hRf : R (complexFiberMatrixOp D f) = f := by simpa using congrArg (fun T ↦ T f) hRD
      calc μs.sqrt = ‖R (complexFiberMatrixOp D f)‖ := by rw [hRf, hf_norm]
        _ ≤ ‖R‖ * ‖complexFiberMatrixOp D f‖ := R.le_opNorm _
        _ ≤ ‖R‖ * (N * ε * μs.sqrt) := mul_le_mul_of_nonneg_left hDf_le (norm_nonneg R)
    have hsqrt_pos : 0 < μs.sqrt := Real.sqrt_pos.mpr hμs_pos
    have hle1 : 1 ≤ ‖R‖ * (N * ε) := by nlinarith
    have hlt1 : ‖R‖ * (N * ε) < 1 := by
      have hden : 0 < 2 * (‖R‖ + 1) * (N + 1) := by positivity
      rw [show ‖R‖ * (N * ε) = (‖R‖ * N) / (2 * (‖R‖ + 1) * (N + 1)) by dsimp only [ε]; ring,
        div_lt_one hden]
      nlinarith [norm_nonneg R, Real.sqrt_nonneg (L : ℝ)]
    linarith

private lemma complexBlochMatrix_mulVec_eq {L : ℕ} (hL : 1 ≤ L) (V : ℤ → ℂ)
    (α : UnitAddCircle) (u : Fin L → ℂ) (r : Fin L) :
    (complexBlochMatrix V L α *ᵥ u) r =
      V (r : ℤ) * u r +
        (if (r : ℕ) + 1 = L then fourier (T := (1 : ℝ)) 1 α else 1) * u (stepPlus1D L hL r) +
        (if (r : ℕ) = 0 then fourier (T := (1 : ℝ)) (-1) α else 1) * u (stepMinus1D L hL r) := by
  classical
  simp only [Matrix.mulVec, dotProduct, complexBlochMatrix_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · rw [Finset.sum_eq_single r (fun r' _ hne ↦ by simp [hne.symm]) (by simp), ite_eq_left rfl]
    · rw [Finset.sum_eq_single (stepPlus1D L hL r) (fun x _ hne ↦ ?_) (by simp)]
      · rw [ite_eq_left (by rfl)]
      · rw [ite_eq_right (fun h ↦ hne (Fin.ext h.symm)), zero_mul]
  · rw [Finset.sum_eq_single (stepMinus1D L hL r) (fun x _ hne ↦ ?_) (by simp)]
    · rw [ite_eq_left (by rfl)]
    · rw [ite_eq_right (fun h ↦ hne (Fin.ext h.symm)), zero_mul]

private lemma quasiShift_zpow {L : ℕ} {z : ℂ} (hz : z ≠ 0) {u : ℤ → ℂ}
    (hu : ∀ n : ℤ, u (n + (L : ℤ)) = z * u n) (m k : ℤ) :
    u (m + k * (L : ℤ)) = z ^ k * u m := by
  induction k using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [show m + ((j : ℤ) + 1) * (L : ℤ) = (m + (j : ℤ) * (L : ℤ)) + (L : ℤ) by ring,
      hu, ih, zpow_add_one₀ hz]; ring
  | pred j ih =>
    have hs := hu (m + (-(j : ℤ) - 1) * (L : ℤ))
    rw [show m + (-(j : ℤ) - 1) * (L : ℤ) + (L : ℤ) = m + -(j : ℤ) * (L : ℤ) by ring, ih] at hs
    rw [show -(j : ℤ) - 1 = (-(j : ℤ)) - 1 by ring, zpow_sub_one₀ hz]
    calc u (m + (-(j : ℤ) - 1) * (L : ℤ))
        = z⁻¹ * (z * u (m + (-(j : ℤ) - 1) * (L : ℤ))) := (inv_mul_cancel_left₀ hz _).symm
      _ = z⁻¹ * (z ^ (-(j : ℤ)) * u m) := by rw [← hs]
      _ = z ^ (-(j : ℤ)) * z⁻¹ * u m := by ring
private lemma quasiShift_neighbors {L : ℕ} (hL : 1 ≤ L) {z : ℂ} (hz : z ≠ 0) {u : ℤ → ℂ}
    (hu : ∀ n : ℤ, u (n + (L : ℤ)) = z * u n) (r : Fin L) :
    u ((r : ℤ) + 1) = (if (r : ℕ) + 1 = L then z else 1) * u (stepPlus1D L hL r : ℤ) ∧
    u ((r : ℤ) - 1) = (if (r : ℕ) = 0 then z⁻¹ else 1) * u (stepMinus1D L hL r : ℤ) := by
  have hlt := r.isLt
  refine ⟨?_, ?_⟩
  · by_cases hw : (r : ℕ) + 1 = L
    · have hs0 : (stepPlus1D L hL r : ℤ) = 0 := by simp [stepPlus1D, hw]
      rw [ite_eq_left hw, hs0, show (r : ℤ) + 1 = 0 + (L : ℤ) by omega, hu 0]
    · have hs : (stepPlus1D L hL r : ℤ) = (r : ℤ) + 1 := by
        simp [stepPlus1D, Nat.mod_eq_of_lt (by omega : (r : ℕ) + 1 < L)]
      rw [ite_eq_right hw, one_mul, hs]
  · by_cases hz0 : (r : ℕ) = 0
    · have hs : (stepMinus1D L hL r : ℤ) = (L : ℤ) - 1 := by
        simp [stepMinus1D, hz0, Nat.mod_eq_of_lt (by omega : L - 1 < L)]; omega
      have hsh := hu ((r : ℤ) - 1)
      rw [show (r : ℤ) - 1 + (L : ℤ) = (stepMinus1D L hL r : ℤ) by rw [hs]; omega] at hsh
      rw [ite_eq_left hz0, hsh, inv_mul_cancel_left₀ hz]
    · have hs : (stepMinus1D L hL r : ℤ) = (r : ℤ) - 1 := by
        simp only [stepMinus1D, Fin.val_mk]
        rw [show (r : ℕ) + L - 1 = (r : ℕ) - 1 + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : (r : ℕ) - 1 < L)]; omega
      rw [ite_eq_right hz0, one_mul, hs]

private lemma det_sub_scalar_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ) (hdet : M.det = 1) (z : ℂ) :
    (M - z • 1).det = z ^ 2 - M.trace * z + 1 := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
    ite_true, ite_false, show ((0 : Fin 2) = 1) ↔ False by decide,
    show ((1 : Fin 2) = 0) ↔ False by decide, mul_one, mul_zero, sub_zero]
  rw [Matrix.det_fin_two] at hdet
  linear_combination hdet

/-- **Bloch Determinant–Discriminant Equivalence**: for an $L$-periodic complex potential $V$
($1 \le L$), $\det(M_V(\alpha) - E I) = 0$ if and only if
$\Delta_L(E) = e^{2\pi i \alpha} + e^{-2\pi i \alpha}$. -/
theorem det_complexBlochMatrix_sub_eq_zero_iff {L : ℕ} {V : ℤ → ℂ}
    (hV : IsComplexPeriodicPotential L V) (α : UnitAddCircle) (E : ℂ) :
    (complexBlochMatrix V L α - E • 1).det = 0 ↔
      hillDiscriminant V L E = fourier (T := (1 : ℝ)) 1 α + fourier (T := (1 : ℝ)) (-1) α := by
  classical
  have hL := hV.one_le
  let z : ℂ := fourier (T := (1 : ℝ)) 1 α
  have hz_mul : z * fourier (T := (1 : ℝ)) (-1) α = 1 := by
    dsimp only [z]; rw [← fourier_add, add_neg_cancel, fourier_zero]
  have hz_inv : fourier (T := (1 : ℝ)) (-1) α = z⁻¹ := eq_inv_of_mul_eq_one_right hz_mul
  have hz_ne : z ≠ 0 := left_ne_zero_of_mul_eq_one hz_mul
  constructor
  · intro hdet
    obtain ⟨u, hu_ne, hu_eig⟩ :=
      (Matrix.exists_mulVec_eq_zero_iff (M := complexBlochMatrix V L α - E • 1)).mpr hdet
    let e := latticeEquiv1D L hL
    let uExt : ℤ → ℂ := fun n ↦ z ^ (e n).1 * u (e n).2
    have huExt_shift : ∀ n : ℤ, uExt (n + (L : ℤ)) = z * uExt n := fun n ↦ by
      have hn : n + (L : ℤ) = e.symm ((e n).1 + 1, (e n).2) := by
        rw [latticeEquiv1D_symm_apply]; linear_combination latticeEquiv1D_eq_add L hL n
      have he_shift : e (n + (L : ℤ)) = ((e n).1 + 1, (e n).2) := by rw [hn, Equiv.apply_symm_apply]
      dsimp only [uExt]; rw [he_shift, zpow_add_one₀ hz_ne]; ring
    have huExt_eval_r : ∀ r : Fin L, uExt (r : ℤ) = u r := fun r ↦ by
      have her : e (r : ℤ) = (0, r) := by
        rw [show (r : ℤ) = e.symm (0, r) by simp [e], Equiv.apply_symm_apply]
      dsimp only [uExt]; rw [her, zpow_zero, one_mul]
    have huExt_sol_r : ∀ r : Fin L,
        uExt ((r : ℤ) + 1) + uExt ((r : ℤ) - 1) + V (r : ℤ) * uExt (r : ℤ) =
          E * uExt (r : ℤ) := fun r ↦ by
      have hr0 := congrFun hu_eig r
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, sub_eq_zero, complexBlochMatrix_mulVec_eq hL] at hr0
      obtain ⟨hp, hm⟩ := quasiShift_neighbors hL hz_ne huExt_shift r
      rw [hp, hm, huExt_eval_r, huExt_eval_r, huExt_eval_r]
      dsimp only [z] at hr0 ⊢; rw [hz_inv] at hr0; linear_combination hr0
    have huExt_sol : ∀ n : ℤ, uExt (n + 1) + uExt (n - 1) + V n * uExt n = E * uExt n := fun n ↦ by
      obtain ⟨⟨k, r⟩, hn⟩ := e.symm.surjective n
      rw [← hn, latticeEquiv1D_symm_apply, add_comm ((L : ℤ) * k) (r : ℤ), mul_comm (L : ℤ) k,
        show (r : ℤ) + k * (L : ℤ) + 1 = ((r : ℤ) + 1) + k * (L : ℤ) by ring,
        show (r : ℤ) + k * (L : ℤ) - 1 = ((r : ℤ) - 1) + k * (L : ℤ) by ring,
        quasiShift_zpow hz_ne huExt_shift, quasiShift_zpow hz_ne huExt_shift,
        quasiShift_zpow hz_ne huExt_shift, hV.add_int_mul]
      linear_combination z ^ k * huExt_sol_r r
    have hvec := (formalSol_iff_transferMat V E uExt).mp huExt_sol (L : ℤ)
    have hinit_ne : ![uExt 1, uExt 0] ≠ 0 := fun h0 ↦ hu_ne <| funext fun r ↦ by
      have hr := congrFun ((formalSol_iff_transferMat V E uExt).mp huExt_sol (r : ℤ)) 1
      rw [h0, Matrix.mulVec_zero] at hr; simpa [huExt_eval_r] using hr
    have hmat_eig : (transferMat V E (L : ℤ) - z • 1) *ᵥ ![uExt 1, uExt 0] = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← hvec]
      ext i; fin_cases i
      · change uExt ((L : ℤ) + 1) - z * uExt 1 = 0; rw [add_comm, huExt_shift 1, sub_self]
      · change uExt (L : ℤ) - z * uExt 0 = 0
        rw [← zero_add (L : ℤ), huExt_shift 0, sub_self]
    have hdet_mat := (Matrix.exists_mulVec_eq_zero_iff
      (M := transferMat V E (L : ℤ) - z • 1)).mp ⟨![uExt 1, uExt 0], hinit_ne, hmat_eig⟩
    rw [det_sub_scalar_fin_two _ (det_transferMat V E (L : ℤ))] at hdet_mat
    rw [hillDiscriminant_def, hz_inv]
    exact mul_right_cancel₀ hz_ne <| by
      calc (transferMat V E (L : ℤ)).trace * z = z ^ 2 + 1 := by linear_combination -hdet_mat
        _ = (z + z⁻¹) * z := by field_simp [hz_ne]
  · intro hdisc
    have hdet_mat : (transferMat V E (L : ℤ) - z • 1).det = 0 := by
      rw [det_sub_scalar_fin_two _ (det_transferMat V E (L : ℤ)), ← hillDiscriminant_def,
        hdisc, hz_inv]
      field_simp [hz_ne]; ring
    obtain ⟨w, hw_ne, hw_eig⟩ :=
      (Matrix.exists_mulVec_eq_zero_iff (M := transferMat V E (L : ℤ) - z • 1)).mpr hdet_mat
    have hw_mul : (transferMat V E (L : ℤ)).mulVec w = z • w := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw_eig
      exact hw_eig
    obtain ⟨uExt, ⟨hu1, hu0, huSol⟩, _⟩ := existsUnique_formalSol V E (w 0) (w 1)
    have hw_init : ![uExt 1, uExt 0] = w := by ext i; fin_cases i <;> simp [hu1, hu0]
    have huVec := (formalSol_iff_transferMat V E uExt).mp huSol
    have huShift : ∀ n : ℤ, uExt (n + (L : ℤ)) = z * uExt n := fun n ↦ by
      have h1 := huVec (n + (L : ℤ))
      rw [transferMat_add_period hV E n, ← Matrix.mulVec_mulVec, hw_init, hw_mul,
        Matrix.mulVec_smul, ← hw_init, ← huVec n] at h1
      simpa using congrFun h1 1
    let u : Fin L → ℂ := fun r ↦ uExt (r : ℤ)
    have hu_ne : u ≠ 0 := fun hu0' ↦ by
      have hall : ∀ n : ℤ, uExt n = 0 := fun n ↦ by
        let kr := latticeEquiv1D L hL n
        have hn : n = (kr.2 : ℤ) + kr.1 * (L : ℤ) := by
          have heq := latticeEquiv1D_eq_add L hL n; dsimp [kr]; linarith
        rw [hn, quasiShift_zpow hz_ne huShift, show uExt (kr.2 : ℤ) = u kr.2 from rfl,
          hu0', Pi.zero_apply, mul_zero]
      apply hw_ne; ext i; fin_cases i <;> simp [← hu1, ← hu0, hall]
    refine (Matrix.exists_mulVec_eq_zero_iff (M := complexBlochMatrix V L α - E • 1)).mp
      ⟨u, hu_ne, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
    ext r
    rw [complexBlochMatrix_mulVec_eq hL]
    obtain ⟨hp, hm⟩ := quasiShift_neighbors hL hz_ne huShift r
    have hr := huSol (r : ℤ)
    rw [hp, hm] at hr
    dsimp only [z, u]; simp only [Pi.smul_apply, smul_eq_mul]
    rw [← hz_inv] at hr; linear_combination hr

private lemma fourier_one_add_neg_one_eq_two_mul_cos (t : ℝ) :
    fourier (T := (1 : ℝ)) 1 (t : UnitAddCircle) +
      fourier (T := (1 : ℝ)) (-1) (t : UnitAddCircle) = 2 * (Real.cos (2 * Real.pi * t) : ℂ) := by
  rw [fourier_coe_apply, fourier_coe_apply]
  simp only [Int.cast_one, Int.cast_neg, Complex.ofReal_one, div_one, mul_one]
  rw [Complex.ofReal_cos, Complex.cos,
    show (2 : ℂ) * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    show (2 : ℂ) * Real.pi * Complex.I * (-1) * (t : ℂ) =
      -((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  ring

private lemma exists_fourier_add_eq_iff_exists_Icc (w : ℂ) :
    (∃ α : UnitAddCircle, w = fourier (T := (1 : ℝ)) 1 α + fourier (T := (1 : ℝ)) (-1) α) ↔
      ∃ x ∈ Set.Icc (-2 : ℝ) 2, w = (x : ℂ) := by
  constructor
  · rintro ⟨α, rfl⟩
    induction α using QuotientAddGroup.induction_on with | H t =>
    refine ⟨2 * Real.cos (2 * Real.pi * t),
      ⟨by linarith [Real.neg_one_le_cos (2 * Real.pi * t)],
       by linarith [Real.cos_le_one (2 * Real.pi * t)]⟩, ?_⟩
    rw [fourier_one_add_neg_one_eq_two_mul_cos t]; push_cast; rfl
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    let t : ℝ := Real.arccos (x / 2) / (2 * Real.pi)
    refine ⟨(t : UnitAddCircle), ?_⟩
    rw [fourier_one_add_neg_one_eq_two_mul_cos t,
      show 2 * Real.pi * t = Real.arccos (x / 2) by dsimp [t]; field_simp [Real.pi_pos.ne'],
      Real.cos_arccos (by linarith) (by linarith)]
    push_cast; ring

/-- **Main Spectral Characterization (Section 2)**: for any $L$-periodic complex potential $V$
($1 \le L$), $E \in \sigma(H_V)$ if and only if $\Delta_L(E) \in [-2, 2]$. -/
theorem mem_spectrum_complexDiscreteSchrodinger_iff {L : ℕ} {V : ℤ → ℂ}
    (hV : IsComplexPeriodicPotential L V) (E : ℂ) :
    E ∈ spectrum ℂ (complexDiscreteSchrodinger (periodicComplexPotentialLp V hV)) ↔
      ∃ x ∈ Set.Icc (-2 : ℝ) 2, hillDiscriminant V L E = (x : ℂ) := by
  have hconj : spectrum ℂ (complexDiscreteSchrodinger (periodicComplexPotentialLp V hV)) =
      spectrum ℂ (complexFiberMatrixOp (complexBlochTwistMap V L)) := by
    rw [← blochTransform1D_conj_complexDiscreteSchrodinger hV]
    exact (AlgEquiv.spectrum_eq
      ((blochTransform1D L hV.one_le).conjStarAlgEquiv.toAlgEquiv) _).symm
  rw [hconj, mem_spectrum_complexFiberMatrixOp_iff]
  simp_rw [complexBlochTwistMap_apply, det_complexBlochMatrix_sub_eq_zero_iff hV]
  exact exists_fourier_add_eq_iff_exists_Icc (hillDiscriminant V L E)

/-- Set equality $\sigma(H_V) = \{ E \in \mathbb{C} : \Delta_L(E) \in [-2, 2] \}$ for any
$L$-periodic complex potential $V$. -/
theorem spectrum_complexDiscreteSchrodinger_eq {L : ℕ} {V : ℤ → ℂ}
    (hV : IsComplexPeriodicPotential L V) :
    spectrum ℂ (complexDiscreteSchrodinger (periodicComplexPotentialLp V hV)) =
      {E : ℂ | ∃ x ∈ Set.Icc (-2 : ℝ) 2, hillDiscriminant V L E = (x : ℂ)} :=
  Set.ext fun E ↦ mem_spectrum_complexDiscreteSchrodinger_iff hV E

/-- Spectral characterization for the sparse $L$-periodic operator $H$ ($1 \le L$):
$E \in \sigma(H)$ if and only if $\Delta_L(E) \in [-2, 2]$. -/
theorem mem_spectrum_sparseSchrodinger_iff {L : ℕ} (hL : 1 ≤ L) (v E : ℂ) :
    E ∈ spectrum ℂ (sparseSchrodinger L v) ↔
      ∃ x ∈ Set.Icc (-2 : ℝ) 2, discriminant L v E = (x : ℂ) := by
  have hper := isComplexPeriodicPotential_sparsePotential hL v
  have hop : sparseSchrodinger L v =
      complexDiscreteSchrodinger (periodicComplexPotentialLp (sparsePotentialFun L v) hper) := by
    rw [sparseSchrodinger_def]; congr 1; ext n
    rw [sparsePotential_apply, periodicComplexPotentialLp_apply]
  rw [hop, mem_spectrum_complexDiscreteSchrodinger_iff hper E, discriminant_def]

/-- Set equality $\sigma(H) = \{ E \in \mathbb{C} : \Delta_L(E) \in [-2, 2] \}$ for the sparse
$L$-periodic operator ($1 \le L$). -/
theorem spectrum_sparseSchrodinger_eq {L : ℕ} (hL : 1 ≤ L) (v : ℂ) :
    spectrum ℂ (sparseSchrodinger L v) =
      {E : ℂ | ∃ x ∈ Set.Icc (-2 : ℝ) 2, discriminant L v E = (x : ℂ)} :=
  Set.ext fun E ↦ mem_spectrum_sparseSchrodinger_iff hL v E

/-! ### 2. Free Discrete Laplacian Remark -/

/-- For the free Laplacian ($v = 0$), $\sigma(H_0) = [-2, 2] \subset \mathbb{C}$. -/
theorem spectrum_complex_sparseSchrodinger_zero (L : ℕ) :
    spectrum ℂ (sparseSchrodinger L 0) = ((↑) : ℝ → ℂ) '' Set.Icc (-2) 2 := by
  rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, spectrum_complex_sparseSchrodinger_ofReal,
    show ((0 : ℝ) : ℂ) = (0 : ℂ) by simp, spectrum_real_sparseSchrodinger_zero]

/-! ### 3. Floquet Spectrum, Disjoint Union, and Continuous Branches -/

private lemma exists_Icc_iff_exists_cos_Icc (w : ℂ) :
    (∃ x ∈ Set.Icc (-2 : ℝ) 2, w = (x : ℂ)) ↔
      ∃ κ ∈ Set.Icc (0 : ℝ) Real.pi, w = (2 * Real.cos κ : ℂ) := by
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨Real.arccos (x / 2), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
    rw [Real.cos_arccos (by linarith) (by linarith)]; push_cast; ring
  · rintro ⟨κ, -, rfl⟩
    refine ⟨2 * Real.cos κ,
      ⟨by linarith [Real.neg_one_le_cos κ], by linarith [Real.cos_le_one κ]⟩, by push_cast; rfl⟩

/-- **Floquet Decomposition (`eq:union`)**: $\sigma(H_V) = \bigcup_{\kappa \in [0, \pi]}
\sigma_\kappa(H_V)$ for any $L$-periodic complex potential $V$. -/
theorem spectrum_complexDiscreteSchrodinger_eq_iUnion_floquetSpectrum {L : ℕ} {V : ℤ → ℂ}
    (hV : IsComplexPeriodicPotential L V) :
    spectrum ℂ (complexDiscreteSchrodinger (periodicComplexPotentialLp V hV)) =
      ⋃ κ ∈ Set.Icc (0 : ℝ) Real.pi, floquetSpectrum V L κ := by
  ext E
  rw [mem_spectrum_complexDiscreteSchrodinger_iff hV, exists_Icc_iff_exists_cos_Icc]
  simp only [Set.mem_iUnion, exists_prop, mem_floquetSpectrum_iff]

/-- Pairwise disjointness of Floquet spectra $\sigma_\kappa(H_V)$ for distinct
$\kappa_1 \ne \kappa_2$ in $[0, \pi]$. -/
theorem disjoint_floquetSpectrum {L : ℕ} {V : ℤ → ℂ} {κ₁ κ₂ : ℝ}
    (hκ₁ : κ₁ ∈ Set.Icc (0 : ℝ) Real.pi) (hκ₂ : κ₂ ∈ Set.Icc (0 : ℝ) Real.pi)
    (hne : κ₁ ≠ κ₂) :
    Disjoint (floquetSpectrum V L κ₁) (floquetSpectrum V L κ₂) := by
  rw [Set.disjoint_left]; intro E hE₁ hE₂
  rw [mem_floquetSpectrum_iff] at hE₁ hE₂
  have hcos : 2 * Real.cos κ₁ = 2 * Real.cos κ₂ := by
    have h := congrArg Complex.re (hE₁.symm.trans hE₂)
    simpa only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] using h
  exact hne (Real.strictAntiOn_cos.injOn hκ₁ hκ₂ (by linarith))

/-- **Floquet Decomposition (`eq:union`) for Sparse Potentials**:
$\sigma(H) = \bigcup_{\kappa \in [0, \pi]} \sigma_\kappa(H)$ for $1 \le L$. -/
theorem spectrum_sparseSchrodinger_eq_iUnion_sparseFloquetSpectrum {L : ℕ} (hL : 1 ≤ L)
    (v : ℂ) :
    spectrum ℂ (sparseSchrodinger L v) =
      ⋃ κ ∈ Set.Icc (0 : ℝ) Real.pi, sparseFloquetSpectrum L v κ := by
  ext E
  rw [mem_spectrum_sparseSchrodinger_iff hL, exists_Icc_iff_exists_cos_Icc]
  simp only [Set.mem_iUnion, exists_prop, mem_sparseFloquetSpectrum_iff]

/-- Pairwise disjointness of sparse Floquet spectra $\sigma_\kappa(H)$ for distinct
$\kappa_1 \ne \kappa_2$ in $[0, \pi]$. -/
theorem disjoint_sparseFloquetSpectrum {L : ℕ} {v : ℂ} {κ₁ κ₂ : ℝ}
    (hκ₁ : κ₁ ∈ Set.Icc (0 : ℝ) Real.pi) (hκ₂ : κ₂ ∈ Set.Icc (0 : ℝ) Real.pi)
    (hne : κ₁ ≠ κ₂) :
    Disjoint (sparseFloquetSpectrum L v κ₁) (sparseFloquetSpectrum L v κ₂) := by
  rw [Set.disjoint_left]; intro E hE₁ hE₂
  rw [mem_sparseFloquetSpectrum_iff] at hE₁ hE₂
  have hcos : 2 * Real.cos κ₁ = 2 * Real.cos κ₂ := by
    have h := congrArg Complex.re (hE₁.symm.trans hE₂)
    simpa only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] using h
  exact hne (Real.strictAntiOn_cos.injOn hκ₁ hκ₂ (by linarith))

private lemma charpoly_fin_two_of_det_one (M : Matrix (Fin 2) (Fin 2) ℂ) (hdet : M.det = 1) :
    M.charpoly = X ^ 2 - C M.trace * X + 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0)]
  rw [Matrix.det_fin_two] at hdet
  have hdetC : C (M 0 0 * M 1 1 - M 0 1 * M 1 0) = 1 := by rw [hdet, map_one]
  simp only [map_sub, map_mul] at hdetC
  rw [map_add]; linear_combination hdetC

private lemma exp_add_exp_neg_eq_two_mul_cos (κ : ℝ) :
    Complex.exp (Complex.I * (κ : ℂ)) + Complex.exp (-Complex.I * (κ : ℂ)) =
      2 * (Real.cos κ : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos,
    show Complex.I * (κ : ℂ) = (κ : ℂ) * Complex.I by ring,
    show -Complex.I * (κ : ℂ) = -(κ : ℂ) * Complex.I by ring]
  ring

/-- **Monodromy Characteristic Polynomial Equivalence**: $E \in \sigma_\kappa(H_V)$ if and
only if the characteristic polynomial of $\Phi_L(E)$ equals $(X - e^{i\kappa})(X - e^{-i\kappa})$.
-/
theorem mem_floquetSpectrum_iff_charpoly_eq (V : ℤ → ℂ) (L : ℕ) (κ : ℝ) (E : ℂ) :
    E ∈ floquetSpectrum V L κ ↔
      (transferMat V E (L : ℤ)).charpoly =
        (X - C (Complex.exp (Complex.I * (κ : ℂ)))) *
          (X - C (Complex.exp (-Complex.I * (κ : ℂ)))) := by
  have hchar : (transferMat V E (L : ℤ)).charpoly =
      X ^ 2 - C (hillDiscriminant V L E) * X + 1 := by
    rw [charpoly_fin_two_of_det_one _ (det_transferMat V E (L : ℤ)), hillDiscriminant_def]
  have hprod : (X - C (Complex.exp (Complex.I * (κ : ℂ)))) *
        (X - C (Complex.exp (-Complex.I * (κ : ℂ)))) =
      X ^ 2 - C (2 * Real.cos κ : ℂ) * X + 1 := by
    have hexp_mul : Complex.exp (Complex.I * (κ : ℂ)) * Complex.exp (-Complex.I * (κ : ℂ)) = 1 := by
      rw [← Complex.exp_add, show Complex.I * (κ : ℂ) + -Complex.I * (κ : ℂ) = 0 by ring,
        Complex.exp_zero]
    have hC : C (Complex.exp (Complex.I * (κ : ℂ))) *
        C (Complex.exp (-Complex.I * (κ : ℂ))) = 1 := by rw [← map_mul, hexp_mul, map_one]
    have hsum : C (Complex.exp (Complex.I * (κ : ℂ))) + C (Complex.exp (-Complex.I * (κ : ℂ))) =
        C (2 * Real.cos κ : ℂ) := by
      rw [← map_add, exp_add_exp_neg_eq_two_mul_cos κ]
    rw [← hsum]; linear_combination hC
  rw [mem_floquetSpectrum_iff, hchar, hprod]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  simpa [coeff_X, coeff_C_mul_X] using congrArg (fun P : ℂ[X] ↦ P.coeff 1) h

/-- **Monodromy Eigenvalue Equivalence**: $E \in \sigma_\kappa(H_V)$ if and only if
$e^{\pm i\kappa}$ are roots of the characteristic polynomial of $\Phi_L(E)$. -/
theorem mem_floquetSpectrum_iff_isRoot_charpoly (V : ℤ → ℂ) (L : ℕ) (κ : ℝ) (E : ℂ) :
    E ∈ floquetSpectrum V L κ ↔
      (transferMat V E (L : ℤ)).charpoly.IsRoot (Complex.exp (Complex.I * (κ : ℂ))) ∧
        (transferMat V E (L : ℤ)).charpoly.IsRoot (Complex.exp (-Complex.I * (κ : ℂ))) := by
  have hchar : (transferMat V E (L : ℤ)).charpoly =
      X ^ 2 - C (hillDiscriminant V L E) * X + 1 := by
    rw [charpoly_fin_two_of_det_one _ (det_transferMat V E (L : ℤ)), hillDiscriminant_def]
  constructor
  · intro hE; rw [mem_floquetSpectrum_iff_charpoly_eq] at hE; rw [hE]; simp [Polynomial.IsRoot.def]
  · rintro ⟨h1, _⟩
    rw [Polynomial.IsRoot.def, hchar] at h1
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] at h1
    let w : ℂ := Complex.exp (Complex.I * (κ : ℂ))
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have hwinv : w⁻¹ = Complex.exp (-Complex.I * (κ : ℂ)) := by
      rw [← Complex.exp_neg]; congr 1; ring
    have hmul : hillDiscriminant V L E * w = (w + w⁻¹) * w := by
      calc hillDiscriminant V L E * w = w ^ 2 + 1 := by linear_combination -h1
        _ = (w + w⁻¹) * w := by field_simp [hw_ne]
    rw [mem_floquetSpectrum_iff, mul_right_cancel₀ hw_ne hmul, hwinv,
      exp_add_exp_neg_eq_two_mul_cos κ]

/-- Explicit eigenvector characterization of $\sigma_\kappa(H_V)$: $E \in \sigma_\kappa(H_V)$ if
and only if $e^{i\kappa}$ and $e^{-i\kappa}$ are eigenvalues of $\Phi_L(E)$. -/
theorem mem_floquetSpectrum_iff_exists_eigenvector (V : ℤ → ℂ) (L : ℕ) (κ : ℝ) (E : ℂ) :
    E ∈ floquetSpectrum V L κ ↔
      (∃ w₁ : Fin 2 → ℂ, w₁ ≠ 0 ∧
          (transferMat V E (L : ℤ)).mulVec w₁ = Complex.exp (Complex.I * (κ : ℂ)) • w₁) ∧
        (∃ w₂ : Fin 2 → ℂ, w₂ ≠ 0 ∧
          (transferMat V E (L : ℤ)).mulVec w₂ = Complex.exp (-Complex.I * (κ : ℂ)) • w₂) := by
  have heig : ∀ μ : ℂ, (transferMat V E (L : ℤ)).charpoly.IsRoot μ ↔
      ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ (transferMat V E (L : ℤ)).mulVec w = μ • w := fun μ ↦ by
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
    have hdet_eq : (Matrix.scalar (Fin 2) μ - transferMat V E (L : ℤ)).det =
        (transferMat V E (L : ℤ) - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det := by
      rw [← neg_sub (transferMat V E (L : ℤ)) (Matrix.scalar (Fin 2) μ), Matrix.det_neg,
        Fintype.card_fin, neg_one_pow_two, one_mul]
      congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hdet_eq, ← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  rw [mem_floquetSpectrum_iff_isRoot_charpoly, heig, heig]

private lemma exists_continuousOn_roots_sub_cos {L : ℕ} (hL : 1 ≤ L) (P : ℂ[X])
    (hmon : P.Monic) (hdeg : P.natDegree = L) :
    ∃ r : Fin L → ℝ → ℂ,
      (∀ j : Fin L, ContinuousOn (r j) (Set.Icc (0 : ℝ) Real.pi)) ∧
      ∀ κ ∈ Set.Icc (0 : ℝ) Real.pi,
        P - Polynomial.C (2 * Real.cos κ : ℂ) =
          ∏ j : Fin L, (Polynomial.X - Polynomial.C (r j κ)) := by
  let p : ℝ → ℂ[X] := fun κ ↦ P - Polynomial.C (2 * Real.cos κ : ℂ)
  have hp_deg : ∀ κ : ℝ, (p κ).Monic ∧ (p κ).natDegree = L := fun κ ↦ by
    have hdegC : (Polynomial.C (2 * Real.cos κ : ℂ)).degree < P.degree := by
      refine Polynomial.degree_C_le.trans_lt ?_
      rw [Polynomial.degree_eq_natDegree hmon.ne_zero]; exact Nat.cast_pos.mpr (by omega)
    have hnatC : (Polynomial.C (2 * Real.cos κ : ℂ)).natDegree < P.natDegree := by
      rw [Polynomial.natDegree_C, hdeg]; exact hL
    refine ⟨?_, ?_⟩
    · rw [Polynomial.Monic.def, Polynomial.leadingCoeff_sub_of_degree_lt hdegC, hmon.leadingCoeff]
    · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hnatC, hdeg]
  have hp_cont : ∀ i < L, ContinuousOn (fun κ ↦ (p κ).coeff i) (Set.Icc (0 : ℝ) Real.pi) :=
    fun i _ ↦ by
      rw [show (fun κ : ℝ ↦ (p κ).coeff i) = fun κ ↦
          P.coeff i - if i = 0 then (2 * Real.cos κ : ℂ) else 0 by
        ext κ; simp only [p, coeff_sub, coeff_C]]
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]
        exact continuousOn_const.sub (Continuous.continuousOn
          (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cos)))
      · simp only [hi, ↓reduceIte]; exact continuousOn_const
  exact Polynomial.exists_continuousOn_roots_of_monic p (fun κ _ ↦ hp_deg κ) hp_cont

/-- **Continuous Floquet Eigenvalue Branches**: for any $L$-periodic complex potential $V$
($1 \le L$), there exist $L$ continuous functions $r_0, \dots, r_{L-1} : [0, \pi] \to \mathbb{C}$
factoring $\Delta_L(E) - 2\cos\kappa = \prod_{j=0}^{L-1}(E - r_j(\kappa))$ for every
$\kappa \in [0, \pi]$, so that $\sigma_\kappa(H_V) = \{ r_j(\kappa) : j \in \mathrm{Fin}\,L \}$
and $\sigma(H_V) = \bigcup_{j=0}^{L-1} r_j([0, \pi])$. -/
theorem exists_continuousOn_floquetEigenvalues {L : ℕ} {V : ℤ → ℂ}
    (hV : IsComplexPeriodicPotential L V) :
    ∃ r : Fin L → ℝ → ℂ,
      (∀ j : Fin L, ContinuousOn (r j) (Set.Icc (0 : ℝ) Real.pi)) ∧
      (∀ κ ∈ Set.Icc (0 : ℝ) Real.pi,
        hillDiscriminantPoly V L - Polynomial.C (2 * Real.cos κ : ℂ) =
          ∏ j : Fin L, (Polynomial.X - Polynomial.C (r j κ))) ∧
      (∀ κ ∈ Set.Icc (0 : ℝ) Real.pi,
        floquetSpectrum V L κ = Set.range (fun j : Fin L ↦ r j κ)) ∧
      spectrum ℂ (complexDiscreteSchrodinger (periodicComplexPotentialLp V hV)) =
        ⋃ j : Fin L, r j '' Set.Icc (0 : ℝ) Real.pi := by
  obtain ⟨r, hr_cont, hr_prod⟩ := exists_continuousOn_roots_sub_cos hV.one_le
    (hillDiscriminantPoly V L) (monic_hillDiscriminantPoly V hV.one_le)
    (natDegree_hillDiscriminantPoly V hV.one_le)
  have hfloq : ∀ κ ∈ Set.Icc (0 : ℝ) Real.pi,
      floquetSpectrum V L κ = Set.range (fun j : Fin L ↦ r j κ) := fun κ hκ ↦ by
    ext E
    rw [mem_floquetSpectrum_iff, ← eval_hillDiscriminantPoly V L E, ← sub_eq_zero,
      ← eval_C (a := (2 * Real.cos κ : ℂ)) (x := E), ← eval_sub, hr_prod κ hκ, eval_prod,
      Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, sub_eq_zero, Set.mem_range]
    exact exists_congr fun j ↦ eq_comm
  refine ⟨r, hr_cont, hr_prod, hfloq, ?_⟩
  rw [spectrum_complexDiscreteSchrodinger_eq_iUnion_floquetSpectrum hV]
  ext E; simp only [Set.mem_iUnion, exists_prop, Set.mem_image]
  exact ⟨fun ⟨κ, hκ, hE⟩ ↦ by obtain ⟨j, rfl⟩ := (hfloq κ hκ) ▸ hE; exact ⟨j, κ, hκ, rfl⟩,
    fun ⟨j, κ, hκ, hE⟩ ↦ ⟨κ, hκ, (hfloq κ hκ).symm ▸ ⟨j, hE⟩⟩⟩

/-- Continuous Floquet eigenvalue branches for the sparse $L$-periodic operator ($1 \le L$). -/
theorem exists_continuousOn_sparseFloquetEigenvalues {L : ℕ} (hL : 1 ≤ L) (v : ℂ) :
    ∃ r : Fin L → ℝ → ℂ,
      (∀ j : Fin L, ContinuousOn (r j) (Set.Icc (0 : ℝ) Real.pi)) ∧
      (∀ κ ∈ Set.Icc (0 : ℝ) Real.pi,
        discriminantPoly L v - Polynomial.C (2 * Real.cos κ : ℂ) =
          ∏ j : Fin L, (Polynomial.X - Polynomial.C (r j κ))) ∧
      (∀ κ ∈ Set.Icc (0 : ℝ) Real.pi,
        sparseFloquetSpectrum L v κ = Set.range (fun j : Fin L ↦ r j κ)) ∧
      spectrum ℂ (sparseSchrodinger L v) = ⋃ j : Fin L, r j '' Set.Icc (0 : ℝ) Real.pi := by
  obtain ⟨r, hr_cont, hr_prod⟩ := exists_continuousOn_roots_sub_cos hL
    (discriminantPoly L v) (monic_discriminantPoly hL v) (natDegree_discriminantPoly hL v)
  have hfloq : ∀ κ ∈ Set.Icc (0 : ℝ) Real.pi,
      sparseFloquetSpectrum L v κ = Set.range (fun j : Fin L ↦ r j κ) := fun κ hκ ↦ by
    ext E
    rw [mem_sparseFloquetSpectrum_iff, ← eval_discriminantPoly L v E, ← sub_eq_zero,
      ← eval_C (a := (2 * Real.cos κ : ℂ)) (x := E), ← eval_sub, hr_prod κ hκ, eval_prod,
      Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, sub_eq_zero, Set.mem_range]
    exact exists_congr fun j ↦ eq_comm
  refine ⟨r, hr_cont, hr_prod, hfloq, ?_⟩
  rw [spectrum_sparseSchrodinger_eq_iUnion_sparseFloquetSpectrum hL]
  ext E; simp only [Set.mem_iUnion, exists_prop, Set.mem_image]
  exact ⟨fun ⟨κ, hκ, hE⟩ ↦ by obtain ⟨j, rfl⟩ := (hfloq κ hκ) ▸ hE; exact ⟨j, κ, hκ, rfl⟩,
    fun ⟨j, κ, hκ, hE⟩ ↦ ⟨κ, hκ, (hfloq κ hκ).symm ▸ ⟨j, hE⟩⟩⟩

/-! ### 4. Cauchy–Riemann Gradient Orthogonality & $L = 3, v = 2i$ Example -/

/-- **Cauchy–Riemann Gradient Orthogonality**: if $f : \mathbb{C} \to \mathbb{C}$ is complex
differentiable at $x + iy$ with derivative $f'$, then the real partial derivatives of
$u(x, y) = \Re f(x + iy)$ and $v(x, y) = \Im f(x + iy)$ satisfy $u_x = v_y$, $u_y = -v_x$,
and $u_x v_x + u_y v_y = 0$. -/
theorem cauchyRiemann_grad_orthogonal {f : ℂ → ℂ} {f' : ℂ} {x y : ℝ}
    (hf : HasDerivAt f f' ((x : ℂ) + (y : ℂ) * Complex.I)) :
    HasDerivAt (fun t : ℝ ↦ (f ((t : ℂ) + (y : ℂ) * Complex.I)).re) f'.re x ∧
    HasDerivAt (fun t : ℝ ↦ (f ((x : ℂ) + (t : ℂ) * Complex.I)).re) (-f'.im) y ∧
    HasDerivAt (fun t : ℝ ↦ (f ((t : ℂ) + (y : ℂ) * Complex.I)).im) f'.im x ∧
    HasDerivAt (fun t : ℝ ↦ (f ((x : ℂ) + (t : ℂ) * Complex.I)).im) f'.re y ∧
    deriv (fun t : ℝ ↦ (f ((t : ℂ) + (y : ℂ) * Complex.I)).re) x =
      deriv (fun t : ℝ ↦ (f ((x : ℂ) + (t : ℂ) * Complex.I)).im) y ∧
    deriv (fun t : ℝ ↦ (f ((x : ℂ) + (t : ℂ) * Complex.I)).re) y =
      -deriv (fun t : ℝ ↦ (f ((t : ℂ) + (y : ℂ) * Complex.I)).im) x ∧
    deriv (fun t : ℝ ↦ (f ((t : ℂ) + (y : ℂ) * Complex.I)).re) x *
        deriv (fun t : ℝ ↦ (f ((t : ℂ) + (y : ℂ) * Complex.I)).im) x +
      deriv (fun t : ℝ ↦ (f ((x : ℂ) + (t : ℂ) * Complex.I)).re) y *
        deriv (fun t : ℝ ↦ (f ((x : ℂ) + (t : ℂ) * Complex.I)).im) y = 0 := by
  have hxPath : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * Complex.I) 1 x :=
    ((hasDerivAt_id x).ofReal_comp).add_const ((y : ℂ) * Complex.I)
  have hyPath : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
    simpa only [id_eq, Complex.ofReal_one, one_mul] using
      (((hasDerivAt_id y).ofReal_comp).mul_const Complex.I).const_add (x : ℂ)
  have hfx : HasDerivAt (fun t : ℝ ↦ f ((t : ℂ) + (y : ℂ) * Complex.I)) f' x := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hxPath
  have hfy : HasDerivAt (fun t : ℝ ↦ f ((x : ℂ) + (t : ℂ) * Complex.I)) (Complex.I * f') y := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using
      (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y hyPath
  have hux : HasDerivAt (fun t : ℝ ↦ (f ((t : ℂ) + (y : ℂ) * Complex.I)).re) f'.re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hfx
  have huy : HasDerivAt (fun t : ℝ ↦ (f ((x : ℂ) + (t : ℂ) * Complex.I)).re) (-f'.im) y := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.I_mul_re] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hfy
  have hvx : HasDerivAt (fun t : ℝ ↦ (f ((t : ℂ) + (y : ℂ) * Complex.I)).im) f'.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hfx
  have hvy : HasDerivAt (fun t : ℝ ↦ (f ((x : ℂ) + (t : ℂ) * Complex.I)).im) f'.re y := by
    simpa only [Function.comp_def, Complex.imCLM_apply, Complex.I_mul_im] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hfy
  refine ⟨hux, huy, hvx, hvy, ?_, ?_, ?_⟩
  · rw [hux.deriv, hvy.deriv]
  · rw [huy.deriv, hvx.deriv]
  · rw [hux.deriv, hvx.deriv, huy.deriv, hvy.deriv]; ring

/-- Cauchy–Riemann gradient orthogonality for the Hill discriminant $\Delta_L(E)$ at
$E = x + iy$. -/
theorem hillDiscriminant_grad_orthogonal (V : ℤ → ℂ) (L : ℕ) (x y : ℝ) :
    deriv (fun t : ℝ ↦ (hillDiscriminant V L ((t : ℂ) + (y : ℂ) * Complex.I)).re) x =
      deriv (fun t : ℝ ↦ (hillDiscriminant V L ((x : ℂ) + (t : ℂ) * Complex.I)).im) y ∧
    deriv (fun t : ℝ ↦ (hillDiscriminant V L ((x : ℂ) + (t : ℂ) * Complex.I)).re) y =
      -deriv (fun t : ℝ ↦ (hillDiscriminant V L ((t : ℂ) + (y : ℂ) * Complex.I)).im) x ∧
    deriv (fun t : ℝ ↦ (hillDiscriminant V L ((t : ℂ) + (y : ℂ) * Complex.I)).re) x *
        deriv (fun t : ℝ ↦ (hillDiscriminant V L ((t : ℂ) + (y : ℂ) * Complex.I)).im) x +
      deriv (fun t : ℝ ↦ (hillDiscriminant V L ((x : ℂ) + (t : ℂ) * Complex.I)).re) y *
        deriv (fun t : ℝ ↦ (hillDiscriminant V L ((x : ℂ) + (t : ℂ) * Complex.I)).im) y = 0 := by
  have hfun : hillDiscriminant V L = fun z ↦ (hillDiscriminantPoly V L).eval z :=
    funext fun z ↦ (eval_hillDiscriminantPoly V L z).symm
  have hf := (hillDiscriminantPoly V L).hasDerivAt ((x : ℂ) + (y : ℂ) * Complex.I)
  rw [← hfun] at hf
  obtain ⟨_, _, _, _, h1, h2, h3⟩ := cauchyRiemann_grad_orthogonal hf
  exact ⟨h1, h2, h3⟩

/-- Cauchy–Riemann gradient orthogonality for the sparse discriminant $\Delta_L(E)$ at
$E = x + iy$. -/
theorem discriminant_grad_orthogonal (L : ℕ) (v : ℂ) (x y : ℝ) :
    deriv (fun t : ℝ ↦ (discriminant L v ((t : ℂ) + (y : ℂ) * Complex.I)).re) x =
      deriv (fun t : ℝ ↦ (discriminant L v ((x : ℂ) + (t : ℂ) * Complex.I)).im) y ∧
    deriv (fun t : ℝ ↦ (discriminant L v ((x : ℂ) + (t : ℂ) * Complex.I)).re) y =
      -deriv (fun t : ℝ ↦ (discriminant L v ((t : ℂ) + (y : ℂ) * Complex.I)).im) x ∧
    deriv (fun t : ℝ ↦ (discriminant L v ((t : ℂ) + (y : ℂ) * Complex.I)).re) x *
        deriv (fun t : ℝ ↦ (discriminant L v ((t : ℂ) + (y : ℂ) * Complex.I)).im) x +
      deriv (fun t : ℝ ↦ (discriminant L v ((x : ℂ) + (t : ℂ) * Complex.I)).re) y *
        deriv (fun t : ℝ ↦ (discriminant L v ((x : ℂ) + (t : ℂ) * Complex.I)).im) y = 0 := by
  have hfun : discriminant L v = hillDiscriminant (sparsePotentialFun L v) L :=
    funext (discriminant_def L v)
  rw [hfun]; exact hillDiscriminant_grad_orthogonal (sparsePotentialFun L v) L x y

/-- Explicit formula $\Delta_3(E) = E^3 - 3E - v(E^2 - 1)$ for period $L = 3$. -/
theorem discriminant_three_eq (v E : ℂ) :
    discriminant 3 v E = E ^ 3 - 3 * E - v * (E ^ 2 - 1) := by
  rw [discriminant_def, hillDiscriminant_def,
    show ((3 : ℕ) : ℤ) = 2 + 1 by norm_num, transferMat_add_one,
    show (2 : ℤ) = 1 + 1 by norm_num, transferMat_add_one,
    show (1 : ℤ) = 0 + 1 by norm_num, transferMat_add_one, transferMat_zero, mul_one]
  have h1 : sparsePotentialFun 3 v 1 = 0 := by
    simpa using sparsePotentialFun_of_pos_lt (L := 3) (k := 1) (by omega) (by omega) v
  have h2 : sparsePotentialFun 3 v 2 = 0 := by
    simpa using sparsePotentialFun_of_pos_lt (L := 3) (k := 2) (by omega) (by omega) v
  have h3 : sparsePotentialFun 3 v 3 = v := by
    simpa using sparsePotentialFun_mul_period 3 v 1
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    stepTransfer_apply_zero_zero, stepTransfer_apply_zero_one,
    stepTransfer_apply_one_zero, stepTransfer_apply_one_one]
  rw [show (0 : ℤ) + 1 = 1 by rfl, show (1 : ℤ) + 1 = 2 by norm_num,
    show (2 : ℤ) + 1 = 3 by norm_num, h1, h2, h3]
  ring

/-- Real part $\Re\Delta_3(x + iy) = x^3 - 3xy^2 - 3x + 4xy$ when $L = 3$ and $v = 2i$. -/
theorem discriminant_three_two_mul_I_re (x y : ℝ) :
    (discriminant 3 (2 * Complex.I) ((x : ℂ) + (y : ℂ) * Complex.I)).re =
      x ^ 3 - 3 * x * y ^ 2 - 3 * x + 4 * x * y := by
  rw [discriminant_three_eq]; simp [pow_three, pow_two]; ring

/-- Imaginary part $\Im\Delta_3(x + iy) = 3x^2 y - y^3 - 3y - 2(x^2 - y^2 - 1)$ when $L = 3$
and $v = 2i$. -/
theorem discriminant_three_two_mul_I_im (x y : ℝ) :
    (discriminant 3 (2 * Complex.I) ((x : ℂ) + (y : ℂ) * Complex.I)).im =
      3 * x ^ 2 * y - y ^ 3 - 3 * y - 2 * (x ^ 2 - y ^ 2 - 1) := by
  rw [discriminant_three_eq]; simp [pow_three, pow_two]; ring

/-- Floquet spectrum equations for $L = 3, v = 2i$: $x + iy \in \sigma_\kappa(H)$ if and only
if $x^3 - 3xy^2 - 3x + 4xy = 2\cos\kappa$ and $3x^2 y - y^3 - 3y - 2(x^2 - y^2 - 1) = 0$. -/
theorem mem_sparseFloquetSpectrum_three_two_mul_I_iff (κ x y : ℝ) :
    (x : ℂ) + (y : ℂ) * Complex.I ∈ sparseFloquetSpectrum 3 (2 * Complex.I) κ ↔
      x ^ 3 - 3 * x * y ^ 2 - 3 * x + 4 * x * y = 2 * Real.cos κ ∧
        3 * x ^ 2 * y - y ^ 3 - 3 * y - 2 * (x ^ 2 - y ^ 2 - 1) = 0 := by
  rw [mem_sparseFloquetSpectrum_iff, Complex.ext_iff,
    discriminant_three_two_mul_I_re, discriminant_three_two_mul_I_im]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.mul_im, zero_mul, add_zero]

/-- Level-curve intersection characterization at $\kappa = \cos^{-1}(0.4)$ ($2\cos\kappa = 0.8$)
for $L = 3, v = 2i$. -/
theorem mem_sparseFloquetSpectrum_three_two_mul_I_arccos_iff (x y : ℝ) :
    (x : ℂ) + (y : ℂ) * Complex.I ∈
        sparseFloquetSpectrum 3 (2 * Complex.I) (Real.arccos (0.4 : ℝ)) ↔
      x ^ 3 - 3 * x * y ^ 2 - 3 * x + 4 * x * y = (0.8 : ℝ) ∧
        3 * x ^ 2 * y - y ^ 3 - 3 * y - 2 * (x ^ 2 - y ^ 2 - 1) = 0 := by
  rw [mem_sparseFloquetSpectrum_three_two_mul_I_iff, Real.cos_arccos (by norm_num) (by norm_num)]
  norm_num

/-! ### 5. Pure-Imaginary Potential Symmetry Remark -/

/-- When $\Re(v) = 0$, the sparse discriminant satisfies
$\Delta_L(-\overline{E}) = (-1)^L \overline{\Delta_L(E)}$. -/
theorem discriminant_neg_conj_of_re_eq_zero {v : ℂ} (hv : v.re = 0) (L : ℕ) (E : ℂ) :
    discriminant L v (-starRingEnd ℂ E) = (-1 : ℂ) ^ L * starRingEnd ℂ (discriminant L v E) := by
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  have hD_sq : D * D = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]
  have hconj_v : starRingEnd ℂ v = -v := Complex.ext (by simp [hv]) (by simp)
  have hconj_pot : ∀ n : ℤ, -sparsePotentialFun L v n = starRingEnd ℂ (sparsePotentialFun L v n) :=
    fun n ↦ by rw [sparsePotentialFun_def]; split_ifs <;> simp [hconj_v]
  have hstep : ∀ n : ℤ,
      D * stepTransfer (sparsePotentialFun L v) (-starRingEnd ℂ E) n * D =
        -(stepTransfer (sparsePotentialFun L v) E n).map (starRingEnd ℂ) := fun n ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [D, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.diagonal_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, stepTransfer_apply_zero_zero,
        stepTransfer_apply_zero_one, stepTransfer_apply_one_zero, stepTransfer_apply_one_one,
        Matrix.neg_apply, Matrix.map_apply] <;>
      norm_num
    rw [← hconj_pot n]; ring
  have hpow : ∀ k : ℕ,
      D * transferMat (sparsePotentialFun L v) (-starRingEnd ℂ E) (k : ℤ) * D =
        (-1 : ℂ) ^ k • (transferMat (sparsePotentialFun L v) E (k : ℤ)).map (starRingEnd ℂ) := by
    intro k; induction k with
    | zero => simp [transferMat_zero, hD_sq]
    | succ k ih =>
      rw [Nat.cast_succ, transferMat_add_one, transferMat_add_one, Matrix.map_mul]
      calc D * (stepTransfer (sparsePotentialFun L v) (-starRingEnd ℂ E) (↑k + 1) *
              transferMat (sparsePotentialFun L v) (-starRingEnd ℂ E) ↑k) * D
          = (D * stepTransfer (sparsePotentialFun L v) (-starRingEnd ℂ E) (↑k + 1) * D) *
              (D * transferMat (sparsePotentialFun L v) (-starRingEnd ℂ E) ↑k * D) := by
            simp only [mul_assoc]; rw [← mul_assoc D D, hD_sq, one_mul]
        _ = (-(stepTransfer (sparsePotentialFun L v) E (↑k + 1)).map (starRingEnd ℂ)) *
              ((-1 : ℂ) ^ k • (transferMat (sparsePotentialFun L v) E ↑k).map (starRingEnd ℂ)) := by
            rw [hstep, ih]
        _ = (-1 : ℂ) ^ (k + 1) •
              ((stepTransfer (sparsePotentialFun L v) E (↑k + 1)).map (starRingEnd ℂ) *
                (transferMat (sparsePotentialFun L v) E ↑k).map (starRingEnd ℂ)) := by
            rw [neg_mul, Algebra.mul_smul_comm, ← neg_smul, pow_succ', neg_one_mul]
  have htr := congrArg Matrix.trace (hpow L)
  have hlhs : (D * transferMat (sparsePotentialFun L v) (-starRingEnd ℂ E) (L : ℤ) * D).trace =
      (transferMat (sparsePotentialFun L v) (-starRingEnd ℂ E) (L : ℤ)).trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, hD_sq, one_mul]
  have hrhs : ((-1 : ℂ) ^ L • (transferMat (sparsePotentialFun L v) E (L : ℤ)).map
        (starRingEnd ℂ)).trace =
      (-1 : ℂ) ^ L * starRingEnd ℂ (transferMat (sparsePotentialFun L v) E (L : ℤ)).trace := by
    rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_fin_two, Matrix.trace_fin_two,
      Matrix.map_apply, Matrix.map_apply, map_add]
  rw [discriminant_def, hillDiscriminant_def, discriminant_def, hillDiscriminant_def,
    ← hlhs, htr, hrhs]

/-- **Imaginary-Axis Spectral Symmetry**: when $1 \le L$ and $\Re(v) = 0$, the spectrum
$\sigma(H)$ is symmetric about the imaginary axis: $-\overline{E} \in \sigma(H)$ if and only if
$E \in \sigma(H)$. -/
theorem neg_conj_mem_spectrum_iff_of_re_eq_zero {L : ℕ} (hL : 1 ≤ L) {v : ℂ} (hv : v.re = 0)
    (E : ℂ) :
    -starRingEnd ℂ E ∈ spectrum ℂ (sparseSchrodinger L v) ↔
      E ∈ spectrum ℂ (sparseSchrodinger L v) := by
  have hsign : ∀ {w : ℂ}, (∃ x ∈ Set.Icc (-2 : ℝ) 2,
      (-1 : ℂ) ^ L * starRingEnd ℂ w = (x : ℂ)) →
      ∃ y ∈ Set.Icc (-2 : ℝ) 2, w = (y : ℂ) := by
    rintro w ⟨x, ⟨hx1, hx2⟩, hx⟩
    refine ⟨(-1 : ℝ) ^ L * x,
      ⟨by rcases neg_one_pow_eq_or ℝ L with h | h <;> rw [h] <;> linarith,
       by rcases neg_one_pow_eq_or ℝ L with h | h <;> rw [h] <;> linarith⟩, ?_⟩
    have hconj := congrArg (starRingEnd ℂ) hx
    simp only [map_mul, map_pow, map_neg, map_one, starRingEnd_self_apply,
      Complex.conj_ofReal] at hconj
    have hmul := congrArg ((-1 : ℂ) ^ L * ·) hconj
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at hmul
    simpa using hmul
  rw [mem_spectrum_sparseSchrodinger_iff hL, mem_spectrum_sparseSchrodinger_iff hL]
  refine ⟨fun h ↦ hsign ((discriminant_neg_conj_of_re_eq_zero hv L E) ▸ h), ?_⟩
  rintro ⟨x, ⟨hx1, hx2⟩, hx⟩
  rw [discriminant_neg_conj_of_re_eq_zero hv L E]
  refine ⟨(-1 : ℝ) ^ L * x,
    ⟨by rcases neg_one_pow_eq_or ℝ L with h | h <;> rw [h] <;> linarith,
     by rcases neg_one_pow_eq_or ℝ L with h | h <;> rw [h] <;> linarith⟩, ?_⟩
  rw [hx, Complex.conj_ofReal]; push_cast; rfl

end Papers.arxiv_2211_03326
