module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Klyuev, Sanjay Raman,
   "Multiplication Kernels for the Analytic Langlands Program in Genus Zero", arXiv:2212.06932,
   https://arxiv.org/abs/2212.06932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06932.TwistedKernel1DB8
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Twisted Kernel in 1D and Invertible Diagonal `n × n` Lifting (Propositions B.6 & B.8)

Public entry point re-exporting the 1D Proposition B.6 and B.8 formalization
(`TwistedKernel1DPos`, `TwistedKernel1DFourier`, `TwistedKernel1DB8`) together with the sharp
lifting of Propositions B.6 and B.8 to invertible diagonal `n × n` matrices `A = Matrix.diagonal a`
(`∀ i, a i ≠ 0`) on `EuclideanSpace ℂ (Fin n)` from Appendix B of Klyuev and Raman,
*Multiplication Kernels for the Analytic Langlands Program in Genus Zero*, `arXiv:2212.06932`:

* `twistedKernelRepDiag` and `twistedKernelDiag`: smooth Fourier representative and distributional
  integral value for `E(Matrix.diagonal a, x) ∏ i, |x_i|^{s_i}`.
* `propB8_smooth_y_diag`, `propB8_smooth_a_diag`, `propB8_holo_s_diag`, `propB8_polyGrowth_diag`.
* `twistedQuadDistDiagPos`, `twistedQuadDistDiagPos_eq_integral`,
  `isRepresentedBy_twistedQuadDistDiagPos`, `propB8_fourier_diag_pos`,
  `hasDistIntegral_twistedQuadDistDiagPos`.
* `twistedKernel1D_nonvacuous_witness`: non-vacuity witness verifying joint satisfiability of all
  hypotheses in 1D and 2D diagonal settings.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_06932

open MeasureTheory Filter Topology SchwartzMap TemperedDistribution
open scoped Real InnerProductSpace FourierTransform ComplexConjugate ENNReal ContDiff LineDeriv

section DiagonalLifting

/-- Smooth Fourier representative `g_diag(a, s, y) = ∏ i, twistedKernelRep1D (a i) (s i) (y i)`
for invertible diagonal `A = Matrix.diagonal a` on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def twistedKernelRepDiag {n : ℕ} (a s : Fin n → ℂ)
    (y : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∏ i : Fin n, twistedKernelRep1D (a i) (s i) (y i)

theorem twistedKernelRepDiag_def {n : ℕ} (a s : Fin n → ℂ)
    (y : EuclideanSpace ℂ (Fin n)) :
    twistedKernelRepDiag a s y = ∏ i : Fin n, twistedKernelRep1D (a i) (s i) (y i) := by rfl

/-- Distributional integral value at `y = 0` for invertible diagonal `A = Matrix.diagonal a`. -/
noncomputable def twistedKernelDiag {n : ℕ} (a s : Fin n → ℂ) : ℂ :=
  twistedKernelRepDiag a s 0

theorem twistedKernelDiag_def {n : ℕ} (a s : Fin n → ℂ) :
    twistedKernelDiag a s = twistedKernelRepDiag a s 0 := by rfl

/-- Proposition B.8 for invertible diagonal `A`: smoothness in `y : EuclideanSpace ℂ (Fin n)`. -/
theorem propB8_smooth_y_diag {n : ℕ} {a s : Fin n → ℂ} (ha : ∀ i, a i ≠ 0)
    (hs : ∀ i, ∀ k : ℤ, s i ≠ 2 * (k : ℂ)) :
    ContDiff ℝ ∞ (twistedKernelRepDiag a s) := by
  have heq : twistedKernelRepDiag a s =
      fun y => ∏ i : Fin n, twistedKernelRep1D (a i) (s i) (y i) := rfl
  rw [heq]
  have hproj : ∀ i : Fin n, ContDiff ℝ ∞ (fun y : EuclideanSpace ℂ (Fin n) => y i) := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff
  exact contDiff_prod fun i _ => (propB8_smooth_y_1D (ha i) (hs i)).comp (hproj i)

/-- Proposition B.8 for invertible diagonal `A`: smoothness in `a : Fin n → ℂ` at every
`a` with `∀ i, a i ≠ 0`. -/
theorem propB8_smooth_a_diag {n : ℕ} {a s : Fin n → ℂ} (ha : ∀ i, a i ≠ 0)
    (hs : ∀ i, ∀ k : ℤ, s i ≠ 2 * (k : ℂ)) (y : EuclideanSpace ℂ (Fin n)) :
    ContDiffAt ℝ ∞ (fun a' : Fin n → ℂ => twistedKernelRepDiag a' s y) a := by
  have heq : (fun a' : Fin n → ℂ => twistedKernelRepDiag a' s y) =
      fun a' => ∏ i ∈ (Finset.univ : Finset (Fin n)), twistedKernelRep1D (a' i) (s i) (y i) := rfl
  rw [heq]
  have hprod : ∀ S : Finset (Fin n),
      ContDiffAt ℝ ∞ (fun a' : Fin n → ℂ => ∏ i ∈ S, twistedKernelRep1D (a' i) (s i) (y i)) a := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using contDiffAt_const
    | @insert i S hi ih =>
      have heq_ins : (fun a' : Fin n → ℂ =>
          ∏ j ∈ insert i S, twistedKernelRep1D (a' j) (s j) (y j)) =
          fun a' => twistedKernelRep1D (a' i) (s i) (y i) *
            ∏ j ∈ S, twistedKernelRep1D (a' j) (s j) (y j) :=
        funext fun a' => Finset.prod_insert hi
      rw [heq_ins]
      exact ((propB8_smooth_a_1D (ha i) (hs i) (y i)).comp a
        (ContinuousLinearMap.proj (R := ℝ) i).contDiff.contDiffAt).mul ih
  exact hprod Finset.univ

/-- Proposition B.8 for invertible diagonal `A`: holomorphy in each coordinate `s_i ∈ ℂ \ 2ℤ`. -/
theorem propB8_holo_s_diag {n : ℕ} {a : Fin n → ℂ} (ha : ∀ i, a i ≠ 0)
    (s : Fin n → ℂ) (i : Fin n) (y : EuclideanSpace ℂ (Fin n)) :
    DifferentiableOn ℂ
      (fun z : ℂ => twistedKernelRepDiag a (Function.update s i z) y)
      {z : ℂ | ∀ k : ℤ, z ≠ 2 * (k : ℂ)} := by
  have heq : (fun z : ℂ => twistedKernelRepDiag a (Function.update s i z) y) =
      fun z => ∏ j ∈ (Finset.univ : Finset (Fin n)),
        twistedKernelRep1D (a j) (Function.update s i z j) (y j) := rfl
  rw [heq]
  have hprod : ∀ S : Finset (Fin n),
      DifferentiableOn ℂ (fun z : ℂ =>
        ∏ j ∈ S, twistedKernelRep1D (a j) (Function.update s i z j) (y j))
        {z : ℂ | ∀ k : ℤ, z ≠ 2 * (k : ℂ)} := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [differentiableOn_const]
    | @insert j S hj ih =>
      have heq_ins : (fun z : ℂ =>
          ∏ l ∈ insert j S, twistedKernelRep1D (a l) (Function.update s i z l) (y l)) =
          fun z => twistedKernelRep1D (a j) (Function.update s i z j) (y j) *
            ∏ l ∈ S, twistedKernelRep1D (a l) (Function.update s i z l) (y l) :=
        funext fun z => Finset.prod_insert hj
      rw [heq_ins]
      refine DifferentiableOn.mul ?_ ih
      by_cases hji : j = i
      · subst hji
        simpa [Function.update_self] using propB8_holo_s_1D (ha j) (y j)
      · simp [Function.update_of_ne hji, differentiableOn_const]
  exact hprod Finset.univ

/-- Proposition B.8 for invertible diagonal `A`: polynomial growth in `y`. -/
theorem propB8_polyGrowth_diag {n : ℕ} {a s : Fin n → ℂ} (ha : ∀ i, a i ≠ 0)
    (hs : ∀ i, ∀ k : ℤ, s i ≠ 2 * (k : ℂ)) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ y : EuclideanSpace ℂ (Fin n),
      ‖twistedKernelRepDiag a s y‖ ≤ C * (1 + ‖y‖) ^ N := by
  choose C N hC0 hC using fun i : Fin n => propB8_polyGrowth_1D (ha i) (hs i)
  refine ⟨∏ i : Fin n, C i, ∑ i : Fin n, N i, Finset.prod_nonneg fun i _ => hC0 i, fun y => ?_⟩
  rw [twistedKernelRepDiag_def, norm_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  gcongr with i _
  exact (hC i (y i)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (PiLp.norm_apply_le y i) 1) (N i)) (hC0 i))

/-! ### Measure-preserving product decompositions on `EuclideanSpace ℂ (Fin n)` -/

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (hfg i (Finset.mem_insert_self i s))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (fun j hj => hfg j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj))
      ((hf i (Finset.mem_insert_self i s)).trans (hfg i (Finset.mem_insert_self i s)))

private lemma continuous_finset_sum_c {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a : α => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have heq : (fun a : α => ∑ j ∈ insert i s, f j a) = fun a => f i a + ∑ j ∈ s, f j a :=
      funext fun a => Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma one_add_pow_le_two_pow (r : ℝ) (hr : 0 ≤ r) (K : ℕ) :
    (1 + r) ^ K ≤ (2 : ℝ) ^ K * (1 + r ^ K) := by
  have h1 : 1 + r ≤ 2 * max 1 r := by linarith [le_max_left 1 r, le_max_right 1 r]
  have h2 : (1 + r) ^ K ≤ (2 : ℝ) ^ K * (max 1 r) ^ K := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 K
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases max_cases (1 : ℝ) r with ⟨heq, _⟩ | ⟨heq, _⟩
  · rw [heq, one_pow]; linarith [pow_nonneg hr K]
  · rw [heq]; linarith

private noncomputable def euclidSuccEquiv (n : ℕ) :
    EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℂ × EuclideanSpace ℂ (Fin n)) where
  toFun z := WithLp.toLp 2 (z 0, WithLp.toLp 2 (fun i : Fin n => z i.succ))
  invFun p := WithLp.toLp 2 (Fin.cons p.ofLp.1 (fun i : Fin n => p.ofLp.2 i))
  map_add' z w := by
    apply WithLp.ofLp_injective 2
    ext <;> rfl
  map_smul' r z := by
    apply WithLp.ofLp_injective 2
    ext <;> rfl
  left_inv z := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  norm_map' z := by
    set w : WithLp 2 (ℂ × EuclideanSpace ℂ (Fin n)) :=
      WithLp.toLp 2 (z 0, WithLp.toLp 2 (fun i : Fin n => z i.succ))
    have hsq : ‖w‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_succ]
      rfl
    change ‖w‖ = ‖z‖
    nlinarith [norm_nonneg z, norm_nonneg w]

private noncomputable def euclidSuccCLE (n : ℕ) :
    (ℂ × EuclideanSpace ℂ (Fin n)) ≃L[ℝ] EuclideanSpace ℂ (Fin (n + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 (Fin.cons p.1 (fun i : Fin n => p.2 i))
      invFun := fun z => (z 0, WithLp.toLp 2 (fun i : Fin n => z i.succ))
      map_add' := fun p q => by
        ext i; refine Fin.cases rfl (fun _ => rfl) i
      map_smul' := fun r p => by
        ext i; refine Fin.cases rfl (fun _ => rfl) i
      left_inv := fun ⟨z₀, z'⟩ => by
        ext <;> simp
      right_inv := fun z => by
        ext i; refine Fin.cases ?_ ?_ i <;> simp }

private lemma euclidSuccCLE_apply (n : ℕ) (z₀ : ℂ) (z' : EuclideanSpace ℂ (Fin n)) :
    euclidSuccCLE n (z₀, z') = WithLp.toLp 2 (Fin.cons z₀ (fun i : Fin n => z' i)) := rfl

private lemma euclidSuccCLE_norm_sq (n : ℕ) (z₀ : ℂ) (z' : EuclideanSpace ℂ (Fin n)) :
    ‖euclidSuccCLE n (z₀, z')‖ ^ 2 = ‖z₀‖ ^ 2 + ‖z'‖ ^ 2 := by
  rw [euclidSuccCLE_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp

private lemma euclidSuccCLE_norm_fst_le (n : ℕ) (z₀ : ℂ) (z' : EuclideanSpace ℂ (Fin n)) :
    ‖z₀‖ ≤ ‖euclidSuccCLE n (z₀, z')‖ := by
  have hsq := euclidSuccCLE_norm_sq n z₀ z'
  nlinarith [norm_nonneg z₀, norm_nonneg z', norm_nonneg (euclidSuccCLE n (z₀, z'))]

private lemma euclidSuccCLE_norm_snd_le (n : ℕ) (z₀ : ℂ) (z' : EuclideanSpace ℂ (Fin n)) :
    ‖z'‖ ≤ ‖euclidSuccCLE n (z₀, z')‖ := by
  have hsq := euclidSuccCLE_norm_sq n z₀ z'
  nlinarith [norm_nonneg z₀, norm_nonneg z', norm_nonneg (euclidSuccCLE n (z₀, z'))]

private noncomputable def euclidSuccMeasEquiv (n : ℕ) :
    EuclideanSpace ℂ (Fin (n + 1)) ≃ᵐ ℂ × EuclideanSpace ℂ (Fin n) :=
  (euclidSuccEquiv n).toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (ℂ × EuclideanSpace ℂ (Fin n))).symm

private lemma euclidSuccMeasEquiv_symm_eq (n : ℕ) (p : ℂ × EuclideanSpace ℂ (Fin n)) :
    (euclidSuccMeasEquiv n).symm p = euclidSuccCLE n p := rfl

private lemma euclidSuccMeasEquiv_measurePreserving (n : ℕ) :
    MeasurePreserving (euclidSuccMeasEquiv n) volume (volume.prod volume) :=
  (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod
    (U := ℂ) (V := EuclideanSpace ℂ (Fin n))).comp (euclidSuccEquiv n).measurePreserving

private lemma euclidSuccMeasEquiv_symm_measurePreserving (n : ℕ) :
    MeasurePreserving (euclidSuccMeasEquiv n).symm (volume.prod volume) volume :=
  (euclidSuccMeasEquiv_measurePreserving n).symm

private lemma euclidZero_volume_univ :
    (volume : Measure (EuclideanSpace ℂ (Fin 0))) Set.univ = 1 := by
  let e0 : EuclideanSpace ℂ (Fin 0) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0) :=
    { toFun := fun _ => 0
      invFun := fun _ => 0
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp
      left_inv := fun z => by ext i; exact Fin.elim0 i
      right_inv := fun z => by ext i; exact Fin.elim0 i
      norm_map' := fun z => by simp [Subsingleton.elim z 0] }
  have hmp : MeasurePreserving
      (e0.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin 0 → ℝ)).symm) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 0)).comp
      e0.measurePreserving
  have h1 : (volume : Measure (EuclideanSpace ℂ (Fin 0))) Set.univ =
      (volume : Measure (Fin 0 → ℝ)) Set.univ := by
    rw [← hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet]; rfl
  rw [h1]
  change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
  rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) by ext; simp,
    Measure.pi_pi]
  simp

private lemma integral_euclidZero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : EuclideanSpace ℂ (Fin 0) → F) :
    ∫ z : EuclideanSpace ℂ (Fin 0), f z = f 0 := by
  have h1 : f = fun _ => f 0 := funext fun z => by rw [Subsingleton.elim z 0]
  rw [h1, integral_const, Measure.real, euclidZero_volume_univ]
  simp

private noncomputable def euclidRealEquiv (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) where
  toFun z := WithLp.toLp 2 fun k : Fin (2 * n) =>
    let p := finProdFinEquiv.symm (Fin.cast (mul_comm 2 n) k)
    if p.2 = 0 then (z p.1).re else (z p.1).im
  invFun u := WithLp.toLp 2 fun i : Fin n =>
    Complex.mk
      (u (Fin.cast (mul_comm n 2) (finProdFinEquiv (i, 0))))
      (u (Fin.cast (mul_comm n 2) (finProdFinEquiv (i, 1))))
  map_add' z w := by
    ext k; dsimp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp
  map_smul' r z := by
    ext k; dsimp only [WithLp.ofLp_smul, Pi.smul_apply]; split_ifs <;> simp
  left_inv z := by
    ext i
    apply Complex.ext <;> simp
  right_inv u := by
    ext k
    dsimp only
    set p := finProdFinEquiv.symm (Fin.cast (mul_comm 2 n) k) with hp
    have hk : Fin.cast (mul_comm n 2) (finProdFinEquiv p) = k := by
      rw [hp, Equiv.apply_symm_apply]; ext; rfl
    have h2 : p.2 = 0 ∨ p.2 = 1 := by omega
    rcases h2 with h0 | h1
    · simp only [h0, ↓reduceIte]
      have : (p.1, (0 : Fin 2)) = p := Prod.ext rfl h0.symm
      rw [this, hk]
    · simp only [h1, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      have : (p.1, (1 : Fin 2)) = p := Prod.ext rfl h1.symm
      rw [this, hk]
  norm_map' z := by
    set w : EuclideanSpace ℝ (Fin (2 * n)) := WithLp.toLp 2 fun k : Fin (2 * n) =>
      let p := finProdFinEquiv.symm (Fin.cast (mul_comm 2 n) k)
      if p.2 = 0 then (z p.1).re else (z p.1).im
    have hsq : ‖w‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
        finProdFinEquiv.trans (finCongr (mul_comm n 2))
      rw [← Equiv.sum_comp e]
      have hcast : ∀ p : Fin n × Fin 2,
          finProdFinEquiv.symm (Fin.cast (mul_comm 2 n) (e p)) = p := fun p => by
        have : Fin.cast (mul_comm 2 n) (e p) = finProdFinEquiv p := by
          ext; simp [e, finCongr_apply]
        rw [this, Equiv.symm_apply_apply]
      have heval : ∀ p : Fin n × Fin 2,
          ‖w (e p)‖ ^ 2 = (if p.2 = 0 then (z p.1).re else (z p.1).im) ^ 2 := fun p => by
        dsimp only [w]; rw [hcast p, Real.norm_eq_abs, sq_abs]
      simp_rw [heval]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    change ‖w‖ = ‖z‖
    nlinarith [norm_nonneg z, norm_nonneg w]

private lemma integrable_prod_euclid {n : ℕ} {f : Fin n → ℂ → ℝ}
    (hf : ∀ i, Integrable (f i) volume) :
    Integrable (fun z : EuclideanSpace ℂ (Fin n) => ∏ i : Fin n, f i (z i)) volume := by
  induction n with
  | zero =>
    have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℂ (Fin 0))) :=
      ⟨by rw [euclidZero_volume_univ]; exact ENNReal.one_lt_top⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact integrable_const (1 : ℝ)
  | succ n ih =>
    have hmp := euclidSuccMeasEquiv_measurePreserving n
    have hprod : Integrable (fun p : ℂ × EuclideanSpace ℂ (Fin n) =>
        f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)) (volume.prod volume) :=
      (hf 0).mul_prod (ih fun i => hf i.succ)
    have hcomp := (hmp.integrable_comp_emb (euclidSuccMeasEquiv n).measurableEmbedding).mpr hprod
    refine hcomp.congr (Filter.Eventually.of_forall fun z => ?_)
    change f 0 (z 0) * ∏ i : Fin n, f i.succ (z i.succ) = ∏ i : Fin (n + 1), f i (z i)
    rw [Fin.prod_univ_succ]

private lemma integrable_one_add_norm_neg_pow_1D :
    Integrable (fun z : ℂ => (1 + ‖z‖) ^ (-(3 : ℝ))) volume := by
  have h1 := integrableOn_closedBall_norm_rpow (α := 0) (by norm_num) 1
  have h2 := integrableOn_compl_ball_norm_rpow (α := -3) (by norm_num) zero_lt_one
  have hdom : Integrable (Set.indicator (Metric.closedBall (0 : ℂ) 1) (fun _ => (1 : ℝ)) +
      Set.indicator (Metric.ball (0 : ℂ) 1)ᶜ (fun z : ℂ => ‖z‖ ^ (-(3 : ℝ)))) volume :=
    ((integrable_indicator_iff measurableSet_closedBall).mpr (by simpa using h1)).add
      ((integrable_indicator_iff measurableSet_ball.compl).mpr h2)
  refine hdom.mono'
    ((continuous_const.add continuous_norm).rpow_const
      (fun z => Or.inl (by dsimp only [Pi.add_apply]; linarith [norm_nonneg z]))
        |>.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  by_cases hz : ‖z‖ ≤ 1
  · have hm : z ∈ Metric.closedBall (0 : ℂ) 1 := by simpa [Metric.mem_closedBall] using hz
    dsimp only [Pi.add_apply]; rw [Set.indicator_of_mem hm]
    have hle1 : (1 + ‖z‖) ^ (-(3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) (by norm_num)
    have hnn : 0 ≤ Set.indicator (Metric.ball (0 : ℂ) 1)ᶜ (fun w : ℂ => ‖w‖ ^ (-(3 : ℝ))) z :=
      Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) z
    linarith
  · push Not at hz
    have hm : z ∈ (Metric.ball (0 : ℂ) 1)ᶜ := by simpa [Metric.mem_ball] using hz.le
    dsimp only [Pi.add_apply]; rw [Set.indicator_of_mem hm]
    have hle : (1 + ‖z‖) ^ (-(3 : ℝ)) ≤ ‖z‖ ^ (-(3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    have hnn : 0 ≤ Set.indicator (Metric.closedBall (0 : ℂ) 1) (fun _ => (1 : ℝ)) z :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) z
    linarith

private lemma integrable_one_add_norm_neg_pow_euclid (n : ℕ) :
    Integrable (fun z : EuclideanSpace ℂ (Fin n) => (1 + ‖z‖) ^ (-(3 * (n : ℝ)))) volume := by
  have hprod := integrable_prod_euclid (n := n)
    (f := fun _ z => (1 + ‖z‖) ^ (-(3 : ℝ))) (fun _ => integrable_one_add_norm_neg_pow_1D)
  refine hprod.mono'
    ((continuous_const.add continuous_norm).rpow_const
      (fun z => Or.inl (by dsimp only [Pi.add_apply]; linarith [norm_nonneg z]))
        |>.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have h1 : (1 + ‖z‖) ^ (-(3 * (n : ℝ))) = ∏ _ : Fin n, (1 + ‖z‖) ^ (-(3 : ℝ)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [h1]
  exact finset_prod_le_prod_real Finset.univ (fun _ _ => Real.rpow_nonneg (by positivity) _)
    fun i _ => Real.rpow_le_rpow_of_nonpos (by positivity)
      (add_le_add_right (PiLp.norm_apply_le z i) 1) (by norm_num)

private lemma integrable_norm_rpow_div_one_add_1D {s : ℂ} (hs : -2 < s.re) (M : ℕ)
    (hM : s.re + 2 < (M : ℝ)) :
    Integrable (fun z : ℂ => ‖(‖z‖ : ℂ) ^ s‖ * (1 + ‖z‖) ^ (-(M : ℝ))) volume := by
  have h1 := integrableOn_closedBall_norm_rpow (α := s.re) hs 1
  have h2 := integrableOn_compl_ball_norm_rpow (α := s.re - (M : ℝ)) (by linarith) zero_lt_one
  have hdom : Integrable (Set.indicator (Metric.closedBall (0 : ℂ) 1) (fun z : ℂ => ‖z‖ ^ s.re) +
      Set.indicator (Metric.ball (0 : ℂ) 1)ᶜ (fun z : ℂ => ‖z‖ ^ (s.re - (M : ℝ)))) volume :=
    ((integrable_indicator_iff measurableSet_closedBall).mpr h1).add
      ((integrable_indicator_iff measurableSet_ball.compl).mpr h2)
  have hmeas : AEStronglyMeasurable (fun z : ℂ => ‖(‖z‖ : ℂ) ^ s‖ * (1 + ‖z‖) ^ (-(M : ℝ)))
      volume :=
    (measurable_norm_cpow s).norm.aestronglyMeasurable.mul
      (((continuous_const.add continuous_norm).rpow_const
        (fun z => Or.inl (by dsimp only [Pi.add_apply]; linarith [norm_nonneg z]))
      ).aestronglyMeasurable)
  have hM_neg : -(M : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg M)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _))]
  have hcp : ‖(‖z‖ : ℂ) ^ s‖ ≤ ‖z‖ ^ s.re := by
    by_cases hz : z = 0
    · subst hz; simp only [norm_zero, Complex.ofReal_zero]
      by_cases hs0 : s = 0
      · subst hs0; simp
      · rw [Complex.zero_cpow hs0, norm_zero]; exact Real.rpow_nonneg le_rfl _
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hz)]
  by_cases hz : ‖z‖ ≤ 1
  · have hm : z ∈ Metric.closedBall (0 : ℂ) 1 := by simpa [Metric.mem_closedBall] using hz
    dsimp only [Pi.add_apply]; rw [Set.indicator_of_mem hm]
    have hle1 : (1 + ‖z‖) ^ (-(M : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) hM_neg
    have hnn : 0 ≤ Set.indicator (Metric.ball (0 : ℂ) 1)ᶜ
        (fun w : ℂ => ‖w‖ ^ (s.re - (M : ℝ))) z :=
      Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) z
    have hmul : ‖(‖z‖ : ℂ) ^ s‖ * (1 + ‖z‖) ^ (-(M : ℝ)) ≤ ‖z‖ ^ s.re :=
      (mul_le_mul hcp hle1 (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq (mul_one _)
    linarith
  · push Not at hz
    have hm : z ∈ (Metric.ball (0 : ℂ) 1)ᶜ := by simpa [Metric.mem_ball] using hz.le
    dsimp only [Pi.add_apply]; rw [Set.indicator_of_mem hm]
    have hle : (1 + ‖z‖) ^ (-(M : ℝ)) ≤ ‖z‖ ^ (-(M : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hM_neg
    have hnn : 0 ≤ Set.indicator (Metric.closedBall (0 : ℂ) 1) (fun w : ℂ => ‖w‖ ^ s.re) z :=
      Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) z
    have hmul : ‖(‖z‖ : ℂ) ^ s‖ * (1 + ‖z‖) ^ (-(M : ℝ)) ≤ ‖z‖ ^ (s.re - (M : ℝ)) := by
      refine (mul_le_mul hcp hle (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq ?_
      rw [← Real.rpow_add (by linarith), sub_eq_add_neg]
    linarith

private lemma norm_schwartz_le_seminorm_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : 𝓢(E, ℂ)) (K : ℕ) (x : E) :
    ‖h x‖ ≤ (2 : ℝ) ^ (K + 1) *
      (({(0, 0), (K, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ E ℂ) h) *
      (1 + ‖x‖) ^ (-(K : ℝ)) := by
  let S : Finset (ℕ × ℕ) := {(0, 0), (K, 0)}
  have h0 : ‖h x‖ ≤ S.sup (schwartzSeminormFamily ℂ E ℂ) h := by
    have hle := SchwartzMap.norm_le_seminorm ℂ h x
    exact hle.trans (Seminorm.le_def.mp
      (Finset.le_sup (f := schwartzSeminormFamily ℂ E ℂ) (by simp [S] : (0, 0) ∈ S)) h)
  have hK : ‖x‖ ^ K * ‖h x‖ ≤ S.sup (schwartzSeminormFamily ℂ E ℂ) h := by
    have hle := SchwartzMap.le_seminorm ℂ K 0 h x
    rw [norm_iteratedFDeriv_zero] at hle
    exact hle.trans (Seminorm.le_def.mp
      (Finset.le_sup (f := schwartzSeminormFamily ℂ E ℂ) (by simp [S] : (K, 0) ∈ S)) h)
  have hpow := one_add_pow_le_two_pow ‖x‖ (norm_nonneg x) K
  have hmul : (1 + ‖x‖) ^ K * ‖h x‖ ≤
      (2 : ℝ) ^ (K + 1) * S.sup (schwartzSeminormFamily ℂ E ℂ) h := by
    have h1 := mul_le_mul_of_nonneg_right hpow (norm_nonneg (h x))
    rw [mul_assoc, add_mul, one_mul] at h1
    have h2 : ‖h x‖ + ‖x‖ ^ K * ‖h x‖ ≤ 2 * S.sup (schwartzSeminormFamily ℂ E ℂ) h := by linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
  have hpos : (0 : ℝ) < (1 + ‖x‖) ^ K := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos,
    mul_comm]
  exact hmul

private lemma quadExpE_diagonal {n : ℕ} (a : Fin n → ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    quadExpE (Matrix.diagonal a) z = ∏ i : Fin n, quadExpEC (a i) (z i) := by
  rw [quadExpE_apply]
  have hsum : (∑ i : Fin n, ∑ j : Fin n, z i * Matrix.diagonal a i j * z j) =
      ∑ i : Fin n, a i * (z i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.diagonal_apply_eq]; ring
    · intro j _ hji; simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hsum, map_sum, ← Finset.sum_sub_distrib, Complex.exp_sum]
  exact Finset.prod_congr rfl fun i _ => (quadExpEC_apply (a i) (z i)).symm

private lemma diagKernel_measurable {n : ℕ} (a s : Fin n → ℂ) :
    Measurable (fun x : EuclideanSpace ℂ (Fin n) =>
      quadExpE (Matrix.diagonal a) x * ∏ i : Fin n, (‖x i‖ : ℂ) ^ s i) :=
  (measurable_quadExpE _).mul
    (Finset.measurable_prod Finset.univ fun i _ =>
      (measurable_norm_cpow (s i)).comp ((EuclideanSpace.proj i).continuous.measurable))

private lemma diagKernel_integrable_mul_schwartz {n : ℕ} (a s : Fin n → ℂ)
    (hs_re : ∀ i, -2 < (s i).re) (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    Integrable (fun x : EuclideanSpace ℂ (Fin n) =>
      (quadExpE (Matrix.diagonal a) x * ∏ i : Fin n, (‖x i‖ : ℂ) ^ s i) * h x) volume := by
  let M : ℕ := Finset.univ.sup fun i : Fin n => Nat.floor (max (s i).re 0) + 3
  have hM : ∀ i : Fin n, (s i).re + 2 < (M : ℝ) := fun i => by
    have h1 := Nat.lt_floor_add_one (max (s i).re 0)
    have h2 : (s i).re ≤ max (s i).re 0 := le_max_left _ _
    have h3 : Nat.floor (max (s i).re 0) + 3 ≤ M :=
      Finset.le_sup (f := fun j : Fin n => Nat.floor (max (s j).re 0) + 3) (Finset.mem_univ i)
    have h4 : ((Nat.floor (max (s i).re 0) + 3 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h3
    push_cast at h4; linarith
  have hprod : Integrable (fun x : EuclideanSpace ℂ (Fin n) =>
      ∏ i : Fin n, ‖(‖x i‖ : ℂ) ^ s i‖ * (1 + ‖x i‖) ^ (-(M : ℝ))) volume :=
    integrable_prod_euclid fun i => integrable_norm_rpow_div_one_add_1D (hs_re i) M (hM i)
  let C : ℝ := (2 : ℝ) ^ (n * M + 1) *
    (({(0, 0), (n * M, 0)} : Finset (ℕ × ℕ)).sup
      (schwartzSeminormFamily ℂ (EuclideanSpace ℂ (Fin n)) ℂ) h)
  refine (hprod.const_mul C).mono'
    ((diagKernel_measurable a s).aestronglyMeasurable.mul h.continuous.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_mul, norm_quadExpE, one_mul, norm_prod]
  have hsch := norm_schwartz_le_seminorm_div h (n * M) x
  have hpow : (1 + ‖x‖) ^ (-((n * M : ℕ) : ℝ)) ≤ ∏ i : Fin n, (1 + ‖x i‖) ^ (-(M : ℝ)) := by
    have h1 : (1 + ‖x‖) ^ (-((n * M : ℕ) : ℝ)) = ∏ _ : Fin n, (1 + ‖x‖) ^ (-(M : ℝ)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    rw [h1]
    exact finset_prod_le_prod_real Finset.univ (fun _ _ => Real.rpow_nonneg (by positivity) _)
      fun i _ => Real.rpow_le_rpow_of_nonpos (by positivity)
        (add_le_add_right (PiLp.norm_apply_le x i) 1) (neg_nonpos.mpr (Nat.cast_nonneg M))
  have hC0 : 0 ≤ C := mul_nonneg (by positivity) (apply_nonneg _ h)
  calc (∏ i : Fin n, ‖(‖x i‖ : ℂ) ^ s i‖) * ‖h x‖
      ≤ (∏ i : Fin n, ‖(‖x i‖ : ℂ) ^ s i‖) * (C * (1 + ‖x‖) ^ (-((n * M : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hsch (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ ≤ (∏ i : Fin n, ‖(‖x i‖ : ℂ) ^ s i‖) * (C * ∏ i : Fin n, (1 + ‖x i‖) ^ (-(M : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC0)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = C * ∏ i : Fin n, ‖(‖x i‖ : ℂ) ^ s i‖ * (1 + ‖x i‖) ^ (-(M : ℝ)) := by
        rw [Finset.prod_mul_distrib]; ring

/-- Tempered distribution on `EuclideanSpace ℂ (Fin n)` given by integrating against
`E(Matrix.diagonal a, x) * ∏ i, |x_i|^{s_i}` for `∀ i, -2 < (s i).re`. -/
noncomputable def twistedQuadDistDiagPos {n : ℕ} (a s : Fin n → ℂ)
    (hs_re : ∀ i, -2 < (s i).re) : 𝓢'(EuclideanSpace ℂ (Fin n), ℂ) :=
  let M : ℕ := Finset.univ.sup fun i : Fin n => Nat.floor (max (s i).re 0) + 3
  let I : ℝ := ∫ x : EuclideanSpace ℂ (Fin n),
    ∏ i : Fin n, ‖(‖x i‖ : ℂ) ^ s i‖ * (1 + ‖x i‖) ^ (-(M : ℝ))
  SchwartzMap.mkCLMtoNormedSpace (σ := RingHom.id ℂ)
    (fun h => ∫ x : EuclideanSpace ℂ (Fin n),
      (quadExpE (Matrix.diagonal a) x * ∏ i : Fin n, (‖x i‖ : ℂ) ^ s i) * h x)
    (fun h₁ h₂ => by
      have heq : (fun x : EuclideanSpace ℂ (Fin n) =>
          (quadExpE (Matrix.diagonal a) x * ∏ i : Fin n, (‖x i‖ : ℂ) ^ s i) * (h₁ + h₂) x) =
          fun x =>
            (quadExpE (Matrix.diagonal a) x * ∏ i : Fin n, (‖x i‖ : ℂ) ^ s i) * h₁ x +
            (quadExpE (Matrix.diagonal a) x * ∏ i : Fin n, (‖x i‖ : ℂ) ^ s i) * h₂ x :=
        funext fun x => by rw [add_apply, mul_add]
      rw [heq, integral_add (diagKernel_integrable_mul_schwartz a s hs_re h₁)
        (diagKernel_integrable_mul_schwartz a s hs_re h₂)])
    (fun c h => by
      have heq : (fun x : EuclideanSpace ℂ (Fin n) =>
          (quadExpE (Matrix.diagonal a) x * ∏ i : Fin n, (‖x i‖ : ℂ) ^ s i) * (c • h) x) =
          fun x => c *
            ((quadExpE (Matrix.diagonal a) x * ∏ i : Fin n, (‖x i‖ : ℂ) ^ s i) * h x) :=
        funext fun x => by simp only [smul_apply, smul_eq_mul]; ring
      rw [heq, integral_const_mul]; rfl)
    ⟨{(0, 0), (n * M, 0)}, (2 : ℝ) ^ (n * M + 1) * I,
      mul_nonneg (by positivity) (integral_nonneg fun _ =>
        Finset.prod_nonneg fun _ _ =>
          mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)),
      fun h => by
        have hM : ∀ i : Fin n, (s i).re + 2 < (M : ℝ) := fun i => by
          have h1 := Nat.lt_floor_add_one (max (s i).re 0)
          have h2 : (s i).re ≤ max (s i).re 0 := le_max_left _ _
          have h3 : Nat.floor (max (s i).re 0) + 3 ≤ M :=
            Finset.le_sup (f := fun j : Fin n => Nat.floor (max (s j).re 0) + 3) (Finset.mem_univ i)
          have h4 : ((Nat.floor (max (s i).re 0) + 3 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h3
          push_cast at h4; linarith
        have hprod : Integrable (fun x : EuclideanSpace ℂ (Fin n) =>
            ∏ i : Fin n, ‖(‖x i‖ : ℂ) ^ s i‖ * (1 + ‖x i‖) ^ (-(M : ℝ))) volume :=
          integrable_prod_euclid fun i => integrable_norm_rpow_div_one_add_1D (hs_re i) M (hM i)
        let C : ℝ := (2 : ℝ) ^ (n * M + 1) *
          (({(0, 0), (n * M, 0)} : Finset (ℕ × ℕ)).sup
            (schwartzSeminormFamily ℂ (EuclideanSpace ℂ (Fin n)) ℂ) h)
        have hC0 : 0 ≤ C := mul_nonneg (by positivity) (apply_nonneg _ h)
        refine (norm_integral_le_integral_norm _).trans ?_
        calc ∫ x : EuclideanSpace ℂ (Fin n),
              ‖(quadExpE (Matrix.diagonal a) x * ∏ i : Fin n, (‖x i‖ : ℂ) ^ s i) * h x‖
            ≤ ∫ x : EuclideanSpace ℂ (Fin n),
                C * ∏ i : Fin n, ‖(‖x i‖ : ℂ) ^ s i‖ * (1 + ‖x i‖) ^ (-(M : ℝ)) := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                (hprod.const_mul C) (Filter.Eventually.of_forall fun x => ?_)
              dsimp only
              rw [norm_mul, norm_mul, norm_quadExpE, one_mul, norm_prod]
              have hsch := norm_schwartz_le_seminorm_div h (n * M) x
              have hpow : (1 + ‖x‖) ^ (-((n * M : ℕ) : ℝ)) ≤
                  ∏ i : Fin n, (1 + ‖x i‖) ^ (-(M : ℝ)) := by
                have h1 : (1 + ‖x‖) ^ (-((n * M : ℕ) : ℝ)) =
                    ∏ _ : Fin n, (1 + ‖x‖) ^ (-(M : ℝ)) := by
                  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
                    ← Real.rpow_mul (by positivity)]
                  congr 1; push_cast; ring
                rw [h1]
                exact finset_prod_le_prod_real Finset.univ
                  (fun _ _ => Real.rpow_nonneg (by positivity) _) fun i _ =>
                    Real.rpow_le_rpow_of_nonpos (by positivity)
                      (add_le_add_right (PiLp.norm_apply_le x i) 1)
                      (neg_nonpos.mpr (Nat.cast_nonneg M))
              calc (∏ i : Fin n, ‖(‖x i‖ : ℂ) ^ s i‖) * ‖h x‖
                  ≤ (∏ i : Fin n, ‖(‖x i‖ : ℂ) ^ s i‖) *
                      (C * (1 + ‖x‖) ^ (-((n * M : ℕ) : ℝ))) :=
                    mul_le_mul_of_nonneg_left hsch (Finset.prod_nonneg fun _ _ => norm_nonneg _)
                _ ≤ (∏ i : Fin n, ‖(‖x i‖ : ℂ) ^ s i‖) *
                      (C * ∏ i : Fin n, (1 + ‖x i‖) ^ (-(M : ℝ))) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC0)
                      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
                _ = C * ∏ i : Fin n, ‖(‖x i‖ : ℂ) ^ s i‖ * (1 + ‖x i‖) ^ (-(M : ℝ)) := by
                    rw [Finset.prod_mul_distrib]; ring
          _ = (2 : ℝ) ^ (n * M + 1) * I *
                ({(0, 0), (n * M, 0)} : Finset (ℕ × ℕ)).sup
                  (schwartzSeminormFamily ℂ (EuclideanSpace ℂ (Fin n)) ℂ) h := by
              rw [integral_const_mul]; dsimp only [C, I]; ring⟩

theorem twistedQuadDistDiagPos_eq_integral {n : ℕ} (a s : Fin n → ℂ)
    (hs_re : ∀ i, -2 < (s i).re) (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    twistedQuadDistDiagPos a s hs_re h =
      ∫ x : EuclideanSpace ℂ (Fin n),
        (quadExpE (Matrix.diagonal a) x * ∏ i : Fin n, (‖x i‖ : ℂ) ^ s i) * h x := by rfl

theorem isRepresentedBy_twistedQuadDistDiagPos {n : ℕ} (a s : Fin n → ℂ)
    (hs_re : ∀ i, -2 < (s i).re) :
    IsRepresentedBy (twistedQuadDistDiagPos a s hs_re)
      (fun x => quadExpE (Matrix.diagonal a) x * ∏ i : Fin n, (‖x i‖ : ℂ) ^ s i) := by
  rw [isRepresentedBy_iff]
  refine ⟨?_, fun h => ⟨diagKernel_integrable_mul_schwartz a s hs_re h, rfl⟩⟩
  intro x₀
  refine ⟨Metric.ball x₀ 1, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one), ?_⟩
  let M : ℕ := Finset.univ.sup fun i : Fin n => Nat.floor (max (s i).re 0) + 3
  have hM : ∀ i : Fin n, (s i).re + 2 < (M : ℝ) := fun i => by
    have h1 := Nat.lt_floor_add_one (max (s i).re 0)
    have h2 : (s i).re ≤ max (s i).re 0 := le_max_left _ _
    have h3 : Nat.floor (max (s i).re 0) + 3 ≤ M :=
      Finset.le_sup (f := fun j : Fin n => Nat.floor (max (s j).re 0) + 3) (Finset.mem_univ i)
    have h4 : ((Nat.floor (max (s i).re 0) + 3 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h3
    push_cast at h4; linarith
  have hprod : Integrable (fun x : EuclideanSpace ℂ (Fin n) =>
      ∏ i : Fin n, ‖(‖x i‖ : ℂ) ^ s i‖ * (1 + ‖x i‖) ^ (-(M : ℝ))) volume :=
    integrable_prod_euclid fun i => integrable_norm_rpow_div_one_add_1D (hs_re i) M (hM i)
  let R : ℝ := 1 + ‖x₀‖
  refine ((hprod.const_mul ((1 + R) ^ (n * M))).integrableOn (s := Metric.ball x₀ 1)).mono'
    (diagKernel_measurable a s).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_)
  have hxR : ‖x‖ ≤ R := by
    have hlt : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have htri := norm_add_le (x - x₀) x₀; rw [sub_add_cancel] at htri; dsimp only [R]; linarith
  rw [norm_mul, norm_quadExpE, one_mul, norm_prod]
  have h1 : (1 : ℝ) ≤ (1 + R) ^ (n * M) * ∏ i : Fin n, (1 + ‖x i‖) ^ (-(M : ℝ)) := by
    have hle : ∏ i : Fin n, (1 + ‖x i‖) ^ M ≤ (1 + R) ^ (n * M) := by
      have h2 : ∏ i : Fin n, (1 + ‖x i‖) ^ M ≤ ∏ _ : Fin n, (1 + R) ^ M := by
        gcongr with i _
        exact (PiLp.norm_apply_le x i).trans hxR
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm] at h2
      exact h2
    have hinv : (∏ i : Fin n, (1 + ‖x i‖) ^ M) * (∏ i : Fin n, (1 + ‖x i‖) ^ (-(M : ℝ))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => by
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast, mul_inv_cancel₀ (by positivity)]
    have hpos : 0 < ∏ i : Fin n, (1 + ‖x i‖) ^ (-(M : ℝ)) :=
      Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (by positivity) _
    nlinarith
  calc ∏ i : Fin n, ‖(‖x i‖ : ℂ) ^ s i‖
      = (∏ i : Fin n, ‖(‖x i‖ : ℂ) ^ s i‖) * 1 := (mul_one _).symm
    _ ≤ (∏ i : Fin n, ‖(‖x i‖ : ℂ) ^ s i‖) *
          ((1 + R) ^ (n * M) * ∏ i : Fin n, (1 + ‖x i‖) ^ (-(M : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = (1 + R) ^ (n * M) *
          ∏ i : Fin n, ‖(‖x i‖ : ℂ) ^ s i‖ * (1 + ‖x i‖) ^ (-(M : ℝ)) := by
        rw [Finset.prod_mul_distrib]; ring

/-! ### Slicing and partial Fourier transform for the induction step -/

private noncomputable def euclidSuccInr (n : ℕ) :
    EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin (n + 1)) :=
  (euclidSuccCLE n).toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ ℂ (EuclideanSpace ℂ (Fin n)))

private noncomputable def euclidSuccInl (n : ℕ) :
    ℂ →L[ℝ] EuclideanSpace ℂ (Fin (n + 1)) :=
  (euclidSuccCLE n).toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ ℂ (EuclideanSpace ℂ (Fin n)))

private lemma norm_euclidSuccInr_le (n : ℕ) : ‖euclidSuccInr n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y' => by
    rw [one_mul]
    have hsq := euclidSuccCLE_norm_sq n 0 y'
    change ‖euclidSuccCLE n (0, y')‖ ≤ ‖y'‖
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hsq
    nlinarith [norm_nonneg (euclidSuccCLE n (0, y')), norm_nonneg y']

private lemma norm_euclidSuccInl_le (n : ℕ) : ‖euclidSuccInl n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y₀ => by
    rw [one_mul]
    have hsq := euclidSuccCLE_norm_sq n y₀ 0
    change ‖euclidSuccCLE n (y₀, 0)‖ ≤ ‖y₀‖
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
    nlinarith [norm_nonneg (euclidSuccCLE n (y₀, 0)), norm_nonneg y₀]

private noncomputable def sliceSchwartz {n : ℕ} (h : 𝓢(EuclideanSpace ℂ (Fin (n + 1)), ℂ))
    (y₀ : ℂ) : 𝓢(EuclideanSpace ℂ (Fin n), ℂ) where
  toFun y' := h (euclidSuccCLE n (y₀, y'))
  smooth' := h.smooth'.comp ((euclidSuccCLE n).contDiff.comp (contDiff_const.prodMk contDiff_id))
  decay' k m := by
    let z₀ : EuclideanSpace ℂ (Fin (n + 1)) := euclidSuccCLE n (y₀, 0)
    have hcomp : (fun y' : EuclideanSpace ℂ (Fin n) => h (euclidSuccCLE n (y₀, y'))) =
        (fun w => h (w + z₀)) ∘ euclidSuccInr n := funext fun y' => by
      congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp [euclidSuccInr, z₀, euclidSuccCLE_apply]
    have htr : ContDiff ℝ ∞ (fun w : EuclideanSpace ℂ (Fin (n + 1)) => h (w + z₀)) :=
      h.smooth'.comp (contDiff_id.add contDiff_const)
    obtain ⟨C, hC⟩ := h.decay' k m
    refine ⟨max C 0, fun y' => ?_⟩
    rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right (euclidSuccInr n) htr y' (by simp),
      iteratedFDeriv_comp_add_right]
    have hpt : euclidSuccInr n y' + z₀ = euclidSuccCLE n (y₀, y') := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp [euclidSuccInr, z₀, euclidSuccCLE_apply]
    rw [hpt]
    have h1 : ‖(iteratedFDeriv ℝ m h (euclidSuccCLE n (y₀, y'))).compContinuousLinearMap
          (fun _ => euclidSuccInr n)‖ ≤
        ‖iteratedFDeriv ℝ m h (euclidSuccCLE n (y₀, y'))‖ := by
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hp : ∏ _ : Fin m, ‖euclidSuccInr n‖ ≤ 1 := by
        simpa using pow_le_one₀ (norm_nonneg _) (norm_euclidSuccInr_le n)
      simpa using mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (euclidSuccCLE_norm_snd_le n y₀ y') k) h1
      (norm_nonneg _) (by positivity)).trans
        ((hC (euclidSuccCLE n (y₀, y'))).trans (le_max_left _ _))

private lemma sliceSchwartz_seminorm_bound {n : ℕ} (h : 𝓢(EuclideanSpace ℂ (Fin (n + 1)), ℂ))
    (N₀ p q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y₀ : ℂ,
      (1 + ‖y₀‖) ^ N₀ * SchwartzMap.seminorm ℂ p q (sliceSchwartz h y₀) ≤ C := by
  let S : Finset (ℕ × ℕ) := {(0, q), (N₀ + p, q)}
  let C : ℝ := (2 : ℝ) ^ (N₀ + p + 1) * S.sup (schwartzSeminormFamily ℂ _ ℂ) h
  refine ⟨C, mul_nonneg (by positivity) (apply_nonneg _ h), fun y₀ => ?_⟩
  rw [mul_comm, ← le_div_iff₀ (by positivity : (0 : ℝ) < (1 + ‖y₀‖) ^ N₀)]
  refine SchwartzMap.seminorm_le_bound ℂ p q (sliceSchwartz h y₀) (by positivity) fun y' => ?_
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (1 + ‖y₀‖) ^ N₀)]
  let z₀ : EuclideanSpace ℂ (Fin (n + 1)) := euclidSuccCLE n (y₀, 0)
  have hcomp : (sliceSchwartz h y₀ : EuclideanSpace ℂ (Fin n) → ℂ) =
      (fun w => h (w + z₀)) ∘ euclidSuccInr n := funext fun y' => by
    change h (euclidSuccCLE n (y₀, y')) = h (euclidSuccInr n y' + z₀)
    congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp [euclidSuccInr, z₀, euclidSuccCLE_apply]
  have hpt : euclidSuccInr n y' + z₀ = euclidSuccCLE n (y₀, y') := by
    ext i; refine Fin.cases ?_ ?_ i <;> simp [euclidSuccInr, z₀, euclidSuccCLE_apply]
  have htr : ContDiff ℝ ∞ (fun w : EuclideanSpace ℂ (Fin (n + 1)) => h (w + z₀)) :=
    h.smooth'.comp (contDiff_id.add contDiff_const)
  have hder : ‖iteratedFDeriv ℝ q (sliceSchwartz h y₀) y'‖ ≤
      ‖iteratedFDeriv ℝ q h (euclidSuccCLE n (y₀, y'))‖ := by
    rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right (euclidSuccInr n) htr y' (by simp),
      iteratedFDeriv_comp_add_right, hpt]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hp : ∏ _ : Fin q, ‖euclidSuccInr n‖ ≤ 1 := by
      simpa using pow_le_one₀ (norm_nonneg _) (norm_euclidSuccInr_le n)
    simpa using mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  set w := euclidSuccCLE n (y₀, y')
  have hnw0 : ‖y₀‖ ≤ ‖w‖ := euclidSuccCLE_norm_fst_le n y₀ y'
  have hnw' : ‖y'‖ ≤ ‖w‖ := euclidSuccCLE_norm_snd_le n y₀ y'
  have hpow : ‖y'‖ ^ p * (1 + ‖y₀‖) ^ N₀ ≤ (1 + ‖w‖) ^ (N₀ + p) := by
    rw [pow_add, mul_comm]
    exact mul_le_mul
      (pow_le_pow_left₀ (by positivity) (add_le_add_right hnw0 1) N₀)
      (pow_le_pow_left₀ (norm_nonneg _) (hnw'.trans (by linarith)) p)
      (by positivity) (by positivity)
  have hpow2 := one_add_pow_le_two_pow ‖w‖ (norm_nonneg w) (N₀ + p)
  have h0 : ‖iteratedFDeriv ℝ q h w‖ ≤ S.sup (schwartzSeminormFamily ℂ _ ℂ) h := by
    have hle := SchwartzMap.le_seminorm ℂ 0 q h w; rw [pow_zero, one_mul] at hle
    exact hle.trans (Seminorm.le_def.mp
      (Finset.le_sup (f := schwartzSeminormFamily ℂ _ ℂ) (by simp [S] : (0, q) ∈ S)) h)
  have hK : ‖w‖ ^ (N₀ + p) * ‖iteratedFDeriv ℝ q h w‖ ≤
      S.sup (schwartzSeminormFamily ℂ _ ℂ) h := by
    have hle := SchwartzMap.le_seminorm ℂ (N₀ + p) q h w
    exact hle.trans (Seminorm.le_def.mp
      (Finset.le_sup (f := schwartzSeminormFamily ℂ _ ℂ) (by simp [S] : (N₀ + p, q) ∈ S)) h)
  calc ‖y'‖ ^ p * ‖iteratedFDeriv ℝ q (sliceSchwartz h y₀) y'‖ * (1 + ‖y₀‖) ^ N₀
      = (‖y'‖ ^ p * (1 + ‖y₀‖) ^ N₀) * ‖iteratedFDeriv ℝ q (sliceSchwartz h y₀) y'‖ := by ring
    _ ≤ (1 + ‖w‖) ^ (N₀ + p) * ‖iteratedFDeriv ℝ q h w‖ :=
        mul_le_mul hpow hder (norm_nonneg _) (by positivity)
    _ ≤ (2 : ℝ) ^ (N₀ + p) * (1 + ‖w‖ ^ (N₀ + p)) * ‖iteratedFDeriv ℝ q h w‖ :=
        mul_le_mul_of_nonneg_right hpow2 (norm_nonneg _)
    _ = (2 : ℝ) ^ (N₀ + p) * (‖iteratedFDeriv ℝ q h w‖ +
          ‖w‖ ^ (N₀ + p) * ‖iteratedFDeriv ℝ q h w‖) := by ring
    _ ≤ (2 : ℝ) ^ (N₀ + p) * (2 * S.sup (schwartzSeminormFamily ℂ _ ℂ) h) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = C := by dsimp only [C]; ring

private lemma partialFourier_joint_decay {n : ℕ} (h : 𝓢(EuclideanSpace ℂ (Fin (n + 1)), ℂ))
    (N₀ N' : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y₀ : ℂ) (x' : EuclideanSpace ℂ (Fin n)),
      (1 + ‖y₀‖) ^ N₀ * (1 + ‖x'‖) ^ N' *
        ‖complexBilinFourierSchwartz n (sliceSchwartz h y₀) x'‖ ≤ C := by
  let q0 : Seminorm ℂ 𝓢(EuclideanSpace ℂ (Fin n), ℂ) :=
    (schwartzSeminormFamily ℂ (EuclideanSpace ℂ (Fin n)) ℂ (0, 0)).comp
      (complexBilinFourierSchwartz n).toLinearMap
  let qN : Seminorm ℂ 𝓢(EuclideanSpace ℂ (Fin n), ℂ) :=
    (schwartzSeminormFamily ℂ (EuclideanSpace ℂ (Fin n)) ℂ (N', 0)).comp
      (complexBilinFourierSchwartz n).toLinearMap
  have hq0_cont : Continuous q0 :=
    ((schwartz_withSeminorms ℂ (EuclideanSpace ℂ (Fin n)) ℂ).continuous_seminorm (0, 0)).comp
      (complexBilinFourierSchwartz n).continuous
  have hqN_cont : Continuous qN :=
    ((schwartz_withSeminorms ℂ (EuclideanSpace ℂ (Fin n)) ℂ).continuous_seminorm (N', 0)).comp
      (complexBilinFourierSchwartz n).continuous
  obtain ⟨S0, C0, _, hC0⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (EuclideanSpace ℂ (Fin n)) ℂ) q0 hq0_cont
  obtain ⟨SN, CN, _, hCN⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (EuclideanSpace ℂ (Fin n)) ℂ) qN hqN_cont
  let S : Finset (ℕ × ℕ) := S0 ∪ SN
  choose B hB0 hB using fun pq : ℕ × ℕ => sliceSchwartz_seminorm_bound h N₀ pq.1 pq.2
  let M : ℝ := ∑ pq ∈ S, B pq
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun pq _ => hB0 pq
  refine ⟨(2 : ℝ) ^ N' * ((C0 : ℝ) + (CN : ℝ)) * M, by positivity, fun y₀ x' => ?_⟩
  have hsup_le : (1 + ‖y₀‖) ^ N₀ *
      S.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℂ (Fin n)) ℂ) (sliceSchwartz h y₀) ≤ M := by
    have hsup : S.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℂ (Fin n)) ℂ)
        (sliceSchwartz h y₀) ≤ ∑ pq ∈ S,
          schwartzSeminormFamily ℂ (EuclideanSpace ℂ (Fin n)) ℂ pq (sliceSchwartz h y₀) := by
      have h1 := Seminorm.finset_sup_le_sum
        (schwartzSeminormFamily ℂ (EuclideanSpace ℂ (Fin n)) ℂ) S (sliceSchwartz h y₀)
      have hsum : ∀ T : Finset (ℕ × ℕ),
          (∑ pq ∈ T, schwartzSeminormFamily ℂ (EuclideanSpace ℂ (Fin n)) ℂ pq)
            (sliceSchwartz h y₀) =
          ∑ pq ∈ T, schwartzSeminormFamily ℂ (EuclideanSpace ℂ (Fin n)) ℂ pq
            (sliceSchwartz h y₀) := fun T => by
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
      exact h1.trans_eq (hsum S)
    refine (mul_le_mul_of_nonneg_left hsup (by positivity)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun pq _ => hB pq y₀
  have hf0 : ‖complexBilinFourierSchwartz n (sliceSchwartz h y₀) x'‖ ≤
      (C0 : ℝ) * S.sup (schwartzSeminormFamily ℂ _ ℂ) (sliceSchwartz h y₀) := by
    have h1 := SchwartzMap.norm_le_seminorm ℂ
      (complexBilinFourierSchwartz n (sliceSchwartz h y₀)) x'
    have h2 : q0 (sliceSchwartz h y₀) ≤
        (C0 : ℝ) * S0.sup (schwartzSeminormFamily ℂ _ ℂ) (sliceSchwartz h y₀) :=
      Seminorm.le_def.mp hC0 (sliceSchwartz h y₀)
    have h3 : S0.sup (schwartzSeminormFamily ℂ _ ℂ) (sliceSchwartz h y₀) ≤
        S.sup (schwartzSeminormFamily ℂ _ ℂ) (sliceSchwartz h y₀) :=
      Seminorm.le_def.mp (Finset.sup_mono Finset.subset_union_left) _
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 C0.coe_nonneg))
  have hfN : ‖x'‖ ^ N' * ‖complexBilinFourierSchwartz n (sliceSchwartz h y₀) x'‖ ≤
      (CN : ℝ) * S.sup (schwartzSeminormFamily ℂ _ ℂ) (sliceSchwartz h y₀) := by
    have h1 := SchwartzMap.le_seminorm ℂ N' 0
      (complexBilinFourierSchwartz n (sliceSchwartz h y₀)) x'
    rw [norm_iteratedFDeriv_zero] at h1
    have h2 : qN (sliceSchwartz h y₀) ≤
        (CN : ℝ) * SN.sup (schwartzSeminormFamily ℂ _ ℂ) (sliceSchwartz h y₀) :=
      Seminorm.le_def.mp hCN (sliceSchwartz h y₀)
    have h3 : SN.sup (schwartzSeminormFamily ℂ _ ℂ) (sliceSchwartz h y₀) ≤
        S.sup (schwartzSeminormFamily ℂ _ ℂ) (sliceSchwartz h y₀) :=
      Seminorm.le_def.mp (Finset.sup_mono Finset.subset_union_right) _
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 CN.coe_nonneg))
  have hpow := one_add_pow_le_two_pow ‖x'‖ (norm_nonneg x') N'
  have hcomb : (1 + ‖x'‖) ^ N' * ‖complexBilinFourierSchwartz n (sliceSchwartz h y₀) x'‖ ≤
      (2 : ℝ) ^ N' * ((C0 : ℝ) + (CN : ℝ)) *
        S.sup (schwartzSeminormFamily ℂ _ ℂ) (sliceSchwartz h y₀) := by
    have h1 := mul_le_mul_of_nonneg_right hpow
      (norm_nonneg (complexBilinFourierSchwartz n (sliceSchwartz h y₀) x'))
    rw [mul_assoc, add_mul, one_mul] at h1
    have h2 : ‖complexBilinFourierSchwartz n (sliceSchwartz h y₀) x'‖ +
        ‖x'‖ ^ N' * ‖complexBilinFourierSchwartz n (sliceSchwartz h y₀) x'‖ ≤
        ((C0 : ℝ) + (CN : ℝ)) * S.sup (schwartzSeminormFamily ℂ _ ℂ) (sliceSchwartz h y₀) := by
      linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
  calc (1 + ‖y₀‖) ^ N₀ * (1 + ‖x'‖) ^ N' *
        ‖complexBilinFourierSchwartz n (sliceSchwartz h y₀) x'‖
      = (1 + ‖y₀‖) ^ N₀ * ((1 + ‖x'‖) ^ N' *
          ‖complexBilinFourierSchwartz n (sliceSchwartz h y₀) x'‖) := by ring
    _ ≤ (1 + ‖y₀‖) ^ N₀ * ((2 : ℝ) ^ N' * ((C0 : ℝ) + (CN : ℝ)) *
          S.sup (schwartzSeminormFamily ℂ _ ℂ) (sliceSchwartz h y₀)) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = (2 : ℝ) ^ N' * ((C0 : ℝ) + (CN : ℝ)) * ((1 + ‖y₀‖) ^ N₀ *
          S.sup (schwartzSeminormFamily ℂ _ ℂ) (sliceSchwartz h y₀)) := by ring
    _ ≤ (2 : ℝ) ^ N' * ((C0 : ℝ) + (CN : ℝ)) * M :=
        mul_le_mul_of_nonneg_left hsup_le (by positivity)

private noncomputable def partialFourierSchwartz {n : ℕ}
    (h : 𝓢(EuclideanSpace ℂ (Fin (n + 1)), ℂ)) (x' : EuclideanSpace ℂ (Fin n)) : 𝓢(ℂ, ℂ) := by
  let ker : EuclideanSpace ℂ (Fin n) → ℂ := fun y' =>
    Complex.exp (2 * (∑ i : Fin n, y' i * x' i) -
      2 * starRingEnd ℂ (∑ i : Fin n, y' i * x' i))
  have hker_norm : ∀ y', ‖ker y'‖ = 1 := fun y' => by
    have hre : (2 * (∑ i : Fin n, y' i * x' i) -
        2 * starRingEnd ℂ (∑ i : Fin n, y' i * x' i)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hfn_eq : ∀ y₀ : ℂ, complexBilinFourierSchwartz n (sliceSchwartz h y₀) x' =
      ∫ u : EuclideanSpace ℝ (Fin (2 * n)),
        ker ((euclidRealEquiv n).symm u) *
          h (euclidSuccCLE n (y₀, (euclidRealEquiv n).symm u)) := fun y₀ => by
    rw [complexBilinFourierSchwartz_apply, complexBilinFourierFun_def]
    dsimp only
    simp_rw [← map_sum]
    have hmp : MeasurePreserving (euclidRealEquiv n).symm.toMeasurableEquiv volume volume :=
      (euclidRealEquiv n).symm.measurePreserving
    rw [← hmp.integral_comp' (g := fun y' => ker y' * sliceSchwartz h y₀ y')]
    rfl
  let F : ℂ → EuclideanSpace ℝ (Fin (2 * n)) → ℂ := fun y₀ u =>
    ker ((euclidRealEquiv n).symm u) *
      h (euclidSuccCLE n (y₀, (euclidRealEquiv n).symm u))
  have hF_smooth : ContDiff ℝ ∞ (Function.uncurry F) := by
    have hker_cd : ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin (2 * n)) =>
        ker ((euclidRealEquiv n).symm u)) := by
      have hsum_cd : ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin (2 * n)) =>
          ∑ i : Fin n, ((euclidRealEquiv n).symm u) i * x' i) :=
        ContDiff.sum fun i _ =>
          ((((EuclideanSpace.proj i).restrictScalars ℝ).comp
            (euclidRealEquiv n).symm.toContinuousLinearMap).contDiff).mul contDiff_const
      exact Complex.contDiff_exp.comp ((contDiff_const.mul hsum_cd).sub
        (contDiff_const.mul (Complex.conjCLE.contDiff.comp hsum_cd)))
    have harg_cd : ContDiff ℝ ∞ (fun p : ℂ × EuclideanSpace ℝ (Fin (2 * n)) =>
        euclidSuccCLE n (p.1, (euclidRealEquiv n).symm p.2)) :=
      (euclidSuccCLE n).contDiff.comp
        (contDiff_fst.prodMk ((euclidRealEquiv n).symm.contDiff.comp contDiff_snd))
    exact (hker_cd.comp contDiff_snd).mul (h.smooth'.comp harg_cd)
  have hF_deriv_le : ∀ (k m : ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (y₀ : ℂ) (u : EuclideanSpace ℝ (Fin (2 * n))),
        ‖y₀‖ ^ k * ‖iteratedFDeriv ℝ m (fun z => F z u) y₀‖ ≤
          C * (1 + ‖u‖) ^ (-(3 * (n : ℝ))) := fun k m => by
    let S : Finset (ℕ × ℕ) := {(0, m), (k + 3 * n, m)}
    let C : ℝ := (2 : ℝ) ^ (k + 3 * n + 1) * S.sup (schwartzSeminormFamily ℂ _ ℂ) h
    refine ⟨C, mul_nonneg (by positivity) (apply_nonneg _ h), fun y₀ u => ?_⟩
    set y' := (euclidRealEquiv n).symm u
    set w := euclidSuccCLE n (y₀, y')
    have hcomp : (fun z : ℂ => h (euclidSuccCLE n (z, y'))) =
        (fun v => h (v + euclidSuccCLE n (0, y'))) ∘ euclidSuccInl n := funext fun z => by
      congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp [euclidSuccInl, euclidSuccCLE_apply]
    have htr : ContDiff ℝ ∞ (fun v : EuclideanSpace ℂ (Fin (n + 1)) =>
        h (v + euclidSuccCLE n (0, y'))) :=
      h.smooth'.comp (contDiff_id.add contDiff_const)
    have hcd_m : ContDiffAt ℝ (m : WithTop ℕ∞)
        (fun z : ℂ => h (euclidSuccCLE n (z, y'))) y₀ := by
      rw [hcomp]
      exact (htr.comp (euclidSuccInl n).contDiff).contDiffAt.of_le (by simp)
    have hF_smul : (fun z => F z u) =
        ker y' • fun z => h (euclidSuccCLE n (z, y')) := rfl
    have hder : ‖iteratedFDeriv ℝ m (fun z => F z u) y₀‖ ≤ ‖iteratedFDeriv ℝ m h w‖ := by
      rw [hF_smul, iteratedFDeriv_const_smul_apply hcd_m, norm_smul, hker_norm, one_mul, hcomp,
        ContinuousLinearMap.iteratedFDeriv_comp_right (euclidSuccInl n) htr y₀ (by simp),
        iteratedFDeriv_comp_add_right]
      have hpt : euclidSuccInl n y₀ + euclidSuccCLE n (0, y') = w := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [euclidSuccInl, w, euclidSuccCLE_apply]
      rw [hpt]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hp : ∏ _ : Fin m, ‖euclidSuccInl n‖ ≤ 1 := by
        simpa using pow_le_one₀ (norm_nonneg _) (norm_euclidSuccInl_le n)
      simpa using mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    have hnw0 : ‖y₀‖ ≤ ‖w‖ := euclidSuccCLE_norm_fst_le n y₀ y'
    have hnwu : ‖u‖ ≤ ‖w‖ := by
      rw [← (euclidRealEquiv n).symm.norm_map u]; exact euclidSuccCLE_norm_snd_le n y₀ y'
    have hpow : ‖y₀‖ ^ k * (1 + ‖u‖) ^ (3 * n) ≤ (1 + ‖w‖) ^ (k + 3 * n) := by
      rw [pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hnw0.trans (by linarith)) k)
        (pow_le_pow_left₀ (by positivity) (add_le_add_right hnwu 1) (3 * n))
        (by positivity) (by positivity)
    have hpow2 := one_add_pow_le_two_pow ‖w‖ (norm_nonneg w) (k + 3 * n)
    have h0 : ‖iteratedFDeriv ℝ m h w‖ ≤ S.sup (schwartzSeminormFamily ℂ _ ℂ) h := by
      have hle := SchwartzMap.le_seminorm ℂ 0 m h w; rw [pow_zero, one_mul] at hle
      exact hle.trans (Seminorm.le_def.mp
        (Finset.le_sup (f := schwartzSeminormFamily ℂ _ ℂ) (by simp [S] : (0, m) ∈ S)) h)
    have hK : ‖w‖ ^ (k + 3 * n) * ‖iteratedFDeriv ℝ m h w‖ ≤
        S.sup (schwartzSeminormFamily ℂ _ ℂ) h := by
      have hle := SchwartzMap.le_seminorm ℂ (k + 3 * n) m h w
      exact hle.trans (Seminorm.le_def.mp
        (Finset.le_sup (f := schwartzSeminormFamily ℂ _ ℂ) (by simp [S] : (k + 3 * n, m) ∈ S)) h)
    have hpos : (0 : ℝ) < (1 + ‖u‖) ^ (3 * n) := by positivity
    rw [show -(3 * (n : ℝ)) = -((3 * n : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos]
    calc ‖y₀‖ ^ k * ‖iteratedFDeriv ℝ m (fun z => F z u) y₀‖ * (1 + ‖u‖) ^ (3 * n)
        = (‖y₀‖ ^ k * (1 + ‖u‖) ^ (3 * n)) * ‖iteratedFDeriv ℝ m (fun z => F z u) y₀‖ := by ring
      _ ≤ (1 + ‖w‖) ^ (k + 3 * n) * ‖iteratedFDeriv ℝ m h w‖ :=
          mul_le_mul hpow hder (norm_nonneg _) (by positivity)
      _ ≤ (2 : ℝ) ^ (k + 3 * n) * (1 + ‖w‖ ^ (k + 3 * n)) * ‖iteratedFDeriv ℝ m h w‖ :=
          mul_le_mul_of_nonneg_right hpow2 (norm_nonneg _)
      _ = (2 : ℝ) ^ (k + 3 * n) * (‖iteratedFDeriv ℝ m h w‖ +
            ‖w‖ ^ (k + 3 * n) * ‖iteratedFDeriv ℝ m h w‖) := by ring
      _ ≤ (2 : ℝ) ^ (k + 3 * n) * (2 * S.sup (schwartzSeminormFamily ℂ _ ℂ) h) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = C := by dsimp only [C]; ring
  have hint_u : Integrable (fun u : EuclideanSpace ℝ (Fin (2 * n)) =>
      (1 + ‖u‖) ^ (-(3 * (n : ℝ)))) volume := by
    have h1 := ((euclidRealEquiv n).symm.measurePreserving.integrable_comp_emb
      (euclidRealEquiv n).symm.toMeasurableEquiv.measurableEmbedding).mpr
        (integrable_one_add_norm_neg_pow_euclid n)
    exact h1.congr (Filter.Eventually.of_forall fun u => by
      change (1 + ‖(euclidRealEquiv n).symm u‖) ^ (-(3 * (n : ℝ))) = (1 + ‖u‖) ^ (-(3 * (n : ℝ)))
      rw [(euclidRealEquiv n).symm.norm_map])
  have hdiff_all : ∀ y₀ : ℂ, ContDiffAt ℝ ∞ (fun z => ∫ u, F z u) y₀ ∧
      ∀ m : ℕ, iteratedFDeriv ℝ m (fun z => ∫ u, F z u) y₀ =
        ∫ u, iteratedFDeriv ℝ m (fun z => F z u) y₀ := fun y₀ =>
    contDiffAt_integral_of_dominated_iteratedFDeriv isOpen_univ (Set.mem_univ y₀)
      hF_smooth.contDiffOn fun m => by
        obtain ⟨C, _, hC⟩ := hF_deriv_le 0 m
        refine ⟨Set.univ, Filter.univ_mem, fun u => C * (1 + ‖u‖) ^ (-(3 * (n : ℝ))),
          hint_u.const_mul C, fun z _ u => by simpa using hC z u⟩
  refine
    { toFun := fun y₀ => complexBilinFourierSchwartz n (sliceSchwartz h y₀) x'
      smooth' := by
        rw [show (fun y₀ => complexBilinFourierSchwartz n (sliceSchwartz h y₀) x') =
            fun y₀ => ∫ u, F y₀ u from funext hfn_eq]
        exact contDiff_iff_contDiffAt.mpr fun y₀ => (hdiff_all y₀).1
      decay' := fun k m => by
        obtain ⟨C, hC0, hC⟩ := hF_deriv_le k m
        refine ⟨C * ∫ u : EuclideanSpace ℝ (Fin (2 * n)), (1 + ‖u‖) ^ (-(3 * (n : ℝ))),
          fun y₀ => ?_⟩
        rw [show (fun z => complexBilinFourierSchwartz n (sliceSchwartz h z) x') =
            fun z => ∫ u, F z u from funext hfn_eq, (hdiff_all y₀).2 m]
        have h1 : ‖y₀‖ ^ k * ‖∫ u, iteratedFDeriv ℝ m (fun z => F z u) y₀‖ ≤
            ∫ u, ‖y₀‖ ^ k * ‖iteratedFDeriv ℝ m (fun z => F z u) y₀‖ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
        refine h1.trans ((integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ => by positivity)
          (hint_u.const_mul C) (Filter.Eventually.of_forall fun u => hC y₀ u)).trans_eq ?_)
        rw [integral_const_mul] }

private lemma partialFourierSchwartz_apply {n : ℕ}
    (h : 𝓢(EuclideanSpace ℂ (Fin (n + 1)), ℂ)) (x' : EuclideanSpace ℂ (Fin n)) (y₀ : ℂ) :
    partialFourierSchwartz h x' y₀ = complexBilinFourierSchwartz n (sliceSchwartz h y₀) x' := rfl

private lemma complexBilinFourierSchwartz_succ_eq {n : ℕ}
    (h : 𝓢(EuclideanSpace ℂ (Fin (n + 1)), ℂ)) (x₀ : ℂ) (x' : EuclideanSpace ℂ (Fin n)) :
    complexBilinFourierSchwartz (n + 1) h (euclidSuccCLE n (x₀, x')) =
      complexBilinFourierSchwartzC (partialFourierSchwartz h x') x₀ := by
  rw [complexBilinFourierSchwartz_apply, complexBilinFourierFun_def,
    complexBilinFourierSchwartzC_apply, complexBilinFourierFunC_def]
  dsimp only
  simp_rw [← map_sum]
  have hmp := euclidSuccMeasEquiv_symm_measurePreserving n
  rw [← hmp.integral_comp'
    (g := fun y => Complex.exp (2 * (∑ i : Fin (n + 1), y i * (euclidSuccCLE n (x₀, x')) i) -
      2 * starRingEnd ℂ (∑ i : Fin (n + 1), y i * (euclidSuccCLE n (x₀, x')) i)) * h y)]
  have hint_prod : Integrable (fun p : ℂ × EuclideanSpace ℂ (Fin n) =>
      Complex.exp (2 * (p.1 * x₀) - 2 * starRingEnd ℂ (p.1 * x₀)) *
        (Complex.exp (2 * (∑ i : Fin n, p.2 i * x' i) -
          2 * starRingEnd ℂ (∑ i : Fin n, p.2 i * x' i)) *
          h (euclidSuccCLE n p))) (volume.prod volume) := by
    have hcomp := (hmp.integrable_comp_emb
      (euclidSuccMeasEquiv n).symm.measurableEmbedding).mpr h.integrable.norm
    refine hcomp.mono' ?_ (Filter.Eventually.of_forall fun ⟨y₀, y'⟩ => ?_)
    · exact ((Complex.continuous_exp.comp
          ((continuous_const.mul (continuous_fst.mul continuous_const)).sub
            (continuous_const.mul (Complex.continuous_conj.comp
              (continuous_fst.mul continuous_const))))).aestronglyMeasurable).mul
        (((Complex.continuous_exp.comp
          ((continuous_const.mul (continuous_finset_sum_c _ fun i _ =>
              (((EuclideanSpace.proj i).continuous.comp continuous_snd).mul continuous_const))).sub
            (continuous_const.mul (Complex.continuous_conj.comp
              (continuous_finset_sum_c _ fun i _ =>
                (((EuclideanSpace.proj i).continuous.comp continuous_snd).mul continuous_const)))))
          ).aestronglyMeasurable).mul
          (h.continuous.comp (euclidSuccCLE n).continuous).aestronglyMeasurable)
    · rw [norm_mul, norm_mul]
      have hre1 : (2 * (y₀ * x₀) - 2 * starRingEnd ℂ (y₀ * x₀)).re = 0 := by simp
      have hre2 : (2 * (∑ i : Fin n, y' i * x' i) -
          2 * starRingEnd ℂ (∑ i : Fin n, y' i * x' i)).re = 0 := by simp
      rw [Complex.norm_exp, hre1, Real.exp_zero, one_mul,
        Complex.norm_exp, hre2, Real.exp_zero, one_mul]
      exact le_rfl
  have heq : (fun p : ℂ × EuclideanSpace ℂ (Fin n) =>
      Complex.exp (2 * (∑ i : Fin (n + 1), ((euclidSuccMeasEquiv n).symm p) i *
        (euclidSuccCLE n (x₀, x')) i) -
        2 * starRingEnd ℂ (∑ i : Fin (n + 1), ((euclidSuccMeasEquiv n).symm p) i *
          (euclidSuccCLE n (x₀, x')) i)) *
        h ((euclidSuccMeasEquiv n).symm p)) =
      fun p => Complex.exp (2 * (p.1 * x₀) - 2 * starRingEnd ℂ (p.1 * x₀)) *
        (Complex.exp (2 * (∑ i : Fin n, p.2 i * x' i) -
          2 * starRingEnd ℂ (∑ i : Fin n, p.2 i * x' i)) *
          h (euclidSuccCLE n p)) := funext fun ⟨y₀, y'⟩ => by
    rw [euclidSuccMeasEquiv_symm_eq, Fin.sum_univ_succ]
    simp only [euclidSuccCLE_apply, WithLp.ofLp_toLp, Fin.cons_zero, Fin.cons_succ,
      mul_add, map_add]
    rw [show 2 * (y₀ * x₀) + 2 * ∑ i : Fin n, y' i * x' i -
        (2 * (starRingEnd ℂ) (y₀ * x₀) + 2 * (starRingEnd ℂ) (∑ i : Fin n, y' i * x' i)) =
      (2 * (y₀ * x₀) - 2 * (starRingEnd ℂ) (y₀ * x₀)) +
        (2 * ∑ i : Fin n, y' i * x' i - 2 * (starRingEnd ℂ) (∑ i : Fin n, y' i * x' i)) by ring,
      Complex.exp_add, mul_assoc]
  rw [heq, integral_prod _ hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y₀ => ?_)
  dsimp only
  rw [integral_const_mul, partialFourierSchwartz_apply, complexBilinFourierSchwartz_apply,
    complexBilinFourierFun_def]
  dsimp only
  simp_rw [← map_sum]
  rfl

/-- Proposition B.8 for invertible diagonal `A = Matrix.diagonal a` in the locally-integrable
region `∀ i, -2 < (s i).re`: the complex-bilinear Fourier transform of
`twistedQuadDistDiagPos a s hs_re` is represented by the smooth product kernel
`twistedKernelRepDiag a s`. -/
theorem propB8_fourier_diag_pos {n : ℕ} {a s : Fin n → ℂ} (ha : ∀ i, a i ≠ 0)
    (hs_re : ∀ i, -2 < (s i).re) (hs : ∀ i, ∀ k : ℤ, s i ≠ 2 * (k : ℂ)) :
    IsRepresentedBy (complexBilinFourierDist n (twistedQuadDistDiagPos a s hs_re))
      (twistedKernelRepDiag a s) := by
  induction n with
  | zero =>
    rw [isRepresentedBy_iff]
    refine ⟨(propB8_smooth_y_diag ha hs).continuous.locallyIntegrable, fun h => ?_⟩
    have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℂ (Fin 0))) :=
      ⟨by rw [euclidZero_volume_univ]; exact ENNReal.one_lt_top⟩
    refine ⟨((propB8_smooth_y_diag ha hs).continuous.mul
        h.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _), ?_⟩
    rw [complexBilinFourierDist_apply, twistedQuadDistDiagPos_eq_integral,
      integral_euclidZero, integral_euclidZero, complexBilinFourierSchwartz_apply,
      complexBilinFourierFun_def]
    dsimp only
    rw [integral_euclidZero]
    simp [quadExpE_apply, twistedKernelRepDiag_def]
  | succ n ih =>
    let a' : Fin n → ℂ := fun i => a i.succ
    let s' : Fin n → ℂ := fun i => s i.succ
    have ha' : ∀ i, a' i ≠ 0 := fun i => ha i.succ
    have hs'_re : ∀ i, -2 < (s' i).re := fun i => hs_re i.succ
    have hs' : ∀ i, ∀ k : ℤ, s' i ≠ 2 * (k : ℂ) := fun i => hs i.succ
    have hrep_ih := ih ha' hs'_re hs'
    obtain ⟨Cdiag, Ndiag, hCdiag0, hCdiag⟩ := propB8_polyGrowth_diag ha hs
    obtain ⟨C0, N0, hC0, hB0⟩ := propB8_polyGrowth_1D (ha 0) (hs 0)
    rw [isRepresentedBy_iff]
    refine ⟨(propB8_smooth_y_diag ha hs).continuous.locallyIntegrable, fun h => ?_⟩
    have hdiag_int : Integrable (fun y : EuclideanSpace ℂ (Fin (n + 1)) =>
        twistedKernelRepDiag a s y * h y) volume := by
      let K : ℕ := Ndiag + 3 * (n + 1)
      let Csch : ℝ := (2 : ℝ) ^ (K + 1) *
        (({(0, 0), (K, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ _ ℂ) h)
      refine ((integrable_one_add_norm_neg_pow_euclid (n + 1)).const_mul (Cdiag * Csch)).mono'
        (((propB8_smooth_y_diag ha hs).continuous.mul h.continuous).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_mul]
      have h1 := hCdiag y
      have h2 := norm_schwartz_le_seminorm_div h K y
      have hpow : (1 + ‖y‖) ^ Ndiag * (1 + ‖y‖) ^ (-(K : ℝ)) =
          (1 + ‖y‖) ^ (-(3 * ((n + 1 : ℕ) : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
        congr 1; dsimp only [K]; push_cast; ring
      exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by
        rw [show Cdiag * (1 + ‖y‖) ^ Ndiag * (Csch * (1 + ‖y‖) ^ (-(K : ℝ))) =
          Cdiag * Csch * ((1 + ‖y‖) ^ Ndiag * (1 + ‖y‖) ^ (-(K : ℝ))) by ring, hpow])
    refine ⟨hdiag_int, ?_⟩
    rw [complexBilinFourierDist_apply, twistedQuadDistDiagPos_eq_integral]
    let K₀ : ℂ → ℂ := fun x₀ => quadExpEC (a 0) x₀ * (‖x₀‖ : ℂ) ^ s 0
    let K' : EuclideanSpace ℂ (Fin n) → ℂ := fun x' =>
      quadExpE (Matrix.diagonal a') x' * ∏ i : Fin n, (‖x' i‖ : ℂ) ^ s' i
    have hsplit_lhs : ∀ p : ℂ × EuclideanSpace ℂ (Fin n),
        (quadExpE (Matrix.diagonal a) ((euclidSuccMeasEquiv n).symm p) *
          ∏ i : Fin (n + 1), (‖((euclidSuccMeasEquiv n).symm p) i‖ : ℂ) ^ s i) *
          complexBilinFourierSchwartz (n + 1) h ((euclidSuccMeasEquiv n).symm p) =
        K' p.2 * (K₀ p.1 * complexBilinFourierSchwartzC (partialFourierSchwartz h p.2) p.1) :=
      fun ⟨x₀, x'⟩ => by
        rw [euclidSuccMeasEquiv_symm_eq, quadExpE_diagonal, Fin.prod_univ_succ, Fin.prod_univ_succ,
          complexBilinFourierSchwartz_succ_eq]
        simp only [euclidSuccCLE_apply, WithLp.ofLp_toLp, Fin.cons_zero, Fin.cons_succ]
        dsimp only [K₀, K', a', s']
        rw [quadExpE_diagonal]; ring
    have hint_lhs : Integrable (fun p : ℂ × EuclideanSpace ℂ (Fin n) =>
        K' p.2 * (K₀ p.1 * complexBilinFourierSchwartzC (partialFourierSchwartz h p.2) p.1))
        (volume.prod volume) := by
      have h1 := ((euclidSuccMeasEquiv_symm_measurePreserving n).integrable_comp_emb
        (euclidSuccMeasEquiv n).symm.measurableEmbedding).mpr
          (diagKernel_integrable_mul_schwartz a s hs_re (complexBilinFourierSchwartz (n + 1) h))
      exact h1.congr (Filter.Eventually.of_forall fun p => hsplit_lhs p)
    have hstep1 : (∫ x : EuclideanSpace ℂ (Fin (n + 1)),
        (quadExpE (Matrix.diagonal a) x * ∏ i : Fin (n + 1), (‖x i‖ : ℂ) ^ s i) *
          complexBilinFourierSchwartz (n + 1) h x) =
        ∫ x' : EuclideanSpace ℂ (Fin n), K' x' *
          ∫ y₀ : ℂ, twistedKernelRep1D (a 0) (s 0) y₀ * partialFourierSchwartz h x' y₀ := by
      have hmp := euclidSuccMeasEquiv_symm_measurePreserving n
      rw [← hmp.integral_comp'
        (g := fun x => (quadExpE (Matrix.diagonal a) x * ∏ i : Fin (n + 1), (‖x i‖ : ℂ) ^ s i) *
          complexBilinFourierSchwartz (n + 1) h x)]
      have heq_f : (fun p : ℂ × EuclideanSpace ℂ (Fin n) =>
          (quadExpE (Matrix.diagonal a) ((euclidSuccMeasEquiv n).symm p) *
            ∏ i : Fin (n + 1), (‖((euclidSuccMeasEquiv n).symm p) i‖ : ℂ) ^ s i) *
            complexBilinFourierSchwartz (n + 1) h ((euclidSuccMeasEquiv n).symm p)) =
          fun p => K' p.2 *
            (K₀ p.1 * complexBilinFourierSchwartzC (partialFourierSchwartz h p.2) p.1) :=
        funext hsplit_lhs
      rw [heq_f, integral_prod_symm _ hint_lhs]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x' => ?_)
      dsimp only
      rw [integral_const_mul]
      congr 1
      have h1d := (propB8_fourier_1D (ha 0) (hs 0)).apply_eq (partialFourierSchwartz h x')
      rw [complexBilinFourierDistC_apply, twistedQuadDistC_eq_integral (a 0) (hs_re 0)] at h1d
      exact h1d
    let M' : ℕ := Finset.univ.sup fun i : Fin n => Nat.floor (max (s' i).re 0) + 3
    have hM' : ∀ i : Fin n, (s' i).re + 2 < (M' : ℝ) := fun i => by
      have h1 := Nat.lt_floor_add_one (max (s' i).re 0)
      have h2 : (s' i).re ≤ max (s' i).re 0 := le_max_left _ _
      have h3 : Nat.floor (max (s' i).re 0) + 3 ≤ M' :=
        Finset.le_sup (f := fun j : Fin n => Nat.floor (max (s' j).re 0) + 3) (Finset.mem_univ i)
      have h4 : ((Nat.floor (max (s' i).re 0) + 3 : ℕ) : ℝ) ≤ (M' : ℝ) := by exact_mod_cast h3
      push_cast at h4; linarith
    obtain ⟨Cdec, hCdec0, hCdec⟩ := partialFourier_joint_decay h (N0 + 3) (n * M')
    have hswap_int : Integrable (fun p : EuclideanSpace ℂ (Fin n) × ℂ =>
        K' p.1 * (twistedKernelRep1D (a 0) (s 0) p.2 *
          complexBilinFourierSchwartz n (sliceSchwartz h p.2) p.1)) (volume.prod volume) := by
      have hx'_int : Integrable (fun x' : EuclideanSpace ℂ (Fin n) =>
          ∏ i : Fin n, ‖(‖x' i‖ : ℂ) ^ s' i‖ * (1 + ‖x' i‖) ^ (-(M' : ℝ))) volume :=
        integrable_prod_euclid fun i => integrable_norm_rpow_div_one_add_1D (hs'_re i) M' (hM' i)
      have hdom := (hx'_int.mul_prod integrable_one_add_norm_neg_pow_1D).const_mul (C0 * Cdec)
      have hmeas_pf : AEStronglyMeasurable
          (fun p : EuclideanSpace ℂ (Fin n) × ℂ =>
            complexBilinFourierSchwartz n (sliceSchwartz h p.2) p.1) (volume.prod volume) := by
        have hcont_pf : Continuous (fun p : EuclideanSpace ℂ (Fin n) × ℂ =>
            complexBilinFourierSchwartz n (sliceSchwartz h p.2) p.1) := by
          have heq_int : (fun p : EuclideanSpace ℂ (Fin n) × ℂ =>
              complexBilinFourierSchwartz n (sliceSchwartz h p.2) p.1) =
              fun p => ∫ y' : EuclideanSpace ℂ (Fin n),
                Complex.exp (2 * (∑ i : Fin n, y' i * p.1 i) -
                  2 * starRingEnd ℂ (∑ i : Fin n, y' i * p.1 i)) *
                  h (euclidSuccCLE n (p.2, y')) := funext fun ⟨x', y₀⟩ => by
            rw [complexBilinFourierSchwartz_apply, complexBilinFourierFun_def]
            dsimp only
            simp_rw [← map_sum]
            rfl
          rw [heq_int]
          let S : Finset (ℕ × ℕ) := {(0, 0), (3 * n, 0)}
          let Cbd : ℝ := (2 : ℝ) ^ (3 * n + 1) * S.sup (schwartzSeminormFamily ℂ _ ℂ) h
          refine continuous_of_dominated
            (bound := fun y' : EuclideanSpace ℂ (Fin n) => Cbd * (1 + ‖y'‖) ^ (-(3 * (n : ℝ))))
            (fun p => ((Complex.continuous_exp.comp
              ((continuous_const.mul (continuous_finset_sum_c _ fun i _ =>
                  ((EuclideanSpace.proj i).continuous.mul continuous_const))).sub
                (continuous_const.mul (Complex.continuous_conj.comp
                  (continuous_finset_sum_c _ fun i _ =>
                    ((EuclideanSpace.proj i).continuous.mul continuous_const)))))).mul
              (h.continuous.comp ((euclidSuccCLE n).continuous.comp
                (continuous_const.prodMk continuous_id)))).aestronglyMeasurable)
            (fun ⟨x', y₀⟩ => Filter.Eventually.of_forall fun y' => by
              rw [norm_mul]
              have hre : (2 * (∑ i : Fin n, y' i * x' i) -
                  2 * starRingEnd ℂ (∑ i : Fin n, y' i * x' i)).re = 0 := by simp
              rw [Complex.norm_exp, hre, Real.exp_zero, one_mul]
              have hsch := norm_schwartz_le_seminorm_div h (3 * n) (euclidSuccCLE n (y₀, y'))
              refine hsch.trans (mul_le_mul_of_nonneg_left ?_
                (mul_nonneg (by positivity) (apply_nonneg _ h)))
              rw [show -(3 * (n : ℝ)) = -((3 * n : ℕ) : ℝ) by push_cast; ring]
              exact Real.rpow_le_rpow_of_nonpos (by positivity)
                (add_le_add_right (euclidSuccCLE_norm_snd_le n y₀ y') 1)
                (neg_nonpos.mpr (Nat.cast_nonneg (3 * n))))
            ((integrable_one_add_norm_neg_pow_euclid n).const_mul Cbd)
            (Filter.Eventually.of_forall fun y' =>
              (Complex.continuous_exp.comp
                ((continuous_const.mul (continuous_finset_sum_c _ fun i _ =>
                    (continuous_const.mul
                      ((EuclideanSpace.proj i).continuous.comp continuous_fst)))).sub
                  (continuous_const.mul (Complex.continuous_conj.comp
                    (continuous_finset_sum_c _ fun i _ =>
                      (continuous_const.mul
                        ((EuclideanSpace.proj i).continuous.comp continuous_fst))))))).mul
                (h.continuous.comp ((euclidSuccCLE n).continuous.comp
                  (continuous_snd.prodMk continuous_const))))
        exact hcont_pf.aestronglyMeasurable
      refine hdom.mono'
        (((diagKernel_measurable a' s').aestronglyMeasurable.comp_fst).mul
          (((propB8_smooth_y_1D (ha 0) (hs 0)).continuous.comp continuous_snd
            |>.aestronglyMeasurable).mul hmeas_pf))
        (Filter.Eventually.of_forall fun ⟨x', y₀⟩ => ?_)
      dsimp only
      have hK'_norm : ‖K' x'‖ = ∏ i : Fin n, ‖(‖x' i‖ : ℂ) ^ s' i‖ := by
        dsimp only [K']; rw [norm_mul, norm_quadExpE, one_mul, norm_prod]
      rw [norm_mul, hK'_norm, norm_mul]
      have hdec : ‖complexBilinFourierSchwartz n (sliceSchwartz h y₀) x'‖ ≤
          Cdec * (1 + ‖y₀‖) ^ (-((N0 + 3 : ℕ) : ℝ)) * (1 + ‖x'‖) ^ (-((n * M' : ℕ) : ℝ)) := by
        have hpos1 : (0 : ℝ) < (1 + ‖y₀‖) ^ (N0 + 3) := by positivity
        have hpos2 : (0 : ℝ) < (1 + ‖x'‖) ^ (n * M') := by positivity
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast,
          Real.rpow_neg (by positivity), Real.rpow_natCast, mul_assoc, ← mul_inv,
          ← div_eq_mul_inv, le_div_iff₀ (mul_pos hpos1 hpos2), mul_comm]
        exact hCdec y₀ x'
      have hpow_x : (1 + ‖x'‖) ^ (-((n * M' : ℕ) : ℝ)) ≤
          ∏ i : Fin n, (1 + ‖x' i‖) ^ (-(M' : ℝ)) := by
        have h1 : (1 + ‖x'‖) ^ (-((n * M' : ℕ) : ℝ)) =
            ∏ _ : Fin n, (1 + ‖x'‖) ^ (-(M' : ℝ)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity)]
          congr 1; push_cast; ring
        rw [h1]
        exact finset_prod_le_prod_real Finset.univ
          (fun _ _ => Real.rpow_nonneg (by positivity) _) fun i _ =>
            Real.rpow_le_rpow_of_nonpos (by positivity)
              (add_le_add_right (PiLp.norm_apply_le x' i) 1) (neg_nonpos.mpr (Nat.cast_nonneg M'))
      have hpow_y : (1 + ‖y₀‖) ^ N0 * (1 + ‖y₀‖) ^ (-((N0 + 3 : ℕ) : ℝ)) =
          (1 + ‖y₀‖) ^ (-(3 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
        congr 1; push_cast; ring
      have h2 := mul_le_mul (hB0 y₀) hdec (norm_nonneg _) (by positivity)
      have h3 : (∏ i : Fin n, ‖(‖x' i‖ : ℂ) ^ s' i‖) *
            (‖twistedKernelRep1D (a 0) (s 0) y₀‖ *
              ‖complexBilinFourierSchwartz n (sliceSchwartz h y₀) x'‖) ≤
          (∏ i : Fin n, ‖(‖x' i‖ : ℂ) ^ s' i‖) *
            (C0 * (1 + ‖y₀‖) ^ N0 * (Cdec * (1 + ‖y₀‖) ^ (-((N0 + 3 : ℕ) : ℝ)) *
              (1 + ‖x'‖) ^ (-((n * M' : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_left h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      refine h3.trans ?_
      rw [show (∏ i : Fin n, ‖(‖x' i‖ : ℂ) ^ s' i‖) *
            (C0 * (1 + ‖y₀‖) ^ N0 * (Cdec * (1 + ‖y₀‖) ^ (-((N0 + 3 : ℕ) : ℝ)) *
              (1 + ‖x'‖) ^ (-((n * M' : ℕ) : ℝ)))) =
          C0 * Cdec * ((∏ i : Fin n, ‖(‖x' i‖ : ℂ) ^ s' i‖) *
            (1 + ‖x'‖) ^ (-((n * M' : ℕ) : ℝ)) *
            ((1 + ‖y₀‖) ^ N0 * (1 + ‖y₀‖) ^ (-((N0 + 3 : ℕ) : ℝ)))) by ring, hpow_y]
      refine mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hpow_x
            (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans_eq
            (by rw [Finset.prod_mul_distrib]))
          (Real.rpow_nonneg (by positivity) _))
        (mul_nonneg hC0 hCdec0)
    rw [hstep1]
    have hstep2 : (∫ x' : EuclideanSpace ℂ (Fin n), K' x' *
        ∫ y₀ : ℂ, twistedKernelRep1D (a 0) (s 0) y₀ * partialFourierSchwartz h x' y₀) =
        ∫ y₀ : ℂ, twistedKernelRep1D (a 0) (s 0) y₀ *
          ∫ y' : EuclideanSpace ℂ (Fin n),
            twistedKernelRepDiag a' s' y' * sliceSchwartz h y₀ y' := by
      have heq_in : ∀ x', K' x' *
          (∫ y₀ : ℂ, twistedKernelRep1D (a 0) (s 0) y₀ * partialFourierSchwartz h x' y₀) =
          ∫ y₀ : ℂ, K' x' * (twistedKernelRep1D (a 0) (s 0) y₀ *
            complexBilinFourierSchwartz n (sliceSchwartz h y₀) x') := fun x' => by
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun y₀ => by
          dsimp only; rw [partialFourierSchwartz_apply])
      rw [integral_congr_ae (Filter.Eventually.of_forall heq_in),
        integral_integral_swap hswap_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y₀ => ?_)
      dsimp only
      have hcomm : (fun x' : EuclideanSpace ℂ (Fin n) =>
          K' x' * (twistedKernelRep1D (a 0) (s 0) y₀ *
            complexBilinFourierSchwartz n (sliceSchwartz h y₀) x')) =
          fun x' => twistedKernelRep1D (a 0) (s 0) y₀ *
            (K' x' * complexBilinFourierSchwartz n (sliceSchwartz h y₀) x') :=
        funext fun x' => by ring
      rw [hcomm, integral_const_mul]
      congr 1
      have hih_eq := hrep_ih.apply_eq (sliceSchwartz h y₀)
      rw [complexBilinFourierDist_apply, twistedQuadDistDiagPos_eq_integral] at hih_eq
      exact hih_eq
    rw [hstep2]
    have hint_rhs : Integrable (fun p : ℂ × EuclideanSpace ℂ (Fin n) =>
        twistedKernelRep1D (a 0) (s 0) p.1 *
          (twistedKernelRepDiag a' s' p.2 * h (euclidSuccCLE n p)))
        (volume.prod volume) := by
      have h1 := ((euclidSuccMeasEquiv_symm_measurePreserving n).integrable_comp_emb
        (euclidSuccMeasEquiv n).symm.measurableEmbedding).mpr hdiag_int
      refine h1.congr (Filter.Eventually.of_forall fun ⟨y₀, y'⟩ => ?_)
      dsimp only [Function.comp_apply]
      rw [euclidSuccMeasEquiv_symm_eq, twistedKernelRepDiag_def, Fin.prod_univ_succ]
      simp only [euclidSuccCLE_apply, WithLp.ofLp_toLp, Fin.cons_zero, Fin.cons_succ]
      rw [twistedKernelRepDiag_def]; dsimp only [a', s']; ring
    have hmp := euclidSuccMeasEquiv_symm_measurePreserving n
    rw [← hmp.integral_comp' (g := fun y => twistedKernelRepDiag a s y * h y)]
    have heq_rhs : (fun p : ℂ × EuclideanSpace ℂ (Fin n) =>
        twistedKernelRepDiag a s ((euclidSuccMeasEquiv n).symm p) *
          h ((euclidSuccMeasEquiv n).symm p)) =
        fun p => twistedKernelRep1D (a 0) (s 0) p.1 *
          (twistedKernelRepDiag a' s' p.2 * h (euclidSuccCLE n p)) :=
      funext fun ⟨y₀, y'⟩ => by
        rw [euclidSuccMeasEquiv_symm_eq, twistedKernelRepDiag_def, Fin.prod_univ_succ]
        simp only [euclidSuccCLE_apply, WithLp.ofLp_toLp, Fin.cons_zero, Fin.cons_succ]
        rw [twistedKernelRepDiag_def]; dsimp only [a', s']; ring
    rw [heq_rhs, integral_prod _ hint_rhs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y₀ => ?_)
    dsimp only
    rw [integral_const_mul]; rfl

/-- Proposition B.8 for invertible diagonal `A`: distributional integral evaluation for
`∀ i, a i ≠ 0`, `∀ i, -2 < (s i).re`, and `∀ i, s i ∉ 2ℤ`. -/
theorem hasDistIntegral_twistedQuadDistDiagPos {n : ℕ} {a s : Fin n → ℂ} (ha : ∀ i, a i ≠ 0)
    (hs_re : ∀ i, -2 < (s i).re) (hs : ∀ i, ∀ k : ℤ, s i ≠ 2 * (k : ℂ)) :
    HasDistIntegral (twistedQuadDistDiagPos a s hs_re) (twistedKernelDiag a s) :=
  (hasDistIntegral_iff_complexBilin _ _).mpr
    ⟨twistedKernelRepDiag a s, propB8_fourier_diag_pos ha hs_re hs,
      (propB8_smooth_y_diag ha hs).continuous.continuousAt, rfl⟩

/-- Non-vacuity witness: all hypotheses of the 1D and 2D diagonal Proposition B.6 / B.8 theorems
hold jointly at `a = 1`, `s = 1` (and `a = (1, 1)`, `s = (1, 1)`). -/
theorem twistedKernel1D_nonvacuous_witness :
    (1 : ℂ) ≠ 0 ∧
      (∀ k : ℤ, (1 : ℂ) ≠ 2 * (k : ℂ)) ∧
      HasDistIntegral (twistedQuadDistC 1 1) (twistedKernel1D 1 1) ∧
      HasDistIntegral
        (twistedQuadDistDiagPos (n := 2) (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ))
          (fun _ => by norm_num))
        (twistedKernelDiag (n := 2) (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ))) := by
  have hne : ∀ k : ℤ, (1 : ℂ) ≠ 2 * (k : ℂ) := fun k hk => by
    have hre := congrArg Complex.re hk
    simp only [Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.intCast_re,
      Complex.im_ofNat, Complex.intCast_im, mul_zero, sub_zero] at hre
    have hre2 : ((1 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; linarith
    have hint : (1 : ℤ) = 2 * k := by exact_mod_cast hre2
    omega
  exact ⟨one_ne_zero, hne, hasDistIntegral_twistedQuadDistC one_ne_zero hne,
    hasDistIntegral_twistedQuadDistDiagPos (fun _ => one_ne_zero) (fun _ => by norm_num)
      (fun _ => hne)⟩

end DiagonalLifting

end Papers.arxiv_2212_06932
