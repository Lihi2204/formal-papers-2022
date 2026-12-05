module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2211_04858.RandomMatrixBiorthogonal
public import Papers.arxiv_2211_04858.RandomMatrixWeights

import PaperLib.Probability.RandomMatrix.DeterminantalProjection
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Random Matrix Polynomial Ensemble and Average Characteristic Polynomial

Formalizes the polynomial ensemble and average characteristic polynomial corollary of Section 3.5
("Connection to random matrix theory") of Walter Van Assche and Thomas Wolfs, *"Multiple
orthogonal polynomials associated with the exponential integral"* (`arXiv:2211.04858`), proved
under standard Lean axioms:

1. **Polynomial ensemble and partition function**: defines `rmtEnsembleDensity` and
   `rmtPartitionFun` for the squared singular values of the product of a truncated Haar unitary
   matrix and a Ginibre matrix.
2. **Strict positivity of `rmtPartitionFun`**: proves `0 < rmtPartitionFun a b n₁ n₂` via
   Andréief's identity (`ProbabilityTheory.integral_det_mul_det_measure`) and positive definiteness
   of the Gamma Hankel matrix.
3. **Average characteristic polynomial**: proves `integrableOn_prod_sub_mul_rmtEnsembleDensity` and
   Heine's integral identity `rmtEnsemble_avg_charpoly_eq_typeIIMonicPoly` identifying the average
   characteristic polynomial over the ensemble with `typeIIMonicPoly a b n₁ n₂`.

## Main declarations

* `rmtEnsembleDensity`, `rmtEnsembleDensity_def`, `rmtPartitionFun`, `rmtPartitionFun_def`,
  `rmtPartitionFun_pos`, `integrableOn_prod_sub_mul_rmtEnsembleDensity`,
  `rmtEnsemble_avg_charpoly_eq_typeIIMonicPoly`.

## Source correspondence

* `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`), Section 3.5:
  - Polynomial ensemble `\eqref{PE_TG}` & Corollary (lines 773–775, 817–819):
    `rmtEnsembleDensity`, `rmtPartitionFun`, `rmtPartitionFun_pos`,
    `integrableOn_prod_sub_mul_rmtEnsembleDensity`,
    `rmtEnsemble_avg_charpoly_eq_typeIIMonicPoly`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Filter Finset MeasureTheory Polynomial Set
open scoped Matrix Nat Topology

/-! ### 3. Polynomial Ensemble, Partition Function, and Average Characteristic Polynomial -/

section PolynomialEnsemble

private lemma ascPochhammer_eval_pos_of_pos {r : ℝ} (hr : 0 < r) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma continuous_poly_eval (P : ℝ[X]) : Continuous (fun t : ℝ ↦ P.eval t) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp_rw [eval_add]; exact hp.add hq
  | monomial n a => simp_rw [eval_monomial]; exact continuous_const.mul (continuous_pow n)

/-- Unnormalized polynomial ensemble joint density
$\Delta_n(x) \det[w_{j}(x_i)]_{i,j=0}^{n-1}$ for `n = n₁ + n₂`. -/
def rmtEnsembleDensity (a b : ℝ) (n₁ n₂ : ℕ) (x : Fin (n₁ + n₂) → ℝ) : ℝ :=
  (Matrix.vandermonde x).det *
    (Matrix.of fun i j : Fin (n₁ + n₂) ↦ rmtWeight a b n₂ j.val (x i)).det

/-- Definitional unfolding of `rmtEnsembleDensity`. -/
theorem rmtEnsembleDensity_def (a b : ℝ) (n₁ n₂ : ℕ) (x : Fin (n₁ + n₂) → ℝ) :
    rmtEnsembleDensity a b n₁ n₂ x =
      (Matrix.vandermonde x).det *
        (Matrix.of fun i j : Fin (n₁ + n₂) ↦ rmtWeight a b n₂ j.val (x i)).det := by
  rfl

/-- Partition function `Z_{n₁, n₂}` normalizing the polynomial ensemble on `(0, ∞)^n`. -/
def rmtPartitionFun (a b : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  ∫ x in Set.univ.pi (fun _ : Fin (n₁ + n₂) ↦ Ioi (0 : ℝ)), rmtEnsembleDensity a b n₁ n₂ x

/-- Definitional unfolding of `rmtPartitionFun`. -/
theorem rmtPartitionFun_def (a b : ℝ) (n₁ n₂ : ℕ) :
    rmtPartitionFun a b n₁ n₂ =
      ∫ x in Set.univ.pi (fun _ : Fin (n₁ + n₂) ↦ Ioi (0 : ℝ)),
        rmtEnsembleDensity a b n₁ n₂ x := by
  rfl

/-- Strict positivity of the partition function `rmtPartitionFun a b n₁ n₂` for `-1 < a`,
`-1 < a + b`, and `1 ≤ n₂`, proved via Andréief's identity and positive definiteness of the
Gamma Hankel matrix. -/
theorem rmtPartitionFun_pos {a b : ℝ} (ha : -1 < a) (hab : -1 < a + b) (n₁ : ℕ) {n₂ : ℕ}
    (hn₂ : 1 ≤ n₂) : 0 < rmtPartitionFun a b n₁ n₂ := by
  let N := n₁ + n₂
  let f : Fin N → ℝ → ℝ := fun i t ↦ t ^ i.val
  let g : Fin N → ℝ → ℝ := fun j t ↦ rmtWeight a b n₂ j.val t
  have hfg : ∀ i j : Fin N, IntegrableOn (fun t ↦ f i t * g j t) (Ioi 0) volume := fun i j ↦
    IntegrableOn.congr_fun
      (integrableOn_rmtWeight_mul_rpow a b n₂ j.val (s := (i.val : ℝ) + 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) j.val])
        (by linarith [Nat.cast_nonneg (α := ℝ) i.val]))
      (fun t _ ↦ by dsimp only [f, g]; rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm])
      measurableSet_Ioi
  have hpi : (volume : Measure (Fin N → ℝ)).restrict (Set.univ.pi fun _ : Fin N ↦ Ioi (0 : ℝ)) =
      Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ).restrict (Ioi (0 : ℝ)) := by
    change (Measure.pi (fun _ : Fin N ↦ (volume : Measure ℝ))).restrict
      (Set.univ.pi fun _ : Fin N ↦ Ioi (0 : ℝ)) = _
    exact Measure.restrict_pi_pi (μ := fun _ : Fin N ↦ (volume : Measure ℝ)) (fun _ ↦ Ioi 0)
  have hand := ProbabilityTheory.integral_det_mul_det_measure hfg
  have heq_dens : ∀ x : Fin N → ℝ,
      rmtEnsembleDensity a b n₁ n₂ x =
        (Matrix.of fun i j : Fin N ↦ f j (x i)).det *
          (Matrix.of fun i j : Fin N ↦ g j (x i)).det := fun x ↦ rfl
  rw [rmtPartitionFun_def, setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
    (fun x _ ↦ heq_dens x), hpi, hand]
  let d : Fin N → ℝ := fun i ↦
    ((n₂ - 1)! : ℝ) / (ascPochhammer ℝ n₂).eval ((i.val : ℝ) + 1 + a + b)
  let H : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j ↦ Real.Gamma ((i.val : ℝ) + 1 + a + (j.val : ℝ))
  have hM : (Matrix.of fun i j : Fin N ↦ ∫ t in Ioi (0 : ℝ), f i t * g j t) =
      Matrix.of fun i j : Fin N ↦ d i * H i j := by
    ext i j
    simp only [Matrix.of_apply, f, g, d, H]
    have hcon : ∫ t in Ioi (0 : ℝ), t ^ i.val * rmtWeight a b n₂ j.val t =
        realMellin (rmtWeight a b n₂ j.val) ((i.val : ℝ) + 1) := by
      rw [realMellin_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
    rw [hcon, realMellin_rmtWeight a b hn₂ j.val
      (max_lt (by linarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) j.val])
        (by linarith [Nat.cast_nonneg (α := ℝ) i.val]))]
    ring
  have hd_pos : ∀ i : Fin N, 0 < d i := fun i ↦ div_pos
    (Nat.cast_pos.mpr (n₂ - 1).factorial_pos)
    (ascPochhammer_eval_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) i.val]) n₂)
  have hH_pd : H.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply, H]
      congr 1; ring
    · let Q : ℝ[X] := ∑ i : Fin N, C (v i) * X ^ i.val
      have hQ_ne : Q ≠ 0 := by
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, v i₀ ≠ 0 := by
          by_contra h; push Not at h; exact hv (funext h)
        intro hQ0
        have hc : Q.coeff i₀.val = v i₀ := by
          simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow]
          rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by
              simp [(Fin.val_inj.ne.mpr hi).symm])
            (fun hnot ↦ absurd (Finset.mem_univ i₀) hnot)]
          simp
        rw [hQ0, coeff_zero] at hc; exact hi₀ hc.symm
      have hH_int : ∀ i j : Fin N,
          H i j = ∫ t in Ioi (0 : ℝ), t ^ i.val * t ^ j.val * gammaWeight a t := fun i j ↦ by
        dsimp only [H]
        rw [Matrix.of_apply, ← integral_rpow_mul_exp_neg (s := (i.val : ℝ) + 1 + a + (j.val : ℝ))
          (by linarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) j.val])]
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        rw [gammaWeight_def, show (i.val : ℝ) + 1 + a + (j.val : ℝ) - 1 =
            (i.val : ℝ) + (j.val : ℝ) + a by ring,
          Real.rpow_add ht, Real.rpow_add ht, Real.rpow_natCast, Real.rpow_natCast]
        ring
      have hint : ∀ i j : Fin N, IntegrableOn
          (fun t : ℝ ↦ (v i * v j) * (t ^ i.val * t ^ j.val * gammaWeight a t)) (Ioi 0) :=
        fun i j ↦ IntegrableOn.congr_fun
          ((integrableOn_rpow_mul_exp_neg (s := (i.val : ℝ) + (j.val : ℝ) + a + 1)
            (by linarith [Nat.cast_nonneg (α := ℝ) i.val,
              Nat.cast_nonneg (α := ℝ) j.val])).const_mul (v i * v j))
          (fun t (ht : 0 < t) ↦ by
            rw [gammaWeight_def, add_sub_cancel_right, Real.rpow_add ht, Real.rpow_add ht,
              Real.rpow_natCast, Real.rpow_natCast]
            ring)
          measurableSet_Ioi
      have hquad : star v ⬝ᵥ (H *ᵥ v) =
          ∫ t in Ioi (0 : ℝ), Q.eval t * Q.eval t * gammaWeight a t := by
        have hterm_eq : ∀ i j : Fin N, v i * (H i j * v j) =
            ∫ t in Ioi (0 : ℝ), (v i * v j) * (t ^ i.val * t ^ j.val * gammaWeight a t) := by
          intro i j; rw [hH_int i j, ← mul_assoc, mul_right_comm (v i), ← integral_const_mul]
        simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
        simp_rw [hterm_eq, ← integral_finsetSum _ fun j _ ↦ hint _ j]
        rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
      rw [hquad]
      have hQ_int : IntegrableOn (fun t : ℝ ↦ Q.eval t * Q.eval t * gammaWeight a t) (Ioi 0) :=
        (Polynomial.integrableOn_poly_mul_laguerreWeight ha (Q * Q)).congr_fun
          (fun t _ ↦ by simp [gammaWeight_def, eval_mul]) measurableSet_Ioi
      have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ), Q.eval t * Q.eval t * gammaWeight a t :=
        setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦ by
          rw [gammaWeight_def]
          exact mul_nonneg (mul_self_nonneg _)
            (mul_nonneg (Real.rpow_nonneg ht.le a) (Real.exp_pos _).le)
      refine lt_of_le_of_ne hnn fun h0 ↦ ?_
      have hae := (integral_eq_zero_iff_of_nonneg_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        rw [gammaWeight_def]
        exact mul_nonneg (mul_self_nonneg _)
          (mul_nonneg (Real.rpow_nonneg ht.le a) (Real.exp_pos _).le)) hQ_int).mp h0.symm
      have hcont : ContinuousOn (fun t : ℝ ↦ Q.eval t * Q.eval t * gammaWeight a t) (Ioi 0) :=
        ((((continuous_poly_eval Q).mul (continuous_poly_eval Q)).continuousOn).mul
          ((continuousOn_id.rpow_const (p := a) fun t (ht : 0 < t) ↦ Or.inl ht.ne').mul
            (Real.continuous_exp.comp continuous_neg).continuousOn)).congr
          fun t _ ↦ by simp only [gammaWeight_def, Pi.mul_apply, Function.comp_apply, id_eq]
      have hzero_on := Measure.eqOn_open_of_ae_eq hae isOpen_Ioi hcont continuousOn_const
      have hsub : Ioi (0 : ℝ) ⊆ {x | Q.IsRoot x} := fun t ht ↦ by
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        have hg0 : gammaWeight a t ≠ 0 := by
          rw [gammaWeight_def]
          exact mul_ne_zero (Real.rpow_pos_of_pos ht0 a).ne' (Real.exp_pos _).ne'
        exact Polynomial.IsRoot.def.mpr
          (mul_self_eq_zero.mp ((mul_eq_zero.mp (hzero_on ht)).resolve_right hg0))
      exact hQ_ne (Polynomial.eq_zero_of_infinite_isRoot Q ((Set.Ioi_infinite (0 : ℝ)).mono hsub))
  rw [hM, Matrix.det_mul_column]
  exact mul_pos (Nat.cast_pos.mpr N.factorial_pos)
    (mul_pos (Finset.prod_pos fun i _ ↦ hd_pos i) hH_pd.det_pos)

private lemma prod_sub_eq_sum {N : ℕ} (x : ℝ) (y : Fin N → ℝ) :
    ∏ i : Fin N, (x - y i) =
      ∑ s : Finset (Fin N), (-1 : ℝ) ^ s.card * x ^ (N - s.card) * ∏ i ∈ s, y i := by
  rw [show (fun i : Fin N ↦ x - y i) = fun i ↦ (-y i) + x from funext fun _ ↦ by ring,
    Fintype.prod_add]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [Finset.prod_neg, Finset.prod_const, Finset.card_compl, Fintype.card_fin]; ring

private lemma integrableOn_prod_subset_mul_rmtEnsembleDensity {a b : ℝ} (ha : -1 < a)
    (hab : -1 < a + b) (n₁ n₂ : ℕ) (s : Finset (Fin (n₁ + n₂))) :
    IntegrableOn (fun y : Fin (n₁ + n₂) → ℝ ↦
      (∏ i ∈ s, y i) * rmtEnsembleDensity a b n₁ n₂ y)
      (Set.univ.pi fun _ : Fin (n₁ + n₂) ↦ Ioi (0 : ℝ)) := by
  let N := n₁ + n₂
  have hpi : (volume : Measure (Fin N → ℝ)).restrict
      (Set.univ.pi fun _ : Fin N ↦ Ioi (0 : ℝ)) =
      Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ).restrict (Ioi (0 : ℝ)) := by
    change (Measure.pi (fun _ : Fin N ↦ (volume : Measure ℝ))).restrict
      (Set.univ.pi fun _ : Fin N ↦ Ioi (0 : ℝ)) = _
    exact Measure.restrict_pi_pi (μ := fun _ : Fin N ↦ (volume : Measure ℝ)) (fun _ ↦ Ioi 0)
  have hexp : ∀ y : Fin N → ℝ,
      (∏ i ∈ s, y i) * rmtEnsembleDensity a b n₁ n₂ y =
        ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
            ∏ i : Fin N, ((if i ∈ s then y i else 1) * y i ^ (σ i).val *
              rmtWeight a b n₂ (τ i).val (y i)) := by
    intro y
    rw [rmtEnsembleDensity_def, ← Matrix.det_transpose (Matrix.vandermonde y),
      ← Matrix.det_transpose (Matrix.of fun i j ↦ rmtWeight a b n₂ j.val (y i)),
      Matrix.det_apply, Matrix.det_apply]
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, Matrix.of_apply,
      Units.smul_def, zsmul_eq_mul]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hprod_s : ∏ i ∈ s, y i = ∏ i : Fin N, if i ∈ s then y i else 1 := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ i ∈ s),
        Finset.prod_eq_one (s := Finset.univ.filter (fun i ↦ ¬ i ∈ s))
          (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]), mul_one]
      refine Finset.prod_congr (by ext i; simp) fun i hi ↦ ?_
      have his : i ∈ s := by simpa using hi
      simp [his]
    rw [hprod_s]
    simp only [Finset.prod_mul_distrib]
    ring
  rw [IntegrableOn, hpi, show (fun y : Fin N → ℝ ↦
      (∏ i ∈ s, y i) * rmtEnsembleDensity a b n₁ n₂ y) = _ from funext hexp]
  refine integrable_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ ?_
  refine Integrable.const_mul (Integrable.fintype_prod
    (f := fun (i : Fin N) (u : ℝ) ↦
      (if i ∈ s then u else 1) * u ^ (σ i).val * rmtWeight a b n₂ (τ i).val u) fun i ↦ ?_) _
  by_cases hi : i ∈ s
  · simp only [hi, ↓reduceIte]
    refine (integrableOn_rmtWeight_mul_rpow a b n₂ (τ i).val (s := ((σ i).val : ℝ) + 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) (σ i).val, Nat.cast_nonneg (α := ℝ) (τ i).val])
      (by linarith [Nat.cast_nonneg (α := ℝ) (σ i).val])).congr_fun
      (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
    dsimp only; rw [show ((σ i).val : ℝ) + 2 - 1 = ((σ i).val : ℝ) + 1 by ring,
      Real.rpow_add hu, Real.rpow_natCast, Real.rpow_one]
    ring
  · simp only [hi, ↓reduceIte, one_mul]
    exact (integrableOn_rmtWeight_mul_rpow a b n₂ (τ i).val (s := ((σ i).val : ℝ) + 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) (σ i).val, Nat.cast_nonneg (α := ℝ) (τ i).val])
      (by linarith [Nat.cast_nonneg (α := ℝ) (σ i).val])).congr_fun
      (fun u _ ↦ by dsimp only; rw [add_sub_cancel_right, Real.rpow_natCast]; ring)
      measurableSet_Ioi

/-- Integrability of `(∏ i, (x - y i)) * rmtEnsembleDensity a b n₁ n₂ y` on `(0, ∞)^n`. -/
theorem integrableOn_prod_sub_mul_rmtEnsembleDensity {a b : ℝ} (ha : -1 < a) (hab : -1 < a + b)
    (n₁ n₂ : ℕ) (x : ℝ) :
    IntegrableOn (fun y : Fin (n₁ + n₂) → ℝ ↦
      (∏ i : Fin (n₁ + n₂), (x - y i)) * rmtEnsembleDensity a b n₁ n₂ y)
      (Set.univ.pi fun _ : Fin (n₁ + n₂) ↦ Ioi (0 : ℝ)) := by
  let N := n₁ + n₂
  have hexp : ∀ y : Fin N → ℝ, (∏ i : Fin N, (x - y i)) * rmtEnsembleDensity a b n₁ n₂ y =
      ∑ s : Finset (Fin N), ((-1 : ℝ) ^ s.card * x ^ (N - s.card)) *
        ((∏ i ∈ s, y i) * rmtEnsembleDensity a b n₁ n₂ y) := fun y ↦ by
    rw [prod_sub_eq_sum x y, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [show (fun y : Fin N → ℝ ↦ (∏ i : Fin N, (x - y i)) * rmtEnsembleDensity a b n₁ n₂ y) = _
    from funext hexp]
  exact integrable_finsetSum _ fun s _ ↦
    (integrableOn_prod_subset_mul_rmtEnsembleDensity ha hab n₁ n₂ s).const_mul _

private lemma fin_cons_comp_cycleRange {N : ℕ} (r : Fin (N + 1)) (t : ℝ) (y : Fin N → ℝ) :
    Fin.cons t y ∘ r.cycleRange = r.insertNth t y := by
  ext k
  rcases lt_trichotomy k r with hlt | rfl | hgt
  · have hkN : k.val < N := lt_of_lt_of_le (Fin.lt_def.mp hlt) (Nat.le_of_lt_succ r.isLt)
    let k' : Fin N := ⟨k.val, hkN⟩
    have hk_cast : k = k'.castSucc := Fin.ext rfl
    have hcyc : r.cycleRange k = k'.succ := by
      rw [Fin.cycleRange_of_lt hlt]
      exact Fin.ext (Fin.val_add_one_of_lt (lt_of_lt_of_le hlt (Fin.le_last r)))
    rw [Function.comp_apply, hcyc, Fin.cons_succ, hk_cast,
      ← Fin.succAbove_of_castSucc_lt r k' (hk_cast ▸ hlt), Fin.insertNth_apply_succAbove]
  · simp [Fin.cycleRange_self]
  · have hk0 : k ≠ 0 := (Fin.zero_le r |>.trans_lt hgt).ne'
    let m : Fin N := k.pred hk0
    have hm_succ : m.succ = k := Fin.succ_pred k hk0
    have hle : r ≤ m.castSucc := by
      change r.val ≤ m.val
      have : r.val < k.val := Fin.lt_def.mp hgt
      have : m.val + 1 = k.val := congrArg Fin.val hm_succ
      omega
    rw [Function.comp_apply, Fin.cycleRange_of_gt hgt, ← hm_succ, Fin.cons_succ,
      ← Fin.succAbove_of_le_castSucc r m hle, Fin.insertNth_apply_succAbove]

private lemma det_vandermonde_insertNth {N : ℕ} (r : Fin (N + 1)) (t : ℝ) (y : Fin N → ℝ) :
    (-1 : ℝ) ^ (r : ℕ) * (Matrix.vandermonde (r.insertNth t y)).det =
      (-1 : ℝ) ^ N * (∏ i : Fin N, (t - y i)) * (Matrix.vandermonde y).det := by
  rw [← fin_cons_comp_cycleRange r t y]
  have hsub : Matrix.vandermonde (Fin.cons t y ∘ r.cycleRange) =
      (Matrix.vandermonde (Fin.cons t y)).submatrix r.cycleRange id := by ext i j; rfl
  rw [hsub, Matrix.det_permute, Fin.sign_cycleRange, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one,
    ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
    Matrix.det_vandermonde, Fin.prod_univ_succ]
  have hhead : ∏ j ∈ Finset.Ioi (0 : Fin (N + 1)),
      (Fin.cons (α := fun _ ↦ ℝ) t y j - Fin.cons (α := fun _ ↦ ℝ) t y 0) =
      (-1 : ℝ) ^ N * ∏ i : Fin N, (t - y i) := by
    have hbij : ∏ j ∈ Finset.Ioi (0 : Fin (N + 1)),
          (Fin.cons (α := fun _ ↦ ℝ) t y j - Fin.cons (α := fun _ ↦ ℝ) t y 0) =
        ∏ i : Fin N, -(t - y i) :=
      Finset.prod_bij (fun j hj ↦ j.pred (Finset.mem_Ioi.mp hj).ne')
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ by have := congrArg Fin.succ h; simpa using this)
        (fun i _ ↦ ⟨i.succ, Finset.mem_Ioi.mpr (Fin.succ_pos i), Fin.pred_succ i⟩)
        (fun j hj ↦ by
          obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero (Finset.mem_Ioi.mp hj).ne'
          simp only [Fin.pred_succ, Fin.cons_succ, Fin.cons_zero]; ring)
    rw [hbij, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  have htail : ∏ i : Fin N, ∏ j ∈ Finset.Ioi i.succ,
      (Fin.cons (α := fun _ ↦ ℝ) t y j - Fin.cons (α := fun _ ↦ ℝ) t y i.succ) =
      (Matrix.vandermonde y).det := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact Finset.prod_bij (fun j hj ↦ j.pred ((Fin.succ_pos i).trans (Finset.mem_Ioi.mp hj)).ne')
      (fun j hj ↦ Finset.mem_Ioi.mpr (by
        obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero
          ((Fin.succ_pos i).trans (Finset.mem_Ioi.mp hj)).ne'
        rw [Fin.pred_succ]
        exact Fin.succ_lt_succ_iff.mp (Finset.mem_Ioi.mp hj)))
      (fun a _ b _ h ↦ by have := congrArg Fin.succ h; simpa using this)
      (fun j hj ↦ ⟨j.succ, Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp hj)),
        Fin.pred_succ j⟩)
      (fun j hj ↦ by
        obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero
          ((Fin.succ_pos i).trans (Finset.mem_Ioi.mp hj)).ne'
        simp)
  rw [hhead, htail, mul_assoc]

/-- **Average characteristic polynomial of the polynomial ensemble** (Section 3.5, Corollary):
when `-1 < a`, `-1 < a + b`, `b ∉ ℤ_{≤ -1}`, `1 ≤ n₂`, and `n₂ ≤ n₁ + 1`, for every `x : ℝ`,
$$(Z_{n_1,n_2})^{-1} \int_{(0, \infty)^n} \left(\prod_{i=1}^n (x - y_i)\right)
  \Delta_n(y) \det[w_{j-1}(y_i)] \, dy = P_{n_1, n_2}^{(II)}(x).$$ -/
theorem rmtEnsemble_avg_charpoly_eq_typeIIMonicPoly {a b : ℝ} (ha : -1 < a) (hab : -1 < a + b)
    (hb : ∀ r : ℕ, b ≠ -((r + 1 : ℕ) : ℝ)) {n₁ n₂ : ℕ} (hn₂ : 1 ≤ n₂) (hmn : n₂ ≤ n₁ + 1)
    (x : ℝ) :
    (rmtPartitionFun a b n₁ n₂)⁻¹ *
        ∫ y in Set.univ.pi (fun _ : Fin (n₁ + n₂) ↦ Ioi (0 : ℝ)),
          (∏ i : Fin (n₁ + n₂), (x - y i)) * rmtEnsembleDensity a b n₁ n₂ y =
      (typeIIMonicPoly a b n₁ n₂).eval x := by
  let N := n₁ + n₂
  have hZpos : 0 < rmtPartitionFun a b n₁ n₂ := rmtPartitionFun_pos ha hab n₁ hn₂
  let coeffS : Finset (Fin N) → ℝ := fun s ↦
    (rmtPartitionFun a b n₁ n₂)⁻¹ *
      ∫ y in Set.univ.pi (fun _ : Fin N ↦ Ioi (0 : ℝ)),
        (∏ i ∈ s, y i) * rmtEnsembleDensity a b n₁ n₂ y
  let P : ℝ[X] := ∑ s : Finset (Fin N), C ((-1 : ℝ) ^ s.card * coeffS s) * X ^ (N - s.card)
  have hP_eval : ∀ z : ℝ, P.eval z =
      (rmtPartitionFun a b n₁ n₂)⁻¹ *
        ∫ y in Set.univ.pi (fun _ : Fin N ↦ Ioi (0 : ℝ)),
          (∏ i : Fin N, (z - y i)) * rmtEnsembleDensity a b n₁ n₂ y := by
    intro z
    have h1 : ∀ y : Fin N → ℝ, (∏ i : Fin N, (z - y i)) * rmtEnsembleDensity a b n₁ n₂ y =
        ∑ s : Finset (Fin N), ((-1 : ℝ) ^ s.card * z ^ (N - s.card)) *
          ((∏ i ∈ s, y i) * rmtEnsembleDensity a b n₁ n₂ y) := fun y ↦ by
      rw [prod_sub_eq_sum z y, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) (fun y _ ↦ h1 y),
      integral_finsetSum _ fun s _ ↦
        (integrableOn_prod_subset_mul_rmtEnsembleDensity ha hab n₁ n₂ s).const_mul _,
      Finset.mul_sum]
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, coeffS]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [integral_const_mul]; ring
  have hP_split : P = X ^ N + ∑ s ∈ Finset.univ.erase (∅ : Finset (Fin N)),
      C ((-1 : ℝ) ^ s.card * coeffS s) * X ^ (N - s.card) := by
    have h0 : (-1 : ℝ) ^ (∅ : Finset (Fin N)).card * coeffS ∅ = 1 := by
      simp only [coeffS, Finset.card_empty, pow_zero, one_mul, Finset.prod_empty,
        rmtPartitionFun_def]
      exact inv_mul_cancel₀ hZpos.ne'
    dsimp only [P]
    rw [← Finset.add_sum_erase Finset.univ
      (fun s : Finset (Fin N) ↦ C ((-1 : ℝ) ^ s.card * coeffS s) * X ^ (N - s.card))
      (Finset.mem_univ ∅), h0, Finset.card_empty, Nat.sub_zero, map_one, one_mul]
  have htail_deg : (∑ s ∈ Finset.univ.erase (∅ : Finset (Fin N)),
      C ((-1 : ℝ) ^ s.card * coeffS s) * X ^ (N - s.card)).degree < (N : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr fun s hs ↦ ?_)
    have hs_pos : 0 < s.card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs).1)
    have hs_card : s.card ≤ N := (Finset.card_le_univ s).trans_eq (Fintype.card_fin N)
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (Nat.cast_lt.mpr (Nat.sub_lt (hs_pos.trans_le hs_card) hs_pos))
  have hP_mon : P.Monic := by rw [hP_split]; exact Polynomial.monic_X_pow_add htail_deg
  have hP_deg : P.natDegree = N := by
    rw [hP_split]
    exact (Polynomial.natDegree_add_eq_left_of_degree_lt
      (by simpa [Polynomial.degree_X_pow] using htail_deg)).trans (Polynomial.natDegree_X_pow N)
  have hP_orth : ∀ j < N, ∫ t in Ioi (0 : ℝ), P.eval t * rmtWeight a b n₂ j t = 0 := by
    intro j hj
    let j' : Fin N := ⟨j, hj⟩
    let u : Fin (N + 1) → ℝ → ℝ :=
      Fin.cons (rmtWeight a b n₂ j) (fun m : Fin N ↦ rmtWeight a b n₂ m.val)
    let B : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
      fun z ↦ Matrix.of fun i m ↦ u m (z i)
    have hB_zero : ∀ z : Fin (N + 1) → ℝ, (B z).det = 0 := fun z ↦
      Matrix.det_zero_of_column_eq (Fin.succ_ne_zero j').symm fun i ↦ by
        simp only [B, u, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]; rfl
    have hB_exp : ∀ z : Fin (N + 1) → ℝ,
        (Matrix.vandermonde z).det * (B z).det = ∑ r : Fin (N + 1),
          (-1 : ℝ) ^ (r : ℕ) * (Matrix.vandermonde z).det * rmtWeight a b n₂ j (z r) *
            (Matrix.of fun i m : Fin N ↦ rmtWeight a b n₂ m.val (z (r.succAbove i))).det := by
      intro z
      conv_lhs => rhs; rw [← Matrix.det_transpose (B z), Matrix.det_succ_row_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsub : ((B z)ᵀ.submatrix Fin.succ r.succAbove).det =
          (Matrix.of fun i m : Fin N ↦ rmtWeight a b n₂ m.val (z (r.succAbove i))).det := by
        rw [← Matrix.det_transpose]; rfl
      simp only [Matrix.transpose_apply, B, Matrix.of_apply, u, Fin.cons_zero, hsub]
      ring
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
    let πN : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N ↦ μ₀)
    let πN1 : Measure (Fin (N + 1) → ℝ) := Measure.pi (fun _ : Fin (N + 1) ↦ μ₀)
    have hpiN : (volume : Measure (Fin N → ℝ)).restrict
        (Set.univ.pi fun _ : Fin N ↦ Ioi (0 : ℝ)) = πN := by
      change (Measure.pi (fun _ : Fin N ↦ (volume : Measure ℝ))).restrict
        (Set.univ.pi fun _ : Fin N ↦ Ioi (0 : ℝ)) = _
      exact Measure.restrict_pi_pi (μ := fun _ : Fin N ↦ (volume : Measure ℝ)) (fun _ ↦ Ioi 0)
    let G : ℝ × (Fin N → ℝ) → ℝ := fun p ↦
      (-1 : ℝ) ^ N * (rmtWeight a b n₂ j p.1 *
        ((∏ i : Fin N, (p.1 - p.2 i)) * rmtEnsembleDensity a b n₁ n₂ p.2))
    have hG_int : Integrable G (μ₀.prod πN) := by
      have hG_exp : ∀ p : ℝ × (Fin N → ℝ), G p =
          ∑ s : Finset (Fin N), ((-1 : ℝ) ^ N * (-1 : ℝ) ^ s.card) *
            ((p.1 ^ (N - s.card) * rmtWeight a b n₂ j p.1) *
              ((∏ i ∈ s, p.2 i) * rmtEnsembleDensity a b n₁ n₂ p.2)) := fun p ↦ by
        dsimp only [G]
        rw [prod_sub_eq_sum p.1 p.2, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [show G = _ from funext hG_exp]
      refine integrable_finsetSum _ fun s _ ↦ Integrable.const_mul ?_ _
      refine Integrable.mul_prod
        (f := fun t ↦ t ^ (N - s.card) * rmtWeight a b n₂ j t)
        (g := fun y ↦ (∏ i ∈ s, y i) * rmtEnsembleDensity a b n₁ n₂ y) ?_ ?_
      · exact (integrableOn_rmtWeight_mul_rpow a b n₂ j (s := ((N - s.card : ℕ) : ℝ) + 1)
          (by linarith [Nat.cast_nonneg (α := ℝ) (N - s.card), Nat.cast_nonneg (α := ℝ) j])
          (by linarith [Nat.cast_nonneg (α := ℝ) (N - s.card)])).congr_fun
          (fun t _ ↦ by dsimp only; rw [add_sub_cancel_right, Real.rpow_natCast]; ring)
          measurableSet_Ioi
      · rw [← hpiN]
        exact integrableOn_prod_subset_mul_rmtEnsembleDensity ha hab n₁ n₂ s
    let term : Fin (N + 1) → (Fin (N + 1) → ℝ) → ℝ := fun r z ↦
      (-1 : ℝ) ^ (r : ℕ) * (Matrix.vandermonde z).det * rmtWeight a b n₂ j (z r) *
        (Matrix.of fun i m : Fin N ↦ rmtWeight a b n₂ m.val (z (r.succAbove i))).det
    have hterm_comp : ∀ (r : Fin (N + 1)) (p : ℝ × (Fin N → ℝ)),
        term r ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) r).symm p) = G p := fun r p ↦ by
      simp only [term, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, G, rmtEnsembleDensity_def]
      linear_combination det_vandermonde_insertNth r p.1 p.2 *
        (rmtWeight a b n₂ j p.1 * (Matrix.of fun i m : Fin N ↦ rmtWeight a b n₂ m.val (p.2 i)).det)
    have hterm_int : ∀ r : Fin (N + 1), Integrable (term r) πN1 := fun r ↦ by
      have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ μ₀) r).symm
      rw [← hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      exact hG_int.congr (Eventually.of_forall fun p ↦ (hterm_comp r p).symm)
    have hterm_val : ∀ r : Fin (N + 1), ∫ z, term r z ∂πN1 = ∫ p, G p ∂(μ₀.prod πN) := fun r ↦ by
      have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ μ₀) r).symm
      rw [← hmp.integral_comp']
      exact integral_congr_ae (Eventually.of_forall fun p ↦ hterm_comp r p)
    have hsum_zero : ∑ r : Fin (N + 1), ∫ z, term r z ∂πN1 = 0 := by
      rw [← integral_finsetSum Finset.univ fun r _ ↦ hterm_int r]
      have hfn0 : (fun z : Fin (N + 1) → ℝ ↦ ∑ r : Fin (N + 1), term r z) = 0 :=
        funext fun z ↦ by
          simp only [Pi.zero_apply]
          dsimp only [term]
          rw [← hB_exp z, hB_zero z, mul_zero]
      rw [hfn0]; simp
    simp_rw [hterm_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      at hsum_zero
    have hG_fub : ∫ p, G p ∂(μ₀.prod πN) =
        (-1 : ℝ) ^ N * rmtPartitionFun a b n₁ n₂ *
          ∫ t in Ioi (0 : ℝ), P.eval t * rmtWeight a b n₂ j t := by
      rw [integral_prod G hG_int]
      have hinner : ∀ t : ℝ,
          ∫ y, G (t, y) ∂πN =
            (-1 : ℝ) ^ N * rmtPartitionFun a b n₁ n₂ * (P.eval t * rmtWeight a b n₂ j t) := by
        intro t
        have h1 := hP_eval t
        rw [hpiN] at h1
        have h2 : ∫ y, (∏ i : Fin N, (t - y i)) * rmtEnsembleDensity a b n₁ n₂ y ∂πN =
            rmtPartitionFun a b n₁ n₂ * P.eval t := by
          rw [h1, ← mul_assoc, mul_inv_cancel₀ hZpos.ne', one_mul]
        calc ∫ y, G (t, y) ∂πN
          _ = ((-1 : ℝ) ^ N * rmtWeight a b n₂ j t) *
                ∫ y, (∏ i : Fin N, (t - y i)) * rmtEnsembleDensity a b n₁ n₂ y ∂πN := by
              rw [← integral_const_mul]
              exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only [G]; ring)
          _ = ((-1 : ℝ) ^ N * rmtWeight a b n₂ j t) * (rmtPartitionFun a b n₁ n₂ * P.eval t) := by
              rw [h2]
          _ = _ := by ring
      simp_rw [hinner, integral_const_mul]; rfl
    rw [hG_fub] at hsum_zero
    have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    have hpow : (-1 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hsum_zero).resolve_left hN1)).resolve_left
      (mul_ne_zero hpow hZpos.ne')
  have hP_biorth : IsRMTBiorthP a b n₂ N P :=
    (IsRMTBiorthP_def a b n₂ N P).mpr ⟨hP_mon, hP_deg, hP_orth⟩
  have hk_cond : 2 * n₂ - 1 ≤ N := by omega
  have hP_eq : P = typeIIMonicPoly a b n₁ n₂ := by
    simpa [N] using rmtBiorthP_eq_typeIIMonicPoly ha hab hb hn₂ hk_cond hP_biorth
  rw [← hP_eq, hP_eval x]

end PolynomialEnsemble

end Papers.arxiv_2211_04858

end
