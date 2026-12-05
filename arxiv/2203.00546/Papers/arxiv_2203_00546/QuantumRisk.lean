module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhan Yu, Xuanqiang Zhao, Benchi Zhao, Xin
   Wang, "Optimal quantum dataset for learning a unitary transformation", arXiv:2203.00546,
   https://arxiv.org/abs/2203.00546, DOI: https://doi.org/10.1103/PhysRevApplied.19.034017.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00546.Defs
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus

/-!
# Exact Haar-averaged quantum risk formula

This module proves the closed-form Haar-averaged quantum risk identity of Section II.A of
Yu, Zhao, Zhao, and Wang (`arXiv:2203.00546`, Eqs. (3), (5), and (6)):

* `integral_norm_inner_sq_uniformSphereMeasure`: general complex 2-design formula on the unit
  sphere `S(ℂ^ι)`,
  `∫ ψ, ‖⟪ψ, W ψ⟫‖² = ((W† W).trace.re + ‖W.trace‖²) / (N (N + 1))`.
* `quantumRisk_eq_one_sub_integral` (Eq. (5)):
  `R_U(V) = 1 - ∫ ψ, ‖⟪ψ, (U† V) ψ⟫‖²`.
* `quantumRisk_eq_one_sub_trace_sq` (Eq. (6)):
  `R_U(V) = 1 - (N + ‖Tr(U† V)‖²) / (N (N + 1))`.
* `quantumRisk_eq_zero_iff_eqUpToPhase`: `R_U(V) = 0 ↔ V = e^{iθ} U`.
* `isSufficientDataset_iff_distinguishesUnitaries`: equivalence between unitary learning and
  unitary distinguishing up to global phase (Remark 1).
* `unnormalized_traceNorm_sq_ne_quantumRisk`: witness for the factor-of-4 discrepancy between
  unnormalized squared trace norm (`main.tex:391, 401`) and squared trace distance
  (`main.tex:389, 398, 402`).
-/

public section

noncomputable section

open Matrix MeasureTheory Metric Cslib.Quantum TauCeti TauCeti.Probability
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2203_00546

section SphereSymmetry

variable {ι : Type*} [Fintype ι]

/-- Real linear isometric equivalence identifying `EuclideanSpace ℂ ι` with
`EuclideanSpace ℝ (ι ⊕ ι)` via real and imaginary parts. -/
private def complexEuclideanToReal :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) where
  toFun ψ := complexToRealEuclidean ι ψ.ofLp
  invFun x := WithLp.toLp 2 ((complexToRealEuclidean ι).symm x)
  left_inv ψ := by
    ext i
    exact congrFun ((complexToRealEuclidean ι).symm_apply_apply ψ.ofLp) i
  right_inv x := (complexToRealEuclidean ι).apply_symm_apply x
  map_add' ψ φ := map_add (complexToRealEuclidean ι) ψ.ofLp φ.ofLp
  map_smul' r ψ := map_smul (complexToRealEuclidean ι) r ψ.ofLp
  norm_map' ψ := by
    change ‖complexToRealEuclidean ι ψ.ofLp‖ = ‖ψ‖
    have hsq : ‖complexToRealEuclidean ι ψ.ofLp‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp only [complexToRealEuclidean_apply, Sum.elim_inl, Sum.elim_inr,
        Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (complexToRealEuclidean ι ψ.ofLp), norm_nonneg ψ]

/-- Real linear isometry given by coordinatewise multiplication by unit phases. -/
private def phaseMulEquiv (ε : ι → ℂ) (hε : ∀ i, ‖ε i‖ = 1) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι where
  toFun ψ := WithLp.toLp 2 (fun i ↦ ε i * ψ.ofLp i)
  invFun ψ := WithLp.toLp 2 (fun i ↦ star (ε i) * ψ.ofLp i)
  left_inv ψ := by
    ext i
    have h : star (ε i) * ε i = 1 := by
      change starRingEnd ℂ (ε i) * ε i = 1
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hε i]
      norm_num
    change star (ε i) * (ε i * ψ.ofLp i) = ψ.ofLp i
    rw [← mul_assoc, h, one_mul]
  right_inv ψ := by
    ext i
    have h : ε i * star (ε i) = 1 := by
      change ε i * starRingEnd ℂ (ε i) = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hε i]
      norm_num
    change ε i * (star (ε i) * ψ.ofLp i) = ψ.ofLp i
    rw [← mul_assoc, h, one_mul]
  map_add' ψ φ := by ext i; simp [mul_add]
  map_smul' r ψ := by ext i; simp [Complex.real_smul]; ring
  norm_map' ψ := by
    change ‖WithLp.toLp 2 (fun i ↦ ε i * ψ.ofLp i)‖ = ‖ψ‖
    have hsq : ‖WithLp.toLp 2 (fun i ↦ ε i * ψ.ofLp i)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [hε i]
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i ↦ ε i * ψ.ofLp i)), norm_nonneg ψ]

/-- Real linear isometry permuting coordinates of `EuclideanSpace ℂ ι`. -/
private def permEquiv (σ : Equiv.Perm ι) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι where
  toFun ψ := WithLp.toLp 2 (fun i ↦ ψ.ofLp (σ i))
  invFun ψ := WithLp.toLp 2 (fun i ↦ ψ.ofLp (σ.symm i))
  left_inv ψ := by ext i; simp
  right_inv ψ := by ext i; simp
  map_add' ψ φ := by ext i; simp
  map_smul' r ψ := by ext i; simp
  norm_map' ψ := by
    change ‖WithLp.toLp 2 (fun i ↦ ψ.ofLp (σ i))‖ = ‖ψ‖
    have hsq : ‖WithLp.toLp 2 (fun i ↦ ψ.ofLp (σ i))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp σ (fun i ↦ ‖ψ.ofLp i‖ ^ 2)
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i ↦ ψ.ofLp (σ i))), norm_nonneg ψ]

/-- Pushforward integration formula along a real linear isometry equivalence on the unit sphere. -/
private lemma integral_comp_linearIsometryEquiv {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : E ≃ₗᵢ[ℝ] F) (g : sphere (0 : F) 1 → G) (hg : Continuous g) :
    ∫ x : sphere (0 : E) 1,
        g (Subtype.map e (p := (· ∈ sphere (0 : E) 1)) (q := (· ∈ sphere (0 : F) 1))
          (fun v hv ↦ by simpa using hv) x)
      ∂uniformSphereMeasure E =
      ∫ y : sphere (0 : F) 1, g y ∂uniformSphereMeasure F := by
  let f : sphere (0 : E) 1 → sphere (0 : F) 1 :=
    Subtype.map e (fun v hv ↦ by simpa using hv)
  have hmap : (uniformSphereMeasure E).map f = uniformSphereMeasure F :=
    e.map_uniformSphereMeasure
  have hmeas : AEMeasurable f (uniformSphereMeasure E) :=
    (e.continuous.subtype_map (fun v hv ↦ by simpa using hv)).measurable.aemeasurable
  rw [← hmap, integral_map hmeas hg.aestronglyMeasurable]

private lemma integrable_sphere_of_continuous {G : Type*}
    [NormedAddCommGroup G]
    (g : sphere (0 : EuclideanSpace ℂ ι) 1 → G) (hg : Continuous g) :
    Integrable g (uniformSphereMeasure (EuclideanSpace ℂ ι)) := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℂ ι) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℂ ι) 1)
  exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

private lemma integral_ofReal_sphere (f : sphere (0 : EuclideanSpace ℂ ι) 1 → ℝ)
    (hf : Integrable f (uniformSphereMeasure (EuclideanSpace ℂ ι))) :
    ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1, (f ψ : ℂ)
      ∂uniformSphereMeasure (EuclideanSpace ℂ ι) =
    ((∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1, f ψ
      ∂uniformSphereMeasure (EuclideanSpace ℂ ι) : ℝ) : ℂ) :=
  Complex.ofRealCLM.integral_comp_comm hf

end SphereSymmetry

section QuarticMoments

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Second moment of a coordinate norm on the complex unit sphere:
`∫ ‖ψ_i‖² = 1 / N`. -/
theorem integral_norm_sq_coord_uniformSphereMeasure (i : ι) :
    ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1, ‖ψ.val.ofLp i‖ ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℂ ι) = 1 / (Fintype.card ι : ℝ) := by
  classical
  have hconst : ∀ j : ι,
      ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1, ‖ψ.val.ofLp j‖ ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℂ ι) =
      ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1, ‖ψ.val.ofLp i‖ ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℂ ι) := by
    intro j
    have h := integral_comp_linearIsometryEquiv (permEquiv (Equiv.swap i j))
      (fun ψ : sphere (0 : EuclideanSpace ℂ ι) 1 ↦ ‖ψ.val.ofLp i‖ ^ 2)
      (by fun_prop)
    simpa [permEquiv] using h
  have hsum :
      ∑ j : ι, ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1, ‖ψ.val.ofLp j‖ ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℂ ι) = 1 := by
    rw [← integral_finsetSum _ fun j _ ↦ integrable_sphere_of_continuous _ (by fun_prop)]
    have h1 : ∀ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
        ∑ j : ι, ‖ψ.val.ofLp j‖ ^ 2 = 1 := fun ψ ↦ by
      rw [← EuclideanSpace.norm_sq_eq]
      have hψ : ‖ψ.val‖ = 1 := by simp
      rw [hψ, one_pow]
    simp_rw [h1]
    have : Nontrivial (EuclideanSpace ℂ ι) := inferInstance
    simp
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmul : (Fintype.card ι : ℝ) *
      ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1, ‖ψ.val.ofLp i‖ ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℂ ι) = 1 := by
    simpa [hconst] using hsum
  field_simp [hcard]
  linarith

/-- Fourth moment of a coordinate norm on the complex unit sphere:
`∫ ‖ψ_i‖⁴ = 2 / (N (N + 1))`. -/
theorem integral_norm_pow_four_coord_uniformSphereMeasure (i : ι) :
    ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1, ‖ψ.val.ofLp i‖ ^ 4
      ∂uniformSphereMeasure (EuclideanSpace ℂ ι) =
      2 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1)) := by
  classical
  have hN_pos : 0 < Fintype.card ι := Fintype.card_pos
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hN_pos) with h1 | hgt
  · have hN1 : Fintype.card ι = 1 := h1.symm
    have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hN1)
    have hconst : ∀ ψ : sphere (0 : EuclideanSpace ℂ ι) 1, ‖ψ.val.ofLp i‖ ^ 4 = 1 := fun ψ ↦ by
      have hnorm : ‖ψ.val‖ ^ 2 = 1 := by
        have hψ : ‖ψ.val‖ = 1 := by simp
        rw [hψ, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_subsingleton _ i] at hnorm
      have h4 : ‖ψ.val.ofLp i‖ ^ 4 = (‖ψ.val.ofLp i‖ ^ 2) ^ 2 := by ring
      rw [h4, hnorm, one_pow]
    simp_rw [hconst]
    have : Nontrivial (EuclideanSpace ℂ ι) := inferInstance
    simp [hN1]
    norm_num
  · -- For `2 ≤ N`, the squared norm `‖ψ_i‖²` has the `Beta(1, N - 1)` distribution.
    set s : Finset (ι ⊕ ι) := {Sum.inl i, Sum.inr i}
    have hs_ne : Sum.inl i ≠ Sum.inr i := Sum.inl_ne_inr
    have hs_card : s.card = 2 := by simp [s, hs_ne]
    have hs_nonempty : s.Nonempty := ⟨Sum.inl i, by simp [s]⟩
    have hsc_card : sᶜ.card = 2 * Fintype.card ι - 2 := by
      rw [Finset.card_compl, Fintype.card_sum, hs_card]
      omega
    have hsc_nonempty : sᶜ.Nonempty := Finset.card_pos.mp (by omega)
    have hbeta := map_sum_sq_uniformSphereMeasure (ι := ι ⊕ ι) hs_nonempty hsc_nonempty
    have hs_half : (s.card : ℝ) / 2 = 1 := by rw [hs_card]; norm_num
    have hsc_half : (sᶜ.card : ℝ) / 2 = (Fintype.card ι : ℝ) - 1 := by
      rw [hsc_card, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hs_half, hsc_half] at hbeta
    have hstep1 :
        ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1, ‖ψ.val.ofLp i‖ ^ 4
          ∂uniformSphereMeasure (EuclideanSpace ℂ ι) =
        ∫ u : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1,
          (∑ k ∈ s, (u.val k) ^ 2) ^ 2
          ∂uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι)) := by
      have h := integral_comp_linearIsometryEquiv (complexEuclideanToReal (ι := ι))
        (fun u : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1 ↦ (∑ k ∈ s, (u.val k) ^ 2) ^ 2)
        (by fun_prop)
      rw [← h]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ψ ↦ ?_)
      have hpair : ∑ k ∈ s, ((complexEuclideanToReal ψ.val) k) ^ 2 =
          (ψ.val.ofLp i).re ^ 2 + (ψ.val.ofLp i).im ^ 2 := by
        rw [Finset.sum_pair hs_ne]
        change (complexToRealEuclidean ι ψ.val.ofLp (Sum.inl i)) ^ 2 +
            (complexToRealEuclidean ι ψ.val.ofLp (Sum.inr i)) ^ 2 = _
        simp [complexToRealEuclidean_apply]
      have hsq : (ψ.val.ofLp i).re ^ 2 + (ψ.val.ofLp i).im ^ 2 = ‖ψ.val.ofLp i‖ ^ 2 := by
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      change ‖ψ.val.ofLp i‖ ^ 4 = (∑ k ∈ s, ((complexEuclideanToReal ψ.val) k) ^ 2) ^ 2
      rw [hpair, hsq]
      ring
    rw [hstep1]
    have hstep2 :
        ∫ u : sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1,
          (∑ k ∈ s, (u.val k) ^ 2) ^ 2
          ∂uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι)) =
        ∫ x : ℝ, x ^ 2 ∂ProbabilityTheory.betaMeasure 1 ((Fintype.card ι : ℝ) - 1) := by
      rw [← hbeta, integral_map (by fun_prop) (by fun_prop)]
    rw [hstep2]
    have hβ_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hgt
      linarith
    rw [integral_pow_betaMeasure_eq_prod zero_lt_one hβ_pos 2]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one]
    have hN0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN1 : (Fintype.card ι : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hN0, hN1]
    ring

/-- Cross quartic moment on the complex unit sphere: for `i ≠ j`,
`∫ ‖ψ_i‖² ‖ψ_j‖² = 1 / (N (N + 1))`. -/
theorem integral_norm_sq_mul_norm_sq_uniformSphereMeasure {i j : ι} (hij : i ≠ j) :
    ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1, ‖ψ.val.ofLp i‖ ^ 2 * ‖ψ.val.ofLp j‖ ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℂ ι) =
      1 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1)) := by
  classical
  have hconst : ∀ k ∈ Finset.univ.erase i,
      ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1, ‖ψ.val.ofLp i‖ ^ 2 * ‖ψ.val.ofLp k‖ ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℂ ι) =
      ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1, ‖ψ.val.ofLp i‖ ^ 2 * ‖ψ.val.ofLp j‖ ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℂ ι) := by
    intro k hk
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have h := integral_comp_linearIsometryEquiv (permEquiv (Equiv.swap j k))
      (fun ψ : sphere (0 : EuclideanSpace ℂ ι) 1 ↦ ‖ψ.val.ofLp i‖ ^ 2 * ‖ψ.val.ofLp j‖ ^ 2)
      (by fun_prop)
    have hfix : Equiv.swap j k i = i := Equiv.swap_apply_of_ne_of_ne hij hki.symm
    simpa [permEquiv, hfix] using h
  have hsum :
      ∑ k ∈ Finset.univ.erase i,
        ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1, ‖ψ.val.ofLp i‖ ^ 2 * ‖ψ.val.ofLp k‖ ^ 2
          ∂uniformSphereMeasure (EuclideanSpace ℂ ι) =
      ((Fintype.card ι : ℝ) - 1) / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1)) := by
    rw [← integral_finsetSum _ fun k _ ↦ integrable_sphere_of_continuous _ (by fun_prop)]
    have hpt : ∀ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
        ∑ k ∈ Finset.univ.erase i, ‖ψ.val.ofLp i‖ ^ 2 * ‖ψ.val.ofLp k‖ ^ 2 =
          ‖ψ.val.ofLp i‖ ^ 2 - ‖ψ.val.ofLp i‖ ^ 4 := fun ψ ↦ by
      rw [← Finset.mul_sum]
      have htot : ∑ k : ι, ‖ψ.val.ofLp k‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq]
        have hψ : ‖ψ.val‖ = 1 := by simp
        rw [hψ, one_pow]
      have herase : ∑ k ∈ Finset.univ.erase i, ‖ψ.val.ofLp k‖ ^ 2 = 1 - ‖ψ.val.ofLp i‖ ^ 2 := by
        have := Finset.add_sum_erase Finset.univ (fun k : ι ↦ ‖ψ.val.ofLp k‖ ^ 2)
          (Finset.mem_univ i)
        linarith
      rw [herase]
      ring
    simp_rw [hpt]
    rw [integral_sub (integrable_sphere_of_continuous _ (by fun_prop))
        (integrable_sphere_of_continuous _ (by fun_prop)),
      integral_norm_sq_coord_uniformSphereMeasure i,
      integral_norm_pow_four_coord_uniformSphereMeasure i]
    have hN0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hN1 : (Fintype.card ι : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hN0, hN1]
    ring
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, nsmul_eq_mul] at hsum
  have hN2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
  have hsub_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hN2
    linarith
  have hcast : ((Fintype.card ι - 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at hsum
  have hmul : ((Fintype.card ι : ℝ) - 1) *
      ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1, ‖ψ.val.ofLp i‖ ^ 2 * ‖ψ.val.ofLp j‖ ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℂ ι) =
      ((Fintype.card ι : ℝ) - 1) * (1 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1))) := by
    rw [hsum]; ring
  exact mul_left_cancel₀ hsub_pos.ne' hmul

/-- Complete quartic complex coordinate integral on the unit sphere (complex 2-design formula):
`∫ star(ψ_j) ψ_k ψ_l star(ψ_m) = (δ_{jk} δ_{lm} + δ_{jl} δ_{km}) / (N (N + 1))`. -/
theorem integral_quartic_coord_uniformSphereMeasure [DecidableEq ι] (j k l m : ι) :
    ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
      star (ψ.val.ofLp j) * ψ.val.ofLp k * ψ.val.ofLp l * star (ψ.val.ofLp m)
      ∂uniformSphereMeasure (EuclideanSpace ℂ ι) =
    (((if j = k ∧ l = m then (1 : ℂ) else 0) + (if j = l ∧ k = m then 1 else 0)) /
      (((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) : ℝ) : ℂ)) := by
  by_cases hpair : (j = k ∧ l = m) ∨ (j = l ∧ k = m)
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases hjl : j = l
      · subst hjl
        have hpt : ∀ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
            star (ψ.val.ofLp j) * ψ.val.ofLp j * ψ.val.ofLp j * star (ψ.val.ofLp j) =
              ((‖ψ.val.ofLp j‖ ^ 4 : ℝ) : ℂ) := fun ψ ↦ by
          have h1 : star (ψ.val.ofLp j) * ψ.val.ofLp j = ((‖ψ.val.ofLp j‖ ^ 2 : ℝ) : ℂ) := by
            change starRingEnd ℂ (ψ.val.ofLp j) * ψ.val.ofLp j = _
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          have h2 : ψ.val.ofLp j * star (ψ.val.ofLp j) = ((‖ψ.val.ofLp j‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, h1]
          calc star (ψ.val.ofLp j) * ψ.val.ofLp j * ψ.val.ofLp j * star (ψ.val.ofLp j)
              = (star (ψ.val.ofLp j) * ψ.val.ofLp j) * (ψ.val.ofLp j * star (ψ.val.ofLp j)) := by
                  ring
            _ = ((‖ψ.val.ofLp j‖ ^ 2 : ℝ) : ℂ) * ((‖ψ.val.ofLp j‖ ^ 2 : ℝ) : ℂ) := by rw [h1, h2]
            _ = ((‖ψ.val.ofLp j‖ ^ 4 : ℝ) : ℂ) := by push_cast; ring
        simp_rw [hpt]
        rw [integral_ofReal_sphere _ (integrable_sphere_of_continuous _ (by fun_prop)),
          integral_norm_pow_four_coord_uniformSphereMeasure j]
        simp only [and_self, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_ofNat]
        norm_num
      · have hpt : ∀ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
            star (ψ.val.ofLp j) * ψ.val.ofLp j * ψ.val.ofLp l * star (ψ.val.ofLp l) =
              ((‖ψ.val.ofLp j‖ ^ 2 * ‖ψ.val.ofLp l‖ ^ 2 : ℝ) : ℂ) := fun ψ ↦ by
          have h1 : star (ψ.val.ofLp j) * ψ.val.ofLp j = ((‖ψ.val.ofLp j‖ ^ 2 : ℝ) : ℂ) := by
            change starRingEnd ℂ (ψ.val.ofLp j) * ψ.val.ofLp j = _
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          have h2 : ψ.val.ofLp l * star (ψ.val.ofLp l) = ((‖ψ.val.ofLp l‖ ^ 2 : ℝ) : ℂ) := by
            change ψ.val.ofLp l * starRingEnd ℂ (ψ.val.ofLp l) = _
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          calc star (ψ.val.ofLp j) * ψ.val.ofLp j * ψ.val.ofLp l * star (ψ.val.ofLp l)
              = (star (ψ.val.ofLp j) * ψ.val.ofLp j) * (ψ.val.ofLp l * star (ψ.val.ofLp l)) := by
                  ring
            _ = ((‖ψ.val.ofLp j‖ ^ 2 * ‖ψ.val.ofLp l‖ ^ 2 : ℝ) : ℂ) := by
                  rw [h1, h2]; push_cast; ring
        simp_rw [hpt]
        rw [integral_ofReal_sphere _ (integrable_sphere_of_continuous _ (by fun_prop)),
          integral_norm_sq_mul_norm_sq_uniformSphereMeasure hjl]
        simp [hjl]
    · by_cases hjk : j = k
      · subst hjk
        have hpt : ∀ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
            star (ψ.val.ofLp j) * ψ.val.ofLp j * ψ.val.ofLp j * star (ψ.val.ofLp j) =
              ((‖ψ.val.ofLp j‖ ^ 4 : ℝ) : ℂ) := fun ψ ↦ by
          have h1 : star (ψ.val.ofLp j) * ψ.val.ofLp j = ((‖ψ.val.ofLp j‖ ^ 2 : ℝ) : ℂ) := by
            change starRingEnd ℂ (ψ.val.ofLp j) * ψ.val.ofLp j = _
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          have h2 : ψ.val.ofLp j * star (ψ.val.ofLp j) = ((‖ψ.val.ofLp j‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, h1]
          calc star (ψ.val.ofLp j) * ψ.val.ofLp j * ψ.val.ofLp j * star (ψ.val.ofLp j)
              = (star (ψ.val.ofLp j) * ψ.val.ofLp j) * (ψ.val.ofLp j * star (ψ.val.ofLp j)) := by
                  ring
            _ = ((‖ψ.val.ofLp j‖ ^ 2 : ℝ) : ℂ) * ((‖ψ.val.ofLp j‖ ^ 2 : ℝ) : ℂ) := by rw [h1, h2]
            _ = ((‖ψ.val.ofLp j‖ ^ 4 : ℝ) : ℂ) := by push_cast; ring
        simp_rw [hpt]
        rw [integral_ofReal_sphere _ (integrable_sphere_of_continuous _ (by fun_prop)),
          integral_norm_pow_four_coord_uniformSphereMeasure j]
        simp only [and_self, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_ofNat]
        norm_num
      · have hpt : ∀ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
            star (ψ.val.ofLp j) * ψ.val.ofLp k * ψ.val.ofLp j * star (ψ.val.ofLp k) =
              ((‖ψ.val.ofLp j‖ ^ 2 * ‖ψ.val.ofLp k‖ ^ 2 : ℝ) : ℂ) := fun ψ ↦ by
          have h1 : star (ψ.val.ofLp j) * ψ.val.ofLp j = ((‖ψ.val.ofLp j‖ ^ 2 : ℝ) : ℂ) := by
            change starRingEnd ℂ (ψ.val.ofLp j) * ψ.val.ofLp j = _
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          have h2 : ψ.val.ofLp k * star (ψ.val.ofLp k) = ((‖ψ.val.ofLp k‖ ^ 2 : ℝ) : ℂ) := by
            change ψ.val.ofLp k * starRingEnd ℂ (ψ.val.ofLp k) = _
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          calc star (ψ.val.ofLp j) * ψ.val.ofLp k * ψ.val.ofLp j * star (ψ.val.ofLp k)
              = (star (ψ.val.ofLp j) * ψ.val.ofLp j) * (ψ.val.ofLp k * star (ψ.val.ofLp k)) := by
                  ring
            _ = ((‖ψ.val.ofLp j‖ ^ 2 * ‖ψ.val.ofLp k‖ ^ 2 : ℝ) : ℂ) := by
                  rw [h1, h2]; push_cast; ring
        simp_rw [hpt]
        rw [integral_ofReal_sphere _ (integrable_sphere_of_continuous _ (by fun_prop)),
          integral_norm_sq_mul_norm_sq_uniformSphereMeasure hjk]
        simp [hjk]
  · -- Off-pairing case: some coordinate has nonzero phase weight `±1` or `±2`.
    push Not at hpair
    rcases hpair with ⟨hjk_lm, hjl_km⟩
    have hrhs :
        (((if j = k ∧ l = m then (1 : ℂ) else 0) + (if j = l ∧ k = m then 1 else 0)) /
          (((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) : ℝ) : ℂ)) = 0 := by
      have h1 : ¬(j = k ∧ l = m) := fun h ↦ hjk_lm h.1 h.2
      have h2 : ¬(j = l ∧ k = m) := fun h ↦ hjl_km h.1 h.2
      simp [h1, h2]
    rw [hrhs]
    -- Find a coordinate `a` with unbalanced multiplicity between `{k, l}` and `{j, m}`.
    set w : ι → ℤ := fun a ↦
      (if a = k then 1 else 0) + (if a = l then 1 else 0) -
        (if a = j then 1 else 0) - (if a = m then 1 else 0)
    have hex_a : ∃ a : ι, w a ≠ 0 := by
      by_contra hall
      push Not at hall
      have hj0 := hall j
      simp only [w, ↓reduceIte] at hj0
      by_cases hjk : j = k
      · subst hjk
        have hl0 := hall l
        simp only [w, ↓reduceIte] at hl0
        have hlm : l = m := by
          by_contra hlm
          simp [hlm] at hl0
        exact hjk_lm rfl hlm
      · by_cases hjl : j = l
        · subst hjl
          have hk0 := hall k
          simp only [w, ↓reduceIte] at hk0
          have hkm : k = m := by
            by_contra hkm
            simp [hkm] at hk0
          exact hjl_km rfl hkm
        · simp [hjk, hjl] at hj0
          omega
    obtain ⟨a, ha⟩ := hex_a
    set z : ℂ := Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)
    have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    set ε : ι → ℂ := fun x ↦ if x = a then z else 1
    have hε : ∀ x, ‖ε x‖ = 1 := fun x ↦ by
      by_cases hx : x = a <;> simp [ε, hx, hz_norm]
    have hinv := integral_comp_linearIsometryEquiv (phaseMulEquiv ε hε)
      (fun ψ : sphere (0 : EuclideanSpace ℂ ι) 1 ↦
        star (ψ.val.ofLp j) * ψ.val.ofLp k * ψ.val.ofLp l * star (ψ.val.ofLp m))
      (by fun_prop)
    set c : ℂ := star (ε j) * ε k * ε l * star (ε m)
    have hscale :
        ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
          star (ψ.val.ofLp j) * ψ.val.ofLp k * ψ.val.ofLp l * star (ψ.val.ofLp m)
          ∂uniformSphereMeasure (EuclideanSpace ℂ ι) =
        c * ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
          star (ψ.val.ofLp j) * ψ.val.ofLp k * ψ.val.ofLp l * star (ψ.val.ofLp m)
          ∂uniformSphereMeasure (EuclideanSpace ℂ ι) := by
      conv_lhs => rw [← hinv]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ψ ↦ ?_)
      have hcoord : ∀ x : ι,
          ((Subtype.map (phaseMulEquiv ε hε)
            (p := (· ∈ sphere (0 : EuclideanSpace ℂ ι) 1))
            (q := (· ∈ sphere (0 : EuclideanSpace ℂ ι) 1))
            (fun v hv ↦ by simpa using hv) ψ).val.ofLp x) =
            ε x * ψ.val.ofLp x := fun _ ↦ rfl
      simp only [hcoord, star_mul', c]
      ring
    -- Show `c = z ^ (w a)` and `c ≠ 1` since `w a ∈ {-2, -1, 1, 2}`.
    have hz_star : star z = z⁻¹ := by
      have hmul : star z * z = 1 := by
        change starRingEnd ℂ z * z = 1
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm]
        norm_num
      exact eq_inv_of_mul_eq_one_left hmul
    have hz_ne0 : z ≠ 0 := Complex.exp_ne_zero _
    have hc_eq : c = z ^ (w a) := by
      have hfac : ∀ x : ι, ε x = z ^ (if a = x then (1 : ℤ) else 0) := fun x ↦ by
        by_cases hx : x = a
        · subst hx; simp [ε]
        · simp [ε, hx, Ne.symm hx]
      have hfacs : ∀ x : ι, star (ε x) = z ^ (-(if a = x then (1 : ℤ) else 0)) := fun x ↦ by
        by_cases hx : x = a
        · subst hx; simp [ε, hz_star]
        · simp [ε, hx, Ne.symm hx]
      calc c = star (ε j) * ε k * ε l * star (ε m) := rfl
        _ = z ^ (-(if a = j then (1 : ℤ) else 0)) * z ^ (if a = k then (1 : ℤ) else 0) *
              z ^ (if a = l then (1 : ℤ) else 0) * z ^ (-(if a = m then (1 : ℤ) else 0)) := by
              rw [hfacs j, hfac k, hfac l, hfacs m]
        _ = z ^ (-(if a = j then (1 : ℤ) else 0) + (if a = k then 1 else 0) +
              (if a = l then 1 else 0) + -(if a = m then 1 else 0)) := by
              rw [← zpow_add₀ hz_ne0, ← zpow_add₀ hz_ne0, ← zpow_add₀ hz_ne0]
        _ = z ^ (w a) := by
              congr 1
              simp only [w]
              ring
    have hw_bounds : w a = 1 ∨ w a = 2 ∨ w a = -1 ∨ w a = -2 := by
      simp only [w] at ha ⊢
      split_ifs at ha ⊢ <;> omega
    have hc_ne_one : c ≠ 1 := by
      rw [hc_eq]
      have hz_re : z.re = 1 / 2 := by
        simpa [z, Real.cos_pi_div_three] using Complex.exp_ofReal_mul_I_re (Real.pi / 3)
      have hz_im : z.im = Real.sqrt 3 / 2 := by
        simpa [z, Real.sin_pi_div_three] using Complex.exp_ofReal_mul_I_im (Real.pi / 3)
      have hne1 : z ≠ 1 := by
        intro h
        have hre := congrArg Complex.re h
        rw [hz_re, Complex.one_re] at hre
        linarith
      have hne2 : z ^ (2 : ℤ) ≠ 1 := by
        rw [zpow_two]
        intro h
        have hre := congrArg Complex.re h
        simp only [Complex.mul_re, hz_re, hz_im, Complex.one_re] at hre
        have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        nlinarith
      rcases hw_bounds with h1 | h2 | hm1 | hm2
      · rw [h1, zpow_one]; exact hne1
      · rw [h2]; exact hne2
      · rw [hm1, _root_.zpow_neg_one]
        exact fun h ↦ hne1 (inv_eq_one.mp h)
      · rw [hm2, show (-2 : ℤ) = -(2 : ℤ) from rfl, _root_.zpow_neg]
        exact fun h ↦ hne2 (inv_eq_one.mp h)
    have hmul0 : (1 - c) *
        ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
          star (ψ.val.ofLp j) * ψ.val.ofLp k * ψ.val.ofLp l * star (ψ.val.ofLp m)
          ∂uniformSphereMeasure (EuclideanSpace ℂ ι) = 0 := by
      linear_combination hscale
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hc_ne_one.symm)

end QuarticMoments

section RiskFormula

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Complex 2-design integral formula for any matrix `W : Matrix ι ι ℂ` (on nonempty `ι`):
`∫ |⟨ψ | W | ψ⟩|² dψ = (Tr(W† W).re + |Tr(W)|²) / (N (N + 1))`. -/
theorem integral_norm_inner_sq_uniformSphereMeasure [Nonempty ι] (W : Matrix ι ι ℂ) :
    ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
      ‖inner ℂ ψ.val (W.toEuclideanLin ψ.val)‖ ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℂ ι) =
    ((Wᴴ * W).trace.re + ‖W.trace‖ ^ 2) /
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1)) := by
  set μ := uniformSphereMeasure (EuclideanSpace ℂ ι)
  -- Express `‖⟪ψ, W ψ⟫‖²` as a finite complex linear combination of quartic coordinate monomials.
  have hexpand : ∀ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
      ((‖inner ℂ ψ.val (W.toEuclideanLin ψ.val)‖ ^ 2 : ℝ) : ℂ) =
      ∑ j : ι, ∑ k : ι, ∑ l : ι, ∑ m : ι,
        (W j k * star (W l m)) *
          (star (ψ.val.ofLp j) * ψ.val.ofLp k * ψ.val.ofLp l * star (ψ.val.ofLp m)) := by
    intro ψ
    have hinner : inner ℂ ψ.val (W.toEuclideanLin ψ.val) =
        ∑ j : ι, ∑ k : ι, W j k * (star (ψ.val.ofLp j) * ψ.val.ofLp k) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_ofLp, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [mulVec, dotProduct, Finset.sum_mul, Pi.star_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hstar : star (inner ℂ ψ.val (W.toEuclideanLin ψ.val)) =
        ∑ l : ι, ∑ m : ι, star (W l m) * (ψ.val.ofLp l * star (ψ.val.ofLp m)) := by
      rw [hinner, star_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [star_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [star_mul', star_star]
    have hsq : ((‖inner ℂ ψ.val (W.toEuclideanLin ψ.val)‖ ^ 2 : ℝ) : ℂ) =
        inner ℂ ψ.val (W.toEuclideanLin ψ.val) *
          star (inner ℂ ψ.val (W.toEuclideanLin ψ.val)) := by
      change ((‖inner ℂ ψ.val (W.toEuclideanLin ψ.val)‖ ^ 2 : ℝ) : ℂ) =
        inner ℂ ψ.val (W.toEuclideanLin ψ.val) *
          starRingEnd ℂ (inner ℂ ψ.val (W.toEuclideanLin ψ.val))
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hsq, hstar, hinner]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hint_norm : Integrable (fun ψ : sphere (0 : EuclideanSpace ℂ ι) 1 ↦
      ‖inner ℂ ψ.val (W.toEuclideanLin ψ.val)‖ ^ 2) μ := by
    have hlin : Continuous (fun ψ : sphere (0 : EuclideanSpace ℂ ι) 1 ↦
        W.toEuclideanLin ψ.val) :=
      W.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_subtype_val
    exact integrable_sphere_of_continuous _ (by fun_prop)
  have hint_c :
      ((∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
        ‖inner ℂ ψ.val (W.toEuclideanLin ψ.val)‖ ^ 2 ∂μ : ℝ) : ℂ) =
      (((Wᴴ * W).trace + ((‖W.trace‖ ^ 2 : ℝ) : ℂ)) /
        (((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) : ℝ) : ℂ)) := by
    rw [← integral_ofReal_sphere _ hint_norm]
    simp_rw [hexpand]
    have hcont : ∀ (j k l m : ι),
        Integrable (fun ψ : sphere (0 : EuclideanSpace ℂ ι) 1 ↦
          (W j k * star (W l m)) *
            (star (ψ.val.ofLp j) * ψ.val.ofLp k * ψ.val.ofLp l * star (ψ.val.ofLp m))) μ :=
      fun j k l m ↦ integrable_sphere_of_continuous _ (by fun_prop)
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun m _ ↦ hcont j k l m]
    have hpull :
        ∑ j : ι, ∫ ψ, ∑ k : ι, ∑ l : ι, ∑ m : ι,
          (W j k * star (W l m)) *
            (star (ψ.val.ofLp j) * ψ.val.ofLp k * ψ.val.ofLp l * star (ψ.val.ofLp m)) ∂μ =
        ∑ j : ι, ∑ k : ι, ∑ l : ι, ∑ m : ι,
          (W j k * star (W l m)) *
            ((((if j = k ∧ l = m then (1 : ℂ) else 0) + (if j = l ∧ k = m then 1 else 0)) /
              (((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) : ℝ) : ℂ))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
        integrable_finsetSum _ fun m _ ↦ hcont j k l m]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun m _ ↦ hcont j k l m]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_finsetSum _ fun m _ ↦ hcont j k l m]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [integral_const_mul, integral_quartic_coord_uniformSphereMeasure]
    rw [hpull]
    set D : ℂ := (((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) : ℝ) : ℂ)
    have hsplit :
        ∑ j : ι, ∑ k : ι, ∑ l : ι, ∑ m : ι,
          (W j k * star (W l m)) *
            (((if j = k ∧ l = m then (1 : ℂ) else 0) + (if j = l ∧ k = m then 1 else 0)) / D) =
        (∑ j : ι, ∑ k : ι, ∑ l : ι, ∑ m : ι,
          W j k * star (W l m) * (if j = k ∧ l = m then (1 : ℂ) else 0) +
         ∑ j : ι, ∑ k : ι, ∑ l : ι, ∑ m : ι,
          W j k * star (W l m) * (if j = l ∧ k = m then (1 : ℂ) else 0)) / D := by
      simp_rw [mul_div_assoc', ← Finset.sum_div, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hsplit]
    congr 1
    have hterm1 :
        ∑ j : ι, ∑ k : ι, ∑ l : ι, ∑ m : ι,
          W j k * star (W l m) * (if j = k ∧ l = m then (1 : ℂ) else 0) =
        ((‖W.trace‖ ^ 2 : ℝ) : ℂ) := by
      have h1 :
          ∑ j : ι, ∑ k : ι, ∑ l : ι, ∑ m : ι,
            W j k * star (W l m) * (if j = k ∧ l = m then (1 : ℂ) else 0) =
          (∑ j : ι, W j j) * (∑ l : ι, star (W l l)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hk :
            ∑ k : ι, ∑ l : ι, ∑ m : ι,
              W j k * star (W l m) * (if j = k ∧ l = m then (1 : ℂ) else 0) =
            ∑ l : ι, ∑ m : ι,
              W j j * star (W l m) * (if l = m then (1 : ℂ) else 0) := by
          rw [Finset.sum_eq_single j]
          · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by simp
          · intro k _ hkj
            refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
            simp [Ne.symm hkj]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_eq_single l]
        · simp
        · intro m _ hml; simp [Ne.symm hml]
        · intro h; exact absurd (Finset.mem_univ l) h
      rw [h1, ← star_sum]
      change W.trace * starRingEnd ℂ W.trace = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hterm2 :
        ∑ j : ι, ∑ k : ι, ∑ l : ι, ∑ m : ι,
          W j k * star (W l m) * (if j = l ∧ k = m then (1 : ℂ) else 0) =
        (Wᴴ * W).trace := by
      have h2 :
          ∑ j : ι, ∑ k : ι, ∑ l : ι, ∑ m : ι,
            W j k * star (W l m) * (if j = l ∧ k = m then (1 : ℂ) else 0) =
          ∑ k : ι, ∑ j : ι, star (W j k) * W j k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single k]
          · simp [mul_comm]
          · intro m _ hmk; simp [Ne.symm hmk]
          · intro h; exact absurd (Finset.mem_univ k) h
        · intro l _ hlj
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          simp [Ne.symm hlj]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [h2, trace]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply]
    rw [hterm1, hterm2, add_comm]
  have hre := congrArg Complex.re hint_c
  simpa only [Complex.ofReal_re, Complex.div_ofReal_re, Complex.add_re] using hre

/-- Quantum risk expressed as `1 - ∫ |⟨ψ | U† V | ψ⟩|² dψ` (Section II.A, Eq. (5)). -/
theorem quantumRisk_eq_one_sub_integral [Nonempty ι] (U V : unitaryGroup ι ℂ) :
    quantumRisk U V =
      1 - ∫ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
        ‖inner ℂ ψ.val (applyUnitary (U⁻¹ * V) ψ.val)‖ ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℂ ι) := by
  rw [quantumRisk_eq_integral]
  have hpt : ∀ ψ : sphere (0 : EuclideanSpace ℂ ι) 1,
      loss (conjUnitary U (pureState ψ.val)) (conjUnitary V (pureState ψ.val)) =
        1 - ‖inner ℂ ψ.val (applyUnitary (U⁻¹ * V) ψ.val)‖ ^ 2 := fun ψ ↦
    loss_conjUnitary_pureState U V (by simp)
  simp_rw [hpt]
  have : Nontrivial (EuclideanSpace ℂ ι) := inferInstance
  have hcont : Continuous (fun ψ : sphere (0 : EuclideanSpace ℂ ι) 1 ↦
      ‖inner ℂ ψ.val (applyUnitary (U⁻¹ * V) ψ.val)‖ ^ 2) := by
    simp_rw [applyUnitary_eq_toEuclideanLin]
    have hlin : Continuous (fun ψ : sphere (0 : EuclideanSpace ℂ ι) 1 ↦
        ((U⁻¹ * V : unitaryGroup ι ℂ) : Matrix ι ι ℂ).toEuclideanLin ψ.val) :=
      (((U⁻¹ * V : unitaryGroup ι ℂ) :
        Matrix ι ι ℂ).toEuclideanLin.toContinuousLinearMap).continuous.comp continuous_subtype_val
    fun_prop
  rw [integral_sub (integrable_const (1 : ℝ)) (integrable_sphere_of_continuous _ hcont)]
  simp

/-- Closed-form Haar-averaged quantum risk formula (Section II.A, Eq. (6)):
`R_U(V) = 1 - (N + |Tr(U† V)|²) / (N (N + 1))`. -/
theorem quantumRisk_eq_one_sub_trace_sq [Nonempty ι] (U V : unitaryGroup ι ℂ) :
    quantumRisk U V =
      1 - ((Fintype.card ι : ℝ) +
          ‖((U⁻¹ * V : unitaryGroup ι ℂ) : Matrix ι ι ℂ).trace‖ ^ 2) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1)) := by
  rw [quantumRisk_eq_one_sub_integral]
  simp_rw [applyUnitary_eq_toEuclideanLin]
  have h := integral_norm_inner_sq_uniformSphereMeasure
    ((U⁻¹ * V : unitaryGroup ι ℂ) : Matrix ι ι ℂ)
  have hmul : ((U⁻¹ * V : unitaryGroup ι ℂ) : Matrix ι ι ℂ)ᴴ *
      ((U⁻¹ * V : unitaryGroup ι ℂ) : Matrix ι ι ℂ) = 1 :=
    mem_unitaryGroup_iff'.mp (U⁻¹ * V).2
  have htr : (((U⁻¹ * V : unitaryGroup ι ℂ) : Matrix ι ι ℂ)ᴴ *
      ((U⁻¹ * V : unitaryGroup ι ℂ) : Matrix ι ι ℂ)).trace.re = (Fintype.card ι : ℝ) := by
    rw [hmul, trace_one]
    simp
  rw [htr] at h
  exact congrArg (1 - ·) h

/-- For an `n`-qubit system (`N = 2 ^ n`), the quantum risk equals
`1 - (2^n + |Tr(U† V)|²) / (2^n (2^n + 1))`. -/
theorem quantumRisk_qubits_eq (n : ℕ) (U V : unitaryGroup (QubitBasis n) ℂ) :
    quantumRisk U V =
      1 - (((2 : ℝ) ^ n) +
          ‖((U⁻¹ * V : unitaryGroup (QubitBasis n) ℂ) :
            Matrix (QubitBasis n) (QubitBasis n) ℂ).trace‖ ^ 2) /
        (((2 : ℝ) ^ n) * (((2 : ℝ) ^ n) + 1)) := by
  rw [quantumRisk_eq_one_sub_trace_sq, card_qubitBasis]
  simp

/-- Quantum risk is always nonnegative. -/
theorem quantumRisk_nonneg (U V : unitaryGroup ι ℂ) : 0 ≤ quantumRisk U V := by
  rw [quantumRisk_eq_integral]
  exact integral_nonneg fun _ ↦ loss_nonneg _ _

/-- Universal upper bound on quantum risk: `R_U(V) ≤ 1 - 1 / (N + 1)` with equality iff
`Tr(U† V) = 0`. -/
theorem quantumRisk_le_worst_case [Nonempty ι] (U V : unitaryGroup ι ℂ) :
    quantumRisk U V ≤ 1 - 1 / ((Fintype.card ι : ℝ) + 1) := by
  rw [quantumRisk_eq_one_sub_trace_sq]
  have hN : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hN1 : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by linarith
  have hsq : 0 ≤ ‖((U⁻¹ * V : unitaryGroup ι ℂ) : Matrix ι ι ℂ).trace‖ ^ 2 := sq_nonneg _
  have hdiv : 1 / ((Fintype.card ι : ℝ) + 1) ≤
      ((Fintype.card ι : ℝ) +
        ‖((U⁻¹ * V : unitaryGroup ι ℂ) : Matrix ι ι ℂ).trace‖ ^ 2) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1)) := by
    rw [div_le_div_iff₀ hN1 (mul_pos hN hN1)]
    nlinarith
  linarith

/-- For any unitary matrix `W`, `‖Tr(W)‖ ≤ N`, with equality iff `W = e^{iθ} I`. -/
theorem norm_trace_unitary_le (W : unitaryGroup ι ℂ) :
    ‖(W : Matrix ι ι ℂ).trace‖ ≤ (Fintype.card ι : ℝ) := by
  calc ‖(W : Matrix ι ι ℂ).trace‖
      = ‖∑ i : ι, (W : Matrix ι ι ℂ) i i‖ := rfl
    _ ≤ ∑ i : ι, ‖(W : Matrix ι ι ℂ) i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcol : ∑ k : ι, ‖(W : Matrix ι ι ℂ) k i‖ ^ 2 = 1 := by
          have hmul := congrFun (congrFun (mem_unitaryGroup_iff'.mp W.2) i) i
          simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
            one_apply_eq] at hmul
          have hre := congrArg Complex.re hmul
          simp only [Complex.re_sum, Complex.one_re] at hre
          rw [← hre]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          change ‖(W : Matrix ι ι ℂ) k i‖ ^ 2 =
            (starRingEnd ℂ ((W : Matrix ι ι ℂ) k i) * (W : Matrix ι ι ℂ) k i).re
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow,
            ← Complex.ofReal_pow, Complex.ofReal_re]
        have hle : ‖(W : Matrix ι ι ℂ) i i‖ ^ 2 ≤ 1 := by
          rw [← hcol]
          exact Finset.single_le_sum (f := fun k : ι ↦ ‖(W : Matrix ι ι ℂ) k i‖ ^ 2)
            (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
        nlinarith [norm_nonneg ((W : Matrix ι ι ℂ) i i)]
    _ = (Fintype.card ι : ℝ) := by simp

/-- A unitary matrix `W` satisfies `‖Tr(W)‖ = N` if and only if `W = e^{iθ} I`. -/
theorem norm_trace_unitary_eq_card_iff [Nonempty ι] (W : unitaryGroup ι ℂ) :
    ‖(W : Matrix ι ι ℂ).trace‖ = (Fintype.card ι : ℝ) ↔
      EqUpToPhase (1 : unitaryGroup ι ℂ) W := by
  rw [eqUpToPhase_iff]
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro htr
    set c : ℂ := (W : Matrix ι ι ℂ).trace / (Fintype.card ι : ℂ)
    have hc_norm : ‖c‖ = 1 := by
      simp only [c, norm_div, Complex.norm_natCast, htr]
      exact div_self hN_pos.ne'
    have hc_mul : star c * (W : Matrix ι ι ℂ).trace = (Fintype.card ι : ℂ) := by
      have h1 : starRingEnd ℂ (W : Matrix ι ι ℂ).trace * (W : Matrix ι ι ℂ).trace =
          ((‖(W : Matrix ι ι ℂ).trace‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hN_c : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [c, star_div₀, RCLike.star_def, Complex.conj_natCast]
      rw [div_mul_eq_mul_div, h1, htr, Complex.ofReal_pow, Complex.ofReal_natCast]
      field_simp [hN_c]
    have hdiff_tr : (((W : Matrix ι ι ℂ) - c • (1 : Matrix ι ι ℂ))ᴴ *
        ((W : Matrix ι ι ℂ) - c • (1 : Matrix ι ι ℂ))).trace = 0 := by
      have hWW : (W : Matrix ι ι ℂ)ᴴ * (W : Matrix ι ι ℂ) = 1 := mem_unitaryGroup_iff'.mp W.2
      have hcc : star c * c = 1 := by
        change starRingEnd ℂ c * c = 1
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]
        norm_num
      have hcc' : c * star c = 1 := by rw [mul_comm, hcc]
      have htr_conj : (W : Matrix ι ι ℂ)ᴴ.trace = star (W : Matrix ι ι ℂ).trace := by
        simp [trace, diag_apply, conjTranspose_apply]
      have hmul_c : c * star (W : Matrix ι ι ℂ).trace = (Fintype.card ι : ℂ) := by
        have := congrArg star hc_mul
        simpa [mul_comm] using this
      simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, sub_mul, mul_sub,
        hWW, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul,
        trace_sub, trace_smul, trace_one, htr_conj, smul_eq_mul, hc_mul, hmul_c]
      linear_combination (Fintype.card ι : ℂ) * hcc'
    have hsum_zero : ∑ j : ι, ∑ i : ι, ‖((W : Matrix ι ι ℂ) - c • 1) i j‖ ^ 2 = 0 := by
      have hre := congrArg Complex.re hdiff_tr
      simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.zero_re,
        Complex.re_sum] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖((W : Matrix ι ι ℂ) - c • 1) i j‖ ^ 2 =
        (starRingEnd ℂ (((W : Matrix ι ι ℂ) - c • 1) i j) *
          ((W : Matrix ι ι ℂ) - c • 1) i j).re
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow,
        ← Complex.ofReal_pow, Complex.ofReal_re]
    have hW_eq : (W : Matrix ι ι ℂ) = c • (1 : Matrix ι ι ℂ) := by
      ext i j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦
        Finset.sum_nonneg fun i' _ ↦ sq_nonneg _)).mp hsum_zero j (Finset.mem_univ j)
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ ↦ sq_nonneg _)).mp hj i
        (Finset.mem_univ i)
      have h0 : ((W : Matrix ι ι ℂ) - c • 1) i j = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
      exact sub_eq_zero.mp h0
    obtain ⟨θ, hθ⟩ := exists_exp_mul_I_of_norm_eq_one hc_norm
    exact ⟨θ, by simpa [hθ] using hW_eq⟩
  · rintro ⟨θ, hθ⟩
    rw [hθ]
    simp [trace_smul, trace_one, Complex.norm_exp_ofReal_mul_I]

/-- Quantum risk vanishes if and only if `U` and `V` agree up to a global phase. -/
theorem quantumRisk_eq_zero_iff_eqUpToPhase [Nonempty ι] (U V : unitaryGroup ι ℂ) :
    quantumRisk U V = 0 ↔ EqUpToPhase U V := by
  rw [quantumRisk_eq_one_sub_trace_sq]
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hden_pos : (0 : ℝ) < (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) := by positivity
  have hzero_iff :
      1 - ((Fintype.card ι : ℝ) +
          ‖((U⁻¹ * V : unitaryGroup ι ℂ) : Matrix ι ι ℂ).trace‖ ^ 2) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1)) = 0 ↔
      ‖((U⁻¹ * V : unitaryGroup ι ℂ) : Matrix ι ι ℂ).trace‖ = (Fintype.card ι : ℝ) := by
    rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hden_pos.ne']
    constructor
    · intro h
      have hsq : ‖((U⁻¹ * V : unitaryGroup ι ℂ) : Matrix ι ι ℂ).trace‖ ^ 2 =
          (Fintype.card ι : ℝ) ^ 2 := by nlinarith
      nlinarith [norm_nonneg ((U⁻¹ * V : unitaryGroup ι ℂ) : Matrix ι ι ℂ).trace, hN_pos]
    · intro h
      rw [h]
      ring
  rw [hzero_iff, norm_trace_unitary_eq_card_iff, eqUpToPhase_iff, eqUpToPhase_iff]
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨θ, ?_⟩
    have hmul := congrArg ((U : Matrix ι ι ℂ) * ·) hθ
    have hUU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := mem_unitaryGroup_iff.mp U.2
    simpa [Submonoid.coe_mul, Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, hUU,
      Matrix.mul_smul] using hmul
  · rintro ⟨θ, hθ⟩
    refine ⟨θ, ?_⟩
    have hmul := congrArg ((U : Matrix ι ι ℂ)ᴴ * ·) hθ
    have hUU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := mem_unitaryGroup_iff'.mp U.2
    simpa [Submonoid.coe_mul, Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, hUU,
      Matrix.mul_smul] using hmul

/-- Equivalence between unitary learning sufficiency and unitary distinguishing up to global phase
(Section II.D, Remark 1, `main.tex:539`). -/
theorem isSufficientDataset_iff_distinguishesUnitaries [Nonempty ι] {t : ℕ}
    (ρ : Fin t → Matrix ι ι ℂ) :
    IsSufficientDataset ρ ↔ DistinguishesUnitaries ρ := by
  rw [isSufficientDataset_iff, distinguishesUnitaries_iff]
  constructor
  · intro hsuff W hW
    have hpt : PerfectTraining (1 : unitaryGroup ι ℂ) W ρ :=
      (perfectTraining_iff 1 W ρ).mpr fun j ↦ by rw [conjUnitary_one, hW j]
    exact (quantumRisk_eq_zero_iff_eqUpToPhase 1 W).mp (hsuff 1 W hpt)
  · intro hdist U V hpt
    have hW : ∀ j : Fin t, conjUnitary (U⁻¹ * V) (ρ j) = ρ j := fun j ↦
      (conjUnitary_eq_iff_inv_mul U V (ρ j)).mp ((perfectTraining_iff U V ρ).mp hpt j)
    obtain ⟨θ, hθ⟩ := (eqUpToPhase_iff 1 (U⁻¹ * V)).mp (hdist (U⁻¹ * V) hW)
    refine (quantumRisk_eq_zero_iff_eqUpToPhase U V).mpr ((eqUpToPhase_iff U V).mpr ⟨θ, ?_⟩)
    have hmul := congrArg ((U : Matrix ι ι ℂ) * ·) hθ
    have hUU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := mem_unitaryGroup_iff.mp U.2
    simpa [Submonoid.coe_mul, Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, hUU,
      Matrix.mul_smul] using hmul

/-- Formalization note witness (`main.tex:391, 401-402`): using the unnormalized squared trace norm
`‖U |ψ⟩⟨ψ| U† - V |ψ⟩⟨ψ| V†‖₁²` instead of the squared trace distance
`((1 / 2) ‖·‖₁)²` multiplies the average loss by `4`. For `n = 1`, `U = I`, and `V = Z`, the
unnormalized average equals `8 / 3`, whereas `1 - ∫ |⟨ψ | U† V | ψ⟩|² dψ = 2 / 3`. -/
theorem unnormalized_traceNorm_sq_ne_quantumRisk :
    ∃ U V : unitaryGroup (QubitBasis 1) ℂ,
      (∫ ψ : sphere (0 : EuclideanSpace ℂ (QubitBasis 1)) 1,
        (conjUnitary U (pureState ψ.val) - conjUnitary V (pureState ψ.val)).traceNorm ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℂ (QubitBasis 1))) ≠
      1 - ∫ ψ : sphere (0 : EuclideanSpace ℂ (QubitBasis 1)) 1,
        ‖inner ℂ ψ.val (applyUnitary (U⁻¹ * V) ψ.val)‖ ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℂ (QubitBasis 1)) := by
  let zMat : Matrix (QubitBasis 1) (QubitBasis 1) ℂ :=
    diagonal fun b ↦ if b 0 then (-1 : ℂ) else 1
  have hz_mem : zMat ∈ unitaryGroup (QubitBasis 1) ℂ := by
    rw [Matrix.diagonal_mem_unitary]
    rw [Unitary.mem_iff]
    constructor <;>
    · ext b
      by_cases hb : b 0 <;> simp [hb]
  let Z : unitaryGroup (QubitBasis 1) ℂ := ⟨zMat, hz_mem⟩
  refine ⟨1, Z, ?_⟩
  have hpt : ∀ ψ : sphere (0 : EuclideanSpace ℂ (QubitBasis 1)) 1,
      (conjUnitary (1 : unitaryGroup (QubitBasis 1) ℂ) (pureState ψ.val) -
        conjUnitary Z (pureState ψ.val)).traceNorm ^ 2 =
      4 * loss (conjUnitary (1 : unitaryGroup (QubitBasis 1) ℂ) (pureState ψ.val))
        (conjUnitary Z (pureState ψ.val)) := fun ψ ↦ by
    rw [loss_eq_traceDistance_sq, traceDistance]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, ← quantumRisk_eq_integral, ← quantumRisk_eq_one_sub_integral]
  have htr : ((1⁻¹ * Z : unitaryGroup (QubitBasis 1) ℂ) :
      Matrix (QubitBasis 1) (QubitBasis 1) ℂ).trace = 0 := by
    have h1 : (1⁻¹ * Z : unitaryGroup (QubitBasis 1) ℂ) = Z := by simp
    rw [h1]
    simp only [Z, zMat, trace_diagonal]
    have hsum : ∑ x : QubitBasis 1, (if x 0 then (-1 : ℂ) else 1) =
        ∑ b : Bool, (if b then (-1 : ℂ) else 1) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ (fun x ↦ rfl)
    rw [hsum]
    norm_num
  have hr : quantumRisk (1 : unitaryGroup (QubitBasis 1) ℂ) Z = 2 / 3 := by
    rw [quantumRisk_qubits_eq, htr]
    norm_num
  rw [hr]
  norm_num

end RiskFormula

end Papers.arxiv_2203_00546
