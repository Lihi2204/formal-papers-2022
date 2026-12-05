module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2206_08815.CorrelationFunctions

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Disc Particle Count, Marginal Integration, and Expected-Count Correlation Integrals

This module formalizes under standard Lean axioms the finite-$N$ particle-count random variable
$\mathcal{N}_a$, the probabilistic expected counts and variances $E_N^{(\beta)}(a)$ and
$V_N^{(\beta)}(a)$, permutation invariance and marginalization of the $\beta = 2, 4$ Gibbs
weights, and the $1$-point correlation-integral formulas for $E_N^{(2)}(a)$ and
$E_N^{(4)}(a)$.

## Main declarations

- `Papers.arxiv_2206_08815.discCount`, `Papers.arxiv_2206_08815.complexExpectedCount`,
  `Papers.arxiv_2206_08815.symplecticExpectedCount`,
  `Papers.arxiv_2206_08815.complexNumberVariance`,
  `Papers.arxiv_2206_08815.symplecticNumberVariance`
- `Papers.arxiv_2206_08815.complexGibbsWeight_comp_perm`,
  `Papers.arxiv_2206_08815.symplecticGibbsWeight_comp_perm`
- `Papers.arxiv_2206_08815.integral_two_coord_marginal`,
  `Papers.arxiv_2206_08815.complexExpectedCount_eq_integral_corrFun`,
  `Papers.arxiv_2206_08815.symplecticExpectedCount_eq_integral_corrFun`

## Source correspondence

- `ABEv2.tex`, Section 1.1 (`\eqref{EN VN}`, lines 367–375) and
  Section 2.2 (`\eqref{EN}`, lines 967–995).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped Real ENNReal ComplexConjugate

namespace Papers.arxiv_2206_08815

/-! ### 1. Disc particle count, mean $E_N^{(\beta)}(a)$, and variance $V_N^{(\beta)}(a)$ -/

/-- Number of particles $\mathcal{N}_a(z) = \sum_{i=1}^N \mathbf{1}_{\{\|z_i\| < a\}}$ lying in
the open centered disc $D_a = \{w \in \mathbb{C} : \|w\| < a\}$. -/
def discCount (N : ℕ) (a : ℝ) (z : Fin N → ℂ) : ℝ :=
  ∑ i : Fin N, if ‖z i‖ < a then 1 else 0

theorem discCount_def (N : ℕ) (a : ℝ) :
    discCount N a = fun z ↦ ∑ i : Fin N, if ‖z i‖ < a then 1 else 0 := by rfl

@[simp, grind =]
theorem discCount_apply (N : ℕ) (a : ℝ) (z : Fin N → ℂ) :
    discCount N a z = ∑ i : Fin N, if ‖z i‖ < a then 1 else 0 := by rfl

/-- Cardinality representation of `discCount`. -/
theorem discCount_eq_card_filter (N : ℕ) (a : ℝ) (z : Fin N → ℂ) :
    discCount N a z = ((Finset.univ.filter fun i : Fin N ↦ ‖z i‖ < a).card : ℝ) := by
  rw [discCount_apply, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp

theorem discCount_nonneg (N : ℕ) (a : ℝ) (z : Fin N → ℂ) : 0 ≤ discCount N a z :=
  Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num

theorem discCount_le_natCast (N : ℕ) (a : ℝ) (z : Fin N → ℂ) : discCount N a z ≤ (N : ℝ) := by
  calc
    discCount N a z ≤ ∑ _i : Fin N, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
    _ = (N : ℝ) := by simp

theorem measurable_discCount (N : ℕ) (a : ℝ) : Measurable (discCount N a) := by
  rw [discCount_def]
  refine Finset.measurable_sum _ fun i _ ↦ Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_Iio.preimage (continuous_norm.comp (continuous_apply i)).measurable

/-- On any finite measure space, `discCount N a` belongs to $L^p$ for every $p \in [0, \infty]$. -/
theorem memLp_discCount (N : ℕ) (a : ℝ) (p : ℝ≥0∞) (μ : Measure (Fin N → ℂ))
    [IsFiniteMeasure μ] : MemLp (discCount N a) p μ :=
  MemLp.of_bound (measurable_discCount N a).aestronglyMeasurable (N : ℝ)
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (discCount_nonneg N a z)]
      exact discCount_le_natCast N a z)

/-- Expected particle count $E_N^{(2)}(a) = \mathbb{E}_N^{(2)}[\mathcal{N}_a]$ in the disc $D_a$
under `complexCoulombMeasure` (`\eqref{EN VN}`). -/
def complexExpectedCount (N : ℕ) (g : ℝ → EReal) (a : ℝ) : ℝ :=
  ∫ z, discCount N a z ∂complexCoulombMeasure N g

theorem complexExpectedCount_def (N : ℕ) (g : ℝ → EReal) (a : ℝ) :
    complexExpectedCount N g a = ∫ z, discCount N a z ∂complexCoulombMeasure N g := by rfl

/-- Expected particle count $E_N^{(4)}(a) = \mathbb{E}_N^{(4)}[\mathcal{N}_a]$ in the disc $D_a$
under `symplecticCoulombMeasure` (`\eqref{EN VN}`). -/
def symplecticExpectedCount (N : ℕ) (g : ℝ → EReal) (a : ℝ) : ℝ :=
  ∫ z, discCount N a z ∂symplecticCoulombMeasure N g

theorem symplecticExpectedCount_def (N : ℕ) (g : ℝ → EReal) (a : ℝ) :
    symplecticExpectedCount N g a = ∫ z, discCount N a z ∂symplecticCoulombMeasure N g := by rfl

/-- Number variance $V_N^{(2)}(a) = \mathrm{Var}_N^{(2)}(\mathcal{N}_a)$ in the disc $D_a$ under
`complexCoulombMeasure` (`\eqref{EN VN}`). -/
def complexNumberVariance (N : ℕ) (g : ℝ → EReal) (a : ℝ) : ℝ :=
  ProbabilityTheory.variance (discCount N a) (complexCoulombMeasure N g)

theorem complexNumberVariance_def (N : ℕ) (g : ℝ → EReal) (a : ℝ) :
    complexNumberVariance N g a =
      ProbabilityTheory.variance (discCount N a) (complexCoulombMeasure N g) := by rfl

/-- Number variance $V_N^{(4)}(a) = \mathrm{Var}_N^{(4)}(\mathcal{N}_a)$ in the disc $D_a$ under
`symplecticCoulombMeasure` (`\eqref{EN VN}`). -/
def symplecticNumberVariance (N : ℕ) (g : ℝ → EReal) (a : ℝ) : ℝ :=
  ProbabilityTheory.variance (discCount N a) (symplecticCoulombMeasure N g)

theorem symplecticNumberVariance_def (N : ℕ) (g : ℝ → EReal) (a : ℝ) :
    symplecticNumberVariance N g a =
      ProbabilityTheory.variance (discCount N a) (symplecticCoulombMeasure N g) := by rfl

/-! ### 2. Permutation symmetry and marginalization (`\eqref{EN}`) -/

private theorem prod_Iio_comp_perm {N : ℕ} (G : ℂ → ℂ → ℝ) (hG_nn : ∀ u v, 0 ≤ G u v)
    (hG_symm : ∀ u v, G u v = G v u) (z : Fin N → ℂ) (σ : Equiv.Perm (Fin N)) :
    (∏ j : Fin N, ∏ k ∈ Finset.Iio j, G (z (σ j)) (z (σ k))) =
      ∏ j : Fin N, ∏ k ∈ Finset.Iio j, G (z j) (z k) := by
  have hsq (w : Fin N → ℂ) :
      (∏ j : Fin N, ∏ k ∈ Finset.Iio j, G (w j) (w k)) ^ 2 =
        ∏ j : Fin N, ∏ k ∈ Finset.univ.erase j, G (w j) (w k) := by
    have herase (j : Fin N) : Finset.univ.erase j = Finset.Iio j ∪ Finset.Ioi j := by
      ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Iio, Finset.mem_Ioi, ne_iff_lt_or_gt]
    have hdisj (j : Fin N) : Disjoint (Finset.Iio j) (Finset.Ioi j) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦
        lt_asymm (Finset.mem_Iio.mp hk1) (Finset.mem_Ioi.mp hk2)
    have hprod_split :
        (∏ j : Fin N, ∏ k ∈ Finset.univ.erase j, G (w j) (w k)) =
          (∏ j : Fin N, ∏ k ∈ Finset.Iio j, G (w j) (w k)) *
            ∏ j : Fin N, ∏ k ∈ Finset.Ioi j, G (w j) (w k) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [herase j, Finset.prod_union (hdisj j)]
    have hswap :
        (∏ j : Fin N, ∏ k ∈ Finset.Ioi j, G (w j) (w k)) =
          ∏ k : Fin N, ∏ j ∈ Finset.Iio k, G (w k) (w j) := by
      rw [Finset.prod_sigma', Finset.prod_sigma']
      refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨j, k⟩ hp; simpa using hp
      · rintro ⟨j₁, k₁⟩ _ ⟨j₂, k₂⟩ _ hEq; cases hEq; rfl
      · rintro ⟨k, j⟩ hp; exact ⟨⟨j, k⟩, by simpa using hp, rfl⟩
      · rintro ⟨j, k⟩ _; exact hG_symm (w j) (w k)
    rw [hprod_split, hswap, sq]
  have hnn (w : Fin N → ℂ) : 0 ≤ ∏ j : Fin N, ∏ k ∈ Finset.Iio j, G (w j) (w k) :=
    Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hG_nn _ _
  refine (sq_eq_sq₀ (hnn (z ∘ σ)) (hnn z)).mp ?_
  rw [hsq (z ∘ σ), hsq z]
  dsimp only [Function.comp_apply]
  calc
    (∏ j : Fin N, ∏ k ∈ Finset.univ.erase j, G (z (σ j)) (z (σ k))) =
        ∏ j : Fin N, ∏ k ∈ Finset.univ.erase (σ j), G (z (σ j)) (z k) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      refine Finset.prod_bij (fun k _ ↦ σ k) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_
        (fun _ _ ↦ rfl)
      · intro k hk
        exact Finset.mem_erase.mpr ⟨σ.injective.ne (Finset.mem_erase.mp hk).1, Finset.mem_univ _⟩
      · intro k' hk'
        refine ⟨σ.symm k', ?_, σ.apply_symm_apply k'⟩
        refine Finset.mem_erase.mpr ⟨fun hEq ↦ (Finset.mem_erase.mp hk').1 ?_, Finset.mem_univ _⟩
        rw [← σ.apply_symm_apply k', hEq]
    _ = ∏ j : Fin N, ∏ k ∈ Finset.univ.erase j, G (z j) (z k) :=
      Equiv.prod_comp σ (fun j ↦ ∏ k ∈ Finset.univ.erase j, G (z j) (z k))

/-- Permutation invariance of the planar complex ($\beta = 2$) Gibbs weight. -/
theorem complexGibbsWeight_comp_perm (N : ℕ) (g : ℝ → EReal) (z : Fin N → ℂ)
    (σ : Equiv.Perm (Fin N)) :
    complexGibbsWeight N g (z ∘ σ) = complexGibbsWeight N g z := by
  rw [complexGibbsWeight_def, complexGibbsWeight_def]
  congr 1
  · exact prod_Iio_comp_perm (fun u v ↦ ‖u - v‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (fun u v ↦ by rw [norm_sub_rev]) z σ
  · exact Equiv.prod_comp σ (fun j ↦ boltzmannWeight N g (z j))

/-- Permutation invariance of the planar symplectic ($\beta = 4$) Gibbs weight. -/
theorem symplecticGibbsWeight_comp_perm (N : ℕ) (g : ℝ → EReal) (z : Fin N → ℂ)
    (σ : Equiv.Perm (Fin N)) :
    symplecticGibbsWeight N g (z ∘ σ) = symplecticGibbsWeight N g z := by
  rw [symplecticGibbsWeight_def, symplecticGibbsWeight_def]
  congr 1
  · refine prod_Iio_comp_perm (fun u v ↦ ‖u - v‖ ^ 2 * ‖u - starRingEnd ℂ v‖ ^ 2)
      (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun u v ↦ ?_) z σ
    have hconj : ‖u - starRingEnd ℂ v‖ = ‖v - starRingEnd ℂ u‖ := by
      calc
        ‖u - starRingEnd ℂ v‖ = ‖starRingEnd ℂ (u - starRingEnd ℂ v)‖ :=
          (RCLike.norm_conj _).symm
        _ = ‖v - starRingEnd ℂ u‖ := by rw [map_sub, starRingEnd_self_apply, norm_sub_rev]
    rw [norm_sub_rev u v, hconj]
  · exact Equiv.prod_comp σ (fun j ↦ ‖z j - starRingEnd ℂ (z j)‖ ^ 2 * boltzmannWeight N g (z j))

private theorem integral_perm_invariant {N : ℕ} {W : (Fin N → ℂ) → ℝ}
    (hW_perm : ∀ (σ : Equiv.Perm (Fin N)) (z : Fin N → ℂ), W (z ∘ σ) = W z) (Z : ℝ)
    (φ : (Fin N → ℂ) → ℝ) (σ : Equiv.Perm (Fin N)) :
    ∫ z, (W z / Z) * φ (z ∘ σ) ∂configAreaMeasure N =
      ∫ z, (W z / Z) * φ z ∂configAreaMeasure N := by
  let e : (Fin N → ℂ) ≃ᵐ (Fin N → ℂ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) σ
  have hmp : MeasurePreserving e (configAreaMeasure N) (configAreaMeasure N) := by
    rw [configAreaMeasure_def]
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin N ↦ planarAreaMeasure) σ
  have he_symm (z : Fin N → ℂ) : e.symm z = z ∘ σ := by
    ext i; simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [← hmp.symm.integral_comp e.symm.measurableEmbedding (fun z ↦ (W z / Z) * φ z)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [he_symm z, hW_perm σ z]

private theorem measurable_discInd {N : ℕ} (a : ℝ) (i : Fin N) :
    Measurable fun z : Fin N → ℂ ↦ if ‖z i‖ < a then (1 : ℝ) else 0 :=
  Measurable.ite
    (measurableSet_Iio.preimage (continuous_norm.comp (continuous_apply i)).measurable)
    measurable_const measurable_const

theorem integrable_gibbs_mul_discInd {N : ℕ} {W : (Fin N → ℂ) → ℝ}
    (hW_int : Integrable W (configAreaMeasure N)) (Z a : ℝ) (i : Fin N) :
    Integrable (fun z : Fin N → ℂ ↦ (W z / Z) * (if ‖z i‖ < a then 1 else 0))
      (configAreaMeasure N) := by
  have h := Integrable.bdd_mul (hW_int.div_const Z)
    (measurable_discInd a i).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by split_ifs <;> norm_num :
      ∀ᵐ z ∂configAreaMeasure N, ‖if ‖z i‖ < a then (1 : ℝ) else 0‖ ≤ (1 : ℝ))
  simpa only [mul_comm] using h

theorem integrable_gibbs_mul_two_discInd {N : ℕ} {W : (Fin N → ℂ) → ℝ}
    (hW_int : Integrable W (configAreaMeasure N)) (Z a : ℝ) (i j : Fin N) :
    Integrable (fun z : Fin N → ℂ ↦
      (W z / Z) * ((if ‖z i‖ < a then 1 else 0) * (if ‖z j‖ < a then 1 else 0)))
      (configAreaMeasure N) := by
  let φ : (Fin N → ℂ) → ℝ := fun z ↦
    (if ‖z i‖ < a then (1 : ℝ) else 0) * (if ‖z j‖ < a then 1 else 0)
  have hφ_meas : AEStronglyMeasurable φ (configAreaMeasure N) :=
    ((measurable_discInd a i).mul (measurable_discInd a j)).aestronglyMeasurable
  have h := Integrable.bdd_mul (hW_int.div_const Z) hφ_meas
    (ae_of_all _ fun z ↦ show ‖φ z‖ ≤ (1 : ℝ) by dsimp only [φ]; split_ifs <;> norm_num)
  simpa only [φ, mul_comm] using h

private theorem integral_one_coord_marginal {N : ℕ} (hN : 1 ≤ N) {W : (Fin N → ℂ) → ℝ}
    (hW_perm : ∀ (σ : Equiv.Perm (Fin N)) (z : Fin N → ℂ), W (z ∘ σ) = W z)
    (hW_int : Integrable W (configAreaMeasure N)) (Z : ℝ) (a : ℝ) (i : Fin N) :
    ∫ z, (W z / Z) * (if ‖z i‖ < a then 1 else 0) ∂configAreaMeasure N =
      ∫ u in {z : ℂ | ‖z‖ < a},
        (∫ v : Fin (N - 1) → ℂ,
          W (Fin.append ![u] v ∘ Fin.cast (Nat.add_sub_of_le hN).symm) / Z
          ∂configAreaMeasure (N - 1)) ∂planarAreaMeasure := by
  let i0 : Fin N := ⟨0, hN⟩
  have hperm := integral_perm_invariant hW_perm Z
    (fun z : Fin N → ℂ ↦ if ‖z i0‖ < a then (1 : ℝ) else 0) (Equiv.swap i0 i)
  have hσ0 (z : Fin N → ℂ) : (z ∘ Equiv.swap i0 i) i0 = z i := by simp
  simp_rw [hσ0] at hperm
  rw [hperm]
  have hcast : (N - 1) + 1 = N := by omega
  let ec : (Fin N → ℂ) ≃ᵐ (Fin ((N - 1) + 1) → ℂ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (finCongr hcast.symm)
  let es := MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((N - 1) + 1) ↦ ℂ) 0
  let e := ec.trans es
  have hmp : MeasurePreserving e (configAreaMeasure N)
      (planarAreaMeasure.prod (configAreaMeasure (N - 1))) := by
    rw [configAreaMeasure_def, configAreaMeasure_def]
    exact (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin ((N - 1) + 1) ↦ planarAreaMeasure) 0).comp
      (MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin ((N - 1) + 1) ↦ planarAreaMeasure) (finCongr hcast.symm))
  let F : (Fin N → ℂ) → ℝ := fun z ↦ (W z / Z) * (if ‖z i0‖ < a then 1 else 0)
  have hint_prod : Integrable (F ∘ e.symm) (planarAreaMeasure.prod (configAreaMeasure (N - 1))) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (integrable_gibbs_mul_discInd hW_int Z a i0)
  have hpoint (u : ℂ) (v : Fin (N - 1) → ℂ) :
      e.symm (u, v) = Fin.append ![u] v ∘ Fin.cast (Nat.add_sub_of_le hN).symm := by
    ext j
    have hj := j.isLt
    have hes : es.symm (u, v) = Fin.cons (α := fun _ ↦ ℂ) u v := by
      simp [es, MeasurableEquiv.piFinSuccAbove_symm_apply]
    dsimp only [e, MeasurableEquiv.trans_symm, Function.comp_apply]
    rw [MeasurableEquiv.trans_apply, hes]
    have hec (w : Fin ((N - 1) + 1) → ℂ) : ec.symm w j = w ⟨j.1, by omega⟩ := by
      change (Equiv.piCongrLeft (fun _ ↦ ℂ) (finCongr hcast.symm)).symm w j = w ⟨j.1, by omega⟩
      rw [Equiv.piCongrLeft_symm_apply]
      exact congrArg w (Fin.ext rfl)
    rw [hec]
    by_cases hj0 : j.1 = 0
    · have h1 : Fin.cast (Nat.add_sub_of_le hN).symm j = Fin.castAdd (N - 1) 0 := Fin.ext hj0
      have h0eq : (⟨j.1, by omega⟩ : Fin ((N - 1) + 1)) = 0 := Fin.ext hj0
      rw [h1, Fin.append_left, h0eq]; rfl
    · let r : Fin (N - 1) := ⟨j.1 - 1, by omega⟩
      have h1 : Fin.cast (Nat.add_sub_of_le hN).symm j = Fin.natAdd 1 r :=
        Fin.ext (by dsimp [r]; omega)
      have hjeq : (⟨j.1, by omega⟩ : Fin ((N - 1) + 1)) = r.succ :=
        Fin.ext (by dsimp [r]; omega)
      rw [h1, Fin.append_right, hjeq, Fin.cons_succ]
  change ∫ z, F z ∂configAreaMeasure N = _
  rw [← hmp.symm.integral_comp e.symm.measurableEmbedding F]
  change ∫ p : ℂ × (Fin (N - 1) → ℂ), (F ∘ e.symm) p
    ∂planarAreaMeasure.prod (configAreaMeasure (N - 1)) = _
  rw [integral_prod (F ∘ e.symm) hint_prod]
  have hinner (u : ℂ) :
      (∫ v : Fin (N - 1) → ℂ, (F ∘ e.symm) (u, v) ∂configAreaMeasure (N - 1)) =
        ({z : ℂ | ‖z‖ < a}).indicator
          (fun w ↦ ∫ v : Fin (N - 1) → ℂ,
            W (Fin.append ![w] v ∘ Fin.cast (Nat.add_sub_of_le hN).symm) / Z
            ∂configAreaMeasure (N - 1)) u := by
    have hval (v : Fin (N - 1) → ℂ) :
        (F ∘ e.symm) (u, v) =
          (if ‖u‖ < a then (1 : ℝ) else 0) *
            (W (Fin.append ![u] v ∘ Fin.cast (Nat.add_sub_of_le hN).symm) / Z) := by
      dsimp only [Function.comp_apply, F]
      rw [hpoint u v]
      have hi0 : (Fin.append ![u] v ∘ Fin.cast (Nat.add_sub_of_le hN).symm) i0 = u := by
        have hc : Fin.cast (Nat.add_sub_of_le hN).symm i0 = Fin.castAdd (N - 1) 0 := Fin.ext rfl
        rw [Function.comp_apply, hc, Fin.append_left]; rfl
      rw [hi0, mul_comm]
    simp_rw [hval, integral_const_mul]
    by_cases hu : ‖u‖ < a <;> simp [hu]
  simp_rw [hinner]
  exact integral_indicator (measurableSet_Iio.preimage continuous_norm.measurable)

theorem integral_two_coord_marginal {N : ℕ} (hN : 2 ≤ N) {W : (Fin N → ℂ) → ℝ}
    (hW_perm : ∀ (σ : Equiv.Perm (Fin N)) (z : Fin N → ℂ), W (z ∘ σ) = W z)
    (hW_int : Integrable W (configAreaMeasure N)) (Z : ℝ) (a : ℝ) {i j : Fin N} (hij : i ≠ j) :
    ∫ z, (W z / Z) * ((if ‖z i‖ < a then 1 else 0) * (if ‖z j‖ < a then 1 else 0))
        ∂configAreaMeasure N =
      ∫ u in {z : ℂ | ‖z‖ < a}, ∫ w in {z : ℂ | ‖z‖ < a},
        (∫ r : Fin (N - 2) → ℂ,
          W (Fin.append ![u, w] r ∘ Fin.cast (Nat.add_sub_of_le hN).symm) / Z
          ∂configAreaMeasure (N - 2)) ∂planarAreaMeasure ∂planarAreaMeasure := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let τ₁ : Equiv.Perm (Fin N) := Equiv.swap i0 i
  let k : Fin N := τ₁.symm j
  have hk0 : k ≠ i0 := fun hEq ↦ hij (by
    have h1 : τ₁ k = j := τ₁.apply_symm_apply j
    rw [hEq, Equiv.swap_apply_left] at h1
    exact h1)
  let σ : Equiv.Perm (Fin N) := τ₁ * Equiv.swap i1 k
  have hσ0 : σ i0 = i := by
    have h01 : i0 ≠ i1 := Fin.ne_of_val_ne (by dsimp [i0, i1]; omega)
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 hk0.symm, Equiv.swap_apply_left]
  have hσ1 : σ i1 = j := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact τ₁.apply_symm_apply j
  have hperm := integral_perm_invariant hW_perm Z
    (fun z : Fin N → ℂ ↦ (if ‖z i0‖ < a then (1 : ℝ) else 0) * (if ‖z i1‖ < a then 1 else 0)) σ
  have hσ_eval (z : Fin N → ℂ) :
      (if ‖(z ∘ σ) i0‖ < a then (1 : ℝ) else 0) * (if ‖(z ∘ σ) i1‖ < a then 1 else 0) =
        (if ‖z i‖ < a then 1 else 0) * (if ‖z j‖ < a then 1 else 0) := by
    simp [Function.comp_apply, hσ0, hσ1]
  simp_rw [hσ_eval] at hperm
  rw [hperm]
  have hcast1 : (N - 1) + 1 = N := by omega
  let ec1 : (Fin N → ℂ) ≃ᵐ (Fin ((N - 1) + 1) → ℂ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (finCongr hcast1.symm)
  let es1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((N - 1) + 1) ↦ ℂ) 0
  let e1 := ec1.trans es1
  have hmp1 : MeasurePreserving e1 (configAreaMeasure N)
      (planarAreaMeasure.prod (configAreaMeasure (N - 1))) := by
    rw [configAreaMeasure_def, configAreaMeasure_def]
    exact (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin ((N - 1) + 1) ↦ planarAreaMeasure) 0).comp
      (MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin ((N - 1) + 1) ↦ planarAreaMeasure) (finCongr hcast1.symm))
  have hcast2 : (N - 2) + 1 = N - 1 := by omega
  let ec2 : (Fin (N - 1) → ℂ) ≃ᵐ (Fin ((N - 2) + 1) → ℂ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (finCongr hcast2.symm)
  let es2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((N - 2) + 1) ↦ ℂ) 0
  let e2 := ec2.trans es2
  have hmp2 : MeasurePreserving e2 (configAreaMeasure (N - 1))
      (planarAreaMeasure.prod (configAreaMeasure (N - 2))) := by
    rw [configAreaMeasure_def, configAreaMeasure_def]
    exact (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin ((N - 2) + 1) ↦ planarAreaMeasure) 0).comp
      (MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin ((N - 2) + 1) ↦ planarAreaMeasure) (finCongr hcast2.symm))
  let F : (Fin N → ℂ) → ℝ := fun z ↦
    (W z / Z) * ((if ‖z i0‖ < a then 1 else 0) * (if ‖z i1‖ < a then 1 else 0))
  have hint_prod1 : Integrable (F ∘ e1.symm)
      (planarAreaMeasure.prod (configAreaMeasure (N - 1))) :=
    (hmp1.symm.integrable_comp_emb e1.symm.measurableEmbedding).mpr
      (integrable_gibbs_mul_two_discInd hW_int Z a i0 i1)
  have hpoint2 (u w : ℂ) (r : Fin (N - 2) → ℂ) :
      e1.symm (u, e2.symm (w, r)) =
        Fin.append ![u, w] r ∘ Fin.cast (Nat.add_sub_of_le hN).symm := by
    ext m
    have hm := m.isLt
    have hes1 (x : ℂ) (y : Fin (N - 1) → ℂ) : es1.symm (x, y) = Fin.cons (α := fun _ ↦ ℂ) x y := by
      simp [es1, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hes2 : es2.symm (w, r) = Fin.cons (α := fun _ ↦ ℂ) w r := by
      simp [es2, MeasurableEquiv.piFinSuccAbove_symm_apply]
    dsimp only [e1, e2, MeasurableEquiv.trans_symm, Function.comp_apply]
    rw [MeasurableEquiv.trans_apply, MeasurableEquiv.trans_apply, hes2, hes1]
    have hec1 (v : Fin ((N - 1) + 1) → ℂ) : ec1.symm v m = v ⟨m.1, by omega⟩ := by
      change (Equiv.piCongrLeft (fun _ ↦ ℂ) (finCongr hcast1.symm)).symm v m = v ⟨m.1, by omega⟩
      rw [Equiv.piCongrLeft_symm_apply]
      exact congrArg v (Fin.ext rfl)
    have hec2 (v : Fin ((N - 2) + 1) → ℂ) (t : Fin (N - 1)) :
        ec2.symm v t = v ⟨t.1, by omega⟩ := by
      change (Equiv.piCongrLeft (fun _ ↦ ℂ) (finCongr hcast2.symm)).symm v t = v ⟨t.1, by omega⟩
      rw [Equiv.piCongrLeft_symm_apply]
      exact congrArg v (Fin.ext rfl)
    rw [hec1]
    by_cases hm0 : m.1 = 0
    · have h1 : Fin.cast (Nat.add_sub_of_le hN).symm m = Fin.castAdd (N - 2) 0 := Fin.ext hm0
      have h0eq : (⟨m.1, by omega⟩ : Fin ((N - 1) + 1)) = 0 := Fin.ext hm0
      rw [h1, Fin.append_left, h0eq]; rfl
    · by_cases hm1 : m.1 = 1
      · have h1 : Fin.cast (Nat.add_sub_of_le hN).symm m = Fin.castAdd (N - 2) 1 := Fin.ext hm1
        have h1eq : (⟨m.1, by omega⟩ : Fin ((N - 1) + 1)) = (⟨0, by omega⟩ : Fin (N - 1)).succ :=
          Fin.ext hm1
        rw [h1, Fin.append_left, h1eq, Fin.cons_succ, hec2]; rfl
      · let s : Fin (N - 2) := ⟨m.1 - 2, by omega⟩
        have h1 : Fin.cast (Nat.add_sub_of_le hN).symm m = Fin.natAdd 2 s :=
          Fin.ext (by dsimp [s]; omega)
        have hmeq : (⟨m.1, by omega⟩ : Fin ((N - 1) + 1)) =
            (⟨s.1 + 1, by omega⟩ : Fin (N - 1)).succ := Fin.ext (by dsimp [s]; omega)
        have hseq : (⟨s.1 + 1, by omega⟩ : Fin ((N - 2) + 1)) = s.succ := Fin.ext rfl
        rw [h1, Fin.append_right, hmeq, Fin.cons_succ, hec2, hseq, Fin.cons_succ]
  change ∫ z, F z ∂configAreaMeasure N = _
  rw [← hmp1.symm.integral_comp e1.symm.measurableEmbedding F]
  change ∫ p : ℂ × (Fin (N - 1) → ℂ), (F ∘ e1.symm) p
    ∂planarAreaMeasure.prod (configAreaMeasure (N - 1)) = _
  rw [integral_prod (F ∘ e1.symm) hint_prod1]
  have hMeasDisc : MeasurableSet {z : ℂ | ‖z‖ < a} :=
    measurableSet_Iio.preimage continuous_norm.measurable
  have houter_eq :
      (∫ u : ℂ, (∫ v : Fin (N - 1) → ℂ, (F ∘ e1.symm) (u, v) ∂configAreaMeasure (N - 1))
        ∂planarAreaMeasure) =
      ∫ u : ℂ, ({z : ℂ | ‖z‖ < a}).indicator
        (fun u' ↦ ∫ w in {z : ℂ | ‖z‖ < a},
          (∫ r : Fin (N - 2) → ℂ,
            W (Fin.append ![u', w] r ∘ Fin.cast (Nat.add_sub_of_le hN).symm) / Z
            ∂configAreaMeasure (N - 2)) ∂planarAreaMeasure) u ∂planarAreaMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [hint_prod1.prod_right_ae] with u hu_int
    let Gu : (Fin (N - 1) → ℂ) → ℝ := fun v ↦ (F ∘ e1.symm) (u, v)
    have hint_prod2 : Integrable (Gu ∘ e2.symm)
        (planarAreaMeasure.prod (configAreaMeasure (N - 2))) :=
      (hmp2.symm.integrable_comp_emb e2.symm.measurableEmbedding).mpr hu_int
    change ∫ v : Fin (N - 1) → ℂ, Gu v ∂configAreaMeasure (N - 1) = _
    rw [← hmp2.symm.integral_comp e2.symm.measurableEmbedding Gu]
    change ∫ q : ℂ × (Fin (N - 2) → ℂ), (Gu ∘ e2.symm) q
      ∂planarAreaMeasure.prod (configAreaMeasure (N - 2)) = _
    rw [integral_prod (Gu ∘ e2.symm) hint_prod2]
    have hval2 (w : ℂ) (r : Fin (N - 2) → ℂ) :
        (Gu ∘ e2.symm) (w, r) =
          (if ‖u‖ < a then (1 : ℝ) else 0) *
            ((if ‖w‖ < a then (1 : ℝ) else 0) *
              (W (Fin.append ![u, w] r ∘ Fin.cast (Nat.add_sub_of_le hN).symm) / Z)) := by
      dsimp only [Gu, Function.comp_apply, F]
      rw [hpoint2 u w r]
      have hi0_eq : (Fin.append ![u, w] r ∘ Fin.cast (Nat.add_sub_of_le hN).symm) i0 = u := by
        have hc : Fin.cast (Nat.add_sub_of_le hN).symm i0 = Fin.castAdd (N - 2) 0 := Fin.ext rfl
        rw [Function.comp_apply, hc, Fin.append_left]; rfl
      have hi1_eq : (Fin.append ![u, w] r ∘ Fin.cast (Nat.add_sub_of_le hN).symm) i1 = w := by
        have hc : Fin.cast (Nat.add_sub_of_le hN).symm i1 = Fin.castAdd (N - 2) 1 := Fin.ext rfl
        rw [Function.comp_apply, hc, Fin.append_left]; rfl
      rw [hi0_eq, hi1_eq]; ring
    simp_rw [hval2, integral_const_mul]
    have hw_ind :
        (∫ w : ℂ, (if ‖w‖ < a then (1 : ℝ) else 0) *
          (∫ r : Fin (N - 2) → ℂ,
            W (Fin.append ![u, w] r ∘ Fin.cast (Nat.add_sub_of_le hN).symm) / Z
            ∂configAreaMeasure (N - 2)) ∂planarAreaMeasure) =
        ∫ w in {z : ℂ | ‖z‖ < a},
          (∫ r : Fin (N - 2) → ℂ,
            W (Fin.append ![u, w] r ∘ Fin.cast (Nat.add_sub_of_le hN).symm) / Z
            ∂configAreaMeasure (N - 2)) ∂planarAreaMeasure := by
      rw [← integral_indicator hMeasDisc]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      by_cases hw : ‖w‖ < a <;> simp [hw]
    rw [hw_ind]
    by_cases hu : ‖u‖ < a <;> simp [hu]
  rw [houter_eq, integral_indicator hMeasDisc]

private theorem factorial_div_sub_one {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) = (N.factorial : ℝ) / ((N - 1).factorial : ℝ) := by
  have hfac : N.factorial = N * (N - 1).factorial := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    simp [Nat.factorial_succ]
  have hne : ((N - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac, Nat.cast_mul]; field_simp [hne]

/-- Correlation-integral representation $E_N^{(2)}(a) = \int_{\|z\| < a} R_{N,1}^{(2)}(z)\,dA(z)$
for $N \ge 1$ (`\eqref{EN}`). -/
theorem complexExpectedCount_eq_integral_corrFun {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N N g) (hN : 1 ≤ N) (a : ℝ) :
    complexExpectedCount N g a =
      ∫ z in {z : ℂ | ‖z‖ < a}, complexCorrFun N 1 g ![z] ∂planarAreaMeasure := by
  rw [complexExpectedCount_def, integral_complexCoulombMeasure h]
  simp only [smul_eq_mul, discCount_apply, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦
    integrable_gibbs_mul_discInd (integrable_complexGibbsWeight h) (complexPartitionFun N g) a i]
  simp_rw [integral_one_coord_marginal hN (fun σ z ↦ complexGibbsWeight_comp_perm N g z σ)
    (integrable_complexGibbsWeight h) (complexPartitionFun N g) a]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    factorial_div_sub_one hN, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_Iio.preimage continuous_norm.measurable) fun z _ ↦ ?_
  rw [complexCorrFun_def]; simp [hN]

/-- Correlation-integral representation $E_N^{(4)}(a) = \int_{\|z\| < a} R_{N,1}^{(4)}(z)\,dA(z)$
for $N \ge 1$ (`\eqref{EN}`). -/
theorem symplecticExpectedCount_eq_integral_corrFun {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (hN : 1 ≤ N) (a : ℝ) :
    symplecticExpectedCount N g a =
      ∫ z in {z : ℂ | ‖z‖ < a}, symplecticCorrFun N 1 g ![z] ∂planarAreaMeasure := by
  rw [symplecticExpectedCount_def, integral_symplecticCoulombMeasure h]
  simp only [smul_eq_mul, discCount_apply, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦
    integrable_gibbs_mul_discInd (integrable_symplecticGibbsWeight h) (symplecticPartitionFun N g)
      a i]
  simp_rw [integral_one_coord_marginal hN (fun σ z ↦ symplecticGibbsWeight_comp_perm N g z σ)
    (integrable_symplecticGibbsWeight h) (symplecticPartitionFun N g) a]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    factorial_div_sub_one hN, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_Iio.preimage continuous_norm.measurable) fun z _ ↦ ?_
  rw [symplecticCorrFun_def]; simp [hN]

end Papers.arxiv_2206_08815
