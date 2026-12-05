module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alton Barbehenn, Sihai Dave Zhao, "A
   nonparametric regression alternative to empirical Bayes approaches to simultaneous
   estimation", arXiv:2205.00336, https://arxiv.org/abs/2205.00336. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2205_00336.Defs
public import Papers.arxiv_2205_00336.RationalStepApprox
public import Papers.arxiv_2205_00336.UnitRademacher

import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2205_00336.OracleAndRisk
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Coordinate-Swap $L^2$ Symmetrization and Estimator Class Scaling

Formalizes coordinate-swap $L^2$ empirical-process symmetrization bounds over independent Gaussian
observations for `unitMonoClass` (weighted) and `unitBVClass`, together with the boundedness and
scaling reductions for `classD1`, `classD0`, and `classC0` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_00336.integrable_sup_unitMonoClass_weighted_sq`,
  `Papers.arxiv_2205_00336.integral_sup_unitMonoClass_weighted_sq_le`:
  $L^2$ symmetrization bound for the weighted empirical process over `unitMonoClass`.
- `Papers.arxiv_2205_00336.integrable_sup_unitBVClass_sq`,
  `Papers.arxiv_2205_00336.integral_sup_unitBVClass_sq_le`,
  `Papers.arxiv_2205_00336.integrable_sup_unitBVClass_weighted_sq`,
  `Papers.arxiv_2205_00336.integral_sup_unitBVClass_weighted_sq_le`:
  $L^2$ symmetrization bounds for the unweighted and weighted empirical processes over
  `unitBVClass`.
- `Papers.arxiv_2205_00336.rightDeriv_nonneg_and_le_tauBound_of_mem_classD1`:
  pointwise bounds $0 \le d'_+(t) \le \tau_n(x)$ for $d \in \mathcal{D}_{1,n}(x)$.
- `Papers.arxiv_2205_00336.exists_unitMonoClass_of_mem_classD0`,
  `Papers.arxiv_2205_00336.exists_unitBVClass_of_mem_classC0`,
  `Papers.arxiv_2205_00336.exists_unitBVClass_rightDeriv_of_mem_classD1`:
  scaling reductions into `unitMonoClass` and `unitBVClass`.

## Source correspondence

Supports the empirical-process concentration and class-reduction arguments in
`supplement.tex` (`\ref{thrm-pwl-rate}`, `\ref{thrm-pwc-rate}`,
and `\ref{corollary-pwc-rate}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2205_00336

private lemma fin_univ_nonempty' {n : ℕ} (hn : 0 < n) : (Finset.univ : Finset (Fin n)).Nonempty :=
  ⟨⟨0, hn⟩, Finset.mem_univ _⟩

private lemma exists_eq_sampleMin' {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ i : Fin n, x i = sampleMin hn x :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty' hn) x; ⟨i, hi.symm⟩

private lemma exists_eq_sampleMax' {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ i : Fin n, x i = sampleMax hn x :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty' hn) x; ⟨i, hi.symm⟩

private lemma memLp_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 3. Coordinate-Swap $L^2$ Symmetrization and Class Scaling -/

section SymmetrizationAndScaling

private lemma measurable_coordSwap_comp {n : ℕ} (ε : Fin n → Bool) :
    Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ fun i ↦ if ε i then p.1 i else p.2 i :=
  measurable_pi_iff.mpr fun i ↦ by
    split_ifs
    · exact (measurable_pi_apply i).comp measurable_fst
    · exact (measurable_pi_apply i).comp measurable_snd

private lemma measurable_coordSwap_snd {n : ℕ} (ε : Fin n → Bool) :
    Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ fun i ↦ if ε i then p.2 i else p.1 i :=
  measurable_pi_iff.mpr fun i ↦ by
    split_ifs
    · exact (measurable_pi_apply i).comp measurable_snd
    · exact (measurable_pi_apply i).comp measurable_fst

private def coordSwap {n : ℕ} (ε : Fin n → Bool) :
    ((Fin n → ℝ) × (Fin n → ℝ)) ≃ᵐ ((Fin n → ℝ) × (Fin n → ℝ)) where
  toFun p := (fun i ↦ if ε i then p.1 i else p.2 i, fun i ↦ if ε i then p.2 i else p.1 i)
  invFun p := (fun i ↦ if ε i then p.1 i else p.2 i, fun i ↦ if ε i then p.2 i else p.1 i)
  left_inv p := by ext i <;> by_cases h : ε i = true <;> simp [h]
  right_inv p := by ext i <;> by_cases h : ε i = true <;> simp [h]
  measurable_toFun := (measurable_coordSwap_comp ε).prodMk (measurable_coordSwap_snd ε)
  measurable_invFun := (measurable_coordSwap_comp ε).prodMk (measurable_coordSwap_snd ε)

private lemma measurePreserving_coordSwap {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (ε : Fin n → Bool) :
    MeasurePreserving (coordSwap ε) ((Measure.pi ν).prod (Measure.pi ν))
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have he : MeasurePreserving e (Measure.pi fun i ↦ (ν i).prod (ν i))
      ((Measure.pi ν).prod (Measure.pi ν)) :=
    measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) ν ν
  let sw : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) :=
    fun z i ↦ (if ε i then id else Prod.swap) (z i)
  have hsw : MeasurePreserving sw (Measure.pi fun i ↦ (ν i).prod (ν i))
      (Measure.pi fun i ↦ (ν i).prod (ν i)) :=
    measurePreserving_pi _ _ fun i ↦ by
      split_ifs
      · exact MeasurePreserving.id _
      · exact Measure.measurePreserving_swap
  have hcomp : ((e : (Fin n → ℝ × ℝ) → (Fin n → ℝ) × (Fin n → ℝ)) ∘ sw ∘ e.symm) =
      coordSwap ε := by
    ext p i <;> by_cases h : ε i = true <;>
      simp [e, sw, coordSwap, h, MeasurableEquiv.arrowProdEquivProdArrow,
        Equiv.arrowProdEquivProdArrow]
  rw [← hcomp]
  exact he.comp (hsw.comp (he.symm e))

private lemma sq_integral_le_integral_sq' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, (f x) ^ 2 ∂μ := by
  let m : ℝ := ∫ x, f x ∂μ
  have h1 : Integrable f μ := hf.integrable one_le_two
  have h2 : Integrable (fun x ↦ (f x) ^ 2) μ := hf.integrable_sq
  have h12 : Integrable (fun x ↦ f x ^ 2 - 2 * m * f x) μ :=
    (h2.sub (h1.const_mul (2 * m))).congr (ae_of_all _ fun x ↦ Pi.sub_apply _ _ x)
  have hnn : 0 ≤ ∫ x, (f x - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have heq : (fun x ↦ (f x - m) ^ 2) = fun x ↦ ((f x) ^ 2 - 2 * m * f x) + m ^ 2 := by
    ext x; ring
  rw [heq, integral_add h12 (integrable_const _), integral_sub h2 (h1.const_mul _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hnn
  dsimp only [m] at hnn; linarith

private lemma integral_sSup_symmetrize_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n)
    {ν : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (ν i) P)
    {G Gc : Set (ℝ → ℝ)} (hGc_sub : Gc ⊆ G) (hGc_count : Gc.Countable) (hGc_ne : Gc.Nonempty)
    {φ : Fin n → ℝ → (ℝ → ℝ) → ℝ} (hφ_meas : ∀ i, ∀ f ∈ G, Measurable (fun y ↦ φ i y f))
    {M : Fin n → ℝ → ℝ} (hM_meas : ∀ i, Measurable (M i))
    (hM_int2 : ∀ i, Integrable (fun y ↦ (M i y) ^ 2) (ν i))
    (hφ_bd : ∀ i, ∀ g ∈ G, ∀ y, |φ i y g| ≤ M i y)
    (happrox : ∀ (x : Fin n → ℝ), ∀ f ∈ G, ∀ ε > 0, ∃ g ∈ Gc,
      (∀ i, |φ i (x i) g - φ i (x i) f| < ε) ∧ (∀ i, ∫ y, |φ i y g - φ i y f| ∂(ν i) < ε))
    {C : ℝ} (_hC : 0 ≤ C)
    (hRad : ∀ x : Fin n → ℝ, (2 : ℝ) ^ (-(n : ℤ)) * ∑ ε : Fin n → Bool,
      (sSup ((fun g ↦ |∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * φ i (x i) g|) '' G)) ^ 2 ≤
        C * ∑ i : Fin n, (M i (x i)) ^ 2) :
    let F : (Fin n → ℝ) → ℝ := fun x ↦
      sSup ((fun f ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, (φ i (x i) f - ∫ y, φ i y f ∂(ν i))|) '' G)
    Integrable (fun ω ↦ (F (fun i ↦ X i ω)) ^ 2) P ∧
    ∫ ω, (F (fun i ↦ X i ω)) ^ 2 ∂P ≤
      4 * C * (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∫ y, (M i y) ^ 2 ∂(ν i) := by
  intro F
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let μ : Measure (Fin n → ℝ) := Measure.pi ν
  have hpi : HasLaw (fun ω i ↦ X i ω) μ P := hindep.hasLaw_pi hlaw
  have hM_mem2 : ∀ i, MemLp (M i) 2 (ν i) := fun i ↦
    (memLp_two_iff_integrable_sq (hM_meas i).aestronglyMeasurable).mpr (hM_int2 i)
  have hM_int1 : ∀ i, Integrable (M i) (ν i) := fun i ↦ (hM_mem2 i).integrable one_le_two
  have hint_φ : ∀ i, ∀ f ∈ G, Integrable (fun y ↦ φ i y f) (ν i) := fun i f hf ↦
    (hM_int1 i).mono' (hφ_meas i f hf).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hφ_bd i f hf y)
  let Fc : (Fin n → ℝ) → ℝ := fun x ↦
    sSup ((fun g ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, (φ i (x i) g - ∫ y, φ i y g ∂(ν i))|) '' Gc)
  have hF_bd : ∀ (x : Fin n → ℝ) (f : ℝ → ℝ), f ∈ G →
      |(n : ℝ)⁻¹ * ∑ i : Fin n, (φ i (x i) f - ∫ y, φ i y f ∂(ν i))| ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, (M i (x i) + ∫ y, M i y ∂(ν i)) := fun x f hf ↦ by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ (abs_sub _ _).trans (add_le_add (hφ_bd i f hf (x i)) ?_)))
      (inv_nonneg.mpr hn_pos.le)
    exact (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ abs_nonneg _) (hM_int1 i) (ae_of_all _ fun y ↦ hφ_bd i f hf y))
  have hF_eq : ∀ x, F x = Fc x := fun x ↦ by
    have hbd_G : BddAbove ((fun f ↦
        |(n : ℝ)⁻¹ * ∑ i : Fin n, (φ i (x i) f - ∫ y, φ i y f ∂(ν i))|) '' G) :=
      ⟨_, by rintro _ ⟨f, hf, rfl⟩; exact hF_bd x f hf⟩
    refine le_antisymm ?_ (csSup_le_csSup hbd_G (hGc_ne.image _) (Set.image_mono hGc_sub))
    refine csSup_le ((hGc_ne.mono hGc_sub).image _) ?_
    rintro _ ⟨f, hf, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨g, hg, hpt, hl1⟩ := happrox x f hf (ε / 2) (by positivity)
    have hdiff_i : ∀ i, |(φ i (x i) f - ∫ y, φ i y f ∂(ν i)) -
        (φ i (x i) g - ∫ y, φ i y g ∂(ν i))| < ε := fun i ↦ by
      have h1 : |φ i (x i) f - φ i (x i) g| < ε / 2 := by rw [abs_sub_comm]; exact hpt i
      have h2 : |∫ y, φ i y g ∂(ν i) - ∫ y, φ i y f ∂(ν i)| < ε / 2 := by
        rw [← integral_sub (hint_φ i g (hGc_sub hg)) (hint_φ i f hf)]
        exact (abs_integral_le_integral_abs).trans_lt (hl1 i)
      calc |(φ i (x i) f - ∫ y, φ i y f ∂(ν i)) - (φ i (x i) g - ∫ y, φ i y g ∂(ν i))|
          = |(φ i (x i) f - φ i (x i) g) + (∫ y, φ i y g ∂(ν i) - ∫ y, φ i y f ∂(ν i))| := by
            congr 1; ring
        _ ≤ |φ i (x i) f - φ i (x i) g| + |∫ y, φ i y g ∂(ν i) - ∫ y, φ i y f ∂(ν i)| :=
            abs_add_le _ _
        _ < ε := by linarith
    have hsub : |(n : ℝ)⁻¹ * ∑ i : Fin n, (φ i (x i) f - ∫ y, φ i y f ∂(ν i)) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, (φ i (x i) g - ∫ y, φ i y g ∂(ν i))| ≤ ε := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le), ← Finset.sum_sub_distrib]
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, ((φ i (x i) f - ∫ y, φ i y f ∂(ν i)) -
              (φ i (x i) g - ∫ y, φ i y g ∂(ν i)))|
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |(φ i (x i) f - ∫ y, φ i y f ∂(ν i)) -
              (φ i (x i) g - ∫ y, φ i y g ∂(ν i))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, ε :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hdiff_i i).le)
              (inv_nonneg.mpr hn_pos.le)
        _ = ε := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    have hdiff := abs_sub_abs_le_abs_sub
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (φ i (x i) f - ∫ y, φ i y f ∂(ν i)))
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (φ i (x i) g - ∫ y, φ i y g ∂(ν i)))
    exact (by linarith : |(n : ℝ)⁻¹ * ∑ i : Fin n, (φ i (x i) f - ∫ y, φ i y f ∂(ν i))| ≤
      |(n : ℝ)⁻¹ * ∑ i : Fin n, (φ i (x i) g - ∫ y, φ i y g ∂(ν i))| + ε).trans
        (add_le_add (le_csSup (hbd_G.mono (Set.image_mono hGc_sub)) ⟨g, hg, rfl⟩) le_rfl)
  have hF_meas : Measurable F := by
    rw [show F = Fc from funext hF_eq]
    refine Measurable.sSup hGc_count fun g hg ↦ continuous_abs.measurable.comp (Measurable.const_mul
      (Finset.measurable_sum _ fun i _ ↦
        ((hφ_meas i g (hGc_sub hg)).comp (measurable_pi_apply i)).sub_const _) _)
  have hM_mem_mu : ∀ i, MemLp (fun x : Fin n → ℝ ↦ M i (x i)) 2 μ := fun i ↦
    (hM_mem2 i).comp_measurePreserving (measurePreserving_eval ν i)
  have hF_nn : ∀ x, 0 ≤ F x :=
    fun x ↦ Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  have hF2_int_mu : Integrable (fun x ↦ (F x) ^ 2) μ := by
    have hB : MemLp (fun x : Fin n → ℝ ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, (M i (x i) + ∫ y, M i y ∂(ν i))) 2 μ :=
      MemLp.const_mul (memLp_finset_sum' fun i _ ↦
        (hM_mem_mu i).add (memLp_const _)) _
    refine hB.integrable_sq.mono' (hF_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hF_nn x)
      (csSup_le ((hGc_ne.mono hGc_sub).image _) (by rintro _ ⟨f, hf, rfl⟩; exact hF_bd x f hf)) 2
  have hF2_int_P : Integrable (fun ω ↦ (F (fun i ↦ X i ω)) ^ 2) P :=
    hpi.integrable_comp hF2_int_mu
  let Dc : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p ↦
    sSup ((fun g ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, (φ i (p.1 i) g - φ i (p.2 i) g)|) '' Gc)
  have hDc_meas : Measurable Dc := Measurable.sSup hGc_count fun g hg ↦
    continuous_abs.measurable.comp (Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦
      ((hφ_meas i g (hGc_sub hg)).comp ((measurable_pi_apply i).comp
          (measurable_fst : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1))).sub
        ((hφ_meas i g (hGc_sub hg)).comp ((measurable_pi_apply i).comp
          (measurable_snd : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.2)))) _)
  have hDc_bd : ∀ (p : (Fin n → ℝ) × (Fin n → ℝ)) (g : ℝ → ℝ), g ∈ Gc →
      |(n : ℝ)⁻¹ * ∑ i : Fin n, (φ i (p.1 i) g - φ i (p.2 i) g)| ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, (M i (p.1 i) + M i (p.2 i)) := fun p g hg ↦ by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
      fun i _ ↦ (abs_sub _ _).trans (add_le_add (hφ_bd i g (hGc_sub hg) (p.1 i))
        (hφ_bd i g (hGc_sub hg) (p.2 i))))) (inv_nonneg.mpr hn_pos.le)
  have hDc_nn : ∀ p, 0 ≤ Dc p := fun p ↦
    Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  have hDc_le_sum : ∀ p, Dc p ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (M i (p.1 i) + M i (p.2 i)) := fun p ↦
    csSup_le (hGc_ne.image _) (by rintro _ ⟨g, hg, rfl⟩; exact hDc_bd p g hg)
  have hDc2_int : Integrable (fun p ↦ (Dc p) ^ 2) (μ.prod μ) := by
    have hB2 : MemLp (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, (M i (p.1 i) + M i (p.2 i))) 2 (μ.prod μ) :=
      MemLp.const_mul (memLp_finset_sum' fun i _ ↦
        ((hM_mem_mu i).comp_measurePreserving measurePreserving_fst).add
          ((hM_mem_mu i).comp_measurePreserving measurePreserving_snd)) _
    refine hB2.integrable_sq.mono' (hDc_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hDc_nn p) (hDc_le_sum p) 2
  have hF_sq_le_int : ∀ x : Fin n → ℝ, (F x) ^ 2 ≤ ∫ x', (Dc (x, x')) ^ 2 ∂μ := fun x ↦ by
    have hDc_x_mem2 : MemLp (fun x' : Fin n → ℝ ↦ Dc (x, x')) 2 μ := by
      have hBx : MemLp (fun x' : Fin n → ℝ ↦
          (n : ℝ)⁻¹ * ∑ i : Fin n, (M i (x i) + M i (x' i))) 2 μ :=
        MemLp.const_mul (memLp_finset_sum' fun i _ ↦
          (memLp_const _).add (hM_mem_mu i)) _
      exact (memLp_two_iff_integrable_sq (hDc_meas.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr
        (hBx.integrable_sq.mono' ((hDc_meas.comp
          (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun x' ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (hDc_nn (x, x')) (hDc_le_sum (x, x')) 2))
    have hDc_x_int := hDc_x_mem2.integrable one_le_two
    have hF_le_x : F x ≤ ∫ x', Dc (x, x') ∂μ := by
      rw [hF_eq x]
      refine csSup_le (hGc_ne.image _) ?_
      rintro _ ⟨g, hg, rfl⟩
      have hcomp : ∀ i : Fin n, Integrable (fun a : Fin n → ℝ ↦ φ i (x i) g - φ i (a i) g) μ :=
        fun i ↦ ((integrable_const _).sub ((measurePreserving_eval ν i).hasLaw.integrable_comp
          (hint_φ i g (hGc_sub hg)))).congr (ae_of_all _ fun _ ↦ Pi.sub_apply _ _ _)
      have hInt_diff : Integrable (fun x' : Fin n → ℝ ↦
          (n : ℝ)⁻¹ * ∑ i : Fin n, (φ i (x i) g - φ i (x' i) g)) μ :=
        (integrable_finsetSum _ fun i _ ↦ hcomp i).const_mul _
      have hint_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, (φ i (x i) g - ∫ y, φ i y g ∂(ν i)) =
          ∫ x', (n : ℝ)⁻¹ * ∑ i : Fin n, (φ i (x i) g - φ i (x' i) g) ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hcomp i]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi_int : Integrable (fun a : Fin n → ℝ ↦ φ i (a i) g) μ :=
          ((measurePreserving_eval ν i).hasLaw.integrable_comp
            (hint_φ i g (hGc_sub hg))).congr (ae_of_all _ fun _ ↦ rfl)
        have hev : ∫ a : Fin n → ℝ, φ i (a i) g ∂μ = ∫ y, φ i y g ∂(ν i) :=
          (measurePreserving_eval ν i).hasLaw.integral_comp
            (hφ_meas i g (hGc_sub hg)).aestronglyMeasurable
        rw [← hev, integral_sub (integrable_const _) hi_int, integral_const, probReal_univ,
          smul_eq_mul, one_mul]
      dsimp only; rw [hint_eq]
      refine (abs_integral_le_integral_abs).trans
        (integral_mono hInt_diff.abs hDc_x_int fun x' ↦ ?_)
      exact le_csSup ⟨_, by rintro _ ⟨g', hg', rfl⟩; exact hDc_bd (x, x') g' hg'⟩ ⟨g, hg, rfl⟩
    exact (pow_le_pow_left₀ (hF_nn x) hF_le_x 2).trans (sq_integral_le_integral_sq' hDc_x_mem2)
  have hprod_le : ∫ ω, (F (fun i ↦ X i ω)) ^ 2 ∂P ≤ ∫ p, (Dc p) ^ 2 ∂(μ.prod μ) := by
    have hpi_eq := hpi.integral_comp (hF_meas.pow_const 2).aestronglyMeasurable
    dsimp only [Function.comp_def] at hpi_eq
    rw [hpi_eq, integral_prod _ hDc2_int]
    exact integral_mono hF2_int_mu hDc2_int.integral_prod_left hF_sq_le_int
  let S_G : (Fin n → ℝ) → (Fin n → Bool) → ℝ := fun x ε ↦
    sSup ((fun g ↦ |∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * φ i (x i) g|) '' G)
  have hRad_pt : ∀ p : (Fin n → ℝ) × (Fin n → ℝ),
      (2 : ℝ) ^ (-(n : ℤ)) * ∑ ε : Fin n → Bool, (Dc (coordSwap ε p)) ^ 2 ≤
        2 * (n : ℝ)⁻¹ ^ 2 * C * ∑ i : Fin n, (M i (p.1 i)) ^ 2 +
        2 * (n : ℝ)⁻¹ ^ 2 * C * ∑ i : Fin n, (M i (p.2 i)) ^ 2 := fun p ↦ by
    have hDc_sw : ∀ ε : Fin n → Bool,
        Dc (coordSwap ε p) ≤ (n : ℝ)⁻¹ * S_G p.1 ε + (n : ℝ)⁻¹ * S_G p.2 ε := fun ε ↦ by
      refine csSup_le (hGc_ne.image _) ?_
      rintro _ ⟨g, hg, rfl⟩
      have hsum_sw : (n : ℝ)⁻¹ * ∑ i : Fin n,
            (φ i ((coordSwap ε p).1 i) g - φ i ((coordSwap ε p).2 i) g) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * φ i (p.1 i) g -
          (n : ℝ)⁻¹ * ∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * φ i (p.2 i) g := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases h : ε i <;> simp [coordSwap, h]; ring
      have hbdd : ∀ x' : Fin n → ℝ, BddAbove ((fun g' ↦
          |∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * φ i (x' i) g'|) '' G) := fun x' ↦
        ⟨∑ i : Fin n, M i (x' i), by
          rintro _ ⟨g', hg', rfl⟩
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [abs_mul, show |(if ε i then (1 : ℝ) else -1)| = 1 by cases ε i <;> norm_num, one_mul]
          exact hφ_bd i g' hg' (x' i)⟩
      dsimp only; rw [hsum_sw]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
        · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
          exact mul_le_mul_of_nonneg_left
            (le_csSup (hbdd _) ⟨g, hGc_sub hg, rfl⟩) (inv_nonneg.mpr hn_pos.le)
    have hsq_sw : ∀ ε : Fin n → Bool, (Dc (coordSwap ε p)) ^ 2 ≤
        2 * (n : ℝ)⁻¹ ^ 2 * (S_G p.1 ε) ^ 2 + 2 * (n : ℝ)⁻¹ ^ 2 * (S_G p.2 ε) ^ 2 := fun ε ↦ by
      have h1 := pow_le_pow_left₀ (hDc_nn _) (hDc_sw ε) 2
      nlinarith [sq_nonneg (S_G p.1 ε - S_G p.2 ε), sq_nonneg (n : ℝ)⁻¹]
    calc (2 : ℝ) ^ (-(n : ℤ)) * ∑ ε : Fin n → Bool, (Dc (coordSwap ε p)) ^ 2
        ≤ (2 : ℝ) ^ (-(n : ℤ)) * ∑ ε : Fin n → Bool,
            (2 * (n : ℝ)⁻¹ ^ 2 * (S_G p.1 ε) ^ 2 + 2 * (n : ℝ)⁻¹ ^ 2 * (S_G p.2 ε) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ hsq_sw ε) (by positivity)
      _ = 2 * (n : ℝ)⁻¹ ^ 2 * ((2 : ℝ) ^ (-(n : ℤ)) * ∑ ε : Fin n → Bool, (S_G p.1 ε) ^ 2) +
            2 * (n : ℝ)⁻¹ ^ 2 * ((2 : ℝ) ^ (-(n : ℤ)) * ∑ ε : Fin n → Bool, (S_G p.2 ε) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ 2 * (n : ℝ)⁻¹ ^ 2 * (C * ∑ i : Fin n, (M i (p.1 i)) ^ 2) +
            2 * (n : ℝ)⁻¹ ^ 2 * (C * ∑ i : Fin n, (M i (p.2 i)) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (hRad p.1) (by positivity))
            (mul_le_mul_of_nonneg_left (hRad p.2) (by positivity))
      _ = _ := by ring
  have hMp1 : ∀ i, Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (M i (p.1 i)) ^ 2) (μ.prod μ) :=
    fun i ↦ ((measurePreserving_eval ν i).comp measurePreserving_fst).hasLaw.integrable_comp
      (hM_int2 i)
  have hMp2 : ∀ i, Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (M i (p.2 i)) ^ 2) (μ.prod μ) :=
    fun i ↦ ((measurePreserving_eval ν i).comp measurePreserving_snd).hasLaw.integrable_comp
      (hM_int2 i)
  have hsw_int : ∀ ε : Fin n → Bool, Integrable (fun p ↦ (Dc (coordSwap ε p)) ^ 2) (μ.prod μ) :=
    fun ε ↦ (measurePreserving_coordSwap ν ε).hasLaw.integrable_comp hDc2_int
  have hrhs_int : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      2 * (n : ℝ)⁻¹ ^ 2 * C * ∑ i : Fin n, (M i (p.1 i)) ^ 2 +
      2 * (n : ℝ)⁻¹ ^ 2 * C * ∑ i : Fin n, (M i (p.2 i)) ^ 2) (μ.prod μ) :=
    ((integrable_finsetSum _ fun i _ ↦ hMp1 i).const_mul _).add
      ((integrable_finsetSum _ fun i _ ↦ hMp2 i).const_mul _)
  have hswap_eq : ∫ p, (Dc p) ^ 2 ∂(μ.prod μ) =
      ∫ p, ((2 : ℝ) ^ (-(n : ℤ)) * ∑ ε : Fin n → Bool, (Dc (coordSwap ε p)) ^ 2) ∂(μ.prod μ) := by
    rw [integral_const_mul, integral_finsetSum _ fun ε _ ↦ hsw_int ε]
    have hterm : ∀ ε : Fin n → Bool,
        ∫ p, (Dc (coordSwap ε p)) ^ 2 ∂(μ.prod μ) = ∫ p, (Dc p) ^ 2 ∂(μ.prod μ) := fun ε ↦
      (measurePreserving_coordSwap ν ε).integral_comp' (fun p ↦ (Dc p) ^ 2)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [zpow_neg, zpow_natCast, ← mul_assoc, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0),
      one_mul]
  have hrhs_eq : ∫ p : (Fin n → ℝ) × (Fin n → ℝ),
      (2 * (n : ℝ)⁻¹ ^ 2 * C * ∑ i : Fin n, (M i (p.1 i)) ^ 2 +
        2 * (n : ℝ)⁻¹ ^ 2 * C * ∑ i : Fin n, (M i (p.2 i)) ^ 2) ∂(μ.prod μ) =
      4 * C * (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∫ y, (M i y) ^ 2 ∂(ν i) := by
    rw [integral_add ((integrable_finsetSum _ fun i _ ↦ hMp1 i).const_mul _)
        ((integrable_finsetSum _ fun i _ ↦ hMp2 i).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i _ ↦ hMp1 i, integral_finsetSum _ fun i _ ↦ hMp2 i]
    have hi1 : ∀ i, ∫ p : (Fin n → ℝ) × (Fin n → ℝ), (M i (p.1 i)) ^ 2 ∂(μ.prod μ) =
        ∫ y, (M i y) ^ 2 ∂(ν i) := fun i ↦
      ((measurePreserving_eval ν i).comp measurePreserving_fst).hasLaw.integral_comp
        ((hM_meas i).pow_const 2).aestronglyMeasurable
    have hi2 : ∀ i, ∫ p : (Fin n → ℝ) × (Fin n → ℝ), (M i (p.2 i)) ^ 2 ∂(μ.prod μ) =
        ∫ y, (M i y) ^ 2 ∂(ν i) := fun i ↦
      ((measurePreserving_eval ν i).comp measurePreserving_snd).hasLaw.integral_comp
        ((hM_meas i).pow_const 2).aestronglyMeasurable
    simp_rw [hi1, hi2]; ring
  refine ⟨hF2_int_P, hprod_le.trans ?_⟩
  rw [hswap_eq, ← hrhs_eq]
  exact integral_mono ((integrable_finsetSum _ fun ε _ ↦ hsw_int ε).const_mul _) hrhs_int hRad_pt

private lemma integrable_sub_sq_gaussian (θ σ : ℝ) :
    Integrable (fun y ↦ (|y - θ| : ℝ) ^ 2) (gaussianReal θ (sigmaSq σ)) := by
  simpa [sq_abs] using ((memLp_id_gaussianReal (μ := θ) (v := sigmaSq σ) 2).sub
    (memLp_const θ)).integrable_sq

private lemma integrable_sub_abs_gaussian (θ σ : ℝ) :
    Integrable (fun y ↦ |y - θ|) (gaussianReal θ (sigmaSq σ)) :=
  (((memLp_id_gaussianReal (μ := θ) (v := sigmaSq σ) 1).sub
    (memLp_const θ)).integrable le_rfl).abs

private lemma integral_sub_sq_gaussian (θ σ : ℝ) :
    ∫ y, (|y - θ| : ℝ) ^ 2 ∂gaussianReal θ (sigmaSq σ) = σ ^ 2 := by
  simp_rw [sq_abs]
  simpa [coe_sigmaSq, Nat.doubleFactorial] using
    TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal θ (sigmaSq σ) 1

private lemma ratStepFun_zero_eq :
    ratStepFun (Fin.elim0 : Fin 0 → ℚ) (fun _ ↦ (0 : ℚ)) = fun _ ↦ (0 : ℝ) :=
  funext fun _ ↦ by simp only [ratStepFun_apply]; simp

private lemma symmetrize_unitMonoClass_weighted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    let F : Ω → ℝ := fun ω ↦ sSup ((fun u : ℝ → ℝ ↦
      |(n : ℝ)⁻¹ * ∑ i : Fin n, ((X i ω - θ i) * u (X i ω) -
        ∫ y, (y - θ i) * u y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitMonoClass)
    Integrable (fun ω ↦ (F ω) ^ 2) P ∧ ∫ ω, (F ω) ^ 2 ∂P ≤ 4880 * σ ^ 2 / n := by
  let φ : Fin n → ℝ → (ℝ → ℝ) → ℝ := fun i y u ↦ (y - θ i) * u y
  let M : Fin n → ℝ → ℝ := fun i y ↦ |y - θ i|
  have hGc_ne : ratUnitMonoClass.Nonempty :=
    ⟨fun _ ↦ 0, ⟨⟨⟨0, Fin.elim0, fun _ ↦ 0⟩, ratStepFun_zero_eq.symm⟩,
      const_mem_unitMonoClass ⟨le_rfl, zero_le_one⟩⟩⟩
  have hφ_meas : ∀ i, ∀ u ∈ unitMonoClass, Measurable (fun y ↦ φ i y u) := fun i u hu ↦
    (measurable_id.sub_const (θ i)).mul hu.2.measurable
  have hM_meas : ∀ i, Measurable (M i) := fun i ↦
    continuous_abs.measurable.comp (measurable_id.sub_const (θ i))
  have hφ_bd : ∀ i, ∀ u ∈ unitMonoClass, ∀ y, |φ i y u| ≤ M i y := fun i u hu y ↦ by
    dsimp only [φ, M]
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith [(hu.1 y).1], (hu.1 y).2⟩)
  have happrox : ∀ (x : Fin n → ℝ), ∀ u ∈ unitMonoClass, ∀ ε > 0, ∃ q ∈ ratUnitMonoClass,
      (∀ i, |φ i (x i) q - φ i (x i) u| < ε) ∧
      (∀ i, ∫ y, |φ i y q - φ i y u| ∂gaussianReal (θ i) (sigmaSq σ) < ε) :=
    fun x u hu ε hε ↦ by
      let B : ℝ := 1 + Finset.univ.sup' (fin_univ_nonempty' hn) fun i ↦ |x i - θ i|
      have h1leB : 1 ≤ B := by
        linarith [abs_nonneg (x ⟨0, hn⟩ - θ ⟨0, hn⟩),
          Finset.le_sup' (fun i ↦ |x i - θ i|) (Finset.mem_univ ⟨0, hn⟩)]
      have hB : 0 < B := lt_of_lt_of_le zero_lt_one h1leB
      obtain ⟨q, hq, hpt, hl1⟩ := exists_ratUnitMonoClass_approx x
        (ν := fun i ↦ gaussianReal (θ i) (sigmaSq σ)) (w := fun i y ↦ y - θ i)
        (fun i ↦ by simpa only [abs_abs] using integrable_sub_abs_gaussian (θ i) σ)
        hu (div_pos hε hB)
      refine ⟨q, hq, fun i ↦ ?_, fun i ↦ ?_⟩
      · have hle : |x i - θ i| ≤ B := (Finset.le_sup' (fun j ↦ |x j - θ j|)
          (Finset.mem_univ i)).trans (by linarith)
        calc |(x i - θ i) * q (x i) - (x i - θ i) * u (x i)|
            = |x i - θ i| * |q (x i) - u (x i)| := by rw [← mul_sub, abs_mul]
          _ ≤ B * |q (x i) - u (x i)| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
          _ < B * (ε / B) := mul_lt_mul_of_pos_left (hpt i) hB
          _ = ε := mul_div_cancel₀ ε hB.ne'
      · have hlin : ∫ y, |q y - u y| * |y - θ i| ∂gaussianReal (θ i) (sigmaSq σ) =
            ∫ y, |φ i y q - φ i y u| ∂gaussianReal (θ i) (sigmaSq σ) :=
          integral_congr_ae (ae_of_all _ fun y ↦ by
            dsimp only [φ]; rw [← abs_mul]; congr 1; ring)
        exact (hlin ▸ hl1 i).trans_le (div_le_self hε.le h1leB)
  have hRad : ∀ x : Fin n → ℝ, (2 : ℝ) ^ (-(n : ℤ)) * ∑ ε : Fin n → Bool,
      (sSup ((fun g ↦ |∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * φ i (x i) g|) ''
        unitMonoClass)) ^ 2 ≤ (1220 : ℝ) * ∑ i : Fin n, (M i (x i)) ^ 2 := fun x ↦ by
    have heq : ∀ ε : Fin n → Bool,
        (fun u : ℝ → ℝ ↦ |∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * φ i (x i) u|) =
        (fun u : ℝ → ℝ ↦ |∑ i : Fin n, (if ε i then (1 : ℝ) else -1) *
          (x i - θ i) * u (x i)|) := fun ε ↦ funext fun u ↦ by
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [φ]; ring
    simp_rw [heq]
    refine (avg_rademacher_sup_unitMonoClass_sq_le x (fun i ↦ x i - θ i)).trans_eq ?_
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
  have hres := integral_sSup_symmetrize_sq_le hn hindep hlaw
    ratUnitMonoClass_subset countable_ratUnitMonoClass hGc_ne hφ_meas hM_meas
    (fun i ↦ integrable_sub_sq_gaussian (θ i) σ) hφ_bd happrox (by norm_num) hRad
  refine ⟨hres.1, hres.2.trans_eq ?_⟩
  dsimp only [M]; simp_rw [integral_sub_sq_gaussian]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  field_simp [hn_ne]; ring

/-- Integrability of the squared weighted empirical-process supremum over `unitMonoClass`. -/
theorem integrable_sup_unitMonoClass_weighted_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    Integrable (fun ω ↦ (sSup ((fun u : ℝ → ℝ ↦
      |(n : ℝ)⁻¹ * ∑ i : Fin n, ((X i ω - θ i) * u (X i ω) -
        ∫ y, (y - θ i) * u y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitMonoClass)) ^ 2) P :=
  (symmetrize_unitMonoClass_weighted hn θ hindep hlaw).1

/-- Symmetrized $L^2$ bound for the weighted empirical process over `unitMonoClass`. -/
theorem integral_sup_unitMonoClass_weighted_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    ∫ ω, (sSup ((fun u : ℝ → ℝ ↦
      |(n : ℝ)⁻¹ * ∑ i : Fin n, ((X i ω - θ i) * u (X i ω) -
        ∫ y, (y - θ i) * u y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitMonoClass)) ^ 2 ∂P ≤
      4880 * σ ^ 2 / n :=
  (symmetrize_unitMonoClass_weighted hn θ hindep hlaw).2

private lemma symmetrize_unitBVClass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    let F : Ω → ℝ := fun ω ↦ sSup ((fun v : ℝ → ℝ ↦
      |(n : ℝ)⁻¹ * ∑ i : Fin n, (v (X i ω) -
        ∫ y, v y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitBVClass)
    Integrable (fun ω ↦ (F ω) ^ 2) P ∧ ∫ ω, (F ω) ^ 2 ∂P ≤ 19528 / n := by
  have hres := integral_sSup_symmetrize_sq_le hn hindep hlaw
    (G := unitBVClass) (Gc := ratUnitBVClass)
    ratUnitBVClass_subset countable_ratUnitBVClass
    ⟨fun _ ↦ 0, ⟨⟨⟨0, Fin.elim0, fun _ ↦ 0⟩, ratStepFun_zero_eq.symm⟩,
      unitMonoClass_subset_unitBVClass (const_mem_unitMonoClass ⟨le_rfl, zero_le_one⟩)⟩⟩
    (φ := fun _ y v ↦ v y)
    (fun _ _ hv ↦ measurable_of_boundedVariationOn (ne_top_of_le_ne_top ENNReal.one_ne_top hv.2))
    (M := fun _ _ ↦ 1) (fun _ ↦ measurable_const) (fun _ ↦ integrable_const _)
    (fun _ _ hv y ↦ hv.1 y)
    (fun x v hv ε hε ↦ by
      obtain ⟨q, hq, hpt, hl1⟩ := exists_ratUnitBVClass_approx x
        (ν := fun i ↦ gaussianReal (θ i) (sigmaSq σ)) (w := fun _ _ ↦ (1 : ℝ))
        (fun _ ↦ integrable_const _) hv hε
      exact ⟨q, hq, hpt, fun i ↦ by simpa only [abs_one, mul_one] using hl1 i⟩)
    (C := 4882) (by norm_num) (fun x ↦ by
      have heq : ∀ ε : Fin n → Bool,
          (fun v : ℝ → ℝ ↦ |∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * v (x i)|) =
          (fun v : ℝ → ℝ ↦ |∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * 1 * v (x i)|) :=
        fun _ ↦ funext fun _ ↦ by simp only [mul_one]
      simp_rw [heq]
      exact avg_rademacher_sup_unitBVClass_sq_le x (fun _ ↦ 1))
  refine ⟨hres.1, hres.2.trans_eq ?_⟩
  simp only [one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  field_simp [hn_ne]; ring

/-- Integrability of the squared empirical-process supremum over `unitBVClass`. -/
theorem integrable_sup_unitBVClass_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    Integrable (fun ω ↦ (sSup ((fun v : ℝ → ℝ ↦
      |(n : ℝ)⁻¹ * ∑ i : Fin n, (v (X i ω) -
        ∫ y, v y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitBVClass)) ^ 2) P :=
  (symmetrize_unitBVClass hn θ hindep hlaw).1

/-- Symmetrized $L^2$ bound for the empirical process over `unitBVClass`. -/
theorem integral_sup_unitBVClass_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    ∫ ω, (sSup ((fun v : ℝ → ℝ ↦
      |(n : ℝ)⁻¹ * ∑ i : Fin n, (v (X i ω) -
        ∫ y, v y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitBVClass)) ^ 2 ∂P ≤
      19528 / n :=
  (symmetrize_unitBVClass hn θ hindep hlaw).2

private lemma symmetrize_unitBVClass_weighted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    let F : Ω → ℝ := fun ω ↦ sSup ((fun v : ℝ → ℝ ↦
      |(n : ℝ)⁻¹ * ∑ i : Fin n, ((X i ω - θ i) * v (X i ω) -
        ∫ y, (y - θ i) * v y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitBVClass)
    Integrable (fun ω ↦ (F ω) ^ 2) P ∧ ∫ ω, (F ω) ^ 2 ∂P ≤ 19528 * σ ^ 2 / n := by
  let φ : Fin n → ℝ → (ℝ → ℝ) → ℝ := fun i y v ↦ (y - θ i) * v y
  let M : Fin n → ℝ → ℝ := fun i y ↦ |y - θ i|
  have hGc_ne : ratUnitBVClass.Nonempty :=
    ⟨fun _ ↦ 0, ⟨⟨⟨0, Fin.elim0, fun _ ↦ 0⟩, ratStepFun_zero_eq.symm⟩,
      unitMonoClass_subset_unitBVClass (const_mem_unitMonoClass ⟨le_rfl, zero_le_one⟩)⟩⟩
  have hφ_meas : ∀ i, ∀ v ∈ unitBVClass, Measurable (fun y ↦ φ i y v) := fun i v hv ↦
    (measurable_id.sub_const (θ i)).mul
      (measurable_of_boundedVariationOn (ne_top_of_le_ne_top ENNReal.one_ne_top hv.2))
  have hM_meas : ∀ i, Measurable (M i) := fun i ↦
    continuous_abs.measurable.comp (measurable_id.sub_const (θ i))
  have hφ_bd : ∀ i, ∀ v ∈ unitBVClass, ∀ y, |φ i y v| ≤ M i y := fun i v hv y ↦ by
    dsimp only [φ, M]; rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hv.1 y)
  have happrox : ∀ (x : Fin n → ℝ), ∀ v ∈ unitBVClass, ∀ ε > 0, ∃ q ∈ ratUnitBVClass,
      (∀ i, |φ i (x i) q - φ i (x i) v| < ε) ∧
      (∀ i, ∫ y, |φ i y q - φ i y v| ∂gaussianReal (θ i) (sigmaSq σ) < ε) :=
    fun x v hv ε hε ↦ by
      let B : ℝ := 1 + Finset.univ.sup' (fin_univ_nonempty' hn) fun i ↦ |x i - θ i|
      have h1leB : 1 ≤ B := by
        linarith [abs_nonneg (x ⟨0, hn⟩ - θ ⟨0, hn⟩),
          Finset.le_sup' (fun i ↦ |x i - θ i|) (Finset.mem_univ ⟨0, hn⟩)]
      have hB : 0 < B := lt_of_lt_of_le zero_lt_one h1leB
      obtain ⟨q, hq, hpt, hl1⟩ := exists_ratUnitBVClass_approx x
        (ν := fun i ↦ gaussianReal (θ i) (sigmaSq σ)) (w := fun i y ↦ y - θ i)
        (fun i ↦ by simpa only [abs_abs] using integrable_sub_abs_gaussian (θ i) σ)
        hv (div_pos hε hB)
      refine ⟨q, hq, fun i ↦ ?_, fun i ↦ ?_⟩
      · have hle : |x i - θ i| ≤ B := (Finset.le_sup' (fun j ↦ |x j - θ j|)
          (Finset.mem_univ i)).trans (by linarith)
        calc |(x i - θ i) * q (x i) - (x i - θ i) * v (x i)|
            = |x i - θ i| * |q (x i) - v (x i)| := by rw [← mul_sub, abs_mul]
          _ ≤ B * |q (x i) - v (x i)| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
          _ < B * (ε / B) := mul_lt_mul_of_pos_left (hpt i) hB
          _ = ε := mul_div_cancel₀ ε hB.ne'
      · have hlin : ∫ y, |q y - v y| * |y - θ i| ∂gaussianReal (θ i) (sigmaSq σ) =
            ∫ y, |φ i y q - φ i y v| ∂gaussianReal (θ i) (sigmaSq σ) :=
          integral_congr_ae (ae_of_all _ fun y ↦ by
            dsimp only [φ]; rw [← abs_mul]; congr 1; ring)
        exact (hlin ▸ hl1 i).trans_le (div_le_self hε.le h1leB)
  have hRad : ∀ x : Fin n → ℝ, (2 : ℝ) ^ (-(n : ℤ)) * ∑ ε : Fin n → Bool,
      (sSup ((fun g ↦ |∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * φ i (x i) g|) ''
        unitBVClass)) ^ 2 ≤ (4882 : ℝ) * ∑ i : Fin n, (M i (x i)) ^ 2 := fun x ↦ by
    have heq : ∀ ε : Fin n → Bool,
        (fun v : ℝ → ℝ ↦ |∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * φ i (x i) v|) =
        (fun v : ℝ → ℝ ↦ |∑ i : Fin n, (if ε i then (1 : ℝ) else -1) *
          (x i - θ i) * v (x i)|) := fun ε ↦ funext fun v ↦ by
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [φ]; ring
    simp_rw [heq]
    refine (avg_rademacher_sup_unitBVClass_sq_le x (fun i ↦ x i - θ i)).trans_eq ?_
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
  have hres := integral_sSup_symmetrize_sq_le hn hindep hlaw
    ratUnitBVClass_subset countable_ratUnitBVClass hGc_ne hφ_meas hM_meas
    (fun i ↦ integrable_sub_sq_gaussian (θ i) σ) hφ_bd happrox (by norm_num) hRad
  refine ⟨hres.1, hres.2.trans_eq ?_⟩
  dsimp only [M]; simp_rw [integral_sub_sq_gaussian]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  field_simp [hn_ne]; ring

/-- Integrability of the squared weighted empirical-process supremum over `unitBVClass`. -/
theorem integrable_sup_unitBVClass_weighted_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    Integrable (fun ω ↦ (sSup ((fun v : ℝ → ℝ ↦
      |(n : ℝ)⁻¹ * ∑ i : Fin n, ((X i ω - θ i) * v (X i ω) -
        ∫ y, (y - θ i) * v y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitBVClass)) ^ 2) P :=
  (symmetrize_unitBVClass_weighted hn θ hindep hlaw).1

/-- Symmetrized $L^2$ bound for the weighted empirical process over `unitBVClass`. -/
theorem integral_sup_unitBVClass_weighted_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    ∫ ω, (sSup ((fun v : ℝ → ℝ ↦
      |(n : ℝ)⁻¹ * ∑ i : Fin n, ((X i ω - θ i) * v (X i ω) -
        ∫ y, (y - θ i) * v y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitBVClass)) ^ 2 ∂P ≤
      19528 * σ ^ 2 / n :=
  (symmetrize_unitBVClass_weighted hn θ hindep hlaw).2

/-- Pointwise nonnegativity and boundedness of `rightDeriv d` for `d ∈ classD1`:
$0 \le d'_+(t) \le \tau_n$ for every $t \in \mathbb{R}$. -/
theorem rightDeriv_nonneg_and_le_tauBound_of_mem_classD1 {σ : ℝ} {n : ℕ} {hn : 0 < n}
    {b : ℝ} (hb : 0 ≤ b) {x : Fin n → ℝ} {d : ℝ → ℝ} (hd : d ∈ classD1 σ hn b x) (t₀ : ℝ) :
    0 ≤ rightDeriv d t₀ ∧ rightDeriv d t₀ ≤ tauBound σ hn b x := by
  have hnonneg : ∀ t : ℝ, 0 ≤ rightDeriv d t := fun t ↦ by
    rw [rightDeriv_def]
    by_cases hdiff : DifferentiableWithinAt ℝ d (Set.Ici t) t
    · have htend : Tendsto (slope d t) (𝓝[Set.Ici t \ {t}] t) (𝓝 (derivWithin d (Set.Ici t) t)) :=
        hasDerivWithinAt_iff_tendsto_slope.mp hdiff.hasDerivWithinAt
      refine ge_of_tendsto (htend.mono_left (nhdsWithin_mono t fun z hz ↦
          ⟨(Set.mem_Ioi.mp hz).le, (Set.mem_Ioi.mp hz).ne'⟩))
        (eventually_of_mem self_mem_nhdsWithin fun z hz ↦ ?_)
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (hd.2.1 (Set.mem_Ioi.mp hz).le))
        (sub_pos.mpr (Set.mem_Ioi.mp hz)).le
    · rw [derivWithin_zero_of_not_differentiableWithinAt hdiff]
  refine ⟨hnonneg t₀, ?_⟩
  by_contra! hgt
  let τ := tauBound σ hn b x
  let ε := rightDeriv d t₀ - τ
  have hε : 0 < ε := sub_pos.mpr hgt
  let W := sampleMax hn x - sampleMin hn x + 2 * b
  have hW : 0 ≤ W := add_nonneg (sub_nonneg.mpr (sampleMin_le_sampleMax hn x)) (by linarith)
  let M := (W + 1) / (ε / 2)
  have hM : 0 < M := div_pos (by linarith) (by positivity)
  have hex : ∃ s ∈ Set.Icc t₀ (t₀ + M), rightDeriv d s ≤ ε / 2 := by
    by_contra! hmin
    have hint_d : IntervalIntegrable (deriv d) volume t₀ (t₀ + M) :=
      (hd.2.2.1 t₀ (t₀ + M)).intervalIntegrable_deriv
    have hae := rightDeriv_ae_eq_deriv hd.2.2.1
    have hint_rd : IntervalIntegrable (rightDeriv d) volume t₀ (t₀ + M) :=
      hint_d.congr_ae (ae_restrict_of_ae hae.symm)
    have hlow : W + 1 ≤ ∫ s in t₀..(t₀ + M), rightDeriv d s := calc
      W + 1 = ∫ _s in t₀..(t₀ + M), (ε / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
          dsimp only [M]; field_simp [hε.ne']
      _ ≤ ∫ s in t₀..(t₀ + M), rightDeriv d s :=
          intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint_rd
            fun s hs ↦ (hmin s hs).le
    have hhi : ∫ s in t₀..(t₀ + M), rightDeriv d s ≤ W := by
      rw [intervalIntegral.integral_congr_ae (f := rightDeriv d) (g := deriv d)
          (hae.mono fun _ h _ ↦ h), (hd.2.2.1 t₀ (t₀ + M)).integral_deriv_eq_sub]
      linarith [(hd.1 t₀).1, (hd.1 (t₀ + M)).2]
    linarith
  obtain ⟨s, _, hs⟩ := hex
  have hed : edist (rightDeriv d s) (rightDeriv d t₀) ≤ ENNReal.ofReal τ :=
    (eVariationOn.edist_le (rightDeriv d) (Set.mem_univ s) (Set.mem_univ t₀)).trans hd.2.2.2
  have hτ : 0 ≤ τ := tauBound_nonneg σ hn b x
  have hreal : |rightDeriv d s - rightDeriv d t₀| ≤ τ := by
    simpa [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal hτ] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
  have h1 : rightDeriv d t₀ - rightDeriv d s ≤ τ :=
    (le_abs_self (rightDeriv d t₀ - rightDeriv d s)).trans
      (abs_sub_comm (rightDeriv d s) (rightDeriv d t₀) ▸ hreal)
  dsimp only [ε] at hs; linarith

private lemma exists_unitBVClass_of_bounded_eVariation {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf_bd : ∀ t, |f t| ≤ B) (hf_var : eVariationOn f Set.univ ≤ ENNReal.ofReal B) :
    ∃ v ∈ unitBVClass, ∀ t, f t = B * v t := by
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · exact ⟨fun _ ↦ 0,
      unitMonoClass_subset_unitBVClass (const_mem_unitMonoClass ⟨le_rfl, zero_le_one⟩),
      fun t ↦ by simpa [mul_zero] using abs_nonpos_iff.mp (hf_bd t)⟩
  · refine ⟨fun t ↦ f t / B, ⟨fun t ↦ ?_, ?_⟩, fun t ↦ (mul_div_cancel₀ (f t) hB_pos.ne').symm⟩
    · rw [abs_div, abs_of_pos hB_pos]; exact div_le_one_of_le₀ (hf_bd t) hB
    · let K : ℝ≥0 := ⟨B⁻¹, inv_nonneg.mpr hB⟩
      have hlip : LipschitzWith K (fun y : ℝ ↦ y / B) :=
        LipschitzWith.of_dist_le_mul fun x y ↦ by
          rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hB_pos, div_eq_inv_mul]
          rfl
      refine (hlip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ _ _)).trans ?_
      have hK : (K : ℝ≥0∞) = ENNReal.ofReal B⁻¹ :=
        (ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hB)).symm
      calc (K : ℝ≥0∞) * eVariationOn f Set.univ
          ≤ ENNReal.ofReal B⁻¹ * ENNReal.ofReal B := by
            rw [hK]
            exact mul_le_mul_of_nonneg_left hf_var zero_le
        _ = 1 := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hB), inv_mul_cancel₀ hB_pos.ne',
              ENNReal.ofReal_one]

/-- Scaling reduction for `classD0`: every $d \in \mathcal{D}_{0,n}(x)$ takes the form
$(\min_i x_i - b) + \lambda_n(x) u$ for some $u \in \mathcal{U}_{\mathrm{mono}}$. -/
theorem exists_unitMonoClass_of_mem_classD0 {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b)
    {x : Fin n → ℝ} {d : ℝ → ℝ} (hd : d ∈ classD0 hn b x) :
    ∃ u ∈ unitMonoClass, ∀ t, d t = (sampleMin hn x - b) + lambdaBound hn b x * u t := by
  have hL : 0 ≤ lambdaBound hn b x := by
    rw [lambdaBound_def]; linarith [sampleMin_le_sampleMax hn x]
  rcases eq_or_lt_of_le hL with h0 | hL_pos
  · exact ⟨fun _ ↦ 0, const_mem_unitMonoClass ⟨le_rfl, zero_le_one⟩, fun t ↦ by
      rw [← h0, zero_mul, add_zero]
      have hhi : sampleMax hn x + b = sampleMin hn x - b := by rw [lambdaBound_def] at h0; linarith
      linarith [(hd.1 t).1, (hd.1 t).2]⟩
  · refine ⟨fun t ↦ (d t - (sampleMin hn x - b)) / lambdaBound hn b x, ⟨fun t ↦ ?_, ?_⟩,
      fun t ↦ by field_simp [hL_pos.ne']; ring⟩
    · refine ⟨div_nonneg (sub_nonneg.mpr (hd.1 t).1) hL, div_le_one_of_le₀ ?_ hL⟩
      rw [lambdaBound_def]; linarith [(hd.1 t).2]
    · exact fun _ _ hle ↦ div_le_div_of_nonneg_right (sub_le_sub_right (hd.2 hle) _) hL

/-- Scaling reduction for `classC0`: every $d \in \mathcal{C}_{0,n}(x)$ takes the form
$2(\max_i |x_i| + b) v$ for some $v \in \mathcal{V}_1$. -/
theorem exists_unitBVClass_of_mem_classC0 {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b)
    {x : Fin n → ℝ} {d : ℝ → ℝ} (hd : d ∈ classC0 hn b x) :
    ∃ v ∈ unitBVClass,
      ∀ t, d t = (2 * (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |x i|) + b)) *
        v t := by
  let M := Finset.univ.sup' (fin_univ_nonempty' hn) (fun i ↦ |x i|) + b
  have hM : 0 ≤ M := add_nonneg ((abs_nonneg _).trans
    (Finset.le_sup' (fun i ↦ |x i|) (Finset.mem_univ ⟨0, hn⟩))) hb
  have hmin : -M + b ≤ sampleMin hn x := by
    obtain ⟨i, hi⟩ := exists_eq_sampleMin' hn x
    rw [← hi]; have := Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ i)
    linarith [(abs_le.mp this).1]
  have hmax : sampleMax hn x ≤ M - b := by
    obtain ⟨i, hi⟩ := exists_eq_sampleMax' hn x
    rw [← hi]; have := Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ i)
    linarith [(abs_le.mp this).2]
  have hbd : ∀ t, |d t| ≤ 2 * M := fun t ↦ abs_le.mpr
    ⟨by linarith [(hd.1 t).1], by linarith [(hd.1 t).2]⟩
  have hlam : lambdaBound hn b x ≤ 2 * M := by rw [lambdaBound_def]; linarith
  exact exists_unitBVClass_of_bounded_eVariation (by linarith) hbd
    (hd.2.trans (ENNReal.ofReal_le_ofReal hlam))

/-- Scaling reduction for right derivatives in `classD1`: every $d \in \mathcal{D}_{1,n}(x)$
satisfies $d'_+ = \tau_n(x) v$ for some $v \in \mathcal{V}_1$. -/
theorem exists_unitBVClass_rightDeriv_of_mem_classD1 {σ : ℝ} {n : ℕ} {hn : 0 < n} {b : ℝ}
    (hb : 0 ≤ b) {x : Fin n → ℝ} {d : ℝ → ℝ} (hd : d ∈ classD1 σ hn b x) :
    ∃ v ∈ unitBVClass, ∀ t, rightDeriv d t = tauBound σ hn b x * v t :=
  exists_unitBVClass_of_bounded_eVariation (tauBound_nonneg σ hn b x) (fun t ↦ by
    have h := rightDeriv_nonneg_and_le_tauBound_of_mem_classD1 hb hd t
    exact abs_le.mpr ⟨by linarith [h.1, tauBound_nonneg σ hn b x], h.2⟩) hd.2.2.2

private lemma symmetrize_unitBVClass_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} {n : ℕ} (hn : 0 < n) (θ a : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    let F : Ω → ℝ := fun ω ↦ sSup ((fun v : ℝ → ℝ ↦
      |(n : ℝ)⁻¹ * ∑ i : Fin n, (a i * v (X i ω) -
        ∫ y, a i * v y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitBVClass)
    Integrable (fun ω ↦ (F ω) ^ 2) P ∧
      ∫ ω, (F ω) ^ 2 ∂P ≤ 19528 * (∑ i : Fin n, (a i) ^ 2) / n ^ 2 := by
  have hres := integral_sSup_symmetrize_sq_le hn hindep hlaw
    (G := unitBVClass) (Gc := ratUnitBVClass)
    ratUnitBVClass_subset countable_ratUnitBVClass
    ⟨fun _ ↦ 0, ⟨⟨⟨0, Fin.elim0, fun _ ↦ 0⟩, ratStepFun_zero_eq.symm⟩,
      unitMonoClass_subset_unitBVClass (const_mem_unitMonoClass ⟨le_rfl, zero_le_one⟩)⟩⟩
    (φ := fun i y v ↦ a i * v y)
    (fun i _ hv ↦ measurable_const.mul
      (measurable_of_boundedVariationOn (ne_top_of_le_ne_top ENNReal.one_ne_top hv.2)))
    (M := fun i _ ↦ |a i|) (fun _ ↦ measurable_const) (fun _ ↦ integrable_const _)
    (fun i _ hv y ↦ by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hv.1 y))
    (fun x v hv ε hε ↦ by
      let B : ℝ := 1 + Finset.univ.sup' (fin_univ_nonempty' hn) fun i ↦ |a i|
      have h1leB : 1 ≤ B := by
        linarith [abs_nonneg (a ⟨0, hn⟩),
          Finset.le_sup' (fun i ↦ |a i|) (Finset.mem_univ ⟨0, hn⟩)]
      have hB : 0 < B := lt_of_lt_of_le zero_lt_one h1leB
      obtain ⟨q, hq, hpt, hl1⟩ := exists_ratUnitBVClass_approx x
        (ν := fun i ↦ gaussianReal (θ i) (sigmaSq σ)) (w := fun i _ ↦ a i)
        (fun _ ↦ integrable_const _) hv (div_pos hε hB)
      refine ⟨q, hq, fun i ↦ ?_, fun i ↦ ?_⟩
      · have hle : |a i| ≤ B := (Finset.le_sup' (fun j ↦ |a j|) (Finset.mem_univ i)).trans
          (by linarith)
        calc |a i * q (x i) - a i * v (x i)|
            = |a i| * |q (x i) - v (x i)| := by rw [← mul_sub, abs_mul]
          _ ≤ B * |q (x i) - v (x i)| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
          _ < B * (ε / B) := mul_lt_mul_of_pos_left (hpt i) hB
          _ = ε := mul_div_cancel₀ ε hB.ne'
      · have hlin : ∫ y, |q y - v y| * |a i| ∂gaussianReal (θ i) (sigmaSq σ) =
            ∫ y, |a i * q y - a i * v y| ∂gaussianReal (θ i) (sigmaSq σ) :=
          integral_congr_ae (ae_of_all _ fun y ↦ by
            dsimp only; rw [← abs_mul, mul_comm _ (a i), mul_sub])
        exact (hlin ▸ hl1 i).trans_le (div_le_self hε.le h1leB))
    (C := 4882) (by norm_num) (fun x ↦ by
      have heq : ∀ ε : Fin n → Bool,
          (fun v : ℝ → ℝ ↦ |∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * (a i * v (x i))|) =
          (fun v : ℝ → ℝ ↦ |∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * a i * v (x i)|) :=
        fun _ ↦ funext fun _ ↦ by
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [heq]
      refine (avg_rademacher_sup_unitBVClass_sq_le x a).trans_eq ?_
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm)
  refine ⟨hres.1, hres.2.trans_eq ?_⟩
  simp only [sq_abs, integral_const, probReal_univ, smul_eq_mul]
  field_simp; ring

/-- Integrability of the squared coefficient-weighted empirical-process supremum over
`unitBVClass`. -/
theorem integrable_sup_unitBVClass_mul_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} {n : ℕ} (hn : 0 < n) (θ a : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    Integrable (fun ω ↦ (sSup ((fun v : ℝ → ℝ ↦
      |(n : ℝ)⁻¹ * ∑ i : Fin n, (a i * v (X i ω) -
        ∫ y, a i * v y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitBVClass)) ^ 2) P :=
  (symmetrize_unitBVClass_mul hn θ a hindep hlaw).1

/-- Symmetrized $L^2$ bound for the coefficient-weighted empirical process over `unitBVClass`. -/
theorem integral_sup_unitBVClass_mul_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} {n : ℕ} (hn : 0 < n) (θ a : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    ∫ ω, (sSup ((fun v : ℝ → ℝ ↦
      |(n : ℝ)⁻¹ * ∑ i : Fin n, (a i * v (X i ω) -
        ∫ y, a i * v y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitBVClass)) ^ 2 ∂P ≤
      19528 * (∑ i : Fin n, (a i) ^ 2) / n ^ 2 :=
  (symmetrize_unitBVClass_mul hn θ a hindep hlaw).2

end SymmetrizationAndScaling

end Papers.arxiv_2205_00336
