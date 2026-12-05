module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Ma, Reese Pathak, Martin J.
   Wainwright, "Optimally tackling covariate shift in RKHS-based nonparametric regression",
   arXiv:2205.02986, https://arxiv.org/abs/2205.02986, DOI: https://doi.org/10.1214/23-aos2268.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02986.ReweightedLocalization
import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.MetricSpace.Polish

/-!
# Rademacher Symmetrization and Expected Quadratic Empirical-Process Bound

This module defines the quadratic empirical-process supremum `termTwoB` on
`localizedShiftedBall Q R r`, reduces it to a countable supremum along `denseBallSeq`
(`termTwoB_eq_inv_mul_iSup`), and establishes the Rademacher-symmetrized expectation bound
$\mathbb{E}_{P^n}[\mathrm{Term}_{2b}] \le 20 \sqrt{V^2 / n} \Psi(r, \mu)$
(`termTwoB_expectation_le`) under standard Lean axioms.

## Source correspondence

* `CovariateShift.tex`, Section 4.3 (`EqnRock`, `EqnMeanBoundTermTwoB`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2205_02986

noncomputable section

/-- Quadratic empirical-process supremum
$\sup_{h \in \mathcal{F}^*(r)} |\mathbb{E}_P[\rho_\tau(X) h(X)^2] -
\frac{1}{n} \sum_{i=1}^n \rho_\tau(x_i) h(x_i)^2|$. -/
def termTwoB {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    (P Q : Measure X) (ρ : X → ℝ) (τ R r : ℝ) {n : ℕ} (x : Fin n → X) : ℝ :=
  ⨆ h : localizedShiftedBall (H := H) Q R r,
    |(∫ z, truncatedLR ρ τ z * (h.1 z) ^ 2 ∂P) -
      (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) * (h.1 (x i)) ^ 2|

/-- Definitional formula for `termTwoB`. -/
theorem termTwoB_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    (P Q : Measure X) (ρ : X → ℝ) (τ R r : ℝ) {n : ℕ} (x : Fin n → X) :
    termTwoB (H := H) P Q ρ τ R r x =
      ⨆ h : localizedShiftedBall (H := H) Q R r,
        |(∫ z, truncatedLR ρ τ z * (h.1 z) ^ 2 ∂P) -
          (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) * (h.1 (x i)) ^ 2| := by
  rfl

section SymmetrizationHelpers

private def radSign (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

private lemma measurable_radSign : Measurable radSign :=
  measurable_const.ite measurableSet_Ici measurable_const

private lemma radSign_eq_one_or_neg_one (t : ℝ) : radSign t = 1 ∨ radSign t = -1 := by
  dsimp [radSign]; split_ifs <;> simp

private lemma abs_radSign (t : ℝ) : |radSign t| = 1 := by
  rcases radSign_eq_one_or_neg_one t with h | h <;> simp [h]

private lemma sq_radSign (t : ℝ) : (radSign t) ^ 2 = 1 := by
  rcases radSign_eq_one_or_neg_one t with h | h <;> simp [h]

private lemma integral_radSign_rademacher :
    ∫ t : ℝ, radSign t ∂TauCeti.Probability.rademacherMeasure = 0 := by
  rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num [radSign]

private lemma integral_radSign_mul_pi {n : ℕ} (i j : Fin n) :
    ∫ ε : Fin n → ℝ, radSign (ε i) * radSign (ε j)
      ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) =
      if i = j then 1 else 0 := by
  set Rad := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hsq : (fun ε : Fin n → ℝ ↦ radSign (ε i) * radSign (ε i)) = fun _ ↦ (1 : ℝ) := by
      ext ε; simpa [sq] using sq_radSign (ε i)
    simp [hsq]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    have hindep : iIndepFun (fun (k : Fin n) (ε : Fin n → ℝ) ↦ radSign (ε k)) Rad :=
      (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ ↦ radSign) (fun _ ↦ measurable_radSign)
    have hpair : IndepFun (fun ε : Fin n → ℝ ↦ radSign (ε i))
        (fun ε : Fin n → ℝ ↦ radSign (ε j)) Rad := hindep.indepFun hij
    rw [IndepFun.integral_fun_mul_eq_mul_integral hpair
      (measurable_radSign.comp (measurable_pi_apply i)).aestronglyMeasurable
      (measurable_radSign.comp (measurable_pi_apply j)).aestronglyMeasurable]
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) i
    have hi0 : ∫ ε : Fin n → ℝ, radSign (ε i) ∂Rad = 0 := by
      have hmap : ∫ ε : Fin n → ℝ, radSign (ε i) ∂Rad =
          ∫ t : ℝ, radSign t ∂TauCeti.Probability.rademacherMeasure := by
        conv_rhs => rw [← hmp.map_eq]
        exact (integral_map hmp.measurable.aemeasurable
          measurable_radSign.aestronglyMeasurable).symm
      exact hmap.trans integral_radSign_rademacher
    rw [hi0, zero_mul]

private def coordSwapSign {X : Type*} {n : ℕ} (ε : Fin n → ℝ)
    (p : (Fin n → X) × (Fin n → X)) : (Fin n → X) × (Fin n → X) :=
  (fun i ↦ if radSign (ε i) = 1 then p.1 i else p.2 i,
    fun i ↦ if radSign (ε i) = 1 then p.2 i else p.1 i)

private lemma measurePreserving_coordSwapSign {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {n : ℕ} (ε : Fin n → ℝ) :
    MeasurePreserving (coordSwapSign (X := X) ε)
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P))
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow X X (Fin n)
  let f (i : Fin n) : X × X → X × X := if radSign (ε i) = 1 then id else Prod.swap
  have mp_f : ∀ i : Fin n, MeasurePreserving (f i) (P.prod P) (P.prod P) := fun i ↦ by
    by_cases h : radSign (ε i) = 1 <;>
      simp [f, h, MeasurePreserving.id, Measure.measurePreserving_swap]
  have mp2 := measurePreserving_arrowProdEquivProdArrow X X (Fin n) (fun _ ↦ P) (fun _ ↦ P)
  have heq : (e1 ∘ (fun (z : Fin n → X × X) i ↦ f i (z i)) ∘ e1.symm) = coordSwapSign ε := by
    ext p i <;> by_cases h : radSign (ε i) = 1 <;>
      simp [e1, f, coordSwapSign, h, MeasurableEquiv.arrowProdEquivProdArrow,
        Equiv.arrowProdEquivProdArrow]
  rw [← heq]
  exact mp2.comp ((measurePreserving_pi _ _ mp_f).comp mp2.symm)

private lemma symmetrization_iSup_abs_sum {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {n : ℕ} {g : ℕ → X → ℝ} (hg_meas : ∀ k : ℕ, Measurable (g k))
    {M : ℝ} (hg_bdd : ∀ (k : ℕ) (z : X), |g k z| ≤ M) :
    ∫ x : Fin n → X, (⨆ k : ℕ, |∑ i : Fin n, (g k (x i) - ∫ z, g k z ∂P)|)
        ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      2 * ∫ xε : (Fin n → X) × (Fin n → ℝ),
        (⨆ k : ℕ, |∑ i : Fin n, radSign (xε.2 i) * g k (xε.1 i)|)
        ∂((Measure.pi fun _ : Fin n ↦ P).prod
          (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)) := by
  set Pn := Measure.pi fun _ : Fin n ↦ P
  set Rad := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure
  have hint_g : ∀ k : ℕ, Integrable (g k) P := fun k ↦
    Integrable.of_bound (hg_meas k).aestronglyMeasurable M
      (Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le (hg_bdd k z))
  have hmean_bdd : ∀ k : ℕ, |∫ z, g k z ∂P| ≤ M := fun k ↦
    (abs_integral_le_integral_abs).trans
      ((integral_mono (hint_g k).abs (integrable_const M) (hg_bdd k)).trans_eq (by simp))
  have hdiff_bdd : ∀ (p : (Fin n → X) × (Fin n → X)) (k : ℕ),
      |∑ i : Fin n, (g k (p.1 i) - g k (p.2 i))| ≤ 2 * (n : ℝ) * M := fun p k ↦
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ 2 * M) fun i _ ↦ by
        linarith [abs_sub (g k (p.1 i)) (g k (p.2 i)), hg_bdd k (p.1 i), hg_bdd k (p.2 i)]
        ).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
  have hemp_bdd : ∀ (x : Fin n → X) (k : ℕ),
      |∑ i : Fin n, (g k (x i) - ∫ z, g k z ∂P)| ≤ 2 * (n : ℝ) * M := fun x k ↦
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ 2 * M) fun i _ ↦ by
        linarith [abs_sub (g k (x i)) (∫ z, g k z ∂P), hg_bdd k (x i), hmean_bdd k]).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
  have hrad_bdd : ∀ (x : Fin n → X) (ε : Fin n → ℝ) (k : ℕ),
      |∑ i : Fin n, radSign (ε i) * g k (x i)| ≤ (n : ℝ) * M := fun x ε k ↦
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ M) fun i _ ↦ by
        rw [abs_mul, abs_radSign, one_mul]; exact hg_bdd k (x i)).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
  have hpiX : ∀ i : Fin n, Measurable (fun x : Fin n → X ↦ x i) := measurable_pi_apply
  have hpiR : ∀ i : Fin n, Measurable (fun ε : Fin n → ℝ ↦ ε i) := measurable_pi_apply
  obtain ⟨_, hemp_int⟩ := measurable_and_integrable_iSup_abs (ν := Pn)
    (F := fun k x ↦ ∑ i : Fin n, (g k (x i) - ∫ z, g k z ∂P))
    (fun k ↦ Finset.measurable_sum _ fun i _ ↦ ((hg_meas k).comp (hpiX i)).sub measurable_const)
    hemp_bdd
  obtain ⟨hdiff_meas, hdiff_int⟩ := measurable_and_integrable_iSup_abs (ν := Pn.prod Pn)
    (F := fun k (p : (Fin n → X) × (Fin n → X)) ↦ ∑ i : Fin n, (g k (p.1 i) - g k (p.2 i)))
    (fun k ↦ Finset.measurable_sum _ fun i _ ↦
      ((hg_meas k).comp ((hpiX i).comp measurable_fst)).sub
        ((hg_meas k).comp ((hpiX i).comp measurable_snd)))
    hdiff_bdd
  obtain ⟨_, hrad_joint_int⟩ := measurable_and_integrable_iSup_abs (ν := Pn.prod Rad)
    (F := fun k (xε : (Fin n → X) × (Fin n → ℝ)) ↦ ∑ i : Fin n, radSign (xε.2 i) * g k (xε.1 i))
    (fun k ↦ Finset.measurable_sum _ fun i _ ↦
      (measurable_radSign.comp ((hpiR i).comp measurable_snd)).mul
        ((hg_meas k).comp ((hpiX i).comp measurable_fst)))
    (fun xε k ↦ hrad_bdd xε.1 xε.2 k)
  set diffSup : (Fin n → X) × (Fin n → X) → ℝ :=
    fun p ↦ ⨆ k : ℕ, |∑ i : Fin n, (g k (p.1 i) - g k (p.2 i))|
  set radSup : (Fin n → X) → (Fin n → ℝ) → ℝ :=
    fun x ε ↦ ⨆ k : ℕ, |∑ i : Fin n, radSign (ε i) * g k (x i)|
  have hdesym : ∫ x, (⨆ k : ℕ, |∑ i : Fin n, (g k (x i) - ∫ z, g k z ∂P)|) ∂Pn ≤
      ∫ p, diffSup p ∂(Pn.prod Pn) := by
    rw [integral_prod diffSup hdiff_int]
    refine integral_mono_ae hemp_int hdiff_int.integral_prod_left ?_
    filter_upwards [hdiff_int.prod_right_ae] with x hx_int
    refine ciSup_le fun k ↦ ?_
    have hi_int : ∀ i : Fin n, Integrable (fun y : Fin n → X ↦ g k (x i) - g k (y i)) Pn :=
      fun i ↦ (integrable_const _).sub
        ((measurePreserving_eval (fun _ : Fin n ↦ P) i).integrable_comp_of_integrable (hint_g k))
    have hsum_eq : ∑ i : Fin n, (g k (x i) - ∫ z, g k z ∂P) =
        ∫ y : Fin n → X, (∑ i : Fin n, (g k (x i) - g k (y i))) ∂Pn := by
      rw [integral_finsetSum _ fun i _ ↦ hi_int i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) i
      have heval_int : ∫ y : Fin n → X, g k (y i) ∂Pn = ∫ z, g k z ∂P := by
        have hP_asm : AEStronglyMeasurable (g k) (Pn.map (Function.eval i)) := by
          rw [hmp.map_eq]; exact (hg_meas k).aestronglyMeasurable
        conv_rhs => rw [← hmp.map_eq]
        exact (integral_map hmp.measurable.aemeasurable hP_asm).symm
      have hint_eval : Integrable (fun y : Fin n → X ↦ g k (y i)) Pn :=
        hmp.integrable_comp_of_integrable (hint_g k)
      rw [integral_sub (integrable_const (g k (x i))) hint_eval,
        integral_const, probReal_univ, smul_eq_mul, one_mul, heval_int]
    rw [hsum_eq]
    exact abs_integral_le_integral_abs.trans
      (integral_mono (integrable_finsetSum _ fun i _ ↦ hi_int i).abs hx_int fun y ↦
        le_ciSup ⟨2 * (n : ℝ) * M, by rintro _ ⟨m, rfl⟩; exact hdiff_bdd (x, y) m⟩ k)
  have hswap_eps : ∀ ε : Fin n → ℝ,
      ∫ p, diffSup p ∂(Pn.prod Pn) ≤ 2 * ∫ x, radSup x ε ∂Pn := fun ε ↦ by
    have hmp := measurePreserving_coordSwapSign P ε
    obtain ⟨_, hrad_eps_int⟩ := measurable_and_integrable_iSup_abs (ν := Pn)
      (F := fun k x ↦ ∑ i : Fin n, radSign (ε i) * g k (x i))
      (fun k ↦ Finset.measurable_sum _ fun i _ ↦
        measurable_const.mul ((hg_meas k).comp (hpiX i)))
      (fun x k ↦ hrad_bdd x ε k)
    have hmap_eq : ∫ p, diffSup p ∂(Pn.prod Pn) =
        ∫ p, diffSup (coordSwapSign ε p) ∂(Pn.prod Pn) := by
      conv_lhs => rw [← hmp.map_eq]
      exact integral_map hmp.measurable.aemeasurable hdiff_meas.aestronglyMeasurable
    rw [hmap_eq]
    have hp_le : ∀ p : (Fin n → X) × (Fin n → X),
        diffSup (coordSwapSign ε p) ≤ radSup p.1 ε + radSup p.2 ε := fun p ↦ by
      refine ciSup_le fun k ↦ ?_
      have hterm : ∑ i : Fin n, (g k ((coordSwapSign ε p).1 i) - g k ((coordSwapSign ε p).2 i)) =
          (∑ i : Fin n, radSign (ε i) * g k (p.1 i)) -
            (∑ i : Fin n, radSign (ε i) * g k (p.2 i)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases radSign_eq_one_or_neg_one (ε i) with h1 | h1
        · simp [coordSwapSign, h1]
        · have hne : radSign (ε i) ≠ 1 := by linarith
          dsimp [coordSwapSign]
          rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hne,
            ite_eq_right_iff.mpr fun hc ↦ absurd hc hne, h1]
          ring
      rw [hterm]
      exact (abs_sub _ _).trans (add_le_add
        (le_ciSup ⟨(n : ℝ) * M, by rintro _ ⟨m, rfl⟩; exact hrad_bdd p.1 ε m⟩ k)
        (le_ciSup ⟨(n : ℝ) * M, by rintro _ ⟨m, rfl⟩; exact hrad_bdd p.2 ε m⟩ k))
    have hi1 : Integrable (fun p : (Fin n → X) × (Fin n → X) ↦ radSup p.1 ε) (Pn.prod Pn) :=
      hrad_eps_int.comp_fst Pn
    have hi2 : Integrable (fun p : (Fin n → X) × (Fin n → X) ↦ radSup p.2 ε) (Pn.prod Pn) :=
      hrad_eps_int.comp_snd Pn
    have hcomp_int : Integrable (fun p ↦ diffSup (coordSwapSign ε p)) (Pn.prod Pn) :=
      (integrable_map_measure hdiff_meas.aestronglyMeasurable hmp.measurable.aemeasurable).mp
        (by rwa [hmp.map_eq])
    refine (integral_mono hcomp_int (hi1.add hi2) hp_le).trans_eq ?_
    calc ∫ p : (Fin n → X) × (Fin n → X), (radSup p.1 ε + radSup p.2 ε) ∂(Pn.prod Pn)
        = (∫ p : (Fin n → X) × (Fin n → X), radSup p.1 ε ∂(Pn.prod Pn)) +
            ∫ p : (Fin n → X) × (Fin n → X), radSup p.2 ε ∂(Pn.prod Pn) := by
          rw [show (fun p : (Fin n → X) × (Fin n → X) ↦ radSup p.1 ε + radSup p.2 ε) =
            (fun p ↦ radSup p.1 ε) + (fun p ↦ radSup p.2 ε) from rfl]
          exact integral_add hi1 hi2
      _ = 2 * ∫ x, radSup x ε ∂Pn := by
          rw [integral_prod _ hi1, integral_prod_symm _ hi2]; simp; ring
  calc ∫ x, (⨆ k : ℕ, |∑ i : Fin n, (g k (x i) - ∫ z, g k z ∂P)|) ∂Pn
      ≤ ∫ p, diffSup p ∂(Pn.prod Pn) := hdesym
    _ = ∫ _ε, (∫ p, diffSup p ∂(Pn.prod Pn)) ∂Rad := by simp
    _ ≤ ∫ ε, (2 * ∫ x, radSup x ε ∂Pn) ∂Rad :=
        integral_mono (integrable_const _) (hrad_joint_int.integral_prod_right.const_mul 2)
          hswap_eps
    _ = 2 * ∫ xε, radSup xε.1 xε.2 ∂(Pn.prod Rad) := by
        rw [integral_const_mul, integral_prod_symm _ hrad_joint_int]

end SymmetrizationHelpers

/-- Countable dense reduction of `termTwoB` along `denseBallSeq hM hR r`. -/
theorem termTwoB_eq_inv_mul_iSup {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] {ρ : X → ℝ} {V_sq : ℝ}
    (hLR : IsMomentBoundedLR P Q ρ V_sq) {μ : ℕ → ℝ} {φ : ℕ → X → ℝ}
    (hM : MercerRKHS H Q μ φ) (hφ : IsEigenfunBounded φ) {R r : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → X) :
    termTwoB (H := H) P Q ρ (Real.sqrt ((n : ℝ) * V_sq)) R r x =
      (n : ℝ)⁻¹ * ⨆ k : ℕ,
        |∑ i : Fin n,
          (truncatedLR ρ (Real.sqrt ((n : ℝ) * V_sq)) (x i) *
              ((denseBallSeq hM hR r k).1 (x i)) ^ 2 -
            ∫ z, truncatedLR ρ (Real.sqrt ((n : ℝ) * V_sq)) z *
              ((denseBallSeq hM hR r k).1 z) ^ 2 ∂P)| := by
  set τ := Real.sqrt ((n : ℝ) * V_sq)
  set Ψ := RKHS.kernelComplexity μ R r
  set u := denseBallSeq hM hR r
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hτ_nn : 0 ≤ τ := Real.sqrt_nonneg _
  rw [termTwoB_def]
  have hF_cont : Continuous (fun f : H ↦
      |(∫ z, truncatedLR ρ τ z * (f z) ^ 2 ∂P) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) * (f (x i)) ^ 2|) :=
    Continuous.abs (Continuous.sub
      (continuous_integral_truncatedLR_mul_sq hM hφ hLR.hasLR.measurable_lr
        hLR.hasLR.nonneg_lr hτ_nn)
      (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        continuous_const.mul ((RKHS.continuous_eval_const (x i)).pow 2))))
  have hF_bdd : BddAbove (Set.range fun h : localizedShiftedBall (H := H) Q R r ↦
      |(∫ z, truncatedLR ρ τ z * (h.1 z) ^ 2 ∂P) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) * (h.1 (x i)) ^ 2|) := by
    refine ⟨10 * τ * Ψ, ?_⟩
    rintro _ ⟨h, rfl⟩
    have hpt_le : ∀ z : X, truncatedLR ρ τ z * (h.1 z) ^ 2 ≤ 10 * τ * Ψ := fun z ↦
      (mul_le_mul (truncatedLR_le_level ρ τ z)
        (sq_apply_le_ten_mul_kernelComplexity hM hφ hr hR h.2 z) (sq_nonneg _) hτ_nn).trans_eq
        (by ring)
    have h1 : 0 ≤ ∫ z, truncatedLR ρ τ z * (h.1 z) ^ 2 ∂P :=
      integral_nonneg fun z ↦
        mul_nonneg (truncatedLR_nonneg (hLR.hasLR.nonneg_lr z) hτ_nn) (sq_nonneg _)
    have h2 : ∫ z, truncatedLR ρ τ z * (h.1 z) ^ 2 ∂P ≤ 10 * τ * Ψ :=
      (integral_mono (integrable_truncatedLR_mul_sq hM hφ hLR.hasLR.measurable_lr
        hLR.hasLR.nonneg_lr hτ_nn h.1) (integrable_const _) hpt_le).trans_eq (by simp)
    have h3 : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) * (h.1 (x i)) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (truncatedLR_nonneg (hLR.hasLR.nonneg_lr (x i)) hτ_nn) (sq_nonneg _))
    have h4 : (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) * (h.1 (x i)) ^ 2 ≤ 10 * τ * Ψ :=
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt_le (x i))
        (inv_nonneg.mpr hn_pos.le)).trans_eq (by simp [hn_pos.ne'])
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [iSup_eq_iSup_denseBallSeq hM hR r hF_cont hF_bdd,
    Real.mul_iSup_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  refine iSup_congr fun k ↦ ?_
  set g_k : X → ℝ := fun z ↦ truncatedLR ρ τ z * ((u k).1 z) ^ 2
  have halg : (∫ z, g_k z ∂P) - (n : ℝ)⁻¹ * ∑ i : Fin n, g_k (x i) =
      -((n : ℝ)⁻¹ * ∑ i : Fin n, (g_k (x i) - ∫ z, g_k z ∂P)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']; ring
  change |(∫ z, g_k z ∂P) - (n : ℝ)⁻¹ * ∑ i : Fin n, g_k (x i)| = _
  rw [halg, abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]

/-- Expected quadratic empirical-process upper bound via Rademacher symmetrization:
$\mathbb{E}_{P^n}[\mathrm{Term}_{2b}] \le 20 \sqrt{V^2 / n} \Psi(r, \mu)$. -/
theorem termTwoB_expectation_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P]
    {ρ : X → ℝ} {V_sq : ℝ} (hLR : IsMomentBoundedLR P Q ρ V_sq)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ) (hφ : IsEigenfunBounded φ)
    {R r : ℝ} (hr : 0 < r) (hR : 0 ≤ R) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x, termTwoB (H := H) P Q ρ (Real.sqrt ((n : ℝ) * V_sq)) R r x
        ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      20 * Real.sqrt (V_sq / n) * RKHS.kernelComplexity μ R r := by
  set τ := Real.sqrt ((n : ℝ) * V_sq)
  set Ψ := RKHS.kernelComplexity μ R r
  set Pn := Measure.pi fun _ : Fin n ↦ P
  set Rad := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hV_pos : 0 < V_sq := lt_of_lt_of_le zero_lt_one hLR.one_le_moment
  have hτ_nn : 0 ≤ τ := Real.sqrt_nonneg _
  have hΨ_nn : 0 ≤ Ψ := RKHS.kernelComplexity_nonneg hM.mercer_eigenvalues.nonneg R r
  set u := denseBallSeq hM hR r
  set g : ℕ → X → ℝ := fun k z ↦ truncatedLR ρ τ z * ((u k).1 z) ^ 2
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦
    (measurable_truncatedLR hLR.hasLR.measurable_lr τ).mul
      ((hM.measurable_apply (u k).1).pow_const 2)
  have hg_bdd : ∀ (k : ℕ) (z : X), |g k z| ≤ 10 * τ * Ψ := fun k z ↦ by
    rw [abs_of_nonneg (mul_nonneg (truncatedLR_nonneg (hLR.hasLR.nonneg_lr z) hτ_nn) (sq_nonneg _))]
    exact (mul_le_mul (truncatedLR_le_level ρ τ z)
      (sq_apply_le_ten_mul_kernelComplexity hM hφ hr hR (u k).2 z) (sq_nonneg _) hτ_nn).trans_eq
      (by ring)
  have h_eq : ∀ x : Fin n → X, termTwoB (H := H) P Q ρ τ R r x =
      (n : ℝ)⁻¹ * ⨆ k : ℕ, |∑ i : Fin n, (g k (x i) - ∫ z, g k z ∂P)| :=
    termTwoB_eq_inv_mul_iSup hLR hM hφ hr hR hn
  simp_rw [h_eq]
  rw [integral_const_mul]
  have hsym := symmetrization_iSup_abs_sum P (n := n) hg_meas hg_bdd
  set b : ℕ → ℝ := fun j ↦ min (r ^ 2) (μ j * R ^ 2)
  have hb_nn : ∀ j, 0 ≤ b j := fun j ↦
    le_min (sq_nonneg r) (mul_nonneg (hM.mercer_eigenvalues.nonneg j) (sq_nonneg R))
  have hb_sum : Summable b :=
    RKHS.summable_min_sq_mul hM.mercer_eigenvalues.nonneg hM.mercer_eigenvalues.summable R r
  have hpiX : ∀ i : Fin n, Measurable (fun x : Fin n → X ↦ x i) := measurable_pi_apply
  have hpiR : ∀ i : Fin n, Measurable (fun ε : Fin n → ℝ ↦ ε i) := measurable_pi_apply
  set β : ℕ → ℕ → (Fin n → X) × (Fin n → ℝ) → ℝ := fun j m xε ↦
    ∑ i : Fin n, radSign (xε.2 i) * truncatedLR ρ τ (xε.1 i) * φ j (xε.1 i) * φ m (xε.1 i)
  have hβ_bdd : ∀ (j m : ℕ) (xε : (Fin n → X) × (Fin n → ℝ)),
      (β j m xε) ^ 2 ≤ ((n : ℝ) * τ) ^ 2 := fun j m xε ↦ by
    have habs : |β j m xε| ≤ (n : ℝ) * τ :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ τ) fun i _ ↦ by
        rw [abs_mul, abs_mul, abs_mul, abs_radSign, one_mul,
          abs_of_nonneg (truncatedLR_nonneg (hLR.hasLR.nonneg_lr (xε.1 i)) hτ_nn)]
        have hφj := (isEigenfunBounded_iff φ).mp hφ j (xε.1 i)
        have hφm := (isEigenfunBounded_iff φ).mp hφ m (xε.1 i)
        calc truncatedLR ρ τ (xε.1 i) * |φ j (xε.1 i)| * |φ m (xε.1 i)|
            ≤ (τ * 1) * 1 := mul_le_mul
                (mul_le_mul (truncatedLR_le_level ρ τ (xε.1 i)) hφj (abs_nonneg _) hτ_nn)
                hφm (abs_nonneg _) (by positivity)
          _ = τ := by ring).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  set W : (Fin n → X) × (Fin n → ℝ) → ℝ := fun xε ↦
    ∑' j : ℕ, b j * ∑' m : ℕ, b m * (β j m xε) ^ 2
  have hb_tsum : (∑' k : ℕ, b k) = Ψ := (RKHS.kernelComplexity_def μ R r).symm
  have hinner_sum : ∀ (j : ℕ) (xε : (Fin n → X) × (Fin n → ℝ)),
      Summable (fun m : ℕ ↦ b m * (β j m xε) ^ 2) := fun j xε ↦
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (hb_nn m) (sq_nonneg _))
      (fun m ↦ mul_le_mul_of_nonneg_left (hβ_bdd j m xε) (hb_nn m))
      (hb_sum.mul_right (((n : ℝ) * τ) ^ 2))
  have hinner_le : ∀ (j : ℕ) (xε : (Fin n → X) × (Fin n → ℝ)),
      (∑' m : ℕ, b m * (β j m xε) ^ 2) ≤ Ψ * ((n : ℝ) * τ) ^ 2 := fun j xε ↦
    ((hinner_sum j xε).tsum_le_tsum
      (fun m ↦ mul_le_mul_of_nonneg_left (hβ_bdd j m xε) (hb_nn m))
      (hb_sum.mul_right _)).trans_eq (by rw [tsum_mul_right, hb_tsum])
  have hW_sum : ∀ xε : (Fin n → X) × (Fin n → ℝ),
      Summable (fun j : ℕ ↦ b j * ∑' m : ℕ, b m * (β j m xε) ^ 2) := fun xε ↦
    Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (hb_nn j) (tsum_nonneg fun m ↦ mul_nonneg (hb_nn m) (sq_nonneg _)))
      (fun j ↦ mul_le_mul_of_nonneg_left (hinner_le j xε) (hb_nn j))
      (hb_sum.mul_right (Ψ * ((n : ℝ) * τ) ^ 2))
  have hW_nn : ∀ xε, 0 ≤ W xε := fun xε ↦
    tsum_nonneg fun j ↦
      mul_nonneg (hb_nn j) (tsum_nonneg fun m ↦ mul_nonneg (hb_nn m) (sq_nonneg _))
  have hW_bdd : ∀ xε, W xε ≤ ((n : ℝ) * τ * Ψ) ^ 2 := fun xε ↦
    ((hW_sum xε).tsum_le_tsum
      (fun j ↦ mul_le_mul_of_nonneg_left (hinner_le j xε) (hb_nn j))
      (hb_sum.mul_right _)).trans_eq (by rw [tsum_mul_right, hb_tsum]; ring)
  have hβ_meas : ∀ j m : ℕ, Measurable (β j m) := fun j m ↦
    Finset.measurable_sum _ fun i _ ↦
      (((measurable_radSign.comp ((hpiR i).comp measurable_snd)).mul
        ((measurable_truncatedLR hLR.hasLR.measurable_lr τ).comp
          ((hpiX i).comp measurable_fst))).mul
        ((hM.measurable_eigenfun j).comp ((hpiX i).comp measurable_fst))).mul
        ((hM.measurable_eigenfun m).comp ((hpiX i).comp measurable_fst))
  have hW_ofReal_eq : ∀ xε, ENNReal.ofReal (W xε) =
      ∑' j : ℕ, ∑' m : ℕ, ENNReal.ofReal (b j * (b m * (β j m xε) ^ 2)) := fun xε ↦ by
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun j ↦ mul_nonneg (hb_nn j) (tsum_nonneg fun m ↦ mul_nonneg (hb_nn m) (sq_nonneg _)))
      (hW_sum xε)]
    refine tsum_congr fun j ↦ ?_
    rw [ENNReal.ofReal_mul (hb_nn j),
      ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (hb_nn m) (sq_nonneg _))
        (hinner_sum j xε),
      ← ENNReal.tsum_mul_left]
    exact tsum_congr fun m ↦ (ENNReal.ofReal_mul (hb_nn j)).symm
  have hW_meas : Measurable W := by
    have heq : W = fun xε ↦ (ENNReal.ofReal (W xε)).toReal :=
      funext fun xε ↦ (ENNReal.toReal_ofReal (hW_nn xε)).symm
    rw [heq]; simp_rw [hW_ofReal_eq]
    exact (Measurable.tsum fun j ↦ Measurable.tsum fun m ↦
      (measurable_const.mul (measurable_const.mul ((hβ_meas j m).pow_const 2))).ennreal_ofReal
      ).ennreal_toReal
  have hW_int : Integrable W (Pn.prod Rad) :=
    Integrable.of_bound hW_meas.aestronglyMeasurable (((n : ℝ) * τ * Ψ) ^ 2)
      (Eventually.of_forall fun xε ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hW_nn xε)]; exact hW_bdd xε)
  have hsqrt_int : Integrable (fun xε ↦ Real.sqrt (W xε)) (Pn.prod Rad) :=
    Integrable.of_bound (Real.continuous_sqrt.measurable.comp hW_meas).aestronglyMeasurable
      ((n : ℝ) * τ * Ψ) (Eventually.of_forall fun xε ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          ← Real.sqrt_sq (by positivity : 0 ≤ (n : ℝ) * τ * Ψ)]
        exact Real.sqrt_le_sqrt (hW_bdd xε))
  have hrad_pt_le : ∀ xε : (Fin n → X) × (Fin n → ℝ),
      (⨆ k : ℕ, |∑ i : Fin n, radSign (xε.2 i) * g k (xε.1 i)|) ≤
        10 * Real.sqrt (W xε) := fun xε ↦ by
    refine ciSup_le fun k ↦ ?_
    set hk := u k
    have hstep1 : |∑ i : Fin n, radSign (xε.2 i) * g k (xε.1 i)| ≤
        Real.sqrt (10 * ∑' j : ℕ, b j *
          (∑ i : Fin n,
            (radSign (xε.2 i) * truncatedLR ρ τ (xε.1 i) * hk.1 (xε.1 i)) * φ j (xε.1 i)) ^ 2) := by
      have heq_sum : ∑ i : Fin n, radSign (xε.2 i) * g k (xε.1 i) =
          ∑ i : Fin n, (radSign (xε.2 i) * truncatedLR ρ τ (xε.1 i) * hk.1 (xε.1 i)) *
            hk.1 (xε.1 i) :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp [g]; ring
      rw [heq_sum]
      exact abs_sum_mul_apply_le hM hφ hr hR hk.2
        (fun i ↦ radSign (xε.2 i) * truncatedLR ρ τ (xε.1 i) * hk.1 (xε.1 i)) xε.1
    have hstep2 : ∀ j : ℕ,
        (∑ i : Fin n,
          (radSign (xε.2 i) * truncatedLR ρ τ (xε.1 i) * hk.1 (xε.1 i)) * φ j (xε.1 i)) ^ 2 ≤
          10 * ∑' m : ℕ, b m * (β j m xε) ^ 2 := fun j ↦ by
      have hrew : (∑ i : Fin n,
          (radSign (xε.2 i) * truncatedLR ρ τ (xε.1 i) * hk.1 (xε.1 i)) * φ j (xε.1 i)) =
          ∑ i : Fin n,
            (radSign (xε.2 i) * truncatedLR ρ τ (xε.1 i) * φ j (xε.1 i)) * hk.1 (xε.1 i) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hrew, ← sq_abs]
      have hcs := abs_sum_mul_apply_le hM hφ hr hR hk.2
        (fun i ↦ radSign (xε.2 i) * truncatedLR ρ τ (xε.1 i) * φ j (xε.1 i)) xε.1
      exact (pow_le_pow_left₀ (abs_nonneg _) hcs 2).trans_eq
        (Real.sq_sqrt (mul_nonneg (by norm_num)
          (tsum_nonneg fun m ↦ mul_nonneg (hb_nn m) (sq_nonneg _))))
    have hsum1 := summable_min_mul_sum_eigenfun_sq hM hφ R r
      (fun i ↦ radSign (xε.2 i) * truncatedLR ρ τ (xε.1 i) * hk.1 (xε.1 i)) xε.1
    have htsum_le : (∑' j : ℕ, b j *
        (∑ i : Fin n,
          (radSign (xε.2 i) * truncatedLR ρ τ (xε.1 i) * hk.1 (xε.1 i)) * φ j (xε.1 i)) ^ 2) ≤
        10 * W xε := by
      calc _ ≤ ∑' j : ℕ, b j * (10 * ∑' m : ℕ, b m * (β j m xε) ^ 2) :=
            hsum1.tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_left (hstep2 j) (hb_nn j))
              (((hW_sum xε).mul_left 10).congr fun j ↦ by ring)
        _ = 10 * W xε := by
            rw [show (fun j : ℕ ↦ b j * (10 * ∑' m : ℕ, b m * (β j m xε) ^ 2)) =
              fun j ↦ 10 * (b j * ∑' m : ℕ, b m * (β j m xε) ^ 2) by ext j; ring, tsum_mul_left]
    calc |∑ i : Fin n, radSign (xε.2 i) * g k (xε.1 i)|
        ≤ Real.sqrt (10 * (10 * W xε)) :=
          hstep1.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htsum_le (by norm_num)))
      _ = 10 * Real.sqrt (W xε) := by
          rw [show 10 * (10 * W xε) = (10 : ℝ) ^ 2 * W xε by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  obtain ⟨_, hrad_joint_int⟩ := measurable_and_integrable_iSup_abs (ν := Pn.prod Rad)
    (F := fun k (xε : (Fin n → X) × (Fin n → ℝ)) ↦ ∑ i : Fin n, radSign (xε.2 i) * g k (xε.1 i))
    (fun k ↦ Finset.measurable_sum _ fun i _ ↦
      (measurable_radSign.comp ((hpiR i).comp measurable_snd)).mul
        ((hg_meas k).comp ((hpiX i).comp measurable_fst)))
    (C := (n : ℝ) * (10 * τ * Ψ))
    (fun xε k ↦ (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ 10 * τ * Ψ) fun i _ ↦ by
        rw [abs_mul, abs_radSign, one_mul]; exact hg_bdd k (xε.1 i)).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])))
  have hβ_exp_le : ∀ j m : ℕ, ∫ xε, (β j m xε) ^ 2 ∂(Pn.prod Rad) ≤ (n : ℝ) * V_sq := fun j m ↦ by
    have hβ_int : Integrable (fun xε ↦ (β j m xε) ^ 2) (Pn.prod Rad) :=
      Integrable.of_bound ((hβ_meas j m).pow_const 2).aestronglyMeasurable (((n : ℝ) * τ) ^ 2)
        (Eventually.of_forall fun xε ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hβ_bdd j m xε)
    rw [integral_prod _ hβ_int]
    set c : Fin n → (Fin n → X) → ℝ := fun i x ↦ truncatedLR ρ τ (x i) * φ j (x i) * φ m (x i)
    have hinner_rad : ∀ x : Fin n → X,
        ∫ ε, (β j m (x, ε)) ^ 2 ∂Rad = ∑ i : Fin n, (c i x) ^ 2 := fun x ↦ by
      have hexp : (fun ε : Fin n → ℝ ↦ (β j m (x, ε)) ^ 2) =
          fun ε ↦ ∑ i : Fin n, ∑ i' : Fin n,
            (c i x * c i' x) * (radSign (ε i) * radSign (ε i')) := by
        ext ε; dsimp [β, c]; rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ by ring
      have hint_pair : ∀ i i' : Fin n,
          Integrable (fun ε : Fin n → ℝ ↦
            (c i x * c i' x) * (radSign (ε i) * radSign (ε i'))) Rad := fun i i' ↦
        Integrable.of_bound
          (measurable_const.mul ((measurable_radSign.comp (hpiR i)).mul
            (measurable_radSign.comp (hpiR i')))).aestronglyMeasurable
          |c i x * c i' x| (Eventually.of_forall fun ε ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul (radSign (ε i)), abs_radSign, abs_radSign]
            simp)
      rw [hexp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun i' _ ↦ hint_pair i i']
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun i' _ ↦ hint_pair i i']
      calc ∑ i' : Fin n, ∫ ε, (c i x * c i' x) * (radSign (ε i) * radSign (ε i')) ∂Rad
          = ∑ i' : Fin n, (c i x * c i' x) * (if i = i' then 1 else 0) :=
            Finset.sum_congr rfl fun i' _ ↦ by rw [integral_const_mul, integral_radSign_mul_pi]
        _ = (c i x) ^ 2 := by simp [sq]
    simp_rw [hinner_rad]
    have hP_int : Integrable (fun z : X ↦ (truncatedLR ρ τ z * φ j z * φ m z) ^ 2) P :=
      Integrable.of_bound
        ((((measurable_truncatedLR hLR.hasLR.measurable_lr τ).mul
          (hM.measurable_eigenfun j)).mul (hM.measurable_eigenfun m)).pow_const 2
          ).aestronglyMeasurable (τ ^ 2)
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          rw [abs_mul, abs_mul, abs_of_nonneg (truncatedLR_nonneg (hLR.hasLR.nonneg_lr z) hτ_nn)]
          have hφj := (isEigenfunBounded_iff φ).mp hφ j z
          have hφm := (isEigenfunBounded_iff φ).mp hφ m z
          calc truncatedLR ρ τ z * |φ j z| * |φ m z|
              ≤ (τ * 1) * 1 := mul_le_mul
                  (mul_le_mul (truncatedLR_le_level ρ τ z) hφj (abs_nonneg _) hτ_nn)
                  hφm (abs_nonneg _) (by positivity)
            _ = τ := by ring)
    have hc_int : ∀ i : Fin n, Integrable (fun x : Fin n → X ↦ (c i x) ^ 2) Pn := fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ P) i).integrable_comp_of_integrable hP_int
    rw [integral_finsetSum _ fun i _ ↦ hc_int i]
    calc ∑ i : Fin n, ∫ x : Fin n → X, (c i x) ^ 2 ∂Pn
        = ∑ _i : Fin n, ∫ z : X, (truncatedLR ρ τ z * φ j z * φ m z) ^ 2 ∂P :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) i
            have hP_asm : AEStronglyMeasurable
                (fun z : X ↦ (truncatedLR ρ τ z * φ j z * φ m z) ^ 2)
                (Pn.map (Function.eval i)) := by
              rw [hmp.map_eq]; exact hP_int.aestronglyMeasurable
            conv_rhs => rw [← hmp.map_eq]
            exact (integral_map hmp.measurable.aemeasurable hP_asm).symm
      _ ≤ ∑ _i : Fin n, V_sq := Finset.sum_le_sum fun _ _ ↦ by
          have hpt_le : ∀ z : X,
              (truncatedLR ρ τ z * φ j z * φ m z) ^ 2 ≤ (truncatedLR ρ τ z) ^ 2 := fun z ↦ by
            rw [mul_pow, mul_pow]
            have hφj : (φ j z) ^ 2 ≤ 1 := by
              rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _)
                ((isEigenfunBounded_iff φ).mp hφ j z) 2).trans_eq (one_pow 2)
            have hφm : (φ m z) ^ 2 ≤ 1 := by
              rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _)
                ((isEigenfunBounded_iff φ).mp hφ m z) 2).trans_eq (one_pow 2)
            calc (truncatedLR ρ τ z) ^ 2 * (φ j z) ^ 2 * (φ m z) ^ 2
                ≤ ((truncatedLR ρ τ z) ^ 2 * 1) * 1 := mul_le_mul
                    (mul_le_mul_of_nonneg_left hφj (sq_nonneg _)) hφm (sq_nonneg _) (by positivity)
              _ = (truncatedLR ρ τ z) ^ 2 := by ring
          exact (integral_mono hP_int (hLR.integrable_truncatedLR_sq hτ_nn) hpt_le).trans
            (hLR.integral_truncatedLR_sq_le hτ_nn)
      _ = (n : ℝ) * V_sq := by simp
  have hW_exp_le : ∫ xε, W xε ∂(Pn.prod Rad) ≤ (n : ℝ) * V_sq * Ψ ^ 2 := by
    have heq_lint : ENNReal.ofReal (∫ xε, W xε ∂(Pn.prod Rad)) =
        ∫⁻ xε, ENNReal.ofReal (W xε) ∂(Pn.prod Rad) :=
      ofReal_integral_eq_lintegral_ofReal hW_int (Eventually.of_forall hW_nn)
    have hmeas_term : ∀ j m : ℕ,
        Measurable (fun xε ↦ ENNReal.ofReal (b j * (b m * (β j m xε) ^ 2))) := fun j m ↦
      (measurable_const.mul (measurable_const.mul ((hβ_meas j m).pow_const 2))).ennreal_ofReal
    have hb_tsum : (∑' k : ℕ, b k) = Ψ := (RKHS.kernelComplexity_def μ R r).symm
    have hlint_le : ∫⁻ xε, ENNReal.ofReal (W xε) ∂(Pn.prod Rad) ≤
        ENNReal.ofReal ((n : ℝ) * V_sq * Ψ ^ 2) := by
      simp_rw [hW_ofReal_eq]
      rw [lintegral_tsum fun j ↦ (Measurable.tsum fun m ↦ hmeas_term j m).aemeasurable]
      have hterm_le : ∀ j : ℕ,
          ∫⁻ xε, (∑' m : ℕ, ENNReal.ofReal (b j * (b m * (β j m xε) ^ 2))) ∂(Pn.prod Rad) ≤
            ENNReal.ofReal (b j * (Ψ * ((n : ℝ) * V_sq))) := fun j ↦ by
        rw [lintegral_tsum fun m ↦ (hmeas_term j m).aemeasurable]
        have hjm_le : ∀ m : ℕ,
            ∫⁻ xε, ENNReal.ofReal (b j * (b m * (β j m xε) ^ 2)) ∂(Pn.prod Rad) ≤
              ENNReal.ofReal (b j * (b m * ((n : ℝ) * V_sq))) := fun m ↦ by
          have hint_jm : Integrable (fun xε ↦ b j * (b m * (β j m xε) ^ 2)) (Pn.prod Rad) :=
            Integrable.of_bound ((measurable_const.mul (measurable_const.mul
              ((hβ_meas j m).pow_const 2))).aestronglyMeasurable)
              (b j * (b m * ((n : ℝ) * τ) ^ 2)) (Eventually.of_forall fun xε ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg
                  (mul_nonneg (hb_nn j) (mul_nonneg (hb_nn m) (sq_nonneg _)))]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hβ_bdd j m xε) (hb_nn m)) (hb_nn j))
          rw [← ofReal_integral_eq_lintegral_ofReal hint_jm (Eventually.of_forall fun xε ↦
            mul_nonneg (hb_nn j) (mul_nonneg (hb_nn m) (sq_nonneg _)))]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul, integral_const_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hβ_exp_le j m) (hb_nn m)) (hb_nn j)
        calc (∑' m : ℕ, ∫⁻ xε, ENNReal.ofReal (b j * (b m * (β j m xε) ^ 2)) ∂(Pn.prod Rad))
            ≤ ∑' m : ℕ, ENNReal.ofReal (b j * (b m * ((n : ℝ) * V_sq))) :=
              tsum_le_tsum hjm_le
          _ = ENNReal.ofReal (∑' m : ℕ, b j * (b m * ((n : ℝ) * V_sq))) := by
              rw [ENNReal.ofReal_tsum_of_nonneg
                (fun m ↦ mul_nonneg (hb_nn j)
                  (mul_nonneg (hb_nn m) (mul_nonneg hn_pos.le hV_pos.le)))
                ((hb_sum.mul_right ((n : ℝ) * V_sq)).mul_left (b j))]
          _ = ENNReal.ofReal (b j * (Ψ * ((n : ℝ) * V_sq))) := by
              congr 1; rw [tsum_mul_left, tsum_mul_right, hb_tsum]
      calc (∑' j : ℕ, ∫⁻ xε, (∑' m : ℕ, ENNReal.ofReal (b j * (b m * (β j m xε) ^ 2)))
              ∂(Pn.prod Rad))
          ≤ ∑' j : ℕ, ENNReal.ofReal (b j * (Ψ * ((n : ℝ) * V_sq))) :=
            tsum_le_tsum hterm_le
        _ = ENNReal.ofReal (∑' j : ℕ, b j * (Ψ * ((n : ℝ) * V_sq))) := by
            rw [ENNReal.ofReal_tsum_of_nonneg
              (fun j ↦ mul_nonneg (hb_nn j) (mul_nonneg hΨ_nn (mul_nonneg hn_pos.le hV_pos.le)))
              (hb_sum.mul_right _)]
        _ = ENNReal.ofReal ((n : ℝ) * V_sq * Ψ ^ 2) := by
            congr 1; rw [tsum_mul_right, hb_tsum]; ring
    rw [← heq_lint] at hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_le
  have hmean_rad : ∫ xε, (⨆ k : ℕ, |∑ i : Fin n, radSign (xε.2 i) * g k (xε.1 i)|)
      ∂(Pn.prod Rad) ≤ 10 * Real.sqrt ((n : ℝ) * V_sq) * Ψ := by
    calc ∫ xε, (⨆ k : ℕ, |∑ i : Fin n, radSign (xε.2 i) * g k (xε.1 i)|) ∂(Pn.prod Rad)
        ≤ ∫ xε, 10 * Real.sqrt (W xε) ∂(Pn.prod Rad) :=
          integral_mono hrad_joint_int (hsqrt_int.const_mul 10) hrad_pt_le
      _ = 10 * ∫ xε, Real.sqrt (W xε) ∂(Pn.prod Rad) := integral_const_mul _ _
      _ ≤ 10 * Real.sqrt (∫ xε, W xε ∂(Pn.prod Rad)) :=
          mul_le_mul_of_nonneg_left (integral_sqrt_le_sqrt_integral hW_nn hW_int hsqrt_int)
            (by norm_num)
      _ ≤ 10 * Real.sqrt ((n : ℝ) * V_sq * Ψ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hW_exp_le) (by norm_num)
      _ = 10 * Real.sqrt ((n : ℝ) * V_sq) * Ψ := by
          rw [Real.sqrt_mul (mul_nonneg hn_pos.le hV_pos.le), Real.sqrt_sq hΨ_nn]; ring
  have hfinal_alg : (n : ℝ)⁻¹ * (2 * (10 * Real.sqrt ((n : ℝ) * V_sq) * Ψ)) =
      20 * Real.sqrt (V_sq / n) * Ψ := by
    rw [show (n : ℝ)⁻¹ * (2 * (10 * Real.sqrt ((n : ℝ) * V_sq) * Ψ)) =
      20 * (Real.sqrt ((n : ℝ) * V_sq) / (n : ℝ)) * Ψ by ring]
    congr 2
    rw [div_eq_iff hn_pos.ne', Real.sqrt_div hV_pos.le, Real.sqrt_mul hn_pos.le]
    calc Real.sqrt (n : ℝ) * Real.sqrt V_sq
        = (Real.sqrt V_sq / Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
            field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
      _ = Real.sqrt V_sq / Real.sqrt (n : ℝ) * (n : ℝ) := by
            rw [Real.mul_self_sqrt hn_pos.le]
  calc (n : ℝ)⁻¹ * ∫ x, (⨆ k : ℕ, |∑ i : Fin n, (g k (x i) - ∫ z, g k z ∂P)|) ∂Pn
      ≤ (n : ℝ)⁻¹ * (2 * ∫ xε, (⨆ k : ℕ, |∑ i : Fin n, radSign (xε.2 i) * g k (xε.1 i)|)
          ∂(Pn.prod Rad)) := mul_le_mul_of_nonneg_left hsym (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * (2 * (10 * Real.sqrt ((n : ℝ) * V_sq) * Ψ)) := by
          gcongr
    _ = 20 * Real.sqrt (V_sq / n) * Ψ := hfinal_alg

end

end Papers.arxiv_2205_02986
