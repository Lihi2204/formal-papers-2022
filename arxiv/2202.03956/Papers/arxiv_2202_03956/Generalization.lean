module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Roberto Esposito, Michael Gastpar,
   "From Generalisation Error to Transportation-cost Inequalities and Back", arXiv:2202.03956
   (v1), https://arxiv.org/abs/2202.03956. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2202_03956.Duality

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Information-Theoretic Generalization Error Bounds

Formalization of the statistical learning framework (Section II-B, Definition 3), the general
$f$-divergence generalization error bound (Section IV, Corollary 2), mutual-information and
Pearson $\chi^2$-divergence generalization bounds (Section IV, Corollaries 3 and 4, and Remark 3),
coordinate-wise Bu–Zou–Veeravalli bounds, and Steinke–Zakynthinou supersample conditional bounds
(Section IV-A) from Amedeo Roberto Esposito and Michael Gastpar, *From Generalisation Error to
Transportation-cost Inequalities and Back* (`arXiv:2202.03956v1`).

## Main declarations

* **Section II-B (Definition 3)**: `populationRisk`, `populationRisk_def`, `empiricalRisk`,
  `empiricalRisk_def`, `genError`, `genError_def`, `expectedGenError`, `expectedGenError_def`,
  `algorithmJointMeasure`, `algorithmJointMeasure_def`, `fst_algorithmJointMeasure`,
  `expectedGenError_algorithmJointMeasure`.
* **Section IV (Corollaries 2–4 & Remark 3)**: `youngConjugate_div_nat`, `halfLineGenInv_div_nat`,
  `expectedGenError_le_halfLineGenInv_of_dual`, `expectedGenError_le_halfLineGenInv_fDiv`,
  `hasSubgaussianMGF_empiricalRisk_sub_populationRisk`,
  `expectedGenError_le_sqrt_two_mul_mutualInfo_div`,
  `integral_sq_empiricalRisk_sub_populationRisk_le`,
  `expectedGenError_le_sqrt_two_mul_chiSqDiv_div`,
  `integral_sq_le_two_mul_exp_of_hasSubgaussianMGF`.
* **Section IV-A & witness**: `expectedGenError_eq_average_coordinate`,
  `expectedGenError_le_average_sqrt_mutualInfo`, `expectedGenError_le_average_sqrt_chiSqDiv`,
  `supersampleSelect`, `supersampleGhost`, `supersampleDiff`, `supersampleGenErrorAt`,
  `uniformBoolSeqMeasure`, `supersampleGenErrorAt_integral_le_sqrt_cmi`,
  `supersampleGenError_le_integral_sqrt_cmi`, `supersampleGenError_le_integral_sqrt_condChiSq`,
  `exists_generalization_bound_witness`.

## Source correspondence & errata

* `conference_041818.tex`: Section II-B Definition 3
  (, Eq. `(6)` at , lines 199–205); Section IV Corollary 2
  (, lines 325–334), Corollary 3 (,
  Eq. `(19)` at , lines 336–348), Corollary 4 (,
  Eq. `(20)`, lines 357–366), Remark 3 (, lines 367–369);
  Section IV-A individual-sample and supersample bounds (lines 389–396).
* Standing errata formalized: Corollary 2 corrects the typo `"for every h ∈ H"` in the growth
  condition on `ψ_{P_S P_H}` (whose argument is a function on `Z^n × H`) and assumes `0 < n`;
  Corollaries 3 and 4 make explicit `0 < n`, joint measurability of `ℓ`, and finiteness of
  `I(S; H)` / `χ²(P_{SH} ‖ P_S P_H)`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_03956

/-! ### Section II-B: Risk and Generalization Error (Definition 3) -/

section LearningDefs

/-- Population risk `L_P(h) = E_Z[ℓ(h, Z)]` of hypothesis `h` under distribution `P`. -/
noncomputable def populationRisk {Z H : Type*} [MeasurableSpace Z]
    (P : Measure Z) (ℓ : H → Z → ℝ) (h : H) : ℝ := ∫ z, ℓ h z ∂P

/-- Definitional unfolding of `populationRisk`. -/
theorem populationRisk_def {Z H : Type*} [MeasurableSpace Z] (P : Measure Z) (ℓ : H → Z → ℝ)
    (h : H) : populationRisk P ℓ h = ∫ z, ℓ h z ∂P := by unfold populationRisk; rfl

/-- Empirical risk `L_S(h) = (1 / n) * ∑ i, ℓ(h, z_i)` of hypothesis `h` on sample `S`. -/
noncomputable def empiricalRisk {Z H : Type*} {n : ℕ}
    (ℓ : H → Z → ℝ) (h : H) (S : Fin n → Z) : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, ℓ h (S i)

/-- Definitional unfolding of `empiricalRisk`. -/
theorem empiricalRisk_def {Z H : Type*} {n : ℕ} (ℓ : H → Z → ℝ) (h : H) (S : Fin n → Z) :
    empiricalRisk ℓ h S = (1 / (n : ℝ)) * ∑ i : Fin n, ℓ h (S i) := by unfold empiricalRisk; rfl

/-- Samplewise generalization error `L_S(h) - L_P(h)`. -/
noncomputable def genError {Z H : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) (ℓ : H → Z → ℝ) (h : H) (S : Fin n → Z) : ℝ :=
  empiricalRisk ℓ h S - populationRisk P ℓ h

/-- Definitional unfolding of `genError`. -/
theorem genError_def {Z H : Type*} [MeasurableSpace Z] {n : ℕ} (P : Measure Z) (ℓ : H → Z → ℝ)
    (h : H) (S : Fin n → Z) : genError P ℓ h S = empiricalRisk ℓ h S - populationRisk P ℓ h := by
  unfold genError; rfl

/-- Expected generalization error `E_{S, H}[L_S(H) - L_P(H)]` under a joint law `ρ` on
`(Fin n → Z) × H`. -/
noncomputable def expectedGenError {Z H : Type*} [MeasurableSpace Z] [MeasurableSpace H] {n : ℕ}
    (P : Measure Z) (ℓ : H → Z → ℝ) (ρ : Measure ((Fin n → Z) × H)) : ℝ :=
  ∫ p : (Fin n → Z) × H, genError P ℓ p.2 p.1 ∂ρ

/-- Definitional unfolding of `expectedGenError`. -/
theorem expectedGenError_def {Z H : Type*} [MeasurableSpace Z] [MeasurableSpace H] {n : ℕ}
    (P : Measure Z) (ℓ : H → Z → ℝ) (ρ : Measure ((Fin n → Z) × H)) :
    expectedGenError P ℓ ρ = ∫ p : (Fin n → Z) × H, genError P ℓ p.2 p.1 ∂ρ := by
  unfold expectedGenError; rfl

/-- Joint distribution `P_{SH} = P_S ⊗ₘ A` induced by sample law `P_S` and kernel `A`. -/
noncomputable def algorithmJointMeasure {Z H : Type*} [MeasurableSpace Z] [MeasurableSpace H]
    {n : ℕ} (P_S : Measure (Fin n → Z)) (A : ProbabilityTheory.Kernel (Fin n → Z) H) :
    Measure ((Fin n → Z) × H) := P_S ⊗ₘ A

/-- Definitional unfolding of `algorithmJointMeasure`. -/
theorem algorithmJointMeasure_def {Z H : Type*} [MeasurableSpace Z] [MeasurableSpace H]
    {n : ℕ} (P_S : Measure (Fin n → Z)) (A : ProbabilityTheory.Kernel (Fin n → Z) H) :
    algorithmJointMeasure P_S A = P_S ⊗ₘ A := by unfold algorithmJointMeasure; rfl

/-- For a Markov kernel `A`, the first marginal of `algorithmJointMeasure P_S A` is `P_S`. -/
theorem fst_algorithmJointMeasure {Z H : Type*} [MeasurableSpace Z] [MeasurableSpace H]
    {n : ℕ} (P_S : Measure (Fin n → Z)) [SFinite P_S]
    (A : ProbabilityTheory.Kernel (Fin n → Z) H) [ProbabilityTheory.IsMarkovKernel A] :
    (algorithmJointMeasure P_S A).fst = P_S := by
  rw [algorithmJointMeasure_def]; exact Measure.fst_compProd P_S A

/-- Iterated expectation representation of `expectedGenError` under
`algorithmJointMeasure P_S A`. -/
theorem expectedGenError_algorithmJointMeasure {Z H : Type*} [MeasurableSpace Z]
    [MeasurableSpace H] {n : ℕ} (P : Measure Z) (P_S : Measure (Fin n → Z)) [SFinite P_S]
    (A : ProbabilityTheory.Kernel (Fin n → Z) H) [ProbabilityTheory.IsSFiniteKernel A]
    (ℓ : H → Z → ℝ)
    (hint : Integrable (fun p : (Fin n → Z) × H ↦ genError P ℓ p.2 p.1) (P_S ⊗ₘ A)) :
    expectedGenError P ℓ (algorithmJointMeasure P_S A) =
      ∫ S : Fin n → Z, ∫ h : H, genError P ℓ h S ∂(A S) ∂P_S := by
  rw [expectedGenError_def, algorithmJointMeasure_def, Measure.integral_compProd hint]

end LearningDefs

/-! ### Section IV: General $f$-Divergence Generalization Bound (Corollary 2) -/

section GeneralBound

/-- Scaling identity for `youngConjugate`: for `0 < n`, the Young conjugate of `lam ↦ φ lam / n`
at `y` equals `youngConjugate φ (n * y) / n`. -/
theorem youngConjugate_div_nat (φ : ℝ → ℝ) {n : ℕ} (hn : 0 < n) (y : ℝ) :
    youngConjugate (fun lam ↦ φ lam / (n : ℝ)) y =
      youngConjugate φ ((n : ℝ) * y) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hne_l : ((fun lam : ℝ ↦ lam * y - φ lam / (n : ℝ)) '' Set.Ioi 0).Nonempty :=
    ⟨1 * y - φ 1 / (n : ℝ), 1, zero_lt_one, rfl⟩
  have hne_r : ((fun lam : ℝ ↦ lam * ((n : ℝ) * y) - φ lam) '' Set.Ioi 0).Nonempty :=
    ⟨1 * ((n : ℝ) * y) - φ 1, 1, zero_lt_one, rfl⟩
  have hrel (lam : ℝ) : lam * y - φ lam / (n : ℝ) = (lam * ((n : ℝ) * y) - φ lam) / (n : ℝ) := by
    field_simp
  by_cases hbdd_r : BddAbove ((fun lam : ℝ ↦ lam * ((n : ℝ) * y) - φ lam) '' Set.Ioi 0)
  · obtain ⟨B, hB⟩ := hbdd_r
    have hbdd_l : BddAbove ((fun lam : ℝ ↦ lam * y - φ lam / (n : ℝ)) '' Set.Ioi 0) :=
      ⟨B / (n : ℝ), by rintro _ ⟨lam, hlam, rfl⟩; dsimp only; rw [hrel];
                        exact div_le_div_of_nonneg_right (hB ⟨lam, hlam, rfl⟩) hn_pos.le⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le hne_l ?_; rintro _ ⟨lam, hlam, rfl⟩; dsimp only; rw [hrel]
      exact div_le_div_of_nonneg_right (le_csSup ⟨B, hB⟩ ⟨lam, hlam, rfl⟩) hn_pos.le
    · rw [div_le_iff₀ hn_pos]; refine csSup_le hne_r ?_
      rintro _ ⟨lam, hlam, rfl⟩; dsimp only; rw [← div_le_iff₀ hn_pos, ← hrel]
      exact le_csSup hbdd_l ⟨lam, hlam, rfl⟩
  · have hnbdd_l : ¬ BddAbove ((fun lam : ℝ ↦ lam * y - φ lam / (n : ℝ)) '' Set.Ioi 0) := by
      rintro ⟨B, hB⟩; refine hbdd_r ⟨B * (n : ℝ), ?_⟩
      rintro _ ⟨lam, hlam, rfl⟩; dsimp only; rw [← div_le_iff₀ hn_pos, ← hrel]
      exact hB ⟨lam, hlam, rfl⟩
    rw [youngConjugate_def, youngConjugate_def, Real.sSup_of_not_bddAbove hnbdd_l,
      Real.sSup_of_not_bddAbove hbdd_r, zero_div]

/-- Scaling identity for `halfLineGenInv`: for `0 < n`,
`halfLineGenInv (youngConjugate (fun lam ↦ φ lam / n)) t` equals
`halfLineGenInv (youngConjugate φ) (n * t) / n`. -/
theorem halfLineGenInv_div_nat (φ : ℝ → ℝ) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    halfLineGenInv (youngConjugate (fun lam ↦ φ lam / (n : ℝ))) t =
      halfLineGenInv (youngConjugate φ) ((n : ℝ) * t) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hset :
      {s : ℝ | 0 ≤ s ∧ t ≤ youngConjugate (fun lam ↦ φ lam / (n : ℝ)) s} =
        {s : ℝ | 0 ≤ (n : ℝ) * s ∧ (n : ℝ) * t ≤ youngConjugate φ ((n : ℝ) * s)} := by
    ext s; simp only [Set.mem_ofPred_eq, youngConjugate_div_nat φ hn s]
    exact and_congr
      ⟨fun hs ↦ mul_nonneg hn_pos.le hs, fun hns ↦ nonneg_of_mul_nonneg_right hns hn_pos⟩
      (le_div_iff₀' hn_pos)
  rw [halfLineGenInv_def, halfLineGenInv_def, hset]
  set E := {u : ℝ | 0 ≤ u ∧ (n : ℝ) * t ≤ youngConjugate φ u}
  set S := {s : ℝ | 0 ≤ (n : ℝ) * s ∧ (n : ℝ) * t ≤ youngConjugate φ ((n : ℝ) * s)}
  by_cases hne : E.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    have hmem_div : ∀ u ∈ E, u / (n : ℝ) ∈ S := fun u hu ↦ by
      change 0 ≤ (n : ℝ) * (u / (n : ℝ)) ∧ (n : ℝ) * t ≤ youngConjugate φ ((n : ℝ) * (u / (n : ℝ)))
      rwa [mul_div_cancel₀ u hn_pos.ne']
    refine le_antisymm ?_ ?_
    · rw [le_div_iff₀ hn_pos]
      exact le_csInf ⟨u₀, hu₀⟩ fun u hu ↦ (le_div_iff₀ hn_pos).1
        (csInf_le ⟨0, fun _ hs ↦ nonneg_of_mul_nonneg_right hs.1 hn_pos⟩ (hmem_div u hu))
    · exact le_csInf ⟨u₀ / (n : ℝ), hmem_div u₀ hu₀⟩ fun s hs ↦
        (div_le_iff₀' hn_pos).2 (csInf_le ⟨0, fun _ hu ↦ hu.1⟩ (show (n : ℝ) * s ∈ E from hs))
  · have hne_S : ¬ S.Nonempty := fun ⟨s, hs⟩ ↦ hne ⟨(n : ℝ) * s, hs⟩
    rw [Set.not_nonempty_iff_eq_empty.1 hne_S, Set.not_nonempty_iff_eq_empty.1 hne]; simp

/-- General dual expected generalization error bound: if
`lam * expectedGenError P ℓ ρ - ψ (lam * genError) ≤ ψ_star ρ` and
`ψ (lam * genError) ≤ φ lam / n` for all `lam > 0`, then
`expectedGenError P ℓ ρ ≤ halfLineGenInv (youngConjugate φ) (n * ψ_star ρ) / n`. -/
theorem expectedGenError_le_halfLineGenInv_of_dual {Z H : Type*} [MeasurableSpace Z]
    [MeasurableSpace H] {n : ℕ} (hn : 0 < n) {P : Measure Z} {ℓ : H → Z → ℝ}
    {ρ : Measure ((Fin n → Z) × H)} {φ : ℝ → ℝ}
    {ψ : (((Fin n → Z) × H) → ℝ) → ℝ} {ψ_star : Measure ((Fin n → Z) × H) → ℝ}
    (hdual : ∀ lam > 0,
      lam * expectedGenError P ℓ ρ - ψ (fun p ↦ lam * genError P ℓ p.2 p.1) ≤ ψ_star ρ)
    (hbound : ∀ lam > 0, ψ (fun p ↦ lam * genError P ℓ p.2 p.1) ≤ φ lam / (n : ℝ))
    (hφ : Filter.Tendsto (fun x : ℝ ↦ φ x / x) (𝓝[>] 0) (𝓝 0))
    (hbdd : ∀ y, BddAbove ((fun x : ℝ ↦ x * y - φ x) '' Set.Ioi 0)) :
    expectedGenError P ℓ ρ ≤
      halfLineGenInv (youngConjugate φ) ((n : ℝ) * ψ_star ρ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hφ_n : Filter.Tendsto (fun x : ℝ ↦ (φ x / (n : ℝ)) / x) (𝓝[>] 0) (𝓝 0) :=
    (by simpa using hφ.div_const (n : ℝ) :
      Filter.Tendsto (fun x : ℝ ↦ φ x / x / (n : ℝ)) (𝓝[>] 0) (𝓝 0)).congr'
      (eventually_nhdsWithin_of_forall fun x _ ↦ by ring)
  have hbdd_n (y : ℝ) : BddAbove ((fun x : ℝ ↦ x * y - φ x / (n : ℝ)) '' Set.Ioi 0) := by
    obtain ⟨B, hB⟩ := hbdd ((n : ℝ) * y)
    refine ⟨B / (n : ℝ), ?_⟩; rintro _ ⟨x, hx, rfl⟩; dsimp only
    rw [show x * y - φ x / (n : ℝ) = (x * ((n : ℝ) * y) - φ x) / (n : ℝ) by field_simp]
    exact div_le_div_of_nonneg_right (hB ⟨x, hx, rfl⟩) hn_pos.le
  rw [expectedGenError_def] at hdual ⊢
  exact (integral_le_halfLineGenInv_youngConjugate hdual hbound hφ_n hbdd_n).trans_eq
    (halfLineGenInv_div_nat φ hn (ψ_star ρ))

/-- General $f$-divergence expected generalization error bound: specializing
`ψ_star ν = (fDiv f_gen ν (ρ.fst.prod ρ.snd)).toReal` yields
`expectedGenError P ℓ ρ ≤
  halfLineGenInv (youngConjugate φ) (n * (fDiv f_gen ρ (ρ.fst.prod ρ.snd)).toReal) / n`. -/
theorem expectedGenError_le_halfLineGenInv_fDiv {Z H : Type*} [MeasurableSpace Z]
    [MeasurableSpace H] {n : ℕ} (hn : 0 < n) {P : Measure Z} {ℓ : H → Z → ℝ}
    {ρ : Measure ((Fin n → Z) × H)} {f_gen : ℝ → ℝ} {φ : ℝ → ℝ}
    {ψ : (((Fin n → Z) × H) → ℝ) → ℝ}
    (hdual : ∀ lam > 0, lam * expectedGenError P ℓ ρ -
      ψ (fun p ↦ lam * genError P ℓ p.2 p.1) ≤ (fDiv f_gen ρ (ρ.fst.prod ρ.snd)).toReal)
    (hbound : ∀ lam > 0, ψ (fun p ↦ lam * genError P ℓ p.2 p.1) ≤ φ lam / (n : ℝ))
    (hφ : Filter.Tendsto (fun x : ℝ ↦ φ x / x) (𝓝[>] 0) (𝓝 0))
    (hbdd : ∀ y, BddAbove ((fun x : ℝ ↦ x * y - φ x) '' Set.Ioi 0)) :
    expectedGenError P ℓ ρ ≤
      halfLineGenInv (youngConjugate φ)
        ((n : ℝ) * (fDiv f_gen ρ (ρ.fst.prod ρ.snd)).toReal) / (n : ℝ) :=
  expectedGenError_le_halfLineGenInv_of_dual hn
    (ψ_star := fun ν ↦ (fDiv f_gen ν (ρ.fst.prod ρ.snd)).toReal) hdual hbound hφ hbdd

end GeneralBound

/-! ### Section IV: Sub-Gaussian MI and Pearson $\chi^2$ Generalization Bounds -/

section SubGaussianAndChiSqBounds

private lemma sqrt_mul_sqrt_one_add_le {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) :
    √a * √(1 + c) ≤ √(2 * b * (c + 1)) := by
  have hb : 0 ≤ b := ha.trans hab
  calc √a * √(1 + c) ≤ √b * √(c + 1) := by
        rw [add_comm 1]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg _)
    _ = √(b * (c + 1)) := (Real.sqrt_mul hb _).symm
    _ ≤ √(2 * b * (c + 1)) := by refine Real.sqrt_le_sqrt ?_; nlinarith

private lemma measurable_populationRisk {Z H : Type*} [MeasurableSpace Z] [MeasurableSpace H]
    (P : Measure Z) [SFinite P] {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable (fun h : H ↦ populationRisk P ℓ h) := by
  rw [show (fun h : H ↦ populationRisk P ℓ h) = fun h ↦ ∫ z, ℓ h z ∂P by
    ext h; exact populationRisk_def P ℓ h]
  exact (hℓ.stronglyMeasurable.integral_prod_right').measurable

private lemma measurable_centeredLoss {Z H : Type*} [MeasurableSpace Z] [MeasurableSpace H]
    (P : Measure Z) [SFinite P] {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable (fun q : Z × H ↦ ℓ q.2 q.1 - populationRisk P ℓ q.2) :=
  (hℓ.comp (measurable_snd.prodMk measurable_fst)).sub
    ((measurable_populationRisk P hℓ).comp measurable_snd)

private lemma genError_eq_one_div_mul_sum {Z H : Type*} [MeasurableSpace Z] {n : ℕ}
    (hn : 0 < n) (P : Measure Z) (ℓ : H → Z → ℝ) (h : H) (S : Fin n → Z) :
    genError P ℓ h S =
      (1 / (n : ℝ)) * ∑ i : Fin n, (ℓ h (S i) - populationRisk P ℓ h) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [genError_def, empiricalRisk_def, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
  congr 1; rw [← mul_assoc, one_div_mul_cancel hn_pos.ne', one_mul]

private lemma measurable_genError {Z H : Type*} [MeasurableSpace Z] [MeasurableSpace H]
    {n : ℕ} (P : Measure Z) [SFinite P] {ℓ : H → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable (fun p : (Fin n → Z) × H ↦ genError P ℓ p.2 p.1) := by
  rw [show (fun p : (Fin n → Z) × H ↦ genError P ℓ p.2 p.1) =
    fun p ↦ (1 / (n : ℝ)) * ∑ i : Fin n, ℓ p.2 (p.1 i) - populationRisk P ℓ p.2 by
      ext p; rw [genError_def, empiricalRisk_def]]
  exact (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    hℓ.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst)))).sub
    ((measurable_populationRisk P hℓ).comp measurable_snd)

private lemma memLp_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_fun s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma hasSubgaussianMGF_prod_of_forall_fst {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : α × β → ℝ} (hf : Measurable f) {c : ℝ≥0}
    (hsub : ∀ b : β, HasSubgaussianMGF (fun a ↦ f (a, b)) c μ) :
    HasSubgaussianMGF f c (μ.prod ν) := by
  have hint_exp (t : ℝ) : Integrable (fun p : α × β ↦ Real.exp (t * f p)) (μ.prod ν) := by
    have hm : Measurable (fun p : α × β ↦ Real.exp (t * f p)) :=
      Real.measurable_exp.comp (measurable_const.mul hf)
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun b ↦ (hsub b).integrable_exp_mul t,
      Integrable.of_bound hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
        (Real.exp ((c : ℝ) * t ^ 2 / 2)) (ae_of_all _ fun b ↦ ?_)⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le), mgf] using (hsub b).mgf_le t
  refine ⟨hint_exp, fun t ↦ ?_⟩
  rw [mgf, integral_prod _ (hint_exp t), integral_integral_swap (hint_exp t)]
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    (integrable_const _) (ae_of_all _ fun b ↦ (hsub b).mgf_le t)).trans_eq
    (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])

private lemma memLp_two_prod_of_forall_fst_integral_sq_le {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : α × β → ℝ} (hf : Measurable f) {C : ℝ}
    (hmem : ∀ b : β, MemLp (fun a ↦ f (a, b)) 2 μ)
    (hsq : ∀ b : β, ∫ a, f (a, b) ^ 2 ∂μ ≤ C) :
    MemLp f 2 (μ.prod ν) ∧ ∫ p, f p ^ 2 ∂(μ.prod ν) ≤ C := by
  have hm : Measurable (fun p : α × β ↦ f p ^ 2) := hf.pow_const 2
  have hint_sq : Integrable (fun p : α × β ↦ f p ^ 2) (μ.prod ν) := by
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun b ↦ (hmem b).integrable_sq,
      Integrable.of_bound hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
        C (ae_of_all _ fun b ↦ ?_)⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hnorm_eq : (∫ a, ‖f (a, b) ^ 2‖ ∂μ) = ∫ a, f (a, b) ^ 2 ∂μ := by
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f (_, _)))]
    rw [hnorm_eq]; exact hsq b
  refine ⟨(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hint_sq, ?_⟩
  rw [integral_prod _ hint_sq, integral_integral_swap hint_sq]
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (integrable_const _) (ae_of_all _ hsq)).trans_eq
    (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])

private lemma integral_sq_average_of_iIndepFun_zero_mean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X μ) (hmem : ∀ i, MemLp (X i) 2 μ)
    (hzero : ∀ i, ∫ ω, X i ω ∂μ = 0) {K : ℝ} (hbound : ∀ i, ∫ ω, X i ω ^ 2 ∂μ ≤ K) :
    MemLp (fun ω ↦ (1 / (n : ℝ)) * ∑ i : Fin n, X i ω) 2 μ ∧
      ∫ ω, ((1 / (n : ℝ)) * ∑ i : Fin n, X i ω) ^ 2 ∂μ ≤ K / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine ⟨(memLp_finset_sum_fun Finset.univ fun i _ ↦ hmem i).const_mul (1 / (n : ℝ)), ?_⟩
  have hsum_sq : ∫ ω, (∑ i : Fin n, X i ω) ^ 2 ∂μ = ∑ i : Fin n, ∫ ω, X i ω ^ 2 ∂μ := by
    have hexp : (fun ω ↦ (∑ i : Fin n, X i ω) ^ 2) =
        fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, X i ω * X j ω := by ext ω; rw [sq, Finset.sum_mul_sum]
    have hint_ij (i j : Fin n) : Integrable (fun ω ↦ X i ω * X j ω) μ :=
      (hmem i).integrable_mul (hmem j)
    rw [hexp, integral_finset_sum_fun _ fun i _ ↦ integrable_finset_sum_fun _ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum_fun _ fun j _ ↦ hint_ij i j,
      Finset.sum_eq_single i
        (fun j _ hji ↦ by
          rw [(hindep.indepFun hji.symm).integral_fun_mul_eq_mul_integral
            (hmem i).aestronglyMeasurable (hmem j).aestronglyMeasurable, hzero i, zero_mul])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp_rw [sq]
  rw [show (fun ω ↦ ((1 / (n : ℝ)) * ∑ i : Fin n, X i ω) ^ 2) =
      fun ω ↦ (1 / (n : ℝ)) ^ 2 * (∑ i : Fin n, X i ω) ^ 2 by ext ω; ring,
    integral_const_mul, hsum_sq]
  calc (1 / (n : ℝ)) ^ 2 * ∑ i : Fin n, ∫ ω, X i ω ^ 2 ∂μ
      ≤ (1 / (n : ℝ)) ^ 2 * ((n : ℝ) * K) := by
        gcongr; exact (Finset.sum_le_sum fun i _ ↦ hbound i).trans_eq (by simp)
    _ = K / (n : ℝ) := by field_simp

/-- Sample-average sub-Gaussian concentration: if `z ↦ ℓ h z - populationRisk P ℓ h` has
`HasSubgaussianMGF · v P`, then on i.i.d. samples `S ~ Measure.pi (fun _ : Fin n ↦ P)` (`0 < n`),
`S ↦ empiricalRisk ℓ h S - populationRisk P ℓ h` has
`HasSubgaussianMGF · (v / n) (Measure.pi fun _ : Fin n ↦ P)`. -/
theorem hasSubgaussianMGF_empiricalRisk_sub_populationRisk {Z H : Type*} [MeasurableSpace Z]
    {n : ℕ} (hn : 0 < n) {P : Measure Z} [IsProbabilityMeasure P] {ℓ : H → Z → ℝ}
    {v : ℝ≥0} (h : H)
    (hsub : HasSubgaussianMGF (fun z ↦ ℓ h z - populationRisk P ℓ h) v P) :
    HasSubgaussianMGF (fun S : Fin n → Z ↦ empiricalRisk ℓ h S - populationRisk P ℓ h)
      (v / (n : ℝ≥0)) (Measure.pi fun _ : Fin n ↦ P) := by
  let μ_S : Measure (Fin n → Z) := Measure.pi (fun _ : Fin n ↦ P)
  let g : Z → ℝ := fun z ↦ ℓ h z - populationRisk P ℓ h
  have hcoord (i : Fin n) : HasSubgaussianMGF (fun S : Fin n → Z ↦ g (S i)) v μ_S := by
    change HasSubgaussianMGF (g ∘ fun f : Fin n → Z ↦ f i) v μ_S
    refine HasSubgaussianMGF.of_map
      (measurable_pi_apply (X := fun _ : Fin n ↦ Z) i).aemeasurable ?_
    have hmap : μ_S.map (Function.eval i) = P := by simp [μ_S, Measure.pi_map_eval]
    rwa [hmap]
  have hindep : iIndepFun (fun i (S : Fin n → Z) ↦ g (S i)) μ_S :=
    iIndepFun_pi (μ := fun _ : Fin n ↦ P) fun _ ↦ hsub.aemeasurable
  let c_scale : ℝ≥0 := ⟨(1 / (n : ℝ)) ^ 2, sq_nonneg _⟩
  have hscaled := (HasSubgaussianMGF.sum_of_iIndepFun hindep (s := Finset.univ)
    (c := fun _ ↦ v) fun i _ ↦ hcoord i).const_mul (1 / (n : ℝ))
  have hc_eq : c_scale * (∑ _ : Fin n, v) = v / (n : ℝ≥0) := by
    apply NNReal.eq
    rw [NNReal.coe_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_natCast]
    change (1 / (n : ℝ)) ^ 2 * ((n : ℝ) * (v : ℝ)) = (v : ℝ) / (n : ℝ); field_simp
  have hfun_eq : (fun S : Fin n → Z ↦ (1 / (n : ℝ)) * ∑ i : Fin n, g (S i)) =
      fun S : Fin n → Z ↦ empiricalRisk ℓ h S - populationRisk P ℓ h := by
    ext S; exact (genError_eq_one_div_mul_sum hn P ℓ h S).symm
  rwa [hc_eq, hfun_eq] at hscaled

/-- Sub-Gaussian mutual-information expected generalization error bound: for `0 < n`, a
probability measure `ρ` on `(Fin n → Z) × H` with `ρ.fst = Measure.pi (fun _ : Fin n ↦ P)` and
finite mutual information `mutualInfo ρ ≠ ∞`, if the centered loss is `v`-sub-Gaussian under `P`
for every `h : H`, then `p ↦ genError P ℓ p.2 p.1` is `ρ`-integrable and
`expectedGenError P ℓ ρ ≤ √(2 * (v : ℝ) * (mutualInfo ρ).toReal / n)`. -/
theorem expectedGenError_le_sqrt_two_mul_mutualInfo_div {Z H : Type*} [MeasurableSpace Z]
    [MeasurableSpace H] {n : ℕ} (hn : 0 < n) {P : Measure Z} [IsProbabilityMeasure P]
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    {ρ : Measure ((Fin n → Z) × H)} [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = Measure.pi (fun _ : Fin n ↦ P))
    (hmi : InformationTheory.mutualInfo ρ ≠ ∞) {v : ℝ≥0}
    (hsub : ∀ h : H, HasSubgaussianMGF (fun z ↦ ℓ h z - populationRisk P ℓ h) v P) :
    Integrable (fun p : (Fin n → Z) × H ↦ genError P ℓ p.2 p.1) ρ ∧
      expectedGenError P ℓ ρ ≤
        √(2 * (v : ℝ) * (InformationTheory.mutualInfo ρ).toReal / (n : ℝ)) := by
  have hsub_prod :
      HasSubgaussianMGF (fun p : (Fin n → Z) × H ↦ genError P ℓ p.2 p.1)
        (v / (n : ℝ≥0)) (ρ.fst.prod ρ.snd) :=
    hasSubgaussianMGF_prod_of_forall_fst (measurable_genError P hℓ)
      fun h ↦ by rw [hfst]; exact hasSubgaussianMGF_empiricalRisk_sub_populationRisk hn h (hsub h)
  have hkl : klDiv ρ (ρ.fst.prod ρ.snd) ≠ ∞ := by
    simpa [InformationTheory.mutualInfo_def] using hmi
  refine ⟨integrable_of_klDiv_ne_top_of_hasSubgaussianMGF hkl hsub_prod, ?_⟩
  rw [expectedGenError_def]
  have hbd := integral_le_sqrt_two_mul_klDiv_of_ne_top hkl hsub_prod
  rw [← InformationTheory.mutualInfo_def] at hbd
  refine hbd.trans_eq ?_; congr 1; simp only [NNReal.coe_div, NNReal.coe_natCast]; ring

/-- Sample-average variance decay for bounded-variance losses: if `ℓ h` is in `L²(P)` with centered
second moment `∫ z, (ℓ h z - populationRisk P ℓ h) ^ 2 ∂P ≤ K` (`0 ≤ K`), then on i.i.d. samples
`S ~ Measure.pi (fun _ : Fin n ↦ P)` (`0 < n`),
`∫ S, (empiricalRisk ℓ h S - populationRisk P ℓ h) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ P) ≤ K / n`. -/
theorem integral_sq_empiricalRisk_sub_populationRisk_le {Z H : Type*} [MeasurableSpace Z]
    {n : ℕ} (hn : 0 < n) {P : Measure Z} [IsProbabilityMeasure P] {ℓ : H → Z → ℝ}
    (h : H) (hmem : MemLp (fun z ↦ ℓ h z) 2 P) {K : ℝ} (_hK : 0 ≤ K)
    (hvar : ∫ z, (ℓ h z - populationRisk P ℓ h) ^ 2 ∂P ≤ K) :
    MemLp (fun S : Fin n → Z ↦ empiricalRisk ℓ h S - populationRisk P ℓ h) 2
        (Measure.pi fun _ : Fin n ↦ P) ∧
      ∫ S : Fin n → Z, (empiricalRisk ℓ h S - populationRisk P ℓ h) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ P) ≤ K / (n : ℝ) := by
  let μ_S : Measure (Fin n → Z) := Measure.pi (fun _ : Fin n ↦ P)
  let g : Z → ℝ := fun z ↦ ℓ h z - populationRisk P ℓ h
  have hg_mem : MemLp g 2 P := hmem.sub (memLp_const _)
  have hmap (i : Fin n) : μ_S.map (fun f : Fin n → Z ↦ f i) = P := by
    simpa [μ_S] using Measure.pi_map_eval (μ := fun _ : Fin n ↦ P) i
  have hg_map (i : Fin n) : MemLp g 2 (μ_S.map (fun f : Fin n → Z ↦ f i)) := by
    rw [hmap i]; exact hg_mem
  have hres := integral_sq_average_of_iIndepFun_zero_mean (K := K) hn
    (iIndepFun_pi (μ := fun _ : Fin n ↦ P) fun _ ↦ hg_mem.aemeasurable)
    (fun i ↦ (memLp_map_measure_iff (hg_map i).aestronglyMeasurable
      (measurable_pi_apply (X := fun _ : Fin n ↦ Z) i).aemeasurable).1 (hg_map i))
    (fun i ↦ by
      rw [← integral_map (measurable_pi_apply (X := fun _ : Fin n ↦ Z) i).aemeasurable
        (hg_map i).aestronglyMeasurable, hmap i,
        integral_sub (hmem.integrable (by norm_num)) (integrable_const _), integral_const,
        probReal_univ, smul_eq_mul, one_mul, populationRisk_def, sub_self])
    (fun i ↦ by
      rw [← integral_map (measurable_pi_apply (X := fun _ : Fin n ↦ Z) i).aemeasurable
        (hg_map i).integrable_sq.aestronglyMeasurable, hmap i]; exact hvar)
  have hfun_eq : (fun S : Fin n → Z ↦ (1 / (n : ℝ)) * ∑ i : Fin n, g (S i)) =
      fun S : Fin n → Z ↦ empiricalRisk ℓ h S - populationRisk P ℓ h := by
    ext S; exact (genError_eq_one_div_mul_sum hn P ℓ h S).symm
  have hfun_sq : (fun S : Fin n → Z ↦ ((1 / (n : ℝ)) * ∑ i : Fin n, g (S i)) ^ 2) =
      fun S : Fin n → Z ↦ (empiricalRisk ℓ h S - populationRisk P ℓ h) ^ 2 := by
    ext S; exact congrArg (· ^ 2) (congrFun hfun_eq S)
  exact ⟨by have h1 := hres.1; rwa [hfun_eq] at h1, by have h2 := hres.2; rwa [hfun_sq] at h2⟩

/-- Bounded-variance Pearson $\chi^2$ expected generalization error bound: for `0 < n`, a
probability measure `ρ` on `(Fin n → Z) × H` with `ρ.fst = Measure.pi (fun _ : Fin n ↦ P)` and
finite Pearson $\chi^2$-divergence `chiSqDiv ρ (ρ.fst.prod ρ.snd) ≠ ∞`, if the centered loss has
second moment at most `K` (`0 ≤ K`) under `P` for every `h : H`, then
`p ↦ genError P ℓ p.2 p.1` is `ρ`-integrable and
`expectedGenError P ℓ ρ ≤ √(2 * K * ((chiSqDiv ρ (ρ.fst.prod ρ.snd)).toReal + 1) / n)`. -/
theorem expectedGenError_le_sqrt_two_mul_chiSqDiv_div {Z H : Type*} [MeasurableSpace Z]
    [MeasurableSpace H] {n : ℕ} (hn : 0 < n) {P : Measure Z} [IsProbabilityMeasure P]
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    {ρ : Measure ((Fin n → Z) × H)} [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = Measure.pi (fun _ : Fin n ↦ P))
    (hchi : InformationTheory.chiSqDiv ρ (ρ.fst.prod ρ.snd) ≠ ∞)
    (hmem : ∀ h : H, MemLp (fun z ↦ ℓ h z) 2 P) {K : ℝ} (hK : 0 ≤ K)
    (hvar : ∀ h : H, ∫ z, (ℓ h z - populationRisk P ℓ h) ^ 2 ∂P ≤ K) :
    Integrable (fun p : (Fin n → Z) × H ↦ genError P ℓ p.2 p.1) ρ ∧
      expectedGenError P ℓ ρ ≤
        √(2 * K * ((InformationTheory.chiSqDiv ρ (ρ.fst.prod ρ.snd)).toReal + 1) / (n : ℝ)) := by
  obtain ⟨hf2, hsq_le⟩ :=
    memLp_two_prod_of_forall_fst_integral_sq_le ρ.fst ρ.snd (measurable_genError P hℓ)
      (fun h ↦ by
        dsimp only; rw [hfst]
        exact (integral_sq_empiricalRisk_sub_populationRisk_le hn h (hmem h) hK (hvar h)).1)
      (fun h ↦ by
        dsimp only; rw [hfst]
        exact (integral_sq_empiricalRisk_sub_populationRisk_le hn h (hmem h) hK (hvar h)).2)
  refine ⟨integrable_of_memLp_two_of_chiSqDiv_ne_top hf2 hchi, ?_⟩
  rw [expectedGenError_def]
  have hcs := ((le_abs_self _).trans
    (abs_integral_le_sqrt_integral_sq_mul_sqrt_one_add_chiSqDiv hf2 hchi)).trans
    (sqrt_mul_sqrt_one_add_le (integral_nonneg fun _ ↦ sq_nonneg _) hsq_le ENNReal.toReal_nonneg)
  refine hcs.trans_eq ?_; congr 1; ring

/-- Second-moment upper bound for sub-Gaussian random variables: any `v`-sub-Gaussian random
variable `X` under a measure `μ` satisfies
`∫ x, X x ^ 2 ∂μ ≤ 2 * (v : ℝ) * Real.exp (2 / Real.exp 1)`. -/
theorem integral_sq_le_two_mul_exp_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hsub : HasSubgaussianMGF X v μ) :
    ∫ x, X x ^ 2 ∂μ ≤ 2 * (v : ℝ) * Real.exp (2 / Real.exp 1) := by
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [integral_congr_ae
      (hsub.ae_eq_zero_of_hasSubgaussianMGF_zero.mono fun x hx ↦ show X x ^ 2 = 0 by simp [hx])]
    simp
  · have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv0)
    have hsq_exp : ∀ z : ℝ, 0 ≤ z → z ^ 2 ≤ Real.exp ((2 / Real.exp 1) * z) := fun z hz ↦ by
      rcases hz.eq_or_lt with rfl | hz_pos
      · simp
      · have hlog1 : log (z / rexp 1) ≤ z / rexp 1 - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hz_pos (Real.exp_pos 1))
        rw [Real.log_div hz_pos.ne' (Real.exp_ne_zero 1), Real.log_exp] at hlog1
        have hpow : rexp (2 * log z) = z ^ 2 := by
          rw [mul_comm, Real.exp_mul, Real.exp_log hz_pos]; norm_cast
        have hlin : 2 * log z ≤ (2 / rexp 1) * z := by
          have : 2 * (z / rexp 1) = (2 / rexp 1) * z := by ring
          linarith
        exact hpow ▸ Real.exp_le_exp.2 hlin
    let t : ℝ := (2 / Real.exp 1) / √(v : ℝ)
    have hpt (x : Ω) : X x ^ 2 / (v : ℝ) ≤ Real.exp (t * X x) + Real.exp (-t * X x) := by
      set z : ℝ := |X x| / √(v : ℝ)
      have hz_sq : z ^ 2 = X x ^ 2 / (v : ℝ) := by
        dsimp [z]; rw [div_pow, sq_abs, Real.sq_sqrt hv_pos.le]
      have h1 := hz_sq ▸ hsq_exp z (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      rw [show (2 / Real.exp 1) * z = t * |X x| by dsimp [z, t]; ring] at h1
      rcases le_total 0 (X x) with hx | hx
      · rw [abs_of_nonneg hx] at h1; linarith [Real.exp_pos (-t * X x)]
      · rw [abs_of_nonpos hx, mul_neg, ← neg_mul] at h1; linarith [Real.exp_pos (t * X x)]
    have hint_mono := integral_mono ((hsub.memLp 2).integrable_sq.div_const (v : ℝ))
      ((hsub.integrable_exp_mul t).add (hsub.integrable_exp_mul (-t))) hpt
    change (∫ x, X x ^ 2 / (v : ℝ) ∂μ) ≤
      ∫ x, (Real.exp (t * X x) + Real.exp (-t * X x)) ∂μ at hint_mono
    rw [integral_div, integral_add (hsub.integrable_exp_mul t) (hsub.integrable_exp_mul (-t))]
      at hint_mono
    have hmgf1 : ∫ x, Real.exp (t * X x) ∂μ ≤ Real.exp ((v : ℝ) * t ^ 2 / 2) := hsub.mgf_le t
    have hmgf2 : ∫ x, Real.exp (-t * X x) ∂μ ≤ Real.exp ((v : ℝ) * t ^ 2 / 2) := by
      simpa [mgf, neg_sq] using hsub.mgf_le (-t)
    have hexp_le : Real.exp ((v : ℝ) * t ^ 2 / 2) ≤ Real.exp (2 / Real.exp 1) := by
      refine Real.exp_le_exp.2 ?_
      rw [show (v : ℝ) * t ^ 2 / 2 = 2 / (Real.exp 1) ^ 2 by
        dsimp [t]; rw [div_pow, Real.sq_sqrt hv_pos.le]; field_simp]
      exact div_le_div_of_nonneg_left zero_le_two (Real.exp_pos 1)
        (by have := Real.one_le_exp zero_le_one; nlinarith [Real.exp_pos 1])
    have hdiv_le : (∫ x, X x ^ 2 ∂μ) / (v : ℝ) ≤ 2 * Real.exp (2 / Real.exp 1) := by linarith
    linarith [(div_le_iff₀ hv_pos).1 hdiv_le]

end SubGaussianAndChiSqBounds

/-! ### Section IV-A: Coordinate-Wise and Supersample Conditional Bounds -/

section RecoveringKnownResults

private lemma fst_map_coord_prod {Z H : Type*} [MeasurableSpace Z] [MeasurableSpace H]
    {n : ℕ} {P : Measure Z} [IsProbabilityMeasure P] {ρ : Measure ((Fin n → Z) × H)}
    (hfst : ρ.fst = Measure.pi (fun _ : Fin n ↦ P)) (i : Fin n) :
    (ρ.map fun p : (Fin n → Z) × H ↦ (p.1 i, p.2)).fst = P := by
  let π_i : (Fin n → Z) × H → Z × H := fun p ↦ (p.1 i, p.2)
  have hπ_meas : Measurable π_i :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  have hcomp : Prod.fst ∘ π_i = Function.eval i ∘ Prod.fst := rfl
  rw [Measure.fst, Measure.map_map measurable_fst hπ_meas, hcomp,
    ← Measure.map_map (measurable_pi_apply i) measurable_fst]
  change ρ.fst.map (Function.eval i) = P
  rw [hfst]; simp [Measure.pi_map_eval]

/-- Coordinate-wise decomposition of expected generalization error: for `0 < n`,
`expectedGenError P ℓ ρ` equals the average
`(1 / n) * ∑ i, E_{Z_i, H}[ℓ(H, Z_i) - L_P(H)]`. -/
theorem expectedGenError_eq_average_coordinate {Z H : Type*} [MeasurableSpace Z]
    [MeasurableSpace H] {n : ℕ} (hn : 0 < n) (P : Measure Z) (ℓ : H → Z → ℝ)
    (ρ : Measure ((Fin n → Z) × H))
    (hint : ∀ i : Fin n,
      Integrable (fun p : (Fin n → Z) × H ↦ ℓ p.2 (p.1 i) - populationRisk P ℓ p.2) ρ) :
    expectedGenError P ℓ ρ =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        ∫ p : (Fin n → Z) × H, (ℓ p.2 (p.1 i) - populationRisk P ℓ p.2) ∂ρ := by
  have hfun : (fun p : (Fin n → Z) × H ↦ genError P ℓ p.2 p.1) =
      fun p : (Fin n → Z) × H ↦
        (1 / (n : ℝ)) * ∑ i : Fin n, (ℓ p.2 (p.1 i) - populationRisk P ℓ p.2) := by
    ext p; exact genError_eq_one_div_mul_sum hn P ℓ p.2 p.1
  rw [expectedGenError_def, hfun, integral_const_mul, integral_finset_sum_fun _ fun i _ ↦ hint i]

private lemma integrable_and_integral_coord_of_map {Z H : Type*} [MeasurableSpace Z]
    [MeasurableSpace H] {n : ℕ} {P : Measure Z} [IsProbabilityMeasure P]
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (ρ : Measure ((Fin n → Z) × H)) (i : Fin n) {B : ℝ}
    (hmap_int : Integrable (fun q : Z × H ↦ ℓ q.2 q.1 - populationRisk P ℓ q.2)
      (ρ.map fun p : (Fin n → Z) × H ↦ (p.1 i, p.2)))
    (hmap_bd : ∫ q : Z × H, (ℓ q.2 q.1 - populationRisk P ℓ q.2)
      ∂(ρ.map fun p : (Fin n → Z) × H ↦ (p.1 i, p.2)) ≤ B) :
    Integrable (fun p : (Fin n → Z) × H ↦ ℓ p.2 (p.1 i) - populationRisk P ℓ p.2) ρ ∧
      ∫ p : (Fin n → Z) × H, (ℓ p.2 (p.1 i) - populationRisk P ℓ p.2) ∂ρ ≤ B := by
  have hm := measurable_centeredLoss P hℓ
  have hπ : Measurable (fun p : (Fin n → Z) × H ↦ (p.1 i, p.2)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hπ.aemeasurable).1 hmap_int, ?_⟩
  rwa [← integral_map hπ.aemeasurable hm.aestronglyMeasurable]

/-- Bu–Zou–Veeravalli individual-sample mutual information generalization bound:
`expectedGenError P ℓ ρ ≤ (1 / n) * ∑ i, √(2 * v * I(Z_i; H))`. -/
theorem expectedGenError_le_average_sqrt_mutualInfo {Z H : Type*} [MeasurableSpace Z]
    [MeasurableSpace H] {n : ℕ} (hn : 0 < n) {P : Measure Z} [IsProbabilityMeasure P]
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    {ρ : Measure ((Fin n → Z) × H)} [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = Measure.pi (fun _ : Fin n ↦ P))
    (hmi : ∀ i : Fin n,
      InformationTheory.mutualInfo (ρ.map fun p : (Fin n → Z) × H ↦ (p.1 i, p.2)) ≠ ∞)
    {v : ℝ≥0}
    (hsub : ∀ h : H, HasSubgaussianMGF (fun z ↦ ℓ h z - populationRisk P ℓ h) v P) :
    expectedGenError P ℓ ρ ≤
      (1 / (n : ℝ)) * ∑ i : Fin n,
        √(2 * (v : ℝ) * (InformationTheory.mutualInfo
          (ρ.map fun p : (Fin n → Z) × H ↦ (p.1 i, p.2))).toReal) := by
  have hcoord (i : Fin n) := by
    have hπ : Measurable (fun p : (Fin n → Z) × H ↦ (p.1 i, p.2)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    let ρ_i := ρ.map fun p : (Fin n → Z) × H ↦ (p.1 i, p.2)
    have : IsProbabilityMeasure ρ_i :=
      (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
    have hsub_prod : HasSubgaussianMGF (fun q : Z × H ↦ ℓ q.2 q.1 - populationRisk P ℓ q.2)
        v (ρ_i.fst.prod ρ_i.snd) :=
      hasSubgaussianMGF_prod_of_forall_fst (measurable_centeredLoss P hℓ)
        fun h ↦ by rw [fst_map_coord_prod hfst i]; exact hsub h
    have hkl : klDiv ρ_i (ρ_i.fst.prod ρ_i.snd) ≠ ∞ := by
      simpa [InformationTheory.mutualInfo_def] using hmi i
    have hbd := integral_le_sqrt_two_mul_klDiv_of_ne_top hkl hsub_prod
    rw [← InformationTheory.mutualInfo_def] at hbd
    exact integrable_and_integral_coord_of_map hℓ ρ i
      (integrable_of_klDiv_ne_top_of_hasSubgaussianMGF hkl hsub_prod) hbd
  rw [expectedGenError_eq_average_coordinate hn P ℓ ρ fun i ↦ (hcoord i).1]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hcoord i).2) (by positivity)

/-- Individual-sample Pearson $\chi^2$ expected generalization error bound:
`expectedGenError P ℓ ρ ≤ (1 / n) * ∑ i, √(2 * K * (χ²(P_{Z_i H} ‖ P_{Z_i} P_H) + 1))`. -/
theorem expectedGenError_le_average_sqrt_chiSqDiv {Z H : Type*} [MeasurableSpace Z]
    [MeasurableSpace H] {n : ℕ} (hn : 0 < n) {P : Measure Z} [IsProbabilityMeasure P]
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    {ρ : Measure ((Fin n → Z) × H)} [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = Measure.pi (fun _ : Fin n ↦ P))
    (hchi : ∀ i : Fin n,
      InformationTheory.chiSqDiv (ρ.map fun p : (Fin n → Z) × H ↦ (p.1 i, p.2))
        ((ρ.map fun p : (Fin n → Z) × H ↦ (p.1 i, p.2)).fst.prod
          (ρ.map fun p : (Fin n → Z) × H ↦ (p.1 i, p.2)).snd) ≠ ∞)
    (hmem : ∀ h : H, MemLp (fun z ↦ ℓ h z) 2 P) {K : ℝ} (_hK : 0 ≤ K)
    (hvar : ∀ h : H, ∫ z, (ℓ h z - populationRisk P ℓ h) ^ 2 ∂P ≤ K) :
    expectedGenError P ℓ ρ ≤
      (1 / (n : ℝ)) * ∑ i : Fin n,
        √(2 * K * ((InformationTheory.chiSqDiv
          (ρ.map fun p : (Fin n → Z) × H ↦ (p.1 i, p.2))
          ((ρ.map fun p : (Fin n → Z) × H ↦ (p.1 i, p.2)).fst.prod
            (ρ.map fun p : (Fin n → Z) × H ↦ (p.1 i, p.2)).snd)).toReal + 1)) := by
  have hcoord (i : Fin n) := by
    have hπ : Measurable (fun p : (Fin n → Z) × H ↦ (p.1 i, p.2)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    let ρ_i := ρ.map fun p : (Fin n → Z) × H ↦ (p.1 i, p.2)
    have : IsProbabilityMeasure ρ_i :=
      (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
    obtain ⟨hf2_i, hsq_i⟩ :=
      memLp_two_prod_of_forall_fst_integral_sq_le ρ_i.fst ρ_i.snd (measurable_centeredLoss P hℓ)
        (fun h ↦ by dsimp only; rw [fst_map_coord_prod hfst i]; exact (hmem h).sub (memLp_const _))
        (fun h ↦ by dsimp only; rw [fst_map_coord_prod hfst i]; exact hvar h)
    have hcs_i := ((le_abs_self _).trans
      (abs_integral_le_sqrt_integral_sq_mul_sqrt_one_add_chiSqDiv hf2_i (hchi i))).trans
      (sqrt_mul_sqrt_one_add_le (integral_nonneg fun _ ↦ sq_nonneg _) hsq_i ENNReal.toReal_nonneg)
    exact integrable_and_integral_coord_of_map hℓ ρ i
      (integrable_of_memLp_two_of_chiSqDiv_ne_top hf2_i (hchi i)) hcs_i
  rw [expectedGenError_eq_average_coordinate hn P ℓ ρ fun i ↦ (hcoord i).1]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hcoord i).2) (by positivity)

/-- Training sample selected from a paired supersample `z : Fin n → Z × Z` by selector `u`. -/
def supersampleSelect {Z : Type*} {n : ℕ} (z : Fin n → Z × Z) (u : Fin n → Bool) (i : Fin n) : Z :=
  if u i then (z i).1 else (z i).2

/-- Ghost sample selected from a paired supersample `z : Fin n → Z × Z` by selector `u`. -/
def supersampleGhost {Z : Type*} {n : ℕ} (z : Fin n → Z × Z) (u : Fin n → Bool) (i : Fin n) : Z :=
  if u i then (z i).2 else (z i).1

/-- Empirical-minus-ghost generalization gap `L_{S(z, u)}(h) - L_{S'(z, u)}(h)`. -/
noncomputable def supersampleDiff {Z H : Type*} {n : ℕ}
    (ℓ : H → Z → ℝ) (z : Fin n → Z × Z) (h : H) (u : Fin n → Bool) : ℝ :=
  empiricalRisk ℓ h (supersampleSelect z u) - empiricalRisk ℓ h (supersampleGhost z u)

/-- Conditional expected supersample generalization gap at fixed supersample `z` under `κ`. -/
noncomputable def supersampleGenErrorAt {Z H : Type*} [MeasurableSpace Z] [MeasurableSpace H]
    {n : ℕ} (ℓ : H → Z → ℝ) (κ : ProbabilityTheory.Kernel (Fin n → Z × Z) ((Fin n → Bool) × H))
    (z : Fin n → Z × Z) : ℝ :=
  ∫ q : (Fin n → Bool) × H, supersampleDiff ℓ z q.2 q.1 ∂(κ z)

/-- Uniform product measure on binary supersample selectors `Fin n → Bool`. -/
noncomputable def uniformBoolSeqMeasure (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi (fun _ : Fin n ↦
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)

private lemma uniformBoolSeqMeasure_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformBoolSeqMeasure n) := by
  unfold uniformBoolSeqMeasure; infer_instance

private lemma iIndepFun_uniformBoolSeqMeasure {n : ℕ} (X : Fin n → Bool → ℝ) :
    iIndepFun (fun i (u : Fin n → Bool) ↦ X i (u i)) (uniformBoolSeqMeasure n) :=
  iIndepFun_pi fun i ↦ (measurable_of_finite (X i)).aemeasurable

private lemma supersampleDiff_eq_one_div_mul_sum {Z H : Type*} {n : ℕ}
    (ℓ : H → Z → ℝ) (z : Fin n → Z × Z) (h : H) (u : Fin n → Bool) :
    supersampleDiff ℓ z h u =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        (ℓ h (supersampleSelect z u i) - ℓ h (supersampleGhost z u i)) := by
  rw [supersampleDiff, empiricalRisk_def, empiricalRisk_def, ← mul_sub, Finset.sum_sub_distrib]

private lemma measurable_supersampleDiff {Z H : Type*} [MeasurableSpace Z] [MeasurableSpace H]
    {n : ℕ} {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ)) (z : Fin n → Z × Z) :
    Measurable (fun q : (Fin n → Bool) × H ↦ supersampleDiff ℓ z q.2 q.1) := by
  rw [show (fun q : (Fin n → Bool) × H ↦ supersampleDiff ℓ z q.2 q.1) =
    fun q ↦ (1 / (n : ℝ)) * ∑ i : Fin n,
      (ℓ q.2 (supersampleSelect z q.1 i) - ℓ q.2 (supersampleGhost z q.1 i)) by
        ext q; exact supersampleDiff_eq_one_div_mul_sum ℓ z q.2 q.1]
  have hsel (i : Fin n) : Measurable (fun u : Fin n → Bool ↦ supersampleSelect z u i) :=
    Measurable.ite ((measurableSet_singleton true).preimage (measurable_pi_apply i))
      measurable_const measurable_const
  have hgh (i : Fin n) : Measurable (fun u : Fin n → Bool ↦ supersampleGhost z u i) :=
    Measurable.ite ((measurableSet_singleton true).preimage (measurable_pi_apply i))
      measurable_const measurable_const
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    (hℓ.comp (measurable_snd.prodMk ((hsel i).comp measurable_fst))).sub
      (hℓ.comp (measurable_snd.prodMk ((hgh i).comp measurable_fst))))

private lemma hasSubgaussianMGF_supersampleCoord {Z H : Type*} {n : ℕ}
    {ℓ : H → Z → ℝ} (z : Fin n → Z × Z) (h : H) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (h : H) (z₁ z₂ : Z), |ℓ h z₁ - ℓ h z₂| ≤ B) (i : Fin n) :
    HasSubgaussianMGF
      (fun u : Fin n → Bool ↦ ℓ h (supersampleSelect z u i) - ℓ h (supersampleGhost z u i))
      ⟨B ^ 2, sq_nonneg B⟩ (uniformBoolSeqMeasure n) := by
  have := uniformBoolSeqMeasure_isProbabilityMeasure n
  let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let bern : Measure Bool := ProbabilityTheory.bernoulliMeasure true false pHalf
  let f : Bool → ℝ := fun b ↦
    ℓ h (if b then (z i).1 else (z i).2) - ℓ h (if b then (z i).2 else (z i).1)
  have hf_zero : bern[f] = 0 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool,
      bernoulliMeasure_real_apply_of_mem_of_notMem pHalf
        (measurableSet_singleton true) rfl (by simp),
      bernoulliMeasure_real_apply_of_notMem_of_mem pHalf
        (measurableSet_singleton false) (by simp) rfl]
    simp [pHalf, f]; ring
  have hf_sub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (a := -B) (b := B) (measurable_of_finite f).aemeasurable
    (ae_of_all _ fun b ↦ by rw [Set.mem_Icc, ← abs_le]; cases b <;> simp [f, hbound]) hf_zero
  have hc_eq : (‖B - -B‖₊ / 2) ^ 2 = (⟨B ^ 2, sq_nonneg B⟩ : ℝ≥0) := by
    apply NNReal.eq; change (‖B - -B‖ / 2) ^ 2 = B ^ 2
    rw [sub_neg_eq_add, ← two_mul, Real.norm_of_nonneg (mul_nonneg zero_le_two hB)]; ring
  rw [show (fun u : Fin n → Bool ↦
      ℓ h (supersampleSelect z u i) - ℓ h (supersampleGhost z u i)) =
      f ∘ fun u : Fin n → Bool ↦ u i by ext u; simp [f, supersampleSelect, supersampleGhost]]
  refine HasSubgaussianMGF.of_map (measurable_pi_apply i).aemeasurable ?_
  rw [show (uniformBoolSeqMeasure n).map (fun u : Fin n → Bool ↦ u i) = bern by
    simpa [uniformBoolSeqMeasure, bern, pHalf] using Measure.pi_map_eval
      (μ := fun _ : Fin n ↦
        ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) i]
  exact hc_eq ▸ hf_sub

private lemma one_div_mul_sum_ite_eq_supersampleDiff {Z H : Type*} {n : ℕ}
    (ℓ : H → Z → ℝ) (z : Fin n → Z × Z) (h : H) :
    (fun u : Fin n → Bool ↦ (1 / (n : ℝ)) * ∑ i : Fin n,
      (ℓ h (if u i = true then (z i).1 else (z i).2) -
        ℓ h (if u i = true then (z i).2 else (z i).1))) =
      fun u ↦ supersampleDiff ℓ z h u := by
  ext u; exact (supersampleDiff_eq_one_div_mul_sum ℓ z h u).symm

private lemma hasSubgaussianMGF_supersampleDiff {Z H : Type*} {n : ℕ} (hn : 0 < n)
    {ℓ : H → Z → ℝ} (z : Fin n → Z × Z) (h : H) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (h : H) (z₁ z₂ : Z), |ℓ h z₁ - ℓ h z₂| ≤ B) :
    HasSubgaussianMGF (fun u : Fin n → Bool ↦ supersampleDiff ℓ z h u)
      (⟨B ^ 2, sq_nonneg B⟩ / (n : ℝ≥0)) (uniformBoolSeqMeasure n) := by
  have := uniformBoolSeqMeasure_isProbabilityMeasure n
  let vB : ℝ≥0 := ⟨B ^ 2, sq_nonneg B⟩
  let c_scale : ℝ≥0 := ⟨(1 / (n : ℝ)) ^ 2, sq_nonneg _⟩
  have hindep := iIndepFun_uniformBoolSeqMeasure (n := n)
    fun i b ↦ ℓ h (if b then (z i).1 else (z i).2) - ℓ h (if b then (z i).2 else (z i).1)
  have hscaled := (HasSubgaussianMGF.sum_of_iIndepFun hindep (s := Finset.univ)
    (c := fun _ ↦ vB) fun i _ ↦ hasSubgaussianMGF_supersampleCoord z h hB hbound i).const_mul
    (1 / (n : ℝ))
  have hc_eq : c_scale * (∑ _ : Fin n, vB) = vB / (n : ℝ≥0) := by
    apply NNReal.eq
    rw [NNReal.coe_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_natCast]
    change (1 / (n : ℝ)) ^ 2 * ((n : ℝ) * B ^ 2) = B ^ 2 / (n : ℝ); field_simp
  rwa [hc_eq, one_div_mul_sum_ite_eq_supersampleDiff] at hscaled

private lemma memLp_two_supersampleDiff {Z H : Type*} {n : ℕ} (hn : 0 < n)
    {ℓ : H → Z → ℝ} (z : Fin n → Z × Z) (h : H) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (h : H) (z₁ z₂ : Z), |ℓ h z₁ - ℓ h z₂| ≤ B) :
    MemLp (fun u : Fin n → Bool ↦ supersampleDiff ℓ z h u) 2 (uniformBoolSeqMeasure n) ∧
      ∫ u : Fin n → Bool, supersampleDiff ℓ z h u ^ 2 ∂(uniformBoolSeqMeasure n) ≤
        B ^ 2 / (n : ℝ) := by
  have := uniformBoolSeqMeasure_isProbabilityMeasure n
  let X : Fin n → (Fin n → Bool) → ℝ := fun i u ↦
    ℓ h (supersampleSelect z u i) - ℓ h (supersampleGhost z u i)
  have hsub_i (i : Fin n) := hasSubgaussianMGF_supersampleCoord z h hB hbound i
  have hindep := iIndepFun_uniformBoolSeqMeasure (n := n)
    fun i b ↦ ℓ h (if b then (z i).1 else (z i).2) - ℓ h (if b then (z i).2 else (z i).1)
  have hsq_i (i : Fin n) : ∫ u, X i u ^ 2 ∂(uniformBoolSeqMeasure n) ≤ B ^ 2 := by
    refine (integral_mono ((hsub_i i).memLp 2).integrable_sq
      (integrable_const (B ^ 2)) fun u ↦ ?_).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
    have habs : |X i u| ≤ B := by
      cases u i <;> simp [X, supersampleSelect, supersampleGhost, hbound]
    nlinarith [abs_nonneg (X i u), sq_abs (X i u)]
  have hres := integral_sq_average_of_iIndepFun_zero_mean hn hindep (fun i ↦ (hsub_i i).memLp 2)
    (fun i ↦ integral_eq_zero_of_hasSubgaussianMGF (hsub_i i)) hsq_i
  have hfun_eq := one_div_mul_sum_ite_eq_supersampleDiff ℓ z h
  have hfun_sq : (fun u : Fin n → Bool ↦ ((1 / (n : ℝ)) * ∑ i : Fin n,
      (ℓ h (if u i = true then (z i).1 else (z i).2) -
        ℓ h (if u i = true then (z i).2 else (z i).1))) ^ 2) =
      fun u ↦ supersampleDiff ℓ z h u ^ 2 := by
    ext u; exact congrArg (· ^ 2) (congrFun hfun_eq u)
  rcases hres with ⟨h1, h2⟩; rw [hfun_eq] at h1; rw [hfun_sq] at h2; exact ⟨h1, h2⟩

/-- Steinke–Zakynthinou fixed-supersample conditional mutual information bound: at a fixed
supersample `z : Fin n → Z × Z`, if `(κ z).fst = uniformBoolSeqMeasure n`,
`mutualInfo (κ z) ≠ ∞`, and `|ℓ h z₁ - ℓ h z₂| ≤ B`, then `supersampleDiff ℓ z` is
`(κ z)`-integrable and
`supersampleGenErrorAt ℓ κ z ≤ √(2 * B ^ 2 * (mutualInfo (κ z)).toReal / n)`. -/
theorem supersampleGenErrorAt_integral_le_sqrt_cmi {Z H : Type*} [MeasurableSpace Z]
    [MeasurableSpace H] {n : ℕ} (hn : 0 < n) {ℓ : H → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ))
    (κ : ProbabilityTheory.Kernel (Fin n → Z × Z) ((Fin n → Bool) × H))
    (z : Fin n → Z × Z) [IsProbabilityMeasure (κ z)]
    (hfst : (κ z).fst = uniformBoolSeqMeasure n)
    (hmi : InformationTheory.mutualInfo (κ z) ≠ ∞) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (h : H) (z₁ z₂ : Z), |ℓ h z₁ - ℓ h z₂| ≤ B) :
    Integrable (fun q : (Fin n → Bool) × H ↦ supersampleDiff ℓ z q.2 q.1) (κ z) ∧
      supersampleGenErrorAt ℓ κ z ≤
        √(2 * B ^ 2 * (InformationTheory.mutualInfo (κ z)).toReal / (n : ℝ)) := by
  have := uniformBoolSeqMeasure_isProbabilityMeasure n
  let vB : ℝ≥0 := ⟨B ^ 2, sq_nonneg B⟩
  have hsub_prod :
      HasSubgaussianMGF (fun q : (Fin n → Bool) × H ↦ supersampleDiff ℓ z q.2 q.1)
        (vB / (n : ℝ≥0)) ((κ z).fst.prod (κ z).snd) :=
    hasSubgaussianMGF_prod_of_forall_fst (measurable_supersampleDiff hℓ z)
      fun h ↦ by rw [hfst]; exact hasSubgaussianMGF_supersampleDiff hn z h hB hbound
  have hkl : klDiv (κ z) ((κ z).fst.prod (κ z).snd) ≠ ∞ := by
    simpa [InformationTheory.mutualInfo_def] using hmi
  refine ⟨integrable_of_klDiv_ne_top_of_hasSubgaussianMGF hkl hsub_prod, ?_⟩
  unfold supersampleGenErrorAt
  have hbd := integral_le_sqrt_two_mul_klDiv_of_ne_top hkl hsub_prod
  rw [← InformationTheory.mutualInfo_def] at hbd
  refine hbd.trans_eq ?_; congr 1
  rw [NNReal.coe_div, NNReal.coe_natCast]; change 2 * (B ^ 2 / (n : ℝ)) * _ = _; ring

/-- Steinke–Zakynthinou expected conditional mutual information bound: integrating
`supersampleGenErrorAt_integral_le_sqrt_cmi` over `P_sup` yields
`∫ z, supersampleGenErrorAt ℓ κ z ∂P_sup ≤ ∫ z, √(2 * B ^ 2 * I(U; H | S̃ = z) / n) ∂P_sup`. -/
theorem supersampleGenError_le_integral_sqrt_cmi {Z H : Type*} [MeasurableSpace Z]
    [MeasurableSpace H] {n : ℕ} (hn : 0 < n) {ℓ : H → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) (P_sup : Measure (Fin n → Z × Z))
    (κ : ProbabilityTheory.Kernel (Fin n → Z × Z) ((Fin n → Bool) × H))
    [ProbabilityTheory.IsMarkovKernel κ] (hfst : ∀ z, (κ z).fst = uniformBoolSeqMeasure n)
    (hmi : ∀ z, InformationTheory.mutualInfo (κ z) ≠ ∞) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (h : H) (z₁ z₂ : Z), |ℓ h z₁ - ℓ h z₂| ≤ B)
    (hint_lhs : Integrable (supersampleGenErrorAt ℓ κ) P_sup)
    (hint_rhs : Integrable
      (fun z ↦ √(2 * B ^ 2 * (InformationTheory.mutualInfo (κ z)).toReal / (n : ℝ))) P_sup) :
    ∫ z, supersampleGenErrorAt ℓ κ z ∂P_sup ≤
      ∫ z, √(2 * B ^ 2 * (InformationTheory.mutualInfo (κ z)).toReal / (n : ℝ)) ∂P_sup :=
  integral_mono hint_lhs hint_rhs fun z ↦
    (supersampleGenErrorAt_integral_le_sqrt_cmi hn hℓ κ z (hfst z) (hmi z) hB hbound).2

/-- Steinke–Zakynthinou expected conditional Pearson $\chi^2$ bound: integrating the conditional
$\chi^2$ bound over `P_sup` yields
`∫ z, supersampleGenErrorAt ℓ κ z ∂P_sup ≤
  ∫ z, √(2 * B ^ 2 * (χ²(P_{UH|S̃=z} ‖ P_{U|S̃=z} P_{H|S̃=z}) + 1) / n) ∂P_sup`. -/
theorem supersampleGenError_le_integral_sqrt_condChiSq {Z H : Type*} [MeasurableSpace Z]
    [MeasurableSpace H] {n : ℕ} (hn : 0 < n) {ℓ : H → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) (P_sup : Measure (Fin n → Z × Z))
    (κ : ProbabilityTheory.Kernel (Fin n → Z × Z) ((Fin n → Bool) × H))
    [ProbabilityTheory.IsMarkovKernel κ] (hfst : ∀ z, (κ z).fst = uniformBoolSeqMeasure n)
    (hchi : ∀ z, InformationTheory.chiSqDiv (κ z) ((κ z).fst.prod (κ z).snd) ≠ ∞)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ (h : H) (z₁ z₂ : Z), |ℓ h z₁ - ℓ h z₂| ≤ B)
    (hint_lhs : Integrable (supersampleGenErrorAt ℓ κ) P_sup)
    (hint_rhs : Integrable
      (fun z ↦ √(2 * B ^ 2 *
        ((InformationTheory.chiSqDiv (κ z) ((κ z).fst.prod (κ z).snd)).toReal + 1) / (n : ℝ)))
      P_sup) :
    ∫ z, supersampleGenErrorAt ℓ κ z ∂P_sup ≤
      ∫ z, √(2 * B ^ 2 *
        ((InformationTheory.chiSqDiv (κ z) ((κ z).fst.prod (κ z).snd)).toReal + 1) / (n : ℝ))
        ∂P_sup := by
  have := uniformBoolSeqMeasure_isProbabilityMeasure n
  refine integral_mono hint_lhs hint_rhs fun z ↦ ?_
  obtain ⟨hf2, hsq_le⟩ :=
    memLp_two_prod_of_forall_fst_integral_sq_le (κ z).fst (κ z).snd
      (measurable_supersampleDiff hℓ z)
      (fun h ↦ by dsimp only; rw [hfst z]; exact (memLp_two_supersampleDiff hn z h hB hbound).1)
      (fun h ↦ by dsimp only; rw [hfst z]; exact (memLp_two_supersampleDiff hn z h hB hbound).2)
  unfold supersampleGenErrorAt
  have hcs := ((le_abs_self _).trans
    (abs_integral_le_sqrt_integral_sq_mul_sqrt_one_add_chiSqDiv hf2 (hchi z))).trans
    (sqrt_mul_sqrt_one_add_le (integral_nonneg fun _ ↦ sq_nonneg _) hsq_le ENNReal.toReal_nonneg)
  refine hcs.trans_eq ?_; congr 1; ring

end RecoveringKnownResults

/-! ### Non-Vacuity Witness on `Bool` -/

section Witness

private lemma sum_prod_fin1_bool {M : Type*} [AddCommMonoid M]
    {sTrue sFalse : Fin 1 → Bool} (hs_ne : sTrue ≠ sFalse)
    (hfin1 : ∀ S : Fin 1 → Bool, S = sTrue ∨ S = sFalse) (f : (Fin 1 → Bool) × Bool → M) :
    ∑ q : (Fin 1 → Bool) × Bool, f q =
      f (sTrue, true) + f (sTrue, false) + f (sFalse, true) + f (sFalse, false) := by
  rw [Fintype.sum_prod_type, show (Finset.univ : Finset (Fin 1 → Bool)) = {sTrue, sFalse} by
      ext S; simp [hfin1 S], Finset.sum_pair hs_ne,
    show (Finset.univ : Finset Bool) = {true, false} by ext b; cases b <;> simp,
    Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; ac_rfl

/-- Concrete non-vacuous witness for `expectedGenError_le_sqrt_two_mul_mutualInfo_div`:
on `Z = Bool`, `H = Bool`, `n = 1` with `P = Ber(true, false, 1/2)`, 0-1 loss
`ℓ h z = if h ≠ z then 1 else 0` (`v = 1/4`), and joint distribution
`ρ = (1/2) δ_{(true, false)} + (1/2) δ_{(false, true)}`, we have `ρ.fst = Measure.pi (fun _ ↦ P)`,
`0 < mutualInfo ρ = ENNReal.ofReal (Real.log 2) < ∞`, and
`0 < expectedGenError P ℓ ρ = 1 / 2 ≤ √(2 * (v : ℝ) * (mutualInfo ρ).toReal / 1)`. -/
theorem exists_generalization_bound_witness :
    ∃ (P : Measure Bool) (ℓ : Bool → Bool → ℝ) (ρ : Measure ((Fin 1 → Bool) × Bool))
      (v : ℝ≥0),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure ρ ∧ Measurable (Function.uncurry ℓ) ∧
        ρ.fst = Measure.pi (fun _ : Fin 1 ↦ P) ∧
        (∀ h : Bool, HasSubgaussianMGF (fun z ↦ ℓ h z - populationRisk P ℓ h) v P) ∧
        0 < InformationTheory.mutualInfo ρ ∧ InformationTheory.mutualInfo ρ ≠ ∞ ∧
        0 < expectedGenError P ℓ ρ ∧
        expectedGenError P ℓ ρ ≤
          √(2 * (v : ℝ) * (InformationTheory.mutualInfo ρ).toReal / (1 : ℕ)) := by
  let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Measure Bool := ProbabilityTheory.bernoulliMeasure true false pHalf
  let ℓ : Bool → Bool → ℝ := fun h z ↦ if h ≠ z then 1 else 0
  let sTrue : Fin 1 → Bool := fun _ ↦ true; let sFalse : Fin 1 → Bool := fun _ ↦ false
  let ρ : Measure ((Fin 1 → Bool) × Bool) :=
    (1 / 2 : ℝ≥0) • Measure.dirac (sTrue, false) + (1 / 2 : ℝ≥0) • Measure.dirac (sFalse, true)
  have hP_real (b : Bool) : P.real {b} = 1 / 2 := by
    cases b
    · rw [bernoulliMeasure_real_apply_of_notMem_of_mem pHalf (measurableSet_singleton false)
        (by simp) rfl]; norm_num [pHalf]
    · exact bernoulliMeasure_real_apply_of_mem_of_notMem pHalf (measurableSet_singleton true)
        rfl (by simp)
  have hP_enn (b : Bool) : P {b} = 1 / 2 := by
    rw [← ofReal_measureReal, hP_real, ENNReal.ofReal_div_of_pos zero_lt_two,
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      ENNReal.smul_def, smul_eq_mul, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.coe_add]; norm_num⟩
  have hfin1_eq (S : Fin 1 → Bool) : S = sTrue ∨ S = sFalse := by
    cases h0 : S 0 <;> [right; left] <;> (ext i; rw [Fin.eq_zero i]; exact h0)
  have hs_ne : sTrue ≠ sFalse := fun h ↦ by simpa [sTrue, sFalse] using congrFun h 0
  have hρ_sing (q : (Fin 1 → Bool) × Bool) :
      ρ {q} = if q = (sTrue, false) ∨ q = (sFalse, true) then 1 / 2 else 0 := by
    have hne12 : (sTrue, false) ≠ (sFalse, true) := by simp
    simp only [ρ, add_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton q),
      ENNReal.smul_def, smul_eq_mul]
    split_ifs with hq
    · rcases hq with rfl | rfl <;> simp [hne12, Ne.symm hne12]
    · push Not at hq; simp [hq.1, hq.2]
  have hpi_sing (S : Fin 1 → Bool) : (Measure.pi (fun _ : Fin 1 ↦ P)) {S} = P {S 0} := by
    rw [show ({S} : Set (Fin 1 → Bool)) = Set.univ.pi (fun i ↦ {S i}) by ext T; simp [funext_iff],
      Measure.pi_pi, Fin.prod_univ_one]
  have hfst : ρ.fst = Measure.pi (fun _ : Fin 1 ↦ P) := by
    refine Measure.ext_of_singleton fun S ↦ ?_
    rw [Measure.fst, Measure.map_apply measurable_fst (measurableSet_singleton S),
      show (Prod.fst ⁻¹' ({S} : Set (Fin 1 → Bool)) : Set ((Fin 1 → Bool) × Bool)) =
        {(S, true)} ∪ {(S, false)} by ext ⟨T, b⟩; cases b <;> simp,
      measure_union (Set.disjoint_singleton.2 (by simp)) (measurableSet_singleton _), hpi_sing]
    rcases hfin1_eq S with rfl | rfl
    · rw [hρ_sing (sTrue, true), hρ_sing (sTrue, false), hP_enn]; simp [sTrue, hs_ne]
    · rw [hρ_sing (sFalse, true), hρ_sing (sFalse, false), hP_enn]; simp [sFalse, hs_ne.symm]
  have hsnd : ρ.snd = P := by
    refine Measure.ext_of_singleton fun b ↦ ?_
    rw [Measure.snd, Measure.map_apply measurable_snd (measurableSet_singleton b),
      show (Prod.snd ⁻¹' ({b} : Set Bool) : Set ((Fin 1 → Bool) × Bool)) =
        {(sTrue, b)} ∪ {(sFalse, b)} by
        ext ⟨T, c⟩; rcases hfin1_eq T with rfl | rfl <;> simp [hs_ne, hs_ne.symm],
      measure_union (Set.disjoint_singleton.2 (by simp [hs_ne])) (measurableSet_singleton _)]
    cases b
    · rw [hρ_sing (sTrue, false), hρ_sing (sFalse, false), hP_enn]; simp [hs_ne.symm]
    · rw [hρ_sing (sTrue, true), hρ_sing (sFalse, true), hP_enn]; simp [hs_ne]
  have hpop (h : Bool) : populationRisk P ℓ h = 1 / 2 := by
    rw [populationRisk_def, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [smul_eq_mul, hP_real, ℓ]; cases h <;> norm_num
  have hsub (h : Bool) : HasSubgaussianMGF (fun z ↦ ℓ h z - populationRisk P ℓ h) (1 / 4) P := by
    rw [show (1 / 4 : ℝ≥0) = (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 by
          apply NNReal.eq; change (1 / 4 : ℝ) = (‖(1 : ℝ) - 0‖ / 2) ^ 2; norm_num,
      show (fun z ↦ ℓ h z - populationRisk P ℓ h) = fun z ↦ ℓ h z - P[ℓ h] by
        ext z; rw [populationRisk_def]]
    exact ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := P) (a := 0) (b := 1)
      (measurable_of_finite (ℓ h)).aemeasurable
      (ae_of_all _ fun z ↦ by dsimp [ℓ]; split_ifs <;> norm_num)
  have hprod_sing (q : (Fin 1 → Bool) × Bool) :
      ((Measure.pi (fun _ : Fin 1 ↦ P)).prod P) {q} = 1 / 4 := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, hpi_sing, hP_enn, hP_enn,
      one_div, one_div, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hlog_ge : 1 / 2 ≤ log 2 := by linarith [Real.one_sub_inv_le_log_of_pos zero_lt_two]
  have hmi_eq : InformationTheory.mutualInfo ρ = ENNReal.ofReal (Real.log 2) := by
    have hρπ : ρ ≪ (Measure.pi (fun _ : Fin 1 ↦ P)).prod P :=
      TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun q ↦ by
        rw [hprod_sing q]; exact ENNReal.div_ne_zero.2 ⟨one_ne_zero, by norm_num⟩
    have hfin_ρ : IsFiniteMeasure ρ := ⟨by rw [hρ_prob.1]; exact ENNReal.one_lt_top⟩
    have : ρ.HaveLebesgueDecomposition ((Measure.pi (fun _ : Fin 1 ↦ P)).prod P) :=
      @Measure.haveLebesgueDecomposition_of_finiteMeasure _ _ ρ _ hfin_ρ inferInstance
    rw [InformationTheory.mutualInfo_def, hfst, hsnd, klDiv_eq_lintegral_klFun_of_ac hρπ,
      lintegral_fintype, sum_prod_fin1_bool hs_ne hfin1_eq]
    have hrn (q : (Fin 1 → Bool) × Bool) :
        (ρ.rnDeriv ((Measure.pi (fun _ : Fin 1 ↦ P)).prod P) q).toReal =
          (ρ {q}).toReal / (((Measure.pi (fun _ : Fin 1 ↦ P)).prod P) {q}).toReal := by
      rw [Measure.rnDeriv_eq_measure_singleton_div
        (by rw [hprod_sing q]; exact ENNReal.div_ne_zero.2 ⟨one_ne_zero, by norm_num⟩)
        (measure_ne_top _ {q}), ENNReal.toReal_div]
    simp only [hrn, hprod_sing, hρ_sing, Prod.mk.injEq, hs_ne, hs_ne.symm, Bool.true_eq_false,
      Bool.false_eq_true, and_self, and_false, false_and, or_self, or_true, true_or, ite_true,
      ite_false, ENNReal.toReal_zero, zero_div, klFun_zero]
    rw [show ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 by norm_num,
      show ((1 / 4 : ℝ≥0∞)).toReal = 1 / 4 by norm_num,
      show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
      show (1 / 2 : ℝ) / (1 / 4 : ℝ) = 2 by norm_num, klFun_apply]
    have hpos1 : 0 ≤ (2 * log 2 - 1) * (1 / 4) := by linarith
    rw [show 2 * log 2 + 1 - 2 = 2 * log 2 - 1 by ring, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by norm_num) hpos1,
      ← ENNReal.ofReal_add (by linarith) hpos1, ← ENNReal.ofReal_add (by linarith) (by norm_num)]
    congr 1; ring
  have hgen_eq : expectedGenError P ℓ ρ = 1 / 2 := by
    rw [expectedGenError_def, integral_fintype Integrable.of_finite,
      sum_prod_fin1_bool hs_ne hfin1_eq]
    simp only [Measure.real, hρ_sing, Prod.mk.injEq, hs_ne, hs_ne.symm, Bool.true_eq_false,
      Bool.false_eq_true, and_self, and_false, false_and, or_self, or_true, true_or,
      ite_true, ite_false, ENNReal.toReal_zero, show ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 by norm_num,
      smul_eq_mul, genError_def, empiricalRisk_def, hpop, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, sTrue, sFalse, ℓ]
    norm_num
  refine ⟨P, ℓ, ρ, 1 / 4, inferInstance, hρ_prob, measurable_of_finite _, hfst, hsub,
    by rw [hmi_eq]; exact ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two),
    by rw [hmi_eq]; exact ENNReal.ofReal_ne_top, by rw [hgen_eq]; norm_num, ?_⟩
  rw [hgen_eq, hmi_eq, ENNReal.toReal_ofReal (Real.log_pos one_lt_two).le,
    show ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 by norm_num]
  exact (Real.sqrt_sq (by norm_num)).symm.trans_le (Real.sqrt_le_sqrt (by norm_num; linarith))

end Witness

end Papers.arxiv_2202_03956
