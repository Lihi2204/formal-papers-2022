module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Gael Carranza, Sanath Kumar
   Krishnamurthy, Susan Athey, "Flexible and Efficient Contextual Bandits with Heterogeneous
   Treatment Effect Oracles", arXiv:2203.16668 (v2), https://arxiv.org/abs/2203.16668. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16668.ActionKernel
public import Papers.arxiv_2203_16668.RLossDefs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Instantaneous Regret, Decisional Divergence, and Randomized Policy Representations

This module formalizes expected instantaneous treatment effects (`instTreatmentEffect`), policy
instantaneous regret (`instRegret`, `trueInstRegret`), instantaneous rewards (`instReward`),
decisional divergence (`decisionalDivergence`), the inverse-CDF randomized policy representation on
arbitrary measurable context spaces (`invCdfPolicy`,
`integral_sum_kernel_eq_integral_invCdfPolicy`), and product policy distributions on finite context
spaces (`policyProductProb`, `sum_policyProductProb_ite_eq`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_16668.instTreatmentEffect`, `Papers.arxiv_2203_16668.instRegret`,
  `Papers.arxiv_2203_16668.instReward`, `Papers.arxiv_2203_16668.trueInstRegret`,
  `Papers.arxiv_2203_16668.decisionalDivergence`: instantaneous treatment effects, regret,
  rewards, and decisional divergence.
- `Papers.arxiv_2203_16668.integrable_eval_policy`,
  `Papers.arxiv_2203_16668.integrable_centeredModel_policy`,
  `Papers.arxiv_2203_16668.trueInstRegret_eq_sub_instTreatmentEffect`: integrability and
  treatment-effect difference characterizations of policy regret.
- `Papers.arxiv_2203_16668.invCdfPolicy`, `Papers.arxiv_2203_16668.measurable_invCdfPolicy`,
  `Papers.arxiv_2203_16668.integrable_integral_invCdfPolicy`,
  `Papers.arxiv_2203_16668.integral_sum_kernel_eq_integral_invCdfPolicy`: inverse-CDF randomized
  policy disintegration over $u \in [0, 1)$ on general measurable context spaces.
- `Papers.arxiv_2203_16668.policyProductProb`,
  `Papers.arxiv_2203_16668.sum_policyProductProb_ite_eq`,
  `Papers.arxiv_2203_16668.sum_policyProductProb_eq_one`: finite-context product policy measure
  $Q_p(\pi)$ and its action-marginal representation.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.16668v2`):
- Appendix B.1 (Eqs. (13)–(16)): `instTreatmentEffect`, `instRegret`, `instReward`,
  `trueInstRegret`, `decisionalDivergence`.
- Appendix B.2 (Eqs. (17)–(18)): `invCdfPolicy`, `integral_sum_kernel_eq_integral_invCdfPolicy`,
  `policyProductProb`, `sum_policyProductProb_ite_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2203_16668

section InstantaneousQuantities

variable {X : Type*} [MeasurableSpace X]

/-- Expected instantaneous treatment effect of policy $\pi$ with respect to model $g$ and
kernel $p$:
$\Phi_p^g(\pi) \coloneqq \mathbb{E}_{x \sim D_{\mathcal{X}}}\big[\langle e_{\pi(x)} - p(x),
g(x, \cdot) \rangle\big]$. -/
def instTreatmentEffect {A : Type*} [Fintype A] [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) (p : Kernel X A) (g : X → A → ℝ) (π : X → A) : ℝ :=
  ∫ x, centeredModel p g x (π x) ∂(contextMarginal D)

/-- Definitional unfolding of `instTreatmentEffect`. -/
theorem instTreatmentEffect_def {A : Type*} [Fintype A] [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) (p : Kernel X A) (g : X → A → ℝ) (π : X → A) :
    instTreatmentEffect D p g π =
      ∫ x, centeredModel p g x (π x) ∂(contextMarginal D) := by rfl

/-- Expected instantaneous regret of policy $\pi$ with respect to model $g$:
$\mathrm{Reg}_g(\pi) \coloneqq \mathbb{E}_{x \sim D_{\mathcal{X}}}\big[g(x, \pi_g(x)) -
g(x, \pi(x))\big]$. -/
def instRegret {A : Type*} [Fintype A] [Nonempty A]
    (D : Measure (X × (A → unitInterval))) (g : X → A → ℝ) (π : X → A) : ℝ :=
  ∫ x, (g x (greedyPolicy g x) - g x (π x)) ∂(contextMarginal D)

/-- Definitional unfolding of `instRegret`. -/
theorem instRegret_def {A : Type*} [Fintype A] [Nonempty A]
    (D : Measure (X × (A → unitInterval))) (g : X → A → ℝ) (π : X → A) :
    instRegret D g π =
      ∫ x, (g x (greedyPolicy g x) - g x (π x)) ∂(contextMarginal D) := by rfl

/-- True expected instantaneous reward of policy $\pi$:
$R(\pi) \coloneqq \mathbb{E}_{x \sim D_{\mathcal{X}}}\big[f^*(x, \pi(x))\big]$. -/
def instReward {A : Type*} [Countable A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D] (π : X → A) : ℝ :=
  ∫ x, condMeanReward D x (π x) ∂(contextMarginal D)

/-- Definitional unfolding of `instReward`. -/
theorem instReward_def {A : Type*} [Countable A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D] (π : X → A) :
    instReward D π = ∫ x, condMeanReward D x (π x) ∂(contextMarginal D) := by rfl

/-- True expected instantaneous regret of policy $\pi$:
$\mathrm{Reg}(\pi) \coloneqq R(\pi^*) - R(\pi)$. -/
def trueInstRegret {A : Type*} [Fintype A] [Nonempty A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D] (π : X → A) : ℝ :=
  instReward D (optimalPolicy D) - instReward D π

/-- Definitional unfolding of `trueInstRegret`. -/
theorem trueInstRegret_def {A : Type*} [Fintype A] [Nonempty A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D] (π : X → A) :
    trueInstRegret D π = instReward D (optimalPolicy D) - instReward D π := by rfl

/-- Decisional divergence (expected inverse propensity) between kernel $p$ and policy $\pi$:
$V(p, \pi) \coloneqq \mathbb{E}_{x \sim D_{\mathcal{X}}}\left[\frac{1}{p(\pi(x) \mid x)}\right]$. -/
def decisionalDivergence {A : Type*} [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) (p : Kernel X A) (π : X → A) : ℝ :=
  ∫ x, 1 / (p x).real {π x} ∂(contextMarginal D)

/-- Definitional unfolding of `decisionalDivergence`. -/
theorem decisionalDivergence_def {A : Type*} [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) (p : Kernel X A) (π : X → A) :
    decisionalDivergence D p π = ∫ x, 1 / (p x).real {π x} ∂(contextMarginal D) := by rfl

/-- Nonnegativity of `decisionalDivergence` for any kernel and policy. -/
theorem decisionalDivergence_nonneg {A : Type*} [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) (p : Kernel X A) (π : X → A) :
    0 ≤ decisionalDivergence D p π :=
  integral_nonneg fun _ ↦ one_div_nonneg.mpr measureReal_nonneg

/-- Integrability of `x ↦ h x (π x)` for a bounded measurable model `h` and measurable `π`. -/
theorem integrable_eval_policy {A : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {h : X → A → ℝ} (hh : IsBoundedMeasurableModel h)
    {π : X → A} (hπ : Measurable π) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable (fun x ↦ h x (π x)) μ := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have heq : (fun x ↦ h x (π x)) = fun x ↦ ∑ a : A, if π x = a then h x a else 0 := by
    ext x; simp
  have hmeas : Measurable (fun x ↦ h x (π x)) := by
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      Measurable.ite (hπ (measurableSet_singleton a)) (hh.measurable a) measurable_const
  obtain ⟨M, hb⟩ := hh.exists_bound
  refine Integrable.mono' (integrable_const M) hmeas.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hb x (π x)

/-- Integrability of `x ↦ centeredModel p h x (π x)` for bounded measurable `h` and measurable
`π`. -/
theorem integrable_centeredModel_policy {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A]
    (p : Kernel X A) [IsMarkovKernel p]
    {h : X → A → ℝ} (hh : IsBoundedMeasurableModel h)
    {π : X → A} (hπ : Measurable π) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable (fun x ↦ centeredModel p h x (π x)) μ :=
  integrable_eval_policy (hh.centeredModel p) hπ μ

/-- Instantaneous regret `instRegret D g π` is always nonnegative. -/
theorem instRegret_nonneg {A : Type*} [Fintype A] [Nonempty A]
    (D : Measure (X × (A → unitInterval))) (g : X → A → ℝ) (π : X → A) :
    0 ≤ instRegret D g π :=
  integral_nonneg fun x ↦ sub_nonneg.mpr (le_greedyPolicy g x (π x))

/-- Instantaneous regret of the greedy policy $\pi_g$ with respect to $g$ is zero. -/
@[simp]
theorem instRegret_greedyPolicy {A : Type*} [Fintype A] [Nonempty A]
    (D : Measure (X × (A → unitInterval))) (g : X → A → ℝ) :
    instRegret D g (greedyPolicy g) = 0 := by
  simp [instRegret_def]

/-- Equivalence $\mathrm{Reg}_g(\pi) = \Phi_p^g(\pi_g) - \Phi_p^g(\pi)$ for any kernel $p$,
bounded measurable model $g$, and measurable policy $\pi$. -/
theorem instRegret_eq_sub_instTreatmentEffect {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p]
    {g : X → A → ℝ} (hg : IsBoundedMeasurableModel g)
    {π : X → A} (hπ : Measurable π) :
    instRegret D g π =
      instTreatmentEffect D p g (greedyPolicy g) - instTreatmentEffect D p g π := by
  rw [instRegret_def, instTreatmentEffect_def, instTreatmentEffect_def]
  have hi1 :=
    integrable_centeredModel_policy p hg (measurable_greedyPolicy hg.measurable) (contextMarginal D)
  have hi2 := integrable_centeredModel_policy p hg hπ (contextMarginal D)
  rw [← integral_sub hi1 hi2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [centeredModel_apply]

/-- Integral representation of `trueInstRegret D π` for measurable `π`. -/
theorem trueInstRegret_eq_integral {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    {π : X → A} (hπ : Measurable π) :
    trueInstRegret D π =
      ∫ x, (condMeanReward D x (optimalPolicy D x) - condMeanReward D x (π x))
        ∂(contextMarginal D) := by
  rw [trueInstRegret_def, instReward_def, instReward_def]
  have hf_bm := isBoundedMeasurableModel_condMeanReward D
  have hi1 := integrable_eval_policy hf_bm (measurable_optimalPolicy D) (contextMarginal D)
  have hi2 := integrable_eval_policy hf_bm hπ (contextMarginal D)
  exact (integral_sub hi1 hi2).symm

/-- `trueInstRegret D π` is nonnegative for every measurable policy `π`. -/
theorem trueInstRegret_nonneg {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    {π : X → A} (hπ : Measurable π) :
    0 ≤ trueInstRegret D π := by
  rw [trueInstRegret_eq_integral D hπ]
  exact integral_nonneg fun x ↦ sub_nonneg.mpr (le_condMeanReward_optimalPolicy D x (π x))

/-- `trueInstRegret D (optimalPolicy D)` is zero. -/
@[simp]
theorem trueInstRegret_optimalPolicy {A : Type*} [Fintype A] [Nonempty A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D] :
    trueInstRegret D (optimalPolicy D) = 0 := by
  simp [trueInstRegret_def]

/-- Under any true treatment effect decomposition $f^*(x, a) = g^*(x, a) + h^*(x)$,
$\mathrm{Reg}(\pi) = \mathrm{Reg}_{g^*}(\pi)$. -/
theorem trueInstRegret_eq_instRegret_of_isTreatmentEffectDecomp {A : Type*} [Fintype A]
    [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    {gStar : X → A → ℝ}
    {hStar : X → ℝ} (hDecomp : IsTreatmentEffectDecomp D gStar hStar)
    {π : X → A} (hπ : Measurable π) :
    trueInstRegret D π = instRegret D gStar π := by
  rw [trueInstRegret_eq_integral D hπ, instRegret_def,
    optimalPolicy_eq_of_isTreatmentEffectDecomp hDecomp]
  rw [isTreatmentEffectDecomp_iff] at hDecomp
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hDecomp x (greedyPolicy gStar x), hDecomp x (π x)]
  ring

/-- Under any true treatment effect decomposition $f^*(x, a) = g^*(x, a) + h^*(x)$,
$\mathrm{Reg}(\pi) = \Phi_p^{g^*}(\pi^*) - \Phi_p^{g^*}(\pi)$ for any kernel $p$. -/
theorem trueInstRegret_eq_sub_instTreatmentEffect {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p]
    {gStar : X → A → ℝ} (hgStar : IsBoundedMeasurableModel gStar)
    {hStar : X → ℝ} (hDecomp : IsTreatmentEffectDecomp D gStar hStar)
    {π : X → A} (hπ : Measurable π) :
    trueInstRegret D π =
      instTreatmentEffect D p gStar (optimalPolicy D) - instTreatmentEffect D p gStar π := by
  rw [trueInstRegret_eq_instRegret_of_isTreatmentEffectDecomp D hDecomp hπ,
    instRegret_eq_sub_instTreatmentEffect D p hgStar hπ,
    optimalPolicy_eq_of_isTreatmentEffectDecomp hDecomp]

private def cumProb {A : Type*} [Fintype A] [MeasurableSpace A]
    (p : Kernel X A) (x : X) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card A) ↦ (j : ℕ) < k),
    (p x).real {(Fintype.equivFin A).symm j}

@[simp]
private lemma cumProb_zero {A : Type*} [Fintype A] [MeasurableSpace A]
    (p : Kernel X A) (x : X) : cumProb p x 0 = 0 := by
  simp [cumProb]

private lemma cumProb_nonneg {A : Type*} [Fintype A] [MeasurableSpace A]
    (p : Kernel X A) (x : X) (k : ℕ) : 0 ≤ cumProb p x k :=
  Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

private lemma cumProb_card {A : Type*} [Fintype A] [MeasurableSpace A]
    (p : Kernel X A) [IsMarkovKernel p] [MeasurableSingletonClass A] (x : X) :
    cumProb p x (Fintype.card A) = 1 := by
  have hfilt : Finset.univ.filter (fun j : Fin (Fintype.card A) ↦ (j : ℕ) < Fintype.card A) =
      Finset.univ := by
    ext j; simp
  rw [cumProb, hfilt]
  exact (Fintype.sum_equiv (Fintype.equivFin A).symm _ _ fun _ ↦ rfl).trans
    (sum_measureReal_singleton p x)

private lemma cumProb_succ {A : Type*} [Fintype A] [MeasurableSpace A]
    (p : Kernel X A) (x : X) {k : ℕ} (hk : k < Fintype.card A) :
    cumProb p x (k + 1) =
      cumProb p x k + (p x).real {(Fintype.equivFin A).symm ⟨k, hk⟩} := by
  have hfilt :
      Finset.univ.filter (fun j : Fin (Fintype.card A) ↦ (j : ℕ) < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin (Fintype.card A) ↦ (j : ℕ) < k)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [cumProb, hfilt, Finset.sum_insert (by simp)]
  exact add_comm _ _

private lemma cumProb_mono {A : Type*} [Fintype A] [MeasurableSpace A]
    (p : Kernel X A) (x : X) : Monotone (cumProb p x) := by
  intro k₁ k₂ hk
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun _ _ _ ↦ measureReal_nonneg)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  omega

private lemma cumProb_le_one {A : Type*} [Fintype A] [MeasurableSpace A]
    (p : Kernel X A) [IsMarkovKernel p] [MeasurableSingletonClass A] (x : X) (k : ℕ) :
    cumProb p x k ≤ 1 := by
  by_cases hk : k ≤ Fintype.card A
  · exact (cumProb_mono p x hk).trans (cumProb_card p x).le
  · have hfilt : Finset.univ.filter (fun j : Fin (Fintype.card A) ↦ (j : ℕ) < k) =
        Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    rw [cumProb, hfilt]
    exact (Fintype.sum_equiv (Fintype.equivFin A).symm _ _ fun _ ↦ rfl).trans
      (sum_measureReal_singleton p x) |>.le

@[fun_prop]
private lemma measurable_cumProb {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : Kernel X A) (k : ℕ) :
    Measurable (fun x ↦ cumProb p x k) :=
  Finset.measurable_sum _ fun _ _ ↦
    (p.measurable_coe (measurableSet_singleton _)).ennreal_toReal

/-- Inverse-CDF deterministic policy $\pi_u : \mathcal{X} \to \mathcal{A}$ indexed by
$u \in \mathbb{R}$ for a Markov kernel $p$: for $u \in [0, 1)$, $\pi_u(x) = e(k)$ where $k$ is
the unique index satisfying $F_{p, x}(k) \le u < F_{p, x}(k + 1)$. -/
def invCdfPolicy {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : Kernel X A) [IsMarkovKernel p] (u : ℝ) (x : X) : A :=
  if hu : 0 ≤ u ∧ u < 1 then
    let k := Nat.find (⟨Fintype.card A - 1, by
      have hK : 1 ≤ Fintype.card A := Fintype.card_pos
      rw [Nat.sub_add_cancel hK, cumProb_card p x]
      exact hu.2⟩ : ∃ k : ℕ, u < cumProb p x (k + 1))
    (Fintype.equivFin A).symm ⟨k, by
      have hK : 1 ≤ Fintype.card A := Fintype.card_pos
      have hle : k ≤ Fintype.card A - 1 := Nat.find_le (by
        rw [Nat.sub_add_cancel hK, cumProb_card p x]
        exact hu.2)
      omega⟩
  else
    Classical.arbitrary A

private lemma invCdfPolicy_eq_iff {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : Kernel X A) [IsMarkovKernel p] {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (x : X) {k : ℕ} (hk : k < Fintype.card A) :
    invCdfPolicy p u x = (Fintype.equivFin A).symm ⟨k, hk⟩ ↔
      cumProb p x k ≤ u ∧ u < cumProb p x (k + 1) := by
  have hex : ∃ m : ℕ, u < cumProb p x (m + 1) := ⟨Fintype.card A - 1, by
    have hK : 1 ≤ Fintype.card A := Fintype.card_pos
    rw [Nat.sub_add_cancel hK, cumProb_card p x]
    exact hu1⟩
  have hspec : u < cumProb p x (Nat.find hex + 1) := Nat.find_spec hex
  unfold invCdfPolicy
  split_ifs with hnot
  · rw [(Fintype.equivFin A).symm.injective.eq_iff, Fin.mk.injEq]
    constructor
    · intro hk_eq
      refine ⟨?_, hk_eq ▸ hspec⟩
      by_cases hk0 : k = 0
      · rw [hk0, cumProb_zero]; exact hu0
      · have hmin := Nat.find_min hex (show k - 1 < Nat.find hex by omega)
        rw [Nat.sub_add_cancel (by omega)] at hmin
        exact le_of_not_gt hmin
    · rintro ⟨hle, hlt⟩
      refine le_antisymm (Nat.find_le hlt) ?_
      by_contra! hj
      have hmono := cumProb_mono p x (show Nat.find hex + 1 ≤ k by omega)
      exact not_lt_of_ge (hmono.trans hle) hspec
  · exact absurd ⟨hu0, hu1⟩ hnot

/-- For every $u \in \mathbb{R}$, `invCdfPolicy p u` is a measurable policy $\mathcal{X} \to
\mathcal{A}$. -/
@[fun_prop]
theorem measurable_invCdfPolicy {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : Kernel X A) [IsMarkovKernel p] (u : ℝ) :
    Measurable (invCdfPolicy p u) := by
  by_cases hu : 0 ≤ u ∧ u < 1
  · have hpre : ∀ a : A, MeasurableSet {x : X | invCdfPolicy p u x = a} := by
      intro a
      let i := Fintype.equivFin A a
      have ha_eq : (Fintype.equivFin A).symm ⟨i, i.isLt⟩ = a := by simp [i]
      have heq : {x : X | invCdfPolicy p u x = a} =
          {x : X | cumProb p x i ≤ u} ∩ {x : X | u < cumProb p x (i + 1)} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        rw [← ha_eq, invCdfPolicy_eq_iff p hu.1 hu.2 x i.isLt]
      rw [heq]
      exact (measurableSet_le (measurable_cumProb p i) measurable_const).inter
        (measurableSet_lt measurable_const (measurable_cumProb p (i + 1)))
    intro s _
    rw [show invCdfPolicy p u ⁻¹' s = ⋃ a ∈ s, {x : X | invCdfPolicy p u x = a} by ext x; simp]
    exact MeasurableSet.biUnion s.to_countable fun a _ ↦ hpre a
  · have heq : invCdfPolicy p u = fun _ ↦ Classical.arbitrary A := by
      ext x; simp [invCdfPolicy, hu]
    rw [heq]
    exact measurable_const

private lemma measurable_uncurry_invCdfPolicy {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : Kernel X A) [IsMarkovKernel p] :
    Measurable (fun q : X × ℝ ↦ invCdfPolicy p q.2 q.1) := by
  have hpre : ∀ a : A, MeasurableSet {q : X × ℝ | invCdfPolicy p q.2 q.1 = a} := by
    intro a
    let i := Fintype.equivFin A a
    have ha_eq : (Fintype.equivFin A).symm ⟨i, i.isLt⟩ = a := by simp [i]
    let S₁ : Set (X × ℝ) := (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) ∩
      ({q : X × ℝ | cumProb p q.1 i ≤ q.2} ∩ {q : X × ℝ | q.2 < cumProb p q.1 (i + 1)})
    have hS₁ : MeasurableSet S₁ :=
      (MeasurableSet.univ.prod measurableSet_Ico).inter
        ((measurableSet_le ((measurable_cumProb p i).comp measurable_fst) measurable_snd).inter
          (measurableSet_lt measurable_snd ((measurable_cumProb p (i + 1)).comp measurable_fst)))
    have hmem : ∀ x u, (x, u) ∈ S₁ ↔ (0 ≤ u ∧ u < 1) ∧ invCdfPolicy p u x = a := by
      intro x u
      simp only [S₁, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, Set.mem_Ico, true_and,
        Set.mem_ofPred_eq]
      by_cases hu : 0 ≤ u ∧ u < 1
      · have hiff := invCdfPolicy_eq_iff p hu.1 hu.2 x i.isLt
        rw [ha_eq] at hiff
        simp [hu, hiff]
      · simp [hu]
    by_cases ha : a = Classical.arbitrary A
    · have heq : {q : X × ℝ | invCdfPolicy p q.2 q.1 = a} =
          S₁ ∪ (Set.univ ×ˢ (Set.Ico (0 : ℝ) 1)ᶜ) := by
        ext ⟨x, u⟩
        simp only [Set.mem_ofPred_eq, Set.mem_union, hmem x u, Set.mem_prod, Set.mem_univ,
          Set.mem_compl_iff, Set.mem_Ico, true_and]
        by_cases hu : 0 ≤ u ∧ u < 1
        · simp [hu]
        · simp [invCdfPolicy, hu, ha]
      rw [heq]
      exact hS₁.union (MeasurableSet.univ.prod measurableSet_Ico.compl)
    · have heq : {q : X × ℝ | invCdfPolicy p q.2 q.1 = a} = S₁ := by
        ext ⟨x, u⟩
        simp only [Set.mem_ofPred_eq, hmem x u]
        by_cases hu : 0 ≤ u ∧ u < 1
        · simp [hu]
        · simp [invCdfPolicy, hu, Ne.symm ha]
      rw [heq]
      exact hS₁
  intro s _
  rw [show (fun q : X × ℝ ↦ invCdfPolicy p q.2 q.1) ⁻¹' s =
      ⋃ a ∈ s, {q : X × ℝ | invCdfPolicy p q.2 q.1 = a} by ext q; simp]
  exact MeasurableSet.biUnion s.to_countable fun a _ ↦ hpre a

private lemma integral_Ico_ite_invCdfPolicy {A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : Kernel X A) [IsMarkovKernel p] (x : X) (a : A) :
    ∫ u in Set.Ico (0 : ℝ) 1, (if invCdfPolicy p u x = a then (1 : ℝ) else 0) =
      (p x).real {a} := by
  let i := Fintype.equivFin A a
  have ha_eq : (Fintype.equivFin A).symm ⟨i, i.isLt⟩ = a := by simp [i]
  have hinter : (Set.Ico (0 : ℝ) 1).indicator
      (fun u ↦ if invCdfPolicy p u x = a then (1 : ℝ) else 0) =
      (Set.Ico (cumProb p x i) (cumProb p x (i + 1))).indicator (1 : ℝ → ℝ) := by
    ext u
    simp only [Set.indicator_apply, Set.mem_Ico, Pi.one_apply]
    by_cases hu : 0 ≤ u ∧ u < 1
    · have hiff := invCdfPolicy_eq_iff p hu.1 hu.2 x i.isLt
      rw [ha_eq] at hiff
      by_cases hmem : invCdfPolicy p u x = a
      · have h2 := hiff.mp hmem
        simp [hu, hmem, h2]
      · have h2 : ¬ (cumProb p x i ≤ u ∧ u < cumProb p x (i + 1)) := fun h ↦ hmem (hiff.mpr h)
        simp [hu, hmem, h2]
    · have hnot : ¬ (cumProb p x i ≤ u ∧ u < cumProb p x (i + 1)) := by
        rintro ⟨h1, h2⟩
        exact hu ⟨(cumProb_nonneg p x i).trans h1, h2.trans_le (cumProb_le_one p x _)⟩
      simp [hu, hnot]
  rw [← integral_indicator measurableSet_Ico, hinter,
    integral_indicator_one measurableSet_Ico,
    Real.volume_real_Ico_of_le (cumProb_mono p x (Nat.le_succ _)),
    cumProb_succ p x i.isLt, add_sub_cancel_left]
  simp [i]

private lemma integrable_uncurry_invCdfPolicy {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (p : Kernel X A) [IsMarkovKernel p]
    {h : X → A → ℝ} (hh : IsBoundedMeasurableModel h) :
    Integrable (fun q : X × ℝ ↦ h q.1 (invCdfPolicy p q.2 q.1))
      (μ.prod (volume.restrict (Set.Ico (0 : ℝ) 1))) := by
  classical
  have hjoint_meas : Measurable (fun q : X × ℝ ↦ h q.1 (invCdfPolicy p q.2 q.1)) := by
    have heq : (fun q : X × ℝ ↦ h q.1 (invCdfPolicy p q.2 q.1)) =
        fun q ↦ ∑ a : A, if invCdfPolicy p q.2 q.1 = a then h q.1 a else 0 := by
      ext q; simp
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      Measurable.ite ((measurable_uncurry_invCdfPolicy p) (measurableSet_singleton a))
        ((hh.measurable a).comp measurable_fst) measurable_const
  obtain ⟨M, hb⟩ := hh.exists_bound
  exact Integrable.mono' (integrable_const M) hjoint_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun q ↦ by
      simpa [Real.norm_eq_abs] using hb q.1 (invCdfPolicy p q.2 q.1))

/-- Integrability of the inverse-CDF randomized policy expectation $u \mapsto \int_{\mathcal{X}}
h(x, \pi_u(x))\, d\mu(x)$ over $u \in [0, 1)$. -/
theorem integrable_integral_invCdfPolicy {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (p : Kernel X A) [IsMarkovKernel p]
    {h : X → A → ℝ} (hh : IsBoundedMeasurableModel h) :
    Integrable (fun u : ℝ ↦ ∫ x, h x (invCdfPolicy p u x) ∂μ)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hν_prob : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num
  exact (integrable_uncurry_invCdfPolicy μ p hh).integral_prod_right

/-- Randomized-policy Fubini identity on arbitrary measurable context spaces: for any probability
measure $\mu$ on $\mathcal{X}$, Markov kernel $p$, and bounded measurable function
$h : \mathcal{X} \times \mathcal{A} \to \mathbb{R}$,
$\int_{\mathcal{X}} \sum_{a \in \mathcal{A}} p(a \mid x)\, h(x, a)\, d\mu(x) =
\int_0^1 \big(\int_{\mathcal{X}} h(x, \pi_u(x))\, d\mu(x)\big)\, du$. -/
theorem integral_sum_kernel_eq_integral_invCdfPolicy {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (p : Kernel X A) [IsMarkovKernel p]
    {h : X → A → ℝ} (hh : IsBoundedMeasurableModel h) :
    ∫ x, ∑ a : A, (p x).real {a} * h x a ∂μ =
      ∫ u in Set.Ico (0 : ℝ) 1, ∫ x, h x (invCdfPolicy p u x) ∂μ := by
  classical
  let ν : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num
  rw [← integral_integral_swap (integrable_uncurry_invCdfPolicy μ p hh)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hsplit : (fun u : ℝ ↦ h x (invCdfPolicy p u x)) =
      fun u ↦ ∑ a : A, (if invCdfPolicy p u x = a then (1 : ℝ) else 0) * h x a := by
    ext u; simp
  rw [hsplit]
  have hint_a : ∀ a : A,
      Integrable (fun u : ℝ ↦ (if invCdfPolicy p u x = a then (1 : ℝ) else 0) * h x a) ν := by
    intro a
    have hmeas : Measurable (fun u : ℝ ↦ if invCdfPolicy p u x = a then (1 : ℝ) else 0) :=
      Measurable.ite ((measurable_uncurry_invCdfPolicy p).comp measurable_prodMk_left
        (measurableSet_singleton a)) measurable_const measurable_const
    exact (Integrable.mono' (integrable_const 1) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ by split_ifs <;> simp)).mul_const (h x a)
  rw [integral_finsetSum Finset.univ fun a _ ↦ hint_a a]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_mul_const, integral_Ico_ite_invCdfPolicy p x a]

/-- Product probability weight $Q_p(\pi) \coloneqq \prod_{x \in \mathcal{X}} p(\pi(x) \mid x)$
over deterministic policies $\pi : \mathcal{X} \to \mathcal{A}$ when $\mathcal{X}$ is finite. -/
def policyProductProb {X' A : Type*} [Fintype X'] [MeasurableSpace X']
    [MeasurableSpace A] (p : Kernel X' A) (π : X' → A) : ℝ :=
  ∏ x : X', (p x).real {π x}

/-- Definitional unfolding of `policyProductProb`. -/
theorem policyProductProb_def {X' A : Type*} [Fintype X'] [MeasurableSpace X']
    [MeasurableSpace A] (p : Kernel X' A) (π : X' → A) :
    policyProductProb p π = ∏ x : X', (p x).real {π x} := by rfl

private lemma sum_fun_prod_eq_prod_sum {X' A : Type*} [Fintype X'] [DecidableEq X'] [Fintype A]
    (f : X' → A → ℝ) :
    ∑ π : X' → A, ∏ x : X', f x (π x) = ∏ x : X', ∑ a : A, f x a := by
  classical
  rw [Finset.prod_sum Finset.univ (fun _ ↦ (Finset.univ : Finset A)) f]
  symm
  refine Finset.sum_bij (fun g _ x ↦ g x (Finset.mem_univ x))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun g₁ _ g₂ _ h ↦ by ext x hx; exact congrFun h x)
    (fun π _ ↦ ⟨fun x _ ↦ π x, Finset.mem_pi.mpr fun _ _ ↦ Finset.mem_univ _, rfl⟩)
    (fun g _ ↦ ?_)
  exact Finset.prod_attach (Finset.univ : Finset X')
    fun x ↦ f x (g x (Finset.mem_univ x))

/-- Marginal identity connecting a Markov kernel $p$ and its induced product distribution $Q_p$
over deterministic policies:
$\sum_{\pi \in \Psi} \mathbb{I}\{\pi(x_0) = a\} Q_p(\pi) = p(a \mid x_0)$. -/
theorem sum_policyProductProb_ite_eq {X' A : Type*} [Fintype X'] [DecidableEq X']
    [MeasurableSpace X'] [Fintype A] [DecidableEq A] [MeasurableSpace A]
    [MeasurableSingletonClass A]
    (p : Kernel X' A) [IsMarkovKernel p] (x₀ : X') (a : A) :
    ∑ π : X' → A, (if π x₀ = a then policyProductProb p π else 0) = (p x₀).real {a} := by
  classical
  have hsum_prod :
      ∑ π : X' → A, (∏ x : X', if x = x₀ then (if π x = a then (p x).real {π x} else 0)
        else (p x).real {π x}) =
      ∏ x : X', ∑ a' : A, (if x = x₀ then (if a' = a then (p x).real {a'} else 0)
        else (p x).real {a'}) :=
    sum_fun_prod_eq_prod_sum fun x a' ↦
      if x = x₀ then (if a' = a then (p x).real {a'} else 0) else (p x).real {a'}
  have hlhs : ∀ π : X' → A,
      (∏ x : X', if x = x₀ then (if π x = a then (p x).real {π x} else 0)
        else (p x).real {π x}) =
      if π x₀ = a then policyProductProb p π else 0 := by
    intro π
    by_cases hπ : π x₀ = a
    · split_ifs
      rw [policyProductProb_def]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      split_ifs with hx hπ'
      · rfl
      · subst hx; contradiction
      · rfl
    · split_ifs
      refine Finset.prod_eq_zero (Finset.mem_univ x₀) ?_
      split_ifs <;> first | rfl | contradiction
  have hrhs :
      ∏ x : X', ∑ a' : A, (if x = x₀ then (if a' = a then (p x).real {a'} else 0)
        else (p x).real {a'}) = (p x₀).real {a} := by
    calc
      ∏ x : X', ∑ a' : A, (if x = x₀ then (if a' = a then (p x).real {a'} else 0)
          else (p x).real {a'})
        = ∑ a' : A, (if x₀ = x₀ then (if a' = a then (p x₀).real {a'} else 0)
            else (p x₀).real {a'}) := by
            refine Finset.prod_eq_single x₀ (fun x _ hx ↦ ?_)
              (fun h ↦ absurd (Finset.mem_univ x₀) h)
            simp [hx, sum_measureReal_singleton p x]
      _ = (p x₀).real {a} := by simp
  simp_rw [hlhs] at hsum_prod
  exact hsum_prod.trans hrhs

/-- Total probability mass of `policyProductProb p` over $\Psi = \mathcal{A}^{\mathcal{X}}$
equals $1$. -/
theorem sum_policyProductProb_eq_one {X' A : Type*} [Fintype X'] [DecidableEq X']
    [MeasurableSpace X'] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : Kernel X' A) [IsMarkovKernel p] :
    ∑ π : X' → A, policyProductProb p π = 1 := by
  classical
  have h := sum_fun_prod_eq_prod_sum (fun (x : X') (a : A) ↦ (p x).real {a})
  simp only [sum_measureReal_singleton p, Finset.prod_const_one] at h
  exact h

end InstantaneousQuantities

end Papers.arxiv_2203_16668
