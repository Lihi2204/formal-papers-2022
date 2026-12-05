module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abel Jansma, "Higher-Order Interactions and
   Their Duals Reveal Synergy and Logical Dependence beyond Shannon-Information",
   arXiv:2205.04440 (v2), https://arxiv.org/abs/2205.04440, DOI:
   https://doi.org/10.3390/e25040648. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Polymatroid
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.Order.MobiusInversion.Inversion
public import PaperLib.Order.MobiusInversion.ZetaPolynomial

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Higher-Order Mutual Information via Möbius Inversion

This module formalizes Section 2.2 and the opening three-variable mutual information inequality of
Section 4 of `infoPaper_for_arxiv.tex` (Abel Jansma, *"Higher-Order Interactions and Their Duals
Reveal Synergy and Logical Dependence beyond Shannon-Information"*, `arXiv:2205.04440v2`,
*Entropy* 2023):

- **Boolean powerset Möbius function and Rota inversion**: closed-form evaluation
  $\mu(s, t) = (-1)^{|t| - |s|}$ for comparable finite subsets $s \subseteq t$ via Stanley's
  zeta-power polynomial reciprocity, together with integer- and real-scalar subset Möbius
  inversion equivalences on `Finset ι`.
- **Higher-order mutual information (co-information / interaction information)**:
  $MI(\tau) = (-1)^{|\tau| - 1} \sum_{\eta \subseteq \tau} \mu(\eta, \tau) H(\eta) =
  \sum_{\eta \subseteq \tau} (-1)^{|\eta| + 1} H(\eta)$, its empty, singleton, pairwise
  ($MI(X, Y) = H(X) + H(Y) - H(X, Y) = I(X; Y)$), and triple
  ($MI(X, Y, Z) = MI(X, Y) - MI(X, Y \mid Z)$) specializations.
- **Three-variable mutual information bounds**: McGill–Yeung bounds
  $-\min\{I(X; Y \mid Z), I(Y; Z \mid X), I(X; Z \mid Y)\} \le MI(X, Y, Z) \le
  \min\{MI(X, Y), MI(Y, Z), MI(X, Z)\}$ and nonpositivity when any pair is independent.
- **Repaired entropy-from-MI Möbius inversion**: $H(\tau) = \sum_{\eta \subseteq \tau}
  (-1)^{|\eta| - 1} MI(\eta)$ and its three-variable expansion.
- **Marginal probability and pointwise mutual information**: finite-product marginal probabilities
  `marginalProb`, pointwise mutual information $\mathrm{pmi}(\tau; x) = (-1)^{|\tau|}
  \sum_{\eta \subseteq \tau} \mu(\eta, \tau) \log p(\eta)$, the two-variable ratio formula
  $\log \frac{p(x, y)}{p(x) p(y)}$, and the expectation identity $\mathbb{E}[\mathrm{pmi}] = MI$.

## Main declarations

- `mu_finset_eq`, `finset_moebius_inversion_iff`, `finset_moebius_inversion_real_iff`.
- `higherMutualInfo`, `higherMutualInfo_def`, `higherMutualInfo_eq_sum_pow`,
  `higherMutualInfo_empty`, `higherMutualInfo_singleton`, `higherMutualInfo_pair`,
  `higherMutualInfo_pair_eq_toReal_mutualInfoRV`, `higherMutualInfo_triple`,
  `higherMutualInfo_triple_eq_sub_condMutualInfoRVReal`.
- `higherMutualInfo_triple_le_min`, `neg_min_condMutualInfo_le_higherMutualInfo_triple`,
  `higherMutualInfo_triple_nonpos_of_pair_zero`.
- `subsetEntropyReal_eq_sum_higherMutualInfo`, `subsetEntropyReal_triple_eq`.
- `marginalProb`, `marginalProb_def`, `marginalProb_empty`, `marginalProb_univ`,
  `marginalProb_nonneg`, `marginalProb_pos_of_pos`, `sum_marginalProb_eq_one`,
  `marginalProb_singleton_sum`, `pointwiseMutualInfo`, `pointwiseMutualInfo_def`,
  `pointwiseMutualInfo_eq_sum`, `pointwiseMutualInfo_pair`, `expected_pointwiseMutualInfo`,
  `expected_pointwiseMutualInfo_pair`, `three_var_diagonal_bool_witness`.

## Source correspondence

In `infoPaper_for_arxiv.tex` (`arXiv:2205.04440v2`, *Entropy* 2023):
- Section 2.2 (Möbius function): `mu_finset_eq`.
- Section 2.2 (Möbius inversion): `finset_moebius_inversion_iff`,
  `finset_moebius_inversion_real_iff`.
- Section 2.2 (higher-order mutual information): `higherMutualInfo`, `higherMutualInfo_def`,
  `higherMutualInfo_eq_sum_pow`, `higherMutualInfo_empty`, `higherMutualInfo_singleton`.
- Section 2.2 (two-variable mutual information): `higherMutualInfo_pair`,
  `higherMutualInfo_pair_eq_toReal_mutualInfoRV`.
- Section 2.2 (three-variable mutual information): `higherMutualInfo_triple`,
  `higherMutualInfo_triple_eq_sub_condMutualInfoRVReal`.
- Section 4 opening inequality: `higherMutualInfo_triple_le_min`,
  `neg_min_condMutualInfo_le_higherMutualInfo_triple`,
  `higherMutualInfo_triple_nonpos_of_pair_zero`.
- Section 2.2 (repaired entropy-from-MI inversion):
  `subsetEntropyReal_eq_sum_higherMutualInfo`, `subsetEntropyReal_triple_eq`.
- Section 2.2 (surprisal and pointwise mutual information):
  `marginalProb`, `marginalProb_def`, `marginalProb_empty`, `marginalProb_univ`,
  `marginalProb_nonneg`, `marginalProb_pos_of_pos`, `sum_marginalProb_eq_one`,
  `marginalProb_singleton_sum`, `pointwiseMutualInfo`, `pointwiseMutualInfo_def`,
  `pointwiseMutualInfo_eq_sum`, `pointwiseMutualInfo_pair`, `expected_pointwiseMutualInfo`,
  `expected_pointwiseMutualInfo_pair`.

## Formalization notes

1. **Sign placement in the general entropy-from-MI inversion (`infoPaper_for_arxiv.tex`,
   Section 2.2, `arXiv:2205.04440v2`)**: The display writes
   $H(\tau) = (-1)^{|\tau| - 1} \sum_{\eta \le \tau} MI(\eta)$ with $(-1)^{|\tau| - 1}$
   factored outside the sum. Because $MI(\eta) = (-1)^{|\eta| - 1} \sum_{\xi \subseteq \eta}
   \mu(\xi, \eta) H(\xi)$, Rota's Möbius inversion yields $H(\tau) = \sum_{\eta \subseteq \tau}
   (-1)^{|\eta| - 1} MI(\eta)$ with $(-1)^{|\eta| - 1}$ inside the sum
   (`subsetEntropyReal_eq_sum_higherMutualInfo`). For three identical fair bits on `Fin 3 → Bool`
   (`three_var_diagonal_bool_witness`), $H(X, Y, Z) = \log 2$ whereas the un-repaired formula
   evaluates to $7 \log 2$.
2. **Pairwise MI signs in the three-variable entropy expansion (`infoPaper_for_arxiv.tex`,
   Section 2.2, `arXiv:2205.04440v2`)**: The subsequent three-variable display writes
   $H(X, Y, Z) = MI(X, Y, Z) + MI(X, Y) + MI(X, Z) + MI(Y, Z) + H(X) + H(Y) + H(Z)$ with
   positive signs on the pairwise mutual informations. For $|\eta| = 2$, $(-1)^{|\eta| - 1} = -1$,
   so the exact identity is $H(X, Y, Z) = MI(X, Y, Z) - MI(X, Y) - MI(X, Z) - MI(Y, Z) +
   H(X) + H(Y) + H(Z)$ (`subsetEntropyReal_triple_eq`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2205_04440

/-! ### 1. Boolean powerset Möbius function and Rota inversion -/

section BooleanMobius

/-- Closed-form evaluation of the incidence-algebra Möbius function on `Finset ι` ordered by
inclusion: for `s ⊆ t`, `IncidenceAlgebra.mu 𝕜 s t = (-1 : 𝕜) ^ (#t - #s)`. -/
theorem mu_finset_eq {𝕜 ι : Type*} [Ring 𝕜] [DecidableEq ι] {s t : Finset ι} (hst : s ⊆ t) :
    IncidenceAlgebra.mu 𝕜 s t = (-1 : 𝕜) ^ (#t - #s) := by
  have hq : IncidenceAlgebra.mu ℚ s t = (-1 : ℚ) ^ (#t - #s) := by
    rw [← IncidenceAlgebra.eval_neg_one_zetaPowerPoly,
      IncidenceAlgebra.zetaPowerPoly_finset_of_subset hst, Polynomial.eval_pow, Polynomial.eval_X,
      Finset.card_sdiff_of_subset hst]
  have hz : IncidenceAlgebra.mu ℤ s t = (-1 : ℤ) ^ (#t - #s) := by
    apply Int.cast_injective (α := ℚ)
    rw [IncidenceAlgebra.intCast_mu, hq]
    push_cast
    rfl
  rw [← IncidenceAlgebra.intCast_mu, hz]
  push_cast
  rfl

/-- Subset Möbius inversion equivalence over `ℤ` on `Finset ι`:
`f τ = ∑ η ∈ τ.powerset, (-1 : ℤ) ^ (#τ - #η) • g η` for all `τ` if and only if
`g τ = ∑ η ∈ τ.powerset, f η` for all `τ`. -/
theorem finset_moebius_inversion_iff {ι M : Type*} [AddCommGroup M] [Module ℤ M]
    (f g : Finset ι → M) :
    (∀ τ, f τ = ∑ η ∈ τ.powerset, (-1 : ℤ) ^ (#τ - #η) • g η) ↔
      (∀ τ, g τ = ∑ η ∈ τ.powerset, f η) := by
  classical
  have hbot := @IncidenceAlgebra.moebius_inversion_bot_iff (Finset ι) M _ _ _ _ _ f g
  have hpow : ∀ τ : Finset ι,
      (∑ η ∈ Finset.Iic τ, IncidenceAlgebra.mu ℤ η τ • g η) =
        ∑ η ∈ τ.powerset, (-1 : ℤ) ^ (#τ - #η) • g η := fun τ ↦ by
    rw [Finset.Iic_eq_powerset]
    refine Finset.sum_congr rfl fun η hη ↦ ?_
    rw [mu_finset_eq (Finset.mem_powerset.mp hη), ← Int.cast_smul_eq_zsmul ℤ, Int.cast_id]
  simp_rw [hpow, Finset.Iic_eq_powerset] at hbot
  exact hbot.symm

/-- Subset Möbius inversion equivalence over `ℝ` on `Finset ι`:
`f τ = ∑ η ∈ τ.powerset, (-1 : ℝ) ^ (#τ - #η) • g η` for all `τ` if and only if
`g τ = ∑ η ∈ τ.powerset, f η` for all `τ`. -/
theorem finset_moebius_inversion_real_iff {ι M : Type*} [AddCommGroup M] [Module ℝ M]
    (f g : Finset ι → M) :
    (∀ τ, f τ = ∑ η ∈ τ.powerset, (-1 : ℝ) ^ (#τ - #η) • g η) ↔
      (∀ τ, g τ = ∑ η ∈ τ.powerset, f η) := by
  have hz := @finset_moebius_inversion_iff ι M _ (AddCommGroup.toIntModule M) f g
  have hsmul : ∀ τ : Finset ι,
      (∑ η ∈ τ.powerset, (-1 : ℝ) ^ (#τ - #η) • g η) =
        ∑ η ∈ τ.powerset, ((-1 : ℤ) ^ (#τ - #η) • g η) := fun τ ↦
    Finset.sum_congr rfl fun η _ ↦ by
      rw [← Int.cast_smul_eq_zsmul ℝ]
      push_cast
      rfl
  simpa only [hsmul] using hz

end BooleanMobius

/-! ### 2. Higher-order mutual information (co-information) -/

section HigherMutualInfo

private lemma sum_powerset_insert {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    (f : Finset ι → M) {i : ι} {s : Finset ι} (hi : i ∉ s) :
    ∑ η ∈ (insert i s).powerset, f η =
      ∑ η ∈ s.powerset, f η + ∑ η ∈ s.powerset, f (insert i η) := by
  have hdisj : Disjoint s.powerset (s.powerset.image (insert i)) := by
    rw [Finset.disjoint_left]
    intro η h1 h2
    obtain ⟨ξ, _, rfl⟩ := Finset.mem_image.mp h2
    exact hi (Finset.mem_powerset.mp h1 (Finset.mem_insert_self i ξ))
  have hinj : Set.InjOn (insert i) (s.powerset : Set (Finset ι)) := by
    intro ξ₁ h1 ξ₂ h2 heq
    have hi1 : i ∉ ξ₁ := fun h ↦ hi (Finset.mem_powerset.mp h1 h)
    have hi2 : i ∉ ξ₂ := fun h ↦ hi (Finset.mem_powerset.mp h2 h)
    rw [← Finset.erase_insert hi1, heq, Finset.erase_insert hi2]
  rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]

private lemma sum_powerset_singleton {ι M : Type*} [AddCommMonoid M]
    (f : Finset ι → M) (i : ι) :
    ∑ η ∈ ({i} : Finset ι).powerset, f η = f ∅ + f {i} := by
  classical
  rw [show ({i} : Finset ι) = insert i ∅ from rfl, sum_powerset_insert _ (Finset.notMem_empty i),
    Finset.powerset_empty, Finset.sum_singleton, Finset.sum_singleton]

private lemma sum_powerset_pair {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    (f : Finset ι → M) {i j : ι} (hij : i ≠ j) :
    ∑ η ∈ ({i, j} : Finset ι).powerset, f η = f ∅ + f {j} + (f {i} + f {i, j}) := by
  rw [sum_powerset_insert _ (Finset.notMem_singleton.mpr hij), sum_powerset_singleton,
    sum_powerset_singleton]
  rfl

private lemma sum_powerset_triple {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    (f : Finset ι → M) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ η ∈ ({i, j, k} : Finset ι).powerset, f η =
      (f ∅ + f {k} + (f {j} + f {j, k})) + (f {i} + f {i, k} + (f {i, j} + f {i, j, k})) := by
  have hi_not : i ∉ ({j, k} : Finset ι) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hij, hik⟩
  rw [sum_powerset_insert _ hi_not, sum_powerset_pair _ hjk, sum_powerset_pair _ hjk]
  rfl

private lemma neg_one_zpow_sub_one (n : ℕ) : (-1 : ℝ) ^ ((n : ℤ) - 1) = -((-1 : ℝ) ^ n) := by
  cases n with
  | zero => norm_num
  | succ m =>
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, zpow_natCast, pow_succ]
    ring

/-- Higher-order mutual information (co-information / interaction information) of a finite subset
`τ : Finset ι` under a joint measure `μ`, defined as the signed Möbius inversion
`(-1 : ℝ) ^ ((#τ : ℤ) - 1) * ∑ η ∈ τ.powerset, IncidenceAlgebra.mu ℝ η τ * subsetEntropyReal μ η`.
-/
def higherMutualInfo {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] (μ : Measure (∀ i : ι, α i)) (τ : Finset ι) : ℝ :=
  (-1 : ℝ) ^ ((#τ : ℤ) - 1) *
    ∑ η ∈ τ.powerset, IncidenceAlgebra.mu ℝ η τ * InformationTheory.subsetEntropyReal μ η

/-- Definitional unfolding of `higherMutualInfo`. -/
theorem higherMutualInfo_def {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] (μ : Measure (∀ i : ι, α i)) (τ : Finset ι) :
    higherMutualInfo μ τ =
      (-1 : ℝ) ^ ((#τ : ℤ) - 1) *
        ∑ η ∈ τ.powerset, IncidenceAlgebra.mu ℝ η τ * InformationTheory.subsetEntropyReal μ η :=
  rfl

/-- Alternating-sign subset entropy expansion of `higherMutualInfo`:
`higherMutualInfo μ τ = ∑ η ∈ τ.powerset, (-1 : ℝ) ^ (#η + 1) * subsetEntropyReal μ η`. -/
theorem higherMutualInfo_eq_sum_pow {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] (μ : Measure (∀ i : ι, α i))
    (τ : Finset ι) :
    higherMutualInfo μ τ =
      ∑ η ∈ τ.powerset, (-1 : ℝ) ^ (#η + 1) * InformationTheory.subsetEntropyReal μ η := by
  rw [higherMutualInfo_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η hη ↦ ?_
  have hsub : η ⊆ τ := Finset.mem_powerset.mp hη
  rw [mu_finset_eq hsub, ← mul_assoc]
  congr 1
  have hcard : #η ≤ #τ := Finset.card_le_card hsub
  rw [neg_one_zpow_sub_one #τ]
  have hadd : #τ = #η + (#τ - #η) := (Nat.add_sub_cancel' hcard).symm
  nth_rw 1 [hadd]
  have hsq : (-1 : ℝ) ^ (#τ - #η) * (-1 : ℝ) ^ (#τ - #η) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [pow_add, neg_mul, mul_assoc, hsq, mul_one, pow_succ]
  ring

/-- Higher-order mutual information of the empty subset vanishes for any probability measure. -/
@[simp, grind =]
theorem higherMutualInfo_empty {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] (μ : Measure (∀ i : ι, α i)) [IsProbabilityMeasure μ] :
    higherMutualInfo μ ∅ = 0 := by
  rw [higherMutualInfo_eq_sum_pow, Finset.powerset_empty, Finset.sum_singleton,
    InformationTheory.subsetEntropyReal_empty, mul_zero]

/-- Higher-order mutual information of a singleton `{i}` equals its marginal Shannon entropy. -/
@[simp, grind =]
theorem higherMutualInfo_singleton {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] (μ : Measure (∀ i : ι, α i))
    [IsProbabilityMeasure μ] (i : ι) :
    higherMutualInfo μ {i} = InformationTheory.subsetEntropyReal μ {i} := by
  rw [higherMutualInfo_eq_sum_pow, sum_powerset_singleton,
    InformationTheory.subsetEntropyReal_empty,
    mul_zero, zero_add, Finset.card_singleton]
  norm_num

/-- Two-variable mutual information expansion: for `i ≠ j`,
`higherMutualInfo μ {i, j} = subsetEntropyReal μ {i} + subsetEntropyReal μ {j} -
subsetEntropyReal μ {i, j}`. -/
theorem higherMutualInfo_pair {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] (μ : Measure (∀ i : ι, α i)) [IsProbabilityMeasure μ]
    {i j : ι} (hij : i ≠ j) :
    higherMutualInfo μ {i, j} =
      InformationTheory.subsetEntropyReal μ {i} + InformationTheory.subsetEntropyReal μ {j} -
        InformationTheory.subsetEntropyReal μ {i, j} := by
  rw [higherMutualInfo_eq_sum_pow, sum_powerset_pair _ hij]
  have hc_empty : (#(∅ : Finset ι)) = 0 := Finset.card_empty
  have hc_i : (#({i} : Finset ι)) = 1 := Finset.card_singleton i
  have hc_j : (#({j} : Finset ι)) = 1 := Finset.card_singleton j
  have hc_ij : (#({i, j} : Finset ι)) = 2 := Finset.card_pair hij
  rw [hc_empty, hc_i, hc_j, hc_ij, InformationTheory.subsetEntropyReal_empty]
  ring

private lemma subsetEntropyReal_singleton_eq {ι : Type*} {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (μ : Measure (∀ i : ι, α i)) (i : ι) :
    InformationTheory.subsetEntropyReal μ {i} =
      InformationTheory.shannonEntropyRVReal (fun x : ∀ m, α m ↦ x i) μ := by
  classical
  rw [InformationTheory.subsetEntropyReal_eq_shannonEntropyReal,
    InformationTheory.shannonEntropyRVReal_def]
  let e : (∀ m : ({i} : Finset ι), α m) ≃ᵐ α i :=
    { toFun := fun f ↦ f ⟨i, Finset.mem_singleton_self i⟩
      invFun := fun a m ↦ cast (congrArg α (Finset.mem_singleton.mp m.2).symm) a
      left_inv := fun f ↦ by
        ext ⟨m, hm⟩
        obtain rfl := Finset.mem_singleton.mp hm
        rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hres : (({i} : Finset ι).restrict : (∀ m : ι, α m) → (∀ m : ({i} : Finset ι), α m)) =
      fun x m ↦ x m.1 := rfl
  have hmap : (μ.map ({i} : Finset ι).restrict).map e = μ.map (fun x : ∀ m, α m ↦ x i) := by
    rw [hres, Measure.map_map e.measurable (measurable_pi_iff.mpr fun m ↦ measurable_pi_apply m.1)]
    rfl
  rw [← hmap, InformationTheory.shannonEntropyReal_map_equiv]

private lemma subsetEntropyReal_pair_eq {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (μ : Measure (∀ i : ι, α i)) {i j : ι} (hij : i ≠ j) :
    InformationTheory.subsetEntropyReal μ {i, j} =
      InformationTheory.shannonEntropyRVReal (fun x : ∀ m, α m ↦ (x i, x j)) μ := by
  rw [InformationTheory.subsetEntropyReal_eq_shannonEntropyReal,
    InformationTheory.shannonEntropyRVReal_def]
  let e : (∀ m : ({i, j} : Finset ι), α m) ≃ᵐ α i × α j :=
    { toFun := fun f ↦
        (f ⟨i, Finset.mem_insert_self i {j}⟩,
          f ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩)
      invFun := fun p m ↦
        if hmi : m.1 = i then cast (congrArg α hmi.symm) p.1
        else cast (congrArg α
          (Finset.mem_singleton.mp ((Finset.mem_insert.mp m.2).resolve_left hmi)).symm) p.2
      left_inv := fun f ↦ by
        ext ⟨m, hm⟩
        rcases Finset.mem_insert.mp hm with rfl | hm
        · simp
        · obtain rfl := Finset.mem_singleton.mp hm
          simp [hij.symm]
      right_inv := fun ⟨_, _⟩ ↦ by refine Prod.ext ?_ ?_ <;> simp [hij.symm]
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hres : (({i, j} : Finset ι).restrict :
      (∀ m : ι, α m) → (∀ m : ({i, j} : Finset ι), α m)) = fun x m ↦ x m.1 := rfl
  have hmap : (μ.map ({i, j} : Finset ι).restrict).map e =
      μ.map (fun x : ∀ m, α m ↦ (x i, x j)) := by
    rw [hres, Measure.map_map e.measurable (measurable_pi_iff.mpr fun m ↦ measurable_pi_apply m.1)]
    rfl
  rw [← hmap, InformationTheory.shannonEntropyReal_map_equiv]

private lemma subsetEntropyReal_triple_eq_rv {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (μ : Measure (∀ i : ι, α i)) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    InformationTheory.subsetEntropyReal μ {i, j, k} =
      InformationTheory.shannonEntropyRVReal (fun x : ∀ m, α m ↦ ((x i, x j), x k)) μ := by
  rw [InformationTheory.subsetEntropyReal_eq_shannonEntropyReal,
    InformationTheory.shannonEntropyRVReal_def]
  let e : (∀ m : ({i, j, k} : Finset ι), α m) ≃ᵐ (α i × α j) × α k :=
    { toFun := fun f ↦
        ((f ⟨i, Finset.mem_insert_self i _⟩,
          f ⟨j, Finset.mem_insert_of_mem (Finset.mem_insert_self j _)⟩),
          f ⟨k, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self k))⟩)
      invFun := fun p m ↦
        if hmi : m.1 = i then cast (congrArg α hmi.symm) p.1.1
        else if hmj : m.1 = j then cast (congrArg α hmj.symm) p.1.2
        else cast (congrArg α (Finset.mem_singleton.mp
          (((Finset.mem_insert.mp m.2).resolve_left hmi |> Finset.mem_insert.mp).resolve_left
            hmj)).symm) p.2
      left_inv := fun f ↦ by
        ext ⟨m, hm⟩
        rcases Finset.mem_insert.mp hm with rfl | hm
        · simp
        · rcases Finset.mem_insert.mp hm with rfl | hm
          · simp [hij.symm]
          · obtain rfl := Finset.mem_singleton.mp hm
            simp [hik.symm, hjk.symm]
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by
        refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [hij.symm, hik.symm, hjk.symm]
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hres : (({i, j, k} : Finset ι).restrict :
      (∀ m : ι, α m) → (∀ m : ({i, j, k} : Finset ι), α m)) = fun x m ↦ x m.1 := rfl
  have hmap : (μ.map ({i, j, k} : Finset ι).restrict).map e =
      μ.map (fun x : ∀ m, α m ↦ ((x i, x j), x k)) := by
    rw [hres, Measure.map_map e.measurable (measurable_pi_iff.mpr fun m ↦ measurable_pi_apply m.1)]
    rfl
  rw [← hmap, InformationTheory.shannonEntropyReal_map_equiv]

/-- Equivalence between `higherMutualInfo μ {i, j}` and the real-valued random-variable mutual
information `(InformationTheory.mutualInfoRV (fun x ↦ x i) (fun x ↦ x j) μ).toReal`. -/
theorem higherMutualInfo_pair_eq_toReal_mutualInfoRV {ι : Type*} [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (μ : Measure (∀ i : ι, α i))
    [IsProbabilityMeasure μ] {i j : ι} (hij : i ≠ j) :
    higherMutualInfo μ {i, j} =
      (InformationTheory.mutualInfoRV (fun x ↦ x i) (fun x ↦ x j) μ).toReal := by
  rw [higherMutualInfo_pair μ hij, subsetEntropyReal_singleton_eq μ i,
    subsetEntropyReal_singleton_eq μ j, subsetEntropyReal_pair_eq μ hij,
    InformationTheory.toReal_mutualInfoRV_eq_add_sub_joint
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable]

/-- Three-variable mutual information (co-information) expansion into marginal, pairwise, and
joint Shannon entropies. -/
theorem higherMutualInfo_triple {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] (μ : Measure (∀ i : ι, α i)) [IsProbabilityMeasure μ]
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    higherMutualInfo μ {i, j, k} =
      InformationTheory.subsetEntropyReal μ {i} + InformationTheory.subsetEntropyReal μ {j} +
        InformationTheory.subsetEntropyReal μ {k} - InformationTheory.subsetEntropyReal μ {i, j} -
        InformationTheory.subsetEntropyReal μ {i, k} -
        InformationTheory.subsetEntropyReal μ {j, k} +
        InformationTheory.subsetEntropyReal μ {i, j, k} := by
  have hi_not : i ∉ ({j, k} : Finset ι) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hij, hik⟩
  rw [higherMutualInfo_eq_sum_pow, sum_powerset_triple _ hij hik hjk]
  have hc0 : (#(∅ : Finset ι)) = 0 := Finset.card_empty
  have hci : (#({i} : Finset ι)) = 1 := Finset.card_singleton i
  have hcj : (#({j} : Finset ι)) = 1 := Finset.card_singleton j
  have hck : (#({k} : Finset ι)) = 1 := Finset.card_singleton k
  have hcij : (#({i, j} : Finset ι)) = 2 := Finset.card_pair hij
  have hcik : (#({i, k} : Finset ι)) = 2 := Finset.card_pair hik
  have hcjk : (#({j, k} : Finset ι)) = 2 := Finset.card_pair hjk
  have hcijk : (#({i, j, k} : Finset ι)) = 3 := by
    rw [Finset.card_insert_of_notMem hi_not, Finset.card_pair hjk]
  rw [hc0, hci, hcj, hck, hcij, hcik, hcjk, hcijk, InformationTheory.subsetEntropyReal_empty]
  ring

/-- Conditional mutual information identity for three variables:
`higherMutualInfo μ {i, j, k} = higherMutualInfo μ {i, j} -
InformationTheory.condMutualInfoRVReal (fun x ↦ x i) (fun x ↦ x j) (fun x ↦ x k) μ`. -/
theorem higherMutualInfo_triple_eq_sub_condMutualInfoRVReal {ι : Type*} [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (μ : Measure (∀ i : ι, α i))
    [IsProbabilityMeasure μ] {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    higherMutualInfo μ {i, j, k} =
      higherMutualInfo μ {i, j} -
        InformationTheory.condMutualInfoRVReal (fun x ↦ x i) (fun x ↦ x j) (fun x ↦ x k) μ := by
  rw [higherMutualInfo_triple μ hij hik hjk, higherMutualInfo_pair μ hij,
    InformationTheory.condMutualInfoRVReal_eq_joint (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable (measurable_pi_apply k).aemeasurable,
    ← subsetEntropyReal_pair_eq μ hik, ← subsetEntropyReal_pair_eq μ hjk,
    ← subsetEntropyReal_triple_eq_rv μ hij hik hjk, ← subsetEntropyReal_singleton_eq μ k]
  ring

end HigherMutualInfo

/-! ### 3. Three-variable mutual information bounds -/

section TripleBounds

/-- Upper bound on three-variable mutual information by pairwise mutual informations:
`higherMutualInfo μ {i, j, k} ≤ min (min (higherMutualInfo μ {i, j})
(higherMutualInfo μ {j, k})) (higherMutualInfo μ {i, k})`. -/
theorem higherMutualInfo_triple_le_min {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (μ : Measure (∀ i : ι, α i)) [IsProbabilityMeasure μ] {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    higherMutualInfo μ {i, j, k} ≤
      min (min (higherMutualInfo μ {i, j}) (higherMutualInfo μ {j, k}))
        (higherMutualInfo μ {i, k}) := by
  have hi : AEMeasurable (fun x : ∀ m, α m ↦ x i) μ := (measurable_pi_apply i).aemeasurable
  have hj : AEMeasurable (fun x : ∀ m, α m ↦ x j) μ := (measurable_pi_apply j).aemeasurable
  have hk : AEMeasurable (fun x : ∀ m, α m ↦ x k) μ := (measurable_pi_apply k).aemeasurable
  have h1 : higherMutualInfo μ {i, j, k} ≤ higherMutualInfo μ {i, j} := by
    linarith [higherMutualInfo_triple_eq_sub_condMutualInfoRVReal μ hij hik hjk,
      InformationTheory.condMutualInfoRVReal_nonneg hi hj hk]
  have h2 : higherMutualInfo μ {i, j, k} ≤ higherMutualInfo μ {j, k} := by
    have hset : ({i, j, k} : Finset ι) = {j, k, i} := by
      ext m
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hset]
    linarith [higherMutualInfo_triple_eq_sub_condMutualInfoRVReal μ hjk hij.symm hik.symm,
      InformationTheory.condMutualInfoRVReal_nonneg hj hk hi]
  have h3 : higherMutualInfo μ {i, j, k} ≤ higherMutualInfo μ {i, k} := by
    have hset : ({i, j, k} : Finset ι) = {i, k, j} := by
      ext m
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hset]
    linarith [higherMutualInfo_triple_eq_sub_condMutualInfoRVReal μ hik hij hjk.symm,
      InformationTheory.condMutualInfoRVReal_nonneg hi hk hj]
  exact le_min (le_min h1 h2) h3

/-- Lower bound on three-variable mutual information by negated conditional mutual informations:
`-min (min (condMutualInfoRVReal X Y Z μ) (condMutualInfoRVReal Y Z X μ))
(condMutualInfoRVReal X Z Y μ) ≤ higherMutualInfo μ {i, j, k}`. -/
theorem neg_min_condMutualInfo_le_higherMutualInfo_triple {ι : Type*} [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (μ : Measure (∀ i : ι, α i))
    [IsProbabilityMeasure μ] {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    -min (min (InformationTheory.condMutualInfoRVReal (fun x ↦ x i) (fun x ↦ x j) (fun x ↦ x k) μ)
        (InformationTheory.condMutualInfoRVReal (fun x ↦ x j) (fun x ↦ x k) (fun x ↦ x i) μ))
      (InformationTheory.condMutualInfoRVReal (fun x ↦ x i) (fun x ↦ x k) (fun x ↦ x j) μ) ≤
      higherMutualInfo μ {i, j, k} := by
  have hmi_nn : ∀ a b : ι,
      0 ≤ (InformationTheory.mutualInfoRV (fun x : ∀ m, α m ↦ x a) (fun x ↦ x b) μ).toReal :=
    fun _ _ ↦ ENNReal.toReal_nonneg
  have h1 :
      -InformationTheory.condMutualInfoRVReal (fun x ↦ x i) (fun x ↦ x j) (fun x ↦ x k) μ ≤
        higherMutualInfo μ {i, j, k} := by
    linarith [higherMutualInfo_triple_eq_sub_condMutualInfoRVReal μ hij hik hjk,
      higherMutualInfo_pair_eq_toReal_mutualInfoRV μ hij, hmi_nn i j]
  have h2 :
      -InformationTheory.condMutualInfoRVReal (fun x ↦ x j) (fun x ↦ x k) (fun x ↦ x i) μ ≤
        higherMutualInfo μ {i, j, k} := by
    have hset : ({i, j, k} : Finset ι) = {j, k, i} := by
      ext m
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hset]
    linarith [higherMutualInfo_triple_eq_sub_condMutualInfoRVReal μ hjk hij.symm hik.symm,
      higherMutualInfo_pair_eq_toReal_mutualInfoRV μ hjk, hmi_nn j k]
  have h3 :
      -InformationTheory.condMutualInfoRVReal (fun x ↦ x i) (fun x ↦ x k) (fun x ↦ x j) μ ≤
        higherMutualInfo μ {i, j, k} := by
    have hset : ({i, j, k} : Finset ι) = {i, k, j} := by
      ext m
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hset]
    linarith [higherMutualInfo_triple_eq_sub_condMutualInfoRVReal μ hik hij hjk.symm,
      higherMutualInfo_pair_eq_toReal_mutualInfoRV μ hik, hmi_nn i k]
  rw [neg_le, le_min_iff, le_min_iff]
  exact ⟨⟨neg_le.mp h1, neg_le.mp h2⟩, neg_le.mp h3⟩

/-- If two variables have zero pairwise mutual information, then their three-variable mutual
information with any third variable is nonpositive. -/
theorem higherMutualInfo_triple_nonpos_of_pair_zero {ι : Type*} [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (μ : Measure (∀ i : ι, α i))
    [IsProbabilityMeasure μ] {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h0 : higherMutualInfo μ {i, j} = 0) :
    higherMutualInfo μ {i, j, k} ≤ 0 := by
  have hle := higherMutualInfo_triple_le_min μ hij hik hjk
  rw [h0] at hle
  exact hle.trans (le_trans (min_le_left _ _) (min_le_left _ _))

end TripleBounds

/-! ### 4. Repaired entropy-from-MI Möbius inversion -/

section EntropyFromMI

/-- Repaired entropy-from-MI Möbius inversion identity:
`subsetEntropyReal μ τ = ∑ η ∈ τ.powerset, (-1 : ℝ) ^ ((#η : ℤ) - 1) * higherMutualInfo μ η`.
-/
theorem subsetEntropyReal_eq_sum_higherMutualInfo {ι : Type*} [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (μ : Measure (∀ i : ι, α i)) (τ : Finset ι) :
    InformationTheory.subsetEntropyReal μ τ =
      ∑ η ∈ τ.powerset, (-1 : ℝ) ^ ((#η : ℤ) - 1) * higherMutualInfo μ η := by
  let f : Finset ι → ℝ := fun η ↦ (-1 : ℝ) ^ ((#η : ℤ) - 1) * higherMutualInfo μ η
  let g : Finset ι → ℝ := InformationTheory.subsetEntropyReal μ
  have hf : ∀ ξ : Finset ι, f ξ = ∑ η ∈ ξ.powerset, (-1 : ℝ) ^ (#ξ - #η) • g η := by
    intro ξ
    dsimp only [f, g]
    have hsign : (-1 : ℝ) ^ ((#ξ : ℤ) - 1) * (-1 : ℝ) ^ ((#ξ : ℤ) - 1) = 1 := by
      rw [neg_one_zpow_sub_one #ξ, neg_mul_neg, ← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [higherMutualInfo_def, ← mul_assoc, hsign, one_mul]
    refine Finset.sum_congr rfl fun η hη ↦ ?_
    rw [mu_finset_eq (Finset.mem_powerset.mp hη), smul_eq_mul]
  exact (finset_moebius_inversion_real_iff f g).mp hf τ

/-- Repaired three-variable entropy expansion in terms of higher-order and pairwise mutual
informations:
`subsetEntropyReal μ {i, j, k} = higherMutualInfo μ {i, j, k} - higherMutualInfo μ {i, j} -
higherMutualInfo μ {i, k} - higherMutualInfo μ {j, k} + subsetEntropyReal μ {i} +
subsetEntropyReal μ {j} + subsetEntropyReal μ {k}`. -/
theorem subsetEntropyReal_triple_eq {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (μ : Measure (∀ i : ι, α i)) [IsProbabilityMeasure μ] {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    InformationTheory.subsetEntropyReal μ {i, j, k} =
      higherMutualInfo μ {i, j, k} - higherMutualInfo μ {i, j} -
        higherMutualInfo μ {i, k} - higherMutualInfo μ {j, k} +
        InformationTheory.subsetEntropyReal μ {i} + InformationTheory.subsetEntropyReal μ {j} +
        InformationTheory.subsetEntropyReal μ {k} := by
  linarith [higherMutualInfo_triple μ hij hik hjk, higherMutualInfo_pair μ hij,
    higherMutualInfo_pair μ hik, higherMutualInfo_pair μ hjk]

end EntropyFromMI

/-! ### 5. Marginal probability and pointwise mutual information -/

section PointwiseMutualInfo

/-- Marginal probability mass of a finite-product probability mass function `p` on a coordinate
subset `η : Finset ι` evaluated at `x : ∀ i : ι, α i`. -/
def marginalProb {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : PMF (∀ i : ι, α i)) (η : Finset ι) (x : ∀ i : ι, α i) : ℝ := by
  classical exact ∑ y : ∀ i : ι, α i, if (∀ i ∈ η, y i = x i) then (p y).toReal else 0

/-- Definitional unfolding of `marginalProb`. -/
theorem marginalProb_def {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : PMF (∀ i : ι, α i)) (η : Finset ι) (x : ∀ i : ι, α i) :
    marginalProb p η x = by
      classical exact ∑ y : ∀ i : ι, α i, if (∀ i ∈ η, y i = x i) then (p y).toReal else 0 :=
  rfl

/-- Marginal probability on the empty subset equals `1`. -/
@[simp, grind =]
theorem marginalProb_empty {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : PMF (∀ i : ι, α i)) (x : ∀ i : ι, α i) :
    marginalProb p ∅ x = 1 := by
  classical
  rw [marginalProb_def]
  simp [p.sum_toReal_eq_one]

/-- Marginal probability on `Finset.univ` equals `(p x).toReal`. -/
@[simp, grind =]
theorem marginalProb_univ {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : PMF (∀ i : ι, α i)) (x : ∀ i : ι, α i) :
    marginalProb p Finset.univ x = (p x).toReal := by
  classical
  rw [marginalProb_def, Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    have hnot : ¬ (∀ i ∈ (Finset.univ : Finset ι), y i = x i) := fun h ↦
      hy (funext fun i ↦ h i (Finset.mem_univ i))
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)
  · simp

/-- Marginal probabilities are nonnegative. -/
theorem marginalProb_nonneg {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : PMF (∀ i : ι, α i)) (η : Finset ι) (x : ∀ i : ι, α i) :
    0 ≤ marginalProb p η x := by
  classical
  rw [marginalProb_def]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- If `(p x).toReal > 0`, then `marginalProb p η x > 0` for every subset `η : Finset ι`. -/
theorem marginalProb_pos_of_pos {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    {p : PMF (∀ i : ι, α i)} {η : Finset ι} {x : ∀ i : ι, α i} (hx : 0 < (p x).toReal) :
    0 < marginalProb p η x := by
  classical
  rw [marginalProb_def]
  have hle : (p x).toReal ≤
      ∑ y : ∀ i : ι, α i, if (∀ i ∈ η, y i = x i) then (p y).toReal else 0 := by
    have hterm : (p x).toReal = if (∀ i ∈ η, x i = x i) then (p x).toReal else 0 := by simp
    rw [hterm]
    refine Finset.single_le_sum (f := fun y : ∀ i : ι, α i ↦
      if (∀ i ∈ η, y i = x i) then (p y).toReal else 0) (fun y _ ↦ ?_) (Finset.mem_univ x)
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  exact hx.trans_le hle

/-- Summing `marginalProb p η` over all coordinate assignments on `η` yields `1`. -/
theorem sum_marginalProb_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : PMF (∀ i : ι, α i)) (η : Finset ι) (x₀ : ∀ i : ι, α i) :
    ∑ z : ∀ i : η, α i,
      marginalProb p η (fun i ↦ if hi : i ∈ η then z ⟨i, hi⟩ else x₀ i) = 1 := by
  classical
  simp_rw [marginalProb_def]
  rw [Finset.sum_comm]
  have hfiber : ∀ y : ∀ i : ι, α i,
      (∑ z : ∀ i : η, α i,
        if (∀ i ∈ η, y i = if hi : i ∈ η then z ⟨i, hi⟩ else x₀ i)
        then (p y).toReal else 0) = (p y).toReal := fun y ↦ by
    rw [Finset.sum_eq_single (η.restrict y)]
    · have hcond : ∀ i ∈ η, y i = if hi : i ∈ η then η.restrict y ⟨i, hi⟩ else x₀ i :=
        fun i hi ↦ by simp [hi]
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hcond)
    · intro z _ hz
      have hnot : ¬ (∀ i ∈ η, y i = if hi : i ∈ η then z ⟨i, hi⟩ else x₀ i) := by
        intro h
        apply hz
        ext ⟨i, hi⟩
        have := h i hi
        simpa [hi] using this.symm
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  convert (Fintype.sum_congr _ _ hfiber).trans p.sum_toReal_eq_one

/-- Summing singleton marginal probabilities `marginalProb p {i} (Function.update x₀ i a)` over
all values `a : α i` yields `1`. -/
theorem marginalProb_singleton_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : PMF (∀ i : ι, α i)) (i : ι) (x₀ : ∀ k : ι, α k) :
    ∑ a : α i, marginalProb p {i} (Function.update x₀ i a) = 1 := by
  let e : (∀ k : ({i} : Finset ι), α k) ≃ α i :=
    { toFun := fun z ↦ z ⟨i, Finset.mem_singleton_self i⟩
      invFun := fun a k ↦ cast (congrArg α (Finset.mem_singleton.mp k.2).symm) a
      left_inv := fun z ↦ by
        ext ⟨k, hk⟩
        obtain rfl := Finset.mem_singleton.mp hk
        rfl
      right_inv := fun _ ↦ rfl }
  have hsum := sum_marginalProb_eq_one p {i} x₀
  rw [← e.sum_comp (fun a ↦ marginalProb p {i} (Function.update x₀ i a))]
  refine (Finset.sum_congr rfl fun z _ ↦ ?_).trans hsum
  congr 1
  ext k
  by_cases hki : k = i
  · subst hki
    simp [e]
  · rw [Function.update_of_ne hki,
      dite_eq_right_iff.mpr fun h ↦ False.elim (hki (Finset.mem_singleton.mp h))]

/-- Pointwise mutual information of a coordinate subset `τ : Finset ι` at `x : ∀ i : ι, α i`
under `p : PMF (∀ i : ι, α i)`, defined via Möbius inversion of log-marginal probabilities:
`(-1 : ℝ) ^ (#τ) * ∑ η ∈ τ.powerset, IncidenceAlgebra.mu ℝ η τ * Real.log (marginalProb p η x)`.
-/
def pointwiseMutualInfo {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : PMF (∀ i : ι, α i)) (τ : Finset ι) (x : ∀ i : ι, α i) : ℝ :=
  (-1 : ℝ) ^ (#τ) *
    ∑ η ∈ τ.powerset, IncidenceAlgebra.mu ℝ η τ * Real.log (marginalProb p η x)

/-- Definitional unfolding of `pointwiseMutualInfo`. -/
theorem pointwiseMutualInfo_def {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : PMF (∀ i : ι, α i)) (τ : Finset ι) (x : ∀ i : ι, α i) :
    pointwiseMutualInfo p τ x =
      (-1 : ℝ) ^ (#τ) *
        ∑ η ∈ τ.powerset, IncidenceAlgebra.mu ℝ η τ * Real.log (marginalProb p η x) :=
  rfl

/-- Alternating-sign sum expansion of `pointwiseMutualInfo`:
`pointwiseMutualInfo p τ x = ∑ η ∈ τ.powerset, (-1 : ℝ) ^ (#η) * Real.log (marginalProb p η x)`.
-/
theorem pointwiseMutualInfo_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : PMF (∀ i : ι, α i)) (τ : Finset ι) (x : ∀ i : ι, α i) :
    pointwiseMutualInfo p τ x =
      ∑ η ∈ τ.powerset, (-1 : ℝ) ^ (#η) * Real.log (marginalProb p η x) := by
  rw [pointwiseMutualInfo_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η hη ↦ ?_
  have hsub : η ⊆ τ := Finset.mem_powerset.mp hη
  rw [mu_finset_eq hsub, ← mul_assoc]
  congr 1
  have hadd : #τ = #η + (#τ - #η) := (Nat.add_sub_cancel' (Finset.card_le_card hsub)).symm
  nth_rw 1 [hadd]
  have hsq : (-1 : ℝ) ^ (#τ - #η) * (-1 : ℝ) ^ (#τ - #η) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [pow_add, mul_assoc, hsq, mul_one]

/-- Pairwise pointwise mutual information ratio formula: for `i ≠ j` and positive marginals at
`x`, `pointwiseMutualInfo p {i, j} x = Real.log (marginalProb p {i, j} x /
(marginalProb p {i} x * marginalProb p {j} x))`. -/
theorem pointwiseMutualInfo_pair {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : PMF (∀ i : ι, α i)) {i j : ι} (hij : i ≠ j) {x : ∀ i : ι, α i}
    (hi : 0 < marginalProb p {i} x) (hj : 0 < marginalProb p {j} x)
    (hij_pos : 0 < marginalProb p {i, j} x) :
    pointwiseMutualInfo p {i, j} x =
      Real.log (marginalProb p {i, j} x / (marginalProb p {i} x * marginalProb p {j} x)) := by
  rw [pointwiseMutualInfo_eq_sum, sum_powerset_pair _ hij]
  have hc0 : (#(∅ : Finset ι)) = 0 := Finset.card_empty
  have hci : (#({i} : Finset ι)) = 1 := Finset.card_singleton i
  have hcj : (#({j} : Finset ι)) = 1 := Finset.card_singleton j
  have hcij : (#({i, j} : Finset ι)) = 2 := Finset.card_pair hij
  rw [hc0, hci, hcj, hcij, marginalProb_empty, Real.log_one, mul_zero,
    Real.log_div hij_pos.ne' (mul_pos hi hj).ne', Real.log_mul hi.ne' hj.ne']
  ring

private lemma marginalProb_eq_map_measureReal {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (p : PMF (∀ i : ι, α i)) (η : Finset ι) (x : ∀ i : ι, α i) :
    marginalProb p η x = (p.toMeasure.map η.restrict).real {η.restrict x} := by
  classical
  have hmeas : Measurable (η.restrict : (∀ i : ι, α i) → (∀ i : η, α i)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1
  rw [Measure.real, Measure.map_apply hmeas (measurableSet_singleton _),
    p.toMeasure_apply MeasurableSet.of_discrete, tsum_fintype,
    ENNReal.toReal_sum fun y _ ↦ by
      by_cases hy : y ∈ η.restrict ⁻¹' {η.restrict x} <;>
        [simp [hy, p.apply_ne_top y]; simp [hy]],
    marginalProb_def]
  refine Finset.sum_congr (by ext y; simp) fun y _ ↦ ?_
  have hiff : (y ∈ η.restrict ⁻¹' {η.restrict x}) ↔ (∀ i ∈ η, y i = x i) := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Subtype.forall]
    rfl
  by_cases hy : ∀ i ∈ η, y i = x i
  · rw [ite_eq_left hy, Set.indicator_of_mem (hiff.mpr hy)]
  · rw [ite_eq_right hy, Set.indicator_of_notMem (mt hiff.mp hy), ENNReal.toReal_zero]

private lemma sum_mul_log_marginalProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (p : PMF (∀ i : ι, α i)) (η : Finset ι) :
    ∑ x : ∀ i : ι, α i, (p x).toReal * Real.log (marginalProb p η x) =
      -InformationTheory.subsetEntropyReal p.toMeasure η := by
  classical
  rw [InformationTheory.subsetEntropyReal_eq_shannonEntropyReal,
    InformationTheory.shannonEntropyReal_def, ← Finset.sum_neg_distrib]
  have hmeas : Measurable (η.restrict : (∀ i : ι, α i) → (∀ i : η, α i)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1
  have hsing : ∀ z : ∀ i : η, α i,
      (p.toMeasure.map η.restrict).real {z} =
        ∑ x : ∀ i : ι, α i, if η.restrict x = z then (p x).toReal else 0 := fun z ↦ by
    rw [Measure.real, Measure.map_apply hmeas (measurableSet_singleton z),
      p.toMeasure_apply MeasurableSet.of_discrete, tsum_fintype,
      ENNReal.toReal_sum fun x _ ↦ by
        by_cases hx : x ∈ η.restrict ⁻¹' {z} <;> [simp [hx, p.apply_ne_top x]; simp [hx]]]
    refine Finset.sum_congr (by ext x; simp) fun x _ ↦ ?_
    by_cases hx : η.restrict x = z
    · have hxmem : x ∈ η.restrict ⁻¹' {z} := hx
      rw [Set.indicator_of_mem hxmem, ite_eq_left hx]
    · have hxmem : x ∉ η.restrict ⁻¹' {z} := hx
      rw [Set.indicator_of_notMem hxmem, ENNReal.toReal_zero, ite_eq_right hx]
  have hterm : ∀ z : ∀ i : η, α i,
      -Real.negMulLog ((p.toMeasure.map η.restrict).real {z}) =
        ∑ x : ∀ i : ι, α i,
          if η.restrict x = z then (p x).toReal * Real.log (marginalProb p η x) else 0 :=
    fun z ↦ by
      rw [Real.negMulLog, neg_mul, neg_neg, hsing z, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : η.restrict x = z
      · rw [ite_eq_left hx, ite_eq_left hx, marginalProb_eq_map_measureReal, hx, ← hsing z]
      · rw [ite_eq_right hx, zero_mul, ite_eq_right hx]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr (by ext x; simp) fun x _ ↦ ?_
  rw [Finset.sum_eq_single (η.restrict x)]
  · exact (ite_eq_left rfl).symm
  · intro z _ hz
    exact ite_eq_right fun h ↦ hz h.symm
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Expectation of `pointwiseMutualInfo p τ` under `p` equals `higherMutualInfo p.toMeasure τ`
for every subset `τ : Finset ι`. -/
theorem expected_pointwiseMutualInfo {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (p : PMF (∀ i : ι, α i)) (τ : Finset ι) :
    ∑ x : ∀ i : ι, α i, (p x).toReal * pointwiseMutualInfo p τ x =
      higherMutualInfo p.toMeasure τ := by
  simp_rw [pointwiseMutualInfo_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm, higherMutualInfo_eq_sum_pow]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  simp_rw [mul_left_comm ((p _).toReal) ((-1 : ℝ) ^ (#η)), ← Finset.mul_sum,
    sum_mul_log_marginalProb]
  rw [pow_succ]
  ring

/-- Expectation of pairwise `pointwiseMutualInfo p {i, j}` under a strictly positive PMF `p`
equals `higherMutualInfo p.toMeasure {i, j}`. -/
theorem expected_pointwiseMutualInfo_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (p : PMF (∀ i : ι, α i))
    (hp : ∀ y, 0 < (p y).toReal) {i j : ι} (hij : i ≠ j) :
    ∑ x : ∀ i : ι, α i, (p x).toReal * pointwiseMutualInfo p {i, j} x =
      higherMutualInfo p.toMeasure {i, j} := by
  have hpmi : ∀ x : ∀ m, α m,
      pointwiseMutualInfo p {i, j} x =
        Real.log (marginalProb p {i, j} x) - Real.log (marginalProb p {i} x) -
          Real.log (marginalProb p {j} x) := fun x ↦ by
    have hi := marginalProb_pos_of_pos (η := {i}) (hp x)
    have hj := marginalProb_pos_of_pos (η := {j}) (hp x)
    have hij_pos := marginalProb_pos_of_pos (η := {i, j}) (hp x)
    rw [pointwiseMutualInfo_pair p hij hi hj hij_pos,
      Real.log_div hij_pos.ne' (mul_pos hi hj).ne', Real.log_mul hi.ne' hj.ne']
    ring
  simp_rw [hpmi, mul_sub, Finset.sum_sub_distrib, sum_mul_log_marginalProb,
    higherMutualInfo_pair p.toMeasure hij]
  ring

end PointwiseMutualInfo

/-! ### 6. Three-variable diagonal witness and errata verification -/

section Witness

/-- Concrete witness on `Fin 3 → Bool` for three identical fair bits: verifies
`higherMutualInfo μ {0, 1, 2} = Real.log 2`, `subsetEntropyReal μ {0, 1, 2} = Real.log 2`, and
demonstrates that the uncorrected entropy-from-MI sign formulas evaluate to `7 * Real.log 2 ≠
Real.log 2`. -/
theorem three_var_diagonal_bool_witness :
    let p : PMF (Fin 3 → Bool) := (PMF.uniformFintype Bool).map (fun b (_ : Fin 3) ↦ b)
    let μ : Measure (Fin 3 → Bool) := p.toMeasure
    higherMutualInfo μ {0, 1, 2} = Real.log 2 ∧
      InformationTheory.subsetEntropyReal μ {0, 1, 2} = Real.log 2 ∧
      (-1 : ℝ) ^ ((3 : ℤ) - 1) * ∑ η ∈ ({0, 1, 2} : Finset (Fin 3)).powerset,
        higherMutualInfo μ η = 7 * Real.log 2 ∧
      InformationTheory.subsetEntropyReal μ {0, 1, 2} ≠
        (-1 : ℝ) ^ ((3 : ℤ) - 1) * ∑ η ∈ ({0, 1, 2} : Finset (Fin 3)).powerset,
          higherMutualInfo μ η := by
  intro p μ
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hmap_eq : ∀ s : Finset (Fin 3), s.Nonempty →
      InformationTheory.subsetEntropyReal μ s = Real.log 2 := by
    intro s ⟨i, hi⟩
    rw [InformationTheory.subsetEntropyReal_eq_shannonEntropyReal]
    have hmp : μ.map s.restrict =
        ((PMF.uniformFintype Bool).map (fun b (_ : s) ↦ b)).toMeasure := by
      dsimp only [μ, p]
      rw [PMF.toMeasure_map s.restrict _
        (measurable_pi_iff.mpr fun (k : s) ↦ measurable_pi_apply k.1), PMF.map_comp]
      rfl
    rw [hmp, InformationTheory.shannonEntropyReal_toMeasure,
      InformationTheory.pmfShannonEntropyReal_map_of_injective _ (fun b₁ b₂ h ↦
        congrFun h ⟨i, hi⟩),
      (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_bool]
    norm_num
  have hs0 : InformationTheory.subsetEntropyReal μ {0} = Real.log 2 :=
    hmap_eq {0} ⟨0, Finset.mem_singleton_self 0⟩
  have hs1 : InformationTheory.subsetEntropyReal μ {1} = Real.log 2 :=
    hmap_eq {1} ⟨1, Finset.mem_singleton_self 1⟩
  have hs2 : InformationTheory.subsetEntropyReal μ {2} = Real.log 2 :=
    hmap_eq {2} ⟨2, Finset.mem_singleton_self 2⟩
  have hs01 : InformationTheory.subsetEntropyReal μ {0, 1} = Real.log 2 :=
    hmap_eq {0, 1} ⟨0, Finset.mem_insert_self 0 _⟩
  have hs02 : InformationTheory.subsetEntropyReal μ {0, 2} = Real.log 2 :=
    hmap_eq {0, 2} ⟨0, Finset.mem_insert_self 0 _⟩
  have hs12 : InformationTheory.subsetEntropyReal μ {1, 2} = Real.log 2 :=
    hmap_eq {1, 2} ⟨1, Finset.mem_insert_self 1 _⟩
  have hs012 : InformationTheory.subsetEntropyReal μ {0, 1, 2} = Real.log 2 :=
    hmap_eq {0, 1, 2} ⟨0, Finset.mem_insert_self 0 _⟩
  have hmi012 : higherMutualInfo μ {0, 1, 2} = Real.log 2 := by
    rw [higherMutualInfo_triple μ h01 h02 h12, hs0, hs1, hs2, hs01, hs02, hs12, hs012]
    ring
  have hsum :
      (-1 : ℝ) ^ ((3 : ℤ) - 1) * ∑ η ∈ ({0, 1, 2} : Finset (Fin 3)).powerset,
        higherMutualInfo μ η = 7 * Real.log 2 := by
    rw [sum_powerset_triple _ h01 h02 h12]
    have hmi01 : higherMutualInfo μ {0, 1} = Real.log 2 := by
      rw [higherMutualInfo_pair μ h01, hs0, hs1, hs01]; ring
    have hmi02 : higherMutualInfo μ {0, 2} = Real.log 2 := by
      rw [higherMutualInfo_pair μ h02, hs0, hs2, hs02]; ring
    have hmi12 : higherMutualInfo μ {1, 2} = Real.log 2 := by
      rw [higherMutualInfo_pair μ h12, hs1, hs2, hs12]; ring
    rw [higherMutualInfo_empty, higherMutualInfo_singleton, higherMutualInfo_singleton,
      higherMutualInfo_singleton, hs0, hs1, hs2, hmi01, hmi02, hmi12, hmi012]
    norm_num
    ring
  refine ⟨hmi012, hs012, hsum, ?_⟩
  rw [hs012, hsum]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

end Witness

end Papers.arxiv_2205_04440

end
