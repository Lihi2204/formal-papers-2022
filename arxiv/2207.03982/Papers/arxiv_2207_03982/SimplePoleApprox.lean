module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael W. Fisher, Gabriela Hug, Florian
   Dörfler, "Approximation by Simple Poles -- Part I: Density and Geometric Convergence Rate in
   Hardy Space", arXiv:2207.03982 (v1), https://arxiv.org/abs/2207.03982. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2207_03982.PoleSelection

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Simple-Pole Approximation Bounds in $\mathcal{H}_\infty$ and $\mathcal{H}_2$

Formalizes subset-product bounds (`\label{lem:first}`), Lagrange simple-pole residues and
conjugation equivariance (`\eqref{eq:cci}`–`\eqref{eq:ci}`, `\eqref{eq:cpq}`), SISO pointwise and
Hardy-norm bounds (`\label{lem:second}`, `\label{cor:siso}`), and the MIMO simple-pole
approximation theorem on $\frac{1}{z}\mathcal{R}\mathcal{H}_\infty$ (`\label{thm:approx}`,
`arXiv:2207.03982v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2207.03982».norm_pow_sub_prod_le_sum_powersetCard`: subset-expansion bound for
  Lemma 2 (`\label{lem:first}`).
- `Papers.«arxiv-2207.03982».lagrangePoleCoeff`,
  `Papers.«arxiv-2207.03982».sum_lagrangePoleCoeff_mul_inv`,
  `Papers.«arxiv-2207.03982».lagrangePoleCoeff_map_star`: Lagrange simple-pole partial fraction
  residues and conjugation equivariance.
- `Papers.«arxiv-2207.03982».norm_sum_lagrangePoleCoeff_sub_inv_pow_le`,
  `Papers.«arxiv-2207.03982».exists_simplePole_pointwise_bound`: Lemma 3 (`\label{lem:second}`).
- `Papers.«arxiv-2207.03982».sisoPoleFactor`,
  `Papers.«arxiv-2207.03982».exists_siso_simplePole_hardy_bound`,
  `Papers.«arxiv-2207.03982».scalarHardyHInfNorm_lagrangePoleCoeff_sub_le`: Corollary 2
  (`\label{cor:siso}`).
- `Papers.«arxiv-2207.03982».mimoApproxConstHInf`, `Papers.«arxiv-2207.03982».mimoApproxConstH2`,
  `Papers.«arxiv-2207.03982».exists_simplePoleApprox_of_polesInClosedBall`,
  `Papers.«arxiv-2207.03982».exists_mem_simplePoleApproxSpace_of_polesInClosedBall`,
  `Papers.«arxiv-2207.03982».exists_simplePoleApprox`: Theorem 1 (`\label{thm:approx}`).

## Formalization notes

Lemma 3 (`\label{lem:second}`) and Corollary 2 (`\label{cor:siso}`) in
`part1_v2.tex` omit pairwise distinctness of $p_1, \dots, p_m$,
whereas `\eqref{eq:ci}` divides by $\prod_{j \ne i} (p_i - p_j)$ and both bounds fail for
coincident poles (see `Examples.lean` and `README.md#formalization-notes`). Both formalized
statements include
`Function.Injective p` (automatically satisfied on $\mathcal{P}(q, j) \subseteq \mathcal{P}$).
-/

public section

noncomputable section

open Complex Filter Metric Polynomial Set Topology
open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_2207_03982

/-! ### 1. Subset-Product Expansion and Lemma 2 -/

section ProductBound

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      (ha0.trans (hfg a (Finset.mem_insert_self a s)))

private lemma prod_add_eq_pow_add_sum_powersetCard {ι : Type*} (s : Finset ι)
    (f : ι → ℂ) (w : ℂ) :
    ∏ i ∈ s, (f i + w) = w ^ s.card + ∑ k ∈ Finset.Icc 1 s.card,
      w ^ (s.card - k) * ∑ T ∈ s.powersetCard k, ∏ i ∈ T, f i := by
  classical
  rw [Finset.prod_add]
  have hpow : s.powerset = (Finset.range (s.card + 1)).biUnion s.powersetCard := by
    ext T
    simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨fun hT ↦ ⟨T.card, Nat.lt_succ_of_le (Finset.card_le_card hT), hT, rfl⟩,
      fun ⟨_, _, hT, _⟩ ↦ hT⟩
  rw [hpow, Finset.sum_biUnion fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun T h₁ h₂ ↦
    hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)]
  have hinner : ∀ k ∈ Finset.range (s.card + 1),
      (∑ T ∈ s.powersetCard k, (∏ i ∈ T, f i) * ∏ _ ∈ s \ T, w) =
        w ^ (s.card - k) * ∑ T ∈ s.powersetCard k, ∏ i ∈ T, f i := fun k _ ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T hT ↦ ?_
    obtain ⟨hTs, hTcard⟩ := Finset.mem_powersetCard.mp hT
    rw [Finset.prod_const, Finset.card_sdiff_of_subset hTs, hTcard, mul_comm]
  rw [Finset.sum_congr rfl hinner]
  have hrng : Finset.range (s.card + 1) = insert 0 (Finset.Icc 1 s.card) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrng, Finset.sum_insert (by simp)]; simp

private lemma norm_pow_sub_prod_le_finset {ι : Type*} (s : Finset ι) (p : ι → ℂ) (q : ℂ) :
    ‖q ^ s.card - ∏ i ∈ s, p i‖ ≤ ∑ k ∈ Finset.Icc 1 s.card, ∑ T ∈ s.powersetCard k,
      ‖q‖ ^ (s.card - k) * ∏ i ∈ T, ‖p i - q‖ := by
  have hexp : ∏ i ∈ s, p i = q ^ s.card + ∑ k ∈ Finset.Icc 1 s.card,
      q ^ (s.card - k) * ∑ T ∈ s.powersetCard k, ∏ i ∈ T, (p i - q) := by
    conv_lhs => rw [show ∏ i ∈ s, p i = ∏ i ∈ s, ((p i - q) + q) by simp]
    exact prod_add_eq_pow_add_sum_powersetCard s (fun i ↦ p i - q) q
  rw [hexp, sub_add_cancel_left, norm_neg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_); rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ ↦ by rw [norm_mul, norm_pow, norm_prod])

/-- Subset-expansion upper bound on `‖q ^ m - ∏ i : Fin m, p i‖` in terms of elementary symmetric
sums of `‖p i - q‖` weighted by `‖q‖ ^ (m - k)`. -/
theorem norm_pow_sub_prod_le_sum_powersetCard (m : ℕ) (p : Fin m → ℂ) (q : ℂ) :
    ‖q ^ m - ∏ i : Fin m, p i‖ ≤ ∑ k ∈ Finset.Icc 1 m,
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ‖q‖ ^ (m - k) * ∏ i ∈ S, ‖p i - q‖ := by
  simpa [Finset.card_fin] using norm_pow_sub_prod_le_finset (Finset.univ : Finset (Fin m)) p q

end ProductBound

/-! ### 2. Lagrange Simple-Pole Partial Fraction Coefficients -/

section LagrangeCoefficients

/-- Lagrange partial fraction residue $c_i = \bigl(\prod_{j \in s \setminus \{i\}} (p_i -
p_j)\bigr)^{-1}$ for `i ∈ s`, and `0` for `i ∉ s`. -/
def lagrangePoleCoeff {ι : Type*} (s : Finset ι) (p : ι → ℂ) (i : ι) : ℂ := by
  classical exact if i ∈ s then (∏ j ∈ s.erase i, (p i - p j))⁻¹ else 0
/-- Definitional expansion of `lagrangePoleCoeff`. -/
theorem lagrangePoleCoeff_def {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → ℂ) (i : ι) :
    lagrangePoleCoeff s p i = if i ∈ s then (∏ j ∈ s.erase i, (p i - p j))⁻¹ else 0 := by
  unfold lagrangePoleCoeff; split_ifs
  · congr 1; exact Finset.prod_congr (by ext j; simp) fun _ _ ↦ rfl
  · rfl
/-- Formula for `lagrangePoleCoeff s p i` when `i ∈ s`. -/
theorem lagrangePoleCoeff_of_mem {ι : Type*} [DecidableEq ι] {s : Finset ι} (p : ι → ℂ) {i : ι}
    (hi : i ∈ s) : lagrangePoleCoeff s p i = (∏ j ∈ s.erase i, (p i - p j))⁻¹ := by
  simp [lagrangePoleCoeff_def, hi]
/-- `lagrangePoleCoeff s p i` vanishes for `i ∉ s`. -/
@[simp] theorem lagrangePoleCoeff_of_not_mem {ι : Type*} {s : Finset ι} (p : ι → ℂ) {i : ι}
    (hi : i ∉ s) : lagrangePoleCoeff s p i = 0 := by
  classical simp [lagrangePoleCoeff_def, hi]

/-- Simple-pole partial fraction identity for pairwise distinct poles `{p i}_{i ∈ s}` on a nonempty
finite index set `s`: `∑ i ∈ s, lagrangePoleCoeff s p i * (z - p i)⁻¹ = (∏ i ∈ s, (z - p i))⁻¹`. -/
theorem sum_lagrangePoleCoeff_mul_inv {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {p : ι → ℂ}
    (hp : Set.InjOn p (s : Set ι)) {z : ℂ} (hz : ∀ i ∈ s, z ≠ p i) :
    ∑ i ∈ s, lagrangePoleCoeff s p i * (z - p i)⁻¹ = (∏ i ∈ s, (z - p i))⁻¹ := by
  classical
  let Q : ℂ[X] := ∑ i ∈ s, C (lagrangePoleCoeff s p i) * ∏ j ∈ s.erase i, (X - C (p j))
  let P : ℂ[X] := Q - 1
  have hQ_eval : ∀ w : ℂ, Q.eval w =
      ∑ i ∈ s, lagrangePoleCoeff s p i * ∏ j ∈ s.erase i, (w - p j) := fun w ↦ by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Polynomial.coe_evalRingHom, Polynomial.eval_prod]
  have hP_zero : P = 0 := by
    by_contra hP_ne
    have hQ_deg : Q.degree < (s.card : WithBot ℕ) := by
      refine (Polynomial.degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe s.card)).mpr fun i hi ↦ ?_)
      have hm : (∏ j ∈ s.erase i, (X - C (p j))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (p j)
      have hdeg_prod : (∏ j ∈ s.erase i, (X - C (p j))).degree =
          ((s.card - 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hm.ne_zero,
          Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (p j)]
        simp [Finset.card_erase_of_mem hi]
      refine (Polynomial.degree_mul_le _ _).trans_lt ((add_le_add Polynomial.degree_C_le
        hdeg_prod.le).trans_lt ?_)
      rw [zero_add]; exact WithBot.coe_lt_coe.mpr (Nat.sub_lt hs.card_pos one_pos)
    have hP_deg : P.natDegree < s.card := by
      have hlt : P.degree < (s.card : WithBot ℕ) := (Polynomial.degree_sub_le Q 1).trans_lt
        (max_lt hQ_deg (by rw [Polynomial.degree_one]; exact WithBot.coe_lt_coe.mpr hs.card_pos))
      rwa [Polynomial.degree_eq_natDegree hP_ne, Nat.cast_lt] at hlt
    have hsub : s.image p ⊆ P.roots.toFinset := fun w hw ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
      have hQk : Q.eval (p k) = 1 := by
        rw [hQ_eval, Finset.sum_eq_single k]
        · rw [lagrangePoleCoeff_of_mem p hk]
          exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr fun heq ↦
            (Finset.mem_erase.mp hj).1 (hp hk (Finset.mem_of_mem_erase hj) heq).symm)
        · exact fun i _ hik ↦ mul_eq_zero_of_right _ (Finset.prod_eq_zero (f := fun j ↦ p k - p j)
            (Finset.mem_erase.mpr ⟨hik.symm, hk⟩) (sub_self (p k)))
        · exact fun hk_not ↦ absurd hk hk_not
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp [P, hQk]
    have hcard_le : s.card ≤ P.natDegree :=
      calc s.card = (s.image p).card := (Finset.card_image_of_injOn hp).symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
        _ ≤ P.natDegree := Polynomial.card_roots' P
    omega
  refine eq_inv_of_mul_eq_one_left ?_; rw [Finset.sum_mul]
  refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans
    ((hQ_eval z).symm.trans (by simp [sub_eq_zero.mp hP_zero]))
  rw [← Finset.mul_prod_erase s (fun j ↦ z - p j) hi, mul_assoc, ← mul_assoc (z - p i)⁻¹,
    inv_mul_cancel₀ (sub_ne_zero.mpr (hz i hi)), one_mul]

/-- Complex conjugation equivariance of `lagrangePoleCoeff` on finite subsets of `ℂ`. -/
theorem lagrangePoleCoeff_map_star (A : Finset ℂ) (p : ℂ) :
    lagrangePoleCoeff (A.map ⟨star, star_injective⟩) id (star p) =
      star (lagrangePoleCoeff A id p) := by
  classical
  by_cases hp : p ∈ A
  · rw [lagrangePoleCoeff_of_mem id (by simpa using hp), lagrangePoleCoeff_of_mem id hp, star_inv₀]
    congr 1; rw [star_prod]
    refine (Finset.prod_bij (fun q _ ↦ star q) (fun q hq ↦ ?_) (fun _ _ _ _ h ↦ star_injective h)
      (fun q hq ↦ ⟨star q, ?_, star_star q⟩) (fun q _ ↦ by simp [star_sub])).symm
    · obtain ⟨hqp, hqA⟩ := Finset.mem_erase.mp hq
      exact Finset.mem_erase.mpr ⟨fun h ↦ hqp (star_injective h),
        Finset.mem_map_of_mem ⟨star, star_injective⟩ hqA⟩
    · obtain ⟨hqp, hq_map⟩ := Finset.mem_erase.mp hq
      obtain ⟨a, haA, rfl⟩ := Finset.mem_map.mp hq_map
      rw [Function.Embedding.coeFn_mk, star_star]
      exact Finset.mem_erase.mpr ⟨fun h ↦ hqp (congrArg star h), haA⟩
  · simp [hp]

end LagrangeCoefficients

/-! ### 3. Pointwise Unit-Circle Bound (Lemma 3) -/

section PointwiseBound

private lemma infDist_pos_and_le_norm_sub {w z : ℂ} (hw : w ∈ Complex.openUnitDisk)
    (hz : z ∈ Complex.unitCircleSet) : 0 < Metric.infDist w Complex.unitCircleSet ∧
      Metric.infDist w Complex.unitCircleSet ≤ ‖z - w‖ := by
  have hw_lt : ‖w‖ < 1 := Complex.mem_openUnitDisk_iff.mp hw
  refine ⟨?_, (Metric.infDist_le_dist_of_mem hz).trans_eq (by rw [dist_comm, dist_eq_norm])⟩
  rw [infDist_unitCircleSet_of_norm_le_one hw_lt.le]; exact sub_pos.mpr hw_lt

/-- Pointwise unit-circle upper bound on approximating $(z - q)^{-m}$ by $m$ distinct simple poles
in `Complex.openUnitDisk` using `lagrangePoleCoeff Finset.univ p`. -/
theorem norm_sum_lagrangePoleCoeff_sub_inv_pow_le {m : ℕ} (hm : 1 ≤ m) {p : Fin m → ℂ}
    (hp_inj : Function.Injective p) (hp_disk : ∀ i, p i ∈ Complex.openUnitDisk)
    {q : ℂ} (hq : q ∈ Complex.openUnitDisk) {z : ℂ} (hz : z ∈ Complex.unitCircleSet) :
    ‖(∑ i : Fin m, lagrangePoleCoeff Finset.univ p i * (z - p i)⁻¹) - ((z - q) ^ m)⁻¹‖ ≤
      (∑ k ∈ Finset.Icc 1 m, ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        ∑ i ∈ Finset.Icc 1 k, ∑ T ∈ S.powersetCard i, ‖q‖ ^ (k - i) * ∏ j ∈ T, ‖p j - q‖) /
        (Metric.infDist q Complex.unitCircleSet ^ m *
          ∏ i : Fin m, Metric.infDist (p i) Complex.unitCircleSet) := by
  have hz_norm : ‖z‖ = 1 := Complex.mem_unitCircleSet_iff.mp hz
  obtain ⟨hdq_pos, hdq_le⟩ := infDist_pos_and_le_norm_sub hq hz
  have hdp : ∀ i : Fin m, 0 < Metric.infDist (p i) Complex.unitCircleSet ∧
      Metric.infDist (p i) Complex.unitCircleSet ≤ ‖z - p i‖ :=
    fun i ↦ infDist_pos_and_le_norm_sub (hp_disk i) hz
  have hzp_ne : ∀ i ∈ (Finset.univ : Finset (Fin m)), z ≠ p i := fun i _ h ↦ by
    have h0 := (hdp i).1.trans_le (hdp i).2; simp [h] at h0
  rw [sum_lagrangePoleCoeff_mul_inv ⟨⟨0, hm⟩, Finset.mem_univ _⟩ hp_inj.injOn hzp_ne]
  have hprod_ne : (∏ i : Fin m, (z - p i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero.mpr (hzp_ne i hi)
  have hzq_ne : (z - q) ^ m ≠ 0 :=
    pow_ne_zero m (sub_ne_zero.mpr fun h ↦ by have h0 := hdq_pos.trans_le hdq_le; simp [h] at h0)
  rw [show (∏ i : Fin m, (z - p i))⁻¹ - ((z - q) ^ m)⁻¹ =
      ((z - q) ^ m - ∏ i : Fin m, (z - p i)) / ((z - q) ^ m * ∏ i : Fin m, (z - p i)) by
    field_simp [hprod_ne, hzq_ne], norm_div, norm_mul, norm_pow, norm_prod]
  have hnum_id : (z - q) ^ m - ∏ i : Fin m, (z - p i) = ∑ k ∈ Finset.Icc 1 m, z ^ (m - k) *
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ((-q) ^ k - ∏ j ∈ S, (-p j)) := by
    have h1 : (z - q) ^ m = z ^ m + ∑ k ∈ Finset.Icc 1 m, z ^ (m - k) *
        ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, (-q) ^ k := by
      have h1a := prod_add_eq_pow_add_sum_powersetCard (Finset.univ : Finset (Fin m)) (fun _ ↦ -q) z
      rw [show (∏ _ : Fin m, (-q + z)) = (z - q) ^ m by simp [sub_eq_neg_add], Finset.card_fin]
        at h1a
      refine h1a.trans (congrArg (z ^ m + ·) (Finset.sum_congr rfl fun k _ ↦
        congrArg (z ^ (m - k) * ·) (Finset.sum_congr rfl fun S hS ↦ ?_)))
      rw [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
    have h2 : (∏ i : Fin m, (z - p i)) = z ^ m + ∑ k ∈ Finset.Icc 1 m, z ^ (m - k) *
        ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ∏ j ∈ S, (-p j) := by
      conv_lhs => rw [show ∏ i : Fin m, (z - p i) = ∏ i : Fin m, (-p i + z) by
        simp [sub_eq_neg_add]]
      simpa [Finset.card_fin] using
        prod_add_eq_pow_add_sum_powersetCard (Finset.univ : Finset (Fin m)) (fun i ↦ -p i) z
    rw [h1, h2, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hnum : ‖(z - q) ^ m - ∏ i : Fin m, (z - p i)‖ ≤
      ∑ k ∈ Finset.Icc 1 m, ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        ∑ i ∈ Finset.Icc 1 k, ∑ T ∈ S.powersetCard i, ‖q‖ ^ (k - i) * ∏ j ∈ T, ‖p j - q‖ := by
    rw [hnum_id]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, norm_pow, hz_norm, one_pow, one_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S hS ↦ ?_)
    have hlem := norm_pow_sub_prod_le_finset S (fun j ↦ -p j) (-q)
    have hsub : ∀ j : Fin m, -p j - -q = -(p j - q) := fun j ↦ by ring
    simp_rw [(Finset.mem_powersetCard.mp hS).2, norm_neg, hsub, norm_neg] at hlem; exact hlem
  have hden_pos : 0 < Metric.infDist q Complex.unitCircleSet ^ m *
      ∏ i : Fin m, Metric.infDist (p i) Complex.unitCircleSet :=
    mul_pos (pow_pos hdq_pos m) (Finset.prod_pos fun i _ ↦ (hdp i).1)
  have hden_le : Metric.infDist q Complex.unitCircleSet ^ m *
      (∏ i : Fin m, Metric.infDist (p i) Complex.unitCircleSet) ≤
      ‖z - q‖ ^ m * ∏ i : Fin m, ‖z - p i‖ :=
    mul_le_mul (pow_le_pow_left₀ hdq_pos.le hdq_le m)
      (prod_le_prod_of_nonneg Finset.univ (fun j _ ↦ (hdp j).1.le) fun i _ ↦ (hdp i).2)
      (Finset.prod_nonneg fun i _ ↦ (hdp i).1.le) (pow_nonneg (norm_nonneg _) m)
  exact div_le_div₀ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
    hnum hden_pos hden_le

/-- Existence of simple-pole residues `c : Fin m → ℂ` bounding the pointwise unit-circle error
between `∑ i, c i * (z - p i)⁻¹` and `((z - q) ^ m)⁻¹` for pairwise distinct poles `p` and target
pole `q` in `Complex.openUnitDisk`. -/
theorem exists_simplePole_pointwise_bound {m : ℕ} (hm : 1 ≤ m) {p : Fin m → ℂ}
    (hp_inj : Function.Injective p) (hp_disk : ∀ i, p i ∈ Complex.openUnitDisk)
    {q : ℂ} (hq : q ∈ Complex.openUnitDisk) :
    ∃ c : Fin m → ℂ, ∀ z ∈ Complex.unitCircleSet,
      ‖(∑ i : Fin m, c i * (z - p i)⁻¹) - ((z - q) ^ m)⁻¹‖ ≤
        (∑ k ∈ Finset.Icc 1 m, ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
          ∑ i ∈ Finset.Icc 1 k, ∑ T ∈ S.powersetCard i, ‖q‖ ^ (k - i) * ∏ j ∈ T, ‖p j - q‖) /
          (Metric.infDist q Complex.unitCircleSet ^ m *
            ∏ i : Fin m, Metric.infDist (p i) Complex.unitCircleSet) :=
  ⟨lagrangePoleCoeff Finset.univ p,
    fun _ hz ↦ norm_sum_lagrangePoleCoeff_sub_inv_pow_le hm hp_inj hp_disk hq hz⟩

end PointwiseBound

/-! ### 4. Single-Input Single-Output Hardy-Norm Bounds (Corollary 2) -/

section SISOBound

/-- Multiplicative pole-sensitivity factor
$\frac{(|q|+2)^j - (|q|+1)^j}{d(q, \mathbb{C}_1)^j (1 - r)^j}$ in the single-input single-output
repeated-pole approximation bound. -/
def sisoPoleFactor (q : ℂ) (r : ℝ) (j : ℕ) : ℝ :=
  ((‖q‖ + 2) ^ j - (‖q‖ + 1) ^ j) / (Metric.infDist q Complex.unitCircleSet ^ j * (1 - r) ^ j)
/-- Definitional expansion of `sisoPoleFactor`. -/
theorem sisoPoleFactor_def (q : ℂ) (r : ℝ) (j : ℕ) : sisoPoleFactor q r j =
    ((‖q‖ + 2) ^ j - (‖q‖ + 1) ^ j) /
      (Metric.infDist q Complex.unitCircleSet ^ j * (1 - r) ^ j) := by rfl
/-- Strict positivity of `sisoPoleFactor q r j` for `q ∈ Complex.openUnitDisk`, `r < 1`, and
`1 ≤ j`. -/
theorem sisoPoleFactor_pos {q : ℂ} (hq : q ∈ Complex.openUnitDisk) {r : ℝ} (hr : r < 1)
    {j : ℕ} (hj : 1 ≤ j) : 0 < sisoPoleFactor q r j := by
  have hq_lt : ‖q‖ < 1 := Complex.mem_openUnitDisk_iff.mp hq
  have hdq : 0 < Metric.infDist q Complex.unitCircleSet := by
    rw [infDist_unitCircleSet_of_norm_le_one hq_lt.le]; exact sub_pos.mpr hq_lt
  exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)))
    (mul_pos (pow_pos hdq j) (pow_pos (sub_pos.mpr hr) j))

private lemma continuousOn_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    {t : Set ℂ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun z ↦ ∑ i ∈ s, f i z) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_inv_pow_unitCircleSet {w : ℂ} (hw : w ∈ Complex.openUnitDisk)
    (k : ℕ) : ContinuousOn (fun z : ℂ ↦ ((z - w) ^ k)⁻¹) Complex.unitCircleSet := by
  refine ((continuous_id.sub continuous_const).pow k).continuousOn.inv₀ fun z hz ↦
    pow_ne_zero k (sub_ne_zero.mpr fun h ↦ ?_)
  have hzw : ‖z‖ = ‖w‖ := congrArg norm h
  linarith [Complex.mem_unitCircleSet_iff.mp hz, Complex.mem_openUnitDisk_iff.mp hw]

private lemma sum_Icc_choose_pow (a b : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, a ^ k * b ^ (n - k) * (n.choose k : ℝ) = (a + b) ^ n - b ^ n := by
  have hrng : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hbin := add_pow a b n
  rw [hrng, Finset.sum_insert (by simp)] at hbin
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one] at hbin
  linarith

private lemma siso_numerator_bound {m : ℕ} {p : Fin m → ℂ} {q : ℂ}
    (hd_lt : poleSetMaxDist q (Finset.univ.image p) < 1) :
    (∑ k ∈ Finset.Icc 1 m, ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      ∑ i ∈ Finset.Icc 1 k, ∑ T ∈ S.powersetCard i, ‖q‖ ^ (k - i) * ∏ j ∈ T, ‖p j - q‖) ≤
      ((‖q‖ + 2) ^ m - (‖q‖ + 1) ^ m) * poleSetMaxDist q (Finset.univ.image p) := by
  set d := poleSetMaxDist q (Finset.univ.image p)
  have hd_nn : 0 ≤ d := poleSetMaxDist_nonneg q _
  have hdist : ∀ j : Fin m, ‖p j - q‖ ≤ d := fun j ↦ by
    rw [← dist_eq_norm]
    exact dist_le_poleSetMaxDist (Finset.mem_image_of_mem p (Finset.mem_univ j))
  have hstep1 : (∑ k ∈ Finset.Icc 1 m, ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      ∑ i ∈ Finset.Icc 1 k, ∑ T ∈ S.powersetCard i, ‖q‖ ^ (k - i) * ∏ j ∈ T, ‖p j - q‖) ≤
      ∑ k ∈ Finset.Icc 1 m, ((d + ‖q‖) ^ k - ‖q‖ ^ k) * (m.choose k : ℝ) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hS_bound : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        (∑ i ∈ Finset.Icc 1 k, ∑ T ∈ S.powersetCard i, ‖q‖ ^ (k - i) * ∏ j ∈ T, ‖p j - q‖) ≤
          (d + ‖q‖) ^ k - ‖q‖ ^ k := fun S hS ↦ by
      calc (∑ i ∈ Finset.Icc 1 k, ∑ T ∈ S.powersetCard i, ‖q‖ ^ (k - i) * ∏ j ∈ T, ‖p j - q‖)
          ≤ ∑ i ∈ Finset.Icc 1 k, ∑ T ∈ S.powersetCard i, ‖q‖ ^ (k - i) * d ^ i :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun T hT ↦
              mul_le_mul_of_nonneg_left ((prod_le_prod_of_nonneg T (fun _ _ ↦ norm_nonneg _)
                fun j _ ↦ hdist j).trans_eq (by rw [Finset.prod_const,
                  (Finset.mem_powersetCard.mp hT).2])) (pow_nonneg (norm_nonneg q) _)
        _ = ∑ i ∈ Finset.Icc 1 k, d ^ i * ‖q‖ ^ (k - i) * (k.choose i : ℝ) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.sum_const, Finset.card_powersetCard,
                (Finset.mem_powersetCard.mp hS).2, nsmul_eq_mul]; ring
        _ = (d + ‖q‖) ^ k - ‖q‖ ^ k := sum_Icc_choose_pow d ‖q‖ k
    refine (Finset.sum_le_sum hS_bound).trans_eq ?_
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul, mul_comm]
  have hstep2 : (∑ k ∈ Finset.Icc 1 m, ((d + ‖q‖) ^ k - ‖q‖ ^ k) * (m.choose k : ℝ)) =
      ∑ k ∈ Finset.Icc 1 m, d ^ k * (‖q‖ + 1) ^ (m - k) * (m.choose k : ℝ) := by
    have ha := sum_Icc_choose_pow (d + ‖q‖) 1 m; have hb := sum_Icc_choose_pow ‖q‖ 1 m
    have hc := sum_Icc_choose_pow d (‖q‖ + 1) m; simp only [one_pow, mul_one] at ha hb
    have hsub : (∑ k ∈ Finset.Icc 1 m, ((d + ‖q‖) ^ k - ‖q‖ ^ k) * (m.choose k : ℝ)) =
        (∑ k ∈ Finset.Icc 1 m, (d + ‖q‖) ^ k * (m.choose k : ℝ)) -
          ∑ k ∈ Finset.Icc 1 m, ‖q‖ ^ k * (m.choose k : ℝ) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have heq_pow : (d + ‖q‖ + 1) ^ m = (d + (‖q‖ + 1)) ^ m := by ring
    rw [hsub, ha, hb, heq_pow]; linarith
  have hstep3 : (∑ k ∈ Finset.Icc 1 m, d ^ k * (‖q‖ + 1) ^ (m - k) * (m.choose k : ℝ)) ≤
      ((‖q‖ + 2) ^ m - (‖q‖ + 1) ^ m) * d := by
    calc (∑ k ∈ Finset.Icc 1 m, d ^ k * (‖q‖ + 1) ^ (m - k) * (m.choose k : ℝ))
        ≤ ∑ k ∈ Finset.Icc 1 m, d * (‖q‖ + 1) ^ (m - k) * (m.choose k : ℝ) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            ((pow_le_pow_of_le_one hd_nn hd_lt.le (Finset.mem_Icc.mp hk).1).trans_eq (pow_one d))
            (by positivity)) (Nat.cast_nonneg _)
      _ = (∑ k ∈ Finset.Icc 1 m, (1 : ℝ) ^ k * (‖q‖ + 1) ^ (m - k) * (m.choose k : ℝ)) * d := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ((‖q‖ + 2) ^ m - (‖q‖ + 1) ^ m) * d := by
          rw [sum_Icc_choose_pow 1 (‖q‖ + 1) m]; ring
  exact (hstep1.trans_eq hstep2).trans hstep3

private lemma norm_sum_lagrangePoleCoeff_le_sisoPoleFactor {m : ℕ} (hm : 1 ≤ m)
    {r : ℝ} (hr : r < 1) {p : Fin m → ℂ} (hp_inj : Function.Injective p)
    (hp_ball : ∀ i, p i ∈ Metric.closedBall 0 r) {q : ℂ} (hq : q ∈ Complex.openUnitDisk)
    (hd_lt : poleSetMaxDist q (Finset.univ.image p) < 1)
    {z : ℂ} (hz : z ∈ Complex.unitCircleSet) :
    ‖(∑ i : Fin m, lagrangePoleCoeff Finset.univ p i * (z - p i)⁻¹) - ((z - q) ^ m)⁻¹‖ ≤
      sisoPoleFactor q r m * poleSetMaxDist q (Finset.univ.image p) := by
  have hp_disk : ∀ i, p i ∈ Complex.openUnitDisk := fun i ↦
    Complex.mem_openUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp (hp_ball i)).trans_lt hr)
  have hq_lt : ‖q‖ < 1 := Complex.mem_openUnitDisk_iff.mp hq
  have hdq_pos : 0 < Metric.infDist q Complex.unitCircleSet := by
    rw [infDist_unitCircleSet_of_norm_le_one hq_lt.le]; exact sub_pos.mpr hq_lt
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr
  have hprod_ge : (1 - r) ^ m ≤ ∏ i : Fin m, Metric.infDist (p i) Complex.unitCircleSet := by
    rw [show (1 - r) ^ m = ∏ _ : Fin m, (1 - r) by simp]
    exact prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ h1r_pos.le) fun i _ ↦ by
      have hpi : ‖p i‖ ≤ r := mem_closedBall_zero_iff.mp (hp_ball i)
      rw [infDist_unitCircleSet_of_norm_le_one (hpi.trans hr.le)]; linarith
  refine (norm_sum_lagrangePoleCoeff_sub_inv_pow_le hm hp_inj hp_disk hq hz).trans ?_
  rw [sisoPoleFactor_def, div_mul_eq_mul_div]
  exact div_le_div₀ (mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (by linarith) m))
      (poleSetMaxDist_nonneg _ _))
    (siso_numerator_bound hd_lt) (mul_pos (pow_pos hdq_pos m) (pow_pos h1r_pos m))
    (mul_le_mul_of_nonneg_left hprod_ge (pow_pos hdq_pos m).le)

/-- Single-input single-output repeated-pole approximation bound in the scalar $\mathcal{H}_\infty$
and $\mathcal{H}_2$ norms for $m$ pairwise distinct poles in `Metric.closedBall 0 r` (`r < 1`) with
maximum distance `< 1` to `q ∈ Complex.openUnitDisk`. -/
theorem exists_siso_simplePole_hardy_bound {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : r < 1)
    {p : Fin m → ℂ} (hp_inj : Function.Injective p)
    (hp_ball : ∀ i, p i ∈ Metric.closedBall 0 r) {q : ℂ} (hq : q ∈ Complex.openUnitDisk)
    (hd_lt : poleSetMaxDist q (Finset.univ.image p) < 1) :
    ∃ c : Fin m → ℂ,
      scalarHardyHInfNorm
        (fun z ↦ (∑ i : Fin m, c i * (z - p i)⁻¹) - ((z - q) ^ m)⁻¹) ≤
          sisoPoleFactor q r m * poleSetMaxDist q (Finset.univ.image p) ∧
      scalarHardyH2Norm
        (fun z ↦ (∑ i : Fin m, c i * (z - p i)⁻¹) - ((z - q) ^ m)⁻¹) ≤
          sisoPoleFactor q r m * poleSetMaxDist q (Finset.univ.image p) := by
  let c : Fin m → ℂ := lagrangePoleCoeff Finset.univ p
  have hp_disk : ∀ i, p i ∈ Complex.openUnitDisk := fun i ↦
    Complex.mem_openUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp (hp_ball i)).trans_lt hr)
  have hHInf : scalarHardyHInfNorm
      (fun z ↦ (∑ i : Fin m, c i * (z - p i)⁻¹) - ((z - q) ^ m)⁻¹) ≤
        sisoPoleFactor q r m * poleSetMaxDist q (Finset.univ.image p) :=
    scalarHardyHInfNorm_le_of_forall fun z hz ↦
      norm_sum_lagrangePoleCoeff_le_sisoPoleFactor hm hr hp_inj hp_ball hq hd_lt hz
  have hcont : ContinuousOn
      (fun z : ℂ ↦ (∑ i : Fin m, c i * (z - p i)⁻¹) - ((z - q) ^ m)⁻¹) Complex.unitCircleSet :=
    ContinuousOn.sub (continuousOn_sum_complex _ _ fun i _ ↦ continuousOn_const.mul
      (by simpa using continuousOn_inv_pow_unitCircleSet (hp_disk i) 1))
      (continuousOn_inv_pow_unitCircleSet hq m)
  exact ⟨c, hHInf, (scalarHardyH2Norm_le_scalarHardyHInfNorm_of_continuousOn hcont).trans hHInf⟩

/-- Direct `Finset ℂ` scalar $\mathcal{H}_\infty$ bound for approximating $(z - q)^{-j}$ using
`lagrangePoleCoeff A id` over a subset `A ⊆ Metric.closedBall 0 r` of cardinality `j ≥ 1`. -/
theorem scalarHardyHInfNorm_lagrangePoleCoeff_sub_le {A : Finset ℂ} {j : ℕ} (hj : 1 ≤ j)
    (hcard : A.card = j) {r : ℝ} (hr : r < 1) (hA_ball : (A : Set ℂ) ⊆ Metric.closedBall 0 r)
    {q : ℂ} (hq : q ∈ Complex.openUnitDisk) (hd_lt : poleSetMaxDist q A < 1) :
    scalarHardyHInfNorm
      (fun z ↦ (∑ p ∈ A, lagrangePoleCoeff A id p * (z - p)⁻¹) - ((z - q) ^ j)⁻¹) ≤
        sisoPoleFactor q r j * poleSetMaxDist q A := by
  classical
  let e : Fin j ≃ A := (A.equivFinOfCardEq hcard).symm
  let p : Fin j → ℂ := fun i ↦ (e i).1
  have hp_inj : Function.Injective p := Subtype.coe_injective.comp e.injective
  have himg : Finset.univ.image p = A := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, p]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  have hcoeff : ∀ i : Fin j, lagrangePoleCoeff Finset.univ p i = lagrangePoleCoeff A id (p i) :=
    fun i ↦ by
      rw [lagrangePoleCoeff_of_mem p (Finset.mem_univ i), lagrangePoleCoeff_of_mem id (e i).2]
      congr 1; refine Finset.prod_bij (fun k _ ↦ p k)
        (fun k hk ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (hp_inj h), (e k).2⟩)
        (fun _ _ _ _ h ↦ hp_inj h)
        (fun x hx ↦ ⟨e.symm ⟨x, Finset.mem_of_mem_erase hx⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hx).1 (by simp [← h]),
            Finset.mem_univ _⟩, by simp [p]⟩) (fun _ _ ↦ rfl)
  have hsum : ∀ z : ℂ, (∑ x ∈ A, lagrangePoleCoeff A id x * (z - x)⁻¹) =
      ∑ i : Fin j, lagrangePoleCoeff Finset.univ p i * (z - p i)⁻¹ := fun z ↦ by
    conv_lhs => rw [← himg, Finset.sum_image fun _ _ _ _ h ↦ hp_inj h]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [himg, hcoeff i]
  refine scalarHardyHInfNorm_le_of_forall fun z hz ↦ ?_; rw [hsum z, ← himg]
  exact norm_sum_lagrangePoleCoeff_le_sisoPoleFactor hj hr hp_inj
    (fun i ↦ hA_ball (e i).2) hq (himg.symm ▸ hd_lt) hz

end SISOBound

/-! ### 5. Multi-Input Multi-Output Simple-Pole Approximation (Theorem 1) -/

section MIMOApprox

variable {mHat nHat : Type*} [Fintype mHat] [Fintype nHat]

/-- Explicit $\mathcal{H}_\infty$ simple-pole approximation constant $c_S'$ depending only on `S`
and the closed-ball radius `r` (equal to `1` when `S = 0`). -/
def mimoApproxConstHInf (S : StrictlyProperTransferFun mHat nHat) (r : ℝ) : ℝ := by
  classical
  exact if S = 0 then 1
    else ∑ q ∈ S.poles, ∑ j ∈ Finset.Icc 1 (S.poleMultiplicity q),
      matrixOpNorm (S.pfdCoeff q j) * sisoPoleFactor q r j
/-- Value of `mimoApproxConstHInf` at the zero transfer function. -/
@[simp] theorem mimoApproxConstHInf_zero (r : ℝ) :
    mimoApproxConstHInf (0 : StrictlyProperTransferFun mHat nHat) r = 1 := by
  simp [mimoApproxConstHInf]
/-- Formula for `mimoApproxConstHInf S r` when `S ≠ 0`. -/
theorem mimoApproxConstHInf_of_ne_zero {S : StrictlyProperTransferFun mHat nHat} (hS : S ≠ 0)
    (r : ℝ) : mimoApproxConstHInf S r = ∑ q ∈ S.poles, ∑ j ∈ Finset.Icc 1 (S.poleMultiplicity q),
      matrixOpNorm (S.pfdCoeff q j) * sisoPoleFactor q r j := by
  simp [mimoApproxConstHInf, hS]
/-- Explicit $\mathcal{H}_2$ simple-pole approximation constant $c_S$ depending only on `S` and
the closed-ball radius `r` (equal to `1` when `S = 0`). -/
def mimoApproxConstH2 (S : StrictlyProperTransferFun mHat nHat) (r : ℝ) : ℝ := by
  classical
  exact if S = 0 then 1
    else Real.sqrt (min (Fintype.card mHat) (Fintype.card nHat) : ℝ) * mimoApproxConstHInf S r
/-- Value of `mimoApproxConstH2` at the zero transfer function. -/
@[simp] theorem mimoApproxConstH2_zero (r : ℝ) :
    mimoApproxConstH2 (0 : StrictlyProperTransferFun mHat nHat) r = 1 := by
  simp [mimoApproxConstH2]
/-- Formula for `mimoApproxConstH2 S r` when `S ≠ 0`. -/
theorem mimoApproxConstH2_of_ne_zero {S : StrictlyProperTransferFun mHat nHat} (hS : S ≠ 0)
    (r : ℝ) : mimoApproxConstH2 S r =
      Real.sqrt (min (Fintype.card mHat) (Fintype.card nHat) : ℝ) * mimoApproxConstHInf S r := by
  simp [mimoApproxConstH2, hS]

private lemma exists_pfdCoeff_ne_zero {S : StrictlyProperTransferFun mHat nHat} (hS : S ≠ 0) :
    ∃ q ∈ S.poles, ∃ j ∈ Finset.Icc 1 (S.poleMultiplicity q), S.pfdCoeff q j ≠ 0 := by
  by_contra! hall
  have heval0 : ∀ z ∈ Complex.unitCircleSet, S.eval z = 0 := fun z hz ↦ by
    rw [S.eval_eq_pfd_of_one_le_norm (Complex.mem_unitCircleSet_iff.mp hz).ge]
    exact Finset.sum_eq_zero fun q hq ↦ Finset.sum_eq_zero fun j hj ↦ by
      rw [hall q hq j hj, smul_zero]
  exact hS ((hardyHInfNorm_eval_eq_zero_iff S).mp (le_antisymm
    (hardyHInfNorm_le_of_forall fun z hz ↦ by simp [heval0 z hz]) (hardyHInfNorm_nonneg S.eval)))

/-- Strict positivity of `mimoApproxConstHInf S r` for `r < 1`. -/
theorem mimoApproxConstHInf_pos (S : StrictlyProperTransferFun mHat nHat) {r : ℝ} (hr : r < 1) :
    0 < mimoApproxConstHInf S r := by
  rcases eq_or_ne S 0 with rfl | hS
  · simp
  · rw [mimoApproxConstHInf_of_ne_zero hS]
    obtain ⟨q₀, hq₀, j₀, hj₀, hne⟩ := exists_pfdCoeff_ne_zero hS
    refine Finset.sum_pos' (fun q _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg
      (matrixOpNorm_nonneg _) (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity)
        (by linarith) j)) (mul_nonneg (pow_nonneg Metric.infDist_nonneg j)
          (pow_nonneg (sub_pos.mpr hr).le j))))
      ⟨q₀, hq₀, Finset.sum_pos' (fun j hj ↦ mul_nonneg (matrixOpNorm_nonneg _)
          (sisoPoleFactor_pos (S.poles_subset_openUnitDisk hq₀) hr
            (Finset.mem_Icc.mp hj).1).le)
        ⟨j₀, hj₀, mul_pos ((matrixOpNorm_nonneg _).lt_of_ne'
          (mt (matrixOpNorm_eq_zero_iff _).mp hne)) (sisoPoleFactor_pos
            (S.poles_subset_openUnitDisk hq₀) hr (Finset.mem_Icc.mp hj₀).1)⟩⟩

/-- Strict positivity of `mimoApproxConstH2 S r` for `r < 1`. -/
theorem mimoApproxConstH2_pos (S : StrictlyProperTransferFun mHat nHat) {r : ℝ} (hr : r < 1) :
    0 < mimoApproxConstH2 S r := by
  rcases eq_or_ne S 0 with rfl | hS
  · simp
  · rw [mimoApproxConstH2_of_ne_zero hS]
    obtain ⟨q₀, _, j₀, _, hne⟩ := exists_pfdCoeff_ne_zero hS
    have hm_ne : Nonempty mHat := by by_contra! hm0; exact hne (Matrix.ext fun i _ ↦ isEmptyElim i)
    have hn_ne : Nonempty nHat := by by_contra! hn0; exact hne (Matrix.ext fun _ l ↦ isEmptyElim l)
    have hmin_pos : (0 : ℝ) < (min (Fintype.card mHat) (Fintype.card nHat) : ℝ) := by
      exact_mod_cast lt_min Fintype.card_pos Fintype.card_pos
    exact mul_pos (Real.sqrt_pos.mpr hmin_pos) (mimoApproxConstHInf_pos S hr)

private def symLagrangeCoeff (P : Finset ℂ) (q : ℂ) (j : ℕ) (p : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (lagrangePoleCoeff (closestPoles P q j) id p +
    star (lagrangePoleCoeff (closestPoles P (star q) j) id (star p)))
private lemma symLagrangeCoeff_star (P : Finset ℂ) (q : ℂ) (j : ℕ) (p : ℂ) :
    symLagrangeCoeff P (star q) j (star p) = star (symLagrangeCoeff P q j p) := by
  simp only [symLagrangeCoeff, star_star, star_mul', star_inv₀, star_ofNat, star_add, add_comm]

private def approxResidue (S : StrictlyProperTransferFun mHat nHat) (P : Finset ℂ) (p : ℂ) :
    Matrix mHat nHat ℂ :=
  ∑ q ∈ S.poles, ∑ j ∈ Finset.Icc 1 (S.poleMultiplicity q),
    symLagrangeCoeff P q j p • S.pfdCoeff q j
private lemma approxResidue_star (S : StrictlyProperTransferFun mHat nHat) (P : Finset ℂ)
    (p : ℂ) : approxResidue S P (star p) = (approxResidue S P p).map star := by
  have hsum : approxResidue S P (star p) =
      ∑ q ∈ S.poles, ∑ j ∈ Finset.Icc 1 (S.poleMultiplicity q),
        star (symLagrangeCoeff P q j p) • (S.pfdCoeff q j).map star := by
    unfold approxResidue
    refine (Finset.sum_bij (fun q _ ↦ star q) (fun q hq ↦ (S.star_mem_poles_iff q).mpr hq)
      (fun _ _ _ _ h ↦ star_injective h)
      (fun q hq ↦ ⟨star q, (S.star_mem_poles_iff q).mpr hq, star_star q⟩) fun q _ ↦ ?_).symm
    rw [S.poleMultiplicity_star q]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [symLagrangeCoeff_star, S.pfdCoeff_star]
  rw [hsum]; ext i l; simp [Matrix.sum_apply, approxResidue]

private lemma norm_closestSubset_sub_le {S : StrictlyProperTransferFun mHat nHat}
    {P B : Finset ℂ} {r : ℝ} (hP_ball : PolesInClosedBall P r) (hA2 : AssumptionA2 S P)
    (hA4 : AssumptionA4 S P) {q : ℂ} (hq : q ∈ S.poles)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 (S.poleMultiplicity q))
    (hB : IsClosestPoleSubset P q j B) {z : ℂ} (hz : z ∈ Complex.unitCircleSet) :
    ‖(∑ p ∈ P, lagrangePoleCoeff B id p * (z - p)⁻¹) - ((z - q) ^ j)⁻¹‖ ≤
      sisoPoleFactor q r j * poleMaxDist S P := by
  obtain ⟨_, hr1, hP_sub_ball⟩ := (polesInClosedBall_def P r).mp hP_ball
  obtain ⟨hBP, hB_card_min, _⟩ := (isClosestPoleSubset_def P q j B).mp hB
  obtain ⟨hj1, hj_mq⟩ := Finset.mem_Icc.mp hj
  have hB_card : B.card = j := hB_card_min.trans (min_eq_left
    ((hj_mq.trans (S.poleMultiplicity_le_maxPoleMultiplicity q)).trans
      ((assumptionA2_def S P).mp hA2)))
  have hB_ball : (B : Set ℂ) ⊆ Metric.closedBall 0 r :=
    (Finset.coe_subset.mpr hBP).trans hP_sub_ball
  have hq_disk : q ∈ Complex.openUnitDisk := S.poles_subset_openUnitDisk hq
  have hd_le : poleSetMaxDist q B ≤ poleMaxDist S P := by
    refine (poleSetMaxDist_mono_of_isClosestPoleSubset hj_mq hB
      (closestPoles_isClosestPoleSubset P q (S.poleMultiplicity q))).trans ?_
    rw [← poleApproxDist_def S P q]; exact poleApproxDist_le_poleMaxDist P hq
  have hd_lt : poleSetMaxDist q B < 1 := hd_le.trans_lt ((assumptionA4_def S P).mp hA4)
  have hcont : ContinuousOn
      (fun w : ℂ ↦ (∑ p ∈ B, lagrangePoleCoeff B id p * (w - p)⁻¹) - ((w - q) ^ j)⁻¹)
      Complex.unitCircleSet :=
    ContinuousOn.sub (continuousOn_sum_complex _ _ fun p hp ↦ continuousOn_const.mul (by
      simpa using continuousOn_inv_pow_unitCircleSet (Complex.mem_openUnitDisk_iff.mpr
        ((mem_closedBall_zero_iff.mp (hB_ball hp)).trans_lt hr1)) 1))
      (continuousOn_inv_pow_unitCircleSet hq_disk j)
  rw [(Finset.sum_subset hBP fun p _ hpB ↦ by simp [hpB]).symm]
  exact (norm_le_scalarHardyHInfNorm_of_continuousOn hcont hz).trans
    ((scalarHardyHInfNorm_lagrangePoleCoeff_sub_le hj1 hB_card hr1 hB_ball hq_disk hd_lt).trans
      (mul_le_mul_of_nonneg_left hd_le (sisoPoleFactor_pos hq_disk hr1 hj1).le))

private lemma matrixOpNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix mHat nHat ℂ) :
    matrixOpNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, matrixOpNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [matrixOpNorm_add_le (f a) (∑ x ∈ s, f x)]

private lemma norm_symLagrangeCoeff_sub_le {S : StrictlyProperTransferFun mHat nHat}
    {P : Finset ℂ} {r : ℝ} (hP_ball : PolesInClosedBall P r) (hA2 : AssumptionA2 S P)
    (hA3 : AssumptionA3 P) (hA4 : AssumptionA4 S P) {q : ℂ} (hq : q ∈ S.poles)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 (S.poleMultiplicity q))
    {z : ℂ} (hz : z ∈ Complex.unitCircleSet) :
    ‖(∑ p ∈ P, symLagrangeCoeff P q j p * (z - p)⁻¹) - ((z - q) ^ j)⁻¹‖ ≤
      sisoPoleFactor q r j * poleMaxDist S P := by
  have hB1 := norm_closestSubset_sub_le hP_ball hA2 hA4 hq hj
    (closestPoles_isClosestPoleSubset P q j) hz
  let B₂ : Finset ℂ := (closestPoles P (star q) j).map ⟨star, star_injective⟩
  have hB2 : ‖(∑ p ∈ P, lagrangePoleCoeff B₂ id p * (z - p)⁻¹) - ((z - q) ^ j)⁻¹‖ ≤
      sisoPoleFactor q r j * poleMaxDist S P :=
    norm_closestSubset_sub_le hP_ball hA2 hA4 hq hj (by
      simpa [B₂, star_star] using isClosestPoleSubset_map_star
        ((assumptionA3_def P).mp hA3) (closestPoles_isClosestPoleSubset P (star q) j)) hz
  have hB₂_coeff : ∀ p : ℂ, star (lagrangePoleCoeff (closestPoles P (star q) j) id (star p)) =
      lagrangePoleCoeff B₂ id p := fun p ↦ by
    simpa [B₂, star_star] using
      (lagrangePoleCoeff_map_star (closestPoles P (star q) j) (star p)).symm
  have hsym_id : (∑ p ∈ P, symLagrangeCoeff P q j p * (z - p)⁻¹) - ((z - q) ^ j)⁻¹ = (2 : ℂ)⁻¹ *
      (((∑ p ∈ P, lagrangePoleCoeff (closestPoles P q j) id p * (z - p)⁻¹) - ((z - q) ^ j)⁻¹) +
      ((∑ p ∈ P, lagrangePoleCoeff B₂ id p * (z - p)⁻¹) - ((z - q) ^ j)⁻¹)) := by
    have hlin : ∑ p ∈ P, symLagrangeCoeff P q j p * (z - p)⁻¹ = (2 : ℂ)⁻¹ *
        ((∑ p ∈ P, lagrangePoleCoeff (closestPoles P q j) id p * (z - p)⁻¹) +
          ∑ p ∈ P, lagrangePoleCoeff B₂ id p * (z - p)⁻¹) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by simp only [symLagrangeCoeff, hB₂_coeff p]; ring
    rw [hlin]; ring
  rw [hsym_id, norm_mul, show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num]
  linarith [norm_add_le
    ((∑ p ∈ P, lagrangePoleCoeff (closestPoles P q j) id p * (z - p)⁻¹) - ((z - q) ^ j)⁻¹)
    ((∑ p ∈ P, lagrangePoleCoeff B₂ id p * (z - p)⁻¹) - ((z - q) ^ j)⁻¹)]

/-- Simple-pole approximation theorem with explicit `P`-independent constants
`mimoApproxConstH2 S r` and `mimoApproxConstHInf S r` for any finite pole set `P` satisfying
`PolesInClosedBall P r` and Assumptions A2–A4. -/
theorem exists_simplePoleApprox_of_polesInClosedBall
    (S : StrictlyProperTransferFun mHat nHat) {P : Finset ℂ} {r : ℝ}
    (hP_ball : PolesInClosedBall P r) (hA2 : AssumptionA2 S P)
    (hA3 : AssumptionA3 P) (hA4 : AssumptionA4 S P) :
    0 < mimoApproxConstH2 S r ∧ 0 < mimoApproxConstHInf S r ∧
      ∃ (hP_disk : (P : Set ℂ) ⊆ Complex.openUnitDisk) (hP_conj : ∀ p ∈ P, star p ∈ P)
        (G : ℂ → Matrix mHat nHat ℂ) (hG_conj : ∀ p ∈ P, G (star p) = (G p).map star),
        distH2 (simplePoleTransferFun P hP_disk hP_conj G hG_conj) S ≤
          mimoApproxConstH2 S r * poleMaxDist S P ∧
        distHInf (simplePoleTransferFun P hP_disk hP_conj G hG_conj) S ≤
          mimoApproxConstHInf S r * poleMaxDist S P := by
  have hr1 : r < 1 := ((polesInClosedBall_def P r).mp hP_ball).2.1
  have hP_disk : (P : Set ℂ) ⊆ Complex.openUnitDisk :=
    assumptionA1_iff_subset_openUnitDisk.mp ((assumptionA1_def P).mpr ⟨r, hP_ball⟩)
  have hP_conj : ∀ p ∈ P, star p ∈ P := (assumptionA3_def P).mp hA3
  let G : ℂ → Matrix mHat nHat ℂ := approxResidue S P
  have hG_conj : ∀ p ∈ P, G (star p) = (G p).map star := fun p _ ↦ approxResidue_star S P p
  let T := simplePoleTransferFun P hP_disk hP_conj G hG_conj
  refine ⟨mimoApproxConstH2_pos S hr1, mimoApproxConstHInf_pos S hr1,
    hP_disk, hP_conj, G, hG_conj, ?_⟩
  rcases eq_or_ne S 0 with rfl | hS
  · have hHInf0 : distHInf T 0 ≤ 0 := by
      rw [distHInf_def]; refine hardyHInfNorm_le_of_forall fun z hz ↦ ?_
      rw [eval_simplePoleTransferFun_of_one_le_norm P hP_disk hP_conj G hG_conj
        (Complex.mem_unitCircleSet_iff.mp hz).ge, StrictlyProperTransferFun.eval_zero, sub_zero,
        Finset.sum_eq_zero fun p _ ↦ by simp [G, approxResidue], matrixOpNorm_zero]
    have hH20 : distH2 T 0 ≤ 0 := by
      rw [distH2_def]
      have hle := hardyH2Norm_le_sqrt_min_mul_hardyHInfNorm_of_continuousOn (f := fun z ↦
        T.eval z - (0 : StrictlyProperTransferFun mHat nHat).eval z)
        (T.continuousOn_eval_unitCircleSet.sub
          (0 : StrictlyProperTransferFun mHat nHat).continuousOn_eval_unitCircleSet)
      rw [← distHInf_def] at hle
      exact hle.trans (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hHInf0)
    simpa only [poleMaxDist_zero, mul_zero] using And.intro hH20 hHInf0
  · have hHInf : distHInf T S ≤ mimoApproxConstHInf S r * poleMaxDist S P := by
      rw [distHInf_def]; refine hardyHInfNorm_le_of_forall fun z hz ↦ ?_
      have hz1 : 1 ≤ ‖z‖ := (Complex.mem_unitCircleSet_iff.mp hz).ge
      have heval_diff : T.eval z - S.eval z = ∑ q ∈ S.poles, ∑ j ∈ Finset.Icc 1
          (S.poleMultiplicity q), ((∑ p ∈ P, symLagrangeCoeff P q j p * (z - p)⁻¹) -
            ((z - q) ^ j)⁻¹) • S.pfdCoeff q j := by
        rw [eval_simplePoleTransferFun_of_one_le_norm P hP_disk hP_conj G hG_conj hz1,
          S.eval_eq_pfd_of_one_le_norm hz1]
        have hswap : (∑ p ∈ P, (z - p)⁻¹ • G p) =
            ∑ q ∈ S.poles, ∑ j ∈ Finset.Icc 1 (S.poleMultiplicity q),
              (∑ p ∈ P, symLagrangeCoeff P q j p * (z - p)⁻¹) • S.pfdCoeff q j := by
          dsimp only [G, approxResidue]; simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_smul]
          congr 1; exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
        rw [hswap, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
      rw [heval_diff]; refine (matrixOpNorm_sum_le S.poles _).trans ?_
      rw [mimoApproxConstHInf_of_ne_zero hS, Finset.sum_mul]
      refine Finset.sum_le_sum fun q hq ↦ ?_; rw [Finset.sum_mul]
      refine (matrixOpNorm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      rw [matrixOpNorm_smul]
      exact (mul_le_mul_of_nonneg_right
        (norm_symLagrangeCoeff_sub_le hP_ball hA2 hA3 hA4 hq hj hz)
        (matrixOpNorm_nonneg _)).trans_eq (by ring)
    have hH2 : distH2 T S ≤ mimoApproxConstH2 S r * poleMaxDist S P := by
      rw [distH2_def, mimoApproxConstH2_of_ne_zero hS, mul_assoc]
      have hle := hardyH2Norm_le_sqrt_min_mul_hardyHInfNorm_of_continuousOn
        (f := fun z ↦ T.eval z - S.eval z)
        (T.continuousOn_eval_unitCircleSet.sub S.continuousOn_eval_unitCircleSet)
      rw [← distHInf_def] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left hHInf (Real.sqrt_nonneg _))
    exact ⟨hH2, hHInf⟩

/-- Simple-pole approximation bound packaged directly as membership in `simplePoleApproxSpace`
under `PolesInClosedBall P r` and Assumptions A2–A4. -/
theorem exists_mem_simplePoleApproxSpace_of_polesInClosedBall
    (S : StrictlyProperTransferFun mHat nHat) {P : Finset ℂ} {r : ℝ}
    (hP_ball : PolesInClosedBall P r) (hA2 : AssumptionA2 S P)
    (hA3 : AssumptionA3 P) (hA4 : AssumptionA4 S P) :
    ∃ T ∈ simplePoleApproxSpace mHat nHat P,
      distH2 T S ≤ mimoApproxConstH2 S r * poleMaxDist S P ∧
      distHInf T S ≤ mimoApproxConstHInf S r * poleMaxDist S P := by
  obtain ⟨_, _, hP_disk, hP_conj, G, hG_conj, hd2, hdInf⟩ :=
    exists_simplePoleApprox_of_polesInClosedBall S hP_ball hA2 hA3 hA4
  exact ⟨simplePoleTransferFun P hP_disk hP_conj G hG_conj,
    simplePoleTransferFun_mem_simplePoleApproxSpace P hP_disk hP_conj G hG_conj, hd2, hdInf⟩

/-- Multi-input multi-output simple-pole approximation theorem: for any
$S \in \frac{1}{z}\mathcal{R}\mathcal{H}_\infty$ and finite pole set `P` satisfying Assumptions
A1–A4, there exist positive constants $c_S, c_S' > 0$ (depending only on $S$ and the closed-ball
radius $r$ from A1) and conjugate-symmetric residue matrices `G` such that the real rational
simple-pole transfer function $\sum_{p \in \mathcal{P}} G_p (z - p)^{-1}$ approximates $S$ within
$c_S D(\mathcal{P})$ in $\mathcal{H}_2$ and $c_S' D(\mathcal{P})$ in $\mathcal{H}_\infty$. -/
theorem exists_simplePoleApprox
    (S : StrictlyProperTransferFun mHat nHat) {P : Finset ℂ}
    (hA1 : AssumptionA1 P) (hA2 : AssumptionA2 S P)
    (hA3 : AssumptionA3 P) (hA4 : AssumptionA4 S P) :
    ∃ cS > 0, ∃ cS' > 0, ∃ (hP_disk : (P : Set ℂ) ⊆ Complex.openUnitDisk)
      (hP_conj : ∀ p ∈ P, star p ∈ P) (G : ℂ → Matrix mHat nHat ℂ)
      (hG_conj : ∀ p ∈ P, G (star p) = (G p).map star),
      distH2 (simplePoleTransferFun P hP_disk hP_conj G hG_conj) S ≤ cS * poleMaxDist S P ∧
      distHInf (simplePoleTransferFun P hP_disk hP_conj G hG_conj) S ≤ cS' * poleMaxDist S P := by
  obtain ⟨r, hP_ball⟩ := (assumptionA1_def P).mp hA1
  obtain ⟨hc2, hcInf, hP_disk, hP_conj, G, hG_conj, hd2, hdInf⟩ :=
    exists_simplePoleApprox_of_polesInClosedBall S hP_ball hA2 hA3 hA4
  exact ⟨mimoApproxConstH2 S r, hc2, mimoApproxConstHInf S r, hcInf, hP_disk, hP_conj, G,
    hG_conj, hd2, hdInf⟩

end MIMOApprox

end Papers.arxiv_2207_03982
