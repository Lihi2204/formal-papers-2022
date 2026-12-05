module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Hillairet, Anthony Reveillac, "On
   the chaotic expansion for counting processes", arXiv:2209.01972,
   https://arxiv.org/abs/2209.01972, DOI: https://doi.org/10.1214/24-ejp1193. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01972.FactorialIntegrals

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Multivariate Mecke Identity, $L^2$-Integrability, and Generalized Malliavin IBP

Formalizes the stochastic integration and duality results on bounded rectangles from Section 2.2.2
of Hillairet and Réveillac, *On the chaotic expansion for counting processes*
(`arXiv:2209.01972`):

- Signed multivariate Slivnyak–Mecke identity `mecke_factorialIntTM` for `factorialIntTM`.
- $L^2(\mathbb{P})$-integrability of `factorialIntTM` and `wienerItoIntTM`, linearity of
  `wienerItoIntTM` on $L^1(([0,T]\times[0,M])^j)$, and zero-mean property
  $\mathbb{E}[I_j^{T,M}(g)] = 0$ for $j \ge 1$.
- Generalized Malliavin integration-by-parts formula `generalized_malliavin_ibp_TM`:
  $\mathbb{E}\left[\int_{([0,T]\times[0,M])^j} g(x)\,D^j_x F\,dx\right] =
  \mathbb{E}[F\,I_j^{T,M}(g)]$.

## Main declarations

- `Papers.«arxiv-2209.01972».mecke_factorialIntTM`.
- `Papers.«arxiv-2209.01972».memLp_factorialIntTM_two`,
  `Papers.«arxiv-2209.01972».memLp_wienerItoIntTM_two`,
  `Papers.«arxiv-2209.01972».integrable_wienerItoIntTM`,
  `Papers.«arxiv-2209.01972».wienerItoIntTM_add_ae`,
  `Papers.«arxiv-2209.01972».wienerItoIntTM_sub_ae`,
  `Papers.«arxiv-2209.01972».integral_wienerItoIntTM_eq_zero`.
- `Papers.«arxiv-2209.01972».integrable_mul_wienerItoIntTM`,
  `Papers.«arxiv-2209.01972».integrable_mul_iterDiff`,
  `Papers.«arxiv-2209.01972».generalized_malliavin_ibp_TM`.

## Source correspondence

- `main.tex` (`\label{theorem:generalizedIPP}`,
  `\label{eq:IPPgeneralized}`):
  - `mecke_factorialIntTM`, `memLp_wienerItoIntTM_two`, `integral_wienerItoIntTM_eq_zero`,
    `generalized_malliavin_ibp_TM`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2209_01972

private lemma mem_range_card_succ {j : ℕ} (J : Finset (Fin j)) :
    J.card ∈ Finset.range (j + 1) :=
  Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Finset.card_le_univ J) (by simp)))

private lemma measurable_init_fst_pair {α : Type*} [MeasurableSpace α] (k : ℕ) :
    Measurable fun p : (Fin (k + 1) → SpaceX) × α ↦ Fin.init p.1 :=
  Measurable.of_eval fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_fst

/-- Joint measurability of multi-point insertion `(x, ω) ↦ addPoints x ω`. -/
@[fun_prop] theorem measurable_addPoints_pair (m : ℕ) :
    Measurable fun p : (Fin m → SpaceX) × ConfigX ↦ addPoints p.1 p.2 := by
  induction m with
  | zero =>
    have heq : (fun p : (Fin 0 → SpaceX) × ConfigX ↦ addPoints p.1 p.2) = Prod.snd :=
      funext fun ⟨x, ω⟩ ↦ addPoints_zero x ω
    rw [heq]; exact measurable_snd
  | succ m ih =>
    have heq : (fun p : (Fin (m + 1) → SpaceX) × ConfigX ↦ addPoints p.1 p.2) =
        fun p ↦ (addPoints (Fin.init p.1) p.2).insertPt (p.1 (Fin.last m)) :=
      funext fun ⟨x, ω⟩ ↦ by rw [addPoints_succ, addOnePoint_def]
    rw [heq]; exact measurable_insertPt_pair.comp (((measurable_pi_apply (Fin.last m)).comp
      measurable_fst).prodMk (ih.comp ((measurable_init_fst_pair m).prodMk measurable_snd)))

private lemma measurable_addFinset_pair {n : ℕ} (J : Finset (Fin n)) :
    Measurable fun p : (Fin n → SpaceX) × ConfigX ↦ addFinset p.1 J p.2 := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    have heq : (fun p : (Fin n → SpaceX) × ConfigX ↦ addFinset p.1 ∅ p.2) = Prod.snd :=
      funext fun p ↦ addFinset_empty p.1 p.2
    rw [heq]; exact measurable_snd
  | insert i s _ ih =>
    have heq : (fun p : (Fin n → SpaceX) × ConfigX ↦ addFinset p.1 (insert i s) p.2) =
        fun p ↦ (addFinset p.1 s p.2).insertPt (p.1 i) := funext fun ⟨_, _⟩ ↦ by
      ext _; simp only [addFinset_def, PointConfig.pts_union, PointConfig.pts_insertPt,
        Set.mem_union, Set.mem_insert_iff, Finset.coe_insert, Finset.coe_image,
        Set.image_insert_eq]; tauto
    rw [heq]; exact measurable_insertPt_pair.comp (((measurable_pi_apply i).comp
      measurable_fst).prodMk ih)

private lemma lintegral_tsum_distinctTuples_rectTM (T M : ℝ≥0) (m : ℕ)
    (F : (Fin m → SpaceX) → ℝ≥0∞) (ω : ConfigX) :
    (∑' x : distinctTuples m (ω.pts ∩ rectTM T M), F x.1) =
      ∑' x : distinctTuples m ω.pts,
        (∏ a : Fin m, (rectTM T M).indicator (1 : SpaceX → ℝ≥0∞) (x.1 a)) * F x.1 := by
  let inc : distinctTuples m (ω.pts ∩ rectTM T M) → distinctTuples m ω.pts := fun x ↦
    ⟨x.1, mem_distinctTuples_iff.mpr
      ⟨(mem_distinctTuples_iff.mp x.2).1, fun z hz ↦ ((mem_distinctTuples_iff.mp x.2).2 hz).1⟩⟩
  have hinc_inj : Function.Injective inc :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : distinctTuples m ω.pts → _) h)
  let G : distinctTuples m ω.pts → ℝ≥0∞ :=
    fun x ↦ (∏ a : Fin m, (rectTM T M).indicator (1 : SpaceX → ℝ≥0∞) (x.1 a)) * F x.1
  have hzero : ∀ x ∉ Set.range inc, G x = 0 := fun x hx ↦ by
    have hnot : ¬ ∀ a : Fin m, x.1 a ∈ rectTM T M := fun hall ↦ hx ⟨⟨x.1,
      mem_distinctTuples_iff.mpr ⟨(mem_distinctTuples_iff.mp x.2).1,
        by rintro z ⟨a, rfl⟩; exact ⟨(mem_distinctTuples_iff.mp x.2).2 ⟨a, rfl⟩, hall a⟩⟩⟩,
      Subtype.ext rfl⟩
    push Not at hnot; obtain ⟨a₀, ha₀⟩ := hnot
    exact mul_eq_zero_of_left
      (Finset.prod_eq_zero (Finset.mem_univ a₀) (Set.indicator_of_notMem ha₀ 1)) _
  rw [(hinc_inj.tsum_eq (f := G) fun x hx ↦ by
    by_contra hnot; exact (hx : G x ≠ 0) (hzero x hnot)).symm]
  refine tsum_congr fun x ↦ ?_
  have hprod : (∏ a : Fin m, (rectTM T M).indicator (1 : SpaceX → ℝ≥0∞) (x.1 a)) = 1 :=
    Finset.prod_eq_one fun a _ ↦
      Set.indicator_of_mem ((mem_distinctTuples_iff.mp x.2).2 ⟨a, rfl⟩).2 _
  simp [G, inc, hprod]

private lemma rectMeasureTM_eq_withDensity (T M : ℝ≥0) (m : ℕ) :
    rectMeasureTM T M m = (Measure.pi fun _ : Fin m ↦ lebesgueX).withDensity
      (fun x ↦ ∏ a : Fin m, (rectTM T M).indicator (1 : SpaceX → ℝ≥0∞) (x a)) := by
  have hind : lebesgueX.withDensity ((rectTM T M).indicator (1 : SpaceX → ℝ≥0∞)) =
      lebesgueX.restrict (rectTM T M) := by
    rw [withDensity_indicator (measurableSet_rectTM T M), withDensity_one]
  have hm : Measurable ((rectTM T M).indicator (1 : SpaceX → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_rectTM T M)
  have _ : IsFiniteMeasure (lebesgueX.withDensity ((rectTM T M).indicator 1)) :=
    hind ▸ instIsFiniteMeasureRectRestrict T M
  rw [rectMeasureTM_def, ← funext (fun _ : Fin m ↦ hind),
    TauCeti.pi_withDensity (fun _ : Fin m ↦ lebesgueX) (fun _ ↦ hm)]

private lemma lintegral_mecke_factorialIntTM (T M : ℝ≥0) (m : ℕ)
    {G : (Fin m → SpaceX) × ConfigX → ℝ≥0∞} (hGm : Measurable G) :
    (∫⁻ ω, ∑' x : distinctTuples m (ω.pts ∩ rectTM T M), G (x.1, ω) ∂poissonP) =
      ∫⁻ x, (∫⁻ ω, G (x, addPoints x ω) ∂poissonP) ∂rectMeasureTM T M m := by
  let indRect : (Fin m → SpaceX) → ℝ≥0∞ :=
    fun x ↦ ∏ a : Fin m, (rectTM T M).indicator (1 : SpaceX → ℝ≥0∞) (x a)
  have hind_meas : Measurable indRect := Finset.measurable_prod Finset.univ fun a _ ↦
    (measurable_one.indicator (measurableSet_rectTM T M)).comp (measurable_pi_apply a)
  let H : (Fin m → SpaceX) × ConfigX → ℝ≥0∞ := fun p ↦ indRect p.1 * G p
  have hmecke := lintegral_tsum_distinctTuples_unreduced_poissonConfigMeasure
    (1 : ℝ≥0) lebesgueX m (F := H) ((hind_meas.comp measurable_fst).mul hGm)
  simp only [ENNReal.coe_one, one_pow, one_mul, ← poissonP_def] at hmecke
  rw [lintegral_congr fun ω ↦ lintegral_tsum_distinctTuples_rectTM T M m (fun x ↦ G (x, ω)) ω,
    hmecke]
  simp_rw [show ∀ x : Fin m → SpaceX,
      (∫⁻ ω, H (x, ω.union ⟨Set.range x, IsLocallyFiniteSet.of_finite (Set.finite_range x)⟩)
        ∂poissonP) = indRect x * ∫⁻ ω, G (x, addPoints x ω) ∂poissonP from fun x ↦ by
    dsimp only [H]; simp_rw [← addPoints_def]
    exact lintegral_const_mul _ (hGm.comp (measurable_const.prodMk (measurable_addPoints x)))]
  have hm_int : Measurable fun x : Fin m → SpaceX ↦ ∫⁻ ω, G (x, addPoints x ω) ∂poissonP :=
    (hGm.comp (measurable_fst.prodMk (measurable_addPoints_pair m))).lintegral_prod_right'
      (ν := poissonP)
  rw [rectMeasureTM_eq_withDensity]
  simpa [indRect] using (lintegral_withDensity_eq_lintegral_mul
    (Measure.pi fun _ : Fin m ↦ lebesgueX) hind_meas hm_int).symm

private lemma mecke_factorialIntTM_nonneg (T M : ℝ≥0) (m : ℕ) {G : (Fin m → SpaceX) × ConfigX → ℝ}
    (hGm : Measurable G) (hG0 : ∀ p, 0 ≤ G p)
    (hGint : Integrable (fun p : (Fin m → SpaceX) × ConfigX ↦ G (p.1, addPoints p.1 p.2))
      ((rectMeasureTM T M m).prod poissonP)) :
    Integrable (fun ω ↦ factorialIntTM T M m (fun x ↦ G (x, ω)) ω) poissonP ∧
      (∫ ω, factorialIntTM T M m (fun x ↦ G (x, ω)) ω ∂poissonP) =
        ∫ x, (∫ ω, G (x, addPoints x ω) ∂poissonP) ∂rectMeasureTM T M m := by
  have hm_lhs := measurable_factorialIntTM_param T M m hGm
  have hnn : ∀ ω, 0 ≤ factorialIntTM T M m (fun x ↦ G (x, ω)) ω := fun ω ↦ by
    rw [factorialIntTM_def]; exact tsum_nonneg fun x ↦ hG0 (x.1, ω)
  have hmecke_enn := lintegral_mecke_factorialIntTM T M m
    (G := fun p ↦ ENNReal.ofReal (G p)) (ENNReal.measurable_ofReal.comp hGm)
  have hlhs_enn :
      (∫⁻ ω, ENNReal.ofReal (factorialIntTM T M m (fun x ↦ G (x, ω)) ω) ∂poissonP) =
      ∫⁻ ω, ∑' x : distinctTuples m (ω.pts ∩ rectTM T M), ENNReal.ofReal (G (x.1, ω)) ∂poissonP :=
    lintegral_congr fun ω ↦ by
      classical
      have := (finite_distinctTuples_rectTM T M m ω).to_subtype
      have := Fintype.ofFinite (distinctTuples m (ω.pts ∩ rectTM T M))
      rw [factorialIntTM_def]
      exact ENNReal.ofReal_tsum_of_nonneg (f := fun x : distinctTuples m (ω.pts ∩ rectTM T M) ↦
        G (x.1, ω)) (fun x ↦ hG0 (x.1, ω)) (HasSum.summable (hasSum_fintype _))
  have hprod_enn :
      (∫⁻ x, (∫⁻ ω, ENNReal.ofReal (G (x, addPoints x ω)) ∂poissonP) ∂rectMeasureTM T M m) =
      ∫⁻ p : (Fin m → SpaceX) × ConfigX, ENNReal.ofReal (G (p.1, addPoints p.1 p.2))
        ∂((rectMeasureTM T M m).prod poissonP) :=
    (lintegral_prod _ ((ENNReal.measurable_ofReal.comp
      (hGm.comp (measurable_fst.prodMk (measurable_addPoints_pair m)))).aemeasurable)).symm
  have hrhs_fin :
      (∫⁻ x, (∫⁻ ω, ENNReal.ofReal (G (x, addPoints x ω)) ∂poissonP) ∂rectMeasureTM T M m) < ⊤ := by
    rw [hprod_enn]; simp_rw [← Real.eNorm_eq_ofReal (hG0 _)]; exact hGint.hasFiniteIntegral
  have hint_lhs : Integrable (fun ω ↦ factorialIntTM T M m (fun x ↦ G (x, ω)) ω) poissonP := by
    refine ⟨hm_lhs.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]; simp_rw [Real.eNorm_eq_ofReal (hnn _)]; rw [hlhs_enn, hmecke_enn]
    exact hrhs_fin
  refine ⟨hint_lhs, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn)
    (integral_nonneg fun x ↦ integral_nonneg fun ω ↦ hG0 _)).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint_lhs (Eventually.of_forall hnn), hlhs_enn,
    hmecke_enn, hprod_enn, ← integral_prod _ hGint,
    ofReal_integral_eq_lintegral_ofReal hGint (Eventually.of_forall fun p ↦ hG0 _)]

/-- **Signed multivariate Mecke identity** for `factorialIntTM`: if
`(x, ω) ↦ G (x, addPoints x ω)` is integrable under `(rectMeasureTM T M m).prod poissonP`, then
`ω ↦ factorialIntTM T M m (fun x ↦ G (x, ω)) ω` is `poissonP`-integrable and its expectation
equals `∫ x, (∫ ω, G (x, addPoints x ω) ∂poissonP) ∂rectMeasureTM T M m`. -/
theorem mecke_factorialIntTM (T M : ℝ≥0) (m : ℕ) {G : (Fin m → SpaceX) × ConfigX → ℝ}
    (hGm : Measurable G)
    (hGint : Integrable (fun p : (Fin m → SpaceX) × ConfigX ↦ G (p.1, addPoints p.1 p.2))
      ((rectMeasureTM T M m).prod poissonP)) :
    Integrable (fun ω ↦ factorialIntTM T M m (fun x ↦ G (x, ω)) ω) poissonP ∧
      (∫ ω, factorialIntTM T M m (fun x ↦ G (x, ω)) ω ∂poissonP) =
        ∫ x, (∫ ω, G (x, addPoints x ω) ∂poissonP) ∂rectMeasureTM T M m := by
  have hGn : Integrable (fun p : (Fin m → SpaceX) × ConfigX ↦
      max ((-G) (p.1, addPoints p.1 p.2)) 0) ((rectMeasureTM T M m).prod poissonP) :=
    hGint.neg_part
  obtain ⟨hintPos, heqPos⟩ := mecke_factorialIntTM_nonneg T M m (hGm.max measurable_const)
    (fun _ ↦ le_max_right _ _) hGint.pos_part
  obtain ⟨hintNeg, heqNeg⟩ := mecke_factorialIntTM_nonneg T M m (hGm.neg.max measurable_const)
    (fun _ ↦ le_max_right _ _) hGn
  have heq_lhs : (fun ω ↦ factorialIntTM T M m (fun x ↦ G (x, ω)) ω) = fun ω ↦
      factorialIntTM T M m (fun x ↦ max (G (x, ω)) 0) ω -
        factorialIntTM T M m (fun x ↦ max ((-G) (x, ω)) 0) ω := by
    funext ω; rw [← factorialIntTM_sub]; congr 1; funext x
    exact (max_zero_sub_max_neg_zero_eq_self (G (x, ω))).symm
  refine ⟨heq_lhs ▸ hintPos.sub hintNeg, ?_⟩
  rw [heq_lhs, integral_sub hintPos hintNeg, heqPos, heqNeg, ← integral_prod _ hGint.pos_part,
    ← integral_prod _ hGn, ← integral_sub hGint.pos_part hGn, ← integral_prod _ hGint]
  congr 1; funext ⟨x, ω⟩; exact max_zero_sub_max_neg_zero_eq_self (G (x, addPoints x ω))

private lemma lintegral_sq_le_measure_univ_mul_lintegral_sq {α : Type*} [MeasurableSpace α]
    (ν : Measure α) {f : α → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂ν) ^ 2 ≤ ν Set.univ * ∫⁻ x, f x ^ 2 ∂ν := by
  have hhc : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hhc
    (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable hf.aemeasurable
  simp only [Pi.mul_apply, one_mul, ENNReal.rpow_two, one_pow, lintegral_const] at h
  have hsq := pow_le_pow_left' h 2
  rw [mul_pow] at hsq
  simpa only [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] using hsq

private lemma ennreal_sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ≥0∞) * ∑ i ∈ s, f i ^ 2 := by
  by_cases htop : ∃ i ∈ s, f i = ⊤
  · obtain ⟨i, his, hi⟩ := htop; have hcard : 0 < s.card := Finset.card_pos.mpr ⟨i, his⟩
    have hi2 : f i ^ 2 = ⊤ := by simp [hi]
    have hsum : ∑ j ∈ s, f j ^ 2 = ⊤ :=
      top_unique (hi2 ▸ Finset.single_le_sum (fun j _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ f j ^ 2)) his)
    rw [hsum, ENNReal.mul_top (by positivity)]; exact le_top
  · push Not at htop
    have hcoe : ∀ i ∈ s, ∃ r : ℝ≥0, f i = r := fun i his ↦ ⟨(f i).toNNReal, by simp [htop i his]⟩
    choose r hr using fun i : {i // i ∈ s} ↦ hcoe i.1 i.2
    let φ : ℝ≥0 →+ ℝ≥0∞ :=
      { toFun := (↑), map_zero' := ENNReal.coe_zero, map_add' := ENNReal.coe_add }
    have h1 : (∑ i ∈ s, f i) = ((∑ i ∈ s.attach, r i : ℝ≥0) : ℝ≥0∞) := by
      rw [← Finset.sum_attach s f]; simp_rw [hr]; exact (map_sum φ r s.attach).symm
    have h2 : (∑ i ∈ s, f i ^ 2) = ((∑ i ∈ s.attach, r i ^ 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [← Finset.sum_attach s (fun i ↦ f i ^ 2)]
      simp_rw [hr, ← ENNReal.coe_pow]; exact (map_sum φ (fun i ↦ r i ^ 2) s.attach).symm
    rw [h1, h2, ← ENNReal.coe_pow, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    simpa [s.card_attach] using Finset.sum_mul_sq_le_sq_mul_sq s.attach (fun _ ↦ (1 : ℝ≥0)) r

private lemma ennreal_mul_le_sq_add_sq (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · exact (by gcongr : a * b ≤ b * b).trans (by rw [← sq]; exact le_add_self)
  · exact (by gcongr : a * b ≤ a * a).trans (by rw [← sq]; exact le_self_add)

private lemma ennreal_add_pow_le (a b : ℝ≥0∞) (k : ℕ) : (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  rcases le_total a b with h | h
  · exact (pow_le_pow_left' (by rw [two_mul]; gcongr : a + b ≤ 2 * b) k).trans
      (by rw [mul_pow]; gcongr; exact le_add_self)
  · exact (pow_le_pow_left' (by rw [two_mul]; gcongr : a + b ≤ 2 * a) k).trans
      (by rw [mul_pow]; gcongr; exact le_self_add)

private lemma measurable_canonN_rectTM (T M : ℝ≥0) :
    Measurable fun ω : ConfigX ↦ canonN ω (rectTM T M) :=
  (Measure.measurable_coe (measurableSet_rectTM T M)).comp measurable_canonN

private lemma canonN_rectTM_eq_tsum (T M : ℝ≥0) (ω : ConfigX) :
    canonN ω (rectTM T M) = ∑' _ : distinctTuples 1 (ω.pts ∩ rectTM T M), (1 : ℝ≥0∞) := by
  rw [canonN_def, ω.toMeasure_apply (measurableSet_rectTM T M),
    (ω.finite_inter (isBounded_rectTM T M)).encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
  let e : distinctTuples 1 (ω.pts ∩ rectTM T M) ≃
      (ω.finite_inter (isBounded_rectTM T M)).toFinset :=
    { toFun := fun x ↦ ⟨x.1 0, (ω.finite_inter (isBounded_rectTM T M)).mem_toFinset.mpr
        ((mem_distinctTuples_iff.mp x.2).2 ⟨0, rfl⟩)⟩
      invFun := fun y ↦ ⟨fun _ ↦ y.1, mem_distinctTuples_iff.mpr
        ⟨fun i j _ ↦ Subsingleton.elim i j, fun _ ⟨_, hz⟩ ↦
          hz ▸ (ω.finite_inter (isBounded_rectTM T M)).mem_toFinset.mp y.2⟩⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by rw [Subsingleton.elim i 0])
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [e.tsum_eq (fun _ ↦ (1 : ℝ≥0∞)), tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul, mul_one]

private lemma canonN_addPoints_rectTM_le (T M : ℝ≥0) (m : ℕ) (x : Fin m → SpaceX) (ω : ConfigX) :
    canonN (addPoints x ω) (rectTM T M) ≤ canonN ω (rectTM T M) + m := by
  rw [canonN_def, canonN_def, ω.toMeasure_apply (measurableSet_rectTM T M),
    (addPoints x ω).toMeasure_apply (measurableSet_rectTM T M)]
  have hsub : (addPoints x ω).pts ∩ rectTM T M ⊆ (ω.pts ∩ rectTM T M) ∪ Set.range x := by
    rintro y ⟨hy1, hy2⟩; simp only [addPoints_def, PointConfig.pts_union, Set.mem_union] at hy1
    exact hy1.elim (fun h ↦ Or.inl ⟨h, hy2⟩) Or.inr
  have hrng : (Set.range x).encard ≤ (m : ℕ∞) := by
    rw [show Set.range x = ↑(Finset.univ.image x) by ext z; simp, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (Finset.card_image_le.trans (by simp))
  exact (ENat.toENNReal_mono ((Set.encard_mono hsub).trans
    ((Set.encard_union_le _ _).trans (add_le_add le_rfl hrng)))).trans_eq
    (by simp [ENat.toENNReal_add])

private lemma lintegral_canonN_addPoints_pow_le (T M : ℝ≥0) (m k : ℕ) (x : Fin m → SpaceX) :
    (∫⁻ ω, canonN (addPoints x ω) (rectTM T M) ^ k ∂poissonP) ≤
      2 ^ k * (∫⁻ ω, canonN ω (rectTM T M) ^ k ∂poissonP + (m : ℝ≥0∞) ^ k) := by
  have hm : Measurable fun ω ↦ canonN ω (rectTM T M) ^ k :=
    (measurable_canonN_rectTM T M).pow_const k
  calc ∫⁻ ω, canonN (addPoints x ω) (rectTM T M) ^ k ∂poissonP
      ≤ ∫⁻ ω, (canonN ω (rectTM T M) + m) ^ k ∂poissonP :=
        lintegral_mono fun ω ↦ pow_le_pow_left' (canonN_addPoints_rectTM_le T M m x ω) k
    _ ≤ ∫⁻ ω, 2 ^ k * (canonN ω (rectTM T M) ^ k + (m : ℝ≥0∞) ^ k) ∂poissonP :=
        lintegral_mono fun ω ↦ ennreal_add_pow_le _ m k
    _ = 2 ^ k * (∫⁻ ω, canonN ω (rectTM T M) ^ k ∂poissonP + (m : ℝ≥0∞) ^ k) := by
        rw [lintegral_const_mul (2 ^ k)
          (f := fun ω ↦ canonN ω (rectTM T M) ^ k + (m : ℝ≥0∞) ^ k)
          (hm.add measurable_const), lintegral_add_left hm _]; simp

private lemma lintegral_canonN_rectTM_pow_lt_top (T M : ℝ≥0) :
    ∀ k : ℕ, ∫⁻ ω, canonN ω (rectTM T M) ^ k ∂poissonP < ⊤
  | 0 => by simp
  | k + 1 => by
    have ih := lintegral_canonN_rectTM_pow_lt_top T M k
    have hlhs : (∫⁻ ω, canonN ω (rectTM T M) ^ (k + 1) ∂poissonP) =
        ∫⁻ ω, ∑' _ : distinctTuples 1 (ω.pts ∩ rectTM T M), canonN ω (rectTM T M) ^ k ∂poissonP :=
      lintegral_congr fun ω ↦ by
        rw [pow_succ', canonN_rectTM_eq_tsum T M ω, ← ENNReal.tsum_mul_right]; simp
    have hm : Measurable fun ω ↦ canonN ω (rectTM T M) ^ k :=
      (measurable_canonN_rectTM T M).pow_const k
    rw [hlhs, lintegral_mecke_factorialIntTM T M 1
      (G := fun p : (Fin 1 → SpaceX) × ConfigX ↦ canonN p.2 (rectTM T M) ^ k)
      (hm.comp measurable_snd)]
    calc ∫⁻ x, (∫⁻ ω, canonN (addPoints x ω) (rectTM T M) ^ k ∂poissonP) ∂rectMeasureTM T M 1
        ≤ ∫⁻ _ : Fin 1 → SpaceX, 2 ^ k * (∫⁻ ω, canonN ω (rectTM T M) ^ k ∂poissonP + 1)
            ∂rectMeasureTM T M 1 := lintegral_mono fun x ↦ by
          simpa using lintegral_canonN_addPoints_pow_le T M 1 k x
      _ = 2 ^ k * (∫⁻ ω, canonN ω (rectTM T M) ^ k ∂poissonP + 1) * rectMeasureTM T M 1 Set.univ :=
          lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.mpr ⟨ih, by simp⟩))
          (measure_lt_top _ _)

private lemma lintegral_tsum_distinctTuples_sq_lt_top (T M : ℝ≥0) (m : ℕ)
    {φ : (Fin m → SpaceX) → ℝ≥0∞} (hφm : Measurable φ)
    (hφ2 : ∫⁻ x, φ x ^ 2 ∂rectMeasureTM T M m < ⊤) :
    ∫⁻ ω, (∑' x : distinctTuples m (ω.pts ∩ rectTM T M), φ x.1) ^ 2 ∂poissonP < ⊤ := by
  have hpw (ω : ConfigX) : (∑' x : distinctTuples m (ω.pts ∩ rectTM T M), φ x.1) ^ 2 ≤
      ∑' x : distinctTuples m (ω.pts ∩ rectTM T M), canonN ω (rectTM T M) ^ m * φ x.1 ^ 2 := by
    classical
    have := (finite_distinctTuples_rectTM T M m ω).to_subtype
    have := Fintype.ofFinite (distinctTuples m (ω.pts ∩ rectTM T M))
    have hcard : (Fintype.card (distinctTuples m (ω.pts ∩ rectTM T M)) : ℝ≥0∞) ≤
        canonN ω (rectTM T M) ^ m := by
      let fS : distinctTuples m (ω.pts ∩ rectTM T M) →
          (Fin m → (ω.finite_inter (isBounded_rectTM T M)).toFinset) := fun x i ↦ ⟨x.1 i,
        (ω.finite_inter (isBounded_rectTM T M)).mem_toFinset.mpr
          ((mem_distinctTuples_iff.mp x.2).2 ⟨i, rfl⟩)⟩
      have hle := Fintype.card_le_of_injective fS fun _ _ h ↦
        Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))
      simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hle
      rw [canonN_def, ω.toMeasure_apply (measurableSet_rectTM T M),
        (ω.finite_inter (isBounded_rectTM T M)).encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
      exact_mod_cast hle
    rw [tsum_fintype, tsum_fintype, ← Finset.mul_sum]
    refine le_trans (ennreal_sq_sum_le_card_mul_sum_sq Finset.univ
      (fun (x : distinctTuples m (ω.pts ∩ rectTM T M)) ↦ φ x.1)) ?_
    rw [Finset.card_univ]; gcongr
  have hmecke := lintegral_mecke_factorialIntTM T M m
    (G := fun p : (Fin m → SpaceX) × ConfigX ↦ canonN p.2 (rectTM T M) ^ m * φ p.1 ^ 2)
    ((((measurable_canonN_rectTM T M).pow_const m).comp measurable_snd).mul
      ((hφm.pow_const 2).comp measurable_fst))
  refine lt_of_le_of_lt ((lintegral_mono hpw).trans hmecke.le) ?_
  have hbd (x : Fin m → SpaceX) :
      (∫⁻ ω, canonN (addPoints x ω) (rectTM T M) ^ m * φ x ^ 2 ∂poissonP) ≤
      (2 ^ m * (∫⁻ ω, canonN ω (rectTM T M) ^ m ∂poissonP + (m : ℝ≥0∞) ^ m)) * φ x ^ 2 := by
    have hm_add : Measurable fun ω ↦ canonN (addPoints x ω) (rectTM T M) ^ m :=
      ((measurable_canonN_rectTM T M).comp (measurable_addPoints x)).pow_const m
    rw [lintegral_mul_const (φ x ^ 2) hm_add]
    gcongr; exact lintegral_canonN_addPoints_pow_le T M m m x
  calc ∫⁻ x, (∫⁻ ω, canonN (addPoints x ω) (rectTM T M) ^ m * φ x ^ 2 ∂poissonP)
        ∂rectMeasureTM T M m
      ≤ ∫⁻ x, (2 ^ m * (∫⁻ ω, canonN ω (rectTM T M) ^ m ∂poissonP + (m : ℝ≥0∞) ^ m)) * φ x ^ 2
          ∂rectMeasureTM T M m := lintegral_mono hbd
    _ = (2 ^ m * (∫⁻ ω, canonN ω (rectTM T M) ^ m ∂poissonP + (m : ℝ≥0∞) ^ m)) *
          ∫⁻ x, φ x ^ 2 ∂rectMeasureTM T M m := lintegral_const_mul _ (hφm.pow_const 2)
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp)
        (ENNReal.add_lt_top.mpr ⟨lintegral_canonN_rectTM_pow_lt_top T M m, by simp⟩)) hφ2

private lemma lintegral_enorm_sq_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Measurable f) (hf2 : MemLp f 2 μ) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ⊤ := by
  simpa [HasFiniteIntegral, eNorm_pow] using
    ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf2).hasFiniteIntegral

private lemma lintegral_mergeTuple_sq_lt_top (T M : ℝ≥0) {j : ℕ} (J : Finset (Fin j))
    {g : (Fin j → SpaceX) → ℝ} (hg : Measurable g) (hg2 : MemLp g 2 (rectMeasureTM T M j)) :
    ∫⁻ u, (∫⁻ v, ‖g (mergeTuple J u v)‖ₑ ∂rectMeasureTM T M (j - J.card)) ^ 2
      ∂rectMeasureTM T M J.card < ⊤ := by
  have hmerge := measurable_mergeTuple J
  have hm : Measurable fun p : (Fin J.card → SpaceX) × (Fin (j - J.card) → SpaceX) ↦
      ‖g (mergeTuple J p.1 p.2)‖ₑ ^ 2 := (hg.comp hmerge).eNorm.pow_const 2
  have hmp_comp := (mergeTuple_measurePreserving T M J).lintegral_comp (hg.eNorm.pow_const 2)
  simp_rw [mergeMeasurableEquiv_apply] at hmp_comp
  calc ∫⁻ u, (∫⁻ v, ‖g (mergeTuple J u v)‖ₑ ∂rectMeasureTM T M (j - J.card)) ^ 2
        ∂rectMeasureTM T M J.card
      ≤ ∫⁻ u, (rectMeasureTM T M (j - J.card) Set.univ *
          ∫⁻ v, ‖g (mergeTuple J u v)‖ₑ ^ 2 ∂rectMeasureTM T M (j - J.card))
          ∂rectMeasureTM T M J.card :=
        lintegral_mono fun u ↦ lintegral_sq_le_measure_univ_mul_lintegral_sq _
          ((hg.comp (hmerge.comp (measurable_const.prodMk measurable_id))).eNorm)
    _ = rectMeasureTM T M (j - J.card) Set.univ * ∫⁻ w, ‖g w‖ₑ ^ 2 ∂rectMeasureTM T M j := by
        rw [lintegral_const_mul _ hm.lintegral_prod_right', ← lintegral_prod _ hm.aemeasurable,
          hmp_comp]
    _ < ⊤ := ENNReal.mul_lt_top (measure_lt_top _ _) (lintegral_enorm_sq_lt_top hg hg2)

private lemma memLp_mergeTuple_integral (T M : ℝ≥0) {j : ℕ} (J : Finset (Fin j))
    {g : (Fin j → SpaceX) → ℝ} (hg : Measurable g) (hg2 : MemLp g 2 (rectMeasureTM T M j)) :
    Measurable (fun x : Fin J.card → SpaceX ↦
        ∫ y, g (mergeTuple J x y) ∂rectMeasureTM T M (j - J.card)) ∧
      MemLp (fun x : Fin J.card → SpaceX ↦
        ∫ y, g (mergeTuple J x y) ∂rectMeasureTM T M (j - J.card)) 2
        (rectMeasureTM T M J.card) := by
  let φJ : (Fin J.card → SpaceX) → ℝ :=
    fun x ↦ ∫ y, g (mergeTuple J x y) ∂rectMeasureTM T M (j - J.card)
  have hφJm : Measurable φJ :=
    (hg.comp (measurable_mergeTuple J)).stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨hφJm, (memLp_two_iff_integrable_sq hφJm.aestronglyMeasurable).mpr
    ⟨(hφJm.pow_const 2).aestronglyMeasurable, ?_⟩⟩
  rw [HasFiniteIntegral]
  calc ∫⁻ x, ‖φJ x ^ 2‖ₑ ∂rectMeasureTM T M J.card
      = ∫⁻ x, ‖φJ x‖ₑ ^ 2 ∂rectMeasureTM T M J.card := lintegral_congr fun x ↦ eNorm_pow (φJ x) 2
    _ ≤ ∫⁻ x, (∫⁻ y, ‖g (mergeTuple J x y)‖ₑ ∂rectMeasureTM T M (j - J.card)) ^ 2
          ∂rectMeasureTM T M J.card :=
        lintegral_mono fun x ↦ pow_le_pow_left' (eNorm_integral_le_lintegral_eNorm _) 2
    _ < ⊤ := lintegral_mergeTuple_sq_lt_top T M J hg hg2

/-- **$L^2$-integrability of factorial multiple integrals**: if `φ` is in
$L^2(([0,T]\times[0,M])^m)$, then `factorialIntTM T M m φ` is in $L^2(\mathbb{P})$. -/
theorem memLp_factorialIntTM_two (T M : ℝ≥0) (m : ℕ) {φ : (Fin m → SpaceX) → ℝ}
    (hφm : Measurable φ) (hφ2 : MemLp φ 2 (rectMeasureTM T M m)) :
    MemLp (factorialIntTM T M m φ) 2 poissonP := by
  rw [memLp_two_iff_integrable_sq (measurable_factorialIntTM T M m hφm).aestronglyMeasurable]
  refine ⟨((measurable_factorialIntTM T M m hφm).pow_const 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) (lintegral_tsum_distinctTuples_sq_lt_top
    T M m hφm.eNorm (lintegral_enorm_sq_lt_top hφm hφ2))
  classical
  have := (finite_distinctTuples_rectTM T M m ω).to_subtype
  have := Fintype.ofFinite (distinctTuples m (ω.pts ∩ rectTM T M))
  rw [eNorm_pow]; refine pow_le_pow_left' ?_ 2
  rw [factorialIntTM_def, tsum_fintype, tsum_fintype, Real.eNorm_eq_ofReal_abs]
  simp_rw [Real.eNorm_eq_ofReal_abs]
  exact (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans_eq
    (ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _))

/-- **$L^2$-integrability of Wiener–Itô multiple integrals**: if `g` is in
$L^2(([0,T]\times[0,M])^j)$, then `wienerItoIntTM T M j g` is in $L^2(\mathbb{P})$. -/
theorem memLp_wienerItoIntTM_two (T M : ℝ≥0) (j : ℕ) {g : (Fin j → SpaceX) → ℝ}
    (hg : Measurable g) (hg2 : MemLp g 2 (rectMeasureTM T M j)) :
    MemLp (wienerItoIntTM T M j g) 2 poissonP := by
  rw [show wienerItoIntTM T M j g = fun ω ↦ ∑ J : Finset (Fin j), (-1 : ℝ) ^ (j - J.card) *
      factorialIntTM T M J.card
        (fun x ↦ ∫ y, g (mergeTuple J x y) ∂rectMeasureTM T M (j - J.card)) ω from
      funext (wienerItoIntTM_def T M j g)]
  refine memLp_finsetSum Finset.univ fun J _ ↦ ?_
  obtain ⟨hφJm, hφJ2⟩ := memLp_mergeTuple_integral T M J hg hg2
  exact (memLp_factorialIntTM_two T M J.card hφJm hφJ2).const_mul _

private lemma integrable_mergeTuple_comp (T M : ℝ≥0) {j : ℕ} (J : Finset (Fin j))
    {g : (Fin j → SpaceX) → ℝ} (hg1 : Integrable g (rectMeasureTM T M j)) :
    Integrable (fun p : (Fin J.card → SpaceX) × (Fin (j - J.card) → SpaceX) ↦
      g (mergeTuple J p.1 p.2))
      ((rectMeasureTM T M J.card).prod (rectMeasureTM T M (j - J.card))) :=
  ((mergeTuple_measurePreserving T M J).integrable_comp_of_integrable hg1).congr
    (Eventually.of_forall fun p ↦ by simp [mergeMeasurableEquiv_apply])

/-- Additivity of `wienerItoIntTM T M j` on $L^1(([0,T]\times[0,M])^j)$ kernels $\mathbb{P}$-a.e. -/
theorem wienerItoIntTM_add_ae (T M : ℝ≥0) (j : ℕ) {f g : (Fin j → SpaceX) → ℝ}
    (hf1 : Integrable f (rectMeasureTM T M j)) (hg1 : Integrable g (rectMeasureTM T M j)) :
    ∀ᵐ ω ∂poissonP,
      wienerItoIntTM T M j (fun x ↦ f x + g x) ω =
        wienerItoIntTM T M j f ω + wienerItoIntTM T M j g ω := by
  have hJ_ae (J : Finset (Fin j)) : ∀ᵐ ω ∂poissonP,
      factorialIntTM T M J.card
        (fun x ↦ ∫ y, (f (mergeTuple J x y) + g (mergeTuple J x y))
          ∂rectMeasureTM T M (j - J.card)) ω =
      factorialIntTM T M J.card
        (fun x ↦ ∫ y, f (mergeTuple J x y) ∂rectMeasureTM T M (j - J.card)) ω +
      factorialIntTM T M J.card
        (fun x ↦ ∫ y, g (mergeTuple J x y) ∂rectMeasureTM T M (j - J.card)) ω := by
    have hbad_null : rectMeasureTM T M J.card {x : Fin J.card → SpaceX |
        ¬ (Integrable (fun y ↦ f (mergeTuple J x y)) (rectMeasureTM T M (j - J.card)) ∧
           Integrable (fun y ↦ g (mergeTuple J x y)) (rectMeasureTM T M (j - J.card)))} = 0 := by
      rw [← ae_iff]
      exact (integrable_mergeTuple_comp T M J hf1).prod_right_ae.and
        (integrable_mergeTuple_comp T M J hg1).prod_right_ae
    let bad : Set (Fin J.card → SpaceX) := toMeasurable (rectMeasureTM T M J.card)
      {x | ¬ (Integrable (fun y ↦ f (mergeTuple J x y)) (rectMeasureTM T M (j - J.card)) ∧
              Integrable (fun y ↦ g (mergeTuple J x y)) (rectMeasureTM T M (j - J.card)))}
    have hbad_m : MeasurableSet bad := measurableSet_toMeasurable _ _
    have hbad_zero : rectMeasureTM T M J.card bad = 0 := by
      dsimp only [bad]; rw [measure_toMeasurable, hbad_null]
    have hmecke := lintegral_mecke_factorialIntTM T M J.card
      (G := fun p : (Fin J.card → SpaceX) × ConfigX ↦ bad.indicator 1 p.1)
      ((measurable_one.indicator hbad_m).comp measurable_fst)
    have hlhs_zero :
        (∫⁻ ω, ∑' x : distinctTuples J.card (ω.pts ∩ rectTM T M), bad.indicator 1 x.1 ∂poissonP) =
          0 := by
      rw [hmecke]
      simp_rw [show ∀ x : Fin J.card → SpaceX,
          (∫⁻ _ : ConfigX, bad.indicator (1 : (Fin J.card → SpaceX) → ℝ≥0∞) x ∂poissonP) =
            bad.indicator 1 x from fun _ ↦ by simp]
      simp [lintegral_indicator hbad_m, hbad_zero]
    filter_upwards [(lintegral_eq_zero_iff (measurable_factorialIntTM_enn T M J.card
      ((measurable_one.indicator hbad_m).comp measurable_fst))).mp hlhs_zero] with ω hω
    rw [← factorialIntTM_add, factorialIntTM_def, factorialIntTM_def]
    refine tsum_congr fun u ↦ ?_
    have hu_not_bad : u.1 ∉ bad := fun hmem ↦ by
      have hle : bad.indicator (1 : (Fin J.card → SpaceX) → ℝ≥0∞) u.1 ≤
          ∑' x : distinctTuples J.card (ω.pts ∩ rectTM T M), bad.indicator 1 x.1 :=
        le_tsum (fun x : distinctTuples J.card (ω.pts ∩ rectTM T M) ↦
          bad.indicator (1 : (Fin J.card → SpaceX) → ℝ≥0∞) x.1) u
      dsimp only [Function.comp_apply, Pi.zero_apply] at hω
      rw [Set.indicator_of_mem hmem, Pi.one_apply, hω] at hle
      exact zero_lt_one.not_ge hle
    have hu_int : Integrable (fun y ↦ f (mergeTuple J u.1 y)) (rectMeasureTM T M (j - J.card)) ∧
        Integrable (fun y ↦ g (mergeTuple J u.1 y)) (rectMeasureTM T M (j - J.card)) := by
      by_contra hnot; exact hu_not_bad (subset_toMeasurable _ _ hnot)
    exact integral_add hu_int.1 hu_int.2
  have hall : ∀ᵐ ω ∂poissonP, ∀ J : Finset (Fin j),
      factorialIntTM T M J.card
        (fun x ↦ ∫ y, (f (mergeTuple J x y) + g (mergeTuple J x y))
          ∂rectMeasureTM T M (j - J.card)) ω =
      factorialIntTM T M J.card
        (fun x ↦ ∫ y, f (mergeTuple J x y) ∂rectMeasureTM T M (j - J.card)) ω +
      factorialIntTM T M J.card
        (fun x ↦ ∫ y, g (mergeTuple J x y) ∂rectMeasureTM T M (j - J.card)) ω :=
    ae_all_iff.mpr hJ_ae
  filter_upwards [hall] with ω hω
  simp only [wienerItoIntTM_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ ↦ by rw [hω J]; ring

/-- Subtraction of `wienerItoIntTM T M j` on $L^1(([0,T]\times[0,M])^j)$ kernels
$\mathbb{P}$-a.e. -/
theorem wienerItoIntTM_sub_ae (T M : ℝ≥0) (j : ℕ) {f g : (Fin j → SpaceX) → ℝ}
    (hf1 : Integrable f (rectMeasureTM T M j)) (hg1 : Integrable g (rectMeasureTM T M j)) :
    ∀ᵐ ω ∂poissonP,
      wienerItoIntTM T M j (fun x ↦ f x - g x) ω =
        wienerItoIntTM T M j f ω - wienerItoIntTM T M j g ω := by
  filter_upwards [wienerItoIntTM_add_ae T M j hf1 hg1.neg] with ω hω
  rw [show (fun x ↦ f x - g x) = fun x ↦ f x + (-g) x from funext fun _ ↦ sub_eq_add_neg _ _,
    hω, show (-g : (Fin j → SpaceX) → ℝ) = fun x ↦ (-1 : ℝ) * g x from funext fun _ ↦ by simp,
    wienerItoIntTM_const_mul]
  ring

private lemma integrable_mergeTuple_term (T M : ℝ≥0) {j : ℕ} (J : Finset (Fin j))
    {g : (Fin j → SpaceX) → ℝ} (hg : Measurable g) (hg1 : Integrable g (rectMeasureTM T M j)) :
    Integrable (fun ω ↦ (-1 : ℝ) ^ (j - J.card) * factorialIntTM T M J.card
        (fun x ↦ ∫ y, g (mergeTuple J x y) ∂rectMeasureTM T M (j - J.card)) ω) poissonP ∧
      (∫ ω, (-1 : ℝ) ^ (j - J.card) * factorialIntTM T M J.card
        (fun x ↦ ∫ y, g (mergeTuple J x y) ∂rectMeasureTM T M (j - J.card)) ω ∂poissonP) =
      (-1 : ℝ) ^ (j - J.card) * ∫ w, g w ∂rectMeasureTM T M j := by
  let φJ : (Fin J.card → SpaceX) → ℝ :=
    fun x ↦ ∫ y, g (mergeTuple J x y) ∂rectMeasureTM T M (j - J.card)
  have hφJm : Measurable φJ :=
    (hg.comp (measurable_mergeTuple J)).stronglyMeasurable.integral_prod_right'.measurable
  have hcomp := integrable_mergeTuple_comp T M J hg1
  have hmecke := mecke_factorialIntTM T M J.card (G := fun p ↦ φJ p.1)
    (hφJm.comp measurable_fst)
    (measurePreserving_fst.integrable_comp_of_integrable hcomp.integral_prod_left)
  refine ⟨hmecke.1.const_mul _, ?_⟩; rw [integral_const_mul, hmecke.2]
  have hprob : (fun x : Fin J.card → SpaceX ↦ ∫ _ : ConfigX, φJ x ∂poissonP) = φJ :=
    funext fun _ ↦ by simp [integral_const]
  have hmp_eq := (mergeTuple_measurePreserving T M J).integral_comp' g
  simp_rw [mergeMeasurableEquiv_apply] at hmp_eq
  rw [hprob, ← integral_prod _ hcomp, hmp_eq]

/-- Integrability of `wienerItoIntTM T M j g` when `g` is integrable on `(rectTM T M)^j`. -/
theorem integrable_wienerItoIntTM (T M : ℝ≥0) (j : ℕ) {g : (Fin j → SpaceX) → ℝ}
    (hg : Measurable g) (hg1 : Integrable g (rectMeasureTM T M j)) :
    Integrable (wienerItoIntTM T M j g) poissonP := by
  rw [show wienerItoIntTM T M j g = fun ω ↦ ∑ J : Finset (Fin j), (-1 : ℝ) ^ (j - J.card) *
      factorialIntTM T M J.card
        (fun x ↦ ∫ y, g (mergeTuple J x y) ∂rectMeasureTM T M (j - J.card)) ω from
      funext (wienerItoIntTM_def T M j g)]
  exact integrable_finsetSum Finset.univ fun J _ ↦ (integrable_mergeTuple_term T M J hg hg1).1

/-- **Zero mean of multiple Wiener–Itô integrals**: for `j ≥ 1` and `g ∈ L¹((rectTM T M)^j)`,
$\mathbb{E}[I_j^{T,M}(g)] = 0$. -/
theorem integral_wienerItoIntTM_eq_zero (T M : ℝ≥0) {j : ℕ} (hj : 1 ≤ j)
    {g : (Fin j → SpaceX) → ℝ} (hg : Measurable g) (hg1 : Integrable g (rectMeasureTM T M j)) :
    (∫ ω, wienerItoIntTM T M j g ω ∂poissonP) = 0 := by
  rw [show wienerItoIntTM T M j g = fun ω ↦ ∑ J : Finset (Fin j), (-1 : ℝ) ^ (j - J.card) *
      factorialIntTM T M J.card
        (fun x ↦ ∫ y, g (mergeTuple J x y) ∂rectMeasureTM T M (j - J.card)) ω from
      funext (wienerItoIntTM_def T M j g),
    integral_finsetSum Finset.univ (fun J _ ↦ (integrable_mergeTuple_term T M J hg hg1).1)]
  simp_rw [(integrable_mergeTuple_term T M _ hg hg1).2, ← Finset.sum_mul]
  have hsum_zero : (∑ J : Finset (Fin j), (-1 : ℝ) ^ (j - J.card)) = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (j + 1))
      (fun J _ ↦ mem_range_card_succ J)]
    have hgrp : ∀ m ∈ Finset.range (j + 1),
        (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin j) ↦ J.card = m),
          (-1 : ℝ) ^ (j - J.card)) =
        (1 : ℝ) ^ m * (-1 : ℝ) ^ (j - m) * (Nat.choose j m : ℝ) := fun m _ ↦ by
      rw [Finset.sum_congr rfl fun J hJ ↦ by rw [(Finset.mem_filter.mp hJ).2], Finset.sum_const,
        show (Finset.univ.filter (fun J : Finset (Fin j) ↦ J.card = m)).card = Nat.choose j m by
          simp, nsmul_eq_mul, one_pow, one_mul, mul_comm]
    rw [Finset.sum_congr rfl hgrp, ← add_pow (1 : ℝ) (-1 : ℝ) j]; simp [show j ≠ 0 by omega]
  rw [hsum_zero, zero_mul]

/-- Integrability of `ω ↦ F ω * wienerItoIntTM T M j g ω` for $F \in L^2(\mathbb{P})$ and
$g \in L^2(([0,T]\times[0,M])^j)$. -/
theorem integrable_mul_wienerItoIntTM (T M : ℝ≥0) (j : ℕ) {g : (Fin j → SpaceX) → ℝ}
    (hg : Measurable g) (hg2 : MemLp g 2 (rectMeasureTM T M j)) {F : ConfigX → ℝ}
    (hF2 : MemLp F 2 poissonP) :
    Integrable (fun ω ↦ F ω * wienerItoIntTM T M j g ω) poissonP :=
  hF2.integrable_mul (memLp_wienerItoIntTM_two T M j hg hg2)

private lemma lintegral_mul_addPoints_lt_top (T M : ℝ≥0) (j : ℕ) (J : Finset (Fin j))
    {g : (Fin j → SpaceX) → ℝ} (hg : Measurable g) (hg2 : MemLp g 2 (rectMeasureTM T M j))
    {F : ConfigX → ℝ} (hF : Measurable F) (hF2 : MemLp F 2 poissonP) :
    (∫⁻ p : (Fin J.card → SpaceX) × ConfigX,
      (∫⁻ v, ‖g (mergeTuple J p.1 v)‖ₑ ∂rectMeasureTM T M (j - J.card)) *
        ‖F (addPoints p.1 p.2)‖ₑ ∂((rectMeasureTM T M J.card).prod poissonP)) < ⊤ := by
  let φJ_enn : (Fin J.card → SpaceX) → ℝ≥0∞ :=
    fun u ↦ ∫⁻ v, ‖g (mergeTuple J u v)‖ₑ ∂rectMeasureTM T M (j - J.card)
  have hφJ_meas : Measurable φJ_enn :=
    ((hg.comp (measurable_mergeTuple J)).eNorm).lintegral_prod_right'
  have htsum2 := lintegral_tsum_distinctTuples_sq_lt_top T M J.card hφJ_meas
    (lintegral_mergeTuple_sq_lt_top T M J hg hg2)
  have hm1 := measurable_factorialIntTM_enn T M J.card (hφJ_meas.comp measurable_fst)
  have hmecke := lintegral_mecke_factorialIntTM T M J.card
    (G := fun p : (Fin J.card → SpaceX) × ConfigX ↦ φJ_enn p.1 * ‖F p.2‖ₑ)
    ((hφJ_meas.comp measurable_fst).mul (hF.eNorm.comp measurable_snd))
  have hlhs_mecke :
      (∫⁻ ω, ∑' u : distinctTuples J.card (ω.pts ∩ rectTM T M), φJ_enn u.1 * ‖F ω‖ₑ ∂poissonP) =
      ∫⁻ ω, (∑' u : distinctTuples J.card (ω.pts ∩ rectTM T M), φJ_enn u.1) * ‖F ω‖ₑ ∂poissonP :=
    lintegral_congr fun ω ↦ ENNReal.tsum_mul_right
  change (∫⁻ p : (Fin J.card → SpaceX) × ConfigX,
    φJ_enn p.1 * ‖F (addPoints p.1 p.2)‖ₑ ∂((rectMeasureTM T M J.card).prod poissonP)) < ⊤
  rw [lintegral_prod (fun p : (Fin J.card → SpaceX) × ConfigX ↦
      φJ_enn p.1 * ‖F (addPoints p.1 p.2)‖ₑ) (((hφJ_meas.comp measurable_fst).mul
        (hF.eNorm.comp (measurable_addPoints_pair J.card))).aemeasurable), ← hmecke, hlhs_mecke]
  calc ∫⁻ ω, (∑' u : distinctTuples J.card (ω.pts ∩ rectTM T M), φJ_enn u.1) * ‖F ω‖ₑ ∂poissonP
      ≤ ∫⁻ ω, ((∑' u : distinctTuples J.card (ω.pts ∩ rectTM T M), φJ_enn u.1) ^ 2 +
          ‖F ω‖ₑ ^ 2) ∂poissonP := lintegral_mono fun ω ↦ ennreal_mul_le_sq_add_sq _ _
    _ = (∫⁻ ω, (∑' u : distinctTuples J.card (ω.pts ∩ rectTM T M), φJ_enn u.1) ^ 2 ∂poissonP) +
          ∫⁻ ω, ‖F ω‖ₑ ^ 2 ∂poissonP := lintegral_add_left (hm1.pow_const 2) _
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨htsum2, lintegral_enorm_sq_lt_top hF hF2⟩

private lemma integrable_mul_addFinset_and_eq (T M : ℝ≥0) (j : ℕ) (J : Finset (Fin j))
    {g : (Fin j → SpaceX) → ℝ} (hg : Measurable g) (hg2 : MemLp g 2 (rectMeasureTM T M j))
    {F : ConfigX → ℝ} (hF : Measurable F) (hF2 : MemLp F 2 poissonP) :
    Integrable (fun p : (Fin j → SpaceX) × ConfigX ↦ g p.1 * F (addFinset p.1 J p.2))
        ((rectMeasureTM T M j).prod poissonP) ∧
      (∫ p : (Fin j → SpaceX) × ConfigX, g p.1 * F (addFinset p.1 J p.2)
          ∂((rectMeasureTM T M j).prod poissonP)) =
        ∫ ω, F ω * factorialIntTM T M J.card
          (fun u ↦ ∫ v, g (mergeTuple J u v) ∂rectMeasureTM T M (j - J.card)) ω ∂poissonP := by
  have hm : Measurable fun p : (Fin j → SpaceX) × ConfigX ↦ g p.1 * F (addFinset p.1 J p.2) :=
    (hg.comp measurable_fst).mul (hF.comp (measurable_addFinset_pair J))
  let eJA : (Fin J.card → SpaceX) × ((Fin (j - J.card) → SpaceX) × ConfigX) ≃ᵐ
      (Fin j → SpaceX) × ConfigX :=
    MeasurableEquiv.prodAssoc.symm.trans
      ((mergeMeasurableEquiv J).prodCongr (MeasurableEquiv.refl ConfigX))
  have hmpJA : MeasurePreserving eJA
      ((rectMeasureTM T M J.card).prod ((rectMeasureTM T M (j - J.card)).prod poissonP))
      ((rectMeasureTM T M j).prod poissonP) :=
    ((mergeTuple_measurePreserving T M J).prod (MeasurePreserving.id _)).comp
      (measurePreserving_prodAssoc _ _ _).symm
  have heJA_eq (q : (Fin J.card → SpaceX) × ((Fin (j - J.card) → SpaceX) × ConfigX)) :
      (fun p : (Fin j → SpaceX) × ConfigX ↦ g p.1 * F (addFinset p.1 J p.2)) (eJA q) =
      g (mergeTuple J q.1 q.2.1) * F (addPoints q.1 q.2.2) := by
    change g (mergeMeasurableEquiv J (q.1, q.2.1)) *
      F (addFinset (mergeMeasurableEquiv J (q.1, q.2.1)) J q.2.2) = _
    rw [mergeMeasurableEquiv_apply, addPoints_mergeTuple_left]
  have hmerge := measurable_mergeTuple J
  have hm2_enn :
      Measurable fun q : (Fin J.card → SpaceX) × ((Fin (j - J.card) → SpaceX) × ConfigX) ↦
        ‖g (mergeTuple J q.1 q.2.1)‖ₑ * ‖F (addPoints q.1 q.2.2)‖ₑ :=
    ((hg.comp (hmerge.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).eNorm).mul
      ((hF.comp ((measurable_addPoints_pair J.card).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).eNorm)
  have hinner (u : Fin J.card → SpaceX) :
      (∫⁻ r : (Fin (j - J.card) → SpaceX) × ConfigX,
        ‖g (mergeTuple J u r.1)‖ₑ * ‖F (addPoints u r.2)‖ₑ
        ∂((rectMeasureTM T M (j - J.card)).prod poissonP)) =
      ∫⁻ ω, (∫⁻ v, ‖g (mergeTuple J u v)‖ₑ ∂rectMeasureTM T M (j - J.card)) *
        ‖F (addPoints u ω)‖ₑ ∂poissonP := by
    rw [lintegral_prod_symm
      (fun r : (Fin (j - J.card) → SpaceX) × ConfigX ↦
        ‖g (mergeTuple J u r.1)‖ₑ * ‖F (addPoints u r.2)‖ₑ)
      (hm2_enn.comp (measurable_const.prodMk measurable_id)).aemeasurable]
    refine lintegral_congr fun ω ↦ ?_; dsimp only
    exact lintegral_mul_const _
      (hg.comp (hmerge.comp (measurable_const.prodMk measurable_id))).eNorm
  have hmeas_φ : Measurable fun q : (Fin J.card → SpaceX) × ConfigX ↦
      (∫⁻ v, ‖g (mergeTuple J q.1 v)‖ₑ ∂rectMeasureTM T M (j - J.card)) *
        ‖F (addPoints q.1 q.2)‖ₑ :=
    ((((hg.comp hmerge).eNorm).lintegral_prod_right' (ν := rectMeasureTM T M (j - J.card))).comp
      measurable_fst).mul (hF.comp (measurable_addPoints_pair J.card)).eNorm
  have hint_J : Integrable (fun p : (Fin j → SpaceX) × ConfigX ↦ g p.1 * F (addFinset p.1 J p.2))
      ((rectMeasureTM T M j).prod poissonP) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, ← hmpJA.lintegral_comp hm.eNorm]
    simp_rw [heJA_eq, eNorm_mul]
    rw [lintegral_prod _ hm2_enn.aemeasurable]; simp_rw [hinner]
    rw [← lintegral_prod _ hmeas_φ.aemeasurable]
    exact lintegral_mul_addPoints_lt_top T M j J hg hg2 hF hF2
  refine ⟨hint_J, ?_⟩
  let φJ : (Fin J.card → SpaceX) → ℝ :=
    fun u ↦ ∫ v, g (mergeTuple J u v) ∂rectMeasureTM T M (j - J.card)
  obtain ⟨hφJm, _⟩ := memLp_mergeTuple_integral T M J hg hg2
  have hint_assoc : Integrable
      (fun q : (Fin J.card → SpaceX) × ((Fin (j - J.card) → SpaceX) × ConfigX) ↦
        g (mergeTuple J q.1 q.2.1) * F (addPoints q.1 q.2.2))
      ((rectMeasureTM T M J.card).prod ((rectMeasureTM T M (j - J.card)).prod poissonP)) := by
    convert hmpJA.integrable_comp_of_integrable hint_J using 1; funext q; exact (heJA_eq q).symm
  rw [← hmpJA.integral_comp' (fun p : (Fin j → SpaceX) × ConfigX ↦ g p.1 * F (addFinset p.1 J p.2)),
    integral_congr_ae (Eventually.of_forall heJA_eq), integral_prod _ hint_assoc]
  simp_rw [show ∀ u : Fin J.card → SpaceX,
      (∫ r : (Fin (j - J.card) → SpaceX) × ConfigX, g (mergeTuple J u r.1) * F (addPoints u r.2)
        ∂((rectMeasureTM T M (j - J.card)).prod poissonP)) =
      ∫ ω, φJ u * F (addPoints u ω) ∂poissonP from fun u ↦ by
    rw [integral_prod_mul (f := fun v ↦ g (mergeTuple J u v)) (g := fun ω ↦ F (addPoints u ω)),
      integral_const_mul]]
  have hint_G : Integrable (fun p : (Fin J.card → SpaceX) × ConfigX ↦
      φJ p.1 * F (addPoints p.1 p.2)) ((rectMeasureTM T M J.card).prod poissonP) := by
    refine ⟨((hφJm.comp measurable_fst).mul
      (hF.comp (measurable_addPoints_pair J.card))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun ⟨u, ω⟩ ↦ ?_)
      (lintegral_mul_addPoints_lt_top T M j J hg hg2 hF hF2)
    rw [eNorm_mul]
    have _ := eNorm_integral_le_lintegral_eNorm (μ := rectMeasureTM T M (j - J.card))
      (fun v ↦ g (mergeTuple J u v))
    gcongr
  have hmecke := mecke_factorialIntTM T M J.card
    (G := fun p : (Fin J.card → SpaceX) × ConfigX ↦ φJ p.1 * F p.2)
    ((hφJm.comp measurable_fst).mul (hF.comp measurable_snd)) hint_G
  rw [← hmecke.2]; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_); dsimp only
  rw [show (fun u : Fin J.card → SpaceX ↦ φJ (u, ω).1 * F (u, ω).2) = fun u ↦ F ω * φJ u from
      funext fun _ ↦ mul_comm _ _, factorialIntTM_const_mul]

/-- Joint integrability of `(x, ω) ↦ g x * iterDiff x F ω` under
`(rectMeasureTM T M j).prod poissonP` for $g \in L^2(([0,T]\times[0,M])^j)$ and
$F \in L^2(\mathbb{P})$. -/
theorem integrable_mul_iterDiff (T M : ℝ≥0) (j : ℕ) {g : (Fin j → SpaceX) → ℝ}
    (hg : Measurable g) (hg2 : MemLp g 2 (rectMeasureTM T M j)) {F : ConfigX → ℝ}
    (hF : Measurable F) (hF2 : MemLp F 2 poissonP) :
    Integrable (fun p : (Fin j → SpaceX) × ConfigX ↦ g p.1 * iterDiff p.1 F p.2)
      ((rectMeasureTM T M j).prod poissonP) := by
  have heq : (fun p : (Fin j → SpaceX) × ConfigX ↦ g p.1 * iterDiff p.1 F p.2) = fun p ↦
      ∑ J : Finset (Fin j), (-1 : ℝ) ^ (j - J.card) * (g p.1 * F (addFinset p.1 J p.2)) := by
    funext ⟨x, ω⟩; rw [iterDiff_eq_sum_powerset, Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ ↦ by ring
  rw [heq]; exact integrable_finsetSum Finset.univ fun J _ ↦
    (integrable_mul_addFinset_and_eq T M j J hg hg2 hF hF2).1.const_mul _

/-- **Generalized Malliavin integration-by-parts formula on $[0, T] \times [0, M]$**:
for $F \in L^2(\mathbb{P})$ and $g \in L^2(([0,T]\times[0,M])^j)$,
$$\mathbb{E}\left[\int_{([0,T]\times[0,M])^j} g(x)\, D^j_x F\, dx\right] =
\mathbb{E}\left[F\, I_j^{T,M}(g)\right].$$ -/
theorem generalized_malliavin_ibp_TM (T M : ℝ≥0) (j : ℕ) {g : (Fin j → SpaceX) → ℝ}
    (hg : Measurable g) (hg2 : MemLp g 2 (rectMeasureTM T M j)) {F : ConfigX → ℝ}
    (hF : Measurable F) (hF2 : MemLp F 2 poissonP) :
    (∫ ω, (∫ x, g x * iterDiff x F ω ∂rectMeasureTM T M j) ∂poissonP) =
      ∫ ω, F ω * wienerItoIntTM T M j g ω ∂poissonP := by
  rw [← integral_prod_symm _ (integrable_mul_iterDiff T M j hg hg2 hF hF2),
    show (fun p : (Fin j → SpaceX) × ConfigX ↦ g p.1 * iterDiff p.1 F p.2) = fun p ↦
      ∑ J : Finset (Fin j), (-1 : ℝ) ^ (j - J.card) * (g p.1 * F (addFinset p.1 J p.2)) from
      funext fun ⟨_, _⟩ ↦ by
        rw [iterDiff_eq_sum_powerset, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum Finset.univ (fun J _ ↦
      (integrable_mul_addFinset_and_eq T M j J hg hg2 hF hF2).1.const_mul _)]
  simp_rw [show ∀ J : Finset (Fin j),
      (∫ p : (Fin j → SpaceX) × ConfigX,
        (-1 : ℝ) ^ (j - J.card) * (g p.1 * F (addFinset p.1 J p.2))
        ∂((rectMeasureTM T M j).prod poissonP)) =
      ∫ ω, (-1 : ℝ) ^ (j - J.card) * (F ω * factorialIntTM T M J.card
        (fun u ↦ ∫ v, g (mergeTuple J u v) ∂rectMeasureTM T M (j - J.card)) ω) ∂poissonP from
      fun J ↦ by rw [integral_const_mul, integral_const_mul,
        (integrable_mul_addFinset_and_eq T M j J hg hg2 hF hF2).2]]
  rw [← integral_finsetSum Finset.univ fun J _ ↦ by
    obtain ⟨hφJm, hφJ2⟩ := memLp_mergeTuple_integral T M J hg hg2
    exact (hF2.integrable_mul (memLp_factorialIntTM_two T M J.card hφJm hφJ2)).const_mul _]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_); dsimp only
  rw [wienerItoIntTM_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ ↦ by ring

end Papers.arxiv_2209_01972
