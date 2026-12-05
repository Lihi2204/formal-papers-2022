module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, Hachem Hichri, "Periodic
   expansion of one by Salem numbers", arXiv:2206.06675, https://arxiv.org/abs/2206.06675, DOI:
   https://doi.org/10.1017/etds.2022.66. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06675.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
public import TauCeti.Analysis.Fourier.Kronecker

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Multi-Dimensional Torus Equidistribution and Cosine Pushforward Measure

Formalizes Section 2 (`\ref{TorusRot}`, lines 202–225) and the Section 4 pushforward measure
formula (lines 709–728) from Akiyama and Hichri, *Periodic expansion of one by Salem numbers*
(`arXiv:2206.06675`):
1. Discrete-time multi-dimensional Weyl equidistribution on `UnitAddTorus (Fin n)` along a
   nonresonant shift $\nu \in \mathbb{R}^n$ (`IsNonresonantShift`), giving natural density
   $\prod_{i=1}^n (b_i - a_i)$ for visits to any box $\prod_{i=1}^n [a_i, b_i] \bmod \mathbb{Z}^n$.
2. The $2$-to-$1$ folding map `foldHalf` from $[0, 1]$ onto $[0, 1/2]$, the cosine parameterization
   `cosParam` ($\phi \mapsto -2\cos(2\pi\phi)$), and the pushforward measure identity on
   `UnitAddTorus (Fin 2)` expressing the Haar measure of a symmetric lift of
   $E \subseteq [0, 1/2]^2$ as $4\,\mathrm{vol}(E)$ and as
   $\frac{1}{\pi^2}\iint_{\Phi(E)} ((4-\alpha_1^2)(4-\alpha_2^2))^{-1/2}\,d\alpha_1\,d\alpha_2$.
-/

@[expose] public section

namespace Papers.arxiv_2206_06675

open Filter MeasureTheory Set Topology UnitAddTorus
open scoped BigOperators ENNReal Real Topology

noncomputable section

section DiscreteWeyl

/-- $\nu \in \mathbb{R}^n$ is *nonresonant* modulo $\mathbb{Z}$ if $\sum_i k_i \nu_i \notin
\mathbb{Z}$ for every nonzero $k \in \mathbb{Z}^n$. -/
def IsNonresonantShift {n : ℕ} (ν : Fin n → ℝ) : Prop :=
  ∀ k : Fin n → ℤ, k ≠ 0 → ∑ i, (k i : ℝ) * ν i ∉ Set.range (Int.cast : ℤ → ℝ)

/-- Unfolding characterization of `IsNonresonantShift`. -/
@[simp, grind =]
theorem isNonresonantShift_iff {n : ℕ} {ν : Fin n → ℝ} :
    IsNonresonantShift ν ↔
      ∀ k : Fin n → ℤ, k ≠ 0 → ∑ i, (k i : ℝ) * ν i ∉ Set.range (Int.cast : ℤ → ℝ) :=
  Iff.rfl

/-- `mFourier k` evaluates to `1` at `(ν i : UnitAddCircle)` iff
$\sum_i k_i \nu_i \in \mathbb{Z}$. -/
theorem mFourier_coe_eq_one_iff {n : ℕ} (k : Fin n → ℤ) (ν : Fin n → ℝ) :
    mFourier k (fun i ↦ (ν i : UnitAddCircle)) = 1 ↔
      ∑ i, (k i : ℝ) * ν i ∈ Set.range (Int.cast : ℤ → ℝ) := by
  rw [TauCeti.UnitAddTorus.mFourier_coe_apply, Complex.exp_eq_one_iff]
  have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  constructor
  · rintro ⟨m, hm⟩; refine ⟨m, ?_⟩
    have hmul : (2 * π * Complex.I : ℂ) * ((∑ i, (k i : ℝ) * ν i : ℝ) : ℂ) =
        (2 * π * Complex.I : ℂ) * ((m : ℝ) : ℂ) := by push_cast; rw [hm]; ring
    exact Complex.ofReal_injective (mul_left_cancel₀ h2pi hmul).symm
  · rintro ⟨m, hm⟩; refine ⟨m, ?_⟩
    have hcast : ((∑ i, (k i : ℝ) * ν i : ℝ) : ℂ) = ((m : ℝ) : ℂ) := congrArg Complex.ofReal hm.symm
    push_cast at hcast; rw [hcast]; ring

/-- Under `IsNonresonantShift ν`, `mFourier k (ν) ≠ 1` for every $k \neq 0$. -/
theorem mFourier_coe_ne_one_of_isNonresonantShift {n : ℕ} {ν : Fin n → ℝ}
    (hν : IsNonresonantShift ν) {k : Fin n → ℤ} (hk : k ≠ 0) :
    mFourier k (fun i ↦ (ν i : UnitAddCircle)) ≠ 1 := by
  rw [ne_eq, mFourier_coe_eq_one_iff]; exact hν k hk

/-- `mFourier k (m • w) = mFourier k w ^ m`. -/
theorem mFourier_nsmul {n : ℕ} (k : Fin n → ℤ) (m : ℕ) (w : UnitAddTorus (Fin n)) :
    mFourier k (m • w) = mFourier k w ^ m := by
  induction m with
  | zero => simp [mFourier]
  | succ m ih => rw [succ_nsmul, mFourier_apply_add, ih, pow_succ]

/-- Discrete-time ergodic averages of `mFourier k` along a nonresonant shift converge to its
Haar integral on `UnitAddTorus (Fin n)`. -/
theorem tendsto_ergodicAverage_mFourier {n : ℕ} {ν : Fin n → ℝ} (hν : IsNonresonantShift ν)
    (x₀ : UnitAddTorus (Fin n)) (k : Fin n → ℤ) :
    Tendsto
      (fun M : ℕ ↦ (1 / (M : ℝ)) • ∑ m ∈ Finset.range M,
        mFourier k (x₀ + ((m + 1 : ℕ) • fun i ↦ (ν i : UnitAddCircle))))
      atTop (nhds (∫ x : UnitAddTorus (Fin n), mFourier k x)) := by
  set w : UnitAddTorus (Fin n) := fun i ↦ (ν i : UnitAddCircle)
  rw [TauCeti.UnitAddTorus.integral_mFourier]
  split_ifs with hk
  · subst hk
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    simp only [mFourier_zero, ContinuousMap.one_apply, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
    exact (div_mul_cancel₀ 1 (Complex.ofReal_ne_zero.mpr hM0)).symm
  · set z : ℂ := mFourier k w
    have hz1 : z ≠ 1 := mFourier_coe_ne_one_of_isNonresonantShift hν hk
    have hznorm : ‖z‖ = 1 := norm_mFourier_apply k w
    have hterm (m : ℕ) : mFourier k (x₀ + ((m + 1 : ℕ) • w)) = (mFourier k x₀ * z) * z ^ m := by
      rw [mFourier_apply_add, mFourier_nsmul, pow_succ']; ring
    simp_rw [hterm, ← Finset.mul_sum, geom_sum_eq hz1]
    refine squeeze_zero_norm' ?_ (zero_mul (‖mFourier k x₀ * z‖ * (2 / ‖z - 1‖)) ▸
      tendsto_one_div_atTop_nhds_zero_nat.mul_const _)
    filter_upwards [eventually_gt_atTop 0] with M hM
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_mul, norm_div]
    gcongr
    calc ‖z ^ M - 1‖ ≤ ‖z ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hznorm, one_pow, norm_one]; norm_num

private theorem tendsto_ergodicAverage_mFourier_span {n : ℕ} {ν : Fin n → ℝ}
    (hν : IsNonresonantShift ν) (x₀ : UnitAddTorus (Fin n)) {g : C(UnitAddTorus (Fin n), ℂ)}
    (hg : g ∈ Submodule.span ℂ (range (mFourier (d := Fin n)))) :
    Tendsto
      (fun M : ℕ ↦ (1 / (M : ℝ)) • ∑ m ∈ Finset.range M,
        g (x₀ + ((m + 1 : ℕ) • fun i ↦ (ν i : UnitAddCircle))))
      atTop (nhds (∫ x : UnitAddTorus (Fin n), g x)) := by
  have hgi (h : C(UnitAddTorus (Fin n), ℂ)) : Integrable h :=
    h.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  induction hg using Submodule.span_induction with
  | mem h hh => obtain ⟨k, rfl⟩ := hh; exact tendsto_ergodicAverage_mFourier hν x₀ k
  | zero => simp
  | add g₁ g₂ _ _ hg₁ hg₂ =>
    simp only [ContinuousMap.add_apply, Finset.sum_add_distrib, smul_add,
      integral_add (hgi g₁) (hgi g₂)]
    exact hg₁.add hg₂
  | smul c g₁ _ hg₁ =>
    simp only [ContinuousMap.smul_apply, ← Finset.smul_sum, integral_smul]
    exact (hg₁.const_smul c).congr fun M ↦ smul_comm c (1 / (M : ℝ)) _

/-- **Discrete-time Weyl equidistribution on `UnitAddTorus (Fin n)` (complex-valued)**: for a
nonresonant shift $\nu$, any $x_0$, and any $f \in C((\mathbb{R}/\mathbb{Z})^n, \mathbb{C})$,
$\frac{1}{M}\sum_{m=1}^M f(x_0 + m\nu) \to \int_{(\mathbb{R}/\mathbb{Z})^n} f\,dx$. -/
theorem tendsto_ergodicAverage_continuous_complex {n : ℕ} {ν : Fin n → ℝ}
    (hν : IsNonresonantShift ν) (x₀ : UnitAddTorus (Fin n)) (f : C(UnitAddTorus (Fin n), ℂ)) :
    Tendsto
      (fun M : ℕ ↦ (1 / (M : ℝ)) • ∑ m ∈ Finset.range M,
        f (x₀ + ((m + 1 : ℕ) • fun i ↦ (ν i : UnitAddCircle))))
      atTop (nhds (∫ x : UnitAddTorus (Fin n), f x)) := by
  set w : UnitAddTorus (Fin n) := fun i ↦ (ν i : UnitAddCircle)
  have hgi (g : C(UnitAddTorus (Fin n), ℂ)) : Integrable g :=
    g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have havg (g : C(UnitAddTorus (Fin n), ℂ)) (M : ℕ) :
      ‖(1 / (M : ℝ)) • ∑ m ∈ Finset.range M, g (x₀ + ((m + 1 : ℕ) • w))‖ ≤ ‖g‖ := by
    rcases eq_or_ne M 0 with rfl | hM
    · simp
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hsum : ‖∑ m ∈ Finset.range M, g (x₀ + ((m + 1 : ℕ) • w))‖ ≤ (M : ℝ) * ‖g‖ :=
        (norm_sum_le_of_le _ fun _ _ ↦ g.norm_coe_le_norm _).trans_eq (by simp)
      have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
      calc (1 / (M : ℝ)) * ‖∑ m ∈ Finset.range M, g (x₀ + ((m + 1 : ℕ) • w))‖
          ≤ (1 / (M : ℝ)) * ((M : ℝ) * ‖g‖) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = ‖g‖ := by field_simp
  have hmean (g : C(UnitAddTorus (Fin n), ℂ)) : ‖∫ x, g x‖ ≤ ‖g‖ := by
    simpa using norm_integral_le_of_norm_le_const (μ := volume)
      (Eventually.of_forall g.norm_coe_le_norm)
  have hf : f ∈ closure (Submodule.span ℂ (range (mFourier (d := Fin n))) :
      Set C(UnitAddTorus (Fin n), ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_mFourier_closure_eq_top]; trivial
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / 3) (by positivity)
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_ergodicAverage_mFourier_span hν x₀ hg) (ε / 3) (by positivity)
  refine ⟨M₀, fun M hM ↦ ?_⟩
  have h1 := havg (f - g) M; have h2 := hmean (f - g); have h3 := hM₀ M hM
  rw [dist_eq_norm] at hfg h3 ⊢
  have e1 : ((1 / (M : ℝ)) • ∑ m ∈ Finset.range M, (f - g) (x₀ + ((m + 1 : ℕ) • w))) =
      ((1 / (M : ℝ)) • ∑ m ∈ Finset.range M, f (x₀ + ((m + 1 : ℕ) • w))) -
        (1 / (M : ℝ)) • ∑ m ∈ Finset.range M, g (x₀ + ((m + 1 : ℕ) • w)) := by
    simp only [ContinuousMap.sub_apply, Finset.sum_sub_distrib, smul_sub]
  have e2 : ∫ x, (f - g) x = (∫ x, f x) - ∫ x, g x := by
    simp only [ContinuousMap.sub_apply, integral_sub (hgi f) (hgi g)]
  calc ‖((1 / (M : ℝ)) • ∑ m ∈ Finset.range M, f (x₀ + ((m + 1 : ℕ) • w))) - ∫ x, f x‖
      = ‖((1 / (M : ℝ)) • ∑ m ∈ Finset.range M, (f - g) (x₀ + ((m + 1 : ℕ) • w))) +
          (((1 / (M : ℝ)) • ∑ m ∈ Finset.range M, g (x₀ + ((m + 1 : ℕ) • w))) - ∫ x, g x) -
          ∫ x, (f - g) x‖ := by rw [e1, e2]; congr 1; abel
    _ ≤ ‖(1 / (M : ℝ)) • ∑ m ∈ Finset.range M, (f - g) (x₀ + ((m + 1 : ℕ) • w))‖ +
          ‖((1 / (M : ℝ)) • ∑ m ∈ Finset.range M, g (x₀ + ((m + 1 : ℕ) • w))) - ∫ x, g x‖ +
          ‖∫ x, (f - g) x‖ := norm_sub_le_of_le (norm_add_le _ _) le_rfl
    _ < ε := by linarith

/-- **Discrete-time Weyl equidistribution on `UnitAddTorus (Fin n)` (real-valued)**: for a
nonresonant shift $\nu$, any $x_0$, and any $f \in C((\mathbb{R}/\mathbb{Z})^n, \mathbb{R})$,
$\frac{1}{M}\sum_{m=1}^M f(x_0 + m\nu) \to \int_{(\mathbb{R}/\mathbb{Z})^n} f\,dx$. -/
theorem tendsto_ergodicAverage_continuous {n : ℕ} {ν : Fin n → ℝ} (hν : IsNonresonantShift ν)
    (x₀ : UnitAddTorus (Fin n)) (f : C(UnitAddTorus (Fin n), ℝ)) :
    Tendsto
      (fun M : ℕ ↦ (1 / (M : ℝ)) * ∑ m ∈ Finset.range M,
        f (x₀ + ((m + 1 : ℕ) • fun i ↦ (ν i : UnitAddCircle))))
      atTop (nhds (∫ x : UnitAddTorus (Fin n), f x)) := by
  let fℂ : C(UnitAddTorus (Fin n), ℂ) := ⟨fun x ↦ (f x : ℂ), by fun_prop⟩
  have hlim := (Complex.reCLM.continuous.tendsto _).comp
    (tendsto_ergodicAverage_continuous_complex hν x₀ fℂ)
  have hint : Complex.reCLM (∫ x, fℂ x) = ∫ x, f x := by
    have hre : (∫ x : UnitAddTorus (Fin n), ((f x : ℝ) : ℂ)) =
        ((∫ x : UnitAddTorus (Fin n), f x : ℝ) : ℂ) := integral_ofReal
    rw [Complex.reCLM_apply]
    change (∫ x : UnitAddTorus (Fin n), ((f x : ℝ) : ℂ)).re = ∫ x : UnitAddTorus (Fin n), f x
    rw [hre, Complex.ofReal_re]
  rw [hint] at hlim
  refine hlim.congr fun M ↦ ?_; simp [fℂ, Complex.real_smul]

/-- The Haar `volume` on `UnitAddCircle` of the image of `[a, b]` with $0 \le b - a \le 1$ is
$b - a$. -/
theorem volume_coe_Icc_unitAddCircle {a b : ℝ} (hab : a ≤ b) (hba : b - a ≤ 1) :
    (volume : Measure UnitAddCircle) ((fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Icc a b) =
      ENNReal.ofReal (b - a) := by
  have hmp := AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := a)
  have hsub_meas : MeasurableSet {y : Ioc a (a + 1) | (y : ℝ) ∈ Set.Ioc a b} :=
    measurableSet_Ioc.preimage measurable_subtype_coe
  have hpre_Ioc : (AddCircle.equivIoc (1 : ℝ) a) ⁻¹'
      {y : Ioc a (a + 1) | (y : ℝ) ∈ Set.Ioc a b} =
      (fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Ioc a b := by
    ext z
    simp only [mem_preimage, Set.mem_ofPred_eq, mem_image]
    refine ⟨fun hz ↦ ⟨_, hz, AddCircle.coe_equivIoc⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩
    rw [AddCircle.equivIoc_coe_eq ⟨ht.1, by linarith [ht.2]⟩]
    exact ht
  have hIoc : (volume : Measure UnitAddCircle)
      ((fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Ioc a b) = ENNReal.ofReal (b - a) := by
    rw [← hpre_Ioc, hmp.measure_preimage hsub_meas.nullMeasurableSet,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioc).comap_apply]
    have himg : Subtype.val '' {y : Ioc a (a + 1) | (y : ℝ) ∈ Set.Ioc a b} = Set.Ioc a b := by
      ext t
      simp only [mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_left, exists_prop,
        exists_eq_right_right]
      exact ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, ht.1, by linarith [ht.2]⟩⟩
    rw [himg, Real.volume_Ioc]
  have hsing : (volume : Measure UnitAddCircle) {(a : UnitAddCircle)} = 0 := by
    have ha_mem : a + 1 ∈ Set.Ioc a (a + 1) := ⟨by linarith, le_rfl⟩
    have hpre_a : (AddCircle.equivIoc (1 : ℝ) a) ⁻¹'
        ({⟨a + 1, ha_mem⟩} : Set (Ioc a (a + 1))) = {(a : UnitAddCircle)} := by
      ext z; simp only [mem_preimage, mem_singleton_iff,
        ← (AddCircle.equivIoc (1 : ℝ) a).injective.eq_iff]
      have ha1 : ((a + 1 : ℝ) : UnitAddCircle) = (a : UnitAddCircle) := by
        rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
      rw [← ha1, AddCircle.equivIoc_coe_eq ha_mem]
    rw [← hpre_a, hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioc).comap_apply,
      Set.image_singleton, Real.volume_singleton]
  rw [← Set.Ioc_union_left hab, Set.image_union, Set.image_singleton]
  refine le_antisymm ?_ (hIoc ▸ measure_mono subset_union_left)
  calc (volume : Measure UnitAddCircle)
        (((fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Ioc a b) ∪ {(a : UnitAddCircle)})
      ≤ (volume : Measure UnitAddCircle) ((fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Ioc a b) +
          (volume : Measure UnitAddCircle) {(a : UnitAddCircle)} := measure_union_le _ _
    _ = ENNReal.ofReal (b - a) := by rw [hIoc, hsing, add_zero]

/-- The Haar `volume` on `UnitAddTorus (Fin n)` of a closed box $\prod_{i=1}^n [a_i, b_i] \bmod
\mathbb{Z}^n$ with $0 \le b_i - a_i \le 1$ equals $\prod_{i=1}^n (b_i - a_i)$. -/
theorem volume_torusBox {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i)
    (hba : ∀ i, b i - a i ≤ 1) :
    (volume : Measure (UnitAddTorus (Fin n)))
      (Set.pi Set.univ fun i ↦ (fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Icc (a i) (b i)) =
      ENNReal.ofReal (∏ i : Fin n, (b i - a i)) := by
  rw [volume_pi, Measure.pi_pi]
  simp_rw [volume_coe_Icc_unitAddCircle (hab _) (hba _)]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ sub_nonneg.mpr (hab i)]

private lemma exists_sandwich_continuous_box {n : ℕ} {a b : Fin n → ℝ}
    (hb : ∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ fLo fHi : C(UnitAddTorus (Fin n), ℝ),
      (∀ x, 0 ≤ fLo x ∧ fLo x ≤
        (Set.pi Set.univ fun i ↦ (fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Icc (a i) (b i)).indicator
          (fun _ ↦ (1 : ℝ)) x) ∧
      (∀ x,
        (Set.pi Set.univ fun i ↦ (fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Icc (a i) (b i)).indicator
          (fun _ ↦ (1 : ℝ)) x ≤ fHi x ∧ fHi x ≤ 1) ∧
      (∏ i : Fin n, (b i - a i)) - ε < ∫ x : UnitAddTorus (Fin n), fLo x ∧
      ∫ x : UnitAddTorus (Fin n), fHi x < (∏ i : Fin n, (b i - a i)) + ε := by
  classical
  have hclosed_Icc (u v : ℝ) : IsClosed ((fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Icc u v) :=
    (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed
  let box : Set (UnitAddTorus (Fin n)) :=
    Set.pi Set.univ fun i ↦ (fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Icc (a i) (b i)
  have hbox_closed : IsClosed box := isClosed_set_pi fun i _ ↦ hclosed_Icc (a i) (b i)
  let upperLo (η : ℝ) (i : Fin n) : ℝ := if b i - a i < 1 then a i - η else 0
  let upperHi (η : ℝ) (i : Fin n) : ℝ := if b i - a i < 1 then b i + η else 1
  let shrunk : ℝ → Set (UnitAddTorus (Fin n)) := fun η ↦
    Set.pi Set.univ fun i ↦ (fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Icc (a i + η) (b i - η)
  let midOpen : ℝ → Set (UnitAddTorus (Fin n)) := fun η ↦
    Set.pi Set.univ fun i ↦
      (fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Ioo (a i + η / 2) (b i - η / 2)
  let upperBox : ℝ → Set (UnitAddTorus (Fin n)) := fun η ↦
    Set.pi Set.univ fun i ↦
      (fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Icc (upperLo η i) (upperHi η i)
  let upperOpen : ℝ → Set (UnitAddTorus (Fin n)) := fun η ↦
    Set.pi Set.univ fun i ↦
      if b i - a i < 1 then (fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Ioo (a i - η) (b i + η)
      else Set.univ
  have hlimLo : Tendsto (fun η : ℝ ↦ ∏ i : Fin n, (b i - a i - 2 * η)) (nhds 0)
      (nhds (∏ i : Fin n, (b i - a i))) := by
    have hcont : Continuous fun η : ℝ ↦ ∏ i : Fin n, (b i - a i - 2 * η) := by fun_prop
    simpa using hcont.tendsto 0
  have hlimHi : Tendsto (fun η : ℝ ↦ ∏ i : Fin n, (upperHi η i - upperLo η i)) (nhds 0)
      (nhds (∏ i : Fin n, (b i - a i))) := by
    have hcont_i (i : Fin n) : Continuous fun η : ℝ ↦ upperHi η i - upperLo η i := by
      by_cases hlt : b i - a i < 1 <;> simp only [upperHi, upperLo, hlt, ↓reduceIte] <;> fun_prop
    have hcont : Continuous fun η : ℝ ↦ ∏ i : Fin n, (upperHi η i - upperLo η i) := by fun_prop
    have heval : (∏ i : Fin n, (upperHi 0 i - upperLo 0 i)) = ∏ i : Fin n, (b i - a i) :=
      Finset.prod_congr rfl fun i _ ↦ by
        by_cases hlt : b i - a i < 1
        · simp [upperHi, upperLo, hlt]
        · have hle1 : b i - a i ≤ 1 := by linarith [(hb i).1, (hb i).2.2]
          simp only [upperHi, upperLo, hlt, ↓reduceIte]; linarith
    simpa [heval] using hcont.tendsto 0
  have hev3 : ∀ᶠ η : ℝ in nhds 0, ∀ i : Fin n, 2 * η < b i - a i :=
    eventually_all.mpr fun i ↦ (tendsto_order.mp
      (by simpa using (by fun_prop : Continuous fun η : ℝ ↦ 2 * η).tendsto 0)).2 _
      (sub_pos.mpr (hb i).2.1)
  have hev4 : ∀ᶠ η : ℝ in nhds 0, ∀ i : Fin n, upperHi η i - upperLo η i ≤ 1 :=
    eventually_all.mpr fun i ↦ by
      by_cases hlt : b i - a i < 1
      · refine ((tendsto_order.mp (by simpa using
          (by fun_prop : Continuous fun η : ℝ ↦ b i - a i + 2 * η).tendsto 0)).2 1 hlt).mono
          fun η h ↦ ?_
        simp only [upperHi, upperLo, hlt, ↓reduceIte]; linarith
      · exact Eventually.of_forall fun η ↦ by simp [upperHi, upperLo, hlt]
  have hIoi : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  obtain ⟨η, hηpos, hη1, hη2, hη3, hη4⟩ := (hIoi.and (nhdsWithin_le_nhds
    (((tendsto_order.mp hlimLo).1 _ (sub_lt_self _ hε)).and
      (((tendsto_order.mp hlimHi).2 _ (lt_add_of_pos_right _ hε)).and (hev3.and hev4))))).exists
  have hshrunk_sub_mid : shrunk η ⊆ midOpen η := fun x hx i hi ↦ by
    obtain ⟨t, ht, htx⟩ := hx i hi; exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, htx⟩
  have hmid_sub_box : midOpen η ⊆ box := fun x hx i hi ↦ by
    obtain ⟨t, ht, htx⟩ := hx i hi; exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, htx⟩
  have hmid_isOpen : IsOpen (midOpen η) :=
    isOpen_set_pi Set.finite_univ fun i _ ↦ QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨fLo, hfLo0, hfLo1, hfLo_range⟩ :=
    exists_continuous_zero_one_of_isClosed hmid_isOpen.isClosed_compl
      (isClosed_set_pi fun i _ ↦ hclosed_Icc _ _) (disjoint_compl_left.mono_right hshrunk_sub_mid)
  have hopen_isOpen : IsOpen (upperOpen η) :=
    isOpen_set_pi Set.finite_univ fun i _ ↦ by
      change IsOpen (if b i - a i < 1 then
        (fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Ioo (a i - η) (b i + η) else Set.univ)
      split_ifs
      · exact QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
      · exact isOpen_univ
  have hbox_sub_open : box ⊆ upperOpen η := fun x hx i hi ↦ by
    change x i ∈ if b i - a i < 1 then
      (fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Ioo (a i - η) (b i + η) else Set.univ
    split_ifs
    · obtain ⟨t, ht, htx⟩ := hx i hi; exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, htx⟩
    · trivial
  have hopen_sub_upper : upperOpen η ⊆ upperBox η := fun x hx i hi ↦ by
    have hxi : x i ∈ if b i - a i < 1 then
        (fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Ioo (a i - η) (b i + η) else Set.univ := hx i hi
    change x i ∈ (fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Icc (upperLo η i) (upperHi η i)
    by_cases hlt : b i - a i < 1
    · simp only [hlt, ↓reduceIte] at hxi; obtain ⟨t, ht, htx⟩ := hxi
      simp only [upperLo, upperHi, hlt, ↓reduceIte]; exact ⟨t, Ioo_subset_Icc_self ht, htx⟩
    · simp only [upperLo, upperHi, hlt, ↓reduceIte]
      have hy := (AddCircle.equivIoc (1 : ℝ) 0 (x i)).2
      exact ⟨_, ⟨hy.1.le, by linarith [hy.2]⟩, AddCircle.coe_equivIoc⟩
  obtain ⟨fHi, hfHi0, hfHi1, hfHi_range⟩ :=
    exists_continuous_zero_one_of_isClosed hopen_isOpen.isClosed_compl hbox_closed
      (disjoint_compl_left.mono_right hbox_sub_open)
  have hshrunk_meas : MeasurableSet (shrunk η) :=
    (isClosed_set_pi fun i _ ↦ hclosed_Icc _ _).measurableSet
  have hupper_meas : MeasurableSet (upperBox η) :=
    (isClosed_set_pi fun i _ ↦ hclosed_Icc _ _).measurableSet
  have hvol_shrunk :
      ∫ x : UnitAddTorus (Fin n), (shrunk η).indicator 1 x =
        ∏ i : Fin n, (b i - a i - 2 * η) := by
    rw [integral_indicator_one hshrunk_meas, Measure.real,
      volume_torusBox (fun i ↦ by linarith [hη3 i]) (fun i ↦ by linarith [(hb i).1, (hb i).2.2]),
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ by linarith [hη3 i])]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  have hvol_upper :
      ∫ x : UnitAddTorus (Fin n), (upperBox η).indicator 1 x =
        ∏ i : Fin n, (upperHi η i - upperLo η i) := by
    have hle (i : Fin n) : upperLo η i ≤ upperHi η i := by
      by_cases hlt : b i - a i < 1 <;> simp only [upperLo, upperHi, hlt, ↓reduceIte] <;>
        linarith [(hb i).2.1]
    rw [integral_indicator_one hupper_meas, Measure.real, volume_torusBox hle hη4,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hle i))]
  change ∃ fLo fHi : C(UnitAddTorus (Fin n), ℝ),
    (∀ x, 0 ≤ fLo x ∧ fLo x ≤ box.indicator 1 x) ∧
    (∀ x, box.indicator 1 x ≤ fHi x ∧ fHi x ≤ 1) ∧
    (∏ i : Fin n, (b i - a i)) - ε < ∫ x : UnitAddTorus (Fin n), fLo x ∧
    ∫ x : UnitAddTorus (Fin n), fHi x < (∏ i : Fin n, (b i - a i)) + ε
  refine ⟨fLo, fHi, fun x ↦ ⟨(hfLo_range x).1, ?_⟩, fun x ↦ ⟨?_, (hfHi_range x).2⟩, ?_, ?_⟩
  · by_cases hx : x ∈ box
    · simp [indicator_of_mem hx, (hfLo_range x).2]
    · have hxm : x ∉ midOpen η := fun h ↦ hx (hmid_sub_box h)
      simp [indicator_of_notMem hx, hfLo0 hxm]
  · by_cases hx : x ∈ box
    · simp [indicator_of_mem hx, hfHi1 hx]
    · simp [indicator_of_notMem hx, (hfHi_range x).1]
  · have hle : ∀ x, (shrunk η).indicator 1 x ≤ fLo x := fun x ↦ by
      by_cases hx : x ∈ shrunk η
      · simp [indicator_of_mem hx, hfLo1 hx]
      · simp [indicator_of_notMem hx, (hfLo_range x).1]
    have hint_le : ∫ x, (shrunk η).indicator 1 x ≤ ∫ x, fLo x :=
      integral_mono ((integrable_const (1 : ℝ)).indicator hshrunk_meas)
        (fLo.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) hle
    linarith [hη1, hvol_shrunk]
  · have hle : ∀ x, fHi x ≤ (upperBox η).indicator 1 x := fun x ↦ by
      by_cases hx : x ∈ upperOpen η
      · simp [indicator_of_mem (hopen_sub_upper hx), (hfHi_range x).2]
      · rw [hfHi0 hx]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
    have hint_le : ∫ x, fHi x ≤ ∫ x, (upperBox η).indicator 1 x :=
      integral_mono (fHi.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        ((integrable_const (1 : ℝ)).indicator hupper_meas) hle
    linarith [hη2, hvol_upper]

/-- **Multi-dimensional Weyl equidistribution for box visits (`\ref{TorusRot}`)**: if
$\nu \in \mathbb{R}^n$ is nonresonant, then for any box $\prod_{i=1}^n [a_i, b_i] \subseteq
[0, 1]^n$ with $a_i < b_i$, the set of $m \in \mathbb{N}$ such that
$(m\nu_1, \dots, m\nu_n) \bmod \mathbb{Z}^n \in \prod_{i=1}^n [a_i, b_i] \bmod \mathbb{Z}^n$
has asymptotic natural density $\prod_{i=1}^n (b_i - a_i)$. -/
theorem hasAsymptoticDensity_box_visit {n : ℕ} {ν : Fin n → ℝ} (hν : IsNonresonantShift ν)
    {a b : Fin n → ℝ} (hb : ∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ 1) :
    ProbabilityTheory.HasAsymptoticDensity
      {m : ℕ | ∀ i : Fin n, (((m : ℝ) * ν i : ℝ) : UnitAddCircle) ∈
        (fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Icc (a i) (b i)}
      (∏ i : Fin n, (b i - a i)) := by
  let A : Set ℕ := {m : ℕ | ∀ i : Fin n, (((m : ℝ) * ν i : ℝ) : UnitAddCircle) ∈
    (fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Icc (a i) (b i)}
  let box : Set (UnitAddTorus (Fin n)) :=
    Set.pi Set.univ fun i ↦ (fun t : ℝ ↦ (t : UnitAddCircle)) '' Set.Icc (a i) (b i)
  let w : UnitAddTorus (Fin n) := fun i ↦ (ν i : UnitAddCircle)
  have hcoe (m : ℕ) (i : Fin n) :
      ((m + 1 : ℕ) • w) i = ((((m + 1 : ℕ) : ℝ) * ν i : ℝ) : UnitAddCircle) := by
    have h1 : ((m + 1 : ℕ) : ℝ) * ν i = ((m + 1 : ℕ) • ν i : ℝ) := (nsmul_eq_mul _ _).symm
    rw [Pi.smul_apply, h1, QuotientAddGroup.mk_nsmul]
  have hmem_iff (m : ℕ) : (m + 1 ∈ A) ↔ ((m + 1 : ℕ) • w) ∈ box := by
    simp only [A, box, Set.mem_ofPred_eq, Set.mem_pi]
    refine ⟨fun h i _ ↦ ?_, fun h i ↦ ?_⟩
    · rw [hcoe]; exact h i
    · rw [← hcoe]; exact h i trivial
  have hcard (M : ℕ) :
      (Dynamics.prefixCardIcc A M : ℝ) =
        ∑ m ∈ Finset.range M, box.indicator (fun _ ↦ (1 : ℝ)) ((m + 1 : ℕ) • w) := by
    classical
    rw [Dynamics.prefixCardIcc_eq_card_filter]
    have hbij : ((Finset.Icc 1 M).filter (· ∈ A)).card =
        ((Finset.range M).filter (fun m ↦ ((m + 1 : ℕ) • w) ∈ box)).card := by
      refine Finset.card_bij (fun k _ ↦ k - 1) ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hk ⊢
        have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk.1.1
        refine ⟨by omega, ?_⟩; rw [← hmem_iff, hk1]; exact hk.2
      · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂; omega
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm
        refine ⟨m + 1, ?_, by omega⟩; simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, (hmem_iff m).mpr hm.2⟩
    rw [hbij, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : ((m + 1 : ℕ) • w) ∈ box <;> simp [indicator, hm]
  have htend_prefix : Tendsto (fun M : ℕ ↦ (Dynamics.prefixCardIcc A M : ℝ) / (M : ℝ))
      atTop (nhds (∏ i : Fin n, (b i - a i))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨fLo, fHi, hfLo_le, hfHi_le, hintLo, hintHi⟩ :=
      exists_sandwich_continuous_box hb (half_pos hε)
    have hlimLo := tendsto_ergodicAverage_continuous hν 0 fLo
    have hlimHi := tendsto_ergodicAverage_continuous hν 0 fHi
    simp only [zero_add] at hlimLo hlimHi
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hlimLo (ε / 2) (half_pos hε)
    obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hlimHi (ε / 2) (half_pos hε)
    refine ⟨max M₁ M₂, fun M hM ↦ ?_⟩
    have h1 := hM₁ M (le_of_max_le_left hM); have h2 := hM₂ M (le_of_max_le_right hM)
    rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
    have havg_lo : (1 / (M : ℝ)) * ∑ m ∈ Finset.range M, fLo ((m + 1 : ℕ) • w) ≤
        (Dynamics.prefixCardIcc A M : ℝ) / (M : ℝ) := by
      rw [hcard, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun m _ ↦ (hfLo_le _).2) (Nat.cast_nonneg M)
    have havg_hi : (Dynamics.prefixCardIcc A M : ℝ) / (M : ℝ) ≤
        (1 / (M : ℝ)) * ∑ m ∈ Finset.range M, fHi ((m + 1 : ℕ) • w) := by
      rw [hcard, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun m _ ↦ (hfHi_le _).1) (Nat.cast_nonneg M)
    constructor <;> linarith
  rw [ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_Iic_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_prefix
    (by simpa only [add_zero] using htend_prefix.add tendsto_one_div_atTop_nhds_zero_nat) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with M _
    have hsub : A ∩ Set.Icc 1 M ⊆ Set.Iic M ∩ A := fun k ⟨hkA, _, hkM⟩ ↦ ⟨hkM, hkA⟩
    have hfin : (Set.Iic M ∩ A).Finite :=
      (Finset.range (M + 1)).finite_toSet.subset fun k hk ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le hk.1)
    rw [Dynamics.prefixCardIcc_def]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)) (Nat.cast_nonneg M)
  · filter_upwards [eventually_ge_atTop 1] with M _
    have hsub : Set.Iic M ∩ A ⊆ insert 0 (A ∩ Set.Icc 1 M) := by
      intro k ⟨hkM, hkA⟩
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · exact Or.inr ⟨hkA, Nat.pos_of_ne_zero hk0, hkM⟩
    have hfin : (insert 0 (A ∩ Set.Icc 1 M)).Finite :=
      ((Finset.range (M + 1)).finite_toSet.subset fun k (hk : k ∈ A ∩ Set.Icc 1 M) ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le hk.2.2)).insert 0
    have hle_ncard : (Set.Iic M ∩ A).ncard ≤ Dynamics.prefixCardIcc A M + 1 := by
      rw [Dynamics.prefixCardIcc_def]
      exact (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_insert_le 0 _)
    have hle_real : ((Set.Iic M ∩ A).ncard : ℝ) ≤ (Dynamics.prefixCardIcc A M : ℝ) + 1 := by
      exact_mod_cast hle_ncard
    calc ((Set.Iic M ∩ A).ncard : ℝ) / (M : ℝ)
        ≤ ((Dynamics.prefixCardIcc A M : ℝ) + 1) / (M : ℝ) :=
          div_le_div_of_nonneg_right hle_real (Nat.cast_nonneg M)
      _ = (Dynamics.prefixCardIcc A M : ℝ) / (M : ℝ) + 1 / (M : ℝ) := add_div _ _ _

end DiscreteWeyl

section CosinePushforward

/-- The $2$-to-$1$ folding map $t \mapsto \min(t, 1 - t)$ sending $[0, 1]$ onto $[0, 1/2]$. -/
def foldHalf (t : ℝ) : ℝ := if t ≤ 1 / 2 then t else 1 - t

/-- Definitional unfolding of `foldHalf`. -/
theorem foldHalf_def (t : ℝ) : foldHalf t = if t ≤ 1 / 2 then t else 1 - t := rfl

/-- On $(-\infty, 1/2]$, `foldHalf t = t`. -/
theorem foldHalf_of_le {t : ℝ} (ht : t ≤ 1 / 2) : foldHalf t = t :=
  ite_eq_left_iff.mpr fun h ↦ (h ht).elim

/-- On $(1/2, \infty)$, `foldHalf t = 1 - t`. -/
theorem foldHalf_of_gt {t : ℝ} (ht : 1 / 2 < t) : foldHalf t = 1 - t :=
  ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ht h).elim

/-- Symmetry `foldHalf (1 - t) = foldHalf t`. -/
@[simp]
theorem foldHalf_one_sub (t : ℝ) : foldHalf (1 - t) = foldHalf t := by
  rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
  · rw [foldHalf_of_le hlt.le, foldHalf_of_gt (by linarith)]; ring
  · norm_num [foldHalf_def]
  · rw [foldHalf_of_gt hgt, foldHalf_of_le (by linarith)]

/-- `foldHalf` maps $[0, 1]$ into $[0, 1/2]$. -/
theorem foldHalf_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    foldHalf t ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  rcases le_or_gt t (1 / 2) with hle | hgt
  · rw [foldHalf_of_le hle]; exact ⟨ht0, hle⟩
  · rw [foldHalf_of_gt hgt]; exact ⟨by linarith, by linarith⟩

/-- Measurability of `foldHalf`. -/
theorem measurable_foldHalf : Measurable foldHalf :=
  measurable_id.ite measurableSet_Iic (measurable_const.sub measurable_id)

/-- The cosine parameterization $\phi \mapsto -2\cos(2\pi\phi)$ mapping $[0, 1/2]$ onto
$[-2, 2]$. -/
noncomputable def cosParam (ϕ : ℝ) : ℝ := -2 * Real.cos (2 * Real.pi * ϕ)

/-- Definitional unfolding of `cosParam`. -/
theorem cosParam_def (ϕ : ℝ) : cosParam ϕ = -2 * Real.cos (2 * Real.pi * ϕ) := rfl

/-- Symmetry `cosParam (1 - ϕ) = cosParam ϕ`. -/
@[simp]
theorem cosParam_one_sub (ϕ : ℝ) : cosParam (1 - ϕ) = cosParam ϕ := by
  simp only [cosParam_def]
  have h : 2 * Real.pi * (1 - ϕ) = 2 * Real.pi - 2 * Real.pi * ϕ := by ring
  rw [h, Real.cos_two_pi_sub]

/-- Compatibility `cosParam (foldHalf ϕ) = cosParam ϕ`. -/
@[simp]
theorem cosParam_foldHalf (ϕ : ℝ) : cosParam (foldHalf ϕ) = cosParam ϕ := by
  rcases le_or_gt ϕ (1 / 2) with hle | hgt
  · rw [foldHalf_of_le hle]
  · rw [foldHalf_of_gt hgt, cosParam_one_sub]

/-- `cosParam` is strictly increasing on $[0, 1/2]$. -/
theorem strictMonoOn_cosParam : StrictMonoOn cosParam (Set.Icc (0 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy; have hpi := Real.pi_pos; simp only [cosParam_def]
  have hx' : 2 * Real.pi * x ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨mul_nonneg (mul_nonneg (by norm_num) hpi.le) hx.1, by nlinarith [hx.2]⟩
  have hy' : 2 * Real.pi * y ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨mul_nonneg (mul_nonneg (by norm_num) hpi.le) hy.1, by nlinarith [hy.2]⟩
  have hcos : Real.cos (2 * Real.pi * y) < Real.cos (2 * Real.pi * x) :=
    Real.strictAntiOn_cos hx' hy' (mul_lt_mul_of_pos_left hxy Real.two_pi_pos)
  linarith

/-- `cosParam` is injective on $(0, 1/2)$. -/
theorem injOn_cosParam_Ioo : Set.InjOn cosParam (Set.Ioo (0 : ℝ) (1 / 2)) :=
  (strictMonoOn_cosParam.mono Ioo_subset_Icc_self).injOn

/-- Derivative $\frac{d}{d\phi}(-2\cos(2\pi\phi)) = 4\pi\sin(2\pi\phi)$. -/
theorem hasDerivAt_cosParam (ϕ : ℝ) :
    HasDerivAt cosParam (4 * Real.pi * Real.sin (2 * Real.pi * ϕ)) ϕ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) ϕ := by
    simpa using (hasDerivAt_id ϕ).const_mul (2 * Real.pi)
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * Real.pi * t))
      (-Real.sin (2 * Real.pi * ϕ) * (2 * Real.pi)) ϕ :=
    (Real.hasDerivAt_cos (2 * Real.pi * ϕ)).comp ϕ hlin
  have hmul : HasDerivAt (fun t : ℝ ↦ -2 * Real.cos (2 * Real.pi * t))
      (-2 * (-Real.sin (2 * Real.pi * ϕ) * (2 * Real.pi))) ϕ := hcos.const_mul (-2 : ℝ)
  convert hmul using 1
  · ext y; dsimp only [cosParam]
  · ring

private lemma sqrt_four_sub_cosParam_sq {ϕ : ℝ} (h0 : 0 ≤ ϕ) (h1 : ϕ ≤ 1 / 2) :
    Real.sqrt (4 - cosParam ϕ ^ 2) = 2 * Real.sin (2 * Real.pi * ϕ) := by
  have hpi := Real.pi_pos
  have hsin_nonneg : 0 ≤ Real.sin (2 * Real.pi * ϕ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg (mul_nonneg (by norm_num) hpi.le) h0) (by nlinarith)
  have hid : 4 - cosParam ϕ ^ 2 = (2 * Real.sin (2 * Real.pi * ϕ)) ^ 2 := by
    simp only [cosParam_def]
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * ϕ)
    have hc : (-2 * Real.cos (2 * Real.pi * ϕ)) ^ 2 = 4 * Real.cos (2 * Real.pi * ϕ) ^ 2 := by ring
    have hs : (2 * Real.sin (2 * Real.pi * ϕ)) ^ 2 = 4 * Real.sin (2 * Real.pi * ϕ) ^ 2 := by ring
    linarith
  rw [hid, Real.sqrt_sq (mul_nonneg (by norm_num) hsin_nonneg)]

private lemma volume_Icc_inter_Ioo_eq {S J : Set ℝ}
    (hS_sub : S ⊆ Set.Icc (0 : ℝ) (1 / 2)) (hJ : Set.Ioo (0 : ℝ) (1 / 2) ⊆ J) :
    volume (S ∩ J) = volume S := by
  refine le_antisymm (measure_mono inter_subset_left) ?_
  have hsub : S ⊆ (S ∩ J) ∪ {(0 : ℝ), (1 / 2 : ℝ)} := fun t ht ↦ by
    rcases eq_or_lt_of_le (hS_sub ht).1 with rfl | h0
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_lt_of_le (hS_sub ht).2 with rfl | h1
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨ht, hJ ⟨h0, h1⟩⟩
  have hpair : volume ({(0 : ℝ), (1 / 2 : ℝ)} : Set ℝ) = 0 :=
    (Set.toFinite ({(0 : ℝ), (1 / 2 : ℝ)} : Set ℝ)).measure_zero volume
  calc volume S ≤ volume ((S ∩ J) ∪ {(0 : ℝ), (1 / 2 : ℝ)}) := measure_mono hsub
    _ ≤ volume (S ∩ J) + volume ({(0 : ℝ), (1 / 2 : ℝ)} : Set ℝ) := measure_union_le _ _
    _ = volume (S ∩ J) := by rw [hpair, add_zero]

private lemma volume_Ico_inter_preimage_foldHalf {S : Set ℝ} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ Set.Icc (0 : ℝ) (1 / 2)) :
    volume (Set.Ico (0 : ℝ) 1 ∩ foldHalf ⁻¹' S) = 2 * volume S := by
  have hsplit : Set.Ico (0 : ℝ) 1 ∩ foldHalf ⁻¹' S =
      (S ∩ Set.Ico 0 (1 / 2)) ∪ ((fun u ↦ 1 - u) ⁻¹' (S ∩ Set.Ioc 0 (1 / 2))) := by
    ext t; simp only [mem_inter_iff, mem_Ico, mem_preimage, mem_union, mem_Ioc]
    constructor
    · rintro ⟨⟨ht0, ht1⟩, htS⟩
      rcases le_or_gt t (1 / 2) with hle | hgt
      · rw [foldHalf_of_le hle] at htS
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inr ⟨by convert htS using 1; norm_num, by norm_num, by norm_num⟩
        · exact Or.inl ⟨htS, ht0, hlt⟩
      · rw [foldHalf_of_gt hgt] at htS; exact Or.inr ⟨htS, by linarith, by linarith⟩
    · rintro (⟨htS, ht0, hlt⟩ | ⟨htS, hu0, hu1⟩)
      · exact ⟨⟨ht0, by linarith⟩, by rwa [foldHalf_of_le hlt.le]⟩
      · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        have htS' : foldHalf (1 - t) ∈ S := by rwa [foldHalf_of_le hu1]
        rwa [foldHalf_one_sub] at htS'
  have hdisj : Disjoint (S ∩ Set.Ico (0 : ℝ) (1 / 2))
      ((fun u ↦ 1 - u) ⁻¹' (S ∩ Set.Ioc 0 (1 / 2))) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [ht1.2.2, ht2.2.2]
  rw [hsplit, measure_union hdisj
    ((measurable_const.sub measurable_id) (hS_meas.inter measurableSet_Ioc)),
    (Measure.measurePreserving_sub_left volume (1 : ℝ)).measure_preimage
      (hS_meas.inter measurableSet_Ioc).nullMeasurableSet,
    volume_Icc_inter_Ioo_eq hS_sub Ioo_subset_Ico_self,
    volume_Icc_inter_Ioo_eq hS_sub Ioo_subset_Ioc_self, two_mul]

/-- For measurable $S \subseteq [0, 1/2]$, the circle points whose canonical $[0, 1)$
representative folds into $S$ have Haar `volume` equal to $2\,\mathrm{vol}(S)$. -/
theorem volume_preimage_foldHalf_subset {S : Set ℝ} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ Set.Icc (0 : ℝ) (1 / 2)) :
    (volume : Measure UnitAddCircle)
      {x : UnitAddCircle | foldHalf (AddCircle.equivIco (1 : ℝ) 0 x : ℝ) ∈ S} = 2 * volume S := by
  let e : UnitAddCircle → ℝ := fun x ↦ (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)
  have he_meas : Measurable e :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
  have hmap : (volume : Measure UnitAddCircle).map e = volume.restrict (Set.Ico (0 : ℝ) 1) := by
    simpa [e] using AddCircle.map_coe_equivIco_volume (T := (1 : ℝ)) 0
  rw [show {x : UnitAddCircle | foldHalf (e x) ∈ S} = e ⁻¹' (foldHalf ⁻¹' S) from rfl,
    ← Measure.map_apply he_meas (measurable_foldHalf hS_meas), hmap,
    Measure.restrict_apply (measurable_foldHalf hS_meas), Set.inter_comm]
  exact volume_Ico_inter_preimage_foldHalf hS_meas hS_sub

/-- For $0 \le u \le v \le 1/2$, the circle points whose canonical $[0, 1)$ representative folds
into $[u, v]$ have Haar `volume` equal to $2(v - u)$. -/
theorem volume_preimage_foldHalf_Icc {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1 / 2) :
    (volume : Measure UnitAddCircle)
      {x : UnitAddCircle | foldHalf (AddCircle.equivIco (1 : ℝ) 0 x : ℝ) ∈ Set.Icc u v} =
      ENNReal.ofReal (2 * (v - u)) := by
  rw [volume_preimage_foldHalf_subset measurableSet_Icc (Set.Icc_subset_Icc hu hv),
    Real.volume_Icc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]

/-- Canonical $[0, 1)^2$ coordinate representative of a point on `UnitAddTorus (Fin 2)`. -/
noncomputable def torusCoord2 (x : UnitAddTorus (Fin 2)) : ℝ × ℝ :=
  ((AddCircle.equivIco (1 : ℝ) 0 (x 0) : ℝ), (AddCircle.equivIco (1 : ℝ) 0 (x 1) : ℝ))

/-- Coordinatewise $2$-to-$1$ folding map on $\mathbb{R}^2$. -/
def foldHalf2 (p : ℝ × ℝ) : ℝ × ℝ := (foldHalf p.1, foldHalf p.2)

/-- Coordinatewise cosine parameterization $(\phi_1, \phi_2) \mapsto (-2\cos(2\pi\phi_1),
-2\cos(2\pi\phi_2))$ on $\mathbb{R}^2$. -/
noncomputable def cosParam2 (p : ℝ × ℝ) : ℝ × ℝ := (cosParam p.1, cosParam p.2)

private lemma measurable_torusCoord2 : Measurable torusCoord2 := by
  have he : Measurable fun z : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 z : ℝ) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
  exact (he.comp (measurable_pi_apply 0)).prodMk (he.comp (measurable_pi_apply 1))

private lemma measurable_foldHalf2 : Measurable foldHalf2 :=
  (measurable_foldHalf.comp measurable_fst).prodMk (measurable_foldHalf.comp measurable_snd)

private lemma map_torusCoord2_volume :
    (volume : Measure (UnitAddTorus (Fin 2))).map torusCoord2 =
      volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) := by
  have hprod : (volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1)) =
      volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) := by
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [Measure.restrict_apply hs, Measure.restrict_apply ht, Measure.restrict_apply (hs.prod ht),
      Measure.volume_eq_prod, Set.prod_inter_prod, Measure.prod_prod]
  rw [← hprod]; refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  let e : UnitAddCircle → ℝ := fun z ↦ (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
  have he_meas : Measurable e :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
  have hmap : (volume : Measure UnitAddCircle).map e = volume.restrict (Set.Ico (0 : ℝ) 1) := by
    simpa [e] using AddCircle.map_coe_equivIco_volume (T := (1 : ℝ)) 0
  let S : Fin 2 → Set UnitAddCircle := ![e ⁻¹' s, e ⁻¹' t]
  have hpre : torusCoord2 ⁻¹' (s ×ˢ t) = Set.pi Set.univ S := by
    ext x; simp only [mem_preimage, mem_prod, torusCoord2, e, Set.mem_pi, mem_univ,
      forall_true_left, Fin.forall_fin_two, S, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  rw [Measure.map_apply measurable_torusCoord2 (hs.prod ht), hpre, volume_pi, Measure.pi_pi,
    Fin.prod_univ_two]
  simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ← Measure.map_apply he_meas hs, ← Measure.map_apply he_meas ht, hmap]

private lemma volume_sdiff_Ioo_sq_eq_zero {E2 : Set (ℝ × ℝ)}
    (hE_sub : E2 ⊆ Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2)) :
    volume (E2 \ (Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) (1 / 2))) = 0 := by
  let bnd : Set (ℝ × ℝ) :=
    ({(0 : ℝ), (1 / 2 : ℝ)} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {(0 : ℝ), (1 / 2 : ℝ)})
  have hsub : E2 \ (Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) (1 / 2)) ⊆ bnd := by
    rintro p ⟨hpE, hpQ⟩; have hpIcc := hE_sub hpE
    simp only [mem_prod, mem_Ioo, not_and] at hpQ
    by_cases hp1 : 0 < p.1 ∧ p.1 < 1 / 2
    · refine Or.inr ⟨trivial, ?_⟩
      rcases eq_or_lt_of_le hpIcc.2.1 with h0 | h0
      · exact Or.inl h0.symm
      · exact Or.inr (le_antisymm hpIcc.2.2 (not_lt.mp (hpQ hp1 h0)))
    · refine Or.inl ⟨?_, trivial⟩
      rcases eq_or_lt_of_le hpIcc.1.1 with h0 | h0
      · exact Or.inl h0.symm
      · exact Or.inr (le_antisymm hpIcc.1.2 (not_lt.mp fun h ↦ hp1 ⟨h0, h⟩))
  have hpair : volume ({(0 : ℝ), (1 / 2 : ℝ)} : Set ℝ) = 0 :=
    (Set.toFinite ({(0 : ℝ), (1 / 2 : ℝ)} : Set ℝ)).measure_zero volume
  refine measure_mono_null hsub (nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans_eq ?_))
  simp only [Measure.volume_eq_prod, Measure.prod_prod, hpair, zero_mul, mul_zero, add_zero]

private lemma volume_inter_box_eq {E2 : Set (ℝ × ℝ)} {J₁ J₂ : Set ℝ}
    (hE_sub : E2 ⊆ Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2))
    (hJ₁ : Set.Ioo (0 : ℝ) (1 / 2) ⊆ J₁) (hJ₂ : Set.Ioo (0 : ℝ) (1 / 2) ⊆ J₂) :
    volume (E2 ∩ (J₁ ×ˢ J₂)) = volume E2 := by
  refine le_antisymm (measure_mono inter_subset_left) ?_
  have hsub : E2 ⊆ (E2 ∩ (J₁ ×ˢ J₂)) ∪
      (E2 \ (Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) (1 / 2))) := fun p hp ↦ by
    by_cases hpQ : p ∈ Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) (1 / 2)
    · exact Or.inl ⟨hp, hJ₁ hpQ.1, hJ₂ hpQ.2⟩
    · exact Or.inr ⟨hp, hpQ⟩
  calc volume E2 ≤ volume ((E2 ∩ (J₁ ×ˢ J₂)) ∪
        (E2 \ (Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) (1 / 2)))) := measure_mono hsub
    _ ≤ volume (E2 ∩ (J₁ ×ˢ J₂)) +
        volume (E2 \ (Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) (1 / 2))) :=
      measure_union_le _ _
    _ = volume (E2 ∩ (J₁ ×ˢ J₂)) := by rw [volume_sdiff_Ioo_sq_eq_zero hE_sub, add_zero]

private lemma volume_quadrant_inter_foldHalf2 {E : Set (ℝ × ℝ)} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2)) (b₁ b₂ : Bool) :
    volume (((if b₁ then Set.Ico (1 / 2) 1 else Set.Ico (0 : ℝ) (1 / 2)) ×ˢ
      (if b₂ then Set.Ico (1 / 2) 1 else Set.Ico (0 : ℝ) (1 / 2))) ∩ foldHalf2 ⁻¹' E) =
      volume E := by
  let f₁ : ℝ → ℝ := if b₁ then fun u ↦ 1 - u else id
  let f₂ : ℝ → ℝ := if b₂ then fun u ↦ 1 - u else id
  let J₁ : Set ℝ := if b₁ then Set.Ioc (0 : ℝ) (1 / 2) else Set.Ico (0 : ℝ) (1 / 2)
  let J₂ : Set ℝ := if b₂ then Set.Ioc (0 : ℝ) (1 / 2) else Set.Ico (0 : ℝ) (1 / 2)
  have hmp : MeasurePreserving (fun p : ℝ × ℝ ↦ (f₁ p.1, f₂ p.2)) volume volume := by
    refine MeasurePreserving.prod ?_ ?_
    · cases b₁
      · exact MeasurePreserving.id volume
      · exact Measure.measurePreserving_sub_left volume (1 : ℝ)
    · cases b₂
      · exact MeasurePreserving.id volume
      · exact Measure.measurePreserving_sub_left volume (1 : ℝ)
  have hcoord (b : Bool) (t : ℝ) :
      t ∈ (if b then Set.Ico (1 / 2) 1 else Set.Ico (0 : ℝ) (1 / 2)) ↔
        (if b then fun u ↦ 1 - u else id) t ∈
          (if b then Set.Ioc (0 : ℝ) (1 / 2) else Set.Ico (0 : ℝ) (1 / 2)) := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_Ico, mem_Ioc, id_eq];
      exact ⟨fun h ↦ ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩,
        fun h ↦ ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩⟩
  have hfold (b : Bool) {t : ℝ}
      (ht : t ∈ (if b then Set.Ico (1 / 2) 1 else Set.Ico (0 : ℝ) (1 / 2))) :
      foldHalf t = (if b then fun u ↦ 1 - u else id) t := by
    cases b
    · exact foldHalf_of_le (by simpa using ht.2.le)
    · simp only [↓reduceIte, mem_Ico] at ht
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · norm_num [foldHalf_def]
      · exact foldHalf_of_gt hgt
  have hpre_eq : ((if b₁ then Set.Ico (1 / 2) 1 else Set.Ico (0 : ℝ) (1 / 2)) ×ˢ
      (if b₂ then Set.Ico (1 / 2) 1 else Set.Ico (0 : ℝ) (1 / 2))) ∩ foldHalf2 ⁻¹' E =
      (fun p : ℝ × ℝ ↦ (f₁ p.1, f₂ p.2)) ⁻¹' (E ∩ (J₁ ×ˢ J₂)) := by
    ext p; simp only [mem_inter_iff, mem_prod, mem_preimage, foldHalf2, f₁, f₂, J₁, J₂]
    refine ⟨fun ⟨⟨h1, h2⟩, hpE⟩ ↦ ⟨?_, (hcoord b₁ p.1).mp h1, (hcoord b₂ p.2).mp h2⟩,
      fun ⟨hpE, j1, j2⟩ ↦ ⟨⟨(hcoord b₁ p.1).mpr j1, (hcoord b₂ p.2).mpr j2⟩, ?_⟩⟩
    · rwa [← hfold b₁ h1, ← hfold b₂ h2]
    · rwa [hfold b₁ ((hcoord b₁ p.1).mpr j1), hfold b₂ ((hcoord b₂ p.2).mpr j2)]
  have hJ_meas : MeasurableSet (J₁ ×ˢ J₂) :=
    (by cases b₁ <;> simp [J₁] : MeasurableSet J₁).prod
      (by cases b₂ <;> simp [J₂] : MeasurableSet J₂)
  rw [hpre_eq, hmp.measure_preimage (hE_meas.inter hJ_meas).nullMeasurableSet]
  refine volume_inter_box_eq hE_sub ?_ ?_
  · cases b₁ <;> simp [J₁, Ioo_subset_Ico_self, Ioo_subset_Ioc_self]
  · cases b₂ <;> simp [J₂, Ioo_subset_Ico_self, Ioo_subset_Ioc_self]

/-- For any measurable $E \subseteq [0, 1/2]^2$, its symmetric $4$-fold lift on
`UnitAddTorus (Fin 2)` has Haar `volume` equal to $4\,\mathrm{vol}(E)$. -/
theorem volume_torus_symmetric_subset_eq_four_mul {E : Set (ℝ × ℝ)} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2)) :
    (volume : Measure (UnitAddTorus (Fin 2)))
      {x : UnitAddTorus (Fin 2) | foldHalf2 (torusCoord2 x) ∈ E} = 4 * volume E := by
  let I₀ : Set ℝ := Set.Ico (0 : ℝ) (1 / 2)
  let I₁ : Set ℝ := Set.Ico (1 / 2) 1
  have hI_union : Set.Ico (0 : ℝ) 1 = I₀ ∪ I₁ :=
    (Set.Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)).symm
  have hI_disj : Disjoint I₀ I₁ :=
    Set.disjoint_left.mpr fun _ h0 h1 ↦ by linarith [h0.2, h1.1]
  have hpart : (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) ∩ foldHalf2 ⁻¹' E =
      (((I₀ ×ˢ I₀) ∩ foldHalf2 ⁻¹' E) ∪ ((I₀ ×ˢ I₁) ∩ foldHalf2 ⁻¹' E)) ∪
      (((I₁ ×ˢ I₀) ∩ foldHalf2 ⁻¹' E) ∪ ((I₁ ×ˢ I₁) ∩ foldHalf2 ⁻¹' E)) := by
    rw [hI_union, Set.union_prod, Set.prod_union, Set.prod_union, Set.union_inter_distrib_right,
      Set.union_inter_distrib_right, Set.union_inter_distrib_right]
  have hdisj_outer : Disjoint
      (((I₀ ×ˢ I₀) ∩ foldHalf2 ⁻¹' E) ∪ ((I₀ ×ˢ I₁) ∩ foldHalf2 ⁻¹' E))
      (((I₁ ×ˢ I₀) ∩ foldHalf2 ⁻¹' E) ∪ ((I₁ ×ˢ I₁) ∩ foldHalf2 ⁻¹' E)) :=
    Disjoint.mono
      (Set.union_subset_union inter_subset_left inter_subset_left)
      (Set.union_subset_union inter_subset_left inter_subset_left)
      (Disjoint.union_left
        (Disjoint.union_right (hI_disj.set_prod_left I₀ I₀) (hI_disj.set_prod_left I₀ I₁))
        (Disjoint.union_right (hI_disj.set_prod_left I₁ I₀) (hI_disj.set_prod_left I₁ I₁)))
  rw [show {x : UnitAddTorus (Fin 2) | foldHalf2 (torusCoord2 x) ∈ E} =
      torusCoord2 ⁻¹' (foldHalf2 ⁻¹' E) from rfl,
    ← Measure.map_apply measurable_torusCoord2 (measurable_foldHalf2 hE_meas),
    map_torusCoord2_volume, Measure.restrict_apply (measurable_foldHalf2 hE_meas),
    Set.inter_comm, hpart,
    measure_union hdisj_outer
      (((measurableSet_Ico.prod measurableSet_Ico).inter (measurable_foldHalf2 hE_meas)).union
        ((measurableSet_Ico.prod measurableSet_Ico).inter (measurable_foldHalf2 hE_meas))),
    measure_union ((hI_disj.set_prod_right I₀ I₀).mono inter_subset_left inter_subset_left)
      ((measurableSet_Ico.prod measurableSet_Ico).inter (measurable_foldHalf2 hE_meas)),
    measure_union ((hI_disj.set_prod_right I₁ I₁).mono inter_subset_left inter_subset_left)
      ((measurableSet_Ico.prod measurableSet_Ico).inter (measurable_foldHalf2 hE_meas))]
  have h00 : volume ((I₀ ×ˢ I₀) ∩ foldHalf2 ⁻¹' E) = volume E :=
    volume_quadrant_inter_foldHalf2 hE_meas hE_sub false false
  have h01 : volume ((I₀ ×ˢ I₁) ∩ foldHalf2 ⁻¹' E) = volume E :=
    volume_quadrant_inter_foldHalf2 hE_meas hE_sub false true
  have h10 : volume ((I₁ ×ˢ I₀) ∩ foldHalf2 ⁻¹' E) = volume E :=
    volume_quadrant_inter_foldHalf2 hE_meas hE_sub true false
  have h11 : volume ((I₁ ×ˢ I₁) ∩ foldHalf2 ⁻¹' E) = volume E :=
    volume_quadrant_inter_foldHalf2 hE_meas hE_sub true true
  rw [h00, h01, h10, h11]
  calc volume E + volume E + (volume E + volume E)
      = 2 * volume E + 2 * volume E := by rw [two_mul]
    _ = (2 + 2) * volume E := by rw [add_mul]
    _ = 4 * volume E := by norm_num

/-- For $0 \le u_1 \le v_1 \le 1/2$ and $0 \le u_2 \le v_2 \le 1/2$, the symmetric $4$-fold lift
of $[u_1, v_1] \times [u_2, v_2]$ on `UnitAddTorus (Fin 2)` has Haar `volume` equal to
$4(v_1 - u_1)(v_2 - u_2)$. -/
theorem volume_torus_symmetric_box_eq_four_mul {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : 0 ≤ u₁) (huv₁ : u₁ ≤ v₁)
    (hv₁ : v₁ ≤ 1 / 2) (hu₂ : 0 ≤ u₂) (hv₂ : v₂ ≤ 1 / 2) :
    (volume : Measure (UnitAddTorus (Fin 2)))
      {x : UnitAddTorus (Fin 2) | foldHalf2 (torusCoord2 x) ∈ Set.Icc u₁ v₁ ×ˢ Set.Icc u₂ v₂} =
      ENNReal.ofReal (4 * (v₁ - u₁) * (v₂ - u₂)) := by
  rw [volume_torus_symmetric_subset_eq_four_mul (measurableSet_Icc.prod measurableSet_Icc)
    (Set.prod_mono (Set.Icc_subset_Icc hu₁ hv₁) (Set.Icc_subset_Icc hu₂ hv₂)),
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr huv₁),
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), mul_assoc]

private def cosParam2Deriv (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((4 * Real.pi * Real.sin (2 * Real.pi * p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((4 * Real.pi * Real.sin (2 * Real.pi * p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma hasFDerivAt_cosParam2 (p : ℝ × ℝ) : HasFDerivAt cosParam2 (cosParam2Deriv p) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ cosParam q.1)
      ((4 * Real.pi * Real.sin (2 * Real.pi * p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    rw [← Function.comp_def]
    convert (hasDerivAt_cosParam p.1).hasFDerivAt.comp p
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt using 1
    exact ContinuousLinearMap.ext fun q ↦ by simp [smul_eq_mul, mul_comm]
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ cosParam q.2)
      ((4 * Real.pi * Real.sin (2 * Real.pi * p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    rw [← Function.comp_def]
    convert (hasDerivAt_cosParam p.2).hasFDerivAt.comp p
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt using 1
    exact ContinuousLinearMap.ext fun q ↦ by simp [smul_eq_mul, mul_comm]
  exact h1.prodMk h2

private lemma det_cosParam2Deriv (p : ℝ × ℝ) :
    (cosParam2Deriv p).det =
      (4 * Real.pi * Real.sin (2 * Real.pi * p.1)) *
        (4 * Real.pi * Real.sin (2 * Real.pi * p.2)) := by
  have heq : (cosParam2Deriv p : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
      ((4 * Real.pi * Real.sin (2 * Real.pi * p.1)) • LinearMap.id).prodMap
        ((4 * Real.pi * Real.sin (2 * Real.pi * p.2)) • LinearMap.id) :=
    LinearMap.ext fun q ↦ by simp [cosParam2Deriv]
  rw [ContinuousLinearMap.det, heq, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul]
  simp

/-- **Pushforward measure identity (`SalemParryFRev.tex:709–728`)**: for any measurable
$E \subseteq [0, 1/2]^2$, the Haar `volume` of its symmetric $4$-fold lift on `UnitAddTorus (Fin 2)`
equals
$$\frac{1}{\pi^2}\iint_{\Phi(E)} \frac{d\alpha_1\,d\alpha_2}{\sqrt{(4-\alpha_1^2)(4-\alpha_2^2)}}$$
where $\Phi(\phi_1, \phi_2) = (-2\cos(2\pi\phi_1), -2\cos(2\pi\phi_2))$. -/
theorem volume_torus_symmetric_subset_eq_lintegral_cosParam {E : Set (ℝ × ℝ)}
    (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2)) :
    (volume : Measure (UnitAddTorus (Fin 2)))
      {x : UnitAddTorus (Fin 2) | foldHalf2 (torusCoord2 x) ∈ E} =
      ENNReal.ofReal (1 / Real.pi ^ 2) *
        ∫⁻ α in cosParam2 '' E,
          ENNReal.ofReal (1 / Real.sqrt ((4 - α.1 ^ 2) * (4 - α.2 ^ 2))) := by
  have hhaar : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  let Q : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) (1 / 2)
  let E₀ : Set (ℝ × ℝ) := E ∩ Q
  have hE₀_meas : MeasurableSet E₀ := hE_meas.inter (measurableSet_Ioo.prod measurableSet_Ioo)
  have hvolE₀ : volume E₀ = volume E := volume_inter_box_eq hE_sub Subset.rfl Subset.rfl
  have hdiff_null : volume (E \ E₀) = 0 := by
    rw [show E \ E₀ = E \ Q by simp [E₀]]; exact volume_sdiff_Ioo_sq_eq_zero hE_sub
  have himg_null : volume (cosParam2 '' (E \ E₀)) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun p _ ↦ (hasFDerivAt_cosParam2 p).differentiableAt.differentiableWithinAt) hdiff_null
  have hae_img : cosParam2 '' E =ᵐ[volume] cosParam2 '' E₀ := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null ?_ himg_null, ?_⟩
    · rintro _ ⟨⟨p, hpE, rfl⟩, hpE₀⟩; exact ⟨p, ⟨hpE, fun h ↦ hpE₀ ⟨p, h, rfl⟩⟩, rfl⟩
    · rw [Set.sdiff_eq_empty.mpr (image_mono inter_subset_left), measure_empty]
  have hinj : Set.InjOn cosParam2 E₀ := fun p hp q hq hpq ↦ Prod.ext
    (injOn_cosParam_Ioo hp.2.1 hq.2.1 (congrArg Prod.fst hpq))
    (injOn_cosParam_Ioo hp.2.2 hq.2.2 (congrArg Prod.snd hpq))
  rw [volume_torus_symmetric_subset_eq_four_mul hE_meas hE_sub, setLIntegral_congr hae_img,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul (E := ℝ × ℝ) (μ := volume) hE₀_meas
      (fun p _ ↦ (hasFDerivAt_cosParam2 p).hasFDerivWithinAt) hinj]
  have hcongr : Set.EqOn
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal |(cosParam2Deriv p).det| *
        ENNReal.ofReal (1 / Real.sqrt ((4 - (cosParam2 p).1 ^ 2) * (4 - (cosParam2 p).2 ^ 2))))
      (fun _ ↦ ENNReal.ofReal (4 * Real.pi ^ 2)) E₀ := by
    intro p hp; dsimp only; have hpQ : p ∈ Q := hp.2; have hpi := Real.pi_pos
    have hs1 : 0 < Real.sin (2 * Real.pi * p.1) :=
      Real.sin_pos_of_pos_of_lt_pi
        (mul_pos (mul_pos (by norm_num) hpi) hpQ.1.1) (by nlinarith [hpQ.1.2])
    have hs2 : 0 < Real.sin (2 * Real.pi * p.2) :=
      Real.sin_pos_of_pos_of_lt_pi
        (mul_pos (mul_pos (by norm_num) hpi) hpQ.2.1) (by nlinarith [hpQ.2.2])
    have hdet : |(cosParam2Deriv p).det| =
        (4 * Real.pi * Real.sin (2 * Real.pi * p.1)) *
          (4 * Real.pi * Real.sin (2 * Real.pi * p.2)) := by
      rw [det_cosParam2Deriv, abs_of_pos (by positivity)]
    have hsq1 := sqrt_four_sub_cosParam_sq hpQ.1.1.le hpQ.1.2.le
    have hsq2 := sqrt_four_sub_cosParam_sq hpQ.2.1.le hpQ.2.2.le
    have hsqrt : Real.sqrt ((4 - (cosParam2 p).1 ^ 2) * (4 - (cosParam2 p).2 ^ 2)) =
        4 * Real.sin (2 * Real.pi * p.1) * Real.sin (2 * Real.pi * p.2) := by
      dsimp only [cosParam2]
      have hc1 : cosParam p.1 ^ 2 = 4 * Real.cos (2 * Real.pi * p.1) ^ 2 := by
        simp [cosParam_def]; ring
      rw [Real.sqrt_mul (by nlinarith [Real.cos_sq_le_one (2 * Real.pi * p.1)]), hsq1, hsq2]; ring
    rw [hdet, hsqrt, ← ENNReal.ofReal_mul (by positivity)]; congr 1
    calc (4 * Real.pi * Real.sin (2 * Real.pi * p.1)) *
          (4 * Real.pi * Real.sin (2 * Real.pi * p.2)) *
          (1 / (4 * Real.sin (2 * Real.pi * p.1) * Real.sin (2 * Real.pi * p.2)))
        = (4 * Real.pi ^ 2) *
            ((4 * Real.sin (2 * Real.pi * p.1) * Real.sin (2 * Real.pi * p.2)) /
              (4 * Real.sin (2 * Real.pi * p.1) * Real.sin (2 * Real.pi * p.2))) := by ring
      _ = 4 * Real.pi ^ 2 := by
          rw [div_self (mul_ne_zero (mul_ne_zero (by norm_num) hs1.ne') hs2.ne'), mul_one]
  rw [setLIntegral_congr_fun hE₀_meas hcongr, setLIntegral_const, hvolE₀, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  have hfour : (1 / Real.pi ^ 2) * (4 * Real.pi ^ 2) = 4 := by field_simp [Real.pi_ne_zero]
  rw [hfour, ENNReal.ofReal_ofNat]

end CosinePushforward

end

end Papers.arxiv_2206_06675
