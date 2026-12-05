module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod F. Lev, Ilya D. Shkredov, "The
   popularity gap", arXiv:2210.09614, https://arxiv.org/abs/2210.09614. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2210_09614.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Continuous Autoconvolution and Popularity Gap (`arXiv:2210.09614v1`, Section 7)

Formalization of Section 7 (`\label{s:fan}`) and Theorem 6 (`\label{t:fan}`, `\label{f:f_sup}`) of
Vsevolod F. Lev and Ilya D. Shkredov, *"The popularity gap"* (`arXiv:2210.09614v1`), under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.09614».autoConv`: autoconvolution $(f \circ f)(x) = \int f(t) f(x + t)\,dt$.
* `Papers.«arxiv-2210.09614».higherAutoConv`: continuous higher-order correlation
  $R^{(k+1)}_f(x_1, \dots, x_k) = \int_{\mathbb{R}} f(t) \prod_{i=1}^k f(t + x_i)\,dt$.
* `Papers.«arxiv-2210.09614».volume_cube_diff_unit`: Lebesgue measure of the restricted cube
  $T^{(k)}_{[-1,1]}([-1,1]) = \{x \in [-1,1]^k : x_i - x_j \in [-1,1]\}$ equals $k + 1$.
* `Papers.«arxiv-2210.09614».integral_pow_le_mul_integral_autoConv_pow`: continuous Cauchy–Schwarz
  energy inequality $(\int f)^{2k+2} \le (k+1) \int (f \circ f)^{k+1}$.
* `Papers.«arxiv-2210.09614».sSup_autoConv_div_sq_ge`: Theorem 6 (`\label{t:fan}`,
  `\label{f:f_sup}`), lower bounding $\sup_{x \in [-1,1] \setminus [-\delta,\delta]}
  (f \circ f)(x) / \|f\|_1^2$ for nonnegative functions supported on $[0, 1]$.

## Source correspondence

* Section 1 (`\label{t:fan}`, `\label{f:f_sup}`): `autoConv`, `sSup_autoConv_div_sq_ge`.
* Section 7 (`\label{s:fan}`, `\label{f:basic_f}`): `higherAutoConv`, `volume_cube_diff_unit`,
  `integral_pow_le_mul_integral_autoConv_pow`, `sSup_autoConv_div_sq_ge`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2210_09614

section AutoConv

/-- Continuous autoconvolution $(f \circ f)(x) = \int_{\mathbb{R}} f(t) f(x + t)\,dt$. -/
noncomputable def autoConv (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t : ℝ, f t * f (x + t)

/-- Unfolding lemma for `autoConv`. -/
theorem autoConv_def (f : ℝ → ℝ) (x : ℝ) :
    autoConv f x = ∫ t : ℝ, f t * f (x + t) :=
  rfl

/-- Nonnegativity of `autoConv f` for pointwise nonnegative `f`. -/
theorem autoConv_nonneg {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (x : ℝ) :
    0 ≤ autoConv f x := by
  rw [autoConv_def]
  exact integral_nonneg fun t ↦ mul_nonneg (hf t) (hf (x + t))

/-- If `Function.support f ⊆ Set.Icc (0 : ℝ) 1` and `1 < |x|`, then `autoConv f x = 0`. -/
theorem autoConv_eq_zero_of_one_lt_abs {f : ℝ → ℝ}
    (hsupp : Function.support f ⊆ Set.Icc (0 : ℝ) 1) {x : ℝ} (hx : 1 < |x|) :
    autoConv f x = 0 := by
  rw [autoConv_def]
  have hzero : ∀ t : ℝ, f t * f (x + t) = 0 := by
    intro t
    by_cases ht : f t = 0
    · simp [ht]
    · by_cases hxt : f (x + t) = 0
      · simp [hxt]
      · have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := hsupp (Function.mem_support.mpr ht)
        have hxt_mem : x + t ∈ Set.Icc (0 : ℝ) 1 := hsupp (Function.mem_support.mpr hxt)
        have habs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [ht_mem.2, hxt_mem.1],
          by linarith [ht_mem.1, hxt_mem.2]⟩
        linarith
  simp [hzero]

/-- For `Function.support f ⊆ Set.Icc (0 : ℝ) 1`, `autoConv f x` restricts to `Set.Icc 0 1`. -/
theorem autoConv_eq_setIntegral_Icc {f : ℝ → ℝ}
    (hsupp : Function.support f ⊆ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    autoConv f x = ∫ t in Set.Icc (0 : ℝ) 1, f t * f (x + t) := by
  rw [autoConv_def, ← integral_indicator measurableSet_Icc]
  congr 1 with t
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · simp [ht]
  · have hft : f t = 0 := Function.notMem_support.mp fun h ↦ ht (hsupp h)
    simp [ht, hft]

/-- Integrability of `t ↦ f t * f (x + t)` when `f` and `f ^ 2` are integrable. -/
theorem integrable_mul_shift {f : ℝ → ℝ} (hf : Integrable f)
    (hf2 : Integrable (fun t ↦ f t ^ 2)) (x : ℝ) :
    Integrable (fun t ↦ f t * f (x + t)) := by
  have hmeas : AEStronglyMeasurable (fun t ↦ f t * f (x + t)) volume :=
    hf.aestronglyMeasurable.mul (hf.comp_add_left x).aestronglyMeasurable
  have hdom : Integrable (fun t ↦ (f t ^ 2 + f (x + t) ^ 2) / 2) volume :=
    (hf2.add (hf2.comp_add_left x)).div_const 2
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hsq : 0 ≤ (|f t| - |f (x + t)|) ^ 2 := sq_nonneg _
  have habs : |f t| ^ 2 + |f (x + t)| ^ 2 = f t ^ 2 + f (x + t) ^ 2 := by
    simp [sq_abs]
  linarith

/-- Cauchy–Schwarz upper bound `autoConv f x ≤ ∫ t : ℝ, f t ^ 2`. -/
theorem autoConv_le_integral_sq {f : ℝ → ℝ} (hf : Integrable f)
    (hf2 : Integrable (fun t ↦ f t ^ 2)) (x : ℝ) :
    autoConv f x ≤ ∫ t : ℝ, f t ^ 2 := by
  rw [autoConv_def]
  have hdom : Integrable (fun t ↦ (f t ^ 2 + f (x + t) ^ 2) / 2) volume :=
    (hf2.add (hf2.comp_add_left x)).div_const 2
  calc
    ∫ t : ℝ, f t * f (x + t)
        ≤ ∫ t : ℝ, (f t ^ 2 + f (x + t) ^ 2) / 2 := by
          refine integral_mono (integrable_mul_shift hf hf2 x) hdom fun t ↦ ?_
          have hsq : 0 ≤ (f t - f (x + t)) ^ 2 := sq_nonneg _
          linarith
    _ = ((∫ t : ℝ, f t ^ 2) + ∫ t : ℝ, f (x + t) ^ 2) / 2 := by
          rw [integral_div, integral_add hf2 (hf2.comp_add_left x)]
    _ = ∫ t : ℝ, f t ^ 2 := by
          rw [integral_add_left_eq_self (fun t ↦ f t ^ 2) x]
          ring

/-- Integral identity `∫ x : ℝ, autoConv f x = (∫ t : ℝ, f t) ^ 2` for `f ∈ L¹(ℝ)`. -/
theorem integral_autoConv {f : ℝ → ℝ} (hf : Integrable f) :
    ∫ x : ℝ, autoConv f x = (∫ t : ℝ, f t) ^ 2 := by
  have hmeas2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f (p.2 + p.1)) (volume.prod volume) := by
    let f₀ := hf.aestronglyMeasurable.mk f
    obtain ⟨s, hs_sub, hs_meas, hs_vol⟩ := exists_measurable_superset_of_null
      (ae_iff.mp hf.aestronglyMeasurable.ae_eq_mk)
    refine ⟨fun p : ℝ × ℝ ↦ f₀ (p.2 + p.1),
      hf.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
        (measurable_snd.add measurable_fst), ?_⟩
    change ∀ᵐ p ∂(volume.prod volume), f (p.2 + p.1) = f₀ (p.2 + p.1)
    rw [ae_iff]
    refine measure_mono_null (t := {p : ℝ × ℝ | p.2 + p.1 ∈ s})
      (fun p (hp : ¬ f (p.2 + p.1) = f₀ (p.2 + p.1)) ↦ hs_sub hp) ?_
    have hpre : MeasurableSet {p : ℝ × ℝ | p.2 + p.1 ∈ s} :=
      hs_meas.preimage (measurable_snd.add measurable_fst)
    rw [Measure.prod_apply hpre]
    have hsec : ∀ x : ℝ, volume {a : ℝ | a + x ∈ s} = 0 := by
      intro x
      change volume ((fun a : ℝ ↦ a + x) ⁻¹' s) = 0
      rw [(measurePreserving_add_right volume x).measure_preimage hs_meas.nullMeasurableSet, hs_vol]
    simp [hsec]
  have hswap_int : Integrable (fun p : ℝ × ℝ ↦ f p.1 * f (p.2 + p.1)) (volume.prod volume) := by
    refine (integrable_prod_iff (hf.aestronglyMeasurable.comp_fst.mul hmeas2)).mpr
      ⟨Filter.Eventually.of_forall fun t ↦ (hf.comp_add_right t).const_mul (f t), ?_⟩
    dsimp only [Pi.mul_apply]
    have hnorm : (fun t ↦ ∫ x, ‖f t * f (x + t)‖) = fun t ↦ ‖f t‖ * ∫ x, ‖f x‖ := by
      ext t
      simp_rw [norm_mul, integral_const_mul, integral_add_right_eq_self (fun x ↦ ‖f x‖) t]
    rw [hnorm]
    exact hf.norm.mul_const _
  calc
    ∫ x : ℝ, autoConv f x
        = ∫ x : ℝ, ∫ t : ℝ, f t * f (x + t) := rfl
    _ = ∫ t : ℝ, ∫ x : ℝ, f t * f (x + t) :=
          (integral_integral_swap (f := fun t x ↦ f t * f (x + t)) hswap_int).symm
    _ = ∫ t : ℝ, f t * ∫ x : ℝ, f (x + t) := by
          congr 1 with t
          exact integral_const_mul (f t) (fun x ↦ f (x + t))
    _ = ∫ t : ℝ, f t * ∫ x : ℝ, f x := by
          simp_rw [integral_add_right_eq_self f]
    _ = (∫ t : ℝ, f t) ^ 2 := by
          rw [integral_mul_const, sq]

end AutoConv

section HigherAutoConv

/-- Continuous higher-order correlation
$R^{(k+1)}_f(x_1, \dots, x_k) = \int_{\mathbb{R}} f(t) \prod_{i=1}^k f(t + x_i)\,dt$. -/
noncomputable def higherAutoConv (k : ℕ) (f : ℝ → ℝ) (x : Fin k → ℝ) : ℝ :=
  ∫ t : ℝ, f t * ∏ i : Fin k, f (t + x i)

/-- Unfolding lemma for `higherAutoConv`. -/
theorem higherAutoConv_def (k : ℕ) (f : ℝ → ℝ) (x : Fin k → ℝ) :
    higherAutoConv k f x = ∫ t : ℝ, f t * ∏ i : Fin k, f (t + x i) :=
  rfl

/-- For `k = 1`, `higherAutoConv 1 f x` agrees with `autoConv f (x 0)`. -/
@[simp]
theorem higherAutoConv_one (f : ℝ → ℝ) (x : Fin 1 → ℝ) :
    higherAutoConv 1 f x = autoConv f (x 0) := by
  rw [higherAutoConv_def, autoConv_def]
  congr 1 with t
  simp [add_comm]

/-- Nonnegativity of `higherAutoConv` for pointwise nonnegative `f`. -/
theorem higherAutoConv_nonneg {k : ℕ} {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (x : Fin k → ℝ) :
    0 ≤ higherAutoConv k f x := by
  rw [higherAutoConv_def]
  exact integral_nonneg fun t ↦ mul_nonneg (hf t) (Finset.prod_nonneg fun i _ ↦ hf (t + x i))

/-- Restricted difference cube
$T^{(k)}_{[-1,1]}([-1,1]) = \{x \in [-1,1]^k : x_i - x_j \in [-1,1]\}$. -/
def cubeDiffUnit (k : ℕ) : Set (Fin k → ℝ) :=
  {x : Fin k → ℝ | (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) ∧ ∀ i j, x i - x j ∈ Set.Icc (-1 : ℝ) 1}

/-- Membership characterization for `cubeDiffUnit`. -/
theorem cubeDiffUnit_def (k : ℕ) (x : Fin k → ℝ) :
    x ∈ cubeDiffUnit k ↔
      (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) ∧ ∀ i j, x i - x j ∈ Set.Icc (-1 : ℝ) 1 :=
  Iff.rfl

/-- `cubeDiffUnit k` is a measurable set in `Fin k → ℝ`. -/
theorem measurableSet_cubeDiffUnit (k : ℕ) :
    MeasurableSet (cubeDiffUnit k) := by
  have h1 : MeasurableSet {x : Fin k → ℝ | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} := by
    have heq : {x : Fin k → ℝ | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} =
        ⋂ i : Fin k, (fun x : Fin k → ℝ ↦ x i) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Icc.preimage (measurable_pi_apply i)
  have h2 : MeasurableSet {x : Fin k → ℝ | ∀ i j, x i - x j ∈ Set.Icc (-1 : ℝ) 1} := by
    have heq : {x : Fin k → ℝ | ∀ i j, x i - x j ∈ Set.Icc (-1 : ℝ) 1} =
        ⋂ i : Fin k, ⋂ j : Fin k,
          (fun x : Fin k → ℝ ↦ x i - x j) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      measurableSet_Icc.preimage ((measurable_pi_apply i).sub (measurable_pi_apply j))
  exact h1.inter h2

/-- Support bound for `higherAutoConv` when `Function.support f ⊆ Set.Icc (0 : ℝ) 1`. -/
theorem higherAutoConv_eq_zero_of_not_mem_cubeDiffUnit {k : ℕ} {f : ℝ → ℝ}
    (hsupp : Function.support f ⊆ Set.Icc (0 : ℝ) 1) {x : Fin k → ℝ}
    (hx : x ∉ cubeDiffUnit k) :
    higherAutoConv k f x = 0 := by
  rw [higherAutoConv_def]
  have hzero : ∀ t : ℝ, f t * ∏ i : Fin k, f (t + x i) = 0 := by
    intro t
    by_cases ht : f t = 0
    · simp [ht]
    · by_cases hprod : ∀ i : Fin k, f (t + x i) ≠ 0
      · exfalso
        apply hx
        have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := hsupp (Function.mem_support.mpr ht)
        have hxi_mem : ∀ i : Fin k, t + x i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
          hsupp (Function.mem_support.mpr (hprod i))
        refine ⟨fun i ↦ ⟨by linarith [ht_mem.2, (hxi_mem i).1],
          by linarith [ht_mem.1, (hxi_mem i).2]⟩, fun i j ↦ ⟨?_, ?_⟩⟩
        · linarith [(hxi_mem i).1, (hxi_mem j).2]
        · linarith [(hxi_mem i).2, (hxi_mem j).1]
      · push Not at hprod
        obtain ⟨i, hi⟩ := hprod
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]
  simp [hzero]

/-- Continuous cube-difference volume theorem:
$\mathrm{vol}(\{x \in [-1,1]^k : x_i - x_j \in [-1,1]\}) = k + 1$. -/
theorem volume_cube_diff_unit (k : ℕ) :
    volume {x : Fin k → ℝ | (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ i j, x i - x j ∈ Set.Icc (-1 : ℝ) 1} = ENNReal.ofReal ((k : ℝ) + 1) := by
  cases k with
  | zero =>
      have huniv : {x : Fin 0 → ℝ | (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) ∧
          ∀ i j, x i - x j ∈ Set.Icc (-1 : ℝ) 1} = Set.univ := by
        ext x; simp
      rw [huniv]
      change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = _
      rw [Measure.pi_empty_univ]
      simp
  | succ n =>
      let S : Set (Fin (n + 1) → ℝ) :=
        {x | (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) ∧ ∀ i j, x i - x j ∈ Set.Icc (-1 : ℝ) 1}
      let A : Set (Fin (n + 1) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
      let B : Fin (n + 1) → Set (Fin (n + 1) → ℝ) := fun m ↦
        {x | x m ∈ Set.Ico (-1 : ℝ) 0 ∧ ∀ j ≠ m, x j ∈ Set.Ioc (x m) (x m + 1)}
      have hA_meas : MeasurableSet A :=
        MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
      have hB_meas : ∀ m : Fin (n + 1), MeasurableSet (B m) := by
        intro m
        have hm1 : MeasurableSet {x : Fin (n + 1) → ℝ | x m ∈ Set.Ico (-1 : ℝ) 0} :=
          measurableSet_Ico.preimage (measurable_pi_apply m)
        have hm2 : MeasurableSet
            {x : Fin (n + 1) → ℝ | ∀ j ≠ m, x j ∈ Set.Ioc (x m) (x m + 1)} := by
          have heq : {x : Fin (n + 1) → ℝ | ∀ j ≠ m, x j ∈ Set.Ioc (x m) (x m + 1)} =
              ⋂ j : Fin (n + 1), ⋂ (_ : j ≠ m),
                {x : Fin (n + 1) → ℝ | x m < x j ∧ x j ≤ x m + 1} := by
            ext x; simp [Set.mem_Ioc]
          rw [heq]
          refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
          exact (measurableSet_lt (measurable_pi_apply m) (measurable_pi_apply j)).inter
            (measurableSet_le (measurable_pi_apply j)
              ((measurable_pi_apply m).add measurable_const))
        exact hm1.inter hm2
      have hA_vol : volume A = 1 := by
        rw [volume_pi_pi]
        simp
      have hB_vol : ∀ m : Fin (n + 1), volume (B m) = 1 := by
        intro m
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) m
        have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
          (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ volume) m).symm
        rw [← hmp.measure_preimage (hB_meas m).nullMeasurableSet]
        have hpre : e.symm ⁻¹' B m =
            {p : ℝ × (Fin n → ℝ) | p.1 ∈ Set.Ico (-1 : ℝ) 0 ∧
              p.2 ∈ Set.pi Set.univ fun _ : Fin n ↦ Set.Ioc p.1 (p.1 + 1)} := by
          ext ⟨u, y⟩
          dsimp only [e]
          simp only [Set.mem_preimage, B, Set.mem_ofPred_eq,
            MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same, Set.mem_univ_pi]
          refine and_congr_right fun _ ↦ ⟨fun h j ↦ ?_, fun h j hjm ↦ ?_⟩
          · have hne : m.succAbove j ≠ m := Fin.succAbove_ne m j
            have hj := h (m.succAbove j) hne
            rwa [Fin.insertNth_apply_succAbove] at hj
          · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjm
            rw [Fin.insertNth_apply_succAbove]
            exact h j'
        rw [hpre]
        have hpre_meas : MeasurableSet
            {p : ℝ × (Fin n → ℝ) | p.1 ∈ Set.Ico (-1 : ℝ) 0 ∧
              p.2 ∈ Set.pi Set.univ fun _ : Fin n ↦ Set.Ioc p.1 (p.1 + 1)} := by
          rw [← hpre]
          exact (hB_meas m).preimage e.symm.measurable
        rw [Measure.prod_apply hpre_meas]
        have hsec : ∀ u : ℝ,
            volume (Prod.mk u ⁻¹' {p : ℝ × (Fin n → ℝ) | p.1 ∈ Set.Ico (-1 : ℝ) 0 ∧
              p.2 ∈ Set.pi Set.univ fun _ : Fin n ↦ Set.Ioc p.1 (p.1 + 1)}) =
              (Set.Ico (-1 : ℝ) 0).indicator (fun _ ↦ (1 : ℝ≥0∞)) u := by
          intro u
          by_cases hu : u ∈ Set.Ico (-1 : ℝ) 0
          · have heq : Prod.mk u ⁻¹' {p : ℝ × (Fin n → ℝ) | p.1 ∈ Set.Ico (-1 : ℝ) 0 ∧
                p.2 ∈ Set.pi Set.univ fun _ : Fin n ↦ Set.Ioc p.1 (p.1 + 1)} =
                Set.pi Set.univ fun _ : Fin n ↦ Set.Ioc u (u + 1) := by
              ext y
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨hu, h⟩⟩
            rw [heq, Set.indicator_of_mem hu, volume_pi_pi]
            simp
          · have heq : Prod.mk u ⁻¹' {p : ℝ × (Fin n → ℝ) | p.1 ∈ Set.Ico (-1 : ℝ) 0 ∧
                p.2 ∈ Set.pi Set.univ fun _ : Fin n ↦ Set.Ioc p.1 (p.1 + 1)} = ∅ := by
              ext y
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              exact fun h ↦ hu h.1
            rw [heq, Set.indicator_of_notMem hu, measure_empty]
        simp_rw [hsec]
        rw [lintegral_indicator measurableSet_Ico]
        simp
      have hB_disj : Pairwise fun i j ↦ Disjoint (B i) (B j) := by
        intro m₁ m₂ hne
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        have h1 : x m₁ < x m₂ := (hx₁.2 m₂ hne.symm).1
        have h2 : x m₂ < x m₁ := (hx₂.2 m₁ hne).1
        linarith
      have hAB_disj : Disjoint A (⋃ m : Fin (n + 1), B m) := by
        rw [Set.disjoint_left]
        intro x hxA hxB
        rw [Set.mem_iUnion] at hxB
        obtain ⟨m, hxm⟩ := hxB
        have h0 : 0 ≤ x m := (hxA m trivial).1
        have hneg : x m < 0 := hxm.1.2
        linarith
      have hsub : A ∪ ⋃ m : Fin (n + 1), B m ⊆ S := by
        intro x hx
        rcases hx with hxA | hxB
        · refine ⟨fun i ↦ ⟨by linarith [(hxA i trivial).1], (hxA i trivial).2⟩, fun i j ↦ ?_⟩
          refine ⟨by linarith [(hxA i trivial).1, (hxA j trivial).2],
            by linarith [(hxA i trivial).2, (hxA j trivial).1]⟩
        · rw [Set.mem_iUnion] at hxB
          obtain ⟨m, hxm⟩ := hxB
          have hbounds : ∀ i : Fin (n + 1), x i ∈ Set.Icc (x m) (x m + 1) := by
            intro i
            by_cases him : i = m
            · subst him; exact ⟨le_rfl, by linarith⟩
            · exact ⟨le_of_lt (hxm.2 i him).1, (hxm.2 i him).2⟩
          refine ⟨fun i ↦ ⟨by linarith [hxm.1.1, (hbounds i).1],
            by linarith [hxm.1.2, (hbounds i).2]⟩, fun i j ↦ ?_⟩
          refine ⟨by linarith [(hbounds i).1, (hbounds j).2],
            by linarith [(hbounds i).2, (hbounds j).1]⟩
      let N : Set (Fin (n + 1) → ℝ) :=
        ⋃ (p : Fin (n + 1) × Fin (n + 1)) (_ : p.1 ≠ p.2), {x | x p.1 = x p.2}
      have hN_null : volume N = 0 := by
        refine measure_iUnion_null fun p ↦ measure_iUnion_null fun hp ↦ ?_
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) p.1
        have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
          (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ volume) p.1).symm
        have hmeas_eq : MeasurableSet {x : Fin (n + 1) → ℝ | x p.1 = x p.2} :=
          measurableSet_eq_fun (measurable_pi_apply p.1) (measurable_pi_apply p.2)
        rw [← hmp.measure_preimage hmeas_eq.nullMeasurableSet]
        obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hp.symm
        have hpre : e.symm ⁻¹' {x : Fin (n + 1) → ℝ | x p.1 = x p.2} =
            {q : ℝ × (Fin n → ℝ) | q.1 = q.2 j'} := by
          ext ⟨u, y⟩
          dsimp only [e]
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same, ← hj',
            Fin.insertNth_apply_succAbove]
        rw [hpre]
        have hpre_meas : MeasurableSet {q : ℝ × (Fin n → ℝ) | q.1 = q.2 j'} := by
          rw [← hpre]; exact hmeas_eq.preimage e.symm.measurable
        rw [Measure.prod_apply_symm hpre_meas]
        have hsec : ∀ y : Fin n → ℝ,
            volume ((fun u : ℝ ↦ (u, y)) ⁻¹' {q : ℝ × (Fin n → ℝ) | q.1 = q.2 j'}) = 0 := by
          intro y
          have heq : (fun u : ℝ ↦ (u, y)) ⁻¹' {q : ℝ × (Fin n → ℝ) | q.1 = q.2 j'} =
              {y j'} := by
            ext u; simp
          rw [heq, Real.volume_singleton]
        simp
      have hdiff_sub : S \ (A ∪ ⋃ m : Fin (n + 1), B m) ⊆ N := by
        intro x hx
        rcases hx with ⟨hxS, hxnot⟩
        rw [Set.mem_union, not_or] at hxnot
        rcases hxnot with ⟨hxnotA, hxnotB⟩
        simp only [A, Set.mem_univ_pi, Set.mem_Icc, not_forall, not_and_or, not_le] at hxnotA
        have hex_neg : ∃ i : Fin (n + 1), x i < 0 := by
          obtain ⟨i, hi⟩ := hxnotA
          rcases hi with hneg | hgt
          · exact ⟨i, hneg⟩
          · linarith [(hxS.1 i).2]
        obtain ⟨m, _, hm_min⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
        have hxm_lt : x m < 0 := by
          obtain ⟨i, hi⟩ := hex_neg
          exact lt_of_le_of_lt (hm_min i (Finset.mem_univ i)) hi
        have hxm_ge : -1 ≤ x m := (hxS.1 m).1
        have hnotBm : x ∉ B m := fun h ↦ hxnotB (Set.mem_iUnion.mpr ⟨m, h⟩)
        simp only [B, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Ioc] at hnotBm
        push Not at hnotBm
        obtain ⟨j, hjm, hjnot⟩ := hnotBm ⟨hxm_ge, hxm_lt⟩
        have hxm_le_xj : x m ≤ x j := hm_min j (Finset.mem_univ j)
        have hxj_le : x j ≤ x m + 1 := by linarith [(hxS.2 j m).2]
        have hxm_eq_xj : x m = x j := by
          by_contra hne
          linarith [hjnot (lt_of_le_of_ne hxm_le_xj hne)]
        exact Set.mem_iUnion.mpr ⟨(m, j), Set.mem_iUnion.mpr ⟨Ne.symm hjm, hxm_eq_xj⟩⟩
      have hS_eq : volume S = volume (A ∪ ⋃ m : Fin (n + 1), B m) := by
        refine le_antisymm ?_ (measure_mono hsub)
        calc
          volume S ≤ volume ((A ∪ ⋃ m : Fin (n + 1), B m) ∪
              (S \ (A ∪ ⋃ m : Fin (n + 1), B m))) :=
            measure_mono fun x hx ↦ by
              by_cases h : x ∈ A ∪ ⋃ m : Fin (n + 1), B m
              · exact Or.inl h
              · exact Or.inr ⟨hx, h⟩
          _ ≤ volume (A ∪ ⋃ m : Fin (n + 1), B m) +
              volume (S \ (A ∪ ⋃ m : Fin (n + 1), B m)) :=
            measure_union_le _ _
          _ ≤ volume (A ∪ ⋃ m : Fin (n + 1), B m) + volume N := by
            gcongr
          _ = volume (A ∪ ⋃ m : Fin (n + 1), B m) := by
            rw [hN_null, add_zero]
      rw [hS_eq, measure_union hAB_disj (MeasurableSet.iUnion hB_meas),
        measure_iUnion hB_disj hB_meas, hA_vol]
      simp_rw [hB_vol]
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one, add_comm]

private theorem lintegral_fintype_prod_eq_prod :
    ∀ (k : ℕ) (φ : Fin k → ℝ → ℝ≥0∞), (∀ i, Measurable (φ i)) →
      ∫⁻ x : Fin k → ℝ, ∏ i : Fin k, φ i (x i) = ∏ i : Fin k, ∫⁻ u : ℝ, φ i u
  | 0, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      change ∫⁻ _ : Fin 0 → ℝ, (1 : ℝ≥0∞) ∂(Measure.pi fun _ : Fin 0 ↦ volume) = 1
      rw [lintegral_const, Measure.pi_empty_univ, mul_one]
  | n + 1, φ, hφ => by
      change ∫⁻ x : Fin (n + 1) → ℝ, ∏ i : Fin (n + 1), φ i (x i)
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) =
        ∏ i : Fin (n + 1), ∫⁻ u : ℝ, φ i u
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hmp :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) 0).symm
      rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding]
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ,
        Fin.zero_succAbove, cast_eq]
      calc
        (∫⁻ a : ℝ × (Fin n → ℝ), φ 0 a.1 * ∏ x : Fin n, φ x.succ (a.2 x)
            ∂(volume.prod (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))))
            = (∫⁻ u : ℝ, φ 0 u) *
                ∫⁻ y : Fin n → ℝ, ∏ x : Fin n, φ x.succ (y x) :=
              lintegral_prod_mul (hφ 0).aemeasurable (Finset.measurable_prod _ fun (i : Fin n) _ ↦
                (hφ i.succ).comp (measurable_pi_apply i)).aemeasurable
        _ = (∫⁻ u : ℝ, φ 0 u) * ∏ i : Fin n, ∫⁻ u : ℝ, φ i.succ u := by
              rw [lintegral_fintype_prod_eq_prod n (fun i ↦ φ i.succ) (fun i ↦ hφ i.succ)]

private theorem lintegral_higher_eq_pow {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∀ k : ℕ, (∫⁻ x : Fin k → ℝ, ∫⁻ t : ℝ, g t * ∏ i : Fin k, g (t + x i)) =
      (∫⁻ t : ℝ, g t) ^ (k + 1)
  | 0 => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, zero_add, pow_one]
      change ∫⁻ _ : Fin 0 → ℝ, (∫⁻ t : ℝ, g t) ∂(Measure.pi fun _ : Fin 0 ↦ volume) =
        ∫⁻ t : ℝ, g t
      rw [lintegral_const, Measure.pi_empty_univ, mul_one]
  | n + 1 => by
      change ∫⁻ x : Fin (n + 1) → ℝ, (∫⁻ t : ℝ, g t * ∏ i : Fin (n + 1), g (t + x i))
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) =
        (∫⁻ t : ℝ, g t) ^ (n + 1 + 1)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hmp :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) 0).symm
      rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding]
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ,
        Fin.zero_succAbove, cast_eq]
      have hmeas_inner : Measurable fun p : (ℝ × (Fin n → ℝ)) × ℝ ↦
          g p.2 * (g (p.2 + p.1.1) * ∏ j : Fin n, g (p.2 + p.1.2 j)) := by
        refine hg.comp measurable_snd |>.mul ((hg.comp (measurable_snd.add
          (measurable_fst.comp measurable_fst))).mul ?_)
        exact Finset.measurable_prod _ fun j _ ↦ hg.comp (measurable_snd.add
          ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)))
      rw [lintegral_lintegral_swap hmeas_inner.aemeasurable]
      have hstep : ∀ t : ℝ,
          (∫⁻ p : ℝ × (Fin n → ℝ), g t * (g (t + p.1) * ∏ j : Fin n, g (t + p.2 j))) =
            (∫⁻ u : ℝ, g u) * ∫⁻ y : Fin n → ℝ, g t * ∏ j : Fin n, g (t + y j) := by
        intro t
        have h1 : ∀ p : ℝ × (Fin n → ℝ),
            g t * (g (t + p.1) * ∏ j : Fin n, g (t + p.2 j)) =
              g (t + p.1) * (g t * ∏ j : Fin n, g (t + p.2 j)) := fun p ↦ by ring
        simp_rw [h1]
        calc
          (∫⁻ p : ℝ × (Fin n → ℝ), g (t + p.1) * (g t * ∏ j : Fin n, g (t + p.2 j)))
              = (∫⁻ u : ℝ, g (t + u)) * ∫⁻ y : Fin n → ℝ, g t * ∏ j : Fin n, g (t + y j) :=
                lintegral_prod_mul
                  (hg.comp ((measurable_const (a := t)).add measurable_id)).aemeasurable
                  ((measurable_const (a := g t)).mul (Finset.measurable_prod _ fun j _ ↦
                    hg.comp ((measurable_const (a := t)).add (measurable_pi_apply j)))).aemeasurable
          _ = (∫⁻ u : ℝ, g u) * ∫⁻ y : Fin n → ℝ, g t * ∏ j : Fin n, g (t + y j) := by
                rw [lintegral_add_left_eq_self g t]
      have hstep_eq :
          (∫⁻ t : ℝ, ∫⁻ p : ℝ × (Fin n → ℝ), g t * (g (t + p.1) * ∏ j : Fin n, g (t + p.2 j))
              ∂(volume.prod (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)))) =
            ∫⁻ t : ℝ, (∫⁻ u : ℝ, g u) * ∫⁻ y : Fin n → ℝ, g t * ∏ j : Fin n, g (t + y j) :=
        lintegral_congr hstep
      rw [hstep_eq]
      have hmeas_y : Measurable fun p : ℝ × (Fin n → ℝ) ↦
          g p.1 * ∏ j : Fin n, g (p.1 + p.2 j) :=
        (hg.comp measurable_fst).mul (Finset.measurable_prod _ fun j _ ↦
          hg.comp (measurable_fst.add ((measurable_pi_apply j).comp measurable_snd)))
      rw [lintegral_const_mul _ hmeas_y.lintegral_prod_right',
        lintegral_lintegral_swap hmeas_y.aemeasurable, lintegral_higher_eq_pow hg n, pow_succ']
      ring

private theorem lintegral_higher_sq_eq (k : ℕ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x : Fin k → ℝ, (∫⁻ t : ℝ, g t * ∏ i : Fin k, g (t + x i)) ^ 2) =
      ∫⁻ y : ℝ, (∫⁻ t : ℝ, g t * g (t + y)) ^ (k + 1) := by
  have hsq : ∀ x : Fin k → ℝ,
      (∫⁻ t : ℝ, g t * ∏ i : Fin k, g (t + x i)) ^ 2 =
        ∫⁻ t : ℝ, ∫⁻ s : ℝ, (g t * ∏ i : Fin k, g (t + x i)) *
          (g s * ∏ i : Fin k, g (s + x i)) := by
    intro x
    rw [sq]
    have hmt : Measurable fun t : ℝ ↦ g t * ∏ i : Fin k, g (t + x i) :=
      hg.mul (Finset.measurable_prod _ fun i _ ↦ hg.comp (measurable_id.add measurable_const))
    rw [← lintegral_mul_const _ hmt]
    congr 1 with t
    exact (lintegral_const_mul _ hmt).symm
  simp_rw [hsq]
  have hm1 : Measurable fun p : (Fin k → ℝ) × ℝ ↦
      ∫⁻ s : ℝ, (g p.2 * ∏ i : Fin k, g (p.2 + p.1 i)) *
        (g s * ∏ i : Fin k, g (s + p.1 i)) := by
    have hinner : Measurable fun q : ((Fin k → ℝ) × ℝ) × ℝ ↦
        (g q.1.2 * ∏ i : Fin k, g (q.1.2 + q.1.1 i)) *
          (g q.2 * ∏ i : Fin k, g (q.2 + q.1.1 i)) := by
      refine ((hg.comp (measurable_snd.comp measurable_fst)).mul
        (Finset.measurable_prod _ fun i _ ↦ hg.comp ((measurable_snd.comp measurable_fst).add
          ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))))).mul ?_
      exact (hg.comp measurable_snd).mul
        (Finset.measurable_prod _ fun i _ ↦ hg.comp (measurable_snd.add
          ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))))
    exact hinner.lintegral_prod_right'
  rw [lintegral_lintegral_swap hm1.aemeasurable]
  have hinner_t : ∀ t : ℝ,
      (∫⁻ x : Fin k → ℝ, ∫⁻ s : ℝ,
        (g t * ∏ i : Fin k, g (t + x i)) * (g s * ∏ i : Fin k, g (s + x i))) =
        ∫⁻ y : ℝ, g t * g (t + y) * (∫⁻ v : ℝ, g v * g (v + y)) ^ k := by
    intro t
    have hm2 : Measurable fun p : (Fin k → ℝ) × ℝ ↦
        (g t * ∏ i : Fin k, g (t + p.1 i)) * (g p.2 * ∏ i : Fin k, g (p.2 + p.1 i)) := by
      refine ((measurable_const : Measurable fun _ : (Fin k → ℝ) × ℝ ↦ g t).mul
        (Finset.measurable_prod (f := fun i : Fin k ↦ fun p : (Fin k → ℝ) × ℝ ↦ g (t + p.1 i))
          _ fun i _ ↦ hg.comp ((measurable_const : Measurable fun _ : (Fin k → ℝ) × ℝ ↦ t).add
            ((measurable_pi_apply i).comp measurable_fst)))).mul ?_
      exact (hg.comp measurable_snd).mul (Finset.measurable_prod _ fun i _ ↦
        hg.comp (measurable_snd.add ((measurable_pi_apply i).comp measurable_fst)))
    rw [lintegral_lintegral_swap hm2.aemeasurable]
    have hinner_s : ∀ s : ℝ,
        (∫⁻ x : Fin k → ℝ,
          (g t * ∏ i : Fin k, g (t + x i)) * (g s * ∏ i : Fin k, g (s + x i))) =
          g t * g s * (∫⁻ v : ℝ, g v * g (v + (s - t))) ^ k := by
      intro s
      have hrearr : ∀ x : Fin k → ℝ,
          (g t * ∏ i : Fin k, g (t + x i)) * (g s * ∏ i : Fin k, g (s + x i)) =
            (g t * g s) * ∏ i : Fin k, (g (t + x i) * g (s + x i)) := by
        intro x
        calc
          (g t * ∏ i : Fin k, g (t + x i)) * (g s * ∏ i : Fin k, g (s + x i))
              = (g t * g s) * ((∏ i : Fin k, g (t + x i)) * ∏ i : Fin k, g (s + x i)) := by ring
          _ = (g t * g s) * ∏ i : Fin k, (g (t + x i) * g (s + x i)) := by
              rw [← Finset.prod_mul_distrib]
      have hconst_pull :
          (∫⁻ x : Fin k → ℝ, (g t * g s) * ∏ i : Fin k, (g (t + x i) * g (s + x i))) =
            (g t * g s) * ∫⁻ x : Fin k → ℝ, ∏ i : Fin k, (g (t + x i) * g (s + x i)) :=
        lintegral_const_mul (g t * g s) (Finset.measurable_prod _ fun i _ ↦
          (hg.comp ((measurable_const (a := t)).add (measurable_pi_apply i))).mul
            (hg.comp ((measurable_const (a := s)).add (measurable_pi_apply i))))
      simp_rw [hrearr]
      rw [hconst_pull, lintegral_fintype_prod_eq_prod k (fun _ u ↦ g (t + u) * g (s + u)) (fun _ ↦
        (hg.comp ((measurable_const (a := t)).add measurable_id)).mul
          (hg.comp ((measurable_const (a := s)).add measurable_id)))]
      have hshift : (∫⁻ u : ℝ, g (t + u) * g (s + u)) = ∫⁻ v : ℝ, g v * g (v + (s - t)) := by
        have heq : (fun u : ℝ ↦ g (t + u) * g (s + u)) =
            fun u : ℝ ↦ (fun v : ℝ ↦ g v * g (v + (s - t))) (t + u) := by
          ext u
          congr 2
          ring
        rw [heq]
        exact lintegral_add_left_eq_self (fun v : ℝ ↦ g v * g (v + (s - t))) t
      simp_rw [hshift, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hinner_s]
    have heq : (fun s : ℝ ↦ g t * g s * (∫⁻ v : ℝ, g v * g (v + (s - t))) ^ k) =
        fun s : ℝ ↦ (fun y : ℝ ↦ g t * g (t + y) * (∫⁻ v : ℝ, g v * g (v + y)) ^ k) (-t + s) := by
      ext s
      simp [sub_eq_add_neg, add_comm]
    rw [heq]
    exact lintegral_add_left_eq_self
      (fun y : ℝ ↦ g t * g (t + y) * (∫⁻ v : ℝ, g v * g (v + y)) ^ k) (-t)
  simp_rw [hinner_t]
  have hm3 : Measurable fun p : ℝ × ℝ ↦
      g p.1 * g (p.1 + p.2) * (∫⁻ v : ℝ, g v * g (v + p.2)) ^ k := by
    have hm_conv : Measurable fun y : ℝ ↦ ∫⁻ v : ℝ, g v * g (v + y) :=
      ((hg.comp measurable_snd).mul
        (hg.comp (measurable_snd.add measurable_fst))).lintegral_prod_right'
    exact ((hg.comp measurable_fst).mul (hg.comp (measurable_fst.add measurable_snd))).mul
      ((hm_conv.comp measurable_snd).pow_const k)
  rw [lintegral_lintegral_swap hm3.aemeasurable]
  congr 1 with y
  calc
    (∫⁻ x : ℝ, g x * g (x + y) * (∫⁻ v : ℝ, g v * g (v + y)) ^ k)
        = (∫⁻ x : ℝ, g x * g (x + y)) * (∫⁻ v : ℝ, g v * g (v + y)) ^ k :=
          lintegral_mul_const ((∫⁻ v : ℝ, g v * g (v + y)) ^ k)
            (hg.mul (hg.comp (measurable_id.add measurable_const)))
    _ = (∫⁻ t : ℝ, g t * g (t + y)) ^ (k + 1) := by rw [pow_succ']

/-- Integrability of `(autoConv f x) ^ (k + 1)` when `f` and `f ^ 2` are integrable and `f` is
nonnegative and supported on `[0, 1]`. -/
theorem integrable_autoConv_pow (k : ℕ) {f : ℝ → ℝ}
    (hf : Integrable f) (hf2 : Integrable (fun t ↦ f t ^ 2))
    (hf_nonneg : ∀ t, 0 ≤ f t) (hsupp : Function.support f ⊆ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x : ℝ ↦ (autoConv f x) ^ (k + 1)) := by
  let f₀ := hf.aestronglyMeasurable.mk f
  have hae : ∀ x : ℝ, (fun t : ℝ ↦ f t * f (x + t)) =ᵐ[volume]
      fun t : ℝ ↦ f₀ t * f₀ (x + t) := by
    intro x
    have hshift : (fun t : ℝ ↦ f (x + t)) =ᵐ[volume] fun t : ℝ ↦ f₀ (x + t) := by
      have hmp : MeasurePreserving (fun t : ℝ ↦ x + t) volume volume :=
        measurePreserving_add_left volume x
      exact hmp.quasiMeasurePreserving.ae_eq_comp hf.aestronglyMeasurable.ae_eq_mk
    exact hf.aestronglyMeasurable.ae_eq_mk.mul hshift
  have heq : autoConv f = fun x : ℝ ↦ ∫ t : ℝ, f₀ t * f₀ (x + t) := by
    ext x
    exact integral_congr_ae (hae x)
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (autoConv f x) ^ (k + 1)) volume := by
    rw [heq]
    have hprod : StronglyMeasurable fun p : ℝ × ℝ ↦ f₀ p.2 * f₀ (p.1 + p.2) :=
      (hf.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_snd).mul
        (hf.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
          (measurable_fst.add measurable_snd))
    exact (hprod.integral_prod_right'.pow (k + 1)).aestronglyMeasurable
  let C : ℝ := (∫ t : ℝ, f t ^ 2) ^ (k + 1)
  have hdom : Integrable ((Set.Icc (-1 : ℝ) 1).indicator fun _ ↦ C) volume :=
    (integrableOn_const (hs := by simp)).integrable_indicator measurableSet_Icc
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (autoConv_nonneg hf_nonneg x) _)]
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hx]
    exact pow_le_pow_left₀ (autoConv_nonneg hf_nonneg x) (autoConv_le_integral_sq hf hf2 x) _
  · rw [Set.indicator_of_notMem hx]
    have habs : 1 < |x| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hlt | hgt
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl hgt)
    rw [autoConv_eq_zero_of_one_lt_abs hsupp habs, zero_pow (Nat.succ_ne_zero k)]

/-- Continuous Cauchy–Schwarz energy inequality:
$(\int_{\mathbb{R}} f(t)\,dt)^{2k+2} \le (k + 1) \int_{\mathbb{R}} (f \circ f)(x)^{k+1}\,dx$. -/
theorem integral_pow_le_mul_integral_autoConv_pow (k : ℕ) {f : ℝ → ℝ}
    (hf : Integrable f) (hf2 : Integrable (fun t ↦ f t ^ 2))
    (hf_nonneg : ∀ t, 0 ≤ f t) (hsupp : Function.support f ⊆ Set.Icc (0 : ℝ) 1) :
    (∫ t : ℝ, f t) ^ (2 * k + 2) ≤ ((k : ℝ) + 1) * ∫ x : ℝ, (autoConv f x) ^ (k + 1) := by
  let g : ℝ → ℝ≥0∞ := Set.indicator (Set.Icc (0 : ℝ) 1)
    fun t ↦ ENNReal.ofReal (hf.aestronglyMeasurable.mk f t)
  have hg_meas : Measurable g :=
    (hf.aestronglyMeasurable.measurable_mk.ennreal_ofReal).indicator measurableSet_Icc
  have hg_ae : g =ᵐ[volume] fun t ↦ ENNReal.ofReal (f t) := by
    filter_upwards [hf.aestronglyMeasurable.ae_eq_mk] with t ht
    by_cases hmem : t ∈ Set.Icc (0 : ℝ) 1
    · simp [g, hmem, ht]
    · have hft : f t = 0 := Function.notMem_support.mp fun h ↦ hmem (hsupp h)
      simp [g, hmem, hft]
  have hlint_g : ∫⁻ t : ℝ, g t = ENNReal.ofReal (∫ t : ℝ, f t) := by
    rw [lintegral_congr_ae hg_ae,
      ← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall hf_nonneg)]
  have hlint_conv : ∀ y : ℝ, ∫⁻ t : ℝ, g t * g (t + y) = ENNReal.ofReal (autoConv f y) := by
    intro y
    have hshift : (fun t : ℝ ↦ g (t + y)) =ᵐ[volume] fun t : ℝ ↦ ENNReal.ofReal (f (t + y)) :=
      (measurePreserving_add_right volume y).quasiMeasurePreserving.ae_eq_comp hg_ae
    have hprod_ae : (fun t : ℝ ↦ g t * g (t + y)) =ᵐ[volume]
        fun t : ℝ ↦ ENNReal.ofReal (f t * f (y + t)) := by
      filter_upwards [hg_ae, hshift] with t ht1 ht2
      rw [ht1, ht2, ← ENNReal.ofReal_mul (hf_nonneg t), add_comm y t]
    rw [lintegral_congr_ae hprod_ae, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_mul_shift hf hf2 y)
      (Filter.Eventually.of_forall fun t ↦ mul_nonneg (hf_nonneg t) (hf_nonneg (y + t)))]
    rfl
  let H : (Fin k → ℝ) → ℝ≥0∞ := fun x ↦ ∫⁻ t : ℝ, g t * ∏ i : Fin k, g (t + x i)
  have hH_supp : ∀ x : Fin k → ℝ, x ∉ cubeDiffUnit k → H x = 0 := by
    intro x hx
    have hzero : ∀ t : ℝ, g t * ∏ i : Fin k, g (t + x i) = 0 := by
      intro t
      by_cases ht : g t = 0
      · simp [ht]
      · by_cases hprod : ∀ i : Fin k, g (t + x i) ≠ 0
        · exfalso
          apply hx
          have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
            by_contra hnot
            exact ht (Set.indicator_of_notMem hnot _)
          have hxi_mem : ∀ i : Fin k, t + x i ∈ Set.Icc (0 : ℝ) 1 := by
            intro i
            by_contra hnot
            exact hprod i (Set.indicator_of_notMem hnot _)
          refine ⟨fun i ↦ ⟨by linarith [ht_mem.2, (hxi_mem i).1],
            by linarith [ht_mem.1, (hxi_mem i).2]⟩, fun i j ↦ ⟨?_, ?_⟩⟩
          · linarith [(hxi_mem i).1, (hxi_mem j).2]
          · linarith [(hxi_mem i).2, (hxi_mem j).1]
        · push Not at hprod
          obtain ⟨i, hi⟩ := hprod
          rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]
    simp [H, hzero]
  have hlint_H : ∫⁻ x : Fin k → ℝ, H x = ENNReal.ofReal ((∫ t : ℝ, f t) ^ (k + 1)) := by
    rw [lintegral_higher_eq_pow hg_meas k, hlint_g,
      ENNReal.ofReal_pow (integral_nonneg hf_nonneg)]
  have hlint_H_sq : ∫⁻ x : Fin k → ℝ, H x ^ 2 =
      ENNReal.ofReal (∫ y : ℝ, (autoConv f y) ^ (k + 1)) := by
    rw [lintegral_higher_sq_eq k hg_meas]
    simp_rw [hlint_conv, ← ENNReal.ofReal_pow (autoConv_nonneg hf_nonneg _)]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_autoConv_pow k hf hf2 hf_nonneg hsupp)
      (Filter.Eventually.of_forall fun y ↦ pow_nonneg (autoConv_nonneg hf_nonneg y) _)]
  let A : ℝ := (∫ t : ℝ, f t) ^ (k + 1)
  let E : ℝ := ∫ y : ℝ, (autoConv f y) ^ (k + 1)
  have hA_nonneg : 0 ≤ A := pow_nonneg (integral_nonneg hf_nonneg) _
  have hE_nonneg : 0 ≤ E := integral_nonneg fun y ↦ pow_nonneg (autoConv_nonneg hf_nonneg y) _
  have hquad : ∀ (u v : ℝ), 0 < u → 0 < v →
      2 * u * v * A ≤ u ^ 2 * ((k : ℝ) + 1) + v ^ 2 * E := by
    intro u v hu hv
    have hpt : ∀ x : Fin k → ℝ,
        ENNReal.ofReal (2 * u * v) * H x ≤
          (cubeDiffUnit k).indicator (fun _ ↦ ENNReal.ofReal (u ^ 2)) x +
            ENNReal.ofReal (v ^ 2) * H x ^ 2 := by
      intro x
      by_cases hxS : x ∈ cubeDiffUnit k
      · rw [Set.indicator_of_mem hxS]
        rcases eq_top_or_lt_top (H x : ℝ≥0∞) with htop | hfin
        · rw [htop, ENNReal.mul_top (by positivity)]
          simp [hv.ne']
        · have hh : ENNReal.ofReal (H x).toReal = H x := ENNReal.ofReal_toReal (ne_of_lt hfin)
          rw [← hh, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg v),
            ← ENNReal.ofReal_add (sq_nonneg u) (mul_nonneg (sq_nonneg v) (sq_nonneg _))]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsq : 0 ≤ (u - v * (H x).toReal) ^ 2 := sq_nonneg _
          nlinarith
      · rw [hH_supp x hxS]
        simp
    have hvol_cube : volume (cubeDiffUnit k) = ENNReal.ofReal ((k : ℝ) + 1) :=
      volume_cube_diff_unit k
    have hlint_ineq := lintegral_mono (μ := volume) hpt
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left (measurable_const.indicator (measurableSet_cubeDiffUnit k)),
      lintegral_indicator (measurableSet_cubeDiffUnit k),
      setLIntegral_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      hlint_H, hlint_H_sq, hvol_cube] at hlint_ineq
    have hlhs : ENNReal.ofReal (2 * u * v) * ENNReal.ofReal A =
        ENNReal.ofReal (2 * u * v * A) :=
      (ENNReal.ofReal_mul (by positivity)).symm
    have hrhs : ENNReal.ofReal (u ^ 2) * ENNReal.ofReal ((k : ℝ) + 1) +
        ENNReal.ofReal (v ^ 2) * ENNReal.ofReal E =
          ENNReal.ofReal (u ^ 2 * ((k : ℝ) + 1) + v ^ 2 * E) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg u), ← ENNReal.ofReal_mul (sq_nonneg v),
        ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg u) (by positivity))
          (mul_nonneg (sq_nonneg v) hE_nonneg)]
    rw [hlhs, hrhs] at hlint_ineq
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_ineq
  have hA_sq : A ^ 2 ≤ ((k : ℝ) + 1) * E := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let ε' := ε / ((k : ℝ) + 1)
    have hε' : 0 < ε' := div_pos hε (by positivity)
    let u := Real.sqrt (E + ε')
    let v := Real.sqrt ((k : ℝ) + 1)
    have hu : 0 < u := Real.sqrt_pos.mpr (by linarith)
    have hv : 0 < v := Real.sqrt_pos.mpr (by positivity)
    have hq := hquad u v hu hv
    have hu_sq : u ^ 2 = E + ε' := Real.sq_sqrt (by linarith)
    have hv_sq : v ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
    rw [hu_sq, hv_sq] at hq
    have hAv : A ≤ u * v := by
      have hmul : 2 * u * v * A ≤ 2 * u * v * (u * v) := by
        calc
          2 * u * v * A ≤ (E + ε') * ((k : ℝ) + 1) + ((k : ℝ) + 1) * E := hq
          _ ≤ 2 * ((E + ε') * ((k : ℝ) + 1)) := by nlinarith
          _ = 2 * u * v * (u * v) := by
                calc
                  2 * ((E + ε') * ((k : ℝ) + 1)) = 2 * (u ^ 2 * v ^ 2) := by rw [hu_sq, hv_sq]
                  _ = 2 * u * v * (u * v) := by ring
      exact le_of_mul_le_mul_left hmul (by positivity)
    have hsq' : A ^ 2 ≤ ((k : ℝ) + 1) * (E + ε') := by
      calc
        A ^ 2 ≤ (u * v) ^ 2 := pow_le_pow_left₀ hA_nonneg hAv 2
        _ = u ^ 2 * v ^ 2 := mul_pow u v 2
        _ = ((k : ℝ) + 1) * (E + ε') := by rw [hu_sq, hv_sq]; ring
    have heps : ((k : ℝ) + 1) * (E + ε') = ((k : ℝ) + 1) * E + ε := by
      dsimp only [ε']
      field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
    linarith
  have hpow : (∫ t : ℝ, f t) ^ (2 * k + 2) = A ^ 2 := by
    dsimp only [A]
    rw [← pow_mul]
    congr 1
    ring
  rw [hpow]
  exact hA_sq

end HigherAutoConv

section MainTheorem

private lemma exp_le_one_add_eight_fifths {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 5) :
    Real.exp t ≤ 1 + (8 / 5 : ℝ) * t := by
  have hb := Real.exp_bound (x := t) (n := 2) (by rw [abs_of_nonneg ht0]; linarith) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.cast_ofNat] at hb
  rw [abs_le, abs_of_nonneg ht0] at hb
  nlinarith

private lemma sqrt_mul_log_inv_le {z : ℝ} (hz : 0 < z) :
    Real.sqrt z * Real.log (1 / z) ≤ 2 * z ^ (1 / 4 : ℝ) := by
  have hlog : Real.log (z ^ (-1 / 4 : ℝ)) ≤ z ^ (-1 / 4 : ℝ) / Real.exp 1 := by
    have h1 := Real.log_le_sub_one_of_pos
      (div_pos (Real.rpow_pos_of_pos hz (-1 / 4 : ℝ)) (Real.exp_pos 1))
    rw [Real.log_div (Real.rpow_pos_of_pos hz (-1 / 4 : ℝ)).ne' (Real.exp_pos 1).ne',
      Real.log_exp] at h1
    linarith
  have hlog_inv : Real.log (1 / z) = 4 * Real.log (z ^ (-1 / 4 : ℝ)) := by
    rw [Real.log_rpow hz, one_div, Real.log_inv]
    ring
  rw [hlog_inv, Real.sqrt_eq_rpow]
  have hrpow_mul : z ^ (1 / 2 : ℝ) * z ^ (-1 / 4 : ℝ) = z ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hz]
    norm_num
  have hexp_ge : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hdiv_le : z ^ (-1 / 4 : ℝ) / Real.exp 1 ≤ z ^ (-1 / 4 : ℝ) / 2 :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg hz.le (-1 / 4 : ℝ)) zero_lt_two hexp_ge
  calc
    z ^ (1 / 2 : ℝ) * (4 * Real.log (z ^ (-1 / 4 : ℝ)))
        ≤ z ^ (1 / 2 : ℝ) * (4 * (z ^ (-1 / 4 : ℝ) / 2)) := by
          gcongr
          linarith
    _ = 2 * (z ^ (1 / 2 : ℝ) * z ^ (-1 / 4 : ℝ)) := by ring
    _ = 2 * z ^ (1 / 4 : ℝ) := by rw [hrpow_mul]

private lemma small_rho_ineq {ρ δ : ℝ} (hρ1 : 1 < ρ) (hδ0 : 0 < δ)
    (hδ8 : δ ≤ 1 / (2 ^ 8 : ℝ)) (hρ_small : ρ ≤ Real.exp (2 * (2 * δ) ^ (1 / 4 : ℝ))) :
    1 - 8 * (2 * δ) ^ (1 / 8 : ℝ) ≤
      1 - ρ * Real.sqrt (2 * δ) - ρ * Real.sqrt (ρ ^ 2 - 1) := by
  let z : ℝ := 2 * δ
  have hz0 : 0 < z := by positivity
  have hz_le : z ≤ (2 : ℝ) ^ (-7 : ℝ) := by
    have : z ≤ 1 / 2 ^ 7 := by linarith
    calc z ≤ 1 / 2 ^ 7 := this
      _ = (2 : ℝ) ^ (-7 : ℝ) := by norm_num
  let u : ℝ := z ^ (1 / 8 : ℝ)
  have hu0 : 0 < u := Real.rpow_pos_of_pos hz0 _
  have hu_sq : u ^ 2 = z ^ (1 / 4 : ℝ) := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz0.le]
    norm_num
  have hu4 : u ^ 4 = Real.sqrt z := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz0.le, Real.sqrt_eq_rpow]
    norm_num
  have hu_sq_le : u ^ 2 ≤ 3 / 10 := by
    rw [hu_sq]
    have h1 : z ^ (1 / 4 : ℝ) ≤ ((2 : ℝ) ^ (-7 : ℝ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hz0.le hz_le (by norm_num)
    have h2 : ((2 : ℝ) ^ (-7 : ℝ)) ^ (1 / 4 : ℝ) ≤ 3 / 10 := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hpow4 : ((2 : ℝ) ^ ((-7 : ℝ) * (1 / 4 : ℝ))) ^ (4 : ℕ) ≤ (3 / 10 : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      by_contra! hgt
      have hpow_gt : (3 / 10 : ℝ) ^ (4 : ℕ) < ((2 : ℝ) ^ ((-7 : ℝ) * (1 / 4 : ℝ))) ^ (4 : ℕ) :=
        pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      linarith
    linarith
  have hu_le1 : u ≤ 1 := by nlinarith
  have ht_le : 2 * u ^ 2 ≤ 3 / 5 := by linarith
  have hρ_le : ρ ≤ 1 + (16 / 5 : ℝ) * u ^ 2 := by
    have hexp := exp_le_one_add_eight_fifths (by positivity) ht_le
    rw [hu_sq] at hexp
    linarith
  have hρ_lt2 : ρ < 2 := by nlinarith
  have hρ_sq_sub : ρ ^ 2 - 1 ≤ (48 / 5 : ℝ) * u ^ 2 := by
    have h1 : ρ - 1 ≤ (16 / 5 : ℝ) * u ^ 2 := by linarith
    have h2 : ρ + 1 ≤ 3 := by linarith
    nlinarith
  have hsqrt_le : Real.sqrt (ρ ^ 2 - 1) ≤ (16 / 5 : ℝ) * u := by
    have h1 : Real.sqrt (ρ ^ 2 - 1) ≤ Real.sqrt ((48 / 5 : ℝ) * u ^ 2) :=
      Real.sqrt_le_sqrt hρ_sq_sub
    have h2 : Real.sqrt ((48 / 5 : ℝ) * u ^ 2) ≤ (16 / 5 : ℝ) * u := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (16 / 5 : ℝ) * u)]
      refine Real.sqrt_le_sqrt ?_
      nlinarith
    linarith
  have hsqrt_z_le : Real.sqrt z ≤ (3 / 10 : ℝ) * u := by
    rw [← hu4]
    have h3 : u ^ 3 = u ^ 2 * u := by ring
    have h4 : u ^ 4 = u ^ 3 * u := by ring
    nlinarith
  have h1 : ρ * Real.sqrt z ≤ (3 / 5 : ℝ) * u := by
    nlinarith [Real.sqrt_nonneg z]
  have h2 : ρ * Real.sqrt (ρ ^ 2 - 1) ≤ (32 / 5 : ℝ) * u := by
    nlinarith [Real.sqrt_nonneg (ρ ^ 2 - 1)]
  linarith

private lemma large_rho_ineq {ρ δ : ℝ} (hρ1 : 1 < ρ) (hδ0 : 0 < δ)
    (hδ12 : δ ≤ 1 / (2 * ρ ^ 12))
    (hρ_large : Real.exp (2 * (2 * δ) ^ (1 / 4 : ℝ)) < ρ) :
    let L1 := Real.logb ρ (1 / (2 * δ))
    let L := L1 - Real.logb ρ L1
    let k := ⌊L / 2⌋₊ - 1
    2 ≤ k ∧
      2 * δ * ρ ^ (2 * k + 2) ≤ 1 / (2 * ((k : ℝ) + 1)) ∧
      1 - 8 * (Real.log L1 / L1) ≤
        (1 / (2 * ((k : ℝ) + 1))) ^ ((1 : ℝ) / (k : ℝ)) := by
  intro L1 L k
  have hlogρ_pos : 0 < Real.log ρ := Real.log_pos hρ1
  have h2δ_pos : 0 < 2 * δ := by positivity
  have hρ12_le : ρ ^ (12 : ℝ) ≤ 1 / (2 * δ) := by
    rw [Real.rpow_ofNat, le_div_iff₀ h2δ_pos]
    rw [le_div_iff₀ (by positivity)] at hδ12
    linarith
  have hL1_ge12 : 12 ≤ L1 := by
    dsimp only [L1, Real.logb]
    rw [le_div_iff₀ hlogρ_pos]
    have hρ12_nat : ρ ^ (12 : ℕ) ≤ 1 / (2 * δ) := by
      simpa [Real.rpow_natCast] using hρ12_le
    have h1 : Real.log (ρ ^ (12 : ℕ)) ≤ Real.log (1 / (2 * δ)) :=
      Real.log_le_log (by positivity) hρ12_nat
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hL1_le_inv_sqrt : L1 ≤ 1 / Real.sqrt (2 * δ) := by
    have h1 := sqrt_mul_log_inv_le h2δ_pos
    have h2 : 2 * (2 * δ) ^ (1 / 4 : ℝ) < Real.log ρ := by
      rw [← Real.log_exp (2 * (2 * δ) ^ (1 / 4 : ℝ))]
      exact Real.log_lt_log (Real.exp_pos _) hρ_large
    dsimp only [L1, Real.logb]
    rw [div_le_div_iff₀ hlogρ_pos (Real.sqrt_pos.mpr h2δ_pos), one_mul]
    nlinarith [Real.log_pos (by
      have : 1 < 1 / (2 * δ) := by
        have : 1 < ρ ^ (12 : ℝ) := Real.one_lt_rpow hρ1 (by norm_num)
        linarith
      exact this)]
  have hlogL1_le : Real.logb ρ L1 ≤ (1 / 2 : ℝ) * L1 := by
    have h1 : L1 ≤ (1 / (2 * δ)) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one]
      exact hL1_le_inv_sqrt
    dsimp only [L1, Real.logb]
    have h2 : Real.log (Real.log (1 / (2 * δ)) / Real.log ρ) ≤
        Real.log ((1 / (2 * δ)) ^ (1 / 2 : ℝ)) :=
      Real.log_le_log (by linarith : 0 < L1) h1
    rw [Real.log_rpow (by positivity)] at h2
    have h3 : Real.log (Real.log (1 / (2 * δ)) / Real.log ρ) / Real.log ρ ≤
        ((1 / 2 : ℝ) * Real.log (1 / (2 * δ))) / Real.log ρ :=
      div_le_div_of_nonneg_right h2 hlogρ_pos.le
    linarith [show ((1 / 2 : ℝ) * Real.log (1 / (2 * δ))) / Real.log ρ =
      (1 / 2 : ℝ) * (Real.log (1 / (2 * δ)) / Real.log ρ) by ring]
  have hlogL1_pos : 0 < Real.logb ρ L1 :=
    Real.logb_pos hρ1 (by linarith)
  have hL_ge : (1 / 2 : ℝ) * L1 ≤ L := by dsimp only [L]; linarith
  have hL_le : L ≤ L1 := by dsimp only [L]; linarith
  have hL_ge6 : 6 ≤ L := by linarith
  have hfloor_ge3 : 3 ≤ ⌊L / 2⌋₊ :=
    Nat.le_floor (by norm_num; linarith)
  have hk_ge2 : 2 ≤ k := by dsimp only [k]; omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2k2_le_L : (2 * (k : ℝ) + 2) ≤ L := by
    have hfl : ((⌊L / 2⌋₊ : ℕ) : ℝ) ≤ L / 2 := Nat.floor_le (by linarith)
    have hcast : (k : ℝ) + 1 = (⌊L / 2⌋₊ : ℕ) := by
      dsimp only [k]
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      ring
    linarith
  have hk_ge_L4 : L / 4 ≤ (k : ℝ) := by
    by_cases hL8 : L < 8
    · have hfl_lt4 : ⌊L / 2⌋₊ < 4 := (Nat.floor_lt' (by norm_num : (4 : ℕ) ≠ 0)).mpr (by linarith)
      have hfl_eq3 : ⌊L / 2⌋₊ = 3 := by omega
      have hk_eq2 : (k : ℝ) = 2 := by dsimp only [k]; rw [hfl_eq3]; norm_num
      linarith
    · push Not at hL8
      have hlt : L / 2 - 1 < (⌊L / 2⌋₊ : ℕ) := Nat.sub_one_lt_floor (L / 2)
      have hcast : (k : ℝ) = (⌊L / 2⌋₊ : ℕ) - 1 := by
        dsimp only [k]
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
  have hbound1 : 2 * δ * ρ ^ (2 * k + 2) ≤ 1 / (2 * ((k : ℝ) + 1)) := by
    have hpow_le : ρ ^ (2 * k + 2) ≤ ρ ^ L := by
      rw [← Real.rpow_natCast]
      push_cast
      exact Real.rpow_le_rpow_of_exponent_le hρ1.le h2k2_le_L
    have hρL : ρ ^ L = (1 / (2 * δ)) / L1 := by
      dsimp only [L]
      rw [Real.rpow_sub (by positivity : (0 : ℝ) < ρ),
        Real.rpow_logb (by positivity) hρ1.ne' (by positivity),
        Real.rpow_logb (by positivity) hρ1.ne' (by linarith)]
    have hmul : (2 * (k : ℝ) + 2) * ρ ^ (2 * k + 2) ≤ 1 / (2 * δ) := by
      calc
        (2 * (k : ℝ) + 2) * ρ ^ (2 * k + 2)
            ≤ L * ρ ^ L := mul_le_mul h2k2_le_L hpow_le (by positivity) (by linarith)
        _ = L * ((1 / (2 * δ)) / L1) := by rw [hρL]
        _ ≤ L1 * ((1 / (2 * δ)) / L1) := by gcongr
        _ = 1 / (2 * δ) := mul_div_cancel₀ _ (by linarith)
    rw [le_div_iff₀ (by positivity)]
    have h2k2 : 2 * δ * ρ ^ (2 * k + 2) * (2 * ((k : ℝ) + 1)) =
        2 * δ * ((2 * (k : ℝ) + 2) * ρ ^ (2 * k + 2)) := by ring
    rw [h2k2, ← le_div_iff₀' h2δ_pos]
    exact hmul
  have hbound2 : 1 - 8 * (Real.log L1 / L1) ≤
      (1 / (2 * ((k : ℝ) + 1))) ^ ((1 : ℝ) / (k : ℝ)) := by
    have hpos_base : 0 < 1 / (2 * ((k : ℝ) + 1)) := by positivity
    rw [Real.rpow_def_of_pos hpos_base, one_div, Real.log_inv]
    have hexp := Real.add_one_le_exp (-Real.log (2 * ((k : ℝ) + 1)) * ((1 : ℝ) / (k : ℝ)))
    have hlog_le : Real.log (2 * ((k : ℝ) + 1)) ≤ Real.log L1 :=
      Real.log_le_log (by positivity) (by linarith)
    have hlogL1_nonneg : 0 ≤ Real.log L1 := Real.log_nonneg (by linarith)
    have hdiv_le : Real.log (2 * ((k : ℝ) + 1)) / (k : ℝ) ≤ 8 * (Real.log L1 / L1) := by
      calc
        Real.log (2 * ((k : ℝ) + 1)) / (k : ℝ)
            ≤ Real.log L1 / (k : ℝ) := div_le_div_of_nonneg_right hlog_le hk_pos.le
        _ ≤ Real.log L1 / (L / 4) := div_le_div_of_nonneg_left hlogL1_nonneg (by linarith) hk_ge_L4
        _ ≤ Real.log L1 / (((1 / 2 : ℝ) * L1) / 4) :=
              div_le_div_of_nonneg_left hlogL1_nonneg (by linarith) (by linarith)
        _ = 8 * (Real.log L1 / L1) := by ring
    have hmul_div : -Real.log (2 * ((k : ℝ) + 1)) * ((1 : ℝ) / (k : ℝ)) =
        -(Real.log (2 * ((k : ℝ) + 1)) / (k : ℝ)) := by ring
    linarith
  exact ⟨hk_ge2, hbound1, hbound2⟩

private lemma small_rho_autoConv_bound {f : ℝ → ℝ}
    (hf : Integrable f) (hf2 : Integrable (fun x ↦ f x ^ 2))
    (hf_nonneg : ∀ x, 0 ≤ f x) (hsupp : Function.support f ⊆ Set.Icc (0 : ℝ) 1)
    {L1 L2 ρ s : ℝ} (hL1 : 0 < L1) (h1_lt_ρ : 1 < ρ)
    (hf_Icc : ∫ x in Set.Icc (0 : ℝ) 1, f x = L1)
    (hf2_Icc : ∫ x in Set.Icc (0 : ℝ) 1, f x ^ 2 = ∫ x, f x ^ 2)
    (hL2_sq : L2 ^ 2 = ∫ x, f x ^ 2) (hL2_eq : L2 = ρ * L1)
    (hvar : ∫ x in Set.Icc (0 : ℝ) 1, (f x - L1) ^ 2 = (ρ ^ 2 - 1) * L1 ^ 2)
    (hs_pos : 0 < s) (hs_le1 : s ≤ 1) :
    1 - ρ * Real.sqrt s - ρ * Real.sqrt (ρ ^ 2 - 1) ≤ autoConv f s / L1 ^ 2 := by
  have hI_sub : Set.Icc (0 : ℝ) (1 - s) ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc_right (by linarith)
  have hconv_s : autoConv f s = ∫ t in Set.Icc (0 : ℝ) (1 - s), f t * f (t + s) := by
    rw [autoConv_def, ← integral_indicator measurableSet_Icc]
    congr 1 with t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) (1 - s)
    · rw [Set.indicator_of_mem ht, add_comm s t]
    · rw [Set.indicator_of_notMem ht]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with hlt | hgt
      · have hft : f t = 0 := Function.notMem_support.mp fun h ↦ by linarith [(hsupp h).1]
        simp [hft]
      · have hfts : f (s + t) = 0 :=
          Function.notMem_support.mp fun h ↦ by linarith [(hsupp h).2]
        simp [hfts]
  have htail : ∫ t in Set.Ioc (1 - s) 1, f t ≤ Real.sqrt s * L2 := by
    have hL2_pos : 0 < L2 := by rw [hL2_eq]; positivity
    let c := L2 / Real.sqrt s
    have hc : 0 < c := div_pos hL2_pos (Real.sqrt_pos.mpr hs_pos)
    have hsub_tail : Set.Ioc (1 - s) 1 ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
      ⟨by linarith [hx.1], hx.2⟩
    have hc_int : IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioc (1 - s) 1) :=
      integrableOn_const (hs := by simp)
    calc
      ∫ t in Set.Ioc (1 - s) 1, f t
          ≤ ∫ t in Set.Ioc (1 - s) 1, (c + f t ^ 2 / c) / 2 := by
            refine setIntegral_mono_ae hf.integrableOn
              ((hc_int.add (hf2.integrableOn.div_const c)).div_const 2)
              (Filter.Eventually.of_forall fun t ↦ ?_)
            dsimp only
            have hsq : 0 ≤ (c - f t) ^ 2 := sq_nonneg _
            have hdiv : (c + f t ^ 2 / c) * c = c ^ 2 + f t ^ 2 := by
              field_simp [hc.ne']
            rw [le_div_iff₀ zero_lt_two]
            exact le_of_mul_le_mul_right (by nlinarith) hc
      _ = (c * s + (∫ t in Set.Ioc (1 - s) 1, f t ^ 2) / c) / 2 := by
            rw [integral_div (2 : ℝ) (fun t : ℝ ↦ c + f t ^ 2 / c),
              integral_add (f := fun _ : ℝ ↦ c) (g := fun t : ℝ ↦ f t ^ 2 / c)
                hc_int (hf2.integrableOn.div_const c),
              integral_div c (fun t : ℝ ↦ f t ^ 2), setIntegral_const,
              Measure.real_def, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - (1 - s)), smul_eq_mul]
            ring
      _ ≤ (c * s + (∫ t in Set.Icc (0 : ℝ) 1, f t ^ 2) / c) / 2 := by
            have hmono : ∫ t in Set.Ioc (1 - s) 1, f t ^ 2 ≤
                ∫ t in Set.Icc (0 : ℝ) 1, f t ^ 2 :=
              setIntegral_mono_set hf2.integrableOn
                (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
                (Filter.Eventually.of_forall fun _ ht ↦ hsub_tail ht)
            gcongr
      _ = Real.sqrt s * L2 := by
            rw [hf2_Icc, ← hL2_sq]
            dsimp only [c]
            field_simp [hs_pos.ne', hL2_pos.ne', (Real.sqrt_pos.mpr hs_pos).ne']
            rw [Real.sq_sqrt hs_pos.le]
            ring
  have hmain_term : (1 - ρ * Real.sqrt s) * L1 ^ 2 ≤
      ∫ t in Set.Icc (0 : ℝ) (1 - s), f t * L1 := by
    have hunion : Set.Icc (0 : ℝ) (1 - s) ∪ Set.Ioc (1 - s) 1 = Set.Icc (0 : ℝ) 1 :=
      Set.Icc_union_Ioc_eq_Icc (sub_nonneg.mpr hs_le1) (by linarith)
    have hdisj : Disjoint (Set.Icc (0 : ℝ) (1 - s)) (Set.Ioc (1 - s) 1) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
    have hsplit : ∫ t in Set.Icc (0 : ℝ) 1, f t =
        (∫ t in Set.Icc (0 : ℝ) (1 - s), f t) + ∫ t in Set.Ioc (1 - s) 1, f t := by
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hf.integrableOn hf.integrableOn]
    rw [integral_mul_const]
    have h1 : L1 - Real.sqrt s * L2 ≤ ∫ t in Set.Icc (0 : ℝ) (1 - s), f t := by linarith
    have h2 : (L1 - Real.sqrt s * L2) * L1 = (1 - ρ * Real.sqrt s) * L1 ^ 2 := by
      rw [hL2_eq]; ring
    nlinarith
  let V : ℝ := (ρ ^ 2 - 1) * L1 ^ 2
  have hV_pos : 0 < V := mul_pos (by nlinarith) (sq_pos_of_pos hL1)
  have hL2_pos : 0 < L2 := by rw [hL2_eq]; positivity
  have hL1sq_Icc : IntegrableOn (fun _ : ℝ ↦ L1 ^ 2) (Set.Icc (0 : ℝ) 1) :=
    integrableOn_const (hs := by simp)
  have hshift_var : ∫ t in Set.Icc (0 : ℝ) (1 - s), (f (t + s) - L1) ^ 2 ≤ V := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (sub_nonneg.mpr hs_le1),
      intervalIntegral.integral_comp_add_right (fun u ↦ (f u - L1) ^ 2) s,
      zero_add, sub_add_cancel, intervalIntegral.integral_of_le hs_le1,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hdiff_int : Integrable (fun u ↦ (f u - L1) ^ 2)
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      have heq : ∀ u : ℝ, (f u - L1) ^ 2 = f u ^ 2 - 2 * L1 * f u + L1 ^ 2 := fun u ↦ by ring
      simp_rw [heq]
      exact (hf2.integrableOn.sub (hf.const_mul (2 * L1)).integrableOn).add hL1sq_Icc
    calc
      ∫ u in Set.Icc s 1, (f u - L1) ^ 2
          ≤ ∫ u in Set.Icc (0 : ℝ) 1, (f u - L1) ^ 2 :=
            setIntegral_mono_set hdiff_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
              (Filter.Eventually.of_forall fun _ hu ↦ ⟨by linarith [hu.1], hu.2⟩)
      _ = V := hvar
  have herr_term : |∫ t in Set.Icc (0 : ℝ) (1 - s), f t * (f (t + s) - L1)| ≤
      ρ * Real.sqrt (ρ ^ 2 - 1) * L1 ^ 2 := by
    let c := Real.sqrt V / L2
    have hc : 0 < c := div_pos (Real.sqrt_pos.mpr hV_pos) hL2_pos
    have hi_prod : IntegrableOn (fun t ↦ f t * (f (t + s) - L1)) (Set.Icc (0 : ℝ) (1 - s)) := by
      have heq : (fun t ↦ f t * (f (t + s) - L1)) = fun t ↦ f t * f (s + t) - L1 * f t := by
        ext t; rw [add_comm s t]; ring
      rw [heq]
      exact ((integrable_mul_shift hf hf2 s).integrableOn.sub
        (hf.const_mul L1).integrableOn).mono_set hI_sub
    have hi_f2 : IntegrableOn (fun t ↦ f t ^ 2) (Set.Icc (0 : ℝ) (1 - s)) :=
      hf2.integrableOn.mono_set hI_sub
    have hi_g2 : IntegrableOn (fun t ↦ (f (t + s) - L1) ^ 2) (Set.Icc (0 : ℝ) (1 - s)) := by
      have heq : ∀ t : ℝ, (f (t + s) - L1) ^ 2 =
          f (t + s) ^ 2 - 2 * L1 * f (t + s) + L1 ^ 2 := fun t ↦ by ring
      simp_rw [heq]
      exact (((hf2.comp_add_right s).integrableOn.sub
        ((hf.comp_add_right s).const_mul (2 * L1)).integrableOn).add hL1sq_Icc).mono_set hI_sub
    calc
      |∫ t in Set.Icc (0 : ℝ) (1 - s), f t * (f (t + s) - L1)|
          ≤ ∫ t in Set.Icc (0 : ℝ) (1 - s), |f t * (f (t + s) - L1)| :=
            abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Icc (0 : ℝ) (1 - s), (c * f t ^ 2 + (f (t + s) - L1) ^ 2 / c) / 2 := by
            refine setIntegral_mono_ae hi_prod.abs
              (((hi_f2.const_mul c).add (hi_g2.div_const c)).div_const 2)
              (Filter.Eventually.of_forall fun t ↦ ?_)
            dsimp only
            rw [abs_mul, abs_of_nonneg (hf_nonneg t)]
            have hsq : 0 ≤ (c * f t - |f (t + s) - L1|) ^ 2 := sq_nonneg _
            rw [sub_sq, mul_pow, sq_abs] at hsq
            have hdiv : (c * f t ^ 2 + (f (t + s) - L1) ^ 2 / c) * c =
                c ^ 2 * f t ^ 2 + (f (t + s) - L1) ^ 2 := by
              field_simp [hc.ne']
            rw [le_div_iff₀ zero_lt_two]
            exact le_of_mul_le_mul_right (by nlinarith) hc
      _ = (c * (∫ t in Set.Icc (0 : ℝ) (1 - s), f t ^ 2) +
            (∫ t in Set.Icc (0 : ℝ) (1 - s), (f (t + s) - L1) ^ 2) / c) / 2 := by
            rw [integral_div,
              integral_add (f := fun t ↦ c * f t ^ 2) (g := fun t ↦ (f (t + s) - L1) ^ 2 / c)
                (hi_f2.const_mul c) (hi_g2.div_const c),
              integral_const_mul, integral_div]
      _ ≤ (c * (∫ t in Set.Icc (0 : ℝ) 1, f t ^ 2) + V / c) / 2 := by
            have hmono : ∫ t in Set.Icc (0 : ℝ) (1 - s), f t ^ 2 ≤
                ∫ t in Set.Icc (0 : ℝ) 1, f t ^ 2 :=
              setIntegral_mono_set hf2.integrableOn
                (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
                (Filter.Eventually.of_forall fun _ ht ↦ hI_sub ht)
            gcongr
      _ = ρ * Real.sqrt (ρ ^ 2 - 1) * L1 ^ 2 := by
            rw [hf2_Icc, ← hL2_sq]
            dsimp only [c, V]
            rw [Real.sqrt_mul (by nlinarith), Real.sqrt_sq hL1.le, hL2_eq]
            have hsq_pos : 0 < Real.sqrt (ρ ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
            field_simp [hL1.ne', (by linarith : ρ ≠ 0), hsq_pos.ne']
            rw [Real.sq_sqrt (by nlinarith)]
            ring
  have hsplit_conv : autoConv f s =
      (∫ t in Set.Icc (0 : ℝ) (1 - s), f t * L1) +
        ∫ t in Set.Icc (0 : ℝ) (1 - s), f t * (f (t + s) - L1) := by
    rw [hconv_s]
    have hi1 : IntegrableOn (fun t ↦ f t * L1) (Set.Icc (0 : ℝ) (1 - s)) :=
      (hf.mul_const L1).integrableOn.mono_set hI_sub
    have hi2 : IntegrableOn (fun t ↦ f t * (f (t + s) - L1)) (Set.Icc (0 : ℝ) (1 - s)) := by
      have heq : (fun t ↦ f t * (f (t + s) - L1)) = fun t ↦ f t * f (s + t) - L1 * f t := by
        ext t; rw [add_comm s t]; ring
      rw [heq]
      exact ((integrable_mul_shift hf hf2 s).integrableOn.sub
        (hf.const_mul L1).integrableOn).mono_set hI_sub
    have hcongr : (fun t ↦ f t * f (t + s)) =
        (fun t ↦ f t * L1) + fun t ↦ f t * (f (t + s) - L1) := by
      ext t; dsimp only [Pi.add_apply]; ring
    rw [hcongr]
    exact integral_add hi1 hi2
  have herr_low := (abs_le.mp herr_term).1
  rw [le_div_iff₀ (sq_pos_of_pos hL1), hsplit_conv]
  linarith

private lemma large_rho_sSup_ge {f : ℝ → ℝ}
    (hf : Integrable f) (hf2 : Integrable (fun x ↦ f x ^ 2))
    (hf_nonneg : ∀ x, 0 ≤ f x) (hsupp : Function.support f ⊆ Set.Icc (0 : ℝ) 1)
    {L1 L2 ρ δ ω : ℝ} (hL1 : 0 < L1) (h1_lt_ρ : 1 < ρ) (hδ_pos : 0 < δ)
    (hδ8 : δ ≤ 1 / (2 ^ 8 : ℝ)) (hδ12 : δ ≤ 1 / (2 * ρ ^ 12))
    (hL1_eq : ∫ x, f x = L1) (hL2_sq : L2 ^ 2 = ∫ x, f x ^ 2) (hL2_eq : L2 = ρ * L1)
    (hω_nonneg : 0 ≤ ω)
    (hle_ω : ∀ x ∈ Set.Icc (-1 : ℝ) 1 \ Set.Icc (-δ) δ, autoConv f x / L1 ^ 2 ≤ ω)
    (hρ_large : Real.exp (2 * (2 * δ) ^ (1 / 4 : ℝ)) < ρ) :
    1 - 8 * (Real.log (Real.logb ρ (1 / (2 * δ))) / Real.logb ρ (1 / (2 * δ))) ≤ ω := by
  obtain ⟨hk_ge2, hbound1, hbound2⟩ := large_rho_ineq h1_lt_ρ hδ_pos hδ12 hρ_large
  let L₁ := Real.logb ρ (1 / (2 * δ))
  let L := L₁ - Real.logb ρ L₁
  let k := ⌊L / 2⌋₊ - 1
  let D : Set ℝ := Set.Icc (-1 : ℝ) 1 \ Set.Icc (-δ) δ
  have henergy : L1 ^ (2 * k + 2) ≤ ((k : ℝ) + 1) * ∫ x : ℝ, (autoConv f x) ^ (k + 1) := by
    rw [← hL1_eq]
    exact integral_pow_le_mul_integral_autoConv_pow k hf hf2 hf_nonneg hsupp
  have hint_Icc : ∫ x : ℝ, (autoConv f x) ^ (k + 1) =
      ∫ x in Set.Icc (-1 : ℝ) 1, (autoConv f x) ^ (k + 1) := by
    rw [← integral_indicator measurableSet_Icc]
    congr 1 with x
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · simp [hx]
    · have habs : 1 < |x| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with hlt | hgt
        · exact lt_abs.mpr (Or.inr (by linarith))
        · exact lt_abs.mpr (Or.inl hgt)
      simp [hx, autoConv_eq_zero_of_one_lt_abs hsupp habs]
  have hsub_δ : Set.Icc (-δ) δ ⊆ Set.Icc (-1 : ℝ) 1 :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hpart1 : ∫ x in Set.Icc (-δ) δ, (autoConv f x) ^ (k + 1) ≤
      2 * δ * ρ ^ (2 * k + 2) * L1 ^ (2 * k + 2) := by
    have hpt : ∀ x : ℝ, (autoConv f x) ^ (k + 1) ≤ ρ ^ (2 * k + 2) * L1 ^ (2 * k + 2) := by
      intro x
      have hle : autoConv f x ≤ ρ ^ 2 * L1 ^ 2 := by
        calc
          autoConv f x ≤ ∫ t : ℝ, f t ^ 2 := autoConv_le_integral_sq hf hf2 x
          _ = L2 ^ 2 := hL2_sq.symm
          _ = (ρ * L1) ^ 2 := by rw [hL2_eq]
          _ = ρ ^ 2 * L1 ^ 2 := by ring
      have h2k : 2 * (k + 1) = 2 * k + 2 := by ring
      calc
        (autoConv f x) ^ (k + 1) ≤ (ρ ^ 2 * L1 ^ 2) ^ (k + 1) :=
          pow_le_pow_left₀ (autoConv_nonneg hf_nonneg x) hle _
        _ = ρ ^ (2 * k + 2) * L1 ^ (2 * k + 2) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, h2k]
    calc
      ∫ x in Set.Icc (-δ) δ, (autoConv f x) ^ (k + 1)
          ≤ ∫ _ in Set.Icc (-δ) δ, (ρ ^ (2 * k + 2) * L1 ^ (2 * k + 2)) :=
            setIntegral_mono_on
              ((integrable_autoConv_pow k hf hf2 hf_nonneg hsupp).integrableOn)
              (integrableOn_const (hs := by simp))
              measurableSet_Icc fun x _ ↦ hpt x
      _ = 2 * δ * ρ ^ (2 * k + 2) * L1 ^ (2 * k + 2) := by
            rw [setIntegral_const]
            simp [hδ_pos.le]
            ring
  have hpart2 : ∫ x in D, (autoConv f x) ^ (k + 1) ≤ ω ^ k * L1 ^ (2 * k + 2) := by
    have hpt : ∀ x ∈ D, (autoConv f x) ^ (k + 1) ≤ (ω ^ k * L1 ^ (2 * k)) * autoConv f x := by
      intro x hx
      have hle : autoConv f x ≤ ω * L1 ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hL1)).mp (hle_ω x hx)
      calc
        (autoConv f x) ^ (k + 1) = (autoConv f x) ^ k * autoConv f x := pow_succ _ k
        _ ≤ (ω * L1 ^ 2) ^ k * autoConv f x :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (autoConv_nonneg hf_nonneg x) hle k)
              (autoConv_nonneg hf_nonneg x)
        _ = (ω ^ k * L1 ^ (2 * k)) * autoConv f x := by rw [mul_pow, ← pow_mul]
    have hint_auto : Integrable (autoConv f) := by
      simpa using integrable_autoConv_pow 0 hf hf2 hf_nonneg hsupp
    calc
      ∫ x in D, (autoConv f x) ^ (k + 1)
          ≤ ∫ x in D, (ω ^ k * L1 ^ (2 * k)) * autoConv f x :=
            setIntegral_mono_on
              ((integrable_autoConv_pow k hf hf2 hf_nonneg hsupp).integrableOn)
              (hint_auto.const_mul _).integrableOn
              (measurableSet_Icc.diff measurableSet_Icc) hpt
      _ = (ω ^ k * L1 ^ (2 * k)) * ∫ x in D, autoConv f x := integral_const_mul _ _
      _ ≤ (ω ^ k * L1 ^ (2 * k)) * ∫ x : ℝ, autoConv f x :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hint_auto
                (Filter.Eventually.of_forall (autoConv_nonneg hf_nonneg)))
              (by positivity)
      _ = (ω ^ k * L1 ^ (2 * k)) * L1 ^ 2 := by rw [integral_autoConv hf, hL1_eq]
      _ = ω ^ k * L1 ^ (2 * k + 2) := by
            rw [mul_assoc, ← pow_add]
  have hint_split : ∫ x : ℝ, (autoConv f x) ^ (k + 1) ≤
      2 * δ * ρ ^ (2 * k + 2) * L1 ^ (2 * k + 2) + ω ^ k * L1 ^ (2 * k + 2) := by
    rw [hint_Icc, ← Set.union_sdiff_cancel hsub_δ,
      setIntegral_union disjoint_sdiff_self_right (measurableSet_Icc.diff measurableSet_Icc)
        ((integrable_autoConv_pow k hf hf2 hf_nonneg hsupp).integrableOn)
        ((integrable_autoConv_pow k hf hf2 hf_nonneg hsupp).integrableOn)]
    linarith
  have hL1_pow_pos : 0 < L1 ^ (2 * k + 2) := pow_pos hL1 _
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hωk_ge : 1 / (2 * ((k : ℝ) + 1)) ≤ ω ^ k := by
    have h1 : L1 ^ (2 * k + 2) ≤ ((k : ℝ) + 1) *
        (2 * δ * ρ ^ (2 * k + 2) * L1 ^ (2 * k + 2) + ω ^ k * L1 ^ (2 * k + 2)) :=
      henergy.trans (mul_le_mul_of_nonneg_left hint_split hk1_pos.le)
    have h2 : 1 ≤ ((k : ℝ) + 1) * (2 * δ * ρ ^ (2 * k + 2) + ω ^ k) := by
      have h3 : (1 : ℝ) * L1 ^ (2 * k + 2) ≤
          (((k : ℝ) + 1) * (2 * δ * ρ ^ (2 * k + 2) + ω ^ k)) * L1 ^ (2 * k + 2) := by
        linarith
      exact le_of_mul_le_mul_right h3 hL1_pow_pos
    have h3 : 1 / ((k : ℝ) + 1) ≤ 2 * δ * ρ ^ (2 * k + 2) + ω ^ k := by
      rwa [div_le_iff₀' hk1_pos]
    have h4 : 1 / ((k : ℝ) + 1) - 1 / (2 * ((k : ℝ) + 1)) = 1 / (2 * ((k : ℝ) + 1)) := by
      field_simp
      ring
    linarith
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hω_ge_rpow : (1 / (2 * ((k : ℝ) + 1))) ^ ((1 : ℝ) / (k : ℝ)) ≤ ω := by
    calc
      (1 / (2 * ((k : ℝ) + 1))) ^ ((1 : ℝ) / (k : ℝ))
          ≤ (ω ^ k) ^ ((1 : ℝ) / (k : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hωk_ge (by positivity)
      _ = ω := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hω_nonneg, mul_one_div_cancel hk_ne,
              Real.rpow_one]
  linarith

/-- Theorem 6 (`\label{t:fan}`, `\label{f:f_sup}`): lower bound on the supremum of normalized
autoconvolution outside $[-\delta, \delta]$ for a non-constant nonnegative function supported on
$[0, 1]$. -/
theorem sSup_autoConv_div_sq_ge {f : ℝ → ℝ}
    (hf : Integrable f) (hf2 : Integrable (fun x ↦ f x ^ 2))
    (hf_nonneg : ∀ x, 0 ≤ f x) (hsupp : Function.support f ⊆ Set.Icc (0 : ℝ) 1)
    (hL1 : 0 < ∫ x, f x)
    (hnot_const : ¬ ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1), f x = ∫ t, f t)
    {δ : ℝ} (hδ_pos : 0 < δ) :
    let L1 := ∫ x, f x
    let L2 := Real.sqrt (∫ x, f x ^ 2)
    let ρ := L2 / L1
    δ ≤ min (1 / (2 * ρ ^ 12)) (1 / (2 ^ 8 : ℝ)) →
      1 - 8 * max ((2 * δ) ^ ((1 / 8 : ℝ)))
          (Real.log (Real.logb ρ (1 / (2 * δ))) / Real.logb ρ (1 / (2 * δ))) ≤
        sSup ((fun x ↦ autoConv f x / L1 ^ 2) '' (Set.Icc (-1 : ℝ) 1 \ Set.Icc (-δ) δ)) := by
  intro L1 L2 ρ hδ_le
  have hδ8 : δ ≤ 1 / (2 ^ 8 : ℝ) := le_trans hδ_le (min_le_right _ _)
  have hδ12 : δ ≤ 1 / (2 * ρ ^ 12) := le_trans hδ_le (min_le_left _ _)
  have hset_eq : ∀ g : ℝ → ℝ, (∀ x ∉ Set.Icc (0 : ℝ) 1, g x = 0) →
      ∫ x in Set.Icc (0 : ℝ) 1, g x = ∫ x, g x := by
    intro g hg0
    rw [← integral_indicator measurableSet_Icc]
    congr 1 with x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx, hg0]
  have hf_Icc : ∫ x in Set.Icc (0 : ℝ) 1, f x = L1 :=
    hset_eq f fun x hx ↦ Function.notMem_support.mp fun h ↦ hx (hsupp h)
  have hf2_Icc : ∫ x in Set.Icc (0 : ℝ) 1, f x ^ 2 = ∫ x, f x ^ 2 :=
    hset_eq (fun x ↦ f x ^ 2) fun x hx ↦ by
      rw [Function.notMem_support.mp fun h ↦ hx (hsupp h), sq, zero_mul]
  have hvar : ∫ x in Set.Icc (0 : ℝ) 1, (f x - L1) ^ 2 = (∫ x, f x ^ 2) - L1 ^ 2 := by
    have hi1 : IntegrableOn (fun x ↦ f x ^ 2) (Set.Icc (0 : ℝ) 1) := hf2.integrableOn
    have hi2 : IntegrableOn (fun x ↦ 2 * L1 * f x) (Set.Icc (0 : ℝ) 1) :=
      (hf.const_mul (2 * L1)).integrableOn
    have hi3 : IntegrableOn (fun _ : ℝ ↦ L1 ^ 2) (Set.Icc (0 : ℝ) 1) :=
      integrableOn_const (hs := by simp)
    calc
      ∫ x in Set.Icc (0 : ℝ) 1, (f x - L1) ^ 2
          = ∫ x in Set.Icc (0 : ℝ) 1,
              (((fun t : ℝ ↦ f t ^ 2) - fun t : ℝ ↦ 2 * L1 * f t) + fun _ : ℝ ↦ L1 ^ 2) x := by
            congr 1 with x; dsimp only [Pi.add_apply, Pi.sub_apply]; ring
      _ = (∫ x in Set.Icc (0 : ℝ) 1, ((fun t : ℝ ↦ f t ^ 2) - fun t : ℝ ↦ 2 * L1 * f t) x) +
            ∫ _ in Set.Icc (0 : ℝ) 1, L1 ^ 2 :=
            integral_add (hi1.sub hi2) hi3
      _ = ((∫ x in Set.Icc (0 : ℝ) 1, f x ^ 2) - ∫ x in Set.Icc (0 : ℝ) 1, 2 * L1 * f x) +
            ∫ _ in Set.Icc (0 : ℝ) 1, L1 ^ 2 :=
            congrArg (· + ∫ _ in Set.Icc (0 : ℝ) 1, L1 ^ 2) (integral_sub hi1 hi2)
      _ = (∫ x, f x ^ 2) - L1 ^ 2 := by
            rw [integral_const_mul, setIntegral_const, hf2_Icc, hf_Icc]
            simp
            ring
  have hvar_pos : 0 < ∫ x in Set.Icc (0 : ℝ) 1, (f x - L1) ^ 2 := by
    rw [lt_iff_le_and_ne]
    refine ⟨setIntegral_nonneg measurableSet_Icc fun x _ ↦ sq_nonneg _, fun hzero ↦ hnot_const ?_⟩
    have hdiff_int : Integrable (fun x ↦ (f x - L1) ^ 2) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      have heq : ∀ x : ℝ, (f x - L1) ^ 2 = f x ^ 2 - 2 * L1 * f x + L1 ^ 2 := fun x ↦ by ring
      simp_rw [heq]
      exact (hf2.integrableOn.sub (hf.const_mul (2 * L1)).integrableOn).add
        (integrableOn_const (hs := by simp))
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ sq_nonneg (f x - L1)) hdiff_int).mp hzero.symm
    filter_upwards [hae] with x hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  have hL2_sq : L2 ^ 2 = ∫ x, f x ^ 2 :=
    Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg (f x))
  have h1_lt_ρ : 1 < ρ := by
    have hL1_lt_L2 : L1 < L2 := by
      calc
        L1 = Real.sqrt (L1 ^ 2) := (Real.sqrt_sq hL1.le).symm
        _ < Real.sqrt (∫ x, f x ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg L1) (by linarith)
    dsimp only [ρ]
    rwa [one_lt_div hL1]
  have hL2_eq : L2 = ρ * L1 := (div_eq_iff hL1.ne').mp rfl
  have hρ_var : (∫ x, f x ^ 2) - L1 ^ 2 = (ρ ^ 2 - 1) * L1 ^ 2 := by rw [← hL2_sq, hL2_eq]; ring
  let D : Set ℝ := Set.Icc (-1 : ℝ) 1 \ Set.Icc (-δ) δ
  let S_img : Set ℝ := (fun x ↦ autoConv f x / L1 ^ 2) '' D
  have h2δ_mem : 2 * δ ∈ D := by
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [Set.mem_Icc, not_and_or, not_le, not_le]
    exact Or.inr (by linarith)
  have hS_bdd : BddAbove S_img := by
    refine ⟨ρ ^ 2, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    rw [div_le_iff₀ (sq_pos_of_pos hL1)]
    calc
      autoConv f x ≤ ∫ t : ℝ, f t ^ 2 := autoConv_le_integral_sq hf hf2 x
      _ = L2 ^ 2 := hL2_sq.symm
      _ = ρ ^ 2 * L1 ^ 2 := by rw [hL2_eq]; ring
  let ω : ℝ := sSup S_img
  have hle_ω : ∀ x ∈ D, autoConv f x / L1 ^ 2 ≤ ω := fun x hx ↦
    le_csSup hS_bdd ⟨x, hx, rfl⟩
  have hω_nonneg : 0 ≤ ω :=
    le_trans (div_nonneg (autoConv_nonneg hf_nonneg (2 * δ)) (sq_nonneg L1)) (hle_ω (2 * δ) h2δ_mem)
  by_cases hρ_case : ρ ≤ Real.exp (2 * (2 * δ) ^ (1 / 4 : ℝ))
  · have hlow := small_rho_autoConv_bound hf hf2 hf_nonneg hsupp hL1 h1_lt_ρ hf_Icc hf2_Icc
      hL2_sq hL2_eq (by linarith) (by positivity) (by linarith : 2 * δ ≤ 1)
    have hsm := small_rho_ineq h1_lt_ρ hδ_pos hδ8 hρ_case
    have hω_ge := hle_ω (2 * δ) h2δ_mem
    have hmax := le_max_left ((2 * δ) ^ ((1 / 8 : ℝ)))
      (Real.log (Real.logb ρ (1 / (2 * δ))) / Real.logb ρ (1 / (2 * δ)))
    linarith
  · push Not at hρ_case
    have hlg := large_rho_sSup_ge hf hf2 hf_nonneg hsupp hL1 h1_lt_ρ hδ_pos hδ8 hδ12
      rfl hL2_sq hL2_eq hω_nonneg hle_ω hρ_case
    have hmax := le_max_right ((2 * δ) ^ ((1 / 8 : ℝ)))
      (Real.log (Real.logb ρ (1 / (2 * δ))) / Real.logb ρ (1 / (2 * δ)))
    linarith

end MainTheorem

end Papers.arxiv_2210_09614
