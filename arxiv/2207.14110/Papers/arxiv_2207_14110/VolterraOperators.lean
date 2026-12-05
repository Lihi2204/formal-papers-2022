module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge González-Camus, "Well-posedness for
   Cauchy fractional problems involving discrete convolution operators", arXiv:2207.14110,
   https://arxiv.org/abs/2207.14110. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14110.ResolventComparison
public import Papers.arxiv_2207_14110.VolterraKernels
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Nemytskii Superposition, Duhamel Mild Operators, and Shifted Mild Equivalence

Section 3 mild-solution operator setup of Jorge González-Camus (`arXiv:2207.14110`), in Lean
with standard Lean axioms: the Nemytskii superposition operator `nemytskii` on
$\ell^\infty(\mathbb{Z})$, the unshifted and $-\rho I$-shifted Duhamel mild-solution operators
`mildOp` ($\mathcal{M}_\beta$) and `shiftedMildOp` ($\mathcal{K}_\beta$), interval integrability
of $s \mapsto P_\beta(a; t - s) h(s)$, and the full variation-of-constants equivalence
`mildOp_eq_shiftedMildOp_iff` via Bochner Fubini.

## Main declarations

* `nemytskii`, `nemytskii_apply_of_memℓp`, `memℓp_nemytskii_of_le`, `nemytskii_apply_of_le`,
  `norm_nemytskii_le`, `nemytskii_shiftedNonlin_eq`.
* `mildOp`, `mildOp_def`, `mildOp_zero`.
* `shiftedMildOp`, `shiftedMildOp_def`, `shiftedMildOp_apply`, `shiftedMildOp_zero`.
* `convOpCLMInf`, `convOpCLMInf_apply`.
* `intervalIntegrable_convOp_integralResolventKernel`, `mildOp_eq_shiftedMildOp_iff`.

## Source correspondence

* Section 3 (`main.tex`, lines 419–422, 468–473):
  `\eqref{Auxequation}`, `\eqref{fixedpointoperator}`, and the mild-solution equivalence between
  the unshifted problem with nonlinearity $f$ and generator $B$ and the shifted problem with
  $F(x, s) = \rho s + f(x, s)$ and generator $B_\rho = B - \rho I$.

## Formalization notes

* Equation `\eqref{fixedpointoperator}` writes $S_\beta(t)$ and $P_\beta(t - s)$ without
  explicitly indicating the $-\rho I$ shift on the generator $B_\rho = B - \rho I$;
  `shiftedMildOp` uses `b - ρ • 1` so that `mildOp_eq_shiftedMildOp_iff` holds identically.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2207_14110

/-! ### 1. Nemytskii Superposition Operator on $\ell^\infty(\mathbb{Z})$ -/

/-- The Nemytskii superposition operator `(N_c(f)(t, v))(n) := f(n - c t, v(n))` on
$\ell^\infty(\mathbb{Z})$, returning `0` if the output sequence is not bounded. -/
def nemytskii (f : ℝ → ℝ → ℝ) (c t : ℝ) (v : lpSeq ∞) : lpSeq ∞ := by
  classical
  exact if h : Memℓp (fun n : ℤ ↦ f (n - c * t) (v n)) ∞ then
    ⟨fun n : ℤ ↦ f (n - c * t) (v n), h⟩ else 0

/-- Coordinate evaluation of `nemytskii` when `Memℓp` holds. -/
theorem nemytskii_apply_of_memℓp {f : ℝ → ℝ → ℝ} {c t : ℝ} {v : lpSeq ∞}
    (h : Memℓp (fun n : ℤ ↦ f (n - c * t) (v n)) ∞) (n : ℤ) :
    (nemytskii f c t v) n = f (n - c * t) (v n) := by
  classical rw [nemytskii]; split_ifs; rfl

/-- `Memℓp` criterion for `nemytskii` from a uniform coordinate bound. -/
theorem memℓp_nemytskii_of_le {f : ℝ → ℝ → ℝ} {c t : ℝ} {v : lpSeq ∞} {M : ℝ}
    (h : ∀ n : ℤ, |f (n - c * t) (v n)| ≤ M) :
    Memℓp (fun n : ℤ ↦ f (n - c * t) (v n)) ∞ :=
  memℓp_infty ⟨M, by rintro _ ⟨n, rfl⟩; exact h n⟩

/-- Coordinate evaluation of `nemytskii` under a uniform coordinate bound. -/
theorem nemytskii_apply_of_le {f : ℝ → ℝ → ℝ} {c t : ℝ} {v : lpSeq ∞} {M : ℝ}
    (h : ∀ n : ℤ, |f (n - c * t) (v n)| ≤ M) (n : ℤ) :
    (nemytskii f c t v) n = f (n - c * t) (v n) :=
  nemytskii_apply_of_memℓp (memℓp_nemytskii_of_le h) n

/-- Norm bound `‖nemytskii f c t v‖ ≤ M` from a uniform coordinate bound `≤ M` (`0 ≤ M`). -/
theorem norm_nemytskii_le {f : ℝ → ℝ → ℝ} {c t : ℝ} {v : lpSeq ∞} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ n : ℤ, |f (n - c * t) (v n)| ≤ M) : ‖nemytskii f c t v‖ ≤ M :=
  lp.norm_le_of_forall_le hM fun n ↦ by
    rw [nemytskii_apply_of_le h n, Real.norm_eq_abs]; exact h n

/-- Shifting `f` by `ρ` splits `nemytskii (shiftedNonlin ρ f) c t v` as
`ρ • v + nemytskii f c t v`. -/
theorem nemytskii_shiftedNonlin_eq {ρ : ℝ} {f : ℝ → ℝ → ℝ} {c t : ℝ} {v : lpSeq ∞} {M : ℝ}
    (h : ∀ n : ℤ, |f (n - c * t) (v n)| ≤ M) :
    nemytskii (shiftedNonlin ρ f) c t v = ρ • v + nemytskii f c t v := by
  have hbound : ∀ n : ℤ, |shiftedNonlin ρ f (n - c * t) (v n)| ≤ |ρ| * ‖v‖ + M := fun n ↦ by
    rw [shiftedNonlin_def]; refine (abs_add_le _ _).trans (add_le_add ?_ (h n))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by simp) v n) (abs_nonneg ρ)
  ext n
  rw [nemytskii_apply_of_le hbound n, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, nemytskii_apply_of_le h n, shiftedNonlin_def]

/-! ### 2. Unshifted and Shifted Duhamel Mild Operators ($\mathcal{M}_\beta$,
$\mathcal{K}_\beta$) -/

/-- Unshifted Duhamel mild-solution operator:
`(\mathcal{M}_\beta u)(t) := S_\beta(t)\varphi +
\int_0^t P_\beta(t - s) N_c(f)(s, u(s))\,\mathrm{d}s`. -/
def mildOp (b : ConvL1) (β c : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (u : ℝ → lpSeq ∞)
    (t : ℝ) : lpSeq ∞ := convOp ∞ (resolventKernel b β t) φ +
  ∫ s in (0 : ℝ)..t, convOp ∞ (integralResolventKernel b β (t - s)) (nemytskii f c s (u s))

/-- Definitional unfolding of `mildOp`. -/
lemma mildOp_def (b : ConvL1) (β c : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (u : ℝ → lpSeq ∞)
    (t : ℝ) :
    mildOp b β c f φ u t = convOp ∞ (resolventKernel b β t) φ + ∫ s in (0 : ℝ)..t,
      convOp ∞ (integralResolventKernel b β (t - s)) (nemytskii f c s (u s)) := by rfl

/-- At $t = 0$, `mildOp b β c f φ u 0 = φ` for $0 < \beta \le 1$. -/
@[simp] theorem mildOp_zero (b : ConvL1) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (c : ℝ)
    (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (u : ℝ → lpSeq ∞) : mildOp b β c f φ u 0 = φ := by
  simp [mildOp_def, resolventKernel_zero b hβ0 hβ1]

/-- Shifted Duhamel mild-solution operator $\mathcal{K}_\beta$ with generator $B - \rho I$ and
nonlinearity $F(x, s) = \rho s + f(x, s)$. -/
def shiftedMildOp (b : ConvL1) (ρ β c : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (u : ℝ → lpSeq ∞)
    (t : ℝ) : lpSeq ∞ := mildOp (b - ρ • 1) β c (shiftedNonlin ρ f) φ u t

/-- Definitional unfolding of `shiftedMildOp`. -/
lemma shiftedMildOp_def (b : ConvL1) (ρ β c : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞)
    (u : ℝ → lpSeq ∞) (t : ℝ) :
    shiftedMildOp b ρ β c f φ u t = mildOp (b - ρ • 1) β c (shiftedNonlin ρ f) φ u t := by rfl

/-- Explicit integral formula for `shiftedMildOp`. -/
theorem shiftedMildOp_apply (b : ConvL1) (ρ β c : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞)
    (u : ℝ → lpSeq ∞) (t : ℝ) :
    shiftedMildOp b ρ β c f φ u t = convOp ∞ (resolventKernel (b - ρ • 1) β t) φ +
      ∫ s in (0 : ℝ)..t, convOp ∞ (integralResolventKernel (b - ρ • 1) β (t - s))
        (nemytskii (shiftedNonlin ρ f) c s (u s)) := by rfl

/-- At $t = 0$, `shiftedMildOp b ρ β c f φ u 0 = φ` for $0 < \beta \le 1$. -/
@[simp] theorem shiftedMildOp_zero (b : ConvL1) (ρ : ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (c : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞) (u : ℝ → lpSeq ∞) :
    shiftedMildOp b ρ β c f φ u 0 = φ :=
  mildOp_zero (b - ρ • 1) hβ0 hβ1 c (shiftedNonlin ρ f) φ u

/-! ### 3. Kernel-Operator Integrability and Mild-Solution Equivalence -/

/-- Continuous linear map sending `a : ConvL1` to the convolution operator `convOp ∞ a` on
`lpSeq ∞`. -/
def convOpCLMInf : ConvL1 →L[ℝ] (lpSeq ∞ →L[ℝ] lpSeq ∞) :=
  LinearMap.mkContinuous (convOp ∞).toLinearMap 1 fun a ↦ by
    rw [one_mul]; exact norm_convOp_le ∞ a

/-- Evaluation of `convOpCLMInf`: `convOpCLMInf a = convOp ∞ a`. -/
@[simp] theorem convOpCLMInf_apply (a : ConvL1) : convOpCLMInf a = convOp ∞ a := by rfl

/-- Interval integrability of $s \mapsto P_\beta(a; t - s) h(s)$ on $[0, t]$ for bounded
`AEStronglyMeasurable` functions $h : \mathbb{R} \to \ell^\infty(\mathbb{Z})$. -/
theorem intervalIntegrable_convOp_integralResolventKernel (a : ConvL1) {β t K : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : 0 ≤ t) {h : ℝ → lpSeq ∞}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Ioc 0 t)))
    (hh_bdd : ∀ s ∈ Set.Ioo 0 t, ‖h s‖ ≤ K) :
    IntervalIntegrable (fun s : ℝ ↦ convOp ∞ (integralResolventKernel a β (t - s)) (h s))
      volume 0 t := by
  rcases ht.eq_or_lt with rfl | hpos
  · exact IntervalIntegrable.refl
  · have hker_meas : AEStronglyMeasurable (fun s : ℝ ↦ integralResolventKernel a β (t - s))
        (volume.restrict (Set.Ioc 0 t)) := by
      have hioo := ((continuousOn_integralResolventKernel a hβ0 hβ1).comp (s := Set.Ioo 0 t)
        (continuousOn_const.sub continuousOn_id) fun _ hs ↦
          sub_pos.mpr hs.2).aestronglyMeasurable (μ := volume) measurableSet_Ioo
      rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    let C : ℝ := Real.mittagLeffler β β (‖a‖ * t ^ β) * max K 0
    have hdom :=
      (TauCeti.intervalIntegrable_sub_rpow (r := β - 1) (by linarith) 0 t).const_mul C
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpos.le] at hdom ⊢
    refine hdom.mono' (convOpCLMInf.aestronglyMeasurable_comp₂ hker_meas hh_meas) ?_
    have hne_t : ∀ᵐ s ∂volume, s ≠ t := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne_t] with s hs hst
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
    calc ‖convOp ∞ (integralResolventKernel a β (t - s)) (h s)‖
        ≤ ‖integralResolventKernel a β (t - s)‖ * max K 0 :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (norm_convOp_le ∞ _)
            ((hh_bdd s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩).trans (le_max_left K 0))
            (norm_nonneg _) (norm_nonneg _))
      _ ≤ ((t - s) ^ (β - 1) * Real.mittagLeffler β β (‖a‖ * t ^ β)) * max K 0 :=
          mul_le_mul_of_nonneg_right ((norm_integralResolventKernel_le a hβ0 hβ1 hts).trans
            (mul_le_mul_of_nonneg_left (mittagLeffler_rpow_le hβ0 hβ0 a hts
              (sub_le_self t hs.1.le)) (Real.rpow_nonneg hts _))) (le_max_right K 0)
      _ = C * (t - s) ^ (β - 1) := by dsimp only [C]; ring

private theorem mildOp_implies_shiftedMildOp (b : ConvL1) (r β c γ M : ℝ) (f : ℝ → ℝ → ℝ)
    (φ : lpSeq ∞) (u : ℝ → lpSeq ∞) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hu_cont : ContinuousOn u (Set.Ici 0)) (hu_mem : ∀ t ≥ 0, u t ∈ LSet γ)
    (hf_bdd : ∀ x : ℝ, ∀ y ∈ Set.Icc 0 γ, |f x y| ≤ M)
    (hf_meas :
      AEStronglyMeasurable (fun s ↦ nemytskii f c s (u s)) (volume.restrict (Set.Ici 0)))
    (hu_mild : ∀ t ≥ 0, u t = mildOp b β c f φ u t) :
    ∀ t ≥ 0, u t = shiftedMildOp b r β c f φ u t := by
  intro t ht; rcases ht.eq_or_lt with rfl | hpos
  · rw [shiftedMildOp_zero b r hβ0 hβ1, hu_mild 0 le_rfl, mildOp_zero b hβ0 hβ1]
  · let g : ℝ → lpSeq ∞ := fun s ↦ nemytskii f c s (u s)
    have hM : 0 ≤ M :=
      (abs_nonneg _).trans (hf_bdd 0 (u 0 0) ((mem_LSet_iff γ (u 0)).mp (hu_mem 0 le_rfl) 0))
    have hg_bdd : ∀ s ≥ 0, ∀ n : ℤ, |f (n - c * s) (u s n)| ≤ M :=
      fun s hs n ↦ hf_bdd (n - c * s) (u s n) ((mem_LSet_iff γ (u s)).mp (hu_mem s hs) n)
    have hg_norm : ∀ s ≥ 0, ‖g s‖ ≤ M := fun s hs ↦ norm_nemytskii_le hM (hg_bdd s hs)
    have hIoc : Set.Ioc (0 : ℝ) t ⊆ Set.Ici 0 := fun _ h ↦ h.1.le
    have hint_gs :=
      intervalIntegrable_convOp_integralResolventKernel (b - r • 1) hβ0 hβ1 hpos.le
        (hf_meas.mono_set hIoc) fun s hs ↦ hg_norm s hs.1.le
    have hint_gb := intervalIntegrable_convOp_integralResolventKernel b hβ0 hβ1 hpos.le
      (hf_meas.mono_set hIoc) fun s hs ↦ hg_norm s hs.1.le
    have hint_us :=
      intervalIntegrable_convOp_integralResolventKernel (b - r • 1) hβ0 hβ1 hpos.le
        ((((hu_cont.mono hIoc).aestronglyMeasurable (μ := volume) measurableSet_Ioc).const_smul
          r).congr (Filter.Eventually.of_forall fun _ ↦ rfl) :
            AEStronglyMeasurable (fun s ↦ r • u s) _)
        fun s hs ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            (norm_le_of_mem_LSet (hu_mem s hs.1.le)) (abs_nonneg r)
    have hsplit_rhs :
        (∫ s in (0 : ℝ)..t, convOp ∞ (integralResolventKernel (b - r • 1) β (t - s))
          (nemytskii (shiftedNonlin r f) c s (u s))) =
        (r • ∫ s in (0 : ℝ)..t, convOp ∞ (integralResolventKernel (b - r • 1) β (t - s)) (u s)) +
          ∫ s in (0 : ℝ)..t, convOp ∞ (integralResolventKernel (b - r • 1) β (t - s)) (g s) := by
      have heq : Set.EqOn
          (fun s ↦ convOp ∞ (integralResolventKernel (b - r • 1) β (t - s))
            (nemytskii (shiftedNonlin r f) c s (u s)))
          (fun s ↦ convOp ∞ (integralResolventKernel (b - r • 1) β (t - s)) (r • u s) +
            convOp ∞ (integralResolventKernel (b - r • 1) β (t - s)) (g s))
          (Set.Ioc 0 t) := fun s hs ↦ by
        dsimp only; rw [nemytskii_shiftedNonlin_eq (hg_bdd s hs.1.le), map_add]
      rw [intervalIntegral.integral_of_le hpos.le, setIntegral_congr_fun measurableSet_Ioc heq,
        ← intervalIntegral.integral_of_le hpos.le, intervalIntegral.integral_add hint_us hint_gs,
        ← intervalIntegral.integral_smul]
      congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by simp only [map_smul]
    have hb_eq : b - r • (1 : ConvL1) - (-r) • (1 : ConvL1) = b := by
      rw [neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hres_term :
        (r • ∫ s in (0 : ℝ)..t, convOp ∞ (integralResolventKernel (b - r • 1) β
          (t - s)) (convOp ∞ (resolventKernel b β s) φ)) =
        convOp ∞ (resolventKernel b β t) φ - convOp ∞ (resolventKernel (b - r • 1) β t) φ := by
      let eφ := (ContinuousLinearMap.apply ℝ (lpSeq ∞) φ).comp convOpCLMInf
      have hk : IntervalIntegrable (fun s ↦ integralResolventKernel (b - r • 1) β (t - s) *
          resolventKernel b β s) volume 0 t := by
        simpa only [hb_eq] using
          intervalIntegrable_integralResolventKernel_mul_resolventKernel
            (b - r • 1) (-r) hβ0 hβ1 hpos.le
      rw [show (fun s ↦ convOp ∞ (integralResolventKernel (b - r • 1) β (t - s))
          (convOp ∞ (resolventKernel b β s) φ)) = fun s ↦ eφ (integralResolventKernel
            (b - r • 1) β (t - s) * resolventKernel b β s) from funext fun s ↦ by
            simp only [eφ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
              convOpCLMInf_apply, map_mul, mul_apply_eq_comp],
        eφ.intervalIntegral_comp_comm hk, ← map_smul,
        integral_shifted_integralResolventKernel_mul_resolventKernel_sub b r hβ0 hβ1 hpos.le]
      simp only [eφ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        convOpCLMInf_apply, map_sub]
    let μ := volume.restrict (Set.Ioo 0 t)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
    let K : ℝ × ℝ → lpSeq ∞ := S.indicator fun p ↦ convOp ∞
      (integralResolventKernel (b - r • 1) β (t - p.1) * integralResolventKernel b β (p.1 - p.2))
      (g p.2)
    have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
      let U := (Set.Ioo 0 t ×ˢ Set.Ioo 0 t) ∩ S
      have hU : IsOpen U :=
        (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt continuous_snd continuous_fst)
      have hk : AEStronglyMeasurable (S.indicator fun p : ℝ × ℝ ↦ integralResolventKernel
          (b - r • 1) β (t - p.1) * integralResolventKernel b β (p.1 - p.2)) (μ.prod μ) := by
        have h1 : AEStronglyMeasurable (U.indicator fun p : ℝ × ℝ ↦ integralResolventKernel
            (b - r • 1) β (t - p.1) * integralResolventKernel b β (p.1 - p.2)) (μ.prod μ) := by
          rw [aestronglyMeasurable_indicator_iff hU.measurableSet, Measure.prod_restrict,
            Measure.restrict_restrict_of_subset inter_subset_left]
          exact (((continuousOn_integralResolventKernel (b - r • 1) hβ0 hβ1).comp
            (continuousOn_const.sub continuousOn_fst) (fun _ hp ↦ sub_pos.mpr hp.1.1.2 :
              Set.MapsTo (fun p : ℝ × ℝ ↦ t - p.1) U (Set.Ioi 0))).mul
            ((continuousOn_integralResolventKernel b hβ0 hβ1).comp (continuousOn_fst.sub
              continuousOn_snd) (fun _ hp ↦ sub_pos.mpr hp.2 : Set.MapsTo (fun p : ℝ × ℝ ↦
                p.1 - p.2) U (Set.Ioi 0)))).aestronglyMeasurable hU.measurableSet
        rw [Measure.prod_restrict] at h1 ⊢; refine h1.congr ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
        by_cases hpS : p ∈ S <;> simp [U, hp, hpS]
      refine (convOpCLMInf.aestronglyMeasurable_comp₂ hk ((hf_meas.mono_set fun _
        (h : _ ∈ Set.Ioo 0 t) ↦ h.1.le).comp_snd)).congr (Filter.Eventually.of_forall fun p ↦ ?_)
      by_cases hpS : p ∈ S <;> simp [K, hpS]; rfl
    have hK_slice_s : ∀ s ∈ Set.Ioo 0 t, ∀ σ ∈ Set.Ioo 0 t, K (s, σ) = (Set.Ioo 0 s).indicator
        (fun σ ↦ convOp ∞ (integralResolventKernel (b - r • 1) β (t - s))
          (convOp ∞ (integralResolventKernel b β (s - σ)) (g σ))) σ := fun s _ σ hσ ↦ by
      by_cases hσs : σ < s
      · rw [indicator_of_mem (⟨hσ.1, hσs⟩ : σ ∈ Set.Ioo 0 s)]
        change S.indicator _ (s, σ) = _
        rw [indicator_of_mem (hσs : (s, σ) ∈ S), map_mul]; rfl
      · simp [K, S, hσs]
    have hint_ioo : ∀ s ∈ Set.Ioo 0 t, IntegrableOn
        (fun σ : ℝ ↦ convOp ∞ (integralResolventKernel b β (s - σ)) (g σ)) (Set.Ioo 0 s) :=
      fun s hs ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le).mp
        (intervalIntegrable_convOp_integralResolventKernel b hβ0 hβ1 hs.1.le
          (hf_meas.mono_set (fun _ h ↦ h.1.le)) fun σ hσ ↦ hg_norm σ hσ.1.le)
    let C₁ := Real.mittagLeffler β β (‖b - r • 1‖ * t ^ β)
    let C₂ := Real.mittagLeffler β β (‖b‖ * t ^ β)
    have hC₁ := (Real.mittagLeffler_pos hβ0 hβ0
      (mul_nonneg (norm_nonneg (b - r • 1)) (Real.rpow_nonneg hpos.le β))).le
    have hC₂ := (Real.mittagLeffler_pos hβ0 hβ0
      (mul_nonneg (norm_nonneg b) (Real.rpow_nonneg hpos.le β))).le
    have hK_prod : Integrable K (μ.prod μ) := by
      rw [integrable_prod_iff hK_meas]; refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        refine (by rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hs.2.le)]; exact (convOp ∞
            (integralResolventKernel (b - r • 1) β (t - s))).integrable_comp (hint_ioo s hs) :
          Integrable ((Set.Ioo 0 s).indicator fun σ ↦ convOp ∞ (integralResolventKernel
            (b - r • 1) β (t - s)) (convOp ∞ (integralResolventKernel b β (s - σ)) (g σ)))
            μ).congr (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
                         exact (hK_slice_s s hs σ hσ).symm)
      · refine (((intervalIntegrable_iff_integrableOn_Ioo_of_le hpos.le).mp
          (TauCeti.intervalIntegrable_sub_rpow (r := β - 1) (by linarith) 0 t)).const_mul
            (C₁ * C₂ * M * (t ^ β / β))).mono' hK_meas.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hsub : Set.Ioo 0 s ⊆ Set.Ioo 0 t := Ioo_subset_Ioo_right hs.2.le
        have hint_eq : (∫ σ, ‖K (s, σ)‖ ∂μ) = ∫ σ in Set.Ioo 0 s, ‖K (s, σ)‖ := by
          rw [← Measure.restrict_restrict_of_subset hsub,
            ← integral_indicator (μ := μ) measurableSet_Ioo]
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
          by_cases hσs : σ < s
          · exact (indicator_of_mem (⟨hσ.1, hσs⟩ : σ ∈ Set.Ioo 0 s) fun σ ↦ ‖K (s, σ)‖).symm
          · have hk0 : K (s, σ) = 0 := by simp [K, S, hσs]
            rw [hk0, norm_zero, indicator_of_notMem fun (h : σ ∈ Set.Ioo 0 s) ↦ hσs h.2]
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hint_eq]
        refine (setIntegral_mono_on ((((convOp ∞ (integralResolventKernel (b - r • 1) β
            (t - s))).integrable_comp (hint_ioo s hs)).congr (by
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
              have htmp := hK_slice_s s hs σ (hsub hσ); rw [indicator_of_mem hσ] at htmp
              exact htmp.symm)).norm) (((intervalIntegrable_iff_integrableOn_Ioo_of_le
            hs.1.le).mp (TauCeti.intervalIntegrable_sub_rpow (r := β - 1) (by linarith) 0
              s)).const_mul (C₁ * C₂ * M * (t - s) ^ (β - 1))) measurableSet_Ioo
            fun σ hσ ↦ ?_).trans ?_
        · dsimp only [K]; rw [indicator_of_mem (hσ.2 : (s, σ) ∈ S)]; dsimp only
          have hts0 := sub_nonneg.mpr hs.2.le; have hsσ0 := sub_nonneg.mpr hσ.2.le
          exact (((ContinuousLinearMap.le_opNorm (convOp ∞ (integralResolventKernel (b - r • 1) β
            (t - s) * integralResolventKernel b β (s - σ))) (g σ)).trans (mul_le_mul
              ((norm_convOp_le ∞ _).trans (norm_mul_le _ _)) (hg_norm σ hσ.1.le) (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)))).trans (mul_le_mul_of_nonneg_right
                (mul_le_mul ((norm_integralResolventKernel_le (b - r • 1) hβ0 hβ1 hts0).trans
                  (mul_le_mul_of_nonneg_left (mittagLeffler_rpow_le hβ0 hβ0 (b - r • 1) hts0
                    (sub_le_self t hs.1.le)) (Real.rpow_nonneg hts0 _)))
                  ((norm_integralResolventKernel_le b hβ0 hβ1 hsσ0).trans
                    (mul_le_mul_of_nonneg_left (mittagLeffler_rpow_le hβ0 hβ0 b hsσ0
                      ((sub_le_self s hσ.1.le).trans hs.2.le)) (Real.rpow_nonneg hsσ0 _)))
                  (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg hts0 _) hC₁)) hM)).trans_eq
            (by dsimp only [C₁, C₂]; ring)
        · rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hs.1.le,
            TauCeti.integral_sub_rpow (by linarith) 0 s, sub_zero, sub_add_cancel,
            mul_right_comm (C₁ * C₂ * M) (t ^ β / β) ((t - s) ^ (β - 1))]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (Real.rpow_le_rpow hs.1.le hs.2.le hβ0.le) hβ0.le) (mul_nonneg (mul_nonneg
              (mul_nonneg hC₁ hC₂) hM) (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _))
    have hK_slice_eq : ∀ s ∈ Set.Ioo 0 t, convOp ∞ (integralResolventKernel (b - r • 1) β (t - s))
        (∫ σ in (0 : ℝ)..s, convOp ∞ (integralResolventKernel b β (s - σ)) (g σ)) =
        ∫ σ in Set.Ioo 0 t, K (s, σ) := fun s hs ↦ by
      rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo,
        ← ContinuousLinearMap.integral_comp_comm (μ := volume.restrict (Set.Ioo 0 s))
          (convOp ∞ (integralResolventKernel (b - r • 1) β (t - s))) (hint_ioo s hs)]
      symm; rw [setIntegral_congr_fun measurableSet_Ioo fun σ hσ ↦ hK_slice_s s hs σ hσ,
        integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hs.2.le)]
    have hrhs : r • (∫ σ in Set.Ioo 0 t, ∫ s in Set.Ioo 0 t, K (s, σ)) =
        (∫ σ in (0 : ℝ)..t, convOp ∞ (integralResolventKernel b β (t - σ)) (g σ)) -
          ∫ σ in (0 : ℝ)..t, convOp ∞ (integralResolventKernel (b - r • 1) β (t - σ)) (g σ) := by
      rw [← integral_smul, ← intervalIntegral.integral_sub hint_gb hint_gs,
        intervalIntegral.integral_of_le hpos.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun σ hσ ↦ ?_
      let eG := (ContinuousLinearMap.apply ℝ (lpSeq ∞) (g σ)).comp convOpCLMInf
      have hk : IntervalIntegrable (fun s : ℝ ↦ integralResolventKernel (b - r • 1) β (t - s) *
          integralResolventKernel b β (s - σ)) volume σ t := by
        have hcomp := (intervalIntegrable_integralResolventKernel_mul_integralResolventKernel
          (b - r • 1) (-r) hβ0 hβ1 (sub_pos.mpr hσ.2).le).comp_sub_right σ
        simp only [hb_eq, zero_add, sub_add_cancel] at hcomp
        exact hcomp.congr fun s _ ↦ by rw [sub_sub_sub_cancel_right]
      have hslice : ∫ s in Set.Ioo 0 t, K (s, σ) =
          ∫ s in Set.Ioo σ t, eG (integralResolventKernel (b - r • 1) β (t - s) *
            integralResolventKernel b β (s - σ)) := by
        rw [← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hσ.1.le),
          ← integral_indicator (μ := μ) measurableSet_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        by_cases hσs : σ < s
        · rw [indicator_of_mem (⟨hσs, hs.2⟩ : s ∈ Set.Ioo σ t)]
          dsimp only [K, eG]
          rw [indicator_of_mem (hσs : (s, σ) ∈ S)]
          simp [convOpCLMInf_apply]
        · rw [indicator_of_notMem fun (h : s ∈ Set.Ioo σ t) ↦ hσs h.1]
          simp [K, S, hσs]
      have hsi : (∫ s in σ..t,
          integralResolventKernel (b - r • 1) β (t - s) * integralResolventKernel b β (s - σ)) =
          ∫ s in (0 : ℝ)..(t - σ),
            integralResolventKernel (b - r • 1) β ((t - σ) - s) *
              integralResolventKernel b β s := by
        simpa only [sub_self, sub_sub_sub_cancel_right] using
          intervalIntegral.integral_comp_sub_right (fun s ↦
            integralResolventKernel (b - r • 1) β ((t - σ) - s) *
              integralResolventKernel b β s) σ (a := σ) (b := t)
      rw [hslice, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hσ.2.le,
        eG.intervalIntegral_comp_comm hk, ← map_smul, hsi,
        integral_shifted_integralResolventKernel_mul_integralResolventKernel_sub
          b r hβ0 hβ1 (sub_pos.mpr hσ.2)]
      simp only [eG, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        convOpCLMInf_apply, map_sub]; rfl
    have hfub : (∫ s in Set.Ioo 0 t, ∫ σ in Set.Ioo 0 t, K (s, σ)) =
        ∫ σ in Set.Ioo 0 t, ∫ s in Set.Ioo 0 t, K (s, σ) := integral_integral_swap hK_prod
    have hdouble : r • (∫ s in (0 : ℝ)..t, convOp ∞ (integralResolventKernel (b - r • 1) β
          (t - s)) (u s)) =
        (convOp ∞ (resolventKernel b β t) φ - convOp ∞ (resolventKernel (b - r • 1) β t) φ) +
          ((∫ σ in (0 : ℝ)..t, convOp ∞ (integralResolventKernel b β (t - σ)) (g σ)) -
            ∫ σ in (0 : ℝ)..t,
              convOp ∞ (integralResolventKernel (b - r • 1) β (t - σ)) (g σ)) := by
      have hint_s_res : IntervalIntegrable (fun s : ℝ ↦
          convOp ∞ (integralResolventKernel (b - r • 1) β (t - s))
            (convOp ∞ (resolventKernel b β s) φ)) volume 0 t :=
        intervalIntegrable_convOp_integralResolventKernel (b - r • 1) hβ0 hβ1 hpos.le
          ((((continuous_convOp ∞).comp_continuousOn ((continuousOn_resolventKernel b hβ0
            hβ1).mono hIoc)).clm_apply continuousOn_const).aestronglyMeasurable
              measurableSet_Ioc)
          (K := Real.mittagLeffler β 1 (‖b‖ * t ^ β) * ‖φ‖) fun s hs ↦
            (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
              ((norm_convOp_le ∞ _).trans ((norm_resolventKernel_le b hβ0 hβ1 hs.1.le).trans
                (mittagLeffler_rpow_le hβ0 zero_lt_one b hs.1.le hs.2.le))) (norm_nonneg _))
      have hint_s_dbl : IntervalIntegrable (fun s : ℝ ↦ convOp ∞ (integralResolventKernel
          (b - r • 1) β (t - s)) (∫ σ in (0 : ℝ)..s,
            convOp ∞ (integralResolventKernel b β (s - σ)) (g σ))) volume 0 t := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpos.le]
        refine (Integrable.integral_prod_left hK_prod).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact (hK_slice_eq s hs).symm
      have heq : Set.EqOn
          (fun s ↦ convOp ∞ (integralResolventKernel (b - r • 1) β (t - s)) (u s))
          (fun s ↦ convOp ∞ (integralResolventKernel (b - r • 1) β (t - s))
              (convOp ∞ (resolventKernel b β s) φ) +
            convOp ∞ (integralResolventKernel (b - r • 1) β (t - s))
              (∫ σ in (0 : ℝ)..s, convOp ∞ (integralResolventKernel b β (s - σ)) (g σ)))
          (Set.Ioo 0 t) := fun s hs ↦ by
        dsimp only; rw [hu_mild s hs.1.le, mildOp_def, map_add]
      rw [intervalIntegral.integral_of_le hpos.le, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo heq,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpos.le,
        intervalIntegral.integral_add hint_s_res hint_s_dbl, smul_add, hres_term,
        intervalIntegral.integral_of_le hpos.le, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo hK_slice_eq, hfub, hrhs]
    rw [shiftedMildOp_apply, hsplit_rhs, hdouble, hu_mild t hpos.le, mildOp_def]; abel

/-- Full variation-of-constants equivalence between the unshifted mild equation (`mildOp`) and the
shifted mild equation (`shiftedMildOp`): for continuous
$u : \mathbb{R} \to \ell^\infty(\mathbb{Z})$ taking values in $\mathcal{L}_\gamma$ with bounded
`AEStronglyMeasurable` Nemytskii composition,
`∀ t ≥ 0, u t = mildOp b β c f φ u t ↔ ∀ t ≥ 0, u t = shiftedMildOp b ρ β c f φ u t`. -/
theorem mildOp_eq_shiftedMildOp_iff (b : ConvL1) (ρ β c γ M : ℝ) (f : ℝ → ℝ → ℝ)
    (φ : lpSeq ∞) (u : ℝ → lpSeq ∞) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hu_cont : ContinuousOn u (Set.Ici 0)) (hu_mem : ∀ t ≥ 0, u t ∈ LSet γ)
    (hf_bdd : ∀ x : ℝ, ∀ y ∈ Set.Icc 0 γ, |f x y| ≤ M)
    (hf_meas :
      AEStronglyMeasurable (fun s ↦ nemytskii f c s (u s)) (volume.restrict (Set.Ici 0))) :
    (∀ t ≥ 0, u t = mildOp b β c f φ u t) ↔ (∀ t ≥ 0, u t = shiftedMildOp b ρ β c f φ u t) := by
  refine ⟨mildOp_implies_shiftedMildOp b ρ β c γ M f φ u hβ0 hβ1 hu_cont hu_mem hf_bdd hf_meas,
    fun hshift ↦ ?_⟩
  have hf_bdd' : ∀ x : ℝ, ∀ y ∈ Set.Icc 0 γ,
      |shiftedNonlin ρ f x y| ≤ |ρ| * γ + M := fun x y hy ↦ by
    rw [shiftedNonlin_def]; refine (abs_add_le _ _).trans (add_le_add ?_ (hf_bdd x y hy))
    rw [abs_mul, abs_of_nonneg hy.1]; exact mul_le_mul_of_nonneg_left hy.2 (abs_nonneg ρ)
  have hf_meas' : AEStronglyMeasurable
      (fun s ↦ nemytskii (shiftedNonlin ρ f) c s (u s)) (volume.restrict (Set.Ici 0)) := by
    refine (((hu_cont.aestronglyMeasurable measurableSet_Ici).const_smul ρ).add hf_meas).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact (nemytskii_shiftedNonlin_eq fun n ↦
      hf_bdd (n - c * s) (u s n) ((mem_LSet_iff γ (u s)).mp (hu_mem s hs) n)).symm
  have hback := mildOp_implies_shiftedMildOp (b - ρ • 1) (-ρ) β c γ (|ρ| * γ + M)
    (shiftedNonlin ρ f) φ u hβ0 hβ1 hu_cont hu_mem hf_bdd' hf_meas' hshift
  have hfn : shiftedNonlin (-ρ) (shiftedNonlin ρ f) = f :=
    funext fun x ↦ funext fun y ↦ shiftedNonlin_neg_shift ρ f x y
  intro t ht
  simpa only [shiftedMildOp_def, neg_smul, sub_neg_eq_add, sub_add_cancel, hfn] using hback t ht

end Papers.arxiv_2207_14110
