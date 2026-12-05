module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Lalancette, Robert Zimmerman, "A
   new family of smooth copulas with arbitrarily irregular densities", arXiv:2204.04336,
   https://arxiv.org/abs/2204.04336. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04336.SliceContinuity

import PaperLib.Probability.Copula.Multivariate.Calculus
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First- and Second-Order Partial Derivatives of `C_f`

This module formalizes Proposition 2 and the general copula first-derivative
bound from Remark 1 of Lalancette and Zimmerman (`arXiv:2204.04336`, lines 195–207, 255–285):

1. **First-order partial derivatives**: for every $f \in \mathcal{F}_{[0, 1]}$
   and every coordinate $j \in \{1, \dots, d\}$ ($d \ge 2$), the $j$-th partial derivative
   $\dot C_{f, j}$ exists on $\mathcal{V}_j = \{u \in [0, 1]^d : u_j \in (0, 1)\}$, equals
   `firstPartialCopula f j u`, is continuous on $\mathcal{V}_j$, and satisfies
   $0 \le \dot C_{f, j}(u) \le 1$.
2. **General copula first-derivative bound** (Remark 1, first sentence): for any copula $C$,
   wherever a first-order partial derivative $\dot C_j(u)$ exists on $\mathcal{V}_j$, it belongs
   to $[0, 1]$ by monotonicity and $1$-Lipschitz continuity.
3. **Second-order partial derivatives**: for $d \ge 3$ and every pair
   $(i, j) \in \{1, \dots, d\}^2$, the second-order partial derivative $\ddot C_{f, ij}$ exists on
   $\mathcal{V}_i \cap \mathcal{V}_j$, equals `secondPartialCopula f i j u`, is continuous on
   $\mathcal{V}_i \cap \mathcal{V}_j$, and satisfies $|\ddot C_{f, ij}(u)| \le 1$.

## Main declarations

* `Papers.arxiv_2204_04336.vSet`: the interior-coordinate strip $\mathcal{V}_j$.
* `Papers.arxiv_2204_04336.firstPartialCopula`,
  `Papers.arxiv_2204_04336.hasDerivAt_copulaOfDensityFun`,
  `Papers.arxiv_2204_04336.deriv_copulaOfDensityFun`,
  `Papers.arxiv_2204_04336.continuous_firstPartialCopula`,
  `Papers.arxiv_2204_04336.firstPartialCopula_mem_Icc`: existence, `deriv` identification,
  continuity, and $[0, 1]$ bounds for $\dot C_{f, j}$.
* `Papers.arxiv_2204_04336.deriv_multivariateCopula_mem_Icc`: general $0 \le \dot C_j(u) \le 1$
  bound for arbitrary copulas (Remark 1).
* `Papers.arxiv_2204_04336.secondPartialCopula`,
  `Papers.arxiv_2204_04336.hasDerivAt_firstPartialCopula`,
  `Papers.arxiv_2204_04336.hasDerivAt_deriv_copulaOfDensityFun`,
  `Papers.arxiv_2204_04336.deriv_deriv_copulaOfDensityFun`,
  `Papers.arxiv_2204_04336.continuous_secondPartialCopula`,
  `Papers.arxiv_2204_04336.abs_secondPartialCopula_le_one`: existence, iterated `deriv`
  identification, continuity, and uniform bound $|\ddot C_{f, ij}(u)| \le 1$.

## Source correspondence

Corresponds to `copula_density.tex`, Section 2.2:
*  (lines 195–199, 255–284).
* Remark 1, first two sentences (lines 201–202):
  `Papers.arxiv_2204_04336.deriv_multivariateCopula_mem_Icc`.

## Formalization Notes

None. (See `Papers/arxiv_2204_04336/NelsenCounterexample.lean` and `README.md#formalization-notes`
for the Remark 1
trivariate Nelsen 4.2.9 formula discrepancy.)
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2204_04336

private lemma continuous_update_coord {d : ℕ} (u : Fin d → ℝ) (i r : Fin d) :
    Continuous (fun t : ℝ ↦ Function.update u i t r) := by
  by_cases hr : r = i
  · subst hr
    have h : (fun t : ℝ ↦ Function.update u r t r) = id := funext fun t ↦ Function.update_self r t u
    rw [h]
    exact continuous_id
  · have h : (fun t : ℝ ↦ Function.update u i t r) = fun _ ↦ u r :=
      funext fun t ↦ Function.update_of_ne hr t u
    rw [h]
    exact continuous_const

/-! ### 1. First-Order Partial Derivatives -/

/-- The strip `𝒱_j = {u ∈ [0, 1]^d : u_j ∈ (0, 1)}`. -/
def vSet (d : ℕ) (j : Fin d) : Set (Fin d → ℝ) :=
  {u : Fin d → ℝ | (∀ i : Fin d, u i ∈ Set.Icc (0 : ℝ) 1) ∧ u j ∈ Set.Ioo (0 : ℝ) 1}

/-- Membership characterization for `vSet`. -/
@[simp, grind =]
theorem mem_vSet {d : ℕ} {j : Fin d} {u : Fin d → ℝ} :
    u ∈ vSet d j ↔ (∀ i : Fin d, u i ∈ Set.Icc (0 : ℝ) 1) ∧ u j ∈ Set.Ioo (0 : ℝ) 1 :=
  Iff.rfl

/-- Explicit formula for the `j`-th first-order partial derivative `∂_j C_f(u)`:
`∫_{v_{-j} ∈ [0, u_{-j}]} c_f(v_{-j}, u_j) dv_{-j}`. -/
def firstPartialCopula {d : ℕ} (f : ℝ → ℝ) (j : Fin d) (u : Fin d → ℝ) : ℝ :=
  sliceBoxIntegral (Finset.univ.erase j) f (fun i ↦ u i.1) (fun k ↦ u k.1)

/-- Definitional unfolding of `firstPartialCopula`. -/
theorem firstPartialCopula_def {d : ℕ} (f : ℝ → ℝ) (j : Fin d) (u : Fin d → ℝ) :
    firstPartialCopula f j u =
      sliceBoxIntegral (Finset.univ.erase j) f (fun i ↦ u i.1) (fun k ↦ u k.1) :=
  (rfl)

/-- Continuity of `firstPartialCopula f j` on all of `ℝ^d` (hence on `vSet d j`) for `d ≥ 2`. -/
theorem continuous_firstPartialCopula_univ {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) (j : Fin d) :
    Continuous (firstPartialCopula f j) := by
  let J : Finset (Fin d) := Finset.univ.erase j
  have hJ : J.Nonempty := by
    have hcard : 1 < (Finset.univ : Finset (Fin d)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hd
    obtain ⟨k₁, _, k₂, _, h12⟩ := Finset.one_lt_card.mp hcard
    by_cases h1j : k₁ = j
    · exact ⟨k₂, Finset.mem_erase.mpr ⟨fun h2j ↦ h12 (h1j.trans h2j.symm), Finset.mem_univ k₂⟩⟩
    · exact ⟨k₁, Finset.mem_erase.mpr ⟨h1j, Finset.mem_univ k₁⟩⟩
  have hcont_left : Continuous (fun u : Fin d → ℝ ↦ fun i : J ↦ u i.1) :=
    continuous_pi fun i ↦ continuous_apply i.1
  have hcont_right : Continuous (fun u : Fin d → ℝ ↦ fun k : {i : Fin d // i ∉ J} ↦ u k.1) :=
    continuous_pi fun k ↦ continuous_apply k.1
  exact (continuous_sliceBoxIntegral hJ hf).comp (hcont_left.prodMk hcont_right)

/-- **Proposition 2, Part 1 (continuity)**: `firstPartialCopula f j` is
continuous on `vSet d j`. -/
theorem continuous_firstPartialCopula {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) (j : Fin d) :
    ContinuousOn (firstPartialCopula f j) (vSet d j) :=
  (continuous_firstPartialCopula_univ hd hf j).continuousOn

private lemma sliceBoxIntegral_erase_eq_insertNth {m : ℕ} (j : Fin (m + 1))
    (f : ℝ → ℝ) (u : Fin (m + 1) → ℝ) :
    sliceBoxIntegral (Finset.univ.erase j) f (fun i ↦ u i.1) (fun k ↦ u k.1) =
      ∫ v in Set.univ.pi fun k : Fin m ↦ Set.Icc (0 : ℝ) (u (j.succAbove k)),
        copulaDensityReal f (Fin.insertNth j (u j) v) := by
  let J : Finset (Fin (m + 1)) := Finset.univ.erase j
  let e : Fin m ≃ J :=
    { toFun k := ⟨j.succAbove k, Finset.mem_erase.mpr ⟨Fin.succAbove_ne j k, Finset.mem_univ _⟩⟩
      invFun i := (Fin.exists_succAbove_eq (Finset.mem_erase.mp i.2).1).choose
      left_inv k := Fin.succAbove_right_injective (p := j)
        (Fin.exists_succAbove_eq
          (Finset.mem_erase.mp (Finset.mem_erase.mpr
            ⟨Fin.succAbove_ne j k, Finset.mem_univ _⟩)).1).choose_spec
      right_inv i := Subtype.ext (Fin.exists_succAbove_eq (Finset.mem_erase.mp i.2).1).choose_spec }
  let ψ : (Fin m → ℝ) ≃ᵐ (J → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : J ↦ ℝ) e
  have hmp : MeasurePreserving ψ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : J ↦ ℝ) e
  have hpre : ψ ⁻¹' (Set.univ.pi fun i : J ↦ Set.Icc (0 : ℝ) (u i.1)) =
      Set.univ.pi fun k : Fin m ↦ Set.Icc (0 : ℝ) (u (j.succAbove k)) := by
    ext v
    simp only [ψ, Set.mem_preimage, MeasurableEquiv.coe_piCongrLeft, Set.mem_univ_pi]
    refine ⟨fun h k ↦ ?_, fun h i ↦ ?_⟩
    · have hk := h (e k)
      change (Equiv.piCongrLeft (fun _ : J ↦ ℝ) e v (e k) ∈ Set.Icc (0 : ℝ) (u (e k).1)) at hk
      rw [Equiv.piCongrLeft_apply_apply] at hk
      exact hk
    · obtain ⟨k, rfl⟩ := e.surjective i
      change Equiv.piCongrLeft (fun _ : J ↦ ℝ) e v (e k) ∈ Set.Icc (0 : ℝ) (u (e k).1)
      rw [Equiv.piCongrLeft_apply_apply]
      exact h k
  rw [sliceBoxIntegral_def, ← hmp.setIntegral_preimage_emb ψ.measurableEmbedding
    (fun z : J → ℝ ↦ copulaDensityReal f (mergeSlice J z (fun k ↦ u k.1))) _, hpre]
  congr 1 with v
  congr 1
  ext r
  by_cases hr : r = j
  · subst hr
    have hnot : r ∉ J := Finset.notMem_erase r _
    simp [mergeSlice_of_notMem _ _ _ hnot, Fin.insertNth_apply_same]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hr
    have hmem : j.succAbove k ∈ J := Finset.mem_erase.mpr ⟨Fin.succAbove_ne j k, Finset.mem_univ _⟩
    rw [mergeSlice_of_mem _ _ _ hmem, Fin.insertNth_apply_succAbove]
    change ψ v (e k) = v k
    exact Equiv.piCongrLeft_apply_apply (fun _ : J ↦ ℝ) e v k

/-- **Proposition 2, Part 1 (existence and formula)**: for any `u ∈ vSet d j`,
the partial derivative along coordinate `j` of
`t ↦ copulaOfDensity d hd f hf (fun i ↦ Set.projIcc 0 1 zero_le_one (Function.update u j t i))`
at `t = u j` exists and equals `firstPartialCopula f j u`. -/
theorem hasDerivAt_copulaOfDensityFun {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ} (hf : IsUnitDensity f)
    (j : Fin d) (u : Fin d → ℝ) (hu : u ∈ vSet d j) :
    HasDerivAt
      (fun t : ℝ ↦
        copulaOfDensity d hd f hf (fun i ↦ Set.projIcc 0 1 zero_le_one (Function.update u j t i)))
      (firstPartialCopula f j u) (u j) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨m, rfl⟩
  have hm : NeZero m := ⟨by omega⟩
  let j₀ : Fin (m + 1) := j
  let F : ℝ → ℝ := fun t ↦ firstPartialCopula f j₀ (Function.update u j₀ t)
  have hF_upd : Continuous (fun t : ℝ ↦ Function.update u j₀ t) :=
    continuous_pi fun i ↦ continuous_update_coord u j₀ i
  have hF_cont : Continuous F :=
    (continuous_firstPartialCopula_univ hd hf j₀).comp hF_upd
  have hF_deriv : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, F s) (F (u j₀)) (u j₀) :=
    intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable 0 (u j₀))
      (hF_cont.stronglyMeasurableAtFilter volume (𝓝 (u j₀))) hF_cont.continuousAt
  have hFu_eq : F (u j₀) = firstPartialCopula f j₀ u := by
    simp [F, Function.update_eq_self]
  rw [hFu_eq] at hF_deriv
  have hev_eq : (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, F s) =ᶠ[𝓝 (u j₀)]
      fun t : ℝ ↦
        copulaOfDensity (m + 1) hd f hf
          (fun i ↦ Set.projIcc 0 1 zero_le_one (Function.update u j₀ t i)) := by
    filter_upwards [Ioo_mem_nhds hu.2.1 hu.2.2] with t ht
    rw [intervalIntegral.integral_of_le ht.1.le, setIntegral_congr_set Ioc_ae_eq_Icc,
      copulaOfDensity_eq_setIntegral]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j₀
    have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j₀).symm
    let B : Set (Fin m → ℝ) :=
      Set.univ.pi fun k : Fin m ↦ Set.Icc (0 : ℝ) (u (j₀.succAbove k))
    have hpre : e.symm ⁻¹' (Set.univ.pi fun i : Fin (m + 1) ↦
        Set.Icc (0 : ℝ) ((Set.projIcc 0 1 zero_le_one (Function.update u j₀ t i) : unitInterval) :
          ℝ)) = Set.Icc (0 : ℝ) t ×ˢ B := by
      ext ⟨s, v⟩
      simp only [e, B, Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, Set.mem_univ_pi, Set.mem_prod, j₀.forall_iff_succAbove,
        Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Function.update_self,
        Set.coe_projIcc]
      have hproj_t : max 0 (min 1 t) = t := by
        rw [min_eq_right ht.2.le, max_eq_right ht.1.le]
      have hproj_u : ∀ k : Fin m,
          max 0 (min 1 (Function.update u j₀ t (j₀.succAbove k))) = u (j₀.succAbove k) := by
        intro k
        rw [Function.update_of_ne (Fin.succAbove_ne j₀ k)]
        have hk := hu.1 (j₀.succAbove k)
        rw [min_eq_right hk.2, max_eq_right hk.1]
      simp_rw [hproj_t, hproj_u]
    have hint : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ copulaDensityReal f (e.symm p))
        ((volume.restrict (Set.Icc (0 : ℝ) t)).prod (volume.restrict B)) := by
      rw [Measure.prod_restrict, ← hpre]
      refine (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr
        ((integrableOn_copulaDensityReal hf (m + 1)).mono_set fun x hx ↦ ?_)
      rw [mem_unitCube]; rw [Set.mem_univ_pi] at hx
      exact fun i ↦ ⟨(hx i).1, (hx i).2.trans (unitInterval.le_one _)⟩
    have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) t)) := ⟨by simp⟩
    have : IsFiniteMeasure (volume.restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_pi_pi]
          exact ENNReal.prod_lt_top fun _ _ ↦ by simp⟩
    rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding (copulaDensityReal f) _, hpre,
      ← Measure.prod_restrict, integral_prod _ hint]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    dsimp only [F, firstPartialCopula]
    rw [sliceBoxIntegral_erase_eq_insertNth j₀ f (Function.update u j₀ s), Function.update_self]
    have hB_eq : (Set.univ.pi fun k : Fin m ↦
        Set.Icc (0 : ℝ) (Function.update u j₀ s (j₀.succAbove k))) = B := by
      congr 1 with k
      rw [Function.update_of_ne (Fin.succAbove_ne j₀ k)]
    rw [hB_eq]
    rfl
  exact hF_deriv.congr_of_eventuallyEq hev_eq.symm

/-- Literal `deriv` version of Proposition 2, Part 1. -/
theorem deriv_copulaOfDensityFun {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ} (hf : IsUnitDensity f)
    (j : Fin d) {u : Fin d → ℝ} (hu : u ∈ vSet d j) :
    deriv (fun t : ℝ ↦
        copulaOfDensity d hd f hf (fun i ↦ Set.projIcc 0 1 zero_le_one (Function.update u j t i)))
      (u j) = firstPartialCopula f j u :=
  (hasDerivAt_copulaOfDensityFun hd hf j u hu).deriv

/-- **Proposition 2, Part 1 (`[0, 1]` bound)**: for every `u` with coordinates
in `[0, 1]`, `firstPartialCopula f j u ∈ [0, 1]`. -/
theorem firstPartialCopula_mem_Icc {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ} (hf : IsUnitDensity f)
    (j : Fin d) {u : Fin d → ℝ} (hu : ∀ i : Fin d, u i ∈ Set.Icc (0 : ℝ) 1) :
    firstPartialCopula f j u ∈ Set.Icc (0 : ℝ) 1 := by
  have hJ : (Finset.univ.erase j : Finset (Fin d)).Nonempty := by
    have h1 : (Finset.univ.erase j : Finset (Fin d)).card = d - 1 := by simp
    exact Finset.card_pos.mp (by omega)
  exact sliceBoxIntegral_mem_Icc hJ hf u u fun r _ ↦ hu r

/-- **Remark 1 (general copula first-derivative bound, `copula_density.tex` lines 201–202)**:
for any multivariate copula `C`, wherever the `j`-th partial derivative exists at a point
with `u j ∈ (0, 1)`, it lies in `[0, 1]` by monotonicity and `1`-Lipschitz continuity. -/
theorem deriv_multivariateCopula_mem_Icc {d : ℕ} (C : MultivariateCopula d) (j : Fin d)
    {u : Fin d → ℝ} (hu : u j ∈ Set.Ioo (0 : ℝ) 1)
    (hdiff : DifferentiableAt ℝ (fun t : ℝ ↦
      C (fun i ↦ Set.projIcc 0 1 zero_le_one (Function.update u j t i))) (u j)) :
    deriv (fun t : ℝ ↦
      C (fun i ↦ Set.projIcc 0 1 zero_le_one (Function.update u j t i))) (u j) ∈
        Set.Icc (0 : ℝ) 1 := by
  let φ : ℝ → ℝ := fun t ↦ C (fun i ↦ Set.projIcc 0 1 zero_le_one (Function.update u j t i))
  have htend : Tendsto (fun h : ℝ ↦ (φ (u j + h) - φ (u j)) / h) (𝓝[>] 0) (𝓝 (deriv φ (u j))) := by
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))
    simpa only [smul_eq_mul, div_eq_inv_mul] using h1
  let u₀ : Fin d → unitInterval := fun i ↦ Set.projIcc 0 1 zero_le_one (u i)
  let t₀ : unitInterval := ⟨u j, hu.1.le, hu.2.le⟩
  have hφ_mem : ∀ h : ℝ, h ∈ Set.Ioo (0 : ℝ) (1 - u j) →
      (φ (u j + h) - φ (u j)) / h ∈ Set.Icc (0 : ℝ) 1 := by
    intro h hh
    let t₁ : unitInterval := ⟨u j + h, by linarith [hu.1, hh.1], by linarith [hh.2]⟩
    have ht01 : t₀ ≤ t₁ := Subtype.coe_le_coe.mp (by change u j ≤ u j + h; linarith [hh.1])
    have hu0 : (fun i ↦ Set.projIcc 0 1 zero_le_one (u i)) = Function.update u₀ j t₀ := by
      ext i
      by_cases hi : i = j
      · subst hi
        rw [Function.update_self, Set.coe_projIcc, min_eq_right hu.2.le, max_eq_right hu.1.le]
      · simp [u₀, Function.update_of_ne hi]
    have huh : (fun i ↦ Set.projIcc 0 1 zero_le_one (Function.update u j (u j + h) i)) =
        Function.update u₀ j t₁ := by
      ext i
      by_cases hi : i = j
      · subst hi
        rw [Function.update_self, Function.update_self, Set.coe_projIcc,
          min_eq_right (by linarith [hh.2]), max_eq_right (by linarith [hu.1, hh.1])]
      · simp [u₀, Function.update_of_ne hi]
    have harg0 : φ (u j) = C (Function.update u₀ j t₀) := by
      dsimp only [φ]
      rw [Function.update_eq_self, hu0]
    have hargh : φ (u j + h) = C (Function.update u₀ j t₁) := by
      dsimp only [φ]
      rw [huh]
    have hlow : 0 ≤ φ (u j + h) - φ (u j) := by
      rw [harg0, hargh]
      exact sub_nonneg.mpr (C.mono_update u₀ j ht01)
    have hhigh : φ (u j + h) - φ (u j) ≤ h := by
      rw [harg0, hargh]
      simpa [t₁, t₀] using C.sub_update_le u₀ j ht01
    exact ⟨div_nonneg hlow hh.1.le, (div_le_one hh.1).mpr hhigh⟩
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), (φ (u j + h) - φ (u j)) / h ∈ Set.Icc (0 : ℝ) 1 := by
    have hIio : Set.Iio (1 - u j) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (sub_pos.mpr hu.2)
    filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hIio)] with h hh
    exact hφ_mem h ⟨mem_Ioi.mp hh.1, mem_Iio.mp hh.2⟩
  exact ⟨ge_of_tendsto htend (hev.mono fun _ h ↦ h.1),
    le_of_tendsto htend (hev.mono fun _ h ↦ h.2)⟩

/-! ### 2. Second-Order Partial Derivatives -/

/-- Explicit formula for the second-order partial derivative `∂_i ∂_j C_f(u)` (`d ≥ 3`):
* For `i ≠ j`, the `(d - 2)`-dimensional slice box integral over `[0, u_{-\{i,j\}}]`.
* For `i = j`, the difference of `(d - 2)`-dimensional slice box integrals at `k_0 = u_{k_0}` minus
  at `k_0 = 0`, where `k_0` is a chosen coordinate different from `j` (independent of the choice
  by exchangeability). -/
def secondPartialCopula {d : ℕ} (f : ℝ → ℝ) (i j : Fin d) (u : Fin d → ℝ) : ℝ :=
  if i ≠ j then
    let J : Finset (Fin d) := (Finset.univ.erase j).erase i
    sliceBoxIntegral J f (fun r ↦ u r.1) (fun k ↦ u k.1)
  else
    let k₀ : Fin d := if j = ⟨0, Fin.pos j⟩ then ⟨1 % d, Nat.mod_lt 1 (Fin.pos j)⟩ else
      ⟨0, Fin.pos j⟩
    let J : Finset (Fin d) := (Finset.univ.erase j).erase k₀
    sliceBoxIntegral J f (fun r ↦ u r.1) (fun k ↦ u k.1) -
      sliceBoxIntegral J f (fun r ↦ u r.1) (fun k ↦ Function.update u k₀ 0 k.1)

private lemma ne_of_if_zero_eq_mod {d : ℕ} (hd : 3 ≤ d) (i : Fin d) :
    (if i = ⟨0, Fin.pos i⟩ then ⟨1 % d, Nat.mod_lt 1 (Fin.pos i)⟩ else ⟨0, Fin.pos i⟩) ≠ i := by
  split_ifs with h0
  · rw [h0]; intro h
    have h1 : (1 % d : ℕ) = 0 := congrArg Fin.val h
    rw [Nat.mod_eq_of_lt (by omega : 1 < d)] at h1
    omega
  · exact Ne.symm h0

private lemma nonempty_erase_erase {d : ℕ} (hd : 3 ≤ d) {a b : Fin d} (hab : a ≠ b) :
    ((Finset.univ.erase b).erase a : Finset (Fin d)).Nonempty := by
  have h1 : (Finset.univ.erase b : Finset (Fin d)).card = d - 1 := by simp
  have ha_mem : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
  exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha_mem, h1]; omega)

/-- Continuity of `secondPartialCopula f i j` on all of `ℝ^d` for `d ≥ 3`. -/
theorem continuous_secondPartialCopula_univ {d : ℕ} (hd : 3 ≤ d) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) (i j : Fin d) :
    Continuous (secondPartialCopula f i j) := by
  by_cases hij : i ≠ j
  · let J : Finset (Fin d) := (Finset.univ.erase j).erase i
    have hJ : J.Nonempty := nonempty_erase_erase hd hij
    have heq : secondPartialCopula f i j =
        fun u ↦ sliceBoxIntegral J f (fun r ↦ u r.1) (fun k ↦ u k.1) := by
      ext u; simp [secondPartialCopula, hij, J]
    rw [heq]
    have h_left : Continuous (fun u : Fin d → ℝ ↦ fun r : J ↦ u r.1) :=
      continuous_pi fun r ↦ continuous_apply r.1
    have h_right : Continuous (fun u : Fin d → ℝ ↦ fun k : {r : Fin d // r ∉ J} ↦ u k.1) :=
      continuous_pi fun k ↦ continuous_apply k.1
    exact (continuous_sliceBoxIntegral hJ hf).comp (h_left.prodMk h_right)
  · push Not at hij
    subst hij
    let k₀ : Fin d := if i = ⟨0, Fin.pos i⟩ then ⟨1 % d, Nat.mod_lt 1 (Fin.pos i)⟩ else
      ⟨0, Fin.pos i⟩
    have hk₀_ne : k₀ ≠ i := ne_of_if_zero_eq_mod hd i
    let J : Finset (Fin d) := (Finset.univ.erase i).erase k₀
    have hJ : J.Nonempty := nonempty_erase_erase hd hk₀_ne
    have heq : secondPartialCopula f i i =
        fun u ↦ sliceBoxIntegral J f (fun r ↦ u r.1) (fun k ↦ u k.1) -
          sliceBoxIntegral J f (fun r ↦ u r.1) (fun k ↦ Function.update u k₀ 0 k.1) := by
      ext u; simp [secondPartialCopula, k₀, J]
    rw [heq]
    have h1_left : Continuous (fun u : Fin d → ℝ ↦ fun r : J ↦ u r.1) :=
      continuous_pi fun r ↦ continuous_apply r.1
    have h1_right : Continuous (fun u : Fin d → ℝ ↦ fun k : {r : Fin d // r ∉ J} ↦ u k.1) :=
      continuous_pi fun k ↦ continuous_apply k.1
    have h1 := (continuous_sliceBoxIntegral hJ hf).comp (h1_left.prodMk h1_right)
    have hupd_cont : Continuous (fun u : Fin d → ℝ ↦ fun k : {r : Fin d // r ∉ J} ↦
        Function.update u k₀ 0 k.1) := by
      refine continuous_pi fun k ↦ ?_
      by_cases hk : k.1 = k₀
      · refine (continuous_const (y := (0 : ℝ))).congr fun u ↦ ?_
        rw [hk, Function.update_self]
      · refine (continuous_apply k.1).congr fun u ↦ ?_
        exact (Function.update_of_ne hk 0 u).symm
    have h2 := (continuous_sliceBoxIntegral hJ hf).comp (h1_left.prodMk hupd_cont)
    exact h1.sub h2

/-- **Proposition 2, Part 2 (continuity)**: for `d ≥ 3`,
`secondPartialCopula f i j` is continuous on `vSet d i ∩ vSet d j`. -/
theorem continuous_secondPartialCopula {d : ℕ} (hd : 3 ≤ d) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) (i j : Fin d) :
    ContinuousOn (secondPartialCopula f i j) (vSet d i ∩ vSet d j) :=
  (continuous_secondPartialCopula_univ hd hf i j).continuousOn

private lemma hasDerivAt_integral_box_shift_coord {d : ℕ} (hd : 3 ≤ d) (j : Fin d)
    {f : ℝ → ℝ} (hf : IsUnitDensity f) (u : Fin d → ℝ)
    (k₀ : Fin d) (hk₀_ne : k₀ ≠ j) (huk₀ : 0 ≤ u k₀) :
    let J : Finset (Fin d) := (Finset.univ.erase j).erase k₀
    HasDerivAt
      (fun δ : ℝ ↦ firstPartialCopula f j (Function.update u j (u j + δ)))
      (sliceBoxIntegral J f (fun r ↦ u r.1) (fun k ↦ u k.1) -
        sliceBoxIntegral J f (fun r ↦ u r.1) (fun k ↦ Function.update u k₀ 0 k.1)) 0 := by
  intro J
  have hk₀_mem : k₀ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hk₀_ne, Finset.mem_univ k₀⟩
  let g : ℝ → ℝ := fun s ↦ sliceBoxIntegral J f (fun r ↦ u r.1) (fun k ↦ Function.update u k₀ s k.1)
  have hJ : J.Nonempty := nonempty_erase_erase hd hk₀_ne
  have hg_cont : Continuous g :=
    (continuous_sliceBoxIntegral hJ hf).comp
      (continuous_const.prodMk (continuous_pi fun k ↦ continuous_update_coord u k₀ k.1))
  have hderiv_top : HasDerivAt (fun δ : ℝ ↦ ∫ s in (0 : ℝ)..(u k₀ + δ), g s) (g (u k₀)) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s) (g (u k₀ + 0)) (u k₀ + 0) :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 (u k₀ + 0))
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 (u k₀ + 0))) hg_cont.continuousAt
    have h2 : HasDerivAt (fun δ : ℝ ↦ u k₀ + δ) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (u k₀)
    have hc : HasDerivAt (fun δ : ℝ ↦ ∫ s in (0 : ℝ)..(u k₀ + δ), g s) (g (u k₀ + 0) * 1) 0 :=
      h1.comp 0 h2
    simpa [add_zero, mul_one] using hc
  have hderiv_bot : HasDerivAt (fun δ : ℝ ↦ ∫ s in (0 : ℝ)..δ, g s) (g 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable (μ := volume) 0 0)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 0)) hg_cont.continuousAt
  have hderiv_diff : HasDerivAt (fun δ : ℝ ↦ ∫ s in δ..(u k₀ + δ), g s) (g (u k₀) - g 0) 0 := by
    have heq : (fun δ : ℝ ↦ ∫ s in δ..(u k₀ + δ), g s) =
        fun δ : ℝ ↦ (∫ s in (0 : ℝ)..(u k₀ + δ), g s) - ∫ s in (0 : ℝ)..δ, g s := by
      ext δ
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) 0 δ)
        (hg_cont.intervalIntegrable (μ := volume) δ (u k₀ + δ))
      linarith
    rw [heq]
    exact hderiv_top.sub hderiv_bot
  have hj_not_J : j ∉ J := fun h ↦ Finset.notMem_erase j Finset.univ (Finset.mem_of_mem_erase h)
  have hk₀_not_J : k₀ ∉ J := Finset.notMem_erase k₀ _
  have hcongr_val : (fun δ : ℝ ↦ firstPartialCopula f j (Function.update u j (u j + δ))) =
      fun δ : ℝ ↦ ∫ s in δ..(u k₀ + δ), g s := by
    ext δ
    rw [firstPartialCopula_def]
    let u_δ : Fin d → ℝ := Function.update u j (u j + δ)
    have hu_δ_k₀ : u_δ k₀ = u k₀ := Function.update_of_ne hk₀_ne _ u
    have hsplit := sliceBoxIntegral_split_one (Finset.univ.erase j) hf k₀ hk₀_mem u_δ
      (hu_δ_k₀ ▸ huk₀)
    rw [hu_δ_k₀] at hsplit
    rw [hsplit]
    have hinner_eq : ∀ s : ℝ,
        sliceBoxIntegral J f (fun r ↦ Function.update u_δ k₀ s r.1)
            (fun m ↦ Function.update u_δ k₀ s m.1) =
          g (s + δ) := by
      intro s
      have hupd_comm : Function.update u_δ k₀ s =
          Function.update (Function.update u k₀ s) j (Function.update u k₀ s j + δ) := by
        ext r
        by_cases hrk : r = k₀
        · rw [hrk, Function.update_self, Function.update_of_ne hk₀_ne, Function.update_self]
        · by_cases hrj : r = j
          · rw [hrj, Function.update_of_ne hk₀_ne.symm, Function.update_self]
            dsimp only [u_δ]
            rw [Function.update_self, Function.update_of_ne hk₀_ne.symm]
          · simp [u_δ, hrk, hrj]
      rw [hupd_comm, sliceBoxIntegral_shift_outside J f k₀ j hk₀_not_J hj_not_J
        (Function.update u k₀ s) δ]
      have hupd_s : Function.update (Function.update u k₀ s) k₀
          (Function.update u k₀ s k₀ + δ) = Function.update u k₀ (s + δ) := by
        ext r
        by_cases hrk : r = k₀ <;> simp [hrk]
      rw [hupd_s]
      simp only [g]
      congr 1 with r
      have hr : r.1 ≠ k₀ := fun h ↦ hk₀_not_J (h ▸ r.2)
      simp [Function.update_of_ne hr]
    change (∫ s in (0 : ℝ)..(u k₀),
        sliceBoxIntegral J f (fun r ↦ Function.update u_δ k₀ s r.1)
          (fun m ↦ Function.update u_δ k₀ s m.1)) =
      ∫ s in δ..(u k₀ + δ), g s
    simp_rw [hinner_eq]
    have htr := intervalIntegral.integral_comp_add_right g δ (a := 0) (b := u k₀)
    simp only [zero_add] at htr
    exact htr
  rw [hcongr_val]
  have hg_u : g (u k₀) = sliceBoxIntegral J f (fun r ↦ u r.1) (fun k ↦ u k.1) := by
    simp [g, Function.update_eq_self]
  have hg_0 : g 0 = sliceBoxIntegral J f (fun r ↦ u r.1) (fun k ↦ Function.update u k₀ 0 k.1) := rfl
  rwa [hg_u, hg_0] at hderiv_diff

/-- **Proposition 2, Part 2 (existence and formula)**: for `d ≥ 3` and
`u ∈ vSet d i ∩ vSet d j`, the second-order partial derivative `∂_i (firstPartialCopula f j)`
along coordinate `i` at `u i` exists and equals `secondPartialCopula f i j u`. -/
theorem hasDerivAt_firstPartialCopula {d : ℕ} (hd : 3 ≤ d) {f : ℝ → ℝ} (hf : IsUnitDensity f)
    (i j : Fin d) (u : Fin d → ℝ) (hu : u ∈ vSet d i ∩ vSet d j) :
    HasDerivAt (fun t : ℝ ↦ firstPartialCopula f j (Function.update u i t))
      (secondPartialCopula f i j u) (u i) := by
  by_cases hij : i ≠ j
  · let J : Finset (Fin d) := (Finset.univ.erase j).erase i
    have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have hJ : J.Nonempty := nonempty_erase_erase hd hij
    let G : ℝ → ℝ := fun s ↦
      sliceBoxIntegral J f (fun r ↦ Function.update u i s r.1) (fun k ↦ Function.update u i s k.1)
    have hG_cont : Continuous G :=
      (continuous_sliceBoxIntegral hJ hf).comp
        ((continuous_pi fun r : J ↦ continuous_update_coord u i r.1).prodMk
          (continuous_pi fun k : {r : Fin d // r ∉ J} ↦ continuous_update_coord u i k.1))
    have hderiv := intervalIntegral.integral_hasDerivAt_right
      (hG_cont.intervalIntegrable 0 (u i))
      (hG_cont.stronglyMeasurableAtFilter volume (𝓝 (u i))) hG_cont.continuousAt
    have hGu : G (u i) = secondPartialCopula f i j u := by
      simp [G, secondPartialCopula, hij, J, Function.update_eq_self]
    rw [hGu] at hderiv
    have hev : (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, G s) =ᶠ[𝓝 (u i)]
        fun t : ℝ ↦ firstPartialCopula f j (Function.update u i t) := by
      filter_upwards [Ioo_mem_nhds hu.1.2.1 hu.1.2.2] with t ht
      rw [firstPartialCopula_def]
      have hupd_pos : 0 ≤ Function.update u i t i := by
        rw [Function.update_self]; exact ht.1.le
      have hsplit := sliceBoxIntegral_split_one (Finset.univ.erase j) hf i hi_mem
        (Function.update u i t) hupd_pos
      rw [Function.update_self] at hsplit
      rw [hsplit]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp [G, J, Function.update_idem]
    exact hderiv.congr_of_eventuallyEq hev.symm
  · push Not at hij
    subst hij
    let k₀ : Fin d := if i = ⟨0, Fin.pos i⟩ then ⟨1 % d, Nat.mod_lt 1 (Fin.pos i)⟩ else
      ⟨0, Fin.pos i⟩
    have hk₀_ne : k₀ ≠ i := ne_of_if_zero_eq_mod hd i
    have hshift := hasDerivAt_integral_box_shift_coord hd i hf u k₀ hk₀_ne (hu.1.1 k₀).1
    let subUi : ℝ → ℝ := fun t ↦ t - u i
    have hsub2 : HasDerivAt subUi 1 (u i) := (hasDerivAt_id (u i)).sub_const (u i)
    have hshift'' : HasDerivAt (fun δ : ℝ ↦ firstPartialCopula f i (Function.update u i (u i + δ)))
        (secondPartialCopula f i i u) (subUi (u i)) := by
      dsimp only [subUi]
      rw [sub_self]
      simpa [secondPartialCopula, k₀] using hshift
    have hcomb := HasDerivAt.comp (u i) hshift'' hsub2
    have heq_fun : ((fun δ : ℝ ↦ firstPartialCopula f i (Function.update u i (u i + δ))) ∘
        subUi) = fun x : ℝ ↦ firstPartialCopula f i (Function.update u i x) := by
      ext x; simp [subUi, Function.comp_apply]
    rw [heq_fun] at hcomb
    simpa using hcomb

/-- Literal iterated `HasDerivAt` version of Proposition 2, Part 2: the
second-order partial derivative of `C_f` along `(i, j)` exists at `u ∈ vSet d i ∩ vSet d j` and
equals `secondPartialCopula f i j u`. -/
theorem hasDerivAt_deriv_copulaOfDensityFun {d : ℕ} (hd : 3 ≤ d) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) (i j : Fin d) {u : Fin d → ℝ} (hu : u ∈ vSet d i ∩ vSet d j) :
    HasDerivAt
      (fun t : ℝ ↦
        deriv (fun s : ℝ ↦
          copulaOfDensity d (by omega) f hf
            (fun r ↦ Set.projIcc 0 1 zero_le_one (Function.update (Function.update u i t) j s r)))
          (Function.update u i t j))
      (secondPartialCopula f i j u) (u i) := by
  have hd2 : 2 ≤ d := by omega
  have hev : (fun t : ℝ ↦
      deriv (fun s : ℝ ↦
        copulaOfDensity d hd2 f hf
          (fun r ↦ Set.projIcc 0 1 zero_le_one (Function.update (Function.update u i t) j s r)))
        (Function.update u i t j)) =ᶠ[𝓝 (u i)]
      fun t : ℝ ↦ firstPartialCopula f j (Function.update u i t) := by
    filter_upwards [Ioo_mem_nhds hu.1.2.1 hu.1.2.2] with t ht
    have hmem : Function.update u i t ∈ vSet d j := by
      refine ⟨fun r ↦ ?_, ?_⟩
      · by_cases hr : r = i
        · subst hr; simp [ht.1.le, ht.2.le]
        · rw [Function.update_of_ne hr]; exact hu.1.1 r
      · by_cases hij : j = i
        · subst hij; simp [ht]
        · rw [Function.update_of_ne hij]; exact hu.2.2
    exact deriv_copulaOfDensityFun hd2 hf j hmem
  exact (hasDerivAt_firstPartialCopula hd hf i j u hu).congr_of_eventuallyEq hev

/-- Literal iterated `deriv` identity for Proposition 2, Part 2. -/
theorem deriv_deriv_copulaOfDensityFun {d : ℕ} (hd : 3 ≤ d) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) (i j : Fin d) {u : Fin d → ℝ} (hu : u ∈ vSet d i ∩ vSet d j) :
    deriv (fun t : ℝ ↦
      deriv (fun s : ℝ ↦
        copulaOfDensity d (by omega) f hf
          (fun r ↦ Set.projIcc 0 1 zero_le_one (Function.update (Function.update u i t) j s r)))
        (Function.update u i t j)) (u i) =
      secondPartialCopula f i j u :=
  (hasDerivAt_deriv_copulaOfDensityFun hd hf i j hu).deriv

/-- **Proposition 2, Part 2 (`[-1, 1]` bound)**: for `d ≥ 3` and every
`u` with coordinates in `[0, 1]`, `|secondPartialCopula f i j u| ≤ 1`. -/
theorem abs_secondPartialCopula_le_one {d : ℕ} (hd : 3 ≤ d) {f : ℝ → ℝ} (hf : IsUnitDensity f)
    (i j : Fin d) {u : Fin d → ℝ} (hu : ∀ r : Fin d, u r ∈ Set.Icc (0 : ℝ) 1) :
    |secondPartialCopula f i j u| ≤ 1 := by
  by_cases hij : i ≠ j
  · let J : Finset (Fin d) := (Finset.univ.erase j).erase i
    have hJ : J.Nonempty := nonempty_erase_erase hd hij
    have hmem := sliceBoxIntegral_mem_Icc hJ hf u u fun r _ ↦ hu r
    simp only [secondPartialCopula, hij, ne_eq, not_false_eq_true, ↓reduceIte]
    exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
  · push Not at hij
    subst hij
    let k₀ : Fin d := if i = ⟨0, Fin.pos i⟩ then ⟨1 % d, Nat.mod_lt 1 (Fin.pos i)⟩ else
      ⟨0, Fin.pos i⟩
    have hk₀_ne : k₀ ≠ i := ne_of_if_zero_eq_mod hd i
    let J : Finset (Fin d) := (Finset.univ.erase i).erase k₀
    have hJ : J.Nonempty := nonempty_erase_erase hd hk₀_ne
    have hmem1 := sliceBoxIntegral_mem_Icc hJ hf u u fun r _ ↦ hu r
    have hmem2 := sliceBoxIntegral_mem_Icc hJ hf u (Function.update u k₀ 0) fun r _ ↦ hu r
    simp only [secondPartialCopula, ne_eq, not_true_eq_false, ↓reduceIte]
    exact abs_le.mpr ⟨by linarith [hmem1.1, hmem2.2], by linarith [hmem1.2, hmem2.1]⟩

end Papers.arxiv_2204_04336
