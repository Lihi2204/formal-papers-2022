module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Storm, Wouter Kager, Michel Mandjes,
   Sem Borst, "Stability of a Stochastic Ring Network", arXiv:2206.07006 (v1),
   https://arxiv.org/abs/2206.07006, DOI: https://doi.org/10.1016/j.peva.2023.102355. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.LocalStieltjes
public import Papers.arxiv_2206_07006.MulticlassNetwork
public import TauCeti.Analysis.Convex.Sequence.Interpolation

/-!
# Stochastic Ring Network: Fluid Model Equations and Functional Limit Lemmas

Formalization of the continuous-time fluid model definitions of Section 5.2 and Section 5.3
(`\label{sec: fluid model}`, `\label{fluid eq 1}`–`\label{fluid eq 6}`,
`\label{Def: fluid model stability}`) together with the uniform-convergence-on-compacts lemmas of
Appendix B (`\label{Lemma: fLLN}`, `\label{Lemma: uoc convergence of sequences}`) of
*Stability of a Stochastic Ring Network* (`arXiv:2206.07006v1`, Pieter Jacob Storm, Wouter Kager,
Michel Mandjes, Sem Borst), proved under standard Lean axioms.

## Main declarations

* `classL1Norm`: `L¹`-norm `∑_{c ∈ 𝒦} |v c|` on `NetworkClass L → ℝ`, matching `multiclassNorm`
  on integer queue vectors.
* `nonnegStieltjesMeasure`: nonatomic Lebesgue–Stieltjes Borel measure on `ℝ` associated with a
  nondecreasing `1`-Lipschitz function on `[0, ∞)` clamped to `g 0` on `(-∞, 0]`.
* `tendstoUniformlyOn_scaled_monotone`, `tendsto_sSup_scaled_monotone`: functional strong-law
  scaling lemma (`\label{Lemma: fLLN}`).
* `uoc_convergence_comp`, `uoc_convergence_stieltjesIntegral`, `uoc_convergence_of_sequences`:
  uniform composition and Lebesgue–Stieltjes convergence
  (`\label{Lemma: uoc convergence of sequences}`).
* `fluidArrivalVec`, `fluidIdleTime`, `IsFluidModelSolution`, `IsFluidStable`: fluid model
  equations `(fluid eq 1)`–`(fluid eq 6)` and stability definition
  (`\label{Def: fluid model stability}`).

## Source correspondence

In `arXiv:2206.07006`:
* `Stability1_9_sec5.tex` (`\label{sec: fluid model}`, `\label{fluid eq 1}`–`\label{fluid eq 6}`,
  `\label{Def: fluid model stability}`): `fluidArrivalVec`, `fluidIdleTime`,
  `IsFluidModelSolution`, `IsFluidStable`.
* `Stability1_9_secB.tex` (`\label{Lemma: fLLN}`, `\label{Lemma: uoc convergence of sequences}`):
  `tendstoUniformlyOn_scaled_monotone`, `tendsto_sSup_scaled_monotone`,
  `uoc_convergence_comp`, `uoc_convergence_stieltjesIntegral`, `uoc_convergence_of_sequences`.
-/

public section

namespace Papers.arxiv_2206_07006

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal BigOperators Topology Matrix

/-! ### 1. `L¹`-norm on `NetworkClass L → ℝ` -/

section ClassNorm

/-- `L¹`-norm `‖v‖ = ∑_{c ∈ 𝒦} |v c|` on `NetworkClass L → ℝ`. -/
def classL1Norm {L : ℕ} (v : NetworkClass L → ℝ) : ℝ :=
  ∑ c : NetworkClass L, |v c|

/-- Unfolding identity for `classL1Norm`. -/
theorem classL1Norm_def {L : ℕ} (v : NetworkClass L → ℝ) :
    classL1Norm v = ∑ c : NetworkClass L, |v c| := by rfl

/-- The `L¹`-norm of the zero class vector is `0`. -/
@[simp, grind =]
theorem classL1Norm_zero (L : ℕ) : classL1Norm (0 : NetworkClass L → ℝ) = 0 := by
  simp [classL1Norm_def]

/-- Nonnegativity of `classL1Norm`. -/
theorem classL1Norm_nonneg {L : ℕ} (v : NetworkClass L → ℝ) : 0 ≤ classL1Norm v :=
  Finset.sum_nonneg fun c _ ↦ abs_nonneg (v c)

/-- Definiteness of `classL1Norm`: `classL1Norm v = 0 ↔ v = 0`. -/
@[simp, grind =]
theorem classL1Norm_eq_zero_iff {L : ℕ} (v : NetworkClass L → ℝ) :
    classL1Norm v = 0 ↔ v = 0 := by
  rw [classL1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ abs_nonneg (v c)]
  refine ⟨fun h ↦ funext fun c ↦ abs_eq_zero.mp (h c (Finset.mem_univ c)),
    fun h c _ ↦ by simp [h]⟩

/-- Coordinatewise domination `|v c| ≤ classL1Norm v`. -/
theorem abs_apply_le_classL1Norm {L : ℕ} (v : NetworkClass L → ℝ) (c : NetworkClass L) :
    |v c| ≤ classL1Norm v :=
  Finset.single_le_sum (fun c' _ ↦ abs_nonneg (v c')) (Finset.mem_univ c)

/-- Sign invariance `classL1Norm (-v) = classL1Norm v`. -/
@[simp, grind =]
theorem classL1Norm_neg {L : ℕ} (v : NetworkClass L → ℝ) :
    classL1Norm (-v) = classL1Norm v := by
  simp [classL1Norm_def]

/-- Symmetry of distance `classL1Norm (u - v) = classL1Norm (v - u)`. -/
theorem classL1Norm_sub_comm {L : ℕ} (u v : NetworkClass L → ℝ) :
    classL1Norm (u - v) = classL1Norm (v - u) := by
  simp_rw [classL1Norm_def, Pi.sub_apply, abs_sub_comm]

/-- Triangle inequality for `classL1Norm`. -/
theorem classL1Norm_add_le {L : ℕ} (u v : NetworkClass L → ℝ) :
    classL1Norm (u + v) ≤ classL1Norm u + classL1Norm v := by
  rw [classL1Norm_def, classL1Norm_def, classL1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ ↦ abs_add_le (u c) (v c)

/-- Absolute homogeneity `classL1Norm (r • v) = |r| * classL1Norm v`. -/
theorem classL1Norm_smul {L : ℕ} (r : ℝ) (v : NetworkClass L → ℝ) :
    classL1Norm (r • v) = |r| * classL1Norm v := by
  simp_rw [classL1Norm_def, Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]

/-- Compatibility of `classL1Norm` with `multiclassNorm` on integer queue vectors. -/
@[simp]
theorem classL1Norm_multiclassQueue_cast {L : ℕ} (x : MulticlassState L) :
    classL1Norm (fun c ↦ (multiclassQueue x c : ℝ)) = (multiclassNorm x : ℝ) := by
  rw [classL1Norm_def, multiclassNorm_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun c _ ↦ abs_of_nonneg (Nat.cast_nonneg _)

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (F : ι → X → ℝ) (hF : ∀ i ∈ s, Continuous (F i)) :
    Continuous (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [heq]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Continuity of `classL1Norm` on `NetworkClass L → ℝ`. -/
theorem continuous_classL1Norm (L : ℕ) : Continuous (classL1Norm (L := L)) := by
  have heq : (classL1Norm (L := L)) = fun v ↦ ∑ c : NetworkClass L, |v c| :=
    funext classL1Norm_def
  rw [heq]
  exact continuous_sum_finset Finset.univ _ fun c _ ↦ continuous_abs.comp (continuous_apply c)

end ClassNorm

/-! ### 2. Continuous-time linear interpolation (`TauCeti.linearInterpolate`) -/

section LinearInterpolation

private lemma linearInterpolate_add (f g : ℕ → ℝ) (t : ℝ) :
    linearInterpolate (fun n ↦ f n + g n) t = linearInterpolate f t + linearInterpolate g t := by
  simp only [linearInterpolate_def]
  ring

private lemma linearInterpolate_sub (f g : ℕ → ℝ) (t : ℝ) :
    linearInterpolate (fun n ↦ f n - g n) t = linearInterpolate f t - linearInterpolate g t := by
  simp only [linearInterpolate_def]
  ring

private lemma linearInterpolate_const_mul (c : ℝ) (f : ℕ → ℝ) (t : ℝ) :
    linearInterpolate (fun n ↦ c * f n) t = c * linearInterpolate f t := by
  simp only [linearInterpolate_def]
  ring

private lemma linearInterpolate_const (c : ℝ) (t : ℝ) :
    linearInterpolate (fun _ : ℕ ↦ c) t = c := by
  simp [linearInterpolate_def]

private lemma linearInterpolate_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℝ) (t : ℝ) :
    linearInterpolate (fun n ↦ ∑ i ∈ s, F i n) t = ∑ i ∈ s, linearInterpolate (F i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [linearInterpolate_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [linearInterpolate_add, ih]

private lemma linearInterpolate_natCast_id (t : ℝ) :
    linearInterpolate (fun n : ℕ ↦ (n : ℝ)) t = t := by
  simpa using linearInterpolate_affine 0 1 t

private lemma linearInterpolate_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ linearInterpolate f t := by
  simpa [linearInterpolate_const] using linearInterpolate_mono hf ht

private lemma monotoneOn_linearInterpolate {f : ℕ → ℝ} (hf : Monotone f) :
    MonotoneOn (linearInterpolate f) (Ici 0) := by
  intro s hs t ht hst
  change 0 ≤ s at hs
  change 0 ≤ t at ht
  let j := ⌊s⌋₊
  let k := ⌊t⌋₊
  have hj_le_k : j ≤ k := Nat.floor_mono hst
  have hs_lo : (j : ℝ) ≤ s := Nat.floor_le hs
  have hs_hi : s ≤ (j : ℝ) + 1 := (Nat.lt_floor_add_one s).le
  have ht_lo : (k : ℝ) ≤ t := Nat.floor_le ht
  have hfj : 0 ≤ f (j + 1) - f j := sub_nonneg.mpr (hf (Nat.le_succ j))
  have hfk : 0 ≤ f (k + 1) - f k := sub_nonneg.mpr (hf (Nat.le_succ k))
  rcases hj_le_k.eq_or_lt with hjk | hjk
  · rw [linearInterpolate_def, linearInterpolate_def]
    change f j + (s - j) * (f (j + 1) - f j) ≤ f k + (t - k) * (f (k + 1) - f k)
    rw [← hjk]
    nlinarith
  · have hj1_le_k : f (j + 1) ≤ f k := hf (Nat.succ_le_of_lt hjk)
    have hleft : linearInterpolate f s ≤ f (j + 1) := by
      rw [linearInterpolate_def]
      change f j + (s - j) * (f (j + 1) - f j) ≤ f (j + 1)
      nlinarith
    have hright : f k ≤ linearInterpolate f t := by
      rw [linearInterpolate_def]
      change f k ≤ f k + (t - k) * (f (k + 1) - f k)
      nlinarith
    exact hleft.trans (hj1_le_k.trans hright)

private lemma abs_linearInterpolate_sub_le {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ n, |f (n + 1) - f n| ≤ C) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |linearInterpolate f t - linearInterpolate f s| ≤ C * |t - s| := by
  have hg₁ : Monotone (fun n : ℕ ↦ C * (n : ℝ) + f n) := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    have h := (abs_le.mp (hf n)).1
    push_cast
    linarith
  have hg₂ : Monotone (fun n : ℕ ↦ C * (n : ℝ) - f n) := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    have h := (abs_le.mp (hf n)).2
    push_cast
    linarith
  have bound_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
      |linearInterpolate f b - linearInterpolate f a| ≤ C * (b - a) := by
    have m₁ := monotoneOn_linearInterpolate hg₁ ha hb hab
    have m₂ := monotoneOn_linearInterpolate hg₂ ha hb hab
    simp only [linearInterpolate_add, linearInterpolate_sub, linearInterpolate_const_mul,
      linearInterpolate_natCast_id] at m₁ m₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact bound_le hs ht hst
  · rw [abs_sub_comm (linearInterpolate f t) (linearInterpolate f s),
      abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact bound_le ht hs hts

private lemma linearInterpolate_comp_nat {T : ℕ → ℕ}
    (hT : ∀ n, T (n + 1) = T n ∨ T (n + 1) = T n + 1) (Phi : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    linearInterpolate (fun n ↦ Phi (T n)) t =
      linearInterpolate Phi (linearInterpolate (fun n ↦ (T n : ℝ)) t) := by
  let k := ⌊t⌋₊
  have htk : t ∈ Icc (k : ℝ) (k + 1) := ⟨Nat.floor_le ht, (Nat.lt_floor_add_one t).le⟩
  rw [linearInterpolate_of_mem_Icc (fun n ↦ Phi (T n)) htk,
    linearInterpolate_of_mem_Icc (fun n ↦ (T n : ℝ)) htk]
  rcases hT k with heq | hsucc
  · rw [heq, sub_self, mul_zero, add_zero, sub_self, mul_zero, add_zero,
      linearInterpolate_natCast]
  · have hcast : (T (k + 1) : ℝ) - (T k : ℝ) = 1 := by
      rw [hsucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [hcast, mul_one]
    have hu_mem : (T k : ℝ) + (t - k) ∈ Icc (T k : ℝ) ((T k : ℝ) + 1) :=
      ⟨by linarith [htk.1], by linarith [htk.2]⟩
    rw [linearInterpolate_of_mem_Icc Phi hu_mem, hsucc]
    ring

end LinearInterpolation

/-! ### 3. Appendix B Functional Limit Lemmas (`\label{Lemma: fLLN}` and
`\label{Lemma: uoc convergence of sequences}`) -/

section FunctionalLemmas

private def extendNonneg (g : ℝ → ℝ) (u : ℝ) : ℝ := g (max 0 u)

private lemma extendNonneg_def (g : ℝ → ℝ) (u : ℝ) : extendNonneg g u = g (max 0 u) := by rfl

private lemma extendNonneg_of_nonneg (g : ℝ → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    extendNonneg g u = g u := by
  rw [extendNonneg_def, max_eq_right hu]

private lemma monotone_clamp_zero {g : ℝ → ℝ} (hg : MonotoneOn g (Ici 0)) :
    Monotone (fun u : ℝ ↦ g (max 0 u)) :=
  fun a b hab ↦ hg (le_max_left 0 a) (le_max_left 0 b) (max_le_max le_rfl hab)

private lemma abs_max_zero_sub_le (x y : ℝ) : |max 0 y - max 0 x| ≤ |y - x| := by
  rcases le_total 0 y with hy | hy <;> rcases le_total 0 x with hx | hx <;>
    simp only [max_eq_left, max_eq_right, hy, hx, sub_self, abs_zero, abs_nonneg] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (y - x), neg_abs_le (y - x)]

private lemma continuous_clamp_zero_of_lipschitz {g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ s ≥ 0, ∀ t ≥ 0, |g t - g s| ≤ C * |t - s|) :
    Continuous (fun u : ℝ ↦ g (max 0 u)) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  rw [Real.dist_eq] at hy
  calc |g (max 0 y) - g (max 0 x)|
      ≤ C * |max 0 y - max 0 x| := hg _ (le_max_left 0 x) _ (le_max_left 0 y)
    _ ≤ C * |y - x| := mul_le_mul_of_nonneg_left (abs_max_zero_sub_le x y) hC
    _ ≤ (C + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma continuous_extendNonneg_of_lipschitz {g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ s ≥ 0, ∀ t ≥ 0, |g t - g s| ≤ C * |t - s|) :
    Continuous (extendNonneg g) :=
  continuous_clamp_zero_of_lipschitz hC hg

private lemma continuousOn_Ici_of_lipschitz {g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ s ≥ 0, ∀ t ≥ 0, |g t - g s| ≤ C * |t - s|) :
    ContinuousOn g (Ici 0) :=
  (continuous_extendNonneg_of_lipschitz hC hg).continuousOn.congr fun _ hu ↦
    (extendNonneg_of_nonneg g hu).symm

/-- Canonical nonatomic Lebesgue–Stieltjes Borel measure on `ℝ` associated with a nondecreasing
`1`-Lipschitz function `g : ℝ → ℝ` on `[0, ∞)` (clamped to `g 0` on `(-∞, 0]`). -/
noncomputable def nonnegStieltjesMeasure (g : ℝ → ℝ) (hg_mono : MonotoneOn g (Ici 0))
    (hg_lip : ∀ s ≥ 0, ∀ t ≥ 0, |g t - g s| ≤ |t - s|) : Measure ℝ :=
  (stieltjesOfMonotoneContinuous (fun u ↦ g (max 0 u)) (monotone_clamp_zero hg_mono)
    (continuous_clamp_zero_of_lipschitz zero_le_one
      (by simpa only [one_mul] using hg_lip))).measure

/-- `nonnegStieltjesMeasure` is a locally finite Borel measure on `ℝ`. -/
instance instIsLocallyFiniteMeasureNonnegStieltjesMeasure (g : ℝ → ℝ)
    (hg_mono : MonotoneOn g (Ici 0)) (hg_lip : ∀ s ≥ 0, ∀ t ≥ 0, |g t - g s| ≤ |t - s|) :
    IsLocallyFiniteMeasure (nonnegStieltjesMeasure g hg_mono hg_lip) := by
  unfold nonnegStieltjesMeasure
  infer_instance

/-- Identification of `nonnegStieltjesMeasure` with the Borel measure of
`stieltjesOfMonotoneContinuous (fun u ↦ g (max 0 u))`. -/
theorem nonnegStieltjesMeasure_eq_measure (g : ℝ → ℝ) (hg_mono : MonotoneOn g (Ici 0))
    (hg_lip : ∀ s ≥ 0, ∀ t ≥ 0, |g t - g s| ≤ |t - s|)
    (hmono : Monotone (fun u : ℝ ↦ g (max 0 u)))
    (hcont : Continuous (fun u : ℝ ↦ g (max 0 u))) :
    nonnegStieltjesMeasure g hg_mono hg_lip =
      (stieltjesOfMonotoneContinuous (fun u ↦ g (max 0 u)) hmono hcont).measure := by
  unfold nonnegStieltjesMeasure
  rfl

/-- Measure of a half-open interval `(a, b] ⊆ [0, ∞)` under `nonnegStieltjesMeasure`. -/
theorem nonnegStieltjesMeasure_Ioc {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Ici 0))
    (hg_lip : ∀ s ≥ 0, ∀ t ≥ 0, |g t - g s| ≤ |t - s|) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    nonnegStieltjesMeasure g hg_mono hg_lip (Ioc a b) = ENNReal.ofReal (g b - g a) := by
  rw [nonnegStieltjesMeasure_eq_measure g hg_mono hg_lip (monotone_clamp_zero hg_mono)
    (continuous_clamp_zero_of_lipschitz zero_le_one (by simpa only [one_mul] using hg_lip)),
    StieltjesFunction.measure_Ioc, stieltjesOfMonotoneContinuous_apply,
    stieltjesOfMonotoneContinuous_apply, max_eq_right (ha.trans hab), max_eq_right ha]

-- Appendix B, `\label{Lemma: fLLN}` (`TendstoUniformlyOn` form).
/-- **Functional SLLN scaling lemma (`TendstoUniformlyOn` form)**: if `f : ℝ → ℝ` is nondecreasing
and nonnegative on `[0, ∞)` and `f n / n → a` as `n → ∞`, then for every `m : ℕ`,
`t ↦ f (n * t) / n` converges uniformly on `[0, m]` to `t ↦ a * t`. -/
theorem tendstoUniformlyOn_scaled_monotone {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Ici 0))
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t) {a : ℝ} (ha : 0 ≤ a)
    (hlim : Tendsto (fun n : ℕ ↦ f n / n) atTop (𝓝 a)) (m : ℕ) :
    TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) ↦ f ((n : ℝ) * t) / (n : ℝ)) (fun t ↦ a * t)
      atTop (Icc 0 (m : ℝ)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hlim (ε / (2 * ((m : ℝ) + 1))) (by positivity)
  let M : ℝ := f (K₀ + 1 : ℕ) + a * ((K₀ : ℝ) + 1) + 1
  have hM_pos : 0 < M := by
    have hfK : 0 ≤ f (K₀ + 1 : ℕ) := hf_nonneg _ (Nat.cast_nonneg _)
    positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (M / ε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * a / ε)
  filter_upwards [eventually_ge_atTop (max (max N₁ N₂) 1)] with n hn t ht
  have hn1 : 1 ≤ n := (le_max_right _ 1).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnN₁ : M / ε < (n : ℝ) := hN₁.trans_le (Nat.cast_le.mpr
    ((le_max_left N₁ N₂).trans ((le_max_left _ 1).trans hn)))
  have hnN₂ : 2 * a / ε < (n : ℝ) := hN₂.trans_le (Nat.cast_le.mpr
    ((le_max_right N₁ N₂).trans ((le_max_left _ 1).trans hn)))
  have hsmall_M : M / (n : ℝ) < ε := (div_lt_iff₀ hn_pos).mpr
    ((div_lt_iff₀ hε).mp hnN₁ |>.trans_eq (mul_comm _ _))
  have hsmall_a : a / (n : ℝ) < ε / 2 := by
    have h1 : 2 * a < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hnN₂
    rw [div_lt_div_iff₀ hn_pos zero_lt_two]
    linarith
  have hnt_nonneg : 0 ≤ (n : ℝ) * t := mul_nonneg hn_pos.le ht.1
  let k := ⌊(n : ℝ) * t⌋₊
  rw [Real.dist_eq, abs_sub_comm]
  by_cases hk : k < K₀ + 1
  · have hnt_le : (n : ℝ) * t ≤ (K₀ : ℝ) + 1 := by
      have hlt : (n : ℝ) * t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hk_le : (k : ℝ) ≤ (K₀ : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp hk)
      linarith
    have hf_le : f ((n : ℝ) * t) ≤ f (K₀ + 1 : ℕ) := by
      refine hf_mono hnt_nonneg (Nat.cast_nonneg _) ?_
      simpa [Nat.cast_add, Nat.cast_one] using hnt_le
    have hf_nn : 0 ≤ f ((n : ℝ) * t) := hf_nonneg _ hnt_nonneg
    have ht_le : t ≤ ((K₀ : ℝ) + 1) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr
      (by linarith [mul_comm (n : ℝ) t])
    have hat_le : a * t ≤ a * ((K₀ : ℝ) + 1) / (n : ℝ) := by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left ht_le ha
    have hfdiv_le : f ((n : ℝ) * t) / (n : ℝ) ≤ f (K₀ + 1 : ℕ) / (n : ℝ) :=
      div_le_div_of_nonneg_right hf_le hn_pos.le
    have hsum_lt : (f (K₀ + 1 : ℕ) + a * ((K₀ : ℝ) + 1)) / (n : ℝ) < ε := by
      refine lt_of_lt_of_le ?_ hsmall_M.le
      exact div_lt_div_of_pos_right (by dsimp [M]; linarith) hn_pos
    rw [abs_lt]
    constructor <;> linarith [div_nonneg hf_nn hn_pos.le, mul_nonneg ha ht.1, add_div
      (f (K₀ + 1 : ℕ)) (a * ((K₀ : ℝ) + 1)) (n : ℝ)]
  · push Not at hk
    have hk_K₀ : K₀ ≤ k := by omega
    have hk1_K₀ : K₀ ≤ k + 1 := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_le_nt : (k : ℝ) ≤ (n : ℝ) * t := Nat.floor_le hnt_nonneg
    have hnt_le_k1 : (n : ℝ) * t ≤ ((k + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one ((n : ℝ) * t)).le
    have hkn_le_m : (k : ℝ) / (n : ℝ) ≤ (m : ℝ) := (div_le_iff₀ hn_pos).mpr
      (hk_le_nt.trans (by nlinarith [ht.2]))
    have hk1n_le_m1 : ((k + 1 : ℕ) : ℝ) / (n : ℝ) ≤ (m : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, add_div]
      have h1n : (1 : ℝ) / (n : ℝ) ≤ 1 := div_le_one_of_le₀
        (by exact_mod_cast hn1 : (1 : ℝ) ≤ (n : ℝ)) hn_pos.le
      linarith
    have hfk_le : f k ≤ f ((n : ℝ) * t) := hf_mono (Nat.cast_nonneg k) hnt_nonneg hk_le_nt
    have hf_le_k1 : f ((n : ℝ) * t) ≤ f (k + 1 : ℕ) :=
      hf_mono hnt_nonneg (Nat.cast_nonneg _) hnt_le_k1
    have hd_k := hK₀ k hk_K₀
    have hd_k1 := hK₀ (k + 1) hk1_K₀
    rw [Real.dist_eq] at hd_k hd_k1
    have hup : f ((n : ℝ) * t) / (n : ℝ) - a * t < ε := by
      have ht_lo : (k : ℝ) / (n : ℝ) ≤ t := (div_le_iff₀ hn_pos).mpr
        (by linarith [mul_comm (n : ℝ) t])
      have h1 : f ((n : ℝ) * t) / (n : ℝ) =
          (((k + 1 : ℕ) : ℝ) / (n : ℝ)) * (f (k + 1 : ℕ) / ((k + 1 : ℕ) : ℝ)) -
            (f (k + 1 : ℕ) - f ((n : ℝ) * t)) / (n : ℝ) := by
        field_simp [hn_pos.ne', hk1_pos.ne']
        ring
      have h2 : f ((n : ℝ) * t) / (n : ℝ) - a * t ≤
          (((k + 1 : ℕ) : ℝ) / (n : ℝ)) * (f (k + 1 : ℕ) / ((k + 1 : ℕ) : ℝ) - a) +
            a / (n : ℝ) := by
        have hnonneg_rem : 0 ≤ (f (k + 1 : ℕ) - f ((n : ℝ) * t)) / (n : ℝ) :=
          div_nonneg (sub_nonneg.mpr hf_le_k1) hn_pos.le
        have hat : a * (((k : ℝ) / (n : ℝ))) ≤ a * t := mul_le_mul_of_nonneg_left ht_lo ha
        have hstep : (((k + 1 : ℕ) : ℝ) / (n : ℝ)) * a - a * ((k : ℝ) / (n : ℝ)) =
            a / (n : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one]
          ring
        linarith
      have h3 : (((k + 1 : ℕ) : ℝ) / (n : ℝ)) * |f (k + 1 : ℕ) / ((k + 1 : ℕ) : ℝ) - a| <
          ε / 2 := by
        calc (((k + 1 : ℕ) : ℝ) / (n : ℝ)) * |f (k + 1 : ℕ) / ((k + 1 : ℕ) : ℝ) - a|
            ≤ ((m : ℝ) + 1) * |f (k + 1 : ℕ) / ((k + 1 : ℕ) : ℝ) - a| :=
              mul_le_mul_of_nonneg_right hk1n_le_m1 (abs_nonneg _)
          _ < ((m : ℝ) + 1) * (ε / (2 * ((m : ℝ) + 1))) :=
              mul_lt_mul_of_pos_left hd_k1 hm1_pos
          _ = ε / 2 := by field_simp [hm1_pos.ne']
      linarith [le_abs_self (f (k + 1 : ℕ) / ((k + 1 : ℕ) : ℝ) - a),
        mul_le_mul_of_nonneg_left (le_abs_self (f (k + 1 : ℕ) / ((k + 1 : ℕ) : ℝ) - a))
          (div_nonneg (Nat.cast_nonneg (k + 1)) hn_pos.le)]
    have hlo : -ε < f ((n : ℝ) * t) / (n : ℝ) - a * t := by
      have ht_hi : t ≤ ((k + 1 : ℕ) : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr
        (by linarith [mul_comm (n : ℝ) t])
      have h1 : f (k : ℕ) / (n : ℝ) = ((k : ℝ) / (n : ℝ)) * (f k / (k : ℝ)) := by
        field_simp [hn_pos.ne', hk_pos.ne']
      have h2 : ((k : ℝ) / (n : ℝ)) * (f k / (k : ℝ) - a) - a / (n : ℝ) ≤
          f ((n : ℝ) * t) / (n : ℝ) - a * t := by
        have hfk_div : f k / (n : ℝ) ≤ f ((n : ℝ) * t) / (n : ℝ) :=
          div_le_div_of_nonneg_right hfk_le hn_pos.le
        have hat : a * t ≤ a * (((k + 1 : ℕ) : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left ht_hi ha
        have hstep : a * (((k + 1 : ℕ) : ℝ) / (n : ℝ)) - ((k : ℝ) / (n : ℝ)) * a =
            a / (n : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one]
          ring
        linarith
      have h3 : ((k : ℝ) / (n : ℝ)) * |f k / (k : ℝ) - a| < ε / 2 := by
        calc ((k : ℝ) / (n : ℝ)) * |f k / (k : ℝ) - a|
            ≤ ((m : ℝ) + 1) * |f k / (k : ℝ) - a| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < ((m : ℝ) + 1) * (ε / (2 * ((m : ℝ) + 1))) :=
              mul_lt_mul_of_pos_left hd_k hm1_pos
          _ = ε / 2 := by field_simp [hm1_pos.ne']
      linarith [neg_abs_le (f k / (k : ℝ) - a),
        mul_le_mul_of_nonneg_left (neg_abs_le (f k / (k : ℝ) - a))
          (div_nonneg (Nat.cast_nonneg k) hn_pos.le)]
    exact abs_lt.mpr ⟨hlo, hup⟩

/-- Generalization connecting `TendstoUniformlyOn` on a nonempty compact interval `Icc 0 T` with
`sSup` convergence to `0` for bounded-above differences. -/
theorem tendsto_sSup_abs_sub_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {F : ι → ℝ → ℝ} {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hbdd : ∀ᶠ i in l, BddAbove ((fun t ↦ |F i t - g t|) '' Icc 0 T))
    (hunif : TendstoUniformlyOn F g l (Icc 0 T)) :
    Tendsto (fun i ↦ sSup ((fun t ↦ |F i t - g t|) '' Icc 0 T)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hbdd, Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε)]
    with i hbi hi
  have himg_ne : ((fun t ↦ |F i t - g t|) '' Icc 0 T).Nonempty := ⟨_, ⟨0, ⟨le_rfl, hT⟩, rfl⟩⟩
  have h0_le : 0 ≤ sSup ((fun t ↦ |F i t - g t|) '' Icc 0 T) :=
    (abs_nonneg (F i 0 - g 0)).trans (le_csSup hbi ⟨0, ⟨le_rfl, hT⟩, rfl⟩)
  have hle_half : sSup ((fun t ↦ |F i t - g t|) '' Icc 0 T) ≤ ε / 2 := by
    refine csSup_le himg_ne ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht' := hi t ht
    rw [Real.dist_eq, abs_sub_comm] at ht'
    exact ht'.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0_le]
  linarith

-- Appendix B, `\label{Lemma: fLLN}` (`sSup` form).
/-- **Functional SLLN scaling lemma (`sSup` form)**:
`sup_{t ∈ [0, m]} |f (n t) / n - a t| → 0` as `n → ∞` for every `m : ℕ`. -/
theorem tendsto_sSup_scaled_monotone {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Ici 0))
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t) {a : ℝ} (ha : 0 ≤ a)
    (hlim : Tendsto (fun n : ℕ ↦ f n / n) atTop (𝓝 a)) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ sSup ((fun t : ℝ ↦ |f ((n : ℝ) * t) / (n : ℝ) - a * t|) ''
      Icc 0 (m : ℝ))) atTop (𝓝 0) := by
  refine tendsto_sSup_abs_sub_of_tendstoUniformlyOn (Nat.cast_nonneg m) ?_
    (tendstoUniformlyOn_scaled_monotone hf_mono hf_nonneg ha hlim m)
  refine Eventually.of_forall fun n ↦ ⟨|f ((n : ℝ) * (m : ℝ)) / (n : ℝ)| + a * (m : ℝ), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hnt_nn : 0 ≤ (n : ℝ) * t := mul_nonneg (Nat.cast_nonneg n) ht.1
  have hnm_nn : 0 ≤ (n : ℝ) * (m : ℝ) := mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m)
  have hf_le : f ((n : ℝ) * t) / (n : ℝ) ≤ f ((n : ℝ) * (m : ℝ)) / (n : ℝ) :=
    div_le_div_of_nonneg_right
      (hf_mono hnt_nn hnm_nn (mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg n)))
      (Nat.cast_nonneg n)
  have hf_nn : 0 ≤ f ((n : ℝ) * t) / (n : ℝ) :=
    div_nonneg (hf_nonneg _ hnt_nn) (Nat.cast_nonneg n)
  have hat_le : a * t ≤ a * (m : ℝ) := mul_le_mul_of_nonneg_left ht.2 ha
  have hat_nn : 0 ≤ a * t := mul_nonneg ha ht.1
  calc |f ((n : ℝ) * t) / (n : ℝ) - a * t|
      ≤ |f ((n : ℝ) * t) / (n : ℝ)| + |a * t| := abs_sub _ _
    _ = f ((n : ℝ) * t) / (n : ℝ) + a * t := by rw [abs_of_nonneg hf_nn, abs_of_nonneg hat_nn]
    _ ≤ |f ((n : ℝ) * (m : ℝ)) / (n : ℝ)| + a * (m : ℝ) :=
        add_le_add (hf_le.trans (le_abs_self _)) hat_le

-- Appendix B, `\label{Lemma: uoc convergence of sequences}`(a).
/-- **Uniform convergence of compositions**: if `f_n → f` and `g_n → g` uniformly on `[0, m]` with
`1`-Lipschitz functions on `[0, ∞)` and nondecreasing `g, g_n ≥ 0` satisfying `g 0 = 0`,
`g_n n 0 = 0`, then `f_n ∘ g_n → f ∘ g` uniformly on `[0, m]`. -/
theorem uoc_convergence_comp (m : ℕ) {f_n g_n : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf_n_lip : ∀ n, ∀ s ≥ 0, ∀ t ≥ 0, |f_n n t - f_n n s| ≤ |t - s|)
    (hg_n_nonneg : ∀ n, ∀ t ≥ 0, 0 ≤ g_n n t)
    (hg_lip : ∀ s ≥ 0, ∀ t ≥ 0, |g t - g s| ≤ |t - s|)
    (hg_mono : MonotoneOn g (Ici 0)) (hg0 : g 0 = 0)
    (hf_unif : TendstoUniformlyOn f_n f atTop (Icc 0 (m : ℝ)))
    (hg_unif : TendstoUniformlyOn g_n g atTop (Icc 0 (m : ℝ))) :
    TendstoUniformlyOn (fun n t ↦ f_n n (g_n n t)) (fun t ↦ f (g t)) atTop (Icc 0 (m : ℝ)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf_unif (ε / 2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp hg_unif (ε / 2) (half_pos hε)] with n hfn hgn t ht
  have hgt_nn : 0 ≤ g t := hg0 ▸ hg_mono le_rfl ht.1 ht.1
  have hgt_le : g t ≤ (m : ℝ) := by
    have hlip := hg_lip 0 le_rfl t ht.1
    rw [hg0, sub_zero, sub_zero, abs_of_nonneg hgt_nn, abs_of_nonneg ht.1] at hlip
    exact hlip.trans ht.2
  have hgt_mem : g t ∈ Icc 0 (m : ℝ) := ⟨hgt_nn, hgt_le⟩
  have h1 : |f_n n (g_n n t) - f_n n (g t)| ≤ |g_n n t - g t| :=
    hf_n_lip n (g t) hgt_nn (g_n n t) (hg_n_nonneg n t ht.1)
  have h2 : |g_n n t - g t| < ε / 2 := by
    have h := hgn t ht
    rwa [Real.dist_eq, abs_sub_comm] at h
  have h3 : |f_n n (g t) - f (g t)| < ε / 2 := by
    have h := hfn (g t) hgt_mem
    rwa [Real.dist_eq, abs_sub_comm] at h
  rw [Real.dist_eq, abs_sub_comm]
  calc |f_n n (g_n n t) - f (g t)|
      ≤ |f_n n (g_n n t) - f_n n (g t)| + |f_n n (g t) - f (g t)| :=
        abs_sub_le (f_n n (g_n n t)) (f_n n (g t)) (f (g t))
    _ < ε / 2 + ε / 2 := add_lt_add (h1.trans_lt h2) h3
    _ = ε := add_halves ε

-- Appendix B, `\label{Lemma: uoc convergence of sequences}`(b).
/-- **Lebesgue–Stieltjes integral convergence**: under uniform convergence on `[0, m]` of
`1`-Lipschitz `f_n → f` and nondecreasing `1`-Lipschitz `g_n → g`,
`∫_{(0, m]} f_n dg_n → ∫_{(0, m]} f dg`. -/
theorem uoc_convergence_stieltjesIntegral (m : ℕ) {f_n g_n : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf_n_lip : ∀ n, ∀ s ≥ 0, ∀ t ≥ 0, |f_n n t - f_n n s| ≤ |t - s|)
    (hf_lip : ∀ s ≥ 0, ∀ t ≥ 0, |f t - f s| ≤ |t - s|)
    (hg_n_mono : ∀ n, MonotoneOn (g_n n) (Ici 0))
    (hg_n_lip : ∀ n, ∀ s ≥ 0, ∀ t ≥ 0, |g_n n t - g_n n s| ≤ |t - s|)
    (hg_mono : MonotoneOn g (Ici 0))
    (hg_lip : ∀ s ≥ 0, ∀ t ≥ 0, |g t - g s| ≤ |t - s|)
    (hf_unif : TendstoUniformlyOn f_n f atTop (Icc 0 (m : ℝ)))
    (hg_unif : TendstoUniformlyOn g_n g atTop (Icc 0 (m : ℝ))) :
    Tendsto (fun n ↦ ∫ t in Ioc 0 (m : ℝ), f_n n t ∂nonnegStieltjesMeasure (g_n n)
      (hg_n_mono n) (hg_n_lip n)) atTop
      (𝓝 (∫ t in Ioc 0 (m : ℝ), f t ∂nonnegStieltjesMeasure g hg_mono hg_lip)) := by
  have hm_mono : Monotone (fun u : ℝ ↦ g (max 0 u)) := monotone_clamp_zero hg_mono
  have hm_cont : Continuous (fun u : ℝ ↦ g (max 0 u)) :=
    continuous_clamp_zero_of_lipschitz zero_le_one (by simpa only [one_mul] using hg_lip)
  have hm_n_mono : ∀ n, Monotone (fun u : ℝ ↦ g_n n (max 0 u)) := fun n ↦
    monotone_clamp_zero (hg_n_mono n)
  have hm_n_cont : ∀ n, Continuous (fun u : ℝ ↦ g_n n (max 0 u)) := fun n ↦
    continuous_clamp_zero_of_lipschitz zero_le_one (by simpa only [one_mul] using hg_n_lip n)
  have hm_pt : ∀ x ∈ Icc (0 : ℝ) (m : ℝ),
      Tendsto (fun n ↦ g_n n (max 0 x)) atTop (𝓝 (g (max 0 x))) := by
    intro x hx
    simpa only [max_eq_right hx.1] using hg_unif.tendsto_at hx
  have hf_cont : ContinuousOn f (Icc 0 (m : ℝ)) :=
    (continuousOn_Ici_of_lipschitz zero_le_one (by simpa only [one_mul] using hf_lip)).mono
      fun _ hx ↦ hx.1
  have hfn_int : ∀ᶠ n in atTop, IntegrableOn (f_n n) (Ioc 0 (m : ℝ))
      (stieltjesOfMonotoneContinuous (fun u ↦ g_n n (max 0 u))
        (hm_n_mono n) (hm_n_cont n)).measure := by
    refine Eventually.of_forall fun n ↦ ?_
    have hc : ContinuousOn (f_n n) (Icc 0 (m : ℝ)) :=
      (continuousOn_Ici_of_lipschitz zero_le_one (by simpa only [one_mul] using hf_n_lip n)).mono
        fun _ hx ↦ hx.1
    exact (hc.integrableOn_Icc (μ := _)).mono_set Ioc_subset_Icc_self
  exact tendsto_setIntegral_stieltjesOfMonotoneContinuous_of_tendstoUniformlyOn
    hm_mono hm_cont hm_n_mono hm_n_cont hm_pt hf_cont hf_unif hfn_int

-- Appendix B, `\label{Lemma: uoc convergence of sequences}`.
/-- **Combined uniform composition and Lebesgue–Stieltjes convergence**: both `sSup` uniform
convergence of `f_n ∘ g_n → f ∘ g` on `[0, m]` and Lebesgue–Stieltjes integral convergence
`∫_0^m f_n dg_n → ∫_0^m f dg`. -/
theorem uoc_convergence_of_sequences (m : ℕ) {f_n g_n : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hg_n_lip : ∀ n, ∀ s ≥ 0, ∀ t ≥ 0, |g_n n t - g_n n s| ≤ |t - s|)
    (hf_n_lip : ∀ n, ∀ s ≥ 0, ∀ t ≥ 0, |f_n n t - f_n n s| ≤ |t - s|)
    (hf_lip : ∀ s ≥ 0, ∀ t ≥ 0, |f t - f s| ≤ |t - s|)
    (hg_lip : ∀ s ≥ 0, ∀ t ≥ 0, |g t - g s| ≤ |t - s|)
    (hg_n_mono : ∀ n, MonotoneOn (g_n n) (Ici 0))
    (hg_mono : MonotoneOn g (Ici 0))
    (hg_n0 : ∀ n, g_n n 0 = 0) (hg0 : g 0 = 0)
    (hf_unif : TendstoUniformlyOn f_n f atTop (Icc 0 (m : ℝ)))
    (hg_unif : TendstoUniformlyOn g_n g atTop (Icc 0 (m : ℝ))) :
    Tendsto (fun n ↦ sSup ((fun t : ℝ ↦ |f_n n (g_n n t) - f (g t)|) '' Icc 0 (m : ℝ)))
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ t in Ioc 0 (m : ℝ), f_n n t ∂nonnegStieltjesMeasure (g_n n)
        (hg_n_mono n) (hg_n_lip n)) atTop
        (𝓝 (∫ t in Ioc 0 (m : ℝ), f t ∂nonnegStieltjesMeasure g hg_mono hg_lip)) := by
  have hg_n_nonneg : ∀ n, ∀ t ≥ 0, 0 ≤ g_n n t := fun n t ht ↦
    hg_n0 n ▸ hg_n_mono n le_rfl ht ht
  have hg_nonneg : ∀ t ≥ 0, 0 ≤ g t := fun t ht ↦ hg0 ▸ hg_mono le_rfl ht ht
  refine ⟨tendsto_sSup_abs_sub_of_tendstoUniformlyOn (Nat.cast_nonneg m) ?_
    (uoc_convergence_comp m hf_n_lip hg_n_nonneg hg_lip hg_mono hg0 hf_unif hg_unif),
    uoc_convergence_stieltjesIntegral m hf_n_lip hf_lip hg_n_mono hg_n_lip hg_mono hg_lip
      hf_unif hg_unif⟩
  refine Eventually.of_forall fun n ↦ ?_
  have hcont_fn : ContinuousOn (fun t ↦ f_n n (g_n n t)) (Icc 0 (m : ℝ)) := by
    have hc1 := continuousOn_Ici_of_lipschitz zero_le_one (by simpa only [one_mul] using hf_n_lip n)
    have hc2 : ContinuousOn (g_n n) (Icc 0 (m : ℝ)) :=
      (continuousOn_Ici_of_lipschitz zero_le_one (by simpa only [one_mul] using hg_n_lip n)).mono
        fun _ hx ↦ hx.1
    exact hc1.comp hc2 fun t ht ↦ hg_n_nonneg n t ht.1
  have hcont_f : ContinuousOn (fun t ↦ f (g t)) (Icc 0 (m : ℝ)) := by
    have hc1 := continuousOn_Ici_of_lipschitz zero_le_one (by simpa only [one_mul] using hf_lip)
    have hc2 : ContinuousOn g (Icc 0 (m : ℝ)) :=
      (continuousOn_Ici_of_lipschitz zero_le_one (by simpa only [one_mul] using hg_lip)).mono
        fun _ hx ↦ hx.1
    exact hc1.comp hc2 fun t ht ↦ hg_nonneg t ht.1
  exact (isCompact_Icc.image_of_continuousOn (continuous_abs.comp_continuousOn
    (hcont_fn.sub hcont_f))).bddAbove

end FunctionalLemmas

/-! ### 4. Fluid Model Equations (`(fluid eq 1)`–`(fluid eq 6)`) and Stability Definition -/

section FluidEquations

/-- Exogenous arrival rate vector `p ∈ ℝ^{𝒦}` of the fluid model: `p_{i0} = p_i` and
`p_{i, j.succ} = 0`. -/
def fluidArrivalVec {L : ℕ} (net : RingNetwork L) (c : NetworkClass L) : ℝ :=
  Fin.cases (net.p c.1) (fun _ ↦ 0) c.2

/-- Unfolding identity for `fluidArrivalVec`. -/
theorem fluidArrivalVec_def {L : ℕ} (net : RingNetwork L) (c : NetworkClass L) :
    fluidArrivalVec net c = Fin.cases (net.p c.1) (fun _ ↦ 0) c.2 := by rfl

/-- Exogenous fluid arrival rate at external queue `(i, 0)` equals `net.p i`. -/
@[simp, grind =]
theorem fluidArrivalVec_zero {L : ℕ} (net : RingNetwork L) (i : Fin L) :
    fluidArrivalVec net (i, 0) = net.p i := by rfl

/-- Exogenous fluid arrival rate at ring cell class `(i, j.succ)` is `0`. -/
@[simp, grind =]
theorem fluidArrivalVec_succ {L : ℕ} (net : RingNetwork L) (i j : Fin L) :
    fluidArrivalVec net (i, j.succ) = 0 := by rfl

/-- Nonnegativity of exogenous fluid arrival rates across all classes. -/
theorem fluidArrivalVec_nonneg {L : ℕ} (net : RingNetwork L) (c : NetworkClass L) :
    0 ≤ fluidArrivalVec net c := by
  rcases c with ⟨i, j⟩
  induction j using Fin.cases with
  | zero => rw [fluidArrivalVec_zero]; exact net.p_nonneg i
  | succ _ => rw [fluidArrivalVec_succ]

/-- Cumulative fluid idle time `Ī_i(t) := t - (C T̄(t))_i` of station `i`. -/
def fluidIdleTime {L : ℕ} (Tbar : ℝ → NetworkClass L → ℝ) (t : ℝ) (i : Fin L) : ℝ :=
  t - (incidenceMatrix L *ᵥ Tbar t) i

/-- Unfolding identity for `fluidIdleTime`. -/
theorem fluidIdleTime_def {L : ℕ} (Tbar : ℝ → NetworkClass L → ℝ) (t : ℝ) (i : Fin L) :
    fluidIdleTime Tbar t i = t - (incidenceMatrix L *ᵥ Tbar t) i := by rfl

/-- Action of `incidenceMatrix L` on a class vector sums all class components at station `i`. -/
@[simp, grind =]
theorem incidenceMatrix_mulVec_apply {L : ℕ} (v : NetworkClass L → ℝ) (i : Fin L) :
    (incidenceMatrix L *ᵥ v) i = ∑ j : Fin (L + 1), v (i, j) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hrow (r : Fin L) :
      (∑ j : Fin (L + 1), incidenceMatrix L i (r, j) * v (r, j)) =
        if r = i then ∑ j : Fin (L + 1), v (i, j) else 0 := by
    by_cases hri : r = i
    · subst hri; simp
    · simp [incidenceMatrix_apply, hri]
  simp_rw [hrow]
  simp

/-- Expansion of `fluidIdleTime` as `t - ∑_j T̄_{ij}(t)`. -/
theorem fluidIdleTime_eq_sub_sum {L : ℕ} (Tbar : ℝ → NetworkClass L → ℝ) (t : ℝ) (i : Fin L) :
    fluidIdleTime Tbar t i = t - ∑ j : Fin (L + 1), Tbar t (i, j) := by
  rw [fluidIdleTime_def, incidenceMatrix_mulVec_apply]

-- `Stability1_9_sec5.tex:155-181`, `\label{fluid eq 1}`–`\label{fluid eq 6}`.
/-- Fluid model equations for a pair of continuous-time fluid trajectories `(Q̄, T̄)` on
`NetworkClass L`. -/
structure IsFluidModelSolution {L : ℕ} [NeZero L] (net : RingNetwork L)
    (Qbar Tbar : ℝ → NetworkClass L → ℝ) : Prop where
  /-- Fluid flow balance `Q̄(t) = Q̄(0) + p t - (I - Pᵀ) T̄(t)` for all `t ≥ 0`. -/
  queue_eq : ∀ t ≥ 0,
    Qbar t = Qbar 0 + t • fluidArrivalVec net - ((1 - (routingMatrix net)ᵀ) *ᵥ Tbar t)
  /-- Nonnegativity `Q̄(t) ≥ 0` for all `t ≥ 0`. -/
  Qbar_nonneg : ∀ t ≥ 0, ∀ c, 0 ≤ Qbar t c
  /-- Each component of `Q̄(·)` is `1`-Lipschitz on `[0, ∞)`. -/
  Qbar_lipschitz : ∀ s ≥ 0, ∀ t ≥ 0, ∀ c, |Qbar t c - Qbar s c| ≤ |t - s|
  /-- Cumulative service `T̄(·)` is nondecreasing on `[0, ∞)`. -/
  Tbar_mono : ∀ s ≥ 0, ∀ t ≥ 0, s ≤ t → ∀ c, Tbar s c ≤ Tbar t c
  /-- Each component of `T̄(·)` is `1`-Lipschitz on `[0, ∞)`. -/
  Tbar_lipschitz : ∀ s ≥ 0, ∀ t ≥ 0, ∀ c, |Tbar t c - Tbar s c| ≤ |t - s|
  /-- Zero initial cumulative service `T̄(0) = 0`. -/
  Tbar_zero : Tbar 0 = 0
  /-- Cumulative idle time `Ī(t) = e t - C T̄(t)` is nondecreasing on `[0, ∞)`. -/
  Ibar_mono : ∀ s ≥ 0, ∀ t ≥ 0, s ≤ t → ∀ i : Fin L,
    fluidIdleTime Tbar s i ≤ fluidIdleTime Tbar t i
  /-- Work conservation `∫_0^∞ Q̄_{i0}(t) dĪ_i(t) = 0` for all `i : Fin L`, expressed without
  Bochner unintegrability defaults via the extended Lebesgue integral on `(0, ∞)`. -/
  work_conserving : ∀ i : Fin L,
    ∀ (hmono : Monotone (fun u : ℝ ↦ fluidIdleTime Tbar (max 0 u) i))
      (hcont : Continuous (fun u : ℝ ↦ fluidIdleTime Tbar (max 0 u) i)),
    ∫⁻ t in Ioi 0, ENNReal.ofReal (Qbar t (i, 0))
      ∂(stieltjesOfMonotoneContinuous (fun u ↦ fluidIdleTime Tbar (max 0 u) i)
        hmono hcont).measure = 0
  /-- Zero fluid mass in high-priority ring cell classes `(i, j.succ)`. -/
  Qbar_succ_eq_zero : ∀ t ≥ 0, ∀ i j : Fin L, Qbar t (i, j.succ) = 0

section FluidSolutionAPI

variable {L : ℕ} [NeZero L] {net : RingNetwork L} {Qbar Tbar : ℝ → NetworkClass L → ℝ}

/-- Monotonicity on `ℝ` of the clamped cumulative fluid idle time
`u ↦ fluidIdleTime Tbar (max 0 u) i`. -/
theorem IsFluidModelSolution.monotone_fluidIdleTime_max
    (hsol : IsFluidModelSolution net Qbar Tbar) (i : Fin L) :
    Monotone (fun u : ℝ ↦ fluidIdleTime Tbar (max 0 u) i) :=
  fun a b hab ↦ hsol.Ibar_mono (max 0 a) (le_max_left 0 a) (max 0 b) (le_max_left 0 b)
    (max_le_max le_rfl hab) i

/-- Continuity on `ℝ` of the clamped cumulative fluid idle time
`u ↦ fluidIdleTime Tbar (max 0 u) i`. -/
theorem IsFluidModelSolution.continuous_fluidIdleTime_max
    (hsol : IsFluidModelSolution net Qbar Tbar) (i : Fin L) :
    Continuous (fun u : ℝ ↦ fluidIdleTime Tbar (max 0 u) i) := by
  have hT (j : Fin (L + 1)) : Continuous (fun u : ℝ ↦ Tbar (max 0 u) (i, j)) := by
    have hc : Continuous (extendNonneg fun t ↦ Tbar t (i, j)) :=
      continuous_extendNonneg_of_lipschitz zero_le_one fun s hs t ht ↦ by
        simpa only [one_mul] using hsol.Tbar_lipschitz s hs t ht (i, j)
    exact hc.congr fun u ↦ extendNonneg_def (fun t ↦ Tbar t (i, j)) u
  have heq : (fun u : ℝ ↦ fluidIdleTime Tbar (max 0 u) i) =
      fun u ↦ max 0 u - ∑ j : Fin (L + 1), Tbar (max 0 u) (i, j) :=
    funext fun u ↦ fluidIdleTime_eq_sub_sum Tbar (max 0 u) i
  rw [heq]
  exact (continuous_const.max continuous_id).sub (continuous_sum_finset Finset.univ _
    fun j _ ↦ hT j)

/-- Cumulative fluid idle time vanishes at `t = 0` for any fluid model solution. -/
theorem IsFluidModelSolution.fluidIdleTime_zero
    (hsol : IsFluidModelSolution net Qbar Tbar) (i : Fin L) :
    fluidIdleTime Tbar 0 i = 0 := by
  rw [fluidIdleTime_eq_sub_sum, hsol.Tbar_zero]
  simp

/-- Nonnegativity of cumulative fluid idle time on `[0, ∞)`. -/
theorem IsFluidModelSolution.fluidIdleTime_nonneg
    (hsol : IsFluidModelSolution net Qbar Tbar) {t : ℝ} (ht : 0 ≤ t) (i : Fin L) :
    0 ≤ fluidIdleTime Tbar t i := by
  simpa only [hsol.fluidIdleTime_zero i] using hsol.Ibar_mono 0 le_rfl t ht ht i

/-- Finite-horizon Bochner work-conserving identity `∫_{(0, T]} Q̄_{i0}(t) dĪ_i(t) = 0` for every
`T : ℝ`. -/
theorem IsFluidModelSolution.setIntegral_Ioc_eq_zero
    (hsol : IsFluidModelSolution net Qbar Tbar) (T : ℝ) (i : Fin L) :
    ∫ t in Ioc 0 T, Qbar t (i, 0)
      ∂(stieltjesOfMonotoneContinuous (fun u ↦ fluidIdleTime Tbar (max 0 u) i)
        (hsol.monotone_fluidIdleTime_max i) (hsol.continuous_fluidIdleTime_max i)).measure = 0 := by
  let μ := (stieltjesOfMonotoneContinuous (fun u ↦ fluidIdleTime Tbar (max 0 u) i)
    (hsol.monotone_fluidIdleTime_max i) (hsol.continuous_fluidIdleTime_max i)).measure
  have hQcont : ContinuousOn (fun t ↦ Qbar t (i, 0)) (Icc 0 T) :=
    (continuousOn_Ici_of_lipschitz zero_le_one fun s hs t ht ↦ by
      simpa only [one_mul] using hsol.Qbar_lipschitz s hs t ht (i, 0)).mono Icc_subset_Ici_self
  have hInt : IntegrableOn (fun t ↦ Qbar t (i, 0)) (Ioc 0 T) μ :=
    (hQcont.integrableOn_Icc (μ := μ)).mono_set Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[μ.restrict (Ioc 0 T)] fun t ↦ Qbar t (i, 0) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hsol.Qbar_nonneg t ht.1.le (i, 0)
  have hlint : ∫⁻ t in Ioc 0 T, ENNReal.ofReal (Qbar t (i, 0)) ∂μ = 0 :=
    le_antisymm ((lintegral_mono_set Ioc_subset_Ioi_self).trans_eq
      (hsol.work_conserving i (hsol.monotone_fluidIdleTime_max i)
        (hsol.continuous_fluidIdleTime_max i))) zero_le
  have hof : ENNReal.ofReal (∫ t in Ioc 0 T, Qbar t (i, 0) ∂μ) = 0 := by
    rw [ofReal_integral_eq_lintegral_ofReal hInt hnn, hlint]
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp hof) (integral_nonneg_of_ae hnn)

-- `Stability1_9_secB.tex:182-184`: countable exhaustion of `(0, ∞)` by `(0, m]`.
/-- If `q ≥ 0` on `[0, ∞)` is `1`-Lipschitz and `∫_{(0, m]} q dm_fn = 0` for every `m : ℕ`, then
`∫⁻_{(0, ∞)} q dm_fn = 0`. -/
theorem lintegral_Ioi_eq_zero_of_forall_nat_setIntegral_eq_zero {q : ℝ → ℝ}
    (hq_nonneg : ∀ t ≥ 0, 0 ≤ q t) (hq_lip : ∀ s ≥ 0, ∀ t ≥ 0, |q t - q s| ≤ |t - s|)
    {m_fn : ℝ → ℝ} (hmono : Monotone m_fn) (hcont : Continuous m_fn)
    (hm_zero : ∀ m : ℕ, ∫ t in Ioc 0 (m : ℝ), q t
      ∂(stieltjesOfMonotoneContinuous m_fn hmono hcont).measure = 0) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (q t)
      ∂(stieltjesOfMonotoneContinuous m_fn hmono hcont).measure = 0 := by
  let μ := (stieltjesOfMonotoneContinuous m_fn hmono hcont).measure
  have hq_cont_Ici : ContinuousOn q (Ici 0) :=
    continuousOn_Ici_of_lipschitz zero_le_one (by simpa only [one_mul] using hq_lip)
  have hmeas_q : Measurable (fun t : ℝ ↦ ENNReal.ofReal (extendNonneg q t)) :=
    ENNReal.measurable_ofReal.comp
      (continuous_extendNonneg_of_lipschitz zero_le_one
        (by simpa only [one_mul] using hq_lip)).measurable
  have hcongr : ∫⁻ t in Ioi 0, ENNReal.ofReal (q t) ∂μ =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (extendNonneg q t) ∂μ :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [extendNonneg_of_nonneg q (mem_Ioi.mp ht).le]
  rw [hcongr, lintegral_eq_zero_iff hmeas_q]
  change ∀ᵐ t ∂μ.restrict (Ioi 0), ENNReal.ofReal (extendNonneg q t) = 0
  let S : Set ℝ := {t : ℝ | ¬ ENNReal.ofReal (extendNonneg q t) = 0}
  have hS : MeasurableSet S := (measurableSet_eq_fun hmeas_q measurable_const).compl
  have hsub : S ∩ Ioi 0 = ⋃ m : ℕ, S ∩ Ioc 0 (m : ℝ) := by
    ext t
    simp only [S, mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_iUnion, mem_Ioc]
    refine ⟨fun ⟨hne, ht⟩ ↦ ?_, fun ⟨m, hne, ht, _⟩ ↦ ⟨hne, ht⟩⟩
    obtain ⟨m, hm⟩ := exists_nat_ge t
    exact ⟨m, hne, ht, hm⟩
  rw [ae_iff]
  change (μ.restrict (Ioi 0)) S = 0
  rw [Measure.restrict_apply hS, hsub]
  refine measure_iUnion_null fun m ↦ ?_
  have hInt : IntegrableOn q (Ioc 0 (m : ℝ)) μ :=
    ((hq_cont_Ici.mono Icc_subset_Ici_self).integrableOn_Icc (μ := μ)).mono_set Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[μ.restrict (Ioc 0 (m : ℝ))] q :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hq_nonneg t ht.1.le
  have hlint0 : ∫⁻ t in Ioc 0 (m : ℝ), ENNReal.ofReal (extendNonneg q t) ∂μ = 0 := by
    have hc : ∫⁻ t in Ioc 0 (m : ℝ), ENNReal.ofReal (extendNonneg q t) ∂μ =
        ∫⁻ t in Ioc 0 (m : ℝ), ENNReal.ofReal (q t) ∂μ :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [extendNonneg_of_nonneg q ht.1.le]
    rw [hc, ← ofReal_integral_eq_lintegral_ofReal hInt hnn, hm_zero m, ENNReal.ofReal_zero]
  have hae0 : ∀ᵐ t ∂μ.restrict (Ioc 0 (m : ℝ)), ENNReal.ofReal (extendNonneg q t) = 0 :=
    (lintegral_eq_zero_iff hmeas_q).mp hlint0
  rw [ae_iff] at hae0
  change (μ.restrict (Ioc 0 (m : ℝ))) S = 0 at hae0
  rwa [Measure.restrict_apply hS] at hae0

/-- Coordinatewise fluid flow equation at an external arrival queue `(i, 0)`:
`Q̄_{i0}(t) = Q̄_{i0}(0) + p_i t - T̄_{i0}(t)`. -/
theorem IsFluidModelSolution.Qbar_zero_eq
    (hsol : IsFluidModelSolution net Qbar Tbar) {t : ℝ} (ht : 0 ≤ t) (i : Fin L) :
    Qbar t (i, 0) = Qbar 0 (i, 0) + net.p i * t - Tbar t (i, 0) := by
  have h := congrFun (hsol.queue_eq t ht) (i, 0)
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fluidArrivalVec_zero,
    Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply,
    routingMatrix_apply_zero, sub_zero, ite_mul, one_mul, zero_mul] at h
  rw [h, Finset.sum_ite_eq, ite_eq_left_iff.mpr fun hc ↦ absurd (Finset.mem_univ _) hc]
  ring

-- `Stability1_9_sec5.tex:185-186`: instantaneous on-ring routing equation.
/-- Instantaneous on-ring routing equation for cumulative fluid service:
`T̄_{k+1, j.succ}(t) = 1_{k = j} T̄_{j, 0}(t) + (1 - q_{kj}) T̄_{k, j.succ}(t)`. -/
theorem IsFluidModelSolution.Tbar_add_one_succ_eq
    (hsol : IsFluidModelSolution net Qbar Tbar) {t : ℝ} (ht : 0 ≤ t) (k j : Fin L) :
    Tbar t (k + 1, j.succ) =
      (if k = j then Tbar t (j, 0) else 0) + (1 - net.q k j) * Tbar t (k, j.succ) := by
  have h := congrFun (hsol.queue_eq t ht) (k + 1, j.succ)
  rw [hsol.Qbar_succ_eq_zero t ht (k + 1) j, Pi.sub_apply, Pi.add_apply,
    hsol.Qbar_succ_eq_zero 0 le_rfl (k + 1) j, Pi.smul_apply, smul_eq_mul, fluidArrivalVec_succ,
    mul_zero, add_zero, zero_sub] at h
  have hmul : ((1 - (routingMatrix net)ᵀ) *ᵥ Tbar t) (k + 1, j.succ) = 0 := neg_eq_zero.mp h.symm
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, sub_eq_zero] at hmul
  rw [hmul, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hrow (r : Fin L) :
      (∑ col : Fin (L + 1), (routingMatrix net)ᵀ (k + 1, j.succ) (r, col) * Tbar t (r, col)) =
        if r = k then (if k = j then Tbar t (k, 0) else 0) + (1 - net.q k j) * Tbar t (k, j.succ)
        else 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Matrix.transpose_apply, routingMatrix_zero_apply, routingMatrix_succ_apply,
      Prod.mk.injEq, Fin.succ_inj]
    by_cases hrk : r = k
    · subst hrk
      simp only [true_and, ite_mul, one_mul, zero_mul]
      congr 1
      · by_cases hrj : r = j
        · subst hrj; simp
        · have hjr : j ≠ r := Ne.symm hrj
          simp [hrj, hjr]
      · rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun hc ↦ absurd (Finset.mem_univ j) hc]
    · have hne : k + 1 ≠ r + 1 := fun heq ↦ hrk (add_right_cancel heq).symm
      simp [hrk, hne]
  simp_rw [hrow]
  rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hc ↦ absurd (Finset.mem_univ k) hc]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj]

end FluidSolutionAPI

-- `Stability1_9_sec5.tex:228-233`, `\label{Def: fluid model stability}`.
/-- **Stability of the fluid model**: there exists `δ > 0` depending only on the network parameters
`net` (`p` and `P`) such that every fluid model solution `(Q̄, T̄)` with `‖Q̄(0)‖ = 1` satisfies
`Q̄(t) = 0` for all `t ≥ δ`. -/
def IsFluidStable {L : ℕ} [NeZero L] (net : RingNetwork L) : Prop :=
  ∃ δ > 0, ∀ Qbar Tbar : ℝ → NetworkClass L → ℝ,
    IsFluidModelSolution net Qbar Tbar → classL1Norm (Qbar 0) = 1 → ∀ t ≥ δ, Qbar t = 0

/-- Unfolding identity for `IsFluidStable`. -/
theorem isFluidStable_def {L : ℕ} [NeZero L] (net : RingNetwork L) :
    IsFluidStable net =
      (∃ δ > 0, ∀ Qbar Tbar : ℝ → NetworkClass L → ℝ,
        IsFluidModelSolution net Qbar Tbar → classL1Norm (Qbar 0) = 1 → ∀ t ≥ δ, Qbar t = 0) := by
  rfl

/-- Logical equivalence unfolding `IsFluidStable`. -/
@[simp, grind =]
theorem isFluidStable_iff {L : ℕ} [NeZero L] (net : RingNetwork L) :
    IsFluidStable net ↔
      ∃ δ > 0, ∀ Qbar Tbar : ℝ → NetworkClass L → ℝ,
        IsFluidModelSolution net Qbar Tbar → classL1Norm (Qbar 0) = 1 → ∀ t ≥ δ, Qbar t = 0 :=
  Iff.rfl

end FluidEquations

end Papers.arxiv_2206_07006
