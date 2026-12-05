module

/- Source paper attribution (adapted work):
   Adapted from: Mumtaz Hussain, Bixuan Li, and Nikita Shulga, "A Hausdorff dimension analysis
   of sets with the product of consecutive vs single partial quotients in continued fractions",
   arXiv:2208.09091 (v1), https://arxiv.org/abs/2208.09091. Copyright (c) 2022 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization; no endorsement by the authors is implied.
-/

public import PaperLib.Algebra.GeneralisedGaussKuzmin.GaussMap
public import PaperLib.Dynamics.ConformalIFS.HausdorffDim

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Periodic-Point Topological Pressure and the Bowen–Ruelle Theorem

Formalization of `arXiv:2208.09091v1`, Section 2.3 (Theorem 2.8, `\label{Bowen-Ruelle Theorem}`
and Properties (i)–(ii)), bridging periodic-point Birkhoff pressure on finite-branch conformal
expanding repellers (`IsConformalExpandingRepeller`) to the conformal IFS thermodynamic
formalism of `PaperLib.Dynamics.ConformalIFS.HausdorffDim`:

1. **Conformal expanding repellers, separation, and periodic coding points**:
   `IsConformalExpandingRepeller`, `IsConformalExpandingRepeller.pairwise_disjoint_image_X`,
   `IsConformalExpandingRepeller.injective_codingMap`, `cifsPeriodicPoint`,
   `IsConformalExpandingRepeller.iterate_f_wordMap`,
   `IsConformalExpandingRepeller.isPeriodicPt_periodicPoint`,
   `IsConformalExpandingRepeller.periodicPointEquiv`, and the periodic-point
   chain-rule identities `prod_norm_fderiv_periodicPoint_eq_inv` and
   `norm_fderiv_iterate_periodicPoint`.
2. **Periodic-point topological pressure and exact geometric bridge**:
   `periodicPressureSum`,
   `IsConformalExpandingRepeller.periodicPressureSum_eq_tsum_periodicPoints`,
   `periodicPressure`,
   `periodicPressure_zero_eq_log_card` ($\mathsf{P}(f, 0) = \log |\mathcal{I}|$),
   and `IsConformalExpandingRepeller.periodicPressure_neg_mul_log_eq_cifsPressure`
   ($\mathsf{P}(f, -t \log \|D f\|) = P_{\mathrm{CIFS}}(t)$).
3. **Bowen–Ruelle theorem (Properties (i)–(ii)) and concrete Gauss two-branch witness**:
   `IsConformalExpandingRepeller.antitone_periodicPressure_norm_fderiv`,
   `IsConformalExpandingRepeller.strictAnti_periodicPressure_norm_fderiv`,
   `IsConformalExpandingRepeller.dimH_limitSet_le_finrank`,
   `IsConformalExpandingRepeller.existsUnique_periodicPressure_eq_zero`,
   `IsConformalExpandingRepeller.existsUnique_periodicPressure_eq_zero_mem_Icc`,
   `IsConformalExpandingRepeller.periodicPressure_dimH_eq_zero`,
   and the concrete two-branch continued-fraction repeller
   `isConformalExpandingRepeller_gaussTwoBranch`.

## Main declarations

- `IsConformalExpandingRepeller`, `isConformalExpandingRepeller_iff`,
  `IsConformalExpandingRepeller.pairwise_disjoint_image_X`,
  `IsConformalExpandingRepeller.injective_codingMap`
- `cifsPeriodicPoint`, `cifsPeriodicPoint_def`,
  `cifsPeriodicPoint_mem_X`, `cifsPeriodicPoint_mem_V`,
  `wordMap_cifsPeriodicPoint`
- `IsConformalExpandingRepeller.iterate_f_wordMap`,
  `IsConformalExpandingRepeller.isPeriodicPt_periodicPoint`,
  `IsConformalExpandingRepeller.periodicPointEquiv`,
  `IsConformalExpandingRepeller.coe_periodicPointEquiv_apply`,
  `IsConformalExpandingRepeller.prod_norm_fderiv_periodicPoint_eq_inv`,
  `IsConformalExpandingRepeller.norm_fderiv_iterate_periodicPoint`
- `periodicPressureSum`, `periodicPressureSum_def`,
  `periodicPressureSum_zero`,
  `IsConformalExpandingRepeller.periodicPressureSum_eq_tsum_periodicPoints`,
  `periodicPressure`, `periodicPressure_def`,
  `periodicPressure_zero_eq_log_card`,
  `IsConformalExpandingRepeller.periodicPressure_neg_mul_log_eq_cifsPressure`,
  `IsConformalExpandingRepeller.antitone_periodicPressure_norm_fderiv`,
  `IsConformalExpandingRepeller.strictAnti_periodicPressure_norm_fderiv`,
  `IsConformalExpandingRepeller.dimH_limitSet_le_finrank`,
  `IsConformalExpandingRepeller.existsUnique_periodicPressure_eq_zero`,
  `IsConformalExpandingRepeller.existsUnique_periodicPressure_eq_zero_mem_Icc`,
  `IsConformalExpandingRepeller.periodicPressure_dimH_eq_zero`
- `gaussTwoBranchDigit`, `gaussTwoBranchS`, `gaussTwoBranch_cifs`,
  `isConformalExpandingRepeller_gaussTwoBranch`,
  `zero_lt_dimH_gaussTwoBranch_lt_one`

## Source correspondence

- `arXiv:2208.09091v1`, Section 2.3:
  - Definition 2.7 (`IsConformalExpandingRepeller`) and periodic-point pressure
    (`periodicPressure`, `IsConformalExpandingRepeller.periodicPressureSum_eq_tsum_periodicPoints`).
  - Property (i) ($\mathsf{P}(0) = \log k$): `periodicPressure_zero_eq_log_card`.
  - Property (ii) (decreasing monotonicity of $t \mapsto \mathsf{P}(-t \log \|D f\|)$):
    `IsConformalExpandingRepeller.antitone_periodicPressure_norm_fderiv`,
    `IsConformalExpandingRepeller.strictAnti_periodicPressure_norm_fderiv`.
  - Theorem 2.8 (`\label{Bowen-Ruelle Theorem}`):
    `IsConformalExpandingRepeller.periodicPressure_dimH_eq_zero`,
    `IsConformalExpandingRepeller.dimH_limitSet_le_finrank`,
    `IsConformalExpandingRepeller.existsUnique_periodicPressure_eq_zero`,
    `IsConformalExpandingRepeller.existsUnique_periodicPressure_eq_zero_mem_Icc`, and the concrete
    Gauss repeller witness `isConformalExpandingRepeller_gaussTwoBranch`,
    `zero_lt_dimH_gaussTwoBranch_lt_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2208_09091

open Dynamics

section ConformalExpandingRepeller

/-- A finite-branch **conformal expanding repeller** `(f, S, X, V)` on a finite-dimensional real
inner product space `E`: `S : ι → E → E` is a finite conformal IFS on `(X, V)` whose branches
are conformal right inverses of `f` on `V` (`f (S i x) = x`) and `f` is `C¹` on each `S i '' V`.
The repeller invariant set is the limit set `h.cifs.limitSet = ⋃ i, S i '' h.cifs.limitSet`. -/
class IsConformalExpandingRepeller {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (f : E → E) (S : ι → E → E) (X V : Set E) : Prop where
  /-- The inverse-branch system `S` forms a conformal IFS on `(X, V)`. -/
  cifs : IsConformalIFS S X V
  /-- Each branch `S i` is a right inverse of `f` on `V`. -/
  rightInv_on_V : ∀ i : ι, ∀ x ∈ V, f (S i x) = x
  /-- `f` is `C¹` on each open branch image `S i '' V`. -/
  contDiffOn_f : ∀ i : ι, ContDiffOn ℝ 1 f (S i '' V)

/-- Logical equivalence characterizing `IsConformalExpandingRepeller`. -/
@[grind =]
lemma isConformalExpandingRepeller_iff {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (f : E → E) (S : ι → E → E) (X V : Set E) :
    IsConformalExpandingRepeller f S X V ↔
      IsConformalIFS S X V ∧ (∀ i : ι, ∀ x ∈ V, f (S i x) = x) ∧
        (∀ i : ι, ContDiffOn ℝ 1 f (S i '' V)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

private lemma wordMap_mapsTo_V {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {S : ι → E → E} {X V : Set E}
    (h : IsConformalIFS S X V) (w : Word ι) : MapsTo (wordMap S w) V V := by
  induction w with | nil => exact mapsTo_id V | cons i _ ih => exact (h.mapsTo_V i).comp ih

/-- Periodic sequence `k ↦ w[k % w.length]` associated with a nonempty word `w`. -/
def periodicSeq {ι : Type*} (w : Word ι) (hw : w ≠ []) (k : ℕ) : ι :=
  w[k % w.length]'(Nat.mod_lt k (List.length_pos_of_ne_nil hw))

private lemma seqAppendWord_periodicSeq {ι : Type*} (w : Word ι) (hw : w ≠ []) :
    seqAppendWord w (periodicSeq w hw) = periodicSeq w hw := by
  have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
  suffices h : ∀ u : Word ι, ∀ k : ℕ,
      seqAppendWord u (periodicSeq w hw) k =
        if hk : k < u.length then u[k] else periodicSeq w hw (k - u.length) by
    ext k; rw [h w k]
    split_ifs with hk
    · have hmod : k % w.length = k := Nat.mod_eq_of_lt hk
      simp [periodicSeq, hmod]
    · have hkge : w.length ≤ k := not_lt.mp hk
      have hmod : (k - w.length) % w.length = k % w.length := (Nat.mod_eq_sub_mod hkge).symm
      simp [periodicSeq, hmod]
  intro u; induction u with
  | nil => intro k; simp
  | cons a u ih =>
    intro k; cases k with
    | zero => simp
    | succ k' =>
      rw [seqAppendWord_cons, seqPrepend_succ, ih k']
      by_cases hk : k' < u.length
      · have hk1 : k' + 1 < (a :: u).length := by simp; omega
        rw [dite_eq_left hk, dite_eq_left hk1, List.getElem_cons_succ]
      · have hk1 : ¬ (k' + 1 < (a :: u).length) := by simp; omega
        rw [dite_eq_right hk, dite_eq_right hk1, List.length_cons, Nat.succ_sub_succ]

/-- Canonical periodic point `periodicPoint h w hw` in `X` fixed by `wordMap S w` for a
nonempty word `w`. -/
noncomputable def cifsPeriodicPoint {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : ι → E → E} {X V : Set E} (h : IsConformalIFS S X V) (w : Word ι) (hw : w ≠ []) : E :=
  h.codingMap (periodicSeq w hw)

theorem cifsPeriodicPoint_def {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : ι → E → E} {X V : Set E} (h : IsConformalIFS S X V) (w : Word ι) (hw : w ≠ []) :
    cifsPeriodicPoint h w hw = h.codingMap (periodicSeq w hw) := rfl

theorem cifsPeriodicPoint_mem_X {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : ι → E → E} {X V : Set E} (h : IsConformalIFS S X V) (w : Word ι) (hw : w ≠ []) :
    cifsPeriodicPoint h w hw ∈ X := by
  simpa [cifsPeriodicPoint] using h.codingMap_mem_wordMap_image (periodicSeq w hw) 0

theorem cifsPeriodicPoint_mem_V {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : ι → E → E} {X V : Set E} (h : IsConformalIFS S X V) (w : Word ι) (hw : w ≠ []) :
    cifsPeriodicPoint h w hw ∈ V := h.X_subset_V (cifsPeriodicPoint_mem_X h w hw)

theorem wordMap_cifsPeriodicPoint {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : ι → E → E} {X V : Set E} (h : IsConformalIFS S X V) (w : Word ι) (hw : w ≠ []) :
    wordMap S w (cifsPeriodicPoint h w hw) = cifsPeriodicPoint h w hw := by
  dsimp only [cifsPeriodicPoint]
  rw [← h.codingMap_seqAppendWord w (periodicSeq w hw), seqAppendWord_periodicSeq w hw]

theorem IsConformalExpandingRepeller.iterate_f_wordMap {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {f : E → E} {S : ι → E → E} {X V : Set E}
    (h : IsConformalExpandingRepeller f S X V) (w : Word ι) {x : E} (hx : x ∈ V) :
    f^[w.length] (wordMap S w x) = x := by
  induction w with
  | nil => simp
  | cons i u ih =>
    rw [List.length_cons, Function.iterate_succ_apply, wordMap_cons, Function.comp_apply,
      h.rightInv_on_V i _ (wordMap_mapsTo_V h.cifs u hx), ih]

theorem IsConformalExpandingRepeller.isPeriodicPt_periodicPoint {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Fintype ι] {f : E → E} {S : ι → E → E} {X V : Set E}
    (h : IsConformalExpandingRepeller f S X V) (w : Word ι) (hw : w ≠ []) :
    f^[w.length] (cifsPeriodicPoint h.cifs w hw) = cifsPeriodicPoint h.cifs w hw := by
  have hx := h.iterate_f_wordMap w (cifsPeriodicPoint_mem_V h.cifs w hw)
  rwa [wordMap_cifsPeriodicPoint h.cifs w hw] at hx

/-- Strong separation of seed images `S i '' X` for any conformal expanding repeller. -/
theorem IsConformalExpandingRepeller.pairwise_disjoint_image_X
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {f : E → E} {S : ι → E → E} {X V : Set E}
    (h : IsConformalExpandingRepeller f S X V) :
    Pairwise fun i j ↦ Disjoint (S i '' X) (S j '' X) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro _ ⟨x, hxX, rfl⟩ ⟨y, hyX, hyx⟩
  have hSi_cont : ContinuousAt (S i) x :=
    (h.cifs.contDiffOn_V i).continuousOn.continuousAt
      (h.cifs.isOpen_V.mem_nhds (h.cifs.X_subset_V hxX))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hSi_cont.preimage_mem_nhds
    ((h.cifs.isOpen_image_V j).mem_nhds ⟨y, h.cifs.X_subset_V hyX, hyx⟩))
  let r : ℝ := min δ (1 / 2)
  have hr_pos : 0 < r := lt_min hδ_pos (by norm_num)
  have hr_lt : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨c₀, hc₀, hcone⟩ := h.cifs.cone_pos
  have hvol_pos : 0 < (volume (Metric.ball x r ∩ interior X)).toReal :=
    (mul_pos hc₀ (pow_pos hr_pos _)).trans_le (hcone x hxX r ⟨hr_pos, hr_lt⟩)
  have hne : (Metric.ball x r ∩ interior X).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hvol_pos
  obtain ⟨x', hx'_ball, hx'_int⟩ := hne
  obtain ⟨y', hy'V, hy'eq⟩ := (Metric.ball_subset_ball (min_le_left _ _)).trans hδ hx'_ball
  have hy'x' : y' = x' := by
    calc y' = f (S j y') := (h.rightInv_on_V j y' hy'V).symm
      _ = f (S i x') := by rw [hy'eq]
      _ = x' := h.rightInv_on_V i x' (h.cifs.X_subset_V (interior_subset hx'_int))
  exact Set.disjoint_left.mp (h.cifs.osc_pairwise hij)
    (mem_image_of_mem _ hx'_int) ⟨y', hy'x' ▸ hx'_int, hy'eq⟩

/-- Injectivity of the symbolic coding map `h.cifs.codingMap` for any conformal expanding
repeller. -/
theorem IsConformalExpandingRepeller.injective_codingMap
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {f : E → E} {S : ι → E → E} {X V : Set E}
    (h : IsConformalExpandingRepeller f S X V) :
    Function.Injective h.cifs.codingMap := by
  have hzero : ∀ ω₁ ω₂ : ℕ → ι,
      h.cifs.codingMap ω₁ = h.cifs.codingMap ω₂ → ω₁ 0 = ω₂ 0 := fun ω₁ ω₂ hcod ↦ by
    have hmem : ∀ ω : ℕ → ι, h.cifs.codingMap ω ∈ S (ω 0) '' X := fun ω ↦
      ⟨h.cifs.codingMap (seqShift ω), h.cifs.codingMap_mem_X _,
        by rw [← h.cifs.codingMap_seqPrepend, seqPrepend_zero_seqShift]⟩
    by_contra hne
    exact Set.disjoint_left.mp (h.pairwise_disjoint_image_X hne) (hmem ω₁) (hcod ▸ hmem ω₂)
  have hcoord : ∀ n : ℕ, ∀ ω₁ ω₂ : ℕ → ι,
      h.cifs.codingMap ω₁ = h.cifs.codingMap ω₂ → ω₁ n = ω₂ n := fun n ↦ by
    induction n with
    | zero => exact hzero
    | succ n ih =>
      intro ω₁ ω₂ hcod
      have h0 : ω₁ 0 = ω₂ 0 := hzero ω₁ ω₂ hcod
      have hS : S (ω₁ 0) (h.cifs.codingMap (seqShift ω₁)) =
          S (ω₁ 0) (h.cifs.codingMap (seqShift ω₂)) := by
        rw [← h.cifs.codingMap_seqPrepend, seqPrepend_zero_seqShift, hcod, h0,
          ← h.cifs.codingMap_seqPrepend, seqPrepend_zero_seqShift]
      simpa only [seqShift_def] using ih (seqShift ω₁) (seqShift ω₂)
        (h.cifs.injOn_V (ω₁ 0) (h.cifs.X_subset_V (h.cifs.codingMap_mem_X _))
          (h.cifs.X_subset_V (h.cifs.codingMap_mem_X _)) hS)
  exact fun ω₁ ω₂ heq ↦ funext fun n ↦ hcoord n ω₁ ω₂ heq

private lemma list_ofFn_eq_seqRestrict {ι : Type*} (ω : ℕ → ι) (n : ℕ) :
    List.ofFn (fun i : Fin n ↦ ω i.1) = seqRestrict ω n := by
  induction n generalizing ω with
  | zero => simp [seqRestrict_zero]
  | succ n ih =>
    rw [List.ofFn_succ, seqRestrict_succ, Fin.val_zero]
    congr 1; simpa only [Fin.val_succ, seqShift_apply] using ih (seqShift ω)

private lemma periodicSeq_list_ofFn_eq_of_seqShift_iterate {ι : Type*} {ω : ℕ → ι} {n : ℕ}
    (hn : 1 ≤ n) (hper : seqShift^[n] ω = ω)
    (hw : List.ofFn (fun i : Fin n ↦ ω i.1) ≠ []) :
    periodicSeq (List.ofFn (fun i : Fin n ↦ ω i.1)) hw = ω := by
  let w : Word ι := List.ofFn (fun i : Fin n ↦ ω i.1)
  have hlen : w.length = n := List.length_ofFn
  ext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < n
    · simp only [periodicSeq, Nat.mod_eq_of_lt (hlen ▸ hk), w, List.getElem_ofFn]
    · have hkn : n ≤ k := not_lt.mp hk
      have hstep : ω k = ω (k - n) := by
        have h1 := congrFun hper (k - n)
        rwa [seqShift_iterate, Nat.sub_add_cancel hkn] at h1
      rw [hstep, ← ih (k - n) (Nat.sub_lt (by omega) hn)]
      simp only [periodicSeq, List.getElem_ofFn]
      congr 1; rw [List.length_ofFn]; exact Nat.mod_eq_sub_mod hkn

/-- Canonical bijection between length-`n` words `Fin n → ι` and `n`-periodic points of `f`
in `h.cifs.limitSet` for `1 ≤ n`. -/
noncomputable def IsConformalExpandingRepeller.periodicPointEquiv
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {f : E → E} {S : ι → E → E} {X V : Set E}
    (h : IsConformalExpandingRepeller f S X V) {n : ℕ} (hn : 1 ≤ n) :
    (Fin n → ι) ≃ {x : E // x ∈ h.cifs.limitSet ∧ f^[n] x = x} where
  toFun g :=
    let w : Word ι := List.ofFn g
    have hw : w ≠ [] := fun h0 ↦
      (by omega : n ≠ 0) (by simpa [w, h0] using (List.length_ofFn (f := g)).symm)
    ⟨cifsPeriodicPoint h.cifs w hw, ⟨periodicSeq w hw, rfl⟩,
      by simpa only [w, List.length_ofFn] using h.isPeriodicPt_periodicPoint w hw⟩
  invFun x := fun i ↦ (Classical.choose x.2.1) i.1
  left_inv g := by
    let w : Word ι := List.ofFn g
    have hw : w ≠ [] := fun h0 ↦
      (by omega : n ≠ 0) (by simpa [w, h0] using (List.length_ofFn (f := g)).symm)
    let y : {x : E // x ∈ h.cifs.limitSet ∧ f^[n] x = x} :=
      ⟨cifsPeriodicPoint h.cifs w hw, ⟨periodicSeq w hw, rfl⟩,
        by simpa only [w, List.length_ofFn] using h.isPeriodicPt_periodicPoint w hw⟩
    have hω : Classical.choose y.2.1 = periodicSeq w hw :=
      h.injective_codingMap (Classical.choose_spec y.2.1)
    ext i; change (Classical.choose y.2.1) i.1 = g i
    simp only [hω, periodicSeq, w, List.getElem_ofFn]
    congr 1; ext; simp [Nat.mod_eq_of_lt i.2]
  right_inv x := by
    let ω : ℕ → ι := Classical.choose x.2.1
    have hω : h.cifs.codingMap ω = x.1 := Classical.choose_spec x.2.1
    let w : Word ι := List.ofFn (fun i : Fin n ↦ ω i.1)
    have hw_len : w.length = n := List.length_ofFn
    have hw : w ≠ [] := fun h0 ↦ (by omega : n ≠ 0) (by simpa [w, h0] using hw_len.symm)
    have hcod_eq : wordMap S w (h.cifs.codingMap (seqShift^[n] ω)) = x.1 := by
      rw [← h.cifs.codingMap_seqAppendWord]
      dsimp only [w]
      rw [list_ofFn_eq_seqRestrict, seqAppendWord_seqRestrict_seqShift, hω]
    have hiter : f^[n] (wordMap S w (h.cifs.codingMap (seqShift^[n] ω))) =
        h.cifs.codingMap (seqShift^[n] ω) := by
      simpa only [hw_len] using
        h.iterate_f_wordMap w (h.cifs.X_subset_V (h.cifs.codingMap_mem_X _))
    rw [hcod_eq, x.2.2] at hiter
    have hper_seq : periodicSeq w hw = ω :=
      periodicSeq_list_ofFn_eq_of_seqShift_iterate hn
        (h.injective_codingMap (hiter.symm.trans hω.symm)) hw
    apply Subtype.ext; change cifsPeriodicPoint h.cifs w hw = x.1
    rw [cifsPeriodicPoint_def, hper_seq, hω]

/-- Evaluation of `periodicPointEquiv` at `g : Fin n → ι` yields `cifsPeriodicPoint`. -/
@[simp]
theorem IsConformalExpandingRepeller.coe_periodicPointEquiv_apply
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {f : E → E} {S : ι → E → E} {X V : Set E}
    (h : IsConformalExpandingRepeller f S X V) {n : ℕ} (hn : 1 ≤ n) (g : Fin n → ι) :
    (h.periodicPointEquiv hn g : E) =
      cifsPeriodicPoint h.cifs (List.ofFn g) (fun h0 ↦
        (by omega : n ≠ 0) (by simpa [h0] using (List.length_ofFn (f := g)).symm)) := rfl

private lemma exists_fderiv_f_step_conformal {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] [Fintype ι] {f : E → E} {S : ι → E → E} {X V : Set E}
    (h : IsConformalExpandingRepeller f S X V) (i : ι) {y : E} (hy : y ∈ V) :
    DifferentiableAt ℝ f (S i y) ∧ IsConformalMap (fderiv ℝ f (S i y)) ∧
      (fderiv ℝ f (S i y)).comp (fderiv ℝ (S i) y) = ContinuousLinearMap.id ℝ E ∧
      ‖fderiv ℝ f (S i y)‖ = ‖fderiv ℝ (S i) y‖⁻¹ := by
  have hS_diff : DifferentiableAt ℝ (S i) y := (h.cifs.conformalAt_V i y hy).differentiableAt
  have hSiV_open : IsOpen (S i '' V) := h.cifs.isOpen_image_V i
  have hf_diff : DifferentiableAt ℝ f (S i y) :=
    ((h.contDiffOn_f i).differentiableOn one_ne_zero).differentiableAt
      (hSiV_open.mem_nhds (mem_image_of_mem _ hy))
  have hcomp_eq : f ∘ S i =ᶠ[𝓝 y] id := by
    filter_upwards [h.cifs.isOpen_V.mem_nhds hy] with z hz
    exact h.rightInv_on_V i z hz
  have hchain : (fderiv ℝ f (S i y)).comp (fderiv ℝ (S i) y) = ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp y hf_diff hS_diff, hcomp_eq.fderiv_eq, fderiv_id]
  have hS_conf : IsConformalMap (fderiv ℝ (S i) y) :=
    conformalAt_iff_isConformalMap_fderiv.mp (h.cifs.conformalAt_V i y hy)
  obtain ⟨c, hc0, li, hli⟩ := hS_conf
  let lie := LinearIsometryEquiv.ofSurjective li
    (LinearMap.injective_iff_surjective.mp li.injective)
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse
    (c • lie.toContinuousLinearMap) (c⁻¹ • lie.symm.toContinuousLinearMap)
    (fun v ↦ by simp [smul_smul, mul_inv_cancel₀ hc0])
    (fun v ↦ by simp [smul_smul, inv_mul_cancel₀ hc0])
  have he : (e : E →L[ℝ] E) = fderiv ℝ (S i) y := by ext v; simp [e, lie, hli]
  have hf_eq : fderiv ℝ f (S i y) = (e.symm : E →L[ℝ] E) := by
    ext v
    have h1 := congrArg (fun L : E →L[ℝ] E ↦ L (e.symm v)) hchain
    simpa [← he, ContinuousLinearMap.comp_apply] using h1
  have hf_conf : IsConformalMap (fderiv ℝ f (S i y)) := by
    rw [hf_eq]
    refine ⟨c⁻¹, inv_ne_zero hc0, lie.symm.toLinearIsometry, ?_⟩
    ext v; rfl
  have hnorm_mul : ‖fderiv ℝ f (S i y)‖ * ‖fderiv ℝ (S i) y‖ = 1 := by
    have hnorm := congrArg (fun L : E →L[ℝ] E ↦ ‖L‖) hchain
    rw [hf_conf.norm_comp_eq, ContinuousLinearMap.norm_id] at hnorm
    exact hnorm
  exact ⟨hf_diff, hf_conf, hchain, eq_inv_of_mul_eq_one_left hnorm_mul⟩

private lemma iterate_f_periodicPoint_eq_wordMap_drop {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {f : E → E} {S : ι → E → E} {X V : Set E} (h : IsConformalExpandingRepeller f S X V)
    (w : Word ι) (hw : w ≠ []) {k : ℕ} (hk : k ≤ w.length) :
    f^[k] (cifsPeriodicPoint h.cifs w hw) =
      wordMap S (w.drop k) (cifsPeriodicPoint h.cifs w hw) := by
  have hx := wordMap_cifsPeriodicPoint h.cifs w hw
  have hsplit : w = w.take k ++ w.drop k := (List.take_append_drop k w).symm
  have htake_len : (w.take k).length = k := List.length_take_of_le hk
  have hdrop_mem : wordMap S (w.drop k) (cifsPeriodicPoint h.cifs w hw) ∈ V :=
    wordMap_mapsTo_V h.cifs (w.drop k) (cifsPeriodicPoint_mem_V h.cifs w hw)
  have hiter : f^[k] (wordMap S (w.take k) (wordMap S (w.drop k) (cifsPeriodicPoint h.cifs w hw))) =
      wordMap S (w.drop k) (cifsPeriodicPoint h.cifs w hw) := by
    simpa only [htake_len] using h.iterate_f_wordMap (w.take k) hdrop_mem
  have hcomp : wordMap S (w.take k) (wordMap S (w.drop k) (cifsPeriodicPoint h.cifs w hw)) =
      cifsPeriodicPoint h.cifs w hw := by
    rw [← Function.comp_apply (f := wordMap S (w.take k)), ← wordMap_append, ← hsplit, hx]
  rwa [hcomp] at hiter

/-- Product of step-derivative norms along the periodic orbit of `x_w` equals the inverse
derivative norm `‖fderiv ℝ (wordMap S w) x_w‖⁻¹`. -/
theorem IsConformalExpandingRepeller.prod_norm_fderiv_periodicPoint_eq_inv
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {f : E → E} {S : ι → E → E} {X V : Set E}
    (h : IsConformalExpandingRepeller f S X V) (w : Word ι) (hw : w ≠ []) :
    ∏ k ∈ Finset.range w.length, ‖fderiv ℝ f (f^[k] (cifsPeriodicPoint h.cifs w hw))‖ =
      ‖fderiv ℝ (wordMap S w) (cifsPeriodicPoint h.cifs w hw)‖⁻¹ := by
  let x := cifsPeriodicPoint h.cifs w hw
  have hxV : x ∈ V := cifsPeriodicPoint_mem_V h.cifs w hw
  have hdrop_V : ∀ m : ℕ, m ≤ w.length → wordMap S (w.drop m) x ∈ V :=
    fun m _ ↦ wordMap_mapsTo_V h.cifs (w.drop m) hxV
  have hrec' : ∀ m : ℕ, m ≤ w.length →
      (∏ k ∈ Finset.range m, ‖fderiv ℝ f (f^[k] x)‖) *
        ‖fderiv ℝ (wordMap S w) x‖ = ‖fderiv ℝ (wordMap S (w.drop m)) x‖ := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hmlt : m < w.length := by omega
      have hdrop_step : w.drop m = w[m] :: w.drop (m + 1) := List.drop_eq_getElem_cons hmlt
      have hm1V : wordMap S (w.drop (m + 1)) x ∈ V := hdrop_V (m + 1) hm
      have hfk_eq : f^[m] x = S w[m] (wordMap S (w.drop (m + 1)) x) := by
        rw [iterate_f_periodicPoint_eq_wordMap_drop h w hw (by omega), hdrop_step, wordMap_cons,
          Function.comp_apply]
      have hstep := exists_fderiv_f_step_conformal h w[m] hm1V
      have hS_norm : ‖fderiv ℝ (wordMap S (w.drop m)) x‖ =
          ‖fderiv ℝ (S w[m]) (wordMap S (w.drop (m + 1)) x)‖ *
            ‖fderiv ℝ (wordMap S (w.drop (m + 1))) x‖ := by
        have hcomp_s : wordMap S (w.drop m) = wordMap S ([w[m]] ++ w.drop (m + 1)) := by
          rw [hdrop_step]; rfl
        have happ := h.cifs.norm_fderiv_wordMap_append [w[m]] (w.drop (m + 1)) hxV
        rw [← hcomp_s, wordMap_singleton] at happ
        exact happ
      have hne0 : ‖fderiv ℝ (S w[m]) (wordMap S (w.drop (m + 1)) x)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (conformalAt_iff_isConformalMap_fderiv.mp
          (h.cifs.conformalAt_V w[m] _ hm1V)).ne_zero
      rw [Finset.prod_range_succ, mul_right_comm, ih (by omega), hfk_eq, hstep.2.2.2, hS_norm]
      field_simp [hne0]
  have hfull := hrec' w.length le_rfl
  rw [List.drop_length, wordMap_nil, fderiv_id, ContinuousLinearMap.norm_id] at hfull
  exact eq_inv_of_mul_eq_one_left hfull

/-- Chain-rule identity at the periodic point `x_w`:
`‖fderiv ℝ (f^[w.length]) x_w‖ = ‖fderiv ℝ (wordMap S w) x_w‖⁻¹`. -/
theorem IsConformalExpandingRepeller.norm_fderiv_iterate_periodicPoint
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {f : E → E} {S : ι → E → E} {X V : Set E}
    (h : IsConformalExpandingRepeller f S X V) (w : Word ι) (hw : w ≠ []) :
    ‖fderiv ℝ (f^[w.length]) (cifsPeriodicPoint h.cifs w hw)‖ =
      ‖fderiv ℝ (wordMap S w) (cifsPeriodicPoint h.cifs w hw)‖⁻¹ := by
  let x := cifsPeriodicPoint h.cifs w hw
  have hxV : x ∈ V := cifsPeriodicPoint_mem_V h.cifs w hw
  have hdrop_V : ∀ m : ℕ, m ≤ w.length → wordMap S (w.drop m) x ∈ V :=
    fun m _ ↦ wordMap_mapsTo_V h.cifs (w.drop m) hxV
  have hfk_diff : ∀ m : ℕ, m ≤ w.length →
      DifferentiableAt ℝ (f^[m]) x ∧ IsConformalMap (fderiv ℝ (f^[m]) x) ∧
        ‖fderiv ℝ (f^[m]) x‖ = ∏ k ∈ Finset.range m, ‖fderiv ℝ f (f^[k] x)‖ := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨differentiableAt_id, ?_, by simp⟩
      simpa [fderiv_id] using isConformalMap_id
    | succ m ih =>
      have hmlt : m < w.length := by omega
      have hdrop_step : w.drop m = w[m] :: w.drop (m + 1) := List.drop_eq_getElem_cons hmlt
      have hm1V : wordMap S (w.drop (m + 1)) x ∈ V := hdrop_V (m + 1) hm
      have hfk_eq : f^[m] x = S w[m] (wordMap S (w.drop (m + 1)) x) := by
        rw [iterate_f_periodicPoint_eq_wordMap_drop h w hw (by omega), hdrop_step, wordMap_cons,
          Function.comp_apply]
      have hstep := exists_fderiv_f_step_conformal h w[m] hm1V
      obtain ⟨ih_diff, ih_conf, ih_prod⟩ := ih (by omega)
      have hf_diff : DifferentiableAt ℝ f (f^[m] x) := hfk_eq ▸ hstep.1
      have hf_conf : IsConformalMap (fderiv ℝ f (f^[m] x)) := hfk_eq ▸ hstep.2.1
      rw [Function.iterate_succ']
      refine ⟨hf_diff.comp x ih_diff, ?_, ?_⟩
      · rw [fderiv_comp x hf_diff ih_diff]; exact hf_conf.comp ih_conf
      · rw [fderiv_comp x hf_diff ih_diff, hf_conf.norm_comp_eq, Finset.prod_range_succ, ih_prod,
          mul_comm]
  rw [(hfk_diff w.length le_rfl).2.2, h.prod_norm_fderiv_periodicPoint_eq_inv w hw]

private def wordLengthEquivFin (ι : Type*) (n : ℕ) :
    {w : Word ι // w.length = n} ≃ (Fin n → ι) where
  toFun w i := w.1[i.1]'(w.2.symm ▸ i.2)
  invFun g := ⟨List.ofFn g, List.length_ofFn⟩
  left_inv w := Subtype.ext (List.ext_getElem (by simp [w.2]) fun i h1 h2 ↦ by simp)
  right_inv g := funext fun i ↦ by simp

/-- Finite-level periodic-point Birkhoff sum for potential `φ : E → ℝ`:
`∑ w : Fin n → ι, exp (∑_{k=0}^{n-1} φ (f^[k] x_w))`. -/
noncomputable def periodicPressureSum {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (f : E → E) (S : ι → E → E) (X V : Set E) (h : IsConformalIFS S X V)
    (φ : E → ℝ) (n : ℕ) : ℝ :=
  if hn : n = 0 then 1
  else ∑ g : Fin n → ι,
    Real.exp (∑ k ∈ Finset.range n,
      φ (f^[k] (cifsPeriodicPoint h (List.ofFn g) (fun h0 ↦
        hn (by simpa [h0] using (List.length_ofFn (f := g)).symm)))))

theorem periodicPressureSum_def {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (f : E → E) (S : ι → E → E) (X V : Set E) (h : IsConformalIFS S X V)
    (φ : E → ℝ) (n : ℕ) :
    periodicPressureSum f S X V h φ n =
      if hn : n = 0 then 1
      else ∑ g : Fin n → ι,
        Real.exp (∑ k ∈ Finset.range n,
          φ (f^[k] (cifsPeriodicPoint h (List.ofFn g) (fun h0 ↦
            hn (by simpa [h0] using (List.length_ofFn (f := g)).symm))))) := rfl

@[simp, grind =]
theorem periodicPressureSum_zero {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (f : E → E) (S : ι → E → E) (X V : Set E) (h : IsConformalIFS S X V) (φ : E → ℝ) :
    periodicPressureSum f S X V h φ 0 = 1 := by
  simp [periodicPressureSum_def]

/-- For `1 ≤ n`, `periodicPressureSum` equals the sum over all `n`-periodic points of `f` in
`h.cifs.limitSet`. -/
theorem IsConformalExpandingRepeller.periodicPressureSum_eq_tsum_periodicPoints
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {f : E → E} {S : ι → E → E} {X V : Set E}
    (h : IsConformalExpandingRepeller f S X V) (φ : E → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    periodicPressureSum f S X V h.cifs φ n =
      ∑' x : {x : E // x ∈ h.cifs.limitSet ∧ f^[n] x = x},
        Real.exp (∑ k ∈ Finset.range n, φ (f^[k] x.1)) := by
  have hn0 : n ≠ 0 := by omega
  rw [periodicPressureSum_def, dite_eq_right hn0, ← (h.periodicPointEquiv hn).tsum_eq,
    tsum_fintype]
  rfl

/-- **Periodic-point topological pressure** $\mathsf{P}(f, \varphi)$ in `EReal`:
$\limsup_{n \to \infty} \frac{1}{n} \log \sum_{|w| = n} \exp(S_n \varphi(x_w))$. -/
noncomputable def periodicPressure {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (f : E → E) (S : ι → E → E) (X V : Set E) (h : IsConformalIFS S X V) (φ : E → ℝ) : EReal :=
  Filter.limsup (fun n : ℕ ↦
    ((Real.log (periodicPressureSum f S X V h φ n) / (n : ℝ) : ℝ) : EReal)) Filter.atTop

theorem periodicPressure_def {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (f : E → E) (S : ι → E → E) (X V : Set E) (h : IsConformalIFS S X V) (φ : E → ℝ) :
    periodicPressure f S X V h φ = Filter.limsup (fun n : ℕ ↦
      ((Real.log (periodicPressureSum f S X V h φ n) / (n : ℝ) : ℝ) : EReal)) Filter.atTop := rfl

/-- At zero potential `φ = 0`, periodic-point pressure equals topological entropy
`log (Fintype.card ι)`. -/
theorem periodicPressure_zero_eq_log_card {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (f : E → E) (S : ι → E → E) (X V : Set E) (h : IsConformalIFS S X V) :
    periodicPressure f S X V h (fun _ ↦ 0) = ((Real.log (Fintype.card ι : ℝ) : ℝ) : EReal) := by
  have hsum : ∀ n : ℕ, 1 ≤ n →
      periodicPressureSum f S X V h (fun _ ↦ 0) n = (Fintype.card ι : ℝ) ^ n := fun n hn ↦ by
    have hn0 : n ≠ 0 := by omega
    rw [periodicPressureSum, dite_eq_right hn0]
    simp only [Finset.sum_const_zero, Real.exp_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, Fintype.card_fun, Fintype.card_fin]
    push_cast; rfl
  have htend : Tendsto (fun n : ℕ ↦
      ((Real.log (periodicPressureSum f S X V h (fun _ ↦ 0) n) / (n : ℝ) : ℝ) : EReal))
      atTop (𝓝 ((Real.log (Fintype.card ι : ℝ) : ℝ) : EReal)) := by
    have hconst : (fun n : ℕ ↦
        ((Real.log (periodicPressureSum f S X V h (fun _ ↦ 0) n) / (n : ℝ) : ℝ) : EReal)) =ᶠ[atTop]
        fun _ ↦ ((Real.log (Fintype.card ι : ℝ) : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hsum n hn, Real.log_pow]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      congr 1; field_simp [hn0]
    exact tendsto_const_nhds.congr' hconst.symm
  exact htend.limsup_eq

/-- Exact equality between periodic-point geometric pressure
`periodicPressure f S X V h.cifs (fun x ↦ -t * Real.log ‖fderiv ℝ f x‖)` and CIFS topological
pressure `cifsPressure S V t` for any finite-branch conformal expanding repeller. -/
theorem IsConformalExpandingRepeller.periodicPressure_neg_mul_log_eq_cifsPressure
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {f : E → E} {S : ι → E → E} {X V : Set E}
    (h : IsConformalExpandingRepeller f S X V) (t : ℝ) :
    periodicPressure f S X V h.cifs (fun x ↦ -t * Real.log ‖fderiv ℝ f x‖) =
      cifsPressure S V t := by
  have h1lt : cifsPressureSum S V 1 t < ⊤ := by
    rw [cifsPressureSum_one, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  obtain ⟨K, hK1, hbdp⟩ := h.cifs.bdp
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  have hcomp_sum : ∀ n : ℕ, 1 ≤ n →
      K ^ (-|t|) * (cifsPressureSum S V n t).toReal ≤
        periodicPressureSum f S X V h.cifs (fun x ↦ -t * Real.log ‖fderiv ℝ f x‖) n ∧
      periodicPressureSum f S X V h.cifs (fun x ↦ -t * Real.log ‖fderiv ℝ f x‖) n ≤
        K ^ |t| * (cifsPressureSum S V n t).toReal := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hcifs_tr : (cifsPressureSum S V n t).toReal =
        ∑ g : Fin n → ι, derivSupNorm S V (List.ofFn g) ^ t := by
      rw [cifsPressureSum_def, ← (wordLengthEquivFin ι n).symm.tsum_eq, tsum_fintype,
        ← ENNReal.ofReal_sum_of_nonneg
          (fun g _ ↦ Real.rpow_nonneg (derivSupNorm_nonneg _ _ _) t),
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun g _ ↦
          Real.rpow_nonneg (derivSupNorm_nonneg _ _ _) t)]
      rfl
    rw [periodicPressureSum, dite_eq_right hn0, hcifs_tr, Finset.mul_sum, Finset.mul_sum]
    have hterm : ∀ g : Fin n → ι,
        K ^ (-|t|) * derivSupNorm S V (List.ofFn g) ^ t ≤
          Real.exp (∑ k ∈ Finset.range n, -t * Real.log ‖fderiv ℝ f
            (f^[k] (cifsPeriodicPoint h.cifs (List.ofFn g) (fun h0 ↦
              hn0 (by simpa [h0] using (List.length_ofFn (f := g)).symm))))‖) ∧
        Real.exp (∑ k ∈ Finset.range n, -t * Real.log ‖fderiv ℝ f
          (f^[k] (cifsPeriodicPoint h.cifs (List.ofFn g) (fun h0 ↦
            hn0 (by simpa [h0] using (List.length_ofFn (f := g)).symm))))‖) ≤
          K ^ |t| * derivSupNorm S V (List.ofFn g) ^ t := by
      intro g
      let w := List.ofFn g
      let hw : w ≠ [] := fun h0 ↦ hn0 (by simpa [w, h0] using (List.length_ofFn (f := g)).symm)
      let x := cifsPeriodicPoint h.cifs w hw
      have hxV : x ∈ V := cifsPeriodicPoint_mem_V h.cifs w hw
      have hlen : w.length = n := List.length_ofFn
      have hstep_pos : ∀ k ∈ Finset.range n, ‖fderiv ℝ f (f^[k] x)‖ ≠ 0 := fun k hk ↦ by
        have hklt : k < w.length := by rw [hlen]; exact Finset.mem_range.mp hk
        have hm1V : wordMap S (w.drop (k + 1)) x ∈ V :=
          wordMap_mapsTo_V h.cifs (w.drop (k + 1)) hxV
        have hfk_eq : f^[k] x = S w[k] (wordMap S (w.drop (k + 1)) x) := by
          rw [iterate_f_periodicPoint_eq_wordMap_drop h w hw (by omega),
            List.drop_eq_getElem_cons hklt, wordMap_cons, Function.comp_apply]
        rw [hfk_eq]
        exact norm_ne_zero_iff.mpr (exists_fderiv_f_step_conformal h w[k] hm1V).2.1.ne_zero
      have hSw_pos : 0 < ‖fderiv ℝ (wordMap S w) x‖ := norm_pos_iff.mpr
        (conformalAt_iff_isConformalMap_fderiv.mp (h.cifs.wordMap_conformalAt_V w hxV)).ne_zero
      have hexp_eq : Real.exp (∑ k ∈ Finset.range n, -t * Real.log ‖fderiv ℝ f (f^[k] x)‖) =
          ‖fderiv ℝ (wordMap S w) x‖ ^ t := by
        rw [← Finset.mul_sum, ← Real.log_prod hstep_pos,
          show n = w.length from hlen.symm, h.prod_norm_fderiv_periodicPoint_eq_inv w hw,
          Real.log_inv, mul_neg, neg_mul, neg_neg, mul_comm, Real.rpow_def_of_pos hSw_pos]
      change Real.exp (∑ k ∈ Finset.range n, -t * Real.log ‖fderiv ℝ f (f^[k] x)‖) =
          ‖fderiv ℝ (wordMap S w) x‖ ^ t at hexp_eq
      rw [show K ^ (-|t|) * derivSupNorm S V w ^ t ≤
          Real.exp (∑ k ∈ Finset.range n, -t * Real.log ‖fderiv ℝ f (f^[k] x)‖) ↔
          K ^ (-|t|) * derivSupNorm S V w ^ t ≤ ‖fderiv ℝ (wordMap S w) x‖ ^ t by rw [hexp_eq],
        show Real.exp (∑ k ∈ Finset.range n, -t * Real.log ‖fderiv ℝ f (f^[k] x)‖) ≤
          K ^ |t| * derivSupNorm S V w ^ t ↔
          ‖fderiv ℝ (wordMap S w) x‖ ^ t ≤ K ^ |t| * derivSupNorm S V w ^ t by rw [hexp_eq]]
      have hup : ‖fderiv ℝ (wordMap S w) x‖ ≤ derivSupNorm S V w :=
        h.cifs.le_derivSupNorm w hxV
      have hlo : K⁻¹ * derivSupNorm S V w ≤ ‖fderiv ℝ (wordMap S w) x‖ :=
        h.cifs.derivSupNorm_bdp_lower hK0 hbdp w hxV
      have hds_pos : 0 < derivSupNorm S V w := h.cifs.derivSupNorm_pos w
      rcases le_or_gt 0 t with ht | ht
      · have habs : |t| = t := abs_of_nonneg ht
        rw [habs]
        refine ⟨?_, (Real.rpow_le_rpow hSw_pos.le hup ht).trans
          (le_mul_of_one_le_left (Real.rpow_nonneg hds_pos.le t) (Real.one_le_rpow hK1 ht))⟩
        rw [Real.rpow_neg hK0.le, ← Real.inv_rpow hK0.le, ← Real.mul_rpow (inv_nonneg.mpr hK0.le)
          hds_pos.le]
        exact Real.rpow_le_rpow (by positivity) hlo ht
      · have habs : |t| = -t := abs_of_neg ht
        rw [habs, neg_neg]
        refine ⟨?_, ?_⟩
        · have hup_rpow := Real.rpow_le_rpow_of_nonpos hSw_pos hup ht.le
          have hK_le : K ^ t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hK1 ht.le
          have hmul_le : K ^ t * derivSupNorm S V w ^ t ≤ derivSupNorm S V w ^ t :=
            mul_le_of_le_one_left (Real.rpow_nonneg hds_pos.le t) hK_le
          exact hmul_le.trans hup_rpow
        · have hlo_rpow := Real.rpow_le_rpow_of_nonpos (by positivity) hlo ht.le
          rwa [Real.mul_rpow (inv_nonneg.mpr hK0.le) hds_pos.le, Real.inv_rpow hK0.le,
            ← Real.rpow_neg hK0.le] at hlo_rpow
    exact ⟨Finset.sum_le_sum fun g _ ↦ (hterm g).1, Finset.sum_le_sum fun g _ ↦ (hterm g).2⟩
  have hcifs_tend := h.cifs.tendsto_cifsPressure t
  have hfin_cifs : cifsPressure S V t ≠ ⊤ ∧ cifsPressure S V t ≠ ⊥ := by
    refine ⟨(h.cifs.cifsPressure_lt_top_iff_cifsPressureSum_one_lt_top t).mpr h1lt |>.ne, ?_⟩
    intro hbot
    have hc_lb : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
        ENNReal.ofReal (c ^ n) ≤ cifsPressureSum S V n t := by
      obtain ⟨i₀⟩ := h.cifs.nonempty_index
      let q : ℝ := K ^ (-max t 0)
      have hq_pos : 0 < q := Real.rpow_pos_of_pos hK0 _
      have hq_le1 : q ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hK1 (neg_nonpos.mpr (le_max_right _ _))
      have hi0_pos : 0 < derivSupNorm S V [i₀] := h.cifs.derivSupNorm_pos [i₀]
      refine ⟨q * derivSupNorm S V [i₀] ^ t,
        mul_pos hq_pos (Real.rpow_pos_of_pos hi0_pos t), fun n hn ↦ ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
      let w : Word ι := List.replicate (m + 1) i₀
      have hw_len : w.length = m + 1 := List.length_replicate
      have hsub_prod : (q * derivSupNorm S V [i₀] ^ t) ^ (m + 1) ≤ derivSupNorm S V w ^ t := by
        rcases le_or_gt 0 t with ht | ht
        · have hbd_w : ∀ k : ℕ,
              (K⁻¹ * derivSupNorm S V [i₀]) ^ (k + 1) ≤
                derivSupNorm S V (List.replicate (k + 1) i₀) := fun k ↦ by
            induction k with
            | zero =>
              simp only [zero_add, pow_one, List.replicate_one]
              exact mul_le_of_le_one_left (derivSupNorm_nonneg S V [i₀])
                (inv_le_one_of_one_le₀ hK1)
            | succ k ih =>
              have hstep := h.cifs.le_derivSupNorm_append hK0 hbdp [i₀]
                (List.replicate (k + 1) i₀)
              have hpow_le : (K⁻¹ * derivSupNorm S V [i₀]) ^ (k + 1 + 1) =
                  K⁻¹ * derivSupNorm S V [i₀] *
                    (K⁻¹ * derivSupNorm S V [i₀]) ^ (k + 1) := by rw [pow_succ']
              have h2 : K⁻¹ * derivSupNorm S V [i₀] *
                  (K⁻¹ * derivSupNorm S V [i₀]) ^ (k + 1) ≤
                  K⁻¹ * derivSupNorm S V [i₀] *
                    derivSupNorm S V (List.replicate (k + 1) i₀) :=
                mul_le_mul_of_nonneg_left ih (by positivity)
              exact hpow_le.le.trans (h2.trans hstep)
          have hq_eq : q = K ^ (-t) := by simp [q, max_eq_left ht]
          have hpow_rpow : (q * derivSupNorm S V [i₀] ^ t) ^ (m + 1) =
              ((K⁻¹ * derivSupNorm S V [i₀]) ^ (m + 1)) ^ t := by
            rw [hq_eq, Real.rpow_neg hK0.le, ← Real.inv_rpow hK0.le,
              ← Real.mul_rpow (inv_nonneg.mpr hK0.le) hi0_pos.le,
              ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              ← Real.rpow_natCast ((K⁻¹ * derivSupNorm S V [i₀])),
              ← Real.rpow_mul (by positivity), mul_comm t]
          rw [hpow_rpow]
          exact Real.rpow_le_rpow (by positivity) (hbd_w m) ht
        · have hq_eq : q = 1 := by simp [q, max_eq_right ht.le]
          rw [hq_eq, one_mul]
          have hbd_w : ∀ k : ℕ,
              derivSupNorm S V (List.replicate (k + 1) i₀) ≤
                derivSupNorm S V [i₀] ^ (k + 1) := fun k ↦ by
            induction k with
            | zero => simp
            | succ k ih =>
              have hstep := h.cifs.derivSupNorm_append_le [i₀] (List.replicate (k + 1) i₀)
              calc derivSupNorm S V (List.replicate (k + 1 + 1) i₀)
                  ≤ derivSupNorm S V [i₀] * derivSupNorm S V (List.replicate (k + 1) i₀) := hstep
                _ ≤ derivSupNorm S V [i₀] * derivSupNorm S V [i₀] ^ (k + 1) :=
                    mul_le_mul_of_nonneg_left ih hi0_pos.le
                _ = derivSupNorm S V [i₀] ^ (k + 1 + 1) := (pow_succ' _ _).symm
          have hrpow_eq : (derivSupNorm S V [i₀] ^ t) ^ (m + 1) =
              (derivSupNorm S V [i₀] ^ (m + 1)) ^ t := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hi0_pos.le,
              ← Real.rpow_natCast (derivSupNorm S V [i₀]), ← Real.rpow_mul hi0_pos.le, mul_comm]
          rw [hrpow_eq]
          exact Real.rpow_le_rpow_of_nonpos (h.cifs.derivSupNorm_pos w) (hbd_w m) ht.le
      have hterm_le : ENNReal.ofReal ((q * derivSupNorm S V [i₀] ^ t) ^ (m + 1)) ≤
          ENNReal.ofReal (derivSupNorm S V w ^ t) := ENNReal.ofReal_le_ofReal hsub_prod
      rw [cifsPressureSum_def]
      exact hterm_le.trans (le_tsum (fun w' : {w' : Word ι // w'.length = m + 1} ↦
        ENNReal.ofReal (derivSupNorm S V w'.1 ^ t)) ⟨w, hw_len⟩)
    obtain ⟨c, hc0, hc_le⟩ := hc_lb
    have hge_logc : ((Real.log c : ℝ) : EReal) ≤ cifsPressure S V t := by
      have hconst : Tendsto (fun _ : ℕ ↦ ((Real.log c : ℝ) : EReal)) atTop
          (𝓝 ((Real.log c : ℝ) : EReal)) := tendsto_const_nhds
      refine le_of_tendsto_of_tendsto hconst hcifs_tend ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hfin_n := (h.cifs.cifsPressureSum_lt_top_of_one_lt_top h1lt n).ne
      have hpos_n := (h.cifs.cifsPressureSum_pos n t).ne'
      simp only [hfin_n, hpos_n, ↓reduceIte, EReal.coe_le_coe_iff]
      have hcn : c ^ n ≤ (cifsPressureSum S V n t).toReal := by
        have htr := ENNReal.toReal_mono hfin_n (hc_le n hn)
        rwa [ENNReal.toReal_ofReal (pow_nonneg hc0.le n)] at htr
      have hlog := Real.log_le_log (pow_pos hc0 n) hcn
      rw [Real.log_pow] at hlog
      exact (le_div_iff₀ hn_pos).mpr (by linarith)
    rw [hbot] at hge_logc
    exact (EReal.coe_ne_bot (Real.log c)) (le_bot_iff.mp hge_logc)
  have hdiff_tend : Tendsto (fun n : ℕ ↦
      ((Real.log (periodicPressureSum f S X V h.cifs (fun x ↦ -t * Real.log ‖fderiv ℝ f x‖) n) /
        (n : ℝ) : ℝ) : EReal)) atTop (𝓝 (cifsPressure S V t)) := by
    have hK_tend : Tendsto (fun n : ℕ ↦ (|t| * Real.log K) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hreal_tend : Tendsto (fun n : ℕ ↦
        Real.log (periodicPressureSum f S X V h.cifs (fun x ↦ -t * Real.log ‖fderiv ℝ f x‖) n) /
          (n : ℝ) -
        Real.log (cifsPressureSum S V n t).toReal / (n : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n : ℕ ↦ (|t| * Real.log K) / (n : ℝ)) ?_ hK_tend
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hpos_z := ENNReal.toReal_pos (h.cifs.cifsPressureSum_pos n t).ne'
        (h.cifs.cifsPressureSum_lt_top_of_one_lt_top h1lt n).ne
      obtain ⟨hlo, hhi⟩ := hcomp_sum n hn
      have hpos_p : 0 < periodicPressureSum f S X V h.cifs
          (fun x ↦ -t * Real.log ‖fderiv ℝ f x‖) n :=
        lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hK0 _) hpos_z) hlo
      have hlog_lo := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hK0 _) hpos_z) hlo
      have hlog_hi := Real.log_le_log hpos_p hhi
      rw [Real.log_mul (Real.rpow_pos_of_pos hK0 _).ne' hpos_z.ne', Real.log_rpow hK0] at hlog_lo
      rw [Real.log_mul (Real.rpow_pos_of_pos hK0 _).ne' hpos_z.ne', Real.log_rpow hK0] at hlog_hi
      rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hn_pos,
        div_le_div_iff_of_pos_right hn_pos, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hcifs_real : ∀ᶠ n in atTop,
        (if cifsPressureSum S V n t = ⊤ then (⊤ : EReal)
        else if cifsPressureSum S V n t = 0 then (⊥ : EReal)
        else ((Real.log (cifsPressureSum S V n t).toReal / (n : ℝ) : ℝ) : EReal)) =
        ((Real.log (cifsPressureSum S V n t).toReal / (n : ℝ) : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop 1] with n _
      simp [(h.cifs.cifsPressureSum_lt_top_of_one_lt_top h1lt n).ne,
        (h.cifs.cifsPressureSum_pos n t).ne']
    have hcifs_coe_tend : Tendsto (fun n : ℕ ↦
        ((Real.log (cifsPressureSum S V n t).toReal / (n : ℝ) : ℝ) : EReal))
        atTop (𝓝 (cifsPressure S V t)) := hcifs_tend.congr' hcifs_real
    lift cifsPressure S V t to ℝ using hfin_cifs with L hL
    have hL_real : Tendsto (fun n : ℕ ↦ Real.log (cifsPressureSum S V n t).toReal / (n : ℝ))
        atTop (𝓝 L) := by
      simpa only [← hL, EReal.tendsto_coe] using hcifs_coe_tend
    have hadd_real := hreal_tend.add hL_real
    rw [zero_add] at hadd_real
    have hcoe_add := (EReal.tendsto_coe).mpr hadd_real
    exact hcoe_add.congr fun n ↦ by simp
  exact hdiff_tend.limsup_eq

/-- Antitonicity of the geometric periodic pressure
`t ↦ periodicPressure f S X V h.cifs (fun x ↦ -t * Real.log ‖fderiv ℝ f x‖)` on `ℝ`. -/
theorem IsConformalExpandingRepeller.antitone_periodicPressure_norm_fderiv
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {f : E → E} {S : ι → E → E} {X V : Set E}
    (h : IsConformalExpandingRepeller f S X V) :
    Antitone fun t : ℝ ↦
      periodicPressure f S X V h.cifs (fun x ↦ -t * Real.log ‖fderiv ℝ f x‖) := by
  intro t₁ t₂ ht
  dsimp only
  rw [h.periodicPressure_neg_mul_log_eq_cifsPressure t₁,
    h.periodicPressure_neg_mul_log_eq_cifsPressure t₂]
  exact h.cifs.cifsPressure_antitone ht

/-- Strict antitonicity of the geometric periodic pressure
`t ↦ periodicPressure f S X V h.cifs (fun x ↦ -t * Real.log ‖fderiv ℝ f x‖)` on `ℝ`. -/
theorem IsConformalExpandingRepeller.strictAnti_periodicPressure_norm_fderiv
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {f : E → E} {S : ι → E → E} {X V : Set E}
    (h : IsConformalExpandingRepeller f S X V) :
    StrictAnti fun t : ℝ ↦
      periodicPressure f S X V h.cifs (fun x ↦ -t * Real.log ‖fderiv ℝ f x‖) := by
  intro t₁ t₂ ht
  dsimp only
  rw [h.periodicPressure_neg_mul_log_eq_cifsPressure t₁,
    h.periodicPressure_neg_mul_log_eq_cifsPressure t₂]
  have h1lt : cifsPressure S V t₁ < ⊤ :=
    (h.cifs.cifsPressure_lt_top_iff_cifsPressureSum_one_lt_top t₁).mpr (by
      rw [cifsPressureSum_one, tsum_fintype]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top)
  exact h.cifs.cifsPressure_strictAnti_of_lt_top ht h1lt

/-- Bowen–Ruelle dimension equation: for a finite-branch conformal expanding repeller
`(f, S, X, V)`, the periodic-point geometric pressure vanishes at
`t = (dimH h.cifs.limitSet).toReal`. -/
theorem IsConformalExpandingRepeller.periodicPressure_dimH_eq_zero
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {f : E → E} {S : ι → E → E} {X V : Set E}
    (h : IsConformalExpandingRepeller f S X V) :
    periodicPressure f S X V h.cifs
      (fun x ↦ -(dimH h.cifs.limitSet).toReal * Real.log ‖fderiv ℝ f x‖) = 0 := by
  rw [h.periodicPressure_neg_mul_log_eq_cifsPressure]
  have hθ_zero : cifsFinitenessParam S V = 0 := by
    refine le_antisymm ?_ bot_le
    rw [cifsFinitenessParam_def]
    refine iInf₂_le (0 : ℝ≥0) ?_
    exact (h.cifs.cifsPressure_lt_top_iff_cifsPressureSum_one_lt_top 0).mpr (by
      rw [cifsPressureSum_one, tsum_fintype]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top)
  by_cases hdim0 : dimH h.cifs.limitSet = 0
  · rw [hdim0, ENNReal.toReal_zero]
    have hcard1 : Fintype.card ι = 1 := by
      by_contra hne
      have hgt1 : 1 < Fintype.card ι := by
        have := Fintype.card_pos_iff.mpr h.cifs.nonempty_index; omega
      have hle0 : cifsPressure S V 0 ≤ 0 := by
        simpa [hdim0] using h.cifs.cifsPressure_dimH_le_zero
      have hP0 : cifsPressure S V 0 = ((Real.log (Fintype.card ι : ℝ) : ℝ) : EReal) := by
        rw [← h.periodicPressure_neg_mul_log_eq_cifsPressure 0]
        simpa using periodicPressure_zero_eq_log_card f S X V h.cifs
      rw [hP0, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle0
      have hlog_pos : 0 < Real.log (Fintype.card ι : ℝ) := Real.log_pos (by exact_mod_cast hgt1)
      linarith
    have hP0 : cifsPressure S V 0 = ((Real.log (Fintype.card ι : ℝ) : ℝ) : EReal) := by
      rw [← h.periodicPressure_neg_mul_log_eq_cifsPressure 0]
      simpa using periodicPressure_zero_eq_log_card f S X V h.cifs
    rw [hP0, hcard1]; simp
  · exact h.cifs.cifsPressure_eq_zero_of_lt_dimH (hθ_zero ▸ pos_iff_ne_zero.mpr hdim0)

/-- Unique nonnegative zero of geometric periodic pressure: `(dimH h.cifs.limitSet).toReal` is the
unique `t ≥ 0` solving
`periodicPressure f S X V h.cifs (fun x ↦ -t * Real.log ‖fderiv ℝ f x‖) = 0`. -/
theorem IsConformalExpandingRepeller.existsUnique_periodicPressure_eq_zero
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {f : E → E} {S : ι → E → E} {X V : Set E}
    (h : IsConformalExpandingRepeller f S X V) :
    ∃! t : ℝ, 0 ≤ t ∧
      periodicPressure f S X V h.cifs (fun x ↦ -t * Real.log ‖fderiv ℝ f x‖) = 0 := by
  refine ⟨(dimH h.cifs.limitSet).toReal,
    ⟨ENNReal.toReal_nonneg, h.periodicPressure_dimH_eq_zero⟩, ?_⟩
  rintro t ⟨_, ht⟩
  rcases lt_trichotomy t (dimH h.cifs.limitSet).toReal with hlt | rfl | hgt
  · have hstrict := h.strictAnti_periodicPressure_norm_fderiv hlt
    dsimp only at hstrict
    rw [ht, h.periodicPressure_dimH_eq_zero] at hstrict
    exact (lt_self_iff_false 0).mp hstrict |>.elim
  · rfl
  · have hstrict := h.strictAnti_periodicPressure_norm_fderiv hgt
    dsimp only at hstrict
    rw [ht, h.periodicPressure_dimH_eq_zero] at hstrict
    exact (lt_self_iff_false 0).mp hstrict |>.elim

/-- The Hausdorff dimension of the limit set `h.cifs.limitSet` is at most the ambient dimension
`Module.finrank ℝ E`. -/
theorem IsConformalExpandingRepeller.dimH_limitSet_le_finrank
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {f : E → E} {S : ι → E → E} {X V : Set E}
    (h : IsConformalExpandingRepeller f S X V) :
    (dimH h.cifs.limitSet).toReal ≤ (Module.finrank ℝ E : ℝ) := by
  have hle : dimH h.cifs.limitSet ≤ (Module.finrank ℝ E : ℝ≥0∞) :=
    (dimH_mono (Set.subset_univ h.cifs.limitSet)).trans_eq (Real.dimH_univ_eq_finrank E)
  exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hle).trans_eq (ENNReal.toReal_natCast _)

/-- Unique zero in `[0, dim E]` of geometric periodic pressure: `(dimH h.cifs.limitSet).toReal`
is the unique `t` with `0 ≤ t ≤ Module.finrank ℝ E` solving
`periodicPressure f S X V h.cifs (fun x ↦ -t * Real.log ‖fderiv ℝ f x‖) = 0`. -/
theorem IsConformalExpandingRepeller.existsUnique_periodicPressure_eq_zero_mem_Icc
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {f : E → E} {S : ι → E → E} {X V : Set E}
    (h : IsConformalExpandingRepeller f S X V) :
    ∃! t : ℝ, 0 ≤ t ∧ t ≤ (Module.finrank ℝ E : ℝ) ∧
      periodicPressure f S X V h.cifs (fun x ↦ -t * Real.log ‖fderiv ℝ f x‖) = 0 := by
  obtain ⟨t, ⟨ht0, hpt⟩, huniq⟩ := h.existsUnique_periodicPressure_eq_zero
  have htd : (dimH h.cifs.limitSet).toReal = t :=
    huniq (dimH h.cifs.limitSet).toReal
      ⟨ENNReal.toReal_nonneg, h.periodicPressure_dimH_eq_zero⟩
  exact ⟨t, ⟨ht0, htd ▸ h.dimH_limitSet_le_finrank, hpt⟩,
    fun s ⟨hs0, _, hps⟩ ↦ huniq s ⟨hs0, hps⟩⟩

end ConformalExpandingRepeller

section GaussTwoBranchWitness

/-- Digit function for the two-branch Gauss IFS (`false ↦ 2`, `true ↦ 4`). -/
def gaussTwoBranchDigit (b : Bool) : ℕ := if b then 4 else 2

lemma gaussTwoBranchDigit_def (b : Bool) :
    gaussTwoBranchDigit b = if b then 4 else 2 := rfl

@[simp, grind =]
lemma gaussTwoBranchDigit_false : gaussTwoBranchDigit false = 2 := rfl

@[simp, grind =]
lemma gaussTwoBranchDigit_true : gaussTwoBranchDigit true = 4 := rfl

/-- Two-branch continued-fraction inverse IFS: `S false x = (2 + x)⁻¹`, `S true x = (4 + x)⁻¹`. -/
noncomputable def gaussTwoBranchS (b : Bool) (x : ℝ) : ℝ :=
  ((gaussTwoBranchDigit b : ℝ) + x)⁻¹

lemma gaussTwoBranchS_def (b : Bool) (x : ℝ) :
    gaussTwoBranchS b x = ((gaussTwoBranchDigit b : ℝ) + x)⁻¹ := rfl

@[simp, grind =]
lemma gaussTwoBranchS_false (x : ℝ) : gaussTwoBranchS false x = (2 + x)⁻¹ := by
  simp [gaussTwoBranchS, gaussTwoBranchDigit]

@[simp, grind =]
lemma gaussTwoBranchS_true (x : ℝ) : gaussTwoBranchS true x = (4 + x)⁻¹ := by
  simp [gaussTwoBranchS, gaussTwoBranchDigit]

private lemma gaussTwoBranch_hasDerivAt (b : Bool) {x : ℝ} (hx : (1 / 10 : ℝ) < x) :
    HasDerivAt (gaussTwoBranchS b) (-(((gaussTwoBranchDigit b : ℝ) + x) ^ 2)⁻¹) x := by
  have hd : (2 : ℝ) ≤ (gaussTwoBranchDigit b : ℝ) := by
    cases b <;> norm_num [gaussTwoBranchDigit]
  have hne : (gaussTwoBranchDigit b : ℝ) + x ≠ 0 := by linarith
  have h := (hasDerivAt_inv hne).comp x ((hasDerivAt_id x).const_add (gaussTwoBranchDigit b : ℝ))
  have heq : ((fun y : ℝ ↦ y⁻¹) ∘ (fun y : ℝ ↦ (gaussTwoBranchDigit b : ℝ) + y)) =
      gaussTwoBranchS b := funext fun y ↦ rfl
  rw [heq, mul_one] at h
  exact h

private lemma gaussTwoBranch_fderiv_norm (b : Bool) {x : ℝ} (hx : (1 / 10 : ℝ) < x) :
    ‖fderiv ℝ (gaussTwoBranchS b) x‖ = ((gaussTwoBranchDigit b : ℝ) + x) ^ (-2 : ℤ) := by
  have hd : (2 : ℝ) ≤ (gaussTwoBranchDigit b : ℝ) := by
    cases b <;> norm_num [gaussTwoBranchDigit]
  have hf : HasFDerivAt (gaussTwoBranchS b)
      ((-(((gaussTwoBranchDigit b : ℝ) + x) ^ 2)⁻¹) • ContinuousLinearMap.id ℝ ℝ) x := by
    rw [hasFDerivAt_iff_hasDerivAt]; simpa using gaussTwoBranch_hasDerivAt b hx
  rw [hf.fderiv, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_neg,
    abs_inv, abs_of_nonneg (sq_nonneg _), zpow_neg, zpow_two, sq]

private lemma gaussTwoBranch_mapsTo_V (b : Bool) :
    MapsTo (gaussTwoBranchS b) (Set.Ioo (1 / 10 : ℝ) (3 / 5))
      (Set.Ioo (1 / 10 : ℝ) (3 / 5)) := by
  intro x ⟨hx1, hx2⟩
  cases b <;> simp only [gaussTwoBranchS_false, gaussTwoBranchS_true, mem_Ioo] at *
  · exact ⟨by rw [lt_inv_comm₀ (by norm_num) (by linarith)]; linarith,
      by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith⟩
  · exact ⟨by rw [lt_inv_comm₀ (by norm_num) (by linarith)]; linarith,
      by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith⟩

private lemma gaussTwoBranch_mapsTo_X (b : Bool) :
    MapsTo (gaussTwoBranchS b) (Set.Icc (1 / 5 : ℝ) (1 / 2))
      (Set.Icc (1 / 5 : ℝ) (1 / 2)) := by
  intro x ⟨hx1, hx2⟩
  cases b <;> simp only [gaussTwoBranchS_false, gaussTwoBranchS_true, mem_Icc] at *
  · exact ⟨by rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith,
      by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith⟩
  · exact ⟨by rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith,
      by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith⟩

private lemma gaussTwoBranch_mapsTo_V_word (u : Word Bool) :
    MapsTo (wordMap gaussTwoBranchS u) (Set.Ioo (1 / 10 : ℝ) (3 / 5))
      (Set.Ioo (1 / 10 : ℝ) (3 / 5)) := by
  induction u with
  | nil => exact mapsTo_id _
  | cons b' u' ihu => exact (gaussTwoBranch_mapsTo_V b').comp ihu

private lemma gaussTwoBranch_dist_wordMap_le (w : Word Bool) {x y : ℝ}
    (hx : x ∈ Set.Ioo (1 / 10 : ℝ) (3 / 5)) (hy : y ∈ Set.Ioo (1 / 10 : ℝ) (3 / 5)) :
    dist (wordMap gaussTwoBranchS w x) (wordMap gaussTwoBranchS w y) ≤
      (1 / 4 : ℝ) ^ w.length * dist x y := by
  induction w with
  | nil => simp
  | cons b u ih =>
    rw [List.length_cons, pow_succ', mul_assoc]
    change dist (gaussTwoBranchS b (wordMap gaussTwoBranchS u x))
        (gaussTwoBranchS b (wordMap gaussTwoBranchS u y)) ≤
      (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ u.length * dist x y)
    have hux := gaussTwoBranch_mapsTo_V_word u hx
    have huy := gaussTwoBranch_mapsTo_V_word u hy
    have hstep : dist (gaussTwoBranchS b (wordMap gaussTwoBranchS u x))
        (gaussTwoBranchS b (wordMap gaussTwoBranchS u y)) ≤
        (1 / 4 : ℝ) * dist (wordMap gaussTwoBranchS u x) (wordMap gaussTwoBranchS u y) := by
      have hd : (2 : ℝ) ≤ (gaussTwoBranchDigit b : ℝ) := by
        cases b <;> norm_num [gaussTwoBranchDigit]
      rw [gaussTwoBranchS_def, gaussTwoBranchS_def, Real.dist_eq, Real.dist_eq]
      have h1 : 0 < (gaussTwoBranchDigit b : ℝ) + wordMap gaussTwoBranchS u x := by linarith [hux.1]
      have h2 : 0 < (gaussTwoBranchDigit b : ℝ) + wordMap gaussTwoBranchS u y := by linarith [huy.1]
      have hprod : 4 ≤ ((gaussTwoBranchDigit b : ℝ) + wordMap gaussTwoBranchS u x) *
          ((gaussTwoBranchDigit b : ℝ) + wordMap gaussTwoBranchS u y) := by
        nlinarith [hux.1, huy.1]
      rw [inv_sub_inv h1.ne' h2.ne', abs_div, abs_of_pos (mul_pos h1 h2)]
      have hnum : |((gaussTwoBranchDigit b : ℝ) + wordMap gaussTwoBranchS u y) -
          ((gaussTwoBranchDigit b : ℝ) + wordMap gaussTwoBranchS u x)| =
          |wordMap gaussTwoBranchS u x - wordMap gaussTwoBranchS u y| := by
        rw [abs_sub_comm]; congr 1; ring
      rw [hnum, div_le_iff₀ (mul_pos h1 h2)]
      nlinarith [abs_nonneg (wordMap gaussTwoBranchS u x - wordMap gaussTwoBranchS u y)]
    exact hstep.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

private lemma gaussTwoBranch_step_ratio (b : Bool) {u v : ℝ}
    (hu : (1 / 10 : ℝ) < u) (hv : (1 / 10 : ℝ) < v) :
    ‖fderiv ℝ (gaussTwoBranchS b) u‖ ≤
      Real.exp (|u - v|) * ‖fderiv ℝ (gaussTwoBranchS b) v‖ := by
  rw [gaussTwoBranch_fderiv_norm b hu, gaussTwoBranch_fderiv_norm b hv]
  have hd : (2 : ℝ) ≤ (gaussTwoBranchDigit b : ℝ) := by
    cases b <;> norm_num [gaussTwoBranchDigit]
  have hdu : 0 < (gaussTwoBranchDigit b : ℝ) + u := by linarith
  have hdv : 0 < (gaussTwoBranchDigit b : ℝ) + v := by linarith
  rw [zpow_neg, zpow_two, zpow_neg, zpow_two]
  have hratio : ((gaussTwoBranchDigit b : ℝ) + v) / ((gaussTwoBranchDigit b : ℝ) + u) ≤
      Real.exp ((1 / 2 : ℝ) * |u - v|) := by
    calc ((gaussTwoBranchDigit b : ℝ) + v) / ((gaussTwoBranchDigit b : ℝ) + u)
        = 1 + (v - u) / ((gaussTwoBranchDigit b : ℝ) + u) := by
          field_simp [hdu.ne']; ring
      _ ≤ 1 + |v - u| / 2 := by
          gcongr
          · exact le_trans (le_abs_self _) (abs_sub_comm u v ▸ le_rfl)
          · linarith
      _ = 1 + (1 / 2 : ℝ) * |u - v| := by rw [abs_sub_comm]; ring
      _ ≤ Real.exp ((1 / 2 : ℝ) * |u - v|) := by
          linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * |u - v|)]
  have hsq : (((gaussTwoBranchDigit b : ℝ) + v) / ((gaussTwoBranchDigit b : ℝ) + u)) ^ 2 ≤
      Real.exp |u - v| := by
    calc (((gaussTwoBranchDigit b : ℝ) + v) / ((gaussTwoBranchDigit b : ℝ) + u)) ^ 2
        ≤ (Real.exp ((1 / 2 : ℝ) * |u - v|)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hratio 2
      _ = Real.exp |u - v| := by rw [← Real.exp_nat_mul]; ring_nf
  rw [div_pow] at hsq
  have hsq' : (((gaussTwoBranchDigit b : ℝ) + v) * ((gaussTwoBranchDigit b : ℝ) + v)) ≤
      Real.exp |u - v| *
        (((gaussTwoBranchDigit b : ℝ) + u) * ((gaussTwoBranchDigit b : ℝ) + u)) := by
    have h1 := (div_le_iff₀ (sq_pos_of_pos hdu)).mp hsq
    simpa only [sq] using h1
  rw [← one_div, ← one_div, div_le_iff₀ (mul_pos hdu hdu), mul_comm (Real.exp |u - v|),
    mul_assoc, one_div]
  have hdiv : ((gaussTwoBranchDigit b : ℝ) + v) * ((gaussTwoBranchDigit b : ℝ) + v) ≤
      ((gaussTwoBranchDigit b : ℝ) + u) * ((gaussTwoBranchDigit b : ℝ) + u) * Real.exp |u - v| := by
    linarith
  have h1 := (div_le_div_iff_of_pos_right (mul_pos hdv hdv)).mpr hdiv
  calc 1 = (((gaussTwoBranchDigit b : ℝ) + v) * ((gaussTwoBranchDigit b : ℝ) + v)) /
        (((gaussTwoBranchDigit b : ℝ) + v) * ((gaussTwoBranchDigit b : ℝ) + v)) :=
      (div_self (mul_pos hdv hdv).ne').symm
    _ ≤ ((gaussTwoBranchDigit b : ℝ) + u) * ((gaussTwoBranchDigit b : ℝ) + u) * Real.exp |u - v| /
        (((gaussTwoBranchDigit b : ℝ) + v) * ((gaussTwoBranchDigit b : ℝ) + v)) := h1
    _ = (((gaussTwoBranchDigit b : ℝ) + v) * ((gaussTwoBranchDigit b : ℝ) + v))⁻¹ *
        (Real.exp |u - v| *
          (((gaussTwoBranchDigit b : ℝ) + u) * ((gaussTwoBranchDigit b : ℝ) + u))) := by
      ring

private lemma gaussTwoBranch_bdp (w : Word Bool) {x y : ℝ}
    (hx : x ∈ Set.Ioo (1 / 10 : ℝ) (3 / 5)) (hy : y ∈ Set.Ioo (1 / 10 : ℝ) (3 / 5)) :
    ‖fderiv ℝ (wordMap gaussTwoBranchS w) y‖ ≤
      4 * ‖fderiv ℝ (wordMap gaussTwoBranchS w) x‖ := by
  have hmaps : ∀ u : Word Bool, MapsTo (wordMap gaussTwoBranchS u)
      (Set.Ioo (1 / 10 : ℝ) (3 / 5)) (Set.Ioo (1 / 10 : ℝ) (3 / 5)) := fun u ↦ by
    induction u with
    | nil => exact mapsTo_id _
    | cons b u' ihu => exact (gaussTwoBranch_mapsTo_V b).comp ihu
  have hdiff_u : ∀ u : Word Bool, ∀ z ∈ Set.Ioo (1 / 10 : ℝ) (3 / 5),
      DifferentiableAt ℝ (wordMap gaussTwoBranchS u) z := by
    intro u
    induction u with
    | nil => intro z _; exact differentiableAt_id
    | cons b' u' ihu =>
      intro z hz
      rw [wordMap_cons]
      exact ((gaussTwoBranch_hasDerivAt b' (hmaps u' hz).1).differentiableAt).comp z (ihu z hz)
  have hsum_bd : ∑ k ∈ Finset.range w.length, (1 / 4 : ℝ) ^ k ≤ 4 / 3 := by
    have h43 : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 4 : ℝ) ^ k =
        (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ n) := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring
    rw [h43]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) w.length]
  have hdist_xy : dist y x ≤ 1 / 2 := by
    rw [Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hexp_le : Real.exp (∑ k ∈ Finset.range w.length, (1 / 4 : ℝ) ^ k * dist y x) ≤ 4 := by
    have h1 : ∑ k ∈ Finset.range w.length, (1 / 4 : ℝ) ^ k * dist y x ≤ 2 / 3 := by
      rw [← Finset.sum_mul]
      calc (∑ k ∈ Finset.range w.length, (1 / 4 : ℝ) ^ k) * dist y x
          ≤ (4 / 3 : ℝ) * (1 / 2 : ℝ) := mul_le_mul hsum_bd hdist_xy dist_nonneg (by norm_num)
        _ = 2 / 3 := by norm_num
    have hexp1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    exact (Real.exp_le_exp.mpr (by linarith)).trans hexp1
  have hbound : ∀ u : Word Bool,
      ‖fderiv ℝ (wordMap gaussTwoBranchS u) y‖ ≤
        Real.exp (∑ k ∈ Finset.range u.length, (1 / 4 : ℝ) ^ k * dist y x) *
          ‖fderiv ℝ (wordMap gaussTwoBranchS u) x‖ := by
    intro u
    induction u with
    | nil => simp
    | cons b u ih =>
      have hu_y := hmaps u hy
      have hu_x := hmaps u hx
      have hdiff_S : ∀ z ∈ Set.Ioo (1 / 10 : ℝ) (3 / 5),
          DifferentiableAt ℝ (gaussTwoBranchS b) z := fun z hz ↦
        (gaussTwoBranch_hasDerivAt b hz.1).differentiableAt
      have hconf_S : ∀ z ∈ Set.Ioo (1 / 10 : ℝ) (3 / 5),
          IsConformalMap (fderiv ℝ (gaussTwoBranchS b) z) := fun z hz ↦ by
        have hf : HasFDerivAt (gaussTwoBranchS b)
            ((-(((gaussTwoBranchDigit b : ℝ) + z) ^ 2)⁻¹) • ContinuousLinearMap.id ℝ ℝ) z := by
          rw [hasFDerivAt_iff_hasDerivAt]; simpa using gaussTwoBranch_hasDerivAt b hz.1
        have hd : (2 : ℝ) ≤ (gaussTwoBranchDigit b : ℝ) := by
          cases b <;> norm_num [gaussTwoBranchDigit]
        have hpos : (0 : ℝ) < (gaussTwoBranchDigit b : ℝ) + z := by linarith [hz.1]
        have hne : -(((gaussTwoBranchDigit b : ℝ) + z) ^ 2)⁻¹ ≠ 0 := by
          exact neg_ne_zero.mpr (inv_ne_zero (sq_pos_of_pos hpos).ne')
        rw [hf.fderiv]
        exact (isConformalMap_id (R := ℝ) (M := ℝ)).smul hne
      have hfx : ‖fderiv ℝ (wordMap gaussTwoBranchS (b :: u)) x‖ =
          ‖fderiv ℝ (gaussTwoBranchS b) (wordMap gaussTwoBranchS u x)‖ *
            ‖fderiv ℝ (wordMap gaussTwoBranchS u) x‖ := by
        rw [wordMap_cons, fderiv_comp x (hdiff_S _ hu_x) (hdiff_u u x hx),
          (hconf_S _ hu_x).norm_comp_eq]
      have hfy : ‖fderiv ℝ (wordMap gaussTwoBranchS (b :: u)) y‖ =
          ‖fderiv ℝ (gaussTwoBranchS b) (wordMap gaussTwoBranchS u y)‖ *
            ‖fderiv ℝ (wordMap gaussTwoBranchS u) y‖ := by
        rw [wordMap_cons, fderiv_comp y (hdiff_S _ hu_y) (hdiff_u u y hy),
          (hconf_S _ hu_y).norm_comp_eq]
      rw [hfx, hfy, List.length_cons, Finset.sum_range_succ, Real.exp_add]
      have hstep_S := gaussTwoBranch_step_ratio b hu_y.1 hu_x.1
      have hdist_u : |wordMap gaussTwoBranchS u y - wordMap gaussTwoBranchS u x| ≤
          (1 / 4 : ℝ) ^ u.length * dist y x := by
        simpa [Real.dist_eq] using gaussTwoBranch_dist_wordMap_le u hy hx
      have hstep_S' : ‖fderiv ℝ (gaussTwoBranchS b) (wordMap gaussTwoBranchS u y)‖ ≤
          Real.exp ((1 / 4 : ℝ) ^ u.length * dist y x) *
            ‖fderiv ℝ (gaussTwoBranchS b) (wordMap gaussTwoBranchS u x)‖ :=
        hstep_S.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hdist_u) (norm_nonneg _))
      calc ‖fderiv ℝ (gaussTwoBranchS b) (wordMap gaussTwoBranchS u y)‖ *
            ‖fderiv ℝ (wordMap gaussTwoBranchS u) y‖
          ≤ (Real.exp ((1 / 4 : ℝ) ^ u.length * dist y x) *
              ‖fderiv ℝ (gaussTwoBranchS b) (wordMap gaussTwoBranchS u x)‖) *
              (Real.exp (∑ k ∈ Finset.range u.length, (1 / 4 : ℝ) ^ k * dist y x) *
                ‖fderiv ℝ (wordMap gaussTwoBranchS u) x‖) :=
            mul_le_mul hstep_S' ih (norm_nonneg _) (by positivity)
        _ = Real.exp (∑ k ∈ Finset.range u.length, (1 / 4 : ℝ) ^ k * dist y x) *
              Real.exp ((1 / 4 : ℝ) ^ u.length * dist y x) *
              (‖fderiv ℝ (gaussTwoBranchS b) (wordMap gaussTwoBranchS u x)‖ *
                ‖fderiv ℝ (wordMap gaussTwoBranchS u) x‖) := by ring
  exact (hbound w).trans (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _))

theorem gaussTwoBranch_cifs :
    IsConformalIFS gaussTwoBranchS (Set.Icc (1 / 5 : ℝ) (1 / 2))
      (Set.Ioo (1 / 10 : ℝ) (3 / 5)) := by
  have hmaps_int : ∀ b : Bool, MapsTo (gaussTwoBranchS b)
      (interior (Set.Icc (1 / 5 : ℝ) (1 / 2)))
      (interior (Set.Icc (1 / 5 : ℝ) (1 / 2))) := fun b x hx ↦ by
    rw [interior_Icc] at hx ⊢
    cases b <;> simp only [gaussTwoBranchS_false, gaussTwoBranchS_true, mem_Ioo] at *
    · exact ⟨by rw [lt_inv_comm₀ (by norm_num) (by linarith [hx.1])]; linarith [hx.2],
        by rw [inv_lt_comm₀ (by linarith [hx.1]) (by norm_num)]; linarith [hx.1]⟩
    · exact ⟨by rw [lt_inv_comm₀ (by norm_num) (by linarith [hx.1])]; linarith [hx.2],
        by rw [inv_lt_comm₀ (by linarith [hx.1]) (by norm_num)]; linarith [hx.1]⟩
  have hosc_pair : Pairwise fun i j : Bool ↦
      Disjoint (gaussTwoBranchS i '' interior (Set.Icc (1 / 5 : ℝ) (1 / 2)))
        (gaussTwoBranchS j '' interior (Set.Icc (1 / 5 : ℝ) (1 / 2))) := by
    intro i j hij
    rw [interior_Icc, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    cases i <;> cases j
    · exact hij rfl
    · simp only [gaussTwoBranchS_false, gaussTwoBranchS_true, mem_Ioo] at hx hy hxy
      have : 2 + x = 4 + y := inv_injective hxy.symm; linarith
    · simp only [gaussTwoBranchS_false, gaussTwoBranchS_true, mem_Ioo] at hx hy hxy
      have : 4 + x = 2 + y := inv_injective hxy.symm; linarith
    · exact hij rfl
  have hcone : ∃ c₀ > 0, ∀ x ∈ Set.Icc (1 / 5 : ℝ) (1 / 2), ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      c₀ * r ^ (Module.finrank ℝ ℝ) ≤
        (volume (Metric.ball x r ∩ interior (Set.Icc (1 / 5 : ℝ) (1 / 2)))).toReal := by
    refine ⟨3 / 20, by norm_num, fun x hx r hr ↦ ?_⟩
    rw [Module.finrank_self, pow_one, interior_Icc]
    have hvol : ∀ a b : ℝ, Set.Ioo a b ⊆ Metric.ball x r ∩ Set.Ioo (1 / 5 : ℝ) (1 / 2) →
        b - a = (3 / 20 : ℝ) * r →
        (3 / 20 : ℝ) * r ≤ (volume (Metric.ball x r ∩ Set.Ioo (1 / 5 : ℝ) (1 / 2))).toReal :=
      fun a b hs hba ↦ by
        have htr : (volume (Set.Ioo a b)).toReal ≤
            (volume (Metric.ball x r ∩ Set.Ioo (1 / 5 : ℝ) (1 / 2))).toReal :=
          ENNReal.toReal_mono (ne_top_of_le_ne_top measure_ball_lt_top.ne
            (measure_mono inter_subset_left)) (measure_mono hs)
        rw [Real.volume_Ioo, hba, ENNReal.toReal_ofReal (by nlinarith [hr.1])] at htr
        exact htr
    rcases le_or_gt x (7 / 20 : ℝ) with hx_le | hx_gt
    · exact hvol x (x + 3 / 20 * r) (fun y hy ↦ ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hr.1],
        ⟨by linarith [hx.1, hy.1], by linarith [hy.2, hr.2]⟩⟩) (by ring)
    · exact hvol (x - 3 / 20 * r) x (fun y hy ↦ ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hr.1],
        ⟨by linarith [hy.1, hr.2], by linarith [hx.2, hy.2]⟩⟩) (by ring)
  have himg_open : ∀ b : Bool, IsOpen (gaussTwoBranchS b '' Set.Ioo (1 / 10 : ℝ) (3 / 5)) := by
    intro b
    convert isOpen_Ioo (a := ((gaussTwoBranchDigit b : ℝ) + 3 / 5)⁻¹)
      (b := ((gaussTwoBranchDigit b : ℝ) + 1 / 10)⁻¹) using 1
    ext y
    have hd : (2 : ℝ) ≤ (gaussTwoBranchDigit b : ℝ) := by
      cases b <;> norm_num [gaussTwoBranchDigit]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      rw [gaussTwoBranchS_def, mem_Ioo]
      exact ⟨inv_strictAnti₀ (by linarith) (by linarith),
        inv_strictAnti₀ (by linarith) (by linarith)⟩
    · rintro ⟨hy1, hy2⟩
      have hy_pos : 0 < y := lt_trans (inv_pos.mpr (by linarith)) hy1
      refine ⟨y⁻¹ - (gaussTwoBranchDigit b : ℝ), ⟨?_, ?_⟩, ?_⟩
      · have := inv_strictAnti₀ hy_pos hy2; rw [inv_inv] at this; linarith
      · have := inv_strictAnti₀ (inv_pos.mpr (by linarith)) hy1; rw [inv_inv] at this; linarith
      · rw [gaussTwoBranchS_def, add_sub_cancel, inv_inv]
  have hinj : ∀ b : Bool, InjOn (gaussTwoBranchS b) (Set.Ioo (1 / 10 : ℝ) (3 / 5)) :=
    fun b x _ y _ hxy ↦ by
      simp only [gaussTwoBranchS_def] at hxy
      have := inv_injective hxy
      linarith
  have hcontDiff : ∀ b : Bool, ContDiffOn ℝ 1 (gaussTwoBranchS b)
      (Set.Ioo (1 / 10 : ℝ) (3 / 5)) := fun b ↦
    ((contDiffOn_const (c := (gaussTwoBranchDigit b : ℝ))).add contDiffOn_id).inv fun x hx ↦ by
      have hd : (2 : ℝ) ≤ (gaussTwoBranchDigit b : ℝ) := by
        cases b <;> norm_num [gaussTwoBranchDigit]
      change (gaussTwoBranchDigit b : ℝ) + x ≠ 0
      linarith [hx.1]
  have hholder : ∃ α > 0, ∀ b : Bool, ∃ C : ℝ≥0,
      HolderOnWith C (Real.toNNReal α) (fun x ↦ fderiv ℝ (gaussTwoBranchS b) x)
        (Set.Ioo (1 / 10 : ℝ) (3 / 5)) := by
    refine ⟨1, zero_lt_one, fun b ↦ ⟨2, ?_⟩⟩
    rw [Real.toNNReal_one, holderOnWith_one, lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hfx : fderiv ℝ (gaussTwoBranchS b) x =
        (-(((gaussTwoBranchDigit b : ℝ) + x) ^ 2)⁻¹) • ContinuousLinearMap.id ℝ ℝ := by
      have hf : HasFDerivAt (gaussTwoBranchS b)
          ((-(((gaussTwoBranchDigit b : ℝ) + x) ^ 2)⁻¹) • ContinuousLinearMap.id ℝ ℝ) x := by
        rw [hasFDerivAt_iff_hasDerivAt]; simpa using gaussTwoBranch_hasDerivAt b hx.1
      exact hf.fderiv
    have hfy : fderiv ℝ (gaussTwoBranchS b) y =
        (-(((gaussTwoBranchDigit b : ℝ) + y) ^ 2)⁻¹) • ContinuousLinearMap.id ℝ ℝ := by
      have hf : HasFDerivAt (gaussTwoBranchS b)
          ((-(((gaussTwoBranchDigit b : ℝ) + y) ^ 2)⁻¹) • ContinuousLinearMap.id ℝ ℝ) y := by
        rw [hasFDerivAt_iff_hasDerivAt]; simpa using gaussTwoBranch_hasDerivAt b hy.1
      exact hf.fderiv
    rw [hfx, hfy, dist_eq_norm, ← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one,
      Real.norm_eq_abs, NNReal.coe_ofNat, Real.dist_eq]
    have hd : (2 : ℝ) ≤ (gaussTwoBranchDigit b : ℝ) := by
      cases b <;> norm_num [gaussTwoBranchDigit]
    set dx := (gaussTwoBranchDigit b : ℝ) + x
    set dy := (gaussTwoBranchDigit b : ℝ) + y
    have hdx2 : 2 ≤ dx := by dsimp [dx]; linarith [hx.1]
    have hdy2 : 2 ≤ dy := by dsimp [dy]; linarith [hy.1]
    have hdiff : -((dx ^ 2)⁻¹) - -((dy ^ 2)⁻¹) = ((dx + dy) * (x - y)) / (dx ^ 2 * dy ^ 2) := by
      have hdx0 : dx ≠ 0 := by linarith
      have hdy0 : dy ≠ 0 := by linarith
      field_simp [hdx0, hdy0]; dsimp [dx, dy]; ring
    rw [hdiff, abs_div, abs_mul, abs_of_pos (by positivity : 0 < dx + dy),
      abs_of_pos (by positivity : 0 < dx ^ 2 * dy ^ 2), div_le_iff₀ (by positivity)]
    have hxy_bound : dx + dy ≤ 10 := by
      dsimp [dx, dy]
      have hd5 : (gaussTwoBranchDigit b : ℝ) ≤ 4 := by
        cases b <;> norm_num [gaussTwoBranchDigit]
      linarith [hx.2, hy.2]
    have hdx_sq : 4 ≤ dx ^ 2 := by nlinarith
    have hdy_sq : 4 ≤ dy ^ 2 := by nlinarith
    have hprod_bound : 16 ≤ dx ^ 2 * dy ^ 2 := by nlinarith
    have hdx_y : 0 ≤ |x - y| := abs_nonneg _
    nlinarith
  refine ⟨inferInstance, ⟨false⟩, isCompact_Icc, isConnected_Icc (by norm_num),
    ⟨1 / 3, by rw [interior_Icc]; norm_num⟩, gaussTwoBranch_mapsTo_X, hmaps_int, hosc_pair, hcone,
    isOpen_Ioo, Metric.isBounded_Ioo _ _, isConnected_Ioo (by norm_num),
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩, gaussTwoBranch_mapsTo_V, himg_open,
    hinj, hcontDiff, hholder, ?_, ?_, ⟨4, by norm_num, fun w x hx y hy ↦
      gaussTwoBranch_bdp w hx hy⟩⟩
  · intro b x hx
    have hf : HasFDerivAt (gaussTwoBranchS b)
        ((-(((gaussTwoBranchDigit b : ℝ) + x) ^ 2)⁻¹) • ContinuousLinearMap.id ℝ ℝ) x := by
      rw [hasFDerivAt_iff_hasDerivAt]; simpa using gaussTwoBranch_hasDerivAt b hx.1
    have hd : (2 : ℝ) ≤ (gaussTwoBranchDigit b : ℝ) := by
      cases b <;> norm_num [gaussTwoBranchDigit]
    have hpos : (0 : ℝ) < (gaussTwoBranchDigit b : ℝ) + x := by linarith [hx.1]
    have hne : -(((gaussTwoBranchDigit b : ℝ) + x) ^ 2)⁻¹ ≠ 0 :=
      neg_ne_zero.mpr (inv_ne_zero (sq_pos_of_pos hpos).ne')
    refine ⟨(-(((gaussTwoBranchDigit b : ℝ) + x) ^ 2)⁻¹) • ContinuousLinearMap.id ℝ ℝ, hf, ?_⟩
    exact ⟨-(((gaussTwoBranchDigit b : ℝ) + x) ^ 2)⁻¹, hne, LinearIsometry.id, rfl⟩
  · refine ⟨1 / 3, ⟨by norm_num, by norm_num⟩, fun b x hx ↦ ?_⟩
    rw [gaussTwoBranch_fderiv_norm b hx.1, zpow_neg, zpow_two]
    have hd : (2 : ℝ) ≤ (gaussTwoBranchDigit b : ℝ) := by
      cases b <;> norm_num [gaussTwoBranchDigit]
    have hdx : 2 < (gaussTwoBranchDigit b : ℝ) + x := by linarith [hx.1]
    have h4 : (4 : ℝ) < ((gaussTwoBranchDigit b : ℝ) + x) ^ 2 := by nlinarith
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith

/-- Concrete non-vacuity witness for `IsConformalExpandingRepeller`: the two-branch Gauss IFS
`S false x = (2 + x)⁻¹`, `S true x = (4 + x)⁻¹` on `X = [1/5, 1/2]` with ambient open interval
`V = (1/10, 3/5)` and forward map `GenContFract.gaussMap` satisfies `IsConformalExpandingRepeller`.
-/
theorem isConformalExpandingRepeller_gaussTwoBranch :
    IsConformalExpandingRepeller GenContFract.gaussMap gaussTwoBranchS
      (Set.Icc (1 / 5 : ℝ) (1 / 2)) (Set.Ioo (1 / 10 : ℝ) (3 / 5)) := by
  refine ⟨gaussTwoBranch_cifs, ?_, ?_⟩
  · intro b x hx
    cases b with
    | false =>
      simpa [gaussTwoBranchS_false, GenContFract.gaussBranch_eq_inv] using
        GenContFract.gaussMap_gaussBranch (K := ℝ) 2 (by linarith [hx.1]) (by linarith [hx.2])
    | true =>
      simpa [gaussTwoBranchS_true, GenContFract.gaussBranch_eq_inv] using
        GenContFract.gaussMap_gaussBranch (K := ℝ) 4 (by linarith [hx.1]) (by linarith [hx.2])
  · intro b
    have hd1 : (1 : ℝ) ≤ (gaussTwoBranchDigit b : ℝ) := by
      cases b <;> norm_num [gaussTwoBranchDigit]
    have hsub : gaussTwoBranchS b '' Set.Ioo (1 / 10 : ℝ) (3 / 5) ⊆
        Set.Ioo (1 / ((gaussTwoBranchDigit b : ℝ) + 1)) (1 / (gaussTwoBranchDigit b : ℝ)) := by
      rintro y ⟨x, hx, rfl⟩
      rw [gaussTwoBranchS_def, mem_Ioo, one_div, one_div]
      exact ⟨inv_strictAnti₀ (by linarith [hx.1]) (by linarith [hx.2]),
        inv_strictAnti₀ (by linarith) (by linarith [hx.1])⟩
    have hcont : ContDiffOn ℝ 1 (fun y : ℝ ↦ y⁻¹ - (gaussTwoBranchDigit b : ℝ))
        (gaussTwoBranchS b '' Set.Ioo (1 / 10 : ℝ) (3 / 5)) :=
      ((contDiffOn_inv (𝕜 := ℝ) (𝕜' := ℝ)).mono fun y hy ↦ by
        have hy' := hsub hy; exact (lt_trans (by positivity) hy'.1).ne').sub contDiffOn_const
    refine hcont.congr fun y hy ↦ ?_
    have hy' := hsub hy
    have hb_int : (1 : ℤ) ≤ (gaussTwoBranchDigit b : ℤ) := by exact_mod_cast
      (show 1 ≤ gaussTwoBranchDigit b by cases b <;> decide)
    have heq := (GenContFract.genGaussMap_eq_on_Ioo (K := ℝ) zero_lt_one hb_int
      (by simpa using hy')).2
    rw [GenContFract.gaussMap_def, heq, one_div, Int.cast_natCast]

private lemma cifsPressure_gaussTwoBranch_one_lt_zero :
    cifsPressure gaussTwoBranchS (Set.Ioo (1 / 10 : ℝ) (3 / 5)) 1 < 0 := by
  have hsum1 : cifsPressureSum gaussTwoBranchS (Set.Ioo (1 / 10 : ℝ) (3 / 5)) 1 1 ≤
      ENNReal.ofReal (1 / 3 + 1 / 3) := by
    rw [cifsPressureSum_one, tsum_fintype, Fintype.sum_bool]
    have hle_i : ∀ b : Bool,
        derivSupNorm gaussTwoBranchS (Set.Ioo (1 / 10 : ℝ) (3 / 5)) [b] ≤ 1 / 3 := fun b ↦
      gaussTwoBranch_cifs.derivSupNorm_le_pow (by norm_num)
        (fun i y hy ↦ by
          rw [gaussTwoBranch_fderiv_norm i hy.1, zpow_neg, zpow_two]
          have hd : (2 : ℝ) ≤ (gaussTwoBranchDigit i : ℝ) := by
            cases i <;> norm_num [gaussTwoBranchDigit]
          have hden_pos : 0 < ((gaussTwoBranchDigit i : ℝ) + y) *
              ((gaussTwoBranchDigit i : ℝ) + y) := by nlinarith [hy.1]
          have h4 : 4 < ((gaussTwoBranchDigit i : ℝ) + y) *
              ((gaussTwoBranchDigit i : ℝ) + y) := by nlinarith [hy.1]
          rw [inv_le_comm₀ hden_pos (by norm_num)]; linarith) [b]
    have hfalse : ENNReal.ofReal (derivSupNorm gaussTwoBranchS (Set.Ioo (1 / 10 : ℝ) (3 / 5))
        [false] ^ (1 : ℝ)) ≤ ENNReal.ofReal (1 / 3) :=
      ENNReal.ofReal_le_ofReal (by simpa using hle_i false)
    have htrue : ENNReal.ofReal (derivSupNorm gaussTwoBranchS (Set.Ioo (1 / 10 : ℝ) (3 / 5))
        [true] ^ (1 : ℝ)) ≤ ENNReal.ofReal (1 / 3) :=
      ENNReal.ofReal_le_ofReal (by simpa using hle_i true)
    exact (add_le_add htrue hfalse).trans_eq
      (ENNReal.ofReal_add (by norm_num) (by norm_num)).symm
  have h1lt : cifsPressureSum gaussTwoBranchS (Set.Ioo (1 / 10 : ℝ) (3 / 5)) 1 1 < ⊤ :=
    hsum1.trans_lt ENNReal.ofReal_lt_top
  refine (gaussTwoBranch_cifs.cifsPressure_le_div zero_le_one h1lt le_rfl).trans_lt ?_
  rw [← EReal.coe_zero, EReal.coe_lt_coe_iff, Nat.cast_one, div_one]
  refine Real.log_neg (ENNReal.toReal_pos
    (gaussTwoBranch_cifs.cifsPressureSum_pos 1 1).ne' h1lt.ne) ?_
  have htr : (cifsPressureSum gaussTwoBranchS (Set.Ioo (1 / 10 : ℝ) (3 / 5)) 1 1).toReal ≤
      1 / 3 + 1 / 3 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum1
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  linarith

/-- Strict positivity and non-triviality of the two-branch Gauss repeller dimension:
`0 < dimH gaussTwoBranch_cifs.limitSet` and `dimH gaussTwoBranch_cifs.limitSet < 1`. -/
theorem zero_lt_dimH_gaussTwoBranch_lt_one :
    0 < dimH gaussTwoBranch_cifs.limitSet ∧ dimH gaussTwoBranch_cifs.limitSet < 1 := by
  have hpos : 0 < dimH gaussTwoBranch_cifs.limitSet := by
    by_contra hle0
    have h0 : dimH gaussTwoBranch_cifs.limitSet = 0 :=
      le_antisymm (not_lt.mp hle0) bot_le
    have hpeq0 :=
      isConformalExpandingRepeller_gaussTwoBranch.periodicPressure_neg_mul_log_eq_cifsPressure 0
    have hP0_cifs : cifsPressure gaussTwoBranchS (Set.Ioo (1 / 10 : ℝ) (3 / 5)) 0 =
        ((Real.log 2 : ℝ) : EReal) := by
      have hlog2 := periodicPressure_zero_eq_log_card GenContFract.gaussMap gaussTwoBranchS
        (Set.Icc (1 / 5 : ℝ) (1 / 2)) (Set.Ioo (1 / 10 : ℝ) (3 / 5)) gaussTwoBranch_cifs
      have hpeq0' : periodicPressure GenContFract.gaussMap gaussTwoBranchS
          (Set.Icc (1 / 5 : ℝ) (1 / 2)) (Set.Ioo (1 / 10 : ℝ) (3 / 5)) gaussTwoBranch_cifs
          (fun _ ↦ 0) =
          cifsPressure gaussTwoBranchS (Set.Ioo (1 / 10 : ℝ) (3 / 5)) 0 := by
        simpa using hpeq0
      rw [← hpeq0', hlog2]; simp
    have h_dim_le := gaussTwoBranch_cifs.cifsPressure_dimH_le_zero
    rw [h0, ENNReal.toReal_zero, hP0_cifs, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h_dim_le
    exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).not_ge h_dim_le
  have hlt1 : dimH gaussTwoBranch_cifs.limitSet < 1 := by
    have hP1 := cifsPressure_gaussTwoBranch_one_lt_zero
    have hle_dim : dimH gaussTwoBranch_cifs.limitSet ≤ 1 := by
      rw [gaussTwoBranch_cifs.dimH_limitSet_eq_sInf_cifsPressure_le_zero]
      exact iInf₂_le (1 : ℝ≥0) (by simpa using hP1.le)
    refine lt_of_le_of_ne hle_dim fun heq1 ↦ ?_
    have hθ : cifsFinitenessParam gaussTwoBranchS (Set.Ioo (1 / 10 : ℝ) (3 / 5)) = 0 := by
      refine le_antisymm ?_ bot_le
      rw [cifsFinitenessParam_def]
      refine iInf₂_le (0 : ℝ≥0)
        ((gaussTwoBranch_cifs.cifsPressure_lt_top_iff_cifsPressureSum_one_lt_top 0).mpr ?_)
      rw [cifsPressureSum_one, tsum_fintype]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
    have hP0_dim := gaussTwoBranch_cifs.cifsPressure_eq_zero_of_lt_dimH
      (by rw [hθ, heq1]; exact zero_lt_one)
    rw [heq1, ENNReal.toReal_one] at hP0_dim
    exact hP1.ne hP0_dim
  exact ⟨hpos, hlt1⟩

end GaussTwoBranchWitness

end Papers.arxiv_2208_09091
