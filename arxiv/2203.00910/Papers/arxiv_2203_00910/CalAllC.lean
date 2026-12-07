module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raoul Müller, Anita Schöbel, Dominic
   Schuhmacher, "Location problems with cutoff", arXiv:2203.00910 (v1),
   https://arxiv.org/abs/2203.00910. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2203_00910.Sensitivity

/-!
# Simultaneous Sensitivity Computation: Algorithm 4 and Theorem 31 (Section 6)

This module formalizes Algorithm 4 and Theorem 31
(`MSS_Location_problems.tex:L1261`) of `arXiv:2203.00910v1`:

* `TangentLine` and `CalAllCOutput`: representation of the affine tangent envelope
  $g(C) = \min_{s \in \mathcal{S}} l_s(C)$, explicit kink points
  $\{(C_i, g(C_i)) \mid i \in \mathcal{S}\}$, and associated optimal barycenters $\xi_s^*$.
* `calAllCLoop`, `computeKinks`, and `calAllC`: executable tangent-line refinement algorithm
  computing $g(C) = \mathcal{Z}_C^*(\mathcal{A})$ and its kinks simultaneously for all $C \ge 0$.
* Theorem 31 (`calAllC_correct_and_solverCalls_le`): exactness of the reconstructed curve
  $\min_{s \in \mathcal{S}} l_s(C) = \mathcal{Z}_C^*(\mathcal{A})$ for all $C \ge 0$, exactness of
  the computed kinks $(C_i, g(C_i))$ and segment-wise optimal barycenters $\xi_s^*$, using at most
  $\max\{1, n - 1\}$ solver calls ($\mathcal{O}(n \cdot h_C(n))$ time).
-/

public section

open Filter Finset Metric Set Topology

namespace Papers.arxiv_2203_00910

section CalAllC

variable {X : Type*} [MetricSpace X]

/-- Affine tangent line $l(C) = b + s \cdot C$ constructed in Algorithm 4
with intercept $b \in \mathbb{R}$ and integer slope $s \in \mathbb{N}$. -/
structure TangentLine (X : Type*) where
  /-- Affine $y$-intercept at $C = 0$, i.e., $l(0) = \mathcal{Z}_C^* - s \cdot C$. -/
  intercept : ℝ
  /-- Nonnegative integer slope $s = n - |\mathrm{active}_C(\xi_C^*)|$. -/
  slope : ℕ
  /-- Cutoff $C \ge 0$ at which the tangent touches $g$. -/
  touchCutoff : ℝ
  /-- Optimal barycenter $\xi_s^*$ witnessing this tangent segment. -/
  barycenter : X

/-- Evaluation of a `TangentLine` at cutoff $C$. -/
def TangentLine.eval {X : Type*} (L : TangentLine X) (C : ℝ) : ℝ :=
  L.intercept + (L.slope : ℝ) * C

@[simp]
lemma TangentLine.eval_apply {X : Type*} (L : TangentLine X) (C : ℝ) :
    L.eval C = L.intercept + (L.slope : ℝ) * C := by rfl

/-- Output of Algorithm 4: discovered slope indices $\mathcal{S}$,
the indexed family of tangent lines and barycenters, the computed kink points
$(C_i, g(C_i))$ for $i \in \mathcal{S}$, and the number of calls made to $\mathtt{bar}$. -/
structure CalAllCOutput (X : Type*) where
  /-- Discovered integer slopes $\mathcal{S} \subseteq \{0, \dots, n - 1\}$. -/
  slopes : Finset ℕ
  /-- Tangent line $l_s$ (with associated barycenter $\xi_s^*$) for each slope $s$. -/
  lines : ℕ → TangentLine X
  /-- Computed kink points $(C_i, g(C_i))$ for each $i \in \mathcal{S}$
  (Algorithm 4, lines 19–23). -/
  kinks : ℕ → ℝ × ℝ
  /-- Total number of solver calls made to $\mathtt{bar}(\infty, \mathcal{A})$ and
  $\mathtt{bar}(C, \mathcal{A})$. -/
  solverCalls : ℕ

/-- Post-processing loop of Algorithm 4 (`MSS_Location_problems.tex:L1253-1257`, lines 19–23):
computes $(C_i, g(C_i))$ as the intersection of $l_i$ and $l_j$ ($j = \min\{k \in \mathcal{S} :
k > i\}$) for $i \in \mathcal{S} \setminus \{n - 1\}$, and sets $(C_{n-1}, g(C_{n-1})) := (0, 0)$.
-/
noncomputable def computeKinks {X : Type*} (n : ℕ) (S : Finset ℕ)
    (lines : ℕ → TangentLine X) (i : ℕ) : ℝ × ℝ :=
  if i = n - 1 then (0, 0)
  else
    let S_above := S.filter (fun k ↦ i < k)
    if hSa : S_above.Nonempty then
      let j := S_above.min' hSa
      let Li := lines i
      let Lj := lines j
      let Ci := (Li.intercept - Lj.intercept) / ((j : ℝ) - (i : ℝ))
      (Ci, Li.eval Ci)
    else (0, 0)

/-- Inner `while` loop of Algorithm 4 (`MSS_Location_problems.tex:L1238-1252`, lines 4–18),
terminating by strict decrease of `openSlopes.card`. -/
noncomputable def calAllCLoop (q : ℝ) (A : Finset X) (solveCutoff : ℝ → X) :
    Finset ℕ → Finset ℕ → (ℕ → TangentLine X) → ℕ → CalAllCOutput X
  | S, O, lines, calls =>
    if hO : O.Nonempty then
      let o : ℕ := O.min' hO
      let S_lo := S.filter (fun s ↦ s < o)
      let S_hi := S.filter (fun s ↦ o < s)
      if hpair : S_lo.Nonempty ∧ S_hi.Nonempty then
        let i : ℕ := S_lo.max' hpair.1
        let j : ℕ := S_hi.min' hpair.2
        let Li := lines i
        let Lj := lines j
        let Cint : ℝ := (Li.intercept - Lj.intercept) / ((j : ℝ) - (i : ℝ))
        let yint : ℝ := Li.eval Cint
        if hCpos : 0 < Cint then
          let ξC : X := solveCutoff Cint
          let zC : ℝ := cutoffObj q Cint A ξC
          if zC = yint then
            let O' := O \ Finset.Ioo i j
            have hdec : O'.card < O.card := by
              have ho_lt_j : o < j := (Finset.mem_filter.mp (Finset.min'_mem S_hi hpair.2)).2
              have hi_lt_o : i < o := (Finset.mem_filter.mp (Finset.max'_mem S_lo hpair.1)).2
              have ho_mem : o ∈ O := Finset.min'_mem O hO
              have ho_ioo : o ∈ Finset.Ioo i j := Finset.mem_Ioo.mpr ⟨hi_lt_o, ho_lt_j⟩
              exact Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦ by
                  have : o ∈ O' := heq.symm ▸ ho_mem
                  exact (Finset.mem_sdiff.mp this).2 ho_ioo⟩)
            calAllCLoop q A solveCutoff S O' lines (calls + 1)
          else
            let m : ℕ := (activePts q Cint A ξC).card
            let sNew : ℕ := A.card - m
            if hs_mem : sNew ∈ O then
              let Lnew : TangentLine X :=
                { intercept := zC - (sNew : ℝ) * Cint
                  slope := sNew
                  touchCutoff := Cint
                  barycenter := ξC }
              let lines' : ℕ → TangentLine X :=
                fun s ↦ if s = sNew then Lnew else lines s
              let O' := O.erase sNew
              have hdec : O'.card < O.card := Finset.card_erase_lt_of_mem hs_mem
              calAllCLoop q A solveCutoff (insert sNew S) O' lines' (calls + 1)
            else
              let O' := O.erase o
              have hdec : O'.card < O.card := Finset.card_erase_lt_of_mem (Finset.min'_mem O hO)
              calAllCLoop q A solveCutoff S O' lines (calls + 1)
        else
          let O' := O \ Finset.Ioo i j
          have hdec : O'.card < O.card := by
            have ho_lt_j : o < j := (Finset.mem_filter.mp (Finset.min'_mem S_hi hpair.2)).2
            have hi_lt_o : i < o := (Finset.mem_filter.mp (Finset.max'_mem S_lo hpair.1)).2
            have ho_mem : o ∈ O := Finset.min'_mem O hO
            have ho_ioo : o ∈ Finset.Ioo i j := Finset.mem_Ioo.mpr ⟨hi_lt_o, ho_lt_j⟩
            exact Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦ by
                have : o ∈ O' := heq.symm ▸ ho_mem
                exact (Finset.mem_sdiff.mp this).2 ho_ioo⟩)
          calAllCLoop q A solveCutoff S O' lines calls
      else
        { slopes := S, lines := lines, kinks := fun _ ↦ (0, 0), solverCalls := calls }
    else
      { slopes := S, lines := lines, kinks := fun _ ↦ (0, 0), solverCalls := calls }
termination_by _ O _ _ => O.card
decreasing_by all_goals exact hdec

/-- Algorithm 4 (`MSS_Location_problems.tex:L1230-1259`): computes the tangent-line and kink-point
representation of $g(C) = \mathcal{Z}_C^*(\mathcal{A})$ simultaneously for all $C \ge 0$, given a
classical optimal solution `xiInf ∈ optSol q A` ($\mathtt{bar}(\infty, \mathcal{A})$) and a
single-$C$ cutoff solver `solveCutoff` ($\mathtt{bar}(C, \mathcal{A})$). -/
noncomputable def calAllC (q : ℝ) {A : Finset X} (hA : A.Nonempty) (xiInf : X)
    (solveCutoff : ℝ → X) : CalAllCOutput X :=
  let a₁ : X := hA.choose
  let z0 : ℝ := barycenterObj q A xiInf
  let L0 : TangentLine X :=
    { intercept := z0, slope := 0, touchCutoff := z0, barycenter := xiInf }
  let Ln1 : TangentLine X :=
    { intercept := 0, slope := A.card - 1, touchCutoff := 0, barycenter := a₁ }
  if _ : A.card ≤ 1 then
    { slopes := {0}, lines := fun _ ↦ Ln1, kinks := fun _ ↦ (0, 0), solverCalls := 1 }
  else
    let initLines : ℕ → TangentLine X := fun s ↦ if s = 0 then L0 else Ln1
    let res :=
      calAllCLoop q A solveCutoff {0, A.card - 1} (Finset.Ico 1 (A.card - 1)) initLines 1
    { slopes := res.slopes
      lines := res.lines
      kinks := computeKinks A.card res.slopes res.lines
      solverCalls := res.solverCalls }

/-- Reconstructed piecewise-linear function $\min_{s \in \mathcal{S}} l_s(C)$ returned by
Algorithm 4. -/
noncomputable def CalAllCOutput.evalG {X : Type*} (out : CalAllCOutput X) (C : ℝ) : ℝ :=
  if hS : out.slopes.Nonempty then
    out.slopes.inf' hS (fun s ↦ (out.lines s).eval C)
  else 0

private lemma calAllCLoop_calls_add_le (q : ℝ) (A : Finset X) (solveCutoff : ℝ → X) :
    ∀ (O : Finset ℕ) (S : Finset ℕ) (lines : ℕ → TangentLine X) (calls : ℕ),
      (calAllCLoop q A solveCutoff S O lines calls).solverCalls ≤ calls + O.card := by
  intro O
  induction O using Finset.strongInduction with
  | H O ih =>
    intro S lines calls
    rw [calAllCLoop]
    split_ifs with hO
    · dsimp only
      split_ifs with hpair hCpos hz_eq hs_mem
      · set i := (S.filter (fun s ↦ s < O.min' hO)).max' hpair.1
        set j := (S.filter (fun s ↦ O.min' hO < s)).min' hpair.2
        have ho_ioo : O.min' hO ∈ Finset.Ioo i j := Finset.mem_Ioo.mpr
          ⟨(Finset.mem_filter.mp (Finset.max'_mem _ hpair.1)).2,
           (Finset.mem_filter.mp (Finset.min'_mem _ hpair.2)).2⟩
        have hssub : O \ Finset.Ioo i j ⊂ O :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦ by
            have : O.min' hO ∈ O \ Finset.Ioo i j := heq.symm ▸ Finset.min'_mem O hO
            exact (Finset.mem_sdiff.mp this).2 ho_ioo⟩
        have hcard : (O \ Finset.Ioo i j).card + 1 ≤ O.card := Finset.card_lt_card hssub
        exact (ih _ hssub S lines (calls + 1)).trans (by omega)
      · have hssub : O.erase _ ⊂ O := Finset.erase_ssubset hs_mem
        have hcard : (O.erase _).card + 1 = O.card := Finset.card_erase_add_one hs_mem
        exact (ih _ hssub _ _ (calls + 1)).trans (by omega)
      · have hssub : O.erase (O.min' hO) ⊂ O := Finset.erase_ssubset (Finset.min'_mem O hO)
        have hcard : (O.erase (O.min' hO)).card + 1 = O.card :=
          Finset.card_erase_add_one (Finset.min'_mem O hO)
        exact (ih _ hssub S lines (calls + 1)).trans (by omega)
      · set i := (S.filter (fun s ↦ s < O.min' hO)).max' hpair.1
        set j := (S.filter (fun s ↦ O.min' hO < s)).min' hpair.2
        have ho_ioo : O.min' hO ∈ Finset.Ioo i j := Finset.mem_Ioo.mpr
          ⟨(Finset.mem_filter.mp (Finset.max'_mem _ hpair.1)).2,
           (Finset.mem_filter.mp (Finset.min'_mem _ hpair.2)).2⟩
        have hssub : O \ Finset.Ioo i j ⊂ O :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦ by
            have : O.min' hO ∈ O \ Finset.Ioo i j := heq.symm ▸ Finset.min'_mem O hO
            exact (Finset.mem_sdiff.mp this).2 ho_ioo⟩
        have hcard : (O \ Finset.Ioo i j).card < O.card := Finset.card_lt_card hssub
        exact (ih _ hssub S lines calls).trans (by omega)
      · simp
    · simp

/-- Structural invariant of `calAllCLoop` guaranteeing exact reconstruction of `gOpt q A`. -/
private structure LoopInv (q : ℝ) (A : Finset X) (S O : Finset ℕ)
    (lines : ℕ → TangentLine X) : Prop where
  mem_zero : 0 ∈ S
  mem_top : A.card - 1 ∈ S
  sub_range : ∀ s ∈ S, s ≤ A.card - 1
  open_sub : O ⊆ Finset.Ico 1 (A.card - 1)
  disj : Disjoint S O
  slope_eq : ∀ s ∈ S, (lines s).slope = s
  upper : ∀ s ∈ S, ∀ C : ℝ, 0 ≤ C → gOpt q A C ≤ (lines s).eval C
  bary_upper : ∀ s ∈ S, ∀ C : ℝ, 0 ≤ C → cutoffObj q C A (lines s).barycenter ≤ (lines s).eval C
  touch_nonneg : ∀ s ∈ S, 0 ≤ (lines s).touchCutoff
  touch_eq : ∀ s ∈ S, gOpt q A (lines s).touchCutoff = (lines s).eval (lines s).touchCutoff
  touch_top : (lines (A.card - 1)).touchCutoff = 0 ∧ (lines (A.card - 1)).intercept = 0
  const_zero : ∀ C : ℝ, (lines 0).touchCutoff ≤ C → gOpt q A C = (lines 0).eval C
  adj_closed : ∀ i ∈ S, ∀ j ∈ S, i < j → (∀ k ∈ S, ¬ (i < k ∧ k < j)) →
    Finset.Ioo i j ⊆ O ∨
      (Disjoint (Finset.Ioo i j) O ∧
        ∃ Cint : ℝ, 0 ≤ Cint ∧
          (lines i).eval Cint = (lines j).eval Cint ∧
          gOpt q A Cint = (lines i).eval Cint)

private lemma newTangent_upper (q : ℝ) (A : Finset X) {Cint : ℝ} (ξ : X) {C : ℝ} :
    let m : ℕ := (activePts q Cint A ξ).card
    let sNew : ℕ := A.card - m
    cutoffObj q C A ξ ≤ cutoffObj q Cint A ξ - (sNew : ℝ) * Cint + (sNew : ℝ) * C := by
  classical
  intro m sNew
  have hconst_eq : A \ activePts q Cint A ξ = constPts q Cint A ξ := by
    ext a
    simp only [Finset.mem_sdiff, mem_activePts_iff, mem_constPts_iff, not_and, not_le]
    exact ⟨fun ⟨ha, h⟩ ↦ ⟨ha, h ha⟩, fun ⟨ha, h⟩ ↦ ⟨ha, fun _ ↦ h⟩⟩
  have hcard_sum : m + (constPts q Cint A ξ).card = A.card :=
    card_activePts_add_card_constPts q Cint A ξ
  have hsNew_eq : sNew = (constPts q Cint A ξ).card := by omega
  have hub := cutoffObj_le_barycenterObj_add_sdiff q C (activePts_subset q Cint A ξ) ξ
  have heq := cutoffObj_eq_barycenterObj_activePts_add q Cint A ξ
  rw [hconst_eq] at hub
  rw [← hsNew_eq] at hub heq
  linarith

private lemma inter_bounds_and_supergrad {q : ℝ} {A : Finset X}
    {Li Lj : TangentLine X} {i j : ℕ} (hij : i < j)
    (hsi : Li.slope = i) (hsj : Lj.slope = j)
    (hupi : ∀ C : ℝ, 0 ≤ C → gOpt q A C ≤ Li.eval C)
    (hupj : ∀ C : ℝ, 0 ≤ C → gOpt q A C ≤ Lj.eval C)
    (hti_nn : 0 ≤ Li.touchCutoff) (htj_nn : 0 ≤ Lj.touchCutoff)
    (hti : gOpt q A Li.touchCutoff = Li.eval Li.touchCutoff)
    (htj : gOpt q A Lj.touchCutoff = Lj.eval Lj.touchCutoff) :
    let Cint : ℝ := (Li.intercept - Lj.intercept) / ((j : ℝ) - (i : ℝ))
    Lj.touchCutoff ≤ Cint ∧ Cint ≤ Li.touchCutoff ∧ Li.eval Cint = Lj.eval Cint ∧
      (∀ ξ : X, ξ ∈ cutoffOptSol q Cint A → gOpt q A Cint < Li.eval Cint →
        i < A.card - (activePts q Cint A ξ).card ∧
          A.card - (activePts q Cint A ξ).card < j) := by
  intro Cint
  have hij_r : (0 : ℝ) < (j : ℝ) - (i : ℝ) := by
    have : (i : ℝ) < j := by exact_mod_cast hij
    linarith
  have hCl_le : Lj.touchCutoff ≤ Cint := by
    have h1 : Lj.eval Lj.touchCutoff ≤ Li.eval Lj.touchCutoff := by
      rw [← htj]; exact hupi _ htj_nn
    simp only [TangentLine.eval_apply, hsi, hsj] at h1
    dsimp [Cint]
    rw [le_div_iff₀ hij_r]
    linarith
  have hCr_ge : Cint ≤ Li.touchCutoff := by
    have h1 : Li.eval Li.touchCutoff ≤ Lj.eval Li.touchCutoff := by
      rw [← hti]; exact hupj _ hti_nn
    simp only [TangentLine.eval_apply, hsi, hsj] at h1
    dsimp [Cint]
    rw [div_le_iff₀ hij_r]
    linarith
  have heval_eq : Li.eval Cint = Lj.eval Cint := by
    simp only [TangentLine.eval_apply, hsi, hsj]
    dsimp [Cint]
    field_simp [hij_r.ne']
    ring
  refine ⟨hCl_le, hCr_ge, heval_eq, fun ξ hξ hlt ↦ ?_⟩
  have hCint_nn : 0 ≤ Cint := htj_nn.trans hCl_le
  have hξ_val : cutoffObj q Cint A ξ = gOpt q A Cint :=
    ((mem_cutoffOptSol_iff_eq_cutoffOptVal hCint_nn q A ξ).mp hξ).trans (gOpt_apply ..).symm
  set sNew : ℕ := A.card - (activePts q Cint A ξ).card
  have hup_new : ∀ C : ℝ, 0 ≤ C →
      gOpt q A C ≤ gOpt q A Cint + (sNew : ℝ) * (C - Cint) := by
    intro C hC
    calc
      gOpt q A C ≤ cutoffObj q C A ξ := by rw [gOpt_apply]; exact cutoffOptVal_le_cutoffObj hC q A ξ
      _ ≤ cutoffObj q Cint A ξ - (sNew : ℝ) * Cint + (sNew : ℝ) * C :=
        newTangent_upper q A ξ
      _ = gOpt q A Cint + (sNew : ℝ) * (C - Cint) := by rw [hξ_val]; ring
  have hs_gt_i : i < sNew := by
    by_contra hle
    push Not at hle
    have hle_r : (sNew : ℝ) ≤ i := by exact_mod_cast hle
    have h1 := hup_new Li.touchCutoff hti_nn
    have h2 : Li.eval Li.touchCutoff - Li.eval Cint = (i : ℝ) * (Li.touchCutoff - Cint) := by
      simp only [TangentLine.eval_apply, hsi]; ring
    have hmul : (sNew : ℝ) * (Li.touchCutoff - Cint) ≤ (i : ℝ) * (Li.touchCutoff - Cint) :=
      mul_le_mul_of_nonneg_right hle_r (sub_nonneg.mpr hCr_ge)
    linarith [hti]
  have hs_lt_j : sNew < j := by
    by_contra hge
    push Not at hge
    have hge_r : (j : ℝ) ≤ sNew := by exact_mod_cast hge
    have h1 := hup_new Lj.touchCutoff htj_nn
    have h2 : Lj.eval Lj.touchCutoff - Lj.eval Cint = (j : ℝ) * (Lj.touchCutoff - Cint) := by
      simp only [TangentLine.eval_apply, hsj]; ring
    have hmul : (sNew : ℝ) * (Lj.touchCutoff - Cint) ≤ (j : ℝ) * (Lj.touchCutoff - Cint) :=
      mul_le_mul_of_nonpos_right hge_r (sub_nonpos.mpr hCl_le)
    linarith [htj, heval_eq]
  exact ⟨hs_gt_i, hs_lt_j⟩

private lemma adj_inter_exact {q : ℝ} {A : Finset X} (hA : A.Nonempty)
    (solveCutoff : ℝ → X) (hsolve : ∀ C : ℝ, 0 < C → solveCutoff C ∈ cutoffOptSol q C A)
    {S : Finset ℕ} {lines : ℕ → TangentLine X} (hinv : LoopInv q A S ∅ lines)
    {i j : ℕ} (hi_S : i ∈ S) (hj_S : j ∈ S) (hij : i < j)
    (hadj : ∀ k ∈ S, ¬ (i < k ∧ k < j)) :
    let Ci : ℝ := ((lines i).intercept - (lines j).intercept) / ((j : ℝ) - (i : ℝ))
    (lines j).touchCutoff ≤ Ci ∧ Ci ≤ (lines i).touchCutoff ∧ 0 ≤ Ci ∧
      (lines i).eval Ci = (lines j).eval Ci ∧ gOpt q A Ci = (lines i).eval Ci := by
  have _ : Nonempty X := ⟨hA.choose⟩
  obtain ⟨hCl_le, hCi_le, heval_c, hsup⟩ :=
    inter_bounds_and_supergrad hij (hinv.slope_eq i hi_S) (hinv.slope_eq j hj_S)
      (hinv.upper i hi_S) (hinv.upper j hj_S)
      (hinv.touch_nonneg i hi_S) (hinv.touch_nonneg j hj_S)
      (hinv.touch_eq i hi_S) (hinv.touch_eq j hj_S)
  set Ci : ℝ := ((lines i).intercept - (lines j).intercept) / ((j : ℝ) - (i : ℝ))
  have hCi_nn : 0 ≤ Ci := (hinv.touch_nonneg j hj_S).trans hCl_le
  refine ⟨hCl_le, hCi_le, hCi_nn, heval_c, ?_⟩
  rcases hinv.adj_closed i hi_S j hj_S hij hadj with hsub_emp | ⟨_, Cint, hCint_nn, hev, hg_eq⟩
  · have hj_eq : j = i + 1 := by
      by_contra hne_succ
      have hmem : i + 1 ∈ Finset.Ioo i j := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
      exact Finset.notMem_empty _ (hsub_emp hmem)
    by_contra hne_g
    have hlt_g : gOpt q A Ci < (lines i).eval Ci :=
      lt_of_le_of_ne (hinv.upper i hi_S Ci hCi_nn) hne_g
    rcases eq_or_lt_of_le hCi_nn with hCi0 | hCi_pos
    · have ht0 : (lines j).touchCutoff = 0 :=
        le_antisymm (hCl_le.trans hCi0.symm.le) (hinv.touch_nonneg j hj_S)
      have hg0 : gOpt q A 0 = (lines j).eval 0 := by
        have := hinv.touch_eq j hj_S; rwa [ht0] at this
      rw [← hCi0] at hlt_g heval_c
      linarith
    · obtain ⟨h1, h2⟩ := hsup (solveCutoff Ci) (hsolve Ci hCi_pos) hlt_g
      omega
  · have hdiff_pos : (0 : ℝ) < (j : ℝ) - (i : ℝ) := by
      have : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
      linarith
    have hCi_eq : Cint = Ci := by
      simp only [TangentLine.eval_apply, hinv.slope_eq i hi_S, hinv.slope_eq j hj_S] at hev
      have hmul : ((j : ℝ) - (i : ℝ)) * Cint = (lines i).intercept - (lines j).intercept := by
        linarith
      dsimp [Ci]
      exact (eq_div_iff hdiff_pos.ne').mpr (by linarith)
    rwa [← hCi_eq]

private lemma gOpt_eq_evalG_of_empty_open {q : ℝ} {A : Finset X} (hA : A.Nonempty)
    (solveCutoff : ℝ → X) (hsolve : ∀ C : ℝ, 0 < C → solveCutoff C ∈ cutoffOptSol q C A)
    {S : Finset ℕ} {lines : ℕ → TangentLine X}
    (hinv : LoopInv q A S ∅ lines) {C : ℝ} (hC : 0 ≤ C) :
    let out : CalAllCOutput X :=
      { slopes := S, lines := lines, kinks := fun _ ↦ (0, 0), solverCalls := 0 }
    gOpt q A C = out.evalG C := by
  have _ : Nonempty X := ⟨hA.choose⟩
  intro out
  have hS_ne : S.Nonempty := ⟨0, hinv.mem_zero⟩
  simp only [CalAllCOutput.evalG, out, hS_ne, ↓reduceDIte]
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro s hs
    exact hinv.upper s hs C hC
  · obtain ⟨_, _, hconc_g⟩ := gOpt_continuousOn_monotoneOn_concaveOn q A
    by_cases hlarge : (lines 0).touchCutoff ≤ C
    · calc
        S.inf' hS_ne (fun s ↦ (lines s).eval C) ≤ (lines 0).eval C :=
          Finset.inf'_le _ hinv.mem_zero
        _ = gOpt q A C := (hinv.const_zero C hlarge).symm
    · push Not at hlarge
      let P_right : ℕ → Prop := fun s ↦ ∃ Cr : ℝ, C ≤ Cr ∧ gOpt q A Cr = (lines s).eval Cr
      have h0_right : P_right 0 :=
        ⟨(lines 0).touchCutoff, hlarge.le, hinv.touch_eq 0 hinv.mem_zero⟩
      let S_right := by classical exact S.filter P_right
      have hSr_ne : S_right.Nonempty := by
        classical exact ⟨0, Finset.mem_filter.mpr ⟨hinv.mem_zero, h0_right⟩⟩
      let i : ℕ := S_right.max' hSr_ne
      have hi_mem_Sr : i ∈ S_right := Finset.max'_mem S_right hSr_ne
      have hi_S : i ∈ S := by classical exact (Finset.mem_filter.mp hi_mem_Sr).1
      have hi_Pr : P_right i := by classical exact (Finset.mem_filter.mp hi_mem_Sr).2
      obtain ⟨Cr, hC_le_Cr, hCr_eq⟩ := hi_Pr
      have hconc_seg : ∀ {Cl : ℝ}, 0 ≤ Cl → Cl ≤ C → gOpt q A Cl = (lines i).eval Cl →
          S.inf' hS_ne (fun s ↦ (lines s).eval C) ≤ gOpt q A C := by
        intro Cl hCl_nn hCl_le hCl_eq
        rcases eq_or_lt_of_le hC_le_Cr with rfl | hC_lt_Cr
        · rw [hCr_eq]; exact Finset.inf'_le _ hi_S
        · have hspan : 0 < Cr - Cl := by linarith
          let θ : ℝ := (C - Cl) / (Cr - Cl)
          have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hCl_le) hspan.le
          have hθ1 : 0 ≤ 1 - θ :=
            sub_nonneg.mpr ((div_le_one hspan).mpr (by linarith))
          have hcomb_C : (1 - θ) * Cl + θ * Cr = C := by
            dsimp [θ]; field_simp [hspan.ne']; ring
          have hCr_nn : 0 ≤ Cr := hC.trans hC_le_Cr
          have hconc_step :=
            hconc_g.2 (mem_Ici.mpr hCl_nn) (mem_Ici.mpr hCr_nn) hθ1 hθ0 (by ring)
          simp only [smul_eq_mul, hcomb_C, hCl_eq, hCr_eq] at hconc_step
          have haff :
              (1 - θ) * (lines i).eval Cl + θ * (lines i).eval Cr = (lines i).eval C := by
            simp only [TangentLine.eval_apply]
            calc
              (1 - θ) * ((lines i).intercept + (lines i).slope * Cl) +
                  θ * ((lines i).intercept + (lines i).slope * Cr) =
                (lines i).intercept + (lines i).slope * ((1 - θ) * Cl + θ * Cr) := by ring
              _ = (lines i).intercept + (lines i).slope * C := by rw [hcomb_C]
          rw [haff] at hconc_step
          exact (Finset.inf'_le _ hi_S).trans hconc_step
      by_cases hi_top : i = A.card - 1
      · have h0_eq : gOpt q A 0 = (lines i).eval 0 := by
          have ht := hinv.touch_eq (A.card - 1) hinv.mem_top
          rw [hinv.touch_top.1, ← hi_top] at ht
          exact ht
        exact hconc_seg le_rfl hC h0_eq
      · have hi_lt_top : i < A.card - 1 := lt_of_le_of_ne (hinv.sub_range i hi_S) hi_top
        let S_above := S.filter (fun s ↦ i < s)
        have hSa_ne : S_above.Nonempty :=
          ⟨A.card - 1, Finset.mem_filter.mpr ⟨hinv.mem_top, hi_lt_top⟩⟩
        let j : ℕ := S_above.min' hSa_ne
        have hj_Sa : j ∈ S_above := Finset.min'_mem S_above hSa_ne
        have hj_S : j ∈ S := (Finset.mem_filter.mp hj_Sa).1
        have hij : i < j := (Finset.mem_filter.mp hj_Sa).2
        have hadj : ∀ k ∈ S, ¬ (i < k ∧ k < j) := by
          intro k hk ⟨hik, hkj⟩
          exact not_le_of_gt hkj (Finset.min'_le S_above k (Finset.mem_filter.mpr ⟨hk, hik⟩))
        obtain ⟨_, _, hCint_nn, heval_ij, hg_Cint⟩ :=
          adj_inter_exact hA solveCutoff hsolve hinv hi_S hj_S hij hadj
        set Cint := ((lines i).intercept - (lines j).intercept) / ((j : ℝ) - (i : ℝ))
        have hCint_lt_C : Cint < C := by
          by_contra hge
          push Not at hge
          have hj_Pr : P_right j := ⟨Cint, hge, hg_Cint.trans heval_ij⟩
          have hj_Sr : j ∈ S_right := by classical exact Finset.mem_filter.mpr ⟨hj_S, hj_Pr⟩
          exact not_le_of_gt hij (Finset.le_max' S_right j hj_Sr)
        exact hconc_seg hCint_nn hCint_lt_C.le hg_Cint

private lemma calAllCLoop_loopInv {q : ℝ} {A : Finset X} (hA : A.Nonempty)
    (solveCutoff : ℝ → X) (hsolve : ∀ C : ℝ, 0 < C → solveCutoff C ∈ cutoffOptSol q C A) :
    ∀ (O : Finset ℕ) (S : Finset ℕ) (lines : ℕ → TangentLine X) (calls : ℕ),
      LoopInv q A S O lines →
      LoopInv q A (calAllCLoop q A solveCutoff S O lines calls).slopes ∅
        (calAllCLoop q A solveCutoff S O lines calls).lines := by
  have _ : Nonempty X := ⟨hA.choose⟩
  intro O
  induction O using Finset.strongInduction with
  | H O ih =>
    intro S lines calls hinv
    rw [calAllCLoop]
    split_ifs with hO
    swap
    · have hO_emp : O = ∅ := Finset.not_nonempty_iff_eq_empty.mp hO
      subst hO_emp
      exact hinv
    dsimp only
    split_ifs with hpair hCpos hz_eq hs_mem
    · set o := O.min' hO
      set i := (S.filter (fun s ↦ s < o)).max' hpair.1
      set j := (S.filter (fun s ↦ o < s)).min' hpair.2
      have ho_O : o ∈ O := Finset.min'_mem O hO
      have hi_f := Finset.mem_filter.mp (Finset.max'_mem _ hpair.1)
      have hj_f := Finset.mem_filter.mp (Finset.min'_mem _ hpair.2)
      have hij : i < j := lt_trans hi_f.2 hj_f.2
      have ho_ioo : o ∈ Finset.Ioo i j := Finset.mem_Ioo.mpr ⟨hi_f.2, hj_f.2⟩
      have hssub : O \ Finset.Ioo i j ⊂ O :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦ by
          have : o ∈ O \ Finset.Ioo i j := heq.symm ▸ ho_O
          exact (Finset.mem_sdiff.mp this).2 ho_ioo⟩
      obtain ⟨_, _, heval_ij, _⟩ :=
        inter_bounds_and_supergrad hij (hinv.slope_eq i hi_f.1) (hinv.slope_eq j hj_f.1)
          (hinv.upper i hi_f.1) (hinv.upper j hj_f.1)
          (hinv.touch_nonneg i hi_f.1) (hinv.touch_nonneg j hj_f.1)
          (hinv.touch_eq i hi_f.1) (hinv.touch_eq j hj_f.1)
      set Cint := ((lines i).intercept - (lines j).intercept) / ((j : ℝ) - (i : ℝ))
      have hg_Cint : gOpt q A Cint = (lines i).eval Cint := by
        rw [← hz_eq, gOpt_apply]
        exact ((mem_cutoffOptSol_iff_eq_cutoffOptVal hCpos.le q A _).mp (hsolve Cint hCpos)).symm
      refine ih (O \ Finset.Ioo i j) hssub S lines (calls + 1) ?_
      refine
        { mem_zero := hinv.mem_zero
          mem_top := hinv.mem_top
          sub_range := hinv.sub_range
          open_sub := Finset.sdiff_subset.trans hinv.open_sub
          disj := hinv.disj.mono_right Finset.sdiff_subset
          slope_eq := hinv.slope_eq
          upper := hinv.upper
          bary_upper := hinv.bary_upper
          touch_nonneg := hinv.touch_nonneg
          touch_eq := hinv.touch_eq
          touch_top := hinv.touch_top
          const_zero := hinv.const_zero
          adj_closed := fun i' hi' j' hj' hij' hadj' ↦ ?_ }
      by_cases h_same : i' = i ∧ j' = j
      · rcases h_same with ⟨rfl, rfl⟩
        exact Or.inr ⟨Finset.disjoint_sdiff, Cint, hCpos.le, heval_ij, hg_Cint⟩
      · have hadj_ij : ∀ k ∈ S, ¬ (i < k ∧ k < j) := by
          intro k hk ⟨hik, hkj⟩
          rcases lt_trichotomy k o with hko | rfl | hok
          · exact not_le_of_gt hik
              (Finset.le_max' _ k (Finset.mem_filter.mpr ⟨hk, hko⟩))
          · exact Finset.disjoint_left.mp hinv.disj hk ho_O
          · exact not_le_of_gt hkj
              (Finset.min'_le _ k (Finset.mem_filter.mpr ⟨hk, hok⟩))
        have hdisj_ioo : Disjoint (Finset.Ioo i' j') (Finset.Ioo i j) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_Ioo] at hx1 hx2
          rcases lt_trichotomy i' i with hlt | rfl | hgt
          · have hj'_le_i : j' ≤ i := by
              by_contra hgt_i; push Not at hgt_i
              exact hadj' i hi_f.1 ⟨hlt, by omega⟩
            omega
          · have hj'_ne : j' ≠ j := fun h ↦ h_same ⟨rfl, h⟩
            rcases lt_or_gt_of_ne hj'_ne with hjlt | hjgt
            · exact hadj_ij j' hj' ⟨hij', hjlt⟩
            · exact hadj' j hj_f.1 ⟨hij, hjgt⟩
          · have hj_le_i' : j ≤ i' := by
              by_contra hgt_j; push Not at hgt_j
              exact hadj_ij i' hi' ⟨hgt, by omega⟩
            omega
        rcases hinv.adj_closed i' hi' j' hj' hij' hadj' with hsub | ⟨hd, hex⟩
        · left
          intro x hx
          exact Finset.mem_sdiff.mpr ⟨hsub hx, Finset.disjoint_left.mp hdisj_ioo hx⟩
        · exact Or.inr ⟨hd.mono_right Finset.sdiff_subset, hex⟩
    · set o := O.min' hO
      set i := (S.filter (fun s ↦ s < o)).max' hpair.1
      set j := (S.filter (fun s ↦ o < s)).min' hpair.2
      have ho_O : o ∈ O := Finset.min'_mem O hO
      have hi_f := Finset.mem_filter.mp (Finset.max'_mem _ hpair.1)
      have hj_f := Finset.mem_filter.mp (Finset.min'_mem _ hpair.2)
      have hij : i < j := lt_trans hi_f.2 hj_f.2
      set Cint := ((lines i).intercept - (lines j).intercept) / ((j : ℝ) - (i : ℝ))
      set ξC := solveCutoff Cint
      set sNew := A.card - (activePts q Cint A ξC).card
      have hssub : O.erase sNew ⊂ O := Finset.erase_ssubset hs_mem
      have hsNew_ico := Finset.mem_Ico.mp (hinv.open_sub hs_mem)
      have hsNew_not_S : sNew ∉ S := Finset.disjoint_right.mp hinv.disj hs_mem
      have hξC_opt : ξC ∈ cutoffOptSol q Cint A := hsolve Cint hCpos
      have hzC_eq : cutoffObj q Cint A ξC = gOpt q A Cint :=
        ((mem_cutoffOptSol_iff_eq_cutoffOptVal hCpos.le q A ξC).mp hξC_opt).trans
          (gOpt_apply ..).symm
      obtain ⟨_, _, _, hsup⟩ :=
        inter_bounds_and_supergrad hij (hinv.slope_eq i hi_f.1) (hinv.slope_eq j hj_f.1)
          (hinv.upper i hi_f.1) (hinv.upper j hj_f.1)
          (hinv.touch_nonneg i hi_f.1) (hinv.touch_nonneg j hj_f.1)
          (hinv.touch_eq i hi_f.1) (hinv.touch_eq j hj_f.1)
      have hlt_g : gOpt q A Cint < (lines i).eval Cint :=
        lt_of_le_of_ne (hinv.upper i hi_f.1 Cint hCpos.le) (by rw [← hzC_eq]; exact hz_eq)
      obtain ⟨hi_lt_s, hs_lt_j⟩ := hsup ξC hξC_opt hlt_g
      change i < sNew at hi_lt_s
      change sNew < j at hs_lt_j
      let Lnew : TangentLine X :=
        { intercept := cutoffObj q Cint A ξC - (sNew : ℝ) * Cint
          slope := sNew, touchCutoff := Cint, barycenter := ξC }
      let lines' : ℕ → TangentLine X := fun s ↦ if s = sNew then Lnew else lines s
      have hadj_ij : ∀ k ∈ S, ¬ (i < k ∧ k < j) := by
        intro k hk ⟨hik, hkj⟩
        rcases lt_trichotomy k o with hko | rfl | hok
        · exact not_le_of_gt hik (Finset.le_max' _ k (Finset.mem_filter.mpr ⟨hk, hko⟩))
        · exact Finset.disjoint_left.mp hinv.disj hk ho_O
        · exact not_le_of_gt hkj (Finset.min'_le _ k (Finset.mem_filter.mpr ⟨hk, hok⟩))
      have hioo_sub_O : Finset.Ioo i j ⊆ O := by
        rcases hinv.adj_closed i hi_f.1 j hj_f.1 hij hadj_ij with hsub | ⟨hd, _⟩
        · exact hsub
        · exfalso
          exact Finset.disjoint_left.mp hd (Finset.mem_Ioo.mpr ⟨hi_f.2, hj_f.2⟩) ho_O
      refine ih (O.erase sNew) hssub (insert sNew S) lines' (calls + 1) ?_
      refine
        { mem_zero := Finset.mem_insert_of_mem hinv.mem_zero
          mem_top := Finset.mem_insert_of_mem hinv.mem_top
          sub_range := fun s hs ↦ by
            rcases Finset.mem_insert.mp hs with rfl | hs'
            · omega
            · exact hinv.sub_range s hs'
          open_sub := (Finset.erase_subset sNew O).trans hinv.open_sub
          disj := by
            rw [Finset.disjoint_insert_left]
            exact ⟨Finset.notMem_erase sNew O, hinv.disj.mono_right (Finset.erase_subset _ _)⟩
          slope_eq := fun s hs ↦ by
            rcases Finset.mem_insert.mp hs with rfl | hs'
            · simp [lines', Lnew]
            · have hne : s ≠ sNew := fun h ↦ hsNew_not_S (h ▸ hs')
              simp [lines', hne, hinv.slope_eq s hs']
          upper := fun s hs C' hC' ↦ by
            rcases Finset.mem_insert.mp hs with rfl | hs'
            · simp only [lines', ↓reduceIte, Lnew, TangentLine.eval_apply]
              exact ((gOpt_apply q A C').symm ▸ cutoffOptVal_le_cutoffObj hC' q A ξC).trans
                (newTangent_upper q A ξC)
            · have hne : s ≠ sNew := fun h ↦ hsNew_not_S (h ▸ hs')
              simpa [lines', hne] using hinv.upper s hs' C' hC'
          bary_upper := fun s hs C' hC' ↦ by
            rcases Finset.mem_insert.mp hs with rfl | hs'
            · simp only [lines', ↓reduceIte, Lnew, TangentLine.eval_apply]
              exact newTangent_upper q A ξC
            · have hne : s ≠ sNew := fun h ↦ hsNew_not_S (h ▸ hs')
              simpa [lines', hne] using hinv.bary_upper s hs' C' hC'
          touch_nonneg := fun s hs ↦ by
            rcases Finset.mem_insert.mp hs with rfl | hs'
            · simp [lines', Lnew, hCpos.le]
            · have hne : s ≠ sNew := fun h ↦ hsNew_not_S (h ▸ hs')
              simpa [lines', hne] using hinv.touch_nonneg s hs'
          touch_eq := fun s hs ↦ by
            rcases Finset.mem_insert.mp hs with rfl | hs'
            · simp only [lines', ↓reduceIte, Lnew, TangentLine.eval_apply]
              rw [hzC_eq]; ring
            · have hne : s ≠ sNew := fun h ↦ hsNew_not_S (h ▸ hs')
              simpa [lines', hne] using hinv.touch_eq s hs'
          touch_top := by
            have hne : A.card - 1 ≠ sNew := by omega
            simpa [lines', hne] using hinv.touch_top
          const_zero := fun C' hC' ↦ by
            have hne : (0 : ℕ) ≠ sNew := by omega
            simpa [lines', hne] using hinv.const_zero C' (by simpa [lines', hne] using hC')
          adj_closed := fun i' hi' j' hj' hij' hadj' ↦ ?_ }
      rcases Finset.mem_insert.mp hi' with rfl | hi'S
      · have hj'_S : j' ∈ S := by
          rcases Finset.mem_insert.mp hj' with rfl | h; · omega
          exact h
        have hj'_eq : j' = j := by
          by_contra hne_j
          rcases lt_or_gt_of_ne hne_j with hlt | hgt
          · exact hadj_ij j' hj'_S ⟨lt_trans hi_lt_s hij', hlt⟩
          · exact hadj' j (Finset.mem_insert_of_mem hj_f.1) ⟨hs_lt_j, hgt⟩
        subst hj'_eq
        left
        intro x hx
        rw [Finset.mem_Ioo] at hx
        exact Finset.mem_erase.mpr ⟨by omega, hioo_sub_O (Finset.mem_Ioo.mpr ⟨by omega, hx.2⟩)⟩
      · rcases Finset.mem_insert.mp hj' with rfl | hj'S
        · have hi'_eq : i' = i := by
            by_contra hne_i
            rcases lt_or_gt_of_ne hne_i with hlt | hgt
            · exact hadj' i (Finset.mem_insert_of_mem hi_f.1) ⟨hlt, hi_lt_s⟩
            · exact hadj_ij i' hi'S ⟨hgt, lt_trans hij' hs_lt_j⟩
          subst hi'_eq
          left
          intro x hx
          rw [Finset.mem_Ioo] at hx
          exact Finset.mem_erase.mpr ⟨by omega, hioo_sub_O (Finset.mem_Ioo.mpr ⟨hx.1, by omega⟩)⟩
        · have hadj_old : ∀ k ∈ S, ¬ (i' < k ∧ k < j') :=
            fun k hk ↦ hadj' k (Finset.mem_insert_of_mem hk)
          have hs_not_ioo : sNew ∉ Finset.Ioo i' j' := by
            intro hm
            rw [Finset.mem_Ioo] at hm
            exact hadj' sNew (Finset.mem_insert_self sNew S) hm
          have hne_i' : i' ≠ sNew := fun h ↦ hsNew_not_S (h ▸ hi'S)
          have hne_j' : j' ≠ sNew := fun h ↦ hsNew_not_S (h ▸ hj'S)
          rcases hinv.adj_closed i' hi'S j' hj'S hij' hadj_old with hsub | ⟨hd, hex⟩
          · left
            intro x hx
            exact Finset.mem_erase.mpr ⟨fun hxs ↦ hs_not_ioo (hxs ▸ hx), hsub hx⟩
          · right
            refine ⟨hd.mono_right (Finset.erase_subset _ _), ?_⟩
            simpa [lines', hne_i', hne_j'] using hex
    · exfalso
      set o := O.min' hO
      set i := (S.filter (fun s ↦ s < o)).max' hpair.1
      set j := (S.filter (fun s ↦ o < s)).min' hpair.2
      have ho_O : o ∈ O := Finset.min'_mem O hO
      have hi_f := Finset.mem_filter.mp (Finset.max'_mem _ hpair.1)
      have hj_f := Finset.mem_filter.mp (Finset.min'_mem _ hpair.2)
      have hij : i < j := lt_trans hi_f.2 hj_f.2
      set Cint := ((lines i).intercept - (lines j).intercept) / ((j : ℝ) - (i : ℝ))
      set ξC := solveCutoff Cint
      have hξC_opt : ξC ∈ cutoffOptSol q Cint A := hsolve Cint hCpos
      have hzC_eq : cutoffObj q Cint A ξC = gOpt q A Cint :=
        ((mem_cutoffOptSol_iff_eq_cutoffOptVal hCpos.le q A ξC).mp hξC_opt).trans
          (gOpt_apply ..).symm
      obtain ⟨_, _, _, hsup⟩ :=
        inter_bounds_and_supergrad hij (hinv.slope_eq i hi_f.1) (hinv.slope_eq j hj_f.1)
          (hinv.upper i hi_f.1) (hinv.upper j hj_f.1)
          (hinv.touch_nonneg i hi_f.1) (hinv.touch_nonneg j hj_f.1)
          (hinv.touch_eq i hi_f.1) (hinv.touch_eq j hj_f.1)
      have hlt_g : gOpt q A Cint < (lines i).eval Cint :=
        lt_of_le_of_ne (hinv.upper i hi_f.1 Cint hCpos.le) (by rw [← hzC_eq]; exact hz_eq)
      obtain ⟨hi_lt_s, hs_lt_j⟩ := hsup ξC hξC_opt hlt_g
      have hadj_ij : ∀ k ∈ S, ¬ (i < k ∧ k < j) := by
        intro k hk ⟨hik, hkj⟩
        rcases lt_trichotomy k o with hko | rfl | hok
        · exact not_le_of_gt hik (Finset.le_max' _ k (Finset.mem_filter.mpr ⟨hk, hko⟩))
        · exact Finset.disjoint_left.mp hinv.disj hk ho_O
        · exact not_le_of_gt hkj (Finset.min'_le _ k (Finset.mem_filter.mpr ⟨hk, hok⟩))
      rcases hinv.adj_closed i hi_f.1 j hj_f.1 hij hadj_ij with hsub | ⟨hd, _⟩
      · exact hs_mem (hsub (Finset.mem_Ioo.mpr ⟨hi_lt_s, hs_lt_j⟩))
      · exact Finset.disjoint_left.mp hd (Finset.mem_Ioo.mpr ⟨hi_f.2, hj_f.2⟩) ho_O
    · set o := O.min' hO
      set i := (S.filter (fun s ↦ s < o)).max' hpair.1
      set j := (S.filter (fun s ↦ o < s)).min' hpair.2
      have ho_O : o ∈ O := Finset.min'_mem O hO
      have hi_f := Finset.mem_filter.mp (Finset.max'_mem _ hpair.1)
      have hj_f := Finset.mem_filter.mp (Finset.min'_mem _ hpair.2)
      have hij : i < j := lt_trans hi_f.2 hj_f.2
      have ho_ioo : o ∈ Finset.Ioo i j := Finset.mem_Ioo.mpr ⟨hi_f.2, hj_f.2⟩
      have hssub : O \ Finset.Ioo i j ⊂ O :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦ by
          have : o ∈ O \ Finset.Ioo i j := heq.symm ▸ ho_O
          exact (Finset.mem_sdiff.mp this).2 ho_ioo⟩
      obtain ⟨hCl_le, _, heval_ij, _⟩ :=
        inter_bounds_and_supergrad hij (hinv.slope_eq i hi_f.1) (hinv.slope_eq j hj_f.1)
          (hinv.upper i hi_f.1) (hinv.upper j hj_f.1)
          (hinv.touch_nonneg i hi_f.1) (hinv.touch_nonneg j hj_f.1)
          (hinv.touch_eq i hi_f.1) (hinv.touch_eq j hj_f.1)
      set Cint := ((lines i).intercept - (lines j).intercept) / ((j : ℝ) - (i : ℝ))
      have hCint0 : Cint = 0 :=
        le_antisymm (not_lt.mp hCpos) ((hinv.touch_nonneg j hj_f.1).trans hCl_le)
      have htj0 : (lines j).touchCutoff = 0 :=
        le_antisymm (hCl_le.trans hCint0.le) (hinv.touch_nonneg j hj_f.1)
      have hg0 : gOpt q A 0 = (lines i).eval 0 := by
        have ht := hinv.touch_eq j hj_f.1
        rw [htj0] at ht
        rw [ht, ← hCint0, heval_ij]
      refine ih (O \ Finset.Ioo i j) hssub S lines calls ?_
      refine
        { mem_zero := hinv.mem_zero
          mem_top := hinv.mem_top
          sub_range := hinv.sub_range
          open_sub := Finset.sdiff_subset.trans hinv.open_sub
          disj := hinv.disj.mono_right Finset.sdiff_subset
          slope_eq := hinv.slope_eq
          upper := hinv.upper
          bary_upper := hinv.bary_upper
          touch_nonneg := hinv.touch_nonneg
          touch_eq := hinv.touch_eq
          touch_top := hinv.touch_top
          const_zero := hinv.const_zero
          adj_closed := fun i' hi' j' hj' hij' hadj' ↦ ?_ }
      by_cases h_same : i' = i ∧ j' = j
      · rcases h_same with ⟨rfl, rfl⟩
        exact Or.inr ⟨Finset.disjoint_sdiff, 0, le_rfl, by simpa [hCint0] using heval_ij, hg0⟩
      · have hadj_ij : ∀ k ∈ S, ¬ (i < k ∧ k < j) := by
          intro k hk ⟨hik, hkj⟩
          rcases lt_trichotomy k o with hko | rfl | hok
          · exact not_le_of_gt hik (Finset.le_max' _ k (Finset.mem_filter.mpr ⟨hk, hko⟩))
          · exact Finset.disjoint_left.mp hinv.disj hk ho_O
          · exact not_le_of_gt hkj (Finset.min'_le _ k (Finset.mem_filter.mpr ⟨hk, hok⟩))
        have hdisj_ioo : Disjoint (Finset.Ioo i' j') (Finset.Ioo i j) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_Ioo] at hx1 hx2
          rcases lt_trichotomy i' i with hlt | rfl | hgt
          · have : j' ≤ i := by
              by_contra hg; push Not at hg; exact hadj' i hi_f.1 ⟨hlt, by omega⟩
            omega
          · have hj'_ne : j' ≠ j := fun h ↦ h_same ⟨rfl, h⟩
            rcases lt_or_gt_of_ne hj'_ne with hjlt | hjgt
            · exact hadj_ij j' hj' ⟨hij', hjlt⟩
            · exact hadj' j hj_f.1 ⟨hij, hjgt⟩
          · have : j ≤ i' := by
              by_contra hg; push Not at hg; exact hadj_ij i' hi' ⟨hgt, by omega⟩
            omega
        rcases hinv.adj_closed i' hi' j' hj' hij' hadj' with hsub | ⟨hd, hex⟩
        · exact Or.inl fun x hx ↦
            Finset.mem_sdiff.mpr ⟨hsub hx, Finset.disjoint_left.mp hdisj_ioo hx⟩
        · exact Or.inr ⟨hd.mono_right Finset.sdiff_subset, hex⟩
    · exfalso
      have ho_ico := Finset.mem_Ico.mp (hinv.open_sub (Finset.min'_mem O hO))
      exact hpair ⟨⟨0, Finset.mem_filter.mpr ⟨hinv.mem_zero, by omega⟩⟩,
        ⟨A.card - 1, Finset.mem_filter.mpr ⟨hinv.mem_top, by omega⟩⟩⟩

private lemma calAllC_init_loopInv {q : ℝ} (hq : 0 < q) {A : Finset X} (hA : A.Nonempty)
    (hcard1 : ¬ A.card ≤ 1) {xiInf : X} (hxiInf : xiInf ∈ optSol q A) :
    let a₁ : X := hA.choose
    let z0 : ℝ := barycenterObj q A xiInf
    let L0 : TangentLine X :=
      { intercept := z0, slope := 0, touchCutoff := z0, barycenter := xiInf }
    let Ln1 : TangentLine X :=
      { intercept := 0, slope := A.card - 1, touchCutoff := 0, barycenter := a₁ }
    let initLines : ℕ → TangentLine X := fun s ↦ if s = 0 then L0 else Ln1
    LoopInv q A {0, A.card - 1} (Finset.Ico 1 (A.card - 1)) initLines := by
  have _ : Nonempty X := ⟨hA.choose⟩
  intro a₁ z0 L0 Ln1 initLines
  have ha₁A : a₁ ∈ A := hA.choose_spec
  have hz0_nn : 0 ≤ z0 := barycenterObj_nonneg q A xiInf
  have hz0_eq : z0 = optVal q A := (mem_optSol_iff_eq_optVal q A xiInf).mp hxiInf
  have htop_ne0 : A.card - 1 ≠ 0 := by omega
  have hg0_val : gOpt q A 0 = 0 :=
    le_antisymm
      (by
        rw [gOpt_apply]
        exact (cutoffOptVal_le_cutoffObj le_rfl q A a₁).trans
          (by simpa using cutoffObj_le_card_mul q 0 A a₁))
      (by
        rw [gOpt_apply, cutoffOptVal_def]
        exact le_ciInf fun x ↦ cutoffObj_nonneg le_rfl q A x)
  have hconst_ge : ∀ C' : ℝ, z0 ≤ C' → gOpt q A C' = z0 := by
    intro C' hC'
    have hC'_nn : 0 ≤ C' := hz0_nn.trans hC'
    rw [gOpt_apply]
    refine le_antisymm ((cutoffOptVal_le_optVal hC'_nn q A).trans_eq hz0_eq.symm) ?_
    rw [cutoffOptVal_def]
    refine le_ciInf fun x ↦ ?_
    by_cases hall : ∀ a ∈ A, dist x a ^ q ≤ C'
    · have heq : cutoffObj q C' A x = barycenterObj q A x := by
        rw [cutoffObj_def, barycenterObj_def]
        exact Finset.sum_congr rfl fun a ha ↦ min_eq_left (hall a ha)
      rw [heq, hz0_eq]
      exact optVal_le_barycenterObj q A x
    · push Not at hall
      obtain ⟨a₀, ha₀A, hgt⟩ := hall
      have hterm : C' ≤ min (dist x a₀ ^ q) C' := le_min hgt.le le_rfl
      have hsum : min (dist x a₀ ^ q) C' ≤ cutoffObj q C' A x := by
        rw [cutoffObj_def]
        exact Finset.single_le_sum (f := fun b ↦ min (dist x b ^ q) C')
          (fun b _ ↦ le_min (Real.rpow_nonneg dist_nonneg q) hC'_nn) ha₀A
      linarith
  refine
    { mem_zero := by simp
      mem_top := by simp
      sub_range := fun s hs ↦ by
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · omega
        · rw [Finset.mem_singleton.mp hs']
      open_sub := Finset.Subset.rfl
      disj := by
        rw [Finset.disjoint_left]
        intro s hs hm
        rw [Finset.mem_Ico] at hm
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · omega
        · have := Finset.mem_singleton.mp hs'; omega
      slope_eq := fun s hs ↦ by
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · simp [initLines, L0]
        · rw [Finset.mem_singleton.mp hs']
          simp [initLines, htop_ne0, Ln1]
      upper := fun s hs C' hC' ↦ by
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · simp only [initLines, ↓reduceIte, L0, TangentLine.eval_apply, CharP.cast_eq_zero,
            zero_mul, add_zero]
          rw [gOpt_apply]
          exact (cutoffOptVal_le_optVal hC' q A).trans_eq hz0_eq.symm
        · rw [Finset.mem_singleton.mp hs']
          simp only [initLines, htop_ne0, ↓reduceIte, Ln1, TangentLine.eval_apply, zero_add]
          rw [Nat.cast_sub hA.card_pos, Nat.cast_one, gOpt_apply]
          exact cutoffOptVal_le_pred_card_mul hq hC' hA
      bary_upper := fun s hs C' hC' ↦ by
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · simp only [initLines, ↓reduceIte, L0, TangentLine.eval_apply, CharP.cast_eq_zero,
            zero_mul, add_zero]
          exact cutoffObj_le_barycenterObj q C' A xiInf
        · rw [Finset.mem_singleton.mp hs']
          simp only [initLines, htop_ne0, ↓reduceIte, Ln1, TangentLine.eval_apply, zero_add]
          rw [Nat.cast_sub hA.card_pos, Nat.cast_one]
          exact cutoffObj_mem_le_pred_card_mul hq hC' ha₁A
      touch_nonneg := fun s hs ↦ by
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · simp [initLines, L0, hz0_nn]
        · rw [Finset.mem_singleton.mp hs']
          simp [initLines, htop_ne0, Ln1]
      touch_eq := fun s hs ↦ by
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · simp only [initLines, ↓reduceIte, L0, TangentLine.eval_apply, CharP.cast_eq_zero,
            zero_mul, add_zero]
          exact hconst_ge z0 le_rfl
        · rw [Finset.mem_singleton.mp hs']
          simp only [initLines, htop_ne0, ↓reduceIte, Ln1, TangentLine.eval_apply, mul_zero,
            add_zero]
          exact hg0_val
      touch_top := by simp [initLines, htop_ne0, Ln1]
      const_zero := fun C' hC' ↦ by
        simp only [initLines, ↓reduceIte, L0, TangentLine.eval_apply, CharP.cast_eq_zero,
          zero_mul, add_zero] at hC' ⊢
        exact hconst_ge C' hC'
      adj_closed := fun i hi j hj hij _ ↦ ?_ }
  have hi0 : i = 0 := by
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · rfl
    · have hi_eq := Finset.mem_singleton.mp hi'
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · omega
      · have hj_eq := Finset.mem_singleton.mp hj'
        omega
  have hj_top : j = A.card - 1 := by
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · omega
    · exact Finset.mem_singleton.mp hj'
  subst hi0 hj_top
  left
  intro x hx
  rw [Finset.mem_Ioo] at hx
  exact Finset.mem_Ico.mpr ⟨by omega, hx.2⟩

/-- Theorem 31 (`MSS_Location_problems.tex:L1261`): given an optimal solution `xiInf` of
$\mathrm{Bar}(\mathcal{A})$ and a single-$C$ cutoff solver `solveCutoff`, Algorithm 4 (`calAllC`)
computes the exact function $g(C) = \mathcal{Z}_C^*(\mathcal{A})$ for all $C \ge 0$ using at most
$\max\{1, n - 1\}$ solver calls (hence $\mathcal{O}(n \cdot h_C(n))$ time). -/
theorem calAllC_correct_and_solverCalls_le {q : ℝ} (hq : 0 < q) {A : Finset X} (hA : A.Nonempty)
    {xiInf : X} (hxiInf : xiInf ∈ optSol q A) (solveCutoff : ℝ → X)
    (hsolve : ∀ C : ℝ, 0 < C → solveCutoff C ∈ cutoffOptSol q C A) :
    (calAllC q hA xiInf solveCutoff).solverCalls ≤ max 1 (A.card - 1) ∧
      ∀ C : ℝ, 0 ≤ C → (calAllC q hA xiInf solveCutoff).evalG C = gOpt q A C := by
  have _ : Nonempty X := ⟨hA.choose⟩
  unfold calAllC
  split_ifs with hcard1
  · have hcard_eq1 : A.card = 1 := le_antisymm hcard1 (Nat.succ_le_of_lt hA.card_pos)
    obtain ⟨a₀, ha₀_eq⟩ := Finset.card_eq_one.mp hcard_eq1
    refine ⟨by simp, fun C hC ↦ ?_⟩
    simp only [CalAllCOutput.evalG, Finset.singleton_nonempty, ↓reduceDIte, Finset.inf'_singleton,
      TangentLine.eval_apply, hcard_eq1, Nat.sub_self, CharP.cast_eq_zero, zero_mul, zero_add]
    symm
    refine le_antisymm ?_
      (by rw [gOpt_apply, cutoffOptVal_def]; exact le_ciInf fun x ↦ cutoffObj_nonneg hC q A x)
    calc
      gOpt q A C ≤ cutoffObj q C A a₀ := by
        rw [gOpt_apply]; exact cutoffOptVal_le_cutoffObj hC q A a₀
      _ = 0 := by simp [cutoffObj_def, ha₀_eq, Real.zero_rpow hq.ne', hC]
  · push Not at hcard1
    dsimp only
    set a₁ : X := hA.choose
    set z0 : ℝ := barycenterObj q A xiInf
    set L0 : TangentLine X :=
      { intercept := z0, slope := 0, touchCutoff := z0, barycenter := xiInf }
    set Ln1 : TangentLine X :=
      { intercept := 0, slope := A.card - 1, touchCutoff := 0, barycenter := a₁ }
    set initLines : ℕ → TangentLine X := fun s ↦ if s = 0 then L0 else Ln1
    have hcalls :=
      calAllCLoop_calls_add_le q A solveCutoff (Finset.Ico 1 (A.card - 1)) {0, A.card - 1}
        initLines 1
    rw [Nat.card_Ico] at hcalls
    have hinit := calAllC_init_loopInv hq hA (not_le.mpr hcard1) hxiInf
    have hloop := calAllCLoop_loopInv hA solveCutoff hsolve _ _ _ 1 hinit
    refine ⟨by omega, fun C hC ↦ ?_⟩
    exact (gOpt_eq_evalG_of_empty_open hA solveCutoff hsolve hloop hC).symm

/-- Exactness of Algorithm 4's explicit kink-point list and segment-wise optimal barycenters
(`MSS_Location_problems.tex:L1211-1259`, Algorithm 4 lines 19–24 and Theorem 31):
* Every computed kink $(C_i, y_i) = \text{`out.kinks i`}$ ($i \in \text{`out.slopes`}$) satisfies
  $0 \le C_i$ and $y_i = g(C_i)$, with `(out.kinks (n - 1)) = (0, 0)`.
* On $[C_0, \infty)$, $g(C) = l_0(C)$ and `(out.lines 0).barycenter ∈ cutoffOptSol q C A`.
* For every adjacent pair $i < j$ in `out.slopes`, $C_j \le C_i$, and for every
  $C \in [C_j, C_i]$, $g(C) = l_j(C)$ and `(out.lines j).barycenter ∈ cutoffOptSol q C A`. -/
theorem calAllC_kinks_and_segments_correct {q : ℝ} (hq : 0 < q) {A : Finset X} (hA : A.Nonempty)
    {xiInf : X} (hxiInf : xiInf ∈ optSol q A) (solveCutoff : ℝ → X)
    (hsolve : ∀ C : ℝ, 0 < C → solveCutoff C ∈ cutoffOptSol q C A) :
    let out := calAllC q hA xiInf solveCutoff
    0 ∈ out.slopes ∧
      A.card - 1 ∈ out.slopes ∧
      out.kinks (A.card - 1) = (0, 0) ∧
      (∀ i ∈ out.slopes,
        0 ≤ (out.kinks i).1 ∧ (out.kinks i).2 = gOpt q A (out.kinks i).1) ∧
      (∀ C : ℝ, (out.kinks 0).1 ≤ C →
        gOpt q A C = (out.lines 0).eval C ∧
          (out.lines 0).barycenter ∈ cutoffOptSol q C A) ∧
      (∀ i ∈ out.slopes, ∀ j ∈ out.slopes, i < j → (∀ k ∈ out.slopes, ¬ (i < k ∧ k < j)) →
        (out.kinks j).1 ≤ (out.kinks i).1 ∧
          ∀ C ∈ Icc (out.kinks j).1 (out.kinks i).1,
            gOpt q A C = (out.lines j).eval C ∧
              (out.lines j).barycenter ∈ cutoffOptSol q C A) := by
  have _ : Nonempty X := ⟨hA.choose⟩
  intro out
  by_cases hcard1 : A.card ≤ 1
  · have hcard_eq1 : A.card = 1 := le_antisymm hcard1 (Nat.succ_le_of_lt hA.card_pos)
    obtain ⟨a₀, ha₀_eq⟩ := Finset.card_eq_one.mp hcard_eq1
    have hout_eq : out =
        { slopes := {0}
          lines := fun _ ↦
            { intercept := 0, slope := A.card - 1, touchCutoff := 0, barycenter := hA.choose }
          kinks := fun _ ↦ (0, 0)
          solverCalls := 1 } := by
      simp [out, calAllC, hcard1]
    have hg_zero : ∀ C : ℝ, 0 ≤ C → gOpt q A C = 0 := fun C hC ↦
      le_antisymm
        (by
          rw [gOpt_apply]
          exact (cutoffOptVal_le_cutoffObj hC q A a₀).trans
            (by simp [cutoffObj_def, ha₀_eq, Real.zero_rpow hq.ne', hC]))
        (by
          rw [gOpt_apply, cutoffOptVal_def]
          exact le_ciInf fun x ↦ cutoffObj_nonneg hC q A x)
    have ha₀_eq_choose : hA.choose = a₀ := by
      simpa [ha₀_eq] using hA.choose_spec
    rw [hout_eq]
    refine ⟨by simp, by simp [hcard_eq1], rfl, ?_, ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_singleton] at hi
      subst hi
      simpa using (hg_zero 0 le_rfl).symm
    · intro C hC
      simp only [TangentLine.eval_apply, hcard_eq1, Nat.sub_self, CharP.cast_eq_zero, zero_mul,
        add_zero]
      have hC0 : 0 ≤ C := by simpa using hC
      refine ⟨hg_zero C hC0, ?_⟩
      rw [mem_cutoffOptSol_iff_eq_cutoffOptVal hC0 q A, ← gOpt_apply, hg_zero C hC0, ha₀_eq_choose]
      simp [cutoffObj_def, ha₀_eq, Real.zero_rpow hq.ne', hC0]
    · intro i hi j hj hij
      simp only [Finset.mem_singleton] at hi hj
      omega
  · have hcard1_not : ¬ A.card ≤ 1 := hcard1
    have hinit := calAllC_init_loopInv hq hA hcard1_not hxiInf
    have hloop := calAllCLoop_loopInv hA solveCutoff hsolve _ _ _ 1 hinit
    set res := calAllCLoop q A solveCutoff {0, A.card - 1} (Finset.Ico 1 (A.card - 1))
      (fun s ↦ if s = 0 then
        { intercept := barycenterObj q A xiInf, slope := 0,
          touchCutoff := barycenterObj q A xiInf, barycenter := xiInf }
        else { intercept := 0, slope := A.card - 1, touchCutoff := 0, barycenter := hA.choose }) 1
    have hout_slopes : out.slopes = res.slopes := by
      simp [out, calAllC, hcard1_not, res]
    have hout_lines : out.lines = res.lines := by
      simp [out, calAllC, hcard1_not, res]
    have hout_kinks : out.kinks = computeKinks A.card res.slopes res.lines := by
      simp [out, calAllC, hcard1_not, res]
    change LoopInv q A res.slopes ∅ res.lines at hloop
    have hkink_top : out.kinks (A.card - 1) = (0, 0) := by
      rw [hout_kinks, computeKinks]
      split_ifs with h
      · rfl
      · exact absurd rfl h
    have hkink_adj : ∀ {i j : ℕ}, i ∈ res.slopes → j ∈ res.slopes → i < j →
        (∀ k ∈ res.slopes, ¬ (i < k ∧ k < j)) →
        (out.kinks i).2 = (res.lines i).eval (out.kinks i).1 ∧
          (res.lines j).touchCutoff ≤ (out.kinks i).1 ∧
          (out.kinks i).1 ≤ (res.lines i).touchCutoff ∧
          0 ≤ (out.kinks i).1 ∧
          (res.lines i).eval (out.kinks i).1 = (res.lines j).eval (out.kinks i).1 ∧
          (out.kinks i).2 = gOpt q A (out.kinks i).1 := by
      intro i j hi hj hij hadj
      have hi_lt_top : i < A.card - 1 := lt_of_lt_of_le hij (hloop.sub_range j hj)
      have hi_ne : i ≠ A.card - 1 := hi_lt_top.ne
      set S_above := res.slopes.filter (fun k ↦ i < k)
      have hSa_ne : S_above.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, hij⟩⟩
      have hmin_eq : S_above.min' hSa_ne = j := by
        refine le_antisymm (Finset.min'_le S_above j (Finset.mem_filter.mpr ⟨hj, hij⟩)) ?_
        have hm := Finset.mem_filter.mp (Finset.min'_mem S_above hSa_ne)
        by_contra hlt
        push Not at hlt
        exact hadj _ hm.1 ⟨hm.2, hlt⟩
      have hkd : out.kinks i =
          (((res.lines i).intercept - (res.lines j).intercept) / ((j : ℝ) - (i : ℝ)),
            (res.lines i).eval
              (((res.lines i).intercept - (res.lines j).intercept) / ((j : ℝ) - (i : ℝ)))) := by
        rw [hout_kinks, computeKinks]
        split_ifs with h1
        · exact absurd h1 hi_ne
        · dsimp only
          split_ifs with h2
          · rw [hmin_eq]
          · exact absurd hSa_ne h2
      obtain ⟨h1, h2, h3, h4, h5⟩ := adj_inter_exact hA solveCutoff hsolve hloop hi hj hij hadj
      have hkd1 : (out.kinks i).1 =
          ((res.lines i).intercept - (res.lines j).intercept) / ((j : ℝ) - (i : ℝ)) := by
        rw [hkd]
      have hkd2 : (out.kinks i).2 = (res.lines i).eval (out.kinks i).1 := by
        rw [hkd]
      rw [← hkd1] at h1 h2 h3 h4 h5
      exact ⟨hkd2, h1, h2, h3, h4, hkd2.trans h5.symm⟩
    have hkink_prop : ∀ i ∈ out.slopes,
        0 ≤ (out.kinks i).1 ∧ (out.kinks i).2 = gOpt q A (out.kinks i).1 := by
      intro i hi
      rw [hout_slopes] at hi
      by_cases hi_top : i = A.card - 1
      · subst hi_top
        rw [hkink_top]
        have ht := hloop.touch_eq (A.card - 1) hloop.mem_top
        rw [hloop.touch_top.1, TangentLine.eval_apply, hloop.touch_top.2, mul_zero, add_zero] at ht
        exact ⟨le_rfl, ht.symm⟩
      · have hi_lt_top : i < A.card - 1 := lt_of_le_of_ne (hloop.sub_range i hi) hi_top
        let S_above := res.slopes.filter (fun k ↦ i < k)
        have hSa_ne : S_above.Nonempty :=
          ⟨A.card - 1, Finset.mem_filter.mpr ⟨hloop.mem_top, hi_lt_top⟩⟩
        let j := S_above.min' hSa_ne
        have hj_mem := Finset.mem_filter.mp (Finset.min'_mem S_above hSa_ne)
        have hadj : ∀ k ∈ res.slopes, ¬ (i < k ∧ k < j) := by
          intro k hk ⟨hik, hkj⟩
          exact not_le_of_gt hkj (Finset.min'_le S_above k (Finset.mem_filter.mpr ⟨hk, hik⟩))
        obtain ⟨_, _, _, h3, _, h5⟩ := hkink_adj hi hj_mem.1 hj_mem.2 hadj
        exact ⟨h3, h5⟩
    have hkink_touch_le : ∀ {j : ℕ}, j ∈ res.slopes →
        (out.kinks j).1 ≤ (res.lines j).touchCutoff := by
      intro j hj
      by_cases hj_top : j = A.card - 1
      · subst hj_top
        rw [hkink_top, hloop.touch_top.1]
      · have hj_lt_top : j < A.card - 1 := lt_of_le_of_ne (hloop.sub_range j hj) hj_top
        let S_above := res.slopes.filter (fun k ↦ j < k)
        have hSa_ne : S_above.Nonempty :=
          ⟨A.card - 1, Finset.mem_filter.mpr ⟨hloop.mem_top, hj_lt_top⟩⟩
        let k := S_above.min' hSa_ne
        have hk_mem := Finset.mem_filter.mp (Finset.min'_mem S_above hSa_ne)
        have hadj : ∀ m ∈ res.slopes, ¬ (j < m ∧ m < k) := by
          intro m hm ⟨hjm, hmk⟩
          exact not_le_of_gt hmk (Finset.min'_le S_above m (Finset.mem_filter.mpr ⟨hm, hjm⟩))
        obtain ⟨_, _, h2, _, _, _⟩ := hkink_adj hj hk_mem.1 hk_mem.2 hadj
        exact h2
    refine ⟨hout_slopes ▸ hloop.mem_zero, hout_slopes ▸ hloop.mem_top, hkink_top, hkink_prop,
      ?_, ?_⟩
    · intro C hC_ge
      obtain ⟨h0_nn, _⟩ := hkink_prop 0 (hout_slopes ▸ hloop.mem_zero)
      have hC_nn : 0 ≤ C := h0_nn.trans hC_ge
      have h0_lt_top : 0 < A.card - 1 := by omega
      let S_above0 := res.slopes.filter (fun k ↦ 0 < k)
      have hSa0_ne : S_above0.Nonempty :=
        ⟨A.card - 1, Finset.mem_filter.mpr ⟨hloop.mem_top, h0_lt_top⟩⟩
      let j0 := S_above0.min' hSa0_ne
      have hj0_mem := Finset.mem_filter.mp (Finset.min'_mem S_above0 hSa0_ne)
      have hadj0 : ∀ k ∈ res.slopes, ¬ (0 < k ∧ k < j0) := by
        intro k hk ⟨h0k, hkj⟩
        exact not_le_of_gt hkj (Finset.min'_le S_above0 k (Finset.mem_filter.mpr ⟨hk, h0k⟩))
      obtain ⟨hkd0, _, _, _, _, h0_g⟩ := hkink_adj hloop.mem_zero hj0_mem.1 hj0_mem.2 hadj0
      have hC0_eval : (res.lines 0).eval (out.kinks 0).1 = (res.lines 0).eval C := by
        simp only [TangentLine.eval_apply, hloop.slope_eq 0 hloop.mem_zero, CharP.cast_eq_zero,
          zero_mul, add_zero]
      have hg_C0 : gOpt q A (out.kinks 0).1 = (res.lines 0).eval (out.kinks 0).1 :=
        h0_g.symm.trans hkd0
      obtain ⟨_, hmono_g, _⟩ := gOpt_continuousOn_monotoneOn_concaveOn q A
      have hg_eq : gOpt q A C = (out.lines 0).eval C := by
        rw [hout_lines]
        refine le_antisymm (hloop.upper 0 hloop.mem_zero C hC_nn) ?_
        calc
          (res.lines 0).eval C = (res.lines 0).eval (out.kinks 0).1 := hC0_eval.symm
          _ = gOpt q A (out.kinks 0).1 := hg_C0.symm
          _ ≤ gOpt q A C := hmono_g (mem_Ici.mpr h0_nn) (mem_Ici.mpr hC_nn) hC_ge
      refine ⟨hg_eq, ?_⟩
      rw [mem_cutoffOptSol_iff_eq_cutoffOptVal hC_nn q A, ← gOpt_apply, hg_eq]
      exact le_antisymm (by rw [hout_lines]; exact hloop.bary_upper 0 hloop.mem_zero C hC_nn)
        (by rw [← hg_eq, gOpt_apply]; exact cutoffOptVal_le_cutoffObj hC_nn q A _)
    · intro i hi j hj hij hadj
      rw [hout_slopes] at hi hj hadj
      obtain ⟨hkdi, h1, _, _, h4, h5⟩ := hkink_adj hi hj hij hadj
      have hCj_le_touch : (out.kinks j).1 ≤ (res.lines j).touchCutoff := hkink_touch_le hj
      have hCj_le_Ci : (out.kinks j).1 ≤ (out.kinks i).1 := hCj_le_touch.trans h1
      refine ⟨hCj_le_Ci, fun C hC_mem ↦ ?_⟩
      obtain ⟨hCj_nn, hCj_eq⟩ := hkink_prop j (hout_slopes ▸ hj)
      have hC_nn : 0 ≤ C := hCj_nn.trans hC_mem.1
      have hCi_nn : 0 ≤ (out.kinks i).1 := hCj_nn.trans hCj_le_Ci
      have hCj_eval : gOpt q A (out.kinks j).1 = (res.lines j).eval (out.kinks j).1 := by
        by_cases hj_top : j = A.card - 1
        · subst hj_top
          rw [hkink_top]
          have ht := hloop.touch_eq (A.card - 1) hloop.mem_top
          rwa [hloop.touch_top.1] at ht
        · have hj_lt_top : j < A.card - 1 := lt_of_le_of_ne (hloop.sub_range j hj) hj_top
          let S_above := res.slopes.filter (fun k ↦ j < k)
          have hSa_ne : S_above.Nonempty :=
            ⟨A.card - 1, Finset.mem_filter.mpr ⟨hloop.mem_top, hj_lt_top⟩⟩
          let k := S_above.min' hSa_ne
          have hk_mem := Finset.mem_filter.mp (Finset.min'_mem S_above hSa_ne)
          have hadj_jk : ∀ m ∈ res.slopes, ¬ (j < m ∧ m < k) := by
            intro m hm ⟨hjm, hmk⟩
            exact not_le_of_gt hmk (Finset.min'_le S_above m (Finset.mem_filter.mpr ⟨hm, hjm⟩))
          obtain ⟨hkdj, _, _, _, _, hj_g⟩ := hkink_adj hj hk_mem.1 hk_mem.2 hadj_jk
          exact hj_g.symm.trans hkdj
      have hCi_eval : gOpt q A (out.kinks i).1 = (res.lines j).eval (out.kinks i).1 :=
        h5.symm.trans (hkdi.trans h4)
      obtain ⟨_, _, hconc_g⟩ := gOpt_continuousOn_monotoneOn_concaveOn q A
      have hg_eq : gOpt q A C = (out.lines j).eval C := by
        rw [hout_lines]
        refine le_antisymm (hloop.upper j hj C hC_nn) ?_
        rcases eq_or_lt_of_le hCj_le_Ci with h_eq | h_lt
        · have hC_eq : C = (out.kinks j).1 := le_antisymm (hC_mem.2.trans h_eq.symm.le) hC_mem.1
          rw [hC_eq, hCj_eval]
        · have hspan : 0 < (out.kinks i).1 - (out.kinks j).1 := sub_pos.mpr h_lt
          let θ : ℝ := (C - (out.kinks j).1) / ((out.kinks i).1 - (out.kinks j).1)
          have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hC_mem.1) hspan.le
          have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hspan).mpr (by linarith [hC_mem.2]))
          have hcomb_C : (1 - θ) * (out.kinks j).1 + θ * (out.kinks i).1 = C := by
            dsimp [θ]; field_simp [hspan.ne']; ring
          have hconc_step := hconc_g.2 (mem_Ici.mpr hCj_nn) (mem_Ici.mpr hCi_nn) hθ1 hθ0 (by ring)
          simp only [smul_eq_mul, hcomb_C, hCj_eval, hCi_eval] at hconc_step
          have haff : (1 - θ) * (res.lines j).eval (out.kinks j).1 +
              θ * (res.lines j).eval (out.kinks i).1 = (res.lines j).eval C := by
            simp only [TangentLine.eval_apply]
            calc
              (1 - θ) * ((res.lines j).intercept + (res.lines j).slope * (out.kinks j).1) +
                  θ * ((res.lines j).intercept + (res.lines j).slope * (out.kinks i).1) =
                (res.lines j).intercept +
                  (res.lines j).slope * ((1 - θ) * (out.kinks j).1 + θ * (out.kinks i).1) := by
                  ring
              _ = (res.lines j).intercept + (res.lines j).slope * C := by rw [hcomb_C]
          linarith
      refine ⟨hg_eq, ?_⟩
      rw [mem_cutoffOptSol_iff_eq_cutoffOptVal hC_nn q A, ← gOpt_apply, hg_eq]
      exact le_antisymm (by rw [hout_lines]; exact hloop.bary_upper j hj C hC_nn)
        (by rw [← hg_eq, gOpt_apply]; exact cutoffOptVal_le_cutoffObj hC_nn q A _)

end CalAllC

end Papers.arxiv_2203_00910
