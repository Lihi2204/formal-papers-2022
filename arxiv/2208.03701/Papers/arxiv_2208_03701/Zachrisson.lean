module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Zero-sum continuous-time
   Markov games with one-side stopping", arXiv:2208.03701, https://arxiv.org/abs/2208.03701.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Zachrisson Equation with Unilateral Constraints

Formalization of the Zachrisson system of ordinary differential equations with unilateral
constraints and its existence theory (Sections 3 and 5 of Averboukh, `arXiv:2208.03701`,
`th39_markov_stopping_e.tex`).

## Main declarations
* `IsaacsCondition`, `IsMarkovGameData`, `IsACOnHorizon`, `IsConstantOutsideHorizon`:
  standing assumptions `(H1)`–`(H4)` and regularity classes (`\label{sect:main_result}`).
* `zachrissonHamiltonian`, `SolvesZachrisson`: lower Hamiltonian and solution predicate
  `(Z1)`–`(Z4)` (`def:Zachrisson`), with a.e. stability `SolvesZachrisson.ae_{u,v}_stability`.
* `gridTime`, `approxOde`, `approxSol`, `approxSol_bound`, `approxOde_lipschitz`,
  `approxSol_lipschitz`, `approxSol_u_stability`, `approxSol_v_stability`,
  `exists_solvesZachrisson`: backward Picard–Lindelöf approximations and Theorem 3.3 existence.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2208_03701

/-! ### 1. Standing Assumptions, Regularity Classes & Zachrisson Hamiltonian -/

/-- Isaacs minimax saddle-point condition `(H4)` for the running Hamiltonian on `[0, T]`. -/
@[expose] def IsaacsCondition {S U V : Type*} [Fintype S]
    (Q : ℝ → U → V → Matrix S S ℝ) (h : ℝ → S → U → V → ℝ) (T : ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, ∀ (i : S) (w : S → ℝ),
    (⨅ u : U, ⨆ v : V, (∑ j, Q t u v i j * w j + h t i u v)) =
      ⨆ v : V, ⨅ u : U, (∑ j, Q t u v i j * w j + h t i u v)

/-- Unfolding `IsaacsCondition` for `simp`. -/
@[simp] theorem isaacsCondition_iff {S U V : Type*} [Fintype S]
    (Q : ℝ → U → V → Matrix S S ℝ) (h : ℝ → S → U → V → ℝ) (T : ℝ) :
    IsaacsCondition Q h T ↔ ∀ t ∈ Set.Icc 0 T, ∀ (i : S) (w : S → ℝ),
      (⨅ u : U, ⨆ v : V, (∑ j, Q t u v i j * w j + h t i u v)) =
        ⨆ v : V, ⨅ u : U, (∑ j, Q t u v i j * w j + h t i u v) := Iff.rfl
/-- Standing game assumptions `(H1)`–`(H4)` on `[0, T]`: `Q` takes values in Markov generators,
`Q`, `g`, `h` are continuous, `g` is Lipschitz in time, and `IsaacsCondition Q h T` holds. -/
@[expose] def IsMarkovGameData {S U V : Type*} [Fintype S] [TopologicalSpace U]
    [TopologicalSpace V] (Q : ℝ → U → V → Matrix S S ℝ) (g : ℝ → S → ℝ)
    (h : ℝ → S → U → V → ℝ) (T : ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, ∀ u v, (Q t u v).IsMarkovGenerator) ∧
  (∀ i j, ContinuousOn (fun p : ℝ × U × V ↦ Q p.1 p.2.1 p.2.2 i j)
    (Set.Icc 0 T ×ˢ Set.univ ×ˢ Set.univ)) ∧
  (∀ i, ContinuousOn (fun t ↦ g t i) (Set.Icc 0 T)) ∧
  (∀ i, ContinuousOn (fun p : ℝ × U × V ↦ h p.1 i p.2.1 p.2.2)
    (Set.Icc 0 T ×ˢ Set.univ ×ˢ Set.univ)) ∧
  (∃ L_g : ℝ≥0, ∀ i, LipschitzOnWith L_g (fun t ↦ g t i) (Set.Icc 0 T)) ∧
  IsaacsCondition Q h T
/-- Unfolding `IsMarkovGameData` for `simp`. -/
@[simp] theorem isMarkovGameData_iff {S U V : Type*} [Fintype S] [TopologicalSpace U]
    [TopologicalSpace V] (Q : ℝ → U → V → Matrix S S ℝ) (g : ℝ → S → ℝ)
    (h : ℝ → S → U → V → ℝ) (T : ℝ) :
    IsMarkovGameData Q g h T ↔
      (∀ t ∈ Set.Icc 0 T, ∀ u v, (Q t u v).IsMarkovGenerator) ∧
      (∀ i j, ContinuousOn (fun p : ℝ × U × V ↦ Q p.1 p.2.1 p.2.2 i j)
        (Set.Icc 0 T ×ˢ Set.univ ×ˢ Set.univ)) ∧
      (∀ i, ContinuousOn (fun t ↦ g t i) (Set.Icc 0 T)) ∧
      (∀ i, ContinuousOn (fun p : ℝ × U × V ↦ h p.1 i p.2.1 p.2.2)
        (Set.Icc 0 T ×ˢ Set.univ ×ˢ Set.univ)) ∧
      (∃ L_g : ℝ≥0, ∀ i, LipschitzOnWith L_g (fun t ↦ g t i) (Set.Icc 0 T)) ∧
      IsaacsCondition Q h T := Iff.rfl
section GameDataProj
variable {S U V : Type*} [Fintype S] [TopologicalSpace U] [TopologicalSpace V]
  {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
/-- Extract the Markov generator property of `Q t u v` from `IsMarkovGameData`. -/
theorem IsMarkovGameData.isMarkovGenerator (hData : IsMarkovGameData Q g h T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (u : U) (v : V) : (Q t u v).IsMarkovGenerator := hData.1 t ht u v
/-- Extract joint continuity of `Q` from `IsMarkovGameData`. -/
theorem IsMarkovGameData.continuousOn_Q (hData : IsMarkovGameData Q g h T) (i j : S) :
    ContinuousOn (fun p : ℝ × U × V ↦ Q p.1 p.2.1 p.2.2 i j)
      (Set.Icc 0 T ×ˢ Set.univ ×ˢ Set.univ) := hData.2.1 i j
/-- Extract time-continuity of `g` from `IsMarkovGameData`. -/
theorem IsMarkovGameData.continuousOn_g (hData : IsMarkovGameData Q g h T) (i : S) :
    ContinuousOn (fun t ↦ g t i) (Set.Icc 0 T) := hData.2.2.1 i
/-- Extract joint continuity of `h` from `IsMarkovGameData`. -/
theorem IsMarkovGameData.continuousOn_h (hData : IsMarkovGameData Q g h T) (i : S) :
    ContinuousOn (fun p : ℝ × U × V ↦ h p.1 i p.2.1 p.2.2)
      (Set.Icc 0 T ×ˢ Set.univ ×ˢ Set.univ) := hData.2.2.2.1 i
/-- Extract uniform Lipschitz continuity of `g` on `[0, T]` from `IsMarkovGameData`. -/
theorem IsMarkovGameData.lipschitzOnWith_g (hData : IsMarkovGameData Q g h T) :
    ∃ L_g : ℝ≥0, ∀ i, LipschitzOnWith L_g (fun t ↦ g t i) (Set.Icc 0 T) := hData.2.2.2.2.1
/-- Extract the Isaacs condition from `IsMarkovGameData`. -/
theorem IsMarkovGameData.isaacsCondition (hData : IsMarkovGameData Q g h T) :
    IsaacsCondition Q h T := hData.2.2.2.2.2
end GameDataProj
/-- Componentwise absolute continuity on `[0, T]` (`\mathcal{AC}` in Section 2). -/
@[expose] def IsACOnHorizon {S : Type*} (T : ℝ) (φ : ℝ → S → ℝ) : Prop :=
  ∀ i : S, AbsolutelyContinuousOnInterval (fun t ↦ φ t i) 0 T
/-- Unfolding `IsACOnHorizon` for `simp`. -/
@[simp] theorem isACOnHorizon_iff {S : Type*} (T : ℝ) (φ : ℝ → S → ℝ) :
    IsACOnHorizon T φ ↔ ∀ i : S, AbsolutelyContinuousOnInterval (fun t ↦ φ t i) 0 T := Iff.rfl
/-- Constant extension of a trajectory outside `[0, T]`. -/
@[expose] def IsConstantOutsideHorizon {S : Type*} (T : ℝ) (φ : ℝ → S → ℝ) : Prop :=
  (∀ t ≤ 0, ∀ i, φ t i = φ 0 i) ∧ (∀ t ≥ T, ∀ i, φ t i = φ T i)
/-- Unfolding `IsConstantOutsideHorizon` for `simp`. -/
@[simp] theorem isConstantOutsideHorizon_iff {S : Type*} (T : ℝ) (φ : ℝ → S → ℝ) :
    IsConstantOutsideHorizon T φ ↔
      (∀ t ≤ 0, ∀ i, φ t i = φ 0 i) ∧ (∀ t ≥ T, ∀ i, φ t i = φ T i) := Iff.rfl
/-- Lower Hamiltonian `H_i(t, w) = inf_u sup_v (∑_j Q_{i,j}(t, u, v) w_j + h(t, i, u, v))`. -/
@[expose] noncomputable def zachrissonHamiltonian {S U V : Type*} [Fintype S]
    (Q : ℝ → U → V → Matrix S S ℝ) (h : ℝ → S → U → V → ℝ)
    (_T : ℝ) (t : ℝ) (i : S) (w : S → ℝ) : ℝ :=
  ⨅ u : U, ⨆ v : V, (∑ j, Q t u v i j * w j + h t i u v)
/-- Definitional expansion of `zachrissonHamiltonian`. -/
theorem zachrissonHamiltonian_def {S U V : Type*} [Fintype S]
    (Q : ℝ → U → V → Matrix S S ℝ) (h : ℝ → S → U → V → ℝ) (T t : ℝ) (i : S) (w : S → ℝ) :
    zachrissonHamiltonian Q h T t i w = ⨅ u : U, ⨆ v : V, (∑ j, Q t u v i j * w j + h t i u v) :=
  rfl
/-- Under `IsaacsCondition`, `zachrissonHamiltonian` equals the upper `sup_v inf_u` form. -/
theorem zachrissonHamiltonian_eq_sup_inf {S U V : Type*} [Fintype S]
    {Q : ℝ → U → V → Matrix S S ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hIsaacs : IsaacsCondition Q h T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (i : S) (w : S → ℝ) :
    zachrissonHamiltonian Q h T t i w = ⨆ v : V, ⨅ u : U, (∑ j, Q t u v i j * w j + h t i u v) :=
  hIsaacs t ht i w

private lemma abs_iSup_sub_iSup_le {V : Type*} [Nonempty V] {f g : V → ℝ}
    (hf : BddAbove (Set.range f)) (hg : BddAbove (Set.range g))
    {η : ℝ} (hfg : ∀ v, |f v - g v| ≤ η) : |(⨆ v, f v) - (⨆ v, g v)| ≤ η :=
  abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add'.mpr (ciSup_le fun v ↦ by
        linarith [(abs_sub_le_iff.mp (hfg v)).1, le_ciSup hg v]),
     sub_le_iff_le_add'.mpr (ciSup_le fun v ↦ by
        linarith [(abs_sub_le_iff.mp (hfg v)).2, le_ciSup hf v])⟩
private lemma abs_iInf_sub_iInf_le {U : Type*} [Nonempty U] {f g : U → ℝ}
    (hf : BddBelow (Set.range f)) (hg : BddBelow (Set.range g))
    {η : ℝ} (hfg : ∀ u, |f u - g u| ≤ η) : |(⨅ u, f u) - (⨅ u, g u)| ≤ η :=
  abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add'.mpr (by
      have := le_ciInf fun u ↦ show (⨅ u', f u') - η ≤ g u by
        linarith [(abs_sub_le_iff.mp (hfg u)).1, ciInf_le hf u]
      linarith),
     sub_le_iff_le_add'.mpr (by
      have := le_ciInf fun u ↦ show (⨅ u', g u') - η ≤ f u by
        linarith [(abs_sub_le_iff.mp (hfg u)).2, ciInf_le hg u]
      linarith)⟩
private lemma tube_uniform_nhds {X K : Type*} [TopologicalSpace X]
    [TopologicalSpace K] [CompactSpace K] {s : Set X} {Φ : X × K → ℝ}
    (hΦ : ContinuousOn Φ (s ×ˢ Set.univ)) {x₀ : X} (hx₀ : x₀ ∈ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ nhdsWithin x₀ s, ∀ x ∈ W, ∀ y : K, |Φ (x, y) - Φ (x₀, y)| < ε := by
  have hex (y : K) : ∃ W ∈ nhdsWithin x₀ s, ∃ O ∈ 𝓝 y, ∀ p ∈ W ×ˢ O, |Φ p - Φ (x₀, y)| < ε / 2 := by
    have hmem := hΦ (x₀, y) ⟨hx₀, trivial⟩ (Metric.ball_mem_nhds _ (half_pos hε))
    rw [nhdsWithin_prod_eq, nhdsWithin_univ] at hmem
    obtain ⟨W, hW, O, hO, hsub⟩ := Filter.mem_prod_iff.mp hmem
    exact ⟨W, hW, O, hO, fun p hp ↦ hsub hp⟩
  choose W hW O hO hsub using hex
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover O (fun y _ ↦ hO y)
  refine ⟨⋂ y ∈ t, W y, (Filter.biInter_mem t.finite_toSet).mpr fun y _ ↦ hW y, fun x hx y ↦ ?_⟩
  rw [Set.mem_iInter₂] at hx
  obtain ⟨y₀, hy₀, hy_mem⟩ := Set.mem_iUnion₂.mp (ht.2 (Set.mem_univ y))
  calc |Φ (x, y) - Φ (x₀, y)|
    _ ≤ |Φ (x, y) - Φ (x₀, y₀)| + |Φ (x₀, y) - Φ (x₀, y₀)| := by
        simpa [abs_sub_comm] using abs_sub_le (Φ (x, y)) (Φ (x₀, y₀)) (Φ (x₀, y))
    _ < ε / 2 + ε / 2 := add_lt_add (hsub y₀ (x, y) (Set.mk_mem_prod (hx y₀ hy₀) hy_mem))
        (hsub y₀ (x₀, y) (Set.mk_mem_prod (mem_of_mem_nhdsWithin hx₀ (hW y₀)) hy_mem))
    _ = ε := add_halves ε

section HamiltonianBounds
variable {S U V : Type*} [Fintype S] [TopologicalSpace U] [TopologicalSpace V]
  {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}

private lemma continuous_hamiltonian_uv (hData : IsMarkovGameData Q g h T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (i : S) (w : S → ℝ) :
    Continuous (fun p : U × V ↦ ∑ j, Q t p.1 p.2 i j * w j + h t i p.1 p.2) :=
  (continuous_finsetSum _ fun j _ ↦ ((hData.continuousOn_Q i j).comp_continuous
    (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial, trivial⟩).mul
    continuous_const).add ((hData.continuousOn_h i).comp_continuous
    (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial, trivial⟩)
private lemma bddAbove_hamiltonian_v [CompactSpace V] (hData : IsMarkovGameData Q g h T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (i : S) (w : S → ℝ) (u : U) :
    BddAbove (Set.range fun v : V ↦ ∑ j, Q t u v i j * w j + h t i u v) :=
  (isCompact_range ((continuous_hamiltonian_uv hData ht i w).comp
    (continuous_const.prodMk continuous_id))).bddAbove
private lemma bddBelow_hamiltonian_u [CompactSpace U] [CompactSpace V] [Nonempty V]
    (hData : IsMarkovGameData Q g h T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (i : S) (w : S → ℝ) :
    BddBelow (Set.range fun u : U ↦ ⨆ v : V, (∑ j, Q t u v i j * w j + h t i u v)) := by
  have hc1 : Continuous (fun u : U ↦ ⨆ v : V, (∑ j, Q t u v i j * w j + h t i u v)) := by
    rw [continuous_iff_continuousAt]; intro u₀; rw [Metric.continuousAt_iff']; intro ε hε
    obtain ⟨W, hW, hW_spec⟩ := tube_uniform_nhds
      (continuous_hamiltonian_uv hData ht i w).continuousOn (Set.mem_univ u₀) (half_pos hε)
    rw [nhdsWithin_univ] at hW; filter_upwards [hW] with u hu
    exact lt_of_le_of_lt (abs_iSup_sub_iSup_le (bddAbove_hamiltonian_v hData ht i w u)
      (bddAbove_hamiltonian_v hData ht i w u₀) fun v ↦ le_of_lt (hW_spec u hu v))
      (half_lt_self hε)
  exact (isCompact_range hc1).bddBelow
private noncomputable def finSupCompact {ι α : Type*} [Fintype ι] [Nonempty ι]
    (s : Set α) (f : ι → α → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ sSup ((fun q ↦ |f i q|) '' s)
private lemma finSupCompact_spec {ι α : Type*} [Fintype ι] [Nonempty ι] [TopologicalSpace α]
    {s : Set α} (hs : IsCompact s) (hs_ne : s.Nonempty) {f : ι → α → ℝ}
    (hf : ∀ i, ContinuousOn (f i) s) :
    0 ≤ finSupCompact s f ∧ ∀ i, ∀ q ∈ s, |f i q| ≤ finSupCompact s f := by
  have hle i q hq : |f i q| ≤ finSupCompact s f :=
    (le_csSup (hs.image_of_continuousOn (hf i).norm).bddAbove ⟨q, hq, rfl⟩).trans
      (Finset.le_sup' (f := fun j : ι ↦ sSup ((fun r ↦ |f j r|) '' s)) (Finset.mem_univ i))
  obtain ⟨i₀⟩ := ‹Nonempty ι›; obtain ⟨q₀, hq₀⟩ := hs_ne
  exact ⟨(abs_nonneg _).trans (hle i₀ q₀ hq₀), hle⟩
private noncomputable def boundQ [Nonempty S] (Q : ℝ → U → V → Matrix S S ℝ) (T : ℝ) : ℝ :=
  finSupCompact (Set.Icc 0 T ×ˢ Set.univ ×ˢ Set.univ)
    fun (p : S × S) (q : ℝ × U × V) ↦ Q q.1 q.2.1 q.2.2 p.1 p.2
private noncomputable def boundH [Nonempty S] (h : ℝ → S → U → V → ℝ) (T : ℝ) : ℝ :=
  finSupCompact (Set.Icc 0 T ×ˢ Set.univ ×ˢ Set.univ)
    fun (i : S) (q : ℝ × U × V) ↦ h q.1 i q.2.1 q.2.2
private noncomputable def boundG [Nonempty S] (g : ℝ → S → ℝ) (T : ℝ) : ℝ :=
  finSupCompact (Set.Icc 0 T) fun (i : S) (t : ℝ) ↦ g t i
private lemma boundG_spec [Nonempty S] (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T) :
    0 ≤ boundG g T ∧ ∀ t ∈ Set.Icc 0 T, ∀ i, |g t i| ≤ boundG g T :=
  have ⟨h0, hle⟩ := finSupCompact_spec isCompact_Icc (Set.nonempty_Icc.mpr hT) hData.continuousOn_g
  ⟨h0, fun t ht i ↦ hle i t ht⟩
private lemma boundQ_spec [Nonempty S] [CompactSpace U] [Nonempty U] [CompactSpace V] [Nonempty V]
    (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T) :
    0 ≤ boundQ Q T ∧ ∀ t ∈ Set.Icc 0 T, ∀ u v i j, |Q t u v i j| ≤ boundQ Q T :=
  have ⟨h0, hle⟩ := finSupCompact_spec (isCompact_Icc.prod (isCompact_univ.prod isCompact_univ))
    ((Set.nonempty_Icc.mpr hT).prod (Set.univ_nonempty.prod Set.univ_nonempty))
    fun p : S × S ↦ hData.continuousOn_Q p.1 p.2
  ⟨h0, fun t ht u v i j ↦ hle (i, j) (t, u, v) ⟨ht, trivial, trivial⟩⟩
private lemma boundH_spec [Nonempty S] [CompactSpace U] [Nonempty U] [CompactSpace V] [Nonempty V]
    (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T) :
    0 ≤ boundH h T ∧ ∀ t ∈ Set.Icc 0 T, ∀ i u v, |h t i u v| ≤ boundH h T :=
  have ⟨h0, hle⟩ := finSupCompact_spec (isCompact_Icc.prod (isCompact_univ.prod isCompact_univ))
    ((Set.nonempty_Icc.mpr hT).prod (Set.univ_nonempty.prod Set.univ_nonempty))
    hData.continuousOn_h
  ⟨h0, fun t ht i u v ↦ hle i (t, u, v) ⟨ht, trivial, trivial⟩⟩
private lemma sum_Q_mul_abs_le {a x : S → ℝ} {M_Q : ℝ}
    (hMQ_nn : 0 ≤ M_Q) (hMQ : ∀ j, |a j| ≤ M_Q) :
    |∑ j, a j * x j| ≤ (Fintype.card S : ℝ) * M_Q * ‖x‖ := by
  have hle : ∀ j ∈ Finset.univ, |a j * x j| ≤ M_Q * ‖x‖ := fun j _ ↦ by
    rw [abs_mul]; exact mul_le_mul (hMQ j) (norm_le_pi_norm x j) (abs_nonneg _) hMQ_nn
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hle).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]))
private lemma hamiltonian_abs_le_of_bounds [CompactSpace U] [Nonempty U]
    [CompactSpace V] [Nonempty V] (hData : IsMarkovGameData Q g h T)
    {M_Q M_h : ℝ} (hMQ_nn : 0 ≤ M_Q) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hMQ : ∀ u v i j, |Q t u v i j| ≤ M_Q) (hMh : ∀ i u v, |h t i u v| ≤ M_h)
    (i : S) (w : S → ℝ) :
    |zachrissonHamiltonian Q h T t i w| ≤ (Fintype.card S : ℝ) * M_Q * ‖w‖ + M_h := by
  have hpoint (u : U) (v : V) :
      |∑ j, Q t u v i j * w j + h t i u v| ≤ (Fintype.card S : ℝ) * M_Q * ‖w‖ + M_h :=
    (abs_add_le _ _).trans (add_le_add (sum_Q_mul_abs_le hMQ_nn (hMQ u v i)) (hMh i u v))
  rw [zachrissonHamiltonian_def, abs_le]; obtain ⟨u₀⟩ := ‹Nonempty U›; obtain ⟨v₀⟩ := ‹Nonempty V›
  exact ⟨le_ciInf fun u ↦ (abs_le.mp (hpoint u v₀)).1.trans
      (le_ciSup (bddAbove_hamiltonian_v hData ht i w u) v₀),
    (ciInf_le (bddBelow_hamiltonian_u hData ht i w) u₀).trans
      (ciSup_le fun v ↦ (abs_le.mp (hpoint u₀ v)).2)⟩

/-- Joint continuity of `zachrissonHamiltonian Q h T · i` in `(t, w)` on `[0, T] × (S → ℝ)`. -/
theorem zachrissonHamiltonian_continuousOn [CompactSpace U] [Nonempty U]
    [CompactSpace V] [Nonempty V] (hData : IsMarkovGameData Q g h T) (i : S) :
    ContinuousOn (fun p : ℝ × (S → ℝ) ↦ zachrissonHamiltonian Q h T p.1 i p.2)
      (Set.Icc 0 T ×ˢ Set.univ) := by
  intro ⟨t₀, w₀⟩ ⟨ht₀, _⟩; rw [Metric.continuousWithinAt_iff']; intro ε hε
  let dom : Set ((ℝ × (S → ℝ)) × (U × V)) := (Set.Icc 0 T ×ˢ Set.univ) ×ˢ Set.univ
  let proj : (ℝ × (S → ℝ)) × (U × V) → ℝ × U × V := fun q ↦ (q.1.1, q.2.1, q.2.2)
  have hproj : Continuous proj :=
    continuous_fst.fst.prodMk (continuous_snd.fst.prodMk continuous_snd.snd)
  have hmaps : Set.MapsTo proj dom (Set.Icc 0 T ×ˢ Set.univ ×ˢ Set.univ) :=
    fun q hq ↦ ⟨hq.1.1, trivial, trivial⟩
  have hΦ_cont : ContinuousOn (fun q : (ℝ × (S → ℝ)) × (U × V) ↦
      ∑ j, Q q.1.1 q.2.1 q.2.2 i j * q.1.2 j + h q.1.1 i q.2.1 q.2.2) dom :=
    (continuousOn_finsetSum _ fun j _ ↦
      ((hData.continuousOn_Q i j).comp hproj.continuousOn hmaps).mul
      (((continuous_apply j).comp (continuous_snd.comp continuous_fst)).continuousOn)).add
      ((hData.continuousOn_h i).comp hproj.continuousOn hmaps)
  obtain ⟨W, hW, hW_spec⟩ :=
    tube_uniform_nhds hΦ_cont (x₀ := (t₀, w₀)) ⟨ht₀, trivial⟩ (half_pos hε)
  filter_upwards [hW, self_mem_nhdsWithin] with ⟨t, w⟩ hmem ⟨ht, _⟩
  exact lt_of_le_of_lt (abs_iInf_sub_iInf_le (bddBelow_hamiltonian_u hData ht i w)
    (bddBelow_hamiltonian_u hData ht₀ i w₀) fun u ↦ abs_iSup_sub_iSup_le
      (bddAbove_hamiltonian_v hData ht i w u) (bddAbove_hamiltonian_v hData ht₀ i w₀ u)
      fun v ↦ le_of_lt (hW_spec (t, w) hmem (u, v))) (half_lt_self hε)

/-- Global Lipschitz continuity of `zachrissonHamiltonian Q h T t i` in the value vector `w`. -/
theorem zachrissonHamiltonian_lipschitz [Nonempty S] [CompactSpace U] [Nonempty U]
    [CompactSpace V] [Nonempty V] (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T) :
    ∃ M_Q ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ (i : S) (w₁ w₂ : S → ℝ),
      |zachrissonHamiltonian Q h T t i w₁ - zachrissonHamiltonian Q h T t i w₂| ≤
        (Fintype.card S : ℝ) * M_Q * ‖w₁ - w₂‖ := by
  obtain ⟨hMQ_nn, hMQ⟩ := boundQ_spec hT hData
  refine ⟨boundQ Q T, hMQ_nn, fun t ht i w₁ w₂ ↦
    abs_iInf_sub_iInf_le (bddBelow_hamiltonian_u hData ht i w₁)
      (bddBelow_hamiltonian_u hData ht i w₂) fun u ↦ abs_iSup_sub_iSup_le
        (bddAbove_hamiltonian_v hData ht i w₁ u) (bddAbove_hamiltonian_v hData ht i w₂ u)
        fun v ↦ ?_⟩
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun j _ ↦ (mul_sub (Q t u v i j) (w₁ j) (w₂ j)).symm]
  exact sum_Q_mul_abs_le hMQ_nn (hMQ t ht u v i)

/-- Linear growth bound `|H_i(t, w)| ≤ d * M_Q * ‖w‖ + M_h` for `zachrissonHamiltonian`. -/
theorem zachrissonHamiltonian_linear_bound [Nonempty S] [CompactSpace U] [Nonempty U]
    [CompactSpace V] [Nonempty V] (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T) :
    ∃ M_Q ≥ 0, ∃ M_h ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ (i : S) (w : S → ℝ),
      |zachrissonHamiltonian Q h T t i w| ≤ (Fintype.card S : ℝ) * M_Q * ‖w‖ + M_h := by
  obtain ⟨hMQ_nn, hMQ⟩ := boundQ_spec hT hData; obtain ⟨hMh_nn, hMh⟩ := boundH_spec hT hData
  exact ⟨boundQ Q T, hMQ_nn, boundH h T, hMh_nn, fun t ht i w ↦
    hamiltonian_abs_le_of_bounds hData hMQ_nn ht (hMQ t ht) (hMh t ht) i w⟩

/-- Off-diagonal monotonicity (quasimonotonicity) of `zachrissonHamiltonian` in `w`:
if `w₁ i = w₂ i` and `w₁ j ≤ w₂ j` for all `j ≠ i`, then `H_i(t, w₁) ≤ H_i(t, w₂)`. -/
theorem zachrissonHamiltonian_mono_offDiag [CompactSpace U]
    [CompactSpace V] [Nonempty V] (hData : IsMarkovGameData Q g h T) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (i : S) {w₁ w₂ : S → ℝ} (hdiag : w₁ i = w₂ i) (hoff : ∀ j ≠ i, w₁ j ≤ w₂ j) :
    zachrissonHamiltonian Q h T t i w₁ ≤ zachrissonHamiltonian Q h T t i w₂ :=
  ciInf_mono (bddBelow_hamiltonian_u hData ht i w₁) fun u ↦
    ciSup_mono (bddAbove_hamiltonian_v hData ht i w₂ u) fun v ↦
      add_le_add_left (Finset.sum_le_sum fun j _ ↦ by
        by_cases hji : j = i
        · subst hji; rw [hdiag]
        · exact mul_le_mul_of_nonneg_left (hoff j hji)
            ((hData.isMarkovGenerator ht u v).offDiag (Ne.symm hji))) _

end HamiltonianBounds

/-! ### 2. Solution Predicate & Almost-Everywhere Stability -/

/-- Solution predicate `(Z1)`–`(Z4)` (`def:Zachrisson`) for the Zachrisson equation with
unilateral constraints on `[0, T]`, extended constantly outside `[0, T]`. -/
@[expose] def SolvesZachrisson {S U V : Type*} [Fintype S]
    (Q : ℝ → U → V → Matrix S S ℝ) (g : ℝ → S → ℝ) (h : ℝ → S → U → V → ℝ)
    (T : ℝ) (φ : ℝ → S → ℝ) : Prop :=
  IsACOnHorizon T φ ∧ IsConstantOutsideHorizon T φ ∧
  (∀ i, φ T i = g T i) ∧ (∀ t ∈ Set.Icc 0 T, ∀ i, φ t i ≤ g t i) ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ i, DifferentiableAt ℝ (fun s ↦ φ s i) t →
    φ t i < g t i → deriv (fun s ↦ φ s i) t ≤ -zachrissonHamiltonian Q h T t i (φ t)) ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ i, DifferentiableAt ℝ (fun s ↦ φ s i) t →
    -zachrissonHamiltonian Q h T t i (φ t) ≤ deriv (fun s ↦ φ s i) t)

/-- Unfolding `SolvesZachrisson` for `simp`. -/
@[simp] theorem solvesZachrisson_iff {S U V : Type*} [Fintype S]
    (Q : ℝ → U → V → Matrix S S ℝ) (g : ℝ → S → ℝ) (h : ℝ → S → U → V → ℝ)
    (T : ℝ) (φ : ℝ → S → ℝ) :
    SolvesZachrisson Q g h T φ ↔
      IsACOnHorizon T φ ∧ IsConstantOutsideHorizon T φ ∧
      (∀ i, φ T i = g T i) ∧ (∀ t ∈ Set.Icc 0 T, ∀ i, φ t i ≤ g t i) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ i, DifferentiableAt ℝ (fun s ↦ φ s i) t →
        φ t i < g t i → deriv (fun s ↦ φ s i) t ≤ -zachrissonHamiltonian Q h T t i (φ t)) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ i, DifferentiableAt ℝ (fun s ↦ φ s i) t →
        -zachrissonHamiltonian Q h T t i (φ t) ≤ deriv (fun s ↦ φ s i) t) := Iff.rfl

/-- Almost-everywhere `(Z3)` inequality on `{t ∈ (0, T) | φ(t, i) < g(t, i)}` for a Zachrisson
solution `φ`. -/
theorem SolvesZachrisson.ae_u_stability {S U V : Type*} [Fintype S]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ}
    {T : ℝ} {φ : ℝ → S → ℝ} (hT : 0 ≤ T) (hφ : SolvesZachrisson Q g h T φ) (i : S) :
    ∀ᵐ t, t ∈ Set.Ioo 0 T → φ t i < g t i →
      deriv (fun s ↦ φ s i) t ≤ -zachrissonHamiltonian Q h T t i (φ t) := by
  filter_upwards [(hφ.1 i).ae_differentiableAt] with t hdiff ht hlt
  exact hφ.2.2.2.2.1 t ht i (hdiff (Set.uIcc_of_le hT ▸ Set.Ioo_subset_Icc_self ht)) hlt

/-- Almost-everywhere `(Z4)` inequality on `[0, T]` for a Zachrisson solution `φ`. -/
theorem SolvesZachrisson.ae_v_stability {S U V : Type*} [Fintype S]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ}
    {T : ℝ} {φ : ℝ → S → ℝ} (hT : 0 ≤ T) (hφ : SolvesZachrisson Q g h T φ) (i : S) :
    ∀ᵐ t, t ∈ Set.Icc 0 T →
      -zachrissonHamiltonian Q h T t i (φ t) ≤ deriv (fun s ↦ φ s i) t := by
  filter_upwards [(hφ.1 i).ae_differentiableAt,
    (Set.to_countable ({0, T} : Set ℝ)).ae_notMem volume] with t hdiff hne ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
  exact hφ.2.2.2.2.2 t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩ i
    (hdiff (Set.uIcc_of_le hT ▸ ht))

/-! ### 3. Backward Grid & Picard–Lindelöf ODE Approximations -/

/-- Backward-approximation grid time `t^k_N = T * k / N` on `[0, T]`. -/
@[expose] noncomputable def gridTime (T : ℝ) (N k : ℕ) : ℝ := T * (k : ℝ) / (N : ℝ)

/-- Definitional expansion of `gridTime`. -/
theorem gridTime_def (T : ℝ) (N k : ℕ) : gridTime T N k = T * (k : ℝ) / (N : ℝ) := by
  unfold gridTime; rfl

/-- At `k = 0`, `gridTime T N 0 = 0`. -/
@[simp] theorem gridTime_zero (T : ℝ) (N : ℕ) : gridTime T N 0 = 0 := by simp [gridTime_def]

/-- At `k = N` (`N ≥ 1`), `gridTime T N N = T`. -/
theorem gridTime_self {T : ℝ} {N : ℕ} (hN : 1 ≤ N) : gridTime T N N = T := by
  rw [gridTime_def, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (by omega))]

/-- Monotonicity of `gridTime T N` in `k` when `0 ≤ T` and `1 ≤ N`. -/
theorem gridTime_mono {T : ℝ} {N : ℕ} (hT : 0 ≤ T) (_hN : 1 ≤ N) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    gridTime T N k₁ ≤ gridTime T N k₂ :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hT) (Nat.cast_nonneg N)

/-- Grid step width `gridTime T N (k + 1) - gridTime T N k = T / N`. -/
theorem gridTime_sub_succ (T : ℝ) (N k : ℕ) :
    gridTime T N (k + 1) - gridTime T N k = T / (N : ℝ) := by
  rw [gridTime_def, gridTime_def, Nat.cast_add, Nat.cast_one]; ring

/-- Every grid node `k ≤ N` lies in `[0, T]` when `0 ≤ T` and `1 ≤ N`. -/
theorem gridTime_mem_Icc {T : ℝ} {N : ℕ} (hT : 0 ≤ T) (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    gridTime T N k ∈ Set.Icc 0 T :=
  ⟨by simpa only [gridTime_zero] using gridTime_mono hT hN (Nat.zero_le k),
   by simpa only [gridTime_self hN] using gridTime_mono hT hN hk⟩

private lemma exists_gridTime_mem_Icc_aux {T : ℝ} {N : ℕ} (hT : 0 ≤ T) (hN : 1 ≤ N) :
    ∀ m, 1 ≤ m → m ≤ N → ∀ {t : ℝ}, t ∈ Set.Icc 0 (gridTime T N m) →
      ∃ k < m, t ∈ Set.Icc (gridTime T N k) (gridTime T N (k + 1))
  | 0, _, _, _, _ => by omega
  | 1, _, _, _, ht => ⟨0, Nat.zero_lt_one, by rwa [gridTime_zero]⟩
  | m + 2, _, _, t, ht => by
      by_cases hle : t ≤ gridTime T N (m + 1)
      · obtain ⟨k, hkm, hk⟩ :=
          exists_gridTime_mem_Icc_aux hT hN (m + 1) (by omega) (by omega) ⟨ht.1, hle⟩
        exact ⟨k, Nat.lt_succ_of_lt hkm, hk⟩
      · exact ⟨m + 1, Nat.lt_succ_self (m + 1), ⟨le_of_not_ge hle, ht.2⟩⟩
private lemma exists_gridTime_mem_Icc {T : ℝ} {N : ℕ} (hT : 0 ≤ T) (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∃ k < N, t ∈ Set.Icc (gridTime T N k) (gridTime T N (k + 1)) :=
  exists_gridTime_mem_Icc_aux hT hN N hN le_rfl (by rwa [gridTime_self hN])
private lemma gridTime_Icc_subset {T : ℝ} {N k : ℕ} (hT : 0 ≤ T) (hN : 1 ≤ N) (hk : k < N) :
    Set.Icc (gridTime T N k) (gridTime T N (k + 1)) ⊆ Set.Icc 0 T :=
  Set.Icc_subset_Icc (gridTime_mem_Icc hT hN (k := k) (by omega)).1
    (gridTime_mem_Icc hT hN (k := k + 1) (by omega)).2
private lemma strictMono_gridTime {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 1 ≤ N) :
    StrictMono (gridTime T N) := fun _ _ hab ↦ div_lt_div_of_pos_right
  (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hab) hT) (Nat.cast_pos.mpr (by omega))
private lemma exists_gridTime_mem_Ioc {T : ℝ} {N : ℕ} (hT : 0 ≤ T) (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    ∃ k < N, t ∈ Set.Ioc (gridTime T N k) (gridTime T N (k + 1)) := by
  obtain ⟨k, hk, hmem⟩ := exists_gridTime_mem_Icc hT hN (Set.Ioc_subset_Icc_self ht)
  rcases lt_or_eq_of_le hmem.1 with hgt | heq
  · exact ⟨k, hk, hgt, hmem.2⟩
  · rcases k with _ | k
    · rw [gridTime_zero] at heq; linarith [ht.1]
    · have hTpos : 0 < T := by
        linarith [ht.1, heq, (gridTime_mem_Icc hT hN (k := k + 1) (by omega)).2]
      exact ⟨k, by omega, heq ▸ strictMono_gridTime hTpos hN (Nat.lt_succ_self k), by rw [← heq]⟩
private lemma hasDerivWithinAt_const_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y v : E) (a : ℝ) : HasDerivWithinAt (fun _ : ℝ ↦ y) v (Set.Icc a a) a := by
  rw [hasDerivWithinAt_iff_tendsto]; refine Tendsto.congr' ?_ tendsto_const_nhds
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  exact Filter.Eventually.of_forall fun x hx ↦ by
    have hxa := le_antisymm hx.2 hx.1; subst hxa; simp
private lemma hasDerivWithinAt_glue_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {β α : ℝ → E} {t₁ t₂ t₃ : ℝ} (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ ≤ t₃)
    (heq : β t₂ = α t₂)
    (hβ : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt β (f t (β t)) (Set.Icc t₁ t₂) t)
    (hα : ∀ t ∈ Set.Icc t₂ t₃, HasDerivWithinAt α (f t (α t)) (Set.Icc t₂ t₃) t) :
    (fun t ↦ if t ≤ t₂ then β t else α t) t₃ = α t₃ ∧
    ∀ t ∈ Set.Icc t₁ t₃,
      HasDerivWithinAt (fun s ↦ if s ≤ t₂ then β s else α s)
        (f t (if t ≤ t₂ then β t else α t)) (Set.Icc t₁ t₃) t := by
  have hval : (fun t ↦ if t ≤ t₂ then β t else α t) t₃ = α t₃ := by
    dsimp only; split_ifs with h
    · have := le_antisymm h ht₂₃; subst this; exact heq
    · rfl
  refine ⟨hval, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t t₂ with hlt | rfl | hgt
  · have hγt : (if t ≤ t₂ then β t else α t) = β t := by simp [hlt.le]
    rw [hγt]; refine ((hβ t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Set.Iio t₂, isOpen_Iio, hlt,
        by intro s hs; exact ⟨hs.2.1, le_of_lt hs.1⟩⟩)).congr_of_eventuallyEq
      (eventually_nhdsWithin_iff.mpr (by
        filter_upwards [Iio_mem_nhds hlt] with s hs _; simp [hs.le])) hγt
  · have hγt : (if t ≤ t then β t else α t) = β t := by simp
    rw [hγt]
    have hleft : HasDerivWithinAt (fun s ↦ if s ≤ t then β s else α s) (f t (β t))
        (Set.Iic t ∩ Set.Icc t₁ t₃) t :=
      ((hβ t ⟨ht₁₂, le_rfl⟩).mono (by intro s hs; exact ⟨hs.2.1, hs.1⟩)).congr_of_eventuallyEq
        (eventually_nhdsWithin_iff.mpr
          (Filter.Eventually.of_forall fun _ (hs : _ ≤ t ∧ t₁ ≤ _ ∧ _ ≤ t₃) ↦ by
            simp [show _ ≤ t from hs.1])) hγt
    have hright : HasDerivWithinAt (fun s ↦ if s ≤ t then β s else α s) (f t (β t))
        (Set.Ici t ∩ Set.Icc t₁ t₃) t := by
      rw [heq]; refine ((hα t ⟨le_rfl, ht₂₃⟩).mono
        (by intro s hs; exact ⟨hs.1, hs.2.2⟩)).congr_of_eventuallyEq
        (eventually_nhdsWithin_iff.mpr
          (Filter.Eventually.of_forall fun s (hs : t ≤ s ∧ t₁ ≤ s ∧ s ≤ t₃) ↦ by
            by_cases hst : s ≤ t
            · have := le_antisymm hst hs.1; subst this; simp [heq]
            · simp [hst])) (by simp [heq])
    have hunion : (Set.Iic t ∩ Set.Icc t₁ t₃) ∪ (Set.Ici t ∩ Set.Icc t₁ t₃) = Set.Icc t₁ t₃ := by
      ext s; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun h ↦ h.elim And.right And.right, fun h ↦ (le_total s t).imp (⟨·, h⟩) (⟨·, h⟩)⟩
    rw [← hunion]; exact hleft.union hright
  · have hγt : (if t ≤ t₂ then β t else α t) = α t := by simp [not_le.mpr hgt]
    rw [hγt]; refine ((hα t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Set.Ioi t₂, isOpen_Ioi, hgt,
        by intro s hs; exact ⟨le_of_lt hs.1, hs.2.2⟩⟩)).congr_of_eventuallyEq
      (eventually_nhdsWithin_iff.mpr (by
        filter_upwards [Ioi_mem_nhds hgt] with s hs _; simp [not_le.mpr hs])) hγt
section PrivateODE
variable {S : Type*} [Fintype S]

private lemma exists_picard_substep
    {f : ℝ → (S → ℝ) → (S → ℝ)} {a b t₁ t₂ : ℝ} (ha : a ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (hb : t₂ ≤ b)
    (K M : ℝ≥0) (hKδ : (K : ℝ) * (t₂ - t₁) ≤ 1 / 2)
    (hf_lip : ∀ t ∈ Set.Icc a b, LipschitzWith K (f t))
    (hf_cont : ∀ x, ContinuousOn (f · x) (Set.Icc a b))
    (hf_bound : ∀ t ∈ Set.Icc a b, ∀ x, ‖f t x‖ ≤ (K : ℝ) * ‖x‖ + (M : ℝ)) (z : S → ℝ) :
    ∃ β : ℝ → (S → ℝ), β t₂ = z ∧
      ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt β (f t (β t)) (Set.Icc t₁ t₂) t := by
  let δ : ℝ := t₂ - t₁; have hδ : 0 ≤ δ := sub_nonneg.mpr ht₁₂
  let a_rad : ℝ≥0 := ⟨2 * ((K : ℝ) * ‖z‖ + (M : ℝ)) * δ, by positivity⟩
  let L_bd : ℝ≥0 := K * (‖z‖₊ + a_rad) + M
  have hPL : IsPicardLindelof f ⟨t₂, right_mem_Icc.mpr ht₁₂⟩ z a_rad 0 L_bd K :=
    { lipschitzOnWith := fun t ht ↦ (hf_lip t ⟨ha.trans ht.1, ht.2.trans hb⟩).lipschitzOnWith
      continuousOn := fun x _ ↦ (hf_cont x).mono (Set.Icc_subset_Icc ha hb)
      norm_le := fun t ht x hx ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm] at hx
        have hxz : ‖x‖ ≤ ‖z‖ + (a_rad : ℝ) := by linarith [norm_le_insert' x z]
        calc ‖f t x‖ ≤ (K : ℝ) * ‖x‖ + (M : ℝ) := hf_bound t ⟨ha.trans ht.1, ht.2.trans hb⟩ x
          _ ≤ (K : ℝ) * (‖z‖ + (a_rad : ℝ)) + (M : ℝ) := by gcongr
          _ = (L_bd : ℝ) := by simp [L_bd, coe_nnNorm]
      mul_max_le := by
        rw [sub_self, NNReal.coe_zero, sub_zero, max_eq_right hδ]
        have hL_eq : (L_bd : ℝ) * δ =
            ((K : ℝ) * ‖z‖ + (M : ℝ)) * δ + ((K : ℝ) * δ) * (a_rad : ℝ) := by
          simp only [L_bd, NNReal.coe_add, NNReal.coe_mul, coe_nnNorm]; ring
        have hhalf := mul_le_mul_of_nonneg_right hKδ a_rad.coe_nonneg
        have ha_eq : (a_rad : ℝ) = 2 * ((K : ℝ) * ‖z‖ + (M : ℝ)) * δ := rfl
        linarith }
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private theorem exists_backward_ode_step
    {f : ℝ → (S → ℝ) → (S → ℝ)} {a b : ℝ} (hab : a ≤ b) (K M : ℝ≥0)
    (hf_lip : ∀ t ∈ Set.Icc a b, LipschitzWith K (f t))
    (hf_cont : ∀ x, ContinuousOn (f · x) (Set.Icc a b))
    (hf_bound : ∀ t ∈ Set.Icc a b, ∀ x, ‖f t x‖ ≤ (K : ℝ) * ‖x‖ + (M : ℝ)) (y_b : S → ℝ) :
    ∃ α : ℝ → (S → ℝ), α b = y_b ∧
      ∀ t ∈ Set.Icc a b, HasDerivWithinAt α (f t (α t)) (Set.Icc a b) t := by
  rcases hab.eq_or_lt with h_eq | hlt
  · subst h_eq; exact ⟨fun _ ↦ y_b, rfl, fun t ht ↦ by
      have hta := le_antisymm ht.2 ht.1; subst hta; exact hasDerivWithinAt_const_singleton y_b _ _⟩
  · let m : ℕ := Nat.ceil (2 * (K : ℝ) * (b - a)) + 1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm_ge : 2 * (K : ℝ) * (b - a) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 1)
    let δ : ℝ := (b - a) / (m : ℝ); have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hlt) hm_pos
    have hmδ : (m : ℝ) * δ = b - a := mul_div_cancel₀ (b - a) hm_pos.ne'
    have hKδ : (K : ℝ) * δ ≤ 1 / 2 := by
      dsimp only [δ]; rw [← mul_div_assoc, div_le_iff₀ hm_pos]; linarith
    let τ : ℕ → ℝ := fun s ↦ b - (s : ℝ) * δ
    have hτ_le (s : ℕ) (hs : s ≤ m) : a ≤ τ s := by
      have hsm := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hδ_pos.le; simp only [τ]; linarith
    have hind : ∀ s ≤ m, ∃ α : ℝ → (S → ℝ), α b = y_b ∧
        ∀ t ∈ Set.Icc (τ s) b, HasDerivWithinAt α (f t (α t)) (Set.Icc (τ s) b) t := by
      intro s; induction s with
      | zero => intro _; rw [show τ 0 = b by simp [τ]]; exact ⟨fun _ ↦ y_b, rfl, fun t ht ↦ by
            have := le_antisymm ht.2 ht.1; subst this
            exact hasDerivWithinAt_const_singleton y_b _ _⟩
      | succ s ih =>
          intro hsm; obtain ⟨α, hαb, hα_deriv⟩ := ih (by omega)
          have hsub : τ s - τ (s + 1) = δ := by simp only [τ, Nat.cast_add, Nat.cast_one]; ring
          have hτs_b : τ s ≤ b := by
            have : 0 ≤ (s : ℝ) * δ := mul_nonneg (Nat.cast_nonneg s) hδ_pos.le
            simp only [τ]; linarith
          obtain ⟨β, hβ_eq, hβ_deriv⟩ := exists_picard_substep (hτ_le (s + 1) hsm) (by linarith)
            hτs_b K M (hsub ▸ hKδ) hf_lip hf_cont hf_bound (α (τ s))
          obtain ⟨hγb, hγ_deriv⟩ := hasDerivWithinAt_glue_Icc (by linarith) hτs_b hβ_eq
            hβ_deriv hα_deriv
          exact ⟨fun t ↦ if t ≤ τ s then β t else α t, hγb.trans hαb, hγ_deriv⟩
    simpa [show τ m = a by simp only [τ, hmδ]; ring] using hind m le_rfl
private noncomputable def solveBackwardStep
    (f : ℝ → (S → ℝ) → (S → ℝ)) (a b : ℝ) (y_b : S → ℝ) : ℝ → (S → ℝ) :=
  Classical.epsilon fun α : ℝ → (S → ℝ) ↦
    α b = y_b ∧ ∀ t ∈ Set.Icc a b, HasDerivWithinAt α (f t (α t)) (Set.Icc a b) t
private lemma solveBackwardStep_spec
    {f : ℝ → (S → ℝ) → (S → ℝ)} {a b : ℝ} (hab : a ≤ b) (K M : ℝ≥0)
    (hf_lip : ∀ t ∈ Set.Icc a b, LipschitzWith K (f t))
    (hf_cont : ∀ x, ContinuousOn (f · x) (Set.Icc a b))
    (hf_bound : ∀ t ∈ Set.Icc a b, ∀ x, ‖f t x‖ ≤ (K : ℝ) * ‖x‖ + (M : ℝ)) (y_b : S → ℝ) :
    solveBackwardStep f a b y_b b = y_b ∧
      ∀ t ∈ Set.Icc a b,
        HasDerivWithinAt (solveBackwardStep f a b y_b)
          (f t (solveBackwardStep f a b y_b t)) (Set.Icc a b) t :=
  Classical.epsilon_spec (exists_backward_ode_step hab K M hf_lip hf_cont hf_bound y_b)
private noncomputable def negHam {U V : Type*}
    (Q : ℝ → U → V → Matrix S S ℝ) (h : ℝ → S → U → V → ℝ) (T t : ℝ) (w : S → ℝ) : S → ℝ :=
  fun i ↦ -zachrissonHamiltonian Q h T t i w
private lemma negHam_props {U V : Type*} [Nonempty S]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T) :
    ∃ K M : ℝ≥0,
      (∀ t ∈ Set.Icc 0 T, LipschitzWith K (negHam Q h T t)) ∧
      (∀ w, ContinuousOn (negHam Q h T · w) (Set.Icc 0 T)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ w, ‖negHam Q h T t w‖ ≤ (K : ℝ) * ‖w‖ + (M : ℝ)) := by
  obtain ⟨M_Q, hMQ_nn, hlip⟩ := zachrissonHamiltonian_lipschitz hT hData
  obtain ⟨M_Q', hMQ'_nn, M_h, hMh_nn, hbound⟩ := zachrissonHamiltonian_linear_bound hT hData
  let K : ℝ≥0 := ⟨(Fintype.card S : ℝ) * max M_Q M_Q', by positivity⟩
  let M : ℝ≥0 := ⟨M_h, hMh_nn⟩
  refine ⟨K, M, fun t ht ↦ LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_,
    fun w ↦ continuousOn_pi.mpr fun i ↦ ?_, fun t ht w ↦ ?_⟩
  · rw [dist_pi_le_iff (by positivity)]; intro i
    rw [Real.dist_eq, dist_eq_norm, negHam, negHam, neg_sub_neg]
    refine (hlip t ht i w₂ w₁).trans ?_; rw [norm_sub_rev]
    change _ ≤ (Fintype.card S : ℝ) * max M_Q M_Q' * ‖w₁ - w₂‖; gcongr; exact le_max_left M_Q M_Q'
  · exact ((zachrissonHamiltonian_continuousOn hData i).comp
      (g := fun p : ℝ × (S → ℝ) ↦ zachrissonHamiltonian Q h T p.1 i p.2)
      (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, trivial⟩).neg
  · have hRHS : 0 ≤ (K : ℝ) * ‖w‖ + (M : ℝ) := by positivity
    rw [pi_norm_le_iff_of_nonneg hRHS]; intro i
    simp only [negHam, Real.norm_eq_abs, abs_neg]; refine (hbound t ht i w).trans ?_
    change _ ≤ (Fintype.card S : ℝ) * max M_Q M_Q' * ‖w‖ + M_h; gcongr; exact le_max_right M_Q M_Q'
private noncomputable def backwardTerminalVal {U V : Type*}
    (Q : ℝ → U → V → Matrix S S ℝ) (g : ℝ → S → ℝ) (h : ℝ → S → U → V → ℝ)
    (T : ℝ) (N : ℕ) : ℕ → S → ℝ
  | 0 => g (gridTime T N N)
  | r + 1 =>
    let k := N - (r + 1)
    let ψ := solveBackwardStep (negHam Q h T) (gridTime T N k) (gridTime T N (k + 1))
      (backwardTerminalVal Q g h T N r)
    fun i ↦ min (ψ (gridTime T N k) i) (g (gridTime T N k) i)

end PrivateODE

/-- Local backward Picard–Lindelöf ODE approximation `ψ_N^k` on `[t^k_N, t^{k+1}_N]`. -/
noncomputable def approxOde {S U V : Type*} [Fintype S]
    (Q : ℝ → U → V → Matrix S S ℝ) (g : ℝ → S → ℝ) (h : ℝ → S → U → V → ℝ)
    (T : ℝ) (N k : ℕ) : ℝ → S → ℝ :=
  if k < N then
    solveBackwardStep (negHam Q h T) (gridTime T N k) (gridTime T N (k + 1))
      (backwardTerminalVal Q g h T N (N - (k + 1)))
  else 0

private noncomputable def approxSolOnHorizon {S U V : Type*} [Fintype S]
    (Q : ℝ → U → V → Matrix S S ℝ) (g : ℝ → S → ℝ) (h : ℝ → S → U → V → ℝ)
    (T : ℝ) (N : ℕ) (t : ℝ) (i : S) : ℝ :=
  if h_mem : 0 ≤ T ∧ 1 ≤ N ∧ t ∈ Set.Icc 0 T then
    let k := Classical.choose (exists_gridTime_mem_Icc h_mem.1 h_mem.2.1 h_mem.2.2)
    min (approxOde Q g h T N k t i) (g t i)
  else g t i

/-- Constrained backward grid approximation `φ_N` (`(225)` in Section 5), extended constantly
outside `[0, T]`. -/
noncomputable def approxSol {S U V : Type*} [Fintype S]
    (Q : ℝ → U → V → Matrix S S ℝ) (g : ℝ → S → ℝ) (h : ℝ → S → U → V → ℝ)
    (T : ℝ) (N : ℕ) (t : ℝ) (i : S) : ℝ :=
  if t ≤ 0 then approxSolOnHorizon Q g h T N 0 i
  else if T ≤ t then approxSolOnHorizon Q g h T N T i
  else approxSolOnHorizon Q g h T N t i

/-- `approxSol` is constant outside `[0, T]`. -/
theorem approxSol_isConstantOutsideHorizon {S U V : Type*} [Fintype S]
    (Q : ℝ → U → V → Matrix S S ℝ) (g : ℝ → S → ℝ) (h : ℝ → S → U → V → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (N : ℕ) :
    IsConstantOutsideHorizon T (approxSol Q g h T N) := by
  refine ⟨fun t ht i ↦ ?_, fun t ht i ↦ ?_⟩
  · simp [approxSol, ht]
  · by_cases h0 : t ≤ 0
    · have hT0 := le_antisymm (ht.trans h0) hT; have ht0 := le_antisymm h0 (hT0 ▸ ht)
      subst hT0; subst ht0; rfl
    · simp only [approxSol, h0, ht, le_rfl, ↓reduceIte]
      split_ifs with hT0
      · have hTeq : T = 0 := le_antisymm hT0 hT; subst hTeq; rfl
      · rfl

private lemma hasDerivWithinAt_apply {S : Type*} [Finite S] {f : ℝ → S → ℝ} {f' : S → ℝ}
    {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' s t) (i : S) :
    HasDerivWithinAt (fun x ↦ f x i) (f' i) s t := by
  let _ := Fintype.ofFinite S
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt
    t hf
private lemma gronwallBound_add (δ K ε x y : ℝ) :
    gronwallBound (gronwallBound δ K ε x) K ε y = gronwallBound δ K ε (x + y) := by
  by_cases hK : K = 0
  · subst hK; simp only [gronwallBound_K0]; ring
  · simp only [gronwallBound_of_K_ne_0 hK, mul_add, Real.exp_add]; ring
private lemma le_gronwallBound {δ K ε x : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    δ ≤ gronwallBound δ K ε x := by
  conv_lhs => rw [← gronwallBound_x0 δ K ε]
  exact gronwallBound_mono hδ hε hK hx
private lemma continuousOn_of_component_lipschitz {S : Type*} {f : ℝ → S → ℝ} {s : Set ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hlip : ∀ t ∈ s, ∀ r ∈ s, ∀ i, |f t i - f r i| ≤ C * |t - r|) :
    ContinuousOn f s := by
  rw [continuousOn_pi]; intro i
  refine Metric.continuousOn_iff.mpr fun t ht ε hε ↦ ⟨ε / (C + 1), by positivity, fun r hr hd ↦ ?_⟩
  rw [Real.dist_eq] at hd ⊢
  calc |f r i - f t i| ≤ C * |r - t| := hlip r hr t ht i
    _ ≤ C * (ε / (C + 1)) := by gcongr
    _ < (C + 1) * (ε / (C + 1)) := by gcongr; linarith
    _ = ε := mul_div_cancel₀ _ (by positivity)
private lemma continuousOn_approxSol_of_lip {S U V : Type*} [Fintype S]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T C₃ : ℝ}
    (hC₃_nn : 0 ≤ C₃)
    (hlip : ∀ N ≥ 1, ∀ s ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc 0 T, ∀ i,
      |approxSol Q g h T N s i - approxSol Q g h T N r i| ≤ C₃ * |s - r|)
    {ψ : ℕ → ℕ} (l : ℕ) :
    ContinuousOn (approxSol Q g h T (ψ l + 1)) (Set.Icc 0 T) :=
  continuousOn_of_component_lipschitz hC₃_nn
    fun s hs r hr j ↦ hlip (ψ l + 1) (Nat.succ_pos _) s hs r hr j

private lemma tendsto_pointwise_of_unif {S : Type*} [Fintype S] {T : ℝ}
    {φ_seq : ℕ → ℝ → S → ℝ} {φ : ℝ → S → ℝ}
    (hunif : ∀ ε > 0, ∀ᶠ l in atTop, ∀ t ∈ Set.Icc 0 T, ‖φ t - φ_seq l t‖ < ε)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) (i : S) :
    Tendsto (fun l ↦ φ_seq l s i) atTop (𝓝 (φ s i)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨L', hL'⟩ := Filter.eventually_atTop.mp (hunif ε hε)
  refine ⟨L', fun l hl ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm (φ s - φ_seq l s) i).trans_lt (hL' l hl s hs)

section ApproxTheory
variable {S U V : Type*} [Fintype S] [Nonempty S]
  [TopologicalSpace U] [CompactSpace U] [Nonempty U]
  [TopologicalSpace V] [CompactSpace V] [Nonempty V]
  {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}

private abbrev LipOn (w : ℝ → S → ℝ) (s : Set ℝ) (C : ℝ) : Prop :=
  ∀ t ∈ s, ∀ r ∈ s, ∀ i, |w t i - w r i| ≤ C * |t - r|
private abbrev UnifOnHorizon (φ_seq : ℕ → ℝ → S → ℝ) (φ : ℝ → S → ℝ) (T : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ l in atTop, ∀ t ∈ Set.Icc 0 T, ‖φ t - φ_seq l t‖ < ε
local notation "Ham" => zachrissonHamiltonian Q h T

private lemma approxOde_right_terminal (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T)
    {N k : ℕ} (hN : 1 ≤ N) (hk : k < N) :
    approxOde Q g h T N k (gridTime T N (k + 1)) =
      backwardTerminalVal Q g h T N (N - (k + 1)) ∧
    ∀ t ∈ Set.Icc (gridTime T N k) (gridTime T N (k + 1)),
      HasDerivWithinAt (approxOde Q g h T N k)
        (fun i ↦ -zachrissonHamiltonian Q h T t i (approxOde Q g h T N k t))
        (Set.Icc (gridTime T N k) (gridTime T N (k + 1))) t := by
  obtain ⟨K, M, hlip, hcont, hbound⟩ := negHam_props hT hData
  have hsub := gridTime_Icc_subset hT hN hk
  have hstep := solveBackwardStep_spec (gridTime_mono hT hN (Nat.le_succ k)) K M
    (fun t ht ↦ hlip t (hsub ht)) (fun w ↦ (hcont w).mono hsub) (fun t ht ↦ hbound t (hsub ht))
    (backwardTerminalVal Q g h T N (N - (k + 1)))
  simp only [approxOde, hk, ↓reduceIte] at hstep ⊢; exact hstep

/-- Differential equation satisfied by `approxOde Q g h T N k` on `[t^k_N, t^{k+1}_N]`. -/
theorem approxOde_hasDerivWithinAt (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T)
    {N k : ℕ} (hN : 1 ≤ N) (hk : k < N)
    {t : ℝ} (ht : t ∈ Set.Icc (gridTime T N k) (gridTime T N (k + 1))) :
    HasDerivWithinAt (approxOde Q g h T N k)
      (fun i ↦ -zachrissonHamiltonian Q h T t i (approxOde Q g h T N k t))
      (Set.Icc (gridTime T N k) (gridTime T N (k + 1))) t :=
  (approxOde_right_terminal hT hData hN hk).2 t ht

private lemma min_approxOde_eq_terminalVal (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T)
    {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) (i : S) :
    ∀ k < N, gridTime T N m ∈ Set.Icc (gridTime T N k) (gridTime T N (k + 1)) →
      min (approxOde Q g h T N k (gridTime T N m) i) (g (gridTime T N m) i) =
        backwardTerminalVal Q g h T N (N - m) i := by
  intro k hk hmem
  by_cases hT0 : T = 0
  · subst hT0; have hgt (r : ℕ) : gridTime 0 N r = 0 := by simp [gridTime_def]
    have hbt : ∀ r ≤ N, backwardTerminalVal Q g h 0 N r i = g 0 i := by
      intro r; induction r with
      | zero => intro _; simp [backwardTerminalVal, hgt]
      | succ r ih =>
          intro hr
          have hs := (approxOde_right_terminal le_rfl hData hN (k := N - (r + 1)) (by omega)).1
          simp only [approxOde, show N - (r + 1) < N by omega, ↓reduceIte, hgt,
            show N - (N - (r + 1) + 1) = r by omega] at hs
          dsimp only [backwardTerminalVal]
          simp only [hgt, hs, ih (by omega), min_self]
    have hs := (approxOde_right_terminal le_rfl hData hN hk).1
    simp only [hgt] at hs ⊢; rw [hs, hbt (N - (k + 1)) (by omega), hbt (N - m) (by omega), min_self]
  · have hstrict := strictMono_gridTime (lt_of_le_of_ne hT (Ne.symm hT0)) hN
    rcases Nat.eq_or_lt_of_le (hstrict.le_iff_le.mp hmem.1) with rfl | hlt
    · rw [show N - k = (N - (k + 1)) + 1 by omega]
      simp only [backwardTerminalVal, approxOde, hk, ↓reduceIte,
        show N - (N - (k + 1) + 1) = k by omega]
    · have hmk1 : m = k + 1 := by have := hstrict.le_iff_le.mp hmem.2; omega
      subst hmk1; rw [(approxOde_right_terminal hT hData hN hk).1]
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hN_eq | hltN
      · rw [show N - (k + 1) = 0 by omega, show k + 1 = N by omega,
          backwardTerminalVal, min_self]
      · rw [show N - (k + 1) = (N - (k + 2)) + 1 by omega]
        simp only [backwardTerminalVal, show N - (N - (k + 2) + 1) = k + 1 by omega,
          min_eq_left_iff]; exact min_le_right _ _

/-- On `[t^k_N, t^{k+1}_N]` (`N ≥ 1`, `k < N`), `approxSol Q g h T N t i` agrees with
`min (approxOde Q g h T N k t i) (g t i)`. -/
theorem approxSol_eq_min (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T)
    {N k : ℕ} (hN : 1 ≤ N) (hk : k < N)
    {t : ℝ} (ht : t ∈ Set.Icc (gridTime T N k) (gridTime T N (k + 1))) (i : S) :
    approxSol Q g h T N t i = min (approxOde Q g h T N k t i) (g t i) := by
  have ht0T : t ∈ Set.Icc 0 T := gridTime_Icc_subset hT hN hk ht
  have hsol_on : approxSol Q g h T N t i = approxSolOnHorizon Q g h T N t i := by
    simp only [approxSol]; split_ifs with h0 h1
    · have ht0 := le_antisymm h0 ht0T.1; subst ht0; rfl
    · have htT := le_antisymm ht0T.2 h1; subst htT; rfl
    · rfl
  rw [hsol_on]; simp only [approxSolOnHorizon]
  split_ifs with h_mem
  · set k₀ := Classical.choose (exists_gridTime_mem_Icc h_mem.1 h_mem.2.1 h_mem.2.2)
    obtain ⟨hk₀_lt, hk₀_mem⟩ := Classical.choose_spec
      (exists_gridTime_mem_Icc h_mem.1 h_mem.2.1 h_mem.2.2)
    by_cases hT0 : T = 0
    · subst hT0; have ht0 := le_antisymm ht0T.2 ht0T.1; subst ht0
      have hm := min_approxOde_eq_terminalVal le_rfl hData hN (m := 0) (Nat.zero_le N) i
      rw [gridTime_zero] at hm; exact (hm k₀ hk₀_lt hk₀_mem).trans (hm k hk ht).symm
    · have hstrict := strictMono_gridTime (lt_of_le_of_ne hT (Ne.symm hT0)) hN
      by_cases hkk : k₀ = k
      · subst hkk; rfl
      · have hmatch {m : ℕ} (hm : m ≤ N) (ht_eq : t = gridTime T N m) :
            min (approxOde Q g h T N k₀ t i) (g t i) = min (approxOde Q g h T N k t i) (g t i) := by
          rw [ht_eq]; exact (min_approxOde_eq_terminalVal hT hData hN hm i k₀ hk₀_lt
            (ht_eq ▸ hk₀_mem)).trans
            (min_approxOde_eq_terminalVal hT hData hN hm i k hk (ht_eq ▸ ht)).symm
        rcases lt_or_gt_of_ne hkk with hlt | hgt
        · exact hmatch (by omega)
            (le_antisymm (hk₀_mem.2.trans (hstrict.monotone (Nat.succ_le_of_lt hlt))) ht.1)
        · exact hmatch (by omega)
            (le_antisymm (ht.2.trans (hstrict.monotone (Nat.succ_le_of_lt hgt))) hk₀_mem.1)
  · exact absurd ⟨hT, hN, ht0T⟩ h_mem

/-- Terminal value matching:
`approxOde Q g h T N k (t^{k+1}_N) = approxSol Q g h T N (t^{k+1}_N)`. -/
theorem approxOde_right (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T)
    {N k : ℕ} (hN : 1 ≤ N) (hk : k < N) :
    approxOde Q g h T N k (gridTime T N (k + 1)) =
      approxSol Q g h T N (gridTime T N (k + 1)) := by
  ext i; rw [approxSol_eq_min hT hData hN hk ⟨gridTime_mono hT hN (Nat.le_succ k), le_rfl⟩ i,
    min_approxOde_eq_terminalVal hT hData hN (m := k + 1) (by omega) i k hk
      ⟨gridTime_mono hT hN (Nat.le_succ k), le_rfl⟩,
    (approxOde_right_terminal hT hData hN hk).1]

/-- Terminal boundary condition `approxSol Q g h T N T i = g T i` for `N ≥ 1`. -/
theorem approxSol_terminal (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T)
    {N : ℕ} (hN : 1 ≤ N) (i : S) : approxSol Q g h T N T i = g T i := by
  have ht : T ∈ Set.Icc (gridTime T N (N - 1)) (gridTime T N (N - 1 + 1)) := by
    rw [show N - 1 + 1 = N by omega, gridTime_self hN]
    exact ⟨(gridTime_mem_Icc hT hN (k := N - 1) (by omega)).2, le_rfl⟩
  rw [approxSol_eq_min hT hData hN (by omega) ht i]
  have hr := (approxOde_right_terminal hT hData hN (k := N - 1) (by omega)).1
  rw [show N - 1 + 1 = N by omega, gridTime_self hN, Nat.sub_self,
    backwardTerminalVal, gridTime_self hN] at hr; rw [hr, min_self]

/-- Unilateral upper obstacle `approxSol Q g h T N t i ≤ g t i` on `[0, T]` for `N ≥ 1`. -/
theorem approxSol_le_g (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (i : S) :
    approxSol Q g h T N t i ≤ g t i := by
  obtain ⟨k, hk, hmem⟩ := exists_gridTime_mem_Icc hT hN ht
  rw [approxSol_eq_min hT hData hN hk hmem i]; exact min_le_right _ _

/-! ### 4. A Priori Bounds, Equicontinuity, Stability & Existence (Section 5) -/

private lemma approxOde_step_le_gronwall (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T)
    {N k : ℕ} (hN : 1 ≤ N) (hk : k < N)
    (hb_bound : ∀ i, |approxSol Q g h T N (gridTime T N (k + 1)) i| ≤
      gronwallBound (boundG g T) ((Fintype.card S : ℝ) * boundQ Q T) (boundH h T)
        (T - gridTime T N (k + 1)))
    {t : ℝ} (ht : t ∈ Set.Icc (gridTime T N k) (gridTime T N (k + 1))) (i : S) :
    |approxOde Q g h T N k t i| ≤
      gronwallBound (boundG g T) ((Fintype.card S : ℝ) * boundQ Q T) (boundH h T) (T - t) := by
  let d := (Fintype.card S : ℝ); let M_Q := boundQ Q T; let M_h := boundH h T
  let M := fun s ↦ gronwallBound (boundG g T) (d * M_Q) M_h (T - s)
  obtain ⟨hMQ_nn, hMQ⟩ := boundQ_spec hT hData; obtain ⟨hMh_nn, hMh⟩ := boundH_spec hT hData
  obtain ⟨hMg_nn, _⟩ := boundG_spec hT hData
  let a := gridTime T N k; let b := gridTime T N (k + 1)
  let ψ := approxOde Q g h T N k; let f_rev : ℝ → (S → ℝ) := fun τ ↦ ψ (b - τ)
  have hψ_cont : ContinuousOn ψ (Set.Icc a b) :=
    fun s hs ↦ (approxOde_hasDerivWithinAt hT hData hN hk hs).continuousWithinAt
  have hf_cont : ContinuousOn f_rev (Set.Icc 0 (b - a)) :=
    hψ_cont.comp ((continuous_const (y := b)).sub continuous_id).continuousOn
      fun τ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hf_deriv : ∀ τ ∈ Set.Ico 0 (b - a),
      HasDerivWithinAt f_rev (fun j ↦ Ham (b - τ) j (f_rev τ)) (Set.Ici τ) τ := by
    intro τ hτ; have hbt : b - τ ∈ Set.Icc a b := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hg : HasDerivWithinAt (fun s : ℝ ↦ b - s) (-1 : ℝ) (Set.Icc τ (b - a)) τ :=
      ((hasDerivAt_id τ).const_sub b).hasDerivWithinAt
    have hmaps : Set.MapsTo (fun s : ℝ ↦ b - s) (Set.Icc τ (b - a)) (Set.Icc a b) :=
      fun s hs ↦ ⟨by linarith [hs.2], by linarith [hτ.1, hs.1]⟩
    have hc := (approxOde_hasDerivWithinAt hT hData hN hk hbt).scomp τ hg hmaps
    have heq_d : (-1 : ℝ) • (fun j ↦ -Ham (b - τ) j (approxOde Q g h T N k (b - τ))) =
        fun j ↦ Ham (b - τ) j (f_rev τ) := by ext j; dsimp only [f_rev, ψ]; simp
    refine (heq_d ▸ hc).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Iio (b - a), isOpen_Iio, hτ.2, fun s hs ↦ ⟨hs.2, le_of_lt hs.1⟩⟩)
  have hb_le_T : b ≤ T := (gridTime_mem_Icc hT hN (k := k + 1) (by omega)).2
  have hf0 : ‖f_rev 0‖ ≤ M b :=
    (pi_norm_le_iff_of_nonneg (hMg_nn.trans
      (le_gronwallBound hMg_nn (by positivity) hMh_nn (sub_nonneg.mpr hb_le_T)))).mpr fun j ↦ by
      dsimp only [f_rev, ψ]; rw [sub_zero, approxOde_right hT hData hN hk]; exact hb_bound j
  have hf_bound : ∀ τ ∈ Set.Ico 0 (b - a),
      ‖(fun j ↦ Ham (b - τ) j (f_rev τ))‖ ≤ (d * M_Q) * ‖f_rev τ‖ + M_h := by
    intro τ hτ; have hbt : b - τ ∈ Set.Icc 0 T := ⟨by
      linarith [(gridTime_mem_Icc hT hN (k := k) (by omega)).1, hτ.2], by linarith [hb_le_T, hτ.1]⟩
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦
      hamiltonian_abs_le_of_bounds hData hMQ_nn hbt (hMQ _ hbt) (hMh _ hbt) j (f_rev τ)
  exact ((norm_le_pi_norm (ψ t) i).trans_eq (by simp [f_rev])).trans
    ((norm_le_gronwallBound_of_norm_deriv_right_le hf_cont hf_deriv hf0 hf_bound
      (b - t) ⟨sub_nonneg.mpr ht.2, sub_le_sub_left ht.1 b⟩).trans_eq
      (by rw [sub_zero]; dsimp only [M]; rw [gronwallBound_add]; congr 1; ring))
private lemma approxOde_le_gronwall (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T) {N : ℕ}
    (hN : 1 ≤ N) :
    let M := fun t ↦
      gronwallBound (boundG g T) ((Fintype.card S : ℝ) * boundQ Q T) (boundH h T) (T - t)
    (∀ k < N, ∀ t ∈ Set.Icc (gridTime T N k) (gridTime T N (k + 1)), ∀ i,
      |approxOde Q g h T N k t i| ≤ M t) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ i, |approxSol Q g h T N t i| ≤ M t) := by
  intro M; obtain ⟨hMQ_nn, _⟩ := boundQ_spec hT hData; obtain ⟨hMh_nn, _⟩ := boundH_spec hT hData
  obtain ⟨hMg_nn, hMg⟩ := boundG_spec hT hData
  have hM_ge {t : ℝ} (ht : t ≤ T) : boundG g T ≤ M t :=
    le_gronwallBound hMg_nn (by positivity) hMh_nn (sub_nonneg.mpr ht)
  have hind_node : ∀ r ≤ N, ∀ i,
      |approxSol Q g h T N (gridTime T N (N - r)) i| ≤ M (gridTime T N (N - r)) := by
    intro r; induction r with
    | zero => intro _ i; rw [Nat.sub_zero, gridTime_self hN, approxSol_terminal hT hData hN i]
              exact (hMg T (right_mem_Icc.mpr hT) i).trans (hM_ge le_rfl)
    | succ r ih =>
        intro hr i; let k := N - (r + 1); have hk : k < N := by omega
        have hψk := approxOde_step_le_gronwall hT hData hN hk
          (fun j ↦ (show k + 1 = N - r by omega) ▸ ih (by omega) j)
          ⟨le_rfl, gridTime_mono hT hN (Nat.le_succ k)⟩ i
        have hgk := (hMg _ (gridTime_mem_Icc hT hN (k := k) (by omega)) i).trans
          (hM_ge (gridTime_mem_Icc hT hN (k := k) (by omega)).2)
        rw [approxSol_eq_min hT hData hN hk ⟨le_rfl, gridTime_mono hT hN (Nat.le_succ k)⟩ i, abs_le]
        exact ⟨le_min (abs_le.mp hψk).1 (abs_le.mp hgk).1,
          (min_le_left _ _).trans (abs_le.mp hψk).2⟩
  have hψ_all : ∀ k < N, ∀ t ∈ Set.Icc (gridTime T N k) (gridTime T N (k + 1)), ∀ i,
      |approxOde Q g h T N k t i| ≤ M t := fun k hk t ht i ↦
    approxOde_step_le_gronwall hT hData hN hk
      (fun j ↦ (show k + 1 = N - (N - (k + 1)) by omega) ▸
        hind_node (N - (k + 1)) (by omega) j) ht i
  refine ⟨hψ_all, fun t ht i ↦ ?_⟩
  obtain ⟨k, hk, hmem⟩ := exists_gridTime_mem_Icc hT hN ht
  rw [approxSol_eq_min hT hData hN hk hmem i, abs_le]
  have hψt := hψ_all k hk t hmem i; have hgt := (hMg t ht i).trans (hM_ge ht.2)
  exact ⟨le_min (abs_le.mp hψt).1 (abs_le.mp hgt).1, (min_le_left _ _).trans (abs_le.mp hψt).2⟩
/-- Lemma 5.1 (`lm:phi_N_boundness`): uniform `L∞` bound on `approxSol Q g h T N` over `[0, T]`
independent of `N ≥ 1`. -/
theorem approxSol_bound (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T) :
    ∃ C₁ ≥ 0, ∀ N ≥ 1, ∀ t ∈ Set.Icc 0 T, ∀ i, |approxSol Q g h T N t i| ≤ C₁ := by
  obtain ⟨hMQ_nn, _⟩ := boundQ_spec hT hData; obtain ⟨hMh_nn, _⟩ := boundH_spec hT hData
  obtain ⟨hMg_nn, _⟩ := boundG_spec hT hData
  exact ⟨_, hMg_nn.trans (le_gronwallBound hMg_nn (by positivity) hMh_nn hT),
    fun N hN t ht i ↦ ((approxOde_le_gronwall hT hData hN).2 t ht i).trans
      (gronwallBound_mono hMg_nn hMh_nn (by positivity) (by linarith [ht.1]))⟩
/-- Lemma 5.2 (`lm:continuous_psi`): uniform Lipschitz bound on `approxOde Q g h T N k` on each
grid subinterval `[t^k_N, t^{k+1}_N]` independent of `N ≥ 1` and `k < N`. -/
theorem approxOde_lipschitz (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T) :
    ∃ C₂ ≥ 0, ∀ N ≥ 1, ∀ k < N,
      ∀ s ∈ Set.Icc (gridTime T N k) (gridTime T N (k + 1)),
      ∀ r ∈ Set.Icc (gridTime T N k) (gridTime T N (k + 1)),
      ∀ i, |approxOde Q g h T N k s i - approxOde Q g h T N k r i| ≤ C₂ * |s - r| := by
  let d := (Fintype.card S : ℝ); let M_Q := boundQ Q T; let M_h := boundH h T
  let C₁ := gronwallBound (boundG g T) (d * M_Q) M_h T; let C₂ := d * M_Q * C₁ + M_h
  obtain ⟨hMQ_nn, hMQ⟩ := boundQ_spec hT hData; obtain ⟨hMh_nn, hMh⟩ := boundH_spec hT hData
  obtain ⟨hMg_nn, _⟩ := boundG_spec hT hData
  have hC₁_nn : 0 ≤ C₁ := hMg_nn.trans (le_gronwallBound hMg_nn (by positivity) hMh_nn hT)
  refine ⟨C₂, by positivity, fun N hN k hk s hs r hr i ↦ ?_⟩
  have hsub := gridTime_Icc_subset hT hN hk
  have hbound_deriv : ∀ t ∈ Set.Icc (gridTime T N k) (gridTime T N (k + 1)),
      ‖(fun j ↦ -Ham t j (approxOde Q g h T N k t))‖ ≤ C₂ := by
    intro t ht; rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
    rw [Real.norm_eq_abs, abs_neg]
    have hψ_norm : ‖approxOde Q g h T N k t‖ ≤ C₁ :=
      (pi_norm_le_iff_of_nonneg hC₁_nn).mpr fun m ↦
        ((approxOde_le_gronwall hT hData hN).1 k hk t ht m).trans
          (gronwallBound_mono hMg_nn hMh_nn (by positivity) (by linarith [(hsub ht).1]))
    refine (hamiltonian_abs_le_of_bounds hData hMQ_nn (hsub ht)
      (hMQ t (hsub ht)) (hMh t (hsub ht)) j (approxOde Q g h T N k t)).trans ?_
    dsimp only [C₂, d, M_Q, M_h]; gcongr
  exact (norm_le_pi_norm (approxOde Q g h T N k s - approxOde Q g h T N k r) i).trans
    ((Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ approxOde_hasDerivWithinAt hT hData hN hk ht)
      hbound_deriv (convex_Icc _ _) hr hs).trans_eq (by rw [Real.norm_eq_abs]))

private lemma abs_min_sub_min_le (a₁ b₁ a₂ b₂ : ℝ) :
    |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  have ha := abs_le.mp (le_max_left |a₁ - a₂| |b₁ - b₂|)
  have hb := abs_le.mp (le_max_right |a₁ - a₂| |b₁ - b₂|)
  rcases le_total a₁ b₁ with h1 | h1 <;> rcases le_total a₂ b₂ with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]; exact le_max_left _ _
  · rw [min_eq_left h1, min_eq_right h2, abs_le]; exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right h1, min_eq_left h2, abs_le]; exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right h1, min_eq_right h2]; exact le_max_right _ _
private lemma lipschitz_glue_Icc {f : ℝ → ℝ} {a b c C : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : ∀ s ∈ Set.Icc a b, ∀ r ∈ Set.Icc a b, |f s - f r| ≤ C * |s - r|)
    (h2 : ∀ s ∈ Set.Icc b c, ∀ r ∈ Set.Icc b c, |f s - f r| ≤ C * |s - r|) :
    ∀ s ∈ Set.Icc a c, ∀ r ∈ Set.Icc a c, |f s - f r| ≤ C * |s - r| := by
  intro s hs r hr; rcases le_total s b with hsb | hsb <;> rcases le_total r b with hrb | hrb
  · exact h1 s ⟨hs.1, hsb⟩ r ⟨hr.1, hrb⟩
  · have htri := (abs_sub_le (f s) (f b) (f r)).trans
      (add_le_add (h1 s ⟨hs.1, hsb⟩ b ⟨hab, le_rfl⟩) (h2 b ⟨le_rfl, hbc⟩ r ⟨hrb, hr.2⟩))
    rw [abs_of_nonpos (sub_nonpos.mpr hsb), abs_of_nonpos (sub_nonpos.mpr hrb)] at htri
    rw [abs_of_nonpos (sub_nonpos.mpr (hsb.trans hrb))]; linarith
  · have htri := (abs_sub_le (f s) (f b) (f r)).trans
      (add_le_add (h2 s ⟨hsb, hs.2⟩ b ⟨le_rfl, hbc⟩) (h1 b ⟨hab, le_rfl⟩ r ⟨hr.1, hrb⟩))
    rw [abs_of_nonneg (sub_nonneg.mpr hsb), abs_of_nonneg (sub_nonneg.mpr hrb)] at htri
    rw [abs_of_nonneg (sub_nonneg.mpr (hrb.trans hsb))]; linarith
  · exact h2 s ⟨hsb, hs.2⟩ r ⟨hrb, hr.2⟩
private lemma min_eq_left_of_min_lt_right {a b : ℝ} (h : min a b < b) : min a b = a := by
  by_cases hab : a ≤ b
  · exact min_eq_left hab
  · rw [min_eq_right (le_of_not_ge hab)] at h; exact absurd h (lt_irrefl b)

/-- Lemma 5.3 (`lm:equicontinuous`): uniform Lipschitz continuity of `approxSol Q g h T N` on
`[0, T]` independent of `N ≥ 1`. -/
theorem approxSol_lipschitz (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T) :
    ∃ C₃ ≥ 0, ∀ N ≥ 1, ∀ s ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc 0 T, ∀ i,
      |approxSol Q g h T N s i - approxSol Q g h T N r i| ≤ C₃ * |s - r| := by
  obtain ⟨L_g, hLg⟩ := hData.lipschitzOnWith_g
  obtain ⟨C₂, hC₂_nn, hψ_lip⟩ := approxOde_lipschitz hT hData
  refine ⟨max (L_g : ℝ) C₂, le_max_of_le_right hC₂_nn, fun N hN s hs r hr i ↦ ?_⟩
  have hcell {k : ℕ} (hk : k < N) :
      LipOn (approxSol Q g h T N) (Set.Icc (gridTime T N k) (gridTime T N (k + 1)))
        (max (L_g : ℝ) C₂) := by
    intro s' hs' r' hr' j
    have hsub := gridTime_Icc_subset hT hN hk
    rw [approxSol_eq_min hT hData hN hk hs' j, approxSol_eq_min hT hData hN hk hr' j]
    refine (abs_min_sub_min_le _ _ _ _).trans (max_le
      ((hψ_lip N hN k hk s' hs' r' hr' j).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))) ?_)
    have hg_dist := (hLg j).dist_le_mul s' (hsub hs') r' (hsub hr')
    simp only [Real.dist_eq] at hg_dist
    exact hg_dist.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hind : ∀ m ≤ N, ∀ s' ∈ Set.Icc (gridTime T N 0) (gridTime T N m),
      ∀ r' ∈ Set.Icc (gridTime T N 0) (gridTime T N m),
        |approxSol Q g h T N s' i - approxSol Q g h T N r' i| ≤ max (L_g : ℝ) C₂ * |s' - r'| := by
    intro m; induction m with
    | zero => intro _ s' hs' r' hr'; have hs0 := le_antisymm hs'.2 hs'.1
              have hr0 := le_antisymm hr'.2 hr'.1; subst hs0; subst hr0; simp
    | succ m ih =>
        intro hm
        exact lipschitz_glue_Icc (gridTime_mono hT hN (Nat.zero_le m))
          (gridTime_mono hT hN (Nat.le_succ m)) (ih (by omega))
          (fun s' hs' r' hr' ↦ hcell (k := m) (by omega) s' hs' r' hr' i)
  exact hind N le_rfl s (by rwa [gridTime_zero, gridTime_self hN])
    r (by rwa [gridTime_zero, gridTime_self hN])
/-- Lemma 5.4 (`lm:u_stability_N`): discrete `(Z3)` inequality at every differentiable point
`t ∈ (0, T)` (including grid nodes via left-hand derivative) where `φ_N(t, i) < g(t, i)`. -/
theorem approxSol_u_stability (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (i : S)
    (hlt : approxSol Q g h T N t i < g t i)
    (hdiff : DifferentiableAt ℝ (fun s ↦ approxSol Q g h T N s i) t) :
    deriv (fun s ↦ approxSol Q g h T N s i) t ≤
      -zachrissonHamiltonian Q h T t i (approxSol Q g h T N t) := by
  obtain ⟨k, hk, hmem_Ioc⟩ := exists_gridTime_mem_Ioc hT hN (Set.Ioo_subset_Ioc_self ht)
  let a := gridTime T N k; let b := gridTime T N (k + 1)
  have hmem_Icc : t ∈ Set.Icc a b := ⟨hmem_Ioc.1.le, hmem_Ioc.2⟩
  have hev_lt : ∀ᶠ s in 𝓝 t, approxSol Q g h T N s i < g s i := by
    have hsub_at := hdiff.continuousAt.sub
      ((hData.continuousOn_g i).continuousAt (Icc_mem_nhds ht.1 ht.2))
    filter_upwards [hsub_at.eventually (Iio_mem_nhds (sub_lt_zero.mpr hlt))] with s hs
    exact sub_lt_zero.mp hs
  have hIoc_nhds : Set.Ioc a b ∈ nhdsWithin t (Set.Iic t) :=
    mem_nhdsWithin.mpr ⟨Set.Ioi a, isOpen_Ioi, hmem_Ioc.1, fun s hs ↦ ⟨hs.1, hs.2.trans hmem_Ioc.2⟩⟩
  have hev_eq : (fun s ↦ approxSol Q g h T N s i) =ᶠ[nhdsWithin t (Set.Iic t)]
      (fun s ↦ approxOde Q g h T N k s i) := by
    filter_upwards [nhdsWithin_le_nhds hev_lt, hIoc_nhds] with s hslt hsIoc
    rw [approxSol_eq_min hT hData hN hk ⟨hsIoc.1.le, hsIoc.2⟩ i] at hslt ⊢
    exact min_eq_left_of_min_lt_right hslt
  have ht_eq : approxSol Q g h T N t i = approxOde Q g h T N k t i := by
    rw [approxSol_eq_min hT hData hN hk hmem_Icc i] at hlt ⊢; exact min_eq_left_of_min_lt_right hlt
  have hd_sol := hdiff.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq hev_eq.symm ht_eq.symm
  have hd_ode_Iic := (hasDerivWithinAt_apply (approxOde_hasDerivWithinAt hT hData hN hk hmem_Icc) i)
    |>.mono_of_mem_nhdsWithin (Filter.mem_of_superset hIoc_nhds Set.Ioc_subset_Icc_self)
  have hderiv_eq : deriv (fun s ↦ approxSol Q g h T N s i) t =
      -Ham t i (approxOde Q g h T N k t) := by
    simpa using congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((uniqueDiffWithinAt_Iic t).eq hd_sol hd_ode_Iic)
  rw [hderiv_eq, neg_le_neg_iff]
  refine zachrissonHamiltonian_mono_offDiag hData (Set.Ioo_subset_Icc_self ht) i ht_eq fun j _ ↦ ?_
  rw [approxSol_eq_min hT hData hN hk hmem_Icc j]; exact min_le_left _ _
omit [Nonempty S] in private lemma intervalIntegrable_hamiltonian (hData : IsMarkovGameData Q g h T)
    {w : ℝ → S → ℝ} {a b : ℝ} (hab : a ≤ b) (hsub : Set.Icc a b ⊆ Set.Icc 0 T)
    (hw : ContinuousOn w (Set.Icc a b)) (i : S) :
    IntervalIntegrable (fun t ↦ Ham t i (w t)) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hab]
  exact ContinuousOn.comp (g := fun p : ℝ × (S → ℝ) ↦ zachrissonHamiltonian Q h T p.1 i p.2)
    (f := fun t : ℝ ↦ (t, w t)) (zachrissonHamiltonian_continuousOn hData i)
    (continuousOn_id.prodMk hw) (fun t ht ↦ ⟨hsub ht, Set.mem_univ _⟩)
omit [Nonempty S] in private lemma approxSol_small_interval_bound (hData : IsMarkovGameData Q g h T)
    {C₃ C' δ : ℝ} (hC₃_nn : 0 ≤ C₃) (hC'_nn : 0 ≤ C') {N : ℕ}
    (hlip_sol : LipOn (approxSol Q g h T N) (Set.Icc 0 T) C₃)
    (hH_bound : ∀ {t : ℝ}, t ∈ Set.Icc 0 T → ∀ i, |Ham t i (approxSol Q g h T N t)| ≤ C')
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (hlen : b - a ≤ δ) (i : S) :
    |approxSol Q g h T N b i - approxSol Q g h T N a i +
      ∫ t in a..b, Ham t i (approxSol Q g h T N t)| ≤ (C₃ + C') * δ := by
  have hsub := Set.Icc_subset_Icc ha hb
  have h1 : |approxSol Q g h T N b i - approxSol Q g h T N a i| ≤ C₃ * δ :=
    (hlip_sol b ⟨ha.trans hab, hb⟩ a ⟨ha, hab.trans hb⟩ i).trans
      ((le_of_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hab)])).trans
        (mul_le_mul_of_nonneg_left hlen hC₃_nn))
  have h2 : |∫ t in a..b, Ham t i (approxSol Q g h T N t)| ≤ C' * δ :=
    (intervalIntegral.abs_integral_le_integral_abs hab).trans
      ((intervalIntegral.integral_mono_on hab (intervalIntegrable_hamiltonian hData hab hsub
        (continuousOn_of_component_lipschitz hC₃_nn fun s hs r hr j ↦
          hlip_sol s (hsub hs) r (hsub hr) j) i).abs
        intervalIntegrable_const fun t ht ↦ hH_bound (hsub ht) i).trans
        (by
          simp only [intervalIntegral.integral_const, smul_eq_mul]
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlen hC'_nn))
  exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
private lemma approxSol_grid_cell_ge (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T)
    {C₂ C₃ M_Q : ℝ} (hC₂_nn : 0 ≤ C₂) (hC₃_nn : 0 ≤ C₃) (hMQ_nn : 0 ≤ M_Q)
    {N k : ℕ} (hN : 1 ≤ N) (hk : k < N)
    (hlip_ode : LipOn (approxOde Q g h T N k)
      (Set.Icc (gridTime T N k) (gridTime T N (k + 1))) C₂)
    (hlip_sol : LipOn (approxSol Q g h T N) (Set.Icc 0 T) C₃)
    (hlip_H : ∀ t ∈ Set.Icc 0 T, ∀ (i : S) (w₁ w₂ : S → ℝ),
      |Ham t i w₁ - Ham t i w₂| ≤ (Fintype.card S : ℝ) * M_Q * ‖w₁ - w₂‖) (i : S) :
    approxSol Q g h T N (gridTime T N (k + 1)) i - approxSol Q g h T N (gridTime T N k) i ≥
      -(∫ t in (gridTime T N k)..(gridTime T N (k + 1)), Ham t i (approxSol Q g h T N t)) -
        (Fintype.card S : ℝ) * M_Q * (C₂ + C₃) * (T / (N : ℝ)) ^ 2 := by
  let tk := gridTime T N k; let tk1 := gridTime T N (k + 1); let d := (Fintype.card S : ℝ)
  have htk_le := gridTime_mono hT hN (Nat.le_succ k)
  have hsub_0T := gridTime_Icc_subset hT hN hk
  have hright : approxSol Q g h T N tk1 i = approxOde Q g h T N k tk1 i := by
    rw [approxOde_right hT hData hN hk]
  have hleft : approxSol Q g h T N tk i ≤ approxOde Q g h T N k tk i :=
    (approxSol_eq_min hT hData hN hk ⟨le_rfl, htk_le⟩ i).trans_le (min_le_left _ _)
  have hftc : approxOde Q g h T N k tk1 i - approxOde Q g h T N k tk i =
      -(∫ t in tk..tk1, Ham t i (approxOde Q g h T N k t)) := by
    have hψ_lip : LipschitzOnWith ⟨C₂, hC₂_nn⟩ (fun t ↦ approxOde Q g h T N k t i)
        (Set.uIcc tk tk1) := by
      rw [Set.uIcc_of_le htk_le]
      exact LipschitzOnWith.of_dist_le_mul fun s hs r hr ↦ hlip_ode s hs r hr i
    have h1 := hψ_lip.absolutelyContinuousOnInterval.integral_deriv_eq_sub
    have h2 : ∀ᵐ t ∂volume, t ∈ Set.uIoc tk tk1 →
        deriv (fun s ↦ approxOde Q g h T N k s i) t = -Ham t i (approxOde Q g h T N k t) := by
      filter_upwards [(Set.to_countable ({tk, tk1} : Set ℝ)).ae_notMem volume] with t hne htmem
      rw [Set.uIoc_of_le htk_le] at htmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
      have ht_Ioo : t ∈ Set.Ioo tk tk1 := ⟨htmem.1, lt_of_le_of_ne htmem.2 hne.2⟩
      exact ((hasDerivWithinAt_apply (approxOde_hasDerivWithinAt hT hData hN hk
        ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩) i).hasDerivAt (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)).deriv
    have h2' := intervalIntegral.integral_congr_ae h2
    rw [intervalIntegral.integral_neg] at h2'; linarith
  have hdiff_H : ∀ t ∈ Set.Icc tk tk1, Ham t i (approxOde Q g h T N k t) ≤
      Ham t i (approxSol Q g h T N t) + d * M_Q * (C₂ + C₃) * (T / (N : ℝ)) := by
    intro t ht
    have hnorm_diff : ‖approxOde Q g h T N k t - approxSol Q g h T N t‖ ≤
        (C₂ + C₃) * (T / (N : ℝ)) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
      have hlen : tk1 - t ≤ T / (N : ℝ) := by have := gridTime_sub_succ T N k; linarith [ht.1]
      exact ((by rw [show approxOde Q g h T N k tk1 j = approxSol Q g h T N tk1 j by
        rw [approxOde_right hT hData hN hk]]; exact abs_sub_le _ _ _ :
        |approxOde Q g h T N k t j - approxSol Q g h T N t j| ≤ _).trans
        (add_le_add (hlip_ode t ht tk1 ⟨htk_le, le_rfl⟩ j)
          (hlip_sol tk1 (hsub_0T ⟨htk_le, le_rfl⟩) t (hsub_0T ht) j))).trans
        (by rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub, abs_of_nonneg (sub_nonneg.mpr ht.2)]
            exact (add_le_add (mul_le_mul_of_nonneg_left hlen hC₂_nn)
              (mul_le_mul_of_nonneg_left hlen hC₃_nn)).trans_eq (by ring))
    have hlip_t := (abs_sub_le_iff.mp (hlip_H t (hsub_0T ht) i
      (approxOde Q g h T N k t) (approxSol Q g h T N t))).1
    have hmul := mul_le_mul_of_nonneg_left hnorm_diff (by positivity : 0 ≤ d * M_Q); linarith
  have hint_sol := intervalIntegrable_hamiltonian hData htk_le hsub_0T
    (continuousOn_of_component_lipschitz hC₃_nn fun s hs r hr j ↦
      hlip_sol s (hsub_0T hs) r (hsub_0T hr) j) i
  have hint_le : ∫ t in tk..tk1, Ham t i (approxOde Q g h T N k t) ≤
      (∫ t in tk..tk1, Ham t i (approxSol Q g h T N t)) +
        d * M_Q * (C₂ + C₃) * (T / (N : ℝ)) ^ 2 :=
    (intervalIntegral.integral_mono_on htk_le (intervalIntegrable_hamiltonian hData htk_le
      hsub_0T (fun t ht ↦ (approxOde_hasDerivWithinAt hT hData hN hk ht).continuousWithinAt) i)
      (hint_sol.add intervalIntegrable_const) hdiff_H).trans_eq (by
        rw [intervalIntegral.integral_add hint_sol intervalIntegrable_const]
        simp only [intervalIntegral.integral_const, smul_eq_mul, gridTime_sub_succ]; ring)
  dsimp only [d] at hint_le; linarith
private lemma approxSol_grid_sum_ge (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T)
    {C₂ C₃ M_Q : ℝ} (hC₂_nn : 0 ≤ C₂) (hC₃_nn : 0 ≤ C₃) (hMQ_nn : 0 ≤ M_Q)
    {N m n : ℕ} (hN : 1 ≤ N) (hmn : m ≤ n) (hn : n ≤ N)
    (hlip_ode : ∀ k < N, LipOn (approxOde Q g h T N k)
      (Set.Icc (gridTime T N k) (gridTime T N (k + 1))) C₂)
    (hlip_sol : LipOn (approxSol Q g h T N) (Set.Icc 0 T) C₃)
    (hlip_H : ∀ t ∈ Set.Icc 0 T, ∀ (i : S) (w₁ w₂ : S → ℝ),
      |Ham t i w₁ - Ham t i w₂| ≤ (Fintype.card S : ℝ) * M_Q * ‖w₁ - w₂‖) (i : S) :
    approxSol Q g h T N (gridTime T N n) i - approxSol Q g h T N (gridTime T N m) i ≥
      -(∫ t in (gridTime T N m)..(gridTime T N n), Ham t i (approxSol Q g h T N t)) -
        (Fintype.card S : ℝ) * M_Q * (C₂ + C₃) * T ^ 2 / (N : ℝ) := by
  let d := (Fintype.card S : ℝ)
  have htele := (Finset.sum_Ico_sub (fun k ↦ approxSol Q g h T N (gridTime T N k) i) hmn).symm
  have hint_sum : ∫ t in (gridTime T N m)..(gridTime T N n), Ham t i (approxSol Q g h T N t) =
      ∑ k ∈ Finset.Ico m n,
        ∫ t in (gridTime T N k)..(gridTime T N (k + 1)), Ham t i (approxSol Q g h T N t) := by
    symm; refine intervalIntegral.sum_integral_adjacent_intervals_Ico hmn fun k hk ↦ ?_
    have hsub := gridTime_Icc_subset hT hN (hk.2.trans_le hn)
    exact intervalIntegrable_hamiltonian hData (gridTime_mono hT hN (Nat.le_succ k)) hsub
      (continuousOn_of_component_lipschitz hC₃_nn fun s hs r hr j ↦
        hlip_sol s (hsub hs) r (hsub hr) j) i
  have hsum_ge := Finset.sum_le_sum (s := Finset.Ico m n) fun k hk ↦
    approxSol_grid_cell_ge hT hData hC₂_nn hC₃_nn hMQ_nn hN
      ((Finset.mem_Ico.mp hk).2.trans_le hn)
      (hlip_ode _ ((Finset.mem_Ico.mp hk).2.trans_le hn)) hlip_sol hlip_H i
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← hint_sum, Finset.sum_const,
    Nat.card_Ico, nsmul_eq_mul] at hsum_ge
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have herr : ((n - m : ℕ) : ℝ) * (d * M_Q * (C₂ + C₃) * (T / (N : ℝ)) ^ 2) ≤
      d * M_Q * (C₂ + C₃) * T ^ 2 / (N : ℝ) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : n - m ≤ N)) (by positivity)).trans_eq
      (by field_simp [hNpos.ne'])
  linarith
private lemma tendsto_integral_hamiltonian_of_unif (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T)
    {φ_seq : ℕ → ℝ → S → ℝ} {φ : ℝ → S → ℝ} (hcont_seq : ∀ l, ContinuousOn (φ_seq l) (Set.Icc 0 T))
    (hcont_φ : ContinuousOn φ (Set.Icc 0 T)) (hunif : UnifOnHorizon φ_seq φ T)
    {s r : ℝ} (hs : 0 ≤ s) (hsr : s < r) (hr : r ≤ T) (i : S) :
    Tendsto (fun l ↦ ∫ τ in s..r, Ham τ i (φ_seq l τ)) atTop (𝓝 (∫ τ in s..r, Ham τ i (φ τ))) := by
  obtain ⟨M_Q, hMQ_nn, hlip_H⟩ := zachrissonHamiltonian_lipschitz hT hData
  rw [Metric.tendsto_atTop]; intro ε hε; have hsr_pos : 0 < r - s := sub_pos.mpr hsr
  let c : ℝ := (Fintype.card S : ℝ) * M_Q + 1; have hc_pos : 0 < c := by positivity
  let η : ℝ := ε / ((r - s) * c); have hη_pos : 0 < η := by positivity
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (hunif η hη_pos)
  have hsub := Set.Icc_subset_Icc hs hr; refine ⟨L, fun l hl ↦ ?_⟩
  have hint_seq := intervalIntegrable_hamiltonian hData hsr.le hsub ((hcont_seq l).mono hsub) i
  have hint_φ := intervalIntegrable_hamiltonian hData hsr.le hsub (hcont_φ.mono hsub) i
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_seq hint_φ]
  have hint_le : |∫ τ in s..r, (Ham τ i (φ_seq l τ) - Ham τ i (φ τ))| ≤
      (r - s) * ((Fintype.card S : ℝ) * M_Q * η) :=
    (intervalIntegral.abs_integral_le_integral_abs hsr.le).trans
      ((intervalIntegral.integral_mono_on hsr.le (hint_seq.sub hint_φ).abs
        intervalIntegrable_const fun τ hτ ↦ (hlip_H τ (hsub hτ) i (φ_seq l τ) (φ τ)).trans
          (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact (hL l hl τ (hsub hτ)).le)
            (by positivity))).trans_eq
          (by simp only [intervalIntegral.integral_const, smul_eq_mul]))
  exact hint_le.trans_lt ((mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_right (lt_add_one ((Fintype.card S : ℝ) * M_Q)) hη_pos) hsr_pos).trans_eq
    (by dsimp only [η]; rw [← mul_assoc, mul_div_cancel₀ _ (mul_pos hsr_pos hc_pos).ne']))
omit [Nonempty S] in private lemma tendsto_right_average_hamiltonian
    (hData : IsMarkovGameData Q g h T)
    {φ : ℝ → S → ℝ} (hcont_φ : ContinuousOn φ (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (i : S) :
    Tendsto (fun δ : ℝ ↦ -(δ⁻¹ * ∫ τ in t..(t + δ), Ham τ i (φ τ)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-Ham t i (φ t))) := by
  refine Tendsto.neg ?_; rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  have hcont_H : ContinuousOn ((fun p : ℝ × (S → ℝ) ↦ Ham p.1 i p.2) ∘ (fun τ : ℝ ↦ (τ, φ τ)))
      (Set.Icc 0 T) :=
    (zachrissonHamiltonian_continuousOn hData i).comp
      (continuousOn_id.prodMk hcont_φ) fun τ hτ ↦ ⟨hτ, trivial⟩
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousAt_iff.mp
    (hcont_H.continuousAt (Icc_mem_nhds ht.1 ht.2)) (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (T - t), lt_min hδ₁ (sub_pos.mpr ht.2), fun δ hδ_pos hδ_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at hδ_dist
  have hcont_H_on : ContinuousOn (fun τ ↦ Ham τ i (φ τ)) (Set.uIcc t (t + δ)) := by
    rw [Set.uIcc_of_le (by linarith [hδ_pos.out])]
    exact hcont_H.mono (Set.Icc_subset_Icc ht.1.le
      (by linarith [lt_of_lt_of_le hδ_dist (min_le_right _ _)]))
  have hconst_int : Ham t i (φ t) = δ⁻¹ * ∫ _τ in t..(t + δ), Ham t i (φ t) := by
    simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hδ_pos.ne', one_mul]
  rw [Real.dist_eq, hconst_int, ← mul_sub, ← intervalIntegral.integral_sub
    hcont_H_on.intervalIntegrable intervalIntegrable_const,
    abs_mul, abs_of_pos (inv_pos.mpr hδ_pos)]
  have hint_bd : |∫ τ in t..(t + δ), (Ham τ i (φ τ) - Ham t i (φ t))| ≤ δ * (ε / 2) :=
    (intervalIntegral.abs_integral_le_integral_abs (by linarith [hδ_pos.out])).trans
      ((intervalIntegral.integral_mono_on (by linarith [hδ_pos.out])
        (hcont_H_on.sub continuousOn_const).norm.intervalIntegrable intervalIntegrable_const
        fun τ hτ ↦ le_of_lt (hδ₁_spec (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
          linarith [hτ.2, lt_of_lt_of_le hδ_dist (min_le_left _ _)]))).trans_eq
        (by simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]))
  exact ((mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr hδ_pos.le)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hδ_pos.ne', one_mul])).trans_lt (half_lt_self hε)
/-- Lemma 5.5 (`lm:v_stability_N`): discrete `(Z4)` integral lower bound for `approxSol` on any
subinterval `[s, r] ⊆ [0, T]` with error `O(1 / N)`. -/
theorem approxSol_v_stability (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T) :
    ∃ C₄ ≥ 0, ∀ N ≥ 1, ∀ s r : ℝ, 0 ≤ s → s < r → r ≤ T → ∀ i : S,
      approxSol Q g h T N r i - approxSol Q g h T N s i ≥
        -(∫ t in s..r, zachrissonHamiltonian Q h T t i (approxSol Q g h T N t)) -
          C₄ / (N : ℝ) := by
  obtain ⟨C₁, hC₁_nn, hbound_sol⟩ := approxSol_bound hT hData
  obtain ⟨C₂, hC₂_nn, hlip_ode⟩ := approxOde_lipschitz hT hData
  obtain ⟨C₃, hC₃_nn, hlip_sol⟩ := approxSol_lipschitz hT hData
  obtain ⟨M_Q, hMQ_nn, hlip_H⟩ := zachrissonHamiltonian_lipschitz hT hData
  obtain ⟨M_Q', hMQ'_nn, M_h, hMh_nn, hlin_H⟩ := zachrissonHamiltonian_linear_bound hT hData
  let d := (Fintype.card S : ℝ); let C' := d * M_Q' * C₁ + M_h
  let C₄ := (2 * C₃ + 2 * C') * T + d * M_Q * (C₂ + C₃) * T ^ 2
  have hH_bound (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (i : S) :
      |Ham t i (approxSol Q g h T N t)| ≤ C' := by
    refine (hlin_H t ht i _).trans ?_; dsimp only [C', d]
    have hnorm : ‖approxSol Q g h T N t‖ ≤ C₁ := (pi_norm_le_iff_of_nonneg hC₁_nn).mpr
      fun j ↦ (Real.norm_eq_abs _).trans_le (hbound_sol N hN t ht j)
    gcongr
  refine ⟨C₄, by positivity, fun N hN s r hs hsr hr i ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsmall {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (hl : b - a ≤ T / (N : ℝ)) :=
    (abs_le.mp (approxSol_small_interval_bound (δ := T / (N : ℝ)) hData
      hC₃_nn (by positivity) (hlip_sol N hN) (hH_bound N hN) ha hab hb hl i)).1
  obtain ⟨m, hm, hsm⟩ := exists_gridTime_mem_Icc hT hN ⟨hs, hsr.le.trans hr⟩
  obtain ⟨n, hn, hrn⟩ := exists_gridTime_mem_Icc hT hN ⟨hs.trans hsr.le, hr⟩
  by_cases hsame : r ≤ gridTime T N (m + 1)
  · have hsm_bd := hsmall hs hsr.le hr (by have := gridTime_sub_succ T N m; linarith [hsm.1])
    have herr_le : (C₃ + C') * (T / (N : ℝ)) ≤ C₄ / (N : ℝ) := by
      rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ hNpos.le
      dsimp only [C₄]; linarith [show 0 ≤ (C₃ + C') * T + d * M_Q * (C₂ + C₃) * T ^ 2 by positivity]
    linarith
  · push Not at hsame
    have hm1_le_n : m + 1 ≤ n := by
      by_contra hlt; have := hrn.2.trans (gridTime_mono hT hN (show n + 1 ≤ m + 1 by omega))
      linarith
    have htm1_mem := gridTime_mem_Icc hT hN (k := m + 1) (by omega)
    have htn_mem := gridTime_mem_Icc hT hN (k := n) (by omega)
    have h1 := hsmall hs hsm.2 htm1_mem.2 (by have := gridTime_sub_succ T N m; linarith [hsm.1])
    have h2 := approxSol_grid_sum_ge hT hData hC₂_nn hC₃_nn hMQ_nn hN hm1_le_n (by omega)
      (hlip_ode N hN) (hlip_sol N hN) hlip_H i
    have h3 := hsmall htn_mem.1 hrn.1 hr (by have := gridTime_sub_succ T N n; linarith [hrn.2])
    have hcont_all := continuousOn_of_component_lipschitz hC₃_nn (hlip_sol N hN)
    have hint_ab {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :=
      intervalIntegrable_hamiltonian hData hab (Set.Icc_subset_Icc ha hb)
        (hcont_all.mono (Set.Icc_subset_Icc ha hb)) i
    have h_split1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_ab hs (hsm.2.trans (gridTime_mono hT hN hm1_le_n)) htn_mem.2)
      (hint_ab htn_mem.1 hrn.1 hr)
    have h_split2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_ab hs hsm.2 htm1_mem.2) (hint_ab htm1_mem.1 (gridTime_mono hT hN hm1_le_n) htn_mem.2)
    have herr_sum : (C₃ + C') * (T / (N : ℝ)) + d * M_Q * (C₂ + C₃) * T ^ 2 / (N : ℝ) +
        (C₃ + C') * (T / (N : ℝ)) = C₄ / (N : ℝ) := by dsimp only [C₄]; ring
    linarith
omit [Nonempty S] in
private lemma lipschitz_bound_set_isCompact {X : Type*} [PseudoMetricSpace X]
    (L : ℝ≥0) (C₁ : ℝ) :
    IsCompact {u : C(X, S → ℝ) | LipschitzWith L u ∧ ∀ x : X, ‖u x‖ ≤ C₁} := by
  let L_set : Set C(X, S → ℝ) := {u | LipschitzWith L u ∧ ∀ x : X, ‖u x‖ ≤ C₁}
  refine ArzelaAscoli.isCompact_of_equicontinuous L_set ?_ ?_
  · let P_set : Set (X → (S → ℝ)) := {u | LipschitzWith L u ∧ ∀ x : X, ‖u x‖ ≤ C₁}
    have himg : ContinuousMap.toFun '' L_set = P_set := by
      ext u; simp only [Set.mem_image, L_set, P_set, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, hf, heq⟩ ↦ heq ▸ hf, fun ⟨hl, hb⟩ ↦ ⟨⟨u, hl.continuous⟩, ⟨hl, hb⟩, rfl⟩⟩
    rw [himg]
    have hP_closed : IsClosed P_set := by
      rw [show P_set = (⋂ (x : X) (y : X), {u : X → (S → ℝ) | edist (u x) (u y) ≤ L * edist x y}) ∩
        (⋂ (x : X), {u : X → (S → ℝ) | ‖u x‖ ≤ C₁}) by ext u; simp [P_set, LipschitzWith]]
      exact (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_le
        ((continuous_apply x).edist (continuous_apply y)) continuous_const).inter
        (isClosed_iInter fun x ↦ isClosed_le
          (continuous_norm.comp (continuous_apply x)) continuous_const)
    exact (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : S → ℝ) C₁).of_isClosed_subset
      hP_closed fun u hu x _ ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hu.2 x
  · rw [equicontinuous_iff_continuous, continuous_iff_continuousAt]
    intro x; rw [ContinuousAt, UniformFun.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds x (div_pos hε (by positivity : (0 : ℝ) < (L : ℝ) + 1))]
      with y hy u
    rw [Metric.mem_ball] at hy
    dsimp only [Function.comp, Function.swap, UniformFun.toFun_ofFun]; rw [dist_comm]
    exact ((u.2.1.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left hy.le L.coe_nonneg)).trans_lt
      ((mul_lt_mul_of_pos_right (by linarith) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity)))
private lemma uniform_limit_u_stability (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T)
    {C₃ : ℝ} (hC₃_nn : 0 ≤ C₃) (hlip : ∀ N ≥ 1, LipOn (approxSol Q g h T N) (Set.Icc 0 T) C₃)
    {ψ : ℕ → ℕ} {φ : ℝ → S → ℝ} (hcont_φ : ContinuousOn φ (Set.Icc 0 T))
    (hunif : UnifOnHorizon (fun l ↦ approxSol Q g h T (ψ l + 1)) φ T)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (i : S)
    (hdiff : DifferentiableAt ℝ (fun s ↦ φ s i) t) (hlt : φ t i < g t i) :
    deriv (fun s ↦ φ s i) t ≤ -Ham t i (φ t) := by
  let L_nn : ℝ≥0 := ⟨C₃, hC₃_nn⟩; let η := (g t i - φ t i) / 3
  have hη : 0 < η := div_pos (sub_pos.mpr hlt) (by norm_num)
  have hnhds_lt : ∀ᶠ s in 𝓝 t, φ s i + 2 * η < g s i := by
    have hsub_at : ContinuousAt (fun s ↦ φ s i + 2 * η - g s i) t :=
      (hdiff.continuousAt.add continuousAt_const).sub
        ((hData.continuousOn_g i).continuousAt (Icc_mem_nhds ht.1 ht.2))
    filter_upwards [hsub_at.eventually (Iio_mem_nhds
      (sub_lt_zero.mpr (by dsimp only [η]; linarith)))] with s hs; linarith
  obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := Metric.eventually_nhds_iff.mp
    (Filter.Eventually.and hnhds_lt (Ioo_mem_nhds ht.1 ht.2))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp (hunif η hη)
  have hcont_seq := continuousOn_approxSol_of_lip hC₃_nn hlip (ψ := ψ)
  have hstep_ineq {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 δ₀) :
      φ (t + δ) i - φ t i ≤ -(∫ τ in t..(t + δ), Ham τ i (φ τ)) := by
    have htd_Ioo : t + δ ∈ Set.Ioo 0 T := (hδ₀_spec (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ.1]; exact hδ.2)).2
    have happrox_le (l : ℕ) (hl : L₀ ≤ l) :
        approxSol Q g h T (ψ l + 1) (t + δ) i - approxSol Q g h T (ψ l + 1) t i ≤
          -(∫ τ in t..(t + δ), Ham τ i (approxSol Q g h T (ψ l + 1) τ)) := by
      let fn : ℝ → ℝ := fun τ ↦ approxSol Q g h T (ψ l + 1) τ i
      have hfn_lip : LipschitzOnWith L_nn fn (Set.uIcc t (t + δ)) := by
        rw [Set.uIcc_of_le (by linarith [hδ.1])]
        exact LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦
          hlip (ψ l + 1) (by omega) s₁ ⟨ht.1.le.trans hs₁.1, hs₁.2.trans htd_Ioo.2.le⟩
            s₂ ⟨ht.1.le.trans hs₂.1, hs₂.2.trans htd_Ioo.2.le⟩ i
      have hae_le : deriv fn ≤ᵐ[volume.restrict (Set.Icc t (t + δ))]
          fun τ ↦ -Ham τ i (approxSol Q g h T (ψ l + 1) τ) := by
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hfn_lip.absolutelyContinuousOnInterval.ae_differentiableAt,
          (Set.to_countable ({t, t + δ} : Set ℝ)).ae_notMem volume] with τ hτd hne hτmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
        have hτ_ball : dist τ t < δ₀ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr
            (lt_of_le_of_ne hτmem.1 (Ne.symm hne.1)))]; linarith [hτmem.2, hδ.2]
        have hτ_lt : fn τ < g τ i := by
          have hu_i := abs_sub_lt_iff.mp ((Real.norm_eq_abs _).symm.trans_lt
            ((norm_le_pi_norm (φ τ - approxSol Q g h T (ψ l + 1) τ) i).trans_lt
              (hL₀ l hl τ (Set.Ioo_subset_Icc_self (hδ₀_spec hτ_ball).2))))
          have hφ_lt := (hδ₀_spec hτ_ball).1; dsimp only [fn]; linarith [hu_i.2]
        exact approxSol_u_stability hT hData (by omega) (hδ₀_spec hτ_ball).2 i hτ_lt
          (hτd (by rw [Set.uIcc_of_le (by linarith [hδ.1])]; exact hτmem))
      have hint_mono := intervalIntegral.integral_mono_ae_restrict (by linarith [hδ.1])
        hfn_lip.absolutelyContinuousOnInterval.intervalIntegrable_deriv
        (intervalIntegrable_hamiltonian hData (by linarith [hδ.1])
          (Set.Icc_subset_Icc ht.1.le htd_Ioo.2.le)
          ((hcont_seq l).mono (Set.Icc_subset_Icc ht.1.le htd_Ioo.2.le)) i).neg hae_le
      have hftc := hfn_lip.absolutelyContinuousOnInterval.integral_deriv_eq_sub
      simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hint_mono
      dsimp only [fn] at hftc hint_mono; linarith
    exact le_of_tendsto_of_tendsto
      ((tendsto_pointwise_of_unif hunif (Set.Ioo_subset_Icc_self htd_Ioo) i).sub
        (tendsto_pointwise_of_unif hunif (Set.Ioo_subset_Icc_self ht) i))
      (tendsto_integral_hamiltonian_of_unif hT hData hcont_seq hcont_φ
        hunif ht.1.le (by linarith [hδ.1]) htd_Ioo.2.le i).neg
      (Filter.eventually_atTop.mpr ⟨L₀, happrox_le⟩)
  refine le_of_tendsto_of_tendsto hdiff.hasDerivAt.tendsto_slope_zero_right
    (tendsto_right_average_hamiltonian hData hcont_φ ht i) ?_
  rw [Filter.EventuallyLE, eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds hδ₀] with δ hδ_lt hδ_pos; simp only [smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (hstep_ineq ⟨hδ_pos, hδ_lt⟩)
    (inv_nonneg.mpr (le_of_lt hδ_pos))).trans_eq (by ring)
private lemma uniform_limit_v_stability (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T)
    {C₃ C₄ : ℝ} (hC₃_nn : 0 ≤ C₃) (hlip : ∀ N ≥ 1, LipOn (approxSol Q g h T N) (Set.Icc 0 T) C₃)
    (hv_stab : ∀ N ≥ 1, ∀ s r : ℝ, 0 ≤ s → s < r → r ≤ T → ∀ i : S,
      approxSol Q g h T N r i - approxSol Q g h T N s i ≥
        -(∫ t in s..r, Ham t i (approxSol Q g h T N t)) - C₄ / (N : ℝ))
    {ψ : ℕ → ℕ} (hψ_mono : StrictMono ψ) {φ : ℝ → S → ℝ} (hcont_φ : ContinuousOn φ (Set.Icc 0 T))
    (hunif : UnifOnHorizon (fun l ↦ approxSol Q g h T (ψ l + 1)) φ T)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (i : S) (hdiff : DifferentiableAt ℝ (fun s ↦ φ s i) t) :
    -Ham t i (φ t) ≤ deriv (fun s ↦ φ s i) t := by
  have hcont_seq := continuousOn_approxSol_of_lip hC₃_nn hlip (ψ := ψ)
  have hv_lim {s r : ℝ} (hs : 0 ≤ s) (hsr : s < r) (hr : r ≤ T) :
      -(∫ τ in s..r, Ham τ i (φ τ)) ≤ φ r i - φ s i := by
    have hlim_rhs := (tendsto_integral_hamiltonian_of_unif hT hData hcont_seq hcont_φ
      hunif hs hsr hr i).neg.sub (tendsto_const_nhds (x := C₄).div_atTop
        (tendsto_natCast_atTop_atTop.comp
          (StrictMono.tendsto_atTop fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) 1)))
    rw [sub_zero] at hlim_rhs
    exact le_of_tendsto_of_tendsto hlim_rhs
      ((tendsto_pointwise_of_unif hunif ⟨hs.trans hsr.le, hr⟩ i).sub
        (tendsto_pointwise_of_unif hunif ⟨hs, hsr.le.trans hr⟩ i))
      (Filter.Eventually.of_forall fun l ↦ hv_stab (ψ l + 1) (by omega) s r hs hsr hr i)
  refine le_of_tendsto_of_tendsto (tendsto_right_average_hamiltonian hData hcont_φ ht i)
    hdiff.hasDerivAt.tendsto_slope_zero_right ?_
  rw [Filter.EventuallyLE, eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds (sub_pos.mpr ht.2)] with δ hδ_lt hδ_pos
  simp only [smul_eq_mul]; rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left
    (hv_lim ht.1.le (lt_add_of_pos_right t hδ_pos.out) (by linarith [ht.2, hδ_lt.out, hδ_pos.out]))
    (inv_nonneg.mpr (le_of_lt hδ_pos.out))

/-- Theorem 3.3 (`th:existence`, existence part): under `(H1)`–`(H4)`, there exists a trajectory
`φ : ℝ → S → ℝ` solving the Zachrisson equation with unilateral constraints. -/
theorem exists_solvesZachrisson (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T) :
    ∃ φ : ℝ → S → ℝ, SolvesZachrisson Q g h T φ := by
  obtain ⟨C₁, hC₁_nn, hbound⟩ := approxSol_bound hT hData
  obtain ⟨C₃, hC₃_nn, hlip⟩ := approxSol_lipschitz hT hData
  obtain ⟨C₄, _, hv_stab⟩ := approxSol_v_stability hT hData
  let X := Set.Icc 0 T; have : CompactSpace X := isCompact_iff_compactSpace.mp isCompact_Icc
  let L_nn : ℝ≥0 := ⟨C₃, hC₃_nn⟩
  have hlip_seq (n : ℕ) : LipschitzWith L_nn (fun x : X ↦ approxSol Q g h T (n + 1) x.1) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ (dist_pi_le_iff (by positivity)).mpr fun i ↦
      hlip (n + 1) (by omega) x.1 x.2 y.1 y.2 i
  obtain ⟨f_lim, hf_lim_mem, ψ, hψ_mono, hψ_tendsto⟩ :=
    (lipschitz_bound_set_isCompact L_nn C₁).tendsto_subseq
      (x := fun n : ℕ ↦ (⟨fun x : X ↦ approxSol Q g h T (n + 1) x.1, (hlip_seq n).continuous⟩ :
        C(X, S → ℝ)))
      fun n ↦ ⟨hlip_seq n, fun x ↦ (pi_norm_le_iff_of_nonneg hC₁_nn).mpr fun i ↦
        hbound (n + 1) (by omega) x.1 x.2 i⟩
  have hunif : TendstoUniformly (fun l (x : X) ↦ approxSol Q g h T (ψ l + 1) x.1) f_lim atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mp hψ_tendsto
  let clamp : ℝ → X := fun t ↦ ⟨max 0 (min t T), ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩⟩
  have hclamp_mem {t : ℝ} (ht : t ∈ Set.Icc 0 T) : clamp t = ⟨t, ht⟩ := by
    ext; simp [clamp, min_eq_left ht.2, max_eq_right ht.1]
  let φ : ℝ → S → ℝ := fun t ↦ f_lim (clamp t)
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _
  have hcont_φ : ContinuousOn φ (Set.Icc 0 T) :=
    f_lim.continuous.comp_continuousOn hclamp_cont.continuousOn
  have hunif_Icc : UnifOnHorizon (fun l ↦ approxSol Q g h T (ψ l + 1)) φ T := by
    intro ε hε; rw [Metric.tendstoUniformly_iff] at hunif
    filter_upwards [hunif ε hε] with l hl t ht
    simpa [φ, hclamp_mem ht, dist_eq_norm] using hl ⟨t, ht⟩
  have hpoint_tendsto {t : ℝ} (ht : t ∈ Set.Icc 0 T) (i : S) :
      Tendsto (fun l ↦ approxSol Q g h T (ψ l + 1) t i) atTop (𝓝 (φ t i)) := by
    have hcomp : Tendsto (fun l ↦ approxSol Q g h T (ψ l + 1) t i) atTop (𝓝 (f_lim ⟨t, ht⟩ i)) :=
      ((continuous_apply i).tendsto (f_lim ⟨t, ht⟩)).comp (hunif.tendsto_at ⟨t, ht⟩)
    simpa [φ, hclamp_mem ht] using hcomp
  refine ⟨φ, fun i ↦ ?_, ⟨fun t ht i ↦ ?_, fun t ht i ↦ ?_⟩, fun i ↦ ?_, fun t ht i ↦ ?_,
    fun t ↦ uniform_limit_u_stability hT hData hC₃_nn hlip hcont_φ hunif_Icc (t := t),
    fun t ↦ uniform_limit_v_stability hT hData hC₃_nn hlip hv_stab hψ_mono
      hcont_φ hunif_Icc (t := t)⟩
  · refine LipschitzOnWith.absolutelyContinuousOnInterval
      (LipschitzOnWith.of_dist_le_mul (K := L_nn) fun s hs r hr ↦ ?_)
    rw [Set.uIcc_of_le hT] at hs hr; simpa [φ, hclamp_mem hs, hclamp_mem hr] using
      ((dist_le_pi_dist (f_lim ⟨s, hs⟩) (f_lim ⟨r, hr⟩) i).trans
        ((hf_lim_mem.1.dist_le_mul ⟨s, hs⟩ ⟨r, hr⟩).trans_eq (by simp [Subtype.dist_eq])))
  · simp [φ, show clamp t = clamp 0 by ext; simp [clamp, min_eq_left (ht.trans hT), max_eq_left ht]]
  · simp [φ, show clamp t = clamp T by ext; simp [clamp, min_eq_right ht, max_eq_right hT]]
  · exact tendsto_nhds_unique (hpoint_tendsto (right_mem_Icc.mpr hT) i)
      (by simp [approxSol_terminal hT hData (Nat.succ_pos (ψ _)) i])
  · exact le_of_tendsto_of_tendsto (hpoint_tendsto ht i) tendsto_const_nhds
      (Filter.Eventually.of_forall fun l ↦ approxSol_le_g hT hData (Nat.succ_pos (ψ l)) ht i)
end ApproxTheory
end Papers.arxiv_2208_03701
