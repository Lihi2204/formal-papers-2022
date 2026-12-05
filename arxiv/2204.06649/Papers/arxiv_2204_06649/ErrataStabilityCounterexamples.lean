module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Eduardo Osorio Acevedo, Henry Mauricio
   Sánchez Sanabria, "Pointed Gromov-Hausdorff Topological Stability for non-compact metric
   spaces", arXiv:2204.06649, https://arxiv.org/abs/2204.06649. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06649.TopologicalStability
public import Papers.arxiv_2204_06649.PointedC0GH
public import Papers.arxiv_2204_06649.CherryAndCircleExamples
public import PaperLib.Topology.Instances.SequenceMetric
public import PaperLib.Dynamics.Circle.ExpandingMap
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Dynamical Expansiveness, Shadowing, and Pointed Stability Counterexamples

This module formalizes genuine-carrier counterexamples for the dynamical stability statements and
examples in Section 4 of `arXiv:2204.06649v1` (*Pointed Gromov-Hausdorff Topological Stability for
non-compact metric spaces* by Henry Mauricio Sánchez Sanabria and Luis Eduardo Osorio Acevedo), as
documented in `README.md#formalization-notes`, under standard Lean axioms:

- **Strict vs non-strict `𝒞(X)`-expansiveness for a fixed scale `e ∈ 𝒞(X)` (Section 4, L1119 vs
  L1144)**:
  `CantorPointedShiftSpace` and `cantorPointedShift` form a compact, proper, locally compact
  dynamical system satisfying `IsCExpansiveStrictWith (const 1) cantorPointedShift` (`< 1`) for
  which uniform finite-time separation at threshold `≥ 1` fails at the isolated fixed basepoint
  (requiring passage to a smaller scale such as `e / 2` so that `IsCExpansiveWith` holds).
- **Single-point local admissibility vs global orbit control in Theorem 4.3 (Section 4,
  L1158–1167)**:
  On the proper non-compact pointed space `(ℝ, 0)`, the hyperbolic linear homeomorphism
  `x ↦ 2 * x` (`doublingHomeomorph`) satisfies `IsCExpansive`, `Dynamics.HasTopologicalShadowing`,
  `Dynamics.IsTwoSidedExpansive`, `Dynamics.HasTwoSidedShadowing`, `IsCTopologicallyGHStable`, and
  `IsBoundedDiamPointedGHStable`, yet refutes `IsTopologicallyPointedGHStableLiteral`
  (`noncompact_proper_doublingHomeomorph_witness`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2204_06649

open Set Filter Function Metric Dynamics
open scoped Topology ENNReal

/-! ### Strict vs non-strict fixed-scale `𝒞(X)`-expansiveness on a compact shift space -/

/-- Compact metric carrier `Option (ℤ → Bool)` adjoining an isolated fixed basepoint `none` to the
two-sided full `2`-shift `ℤ → Bool`. -/
@[ext]
structure CantorPointedShiftSpace where
  /-- Underlying optional bi-infinite binary sequence (`none` is the isolated fixed basepoint). -/
  val : Option (ℤ → Bool)

/-- Isolated fixed basepoint `⟨none⟩` of `CantorPointedShiftSpace`. -/
def cantorPointedBase : CantorPointedShiftSpace := ⟨none⟩

/-- Bijection `ℤ ≃ ℕ` sending `0 ↦ 0`, `n + 1 ↦ 2 * n + 1`, and `-(n + 1) ↦ 2 * n + 2`. -/
def cantorIntZeroEquivNat : ℤ ≃ ℕ where
  toFun z := match z with
    | Int.ofNat 0 => 0
    | Int.ofNat (n + 1) => 2 * n + 1
    | Int.negSucc n => 2 * n + 2
  invFun m :=
    if m = 0 then 0
    else if m % 2 = 1 then Int.ofNat (m / 2 + 1)
    else Int.negSucc (m / 2 - 1)
  left_inv z := by
    cases z with
    | ofNat k =>
      cases k with
      | zero => rfl
      | succ n =>
        have h1 : ¬ (2 * n + 1 = 0) := by omega
        have h2 : (2 * n + 1) % 2 = 1 := by omega
        simp only [h1, h2, ↓reduceIte]
        congr 1; omega
    | negSucc n =>
      have h1 : ¬ (2 * n + 2 = 0) := by omega
      have h2 : ¬ ((2 * n + 2) % 2 = 1) := by omega
      simp only [h1, h2, ↓reduceIte]
      congr 1; omega
  right_inv m := by
    dsimp only
    split_ifs with hm0 hmod
    · subst hm0; rfl
    · dsimp only; omega
    · rcases Nat.exists_eq_succ_of_ne_zero (show m / 2 ≠ 0 by omega) with ⟨k, hk⟩
      rw [hk]
      dsimp only
      omega

private lemma cantorIntZeroEquivNat_symm_zero : cantorIntZeroEquivNat.symm 0 = 0 := rfl

/-- Reindexing of a two-sided sequence `ℤ → Bool` along `cantorIntZeroEquivNat.symm : ℕ ≃ ℤ`. -/
def cantorSeqOfInt (u : ℤ → Bool) : ℕ → Bool := fun m ↦ u (cantorIntZeroEquivNat.symm m)

private lemma cantorSeqOfInt_injective : Injective cantorSeqOfInt := fun u v h ↦ by
  funext k
  simpa [cantorSeqOfInt] using congr_fun h (cantorIntZeroEquivNat k)

/-- Inverse-first-difference Cantor distance on `ℤ → Bool` induced via `cantorSeqOfInt`. -/
def cantorSeqDist (u v : ℤ → Bool) : ℝ :=
  PiNat.invFirstDiffDist (cantorSeqOfInt u) (cantorSeqOfInt v)

private lemma cantorSeqDist_self (u : ℤ → Bool) : cantorSeqDist u u = 0 :=
  PiNat.invFirstDiffDist_self _

private lemma cantorSeqDist_comm (u v : ℤ → Bool) : cantorSeqDist u v = cantorSeqDist v u :=
  PiNat.invFirstDiffDist_comm _ _

private lemma cantorSeqDist_nonneg (u v : ℤ → Bool) : 0 ≤ cantorSeqDist u v :=
  PiNat.invFirstDiffDist_nonneg _ _

private lemma cantorSeqDist_le_one (u v : ℤ → Bool) : cantorSeqDist u v ≤ 1 :=
  PiNat.invFirstDiffDist_le_one _ _

private lemma cantorSeqDist_eq_zero_iff {u v : ℤ → Bool} : cantorSeqDist u v = 0 ↔ u = v := by
  rw [cantorSeqDist, PiNat.invFirstDiffDist_eq_zero_iff]
  exact ⟨fun h ↦ cantorSeqOfInt_injective h, fun h ↦ h ▸ rfl⟩

private lemma cantorSeqDist_triangle (u v w : ℤ → Bool) :
    cantorSeqDist u w ≤ cantorSeqDist u v + cantorSeqDist v w :=
  PiNat.invFirstDiffDist_triangle _ _ _

private lemma cantorSeqDist_eq_one_of_zero_ne {u v : ℤ → Bool} (h0 : u 0 ≠ v 0) :
    cantorSeqDist u v = 1 := by
  have hne : cantorSeqOfInt u ≠ cantorSeqOfInt v := fun h ↦
    h0 (by simpa [cantorSeqOfInt, cantorIntZeroEquivNat_symm_zero] using congr_fun h 0)
  have hfd : PiNat.firstDiff (cantorSeqOfInt u) (cantorSeqOfInt v) = 0 := by
    by_contra hpos
    have hEq := PiNat.apply_eq_of_lt_firstDiff (Nat.pos_of_ne_zero hpos)
    exact h0 (by simpa [cantorSeqOfInt, cantorIntZeroEquivNat_symm_zero] using hEq)
  rw [cantorSeqDist, PiNat.invFirstDiffDist_of_ne hne, hfd]
  norm_num

/-- Constant all-`false` bi-infinite sequence in `ℤ → Bool`. -/
def cantorZeroIntSeq : ℤ → Bool := fun _ ↦ false

/-- Distance from the isolated basepoint `none` to `some u` in `CantorPointedShiftSpace`. -/
def cantorDistNone (u : ℤ → Bool) : ℝ :=
  1 - (1 / 4) * (if u 0 then 0 else cantorSeqDist u cantorZeroIntSeq)

private lemma cantorDistNone_bounds (u : ℤ → Bool) :
    3 / 4 ≤ cantorDistNone u ∧ cantorDistNone u ≤ 1 := by
  dsimp [cantorDistNone]
  split_ifs
  · norm_num
  · constructor <;>
      linarith [cantorSeqDist_nonneg u cantorZeroIntSeq, cantorSeqDist_le_one u cantorZeroIntSeq]

private lemma abs_cantorDistNone_sub_le (u v : ℤ → Bool) :
    |cantorDistNone u - cantorDistNone v| ≤ cantorSeqDist u v := by
  by_cases huv0 : u 0 = v 0
  · dsimp [cantorDistNone]
    rw [huv0]
    split_ifs
    · simp [cantorSeqDist_nonneg]
    · have h1 := cantorSeqDist_triangle u v cantorZeroIntSeq
      have h2 := cantorSeqDist_triangle v u cantorZeroIntSeq
      rw [cantorSeqDist_comm v u] at h2
      rw [abs_le]
      constructor <;> linarith [cantorSeqDist_nonneg u v]
  · rw [cantorSeqDist_eq_one_of_zero_ne huv0, abs_le]
    constructor <;> linarith [(cantorDistNone_bounds u).1, (cantorDistNone_bounds u).2,
      (cantorDistNone_bounds v).1, (cantorDistNone_bounds v).2]

/-- Metric distance on `CantorPointedShiftSpace`. -/
def cantorDist (p q : CantorPointedShiftSpace) : ℝ :=
  match p.val, q.val with
  | none, none => 0
  | none, some v => cantorDistNone v
  | some u, none => cantorDistNone u
  | some u, some v => cantorSeqDist u v

/-- Metric space structure on `CantorPointedShiftSpace`. -/
instance instMetricSpaceCantorPointedShiftSpace : MetricSpace CantorPointedShiftSpace where
  dist := cantorDist
  dist_self := fun ⟨vp⟩ ↦ by cases vp <;> simp [cantorDist, cantorSeqDist_self]
  dist_comm := fun ⟨vp⟩ ⟨vq⟩ ↦ by
    cases vp <;> cases vq <;> simp [cantorDist, cantorSeqDist_comm]
  dist_triangle := fun ⟨vp⟩ ⟨vq⟩ ⟨vr⟩ ↦ by
    cases vp with
    | none =>
      cases vq with
      | none =>
        cases vr with
        | none => simp [cantorDist]
        | some w => simp [cantorDist]
      | some v =>
        cases vr with
        | none => simp only [cantorDist]; linarith [(cantorDistNone_bounds v).1]
        | some w =>
          simp only [cantorDist]
          linarith [(abs_le.mp (abs_cantorDistNone_sub_le v w)).1]
    | some u =>
      cases vq with
      | none =>
        cases vr with
        | none => simp only [cantorDist]; linarith [(cantorDistNone_bounds u).1]
        | some w =>
          simp only [cantorDist]
          linarith [(cantorDistNone_bounds u).1, (cantorDistNone_bounds w).1,
            cantorSeqDist_le_one u w]
      | some v =>
        cases vr with
        | none =>
          simp only [cantorDist]
          linarith [(abs_le.mp (abs_cantorDistNone_sub_le u v)).2]
        | some w => exact cantorSeqDist_triangle u v w
  eq_of_dist_eq_zero := fun {p q} h ↦ by
    rcases p with ⟨_ | u⟩ <;> rcases q with ⟨_ | v⟩
    · rfl
    · exfalso; change cantorDistNone v = 0 at h; linarith [(cantorDistNone_bounds v).1]
    · exfalso; change cantorDistNone u = 0 at h; linarith [(cantorDistNone_bounds u).1]
    · exact CantorPointedShiftSpace.ext (congr_arg some (cantorSeqDist_eq_zero_iff.mp h))

private def embedNatSeq (s : ℕ → Bool) : CantorPointedShiftSpace :=
  ⟨some (fun k ↦ s (cantorIntZeroEquivNat k))⟩

private lemma continuous_embedNatSeq : Continuous embedNatSeq := by
  refine continuous_iff_continuousAt.mpr fun s ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  let U : Set (ℕ → Bool) := ⋂ i ∈ Finset.range (M + 1), (fun t : ℕ → Bool ↦ t i) ⁻¹' {s i}
  have hU_open : IsOpen U := (Finset.range (M + 1)).finite_toSet.isOpen_biInter fun i _ ↦
    (continuous_apply i).isOpen_preimage _ (isOpen_discrete _)
  have hsU : s ∈ U := by simp [U]
  refine Filter.mem_of_superset (hU_open.mem_nhds hsU) fun t ht ↦ ?_
  have hseq : ∀ a : ℕ → Bool, cantorSeqOfInt (fun k ↦ a (cantorIntZeroEquivNat k)) = a :=
    fun a ↦ by funext m; simp [cantorSeqOfInt]
  have hcyl : t ∈ PiNat.cylinder s (M + 1) := fun i hi ↦ by
    simpa [U] using mem_iInter₂.mp ht i (Finset.mem_range.mpr hi)
  have hd : dist (embedNatSeq t) (embedNatSeq s) ≤ (((M + 1 : ℕ) : ℝ) + 1)⁻¹ := by
    change cantorSeqDist _ _ ≤ _
    rw [cantorSeqDist, hseq t, hseq s]
    exact PiNat.mem_cylinder_iff_invFirstDiffDist_le.mp hcyl
  have hlt : (((M + 1 : ℕ) : ℝ) + 1)⁻¹ < 1 / ((M : ℝ) + 1) := by
    rw [one_div]
    refine inv_strictAnti₀ (by positivity) ?_
    push_cast; linarith
  exact hd.trans_lt (hlt.trans hM)

/-- Compactness of `CantorPointedShiftSpace`. -/
instance instCompactSpaceCantorPointedShiftSpace : CompactSpace CantorPointedShiftSpace := by
  refine ⟨?_⟩
  have huniv : (univ : Set CantorPointedShiftSpace) =
      {cantorPointedBase} ∪ range embedNatSeq := by
    ext p
    simp only [mem_univ, mem_union, mem_singleton_iff, mem_range, true_iff]
    cases hp : p.val with
    | none => exact Or.inl (CantorPointedShiftSpace.ext hp)
    | some u =>
      refine Or.inr ⟨cantorSeqOfInt u, CantorPointedShiftSpace.ext ?_⟩
      simp only [embedNatSeq, hp]
      congr 1; funext k; simp [cantorSeqOfInt]
  rw [huniv]
  exact isCompact_singleton.union (isCompact_range continuous_embedNatSeq)

/-- Properness of `CantorPointedShiftSpace` (inherited from compactness). -/
instance instProperSpaceCantorPointedShiftSpace : ProperSpace CantorPointedShiftSpace :=
  inferInstance

/-- Shift by `a : ℤ` on `CantorPointedShiftSpace`, fixing `none`. -/
def cantorShiftStep (a : ℤ) (p : CantorPointedShiftSpace) : CantorPointedShiftSpace :=
  match p.val with
  | none => ⟨none⟩
  | some u => ⟨some (fun k ↦ u (k + a))⟩

/-- Continuity of `cantorShiftStep a`. -/
theorem continuous_cantorShiftStep (a : ℤ) : Continuous (cantorShiftStep a) := by
  refine Metric.continuous_iff.mpr fun p ε hε ↦ ?_
  cases hp : p.val with
  | none =>
    refine ⟨1 / 2, by norm_num, fun q hq ↦ ?_⟩
    cases hq_val : q.val with
    | none =>
      have hp_eq : p = ⟨none⟩ := CantorPointedShiftSpace.ext hp
      have hq_eq : q = ⟨none⟩ := CantorPointedShiftSpace.ext hq_val
      subst hp_eq hq_eq
      simp [cantorShiftStep, hε]
    | some v =>
      exfalso
      have hd : dist q p = cantorDistNone v := by simp [dist, cantorDist, hp, hq_val]
      linarith [(cantorDistNone_bounds v).1]
  | some u =>
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    let K : ℕ :=
      (Finset.range (M + 1)).sup fun i ↦ cantorIntZeroEquivNat (cantorIntZeroEquivNat.symm i + a)
    refine ⟨min (1 / 2) (((K : ℝ) + 1)⁻¹), lt_min (by norm_num) (by positivity), fun q hq ↦ ?_⟩
    cases hq_val : q.val with
    | none =>
      exfalso
      have hd : dist q p = cantorDistNone u := by simp [dist, cantorDist, hp, hq_val]
      linarith [(cantorDistNone_bounds u).1, lt_min_iff.mp hq |>.1]
    | some v =>
      have hd_uv : cantorSeqDist v u < ((K : ℝ) + 1)⁻¹ := by
        simpa [dist, cantorDist, hp, hq_val] using (lt_min_iff.mp hq).2
      have hcyl : cantorSeqOfInt (fun k ↦ v (k + a)) ∈
          PiNat.cylinder (cantorSeqOfInt (fun k ↦ u (k + a))) (M + 1) := fun i hi ↦ by
        have hle : cantorIntZeroEquivNat (cantorIntZeroEquivNat.symm i + a) ≤ K :=
          Finset.le_sup (f := fun j ↦ cantorIntZeroEquivNat (cantorIntZeroEquivNat.symm j + a))
            (Finset.mem_range.mpr hi)
        have hEq := PiNat.apply_eq_of_invFirstDiffDist_lt hd_uv hle
        simpa [cantorSeqOfInt] using hEq
      have hd_shift : dist (cantorShiftStep a q) (cantorShiftStep a p) ≤
          (((M + 1 : ℕ) : ℝ) + 1)⁻¹ := by
        simp only [dist, cantorDist, cantorShiftStep, hp, hq_val, cantorSeqDist]
        exact PiNat.mem_cylinder_iff_invFirstDiffDist_le.mp hcyl
      have hlt : (((M + 1 : ℕ) : ℝ) + 1)⁻¹ < 1 / ((M : ℝ) + 1) := by
        rw [one_div]
        refine inv_strictAnti₀ (by positivity) ?_
        push_cast; linarith
      exact hd_shift.trans_lt (hlt.trans hM)

/-- Shift homeomorphism on `CantorPointedShiftSpace`, fixing `cantorPointedBase` and shifting
`some u` to `some (fun k ↦ u (k + 1))`. -/
def cantorPointedShift : CantorPointedShiftSpace ≃ₜ CantorPointedShiftSpace where
  toFun := cantorShiftStep 1
  invFun := cantorShiftStep (-1)
  left_inv p := by
    ext; cases hp : p.val <;> simp [cantorShiftStep, hp]
  right_inv p := by
    ext; cases hp : p.val <;> simp [cantorShiftStep, hp]
  continuous_toFun := continuous_cantorShiftStep 1
  continuous_invFun := continuous_cantorShiftStep (-1)

private lemma cantorPointedShift_zpow_base (n : ℤ) :
    (cantorPointedShift ^ n) cantorPointedBase = cantorPointedBase := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_one, Homeomorph.mul_apply, ih]; rfl
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Homeomorph.mul_apply, ih]; rfl

private lemma cantorPointedShift_zpow_some (n : ℤ) (u : ℤ → Bool) :
    (cantorPointedShift ^ n) ⟨some u⟩ = ⟨some (fun k ↦ u (k + n))⟩ := by
  induction n using Int.induction_on generalizing u with
  | zero => simp
  | succ m ih =>
    rw [zpow_add, zpow_one, Homeomorph.mul_apply]
    change (cantorPointedShift ^ (m : ℤ)) ⟨some (fun k ↦ u (k + 1))⟩ = _
    rw [ih]
    congr 2; funext k; congr 1; ring
  | pred m ih =>
    have hstep : -(m : ℤ) - 1 = -(m : ℤ) + -1 := by ring
    rw [hstep, zpow_add, zpow_neg_one, Homeomorph.mul_apply]
    change (cantorPointedShift ^ (-(m : ℤ))) ⟨some (fun k ↦ u (k + -1))⟩ = _
    rw [ih]
    congr 2; funext k; congr 1; ring

/-- `cantorPointedShift` satisfies strict-inequality `𝒞(X)`-expansiveness
`IsCExpansiveStrictWith` with constant scale `e = 1`. -/
theorem isCExpansiveStrictWith_one_cantorPointedShift :
    IsCExpansiveStrictWith
      (Dynamics.PositiveContinuousMap.const (X := CantorPointedShiftSpace) 1 zero_lt_one)
      cantorPointedShift := by
  intro p q hall
  have hall' : ∀ n : ℤ, dist ((cantorPointedShift ^ n) p) ((cantorPointedShift ^ n) q) < 1 :=
    fun n ↦ by
      have h := hall n
      rwa [Dynamics.PositiveContinuousMap.const_apply] at h
  cases hp : p.val with
  | none =>
    have hp_eq : p = cantorPointedBase := CantorPointedShiftSpace.ext hp
    subst hp_eq
    cases hq : q.val with
    | none => exact (CantorPointedShiftSpace.ext hq).symm
    | some v =>
      exfalso
      have hv_false : ∀ n : ℤ, v n = false := fun n ↦ by
        have hn := hall' n
        rw [cantorPointedShift_zpow_base, CantorPointedShiftSpace.ext hq,
          cantorPointedShift_zpow_some] at hn
        change cantorDistNone (fun k ↦ v (k + n)) < 1 at hn
        dsimp [cantorDistNone] at hn
        by_cases hvn : v (0 + n) = true
        · simp only [hvn, ↓reduceIte] at hn; norm_num at hn
        · simpa using hvn
      have hv_eq : v = cantorZeroIntSeq := funext hv_false
      have h0 := hall' 0
      rw [zpow_zero, Homeomorph.one_apply, Homeomorph.one_apply, CantorPointedShiftSpace.ext hq,
        hv_eq] at h0
      change cantorDistNone cantorZeroIntSeq < 1 at h0
      simp [cantorDistNone, cantorZeroIntSeq, cantorSeqDist_self] at h0
  | some u =>
    have hp_eq : p = ⟨some u⟩ := CantorPointedShiftSpace.ext hp
    subst hp_eq
    cases hq : q.val with
    | none =>
      exfalso
      have hu_false : ∀ n : ℤ, u n = false := fun n ↦ by
        have hn := hall' n
        rw [show q = cantorPointedBase from CantorPointedShiftSpace.ext hq,
          cantorPointedShift_zpow_base, cantorPointedShift_zpow_some, dist_comm] at hn
        change cantorDistNone (fun k ↦ u (k + n)) < 1 at hn
        dsimp [cantorDistNone] at hn
        by_cases hun : u (0 + n) = true
        · simp only [hun, ↓reduceIte] at hn; norm_num at hn
        · simpa using hun
      have hu_eq : u = cantorZeroIntSeq := funext hu_false
      have h0 := hall' 0
      rw [zpow_zero, Homeomorph.one_apply, Homeomorph.one_apply, CantorPointedShiftSpace.ext hq,
        hu_eq] at h0
      change cantorDistNone cantorZeroIntSeq < 1 at h0
      simp [cantorDistNone, cantorZeroIntSeq, cantorSeqDist_self] at h0
    | some v =>
      rw [CantorPointedShiftSpace.ext hq]
      congr 1; congr 1; funext n
      by_contra hne
      have hn := hall' n
      rw [CantorPointedShiftSpace.ext hq, cantorPointedShift_zpow_some,
        cantorPointedShift_zpow_some] at hn
      have hd1 : cantorSeqDist (fun k ↦ u (k + n)) (fun k ↦ v (k + n)) = 1 :=
        cantorSeqDist_eq_one_of_zero_ne (by simpa using hne)
      change cantorSeqDist (fun k ↦ u (k + n)) (fun k ↦ v (k + n)) < 1 at hn
      linarith

/-- Counterexample showing that for a fixed strict expansive scale `e ∈ 𝒞(X)` (`e = const 1`
satisfying `e < α_X` with compact closed balls on compact proper `CantorPointedShiftSpace`),
uniform finite-time escape to `dist ≥ e` fails unless `e` is shrunk so non-strict
`IsCExpansiveWith` holds. -/
theorem not_uniform_escape_of_isCExpansiveStrictWith_cantorPointedShift :
    let e := Dynamics.PositiveContinuousMap.const (X := CantorPointedShiftSpace) 1 zero_lt_one
    let αX := Dynamics.PositiveContinuousMap.const (X := CantorPointedShiftSpace) 2 zero_lt_two
    let lam := Dynamics.PositiveContinuousMap.const (X := CantorPointedShiftSpace) (1 / 2)
      (by norm_num)
    CompactSpace CantorPointedShiftSpace ∧
      ProperSpace CantorPointedShiftSpace ∧
      LocallyCompactSpace CantorPointedShiftSpace ∧
      (∀ x, e x < αX x ∧ IsCompact (Metric.closedBall x (αX x))) ∧
      IsCExpansiveStrictWith e cantorPointedShift ∧
      ¬ ∃ N : ℕ, 0 < N ∧ ∀ y : CantorPointedShiftSpace,
          lam cantorPointedBase ≤ dist cantorPointedBase y →
            ∃ n : ℤ, |(n : ℝ)| < (N : ℝ) ∧
              e ((cantorPointedShift ^ n) cantorPointedBase) ≤
                dist ((cantorPointedShift ^ n) cantorPointedBase)
                  ((cantorPointedShift ^ n) y) := by
  refine ⟨inferInstance, inferInstance, inferInstance,
    fun x ↦ ⟨by simp [Dynamics.PositiveContinuousMap.const_apply], isCompact_closedBall x _⟩,
    isCExpansiveStrictWith_one_cantorPointedShift, ?_⟩
  rintro ⟨N, _, hN⟩
  let uN : ℤ → Bool := fun k ↦ decide (k = (N : ℤ))
  let yN : CantorPointedShiftSpace := ⟨some uN⟩
  have hdist_base : (1 / 2 : ℝ) ≤ dist cantorPointedBase yN := by
    change (1 / 2 : ℝ) ≤ cantorDistNone uN
    linarith [(cantorDistNone_bounds uN).1]
  obtain ⟨n, hn_abs, hn_ge⟩ := hN yN (by
    simpa [Dynamics.PositiveContinuousMap.const_apply] using hdist_base)
  have hn_ne : n ≠ (N : ℤ) := by
    intro hEq
    subst hEq
    rw [abs_of_nonneg (Nat.cast_nonneg N)] at hn_abs
    exact lt_irrefl _ hn_abs
  rw [cantorPointedShift_zpow_base, cantorPointedShift_zpow_some,
    Dynamics.PositiveContinuousMap.const_apply] at hn_ge
  change (1 : ℝ) ≤ cantorDistNone (fun k ↦ uN (k + n)) at hn_ge
  have hu0 : uN (0 + n) = false := by simp [uN, hn_ne]
  have hu_ne : (fun k ↦ uN (k + n)) ≠ cantorZeroIntSeq := fun h ↦ by
    have hv := congr_fun h ((N : ℤ) - n)
    simp [uN, cantorZeroIntSeq] at hv
  have hd_pos : 0 < cantorSeqDist (fun k ↦ uN (k + n)) cantorZeroIntSeq :=
    lt_of_le_of_ne (cantorSeqDist_nonneg _ _)
      (fun h0 ↦ hu_ne (cantorSeqDist_eq_zero_iff.mp h0.symm))
  dsimp [cantorDistNone] at hn_ge
  simp only [hu0, Bool.false_eq_true, ↓reduceIte] at hn_ge
  linarith

/-! ### Section 4: Literal Theorem 4.3 counterexample on `(ℝ, 0, x ↦ 2 * x)` -/

/-- Hyperbolic linear doubling homeomorphism `x ↦ 2 * x` on the proper metric space `ℝ`. -/
def doublingHomeomorph : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero

private lemma doublingHomeomorph_apply (x : ℝ) : doublingHomeomorph x = 2 * x := rfl

private lemma doublingHomeomorph_zpow_apply (n : ℤ) (x : ℝ) :
    (doublingHomeomorph ^ n) x = (2 : ℝ) ^ n * x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_one, Homeomorph.mul_apply, ih, doublingHomeomorph_apply,
      zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_one]
    ring
  | pred k ih =>
    have hstep : -(k : ℤ) - 1 = -1 + -(k : ℤ) := by ring
    rw [hstep, zpow_add, zpow_neg_one, Homeomorph.mul_apply, ih,
      zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_neg_one]
    change (2 : ℝ)⁻¹ * ((2 : ℝ) ^ (-(k : ℤ)) * x) = (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(k : ℤ)) * x
    ring

/-- `doublingHomeomorph` (`x ↦ 2 * x` on `ℝ`) is `𝒞(ℝ)`-expansive. -/
theorem isCExpansive_doublingHomeomorph : IsCExpansive doublingHomeomorph := by
  refine isCExpansive_iff.mpr
    ⟨Dynamics.PositiveContinuousMap.const (X := ℝ) 1 zero_lt_one, fun x y hxy ↦ ?_⟩
  by_contra hne
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hpow : ∀ k : ℕ, |x - y| < (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hk := hxy (k : ℤ)
    rw [doublingHomeomorph_zpow_apply, doublingHomeomorph_zpow_apply, Real.dist_eq, zpow_natCast,
      Dynamics.PositiveContinuousMap.const_apply, show (2 : ℝ) ^ k * x - (2 : ℝ) ^ k * y =
        (2 : ℝ) ^ k * (x - y) by ring,
      abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ k)] at hk
    have hmul := mul_lt_mul_of_pos_left hk (by positivity : 0 < (1 / 2 : ℝ) ^ k)
    have h1 : (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ k * |x - y|) = |x - y| := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    linarith
  have hlim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hle : |x - y| ≤ 0 :=
    ge_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ (hpow k).le)
  linarith

/-- `doublingHomeomorph` (`x ↦ 2 * x` on `ℝ`) has the variable-scale `𝒞(ℝ)`-shadowing property
`Dynamics.HasTopologicalShadowing`. -/
theorem hasCShadowing_doublingHomeomorph :
    Dynamics.HasTopologicalShadowing doublingHomeomorph.toEquiv := by
  rw [Dynamics.hasTopologicalShadowing_iff]
  intro ε
  have hmin : ∀ m : ℕ, ∃ p ∈ Icc (-((m : ℝ) + 4)) ((m : ℝ) + 4),
      ∀ y ∈ Icc (-((m : ℝ) + 4)) ((m : ℝ) + 4), ε p ≤ ε y := fun m ↦
    isCompact_Icc.exists_isMinOn ⟨0, by linarith [Nat.cast_nonneg (α := ℝ) m], by positivity⟩
      ε.continuous.continuousOn
  choose pm hpm_mem hpm_min using hmin
  let c : ℕ → ℝ := fun m ↦ min (1 / 2) (ε (pm m) / 4)
  have hc_pos : ∀ m, 0 < c m := fun m ↦ lt_min (by norm_num) (by linarith [ε.pos (pm m)])
  have hc_half : ∀ m, c m ≤ 1 / 2 := fun m ↦ min_le_left _ _
  let hat : ℕ → ℝ → ℝ := fun m t ↦ max 0 (1 - |(|t| - (m : ℝ))|)
  have hhat_nn : ∀ m t, 0 ≤ hat m t := fun m t ↦ le_max_left _ _
  have hhat_le1 : ∀ m t, hat m t ≤ 1 := fun m t ↦
    max_le zero_le_one (by linarith [abs_nonneg (|t| - (m : ℝ))])
  let term : ℕ → ℝ → ℝ := fun m t ↦ (1 / 2 : ℝ) ^ (m + 1) * c m * hat m t
  have hterm_nn : ∀ m t, 0 ≤ term m t := fun m t ↦
    mul_nonneg (mul_nonneg (by positivity) (hc_pos m).le) (hhat_nn m t)
  have hterm_dom : ∀ m t, ‖term m t‖ ≤ (1 / 2 : ℝ) ^ (m + 1) := fun m t ↦ by
    rw [Real.norm_of_nonneg (hterm_nn m t)]
    calc (1 / 2 : ℝ) ^ (m + 1) * c m * hat m t
        ≤ (1 / 2 : ℝ) ^ (m + 1) * (1 / 2) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hc_half m) (by positivity))
            (hhat_le1 m t) (hhat_nn m t) (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ (m + 1) := by linarith [show 0 < (1 / 2 : ℝ) ^ (m + 1) by positivity]
  have hsum_geom : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) := by
    simpa [pow_succ, mul_comm] using summable_geometric_two.mul_left (1 / 2 : ℝ)
  have htsum_geom : (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1)) = 1 := by
    have h1 : (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) = fun m ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m :=
      funext fun m ↦ by ring
    rw [h1, tsum_mul_left, tsum_geometric_two]; norm_num
  have hcont_δ : Continuous (fun t : ℝ ↦ ∑' m : ℕ, term m t) :=
    continuous_tsum
      (fun m ↦ (continuous_const.mul
        (continuous_const.max (continuous_const.sub
          ((continuous_abs.sub continuous_const).abs)))))
      hsum_geom hterm_dom
  have hpos_δ : ∀ t : ℝ, 0 < ∑' m : ℕ, term m t := fun t ↦ by
    let k : ℕ := ⌊|t|⌋₊
    have hk_le : (k : ℝ) ≤ |t| := Nat.floor_le (abs_nonneg t)
    have hk_lt : |t| < (k : ℝ) + 1 := Nat.lt_floor_add_one |t|
    have hhat_pos : 0 < hat k t := by
      refine lt_max_of_lt_right ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hk_le)]
      linarith
    have hsum_t : Summable (fun m : ℕ ↦ term m t) :=
      Summable.of_norm_bounded hsum_geom fun m ↦ hterm_dom m t
    exact lt_of_lt_of_le (mul_pos (mul_pos (by positivity) (hc_pos k)) hhat_pos)
      (hsum_t.le_tsum k fun m _ ↦ hterm_nn m t)
  let δ : Dynamics.PositiveContinuousMap ℝ := ⟨⟨fun t ↦ ∑' m : ℕ, term m t, hcont_δ⟩, hpos_δ⟩
  have hδ_bound : ∀ (t B : ℝ), 0 ≤ B → (∀ m : ℕ, |t| < (m : ℝ) + 1 → c m ≤ B) →
      δ t ≤ B := fun t B hB hcm ↦ by
    have hsum_t : Summable (fun m : ℕ ↦ term m t) :=
      Summable.of_norm_bounded hsum_geom fun m ↦ hterm_dom m t
    have hle_term : ∀ m : ℕ, term m t ≤ (1 / 2 : ℝ) ^ (m + 1) * B := fun m ↦ by
      by_cases h0 : 1 - |(|t| - (m : ℝ))| ≤ 0
      · have hm0 : hat m t = 0 := max_eq_left h0
        simp only [term, hm0, mul_zero]
        positivity
      · push Not at h0
        have hlt_m : |t| < (m : ℝ) + 1 := by
          linarith [(abs_lt.mp (by linarith : |(|t| - (m : ℝ))| < 1)).2]
        calc (1 / 2 : ℝ) ^ (m + 1) * c m * hat m t
            ≤ (1 / 2 : ℝ) ^ (m + 1) * B * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hcm m hlt_m) (by positivity))
                (hhat_le1 m t) (hhat_nn m t) (by positivity)
          _ = (1 / 2 : ℝ) ^ (m + 1) * B := mul_one _
    calc δ t ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) * B :=
          hsum_t.tsum_le_tsum hle_term (hsum_geom.mul_right B)
      _ = (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1)) * B := tsum_mul_right
      _ = B := by rw [htsum_geom, one_mul]
  have hδ_half : ∀ t : ℝ, δ t ≤ 1 / 2 :=
    fun t ↦ hδ_bound t (1 / 2) (by norm_num) fun m _ ↦ hc_half m
  refine ⟨δ, fun ξ hξ ↦ ?_⟩
  rw [Dynamics.isTopologicalPseudoOrbit_iff] at hξ
  let η : ℤ → ℝ := fun m ↦ ξ (m + 1) - 2 * ξ m
  have hη_lt : ∀ m : ℤ, |η m| < δ (2 * ξ m) := fun m ↦ by
    have hm := hξ m
    change dist (doublingHomeomorph (ξ m)) (ξ (m + 1)) < δ (doublingHomeomorph (ξ m)) at hm
    rwa [doublingHomeomorph_apply, Real.dist_eq, abs_sub_comm] at hm
  have hη_half : ∀ m : ℤ, |η m| ≤ 1 / 2 := fun m ↦ (hη_lt m).le.trans (hδ_half _)
  have hS_sum : ∀ n : ℤ, Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * η (n + k)) := fun n ↦
    Summable.of_norm_bounded (hsum_geom.mul_right (1 / 2)) fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (hη_half _) (by positivity)
  let S : ℤ → ℝ := fun n ↦ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * η (n + k)
  have hS_step : ∀ n : ℤ, 2 * S n = η n + S (n + 1) := fun n ↦ by
    have hsplit := (hS_sum n).tsum_eq_zero_add
    simp only [Nat.cast_zero, add_zero, zero_add, pow_one] at hsplit
    have htail : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1 + 1) * η (n + ((k + 1 : ℕ) : ℤ))) =
        (1 / 2 : ℝ) * S (n + 1) := by
      have heq : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1 + 1) * η (n + ((k + 1 : ℕ) : ℤ))) =
          fun k : ℕ ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1) * η (n + 1 + k)) := by
        funext k; push_cast; ring_nf
      rw [heq, tsum_mul_left]
    change 2 * (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * η (n + k)) = _
    rw [hsplit, htail]; ring
  let z : ℝ := ξ 0 + S 0
  have horb : ∀ n : ℤ, (2 : ℝ) ^ n * z = ξ n + S n := fun n ↦ by
    have hstep_orb : ∀ m : ℤ, 2 * (ξ m + S m) = ξ (m + 1) + S (m + 1) := fun m ↦ by
      have hs := hS_step m; dsimp [η] at hs; linarith
    induction n using Int.induction_on with
    | zero => simp [z]
    | succ k ih =>
      calc (2 : ℝ) ^ ((k : ℤ) + 1) * z
          = 2 * ((2 : ℝ) ^ (k : ℤ) * z) := by
            rw [zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; ring
        _ = 2 * (ξ k + S k) := by rw [ih]
        _ = ξ ((k : ℤ) + 1) + S ((k : ℤ) + 1) := hstep_orb k
    | pred k ih =>
      have hk := hstep_orb (-(k : ℤ) - 1)
      rw [sub_add_cancel] at hk
      have hpow : (2 : ℝ) ^ (-(k : ℤ)) = 2 * (2 : ℝ) ^ (-(k : ℤ) - 1) := by
        rw [sub_eq_add_neg, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_neg_one]; ring
      rw [hpow, mul_assoc] at ih
      linarith
  have hS_abs : ∀ (n : ℤ) (B : ℝ), 0 ≤ B → (∀ k : ℕ, |η (n + k)| ≤ B) → |S n| ≤ B :=
    fun n B hB hb ↦ by
      have h1 : |S n| ≤ ∑' k : ℕ, |(1 / 2 : ℝ) ^ (k + 1) * η (n + k)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hS_sum n).norm
      have h2 : (∑' k : ℕ, |(1 / 2 : ℝ) ^ (k + 1) * η (n + k)|) ≤
          ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * B :=
        (hS_sum n).abs.tsum_le_tsum
          (fun k ↦ by
            rw [abs_mul, abs_of_pos (by positivity)]
            exact mul_le_mul_of_nonneg_left (hb k) (by positivity))
          (hsum_geom.mul_right B)
      calc |S n| ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * B := h1.trans h2
        _ = (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) * B := tsum_mul_right
        _ = B := by rw [htsum_geom, one_mul]
  refine ⟨z, Dynamics.topologicalShadows_iff.mpr fun n ↦ ?_⟩
  rw [homeomorph_toEquiv_zpow_apply, doublingHomeomorph_zpow_apply, Real.dist_eq, horb n,
    add_sub_cancel_left]
  set wn : ℝ := (2 : ℝ) ^ n * z
  have hSn_half : |S n| ≤ 1 / 2 := hS_abs n (1 / 2) (by norm_num) fun k ↦ hη_half _
  have hwn_le_ξ : |wn| ≤ |ξ n| + 1 / 2 := by
    rw [show wn = ξ n + S n from horb n]
    linarith [abs_add_le (ξ n) (S n)]
  have hwn_rad : ∀ k : ℕ, |wn| ≤ |2 * ξ (n + k)| + 2 := fun k ↦ by
    by_cases h1 : |ξ n| ≤ 1
    · linarith [abs_nonneg (2 * ξ (n + k))]
    · push Not at h1
      have hgrow : ∀ j : ℕ, |ξ n| ≤ |ξ (n + j)| := fun j ↦ by
        induction j with
        | zero => simp
        | succ j ih =>
          have htri := abs_sub_le (2 * ξ (n + j)) (ξ (n + ((j + 1 : ℕ) : ℤ))) 0
          have hdiff : 2 * ξ (n + j) - ξ (n + ((j + 1 : ℕ) : ℤ)) = -η (n + j) := by
            dsimp [η]; rw [← add_assoc]; ring
          rw [sub_zero, sub_zero, hdiff, abs_neg, abs_mul, abs_of_pos zero_lt_two] at htri
          linarith [hη_half (n + j)]
      have hk := hgrow k
      have h2ξ : |2 * ξ (n + k)| = 2 * |ξ (n + k)| := by
        rw [abs_mul, abs_of_pos zero_lt_two]
      rw [h2ξ]
      linarith
  have hSn_ε : |S n| ≤ ε wn / 4 := by
    refine hS_abs n (ε wn / 4) (by linarith [ε.pos wn]) fun k ↦ (hη_lt (n + k)).le.trans ?_
    refine hδ_bound (2 * ξ (n + k)) (ε wn / 4) (by linarith [ε.pos wn]) fun m hm ↦ ?_
    have hmem : wn ∈ Icc (-((m : ℝ) + 4)) ((m : ℝ) + 4) := by
      have hw := hwn_rad k
      exact ⟨by linarith [(abs_le.mp (le_rfl : |wn| ≤ |wn|)).1],
        by linarith [(abs_le.mp (le_rfl : |wn| ≤ |wn|)).2]⟩
    exact (min_le_right _ _).trans (by linarith [hpm_min m wn hmem])
  rw [← show wn = ξ n + S n from horb n]
  linarith [ε.pos wn]

/-- `doublingHomeomorph` fails the single-point local admissibility predicate
`IsTopologicallyPointedGHStableLiteral (0 : ℝ) doublingHomeomorph`. -/
theorem not_isTopologicallyPointedGHStableLiteral_doublingHomeomorph :
    ¬ IsTopologicallyPointedGHStableLiteral (0 : ℝ) doublingHomeomorph := by
  intro hstab
  obtain ⟨δ, hδ⟩ := hstab (Dynamics.PositiveContinuousMap.const (X := ℝ) (1 / 4) (by norm_num))
  set d₀ : ℝ := δ (doublingHomeomorph 0)
  have hd₀_pos : 0 < d₀ := δ.pos _
  set η : ℝ := d₀ / 2
  have hη_pos : 0 < η := half_pos hd₀_pos
  set R : ℝ := 1 / η + 2
  have hR_ge2 : 2 ≤ R := by dsimp [R]; linarith [one_div_pos.mpr hη_pos]
  have hrad_lt_R : 1 / η < R := by dsimp [R]; linarith
  let g : ℝ ≃ₜ ℝ :=
    { toFun := fun t ↦ min (2 * t) ((1 / 2) * t + (3 / 2) * R)
      invFun := fun y ↦ max ((1 / 2) * y) (2 * y - 3 * R)
      left_inv := fun t ↦ by
        dsimp only
        rcases le_total t R with ht | ht
        · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
        · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
      right_inv := fun y ↦ by
        dsimp only
        rcases le_total y (2 * R) with hy | hy
        · rw [max_eq_left (by linarith), min_eq_left (by linarith)]; ring
        · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring
      continuous_toFun := (continuous_const.mul continuous_id).min
        ((continuous_const.mul continuous_id).add continuous_const)
      continuous_invFun := (continuous_const.mul continuous_id).max
        ((continuous_const.mul continuous_id).sub continuous_const) }
  have hg0 : g 0 = 0 := by
    change min (2 * (0 : ℝ)) ((1 / 2) * 0 + (3 / 2) * R) = 0
    rw [min_eq_left (by linarith)]
    ring
  have hf0 : doublingHomeomorph 0 = 0 := by simp [doublingHomeomorph_apply]
  have hg_eq_on_ball : ∀ q ∈ Metric.ball (0 : ℝ) (1 / η), g q = doublingHomeomorph q :=
    fun q hq ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hq
      have hqR : q ≤ R := (le_abs_self q).trans (hq.trans hrad_lt_R).le
      change min (2 * q) ((1 / 2) * q + (3 / 2) * R) = 2 * q
      exact min_eq_left (by linarith)
  have hid_pt : IsPointedGHApprox η (0 : ℝ) (0 : ℝ) id := by
    refine isPointedGHApprox_iff.mpr ⟨hη_pos, rfl, ?_, fun q hq ↦ ?_⟩
    · refine (edistortionOn_le_of_forall (c := 0) fun _ _ _ _ ↦ by simp).trans_lt
        (by rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr hη_pos)
    · rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
      exact ⟨q, ⟨q, Metric.ball_subset_ball (by linarith) hq, rfl⟩, Metric.mem_ball_self hη_pos⟩
  have hadm : IsPointedC0GHAdmissible η (0 : ℝ) doublingHomeomorph (0 : ℝ) g := by
    refine isPointedC0GHAdmissible_iff.mpr ⟨hη_pos, id, id,
      isTwoPointedGHApprox_iff.mpr ⟨hid_pt, by rw [hf0, hg0]; exact hid_pt⟩,
      isTwoPointedGHApprox_iff.mpr ⟨hid_pt, by rw [hg0, hf0]; exact hid_pt⟩, ?_, ?_⟩
    · refine (elocalC0Dist_le_of_forall (c := 0) fun q hq ↦ ?_).trans_lt
        (by rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr hη_pos)
      simp [Function.comp_apply, hg_eq_on_ball q hq]
    · refine (elocalC0Dist_le_of_forall (c := 0) fun q hq ↦ ?_).trans_lt
        (by rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr hη_pos)
      simp [Function.comp_apply, hg_eq_on_ball q hq]
  have hdist : pointedC0GHEDist (0 : ℝ) doublingHomeomorph (0 : ℝ) g < ENNReal.ofReal d₀ :=
    (pointedC0GHEDist_le_of_admissible hadm).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hd₀_pos).mpr (half_lt_self hd₀_pos))
  obtain ⟨h, hrel, hsemi⟩ := hδ ℝ 0 g hdist
  have hdis :
      edistortionOn (⇑h) (Metric.ball (0 : ℝ) (1 / (1 / 4 : ℝ))) < ENNReal.ofReal (1 / 4) := by
    rcases hrel with hpt | hgh
    · rcases isRelaxedPointedGHApprox_iff.mp hpt with ⟨-, -, hdis, -⟩
      simpa only [Dynamics.PositiveContinuousMap.const_apply] using hdis
    · rcases isGHApprox_iff.mp hgh with ⟨-, hdis, -⟩
      have hsub : edistortionOn (⇑h) (Metric.ball (0 : ℝ) (1 / (1 / 4 : ℝ))) ≤
          edistortion (⇑h) :=
        iSup₂_le fun a _ ↦ iSup₂_le fun b _ ↦
          le_iSup₂_of_le a (mem_univ a) (le_iSup₂_of_le b (mem_univ b) le_rfl)
      exact hsub.trans_lt (by simpa only [Dynamics.PositiveContinuousMap.const_apply] using hdis)
  have hh0 : h 0 = 0 := by
    have hs0 := hsemi 0
    rw [hg0, doublingHomeomorph_apply] at hs0
    linarith
  have hg_inv_Icc : ∀ t ∈ Icc (0 : ℝ) (3 * R), g t ∈ Icc (0 : ℝ) (3 * R) := fun t ht ↦
    ⟨le_min (by linarith [ht.1]) (by linarith [ht.1]),
      (min_le_right _ _).trans (by linarith [ht.2])⟩
  have hiter_mem : ∀ n : ℕ, (⇑g)^[n] 1 ∈ Icc (0 : ℝ) (3 * R) := fun n ↦ by
    induction n with
    | zero => simp only [Function.iterate_zero, id_eq]; exact ⟨by norm_num, by linarith⟩
    | succ k ih => rw [Function.iterate_succ_apply']; exact hg_inv_Icc _ ih
  have hsemi_iter : ∀ n : ℕ, h ((⇑g)^[n] 1) = (2 : ℝ) ^ n * h 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', hsemi, ih, doublingHomeomorph_apply]; ring
  obtain ⟨p_max, -, hp_max⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 3 * R)).exists_isMaxOn
      ⟨0, by norm_num, by linarith⟩ (continuous_abs.comp h.continuous).continuousOn
  let M : ℝ := |h p_max|
  have hh1 : h 1 = 0 := by
    by_contra hne
    have hpos : 0 < |h 1| := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|M| / |h 1| + 1) one_lt_two
    have hleM : |h ((⇑g)^[n] 1)| ≤ M := hp_max (hiter_mem n)
    rw [hsemi_iter n, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ n)] at hleM
    have hgt := mul_lt_mul_of_pos_right hn hpos
    have hdiv : (|M| / |h 1| + 1) * |h 1| = |M| + |h 1| := by field_simp
    linarith [le_abs_self M]
  have h0B : (0 : ℝ) ∈ Metric.ball (0 : ℝ) (1 / (1 / 4 : ℝ)) :=
    Metric.mem_ball_self (by norm_num)
  have h1B : (1 : ℝ) ∈ Metric.ball (0 : ℝ) (1 / (1 / 4 : ℝ)) := by
    rw [Metric.mem_ball, Real.dist_eq]; norm_num
  have hd01 := abs_dist_sub_le_of_edistortionOn_le (by norm_num) hdis.le h1B h0B
  rw [hh0, hh1, dist_self, Real.dist_eq] at hd01
  norm_num at hd01

/-- Combined literal pointed stability counterexample: `(ℝ, 0, doublingHomeomorph)` is proper,
`𝒞(ℝ)`-expansive, and has `𝒞(ℝ)`-shadowing, yet fails `IsTopologicallyPointedGHStableLiteral`. -/
theorem doublingHomeomorph_literal_pGH_stability_counterexample :
    ProperSpace ℝ ∧
      IsCExpansive doublingHomeomorph ∧
      Dynamics.HasTopologicalShadowing doublingHomeomorph.toEquiv ∧
      ¬ IsTopologicallyPointedGHStableLiteral (0 : ℝ) doublingHomeomorph :=
  ⟨inferInstance, isCExpansive_doublingHomeomorph, hasCShadowing_doublingHomeomorph,
    not_isTopologicallyPointedGHStableLiteral_doublingHomeomorph⟩

/-- `doublingHomeomorph` (`x ↦ 2 * x` on `ℝ`) satisfies variable-scale pointed Gromov–Hausdorff
topological stability at every basepoint `x : ℝ`. -/
theorem isCTopologicallyGHStable_doublingHomeomorph (x : ℝ) :
    IsCTopologicallyGHStable x doublingHomeomorph :=
  isCTopologicallyGHStable_of_isCExpansive_hasCShadowing x isCExpansive_doublingHomeomorph
    hasCShadowing_doublingHomeomorph

/-- `doublingHomeomorph` satisfies variable-scale pointed Gromov–Hausdorff topological stability
at the basepoint `(0 : ℝ)`. -/
theorem isCTopologicallyGHStable_doublingHomeomorph_zero :
    IsCTopologicallyGHStable (0 : ℝ) doublingHomeomorph :=
  isCTopologicallyGHStable_doublingHomeomorph 0

/-- `doublingHomeomorph` (`x ↦ 2 * x` on `ℝ`) is uniformly two-sided expansive at constant
expansive constant `1`. -/
theorem isTwoSidedExpansive_doublingHomeomorph :
    Dynamics.IsTwoSidedExpansive doublingHomeomorph := by
  refine Dynamics.isTwoSidedExpansive_iff.mpr
    ⟨1, Dynamics.isTwoSidedExpansiveWith_iff.mpr ⟨zero_lt_one, fun x y hxy ↦ ?_⟩⟩
  by_contra hne
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hpow : ∀ k : ℕ, |x - y| ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hk := hxy (k : ℤ)
    rw [doublingHomeomorph_zpow_apply, doublingHomeomorph_zpow_apply, Real.dist_eq, zpow_natCast,
      show (2 : ℝ) ^ k * x - (2 : ℝ) ^ k * y = (2 : ℝ) ^ k * (x - y) by ring,
      abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ k)] at hk
    have hmul := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (1 / 2 : ℝ) ^ k)
    have h1 : (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ k * |x - y|) = |x - y| := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    linarith
  have hlim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hle : |x - y| ≤ 0 :=
    ge_of_tendsto hlim (Filter.Eventually.of_forall hpow)
  linarith

/-- `doublingHomeomorph` (`x ↦ 2 * x` on `ℝ`) has the uniform two-sided pseudo-orbit tracing
property `Dynamics.HasTwoSidedShadowing`. -/
theorem hasTwoSidedShadowing_doublingHomeomorph :
    Dynamics.HasTwoSidedShadowing doublingHomeomorph := by
  rw [Dynamics.hasTwoSidedShadowing_iff]
  intro ε hε
  refine ⟨ε / 2, half_pos hε, fun ξ hξ ↦ ?_⟩
  rw [Dynamics.isTwoSidedPseudoOrbit_iff] at hξ
  have hsum_geom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) := by
    simpa [pow_succ, mul_comm] using summable_geometric_two.mul_left (1 / 2 : ℝ)
  have htsum_geom : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
    have h1 : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) = fun k ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
      funext fun k ↦ by ring
    rw [h1, tsum_mul_left, tsum_geometric_two]; norm_num
  let η : ℤ → ℝ := fun m ↦ ξ (m + 1) - 2 * ξ m
  have hη_le : ∀ m : ℤ, |η m| ≤ ε / 2 := fun m ↦ by
    have hm := hξ.2 m
    rw [doublingHomeomorph_apply, Real.dist_eq, abs_sub_comm] at hm
    exact hm.le
  have hS_sum : ∀ n : ℤ, Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * η (n + k)) := fun n ↦
    Summable.of_norm_bounded (hsum_geom.mul_right (ε / 2)) fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (hη_le _) (by positivity)
  let S : ℤ → ℝ := fun n ↦ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * η (n + k)
  have hS_step : ∀ n : ℤ, 2 * S n = η n + S (n + 1) := fun n ↦ by
    have hsplit := (hS_sum n).tsum_eq_zero_add
    simp only [Nat.cast_zero, add_zero, zero_add, pow_one] at hsplit
    have htail : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1 + 1) * η (n + ((k + 1 : ℕ) : ℤ))) =
        (1 / 2 : ℝ) * S (n + 1) := by
      have heq : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1 + 1) * η (n + ((k + 1 : ℕ) : ℤ))) =
          fun k : ℕ ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1) * η (n + 1 + k)) := by
        funext k; push_cast; ring_nf
      rw [heq, tsum_mul_left]
    change 2 * (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * η (n + k)) = _
    rw [hsplit, htail]; ring
  let z : ℝ := ξ 0 + S 0
  have horb : ∀ n : ℤ, (2 : ℝ) ^ n * z = ξ n + S n := fun n ↦ by
    have hstep_orb : ∀ m : ℤ, 2 * (ξ m + S m) = ξ (m + 1) + S (m + 1) := fun m ↦ by
      have hs := hS_step m; dsimp [η] at hs; linarith
    induction n using Int.induction_on with
    | zero => simp [z]
    | succ k ih =>
      calc (2 : ℝ) ^ ((k : ℤ) + 1) * z
          = 2 * ((2 : ℝ) ^ (k : ℤ) * z) := by
            rw [zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; ring
        _ = 2 * (ξ k + S k) := by rw [ih]
        _ = ξ ((k : ℤ) + 1) + S ((k : ℤ) + 1) := hstep_orb k
    | pred k ih =>
      have hk := hstep_orb (-(k : ℤ) - 1)
      rw [sub_add_cancel] at hk
      have hpow : (2 : ℝ) ^ (-(k : ℤ)) = 2 * (2 : ℝ) ^ (-(k : ℤ) - 1) := by
        rw [sub_eq_add_neg, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_neg_one]; ring
      rw [hpow, mul_assoc] at ih
      linarith
  refine ⟨z, Dynamics.twoSidedShadows_iff.mpr ⟨hε, fun n ↦ ?_⟩⟩
  rw [doublingHomeomorph_zpow_apply, Real.dist_eq, horb n, add_sub_cancel_left]
  have h1 : |S n| ≤ ∑' k : ℕ, |(1 / 2 : ℝ) ^ (k + 1) * η (n + k)| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hS_sum n).norm
  have h2 : (∑' k : ℕ, |(1 / 2 : ℝ) ^ (k + 1) * η (n + k)|) ≤
      ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (ε / 2) :=
    (hS_sum n).abs.tsum_le_tsum
      (fun k ↦ by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left (hη_le _) (by positivity))
      (hsum_geom.mul_right (ε / 2))
  have h3 : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (ε / 2)) = ε / 2 := by
    rw [tsum_mul_right, htsum_geom, one_mul]
  linarith

/-- `doublingHomeomorph` (`x ↦ 2 * x` on `ℝ`) satisfies bounded-diameter pointed Gromov–Hausdorff
topological stability at every basepoint `x : ℝ`. -/
theorem isBoundedDiamPointedGHStable_doublingHomeomorph (x : ℝ) :
    IsBoundedDiamPointedGHStable x doublingHomeomorph :=
  isBoundedDiamPointedGHStable_of_expansive_shadowing x isTwoSidedExpansive_doublingHomeomorph
    hasTwoSidedShadowing_doublingHomeomorph

/-- Joint non-compact proper witness for Theorem 4.3: `(ℝ, 0, doublingHomeomorph)` is non-compact
and proper, is `𝒞(ℝ)`-expansive with `𝒞(ℝ)`-shadowing, satisfies both repaired pointed
Gromov–Hausdorff stability properties (`IsCTopologicallyGHStable` and
`IsBoundedDiamPointedGHStable`), and refutes `IsTopologicallyPointedGHStableLiteral`. -/
theorem noncompact_proper_doublingHomeomorph_witness :
    ¬ CompactSpace ℝ ∧ ProperSpace ℝ ∧
      IsCExpansive doublingHomeomorph ∧
      Dynamics.HasTopologicalShadowing doublingHomeomorph.toEquiv ∧
      IsCTopologicallyGHStable (0 : ℝ) doublingHomeomorph ∧
      IsBoundedDiamPointedGHStable (0 : ℝ) doublingHomeomorph ∧
      ¬ IsTopologicallyPointedGHStableLiteral (0 : ℝ) doublingHomeomorph :=
  ⟨not_compactSpace_iff.mpr inferInstance, inferInstance, isCExpansive_doublingHomeomorph,
    hasCShadowing_doublingHomeomorph, isCTopologicallyGHStable_doublingHomeomorph_zero,
    isBoundedDiamPointedGHStable_doublingHomeomorph 0,
    not_isTopologicallyPointedGHStableLiteral_doublingHomeomorph⟩

end Papers.arxiv_2204_06649
