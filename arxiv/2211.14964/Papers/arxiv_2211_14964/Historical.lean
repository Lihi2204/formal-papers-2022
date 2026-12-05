module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriaan de Clercq, "The Daniell Integral:
   Integration without measure", arXiv:2211.14964v1, https://arxiv.org/abs/2211.14964. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Historical Background: Darboux and Lebesgue Integration

This module formalizes the mathematical definitions, theorems, and examples from Section 2
(*Historical Background*) of Adriaan de Clercq, *The Daniell Integral: Integration without
measure* (`arXiv:2211.14964v1`), under standard Lean axioms:

* Finite partitions `IntervalPartition a b` of `[a, b]` ordered by refinement, Darboux upper and
  lower sums `darbouxUpperSum` and `darbouxLowerSum`, Darboux oscillation `darbouxOscillation`,
  upper and lower Darboux integrals `darbouxUpperIntegral` and `darbouxLowerIntegral`, partition
  mesh `darbouxMesh`, and tagged Darboux–Riemann sums `darbouxTaggedSum`.
* Equivalence of tagged Darboux–Riemann sum convergence (under refinement and mesh), vanishing
  oscillation, and equality of upper and lower Darboux integrals (`darboux_riemann_tfae`), plus
  identification of `darbouxIntegral` with `intervalIntegral`.
* Continuity-implies-integrability, continuity and differentiability of the indefinite Darboux
  integral, and the Fundamental Theorem of Calculus for Darboux-integrable derivatives.
* Darboux's telescoping exponential series non-interchange example (`integral_darbouxSeriesLimit`)
  alongside Arzelà's uniform-convergence interchange theorem.
* Lebesgue's Fundamental Theorem of Calculus for bounded derivatives and Lebesgue's Bounded
  Convergence Theorem on `[a, b]`.

## Source correspondence

* `Amalgamation.tex` (`arXiv:2211.14964v1`, lines 285–709):
  `\label{eqn:Delta}`, Theorem 2.1, Darboux properties (lines 363–372), Theorem 2.2
  (`\label{thm:ftc2}`), Darboux's series and Arzelà's theorem (lines 412–439), Theorem 2.3
  (lines 692–696), and Theorem 2.4 (lines 697–701).
-/

public section
noncomputable section

namespace Papers.arxiv_2211_14964

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ### Finite interval partitions and Darboux sums -/

/-- A finite partition of `[a, b]`, represented by its finite set of partition points containing
`a` and `b` and contained in `Set.uIcc a b`. -/
@[ext]
structure IntervalPartition (a b : ℝ) where
  /-- The finite set of partition points. -/
  pts : Finset ℝ
  /-- Left endpoint membership. -/
  a_mem : a ∈ pts
  /-- Right endpoint membership. -/
  b_mem : b ∈ pts
  /-- Every partition point lies in `Set.uIcc a b`. -/
  pts_sub : ∀ x ∈ pts, x ∈ Set.uIcc a b

instance instPartialOrderIntervalPartition (a b : ℝ) : PartialOrder (IntervalPartition a b) where
  le P Q := P.pts ⊆ Q.pts
  le_refl P := Finset.Subset.refl P.pts
  le_trans _ _ _ h₁ h₂ := Finset.Subset.trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := IntervalPartition.ext (Finset.Subset.antisymm h₁ h₂)

instance instSemilatticeSupIntervalPartition (a b : ℝ) :
    SemilatticeSup (IntervalPartition a b) where
  sup P Q := ⟨P.pts ∪ Q.pts, Finset.mem_union_left _ P.a_mem, Finset.mem_union_left _ P.b_mem,
    fun x hx ↦ (Finset.mem_union.mp hx).elim (P.pts_sub x) (Q.pts_sub x)⟩
  le_sup_left _ _ := Finset.subset_union_left
  le_sup_right _ _ := Finset.subset_union_right
  sup_le _ _ _ h₁ h₂ := Finset.union_subset h₁ h₂

instance instOrderBotIntervalPartition (a b : ℝ) : OrderBot (IntervalPartition a b) where
  bot := ⟨{a, b}, by simp, by simp, fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact left_mem_uIcc
    · rw [Finset.mem_singleton.mp hx]; exact right_mem_uIcc⟩
  bot_le P := Finset.insert_subset_iff.mpr ⟨P.a_mem, Finset.singleton_subset_iff.mpr P.b_mem⟩

instance instInhabitedIntervalPartition (a b : ℝ) : Inhabited (IntervalPartition a b) := ⟨⊥⟩

@[simp] theorem IntervalPartition.le_iff {a b : ℝ} (P Q : IntervalPartition a b) :
    P ≤ Q ↔ P.pts ⊆ Q.pts := by rfl

/-- Number of subintervals determined by `P` (`P.pts.card - 1`). -/
def IntervalPartition.n {a b : ℝ} (P : IntervalPartition a b) : ℕ := P.pts.card - 1

theorem IntervalPartition.card_pts {a b : ℝ} (P : IntervalPartition a b) :
    P.pts.card = P.n + 1 := by
  have : 0 < P.pts.card := Finset.card_pos.mpr ⟨a, P.a_mem⟩; rw [IntervalPartition.n]; omega

/-- The `i`-th partition point `x_i` in strictly increasing order (`0 ≤ i ≤ P.n`). -/
def IntervalPartition.point {a b : ℝ} (P : IntervalPartition a b) (i : Fin (P.n + 1)) : ℝ :=
  P.pts.orderEmbOfFin P.card_pts i

/-- Left endpoint `x_i` of the `i`-th subinterval of `P`. -/
def IntervalPartition.left {a b : ℝ} (P : IntervalPartition a b) (i : Fin P.n) : ℝ :=
  P.point i.castSucc

/-- Right endpoint `x_{i+1}` of the `i`-th subinterval of `P`. -/
def IntervalPartition.right {a b : ℝ} (P : IntervalPartition a b) (i : Fin P.n) : ℝ :=
  P.point i.succ

/-- Width `δ_i = x_{i+1} - x_i` of the `i`-th subinterval of `P`. -/
def IntervalPartition.delta {a b : ℝ} (P : IntervalPartition a b) (i : Fin P.n) : ℝ :=
  P.right i - P.left i

theorem IntervalPartition.strictMono_point {a b : ℝ} (P : IntervalPartition a b) :
    StrictMono P.point := (P.pts.orderEmbOfFin P.card_pts).strictMono

theorem IntervalPartition.point_mem {a b : ℝ} (P : IntervalPartition a b) (i : Fin (P.n + 1)) :
    P.point i ∈ P.pts := Finset.orderEmbOfFin_mem P.pts P.card_pts i

@[simp] theorem IntervalPartition.n_eq_zero_of_eq {a : ℝ} (P : IntervalPartition a a) :
    P.n = 0 := by
  have heq : P.pts = {a} := Finset.Subset.antisymm
    (fun x hx ↦ by simpa [uIcc_self] using P.pts_sub x hx)
    (Finset.singleton_subset_iff.mpr P.a_mem)
  simp [IntervalPartition.n, heq]

theorem IntervalPartition.pts_sub_Icc {a b : ℝ} (hab : a ≤ b) (P : IntervalPartition a b)
    {x : ℝ} (hx : x ∈ P.pts) : x ∈ Set.Icc a b := by simpa [uIcc_of_le hab] using P.pts_sub x hx

@[simp] theorem IntervalPartition.point_zero {a b : ℝ} (hab : a ≤ b) (P : IntervalPartition a b) :
    P.point 0 = a := by
  obtain ⟨j, hj⟩ : a ∈ Set.range P.point :=
    (Finset.range_orderEmbOfFin P.pts P.card_pts).symm ▸ P.a_mem
  exact le_antisymm ((P.strictMono_point.monotone (Fin.zero_le j)).trans_eq hj)
    (P.pts_sub_Icc hab (P.point_mem 0)).1

@[simp] theorem IntervalPartition.point_last {a b : ℝ} (hab : a ≤ b) (P : IntervalPartition a b) :
    P.point (Fin.last P.n) = b := by
  obtain ⟨j, hj⟩ : b ∈ Set.range P.point :=
    (Finset.range_orderEmbOfFin P.pts P.card_pts).symm ▸ P.b_mem
  exact le_antisymm (P.pts_sub_Icc hab (P.point_mem _)).2
    (hj.symm.trans_le (P.strictMono_point.monotone (Fin.le_last j)))

theorem IntervalPartition.left_lt_right {a b : ℝ} (P : IntervalPartition a b) (i : Fin P.n) :
    P.left i < P.right i := P.strictMono_point i.castSucc_lt_succ

theorem IntervalPartition.delta_pos {a b : ℝ} (P : IntervalPartition a b) (i : Fin P.n) :
    0 < P.delta i := sub_pos.mpr (P.left_lt_right i)

theorem IntervalPartition.Icc_sub {a b : ℝ} (hab : a ≤ b) (P : IntervalPartition a b)
    (i : Fin P.n) : Set.Icc (P.left i) (P.right i) ⊆ Set.Icc a b := fun _ hx ↦
  ⟨(P.pts_sub_Icc hab (P.point_mem i.castSucc)).1.trans hx.1,
    hx.2.trans (P.pts_sub_Icc hab (P.point_mem i.succ)).2⟩

theorem IntervalPartition.Ioc_sub {a b : ℝ} (hab : a ≤ b) (P : IntervalPartition a b)
    (i : Fin P.n) : Set.Ioc (P.left i) (P.right i) ⊆ Set.Ioc a b := fun _ hx ↦
  ⟨(P.pts_sub_Icc hab (P.point_mem i.castSucc)).1.trans_lt hx.1,
    hx.2.trans (P.pts_sub_Icc hab (P.point_mem i.succ)).2⟩

theorem IntervalPartition.sum_telescope {a b : ℝ} (P : IntervalPartition a b) (g : ℝ → ℝ) :
    ∑ i : Fin P.n, (g (P.right i) - g (P.left i)) =
      g (P.point (Fin.last P.n)) - g (P.point 0) := by
  have h : ∀ m (f : Fin (m + 1) → ℝ),
      ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0 := by
    intro m; induction m with
    | zero => intro f; simp
    | succ m ih =>
      intro f
      have hcs : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc := fun _ ↦ Fin.ext rfl
      rw [Fin.sum_univ_castSucc]; simp_rw [hcs]
      rw [ih (fun i ↦ f i.castSucc), show Fin.last (m + 1) = (Fin.last m).succ from Fin.ext rfl,
        Fin.castSucc_zero]; ring
  exact h P.n (g ∘ P.point)

theorem IntervalPartition.sum_delta {a b : ℝ} (hab : a ≤ b) (P : IntervalPartition a b) :
    ∑ i : Fin P.n, P.delta i = b - a := by
  simpa [IntervalPartition.delta, P.point_last hab, P.point_zero hab] using P.sum_telescope id

private theorem IntervalPartition.disjoint_Ioc {a b : ℝ} (P : IntervalPartition a b)
    {i j : Fin P.n} (hij : i ≠ j) :
    Disjoint (Set.Ioc (P.left i) (P.right i)) (Set.Ioc (P.left j) (P.right j)) := by
  rw [Set.disjoint_left]; intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact not_lt_of_ge (P.strictMono_point.monotone (Fin.succ_le_castSucc_iff.mpr hlt))
      (hxj.1.trans_le hxi.2)
  · exact not_lt_of_ge (P.strictMono_point.monotone (Fin.succ_le_castSucc_iff.mpr hgt))
      (hxi.1.trans_le hxj.2)

private theorem IntervalPartition.exists_mem_Ioc {a b : ℝ} (hab : a ≤ b)
    (P : IntervalPartition a b) {x : ℝ} (hx : x ∈ Set.Ioc a b) :
    ∃ i : Fin P.n, x ∈ Set.Ioc (P.left i) (P.right i) := by
  classical
  let S : Finset (Fin (P.n + 1)) := Finset.univ.filter fun k ↦ P.point k < x
  have h0 : (0 : Fin (P.n + 1)) ∈ S := by simp [S, P.point_zero hab, hx.1]
  let k := S.max' ⟨0, h0⟩
  have hk_lt : P.point k < x := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0⟩)).2
  have hk_ne : k ≠ Fin.last P.n := by
    intro heq; rw [heq, P.point_last hab] at hk_lt; exact not_lt_of_ge hx.2 hk_lt
  obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hk_ne
  refine ⟨i, by rw [IntervalPartition.left, hi]; exact hk_lt, le_of_not_gt fun hgt ↦ ?_⟩
  have hle : i.succ ≤ k := Finset.le_max' S i.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
  rw [← hi] at hle; exact not_le_of_gt i.castSucc_lt_succ hle

private theorem IntervalPartition.notMem_Ioo_of_mem_pts {a b : ℝ} (P : IntervalPartition a b)
    (i : Fin P.n) {z : ℝ} (hz : z ∈ P.pts) : z ∉ Set.Ioo (P.left i) (P.right i) := by
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin P.pts P.card_pts] at hz
  rcases hz with ⟨u, rfl⟩; intro ⟨h1, h2⟩
  have hu1 : i.castSucc < u := P.strictMono_point.lt_iff_lt.mp h1
  have hu2 : u < i.succ := P.strictMono_point.lt_iff_lt.mp h2
  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hu1 hu2; omega

private theorem IntervalPartition.Icc_sub_of_disjoint_pts {a b c d : ℝ}
    (Q : IntervalPartition a b) (P : IntervalPartition c d) (j : Fin Q.n) (i : Fin P.n)
    {x : ℝ} (hxQ : x ∈ Set.Ioc (Q.left j) (Q.right j)) (hxP : x ∈ Set.Ioc (P.left i) (P.right i))
    (hdisj : ∀ p ∈ P.pts, p ∉ Set.Ioo (Q.left j) (Q.right j)) :
    Set.Icc (Q.left j) (Q.right j) ⊆ Set.Icc (P.left i) (P.right i) := by
  have hl : P.left i ≤ Q.left j := by
    by_contra! h; exact hdisj _ (P.point_mem i.castSucc) ⟨h, hxP.1.trans_le hxQ.2⟩
  have hr : Q.right j ≤ P.right i := by
    by_contra! h; exact hdisj _ (P.point_mem i.succ) ⟨hxQ.1.trans_le hxP.2, h⟩
  exact fun _ hy ↦ ⟨hl.trans hy.1, hy.2.trans hr⟩

/-- Supremum `M_i = sup {f(x) | x_i ≤ x ≤ x_{i+1}}` on the `i`-th subinterval of `P`. -/
def darbouxSubSup (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b) (i : Fin P.n) : ℝ :=
  sSup (f '' Set.Icc (P.left i) (P.right i))

/-- Infimum `m_i = inf {f(x) | x_i ≤ x ≤ x_{i+1}}` on the `i`-th subinterval of `P`. -/
def darbouxSubInf (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b) (i : Fin P.n) : ℝ :=
  sInf (f '' Set.Icc (P.left i) (P.right i))

/-- Darboux upper sum `M(P) = ∑_i M_i (x_{i+1} - x_i)`. -/
def darbouxUpperSum (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b) : ℝ :=
  ∑ i : Fin P.n, darbouxSubSup f P i * P.delta i

/-- Darboux lower sum `m(P) = ∑_i m_i (x_{i+1} - x_i)`. -/
def darbouxLowerSum (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b) : ℝ :=
  ∑ i : Fin P.n, darbouxSubInf f P i * P.delta i

/-- Darboux oscillation `Δ(P) = M(P) - m(P)`. -/
def darbouxOscillation (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b) : ℝ :=
  darbouxUpperSum f P - darbouxLowerSum f P

/-- Upper Darboux integral `inf_P M(P)` over all partitions of `[a, b]`. -/
def darbouxUpperIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sInf (Set.range (darbouxUpperSum f : IntervalPartition a b → ℝ))

/-- Lower Darboux integral `sup_P m(P)` over all partitions of `[a, b]`. -/
def darbouxLowerIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup (Set.range (darbouxLowerSum f : IntervalPartition a b → ℝ))

/-- Mesh `‖P‖ = max_i (x_{i+1} - x_i)` of a partition `P` (`0` when `P` has `0` subintervals). -/
def darbouxMesh {a b : ℝ} (P : IntervalPartition a b) : ℝ :=
  if h : 0 < P.n then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ P.delta else 0

/-- Tagged Darboux–Riemann sum `S = ∑_i δ_i f(x_i + θ_i δ_i)` for tags `θ_i ∈ [0, 1]`. -/
def darbouxTaggedSum (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b)
    (θ : Fin P.n → ℝ) : ℝ :=
  ∑ i : Fin P.n, P.delta i * f (P.left i + θ i * P.delta i)

theorem darbouxUpperSum_def (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b) :
    darbouxUpperSum f P = ∑ i : Fin P.n, darbouxSubSup f P i * P.delta i := by rfl

theorem darbouxLowerSum_def (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b) :
    darbouxLowerSum f P = ∑ i : Fin P.n, darbouxSubInf f P i * P.delta i := by rfl

theorem darbouxOscillation_def (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b) :
    darbouxOscillation f P = darbouxUpperSum f P - darbouxLowerSum f P := by rfl

theorem darbouxOscillation_eq_sum (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b) :
    darbouxOscillation f P =
      ∑ i : Fin P.n, (darbouxSubSup f P i - darbouxSubInf f P i) * P.delta i := by
  simp [darbouxOscillation, darbouxUpperSum, darbouxLowerSum, ← Finset.sum_sub_distrib, sub_mul]

theorem darbouxUpperIntegral_def (f : ℝ → ℝ) (a b : ℝ) :
    darbouxUpperIntegral f a b =
      sInf (Set.range (darbouxUpperSum f : IntervalPartition a b → ℝ)) := by rfl

theorem darbouxLowerIntegral_def (f : ℝ → ℝ) (a b : ℝ) :
    darbouxLowerIntegral f a b =
      sSup (Set.range (darbouxLowerSum f : IntervalPartition a b → ℝ)) := by rfl

theorem darbouxTaggedSum_def (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b)
    (θ : Fin P.n → ℝ) :
    darbouxTaggedSum f P θ = ∑ i : Fin P.n, P.delta i * f (P.left i + θ i * P.delta i) := by rfl

@[simp] theorem darbouxSubInf_eq_neg_subSup_neg (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b)
    (i : Fin P.n) : darbouxSubInf f P i = -darbouxSubSup (fun x ↦ -f x) P i := by
  rw [darbouxSubInf, darbouxSubSup, Real.sInf_def]; congr 2; ext y
  simp only [Set.mem_neg, Set.mem_image]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩⟩

theorem darbouxLowerSum_eq_neg_upperSum_neg (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b) :
    darbouxLowerSum f P = -darbouxUpperSum (fun x ↦ -f x) P := by
  simp [darbouxLowerSum, darbouxUpperSum, ← Finset.sum_neg_distrib]

theorem darbouxLowerIntegral_eq_neg_upperIntegral_neg (f : ℝ → ℝ) (a b : ℝ) :
    darbouxLowerIntegral f a b = -darbouxUpperIntegral (fun x ↦ -f x) a b := by
  rw [darbouxLowerIntegral, darbouxUpperIntegral, Real.sInf_def, neg_neg]; congr 1; ext y
  simp [Set.mem_neg, darbouxLowerSum_eq_neg_upperSum_neg, neg_eq_iff_eq_neg]

@[simp] theorem darbouxUpperSum_self (f : ℝ → ℝ) (a : ℝ) (P : IntervalPartition a a) :
    darbouxUpperSum f P = 0 := Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (P.n_eq_zero_of_eq ▸ i)

@[simp] theorem darbouxMesh_self (a : ℝ) (P : IntervalPartition a a) : darbouxMesh P = 0 := by
  simp [darbouxMesh]

@[simp] theorem darbouxUpperIntegral_self (f : ℝ → ℝ) (a : ℝ) : darbouxUpperIntegral f a a = 0 := by
  have hrange : Set.range (darbouxUpperSum f : IntervalPartition a a → ℝ) = {0} := by
    ext y; simp [eq_comm]
  simp [darbouxUpperIntegral, hrange]

@[simp] theorem darbouxLowerIntegral_self (f : ℝ → ℝ) (a : ℝ) : darbouxLowerIntegral f a a = 0 := by
  simp [darbouxLowerIntegral_eq_neg_upperIntegral_neg]

theorem delta_le_darbouxMesh {a b : ℝ} (P : IntervalPartition a b) (i : Fin P.n) :
    P.delta i ≤ darbouxMesh P := by
  have h : 0 < P.n := Nat.zero_lt_of_lt i.isLt
  unfold darbouxMesh; split_ifs; exact Finset.le_sup' P.delta (Finset.mem_univ i)

theorem darbouxMesh_nonneg {a b : ℝ} (P : IntervalPartition a b) : 0 ≤ darbouxMesh P := by
  unfold darbouxMesh; split_ifs with h
  · exact (P.delta_pos ⟨0, h⟩).le.trans (Finset.le_sup' P.delta (Finset.mem_univ _))
  · exact le_rfl

theorem darbouxMesh_lt_iff {a b : ℝ} (P : IntervalPartition a b) {δ : ℝ} (hδ : 0 < δ) :
    darbouxMesh P < δ ↔ ∀ i : Fin P.n, P.delta i < δ := by
  unfold darbouxMesh; split_ifs with h
  · refine ⟨fun H i ↦ (Finset.le_sup' P.delta (Finset.mem_univ i)).trans_lt H, fun H ↦ ?_⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ P.delta
    exact hi ▸ H i
  · exact ⟨fun _ i ↦ False.elim (h (Nat.zero_lt_of_lt i.isLt)), fun _ ↦ hδ⟩

private theorem exists_partition_mesh_lt {a b : ℝ} (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : IntervalPartition a b, darbouxMesh P < δ := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · exact ⟨⊥, by simp [hδ]⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
    have hNpos : 0 < N := Nat.cast_pos.mp ((div_pos (sub_pos.mpr hab') hδ).trans hN)
    have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hNpos
    let g : Fin (N + 1) → ℝ := fun k ↦ a + (k : ℝ) / (N : ℝ) * (b - a)
    have hg_mono : StrictMono g := fun j k hjk ↦ add_lt_add_right
      (mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (Nat.cast_lt.mpr hjk) hNR)
        (sub_pos.mpr hab')) a
    let ptsN : Finset ℝ := Finset.univ.image g
    have hsub : ∀ x ∈ ptsN, x ∈ Set.uIcc a b := by
      intro x hx; rw [uIcc_of_le hab]; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      have hdiv : (k : ℝ) / (N : ℝ) ≤ 1 :=
        (div_le_one hNR).mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.isLt))
      exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hab)),
        by dsimp [g]; linarith [mul_le_mul_of_nonneg_right hdiv (sub_nonneg.mpr hab)]⟩
    let P₀ : IntervalPartition a b :=
      ⟨ptsN, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [g]⟩,
        Finset.mem_image.mpr ⟨Fin.last N, Finset.mem_univ _, by
          simp [g]; field_simp [hNR.ne']; ring⟩, hsub⟩
    have hcard : ptsN.card = N + 1 := by
      rw [Finset.card_image_of_injective _ hg_mono.injective, Finset.card_univ, Fintype.card_fin]
    have hn_eq : P₀.n = N := by
      have hcp := P₀.card_pts; change ptsN.card = P₀.n + 1 at hcp; omega
    refine ⟨P₀, (darbouxMesh_lt_iff P₀ hδ).mpr fun i ↦ ?_⟩
    let g' : Fin (P₀.n + 1) → ℝ := fun k ↦ g (k.cast (congrArg (· + 1) hn_eq))
    have hg'_eq : g' = P₀.point := Finset.orderEmbOfFin_unique P₀.card_pts
      (fun k ↦ Finset.mem_image_of_mem g (Finset.mem_univ _))
      (fun j k hjk ↦ hg_mono hjk)
    have hdel : P₀.delta i = (b - a) / (N : ℝ) := by
      simp only [IntervalPartition.delta, IntervalPartition.right, IntervalPartition.left,
        ← hg'_eq, g', g, Fin.val_cast, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      field_simp [hNR.ne']; ring
    rw [hdel]
    exact (div_lt_iff₀ hNR).mpr (((div_lt_iff₀ hδ).mp hN).trans_eq (mul_comm _ _))

theorem le_darbouxSubSup {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hbdd : BddAbove (f '' Set.Icc a b)) (P : IntervalPartition a b) (i : Fin P.n)
    {x : ℝ} (hx : x ∈ Set.Icc (P.left i) (P.right i)) : f x ≤ darbouxSubSup f P i :=
  le_csSup (hbdd.mono (Set.image_mono (P.Icc_sub hab i))) (Set.mem_image_of_mem f hx)

theorem darbouxSubInf_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hbdd : BddBelow (f '' Set.Icc a b)) (P : IntervalPartition a b) (i : Fin P.n)
    {x : ℝ} (hx : x ∈ Set.Icc (P.left i) (P.right i)) : darbouxSubInf f P i ≤ f x :=
  csInf_le (hbdd.mono (Set.image_mono (P.Icc_sub hab i))) (Set.mem_image_of_mem f hx)

/-- Every tagged Darboux–Riemann sum lies below the upper Darboux sum on the same partition. -/
theorem darbouxTaggedSum_le_darbouxUpperSum {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hbdd : BddAbove (f '' Set.Icc a b)) (P : IntervalPartition a b) (θ : Fin P.n → ℝ)
    (hθ : ∀ i, θ i ∈ Set.Icc 0 1) : darbouxTaggedSum f P θ ≤ darbouxUpperSum f P := by
  rw [darbouxTaggedSum, darbouxUpperSum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hpos := (P.delta_pos i).le
  have hmem : P.left i + θ i * P.delta i ∈ Set.Icc (P.left i) (P.right i) :=
    ⟨le_add_of_nonneg_right (mul_nonneg (hθ i).1 hpos), by
      have := mul_le_mul_of_nonneg_right (hθ i).2 hpos
      dsimp [IntervalPartition.delta] at *; linarith⟩
  linarith [mul_le_mul_of_nonneg_right (le_darbouxSubSup hab hbdd P i hmem) hpos]

/-- Every tagged Darboux–Riemann sum lies above the lower Darboux sum on the same partition. -/
theorem darbouxLowerSum_le_darbouxTaggedSum {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hbdd : BddBelow (f '' Set.Icc a b)) (P : IntervalPartition a b) (θ : Fin P.n → ℝ)
    (hθ : ∀ i, θ i ∈ Set.Icc 0 1) : darbouxLowerSum f P ≤ darbouxTaggedSum f P θ := by
  rcases hbdd with ⟨m, hm⟩
  have h := darbouxTaggedSum_le_darbouxUpperSum (f := fun x ↦ -f x) hab
    ⟨-m, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hm ⟨x, hx, rfl⟩)⟩ P θ hθ
  have htag : darbouxTaggedSum (fun x ↦ -f x) P θ = -darbouxTaggedSum f P θ := by
    simp [darbouxTaggedSum, ← Finset.sum_neg_distrib]
  linarith [darbouxLowerSum_eq_neg_upperSum_neg f P]

theorem darbouxOscillation_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hbdd : BddBelow (f '' Set.Icc a b) ∧ BddAbove (f '' Set.Icc a b))
    (P : IntervalPartition a b) : 0 ≤ darbouxOscillation f P := by
  rw [darbouxOscillation_eq_sum]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr ?_) (P.delta_pos i).le
  have hmem := Set.left_mem_Icc.mpr (P.left_lt_right i).le
  exact (darbouxSubInf_le hab hbdd.1 P i hmem).trans (le_darbouxSubSup hab hbdd.2 P i hmem)

/-! ### Step-function representation, partition refinement, and Darboux–Riemann equivalence -/

private theorem integrable_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {μ : Measure ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {μ : Measure ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    rw [MeasureTheory.integral_add (hf x (Finset.mem_insert_self x s))
      (integrable_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private def upperStep (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b) (x : ℝ) : ℝ :=
  ∑ i : Fin P.n, (Set.Ioc (P.left i) (P.right i)).indicator (fun _ ↦ darbouxSubSup f P i) x

private theorem upperStep_eq_of_mem {f : ℝ → ℝ} {a b : ℝ} (P : IntervalPartition a b)
    (i : Fin P.n) {x : ℝ} (hx : x ∈ Set.Ioc (P.left i) (P.right i)) :
    upperStep f P x = darbouxSubSup f P i := by
  rw [upperStep, Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hx _
  · exact fun j _ hji ↦
      Set.indicator_of_notMem (Set.disjoint_left.mp (P.disjoint_Ioc hji.symm) hx) _
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

private theorem integrableOn_upperStep (f : ℝ → ℝ) {a b : ℝ} (P : IntervalPartition a b) :
    IntegrableOn (upperStep f P) (Set.Ioc a b) volume :=
  integrable_sum_aux Finset.univ fun _ _ ↦
    (integrableOn_const measure_Ioc_lt_top.ne).indicator measurableSet_Ioc

private theorem setIntegral_upperStep (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (P : IntervalPartition a b) :
    ∫ x in Set.Ioc a b, upperStep f P x = darbouxUpperSum f P := by
  unfold upperStep
  rw [integral_sum_aux Finset.univ fun _ _ ↦
    (integrableOn_const measure_Ioc_lt_top.ne).indicator measurableSet_Ioc, darbouxUpperSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_self_of_subset_right (P.Ioc_sub hab i), MeasureTheory.setIntegral_const,
    Real.volume_real_Ioc_of_le (P.left_lt_right i).le, smul_eq_mul, mul_comm,
    IntervalPartition.delta]

private theorem upperStep_le_of_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hbdd : BddAbove (f '' Set.Icc a b)) {P Q : IntervalPartition a b} (hPQ : P ≤ Q)
    {x : ℝ} (hx : x ∈ Set.Ioc a b) : upperStep f Q x ≤ upperStep f P x := by
  obtain ⟨i, hxi⟩ := P.exists_mem_Ioc hab hx
  obtain ⟨j, hxj⟩ := Q.exists_mem_Ioc hab hx
  rw [upperStep_eq_of_mem Q j hxj, upperStep_eq_of_mem P i hxi]
  exact csSup_le_csSup (hbdd.mono (Set.image_mono (P.Icc_sub hab i)))
    ((Set.nonempty_Icc.mpr (Q.left_lt_right j).le).image f)
    (Set.image_mono (Q.Icc_sub_of_disjoint_pts P j i hxj hxi fun p hp ↦
      Q.notMem_Ioo_of_mem_pts j (hPQ hp)))

/-- Refining a partition decreases (or preserves) the Darboux upper sum. -/
theorem darbouxUpperSum_antitone {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hbdd : BddAbove (f '' Set.Icc a b)) :
    Antitone (darbouxUpperSum f : IntervalPartition a b → ℝ) := fun P Q hPQ ↦ by
  rw [← setIntegral_upperStep f hab P, ← setIntegral_upperStep f hab Q]
  exact MeasureTheory.setIntegral_mono_on (integrableOn_upperStep f Q)
    (integrableOn_upperStep f P) measurableSet_Ioc fun _ hx ↦ upperStep_le_of_le hab hbdd hPQ hx

/-- Refining a partition increases (or preserves) the Darboux lower sum. -/
theorem darbouxLowerSum_monotone {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hbdd : BddBelow (f '' Set.Icc a b)) :
    Monotone (darbouxLowerSum f : IntervalPartition a b → ℝ) := fun P Q hPQ ↦ by
  rcases hbdd with ⟨m, hm⟩
  rw [darbouxLowerSum_eq_neg_upperSum_neg, darbouxLowerSum_eq_neg_upperSum_neg, neg_le_neg_iff]
  exact darbouxUpperSum_antitone hab
    ⟨-m, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hm ⟨x, hx, rfl⟩)⟩ hPQ

/-- Refining a partition decreases (or preserves) the Darboux oscillation `Δ(P)`. -/
theorem darbouxOscillation_antitone {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hbdd : BddBelow (f '' Set.Icc a b) ∧ BddAbove (f '' Set.Icc a b)) :
    Antitone (darbouxOscillation f : IntervalPartition a b → ℝ) := fun _ _ hPQ ↦
  sub_le_sub (darbouxUpperSum_antitone hab hbdd.2 hPQ) (darbouxLowerSum_monotone hab hbdd.1 hPQ)

/-- Every lower Darboux sum is bounded above by every upper Darboux sum. -/
theorem darbouxLowerSum_le_darbouxUpperSum {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hbdd : BddBelow (f '' Set.Icc a b) ∧ BddAbove (f '' Set.Icc a b))
    (P₁ P₂ : IntervalPartition a b) : darbouxLowerSum f P₁ ≤ darbouxUpperSum f P₂ :=
  (darbouxLowerSum_monotone hab hbdd.1 le_sup_left).trans <|
    (sub_nonneg.mp (darbouxOscillation_nonneg hab hbdd (P₁ ⊔ P₂))).trans
      (darbouxUpperSum_antitone hab hbdd.2 le_sup_right)

/-- The lower Darboux integral never exceeds the upper Darboux integral. -/
theorem darbouxLowerIntegral_le_darbouxUpperIntegral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hbdd : BddBelow (f '' Set.Icc a b) ∧ BddAbove (f '' Set.Icc a b)) :
    darbouxLowerIntegral f a b ≤ darbouxUpperIntegral f a b :=
  csSup_le (Set.range_nonempty _) fun _ ⟨P₁, h₁⟩ ↦
    h₁ ▸ le_csInf (Set.range_nonempty _) fun _ ⟨P₂, h₂⟩ ↦
      h₂ ▸ darbouxLowerSum_le_darbouxUpperSum hab hbdd P₁ P₂

/-- As `P` is refined along `atTop`, `M(P)` converges to the upper Darboux integral. -/
theorem tendsto_darbouxUpperSum_atTop {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hbdd : BddBelow (f '' Set.Icc a b) ∧ BddAbove (f '' Set.Icc a b)) :
    Tendsto (darbouxUpperSum f : IntervalPartition a b → ℝ) atTop
      (𝓝 (darbouxUpperIntegral f a b)) := by
  rw [darbouxUpperIntegral, ← iInf]
  exact tendsto_atTop_ciInf (darbouxUpperSum_antitone hab hbdd.2)
    ⟨darbouxLowerSum f ⊥,
      by rintro _ ⟨P, rfl⟩; exact darbouxLowerSum_le_darbouxUpperSum hab hbdd ⊥ P⟩

/-- As `P` is refined along `atTop`, `m(P)` converges to the lower Darboux integral. -/
theorem tendsto_darbouxLowerSum_atTop {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hbdd : BddBelow (f '' Set.Icc a b) ∧ BddAbove (f '' Set.Icc a b)) :
    Tendsto (darbouxLowerSum f : IntervalPartition a b → ℝ) atTop
      (𝓝 (darbouxLowerIntegral f a b)) := by
  rcases hbdd with ⟨⟨m, hm⟩, ⟨M, hM⟩⟩
  have heq : (darbouxLowerSum f : IntervalPartition a b → ℝ) =
      fun P ↦ -darbouxUpperSum (fun x ↦ -f x) P := funext (darbouxLowerSum_eq_neg_upperSum_neg f)
  rw [heq, darbouxLowerIntegral_eq_neg_upperIntegral_neg]
  exact (tendsto_darbouxUpperSum_atTop hab
    ⟨⟨-M, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hM ⟨x, hx, rfl⟩)⟩,
      ⟨-m, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hm ⟨x, hx, rfl⟩)⟩⟩).neg

private theorem exists_abs_le_of_bdd {f : ℝ → ℝ} {a b : ℝ}
    (hbdd : BddBelow (f '' Set.Icc a b) ∧ BddAbove (f '' Set.Icc a b)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Set.Icc a b, |f x| ≤ B := by
  rcases hbdd with ⟨⟨m, hm⟩, ⟨M, hM⟩⟩
  refine ⟨max 0 (max (-m) M), le_max_left _ _, fun x hx ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · have h1 : -m ≤ max 0 (max (-m) M) := (le_max_left (-m) M).trans (le_max_right 0 _)
    linarith [hm ⟨x, hx, rfl⟩]
  · exact (hM ⟨x, hx, rfl⟩).trans ((le_max_right (-m) M).trans (le_max_right 0 _))

private theorem darbouxUpperSum_le_add_mesh {f : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hB0 : 0 ≤ B) (hB : ∀ x ∈ Set.Icc a b, |f x| ≤ B) (P₀ P : IntervalPartition a b) :
    darbouxUpperSum f P ≤
      darbouxUpperSum f P₀ + 2 * B * (P₀.pts.card : ℝ) * darbouxMesh P := by
  classical
  have hbddA : BddAbove (f '' Set.Icc a b) :=
    ⟨B, by rintro _ ⟨x, hx, rfl⟩; exact (le_abs_self _).trans (hB x hx)⟩
  let Bad : Finset (Fin P.n) := Finset.univ.filter fun i ↦
    (P₀.pts.filter fun p ↦ p ∈ Set.Ioo (P.left i) (P.right i)).Nonempty
  have hcard : Bad.card ≤ P₀.pts.card :=
    Finset.card_le_card_of_forall_subsingleton' (r := fun p i ↦ p ∈ Set.Ioo (P.left i) (P.right i))
      (fun i hi ↦ by
        obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hi).2
        exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩)
      (fun p _ i hi j hj ↦ by
        by_contra hij
        exact Set.disjoint_left.mp
          ((P.disjoint_Ioc hij).mono Set.Ioo_subset_Ioc_self Set.Ioo_subset_Ioc_self) hi.2 hj.2)
  let err := fun x ↦ ∑ i ∈ Bad, (Set.Ioc (P.left i) (P.right i)).indicator (fun _ ↦ 2 * B) x
  have hint_err : IntegrableOn err (Set.Ioc a b) volume := integrable_sum_aux Bad fun _ _ ↦
    (integrableOn_const measure_Ioc_lt_top.ne).indicator measurableSet_Ioc
  have hpt : ∀ x ∈ Set.Ioc a b, upperStep f P x ≤ upperStep f P₀ x + err x := by
    intro x hx
    obtain ⟨i, hxi⟩ := P.exists_mem_Ioc hab hx; obtain ⟨j, hxj⟩ := P₀.exists_mem_Ioc hab hx
    rw [upperStep_eq_of_mem P i hxi, upperStep_eq_of_mem P₀ j hxj]
    by_cases hi : i ∈ Bad
    · have hind : err x = 2 * B := by
        dsimp only [err]; rw [Finset.sum_eq_single i]
        · exact Set.indicator_of_mem hxi _
        · exact fun k _ hki ↦
            Set.indicator_of_notMem (Set.disjoint_left.mp (P.disjoint_Ioc hki.symm) hxi) _
        · exact fun hnot ↦ False.elim (hnot hi)
      have hsup : darbouxSubSup f P i ≤ B := csSup_le
        ((Set.nonempty_Icc.mpr (P.left_lt_right i).le).image f)
        (by rintro _ ⟨y, hy, rfl⟩; exact (le_abs_self _).trans (hB y (P.Icc_sub hab i hy)))
      have hmem := Set.left_mem_Icc.mpr (P₀.left_lt_right j).le
      have hinf : -B ≤ darbouxSubSup f P₀ j :=
        (neg_le_of_abs_le (hB _ (P₀.Icc_sub hab j hmem))).trans
          (le_darbouxSubSup hab hbddA P₀ j hmem)
      linarith
    · have h0 : 0 ≤ err x :=
        Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _
      have hsub := P.Icc_sub_of_disjoint_pts P₀ i j hxi hxj fun p hp hpioo ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨p, Finset.mem_filter.mpr ⟨hp, hpioo⟩⟩⟩)
      have hle : darbouxSubSup f P i ≤ darbouxSubSup f P₀ j := csSup_le_csSup
        (hbddA.mono (Set.image_mono (P₀.Icc_sub hab j)))
        ((Set.nonempty_Icc.mpr (P.left_lt_right i).le).image f) (Set.image_mono hsub)
      linarith
  have h1 : darbouxUpperSum f P ≤ darbouxUpperSum f P₀ + ∫ x in Set.Ioc a b, err x := by
    rw [← setIntegral_upperStep f hab P, ← setIntegral_upperStep f hab P₀,
      ← MeasureTheory.integral_add (integrableOn_upperStep f P₀) hint_err]
    exact MeasureTheory.setIntegral_mono_on (integrableOn_upperStep f P)
      ((integrableOn_upperStep f P₀).add hint_err) measurableSet_Ioc hpt
  have h2 : (∫ x in Set.Ioc a b, err x) ≤ 2 * B * (P₀.pts.card : ℝ) * darbouxMesh P := by
    dsimp only [err]; rw [integral_sum_aux Bad fun _ _ ↦
      (integrableOn_const measure_Ioc_lt_top.ne).indicator measurableSet_Ioc]
    calc ∑ i ∈ Bad, ∫ x in Set.Ioc a b,
            (Set.Ioc (P.left i) (P.right i)).indicator (fun _ ↦ 2 * B) x
        = ∑ i ∈ Bad, 2 * B * P.delta i := Finset.sum_congr rfl fun i _ ↦ by
          rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_self_of_subset_right (P.Ioc_sub hab i), MeasureTheory.setIntegral_const,
            Real.volume_real_Ioc_of_le (P.left_lt_right i).le, smul_eq_mul, mul_comm,
            IntervalPartition.delta]
      _ ≤ ∑ _i ∈ Bad, 2 * B * darbouxMesh P := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (delta_le_darbouxMesh P i) (by positivity)
      _ ≤ 2 * B * (P₀.pts.card : ℝ) * darbouxMesh P := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
            (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * B) (darbouxMesh_nonneg P))
          linarith
  linarith

private theorem exists_taggedSum_gt_upperSum_sub {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (P : IntervalPartition a b) {η : ℝ} (hη : 0 < η) :
    ∃ θ : Fin P.n → ℝ, (∀ i, θ i ∈ Set.Icc 0 1) ∧
      darbouxUpperSum f P - η < darbouxTaggedSum f P θ := by
  by_cases hn : P.n = 0
  · refine ⟨fun i ↦ Fin.elim0 (hn ▸ i), fun i ↦ Fin.elim0 (hn ▸ i), ?_⟩
    have h1 : darbouxUpperSum f P = 0 := Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (hn ▸ i)
    have h2 : darbouxTaggedSum f P (fun i ↦ Fin.elim0 (hn ▸ i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (hn ▸ i)
    linarith
  · have hba : 0 < b - a := by
      rw [← P.sum_delta hab]
      exact Finset.sum_pos (fun i _ ↦ P.delta_pos i) ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    have hε : 0 < η / (2 * (b - a)) := div_pos hη (by positivity)
    have hex : ∀ i : Fin P.n, ∃ t ∈ Set.Icc 0 1,
        darbouxSubSup f P i - η / (2 * (b - a)) < f (P.left i + t * P.delta i) := fun i ↦ by
      obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup
        ((Set.nonempty_Icc.mpr (P.left_lt_right i).le).image f)
        (sub_lt_self (darbouxSubSup f P i) hε)
      have hpos := P.delta_pos i
      refine ⟨(y - P.left i) / P.delta i, ⟨div_nonneg (sub_nonneg.mpr hy.1) hpos.le,
        (div_le_one hpos).mpr (sub_le_sub_right hy.2 _)⟩, ?_⟩
      rwa [div_mul_cancel₀ _ hpos.ne', add_sub_cancel]
    choose θ hθ_mem hθ_gt using hex
    refine ⟨θ, hθ_mem, ?_⟩
    have hsum : ∑ i : Fin P.n, (darbouxSubSup f P i - η / (2 * (b - a))) * P.delta i ≤
        darbouxTaggedSum f P θ := by
      rw [darbouxTaggedSum]; exact Finset.sum_le_sum fun i _ ↦ by
        linarith [mul_lt_mul_of_pos_right (hθ_gt i) (P.delta_pos i)]
    have hlhs : ∑ i : Fin P.n, (darbouxSubSup f P i - η / (2 * (b - a))) * P.delta i =
        darbouxUpperSum f P - η / 2 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← darbouxUpperSum_def, ← Finset.mul_sum,
        P.sum_delta hab]; field_simp [hba.ne']
    linarith

theorem darbouxUpperIntegral_eq_lower_iff {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hbdd : BddBelow (f '' Set.Icc a b) ∧ BddAbove (f '' Set.Icc a b)) :
    darbouxUpperIntegral f a b = darbouxLowerIntegral f a b ↔
      ∀ ε > 0, ∃ P : IntervalPartition a b, darbouxOscillation f P < ε := by
  have hlo : BddBelow (Set.range (darbouxUpperSum f : IntervalPartition a b → ℝ)) :=
    ⟨darbouxLowerSum f ⊥,
      by rintro _ ⟨P, rfl⟩; exact darbouxLowerSum_le_darbouxUpperSum hab hbdd ⊥ P⟩
  have hhi : BddAbove (Set.range (darbouxLowerSum f : IntervalPartition a b → ℝ)) :=
    ⟨darbouxUpperSum f ⊥,
      by rintro _ ⟨P, rfl⟩; exact darbouxLowerSum_le_darbouxUpperSum hab hbdd P ⊥⟩
  constructor
  · intro heq ε hε
    obtain ⟨_, ⟨P₁, rfl⟩, hP₁⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
      (lt_add_of_pos_right (darbouxUpperIntegral f a b) (half_pos hε))
    obtain ⟨_, ⟨P₂, rfl⟩, hP₂⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _)
      (sub_lt_self (darbouxLowerIntegral f a b) (half_pos hε))
    refine ⟨P₁ ⊔ P₂, ?_⟩
    have := darbouxUpperSum_antitone hab hbdd.2 (le_sup_left : P₁ ≤ P₁ ⊔ P₂)
    have := darbouxLowerSum_monotone hab hbdd.1 (le_sup_right : P₂ ≤ P₁ ⊔ P₂)
    rw [darbouxOscillation]; linarith
  · intro h
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
      (darbouxLowerIntegral_le_darbouxUpperIntegral hab hbdd)
    obtain ⟨P, hP⟩ := h ε hε
    have h1 : darbouxUpperIntegral f a b ≤ darbouxUpperSum f P := csInf_le hlo ⟨P, rfl⟩
    have h2 : darbouxLowerSum f P ≤ darbouxLowerIntegral f a b := le_csSup hhi ⟨P, rfl⟩
    rw [darbouxOscillation] at hP; linarith

/-- Equivalence of Darboux and Riemann integrability criteria on `[a, b]`:
1. Convergence of tagged Darboux–Riemann sums under partition refinement.
2. Convergence of tagged Darboux–Riemann sums as the partition mesh tends to `0`.
3. Convergence of the Darboux oscillation `Δ(P)` to `0` under partition refinement.
4. Existence of partitions with arbitrarily small Darboux oscillation `Δ(P) < ε`.
5. Equality of the upper and lower Darboux integrals. -/
theorem darboux_riemann_tfae (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hbdd : BddBelow (f '' Set.Icc a b) ∧ BddAbove (f '' Set.Icc a b)) :
    List.TFAE
      [∃ I : ℝ, ∀ ε > 0, ∃ P₀ : IntervalPartition a b, ∀ P ≥ P₀, ∀ θ : Fin P.n → ℝ,
          (∀ i, θ i ∈ Set.Icc 0 1) → |darbouxTaggedSum f P θ - I| < ε,
       ∃ I : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ (P : IntervalPartition a b) (θ : Fin P.n → ℝ),
          darbouxMesh P < δ → (∀ i, θ i ∈ Set.Icc 0 1) → |darbouxTaggedSum f P θ - I| < ε,
       Tendsto (darbouxOscillation f : IntervalPartition a b → ℝ) atTop (𝓝 0),
       ∀ ε > 0, ∃ P : IntervalPartition a b, darbouxOscillation f P < ε,
       darbouxUpperIntegral f a b = darbouxLowerIntegral f a b] := by
  tfae_have 2 → 1 := by
    rintro ⟨I, hI⟩; refine ⟨I, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hmesh⟩ := hI ε hε; obtain ⟨P₀, hmesh_P₀⟩ := exists_partition_mesh_lt hab hδ
    refine ⟨P₀, fun P hPP₀ θ hθ ↦ hmesh P θ ((darbouxMesh_lt_iff P hδ).mpr fun i ↦ ?_) hθ⟩
    obtain ⟨j, hxj⟩ := P₀.exists_mem_Ioc hab (P.Ioc_sub hab i ⟨P.left_lt_right i, le_rfl⟩)
    have hsub := P.Icc_sub_of_disjoint_pts P₀ i j ⟨P.left_lt_right i, le_rfl⟩ hxj
      fun p hp ↦ P.notMem_Ioo_of_mem_pts i (hPP₀ hp)
    have h1 := (hsub (Set.left_mem_Icc.mpr (P.left_lt_right i).le)).1
    have h2 := (hsub (Set.right_mem_Icc.mpr (P.left_lt_right i).le)).2
    exact (by simp only [IntervalPartition.delta]; linarith : P.delta i ≤ P₀.delta j).trans_lt
      ((darbouxMesh_lt_iff P₀ hδ).mp hmesh_P₀ j)
  tfae_have 1 → 4 := by
    rintro ⟨I, hI⟩ ε hε; obtain ⟨P₀, hP₀⟩ := hI (ε / 4) (by positivity)
    obtain ⟨θ₁, hθ₁, hgt⟩ :=
      exists_taggedSum_gt_upperSum_sub (f := f) hab P₀ (by positivity : 0 < ε / 4)
    obtain ⟨θ₂, hθ₂, hgt₂⟩ := exists_taggedSum_gt_upperSum_sub (f := fun x ↦ -f x) hab P₀
      (by positivity : 0 < ε / 4)
    have htag_neg : darbouxTaggedSum (fun x ↦ -f x) P₀ θ₂ = -darbouxTaggedSum f P₀ θ₂ := by
      simp [darbouxTaggedSum, ← Finset.sum_neg_distrib]
    have h1 := abs_lt.mp (hP₀ P₀ le_rfl θ₁ hθ₁); have h2 := abs_lt.mp (hP₀ P₀ le_rfl θ₂ hθ₂)
    refine ⟨P₀, ?_⟩; rw [darbouxOscillation, darbouxLowerSum_eq_neg_upperSum_neg]; linarith
  tfae_have 4 → 3 := by
    intro h; rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨P₀, hP₀⟩ := h ε hε
    refine ⟨P₀, fun P hPP₀ ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (darbouxOscillation_nonneg hab hbdd P)]
    exact (darbouxOscillation_antitone hab hbdd hPP₀).trans_lt hP₀
  tfae_have 3 → 5 := by
    intro h0
    have hosc_fn : (darbouxOscillation f : IntervalPartition a b → ℝ) =
        fun P ↦ darbouxUpperSum f P - darbouxLowerSum f P := funext (darbouxOscillation_def f)
    have hlim : Tendsto (darbouxOscillation f : IntervalPartition a b → ℝ) atTop
        (𝓝 (darbouxUpperIntegral f a b - darbouxLowerIntegral f a b)) := by
      rw [hosc_fn]
      exact (tendsto_darbouxUpperSum_atTop hab hbdd).sub (tendsto_darbouxLowerSum_atTop hab hbdd)
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim h0)
  tfae_have 5 → 2 := by
    intro heq; refine ⟨darbouxUpperIntegral f a b, fun ε hε ↦ ?_⟩
    obtain ⟨P₀, hosc₀⟩ := (darbouxUpperIntegral_eq_lower_iff hab hbdd).mp heq (ε / 2) (half_pos hε)
    obtain ⟨B, hB0, hB⟩ := exists_abs_le_of_bdd hbdd
    let K : ℝ := 4 * B * (P₀.pts.card : ℝ) + 1
    have hK : 0 < K := by positivity
    refine ⟨(ε / 2) / K, div_pos (half_pos hε) hK, fun P θ hmesh hθ ↦ ?_⟩
    have hup := darbouxUpperSum_le_add_mesh hab hB0 hB P₀ P
    have hlo : darbouxLowerSum f P₀ - 2 * B * (P₀.pts.card : ℝ) * darbouxMesh P ≤
        darbouxLowerSum f P := by
      have hneg := darbouxUpperSum_le_add_mesh (f := fun x ↦ -f x) hab hB0
        (fun x hx ↦ by simpa using hB x hx) P₀ P
      linarith [darbouxLowerSum_eq_neg_upperSum_neg f P₀, darbouxLowerSum_eq_neg_upperSum_neg f P]
    have herr : 4 * B * (P₀.pts.card : ℝ) * darbouxMesh P < ε / 2 := by
      calc 4 * B * (P₀.pts.card : ℝ) * darbouxMesh P ≤ K * darbouxMesh P := by
            have := darbouxMesh_nonneg P; dsimp [K]; nlinarith
        _ < K * ((ε / 2) / K) := mul_lt_mul_of_pos_left hmesh hK
        _ = ε / 2 := mul_div_cancel₀ _ hK.ne'
    have hI_le : darbouxUpperIntegral f a b ≤ darbouxUpperSum f P := csInf_le
      ⟨darbouxLowerSum f ⊥,
        by rintro _ ⟨Q, rfl⟩; exact darbouxLowerSum_le_darbouxUpperSum hab hbdd ⊥ Q⟩ ⟨P, rfl⟩
    have hle_I : darbouxLowerSum f P ≤ darbouxUpperIntegral f a b := heq ▸ le_csSup
      ⟨darbouxUpperSum f ⊥,
        by rintro _ ⟨Q, rfl⟩; exact darbouxLowerSum_le_darbouxUpperSum hab hbdd Q ⊥⟩ ⟨P, rfl⟩
    rw [abs_lt]; constructor <;>
      linarith [darbouxOscillation_def f P₀, darbouxLowerSum_le_darbouxTaggedSum hab hbdd.1 P θ hθ,
        darbouxTaggedSum_le_darbouxUpperSum hab hbdd.2 P θ hθ]
  tfae_finish

/-! ### Darboux integrability and identification with `intervalIntegral` -/

/-- A function `f` is Darboux integrable on `[a, b]` when `f` is bounded below and above on
`[a, b]` and its upper and lower Darboux integrals coincide. -/
structure DarbouxIntegrable (f : ℝ → ℝ) (a b : ℝ) : Prop where
  /-- Lower boundedness on `[a, b]`. -/
  bddBelow : BddBelow (f '' Set.Icc a b)
  /-- Upper boundedness on `[a, b]`. -/
  bddAbove : BddAbove (f '' Set.Icc a b)
  /-- Equality of upper and lower Darboux integrals. -/
  upper_eq_lower : darbouxUpperIntegral f a b = darbouxLowerIntegral f a b

/-- The Darboux integral of `f` on `[a, b]`. -/
def darbouxIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ := darbouxUpperIntegral f a b

theorem darbouxIntegral_def (f : ℝ → ℝ) (a b : ℝ) :
    darbouxIntegral f a b = darbouxUpperIntegral f a b := by rfl

@[simp] theorem darbouxIntegrable_iff {f : ℝ → ℝ} {a b : ℝ} :
    DarbouxIntegrable f a b ↔ BddBelow (f '' Set.Icc a b) ∧ BddAbove (f '' Set.Icc a b) ∧
      darbouxUpperIntegral f a b = darbouxLowerIntegral f a b :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

@[simp] theorem darbouxIntegral_self (f : ℝ → ℝ) (a : ℝ) : darbouxIntegral f a a = 0 :=
  darbouxUpperIntegral_self f a

theorem darbouxIntegrable_self (f : ℝ → ℝ) (a : ℝ) : DarbouxIntegrable f a a :=
  ⟨by simp, by simp, by simp⟩

theorem DarbouxIntegrable.bdd {f : ℝ → ℝ} {a b : ℝ} (hf : DarbouxIntegrable f a b) :
    BddBelow (f '' Set.Icc a b) ∧ BddAbove (f '' Set.Icc a b) := ⟨hf.bddBelow, hf.bddAbove⟩

/-- Restriction of a Darboux-integrable function on `[a, b]` to `[c, d] ⊆ [a, b]` remains
Darboux integrable. -/
theorem DarbouxIntegrable.mono {f : ℝ → ℝ} {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ b) (hf : DarbouxIntegrable f a b) : DarbouxIntegrable f c d := by
  classical
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  have hsub : Set.Icc c d ⊆ Set.Icc a b := Set.Icc_subset_Icc hac hdb
  have hbdd_cd : BddBelow (f '' Set.Icc c d) ∧ BddAbove (f '' Set.Icc c d) :=
    ⟨hf.bddBelow.mono (Set.image_mono hsub), hf.bddAbove.mono (Set.image_mono hsub)⟩
  refine ⟨hbdd_cd.1, hbdd_cd.2, (darbouxUpperIntegral_eq_lower_iff hcd hbdd_cd).mpr fun ε hε ↦ ?_⟩
  obtain ⟨Q₀, hQ₀⟩ := (darbouxUpperIntegral_eq_lower_iff hab hf.bdd).mp hf.upper_eq_lower ε hε
  let extra : IntervalPartition a b := ⟨{a, b, c, d}, by simp, by simp, fun x hx ↦ by
    rw [uIcc_of_le hab]; rcases by simpa using hx with rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, hab⟩
    · exact ⟨hab, le_rfl⟩
    · exact ⟨hac, hcd.trans hdb⟩
    · exact ⟨hac.trans hcd, hdb⟩⟩
  let Q : IntervalPartition a b := Q₀ ⊔ extra
  have hQ_osc : darbouxOscillation f Q < ε :=
    (darbouxOscillation_antitone hab hf.bdd le_sup_left).trans_lt hQ₀
  let P : IntervalPartition c d := ⟨Q.pts.filter (· ∈ Set.Icc c d),
    Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (by simp [extra]), le_rfl, hcd⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (by simp [extra]), hcd, le_rfl⟩,
    fun x hx ↦ by rw [uIcc_of_le hcd]; exact (Finset.mem_filter.mp hx).2⟩
  refine ⟨P, ?_⟩
  let oscStep := fun {u v : ℝ} (R : IntervalPartition u v) x ↦
    upperStep f R x + upperStep (fun y ↦ -f y) R x
  have hpt : ∀ x ∈ Set.Ioc c d, oscStep P x = oscStep Q x := fun x hx ↦ by
    obtain ⟨i, hxi⟩ := P.exists_mem_Ioc hcd hx
    obtain ⟨j, hxj⟩ := Q.exists_mem_Ioc hab ⟨hac.trans_lt hx.1, hx.2.trans hdb⟩
    have hsub1 := Q.Icc_sub_of_disjoint_pts P j i hxj hxi fun p hp ↦
      Q.notMem_Ioo_of_mem_pts j (Finset.mem_filter.mp hp).1
    have hsub2 := P.Icc_sub_of_disjoint_pts Q i j hxi hxj fun p hp hp_ioo ↦
      P.notMem_Ioo_of_mem_pts i
        (Finset.mem_filter.mpr ⟨hp, P.Icc_sub hcd i (Set.Ioo_subset_Icc_self hp_ioo)⟩) hp_ioo
    simp only [oscStep, upperStep_eq_of_mem P i hxi, upperStep_eq_of_mem Q j hxj, darbouxSubSup,
      Set.Subset.antisymm hsub2 hsub1]
  have hosc_eq : ∀ {u v : ℝ} (huv : u ≤ v) (R : IntervalPartition u v),
      darbouxOscillation f R = ∫ x in Set.Ioc u v, oscStep R x := fun huv R ↦ by
    rw [MeasureTheory.integral_add (integrableOn_upperStep f R)
      (integrableOn_upperStep (fun y ↦ -f y) R), setIntegral_upperStep f huv R,
      setIntegral_upperStep (fun y ↦ -f y) huv R, darbouxOscillation,
      darbouxLowerSum_eq_neg_upperSum_neg, sub_neg_eq_add]
  have hnonneg : ∀ x ∈ Set.Ioc a b, 0 ≤ oscStep Q x := fun x hx ↦ by
    obtain ⟨j, hxj⟩ := Q.exists_mem_Ioc hab hx; dsimp only [oscStep]
    rw [upperStep_eq_of_mem Q j hxj, upperStep_eq_of_mem Q j hxj,
      ← sub_neg_eq_add, ← darbouxSubInf_eq_neg_subSup_neg]
    have hmem := Set.left_mem_Icc.mpr (Q.left_lt_right j).le
    exact sub_nonneg.mpr ((darbouxSubInf_le hab hf.bddBelow Q j hmem).trans
      (le_darbouxSubSup hab hf.bddAbove Q j hmem))
  rw [hosc_eq hcd P, MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hpt]
  have hmono := MeasureTheory.setIntegral_mono_set
    (show IntegrableOn (oscStep Q) (Set.Ioc a b) volume from
      (integrableOn_upperStep f Q).add (integrableOn_upperStep (fun y ↦ -f y) Q))
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hnonneg))
    (Eventually.of_forall (Set.Ioc_subset_Ioc hac hdb))
  exact hmono.trans_lt (by rwa [← hosc_eq hab Q])

private theorem exists_upperStep_limit {f : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hB : ∀ x ∈ Set.Icc a b, |f x| ≤ B) {Q : ℕ → IntervalPartition a b} (hQ : Monotone Q) :
    ∃ u : ℝ → ℝ, IntegrableOn u (Set.Ioc a b) volume ∧ (∀ x ∈ Set.Ioc a b, f x ≤ u x) ∧
      Tendsto (fun k ↦ darbouxUpperSum f (Q k)) atTop (𝓝 (∫ x in Set.Ioc a b, u x)) := by
  have hbddA : BddAbove (f '' Set.Icc a b) :=
    ⟨B, by rintro _ ⟨y, hy, rfl⟩; exact (le_abs_self _).trans (hB y hy)⟩
  let u : ℝ → ℝ := fun x ↦ ⨅ k, upperStep f (Q k) x
  have hf_le : ∀ x ∈ Set.Ioc a b, ∀ k, f x ≤ upperStep f (Q k) x := fun x hx k ↦ by
    obtain ⟨i, hxi⟩ := (Q k).exists_mem_Ioc hab hx
    rw [upperStep_eq_of_mem (Q k) i hxi]
    exact le_darbouxSubSup hab hbddA (Q k) i (Set.Ioc_subset_Icc_self hxi)
  have hu_lim : ∀ x ∈ Set.Ioc a b, Tendsto (fun k ↦ upperStep f (Q k) x) atTop (𝓝 (u x)) :=
    fun x hx ↦ tendsto_atTop_ciInf (fun _ _ hmn ↦ upperStep_le_of_le hab hbddA (hQ hmn) hx)
      ⟨f x, by rintro _ ⟨k, rfl⟩; exact hf_le x hx k⟩
  have hu_norm : ∀ k, ∀ x ∈ Set.Ioc a b, ‖upperStep f (Q k) x‖ ≤ B := fun k x hx ↦ by
    obtain ⟨i, hxi⟩ := (Q k).exists_mem_Ioc hab hx
    rw [upperStep_eq_of_mem (Q k) i hxi, Real.norm_eq_abs, abs_le]
    refine ⟨(neg_le_of_abs_le (hB x (Set.Ioc_subset_Icc_self hx))).trans
      (le_darbouxSubSup hab hbddA (Q k) i (Set.Ioc_subset_Icc_self hxi)),
      csSup_le ((Set.nonempty_Icc.mpr ((Q k).left_lt_right i).le).image f) ?_⟩
    rintro _ ⟨y, hy, rfl⟩; exact (le_abs_self _).trans (hB y ((Q k).Icc_sub hab i hy))
  let μ := volume.restrict (Set.Ioc a b)
  have hB_int : Integrable (fun _ : ℝ ↦ B) μ := integrableOn_const measure_Ioc_lt_top.ne
  have hu_meas : ∀ k, AEStronglyMeasurable (upperStep f (Q k)) μ :=
    fun k ↦ (integrableOn_upperStep f (Q k)).aestronglyMeasurable
  have hu_int : Integrable u μ := hB_int.mono'
    (aestronglyMeasurable_of_tendsto_ae atTop hu_meas
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hu_lim)))
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx ↦
      le_of_tendsto (hu_lim x hx).norm (Eventually.of_forall fun k ↦ hu_norm k x hx)))
  have hu_tendsto := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ B)
    hu_meas hB_int
    (fun k ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall (hu_norm k)))
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hu_lim))
  dsimp only [μ] at hu_tendsto
  simp only [setIntegral_upperStep f hab] at hu_tendsto
  exact ⟨u, hu_int, fun x hx ↦ ge_of_tendsto (hu_lim x hx) (Eventually.of_forall (hf_le x hx)),
    hu_tendsto⟩

/-- Every Darboux-integrable function on `[a, b]` (`a ≤ b`) is Lebesgue `IntervalIntegrable`, and
its Darboux integral equals `∫ t in a..b, f t`. -/
theorem DarbouxIntegrable.intervalIntegrable_and_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : DarbouxIntegrable f a b) :
    IntervalIntegrable f volume a b ∧ darbouxIntegral f a b = ∫ t in a..b, f t := by
  rcases eq_or_lt_of_le hab with rfl | _
  · exact ⟨IntervalIntegrable.refl, by simp⟩
  · choose Pseq hPseq using fun k : ℕ ↦ (darbouxUpperIntegral_eq_lower_iff hab hf.bdd).mp
      hf.upper_eq_lower (1 / ((k : ℝ) + 1)) (by positivity)
    let Q : ℕ → IntervalPartition a b :=
      fun k ↦ Nat.rec (Pseq 0) (fun m acc ↦ acc ⊔ Pseq (m + 1)) k
    have hQ_mono : Monotone Q := monotone_nat_of_le_succ fun _ ↦ le_sup_left
    have hQ_osc : ∀ k : ℕ, darbouxOscillation f (Q k) < 1 / ((k : ℝ) + 1) := fun k ↦ by
      cases k with
      | zero => exact hPseq 0
      | succ m =>
        exact (darbouxOscillation_antitone hab hf.bdd le_sup_right).trans_lt (hPseq (m + 1))
    obtain ⟨B, _, hB⟩ := exists_abs_le_of_bdd hf.bdd
    obtain ⟨u, hu_int, hf_le_u, hu_lim⟩ := exists_upperStep_limit hab hB hQ_mono
    obtain ⟨v, hv_int, hnf_le_v, hv_lim⟩ :=
      exists_upperStep_limit (f := fun x ↦ -f x) hab (fun x hx ↦ by simpa using hB x hx) hQ_mono
    let μ := volume.restrict (Set.Ioc a b)
    have hosc_eq : (fun k ↦ darbouxOscillation f (Q k)) =
        fun k ↦ darbouxUpperSum f (Q k) + darbouxUpperSum (fun x ↦ -f x) (Q k) :=
      funext fun k ↦ by simp [darbouxOscillation, darbouxLowerSum_eq_neg_upperSum_neg]
    have hosc_zero : Tendsto (fun k ↦ darbouxOscillation f (Q k)) atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ darbouxOscillation_nonneg hab hf.bdd (Q k))
        (fun k ↦ (hQ_osc k).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have hsum_zero : ∫ x, (u x + v x) ∂μ = 0 := by
      rw [MeasureTheory.integral_add hu_int hv_int]
      exact tendsto_nhds_unique (hosc_eq ▸ hu_lim.add hv_lim) hosc_zero
    have hae_sum : (fun x ↦ u x + v x) =ᵐ[μ] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx ↦ by
          dsimp only [Pi.zero_apply]; linarith [hf_le_u x hx, hnf_le_v x hx]))
        (show Integrable (fun x ↦ u x + v x) μ from hu_int.add hv_int)).mp hsum_zero
    have hae_uf : u =ᵐ[μ] f := by
      filter_upwards [hae_sum,
        (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hf_le_u),
        (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hnf_le_v)] with x h0 h1 h2
      simp only [Pi.zero_apply] at h0; linarith
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hu_int.congr hae_uf), ?_⟩
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_congr_ae hae_uf]
    have hlo_bdd : BddBelow (Set.range (darbouxUpperSum f : IntervalPartition a b → ℝ)) :=
      ⟨darbouxLowerSum f ⊥,
        by rintro _ ⟨P, rfl⟩; exact darbouxLowerSum_le_darbouxUpperSum hab hf.bdd ⊥ P⟩
    have hhi_bdd : BddAbove (Set.range (darbouxLowerSum f : IntervalPartition a b → ℝ)) :=
      ⟨darbouxUpperSum f ⊥,
        by rintro _ ⟨P, rfl⟩; exact darbouxLowerSum_le_darbouxUpperSum hab hf.bdd P ⊥⟩
    have h2 : darbouxIntegral f a b ≤ ∫ x, u x ∂μ :=
      ge_of_tendsto hu_lim (Eventually.of_forall fun k ↦ csInf_le hlo_bdd ⟨Q k, rfl⟩)
    have h1 : -∫ x, v x ∂μ ≤ darbouxIntegral f a b := by
      refine le_of_tendsto hv_lim.neg (Eventually.of_forall fun k ↦ ?_)
      rw [← darbouxLowerSum_eq_neg_upperSum_neg, darbouxIntegral_def, hf.upper_eq_lower]
      exact le_csSup hhi_bdd ⟨Q k, rfl⟩
    have := MeasureTheory.integral_add hu_int hv_int
    linarith

theorem DarbouxIntegrable.intervalIntegrable {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : DarbouxIntegrable f a b) : IntervalIntegrable f volume a b :=
  (hf.intervalIntegrable_and_eq hab).1

theorem DarbouxIntegrable.darbouxIntegral_eq_intervalIntegral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : DarbouxIntegrable f a b) : darbouxIntegral f a b = ∫ t in a..b, f t :=
  (hf.intervalIntegrable_and_eq hab).2

/-! ### Continuity, indefinite Darboux integrals, and the Fundamental Theorem of Calculus -/

/-- Every continuous function on `[a, b]` (`a ≤ b`) is Darboux integrable. -/
theorem ContinuousOn.darbouxIntegrable {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) : DarbouxIntegrable f a b := by
  have hbddB : BddBelow (f '' Set.Icc a b) := (isCompact_Icc.image_of_continuousOn hf).bddBelow
  have hbddA : BddAbove (f '' Set.Icc a b) := (isCompact_Icc.image_of_continuousOn hf).bddAbove
  rcases eq_or_lt_of_le hab with rfl | hab'
  · exact darbouxIntegrable_self f a
  · refine ⟨hbddB, hbddA, (darbouxUpperIntegral_eq_lower_iff hab ⟨hbddB, hbddA⟩).mpr fun ε hε ↦ ?_⟩
    have hba : 0 < b - a := sub_pos.mpr hab'
    let η : ℝ := ε / (2 * (b - a))
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hf) η (div_pos hε (by positivity))
    obtain ⟨P, hP⟩ := exists_partition_mesh_lt hab hδ
    refine ⟨P, ?_⟩
    have hsub_le : ∀ i : Fin P.n, darbouxSubSup f P i - darbouxSubInf f P i ≤ η := fun i ↦ by
      have hne := (Set.nonempty_Icc.mpr (P.left_lt_right i).le).image f
      have hsup_le : ∀ y ∈ Set.Icc (P.left i) (P.right i), darbouxSubSup f P i ≤ f y + η :=
        fun y hy ↦ csSup_le hne (by
          rintro _ ⟨x, hx, rfl⟩
          have hdist : dist x y < δ := by
            rw [Real.dist_eq, abs_lt]; have := (darbouxMesh_lt_iff P hδ).mp hP i
            constructor <;>
              linarith [hx.1, hx.2, hy.1, hy.2, show P.delta i = P.right i - P.left i from rfl]
          have hfxy := huc x (P.Icc_sub hab i hx) y (P.Icc_sub hab i hy) hdist
          rw [Real.dist_eq] at hfxy; linarith [(abs_lt.mp hfxy).2])
      have hle_inf : darbouxSubSup f P i - η ≤ darbouxSubInf f P i :=
        le_csInf hne (by rintro _ ⟨y, hy, rfl⟩; linarith [hsup_le y hy])
      linarith
    calc darbouxOscillation f P
        = ∑ i : Fin P.n, (darbouxSubSup f P i - darbouxSubInf f P i) * P.delta i :=
          darbouxOscillation_eq_sum f P
      _ ≤ ∑ i : Fin P.n, η * P.delta i := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (hsub_le i) (P.delta_pos i).le
      _ = ε / 2 := by rw [← Finset.mul_sum, P.sum_delta hab]; dsimp [η]; field_simp [hba.ne']
      _ < ε := half_lt_self hε

/-- If `f` is Darboux integrable on `[a, b]` (`a ≤ b`), then its indefinite Darboux integral
`x ↦ darbouxIntegral f a x` is continuous on `[a, b]`. -/
theorem continuousOn_indefinite_darbouxIntegral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : DarbouxIntegrable f a b) :
    ContinuousOn (fun x ↦ darbouxIntegral f a x) (Set.Icc a b) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' (hf.intervalIntegrable hab)
    left_mem_uIcc
  rw [uIcc_of_le hab] at hc
  exact hc.congr fun x hx ↦ (hf.mono le_rfl hx.1 hx.2).darbouxIntegral_eq_intervalIntegral hx.1

/-- If `f` is Darboux integrable on `[a, b]` (`a ≤ b`) and continuous within `[a, b]` at
`x₀ ∈ [a, b]`, then `x ↦ darbouxIntegral f a x` has derivative `f x₀` within `[a, b]` at `x₀`. -/
theorem hasDerivWithinAt_indefinite_darbouxIntegral {f : ℝ → ℝ} {a b x₀ : ℝ} (hab : a ≤ b)
    (hf : DarbouxIntegrable f a b) (hx₀ : x₀ ∈ Set.Icc a b)
    (hcont : ContinuousWithinAt f (Set.Icc a b) x₀) :
    HasDerivWithinAt (fun x ↦ darbouxIntegral f a x) (f x₀) (Set.Icc a b) x₀ := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp hcont c hc
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun x hdist hx ↦ ?_⟩
  have hii := hf.intervalIntegrable hab
  have hax₀ : IntervalIntegrable f volume a x₀ := hii.mono_set (by
    rw [uIcc_of_le hx₀.1, uIcc_of_le hab]; exact Set.Icc_subset_Icc_right hx₀.2)
  have hxy : IntervalIntegrable f volume x₀ x :=
    hii.mono_set (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc hx₀ hx)
  have hsub : darbouxIntegral f a x - darbouxIntegral f a x₀ - (x - x₀) • f x₀ =
      ∫ t in x₀..x, (f t - f x₀) := by
    rw [(hf.mono le_rfl hx.1 hx.2).darbouxIntegral_eq_intervalIntegral hx.1,
      (hf.mono le_rfl hx₀.1 hx₀.2).darbouxIntegral_eq_intervalIntegral hx₀.1,
      ← intervalIntegral.integral_add_adjacent_intervals hax₀ hxy,
      add_sub_cancel_left, ← intervalIntegral.integral_const (f x₀),
      ← intervalIntegral.integral_sub hxy intervalIntegrable_const]
  rw [hsub]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_).trans_eq
    (by rw [Real.norm_eq_abs])
  have ht_uicc := Set.uIoc_subset_uIcc ht
  have ht_dist : dist t x₀ < δ := by
    rw [Real.dist_eq] at hdist ⊢
    rcases le_total x₀ x with hle | hle
    · rw [uIcc_of_le hle] at ht_uicc
      exact abs_lt.mpr ⟨by linarith [ht_uicc.1, (abs_lt.mp hdist).1],
        by linarith [ht_uicc.2, (abs_lt.mp hdist).2]⟩
    · rw [uIcc_of_ge hle] at ht_uicc
      exact abs_lt.mpr ⟨by linarith [ht_uicc.1, (abs_lt.mp hdist).1],
        by linarith [ht_uicc.2, (abs_lt.mp hdist).2]⟩
  rw [← dist_eq_norm]; exact (hclose (uIcc_subset_Icc hx₀ hx ht_uicc) ht_dist).le

/-- At an interior continuity point `x₀ ∈ (a, b)`, the indefinite Darboux integral has two-sided
derivative `f x₀`. -/
theorem hasDerivAt_indefinite_darbouxIntegral {f : ℝ → ℝ} {a b x₀ : ℝ} (hab : a ≤ b)
    (hf : DarbouxIntegrable f a b) (hx₀ : x₀ ∈ Set.Ioo a b) (hcont : ContinuousAt f x₀) :
    HasDerivAt (fun x ↦ darbouxIntegral f a x) (f x₀) x₀ :=
  (hasDerivWithinAt_indefinite_darbouxIntegral hab hf (Set.Ioo_subset_Icc_self hx₀)
    hcont.continuousWithinAt).hasDerivAt (Icc_mem_nhds hx₀.1 hx₀.2)

/-- Fundamental Theorem of Calculus for Darboux-integrable derivatives: if `F` has derivative `f`
within `[a, b]` at every point of `[a, b]` and `f` is Darboux integrable on `[a, b]`, then for
all `x ∈ [a, b]`, `f` is Darboux integrable on `[a, x]` and `F x - F a = darbouxIntegral f a x`. -/
theorem darbouxIntegral_eq_sub_of_hasDerivWithinAt {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt F (f t) (Set.Icc a b) t)
    (hf : DarbouxIntegrable f a b) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    DarbouxIntegrable f a x ∧ F x - F a = darbouxIntegral f a x := by
  rcases eq_or_lt_of_le hab with rfl | _
  · obtain rfl : x = a := le_antisymm hx.2 hx.1; simp
  · have hcontF : ContinuousOn F (Set.Icc a b) := fun t ht ↦ (hderiv t ht).continuousWithinAt
    have hfx : DarbouxIntegrable f a x := hf.mono le_rfl hx.1 hx.2
    refine ⟨hfx, ?_⟩
    have hP_bounds : ∀ P : IntervalPartition a x,
        darbouxLowerSum f P ≤ F x - F a ∧ F x - F a ≤ darbouxUpperSum f P := fun P ↦ by
      have htel := P.sum_telescope F
      rw [P.point_last hx.1, P.point_zero hx.1] at htel
      rw [← htel, darbouxLowerSum, darbouxUpperSum]
      have hsub_mvt : ∀ i : Fin P.n, ∃ c ∈ Set.Icc (P.left i) (P.right i),
          F (P.right i) - F (P.left i) = f c * P.delta i := fun i ↦ by
        have hsub_ab : Set.Icc (P.left i) (P.right i) ⊆ Set.Icc a b :=
          (P.Icc_sub hx.1 i).trans (Set.Icc_subset_Icc_right hx.2)
        have hl_ge : a ≤ P.left i := (P.pts_sub_Icc hx.1 (P.point_mem i.castSucc)).1
        have hr_le : P.right i ≤ b := (P.pts_sub_Icc hx.1 (P.point_mem i.succ)).2.trans hx.2
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F f (P.left_lt_right i)
          (hcontF.mono hsub_ab) fun t ht ↦
            (hderiv t (hsub_ab (Set.Ioo_subset_Icc_self ht))).hasDerivAt
              (Icc_mem_nhds (hl_ge.trans_lt ht.1) (ht.2.trans_le hr_le))
        exact ⟨c, Set.Ioo_subset_Icc_self hc, ((eq_div_iff (P.delta_pos i).ne').mp hslope).symm⟩
      choose c hc hfc using hsub_mvt; simp_rw [hfc]
      exact ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (darbouxSubInf_le hx.1 hfx.bddBelow P i (hc i)) (P.delta_pos i).le,
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (le_darbouxSubSup hx.1 hfx.bddAbove P i (hc i)) (P.delta_pos i).le⟩
    have hlo : darbouxLowerIntegral f a x ≤ F x - F a :=
      csSup_le (Set.range_nonempty _) fun _ ⟨P, hP⟩ ↦ hP ▸ (hP_bounds P).1
    have hhi : F x - F a ≤ darbouxUpperIntegral f a x :=
      le_csInf (Set.range_nonempty _) fun _ ⟨P, hP⟩ ↦ hP ▸ (hP_bounds P).2
    linarith [hfx.upper_eq_lower, darbouxIntegral_def f a x]

/-! ### Darboux's telescoping series, Arzelà's theorem, and Lebesgue's theorems -/

/-- The `n`-th term (`0`-indexed, corresponding to `m = n + 1 ≥ 1`) of Darboux's telescoping
series `-2(n+1)² x exp(-(n+1)² x²) + 2(n+2)² x exp(-(n+2)² x²)`. -/
def darbouxSeriesTerm (n : ℕ) (x : ℝ) : ℝ :=
  -2 * ((n + 1 : ℝ) ^ 2) * x * Real.exp (-((n + 1 : ℝ) ^ 2) * x ^ 2) +
    2 * ((n + 2 : ℝ) ^ 2) * x * Real.exp (-((n + 2 : ℝ) ^ 2) * x ^ 2)

theorem darbouxSeriesTerm_def (n : ℕ) (x : ℝ) :
    darbouxSeriesTerm n x =
      -2 * ((n + 1 : ℝ) ^ 2) * x * Real.exp (-((n + 1 : ℝ) ^ 2) * x ^ 2) +
        2 * ((n + 2 : ℝ) ^ 2) * x * Real.exp (-((n + 2 : ℝ) ^ 2) * x ^ 2) := by rfl

private theorem hasSum_darbouxSeriesTerm_pos {x : ℝ} (hx : 0 < x) :
    HasSum (fun n ↦ darbouxSeriesTerm n x) (-2 * x * Real.exp (-x ^ 2)) := by
  let g : ℕ → ℝ := fun k ↦ 2 * ((k + 1 : ℝ) ^ 2) * x * Real.exp (-((k + 1 : ℝ) ^ 2) * x ^ 2)
  have hterm : ∀ n, darbouxSeriesTerm n x = g (n + 1) - g n := fun n ↦ by
    simp only [darbouxSeriesTerm, g, Nat.cast_add, Nat.cast_one]; ring
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / x)
  have hanti : ∀ m : ℕ, 0 ≤ -darbouxSeriesTerm (m + K) x := fun m ↦ by
    rw [hterm, neg_sub, sub_nonneg]
    let u : ℝ := ((m + K + 1 : ℕ) : ℝ) ^ 2 * x ^ 2
    let v : ℝ := ((m + K + 2 : ℕ) : ℝ) ^ 2 * x ^ 2
    have h1x : 1 < ((m + K + 1 : ℕ) : ℝ) * x := by
      have hkm : K ≤ m + K + 1 := by omega
      exact (div_lt_iff₀ hx).mp (hK.trans_le (Nat.cast_le.mpr hkm))
    have hu1 : 1 ≤ u := by dsimp [u]; nlinarith
    have huv : u ≤ v := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ _) 2) (sq_nonneg x)
    have hexp : v * Real.exp (-v) ≤ u * Real.exp (-u) := by
      have h1 : v ≤ u * ((v - u) + 1) := by nlinarith
      have h2 : u * ((v - u) + 1) ≤ u * Real.exp (v - u) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v - u)) (by linarith)
      calc v * Real.exp (-v) ≤ u * Real.exp (v - u) * Real.exp (-v) :=
            mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
        _ = u * Real.exp (-u) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    have hgu : g (m + K) = (2 / x) * (u * Real.exp (-u)) := by
      dsimp [g, u]; push_cast; field_simp [hx.ne']
    have hgv : g (m + K + 1) = (2 / x) * (v * Real.exp (-v)) := by
      dsimp [g, v]; push_cast; field_simp [hx.ne']; ring_nf
    rw [hgu, hgv]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hg0 : Tendsto g atTop (𝓝 0) := by
    have h_tend : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * x ^ 2) atTop atTop :=
      tendsto_atTop_mono
        (fun k ↦ mul_le_mul_of_nonneg_right
          (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith) (sq_nonneg x))
        (Filter.Tendsto.atTop_mul_const (sq_pos_of_pos hx) tendsto_natCast_atTop_atTop)
    have h_ue := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h_tend
    have heq : g = fun k : ℕ ↦ (2 / x) * ((((k + 1 : ℝ) ^ 2 * x ^ 2) ^ 1) *
        Real.exp (-((k + 1 : ℝ) ^ 2 * x ^ 2))) := by
      ext k; dsimp [g]; field_simp [hx.ne']
    rw [heq]; simpa using h_ue.const_mul (2 / x)
  have htail_neg : HasSum (fun m ↦ -darbouxSeriesTerm (m + K) x) (g K) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hanti]
    have hpart : ∀ M : ℕ, ∑ m ∈ Finset.range M, -darbouxSeriesTerm (m + K) x =
        g K - g (M + K) := fun M ↦ by
      induction M with
      | zero => simp
      | succ M ih => rw [Finset.sum_range_succ, ih, hterm (M + K)]; ring
    simp_rw [hpart]
    simpa using (tendsto_const_nhds (x := g K)).sub (hg0.comp (tendsto_add_atTop_nat K))
  have htail : HasSum (fun m ↦ darbouxSeriesTerm (m + K) x) (-g K) := by
    simpa using htail_neg.neg
  have hfull := (hasSum_nat_add_iff (f := fun n ↦ darbouxSeriesTerm n x) K).mp htail
  have hpref : ∑ n ∈ Finset.range K, darbouxSeriesTerm n x = g K - 2 * x * Real.exp (-x ^ 2) := by
    simp_rw [hterm]; rw [Finset.sum_range_sub]; simp [g]
  rw [hpref] at hfull; convert hfull using 1; ring

/-- Pointwise convergence of Darboux's series to `-2 x exp(-x²)` for every `x : ℝ`. -/
theorem hasSum_darbouxSeriesTerm (x : ℝ) :
    HasSum (fun n ↦ darbouxSeriesTerm n x) (-2 * x * Real.exp (-x ^ 2)) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hneg := (hasSum_darbouxSeriesTerm_pos (neg_pos.mpr hx)).neg
    have hfn : (fun n ↦ -darbouxSeriesTerm n (-x)) = fun n ↦ darbouxSeriesTerm n x := by
      ext n; simp only [darbouxSeriesTerm]; ring
    rw [hfn] at hneg; convert hneg using 1; ring
  · simp [darbouxSeriesTerm]
  · exact hasSum_darbouxSeriesTerm_pos hx

private theorem integral_neg_two_mul_exp (c : ℝ) :
    ∫ x in (0 : ℝ)..1, (-2 * c * x * Real.exp (-c * x ^ 2)) = Real.exp (-c) - 1 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.exp (-c * t ^ 2)) (-2 * c * x * Real.exp (-c * x ^ 2)) x := by
    intro x _
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      convert (hasDerivAt_id' x).mul (hasDerivAt_id' x) using 1
      · ext t; simp [sq]
      · ring
    have hpoly : HasDerivAt (fun t : ℝ ↦ -c * t ^ 2) (-2 * c * x) x := by
      convert hsq.const_mul (-c) using 1; ring
    convert hpoly.exp using 1; ring
  have hcont : Continuous fun x : ℝ ↦ -2 * c * x * Real.exp (-c * x ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)]; simp

/-- The integral of the pointwise sum `-2 x exp(-x²)` over `[0, 1]` equals `exp(-1) - 1`. -/
theorem integral_darbouxSeriesLimit :
    ∫ x in (0 : ℝ)..1, (-2 * x * Real.exp (-x ^ 2)) = Real.exp (-1) - 1 := by
  simpa using integral_neg_two_mul_exp 1

/-- The series of termwise integrals of `darbouxSeriesTerm` over `[0, 1]` sums to `exp(-1)`. -/
theorem hasSum_integral_darbouxSeriesTerm :
    HasSum (fun n ↦ ∫ x in (0 : ℝ)..1, darbouxSeriesTerm n x) (Real.exp (-1)) := by
  have hterm : ∀ n : ℕ, (∫ x in (0 : ℝ)..1, darbouxSeriesTerm n x) =
      Real.exp (-((n + 1 : ℝ) ^ 2)) - Real.exp (-((n + 2 : ℝ) ^ 2)) := fun n ↦ by
    have hc1 : Continuous fun x : ℝ ↦
        -2 * ((n + 1 : ℝ) ^ 2) * x * Real.exp (-((n + 1 : ℝ) ^ 2) * x ^ 2) := by fun_prop
    have hc2 : Continuous fun x : ℝ ↦
        -2 * ((n + 2 : ℝ) ^ 2) * x * Real.exp (-((n + 2 : ℝ) ^ 2) * x ^ 2) := by fun_prop
    have heq : (fun x ↦ darbouxSeriesTerm n x) = fun x ↦
        (-2 * ((n + 1 : ℝ) ^ 2) * x * Real.exp (-((n + 1 : ℝ) ^ 2) * x ^ 2)) -
        (-2 * ((n + 2 : ℝ) ^ 2) * x * Real.exp (-((n + 2 : ℝ) ^ 2) * x ^ 2)) := by
      ext x; simp only [darbouxSeriesTerm]; ring
    rw [heq, intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1)
      (hc2.intervalIntegrable 0 1), integral_neg_two_mul_exp, integral_neg_two_mul_exp]; ring
  simp_rw [hterm]
  rw [hasSum_iff_tendsto_nat_of_nonneg fun _ ↦ sub_nonneg.mpr <| Real.exp_le_exp.mpr <|
    neg_le_neg (pow_le_pow_left₀ (by positivity) (by linarith) 2)]
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N,
      (Real.exp (-((n + 1 : ℝ) ^ 2)) - Real.exp (-((n + 2 : ℝ) ^ 2))) =
      Real.exp (-1) - Real.exp (-((N + 1 : ℝ) ^ 2)) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  simp_rw [hpart]
  have hbot : Tendsto (fun N : ℕ ↦ -(((N : ℝ) + 1) ^ 2)) atTop atBot :=
    tendsto_atBot_mono (fun N ↦ by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; dsimp only [Function.comp_apply]; nlinarith)
      (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  simpa using (tendsto_const_nhds (x := Real.exp (-1))).sub (Real.tendsto_exp_atBot.comp hbot)

/-- Failure of interchanging integral and infinite sum for Darboux's telescoping series on
`[0, 1]`: `∫₀¹ (∑' n, u_n(x)) dx = exp(-1) - 1 ≠ exp(-1) = ∑' n, ∫₀¹ u_n(x) dx`. -/
theorem integral_darbouxSeriesLimit_ne_tsum_integral :
    (∫ x in (0 : ℝ)..1, (-2 * x * Real.exp (-x ^ 2))) ≠
      ∑' n, ∫ x in (0 : ℝ)..1, darbouxSeriesTerm n x := by
  rw [integral_darbouxSeriesLimit, hasSum_integral_darbouxSeriesTerm.tsum_eq]; linarith

/-- Arzelà's uniform-convergence theorem for Darboux integrals: if a sequence of Darboux-integrable
functions `F n` converges uniformly to `f` on `[a, b]` (`a ≤ b`), then `f` is Darboux integrable
and `darbouxIntegral (F n) a b → darbouxIntegral f a b`. -/
theorem tendsto_darbouxIntegral_of_tendstoUniformlyOn {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hF : ∀ n, DarbouxIntegrable (F n) a b)
    (hunif : TendstoUniformlyOn F f atTop (Set.Icc a b)) :
    DarbouxIntegrable f a b ∧
      Tendsto (fun n ↦ darbouxIntegral (F n) a b) atTop (𝓝 (darbouxIntegral f a b)) := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · exact ⟨darbouxIntegrable_self f a, by simp⟩
  · have hba : 0 < b - a := sub_pos.mpr hab'
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif 1 one_pos)
    obtain ⟨B₀, _, hB₀⟩ := exists_abs_le_of_bdd (hF N₀).bdd
    have hbdd : BddBelow (f '' Set.Icc a b) ∧ BddAbove (f '' Set.Icc a b) :=
      ⟨⟨-(B₀ + 1), by
        rintro _ ⟨x, hx, rfl⟩; have h1 := hN₀ N₀ le_rfl x hx; rw [Real.dist_eq] at h1
        linarith [(abs_lt.mp h1).1, (abs_le.mp (hB₀ x hx)).1]⟩,
      ⟨B₀ + 1, by
        rintro _ ⟨x, hx, rfl⟩; have h1 := hN₀ N₀ le_rfl x hx; rw [Real.dist_eq] at h1
        linarith [(abs_lt.mp h1).2, (abs_le.mp (hB₀ x hx)).2]⟩⟩
    have hf_int : DarbouxIntegrable f a b := by
      refine ⟨hbdd.1, hbdd.2, (darbouxUpperIntegral_eq_lower_iff hab hbdd).mpr fun ε hε ↦ ?_⟩
      let η : ℝ := ε / (4 * (b - a))
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hunif η (div_pos hε (by positivity)))
      obtain ⟨P, hP⟩ := (darbouxUpperIntegral_eq_lower_iff hab (hF N).bdd).mp
        (hF N).upper_eq_lower (ε / 2) (half_pos hε)
      refine ⟨P, ?_⟩
      have hsup : ∀ i : Fin P.n, darbouxSubSup f P i ≤ darbouxSubSup (F N) P i + η := fun i ↦
        csSup_le ((Set.nonempty_Icc.mpr (P.left_lt_right i).le).image f) (by
          rintro _ ⟨x, hx, rfl⟩; have hd := hN N le_rfl x (P.Icc_sub hab i hx)
          rw [Real.dist_eq] at hd
          linarith [(abs_lt.mp hd).2, le_darbouxSubSup hab (hF N).bddAbove P i hx])
      have hinf : ∀ i : Fin P.n, darbouxSubInf (F N) P i - η ≤ darbouxSubInf f P i := fun i ↦
        le_csInf ((Set.nonempty_Icc.mpr (P.left_lt_right i).le).image f) (by
          rintro _ ⟨x, hx, rfl⟩; have hd := hN N le_rfl x (P.Icc_sub hab i hx)
          rw [Real.dist_eq] at hd
          linarith [(abs_lt.mp hd).1, darbouxSubInf_le hab (hF N).bddBelow P i hx])
      calc darbouxOscillation f P
          ≤ ∑ i : Fin P.n,
            (darbouxSubSup (F N) P i - darbouxSubInf (F N) P i + 2 * η) * P.delta i := by
            rw [darbouxOscillation_eq_sum]
            exact Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (by linarith [hsup i, hinf i]) (P.delta_pos i).le
        _ = darbouxOscillation (F N) P + ε / 2 := by
            simp only [add_mul, Finset.sum_add_distrib, ← darbouxOscillation_eq_sum,
              ← Finset.mul_sum, P.sum_delta hab]
            dsimp [η]; field_simp [hba.ne']; ring
        _ < ε := by linarith
    refine ⟨hf_int, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    let η : ℝ := ε / (2 * (b - a))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif η (div_pos hε (by positivity)))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, (hF n).darbouxIntegral_eq_intervalIntegral hab,
      hf_int.darbouxIntegral_eq_intervalIntegral hab,
      ← intervalIntegral.integral_sub ((hF n).intervalIntegrable hab)
        (hf_int.intervalIntegrable hab), ← Real.norm_eq_abs]
    calc ‖∫ t in a..b, (F n t - f t)‖
        ≤ η * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
          rw [uIoc_of_le hab] at ht
          have hd := hN n hn t (Set.Ioc_subset_Icc_self ht)
          rw [Real.dist_eq] at hd; rw [Real.norm_eq_abs, abs_sub_comm]; exact hd.le
      _ = ε / 2 := by rw [abs_of_pos hba]; dsimp [η]; field_simp [hba.ne']
      _ < ε := half_lt_self hε

/-- Lebesgue's Fundamental Theorem of Calculus for bounded derivatives: if `f` has derivative `f'`
within `[a, b]` at every point of `[a, b]` (`a ≤ b`) and `f'` is bounded on `[a, b]`, then `f'` is
Lebesgue integrable on `[a, b]` and `∫ x in a..b, f' x = f b - f a`. -/
theorem lebesgue_ftc_of_bounded_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
    (hbdd : ∃ C : ℝ, ∀ x ∈ Set.Icc a b, |f' x| ≤ C) :
    IntegrableOn f' (Set.Icc a b) volume ∧ ∫ x in a..b, f' x = f b - f a := by
  rcases eq_or_lt_of_le hab with rfl | _
  · refine ⟨?_, by simp⟩
    rw [Set.Icc_self, IntegrableOn, Measure.restrict_eq_zero.mpr Real.volume_singleton]
    exact integrable_zero_measure
  · obtain ⟨C, hC⟩ := hbdd
    let M : ℝ := max C 0
    have hcont : ContinuousOn f (Set.Icc a b) := fun x hx ↦ (hderiv x hx).continuousWithinAt
    have hd_ioo : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x := fun x hx ↦
      (hderiv x (Set.Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have hMx_cont : ContinuousOn (fun x : ℝ ↦ M * x) (Set.Icc a b) := by fun_prop
    have hg'_icc : IntegrableOn (fun x ↦ f' x + M) (Set.Icc a b) volume :=
      (intervalIntegral.integrableOn_deriv_of_nonneg
        (hcont.add hMx_cont)
        (fun x hx ↦ (hd_ioo x hx).add (by simpa using (hasDerivAt_id' x).const_mul M))
        (fun x hx ↦ by
          have := (abs_le.mp (hC x (Set.Ioo_subset_Icc_self hx))).1
          linarith [le_max_left C 0])).congr_set_ae Ioc_ae_eq_Icc.symm
    have hM_icc : IntegrableOn (fun _ : ℝ ↦ M) (Set.Icc a b) volume :=
      integrableOn_const measure_Icc_lt_top.ne
    have hf'_icc : IntegrableOn f' (Set.Icc a b) volume :=
      (hg'_icc.sub hM_icc).congr_fun_ae (Eventually.of_forall fun _ ↦ by simp)
    exact ⟨hf'_icc, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hd_ioo
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hf'_icc)⟩

/-- Lebesgue's Bounded Convergence Theorem on `[a, b]` (`a ≤ b`): if measurable functions `u n` on
`[a, b]` are uniformly bounded by `M` and converge pointwise to `g` on `[a, b]`, then `g` is
Lebesgue integrable on `[a, b]` and `∫ x in a..b, u n x → ∫ x in a..b, g x`. -/
theorem lebesgue_bounded_convergence_Icc {u : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmeas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict (Set.Icc a b)))
    (hbdd : ∃ M : ℝ, ∀ n, ∀ x ∈ Set.Icc a b, |u n x| ≤ M)
    (hlim : ∀ x ∈ Set.Icc a b, Tendsto (fun n ↦ u n x) atTop (𝓝 (g x))) :
    IntegrableOn g (Set.Icc a b) volume ∧
      Tendsto (fun n ↦ ∫ x in a..b, u n x) atTop (𝓝 (∫ x in a..b, g x)) := by
  obtain ⟨M, hM⟩ := hbdd
  let μ := volume.restrict (Set.Icc a b)
  have hM_int : Integrable (fun _ : ℝ ↦ M) μ := integrableOn_const measure_Icc_lt_top.ne
  have hae_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (g x)) :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hlim)
  have hae_bdd : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ M := fun n ↦
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact hM n x hx)
  have hg_int : IntegrableOn g (Set.Icc a b) volume :=
    hM_int.mono' (aestronglyMeasurable_of_tendsto_ae atTop hmeas hae_lim)
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun x hx ↦
        le_of_tendsto (hlim x hx).norm (Eventually.of_forall fun n ↦ by
          rw [Real.norm_eq_abs]; exact hM n x hx)))
  have htendsto := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    hmeas hM_int hae_bdd hae_lim
  have heq_ii : ∀ h : ℝ → ℝ, ∫ x in a..b, h x = ∫ x, h x ∂μ := fun h ↦ by
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  simp_rw [heq_ii]; exact ⟨hg_int, htendsto⟩

end Papers.arxiv_2211_14964
