module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Ghosh, Soumen Mondal, "Integration
   of Bicomplex Valued Function along Hyperbolic Curve", arXiv:2207.08354,
   https://arxiv.org/abs/2207.08354v1, DOI: https://doi.org/10.11568/kjm.2023.31.3.323. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import Mathlib.Data.Finset.Sort
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Real Interval Partitions and Polygonal Total Variation

This module defines strictly increasing finite partitions of closed real intervals `[a, b]` and
develops the polygonal variation `v(γ; P) = ∑ k, ‖γ(t_{k+1}) - γ(t_k)‖` for curves `γ : ℝ → ℂ`,
following John B. Conway, *Functions of One Complex Variable I* (2nd ed., 1978, Chapter IV, §1,
Proposition 1.3). These results provide the real-interval partition refinement and variation
machinery used for bicomplex functions of hyperbolic bounded variation in Chinmay Ghosh and Soumen
Mondal, *Integration of Bicomplex Valued Function along Hyperbolic Curve* (`arXiv:2207.08354v1`).

## Main declarations

* `Papers.arxiv_2207_08354.RealPartition`: strictly increasing finite partitions of `[a, b]`
  equipped with `support`, `ofFinset`, `mesh`, `uniform`, `union`, and `refineToLength`.
* `Papers.arxiv_2207_08354.realPartVar`: polygonal variation of `γ : ℝ → ℂ` over a partition,
  with monotonicity under refinement, equivalence of bounded range with `BoundedVariationOn`,
  identification of the supremum with `(eVariationOn γ (Set.Icc a b)).toReal`, and evaluation as
  `∫ t in a..b, ‖deriv γ t‖` for piecewise-`C¹` curves.

## Source correspondence

* Conway (1978), Chapter IV, §1, Proposition 1.3 (cited in `arXiv:2207.08354v1`, §3):
  `isPiecewiseC1On_boundedVariationOn`,
  `isPiecewiseC1On_toReal_eVariationOn_eq_integral_norm_deriv`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_08354

open Filter MeasureTheory Set Topology
open scoped ENNReal ContDiff

/-! ### 1. Partitions of real intervals -/

/-- A strictly increasing finite partition `a = t₀ < t₁ < ⋯ < tₙ = b` of `[a, b]` with `1 ≤ n`. -/
structure RealPartition (a b : ℝ) where
  /-- Number of subintervals. -/
  n : ℕ
  /-- At least one subinterval. -/
  hn : 1 ≤ n
  /-- Ordered tuple of `n + 1` partition points. -/
  pts : Fin (n + 1) → ℝ
  /-- Initial point equals `a`. -/
  pts_zero : pts 0 = a
  /-- Terminal point equals `b`. -/
  pts_last : pts (Fin.last n) = b
  /-- Partition points are strictly increasing. -/
  strictMono : StrictMono pts

namespace RealPartition

variable {a b : ℝ}

/-- The existence of a partition of `[a, b]` implies `a < b`. -/
theorem lt (P : RealPartition a b) : a < b := by
  have h0 : (0 : Fin (P.n + 1)) < Fin.last P.n :=
    Fin.pos_iff_ne_zero.mpr (Fin.ne_of_val_ne (by have := P.hn; simp [Fin.last]; omega))
  linarith [P.pts_zero, P.pts_last, P.strictMono h0]

/-- Every partition point lies in `[a, b]`. -/
theorem pts_mem_Icc (P : RealPartition a b) (i : Fin (P.n + 1)) : P.pts i ∈ Set.Icc a b :=
  ⟨by linarith [P.pts_zero, P.strictMono.monotone (Fin.zero_le i)],
   by linarith [P.pts_last, P.strictMono.monotone (Fin.le_last i)]⟩

/-- Adjacent points in a partition satisfy `P.pts k.castSucc < P.pts k.succ`. -/
theorem pts_castSucc_lt_succ (P : RealPartition a b) (k : Fin P.n) :
    P.pts k.castSucc < P.pts k.succ := P.strictMono Fin.castSucc_lt_succ

/-- Adjacent points in a partition satisfy `0 < P.pts k.succ - P.pts k.castSucc`. -/
theorem sub_pts_pos (P : RealPartition a b) (k : Fin P.n) :
    0 < P.pts k.succ - P.pts k.castSucc := sub_pos.mpr (P.pts_castSucc_lt_succ k)

/-- The finite set of partition points `{t₀, t₁, …, tₙ}` of `P`. -/
def support (P : RealPartition a b) : Finset ℝ := Finset.univ.image P.pts

/-- Membership in `P.support` is equivalent to being one of `P.pts i`. -/
@[simp, grind =]
theorem mem_support_iff (P : RealPartition a b) {x : ℝ} :
    x ∈ P.support ↔ ∃ i : Fin (P.n + 1), P.pts i = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rw [support, Finset.mem_image] at hx
    rcases hx with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    exact Finset.mem_image_of_mem P.pts (Finset.mem_univ i)

/-- Every indexed point `P.pts i` belongs to `P.support`. -/
theorem pts_mem_support (P : RealPartition a b) (i : Fin (P.n + 1)) : P.pts i ∈ P.support :=
  Finset.mem_image_of_mem P.pts (Finset.mem_univ i)

/-- The left endpoint `a` belongs to `P.support`. -/
theorem fst_mem_support (P : RealPartition a b) : a ∈ P.support :=
  P.mem_support_iff.mpr ⟨0, P.pts_zero⟩

/-- The right endpoint `b` belongs to `P.support`. -/
theorem snd_mem_support (P : RealPartition a b) : b ∈ P.support :=
  P.mem_support_iff.mpr ⟨Fin.last P.n, P.pts_last⟩

/-- The support of a partition of `[a, b]` is contained in `Set.Icc a b`. -/
theorem coe_support_subset_Icc (P : RealPartition a b) :
    (P.support : Set ℝ) ⊆ Set.Icc a b := by
  intro x hx
  rcases P.mem_support_iff.mp (Finset.mem_coe.mp hx) with ⟨i, rfl⟩
  exact P.pts_mem_Icc i

/-- The support of a partition with `n` subintervals has cardinality `n + 1`. -/
@[simp]
theorem card_support (P : RealPartition a b) : P.support.card = P.n + 1 := by
  rw [support, Finset.card_image_of_injective _ P.strictMono.injective, Finset.card_fin]

/-- The point function `P.pts` agrees with the order embedding of `P.support`. -/
theorem pts_eq_orderEmbOfFin (P : RealPartition a b) :
    P.pts = ⇑(P.support.orderEmbOfFin P.card_support) :=
  Finset.orderEmbOfFin_unique P.card_support P.pts_mem_support P.strictMono

/-- Two partitions of `[a, b]` with the same finite support are equal. -/
theorem ext_support {P Q : RealPartition a b} (h : P.support = Q.support) : P = Q := by
  have hn : P.n = Q.n := by
    have hc : P.support.card = Q.support.card := congrArg Finset.card h
    rw [P.card_support, Q.card_support] at hc
    exact Nat.succ.inj hc
  have hpts : ∀ i : Fin (P.n + 1), P.pts i = Q.pts (i.cast (by omega)) := fun i ↦ by
    rw [P.pts_eq_orderEmbOfFin, Q.pts_eq_orderEmbOfFin]
    simp_rw [h]
    rfl
  cases P; cases Q; dsimp at hn; subst hn; congr; exact funext hpts

/-- Construct a `RealPartition a b` from any finite set `S ⊆ [a, b]` containing `a < b`. -/
def ofFinset (S : Finset ℝ) (hab : a < b) (ha : a ∈ S) (hb : b ∈ S)
    (hsub : (S : Set ℝ) ⊆ Set.Icc a b) : RealPartition a b :=
  have hcard2 : 2 ≤ S.card := Finset.card_pair hab.ne ▸ Finset.card_le_card fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'; exacts [ha, Finset.mem_singleton.mp hx' ▸ hb]
  have hcard_eq : S.card = (S.card - 1) + 1 := by omega
  { n := S.card - 1, hn := by omega, pts := ⇑(S.orderEmbOfFin hcard_eq)
    pts_zero := by
      change S.orderEmbOfFin hcard_eq ⟨0, by omega⟩ = a
      rw [Finset.orderEmbOfFin_zero hcard_eq (by omega)]
      exact le_antisymm (Finset.min'_le S a ha) (hsub (Finset.min'_mem S ⟨a, ha⟩)).1
    pts_last := by
      change S.orderEmbOfFin hcard_eq ⟨(S.card - 1 + 1) - 1, by omega⟩ = b
      rw [Finset.orderEmbOfFin_last hcard_eq (by omega)]
      exact le_antisymm (hsub (Finset.max'_mem S ⟨b, hb⟩)).2 (Finset.le_max' S b hb)
    strictMono := (S.orderEmbOfFin hcard_eq).strictMono }

/-- The support of `RealPartition.ofFinset S ...` is `S`. -/
@[simp]
theorem support_ofFinset (S : Finset ℝ) (hab : a < b) (ha : a ∈ S) (hb : b ∈ S)
    (hsub : (S : Set ℝ) ⊆ Set.Icc a b) : (ofFinset S hab ha hb hsub).support = S :=
  Finset.image_orderEmbOfFin_univ S _

/-- Common refinement of two partitions `P` and `Q` of `[a, b]`. -/
def union (P Q : RealPartition a b) : RealPartition a b := by
  classical
  exact ofFinset (P.support ∪ Q.support) P.lt (Finset.mem_union_left _ P.fst_mem_support)
    (Finset.mem_union_left _ P.snd_mem_support)
    (Finset.coe_union P.support Q.support ▸
      Set.union_subset P.coe_support_subset_Icc Q.coe_support_subset_Icc)

/-- `P.support` is contained in `(P.union Q).support`. -/
theorem subset_support_union_left (P Q : RealPartition a b) : P.support ⊆ (P.union Q).support := by
  classical
  unfold union
  rw [support_ofFinset]
  exact Finset.subset_union_left

/-- `Q.support` is contained in `(P.union Q).support`. -/
theorem subset_support_union_right (P Q : RealPartition a b) : Q.support ⊆ (P.union Q).support := by
  classical
  unfold union
  rw [support_ofFinset]
  exact Finset.subset_union_right

/-- The mesh `‖P‖ = max_{0 ≤ k < n} (t_{k+1} - t_k)` of a partition `P`. -/
@[expose] def mesh (P : RealPartition a b) : ℝ :=
  Finset.univ.sup' ⟨⟨0, P.hn⟩, Finset.mem_univ _⟩ fun k : Fin P.n ↦ P.pts k.succ - P.pts k.castSucc

/-- Unfolding formula for `RealPartition.mesh`. -/
theorem mesh_def (P : RealPartition a b) :
    P.mesh = Finset.univ.sup' ⟨⟨0, P.hn⟩, Finset.mem_univ _⟩
      (fun k : Fin P.n ↦ P.pts k.succ - P.pts k.castSucc) := rfl

/-- Every subinterval length `P.pts k.succ - P.pts k.castSucc` is at most `P.mesh`. -/
theorem sub_pts_le_mesh (P : RealPartition a b) (k : Fin P.n) :
    P.pts k.succ - P.pts k.castSucc ≤ P.mesh :=
  Finset.le_sup' (fun j : Fin P.n ↦ P.pts j.succ - P.pts j.castSucc) (Finset.mem_univ k)

/-- The mesh of any partition is strictly positive. -/
theorem mesh_pos (P : RealPartition a b) : 0 < P.mesh :=
  lt_of_lt_of_le (P.sub_pts_pos ⟨0, P.hn⟩) (P.sub_pts_le_mesh ⟨0, P.hn⟩)

/-- Characterization of `P.mesh < δ`: every subinterval has length `< δ`. -/
theorem mesh_lt_iff (P : RealPartition a b) {δ : ℝ} :
    P.mesh < δ ↔ ∀ k : Fin P.n, P.pts k.succ - P.pts k.castSucc < δ :=
  ⟨fun h k ↦ lt_of_le_of_lt (P.sub_pts_le_mesh k) h,
   fun h ↦ (Finset.sup'_lt_iff _).mpr fun k _ ↦ h k⟩

/-- Characterization of `P.mesh ≤ δ`: every subinterval has length `≤ δ`. -/
theorem mesh_le_iff (P : RealPartition a b) {δ : ℝ} :
    P.mesh ≤ δ ↔ ∀ k : Fin P.n, P.pts k.succ - P.pts k.castSucc ≤ δ :=
  ⟨fun h k ↦ le_trans (P.sub_pts_le_mesh k) h, fun h ↦ Finset.sup'_le _ _ fun k _ ↦ h k⟩

/-- Index embedding of `P` into a refinement `Q` (`P.support ⊆ Q.support`). -/
def embedIdx {P Q : RealPartition a b} (h : P.support ⊆ Q.support)
    (i : Fin (P.n + 1)) : Fin (Q.n + 1) :=
  (Q.mem_support_iff.mp (h (P.pts_mem_support i))).choose

/-- Point compatibility of `embedIdx`. -/
theorem pts_embedIdx {P Q : RealPartition a b} (h : P.support ⊆ Q.support)
    (i : Fin (P.n + 1)) : Q.pts (embedIdx h i) = P.pts i :=
  (Q.mem_support_iff.mp (h (P.pts_mem_support i))).choose_spec

/-- Strict monotonicity of `embedIdx`. -/
theorem strictMono_embedIdx {P Q : RealPartition a b} (h : P.support ⊆ Q.support) :
    StrictMono (embedIdx h) := fun _ _ hij ↦
  Q.strictMono.lt_iff_lt.mp (by rw [pts_embedIdx, pts_embedIdx]; exact P.strictMono hij)

/-- `embedIdx` maps `0` to `0`. -/
theorem embedIdx_zero {P Q : RealPartition a b} (h : P.support ⊆ Q.support) :
    embedIdx h 0 = 0 := Q.strictMono.injective (by rw [pts_embedIdx, P.pts_zero, Q.pts_zero])

/-- `embedIdx` maps `Fin.last P.n` to `Fin.last Q.n`. -/
theorem embedIdx_last {P Q : RealPartition a b} (h : P.support ⊆ Q.support) :
    embedIdx h (Fin.last P.n) = Fin.last Q.n :=
  Q.strictMono.injective (by rw [pts_embedIdx, P.pts_last, Q.pts_last])

/-- Telescoping differences along a partition: `∑ k, (g(t_{k+1}) - g(t_k)) = g(b) - g(a)`. -/
theorem sum_sub_pts {G : Type*} [AddCommGroup G] (P : RealPartition a b) (g : ℝ → G) :
    ∑ k : Fin P.n, (g (P.pts k.succ) - g (P.pts k.castSucc)) = g b - g a := by
  let u : ℕ → G := fun m ↦ if hm : m < P.n + 1 then g (P.pts ⟨m, hm⟩) else 0
  have hu : ∀ i : Fin (P.n + 1), u i.1 = g (P.pts i) := fun i ↦ by
    simp only [u, i.2, ↓reduceDIte]
  have heq : ∑ k : Fin P.n, (g (P.pts k.succ) - g (P.pts k.castSucc)) =
      ∑ m ∈ Finset.range P.n, (u (m + 1) - u m) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hu k.succ, ← hu k.castSucc]; rfl
  have hlast : u P.n = g b := (hu (Fin.last P.n)).trans (congrArg g P.pts_last)
  have hzero : u 0 = g a := (hu 0).trans (congrArg g P.pts_zero)
  rw [heq, Finset.sum_range_sub u P.n, hlast, hzero]

/-- Splitting a sum over a refinement `Q` into blocks indexed by `P`. -/
theorem sum_fin_split_of_subset {M : Type*} [AddCommMonoid M]
    {P Q : RealPartition a b} (h : P.support ⊆ Q.support) (φ : Fin Q.n → M) :
    ∑ j : Fin Q.n, φ j =
      ∑ k : Fin P.n, ∑ m ∈ Finset.Ico (embedIdx h k.castSucc).1 (embedIdx h k.succ).1,
        if hm : m < Q.n then φ ⟨m, hm⟩ else 0 := by
  let ψ : ℕ → M := fun m ↦ if hm : m < Q.n then φ ⟨m, hm⟩ else 0
  have hL : ∑ j : Fin Q.n, φ j = ∑ m ∈ Finset.Ico 0 Q.n, ψ m := by
    rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [ψ, j.2, ↓reduceDIte]
  let idx : ℕ → ℕ := fun r ↦ if hr : r < P.n + 1 then (embedIdx h ⟨r, hr⟩).1 else Q.n
  have hidx_eq : ∀ i : Fin (P.n + 1), idx i.1 = (embedIdx h i).1 := fun i ↦ by
    simp only [idx, i.2, ↓reduceDIte]
  have hidx_mono : ∀ r < P.n, idx r ≤ idx (r + 1) := fun r hr ↦ by
    have e0 : idx r = (embedIdx h (⟨r, hr⟩ : Fin P.n).castSucc).1 :=
      hidx_eq (⟨r, hr⟩ : Fin P.n).castSucc
    have e1 : idx (r + 1) = (embedIdx h (⟨r, hr⟩ : Fin P.n).succ).1 :=
      hidx_eq (⟨r, hr⟩ : Fin P.n).succ
    rw [e0, e1]
    exact le_of_lt ((strictMono_embedIdx h) Fin.castSucc_lt_succ)
  have hchain : ∀ r ≤ P.n, ∑ m ∈ Finset.Ico 0 (idx r), ψ m =
      ∑ s ∈ Finset.range r, ∑ m ∈ Finset.Ico (idx s) (idx (s + 1)), ψ m := fun r hr ↦ by
    induction r with
    | zero =>
      have hz : idx 0 = 0 := (hidx_eq 0).trans (congrArg Fin.val (embedIdx_zero h))
      simp [hz]
    | succ r ih =>
      rw [Finset.sum_range_succ, ← ih (le_of_lt hr),
        Finset.sum_Ico_consecutive ψ (Nat.zero_le _) (hidx_mono r hr)]
  have hmain := hchain P.n le_rfl
  have hlast : idx P.n = Q.n :=
    (hidx_eq (Fin.last P.n)).trans (congrArg Fin.val (embedIdx_last h))
  rw [hlast] at hmain
  rw [hL, hmain, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk0 : idx k.1 = (embedIdx h k.castSucc).1 := hidx_eq k.castSucc
  have hk1 : idx (k.1 + 1) = (embedIdx h k.succ).1 := hidx_eq k.succ
  rw [hk0, hk1]

/-- Telescoping block differences on `Q` between embedded endpoints of `P`. -/
theorem sum_Ico_sub_embedIdx {G : Type*} [AddCommGroup G]
    {P Q : RealPartition a b} (h : P.support ⊆ Q.support) (g : ℝ → G) (k : Fin P.n) :
    (∑ m ∈ Finset.Ico (embedIdx h k.castSucc).1 (embedIdx h k.succ).1,
      if hm : m < Q.n then g (Q.pts (⟨m, hm⟩ : Fin Q.n).succ) -
        g (Q.pts (⟨m, hm⟩ : Fin Q.n).castSucc) else 0) =
      g (P.pts k.succ) - g (P.pts k.castSucc) := by
  let u : ℕ → G := fun m ↦ if hm : m < Q.n + 1 then g (Q.pts ⟨m, hm⟩) else 0
  have hu : ∀ i : Fin (Q.n + 1), u i.1 = g (Q.pts i) := fun i ↦ by
    simp only [u, i.2, ↓reduceDIte]
  have hle : (embedIdx h k.castSucc).1 ≤ (embedIdx h k.succ).1 :=
    le_of_lt ((strictMono_embedIdx h) Fin.castSucc_lt_succ)
  have heq : (∑ m ∈ Finset.Ico (embedIdx h k.castSucc).1 (embedIdx h k.succ).1,
      if hm : m < Q.n then g (Q.pts (⟨m, hm⟩ : Fin Q.n).succ) -
        g (Q.pts (⟨m, hm⟩ : Fin Q.n).castSucc) else 0) =
      ∑ m ∈ Finset.Ico (embedIdx h k.castSucc).1 (embedIdx h k.succ).1, (u (m + 1) - u m) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmQ : m < Q.n := lt_of_lt_of_le (Finset.mem_Ico.mp hm).2
      (Nat.le_of_lt_succ (embedIdx h k.succ).2)
    simp only [hmQ, ↓reduceDIte]
    rw [← hu (⟨m, hmQ⟩ : Fin Q.n).succ, ← hu (⟨m, hmQ⟩ : Fin Q.n).castSucc]; rfl
  rw [heq, Finset.sum_Ico_eq_sub _ hle, Finset.sum_range_sub, Finset.sum_range_sub,
    hu (embedIdx h k.succ), hu (embedIdx h k.castSucc), pts_embedIdx, pts_embedIdx]
  abel

/-- If `Q` refines `P`, every subinterval of `Q` lies inside a subinterval of `P`. -/
theorem exists_subinterval_of_subset {P Q : RealPartition a b}
    (h : P.support ⊆ Q.support) (j : Fin Q.n) :
    ∃ k : Fin P.n, P.pts k.castSucc ≤ Q.pts j.castSucc ∧ Q.pts j.succ ≤ P.pts k.succ := by
  let S : Finset (Fin (P.n + 1)) := Finset.univ.filter (fun i ↦ P.pts i ≤ Q.pts j.castSucc)
  have h0S : (0 : Fin (P.n + 1)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.pts_zero.trans_le (Q.pts_mem_Icc j.castSucc).1⟩
  let i₀ : Fin (P.n + 1) := S.max' ⟨0, h0S⟩
  have hi₀_le : P.pts i₀ ≤ Q.pts j.castSucc :=
    (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
  have hi₀_lt : i₀ < Fin.last P.n := lt_of_le_of_ne (Fin.le_last i₀) fun heq ↦ by
    have hjb : Q.pts j.castSucc < b :=
      (Q.strictMono (lt_of_lt_of_le Fin.castSucc_lt_succ (Fin.le_last j.succ))).trans_eq Q.pts_last
    linarith [heq ▸ P.pts_last]
  let k : Fin P.n := ⟨i₀.1, hi₀_lt⟩
  have hk_cast : k.castSucc = i₀ := Fin.ext rfl
  refine ⟨k, hk_cast.symm ▸ hi₀_le, ?_⟩
  have hlt_succ : Q.pts j.castSucc < P.pts k.succ := by
    by_contra hnot; push Not at hnot
    have hle_max : k.succ ≤ i₀ :=
      Finset.le_max' S k.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
    rw [← hk_cast] at hle_max
    exact not_lt_of_ge hle_max Fin.castSucc_lt_succ
  rw [← pts_embedIdx h k.succ] at hlt_succ
  have hjm : j.1 < (embedIdx h k.succ).1 := Q.strictMono.lt_iff_lt.mp hlt_succ
  exact (Q.strictMono.monotone (Fin.mk_le_of_le_val (by omega))).trans_eq (pts_embedIdx h k.succ)

/-- Refining a partition does not increase its mesh. -/
theorem mesh_mono {P Q : RealPartition a b} (h : P.support ⊆ Q.support) : Q.mesh ≤ P.mesh := by
  rw [Q.mesh_le_iff]; intro j
  obtain ⟨k, hk₁, hk₂⟩ := exists_subinterval_of_subset h j
  linarith [P.sub_pts_le_mesh k]

/-- The mesh of `P.union Q` is at most `P.mesh`. -/
theorem mesh_union_le_left (P Q : RealPartition a b) : (P.union Q).mesh ≤ P.mesh :=
  mesh_mono (P.subset_support_union_left Q)

/-- The mesh of `P.union Q` is at most `Q.mesh`. -/
theorem mesh_union_le_right (P Q : RealPartition a b) : (P.union Q).mesh ≤ Q.mesh :=
  mesh_mono (P.subset_support_union_right Q)

/-- Uniform partition of `[a, b]` (`a < b`) into `N ≥ 1` equal subintervals. -/
@[expose] def uniform (hab : a < b) (N : ℕ) (hN : 1 ≤ N) : RealPartition a b where
  n := N
  hn := hN
  pts i := a + (i.1 : ℝ) / (N : ℝ) * (b - a)
  pts_zero := by simp
  pts_last := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [Fin.last, div_self hN0]
  strictMono i j hij := by
    have hdiv : (i.1 : ℝ) / (N : ℝ) < (j.1 : ℝ) / (N : ℝ) :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (Nat.cast_pos.mpr (by omega))
    nlinarith [mul_lt_mul_of_pos_right hdiv (sub_pos.mpr hab)]

/-- Formula for the `i`-th point of `RealPartition.uniform`. -/
@[simp, grind =]
theorem uniform_pts (hab : a < b) (N : ℕ) (hN : 1 ≤ N) (i : Fin (N + 1)) :
    (uniform hab N hN).pts i = a + (i.1 : ℝ) / (N : ℝ) * (b - a) := rfl

/-- Every subinterval of `RealPartition.uniform` has length `(b - a) / N`. -/
theorem uniform_sub_pts (hab : a < b) (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    (uniform hab N hN).pts k.succ - (uniform hab N hN).pts k.castSucc = (b - a) / (N : ℝ) := by
  simp only [uniform_pts, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring

/-- The mesh of `RealPartition.uniform hab N hN` is `(b - a) / N`. -/
@[simp]
theorem mesh_uniform (hab : a < b) (N : ℕ) (hN : 1 ≤ N) :
    (uniform hab N hN).mesh = (b - a) / (N : ℝ) :=
  le_antisymm ((mesh_le_iff _).mpr fun k ↦ (uniform_sub_pts hab N hN k).le)
    ((uniform_sub_pts hab N hN ⟨0, hN⟩).symm.le.trans ((uniform hab N hN).sub_pts_le_mesh ⟨0, hN⟩))

/-- For any `a < b` and `0 < δ`, there exists a uniform partition of `[a, b]` with mesh `< δ`. -/
theorem exists_uniform_mesh_lt {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ (N : ℕ) (hN : 1 ≤ N), (uniform hab N hN).mesh < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨max N 1, le_max_right N 1, ?_⟩
  rw [mesh_uniform]
  have hN' : (b - a) / δ < ((max N 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le hN (Nat.cast_le.mpr (le_max_left N 1))
  exact (div_lt_iff₀ (Nat.cast_pos.mpr (by omega))).mpr
    (((div_lt_iff₀ hδ).mp hN').trans_eq (mul_comm _ _))

private def firstMidpoint (P : RealPartition a b) : ℝ :=
  (P.pts (⟨0, P.hn⟩ : Fin P.n).castSucc + P.pts (⟨0, P.hn⟩ : Fin P.n).succ) / 2

private theorem firstMidpoint_notMem_support (P : RealPartition a b) :
    firstMidpoint P ∉ P.support := by
  let k₀ : Fin P.n := ⟨0, P.hn⟩
  have hlt : P.pts k₀.castSucc < P.pts k₀.succ := P.pts_castSucc_lt_succ k₀
  rw [P.mem_support_iff]; rintro ⟨i, hi⟩
  rcases eq_or_ne i.1 0 with h0 | h0
  · have hi0 : i = k₀.castSucc := Fin.ext h0
    rw [hi0] at hi; unfold firstMidpoint at hi; linarith
  · have hle : P.pts k₀.succ ≤ P.pts i :=
      P.strictMono.monotone (Fin.mk_le_of_le_val (by change 1 ≤ i.1; omega))
    unfold firstMidpoint at hi; linarith

private def bisectSupport (P : RealPartition a b) : Finset ℝ := by
  classical
  exact insert (firstMidpoint P) P.support

private theorem card_bisectSupport (P : RealPartition a b) :
    (bisectSupport P).card = (P.n + 1) + 1 := by
  classical
  unfold bisectSupport
  rw [Finset.card_insert_of_notMem (firstMidpoint_notMem_support P), P.card_support]

private def bisectFirst (P : RealPartition a b) : RealPartition a b := by
  classical
  exact ofFinset (bisectSupport P) P.lt
    (by unfold bisectSupport; exact Finset.mem_insert_of_mem P.fst_mem_support)
    (by unfold bisectSupport; exact Finset.mem_insert_of_mem P.snd_mem_support)
    (by
      unfold bisectSupport
      rw [Finset.coe_insert]; refine Set.insert_subset ?_ P.coe_support_subset_Icc
      have h0 := P.pts_mem_Icc (⟨0, P.hn⟩ : Fin P.n).castSucc
      have h1 := P.pts_mem_Icc (⟨0, P.hn⟩ : Fin P.n).succ
      unfold firstMidpoint; exact ⟨by linarith [h0.1, h1.1], by linarith [h0.2, h1.2]⟩)

/-- Any partition `P` of `[a, b]` with `P.n ≤ N` can be refined to a partition `P'` with
`P'.n = N` and `P.support ⊆ P'.support`. -/
theorem refineToLength (P : RealPartition a b) {N : ℕ} (hN : P.n ≤ N) :
    ∃ P' : RealPartition a b, P'.n = N ∧ P.support ⊆ P'.support := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction k with
  | zero => exact ⟨P, by simp, Finset.Subset.refl _⟩
  | succ k ih =>
    obtain ⟨P', hP'n, hP'sub⟩ := ih (Nat.le_add_right P.n k)
    have hsupp : (bisectFirst P').support = bisectSupport P' := by
      classical
      unfold bisectFirst
      exact support_ofFinset _ _ _ _ _
    have hcard : (bisectFirst P').support.card = (P'.n + 1) + 1 :=
      hsupp ▸ card_bisectSupport P'
    rw [card_support] at hcard
    refine ⟨bisectFirst P', by omega, hP'sub.trans ?_⟩
    rw [hsupp]
    classical
    unfold bisectSupport
    exact Finset.subset_insert _ _

end RealPartition

/-! ### 2. Polygonal variation and Conway Proposition 1.3 -/

/-- Polygonal variation `v(γ; P) = ∑ k, ‖γ(t_{k+1}) - γ(t_k)‖` of `γ : ℝ → ℂ` over `P`. -/
@[expose] def realPartVar (γ : ℝ → ℂ) {a b : ℝ} (P : RealPartition a b) : ℝ :=
  ∑ k : Fin P.n, ‖γ (P.pts k.succ) - γ (P.pts k.castSucc)‖

/-- Unfolding formula for `realPartVar`. -/
theorem realPartVar_def (γ : ℝ → ℂ) {a b : ℝ} (P : RealPartition a b) :
    realPartVar γ P = ∑ k : Fin P.n, ‖γ (P.pts k.succ) - γ (P.pts k.castSucc)‖ := rfl

/-- Partition variation is nonnegative. -/
theorem realPartVar_nonneg (γ : ℝ → ℂ) {a b : ℝ} (P : RealPartition a b) :
    0 ≤ realPartVar γ P := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Refining a partition increases or preserves `realPartVar`. -/
theorem realPartVar_mono {γ : ℝ → ℂ} {a b : ℝ} {P Q : RealPartition a b}
    (h : P.support ⊆ Q.support) : realPartVar γ P ≤ realPartVar γ Q := by
  rw [realPartVar_def, realPartVar_def, RealPartition.sum_fin_split_of_subset h]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← RealPartition.sum_Ico_sub_embedIdx h γ k]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ by split_ifs <;> simp)

private theorem ofReal_realPartVar_le_eVariationOn (γ : ℝ → ℂ) {a b : ℝ}
    (P : RealPartition a b) : ENNReal.ofReal (realPartVar γ P) ≤ eVariationOn γ (Set.Icc a b) := by
  rw [realPartVar_def, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
  let u : ℕ → ℝ := fun m ↦ if hm : m < P.n + 1 then P.pts ⟨m, hm⟩ else b
  have hu_pt : ∀ i : Fin (P.n + 1), u i.1 = P.pts i := fun i ↦ by
    simp only [u, i.2, ↓reduceDIte]
  have hu_mono : MonotoneOn u (Set.Iic P.n) := fun i hi j hj hij ↦ by
    have hi' : u i = P.pts ⟨i, Nat.lt_succ_of_le hi⟩ := hu_pt ⟨i, Nat.lt_succ_of_le hi⟩
    have hj' : u j = P.pts ⟨j, Nat.lt_succ_of_le hj⟩ := hu_pt ⟨j, Nat.lt_succ_of_le hj⟩
    rw [hi', hj']
    exact P.strictMono.monotone (Fin.mk_le_of_le_val hij)
  have hu_mem : ∀ i ≤ P.n, u i ∈ Set.Icc a b := fun i hi ↦ by
    have hi' : u i = P.pts ⟨i, Nat.lt_succ_of_le hi⟩ := hu_pt ⟨i, Nat.lt_succ_of_le hi⟩
    rw [hi']; exact P.pts_mem_Icc _
  have hsum : (∑ k : Fin P.n, ENNReal.ofReal ‖γ (P.pts k.succ) - γ (P.pts k.castSucc)‖) =
      ∑ m ∈ Finset.range P.n, edist (γ (u (m + 1))) (γ (u m)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hu_pt k.succ, ← hu_pt k.castSucc, edist_dist, dist_eq_norm]; rfl
  rw [hsum]; exact eVariationOn.sum_le_of_monotoneOn_Iic hu_mono hu_mem

/-- Every partition variation is bounded above by `(eVariationOn γ (Set.Icc a b)).toReal`. -/
theorem realPartVar_le_toReal_eVariationOn {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : BoundedVariationOn γ (Set.Icc a b)) (P : RealPartition a b) :
    realPartVar γ P ≤ (eVariationOn γ (Set.Icc a b)).toReal :=
  ENNReal.toReal_ofReal (realPartVar_nonneg γ P) ▸
    ENNReal.toReal_mono hγ (ofReal_realPartVar_le_eVariationOn γ P)

private theorem sum_edist_le_ofReal_realPartVar {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (m : ℕ) (u : ℕ → ℝ) (hu : Monotone u) (hus : ∀ i, u i ∈ Set.Icc a b) :
    ∃ P : RealPartition a b,
      (∑ i ∈ Finset.range m, edist (γ (u (i + 1))) (γ (u i))) ≤
        ENNReal.ofReal (realPartVar γ P) := by
  classical
  let S : Finset ℝ := insert a (insert b ((Finset.range (m + 1)).image u))
  have haS : a ∈ S := Finset.mem_insert_self a _
  have hbS : b ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
  have hS_sub : (S : Set ℝ) ⊆ Set.Icc a b := fun x hx ↦ by
    simp only [S, Finset.coe_insert, Finset.coe_image, Finset.coe_range,
      Set.mem_insert_iff, Set.mem_image] at hx
    rcases hx with rfl | rfl | ⟨i, _, rfl⟩; exacts [⟨le_rfl, hab.le⟩, ⟨hab.le, le_rfl⟩, hus i]
  let P := RealPartition.ofFinset S hab haS hbS hS_sub
  have hu_in_P : ∀ i ≤ m, u i ∈ P.support := fun i hi ↦ by
    rw [RealPartition.support_ofFinset]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩))
  let φ : ∀ i, i ≤ m → Fin (P.n + 1) := fun i hi ↦ (P.mem_support_iff.mp (hu_in_P i hi)).choose
  have hφ_pts : ∀ i (hi : i ≤ m), P.pts (φ i hi) = u i :=
    fun i hi ↦ (P.mem_support_iff.mp (hu_in_P i hi)).choose_spec
  have hφ_mono : ∀ i (hi : i < m),
      (φ i (by omega)).1 ≤ (φ (i + 1) (by omega)).1 := fun i hi ↦
    P.strictMono.le_iff_le.mp (by
      simp only [hφ_pts]; exact hu (Nat.le_succ i))
  let w : ℕ → ℝ≥0∞ := fun r ↦
    if hr : r < P.n then ENNReal.ofReal
      ‖γ (P.pts (⟨r, hr⟩ : Fin P.n).succ) - γ (P.pts (⟨r, hr⟩ : Fin P.n).castSucc)‖ else 0
  have hstep : ∀ i (hi : i < m), edist (γ (u (i + 1))) (γ (u i)) ≤
      ∑ r ∈ Finset.Ico (φ i (by omega)).1 (φ (i + 1) (by omega)).1, w r := by
    intro i hi
    let g : ℕ → ℂ := fun r ↦ if hr : r < P.n + 1 then γ (P.pts ⟨r, hr⟩) else 0
    have hg : ∀ j : Fin (P.n + 1), g j.1 = γ (P.pts j) := fun j ↦ by
      simp only [g, j.2, ↓reduceDIte]
    have htel : γ (u (i + 1)) - γ (u i) =
        ∑ r ∈ Finset.Ico (φ i (by omega)).1 (φ (i + 1) (by omega)).1,
          (g (r + 1) - g r) := by
      simp only [Finset.sum_Ico_eq_sub _ (hφ_mono i hi), Finset.sum_range_sub, hg, hφ_pts]
      abel
    rw [edist_dist, dist_eq_norm, htel]
    refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
    refine le_of_eq (Finset.sum_congr rfl fun r hr_mem ↦ ?_)
    have hrP : r < P.n := lt_of_lt_of_le (Finset.mem_Ico.mp hr_mem).2
      (Nat.le_of_lt_succ (φ (i + 1) (by omega)).2)
    have hw : w r = ENNReal.ofReal
        ‖γ (P.pts (⟨r, hrP⟩ : Fin P.n).succ) - γ (P.pts (⟨r, hrP⟩ : Fin P.n).castSucc)‖ := by
      simp only [w, hrP, ↓reduceDIte]
    rw [hw, ← hg (⟨r, hrP⟩ : Fin P.n).succ, ← hg (⟨r, hrP⟩ : Fin P.n).castSucc]; rfl
  have hchain : ∀ k (hk : k ≤ m), (∑ i ∈ Finset.range k, edist (γ (u (i + 1))) (γ (u i))) ≤
      ∑ r ∈ Finset.Ico (φ 0 (by omega)).1 (φ k hk).1, w r := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h0k : (φ 0 (by omega)).1 ≤ (φ k (by omega)).1 :=
        P.strictMono.le_iff_le.mp (by simp only [hφ_pts]; exact hu (Nat.zero_le k))
      rw [Finset.sum_range_succ, ← Finset.sum_Ico_consecutive w h0k (hφ_mono k hk)]
      exact add_le_add (ih (by omega)) (hstep k hk)
  refine ⟨P, (hchain m le_rfl).trans
    ((Finset.sum_le_sum_of_subset (t := Finset.Ico 0 P.n) fun r hr ↦ ?_).trans ?_)⟩
  · rw [Finset.mem_Ico] at hr ⊢
    exact ⟨Nat.zero_le r, lt_of_lt_of_le hr.2 (Nat.le_of_lt_succ (φ m le_rfl).2)⟩
  · rw [realPartVar_def, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _),
      Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
    exact le_of_eq (Finset.sum_congr rfl fun k _ ↦ by simp only [w, k.2, ↓reduceDIte])

/-- On `[a, b]` (`a < b`), boundedness of `{realPartVar γ P | P}` is equivalent to
`BoundedVariationOn γ (Set.Icc a b)`. -/
theorem bddAbove_range_realPartVar_iff {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b) :
    BddAbove (Set.range (realPartVar γ : RealPartition a b → ℝ)) ↔
      BoundedVariationOn γ (Set.Icc a b) := by
  refine ⟨fun ⟨M, hM⟩ ↦ ?_,
    fun hγ ↦ ⟨(eVariationOn γ (Set.Icc a b)).toReal,
      Set.forall_mem_range.mpr (realPartVar_le_toReal_eVariationOn hγ)⟩⟩
  have hle : eVariationOn γ (Set.Icc a b) ≤ ENNReal.ofReal M :=
    iSup_le fun ⟨m, u, hu, hus⟩ ↦ by
      obtain ⟨P, hP⟩ := sum_edist_le_ofReal_realPartVar hab m u hu hus
      have hmem : realPartVar γ P ∈ Set.range (realPartVar γ : RealPartition a b → ℝ) :=
        Set.mem_range_self P
      exact hP.trans (ENNReal.ofReal_le_ofReal (hM hmem))
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- On `[a, b]` (`a < b`), `sSup (Set.range (realPartVar γ))` equals
`(eVariationOn γ (Set.Icc a b)).toReal`. -/
theorem sSup_range_realPartVar_eq {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hγ : BoundedVariationOn γ (Set.Icc a b)) :
    sSup (Set.range (realPartVar γ : RealPartition a b → ℝ)) =
      (eVariationOn γ (Set.Icc a b)).toReal := by
  let P₀ : RealPartition a b := RealPartition.uniform hab 1 le_rfl
  have hbdd : BddAbove (Set.range (realPartVar γ : RealPartition a b → ℝ)) :=
    (bddAbove_range_realPartVar_iff hab).mpr hγ
  refine le_antisymm
    (csSup_le ⟨realPartVar γ P₀, Set.mem_range_self P₀⟩
      (Set.forall_mem_range.mpr (realPartVar_le_toReal_eVariationOn hγ))) ?_
  have hS0 : 0 ≤ sSup (Set.range (realPartVar γ : RealPartition a b → ℝ)) :=
    (realPartVar_nonneg γ P₀).trans (le_csSup hbdd (Set.mem_range_self P₀))
  have hle : eVariationOn γ (Set.Icc a b) ≤
      ENNReal.ofReal (sSup (Set.range (realPartVar γ : RealPartition a b → ℝ))) :=
    iSup_le fun ⟨m, u, hu, hus⟩ ↦ by
      obtain ⟨P, hP⟩ := sum_edist_le_ofReal_realPartVar hab m u hu hus
      have hmem : realPartVar γ P ∈ Set.range (realPartVar γ : RealPartition a b → ℝ) :=
        Set.mem_range_self P
      exact hP.trans (ENNReal.ofReal_le_ofReal (le_csSup hbdd hmem))
  simpa [ENNReal.toReal_ofReal hS0] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

private theorem isPiecewiseC1On_absolutelyContinuousOnInterval {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) : AbsolutelyContinuousOnInterval γ a b := by
  obtain ⟨S, hS_count, hS_diff⟩ := hγ.exists_countable_differentiableAt
  exact hγ.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable hS_count
    (fun t ht ↦ (hS_diff t ht).hasDerivAt) hγ.intervalIntegrable_deriv

/-- Every piecewise-`C¹` curve `γ : ℝ → ℂ` on `[a, b]` (`a ≤ b`) has bounded variation on
`Set.Icc a b`. -/
theorem isPiecewiseC1On_boundedVariationOn {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : TauCeti.IsPiecewiseC1On γ a b) : BoundedVariationOn γ (Set.Icc a b) := by
  simpa only [Set.uIcc_of_le hab] using
    (isPiecewiseC1On_absolutelyContinuousOnInterval hγ).boundedVariationOn

/-- For a piecewise-`C¹` curve `γ : ℝ → ℂ` on `[a, b]` (`a ≤ b`), total variation equals
`∫ t in a..b, ‖deriv γ t‖`. -/
theorem isPiecewiseC1On_toReal_eVariationOn_eq_integral_norm_deriv {γ : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hγ : TauCeti.IsPiecewiseC1On γ a b) :
    (eVariationOn γ (Set.Icc a b)).toReal = ∫ t in a..b, ‖deriv γ t‖ :=
  Set.uIcc_of_le hab ▸ ((isPiecewiseC1On_absolutelyContinuousOnInterval hγ
    ).integral_norm_deriv_eq_eVariationOn_toReal hab).symm

attribute [nolint defsWithUnderscore] RealPartition.n RealPartition.pts RealPartition.support
  RealPartition.ofFinset RealPartition.union RealPartition.mesh RealPartition.embedIdx
  RealPartition.uniform realPartVar

end Papers.arxiv_2207_08354

end
