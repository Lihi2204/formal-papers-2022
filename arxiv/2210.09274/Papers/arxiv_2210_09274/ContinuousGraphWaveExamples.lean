module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei A. Avdonin, Aleksander S. Mikhaylov,
   Victor S. Mikhaylov, Abdon E. Choque-Rivero, "Discretization of the wave equation on a metric
   graph", arXiv:2210.09274, https://arxiv.org/abs/2210.09274. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09274.ContinuousGraphWave

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Concrete 3-Star Metric Graph Witness for the Continuous Wave Problem

Concrete non-degenerate intended-domain witness for the continuous direct wave problem
`IsContinuousWaveSolution` from Section 2 of Avdonin, Mikhaylov, Mikhaylov, and Choque-Rivero
(*Discretization of the wave equation on a metric graph*, arXiv:2210.09274) on the symmetric
3-star compact metric graph with central vertex `none` and three unit-length edges `0, 1, 2`.

## Main declarations

- `Papers.arxiv_2210_09274.star3ContinuousGraph`,
  `Papers.arxiv_2210_09274.star3ContinuousGraph_isConnected`,
  `Papers.arxiv_2210_09274.boundaryVertices_star3ContinuousGraph`
- `Papers.arxiv_2210_09274.star3Profile`, `Papers.arxiv_2210_09274.star3Weight`,
  `Papers.arxiv_2210_09274.star3WaveField`, `Papers.arxiv_2210_09274.star3BoundaryData`
- `Papers.arxiv_2210_09274.isContinuousWaveSolution_star3WaveField`,
  `Papers.arxiv_2210_09274.star3WaveField_nontrivial_flux`

## Source correspondence

- **Section 2, direct wave problem on a compact metric graph**: `star3ContinuousGraph` realizes a
  connected compact metric graph with interior junction `none` (degree `3`) and Dirichlet boundary
  `{some 0, some 1, some 2}` (each of degree `1`). `star3WaveField` exhibits a $C^3$ solution
  with Kirchhoff-balanced edge weights `(2, -1, -1)` whose interior displacement and individual
  outgoing edge fluxes at the central junction are strictly nonzero.
-/

public section

namespace Papers.arxiv_2210_09274

open Set

attribute [local instance] instFintypeIncidHalfEdge

/-- Symmetric 3-star compact metric graph with central vertex `none`, three outer boundary
vertices `some 0`, `some 1`, `some 2`, and three unit-length edges `0, 1, 2`. -/
def star3ContinuousGraph : MetricGraph (Option (Fin 3)) (Fin 3) Empty :=
  MetricGraph.ofEdgeLen (fun _ ↦ none) (fun i ↦ some i) (fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) Empty.elim

lemma star3ContinuousGraph_isConnected : star3ContinuousGraph.IsConnected := by
  refine ⟨⟨none⟩, fun u v ↦ ?_⟩
  cases u with
  | none => cases v with
    | none => exact ⟨.nil none⟩
    | some j => exact ⟨.consFwd j rfl rfl (.nil (some j))⟩
  | some i => cases v with
    | none => exact ⟨.consBwd i rfl rfl (.nil none)⟩
    | some j => exact ⟨.consBwd i rfl rfl (.consFwd j rfl rfl (.nil (some j)))⟩

lemma star3ContinuousGraph_vertexDegree_none : star3ContinuousGraph.vertexDegree none = 3 := by
  rw [star3ContinuousGraph.vertexDegree_eq_card_filter_add]; simp [star3ContinuousGraph]

lemma star3ContinuousGraph_vertexDegree_some (i : Fin 3) :
    star3ContinuousGraph.vertexDegree (some i) = 1 := by
  rw [star3ContinuousGraph.vertexDegree_eq_card_filter_add]
  have h1 : ({e : Fin 3 | star3ContinuousGraph.src e = some i} : Finset (Fin 3)).card = 0 := by
    simp [star3ContinuousGraph]
  have h2 : ({e : Fin 3 | star3ContinuousGraph.tgt e = some i} : Finset (Fin 3)).card = 1 := by
    rw [Finset.card_eq_one]
    exact ⟨i, by ext e; simp [star3ContinuousGraph, eq_comm]⟩
  have h3 : ({r : Empty | star3ContinuousGraph.rayOrigin r = some i} : Finset Empty).card = 0 := by
    simp
  rw [h1, h2, h3]

/-- The boundary `boundaryVertices star3ContinuousGraph` consists precisely of the three outer nodes
`some 0`, `some 1`, `some 2`. -/
theorem boundaryVertices_star3ContinuousGraph :
    boundaryVertices star3ContinuousGraph = {v : Option (Fin 3) | v ≠ none} := by
  ext v; cases v with
  | none => simp [star3ContinuousGraph_vertexDegree_none]
  | some i => simp [star3ContinuousGraph_vertexDegree_some i]

private lemma hasDerivAt_posPartPow_succ (k : ℕ) (s : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (max z 0) ^ (k + 2)) ((k + 2 : ℕ) * (max s 0) ^ (k + 1)) s := by
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · have h0 : ((k + 2 : ℕ) : ℝ) * (max s 0) ^ (k + 1) = 0 := by simp [max_eq_right hs0.le]
    rw [h0]
    refine (hasDerivAt_const s 0).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hs0) fun z hz ↦ ?_)
    simp [max_eq_right (le_of_lt hz)]
  · have h0 : ((k + 2 : ℕ) : ℝ) * (max (0 : ℝ) 0) ^ (k + 1) = 0 := by simp
    rw [h0, hasDerivAt_iff_tendsto_slope_zero]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    let δ := min (1 : ℝ) (ε / 2)
    have hδ : 0 < δ := lt_min zero_lt_one (half_pos hε)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ)] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    rw [zero_add, smul_eq_mul, max_self,
      zero_pow (by omega), sub_zero, dist_zero_right, Real.norm_eq_abs]
    rcases le_total t 0 with ht0 | ht0
    · rw [max_eq_right ht0, zero_pow (by omega), mul_zero, abs_zero]; exact hε
    · rcases eq_or_lt_of_le ht0 with rfl | htp
      · simp [hε]
      · rw [max_eq_left ht0]
        have hcalc : t⁻¹ * t ^ (k + 2) = t * t ^ k := by
          rw [show k + 2 = 1 + (1 + k) by ring, pow_add, pow_add, pow_one]; field_simp [htp.ne']
        have ht1 : t < 1 := lt_of_lt_of_le (by rwa [abs_of_nonneg ht0] at ht) (min_le_left _ _)
        have ht2 : t < ε / 2 := lt_of_lt_of_le (by rwa [abs_of_nonneg ht0] at ht) (min_le_right _ _)
        have hpow_le : t ^ k ≤ 1 := pow_le_one₀ ht0 ht1.le
        rw [hcalc, abs_of_nonneg (mul_nonneg ht0 (pow_nonneg ht0 k))]
        nlinarith
  · have hpos_eq : ((k + 2 : ℕ) : ℝ) * (max s 0) ^ (k + 1) = ((k + 2 : ℕ) : ℝ) * s ^ (k + 1) := by
      simp [max_eq_left hs0.le]
    rw [hpos_eq]
    refine (hasDerivAt_pow (k + 2) s).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hs0) fun z hz ↦ ?_)
    simp [max_eq_left (le_of_lt hz)]

/-- D'Alembert standing-wave profile $w(x, t) = (t + x - 1)_+^4 - (t - x - 1)_+^4$. -/
noncomputable def star3Profile (x t : ℝ) : ℝ :=
  (max (t + x - 1) 0) ^ 4 - (max (t - x - 1) 0) ^ 4

/-- Kirchhoff-balanced edge weights `(2, -1, -1)` on the 3-star graph. -/
def star3Weight : Fin 3 → ℝ
  | 0 => 2
  | 1 => -1
  | 2 => -1

/-- Nontrivial $C^3$ wave field on `star3ContinuousGraph` formed by incoming and reflected
D'Alembert waves with Kirchhoff-balanced edge weights `(2, -1, -1)`. -/
noncomputable def star3WaveField : ContinuousGraphWaveField star3ContinuousGraph where
  uEdge i x t := star3Weight i * star3Profile x t
  uVert
    | none, _ => 0
    | some i, t => star3Weight i * star3Profile 1 t

/-- Boundary Dirichlet forcing $f(v, t)$ on `star3ContinuousGraph`. -/
noncomputable def star3BoundaryData : Option (Fin 3) → ℝ → ℝ
  | none, _ => 0
  | some i, t => star3Weight i * star3Profile 1 t

private lemma deriv_x_star3Profile (x t : ℝ) :
    deriv (fun y ↦ star3Profile y t) x =
      4 * (max (t + x - 1) 0) ^ 3 + 4 * (max (t - x - 1) 0) ^ 3 := by
  have h1 : HasDerivAt (fun y ↦ (max (t + y - 1) 0) ^ 4) (4 * (max (t + x - 1) 0) ^ 3) x := by
    convert (hasDerivAt_posPartPow_succ 2 (t + x - 1)).scomp x
      (((hasDerivAt_const x t).add (hasDerivAt_id x)).sub_const 1) using 1
    · rfl
    · norm_num
  have h2 : HasDerivAt (fun y ↦ (max (t - y - 1) 0) ^ 4) (-4 * (max (t - x - 1) 0) ^ 3) x := by
    convert (hasDerivAt_posPartPow_succ 2 (t - x - 1)).scomp x
      (((hasDerivAt_const x t).sub (hasDerivAt_id x)).sub_const 1) using 1
    · rfl
    · norm_num
  have hd : HasDerivAt (fun y ↦ star3Profile y t)
      (4 * (max (t + x - 1) 0) ^ 3 + 4 * (max (t - x - 1) 0) ^ 3) x := by
    convert h1.sub h2 using 1
    · ext y; simp [star3Profile]
    · ring
  exact hd.deriv

private lemma deriv_xx_star3Profile (x t : ℝ) :
    deriv (fun y ↦ deriv (fun z ↦ star3Profile z t) y) x =
      12 * (max (t + x - 1) 0) ^ 2 - 12 * (max (t - x - 1) 0) ^ 2 := by
  rw [show (fun y ↦ deriv (fun z ↦ star3Profile z t) y) =
      fun y ↦ 4 * (max (t + y - 1) 0) ^ 3 + 4 * (max (t - y - 1) 0) ^ 3 from
    funext (deriv_x_star3Profile · t)]
  have h1 : HasDerivAt (fun y ↦ (max (t + y - 1) 0) ^ 3) (3 * (max (t + x - 1) 0) ^ 2) x := by
    convert (hasDerivAt_posPartPow_succ 1 (t + x - 1)).scomp x
      (((hasDerivAt_const x t).add (hasDerivAt_id x)).sub_const 1) using 1
    · rfl
    · norm_num
  have h2 : HasDerivAt (fun y ↦ (max (t - y - 1) 0) ^ 3) (-3 * (max (t - x - 1) 0) ^ 2) x := by
    convert (hasDerivAt_posPartPow_succ 1 (t - x - 1)).scomp x
      (((hasDerivAt_const x t).sub (hasDerivAt_id x)).sub_const 1) using 1
    · rfl
    · norm_num
  have hd : HasDerivAt (fun y ↦ 4 * (max (t + y - 1) 0) ^ 3 + 4 * (max (t - y - 1) 0) ^ 3)
      (12 * (max (t + x - 1) 0) ^ 2 - 12 * (max (t - x - 1) 0) ^ 2) x := by
    convert (h1.const_mul 4).add (h2.const_mul 4) using 1; ring
  exact hd.deriv

private lemma deriv_t_star3Profile (x t : ℝ) :
    deriv (fun s ↦ star3Profile x s) t =
      4 * (max (t + x - 1) 0) ^ 3 - 4 * (max (t - x - 1) 0) ^ 3 := by
  have h1 : HasDerivAt (fun s ↦ (max (s + x - 1) 0) ^ 4) (4 * (max (t + x - 1) 0) ^ 3) t := by
    convert (hasDerivAt_posPartPow_succ 2 (t + x - 1)).scomp t
      (((hasDerivAt_id t).add_const x).sub_const 1) using 1
    · rfl
    · norm_num
  have h2 : HasDerivAt (fun s ↦ (max (s - x - 1) 0) ^ 4) (4 * (max (t - x - 1) 0) ^ 3) t := by
    convert (hasDerivAt_posPartPow_succ 2 (t - x - 1)).scomp t
      (((hasDerivAt_id t).sub_const x).sub_const 1) using 1
    · rfl
    · norm_num
  have hd : HasDerivAt (fun s ↦ star3Profile x s)
      (4 * (max (t + x - 1) 0) ^ 3 - 4 * (max (t - x - 1) 0) ^ 3) t := h1.sub h2
  exact hd.deriv

private lemma deriv_tt_star3Profile (x t : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ star3Profile x r) s) t =
      12 * (max (t + x - 1) 0) ^ 2 - 12 * (max (t - x - 1) 0) ^ 2 := by
  rw [show (fun s ↦ deriv (fun r ↦ star3Profile x r) s) =
      fun s ↦ 4 * (max (s + x - 1) 0) ^ 3 - 4 * (max (s - x - 1) 0) ^ 3 from
    funext (deriv_t_star3Profile x)]
  have h1 : HasDerivAt (fun s ↦ (max (s + x - 1) 0) ^ 3) (3 * (max (t + x - 1) 0) ^ 2) t := by
    convert (hasDerivAt_posPartPow_succ 1 (t + x - 1)).scomp t
      (((hasDerivAt_id t).add_const x).sub_const 1) using 1
    · rfl
    · norm_num
  have h2 : HasDerivAt (fun s ↦ (max (s - x - 1) 0) ^ 3) (3 * (max (t - x - 1) 0) ^ 2) t := by
    convert (hasDerivAt_posPartPow_succ 1 (t - x - 1)).scomp t
      (((hasDerivAt_id t).sub_const x).sub_const 1) using 1
    · rfl
    · norm_num
  have hd : HasDerivAt (fun s ↦ 4 * (max (s + x - 1) 0) ^ 3 - 4 * (max (s - x - 1) 0) ^ 3)
      (12 * (max (t + x - 1) 0) ^ 2 - 12 * (max (t - x - 1) 0) ^ 2) t := by
    convert (h1.const_mul 4).sub (h2.const_mul 4) using 1; ring
  exact hd.deriv

/-- The nontrivial 3-star wave field `star3WaveField` solves the continuous direct wave problem
`IsContinuousWaveSolution star3ContinuousGraph (boundaryVertices star3ContinuousGraph)` with
data `star3BoundaryData`, nonvanishing displacement, and nonvanishing individual edge fluxes. -/
theorem isContinuousWaveSolution_star3WaveField :
    IsContinuousWaveSolution star3ContinuousGraph (boundaryVertices star3ContinuousGraph)
      star3BoundaryData star3WaveField := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i x _ t _
    have hdt2 : (fun s ↦ deriv (star3WaveField.uEdge i x) s) =
        fun s ↦ star3Weight i * deriv (fun r ↦ star3Profile x r) s :=
      funext fun s ↦ by
        rw [show star3WaveField.uEdge i x = fun r ↦ star3Weight i * star3Profile x r from rfl,
          deriv_const_mul_field]
    have hdx2 : (fun y ↦ deriv (fun z ↦ star3WaveField.uEdge i z t) y) =
        fun y ↦ star3Weight i * deriv (fun z ↦ star3Profile z t) y :=
      funext fun y ↦ by
        rw [show (fun z ↦ star3WaveField.uEdge i z t) = fun z ↦ star3Weight i * star3Profile z t
          from rfl, deriv_const_mul_field]
    rw [hdt2, hdx2, deriv_const_mul_field, deriv_const_mul_field,
      deriv_tt_star3Profile, deriv_xx_star3Profile, sub_self]
  · intro t v h
    cases h with
    | outEdge i hi => cases hi; simp [star3WaveField, star3Profile, star3ContinuousGraph]
    | inEdge i hi => cases hi; simp [star3WaveField, star3ContinuousGraph]
    | ray r _ => exact r.elim
  · intro v hv t _
    rw [boundaryVertices_star3ContinuousGraph] at hv
    have hv_none : v = none := by by_contra hne; exact hv hne
    subst hv_none
    rw [← Equiv.sum_comp (star3ContinuousGraph.incidHalfEdgeEquivSum none).symm]
    simp only [Fintype.sum_sum_type, star3ContinuousGraph.incidHalfEdgeEquivSum_symm_inl,
      star3ContinuousGraph.incidHalfEdgeEquivSum_symm_inr_inl,
      star3ContinuousGraph.incidHalfEdgeEquivSum_symm_inr_inr, outgoingSpatialDeriv_outEdge]
    have : IsEmpty {e : Fin 3 // star3ContinuousGraph.tgt e = none} := ⟨fun ⟨_, he⟩ ↦ by cases he⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have h_out : ∀ x : {e : Fin 3 // star3ContinuousGraph.src e = none},
        deriv (fun z ↦ star3WaveField.uEdge x.1 z t) 0 =
          star3Weight x.1 * (8 * (max (t - 1) 0) ^ 3) := fun ⟨i, _⟩ ↦ by
      rw [show (fun z ↦ star3WaveField.uEdge i z t) = fun z ↦ star3Weight i * star3Profile z t
        from rfl, deriv_const_mul_field, deriv_x_star3Profile]
      simp only [add_zero, sub_zero]; ring
    simp_rw [h_out]
    have hsub : (Finset.univ : Finset {e : Fin 3 // star3ContinuousGraph.src e = none}).sum
        (fun x ↦ star3Weight x.1 * (8 * (max (t - 1) 0) ^ 3)) =
        ∑ i : Fin 3, star3Weight i * (8 * (max (t - 1) 0) ^ 3) :=
      (Finset.sum_subtype Finset.univ (fun _ ↦ by simp [star3ContinuousGraph])
        (fun i : Fin 3 ↦ star3Weight i * (8 * (max (t - 1) 0) ^ 3))).symm
    rw [hsub, Fin.sum_univ_three]
    simp [star3Weight]; ring
  · intro v hv t _
    rw [boundaryVertices_star3ContinuousGraph] at hv
    cases v with
    | none => exact (hv rfl).elim
    | some i => rfl
  · intro i x hx
    have hlen : star3ContinuousGraph.edgeLen i = 1 := rfl
    rw [hlen] at hx
    have h1 : 0 + x - 1 ≤ 0 := by linarith [hx.2]
    have h2 : 0 - x - 1 ≤ 0 := by linarith [hx.1]
    refine ⟨?_, ?_⟩
    · have h0 : star3WaveField.uEdge i x 0 =
          star3Weight i * ((max (0 + x - 1) 0) ^ 4 - (max (0 - x - 1) 0) ^ 4) := rfl
      rw [h0, max_eq_right h1, max_eq_right h2]; norm_num
    · rw [show star3WaveField.uEdge i x = fun s ↦ star3Weight i * star3Profile x s from rfl,
        deriv_const_mul_field, deriv_t_star3Profile, max_eq_right h1, max_eq_right h2]
      norm_num

/-- Non-degeneracy witness: at `t = 2`, `star3WaveField` has nonzero displacement (`32 ≠ 0`) and
nonzero outgoing flux (`16 ≠ 0`) along edge `0`. -/
theorem star3WaveField_nontrivial_flux :
    star3WaveField.uEdge 0 1 2 = 32 ∧
      outgoingSpatialDeriv star3ContinuousGraph star3WaveField (.outEdge 0 rfl) 2 = 16 := by
  refine ⟨?_, ?_⟩
  · have h0 : star3WaveField.uEdge 0 1 2 = star3Weight 0 * star3Profile 1 2 := rfl
    rw [h0]; simp [star3Weight, star3Profile]; norm_num
  · have h0 : outgoingSpatialDeriv star3ContinuousGraph star3WaveField (.outEdge 0 rfl) 2 =
        deriv (fun x ↦ star3Weight 0 * star3Profile x 2) 0 := rfl
    rw [h0, deriv_const_mul_field, deriv_x_star3Profile]; simp [star3Weight]; norm_num

end Papers.arxiv_2210_09274
