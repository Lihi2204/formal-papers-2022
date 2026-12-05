module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. F. Du Plessis, Xerxes D. Arsiwalla, "A
   Cosine Rule-Based Discrete Sectional Curvature for Graphs", arXiv:2212.04406,
   https://arxiv.org/abs/2212.04406v1, DOI: https://doi.org/10.1093/comnet/cnad022. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.FormanRicci
public import PaperLib.Combinatorics.SimpleGraph.MultiStar
public import PaperLib.Geometry.Sphere.CapVolume
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Basic

/-!
# Comparisons to Forman–Ricci and Wolfram–Ricci Discrete Curvatures

Formalization of Section 6 (*Comparisons to Other Discrete Curvature Definitions*) of
`main.tex`:

1. **Forman–Ricci average curvature theorem (`Papers.arxiv_2212_04406`)**:
   Using the un-augmented combinatorial Forman–Ricci curvature
   `SimpleGraph.frcCurvature` ($\mathcal{F}_G(s(u, v)) = 4 - \deg_G(u) - \deg_G(v)$) from
   `PaperLib.Combinatorics.GraphCurvature.FormanRicci` and the average vertex degree
   `SimpleGraph.avgDegree` from `PaperLib.Combinatorics.SimpleGraph.MultiStar`, we define the
   edge-averaged Forman–Ricci curvature `Papers.arxiv_2212_04406.avgFormanRicci` and prove the
   double-counting
   identity
   $$\sum_{e \in E(G)} \mathcal{F}_G(e) = 4 |E(G)| - \sum_{v \in V} \deg_G(v)^2,$$
   the Cauchy–Schwarz bound $\overline{\mathcal{F}}(G) \le 4 - 2 \bar{d}(G)$, and the theorem that
   every finite graph with $\bar{d}(G) > 2$ has strictly negative average Forman–Ricci curvature.
   We also compute exact regular-graph values and concrete witnesses: $K_4$ ($\bar{d} = 3 > 2$,
   $\overline{\mathcal{F}} = -2 < 0$), $K_3$ ($\bar{d} = 2$, $\overline{\mathcal{F}} = 0$,
   sharpness), and the star $K_{1,4}$ ($\bar{d} = 8/5 < 2$, $\overline{\mathcal{F}} = -1 < 0$,
   showing $\bar{d} > 2$ is sufficient but not necessary).
2. **Wolfram–Ricci geodesic ball volume expansion (`Papers.arxiv_2212_04406`)**:
   Using the constant-curvature Jacobi sine `Papers.arxiv_2212_04406.spaceFormSn` (matching
   `TauCeti.curvatureSine`) and the Euclidean unit-ball volume `Metric.unitBallVolume` from
   `PaperLib.Geometry.Sphere.CapVolume`, we define the exact $d$-dimensional geodesic ball
   volume `Papers.arxiv_2212_04406.spaceFormBallVolume`, evaluate exact closed forms for flat
   space (matching Lebesgue volume on `EuclideanSpace ℝ (Fin d)`) and all 2D constant-curvature
   space forms ($K > 0$, $K = 0$, $K < 0$), prove the general $d$-dimensional second-order Taylor
   expansion with scalar curvature $R = d(d - 1) K$,
   $$\frac{V_{d,K}(r)}{\omega_d r^d} = 1 - \frac{R}{6(d + 2)} r^2 + o(r^2) \qquad (r \to 0^+),$$
   establish the repaired 2D coefficient $-K/12$ (since $R = 2K$ gives
   $R / (6(2 + 2)) = 2K / 24 = K / 12$), and disprove the paper's arithmetic slip $-K / 48$.

## Main declarations

- `Papers.arxiv_2212_04406.avgFormanRicci`, `Papers.arxiv_2212_04406.avgFormanRicci_def`,
  `Papers.arxiv_2212_04406.avgFormanRicci_eq_div`,
  `Papers.arxiv_2212_04406.avgDegree_eq_two_mul_card_edges_div`,
  `Papers.arxiv_2212_04406.sum_frcCurvature_eq`, `Papers.arxiv_2212_04406.sum_frcCurvature_le`,
  `Papers.arxiv_2212_04406.avgFormanRicci_le_four_sub_two_mul_avgDegree`,
  `Papers.arxiv_2212_04406.avgFormanRicci_neg_of_two_lt_avgDegree`,
  `Papers.arxiv_2212_04406.avgFormanRicci_of_isRegularOfDegree`,
  `Papers.arxiv_2212_04406.avgDegree_top_fin_four`,
  `Papers.arxiv_2212_04406.avgFormanRicci_top_fin_four`,
  `Papers.arxiv_2212_04406.avgDegree_top_fin_three`,
  `Papers.arxiv_2212_04406.avgFormanRicci_top_fin_three`,
  `Papers.arxiv_2212_04406.avgDegree_starGraph_fin_five`,
  `Papers.arxiv_2212_04406.avgFormanRicci_starGraph_fin_five`.
- `Papers.arxiv_2212_04406.spaceFormSn`, `Papers.arxiv_2212_04406.spaceFormSn_def`,
  `Papers.arxiv_2212_04406.unitBallVolume_three`,
  `Papers.arxiv_2212_04406.spaceFormBallVolume`,
  `Papers.arxiv_2212_04406.spaceFormBallVolume_def`,
  `Papers.arxiv_2212_04406.spaceFormBallVolume_zero`,
  `Papers.arxiv_2212_04406.spaceFormBallVolume_zero_eq_volume_euclideanSpace`,
  `Papers.arxiv_2212_04406.spaceFormBallVolume_two_of_pos`,
  `Papers.arxiv_2212_04406.spaceFormBallVolume_two_zero`,
  `Papers.arxiv_2212_04406.spaceFormBallVolume_two_of_neg`,
  `Papers.arxiv_2212_04406.tendsto_spaceFormSn_sub_div_cube`,
  `Papers.arxiv_2212_04406.tendsto_spaceFormBallVolume_second_order`,
  `Papers.arxiv_2212_04406.isLittleO_spaceFormBallVolume_second_order`,
  `Papers.arxiv_2212_04406.tendsto_spaceFormBallVolume_two_second_order`,
  `Papers.arxiv_2212_04406.erratum_wolfram_ricci_2d_coeff_false`.

## Source correspondence

`main.tex` (Section 6, lines 378–393):
- Section 6 prose (line 380, negative average Forman–Ricci curvature for $\bar{d} > 2$):
  `Papers.arxiv_2212_04406.avgFormanRicci`, `Papers.arxiv_2212_04406.sum_frcCurvature_eq`,
  `Papers.arxiv_2212_04406.sum_frcCurvature_le`,
  `Papers.arxiv_2212_04406.avgFormanRicci_le_four_sub_two_mul_avgDegree`,
  `Papers.arxiv_2212_04406.avgFormanRicci_neg_of_two_lt_avgDegree`,
  `Papers.arxiv_2212_04406.avgFormanRicci_of_isRegularOfDegree`, and concrete witnesses on $K_4$,
  $K_3$, and
  $K_{1,4}$.
- Section 6.1 unnumbered geodesic ball expansion (lines 385–387):
  `Papers.arxiv_2212_04406.spaceFormSn`, `Papers.arxiv_2212_04406.spaceFormBallVolume`,
  `Papers.arxiv_2212_04406.tendsto_spaceFormSn_sub_div_cube`,
  `Papers.arxiv_2212_04406.tendsto_spaceFormBallVolume_second_order`,
  `Papers.arxiv_2212_04406.isLittleO_spaceFormBallVolume_second_order`.
- Section 6.1 (`\label{eq:WR}`, lines 388–391):
  `Papers.arxiv_2212_04406.tendsto_spaceFormBallVolume_two_second_order` (repaired coefficient
  $-K / 12$) and `Papers.arxiv_2212_04406.erratum_wolfram_ricci_2d_coeff_false` (Erratum 3
  disproof of $-K / 48$).

## Formalization Notes

- **Erratum 3** (`main.tex`, Section 6.1,
  lines 388–391): Substituting $d = 2$ and $R = 2 K$ into
  $V_r = a r^d (1 - \frac{R}{6(d + 2)} r^2)$ yields
  $\frac{R}{6(d + 2)} = \frac{2 K}{24} = \frac{K}{12}$, not $\frac{K}{48}$ (the paper accidentally
  substituted $R = K / 2$ instead of $R = 2 K$). Disproved for every $K \neq 0$ (including the unit
  sphere $K = 1$) in `Papers.arxiv_2212_04406.erratum_wolfram_ricci_2d_coeff_false`, and
  repaired in `Papers.arxiv_2212_04406.tendsto_spaceFormBallVolume_two_second_order`.
-/

@[expose] public section

/-! ### 1. Forman–Ricci Average Curvature on Combinatorial Graphs -/

namespace Papers.arxiv_2212_04406

open SimpleGraph

section FormanRicciAverage

variable {V : Type*} [Fintype V]

/-- Edge-averaged un-augmented Forman–Ricci curvature
`overline{F}(G) = (∑ e ∈ E(G), F_G(e)) / |E(G)|` of a finite simple graph `G : SimpleGraph V`.
Uses `classical` internally so no external `[DecidableRel G.Adj]` instance is required. -/
noncomputable def avgFormanRicci (G : SimpleGraph V) : ℝ := by
  classical exact (∑ e ∈ G.edgeFinset, G.frcCurvature e) / (G.edgeFinset.card : ℝ)

/-- Definitional expansion of `Papers.arxiv_2212_04406.avgFormanRicci`. -/
lemma avgFormanRicci_def (G : SimpleGraph V) :
    avgFormanRicci G = by
      classical exact (∑ e ∈ G.edgeFinset, G.frcCurvature e) / (G.edgeFinset.card : ℝ) := rfl

/-- Evaluation of `Papers.arxiv_2212_04406.avgFormanRicci` with an explicit `[DecidableRel G.Adj]`
instance. -/
@[simp, grind =]
lemma avgFormanRicci_eq_div (G : SimpleGraph V) [DecidableRel G.Adj] :
    avgFormanRicci G = (∑ e ∈ G.edgeFinset, G.frcCurvature e) / (G.edgeFinset.card : ℝ) := by
  rw [avgFormanRicci_def]
  congr!

/-- Handshaking identity expressing `SimpleGraph.avgDegree` in terms of edge and vertex counts:
`G.avgDegree = 2 * |E(G)| / |V|`. -/
theorem avgDegree_eq_two_mul_card_edges_div (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.avgDegree = 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) :=
  G.avgDegree_eq_two_mul_card_edgeFinset_div

/-- Double-counting identity for the sum of endpoint degree sums over all edges of a finite simple
graph: `∑ e ∈ E(G), (deg u + deg v) = ∑ v, (deg v)^2`. -/
private lemma sum_edgeFinset_degree_sum_eq_sum_sq (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ (G.degree u : ℝ) + (G.degree v : ℝ), fun _ _ ↦ add_comm _ _⟩ e =
      ∑ v : V, (G.degree v : ℝ) ^ 2 := by
  classical
  let f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ (G.degree u : ℝ) + (G.degree v : ℝ), fun _ _ ↦ add_comm _ _⟩
  have hdouble :
      2 * (∑ e ∈ G.edgeFinset, f e) = ∑ d : G.Dart, f d.edge := by
    rw [Finset.mul_sum]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset G.Dart)) (t := G.edgeFinset) (g := Dart.edge)
      (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem) (fun d ↦ f d.edge)
    rw [← hfib]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hconst :
        ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), f d.edge =
          ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), f e :=
      Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul,
      G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he), Nat.cast_ofNat]
  have hdart_symm :
      ∑ d : G.Dart, (G.degree d.snd : ℝ) = ∑ d : G.Dart, (G.degree d.fst : ℝ) :=
    Fintype.sum_equiv (Equiv.ofBijective Dart.symm
      ⟨fun d₁ d₂ h ↦ by rw [← Dart.symm_symm d₁, ← Dart.symm_symm d₂, h],
        fun d ↦ ⟨d.symm, Dart.symm_symm d⟩⟩) _ _ fun _ ↦ rfl
  have hdart_fst :
      ∑ d : G.Dart, (G.degree d.fst : ℝ) = ∑ v : V, (G.degree v : ℝ) ^ 2 := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset G.Dart)) (t := (Finset.univ : Finset V))
      (g := fun d : G.Dart ↦ d.fst)
      (fun _ _ ↦ Finset.mem_univ _) (fun d ↦ (G.degree d.fst : ℝ))
    rw [← hfib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hconst :
        ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), (G.degree d.fst : ℝ) =
          ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), (G.degree v : ℝ) :=
      Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, G.dart_fst_fiber_card_eq_degree v, sq]
  have hdart_split :
      ∑ d : G.Dart, f d.edge =
        (∑ d : G.Dart, (G.degree d.fst : ℝ)) + ∑ d : G.Dart, (G.degree d.snd : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rfl
  linarith

/-- Double-counting identity for the sum of Forman–Ricci curvatures over all edges of a finite
simple graph:
`∑ e ∈ G.edgeFinset, G.frcCurvature e = 4 * |E(G)| - ∑ v : V, (G.degree v)^2`. -/
theorem sum_frcCurvature_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset, G.frcCurvature e =
      4 * (G.edgeFinset.card : ℝ) - ∑ v : V, (G.degree v : ℝ) ^ 2 := by
  let f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ (G.degree u : ℝ) + (G.degree v : ℝ), fun _ _ ↦ add_comm _ _⟩
  have hterm : ∀ e ∈ G.edgeFinset, G.frcCurvature e = 4 - f e := fun e _ ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      rw [G.frcCurvature_mk u v]
      change 4 - (G.degree u : ℝ) - (G.degree v : ℝ) =
        4 - ((G.degree u : ℝ) + (G.degree v : ℝ))
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_comm, sum_edgeFinset_degree_sum_eq_sum_sq G]

/-- Cauchy–Schwarz upper bound on the total Forman–Ricci curvature of a finite simple graph on a
nonempty vertex set:
`∑ e ∈ G.edgeFinset, G.frcCurvature e ≤ 2 * |E(G)| * (2 - G.avgDegree)`. -/
theorem sum_frcCurvature_le [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset, G.frcCurvature e ≤
      2 * (G.edgeFinset.card : ℝ) * (2 - G.avgDegree) := by
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
    (fun v ↦ (G.degree v : ℝ)) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcs
  have hdeg_sum : ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hdeg_sum] at hcs
  have hsq_lb :
      (2 * (G.edgeFinset.card : ℝ)) ^ 2 / (Fintype.card V : ℝ) ≤
        ∑ v : V, (G.degree v : ℝ) ^ 2 := by
    rw [div_le_iff₀ hV_pos]
    linarith
  rw [sum_frcCurvature_eq G, avgDegree_eq_two_mul_card_edges_div G]
  have hEq :
      4 * (G.edgeFinset.card : ℝ) - (2 * (G.edgeFinset.card : ℝ)) ^ 2 / (Fintype.card V : ℝ) =
        2 * (G.edgeFinset.card : ℝ) *
          (2 - 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) := by
    ring
  linarith

/-- On a finite simple graph with nonempty vertex set and at least one edge, the average
Forman–Ricci curvature satisfies `avgFormanRicci G ≤ 4 - 2 * G.avgDegree`. -/
theorem avgFormanRicci_le_four_sub_two_mul_avgDegree [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : 0 < G.edgeFinset.card) :
    avgFormanRicci G ≤ 4 - 2 * G.avgDegree := by
  have hE_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hE
  rw [avgFormanRicci_eq_div G, div_le_iff₀ hE_pos]
  calc
    ∑ e ∈ G.edgeFinset, G.frcCurvature e
        ≤ 2 * (G.edgeFinset.card : ℝ) * (2 - G.avgDegree) := sum_frcCurvature_le G
    _ = (4 - 2 * G.avgDegree) * (G.edgeFinset.card : ℝ) := by ring

/-- Every finite combinatorial graph on a nonempty vertex set with average vertex degree strictly
greater than `2` has strictly negative average Forman–Ricci curvature. -/
theorem avgFormanRicci_neg_of_two_lt_avgDegree [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (havg : 2 < G.avgDegree) :
    avgFormanRicci G < 0 := by
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hE_pos_real : (0 : ℝ) < (G.edgeFinset.card : ℝ) := by
    have hhand := avgDegree_eq_two_mul_card_edges_div G
    have hmul : 2 * (Fintype.card V : ℝ) < 2 * (G.edgeFinset.card : ℝ) := by
      rw [hhand, lt_div_iff₀ hV_pos] at havg
      linarith
    linarith
  have hE : 0 < G.edgeFinset.card := Nat.cast_pos.mp hE_pos_real
  have hle := avgFormanRicci_le_four_sub_two_mul_avgDegree G hE
  linarith

/-- On a `d`-regular finite simple graph with nonempty vertex set and `0 < d`, every edge has
Forman–Ricci curvature `4 - 2 d`, and hence `avgFormanRicci G = 4 - 2 * d`. -/
theorem avgFormanRicci_of_isRegularOfDegree [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d) :
    avgFormanRicci G = 4 - 2 * (d : ℝ) := by
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdeg_sum : (2 : ℝ) * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
    have h1 : ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have h2 : ∑ v : V, (G.degree v : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
      simp [hreg.degree_eq]
    linarith
  have hE_ne : (G.edgeFinset.card : ℝ) ≠ 0 := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hprod : (0 : ℝ) < (Fintype.card V : ℝ) * (d : ℝ) := mul_pos hV_pos hd_pos
    linarith
  have hconst : ∀ e ∈ G.edgeFinset, G.frcCurvature e = 4 - 2 * (d : ℝ) := fun e _ ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      rw [G.frcCurvature_eq_formanRicciEdge, G.formanRicciEdge_of_isRegularOfDegree hreg u v]
      push_cast
      ring
  rw [avgFormanRicci_eq_div G, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hE_ne]

/-! #### Concrete Witnesses for Forman–Ricci Average Curvature -/

/-- On the complete graph `K_4`, the average vertex degree equals `3` (strictly exceeding `2`). -/
theorem avgDegree_top_fin_four : (⊤ : SimpleGraph (Fin 4)).avgDegree = 3 := by
  rw [avgDegree_top, Fintype.card_fin]
  norm_num

/-- On the complete graph `K_4`, the average Forman–Ricci curvature equals `-2`. -/
theorem avgFormanRicci_top_fin_four : avgFormanRicci (⊤ : SimpleGraph (Fin 4)) = -2 := by
  have hreg : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := by
    simpa [Fintype.card_fin] using (IsRegularOfDegree.top (V := Fin 4))
  rw [avgFormanRicci_of_isRegularOfDegree (⊤ : SimpleGraph (Fin 4)) (by decide : 0 < 3) hreg]
  norm_num

/-- On the triangle `K_3`, the average vertex degree equals `2`, showing sharpness of the strict
threshold `2 < G.avgDegree`. -/
theorem avgDegree_top_fin_three : (⊤ : SimpleGraph (Fin 3)).avgDegree = 2 := by
  rw [avgDegree_top, Fintype.card_fin]
  norm_num

/-- On the triangle `K_3`, the average Forman–Ricci curvature equals `0`, demonstrating sharpness of
`Papers.arxiv_2212_04406.avgFormanRicci_neg_of_two_lt_avgDegree`. -/
theorem avgFormanRicci_top_fin_three : avgFormanRicci (⊤ : SimpleGraph (Fin 3)) = 0 := by
  have hreg : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := by
    simpa [Fintype.card_fin] using (IsRegularOfDegree.top (V := Fin 3))
  rw [avgFormanRicci_of_isRegularOfDegree (⊤ : SimpleGraph (Fin 3)) (by decide : 0 < 2) hreg]
  norm_num

/-- On the star graph `K_{1,4}` on `Fin 5`, the average vertex degree equals `8 / 5` (strictly less
than `2`). -/
theorem avgDegree_starGraph_fin_five : (starGraph (0 : Fin 5)).avgDegree = 8 / 5 := by
  rw [avgDegree_def, Fintype.card_fin, Fin.sum_univ_five]
  have h0 : (starGraph (0 : Fin 5)).degree 0 = 4 := by
    rw [degree_starGraph_center, Fintype.card_fin]
  have h1 : (starGraph (0 : Fin 5)).degree 1 = 1 :=
    degree_starGraph_of_ne_center (by decide)
  have h2 : (starGraph (0 : Fin 5)).degree 2 = 1 :=
    degree_starGraph_of_ne_center (by decide)
  have h3 : (starGraph (0 : Fin 5)).degree 3 = 1 :=
    degree_starGraph_of_ne_center (by decide)
  have h4 : (starGraph (0 : Fin 5)).degree 4 = 1 :=
    degree_starGraph_of_ne_center (by decide)
  rw [h0, h1, h2, h3, h4]
  norm_num

/-- On the star graph `K_{1,4}` on `Fin 5`, the average Forman–Ricci curvature equals `-1 < 0`
even though its average degree is `8 / 5 < 2`, showing that `2 < G.avgDegree` is sufficient but
not necessary for negative average Forman–Ricci curvature. -/
theorem avgFormanRicci_starGraph_fin_five : avgFormanRicci (starGraph (0 : Fin 5)) = -1 := by
  have h0 : (starGraph (0 : Fin 5)).degree 0 = 4 := by
    rw [degree_starGraph_center, Fintype.card_fin]
  have h1 : (starGraph (0 : Fin 5)).degree 1 = 1 :=
    degree_starGraph_of_ne_center (by decide)
  have h2 : (starGraph (0 : Fin 5)).degree 2 = 1 :=
    degree_starGraph_of_ne_center (by decide)
  have h3 : (starGraph (0 : Fin 5)).degree 3 = 1 :=
    degree_starGraph_of_ne_center (by decide)
  have h4 : (starGraph (0 : Fin 5)).degree 4 = 1 :=
    degree_starGraph_of_ne_center (by decide)
  have hE : (starGraph (0 : Fin 5)).edgeFinset.card = 4 := by
    have hsum := (starGraph (0 : Fin 5)).sum_degrees_eq_twice_card_edges
    rw [Fin.sum_univ_five, h0, h1, h2, h3, h4] at hsum
    omega
  rw [avgFormanRicci_eq_div (starGraph (0 : Fin 5)),
    sum_frcCurvature_eq (starGraph (0 : Fin 5)), Fin.sum_univ_five, h0, h1, h2, h3, h4, hE]
  norm_num

end FormanRicciAverage


/-! ### 2. Wolfram–Ricci Geodesic Ball Volume Expansions -/


open Asymptotics Filter MeasureTheory Real Set
open scoped Topology

section SpaceFormBallVolume

/-- Generalized sine `s_K(t)` of the constant-curvature `K` space form:
`sin(t √K) / √K` for `K > 0`, `sinh(t √(-K)) / √(-K)` for `K < 0`, and `t` for `K = 0`. -/
noncomputable def spaceFormSn (K t : ℝ) : ℝ :=
  if 0 < K then Real.sin (t * Real.sqrt K) / Real.sqrt K
  else if K < 0 then Real.sinh (t * Real.sqrt (-K)) / Real.sqrt (-K)
  else t

/-- Definitional expansion of `Papers.arxiv_2212_04406.spaceFormSn`. -/
lemma spaceFormSn_def (K t : ℝ) :
    spaceFormSn K t =
      if 0 < K then Real.sin (t * Real.sqrt K) / Real.sqrt K
      else if K < 0 then Real.sinh (t * Real.sqrt (-K)) / Real.sqrt (-K)
      else t := rfl

/-- Identification of `Papers.arxiv_2212_04406.spaceFormSn` with `TauCeti.curvatureSine`. -/
private lemma spaceFormSn_eq_curvatureSine (K t : ℝ) :
    spaceFormSn K t = TauCeti.curvatureSine K t := by
  rcases lt_trichotomy 0 K with hK | rfl | hK
  · rw [spaceFormSn_def, ite_eq_left hK, TauCeti.curvatureSine_of_pos hK, mul_comm]
  · simp [spaceFormSn_def]
  · rw [spaceFormSn_def, ite_eq_right hK.not_gt, ite_eq_left hK,
      TauCeti.curvatureSine_of_neg hK, mul_comm]

/-- For positive sectional curvature `K > 0`, `spaceFormSn K t = sin(t √K) / √K`. -/
@[simp, grind =]
lemma spaceFormSn_of_pos {K : ℝ} (hK : 0 < K) (t : ℝ) :
    spaceFormSn K t = Real.sin (t * Real.sqrt K) / Real.sqrt K := by
  rw [spaceFormSn_def, ite_eq_left hK]

/-- For negative sectional curvature `K < 0`, `spaceFormSn K t = sinh(t √(-K)) / √(-K)`. -/
@[simp, grind =]
lemma spaceFormSn_of_neg {K : ℝ} (hK : K < 0) (t : ℝ) :
    spaceFormSn K t = Real.sinh (t * Real.sqrt (-K)) / Real.sqrt (-K) := by
  rw [spaceFormSn_def, ite_eq_right hK.not_gt, ite_eq_left hK]

/-- For flat curvature `K = 0`, `spaceFormSn 0 t = t`. -/
@[simp, grind =]
lemma spaceFormSn_zero_left (t : ℝ) : spaceFormSn 0 t = t := by
  simp [spaceFormSn_def]

/-- At `t = 0`, `spaceFormSn K 0 = 0` for every curvature `K`. -/
@[simp, grind =]
lemma spaceFormSn_zero_right (K : ℝ) : spaceFormSn K 0 = 0 := by
  rw [spaceFormSn_eq_curvatureSine, TauCeti.curvatureSine_zero_right]

/-- The generalized sine `spaceFormSn K` is continuous on `ℝ`. -/
lemma continuous_spaceFormSn (K : ℝ) : Continuous (spaceFormSn K) := by
  have heq : spaceFormSn K = TauCeti.curvatureSine K :=
    funext (spaceFormSn_eq_curvatureSine K)
  rw [heq]
  exact (TauCeti.contDiff_curvatureSine K).continuous

/-- Derivative of `spaceFormSn K` is `TauCeti.curvatureCosine K`. -/
private lemma hasDerivAt_spaceFormSn (K t : ℝ) :
    HasDerivAt (spaceFormSn K) (TauCeti.curvatureCosine K t) t := by
  have heq : spaceFormSn K = TauCeti.curvatureSine K :=
    funext (spaceFormSn_eq_curvatureSine K)
  rw [heq]
  exact TauCeti.hasDerivAt_curvatureSine K t

/-- In dimension `3`, the Euclidean unit-ball volume equals `4 π / 3`. -/
@[simp, grind =]
theorem unitBallVolume_three : Metric.unitBallVolume 3 = 4 * Real.pi / 3 := by
  rw [Metric.unitBallVolume_def, Nat.cast_ofNat]
  have hG1 : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 2 : ℝ) * Real.Gamma (3 / 2) :=
    Real.Gamma_add_one (by norm_num)
  have hG2 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num]
    exact Real.Gamma_add_one (by norm_num)
  have hpi : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hG1, hG2, Real.Gamma_one_half_eq, hpi]
  have hsq : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hsq]
  ring

/-- Exact volume `V_{d,K}(r) = d ω_d ∫_0^r s_K(t)^{d - 1} dt` of a geodesic ball of radius `r` in
the `d`-dimensional constant-curvature space form of sectional curvature `K`. -/
noncomputable def spaceFormBallVolume (d : ℕ) (K r : ℝ) : ℝ :=
  Metric.unitBallVolume d * (d : ℝ) * ∫ t in (0 : ℝ)..r, (spaceFormSn K t) ^ (d - 1)

/-- Definitional expansion of `Papers.arxiv_2212_04406.spaceFormBallVolume`. -/
lemma spaceFormBallVolume_def (d : ℕ) (K r : ℝ) :
    spaceFormBallVolume d K r =
      Metric.unitBallVolume d * (d : ℝ) * ∫ t in (0 : ℝ)..r, (spaceFormSn K t) ^ (d - 1) := rfl

/-- At radius `r = 0`, `spaceFormBallVolume d K 0 = 0`. -/
@[simp, grind =]
lemma spaceFormBallVolume_zero_radius (d : ℕ) (K : ℝ) :
    spaceFormBallVolume d K 0 = 0 := by
  simp [spaceFormBallVolume_def]

/-- In flat Euclidean space (`K = 0`) of dimension `d ≥ 1`,
`spaceFormBallVolume d 0 r = ω_d r^d`. -/
@[simp, grind =]
theorem spaceFormBallVolume_zero {d : ℕ} (hd : 1 ≤ d) (r : ℝ) :
    spaceFormBallVolume d 0 r = Metric.unitBallVolume d * r ^ d := by
  rw [spaceFormBallVolume_def]
  simp only [spaceFormSn_zero_left, integral_pow, zero_pow (Nat.succ_ne_zero (d - 1)), sub_zero]
  have hd_sub : d - 1 + 1 = d := Nat.sub_add_cancel hd
  have hd_cast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hd_sub
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  rw [hd_sub, hd_cast]
  field_simp [hd_ne]

/-- For flat space `K = 0`, dimension `d ≥ 1`, and radius `r ≥ 0`, `spaceFormBallVolume d 0 r`
equals the real Lebesgue volume of `Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r`. -/
theorem spaceFormBallVolume_zero_eq_volume_euclideanSpace {d : ℕ} (hd : 1 ≤ d) {r : ℝ}
    (hr : 0 ≤ r) :
    spaceFormBallVolume d 0 r =
      (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal := by
  rw [spaceFormBallVolume_zero hd]
  rcases hr.eq_or_lt with rfl | hrpos
  · rw [zero_pow (Nat.pos_iff_ne_zero.mp hd), mul_zero, Metric.ball_eq_empty.mpr le_rfl,
      measure_empty, ENNReal.toReal_zero]
  · rw [← Measure.real_def, Metric.volume_real_ball_euclideanSpace_of_pos d hrpos]

/-- Exact 2D spherical cap area (`K > 0`):
`spaceFormBallVolume 2 K r = 2 π (1 - cos(r √K)) / K`. -/
theorem spaceFormBallVolume_two_of_pos {K : ℝ} (hK : 0 < K) (r : ℝ) :
    spaceFormBallVolume 2 K r = 2 * Real.pi * (1 - Real.cos (r * Real.sqrt K)) / K := by
  rw [spaceFormBallVolume_def, Metric.unitBallVolume_two]
  have hsq_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hsq_ne : Real.sqrt K ≠ 0 := hsq_pos.ne'
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) r,
      HasDerivAt (fun x ↦ -Real.cos (x * Real.sqrt K) / K) ((spaceFormSn K t) ^ (2 - 1)) t := by
    intro t _
    simp only [Nat.reduceSub, pow_one, spaceFormSn_of_pos hK]
    have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.sqrt K) (Real.sqrt K) t := by
      simpa using (hasDerivAt_id t).mul_const (Real.sqrt K)
    have h2 : HasDerivAt (fun x : ℝ ↦ -Real.cos (x * Real.sqrt K))
        (Real.sin (t * Real.sqrt K) * Real.sqrt K) t := by
      simpa [neg_neg] using h1.cos.fun_neg
    refine (h2.div_const K).congr_deriv ?_
    have hsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK.le
    field_simp [hK.ne', hsq_ne]
    rw [hsq]
    ring
  have hint : IntervalIntegrable (fun t ↦ (spaceFormSn K t) ^ (2 - 1)) volume 0 r :=
    ((continuous_spaceFormSn K).pow (2 - 1)).intervalIntegrable 0 r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [zero_mul, Real.cos_zero]
  push_cast
  ring

/-- Exact 2D Euclidean disc area (`K = 0`): `spaceFormBallVolume 2 0 r = π r^2`. -/
theorem spaceFormBallVolume_two_zero (r : ℝ) :
    spaceFormBallVolume 2 0 r = Real.pi * r ^ 2 := by
  rw [spaceFormBallVolume_zero (by decide : 1 ≤ 2), Metric.unitBallVolume_two]

/-- Exact 2D hyperbolic disc area (`K < 0`):
`spaceFormBallVolume 2 K r = 2 π (cosh(r √(-K)) - 1) / (-K)`. -/
theorem spaceFormBallVolume_two_of_neg {K : ℝ} (hK : K < 0) (r : ℝ) :
    spaceFormBallVolume 2 K r = 2 * Real.pi * (Real.cosh (r * Real.sqrt (-K)) - 1) / (-K) := by
  rw [spaceFormBallVolume_def, Metric.unitBallVolume_two]
  have hneg_pos : 0 < -K := neg_pos.mpr hK
  have hsq_ne : Real.sqrt (-K) ≠ 0 := (Real.sqrt_pos.mpr hneg_pos).ne'
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) r,
      HasDerivAt (fun x ↦ Real.cosh (x * Real.sqrt (-K)) / (-K))
        ((spaceFormSn K t) ^ (2 - 1)) t := by
    intro t _
    simp only [Nat.reduceSub, pow_one, spaceFormSn_of_neg hK]
    have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.sqrt (-K)) (Real.sqrt (-K)) t := by
      simpa using (hasDerivAt_id t).mul_const (Real.sqrt (-K))
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.cosh (x * Real.sqrt (-K)))
        (Real.sinh (t * Real.sqrt (-K)) * Real.sqrt (-K)) t := h1.cosh
    refine (h2.div_const (-K)).congr_deriv ?_
    have hsq : Real.sqrt (-K) ^ 2 = -K := Real.sq_sqrt hneg_pos.le
    field_simp [hK.ne, hsq_ne]
    rw [hsq]
    ring
  have hint : IntervalIntegrable (fun t ↦ (spaceFormSn K t) ^ (2 - 1)) volume 0 r :=
    ((continuous_spaceFormSn K).pow (2 - 1)).intervalIntegrable 0 r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [zero_mul, Real.cosh_zero]
  push_cast
  ring

/-! #### General `d`-Dimensional Asymptotic Expansion (Eq. (16)) -/

/-- First-order ratio limit `spaceFormSn K t / t → 1` as `t → 0^+`. -/
private lemma tendsto_spaceFormSn_div_right (K : ℝ) :
    Tendsto (fun t : ℝ ↦ spaceFormSn K t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun t (ht : 0 < t) ↦ ht.ne'
  have h1 := (TauCeti.tendsto_curvatureSine_div_zero K).mono_left (nhdsWithin_mono 0 hsub)
  exact h1.congr fun t ↦ by rw [spaceFormSn_eq_curvatureSine]

/-- Second-order cosine limit `(curvatureCosine K t - 1) / t^2 → -K / 2` as `t → 0^+`. -/
private lemma tendsto_curvatureCosine_sub_one_div_sq (K : ℝ) :
    Tendsto (fun t : ℝ ↦ (TauCeti.curvatureCosine K t - 1) / t ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-K / 2)) := by
  have hlim1 :
      Tendsto (fun t : ℝ ↦ (-K * spaceFormSn K t) / (2 * t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-K / 2)) := by
    have hmul := (tendsto_const_nhds (x := -K / 2)).mul (tendsto_spaceFormSn_div_right K)
    rw [mul_one] at hmul
    exact hmul.congr fun t ↦ by ring
  refine HasDerivAt.lhopital_zero_right_on_Ioo zero_lt_one
    (f := fun t ↦ TauCeti.curvatureCosine K t - 1)
    (f' := fun t ↦ -K * spaceFormSn K t)
    (g := fun t ↦ t ^ 2)
    (g' := fun t ↦ 2 * t)
    (fun t _ ↦ by
      rw [spaceFormSn_eq_curvatureSine]
      simpa using (TauCeti.hasDerivAt_curvatureCosine K t).sub_const (1 : ℝ))
    (fun t _ ↦ by simpa using hasDerivAt_pow 2 t)
    (fun t ht ↦ by have : 0 < t := ht.1; positivity)
    ?_ ?_ hlim1
  · have hcont : Continuous (fun t ↦ TauCeti.curvatureCosine K t - 1) :=
      (TauCeti.contDiff_curvatureCosine K).continuous.sub continuous_const
    simpa [TauCeti.curvatureCosine_zero_right] using
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · have hcont : Continuous (fun t : ℝ ↦ t ^ 2) := continuous_pow 2
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Third-order Taylor limit of the constant-curvature Jacobi sine `spaceFormSn K`:
`(spaceFormSn K t - t) / t^3 → -K / 6` as `t → 0^+`. -/
theorem tendsto_spaceFormSn_sub_div_cube (K : ℝ) :
    Tendsto (fun t : ℝ ↦ (spaceFormSn K t - t) / t ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-K / 6)) := by
  have hlim1 :
      Tendsto (fun t : ℝ ↦ (TauCeti.curvatureCosine K t - 1) / (3 * t ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-K / 6)) := by
    have h := (tendsto_curvatureCosine_sub_one_div_sq K).div_const 3
    have heq : -K / 2 / 3 = -K / 6 := by ring
    rw [heq] at h
    exact h.congr fun t ↦ by ring
  refine HasDerivAt.lhopital_zero_right_on_Ioo zero_lt_one
    (f := fun t ↦ spaceFormSn K t - t)
    (f' := fun t ↦ TauCeti.curvatureCosine K t - 1)
    (g := fun t ↦ t ^ 3)
    (g' := fun t ↦ 3 * t ^ 2)
    (fun t _ ↦ (hasDerivAt_spaceFormSn K t).sub (hasDerivAt_id t))
    (fun t _ ↦ by simpa using hasDerivAt_pow 3 t)
    (fun t ht ↦ by have : 0 < t := ht.1; positivity)
    ?_ ?_ hlim1
  · have hcont : Continuous (fun t ↦ spaceFormSn K t - t) :=
      (continuous_spaceFormSn K).sub continuous_id
    simpa [spaceFormSn_zero_right] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · have hcont : Continuous (fun t : ℝ ↦ t ^ 3) := continuous_pow 3
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Pointwise power limit: `((spaceFormSn K t)^{m} - t^{m}) / t^{m + 2} → -(m : ℝ) * K / 6`
as `t → 0^+`. -/
private lemma tendsto_spaceFormSn_pow_sub_div_pow (m : ℕ) (K : ℝ) :
    Tendsto (fun t : ℝ ↦ ((spaceFormSn K t) ^ m - t ^ m) / t ^ (m + 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-((m : ℝ) * K) / 6)) := by
  have hsn_div := tendsto_spaceFormSn_div_right K
  have hsum :
      Tendsto (fun t : ℝ ↦ ∑ k ∈ Finset.range m, (spaceFormSn K t / t) ^ k)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (m : ℝ)) := by
    induction m with
    | zero => simp
    | succ k ih =>
      have hterm : Tendsto (fun t : ℝ ↦ (spaceFormSn K t / t) ^ k)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        simpa only [one_pow] using hsn_div.pow k
      have hadd := ih.add hterm
      have hcast : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast] at hadd
      exact hadd.congr fun t ↦ (Finset.sum_range_succ _ k).symm
  have hprod := (tendsto_spaceFormSn_sub_div_cube K).mul hsum
  have hval : (-K / 6) * (m : ℝ) = -((m : ℝ) * K) / 6 := by ring
  rw [hval] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have ht_ne : t ≠ 0 := ht.ne'
  have hgeom :
      (spaceFormSn K t / t - 1) * (∑ k ∈ Finset.range m, (spaceFormSn K t / t) ^ k) =
        (spaceFormSn K t / t) ^ m - 1 := by
    rw [mul_comm]
    exact geom_sum_mul (spaceFormSn K t / t) m
  have hlhs :
      (spaceFormSn K t - t) / t ^ 3 * (∑ k ∈ Finset.range m, (spaceFormSn K t / t) ^ k) =
        ((spaceFormSn K t / t - 1) *
          (∑ k ∈ Finset.range m, (spaceFormSn K t / t) ^ k)) / t ^ 2 := by
    field_simp [ht_ne]
  rw [hlhs, hgeom, div_pow, sub_div, div_div, ← pow_add, sub_div]
  field_simp [ht_ne]
  rw [pow_add]
  ring

/-- General `d`-dimensional second-order Taylor expansion of the geodesic ball volume in a
constant-curvature space form of sectional curvature `K` and scalar curvature `R = d (d - 1) K`:
`(spaceFormBallVolume d K r / (ω_d r^d) - 1) / r^2 → -(d (d - 1) K) / (6 (d + 2))` as `r → 0^+`.
-/
theorem tendsto_spaceFormBallVolume_second_order {d : ℕ} (hd : 1 ≤ d) (K : ℝ) :
    Tendsto
      (fun r : ℝ ↦
        (spaceFormBallVolume d K r / (Metric.unitBallVolume d * r ^ d) - 1) / r ^ 2)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-((d : ℝ) * ((d : ℝ) - 1) * K) / (6 * ((d : ℝ) + 2)))) := by
  let g : ℝ → ℝ := fun t ↦ (spaceFormSn K t) ^ (d - 1) - t ^ (d - 1)
  have hcont_g : Continuous g :=
    ((continuous_spaceFormSn K).pow (d - 1)).sub (continuous_pow (d - 1))
  let F : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, g t
  have hF_deriv : ∀ r : ℝ, HasDerivAt F (g r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right (hcont_g.intervalIntegrable 0 r)
      (hcont_g.stronglyMeasurableAtFilter volume (nhds r)) hcont_g.continuousAt
  have hF_zero : F 0 = 0 := intervalIntegral.integral_same
  have hF_cont : Continuous F := fun_continuous_of_hasDerivAt hF_deriv
  have hlim_deriv :
      Tendsto (fun r : ℝ ↦ g r / (((d + 2 : ℕ) : ℝ) * r ^ (d + 1)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-(((d - 1 : ℕ) : ℝ) * K) / (6 * ((d : ℝ) + 2)))) := by
    have hpow := (tendsto_spaceFormSn_pow_sub_div_pow (d - 1) K).div_const ((d : ℝ) + 2)
    rw [div_div] at hpow
    refine hpow.congr fun r ↦ ?_
    have hexp : d - 1 + 2 = d + 1 := by omega
    have hcast : ((d + 2 : ℕ) : ℝ) = (d : ℝ) + 2 := by push_cast; ring
    rw [hexp, hcast, div_div, mul_comm (r ^ (d + 1))]
  have hF_lim :
      Tendsto (fun r : ℝ ↦ F r / r ^ (d + 2))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-(((d - 1 : ℕ) : ℝ) * K) / (6 * ((d : ℝ) + 2)))) := by
    refine HasDerivAt.lhopital_zero_right_on_Ioo zero_lt_one
      (f := F) (f' := g) (g := fun r : ℝ ↦ r ^ (d + 2))
      (g' := fun r : ℝ ↦ ((d + 2 : ℕ) : ℝ) * r ^ (d + 1))
      (fun r _ ↦ hF_deriv r)
      (fun r _ ↦ by
        simpa [Nat.add_sub_cancel] using hasDerivAt_pow (d + 2) r)
      (fun r hr ↦ by have : 0 < r := hr.1; positivity)
      ?_ ?_ hlim_deriv
    · simpa [hF_zero] using (hF_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    · have hcont : Continuous (fun r : ℝ ↦ r ^ (d + 2)) := continuous_pow (d + 2)
      simpa [zero_pow (Nat.succ_ne_zero (d + 1))] using
        (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmul := (tendsto_const_nhds (x := (d : ℝ))).mul hF_lim
  have hval :
      (d : ℝ) * (-(((d - 1 : ℕ) : ℝ) * K) / (6 * ((d : ℝ) + 2))) =
        -((d : ℝ) * ((d : ℝ) - 1) * K) / (6 * ((d : ℝ) + 2)) := by
    rw [Nat.cast_sub hd, Nat.cast_one]
    ring
  rw [hval] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hr_ne : r ≠ 0 := hr.ne'
  have hω_ne : Metric.unitBallVolume d ≠ 0 := Metric.unitBallVolume_ne_zero d
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  have hint_sub :
      F r = (∫ t in (0 : ℝ)..r, (spaceFormSn K t) ^ (d - 1)) - r ^ d / (d : ℝ) := by
    have h1 : IntervalIntegrable (fun t ↦ (spaceFormSn K t) ^ (d - 1)) volume 0 r :=
      ((continuous_spaceFormSn K).pow (d - 1)).intervalIntegrable 0 r
    have h2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (d - 1)) volume 0 r :=
      (continuous_pow (d - 1)).intervalIntegrable 0 r
    rw [show F r = ∫ t in (0 : ℝ)..r, ((spaceFormSn K t) ^ (d - 1) - t ^ (d - 1)) from rfl,
      intervalIntegral.integral_sub h1 h2, integral_pow,
      zero_pow (Nat.succ_ne_zero (d - 1)), sub_zero]
    have hd_sub : d - 1 + 1 = d := Nat.sub_add_cancel hd
    have hd_cast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hd_sub
    rw [hd_sub, hd_cast]
  rw [spaceFormBallVolume_def, hint_sub]
  have hpow_add : r ^ (d + 2) = r ^ d * r ^ 2 := pow_add r d 2
  rw [hpow_add]
  field_simp [hω_ne, hd_ne, hr_ne]
where
  fun_continuous_of_hasDerivAt {F F' : ℝ → ℝ} (h : ∀ r, HasDerivAt F (F' r) r) :
      Continuous F :=
    continuous_iff_continuousAt.mpr fun r ↦ (h r).continuousAt

/-- Little-`o` asymptotic form of the general `d`-dimensional geodesic ball volume expansion:
`spaceFormBallVolume d K r / (ω_d r^d) - (1 - (d (d - 1) K) / (6 (d + 2)) * r^2) = o(r^2)` as
`r → 0^+`. -/
theorem isLittleO_spaceFormBallVolume_second_order {d : ℕ} (hd : 1 ≤ d) (K : ℝ) :
    (fun r : ℝ ↦
      spaceFormBallVolume d K r / (Metric.unitBallVolume d * r ^ d) -
        (1 - ((d : ℝ) * ((d : ℝ) - 1) * K) / (6 * ((d : ℝ) + 2)) * r ^ 2))
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun r : ℝ ↦ r ^ 2) := by
  refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) hr0
    exact absurd hr0 (pow_pos hr 2).ne'
  · have hsub := (tendsto_spaceFormBallVolume_second_order hd K).sub_const
      (-((d : ℝ) * ((d : ℝ) - 1) * K) / (6 * ((d : ℝ) + 2)))
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hr_ne : r ≠ 0 := hr.ne'
    field_simp [hr_ne]
    ring

/-! #### 2D Specialization (Repaired Eq. (17)) and Erratum 3 Disproof -/

/-- Repaired 2D Wolfram–Ricci geodesic disc area expansion (`d = 2`, scalar curvature `R = 2 K`,
so `R / (6 (d + 2)) = K / 12`):
`(spaceFormBallVolume 2 K r / (π r^2) - 1) / r^2 → -K / 12` as `r → 0^+`. -/
theorem tendsto_spaceFormBallVolume_two_second_order (K : ℝ) :
    Tendsto
      (fun r : ℝ ↦ (spaceFormBallVolume 2 K r / (Real.pi * r ^ 2) - 1) / r ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-K / 12)) := by
  have h := tendsto_spaceFormBallVolume_second_order (d := 2) (by decide) K
  rw [Metric.unitBallVolume_two] at h
  have hval : -((2 : ℝ) * ((2 : ℝ) - 1) * K) / (6 * ((2 : ℝ) + 2)) = -K / 12 := by ring
  simpa only [Nat.cast_ofNat, hval] using h

/-- Disproof of the `-K / 48` 2D ball-area expansion coefficient: for every nonzero sectional
curvature `K ≠ 0`, the exact `d = 2, R = 2 K` coefficient `-K / 12` differs from `-K / 48`, and the
normalized 2D geodesic disc area ratio does not tend to `-K / 48` as `r → 0^+`. -/
theorem erratum_wolfram_ricci_2d_coeff_false {K : ℝ} (hK : K ≠ 0) :
    -((2 : ℝ) * ((2 : ℝ) - 1) * K) / (6 * ((2 : ℝ) + 2)) ≠ -K / 48 ∧
      ¬ Tendsto
          (fun r : ℝ ↦ (spaceFormBallVolume 2 K r / (Real.pi * r ^ 2) - 1) / r ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-K / 48)) := by
  have hne : -K / 12 ≠ -K / 48 := by
    intro h
    apply hK
    linarith
  refine ⟨?_, ?_⟩
  · have hval : -((2 : ℝ) * ((2 : ℝ) - 1) * K) / (6 * ((2 : ℝ) + 2)) = -K / 12 := by ring
    rwa [hval]
  · intro hfalse
    have htrue := tendsto_spaceFormBallVolume_two_second_order K
    exact hne (tendsto_nhds_unique htrue hfalse)

/-- Unit 2-sphere witness (`K = 1`) for Erratum 3: the normalized spherical cap area ratio tends
to `-1 / 12`, not `-1 / 48`. -/
theorem erratum_wolfram_ricci_unit_sphere_false :
    ¬ Tendsto
        (fun r : ℝ ↦ (spaceFormBallVolume 2 1 r / (Real.pi * r ^ 2) - 1) / r ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 : ℝ) / 48)) :=
  (erratum_wolfram_ricci_2d_coeff_false one_ne_zero).2

end SpaceFormBallVolume

end Papers.arxiv_2212_04406

end
