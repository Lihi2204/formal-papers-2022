module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Łącki, Vahab Mirrokni, Christian
   Sohler, "Constant Approximation for Normalized Modularity and Associations Clustering",
   arXiv:2212.14334, https://arxiv.org/abs/2212.14334. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14334.Defs
public import Papers.arxiv_2212_14334.BasicProperties
public import Cslib.Algorithms.Lean.TimeM
public import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite and Star Reductions

This module formalizes the bipartite and star structural reductions in Section 3 (`sec:alg`) of
Jakub Łącki, Vahab Mirrokni, and Christian Sohler, *Constant Approximation for Normalized
Modularity and Associations Clustering* (`arXiv:2212.14334`):

- Lemma `lem:bipartite` (`main.tex:336-346`, proof `main.tex:701-729`): randomized linear-time
  reduction to an oriented bipartite subgraph preserving `Q_w^0(Opt)` within a factor of `1/4`
  in expectation.
- Lemma `lem:choosec` (`main.tex:370-404`): greedy star cluster on a single-`S`-vertex connected
  bipartite graph.
- Corollary `cor:boundweight` (`main.tex:408-421`): weight-bounding reduction for clusters with
  `|C ∩ S| = 1`.
- Lemma `lem:splitcluster` (`main.tex:425-462`): splitting reduction for clusters with
  `|C ∩ S| > 1`.
- Lemma `lem:stars` (`main.tex:357-366`, proof `main.tex:468-486`): reduction from an arbitrary
  clustering of an oriented bipartite graph to a restricted star partial clustering losing at most
  a factor of `1/7`.
-/

public section

namespace Papers.arxiv_2212_14334

open Finset SimpleGraph Cslib.Algorithms.Lean

section FiniteExpectation

/-- Real-valued expectation of a function under a `PMF` over a finite type. -/
noncomputable def pmfExpect {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑ a : α, (μ a).toReal * f a

/-- Explicit sum formula for `pmfExpect`. -/
lemma pmfExpect_eq {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) :
    pmfExpect μ f = ∑ a : α, (μ a).toReal * f a := by rfl

/-- Monotonicity of `pmfExpect`. -/
lemma pmfExpect_mono {α : Type*} [Fintype α] (μ : PMF α) {f g : α → ℝ}
    (h : ∀ a, f a ≤ g a) : pmfExpect μ f ≤ pmfExpect μ g := by
  rw [pmfExpect_eq, pmfExpect_eq]
  exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

/-- Sum of probabilities of a `PMF` over a finite type equals `1`. -/
lemma sum_pmf_toReal {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  have htsum : ∑' a : α, μ a = 1 := μ.tsum_coe
  rw [tsum_fintype] at htsum
  have hne : ∀ a ∈ (Finset.univ : Finset α), μ a ≠ ⊤ := fun a _ ↦ PMF.apply_ne_top μ a
  rw [← ENNReal.toReal_sum hne, htsum]
  simp

/-- Expectation of a constant equals that constant. -/
lemma pmfExpect_const {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) :
    pmfExpect μ (fun _ ↦ c) = c := by
  rw [pmfExpect_eq, ← Finset.sum_mul, sum_pmf_toReal, one_mul]

/-- Scaling linearity of `pmfExpect`. -/
lemma pmfExpect_const_mul {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfExpect μ (fun a ↦ c * f a) = c * pmfExpect μ f := by
  rw [pmfExpect_eq, pmfExpect_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- Finite-sum linearity of `pmfExpect`. -/
lemma pmfExpect_sum {α ι : Type*} [Fintype α] (μ : PMF α) (s : Finset ι)
    (f : ι → α → ℝ) :
    pmfExpect μ (fun a ↦ ∑ i ∈ s, f i a) = ∑ i ∈ s, pmfExpect μ (f i) := by
  simp_rw [pmfExpect_eq, Finset.mul_sum]
  exact Finset.sum_comm

/-- Pushforward expectation under `PMF.map` (reusing `Cslib.Probability.PMF.sum_map_mul`). -/
lemma pmfExpect_map {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (g : α → β) (f : β → ℝ) :
    pmfExpect (μ.map g) f = pmfExpect μ (fun a ↦ f (g a)) :=
  Cslib.Probability.PMF.sum_map_mul μ g f

/-- For the uniform `PMF` over a finite nonempty type, `pmfExpect` is the uniform average. -/
lemma pmfExpect_uniformOfFintype {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    pmfExpect (Cslib.Probability.PMF.uniformOfFintype α) f =
      (∑ a : α, f a) / (Fintype.card α : ℝ) := by
  rw [pmfExpect_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    div_eq_inv_mul]

end FiniteExpectation

section BipartiteGraphs

variable {V : Type*} [Fintype V]

/-- A graph `H` is bipartite with vertex bipartition `(S, T)` (`S ∪ T = V`, `S ∩ T = ∅`)
if every edge connects a vertex in `S` to a vertex in `T`. -/
def IsBipartiteSplit (H : SimpleGraph V) (S T : Finset V) : Prop :=
  Disjoint S T ∧ (∀ v : V, v ∈ S ∨ v ∈ T) ∧
    ∀ u v : V, H.Adj u v → (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)

omit [Fintype V] in
/-- Characterization of `IsBipartiteSplit`. -/
lemma isBipartiteSplit_iff (H : SimpleGraph V) (S T : Finset V) :
    IsBipartiteSplit H S T ↔
      Disjoint S T ∧ (∀ v : V, v ∈ S ∨ v ∈ T) ∧
        ∀ u v : V, H.Adj u v → (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S) := by rfl

/-- A weighted bipartite graph `H = ((S, T), E, w)` is weight-oriented if every edge `(s, t)` with
`s ∈ S` and `t ∈ T` satisfies `w(s) ≥ w(t)`. -/
def IsOrientedBipartite (H : SimpleGraph V) (w : V → ℝ) (S T : Finset V) : Prop :=
  IsBipartiteSplit H S T ∧ ∀ s ∈ S, ∀ t ∈ T, H.Adj s t → w t ≤ w s

omit [Fintype V] in
/-- Characterization of `IsOrientedBipartite`. -/
lemma isOrientedBipartite_iff (H : SimpleGraph V) (w : V → ℝ) (S T : Finset V) :
    IsOrientedBipartite H w S T ↔
      IsBipartiteSplit H S T ∧ ∀ s ∈ S, ∀ t ∈ T, H.Adj s t → w t ≤ w s := by rfl

/-- Output of the randomized bipartite transformation: a subgraph `graph` together with its
vertex bipartition `(S, T)`. -/
@[ext]
structure BipartiteOutput (V : Type*) where
  /-- The bipartite subgraph `H`. -/
  graph : SimpleGraph V
  /-- The heavy side `S` of the bipartition. -/
  S : Finset V
  /-- The light side `T` of the bipartition. -/
  T : Finset V

/-- Deterministic bipartite orientation induced by a 2-coloring `c : V → Bool` and side selector
`b : Bool`: `S = {v | c v = b}`, `T = {v | c v ≠ b}`, keeping edges `(s, t)` with `w(s) ≥ w(t)`. -/
noncomputable def orientedBipartiteOfColoring (G : SimpleGraph V) (w : V → ℝ)
    (c : V → Bool) (b : Bool) : BipartiteOutput V where
  graph :=
    { Adj := fun u v ↦ G.Adj u v ∧
        ((c u = b ∧ c v ≠ b ∧ w v ≤ w u) ∨ (c v = b ∧ c u ≠ b ∧ w u ≤ w v))
      symm := ⟨fun _ _ ⟨h, hst⟩ ↦ ⟨h.symm, hst.symm⟩⟩
      loopless := ⟨fun v ⟨h, _⟩ ↦ G.loopless.irrefl v h⟩ }
  S := Finset.univ.filter (fun v ↦ c v = b)
  T := Finset.univ.filter (fun v ↦ c v ≠ b)

/-- Linear-time `TimeM ℕ` wrapper for the randomized bipartite transformation of Lemma
`lem:bipartite` (`main.tex:336-346`): scans `|V|` vertices for random coloring, flips 1 coin to
choose `S`/`T`, and scans `|E|` edges to keep oriented cross-edges. -/
noncomputable def bipartiteRandomAlgM (G : SimpleGraph V) (w : V → ℝ)
    (cb : (V → Bool) × Bool) : TimeM ℕ (BipartiteOutput V) := do
  TimeM.tick (Fintype.card V + 1)
  TimeM.tick (edgeCard G)
  pure (orientedBipartiteOfColoring G w cb.1 cb.2)

/-- The return value of `bipartiteRandomAlgM` is `orientedBipartiteOfColoring`. -/
lemma ret_bipartiteRandomAlgM (G : SimpleGraph V) (w : V → ℝ) (cb : (V → Bool) × Bool) :
    (bipartiteRandomAlgM G w cb).ret = orientedBipartiteOfColoring G w cb.1 cb.2 := by
  simp [bipartiteRandomAlgM]

/-- `bipartiteRandomAlgM` runs in linear time `|V| + |E| + 1`. -/
lemma time_bipartiteRandomAlgM (G : SimpleGraph V) (w : V → ℝ) (cb : (V → Bool) × Bool) :
    (bipartiteRandomAlgM G w cb).time = Fintype.card V + edgeCard G + 1 := by
  simp [bipartiteRandomAlgM]
  omega

/-- The graph produced by `orientedBipartiteOfColoring` is a subgraph of `G`. -/
lemma orientedBipartiteOfColoring_le (G : SimpleGraph V) (w : V → ℝ) (c : V → Bool) (b : Bool) :
    (orientedBipartiteOfColoring G w c b).graph ≤ G :=
  fun _ _ h ↦ h.1

/-- `orientedBipartiteOfColoring` produces an oriented bipartite graph covering `V`. -/
lemma orientedBipartiteOfColoring_isOriented (G : SimpleGraph V) (w : V → ℝ)
    (c : V → Bool) (b : Bool) :
    IsOrientedBipartite (orientedBipartiteOfColoring G w c b).graph w
      (orientedBipartiteOfColoring G w c b).S (orientedBipartiteOfColoring G w c b).T := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hvS hvT
    simp only [orientedBipartiteOfColoring, Finset.mem_filter] at hvS hvT
    exact hvT.2 hvS.2
  · intro v
    by_cases h : c v = b
    · left; simp [orientedBipartiteOfColoring, h]
    · right; simp [orientedBipartiteOfColoring, h]
  · intro u v huv
    rcases huv.2 with ⟨hu, hv, _⟩ | ⟨hv, hu, _⟩
    · left; simp [orientedBipartiteOfColoring, hu, hv]
    · right; simp [orientedBipartiteOfColoring, hu, hv]
  · intro s hs t ht hst
    simp only [orientedBipartiteOfColoring, Finset.mem_filter] at hs ht
    rcases hst.2 with ⟨_, _, hw⟩ | ⟨ht', hs', _⟩
    · exact hw
    · exact absurd hs.2 hs'

/-- Exactly one quarter of all `(c, b) : (V → Bool) × Bool` satisfy `c u = b ∧ c v ≠ b` when
`u ≠ v`. -/
private lemma card_filter_good_coloring [DecidableEq V] {u v : V} (huv : u ≠ v) :
    4 * (Finset.univ.filter (fun cb : (V → Bool) × Bool ↦
      cb.1 u = cb.2 ∧ cb.1 v ≠ cb.2)).card =
      Fintype.card ((V → Bool) × Bool) := by
  let R := {x : V // x ≠ u ∧ x ≠ v}
  let e : (V → Bool) ≃ (Bool × Bool) × (R → Bool) :=
    { toFun := fun c ↦ ((c u, c v), fun x ↦ c x.1)
      invFun := fun p x ↦
        if hx : x = u then p.1.1
        else if hxv : x = v then p.1.2
        else p.2 ⟨x, hx, hxv⟩
      left_inv := fun c ↦ by
        funext x
        by_cases hxu : x = u
        · subst hxu; simp
        · by_cases hxv : x = v
          · subst hxv; simp [hxu]
          · simp [hxu, hxv]
      right_inv := fun ⟨⟨a₁, a₂⟩, f⟩ ↦ by
        ext
        · simp
        · simp [huv.symm]
        · rename_i x
          simp [x.2.1, x.2.2] }
  let Sgood := Finset.univ.filter (fun cb : (V → Bool) × Bool ↦ cb.1 u = cb.2 ∧ cb.1 v ≠ cb.2)
  have hbij : Sgood.card = Fintype.card ((R → Bool) × Bool) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨⟨c, b⟩, _⟩ ↦ ((fun x : R ↦ c x.1), b)
        invFun := fun ⟨f, b⟩ ↦
          ⟨(e.symm ((b, !b), f), b), by
            simp only [Sgood, Finset.mem_filter, Finset.mem_univ, true_and, e,
              Equiv.coe_fn_symm_mk]
            simp [huv.symm]⟩
        left_inv := fun ⟨⟨c, b⟩, hmem⟩ ↦ by
          simp only [Sgood, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          ext x
          · simp only [e, Equiv.coe_fn_symm_mk]
            by_cases hxu : x = u
            · simp only [hxu, ↓reduceDIte]
              exact hmem.1.symm
            · by_cases hxv : x = v
              · simp only [hxv, ↓reduceDIte]
                cases hb : b <;> cases hcv : c v <;> simp_all
              · simp [hxu, hxv]
          · rfl
        right_inv := fun ⟨f, b⟩ ↦ by
          ext x
          · simp [e, x.2.1, x.2.2]
          · rfl }
  have hcard_full : Fintype.card ((V → Bool) × Bool) =
      4 * Fintype.card ((R → Bool) × Bool) := by
    have h1 : Fintype.card (V → Bool) = Fintype.card ((Bool × Bool) × (R → Bool)) :=
      Fintype.card_congr e
    simp only [Fintype.card_prod, Fintype.card_bool] at h1 ⊢
    omega
  rw [hbij, hcard_full]

/-- For every edge `e ∈ G.edgeSet`, the probability that `e` survives in
`orientedBipartiteOfColoring G w cb.1 cb.2` under uniform `(cb : (V → Bool) × Bool)` is at least
`1/4`. -/
private lemma prob_edge_survives_ge_quarter [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (1 : ℝ) / 4 ≤
      pmfExpect (Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool))
        (fun cb ↦ by
          classical
          exact if e ∈ (orientedBipartiteOfColoring G w cb.1 cb.2).graph.edgeSet
            then (1 : ℝ) else 0) := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := he
    have hne : u ≠ v := G.ne_of_adj huv
    rw [pmfExpect_uniformOfFintype]
    have hcard_pos : (0 : ℝ) < (Fintype.card ((V → Bool) × Bool) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨(fun _ ↦ false, false)⟩
    rw [div_le_div_iff₀ (by norm_num) hcard_pos, one_mul]
    have hsurv : ∀ a b_v : V, a ≠ b_v → G.Adj a b_v → w b_v ≤ w a →
        (Fintype.card ((V → Bool) × Bool) : ℝ) ≤
          4 * ∑ cb : (V → Bool) × Bool,
            if s(a, b_v) ∈ (orientedBipartiteOfColoring G w cb.1 cb.2).graph.edgeSet
            then (1 : ℝ) else 0 := by
      intro a b_v hab hadj hwa
      let Sgood := Finset.univ.filter (fun cb : (V → Bool) × Bool ↦ cb.1 a = cb.2 ∧ cb.1 b_v ≠ cb.2)
      let Skeep := Finset.univ.filter (fun cb : (V → Bool) × Bool ↦
        s(a, b_v) ∈ (orientedBipartiteOfColoring G w cb.1 cb.2).graph.edgeSet)
      have hsub : Sgood ⊆ Skeep := by
        intro cb hcb
        obtain ⟨_, ha, hb⟩ := Finset.mem_filter.mp hcb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ cb, hadj, Or.inl ⟨ha, hb, hwa⟩⟩
      have hcard_le : Sgood.card ≤ Skeep.card := Finset.card_le_card hsub
      have hgood4 : 4 * Sgood.card = Fintype.card ((V → Bool) × Bool) := by
        convert card_filter_good_coloring hab
      have hsum_eq : (∑ cb : (V → Bool) × Bool,
          if s(a, b_v) ∈ (orientedBipartiteOfColoring G w cb.1 cb.2).graph.edgeSet
          then (1 : ℝ) else 0) = (Skeep.card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_eq]
      have hnat : Fintype.card ((V → Bool) × Bool) ≤ 4 * Skeep.card := by omega
      exact_mod_cast hnat
    have hgoal_eq : (∑ cb : (V → Bool) × Bool,
        (by classical
          exact if s(u, v) ∈ (orientedBipartiteOfColoring G w cb.1 cb.2).graph.edgeSet
            then (1 : ℝ) else 0)) * 4 =
        4 * ∑ cb : (V → Bool) × Bool,
          if s(u, v) ∈ (orientedBipartiteOfColoring G w cb.1 cb.2).graph.edgeSet
          then (1 : ℝ) else 0 := by
      rw [mul_comm]
    rw [hgoal_eq]
    rcases le_total (w v) (w u) with hle | hle
    · exact hsurv u v hne huv hle
    · have hswap : (∑ cb : (V → Bool) × Bool,
          if s(u, v) ∈ (orientedBipartiteOfColoring G w cb.1 cb.2).graph.edgeSet
          then (1 : ℝ) else 0) =
        ∑ cb : (V → Bool) × Bool,
          if s(v, u) ∈ (orientedBipartiteOfColoring G w cb.1 cb.2).graph.edgeSet
          then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun cb _ ↦ by simp [Sym2.eq_swap]
      rw [hswap]
      exact hsurv v u hne.symm huv.symm hle

/-- Lemma `lem:bipartite` (`main.tex:336-346`, proof `main.tex:701-729`):
the randomized linear-time algorithm `bipartiteRandomAlgM` outputs a bipartite subgraph
`H = ((S, T), E_H, w)` of `G` such that:
(i) `H ≤ G`, (ii) `S ∪ T = V` with `Disjoint S T`, (iii) every edge `(s, t) ∈ E_H` with `s ∈ S`
and `t ∈ T` has `w(s) ≥ w(t)`, (iv) `E[Q_w^0(Opt_H)] ≥ Q_w^0(Opt_G) / 4`, and
(v) runtime is `|V| + |E| + 1`. -/
theorem bipartiteRandom_guarantees [DecidableEq V] (G : SimpleGraph V)
    {w : V → ℝ} (hw : ∀ v, 0 < w v) :
    (∀ cb : (V → Bool) × Bool, (bipartiteRandomAlgM G w cb).ret.graph ≤ G) ∧
    (∀ cb : (V → Bool) × Bool,
      IsOrientedBipartite (bipartiteRandomAlgM G w cb).ret.graph w
        (bipartiteRandomAlgM G w cb).ret.S (bipartiteRandomAlgM G w cb).ret.T) ∧
    (optQuality G w 0 / 4 ≤
      pmfExpect (Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool))
        (fun cb ↦ optQuality (bipartiteRandomAlgM G w cb).ret.graph w 0)) ∧
    (∀ cb : (V → Bool) × Bool,
      (bipartiteRandomAlgM G w cb).time = Fintype.card V + edgeCard G + 1) := by
  classical
  refine ⟨fun cb ↦ by
      rw [ret_bipartiteRandomAlgM]
      exact orientedBipartiteOfColoring_le G w cb.1 cb.2,
    fun cb ↦ by
      rw [ret_bipartiteRandomAlgM]
      exact orientedBipartiteOfColoring_isOriented G w cb.1 cb.2,
    ?_, fun cb ↦ time_bipartiteRandomAlgM G w cb⟩
  obtain ⟨𝒞opt, hopt⟩ := exists_optClustering G w 0
  let μ : PMF ((V → Bool) × Bool) := Cslib.Probability.PMF.uniformOfFintype ((V → Bool) × Bool)
  have h1 : pmfExpect μ (fun cb ↦
      clusteringQuality (orientedBipartiteOfColoring G w cb.1 cb.2).graph w 0 𝒞opt) ≤
      pmfExpect μ (fun cb ↦ optQuality (bipartiteRandomAlgM G w cb).ret.graph w 0) := by
    refine pmfExpect_mono μ fun cb ↦ ?_
    rw [ret_bipartiteRandomAlgM]
    exact clusteringQuality_le_optQuality _ w 0 𝒞opt
  -- Rewrite `Q_w^0(H, 𝒞opt)` as a sum over clusters and edges of `G`.
  have hexpand : ∀ cb : (V → Bool) × Bool,
      clusteringQuality (orientedBipartiteOfColoring G w cb.1 cb.2).graph w 0 𝒞opt =
        ∑ C ∈ 𝒞opt.parts, (2 / weightSum w C) *
          ∑ e ∈ innerEdges G C,
            if e ∈ (orientedBipartiteOfColoring G w cb.1 cb.2).graph.edgeSet
            then (1 : ℝ) else 0 := by
    intro cb
    rw [clusteringQuality_zero_eq]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [clusterQuality_eq]
    have hfilt : innerEdges (orientedBipartiteOfColoring G w cb.1 cb.2).graph C =
        (innerEdges G C).filter
          (fun e ↦ e ∈ (orientedBipartiteOfColoring G w cb.1 cb.2).graph.edgeSet) := by
      ext e
      simp only [mem_innerEdges_iff, Finset.mem_filter]
      constructor
      · rintro ⟨heH, hall⟩
        exact ⟨⟨SimpleGraph.edgeSet_mono (orientedBipartiteOfColoring_le G w cb.1 cb.2) heH, hall⟩,
          heH⟩
      · rintro ⟨⟨_, hall⟩, heH⟩
        exact ⟨heH, hall⟩
    have hcard_eq : ((innerEdges (orientedBipartiteOfColoring G w cb.1 cb.2).graph C).card : ℝ) =
        ∑ e ∈ innerEdges G C,
          if e ∈ (orientedBipartiteOfColoring G w cb.1 cb.2).graph.edgeSet
          then (1 : ℝ) else 0 := by
      rw [hfilt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard_eq]
    ring
  have h2 : optQuality G w 0 / 4 ≤
      pmfExpect μ (fun cb ↦
        clusteringQuality (orientedBipartiteOfColoring G w cb.1 cb.2).graph w 0 𝒞opt) := by
    rw [← hopt, clusteringQuality_zero_eq]
    simp_rw [hexpand]
    rw [pmfExpect_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun C hC ↦ ?_
    rw [pmfExpect_const_mul, pmfExpect_sum]
    have hwC_pos : 0 < weightSum w C := weightSum_pos hw (𝒞opt.nonempty_of_mem_parts hC)
    have hsum_ge : ((innerEdges G C).card : ℝ) * (1 / 4) ≤
        ∑ e ∈ innerEdges G C,
          pmfExpect μ (fun cb ↦
            if e ∈ (orientedBipartiteOfColoring G w cb.1 cb.2).graph.edgeSet
            then (1 : ℝ) else 0) := by
      calc
        ((innerEdges G C).card : ℝ) * (1 / 4)
            = ∑ _e ∈ innerEdges G C, ((1 : ℝ) / 4) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e ∈ innerEdges G C,
              pmfExpect μ (fun cb ↦
                if e ∈ (orientedBipartiteOfColoring G w cb.1 cb.2).graph.edgeSet
                then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun e he ↦ ?_
              convert prob_edge_survives_ge_quarter G w ((mem_innerEdges_iff G C e).mp he).1
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (show 0 ≤ 2 / weightSum w C by positivity)
    rw [clusterQuality_eq]
    calc
      2 * ((innerEdges G C).card : ℝ) / weightSum w C / 4
          = 2 / weightSum w C * (((innerEdges G C).card : ℝ) * (1 / 4)) := by ring
      _ ≤ 2 / weightSum w C *
            ∑ e ∈ innerEdges G C,
              pmfExpect μ (fun cb ↦
                if e ∈ (orientedBipartiteOfColoring G w cb.1 cb.2).graph.edgeSet
                then (1 : ℝ) else 0) := hmul
  exact h2.trans h1

end BipartiteGraphs

section StarReduction

variable {V : Type*} [Fintype V]

/-- Prefix weight sum `∑_{i < j} wt i` for a weight vector `wt : Fin l → ℝ`. -/
def prefixWeightSum {l : ℕ} (wt : Fin l → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ i.1 < j), wt i

/-- Maximum index `j ∈ {0, ..., l}` such that `∑_{i < j} wt i ≤ cap` (or `0` if none exists). -/
noncomputable def maxPrefixIndex {l : ℕ} (wt : Fin l → ℝ) (cap : ℝ) : ℕ := by
  classical
  exact if h : ((Finset.range (l + 1)).filter (fun j ↦ prefixWeightSum wt j ≤ cap)).Nonempty
    then ((Finset.range (l + 1)).filter (fun j ↦ prefixWeightSum wt j ≤ cap)).max' h
    else 0

/-- `prefixWeightSum wt 0 = 0`. -/
lemma prefixWeightSum_zero {l : ℕ} (wt : Fin l → ℝ) : prefixWeightSum wt 0 = 0 := by
  simp [prefixWeightSum]

/-- `prefixWeightSum wt (j + 1) = prefixWeightSum wt j + wt ⟨j, hj⟩` when `j < l`. -/
lemma prefixWeightSum_succ {l : ℕ} (wt : Fin l → ℝ) {j : ℕ} (hj : j < l) :
    prefixWeightSum wt (j + 1) = prefixWeightSum wt j + wt ⟨j, hj⟩ := by
  unfold prefixWeightSum
  have hfilt :
      Finset.univ.filter (fun i : Fin l ↦ i.1 < j + 1) =
        insert ⟨j, hj⟩ (Finset.univ.filter (fun i : Fin l ↦ i.1 < j)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨j, hj⟩ : Fin l) ∉ Finset.univ.filter (fun i : Fin l ↦ i.1 < j) := by
    simp
  rw [hfilt, Finset.sum_insert hnotmem, add_comm]

/-- `maxPrefixIndex wt cap ≤ l` and `prefixWeightSum wt (maxPrefixIndex wt cap) ≤ cap` whenever
`0 ≤ cap`. -/
lemma maxPrefixIndex_spec {l : ℕ} (wt : Fin l → ℝ) {cap : ℝ} (hcap : 0 ≤ cap) :
    maxPrefixIndex wt cap ≤ l ∧ prefixWeightSum wt (maxPrefixIndex wt cap) ≤ cap := by
  classical
  let F := (Finset.range (l + 1)).filter (fun j ↦ prefixWeightSum wt j ≤ cap)
  have h0 : 0 ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ l), by rw [prefixWeightSum_zero]; exact hcap⟩
  have hne : F.Nonempty := ⟨0, h0⟩
  have hdef : maxPrefixIndex wt cap = F.max' hne := by
    unfold maxPrefixIndex
    split_ifs with h
    · congr 1
    · exfalso; apply h
      exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ l), by
        rw [prefixWeightSum_zero]; exact hcap⟩⟩
  rw [hdef]
  have hmem := Finset.mem_filter.mp (Finset.max'_mem F hne)
  exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1), hmem.2⟩

/-- Maximality of `maxPrefixIndex`: if `maxPrefixIndex wt cap < l` and `0 ≤ cap`, then
`cap < prefixWeightSum wt (maxPrefixIndex wt cap + 1)`. -/
lemma lt_prefixWeightSum_maxPrefixIndex_succ {l : ℕ} (wt : Fin l → ℝ) {cap : ℝ}
    (hcap : 0 ≤ cap) (hlt : maxPrefixIndex wt cap < l) :
    cap < prefixWeightSum wt (maxPrefixIndex wt cap + 1) := by
  classical
  let F := (Finset.range (l + 1)).filter (fun j ↦ prefixWeightSum wt j ≤ cap)
  have hne : F.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ l), by
      rw [prefixWeightSum_zero]; exact hcap⟩⟩
  have hdef : maxPrefixIndex wt cap = F.max' hne := by
    unfold maxPrefixIndex
    split_ifs with h
    · congr 1
    · exfalso; apply h
      exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ l), by
        rw [prefixWeightSum_zero]; exact hcap⟩⟩
  by_contra hle
  push Not at hle
  have hmem : maxPrefixIndex wt cap + 1 ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
  have hle_max := Finset.le_max' F (maxPrefixIndex wt cap + 1) hmem
  rw [← hdef] at hle_max
  omega

/-- Average monotonicity for a nondecreasing weight vector: for `j ≤ m ≤ l`,
`m * ∑_{i < j} wt i ≤ j * ∑_{i < m} wt i`. -/
lemma monotone_prefixWeightSum_avg {l : ℕ} {wt : Fin l → ℝ} (hmono : Monotone wt)
    {j m : ℕ} (hjm : j ≤ m) (hml : m ≤ l) :
    (m : ℝ) * prefixWeightSum wt j ≤ (j : ℝ) * prefixWeightSum wt m := by
  rcases eq_or_lt_of_le hjm with rfl | hlt
  · exact le_rfl
  · let A := Finset.univ.filter (fun i : Fin l ↦ i.1 < j)
    let B := Finset.univ.filter (fun i : Fin l ↦ j ≤ i.1 ∧ i.1 < m)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      simp only [A, B, Finset.mem_filter] at hiA hiB
      omega
    have hunion : A ∪ B = Finset.univ.filter (fun i : Fin l ↦ i.1 < m) := by
      ext i
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hA_card : A.card = j := by
      have heq : A = (Finset.range j).attach.map
          ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) (hjm.trans hml)⟩,
            fun a b h ↦ by
              ext; exact congrArg Fin.val h⟩ := by
        ext i
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, true_and]
        constructor
        · intro hi; exact ⟨⟨i.1, Finset.mem_range.mpr hi⟩, Fin.ext rfl⟩
        · rintro ⟨⟨x, hx⟩, rfl⟩; exact Finset.mem_range.mp hx
      rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hAB_card : (A ∪ B).card = m := by
      rw [hunion]
      have heq : Finset.univ.filter (fun i : Fin l ↦ i.1 < m) = (Finset.range m).attach.map
          ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hml⟩,
            fun a b h ↦ by
              ext; exact congrArg Fin.val h⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, true_and]
        constructor
        · intro hi; exact ⟨⟨i.1, Finset.mem_range.mpr hi⟩, Fin.ext rfl⟩
        · rintro ⟨⟨x, hx⟩, rfl⟩; exact Finset.mem_range.mp hx
      rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hB_card : B.card = m - j := by
      have := Finset.card_union_of_disjoint hdisj
      omega
    have hj_lt : j < l := lt_of_lt_of_le hlt hml
    let pivot : Fin l := ⟨j, hj_lt⟩
    have hA_le : ∑ i ∈ A, wt i ≤ (j : ℝ) * wt pivot := by
      calc
        ∑ i ∈ A, wt i ≤ ∑ _i ∈ A, wt pivot := Finset.sum_le_sum fun i hi ↦
          hmono (Fin.le_def.mpr (le_of_lt (Finset.mem_filter.mp hi).2))
        _ = (A.card : ℝ) * wt pivot := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (j : ℝ) * wt pivot := by rw [hA_card]
    have hB_ge : ((m - j : ℕ) : ℝ) * wt pivot ≤ ∑ i ∈ B, wt i := by
      calc
        ((m - j : ℕ) : ℝ) * wt pivot = (B.card : ℝ) * wt pivot := by rw [hB_card]
        _ = ∑ _i ∈ B, wt pivot := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ B, wt i := Finset.sum_le_sum fun i hi ↦
          hmono (by
            have hbi := (Finset.mem_filter.mp hi).2.1
            exact hbi)
    have hm_sub : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := Nat.cast_sub hjm
    have hsum_m : prefixWeightSum wt m = ∑ i ∈ A, wt i + ∑ i ∈ B, wt i := by
      unfold prefixWeightSum
      rw [← hunion, Finset.sum_union hdisj]
    have hsum_j : prefixWeightSum wt j = ∑ i ∈ A, wt i := rfl
    rw [hsum_m, hsum_j]
    rw [hm_sub] at hB_ge
    nlinarith

/-- Any subset `K ⊆ Fin l` of size `m` has weight sum at least `prefixWeightSum wt m` under
monotone `wt : Fin l → ℝ`. -/
lemma prefixWeightSum_le_sum_of_card {l : ℕ} {wt : Fin l → ℝ} (hmono : Monotone wt)
    (K : Finset (Fin l)) :
    prefixWeightSum wt K.card ≤ ∑ i ∈ K, wt i := by
  let A := Finset.univ.filter (fun i : Fin l ↦ i.1 < K.card)
  have hA_card : A.card = K.card := by
    have hle : K.card ≤ l := by simpa using Finset.card_le_univ K
    have heq : A = (Finset.range K.card).attach.map
        ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hle⟩,
          fun a b h ↦ by ext; exact congrArg Fin.val h⟩ := by
      ext i
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, true_and]
      constructor
      · intro hi; exact ⟨⟨i.1, Finset.mem_range.mpr hi⟩, Fin.ext rfl⟩
      · rintro ⟨⟨x, hx⟩, rfl⟩; exact Finset.mem_range.mp hx
    rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hcard_diff : (A \ K).card = (K \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter A K
    have h2 := Finset.card_sdiff_add_card_inter K A
    rw [Finset.inter_comm] at h2
    omega
  have hsum_diff : ∑ i ∈ A \ K, wt i ≤ ∑ i ∈ K \ A, wt i := by
    by_cases hemp : A \ K = ∅
    · have hKemp : K \ A = ∅ := Finset.card_eq_zero.mp (by rw [← hcard_diff, hemp]; simp)
      rw [hemp, hKemp]
    · have hneA : (A \ K).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      have hneK : (K \ A).Nonempty := Finset.card_pos.mp (by
        rw [← hcard_diff]; exact Finset.card_pos.mpr hneA)
      obtain ⟨a, ha, ha_max⟩ := Finset.exists_max_image (A \ K) wt hneA
      obtain ⟨b, hb, hb_min⟩ := Finset.exists_min_image (K \ A) wt hneK
      have hab : a ≤ b := by
        have haA : a.1 < K.card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
        have hbA : ¬ b.1 < K.card := by
          intro hlt
          exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlt⟩)
        change a.1 ≤ b.1
        omega
      calc
        ∑ i ∈ A \ K, wt i ≤ ∑ _i ∈ A \ K, wt a := Finset.sum_le_sum fun i hi ↦ ha_max i hi
        _ = ((A \ K).card : ℝ) * wt a := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((K \ A).card : ℝ) * wt b := by
              rw [hcard_diff]
              exact mul_le_mul_of_nonneg_left (hmono hab) (Nat.cast_nonneg _)
        _ = ∑ _i ∈ K \ A, wt b := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ K \ A, wt i := Finset.sum_le_sum fun i hi ↦ hb_min i hi
  have hA_split : ∑ i ∈ A, wt i = ∑ i ∈ A \ K, wt i + ∑ i ∈ A ∩ K, wt i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A K), Finset.sdiff_union_inter]
  have hK_split : ∑ i ∈ K, wt i = ∑ i ∈ K \ A, wt i + ∑ i ∈ K ∩ A, wt i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter K A), Finset.sdiff_union_inter]
  rw [Finset.inter_comm] at hK_split
  unfold prefixWeightSum
  change ∑ i ∈ A, wt i ≤ ∑ i ∈ K, wt i
  linarith

omit [Fintype V] in
/-- Every finite set `T : Finset V` admits an enumeration sorted by nondecreasing weight `w`. -/
lemma exists_sorted_equiv (T : Finset V) (w : V → ℝ) :
    ∃ t : Fin T.card ≃ T, Monotone (fun i ↦ w (t i).1) := by
  let e0 : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let f : Fin T.card → ℝ := fun i ↦ w (e0 i).1
  let σ : Equiv.Perm (Fin T.card) := Tuple.sort f
  refine ⟨σ.trans e0, ?_⟩
  exact Tuple.monotone_sort f

/-- Lemma `lem:choosec` (`main.tex:370-404`): on a connected bipartite star graph `G` with
`S = {s}`, `T = univ \ {s}`, `w(t) ≤ w(s)` for all `t ∈ T`, sorted enumeration `t : Fin l ≃ T`,
and maximum prefix index `j` with `∑_{i < j} w(t_i) ≤ 2 w(s)`, the greedy cluster
`C = {s, t_1, ..., t_j}` satisfies:
(i) `2 |C ∩ T| / w(s) ≤ 3 q_w(C)`, and
(ii) `q_w(U) ≤ 3 q_w(C)` for every vertex subset `U ⊆ V` (and `Q_w^0(Opt_G) ≤ 3 q_w(C)`). -/
theorem star_greedy_cluster_bounds [DecidableEq V] {G : SimpleGraph V} {w : V → ℝ}
    (hw : ∀ v, 0 < w v) {s : V} {T : Finset V} (hS_T : IsBipartiteSplit G {s} T)
    (hconn_star : ∀ t ∈ T, G.Adj s t) (hwt : ∀ t ∈ T, w t ≤ w s)
    {l : ℕ} (t : Fin l ≃ T) (hmono : Monotone (fun i ↦ w (t i).1)) :
    let j := maxPrefixIndex (fun i ↦ w (t i).1) (2 * w s)
    let C := insert s ((Finset.univ.filter (fun i : Fin l ↦ i.1 < j)).image (fun i ↦ (t i).1))
    (C ∩ {s} = {s}) ∧
    (weightSum w (C ∩ T) ≤ 2 * w s) ∧
    (2 * ((C ∩ T).card : ℝ) / w s ≤ 3 * clusterQuality G w C) ∧
    (∀ U : Finset V, clusterQuality G w U ≤ 3 * clusterQuality G w C) ∧
    (optQuality G w 0 ≤ 3 * clusterQuality G w C) := by
  classical
  intro j C
  let wt : Fin l → ℝ := fun i ↦ w (t i).1
  have hs_not_T : s ∉ T := Finset.disjoint_left.mp hS_T.1 (Finset.mem_singleton_self s)
  have hcap_pos : 0 ≤ 2 * w s := by linarith [hw s]
  obtain ⟨hj_le, hj_sum⟩ := maxPrefixIndex_spec wt hcap_pos
  -- Auxiliary: for any `U : Finset V` containing `s`, `|innerEdges G U| = |U ∩ T|`.
  have hinner_star : ∀ U : Finset V, s ∈ U → (innerEdges G U).card = (U ∩ T).card := by
    intro U hsU
    have heq : innerEdges G U = (U ∩ T).image (fun x ↦ s(s, x)) := by
      ext e
      rw [mem_innerEdges_iff, Finset.mem_image]
      induction e using Sym2.ind with
      | _ u v =>
        simp only [mem_edgeSet, Sym2.mem_iff, Finset.mem_inter]
        constructor
        · rintro ⟨huv, hall⟩
          have huU := hall u (Or.inl rfl)
          have hvU := hall v (Or.inr rfl)
          rcases hS_T.2.2 u v huv with ⟨huS, hvT⟩ | ⟨huT, hvS⟩
          · rw [Finset.mem_singleton] at huS; subst huS
            exact ⟨v, ⟨hvU, hvT⟩, rfl⟩
          · rw [Finset.mem_singleton] at hvS; subst hvS
            exact ⟨u, ⟨huU, huT⟩, Sym2.eq_swap⟩
        · rintro ⟨x, ⟨hxU, hxT⟩, hmk⟩
          have hpair : (u = s ∧ v = x) ∨ (u = x ∧ v = s) := Sym2.eq_iff.mp hmk.symm
          rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · refine ⟨hu ▸ hv ▸ hconn_star x hxT, ?_⟩
            rintro y (rfl | rfl)
            · exact hu ▸ hsU
            · exact hv ▸ hxU
          · refine ⟨hu ▸ hv ▸ (hconn_star x hxT).symm, ?_⟩
            rintro y (rfl | rfl)
            · exact hu ▸ hxU
            · exact hv ▸ hsU
    rw [heq, Finset.card_image_of_injOn]
    intro x _ y _ hxy
    have := Sym2.eq_iff.mp hxy
    rcases this with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  -- Exact description of `C ∩ {s}` and `C ∩ T`.
  have hC_inter_S : C ∩ {s} = {s} := by
    ext x
    simp [C]
  have hC_inter_T : C ∩ T =
      (Finset.univ.filter (fun i : Fin l ↦ i.1 < j)).image (fun i ↦ (t i).1) := by
    ext x
    simp only [C, Finset.mem_inter, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨rfl | ⟨i, hi, rfl⟩, hxT⟩
      · exact absurd hxT hs_not_T
      · exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Or.inr ⟨i, hi, rfl⟩, (t i).2⟩
  have htinj : Function.Injective (fun i : Fin l ↦ (t i).1) :=
    Subtype.val_injective.comp t.injective
  have hC_T_card : (C ∩ T).card = j := by
    rw [hC_inter_T, Finset.card_image_of_injective _ htinj]
    have heq : Finset.univ.filter (fun i : Fin l ↦ i.1 < j) = (Finset.range j).attach.map
        ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hj_le⟩,
          fun a b h ↦ by ext; exact congrArg Fin.val h⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, true_and]
      constructor
      · intro hi; exact ⟨⟨i.1, Finset.mem_range.mpr hi⟩, Fin.ext rfl⟩
      · rintro ⟨⟨x, hx⟩, rfl⟩; exact Finset.mem_range.mp hx
    rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hC_T_weight : weightSum w (C ∩ T) = prefixWeightSum wt j := by
    rw [hC_inter_T, weightSum_eq, Finset.sum_image (fun a _ b _ h ↦ htinj h)]
    rfl
  have hC_weight : weightSum w C = w s + prefixWeightSum wt j := by
    have hsplit : C = insert s (C ∩ T) := by
      ext x
      simp only [C, hC_inter_T, Finset.mem_insert]
    have hs_not : s ∉ C ∩ T := fun h ↦ hs_not_T (Finset.mem_inter.mp h).2
    rw [hsplit, weightSum_eq, Finset.sum_insert hs_not, ← weightSum_eq, hC_T_weight]
  have hpart1 : 2 * ((C ∩ T).card : ℝ) / w s ≤ 3 * clusterQuality G w C := by
    rw [clusterQuality_eq, hinner_star C (Finset.mem_insert_self _ _), hC_weight]
    have hw_pos : 0 < w s := hw s
    have hden_pos : 0 < w s + prefixWeightSum wt j := by
      have h0 : 0 ≤ prefixWeightSum wt j :=
        Finset.sum_nonneg fun i _ ↦ (hw (t i).1).le
      linarith
    have hden_le : w s + prefixWeightSum wt j ≤ 3 * w s := by linarith
    have hnum_nonneg : 0 ≤ 2 * ((C ∩ T).card : ℝ) := by positivity
    rw [mul_div_assoc']
    have hle : 2 * ((C ∩ T).card : ℝ) / w s = 3 * (2 * ((C ∩ T).card : ℝ)) / (3 * w s) := by
      field_simp [hw_pos.ne']
    rw [hle]
    exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hpart2 : ∀ U : Finset V, clusterQuality G w U ≤ 3 * clusterQuality G w C := by
    intro U
    by_cases hsU : s ∈ U
    · let K : Finset (Fin l) := Finset.univ.filter (fun i : Fin l ↦ (t i).1 ∈ U)
      have hUT_eq : U ∩ T = K.image (fun i ↦ (t i).1) := by
        ext x
        simp only [K, Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨hxU, hxT⟩
          exact ⟨t.symm ⟨x, hxT⟩, by simpa using hxU, by simp⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨hi, (t i).2⟩
      have hK_card : K.card = (U ∩ T).card := by
        rw [hUT_eq, Finset.card_image_of_injective _ htinj]
      have hU_sub : insert s (U ∩ T) ⊆ U := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hsU
        · exact (Finset.mem_inter.mp hx').1
      have hU_weight_ge : w s + prefixWeightSum wt K.card ≤ weightSum w U := by
        have h1 : weightSum w (insert s (U ∩ T)) ≤ weightSum w U := weightSum_mono hw hU_sub
        have hs_not : s ∉ U ∩ T := fun h ↦ hs_not_T (Finset.mem_inter.mp h).2
        have h2 : weightSum w (insert s (U ∩ T)) = w s + ∑ i ∈ K, wt i := by
          rw [weightSum_eq, Finset.sum_insert hs_not, hUT_eq,
            Finset.sum_image (fun a _ b _ h ↦ htinj h)]
        have h3 := prefixWeightSum_le_sum_of_card hmono K
        linarith
      have hqU_le : clusterQuality G w U ≤
          2 * (K.card : ℝ) / (w s + prefixWeightSum wt K.card) := by
        rw [clusterQuality_eq, hinner_star U hsU, ← hK_card]
        have hden_pos : 0 < w s + prefixWeightSum wt K.card := by
          have h0 : 0 ≤ prefixWeightSum wt K.card := Finset.sum_nonneg fun i _ ↦ (hw (t i).1).le
          linarith [hw s]
        exact div_le_div_of_nonneg_left (by positivity) hden_pos hU_weight_ge
      by_cases hle_j : K.card ≤ j
      · have hle_jR : (K.card : ℝ) ≤ (j : ℝ) := by exact_mod_cast hle_j
        have hden_ge : w s ≤ w s + prefixWeightSum wt K.card := by
          have h0 : 0 ≤ prefixWeightSum wt K.card := Finset.sum_nonneg fun i _ ↦ (hw (t i).1).le
          linarith
        have h1 : 2 * (K.card : ℝ) / (w s + prefixWeightSum wt K.card) ≤ 2 * (j : ℝ) / w s := by
          calc
            2 * (K.card : ℝ) / (w s + prefixWeightSum wt K.card)
                ≤ 2 * (K.card : ℝ) / w s :=
                  div_le_div_of_nonneg_left (by positivity) (hw s) hden_ge
            _ ≤ 2 * (j : ℝ) / w s := by
                  apply div_le_div_of_nonneg_right _ (hw s).le
                  linarith
        rw [← hC_T_card] at h1
        exact (hqU_le.trans h1).trans hpart1
      · push Not at hle_j
        have hK_le_l : K.card ≤ l := by simpa using Finset.card_le_univ K
        have hj_lt_l : j < l := lt_of_lt_of_le hle_j hK_le_l
        have hsucc_gt : 2 * w s < prefixWeightSum wt (j + 1) :=
          lt_prefixWeightSum_maxPrefixIndex_succ wt hcap_pos hj_lt_l
        rw [prefixWeightSum_succ wt hj_lt_l] at hsucc_gt
        have hwt_j : wt ⟨j, hj_lt_l⟩ ≤ w s := hwt (t ⟨j, hj_lt_l⟩).1 (t ⟨j, hj_lt_l⟩).2
        have hpref_j_gt : w s < prefixWeightSum wt j := by linarith
        have hpref_j_pos : 0 < prefixWeightSum wt j := lt_trans (hw s) hpref_j_gt
        have havg := monotone_prefixWeightSum_avg hmono hle_j.le hK_le_l
        have hpref_K_pos : 0 < prefixWeightSum wt K.card := by
          have hmul_pos : 0 < (K.card : ℝ) * prefixWeightSum wt j := by
            have hKpos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast (by omega : 0 < K.card)
            exact mul_pos hKpos hpref_j_pos
          have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          nlinarith
        have hstep1 : 2 * (K.card : ℝ) / (w s + prefixWeightSum wt K.card) ≤
            2 * (K.card : ℝ) / prefixWeightSum wt K.card :=
          div_le_div_of_nonneg_left (by positivity) hpref_K_pos (by linarith [hw s])
        have hstep2 : 2 * (K.card : ℝ) / prefixWeightSum wt K.card ≤
            2 * (j : ℝ) / prefixWeightSum wt j := by
          rw [div_le_div_iff₀ hpref_K_pos hpref_j_pos]
          linarith
        have hstep3 : 2 * (j : ℝ) / prefixWeightSum wt j ≤ 2 * ((C ∩ T).card : ℝ) / w s := by
          rw [hC_T_card]
          exact div_le_div_of_nonneg_left (by positivity) (hw s) hpref_j_gt.le
        exact (((hqU_le.trans hstep1).trans hstep2).trans hstep3).trans hpart1
    · -- `s ∉ U`: then `U ⊆ T` has no edges, so `q_w(U) = 0 ≤ 3 q_w(C)`.
      have hemp : innerEdges G U = ∅ := by
        ext e
        rw [mem_innerEdges_iff]
        simp only [notMem_empty, iff_false, not_and]
        intro he hall
        induction e using Sym2.ind with
        | _ u v =>
          rcases hS_T.2.2 u v he with ⟨huS, _⟩ | ⟨_, hvS⟩
          · rw [Finset.mem_singleton] at huS; subst huS
            exact hsU (hall u (Sym2.mem_mk_left u v))
          · rw [Finset.mem_singleton] at hvS; subst hvS
            exact hsU (hall v (Sym2.mem_mk_right u v))
      rw [clusterQuality_eq, hemp, Finset.card_empty]
      simp only [Nat.cast_zero, mul_zero, zero_div]
      linarith [clusterQuality_nonneg G hw C]
  have hpart3 : optQuality G w 0 ≤ 3 * clusterQuality G w C := by
    obtain ⟨𝒞opt, hopt⟩ := exists_optClustering G w 0
    rw [← hopt, clusteringQuality_zero_eq]
    obtain ⟨Cs, hCs_mem, hs_Cs⟩ := 𝒞opt.exists_mem (Finset.mem_univ s)
    have hother_zero : ∀ D ∈ 𝒞opt.parts, D ≠ Cs → clusterQuality G w D = 0 := by
      intro D hD hne
      have hs_not_D : s ∉ D := fun hsD ↦ hne (𝒞opt.eq_of_mem_parts hD hCs_mem hsD hs_Cs)
      have hemp : innerEdges G D = ∅ := by
        ext e
        rw [mem_innerEdges_iff]
        simp only [notMem_empty, iff_false, not_and]
        intro he hall
        induction e using Sym2.ind with
        | _ u v =>
          rcases hS_T.2.2 u v he with ⟨huS, _⟩ | ⟨_, hvS⟩
          · rw [Finset.mem_singleton] at huS; subst huS
            exact hs_not_D (hall u (Sym2.mem_mk_left u v))
          · rw [Finset.mem_singleton] at hvS; subst hvS
            exact hs_not_D (hall v (Sym2.mem_mk_right u v))
      rw [clusterQuality_eq, hemp, Finset.card_empty]
      simp
    have hsum_eq : ∑ D ∈ 𝒞opt.parts, clusterQuality G w D = clusterQuality G w Cs :=
      Finset.sum_eq_single Cs hother_zero (fun h ↦ absurd hCs_mem h)
    rw [hsum_eq]
    exact hpart2 Cs
  exact ⟨hC_inter_S, by rw [hC_T_weight]; exact hj_sum, hpart1, hpart2, hpart3⟩

/-- Helper extracting the greedy star subcluster around a single center `s ∈ C ∩ S` inside an
oriented bipartite graph `G`. -/
private lemma exists_greedy_star_at_center [DecidableEq V] {G : SimpleGraph V} {w : V → ℝ}
    (hw : ∀ v, 0 < w v) {S T : Finset V} (hor : IsOrientedBipartite G w S T)
    {C : Finset V} {s : V} (hsC : s ∈ C) (hsS : s ∈ S) :
    ∃ C' ⊆ C,
      (C' ∩ S = {s}) ∧
      (weightSum w (C' ∩ T) ≤ 2 * w s) ∧
      (∀ t ∈ C' ∩ T, G.Adj s t) ∧
      (2 * ((C' ∩ T).card : ℝ) / w s ≤ 3 * clusterQuality G w C') ∧
      (∀ U ⊆ C, U ∩ S = {s} → clusterQuality G w U ≤ 3 * clusterQuality G w C') := by
  classical
  let N : Finset V := (C ∩ T).filter (fun t ↦ G.Adj s t)
  have hs_not_N : s ∉ N := fun h ↦
    Finset.disjoint_left.mp hor.1.1 hsS (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).2
  let V' := ({s} ∪ N : Finset V)
  let G' : SimpleGraph V' := G.induce (V' : Set V)
  let w' : V' → ℝ := fun x ↦ w x.1
  let s' : V' := ⟨s, Finset.mem_union_left _ (Finset.mem_singleton_self s)⟩
  let T' : Finset V' := Finset.univ.filter (fun x : V' ↦ x.1 ∈ N)
  have hw' : ∀ x : V', 0 < w' x := fun x ↦ hw x.1
  have hsplit : IsBipartiteSplit G' {s'} T' := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxS hxT
      rw [Finset.mem_singleton] at hxS; subst hxS
      exact hs_not_N (Finset.mem_filter.mp hxT).2
    · intro x
      rcases Finset.mem_union.mp x.2 with hx1 | hx2
      · left
        rw [Finset.mem_singleton] at hx1
        exact Finset.mem_singleton.mpr (Subtype.ext hx1)
      · right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx2⟩
    · intro u v huv
      have hadj : G.Adj u.1 v.1 := huv
      rcases Finset.mem_union.mp u.2 with hu1 | hu2 <;>
        rcases Finset.mem_union.mp v.2 with hv1 | hv2
      · rw [Finset.mem_singleton] at hu1 hv1
        exact absurd (hu1.trans hv1.symm) (G.ne_of_adj hadj)
      · left
        rw [Finset.mem_singleton] at hu1
        exact ⟨Finset.mem_singleton.mpr (Subtype.ext hu1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv2⟩⟩
      · right
        rw [Finset.mem_singleton] at hv1
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu2⟩,
          Finset.mem_singleton.mpr (Subtype.ext hv1)⟩
      · exfalso
        have huT := (Finset.mem_inter.mp (Finset.mem_filter.mp hu2).1).2
        have hvT := (Finset.mem_inter.mp (Finset.mem_filter.mp hv2).1).2
        rcases hor.1.2.2 u.1 v.1 hadj with ⟨huS, _⟩ | ⟨_, hvS⟩
        · exact Finset.disjoint_left.mp hor.1.1 huS huT
        · exact Finset.disjoint_left.mp hor.1.1 hvS hvT
  have hconn_star : ∀ x ∈ T', G'.Adj s' x := fun x hx ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2
  have hwt' : ∀ x ∈ T', w' x ≤ w' s' := fun x hx ↦ by
    have hxN := (Finset.mem_filter.mp hx).2
    exact hor.2 s hsS x.1 (Finset.mem_inter.mp (Finset.mem_filter.mp hxN).1).2
      (Finset.mem_filter.mp hxN).2
  obtain ⟨t, hmono⟩ := exists_sorted_equiv T' w'
  have hstar := star_greedy_cluster_bounds hw' hsplit hconn_star hwt' t hmono
  let j := maxPrefixIndex (fun i ↦ w' (t i).1) (2 * w' s')
  let C_sub : Finset V' :=
    insert s' ((Finset.univ.filter (fun i : Fin T'.card ↦ i.1 < j)).image (fun i ↦ (t i).1))
  let C' : Finset V := C_sub.image Subtype.val
  -- Helper: induced cluster quality equals ambient cluster quality for subsets of `V'`.
  have hq_induce : ∀ A : Finset V',
      clusterQuality G' w' A = clusterQuality G w (A.image Subtype.val) := by
    intro A
    rw [clusterQuality_eq, clusterQuality_eq]
    have hw_eq : weightSum w' A = weightSum w (A.image Subtype.val) := by
      rw [weightSum_eq, weightSum_eq, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    have hcard_eq : (innerEdges G' A).card = (innerEdges G (A.image Subtype.val)).card := by
      have hmap : innerEdges G (A.image Subtype.val) =
          (innerEdges G' A).image (Sym2.map Subtype.val) := by
        ext e
        rw [mem_innerEdges_iff, Finset.mem_image]
        induction e using Sym2.ind with
        | _ u v =>
          constructor
          · rintro ⟨huv, hall⟩
            obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp (hall u (Sym2.mem_mk_left u v))
            obtain ⟨b, hbA, rfl⟩ := Finset.mem_image.mp (hall v (Sym2.mem_mk_right _ _))
            refine ⟨s(a, b), (mem_innerEdges_mk_iff G' A a b).mpr ⟨huv, haA, hbA⟩, rfl⟩
          · rintro ⟨e', he', hmap_eq⟩
            rw [← hmap_eq]
            induction e' using Sym2.ind with
            | _ a b =>
              obtain ⟨hab, haA, hbA⟩ := (mem_innerEdges_mk_iff G' A a b).mp he'
              refine ⟨hab, ?_⟩
              intro x hx
              rcases Sym2.mem_iff.mp hx with rfl | rfl
              · exact Finset.mem_image_of_mem Subtype.val haA
              · exact Finset.mem_image_of_mem Subtype.val hbA
      rw [hmap, Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    rw [hw_eq, hcard_eq]
  have hC'_sub : C' ⊆ C := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_union.mp y.2 with hy1 | hy2
    · rw [Finset.mem_singleton] at hy1; exact hy1 ▸ hsC
    · exact (Finset.mem_inter.mp (Finset.mem_filter.mp hy2).1).1
  have hC'_S : C' ∩ S = {s} := by
    ext x
    simp only [C', Finset.mem_inter, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨y, _, rfl⟩, hyS⟩
      rcases Finset.mem_union.mp y.2 with hy1 | hy2
      · exact Finset.mem_singleton.mp hy1
      · exact absurd hyS (Finset.disjoint_right.mp hor.1.1
          (Finset.mem_inter.mp (Finset.mem_filter.mp hy2).1).2)
    · rintro rfl
      exact ⟨⟨s', Finset.mem_insert_self _ _, rfl⟩, hsS⟩
  have hC'_T_eq : C' ∩ T = (C_sub ∩ T').image Subtype.val := by
    ext x
    simp only [C', T', Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨y, hyC, rfl⟩, hyT⟩
      refine ⟨y, ⟨hyC, ?_⟩, rfl⟩
      rcases Finset.mem_union.mp y.2 with hy1 | hy2
      · rw [Finset.mem_singleton] at hy1
        exact absurd (hy1 ▸ hsS) (Finset.disjoint_right.mp hor.1.1 hyT)
      · exact hy2
    · rintro ⟨y, ⟨hyC, hyN⟩, rfl⟩
      exact ⟨⟨y, hyC, rfl⟩, (Finset.mem_inter.mp (Finset.mem_filter.mp hyN).1).2⟩
  refine ⟨C', hC'_sub, hC'_S, ?_, ?_, ?_, ?_⟩
  · rw [hC'_T_eq, weightSum_eq, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h),
      ← weightSum_eq w' (C_sub ∩ T')]
    exact hstar.2.1
  · intro x hx
    rw [hC'_T_eq] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2).2
  · rw [hC'_T_eq, Finset.card_image_of_injective _ Subtype.val_injective, ← hq_induce C_sub]
    exact hstar.2.2.1
  · intro U hUC hUS
    let U₀ : Finset V := insert s (U ∩ N)
    have hU₀_sub_U : U₀ ⊆ U := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hxs | hx'
      · have : s ∈ U ∩ S := hUS ▸ Finset.mem_singleton_self s
        exact hxs ▸ (Finset.mem_inter.mp this).1
      · exact (Finset.mem_inter.mp hx').1
    have hU₀_edges : innerEdges G U = innerEdges G U₀ := by
      ext e
      rw [mem_innerEdges_iff, mem_innerEdges_iff]
      induction e using Sym2.ind with
      | _ u v =>
        constructor
        · rintro ⟨huv, hall⟩
          have huU := hall u (Sym2.mem_mk_left u v)
          have hvU := hall v (Sym2.mem_mk_right u v)
          refine ⟨huv, fun x hx ↦ ?_⟩
          rcases hor.1.2.2 u v huv with ⟨huS, hvT⟩ | ⟨huT, hvS⟩
          · have hus : u = s := Finset.mem_singleton.mp (hUS ▸ Finset.mem_inter.mpr ⟨huU, huS⟩)
            rcases Sym2.mem_iff.mp hx with hxu | hxv
            · rw [hxu, hus]; exact Finset.mem_insert_self _ _
            · rw [hxv]
              exact Finset.mem_insert_of_mem
                (Finset.mem_inter.mpr ⟨hvU, Finset.mem_filter.mpr
                  ⟨Finset.mem_inter.mpr ⟨hUC hvU, hvT⟩, hus ▸ huv⟩⟩)
          · have hvs : v = s := Finset.mem_singleton.mp (hUS ▸ Finset.mem_inter.mpr ⟨hvU, hvS⟩)
            rcases Sym2.mem_iff.mp hx with hxu | hxv
            · rw [hxu]
              exact Finset.mem_insert_of_mem
                (Finset.mem_inter.mpr ⟨huU, Finset.mem_filter.mpr
                  ⟨Finset.mem_inter.mpr ⟨hUC huU, huT⟩, hvs ▸ huv.symm⟩⟩)
            · rw [hxv, hvs]; exact Finset.mem_insert_self _ _
        · rintro ⟨huv, hall⟩
          exact ⟨huv, fun x hx ↦ hU₀_sub_U (hall x hx)⟩
    have hq_U_le_U₀ : clusterQuality G w U ≤ clusterQuality G w U₀ := by
      rw [clusterQuality_eq, clusterQuality_eq, hU₀_edges]
      exact div_le_div_of_nonneg_left (by positivity)
        (weightSum_pos hw ⟨s, Finset.mem_insert_self _ _⟩) (weightSum_mono hw hU₀_sub_U)
    let U' : Finset V' := Finset.univ.filter (fun x : V' ↦ x.1 ∈ U₀)
    have hU'_img : U'.image Subtype.val = U₀ := by
      ext x
      simp only [U', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx
        have hxV' : x ∈ V' := by
          rcases Finset.mem_insert.mp hx with hxs | hx'
          · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr hxs)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mp hx').2
        exact ⟨⟨x, hxV'⟩, hx, rfl⟩
    have hq_U' := hstar.2.2.2.1 U'
    rw [hq_induce U', hU'_img, hq_induce C_sub] at hq_U'
    exact hq_U_le_U₀.trans hq_U'

/-- Corollary `cor:boundweight` (`main.tex:408-421`): for an oriented bipartite graph `G` and any
cluster `C` with `|C ∩ S| = 1`, there exists `C' ⊆ C` with `|C' ∩ S| = 1`,
`w(C' ∩ T) ≤ 2 w(C' ∩ S)`, star-adjacency (`∀ s ∈ C' ∩ S, ∀ t ∈ C' ∩ T, G.Adj s t`), and
`2 q_w(C') ≥ q_w(C) - q_w(C')`. -/
theorem exists_bounded_weight_subcluster [DecidableEq V] {G : SimpleGraph V} {w : V → ℝ}
    (hw : ∀ v, 0 < w v) {S T : Finset V} (hor : IsOrientedBipartite G w S T)
    {C : Finset V} (hCS : (C ∩ S).card = 1) :
    ∃ C' ⊆ C,
      (C' ∩ S).card = 1 ∧
      weightSum w (C' ∩ T) ≤ 2 * weightSum w (C' ∩ S) ∧
      (∀ s ∈ C' ∩ S, ∀ t ∈ C' ∩ T, G.Adj s t) ∧
      clusterQuality G w C - clusterQuality G w C' ≤ 2 * clusterQuality G w C' := by
  obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hCS
  have hs_mem : s ∈ C ∩ S := hs_eq ▸ Finset.mem_singleton_self s
  obtain ⟨hsC, hsS⟩ := Finset.mem_inter.mp hs_mem
  obtain ⟨C', hsub, hC'S, hwt, hadj, _, hopt⟩ :=
    exists_greedy_star_at_center hw hor hsC hsS
  refine ⟨C', hsub, by rw [hC'S, Finset.card_singleton], ?_, ?_, ?_⟩
  · rw [hC'S, weightSum_singleton]; exact hwt
  · intro u hu t ht
    rw [hC'S, Finset.mem_singleton] at hu
    subst hu
    exact hadj t ht
  · have h3 := hopt C Finset.Subset.rfl hs_eq
    linarith

/-- Lemma `lem:splitcluster` (`main.tex:425-462`): for an oriented bipartite graph `G` and any
cluster `C` with `|C ∩ S| > 1`, there exists a partition of `C` into disjoint nonempty `C₁, C₂`
such that `|C₁ ∩ S| = 1`, `w(C₁ ∩ T) ≤ 2 w(C₁ ∩ S)`, every `t ∈ C₁ ∩ T` is adjacent to the unique
vertex of `C₁ ∩ S`, and `6 q_w(C₁) ≥ q_w(C) - (q_w(C₁) + q_w(C₂))`. -/
theorem exists_split_cluster [DecidableEq V] {G : SimpleGraph V} {w : V → ℝ}
    (hw : ∀ v, 0 < w v) {S T : Finset V} (hor : IsOrientedBipartite G w S T)
    {C : Finset V} (hCS : 1 < (C ∩ S).card) :
    ∃ C₁ C₂ : Finset V,
      Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = C ∧ C₁.Nonempty ∧ C₂.Nonempty ∧
      (C₁ ∩ S).card = 1 ∧
      weightSum w (C₁ ∩ T) ≤ 2 * weightSum w (C₁ ∩ S) ∧
      (∀ s ∈ C₁ ∩ S, ∀ t ∈ C₁ ∩ T, G.Adj s t) ∧
      clusterQuality G w C - (clusterQuality G w C₁ + clusterQuality G w C₂) ≤
        6 * clusterQuality G w C₁ := by
  classical
  have hCS_ne : (C ∩ S).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp_mem, hp_min⟩ := Finset.exists_min_image (C ∩ S) w hCS_ne
  obtain ⟨hpC, hpS⟩ := Finset.mem_inter.mp hp_mem
  obtain ⟨C₁, hC₁_sub, hC₁_S, hC₁_wt, hC₁_adj, hC₁_deg, hC₁_opt⟩ :=
    exists_greedy_star_at_center hw hor hpC hpS
  let C₂ : Finset V := C \ C₁
  have hdisj : Disjoint C₁ C₂ := Finset.disjoint_sdiff
  have hunion : C₁ ∪ C₂ = C := Finset.union_sdiff_of_subset hC₁_sub
  have hC₁_ne : C₁.Nonempty := ⟨p, (Finset.mem_inter.mp (hC₁_S ▸ Finset.mem_singleton_self p)).1⟩
  have hC₂_S_eq : C₂ ∩ S = (C ∩ S) \ {p} := by
    ext x
    simp only [C₂, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hxC, hx_not⟩, hxS⟩
      refine ⟨⟨hxC, hxS⟩, fun hxp ↦ hx_not ?_⟩
      exact hxp ▸ (Finset.mem_inter.mp (hC₁_S ▸ Finset.mem_singleton_self p)).1
    · rintro ⟨⟨hxC, hxS⟩, hxp⟩
      refine ⟨⟨hxC, fun hxC₁ ↦ hxp ?_⟩, hxS⟩
      exact Finset.mem_singleton.mp (hC₁_S ▸ Finset.mem_inter.mpr ⟨hxC₁, hxS⟩)
  have hC₂_S_card : (C₂ ∩ S).card = (C ∩ S).card - 1 := by
    rw [hC₂_S_eq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hp_mem),
      Finset.card_singleton]
  have hC₂_ne : C₂.Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (C₂ ∩ S).card by omega)
    exact ⟨x, (Finset.mem_inter.mp hx).1⟩
  refine ⟨C₁, C₂, hdisj, hunion, hC₁_ne, hC₂_ne, by rw [hC₁_S, Finset.card_singleton], ?_, ?_, ?_⟩
  · rw [hC₁_S, weightSum_singleton]; exact hC₁_wt
  · intro u hu t ht
    rw [hC₁_S, Finset.mem_singleton] at hu; subst hu
    exact hC₁_adj t ht
  · -- Partition `innerEdges G C` into `E(C₁)`, `E(C₂)`, `E₁₂`, `E₂₁`.
    let E₁₂ : Finset (Sym2 V) :=
      (innerEdges G C).filter (fun e ↦ ∃ t ∈ C₂ ∩ T, e = s(p, t))
    let E₂₁ : Finset (Sym2 V) :=
      (innerEdges G C).filter (fun e ↦ ∃ s ∈ C₂ ∩ S, ∃ t ∈ C₁ ∩ T, e = s(s, t))
    have hE_sub : innerEdges G C ⊆ innerEdges G C₁ ∪ innerEdges G C₂ ∪ E₁₂ ∪ E₂₁ := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨huv, huC, hvC⟩ := (mem_innerEdges_mk_iff G C u v).mp he
        have hstep : ∀ s t : V, G.Adj s t → s ∈ C → t ∈ C → s ∈ S → t ∈ T →
            s(s, t) ∈ innerEdges G C₁ ∪ innerEdges G C₂ ∪ E₁₂ ∪ E₂₁ := by
          intro s t hst hsC' htC' hsS' htT'
          have hst_in : s(s, t) ∈ innerEdges G C :=
            (mem_innerEdges_mk_iff G C s t).mpr ⟨hst, hsC', htC'⟩
          by_cases hs1 : s ∈ C₁ <;> by_cases ht1 : t ∈ C₁
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              ((mem_innerEdges_mk_iff G C₁ s t).mpr ⟨hst, hs1, ht1⟩)))
          · have hsp : s = p := Finset.mem_singleton.mp (hC₁_S ▸ Finset.mem_inter.mpr ⟨hs1, hsS'⟩)
            subst hsp
            have ht2 : t ∈ C₂ := Finset.mem_sdiff.mpr ⟨htC', ht1⟩
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hst_in, t, Finset.mem_inter.mpr ⟨ht2, htT'⟩, rfl⟩))
          · have hs2 : s ∈ C₂ := Finset.mem_sdiff.mpr ⟨hsC', hs1⟩
            exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hst_in, s, Finset.mem_inter.mpr ⟨hs2, hsS'⟩,
                t, Finset.mem_inter.mpr ⟨ht1, htT'⟩, rfl⟩)
          · have hs2 : s ∈ C₂ := Finset.mem_sdiff.mpr ⟨hsC', hs1⟩
            have ht2 : t ∈ C₂ := Finset.mem_sdiff.mpr ⟨htC', ht1⟩
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              ((mem_innerEdges_mk_iff G C₂ s t).mpr ⟨hst, hs2, ht2⟩)))
        rcases hor.1.2.2 u v huv with ⟨huS, hvT⟩ | ⟨huT, hvS⟩
        · exact hstep u v huv huC hvC huS hvT
        · rw [Sym2.eq_swap]; exact hstep v u huv.symm hvC huC hvS huT
    have hcard_le : (innerEdges G C).card ≤
        (innerEdges G C₁).card + (innerEdges G C₂).card + E₁₂.card + E₂₁.card := by
      calc
        (innerEdges G C).card
            ≤ (innerEdges G C₁ ∪ innerEdges G C₂ ∪ E₁₂ ∪ E₂₁).card := Finset.card_le_card hE_sub
        _ ≤ (innerEdges G C₁ ∪ innerEdges G C₂ ∪ E₁₂).card + E₂₁.card := Finset.card_union_le _ _
        _ ≤ (innerEdges G C₁ ∪ innerEdges G C₂).card + E₁₂.card + E₂₁.card := by
              have := Finset.card_union_le (innerEdges G C₁ ∪ innerEdges G C₂) E₁₂; omega
        _ ≤ (innerEdges G C₁).card + (innerEdges G C₂).card + E₁₂.card + E₂₁.card := by
              have := Finset.card_union_le (innerEdges G C₁) (innerEdges G C₂); omega
    have hwC_pos : 0 < weightSum w C := weightSum_pos hw (hC₁_ne.mono hC₁_sub)
    have hwC₁_pos : 0 < weightSum w C₁ := weightSum_pos hw hC₁_ne
    have hwC₂_pos : 0 < weightSum w C₂ := weightSum_pos hw hC₂_ne
    have hdiff_le : clusterQuality G w C - (clusterQuality G w C₁ + clusterQuality G w C₂) ≤
        2 * (E₁₂.card : ℝ) / weightSum w C + 2 * (E₂₁.card : ℝ) / weightSum w C := by
      have hcard_leR : ((innerEdges G C).card : ℝ) ≤
          ((innerEdges G C₁).card : ℝ) + ((innerEdges G C₂).card : ℝ) +
            (E₁₂.card : ℝ) + (E₂₁.card : ℝ) := by exact_mod_cast hcard_le
      have h1 : 2 * ((innerEdges G C₁).card : ℝ) / weightSum w C ≤ clusterQuality G w C₁ := by
        rw [clusterQuality_eq]
        exact div_le_div_of_nonneg_left (by positivity) hwC₁_pos (weightSum_mono hw hC₁_sub)
      have h2 : 2 * ((innerEdges G C₂).card : ℝ) / weightSum w C ≤ clusterQuality G w C₂ := by
        rw [clusterQuality_eq]
        exact div_le_div_of_nonneg_left (by positivity) hwC₂_pos
          (weightSum_mono hw Finset.sdiff_subset)
      have hsplitC : clusterQuality G w C ≤
          2 * ((innerEdges G C₁).card : ℝ) / weightSum w C +
            2 * ((innerEdges G C₂).card : ℝ) / weightSum w C +
            2 * (E₁₂.card : ℝ) / weightSum w C +
            2 * (E₂₁.card : ℝ) / weightSum w C := by
        rw [clusterQuality_eq]
        have heq : 2 * ((innerEdges G C₁).card : ℝ) / weightSum w C +
            2 * ((innerEdges G C₂).card : ℝ) / weightSum w C +
            2 * (E₁₂.card : ℝ) / weightSum w C +
            2 * (E₂₁.card : ℝ) / weightSum w C =
            2 * (((innerEdges G C₁).card : ℝ) + ((innerEdges G C₂).card : ℝ) +
              (E₁₂.card : ℝ) + (E₂₁.card : ℝ)) / weightSum w C := by ring
        rw [heq]
        exact div_le_div_of_nonneg_right (by linarith) hwC_pos.le
      linarith
    -- Bound term 1: `2 * E₁₂.card / w(C) ≤ 3 q_w(C₁)`.
    have hterm1 : 2 * (E₁₂.card : ℝ) / weightSum w C ≤ 3 * clusterQuality G w C₁ := by
      let U : Finset V := insert p (C₂ ∩ T)
      have hU_sub : U ⊆ C := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hpC
        · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx').1).1
      have hU_S : U ∩ S = {p} := by
        ext x
        simp only [U, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | ⟨_, hxT⟩, hxS⟩
          · rfl
          · exact absurd hxS (Finset.disjoint_right.mp hor.1.1 hxT)
        · rintro rfl
          exact ⟨Or.inl rfl, hpS⟩
      have hE₁₂_sub : E₁₂ ⊆ innerEdges G U := by
        intro e he
        obtain ⟨heC, t, ht, rfl⟩ := Finset.mem_filter.mp he
        have hpt : G.Adj p t := ((mem_innerEdges_mk_iff G C p t).mp heC).1
        exact (mem_innerEdges_mk_iff G U p t).mpr
          ⟨hpt, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ht⟩
      have hU_pos : 0 < weightSum w U := weightSum_pos hw ⟨p, Finset.mem_insert_self _ _⟩
      have hle_qU : 2 * (E₁₂.card : ℝ) / weightSum w C ≤ clusterQuality G w U := by
        rw [clusterQuality_eq]
        have hcard_le' : (E₁₂.card : ℝ) ≤ ((innerEdges G U).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hE₁₂_sub
        calc
          2 * (E₁₂.card : ℝ) / weightSum w C
              ≤ 2 * ((innerEdges G U).card : ℝ) / weightSum w C :=
                div_le_div_of_nonneg_right (by linarith) hwC_pos.le
          _ ≤ 2 * ((innerEdges G U).card : ℝ) / weightSum w U :=
                div_le_div_of_nonneg_left (by positivity) hU_pos (weightSum_mono hw hU_sub)
      exact hle_qU.trans (hC₁_opt U hU_sub hU_S)
    -- Bound term 2: `2 * E₂₁.card / w(C) ≤ 3 q_w(C₁)`.
    have hterm2 : 2 * (E₂₁.card : ℝ) / weightSum w C ≤ 3 * clusterQuality G w C₁ := by
      have hE₂₁_sub : E₂₁ ⊆ ((C₂ ∩ S) ×ˢ (C₁ ∩ T)).image (fun st ↦ s(st.1, st.2)) := by
        intro e he
        obtain ⟨_, s, hs, t, ht, rfl⟩ := Finset.mem_filter.mp he
        exact Finset.mem_image.mpr ⟨(s, t), Finset.mem_product.mpr ⟨hs, ht⟩, rfl⟩
      have hE₂₁_card : E₂₁.card ≤ (C₂ ∩ S).card * (C₁ ∩ T).card := by
        calc
          E₂₁.card ≤ (((C₂ ∩ S) ×ˢ (C₁ ∩ T)).image (fun st ↦ s(st.1, st.2))).card :=
            Finset.card_le_card hE₂₁_sub
          _ ≤ ((C₂ ∩ S) ×ˢ (C₁ ∩ T)).card := Finset.card_image_le
          _ = (C₂ ∩ S).card * (C₁ ∩ T).card := Finset.card_product _ _
      have hwC_ge : ((C₂ ∩ S).card : ℝ) * w p ≤ weightSum w C := by
        have hsub : C₂ ∩ S ⊆ C := fun x hx ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).1
        have hsub_CS : C₂ ∩ S ⊆ C ∩ S := fun x hx ↦
          Finset.mem_inter.mpr ⟨hsub hx, (Finset.mem_inter.mp hx).2⟩
        calc
          ((C₂ ∩ S).card : ℝ) * w p = ∑ _x ∈ C₂ ∩ S, w p := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ C₂ ∩ S, w x := Finset.sum_le_sum fun x hx ↦ hp_min x (hsub_CS hx)
          _ = weightSum w (C₂ ∩ S) := (weightSum_eq w (C₂ ∩ S)).symm
          _ ≤ weightSum w C := weightSum_mono hw hsub
      have hC₂_S_pos : (0 : ℝ) < ((C₂ ∩ S).card : ℝ) := by
        exact_mod_cast (by omega : 0 < (C₂ ∩ S).card)
      have hden_pos : 0 < ((C₂ ∩ S).card : ℝ) * w p := mul_pos hC₂_S_pos (hw p)
      have hE₂₁_cardR : (E₂₁.card : ℝ) ≤ ((C₂ ∩ S).card : ℝ) * ((C₁ ∩ T).card : ℝ) := by
        exact_mod_cast hE₂₁_card
      calc
        2 * (E₂₁.card : ℝ) / weightSum w C
            ≤ 2 * (((C₂ ∩ S).card : ℝ) * ((C₁ ∩ T).card : ℝ)) / weightSum w C :=
              div_le_div_of_nonneg_right (by linarith) hwC_pos.le
        _ ≤ 2 * (((C₂ ∩ S).card : ℝ) * ((C₁ ∩ T).card : ℝ)) / (((C₂ ∩ S).card : ℝ) * w p) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos hwC_ge
        _ = 2 * ((C₁ ∩ T).card : ℝ) / w p := by
              field_simp [hC₂_S_pos.ne', (hw p).ne']
        _ ≤ 3 * clusterQuality G w C₁ := hC₁_deg
    linarith

/-- Per-cluster strong induction: every subset `C ⊆ V` of an oriented bipartite graph `H` can be
decomposed into a star partial clustering `P` supported inside `C` with `q_w(C) ≤ 7 Q_w^0(P)`. -/
private lemma exists_star_decomposition_of_cluster [DecidableEq V] {H : SimpleGraph V} {w : V → ℝ}
    (hw : ∀ v, 0 < w v) {S T : Finset V} (hor : IsOrientedBipartite H w S T)
    (C : Finset V) :
    ∃ P : PartialClustering V,
      (∀ D ∈ P.parts, D ⊆ C) ∧
      (∀ D ∈ P.parts, (D ∩ S).card = 1) ∧
      (∀ D ∈ P.parts, weightSum w (D ∩ T) ≤ 2 * weightSum w (D ∩ S)) ∧
      (∀ D ∈ P.parts, ∀ s ∈ D ∩ S, ∀ t ∈ D ∩ T, H.Adj s t) ∧
      clusterQuality H w C ≤ 7 * partialClusteringQuality H w P := by
  classical
  induction hm : (C ∩ S).card using Nat.strong_induction_on generalizing C with
  | ind m ih =>
    by_cases hm0 : m = 0
    · refine ⟨PartialClustering.empty V, by simp, by simp, by simp, by simp, ?_⟩
      have hCS_emp : C ∩ S = ∅ := Finset.card_eq_zero.mp (hm.trans hm0)
      have hemp : innerEdges H C = ∅ := by
        ext e
        rw [mem_innerEdges_iff]
        simp only [notMem_empty, iff_false, not_and]
        intro he hall
        induction e using Sym2.ind with
        | _ u v =>
          rcases hor.1.2.2 u v he with ⟨huS, _⟩ | ⟨_, hvS⟩
          · have hu : u ∈ C ∩ S := Finset.mem_inter.mpr ⟨hall u (Sym2.mem_mk_left u v), huS⟩
            rw [hCS_emp] at hu; exact Finset.notMem_empty u hu
          · have hv : v ∈ C ∩ S := Finset.mem_inter.mpr ⟨hall v (Sym2.mem_mk_right u v), hvS⟩
            rw [hCS_emp] at hv; exact Finset.notMem_empty v hv
      rw [clusterQuality_eq, hemp, Finset.card_empty, partialClusteringQuality_eq]
      simp
    · by_cases hm1 : m = 1
      · obtain ⟨C', hsub, hC'S, hwt, hadj, hq⟩ :=
          exists_bounded_weight_subcluster hw hor (hm.trans hm1)
        have hC'_ne : C'.Nonempty := by
          obtain ⟨s, hs⟩ := Finset.card_pos.mp (show 0 < (C' ∩ S).card by omega)
          exact ⟨s, (Finset.mem_inter.mp hs).1⟩
        let P : PartialClustering V :=
          { parts := {C'}
            pairwiseDisjoint := by simp
            nonempty_of_mem := fun D hD ↦ by rw [Finset.mem_singleton] at hD; exact hD ▸ hC'_ne }
        refine ⟨P, by simp [P, hsub], by simp [P, hC'S], by simp [P, hwt], ?_, ?_⟩
        · intro D hD
          rw [Finset.mem_singleton.mp hD]
          exact hadj
        rw [partialClusteringQuality_eq]
        simp only [P, Finset.sum_singleton]
        have hnonneg := clusterQuality_nonneg H hw C'
        linarith
      · have hm2 : 1 < (C ∩ S).card := by omega
        obtain ⟨C₁, C₂, hdisj, hunion, hC₁_ne, _, hC₁_S, hC₁_wt, hC₁_adj, hsplit⟩ :=
          exists_split_cluster hw hor hm2
        have hC₂_card_lt : (C₂ ∩ S).card < m := by
          have hdisjS : Disjoint (C₁ ∩ S) (C₂ ∩ S) :=
            hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
          have hunionS : (C₁ ∩ S) ∪ (C₂ ∩ S) = C ∩ S := by
            rw [← Finset.union_inter_distrib_right, hunion]
          have hsum := Finset.card_union_of_disjoint hdisjS
          rw [hunionS, hm, hC₁_S] at hsum
          omega
        obtain ⟨P₂, hP₂_sub, hP₂_S, hP₂_wt, hP₂_adj, hP₂_q⟩ :=
          ih (C₂ ∩ S).card hC₂_card_lt C₂ rfl
        have hC₁_not_P₂ : C₁ ∉ P₂.parts := by
          intro hmem
          obtain ⟨x, hx⟩ := hC₁_ne
          exact Finset.disjoint_left.mp hdisj hx (hP₂_sub C₁ hmem hx)
        let P : PartialClustering V :=
          { parts := insert C₁ P₂.parts
            pairwiseDisjoint := by
              intro A hA B hB hAB
              simp only [Finset.coe_insert, Set.mem_insert_iff] at hA hB
              rcases hA with rfl | hA <;> rcases hB with rfl | hB
              · exact absurd rfl hAB
              · exact hdisj.mono_right (hP₂_sub B hB)
              · exact (hdisj.mono_right (hP₂_sub A hA)).symm
              · exact P₂.disjoint_of_ne hA hB hAB
            nonempty_of_mem := fun D hD ↦ by
              rcases Finset.mem_insert.mp hD with rfl | hD
              · exact hC₁_ne
              · exact P₂.nonempty_of_mem D hD }
        have hC₁_sub_C : C₁ ⊆ C := hunion ▸ Finset.subset_union_left
        have hC₂_sub_C : C₂ ⊆ C := hunion ▸ Finset.subset_union_right
        refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
        · intro D hD
          rcases Finset.mem_insert.mp hD with rfl | hD
          · exact hC₁_sub_C
          · exact (hP₂_sub D hD).trans hC₂_sub_C
        · intro D hD
          rcases Finset.mem_insert.mp hD with rfl | hD
          · exact hC₁_S
          · exact hP₂_S D hD
        · intro D hD
          rcases Finset.mem_insert.mp hD with rfl | hD
          · exact hC₁_wt
          · exact hP₂_wt D hD
        · intro D hD
          rcases Finset.mem_insert.mp hD with rfl | hD
          · exact hC₁_adj
          · exact hP₂_adj D hD
        · rw [partialClusteringQuality_eq]
          simp only [P, Finset.sum_insert hC₁_not_P₂, ← partialClusteringQuality_eq]
          linarith

/-- Lemma `lem:stars` (`main.tex:357-366`, proof `main.tex:468-486`):
for any oriented bipartite graph `H = ((S, T), E, w)` with positive vertex weights `w`, there
exists a partial clustering `P` of `V` such that:
(i) `|C ∩ S| = 1` for every `C ∈ P`,
(ii) `w(C ∩ T) ≤ 2 w(C ∩ S)` for every `C ∈ P`,
(ii') every `t ∈ C ∩ T` is adjacent in `H` to the unique vertex `s ∈ C ∩ S`, and
(iii) `Q_w^0(P) ≥ Q_w^0(Opt_H^0) / 7`. -/
theorem exists_star_partialClustering [DecidableEq V] {H : SimpleGraph V} {w : V → ℝ}
    (hw : ∀ v, 0 < w v) {S T : Finset V} (hor : IsOrientedBipartite H w S T) :
    ∃ P : PartialClustering V,
      (∀ C ∈ P.parts, (C ∩ S).card = 1) ∧
      (∀ C ∈ P.parts, weightSum w (C ∩ T) ≤ 2 * weightSum w (C ∩ S)) ∧
      (∀ C ∈ P.parts, ∀ s ∈ C ∩ S, ∀ t ∈ C ∩ T, H.Adj s t) ∧
      optQuality H w 0 / 7 ≤ partialClusteringQuality H w P := by
  classical
  obtain ⟨𝒞opt, hopt⟩ := exists_optClustering H w 0
  choose decomp hsub hS hwt hadj hq using
    fun C : Finset V ↦ exists_star_decomposition_of_cluster hw hor C
  let allParts : Finset (Finset V) := 𝒞opt.parts.biUnion (fun C ↦ (decomp C).parts)
  have hdisj_fam :
      Set.PairwiseDisjoint (𝒞opt.parts : Set (Finset V)) (fun C ↦ (decomp C).parts) := by
    intro C₁ h₁ C₂ h₂ hne
    change Disjoint (decomp C₁).parts (decomp C₂).parts
    rw [Finset.disjoint_left]
    intro D hD₁ hD₂
    obtain ⟨x, hx⟩ := (decomp C₁).nonempty_of_mem D hD₁
    exact Finset.disjoint_left.mp (𝒞opt.supIndep.pairwiseDisjoint h₁ h₂ hne)
      (hsub C₁ D hD₁ hx) (hsub C₂ D hD₂ hx)
  let P : PartialClustering V :=
    { parts := allParts
      pairwiseDisjoint := by
        intro D₁ hD₁ D₂ hD₂ hne
        obtain ⟨C₁, hC₁, hD₁'⟩ := Finset.mem_biUnion.mp hD₁
        obtain ⟨C₂, hC₂, hD₂'⟩ := Finset.mem_biUnion.mp hD₂
        by_cases hCeq : C₁ = C₂
        · subst hCeq
          exact (decomp C₁).disjoint_of_ne hD₁' hD₂' hne
        · exact (𝒞opt.supIndep.pairwiseDisjoint hC₁ hC₂ hCeq).mono
            (hsub C₁ D₁ hD₁') (hsub C₂ D₂ hD₂')
      nonempty_of_mem := by
        intro D hD
        obtain ⟨C, _, hD'⟩ := Finset.mem_biUnion.mp hD
        exact (decomp C).nonempty_of_mem D hD' }
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro D hD
    obtain ⟨C, _, hD'⟩ := Finset.mem_biUnion.mp hD
    exact hS C D hD'
  · intro D hD
    obtain ⟨C, _, hD'⟩ := Finset.mem_biUnion.mp hD
    exact hwt C D hD'
  · intro D hD
    obtain ⟨C, _, hD'⟩ := Finset.mem_biUnion.mp hD
    exact hadj C D hD'
  · have hQ_P : partialClusteringQuality H w P =
        ∑ C ∈ 𝒞opt.parts, partialClusteringQuality H w (decomp C) := by
      rw [partialClusteringQuality_eq]
      change ∑ D ∈ allParts, clusterQuality H w D = _
      rw [Finset.sum_biUnion hdisj_fam]
      refine Finset.sum_congr rfl fun C _ ↦ (partialClusteringQuality_eq H w (decomp C)).symm
    have h7 : optQuality H w 0 ≤ 7 * partialClusteringQuality H w P := by
      rw [← hopt, clusteringQuality_zero_eq, hQ_P, Finset.mul_sum]
      exact Finset.sum_le_sum fun C _ ↦ hq C
    linarith

end StarReduction

end Papers.arxiv_2212_14334

