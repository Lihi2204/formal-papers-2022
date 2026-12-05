module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akbar Ali, Abeer M. Albalahi, Abdulaziz M.
   Alanazi, Akhlaq A. Bhatti, Amjad E. Hamza, "On the Maximum Sigma Index of k-Cyclic Graphs",
   arXiv:2207.04101, https://arxiv.org/abs/2207.04101. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04101.Defs
public import Papers.arxiv_2207_04101.SigmaBound
public import Papers.arxiv_2207_04101.MaxDegree
public import Papers.arxiv_2207_04101.ZagrebBound
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maximum Sigma Index of Connected $k$-Cyclic Graphs (Theorem 4 and Corollary 1)

Proves the main results of Ali, Albalahi, Alanazi, Bhatti, and Hamza,
*On the Maximum Sigma Index of $k$-Cyclic Graphs* (`arXiv:2207.04101`):

- `sigmaIrregularity_eq_of_universal_vertex`: the universal-vertex decomposition identity
  Eq. (8), expressing $\sigma(G)$ in terms of $M_1(G - v)$ and $\sigma(G - v)$
  when $d_v = n - 1$.
- `sigmaIrregularity_extremalGraph`: exact formula for $\sigma(H_{n,k})$.
- `theorem_sigma_kCyclic_upper_bound` and `theorem_sigma_kCyclic_eq_iff`: Theorem 4,
  establishing
  $\sigma(G) \le (n-1)(n-2)^2 - 2k(2n-5) + k^2(k-1)$ for every connected $k$-cyclic graph $G$
  of order $n \ge 4$ with $0 \le k \le n - 2$, with equality if and only if $G \simeq_g H_{n,k}$.
- `corollary_extremalGraph_unique_max` and `corollary_extremalGraph_unique_max_fin`: Corollary 1,
  showing that $H_{n,k}$ uniquely maximizes $\sigma$ over connected $k$-cyclic graphs of order $n$.
- `main_hypotheses_nonvacuous`: joint non-vacuity witness on `Fin 5` with $k = 2$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2207_04101

open SimpleGraph Finset

section UniversalVertexDecomposition

variable {V : Type*} [Fintype V]

/-- If `v` has degree `|V| - 1` in `G`, then `v` is adjacent to every other vertex of `G`. -/
private lemma adj_of_degree_eq_card_sub_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} (hv : G.degree v = Fintype.card V - 1) {w : V} (hw : w ≠ v) :
    G.Adj v w := by
  classical
  have hsub : G.neighborFinset v = Finset.univ.erase v := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      exact Finset.mem_erase.mpr
        ⟨((G.mem_neighborFinset v x).mp hx).ne.symm, Finset.mem_univ x⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
        card_neighborFinset_eq_degree, hv]
  have hmem : w ∈ G.neighborFinset v := by
    rw [hsub]
    exact Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩
  exact (G.mem_neighborFinset v w).mp hmem

/-- When `v` is a universal vertex of `G`, every other vertex `w` satisfies
`G.degree w = (G - v).degree w + 1`. -/
private lemma degree_eq_induce_degree_add_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} (hv : G.degree v = Fintype.card V - 1) [Fintype {w : V | w ≠ v}]
    (w : {w : V | w ≠ v}) :
    G.degree w.val = (G.induce {x : V | x ≠ v}).degree w + 1 := by
  classical
  let G' := G.induce {x : V | x ≠ v}
  have hvw : G.Adj w.val v := (adj_of_degree_eq_card_sub_one G hv w.property).symm
  have hN : G.neighborFinset w.val = insert v ((G'.neighborFinset w).image Subtype.val) := by
    ext x
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_image, G',
      SimpleGraph.induce_adj]
    constructor
    · intro hwx
      by_cases hxv : x = v
      · exact Or.inl hxv
      · exact Or.inr ⟨⟨x, hxv⟩, hwx, rfl⟩
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · exact hvw
      · exact hy
  have hv_not : v ∉ (G'.neighborFinset w).image Subtype.val := by
    intro h
    rcases Finset.mem_image.mp h with ⟨y, _, hy⟩
    exact y.property hy
  rw [← card_neighborFinset_eq_degree, hN, Finset.card_insert_of_notMem hv_not,
    Finset.card_image_of_injective _ Subtype.val_injective, card_neighborFinset_eq_degree]

/-- Cardinality of `{w : V | w ≠ v}` equals `Fintype.card V - 1`. -/
private lemma card_subtype_ne (v : V) [Fintype {w : V | w ≠ v}] :
    Fintype.card {w : V | w ≠ v} = Fintype.card V - 1 := by
  classical
  have hbij : #(Finset.univ : Finset {w : V | w ≠ v}) = #(Finset.univ.erase v) := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x _
      exact Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ x.val⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro y hy
      exact ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩
  rw [Finset.card_univ] at hbij
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- Universal-vertex decomposition identity (Eq. (8) in `28May22_SigmaIndex.tex:274`):
if `v` has degree `n - 1` in a graph `G` of order `n`, and `G' = G - v` has `k` edges, then
`G.sigmaIrregularity = (n - 1) * (n - 2)^2 - 4 * k * (n - 2) + M_1(G') + σ(G')`. -/
theorem sigmaIrregularity_eq_of_universal_vertex (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} (hv : G.degree v = Fintype.card V - 1) [Fintype {w : V | w ≠ v}] :
    let G' := G.induce {w : V | w ≠ v}
    let n : ℝ := Fintype.card V
    let k : ℝ := #G'.edgeFinset
    G.sigmaIrregularity =
      (n - 1) * (n - 2) ^ 2 - 4 * k * (n - 2) + G'.firstZagrebIndex + G'.sigmaIrregularity := by
  classical
  intro G' n k
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  let f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun a b => ((G.degree a : ℝ) - G.degree b) ^ 2, fun _ _ => by ring⟩
  let S : Finset (Sym2 V) :=
    (Finset.univ : Finset {w : V | w ≠ v}).image (fun w => s(v, w.val))
  let T : Finset (Sym2 V) := G'.edgeFinset.image (Sym2.map Subtype.val)
  have hdisj : Disjoint T S := by
    rw [Finset.disjoint_left]
    intro e heT heS
    rcases Finset.mem_image.mp heT with ⟨e', _, rfl⟩
    rcases Finset.mem_image.mp heS with ⟨w, _, hw⟩
    induction e' using Sym2.ind with
    | _ a b =>
      change s(v, w.val) = s(a.val, b.val) at hw
      rcases Sym2.eq_iff.mp hw with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact a.property h1.symm
      · exact b.property h2.symm
  have hunion : T ∪ S = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_union, T, S, Finset.mem_image, Finset.mem_univ, true_and,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      constructor
      · rintro (⟨e', he', heq⟩ | ⟨w, heq⟩)
        · induction e' using Sym2.ind with
          | _ x y =>
            change s(x.val, y.val) = s(a, b) at heq
            rw [SimpleGraph.mem_edgeSet] at he'
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he'
            · exact he'.symm
        · have hvw : G.Adj v w.val := adj_of_degree_eq_card_sub_one G hv w.property
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hvw
          · exact hvw.symm
      · intro hab
        by_cases ha : a = v
        · subst ha
          exact Or.inr ⟨⟨b, hab.ne.symm⟩, rfl⟩
        · by_cases hb : b = v
          · subst hb
            exact Or.inr ⟨⟨a, hab.ne⟩, Sym2.eq_swap⟩
          · exact Or.inl ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩
  have hsig : G.sigmaIrregularity = (∑ e ∈ T, f e) + (∑ e ∈ S, f e) := by
    rw [SimpleGraph.sigmaIrregularity_eq_sum_edgeFinset, ← hunion,
      Finset.sum_union hdisj]
  have hT_sum : ∑ e ∈ T, f e = G'.sigmaIrregularity := by
    rw [SimpleGraph.sigmaIrregularity_eq_sum_edgeFinset]
    rw [Finset.sum_image (fun e₁ _ e₂ _ h => Sym2.map.injective Subtype.val_injective h)]
    refine Finset.sum_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | _ a b =>
      change ((G.degree a.val : ℝ) - G.degree b.val) ^ 2 = ((G'.degree a : ℝ) - G'.degree b) ^ 2
      have ha : (G.degree a.val : ℝ) = (G'.degree a : ℝ) + 1 := by
        exact_mod_cast degree_eq_induce_degree_add_one G hv a
      have hb : (G.degree b.val : ℝ) = (G'.degree b : ℝ) + 1 := by
        exact_mod_cast degree_eq_induce_degree_add_one G hv b
      rw [ha, hb]
      ring
  have hS_inj : ∀ w₁ ∈ (Finset.univ : Finset {w : V | w ≠ v}),
      ∀ w₂ ∈ (Finset.univ : Finset {w : V | w ≠ v}),
        s(v, w₁.val) = s(v, w₂.val) → w₁ = w₂ := by
    intro w₁ _ w₂ _ h
    rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h1, _⟩
    · exact Subtype.ext h
    · exact False.elim (w₂.property h1.symm)
  have hS_sum : ∑ e ∈ S, f e =
      (n - 1) * (n - 2) ^ 2 - 4 * k * (n - 2) + G'.firstZagrebIndex := by
    rw [Finset.sum_image hS_inj]
    have hdv_real : (G.degree v : ℝ) = n - 1 := by
      dsimp only [n]
      rw [hv, Nat.cast_sub hn1, Nat.cast_one]
    have hterm : ∀ w : {w : V | w ≠ v},
        f s(v, w.val) = (n - 2) ^ 2 - 2 * (n - 2) * (G'.degree w : ℝ) +
          (G'.degree w : ℝ) ^ 2 := by
      intro w
      simp only [f, Sym2.lift_mk]
      have hw : (G.degree w.val : ℝ) = (G'.degree w : ℝ) + 1 := by
        exact_mod_cast degree_eq_induce_degree_add_one G hv w
      rw [hdv_real, hw]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, card_subtype_ne v, Nat.cast_sub hn1, Nat.cast_one,
      ← Finset.mul_sum]
    have hdegsum : ∑ w : {w : V | w ≠ v}, (G'.degree w : ℝ) = 2 * k := by
      have hnat := SimpleGraph.sum_degrees_eq_twice_card_edges G'
      have hcast : ((∑ w : {w : V | w ≠ v}, G'.degree w : ℕ) : ℝ) =
          ((2 * #G'.edgeFinset : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    have hM1 : ∑ w : {w : V | w ≠ v}, (G'.degree w : ℝ) ^ 2 = G'.firstZagrebIndex :=
      (SimpleGraph.firstZagrebIndex_eq_sum_degree_sq G').symm
    rw [hdegsum, hM1]
    dsimp only [n]
    ring
  rw [hsig, hT_sum, hS_sum]
  ring

/-- Exact formula for the $\sigma$-irregularity of the extremal graph `extremalGraph n k`
($H_{n,k}$) for `4 ≤ n` and `k ≤ n - 2`. -/
theorem sigmaIrregularity_extremalGraph {n k : ℕ} (hn : 4 ≤ n) (hk : k ≤ n - 2) :
    (extremalGraph n k).sigmaIrregularity =
      ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 - 2 * (k : ℝ) * (2 * (n : ℝ) - 5) +
        (k : ℝ) ^ 2 * ((k : ℝ) - 1) := by
  classical
  have hdeg : (extremalGraph n k).degree ⟨0, by omega⟩ = Fintype.card (Fin n) - 1 := by
    rw [Fintype.card_fin, degree_extremalGraph_zero (by omega)]
  have hdecomp := sigmaIrregularity_eq_of_universal_vertex (extremalGraph n k) hdeg
  dsimp only at hdecomp
  rw [Fintype.card_fin] at hdecomp
  let G' := (extremalGraph n k).induce {w : Fin n | w ≠ ⟨0, by omega⟩}
  let hiso := extremalGraphInduceNeZeroIso (n := n) (k := k) (by omega)
  have hcard : #G'.edgeFinset = k := by
    have h1 := card_edgeFinset_induce_ne (extremalGraph n k) ⟨0, by omega⟩
    change #G'.edgeFinset + (extremalGraph n k).degree ⟨0, by omega⟩ =
      #(extremalGraph n k).edgeFinset at h1
    rw [card_edgeFinset_extremalGraph hn hk, degree_extremalGraph_zero (by omega)] at h1
    omega
  have hM1 : G'.firstZagrebIndex = (k : ℝ) * ((k : ℝ) + 1) := by
    rw [SimpleGraph.Iso.firstZagrebIndex_eq hiso, firstZagrebIndex_starPlusIsolated (by omega)]
  have hsig : G'.sigmaIrregularity = (k : ℝ) * ((k : ℝ) - 1) ^ 2 := by
    rw [SimpleGraph.Iso.sigmaIrregularity_eq hiso, sigmaIrregularity_starPlusIsolated (by omega)]
  rw [hdecomp, hcard, hM1, hsig]
  ring

end UniversalVertexDecomposition

section MainResults

variable {V : Type*} [Fintype V]

/-- Helper for Theorem 4 when `G` has a universal vertex (`Δ(G) = n - 1`). -/
private lemma sigma_kCyclic_upper_bound_and_eq_of_maxDegree (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hn : 4 ≤ Fintype.card V) (hk : k ≤ Fintype.card V - 2)
    (hG : IsConnectedKCyclic G k) (hΔ : G.maxDegree = Fintype.card V - 1) :
    G.sigmaIrregularity ≤
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) ^ 2 -
        2 * (k : ℝ) * (2 * (Fintype.card V : ℝ) - 5) + (k : ℝ) ^ 2 * ((k : ℝ) - 1) ∧
    (G.sigmaIrregularity =
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) ^ 2 -
        2 * (k : ℝ) * (2 * (Fintype.card V : ℝ) - 5) + (k : ℝ) ^ 2 * ((k : ℝ) - 1) ↔
      Nonempty (G ≃g extremalGraph (Fintype.card V) k)) := by
  classical
  set n := Fintype.card V
  have : Nonempty V := hG.connected.nonempty
  obtain ⟨v, hv_deg⟩ := G.exists_maximal_degree_vertex
  have hv : G.degree v = n - 1 := hv_deg.symm.trans hΔ
  let G' := G.induce {w : V | w ≠ v}
  have hcard' : #G'.edgeFinset = k := by
    have h1 := card_edgeFinset_induce_ne G v
    change #G'.edgeFinset + G.degree v = #G.edgeFinset at h1
    have h2 := hG.card_edgeFinset
    omega
  have hcardV' : Fintype.card {w : V | w ≠ v} = n - 1 := card_subtype_ne v
  have hm' : #G'.edgeFinset ≤ Fintype.card {w : V | w ≠ v} - 1 := by omega
  have hdecomp := sigmaIrregularity_eq_of_universal_vertex G hv
  dsimp only at hdecomp
  have hM1_le : G'.firstZagrebIndex ≤ (k : ℝ) * ((k : ℝ) + 1) := by
    simpa [hcard'] using lemma_firstZagrebIndex_upper_bound G'
  have hsig_le : G'.sigmaIrregularity ≤ (k : ℝ) * ((k : ℝ) - 1) ^ 2 := by
    simpa [hcard'] using lemma_sigma_upper_bound G' hm'
  have halg : ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 - 4 * (k : ℝ) * ((n : ℝ) - 2) +
      (k : ℝ) * ((k : ℝ) + 1) + (k : ℝ) * ((k : ℝ) - 1) ^ 2 =
      ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 - 2 * (k : ℝ) * (2 * (n : ℝ) - 5) +
        (k : ℝ) ^ 2 * ((k : ℝ) - 1) := by
    ring
  rw [hcard'] at hdecomp
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hsig_eq :
        G'.sigmaIrregularity = (#G'.edgeFinset : ℝ) * ((#G'.edgeFinset : ℝ) - 1) ^ 2 := by
      rw [hcard']
      linarith
    have hiso' : Nonempty (G' ≃g starPlusIsolated (Fintype.card {w : V | w ≠ v}) #G'.edgeFinset) :=
      (lemma_sigma_upper_bound_eq_iff_iso G' hm').mp hsig_eq
    rw [hcardV', hcard'] at hiso'
    exact (iso_extremalGraph_iff G hn).mpr ⟨v, hv, hiso'⟩
  · rintro ⟨e⟩
    rw [SimpleGraph.Iso.sigmaIrregularity_eq e, sigmaIrregularity_extremalGraph hn hk]

/-- **Theorem 4** (inequality part): for `4 ≤ n` and `0 ≤ k ≤ n - 2`,
every connected $k$-cyclic graph `G` of order `n` satisfies
`σ(G) ≤ (n - 1) * (n - 2)^2 - 2 * k * (2 * n - 5) + k^2 * (k - 1)`. -/
theorem theorem_sigma_kCyclic_upper_bound (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hn : 4 ≤ Fintype.card V) (hk : k ≤ Fintype.card V - 2) (hG : IsConnectedKCyclic G k) :
    G.sigmaIrregularity ≤
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) ^ 2 -
        2 * (k : ℝ) * (2 * (Fintype.card V : ℝ) - 5) + (k : ℝ) ^ 2 * ((k : ℝ) - 1) := by
  have : Nonempty V := hG.connected.nonempty
  have hle : G.maxDegree ≤ Fintype.card V - 1 := by
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have := G.degree_lt_card_verts v
    omega
  by_cases hΔ : G.maxDegree = Fintype.card V - 1
  · exact (sigma_kCyclic_upper_bound_and_eq_of_maxDegree G hn hk hG hΔ).1
  · have hlt : G.maxDegree < Fintype.card V - 1 := lt_of_le_of_ne hle hΔ
    obtain ⟨GStar, _, hGStar, hΔStar, hσ_lt⟩ :=
      exists_maxDegree_eq_card_sub_one_sigmaIrregularity_gt G hG hlt
    have hStar_le := (sigma_kCyclic_upper_bound_and_eq_of_maxDegree GStar hn hk hGStar hΔStar).1
    linarith

/-- **Theorem 4** (equality characterization): for `4 ≤ n` and
`0 ≤ k ≤ n - 2`, a connected $k$-cyclic graph `G` of order `n` attains the upper bound
`(n - 1) * (n - 2)^2 - 2 * k * (2 * n - 5) + k^2 * (k - 1)` if and only if `G ≃g H_{n,k}`. -/
theorem theorem_sigma_kCyclic_eq_iff (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hn : 4 ≤ Fintype.card V) (hk : k ≤ Fintype.card V - 2) (hG : IsConnectedKCyclic G k) :
    G.sigmaIrregularity =
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) ^ 2 -
        2 * (k : ℝ) * (2 * (Fintype.card V : ℝ) - 5) + (k : ℝ) ^ 2 * ((k : ℝ) - 1) ↔
      Nonempty (G ≃g extremalGraph (Fintype.card V) k) := by
  have : Nonempty V := hG.connected.nonempty
  have hle : G.maxDegree ≤ Fintype.card V - 1 := by
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have := G.degree_lt_card_verts v
    omega
  by_cases hΔ : G.maxDegree = Fintype.card V - 1
  · exact (sigma_kCyclic_upper_bound_and_eq_of_maxDegree G hn hk hG hΔ).2
  · have hlt : G.maxDegree < Fintype.card V - 1 := lt_of_le_of_ne hle hΔ
    obtain ⟨GStar, _, hGStar, hΔStar, hσ_lt⟩ :=
      exists_maxDegree_eq_card_sub_one_sigmaIrregularity_gt G hG hlt
    have hStar_le := (sigma_kCyclic_upper_bound_and_eq_of_maxDegree GStar hn hk hGStar hΔStar).1
    constructor
    · intro heq
      linarith
    · rintro ⟨e⟩
      have hdeg0 : G.degree (e.symm ⟨0, by omega⟩) = Fintype.card V - 1 := by
        rw [SimpleGraph.Iso.degree_eq e.symm ⟨0, by omega⟩,
          degree_extremalGraph_zero (by omega)]
      have hge := G.degree_le_maxDegree (e.symm ⟨0, by omega⟩)
      omega

/-- **Corollary 1** (general vertex type): for `4 ≤ |V|` and `0 ≤ k ≤ |V| - 2`,
`extremalGraph |V| k` ($H_{n,k}$) uniquely achieves the maximum $\sigma$-irregularity among all
connected $k$-cyclic graphs of order `|V|`. -/
theorem corollary_extremalGraph_unique_max (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hn : 4 ≤ Fintype.card V) (hk : k ≤ Fintype.card V - 2) (hG : IsConnectedKCyclic G k) :
    G.sigmaIrregularity ≤ (extremalGraph (Fintype.card V) k).sigmaIrregularity ∧
      (G.sigmaIrregularity = (extremalGraph (Fintype.card V) k).sigmaIrregularity ↔
        Nonempty (G ≃g extremalGraph (Fintype.card V) k)) := by
  rw [sigmaIrregularity_extremalGraph hn hk]
  exact ⟨theorem_sigma_kCyclic_upper_bound G hn hk hG, theorem_sigma_kCyclic_eq_iff G hn hk hG⟩

/-- **Corollary 1** (fixed order `n` on `Fin n`): for `4 ≤ n` and `0 ≤ k ≤ n - 2`,
`extremalGraph n k` ($H_{n,k}$) is a connected $k$-cyclic graph on `Fin n` that uniquely
possesses the maximum $\sigma$-irregularity over all connected $k$-cyclic graphs of order `n`. -/
theorem corollary_extremalGraph_unique_max_fin {n k : ℕ} (hn : 4 ≤ n) (hk : k ≤ n - 2) :
    IsConnectedKCyclic (extremalGraph n k) k ∧
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        IsConnectedKCyclic G k →
          G.sigmaIrregularity ≤ (extremalGraph n k).sigmaIrregularity ∧
            (G.sigmaIrregularity = (extremalGraph n k).sigmaIrregularity ↔
              Nonempty (G ≃g extremalGraph n k)) := by
  refine ⟨extremalGraph_isConnectedKCyclic hn hk, fun G _ hG => ?_⟩
  rw [sigmaIrregularity_extremalGraph hn hk]
  have hn' : 4 ≤ Fintype.card (Fin n) := by simpa using hn
  have hk' : k ≤ Fintype.card (Fin n) - 2 := by simpa using hk
  refine ⟨?_, ?_⟩
  · have h := theorem_sigma_kCyclic_upper_bound G hn' hk' hG
    rw [Fintype.card_fin] at h
    exact h
  · have h := theorem_sigma_kCyclic_eq_iff G hn' hk' hG
    rw [Fintype.card_fin] at h
    exact h

end MainResults

section NonVacuity

/-- Joint non-vacuity witness for the main theorems: on `Fin 5` with `k = 2`, the extremal
bicyclic graph `extremalGraph 5 2` ($H_{5,2}$) satisfies all hypotheses of Theorem 4, Corollary 1,
and Lemma 2, and attains $\sigma(H_{5,2}) = 20$. -/
theorem main_hypotheses_nonvacuous :
    4 ≤ Fintype.card (Fin 5) ∧
    2 ≤ Fintype.card (Fin 5) - 2 ∧
    IsConnectedKCyclic (extremalGraph 5 2) 2 ∧
    (extremalGraph 5 2).maxDegree = Fintype.card (Fin 5) - 1 ∧
    (extremalGraph 5 2).sigmaIrregularity = 20 := by
  have hconn : IsConnectedKCyclic (extremalGraph 5 2) 2 :=
    extremalGraph_isConnectedKCyclic (n := 5) (k := 2) (by omega) (by omega)
  have hsig : (extremalGraph 5 2).sigmaIrregularity = 20 := by
    rw [sigmaIrregularity_extremalGraph (n := 5) (k := 2) (by omega) (by omega)]
    norm_num
  have hdeg : (extremalGraph 5 2).maxDegree = Fintype.card (Fin 5) - 1 := by
    refine lemma_maxDegree_eq_card_sub_one_of_isMax (extremalGraph 5 2) hconn fun H _ hH => ?_
    exact ((corollary_extremalGraph_unique_max_fin (n := 5) (k := 2) (by omega) (by omega)).2
      H hH).1
  exact ⟨by simp, by simp, hconn, hdeg, hsig⟩

end NonVacuity

end Papers.arxiv_2207_04101

end
