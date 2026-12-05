module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Bennett, Ryan Cushman, Andrzej
   Dudek, Elizabeth Sprangel, "A note on non-isomorphic edge-color classes in random graphs",
   arXiv:2210.02301, https://arxiv.org/abs/2210.02301, DOI:
   https://doi.org/10.1007/s00373-024-02861-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2210_02301.Defs
public import Papers.arxiv_2210_02301.VerySparseMoment
public import Papers.arxiv_2210_02301.VerySparsePacking

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Very Sparse Regime: Refutation of the Universal Upper Bound for $k \ge 7$

Formalizes a refutation under standard Lean axioms of the universal upper bound claimed in
Theorem 1.4 (`main.tex:295–301`, `arXiv:2210.02301`) for all $k \ge 7$, together with an explicit
standing-hypothesis non-vacuity witness showing that the very sparse regime hypotheses
$n^{-k/(k-1)} \ll p(n) \ll n^{-(k+1)/k}$ are jointly inhabited for every $k \ge 2$ (and in
particular at $k = 7$ with $p_0(n) = \min(1, n^{-23/20})$).

For $k \ge 7$, $\ell = \ell(k) \ge 4$ allows packing isolated copies of the 4-vertex star $K_{1,3}$
alongside path trees:
- For $\ell = 4$ ($k \in \{7, 8, 9, 10\}$), packing $(P_2, P_3, P_4, K_{1,3})$ yields a.a.s.
  $\tau(G) \ge c n^{13/5} p^{9/5}$, beating $n^{9/4} p^{3/2}$ by $(n^{7/6} p)^{3/10} \to \infty$.
- For $\ell \ge 5$ ($k \ge 11$), replacing $P_\ell$ by $K_{1,3}$ in $(P_2, \dots, P_\ell)$ yields
  a.a.s. $\tau(G) \ge c \cdot \mathrm{scale}(n) \cdot (np)^{-(\ell-4)/\ell}$, beating the claimed
  scale by $(np)^{-(\ell-4)/\ell} \to \infty$.

## Main declarations

- `Papers.arxiv_2210_02301.isTree_starGraph_four`: the 4-vertex star $K_{1,3}$ is a tree.
- `Papers.arxiv_2210_02301.tendsto_verySparse_beats_claimed_upper_of_ge_seven`: a.a.s.
  $\tau(G(n, p)) > K \cdot n^{(\ell+2)(\ell-1)/(2\ell)} p^{(\ell-1)/2}$ for all $k \ge 7$ and
  every $K \in \mathbb{R}$.
- `Papers.arxiv_2210_02301.counterexampleP`, `Papers.arxiv_2210_02301.counterexampleP_def`,
  `Papers.arxiv_2210_02301.coe_counterexampleP_seven`,
  `Papers.arxiv_2210_02301.verySparse_counterexample_p_valid`,
  `Papers.arxiv_2210_02301.verySparse_counterexample_p_seven_valid`,
  `Papers.arxiv_2210_02301.verySparse_standing_hypotheses_nonvacuous`: non-vacuity witnesses for
  all $k \ge 2$ and specifically at $k = 7$.
- `Papers.arxiv_2210_02301.thm_main_very_sparse_upper_false_for_ge_seven`,
  `Papers.arxiv_2210_02301.thm_main_very_sparse_false`: refutation of the claimed upper bound
  for every $k \ge 7$ and exact negation of the universal statement of Theorem 1.4.

## Source correspondence

- `main.tex` (`arXiv:2210.02301`), Section 1, Theorem 1.4
  (lines 295–301).

## Formalization Notes

Refutes the universal upper bound of Theorem 1.4 (`main.tex:295–301`) for all $k \ge 7$; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2210_02301

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped Asymptotics Finset Function ProbabilityTheory Topology unitInterval

/-! ### 1. The 4-Vertex Star Tree `K_{1,3}` and General Tree-Family Box Packing -/

section StarAndPacking

/-- The 4-vertex star graph `K_{1,3}` (`SimpleGraph.starGraph (0 : Fin 4)`) is a tree. -/
theorem isTree_starGraph_four : (SimpleGraph.starGraph (0 : Fin 4)).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.Connected.mk fun u v ↦ ?_, ?_⟩
  · have h0 (x : Fin 4) : (SimpleGraph.starGraph (0 : Fin 4)).Reachable 0 x := by
      by_cases hx : x = 0
      · subst hx; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by simp [SimpleGraph.starGraph_adj, Ne.symm hx])
    exact (h0 u).symm.trans (h0 v)
  · have hcard : Nat.card (SimpleGraph.starGraph (0 : Fin 4)).edgeSet = 3 := by
      rw [Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]; decide
    rw [hcard, Nat.card_fin]

private lemma isTree_of_iso {V W : Type*} [Finite V] [Finite W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (φ : G₁ ≃g G₂) (h : G₂.IsTree) : G₁.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card] at h ⊢
  refine ⟨φ.connected_iff.mpr h.1, ?_⟩
  rw [Nat.card_congr φ.mapEdgeSet, Nat.card_congr φ.toEquiv]; exact h.2

private lemma tree_monomial_antitone {r₁ r₂ : ℕ} (hr1 : 2 ≤ r₁) (hle : r₁ ≤ r₂)
    {n q : ℝ} (hn : 0 < n) (hq : 0 < q) (hnq : n * q ≤ 1) :
    n ^ r₂ * q ^ (r₂ - 1) ≤ n ^ r₁ * q ^ (r₁ - 1) := by
  have hpow : (n * q) ^ (r₂ - r₁) ≤ 1 := pow_le_one₀ (mul_nonneg hn.le hq.le) hnq
  have hfac : n ^ r₂ * q ^ (r₂ - 1) = (n ^ r₁ * q ^ (r₁ - 1)) * (n * q) ^ (r₂ - r₁) := by
    have h1 : r₁ + (r₂ - r₁) = r₂ := by omega
    have h2 : (r₁ - 1) + (r₂ - r₁) = r₂ - 1 := by omega
    rw [mul_pow, mul_mul_mul_comm, ← pow_add, ← pow_add, h1, h2]
  rw [hfac]; exact mul_le_of_le_one_right (by positivity) hpow

private lemma tendsto_treeFamily_box_lower {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {r : Fin m → ℕ} (hr2 : ∀ j, 2 ≤ r j) (hrk : ∀ j, r j ≤ k) (hr0 : r ⟨0, by omega⟩ = 2)
    {T : ∀ j : Fin m, SimpleGraph (Fin (r j))}
    (hT : ∀ j, (T j).IsTree) (hnoniso : Pairwise fun j₁ j₂ ↦ IsEmpty (T j₁ ≃g T j₂))
    {p : ℕ → unitInterval}
    (hp_lo : (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ)))
    (hp_hi : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-((k + 1 : ℝ) / (k : ℝ)))))
    (S₀ : ℕ → ℝ) (hS₀_top : Tendsto S₀ Filter.atTop Filter.atTop)
    (hS₀_div : ∀ j : Fin m, Tendsto
      (fun n : ℕ ↦ ((n : ℝ) ^ (r j) * (p n : ℝ) ^ (r j - 1)) / S₀ n)
      Filter.atTop Filter.atTop)
    (hS₀_prod : ∀ᶠ n : ℕ in Filter.atTop,
      ∏ j : Fin m, ((n : ℝ) ^ (r j) * (p n : ℝ) ^ (r j - 1)) = (S₀ n) ^ (m + 1)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | c₀ * S₀ n ≤ (maxNonIsoColors G : ℝ)})
        Filter.atTop (nhds 1) := by
  have hp_inv := isLittleO_inv_of_verySparse_hi hk hp_hi
  have hsingle (j : Fin m) : ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | c * (n : ℝ) ^ (r j) * (p n : ℝ) ^ (r j - 1) ≤
          (isolatedCopyCount (T j) G : ℝ)})
        Filter.atTop (nhds 1) := by
    have hch := tendsto_chebyshev_isolatedCopyCount (hr2 j) (hrk j) (hT j) hp_lo hp_inv
    obtain ⟨c, _, hc_pos, _, hsand⟩ := hch.1
    refine ⟨c / 2, div_pos hc_pos two_pos, tendsto_probReal_one_of_eventually_subset hch.2 ?_⟩
    filter_upwards [hsand] with n hn G hG
    have h1 := hn.1; have h2 := hG.1
    change (c / 2) * (n : ℝ) ^ (r j) * (p n : ℝ) ^ (r j - 1) ≤ (isolatedCopyCount (T j) G : ℝ)
    linarith
  choose c_lo hc_lo_pos hev using hsingle
  have hev_all : Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
      {G : SimpleGraph (Fin n) | ∀ j : Fin m,
        c_lo j * (n : ℝ) ^ (r j) * (p n : ℝ) ^ (r j - 1) ≤ (isolatedCopyCount (T j) G : ℝ)})
      Filter.atTop (nhds 1) := by
    refine (tendsto_probReal_iInter_one (p := p)
      (fun j n ↦ {G : SimpleGraph (Fin n) |
        c_lo j * (n : ℝ) ^ (r j) * (p n : ℝ) ^ (r j - 1) ≤ (isolatedCopyCount (T j) G : ℝ)})
      hev).congr fun n ↦ congrArg (G(Fin n, p n)).real (by ext G; simp)
  let m1 : ℕ := m + 1
  have hm1_pos : (0 : ℝ) < (m1 : ℝ) := by positivity
  let c_prod : ℝ := (∏ j : Fin m, (c_lo j / 2)) ^ (1 / (m1 : ℝ))
  have hc_prod_pos : 0 < c_prod :=
    Real.rpow_pos_of_pos (Finset.prod_pos fun j _ ↦ div_pos (hc_lo_pos j) two_pos) _
  let c₀ : ℝ := (1 / 2 : ℝ) ^ m1 * c_prod
  have hc₀_pos : 0 < c₀ := by positivity
  let j₀ : Fin m := ⟨0, by omega⟩
  let C_rem : ℝ := ∑ j : Fin m, (c_lo j / c_lo j₀) * ((r j - 1 : ℕ) : ℝ)
  have hall_ratio : ∀ᶠ n : ℕ in Filter.atTop, ∀ j : Fin m,
      4 * c_prod / c_lo j ≤ ((n : ℝ) ^ (r j) * (p n : ℝ) ^ (r j - 1)) / S₀ n := by
    rw [eventually_all]
    exact fun j ↦ (tendsto_atTop.mp (hS₀_div j)) (4 * c_prod / c_lo j)
  refine ⟨c₀, hc₀_pos, tendsto_probReal_one_of_eventually_subset hev_all ?_⟩
  filter_upwards [hall_ratio, hS₀_prod,
    (tendsto_atTop.mp hS₀_top) (max (1 / c₀) (C_rem / c_prod + 1)),
    (tendsto_order.mp (tendsto_np_zero_of_verySparse_hi hk hp_hi)).2 1 one_pos,
    eventually_ge_atTop (1 : ℕ), eventually_p_pos_of_verySparse_lo hp_lo]
    with n hrat hprod hS₀_ge hnp1 hn1 hp_pos G hG
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hS₀_pos : 0 < S₀ n := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / c₀)
    ((le_max_left _ _).trans hS₀_ge)
  let S : ℝ := c_prod * S₀ n
  have hS_pos : 0 < S := mul_pos hc_prod_pos hS₀_pos
  let N : Fin m → ℝ := fun j ↦ c_lo j * (n : ℝ) ^ (r j) * (p n : ℝ) ^ (r j - 1)
  have h4S (j : Fin m) : 4 * S ≤ N j := by
    have hrj := hrat j; rw [div_le_div_iff₀ (hc_lo_pos j) hS₀_pos] at hrj
    dsimp only [S, N]; linarith
  have hS_pow : 1 * ∏ j : Fin (m1 - 1), (N j / 2) = S ^ m1 := by
    rw [one_mul]
    have h1 : ∏ j : Fin m, (N j / 2) =
        (∏ j : Fin m, (c_lo j / 2)) * ∏ j : Fin m, ((n : ℝ) ^ (r j) * (p n : ℝ) ^ (r j - 1)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by dsimp only [N]; ring
    have hc_pow : c_prod ^ m1 = ∏ j : Fin m, (c_lo j / 2) := by
      rw [← Real.rpow_natCast c_prod m1, ← Real.rpow_mul
        (Finset.prod_nonneg fun j _ ↦ (div_pos (hc_lo_pos j) two_pos).le),
        one_div_mul_cancel hm1_pos.ne', Real.rpow_one]
    change ∏ j : Fin m, (N j / 2) = S ^ m1
    rw [h1, hprod, ← hc_pow, ← mul_pow]
  obtain ⟨hξ_le, hprod_le, hprod_ge⟩ :=
    path_box_product_bounds (ℓ := m1) (by omega) one_pos hS_pos N h4S hS_pow
  rw [one_mul] at hprod_le hprod_ge
  let ξ (j : Fin m) : ℕ := Nat.floor (N j / (4 * S))
  set M : ℕ := (∏ j : Fin m, (ξ j + 1)) - 1
  have hM_le_S : (M : ℝ) ≤ S :=
    (by exact_mod_cast Nat.sub_le _ 1 : (M : ℝ) ≤ _).trans hprod_le
  have hMξ_le (j : Fin m) : (M : ℝ) * (ξ j : ℝ) ≤ N j / 4 :=
    (mul_le_mul hM_le_S (hξ_le j) (Nat.cast_nonneg _) hS_pos.le).trans_eq
      (by field_simp [hS_pos.ne'])
  have hcap (j : Fin m) : M * ξ j ≤ isolatedCopyCount (T j) G := by
    have : ((M * ξ j : ℕ) : ℝ) ≤ (isolatedCopyCount (T j) G : ℝ) := by
      rw [Nat.cast_mul]; linarith [hMξ_le j, h4S j, hG j]
    exact_mod_cast this
  have hNj_le (j : Fin m) : N j ≤ (c_lo j / c_lo j₀) * N j₀ := by
    have hmon := tree_monomial_antitone le_rfl (hr2 j) hn_pos hp_pos hnp1.le
    dsimp only [N]; rw [hr0, mul_assoc, mul_assoc]
    calc c_lo j * ((n : ℝ) ^ r j * (p n : ℝ) ^ (r j - 1))
        ≤ c_lo j * ((n : ℝ) ^ 2 * (p n : ℝ) ^ (2 - 1)) :=
          mul_le_mul_of_nonneg_left hmon (hc_lo_pos j).le
      _ = (c_lo j / c_lo j₀) * (c_lo j₀ * ((n : ℝ) ^ 2 * (p n : ℝ) ^ (2 - 1))) := by
          field_simp [(hc_lo_pos j₀).ne']
  have hrem : M * ξ j₀ + ∑ j : Fin m, ξ j * (r j - 1) < isolatedCopyCount (T j₀) G := by
    have hsum_real : ((M * ξ j₀ + ∑ j : Fin m, ξ j * (r j - 1) : ℕ) : ℝ) < N j₀ := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
      have h2 : ∑ j : Fin m, ((ξ j * (r j - 1) : ℕ) : ℝ) ≤ (N j₀ / (4 * S)) * C_rem := by
        calc ∑ j : Fin m, ((ξ j * (r j - 1) : ℕ) : ℝ)
            ≤ ∑ j : Fin m, (((c_lo j / c_lo j₀) * N j₀) / (4 * S)) * ((r j - 1 : ℕ) : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [Nat.cast_mul]
                exact mul_le_mul_of_nonneg_right ((hξ_le j).trans
                  (div_le_div_of_nonneg_right (hNj_le j) (by positivity))) (Nat.cast_nonneg _)
          _ = (N j₀ / (4 * S)) * C_rem := by
              dsimp only [C_rem]; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hC_lt : C_rem < 3 * S := by
        have hC_nn : 0 ≤ C_rem := Finset.sum_nonneg fun j _ ↦
          mul_nonneg (div_nonneg (hc_lo_pos j).le (hc_lo_pos j₀).le) (Nat.cast_nonneg _)
        have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hS₀_ge) hc_prod_pos.le
        rw [mul_add, mul_div_cancel₀ _ hc_prod_pos.ne', mul_one] at this
        dsimp only [S]; linarith
      have hNj₀_pos : 0 < N j₀ := by linarith [h4S j₀]
      have h2_lt : (N j₀ / (4 * S)) * C_rem < 3 * N j₀ / 4 :=
        (mul_lt_mul_of_pos_left hC_lt (by positivity)).trans_eq (by field_simp [hS_pos.ne'])
      linarith [hMξ_le j₀]
    exact_mod_cast hsum_real.trans_le (hG j₀)
  have hpack : M ≤ maxNonIsoColors G :=
    le_maxNonIsoColors_of_isolatedCopyCount_box hr2 hT hnoniso ξ hcap ⟨j₀, hrem⟩
  have hM_cast : (M : ℝ) = ((∏ j : Fin m, (ξ j + 1) : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (Finset.one_le_prod fun _ _ ↦ by omega), Nat.cast_one]
  have h1_le : 1 ≤ c₀ * S₀ n := by
    have := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hS₀_ge) hc₀_pos.le
    rwa [mul_one_div_cancel hc₀_pos.ne'] at this
  have hhalf : (1 / 2 : ℝ) ^ (m1 - 1) * S = 2 * (c₀ * S₀ n) := by
    dsimp only [c₀, S]
    rw [show (1 / 2 : ℝ) ^ m1 = (1 / 2 : ℝ) ^ (m1 - 1) * (1 / 2 : ℝ) by
      conv_lhs => rw [show m1 = (m1 - 1) + 1 by omega]; rw [pow_succ]]; ring
  have hprod_ge' : (1 / 2 : ℝ) ^ (m1 - 1) * S ≤ ((∏ j : Fin m, (ξ j + 1) : ℕ) : ℝ) := hprod_ge
  exact (show c₀ * S₀ n ≤ (M : ℝ) by linarith).trans (by exact_mod_cast hpack)

end StarAndPacking

/-! ### 2. Strengthened Lower Bound Beating the Claimed Scale for All `k ≥ 7` -/

section StrengthenedLower

private def caseFourOrder : Fin 4 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 4

private def caseFourTree : ∀ j : Fin 4, SimpleGraph (Fin (caseFourOrder j))
  | ⟨0, _⟩ => SimpleGraph.pathGraph 2
  | ⟨1, _⟩ => SimpleGraph.pathGraph 3
  | ⟨2, _⟩ => SimpleGraph.pathGraph 4
  | ⟨3, _⟩ => SimpleGraph.starGraph (0 : Fin 4)

private lemma caseFourTree_isTree (j : Fin 4) : (caseFourTree j).IsTree := by
  fin_cases j
  · exact isTree_pathGraph (by omega)
  · exact isTree_pathGraph (by omega)
  · exact isTree_pathGraph (by omega)
  · exact isTree_starGraph_four

private lemma caseFourTree_pairwise_noniso :
    Pairwise fun j₁ j₂ : Fin 4 ↦ IsEmpty (caseFourTree j₁ ≃g caseFourTree j₂) := by
  intro j₁ j₂ hne
  fin_cases j₁ <;> fin_cases j₂ <;> first
    | exact absurd rfl hne
    | exact isEmpty_pathGraph_four_iso_starGraph
    | exact ⟨fun φ ↦ isEmpty_pathGraph_four_iso_starGraph.false φ.symm⟩
    | exact ⟨fun φ ↦ by
        have h := Nat.card_congr φ.toEquiv
        rw [Nat.card_fin, Nat.card_fin] at h; simp [caseFourOrder] at h⟩

private def altOrder (ℓ : ℕ) (j : Fin (ℓ - 1)) : ℕ :=
  if j.1 < ℓ - 2 then j.1 + 2 else 4

private def altTree (ℓ : ℕ) (j : Fin (ℓ - 1)) : SimpleGraph (Fin (altOrder ℓ j)) :=
  if h : j.1 < ℓ - 2 then
    (SimpleGraph.pathGraph (j.1 + 2)).comap (Equiv.cast (by simp [altOrder, h]))
  else
    (SimpleGraph.starGraph (0 : Fin 4)).comap (Equiv.cast (by simp [altOrder, h]))

private def altTreeIsoPath {ℓ : ℕ} {j : Fin (ℓ - 1)} (h : j.1 < ℓ - 2) :
    altTree ℓ j ≃g SimpleGraph.pathGraph (j.1 + 2) := by
  simp only [altTree, h, ↓reduceDIte]
  exact { toEquiv := Equiv.cast (by simp [altOrder, h]), map_rel_iff' := Iff.rfl }

private def altTreeIsoStar {ℓ : ℕ} {j : Fin (ℓ - 1)} (h : ¬ j.1 < ℓ - 2) :
    altTree ℓ j ≃g SimpleGraph.starGraph (0 : Fin 4) := by
  simp only [altTree, h, ↓reduceDIte]
  exact { toEquiv := Equiv.cast (by simp [altOrder, h]), map_rel_iff' := Iff.rfl }

private lemma altTree_isTree {ℓ : ℕ} (j : Fin (ℓ - 1)) : (altTree ℓ j).IsTree := by
  by_cases h : j.1 < ℓ - 2
  · exact isTree_of_iso (altTreeIsoPath h) (isTree_pathGraph (by omega))
  · exact isTree_of_iso (altTreeIsoStar h) isTree_starGraph_four

private lemma altTree_pairwise_noniso (ℓ : ℕ) :
    Pairwise fun j₁ j₂ : Fin (ℓ - 1) ↦ IsEmpty (altTree ℓ j₁ ≃g altTree ℓ j₂) := by
  intro j₁ j₂ hne
  refine ⟨fun φ ↦ ?_⟩
  have hcard : altOrder ℓ j₁ = altOrder ℓ j₂ := by
    have h := Nat.card_congr φ.toEquiv; rwa [Nat.card_fin, Nat.card_fin] at h
  by_cases h₁ : j₁.1 < ℓ - 2 <;> by_cases h₂ : j₂.1 < ℓ - 2
  · simp only [altOrder, h₁, h₂, ↓reduceIte] at hcard; exact hne (Fin.ext (by omega))
  · simp only [altOrder, h₁, h₂, ↓reduceIte] at hcard
    have h1 : SimpleGraph.pathGraph 4 ≃g altTree ℓ j₁ := by
      rw [← hcard]; exact (altTreeIsoPath h₁).symm
    exact isEmpty_pathGraph_four_iso_starGraph.false ((h1.trans φ).trans (altTreeIsoStar h₂))
  · simp only [altOrder, h₁, h₂, ↓reduceIte] at hcard
    have h2 : SimpleGraph.pathGraph 4 ≃g altTree ℓ j₂ := by
      rw [hcard]; exact (altTreeIsoPath h₂).symm
    exact isEmpty_pathGraph_four_iso_starGraph.false
      ((h2.trans φ.symm).trans (altTreeIsoStar h₁))
  · exact hne (Fin.ext (by omega))

private lemma tendsto_beats_of_div_atTop {k : ℕ} {p : ℕ → unitInterval}
    (hp_lo : (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ)))
    {S₀ : ℕ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlow : Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
      {G : SimpleGraph (Fin n) | c₀ * S₀ n ≤ (maxNonIsoColors G : ℝ)})
      Filter.atTop (nhds 1))
    (hdiv : Tendsto (fun n : ℕ ↦ S₀ n /
      ((n : ℝ) ^ (((verySparseEll k + 2) * (verySparseEll k - 1) : ℝ) /
          (2 * (verySparseEll k : ℝ))) *
        (p n : ℝ) ^ (((verySparseEll k - 1 : ℝ)) / 2)))
      Filter.atTop Filter.atTop)
    (K : ℝ) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
      {G : SimpleGraph (Fin n) |
        K * (n : ℝ) ^ (((verySparseEll k + 2) * (verySparseEll k - 1) : ℝ) /
            (2 * (verySparseEll k : ℝ))) *
          (p n : ℝ) ^ (((verySparseEll k - 1 : ℝ)) / 2) < (maxNonIsoColors G : ℝ)})
      Filter.atTop (nhds 1) := by
  refine tendsto_probReal_one_of_eventually_subset hlow ?_
  filter_upwards [(tendsto_atTop.mp hdiv) ((max K 0 + 1) / c₀),
    eventually_ge_atTop (1 : ℕ), eventually_p_pos_of_verySparse_lo hp_lo]
    with n hrat hn1 hp_pos G hG
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let sc : ℝ := (n : ℝ) ^ (((verySparseEll k + 2) * (verySparseEll k - 1) : ℝ) /
      (2 * (verySparseEll k : ℝ))) * (p n : ℝ) ^ (((verySparseEll k - 1 : ℝ)) / 2)
  have hsc_pos : 0 < sc := by dsimp only [sc]; positivity
  have hlt : K * sc < c₀ * S₀ n := by
    have h2 : (max K 0 + 1) * sc ≤ c₀ * S₀ n := by
      have := mul_le_mul_of_nonneg_left ((le_div_iff₀ hsc_pos).mp hrat) hc₀.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hc₀.ne'] at this
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right
      (lt_of_le_of_lt (le_max_left K 0) (lt_add_one _)) hsc_pos) h2
  change K * (n : ℝ) ^ (((verySparseEll k + 2) * (verySparseEll k - 1) : ℝ) /
      (2 * (verySparseEll k : ℝ))) *
    (p n : ℝ) ^ (((verySparseEll k - 1 : ℝ)) / 2) < (maxNonIsoColors G : ℝ)
  simpa only [sc, mul_assoc] using lt_of_lt_of_le hlt hG

private lemma beats_case_ell_four {k : ℕ} (hk : 7 ≤ k) (hℓ4 : verySparseEll k = 4)
    {p : ℕ → unitInterval}
    (hp_lo : (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ)))
    (hp_hi : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-((k + 1 : ℝ) / (k : ℝ)))))
    (K : ℝ) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
      {G : SimpleGraph (Fin n) |
        K * (n : ℝ) ^ (((verySparseEll k + 2) * (verySparseEll k - 1) : ℝ) /
            (2 * (verySparseEll k : ℝ))) *
          (p n : ℝ) ^ (((verySparseEll k - 1 : ℝ)) / 2) < (maxNonIsoColors G : ℝ)})
      Filter.atTop (nhds 1) := by
  have hk_ge7 : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  let S₀ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (13 / 5 : ℝ) * (p n : ℝ) ^ (9 / 5 : ℝ)
  have hS₀_top : Tendsto S₀ Filter.atTop Filter.atTop := by
    refine tendsto_rpow_mul_p_rpow_atTop hp_lo (by norm_num) ?_
    rw [show (13 / 5 : ℝ) + (-(k : ℝ) / ((k : ℝ) - 1)) * (9 / 5) =
      (4 * (k : ℝ) - 13) / (5 * ((k : ℝ) - 1)) by field_simp [hk1_pos.ne']; ring]
    exact div_nonneg (by linarith) (by positivity)
  have hS₀_div (j : Fin 4) : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) ^ (caseFourOrder j) * (p n : ℝ) ^ (caseFourOrder j - 1)) / S₀ n)
      Filter.atTop Filter.atTop := by
    have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (7 / 5 : ℝ) * (p n : ℝ) ^ (6 / 5 : ℝ))
        Filter.atTop Filter.atTop := by
      refine tendsto_rpow_mul_p_rpow_atTop hp_lo (by norm_num) ?_
      rw [show (7 / 5 : ℝ) + (-(k : ℝ) / ((k : ℝ) - 1)) * (6 / 5) =
        ((k : ℝ) - 7) / (5 * ((k : ℝ) - 1)) by field_simp [hk1_pos.ne']; ring]
      exact div_nonneg (by linarith) (by positivity)
    refine tendsto_atTop_mono' Filter.atTop ?_ hbase
    filter_upwards [(tendsto_order.mp (tendsto_np_zero_of_verySparse_hi (by omega) hp_hi)).2 1
      one_pos, eventually_ge_atTop (1 : ℕ), eventually_p_pos_of_verySparse_lo hp_lo]
      with n hnp1 hn1 hp_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hge := tree_monomial_antitone (by fin_cases j <;> decide : 2 ≤ caseFourOrder j)
      (by fin_cases j <;> decide : caseFourOrder j ≤ 4) hn_pos hp_pos hnp1.le
    have hratio : ((n : ℝ) ^ 4 * (p n : ℝ) ^ 3) / S₀ n =
        (n : ℝ) ^ (7 / 5 : ℝ) * (p n : ℝ) ^ (6 / 5 : ℝ) := by
      dsimp only [S₀]
      rw [mul_div_mul_comm, ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_sub hn_pos,
        ← Real.rpow_natCast (p n : ℝ) 3, ← Real.rpow_sub hp_pos]; norm_num
    rw [← hratio]; exact div_le_div_of_nonneg_right hge (by dsimp only [S₀]; positivity)
  have hS₀_prod : ∀ᶠ n : ℕ in Filter.atTop,
      ∏ j : Fin 4, ((n : ℝ) ^ (caseFourOrder j) * (p n : ℝ) ^ (caseFourOrder j - 1)) =
        (S₀ n) ^ (4 + 1) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_p_pos_of_verySparse_lo hp_lo]
      with n hn1 hp_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Fin.prod_univ_four]; dsimp only [caseFourOrder, S₀]
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (13 / 5 : ℝ)) 5, ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_natCast ((p n : ℝ) ^ (9 / 5 : ℝ)) 5, ← Real.rpow_mul hp_pos.le]; norm_num; ring
  obtain ⟨c₀, hc₀_pos, hlow⟩ := tendsto_treeFamily_box_lower (k := k) (m := 4)
    (by omega) (by omega) (fun j ↦ by fin_cases j <;> decide)
    (fun j ↦ by fin_cases j <;> dsimp [caseFourOrder] <;> omega) rfl
    caseFourTree_isTree caseFourTree_pairwise_noniso hp_lo hp_hi S₀ hS₀_top hS₀_div hS₀_prod
  have hdiv : Tendsto (fun n : ℕ ↦ S₀ n /
      ((n : ℝ) ^ (((verySparseEll k + 2) * (verySparseEll k - 1) : ℝ) /
          (2 * (verySparseEll k : ℝ))) *
        (p n : ℝ) ^ (((verySparseEll k - 1 : ℝ)) / 2)))
      Filter.atTop Filter.atTop := by
    refine (tendsto_rpow_mul_p_rpow_atTop hp_lo (a := 7 / 20) (b := 3 / 10) (by norm_num) (by
      rw [show (7 / 20 : ℝ) + (-(k : ℝ) / ((k : ℝ) - 1)) * (3 / 10) =
        ((k : ℝ) - 7) / (20 * ((k : ℝ) - 1)) by field_simp [hk1_pos.ne']; ring]
      exact div_nonneg (by linarith) (by positivity))).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_p_pos_of_verySparse_lo hp_lo]
      with n hn1 hp_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    dsimp only [S₀]; rw [hℓ4, mul_div_mul_comm, ← Real.rpow_sub hn_pos, ← Real.rpow_sub hp_pos]
    norm_num
  exact tendsto_beats_of_div_atTop hp_lo hc₀_pos hlow hdiv K

private lemma beats_case_ell_ge_five {k : ℕ} (hk : 7 ≤ k) (hℓ5 : 5 ≤ verySparseEll k)
    {p : ℕ → unitInterval}
    (hp_lo : (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ)))
    (hp_hi : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-((k + 1 : ℝ) / (k : ℝ)))))
    (K : ℝ) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
      {G : SimpleGraph (Fin n) |
        K * (n : ℝ) ^ (((verySparseEll k + 2) * (verySparseEll k - 1) : ℝ) /
            (2 * (verySparseEll k : ℝ))) *
          (p n : ℝ) ^ (((verySparseEll k - 1 : ℝ)) / 2) < (maxNonIsoColors G : ℝ)})
      Filter.atTop (nhds 1) := by
  set ℓ := verySparseEll k
  have hℓk : ℓ ≤ k := verySparseEll_le (by omega)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hℓ_ge5 : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ5
  let sc : ℕ → ℝ := fun n ↦
    (n : ℝ) ^ ((((ℓ : ℝ) + 2) * ((ℓ : ℝ) - 1)) / (2 * (ℓ : ℝ))) *
      (p n : ℝ) ^ (((ℓ : ℝ) - 1) / 2)
  let boost : ℕ → ℝ := fun n ↦ ((n : ℝ) * (p n : ℝ)) ^ (-(((ℓ : ℝ) - 4) / (ℓ : ℝ)))
  let S₀ : ℕ → ℝ := fun n ↦ sc n * boost n
  have hnp_inv_top : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (p n : ℝ))⁻¹) Filter.atTop Filter.atTop := by
    refine Filter.Tendsto.inv_tendsto_nhdsGT_zero ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_np_zero_of_verySparse_hi (by omega) hp_hi, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_p_pos_of_verySparse_lo hp_lo]
      with n hn1 hp_pos
    exact mul_pos (by exact_mod_cast (by omega : 0 < n)) hp_pos
  have hboost_top : Tendsto boost Filter.atTop Filter.atTop := by
    have hexp_pos : (0 : ℝ) < ((ℓ : ℝ) - 4) / (ℓ : ℝ) := div_pos (by linarith) hℓ_pos
    refine ((tendsto_rpow_atTop hexp_pos).comp hnp_inv_top).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_p_pos_of_verySparse_lo hp_lo]
      with n hn1 hp_pos
    have hnp_nn : 0 ≤ (n : ℝ) * (p n : ℝ) := mul_nonneg (Nat.cast_nonneg n) hp_pos.le
    dsimp only [Function.comp_apply, boost]
    rw [Real.inv_rpow hnp_nn, ← Real.rpow_neg hnp_nn]
  have hS₀_top : Tendsto S₀ Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_atTop₀ (by simpa only [sc] using tendsto_scale_atTop (by omega) hp_lo)
      hboost_top
  have hS₀_div (j : Fin (ℓ - 1)) : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) ^ (altOrder ℓ j) * (p n : ℝ) ^ (altOrder ℓ j - 1)) / S₀ n)
      Filter.atTop Filter.atTop := by
    have hbase : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ℓ * (p n : ℝ) ^ (ℓ - 1)) / sc n)
        Filter.atTop Filter.atTop := by
      simpa only [sc] using tendsto_treeCount_div_scale_atTop (by omega) (r := ℓ)
        (by omega) le_rfl hp_lo hp_hi
    refine tendsto_atTop_mono' Filter.atTop ?_ hbase
    filter_upwards [(tendsto_order.mp (tendsto_np_zero_of_verySparse_hi (by omega) hp_hi)).2 1
      one_pos, eventually_ge_atTop (1 : ℕ), eventually_p_pos_of_verySparse_lo hp_lo]
      with n hnp1 hn1 hp_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hnp_pos : 0 < (n : ℝ) * (p n : ℝ) := mul_pos hn_pos hp_pos
    have hge1 := tree_monomial_antitone
      (by dsimp only [altOrder]; split_ifs <;> omega : 2 ≤ altOrder ℓ j)
      (by dsimp only [altOrder]; split_ifs <;> omega : altOrder ℓ j ≤ ℓ - 1) hn_pos hp_pos hnp1.le
    have hratio : ((n : ℝ) ^ (ℓ - 1) * (p n : ℝ) ^ (ℓ - 2)) / S₀ n =
        (((n : ℝ) ^ ℓ * (p n : ℝ) ^ (ℓ - 1)) / sc n) *
          ((n : ℝ) * (p n : ℝ)) ^ (-(4 / (ℓ : ℝ))) := by
      have hnp_fac : (n : ℝ) ^ (ℓ - 1) * (p n : ℝ) ^ (ℓ - 2) =
          ((n : ℝ) ^ ℓ * (p n : ℝ) ^ (ℓ - 1)) * ((n : ℝ) * (p n : ℝ)) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, mul_inv, mul_mul_mul_comm,
          show (n : ℝ) ^ ℓ = (n : ℝ) ^ (ℓ - 1) * (n : ℝ) by
            conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega]; rw [pow_succ],
          show (p n : ℝ) ^ (ℓ - 1) = (p n : ℝ) ^ (ℓ - 2) * (p n : ℝ) by
            conv_lhs => rw [show ℓ - 1 = (ℓ - 2) + 1 by omega]; rw [pow_succ]]
        field_simp [hn_pos.ne', hp_pos.ne']
      dsimp only [S₀, boost]
      rw [hnp_fac, mul_div_mul_comm, ← Real.rpow_sub hnp_pos]
      congr 2; field_simp [hℓ_pos.ne']; ring
    have hfac_ge1 : (1 : ℝ) ≤ ((n : ℝ) * (p n : ℝ)) ^ (-(4 / (ℓ : ℝ))) := by
      rw [Real.rpow_neg hnp_pos.le, ← Real.inv_rpow hnp_pos.le]
      exact Real.one_le_rpow ((one_le_inv₀ hnp_pos).mpr hnp1.le) (by positivity)
    have hsc_pos : 0 < sc n := by dsimp only [sc]; positivity
    have hS₀_pos : 0 < S₀ n := by dsimp only [S₀, boost]; positivity
    calc ((n : ℝ) ^ ℓ * (p n : ℝ) ^ (ℓ - 1)) / sc n
        ≤ (((n : ℝ) ^ ℓ * (p n : ℝ) ^ (ℓ - 1)) / sc n) *
            ((n : ℝ) * (p n : ℝ)) ^ (-(4 / (ℓ : ℝ))) :=
          le_mul_of_one_le_right (by positivity) hfac_ge1
      _ = ((n : ℝ) ^ (ℓ - 1) * (p n : ℝ) ^ (ℓ - 2)) / S₀ n := hratio.symm
      _ ≤ ((n : ℝ) ^ (altOrder ℓ j) * (p n : ℝ) ^ (altOrder ℓ j - 1)) / S₀ n :=
          div_le_div_of_nonneg_right hge1 hS₀_pos.le
  have hS₀_prod : ∀ᶠ n : ℕ in Filter.atTop,
      ∏ j : Fin (ℓ - 1), ((n : ℝ) ^ (altOrder ℓ j) * (p n : ℝ) ^ (altOrder ℓ j - 1)) =
        (S₀ n) ^ ((ℓ - 1) + 1) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_p_pos_of_verySparse_lo hp_lo]
      with n hn1 hp_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hnp_pos : 0 < (n : ℝ) * (p n : ℝ) := mul_pos hn_pos hp_pos
    let j_last : Fin (ℓ - 1) := ⟨ℓ - 2, by omega⟩
    have hswap : (∏ j : Fin (ℓ - 1),
          ((n : ℝ) ^ (altOrder ℓ j) * (p n : ℝ) ^ (altOrder ℓ j - 1))) *
          ((n : ℝ) ^ ℓ * (p n : ℝ) ^ (ℓ - 1)) =
        (∏ j : Fin (ℓ - 1), ((n : ℝ) ^ (j.1 + 2) * (p n : ℝ) ^ (j.1 + 1))) *
          ((n : ℝ) ^ 4 * (p n : ℝ) ^ 3) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j_last),
        ← Finset.mul_prod_erase Finset.univ
          (fun j : Fin (ℓ - 1) ↦ (n : ℝ) ^ (j.1 + 2) * (p n : ℝ) ^ (j.1 + 1))
          (Finset.mem_univ j_last)]
      have hrest :
          ∏ j ∈ Finset.univ.erase j_last,
            ((n : ℝ) ^ (altOrder ℓ j) * (p n : ℝ) ^ (altOrder ℓ j - 1)) =
          ∏ j ∈ Finset.univ.erase j_last, ((n : ℝ) ^ (j.1 + 2) * (p n : ℝ) ^ (j.1 + 1)) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hlt : j.1 < ℓ - 2 := by
          have : j.1 ≠ ℓ - 2 := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h); omega
        simp only [altOrder, hlt, ↓reduceIte, show j.1 + 2 - 1 = j.1 + 1 by omega]
      have hnot : ¬ j_last.1 < ℓ - 2 := by simp [j_last]
      rw [hrest]; simp only [altOrder, hnot, ↓reduceIte, j_last,
        show ℓ - 2 + 2 = ℓ by omega, show ℓ - 2 + 1 = ℓ - 1 by omega]; ring
    have hpow_boost : (boost n) ^ ℓ = ((n : ℝ) * (p n : ℝ)) ^ (-((ℓ : ℝ) - 4)) := by
      dsimp only [boost]
      rw [← Real.rpow_natCast _ ℓ, ← Real.rpow_mul hnp_pos.le]; congr 1; field_simp [hℓ_pos.ne']
    have hnp_diff : ((n : ℝ) ^ 4 * (p n : ℝ) ^ 3) / ((n : ℝ) ^ ℓ * (p n : ℝ) ^ (ℓ - 1)) =
        ((n : ℝ) * (p n : ℝ)) ^ (-((ℓ : ℝ) - 4)) := by
      rw [mul_div_mul_comm, ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_natCast (n : ℝ) ℓ,
        ← Real.rpow_sub hn_pos, ← Real.rpow_natCast (p n : ℝ) 3,
        ← Real.rpow_natCast (p n : ℝ) (ℓ - 1), ← Real.rpow_sub hp_pos,
        Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat,
        show (4 : ℝ) - (ℓ : ℝ) = -((ℓ : ℝ) - 4) by ring,
        show (3 : ℝ) - ((ℓ : ℝ) - 1) = -((ℓ : ℝ) - 4) by ring,
        Real.mul_rpow hn_pos.le hp_pos.le]
    rw [show (ℓ - 1) + 1 = ℓ by omega]
    calc ∏ j : Fin (ℓ - 1), ((n : ℝ) ^ (altOrder ℓ j) * (p n : ℝ) ^ (altOrder ℓ j - 1))
        = ((∏ j : Fin (ℓ - 1), ((n : ℝ) ^ (j.1 + 2) * (p n : ℝ) ^ (j.1 + 1))) *
            ((n : ℝ) ^ 4 * (p n : ℝ) ^ 3)) / ((n : ℝ) ^ ℓ * (p n : ℝ) ^ (ℓ - 1)) := by
          rw [← hswap, mul_div_cancel_right₀ _ (by positivity)]
      _ = (sc n) ^ ℓ * (boost n) ^ ℓ := by
          rw [prod_path_counts_eq ℓ (by omega) hn_pos hp_pos, mul_div_assoc, hnp_diff,
            ← hpow_boost]
      _ = (S₀ n) ^ ℓ := by rw [← mul_pow]
  obtain ⟨c₀, hc₀_pos, hlow⟩ := tendsto_treeFamily_box_lower (k := k) (m := ℓ - 1)
    (by omega) (by omega)
    (fun j ↦ by dsimp only [altOrder]; split_ifs <;> omega)
    (fun j ↦ by dsimp only [altOrder]; split_ifs <;> omega)
    (by simp [altOrder, show 0 < ℓ - 2 by omega])
    altTree_isTree (altTree_pairwise_noniso ℓ) hp_lo hp_hi S₀ hS₀_top hS₀_div hS₀_prod
  have hdiv : Tendsto (fun n : ℕ ↦ S₀ n / sc n) Filter.atTop Filter.atTop := by
    refine hboost_top.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_p_pos_of_verySparse_lo hp_lo]
      with n hn1 hp_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    dsimp only [S₀]; rw [mul_div_cancel_left₀ _ (by dsimp only [sc]; positivity)]
  exact tendsto_beats_of_div_atTop hp_lo hc₀_pos hlow (by simpa only [sc] using hdiv) K

/-- **Strengthened lower bound for all `k ≥ 7`**: in the very sparse regime
`n ^ (-k / (k - 1)) ≪ p ≪ n ^ (-(k + 1) / k)` with `k ≥ 7` and `ℓ = verySparseEll k`, for every
real constant `K`, asymptotically almost surely
`K * n ^ ((ℓ + 2)(ℓ - 1) / (2ℓ)) * p(n) ^ ((ℓ - 1) / 2) < maxNonIsoColors G`. -/
theorem tendsto_verySparse_beats_claimed_upper_of_ge_seven {k : ℕ} (hk : 7 ≤ k)
    {p : ℕ → unitInterval}
    (hp_lo : (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ)))
    (hp_hi : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-((k + 1 : ℝ) / (k : ℝ)))))
    (K : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) |
          K * (n : ℝ) ^ (((verySparseEll k + 2) * (verySparseEll k - 1) : ℝ) /
              (2 * (verySparseEll k : ℝ))) *
            (p n : ℝ) ^ (((verySparseEll k - 1 : ℝ)) / 2) < (maxNonIsoColors G : ℝ)})
      Filter.atTop (nhds 1) := by
  rcases eq_or_lt_of_le (four_le_verySparseEll hk) with h4 | h5
  · exact beats_case_ell_four hk h4.symm hp_lo hp_hi K
  · exact beats_case_ell_ge_five hk (by omega) hp_lo hp_hi K

end StrengthenedLower

/-! ### 3. Standing-Hypothesis Non-Vacuity Witness -/

section NonVacuity

/-- Explicit edge-probability sequence inhabiting the very sparse regime
`n ^ (-k / (k - 1)) ≪ p(n) ≪ n ^ (-(k + 1) / k)` for every `k ≥ 2`, taking the concrete value
`min 1 (n ^ (-23 / 20))` at `k = 7` and the midpoint exponent otherwise. -/
noncomputable def counterexampleP (k : ℕ) (n : ℕ) : unitInterval :=
  if k = 7 then
    ⟨min 1 ((n : ℝ) ^ (-(23 / 20 : ℝ))),
      le_min zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg n) _), min_le_left _ _⟩
  else
    ⟨min 1 ((n : ℝ) ^ (-(((k : ℝ) / ((k : ℝ) - 1) + ((k + 1 : ℝ) / (k : ℝ))) / 2))),
      le_min zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg n) _), min_le_left _ _⟩

/-- Definitional unfolding of `counterexampleP`. -/
theorem counterexampleP_def (k n : ℕ) :
    (counterexampleP k n : ℝ) =
      if k = 7 then min 1 ((n : ℝ) ^ (-(23 / 20 : ℝ)))
      else min 1 ((n : ℝ) ^ (-(((k : ℝ) / ((k : ℝ) - 1) + ((k + 1 : ℝ) / (k : ℝ))) / 2))) := by
  unfold counterexampleP; split_ifs <;> rfl

/-- Explicit real coercion of `counterexampleP 7 n`. -/
@[simp] theorem coe_counterexampleP_seven (n : ℕ) :
    (counterexampleP 7 n : ℝ) = min 1 ((n : ℝ) ^ (-(23 / 20 : ℝ))) := by
  rw [counterexampleP_def]; simp

private lemma isLittleO_nat_rpow_of_lt {a b : ℝ} (hab : a < b) :
    (fun n : ℕ ↦ (n : ℝ) ^ a) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ b) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hlim := (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_sub hn_pos, neg_sub]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1 h0
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact absurd h0 (Real.rpow_pos_of_pos hn_pos _).ne'

private lemma isLittleO_min_rpow_of_lt {a α b : ℝ} (hα : 0 ≤ α) (ha : a < -α) (hb : -α < b) :
    ((fun n : ℕ ↦ (n : ℝ) ^ a) =o[Filter.atTop] (fun n : ℕ ↦ min 1 ((n : ℝ) ^ (-α)))) ∧
    ((fun n : ℕ ↦ min 1 ((n : ℝ) ^ (-α))) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ b)) := by
  have heq : (fun n : ℕ ↦ min 1 ((n : ℝ) ^ (-α))) =ᶠ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-α)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    exact min_eq_right (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by linarith))
  exact ⟨(isLittleO_nat_rpow_of_lt ha).congr' EventuallyEq.rfl heq.symm,
    (isLittleO_nat_rpow_of_lt hb).congr' heq.symm EventuallyEq.rfl⟩

/-- At `k = 7`, `counterexampleP 7 n = min 1 (n ^ (-23 / 20))` satisfies
`n ^ (-7 / 6) ≪ p_0(n) ≪ n ^ (-8 / 7)`. -/
theorem verySparse_counterexample_p_seven_valid :
    ((fun n : ℕ ↦ (n : ℝ) ^ (-(7 : ℝ) / ((7 : ℝ) - 1))) =o[Filter.atTop]
      (fun n : ℕ ↦ (counterexampleP 7 n : ℝ))) ∧
    ((fun n : ℕ ↦ (counterexampleP 7 n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-((7 + 1 : ℝ) / (7 : ℝ))))) := by
  simp_rw [coe_counterexampleP_seven]
  exact isLittleO_min_rpow_of_lt (by norm_num) (by norm_num) (by norm_num)

/-- For every `k ≥ 2`, `counterexampleP k` satisfies the very sparse standing hypotheses
`n ^ (-k / (k - 1)) ≪ counterexampleP k n ≪ n ^ (-(k + 1) / k)`. -/
theorem verySparse_counterexample_p_valid (k : ℕ) (hk : 2 ≤ k) :
    ((fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) =o[Filter.atTop]
      (fun n : ℕ ↦ (counterexampleP k n : ℝ))) ∧
    ((fun n : ℕ ↦ (counterexampleP k n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-((k + 1 : ℝ) / (k : ℝ))))) := by
  by_cases h7 : k = 7
  · subst h7; simpa only [Nat.cast_ofNat] using verySparse_counterexample_p_seven_valid
  · have hcoe (n : ℕ) : (counterexampleP k n : ℝ) =
        min 1 ((n : ℝ) ^ (-(((k : ℝ) / ((k : ℝ) - 1) + ((k + 1 : ℝ) / (k : ℝ))) / 2))) := by
      simp only [counterexampleP_def, h7, ↓reduceIte]
    simp_rw [hcoe]
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hgap : (0 : ℝ) < (k : ℝ) / ((k : ℝ) - 1) - ((k : ℝ) + 1) / (k : ℝ) := by
      rw [show (k : ℝ) / ((k : ℝ) - 1) - ((k : ℝ) + 1) / (k : ℝ) =
          1 / ((k : ℝ) * ((k : ℝ) - 1)) by field_simp [hk_pos.ne', hk1_pos.ne']; ring]
      positivity
    refine isLittleO_min_rpow_of_lt (by positivity) ?_ ?_
    · rw [neg_div]; linarith
    · linarith

/-- **Standing-hypothesis non-vacuity**: for every integer `k ≥ 2`, there exists a probability
sequence `p : ℕ → unitInterval` satisfying `n ^ (-k / (k - 1)) ≪ p(n) ≪ n ^ (-(k + 1) / k)`. -/
theorem verySparse_standing_hypotheses_nonvacuous (k : ℕ) (hk : 2 ≤ k) :
    ∃ p : ℕ → unitInterval,
      (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) =o[Filter.atTop]
        (fun n : ℕ ↦ (p n : ℝ)) ∧
      (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-((k + 1 : ℝ) / (k : ℝ)))) :=
  ⟨counterexampleP k, verySparse_counterexample_p_valid k hk⟩

end NonVacuity

/-! ### 4. Headline Refutation Theorems -/

section Refutation

/-- **Refutation of the claimed upper bound for all `k ≥ 7`**: for every `k ≥ 7`, every admissible
`p` with `n ^ (-k / (k - 1)) ≪ p ≪ n ^ (-(k + 1) / k)`, and every constant `K : ℝ`:
1. `P(K * scale(n) < maxNonIsoColors G) → 1`,
2. `P(maxNonIsoColors G ≤ K * scale(n)) → 0`, and
3. `¬ Tendsto (fun n ↦ P(maxNonIsoColors G ≤ K * scale(n))) atTop (nhds 1)`. -/
theorem thm_main_very_sparse_upper_false_for_ge_seven {k : ℕ} (hk : 7 ≤ k)
    {p : ℕ → unitInterval}
    (hp_lo : (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ)))
    (hp_hi : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-((k + 1 : ℝ) / (k : ℝ)))))
    (K : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) |
          K * (n : ℝ) ^ (((verySparseEll k + 2) * (verySparseEll k - 1) : ℝ) /
              (2 * (verySparseEll k : ℝ))) *
            (p n : ℝ) ^ (((verySparseEll k - 1 : ℝ)) / 2) < (maxNonIsoColors G : ℝ)})
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto
      (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) |
          (maxNonIsoColors G : ℝ) ≤
            K * (n : ℝ) ^ (((verySparseEll k + 2) * (verySparseEll k - 1) : ℝ) /
              (2 * (verySparseEll k : ℝ))) *
            (p n : ℝ) ^ (((verySparseEll k - 1 : ℝ)) / 2)})
      Filter.atTop (nhds 0) ∧
    ¬ Filter.Tendsto
      (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) |
          (maxNonIsoColors G : ℝ) ≤
            K * (n : ℝ) ^ (((verySparseEll k + 2) * (verySparseEll k - 1) : ℝ) /
              (2 * (verySparseEll k : ℝ))) *
            (p n : ℝ) ^ (((verySparseEll k - 1 : ℝ)) / 2)})
      Filter.atTop (nhds 1) := by
  let B (n : ℕ) : ℝ :=
    K * (n : ℝ) ^ (((verySparseEll k + 2) * (verySparseEll k - 1) : ℝ) /
      (2 * (verySparseEll k : ℝ))) * (p n : ℝ) ^ (((verySparseEll k - 1 : ℝ)) / 2)
  have hgt : Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
      {G : SimpleGraph (Fin n) | B n < (maxNonIsoColors G : ℝ)}) Filter.atTop (nhds 1) :=
    tendsto_verySparse_beats_claimed_upper_of_ge_seven hk hp_lo hp_hi K
  have hle_zero : Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
      {G : SimpleGraph (Fin n) | (maxNonIsoColors G : ℝ) ≤ B n}) Filter.atTop (nhds 0) := by
    have hcompl (n : ℕ) :
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | (maxNonIsoColors G : ℝ) ≤ B n} =
        1 - (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | B n < (maxNonIsoColors G : ℝ)} := by
      have hset : {G : SimpleGraph (Fin n) | (maxNonIsoColors G : ℝ) ≤ B n} =
          ({G : SimpleGraph (Fin n) | B n < (maxNonIsoColors G : ℝ)})ᶜ := by
        ext G; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
      rw [hset, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    simp_rw [hcompl]
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hgt
  exact ⟨hgt, hle_zero, fun hle_one ↦ zero_ne_one (tendsto_nhds_unique hle_zero hle_one)⟩

/-- **Exact negation of the universal very-sparse asymptotic order statement**: it is false that
for every `k ≥ 2` and every `p : ℕ → unitInterval` with
`n ^ (-k / (k - 1)) ≪ p ≪ n ^ (-(k + 1) / k)` there exist positive constants `c, K` such that
a.a.s. `maxNonIsoColors G` is sandwiched between `c` and `K` times
`n ^ ((ℓ + 2)(ℓ - 1) / (2ℓ)) * p(n) ^ ((ℓ - 1) / 2)`. -/
theorem thm_main_very_sparse_false :
    ¬ (∀ (k : ℕ), 2 ≤ k → ∀ (p : ℕ → unitInterval),
      ((fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) =o[Filter.atTop]
        (fun n : ℕ ↦ (p n : ℝ))) →
      ((fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-((k + 1 : ℝ) / (k : ℝ))))) →
      ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
        Filter.Tendsto
          (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n) (p n)).real
            {G : SimpleGraph (Fin n) |
              c * (n : ℝ) ^ (((verySparseEll k + 2) * (verySparseEll k - 1) : ℝ) /
                  (2 * (verySparseEll k : ℝ))) *
                (p n : ℝ) ^ (((verySparseEll k - 1 : ℝ)) / 2) ≤ (maxNonIsoColors G : ℝ) ∧
              (maxNonIsoColors G : ℝ) ≤
                K * (n : ℝ) ^ (((verySparseEll k + 2) * (verySparseEll k - 1) : ℝ) /
                  (2 * (verySparseEll k : ℝ))) *
                (p n : ℝ) ^ (((verySparseEll k - 1 : ℝ)) / 2)})
          Filter.atTop (nhds 1)) := by
  intro hall
  obtain ⟨hp_lo, hp_hi⟩ := verySparse_counterexample_p_valid 7 (by omega)
  obtain ⟨_, K, _, _, htend⟩ := hall 7 (by omega) (counterexampleP 7) hp_lo hp_hi
  have hle_one : Filter.Tendsto
      (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n) (counterexampleP 7 n)).real
        {G : SimpleGraph (Fin n) |
          (maxNonIsoColors G : ℝ) ≤
            K * (n : ℝ) ^ (((verySparseEll 7 + 2) * (verySparseEll 7 - 1) : ℝ) /
              (2 * (verySparseEll 7 : ℝ))) *
            (counterexampleP 7 n : ℝ) ^ (((verySparseEll 7 - 1 : ℝ)) / 2)})
      Filter.atTop (nhds 1) :=
    tendsto_probReal_one_of_eventually_subset htend (Eventually.of_forall fun _ _ hG ↦ hG.2)
  exact (thm_main_very_sparse_upper_false_for_ge_seven (by omega) hp_lo hp_hi K).2.2 hle_one

end Refutation

end Papers.arxiv_2210_02301
