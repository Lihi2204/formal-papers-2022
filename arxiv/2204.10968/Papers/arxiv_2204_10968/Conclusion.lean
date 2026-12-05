module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bradshaw, "Cooperative Colorings of
   Forests", arXiv:2204.10968, https://arxiv.org/abs/2204.10968, DOI:
   https://doi.org/10.37236/11461. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_10968.LowerBound
public import Papers.arxiv_2204_10968.ForbiddenTree
public import Papers.arxiv_2204_10968.Treedepth

/-!
# Cooperative Colorings of Forests: Asymptotic Synthesis and Conclusion

Synthesis of the matching asymptotic bounds for star forests and the Section 4 conclusion remark
from Peter Bradshaw, *Cooperative colorings of forests* (`arXiv:2204.10968`, *The Electronic
Journal of Combinatorics*, 2023, `CC.tex`, Abstract, Section 1,
and Section 4).

## Main declarations

All declarations live in `Papers.«arxiv-2204.10968»`:

- **Exact star-forest asymptotics**: `coopColoringNum_starForestClass_tendsto_one`,
  `coopListColoringNum_starForestClass_tendsto_one`.
- **Combined forest chain**: `coopColoringNum_starForest_le_forest_le_list`,
  `forest_chain_lower_bound`.
- **Finite tree embedding & Section 4 necessary condition**:
  `finite_tree_isContained_qAryTree`,
  `conclusion_tree_subgraph_frequently`,
  `conclusion_tree_subgraph_infinite`.

## Source correspondence

- `CC.tex`:
  - Abstract & Section 1 (line 104): $m_{\mathcal S}(d) = (1 + o(1)) \frac{\log d}{\log \log d}$
    and $\ell_{\mathcal S}(d) = (1 + o(1)) \frac{\log d}{\log \log d}$
    (`coopColoringNum_starForestClass_tendsto_one`,
    `coopListColoringNum_starForestClass_tendsto_one`).
  - Section 4 (lines 307–310): $(1 + o(1)) \frac{\log d}{\log \log d} \le m_{\mathcal S}(d) \le
    m_{\mathcal F}(d) \le \ell_{\mathcal F}(d)$ (`forest_chain_lower_bound`).
  - Section 4 (line 311): necessary condition for forest families of size $\Theta(\log d)$ without
    cooperative colorings (`conclusion_tree_subgraph_frequently`,
    `conclusion_tree_subgraph_infinite`).
-/

public section

open Filter SimpleGraph
open scoped Topology

namespace Papers.arxiv_2204_10968

/-! ### 1. Exact Asymptotics for Star Forests -/

section StarForestAsymptotics

/-- Both $m_{\mathcal S}(d)$ and $\ell_{\mathcal S}(d)$ are asymptotically
$(1 + o(1)) \frac{\log d}{\log \log d}$: ratio convergence for $m_{\mathcal S}(d)$. -/
theorem coopColoringNum_starForestClass_tendsto_one :
    Tendsto (fun d : ℕ ↦
      (coopColoringNum starForestClass d : ℝ) / (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlogd : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglogd : Tendsto (fun d : ℕ ↦ Real.log (Real.log (d : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlogd
  filter_upwards [coopColoringNum_starForestClass_lower_bound (ε / 2) (half_pos hε),
    coopColoringNum_starForestClass_upper_bound (ε / 2) (half_pos hε),
    hlogd.eventually (eventually_gt_atTop 0),
    hloglogd.eventually (eventually_gt_atTop 0)] with d hlo hhi h1 h2
  have hpos : 0 < Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)) := div_pos h1 h2
  have hle_div : 1 - ε / 2 ≤
      (coopColoringNum starForestClass d : ℝ) / (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) :=
    (le_div_iff₀ hpos).mpr hlo
  have hdiv_le :
      (coopColoringNum starForestClass d : ℝ) / (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) ≤
        1 + ε / 2 := (div_le_iff₀ hpos).mpr hhi
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Ratio convergence $\ell_{\mathcal S}(d) / (\log d / \log \log d) \to 1$. -/
theorem coopListColoringNum_starForestClass_tendsto_one :
    Tendsto (fun d : ℕ ↦
      (coopListColoringNum starForestClass d : ℝ) /
        (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlogd : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglogd : Tendsto (fun d : ℕ ↦ Real.log (Real.log (d : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlogd
  filter_upwards [coopColoringNum_starForestClass_lower_bound (ε / 2) (half_pos hε),
    coopListColoringNum_starForestClass_upper_bound (ε / 2) (half_pos hε),
    hlogd.eventually (eventually_gt_atTop 0),
    hloglogd.eventually (eventually_gt_atTop 0)] with d hlo hhi h1 h2
  have hpos : 0 < Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)) := div_pos h1 h2
  have hmono : (coopColoringNum starForestClass d : ℝ) ≤
      (coopListColoringNum starForestClass d : ℝ) :=
    Nat.cast_le.mpr (coopColoringNum_le_coopListColoringNum isGraphClass_starForestClass d)
  have hle_div : 1 - ε / 2 ≤
      (coopListColoringNum starForestClass d : ℝ) /
        (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) :=
    (le_div_iff₀ hpos).mpr (hlo.trans hmono)
  have hdiv_le :
      (coopListColoringNum starForestClass d : ℝ) /
        (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) ≤ 1 + ε / 2 :=
    (div_le_iff₀ hpos).mpr hhi
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Monotonicity chain $m_{\mathcal S}(d) \le m_{\mathcal F}(d) \le \ell_{\mathcal F}(d)$. -/
theorem coopColoringNum_starForest_le_forest_le_list (d : ℕ) :
    coopColoringNum starForestClass d ≤ coopColoringNum forestClass d ∧
      coopColoringNum forestClass d ≤ coopListColoringNum forestClass d :=
  ⟨coopColoringNum_mono_class starForestClass_subset_forestClass d,
    coopColoringNum_le_coopListColoringNum isGraphClass_forestClass d⟩

/-- Section 4 lower-bound chain:
$(1 + o(1)) \frac{\log d}{\log \log d} \le m_{\mathcal S}(d) \le m_{\mathcal F}(d) \le
\ell_{\mathcal F}(d)$. -/
theorem forest_chain_lower_bound :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop,
      (1 - ε) * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) ≤
          (coopColoringNum starForestClass d : ℝ) ∧
        (coopColoringNum starForestClass d : ℝ) ≤ (coopColoringNum forestClass d : ℝ) ∧
        (coopColoringNum forestClass d : ℝ) ≤ (coopListColoringNum forestClass d : ℝ) := by
  intro ε hε
  filter_upwards [coopColoringNum_starForestClass_lower_bound ε hε] with d hlo
  have ⟨h1, h2⟩ := coopColoringNum_starForest_le_forest_le_list d
  exact ⟨hlo, Nat.cast_le.mpr h1, Nat.cast_le.mpr h2⟩

end StarForestAsymptotics

/-! ### 2. Finite Tree Embedding and Section 4 Necessary Condition -/

section NecessaryCondition

/-- Every finite tree embeds as a subgraph into some complete `q`-ary tree of height `h` with
`2 ≤ q` and `2 ≤ h`. -/
theorem finite_tree_isContained_qAryTree {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) : ∃ q h : ℕ, 2 ≤ q ∧ 2 ≤ h ∧ T ⊑ qAryTree q h := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨r⟩ := hT.connected.nonempty
  let q : ℕ := max 2 (Fintype.card W)
  let h : ℕ := max 2 (Fintype.card W)
  have hq : 2 ≤ q := le_max_left _ _
  have hh : 2 ≤ h := le_max_left _ _
  have hdist_le : ∀ v : W, T.dist r v ≤ h := fun v ↦ by
    have hpath := hT.uniquePath_isPath r v
    have hlen_eq : (hT.uniquePath r v).length = T.dist r v := hT.uniquePath_length_eq_dist r v
    have hcard : (hT.uniquePath r v).support.length ≤ Fintype.card W := by
      have hsub : (hT.uniquePath r v).support.toFinset.card ≤ Fintype.card W :=
        Finset.card_le_univ _
      rwa [List.toFinset_card_of_nodup hpath.support_nodup] at hsub
    have hsupp := Walk.length_support (hT.uniquePath r v)
    have hle_h : Fintype.card W ≤ h := le_max_right _ _
    omega
  have hchild_emb : ∀ u : W, Nonempty (hT.children r u ↪ Fin q) := fun u ↦ by
    have hle : Fintype.card (hT.children r u) ≤ q :=
      (Fintype.card_subtype_le _).trans (le_max_right _ _)
    exact ⟨(Fintype.equivFin (hT.children r u)).toEmbedding.trans (Fin.castLEEmb hle)⟩
  let childIdx : ∀ u : W, hT.children r u ↪ Fin q := fun u ↦ (hchild_emb u).some
  -- Encode each vertex `v` by the sequence of child indices along the unique path from `r` to `v`.
  let codeAux : ℕ → W → List (Fin q) := fun n ↦
    Nat.rec (fun _ ↦ []) (fun _ ih v ↦
      if hv : v = r then []
      else childIdx (hT.treeParent r v) ⟨v, (hT.mem_children_iff).mpr (hT.isChild_treeParent hv)⟩ ::
        ih (hT.treeParent r v)) n
  have hcodeAux_zero : ∀ v : W, codeAux 0 v = [] := fun _ ↦ rfl
  have hcodeAux_succ : ∀ (n : ℕ) (v : W) (hv : v ≠ r),
      codeAux (n + 1) v =
        childIdx (hT.treeParent r v) ⟨v, (hT.mem_children_iff).mpr (hT.isChild_treeParent hv)⟩ ::
          codeAux n (hT.treeParent r v) := fun n v hv ↦ by
    change (if hv' : v = r then [] else _) = _
    simp only [hv, ↓reduceDIte]
    rfl
  have hcodeAux_len : ∀ (n : ℕ) (v : W), T.dist r v = n → (codeAux n v).length = n := by
    intro n
    induction n with
    | zero => intro v _; simp [hcodeAux_zero]
    | succ n ih =>
      intro v hv
      have hv_ne : v ≠ r := fun hvr ↦ by
        rw [hvr, SimpleGraph.dist_self] at hv; exact Nat.zero_ne_add_one n hv
      rw [hcodeAux_succ n v hv_ne, List.length_cons]
      have hp_dist : T.dist r (hT.treeParent r v) = n := by
        have := (hT.isChild_iff_adj_and_dist_eq).mp (hT.isChild_treeParent hv_ne) |>.2
        omega
      rw [ih (hT.treeParent r v) hp_dist]
  let code : W → QAryTreeVertex q h := fun v ↦
    ⟨codeAux (T.dist r v) v, by rw [hcodeAux_len _ v rfl]; exact hdist_le v⟩
  have hcode_child : ∀ {u v : W}, hT.IsChild r u v →
      ∃ a : Fin q, (code v).1 = a :: (code u).1 := by
    intro u v hch
    have hv_ne : v ≠ r := hch.ne_root
    have hp_eq : hT.treeParent r v = u := (hT.isChild_treeParent hv_ne).unique_parent hch
    have hv_dist : T.dist r v = T.dist r u + 1 := (hT.isChild_iff_adj_and_dist_eq).mp hch |>.2
    refine ⟨childIdx (hT.treeParent r v)
      ⟨v, (hT.mem_children_iff).mpr (hT.isChild_treeParent hv_ne)⟩, ?_⟩
    change codeAux (T.dist r v) v = _ :: codeAux (T.dist r u) u
    rw [hv_dist, hcodeAux_succ (T.dist r u) v hv_ne]
    exact congrArg (_ :: ·) (congrArg (codeAux (T.dist r u)) hp_eq)
  have hcode_inj_aux : ∀ (n : ℕ) (u v : W), T.dist r u = n → code u = code v → u = v := by
    intro n
    induction n with
    | zero =>
      intro u v hu hEq
      have hv_len : (code v).1.length = 0 := by
        rw [← congrArg Subtype.val hEq]
        change (codeAux (T.dist r u) u).length = 0
        rw [hu]
        exact hcodeAux_len 0 u hu
      have hv : T.dist r v = 0 := by
        have hlen := hcodeAux_len (T.dist r v) v rfl
        change (code v).1.length = T.dist r v at hlen
        omega
      exact (hT.connected.dist_eq_zero_iff.mp hu).symm.trans (hT.connected.dist_eq_zero_iff.mp hv)
    | succ n ih =>
      intro u v hu hEq
      have hv : T.dist r v = n + 1 := by
        have h1 : (code u).1.length = n + 1 := by
          change (codeAux (T.dist r u) u).length = n + 1
          rw [hcodeAux_len _ u rfl, hu]
        have h2 : (code v).1.length = T.dist r v := hcodeAux_len _ v rfl
        rw [hEq] at h1
        omega
      have hu_ne : u ≠ r := fun hur ↦ by
        rw [hur, SimpleGraph.dist_self] at hu; exact Nat.zero_ne_add_one n hu
      have hv_ne : v ≠ r := fun hvr ↦ by
        rw [hvr, SimpleGraph.dist_self] at hv; exact Nat.zero_ne_add_one n hv
      have hpu_dist : T.dist r (hT.treeParent r u) = n := by
        have := (hT.isChild_iff_adj_and_dist_eq).mp (hT.isChild_treeParent hu_ne) |>.2
        omega
      have hpv_dist : T.dist r (hT.treeParent r v) = n := by
        have := (hT.isChild_iff_adj_and_dist_eq).mp (hT.isChild_treeParent hv_ne) |>.2
        omega
      have hval : (code u).1 = (code v).1 := congrArg Subtype.val hEq
      change codeAux (T.dist r u) u = codeAux (T.dist r v) v at hval
      rw [hu, hv, hcodeAux_succ n u hu_ne, hcodeAux_succ n v hv_ne] at hval
      obtain ⟨hhead, htail⟩ := List.cons.inj hval
      have hp_code : code (hT.treeParent r u) = code (hT.treeParent r v) := by
        apply Subtype.ext
        change codeAux (T.dist r (hT.treeParent r u)) (hT.treeParent r u) =
          codeAux (T.dist r (hT.treeParent r v)) (hT.treeParent r v)
        rw [hpu_dist, hpv_dist]
        exact htail
      have hp_eq : hT.treeParent r u = hT.treeParent r v := ih _ _ hpu_dist hp_code
      have hsame : ∀ {p₁ p₂ : W} (_ : p₁ = p₂) {hu₁ : u ∈ hT.children r p₁}
          {hv₂ : v ∈ hT.children r p₂},
          childIdx p₁ ⟨u, hu₁⟩ = childIdx p₂ ⟨v, hv₂⟩ → u = v := by
        rintro p₁ _ rfl hu₁ hv₂ heq
        exact congrArg Subtype.val ((childIdx p₁).injective heq)
      exact hsame hp_eq hhead
  have hcode_inj : Function.Injective code := fun u v hEq ↦ hcode_inj_aux (T.dist r u) u v rfl hEq
  let hom : T →g qAryTree q h :=
    { toFun := code
      map_rel' := by
        intro u v huv
        rw [hT.adj_iff_isChild_or_isChild (o := r)] at huv
        rw [qAryTree_adj]
        rcases huv with hch | hch
        · exact Or.inr (hcode_child hch)
        · exact Or.inl (hcode_child hch) }
  exact ⟨q, h, hq, hh, ⟨Copy.mk hom hcode_inj⟩⟩

/-- **Section 4 necessary condition** (`CC.tex` line 311): if `{(V d, ι d, G d)}` is a sequence of
finite graph families of maximum degree at most `d` with `|ι d| = Ω(log d)` admitting no
cooperative coloring, then every finite tree `T` appears as a subgraph of some graph in `G d` for
infinitely many `d`. -/
theorem conclusion_tree_subgraph_frequently
    {V ι : ℕ → Type} [∀ d, Finite (V d)] [∀ d, Fintype (ι d)]
    (G : ∀ d : ℕ, ι d → SimpleGraph (V d))
    (hcard : ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop, c * Real.log (d : ℝ) ≤ (Fintype.card (ι d) : ℝ))
    (hdeg : ∀ᶠ d : ℕ in atTop, ∀ i : ι d, HasMaxDegreeLe (G d i) d)
    (hno : ∀ᶠ d : ℕ in atTop, ¬ HasCooperativeColoring (G d))
    {W : Type*} [Finite W] {T : SimpleGraph W} (hT : T.IsTree) :
    ∃ᶠ d : ℕ in atTop, ∃ i : ι d, T ⊑ G d i := by
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  obtain ⟨c, hc, hcard_ev⟩ := hcard
  obtain ⟨q, h, hq, hh, hTsub⟩ := finite_tree_isContained_qAryTree hT
  let ℋ := subgraphFreeClass (qAryTree q h)
  have hℋ_ub : ∀ᶠ d : ℕ in atTop,
      (coopListColoringNum ℋ d : ℝ) ≤ 2 * (Real.log (d : ℝ) / iterLog h (d : ℝ)) := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
      coopListColoringNum_subgraphFreeClass_qAryTree_upper_bound_of_two_le hq hh 1 zero_lt_one
  have hlogd : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hiter : Tendsto (fun d : ℕ ↦ iterLog h (d : ℝ)) atTop atTop :=
    (tendsto_iterLog_atTop h).comp tendsto_natCast_atTop_atTop
  have hcomb : ∀ᶠ d : ℕ in atTop, False := by
    filter_upwards [hnot, hcard_ev, hdeg, hno, hℋ_ub,
      hlogd.eventually (eventually_gt_atTop 0),
      hiter.eventually (eventually_ge_atTop (2 / c))] with
      d hnoT hcd hdegd hnod hub hlogd_pos hiterd
    have := Fintype.ofFinite (V d)
    have hfree : ∀ i : ι d, ℋ (G d i) := fun i hcont ↦
      hnoT ⟨i, hTsub.trans hcont⟩
    have hm_le : (coopColoringNum ℋ d : ℝ) ≤ (Fintype.card (ι d) : ℝ) := by
      have hm_le_l : (coopColoringNum ℋ d : ℝ) ≤ (coopListColoringNum ℋ d : ℝ) :=
        Nat.cast_le.mpr (coopColoringNum_le_coopListColoringNum
          (isGraphClass_subgraphFreeClass (qAryTree q h)) d)
      have hiter_pos : 0 < iterLog h (d : ℝ) := lt_of_lt_of_le (by positivity) hiterd
      have hdiv_le : 2 / iterLog h (d : ℝ) ≤ c := by
        rw [div_le_iff₀ hiter_pos]
        have h1 := mul_le_mul_of_nonneg_left hiterd hc.le
        rw [show c * (2 / c) = 2 by field_simp [hc.ne']] at h1
        linarith
      have h2 : 2 * (Real.log (d : ℝ) / iterLog h (d : ℝ)) ≤ c * Real.log (d : ℝ) := by
        rw [show 2 * (Real.log (d : ℝ) / iterLog h (d : ℝ)) =
          (2 / iterLog h (d : ℝ)) * Real.log (d : ℝ) by ring]
        exact mul_le_mul_of_nonneg_right hdiv_le hlogd_pos.le
      exact (hm_le_l.trans hub).trans (h2.trans hcd)
    have hm_le_nat : coopColoringNum ℋ d ≤ Fintype.card (ι d) := Nat.cast_le.mp hm_le
    have hcc : HasCooperativeColoring (G d) :=
      hasCoopColoringBound_coopColoringNum ℋ d (V d) (ι d) (G d) hm_le_nat hfree hdegd
    exact hnod hcc
  obtain ⟨d, hd⟩ := hcomb.exists
  exact hd

/-- Exact infinite-family formulation of the Section 4 remark (`CC.tex` line 311): for any sequence
of finite graph families `G d` (in particular, forest families) of maximum degree at most `d` with
`|ι d| = Ω(log d)` admitting no cooperative coloring, every finite tree `T` appears as a subgraph
of infinitely many graphs across the families `{G d}`. -/
theorem conclusion_tree_subgraph_infinite
    {V ι : ℕ → Type} [∀ d, Finite (V d)] [∀ d, Fintype (ι d)]
    (G : ∀ d : ℕ, ι d → SimpleGraph (V d))
    (hcard : ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop, c * Real.log (d : ℝ) ≤ (Fintype.card (ι d) : ℝ))
    (hdeg : ∀ d i, HasMaxDegreeLe (G d i) d)
    (hno : ∀ d, ¬ HasCooperativeColoring (G d))
    {W : Type*} [Finite W] {T : SimpleGraph W} (hT : T.IsTree) :
    Set.Infinite { p : Σ d : ℕ, ι d | T ⊑ G p.1 p.2 } := by
  have hfreq := conclusion_tree_subgraph_frequently G hcard
    (Eventually.of_forall hdeg) (Eventually.of_forall hno) hT
  intro hfin
  have hfin_nat : (Sigma.fst '' { p : Σ d : ℕ, ι d | T ⊑ G p.1 p.2 }).Finite :=
    hfin.image Sigma.fst
  obtain ⟨D, hD⟩ := hfin_nat.bddAbove
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨d, hd, i, hi⟩ := hfreq (D + 1)
  have hmem : d ∈ Sigma.fst '' { p : Σ d : ℕ, ι d | T ⊑ G p.1 p.2 } := ⟨⟨d, i⟩, hi, rfl⟩
  have hle : d ≤ D := hD hmem
  omega

end NecessaryCondition

end Papers.arxiv_2204_10968
