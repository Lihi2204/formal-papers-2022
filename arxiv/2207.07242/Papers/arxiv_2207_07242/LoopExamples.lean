module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Brazas, "Constructing arcs from
   paths using Zorn's Lemma", arXiv:2207.07242v1, https://arxiv.org/abs/2207.07242, DOI:
   https://doi.org/10.1216/rmj.2024.54.965. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Topology.Instances.CantorSet
public import Papers.arxiv_2207_07242.Defs
public import Papers.arxiv_2207_07242.LoopReduction
public import TauCeti.Analysis.Real.OfDigits

/-!
# Examples of Collapsing Functions and Maximal Loop-Reductions

Section 1 (lines 121 and 142) of Jeremy Brazas, *Constructing arcs from paths using Zorn's Lemma*
(`arXiv:2207.07242v1`):

- Section 1, L121: The collection `cantorComplComponents` of connected components of the complement
  of the ternary Cantor set in $[0, 1]$ is a collapsible open-interval collection, and the ternary
  Cantor function `cantorUnitInterval` is a collapsing function for it.
- Section 1, L142: Different maximal loop-cancellations can give non-reparameterizable reductions:
  for injective paths $\beta, \gamma : [0, 1] \to X$ with common endpoints and
  $\beta((0, 1)) \cap \gamma((0, 1)) = \emptyset$, the path
  $\alpha = (\beta \cdot \beta^{-}) \cdot \gamma$ admits both the maximal loop-cancellation
  $\{(0, 1/2)\}$ (with reduction $\gamma$) and the maximal loop-cancellation $\{(1/4, 1)\}$ (with
  reduction $\beta$), and $\beta \not\equiv \gamma$. We also instantiate this on concrete arcs in
  $\mathbb{R} \times \mathbb{R}$.

## Main declarations

- `Papers.arxiv_2207_07242.cantorComplComponents`
- `Papers.arxiv_2207_07242.isCollapsibleIntervalCollection_cantorComplComponents`
- `Papers.arxiv_2207_07242.isCollapsingFunction_cantorUnitInterval`
- `Papers.arxiv_2207_07242.leftHalfLoopCancellation`,
  `Papers.arxiv_2207_07242.isMaximal_leftHalfLoopCancellation`,
  `Papers.arxiv_2207_07242.isReduction_leftHalfLoopCancellation`
- `Papers.arxiv_2207_07242.threeQuartersLoopCancellation`,
  `Papers.arxiv_2207_07242.isMaximal_threeQuartersLoopCancellation`,
  `Papers.arxiv_2207_07242.isReduction_threeQuartersLoopCancellation`
- `Papers.arxiv_2207_07242.not_isReparameterization_of_disjoint_Ioo`
- `Papers.arxiv_2207_07242.exampleUpperArc`, `Papers.arxiv_2207_07242.exampleLowerArc`,
  `Papers.arxiv_2207_07242.exists_distinct_maximal_reductions`
-/

public section

open Filter Function Order Set Topology
open scoped unitInterval

namespace Papers.arxiv_2207_07242

/-! ### Section 1, L121: Ternary Cantor function as a collapsing function -/

/-- The collection of connected components of the complement of the ternary Cantor set in
$[0, 1]$. -/
def cantorComplComponents : Set (Set I) :=
  {C | ∃ t ∈ ((↑) ⁻¹' cantorSetᶜ : Set I),
    C = connectedComponentIn ((↑) ⁻¹' cantorSetᶜ : Set I) t}

theorem cantorComplComponents_def :
    cantorComplComponents =
      {C | ∃ t ∈ ((↑) ⁻¹' cantorSetᶜ : Set I),
        C = connectedComponentIn ((↑) ⁻¹' cantorSetᶜ : Set I) t} := by
  rfl

@[simp]
theorem mem_cantorComplComponents_iff (C : Set I) :
    C ∈ cantorComplComponents ↔
      ∃ t ∈ ((↑) ⁻¹' cantorSetᶜ : Set I),
        C = connectedComponentIn ((↑) ⁻¹' cantorSetᶜ : Set I) t := by
  rfl

private theorem one_mem_cantorSet : (1 : ℝ) ∈ cantorSet := by
  have h : Real.ofDigits (fun _ ↦ (2 : Fin 3)) = 1 := by
    simpa [show (fun _ ↦ (2 : Fin 3)) = fun _ ↦ Fin.last 2 from rfl] using
      Real.ofDigits_const_last_eq_one 2
  exact h ▸ ofDigits_zero_two_sequence_mem_cantorSet fun _ ↦ by decide

private theorem exists_Ioo_subset_compl_cantorSet {s : I} (hs : (s : ℝ) ∉ cantorSet) :
    ∃ u v : I, u < s ∧ s < v ∧ Ioo u v ⊆ ((↑) ⁻¹' cantorSetᶜ : Set I) := by
  have hs0 : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 fun h ↦ hs (h ▸ zero_mem_cantorSet)
  have hs1 : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun h ↦ hs (h.symm ▸ one_mem_cantorSet)
  have hopen : IsOpen (cantorSetᶜ ∩ Ioo (0 : ℝ) 1) :=
    isClosed_cantorSet.isOpen_compl.inter isOpen_Ioo
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen s ⟨hs, hs0, hs1⟩
  have hm_mem : (s : ℝ) - δ / 2 ∈ cantorSetᶜ ∩ Ioo (0 : ℝ) 1 := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq]
    have : |(s : ℝ) - δ / 2 - s| = δ / 2 := by
      rw [show (s : ℝ) - δ / 2 - s = -(δ / 2) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith
  have hp_mem : (s : ℝ) + δ / 2 ∈ cantorSetᶜ ∩ Ioo (0 : ℝ) 1 := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq]
    have : |(s : ℝ) + δ / 2 - s| = δ / 2 := by
      rw [show (s : ℝ) + δ / 2 - s = δ / 2 by ring, abs_of_pos (by linarith)]
    linarith
  let u : I := ⟨(s : ℝ) - δ / 2, hm_mem.2.1.le, hm_mem.2.2.le⟩
  let v : I := ⟨(s : ℝ) + δ / 2, hp_mem.2.1.le, hp_mem.2.2.le⟩
  refine ⟨u, v, ?_, ?_, fun t ht ↦ ?_⟩
  · change (s : ℝ) - δ / 2 < s; linarith
  · change (s : ℝ) < (s : ℝ) + δ / 2; linarith
  · have h_ball_t : (t : ℝ) ∈ Metric.ball (s : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have htu : (s : ℝ) - δ / 2 < t := ht.1
      have htv : (t : ℝ) < (s : ℝ) + δ / 2 := ht.2
      constructor <;> linarith
    exact (hball h_ball_t).1

private theorem cantorComplComponents_eq_Ioo_endpoints {C : Set I}
    (hC : C ∈ cantorComplComponents) :
    C = Ioo (sInf C) (sSup C) ∧ sInf C < sSup C ∧
      ((sInf C : I) : ℝ) ∈ cantorSet ∧ ((sSup C : I) : ℝ) ∈ cantorSet ∧
      (∀ t ∈ C, (t : ℝ) ∉ cantorSet) := by
  let U₀ : Set I := (↑) ⁻¹' cantorSetᶜ
  rcases hC with ⟨t₀, ht₀, rfl⟩
  set C := connectedComponentIn U₀ t₀
  let c : I := sInf C
  let d : I := sSup C
  have ht₀C : t₀ ∈ C := mem_connectedComponentIn ht₀
  have hC_sub_U₀ : ∀ t ∈ C, (t : ℝ) ∉ cantorSet :=
    fun _ ht ↦ connectedComponentIn_subset U₀ t₀ ht
  have h_sub_Ioo : C ⊆ Ioo c d := by
    intro s hsC
    obtain ⟨u, v, hus, hsv, huv_sub⟩ := exists_Ioo_subset_compl_cantorSet (hC_sub_U₀ s hsC)
    have huv_C : Ioo u v ⊆ C :=
      (isPreconnected_Ioo.subset_connectedComponentIn ⟨hus, hsv⟩ huv_sub).trans
        (connectedComponentIn_eq hsC).symm.subset
    obtain ⟨m₁, hm₁⟩ := exists_midpoint_mem_Ioo hus
    obtain ⟨m₂, hm₂⟩ := exists_midpoint_mem_Ioo hsv
    have hm₁C : m₁ ∈ C := huv_C ⟨hm₁.1, hm₁.2.trans hsv⟩
    have hm₂C : m₂ ∈ C := huv_C ⟨hus.trans hm₂.1, hm₂.2⟩
    exact ⟨lt_of_le_of_lt (csInf_le (OrderBot.bddBelow C) hm₁C) hm₁.2,
      lt_of_lt_of_le hm₂.1 (le_csSup (OrderTop.bddAbove C) hm₂C)⟩
  have hcd : c < d := (h_sub_Ioo ht₀C).1.trans (h_sub_Ioo ht₀C).2
  have hC_eq : C = Ioo c d := by
    refine Subset.antisymm h_sub_Ioo fun s hs ↦ ?_
    obtain ⟨s₁, hs₁C, hs₁_lt⟩ := (csInf_lt_iff (OrderBot.bddBelow C) ⟨t₀, ht₀C⟩).mp hs.1
    obtain ⟨s₂, hs₂C, hs₂_gt⟩ := (lt_csSup_iff (OrderTop.bddAbove C) ⟨t₀, ht₀C⟩).mp hs.2
    exact (isPreconnected_connectedComponentIn.Icc_subset hs₁C hs₂C) ⟨hs₁_lt.le, hs₂_gt.le⟩
  have hc_mem : (c : ℝ) ∈ cantorSet := by
    by_contra hc_not
    obtain ⟨u, v, huc, hcv, huv_sub⟩ := exists_Ioo_subset_compl_cantorSet hc_not
    obtain ⟨w, hw⟩ := exists_midpoint_mem_Ioo (lt_min hcv hcd)
    have hwC : w ∈ C := hC_eq ▸ ⟨hw.1, lt_of_lt_of_le hw.2 (min_le_right v d)⟩
    have huv_C : Ioo u v ⊆ C :=
      (isPreconnected_Ioo.subset_connectedComponentIn
        ⟨huc.trans hw.1, lt_of_lt_of_le hw.2 (min_le_left v d)⟩ huv_sub).trans
        (connectedComponentIn_eq hwC).symm.subset
    obtain ⟨m, hm⟩ := exists_midpoint_mem_Ioo huc
    have hmC : m ∈ C := huv_C ⟨hm.1, hm.2.trans hcv⟩
    exact hm.2.not_ge (csInf_le (OrderBot.bddBelow C) hmC)
  have hd_mem : (d : ℝ) ∈ cantorSet := by
    by_contra hd_not
    obtain ⟨u, v, hud, hdv, huv_sub⟩ := exists_Ioo_subset_compl_cantorSet hd_not
    obtain ⟨w, hw⟩ := exists_midpoint_mem_Ioo (max_lt hud hcd)
    have hwC : w ∈ C := hC_eq ▸ ⟨lt_of_le_of_lt (le_max_right u c) hw.1, hw.2⟩
    have huv_C : Ioo u v ⊆ C :=
      (isPreconnected_Ioo.subset_connectedComponentIn
        ⟨lt_of_le_of_lt (le_max_left u c) hw.1, hw.2.trans hdv⟩ huv_sub).trans
        (connectedComponentIn_eq hwC).symm.subset
    obtain ⟨m, hm⟩ := exists_midpoint_mem_Ioo hdv
    have hmC : m ∈ C := huv_C ⟨hud.trans hm.1, hm.2⟩
    exact hm.1.not_ge (le_csSup (OrderTop.bddAbove C) hmC)
  exact ⟨hC_eq, hcd, hc_mem, hd_mem, hC_sub_U₀⟩

private theorem cantorComplComponents_Ioo_endpoints {a b : I} (hab : a < b)
    (hC : Ioo a b ∈ cantorComplComponents) :
    (a : ℝ) ∈ cantorSet ∧ (b : ℝ) ∈ cantorSet ∧ (∀ t ∈ Ioo a b, (t : ℝ) ∉ cantorSet) := by
  obtain ⟨h_eq, h_lt, ha_mem, hb_mem, h_compl⟩ := cantorComplComponents_eq_Ioo_endpoints hC
  obtain ⟨ha_eq, hb_eq⟩ := (Ioo_eq_Ioo_iff_unitInterval hab h_lt).mp h_eq
  exact ⟨ha_eq ▸ ha_mem, hb_eq ▸ hb_mem, h_compl⟩

private theorem cantorSet_not_isolated {x : ℝ} (hx : x ∈ cantorSet) :
    ∃ y : ℕ → ℝ, (∀ n, y n ∈ cantorSet ∧ y n ≠ x) ∧ Tendsto y atTop (𝓝 x) := by
  let s : ℕ → Bool := cantorSetEquivNatToBool ⟨x, hx⟩
  let sFlip : ℕ → ℕ → Bool := fun n k ↦ if k = n then !(s k) else s k
  let y : ℕ → ℝ := fun n ↦ (cantorSetHomeomorphNatToBool.symm (sFlip n) : ℝ)
  have h_tendsto_seq : Tendsto sFlip atTop (𝓝 s) := by
    rw [tendsto_pi_nhds]
    intro k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hkn : k ≠ n := by omega
    simp [sFlip, hkn]
  have h_symm_s : (cantorSetHomeomorphNatToBool.symm s : ℝ) = x := by
    have h_eq : cantorSetHomeomorphNatToBool.symm s = ⟨x, hx⟩ :=
      cantorSetEquivNatToBool.symm_apply_apply ⟨x, hx⟩
    exact congr_arg Subtype.val h_eq
  refine ⟨y, fun n ↦ ⟨(cantorSetHomeomorphNatToBool.symm (sFlip n)).2, ?_⟩, ?_⟩
  · intro hyx
    have h_eq : cantorSetHomeomorphNatToBool.symm (sFlip n) =
        cantorSetHomeomorphNatToBool.symm s := by
      ext
      exact hyx.trans h_symm_s.symm
    have h_seq_eq : sFlip n = s := cantorSetHomeomorphNatToBool.symm.injective h_eq
    have h_bit := congr_fun h_seq_eq n
    simp only [sFlip, ↓reduceIte] at h_bit
    exact Bool.not_ne_self (s n) h_bit
  · have h_cont : Continuous fun f : ℕ → Bool ↦ (cantorSetHomeomorphNatToBool.symm f : ℝ) :=
      continuous_subtype_val.comp cantorSetHomeomorphNatToBool.symm.continuous
    have h_lim : Tendsto (fun n ↦ (cantorSetHomeomorphNatToBool.symm (sFlip n) : ℝ))
        atTop (𝓝 (cantorSetHomeomorphNatToBool.symm s : ℝ)) :=
      (h_cont.tendsto s).comp h_tendsto_seq
    simpa [y, h_symm_s] using h_lim

private theorem not_adjacent_cantorComplComponents {a b d : I} (hab : a < b) (hbd : b < d)
    (h1 : Ioo a b ∈ cantorComplComponents) (h2 : Ioo b d ∈ cantorComplComponents) : False := by
  obtain ⟨_, hb_mem, h1_compl⟩ := cantorComplComponents_Ioo_endpoints hab h1
  obtain ⟨_, _, h2_compl⟩ := cantorComplComponents_Ioo_endpoints hbd h2
  obtain ⟨y, hy_mem, hy_lim⟩ := cantorSet_not_isolated hb_mem
  have h_open : (Ioo (a : ℝ) (d : ℝ)) ∈ 𝓝 (b : ℝ) :=
    isOpen_Ioo.mem_nhds ⟨hab, hbd⟩
  have h_ev : ∀ᶠ n in atTop, y n ∈ Ioo (a : ℝ) (d : ℝ) := hy_lim.eventually h_open
  obtain ⟨n, hn⟩ := h_ev.exists
  have hyI : y n ∈ Icc (0 : ℝ) 1 := cantorSet_subset_unitInterval (hy_mem n).1
  let ynI : I := ⟨y n, hyI.1, hyI.2⟩
  rcases lt_trichotomy ynI b with hlt | heq | hgt
  · exact h1_compl ynI ⟨hn.1, hlt⟩ (hy_mem n).1
  · exact (hy_mem n).2 (congr_arg Subtype.val heq)
  · exact h2_compl ynI ⟨hgt, hn.2⟩ (hy_mem n).1

/-- Section 1, L121: The connected components of `[0, 1] \ cantorSet` form a collapsible
open-interval collection. -/
theorem isCollapsibleIntervalCollection_cantorComplComponents :
    IsCollapsibleIntervalCollection cantorComplComponents := by
  rw [isCollapsibleIntervalCollection_iff]
  refine ⟨fun C hC ↦ ?_, fun h01 ↦ ?_, fun C₁ hC₁ C₂ hC₂ hne ↦ ?_⟩
  · obtain ⟨hC_eq, hcd, _, _, _⟩ := cantorComplComponents_eq_Ioo_endpoints hC
    exact ⟨sInf C, sSup C, hcd, hC_eq⟩
  · have hmem : Ioo (0 : I) 1 ∈ cantorComplComponents := by simp [h01]
    obtain ⟨_, _, hcompl⟩ := cantorComplComponents_Ioo_endpoints zero_lt_one hmem
    let q : I := ⟨1 / 4, by norm_num, by norm_num⟩
    have hq : q ∈ Ioo (0 : I) 1 := ⟨by change (0 : ℝ) < 1 / 4; norm_num,
      by change (1 / 4 : ℝ) < 1; norm_num⟩
    exact hcompl q hq quarter_mem_cantorSet
  · obtain ⟨hC₁_eq, h1_lt, _, _, _⟩ := cantorComplComponents_eq_Ioo_endpoints hC₁
    obtain ⟨hC₂_eq, h2_lt, _, _, _⟩ := cantorComplComponents_eq_Ioo_endpoints hC₂
    set a := sInf C₁
    set b := sSup C₁
    set c := sInf C₂
    set d := sSup C₂
    have hC₁_sub : Ioo a b ∈ cantorComplComponents := hC₁_eq ▸ hC₁
    have hC₂_sub : Ioo c d ∈ cantorComplComponents := hC₂_eq ▸ hC₂
    rcases hC₁ with ⟨t₁, _, ht₁⟩
    rcases hC₂ with ⟨t₂, _, ht₂⟩
    have hdisj : Disjoint (Ioo a b) (Ioo c d) := by
      rw [← hC₁_eq, ← hC₂_eq, ht₁, ht₂, Set.disjoint_left]
      exact fun s hs₁ hs₂ ↦ hne (ht₁.trans ((connectedComponentIn_eq hs₁).trans
        (connectedComponentIn_eq hs₂).symm |>.trans ht₂.symm))
    rw [Function.onFun, hC₁_eq, hC₂_eq, disjoint_closure_Ioo_iff_unitInterval h1_lt h2_lt]
    rcases (disjoint_Ioo_Ioo_iff_unitInterval h1_lt h2_lt).mp hdisj with hbc | hda
    · rcases eq_or_lt_of_le hbc with h_eq | hlt
      · exact False.elim
          (not_adjacent_cantorComplComponents h1_lt (h_eq ▸ h2_lt) hC₁_sub (h_eq ▸ hC₂_sub))
      · exact Or.inl hlt
    · rcases eq_or_lt_of_le hda with h_eq | hlt
      · exact False.elim
          (not_adjacent_cantorComplComponents h2_lt (h_eq ▸ h1_lt) hC₂_sub (h_eq ▸ hC₁_sub))
      · exact Or.inr hlt

private theorem eq_empty_Ioo_inter_cantorSet_of_cantorFunction_eq {x y : ℝ}
    (hx : x ∈ cantorSet) (hy : y ∈ cantorSet) (hxy : x < y)
    (hC : TauCeti.cantorFunction x = TauCeti.cantorFunction y) :
    ∀ z ∈ Ioo x y, z ∉ cantorSet := by
  let bx : ℕ → Bool := cantorSetEquivNatToBool ⟨x, hx⟩
  let by_ : ℕ → Bool := cantorSetEquivNatToBool ⟨y, hy⟩
  have hx_dig : x = Real.ofDigits fun i ↦ cond (bx i) (2 : Fin 3) 0 :=
    congr_arg Subtype.val (cantorSetEquivNatToBool.symm_apply_apply ⟨x, hx⟩).symm
  have hy_dig : y = Real.ofDigits fun i ↦ cond (by_ i) (2 : Fin 3) 0 :=
    congr_arg Subtype.val (cantorSetEquivNatToBool.symm_apply_apply ⟨y, hy⟩).symm
  have hne : bx ≠ by_ := by
    intro heq
    have : x = y := hx_dig.trans ((congr_arg (fun f : ℕ → Bool ↦
      Real.ofDigits fun i ↦ cond (f i) (2 : Fin 3) 0) heq).trans hy_dig.symm)
    exact hxy.ne this
  classical
  let k : ℕ := Nat.find (Function.ne_iff.mp hne)
  have hk_min : ∀ i < k, bx i = by_ i := fun i hi ↦
    not_not.mp (Nat.find_min (Function.ne_iff.mp hne) hi)
  have hk_ne : bx k ≠ by_ k := Nat.find_spec (Function.ne_iff.mp hne)
  have hk_bits : bx k = false ∧ by_ k = true := by
    cases hbx : bx k <;> cases hby : by_ k
    · exact False.elim (hk_ne (hbx.trans hby.symm))
    · exact ⟨rfl, rfl⟩
    · exfalso
      have h_yx : y < x := by
        rw [hy_dig, hx_dig]
        exact Real.ofDigits_lt_ofDigits_of_add_one_lt (n := k)
          (fun i hi ↦ by simp [hk_min i hi]) (by simp [hbx, hby])
      exact hxy.not_gt h_yx
    · exact False.elim (hk_ne (hbx.trans hby.symm))
  have h_bin_eq :
      Real.ofDigits (fun i ↦ cond (bx i) (1 : Fin 2) 0) =
      Real.ofDigits (fun i ↦ cond (by_ i) (1 : Fin 2) 0) := by
    rw [← TauCeti.cantorFunction_of_mem_cantorSet hx,
      ← TauCeti.cantorFunction_of_mem_cantorSet hy, hC]
  conv_lhs at h_bin_eq =>
    rw [Real.ofDigits_eq_sum_add_ofDigits _ (k + 1), Finset.sum_range_succ]
  conv_rhs at h_bin_eq =>
    rw [Real.ofDigits_eq_sum_add_ofDigits _ (k + 1), Finset.sum_range_succ]
  have h_pref_sum :
      ∑ i ∈ Finset.range k, Real.ofDigitsTerm (fun j ↦ cond (bx j) (1 : Fin 2) 0) i =
      ∑ i ∈ Finset.range k, Real.ofDigitsTerm (fun j ↦ cond (by_ j) (1 : Fin 2) 0) i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [Real.ofDigitsTerm, hk_min i (Finset.mem_range.mp hi)]
  have hx_k_term : Real.ofDigitsTerm (fun j ↦ cond (bx j) (1 : Fin 2) 0) k = 0 := by
    simp [Real.ofDigitsTerm, hk_bits.1]
  have hy_k_term :
      Real.ofDigitsTerm (fun j ↦ cond (by_ j) (1 : Fin 2) 0) k = ((2 : ℝ) ^ (k + 1))⁻¹ := by
    simp [Real.ofDigitsTerm, hk_bits.2]
  rw [h_pref_sum, hx_k_term, hy_k_term] at h_bin_eq
  let tailX : ℕ → Fin 2 := fun i ↦ cond (bx (i + (k + 1))) 1 0
  let tailY : ℕ → Fin 2 := fun i ↦ cond (by_ (i + (k + 1))) 1 0
  have h_tail_rel : Real.ofDigits tailX = 1 + Real.ofDigits tailY := by
    have hpow : ((2 : ℝ) ^ (k + 1)) ≠ 0 := by positivity
    have h1 : ((2 : ℝ) ^ (k + 1))⁻¹ * Real.ofDigits tailX =
        ((2 : ℝ) ^ (k + 1))⁻¹ * (1 + Real.ofDigits tailY) := by
      dsimp [tailX, tailY]
      linarith
    exact mul_left_cancel₀ (inv_ne_zero hpow) h1
  have h_tailX_one : Real.ofDigits tailX = 1 :=
    le_antisymm (Real.ofDigits_le_one tailX) (by linarith [Real.ofDigits_nonneg tailY])
  have h_tailY_zero : Real.ofDigits tailY = 0 := by linarith
  have hbx_tail : ∀ j > k, bx j = true := by
    intro j hj
    obtain ⟨m, rfl⟩ : ∃ m, j = m + (k + 1) := ⟨j - (k + 1), by omega⟩
    by_contra h_false
    have hm : bx (m + (k + 1)) = false := Bool.eq_false_iff.mpr h_false
    have h_term_lt :
        Real.ofDigitsTerm tailX m < Real.ofDigitsTerm (fun _ ↦ (1 : Fin 2)) m := by
      simp only [Real.ofDigitsTerm, tailX, hm, Bool.cond_false, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, CharP.cast_eq_zero, zero_mul, Nat.mod_succ, Nat.cast_one, one_mul]
      positivity
    have h_term_le : ∀ i,
        Real.ofDigitsTerm tailX i ≤ Real.ofDigitsTerm (fun _ ↦ (1 : Fin 2)) i := fun i ↦ by
      simp only [Real.ofDigitsTerm, tailX]
      cases bx (i + (k + 1)) <;> simp
    have h_lt_one : Real.ofDigits tailX < Real.ofDigits (fun _ ↦ (1 : Fin 2)) :=
      Real.summable_ofDigitsTerm.tsum_lt_tsum h_term_le h_term_lt Real.summable_ofDigitsTerm
    have h_ones : Real.ofDigits (fun _ ↦ (1 : Fin 2)) = 1 := by
      simpa [show (fun _ ↦ (1 : Fin 2)) = fun _ ↦ Fin.last 1 from rfl] using
        Real.ofDigits_const_last_eq_one 1
    linarith
  have hby_tail : ∀ j > k, by_ j = false := by
    intro j hj
    obtain ⟨m, rfl⟩ : ∃ m, j = m + (k + 1) := ⟨j - (k + 1), by omega⟩
    by_contra h_true
    have hm : by_ (m + (k + 1)) = true := Bool.eq_true_of_not_eq_false h_true
    have h_pos : (0 : ℝ) < Real.ofDigitsTerm tailY m := by
      simp only [Real.ofDigitsTerm, tailY, hm, Bool.cond_true, Fin.coe_ofNat_eq_mod,
        Nat.mod_succ, Nat.cast_one, one_mul]
      positivity
    have h_le : Real.ofDigitsTerm tailY m ≤ Real.ofDigits tailY :=
      Real.summable_ofDigitsTerm.le_tsum m fun _ _ ↦ Real.ofDigitsTerm_nonneg
    linarith
  intro z hz hz_mem
  let bz : ℕ → Bool := cantorSetEquivNatToBool ⟨z, hz_mem⟩
  have hz_dig : z = Real.ofDigits fun i ↦ cond (bz i) (2 : Fin 3) 0 :=
    congr_arg Subtype.val (cantorSetEquivNatToBool.symm_apply_apply ⟨z, hz_mem⟩).symm
  have h_pref_z : ∀ i < k, bz i = bx i := by
    by_contra h_diff
    push Not at h_diff
    let m : ℕ := Nat.find h_diff
    have hm_spec : m < k ∧ bz m ≠ bx m := Nat.find_spec h_diff
    have hm_min : ∀ i < m, bz i = bx i := fun i hi ↦ by
      by_contra hne_i
      exact Nat.find_min h_diff hi ⟨hi.trans hm_spec.1, hne_i⟩
    cases hbz : bz m <;> cases hbx : bx m
    · exact hm_spec.2 (hbz.trans hbx.symm)
    · have h_zx : z < x := by
        rw [hz_dig, hx_dig]
        exact Real.ofDigits_lt_ofDigits_of_add_one_lt (n := m)
          (fun i hi ↦ by simp [hm_min i hi]) (by simp [hbz, hbx])
      exact hz.1.not_gt h_zx
    · have hby_m : by_ m = false := (hk_min m hm_spec.1).symm.trans hbx
      have h_yz : y < z := by
        rw [hy_dig, hz_dig]
        exact Real.ofDigits_lt_ofDigits_of_add_one_lt (n := m)
          (fun i hi ↦ by simp [hm_min i hi, hk_min i (hi.trans hm_spec.1)])
          (by simp [hby_m, hbz])
      exact hz.2.not_gt h_yz
    · exact hm_spec.2 (hbz.trans hbx.symm)
  cases hbz_k : bz k
  · have h_ne_zx : bz ≠ bx := by
      intro heq
      exact hz.1.ne (hx_dig.trans ((congr_arg (fun f : ℕ → Bool ↦
        Real.ofDigits fun i ↦ cond (f i) (2 : Fin 3) 0) heq.symm).trans hz_dig.symm))
    let m : ℕ := Nat.find (Function.ne_iff.mp h_ne_zx)
    have hm_min : ∀ i < m, bz i = bx i := fun i hi ↦
      not_not.mp (Nat.find_min (Function.ne_iff.mp h_ne_zx) hi)
    have hm_ne : bz m ≠ bx m := Nat.find_spec (Function.ne_iff.mp h_ne_zx)
    have hm_gt : k < m := by
      rcases lt_trichotomy m k with hlt | heq | hgt
      · exact False.elim (hm_ne (h_pref_z m hlt))
      · exact False.elim (hm_ne (heq ▸ (hbz_k.trans hk_bits.1.symm)))
      · exact hgt
    have hbx_m : bx m = true := hbx_tail m hm_gt
    have hbz_m : bz m = false := by
      cases h : bz m
      · rfl
      · exact False.elim (hm_ne (h.trans hbx_m.symm))
    have h_zx : z < x := by
      rw [hz_dig, hx_dig]
      exact Real.ofDigits_lt_ofDigits_of_add_one_lt (n := m)
        (fun i hi ↦ by simp [hm_min i hi]) (by simp [hbz_m, hbx_m])
    exact hz.1.not_gt h_zx
  · have h_ne_zy : bz ≠ by_ := by
      intro heq
      exact hz.2.ne (hz_dig.trans ((congr_arg (fun f : ℕ → Bool ↦
        Real.ofDigits fun i ↦ cond (f i) (2 : Fin 3) 0) heq).trans hy_dig.symm))
    let m : ℕ := Nat.find (Function.ne_iff.mp h_ne_zy)
    have hm_min : ∀ i < m, bz i = by_ i := fun i hi ↦
      not_not.mp (Nat.find_min (Function.ne_iff.mp h_ne_zy) hi)
    have hm_ne : bz m ≠ by_ m := Nat.find_spec (Function.ne_iff.mp h_ne_zy)
    have hm_gt : k < m := by
      rcases lt_trichotomy m k with hlt | heq | hgt
      · exact False.elim (hm_ne ((h_pref_z m hlt).trans (hk_min m hlt)))
      · exact False.elim (hm_ne (heq ▸ (hbz_k.trans hk_bits.2.symm)))
      · exact hgt
    have hby_m : by_ m = false := hby_tail m hm_gt
    have hbz_m : bz m = true := by
      cases h : bz m
      · exact False.elim (hm_ne (h.trans hby_m.symm))
      · rfl
    have h_yz : y < z := by
      rw [hy_dig, hz_dig]
      exact Real.ofDigits_lt_ofDigits_of_add_one_lt (n := m)
        (fun i hi ↦ by simp [hm_min i hi]) (by simp [hby_m, hbz_m])
    exact hz.2.not_gt h_yz

/-- Section 1, L121: The ternary Cantor function is a collapsing function for the connected
components of `[0, 1] \ cantorSet`. -/
theorem isCollapsingFunction_cantorUnitInterval :
    IsCollapsingFunction cantorComplComponents cantorUnitInterval := by
  rw [isCollapsingFunction_iff]
  refine ⟨continuous_cantorUnitInterval, monotone_cantorUnitInterval,
    surjective_cantorUnitInterval, fun U hU s hs t ht ↦ ?_, fun s t hst hnot ↦ ?_⟩
  · obtain ⟨hU_eq, hab, _, _, hcompl⟩ := cantorComplComponents_eq_Ioo_endpoints hU
    rw [hU_eq] at hs ht
    exact cantorUnitInterval_eq_on_closure_Ioo_of_disjoint_cantorSet hab
      (fun u hu ↦ hcompl u (hU_eq ▸ hu)) hs ht
  · refine lt_of_le_of_ne (monotone_cantorUnitInterval hst.le) fun heq ↦ ?_
    have hC_st : TauCeti.cantorFunction (s : ℝ) = TauCeti.cantorFunction (t : ℝ) := by
      simpa only [coe_cantorUnitInterval] using congr_arg Subtype.val heq
    let S₁ : Set ℝ := cantorSet ∩ Ici (s : ℝ)
    let S₂ : Set ℝ := cantorSet ∩ Iic (t : ℝ)
    have hS₁_closed : IsClosed S₁ := isClosed_cantorSet.inter isClosed_Ici
    have hS₂_closed : IsClosed S₂ := isClosed_cantorSet.inter isClosed_Iic
    have hS₁_ne : S₁.Nonempty := ⟨1, one_mem_cantorSet, s.2.2⟩
    have hS₂_ne : S₂.Nonempty := ⟨0, zero_mem_cantorSet, t.2.1⟩
    have hS₁_bdd : BddBelow S₁ := ⟨0, fun _ hz ↦ (cantorSet_subset_unitInterval hz.1).1⟩
    have hS₂_bdd : BddAbove S₂ := ⟨1, fun _ hz ↦ (cantorSet_subset_unitInterval hz.1).2⟩
    let s' : ℝ := sInf S₁
    let t' : ℝ := sSup S₂
    have hs'_mem : s' ∈ S₁ := hS₁_closed.csInf_mem hS₁_ne hS₁_bdd
    have ht'_mem : t' ∈ S₂ := hS₂_closed.csSup_mem hS₂_ne hS₂_bdd
    have hs'_I : s' ∈ Icc (0 : ℝ) 1 := cantorSet_subset_unitInterval hs'_mem.1
    have ht'_I : t' ∈ Icc (0 : ℝ) 1 := cantorSet_subset_unitInterval ht'_mem.1
    let s'I : I := ⟨s', hs'_I.1, hs'_I.2⟩
    let t'I : I := ⟨t', ht'_I.1, ht'_I.2⟩
    have hs_analysis : TauCeti.cantorFunction (s : ℝ) = TauCeti.cantorFunction s' ∧
        s' < (t : ℝ) ∧
        ((s : ℝ) < s' → ∃ a < s'I, Ioo a s'I ∈ cantorComplComponents ∧ s ∈ Ioo a s'I) := by
      by_cases hs_in : (s : ℝ) ∈ cantorSet
      · have hs_eq : s' = s := le_antisymm (csInf_le hS₁_bdd ⟨hs_in, le_rfl⟩) hs'_mem.2
        refine ⟨by rw [hs_eq], ?_, fun hlt ↦ False.elim (hlt.ne hs_eq.symm)⟩
        rw [hs_eq]
        exact hst
      · let U₁ : Set I := connectedComponentIn ((↑) ⁻¹' cantorSetᶜ : Set I) s
        have hU₁_mem : U₁ ∈ cantorComplComponents := ⟨s, hs_in, rfl⟩
        obtain ⟨hU₁_eq, h_lt₁, _, hb₁_mem, hU₁_compl⟩ :=
          cantorComplComponents_eq_Ioo_endpoints hU₁_mem
        set a := sInf U₁
        set b := sSup U₁
        have hs_mem_U₁ : s ∈ Ioo a b := hU₁_eq ▸ mem_connectedComponentIn hs_in
        have hb_eq_s' : (b : ℝ) = s' := by
          refine le_antisymm ?_ (csInf_le hS₁_bdd ⟨hb₁_mem, hs_mem_U₁.2.le⟩)
          by_contra hlt
          push Not at hlt
          have hs'_in_U₁ : s'I ∈ U₁ := by
            rw [hU₁_eq]
            exact ⟨lt_of_lt_of_le hs_mem_U₁.1 hs'_mem.2, hlt⟩
          exact hU₁_compl s'I hs'_in_U₁ hs'_mem.1
        have htb : b < t := by
          by_contra hle
          push Not at hle
          refine hnot ⟨U₁, hU₁_mem, ?_, ?_⟩ <;> rw [hU₁_eq, closure_Ioo_unitInterval h_lt₁]
          · exact ⟨hs_mem_U₁.1.le, hs_mem_U₁.2.le⟩
          · exact ⟨hs_mem_U₁.1.le.trans hst.le, hle⟩
        have h_const : cantorUnitInterval s = cantorUnitInterval b :=
          cantorUnitInterval_eq_on_closure_Ioo_of_disjoint_cantorSet h_lt₁
            (fun u hu ↦ hU₁_compl u (hU₁_eq ▸ hu))
            (by rw [closure_Ioo_unitInterval h_lt₁]; exact ⟨hs_mem_U₁.1.le, hs_mem_U₁.2.le⟩)
            (by rw [closure_Ioo_unitInterval h_lt₁]; exact ⟨h_lt₁.le, le_rfl⟩)
        have h_const_real : TauCeti.cantorFunction (s : ℝ) = TauCeti.cantorFunction s' := by
          rw [← hb_eq_s']
          simpa only [coe_cantorUnitInterval] using congr_arg Subtype.val h_const
        have h_b_eq_s'I : b = s'I := Subtype.ext hb_eq_s'
        refine ⟨h_const_real, hb_eq_s' ▸ htb, fun _ ↦ ⟨a, h_b_eq_s'I ▸ h_lt₁, ?_, ?_⟩⟩
        · rw [← h_b_eq_s'I, ← hU₁_eq]; exact hU₁_mem
        · rwa [← h_b_eq_s'I]
    have ht_analysis : TauCeti.cantorFunction (t : ℝ) = TauCeti.cantorFunction t' ∧
        (s : ℝ) < t' ∧
        (t' < (t : ℝ) → ∃ d > t'I, Ioo t'I d ∈ cantorComplComponents ∧ t ∈ Ioo t'I d) := by
      by_cases ht_in : (t : ℝ) ∈ cantorSet
      · have ht_eq : t' = t := le_antisymm ht'_mem.2 (le_csSup hS₂_bdd ⟨ht_in, le_rfl⟩)
        refine ⟨by rw [ht_eq], ?_, fun hlt ↦ False.elim (hlt.ne ht_eq)⟩
        rw [ht_eq]
        exact hst
      · let U₂ : Set I := connectedComponentIn ((↑) ⁻¹' cantorSetᶜ : Set I) t
        have hU₂_mem : U₂ ∈ cantorComplComponents := ⟨t, ht_in, rfl⟩
        obtain ⟨hU₂_eq, h_lt₂, hc₂_mem, _, hU₂_compl⟩ :=
          cantorComplComponents_eq_Ioo_endpoints hU₂_mem
        set c := sInf U₂
        set d := sSup U₂
        have ht_mem_U₂ : t ∈ Ioo c d := hU₂_eq ▸ mem_connectedComponentIn ht_in
        have hc_eq_t' : (c : ℝ) = t' := by
          refine le_antisymm (le_csSup hS₂_bdd ⟨hc₂_mem, ht_mem_U₂.1.le⟩) ?_
          by_contra hlt
          push Not at hlt
          have ht'_in_U₂ : t'I ∈ U₂ := by
            rw [hU₂_eq]
            exact ⟨hlt, lt_of_le_of_lt ht'_mem.2 ht_mem_U₂.2⟩
          exact hU₂_compl t'I ht'_in_U₂ ht'_mem.1
        have hsc : s < c := by
          by_contra hle
          push Not at hle
          refine hnot ⟨U₂, hU₂_mem, ?_, ?_⟩ <;> rw [hU₂_eq, closure_Ioo_unitInterval h_lt₂]
          · exact ⟨hle, hst.le.trans ht_mem_U₂.2.le⟩
          · exact ⟨ht_mem_U₂.1.le, ht_mem_U₂.2.le⟩
        have h_const : cantorUnitInterval t = cantorUnitInterval c :=
          cantorUnitInterval_eq_on_closure_Ioo_of_disjoint_cantorSet h_lt₂
            (fun u hu ↦ hU₂_compl u (hU₂_eq ▸ hu))
            (by rw [closure_Ioo_unitInterval h_lt₂]; exact ⟨ht_mem_U₂.1.le, ht_mem_U₂.2.le⟩)
            (by rw [closure_Ioo_unitInterval h_lt₂]; exact ⟨le_rfl, h_lt₂.le⟩)
        have h_const_real : TauCeti.cantorFunction (t : ℝ) = TauCeti.cantorFunction t' := by
          rw [← hc_eq_t']
          simpa only [coe_cantorUnitInterval] using congr_arg Subtype.val h_const
        have h_c_eq_t'I : c = t'I := Subtype.ext hc_eq_t'
        refine ⟨h_const_real, hc_eq_t' ▸ hsc, fun _ ↦ ⟨d, h_c_eq_t'I ▸ h_lt₂, ?_, ?_⟩⟩
        · rw [← h_c_eq_t'I, ← hU₂_eq]; exact hU₂_mem
        · rwa [← h_c_eq_t'I]
    have h_disj_cl : cantorComplComponents.PairwiseDisjoint closure :=
      ((isCollapsibleIntervalCollection_iff cantorComplComponents).mp
        isCollapsibleIntervalCollection_cantorComplComponents).2.2
    have hs'_lt_t' : s' < t' := by
      rcases lt_trichotomy s' t' with hlt | heq | hgt
      · exact hlt
      · rcases eq_or_lt_of_le hs'_mem.2 with hs_eq | hs_lt
        · have ht'_lt : t' < (t : ℝ) := by linarith [show (s : ℝ) < t from hst]
          obtain ⟨d, hd_gt, hU₂, ht_mem⟩ := ht_analysis.2.2 ht'_lt
          have h_st_eq : s = t'I := Subtype.ext (hs_eq.trans heq)
          refine False.elim (hnot ⟨Ioo t'I d, hU₂, ?_, ?_⟩) <;>
            rw [closure_Ioo_unitInterval hd_gt]
          · rw [h_st_eq]; exact ⟨le_rfl, hd_gt.le⟩
          · exact ⟨ht_mem.1.le, ht_mem.2.le⟩
        · obtain ⟨a, ha_lt, hU₁, hs_mem⟩ := hs_analysis.2.2 hs_lt
          rcases eq_or_lt_of_le ht'_mem.2 with ht_eq | ht_lt
          · have h_ts_eq : t = s'I := Subtype.ext (ht_eq.symm.trans heq.symm)
            refine False.elim (hnot ⟨Ioo a s'I, hU₁, ?_, ?_⟩) <;>
              rw [closure_Ioo_unitInterval ha_lt]
            · exact ⟨hs_mem.1.le, hs_mem.2.le⟩
            · rw [h_ts_eq]; exact ⟨ha_lt.le, le_rfl⟩
          · obtain ⟨d, hd_gt, hU₂, _⟩ := ht_analysis.2.2 ht_lt
            have h_st_I : s'I = t'I := Subtype.ext heq
            rw [← h_st_I] at hd_gt hU₂
            have h_ne : Ioo a s'I ≠ Ioo s'I d := fun h ↦
              ha_lt.ne ((Ioo_eq_Ioo_iff_unitInterval ha_lt hd_gt).mp h).1
            have h_cl_disj := h_disj_cl hU₁ hU₂ h_ne
            rw [Function.onFun, closure_Ioo_unitInterval ha_lt,
              closure_Ioo_unitInterval hd_gt] at h_cl_disj
            exact False.elim (Set.disjoint_left.mp h_cl_disj ⟨ha_lt.le, le_rfl⟩ ⟨le_rfl, hd_gt.le⟩)
      · have hs_lt : (s : ℝ) < s' := by linarith [ht_analysis.2.1]
        obtain ⟨a, ha_lt, hU₁, hs_mem⟩ := hs_analysis.2.2 hs_lt
        have hU₁_compl := (cantorComplComponents_eq_Ioo_endpoints hU₁).2.2.2.2
        have h_t'_gt_s : (s : ℝ) < t' := ht_analysis.2.1
        have h_t'_in : t'I ∈ Ioo a s'I := ⟨hs_mem.1.trans h_t'_gt_s, hgt⟩
        exact False.elim (hU₁_compl t'I h_t'_in ht'_mem.1)
    have hC_s't' : TauCeti.cantorFunction s' = TauCeti.cantorFunction t' :=
      hs_analysis.1.symm.trans (hC_st.trans ht_analysis.1)
    have h_empty_gap :=
      eq_empty_Ioo_inter_cantorSet_of_cantorFunction_eq hs'_mem.1 ht'_mem.1 hs'_lt_t' hC_s't'
    have hs't'_I : s'I < t'I := hs'_lt_t'
    obtain ⟨m, hm⟩ := exists_midpoint_mem_Ioo hs't'_I
    have hm_not : (m : ℝ) ∉ cantorSet := h_empty_gap m hm
    let W : Set I := connectedComponentIn ((↑) ⁻¹' cantorSetᶜ : Set I) m
    have hW_mem : W ∈ cantorComplComponents := ⟨m, hm_not, rfl⟩
    obtain ⟨hW_eq, _, _, _, _⟩ := cantorComplComponents_eq_Ioo_endpoints hW_mem
    have h_sub_W : Ioo s'I t'I ⊆ W :=
      isPreconnected_Ioo.subset_connectedComponentIn hm fun u hu ↦ h_empty_gap u hu
    rw [hW_eq] at h_sub_W
    have hs'_le_inf : sInf W ≤ s'I := ((Ioo_subset_Ioo_iff_unitInterval hs't'_I).mp h_sub_W).1
    have hsup_le_t' : t'I ≤ sSup W := ((Ioo_subset_Ioo_iff_unitInterval hs't'_I).mp h_sub_W).2
    have hW_compl := (cantorComplComponents_eq_Ioo_endpoints hW_mem).2.2.2.2
    have hinf_eq : sInf W = s'I := by
      refine le_antisymm hs'_le_inf ?_
      by_contra hlt
      push Not at hlt
      have hs'_in_W : s'I ∈ W := by
        rw [hW_eq]
        exact ⟨hlt, hs't'_I.trans_le hsup_le_t'⟩
      exact hW_compl s'I hs'_in_W hs'_mem.1
    have hsup_eq : sSup W = t'I := by
      refine le_antisymm ?_ hsup_le_t'
      by_contra hlt
      push Not at hlt
      have ht'_in_W : t'I ∈ W := by
        rw [hW_eq]
        exact ⟨hs'_le_inf.trans_lt hs't'_I, hlt⟩
      exact hW_compl t'I ht'_in_W ht'_mem.1
    have hW_exact : Ioo s'I t'I ∈ cantorComplComponents := by
      rwa [← hinf_eq, ← hsup_eq, ← hW_eq]
    have hs_eq_s' : s = s'I := by
      refine Subtype.ext (le_antisymm hs'_mem.2 ?_)
      by_contra hlt
      push Not at hlt
      obtain ⟨a, ha_lt, hU₁, _⟩ := hs_analysis.2.2 hlt
      have h_ne : Ioo a s'I ≠ Ioo s'I t'I := fun h ↦
        ha_lt.ne ((Ioo_eq_Ioo_iff_unitInterval ha_lt hs't'_I).mp h).1
      have h_cl_disj := h_disj_cl hU₁ hW_exact h_ne
      rw [Function.onFun, closure_Ioo_unitInterval ha_lt,
        closure_Ioo_unitInterval hs't'_I] at h_cl_disj
      exact Set.disjoint_left.mp h_cl_disj ⟨ha_lt.le, le_rfl⟩ ⟨le_rfl, hs't'_I.le⟩
    have ht_eq_t' : t = t'I := by
      refine Subtype.ext (le_antisymm ?_ ht'_mem.2)
      by_contra hlt
      push Not at hlt
      obtain ⟨d, hd_gt, hU₂, _⟩ := ht_analysis.2.2 hlt
      have h_ne : Ioo s'I t'I ≠ Ioo t'I d := fun h ↦
        hs't'_I.ne ((Ioo_eq_Ioo_iff_unitInterval hs't'_I hd_gt).mp h).1
      have h_cl_disj := h_disj_cl hW_exact hU₂ h_ne
      rw [Function.onFun, closure_Ioo_unitInterval hs't'_I,
        closure_Ioo_unitInterval hd_gt] at h_cl_disj
      exact Set.disjoint_left.mp h_cl_disj ⟨hs't'_I.le, le_rfl⟩ ⟨le_rfl, hd_gt.le⟩
    refine hnot ⟨Ioo s'I t'I, hW_exact, ?_, ?_⟩ <;>
      rw [closure_Ioo_unitInterval hs't'_I]
    · rw [hs_eq_s']; exact ⟨le_rfl, hs't'_I.le⟩
    · rw [ht_eq_t']; exact ⟨hs't'_I.le, le_rfl⟩

/-! ### Section 1, L142: Different maximal loop-cancellations can give different reductions -/

section NonUniqueReductions

variable {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}

private theorem trans_symm_trans_apply_of_le_quarter (β γ : Path x₀ x₁) {t : I}
    (ht : (t : ℝ) ≤ 1 / 4) :
    ((β.trans β.symm).trans γ) t =
      β ⟨4 * (t : ℝ), by linarith [t.2.1], by linarith⟩ := by
  have ht_half : (t : ℝ) ≤ 1 / 2 := ht.trans (by norm_num)
  have ht2_half : 2 * (t : ℝ) ≤ 1 / 2 := by linarith
  simp only [Path.trans_apply, ht_half, ↓reduceDIte, ht2_half]
  congr 1
  ext
  change 2 * (2 * (t : ℝ)) = 4 * (t : ℝ)
  ring

private theorem trans_symm_trans_apply_of_quarter_le_half (β γ : Path x₀ x₁) {t : I}
    (ht1 : 1 / 4 < (t : ℝ)) (ht2 : (t : ℝ) ≤ 1 / 2) :
    ((β.trans β.symm).trans γ) t =
      β ⟨2 - 4 * (t : ℝ), by linarith, by linarith⟩ := by
  have ht2_not : ¬ (2 * (t : ℝ) ≤ 1 / 2) := by linarith
  simp only [Path.trans_apply, ht2, ↓reduceDIte, ht2_not, Path.symm_apply, Function.comp_apply]
  congr 1
  ext
  simp only [unitInterval.coe_symm_eq]
  ring

private theorem trans_symm_trans_apply_of_half_lt (β γ : Path x₀ x₁) {t : I}
    (ht : 1 / 2 < (t : ℝ)) :
    ((β.trans β.symm).trans γ) t =
      γ ⟨2 * (t : ℝ) - 1, by linarith, by linarith [t.2.2]⟩ := by
  have ht_not : ¬ ((t : ℝ) ≤ 1 / 2) := not_le.mpr ht
  simp only [Path.trans_apply, ht_not, ↓reduceDIte]

private theorem trans_symm_trans_apply_quarter (β γ : Path x₀ x₁) :
    ((β.trans β.symm).trans γ) ⟨1 / 4, by norm_num, by norm_num⟩ = x₁ := by
  rw [trans_symm_trans_apply_of_le_quarter β γ (by norm_num)]
  have h1 : (⟨4 * ((⟨1 / 4, by norm_num, by norm_num⟩ : I) : ℝ),
      by norm_num, by norm_num⟩ : I) = 1 := by ext; norm_num
  rw [h1, β.target]

private theorem trans_symm_trans_apply_half (β γ : Path x₀ x₁) :
    ((β.trans β.symm).trans γ) ⟨1 / 2, by norm_num, by norm_num⟩ = x₀ := by
  rw [trans_symm_trans_apply_of_quarter_le_half β γ (by norm_num) (by norm_num)]
  have h0 : (⟨2 - 4 * ((⟨1 / 2, by norm_num, by norm_num⟩ : I) : ℝ),
      by norm_num, by norm_num⟩ : I) = 0 := by ext; norm_num
  rw [h0, β.source]

/-- Section 1, L142: For $\alpha = (\beta \cdot \beta^{-}) \cdot \gamma$, the singleton
loop-cancellation $\mathscr{U} = \{(0, 1/2)\} \in \mathscr{L}(\alpha)$. -/
noncomputable def leftHalfLoopCancellation (β γ : Path x₀ x₁) :
    LoopCancellation ((β.trans β.symm).trans γ) where
  intervals := {Ioo (0 : I) ⟨1 / 2, by norm_num, by norm_num⟩}
  isLoopCancellation := by
    rw [isLoopCancellation_iff]
    refine ⟨pairwiseDisjoint_singleton _ _, fun U hU ↦ ?_⟩
    rw [mem_singleton_iff] at hU
    refine ⟨0, ⟨1 / 2, by norm_num, by norm_num⟩, ?_, hU, ?_⟩
    · change (0 : ℝ) < 1 / 2; norm_num
    · rw [((β.trans β.symm).trans γ).source, trans_symm_trans_apply_half β γ]

@[simp]
theorem leftHalfLoopCancellation_intervals (β γ : Path x₀ x₁) :
    (leftHalfLoopCancellation β γ).intervals =
      {Ioo (0 : I) ⟨1 / 2, by norm_num, by norm_num⟩} := by
  rfl

/-- Section 1, L142: When $\gamma$ is injective, $\mathscr{U} = \{(0, 1/2)\}$ is maximal in
$\mathscr{L}((\beta \cdot \beta^{-}) \cdot \gamma)$. -/
theorem isMaximal_leftHalfLoopCancellation (β : Path x₀ x₁) {γ : Path x₀ x₁}
    (hγ : Injective γ) :
    (leftHalfLoopCancellation β γ).IsMaximal := by
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have h0_half : (0 : I) < half := by change (0 : ℝ) < 1 / 2; norm_num
  rw [LoopCancellation.isMaximal_iff]
  intro 𝒲 hle
  obtain ⟨V, hV, h_sub⟩ := hle (Ioo (0 : I) half)
    (by rw [leftHalfLoopCancellation_intervals]; exact mem_singleton _)
  have h𝒲 := (isLoopCancellation_iff ((β.trans β.symm).trans γ) 𝒲.intervals).mp
    𝒲.isLoopCancellation
  obtain ⟨a, b, hab, rfl, hα_ab⟩ := h𝒲.2 V hV
  obtain ⟨ha0, hb_half⟩ := (Ioo_subset_Ioo_iff_unitInterval h0_half).mp h_sub
  have ha : a = 0 := le_antisymm ha0 a.2.1
  subst ha
  have hb : b = half := by
    refine le_antisymm ?_ hb_half
    by_contra hlt
    push Not at hlt
    have hb_gt : 1 / 2 < (b : ℝ) := hlt
    rw [((β.trans β.symm).trans γ).source, trans_symm_trans_apply_of_half_lt β γ hb_gt] at hα_ab
    have hγ_eq : γ 0 = γ ⟨2 * (b : ℝ) - 1, by linarith, by linarith [b.2.2]⟩ :=
      γ.source.trans hα_ab
    have h0_eq : (0 : ℝ) = 2 * (b : ℝ) - 1 := congr_arg Subtype.val (hγ hγ_eq)
    linarith
  subst hb
  ext W
  refine ⟨fun hW ↦ ?_, fun hW ↦ by
    rw [leftHalfLoopCancellation_intervals, mem_singleton_iff] at hW; rwa [hW]⟩
  rw [leftHalfLoopCancellation_intervals, mem_singleton_iff]
  by_contra hne
  obtain ⟨c, d, hcd, rfl, hα_cd⟩ := h𝒲.2 W hW
  rcases (disjoint_Ioo_Ioo_iff_unitInterval h0_half hcd).mp
      (h𝒲.1 hV hW (Ne.symm hne)) with h_half_c | hd0
  · have h_half_real : (half : ℝ) = 1 / 2 := rfl
    have hc_ge : 1 / 2 ≤ (c : ℝ) := h_half_real ▸ h_half_c
    have hd_gt : 1 / 2 < (d : ℝ) := h_half_c.trans_lt hcd
    have hα_d : ((β.trans β.symm).trans γ) d =
        γ ⟨2 * (d : ℝ) - 1, by linarith, by linarith [d.2.2]⟩ :=
      trans_symm_trans_apply_of_half_lt β γ hd_gt
    have hα_c : ((β.trans β.symm).trans γ) c =
        γ ⟨2 * (c : ℝ) - 1, by linarith, by linarith [c.2.2]⟩ := by
      rcases eq_or_lt_of_le h_half_c with rfl | hlt_c
      · rw [trans_symm_trans_apply_half]
        have h0 : (⟨2 * (half : ℝ) - 1, by rw [h_half_real]; norm_num,
            by rw [h_half_real]; norm_num⟩ : I) = 0 := by
          ext; change 2 * (1 / 2 : ℝ) - 1 = 0; ring
        rw [h0, γ.source]
      · exact trans_symm_trans_apply_of_half_lt β γ hlt_c
    rw [hα_c, hα_d] at hα_cd
    have h_eq : (2 * (c : ℝ) - 1) = (2 * (d : ℝ) - 1) := congr_arg Subtype.val (hγ hα_cd)
    exact hcd.ne (Subtype.ext (by linarith))
  · exact hcd.not_ge (hd0.trans c.2.1)

/-- Section 1, L142: $\gamma$ is a $\mathscr{U}$-reduction of
$(\beta \cdot \beta^{-}) \cdot \gamma$ for $\mathscr{U} = \{(0, 1/2)\}$ via
$\Gamma_{\mathscr{U}}(t) = \max(0, 2t - 1)$. -/
theorem isReduction_leftHalfLoopCancellation (β γ : Path x₀ x₁) :
    (leftHalfLoopCancellation β γ).IsReduction γ := by
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have h0_half : (0 : I) < half := by change (0 : ℝ) < 1 / 2; norm_num
  let Γ : I → I := fun t ↦ ⟨max 0 (2 * (t : ℝ) - 1), le_max_left _ _,
    max_le zero_le_one (by linarith [t.2.2])⟩
  rw [LoopCancellation.isReduction_iff]
  refine ⟨Γ, (LoopCancellation.isReductionWith_iff _ _ _).mpr ⟨?_, fun t ↦ ?_⟩⟩
  · rw [isCollapsingFunction_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine Continuous.subtype_mk (Continuous.max continuous_const ?_) _
      fun_prop
    · intro s t hst
      change max (0 : ℝ) (2 * (s : ℝ) - 1) ≤ max 0 (2 * (t : ℝ) - 1)
      gcongr
    · intro y
      refine ⟨⟨(1 + (y : ℝ)) / 2, by linarith [y.2.1], by linarith [y.2.2]⟩, Subtype.ext ?_⟩
      change max (0 : ℝ) (2 * ((1 + (y : ℝ)) / 2) - 1) = y
      have h_eq : 2 * ((1 + (y : ℝ)) / 2) - 1 = y := by ring
      rw [h_eq, max_eq_right y.2.1]
    · intro U hU s hs t ht
      rw [leftHalfLoopCancellation_intervals, mem_singleton_iff] at hU
      subst hU
      rw [closure_Ioo_unitInterval h0_half] at hs ht
      ext
      change max (0 : ℝ) (2 * (s : ℝ) - 1) = max 0 (2 * (t : ℝ) - 1)
      rw [max_eq_left (by linarith [show (s : ℝ) ≤ 1 / 2 from hs.2]),
        max_eq_left (by linarith [show (t : ℝ) ≤ 1 / 2 from ht.2])]
    · intro s t hst hnot
      change max (0 : ℝ) (2 * (s : ℝ) - 1) < max 0 (2 * (t : ℝ) - 1)
      have ht_gt : (1 / 2 : ℝ) < t := by
        by_contra hle
        push Not at hle
        refine hnot ⟨Ioo 0 half,
          by rw [leftHalfLoopCancellation_intervals]; exact mem_singleton _, ?_, ?_⟩ <;>
          rw [closure_Ioo_unitInterval h0_half]
        · exact ⟨s.2.1, hst.le.trans hle⟩
        · exact ⟨t.2.1, hle⟩
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ 2 * (t : ℝ) - 1)]
      exact max_lt (by linarith) (by linarith [show (s : ℝ) < t from hst])
  · by_cases ht : t ≤ half
    · have hΓ0 : Γ t = 0 := by
        ext; change max (0 : ℝ) (2 * (t : ℝ) - 1) = 0
        exact max_eq_left (by linarith [show (t : ℝ) ≤ 1 / 2 from ht])
      rw [hΓ0, γ.source,
        (leftHalfLoopCancellation β γ).collapsedPath_apply_of_mem_Icc h0_half
          (by rw [leftHalfLoopCancellation_intervals]; exact mem_singleton _) ⟨t.2.1, ht⟩,
        ((β.trans β.symm).trans γ).source]
    · push Not at ht
      have ht_notMem : t ∉ ⋃₀ (leftHalfLoopCancellation β γ).intervals := by
        rintro ⟨U, hU, htU⟩
        rw [leftHalfLoopCancellation_intervals, mem_singleton_iff] at hU
        subst hU
        exact ht.not_gt htU.2
      rw [(leftHalfLoopCancellation β γ).collapsedPath_apply_of_notMem_sUnion ht_notMem,
        trans_symm_trans_apply_of_half_lt β γ ht]
      congr 1
      ext
      change max (0 : ℝ) (2 * (t : ℝ) - 1) = 2 * (t : ℝ) - 1
      exact max_eq_right (by linarith [show (1 / 2 : ℝ) < t from ht])

/-- Section 1, L142: For $\alpha = (\beta \cdot \beta^{-}) \cdot \gamma$, the singleton
loop-cancellation $\mathscr{V} = \{(1/4, 1)\} \in \mathscr{L}(\alpha)$. -/
noncomputable def threeQuartersLoopCancellation (β γ : Path x₀ x₁) :
    LoopCancellation ((β.trans β.symm).trans γ) where
  intervals := {Ioo ⟨1 / 4, by norm_num, by norm_num⟩ (1 : I)}
  isLoopCancellation := by
    rw [isLoopCancellation_iff]
    refine ⟨pairwiseDisjoint_singleton _ _, fun U hU ↦ ?_⟩
    rw [mem_singleton_iff] at hU
    refine ⟨⟨1 / 4, by norm_num, by norm_num⟩, 1, ?_, hU, ?_⟩
    · change (1 / 4 : ℝ) < 1; norm_num
    · rw [trans_symm_trans_apply_quarter β γ, ((β.trans β.symm).trans γ).target]

@[simp]
theorem threeQuartersLoopCancellation_intervals (β γ : Path x₀ x₁) :
    (threeQuartersLoopCancellation β γ).intervals =
      {Ioo ⟨1 / 4, by norm_num, by norm_num⟩ (1 : I)} := by
  rfl

/-- Section 1, L142: When $\beta$ is injective, $\mathscr{V} = \{(1/4, 1)\}$ is maximal in
$\mathscr{L}((\beta \cdot \beta^{-}) \cdot \gamma)$. -/
theorem isMaximal_threeQuartersLoopCancellation {β : Path x₀ x₁} (hβ : Injective β)
    (γ : Path x₀ x₁) :
    (threeQuartersLoopCancellation β γ).IsMaximal := by
  let quarter : I := ⟨1 / 4, by norm_num, by norm_num⟩
  have hq_one : quarter < (1 : I) := by change (1 / 4 : ℝ) < 1; norm_num
  rw [LoopCancellation.isMaximal_iff]
  intro 𝒲 hle
  obtain ⟨V, hV, h_sub⟩ := hle (Ioo quarter (1 : I))
    (by rw [threeQuartersLoopCancellation_intervals]; exact mem_singleton _)
  have h𝒲 := (isLoopCancellation_iff ((β.trans β.symm).trans γ) 𝒲.intervals).mp
    𝒲.isLoopCancellation
  obtain ⟨a, b, hab, rfl, hα_ab⟩ := h𝒲.2 V hV
  obtain ⟨ha_q, hb1⟩ := (Ioo_subset_Ioo_iff_unitInterval hq_one).mp h_sub
  have hb : b = 1 := le_antisymm b.2.2 hb1
  subst hb
  have ha : a = quarter := by
    refine le_antisymm ha_q ?_
    by_contra hlt
    push Not at hlt
    have ha_le : (a : ℝ) ≤ 1 / 4 := ha_q
    rw [trans_symm_trans_apply_of_le_quarter β γ ha_le,
      ((β.trans β.symm).trans γ).target] at hα_ab
    have hβ_eq : β ⟨4 * (a : ℝ), by linarith [a.2.1], by linarith⟩ = β 1 :=
      hα_ab.trans β.target.symm
    have h1_eq : 4 * (a : ℝ) = 1 := congr_arg Subtype.val (hβ hβ_eq)
    have hlt_real : (a : ℝ) < 1 / 4 := hlt
    linarith
  subst ha
  ext W
  refine ⟨fun hW ↦ ?_, fun hW ↦ by
    rw [threeQuartersLoopCancellation_intervals, mem_singleton_iff] at hW; rwa [hW]⟩
  rw [threeQuartersLoopCancellation_intervals, mem_singleton_iff]
  by_contra hne
  obtain ⟨c, d, hcd, rfl, hα_cd⟩ := h𝒲.2 W hW
  rcases (disjoint_Ioo_Ioo_iff_unitInterval hq_one hcd).mp
      (h𝒲.1 hV hW (Ne.symm hne)) with h1_c | hd_q
  · exact hcd.not_ge (d.2.2.trans h1_c)
  · have hc_le : (c : ℝ) ≤ 1 / 4 := (hcd.le.trans hd_q)
    have hd_le : (d : ℝ) ≤ 1 / 4 := hd_q
    rw [trans_symm_trans_apply_of_le_quarter β γ hc_le,
      trans_symm_trans_apply_of_le_quarter β γ hd_le] at hα_cd
    have h_eq : 4 * (c : ℝ) = 4 * (d : ℝ) := congr_arg Subtype.val (hβ hα_cd)
    exact hcd.ne (Subtype.ext (by linarith))

/-- Section 1, L142: $\beta$ is a $\mathscr{V}$-reduction of
$(\beta \cdot \beta^{-}) \cdot \gamma$ for $\mathscr{V} = \{(1/4, 1)\}$ via
$\Gamma_{\mathscr{V}}(t) = \min(1, 4t)$. -/
theorem isReduction_threeQuartersLoopCancellation (β γ : Path x₀ x₁) :
    (threeQuartersLoopCancellation β γ).IsReduction β := by
  let quarter : I := ⟨1 / 4, by norm_num, by norm_num⟩
  have hq_one : quarter < (1 : I) := by change (1 / 4 : ℝ) < 1; norm_num
  let Γ : I → I := fun t ↦ ⟨min 1 (4 * (t : ℝ)),
    le_min zero_le_one (by linarith [t.2.1]), min_le_left _ _⟩
  rw [LoopCancellation.isReduction_iff]
  refine ⟨Γ, (LoopCancellation.isReductionWith_iff _ _ _).mpr ⟨?_, fun t ↦ ?_⟩⟩
  · rw [isCollapsingFunction_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine Continuous.subtype_mk (Continuous.min continuous_const ?_) _
      fun_prop
    · intro s t hst
      change min (1 : ℝ) (4 * (s : ℝ)) ≤ min 1 (4 * (t : ℝ))
      gcongr
    · intro y
      refine ⟨⟨(y : ℝ) / 4, by linarith [y.2.1], by linarith [y.2.2]⟩, Subtype.ext ?_⟩
      change min (1 : ℝ) (4 * ((y : ℝ) / 4)) = y
      have h_eq : 4 * ((y : ℝ) / 4) = y := by ring
      rw [h_eq, min_eq_right y.2.2]
    · intro U hU s hs t ht
      rw [threeQuartersLoopCancellation_intervals, mem_singleton_iff] at hU
      subst hU
      rw [closure_Ioo_unitInterval hq_one] at hs ht
      ext
      change min (1 : ℝ) (4 * (s : ℝ)) = min 1 (4 * (t : ℝ))
      rw [min_eq_left (by linarith [show (1 / 4 : ℝ) ≤ s from hs.1]),
        min_eq_left (by linarith [show (1 / 4 : ℝ) ≤ t from ht.1])]
    · intro s t hst hnot
      change min (1 : ℝ) (4 * (s : ℝ)) < min 1 (4 * (t : ℝ))
      have hs_lt : (s : ℝ) < 1 / 4 := by
        by_contra hle
        push Not at hle
        refine hnot ⟨Ioo quarter 1,
          by rw [threeQuartersLoopCancellation_intervals]; exact mem_singleton _, ?_, ?_⟩ <;>
          rw [closure_Ioo_unitInterval hq_one]
        · exact ⟨hle, s.2.2⟩
        · exact ⟨hle.trans hst.le, t.2.2⟩
      rw [min_eq_right (by linarith : 4 * (s : ℝ) ≤ 1)]
      exact lt_min (by linarith) (by linarith [show (s : ℝ) < t from hst])
  · by_cases ht : quarter ≤ t
    · have hΓ1 : Γ t = 1 := by
        ext; change min (1 : ℝ) (4 * (t : ℝ)) = 1
        exact min_eq_left (by linarith [show (1 / 4 : ℝ) ≤ t from ht])
      rw [hΓ1, β.target,
        (threeQuartersLoopCancellation β γ).collapsedPath_apply_of_mem_Icc hq_one
          (by rw [threeQuartersLoopCancellation_intervals]; exact mem_singleton _) ⟨ht, t.2.2⟩,
        trans_symm_trans_apply_quarter β γ]
    · push Not at ht
      have ht_notMem : t ∉ ⋃₀ (threeQuartersLoopCancellation β γ).intervals := by
        rintro ⟨U, hU, htU⟩
        rw [threeQuartersLoopCancellation_intervals, mem_singleton_iff] at hU
        subst hU
        exact ht.not_gt htU.1
      have ht_le : (t : ℝ) ≤ 1 / 4 := (show (t : ℝ) < 1 / 4 from ht).le
      rw [(threeQuartersLoopCancellation β γ).collapsedPath_apply_of_notMem_sUnion ht_notMem,
        trans_symm_trans_apply_of_le_quarter β γ ht_le]
      congr 1
      ext
      change min (1 : ℝ) (4 * (t : ℝ)) = 4 * (t : ℝ)
      exact min_eq_right (by linarith)

/-- Section 1, L142: Two paths $\beta, \gamma : [0, 1] \to X$ with disjoint open-interior images
$\beta((0, 1)) \cap \gamma((0, 1)) = \emptyset$ cannot be reparameterizations of each other. -/
theorem not_isReparameterization_of_disjoint_Ioo {β γ : Path x₀ x₁}
    (hdisj : Disjoint (β '' Ioo 0 1) (γ '' Ioo 0 1)) :
    ¬ IsReparameterization β γ := by
  intro hrep
  obtain ⟨φ, hφ, hβγ⟩ := (isReparameterization_iff β γ).mp hrep
  obtain ⟨hφ0, hφ1⟩ := homeomorph_unitInterval_zero_one φ hφ
  let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm_mem : m ∈ Ioo (0 : I) 1 := ⟨by change (0 : ℝ) < 1 / 2; norm_num,
    by change (1 / 2 : ℝ) < 1; norm_num⟩
  have hφm_mem : φ m ∈ Ioo (0 : I) 1 := ⟨hφ0 ▸ hφ hm_mem.1, hφ1 ▸ hφ hm_mem.2⟩
  exact Set.disjoint_left.mp hdisj
    ⟨m, hm_mem, rfl⟩ ⟨φ m, hφm_mem, (hβγ m).symm⟩

end NonUniqueReductions

/-! ### Concrete $\mathbb{R} \times \mathbb{R}$ witness for non-uniqueness of reductions -/

/-- Upper parabolic arc $t \mapsto (t, t(1 - t))$ from $(0, 0)$ to $(1, 0)$ in
$\mathbb{R} \times \mathbb{R}$. -/
def exampleUpperArc : Path ((0 : ℝ), (0 : ℝ)) (1, 0) where
  toFun t := ((t : ℝ), (t : ℝ) * (1 - (t : ℝ)))
  continuous_toFun := by fun_prop
  source' := by norm_num
  target' := by norm_num

@[simp]
theorem exampleUpperArc_apply (t : I) :
    exampleUpperArc t = ((t : ℝ), (t : ℝ) * (1 - (t : ℝ))) := by
  rfl

/-- Lower parabolic arc $t \mapsto (t, -t(1 - t))$ from $(0, 0)$ to $(1, 0)$ in
$\mathbb{R} \times \mathbb{R}$. -/
def exampleLowerArc : Path ((0 : ℝ), (0 : ℝ)) (1, 0) where
  toFun t := ((t : ℝ), -((t : ℝ) * (1 - (t : ℝ))))
  continuous_toFun := by fun_prop
  source' := by norm_num
  target' := by norm_num

@[simp]
theorem exampleLowerArc_apply (t : I) :
    exampleLowerArc t = ((t : ℝ), -((t : ℝ) * (1 - (t : ℝ)))) := by
  rfl

theorem injective_exampleUpperArc : Injective exampleUpperArc := by
  intro s t h
  exact Subtype.ext (congr_arg Prod.fst h)

theorem injective_exampleLowerArc : Injective exampleLowerArc := by
  intro s t h
  exact Subtype.ext (congr_arg Prod.fst h)

theorem disjoint_exampleUpperArc_exampleLowerArc :
    Disjoint (exampleUpperArc '' Ioo 0 1) (exampleLowerArc '' Ioo 0 1) := by
  rw [Set.disjoint_left]
  rintro p ⟨s, hs, rfl⟩ ⟨t, _, ht_eq⟩
  have hst : (s : ℝ) = t := (congr_arg Prod.fst ht_eq).symm
  have hsnd : (s : ℝ) * (1 - (s : ℝ)) = -((t : ℝ) * (1 - (t : ℝ))) :=
    (congr_arg Prod.snd ht_eq).symm
  rw [← hst] at hsnd
  have hs0 : (0 : ℝ) < s := hs.1
  have hs1 : (s : ℝ) < 1 := hs.2
  nlinarith

/-- Concrete witness in $\mathbb{R} \times \mathbb{R}$ showing that a single path admits distinct
maximal loop-cancellations whose reductions are not reparameterizations of one another. -/
theorem exists_distinct_maximal_reductions :
    ∃ (α : Path ((0 : ℝ), (0 : ℝ)) (1, 0))
      (𝒰 𝒱 : LoopCancellation α)
      (β γ : Path ((0 : ℝ), (0 : ℝ)) (1, 0)),
      𝒰 ≠ 𝒱 ∧ 𝒰.IsMaximal ∧ 𝒱.IsMaximal ∧
        𝒰.IsReduction γ ∧ 𝒱.IsReduction β ∧ ¬ IsReparameterization β γ :=
  ⟨(exampleUpperArc.trans exampleUpperArc.symm).trans exampleLowerArc,
    leftHalfLoopCancellation exampleUpperArc exampleLowerArc,
    threeQuartersLoopCancellation exampleUpperArc exampleLowerArc,
    exampleUpperArc, exampleLowerArc,
    fun h ↦ not_isReparameterization_of_disjoint_Ioo disjoint_exampleUpperArc_exampleLowerArc
      (LoopCancellation.isReparameterization_of_isReduction
        (isReduction_threeQuartersLoopCancellation exampleUpperArc exampleLowerArc)
        (h ▸ isReduction_leftHalfLoopCancellation exampleUpperArc exampleLowerArc)),
    isMaximal_leftHalfLoopCancellation exampleUpperArc injective_exampleLowerArc,
    isMaximal_threeQuartersLoopCancellation injective_exampleUpperArc exampleLowerArc,
    isReduction_leftHalfLoopCancellation exampleUpperArc exampleLowerArc,
    isReduction_threeQuartersLoopCancellation exampleUpperArc exampleLowerArc,
    not_isReparameterization_of_disjoint_Ioo disjoint_exampleUpperArc_exampleLowerArc⟩

end Papers.arxiv_2207_07242
