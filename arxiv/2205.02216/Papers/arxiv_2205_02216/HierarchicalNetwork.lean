module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao-Chia Chan, Pouya Pezeshkpour, Chunhua
   Geng, Syed A. Jafar, "The Extremal GDoF Gain of Optimal versus Binary Power Control in $K$
   User Interference Networks Is $\Theta(\sqrt{K})$", arXiv:2205.02216 (v2),
   https://arxiv.org/abs/2205.02216. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02216.GdofBasic

/-!
# Hierarchical $m$-Tier Interference Network and Square-Root GDoF Gain Lower Bound

This module constructs the hierarchical $m$-tier $m^2$-user interference network topology and its
optimal power-control allocation, evaluates its sum GDoF under optimal power control ($m^2$) and
its exact binary power-control sum GDoF ($m$), pads the construction to arbitrary $K \ge m^2$
users by disconnecting the remaining $K - m^2$ users, and establishes the $\lfloor\sqrt{K}\rfloor$
lower bound on the extremal sum-GDoF gain $\mu_K$.

## Main declarations

* `Papers.arxiv_2205_02216.groupIdx`, `Papers.arxiv_2205_02216.groupFilter`,
  `Papers.arxiv_2205_02216.hierarchicalSquareTopology`:
  zero-indexed group assignment $\lfloor u / m \rfloor$, group subsets $\mathcal{G}_{g+1}$, and
  the $m$-tier $m^2$-user hierarchical channel-strength matrix
  $\boldsymbol{\alpha}^* \in \mathcal{A}_{m^2}$.
* `Papers.arxiv_2205_02216.hierarchicalPowerAlloc`,
  `Papers.arxiv_2205_02216.sumGdof_hierarchicalSquareTopology_hierarchicalPowerAlloc`,
  `Papers.arxiv_2205_02216.mul_self_le_opcSumGdof_hierarchicalSquareTopology`:
  power allocation $r_k^* = 1 - g_k = -\lfloor k / m \rfloor$ achieving unit GDoF per user and
  sum GDoF $m^2$.
* `Papers.arxiv_2205_02216.sumGdof_hierarchicalSquareTopology_binaryPowerAlloc_groupFilter`,
  `Papers.arxiv_2205_02216.bpcSumGdof_hierarchicalSquareTopology`:
  binary sum GDoF $m$ achieved by activating all $m$ users in any single group, and exact binary
  power-control sum GDoF $D_{\Sigma, b}(\boldsymbol{\alpha}^*) = m$.
* `Papers.arxiv_2205_02216.paddedHierarchicalTopology`,
  `Papers.arxiv_2205_02216.bpcSumGdof_paddedHierarchicalTopology`,
  `Papers.arxiv_2205_02216.exists_topology_gdofGain_ge_of_sq_le`,
  `Papers.arxiv_2205_02216.natCast_le_extremalGdofGain_of_sq_le`,
  `Papers.arxiv_2205_02216.natSqrt_le_extremalGdofGain`:
  zero-padded $K$-user hierarchical topology for $K \ge m^2$ and the lower bounds $\mu_K \ge m$
  and $\mu_K \ge \lfloor\sqrt{K}\rfloor$.

## Source correspondence

* `arXiv:2205.02216v2`, Section `sec:results`: Observation 4 ($\lfloor\sqrt{K}\rfloor \le \mu_K$),
  Observation 5 and Figure `fig:extremalK`.
* `arXiv:2205.02216v2`, Section `Key Lemmas`: first claim `eq:K^2lbd` of Lemma `lemma:K^2bounds`,
  group partition and power allocation `eq:KKpwr`, exact binary sum-GDoF analysis, and padding
  extension to $K \ge m^2$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_02216

/-! ### Group Index and Hierarchical $m^2$-User Network Topology -/

/-- Zero-indexed tier (group) index $\lfloor u / m \rfloor \in \{0, \dots, m - 1\}$ of user
`u : Fin (m * m)`, corresponding to group $\mathcal{G}_{\lfloor u / m \rfloor + 1}$ of size $m$. -/
def groupIdx {m : ℕ} (u : Fin (m * m)) : ℕ := u.val / m

theorem groupIdx_def {m : ℕ} : (groupIdx (m := m)) = fun u ↦ u.val / m := by rfl

@[simp]
theorem groupIdx_apply {m : ℕ} (u : Fin (m * m)) : groupIdx u = u.val / m := by rfl

/-- Every user in `Fin (m * m)` belongs to a group with index strictly less than `m`. -/
theorem groupIdx_lt {m : ℕ} (u : Fin (m * m)) : groupIdx u < m := by
  have hm : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := Nat.eq_zero_of_not_pos hm0
    have hu := u.isLt
    simp [h0] at hu
  exact Nat.div_lt_of_lt_mul u.isLt

/-- The subset $\mathcal{G}_{g + 1} \subseteq \mathrm{Fin}(m^2)$ of users with zero-indexed group
index equal to `g`. -/
def groupFilter (m g : ℕ) : Finset (Fin (m * m)) :=
  Finset.univ.filter (fun u : Fin (m * m) ↦ groupIdx u = g)

theorem groupFilter_def (m g : ℕ) :
    groupFilter m g = Finset.univ.filter (fun u : Fin (m * m) ↦ groupIdx u = g) := by rfl

@[simp]
theorem mem_groupFilter_iff {m g : ℕ} {u : Fin (m * m)} :
    u ∈ groupFilter m g ↔ groupIdx u = g := by
  rw [groupFilter_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- For `g < m`, group `groupFilter m g` ($\mathcal{G}_{g + 1}$) contains exactly `m` users. -/
theorem card_groupFilter {m g : ℕ} (hg : g < m) : (groupFilter m g).card = m := by
  have hm : 0 < m := Nat.zero_lt_of_lt hg
  let emb : Fin m ↪ Fin (m * m) :=
    ⟨fun t ↦ ⟨g * m + t.val, by
        have h1 : g + 1 ≤ m := Nat.succ_le_of_lt hg
        calc
          g * m + t.val < g * m + m := Nat.add_lt_add_left t.isLt (g * m)
          _ = (g + 1) * m := by ring
          _ ≤ m * m := Nat.mul_le_mul_right m h1⟩,
      fun t₁ t₂ h ↦ by
        rw [Fin.ext_iff] at h ⊢
        dsimp at h
        omega⟩
  have hmap : groupFilter m g = Finset.univ.map emb := by
    ext u
    simp only [mem_groupFilter_iff, Finset.mem_map, Finset.mem_univ, true_and, groupIdx_apply]
    constructor
    · intro hu
      refine ⟨⟨u.val % m, Nat.mod_lt u.val hm⟩, ?_⟩
      ext
      change g * m + u.val % m = u.val
      have hdiv := Nat.div_add_mod u.val m
      rw [hu, Nat.mul_comm] at hdiv
      exact hdiv
    · rintro ⟨t, rfl⟩
      change (g * m + t.val) / m = g
      rw [Nat.mul_comm g m, Nat.mul_add_div hm, Nat.div_eq_of_lt t.isLt, add_zero]
  rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Hierarchical $m$-tier interference network topology on `m * m` users: direct links in group
$g = \mathrm{groupIdx}(i) + 1$ have strength $g$, cross links from transmitter $j$ in group $g_j$
to receiver $i$ in group $g_i \le g_j$ have strength $g_j - 1 = \mathrm{groupIdx}(j)$, and cross
links to higher-indexed groups ($g_j < g_i$) have strength $0$. -/
def hierarchicalSquareTopology (m : ℕ) : Matrix (Fin (m * m)) (Fin (m * m)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (groupIdx i + 1 : ℝ)
    else if groupIdx i ≤ groupIdx j then (groupIdx j : ℝ)
    else 0

theorem hierarchicalSquareTopology_def (m : ℕ) :
    hierarchicalSquareTopology m =
      Matrix.of fun i j ↦
        if i = j then (groupIdx i + 1 : ℝ)
        else if groupIdx i ≤ groupIdx j then (groupIdx j : ℝ)
        else 0 := by rfl

@[simp]
theorem hierarchicalSquareTopology_apply (m : ℕ) (i j : Fin (m * m)) :
    hierarchicalSquareTopology m i j =
      if i = j then (groupIdx i + 1 : ℝ)
      else if groupIdx i ≤ groupIdx j then (groupIdx j : ℝ)
      else 0 := by rfl

theorem hierarchicalSquareTopology_diag {m : ℕ} (i : Fin (m * m)) :
    hierarchicalSquareTopology m i i = (groupIdx i + 1 : ℝ) := by simp

theorem hierarchicalSquareTopology_offDiag_of_le {m : ℕ} {i j : Fin (m * m)} (hij : i ≠ j)
    (hle : groupIdx i ≤ groupIdx j) :
    hierarchicalSquareTopology m i j = (groupIdx j : ℝ) := by
  rw [hierarchicalSquareTopology_apply]
  split_ifs with h1
  · exact absurd h1 hij
  · rfl

theorem hierarchicalSquareTopology_offDiag_of_lt {m : ℕ} {i j : Fin (m * m)}
    (hlt : groupIdx j < groupIdx i) :
    hierarchicalSquareTopology m i j = 0 := by
  have hij : i ≠ j := fun h ↦ (h ▸ hlt).false
  have hnle : ¬ groupIdx i ≤ groupIdx j := not_le.mpr hlt
  rw [hierarchicalSquareTopology_apply]
  split_ifs with h1
  · exact absurd h1 hij
  · rfl

/-- `hierarchicalSquareTopology m` is a valid nonnegative network topology. -/
theorem isTopology_hierarchicalSquareTopology (m : ℕ) :
    IsTopology (hierarchicalSquareTopology m) := by
  rw [isTopology_iff]
  intro i j
  rw [hierarchicalSquareTopology_apply]
  split_ifs
  · positivity
  · positivity
  · exact le_rfl

theorem hierarchicalSquareTopology_mem_topologySet (m : ℕ) :
    hierarchicalSquareTopology m ∈ TopologySet (m * m) :=
  mem_topologySet_iff.mpr (isTopology_hierarchicalSquareTopology m)

/-! ### Optimal Power-Control Allocation and Sum-GDoF Lower Bound on $m^2$ Users -/

/-- Power allocation $r_k^* = 1 - (\mathrm{groupIdx}(k) + 1) = -\mathrm{groupIdx}(k)$ on the
hierarchical $m^2$-user network. -/
def hierarchicalPowerAlloc (m : ℕ) : Fin (m * m) → WithBot ℝ :=
  fun k ↦ WithBot.some (-(groupIdx k : ℝ))

theorem hierarchicalPowerAlloc_def (m : ℕ) :
    hierarchicalPowerAlloc m = fun k ↦ WithBot.some (-(groupIdx k : ℝ)) := by rfl

@[simp]
theorem hierarchicalPowerAlloc_apply (m : ℕ) (k : Fin (m * m)) :
    hierarchicalPowerAlloc m k = WithBot.some (-(groupIdx k : ℝ)) := by rfl

/-- `hierarchicalPowerAlloc m` is a valid power allocation in `PowerAllocSet (m * m)`. -/
theorem isPowerAlloc_hierarchicalPowerAlloc (m : ℕ) :
    IsPowerAlloc (hierarchicalPowerAlloc m) := by
  rw [isPowerAlloc_iff]
  intro k
  rw [hierarchicalPowerAlloc_apply, ← WithBot.coe_zero]
  exact WithBot.coe_le_coe.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (groupIdx k)])

theorem hierarchicalPowerAlloc_mem_powerAllocSet (m : ℕ) :
    hierarchicalPowerAlloc m ∈ PowerAllocSet (m * m) :=
  mem_powerAllocSet_iff.mpr (isPowerAlloc_hierarchicalPowerAlloc m)

/-- Under `hierarchicalPowerAlloc m`, every receiver experiences zero maximum interference GDoF
level (`maxInterference = 0`). -/
theorem maxInterference_hierarchicalSquareTopology_hierarchicalPowerAlloc (m : ℕ)
    (k : Fin (m * m)) :
    maxInterference (hierarchicalSquareTopology m) (hierarchicalPowerAlloc m) k = 0 := by
  apply le_antisymm _ (maxInterference_nonneg _ _ _)
  rw [maxInterference_le_iff]
  refine ⟨le_rfl, fun j hjk ↦ ?_⟩
  rw [hierarchicalPowerAlloc_apply, interfererLevel_coe]
  rcases le_or_gt (groupIdx k) (groupIdx j) with hle | hlt
  · rw [hierarchicalSquareTopology_offDiag_of_le hjk.symm hle]
    simp
  · rw [hierarchicalSquareTopology_offDiag_of_lt hlt]
    exact max_le le_rfl (by linarith [Nat.cast_nonneg (α := ℝ) (groupIdx j)])

/-- Under `hierarchicalPowerAlloc m`, every user in `hierarchicalSquareTopology m` achieves exact
GDoF `1`. -/
theorem userGdof_hierarchicalSquareTopology_hierarchicalPowerAlloc (m : ℕ)
    (k : Fin (m * m)) :
    userGdof (hierarchicalSquareTopology m) (hierarchicalPowerAlloc m) k = 1 := by
  rw [userGdof_coe (hierarchicalSquareTopology m) (hierarchicalPowerAlloc_apply m k),
    maxInterference_hierarchicalSquareTopology_hierarchicalPowerAlloc,
    hierarchicalSquareTopology_diag]
  have hsub : (groupIdx k + 1 : ℝ) + -(groupIdx k : ℝ) - 0 = 1 := by ring
  rw [hsub]
  norm_num

/-- Under `hierarchicalPowerAlloc m`, the sum GDoF on `hierarchicalSquareTopology m` equals
`m * m`. -/
theorem sumGdof_hierarchicalSquareTopology_hierarchicalPowerAlloc (m : ℕ) :
    sumGdof (hierarchicalSquareTopology m) (hierarchicalPowerAlloc m) = (m * m : ℝ) := by
  rw [sumGdof_def]
  simp [userGdof_hierarchicalSquareTopology_hierarchicalPowerAlloc]

/-- Optimal power-control sum GDoF on `hierarchicalSquareTopology m` is at least `m * m`. -/
theorem mul_self_le_opcSumGdof_hierarchicalSquareTopology (m : ℕ) :
    (m * m : ℝ) ≤ opcSumGdof (hierarchicalSquareTopology m) := by
  rw [← sumGdof_hierarchicalSquareTopology_hierarchicalPowerAlloc m]
  exact sumGdof_le_opcSumGdof (hierarchicalSquareTopology m)
    (hierarchicalPowerAlloc_mem_powerAllocSet m)

/-! ### Exact Binary Power-Control Sum GDoF on $m^2$ Users -/

/-- For any active subset `S` on `hierarchicalSquareTopology m`, the binary power-control sum GDoF
is at most `m`. -/
theorem sumGdof_hierarchicalSquareTopology_binaryPowerAlloc_le (m : ℕ)
    (S : Finset (Fin (m * m))) :
    sumGdof (hierarchicalSquareTopology m) (binaryPowerAlloc S) ≤ (m : ℝ) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [sumGdof_binaryPowerAlloc_of_isTopology (isTopology_hierarchicalSquareTopology m) ∅]
    simp [Nat.cast_nonneg m]
  · let gMax : ℕ := S.sup' hS groupIdx
    have hgMax_lt : gMax < m := by
      rw [Finset.sup'_lt_iff]
      intro u _
      exact groupIdx_lt u
    obtain ⟨jMax, hjMaxS, hjMax_eq⟩ := Finset.exists_mem_eq_sup' hS groupIdx
    have hjMax_val : groupIdx jMax = gMax := hjMax_eq.symm
    let Stop : Finset (Fin (m * m)) := S.filter (fun i ↦ groupIdx i = gMax)
    have hjMax_top : jMax ∈ Stop := Finset.mem_filter.mpr ⟨hjMaxS, hjMax_val⟩
    have hcard_Stop : Stop.card ≤ m := by
      calc
        Stop.card ≤ (groupFilter m gMax).card := by
          rw [groupFilter_def]
          exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
        _ = m := card_groupFilter hgMax_lt
    have hzero_lower : ∀ i ∈ S, i ∉ Stop →
        userGdof (hierarchicalSquareTopology m) (binaryPowerAlloc S) i = 0 := by
      intro i hiS hiNotTop
      have hle_max : groupIdx i ≤ gMax := Finset.le_sup' groupIdx hiS
      have hne_max : groupIdx i ≠ gMax := fun h ↦ hiNotTop (Finset.mem_filter.mpr ⟨hiS, h⟩)
      have hlt_max : groupIdx i < gMax := lt_of_le_of_ne hle_max hne_max
      have hij : i ≠ jMax := fun h ↦ by rw [h, hjMax_val] at hlt_max; exact lt_irrefl _ hlt_max
      have hα_ij : hierarchicalSquareTopology m i jMax = (gMax : ℝ) := by
        rw [hierarchicalSquareTopology_offDiag_of_le hij (hjMax_val ▸ hle_max), hjMax_val]
      have hlev : (gMax : ℝ) ≤
          maxInterference (hierarchicalSquareTopology m) (binaryPowerAlloc S) i := by
        have h1 := interfererLevel_le_maxInterference (hierarchicalSquareTopology m)
          (binaryPowerAlloc S) hij.symm
        rw [interfererLevel_binaryPowerAlloc,
          ite_eq_left_iff.mpr (fun h ↦ absurd hjMaxS h), hα_ij,
          max_eq_right (Nat.cast_nonneg gMax)] at h1
        exact h1
      have hdiag_le : hierarchicalSquareTopology m i i ≤ (gMax : ℝ) := by
        rw [hierarchicalSquareTopology_diag]
        have h1 : groupIdx i + 1 ≤ gMax := Nat.succ_le_of_lt hlt_max
        exact_mod_cast h1
      rw [userGdof_binaryPowerAlloc, ite_eq_left_iff.mpr (fun h ↦ absurd hiS h)]
      exact max_eq_left (by linarith)
    have hsum_eq : sumGdof (hierarchicalSquareTopology m) (binaryPowerAlloc S) =
        ∑ i ∈ Stop, userGdof (hierarchicalSquareTopology m) (binaryPowerAlloc S) i := by
      rw [sumGdof_def, ← Finset.sum_subset (Finset.subset_univ S)]
      · exact (Finset.sum_subset (Finset.filter_subset _ S)
          (fun i hiS hiNot ↦ hzero_lower i hiS hiNot)).symm
      · intro i _ hiS
        rw [userGdof_binaryPowerAlloc, ite_eq_right_iff.mpr (fun h ↦ absurd h hiS)]
    rw [hsum_eq]
    by_cases hcard1 : Stop.card ≤ 1
    · have hStop_eq : Stop = {jMax} := by
        have hpos : 0 < Stop.card := Finset.card_pos.mpr ⟨jMax, hjMax_top⟩
        have heq1 : Stop.card = 1 := by omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp heq1
        have hjx : jMax = x := Finset.mem_singleton.mp (hx ▸ hjMax_top)
        rw [hx, hjx]
      rw [hStop_eq, Finset.sum_singleton]
      calc
        userGdof (hierarchicalSquareTopology m) (binaryPowerAlloc S) jMax
          ≤ hierarchicalSquareTopology m jMax jMax :=
            userGdof_le_diag (isTopology_hierarchicalSquareTopology m)
              (mem_powerAllocSet_iff.mp (binaryPowerAlloc_mem_powerAllocSet S)) jMax
        _ = (gMax + 1 : ℝ) := by rw [hierarchicalSquareTopology_diag, hjMax_val]
        _ ≤ (m : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgMax_lt)
    · have hcard2 : 1 < Stop.card := not_le.mp hcard1
      have huser_le_one : ∀ i ∈ Stop,
          userGdof (hierarchicalSquareTopology m) (binaryPowerAlloc S) i ≤ 1 := by
        intro i hiTop
        obtain ⟨hiS, hi_grp⟩ := Finset.mem_filter.mp hiTop
        obtain ⟨j, hjTop, hji⟩ := Finset.exists_mem_ne hcard2 i
        obtain ⟨hjS, hj_grp⟩ := Finset.mem_filter.mp hjTop
        have hα_ij : hierarchicalSquareTopology m i j = (gMax : ℝ) := by
          rw [hierarchicalSquareTopology_offDiag_of_le hji.symm (by omega), hj_grp]
        have hlev : (gMax : ℝ) ≤
            maxInterference (hierarchicalSquareTopology m) (binaryPowerAlloc S) i := by
          have h1 := interfererLevel_le_maxInterference (hierarchicalSquareTopology m)
            (binaryPowerAlloc S) hji
          rw [interfererLevel_binaryPowerAlloc,
            ite_eq_left_iff.mpr (fun h ↦ absurd hjS h), hα_ij,
            max_eq_right (Nat.cast_nonneg gMax)] at h1
          exact h1
        rw [userGdof_binaryPowerAlloc, ite_eq_left_iff.mpr (fun h ↦ absurd hiS h),
          hierarchicalSquareTopology_diag, hi_grp]
        exact max_le zero_le_one (by linarith)
      calc
        ∑ i ∈ Stop, userGdof (hierarchicalSquareTopology m) (binaryPowerAlloc S) i
          ≤ ∑ _i ∈ Stop, (1 : ℝ) := Finset.sum_le_sum huser_le_one
        _ = (Stop.card : ℝ) := by simp
        _ ≤ (m : ℝ) := by exact_mod_cast hcard_Stop

private lemma groupIdx_last {m : ℕ} (hm : 0 < m) :
    groupIdx (⟨m * m - 1, Nat.sub_lt (Nat.mul_pos hm hm) zero_lt_one⟩ : Fin (m * m)) =
      m - 1 := by
  rw [groupIdx_apply]
  change (m * m - 1) / m = m - 1
  have hdecomp : m * m - 1 = (m - 1) * m + (m - 1) := by
    cases m with
    | zero => omega
    | succ n =>
      simp only [Nat.add_sub_cancel]
      ring_nf
      omega
  rw [hdecomp, Nat.mul_comm (m - 1) m, Nat.mul_add_div hm,
    Nat.div_eq_of_lt (Nat.sub_lt hm zero_lt_one), add_zero]

/-- Activating all `m` users in a single group `groupFilter m g` (`g < m`) under binary power
control achieves sum GDoF `m` when `1 < m`, or `g + 1 = 1 = m` when `m = 1` (hence `m` for every
`g < m`). -/
theorem sumGdof_hierarchicalSquareTopology_binaryPowerAlloc_groupFilter {m g : ℕ} (hg : g < m) :
    sumGdof (hierarchicalSquareTopology m) (binaryPowerAlloc (groupFilter m g)) = (m : ℝ) := by
  have hm : 0 < m := Nat.zero_lt_of_lt hg
  have hcard : (groupFilter m g).card = m := card_groupFilter hg
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with hm1 | hm2
  · have hm_eq : m = 1 := hm1.symm
    subst hm_eq
    have hg0 : g = 0 := Nat.lt_one_iff.mp hg
    subst hg0
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
    rw [hu, sumGdof_binaryPowerAlloc_singleton (isTopology_hierarchicalSquareTopology 1) u,
      hierarchicalSquareTopology_diag]
    have hgu : groupIdx u = 0 := Nat.lt_one_iff.mp (groupIdx_lt u)
    rw [hgu]
    norm_num
  · rw [sumGdof_binaryPowerAlloc_of_isTopology (isTopology_hierarchicalSquareTopology m)]
    have hterm : ∀ i ∈ groupFilter m g,
        max 0 (hierarchicalSquareTopology m i i -
          ((groupFilter m g).erase i).fold max 0
            (fun k ↦ hierarchicalSquareTopology m i k)) = 1 := by
      intro i hi
      have hi_grp : groupIdx i = g := mem_groupFilter_iff.mp hi
      have hcard_gt1 : 1 < (groupFilter m g).card := by rw [hcard]; exact hm2
      obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne hcard_gt1 i
      have hj_grp : groupIdx j = g := mem_groupFilter_iff.mp hj
      have hfold : ((groupFilter m g).erase i).fold max 0
          (fun k ↦ hierarchicalSquareTopology m i k) = (g : ℝ) := by
        apply le_antisymm
        · rw [Finset.fold_max_le]
          refine ⟨Nat.cast_nonneg g, fun k hk ↦ ?_⟩
          obtain ⟨hki, hk_mem⟩ := Finset.mem_erase.mp hk
          have hk_grp : groupIdx k = g := mem_groupFilter_iff.mp hk_mem
          rw [hierarchicalSquareTopology_offDiag_of_le hki.symm (by omega), hk_grp]
        · refine (Finset.le_fold_max _).mpr (Or.inr ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩, ?_⟩)
          rw [hierarchicalSquareTopology_offDiag_of_le hji.symm (by omega), hj_grp]
      rw [hfold, hierarchicalSquareTopology_diag, hi_grp]
      have hsub : (g + 1 : ℝ) - (g : ℝ) = 1 := by ring
      rw [hsub]
      norm_num
    rw [Finset.sum_congr rfl hterm]
    simp [hcard]

/-- Exact binary power-control sum GDoF on `hierarchicalSquareTopology m`: for every `m : ℕ`,
`bpcSumGdof (hierarchicalSquareTopology m) = m`. -/
@[simp]
theorem bpcSumGdof_hierarchicalSquareTopology (m : ℕ) :
    bpcSumGdof (hierarchicalSquareTopology m) = (m : ℝ) := by
  apply le_antisymm
  · rw [bpcSumGdof_le_iff]
    exact sumGdof_hierarchicalSquareTopology_binaryPowerAlloc_le m
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using bpcSumGdof_nonneg (hierarchicalSquareTopology 0)
    · let uLast : Fin (m * m) := ⟨m * m - 1, Nat.sub_lt (Nat.mul_pos hm hm) zero_lt_one⟩
      have hdiag : hierarchicalSquareTopology m uLast uLast = (m : ℝ) := by
        rw [hierarchicalSquareTopology_diag, groupIdx_last hm]
        have hm1 : (m - 1 : ℕ) + 1 = m := Nat.sub_add_cancel hm
        exact_mod_cast hm1
      rw [← hdiag]
      exact diag_le_bpcSumGdof (isTopology_hierarchicalSquareTopology m) uLast

/-- For `0 < m`, the sum-GDoF gain ratio of `hierarchicalSquareTopology m` is at least `m`. -/
theorem natCast_le_gdofGain_hierarchicalSquareTopology {m : ℕ} (hm : 0 < m) :
    (m : ℝ) ≤
      opcSumGdof (hierarchicalSquareTopology m) / bpcSumGdof (hierarchicalSquareTopology m) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [bpcSumGdof_hierarchicalSquareTopology, le_div_iff₀ hmR]
  exact mul_self_le_opcSumGdof_hierarchicalSquareTopology m

/-! ### Zero-Padded Hierarchical Network on $K \ge m^2$ Users and Lemma 5 Lower Bound -/

/-- Zero-padded hierarchical $K$-user network topology: copies `hierarchicalSquareTopology m` onto
users with index `< m * m` (requiring `m * m ≤ K` for full embedding) and sets all links incident
to users with index `≥ m * m` to `0`. -/
def paddedHierarchicalTopology (m K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.val < m * m then
      if hj : j.val < m * m then
        hierarchicalSquareTopology m ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else 0
    else 0

theorem paddedHierarchicalTopology_def (m K : ℕ) :
    paddedHierarchicalTopology m K =
      Matrix.of fun i j ↦
        if hi : i.val < m * m then
          if hj : j.val < m * m then
            hierarchicalSquareTopology m ⟨i.val, hi⟩ ⟨j.val, hj⟩
          else 0
        else 0 := by rfl

@[simp]
theorem paddedHierarchicalTopology_apply (m K : ℕ) (i j : Fin K) :
    paddedHierarchicalTopology m K i j =
      if hi : i.val < m * m then
        if hj : j.val < m * m then
          hierarchicalSquareTopology m ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else 0
      else 0 := by rfl

/-- `paddedHierarchicalTopology m K` is a valid nonnegative $K$-user network topology. -/
theorem isTopology_paddedHierarchicalTopology (m K : ℕ) :
    IsTopology (paddedHierarchicalTopology m K) := by
  rw [isTopology_iff]
  intro i j
  rw [paddedHierarchicalTopology_apply]
  split_ifs with hi hj
  · exact (isTopology_hierarchicalSquareTopology m).nonneg ⟨i.val, hi⟩ ⟨j.val, hj⟩
  · exact le_rfl
  · exact le_rfl

theorem paddedHierarchicalTopology_mem_topologySet (m K : ℕ) :
    paddedHierarchicalTopology m K ∈ TopologySet K :=
  mem_topologySet_iff.mpr (isTopology_paddedHierarchicalTopology m K)

private def embedFinSq {m K : ℕ} (hK : m * m ≤ K) : Fin (m * m) ↪ Fin K :=
  ⟨fun u ↦ ⟨u.val, lt_of_lt_of_le u.isLt hK⟩,
    fun u₁ u₂ h ↦ by
      rw [Fin.ext_iff] at h ⊢
      exact h⟩

@[simp]
private lemma embedFinSq_val {m K : ℕ} (hK : m * m ≤ K) (u : Fin (m * m)) :
    (embedFinSq hK u).val = u.val := rfl

private lemma paddedHierarchicalTopology_embedFinSq {m K : ℕ} (hK : m * m ≤ K)
    (u v : Fin (m * m)) :
    paddedHierarchicalTopology m K (embedFinSq hK u) (embedFinSq hK v) =
      hierarchicalSquareTopology m u v := by
  rw [paddedHierarchicalTopology_apply]
  split_ifs with hu hv
  · rfl
  · exact absurd (embedFinSq_val hK v ▸ v.isLt) hv
  · exact absurd (embedFinSq_val hK u ▸ u.isLt) hu

/-- Power allocation on `Fin K` extending `hierarchicalPowerAlloc m` on the first `m * m` users
and switching off (`⊥`) the remaining users. -/
def paddedHierarchicalPowerAlloc (m K : ℕ) : Fin K → WithBot ℝ :=
  fun k ↦
    if hk : k.val < m * m then hierarchicalPowerAlloc m ⟨k.val, hk⟩ else ⊥

theorem paddedHierarchicalPowerAlloc_def (m K : ℕ) :
    paddedHierarchicalPowerAlloc m K =
      fun k ↦ if hk : k.val < m * m then hierarchicalPowerAlloc m ⟨k.val, hk⟩ else ⊥ := by rfl

@[simp]
theorem paddedHierarchicalPowerAlloc_apply (m K : ℕ) (k : Fin K) :
    paddedHierarchicalPowerAlloc m K k =
      if hk : k.val < m * m then hierarchicalPowerAlloc m ⟨k.val, hk⟩ else ⊥ := by rfl

private lemma paddedHierarchicalPowerAlloc_embedFinSq {m K : ℕ} (hK : m * m ≤ K)
    (u : Fin (m * m)) :
    paddedHierarchicalPowerAlloc m K (embedFinSq hK u) = hierarchicalPowerAlloc m u := by
  rw [paddedHierarchicalPowerAlloc_apply]
  split_ifs with hu
  · rfl
  · exact absurd (embedFinSq_val hK u ▸ u.isLt) hu

theorem paddedHierarchicalPowerAlloc_mem_powerAllocSet (m K : ℕ) :
    paddedHierarchicalPowerAlloc m K ∈ PowerAllocSet K := by
  rw [mem_powerAllocSet_iff, isPowerAlloc_iff]
  intro k
  rw [paddedHierarchicalPowerAlloc_apply]
  split_ifs with hk
  · exact isPowerAlloc_iff.mp (isPowerAlloc_hierarchicalPowerAlloc m) ⟨k.val, hk⟩
  · exact bot_le

private lemma maxInterference_paddedHierarchicalTopology_eq {m K : ℕ} (hK : m * m ≤ K)
    (u : Fin (m * m)) :
    maxInterference (paddedHierarchicalTopology m K) (paddedHierarchicalPowerAlloc m K)
      (embedFinSq hK u) =
    maxInterference (hierarchicalSquareTopology m) (hierarchicalPowerAlloc m) u := by
  apply le_antisymm
  · rw [maxInterference_le_iff]
    refine ⟨maxInterference_nonneg _ _ _, fun k hk ↦ ?_⟩
    rw [paddedHierarchicalPowerAlloc_apply]
    split_ifs with hklt
    · have hku : (⟨k.val, hklt⟩ : Fin (m * m)) ≠ u := by
        intro heq
        apply hk
        ext
        rw [embedFinSq_val, ← heq]
      have hα : paddedHierarchicalTopology m K (embedFinSq hK u) k =
          hierarchicalSquareTopology m u ⟨k.val, hklt⟩ := by
        rw [paddedHierarchicalTopology_apply]
        split_ifs with hu
        · rfl
        · exact absurd (embedFinSq_val hK u ▸ u.isLt) hu
      rw [hα]
      exact interfererLevel_le_maxInterference (hierarchicalSquareTopology m)
        (hierarchicalPowerAlloc m) hku
    · rw [interfererLevel_bot]
      exact maxInterference_nonneg _ _ _
  · rw [maxInterference_le_iff]
    refine ⟨maxInterference_nonneg _ _ _, fun v hvu ↦ ?_⟩
    have hv_ne : embedFinSq hK v ≠ embedFinSq hK u := fun h ↦ hvu ((embedFinSq hK).injective h)
    have hlev := interfererLevel_le_maxInterference (paddedHierarchicalTopology m K)
      (paddedHierarchicalPowerAlloc m K) hv_ne
    rwa [paddedHierarchicalTopology_embedFinSq hK u v,
      paddedHierarchicalPowerAlloc_embedFinSq hK v] at hlev

/-- Under `paddedHierarchicalPowerAlloc m K` with `m * m ≤ K`, the sum GDoF on
`paddedHierarchicalTopology m K` equals `m * m`. -/
theorem sumGdof_paddedHierarchicalTopology_paddedHierarchicalPowerAlloc {m K : ℕ}
    (hK : m * m ≤ K) :
    sumGdof (paddedHierarchicalTopology m K) (paddedHierarchicalPowerAlloc m K) =
      (m * m : ℝ) := by
  rw [sumGdof_def]
  have hsub : ∑ i : Fin K,
      userGdof (paddedHierarchicalTopology m K) (paddedHierarchicalPowerAlloc m K) i =
      ∑ i ∈ Finset.univ.map (embedFinSq hK),
        userGdof (paddedHierarchicalTopology m K) (paddedHierarchicalPowerAlloc m K) i := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro i _ hiNot
    have hnlt : ¬ i.val < m * m := by
      intro hlt
      apply hiNot
      rw [Finset.mem_map]
      exact ⟨⟨i.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
    exact userGdof_bot _ (by simp [hnlt])
  rw [hsub, Finset.sum_map]
  have hcongr : ∀ u : Fin (m * m),
      userGdof (paddedHierarchicalTopology m K) (paddedHierarchicalPowerAlloc m K)
        (embedFinSq hK u) =
      userGdof (hierarchicalSquareTopology m) (hierarchicalPowerAlloc m) u := by
    intro u
    have hr1 : paddedHierarchicalPowerAlloc m K (embedFinSq hK u) =
        WithBot.some (-(groupIdx u : ℝ)) := by
      rw [paddedHierarchicalPowerAlloc_embedFinSq hK u, hierarchicalPowerAlloc_apply]
    rw [userGdof_coe _ hr1, userGdof_coe _ (hierarchicalPowerAlloc_apply m u),
      maxInterference_paddedHierarchicalTopology_eq hK u,
      paddedHierarchicalTopology_embedFinSq hK u u]
  simp only [hcongr, ← sumGdof_def, sumGdof_hierarchicalSquareTopology_hierarchicalPowerAlloc]

/-- For `m * m ≤ K`, optimal power-control sum GDoF on `paddedHierarchicalTopology m K` is at
least `m * m`. -/
theorem mul_self_le_opcSumGdof_paddedHierarchicalTopology {m K : ℕ} (hK : m * m ≤ K) :
    (m * m : ℝ) ≤ opcSumGdof (paddedHierarchicalTopology m K) := by
  rw [← sumGdof_paddedHierarchicalTopology_paddedHierarchicalPowerAlloc hK]
  exact sumGdof_le_opcSumGdof (paddedHierarchicalTopology m K)
    (paddedHierarchicalPowerAlloc_mem_powerAllocSet m K)

/-- Exact binary power-control sum GDoF on `paddedHierarchicalTopology m K`: whenever
`m * m ≤ K`, `bpcSumGdof (paddedHierarchicalTopology m K) = m`. -/
theorem bpcSumGdof_paddedHierarchicalTopology {m K : ℕ} (hK : m * m ≤ K) :
    bpcSumGdof (paddedHierarchicalTopology m K) = (m : ℝ) := by
  apply le_antisymm
  · rw [bpcSumGdof_le_iff]
    intro S
    let S₀ : Finset (Fin (m * m)) := Finset.univ.filter (fun u ↦ embedFinSq hK u ∈ S)
    have hle : sumGdof (paddedHierarchicalTopology m K) (binaryPowerAlloc S) ≤
        sumGdof (hierarchicalSquareTopology m) (binaryPowerAlloc S₀) := by
      rw [sumGdof_def, sumGdof_def]
      have hsub : ∑ i : Fin K,
          userGdof (paddedHierarchicalTopology m K) (binaryPowerAlloc S) i =
          ∑ i ∈ Finset.univ.map (embedFinSq hK),
            userGdof (paddedHierarchicalTopology m K) (binaryPowerAlloc S) i := by
        refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
        intro i _ hiNot
        have hnlt : ¬ i.val < m * m := by
          intro hlt
          apply hiNot
          rw [Finset.mem_map]
          exact ⟨⟨i.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
        rw [userGdof_binaryPowerAlloc]
        split_ifs with hiS
        · have hdiag0 : paddedHierarchicalTopology m K i i = 0 := by simp [hnlt]
          have hM0 : 0 ≤ maxInterference (paddedHierarchicalTopology m K)
              (binaryPowerAlloc S) i := maxInterference_nonneg _ _ _
          rw [hdiag0]
          exact max_eq_left (by linarith)
        · rfl
      rw [hsub, Finset.sum_map]
      refine Finset.sum_le_sum (fun u _ ↦ ?_)
      by_cases huS : embedFinSq hK u ∈ S
      · have huS₀ : u ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huS⟩
        rw [userGdof_binaryPowerAlloc, ite_eq_left_iff.mpr (fun h ↦ absurd huS h),
          userGdof_binaryPowerAlloc, ite_eq_left_iff.mpr (fun h ↦ absurd huS₀ h),
          paddedHierarchicalTopology_embedFinSq hK u u]
        have hM : maxInterference (hierarchicalSquareTopology m) (binaryPowerAlloc S₀) u ≤
            maxInterference (paddedHierarchicalTopology m K) (binaryPowerAlloc S)
              (embedFinSq hK u) := by
          rw [maxInterference_le_iff]
          refine ⟨maxInterference_nonneg _ _ _, fun v hvu ↦ ?_⟩
          have hv_ne : embedFinSq hK v ≠ embedFinSq hK u :=
            fun h ↦ hvu ((embedFinSq hK).injective h)
          have hlev := interfererLevel_le_maxInterference (paddedHierarchicalTopology m K)
            (binaryPowerAlloc S) hv_ne
          rw [paddedHierarchicalTopology_embedFinSq hK u v] at hlev
          by_cases hvS : embedFinSq hK v ∈ S
          · have hvS₀ : v ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvS⟩
            rw [interfererLevel_binaryPowerAlloc, ite_eq_left_iff.mpr (fun h ↦ absurd hvS₀ h)]
            rwa [interfererLevel_binaryPowerAlloc,
              ite_eq_left_iff.mpr (fun h ↦ absurd hvS h)] at hlev
          · have hvS₀ : v ∉ S₀ := by simp [S₀, hvS]
            rw [interfererLevel_binaryPowerAlloc, ite_eq_right_iff.mpr (fun h ↦ absurd h hvS₀)]
            exact maxInterference_nonneg _ _ _
        exact max_le (le_max_left 0 _) (le_max_of_le_right (by linarith))
      · have huS₀ : u ∉ S₀ := by simp [S₀, huS]
        rw [userGdof_binaryPowerAlloc, ite_eq_right_iff.mpr (fun h ↦ absurd h huS),
          userGdof_binaryPowerAlloc, ite_eq_right_iff.mpr (fun h ↦ absurd h huS₀)]
    exact hle.trans (sumGdof_hierarchicalSquareTopology_binaryPowerAlloc_le m S₀)
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using bpcSumGdof_nonneg (paddedHierarchicalTopology 0 K)
    · let uLast : Fin (m * m) := ⟨m * m - 1, Nat.sub_lt (Nat.mul_pos hm hm) zero_lt_one⟩
      have hdiag : paddedHierarchicalTopology m K (embedFinSq hK uLast)
          (embedFinSq hK uLast) = (m : ℝ) := by
        rw [paddedHierarchicalTopology_embedFinSq hK uLast uLast,
          hierarchicalSquareTopology_diag, groupIdx_last hm]
        have hm1 : (m - 1 : ℕ) + 1 = m := Nat.sub_add_cancel hm
        exact_mod_cast hm1
      rw [← hdiag]
      exact diag_le_bpcSumGdof (isTopology_paddedHierarchicalTopology m K)
        (embedFinSq hK uLast)

/-- For `0 < m` and `m * m ≤ K`, the sum-GDoF gain ratio of `paddedHierarchicalTopology m K` is at
least `m`. -/
theorem natCast_le_gdofGain_paddedHierarchicalTopology {m K : ℕ} (hm : 0 < m) (hK : m * m ≤ K) :
    (m : ℝ) ≤
      opcSumGdof (paddedHierarchicalTopology m K) /
        bpcSumGdof (paddedHierarchicalTopology m K) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [bpcSumGdof_paddedHierarchicalTopology hK, le_div_iff₀ hmR]
  exact mul_self_le_opcSumGdof_paddedHierarchicalTopology hK

/-- Lower-bound half of the square-user bound: whenever `0 < m` and `m * m ≤ K`, there exists a
valid $K$-user network topology achieving sum-GDoF gain ratio at least `m`. -/
theorem exists_topology_gdofGain_ge_of_sq_le {m K : ℕ} (hm : 0 < m) (hK : m * m ≤ K) :
    ∃ αStar ∈ TopologySet K, (m : ℝ) ≤ opcSumGdof αStar / bpcSumGdof αStar :=
  ⟨paddedHierarchicalTopology m K, paddedHierarchicalTopology_mem_topologySet m K,
    natCast_le_gdofGain_paddedHierarchicalTopology hm hK⟩

/-- Whenever `0 < m` and `m * m ≤ K`, the extremal $K$-user sum-GDoF gain satisfies
`(m : ℝ) ≤ extremalGdofGain K`. -/
theorem natCast_le_extremalGdofGain_of_sq_le {m K : ℕ} (hm : 0 < m) (hK : m * m ≤ K) :
    (m : ℝ) ≤ extremalGdofGain K := by
  obtain ⟨αStar, hαStar, hgain⟩ := exists_topology_gdofGain_ge_of_sq_le hm hK
  exact hgain.trans (gdofGain_le_extremalGdofGain hαStar)

/-- For every `K : ℕ`, the integer square root `Nat.sqrt K` ($\lfloor\sqrt{K}\rfloor$) is a lower
bound on the extremal sum-GDoF gain `extremalGdofGain K`. -/
theorem natSqrt_le_extremalGdofGain (K : ℕ) : (Nat.sqrt K : ℝ) ≤ extremalGdofGain K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [Nat.sqrt_zero, Nat.cast_zero]
    rw [extremalGdofGain_def]
    exact Real.sSup_nonneg (by
      rintro _ ⟨α, _, rfl⟩
      exact div_nonneg (opcSumGdof_nonneg α) (bpcSumGdof_nonneg α))
  · have hsqrt_pos : 0 < Nat.sqrt K := Nat.sqrt_pos.mpr hK
    exact natCast_le_extremalGdofGain_of_sq_le hsqrt_pos (Nat.sqrt_le K)

end Papers.arxiv_2205_02216

end
