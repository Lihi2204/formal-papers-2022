module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majed Haddad, Piotr Wiecek, Oussama
   Habachi, Samir M. Perlaza, Shahid M. Shah, "FEAT: Fair Coordinated Iterative Water-Filling
   Algorithm", arXiv:2206.10211 (v2), https://arxiv.org/abs/2206.10211. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10211.FeatAlgorithm
public import Papers.arxiv_2206_10211.WaterfillingGame

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Disjoint-Carrier Water-Filling Game and Nash Equilibria of FEAT

Formalization of the single-user channel-gain monotonicity observation, the reduced-carrier
water-filling characterization of Nash equilibria in the disjoint-carrier water-filling game, and
the equilibrium guarantee for the carrier assignment produced by `FEAT` from `arXiv:2206.10211v2`.

## Main declarations

- `Papers.«arxiv-2206.10211».subsetUtility_waterfilling_mono_gain`,
  `Papers.«arxiv-2206.10211».subsetUtility_waterfilling_le_of_inj`,
  `Papers.«arxiv-2206.10211».subsetUtility_waterfilling_top_carriers`: monotonicity and top-$L$
  subset-selection optimality of single-user subset water-filling utility with respect to channel
  gains (Section 5 Observation (c)).
- `Papers.«arxiv-2206.10211».prop_dcwg_equilibria`: characterization of Nash equilibria of the
  disjoint-carrier water-filling game via reduced-carrier water-filling (`Proposition 1`).
- `Papers.«arxiv-2206.10211».cor_dcwg_feat_ne`: every water-filling allocation on the carrier
  sets produced by `FEAT` is a Nash equilibrium of the disjoint-carrier water-filling game
  (`Corollary 1`).
- `Papers.«arxiv-2206.10211».exists_nontrivial_feat_dcwg_ne`: non-degenerate $N = 2, K = 2$
  joint-hypothesis witness for `cor_dcwg_feat_ne` and `prop_dcwg_equilibria`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2206.10211v2`):
- Section 5 Observation (c): `subsetUtility_waterfilling_mono_gain`,
  `subsetUtility_waterfilling_le_of_inj`, `subsetUtility_waterfilling_top_carriers`.
- Proposition 1 (`arxiv.tex:366–372`): `prop_dcwg_equilibria`.
- Corollary 1 (`arxiv.tex:375–381`): `cor_dcwg_feat_ne`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2206_10211

section GainMonotonicity

variable {K : ℕ}

/-- Monotonicity of interference-free single-user water-filling utility with respect to channel
gains (`Section 5`, Observation `(c)` of `arXiv:2206.10211v2`): increasing channel gains on $S$
increases the optimal water-filling throughput on $S$. -/
theorem subsetUtility_waterfilling_mono_gain {g₁ g₂ : Fin K → ℝ} {P sigmaSq : ℝ}
    {S : Finset (Fin K)} {q₁ q₂ : Fin K → ℝ}
    (hS : S.Nonempty) (hg₁ : ∀ k ∈ S, 0 < g₁ k) (hg_le : ∀ k ∈ S, g₁ k ≤ g₂ k)
    (hP : 0 < P) (hsigma : 0 < sigmaSq)
    (hq₁ : IsSubsetWaterfilling g₁ P sigmaSq S q₁)
    (hq₂ : IsSubsetWaterfilling g₂ P sigmaSq S q₂) :
    subsetUtility g₁ sigmaSq S q₁ ≤ subsetUtility g₂ sigmaSq S q₂ := by
  have hg₂ : ∀ k ∈ S, 0 < g₂ k := fun k hk ↦ lt_of_lt_of_le (hg₁ k hk) (hg_le k hk)
  obtain ⟨hq₁_mem, _⟩ := (isSubsetWaterfilling_iff_isMaxOn hS hg₁ hP hsigma).mp hq₁
  obtain ⟨_, hq₂_max⟩ := (isSubsetWaterfilling_iff_isMaxOn hS hg₂ hP hsigma).mp hq₂
  have hmono_q₁ : subsetUtility g₁ sigmaSq S q₁ ≤ subsetUtility g₂ sigmaSq S q₁ := by
    rw [subsetUtility_def, subsetUtility_def]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hq1_nonneg : 0 ≤ q₁ k := (mem_subsetBudgetSet_iff.mp hq₁_mem).1 k
    have hmul : g₁ k * q₁ k ≤ g₂ k * q₁ k := mul_le_mul_of_nonneg_right (hg_le k hk) hq1_nonneg
    have hdiv : g₁ k * q₁ k / sigmaSq ≤ g₂ k * q₁ k / sigmaSq :=
      div_le_div_of_nonneg_right hmul hsigma.le
    have hpos : 0 < 1 + g₁ k * q₁ k / sigmaSq := by
      have : 0 ≤ g₁ k * q₁ k / sigmaSq := div_nonneg (mul_nonneg (hg₁ k hk).le hq1_nonneg) hsigma.le
      linarith
    exact Real.logb_le_logb_of_le one_lt_two hpos (by linarith)
  exact hmono_q₁.trans (hq₂_max q₁ hq₁_mem)

/-- Subset-gain comparison for interference-free single-user water-filling
(`Section 5`, Observation `(c)` of `arXiv:2206.10211v2`): if an injective map
$\phi : T \to S$ satisfies $g(k) \le g(\phi(k))$ for all $k \in T$, then the optimal water-filling
throughput on $S$ is at least that on $T$. -/
theorem subsetUtility_waterfilling_le_of_inj {g : Fin K → ℝ} {P sigmaSq : ℝ}
    {T S : Finset (Fin K)} {qT qS : Fin K → ℝ} {phi : Fin K → Fin K}
    (hT : T.Nonempty) (hS : S.Nonempty)
    (hgT : ∀ k ∈ T, 0 < g k) (hgS : ∀ k ∈ S, 0 < g k)
    (hP : 0 < P) (hsigma : 0 < sigmaSq)
    (hphi_mem : ∀ k ∈ T, phi k ∈ S)
    (hphi_inj : Set.InjOn phi T)
    (hphi_le : ∀ k ∈ T, g k ≤ g (phi k))
    (hqT : IsSubsetWaterfilling g P sigmaSq T qT)
    (hqS : IsSubsetWaterfilling g P sigmaSq S qS) :
    subsetUtility g sigmaSq T qT ≤ subsetUtility g sigmaSq S qS := by
  classical
  obtain ⟨hqT_mem, _⟩ := (isSubsetWaterfilling_iff_isMaxOn hT hgT hP hsigma).mp hqT
  obtain ⟨_, hqS_max⟩ := (isSubsetWaterfilling_iff_isMaxOn hS hgS hP hsigma).mp hqS
  have hqT_prop := mem_subsetBudgetSet_iff.mp hqT_mem
  let q' : Fin K → ℝ := fun s ↦ ∑ k ∈ T.filter (fun k ↦ phi k = s), qT k
  have hq'_at : ∀ k ∈ T, q' (phi k) = qT k := by
    intro k hk
    have hfilt : T.filter (fun k' ↦ phi k' = phi k) = {k} := by
      ext k'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hk', hEq⟩ ↦ hphi_inj hk' hk hEq, fun hEq ↦ by subst hEq; exact ⟨hk, rfl⟩⟩
    dsimp only [q']
    rw [hfilt, Finset.sum_singleton]
  have hq'_mem : q' ∈ subsetBudgetSet P S := by
    rw [mem_subsetBudgetSet_iff]
    refine ⟨fun s ↦ Finset.sum_nonneg fun k _ ↦ hqT_prop.1 k, ?_, ?_⟩
    · intro s hs_not
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_mem := (Finset.mem_filter.mp hk).1
      have hEq := (Finset.mem_filter.mp hk).2
      exact absurd (hEq ▸ hphi_mem k hk_mem) hs_not
    · dsimp only [q']
      rw [← Finset.sum_biUnion]
      · have hEq_set : (S.biUnion fun s ↦ T.filter (fun k ↦ phi k = s)) = T := by
          ext k
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun ⟨_, _, hk, _⟩ ↦ hk, fun hk ↦ ⟨phi k, hphi_mem k hk, hk, rfl⟩⟩
        rw [hEq_set]
        exact hqT_prop.2.2
      · intro s₁ _ s₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro k hk₁ hk₂
        exact hne ((Finset.mem_filter.mp hk₁).2.symm.trans (Finset.mem_filter.mp hk₂).2)
  have hutil_le : subsetUtility g sigmaSq T qT ≤ subsetUtility g sigmaSq S q' := by
    rw [subsetUtility_def, subsetUtility_def]
    have hstep1 :
        ∑ k ∈ T, Real.logb 2 (1 + g k * qT k / sigmaSq) ≤
          ∑ k ∈ T, Real.logb 2 (1 + g (phi k) * q' (phi k) / sigmaSq) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [hq'_at k hk]
      have hqk_nonneg : 0 ≤ qT k := hqT_prop.1 k
      have hmul : g k * qT k ≤ g (phi k) * qT k :=
        mul_le_mul_of_nonneg_right (hphi_le k hk) hqk_nonneg
      have hdiv : g k * qT k / sigmaSq ≤ g (phi k) * qT k / sigmaSq :=
        div_le_div_of_nonneg_right hmul hsigma.le
      have hpos : 0 < 1 + g k * qT k / sigmaSq := by
        have : 0 ≤ g k * qT k / sigmaSq :=
          div_nonneg (mul_nonneg (hgT k hk).le hqk_nonneg) hsigma.le
        linarith
      exact Real.logb_le_logb_of_le one_lt_two hpos (by linarith)
    have hstep2 :
        ∑ k ∈ T, Real.logb 2 (1 + g (phi k) * q' (phi k) / sigmaSq) ≤
          ∑ s ∈ S, Real.logb 2 (1 + g s * q' s / sigmaSq) := by
      have himg :
          ∑ k ∈ T, Real.logb 2 (1 + g (phi k) * q' (phi k) / sigmaSq) =
            ∑ s ∈ T.image phi, Real.logb 2 (1 + g s * q' s / sigmaSq) :=
        (Finset.sum_image (f := fun s ↦ Real.logb 2 (1 + g s * q' s / sigmaSq))
          (fun x hx y hy h ↦ hphi_inj hx hy h)).symm
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro s hs
        rw [Finset.mem_image] at hs
        obtain ⟨k, hk, rfl⟩ := hs
        exact hphi_mem k hk
      · intro s hs _
        have hq's_nonneg : 0 ≤ q' s := (mem_subsetBudgetSet_iff.mp hq'_mem).1 s
        have : 0 ≤ g s * q' s / sigmaSq :=
          div_nonneg (mul_nonneg (hgS s hs).le hq's_nonneg) hsigma.le
        exact Real.logb_nonneg one_lt_two (by linarith)
    exact hstep1.trans hstep2
  exact hutil_le.trans (hqS_max q' hq'_mem)

/-- Top-$L$ carrier optimality (`Section 5`, Observation `(c)` of `arXiv:2206.10211v2`): among
carrier subsets of size at most $|S|$, selecting a subset $S$ of the best channel gains
($g_k \le g_s$ for all $k \notin S, s \in S$) maximizes single-user water-filling throughput. -/
theorem subsetUtility_waterfilling_top_carriers {g : Fin K → ℝ} {P sigmaSq : ℝ}
    {T S : Finset (Fin K)} {qT qS : Fin K → ℝ}
    (hT : T.Nonempty) (hS : S.Nonempty) (hcard : T.card ≤ S.card)
    (hg : ∀ k, 0 < g k) (hP : 0 < P) (hsigma : 0 < sigmaSq)
    (htop : ∀ s ∈ S, ∀ k ∉ S, g k ≤ g s)
    (hqT : IsSubsetWaterfilling g P sigmaSq T qT)
    (hqS : IsSubsetWaterfilling g P sigmaSq S qS) :
    subsetUtility g sigmaSq T qT ≤ subsetUtility g sigmaSq S qS := by
  classical
  have hdiff_le : (T \ S).card ≤ (S \ T).card := by
    have hT_eq : (T \ S).card + (T ∩ S).card = T.card := Finset.card_sdiff_add_card_inter T S
    have hS_eq : (S \ T).card + (S ∩ T).card = S.card := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm] at hS_eq
    omega
  let eT := (T \ S).equivFin
  let eS := (S \ T).equivFin
  let f : ↥(T \ S) → ↥(S \ T) := fun x ↦ eS.symm (Fin.castLE hdiff_le (eT x))
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h1 : Fin.castLE hdiff_le (eT x) = Fin.castLE hdiff_le (eT y) := eS.symm.injective hxy
    have h2 : eT x = eT y := Fin.castLE_injective hdiff_le h1
    exact eT.injective h2
  let phi : Fin K → Fin K := fun k ↦ if hk : k ∈ T \ S then (f ⟨k, hk⟩).1 else k
  have hphi_mem : ∀ k ∈ T, phi k ∈ S := by
    intro k hk
    dsimp only [phi]
    split_ifs with hks
    · exact (Finset.mem_sdiff.mp (f ⟨k, hks⟩).2).1
    · exact by_contra fun hk_not ↦ hks (Finset.mem_sdiff.mpr ⟨hk, hk_not⟩)
  have hphi_inj : Set.InjOn phi T := by
    intro k₁ hk₁ k₂ hk₂ hEq
    by_cases h1 : k₁ ∈ T \ S
    · have hk1_val : phi k₁ = (f ⟨k₁, h1⟩).1 := by
        dsimp only [phi]; split_ifs; rfl
      by_cases h2 : k₂ ∈ T \ S
      · have hk2_val : phi k₂ = (f ⟨k₂, h2⟩).1 := by
          dsimp only [phi]; split_ifs; rfl
        rw [hk1_val, hk2_val] at hEq
        exact congrArg Subtype.val (hf_inj (Subtype.ext hEq))
      · have hk2_val : phi k₂ = k₂ := by
          dsimp only [phi]; split_ifs; rfl
        rw [hk1_val, hk2_val] at hEq
        have hmem_sdiff := Finset.mem_sdiff.mp (f ⟨k₁, h1⟩).2
        rw [hEq] at hmem_sdiff
        exact absurd hk₂ hmem_sdiff.2
    · have hk1_val : phi k₁ = k₁ := by
        dsimp only [phi]; split_ifs; rfl
      by_cases h2 : k₂ ∈ T \ S
      · have hk2_val : phi k₂ = (f ⟨k₂, h2⟩).1 := by
          dsimp only [phi]; split_ifs; rfl
        rw [hk1_val, hk2_val] at hEq
        have hmem_sdiff := Finset.mem_sdiff.mp (f ⟨k₂, h2⟩).2
        rw [← hEq] at hmem_sdiff
        exact absurd hk₁ hmem_sdiff.2
      · have hk2_val : phi k₂ = k₂ := by
          dsimp only [phi]; split_ifs; rfl
        rw [hk1_val, hk2_val] at hEq
        exact hEq
  have hphi_le : ∀ k ∈ T, g k ≤ g (phi k) := by
    intro k hk
    dsimp only [phi]
    split_ifs with hks
    · have hk_notS : k ∉ S := (Finset.mem_sdiff.mp hks).2
      have hmemS : (f ⟨k, hks⟩).1 ∈ S := (Finset.mem_sdiff.mp (f ⟨k, hks⟩).2).1
      exact htop (f ⟨k, hks⟩).1 hmemS k hk_notS
    · exact le_rfl
  exact subsetUtility_waterfilling_le_of_inj hT hS (fun k _ ↦ hg k) (fun k _ ↦ hg k)
    hP hsigma hphi_mem hphi_inj hphi_le hqT hqS

end GainMonotonicity

section DisjointCarrierGame

variable {N K : ℕ}

private noncomputable abbrev activeSupport (p : Fin N → Fin K → ℝ) (i : Fin N) : Finset (Fin K) :=
  Finset.univ.filter fun c ↦ 0 < p i c

private noncomputable abbrev unassignedCarriers (p : Fin N → Fin K → ℝ) : Finset (Fin K) :=
  Finset.univ \ Finset.univ.biUnion (activeSupport p)

private lemma mem_support_union_unassigned_iff {p : Fin N → Fin K → ℝ}
    (hp_nonneg : ∀ n k, 0 ≤ p n k)
    (hdisj : (Set.univ : Set (Fin N)).PairwiseDisjoint (activeSupport p))
    (i : Fin N) (k : Fin K) :
    k ∈ activeSupport p i ∪ unassignedCarriers p ↔ ∀ j ≠ i, p j k = 0 := by
  simp only [activeSupport, unassignedCarriers, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_biUnion, not_exists]
  constructor
  · rintro (hpos | hzero) j hji
    · by_contra hne
      have hj_pos : 0 < p j k := lt_of_le_of_ne (hp_nonneg j k) (Ne.symm hne)
      have hdisj_ij := hdisj (Set.mem_univ i) (Set.mem_univ j) hji.symm
      exact Finset.disjoint_left.mp hdisj_ij
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpos⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hj_pos⟩)
    · exact le_antisymm (not_lt.mp (hzero j)) (hp_nonneg j k)
  · intro hall
    by_cases hpos : 0 < p i k
    · exact Or.inl hpos
    · refine Or.inr fun j hj ↦ ?_
      rcases eq_or_ne j i with rfl | hji
      · exact hpos hj
      · rw [hall j hji] at hj
        exact lt_irrefl 0 hj

private lemma disjointFeasibleSet_eq_subsetBudgetSet {Pbar : Fin N → ℝ}
    {p : Fin N → Fin K → ℝ} (hp_nonneg : ∀ n k, 0 ≤ p n k)
    (hdisj : (Set.univ : Set (Fin N)).PairwiseDisjoint (activeSupport p))
    (i : Fin N) :
    disjointFeasibleSet Pbar p i =
      subsetBudgetSet (Pbar i) (activeSupport p i ∪ unassignedCarriers p) := by
  ext q
  simp only [mem_disjointFeasibleSet_iff, mem_powerBudgetSet_iff, mem_subsetBudgetSet_iff,
    mem_support_union_unassigned_iff hp_nonneg hdisj i]
  constructor
  · rintro ⟨⟨hq_nonneg, hq_sum⟩, hq_zero⟩
    have hsupp : ∀ k : Fin K, (¬∀ j ≠ i, p j k = 0) → q k = 0 := by
      intro k hk
      push Not at hk
      obtain ⟨j, hji, hne0⟩ := hk
      exact hq_zero k ⟨j, hji, lt_of_le_of_ne (hp_nonneg j k) (Ne.symm hne0)⟩
    refine ⟨hq_nonneg, hsupp, ?_⟩
    rw [Finset.sum_subset (Finset.subset_univ (activeSupport p i ∪ unassignedCarriers p))
      fun k _ hk ↦ hsupp k (by rwa [mem_support_union_unassigned_iff hp_nonneg hdisj i] at hk)]
    exact hq_sum
  · rintro ⟨hq_nonneg, hsupp, hq_sum⟩
    refine ⟨⟨hq_nonneg, ?_⟩, fun k ⟨j, hji, hj_pos⟩ ↦ ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (activeSupport p i ∪ unassignedCarriers p))
        fun k _ hk ↦ hsupp k (by rwa [mem_support_union_unassigned_iff hp_nonneg hdisj i] at hk)]
      exact hq_sum
    · apply hsupp
      push Not
      exact ⟨j, hji, hj_pos.ne'⟩

private lemma subsetUtility_eq_macUtility_update_of_mem {g : Fin N → Fin K → ℝ}
    {Pbar : Fin N → ℝ} {sigmaSq : ℝ} {p : Fin N → Fin K → ℝ}
    (hp_nonneg : ∀ n k, 0 ≤ p n k)
    (hdisj : (Set.univ : Set (Fin N)).PairwiseDisjoint (activeSupport p))
    (i : Fin N) {q : Fin K → ℝ}
    (hq : q ∈ disjointFeasibleSet Pbar p i) :
    macUtility g sigmaSq (Function.update p i q) i =
      ∑ k ∈ activeSupport p i ∪ unassignedCarriers p,
        Real.logb 2 (1 + g i k * q k / sigmaSq) := by
  have hq' := hq
  rw [disjointFeasibleSet_eq_subsetBudgetSet hp_nonneg hdisj i, mem_subsetBudgetSet_iff] at hq'
  rw [macUtility_def]
  symm
  refine Finset.sum_subset_zero_on_sdiff
    (Finset.subset_univ (activeSupport p i ∪ unassignedCarriers p)) ?_ ?_
  · intro k hk
    have hqk0 : q k = 0 := hq'.2.1 k (Finset.mem_sdiff.mp hk).2
    simp [Function.update_self, hqk0]
  · intro k hk
    have hall : ∀ j ≠ i, p j k = 0 :=
      (mem_support_union_unassigned_iff hp_nonneg hdisj i k).mp hk
    have hsum0 : ∑ m ∈ Finset.univ.erase i, g m k * Function.update p i q m k = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmi : m ≠ i := Finset.ne_of_mem_erase hm
      rw [Function.update_of_ne hmi, hall m hmi, mul_zero]
    rw [Function.update_self, hsum0, add_zero]

/-- Characterization of Nash equilibria of the disjoint-carrier water-filling game
(`Proposition 1`, `arxiv.tex:366–369` of `arXiv:2206.10211v2`): a feasible power
profile $\mathbf{p}$ with pairwise disjoint positive supports $\mathcal{L}_i$ and unassigned
carrier set $\mathcal{L}_0$ is a Nash equilibrium of the disjoint-carrier water-filling game if
and only if each user $i$ waterfills on $\mathcal{L}_i \cup \mathcal{L}_0$. -/
theorem prop_dcwg_equilibria {g : Fin N → Fin K → ℝ} {Pbar : Fin N → ℝ} {sigmaSq : ℝ}
    {p : Fin N → Fin K → ℝ}
    (hg : ∀ n k, 0 < g n k) (hP : ∀ n, 0 < Pbar n) (hsigma : 0 < sigmaSq)
    (hp_budget : ∀ n, p n ∈ powerBudgetSet Pbar n)
    (hdisj : (Set.univ : Set (Fin N)).PairwiseDisjoint
      (fun n ↦ Finset.univ.filter fun c : Fin K ↦ 0 < p n c)) :
    let L : Fin N → Finset (Fin K) := fun n ↦ Finset.univ.filter fun c ↦ 0 < p n c
    let L0 : Finset (Fin K) := Finset.univ \ Finset.univ.biUnion L
    IsDisjointCarrierNE g Pbar sigmaSq p ↔
      ∀ i : Fin N, IsSubsetWaterfilling (g i) (Pbar i) sigmaSq (L i ∪ L0) (p i) := by
  dsimp only
  change IsDisjointCarrierNE g Pbar sigmaSq p ↔
    ∀ i : Fin N,
      IsSubsetWaterfilling (g i) (Pbar i) sigmaSq
        (activeSupport p i ∪ unassignedCarriers p) (p i)
  have hp_nonneg : ∀ n k, 0 ≤ p n k := fun n k ↦ (mem_powerBudgetSet_iff.mp (hp_budget n)).1 k
  have hpi_mem : ∀ i, p i ∈ disjointFeasibleSet Pbar p i := by
    intro i
    rw [mem_disjointFeasibleSet_iff]
    refine ⟨hp_budget i, fun k ⟨j, hji, hj_pos⟩ ↦ ?_⟩
    by_contra hne
    have hi_pos : 0 < p i k := lt_of_le_of_ne (hp_nonneg i k) (Ne.symm hne)
    exact Finset.disjoint_left.mp (hdisj (Set.mem_univ i) (Set.mem_univ j) hji.symm)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hi_pos⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hj_pos⟩)
  have hnonempty : ∀ i, (activeSupport p i ∪ unassignedCarriers p).Nonempty := by
    intro i
    have hmem := hpi_mem i
    rw [disjointFeasibleSet_eq_subsetBudgetSet hp_nonneg hdisj i, mem_subsetBudgetSet_iff] at hmem
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum0 : ∑ k ∈ activeSupport p i ∪ unassignedCarriers p, p i k = 0 := by
      simp [hemp]
    linarith [hP i, hmem.2.2]
  constructor
  · intro h i
    rw [isDisjointCarrierNE_iff] at h
    rcases h with ⟨_, hne⟩
    rw [isSubsetWaterfilling_iff_isMaxOn (hnonempty i) (fun k _ ↦ hg i k) (hP i) hsigma]
    have hmem_sub : p i ∈ subsetBudgetSet (Pbar i) (activeSupport p i ∪ unassignedCarriers p) := by
      rw [← disjointFeasibleSet_eq_subsetBudgetSet hp_nonneg hdisj i]
      exact hpi_mem i
    refine ⟨hmem_sub, fun q hq ↦ ?_⟩
    have hq_feas : q ∈ disjointFeasibleSet Pbar p i := by
      rwa [disjointFeasibleSet_eq_subsetBudgetSet hp_nonneg hdisj i]
    have h1 := subsetUtility_eq_macUtility_update_of_mem
      (g := g) (sigmaSq := sigmaSq) hp_nonneg hdisj i hq_feas
    have h2 := subsetUtility_eq_macUtility_update_of_mem
      (g := g) (sigmaSq := sigmaSq) hp_nonneg hdisj i (hpi_mem i)
    rw [Function.update_eq_self] at h2
    rw [subsetUtility_def, subsetUtility_def, ← h1, ← h2]
    exact hne i q hq_feas
  · intro hwf
    rw [isDisjointCarrierNE_iff]
    refine ⟨fun i ↦ hpi_mem i, fun i q hq ↦ ?_⟩
    have hmax := ((isSubsetWaterfilling_iff_isMaxOn (hnonempty i) (fun k _ ↦ hg i k)
      (hP i) hsigma).mp (hwf i)).2
    have hq_sub : q ∈ subsetBudgetSet (Pbar i) (activeSupport p i ∪ unassignedCarriers p) := by
      rwa [← disjointFeasibleSet_eq_subsetBudgetSet hp_nonneg hdisj i]
    have h1 := subsetUtility_eq_macUtility_update_of_mem
      (g := g) (sigmaSq := sigmaSq) hp_nonneg hdisj i hq
    have h2 := subsetUtility_eq_macUtility_update_of_mem
      (g := g) (sigmaSq := sigmaSq) hp_nonneg hdisj i (hpi_mem i)
    rw [Function.update_eq_self] at h2
    rw [h1, h2, ← subsetUtility_def, ← subsetUtility_def]
    exact hmax q hq_sub

private lemma subsetWaterfilling_inv_lam_eq {g : Fin K → ℝ} {P sigmaSq lam : ℝ}
    {S : Finset (Fin K)} {q : Fin K → ℝ}
    (hS : S.Nonempty) (hg : ∀ k ∈ S, 0 < g k) (hsigma : 0 < sigmaSq)
    (hactive : ∀ k ∈ S, (S.card : ℝ) / g k - P / sigmaSq < ∑ l ∈ S, 1 / g l)
    (hq_sum : ∑ k ∈ S, q k = P)
    (hq_eq : ∀ k ∈ S,
      q k = Optimization.waterfillingAlloc (fun _ ↦ 1) (fun l ↦ g l / sigmaSq) lam k) :
    1 / lam = (P + sigmaSq * ∑ l ∈ S, 1 / g l) / (S.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hpos_val : ∀ k ∈ S, 0 < 1 / lam - sigmaSq / g k := by
    intro k hk
    by_contra hle
    push Not at hle
    obtain ⟨k₀, hk₀, hk₀_min⟩ := Finset.exists_min_image S g hS
    have hgk₀_le : sigmaSq / g k ≤ sigmaSq / g k₀ :=
      div_le_div_of_nonneg_left hsigma.le (hg k₀ hk₀) (hk₀_min k hk)
    have hql_le : ∀ l ∈ S, q l ≤ sigmaSq / g k₀ - sigmaSq / g l := by
      intro l hl
      rw [hq_eq l hl, Optimization.waterfillingAlloc_apply, one_div_div]
      have hnonneg : 0 ≤ sigmaSq / g k₀ - sigmaSq / g l :=
        sub_nonneg.mpr (div_le_div_of_nonneg_left hsigma.le (hg k₀ hk₀) (hk₀_min l hl))
      exact max_le hnonneg (by linarith)
    have hsum_le : ∑ l ∈ S, q l ≤ ∑ l ∈ S, (sigmaSq / g k₀ - sigmaSq / g l) :=
      Finset.sum_le_sum hql_le
    rw [hq_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_le
    have hsum_div : ∑ l ∈ S, sigmaSq / g l = sigmaSq * ∑ l ∈ S, 1 / g l := by
      simp only [div_eq_mul_inv, ← Finset.mul_sum, one_mul]
    rw [hsum_div] at hsum_le
    have hact := hactive k₀ hk₀
    have hmul : sigmaSq * ((S.card : ℝ) / g k₀ - P / sigmaSq) < sigmaSq * ∑ j ∈ S, 1 / g j :=
      mul_lt_mul_of_pos_left hact hsigma
    have hrew : sigmaSq * ((S.card : ℝ) / g k₀ - P / sigmaSq) =
        (S.card : ℝ) * (sigmaSq / g k₀) - P := by
      field_simp [hsigma.ne']
    linarith
  have hsum_eq : ∑ k ∈ S, q k = ∑ k ∈ S, (1 / lam - sigmaSq / g k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hq_eq k hk, Optimization.waterfillingAlloc_apply, one_div_div,
      max_eq_right (hpos_val k hk).le]
  rw [hq_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_eq
  have hsum_div : ∑ l ∈ S, sigmaSq / g l = sigmaSq * ∑ l ∈ S, 1 / g l := by
    simp only [div_eq_mul_inv, ← Finset.mul_sum, one_mul]
  rw [hsum_div] at hsum_eq
  have hcard_ne : (S.card : ℝ) ≠ 0 := hcard_pos.ne'
  rw [eq_div_iff hcard_ne]
  linarith

/-- Nash equilibrium property of `FEAT` in the disjoint-carrier water-filling game
(`Corollary 1`, `arxiv.tex:375–378` of `arXiv:2206.10211v2`): when $1 \le N \le K$,
$g_n^k > 0$, $\overline{P}_n > 0$, $\sigma^2 > 0$, and $\delta > 0$, the power profile $\mathbf{p}$
obtained by water-filling on each user's `FEAT` carrier set $\mathcal{L}_i$ satisfies
$\mathcal{L}_i = \{k \mid p_i^k > 0\}$ and is a Nash equilibrium of the disjoint-carrier
water-filling game. -/
theorem cor_dcwg_feat_ne {g : Fin N → Fin K → ℝ} {Pbar : Fin N → ℝ}
    {sigmaSq delta beta : ℝ} {p : Fin N → Fin K → ℝ}
    (hg : ∀ n k, 0 < g n k) (hP : ∀ n, 0 < Pbar n) (hsigma : 0 < sigmaSq)
    (hN : 1 ≤ N) (hNK : N ≤ K) (hdelta : 0 < delta)
    (hp : ∀ i : Fin N,
      IsSubsetWaterfilling (g i) (Pbar i) sigmaSq
        (featCarriers g Pbar sigmaSq delta beta i) (p i)) :
    (∀ i : Fin N,
      featCarriers g Pbar sigmaSq delta beta i =
        Finset.univ.filter fun c : Fin K ↦ 0 < p i c) ∧
    IsDisjointCarrierNE g Pbar sigmaSq p := by
  set L := featCarriers g Pbar sigmaSq delta beta
  obtain ⟨hqual, _⟩ := feat_iter1_carrier_quality (Pbar := Pbar) (sigmaSq := sigmaSq)
    (delta := delta) (beta := beta) hg hP hsigma hN hNK hdelta
  have hL_nonempty : ∀ i : Fin N, (L i).Nonempty := fun i ↦ by
    obtain ⟨k, hk, _⟩ := hqual i
    exact ⟨k, hk⟩
  have hsupp_eq : ∀ i : Fin N, L i = Finset.univ.filter fun c : Fin K ↦ 0 < p i c := by
    intro i
    have hpos := subsetWaterfilling_pos_of_active (hL_nonempty i) (fun k _ ↦ hg i k)
      (hP i) hsigma (fun k hk ↦ feat_carriers_active_waterfilling hg i hk) (hp i)
    have hmem := ((isSubsetWaterfilling_def (g i) (Pbar i) sigmaSq (L i) (p i)).mp (hp i)).1
    have hnonneg := (mem_subsetBudgetSet_iff.mp hmem).1
    have hzero := (mem_subsetBudgetSet_iff.mp hmem).2.1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hk ↦ hpos k hk, fun hk_pos ↦ ?_⟩
    by_contra hnot
    linarith [hzero k hnot]
  refine ⟨hsupp_eq, ?_⟩
  have hbudget : ∀ i, p i ∈ powerBudgetSet Pbar i := fun i ↦
    subsetBudgetSet_subset_powerBudgetSet
      ((isSubsetWaterfilling_def (g i) (Pbar i) sigmaSq (L i) (p i)).mp (hp i)).1
  have hdisj_supp : (Set.univ : Set (Fin N)).PairwiseDisjoint
      (fun n ↦ Finset.univ.filter fun c : Fin K ↦ 0 < p n c) := by
    have hpw := feat_carriers_pairwiseDisjoint g Pbar sigmaSq delta beta
    intro a ha b hb hab
    dsimp only [Function.onFun]
    rw [← hsupp_eq a, ← hsupp_eq b]
    exact hpw ha hb hab
  have hprop := prop_dcwg_equilibria hg hP hsigma hbudget hdisj_supp
  dsimp only at hprop
  rw [hprop]
  intro i
  set L0 := Finset.univ \ Finset.univ.biUnion fun n ↦ Finset.univ.filter fun c : Fin K ↦ 0 < p n c
  have hL0_not : ∀ k₀ ∈ L0, ∀ n, k₀ ∉ L n := by
    intro k₀ hk₀ n hn
    rw [hsupp_eq n] at hn
    simp only [L0, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
      not_exists] at hk₀
    exact hk₀ n hn
  obtain ⟨hmem_sub, lam, hlam, hq_eq⟩ :=
    (isSubsetWaterfilling_def (g i) (Pbar i) sigmaSq (L i) (p i)).mp (hp i)
  have hmem_prop := mem_subsetBudgetSet_iff.mp hmem_sub
  have hinv_lam : 1 / lam = (Pbar i + sigmaSq * ∑ l ∈ L i, 1 / g i l) / ((L i).card : ℝ) :=
    subsetWaterfilling_inv_lam_eq (hL_nonempty i) (fun k _ ↦ hg i k) hsigma
      (fun k hk ↦ feat_carriers_active_waterfilling hg i hk) hmem_prop.2.2 hq_eq
  simp only [← hsupp_eq]
  rw [isSubsetWaterfilling_def, mem_subsetBudgetSet_iff]
  refine ⟨⟨hmem_prop.1,
      fun k hk_not ↦ hmem_prop.2.1 k fun hkL ↦ hk_not (Finset.mem_union_left _ hkL), ?_⟩,
    lam, hlam, fun k hk_union ↦ ?_⟩
  · rw [← Finset.sum_subset (Finset.subset_union_left (s₁ := L i) (s₂ := L0))
      fun k _ hk_not ↦ hmem_prop.2.1 k hk_not]
    exact hmem_prop.2.2
  · rcases Finset.mem_union.mp hk_union with hkL | hk0
    · exact hq_eq k hkL
    · have hk_notL : k ∉ L i := hL0_not k hk0 i
      rw [hmem_prop.2.1 k hk_notL, Optimization.waterfillingAlloc_apply, one_div_div]
      symm
      rw [max_eq_left]
      have hinact := feat_unassigned_carriers_inactive hg (hL0_not k hk0) i
      have hcard_pos : (0 : ℝ) < (L i).card := Nat.cast_pos.mpr (hL_nonempty i).card_pos
      have hmul : sigmaSq * ∑ l ∈ L i, 1 / g i l ≤
          sigmaSq * (((L i).card : ℝ) / g i k - Pbar i / sigmaSq) :=
        mul_le_mul_of_nonneg_left hinact hsigma.le
      have hrew : sigmaSq * (((L i).card : ℝ) / g i k - Pbar i / sigmaSq) =
          ((L i).card : ℝ) * (sigmaSq / g i k) - Pbar i := by
        field_simp [hsigma.ne']
      rw [hrew] at hmul
      rw [hinv_lam, sub_nonpos, div_le_iff₀ hcard_pos]
      linarith

/-- Non-degenerate $N = 2, K = 2$ joint-hypothesis witness for `cor_dcwg_feat_ne` and
`prop_dcwg_equilibria`: on $g_n^k = 1$, $\overline{P}_n = 1$, $\sigma^2 = 1$, $\delta = 1/4$,
$\beta = 1/2$, `FEAT` assigns one disjoint carrier to each user and subset water-filling yields a
Nash equilibrium of the disjoint-carrier water-filling game. -/
theorem exists_nontrivial_feat_dcwg_ne :
    ∃ (g : Fin 2 → Fin 2 → ℝ) (Pbar : Fin 2 → ℝ) (sigmaSq delta beta : ℝ)
      (p : Fin 2 → Fin 2 → ℝ),
      Nontrivial (Fin 2) ∧
      (∀ n k, 0 < g n k) ∧
      (∀ n, 0 < Pbar n) ∧
      0 < sigmaSq ∧
      0 < delta ∧
      0 < beta ∧ beta < 1 ∧
      (∀ i : Fin 2,
        IsSubsetWaterfilling (g i) (Pbar i) sigmaSq
          (featCarriers g Pbar sigmaSq delta beta i) (p i)) ∧
      IsDisjointCarrierNE g Pbar sigmaSq p := by
  let g : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let Pbar : Fin 2 → ℝ := fun _ ↦ 1
  let sigmaSq : ℝ := 1
  let delta : ℝ := 1 / 4
  let beta : ℝ := 1 / 2
  let p : Fin 2 → Fin 2 → ℝ := fun i k ↦
    if k ∈ featCarriers g Pbar sigmaSq delta beta i then (1 : ℝ) else 0
  have hg : ∀ n k, 0 < g n k := fun _ _ ↦ zero_lt_one
  have hP : ∀ n, 0 < Pbar n := fun _ ↦ zero_lt_one
  have hsigma : 0 < sigmaSq := zero_lt_one
  have hdelta : 0 < delta := by norm_num [delta]
  have hbeta0 : 0 < beta := by norm_num [beta]
  have hbeta1 : beta < 1 := by norm_num [beta]
  have hcard : ∀ i : Fin 2, (featCarriers g Pbar sigmaSq delta beta i).card = 1 := by
    intro i
    obtain ⟨hqual, _⟩ := feat_iter1_carrier_quality
      (Pbar := Pbar) (sigmaSq := sigmaSq) (delta := delta) (beta := beta)
      hg hP hsigma (by decide) le_rfl hdelta
    have hpos0 : 1 ≤ (featCarriers g Pbar sigmaSq delta beta 0).card := by
      obtain ⟨k, hk, _⟩ := hqual 0
      exact Finset.card_pos.mpr ⟨k, hk⟩
    have hpos1 : 1 ≤ (featCarriers g Pbar sigmaSq delta beta 1).card := by
      obtain ⟨k, hk, _⟩ := hqual 1
      exact Finset.card_pos.mpr ⟨k, hk⟩
    have hdisj : Disjoint
        (featCarriers g Pbar sigmaSq delta beta 0)
        (featCarriers g Pbar sigmaSq delta beta 1) :=
      feat_carriers_pairwiseDisjoint g Pbar sigmaSq delta beta
        (Set.mem_univ (0 : Fin 2)) (Set.mem_univ (1 : Fin 2)) (by decide)
    have hunion_le :
        (featCarriers g Pbar sigmaSq delta beta 0 ∪
          featCarriers g Pbar sigmaSq delta beta 1).card ≤ 2 := by
      calc (featCarriers g Pbar sigmaSq delta beta 0 ∪
            featCarriers g Pbar sigmaSq delta beta 1).card
          ≤ Fintype.card (Fin 2) := Finset.card_le_univ _
        _ = 2 := Fintype.card_fin 2
    rw [Finset.card_union_of_disjoint hdisj] at hunion_le
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at * <;> omega
  have hwf : ∀ i : Fin 2,
      IsSubsetWaterfilling (g i) (Pbar i) sigmaSq
        (featCarriers g Pbar sigmaSq delta beta i) (p i) := by
    intro i
    obtain ⟨kᵢ, hkᵢ⟩ := Finset.card_eq_one.mp (hcard i)
    rw [isSubsetWaterfilling_def]
    refine ⟨?_, 1 / 2, by norm_num, fun k hkL ↦ ?_⟩
    · rw [mem_subsetBudgetSet_iff]
      refine ⟨fun k ↦ by dsimp [p]; split_ifs <;> norm_num,
        fun k hk_not ↦ by
          dsimp [p]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hk_not, ?_⟩
      dsimp [p, Pbar]
      rw [hkᵢ, Finset.sum_singleton]
      simp
    · rw [hkᵢ, Finset.mem_singleton] at hkL
      subst hkL
      have hmem : k ∈ featCarriers g Pbar sigmaSq delta beta i := by
        rw [hkᵢ]; exact Finset.mem_singleton_self k
      dsimp [p, g, sigmaSq]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot]
      norm_num
  refine ⟨g, Pbar, sigmaSq, delta, beta, p, inferInstance, hg, hP, hsigma, hdelta, hbeta0, hbeta1,
    hwf, (cor_dcwg_feat_ne hg hP hsigma (by decide) le_rfl hdelta hwf).2⟩

end DisjointCarrierGame

end Papers.arxiv_2206_10211
