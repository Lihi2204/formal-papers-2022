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

public import Papers.arxiv_2205_02216.Defs
import Mathlib.Topology.Order.Compact

/-!
# Sum-GDoF Attainment, Cardinality Bounds, and Extremal Gain Definitions

This module defines optimal and binary power-control sum GDoF, proves compactness and attainment
of optimal and binary power-control sum GDoF maxima, establishes single-user lower bounds and
cardinality upper bounds, and defines extremal GDoF and finite-SNR sum-rate gain quantities over
all network topologies and over strictly active topologies.

## Main declarations

* `Papers.arxiv_2205_02216.opcSumGdof`, `Papers.arxiv_2205_02216.bpcSumGdof`:
  optimal and binary power-control sum GDoF $D_{\Sigma, o}(\boldsymbol{\alpha})$ and
  $D_{\Sigma, b}(\boldsymbol{\alpha})$.
* `Papers.arxiv_2205_02216.isCompact_image_sumGdof_powerAllocSet`,
  `Papers.arxiv_2205_02216.exists_mem_powerAllocSet_sumGdof_eq_opcSumGdof`,
  `Papers.arxiv_2205_02216.exists_finset_sumGdof_binaryPowerAlloc_eq_bpcSumGdof`: compactness
  and attainment of optimal and binary power-control sum GDoF maxima.
* `Papers.arxiv_2205_02216.opcSumGdof_le_card_mul_bpcSumGdof`,
  `Papers.arxiv_2205_02216.opcSumGdof_div_bpcSumGdof_le_natCast`: cardinality upper bounds.
* `Papers.arxiv_2205_02216.extremalGdofGain`, `Papers.arxiv_2205_02216.ActiveTopologySet`,
  `Papers.arxiv_2205_02216.extremalActiveGdofGain`,
  `Papers.arxiv_2205_02216.extremalSumRateGain`: extremal GDoF gain $\mu_K$, strictly active
  topology subset $\mathcal{A}_K^+$, and extremal finite-SNR sum-rate gain $\eta_K$.

## Source correspondence

* `arXiv:2205.02216v2`, Section `sec:model`, Subsection `sec:pwrctrl`: `eq:dsumo`, `eq:dsumb`.
* `arXiv:2205.02216v2`, Section `sec:results`: `eq:muK` (including the boundedness remark for
  $\mu_K \le K$), Corollary `cor:2-4usr` (`eq:etaK`).
* `arXiv:2205.02216v2`, Section `Key Lemmas`: definition of $\mathcal{A}_K^+$ preceding Lemma
  `lemma:increase` (`eq:plusplus`).

## Formalization Notes

* In `arXiv:2205.02216v2`, `eq:etaK` writes $P \ge 0$ in the supremum defining $\eta_K$, whereas
  the unit transmit power constraint $\mathbb{E}[|X_i|^2] = P^{r_i} \le 1$ for $r_i \le 0$ in
  Section `sec:model` requires $P \ge 1$ (for $0 < P < 1$, letting $r_i \to -\infty$ sends
  $P^{r_i} \to +\infty$, as proved in `SumRateGain.lean`). Accordingly, `extremalSumRateGain`
  imposes $P \ge 1$.
-/

public section

namespace Papers.arxiv_2205_02216

/-! ### Optimal and Binary Power-Control Sum GDoF and Attainment -/

/-- Optimal power-control (OPC) sum GDoF $D_{\Sigma, o}(\boldsymbol{\alpha})$. -/
noncomputable def opcSumGdof {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  sSup (sumGdof α '' PowerAllocSet K)

theorem opcSumGdof_def {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) :
    opcSumGdof α = sSup (sumGdof α '' PowerAllocSet K) := by rfl

/-- Binary power-control (BPC) sum GDoF $D_{\Sigma, b}(\boldsymbol{\alpha})$. -/
noncomputable def bpcSumGdof {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  sSup (sumGdof α '' BinaryPowerAllocSet K)

theorem bpcSumGdof_def {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) :
    bpcSumGdof α = sSup (sumGdof α '' BinaryPowerAllocSet K) := by rfl

private noncomputable def maskedRealAlloc {K : ℕ} (S : Finset (Fin K)) (x : Fin K → ℝ) :
    Fin K → WithBot ℝ := fun k ↦ if k ∈ S then (x k : WithBot ℝ) else ⊥

private lemma continuous_finset_sum_real {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma continuous_sumGdof_maskedRealAlloc {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    (S : Finset (Fin K)) :
    Continuous (fun x : Fin K → ℝ ↦ sumGdof α (maskedRealAlloc S x)) := by
  have hlev : ∀ i k : Fin K,
      Continuous (fun x : Fin K → ℝ ↦ interfererLevel (α i k) (maskedRealAlloc S x k)) := by
    intro i k
    by_cases hk : k ∈ S
    · have h_eq : (fun x : Fin K → ℝ ↦ interfererLevel (α i k) (maskedRealAlloc S x k)) =
          fun x ↦ max 0 (α i k + x k) := by ext x; simp [maskedRealAlloc, hk]
      rw [h_eq]; exact continuous_const.max (continuous_const.add (continuous_apply k))
    · have h_eq : (fun x : Fin K → ℝ ↦ interfererLevel (α i k) (maskedRealAlloc S x k)) =
          fun _ ↦ 0 := by ext x; simp [maskedRealAlloc, hk]
      rw [h_eq]; exact continuous_const
  have hmax : ∀ i : Fin K,
      Continuous (fun x : Fin K → ℝ ↦ maxInterference α (maskedRealAlloc S x) i) := by
    intro i
    classical
    simp only [maxInterference_def]
    induction (Finset.univ.erase i) using Finset.induction with
    | empty => simpa using (continuous_const : Continuous (fun _ : Fin K → ℝ ↦ (0 : ℝ)))
    | @insert a s has ih =>
      have h_eq : (fun x : Fin K → ℝ ↦
            (insert a s).fold max 0 (fun k ↦ interfererLevel (α i k) (maskedRealAlloc S x k))) =
          fun x ↦ max (interfererLevel (α i a) (maskedRealAlloc S x a))
            (s.fold max 0 (fun k ↦ interfererLevel (α i k) (maskedRealAlloc S x k))) := by
        ext x; exact Finset.fold_insert has
      rw [h_eq]; exact (hlev i a).max ih
  have huser : ∀ i : Fin K,
      Continuous (fun x : Fin K → ℝ ↦ userGdof α (maskedRealAlloc S x) i) := by
    intro i
    by_cases hi : i ∈ S
    · have h_eq : (fun x : Fin K → ℝ ↦ userGdof α (maskedRealAlloc S x) i) =
          fun x ↦ max 0 (α i i + x i - maxInterference α (maskedRealAlloc S x) i) := by
        ext x; exact userGdof_coe α (ite_eq_left_iff.mpr (fun h ↦ absurd hi h))
      rw [h_eq]
      exact continuous_const.max (((continuous_const.add (continuous_apply i)).sub (hmax i)))
    · have h_eq : (fun x : Fin K → ℝ ↦ userGdof α (maskedRealAlloc S x) i) =
          fun _ ↦ 0 := by
        ext x; exact userGdof_bot α (ite_eq_right_iff.mpr (fun h ↦ absurd h hi))
      rw [h_eq]; exact continuous_const
  simp only [sumGdof_def]
  exact continuous_finset_sum_real _ _ (fun i _ ↦ huser i)

/-- The set of sum-GDoF values achievable across all valid power allocations is compact. -/
theorem isCompact_image_sumGdof_powerAllocSet {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) :
    IsCompact (sumGdof α '' PowerAllocSet K) := by
  classical
  let M : ℝ := 1 + ∑ i : Fin K, ∑ j : Fin K, |α i j|
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ i : Fin K, ∑ j : Fin K, |α i j| :=
      Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ abs_nonneg _))
    linarith
  have hα_lt : ∀ i j : Fin K, α i j < M := by
    intro i j
    have hij : |α i j| ≤ ∑ i' : Fin K, ∑ j' : Fin K, |α i' j'| :=
      (Finset.single_le_sum (f := fun j' : Fin K ↦ |α i j'|)
        (fun j' _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' : Fin K ↦ ∑ j' : Fin K, |α i' j'|)
          (fun i' _ ↦ Finset.sum_nonneg (fun j' _ ↦ abs_nonneg _)) (Finset.mem_univ i))
    linarith [le_abs_self (α i j)]
  let box : Set (Fin K → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (-M) 0)
  have hbox_compact : IsCompact box := isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  have himg_eq : sumGdof α '' PowerAllocSet K =
      ⋃ S : Finset (Fin K), (fun x ↦ sumGdof α (maskedRealAlloc S x)) '' box := by
    ext y; constructor
    · rintro ⟨r, hr, rfl⟩
      let clamp : Fin K → WithBot ℝ := fun k ↦
        match r k with | ⊥ => ⊥ | (x : ℝ) => if x < -M then ⊥ else (x : WithBot ℝ)
      have hlev_eq : ∀ i k : Fin K,
          interfererLevel (α i k) (clamp k) = interfererLevel (α i k) (r k) := by
        intro i k
        cases hrk : r k with
        | bot => simp [clamp, hrk]
        | coe x =>
          dsimp [clamp]; rw [hrk]
          by_cases hx : x < -M
          · simp only [hx, ↓reduceIte, interfererLevel_bot, interfererLevel_coe]
            exact (max_eq_left (by linarith [hα_lt i k])).symm
          · simp [hx]
      have hmax_eq : ∀ i : Fin K, maxInterference α clamp i = maxInterference α r i :=
        fun i ↦ maxInterference_congr (fun k _ ↦ hlev_eq i k)
      have huser_eq : ∀ i : Fin K, userGdof α clamp i = userGdof α r i := by
        intro i
        cases hri : r i with
        | bot =>
          have hclamp : clamp i = ⊥ := by simp [clamp, hri]
          rw [userGdof_bot α hclamp, userGdof_bot α hri]
        | coe x =>
          by_cases hx : x < -M
          · have hclamp : clamp i = ⊥ := by simp [clamp, hri, hx]
            rw [userGdof_bot α hclamp, userGdof_coe α hri]
            have hM0 : 0 ≤ maxInterference α r i := maxInterference_nonneg α r i
            exact (max_eq_left (by linarith [hα_lt i i])).symm
          · have hclamp : clamp i = (x : WithBot ℝ) := by simp [clamp, hri, hx]
            rw [userGdof_coe α hclamp, userGdof_coe α hri, hmax_eq i]
      have hsum_eq : sumGdof α clamp = sumGdof α r := by
        simp only [sumGdof_def]
        exact Finset.sum_congr rfl (fun i _ ↦ huser_eq i)
      let S : Finset (Fin K) := Finset.univ.filter (fun k ↦ clamp k ≠ ⊥)
      let x : Fin K → ℝ := fun k ↦ match clamp k with | ⊥ => 0 | (z : ℝ) => z
      have hx_box : x ∈ box := by
        intro k _; dsimp [x, clamp]
        cases hrk : r k with
        | bot => dsimp; exact ⟨by linarith, le_rfl⟩
        | coe z =>
          dsimp
          have hz0 : z ≤ 0 :=
            WithBot.coe_le_coe.mp (hrk ▸ isPowerAlloc_iff.mp (mem_powerAllocSet_iff.mp hr) k)
          split_ifs with hzM
          · exact ⟨by linarith, le_rfl⟩
          · exact ⟨by linarith, hz0⟩
      have hmask_eq : maskedRealAlloc S x = clamp := by
        ext k; dsimp [maskedRealAlloc, S, x]
        cases hck : clamp k with | bot => simp [hck] | coe z => simp [hck]
      rw [Set.mem_iUnion]; refine ⟨S, x, hx_box, ?_⟩; dsimp only; rw [hmask_eq, hsum_eq]
    · rw [Set.mem_iUnion]; rintro ⟨S, x, hx, rfl⟩
      refine ⟨maskedRealAlloc S x, mem_powerAllocSet_iff.mpr (isPowerAlloc_iff.mpr (fun k ↦ ?_)),
        rfl⟩
      dsimp [maskedRealAlloc]; split_ifs with hk
      · exact WithBot.coe_le_coe.mpr (hx k (Set.mem_univ k)).2
      · exact bot_le
  rw [himg_eq]
  exact isCompact_iUnion (fun S ↦ hbox_compact.image (continuous_sumGdof_maskedRealAlloc α S))

/-- The set of sum-GDoF values achievable across all valid power allocations is bounded above. -/
theorem bddAbove_image_sumGdof_powerAllocSet {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) :
    BddAbove (sumGdof α '' PowerAllocSet K) :=
  (isCompact_image_sumGdof_powerAllocSet α).bddAbove

/-- The set of sum-GDoF values achievable across binary power allocations is bounded above. -/
theorem bddAbove_image_sumGdof_binaryPowerAllocSet {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) :
    BddAbove (sumGdof α '' BinaryPowerAllocSet K) :=
  ((binaryPowerAllocSet_finite K).image (sumGdof α)).bddAbove

/-- Optimal power-control sum GDoF `opcSumGdof α` is always attained by at least one valid power
allocation in `PowerAllocSet K`. -/
theorem exists_mem_powerAllocSet_sumGdof_eq_opcSumGdof {K : ℕ}
    (α : Matrix (Fin K) (Fin K) ℝ) :
    ∃ r ∈ PowerAllocSet K, sumGdof α r = opcSumGdof α := by
  have hmem := (isCompact_image_sumGdof_powerAllocSet α).sSup_mem
    ((powerAllocSet_nonempty K).image (sumGdof α))
  rwa [← opcSumGdof_def, Set.mem_image] at hmem

/-- Every valid power allocation achieves sum GDoF at most `opcSumGdof α`. -/
theorem sumGdof_le_opcSumGdof {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    {r : Fin K → WithBot ℝ} (hr : r ∈ PowerAllocSet K) :
    sumGdof α r ≤ opcSumGdof α :=
  le_csSup (bddAbove_image_sumGdof_powerAllocSet α) ⟨r, hr, rfl⟩

theorem opcSumGdof_le_iff {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) {c : ℝ} :
    opcSumGdof α ≤ c ↔ ∀ r ∈ PowerAllocSet K, sumGdof α r ≤ c := by
  rw [opcSumGdof_def, csSup_le_iff (bddAbove_image_sumGdof_powerAllocSet α)
    ((powerAllocSet_nonempty K).image (sumGdof α))]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Every binary power allocation achieves sum GDoF at most `bpcSumGdof α`. -/
theorem sumGdof_le_bpcSumGdof {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    {r : Fin K → WithBot ℝ} (hr : r ∈ BinaryPowerAllocSet K) :
    sumGdof α r ≤ bpcSumGdof α :=
  le_csSup (bddAbove_image_sumGdof_binaryPowerAllocSet α) ⟨r, hr, rfl⟩

theorem sumGdof_binaryPowerAlloc_le_bpcSumGdof {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ)
    (S : Finset (Fin K)) : sumGdof α (binaryPowerAlloc S) ≤ bpcSumGdof α :=
  sumGdof_le_bpcSumGdof α (binaryPowerAlloc_mem_binaryPowerAllocSet S)

/-- `bpcSumGdof α` equals the finite maximum over all active subsets `S ⊆ Fin K`. -/
theorem bpcSumGdof_eq_sup'_univ {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) :
    bpcSumGdof α =
      (Finset.univ : Finset (Finset (Fin K))).sup' Finset.univ_nonempty
        (fun S ↦ sumGdof α (binaryPowerAlloc S)) := by
  have himg : sumGdof α '' BinaryPowerAllocSet K =
      (fun S ↦ sumGdof α (binaryPowerAlloc S)) ''
        ↑(Finset.univ : Finset (Finset (Fin K))) := by
    rw [binaryPowerAllocSet_eq_range, Finset.coe_univ, Set.image_univ, ← Set.range_comp]; rfl
  rw [bpcSumGdof_def, himg, ← Finset.sup'_eq_csSup_image]

/-- There exists a binary power allocation attaining `bpcSumGdof α`. -/
theorem exists_mem_binaryPowerAllocSet_sumGdof_eq_bpcSumGdof {K : ℕ}
    (α : Matrix (Fin K) (Fin K) ℝ) :
    ∃ r ∈ BinaryPowerAllocSet K, sumGdof α r = bpcSumGdof α := by
  rw [bpcSumGdof_eq_sup'_univ]
  obtain ⟨S, _, hS⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun S : Finset (Fin K) ↦ sumGdof α (binaryPowerAlloc S))
  exact ⟨binaryPowerAlloc S, binaryPowerAlloc_mem_binaryPowerAllocSet S, hS.symm⟩

/-- Binary power-control sum GDoF `bpcSumGdof α` is attained by `binaryPowerAlloc S` for some
active subset `S ⊆ Fin K`. -/
theorem exists_finset_sumGdof_binaryPowerAlloc_eq_bpcSumGdof {K : ℕ}
    (α : Matrix (Fin K) (Fin K) ℝ) :
    ∃ S : Finset (Fin K), sumGdof α (binaryPowerAlloc S) = bpcSumGdof α := by
  obtain ⟨r, hr, hreq⟩ := exists_mem_binaryPowerAllocSet_sumGdof_eq_bpcSumGdof α
  obtain ⟨S, rfl⟩ := mem_binaryPowerAllocSet_iff_exists_finset.mp hr
  exact ⟨S, hreq⟩

theorem bpcSumGdof_le_iff {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) {c : ℝ} :
    bpcSumGdof α ≤ c ↔ ∀ S : Finset (Fin K), sumGdof α (binaryPowerAlloc S) ≤ c := by
  rw [bpcSumGdof_eq_sup'_univ, Finset.sup'_le_iff]; simp

theorem opcSumGdof_nonneg {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) : 0 ≤ opcSumGdof α :=
  (sumGdof_nonneg α (binaryPowerAlloc ∅)).trans
    (sumGdof_le_opcSumGdof α (binaryPowerAlloc_mem_powerAllocSet ∅))

theorem bpcSumGdof_nonneg {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) : 0 ≤ bpcSumGdof α :=
  (sumGdof_nonneg α (binaryPowerAlloc ∅)).trans
    (sumGdof_binaryPowerAlloc_le_bpcSumGdof α ∅)

/-- Binary power-control sum GDoF never exceeds optimal power-control sum GDoF. -/
theorem bpcSumGdof_le_opcSumGdof {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) :
    bpcSumGdof α ≤ opcSumGdof α :=
  csSup_le_csSup (bddAbove_image_sumGdof_powerAllocSet α)
    ((binaryPowerAllocSet_nonempty K).image (sumGdof α))
    (Set.image_mono (binaryPowerAllocSet_subset_powerAllocSet K))

/-! ### Single-User Lower Bounds and Cardinality Upper Bounds -/

/-- Activating only user `i` at full power on a valid topology achieves sum GDoF equal to the
direct link strength `α i i`. -/
theorem sumGdof_binaryPowerAlloc_singleton {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    (hα : IsTopology α) (i : Fin K) :
    sumGdof α (binaryPowerAlloc {i}) = α i i := by
  rw [sumGdof_binaryPowerAlloc_of_isTopology hα {i}, Finset.sum_singleton]
  simp [max_eq_right (hα.nonneg i i)]

/-- On any valid topology, every direct link strength `α i i` is a lower bound on `bpcSumGdof α`. -/
theorem diag_le_bpcSumGdof {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    (hα : IsTopology α) (i : Fin K) : α i i ≤ bpcSumGdof α := by
  rw [← sumGdof_binaryPowerAlloc_singleton hα i]
  exact sumGdof_binaryPowerAlloc_le_bpcSumGdof α {i}

/-- On any valid topology, `opcSumGdof α` is bounded above by the trace $\sum_i \alpha_{ii}$. -/
theorem opcSumGdof_le_sum_diag {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    (hα : IsTopology α) : opcSumGdof α ≤ ∑ i : Fin K, α i i := by
  rw [opcSumGdof_le_iff]; intro r hr; rw [sumGdof_def]
  exact Finset.sum_le_sum (fun i _ ↦ userGdof_le_diag hα (mem_powerAllocSet_iff.mp hr) i)

/-- On any valid topology, `opcSumGdof α` is at most `K` times `bpcSumGdof α`. -/
theorem opcSumGdof_le_card_mul_bpcSumGdof {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    (hα : IsTopology α) : opcSumGdof α ≤ (K : ℝ) * bpcSumGdof α := by
  calc
    opcSumGdof α ≤ ∑ i : Fin K, α i i := opcSumGdof_le_sum_diag hα
    _ ≤ ∑ _i : Fin K, bpcSumGdof α := Finset.sum_le_sum (fun i _ ↦ diag_le_bpcSumGdof hα i)
    _ = (K : ℝ) * bpcSumGdof α := by simp

/-- On any valid topology, the GDoF gain ratio `opcSumGdof α / bpcSumGdof α` is at most `K`. -/
theorem opcSumGdof_div_bpcSumGdof_le_natCast {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    (hα : IsTopology α) : opcSumGdof α / bpcSumGdof α ≤ K := by
  rcases eq_or_lt_of_le (bpcSumGdof_nonneg α) with hb0 | hbpos
  · rw [← hb0, div_zero]; exact Nat.cast_nonneg K
  · rw [div_le_iff₀ hbpos]; exact opcSumGdof_le_card_mul_bpcSumGdof hα

/-- On a valid topology, `bpcSumGdof α` is strictly positive whenever at least one direct link is
strictly positive. -/
theorem bpcSumGdof_pos_of_exists_diag_pos {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    (hα : IsTopology α) (hpos : ∃ i : Fin K, 0 < α i i) : 0 < bpcSumGdof α := by
  obtain ⟨i, hi⟩ := hpos; exact lt_of_lt_of_le hi (diag_le_bpcSumGdof hα i)

theorem bpcSumGdof_pos_iff {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ} (hα : IsTopology α) :
    0 < bpcSumGdof α ↔ ∃ i : Fin K, 0 < α i i := by
  constructor
  · intro hpos; by_contra hall; push Not at hall
    have hsum0 : ∑ i : Fin K, α i i = 0 :=
      Finset.sum_eq_zero (fun i _ ↦ le_antisymm (hall i) (hα.nonneg i i))
    have hle : bpcSumGdof α ≤ 0 :=
      (bpcSumGdof_le_opcSumGdof α).trans ((opcSumGdof_le_sum_diag hα).trans hsum0.le)
    linarith
  · exact bpcSumGdof_pos_of_exists_diag_pos hα

/-! ### Extremal GDoF Gain, Strictly Active Topologies, and Extremal Sum-Rate Gain -/

/-- Extremal sum-GDoF gain $\mu_K = \sup_{\boldsymbol{\alpha} \in \mathcal{A}_K}
D_{\Sigma, o}(\boldsymbol{\alpha}) / D_{\Sigma, b}(\boldsymbol{\alpha})$ of optimal over binary
power control across all $K$-user network topologies. -/
noncomputable def extremalGdofGain (K : ℕ) : ℝ :=
  sSup ((fun α ↦ opcSumGdof α / bpcSumGdof α) '' TopologySet K)

theorem extremalGdofGain_def (K : ℕ) :
    extremalGdofGain K = sSup ((fun α ↦ opcSumGdof α / bpcSumGdof α) '' TopologySet K) := by rfl

/-- The subset $\mathcal{A}_K^+ \subseteq \mathcal{A}_K$ of $K$-user network topologies whose
optimal power-control sum GDoF can be achieved only by GDoF tuples with strictly positive
components for all users. -/
def ActiveTopologySet (K : ℕ) : Set (Matrix (Fin K) (Fin K) ℝ) :=
  {α ∈ TopologySet K |
    ∀ r ∈ PowerAllocSet K, opcSumGdof α = sumGdof α r → ∀ i : Fin K, 0 < userGdof α r i}

theorem activeTopologySet_def (K : ℕ) :
    ActiveTopologySet K =
      {α ∈ TopologySet K |
        ∀ r ∈ PowerAllocSet K, opcSumGdof α = sumGdof α r →
          ∀ i : Fin K, 0 < userGdof α r i} := by rfl

@[simp]
theorem mem_activeTopologySet_iff {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ} :
    α ∈ ActiveTopologySet K ↔
      IsTopology α ∧
        ∀ r ∈ PowerAllocSet K, opcSumGdof α = sumGdof α r →
          ∀ i : Fin K, 0 < userGdof α r i := by
  rw [activeTopologySet_def, Set.mem_ofPred_eq, mem_topologySet_iff]

theorem activeTopologySet_subset_topologySet (K : ℕ) :
    ActiveTopologySet K ⊆ TopologySet K := fun _ hα ↦ hα.1

/-- Extremal sum-GDoF gain restricted to strictly active topologies $\mathcal{A}_K^+$. -/
noncomputable def extremalActiveGdofGain (K : ℕ) : ℝ :=
  sSup ((fun α ↦ opcSumGdof α / bpcSumGdof α) '' ActiveTopologySet K)

theorem extremalActiveGdofGain_def (K : ℕ) :
    extremalActiveGdofGain K =
      sSup ((fun α ↦ opcSumGdof α / bpcSumGdof α) '' ActiveTopologySet K) := by rfl

private lemma sumGdof_one_binaryPowerAlloc_univ (K : ℕ) :
    sumGdof (1 : Matrix (Fin K) (Fin K) ℝ) (binaryPowerAlloc Finset.univ) = K := by
  rw [sumGdof_binaryPowerAlloc_of_isTopology (isTopology_one K) Finset.univ]
  have hterm : ∀ i : Fin K,
      max 0 ((1 : Matrix (Fin K) (Fin K) ℝ) i i -
        (Finset.univ.erase i).fold max 0
          (fun k ↦ (1 : Matrix (Fin K) (Fin K) ℝ) i k)) = 1 := by
    intro i
    have hfold : (Finset.univ.erase i).fold max 0
        (fun k ↦ (1 : Matrix (Fin K) (Fin K) ℝ) i k) = 0 := by
      apply le_antisymm
      · rw [Finset.fold_max_le]
        refine ⟨le_rfl, fun k hk ↦ ?_⟩
        have hik : i ≠ k := (Finset.mem_erase.mp hk).1.symm
        rw [Matrix.one_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hik)]
      · exact (Finset.le_fold_max _).mpr (Or.inl le_rfl)
    rw [hfold, Matrix.one_apply_eq]; norm_num
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- On the $K \times K$ identity topology `1`, optimal power-control sum GDoF equals `K`. -/
@[simp]
theorem opcSumGdof_one (K : ℕ) : opcSumGdof (1 : Matrix (Fin K) (Fin K) ℝ) = K := by
  apply le_antisymm
  · exact (opcSumGdof_le_sum_diag (isTopology_one K)).trans (by simp)
  · rw [← sumGdof_one_binaryPowerAlloc_univ K]
    exact sumGdof_le_opcSumGdof _ (binaryPowerAlloc_mem_powerAllocSet Finset.univ)

/-- On the $K \times K$ identity topology `1`, binary power-control sum GDoF equals `K`. -/
@[simp]
theorem bpcSumGdof_one (K : ℕ) : bpcSumGdof (1 : Matrix (Fin K) (Fin K) ℝ) = K := by
  apply le_antisymm
  · exact (bpcSumGdof_le_opcSumGdof _).trans (opcSumGdof_one K).le
  · rw [← sumGdof_one_binaryPowerAlloc_univ K]
    exact sumGdof_binaryPowerAlloc_le_bpcSumGdof _ Finset.univ

/-- The identity matrix belongs to `ActiveTopologySet K`. -/
theorem one_mem_activeTopologySet (K : ℕ) :
    (1 : Matrix (Fin K) (Fin K) ℝ) ∈ ActiveTopologySet K := by
  refine ⟨mem_topologySet_iff.mpr (isTopology_one K), ?_⟩
  intro r hr hsum i
  rw [opcSumGdof_one, sumGdof_def] at hsum
  have hle : ∀ j : Fin K, userGdof (1 : Matrix (Fin K) (Fin K) ℝ) r j ≤ 1 := by
    intro j; simpa using userGdof_le_diag (isTopology_one K) (mem_powerAllocSet_iff.mp hr) j
  have hsum_eq : ∑ j : Fin K, userGdof (1 : Matrix (Fin K) (Fin K) ℝ) r j =
      ∑ _j : Fin K, (1 : ℝ) := by simpa using hsum.symm
  have hall := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp hsum_eq
  rw [hall i (Finset.mem_univ i)]; exact zero_lt_one

/-- `ActiveTopologySet K` is nonempty for every `K`. -/
theorem activeTopologySet_nonempty (K : ℕ) : (ActiveTopologySet K).Nonempty :=
  ⟨1, one_mem_activeTopologySet K⟩

/-- Every topology in `ActiveTopologySet K` for `0 < K` has strictly positive `bpcSumGdof`. -/
theorem bpcSumGdof_pos_of_mem_activeTopologySet {K : ℕ} (hK : 0 < K)
    {α : Matrix (Fin K) (Fin K) ℝ} (hα : α ∈ ActiveTopologySet K) : 0 < bpcSumGdof α := by
  obtain ⟨r, hr, hreq⟩ := exists_mem_powerAllocSet_sumGdof_eq_opcSumGdof α
  let i₀ : Fin K := ⟨0, hK⟩
  have hαT : IsTopology α := mem_topologySet_iff.mp hα.1
  have hpos : 0 < userGdof α r i₀ := hα.2 r hr hreq.symm i₀
  exact bpcSumGdof_pos_of_exists_diag_pos hαT
    ⟨i₀, lt_of_lt_of_le hpos (userGdof_le_diag hαT (mem_powerAllocSet_iff.mp hr) i₀)⟩

/-- The set of GDoF gain ratios over `TopologySet K` is bounded above by `K`. -/
theorem bddAbove_image_gdofGain_topologySet (K : ℕ) :
    BddAbove ((fun α ↦ opcSumGdof α / bpcSumGdof α) '' TopologySet K) :=
  ⟨K, by
    rintro _ ⟨α, hα, rfl⟩
    exact opcSumGdof_div_bpcSumGdof_le_natCast (mem_topologySet_iff.mp hα)⟩

/-- The set of GDoF gain ratios over `ActiveTopologySet K` is bounded above by `K`. -/
theorem bddAbove_image_gdofGain_activeTopologySet (K : ℕ) :
    BddAbove ((fun α ↦ opcSumGdof α / bpcSumGdof α) '' ActiveTopologySet K) :=
  (bddAbove_image_gdofGain_topologySet K).mono
    (Set.image_mono (activeTopologySet_subset_topologySet K))

theorem gdofGain_le_extremalGdofGain {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    (hα : α ∈ TopologySet K) : opcSumGdof α / bpcSumGdof α ≤ extremalGdofGain K :=
  le_csSup (bddAbove_image_gdofGain_topologySet K) ⟨α, hα, rfl⟩

theorem gdofGain_le_extremalActiveGdofGain {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    (hα : α ∈ ActiveTopologySet K) :
    opcSumGdof α / bpcSumGdof α ≤ extremalActiveGdofGain K :=
  le_csSup (bddAbove_image_gdofGain_activeTopologySet K) ⟨α, hα, rfl⟩

theorem extremalGdofGain_le_iff {K : ℕ} {c : ℝ} :
    extremalGdofGain K ≤ c ↔ ∀ α ∈ TopologySet K, opcSumGdof α / bpcSumGdof α ≤ c := by
  rw [extremalGdofGain_def, csSup_le_iff (bddAbove_image_gdofGain_topologySet K)
    ((topologySet_nonempty K).image _)]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

theorem extremalActiveGdofGain_le_iff {K : ℕ} {c : ℝ} :
    extremalActiveGdofGain K ≤ c ↔
      ∀ α ∈ ActiveTopologySet K, opcSumGdof α / bpcSumGdof α ≤ c := by
  rw [extremalActiveGdofGain_def, csSup_le_iff (bddAbove_image_gdofGain_activeTopologySet K)
    ((activeTopologySet_nonempty K).image _)]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- `extremalActiveGdofGain K` never exceeds `extremalGdofGain K`. -/
theorem extremalActiveGdofGain_le_extremalGdofGain (K : ℕ) :
    extremalActiveGdofGain K ≤ extremalGdofGain K :=
  csSup_le_csSup (bddAbove_image_gdofGain_topologySet K)
    ((activeTopologySet_nonempty K).image _)
    (Set.image_mono (activeTopologySet_subset_topologySet K))

/-- `extremalGdofGain K` is bounded above by `K`. -/
theorem extremalGdofGain_le_natCast (K : ℕ) : extremalGdofGain K ≤ K :=
  extremalGdofGain_le_iff.mpr
    (fun _ hα ↦ opcSumGdof_div_bpcSumGdof_le_natCast (mem_topologySet_iff.mp hα))

/-- `extremalActiveGdofGain K` is bounded above by `K`. -/
theorem extremalActiveGdofGain_le_natCast (K : ℕ) : extremalActiveGdofGain K ≤ K :=
  (extremalActiveGdofGain_le_extremalGdofGain K).trans (extremalGdofGain_le_natCast K)

/-- For `0 < K`, `1 ≤ extremalActiveGdofGain K`. -/
theorem one_le_extremalActiveGdofGain {K : ℕ} (hK : 0 < K) : 1 ≤ extremalActiveGdofGain K := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have h1 := gdofGain_le_extremalActiveGdofGain (one_mem_activeTopologySet K)
  rwa [opcSumGdof_one, bpcSumGdof_one, div_self hK0] at h1

/-- For `0 < K`, `1 ≤ extremalGdofGain K`. -/
theorem one_le_extremalGdofGain {K : ℕ} (hK : 0 < K) : 1 ≤ extremalGdofGain K :=
  (one_le_extremalActiveGdofGain hK).trans (extremalActiveGdofGain_le_extremalGdofGain K)

/-- For a single-user network ($K = 1$), the extremal GDoF gain equals `1`. -/
@[simp]
theorem extremalGdofGain_one : extremalGdofGain 1 = 1 :=
  le_antisymm (by simpa using extremalGdofGain_le_natCast 1) (one_le_extremalGdofGain zero_lt_one)

/-- For a single-user network ($K = 1$), the extremal active GDoF gain equals `1`. -/
@[simp]
theorem extremalActiveGdofGain_one : extremalActiveGdofGain 1 = 1 :=
  le_antisymm (by simpa using extremalActiveGdofGain_le_natCast 1)
    (one_le_extremalActiveGdofGain zero_lt_one)

/-- For `0 < K`, taking the supremum over all `TopologySet K` yields the same extremal GDoF gain
as restricting to topologies with strictly positive `bpcSumGdof`. -/
theorem extremalGdofGain_eq_sSup_pos {K : ℕ} (hK : 0 < K) :
    extremalGdofGain K =
      sSup ((fun α ↦ opcSumGdof α / bpcSumGdof α) ''
        {α ∈ TopologySet K | 0 < bpcSumGdof α}) := by
  let f : Matrix (Fin K) (Fin K) ℝ → ℝ := fun α ↦ opcSumGdof α / bpcSumGdof α
  let Spos : Set (Matrix (Fin K) (Fin K) ℝ) := {α ∈ TopologySet K | 0 < bpcSumGdof α}
  have h1_mem : (1 : Matrix (Fin K) (Fin K) ℝ) ∈ Spos :=
    ⟨mem_topologySet_iff.mpr (isTopology_one K), by rw [bpcSumGdof_one]; exact_mod_cast hK⟩
  have h1_val : f 1 = 1 := by
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    simp [f, hK0]
  have hbdd : BddAbove (f '' Spos) :=
    (bddAbove_image_gdofGain_topologySet K).mono (Set.image_mono (fun _ h ↦ h.1))
  have h1_le : 1 ≤ sSup (f '' Spos) := by rw [← h1_val]; exact le_csSup hbdd ⟨1, h1_mem, rfl⟩
  apply le_antisymm
  · rw [extremalGdofGain_le_iff]
    intro α hα
    rcases eq_or_lt_of_le (bpcSumGdof_nonneg α) with hb0 | hbpos
    · have h0 : opcSumGdof α / bpcSumGdof α = 0 := by rw [← hb0, div_zero]
      rw [h0]; linarith
    · exact le_csSup hbdd ⟨α, ⟨hα, hbpos⟩, rfl⟩
  · exact csSup_le_csSup (bddAbove_image_gdofGain_topologySet K)
      ⟨f 1, 1, h1_mem, rfl⟩ (Set.image_mono (fun _ h ↦ h.1))

/-- Extremal finite-SNR sum-rate gain $\eta_K$ over all valid network topologies and unit-noise
SNR values $P \ge 1$. -/
noncomputable def extremalSumRateGain (K : ℕ) : ℝ :=
  sSup {q : ℝ | ∃ α ∈ TopologySet K, ∃ P : ℝ, 1 ≤ P ∧ q = opcSumRate α P / bpcSumRate α P}

theorem extremalSumRateGain_def (K : ℕ) :
    extremalSumRateGain K =
      sSup {q : ℝ | ∃ α ∈ TopologySet K, ∃ P : ℝ, 1 ≤ P ∧
        q = opcSumRate α P / bpcSumRate α P} := by rfl

/-- For `1 ≤ P`, the finite-SNR sum-rate gain ratio `opcSumRate α P / bpcSumRate α P` is bounded
above by `K`. -/
theorem opcSumRate_div_bpcSumRate_le_natCast {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) {P : ℝ}
    (hP : 1 ≤ P) : opcSumRate α P / bpcSumRate α P ≤ K := by
  rcases eq_or_lt_of_le (bpcSumRate_nonneg α (by linarith)) with hb0 | hbpos
  · rw [← hb0, div_zero]; exact Nat.cast_nonneg K
  · rw [div_le_iff₀ hbpos]; exact opcSumRate_le_card_mul_bpcSumRate α hP

theorem bddAbove_sumRateGain_set (K : ℕ) :
    BddAbove {q : ℝ | ∃ α ∈ TopologySet K, ∃ P : ℝ, 1 ≤ P ∧
      q = opcSumRate α P / bpcSumRate α P} :=
  ⟨K, by rintro _ ⟨α, _, P, hP, rfl⟩; exact opcSumRate_div_bpcSumRate_le_natCast α hP⟩

theorem sumRateGain_le_extremalSumRateGain {K : ℕ} {α : Matrix (Fin K) (Fin K) ℝ}
    (hα : α ∈ TopologySet K) {P : ℝ} (hP : 1 ≤ P) :
    opcSumRate α P / bpcSumRate α P ≤ extremalSumRateGain K :=
  le_csSup (bddAbove_sumRateGain_set K) ⟨α, hα, P, hP, rfl⟩

private lemma sumRateGain_set_nonempty (K : ℕ) :
    {q : ℝ | ∃ α ∈ TopologySet K, ∃ P : ℝ, 1 ≤ P ∧
      q = opcSumRate α P / bpcSumRate α P}.Nonempty :=
  ⟨opcSumRate (1 : Matrix (Fin K) (Fin K) ℝ) 1 / bpcSumRate (1 : Matrix (Fin K) (Fin K) ℝ) 1,
    1, mem_topologySet_iff.mpr (isTopology_one K), 1, le_rfl, rfl⟩

/-- `extremalSumRateGain K` is bounded above by `K`. -/
theorem extremalSumRateGain_le_natCast (K : ℕ) : extremalSumRateGain K ≤ K := by
  rw [extremalSumRateGain_def]
  apply csSup_le (sumRateGain_set_nonempty K)
  rintro _ ⟨α, _, P, hP, rfl⟩; exact opcSumRate_div_bpcSumRate_le_natCast α hP

theorem extremalSumRateGain_le_iff {K : ℕ} {c : ℝ} :
    extremalSumRateGain K ≤ c ↔
      ∀ α ∈ TopologySet K, ∀ P : ℝ, 1 ≤ P → opcSumRate α P / bpcSumRate α P ≤ c := by
  rw [extremalSumRateGain_def, csSup_le_iff (bddAbove_sumRateGain_set K)
    (sumRateGain_set_nonempty K)]
  exact ⟨fun h α hα P hP ↦ h _ ⟨α, hα, P, hP, rfl⟩,
    fun h _ ⟨α, hα, P, hP, hq⟩ ↦ hq ▸ h α hα P hP⟩

end Papers.arxiv_2205_02216

end
