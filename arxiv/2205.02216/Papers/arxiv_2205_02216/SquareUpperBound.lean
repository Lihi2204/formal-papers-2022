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
import Papers.arxiv_2205_02216.HierarchicalNetwork
import Papers.arxiv_2205_02216.KeyLemmas

/-!
# Active Sum-GDoF Gain Upper Bound at Perfect Squares and Combined Square Bounds

This module establishes the $(3m - 1)/2$ upper bound on the extremal sum-GDoF gain restricted to
strictly active $m^2$-user interference network topologies $\mathcal{A}_{m^2}^+$, and combines it
with the hierarchical-network lower bound to state the complete two-part square-user GDoF gain
lemma.

For $m \ge 2$ and any $\boldsymbol{\alpha} \in \mathcal{A}_{m^2}^+$, user relabeling produces an
antitone optimal power-control vector $\tilde{r}_1 \ge \dots \ge \tilde{r}_{m^2}$ with
$\tilde{r}_k \le 0$. Summing three families of active-subset binary power-control bounds — the
$m^2 - m + 1$ sliding windows of length $m$, the $m - 1$ prefix blocks of lengths $1, \dots,
m - 1$, and the weighted singleton suffix bounds — yields uniform multiplicity $m$ on every user's
optimal GDoF component and nonpositive coefficients on all $\tilde{r}_k$, proving
$m D_{\Sigma, o}(\boldsymbol{\alpha}) \le m \left(\frac{3}{2} m - \frac{1}{2}\right)
D_{\Sigma, b}(\boldsymbol{\alpha})$.

## Main declarations

* `Papers.arxiv_2205_02216.bpcSumGdof_ge_contiguous_bound`:
  contiguous-window binary power-control sum-GDoF lower bound for ordered active optimal power
  allocations.
* `Papers.arxiv_2205_02216.mul_opcSumGdof_le_bpcSumGdof_of_mem_activeTopologySet_sq`,
  `Papers.arxiv_2205_02216.opcSumGdof_le_bpcSumGdof_of_mem_activeTopologySet_sq`,
  `Papers.arxiv_2205_02216.gdofGain_le_of_mem_activeTopologySet_sq`:
  pointwise linear and ratio bounds on $\mathcal{A}_{m^2}^+$.
* `Papers.arxiv_2205_02216.extremalActiveGdofGain_sq_le`,
  `Papers.arxiv_2205_02216.extremalActiveGdofGain_le_of_eq_sq`:
  extremal active sum-GDoF gain upper bound $\sup_{\boldsymbol{\alpha} \in \mathcal{A}_K^+}
  D_{\Sigma, o}(\boldsymbol{\alpha}) / D_{\Sigma, b}(\boldsymbol{\alpha}) \le \frac{3}{2} m -
  \frac{1}{2}$ for $K = m^2$.
* `Papers.arxiv_2205_02216.natCast_le_extremalGdofGain_sq`,
  `Papers.arxiv_2205_02216.lemma_sq_bounds`:
  square-user extremal GDoF gain lower bound $m \le \mu_{m^2}$ and the combined two-part
  square-user bound.

## Source correspondence

* `arXiv:2205.02216v2`, Section `Key Lemmas`: Lemma `lemma:K^2bounds` (`eq:K^2lbd`, `eq:K^2ubd`),
  and the three-family partition proof (`eq:assumedelta`, `eq:B1`, `eq:B1sum`, `eq:B21`, `eq:B22`,
  `eq:B2sum-1`, `eq:B2sum-2`, `eq:B3`, `eq:B3sum`, `eq:BBsum-1`, `eq:BBsum-2`, retaining the exact
  residual $-\sum_{j=1}^{m-1} (m - j)\tilde{r}_j - \tilde{r}_{m^2} \ge 0$ for all $m \ge 2$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_02216

/-! ### 1. Contiguous-Block Binary Power-Control Lower Bound -/

/-- Contiguous-block binary power-control sum-GDoF lower bound: for `2 ≤ L` and `i + L ≤ K` on an
active topology `α ∈ ActiveTopologySet K` with an `Antitone` optimal power-control allocation `r`,
`bpcSumGdof α` is at least the block GDoF sum minus the first `L - 2` power exponents plus
`(L - 2)` times the last power exponent in the block. -/
theorem bpcSumGdof_ge_contiguous_bound {K i L : ℕ} (hL : 2 ≤ L) (hiL : i + L ≤ K)
    {α : Matrix (Fin K) (Fin K) ℝ} (hα : α ∈ ActiveTopologySet K) {r : Fin K → ℝ}
    (hr : (fun k ↦ (r k : WithBot ℝ)) ∈ PowerAllocSet K)
    (hopc : opcSumGdof α = sumGdof α (fun k ↦ (r k : WithBot ℝ))) (hanti : Antitone r) :
    (∑ t : Fin L,
        userGdof α (fun k ↦ (r k : WithBot ℝ)) ⟨i + t.val, by omega⟩) -
      (∑ t : Fin (L - 2), r ⟨i + t.val, by omega⟩) +
      ((L : ℝ) - 2) * r ⟨i + L - 1, by omega⟩ ≤ bpcSumGdof α := by
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, L = M + 2 := ⟨L - 2, by omega⟩
  let r_wb : Fin K → WithBot ℝ := fun k ↦ (r k : WithBot ℝ)
  let β : Fin (M + 2) → Fin K := fun t ↦ ⟨i + t.val, by omega⟩
  have hβ : Function.Injective β := fun t₁ t₂ h ↦ by
    rw [Fin.ext_iff] at h ⊢
    dsimp [β] at h
    omega
  have hanti_β : Antitone (r ∘ β) := fun t₁ t₂ ht ↦
    hanti (Fin.le_def.mpr (Nat.add_le_add_left (Fin.le_def.mp ht) i))
  have hsub := bpcSumGdof_ge_subset_bound_succ_succ hα hr hopc hβ hanti_β
  rw [Fin.sum_univ_castSucc] at hsub
  have hd_eq : (∑ t : Fin (M + 2), userGdof α r_wb ⟨i + t.val, by omega⟩) =
      (∑ j : Fin M, userGdof α r_wb (β j.castSucc.castSucc)) +
        userGdof α r_wb (β (Fin.last M).castSucc) +
        userGdof α r_wb (β (Fin.last (M + 1))) := by
    change (∑ t : Fin (M + 2), userGdof α r_wb (β t)) = _
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hr_sum_eq : (∑ j : Fin M, r ⟨i + j.val, by omega⟩) =
      ∑ j : Fin M, r (β j.castSucc.castSucc) :=
    Finset.sum_congr rfl fun j _ ↦ by congr 1
  have hr_last_eq : r ⟨i + (M + 2) - 1, by omega⟩ = r (β (Fin.last (M + 1))) := by congr 1
  have hmain_sum :
      (∑ j : Fin M,
          (userGdof α r_wb (β j.castSucc.castSucc) +
            r (β (Fin.last (M + 1))) - r (β j.castSucc.castSucc))) =
        (∑ j : Fin M, userGdof α r_wb (β j.castSucc.castSucc)) +
          (M : ℝ) * r (β (Fin.last (M + 1))) -
          ∑ j : Fin M, r (β j.castSucc.castSucc) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hcast : ((M + 2 : ℕ) : ℝ) - 2 = (M : ℝ) := by push_cast; ring
  change (∑ t : Fin (M + 2), userGdof α r_wb ⟨i + t.val, by omega⟩) -
      (∑ j : Fin M, r ⟨i + j.val, by omega⟩) +
      (((M + 2 : ℕ) : ℝ) - 2) * r ⟨i + (M + 2) - 1, by omega⟩ ≤ bpcSumGdof α
  rw [hd_eq, hr_sum_eq, hr_last_eq, hcast]
  linarith

/-! ### 2. Combinatorial Fiber-Counting Identities on $m^2$ Indices -/

private lemma mul_apply_eq_sum_range_ite {N idx : ℕ} (h : idx < N) (c : ℝ) (f : ℕ → ℝ) :
    c * f idx = ∑ k ∈ Finset.range N, (if k = idx then c else 0) * f k := by
  have hmem : idx ∈ Finset.range N := Finset.mem_range.mpr h
  rw [Finset.sum_eq_single idx]
  · simp
  · intro k _ hk; simp [hk]
  · intro hnot; exact absurd hmem hnot

private lemma sum_range_add_eq_sum_range_ite {N a L : ℕ} (h : a + L ≤ N) (f : ℕ → ℝ) :
    (∑ t ∈ Finset.range L, f (a + t)) =
      ∑ k ∈ Finset.range N, (if a ≤ k ∧ k < a + L then (1 : ℝ) else 0) * f k := by
  have hfilt : (Finset.range N).filter (fun k ↦ a ≤ k ∧ k < a + L) = Finset.Ico a (a + L) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  calc
    (∑ t ∈ Finset.range L, f (a + t))
      = ∑ t ∈ Finset.range (a + L - a), f (a + t) := by rw [Nat.add_sub_cancel_left]
    _ = ∑ k ∈ Finset.Ico a (a + L), f k := (Finset.sum_Ico_eq_sum_range f a (a + L)).symm
    _ = ∑ k ∈ (Finset.range N).filter (fun k ↦ a ≤ k ∧ k < a + L), f k := by rw [hfilt]
    _ = ∑ k ∈ Finset.range N, (if a ≤ k ∧ k < a + L then (1 : ℝ) else 0) * f k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring

private lemma sum_Ico_ite_one (A B : ℕ) (p : ℕ → Prop) [DecidablePred p]
    {L U : ℕ} (hp : ∀ x, A ≤ x → x < B → (p x ↔ L ≤ x ∧ x < U)) :
    (∑ x ∈ Finset.Ico A B, if p x then (1 : ℝ) else 0) = ((min B U - max A L : ℕ) : ℝ) := by
  have hfilt : (Finset.Ico A B).filter p = Finset.Ico (max A L) (min B U) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨fun ⟨⟨hAx, hxB⟩, hpx⟩ ↦ ?_, fun hx ↦ ?_⟩
    · have ⟨hLx, hxU⟩ := (hp x hAx hxB).mp hpx
      omega
    · have hAx : A ≤ x := by omega
      have hxB : x < B := by omega
      exact ⟨⟨hAx, hxB⟩, (hp x hAx hxB).mpr ⟨by omega, by omega⟩⟩
  rw [← Finset.sum_filter, hfilt]
  simp [Nat.card_Ico]

private lemma sum_Ico_suffix_hit {m k : ℕ} (hm : 2 ≤ m) (hk : k < m * m) (c : ℝ) :
    (∑ s ∈ Finset.Ico 1 m, if k = m * m - m + s then c * (s : ℝ) else 0) =
      c * ((k - (m * m - m) : ℕ) : ℝ) := by
  have hm_sq : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm
  by_cases hgt : m * m - m < k
  · let s₀ : ℕ := k - (m * m - m)
    have hs₀_mem : s₀ ∈ Finset.Ico 1 m := by
      simp only [Finset.mem_Ico, s₀]
      omega
    rw [Finset.sum_eq_single s₀]
    · have heq : k = m * m - m + s₀ := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]
    · intro s hs hne
      have hne' : k ≠ m * m - m + s := by
        simp only [Finset.mem_Ico] at hs
        omega
      simp [hne']
    · intro hnot
      exact absurd hs₀_mem hnot
  · have hzero : k - (m * m - m) = 0 := by omega
    rw [hzero, Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    simp only [Finset.mem_Ico] at hs
    have hne : k ≠ m * m - m + s := by omega
    simp [hne]

private lemma sum_range_window_end_hit {m k : ℕ} (hm : 2 ≤ m) (hk : k < m * m) :
    (∑ i ∈ Finset.range (m * m - m + 1), if k = i + m - 1 then ((m : ℝ) - 2) else 0) =
      if m - 1 ≤ k then ((m : ℝ) - 2) else 0 := by
  have hm_sq : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm
  by_cases hge : m - 1 ≤ k
  · let i₀ : ℕ := k - (m - 1)
    have hi₀_mem : i₀ ∈ Finset.range (m * m - m + 1) := by
      simp only [Finset.mem_range, i₀]
      omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hge h, Finset.sum_eq_single i₀]
    · have heq : k = i₀ + m - 1 := by omega
      simp [heq]
    · intro i hi hne
      have hne' : k ≠ i + m - 1 := by
        simp only [Finset.mem_range] at hi
        omega
      simp [hne']
    · intro hnot
      exact absurd hi₀_mem hnot
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : k ≠ i + m - 1 := by omega
    simp [hne]

private lemma sum_Ico_prefix_end_hit {m k : ℕ} :
    (∑ len ∈ Finset.Ico 2 m, if k = len - 1 then ((len : ℝ) - 2) else 0) =
      if 1 ≤ k ∧ k < m - 1 then ((k : ℝ) - 1) else 0 := by
  by_cases hk : 1 ≤ k ∧ k < m - 1
  · let len₀ : ℕ := k + 1
    have hmem : len₀ ∈ Finset.Ico 2 m := by
      simp only [Finset.mem_Ico, len₀]
      omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, Finset.sum_eq_single len₀]
    · have heq : k = len₀ - 1 := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]
      dsimp [len₀]
      push_cast
      ring
    · intro len hlen hne
      have hne' : k ≠ len - 1 := by
        simp only [Finset.mem_Ico] at hlen
        omega
      simp [hne']
    · intro hnot
      exact absurd hmem hnot
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    refine Finset.sum_eq_zero fun len hlen ↦ ?_
    simp only [Finset.mem_Ico] at hlen
    have hne : k ≠ len - 1 := by omega
    simp [hne]

private lemma d_partition_sum_eq {m : ℕ} (hm : 2 ≤ m) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range (m * m - m + 1), ∑ t ∈ Finset.range m, f (i + t)) +
      (f 0 + ∑ len ∈ Finset.Ico 2 m, ∑ t ∈ Finset.range len, f t) +
      (∑ s ∈ Finset.Ico 1 m, (s : ℝ) * f (m * m - m + s)) =
      (m : ℝ) * ∑ k ∈ Finset.range (m * m), f k := by
  have hm_sq : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm
  have h1 : (∑ i ∈ Finset.range (m * m - m + 1), ∑ t ∈ Finset.range m, f (i + t)) =
      ∑ k ∈ Finset.range (m * m),
        (∑ i ∈ Finset.range (m * m - m + 1), if i ≤ k ∧ k < i + m then (1 : ℝ) else 0) * f k := by
    have hrew : ∀ i ∈ Finset.range (m * m - m + 1),
        (∑ t ∈ Finset.range m, f (i + t)) =
          ∑ k ∈ Finset.range (m * m), (if i ≤ k ∧ k < i + m then (1 : ℝ) else 0) * f k :=
      fun i hi ↦ sum_range_add_eq_sum_range_ite (by simp only [Finset.mem_range] at hi; omega) f
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
  have h2a : f 0 = ∑ k ∈ Finset.range (m * m), (if k = 0 then (1 : ℝ) else 0) * f k := by
    simpa using mul_apply_eq_sum_range_ite (by omega : 0 < m * m) 1 f
  have h2b : (∑ len ∈ Finset.Ico 2 m, ∑ t ∈ Finset.range len, f t) =
      ∑ k ∈ Finset.range (m * m),
        (∑ len ∈ Finset.Ico 2 m, if 0 ≤ k ∧ k < 0 + len then (1 : ℝ) else 0) * f k := by
    have hrew : ∀ len ∈ Finset.Ico 2 m,
        (∑ t ∈ Finset.range len, f t) =
          ∑ k ∈ Finset.range (m * m), (if 0 ≤ k ∧ k < 0 + len then (1 : ℝ) else 0) * f k :=
      fun len hlen ↦ by
        simpa using sum_range_add_eq_sum_range_ite (a := 0) (L := len)
          (by simp only [Finset.mem_Ico] at hlen; omega) f
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
  have h3 : (∑ s ∈ Finset.Ico 1 m, (s : ℝ) * f (m * m - m + s)) =
      ∑ k ∈ Finset.range (m * m),
        (∑ s ∈ Finset.Ico 1 m, if k = m * m - m + s then (s : ℝ) else 0) * f k := by
    have hrew : ∀ s ∈ Finset.Ico 1 m,
        (s : ℝ) * f (m * m - m + s) =
          ∑ k ∈ Finset.range (m * m), (if k = m * m - m + s then (s : ℝ) else 0) * f k :=
      fun s hs ↦ mul_apply_eq_sum_range_ite (by simp only [Finset.mem_Ico] at hs; omega) (s : ℝ) f
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
  rw [h1, h2a, h2b, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < m * m := Finset.mem_range.mp hk
  have hc1 : (∑ i ∈ Finset.range (m * m - m + 1), if i ≤ k ∧ k < i + m then (1 : ℝ) else 0) =
      ((min (m * m - m + 1) (k + 1) - (k + 1 - m) : ℕ) : ℝ) := by
    rw [Finset.range_eq_Ico]
    simpa using sum_Ico_ite_one 0 (m * m - m + 1) (fun i ↦ i ≤ k ∧ k < i + m)
      (L := k + 1 - m) (U := k + 1) (fun i _ _ ↦ by omega)
  have hc2 : (∑ len ∈ Finset.Ico 2 m, if 0 ≤ k ∧ k < 0 + len then (1 : ℝ) else 0) =
      ((m - max 2 (k + 1) : ℕ) : ℝ) := by
    simpa using sum_Ico_ite_one 2 m (fun len ↦ 0 ≤ k ∧ k < 0 + len)
      (L := k + 1) (U := m) (fun len _ hlt ↦ by omega)
  have hc3 : (∑ s ∈ Finset.Ico 1 m, if k = m * m - m + s then (s : ℝ) else 0) =
      ((k - (m * m - m) : ℕ) : ℝ) := by
    simpa using sum_Ico_suffix_hit hm hk_lt 1
  have hnat :
      (min (m * m - m + 1) (k + 1) - (k + 1 - m)) +
        ((if k = 0 then 1 else 0) + (m - max 2 (k + 1))) +
        (k - (m * m - m)) = m := by
    split_ifs <;> omega
  have hreal :
      ((min (m * m - m + 1) (k + 1) - (k + 1 - m) : ℕ) : ℝ) +
        ((if k = 0 then (1 : ℝ) else 0) + ((m - max 2 (k + 1) : ℕ) : ℝ)) +
        ((k - (m * m - m) : ℕ) : ℝ) = (m : ℝ) := by
    have hcast :
        (((min (m * m - m + 1) (k + 1) - (k + 1 - m)) +
          ((if k = 0 then 1 else 0) + (m - max 2 (k + 1))) +
          (k - (m * m - m)) : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hnat
    split_ifs at hcast ⊢ <;> push_cast at hcast <;> linarith
  calc
    _ = (((min (m * m - m + 1) (k + 1) - (k + 1 - m) : ℕ) : ℝ) +
          ((if k = 0 then (1 : ℝ) else 0) + ((m - max 2 (k + 1) : ℕ) : ℝ)) +
          ((k - (m * m - m) : ℕ) : ℝ)) * f k := by
        rw [hc1, hc2, hc3]
        ring
    _ = (m : ℝ) * f k := by rw [hreal]

private lemma r_window_neg_sum {m k : ℕ} (hm : 2 ≤ m) :
    (∑ i ∈ Finset.range (m * m - m + 1), if i ≤ k ∧ k < i + (m - 2) then (1 : ℝ) else 0) =
      if 3 ≤ m then ((min (m * m - m + 1) (k + 1) - (k + 3 - m) : ℕ) : ℝ) else 0 := by
  by_cases hm3 : 3 ≤ m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm3 h, Finset.range_eq_Ico]
    simpa using sum_Ico_ite_one 0 (m * m - m + 1) (fun i ↦ i ≤ k ∧ k < i + (m - 2))
      (L := k + 3 - m) (U := k + 1) (fun i _ _ ↦ by omega)
  · have hm2 : m = 2 := by omega
    subst hm2
    simp

private lemma r_partition_sum_eq {m : ℕ} (hm : 2 ≤ m) (g : ℕ → ℝ) :
    (∑ i ∈ Finset.range (m * m - m + 1),
        (((m : ℝ) - 2) * g (i + m - 1) - ∑ t ∈ Finset.range (m - 2), g (i + t))) +
      (-g 0 + ∑ len ∈ Finset.Ico 2 m,
        (((len : ℝ) - 2) * g (len - 1) - ∑ t ∈ Finset.range (len - 2), g t)) +
      (∑ s ∈ Finset.Ico 1 m, -(s : ℝ) * g (m * m - m + s)) =
      ∑ k ∈ Finset.range (m * m),
        (if k < m - 1 then -((m - 1 - k : ℕ) : ℝ)
         else if k = m * m - 1 then -1
         else 0) * g k := by
  have hm_sq : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm
  have h1 : (∑ i ∈ Finset.range (m * m - m + 1),
      (((m : ℝ) - 2) * g (i + m - 1) - ∑ t ∈ Finset.range (m - 2), g (i + t))) =
      ∑ k ∈ Finset.range (m * m),
        ((∑ i ∈ Finset.range (m * m - m + 1), if k = i + m - 1 then ((m : ℝ) - 2) else 0) -
          (∑ i ∈ Finset.range (m * m - m + 1),
            if i ≤ k ∧ k < i + (m - 2) then (1 : ℝ) else 0)) * g k := by
    have hrew : ∀ i ∈ Finset.range (m * m - m + 1),
        ((m : ℝ) - 2) * g (i + m - 1) - (∑ t ∈ Finset.range (m - 2), g (i + t)) =
          ∑ k ∈ Finset.range (m * m),
            ((if k = i + m - 1 then ((m : ℝ) - 2) else 0) -
              (if i ≤ k ∧ k < i + (m - 2) then (1 : ℝ) else 0)) * g k := fun i hi ↦ by
      simp only [Finset.mem_range] at hi
      rw [mul_apply_eq_sum_range_ite (by omega : i + m - 1 < m * m) ((m : ℝ) - 2) g,
        sum_range_add_eq_sum_range_ite (by omega : i + (m - 2) ≤ m * m) g,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_mul, Finset.sum_sub_distrib]
  have h2a : -g 0 = ∑ k ∈ Finset.range (m * m), (if k = 0 then (-1 : ℝ) else 0) * g k := by
    simpa using mul_apply_eq_sum_range_ite (by omega : 0 < m * m) (-1) g
  have h2b : (∑ len ∈ Finset.Ico 2 m,
      (((len : ℝ) - 2) * g (len - 1) - ∑ t ∈ Finset.range (len - 2), g t)) =
      ∑ k ∈ Finset.range (m * m),
        ((∑ len ∈ Finset.Ico 2 m, if k = len - 1 then ((len : ℝ) - 2) else 0) -
          (∑ len ∈ Finset.Ico 2 m,
            if 0 ≤ k ∧ k < 0 + (len - 2) then (1 : ℝ) else 0)) * g k := by
    have hrew : ∀ len ∈ Finset.Ico 2 m,
        ((len : ℝ) - 2) * g (len - 1) - (∑ t ∈ Finset.range (len - 2), g t) =
          ∑ k ∈ Finset.range (m * m),
            ((if k = len - 1 then ((len : ℝ) - 2) else 0) -
              (if 0 ≤ k ∧ k < 0 + (len - 2) then (1 : ℝ) else 0)) * g k := fun len hlen ↦ by
      simp only [Finset.mem_Ico] at hlen
      have hshift : (∑ t ∈ Finset.range (len - 2), g t) =
          ∑ k ∈ Finset.range (m * m),
            (if 0 ≤ k ∧ k < 0 + (len - 2) then (1 : ℝ) else 0) * g k := by
        simpa using sum_range_add_eq_sum_range_ite (a := 0) (L := len - 2) (by omega) g
      rw [mul_apply_eq_sum_range_ite (by omega : len - 1 < m * m) ((len : ℝ) - 2) g,
        hshift, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_mul, Finset.sum_sub_distrib]
  have h3 : (∑ s ∈ Finset.Ico 1 m, -(s : ℝ) * g (m * m - m + s)) =
      ∑ k ∈ Finset.range (m * m),
        (∑ s ∈ Finset.Ico 1 m, if k = m * m - m + s then (-1 : ℝ) * (s : ℝ) else 0) * g k := by
    have hrew : ∀ s ∈ Finset.Ico 1 m,
        -(s : ℝ) * g (m * m - m + s) =
          ∑ k ∈ Finset.range (m * m),
            (if k = m * m - m + s then (-1 : ℝ) * (s : ℝ) else 0) * g k := fun s hs ↦ by
      simp only [Finset.mem_Ico] at hs
      simpa using mul_apply_eq_sum_range_ite (by omega : m * m - m + s < m * m) (-(s : ℝ)) g
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
  rw [h1, h2a, h2b, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < m * m := Finset.mem_range.mp hk
  have hc2_neg : (∑ len ∈ Finset.Ico 2 m, if 0 ≤ k ∧ k < 0 + (len - 2) then (1 : ℝ) else 0) =
      ((m - (k + 3) : ℕ) : ℝ) := by
    rw [sum_Ico_ite_one 2 m (fun len ↦ 0 ≤ k ∧ k < 0 + (len - 2))
      (L := k + 3) (U := m) (fun len _ hlt ↦ by omega)]
    simp
  rw [sum_range_window_end_hit hm hk_lt, r_window_neg_sum hm, sum_Ico_prefix_end_hit,
    hc2_neg, sum_Ico_suffix_hit hm hk_lt (-1)]
  have hint :
      ((if m - 1 ≤ k then (m : ℤ) - 2 else 0) -
        (if 3 ≤ m then ((min (m * m - m + 1) (k + 1) - (k + 3 - m) : ℕ) : ℤ) else 0)) +
      ((if k = 0 then (-1 : ℤ) else 0) +
        ((if 1 ≤ k ∧ k < m - 1 then (k : ℤ) - 1 else 0) - ((m - (k + 3) : ℕ) : ℤ))) +
      (-1 * ((k - (m * m - m) : ℕ) : ℤ)) =
      if k < m - 1 then -(((m - 1 - k : ℕ) : ℤ))
      else if k = m * m - 1 then -1
      else 0 := by
    split_ifs <;> omega
  have hreal :
      ((if m - 1 ≤ k then (m : ℝ) - 2 else 0) -
        (if 3 ≤ m then ((min (m * m - m + 1) (k + 1) - (k + 3 - m) : ℕ) : ℝ) else 0)) +
      ((if k = 0 then (-1 : ℝ) else 0) +
        ((if 1 ≤ k ∧ k < m - 1 then (k : ℝ) - 1 else 0) - ((m - (k + 3) : ℕ) : ℝ))) +
      ((-1 : ℝ) * ((k - (m * m - m) : ℕ) : ℝ)) =
      if k < m - 1 then -((m - 1 - k : ℕ) : ℝ)
      else if k = m * m - 1 then -1
      else 0 := by
    have hcast :
        ((((if m - 1 ≤ k then (m : ℤ) - 2 else 0) -
          (if 3 ≤ m then ((min (m * m - m + 1) (k + 1) - (k + 3 - m) : ℕ) : ℤ) else 0)) +
        ((if k = 0 then (-1 : ℤ) else 0) +
          ((if 1 ≤ k ∧ k < m - 1 then (k : ℤ) - 1 else 0) - ((m - (k + 3) : ℕ) : ℤ))) +
        (-1 * ((k - (m * m - m) : ℕ) : ℤ)) : ℤ) : ℝ) =
        ((if k < m - 1 then -(((m - 1 - k : ℕ) : ℤ))
          else if k = m * m - 1 then -1
          else 0 : ℤ) : ℝ) := by exact_mod_cast hint
    split_ifs at hcast ⊢ <;> push_cast at hcast <;> linarith
  calc
    _ = (((if m - 1 ≤ k then (m : ℝ) - 2 else 0) -
            (if 3 ≤ m then ((min (m * m - m + 1) (k + 1) - (k + 3 - m) : ℕ) : ℝ) else 0)) +
          ((if k = 0 then (-1 : ℝ) else 0) +
            ((if 1 ≤ k ∧ k < m - 1 then (k : ℝ) - 1 else 0) - ((m - (k + 3) : ℕ) : ℝ))) +
          ((-1 : ℝ) * ((k - (m * m - m) : ℕ) : ℝ))) * g k := by ring
    _ = _ := by rw [hreal]

private lemma r_partition_sum_nonneg {m : ℕ} (hm : 2 ≤ m) {g : ℕ → ℝ}
    (hg : ∀ k < m * m, g k ≤ 0) :
    0 ≤
      (∑ i ∈ Finset.range (m * m - m + 1),
          (((m : ℝ) - 2) * g (i + m - 1) - ∑ t ∈ Finset.range (m - 2), g (i + t))) +
        (-g 0 + ∑ len ∈ Finset.Ico 2 m,
          (((len : ℝ) - 2) * g (len - 1) - ∑ t ∈ Finset.range (len - 2), g t)) +
        (∑ s ∈ Finset.Ico 1 m, -(s : ℝ) * g (m * m - m + s)) := by
  rw [r_partition_sum_eq hm g]
  refine Finset.sum_nonneg fun k hk ↦
    mul_nonneg_of_nonpos_of_nonpos ?_ (hg k (Finset.mem_range.mp hk))
  split_ifs
  · exact neg_nonpos.mpr (Nat.cast_nonneg _)
  · norm_num
  · exact le_rfl

/-! ### 3. Three-Family Partition Bounds on Strictly Active $m^2$-User Topologies -/

private noncomputable def extUserGdof {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (r : Fin K → ℝ)
    (k : ℕ) : ℝ :=
  if hk : k < K then userGdof α (fun j ↦ (r j : WithBot ℝ)) ⟨k, hk⟩ else 0

private def extPower {K : ℕ} (r : Fin K → ℝ) (k : ℕ) : ℝ :=
  if hk : k < K then r ⟨k, hk⟩ else 0

private lemma extUserGdof_of_lt {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (r : Fin K → ℝ)
    {k : ℕ} (hk : k < K) :
    extUserGdof α r k = userGdof α (fun j ↦ (r j : WithBot ℝ)) ⟨k, hk⟩ := by
  change (if h : k < K then userGdof α (fun j ↦ (r j : WithBot ℝ)) ⟨k, h⟩ else 0) = _
  split_ifs
  rfl

private lemma extPower_of_lt {K : ℕ} (r : Fin K → ℝ) {k : ℕ} (hk : k < K) :
    extPower r k = r ⟨k, hk⟩ := by
  change (if h : k < K then r ⟨k, h⟩ else 0) = _
  split_ifs
  rfl

private lemma sum_range_extUserGdof {K : ℕ} (α : Matrix (Fin K) (Fin K) ℝ) (r : Fin K → ℝ) :
    (∑ k ∈ Finset.range K, extUserGdof α r k) = sumGdof α (fun j ↦ (r j : WithBot ℝ)) := by
  rw [sumGdof_def, ← Fin.sum_univ_eq_sum_range (extUserGdof α r) K]
  exact Finset.sum_congr rfl fun u _ ↦ extUserGdof_of_lt α r u.isLt

private lemma bpcSumGdof_ge_contiguous_range {K i L : ℕ} (hL : 2 ≤ L) (hiL : i + L ≤ K)
    {α : Matrix (Fin K) (Fin K) ℝ} (hα : α ∈ ActiveTopologySet K) {r : Fin K → ℝ}
    (hr : (fun k ↦ (r k : WithBot ℝ)) ∈ PowerAllocSet K)
    (hopc : opcSumGdof α = sumGdof α (fun k ↦ (r k : WithBot ℝ))) (hanti : Antitone r) :
    (∑ t ∈ Finset.range L, extUserGdof α r (i + t)) -
      (∑ t ∈ Finset.range (L - 2), extPower r (i + t)) +
      ((L : ℝ) - 2) * extPower r (i + L - 1) ≤ bpcSumGdof α := by
  have hd : (∑ t ∈ Finset.range L, extUserGdof α r (i + t)) =
      ∑ t : Fin L, userGdof α (fun j ↦ (r j : WithBot ℝ)) ⟨i + t.val, by omega⟩ := by
    rw [← Fin.sum_univ_eq_sum_range (fun t ↦ extUserGdof α r (i + t)) L]
    exact Finset.sum_congr rfl fun t _ ↦ extUserGdof_of_lt α r (by omega)
  have hr_sum : (∑ t ∈ Finset.range (L - 2), extPower r (i + t)) =
      ∑ t : Fin (L - 2), r ⟨i + t.val, by omega⟩ := by
    rw [← Fin.sum_univ_eq_sum_range (fun t ↦ extPower r (i + t)) (L - 2)]
    exact Finset.sum_congr rfl fun t _ ↦ extPower_of_lt r (by omega)
  rw [hd, hr_sum, extPower_of_lt r (by omega : i + L - 1 < K)]
  exact bpcSumGdof_ge_contiguous_bound hL hiL hα hr hopc hanti

private lemma bpcSumGdof_ge_single_nat {K b : ℕ} (hb : b < K)
    {α : Matrix (Fin K) (Fin K) ℝ} (hα : α ∈ ActiveTopologySet K) {r : Fin K → ℝ}
    (hr : (fun k ↦ (r k : WithBot ℝ)) ∈ PowerAllocSet K)
    (hopc : opcSumGdof α = sumGdof α (fun k ↦ (r k : WithBot ℝ))) :
    extUserGdof α r b - extPower r b ≤ bpcSumGdof α := by
  rw [extUserGdof_of_lt α r hb, extPower_of_lt r hb]
  exact bpcSumGdof_ge_single_bound hα hr hopc ⟨b, hb⟩

private lemma sum_Ico_one_cast {m : ℕ} (hm : 1 ≤ m) :
    (∑ s ∈ Finset.Ico 1 m, (s : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simp
    · rw [Finset.sum_Ico_succ_top (Nat.succ_le_of_lt hn), ih (Nat.succ_le_of_lt hn)]
      push_cast
      ring

private lemma sliding_window_family_le {m : ℕ} (hm : 2 ≤ m)
    {α : Matrix (Fin (m * m)) (Fin (m * m)) ℝ} (hα : α ∈ ActiveTopologySet (m * m))
    {r : Fin (m * m) → ℝ} (hr : (fun k ↦ (r k : WithBot ℝ)) ∈ PowerAllocSet (m * m))
    (hopc : opcSumGdof α = sumGdof α (fun k ↦ (r k : WithBot ℝ))) (hanti : Antitone r) :
    (∑ i ∈ Finset.range (m * m - m + 1), ∑ t ∈ Finset.range m, extUserGdof α r (i + t)) +
      (∑ i ∈ Finset.range (m * m - m + 1),
        (((m : ℝ) - 2) * extPower r (i + m - 1) -
          ∑ t ∈ Finset.range (m - 2), extPower r (i + t))) ≤
      ((m : ℝ) * m - m + 1) * bpcSumGdof α := by
  have hm_le_sq : m ≤ m * m := Nat.le_mul_of_pos_left m (by omega)
  have hsum :
      (∑ i ∈ Finset.range (m * m - m + 1),
          ((∑ t ∈ Finset.range m, extUserGdof α r (i + t)) -
            (∑ t ∈ Finset.range (m - 2), extPower r (i + t)) +
            ((m : ℝ) - 2) * extPower r (i + m - 1))) ≤
        ∑ _ ∈ Finset.range (m * m - m + 1), bpcSumGdof α :=
    Finset.sum_le_sum fun i hi ↦
      bpcSumGdof_ge_contiguous_range hm (by simp only [Finset.mem_range] at hi; omega)
        hα hr hopc hanti
  have hlhs :
      (∑ i ∈ Finset.range (m * m - m + 1), ∑ t ∈ Finset.range m, extUserGdof α r (i + t)) +
        (∑ i ∈ Finset.range (m * m - m + 1),
          (((m : ℝ) - 2) * extPower r (i + m - 1) -
            ∑ t ∈ Finset.range (m - 2), extPower r (i + t))) =
      ∑ i ∈ Finset.range (m * m - m + 1),
        ((∑ t ∈ Finset.range m, extUserGdof α r (i + t)) -
          (∑ t ∈ Finset.range (m - 2), extPower r (i + t)) +
          ((m : ℝ) - 2) * extPower r (i + m - 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hrhs : (∑ _ ∈ Finset.range (m * m - m + 1), bpcSumGdof α) =
      ((m : ℝ) * m - m + 1) * bpcSumGdof α := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_sub hm_le_sq, Nat.cast_mul, Nat.cast_one]
  linarith

private lemma prefix_family_le {m : ℕ} (hm : 2 ≤ m)
    {α : Matrix (Fin (m * m)) (Fin (m * m)) ℝ} (hα : α ∈ ActiveTopologySet (m * m))
    {r : Fin (m * m) → ℝ} (hr : (fun k ↦ (r k : WithBot ℝ)) ∈ PowerAllocSet (m * m))
    (hopc : opcSumGdof α = sumGdof α (fun k ↦ (r k : WithBot ℝ))) (hanti : Antitone r) :
    (extUserGdof α r 0 + ∑ len ∈ Finset.Ico 2 m, ∑ t ∈ Finset.range len, extUserGdof α r t) +
      (-extPower r 0 + ∑ len ∈ Finset.Ico 2 m,
        (((len : ℝ) - 2) * extPower r (len - 1) -
          ∑ t ∈ Finset.range (len - 2), extPower r t)) ≤
      ((m : ℝ) - 1) * bpcSumGdof α := by
  have hm_sq : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm
  have h0 : extUserGdof α r 0 - extPower r 0 ≤ bpcSumGdof α :=
    bpcSumGdof_ge_single_nat (by omega : 0 < m * m) hα hr hopc
  have hrest :
      (∑ len ∈ Finset.Ico 2 m,
          ((∑ t ∈ Finset.range len, extUserGdof α r t) -
            (∑ t ∈ Finset.range (len - 2), extPower r t) +
            ((len : ℝ) - 2) * extPower r (len - 1))) ≤
        ∑ _ ∈ Finset.Ico 2 m, bpcSumGdof α :=
    Finset.sum_le_sum fun len hlen ↦ by
      simp only [Finset.mem_Ico] at hlen
      simpa using bpcSumGdof_ge_contiguous_range (i := 0) hlen.1 (by omega) hα hr hopc hanti
  have hlhs :
      (∑ len ∈ Finset.Ico 2 m, ∑ t ∈ Finset.range len, extUserGdof α r t) +
        (∑ len ∈ Finset.Ico 2 m,
          (((len : ℝ) - 2) * extPower r (len - 1) -
            ∑ t ∈ Finset.range (len - 2), extPower r t)) =
      ∑ len ∈ Finset.Ico 2 m,
        ((∑ t ∈ Finset.range len, extUserGdof α r t) -
          (∑ t ∈ Finset.range (len - 2), extPower r t) +
          ((len : ℝ) - 2) * extPower r (len - 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun len _ ↦ by ring
  have hrhs : bpcSumGdof α + (∑ _ ∈ Finset.Ico 2 m, bpcSumGdof α) =
      ((m : ℝ) - 1) * bpcSumGdof α := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hm]
    push_cast
    ring
  linarith

private lemma suffix_singleton_family_le {m : ℕ} (hm : 2 ≤ m)
    {α : Matrix (Fin (m * m)) (Fin (m * m)) ℝ} (hα : α ∈ ActiveTopologySet (m * m))
    {r : Fin (m * m) → ℝ} (hr : (fun k ↦ (r k : WithBot ℝ)) ∈ PowerAllocSet (m * m))
    (hopc : opcSumGdof α = sumGdof α (fun k ↦ (r k : WithBot ℝ))) :
    (∑ s ∈ Finset.Ico 1 m, (s : ℝ) * extUserGdof α r (m * m - m + s)) +
      (∑ s ∈ Finset.Ico 1 m, -(s : ℝ) * extPower r (m * m - m + s)) ≤
      ((m : ℝ) * ((m : ℝ) - 1) / 2) * bpcSumGdof α := by
  have hm_sq : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm
  have hsum :
      (∑ s ∈ Finset.Ico 1 m,
          (s : ℝ) * (extUserGdof α r (m * m - m + s) - extPower r (m * m - m + s))) ≤
        ∑ s ∈ Finset.Ico 1 m, (s : ℝ) * bpcSumGdof α :=
    Finset.sum_le_sum fun s hs ↦ by
      simp only [Finset.mem_Ico] at hs
      exact mul_le_mul_of_nonneg_left
        (bpcSumGdof_ge_single_nat (by omega : m * m - m + s < m * m) hα hr hopc)
        (Nat.cast_nonneg s)
  have hlhs :
      (∑ s ∈ Finset.Ico 1 m, (s : ℝ) * extUserGdof α r (m * m - m + s)) +
        (∑ s ∈ Finset.Ico 1 m, -(s : ℝ) * extPower r (m * m - m + s)) =
      ∑ s ∈ Finset.Ico 1 m,
        (s : ℝ) * (extUserGdof α r (m * m - m + s) - extPower r (m * m - m + s)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [← Finset.sum_mul, sum_Ico_one_cast (by omega : 1 ≤ m)] at hsum
  linarith

/-! ### 4. Active Upper Bound at Perfect Squares and Combined Square Bounds -/

/-- For every `0 < m` and every active topology `α ∈ ActiveTopologySet (m * m)`,
`m * opcSumGdof α ≤ m * (3 / 2 * m - 1 / 2) * bpcSumGdof α`. -/
theorem mul_opcSumGdof_le_bpcSumGdof_of_mem_activeTopologySet_sq {m : ℕ} (hm : 0 < m)
    {α : Matrix (Fin (m * m)) (Fin (m * m)) ℝ} (hα : α ∈ ActiveTopologySet (m * m)) :
    (m : ℝ) * opcSumGdof α ≤ (m : ℝ) * ((3 : ℝ) / 2 * m - 1 / 2) * bpcSumGdof α := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with hm1 | hm2
  · have hm_eq : m = 1 := hm1.symm
    subst hm_eq
    have hαT : IsTopology α := (mem_activeTopologySet_iff.mp hα).1
    have h1 := opcSumGdof_le_card_mul_bpcSumGdof hαT
    norm_num at h1 ⊢
    linarith
  · have hK_pos : 0 < m * m := Nat.mul_pos hm hm
    obtain ⟨σ, r, hα', hopc_perm, hbpc_perm, -, hr_nonpos, hanti, hopc_eq, -⟩ :=
      exists_ordered_opcOptimal_of_mem_activeTopologySet hK_pos hα
    let α' := permTopology σ α
    have hr_mem : (fun k ↦ (r k : WithBot ℝ)) ∈ PowerAllocSet (m * m) :=
      mem_powerAllocSet_iff.mpr (isPowerAlloc_iff.mpr fun k ↦ WithBot.coe_le_coe.mpr (hr_nonpos k))
    have hf1 := sliding_window_family_le hm2 hα' hr_mem hopc_eq hanti
    have hf2 := prefix_family_le hm2 hα' hr_mem hopc_eq hanti
    have hf3 := suffix_singleton_family_le hm2 hα' hr_mem hopc_eq
    have hd_tot :
        (∑ i ∈ Finset.range (m * m - m + 1), ∑ t ∈ Finset.range m, extUserGdof α' r (i + t)) +
          (extUserGdof α' r 0 +
            ∑ len ∈ Finset.Ico 2 m, ∑ t ∈ Finset.range len, extUserGdof α' r t) +
          (∑ s ∈ Finset.Ico 1 m, (s : ℝ) * extUserGdof α' r (m * m - m + s)) =
          (m : ℝ) * opcSumGdof α := by
      rw [d_partition_sum_eq hm2 (extUserGdof α' r), sum_range_extUserGdof, ← hopc_eq, hopc_perm]
    have hr_ext_nonpos : ∀ k < m * m, extPower r k ≤ 0 := fun k hk ↦ by
      rw [extPower_of_lt r hk]
      exact hr_nonpos ⟨k, hk⟩
    have hr_nonneg := r_partition_sum_nonneg hm2 hr_ext_nonpos
    have hcoeff :
        ((m : ℝ) * m - m + 1) * bpcSumGdof α' +
          ((m : ℝ) - 1) * bpcSumGdof α' +
          ((m : ℝ) * ((m : ℝ) - 1) / 2) * bpcSumGdof α' =
          (m : ℝ) * ((3 : ℝ) / 2 * m - 1 / 2) * bpcSumGdof α := by
      rw [show bpcSumGdof α' = bpcSumGdof α from hbpc_perm]
      ring
    dsimp [α'] at hd_tot hcoeff
    linarith

/-- For every `0 < m` and every active topology `α ∈ ActiveTopologySet (m * m)`,
`opcSumGdof α ≤ (3 / 2 * m - 1 / 2) * bpcSumGdof α`. -/
theorem opcSumGdof_le_bpcSumGdof_of_mem_activeTopologySet_sq {m : ℕ} (hm : 0 < m)
    {α : Matrix (Fin (m * m)) (Fin (m * m)) ℝ} (hα : α ∈ ActiveTopologySet (m * m)) :
    opcSumGdof α ≤ ((3 : ℝ) / 2 * m - 1 / 2) * bpcSumGdof α := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmul := mul_opcSumGdof_le_bpcSumGdof_of_mem_activeTopologySet_sq hm hα
  rw [mul_assoc] at hmul
  exact le_of_mul_le_mul_left hmul hmR

/-- For every `0 < m` and every active topology `α ∈ ActiveTopologySet (m * m)`, the sum-GDoF gain
ratio satisfies `opcSumGdof α / bpcSumGdof α ≤ 3 / 2 * m - 1 / 2`. -/
theorem gdofGain_le_of_mem_activeTopologySet_sq {m : ℕ} (hm : 0 < m)
    {α : Matrix (Fin (m * m)) (Fin (m * m)) ℝ} (hα : α ∈ ActiveTopologySet (m * m)) :
    opcSumGdof α / bpcSumGdof α ≤ (3 : ℝ) / 2 * m - 1 / 2 := by
  have hbpc_pos : 0 < bpcSumGdof α :=
    bpcSumGdof_pos_of_mem_activeTopologySet (Nat.mul_pos hm hm) hα
  rw [div_le_iff₀ hbpc_pos]
  exact opcSumGdof_le_bpcSumGdof_of_mem_activeTopologySet_sq hm hα

/-- For every positive integer `m`, the extremal sum-GDoF gain over strictly active topologies on
`m * m` users satisfies `extremalActiveGdofGain (m * m) ≤ 3 / 2 * m - 1 / 2`. -/
theorem extremalActiveGdofGain_sq_le {m : ℕ} (hm : 0 < m) :
    extremalActiveGdofGain (m * m) ≤ (3 : ℝ) / 2 * m - 1 / 2 :=
  extremalActiveGdofGain_le_iff.mpr fun _ hα ↦ gdofGain_le_of_mem_activeTopologySet_sq hm hα

/-- When `0 < m` and `K = m * m`, the extremal sum-GDoF gain over strictly active $K$-user
topologies is at most `3 / 2 * m - 1 / 2`. -/
theorem extremalActiveGdofGain_le_of_eq_sq {m K : ℕ} (hm : 0 < m) (hK : K = m * m) :
    extremalActiveGdofGain K ≤ (3 : ℝ) / 2 * m - 1 / 2 := by
  subst hK
  exact extremalActiveGdofGain_sq_le hm

/-- For every positive integer `m`, the extremal sum-GDoF gain on `m * m` users is at least `m`. -/
theorem natCast_le_extremalGdofGain_sq {m : ℕ} (hm : 0 < m) :
    (m : ℝ) ≤ extremalGdofGain (m * m) :=
  natCast_le_extremalGdofGain_of_sq_le hm le_rfl

/-- Combined square-user GDoF gain bounds: for every positive integer `m`, every `K ≥ m * m`
admits a valid $K$-user network topology achieving sum-GDoF gain ratio at least `m`, while at
`K = m * m` the extremal sum-GDoF gain over strictly active topologies is at most
`3 / 2 * m - 1 / 2`. -/
theorem lemma_sq_bounds {m : ℕ} (hm : 0 < m) :
    (∀ K : ℕ, m * m ≤ K →
        ∃ αStar ∈ TopologySet K, (m : ℝ) ≤ opcSumGdof αStar / bpcSumGdof αStar) ∧
      extremalActiveGdofGain (m * m) ≤ (3 : ℝ) / 2 * m - 1 / 2 :=
  ⟨fun _ hK ↦ exists_topology_gdofGain_ge_of_sq_le hm hK, extremalActiveGdofGain_sq_le hm⟩

end Papers.arxiv_2205_02216

end
