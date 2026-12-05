module

public import Papers.arxiv_2206_09390.RunsMachine

/-!
# Excursion Weights, Expected Holding Times, and Coupling Monotonicity for $\mathrm{RUNS}$

Continuation of `Papers.arxiv_2206_09390.RunsMachine`: excursion occupation weights
(`runsVisitWeight`), expected holding/exit time identities
$\mathbb{E}[T] = p_0(\theta)\mathbb{E}[T^1] = p_1(\theta)\mathbb{E}[T^0]$ (`eq:505`–`eq:538` in
Lemma 5 / `lem:wait_time`), and finite-horizon sequence coupling monotonicity (`lem:monotone`).

## Main declarations

* `Papers.arxiv_2206_09390.runsVisitWeight`, `runsLeftExitStepProb`, `runsRightExitStepProb`:
  excursion occupation weights and single-step exit probabilities.
* `Papers.arxiv_2206_09390.runsExpectedExitTime`, `runOnesExpectedTime`,
  `runZerosExpectedTime`: expected holding time and one-sided run stopping times.
* `Papers.arxiv_2206_09390.runsExpectedExitTime_eq_right_mul`,
  `Papers.arxiv_2206_09390.runsExpectedExitTime_eq_left_mul`: exact holding-time identities.
* `Papers.arxiv_2206_09390.runsDecidePrefix`, `bernRealization`,
  `runsExitLeftProb_antitone`, `runsExitRightProb_monotone`: coupling monotonicity
  (`lem:monotone`).

## Source correspondence

`estimation_colt.tex` (`arXiv:2206.09390v1`):
* Section 3 (Proof of Lemma 5 / `lem:wait_time`, `eq:Ti1UB`–`eq:535`, lines 503–538):
  `runsVisitWeight`, `runsExpectedExitTime`, `runOnesExpectedTime`, `runZerosExpectedTime`,
  `runsExpectedExitTime_eq_right_mul`, `runsExpectedExitTime_eq_left_mul`.
* Appendix A (`lem:monotone`, lines 549–556):
  `runsDecidePrefix`, `bernRealization`, `runsDecidePrefix_bernRealization_mono`,
  `runsExitLeftProb_antitone`, `runsExitRightProb_monotone`.
-/

public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2206_09390

/-! ### 4. Excursion Occupation Weights and Expected Holding Times (`eq:505`–`eq:538`) -/

/-- Exact expected excursion occupation count $v(x)$ at internal state $x \in \mathrm{Fin}(N - 2)$
before exiting $\mathrm{RUNS}(N, s)$, starting from entry state $s$ (`x.val = s - 2`). -/
@[expose] noncomputable def runsVisitWeight (N s : ℕ) (θ : ℝ) (x : Fin (N - 2)) : ℝ :=
  let c := θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2)
  if x.val = s - 2 then 1
  else if s - 2 < x.val then
    θ ^ (x.val - (s - 1)) * (1 - (1 - θ) ^ (s - 1)) / c
  else
    (1 - θ) ^ ((s - 3) - x.val) * (1 - θ ^ (N - s)) / c

/-- Every internal state has strictly positive expected excursion occupation weight for
$\theta \in (0, 1)$. -/
theorem runsVisitWeight_pos {N s : ℕ} (_hN : 4 ≤ N) (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (x : Fin (N - 2)) :
    0 < runsVisitWeight N s θ x := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hC : 0 < θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2) :=
    runs_common_denom_pos N s hθ0 hθ1
  dsimp [runsVisitWeight]
  split_ifs with h1 h2
  · exact zero_lt_one
  · exact div_pos (mul_pos (pow_pos hθ0 _) (sub_pos.mpr (pow_lt_one₀ h1θ.le (by linarith)
      (by omega)))) hC
  · exact div_pos (mul_pos (pow_pos h1θ _) (sub_pos.mpr (pow_lt_one₀ hθ0.le hθ1
      (by omega)))) hC

private lemma sum_runsVisitWeight_le_entry {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (∑ x : Fin (N - 2), if x.val ≤ s - 2 then runsVisitWeight N s θ x else 0) =
      (1 - (1 - θ) ^ (s - 1)) /
        (θ * (θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2))) := by
  set c := θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2)
  have hc : c ≠ 0 := (runs_common_denom_pos N s hθ0 hθ1).ne'
  have hfun : (fun x : Fin (N - 2) ↦ if x.val ≤ s - 2 then runsVisitWeight N s θ x else 0) =
      (fun x : Fin (N - 2) ↦ if x.val ≤ s - 2 then
        if x.val = s - 2 then 1
        else (1 - θ) ^ ((s - 3) - x.val) * (1 - θ ^ (N - s)) / c else 0) := by
    ext x
    by_cases h1 : x.val ≤ s - 2
    · have h2 : ¬ s - 2 < x.val := by omega
      simp [h1, h2, runsVisitWeight, c]
    · simp [h1]
  rw [hfun, Fin.sum_univ_eq_sum_range (fun k ↦ if k ≤ s - 2 then
    if k = s - 2 then 1 else (1 - θ) ^ ((s - 3) - k) * (1 - θ ^ (N - s)) / c else 0)]
  have hsub : Finset.range (s - 1) ⊆ Finset.range (N - 2) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub (fun k _ hk ↦ by
    have : ¬ k ≤ s - 2 := by simp only [Finset.mem_range] at hk; omega
    simp [this])]
  have hs_eq : s - 1 = (s - 2) + 1 := by omega
  rw [hs_eq, Finset.sum_range_succ]
  simp only [le_rfl, ↓reduceIte]
  have hbody : ∑ k ∈ Finset.range (s - 2),
      (if k ≤ s - 2 then
        if k = s - 2 then 1 else (1 - θ) ^ ((s - 3) - k) * (1 - θ ^ (N - s)) / c else 0) =
      ((1 - θ ^ (N - s)) / c) * ∑ j ∈ Finset.range (s - 2), (1 - θ) ^ j := by
    rw [Finset.mul_sum,
      ← Finset.sum_range_reflect (fun k ↦ ((1 - θ ^ (N - s)) / c) * (1 - θ) ^ k) (s - 2)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < s - 2 := Finset.mem_range.mp hk
    have heq : s - 2 - 1 - k = s - 3 - k := by omega
    simp only [hklt.le, hklt.ne, ↓reduceIte, heq]; ring
  rw [hbody, add_comm]
  have hgeom_val : (∑ j ∈ Finset.range (s - 2), (1 - θ) ^ j) * θ = 1 - (1 - θ) ^ (s - 2) := by
    have hg := geom_sum_mul (1 - θ) (s - 2)
    have hsub2 : 1 - θ - 1 = -θ := by ring
    rw [hsub2] at hg; linarith
  rw [div_mul_eq_mul_div, one_add_div hc, div_eq_div_iff hc (mul_ne_zero hθ0.ne' hc)]
  calc (c + (1 - θ ^ (N - s)) * ∑ j ∈ Finset.range (s - 2), (1 - θ) ^ j) * (θ * c)
      = (θ * c + (1 - θ ^ (N - s)) * ((∑ j ∈ Finset.range (s - 2), (1 - θ) ^ j) * θ)) * c := by
        ring
    _ = (θ * c + (1 - θ ^ (N - s)) * (1 - (1 - θ) ^ (s - 2))) * c := by rw [hgeom_val]
    _ = (1 - (1 - θ) ^ (s - 2 + 1)) * c := by
        congr 1; dsimp [c]
        rw [pow_sub_one_mul (show 1 ≤ N - s by omega), pow_succ']; ring

private lemma sum_runsVisitWeight_gt_entry {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (∑ x : Fin (N - 2), if s - 2 < x.val then runsVisitWeight N s θ x else 0) =
      ((1 - θ ^ (N - s - 1)) * (1 - (1 - θ) ^ (s - 1))) /
        ((1 - θ) *
          (θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2))) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  set c := θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2)
  have hc : c ≠ 0 := (runs_common_denom_pos N s hθ0 hθ1).ne'
  have hfun : (fun x : Fin (N - 2) ↦ if s - 2 < x.val then runsVisitWeight N s θ x else 0) =
      (fun x : Fin (N - 2) ↦ if s - 2 < x.val then
        θ ^ (x.val - (s - 1)) * (1 - (1 - θ) ^ (s - 1)) / c else 0) := by
    ext x
    by_cases h1 : s - 2 < x.val
    · have h2 : x.val ≠ s - 2 := by omega
      simp [h1, h2, runsVisitWeight, c]
    · simp [h1]
  rw [hfun, Fin.sum_univ_eq_sum_range (fun idx ↦ if s - 2 < idx then
    θ ^ (idx - (s - 1)) * (1 - (1 - θ) ^ (s - 1)) / c else 0)]
  have hsplit : Finset.range (N - 2) =
      Finset.range (s - 1) ∪ (Finset.range (N - s - 1)).map
        ⟨fun k ↦ s - 1 + k, add_right_injective (s - 1)⟩ := by
    ext idx
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hidx
      by_cases hle : idx < s - 1
      · exact Or.inl hle
      · exact Or.inr ⟨idx - (s - 1), by omega, by omega⟩
    · rintro (hle | ⟨k, hk, rfl⟩) <;> omega
  have hdisj : Disjoint (Finset.range (s - 1))
      ((Finset.range (N - s - 1)).map ⟨fun k ↦ s - 1 + k, add_right_injective (s - 1)⟩) := by
    rw [Finset.disjoint_left]; intro idx h1 h2
    simp only [Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
    rcases h2 with ⟨k, _, rfl⟩; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : ∑ idx ∈ Finset.range (s - 1),
      (if s - 2 < idx then θ ^ (idx - (s - 1)) * (1 - (1 - θ) ^ (s - 1)) / c else 0) = 0 := by
    refine Finset.sum_eq_zero fun idx hidx ↦ ?_
    have : ¬ s - 2 < idx := by simp only [Finset.mem_range] at hidx; omega
    simp [this]
  simp only [hzero, zero_add, Finset.sum_map, Function.Embedding.coeFn_mk]
  have hbody : ∑ k ∈ Finset.range (N - s - 1),
      (if s - 2 < s - 1 + k then
        θ ^ (s - 1 + k - (s - 1)) * (1 - (1 - θ) ^ (s - 1)) / c else 0) =
      ((1 - (1 - θ) ^ (s - 1)) / c) * ∑ k ∈ Finset.range (N - s - 1), θ ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hgt : s - 2 < s - 1 + k := by omega
    have hsub : s - 1 + k - (s - 1) = k := by omega
    simp only [hgt, hsub, ↓reduceIte]; ring
  rw [hbody]
  have hgeom_val : (∑ k ∈ Finset.range (N - s - 1), θ ^ k) * (1 - θ) = 1 - θ ^ (N - s - 1) := by
    have hg := geom_sum_mul θ (N - s - 1)
    have hsub : θ - 1 = -(1 - θ) := by ring
    rw [hsub] at hg; linarith
  rw [div_mul_eq_mul_div, div_eq_div_iff hc (mul_ne_zero h1θ.ne' hc)]
  calc (1 - (1 - θ) ^ (s - 1)) * (∑ k ∈ Finset.range (N - s - 1), θ ^ k) * ((1 - θ) * c)
      = (1 - (1 - θ) ^ (s - 1)) * ((∑ k ∈ Finset.range (N - s - 1), θ ^ k) * (1 - θ)) * c := by
        ring
    _ = (1 - (1 - θ) ^ (s - 1)) * (1 - θ ^ (N - s - 1)) * c := by rw [hgeom_val]
    _ = (1 - θ ^ (N - s - 1)) * (1 - (1 - θ) ^ (s - 1)) * c := by ring

/-- Block Green/renewal equation for excursion occupation weights:
$v(y) = \mathbf{1}_{y = s - 2} + \sum_{x} v(x) P_{\mathrm{int}}(\theta)_{x, y}$. -/
theorem runsVisitWeight_renewal {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (y : Fin (N - 2)) :
    runsVisitWeight N s θ y =
      (if y = runsEntryIdx N s hN hs2 then 1 else 0) +
        ∑ x : Fin (N - 2), runsVisitWeight N s θ x * runsInternalMatrix N s θ x y := by
  have hy_ltN : y.val < N - 2 := y.isLt
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  set c := θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2)
  have hc : c ≠ 0 := (runs_common_denom_pos N s hθ0 hθ1).ne'
  have hsum_split : (∑ x : Fin (N - 2), runsVisitWeight N s θ x * runsInternalMatrix N s θ x y) =
      (1 - θ) * (∑ x : Fin (N - 2),
        if runsTransition N s x false = .inl y then runsVisitWeight N s θ x else 0) +
      θ * (∑ x : Fin (N - 2),
        if runsTransition N s x true = .inl y then runsVisitWeight N s θ x else 0) := by
    simp only [runsInternalMatrix_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
      (Finset.sum_congr rfl fun x _ ↦ ?_) <;> (split_ifs <;> ring)
  rw [hsum_split]
  by_cases hy_eq : y.val = s - 2
  · have hy_ent : y = runsEntryIdx N s hN hs2 := Fin.ext hy_eq
    have hnoF : ∀ x : Fin (N - 2), ¬ runsTransition N s x false = .inl y := by
      intro x; have hx := x.isLt; simp only [runsTransition_false]
      split_ifs <;> simp [Fin.ext_iff] <;> omega
    have hnoT : ∀ x : Fin (N - 2), ¬ runsTransition N s x true = .inl y := by
      intro x; have hx := x.isLt; simp only [runsTransition_true]
      split_ifs <;> simp [Fin.ext_iff] <;> omega
    simp only [hnoF, hnoT, ↓reduceIte, Finset.sum_const_zero, mul_zero, add_zero]
    rw [hy_ent]; simp [runsVisitWeight]
  · have hy_ne : y ≠ runsEntryIdx N s hN hs2 := fun h ↦ hy_eq (congrArg Fin.val h)
    simp only [hy_ne, ↓reduceIte, zero_add]
    by_cases hy_gt : s - 2 < y.val
    · have hnoF : ∀ x : Fin (N - 2), ¬ runsTransition N s x false = .inl y := by
        intro x; have hx := x.isLt; simp only [runsTransition_false]
        split_ifs <;> simp [Fin.ext_iff] <;> omega
      simp only [hnoF, ↓reduceIte, Finset.sum_const_zero, mul_zero, zero_add]
      by_cases hy_first : y.val = s - 1
      · have hiff : ∀ x : Fin (N - 2),
            (runsTransition N s x true = .inl y) ↔ x.val ≤ s - 2 := by
          intro x; have hx := x.isLt; simp only [runsTransition_true]
          split_ifs <;> simp [Fin.ext_iff] <;> omega
        simp_rw [hiff]; rw [sum_runsVisitWeight_le_entry hN hs1 hs2 hθ0 hθ1]
        have hne1 : s - 1 ≠ s - 2 := by omega
        have hgt1 : s - 2 < s - 1 := by omega
        simp only [runsVisitWeight, hy_first, hne1, hgt1, ↓reduceIte, Nat.sub_self, pow_zero,
          one_mul]
        rw [mul_div_assoc', div_eq_div_iff hc (mul_ne_zero hθ0.ne' hc)]; dsimp [c]; ring
      · have hy_ge2 : s ≤ y.val := by omega
        set pred : Fin (N - 2) := ⟨y.val - 1, by omega⟩
        have hiff : ∀ x : Fin (N - 2),
            (runsTransition N s x true = .inl y) ↔ x = pred := by
          intro x; have hx := x.isLt; simp only [runsTransition_true]
          split_ifs <;> simp [Fin.ext_iff, pred] <;> omega
        simp_rw [hiff]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hp_ne : pred.val ≠ s - 2 := by simp only [pred]; omega
        have hp_gt : s - 2 < pred.val := by simp only [pred]; omega
        simp only [runsVisitWeight, hy_eq, hy_gt, hp_ne, hp_gt, ↓reduceIte]
        have hexp : y.val - (s - 1) = (pred.val - (s - 1)) + 1 := by simp only [pred]; omega
        rw [hexp, pow_succ']; ring
    · have hy_lt : y.val < s - 2 := by omega
      have hnoT : ∀ x : Fin (N - 2), ¬ runsTransition N s x true = .inl y := by
        intro x; have hx := x.isLt; simp only [runsTransition_true]
        split_ifs <;> simp [Fin.ext_iff] <;> omega
      simp only [hnoT, ↓reduceIte, Finset.sum_const_zero, mul_zero, add_zero]
      by_cases hy_first : y.val + 1 = s - 2
      · have hiff : ∀ x : Fin (N - 2),
            (runsTransition N s x false = .inl y) ↔ s - 2 ≤ x.val := by
          intro x; have hx := x.isLt; simp only [runsTransition_false]
          split_ifs <;> simp [Fin.ext_iff] <;> omega
        simp_rw [hiff]
        have hcompl : (∑ x : Fin (N - 2),
            if s - 2 ≤ x.val then runsVisitWeight N s θ x else 0) =
            1 + ∑ x : Fin (N - 2),
              if s - 2 < x.val then runsVisitWeight N s θ x else 0 := by
          have hent : (⟨s - 2, by omega⟩ : Fin (N - 2)) ∈ Finset.univ := Finset.mem_univ _
          rw [← Finset.add_sum_erase Finset.univ
            (fun x : Fin (N - 2) ↦ if s - 2 ≤ x.val then runsVisitWeight N s θ x else 0) hent]
          rw [← Finset.add_sum_erase Finset.univ
            (fun x : Fin (N - 2) ↦ if s - 2 < x.val then runsVisitWeight N s θ x else 0) hent]
          simp only [runsVisitWeight, le_rfl, ↓reduceIte, lt_irrefl, zero_add]
          congr 1
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hne : x.val ≠ s - 2 := Fin.val_ne_of_ne (Finset.mem_erase.mp hx).1
          by_cases hgt : s - 2 < x.val
          · have hge : s - 2 ≤ x.val := hgt.le; simp [hge, hgt]
          · have hge : ¬ s - 2 ≤ x.val := by omega
            simp only [hge, hgt, ↓reduceIte]
        rw [hcompl, sum_runsVisitWeight_gt_entry hN hs1 hs2 hθ0 hθ1]
        have hsub : s - 3 - y.val = 0 := by omega
        have h1c := mul_ne_zero h1θ.ne' hc
        have hs_sub : s - 1 - 1 = s - 2 := by omega
        simp only [runsVisitWeight, hy_eq, hy_gt, ↓reduceIte, hsub, pow_zero, one_mul]
        rw [one_add_div h1c, mul_div_assoc', div_eq_div_iff hc h1c]; dsimp [c]
        rw [pow_sub_one_mul (show 1 ≤ N - s by omega), pow_sub_one_mul (show 1 ≤ s - 1 by omega),
          hs_sub]
        ring
      · have hy_le2 : y.val + 1 < s - 2 := by omega
        set succX : Fin (N - 2) := ⟨y.val + 1, by omega⟩
        have hiff : ∀ x : Fin (N - 2),
            (runsTransition N s x false = .inl y) ↔ x = succX := by
          intro x; have hx := x.isLt; simp only [runsTransition_false]
          split_ifs <;> simp [Fin.ext_iff, succX] <;> omega
        simp_rw [hiff]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hs_ne : succX.val ≠ s - 2 := by simp only [succX]; omega
        have hs_gt : ¬ s - 2 < succX.val := by simp only [succX]; omega
        simp only [runsVisitWeight, hy_eq, hy_gt, hs_ne, hs_gt, ↓reduceIte]
        have hexp : s - 3 - y.val = (s - 3 - succX.val) + 1 := by simp only [succX]; omega
        rw [hexp, pow_succ']; ring

/-- Single-step left exit probability from internal state $x \in \mathrm{Fin}(N - 2)$. -/
@[expose] noncomputable def runsLeftExitStepProb (N s : ℕ) (θ : ℝ) (x : Fin (N - 2)) : ℝ :=
  if runsTransition N s x false = .inr .exitLeft then 1 - θ else 0

lemma runsLeftExitStepProb_def (N s : ℕ) (θ : ℝ) (x : Fin (N - 2)) :
    runsLeftExitStepProb N s θ x =
      if runsTransition N s x false = .inr .exitLeft then 1 - θ else 0 :=
  rfl

/-- Single-step right exit probability from internal state $x \in \mathrm{Fin}(N - 2)$. -/
@[expose] noncomputable def runsRightExitStepProb (N s : ℕ) (θ : ℝ) (x : Fin (N - 2)) : ℝ :=
  if runsTransition N s x true = .inr .exitRight then θ else 0

lemma runsRightExitStepProb_def (N s : ℕ) (θ : ℝ) (x : Fin (N - 2)) :
    runsRightExitStepProb N s θ x =
      if runsTransition N s x true = .inr .exitRight then θ else 0 :=
  rfl

/-- Total left exit probability identity:
$\sum_{x \in \mathrm{Fin}(N - 2)} v(x) P_{\mathrm{exit}, L}(x) = p_1(\theta)$. -/
theorem sum_runsVisitWeight_mul_leftExit {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∑ x : Fin (N - 2), runsVisitWeight N s θ x * runsLeftExitStepProb N s θ x =
      runsExitLeftProb N s θ := by
  by_cases hs_eq : s = 2
  · subst hs_eq
    have hexit : ∀ x : Fin (N - 2), runsTransition N 2 x false = .inr .exitLeft := by
      intro x; simp only [runsTransition_false]; split_ifs with h1 h2 <;> simp_all
    simp only [runsLeftExitStepProb, hexit, ↓reduceIte, ← Finset.sum_mul]
    have hsplit : (∑ x : Fin (N - 2), runsVisitWeight N 2 θ x) =
        (∑ x : Fin (N - 2), if x.val ≤ 0 then runsVisitWeight N 2 θ x else 0) +
        (∑ x : Fin (N - 2), if 0 < x.val then runsVisitWeight N 2 θ x else 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx0 : x.val ≤ 0
      · have : ¬ 0 < x.val := (by omega); simp [hx0, this]
      · have : 0 < x.val := (by omega); simp [hx0, this]
    rw [hsplit, sum_runsVisitWeight_le_entry hN hs1 hs2 hθ0 hθ1,
      sum_runsVisitWeight_gt_entry hN hs1 hs2 hθ0 hθ1, runsExitLeftProb_eq_rational N 2 hθ0 hθ1]
    simp only [Nat.sub_self, pow_zero]
    have hden : θ ^ (N - 2 - 1) + 1 - θ ^ (N - 2 - 1) * 1 = 1 := by ring
    have h1θ : (1 - θ) ≠ 0 := (sub_pos.mpr hθ1).ne'
    rw [hden, pow_one, mul_one, mul_one, div_one, pow_sub_one_mul (show 1 ≤ N - 2 by omega)]
    field_simp [hθ0.ne', h1θ]; ring
  · have hs3 : 3 ≤ s := by omega
    have hiff : ∀ x : Fin (N - 2),
        (runsTransition N s x false = .inr .exitLeft) ↔ x = ⟨0, by omega⟩ := by
      intro x; have hx := x.isLt; simp only [runsTransition_false]
      split_ifs <;> simp [Fin.ext_iff] <;> omega
    simp only [runsLeftExitStepProb, hiff, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [runsExitLeftProb_eq_rational N s hθ0 hθ1]
    have hne0 : (0 : ℕ) ≠ s - 2 := by omega
    have hgt0 : ¬ s - 2 < 0 := by omega
    have hsub : s - 3 - 0 = s - 3 := Nat.sub_zero _
    have hs_sub : s - 2 - 1 = s - 3 := by omega
    simp only [runsVisitWeight, hne0, hgt0, ↓reduceIte, hsub]
    rw [← hs_sub, pow_sub_one_mul_right (show 1 ≤ s - 2 by omega)]; ring

/-- Total right exit probability identity:
$\sum_{x \in \mathrm{Fin}(N - 2)} v(x) P_{\mathrm{exit}, R}(x) = p_0(\theta)$. -/
theorem sum_runsVisitWeight_mul_rightExit {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∑ x : Fin (N - 2), runsVisitWeight N s θ x * runsRightExitStepProb N s θ x =
      runsExitRightProb N s θ := by
  by_cases hs_eq : s = N - 1
  · subst hs_eq
    have hexit : ∀ x : Fin (N - 2), runsTransition N (N - 1) x true = .inr .exitRight := by
      intro x; have hx := x.isLt; simp only [runsTransition_true]
      split_ifs <;> simp_all <;> omega
    simp only [runsRightExitStepProb, hexit, ↓reduceIte, ← Finset.sum_mul]
    have hsplit : (∑ x : Fin (N - 2), runsVisitWeight N (N - 1) θ x) =
        (∑ x : Fin (N - 2), if x.val ≤ N - 1 - 2 then runsVisitWeight N (N - 1) θ x else 0) +
        (∑ x : Fin (N - 2),
          if N - 1 - 2 < x.val then runsVisitWeight N (N - 1) θ x else 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x.val ≤ N - 1 - 2
      · have : ¬ N - 1 - 2 < x.val := (by omega); simp [hx, this]
      · have : N - 1 - 2 < x.val := (by omega); simp [hx, this]
    rw [hsplit, sum_runsVisitWeight_le_entry hN hs1 hs2 hθ0 hθ1,
      sum_runsVisitWeight_gt_entry hN hs1 hs2 hθ0 hθ1,
      runsExitRightProb_eq_rational N (N - 1) hθ0 hθ1]
    have hsub0 : N - (N - 1) - 1 = 0 := by omega
    have hsub1 : N - 1 - 1 = N - 2 := by omega
    have hsub2 : N - 1 - 2 = N - 3 := by omega
    rw [hsub0, hsub1, hsub2]; simp only [pow_zero]
    have hden : 1 + (1 - θ) ^ (N - 3) - 1 * (1 - θ) ^ (N - 3) = 1 := by ring
    have h1θ : (1 - θ) ≠ 0 := (sub_pos.mpr hθ1).ne'
    rw [hden, mul_one, div_one]; field_simp [hθ0.ne', h1θ]; ring
  · have hs_le : s ≤ N - 2 := by omega
    have hiff : ∀ x : Fin (N - 2),
        (runsTransition N s x true = .inr .exitRight) ↔ x = ⟨N - 3, by omega⟩ := by
      intro x; have hx := x.isLt; simp only [runsTransition_true]
      split_ifs <;> simp [Fin.ext_iff] <;> omega
    simp only [runsRightExitStepProb, hiff, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [runsExitRightProb_eq_rational N s hθ0 hθ1]
    have hne : N - 3 ≠ s - 2 := by omega
    have hgt : s - 2 < N - 3 := by omega
    have hexp : N - 3 - (s - 1) = N - s - 1 - 1 := by omega
    simp only [runsVisitWeight, hne, hgt, ↓reduceIte, hexp]
    rw [pow_sub_one_mul_right (show 1 ≤ N - s - 1 by omega)]; ring

/-- Expected holding/exit time $\mathbb{E}[T] = \sum_{x \in \mathrm{Fin}(N - 2)} v(x)$ of
$\mathrm{RUNS}(N, s)$ under $\mathrm{Bern}(\theta)$. -/
@[expose] noncomputable def runsExpectedExitTime (N s : ℕ) (θ : ℝ) : ℝ :=
  ∑ x : Fin (N - 2), runsVisitWeight N s θ x

lemma runsExpectedExitTime_def (N s : ℕ) (θ : ℝ) :
    runsExpectedExitTime N s θ = ∑ x : Fin (N - 2), runsVisitWeight N s θ x :=
  rfl

/-- For $\theta \in (0, 1)$, $\mathbb{E}[T] > 0$. -/
theorem runsExpectedExitTime_pos {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < runsExpectedExitTime N s θ := by
  rw [runsExpectedExitTime_def]
  exact Finset.sum_pos (fun x _ ↦ runsVisitWeight_pos hN hs1 hs2 hθ0 hθ1 x)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

private lemma runsExpectedExitTime_eq_rational {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s)
    (hs2 : s ≤ N - 1) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    runsExpectedExitTime N s θ =
      ((1 - θ ^ (N - s)) * (1 - (1 - θ) ^ (s - 1))) /
        (θ * (1 - θ) *
          (θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2))) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  set c := θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2)
  have hc : c ≠ 0 := (runs_common_denom_pos N s hθ0 hθ1).ne'
  rw [runsExpectedExitTime_def]
  have hsplit : (∑ x : Fin (N - 2), runsVisitWeight N s θ x) =
      (∑ x : Fin (N - 2), if x.val ≤ s - 2 then runsVisitWeight N s θ x else 0) +
      (∑ x : Fin (N - 2), if s - 2 < x.val then runsVisitWeight N s θ x else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : x.val ≤ s - 2
    · have hgt : ¬ s - 2 < x.val := (by omega); simp [h, hgt]
    · have hgt : s - 2 < x.val := (by omega); simp [h, hgt]
  rw [hsplit, sum_runsVisitWeight_le_entry hN hs1 hs2 hθ0 hθ1,
    sum_runsVisitWeight_gt_entry hN hs1 hs2 hθ0 hθ1]
  have hθc : θ * c ≠ 0 := mul_ne_zero hθ0.ne' hc
  have h1θc : (1 - θ) * c ≠ 0 := mul_ne_zero h1θ.ne' hc
  have hden : θ * (1 - θ) * c ≠ 0 := mul_ne_zero (mul_ne_zero hθ0.ne' h1θ.ne') hc
  rw [div_add_div _ _ hθc h1θc, div_eq_div_iff (mul_ne_zero hθc h1θc) hden]; dsimp [c]
  rw [pow_sub_one_mul (show 1 ≤ N - s by omega), pow_sub_one_mul (show 1 ≤ s - 1 by omega)]; ring

/-- Expected time $\mathbb{E}[T^1] = \sum_{m=1}^a \theta^{-m}$ to observe a run of $a$ consecutive
ones under $\mathrm{Bern}(\theta)$. -/
@[expose] noncomputable def runOnesExpectedTime (a : ℕ) (θ : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 a, (1 / θ ^ m)

/-- Expected time $\mathbb{E}[T^0] = \sum_{m=1}^b (1 - \theta)^{-m}$ to observe a run of $b$
consecutive zeros under $\mathrm{Bern}(\theta)$. -/
@[expose] noncomputable def runZerosExpectedTime (b : ℕ) (θ : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 b, (1 / (1 - θ) ^ m)

private lemma runOnesExpectedTime_eq_rational {a : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    runOnesExpectedTime a θ = (1 - θ ^ a) / (θ ^ a * (1 - θ)) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  induction a with
  | zero => simp [runOnesExpectedTime]
  | succ a ih =>
    have hsplit : Finset.Icc 1 (a + 1) = insert (a + 1) (Finset.Icc 1 a) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [runOnesExpectedTime, hsplit, Finset.sum_insert (by simp)]
    change 1 / θ ^ (a + 1) + runOnesExpectedTime a θ =
      (1 - θ ^ (a + 1)) / (θ ^ (a + 1) * (1 - θ))
    rw [ih]
    have ha : θ ^ a ≠ 0 := (pow_pos hθ0 a).ne'
    have ha1 : θ ^ (a + 1) ≠ 0 := (pow_pos hθ0 (a + 1)).ne'
    have hd1 : θ ^ a * (1 - θ) ≠ 0 := mul_ne_zero ha h1θ.ne'
    have hd2 : θ ^ (a + 1) * (1 - θ) ≠ 0 := mul_ne_zero ha1 h1θ.ne'
    rw [div_add_div _ _ ha1 hd1, div_eq_div_iff (mul_ne_zero ha1 hd1) hd2, pow_succ']; ring

private lemma runZerosExpectedTime_eq_rational {b : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    runZerosExpectedTime b θ = (1 - (1 - θ) ^ b) / ((1 - θ) ^ b * θ) := by
  have h := runOnesExpectedTime_eq_rational (a := b) (sub_pos.mpr hθ1) (by linarith)
  simpa [runZerosExpectedTime, runOnesExpectedTime] using h

lemma runOnesExpectedTime_nonneg (a : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) :
    0 ≤ runOnesExpectedTime a θ :=
  Finset.sum_nonneg fun m _ ↦ div_nonneg zero_le_one (pow_nonneg hθ0 m)

lemma runZerosExpectedTime_nonneg (b : ℕ) {θ : ℝ} (hθ1 : θ ≤ 1) :
    0 ≤ runZerosExpectedTime b θ :=
  runOnesExpectedTime_nonneg b (sub_nonneg.mpr hθ1)

/-- Exact identity $\mathbb{E}[T] = p_0(\theta)\,\mathbb{E}[T^1]$ (`eq:534`). -/
theorem runsExpectedExitTime_eq_right_mul {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    runsExpectedExitTime N s θ = runsExitRightProb N s θ * runOnesExpectedTime (N - s) θ := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hC : θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2) ≠ 0 :=
    (runs_common_denom_pos N s hθ0 hθ1).ne'
  have hA1 : θ ^ (N - s) ≠ 0 := (pow_pos hθ0 _).ne'
  rw [runsExpectedExitTime_eq_rational hN hs1 hs2 hθ0 hθ1,
    runsExitRightProb_eq_rational N s hθ0 hθ1,
    runOnesExpectedTime_eq_rational hθ0 hθ1, div_mul_div_comm]
  have hden1 : θ * (1 - θ) *
      (θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hθ0.ne' h1θ.ne') hC
  have hden2 : (θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2)) *
      (θ ^ (N - s) * (1 - θ)) ≠ 0 :=
    mul_ne_zero hC (mul_ne_zero hA1 h1θ.ne')
  rw [div_eq_div_iff hden1 hden2, pow_sub_one_mul (show 1 ≤ N - s by omega)]; ring

/-- Exact identity $\mathbb{E}[T] = p_1(\theta)\,\mathbb{E}[T^0]$ (`eq:535`). -/
theorem runsExpectedExitTime_eq_left_mul {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    runsExpectedExitTime N s θ = runsExitLeftProb N s θ * runZerosExpectedTime (s - 1) θ := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hC : θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2) ≠ 0 :=
    (runs_common_denom_pos N s hθ0 hθ1).ne'
  have hB1 : (1 - θ) ^ (s - 1) ≠ 0 := (pow_pos h1θ _).ne'
  rw [runsExpectedExitTime_eq_rational hN hs1 hs2 hθ0 hθ1,
    runsExitLeftProb_eq_rational N s hθ0 hθ1,
    runZerosExpectedTime_eq_rational hθ0 hθ1, div_mul_div_comm]
  have hden1 : θ * (1 - θ) *
      (θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hθ0.ne' h1θ.ne') hC
  have hden2 : (θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2)) *
      ((1 - θ) ^ (s - 1) * θ) ≠ 0 :=
    mul_ne_zero hC (mul_ne_zero hB1 hθ0.ne')
  have hs_sub : s - 1 - 1 = s - 2 := by omega
  rw [div_eq_div_iff hden1 hden2, pow_sub_one_mul (show 1 ≤ s - 1 by omega), hs_sub]; ring

/-- Upper bound $\mathbb{E}[T] \le \mathbb{E}[T^1]$ (`eq:Ti1UB`). -/
theorem runsExpectedExitTime_le_ones {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    runsExpectedExitTime N s θ ≤ runOnesExpectedTime (N - s) θ := by
  rw [runsExpectedExitTime_eq_right_mul hN hs1 hs2 hθ0 hθ1]
  simpa using mul_le_mul_of_nonneg_right (runsExitRightProb_lt_one hN hs1 hs2 hθ0 hθ1).le
    (runOnesExpectedTime_nonneg (N - s) hθ0.le)

/-- Upper bound $\mathbb{E}[T] \le \mathbb{E}[T^0]$ (`eq:Ti0UB`). -/
theorem runsExpectedExitTime_le_zeros {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    runsExpectedExitTime N s θ ≤ runZerosExpectedTime (s - 1) θ := by
  rw [runsExpectedExitTime_eq_left_mul hN hs1 hs2 hθ0 hθ1]
  simpa using mul_le_mul_of_nonneg_right (runsExitLeftProb_lt_one hN hs1 hs2 hθ0 hθ1).le
    (runZerosExpectedTime_nonneg (s - 1) hθ1.le)

/-- Monotonicity of $\mathbb{E}[T^1]$ in the run length $a$ (`eq:onebound`). -/
theorem runOnesExpectedTime_mono {a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) {θ : ℝ} (hθ0 : 0 ≤ θ) :
    runOnesExpectedTime a₁ θ ≤ runOnesExpectedTime a₂ θ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right ha) fun m _ _ ↦
    div_nonneg zero_le_one (pow_nonneg hθ0 m)

/-- Monotonicity of $\mathbb{E}[T^0]$ in the run length $b$ (`eq:zerobound`). -/
theorem runZerosExpectedTime_mono {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) {θ : ℝ} (hθ1 : θ ≤ 1) :
    runZerosExpectedTime b₁ θ ≤ runZerosExpectedTime b₂ θ :=
  runOnesExpectedTime_mono hb (sub_nonneg.mpr hθ1)

/-! ### 5. Coupling Monotonicity (`lem:monotone` / Lemma 5 in Appendix A) -/

/-- Auxiliary accumulator for `runsDecidePrefix`. -/
@[expose] def runsDecideAux (a b ones zeros : ℕ) : List Bool → Option RunsOutcome
  | [] => none
  | true :: rest =>
    if a ≤ ones + 1 then some .exitRight
    else runsDecideAux a b (ones + 1) 0 rest
  | false :: rest =>
    if b ≤ zeros + 1 then some .exitLeft
    else runsDecideAux a b 0 (zeros + 1) rest

/-- Deterministic run-threshold decision function on a finite prefix `bits : List Bool`:
returns `some .exitRight` if a run of $a$ consecutive `true`s occurs before a run of $b$
consecutive `false`s, `some .exitLeft` if a run of $b$ consecutive `false`s occurs first, and
`none` if neither threshold is reached within `bits`. -/
@[expose] def runsDecidePrefix (a b : ℕ) (bits : List Bool) : Option RunsOutcome :=
  runsDecideAux a b 0 0 bits

/-- Iterating the internal transition `runsTransition N s` along `bits : List Bool` from state
`x : Fin (N - 2)`, stopping immediately upon reaching an exit outcome. -/
@[expose] def runsRunBits (N s : ℕ) (x : Fin (N - 2)) :
    List Bool → Fin (N - 2) ⊕ RunsOutcome
  | [] => .inl x
  | bit :: rest =>
    match runsTransition N s x bit with
    | .inl y => runsRunBits N s y rest
    | .inr out => .inr out

private lemma runsDecideAux_eq_runsRunBits {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s)
    (hs2 : s ≤ N - 1) :
    ∀ (bits : List Bool) (ones zeros : ℕ), ones < N - s → zeros < s - 1 →
      ones = 0 ∨ zeros = 0 →
      ∀ (hidx : s - 2 + ones - zeros < N - 2),
      let idx : Fin (N - 2) := ⟨s - 2 + ones - zeros, hidx⟩
      (∀ out : RunsOutcome,
        runsDecideAux (N - s) (s - 1) ones zeros bits = some out ↔
          runsRunBits N s idx bits = .inr out) ∧
      (runsDecideAux (N - s) (s - 1) ones zeros bits = none ↔
        ∃ y : Fin (N - 2), runsRunBits N s idx bits = .inl y) := by
  have hsN : s < N := by omega
  intro bits
  induction bits with
  | nil => intro ones zeros _ _ _ _; simp [runsDecideAux, runsRunBits]
  | cons bit rest ih =>
    intro ones zeros hones hzeros horth hidx
    dsimp only
    cases bit
    · simp only [runsDecideAux, runsRunBits, runsTransition_false]
      rcases horth with rfl | rfl
      · have := hzeros
        have hm_le : (s - 2 + 0 - zeros) + 2 ≤ s := by omega
        simp only [hm_le, ↓reduceDIte]
        by_cases hb : s - 1 ≤ zeros + 1
        · have hnot1 : ¬ 1 ≤ s - 2 + 0 - zeros := by omega
          simp only [hb, ↓reduceIte, hnot1, ↓reduceDIte]
          exact ⟨fun out ↦ by cases out <;> simp, by simp⟩
        · have h1 : 1 ≤ s - 2 + 0 - zeros := by omega
          simp only [hb, ↓reduceIte, h1, ↓reduceDIte]
          have hstep := ih 0 (zeros + 1) (by omega) (by omega) (Or.inl rfl) (by omega)
          have hidx_eq : (⟨s - 2 + 0 - (zeros + 1), by omega⟩ : Fin (N - 2)) =
              ⟨s - 2 + 0 - zeros - 1, by omega⟩ := by ext; simp; omega
          rw [hidx_eq] at hstep; exact hstep
      · by_cases hones0 : ones = 0
        · subst hones0
          have hm_le : (s - 2 + 0 - 0) + 2 ≤ s := by omega
          simp only [hm_le, ↓reduceDIte]
          by_cases hb : s - 1 ≤ 0 + 1
          · have hnot1 : ¬ 1 ≤ s - 2 + 0 - 0 := by omega
            simp only [hb, ↓reduceIte, hnot1, ↓reduceDIte]
            exact ⟨fun out ↦ by cases out <;> simp, by simp⟩
          · have h1 : 1 ≤ s - 2 + 0 - 0 := by omega
            simp only [hb, ↓reduceIte, h1, ↓reduceDIte]
            have hstep := ih 0 1 (by omega) (by omega) (Or.inl rfl) (by omega)
            have hidx_eq : (⟨s - 2 + 0 - 1, by omega⟩ : Fin (N - 2)) =
                ⟨s - 2 + 0 - 0 - 1, by omega⟩ := by ext; simp
            rw [hidx_eq] at hstep; exact hstep
        · have hm_not_le : ¬ (s - 2 + ones - 0) + 2 ≤ s := by omega
          simp only [hm_not_le, ↓reduceDIte]
          by_cases hb : s - 1 ≤ 0 + 1
          · have hnot3 : ¬ 3 ≤ s := by omega
            simp only [hb, ↓reduceIte, hnot3, ↓reduceDIte]
            exact ⟨fun out ↦ by cases out <;> simp, by simp⟩
          · have h3 : 3 ≤ s := by omega
            simp only [hb, ↓reduceIte, h3, ↓reduceDIte]
            have hstep := ih 0 1 (by omega) (by omega) (Or.inl rfl) (by omega)
            have hidx_eq : (⟨s - 2 + 0 - 1, by omega⟩ : Fin (N - 2)) =
                ⟨s - 3, by omega⟩ := by ext; simp; omega
            rw [hidx_eq] at hstep; exact hstep
    · simp only [runsDecideAux, runsRunBits, runsTransition_true]
      rcases horth with rfl | rfl
      · by_cases hzeros0 : zeros = 0
        · subst hzeros0
          have hm_ge : s ≤ (s - 2 + 0 - 0) + 2 := by omega
          simp only [hm_ge, ↓reduceIte]
          by_cases ha : N - s ≤ 0 + 1
          · have hnotN : ¬ (s - 2 + 0 - 0) + 3 < N := by omega
            simp only [ha, ↓reduceIte, hnotN, ↓reduceDIte]
            exact ⟨fun out ↦ by cases out <;> simp, by simp⟩
          · have hltN : (s - 2 + 0 - 0) + 3 < N := by omega
            simp only [ha, ↓reduceIte, hltN, ↓reduceDIte]
            have hstep := ih 1 0 (by omega) (by omega) (Or.inr rfl) (by omega)
            have hidx_eq : (⟨s - 2 + 1 - 0, by omega⟩ : Fin (N - 2)) =
                ⟨s - 2 + 0 - 0 + 1, by omega⟩ := by ext; simp
            rw [hidx_eq] at hstep; exact hstep
        · have hm_not_ge : ¬ s ≤ (s - 2 + 0 - zeros) + 2 := by omega
          simp only [hm_not_ge, ↓reduceIte]
          by_cases ha : N - s ≤ 0 + 1
          · have hnotN : ¬ s + 1 < N := by omega
            simp only [ha, ↓reduceIte, hnotN, ↓reduceDIte]
            exact ⟨fun out ↦ by cases out <;> simp, by simp⟩
          · have hltN : s + 1 < N := by omega
            simp only [ha, ↓reduceIte, hltN, ↓reduceDIte]
            have hstep := ih 1 0 (by omega) (by omega) (Or.inr rfl) (by omega)
            have hidx_eq : (⟨s - 2 + 1 - 0, by omega⟩ : Fin (N - 2)) =
                ⟨s - 1, by omega⟩ := by ext; simp; omega
            rw [hidx_eq] at hstep; exact hstep
      · have hm_ge : s ≤ (s - 2 + ones - 0) + 2 := by omega
        simp only [hm_ge, ↓reduceIte]
        by_cases ha : N - s ≤ ones + 1
        · have hnotN : ¬ (s - 2 + ones - 0) + 3 < N := by omega
          simp only [ha, ↓reduceIte, hnotN, ↓reduceDIte]
          exact ⟨fun out ↦ by cases out <;> simp, by simp⟩
        · have hltN : (s - 2 + ones - 0) + 3 < N := by omega
          simp only [ha, ↓reduceIte, hltN, ↓reduceDIte]
          have hstep := ih (ones + 1) 0 (by omega) (by omega) (Or.inr rfl) (by omega)
          have hidx_eq : (⟨s - 2 + (ones + 1) - 0, by omega⟩ : Fin (N - 2)) =
              ⟨s - 2 + ones - 0 + 1, by omega⟩ := by ext; simp; omega
          rw [hidx_eq] at hstep; exact hstep

/-- Exact correspondence between `runsDecidePrefix (N - s) (s - 1)` and running the FSM
`runsTransition N s` from `runsEntryIdx N s`. -/
theorem runsDecidePrefix_eq_some_iff_runsRunBits {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s)
    (hs2 : s ≤ N - 1) (bits : List Bool) (out : RunsOutcome) :
    runsDecidePrefix (N - s) (s - 1) bits = some out ↔
      runsRunBits N s (runsEntryIdx N s hN hs2) bits = .inr out := by
  have h := (runsDecideAux_eq_runsRunBits hN hs1 hs2 bits 0 0
    (by omega) (by omega) (Or.inl rfl) (by omega)).1 out
  have hent : (⟨s - 2 + 0 - 0, by omega⟩ : Fin (N - 2)) = runsEntryIdx N s hN hs2 := by ext; simp
  rw [hent] at h; exact h

private lemma runsDecideAux_mono {a b : ℕ} :
    ∀ {bits₁ bits₂ : List Bool}, List.Forall₂ (· ≤ ·) bits₁ bits₂ →
      ∀ {o₁ z₁ o₂ z₂ : ℕ}, o₁ ≤ o₂ → z₂ ≤ z₁ →
        (runsDecideAux a b o₂ z₂ bits₂ = some .exitLeft →
          runsDecideAux a b o₁ z₁ bits₁ = some .exitLeft) ∧
        (runsDecideAux a b o₁ z₁ bits₁ = some .exitRight →
          runsDecideAux a b o₂ z₂ bits₂ = some .exitRight) := by
  intro bits₁ bits₂ hrel
  induction hrel with
  | nil => intro o₁ z₁ o₂ z₂ _ _; simp [runsDecideAux]
  | cons hxy hrest ih =>
    rename_i x₁ x₂ xs₁ xs₂
    intro o₁ z₁ o₂ z₂ ho hz
    cases x₁ <;> cases x₂
    · simp only [runsDecideAux]
      by_cases hz₂ : b ≤ z₂ + 1
      · have hz₁ : b ≤ z₁ + 1 := (by omega); simp [hz₂, hz₁]
      · simp only [hz₂, ↓reduceIte]
        by_cases hz₁ : b ≤ z₁ + 1
        · simp [hz₁]
        · simp only [hz₁, ↓reduceIte]; exact ih le_rfl (by omega)
    · simp only [runsDecideAux]
      refine ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩
      · by_cases ha₂ : a ≤ o₂ + 1
        · simp [ha₂] at hL
        · simp only [ha₂, ↓reduceIte] at hL
          by_cases hz₁ : b ≤ z₁ + 1
          · simp [hz₁]
          · simp only [hz₁, ↓reduceIte]; exact (ih (by omega) (by omega)).1 hL
      · by_cases hz₁ : b ≤ z₁ + 1
        · simp [hz₁] at hR
        · simp only [hz₁, ↓reduceIte] at hR
          by_cases ha₂ : a ≤ o₂ + 1
          · simp [ha₂]
          · simp only [ha₂, ↓reduceIte]; exact (ih (by omega) (by omega)).2 hR
    · exact absurd (hxy rfl) Bool.noConfusion
    · simp only [runsDecideAux]
      by_cases ha₁ : a ≤ o₁ + 1
      · have ha₂ : a ≤ o₂ + 1 := (by omega); simp [ha₁, ha₂]
      · simp only [ha₁, ↓reduceIte]
        by_cases ha₂ : a ≤ o₂ + 1
        · simp [ha₂]
        · simp only [ha₂, ↓reduceIte]; exact ih (by omega) le_rfl

/-- Pointwise coupling monotonicity of `runsDecidePrefix` (`lem:monotone`): if `bits₁ ≤ bits₂`
coordinatewise (`false ≤ true`), then exiting left on `bits₂` implies exiting left on `bits₁`,
and exiting right on `bits₁` implies exiting right on `bits₂`. -/
theorem runsDecidePrefix_mono_of_forall₂ {a b : ℕ} (_ha : 1 ≤ a) (_hb : 1 ≤ b)
    {bits₁ bits₂ : List Bool} (hrel : List.Forall₂ (· ≤ ·) bits₁ bits₂) :
    (runsDecidePrefix a b bits₂ = some .exitLeft →
      runsDecidePrefix a b bits₁ = some .exitLeft) ∧
    (runsDecidePrefix a b bits₁ = some .exitRight →
      runsDecidePrefix a b bits₂ = some .exitRight) :=
  runsDecideAux_mono hrel le_rfl le_rfl

/-- Deterministic threshold realization $X_t^\theta = \mathbf{1}_{U_t \le \theta}$ of an
$M$-step uniform sequence $U : \mathrm{Fin}\, M \to \mathbb{R}$. -/
@[expose] noncomputable def bernRealization {M : ℕ} (θ : ℝ) (u : Fin M → ℝ) : List Bool :=
  List.ofFn fun t : Fin M ↦ decide (u t ≤ θ)

/-- For $p \le \theta$ and every $u \in \mathbb{R}^M$, the coupled Bernoulli realization satisfies
$X_t^p \le X_t^\theta$ at every time $t \in \mathrm{Fin}\, M$. -/
theorem bernRealization_forall₂_le {M : ℕ} {p θ : ℝ} (hpθ : p ≤ θ) (u : Fin M → ℝ) :
    List.Forall₂ (· ≤ ·) (bernRealization p u) (bernRealization θ u) := by
  rw [bernRealization, bernRealization, List.forall₂_iff_get]
  refine ⟨by simp, fun i hi1 hi2 ↦ ?_⟩
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  by_cases hup : u ⟨i, by simpa using hi1⟩ ≤ p
  · have huθ : u ⟨i, by simpa using hi1⟩ ≤ θ := hup.trans hpθ
    simp [hup, huθ]
  · simp [hup]

/-- Finite-horizon coupling theorem (`lem:monotone`): on the shared probability space
`u : Fin M → ℝ` of uniform thresholds $U_t$, increasing the Bernoulli parameter from $p$ to
$\theta \ge p$ shrinks the left-exit event (`exitLeft`) and enlarges the right-exit event
(`exitRight`). -/
theorem runsDecidePrefix_bernRealization_mono {M a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {p θ : ℝ} (hpθ : p ≤ θ) (u : Fin M → ℝ) :
    (runsDecidePrefix a b (bernRealization θ u) = some .exitLeft →
      runsDecidePrefix a b (bernRealization p u) = some .exitLeft) ∧
    (runsDecidePrefix a b (bernRealization p u) = some .exitRight →
      runsDecidePrefix a b (bernRealization θ u) = some .exitRight) :=
  runsDecidePrefix_mono_of_forall₂ ha hb (bernRealization_forall₂_le hpθ u)

/-- Right-exit probability $p_0(\theta) = \mathrm{runsExitRightProb}\, N\, s\, \theta$ is
monotone non-decreasing in $\theta \in (0, 1)$ (`lem:monotone`). -/
theorem runsExitRightProb_monotone {N s : ℕ} (_hN : 4 ≤ N) (hs1 : 2 ≤ s) (_hs2 : s ≤ N - 1)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ ≤ θ₂) (hθ₂ : θ₂ < 1) :
    runsExitRightProb N s θ₁ ≤ runsExitRightProb N s θ₂ := by
  have hθ₂0 : 0 < θ₂ := hθ₁.trans_le hθ₁₂
  have hθ₁1 : θ₁ < 1 := hθ₁₂.trans_lt hθ₂
  have h1θ₁ : 0 < 1 - θ₁ := sub_pos.mpr hθ₁1
  have h1θ₂ : 0 < 1 - θ₂ := sub_pos.mpr hθ₂
  have h1θ_le : 1 - θ₂ ≤ 1 - θ₁ := sub_le_sub_left hθ₁₂ 1
  have hnum_le : 1 - (1 - θ₁) ^ (s - 1) ≤ 1 - (1 - θ₂) ^ (s - 1) := by
    have := pow_le_pow_left₀ h1θ₂.le h1θ_le (s - 1); linarith
  have hnum2_nonneg : 0 ≤ 1 - (1 - θ₂) ^ (s - 1) := by
    have : (1 - θ₂) ^ (s - 1) ≤ 1 := pow_le_one₀ h1θ₂.le (by linarith); linarith
  have hden2_pos : 0 < 1 + (1 - θ₂) ^ (s - 2) / θ₂ ^ (N - s - 1) - (1 - θ₂) ^ (s - 2) := by
    have hpos := runsExitRightProb_pos _hN hs1 _hs2 hθ₂0 hθ₂; rw [runsExitRightProb_def] at hpos
    by_contra hle; push Not at hle
    have hnp := div_nonpos_of_nonneg_of_nonpos hnum2_nonneg hle; linarith
  have hden_le : 1 + (1 - θ₂) ^ (s - 2) / θ₂ ^ (N - s - 1) - (1 - θ₂) ^ (s - 2) ≤
      1 + (1 - θ₁) ^ (s - 2) / θ₁ ^ (N - s - 1) - (1 - θ₁) ^ (s - 2) := by
    have hB_le : (1 - θ₂) ^ (s - 2) ≤ (1 - θ₁) ^ (s - 2) :=
      pow_le_pow_left₀ h1θ₂.le h1θ_le (s - 2)
    have hinv_le : 1 / θ₂ ^ (N - s - 1) - 1 ≤ 1 / θ₁ ^ (N - s - 1) - 1 := by
      have := one_div_le_one_div_of_le (pow_pos hθ₁ _)
        (pow_le_pow_left₀ hθ₁.le hθ₁₂ (N - s - 1)); linarith
    have hinv_nonneg : 0 ≤ 1 / θ₂ ^ (N - s - 1) - 1 := by
      have : 1 ≤ 1 / θ₂ ^ (N - s - 1) :=
        one_le_one_div (pow_pos hθ₂0 (N - s - 1)) (pow_le_one₀ hθ₂0.le hθ₂.le)
      linarith
    have hprod := mul_le_mul hB_le hinv_le hinv_nonneg (pow_nonneg h1θ₁.le _)
    have hid1 : 1 + (1 - θ₁) ^ (s - 2) / θ₁ ^ (N - s - 1) - (1 - θ₁) ^ (s - 2) =
        1 + (1 - θ₁) ^ (s - 2) * (1 / θ₁ ^ (N - s - 1) - 1) := by ring
    have hid2 : 1 + (1 - θ₂) ^ (s - 2) / θ₂ ^ (N - s - 1) - (1 - θ₂) ^ (s - 2) =
        1 + (1 - θ₂) ^ (s - 2) * (1 / θ₂ ^ (N - s - 1) - 1) := by ring
    rw [hid1, hid2]; linarith
  rw [runsExitRightProb_def, runsExitRightProb_def]
  exact div_le_div₀ hnum2_nonneg hnum_le hden2_pos hden_le

/-- Left-exit probability $p_1(\theta) = \mathrm{runsExitLeftProb}\, N\, s\, \theta$ is
antitone in $\theta \in (0, 1)$ (`lem:monotone`). -/
theorem runsExitLeftProb_antitone {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ ≤ θ₂) (hθ₂ : θ₂ < 1) :
    runsExitLeftProb N s θ₂ ≤ runsExitLeftProb N s θ₁ := by
  have hsum1 := runsExitLeftProb_add_runsExitRightProb hN hs1 hs2 hθ₁ (hθ₁₂.trans_lt hθ₂)
  have hsum2 := runsExitLeftProb_add_runsExitRightProb hN hs1 hs2 (hθ₁.trans_le hθ₁₂) hθ₂
  have hmono := runsExitRightProb_monotone hN hs1 hs2 hθ₁ hθ₁₂ hθ₂; linarith

end Papers.arxiv_2206_09390
