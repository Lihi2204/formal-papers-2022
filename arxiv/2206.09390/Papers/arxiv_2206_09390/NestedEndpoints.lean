module

public import Papers.arxiv_2206_09390.NestedChain

/-!
# Endpoint Regimes and Global Uniform Quadratic Risk Bound

Proves the endpoint periodic-orbit risk bounds at $\theta \in \{0, 1\}$ (`line 168`) for the
$K$-block nested estimation procedure (`asymptoticRisk_nestedProcedure_zero`,
`asymptoticRisk_nestedProcedure_one`) and combines them with the interior and boundary-interval
bounds from `Papers.arxiv_2206_09390.NestedChain` to establish the global uniform bound
$R_\theta \le C(\varepsilon)/(K + 2)^2$ for all $\theta \in [0, 1]$ (`Appendix C`).

## Main declarations

* `Papers.arxiv_2206_09390.asymptoticRisk_nestedProcedure_zero`: endpoint bound at $\theta = 0$.
* `Papers.arxiv_2206_09390.asymptoticRisk_nestedProcedure_one`: endpoint bound at $\theta = 1$.
* `Papers.arxiv_2206_09390.nine_le_nestedRiskConst`: $9 \le C(\varepsilon)$ for
  $0 < \varepsilon < 1/2$.
* `Papers.arxiv_2206_09390.asymptoticRisk_nestedProcedure_le_all`: global uniform bound
  $R_\theta \le C(\varepsilon)/(K + 2)^2$ for all $\theta \in [0, 1]$.

## Source correspondence

`estimation_colt.tex` (`arXiv:2206.09390v1`):
* Section 1 (line 168): `asymptoticRisk_nestedProcedure_zero`,
  `asymptoticRisk_nestedProcedure_one`.
* Section 2 & Appendix C (`Theorem 1` / `thm:good_det`, lines 394 & 656–677):
  `asymptoticRisk_nestedProcedure_le_all`.
-/

public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2206_09390

/-! ### 1. Endpoint Regimes ($\theta \in \{0, 1\}$, Line 168) and Global Risk Bound -/

/-- Endpoint quadratic risk bound at $\theta = 0$ (`line 168`): on the all-zeros sequence,
`nestedProcedure` cycles periodically between blocks $0$ and $1$, yielding
$R_0 \le \frac{4}{(K + 2)^2}$. -/
theorem asymptoticRisk_nestedProcedure_zero {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1 / 2) :
    asymptoticRisk (nestedProcedure hK hε₀ hε₁) 0 ≤ 4 / ((K : ℝ) + 2) ^ 2 := by
  let proc := nestedProcedure hK hε₀ hε₁
  let e := Fintype.equivFin (NestedState K ε)
  let o : ℕ → Fin (Fintype.card (NestedState K ε)) :=
    fun t ↦ Nat.iterate (fun s ↦ proc.update s false) t proc.s_init
  have hcesaro : ∀ n : ℕ, cesaroRiskAt proc 0 n =
      (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n, (proc.est (o i) - 0) ^ 2 := by
    intro n; rw [cesaroRiskAt_def]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpow : ∀ (t : ℕ) (x : Fin (Fintype.card (NestedState K ε))),
        ((transitionMatrix proc.update 0 ^ t) x) =
          fun y ↦ if Nat.iterate (fun s ↦ proc.update s false) t x = y then 1 else 0 := by
      intro t; induction t with
      | zero => intro x; ext y; simp [pow_zero, Matrix.one_apply]; rfl
      | succ t iht =>
        intro x; ext y; rw [pow_succ', Matrix.mul_apply]
        simp_rw [transitionMatrix_apply, sub_zero]
        have hstep0 : ∀ z, (if proc.update x false = z then (1 : ℝ) else 0) +
            (if proc.update x true = z then (0 : ℝ) else 0) =
            if proc.update x false = z then 1 else 0 := fun z ↦ by split_ifs <;> ring
        simp_rw [hstep0]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (proc.update x false))]
        simp only [↓reduceIte, one_mul]
        have hrest : ∑ z ∈ Finset.univ.erase (proc.update x false),
            (if proc.update x false = z then (1 : ℝ) else 0) *
              ((transitionMatrix proc.update 0 ^ t) z y) = 0 :=
          Finset.sum_eq_zero fun z hz ↦ by
            have hne : proc.update x false ≠ z := (Finset.mem_erase.mp hz).1.symm
            simp [hne]
        rw [hrest, add_zero, iht, Function.iterate_succ_apply]
    rw [hpow i proc.s_init]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (o i))]
    simp only [o, ↓reduceIte, one_mul]
    have hrest : ∑ s ∈ Finset.univ.erase (o i),
        (if Nat.iterate (fun u ↦ proc.update u false) i proc.s_init = s then (1 : ℝ) else 0) *
          (proc.est s - 0) ^ 2 = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        have hne : o i ≠ s := (Finset.mem_erase.mp hs).1.symm
        simp [o, hne]
    rw [hrest, add_zero]
  have hblock_exit : ∀ (k : Fin K) (hk0 : k.val = 0),
      let N := blockLen K ε k; let s := blockInit K ε k
      Nat.iterate (fun u ↦ proc.update u false) (s - 1) (e (nestedEntry hK hε₀ hε₁ k)) =
        e (nestedEntry hK hε₀ hε₁ ⟨1, by omega⟩) ∧
      ∀ r < s - 1, (e.symm (Nat.iterate (fun u ↦ proc.update u false) r
        (e (nestedEntry hK hε₀ hε₁ k)))).1 = k := by
    intro k hk0 N s
    have hN : 4 ≤ N := le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ k)
    have hs1 : 2 ≤ s := blockInit_ge_two hK hε₀ hε₁ k
    have hs2 : s ≤ N - 1 := blockInit_le_sub_one hK hε₀ hε₁ k
    have hwalk : ∀ r ≤ s - 2,
        Nat.iterate (fun u ↦ proc.update u false) r (e (nestedEntry hK hε₀ hε₁ k)) =
          e ⟨k, ⟨s - 2 - r, by omega⟩⟩ := by
      intro r; induction r with
      | zero => intro _; rw [nestedEntry_def, runsEntryIdx_def]; rfl
      | succ r ih =>
        intro hr; rw [Function.iterate_succ_apply', ih (by omega)]
        dsimp only [proc]
        rw [nestedProcedure_update, Equiv.symm_apply_apply, nestedUpdate_def]
        congr 1
        have htr : runsTransition N s ⟨s - 2 - r, by omega⟩ false =
            Sum.inl ⟨s - 2 - (r + 1), by omega⟩ := by
          simp only [runsTransition_false]
          have h1 : (s - 2 - r) + 2 ≤ s := by omega
          have h2 : 1 ≤ s - 2 - r := by omega
          simp only [h1, ↓reduceDIte, h2]
          congr 1
        have htr' : runsTransition (blockLen K ε k) (blockInit K ε k) ⟨s - 2 - r, by omega⟩ false =
            Sum.inl ⟨s - 2 - (r + 1), by omega⟩ := htr
        rw [htr']
    refine ⟨?_, ?_⟩
    · have hs_eq : s - 1 = (s - 2) + 1 := by omega
      rw [hs_eq, Function.iterate_succ_apply', hwalk (s - 2) le_rfl]
      dsimp only [proc]
      rw [nestedProcedure_update, Equiv.symm_apply_apply, nestedUpdate_def]
      congr 1
      have htr : runsTransition N s ⟨s - 2 - (s - 2), by omega⟩ false =
          Sum.inr RunsOutcome.exitLeft := by
        simp only [runsTransition_false]
        have h1 : (s - 2 - (s - 2)) + 2 ≤ s := by omega
        have h2 : ¬ 1 ≤ s - 2 - (s - 2) := by omega
        simp only [h1, ↓reduceDIte, h2]
      have htr' : runsTransition (blockLen K ε k) (blockInit K ε k)
          ⟨s - 2 - (s - 2), by omega⟩ false = Sum.inr RunsOutcome.exitLeft := htr
      rw [htr']; simp [hk0]
    · intro r hr; rw [hwalk r (by omega), Equiv.symm_apply_apply]
  have hblock1_exit :
      let k1 : Fin K := ⟨1, by omega⟩
      let N := blockLen K ε k1; let s := blockInit K ε k1
      Nat.iterate (fun u ↦ proc.update u false) (s - 1) (e (nestedEntry hK hε₀ hε₁ k1)) =
        e (nestedEntry hK hε₀ hε₁ ⟨0, by omega⟩) ∧
      ∀ r < s - 1, (e.symm (Nat.iterate (fun u ↦ proc.update u false) r
        (e (nestedEntry hK hε₀ hε₁ k1)))).1 = k1 := by
    intro k1 N s
    have hN : 4 ≤ N := le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ k1)
    have hs1 : 2 ≤ s := blockInit_ge_two hK hε₀ hε₁ k1
    have hs2 : s ≤ N - 1 := blockInit_le_sub_one hK hε₀ hε₁ k1
    have hwalk : ∀ r ≤ s - 2,
        Nat.iterate (fun u ↦ proc.update u false) r (e (nestedEntry hK hε₀ hε₁ k1)) =
          e ⟨k1, ⟨s - 2 - r, by omega⟩⟩ := by
      intro r; induction r with
      | zero => intro _; rw [nestedEntry_def, runsEntryIdx_def]; rfl
      | succ r ih =>
        intro hr; rw [Function.iterate_succ_apply', ih (by omega)]
        dsimp only [proc]
        rw [nestedProcedure_update, Equiv.symm_apply_apply, nestedUpdate_def]
        congr 1
        have htr : runsTransition N s ⟨s - 2 - r, by omega⟩ false =
            Sum.inl ⟨s - 2 - (r + 1), by omega⟩ := by
          simp only [runsTransition_false]
          have h1 : (s - 2 - r) + 2 ≤ s := by omega
          have h2 : 1 ≤ s - 2 - r := by omega
          simp only [h1, ↓reduceDIte, h2]
          congr 1
        have htr' : runsTransition (blockLen K ε k1) (blockInit K ε k1)
            ⟨s - 2 - r, by omega⟩ false = Sum.inl ⟨s - 2 - (r + 1), by omega⟩ := htr
        rw [htr']
    refine ⟨?_, ?_⟩
    · have hs_eq : s - 1 = (s - 2) + 1 := by omega
      rw [hs_eq, Function.iterate_succ_apply', hwalk (s - 2) le_rfl]
      dsimp only [proc]
      rw [nestedProcedure_update, Equiv.symm_apply_apply, nestedUpdate_def]
      congr 1
      have htr : runsTransition N s ⟨s - 2 - (s - 2), by omega⟩ false =
          Sum.inr RunsOutcome.exitLeft := by
        simp only [runsTransition_false]
        have h1 : (s - 2 - (s - 2)) + 2 ≤ s := by omega
        have h2 : ¬ 1 ≤ s - 2 - (s - 2) := by omega
        simp only [h1, ↓reduceDIte, h2]
      have htr' : runsTransition (blockLen K ε k1) (blockInit K ε k1)
          ⟨s - 2 - (s - 2), by omega⟩ false = Sum.inr RunsOutcome.exitLeft := htr
      rw [htr']
      have hne0 : k1.val ≠ 0 := by dsimp [k1]; omega
      simp only [hne0, ↓reduceDIte, k1]
    · intro r hr; rw [hwalk r (by omega), Equiv.symm_apply_apply]
  let k0 : Fin K := ⟨0, by omega⟩
  let k1 : Fin K := ⟨1, by omega⟩
  let d0 := blockInit K ε k0 - 1
  let d1 := blockInit K ε k1 - 1
  let p := d0 + d1
  have hp_pos : 0 < p := by
    have := blockInit_ge_two hK hε₀ hε₁ k0; dsimp [p, d0]; omega
  have hs0 : proc.s_init = e (nestedEntry hK hε₀ hε₁ k0) := rfl
  have hper : ∀ t : ℕ, 0 ≤ t → o (t + p) = o t := by
    intro t _
    have hcycle0 : o p = o 0 := by
      dsimp [o, p]
      rw [hs0, add_comm d0 d1, Function.iterate_add_apply, (hblock_exit k0 rfl).1, hblock1_exit.1]
    dsimp [o] at hcycle0 ⊢
    rw [Function.iterate_add_apply, hcycle0]
  have hlim := tendsto_cesaro_periodic_orbit o (fun s ↦ (proc.est s - 0) ^ 2) hp_pos hper
  rw [← funext hcesaro] at hlim
  rw [asymptoticRisk_eq_of_tendsto proc 0 hlim]
  have hMpos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hterm_le : ∀ r ∈ Finset.range p, (proc.est (o (0 + r)) - 0) ^ 2 ≤ 4 / ((K : ℝ) + 2) ^ 2 := by
    intro r hr; rw [zero_add]
    have hrp : r < p := Finset.mem_range.mp hr
    have hblock_le1 : (e.symm (o r)).1.val ≤ 1 := by
      by_cases hrd0 : r < d0
      · have hbk := (hblock_exit k0 rfl).2 r hrd0
        dsimp [o]; rw [hs0, hbk]; simp [k0]
      · have hrd1 : r - d0 < d1 := by dsimp [p] at hrp; omega
        have hstep : o r = Nat.iterate (fun u ↦ proc.update u false) (r - d0)
            (e (nestedEntry hK hε₀ hε₁ k1)) := by
          dsimp [o]
          have hr_eq : r = (r - d0) + d0 := by omega
          rw [hr_eq, hs0, Function.iterate_add_apply, (hblock_exit k0 rfl).1]
          simp only [Nat.add_sub_cancel]; rfl
        rw [hstep, hblock1_exit.2 (r - d0) hrd1]
    have hest_le : proc.est (o r) ≤ 2 / ((K : ℝ) + 2) := by
      dsimp only [proc]
      rw [nestedProcedure_est, nestedEst_def, blockEst_def, div_le_div_iff₀ hMpos hMpos]
      have : ((e.symm (o r)).1.val : ℝ) ≤ (1 : ℕ) := Nat.cast_le.mpr hblock_le1
      push_cast at this
      nlinarith
    have hest_nn : 0 ≤ proc.est (o r) := proc.est_nonneg (o r)
    calc (proc.est (o r) - 0) ^ 2 = (proc.est (o r)) ^ 2 := by ring
      _ ≤ (2 / ((K : ℝ) + 2)) ^ 2 := pow_le_pow_left₀ hest_nn hest_le 2
      _ = 4 / ((K : ℝ) + 2) ^ 2 := by field_simp [hMpos.ne']; ring
  have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  calc (1 / (p : ℝ)) * ∑ r ∈ Finset.range p, (proc.est (o (0 + r)) - 0) ^ 2
      ≤ (1 / (p : ℝ)) * ∑ _r ∈ Finset.range p, (4 / ((K : ℝ) + 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
    _ = 4 / ((K : ℝ) + 2) ^ 2 := by
        simp [Finset.sum_const, Finset.card_range]; field_simp [hppos.ne']

/-- Endpoint quadratic risk bound at $\theta = 1$ (`line 168`): on the all-ones sequence,
`nestedProcedure` cycles periodically between blocks $K - 1$ and $K - 2$, yielding
$R_1 \le \frac{9}{(K + 2)^2}$. -/
theorem asymptoticRisk_nestedProcedure_one {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1 / 2) :
    asymptoticRisk (nestedProcedure hK hε₀ hε₁) 1 ≤ 9 / ((K : ℝ) + 2) ^ 2 := by
  let proc := nestedProcedure hK hε₀ hε₁
  let e := Fintype.equivFin (NestedState K ε)
  let o : ℕ → Fin (Fintype.card (NestedState K ε)) :=
    fun t ↦ Nat.iterate (fun s ↦ proc.update s true) t proc.s_init
  have hcesaro : ∀ n : ℕ, cesaroRiskAt proc 1 n =
      (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n, (proc.est (o i) - 1) ^ 2 := by
    intro n; rw [cesaroRiskAt_def]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpow : ∀ (t : ℕ) (x : Fin (Fintype.card (NestedState K ε))),
        ((transitionMatrix proc.update 1 ^ t) x) =
          fun y ↦ if Nat.iterate (fun s ↦ proc.update s true) t x = y then 1 else 0 := by
      intro t; induction t with
      | zero => intro x; ext y; simp [pow_zero, Matrix.one_apply]; rfl
      | succ t iht =>
        intro x; ext y; rw [pow_succ', Matrix.mul_apply]
        simp_rw [transitionMatrix_apply, sub_self]
        have hstep1 : ∀ z, (if proc.update x false = z then (0 : ℝ) else 0) +
            (if proc.update x true = z then (1 : ℝ) else 0) =
            if proc.update x true = z then 1 else 0 := fun z ↦ by split_ifs <;> ring
        simp_rw [hstep1]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (proc.update x true))]
        simp only [↓reduceIte, one_mul]
        have hrest : ∑ z ∈ Finset.univ.erase (proc.update x true),
            (if proc.update x true = z then (1 : ℝ) else 0) *
              ((transitionMatrix proc.update 1 ^ t) z y) = 0 :=
          Finset.sum_eq_zero fun z hz ↦ by
            have hne : proc.update x true ≠ z := (Finset.mem_erase.mp hz).1.symm
            simp [hne]
        rw [hrest, add_zero, iht, Function.iterate_succ_apply]
    rw [hpow i proc.s_init]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (o i))]
    simp only [o, ↓reduceIte, one_mul]
    have hrest : ∑ s ∈ Finset.univ.erase (o i),
        (if Nat.iterate (fun u ↦ proc.update u true) i proc.s_init = s then (1 : ℝ) else 0) *
          (proc.est s - 1) ^ 2 = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        have hne : o i ≠ s := (Finset.mem_erase.mp hs).1.symm
        simp [o, hne]
    rw [hrest, add_zero]
  have hblock_right_exit : ∀ (k : Fin K),
      Nat.iterate (fun u ↦ proc.update u true) (blockLen K ε k - blockInit K ε k)
        (e (nestedEntry hK hε₀ hε₁ k)) =
        (if hK1 : k.val + 1 = K then e (nestedEntry hK hε₀ hε₁ ⟨K - 2, by omega⟩)
         else e (nestedEntry hK hε₀ hε₁ ⟨k.val + 1, by omega⟩)) ∧
      ∀ r < blockLen K ε k - blockInit K ε k,
        (e.symm (Nat.iterate (fun u ↦ proc.update u true) r
          (e (nestedEntry hK hε₀ hε₁ k)))).1 = k := by
    intro k
    have hN : 4 ≤ blockLen K ε k :=
      le_trans (by decide : 4 ≤ 6) (blockLen_ge_nine hK hε₀ hε₁ k)
    have hs1 : 2 ≤ blockInit K ε k := blockInit_ge_two hK hε₀ hε₁ k
    have hs2 : blockInit K ε k ≤ blockLen K ε k - 1 := blockInit_le_sub_one hK hε₀ hε₁ k
    have hwalk : ∀ (r : ℕ) (hr : r ≤ blockLen K ε k - blockInit K ε k - 1),
        Nat.iterate (fun u ↦ proc.update u true) r (e (nestedEntry hK hε₀ hε₁ k)) =
          e ⟨k, ⟨blockInit K ε k - 2 + r, by have := hs1; have := hs2; omega⟩⟩ := by
      intro r; induction r with
      | zero => intro _; rw [nestedEntry_def, runsEntryIdx_def]; rfl
      | succ r ih =>
        intro hr; rw [Function.iterate_succ_apply', ih (by omega)]
        dsimp only [proc]
        rw [nestedProcedure_update, Equiv.symm_apply_apply, nestedUpdate_def]
        congr 1
        have htr : runsTransition (blockLen K ε k) (blockInit K ε k)
            ⟨blockInit K ε k - 2 + r, by omega⟩ true =
            Sum.inl ⟨blockInit K ε k - 2 + (r + 1), by omega⟩ := by
          simp only [runsTransition_true]
          have h1 : blockInit K ε k ≤ (blockInit K ε k - 2 + r) + 2 := by omega
          have h2 : (blockInit K ε k - 2 + r) + 3 < blockLen K ε k := by omega
          simp only [h1, ↓reduceIte, h2, ↓reduceDIte]
          congr 1
        rw [htr]
    refine ⟨?_, ?_⟩
    · have hNs_eq : blockLen K ε k - blockInit K ε k =
          (blockLen K ε k - blockInit K ε k - 1) + 1 := by omega
      rw [hNs_eq, Function.iterate_succ_apply', hwalk _ le_rfl]
      dsimp only [proc]
      rw [nestedProcedure_update, Equiv.symm_apply_apply, nestedUpdate_def]
      have htr : runsTransition (blockLen K ε k) (blockInit K ε k)
          ⟨blockInit K ε k - 2 + (blockLen K ε k - blockInit K ε k - 1), by omega⟩ true =
          Sum.inr RunsOutcome.exitRight := by
        simp only [runsTransition_true]
        have h1 : blockInit K ε k ≤
            (blockInit K ε k - 2 + (blockLen K ε k - blockInit K ε k - 1)) + 2 := by omega
        have h2 : ¬ (blockInit K ε k - 2 + (blockLen K ε k - blockInit K ε k - 1)) + 3 <
            blockLen K ε k := by omega
        simp only [h1, ↓reduceIte, h2, ↓reduceDIte]
      rw [htr]; split_ifs <;> rfl
    · intro r hr; rw [hwalk r (by omega), Equiv.symm_apply_apply]
  have hreach_top : ∀ m : ℕ, (hm : m < K) →
      ∃ T₀ : ℕ, o T₀ = e (nestedEntry hK hε₀ hε₁ ⟨m, hm⟩) := by
    intro m; induction m with
    | zero => intro _; exact ⟨0, rfl⟩
    | succ m ihm =>
      intro hm
      obtain ⟨T₀, hT₀⟩ := ihm (by omega)
      refine ⟨T₀ + (blockLen K ε ⟨m, by omega⟩ - blockInit K ε ⟨m, by omega⟩), ?_⟩
      dsimp [o] at hT₀ ⊢
      rw [add_comm, Function.iterate_add_apply, hT₀, (hblock_right_exit ⟨m, by omega⟩).1]
      have hne : m + 1 ≠ K := by omega
      simp [hne]
  obtain ⟨T₀, hT₀⟩ := hreach_top (K - 1) (by omega)
  let kL : Fin K := ⟨K - 1, by omega⟩
  let kL1 : Fin K := ⟨K - 2, by omega⟩
  let dL := blockLen K ε kL - blockInit K ε kL
  let dL1 := blockLen K ε kL1 - blockInit K ε kL1
  let p := dL + dL1
  have hp_pos : 0 < p := by
    have := blockInit_le_sub_one hK hε₀ hε₁ kL; have := blockLen_ge_nine hK hε₀ hε₁ kL
    dsimp [p, dL]; omega
  have hper : ∀ t : ℕ, T₀ ≤ t → o (t + p) = o t := by
    intro t ht
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    have hcycle : o (T₀ + p) = o T₀ := by
      dsimp [o, p] at hT₀ ⊢
      rw [add_comm T₀ (dL + dL1), add_comm dL dL1, Function.iterate_add_apply,
        Function.iterate_add_apply, hT₀, (hblock_right_exit kL).1]
      have h1 : kL.val + 1 = K := by dsimp [kL]; omega
      simp only [h1, ↓reduceDIte]
      change Nat.iterate (fun u ↦ proc.update u true) dL1 (e (nestedEntry hK hε₀ hε₁ kL1)) = _
      rw [(hblock_right_exit kL1).1]
      have h2 : ¬ kL1.val + 1 = K := by dsimp [kL1]; omega
      simp only [h2, ↓reduceDIte]
      have heqL : (⟨kL1.val + 1, by omega⟩ : Fin K) = kL := by ext; dsimp [kL1, kL]; omega
      rw [heqL]
    dsimp [o] at hcycle ⊢
    rw [show T₀ + u + p = u + (T₀ + p) by omega, Function.iterate_add_apply, hcycle,
      ← Function.iterate_add_apply, add_comm u T₀]
  have hlim := tendsto_cesaro_periodic_orbit o (fun s ↦ (proc.est s - 1) ^ 2) hp_pos hper
  rw [← funext hcesaro] at hlim
  rw [asymptoticRisk_eq_of_tendsto proc 1 hlim]
  have hMpos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hterm_le : ∀ r ∈ Finset.range p,
      (proc.est (o (T₀ + r)) - 1) ^ 2 ≤ 9 / ((K : ℝ) + 2) ^ 2 := by
    intro r hr; have hrp : r < p := Finset.mem_range.mp hr
    have hblock_ge : K - 2 ≤ (e.symm (o (T₀ + r))).1.val := by
      by_cases hrdL : r < dL
      · have hstep : o (T₀ + r) = Nat.iterate (fun u ↦ proc.update u true) r
            (e (nestedEntry hK hε₀ hε₁ kL)) := by
          dsimp [o] at hT₀ ⊢; rw [add_comm, Function.iterate_add_apply, hT₀]
        rw [hstep, (hblock_right_exit kL).2 r hrdL]; dsimp [kL]; omega
      · have hrdL1 : r - dL < dL1 := by dsimp [p] at hrp; omega
        have hstep : o (T₀ + r) = Nat.iterate (fun u ↦ proc.update u true) (r - dL)
            (e (nestedEntry hK hε₀ hε₁ kL1)) := by
          dsimp [o] at hT₀ ⊢
          rw [show T₀ + r = (r - dL) + (dL + T₀) by omega, Function.iterate_add_apply,
            Function.iterate_add_apply, hT₀, (hblock_right_exit kL).1]
          have h1 : kL.val + 1 = K := by dsimp [kL]; omega
          simp only [h1, ↓reduceDIte]; rfl
        rw [hstep, (hblock_right_exit kL1).2 (r - dL) hrdL1]
    have hest_ge : ((K : ℝ) - 1) / ((K : ℝ) + 2) ≤ proc.est (o (T₀ + r)) := by
      dsimp only [proc]
      rw [nestedProcedure_est, nestedEst_def, blockEst_def, div_le_div_iff₀ hMpos hMpos]
      have hcast : ((K - 2 : ℕ) : ℝ) = (K : ℝ) - 2 := Nat.cast_sub (by omega)
      have hle : ((K - 2 : ℕ) : ℝ) ≤ ((e.symm (o (T₀ + r))).1.val : ℝ) := Nat.cast_le.mpr hblock_ge
      nlinarith
    have hdiff_nn : 0 ≤ 1 - proc.est (o (T₀ + r)) := sub_nonneg.mpr (proc.est_le_one _)
    have hdiff_le : 1 - proc.est (o (T₀ + r)) ≤ 3 / ((K : ℝ) + 2) := by
      have : 1 - ((K : ℝ) - 1) / ((K : ℝ) + 2) = 3 / ((K : ℝ) + 2) := by
        field_simp [hMpos.ne']; ring
      linarith
    rw [show (proc.est (o (T₀ + r)) - 1) ^ 2 = (1 - proc.est (o (T₀ + r))) ^ 2 by ring]
    calc (1 - proc.est (o (T₀ + r))) ^ 2 ≤ (3 / ((K : ℝ) + 2)) ^ 2 :=
          pow_le_pow_left₀ hdiff_nn hdiff_le 2
      _ = 9 / ((K : ℝ) + 2) ^ 2 := by field_simp [hMpos.ne']; ring
  have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  calc (1 / (p : ℝ)) * ∑ r ∈ Finset.range p, (proc.est (o (T₀ + r)) - 1) ^ 2
      ≤ (1 / (p : ℝ)) * ∑ _r ∈ Finset.range p, (9 / ((K : ℝ) + 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
    _ = 9 / ((K : ℝ) + 2) ^ 2 := by
        simp [Finset.sum_const, Finset.card_range]; field_simp [hppos.ne']

lemma nine_le_nestedRiskConst {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    9 ≤ nestedRiskConst ε := by
  rw [nestedRiskConst_def]
  have h12ε : 0 < 1 - 2 * ε := by linarith
  have h2 : 4 ≤ 4 * (1 - ε) / (1 - 2 * ε) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos h12ε)]; nlinarith
  have h3 : 0 ≤ ε / (1 - 2 * ε) ^ 3 := by positivity
  linarith

/-- **Uniform quadratic risk upper bound across all $\theta \in [0, 1]$** (`Theorem 1` /
`thm:good_det` and `Appendix C`): for every $K \ge 3$, $0 < \varepsilon < 1/2$, and
$\theta \in [0, 1]$,
$$R_\theta(\mathrm{nestedProcedure}\, K\, \varepsilon) \le \frac{C(\varepsilon)}{(K + 2)^2}.$$ -/
theorem asymptoticRisk_nestedProcedure_le_all {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1 / 2) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    asymptoticRisk (nestedProcedure hK hε₀ hε₁) θ ≤
      nestedRiskConst ε / ((K : ℝ) + 2) ^ 2 := by
  have h9 := nine_le_nestedRiskConst hε₀ hε₁
  have hM2_pos : (0 : ℝ) < ((K : ℝ) + 2) ^ 2 := by positivity
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ₀
  · exact (asymptoticRisk_nestedProcedure_zero hK hε₀ hε₁).trans
      (div_le_div_of_nonneg_right (by linarith) hM2_pos.le)
  · rcases eq_or_lt_of_le hθ.2 with rfl | hθ₁
    · exact (asymptoticRisk_nestedProcedure_one hK hε₀ hε₁).trans
        (div_le_div_of_nonneg_right h9 hM2_pos.le)
    · by_cases hlo : θ ≤ 1 / ((K : ℝ) + 2)
      · exact asymptoticRisk_nestedProcedure_le_of_left_boundary hK hε₀ hε₁ hθ₀ hlo
      · push Not at hlo
        by_cases hhi : ((K : ℝ) + 1) / ((K : ℝ) + 2) ≤ θ
        · exact asymptoticRisk_nestedProcedure_le_of_right_boundary hK hε₀ hε₁ hhi hθ₁
        · push Not at hhi
          exact asymptoticRisk_nestedProcedure_le_of_interior hK hε₀ hε₁ hlo.le hhi.le

end Papers.arxiv_2206_09390
