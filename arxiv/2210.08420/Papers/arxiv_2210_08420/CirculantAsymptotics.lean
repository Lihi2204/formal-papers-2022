module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayaka Ishikawa, Sho Kubota, and Etsuo Segawa, "A convergence time of Grover walk on regular graph
to stationary state", arXiv:2210.08420 (v1, 2022), https://arxiv.org/abs/2210.08420.
Original paper copyright (c) 2022 Ayaka Ishikawa, Sho Kubota, and Etsuo Segawa, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Papers.arxiv_2210_08420.ConvergenceBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circulant Graph Examples and Asymptotic Convergence Speed

This module formalizes the circulant graph family, Table 1 comparison, and asymptotic corollary in
Section 3 (`lines 308–327`) of Ishikawa, Kubota, and Segawa (`arXiv:2210.08420v1`) using Mathlib's
canonical `SimpleGraph.circulantGraph` and `SimpleGraph.cycleGraph`:
1. The circulant graph `\Gamma^k(N)` (`circulantGraph`) on `Fin N` (`[NeZero N]`) with jump set
   `\{\pm 1, \dots, \pm k\} \pmod N` (`circulantJumps`).
2. Regularity (`2k`-regular when `2k < N`, and equal to the `(N - 1)`-regular complete graph
   `\top` when `N / 2 \le k`), connectedness for `k \ge 1`, and `C_{n+1} = \Gamma^1(n+1)`.
3. Asymptotic convergence-time bounds for `\theta \ge 0`:
   - `t_*(\theta) = O(\log N)` on the cycle graph `C_N` (`cycleGraph_convergenceTime_isBigO`),
   - `t_*(\theta) = O(N \log N)` on the complete graph `K_N`
     (`completeGraph_convergenceTime_isBigO`), and
   - **Corollary** (`circulantGraph_convergenceTime_isBigO`):
     `t_*(\theta) = O(N^\alpha \log N)` on `\Gamma^{k(N)}(N)` whenever `k(N) \in O(N^\alpha)`
     with `0 \le \alpha`.

## Main declarations

- `Papers.arxiv_2210_08420.circulantJumps`,
  `Papers.arxiv_2210_08420.circulantGraph`: circulant graph `\Gamma^k(N)` via
  `SimpleGraph.circulantGraph`.
- `Papers.arxiv_2210_08420.circulantGraph_isRegularOfDegree`,
  `Papers.arxiv_2210_08420.circulantGraph_eq_top_of_half_le`,
  `Papers.arxiv_2210_08420.circulantGraph_connected`: structural properties of `\Gamma^k(N)`.
- `Papers.arxiv_2210_08420.cycleGraph_convergenceTime_isBigO`,
  `Papers.arxiv_2210_08420.completeGraph_convergenceTime_isBigO`,
  `Papers.arxiv_2210_08420.circulantGraph_convergenceTime_isBigO`: Table 1 bounds and
  `O(N^\alpha \log N)` Corollary.
-/

@[expose] public section

namespace Papers.arxiv_2210_08420

section CirculantGraphs

/-- Positive jump set `\{1, \dots, k\} \subseteq \mathrm{Fin}\ N` generating the symmetric
circulant jumps `\{\pm 1, \dots, \pm k\} \pmod N`. -/
def circulantJumps (N k : ℕ) : Set (Fin N) :=
  {x : Fin N | 1 ≤ x.val ∧ x.val ≤ k}

@[simp]
theorem mem_circulantJumps (N k : ℕ) (x : Fin N) :
    x ∈ circulantJumps N k ↔ 1 ≤ x.val ∧ x.val ≤ k :=
  Iff.rfl

/-- Decidable membership in `circulantJumps N k`. -/
instance instDecidablePredCirculantJumps (N k : ℕ) :
    DecidablePred (· ∈ circulantJumps N k) :=
  fun x ↦ inferInstanceAs (Decidable (1 ≤ x.val ∧ x.val ≤ k))

/-- Circulant graph `\Gamma^k(N)` (`main.tex` line 308) on `Fin N = \{0, 1, \dots, N-1\}`,
defined via Mathlib's `SimpleGraph.circulantGraph (circulantJumps N k)`. -/
def circulantGraph (N k : ℕ) [NeZero N] : SimpleGraph (Fin N) :=
  SimpleGraph.circulantGraph (circulantJumps N k)

theorem circulantGraph_def (N k : ℕ) [NeZero N] :
    circulantGraph N k = SimpleGraph.circulantGraph (circulantJumps N k) :=
  rfl

/-- Decidable adjacency on `circulantGraph N k`. -/
instance instDecidableRelCirculantGraphAdj (N k : ℕ) [NeZero N] :
    DecidableRel (circulantGraph N k).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable
      (u ≠ v ∧ ((1 ≤ (u - v).val ∧ (u - v).val ≤ k) ∨ (1 ≤ (v - u).val ∧ (v - u).val ≤ k))))

theorem circulantGraph_adj {N k : ℕ} [NeZero N] {u v : Fin N} :
    (circulantGraph N k).Adj u v ↔
      u ≠ v ∧ ((1 ≤ (u - v).val ∧ (u - v).val ≤ k) ∨ (1 ≤ (v - u).val ∧ (v - u).val ≤ k)) := by
  simp [circulantGraph_def]

/-- When `2 * k < N`, the circulant graph `\Gamma^k(N)` is `2 * k`-regular. -/
theorem circulantGraph_isRegularOfDegree {N k : ℕ} [NeZero N] (hkN : 2 * k < N) :
    (circulantGraph N k).IsRegularOfDegree (2 * k) := by
  obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  subst hn
  intro u
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_fin (2 * k), eq_comm]
  refine Finset.card_bij
    (fun (i : Fin (2 * k)) _ ↦
      if hi : i.1 < k
      then u + (⟨i.1 + 1, by have := i.isLt; omega⟩ : Fin (n + 1))
      else u - (⟨i.1 - k + 1, by have := i.isLt; omega⟩ : Fin (n + 1)))
    ?_ ?_ ?_
  · intro i _
    rw [SimpleGraph.mem_neighborFinset, circulantGraph_adj]
    split_ifs with hi
    · set step : Fin (n + 1) := ⟨i.1 + 1, by have := i.isLt; omega⟩
      have hsub : (u + step) - u = step := add_sub_cancel_left u step
      have hne : u ≠ u + step := by
        intro h
        have hs0 : step = 0 := by rw [← add_sub_cancel_left u step, ← h, sub_self]
        have hv : step.val = 0 := congrArg Fin.val hs0
        dsimp only [step] at hv
        omega
      refine ⟨hne, Or.inr ⟨?_, ?_⟩⟩
      · rw [hsub]; dsimp only [step]; omega
      · rw [hsub]; dsimp only [step]; omega
    · set step : Fin (n + 1) := ⟨i.1 - k + 1, by have := i.isLt; omega⟩
      have hsub : u - (u - step) = step := sub_sub_cancel u step
      have hne : u ≠ u - step := by
        intro h
        have hs0 : step = 0 := by rw [← sub_sub_cancel u step, ← h, sub_self]
        have hv : step.val = 0 := congrArg Fin.val hs0
        dsimp only [step] at hv
        omega
      refine ⟨hne, Or.inl ⟨?_, ?_⟩⟩
      · rw [hsub]; dsimp only [step]; omega
      · rw [hsub]; dsimp only [step]; omega
  · intro i _ j _ hij
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    split_ifs at hij with hi hj hj
    · have hstep : (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) = ⟨j.1 + 1, by omega⟩ :=
        add_left_cancel hij
      have hv : i.1 + 1 = j.1 + 1 := congrArg Fin.val hstep
      exact Fin.ext (by omega)
    · set s₁ : Fin (n + 1) := ⟨i.1 + 1, by omega⟩
      set s₂ : Fin (n + 1) := ⟨j.1 - k + 1, by omega⟩
      have hsum : s₁ + s₂ = 0 := by
        calc s₁ + s₂ = (u + s₁) - (u - s₂) := by abel
          _ = 0 := sub_eq_zero.mpr hij
      have hv : (s₁ + s₂).val = 0 := congrArg Fin.val hsum
      rw [Fin.val_add] at hv
      have hlt : s₁.val + s₂.val < n + 1 := by dsimp only [s₁, s₂]; omega
      rw [Nat.mod_eq_of_lt hlt] at hv
      dsimp only [s₁, s₂] at hv
      omega
    · set s₁ : Fin (n + 1) := ⟨j.1 + 1, by omega⟩
      set s₂ : Fin (n + 1) := ⟨i.1 - k + 1, by omega⟩
      have hsum : s₁ + s₂ = 0 := by
        calc s₁ + s₂ = (u + s₁) - (u - s₂) := by abel
          _ = 0 := sub_eq_zero.mpr hij.symm
      have hv : (s₁ + s₂).val = 0 := congrArg Fin.val hsum
      rw [Fin.val_add] at hv
      have hlt : s₁.val + s₂.val < n + 1 := by dsimp only [s₁, s₂]; omega
      rw [Nat.mod_eq_of_lt hlt] at hv
      dsimp only [s₁, s₂] at hv
      omega
    · have hstep : (⟨i.1 - k + 1, by omega⟩ : Fin (n + 1)) = ⟨j.1 - k + 1, by omega⟩ :=
        sub_right_inj.mp hij
      have hv : i.1 - k + 1 = j.1 - k + 1 := congrArg Fin.val hstep
      exact Fin.ext (by omega)
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset, circulantGraph_adj] at hw
    rcases hw with ⟨_, ⟨h1, hk⟩ | ⟨h1, hk⟩⟩
    · refine ⟨⟨k + ((u - w).val - 1), by omega⟩, Finset.mem_univ _, ?_⟩
      have hnot : ¬ (k + ((u - w).val - 1) < k) := by omega
      simp only [hnot, ↓reduceDIte]
      have hstep : (⟨k + ((u - w).val - 1) - k + 1, by omega⟩ : Fin (n + 1)) = u - w :=
        Fin.ext (by dsimp; omega)
      rw [hstep, sub_sub_cancel]
    · refine ⟨⟨(w - u).val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      have hlt : (w - u).val - 1 < k := by omega
      simp only [hlt, ↓reduceDIte]
      have hstep : (⟨((w - u).val - 1) + 1, by omega⟩ : Fin (n + 1)) = w - u :=
        Fin.ext (by dsimp; omega)
      rw [hstep, add_sub_cancel]

/-- When `N \ge 2` and `N / 2 \le k`, `\Gamma^k(N)` equals the complete graph `\top` on `Fin N`. -/
theorem circulantGraph_eq_top_of_half_le {N k : ℕ} [NeZero N] (hN : 2 ≤ N) (hk : N / 2 ≤ k) :
    circulantGraph N k = ⊤ := by
  obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  subst hn
  ext u v
  rw [SimpleGraph.top_adj, circulantGraph_adj]
  refine ⟨fun h ↦ h.1, fun huv ↦ ⟨huv, ?_⟩⟩
  have hvu_ne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  have huv_ne : u - v ≠ 0 := sub_ne_zero.mpr huv
  have hvu_pos : 1 ≤ (v - u).val := Nat.pos_of_ne_zero (fun h ↦ hvu_ne (Fin.ext h))
  have huv_pos : 1 ≤ (u - v).val := Nat.pos_of_ne_zero (fun h ↦ huv_ne (Fin.ext h))
  have hsum_zero : (u - v) + (v - u) = 0 := by rw [sub_add_sub_cancel, sub_self]
  have hsum_val : (u - v).val + (v - u).val = n + 1 := by
    have hv := congrArg Fin.val hsum_zero
    rw [Fin.val_add, Fin.val_zero] at hv
    have hlt : (u - v).val + (v - u).val < 2 * (n + 1) := by omega
    rcases Nat.lt_or_ge ((u - v).val + (v - u).val) (n + 1) with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have h2 : (u - v).val + (v - u).val - (n + 1) < n + 1 := by omega
      rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h2] at hv
      omega
  rcases le_or_gt (v - u).val k with hdk | hkd
  · exact Or.inr ⟨hvu_pos, hdk⟩
  · exact Or.inl ⟨huv_pos, by omega⟩

/-- For every `N \ge 1` (`[NeZero N]`) and `k \ge 1`, `\Gamma^k(N)` is connected. -/
theorem circulantGraph_connected {N k : ℕ} [NeZero N] (hk : 1 ≤ k) :
    (circulantGraph N k).Connected := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  rcases eq_or_lt_of_le hN with hN1 | hN2
  · have : Subsingleton (Fin N) := ⟨fun u v ↦ Fin.ext (by have := u.isLt; have := v.isLt; omega)⟩
    have htop : circulantGraph N k = ⊤ := by
      ext u v
      have huv : u = v := Subsingleton.elim u v
      simp [huv]
    rw [htop]
    exact SimpleGraph.connected_top
  · let step : Fin N → Fin N := fun x ↦ ⟨(x.val + 1) % N, Nat.mod_lt _ (by omega)⟩
    have hadj_step : ∀ x : Fin N, (circulantGraph N k).Adj x (step x) := by
      intro x
      rw [circulantGraph_adj]
      have hx := x.isLt
      have hne : x ≠ step x := by
        intro h
        have hv : x.val = (x.val + 1) % N := congrArg Fin.val h
        rcases Nat.lt_or_ge (x.val + 1) N with hx1 | hx1
        · rw [Nat.mod_eq_of_lt hx1] at hv; omega
        · have hxN : x.val + 1 = N := by omega
          rw [hxN, Nat.mod_self] at hv
          omega
      have hsub_val : (step x - x).val = 1 := by
        rw [Fin.val_sub]
        dsimp only [step]
        rcases Nat.lt_or_ge (x.val + 1) N with hx1 | hx1
        · rw [Nat.mod_eq_of_lt hx1]
          have heq : (N - x.val) + (x.val + 1) = N + 1 := by omega
          rw [heq, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hN2]
        · have hxN : x.val + 1 = N := by omega
          rw [hxN, Nat.mod_self, add_zero]
          have heq : N - x.val = 1 := by omega
          rw [heq, Nat.mod_eq_of_lt hN2]
      refine ⟨hne, Or.inr ⟨by omega, by omega⟩⟩
    have hreach_iter : ∀ (d : ℕ) (x : Fin N),
        (circulantGraph N k).Reachable x (step^[d] x) ∧
          (step^[d] x).val = (x.val + d) % N := by
      intro d
      induction d with
      | zero =>
        intro x
        exact ⟨SimpleGraph.Reachable.refl x, (Nat.mod_eq_of_lt x.isLt).symm⟩
      | succ d ih =>
        intro x
        rw [Function.iterate_succ_apply']
        obtain ⟨hr, hv⟩ := ih x
        refine ⟨hr.trans (hadj_step _).reachable, ?_⟩
        dsimp only [step]
        rw [hv, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨hr, hv⟩ := hreach_iter (N - u.val + v.val) u
    have hveq : step^[N - u.val + v.val] u = v := by
      apply Fin.ext
      rw [hv]
      have hu := u.isLt
      have hsum : u.val + (N - u.val + v.val) = N + v.val := by omega
      rw [hsum, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt v.isLt]
    rwa [hveq] at hr

/-- Equality `C_{n+1} = \Gamma^1(n + 1)` on `Fin (n + 1)`. -/
theorem cycleGraph_succ_eq_circulantGraph (n : ℕ) :
    SimpleGraph.cycleGraph (n + 1) = circulantGraph (n + 1) 1 := by
  ext u v
  rw [SimpleGraph.cycleGraph_adj', circulantGraph_adj]
  rcases eq_or_ne u v with rfl | huv
  · simp
  · refine ⟨fun h ↦ ⟨huv, ?_⟩, fun h ↦ ?_⟩
    · rcases h with h1 | h1 <;> [left; right] <;> omega
    · rcases h.2 with h1 | h1 <;> [left; right] <;> omega

/-- Graph isomorphism between `SimpleGraph.cycleGraph (n + 1)` and `\Gamma^1(n + 1)`. -/
def cycleGraphIsoCirculantOne (n : ℕ) :
    SimpleGraph.cycleGraph (n + 1) ≃g circulantGraph (n + 1) 1 where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    rw [cycleGraph_succ_eq_circulantGraph n]
    intro u v
    rfl

end CirculantGraphs

section Asymptotics

/-- Elementary log lower bound `2 / (\kappa + 1) \le \log((\kappa + 1) / (\kappa - 1))` for all
`\kappa \ge 2`. -/
theorem two_div_add_one_le_log_ratio {κ : ℕ} (hκ : 2 ≤ κ) :
    (2 : ℝ) / ((κ : ℝ) + 1) ≤ Real.log (((κ : ℝ) + 1) / ((κ : ℝ) - 1)) := by
  have h2 : (2 : ℝ) ≤ (κ : ℝ) := Nat.ofNat_le_cast.mpr hκ
  have hexp : ((κ : ℝ) - 1) / ((κ : ℝ) + 1) ≤ Real.exp (-(2 : ℝ) / ((κ : ℝ) + 1)) := by
    have hlin : (-(2 : ℝ) / ((κ : ℝ) + 1)) + 1 = ((κ : ℝ) - 1) / ((κ : ℝ) + 1) := by
      field_simp
      ring
    linarith [Real.add_one_le_exp (-(2 : ℝ) / ((κ : ℝ) + 1))]
  have hpos : 0 < ((κ : ℝ) - 1) / ((κ : ℝ) + 1) := div_pos (by linarith) (by linarith)
  have hlog : Real.log (((κ : ℝ) - 1) / ((κ : ℝ) + 1)) ≤ -(2 : ℝ) / ((κ : ℝ) + 1) :=
    (Real.log_le_iff_le_exp hpos).mpr hexp
  have hinv : Real.log (((κ : ℝ) - 1) / ((κ : ℝ) + 1)) =
      -Real.log (((κ : ℝ) + 1) / ((κ : ℝ) - 1)) := by
    rw [← Real.log_inv, inv_div]
  rw [hinv] at hlog
  have hlog' : -Real.log (((κ : ℝ) + 1) / ((κ : ℝ) - 1)) ≤ -((2 : ℝ) / ((κ : ℝ) + 1)) := by
    simpa [neg_div] using hlog
  linarith

private lemma log_two_mul_sq_le_three_mul_log {N : ℕ} (hN : 2 ≤ N) :
    Real.log (2 * ((N : ℝ) * (N : ℝ))) ≤ 3 * Real.log (N : ℝ) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hlog2 : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN2
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by linarith) (by linarith)]
  linarith

private lemma isRegularOfDegree_of_eq_top {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (htop : H = ⊤) :
    H.IsRegularOfDegree (Fintype.card V - 1) := by
  classical
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hfin : H.neighborFinset v = Finset.univ.erase v := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, htop, SimpleGraph.top_adj, Finset.mem_erase,
      and_iff_left (Finset.mem_univ w), ne_comm]
  rw [hfin, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- Explicit logarithmic bound on the cycle graph `C_N` (`N \ge 3`):
`t_*(\theta) \le \left\lceil \frac{\log(4N) + \theta}{\log 3} \right\rceil`. -/
theorem cycleGraph_convergenceTime_le {N : ℕ} (hN : 3 ≤ N) {θ : ℝ} (hθ : 0 ≤ θ) :
    convergenceTime (SimpleGraph.cycleGraph N).toSerreGraph θ ≤
      Nat.ceil ((Real.log (4 * (N : ℝ)) + θ) / Real.log 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  have hreg : (SimpleGraph.cycleGraph (m + 3)).IsRegularOfDegree 2 :=
    fun v ↦ SimpleGraph.cycleGraph_degree_three_le
  have hconn : (SimpleGraph.cycleGraph (m + 3)).Connected :=
    SimpleGraph.connected_cycleGraph_add_one
  have hmain := (main_theorem_ofSimpleGraph (SimpleGraph.cycleGraph (m + 3)) hreg hconn le_rfl hθ).2
  rw [convergenceUpperReal_def, Fintype.card_fin] at hmain
  norm_num only [Nat.cast_ofNat] at hmain
  exact hmain

/-- Cycle graph asymptotic convergence speed (`main.tex` line 311 & Table 1):
for any `\theta \ge 0`, `t_*(\theta) = O(\log N)` as `N \to \infty` on `C_N`. -/
theorem cycleGraph_convergenceTime_isBigO {θ : ℝ} (hθ : 0 ≤ θ) :
    Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ ↦ (convergenceTime (SimpleGraph.cycleGraph N).toSerreGraph θ : ℝ))
      (fun N : ℕ ↦ Real.log (N : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨(3 + θ) / Real.log 3 + 1, Filter.eventually_atTop.mpr ⟨3, fun N hN ↦ ?_⟩⟩
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hlogN : Real.log 3 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN3
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog3_pos hlogN
  have hceil : (convergenceTime (SimpleGraph.cycleGraph N).toSerreGraph θ : ℝ) ≤
      (Nat.ceil ((Real.log (4 * (N : ℝ)) + θ) / Real.log 3) : ℝ) :=
    Nat.cast_le.mpr (cycleGraph_convergenceTime_le hN hθ)
  have hlog4 : Real.log (4 * (N : ℝ)) ≤ 3 * Real.log (N : ℝ) := by
    have hN2 : (9 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have h4N : 4 * (N : ℝ) ≤ (N : ℝ) ^ 3 := by nlinarith
    have hpow : Real.log (4 * (N : ℝ)) ≤ Real.log ((N : ℝ) ^ 3) :=
      Real.log_le_log (by positivity) h4N
    simpa [Real.log_pow] using hpow
  have hnonneg_num : 0 ≤ Real.log (4 * (N : ℝ)) + θ := by
    have : 0 ≤ Real.log (4 * (N : ℝ)) := Real.log_nonneg (by linarith)
    linarith
  have hlt1 : (Nat.ceil ((Real.log (4 * (N : ℝ)) + θ) / Real.log 3) : ℝ) <
      (Real.log (4 * (N : ℝ)) + θ) / Real.log 3 + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hnonneg_num hlog3_pos.le)
  have hstep1 : (Real.log (4 * (N : ℝ)) + θ) / Real.log 3 + 1 ≤
      (3 * Real.log (N : ℝ) + θ) / Real.log 3 + 1 := by
    gcongr
  have hstep2 : (3 * Real.log (N : ℝ) + θ) / Real.log 3 + 1 ≤
      ((3 + θ) / Real.log 3 + 1) * Real.log (N : ℝ) := by
    have h1 : 1 ≤ Real.log (N : ℝ) := by
      have h_e : Real.exp 1 ≤ 3 := le_of_lt (by linarith [Real.exp_one_lt_d9])
      have h_le : Real.exp 1 ≤ (N : ℝ) := le_trans h_e hN3
      simpa using Real.log_le_log (Real.exp_pos 1) h_le
    have hdiv : (3 * Real.log (N : ℝ) + θ) / Real.log 3 ≤
        ((3 + θ) / Real.log 3) * Real.log (N : ℝ) := by
      rw [div_le_iff₀ hlog3_pos]
      have hθ_le : θ ≤ θ * Real.log (N : ℝ) := le_mul_of_one_le_right hθ h1
      calc 3 * Real.log (N : ℝ) + θ
          ≤ 3 * Real.log (N : ℝ) + θ * Real.log (N : ℝ) := by linarith
        _ = ((3 + θ) / Real.log 3) * Real.log (N : ℝ) * Real.log 3 := by
            field_simp
    linarith
  have hle_total : (convergenceTime (SimpleGraph.cycleGraph N).toSerreGraph θ : ℝ) ≤
      ((3 + θ) / Real.log 3 + 1) * Real.log (N : ℝ) := by linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlogN_pos.le]
  exact hle_total

/-- Complete graph asymptotic convergence speed (`main.tex` line 311 & Table 1):
for any `\theta \ge 0`, `t_*(\theta) = O(N \log N)` as `N \to \infty` on `K_N`. -/
theorem completeGraph_convergenceTime_isBigO {θ : ℝ} (hθ : 0 ≤ θ) :
    Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ ↦ (convergenceTime (⊤ : SimpleGraph (Fin N)).toSerreGraph θ : ℝ))
      (fun N : ℕ ↦ (N : ℝ) * Real.log (N : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(3 + θ) / 2 + 1, Filter.eventually_atTop.mpr ⟨3, fun N hN ↦ ?_⟩⟩
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogN : Real.log 3 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN3
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog3_pos hlogN
  have h1_le_logN : 1 ≤ Real.log (N : ℝ) := by
    have h_le : Real.exp 1 ≤ (N : ℝ) := le_trans (by linarith [Real.exp_one_lt_d9]) hN3
    simpa using Real.log_le_log (Real.exp_pos 1) h_le
  have h1_le_NlogN : 1 ≤ (N : ℝ) * Real.log (N : ℝ) := by nlinarith
  have hreg : (⊤ : SimpleGraph (Fin N)).IsRegularOfDegree (N - 1) := by
    simpa using isRegularOfDegree_of_eq_top (H := (⊤ : SimpleGraph (Fin N))) rfl
  have hconn : (⊤ : SimpleGraph (Fin N)).Connected := by
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    exact SimpleGraph.connected_top
  have hmain := (main_theorem_ofSimpleGraph (⊤ : SimpleGraph (Fin N)) hreg hconn
    (by omega) hθ).2
  simp only [Fintype.card_fin] at hmain
  have hpos_up := convergenceUpperReal_pos (κ := N - 1) (N := N) (by omega) (by omega) hθ
  have hceil : (convergenceTime (⊤ : SimpleGraph (Fin N)).toSerreGraph θ : ℝ) <
      convergenceUpperReal (N - 1) N θ + 1 := by
    have h1 : (convergenceTime (⊤ : SimpleGraph (Fin N)).toSerreGraph θ : ℝ) ≤
        (Nat.ceil (convergenceUpperReal (N - 1) N θ) : ℝ) := Nat.cast_le.mpr hmain
    linarith [Nat.ceil_lt_add_one hpos_up.le]
  have hden : (2 : ℝ) / (N : ℝ) ≤
      Real.log ((((N - 1 : ℕ) : ℝ) + 1) / (((N - 1 : ℕ) : ℝ) - 1)) := by
    have hcast : (((N - 1 : ℕ) : ℝ) + 1) = (N : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      ring
    have hle := two_div_add_one_le_log_ratio (κ := N - 1) (by omega)
    simpa [hcast] using hle
  have hnum_nonneg : 0 ≤ Real.log (2 * ((N - 1 : ℕ) : ℝ) * (N : ℝ)) + θ := by
    have hge1 : 1 ≤ 2 * ((N - 1 : ℕ) : ℝ) * (N : ℝ) := by
      have hNm1 : (2 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
      nlinarith
    linarith [Real.log_nonneg hge1]
  have hup_le : convergenceUpperReal (N - 1) N θ ≤
      ((3 + θ) / 2) * ((N : ℝ) * Real.log (N : ℝ)) := by
    rw [convergenceUpperReal_def]
    have hstepA : (Real.log (2 * ((N - 1 : ℕ) : ℝ) * (N : ℝ)) + θ) /
        Real.log ((((N - 1 : ℕ) : ℝ) + 1) / (((N - 1 : ℕ) : ℝ) - 1)) ≤
        (Real.log (2 * ((N - 1 : ℕ) : ℝ) * (N : ℝ)) + θ) / ((2 : ℝ) / (N : ℝ)) :=
      div_le_div_of_nonneg_left hnum_nonneg (by positivity) hden
    have hlog_sq : Real.log (2 * ((N - 1 : ℕ) : ℝ) * (N : ℝ)) ≤ 3 * Real.log (N : ℝ) := by
      have hle_prod : 2 * ((N - 1 : ℕ) : ℝ) * (N : ℝ) ≤ 2 * ((N : ℝ) * (N : ℝ)) := by
        have hNm1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
        nlinarith
      have hpos_prod : 0 < 2 * ((N - 1 : ℕ) : ℝ) * (N : ℝ) := by
        have hNm1 : (2 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
        positivity
      exact le_trans (Real.log_le_log hpos_prod hle_prod)
        (log_two_mul_sq_le_three_mul_log (by omega))
    have hθ_le : θ ≤ θ * Real.log (N : ℝ) := le_mul_of_one_le_right hθ h1_le_logN
    calc (Real.log (2 * ((N - 1 : ℕ) : ℝ) * (N : ℝ)) + θ) /
          Real.log ((((N - 1 : ℕ) : ℝ) + 1) / (((N - 1 : ℕ) : ℝ) - 1))
        ≤ (Real.log (2 * ((N - 1 : ℕ) : ℝ) * (N : ℝ)) + θ) / ((2 : ℝ) / (N : ℝ)) := hstepA
      _ ≤ (3 * Real.log (N : ℝ) + θ * Real.log (N : ℝ)) / ((2 : ℝ) / (N : ℝ)) := by
          gcongr
      _ = ((3 + θ) / 2) * ((N : ℝ) * Real.log (N : ℝ)) := by
          field_simp
  have htot : (convergenceTime (⊤ : SimpleGraph (Fin N)).toSerreGraph θ : ℝ) ≤
      ((3 + θ) / 2 + 1) * ((N : ℝ) * Real.log (N : ℝ)) := by
    have hmul_eq : ((3 + θ) / 2 + 1) * ((N : ℝ) * Real.log (N : ℝ)) =
        ((3 + θ) / 2) * ((N : ℝ) * Real.log (N : ℝ)) + (N : ℝ) * Real.log (N : ℝ) := by ring
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg N) hlogN_pos.le)]
  exact htot

/-- **Corollary** (`main.tex` lines 324–327): for a family of connected circulant graphs
`\Gamma^{k(n + 1)}(n + 1)` (`1 \le k(n + 1)`) whose jump parameter satisfies
`k \in O(N^\alpha)` (`0 \le \alpha`), the Grover walk convergence time satisfies
`t_*(\theta) \in O(N^\alpha \log N)`. -/
theorem circulantGraph_convergenceTime_isBigO {k : ℕ → ℕ} {α : ℝ} (hα : 0 ≤ α)
    {θ : ℝ} (hθ : 0 ≤ θ) (hk_pos : ∀ n : ℕ, 2 ≤ n → 1 ≤ k (n + 1))
    (hk_bigO : Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ ↦ (k N : ℝ)) (fun N : ℕ ↦ (N : ℝ) ^ α)) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦
        (convergenceTime (circulantGraph (n + 1) (k (n + 1))).toSerreGraph θ : ℝ))
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ α * Real.log ((n + 1 : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff] at hk_bigO ⊢
  rcases hk_bigO with ⟨C, hC⟩
  have hC0 : 0 ≤ C := by
    rw [Filter.eventually_atTop] at hC
    rcases hC with ⟨N₀, hN₀⟩
    have h3 : 0 ≤ ‖(k (max N₀ 3) : ℝ)‖ := norm_nonneg _
    have hp_pos : 0 < ‖((max N₀ 3 : ℕ) : ℝ) ^ α‖ := by
      rw [Real.norm_of_nonneg (by positivity)]
      positivity
    have hle := hN₀ (max N₀ 3) (le_max_left _ _)
    by_contra! hneg
    have h1 : C * ‖((max N₀ 3 : ℕ) : ℝ) ^ α‖ < 0 := mul_neg_of_neg_of_pos hneg hp_pos
    linarith
  rw [Filter.eventually_atTop] at hC
  rcases hC with ⟨N₀, hN₀⟩
  refine ⟨3 * (3 + θ) * C + 1, Filter.eventually_atTop.mpr ⟨max N₀ 2, fun n hn ↦ ?_⟩⟩
  set N : ℕ := n + 1
  have hCN := hN₀ N (by omega)
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hN3 : 3 ≤ N := by omega
  have hk1 : 1 ≤ k N := hk_pos n hn2
  have hconn : (circulantGraph N (k N)).Connected :=
    circulantGraph_connected (N := N) hk1
  have hN3_real : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN3
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogN : Real.log 3 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN3_real
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog3_pos hlogN
  have h1_le_logN : 1 ≤ Real.log (N : ℝ) := by
    have h_le : Real.exp 1 ≤ (N : ℝ) := le_trans (by linarith [Real.exp_one_lt_d9]) hN3_real
    simpa using Real.log_le_log (Real.exp_pos 1) h_le
  have hNα_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos (by linarith) α
  have h1_le_Nα : 1 ≤ (N : ℝ) ^ α := Real.one_le_rpow (by linarith) hα
  have h1_le_rhs : 1 ≤ (N : ℝ) ^ α * Real.log (N : ℝ) := by nlinarith
  have hkN_le : (k N : ℝ) ≤ C * (N : ℝ) ^ α := by
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hNα_pos.le] using hCN
  have hbound_deg : ∀ κ : ℕ, (circulantGraph N (k N)).IsRegularOfDegree κ →
      2 ≤ κ → κ ≤ N → κ ≤ 2 * k N →
      (convergenceTime (circulantGraph N (k N)).toSerreGraph θ : ℝ) ≤
        (3 * (3 + θ) * C + 1) * ((N : ℝ) ^ α * Real.log (N : ℝ)) := by
    intro κ hreg hκ2 hκ_le_N hκ_le
    have hmain := (main_theorem_ofSimpleGraph (circulantGraph N (k N)) hreg hconn hκ2 hθ).2
    simp only [Fintype.card_fin] at hmain
    have hpos_up := convergenceUpperReal_pos hκ2 (N := N) (by omega) hθ
    have hceil : (convergenceTime (circulantGraph N (k N)).toSerreGraph θ : ℝ) <
        convergenceUpperReal κ N θ + 1 := by
      have h1 : (convergenceTime (circulantGraph N (k N)).toSerreGraph θ : ℝ) ≤
          (Nat.ceil (convergenceUpperReal κ N θ) : ℝ) := Nat.cast_le.mpr hmain
      linarith [Nat.ceil_lt_add_one hpos_up.le]
    have hnum_nonneg : 0 ≤ Real.log (2 * (κ : ℝ) * (N : ℝ)) + θ := by
      have hge1 : 1 ≤ 2 * (κ : ℝ) * (N : ℝ) := by
        have h2r : (2 : ℝ) ≤ (κ : ℝ) := Nat.ofNat_le_cast.mpr hκ2
        nlinarith
      linarith [Real.log_nonneg hge1]
    have hden := two_div_add_one_le_log_ratio hκ2
    have hlog_sq : Real.log (2 * (κ : ℝ) * (N : ℝ)) ≤ 3 * Real.log (N : ℝ) := by
      have hle_prod : 2 * (κ : ℝ) * (N : ℝ) ≤ 2 * ((N : ℝ) * (N : ℝ)) := by
        have hκN : (κ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hκ_le_N
        nlinarith
      have hpos_prod : 0 < 2 * (κ : ℝ) * (N : ℝ) := by positivity
      exact le_trans (Real.log_le_log hpos_prod hle_prod)
        (log_two_mul_sq_le_three_mul_log (by omega))
    have hθ_le : θ ≤ θ * Real.log (N : ℝ) := le_mul_of_one_le_right hθ h1_le_logN
    have hκ_add_le : ((κ : ℝ) + 1) / 2 ≤ 3 * C * (N : ℝ) ^ α := by
      have h1 : (κ : ℝ) + 1 ≤ 3 * (k N : ℝ) := by
        have h2r : (2 : ℝ) ≤ (κ : ℝ) := Nat.ofNat_le_cast.mpr hκ2
        have hkr : (κ : ℝ) ≤ 2 * (k N : ℝ) := by exact_mod_cast hκ_le
        have hk1r : (1 : ℝ) ≤ (k N : ℝ) := Nat.one_le_cast.mpr hk1
        linarith
      calc ((κ : ℝ) + 1) / 2 ≤ 3 * (k N : ℝ) / 2 := by linarith
        _ ≤ 3 * (k N : ℝ) := by
          have hk0 : (0 : ℝ) ≤ (k N : ℝ) := Nat.cast_nonneg _
          linarith
        _ ≤ 3 * (C * (N : ℝ) ^ α) := by gcongr
        _ = 3 * C * (N : ℝ) ^ α := by ring
    have hup_le : convergenceUpperReal κ N θ ≤
        (3 * (3 + θ) * C) * ((N : ℝ) ^ α * Real.log (N : ℝ)) := by
      rw [convergenceUpperReal_def]
      calc (Real.log (2 * (κ : ℝ) * (N : ℝ)) + θ) /
            Real.log (((κ : ℝ) + 1) / ((κ : ℝ) - 1))
          ≤ (Real.log (2 * (κ : ℝ) * (N : ℝ)) + θ) / ((2 : ℝ) / ((κ : ℝ) + 1)) :=
            div_le_div_of_nonneg_left hnum_nonneg (by positivity) hden
        _ = (((κ : ℝ) + 1) / 2) * (Real.log (2 * (κ : ℝ) * (N : ℝ)) + θ) := by
            field_simp
        _ ≤ (3 * C * (N : ℝ) ^ α) * (3 * Real.log (N : ℝ) + θ * Real.log (N : ℝ)) := by
            exact mul_le_mul hκ_add_le (by linarith) hnum_nonneg (by positivity)
        _ = (3 * (3 + θ) * C) * ((N : ℝ) ^ α * Real.log (N : ℝ)) := by ring
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg hNα_pos.le hlogN_pos.le)]
  rcases lt_or_ge (2 * k N) N with hlt | hge
  · exact hbound_deg (2 * k N) (circulantGraph_isRegularOfDegree hlt) (by omega) (by omega) le_rfl
  · have hhalf_le : N / 2 ≤ k N := by omega
    have htop : circulantGraph N (k N) = ⊤ :=
      circulantGraph_eq_top_of_half_le (by omega) hhalf_le
    have hreg : (circulantGraph N (k N)).IsRegularOfDegree (N - 1) := by
      simpa using isRegularOfDegree_of_eq_top htop
    exact hbound_deg (N - 1) hreg (by omega) (by omega) (by omega)

end Asymptotics

end Papers.arxiv_2210_08420
