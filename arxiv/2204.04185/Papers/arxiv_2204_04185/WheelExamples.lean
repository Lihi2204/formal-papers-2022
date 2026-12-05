module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Devulapalli, Eddie Schoute, Aniruddha
   Bapat, Andrew M. Childs, Alexey V. Gorshkov, "Quantum Routing with Teleportation",
   arXiv:2204.04185, https://arxiv.org/abs/2204.04185, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033313. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04185.PathAndLadder

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Wheel Graph Super-Diametric Speedups and Worst-Case Bounds (Sections 4–5)

Formalizes the wheel graph `W_{N+1}` results from Sections 4 and 5 of *Quantum Routing with
Teleportation* (`arXiv:2204.04185`), including the `Θ(√N)` super-diametric per-permutation speedup
on diameter-2 wheels (`π_wheel^l`), exact swap routing bounds (together with the `l = 1` disproof
witness on `W_5`), constant-depth teleportation, and worst-case `O(1)` teleportation advantage.

## Main definitions

* `Papers.arxiv_2204_04185.piWheel`, `piWheelAnti`: the rim-block swap permutation `π_wheel^l`
  (Eq. 11) and antipodal rim rotation (Section 5) on `wheelGraph N`.

## Main results

* `Papers.arxiv_2204_04185.swapRoutingTime_piWheel_ge`, `swapRoutingTime_piWheel_le`:
  exact swap bounds `min (2 * l) (N / l - 1) ≤ rt_swap(W_{N+1}, π_wheel^l) ≤ min (3 * l) ...`.
* `Papers.arxiv_2204_04185.wheel_l_eq_one_counterexample`: disproof of the `l = 1` boundary case
  of Eq. (12) on `W_5`.
* `Papers.arxiv_2204_04185.teleRoutingTime_piWheel_le`, `wheel_superdiametric_advantage`:
  `rt_tele(W_{N+1}, π_wheel^l) ≤ 7` and `Θ(√N)` super-diametric advantage on `W_{2l² + 1}`.
* `Papers.arxiv_2204_04185.loccRoutingTime_piWheelAnti_ge`, `teleAdvantage_wheelGraph_le`:
  worst-case `O(1)` teleportation advantage on `W_{N+1}`.
-/

public section

namespace Papers.arxiv_2204_04185

open SimpleGraph

/-! ### 3. Wheel Graph `W_{N+1}`: Super-Diametric `Θ(√N)` Advantage and Worst-Case `O(1)` -/

section WheelExamples

theorem wheelGraph_connected (N : ℕ) : (wheelGraph N).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  cases u with
  | none =>
    cases v with
    | none => exact Reachable.refl _
    | some j => exact Adj.reachable (by simp [wheelGraph_adj_iff])
  | some i =>
    cases v with
    | none => exact Adj.reachable (by simp [wheelGraph_adj_iff])
    | some j =>
      have h1 : (wheelGraph N).Adj (some i) none := by simp [wheelGraph_adj_iff]
      have h2 : (wheelGraph N).Adj none (some j) := by simp [wheelGraph_adj_iff]
      exact (Adj.reachable h1).trans (Adj.reachable h2)

theorem wheelGraph_diam_eq {N : ℕ} (hN : 4 ≤ N) : (wheelGraph N).diam = 2 := by
  have hconn := wheelGraph_connected N
  apply le_antisymm
  · have hed : (wheelGraph N).ediam ≤ ((2 : ℕ) : ℕ∞) := by
      rw [SimpleGraph.ediam]
      refine iSup_le fun u ↦ iSup_le fun v ↦ ?_
      rw [← (hconn u v).coe_dist_eq_edist]
      refine Nat.cast_le.mpr ?_
      cases u with
      | none =>
        cases v with
        | none => simp
        | some j =>
          exact ((wheelGraph N).dist_le (Walk.cons (by simp [wheelGraph_adj_iff]) Walk.nil)).trans
            (by simp)
      | some i =>
        cases v with
        | none =>
          exact ((wheelGraph N).dist_le (Walk.cons (by simp [wheelGraph_adj_iff]) Walk.nil)).trans
            (by simp)
        | some j =>
          exact ((wheelGraph N).dist_le
            (Walk.cons (show (wheelGraph N).Adj (some i) none by simp [wheelGraph_adj_iff])
              (Walk.cons (show (wheelGraph N).Adj none (some j) by simp [wheelGraph_adj_iff])
                Walk.nil))).trans (by simp)
    exact ENat.toNat_le_of_le_natCast hed
  · have h : (wheelGraph N).dist (some ⟨0, by omega⟩) (some ⟨2, by omega⟩) ≤
        (wheelGraph N).diam :=
      dist_le_diam_of_connected hconn (some ⟨0, by omega⟩) (some ⟨2, by omega⟩)
    have hge2 : 2 ≤ (wheelGraph N).dist (some ⟨0, by omega⟩) (some ⟨2, by omega⟩) := by
      have hne : (some ⟨0, by omega⟩ : Option (Fin N)) ≠ some ⟨2, by omega⟩ := by
        intro heq; simp at heq
      have hnad : ¬(wheelGraph N).Adj (some ⟨0, by omega⟩) (some ⟨2, by omega⟩) := by
        rw [wheelGraph_adj_iff]
        rintro ⟨_, h1 | h2⟩
        · dsimp only at h1
          rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        · dsimp only at h2
          rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
      have hne0 : (wheelGraph N).dist (some ⟨0, by omega⟩) (some ⟨2, by omega⟩) ≠ 0 :=
        fun h0 ↦ hne ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
          (not_not.mpr (hconn _ _)))
      have hne1 : (wheelGraph N).dist (some ⟨0, by omega⟩) (some ⟨2, by omega⟩) ≠ 1 :=
        fun h1 ↦ hnad (SimpleGraph.dist_eq_one_iff_adj.mp h1)
      omega
    exact hge2.trans h

/-- Graph embedding of the path `P_N` onto the rim of the wheel `W_{N+1}`. -/
def pathToWheel (N : ℕ) : pathGraph N →g wheelGraph N where
  toFun i := some i
  map_rel' {i j} hadj := by
    rw [wheelGraph_adj_iff]
    rcases pathGraph_adj.mp hadj with h | h
    · refine ⟨fun heq ↦ by have := congrArg Fin.val heq; omega, Or.inl ?_⟩
      rw [h]; exact Nat.mod_eq_of_lt j.isLt
    · refine ⟨fun heq ↦ by have := congrArg Fin.val heq; omega, Or.inr ?_⟩
      rw [h]; exact Nat.mod_eq_of_lt i.isLt

theorem pathToWheel_apply (N : ℕ) (i : Fin N) : pathToWheel N i = some i := by rfl

/-- The wheel permutation `π_wheel^l` swapping the `l` rim endpoint pairs
`(b * q, b * q + q - 1)` where `q = N / l` (`l ∣ N`, `2 ≤ q`; Section 4, Eq. 11). -/
def piWheel (N l : ℕ) (_hl : 1 ≤ l) (hdvd : l ∣ N) (hq : 2 ≤ N / l) :
    Equiv.Perm (Option (Fin N)) :=
  let q := N / l
  have hq' : 2 ≤ q := hq
  have hN : l * q = N := Nat.mul_div_cancel' hdvd
  have hbound : ∀ i : Fin N, i.1 % q = 0 → i.1 + (q - 1) < N := fun i h0 ↦ by
    have h1 : i.1 / q < l := Nat.div_lt_of_lt_mul (by nlinarith [i.isLt])
    have hdiv := Nat.div_add_mod i.1 q
    have : q * (i.1 / q) + q ≤ l * q := by nlinarith
    omega
  { toFun := fun v ↦ match v with
      | none => none
      | some i =>
        if h0 : i.1 % q = 0 then some ⟨i.1 + (q - 1), hbound i h0⟩
        else if i.1 % q = q - 1 then some ⟨i.1 - (q - 1), by omega⟩
        else some i
    invFun := fun v ↦ match v with
      | none => none
      | some i =>
        if h0 : i.1 % q = 0 then some ⟨i.1 + (q - 1), hbound i h0⟩
        else if i.1 % q = q - 1 then some ⟨i.1 - (q - 1), by omega⟩
        else some i
    left_inv := fun v ↦ by
      cases v with
      | none => rfl
      | some i =>
        dsimp only
        have hdiv := Nat.div_add_mod i.1 q
        split_ifs with h1 h2
        · have hmod : (i.1 + (q - 1)) % q = q - 1 := by
            have : i.1 + (q - 1) = (q - 1) + q * (i.1 / q) := by omega
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          have hq0 : ¬(q - 1 = 0) := by omega
          dsimp only
          simp only [hmod, hq0, ↓reduceDIte, ↓reduceIte]
          exact congrArg some (Fin.ext (by dsimp only; omega))
        · have hge : q - 1 ≤ i.1 := by omega
          have hmod : (i.1 - (q - 1)) % q = 0 := by
            have : i.1 - (q - 1) = q * (i.1 / q) := by omega
            rw [this, Nat.mul_mod_right]
          dsimp only
          simp only [hmod, ↓reduceDIte]
          exact congrArg some (Fin.ext (by dsimp only; omega))
        · simp [h1, h2]
    right_inv := fun v ↦ by
      cases v with
      | none => rfl
      | some i =>
        dsimp only
        have hdiv := Nat.div_add_mod i.1 q
        split_ifs with h1 h2
        · have hmod : (i.1 + (q - 1)) % q = q - 1 := by
            have : i.1 + (q - 1) = (q - 1) + q * (i.1 / q) := by omega
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          have hq0 : ¬(q - 1 = 0) := by omega
          dsimp only
          simp only [hmod, hq0, ↓reduceDIte, ↓reduceIte]
          exact congrArg some (Fin.ext (by dsimp only; omega))
        · have hge : q - 1 ≤ i.1 := by omega
          have hmod : (i.1 - (q - 1)) % q = 0 := by
            have : i.1 - (q - 1) = q * (i.1 / q) := by omega
            rw [this, Nat.mul_mod_right]
          dsimp only
          simp only [hmod, ↓reduceDIte]
          exact congrArg some (Fin.ext (by dsimp only; omega))
        · simp [h1, h2] }

private theorem piWheel_some_mod_zero {N l : ℕ} (hl : 1 ≤ l) (hdvd : l ∣ N) (hq : 2 ≤ N / l)
    (i : Fin N) (h0 : i.1 % (N / l) = 0) :
    ∃ hlt : i.1 + (N / l - 1) < N,
      piWheel N l hl hdvd hq (some i) = some ⟨i.1 + (N / l - 1), hlt⟩ := by
  have hN : l * (N / l) = N := Nat.mul_div_cancel' hdvd
  have h1 : i.1 / (N / l) < l := Nat.div_lt_of_lt_mul (by nlinarith [i.isLt])
  have hdiv := Nat.div_add_mod i.1 (N / l)
  have hle : (N / l) * (i.1 / (N / l)) + (N / l) ≤ l * (N / l) := by nlinarith
  refine ⟨by omega, ?_⟩
  dsimp only [piWheel, Equiv.coe_fn_mk]
  simp only [h0, ↓reduceDIte]

private theorem piWheel_some_mod_last {N l : ℕ} (hl : 1 ≤ l) (hdvd : l ∣ N) (hq : 2 ≤ N / l)
    (i : Fin N) (_h0 : i.1 % (N / l) ≠ 0) (h1 : i.1 % (N / l) = N / l - 1) :
    piWheel N l hl hdvd hq (some i) = some ⟨i.1 - (N / l - 1), by omega⟩ := by
  have hq0 : ¬(N / l - 1 = 0) := by omega
  dsimp only [piWheel, Equiv.coe_fn_mk]
  simp only [h1, hq0, ↓reduceDIte, ↓reduceIte]

private theorem piWheel_some_other {N l : ℕ} (hl : 1 ≤ l) (hdvd : l ∣ N) (hq : 2 ≤ N / l)
    (i : Fin N) (h0 : i.1 % (N / l) ≠ 0) (h1 : i.1 % (N / l) ≠ N / l - 1) :
    piWheel N l hl hdvd hq (some i) = some i := by
  dsimp only [piWheel, Equiv.coe_fn_mk]
  simp only [h0, h1, ↓reduceDIte, ↓reduceIte]

/-- Circular distance on the `N`-vertex rim of `W_{N+1}`. -/
private def rimModDist (N i j : ℕ) : ℕ :=
  min ((i + N - j) % N) ((j + N - i) % N)

private theorem rimModDist_step {N a b c : ℕ} (ha : a < N) (hb : b < N) (hc : c < N)
    (hstep : (a + 1) % N = b ∨ (b + 1) % N = a) :
    rimModDist N a c ≤ rimModDist N b c + 1 := by
  have hmod_eval : ∀ u : ℕ, u < N →
      (u + N - c) % N = (if c ≤ u then u - c else u + N - c) ∧
      (c + N - u) % N = (if u ≤ c then c - u else c + N - u) := by
    intro u hu
    constructor
    · split_ifs with h
      · have : u + N - c = (u - c) + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    · split_ifs with h
      · have : c + N - u = (c - u) + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
  have hplus1 : ∀ x y : ℕ, x < N → y < N → (x + 1) % N = y →
      rimModDist N x c ≤ rimModDist N y c + 1 ∧
      rimModDist N y c ≤ rimModDist N x c + 1 := by
    intro x y hx hy hxy
    have hcases : y = x + 1 ∨ (x + 1 = N ∧ y = 0) := by
      by_cases hlt : x + 1 < N
      · left; rw [← hxy, Nat.mod_eq_of_lt hlt]
      · right; have hxN : x + 1 = N := by omega
        rw [hxN, Nat.mod_self] at hxy
        exact ⟨hxN, hxy.symm⟩
    rcases hmod_eval x hx with ⟨hx1, hx2⟩
    rcases hmod_eval y hy with ⟨hy1, hy2⟩
    unfold rimModDist
    rw [hx1, hx2, hy1, hy2]
    rcases hcases with rfl | ⟨hxN, rfl⟩
    · constructor <;> split_ifs <;> omega
    · constructor <;> split_ifs <;> omega
  rcases hstep with h | h
  · exact (hplus1 a b ha hb h).1
  · exact (hplus1 b a hb ha h).2

/-- **Section 4 Eq. (12) (sharpened for `l ≥ 2`)**: on `W_{N+1}` with `2 ≤ l`, `l ∣ N`, and
`2 ≤ N / l`, any swap protocol (with arbitrarily many ancillas `a`) implementing `π_wheel^l` has
depth at least `min (2 * l) (N / l - 1)`. -/
theorem swapRoutingTime_piWheel_ge {N l : ℕ} (hl2 : 2 ≤ l) (hdvd : l ∣ N) (hq : 2 ≤ N / l)
    (a : ℕ) :
    min (2 * l) (N / l - 1) ≤
      swapRoutingTime (wheelGraph N) a (piWheel N l (by omega) hdvd hq) := by
  classical
  set q := N / l
  have hN : l * q = N := Nat.mul_div_cancel' hdvd
  have hconn := wheelGraph_connected N
  let π := piWheel N l (by omega) hdvd hq
  obtain ⟨P, hdepth, hP⟩ := exists_swapProtocol_eq_swapRoutingTime hconn a π
  rw [← hdepth, SwapProtocol.depth_eq]
  -- Track the trajectory of each site `(v, 0)` through the `P.steps.length` steps of `P`.
  let pos (t : ℕ) (v : Option (Fin N)) : Option (Fin N) × Fin (a + 1) :=
    SwapProtocol.evalSteps (P.steps.take t) (v, P.initLocal v 0)
  have hpos_zero : ∀ v, (pos 0 v).1 = v := fun v ↦ by
    simp [pos, SwapProtocol.evalSteps_nil]
  have hpos_end : ∀ v, (pos P.steps.length v).1 = π v := by
    intro v
    have h := (SwapProtocol.implements_iff P π).mp hP v
    rw [SwapProtocol.eval_eq, Equiv.trans_apply, SwapLayer.localSitePerm_apply] at h
    have htake : P.steps.take P.steps.length = P.steps := List.take_length
    dsimp only [pos]
    rw [htake, h]
  have hpos_step : ∀ (t : ℕ) (ht : t < P.steps.length) (v : Option (Fin N)),
      pos (t + 1) v = SwapLayer.localSitePerm (P.steps[t]).2
        ((P.steps[t]).1.toSitePerm a (pos t v)) := by
    intro t ht v
    dsimp only [pos]
    rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some,
      SwapProtocol.evalSteps_append, Equiv.trans_apply, SwapProtocol.evalSteps_cons,
      SwapProtocol.evalSteps_nil, Equiv.trans_apply, Equiv.trans_apply, Equiv.refl_apply]
  have hpos_inj : ∀ t v₁ v₂, pos t v₁ = pos t v₂ → v₁ = v₂ := by
    intro t v₁ v₂ heq
    have h1 := (SwapProtocol.evalSteps (P.steps.take t)).injective heq
    exact congrArg Prod.fst h1
  -- The `2 * l` moved rim vertices
  let M : Finset (Option (Fin N)) := Finset.univ.filter fun v ↦ π v ≠ v
  have hM_card : M.card = 2 * l := by
    let f : Fin l × Bool → Option (Fin N) := fun p ↦
      if p.2 then some ⟨p.1.1 * q + (q - 1), by
        have : p.1.1 * q + q ≤ l * q := by nlinarith [p.1.isLt]
        omega⟩
      else some ⟨p.1.1 * q, by nlinarith [p.1.isLt]⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨b₁, c₁⟩ ⟨b₂, c₂⟩ heq
      dsimp only [f] at heq
      cases c₁ <;> cases c₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
        Fin.mk.injEq] at heq
      · have : b₁.1 = b₂.1 := by nlinarith
        exact Prod.ext (Fin.ext this) rfl
      · have hmod1 : (b₁.1 * q) % q = 0 := Nat.mul_mod_left b₁.1 q
        have hmod2 : (b₂.1 * q + (q - 1)) % q = q - 1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [heq] at hmod1; omega
      · have hmod1 : (b₁.1 * q + (q - 1)) % q = q - 1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hmod2 : (b₂.1 * q) % q = 0 := Nat.mul_mod_left b₂.1 q
        rw [heq] at hmod1; omega
      · have : b₁.1 = b₂.1 := by nlinarith
        exact Prod.ext (Fin.ext this) rfl
    have hM_eq : M = Finset.univ.image f := by
      ext v
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hne
        cases v with
        | none => exact (hne rfl).elim
        | some i =>
          by_cases h0 : i.1 % q = 0
          · refine ⟨(⟨i.1 / q, Nat.div_lt_of_lt_mul (by nlinarith [i.isLt])⟩, false), ?_⟩
            have hdiv := Nat.div_add_mod i.1 q
            simp only [f, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Fin.ext_iff]
            nlinarith
          · by_cases h1 : i.1 % q = q - 1
            · refine ⟨(⟨i.1 / q, Nat.div_lt_of_lt_mul (by nlinarith [i.isLt])⟩, true), ?_⟩
              have hdiv := Nat.div_add_mod i.1 q
              simp only [f, ↓reduceIte, Option.some.injEq, Fin.ext_iff]
              nlinarith
            · exfalso; apply hne
              exact piWheel_some_other (by omega) hdvd hq i h0 h1
      · rintro ⟨⟨b, c⟩, rfl⟩
        cases c
        · dsimp only [f]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hmod : (b.1 * q) % (N / l) = 0 := Nat.mul_mod_left b.1 q
          rcases piWheel_some_mod_zero (by omega) hdvd hq ⟨b.1 * q, by nlinarith [b.isLt]⟩ hmod
            with ⟨hlt, heq⟩
          rw [show π _ = some ⟨b.1 * q + (N / l - 1), hlt⟩ from heq]
          simp only [ne_eq, Option.some.injEq, Fin.mk.injEq]
          omega
        · dsimp only [f]
          simp only [↓reduceIte]
          have hmod : (b.1 * q + (q - 1)) % (N / l) = N / l - 1 := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hne0 : (b.1 * q + (q - 1)) % (N / l) ≠ 0 := by omega
          rw [show π _ = _ from piWheel_some_mod_last (by omega) hdvd hq _ hne0 hmod]
          simp only [ne_eq, Option.some.injEq, Fin.mk.injEq]
          omega
    rw [hM_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    ring
  by_cases hall : ∀ v ∈ M, ∃ t ≤ P.steps.length, (pos t v).1 = none
  · -- Case 1: every moved token visits the hub `none`; its first entry step is unique!
    refine (min_le_left _ _).trans ?_
    let firstHit (v : Option (Fin N)) : ℕ :=
      if h : ∃ t ≤ P.steps.length, (pos t v).1 = none then Nat.find h else 0
    have hfirst_spec : ∀ v ∈ M,
        1 ≤ firstHit v ∧ firstHit v ≤ P.steps.length ∧
        (pos (firstHit v) v).1 = none ∧ (pos (firstHit v - 1) v).1 ≠ none := by
      intro v hv
      have hex := hall v hv
      have hv_ne : v ≠ none := by
        intro h; subst h; exact (Finset.mem_filter.mp hv).2 rfl
      have hspec := Nat.find_spec hex
      have hge1 : 1 ≤ Nat.find hex := by
        by_contra h0
        have h0' : Nat.find hex = 0 := by omega
        rw [h0', hpos_zero] at hspec
        exact hv_ne hspec.2
      have hprev : (pos (Nat.find hex - 1) v).1 ≠ none := by
        intro heq
        exact Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex) ⟨by omega, heq⟩
      simp only [firstHit, hex, ↓reduceDIte]
      exact ⟨hge1, hspec.1, hspec.2, hprev⟩
    have hfirst_inj : Set.InjOn (fun v ↦ firstHit v - 1) (M : Set _) := by
      intro v₁ hv₁ v₂ hv₂ heq
      dsimp only at heq
      have hs₁ := hfirst_spec v₁ hv₁
      have hs₂ := hfirst_spec v₂ hv₂
      have ht_eq : firstHit v₁ = firstHit v₂ := by omega
      set t := firstHit v₁ - 1
      have ht_lt : t < P.steps.length := by omega
      have hstep_at : ∀ v, (pos t v).1 ≠ none → (pos (t + 1) v).1 = none →
          pos t v = ((P.steps[t]).1.perm none, 0) := by
        intro v hne_t heq_next
        rw [hpos_step t ht_lt v, SwapLayer.localSitePerm_apply] at heq_next
        rcases hp : pos t v with ⟨w, k⟩
        rw [hp] at hne_t heq_next
        have hk0 : k = 0 := by
          by_contra hk
          rw [SwapLayer.toSitePerm_ne_zero _ _ _ hk] at heq_next
          exact hne_t heq_next
        subst hk0
        rw [SwapLayer.toSitePerm_zero] at heq_next
        dsimp only at heq_next
        have hw : w = (P.steps[t]).1.perm none := by
          rw [← heq_next, (P.steps[t]).1.involutive]
        exact Prod.ext hw rfl
      have hp1 : pos t v₁ = ((P.steps[t]).1.perm none, 0) :=
        hstep_at v₁ hs₁.2.2.2 (by rw [show t + 1 = firstHit v₁ by omega]; exact hs₁.2.2.1)
      have hp2 : pos t v₂ = ((P.steps[t]).1.perm none, 0) :=
        hstep_at v₂ (by rw [show t = firstHit v₂ - 1 by omega]; exact hs₂.2.2.2)
          (by rw [show t + 1 = firstHit v₂ by omega]; exact hs₂.2.2.1)
      exact hpos_inj t v₁ v₂ (hp1.trans hp2.symm)
    have hmaps : Set.MapsTo (fun v ↦ firstHit v - 1) (M : Set _)
        (Finset.range P.steps.length : Set ℕ) := by
      intro v hv
      have h1 := (hfirst_spec v hv).1
      have h2 := (hfirst_spec v hv).2.1
      exact Finset.mem_range.mpr (lt_of_lt_of_le (Nat.sub_lt h1 Nat.one_pos) h2)
    have hle := Finset.card_le_card_of_injOn _ hmaps hfirst_inj
    rw [hM_card, Finset.card_range] at hle
    exact hle
  · -- Case 2: some moved token `v ∈ M` never visits `none`, so it must walk along the rim!
    push Not at hall
    rcases hall with ⟨v, hvM, hno⟩
    refine (min_le_right _ _).trans ?_
    have hv_ne : v ≠ none := fun h ↦ by subst h; exact (Finset.mem_filter.mp hvM).2 rfl
    rcases Option.ne_none_iff_exists'.mp hv_ne with ⟨i₀, rfl⟩
    -- Prove by induction on `t ≤ P.steps.length` that `rimModDist N i₀ (pos t).1 ≤ t`
    have hwalk : ∀ t ≤ P.steps.length, ∃ j : Fin N, (pos t (some i₀)).1 = some j ∧
        rimModDist N i₀.1 j.1 ≤ t := by
      intro t
      induction t with
      | zero =>
        intro _
        refine ⟨i₀, hpos_zero (some i₀), ?_⟩
        simp [rimModDist]
      | succ t ih =>
        intro ht
        obtain ⟨j, hj_eq, hj_dist⟩ := ih (by omega)
        have hne_next := hno (t + 1) ht
        rcases Option.ne_none_iff_exists'.mp hne_next with ⟨j', hj'_eq⟩
        refine ⟨j', hj'_eq, ?_⟩
        have hstep := hpos_step t (by omega) (some i₀)
        have hfst : (pos (t + 1) (some i₀)).1 =
            ((P.steps[t]).1.toSitePerm a (pos t (some i₀))).1 := by
          rw [hstep, SwapLayer.localSitePerm_apply]
        rw [hj'_eq] at hfst
        rcases hp : pos t (some i₀) with ⟨w, k⟩
        rw [hp] at hj_eq hfst
        dsimp only at hj_eq
        subst hj_eq
        by_cases hk : k = 0
        · subst hk
          rw [SwapLayer.toSitePerm_zero] at hfst
          dsimp only at hfst
          by_cases hfix : (P.steps[t]).1.perm (some j) = some j
          · rw [hfix] at hfst
            have hjj' : j' = j := Option.some.inj hfst
            subst hjj'; omega
          · have hadj := (P.steps[t]).1.adj_of_ne (some j) hfix
            rw [← hfst, wheelGraph_adj_iff] at hadj
            have hstep' := rimModDist_step j'.isLt j.isLt i₀.isLt hadj.2.symm
            have hsym1 : rimModDist N i₀.1 j'.1 = rimModDist N j'.1 i₀.1 := by
              unfold rimModDist; exact min_comm _ _
            have hsym2 : rimModDist N i₀.1 j.1 = rimModDist N j.1 i₀.1 := by
              unfold rimModDist; exact min_comm _ _
            omega
        · rw [SwapLayer.toSitePerm_ne_zero _ _ _ hk] at hfst
          have hjj' : j' = j := Option.some.inj hfst
          subst hjj'; omega
    obtain ⟨j_end, hj_end, hj_dist⟩ := hwalk P.steps.length le_rfl
    have hpi_eq : π (some i₀) = some j_end := (hpos_end (some i₀)).symm.trans hj_end
    have h2q : 2 * q ≤ N := by nlinarith
    have hdist_eq : rimModDist N i₀.1 j_end.1 = q - 1 := by
      have hne : π (some i₀) ≠ some i₀ := (Finset.mem_filter.mp hvM).2
      dsimp only [π, piWheel, Equiv.coe_fn_mk] at hpi_eq hne
      split_ifs at hpi_eq hne with h0 h1
      · have hjv : j_end.1 = i₀.1 + (q - 1) := congrArg Fin.val (Option.some.inj hpi_eq.symm)
        unfold rimModDist
        rw [hjv]
        have h1' : (i₀.1 + N - (i₀.1 + (q - 1))) % N = N - (q - 1) := by
          have : i₀.1 + N - (i₀.1 + (q - 1)) = N - (q - 1) := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        have h2' : (i₀.1 + (q - 1) + N - i₀.1) % N = q - 1 := by
          have : i₀.1 + (q - 1) + N - i₀.1 = (q - 1) + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1', h2']
        have : q - 1 ≤ N - (q - 1) := by omega
        exact min_eq_right this
      · have hjv : j_end.1 = i₀.1 - (q - 1) := congrArg Fin.val (Option.some.inj hpi_eq.symm)
        have hge : q - 1 ≤ i₀.1 := by
          have hdiv := Nat.div_add_mod i₀.1 q
          have : i₀.1 % q = q - 1 := h1
          omega
        unfold rimModDist
        rw [hjv]
        have h1' : (i₀.1 + N - (i₀.1 - (q - 1))) % N = q - 1 := by
          have : i₀.1 + N - (i₀.1 - (q - 1)) = (q - 1) + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2' : (i₀.1 - (q - 1) + N - i₀.1) % N = N - (q - 1) := by
          have : i₀.1 - (q - 1) + N - i₀.1 = N - (q - 1) := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [h1', h2']
        have : q - 1 ≤ N - (q - 1) := by omega
        exact min_eq_left this
      · exact (hne rfl).elim
    omega

/-- **Disproof of literal `l = 1` case of Eq. (12) (`main.tex` L470, L474)**: on `W_5` (`N = 4`,
`l = 1`, `q = 4`), rim vertices `0` and `3` are adjacent, so `rt_swap(W_5, π_wheel^1) = 1 < 2 =
min {2 * 1, 4 / 1 - 1}`. -/
theorem wheel_l_eq_one_counterexample (a : ℕ) :
    let π := piWheel 4 1 (by omega) (by norm_num) (by norm_num)
    swapRoutingTime (wheelGraph 4) a π = 1 ∧
      swapRoutingTime (wheelGraph 4) a π < min (2 * 1) (4 / 1 - 1) := by
  let π := piWheel 4 1 (by omega) (by norm_num) (by norm_num)
  have hpi : π = Equiv.swap (some (0 : Fin 4)) (some 3) := by
    refine Equiv.ext fun v ↦ ?_
    cases v with
    | none => decide
    | some i => fin_cases i <;> decide
  have hadj : (wheelGraph 4).Adj (some (0 : Fin 4)) (some 3) := by
    rw [wheelGraph_adj_iff]
    exact ⟨by decide, Or.inr (by norm_num)⟩
  have hle : swapRoutingTime (wheelGraph 4) a π ≤ 1 := by
    rw [hpi]
    have hP := SwapProtocol.implements_ofLayer (SwapLayer.single hadj) (a := a)
    rw [SwapLayer.single_perm] at hP
    exact (swapRoutingTime_le_of_implements _ hP).trans (by simp)
  have hge : 1 ≤ swapRoutingTime (wheelGraph 4) a π := by
    have h := dist_le_swapRoutingTime (wheelGraph_connected 4) a π (some 0)
    have h0 : π (some 0) = some 3 := by rw [hpi, Equiv.swap_apply_left]
    rw [h0, SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at h
    exact h
  have heq : swapRoutingTime (wheelGraph 4) a π = 1 := le_antisymm hle hge
  exact ⟨heq, by rw [heq]; norm_num⟩

/-- Endpoint-swap protocol on `pathGraph q` (`2 ≤ q`) swapping `0` and `q - 1` with 0 ancillas in
depth `q - 1` (even `q`) or `q` (odd `q`). -/
private noncomputable def pathEndpointSwapProto (a : ℕ) : ∀ (q : ℕ) (_ : 2 ≤ q),
    { P : SwapProtocol (pathGraph q) a //
      P.depth = (if q % 2 = 0 then q - 1 else q) ∧
      P.Implements (Equiv.swap ⟨0, by omega⟩ ⟨q - 1, by omega⟩) }
  | 2, _ => by
    have hadj : (pathGraph 2).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := pathGraph_adj.mpr (Or.inl rfl)
    refine ⟨SwapProtocol.ofLayer (SwapLayer.single hadj) a, by simp, ?_⟩
    simpa [SwapLayer.single_perm] using
      SwapProtocol.implements_ofLayer (SwapLayer.single hadj) (a := a)
  | 3, _ => by
    have h01 : (pathGraph 3).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := pathGraph_adj.mpr (Or.inl rfl)
    have h12 : (pathGraph 3).Adj ⟨1, by omega⟩ ⟨2, by omega⟩ := pathGraph_adj.mpr (Or.inl rfl)
    let P01 := SwapProtocol.ofLayer (SwapLayer.single h01) a
    let P12 := SwapProtocol.ofLayer (SwapLayer.single h12) a
    let P := (P01.append P12).append P01
    refine ⟨P, by simp [P, P01, P12], ?_⟩
    rw [SwapProtocol.implements_iff]
    intro v
    fin_cases v <;> (
      simp only [P, P01, P12, SwapProtocol.eval_append, SwapProtocol.eval_ofLayer,
        SwapLayer.toSitePerm_zero, SwapLayer.single_perm, Equiv.trans_apply]
      refine Prod.ext ?_ rfl
      dsimp only
      simp [Equiv.swap_apply_def])
  | q + 4, _ => by
    have ih := pathEndpointSwapProto a (q + 2) (by omega)
    rcases ih with ⟨Q, hQd, hQi⟩
    -- Embed `Q` onto interior vertices `S = {1, ..., q + 2}` of `pathGraph (q + 4)`
    let S : Set (Fin (q + 4)) := {x | 1 ≤ x.1 ∧ x.1 ≤ q + 2}
    let eIso : pathGraph (q + 2) ≃g (pathGraph (q + 4)).induce S :=
      { toFun := fun i ↦ ⟨⟨i.1 + 1, by omega⟩, by simp [S]; omega⟩
        invFun := fun x ↦ ⟨x.1.1 - 1, by
          have := x.2; simp only [S, Set.mem_ofPred_eq] at this; omega⟩
        left_inv := fun i ↦ Fin.ext (by simp)
        right_inv := fun x ↦ Subtype.ext (Fin.ext (by
          have := x.2; simp only [S, Set.mem_ofPred_eq] at this; dsimp; omega))
        map_rel_iff' := by
          intro i j
          simp only [SimpleGraph.induce_adj, pathGraph_adj, Equiv.coe_fn_mk]
          omega }
    let Q_mid : SwapProtocol (pathGraph (q + 4)) a := (Q.mapIso eIso).liftInduced S
    let E_ends : List (Fin (q + 4) × Fin (q + 4)) :=
      [(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨q + 2, by omega⟩, ⟨q + 3, by omega⟩)]
    have hnd : (E_ends.flatMap fun e ↦ [e.1, e.2]).Nodup := by
      change ([⟨0, by omega⟩, ⟨1, by omega⟩, ⟨q + 2, by omega⟩,
        ⟨q + 3, by omega⟩] : List (Fin (q + 4))).Nodup
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
        List.nodup_singleton _⟩⟩⟩ <;>
        · intro h
          simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.mk.injEq] at h
          omega
    have hadj : ∀ e ∈ E_ends, (pathGraph (q + 4)).Adj e.1 e.2 := by
      intro e he
      simp only [E_ends, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact pathGraph_adj.mpr (Or.inl rfl)
    let L_ends := SwapProtocol.ofLayer (SwapLayer.ofDisjointEdges E_ends hnd hadj) a
    let P_all := (L_ends.append Q_mid).append L_ends
    refine ⟨P_all, ?_, ?_⟩
    · simp only [P_all, L_ends, Q_mid, SwapProtocol.depth_append, SwapProtocol.depth_ofLayer,
        SwapProtocol.depth_liftInduced, SwapProtocol.depth_mapIso, hQd]
      have hmod : (q + 4) % 2 = (q + 2) % 2 := by omega
      rw [hmod]
      split_ifs <;> omega
    · rw [SwapProtocol.implements_iff]
      intro v
      rw [SwapProtocol.eval_append, Equiv.trans_apply, SwapProtocol.eval_append, Equiv.trans_apply]
      have hm1 : ((⟨0, by omega⟩ : Fin (q + 4)), (⟨1, by omega⟩ : Fin (q + 4))) ∈ E_ends :=
        List.mem_cons_self
      have hm2 : ((⟨q + 2, by omega⟩ : Fin (q + 4)), (⟨q + 3, by omega⟩ : Fin (q + 4))) ∈ E_ends :=
        List.mem_cons_of_mem _ List.mem_cons_self
      have hL0 : L_ends.eval (⟨0, by omega⟩, 0) = (⟨1, by omega⟩, 0) := by
        simp only [L_ends, SwapProtocol.eval_ofLayer, SwapLayer.toSitePerm_zero]
        exact Prod.ext (SwapLayer.ofDisjointEdges_perm_fst E_ends hnd hadj hm1) rfl
      have hL1 : L_ends.eval (⟨1, by omega⟩, 0) = (⟨0, by omega⟩, 0) := by
        simp only [L_ends, SwapProtocol.eval_ofLayer, SwapLayer.toSitePerm_zero]
        exact Prod.ext (SwapLayer.ofDisjointEdges_perm_snd E_ends hnd hadj hm1) rfl
      have hLq2 : L_ends.eval (⟨q + 2, by omega⟩, 0) = (⟨q + 3, by omega⟩, 0) := by
        simp only [L_ends, SwapProtocol.eval_ofLayer, SwapLayer.toSitePerm_zero]
        exact Prod.ext (SwapLayer.ofDisjointEdges_perm_fst E_ends hnd hadj hm2) rfl
      have hLq3 : L_ends.eval (⟨q + 3, by omega⟩, 0) = (⟨q + 2, by omega⟩, 0) := by
        simp only [L_ends, SwapProtocol.eval_ofLayer, SwapLayer.toSitePerm_zero]
        exact Prod.ext (SwapLayer.ofDisjointEdges_perm_snd E_ends hnd hadj hm2) rfl
      have hQmid_apply : ∀ (i : Fin (q + 2)),
          Q_mid.eval (⟨i.1 + 1, by omega⟩, 0) =
            (⟨(Equiv.swap (⟨0, by omega⟩ : Fin (q + 2)) ⟨q + 1, by omega⟩ i).1 + 1,
              by omega⟩, 0) := by
        intro i
        have hmem : (⟨i.1 + 1, by omega⟩ : Fin (q + 4)) ∈ S := by simp [S]; omega
        rw [SwapProtocol.eval_liftInduced_mem S (Q.mapIso eIso) hmem 0]
        have himp := (SwapProtocol.implements_iff _ _).mp (hQi.mapIso eIso)
          ⟨⟨i.1 + 1, by omega⟩, hmem⟩
        rw [himp]
        simp [Equiv.trans_apply, eIso]
      by_cases hv0 : v = ⟨0, by omega⟩
      · subst hv0
        rw [hL0]
        have hq := hQmid_apply ⟨0, by omega⟩
        simp only [Equiv.swap_apply_left] at hq
        rw [hq, hLq2]
        simp
      · by_cases hv3 : v = ⟨q + 3, by omega⟩
        · subst hv3
          rw [hLq3]
          have hq := hQmid_apply ⟨q + 1, by omega⟩
          simp only [Equiv.swap_apply_right] at hq
          rw [hq, hL1]
          simp
        · by_cases hv1 : v = ⟨1, by omega⟩
          · subst hv1
            have hnot : (⟨0, by omega⟩ : Fin (q + 4)) ∉ S := by simp [S]
            rw [hL1, SwapProtocol.eval_liftInduced_not_mem S _ hnot 0, hL0]
            have hsw : Equiv.swap (⟨0, by omega⟩ : Fin (q + 4)) ⟨q + 4 - 1, by omega⟩
                ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
              Equiv.swap_apply_of_ne_of_ne hv0 hv3
            rw [hsw]
          · by_cases hv2 : v = ⟨q + 2, by omega⟩
            · subst hv2
              have hnot : (⟨q + 3, by omega⟩ : Fin (q + 4)) ∉ S := by simp [S]
              rw [hLq2, SwapProtocol.eval_liftInduced_not_mem S _ hnot 0, hLq3]
              have hsw : Equiv.swap (⟨0, by omega⟩ : Fin (q + 4)) ⟨q + 4 - 1, by omega⟩
                  ⟨q + 2, by omega⟩ = ⟨q + 2, by omega⟩ :=
                Equiv.swap_apply_of_ne_of_ne hv0 hv3
              rw [hsw]
            · have hv_bounds : 2 ≤ v.1 ∧ v.1 ≤ q + 1 := by
                have := v.isLt
                have h0' : v.1 ≠ 0 := fun h ↦ hv0 (Fin.ext h)
                have h1' : v.1 ≠ 1 := fun h ↦ hv1 (Fin.ext h)
                have h2' : v.1 ≠ q + 2 := fun h ↦ hv2 (Fin.ext h)
                have h3' : v.1 ≠ q + 3 := fun h ↦ hv3 (Fin.ext h)
                omega
              have hnotE : v ∉ E_ends.flatMap fun e ↦ [e.1, e.2] := by
                simp only [E_ends, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
                  not_or]
                exact ⟨hv0, hv1, hv2, hv3⟩
              have hLv : L_ends.eval (v, 0) = (v, 0) := by
                simp only [L_ends, SwapProtocol.eval_ofLayer, SwapLayer.toSitePerm_zero]
                exact Prod.ext (SwapLayer.ofDisjointEdges_perm_other E_ends hnd hadj hnotE) rfl
              let idx : Fin (q + 2) := ⟨v.1 - 1, by omega⟩
              have hidx_eq : (⟨idx.1 + 1, by omega⟩ : Fin (q + 4)) = v :=
                Fin.ext (by dsimp [idx]; omega)
              have hne0 : idx ≠ ⟨0, by omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp [idx] at this; omega
              have hneq : idx ≠ ⟨q + 1, by omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp [idx] at this; omega
              have hsw_idx : Equiv.swap (⟨0, by omega⟩ : Fin (q + 2)) ⟨q + 1, by omega⟩ idx = idx :=
                Equiv.swap_apply_of_ne_of_ne hne0 hneq
              have hq : Q_mid.eval (v, 0) = (v, 0) := by
                rw [← hidx_eq, hQmid_apply idx]
                have hval : (Equiv.swap (⟨0, by omega⟩ : Fin (q + 2)) ⟨q + 1, by omega⟩ idx).1 =
                    idx.1 := congrArg Fin.val hsw_idx
                exact Prod.ext (Fin.ext (by dsimp only; rw [hval])) rfl
              rw [hLv, hq, hLv]
              have hsw_v : Equiv.swap (⟨0, by omega⟩ : Fin (q + 4)) ⟨q + 4 - 1, by omega⟩ v = v :=
                Equiv.swap_apply_of_ne_of_ne hv0 hv3
              rw [hsw_v]

/-- **Section 4 (`main.tex` L470, exact parity form)**: `π_wheel^l` can be swap-routed (even with
`a = 0` ancillas) in depth `≤ min (3 * l) (if (N / l) % 2 = 0 then N / l - 1 else N / l)`. -/
theorem swapRoutingTime_piWheel_le {N l : ℕ} (hl : 1 ≤ l) (hdvd : l ∣ N) (hq : 2 ≤ N / l) (a : ℕ) :
    swapRoutingTime (wheelGraph N) a (piWheel N l hl hdvd hq) ≤
      min (3 * l) (if (N / l) % 2 = 0 then N / l - 1 else N / l) := by
  set q := N / l
  have hN : l * q = N := Nat.mul_div_cancel' hdvd
  have hN2 : 2 ≤ N := by nlinarith
  have hconn := wheelGraph_connected N
  set π := piWheel N l hl hdvd hq
  apply le_min
  · -- Route each of the `l` pairs sequentially through the hub `none` in 3 swaps each
    have hbq_lt : ∀ b : Fin l, b.1 * q + (q - 1) < N := fun b ↦ by
      have : b.1 * q + q ≤ l * q := by nlinarith [b.isLt]
      omega
    let pairSwap (b : Fin l) : Equiv.Perm (Option (Fin N)) :=
      Equiv.swap (some ⟨b.1 * q, by nlinarith [b.isLt]⟩)
        (some ⟨b.1 * q + (q - 1), hbq_lt b⟩)
    have hpair_le : ∀ b : Fin l, swapRoutingTime (wheelGraph N) a (pairSwap b) ≤ 3 := by
      intro b
      set x : Option (Fin N) := some ⟨b.1 * q, by nlinarith [b.isLt]⟩
      set y : Option (Fin N) := some ⟨b.1 * q + (q - 1), hbq_lt b⟩
      have hxn : (wheelGraph N).Adj x none := by simp [wheelGraph_adj_iff, x]
      have hny : (wheelGraph N).Adj none y := by simp [wheelGraph_adj_iff, y]
      have hxy : x ≠ y := by simp only [x, y, ne_eq, Option.some.injEq, Fin.mk.injEq]; omega
      have hx0 : x ≠ none := Option.some_ne_none _
      have hy0 : y ≠ none := Option.some_ne_none _
      let Px := SwapProtocol.ofLayer (SwapLayer.single hxn) a
      let Py := SwapProtocol.ofLayer (SwapLayer.single hny) a
      let P3 := (Px.append Py).append Px
      have himp : P3.Implements (pairSwap b) := by
        rw [SwapProtocol.implements_iff]
        intro v
        change ((Px.append Py).append Px).eval (v, 0) = (Equiv.swap x y v, 0)
        simp only [Px, Py, SwapProtocol.eval_append, Equiv.trans_apply,
          SwapProtocol.eval_ofLayer, SwapLayer.toSitePerm_zero, SwapLayer.single_perm,
          Prod.mk.injEq, and_true]
        by_cases hvx : v = x
        · subst hvx
          rw [Equiv.swap_apply_left, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hxy.symm hy0, Equiv.swap_apply_left]
        · by_cases hvy : v = y
          · subst hvy
            rw [Equiv.swap_apply_of_ne_of_ne hxy.symm hy0, Equiv.swap_apply_right,
              Equiv.swap_apply_right, Equiv.swap_apply_right]
          · by_cases hvn : v = none
            · subst hvn
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hx0 hxy,
                Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hx0.symm hy0.symm]
            · rw [Equiv.swap_apply_of_ne_of_ne hvx hvn,
                Equiv.swap_apply_of_ne_of_ne hvn hvy,
                Equiv.swap_apply_of_ne_of_ne hvx hvn,
                Equiv.swap_apply_of_ne_of_ne hvx hvy]
      exact (swapRoutingTime_le_of_implements P3 himp).trans (by simp [P3, Px, Py])
    -- Decompose `π` as product of `pairSwap b` over `b = 0, ..., l - 1`
    let composeList (bs : List (Fin l)) : Equiv.Perm (Option (Fin N)) :=
      (bs.map pairSwap).foldl (fun p₁ p₂ : Equiv.Perm (Option (Fin N)) ↦ p₁.trans p₂) 1
    suffices hprod : ∀ k ≤ l,
        swapRoutingTime (wheelGraph N) a (composeList ((List.finRange l).take k)) ≤ 3 * k by
      have hπ_eq : π = composeList ((List.finRange l).take l) := by
        rw [List.take_of_length_le (by simp)]
        have hfold : ∀ (bs : List (Fin l)) (v : Option (Fin N)), bs.Nodup →
            composeList bs v = if ∃ b ∈ bs, pairSwap b v ≠ v then π v else v := by
          intro bs
          induction bs using List.reverseRecOn with
          | nil => intro v _; simp [composeList]
          | append_singleton bs b ih =>
            intro v hnd
            rw [List.nodup_append] at hnd
            have hnotb : b ∉ bs := fun hb ↦ hnd.2.2 b hb b (List.mem_singleton_self b) rfl
            simp only [composeList, List.map_append, List.map_singleton, List.foldl_append,
              List.foldl_cons, List.foldl_nil, Equiv.trans_apply]
            change pairSwap b (composeList bs v) = _
            rw [ih v hnd.1]
            have hpi_pair : ∀ c : Fin l, ∀ w, pairSwap c w ≠ w → pairSwap c w = π w := by
              intro c w hne
              dsimp only [pairSwap] at hne ⊢
              by_cases hw1 : w = some ⟨c.1 * q, by nlinarith [c.isLt]⟩
              · subst hw1
                rw [Equiv.swap_apply_left]
                have hmod : (c.1 * q) % (N / l) = 0 := Nat.mul_mod_left c.1 q
                rcases piWheel_some_mod_zero hl hdvd hq ⟨c.1 * q, by nlinarith [c.isLt]⟩ hmod
                  with ⟨hlt, heq⟩
                rw [show π _ = _ from heq]
              · by_cases hw2 : w = some ⟨c.1 * q + (q - 1), hbq_lt c⟩
                · subst hw2
                  rw [Equiv.swap_apply_right]
                  have hmod : (c.1 * q + (q - 1)) % (N / l) = N / l - 1 := by
                    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                  have hne0 : (c.1 * q + (q - 1)) % (N / l) ≠ 0 := by omega
                  rw [show π _ = _ from piWheel_some_mod_last hl hdvd hq _ hne0 hmod]
                  exact congrArg some (Fin.ext (by dsimp only; omega))
                · exact (hne (Equiv.swap_apply_of_ne_of_ne hw1 hw2)).elim
            have hdisj_pair : ∀ c ∈ bs, pairSwap c v ≠ v → pairSwap b (π v) = π v := by
              intro c hc hne
              have hbc : b ≠ c := fun h ↦ hnotb (h ▸ hc)
              have hcv := hpi_pair c v hne
              rw [← hcv]
              dsimp only [pairSwap] at hne ⊢
              have hv_in : v = some ⟨c.1 * q, by nlinarith [c.isLt]⟩ ∨
                  v = some ⟨c.1 * q + (q - 1), hbq_lt c⟩ := by
                by_contra h
                push Not at h
                exact hne (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
              rcases hv_in with rfl | rfl
              · rw [Equiv.swap_apply_left]
                refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
                · intro heq; simp only [Option.some.injEq, Fin.mk.injEq] at heq
                  have hmod1 : (c.1 * q + (q - 1)) % q = q - 1 := by
                    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                  have hmod2 : (b.1 * q) % q = 0 := Nat.mul_mod_left b.1 q
                  rw [heq] at hmod1; omega
                · intro heq; simp only [Option.some.injEq, Fin.mk.injEq] at heq
                  exact hbc (Fin.ext (by nlinarith))
              · rw [Equiv.swap_apply_right]
                refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
                · intro heq; simp only [Option.some.injEq, Fin.mk.injEq] at heq
                  exact hbc (Fin.ext (by nlinarith))
                · intro heq; simp only [Option.some.injEq, Fin.mk.injEq] at heq
                  have hmod1 : (c.1 * q) % q = 0 := Nat.mul_mod_left c.1 q
                  have hmod2 : (b.1 * q + (q - 1)) % q = q - 1 := by
                    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                  rw [heq] at hmod1; omega
            split_ifs with h1 h2 h2
            · rcases h1 with ⟨c, hc, hne⟩; exact hdisj_pair c hc hne
            · exfalso; apply h2; rcases h1 with ⟨c, hc, hne⟩
              exact ⟨c, List.mem_append_left _ hc, hne⟩
            · rcases h2 with ⟨c, hc, hne⟩
              rcases List.mem_append.mp hc with hcbs | hcb
              · exact (h1 ⟨c, hcbs, hne⟩).elim
              · rw [List.mem_singleton.mp hcb] at hne
                exact hpi_pair b v hne
            · by_contra hne; apply h2
              exact ⟨b, List.mem_append_right _ (List.mem_singleton_self b), hne⟩
        refine Equiv.ext fun v ↦ ?_
        rw [hfold (List.finRange l) v (List.nodup_finRange l)]
        split_ifs with h
        · rfl
        · cases v with
          | none => rfl
          | some i =>
            by_cases h0 : i.1 % q = 0
            · exfalso; apply h
              let b : Fin l := ⟨i.1 / q, Nat.div_lt_of_lt_mul (by nlinarith [i.isLt])⟩
              refine ⟨b, List.mem_finRange b, ?_⟩
              have hdiv := Nat.div_add_mod i.1 q
              have hi_eq : some i = some ⟨b.1 * q, by nlinarith [b.isLt]⟩ :=
                congrArg some (Fin.ext (by dsimp [b]; nlinarith))
              dsimp only [pairSwap]
              rw [hi_eq, Equiv.swap_apply_left]
              simp only [ne_eq, Option.some.injEq, Fin.mk.injEq]; omega
            · by_cases h1 : i.1 % q = q - 1
              · exfalso; apply h
                let b : Fin l := ⟨i.1 / q, Nat.div_lt_of_lt_mul (by nlinarith [i.isLt])⟩
                refine ⟨b, List.mem_finRange b, ?_⟩
                have hdiv := Nat.div_add_mod i.1 q
                have hi_eq : some i = some ⟨b.1 * q + (q - 1), hbq_lt b⟩ :=
                  congrArg some (Fin.ext (by dsimp [b]; nlinarith))
                dsimp only [pairSwap]
                rw [hi_eq, Equiv.swap_apply_right]
                simp only [ne_eq, Option.some.injEq, Fin.mk.injEq]; omega
              · exact piWheel_some_other hl hdvd hq i h0 h1
      rw [hπ_eq]
      exact hprod l le_rfl
    intro k hk
    induction k with
    | zero =>
      simp only [composeList, List.take_zero, List.map_nil, List.foldl_nil, mul_zero]
      exact (swapRoutingTime_le_of_implements (SwapProtocol.id _ a)
        SwapProtocol.implements_id).trans (by simp)
    | succ k ih =>
      have hk' : k < (List.finRange l).length := by simp; omega
      simp only [composeList] at ih ⊢
      rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some, List.map_append,
        List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hcomp := swapRoutingTime_le_of_comp hconn a
        ((List.map pairSwap ((List.finRange l).take k)).foldl
          (fun p₁ p₂ : Equiv.Perm (Option (Fin N)) ↦ p₁.trans p₂) 1)
        (pairSwap ((List.finRange l)[k]))
      have hih := ih (by omega)
      have hp := hpair_le ((List.finRange l)[k])
      omega
  · -- Route all `l` rim blocks in parallel
    by_cases hl1 : l = 1
    · subst hl1
      have hqN : q = N := by omega
      have h0N : 0 < N := by omega
      have hlastN : N - 1 < N := by omega
      have hpi : π = Equiv.swap (some ⟨0, h0N⟩) (some ⟨N - 1, hlastN⟩) := by
        refine Equiv.ext fun v ↦ ?_
        cases v with
        | none => rfl
        | some i =>
          have hi := i.isLt
          by_cases h0 : i.1 = 0
          · have hmod : i.1 % (N / 1) = 0 := by rw [h0]; simp
            have hi0 : some i = some ⟨0, h0N⟩ := congrArg some (Fin.ext h0)
            rcases piWheel_some_mod_zero hl hdvd hq i hmod with ⟨hlt, heq⟩
            rw [show π (some i) = _ from heq, hi0, Equiv.swap_apply_left]
            exact congrArg some (Fin.ext (by dsimp only; omega))
          · by_cases hlast : i.1 = N - 1
            · have hmod : i.1 % (N / 1) = N / 1 - 1 := by
                rw [hlast, Nat.div_one, Nat.mod_eq_of_lt (by omega)]
              have hne0 : i.1 % (N / 1) ≠ 0 := by omega
              have hil : some i = some ⟨N - 1, hlastN⟩ := congrArg some (Fin.ext hlast)
              rw [show π (some i) = _ from piWheel_some_mod_last hl hdvd hq i hne0 hmod,
                hil, Equiv.swap_apply_right]
              exact congrArg some (Fin.ext (by dsimp only; omega))
            · have hne0 : i.1 % (N / 1) ≠ 0 := by
                rw [Nat.div_one, Nat.mod_eq_of_lt (by omega)]; exact h0
              have hne1 : i.1 % (N / 1) ≠ N / 1 - 1 := by
                rw [Nat.div_one, Nat.mod_eq_of_lt (by omega)]; omega
              have hns0 : (some i : Option (Fin N)) ≠ some ⟨0, h0N⟩ := fun h ↦
                h0 (congrArg Fin.val (Option.some.inj h))
              have hnsl : (some i : Option (Fin N)) ≠ some ⟨N - 1, hlastN⟩ := fun h ↦
                hlast (congrArg Fin.val (Option.some.inj h))
              rw [show π (some i) = _ from piWheel_some_other hl hdvd hq i hne0 hne1,
                Equiv.swap_apply_of_ne_of_ne hns0 hnsl]
      have hadj : (wheelGraph N).Adj (some ⟨0, h0N⟩) (some ⟨N - 1, hlastN⟩) := by
        rw [wheelGraph_adj_iff]
        refine ⟨by simp only [ne_eq, Fin.mk.injEq]; omega, Or.inr ?_⟩
        have : N - 1 + 1 = N := by omega
        rw [this, Nat.mod_self]
      have hP := SwapProtocol.implements_ofLayer (SwapLayer.single hadj) (a := a)
      rw [SwapLayer.single_perm] at hP
      have h1 : swapRoutingTime (wheelGraph N) a π ≤ 1 := by
        rw [hpi]; exact (swapRoutingTime_le_of_implements _ hP).trans (by simp)
      split_ifs <;> omega
    · have hl2 : 2 ≤ l := by omega
      obtain ⟨Q, hQd, hQi⟩ := pathEndpointSwapProto a q hq
      let S (b : Fin l) : Set (Option (Fin N)) :=
        {v | ∃ j : Fin q, v = some ⟨b.1 * q + j.1, by nlinarith [b.isLt, j.isLt]⟩}
      have hdisj : ∀ b₁ ∈ (Finset.univ : Finset (Fin l)),
          ∀ b₂ ∈ (Finset.univ : Finset (Fin l)), b₁ ≠ b₂ → Disjoint (S b₁) (S b₂) := by
        intro b₁ _ b₂ _ hne
        rw [Set.disjoint_left]
        rintro v ⟨j₁, rfl⟩ ⟨j₂, heq⟩
        have hval := congrArg Fin.val (Option.some.inj heq)
        have : b₁.1 = b₂.1 := by nlinarith [j₁.isLt, j₂.isLt]
        exact hne (Fin.ext this)
      let eBlock (b : Fin l) : pathGraph q ≃g (wheelGraph N).induce (S b) :=
        { toFun := fun j ↦ ⟨some ⟨b.1 * q + j.1, by nlinarith [b.isLt, j.isLt]⟩, ⟨j, rfl⟩⟩
          invFun := fun x ↦ ⟨(x.1.getD ⟨0, by omega⟩).1 % q, Nat.mod_lt _ (by omega)⟩
          left_inv := fun j ↦ Fin.ext (by
            simp only [Option.getD_some]
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt])
          right_inv := fun x ↦ by
            rcases x with ⟨v, ⟨j, rfl⟩⟩
            apply Subtype.ext
            refine congrArg some (Fin.ext ?_)
            dsimp only [Option.getD_some]
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          map_rel_iff' := by
            intro j₁ j₂
            simp only [SimpleGraph.induce_adj, wheelGraph_adj_iff, pathGraph_adj, Equiv.coe_fn_mk]
            constructor
            · rintro ⟨hne, h1 | h2⟩
              · have hlt : b.1 * q + j₁.1 + 1 ≤ N := by nlinarith [b.isLt, j₁.isLt]
                by_cases heqN : b.1 * q + j₁.1 + 1 = N
                · rw [heqN, Nat.mod_self] at h1
                  have : b.1 = 0 := by nlinarith
                  have : b.1 + 1 = l := by nlinarith [b.isLt, j₁.isLt]
                  omega
                · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
              · have hlt : b.1 * q + j₂.1 + 1 ≤ N := by nlinarith [b.isLt, j₂.isLt]
                by_cases heqN : b.1 * q + j₂.1 + 1 = N
                · rw [heqN, Nat.mod_self] at h2
                  have : b.1 = 0 := by nlinarith
                  have : b.1 + 1 = l := by nlinarith [b.isLt, j₂.isLt]
                  omega
                · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
            · rintro (h | h)
              · refine ⟨fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega, Or.inl ?_⟩
                have : b.1 * q + j₁.1 + 1 = b.1 * q + j₂.1 := by omega
                rw [this, Nat.mod_eq_of_lt (by nlinarith [b.isLt, j₂.isLt])]
              · refine ⟨fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega, Or.inr ?_⟩
                have : b.1 * q + j₂.1 + 1 = b.1 * q + j₁.1 := by omega
                rw [this, Nat.mod_eq_of_lt (by nlinarith [b.isLt, j₁.isLt])] }
      let d := if q % 2 = 0 then q - 1 else q
      let P_all : SwapProtocol (wheelGraph N) a :=
        SwapProtocol.parallelDisjoint Finset.univ S hdisj d (fun b ↦ Q.mapIso (eBlock b))
      have hd_le : ∀ b ∈ (Finset.univ : Finset (Fin l)), (Q.mapIso (eBlock b)).depth ≤ d := by
        intro b _
        rw [SwapProtocol.depth_mapIso, hQd]
      have himpl : P_all.Implements π := by
        rw [SwapProtocol.implements_iff]
        intro v
        cases v with
        | none =>
          have hnot : ∀ b ∈ (Finset.univ : Finset (Fin l)), (none : Option (Fin N)) ∉ S b := by
            rintro b _ ⟨j, hj⟩; simp at hj
          exact SwapProtocol.eval_parallelDisjoint_other Finset.univ S hdisj d _ hnot 0
        | some i =>
          let b : Fin l := ⟨i.1 / q, Nat.div_lt_of_lt_mul (by nlinarith [i.isLt])⟩
          let j : Fin q := ⟨i.1 % q, Nat.mod_lt _ (by omega)⟩
          have hi_eq : i.1 = b.1 * q + j.1 := by
            have := Nat.div_add_mod i.1 q; dsimp [b, j]; nlinarith
          have hmem : (some i : Option (Fin N)) ∈ S b :=
            ⟨j, congrArg some (Fin.ext hi_eq)⟩
          rw [SwapProtocol.eval_parallelDisjoint_mem Finset.univ S hdisj d _ hd_le
            (Finset.mem_univ b) hmem 0]
          have himp_b := (SwapProtocol.implements_iff _ _).mp (hQi.mapIso (eBlock b))
            ⟨some i, hmem⟩
          rw [himp_b]
          have hinv : (eBlock b).symm ⟨some i, hmem⟩ = j := Fin.ext (by simp [eBlock, j])
          refine Prod.ext ?_ rfl
          change ((eBlock b) (Equiv.swap ⟨0, by omega⟩ ⟨q - 1, by omega⟩
            ((eBlock b).symm ⟨some i, hmem⟩))).1 = π (some i)
          rw [hinv]
          change some ⟨b.1 * q +
            (Equiv.swap (⟨0, by omega⟩ : Fin q) ⟨q - 1, by omega⟩ j).1, _⟩ = π (some i)
          by_cases h0 : i.1 % (N / l) = 0
          · have hj0 : j = ⟨0, by omega⟩ := Fin.ext h0
            rcases piWheel_some_mod_zero hl hdvd hq i h0 with ⟨hlt, heq⟩
            rw [hj0, Equiv.swap_apply_left, show π (some i) = _ from heq]
            refine congrArg some (Fin.ext ?_)
            change b.1 * q + (q - 1) = i.1 + (q - 1)
            have h0q : i.1 % q = 0 := h0
            dsimp only [b, j] at hi_eq ⊢; omega
          · by_cases h1 : i.1 % (N / l) = N / l - 1
            · have hj1 : j = ⟨q - 1, by omega⟩ := Fin.ext h1
              rw [hj1, Equiv.swap_apply_right, show π (some i) = _ from
                piWheel_some_mod_last hl hdvd hq i h0 h1]
              refine congrArg some (Fin.ext ?_)
              change b.1 * q + 0 = i.1 - (q - 1)
              have h1q : i.1 % q = q - 1 := h1
              dsimp only [b, j] at hi_eq ⊢; omega
            · have hne0 : j ≠ ⟨0, by omega⟩ := fun h ↦ h0 (congrArg Fin.val h)
              have hne1 : j ≠ ⟨q - 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
              rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1, show π (some i) = _ from
                piWheel_some_other hl hdvd hq i h0 h1]
              exact congrArg some (Fin.ext hi_eq.symm)
      exact (swapRoutingTime_le_of_implements P_all himpl).trans
        (SwapProtocol.depth_parallelDisjoint Finset.univ S hdisj d _).le

/-- **Section 4 Eq. (13)**: `π_wheel^l` is teleportation-routed in constant depth `≤ 7` (`4 ≤ a`)
along disjoint rim blocks. -/
theorem teleRoutingTime_piWheel_le {N l a : ℕ} (hl : 1 ≤ l) (hdvd : l ∣ N) (hq : 2 ≤ N / l)
    (ha : 4 ≤ a) :
    teleRoutingTime (wheelGraph N) a (piWheel N l hl hdvd hq) ≤ 7 := by
  classical
  set q := N / l
  have hN : l * q = N := Nat.mul_div_cancel' hdvd
  set π := piWheel N l hl hdvd hq
  have hi_lt : ∀ i : Fin N, i.1 % q = 0 → i.1 + (q - 1) < N := fun i h0 ↦ by
    have h1 : i.1 / q < l := Nat.div_lt_of_lt_mul (by nlinarith [i.isLt])
    have hdiv := Nat.div_add_mod i.1 q
    have : q * (i.1 / q) + q ≤ l * q := by nlinarith
    omega
  let P : ∀ v : Option (Fin N), (wheelGraph N).Walk v (π v) := fun v ↦
    match v with
    | none => Walk.nil
    | some i =>
      if h0 : i.1 % q = 0 then
        ((pathWalkAsc N i.1 (q - 1) (hi_lt i h0)).map (pathToWheel N)).copy
          (by rw [pathToWheel_apply]) (by
            rcases piWheel_some_mod_zero hl hdvd hq i h0 with ⟨hlt, heq⟩
            rw [pathToWheel_apply, show π (some i) = _ from heq])
      else if h1 : i.1 % q = q - 1 then
        have hsub_eq : i.1 - (q - 1) + (q - 1) = i.1 := by
          have := Nat.div_add_mod i.1 q; omega
        ((pathWalkAsc N (i.1 - (q - 1)) (q - 1) (by omega)).reverse.map (pathToWheel N)).copy
          (by rw [pathToWheel_apply]; exact congrArg some (Fin.ext hsub_eq)) (by
            rw [pathToWheel_apply, show π (some i) = _ from
              piWheel_some_mod_last hl hdvd hq i h0 h1])
      else
        Walk.nil.copy rfl (by exact (piWheel_some_other hl hdvd hq i h0 h1).symm)
  have hpath : ∀ v, (P v).IsPath := by
    intro v
    cases v with
    | none => exact Walk.IsPath.nil
    | some i =>
      dsimp only [P]
      by_cases h0 : i.1 % q = 0
      · simp only [h0, ↓reduceDIte]
        rw [Walk.isPath_def, Walk.support_copy, Walk.support_map]
        exact (pathWalkAsc_isPath N _ _ _).support_nodup.map (fun _ _ h ↦ by
          rw [pathToWheel_apply, pathToWheel_apply] at h; exact Option.some.inj h)
      · simp only [h0, ↓reduceDIte]
        by_cases h1 : i.1 % q = q - 1
        · simp only [h1, ↓reduceDIte]
          rw [Walk.isPath_def, Walk.support_copy, Walk.support_map]
          exact ((pathWalkAsc_isPath N _ _ _).reverse).support_nodup.map (fun _ _ h ↦ by
            rw [pathToWheel_apply, pathToWheel_apply] at h; exact Option.some.inj h)
        · simp only [h1, ↓reduceDIte]
          rw [Walk.isPath_def, Walk.support_copy]
          exact Walk.IsPath.nil.support_nodup
  refine teleRoutingTime_le_of_paths π P hpath 4 (by omega) ha ?_
  intro w
  refine card_pathIncidence_le_two_mul P hpath w 2 ?_
  cases w with
  | none =>
    have hemp : (Finset.univ.filter fun u : Option (Fin N) ↦
        0 < (P u).length ∧ none ∈ (P u).support) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u _ ⟨hpos, hmem⟩
      cases u with
      | none => change 0 < Walk.nil.length at hpos; simp at hpos
      | some i =>
        dsimp only [P] at hpos hmem
        by_cases h0 : i.1 % q = 0
        · simp only [h0, ↓reduceDIte] at hpos hmem
          rw [Walk.support_copy, Walk.support_map, List.mem_map] at hmem
          rcases hmem with ⟨_, _, heq⟩
          rw [pathToWheel_apply] at heq
          exact Option.some_ne_none _ heq
        · simp only [h0, ↓reduceDIte] at hpos hmem
          by_cases h1 : i.1 % q = q - 1
          · simp only [h1, ↓reduceDIte] at hpos hmem
            rw [Walk.support_copy, Walk.support_map, List.mem_map] at hmem
            rcases hmem with ⟨_, _, heq⟩
            rw [pathToWheel_apply] at heq
            exact Option.some_ne_none _ heq
          · simp only [h1, ↓reduceDIte] at hpos
            rw [Walk.length_copy] at hpos; simp at hpos
    convert (by rw [hemp]; simp : (Finset.univ.filter fun u : Option (Fin N) ↦
        0 < (P u).length ∧ none ∈ (P u).support).card ≤ 2)
  | some k =>
    let b := k.1 / q
    have hb_lt : b < l := Nat.div_lt_of_lt_mul (by nlinarith [k.isLt])
    let x₀ : Option (Fin N) := some ⟨b * q, by nlinarith⟩
    let x₁ : Option (Fin N) := some ⟨b * q + (q - 1), by
      have : b * q + q ≤ l * q := by nlinarith
      omega⟩
    have hsub : (Finset.univ.filter fun u : Option (Fin N) ↦
        0 < (P u).length ∧ some k ∈ (P u).support) ⊆ {x₀, x₁} := by
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨hpos, hmem⟩
      cases u with
      | none => change 0 < Walk.nil.length at hpos; simp at hpos
      | some i =>
        dsimp only [P] at hpos hmem
        by_cases h0 : i.1 % q = 0
        · simp only [h0, ↓reduceDIte] at hpos hmem
          rw [Walk.support_copy, Walk.support_map, List.mem_map] at hmem
          rcases hmem with ⟨m, hm_supp, hm_eq⟩
          rw [pathToWheel_apply] at hm_eq
          have hmk : m = k := Option.some.inj hm_eq
          subst m
          rcases Walk.mem_support_iff_exists_getVert.mp hm_supp with ⟨t, ht_eq, ht_le⟩
          rw [pathWalkAsc_length] at ht_le
          have hget : k.1 = i.1 + t := by
            have := congrArg Fin.val ht_eq
            rw [pathWalkAsc_getVert N i.1 (q - 1) (hi_lt i h0) t ht_le] at this
            exact this.symm
          have hi_div : i.1 / q = b := by
            have hd := Nat.div_add_mod i.1 q
            rw [h0, add_zero] at hd
            have hk_eq : k.1 / q = i.1 / q := by
              rw [hget, ← hd, Nat.mul_add_div (by omega : 0 < q),
                Nat.div_eq_of_lt (by omega : t < q), add_zero,
                Nat.mul_div_cancel_left _ (by omega : 0 < q)]
            exact hk_eq.symm
          have hi_eq : some i = x₀ :=
            congrArg some (Fin.ext (by
              have hd := Nat.div_add_mod i.1 q; rw [h0] at hd; dsimp [x₀]; nlinarith))
          rw [hi_eq]
          exact Finset.mem_insert_self x₀ {x₁}
        · simp only [h0, ↓reduceDIte] at hpos hmem
          by_cases h1 : i.1 % q = q - 1
          · simp only [h1, ↓reduceDIte] at hpos hmem
            rw [Walk.support_copy, Walk.support_map, List.mem_map] at hmem
            rcases hmem with ⟨m, hm_supp, hm_eq⟩
            rw [pathToWheel_apply] at hm_eq
            have hmk : m = k := Option.some.inj hm_eq
            subst m
            rw [Walk.support_reverse, List.mem_reverse] at hm_supp
            rcases Walk.mem_support_iff_exists_getVert.mp hm_supp with ⟨t, ht_eq, ht_le⟩
            rw [pathWalkAsc_length] at ht_le
            have hget : k.1 = i.1 - (q - 1) + t := by
              have := congrArg Fin.val ht_eq
              rw [pathWalkAsc_getVert N (i.1 - (q - 1)) (q - 1) _ t ht_le] at this
              exact this.symm
            have hd := Nat.div_add_mod i.1 q
            rw [h1] at hd
            have hi_sub : i.1 - (q - 1) = q * (i.1 / q) := by omega
            have hi_div : i.1 / q = b := by
              have hk_eq : k.1 / q = i.1 / q := by
                rw [hget, hi_sub, Nat.mul_add_div (by omega : 0 < q),
                  Nat.div_eq_of_lt (by omega : t < q), add_zero]
              exact hk_eq.symm
            have hi_eq : some i = x₁ := congrArg some (Fin.ext (by dsimp [x₁]; nlinarith))
            rw [hi_eq]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x₁)
          · simp only [h1, ↓reduceDIte] at hpos
            rw [Walk.length_copy] at hpos; simp at hpos
    convert (Finset.card_le_card hsub).trans Finset.card_le_two

/-- **Section 4 (`main.tex` L483–485)**: Super-diametric `Θ(√N)` per-permutation speedup on the
diameter-2 wheel graph `W_{2l² + 1}`. -/
theorem wheel_superdiametric_advantage {l a : ℕ} (hl : 2 ≤ l) (ha : 4 ≤ a) :
    let N := 2 * l ^ 2
    have hdvd : l ∣ N := ⟨2 * l, by ring⟩
    have hq : 2 ≤ N / l := by
      have : N / l = 2 * l := by dsimp [N]; rw [show 2 * l ^ 2 = l * (2 * l) by ring,
        Nat.mul_div_cancel_left _ (by omega)]
      omega
    (wheelGraph N).diam = 2 ∧
      ((2 * l - 1 : ℕ) : ℝ) / 7 ≤
        teleAdvantagePerm (wheelGraph N) a (piWheel N l (by omega) hdvd hq) := by
  intro N hdvd hq
  have hq_eq : N / l = 2 * l := by
    dsimp [N]; rw [show 2 * l ^ 2 = l * (2 * l) by ring, Nat.mul_div_cancel_left _ (by omega)]
  have hN4 : 4 ≤ N := by dsimp [N]; nlinarith
  refine ⟨wheelGraph_diam_eq hN4, ?_⟩
  rw [teleAdvantagePerm_eq]
  have hconn := wheelGraph_connected N
  have hswap := swapRoutingTime_piWheel_ge hl hdvd hq a
  rw [hq_eq] at hswap
  have hmin : min (2 * l) (2 * l - 1) = 2 * l - 1 := min_eq_right (by omega)
  rw [hmin] at hswap
  have htele := teleRoutingTime_piWheel_le (by omega) hdvd hq ha
  have htele_pos : 1 ≤ teleRoutingTime (wheelGraph N) a (piWheel N l (by omega) hdvd hq) := by
    have hsc := single_cut_locc_lower_bound hconn a (piWheel N l (by omega) hdvd hq)
      {some ⟨0, by omega⟩}
    have hqlt : N / l - 1 < N := by
      rw [hq_eq]; dsimp [N]
      have : 2 * l ≤ 2 * l ^ 2 := by nlinarith
      omega
    have hpi0 : piWheel N l (by omega) hdvd hq (some ⟨0, by omega⟩) =
        some ⟨N / l - 1, hqlt⟩ := by
      dsimp only [piWheel, Equiv.coe_fn_mk]
      simp only [Nat.zero_mod, ↓reduceDIte]
      exact congrArg some (Fin.ext (by simp))
    have hcross : (({some ⟨0, by omega⟩} : Finset (Option (Fin N))).filter fun v ↦
        piWheel N l (by omega) hdvd hq v ∉ ({some ⟨0, by omega⟩} : Finset (Option (Fin N)))).card
        = 1 := by
      simp only [Finset.filter_singleton, Finset.mem_singleton, hpi0, Option.some.injEq,
        Fin.mk.injEq]
      have : N / l - 1 ≠ 0 := by omega
      simp [this]
    rw [hcross] at hsc
    have hlo : 1 ≤ loccRoutingTime (wheelGraph N) a (piWheel N l (by omega) hdvd hq) := by
      by_contra h0
      have h0' : loccRoutingTime (wheelGraph N) a (piWheel N l (by omega) hdvd hq) = 0 := by omega
      rw [h0', zero_mul] at hsc; omega
    exact hlo.trans (loccRoutingTime_le_teleRoutingTime hconn a _)
  have hswapR : ((2 * l - 1 : ℕ) : ℝ) ≤
      (swapRoutingTime (wheelGraph N) a (piWheel N l (by omega) hdvd hq) : ℝ) := by
    exact_mod_cast hswap
  have hteleR : (teleRoutingTime (wheelGraph N) a (piWheel N l (by omega) hdvd hq) : ℝ) ≤ 7 := by
    exact_mod_cast htele
  have hposR :
      (0 : ℝ) < (teleRoutingTime (wheelGraph N) a (piWheel N l (by omega) hdvd hq) : ℝ) := by
    exact_mod_cast htele_pos
  calc ((2 * l - 1 : ℕ) : ℝ) / 7
      ≤ (swapRoutingTime (wheelGraph N) a (piWheel N l (by omega) hdvd hq) : ℝ) / 7 := by gcongr
    _ ≤ (swapRoutingTime (wheelGraph N) a (piWheel N l (by omega) hdvd hq) : ℝ) /
        (teleRoutingTime (wheelGraph N) a (piWheel N l (by omega) hdvd hq) : ℝ) := by gcongr

/-- Antipodal rim rotation on `W_{N+1}`: `some i ↦ some ((i + N / 2) % N)`, fixing hub `none`
(Section 5, `main.tex` L494–497). -/
def piWheelAnti (N : ℕ) (hN : 1 ≤ N) : Equiv.Perm (Option (Fin N)) where
  toFun v := match v with
    | none => none
    | some i => some ⟨(i.1 + N / 2) % N, Nat.mod_lt _ (by omega)⟩
  invFun v := match v with
    | none => none
    | some i => some ⟨(i.1 + N - N / 2) % N, Nat.mod_lt _ (by omega)⟩
  left_inv v := by
    cases v with
    | none => rfl
    | some i =>
      simp only [Option.some.injEq, Fin.ext_iff]
      have hi := i.isLt
      have h1 : (i.1 + N / 2) % N + N - N / 2 = (i.1 + N / 2) % N + (N - N / 2) := by omega
      rw [h1, Nat.mod_add_mod]
      have h2 : i.1 + N / 2 + (N - N / 2) = i.1 + N := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  right_inv v := by
    cases v with
    | none => rfl
    | some i =>
      simp only [Option.some.injEq, Fin.ext_iff]
      have hi := i.isLt
      have h1 : (i.1 + N - N / 2) % N + N / 2 = (i.1 + (N - N / 2)) % N + N / 2 := by
        congr 2; omega
      rw [h1, Nat.mod_add_mod]
      have h2 : i.1 + (N - N / 2) + N / 2 = i.1 + N := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- Section 5 (`main.tex` L494–497): the antipodal rim permutation on `W_{N+1}` requires `Ω(N)`
depth even under adaptive LOCC routing (`N / 2 ≤ 3 * rt_LOCC`). -/
theorem loccRoutingTime_piWheelAnti_ge {N : ℕ} (hN : 2 ≤ N) (a : ℕ) :
    N / 2 ≤ 3 * loccRoutingTime (wheelGraph N) a (piWheelAnti N (by omega)) := by
  classical
  have hconn := wheelGraph_connected N
  let X : Finset (Option (Fin N)) :=
    Finset.univ.filter fun v ↦ match v with | none => False | some i => i.1 < N / 2
  have hsc := single_cut_locc_lower_bound hconn a (piWheelAnti N (by omega)) X
  have hbd_sub : vertexBoundary (wheelGraph N) X ⊆
      {none, some ⟨N / 2, by omega⟩, some ⟨N - 1, by omega⟩} := by
    intro v hv
    rw [mem_vertexBoundary_iff] at hv
    rcases hv with ⟨hvX, u, huX, hadj⟩
    cases v with
    | none => exact Finset.mem_insert_self _ _
    | some j =>
      cases u with
      | none => simp [X] at huX
      | some i =>
        have hi : i.1 < N / 2 := (Finset.mem_filter.mp huX).2
        have hj : N / 2 ≤ j.1 := by
          by_contra hlt
          exact hvX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hlt⟩)
        rw [wheelGraph_adj_iff] at hadj
        rcases hadj.2 with h1 | h2
        · have : i.1 + 1 < N := by omega
          rw [Nat.mod_eq_of_lt this] at h1
          have hjeq : j = ⟨N / 2, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hjeq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · by_cases hjN : j.1 + 1 < N
          · rw [Nat.mod_eq_of_lt hjN] at h2; omega
          · have hjeq : j = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
            rw [hjeq]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hbd_le : (vertexBoundary (wheelGraph N) X).card ≤ 3 :=
    (Finset.card_le_card hbd_sub).trans (by
      exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le (some (⟨N / 2, by omega⟩ : Fin N))
          {some ⟨N - 1, by omega⟩}
        simp at this ⊢; omega))
  have hX_card : X.card = N / 2 := by
    have hbij : X = (Finset.range (N / 2)).attach.image fun k ↦
        (some ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ : Option (Fin N)) := by
      ext v
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      cases v with
      | none => simp
      | some i =>
        constructor
        · intro hi; exact ⟨i.1, Finset.mem_range.mpr hi, congrArg some (Fin.ext rfl)⟩
        · rintro ⟨k, hk, heq⟩
          have hki : k = i.1 := congrArg Fin.val (Option.some.inj heq)
          dsimp only; rw [← hki]; exact Finset.mem_range.mp hk
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b h; exact Subtype.ext (congrArg Fin.val (Option.some.inj h))
  have hcross : X.filter (fun v ↦ piWheelAnti N (by omega) v ∉ X) = X := by
    rw [Finset.filter_eq_self]
    intro v hv hmem
    cases v with
    | none => simp [X] at hv
    | some i =>
      have hi : i.1 < N / 2 := (Finset.mem_filter.mp hv).2
      have hpi : (i.1 + N / 2) % N < N / 2 := (Finset.mem_filter.mp hmem).2
      rw [Nat.mod_eq_of_lt (by omega)] at hpi
      omega
  rw [hcross, hX_card] at hsc
  calc N / 2 ≤ loccRoutingTime (wheelGraph N) a (piWheelAnti N (by omega)) *
        (vertexBoundary (wheelGraph N) X).card := hsc
    _ ≤ loccRoutingTime (wheelGraph N) a (piWheelAnti N (by omega)) * 3 :=
        Nat.mul_le_mul_left _ hbd_le
    _ = 3 * loccRoutingTime (wheelGraph N) a (piWheelAnti N (by omega)) := Nat.mul_comm _ _

/-- Section 5 (`main.tex` L498–499): worst-case teleportation advantage on `W_{N+1}` is `O(1)`. -/
theorem teleAdvantage_wheelGraph_le {N a : ℕ} (hN : 2 ≤ N) (ha : 3 ≤ a) :
    teleAdvantage (wheelGraph N) a ≤ 288 := by
  rw [teleAdvantage_eq]
  have hconn := wheelGraph_connected N
  have hswap : worstSwapRoutingTime (wheelGraph N) a ≤ 16 * (N + 1) := by
    have h := worstSwapRoutingTime_le_mul_card hconn ha
    simpa [Fintype.card_option] using h
  have htele : N / 2 ≤ 3 * worstTeleRoutingTime (wheelGraph N) a := by
    have h1 := loccRoutingTime_piWheelAnti_ge hN a
    have h2 := (loccRoutingTime_le_teleRoutingTime hconn a (piWheelAnti N (by omega))).trans
      (teleRoutingTime_le_worst a _)
    omega
  have htele_pos : (0 : ℝ) < (worstTeleRoutingTime (wheelGraph N) a : ℝ) := by
    exact_mod_cast (by omega : 0 < worstTeleRoutingTime (wheelGraph N) a)
  rw [div_le_iff₀ htele_pos]
  have hN_le : N + 1 ≤ 6 * (N / 2) := by omega
  have h1 :
      worstSwapRoutingTime (wheelGraph N) a ≤ 288 * worstTeleRoutingTime (wheelGraph N) a := by
    omega
  exact_mod_cast h1

end WheelExamples

end Papers.arxiv_2204_04185
