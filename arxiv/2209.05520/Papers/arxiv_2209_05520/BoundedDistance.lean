module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.DyadicShift
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-Distance Reduction (Lemma 3 / `lem:bounded-distance`)

Formalizes Lemma 3 (`lem:bounded-distance`, `main.tex:279-282`):
- `lem_bounded_distance_additive_counterexample`: Case-1 source-discrepancy counterexample showing
  that for any `0 < ε ≤ 1 / 2`, the literal unbounded-`ρ` additive `(ρ + ε)` bound fails for
  `ρ = ⌈2εC⌉₊ + 1` on a valid positive-demand instance under every bounded-distance partition.
- `liftSubSol`, `boundedDistShiftSol`, `boundedDistReduce`: derandomized polynomial-time reduction
  evaluating all `M` cyclic dyadic shifts and selecting the cheapest lifted solution via
  `intSolCost`.
- `lem_bounded_distance`: sharp multiplicative `(ρ * (1 + ε))`-approximation for all `ρ ≥ 1`.
- `lem_bounded_distance_of_bounded_rho`: sharp additive `(ρ + ε)`-approximation whenever
  `1 ≤ ρ ≤ R` (covering Theorems 1 and 2 of the paper).
-/

public section

namespace Papers.arxiv_2209_05520

open Turing.MultiTapeTM

/-! ### Case-1 Counterexample to Unbounded-`ρ` Additive `(ρ + ε)` in `lem:bounded-distance` -/

private theorem dist_mkPlane_x (a b : ℝ) : dist (mkPlane a 0) (mkPlane b 0) = |a - b| := by
  have hsq : dist (mkPlane a 0) (mkPlane b 0) ^ 2 = |a - b| ^ 2 := by
    rw [dist_sq_eq_plane, mkPlane_zero, mkPlane_zero, mkPlane_one, mkPlane_one, sq_abs]; ring
  nlinarith [dist_nonneg (x := mkPlane a 0) (y := mkPlane b 0), abs_nonneg (a - b)]

private theorem sum_map_range_eq_fin {n : ℕ} (f : ℕ → ℝ) (g : Fin n → ℝ)
    (h : ∀ i : Fin n, f i.1 = g i) : ((List.range n).map f).sum = ∑ i : Fin n, g i := by
  rw [← map_val_finRange n, List.map_map]
  have heq : (List.finRange n).map (f ∘ Fin.val) = (List.finRange n).map g :=
    List.map_congr_left fun i _ => h i
  rw [heq, ← List.sum_toFinset _ (List.nodup_finRange n)]
  have hfin : (List.finRange n).toFinset = Finset.univ := by
    ext i; simp
  rw [hfin]

/-- **Case-1 Source Note Counterexample** (`lem:bounded-distance`, `main.tex:279-282`):
For every `0 < ε ≤ 1 / 2`, there exists a valid positive-demand CVRP instance `I` (`I.n > 0`) and
an approximation ratio `ρ ≥ 1` such that for **every** partition `parts` of `I`'s terminals into
bounded-distance subinstances (`HasBoundedDistance ε`), there exist feasible `ρ`-approximate
solutions `sols U` on each part `U ∈ parts` whose lifted union on `I` is feasible yet has cost
strictly exceeding `(ρ + ε) * opt I`. -/
theorem lem_bounded_distance_additive_counterexample {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ (I : CVRPInstance) (hIn : 0 < I.n) (ρ : ℝ), I.HasPositiveDemands ∧ 1 ≤ ρ ∧
      ∀ (parts : List (List (Fin I.n))),
        parts.flatten.Perm (List.finRange I.n) →
        (∀ U ∈ parts, HasBoundedDistance ε (I.subinstance U)) →
        ∃ (sols : List (Fin I.n) → CVRPSolution),
          (∀ U ∈ parts, Feasible (I.subinstance U) (sols U) ∧
            solCost (I.subinstance U) (sols U) ≤ ρ * opt (I.subinstance U)) ∧
          Feasible I (parts.flatMap fun U =>
            (sols U).map fun t => t.map fun idx => (U.getD idx ⟨0, hIn⟩).1) ∧
          (ρ + ε) * opt I < solCost I (parts.flatMap fun U =>
            (sols U).map fun t => t.map fun idx => (U.getD idx ⟨0, hIn⟩).1) := by
  set C : ℝ := boundedDistConst ε
  have hC_ge4 : (4 : ℝ) ≤ C := by
    dsimp [C]; rw [boundedDistConst_eq]
    have hinv : (2 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
    have h1 : (2 : ℝ) ^ (2 : ℝ) ≤ (1 / ε) ^ (2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hinv (by norm_num)
    have h2 : (1 / ε) ^ (2 : ℝ) ≤ (1 / ε) ^ (1 / ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hinv
    have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    linarith
  have hCpos : 0 < C := by linarith
  let k : ℕ := Nat.ceil (2 * ε * C) + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  have hk_gt : 2 * ε * C < (k : ℝ) := by
    have h1 : 2 * ε * C ≤ (Nat.ceil (2 * ε * C) : ℝ) := Nat.le_ceil _
    have h2 : (k : ℝ) = (Nat.ceil (2 * ε * C) : ℝ) + 1 := by simp [k]
    linarith
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  let I : CVRPInstance :=
    { n := 2 * k
      depot := mkPlane 0 0
      pos := fun i => if i.1 < k then mkPlane 1 0 else mkPlane (2 * C) 0
      demand := fun _ => 1 / (2 * (k : ℝ))
      demand_nonneg := fun _ => by positivity
      demand_le_one := fun _ => by
        rw [div_le_one h2k_pos]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
        linarith }
  have hIn_pos : 0 < I.n := by dsimp [I]; omega
  have hpos_dem : I.HasPositiveDemands := fun _ => by dsimp [I]; positivity
  have hdist_val : ∀ v : Fin I.n, I.depotDist v = if v.1 < k then 1 else 2 * C := by
    intro v
    rw [CVRPInstance.depotDist_eq]
    dsimp [I]
    split_ifs
    · rw [dist_mkPlane_x, sub_zero, abs_of_pos one_pos]
    · rw [dist_mkPlane_x, sub_zero, abs_of_pos (by linarith)]
  have hopt_eq : opt I = 4 * C := by
    have hfeas1 : Feasible I [List.range (2 * k)] := by
      refine ⟨by simp [hk_pos.ne'], by simp [I], ?_⟩
      intro t ht
      rw [List.mem_singleton.mp ht, tourDemand_eq]
      have hmap : (List.range (2 * k)).map I.demandNat =
          List.replicate (2 * k) (1 / (2 * (k : ℝ))) := by
        refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
        simp only [List.length_map, List.length_range] at hi1
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        rw [I.demandNat_of_lt (show i < I.n from hi1)]
      rw [hmap, List.sum_replicate, nsmul_eq_mul]
      have hne : (2 : ℝ) * (k : ℝ) ≠ 0 := h2k_pos.ne'
      push_cast; field_simp [hne]; linarith
    have hcost1 : solCost I [List.range (2 * k)] = 4 * C := by
      rw [solCost_eq, List.map_singleton, List.sum_singleton, tourCost_eq]
      have hrange : List.range (2 * k) = List.range k ++ (List.range k).map (· + k) := by
        have h1 : List.range (k + k) = List.range k ++ (List.range k).map (k + ·) := List.range_add
        rw [show k + k = 2 * k by omega] at h1
        simpa [Nat.add_comm] using h1
      rw [hrange, List.map_append]
      have hm1 : (List.range k).map I.posNat = List.replicate k (mkPlane 1 0) := by
        refine List.ext_getElem (by simp) fun i hi1 _ => ?_
        simp only [List.length_map, List.length_range] at hi1
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        rw [I.posNat_of_lt (show i < I.n by dsimp [I]; omega)]
        simp [I, hi1]
      have hm2 : ((List.range k).map (· + k)).map I.posNat =
          List.replicate k (mkPlane (2 * C) 0) := by
        refine List.ext_getElem (by simp) fun i hi1 _ => ?_
        simp only [List.length_map, List.length_range] at hi1
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        rw [I.posNat_of_lt (show i + k < I.n by dsimp [I]; omega)]
        have hn : ¬ (i + k < k) := by omega
        simp [I, hn]
      rw [hm1, hm2]
      have hrep_walk : ∀ (m : ℕ) (a p b : Plane),
          walkCostPoints a (List.replicate (m + 1) p) b = dist a p + dist p b := by
        intro m a p b
        induction m generalizing a with
        | zero => simp
        | succ m ih => rw [List.replicate_succ, walkCostPoints_cons, ih p, dist_self, zero_add]
      have hne_app :
          List.replicate k (mkPlane 1 0) ++ List.replicate k (mkPlane (2 * C) 0) ≠ [] := by
        simp [hk_pos.ne']
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      rw [tourCostPoints_eq_walkCostPoints hne_app, hm,
        List.replicate_succ (n := m) (a := mkPlane (2 * C) 0),
        walkCostPoints_append]
      have hmid := hrep_walk m (mkPlane 0 0) (mkPlane 1 0) (mkPlane (2 * C) 0)
      have htail : ∀ r : ℕ,
          walkCostPoints (mkPlane (2 * C) 0) (List.replicate r (mkPlane (2 * C) 0))
            (mkPlane 0 0) = dist (mkPlane (2 * C) 0) (mkPlane 0 0) := by
        intro r
        induction r with
        | zero => simp
        | succ r ihr => rw [List.replicate_succ, walkCostPoints_cons, dist_self, zero_add, ihr]
      rw [show I.depot = mkPlane 0 0 from rfl, hmid, htail m,
        dist_mkPlane_x, dist_mkPlane_x, dist_mkPlane_x,
        abs_of_neg (by norm_num : (0 : ℝ) - 1 < 0),
        abs_of_neg (by linarith : (1 : ℝ) - 2 * C < 0),
        abs_of_pos (by linarith : 0 < 2 * C - 0)]
      ring
    have hopt_le : opt I ≤ 4 * C := by have := opt_le_solCost hfeas1; linarith
    have hopt_ge : 4 * C ≤ opt I := by
      obtain ⟨OPT, hOPT, hOPTc⟩ := exists_optimal I
      have hk_lt : k < I.n := by dsimp [I]; omega
      have hmem : k ∈ OPT.flatten := hOPT.covers_exact.symm.subset (List.mem_range.mpr hk_lt)
      obtain ⟨t, htOPT, hkt⟩ := List.mem_flatten.mp hmem
      have htour_ge : 4 * C ≤ tourCost I t := by
        have h2 := two_mul_dist_le_tourCostPoints (O := I.depot)
          (pts := t.map I.posNat) (List.mem_map.mpr ⟨k, hkt, rfl⟩)
        rw [I.posNat_of_lt hk_lt] at h2
        have hd := hdist_val ⟨k, hk_lt⟩
        rw [CVRPInstance.depotDist_eq] at hd
        simp only [lt_irrefl, ↓reduceIte] at hd
        rw [tourCost_eq]; linarith
      have hle : tourCost I t ≤ solCost I OPT := by
        rw [solCost_eq]
        exact List.single_le_sum (fun r hr => by
          obtain ⟨t', _, rfl⟩ := List.mem_map.mp hr; exact tourCost_nonneg I t')
          (tourCost I t) (List.mem_map.mpr ⟨t, htOPT, rfl⟩)
      linarith
    exact le_antisymm hopt_le hopt_ge
  refine ⟨I, hIn_pos, (k : ℝ), hpos_dem, by exact_mod_cast hk_pos, ?_⟩
  intro parts hperm hbd
  let v0 : Fin I.n := ⟨0, hIn_pos⟩
  let sols : List (Fin I.n) → CVRPSolution := fun U => singletonSol (I.subinstance U).n
  have hlifted : (parts.flatMap fun U =>
      (sols U).map fun t => t.map fun idx => (U.getD idx v0).1) =
      parts.flatten.map fun v => [v.1] := by
    have hU_eq : ∀ U : List (Fin I.n),
        ((sols U).map fun t => t.map fun idx => (U.getD idx v0).1) =
          U.map fun v => [v.1] := fun U => by
      dsimp only [sols]; rw [singletonSol_eq, List.map_map]
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.length_map, List.length_range, CVRPInstance.subinstance_n] at hi1
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.map_cons,
        List.map_nil, getD_of_lt _ _ hi1]
    have hgen : ∀ P : List (List (Fin I.n)),
        (P.flatMap fun U => (sols U).map fun t => t.map fun idx => (U.getD idx v0).1) =
          P.flatten.map fun v => [v.1] := by
      intro P
      induction P with
      | nil => simp
      | cons U Us ih =>
        simp only [List.flatMap_cons, List.flatten_cons, List.map_append, hU_eq U, ih]
    exact hgen parts
  refine ⟨sols, ?_, ?_, ?_⟩
  · intro U hU
    have hfeas : Feasible (I.subinstance U) (sols U) := feasible_singletonSol _
    refine ⟨hfeas, ?_⟩
    by_cases hU0 : U = []
    · have hlen0 : (I.subinstance U).n = 0 := by rw [hU0]; rfl
      have hsc : solCost (I.subinstance U) (sols U) = 0 := by
        dsimp only [sols]; rw [singletonSol_eq, hlen0]; simp [solCost_eq]
      rw [hsc]; exact mul_nonneg (by positivity) (opt_nonneg _)
    · have hU_pos : 0 < (I.subinstance U).n := List.length_pos_iff.mpr hU0
      have hnd_flat : parts.flatten.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange I.n)
      have hnd_U : U.Nodup := hnd_flat.sublist (List.sublist_flatten_of_mem hU)
      have hpure : (∀ v ∈ U, v.1 < k) ∨ (∀ v ∈ U, ¬ v.1 < k) := by
        by_contra hmix
        push Not at hmix
        obtain ⟨⟨v1, hv1U, hv1_ge⟩, ⟨v2, hv2U, hv2_lt⟩⟩ := hmix
        obtain ⟨i1, hi1, hget1⟩ := List.getElem_of_mem hv1U
        obtain ⟨i2, hi2, hget2⟩ := List.getElem_of_mem hv2U
        have hmax_ge : 2 * C ≤ (I.subinstance U).maxDist hU_pos := by
          have h1 := (I.subinstance U).le_maxDist hU_pos ⟨i1, hi1⟩
          have hd : (I.subinstance U).depotDist ⟨i1, hi1⟩ = I.depotDist v1 := by
            rw [CVRPInstance.depotDist_eq, CVRPInstance.depotDist_eq]
            change dist (I.pos (U[i1]'hi1)) I.depot = dist (I.pos v1) I.depot
            rw [hget1]
          rw [hd, hdist_val v1] at h1
          have hnot : ¬ v1.1 < k := by omega
          simp only [hnot, ↓reduceIte] at h1
          exact h1
        have hmin_le : (I.subinstance U).minDist hU_pos ≤ 1 := by
          have h2 := (I.subinstance U).minDist_le hU_pos ⟨i2, hi2⟩
          have hd : (I.subinstance U).depotDist ⟨i2, hi2⟩ = I.depotDist v2 := by
            rw [CVRPInstance.depotDist_eq, CVRPInstance.depotDist_eq]
            change dist (I.pos (U[i2]'hi2)) I.depot = dist (I.pos v2) I.depot
            rw [hget2]
          rw [hd, hdist_val v2] at h2
          simp only [hv2_lt, ↓reduceIte] at h2
          exact h2
        have hbdU := (hbd U hU hU_pos).2
        nlinarith
      have hcard_le : U.length ≤ k := by
        rcases hpure with hin | hout
        · have hsub : U.toFinset ⊆ Finset.univ.filter fun v : Fin I.n => v.1 < k := fun v hv =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin v (List.mem_toFinset.mp hv)⟩
          have hc1 : U.length = U.toFinset.card := (List.toFinset_card_of_nodup hnd_U).symm
          have hc2 : (Finset.univ.filter fun v : Fin I.n => v.1 < k).card ≤ k := by
            calc
              (Finset.univ.filter fun v : Fin I.n => v.1 < k).card
                ≤ (Finset.range k).card :=
                  Finset.card_le_card_of_injOn Fin.val
                    (fun a ha => Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
                    (fun _ _ _ _ h => Fin.ext h)
              _ = k := Finset.card_range k
          exact hc1 ▸ (Finset.card_le_card hsub).trans hc2
        · have hsub : U.toFinset ⊆ Finset.univ.filter fun v : Fin I.n => ¬ v.1 < k := fun v hv =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout v (List.mem_toFinset.mp hv)⟩
          have hc1 : U.length = U.toFinset.card := (List.toFinset_card_of_nodup hnd_U).symm
          have hc2 : (Finset.univ.filter fun v : Fin I.n => ¬ v.1 < k).card ≤ k := by
            calc
              (Finset.univ.filter fun v : Fin I.n => ¬ v.1 < k).card
                ≤ (Finset.range k).card :=
                  Finset.card_le_card_of_injOn (fun a : Fin I.n => a.1 - k)
                    (fun a ha => by
                      have hge : k ≤ a.1 := Nat.le_of_not_lt (Finset.mem_filter.mp ha).2
                      have ha2 : a.1 < 2 * k := a.2
                      exact Finset.mem_range.mpr (by dsimp only; omega))
                    (fun a ha b hb h => by
                      have ha' : k ≤ a.1 := Nat.le_of_not_lt (Finset.mem_filter.mp ha).2
                      have hb' : k ≤ b.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hb).2
                      dsimp only at h
                      exact Fin.ext (by omega))
              _ = k := Finset.card_range k
          exact hc1 ▸ (Finset.card_le_card hsub).trans hc2
      have hsc_eq : solCost (I.subinstance U) (sols U) =
          ∑ i : Fin (I.subinstance U).n, 2 * (I.subinstance U).depotDist i := by
        dsimp only [sols]; rw [singletonSol_eq, solCost_eq, List.map_map]
        exact sum_map_range_eq_fin _ _ fun i => by
          simp only [Function.comp_apply, tourCost_singleton, (I.subinstance U).posNat_of_lt i.2,
            CVRPInstance.depotDist_eq]
      have hopt_lb : ∀ i : Fin (I.subinstance U).n,
          2 * (I.subinstance U).depotDist i ≤ opt (I.subinstance U) := by
        intro i
        obtain ⟨Sopt, hSopt, hSoptc⟩ := exists_optimal (I.subinstance U)
        have hmem : i.1 ∈ Sopt.flatten := hSopt.covers_exact.symm.subset (List.mem_range.mpr i.2)
        obtain ⟨t, htS, hit⟩ := List.mem_flatten.mp hmem
        have h1 : 2 * (I.subinstance U).depotDist i ≤ tourCost (I.subinstance U) t := by
          have h2 := two_mul_dist_le_tourCostPoints (O := (I.subinstance U).depot)
            (pts := t.map (I.subinstance U).posNat) (List.mem_map.mpr ⟨i.1, hit, rfl⟩)
          rw [(I.subinstance U).posNat_of_lt i.2, ← CVRPInstance.depotDist_eq] at h2
          rw [tourCost_eq]; exact h2
        have h2 : tourCost (I.subinstance U) t ≤ solCost (I.subinstance U) Sopt := by
          rw [solCost_eq]
          exact List.single_le_sum (fun r hr => by
            obtain ⟨t', _, rfl⟩ := List.mem_map.mp hr; exact tourCost_nonneg _ t')
            (tourCost (I.subinstance U) t) (List.mem_map.mpr ⟨t, htS, rfl⟩)
        linarith
      rw [hsc_eq]
      calc
        ∑ i : Fin (I.subinstance U).n, 2 * (I.subinstance U).depotDist i
          ≤ ∑ _i : Fin (I.subinstance U).n, opt (I.subinstance U) :=
            Finset.sum_le_sum fun i _ => hopt_lb i
        _ = ((U.length : ℕ) : ℝ) * opt (I.subinstance U) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
        _ ≤ (k : ℝ) * opt (I.subinstance U) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (opt_nonneg _)
  · rw [hlifted]
    refine ⟨?_, ?_, ?_⟩
    · intro t ht; obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht; simp
    · have hflat : (parts.flatten.map fun v : Fin I.n => [v.1]).flatten =
          parts.flatten.map Fin.val := by
        induction parts.flatten with
        | nil => simp
        | cons v vs ih => simp [ih]
      rw [hflat]
      simpa [map_val_finRange I.n] using hperm.map Fin.val
    · intro t ht
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht
      rw [tourDemand_singleton, I.demandNat_of_lt v.2]
      exact I.demand_le_one v
  · rw [hlifted, solCost_eq, List.map_map]
    have hsum_eq : (parts.flatten.map (tourCost I ∘ fun v : Fin I.n => [v.1])).sum =
        ((List.finRange I.n).map (tourCost I ∘ fun v : Fin I.n => [v.1])).sum :=
      (hperm.map _).sum_eq
    rw [hsum_eq]
    have hfin_sum : ((List.finRange I.n).map (tourCost I ∘ fun v : Fin I.n => [v.1])).sum =
        ∑ v : Fin I.n, 2 * I.depotDist v := by
      have h1 : (List.finRange I.n).map (tourCost I ∘ fun v : Fin I.n => [v.1]) =
          (List.range I.n).map fun i => tourCost I [i] := by
        rw [← map_val_finRange I.n, List.map_map]; rfl
      rw [h1]
      exact sum_map_range_eq_fin _ _ fun v => by
        rw [tourCost_singleton, I.posNat_of_lt v.2, CVRPInstance.depotDist_eq]
    rw [hfin_sum]
    have htotal : ∑ v : Fin I.n, 2 * I.depotDist v = 2 * (k : ℝ) + 4 * (k : ℝ) * C := by
      have hsplit : ∑ v : Fin I.n, 2 * I.depotDist v =
          (∑ v : Fin I.n with v.1 < k, (2 : ℝ)) +
          (∑ v : Fin I.n with ¬ v.1 < k, (4 * C : ℝ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin I.n => v.1 < k)]
        congr 1
        · refine Finset.sum_congr rfl fun v hv => ?_
          have hlt := (Finset.mem_filter.mp hv).2
          rw [hdist_val v]; simp [hlt]
        · refine Finset.sum_congr rfl fun v hv => ?_
          have hge := (Finset.mem_filter.mp hv).2
          rw [hdist_val v]; simp [hge]; ring
      rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hcard1 : (Finset.univ.filter fun v : Fin I.n => v.1 < k).card = k := by
        refine (Finset.card_bij (fun (v : Fin I.n) _ => v.1)
          (fun v hv => Finset.mem_range.mpr (Finset.mem_filter.mp hv).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun i hi => ⟨⟨i, by dsimp [I]; have := Finset.mem_range.mp hi; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)).trans
          (Finset.card_range k)
      have hcard2 : (Finset.univ.filter fun v : Fin I.n => ¬ v.1 < k).card = k := by
        have htot : (Finset.univ.filter fun v : Fin I.n => v.1 < k).card +
            (Finset.univ.filter fun v : Fin I.n => ¬ v.1 < k).card =
              (Finset.univ : Finset (Fin I.n)).card := by
          simpa [Finset.sum_const] using
            Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin I.n)))
              (p := fun v : Fin I.n => v.1 < k) (f := fun _ => (1 : ℕ))
        rw [hcard1, Finset.card_univ, Fintype.card_fin] at htot
        have hIn_eq : I.n = 2 * k := rfl
        omega
      rw [hcard1, hcard2]; ring
    rw [htotal, hopt_eq]
    nlinarith

/-! ### Derandomized Polynomial-Time Bounded-Distance Reduction (`lem:bounded-distance`) -/

/-- Lift a subinstance solution `S_sub` back to original terminal indices stored in `origIdx`. -/
@[expose] def liftSubSol (origIdx : List ℕ) (S_sub : CVRPSolution) : CVRPSolution :=
  S_sub.map fun t => t.map fun k => origIdx.getD k 0

/-- Solution constructed for a single cyclic dyadic shift `s < M` by running `alg_bd` on each
nonempty bounded-distance part (plus zero-cost singletons for any depot-coincident terminals). -/
@[expose] def boundedDistShiftSol (M : ℕ) (alg_bd : RatCVRPInput → CVRPSolution)
    (x : RatCVRPInput) (s : ℕ) : CVRPSolution :=
  let indexed := x.2.zipIdx
  let zeroTours := (indexed.filter fun p => decide (ratSqDist x.1 p.1.1 = 0)).map fun p => [p.2]
  let posEntries := indexed.filter fun p => decide (0 < ratSqDist x.1 p.1.1)
  let tagged := posEntries.map fun p => (p, dyadicPartTag M s (dyadicAnnulus (ratSqDist x.1 p.1.1)))
  let uniqTags := dedupByEq (tagged.map Prod.snd)
  let partSols := uniqTags.flatMap fun tag =>
    let bucket := (tagged.filter fun e => decide (e.2 = tag)).map Prod.fst
    let subInput : RatCVRPInput := (x.1, bucket.map Prod.fst)
    let origIdx : List ℕ := bucket.map Prod.snd
    liftSubSol origIdx (alg_bd subInput)
  zeroTours ++ partSols

/-- Derandomized bounded-distance reduction: tries all `M` cyclic dyadic shifts `s ∈ {0, ..., M-1}`
and returns the cheapest lifted solution under integer-scaled Euclidean distance `intSolCost`. -/
@[expose] def boundedDistReduce (M prec : ℕ) (alg_bd : RatCVRPInput → CVRPSolution)
    (x : RatCVRPInput) : CVRPSolution :=
  let D := commonDen x
  let cands := (List.range M).map (boundedDistShiftSol M alg_bd x)
  argminBy (intSolCost prec D x) (fun a b => decide (a < b))
    (boundedDistShiftSol M alg_bd x 0) cands

private theorem computableInPolyTime_liftSubSol :
    ComputableInPolyTime (fun p : List ℕ × CVRPSolution => liftSubSol p.1 p.2)
      (encPair (encList encNat) encCVRPSolution) encCVRPSolution := by
  let encP := encPair (encList encNat) encCVRPSolution
  have hget := ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat) 0
    (ComputableInPolyTime.fst (encList encNat) encNat)
    (ComputableInPolyTime.snd (encList encNat) encNat)
  have htour := ComputableInPolyTime.mapWith hget
    (ComputableInPolyTime.fst (encList encNat) (encList encNat))
    (ComputableInPolyTime.snd (encList encNat) (encList encNat))
  have hsol := ComputableInPolyTime.mapWith htour
    (ComputableInPolyTime.fst (encList encNat) encCVRPSolution)
    (ComputableInPolyTime.snd (encList encNat) encCVRPSolution)
  exact computableInPolyTime_congr hsol fun _ => rfl

private theorem computableInPolyTime_dyadicPartTag (M s : ℕ) :
    ComputableInPolyTime (dyadicPartTag M s) encIntBin (encPair encIntBin encBool) := by
  have hq := (computableInPolyTime_intFloorDivNat M).comp
    (ComputableInPolyTime.intBin_sub' ComputableInPolyTime.id'
      (ComputableInPolyTime.const (encIn := encIntBin) (encOut := encIntBin) (s : ℤ)))
  have hb := ComputableInPolyTime.decide_eq' (computableInPolyTime_intModNat M)
    (ComputableInPolyTime.const (encIn := encIntBin) (encOut := encNat) s)
  exact computableInPolyTime_congr (hq.prod hb) fun _ => rfl

theorem computableInPolyTime_boundedDistShiftSol (M s : ℕ)
    {alg_bd : RatCVRPInput → CVRPSolution}
    (halg : ComputableInPolyTime alg_bd encCVRPInput encCVRPSolution) :
    ComputableInPolyTime (fun x : RatCVRPInput => boundedDistShiftSol M alg_bd x s)
      encCVRPInput encCVRPSolution := by
  let encEntry := encPair encTerminal encUnary
  let encTag := encPair encIntBin encBool
  let encTagged := encPair encEntry encTag
  have hdep := ComputableInPolyTime.fst encRatPoint (encList encTerminal)
  have hterms := ComputableInPolyTime.snd encRatPoint (encList encTerminal)
  have hidx := (ComputableInPolyTime.zipIdx encTerminal).comp hterms
  have hsq := computableInPolyTime_ratSqDist.comp
    ((hdep.comp (ComputableInPolyTime.fst encCVRPInput encEntry)).prod
      ((ComputableInPolyTime.fst encRatPoint encRat).comp
        ((ComputableInPolyTime.fst encTerminal encUnary).comp
          (ComputableInPolyTime.snd encCVRPInput encEntry))))
  have hzero_pred : ComputableInPolyTime
      (fun p : RatCVRPInput × ((RatPoint × ℚ) × ℕ) => decide (ratSqDist p.1.1 p.2.1.1 = 0))
      (encPair encCVRPInput encEntry) encBool :=
    computableInPolyTime_congr
      (ComputableInPolyTime.decide_eq' hsq
        (ComputableInPolyTime.const (encIn := encPair encCVRPInput encEntry) (encOut := encRat) 0))
      fun _ => rfl
  have hpos_pred : ComputableInPolyTime
      (fun p : RatCVRPInput × ((RatPoint × ℚ) × ℕ) => decide (0 < ratSqDist p.1.1 p.2.1.1))
      (encPair encCVRPInput encEntry) encBool :=
    computableInPolyTime_congr
      (ComputableInPolyTime.rat_lt.comp
        ((ComputableInPolyTime.const (encIn := encPair encCVRPInput encEntry)
          (encOut := encRat) 0).prod hsq))
      fun _ => rfl
  have hsing : ComputableInPolyTime (fun p : (RatPoint × ℚ) × ℕ => [p.2])
      encEntry (encList encNat) :=
    computableInPolyTime_congr
      ((ComputableInPolyTime.cons encNat).comp
        ((ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.snd encTerminal encUnary)).prod
          (ComputableInPolyTime.const (encIn := encEntry) (encOut := encList encNat) [])))
      fun _ => rfl
  have hzero_tours := (ComputableInPolyTime.map hsing).comp
    (ComputableInPolyTime.filterWith hzero_pred ComputableInPolyTime.id' hidx)
  have hpos_entries := ComputableInPolyTime.filterWith hpos_pred ComputableInPolyTime.id' hidx
  have htag_body := (ComputableInPolyTime.snd encCVRPInput encEntry).prod
    ((computableInPolyTime_dyadicPartTag M s).comp (computableInPolyTime_dyadicAnnulus.comp hsq))
  have htagged := ComputableInPolyTime.mapWith htag_body ComputableInPolyTime.id' hpos_entries
  have huniq := (computableInPolyTime_dedupByEq encTag).comp
    ((ComputableInPolyTime.map (ComputableInPolyTime.snd encEntry encTag)).comp htagged)
  -- Given `((depot, tagged), tag)`, filter bucket, run `alg_bd`, and lift!
  let encPar := encPair encRatPoint (encList encTagged)
  let encParT := encPair encPar encTag
  have hpar_dep := (ComputableInPolyTime.fst encRatPoint (encList encTagged)).comp
    (ComputableInPolyTime.fst encPar encTag)
  have hpar_tagged := (ComputableInPolyTime.snd encRatPoint (encList encTagged)).comp
    (ComputableInPolyTime.fst encPar encTag)
  have hpar_tag := ComputableInPolyTime.snd encPar encTag
  have hflt_test := ComputableInPolyTime.decide_eq'
    ((ComputableInPolyTime.snd encEntry encTag).comp (ComputableInPolyTime.snd encTag encTagged))
    (ComputableInPolyTime.fst encTag encTagged)
  have hflt := ComputableInPolyTime.filterWith hflt_test hpar_tag hpar_tagged
  have hbucket := (ComputableInPolyTime.map (ComputableInPolyTime.fst encEntry encTag)).comp hflt
  have hsubIn := hpar_dep.prod
    ((ComputableInPolyTime.map (ComputableInPolyTime.fst encTerminal encUnary)).comp hbucket)
  have horigIdx := (ComputableInPolyTime.map
    (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd encTerminal encUnary))).comp hbucket
  have hpart_sol := computableInPolyTime_liftSubSol.comp (horigIdx.prod (halg.comp hsubIn))
  have hpart_sols := ComputableInPolyTime.flatMapWith hpart_sol (hdep.prod htagged) huniq
  have hfull := (ComputableInPolyTime.listAppend (encList encNat)).comp
    (hzero_tours.prod hpart_sols)
  exact computableInPolyTime_congr hfull fun x => by
    unfold boundedDistShiftSol
    simp only [Function.comp_apply, List.map_map]
    rfl

theorem computableInPolyTime_boundedDistReduce (M prec : ℕ)
    {alg_bd : RatCVRPInput → CVRPSolution}
    (halg : ComputableInPolyTime alg_bd encCVRPInput encCVRPSolution) :
    ComputableInPolyTime (boundedDistReduce M prec alg_bd) encCVRPInput encCVRPSolution := by
  have hcands : ComputableInPolyTime
      (fun x : RatCVRPInput => (List.range M).map (boundedDistShiftSol M alg_bd x))
      encCVRPInput (encList encCVRPSolution) :=
    ComputableInPolyTime.mapConst (List.range M) fun s _ =>
      computableInPolyTime_boundedDistShiftSol M s halg
  have hinit := computableInPolyTime_boundedDistShiftSol M 0 halg
  have hscore := computableInPolyTime_intSolCost prec
  have harg := computableInPolyTime_argminBy
    (encIn := encCVRPInput) (encA := encCVRPSolution) (encB := encNat)
    (score := fun x S => intSolCost prec (commonDen x) x S)
    (lt := fun a b : ℕ => decide (a < b)) hcands hinit hscore ComputableInPolyTime.binary_lt
  exact computableInPolyTime_congr harg fun _ => rfl

/-- Correctness of a single cyclic dyadic shift `boundedDistShiftSol M alg_bd x s`. -/
private theorem boundedDistShiftSol_spec {ε ρ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ (2 : ℝ) ^ (-100 : ℤ))
    {P : RatCVRPInput → Prop}
    (hP_sub : ∀ (x : RatCVRPInput) (l : List (RatPoint × ℚ)), l.Sublist x.2 → P x → P (x.1, l))
    {alg_bd : RatCVRPInput → CVRPSolution}
    (halg : ∀ y (hy : y.ValidNonneg), P y → HasBoundedDistance ε (y.toInstance hy) →
      Feasible (y.toInstance hy) (alg_bd y) ∧
        solCost (y.toInstance hy) (alg_bd y) ≤ ρ * opt (y.toInstance hy))
    (x : RatCVRPInput) (hx : x.ValidNonneg) (hPx : P x)
    {s : ℕ} (hs : s < Nat.ceil (96 / ε)) :
    let M := Nat.ceil (96 / ε)
    let I := x.toInstance hx
    let posList : List (Fin I.n) :=
      (List.finRange I.n).filter fun v => decide (0 < ratSqDist x.1 (x.2.get v).1)
    let Ipos := I.subinstance posList
    let jOf : Fin Ipos.n → ℤ := fun u => dyadicAnnulus (ratSqDist x.1 (x.2.get (posList.get u)).1)
    let partOf (tag : ℤ × Bool) : List (Fin Ipos.n) :=
      (List.finRange Ipos.n).filter fun u => decide (dyadicPartTag M s (jOf u) = tag)
    let tagsOf : Finset (ℤ × Bool) :=
      Finset.univ.image fun u : Fin Ipos.n => dyadicPartTag M s (jOf u)
    Feasible I (boundedDistShiftSol M alg_bd x s) ∧
      solCost I (boundedDistShiftSol M alg_bd x s) ≤
        ρ * ∑ tag ∈ tagsOf, opt (Ipos.subinstance (partOf tag)) := by
  intro M I posList Ipos jOf partOf tagsOf
  have hM_ge : 2 ≤ M := by
    have h1 : (2 : ℝ) ≤ 96 / ε := by
      have : ε ≤ 1 := hε1.trans (by norm_num)
      rw [le_div_iff₀ hε0]; linarith
    have h2 : (2 : ℝ) ≤ (M : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have h2M_le_C : (2 : ℝ) ^ M ≤ boundedDistConst ε := two_pow_le_boundedDistConst hε0 hε1
  let indexed := x.2.zipIdx
  let zeroEntries := indexed.filter fun p => decide (ratSqDist x.1 p.1.1 = 0)
  let zeroTours := zeroEntries.map fun p => [p.2]
  let posEntries := indexed.filter fun p => decide (0 < ratSqDist x.1 p.1.1)
  let tagged := posEntries.map fun p => (p, dyadicPartTag M s (dyadicAnnulus (ratSqDist x.1 p.1.1)))
  let uniqTags := dedupByEq (tagged.map Prod.snd)
  let bucketOf (tag : ℤ × Bool) := (tagged.filter fun e => decide (e.2 = tag)).map Prod.fst
  let getX (v : Fin I.n) : RatPoint × ℚ := x.2.get v
  let getPos (u : Fin Ipos.n) : Fin I.n := posList.get u
  have hindexed_eq : indexed = (List.finRange I.n).map fun v : Fin I.n => (getX v, v.1) := by
    dsimp only [indexed]
    refine List.ext_getElem (by simp [I]) fun i hi1 hi2 => ?_
    simp only [List.getElem_zipIdx, Nat.zero_add, List.getElem_map, List.getElem_finRange]
    rfl
  have hposEntries_eq : posEntries = posList.map fun v => (getX v, v.1) := by
    dsimp only [posEntries, posList]
    rw [hindexed_eq, List.filter_map]; rfl
  have hzeroEntries_eq : zeroEntries =
      ((List.finRange I.n).filter fun v => decide (ratSqDist x.1 (getX v).1 = 0)).map
        fun v => (getX v, v.1) := by
    dsimp only [zeroEntries]
    rw [hindexed_eq, List.filter_map]; rfl
  have hjOf_spec : ∀ u : Fin Ipos.n,
      (2 : ℝ) ^ (jOf u) ≤ Ipos.depotDist u ∧ Ipos.depotDist u < (2 : ℝ) ^ (jOf u + 1) := by
    intro u
    have hu_mem : getPos u ∈ posList := List.get_mem posList u
    have hq_pos : 0 < ratSqDist x.1 (getX (getPos u)).1 :=
      of_decide_eq_true (List.mem_filter.mp hu_mem).2
    have hsp := dyadicAnnulus_spec hq_pos
    have hd_eq : Ipos.depotDist u =
        Real.sqrt ((ratSqDist x.1 (getX (getPos u)).1 : ℚ) : ℝ) := by
      rw [CVRPInstance.depotDist_eq]
      change dist (ratPointToPlane (getX (getPos u)).1) (ratPointToPlane x.1) = _
      rw [dist_comm, ← Real.sqrt_sq dist_nonneg, dist_ratPointToPlane_sq]
    rw [hd_eq]; exact hsp
  have hbucket_eq : ∀ tag : ℤ × Bool,
      bucketOf tag = (partOf tag).map fun u => (getX (getPos u), (getPos u).1) := by
    intro tag
    have hpos_fin : posEntries =
        (List.finRange Ipos.n).map fun u : Fin Ipos.n =>
          (getX (getPos u), (getPos u).1) := by
      rw [hposEntries_eq]
      refine List.ext_getElem
        (by simp only [List.length_map, List.length_finRange, Ipos, CVRPInstance.subinstance_n])
        fun k hk1 hk2 => ?_
      simp only [List.getElem_map, List.getElem_finRange]
      rfl
    dsimp only [bucketOf, tagged, partOf]
    rw [hpos_fin, List.map_map, List.filter_map, List.map_map]
    rfl
  have huniq_nd : uniqTags.Nodup := nodup_dedupByEq _
  have huniq_mem : ∀ tag : ℤ × Bool, tag ∈ uniqTags ↔ tag ∈ tagsOf := by
    intro tag
    rw [mem_dedupByEq]
    constructor
    · intro h
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      rw [hposEntries_eq] at hp
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
      obtain ⟨k, hk, hgetk⟩ := List.getElem_of_mem hv
      have hkI : k < Ipos.n := hk
      refine Finset.mem_image.mpr ⟨⟨k, hkI⟩, Finset.mem_univ _, ?_⟩
      change dyadicPartTag M s (dyadicAnnulus (ratSqDist x.1 (getX (getPos ⟨k, hkI⟩)).1)) =
        dyadicPartTag M s (dyadicAnnulus (ratSqDist x.1 (getX v).1))
      have hpg : getPos ⟨k, hkI⟩ = v := hgetk
      rw [hpg]
    · intro h
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h
      refine List.mem_map.mpr ⟨((getX (getPos u), (getPos u).1),
        dyadicPartTag M s (jOf u)), ?_, rfl⟩
      refine List.mem_map.mpr ⟨(getX (getPos u), (getPos u).1), ?_, rfl⟩
      rw [hposEntries_eq]
      exact List.mem_map.mpr ⟨getPos u, List.get_mem posList u, rfl⟩
  have hsub_props : ∀ tag ∈ uniqTags,
      let b := bucketOf tag
      let subIn : RatCVRPInput := (x.1, b.map Prod.fst)
      let origIdx : List ℕ := b.map Prod.snd
      ∃ hsub_val : subIn.ValidNonneg,
        subIn.toInstance hsub_val = Ipos.subinstance (partOf tag) ∧
        Feasible (subIn.toInstance hsub_val) (alg_bd subIn) ∧
        solCost (subIn.toInstance hsub_val) (alg_bd subIn) ≤
          ρ * opt (Ipos.subinstance (partOf tag)) ∧
        (∀ t ∈ liftSubSol origIdx (alg_bd subIn), t ≠ [] ∧ tourDemand I t ≤ 1) ∧
        ((liftSubSol origIdx (alg_bd subIn)).flatten).Perm origIdx ∧
        solCost I (liftSubSol origIdx (alg_bd subIn)) =
          solCost (subIn.toInstance hsub_val) (alg_bd subIn) := by
    intro tag htag b subIn origIdx
    have hb_sub : (b.map Prod.fst).Sublist x.2 := by
      have h1 : b.Sublist posEntries := by
        dsimp only [b, bucketOf, tagged]
        have hflt := (List.filter_sublist (l := posEntries.map fun p =>
          (p, dyadicPartTag M s (dyadicAnnulus (ratSqDist x.1 p.1.1))))
          (p := fun e => decide (e.2 = tag))).map Prod.fst
        have hid : (posEntries.map fun p =>
            (p, dyadicPartTag M s (dyadicAnnulus (ratSqDist x.1 p.1.1)))).map Prod.fst =
            posEntries := by
          rw [List.map_map]; exact List.map_id posEntries
        rwa [hid] at hflt
      have h2 : posEntries.Sublist indexed := List.filter_sublist
      have h3 : (indexed.map Prod.fst) = x.2 := by simp [indexed]
      exact ((h1.trans h2).map Prod.fst).trans (by rw [h3])
    have hsub_val : subIn.ValidNonneg := fun p hp => hx p (hb_sub.subset hp)
    have hsub_P : P subIn := hP_sub x (b.map Prod.fst) hb_sub hPx
    have hget_b : ∀ (k : ℕ) (hk1 : k < (b.map Prod.fst).length) (hk2 : k < (partOf tag).length),
        (b.map Prod.fst)[k]'hk1 = getX (getPos ((partOf tag)[k]'hk2)) := by
      intro k hk1 hk2
      rw [List.getElem_map]
      dsimp only [b]
      simp only [hbucket_eq tag, List.getElem_map]
    have hinst_eq : subIn.toInstance hsub_val = Ipos.subinstance (partOf tag) := by
      have hlen : (b.map Prod.fst).length = (partOf tag).length := by
        dsimp only [b]; rw [hbucket_eq tag, List.length_map, List.length_map]
      refine CVRPInstance.ext hlen rfl ?_ ?_
      · refine Function.hfunext (congrArg Fin hlen) fun i j hij => ?_
        have hval : i.1 = j.1 := (Fin.heq_ext_iff hlen).mp hij
        have hi_lt : i.1 < (partOf tag).length := hval ▸ j.2
        rw [heq_eq_eq]
        change ratPointToPlane ((b.map Prod.fst)[i.1]'i.2).1 =
          ratPointToPlane (getX (getPos ((partOf tag).get j))).1
        rw [hget_b i.1 i.2 hi_lt]
        simp only [hval]; rfl
      · refine Function.hfunext (congrArg Fin hlen) fun i j hij => ?_
        have hval : i.1 = j.1 := (Fin.heq_ext_iff hlen).mp hij
        have hi_lt : i.1 < (partOf tag).length := hval ▸ j.2
        rw [heq_eq_eq]
        change (((b.map Prod.fst)[i.1]'i.2).2 : ℝ) =
          ((getX (getPos ((partOf tag).get j))).2 : ℝ)
        rw [hget_b i.1 i.2 hi_lt]
        simp only [hval]; rfl
    have hbd_sub : HasBoundedDistance ε (subIn.toInstance hsub_val) := by
      rw [hinst_eq]
      intro hpos
      have hr := dyadicPartTag_ratio_le hM_ge hs jOf hjOf_spec (partOf tag) tag
        (fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2) hpos
      exact ⟨hr.1, hr.2.trans (mul_le_mul_of_nonneg_right h2M_le_C hr.1.le)⟩
    obtain ⟨hfeas_sub, hcost_sub⟩ := halg subIn hsub_val hsub_P hbd_sub
    have hcost_sub' : solCost (subIn.toInstance hsub_val) (alg_bd subIn) ≤
        ρ * opt (Ipos.subinstance (partOf tag)) :=
      hcost_sub.trans_eq (by rw [hinst_eq])
    have horig_len : origIdx.length = (subIn.toInstance hsub_val).n := by
      simp [origIdx, subIn]
    have hpart_len : origIdx.length = (partOf tag).length := by
      dsimp only [origIdx, b]; rw [hbucket_eq tag, List.length_map, List.length_map]
    have horig_get : ∀ k, (hk : k < (subIn.toInstance hsub_val).n) →
        origIdx.getD k 0 < I.n ∧
        I.posNat (origIdx.getD k 0) = (subIn.toInstance hsub_val).posNat k ∧
        I.demandNat (origIdx.getD k 0) = (subIn.toInstance hsub_val).demandNat k := by
      intro k hk
      have hk' : k < origIdx.length := horig_len.symm ▸ hk
      have hkl : k < (partOf tag).length := hpart_len ▸ hk'
      have hget_orig : origIdx.getD k 0 = (getPos ((partOf tag)[k]'hkl)).1 := by
        rw [getD_of_lt _ _ hk', List.getElem_map]
        dsimp only [b]
        simp only [hbucket_eq tag, List.getElem_map]
      rw [hget_orig]
      have hltI : (getPos ((partOf tag)[k]'hkl)).1 < I.n :=
        (getPos ((partOf tag)[k]'hkl)).2
      refine ⟨hltI, ?_, ?_⟩
      · rw [I.posNat_of_lt hltI, (subIn.toInstance hsub_val).posNat_of_lt hk]
        change ratPointToPlane (getX ⟨(getPos ((partOf tag)[k]'hkl)).1, hltI⟩).1 =
          ratPointToPlane ((b.map Prod.fst)[k]'hk).1
        rw [hget_b k hk hkl]
      · rw [I.demandNat_of_lt hltI, (subIn.toInstance hsub_val).demandNat_of_lt hk]
        change ((getX ⟨(getPos ((partOf tag)[k]'hkl)).1, hltI⟩).2 : ℝ) =
          (((b.map Prod.fst)[k]'hk).2 : ℝ)
        rw [hget_b k hk hkl]
    refine ⟨hsub_val, hinst_eq, hfeas_sub, hcost_sub', ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
      refine ⟨by simp [hfeas_sub.nonempty_tours t0 ht0], ?_⟩
      rw [tourDemand_eq, List.map_map]
      have hdem_eq : t0.map (I.demandNat ∘ fun k => origIdx.getD k 0) =
          t0.map (subIn.toInstance hsub_val).demandNat :=
        List.map_congr_left fun k hk => (horig_get k (hfeas_sub.mem_lt ht0 hk)).2.2
      rw [hdem_eq, ← tourDemand_eq]
      exact hfeas_sub.cap t0 ht0
    · have hflat : (liftSubSol origIdx (alg_bd subIn)).flatten =
          (alg_bd subIn).flatten.map fun k => origIdx.getD k 0 := by
        dsimp only [liftSubSol]
        have hgen : ∀ L : CVRPSolution,
            (L.map fun t => t.map fun k => origIdx.getD k 0).flatten =
              L.flatten.map fun k => origIdx.getD k 0 := by
          intro L; induction L with
          | nil => simp
          | cons t0 ts ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
        exact hgen (alg_bd subIn)
      rw [hflat]
      have hp1 := hfeas_sub.covers_exact.map fun k => origIdx.getD k 0
      have hrange : (List.range (subIn.toInstance hsub_val).n).map (fun k => origIdx.getD k 0) =
          origIdx := by
        refine List.ext_getElem (by simp [horig_len]) fun k hk1 hk2 => ?_
        simp only [List.length_map, List.length_range] at hk1
        have hk' : k < origIdx.length := horig_len.symm ▸ hk1
        simp only [List.getElem_map, List.getElem_range, getD_of_lt _ _ hk']
      rwa [hrange] at hp1
    · dsimp only [liftSubSol]
      rw [solCost_eq, solCost_eq, List.map_map]
      congr 1
      refine List.map_congr_left fun t0 ht0 => ?_
      simp only [Function.comp_apply, tourCost_eq, List.map_map]
      have hpos_eq : t0.map (I.posNat ∘ fun k => origIdx.getD k 0) =
          t0.map (subIn.toInstance hsub_val).posNat :=
        List.map_congr_left fun k hk => (horig_get k (hfeas_sub.mem_lt ht0 hk)).2.1
      rw [hpos_eq]; rfl
  have hzero_cost : solCost I zeroTours = 0 := by
    rw [solCost_eq]
    refine List.sum_eq_zero fun r hr => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    rw [hzeroEntries_eq] at hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    have hsq0 : ratSqDist x.1 (x.2.get v).1 = 0 := of_decide_eq_true (List.mem_filter.mp hv).2
    rw [tourCost_singleton, I.posNat_of_lt v.2]
    have hd0 : dist (I.pos v) I.depot = 0 := by
      have hsq : dist (I.pos v) I.depot ^ 2 = 0 := by
        change dist (ratPointToPlane (x.2.get v).1) (ratPointToPlane x.1) ^ 2 = 0
        rw [dist_comm, dist_ratPointToPlane_sq, hsq0]; simp
      exact sq_eq_zero_iff.mp hsq
    change 2 * dist (I.pos v) I.depot = 0
    rw [hd0, mul_zero]
  have hpartSols_cost :
      solCost I (uniqTags.flatMap fun tag =>
        liftSubSol ((bucketOf tag).map Prod.snd) (alg_bd (x.1, (bucketOf tag).map Prod.fst))) ≤
      ρ * ∑ tag ∈ tagsOf, opt (Ipos.subinstance (partOf tag)) := by
    have hflat_cost : ∀ L : List (ℤ × Bool),
        (∀ tag ∈ L, tag ∈ uniqTags) →
        solCost I (L.flatMap fun tag =>
          liftSubSol ((bucketOf tag).map Prod.snd) (alg_bd (x.1, (bucketOf tag).map Prod.fst))) ≤
        (L.map fun tag => ρ * opt (Ipos.subinstance (partOf tag))).sum := by
      intro L hL
      induction L with
      | nil => simp [solCost_eq]
      | cons tag tags ih =>
        rw [List.flatMap_cons, solCost_append, List.map_cons, List.sum_cons]
        obtain ⟨_, _, _, hcost, _, _, hlift_c⟩ := hsub_props tag (hL tag List.mem_cons_self)
        have h2 := ih fun t ht => hL t (List.mem_cons_of_mem _ ht)
        linarith
    have h1 := hflat_cost uniqTags fun _ h => h
    have hsum_eq : (uniqTags.map fun tag => ρ * opt (Ipos.subinstance (partOf tag))).sum =
        ρ * ∑ tag ∈ tagsOf, opt (Ipos.subinstance (partOf tag)) := by
      rw [← List.sum_toFinset _ huniq_nd, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext tag; rw [List.mem_toFinset, huniq_mem]
    linarith
  refine ⟨?_, ?_⟩
  · unfold boundedDistShiftSol
    change Feasible I (zeroTours ++ uniqTags.flatMap fun tag =>
      liftSubSol ((bucketOf tag).map Prod.snd) (alg_bd (x.1, (bucketOf tag).map Prod.fst)))
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with hz | hp
      · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hz; simp
      · obtain ⟨tag, htag, htl⟩ := List.mem_flatMap.mp hp
        obtain ⟨_, _, _, _, hne_cap, _, _⟩ := hsub_props tag htag
        exact (hne_cap t htl).1
    · rw [List.flatten_append]
      have hz_flat : zeroTours.flatten =
          ((List.finRange I.n).filter fun v => decide (ratSqDist x.1 (getX v).1 = 0)).map
            Fin.val := by
        dsimp only [zeroTours]
        rw [hzeroEntries_eq, List.map_map]
        have hgen : ∀ L : List (Fin I.n),
            (L.map fun v : Fin I.n => [v.1]).flatten = L.map Fin.val := by
          intro L; induction L with
          | nil => simp
          | cons v vs ih => simp [ih]
        exact hgen _
      have hp_flat : (uniqTags.flatMap fun tag =>
            liftSubSol ((bucketOf tag).map Prod.snd)
              (alg_bd (x.1, (bucketOf tag).map Prod.fst))).flatten.Perm
          (posList.map Fin.val) := by
        have h1 : ∀ L : List (ℤ × Bool), (∀ tag ∈ L, tag ∈ uniqTags) →
            (L.flatMap fun tag =>
              liftSubSol ((bucketOf tag).map Prod.snd)
                (alg_bd (x.1, (bucketOf tag).map Prod.fst))).flatten.Perm
            (L.flatMap fun tag => (bucketOf tag).map Prod.snd) := by
          intro L hL
          induction L with
          | nil => simp
          | cons tag tags ih =>
            simp only [List.flatMap_cons, List.flatten_append]
            obtain ⟨_, _, _, _, _, hperm_t, _⟩ := hsub_props tag (hL tag List.mem_cons_self)
            exact hperm_t.append (ih fun t ht => hL t (List.mem_cons_of_mem _ ht))
        have hperm1 := h1 uniqTags fun _ h => h
        have hperm2 : (uniqTags.flatMap fun tag => (bucketOf tag).map Prod.snd).Perm
            (posList.map Fin.val) := by
          have h2 : (uniqTags.flatMap fun tag => (bucketOf tag).map Prod.snd) =
              ((uniqTags.flatMap fun tag => tagged.filter fun e => decide (e.2 = tag)).map
                fun e => e.1.2) := by
            have hgen : ∀ L : List (ℤ × Bool),
                L.flatMap (fun tag => (bucketOf tag).map Prod.snd) =
                  (L.flatMap fun tag => tagged.filter fun e => decide (e.2 = tag)).map
                    fun e => e.1.2 := by
              intro L; induction L with
              | nil => simp
              | cons tag tags ih =>
                rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ih]
                congr 1; dsimp only [bucketOf]; rw [List.map_map]; rfl
            exact hgen uniqTags
          rw [h2]
          have htag_perm :
              (uniqTags.flatMap fun tag => tagged.filter fun e => decide (e.2 = tag)).Perm
              tagged := by
            refine List.perm_iff_count.mpr fun e => ?_
            have hcnt_flat : ∀ (L : List (ℤ × Bool)),
                (L.flatMap fun tag => tagged.filter fun x => decide (x.2 = tag)).count e =
                  (L.map fun tag => (tagged.filter fun x => decide (x.2 = tag)).count e).sum := by
              intro L; induction L with
              | nil => simp
              | cons t ts ih => simp [List.flatMap_cons, List.count_append, ih]
            rw [hcnt_flat]
            by_cases he : e ∈ tagged
            · have he2 : e.2 ∈ uniqTags := by
                rw [mem_dedupByEq]; exact List.mem_map.mpr ⟨e, he, rfl⟩
              have hterm : ∀ tag ∈ uniqTags,
                  (tagged.filter fun x => decide (x.2 = tag)).count e =
                    if tag = e.2 then tagged.count e else 0 := by
                intro tag _
                by_cases h1 : tag = e.2
                · subst h1
                  simp only [↓reduceIte, List.count_filter, decide_true]
                · simp only [h1, ↓reduceIte, List.count_eq_zero]
                  intro hmem
                  exact h1 (of_decide_eq_true (List.mem_filter.mp hmem).2).symm
              rw [← List.sum_toFinset _ huniq_nd,
                Finset.sum_congr rfl (fun t ht => hterm t (List.mem_toFinset.mp ht)),
                Finset.sum_ite_eq' uniqTags.toFinset e.2]
              simp only [List.mem_toFinset.mpr he2, ↓reduceIte]
            · have hzero : ∀ tag ∈ uniqTags,
                  (tagged.filter fun x => decide (x.2 = tag)).count e = 0 := fun tag _ =>
                List.count_eq_zero.mpr fun hmem => he (List.mem_filter.mp hmem).1
              rw [← List.sum_toFinset _ huniq_nd,
                Finset.sum_congr rfl (fun t ht => hzero t (List.mem_toFinset.mp ht)),
                Finset.sum_const_zero, List.count_eq_zero.mpr he]
          have hmap_perm := htag_perm.map fun e => e.1.2
          have hrhs : tagged.map (fun e => e.1.2) = posList.map Fin.val := by
            dsimp only [tagged]; rw [hposEntries_eq, List.map_map, List.map_map]; rfl
          rwa [hrhs] at hmap_perm
        exact hperm1.trans hperm2
      rw [hz_flat]
      have hpart_fin :
          (((List.finRange I.n).filter fun v => decide (ratSqDist x.1 (getX v).1 = 0)) ++
          posList).Perm (List.finRange I.n) := by
        dsimp only [posList]
        have hcompl : ∀ v : Fin I.n,
            decide (0 < ratSqDist x.1 (x.2.get v).1) =
              !decide (ratSqDist x.1 (getX v).1 = 0) := by
          intro v
          have hnn : 0 ≤ ratSqDist x.1 (getX v).1 := ratSqDist_nonneg _ _
          change decide (0 < ratSqDist x.1 (getX v).1) = !decide (ratSqDist x.1 (getX v).1 = 0)
          by_cases h0 : ratSqDist x.1 (getX v).1 = 0
          · simp [h0]
          · have hpos : 0 < ratSqDist x.1 (getX v).1 := lt_of_le_of_ne hnn (Ne.symm h0)
            simp [h0, hpos]
        simp_rw [hcompl]
        have hgen : ∀ (L : List (Fin I.n)) (p : Fin I.n → Bool),
            (L.filter p ++ L.filter fun v => !p v).Perm L := by
          intro L p; induction L with
          | nil => simp
          | cons a as ih =>
            cases hpa : p a <;> simp only [List.filter_cons, hpa, Bool.not_false, Bool.not_true,
              ↓reduceIte, Bool.false_eq_true, List.cons_append]
            · exact List.perm_middle.trans (ih.cons a)
            · exact ih.cons a
        exact hgen _ _
      have hmap_fin := hpart_fin.map Fin.val
      rw [List.map_append, map_val_finRange] at hmap_fin
      exact (hp_flat.append_left _).trans hmap_fin
    · intro t ht
      rcases List.mem_append.mp ht with hz | hp
      · obtain ⟨p, hpz, rfl⟩ := List.mem_map.mp hz
        rw [hzeroEntries_eq] at hpz
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hpz
        rw [tourDemand_singleton, I.demandNat_of_lt v.2]
        exact I.demand_le_one v
      · obtain ⟨tag, htag, htl⟩ := List.mem_flatMap.mp hp
        obtain ⟨_, _, _, _, hne_cap, _, _⟩ := hsub_props tag htag
        exact (hne_cap t htl).2
  · unfold boundedDistShiftSol
    rw [solCost_append, hzero_cost, zero_add]
    exact hpartSols_cost

/-- **Lemma 3 (`lem:bounded-distance`, multiplicative form, `main.tex:279-282`)**:
For any sufficiently small `0 < ε ≤ 2 ^ (-100)`, any subset-closed input class `P`, and any
polynomial-time `ρ`-approximation algorithm (`ρ ≥ 1`) on `P ∧ HasBoundedDistance ε`,
`boundedDistReduce` is a polynomial-time `(ρ * (1 + ε))`-approximation algorithm on `P`. -/
theorem lem_bounded_distance {ε ρ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ (2 : ℝ) ^ (-100 : ℤ))
    (hρ : 1 ≤ ρ)
    {P : RatCVRPInput → Prop}
    (hP_sub : ∀ (x : RatCVRPInput) (l : List (RatPoint × ℚ)), l.Sublist x.2 → P x → P (x.1, l))
    {alg_bd : RatCVRPInput → CVRPSolution}
    (halg : IsPolyTimeApprox
      (fun x => P x ∧ ∀ hx : x.ValidNonneg, HasBoundedDistance ε (x.toInstance hx)) ρ alg_bd) :
    IsPolyTimeApprox P (ρ * (1 + ε))
      (boundedDistReduce (Nat.ceil (96 / ε)) (Nat.ceil (8 / ε) + 2) alg_bd) := by
  set M := Nat.ceil (96 / ε)
  set prec := Nat.ceil (8 / ε) + 2
  have hε_le1 : ε ≤ 1 := hε1.trans (by norm_num)
  have hM_ge : 2 ≤ M := by
    have h1 : (2 : ℝ) ≤ 96 / ε := by rw [le_div_iff₀ hε0]; linarith
    have h2 : (2 : ℝ) ≤ (M : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hprec_ge : 2 ≤ prec := by dsimp [prec]; omega
  refine ⟨computableInPolyTime_boundedDistReduce M prec halg.1, ?_⟩
  intro x hx hPx
  set I := x.toInstance hx
  have halg_unpacked : ∀ y (hy : y.ValidNonneg), P y → HasBoundedDistance ε (y.toInstance hy) →
      Feasible (y.toInstance hy) (alg_bd y) ∧
        solCost (y.toInstance hy) (alg_bd y) ≤ ρ * opt (y.toInstance hy) :=
    fun y hy hPy hbd => halg.2 y hy ⟨hPy, fun _ => hbd⟩
  let posList : List (Fin I.n) :=
    (List.finRange I.n).filter fun v => decide (0 < ratSqDist x.1 (x.2.get v).1)
  let Ipos := I.subinstance posList
  let jOf : Fin Ipos.n → ℤ := fun u => dyadicAnnulus (ratSqDist x.1 (x.2.get (posList.get u)).1)
  have hjOf_spec : ∀ u : Fin Ipos.n,
      (2 : ℝ) ^ (jOf u) ≤ Ipos.depotDist u ∧ Ipos.depotDist u < (2 : ℝ) ^ (jOf u + 1) := by
    intro u
    have hu_mem : posList.get u ∈ posList := List.get_mem posList u
    have hq_pos : 0 < ratSqDist x.1 (x.2.get (posList.get u)).1 :=
      of_decide_eq_true (List.mem_filter.mp hu_mem).2
    have hsp := dyadicAnnulus_spec hq_pos
    have hd_eq : Ipos.depotDist u =
        Real.sqrt ((ratSqDist x.1 (x.2.get (posList.get u)).1 : ℚ) : ℝ) := by
      rw [CVRPInstance.depotDist_eq]
      change dist (ratPointToPlane (x.2.get (posList.get u)).1) (ratPointToPlane x.1) = _
      rw [dist_comm, ← Real.sqrt_sq dist_nonneg, dist_ratPointToPlane_sq]
    rw [hd_eq]; exact hsp
  obtain ⟨s_star, hs_star, hgood⟩ := exists_good_dyadic_shift Ipos hM_ge jOf hjOf_spec
  have hopt_pos_le : opt Ipos ≤ opt I := by
    obtain ⟨OPT, hOPT_feas, hOPT_cost⟩ := exists_optimal I
    have hpos_nd : posList.Nodup := (List.nodup_finRange I.n).filter _
    let isPosNat (i : ℕ) : Bool :=
      if h : i < I.n then decide (0 < ratSqDist x.1 (x.2.get ⟨i, h⟩).1) else false
    let reindex (i : ℕ) : ℕ :=
      if h : i < I.n then posList.idxOf ⟨i, h⟩ else 0
    let S_pos : CVRPSolution :=
      (OPT.map fun t => (t.filter isPosNat).map reindex).filter fun t => !t.isEmpty
    have hpos_mem : ∀ i, isPosNat i = true → ∃ h : i < I.n, ⟨i, h⟩ ∈ posList := by
      intro i hi
      have hlt : i < I.n := by by_contra h; simp [isPosNat, h] at hi
      refine ⟨hlt, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩⟩
      simp only [isPosNat, hlt, ↓reduceDIte] at hi
      exact hi
    have hre_pos : ∀ i, isPosNat i = true → Ipos.posNat (reindex i) = I.posNat i := by
      intro i hi
      obtain ⟨hlt, hmem⟩ := hpos_mem i hi
      have hidx_lt : posList.idxOf ⟨i, hlt⟩ < posList.length := List.idxOf_lt_length_iff.mpr hmem
      have hget : posList[posList.idxOf ⟨i, hlt⟩]'hidx_lt = ⟨i, hlt⟩ := List.getElem_idxOf hidx_lt
      simp only [reindex, hlt, ↓reduceDIte]
      rw [Ipos.posNat_of_lt hidx_lt, I.posNat_of_lt hlt]
      change I.pos (posList[posList.idxOf ⟨i, hlt⟩]'hidx_lt) = I.pos ⟨i, hlt⟩
      rw [hget]
    have hre_dem : ∀ i, isPosNat i = true → Ipos.demandNat (reindex i) = I.demandNat i := by
      intro i hi
      obtain ⟨hlt, hmem⟩ := hpos_mem i hi
      have hidx_lt : posList.idxOf ⟨i, hlt⟩ < posList.length := List.idxOf_lt_length_iff.mpr hmem
      have hget : posList[posList.idxOf ⟨i, hlt⟩]'hidx_lt = ⟨i, hlt⟩ := List.getElem_idxOf hidx_lt
      simp only [reindex, hlt, ↓reduceDIte]
      rw [Ipos.demandNat_of_lt hidx_lt, I.demandNat_of_lt hlt]
      change I.demand (posList[posList.idxOf ⟨i, hlt⟩]'hidx_lt) = I.demand ⟨i, hlt⟩
      rw [hget]
    have hSpos_feas : Feasible Ipos S_pos := by
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        have hne := (List.mem_filter.mp ht).2
        simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hne
        exact hne
      · have hflt_ne : ∀ L : List (List ℕ), (L.filter fun t => !t.isEmpty).flatten = L.flatten := by
          intro L; induction L with
          | nil => simp
          | cons t ts ih =>
            cases t with
            | nil => simp [ih]
            | cons a as => simp [ih]
        dsimp only [S_pos]
        rw [hflt_ne]
        have hflat_map : (OPT.map fun t => (t.filter isPosNat).map reindex).flatten =
            (OPT.flatten.filter isPosNat).map reindex := by
          have hgen : ∀ L : CVRPSolution,
              (L.map fun t => (t.filter isPosNat).map reindex).flatten =
                (L.flatten.filter isPosNat).map reindex := by
            intro L; induction L with
            | nil => simp
            | cons t ts ih => simp [List.flatten_cons, List.filter_append, List.map_append, ih]
          exact hgen OPT
        rw [hflat_map]
        have hperm1 := (hOPT_feas.covers_exact.filter isPosNat).map reindex
        have hrng : (List.range I.n).filter isPosNat = posList.map Fin.val := by
          dsimp only [posList]
          rw [← map_val_finRange I.n, List.filter_map]
          congr 1
          refine List.filter_congr fun v _ => by
            simp only [Function.comp_apply, isPosNat, v.2, ↓reduceDIte]
            rfl
        have hmap_re : (posList.map Fin.val).map reindex = List.range Ipos.n := by
          rw [List.map_map]
          refine List.ext_getElem (by simp [Ipos]) fun k hk1 hk2 => ?_
          simp only [List.length_map] at hk1
          simp only [List.getElem_map, List.getElem_range, Function.comp_apply, reindex,
            (posList[k]).2, ↓reduceDIte]
          exact idxOf_getElem_of_nodup hpos_nd k hk1
        rw [hrng, hmap_re] at hperm1
        exact hperm1
      · intro t ht
        obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp (List.mem_filter.mp ht).1
        rw [tourDemand_eq, List.map_map]
        have heq : (t0.filter isPosNat).map (Ipos.demandNat ∘ reindex) =
            (t0.filter isPosNat).map I.demandNat :=
          List.map_congr_left fun i hi => hre_dem i (List.mem_filter.mp hi).2
        rw [heq]
        have hsub : ((t0.filter isPosNat).map I.demandNat).Sublist (t0.map I.demandNat) :=
          List.filter_sublist.map I.demandNat
        have hle := List.Sublist.sum_le_sum hsub fun d hd => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd; exact I.demandNat_nonneg i
        have hcap := hOPT_feas.cap t0 ht0
        rw [tourDemand_eq] at hcap
        exact hle.trans hcap
    have hSpos_cost : solCost Ipos S_pos ≤ opt I := by
      rw [← hOPT_cost, solCost_eq, solCost_eq]
      dsimp only [S_pos]
      have hflt_sum : ∀ L : List (List ℕ),
          ((L.filter fun t => !t.isEmpty).map (tourCost Ipos)).sum =
            (L.map (tourCost Ipos)).sum := by
        intro L; induction L with
        | nil => simp
        | cons t ts ih =>
          cases t with
          | nil => simp [tourCost_nil, ih]
          | cons a as => simp [ih]
      rw [hflt_sum, List.map_map]
      refine List.sum_le_sum fun t0 _ => ?_
      simp only [Function.comp_apply, tourCost_eq, List.map_map]
      have hpos_eq : (t0.filter isPosNat).map (Ipos.posNat ∘ reindex) =
          (t0.filter isPosNat).map I.posNat :=
        List.map_congr_left fun i hi => hre_pos i (List.mem_filter.mp hi).2
      rw [hpos_eq]
      exact tourCostPoints_sublist_le (List.filter_sublist.map I.posNat)
    exact (opt_le_solCost hSpos_feas).trans hSpos_cost
  set D := commonDen x
  set cands := (List.range M).map (boundedDistShiftSol M alg_bd x)
  set S_out := argminBy (intSolCost prec D x) (fun a b => decide (a < b))
    (boundedDistShiftSol M alg_bd x 0) cands
  have hS_out_mem : ∃ s < M, S_out = boundedDistShiftSol M alg_bd x s := by
    rcases argminBy_mem (intSolCost prec D x) (fun a b => decide (a < b))
        (boundedDistShiftSol M alg_bd x 0) cands with h0 | hm
    · exact ⟨0, by omega, h0⟩
    · obtain ⟨s, hs, heq⟩ := List.mem_map.mp hm
      exact ⟨s, List.mem_range.mp hs, heq.symm⟩
  obtain ⟨s_out, hs_out, hS_out_eq⟩ := hS_out_mem
  have hfeas_out : Feasible I S_out := by
    rw [hS_out_eq]
    exact (boundedDistShiftSol_spec hε0 hε1 hP_sub halg_unpacked x hx hPx hs_out).1
  have hstar_spec := boundedDistShiftSol_spec hε0 hε1 hP_sub halg_unpacked x hx hPx hs_star
  have hstar_cost : solCost I (boundedDistShiftSol M alg_bd x s_star) ≤
      ρ * (1 + 48 / (M : ℝ)) * opt I := by
    have h1 := hstar_spec.2
    have h2 : ∑ tag ∈ Finset.univ.image (fun u : Fin Ipos.n => dyadicPartTag M s_star (jOf u)),
        opt (Ipos.subinstance ((List.finRange Ipos.n).filter fun u =>
          decide (dyadicPartTag M s_star (jOf u) = tag))) ≤
        (1 + 48 / (M : ℝ)) * opt I :=
      hgood.trans (mul_le_mul_of_nonneg_left hopt_pos_le (by positivity))
    have h3 : ρ * (∑ tag ∈ Finset.univ.image (fun u : Fin Ipos.n => dyadicPartTag M s_star (jOf u)),
        opt (Ipos.subinstance ((List.finRange Ipos.n).filter fun u =>
          decide (dyadicPartTag M s_star (jOf u) = tag)))) ≤
        ρ * ((1 + 48 / (M : ℝ)) * opt I) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  have harg_le : intSolCost prec D x S_out ≤
      intSolCost prec D x (boundedDistShiftSol M alg_bd x s_star) :=
    (argminBy_le_init_and_mem (intSolCost prec D x) (boundedDistShiftSol M alg_bd x 0) cands).2
      _ (List.mem_map.mpr ⟨s_star, List.mem_range.mpr hs_star, rfl⟩)
  have hb_out := (intSolCost_bounds hprec_ge x hx S_out (fun t ht i hi => hfeas_out.mem_lt ht hi)).1
  have hb_star := (intSolCost_bounds hprec_ge x hx (boundedDistShiftSol M alg_bd x s_star)
    (fun t ht i hi => hstar_spec.1.mem_lt ht hi)).2
  have hscale_pos : (0 : ℝ) < (prec : ℝ) * (D : ℝ) := by
    have hDpos : 0 < D := commonDen_pos x
    positivity
  have hcost_ratio : (1 - 1 / (prec : ℝ)) * solCost I S_out ≤
      solCost I (boundedDistShiftSol M alg_bd x s_star) := by
    have hleR : (intSolCost prec D x S_out : ℝ) ≤
        (intSolCost prec D x (boundedDistShiftSol M alg_bd x s_star) : ℝ) := by
      exact_mod_cast harg_le
    have h1 : (1 - 1 / (prec : ℝ)) * ((prec : ℝ) * (D : ℝ)) * solCost I S_out ≤
        ((prec : ℝ) * (D : ℝ)) * solCost I (boundedDistShiftSol M alg_bd x s_star) := by
      linarith
    nlinarith
  have hM_bound : 48 / (M : ℝ) ≤ ε / 2 := by
    have hM_ge_96 : 96 / ε ≤ (M : ℝ) := Nat.le_ceil _
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    rw [div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 2)]
    rw [div_le_iff₀ hε0] at hM_ge_96
    linarith
  have hprec_bound : 1 / (prec : ℝ) ≤ ε / 8 := by
    have hprec_ge_8 : 8 / ε ≤ (prec : ℝ) := by
      have h1 : 8 / ε ≤ (Nat.ceil (8 / ε) : ℝ) := Nat.le_ceil _
      have h2 : (prec : ℝ) = (Nat.ceil (8 / ε) : ℝ) + 2 := by simp [prec]
      linarith
    have hppos : (0 : ℝ) < (prec : ℝ) := by positivity
    rw [div_le_div_iff₀ hppos (by norm_num : (0 : ℝ) < 8)]
    rw [div_le_iff₀ hε0] at hprec_ge_8
    linarith
  have hfinal : solCost I S_out ≤ ρ * (1 + ε) * opt I := by
    have h1 : (1 - ε / 8) * solCost I S_out ≤ (1 - 1 / (prec : ℝ)) * solCost I S_out :=
      mul_le_mul_of_nonneg_right (by linarith) (solCost_nonneg I S_out)
    have h2 : ρ * (1 + 48 / (M : ℝ)) * opt I ≤ ρ * (1 + ε / 2) * opt I := by
      have : (1 + 48 / (M : ℝ)) ≤ (1 + ε / 2) := by linarith
      have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ ρ by linarith)
      exact mul_le_mul_of_nonneg_right this (opt_nonneg I)
    have h3 : (1 - ε / 8) * solCost I S_out ≤ ρ * (1 + ε / 2) * opt I := by linarith
    have h4 : (1 + ε / 2) ≤ (1 - ε / 8) * (1 + ε) := by nlinarith
    have h5 : ρ * (1 + ε / 2) * opt I ≤ (1 - ε / 8) * (ρ * (1 + ε) * opt I) := by
      have h4' := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ ρ by linarith)
      have h4'' := mul_le_mul_of_nonneg_right h4' (opt_nonneg I)
      linarith
    have hpos_f : 0 < 1 - ε / 8 := by linarith
    nlinarith
  exact ⟨hfeas_out, hfinal⟩

/-- **Lemma 3 (`lem:bounded-distance`, bounded-`ρ` additive form, `main.tex:279-282`)**:
Whenever the bounded-distance approximation ratio satisfies `1 ≤ ρ ≤ R` (covering every
application in the paper: `ρ = 1 + ε` in Theorem 2 and `ρ = 2 + ε` in Theorem 1), scaling
`ε' := min (ε / R) (2 ^ (-100))` yields a polynomial-time `(ρ + ε)`-approximation algorithm. -/
theorem lem_bounded_distance_of_bounded_rho {ε ρ R : ℝ} (hε0 : 0 < ε) (hρ1 : 1 ≤ ρ) (hρR : ρ ≤ R)
    {P : RatCVRPInput → Prop}
    (hP_sub : ∀ (x : RatCVRPInput) (l : List (RatPoint × ℚ)), l.Sublist x.2 → P x → P (x.1, l))
    {alg_bd : RatCVRPInput → CVRPSolution}
    (halg : IsPolyTimeApprox
      (fun x => P x ∧ ∀ hx : x.ValidNonneg,
        HasBoundedDistance (min (ε / R) ((2 : ℝ) ^ (-100 : ℤ))) (x.toInstance hx)) ρ alg_bd) :
    ∃ alg : RatCVRPInput → CVRPSolution, IsPolyTimeApprox P (ρ + ε) alg := by
  set ε' := min (ε / R) ((2 : ℝ) ^ (-100 : ℤ))
  have hR_pos : 0 < R := by linarith
  have hε'_pos : 0 < ε' := lt_min (div_pos hε0 hR_pos) (zpow_pos (by norm_num) _)
  have hε'_small : ε' ≤ (2 : ℝ) ^ (-100 : ℤ) := min_le_right _ _
  have hε'_le_div : ε' ≤ ε / R := min_le_left _ _
  have hmult := lem_bounded_distance hε'_pos hε'_small hρ1 hP_sub halg
  refine ⟨_, hmult.1, fun x hx hPx => ?_⟩
  obtain ⟨hfeas, hcost⟩ := hmult.2 x hx hPx
  refine ⟨hfeas, hcost.trans ?_⟩
  have hratio : ρ * (1 + ε') ≤ ρ + ε := by
    have h1 : ρ * ε' ≤ R * (ε / R) := mul_le_mul hρR hε'_le_div hε'_pos.le hR_pos.le
    rw [mul_div_cancel₀ _ hR_pos.ne'] at h1
    linarith
  exact mul_le_mul_of_nonneg_right hratio (opt_nonneg _)

end Papers.arxiv_2209_05520
