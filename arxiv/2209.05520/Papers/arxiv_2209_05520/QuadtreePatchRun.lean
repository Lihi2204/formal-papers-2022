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

public import Papers.arxiv_2209_05520.QuadtreePatchPhases12
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted Dissection Portal Snapping (Phase 3) and Zero-Cost Parity Reduction (Phase 4)

Completes Phases 3 and 4 of Arora's 2D shifted dissection patching pipeline on top of
`QuadtreePatchPhases12`:

- `phase3a_snap_vert`, `phase3b_snap_horiz`: power-of-two level-`lev2` portal snapping
  (`m0 = 2^k_m`), preserving open-segment bounds `≤ r0` and mutual orthogonality.
- `phase4_reduce_all`: zero-cost single-point parity reduction yielding `IsPortalAligned` and
  `IsCrossingBounded`.
-/

public section

namespace Papers.arxiv_2209_05520

open Cslib.Algorithms.Lean.Euler

/-! ### Phase 3: Power-of-Two Level-`lev2` Portal Snapping -/

/-- Decidable check whether a vertical bridge on `x = u` is already at a level-`lev2 h u` portal. -/
@[expose] noncomputable def isVPortal (h k_m u : ℕ) (e : GVert × GVert) : Bool :=
  by classical exact decide (∃ k : ℕ,
    (vBridgeCoord e).2 = (k : ℝ) * ((2 ^ lev2 h u : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ))

/-- Decidable check whether a horizontal bridge on `y = v` is already at a level-`lev2 h v`
portal. -/
@[expose] noncomputable def isHPortal (h k_m v : ℕ) (e : GVert × GVert) : Bool :=
  by classical exact decide (∃ k : ℕ,
    (hBridgeCoord e).2 = (k : ℝ) * ((2 ^ lev2 h v : ℕ) : ℝ) / (2 * ((2 ^ k_m : ℕ) : ℝ)))

theorem vCorner_isVPortal {h k_m u m : ℕ} {e : GVert × GVert}
    (hy : (vBridgeCoord e).2 = ((m * (2 * 2 ^ lev2 h u) : ℕ) : ℝ)) :
    isVPortal h k_m u e = true := by
  classical
  simp only [isVPortal, decide_eq_true_eq]
  refine ⟨m * (2 * 2 ^ k_m), ?_⟩
  rw [hy]; push_cast; field_simp

theorem hCorner_isHPortal {h k_m v m : ℕ} {e : GVert × GVert}
    (hx : (hBridgeCoord e).2 = ((m * 2 ^ lev2 h v : ℕ) : ℝ)) :
    isHPortal h k_m v e = true := by
  classical
  simp only [isHPortal, decide_eq_true_eq]
  refine ⟨m * (2 * 2 ^ k_m), ?_⟩
  rw [hx]; push_cast; field_simp

/-- Phase 3a: snaps all non-portal vertical bridges in `H` to level-`lev2` portals, preserving
vertical & horizontal open-segment bounds and adding only horizontal corner portals. -/
theorem phase3a_snap_vert (h k_m r0 : ℕ) [DecidableEq GVert]
    {H : List (GVert × GVert)} {root : GVert}
    (heven : ∀ x, Even (degree H x))
    (hvalid : ∀ e ∈ H, IsValidGridEdge (2 ^ h) e)
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 root)
    (hopenV : ∀ u, 1 ≤ u → u < 2 * 2 ^ h → ∀ j ≤ lev2 h u, ∀ q < 2 * 2 ^ h,
      (H.filter fun e => isVBridgeOn u e && inOpenSeg (2 * 2 ^ j) q (vBridgeCoord e)).length ≤ r0)
    (hopenH : ∀ v, 1 ≤ v → v < 2 * 2 ^ h → ∀ j ≤ lev2 h v, ∀ q < 2 * 2 ^ h,
      (H.filter fun e => isHBridgeOn v e && inOpenSeg (2 ^ j) q (hBridgeCoord e)).length ≤ r0) :
    let nonPortV (u : ℕ) := (H.filter fun e => isVBridgeOn u e && !(isVPortal h k_m u e)).length
    ∃ H' : List (GVert × GVert),
      (∀ x, Even (degree H' x)) ∧
      (∀ e ∈ H', IsValidGridEdge (2 ^ h) e) ∧
      (∀ x, Relation.EqvGen (fun a b => (a, b) ∈ H) x root →
        Relation.EqvGen (fun a b => (a, b) ∈ H') x root) ∧
      (∀ e ∈ H', Relation.EqvGen (fun a b => (a, b) ∈ H') e.1 root) ∧
      (H'.map gEdgeCost).sum ≤ (H.map gEdgeCost).sum +
        ((List.range (2 * 2 ^ h)).map fun u =>
          if 1 ≤ u then (nonPortV u : ℝ) * ((2 ^ lev2 h u : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)
          else 0).sum ∧
      (∀ e ∈ H', ∀ u cy y, IsVBridgeAt u cy y e →
        ∃ k : ℕ, y = (k : ℝ) * ((2 ^ lev2 h u : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) ∧
      (∀ u, 1 ≤ u → u < 2 * 2 ^ h → ∀ j ≤ lev2 h u, ∀ q < 2 * 2 ^ h,
        (H'.filter fun e => isVBridgeOn u e && inOpenSeg (2 * 2 ^ j) q (vBridgeCoord e)).length ≤
          r0) ∧
      (∀ v, 1 ≤ v → v < 2 * 2 ^ h → ∀ j ≤ lev2 h v, ∀ q < 2 * 2 ^ h,
        (H'.filter fun e => isHBridgeOn v e && inOpenSeg (2 ^ j) q (hBridgeCoord e)).length ≤
          r0) ∧
      (∀ v, (H'.filter fun e => isHBridgeOn v e && !(isHPortal h k_m v e)).length =
        (H.filter fun e => isHBridgeOn v e && !(isHPortal h k_m v e)).length) := by
  intro nonPortV
  -- Prove by induction on the total number `N` of non-portal vertical bridges across all `u`.
  let badV (G : List (GVert × GVert)) (u : ℕ) : ℕ :=
    (G.filter fun e => isVBridgeOn u e && !(isVPortal h k_m u e)).length
  let totBadV (G : List (GVert × GVert)) : ℕ :=
    ((List.range (2 * 2 ^ h)).map fun u => if 1 ≤ u then badV G u else 0).sum
  suffices hind : ∀ N (G : List (GVert × GVert)), totBadV G = N →
      (∀ x, Even (degree G x)) → (∀ e ∈ G, IsValidGridEdge (2 ^ h) e) →
      (∀ e ∈ G, Relation.EqvGen (fun a b => (a, b) ∈ G) e.1 root) →
      (∀ u, 1 ≤ u → u < 2 * 2 ^ h → ∀ j ≤ lev2 h u, ∀ q < 2 * 2 ^ h,
        (G.filter fun e => isVBridgeOn u e && inOpenSeg (2 * 2 ^ j) q (vBridgeCoord e)).length ≤
          r0) →
      (∀ v, 1 ≤ v → v < 2 * 2 ^ h → ∀ j ≤ lev2 h v, ∀ q < 2 * 2 ^ h,
        (G.filter fun e => isHBridgeOn v e && inOpenSeg (2 ^ j) q (hBridgeCoord e)).length ≤ r0) →
      ∃ H' : List (GVert × GVert),
        (∀ x, Even (degree H' x)) ∧
        (∀ e ∈ H', IsValidGridEdge (2 ^ h) e) ∧
        (∀ x, Relation.EqvGen (fun a b => (a, b) ∈ G) x root →
          Relation.EqvGen (fun a b => (a, b) ∈ H') x root) ∧
        (∀ e ∈ H', Relation.EqvGen (fun a b => (a, b) ∈ H') e.1 root) ∧
        (H'.map gEdgeCost).sum ≤ (G.map gEdgeCost).sum +
          ((List.range (2 * 2 ^ h)).map fun u =>
            if 1 ≤ u then (badV G u : ℝ) * ((2 ^ lev2 h u : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)
            else 0).sum ∧
        (∀ e ∈ H', ∀ u cy y, IsVBridgeAt u cy y e →
          ∃ k : ℕ, y = (k : ℝ) * ((2 ^ lev2 h u : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) ∧
        (∀ u, 1 ≤ u → u < 2 * 2 ^ h → ∀ j ≤ lev2 h u, ∀ q < 2 * 2 ^ h,
          (H'.filter fun e => isVBridgeOn u e && inOpenSeg (2 * 2 ^ j) q (vBridgeCoord e)).length ≤
            r0) ∧
        (∀ v, 1 ≤ v → v < 2 * 2 ^ h → ∀ j ≤ lev2 h v, ∀ q < 2 * 2 ^ h,
          (H'.filter fun e => isHBridgeOn v e && inOpenSeg (2 ^ j) q (hBridgeCoord e)).length ≤
            r0) ∧
        (∀ v, (H'.filter fun e => isHBridgeOn v e && !(isHPortal h k_m v e)).length =
          (G.filter fun e => isHBridgeOn v e && !(isHPortal h k_m v e)).length) by
    exact hind (totBadV H) H rfl heven hvalid hconn hopenV hopenH
  intro N
  induction N with
  | zero =>
    intro G hN hev hval hcn hoV hoH
    refine ⟨G, hev, hval, fun _ hx => hx, hcn, ?_, ?_, hoV, hoH, fun _ => rfl⟩
    · have hnn : 0 ≤ ((List.range (2 * 2 ^ h)).map fun u =>
          if 1 ≤ u then (badV G u : ℝ) * ((2 ^ lev2 h u : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)
          else 0).sum :=
        List.sum_nonneg fun x hx => by
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; split_ifs <;> positivity
      linarith
    · intro e he u cy y hvb
      have hu2 : u < 2 * 2 ^ h := by
        rcases hvb with ⟨_, rfl | rfl⟩
        · exact (hval _ he).2.1.1
        · exact (hval _ he).1.1
      have hbad0 : badV G u = 0 := by
        have hmem : u ∈ List.range (2 * 2 ^ h) := List.mem_range.mpr hu2
        have hle : (if 1 ≤ u then badV G u else 0) ≤ totBadV G :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨u, hmem, rfl⟩)
        simp only [hvb.1, ↓reduceIte] at hle; omega
      have hnot_mem : e ∉ G.filter fun e => isVBridgeOn u e && !(isVPortal h k_m u e) := by
        rw [List.length_eq_zero_iff.mp hbad0]; simp
      have hon : isVBridgeOn u e = true := by
        classical exact decide_eq_true ⟨cy, y, hvb⟩
      have hport : isVPortal h k_m u e = true := by
        by_contra hf; simp only [Bool.not_eq_true] at hf
        exact hnot_mem (List.mem_filter.mpr ⟨he, by simp [hon, hf]⟩)
      have hcoord : (vBridgeCoord e).2 = y := by
        have := isVBridgeAt_unique (isVBridgeAt_of_isVBridgeOn hon) hvb; exact this.2.2
      classical
      simp only [isVPortal, hcoord, decide_eq_true_eq] at hport
      exact hport
  | succ N ih =>
    intro G hN hev hval hcn hoV hoH
    -- Find some `u` (`1 ≤ u < 2 * 2^h`) with `badV G u > 0`
    have hex_u : ∃ u, 1 ≤ u ∧ u < 2 * 2 ^ h ∧ 0 < badV G u := by
      by_contra hall; push Not at hall
      have hzero : totBadV G = 0 := by
        dsimp only [totBadV]
        have : ((List.range (2 * 2 ^ h)).map fun u => if 1 ≤ u then badV G u else 0) =
            (List.range (2 * 2 ^ h)).map fun _ => 0 :=
          List.map_congr_left fun u hu => by
            split_ifs with h1
            · exact Nat.eq_zero_of_le_zero (hall u h1 (List.mem_range.mp hu))
            · rfl
        rw [this, List.sum_eq_zero]; intro x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
      omega
    obtain ⟨u, hu1, hu2, hbad_pos⟩ := hex_u
    have hflt_ne : (G.filter fun e => isVBridgeOn u e && !(isVPortal h k_m u e)) ≠ [] :=
      fun h0 => by simp [badV, h0] at hbad_pos
    obtain ⟨e₀, he₀_flt⟩ := List.exists_mem_of_ne_nil _ hflt_ne
    obtain ⟨he₀_G, he₀_p⟩ := List.mem_filter.mp he₀_flt
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at he₀_p
    obtain ⟨he₀_on, he₀_np⟩ := he₀_p
    obtain ⟨gL, gR, hG_eq⟩ := List.append_of_mem he₀_G
    set rest := gL ++ gR
    have hperm : G.Perm (e₀ :: rest) := by rw [hG_eq]; exact List.perm_middle
    have hvb0 := isVBridgeAt_of_isVBridgeOn he₀_on
    have hb1 := vBridgeCoord_in_bounds (hval e₀ he₀_G) he₀_on
    obtain ⟨k, c₂, hdist, hc2_lo, hc2_hi, hc2_lt, hz2_lo, hz2_hi, hopen_mono⟩ :=
      snapCoordPow2_spec (lev2_le h u) (Or.inr rfl) hb1.1 hb1.2.1 hb1.2.2
    set Δ : ℝ := ((2 * 2 ^ lev2 h u : ℕ) : ℝ) / (2 * ((2 ^ k_m : ℕ) : ℝ))
    have hΔ_eq : Δ = ((2 ^ lev2 h u : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ) := by
      dsimp only [Δ]; push_cast; field_simp
    set y₂ : ℝ := (k : ℝ) * Δ
    obtain ⟨G₁, hev1, hval1, hcon1a, hcon1b, hcost1, extra, rfl, hextra⟩ :=
      snap_vBridge hu1 hu2 hev hval hcn hperm hvb0 hb1 ⟨hc2_lt, hz2_lo, hz2_hi⟩
    have hnew_port : isVPortal h k_m u (mkVBridge u c₂ y₂) = true := by
      classical
      simp only [isVPortal, decide_eq_true_eq]
      exact ⟨k, by simp only [mkVBridge_eq, vBridgeCoord_port, y₂]; rw [hΔ_eq]; ring⟩
    -- `e₀` (non-portal on `u`) is replaced by `mkVBridge u c₂ y₂` (portal), with 0 new vBridges.
    -- and `extra` has ZERO vertical bridges!
    have hex_noV : ∀ u', extra.filter (isVBridgeOn u') = [] := by
      intro u'; rw [List.filter_eq_nil_iff]; intro e he
      classical simp only [isVBridgeOn_eq, decide_eq_true_eq, not_exists]
      intro cy y hvb; exact (hextra e he).1 u' cy y hvb
    have hbad_u : badV (mkVBridge u c₂ y₂ :: (extra ++ rest)) u + 1 = badV G u := by
      set pB : GVert × GVert → Bool := fun e => isVBridgeOn u e && !(isVPortal h k_m u e)
      have hG_b := (hperm.filter pB).length_eq
      rw [List.filter_cons] at hG_b
      have he0_t : pB e₀ = true := by simp [pB, he₀_on, he₀_np]
      have hnew_f : pB (mkVBridge u c₂ y₂) = false := by simp [pB, hnew_port]
      have hex_b : extra.filter pB = [] := by
        rw [List.filter_eq_nil_iff]; intro e he
        have : isVBridgeOn u e = false := by
          have := hex_noV u; rw [List.filter_eq_nil_iff] at this
          cases h1 : isVBridgeOn u e
          · rfl
          · exact absurd h1 (this e he)
        simp [pB, this]
      change ((mkVBridge u c₂ y₂ :: (extra ++ rest)).filter pB).length + 1 = (G.filter pB).length
      rw [hG_b, List.filter_cons, hnew_f, List.filter_append, hex_b, List.nil_append]
      simp [he0_t]
    have hbad_oth : ∀ u' ≠ u, badV (mkVBridge u c₂ y₂ :: (extra ++ rest)) u' = badV G u' := by
      intro u' hu'
      set pB : GVert × GVert → Bool := fun e => isVBridgeOn u' e && !(isVPortal h k_m u' e)
      have hG_b := (hperm.filter pB).length_eq
      have he0_f : pB e₀ = false := by
        have : isVBridgeOn u' e₀ = false := by
          classical simp only [isVBridgeOn_eq, decide_eq_false_iff_not, not_exists]
          intro cy y hvb; exact hu' (isVBridgeAt_unique hvb hvb0).1
        simp [pB, this]
      have hnew_f : pB (mkVBridge u c₂ y₂) = false := by
        have : isVBridgeOn u' (mkVBridge u c₂ y₂) = false := by
          classical simp only [isVBridgeOn_eq, decide_eq_false_iff_not, not_exists]
          intro cy y hvb; exact hu' (isVBridgeAt_unique hvb ⟨hu1, Or.inl rfl⟩).1
        simp [pB, this]
      have hex_b : extra.filter pB = [] := by
        rw [List.filter_eq_nil_iff]; intro e he
        have : isVBridgeOn u' e = false := by
          have := hex_noV u'; rw [List.filter_eq_nil_iff] at this
          cases h1 : isVBridgeOn u' e
          · rfl
          · exact absurd h1 (this e he)
        simp [pB, this]
      change ((mkVBridge u c₂ y₂ :: (extra ++ rest)).filter pB).length = (G.filter pB).length
      rw [hG_b, List.filter_cons, List.filter_cons, hnew_f, he0_f, List.filter_append, hex_b,
        List.nil_append]
      simp
    -- Every `hBridge` added in `extra` is at `x = u` with `2^(lev2 h v') ∣ u`!
    have hex_hCorner : ∀ e ∈ extra, ∀ v', isHBridgeOn v' e = true →
        ∃ m : ℕ, (hBridgeCoord e).2 = ((m * 2 ^ lev2 h v' : ℕ) : ℝ) := by
      intro e he v' hhb
      rcases (hextra e he).2 with hcell | ⟨cx', v'', _, hv1, hv2, hhb'⟩
      · have := isHBridgeAt_of_isHBridgeOn hhb
        rcases this with ⟨hvpos, heq | heq⟩ <;>
          (rw [heq] at hcell; simp [mkHBridge_eq, Prod.swap] at hcell; omega)
      · have huniq := isHBridgeAt_unique (isHBridgeAt_of_isHBridgeOn hhb) hhb'
        have hv_eq : v' = v'' := huniq.2.1; subst hv_eq
        set Wtop := 2 * 2 ^ lev2 h u
        set q₀ := (vBridgeCoord e₀).1 / Wtop
        have hW_pos : 0 < Wtop := by positivity
        have hc1_lo : q₀ * Wtop ≤ (vBridgeCoord e₀).1 := by
          dsimp only [q₀]; exact Nat.div_mul_le_self _ _
        have hc1_hi : (vBridgeCoord e₀).1 < (q₀ + 1) * Wtop := by
          dsimp only [q₀]; rw [Nat.add_mul, one_mul, Nat.mul_comm (_ / Wtop) Wtop]
          have := Nat.div_add_mod (vBridgeCoord e₀).1 Wtop
          have := Nat.mod_lt (vBridgeCoord e₀).1 hW_pos; omega
        have hv_lo : q₀ * Wtop < v' := by omega
        have hv_hi : v' < (q₀ + 1) * Wtop := by omega
        have hndvd : ¬ 2 ^ (lev2 h u + 1) ∣ v' := by
          rintro ⟨m, hm⟩
          have hWeq : Wtop = 2 ^ (lev2 h u + 1) := by dsimp only [Wtop]; rw [pow_succ]; ring
          rw [hWeq] at hv_lo hv_hi
          have : q₀ < m := by nlinarith
          have : m < q₀ + 1 := by nlinarith
          omega
        have hlev_le : lev2 h v' ≤ lev2 h u := by
          by_cases hjh : lev2 h u + 1 ≤ h
          · have := lev2_lt_of_not_dvd hjh hndvd; omega
          · have := lev2_le h v'; omega
        obtain ⟨m, hm⟩ := dvd_trans (Nat.pow_dvd_pow 2 hlev_le) (pow_lev2_dvd h u)
        exact ⟨m, by rw [huniq.2.2, hm, Nat.mul_comm]⟩
    -- Vertical open-segment counts are non-increasing
    have hoV1 : ∀ u', 1 ≤ u' → u' < 2 * 2 ^ h → ∀ j ≤ lev2 h u', ∀ q < 2 * 2 ^ h,
        ((mkVBridge u c₂ y₂ :: (extra ++ rest)).filter fun e =>
          isVBridgeOn u' e && inOpenSeg (2 * 2 ^ j) q (vBridgeCoord e)).length ≤ r0 := by
      intro u' hu1' hu2' j hj q hq
      set pO : GVert × GVert → Bool :=
        fun e => isVBridgeOn u' e && inOpenSeg (2 * 2 ^ j) q (vBridgeCoord e)
      have hG_o := (hperm.filter pO).length_eq
      have hex_o : extra.filter pO = [] := by
        rw [List.filter_eq_nil_iff]; intro e he
        have : isVBridgeOn u' e = false := by
          have := hex_noV u'; rw [List.filter_eq_nil_iff] at this
          cases h1 : isVBridgeOn u' e
          · rfl
          · exact absurd h1 (this e he)
        simp [pO, this]
      have hle : ((mkVBridge u c₂ y₂ :: (extra ++ rest)).filter pO).length ≤
          (G.filter pO).length := by
        rw [hG_o]
        simp only [List.filter_cons, List.filter_append, hex_o, List.nil_append]
        by_cases heq : u' = u
        · subst u'
          cases hnew : pO (mkVBridge u c₂ y₂)
          · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp
          · have hopen2 : inOpenSeg (2 * 2 ^ j) q (c₂, y₂) = true := by
              simp only [pO, Bool.and_eq_true] at hnew
              simpa [mkVBridge_eq] using hnew.2
            have hopen1 := hopen_mono j hj q hopen2
            have he0_o : pO e₀ = true := by simp [pO, he₀_on, hopen1]
            simp [he0_o]
        · have hnew_f : pO (mkVBridge u c₂ y₂) = false := by
            have : isVBridgeOn u' (mkVBridge u c₂ y₂) = false := by
              classical simp only [isVBridgeOn_eq, decide_eq_false_iff_not, not_exists]
              intro cy y hvb; exact heq (isVBridgeAt_unique hvb ⟨hu1, Or.inl rfl⟩).1
            simp [pO, this]
          simp only [hnew_f, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp
      exact hle.trans (hoV u' hu1' hu2' j hj q hq)
    -- Horizontal open-segment counts and non-portal counts are UNCHANGED!
    have hoH1 : ∀ v, 1 ≤ v → v < 2 * 2 ^ h → ∀ j ≤ lev2 h v, ∀ q < 2 * 2 ^ h,
        ((mkVBridge u c₂ y₂ :: (extra ++ rest)).filter fun e =>
          isHBridgeOn v e && inOpenSeg (2 ^ j) q (hBridgeCoord e)).length ≤ r0 := by
      intro v hv1 hv2 j hj q hq
      set pO : GVert × GVert → Bool :=
        fun e => isHBridgeOn v e && inOpenSeg (2 ^ j) q (hBridgeCoord e)
      have hG_o := (hperm.filter pO).length_eq
      have hnotH : ∀ e, (∃ cy y, IsVBridgeAt u cy y e) → pO e = false := by
        intro e ⟨cy, y, hvb⟩
        have : isHBridgeOn v e = false := by
          classical simp only [isHBridgeOn_eq, decide_eq_false_iff_not, not_exists]
          intro cx x hhb
          rcases hvb with ⟨_, rfl | rfl⟩ <;> rcases hhb with ⟨_, h | h⟩ <;>
            simp [mkVBridge_eq, mkHBridge_eq, Prod.swap] at h
        simp [pO, this]
      have hex_o : extra.filter pO = [] := by
        rw [List.filter_eq_nil_iff]; intro e he
        simp only [pO, Bool.and_eq_true, not_and]
        intro hhb
        obtain ⟨m, hm⟩ := hex_hCorner e he v hhb
        simp [inOpenSeg_false_of_dvd (Nat.pow_dvd_pow 2 hj) (by positivity) hm]
      have heq_len : ((mkVBridge u c₂ y₂ :: (extra ++ rest)).filter pO).length =
          (G.filter pO).length := by
        rw [hG_o]; simp [List.filter_append, hex_o,
          hnotH _ ⟨c₂, y₂, hu1, Or.inl rfl⟩, hnotH _ ⟨_, _, hvb0⟩]
      rw [heq_len]; exact hoH v hv1 hv2 j hj q hq
    have hbadH1 : ∀ v, ((mkVBridge u c₂ y₂ :: (extra ++ rest)).filter fun e =>
        isHBridgeOn v e && !(isHPortal h k_m v e)).length =
        (G.filter fun e => isHBridgeOn v e && !(isHPortal h k_m v e)).length := by
      intro v
      set pB : GVert × GVert → Bool := fun e => isHBridgeOn v e && !(isHPortal h k_m v e)
      have hG_b := (hperm.filter pB).length_eq
      have hnotH : ∀ e, (∃ cy y, IsVBridgeAt u cy y e) → pB e = false := by
        intro e ⟨cy, y, hvb⟩
        have : isHBridgeOn v e = false := by
          classical simp only [isHBridgeOn_eq, decide_eq_false_iff_not, not_exists]
          intro cx x hhb
          rcases hvb with ⟨_, rfl | rfl⟩ <;> rcases hhb with ⟨_, h | h⟩ <;>
            simp [mkVBridge_eq, mkHBridge_eq, Prod.swap] at h
        simp [pB, this]
      have hex_b : extra.filter pB = [] := by
        rw [List.filter_eq_nil_iff]; intro e he
        simp only [pB, Bool.and_eq_true, Bool.not_eq_true', not_and]
        intro hhb
        obtain ⟨m, hm⟩ := hex_hCorner e he v hhb
        simp [hCorner_isHPortal hm]
      rw [hG_b]; simp [List.filter_append, hex_b,
        hnotH _ ⟨c₂, y₂, hu1, Or.inl rfl⟩, hnotH _ ⟨_, _, hvb0⟩]
    -- Total `totBadV` dropped by exactly 1!
    have hsum_drop : ∀ (f g : ℕ → ℕ) (M : ℕ), u < M →
        f u + 1 = g u → (∀ u' ≠ u, f u' = g u') →
        ((List.range M).map f).sum + 1 = ((List.range M).map g).sum := by
      intro f g M hlt hfu hoth
      induction M with
      | zero => omega
      | succ M ihM =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        by_cases heq : M = u
        · subst heq
          have hpref : (List.range M).map f = (List.range M).map g :=
            List.map_congr_left fun x hx => hoth x (by have := List.mem_range.mp hx; omega)
          rw [hpref]; omega
        · have h1 := ihM (by omega); have h2 := hoth M heq; omega
    have htot1 : totBadV (mkVBridge u c₂ y₂ :: (extra ++ rest)) = N := by
      have hd := hsum_drop
        (fun x => if 1 ≤ x then badV (mkVBridge u c₂ y₂ :: (extra ++ rest)) x else 0)
        (fun x => if 1 ≤ x then badV G x else 0) (2 * 2 ^ h) hu2
        (by simp [hu1, hbad_u]) (fun x hx => by split_ifs <;> simp [hbad_oth x hx])
      dsimp only [totBadV] at hN ⊢; omega
    obtain ⟨H', hev', hval', hcon'a, hcon'b, hcost', hport', hoV', hoH', hbadH'⟩ :=
      ih _ htot1 hev1 hval1 hcon1b hoV1 hoH1
    -- Cost accounting across the inductive step
    have hsum_real_drop : ∀ (f g : ℕ → ℝ) (M : ℕ) (c : ℝ), u < M →
        f u + c = g u → (∀ u' ≠ u, f u' = g u') →
        ((List.range M).map f).sum + c = ((List.range M).map g).sum := by
      intro f g M c hlt hfu hoth
      induction M with
      | zero => omega
      | succ M ihM =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        by_cases heq : M = u
        · subst heq
          have hpref : (List.range M).map f = (List.range M).map g :=
            List.map_congr_left fun x hx => hoth x (by have := List.mem_range.mp hx; omega)
          rw [hpref]; linarith
        · have h1 := ihM (by omega); have h2 := hoth M heq; linarith
    have hbudget_drop := hsum_real_drop
      (fun x => if 1 ≤ x then
        (badV (mkVBridge u c₂ y₂ :: (extra ++ rest)) x : ℝ) * ((2 ^ lev2 h x : ℕ) : ℝ) /
          ((2 ^ k_m : ℕ) : ℝ) else 0)
      (fun x => if 1 ≤ x then
        (badV G x : ℝ) * ((2 ^ lev2 h x : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ) else 0)
      (2 * 2 ^ h) (((2 ^ lev2 h u : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) hu2
      (by simp only [hu1, ↓reduceIte]; rw [← hbad_u]; push_cast; ring)
      (fun x hx => by split_ifs <;> simp [hbad_oth x hx])
    refine ⟨H', hev', hval', fun x hx => hcon'a x (hcon1a x hx), hcon'b, ?_, hport', hoV', hoH',
      fun v => (hbadH' v).trans (hbadH1 v)⟩
    have hstep_cost : 2 * |y₂ - (vBridgeCoord e₀).2| ≤
        ((2 ^ lev2 h u : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ) := by
      rw [← hΔ_eq]; linarith
    linarith

/-- Phase 3b: symmetric horizontal portal snapping on `H` (already vertically portal-aligned),
producing a fully portal-aligned multigraph `H'` with `≤ r0` open-segment crossings. -/
theorem phase3b_snap_horiz (h k_m r0 : ℕ) [DecidableEq GVert]
    {H : List (GVert × GVert)} {root : GVert}
    (heven : ∀ x, Even (degree H x))
    (hvalid : ∀ e ∈ H, IsValidGridEdge (2 ^ h) e)
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 root)
    (hportV : ∀ e ∈ H, ∀ u cy y, IsVBridgeAt u cy y e →
      ∃ k : ℕ, y = (k : ℝ) * ((2 ^ lev2 h u : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ))
    (hopenV : ∀ u, 1 ≤ u → u < 2 * 2 ^ h → ∀ j ≤ lev2 h u, ∀ q < 2 * 2 ^ h,
      (H.filter fun e => isVBridgeOn u e && inOpenSeg (2 * 2 ^ j) q (vBridgeCoord e)).length ≤ r0)
    (hopenH : ∀ v, 1 ≤ v → v < 2 * 2 ^ h → ∀ j ≤ lev2 h v, ∀ q < 2 * 2 ^ h,
      (H.filter fun e => isHBridgeOn v e && inOpenSeg (2 ^ j) q (hBridgeCoord e)).length ≤ r0) :
    let nonPortH (v : ℕ) := (H.filter fun e => isHBridgeOn v e && !(isHPortal h k_m v e)).length
    ∃ H' : List (GVert × GVert),
      (∀ x, Even (degree H' x)) ∧
      (∀ e ∈ H', IsValidGridEdge (2 ^ h) e) ∧
      (∀ x, Relation.EqvGen (fun a b => (a, b) ∈ H) x root →
        Relation.EqvGen (fun a b => (a, b) ∈ H') x root) ∧
      (∀ e ∈ H', Relation.EqvGen (fun a b => (a, b) ∈ H') e.1 root) ∧
      (H'.map gEdgeCost).sum ≤ (H.map gEdgeCost).sum +
        ((List.range (2 * 2 ^ h)).map fun v =>
          if 1 ≤ v then (nonPortH v : ℝ) * ((2 ^ lev2 h v : ℕ) : ℝ) / (2 * ((2 ^ k_m : ℕ) : ℝ))
          else 0).sum ∧
      IsPortalAligned (2 ^ k_m) h H' ∧
      (∀ u, 1 ≤ u → u < 2 * 2 ^ h → ∀ j ≤ lev2 h u, ∀ q < 2 * 2 ^ h,
        (H'.filter fun e => isVBridgeOn u e && inOpenSeg (2 * 2 ^ j) q (vBridgeCoord e)).length ≤
          r0) ∧
      (∀ v, 1 ≤ v → v < 2 * 2 ^ h → ∀ j ≤ lev2 h v, ∀ q < 2 * 2 ^ h,
        (H'.filter fun e => isHBridgeOn v e && inOpenSeg (2 ^ j) q (hBridgeCoord e)).length ≤
          r0) := by
  intro nonPortH
  let badH (G : List (GVert × GVert)) (v : ℕ) : ℕ :=
    (G.filter fun e => isHBridgeOn v e && !(isHPortal h k_m v e)).length
  let totBadH (G : List (GVert × GVert)) : ℕ :=
    ((List.range (2 * 2 ^ h)).map fun v => if 1 ≤ v then badH G v else 0).sum
  suffices hind : ∀ N (G : List (GVert × GVert)), totBadH G = N →
      (∀ x, Even (degree G x)) → (∀ e ∈ G, IsValidGridEdge (2 ^ h) e) →
      (∀ e ∈ G, Relation.EqvGen (fun a b => (a, b) ∈ G) e.1 root) →
      (∀ e ∈ G, ∀ u cy y, IsVBridgeAt u cy y e →
        ∃ k : ℕ, y = (k : ℝ) * ((2 ^ lev2 h u : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ)) →
      (∀ u, 1 ≤ u → u < 2 * 2 ^ h → ∀ j ≤ lev2 h u, ∀ q < 2 * 2 ^ h,
        (G.filter fun e => isVBridgeOn u e && inOpenSeg (2 * 2 ^ j) q (vBridgeCoord e)).length ≤
          r0) →
      (∀ v, 1 ≤ v → v < 2 * 2 ^ h → ∀ j ≤ lev2 h v, ∀ q < 2 * 2 ^ h,
        (G.filter fun e => isHBridgeOn v e && inOpenSeg (2 ^ j) q (hBridgeCoord e)).length ≤ r0) →
      ∃ H' : List (GVert × GVert),
        (∀ x, Even (degree H' x)) ∧
        (∀ e ∈ H', IsValidGridEdge (2 ^ h) e) ∧
        (∀ x, Relation.EqvGen (fun a b => (a, b) ∈ G) x root →
          Relation.EqvGen (fun a b => (a, b) ∈ H') x root) ∧
        (∀ e ∈ H', Relation.EqvGen (fun a b => (a, b) ∈ H') e.1 root) ∧
        (H'.map gEdgeCost).sum ≤ (G.map gEdgeCost).sum +
          ((List.range (2 * 2 ^ h)).map fun v =>
            if 1 ≤ v then (badH G v : ℝ) * ((2 ^ lev2 h v : ℕ) : ℝ) / (2 * ((2 ^ k_m : ℕ) : ℝ))
            else 0).sum ∧
        IsPortalAligned (2 ^ k_m) h H' ∧
        (∀ u, 1 ≤ u → u < 2 * 2 ^ h → ∀ j ≤ lev2 h u, ∀ q < 2 * 2 ^ h,
          (H'.filter fun e => isVBridgeOn u e && inOpenSeg (2 * 2 ^ j) q (vBridgeCoord e)).length ≤
            r0) ∧
        (∀ v, 1 ≤ v → v < 2 * 2 ^ h → ∀ j ≤ lev2 h v, ∀ q < 2 * 2 ^ h,
          (H'.filter fun e => isHBridgeOn v e && inOpenSeg (2 ^ j) q (hBridgeCoord e)).length ≤
            r0) by
    exact hind (totBadH H) H rfl heven hvalid hconn hportV hopenV hopenH
  intro N
  induction N with
  | zero =>
    intro G hN hev hval hcn hpV hoV hoH
    refine ⟨G, hev, hval, fun _ hx => hx, hcn, ?_, ⟨hpV, ?_⟩, hoV, hoH⟩
    · have hnn : 0 ≤ ((List.range (2 * 2 ^ h)).map fun v =>
          if 1 ≤ v then (badH G v : ℝ) * ((2 ^ lev2 h v : ℕ) : ℝ) / (2 * ((2 ^ k_m : ℕ) : ℝ))
          else 0).sum :=
        List.sum_nonneg fun x hx => by
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx; split_ifs <;> positivity
      linarith
    · intro e he cx v x hhb
      have hv2 : v < 2 * 2 ^ h := by
        rcases hhb with ⟨_, rfl | rfl⟩
        · exact (hval _ he).2.1.2.1
        · exact (hval _ he).1.2.1
      have hbad0 : badH G v = 0 := by
        have hmem : v ∈ List.range (2 * 2 ^ h) := List.mem_range.mpr hv2
        have hle : (if 1 ≤ v then badH G v else 0) ≤ totBadH G :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨v, hmem, rfl⟩)
        simp only [hhb.1, ↓reduceIte] at hle; omega
      have hnot_mem : e ∉ G.filter fun e => isHBridgeOn v e && !(isHPortal h k_m v e) := by
        rw [List.length_eq_zero_iff.mp hbad0]; simp
      have hon : isHBridgeOn v e = true := by
        classical exact decide_eq_true ⟨cx, x, hhb⟩
      have hport : isHPortal h k_m v e = true := by
        by_contra hf; simp only [Bool.not_eq_true] at hf
        exact hnot_mem (List.mem_filter.mpr ⟨he, by simp [hon, hf]⟩)
      have hcoord : (hBridgeCoord e).2 = x := by
        have := isHBridgeAt_unique (isHBridgeAt_of_isHBridgeOn hon) hhb; exact this.2.2
      classical
      simp only [isHPortal, hcoord, decide_eq_true_eq] at hport
      exact hport
  | succ N ih =>
    intro G hN hev hval hcn hpV hoV hoH
    have hex_v : ∃ v, 1 ≤ v ∧ v < 2 * 2 ^ h ∧ 0 < badH G v := by
      by_contra hall; push Not at hall
      have hzero : totBadH G = 0 := by
        dsimp only [totBadH]
        have : ((List.range (2 * 2 ^ h)).map fun v => if 1 ≤ v then badH G v else 0) =
            (List.range (2 * 2 ^ h)).map fun _ => 0 :=
          List.map_congr_left fun v hv => by
            split_ifs with h1
            · exact Nat.eq_zero_of_le_zero (hall v h1 (List.mem_range.mp hv))
            · rfl
        rw [this, List.sum_eq_zero]; intro x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
      omega
    obtain ⟨v, hv1, hv2, hbad_pos⟩ := hex_v
    have hflt_ne : (G.filter fun e => isHBridgeOn v e && !(isHPortal h k_m v e)) ≠ [] :=
      fun h0 => by simp [badH, h0] at hbad_pos
    obtain ⟨e₀, he₀_flt⟩ := List.exists_mem_of_ne_nil _ hflt_ne
    obtain ⟨he₀_G, he₀_p⟩ := List.mem_filter.mp he₀_flt
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at he₀_p
    obtain ⟨he₀_on, he₀_np⟩ := he₀_p
    obtain ⟨gL, gR, hG_eq⟩ := List.append_of_mem he₀_G
    set rest := gL ++ gR
    have hperm : G.Perm (e₀ :: rest) := by rw [hG_eq]; exact List.perm_middle
    have hhb0 := isHBridgeAt_of_isHBridgeOn he₀_on
    have hb1 := hBridgeCoord_in_bounds (hval e₀ he₀_G) he₀_on
    obtain ⟨k, c₂, hdist, hc2_lo, hc2_hi, hc2_lt, hz2_lo, hz2_hi, hopen_mono⟩ :=
      snapCoordPow2_spec (lev2_le h v) (Or.inl rfl) hb1.1 hb1.2.1 hb1.2.2
    set Δ : ℝ := ((1 * 2 ^ lev2 h v : ℕ) : ℝ) / (2 * ((2 ^ k_m : ℕ) : ℝ))
    have hΔ_eq : Δ = ((2 ^ lev2 h v : ℕ) : ℝ) / (2 * ((2 ^ k_m : ℕ) : ℝ)) := by
      simp [Δ]
    set x₂ : ℝ := (k : ℝ) * Δ
    obtain ⟨G₁, hev1, hval1, hcon1a, hcon1b, hcost1, extra, rfl, hextra⟩ :=
      snap_hBridge hv1 hv2 hev hval hcn hperm hhb0 hb1 ⟨hc2_lt, hz2_lo, hz2_hi⟩
    have hnew_port : isHPortal h k_m v (mkHBridge c₂ v x₂) = true := by
      classical
      simp only [isHPortal, decide_eq_true_eq]
      exact ⟨k, by simp only [mkHBridge_eq, hBridgeCoord_port, x₂]; rw [hΔ_eq]; ring⟩
    have hex_noH : ∀ v', extra.filter (isHBridgeOn v') = [] := by
      intro v'; rw [List.filter_eq_nil_iff]; intro e he
      classical simp only [isHBridgeOn_eq, decide_eq_true_eq, not_exists]
      intro cx x hhb; exact (hextra e he).1 cx v' x hhb
    have hbad_v : badH (mkHBridge c₂ v x₂ :: (extra ++ rest)) v + 1 = badH G v := by
      set pB : GVert × GVert → Bool := fun e => isHBridgeOn v e && !(isHPortal h k_m v e)
      have hG_b := (hperm.filter pB).length_eq
      rw [List.filter_cons] at hG_b
      have he0_t : pB e₀ = true := by simp [pB, he₀_on, he₀_np]
      have hnew_f : pB (mkHBridge c₂ v x₂) = false := by simp [pB, hnew_port]
      have hex_b : extra.filter pB = [] := by
        rw [List.filter_eq_nil_iff]; intro e he
        have : isHBridgeOn v e = false := by
          have := hex_noH v; rw [List.filter_eq_nil_iff] at this
          cases h1 : isHBridgeOn v e
          · rfl
          · exact absurd h1 (this e he)
        simp [pB, this]
      change ((mkHBridge c₂ v x₂ :: (extra ++ rest)).filter pB).length + 1 = (G.filter pB).length
      rw [hG_b, List.filter_cons, hnew_f, List.filter_append, hex_b, List.nil_append]
      simp [he0_t]
    have hbad_oth : ∀ v' ≠ v, badH (mkHBridge c₂ v x₂ :: (extra ++ rest)) v' = badH G v' := by
      intro v' hv'
      set pB : GVert × GVert → Bool := fun e => isHBridgeOn v' e && !(isHPortal h k_m v' e)
      have hG_b := (hperm.filter pB).length_eq
      have he0_f : pB e₀ = false := by
        have : isHBridgeOn v' e₀ = false := by
          classical simp only [isHBridgeOn_eq, decide_eq_false_iff_not, not_exists]
          intro cx x hhb; exact hv' (isHBridgeAt_unique hhb hhb0).2.1
        simp [pB, this]
      have hnew_f : pB (mkHBridge c₂ v x₂) = false := by
        have : isHBridgeOn v' (mkHBridge c₂ v x₂) = false := by
          classical simp only [isHBridgeOn_eq, decide_eq_false_iff_not, not_exists]
          intro cx x hhb; exact hv' (isHBridgeAt_unique hhb ⟨hv1, Or.inl rfl⟩).2.1
        simp [pB, this]
      have hex_b : extra.filter pB = [] := by
        rw [List.filter_eq_nil_iff]; intro e he
        have : isHBridgeOn v' e = false := by
          have := hex_noH v'; rw [List.filter_eq_nil_iff] at this
          cases h1 : isHBridgeOn v' e
          · rfl
          · exact absurd h1 (this e he)
        simp [pB, this]
      change ((mkHBridge c₂ v x₂ :: (extra ++ rest)).filter pB).length = (G.filter pB).length
      rw [hG_b, List.filter_cons, List.filter_cons, hnew_f, he0_f, List.filter_append, hex_b,
        List.nil_append]
      simp
    -- Every `vBridge` added in `extra` is at `y = v` with `2 * 2^(lev2 h u') ∣ v`!
    have hex_vCorner : ∀ e ∈ extra, ∀ u' cy y, IsVBridgeAt u' cy y e →
        ∃ m : ℕ, y = ((m * (2 * 2 ^ lev2 h u') : ℕ) : ℝ) := by
      intro e he u' cy y hvb
      rcases (hextra e he).2 with hcell | ⟨u'', cy', _, hu1', hu2', hvb'⟩
      · rcases hvb with ⟨hupos, heq | heq⟩ <;>
          (rw [heq] at hcell; simp [mkVBridge_eq, Prod.swap] at hcell; omega)
      · have huniq := isVBridgeAt_unique hvb hvb'
        have hu_eq : u' = u'' := huniq.1; subst hu_eq
        set Wtop := 1 * 2 ^ lev2 h v
        set q₀ := (hBridgeCoord e₀).1 / Wtop
        have hW_pos : 0 < Wtop := by positivity
        have hc1_lo : q₀ * Wtop ≤ (hBridgeCoord e₀).1 := by
          dsimp only [q₀]; exact Nat.div_mul_le_self _ _
        have hc1_hi : (hBridgeCoord e₀).1 < (q₀ + 1) * Wtop := by
          dsimp only [q₀]; rw [Nat.add_mul, one_mul, Nat.mul_comm (_ / Wtop) Wtop]
          have := Nat.div_add_mod (hBridgeCoord e₀).1 Wtop
          have := Nat.mod_lt (hBridgeCoord e₀).1 hW_pos; omega
        have hu_lo : q₀ * Wtop < u' := by omega
        have hu_hi : u' < (q₀ + 1) * Wtop := by omega
        have hndvd : ¬ 2 ^ lev2 h v ∣ u' := by
          rintro ⟨m, hm⟩
          have hWeq : Wtop = 2 ^ lev2 h v := one_mul _
          rw [hWeq] at hu_lo hu_hi
          have : q₀ < m := by nlinarith
          have : m < q₀ + 1 := by nlinarith
          omega
        have hlev_lt : lev2 h u' < lev2 h v := lev2_lt_of_not_dvd (lev2_le h v) hndvd
        have hdvd_v : 2 * 2 ^ lev2 h u' ∣ v := by
          have : 2 * 2 ^ lev2 h u' = 2 ^ (lev2 h u' + 1) := by rw [pow_succ]; ring
          rw [this]; exact dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (pow_lev2_dvd h v)
        obtain ⟨m, hm⟩ := hdvd_v
        exact ⟨m, by rw [huniq.2.2, hm, Nat.mul_comm]⟩
    have hpV1 : ∀ e ∈ mkHBridge c₂ v x₂ :: (extra ++ rest), ∀ u cy y, IsVBridgeAt u cy y e →
        ∃ k : ℕ, y = (k : ℝ) * ((2 ^ lev2 h u : ℕ) : ℝ) / ((2 ^ k_m : ℕ) : ℝ) := by
      intro e he u cy y hvb
      rcases List.mem_cons.mp he with rfl | he'
      · rcases hvb with ⟨_, h | h⟩ <;> simp [mkVBridge_eq, mkHBridge_eq, Prod.swap] at h
      · rcases List.mem_append.mp he' with hex | hrest
        · obtain ⟨m, hm⟩ := hex_vCorner e hex u cy y hvb
          refine ⟨m * (2 * 2 ^ k_m), ?_⟩
          rw [hm]; push_cast; field_simp
        · exact hpV e (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hrest)) u cy y hvb
    have hoV1 : ∀ u, 1 ≤ u → u < 2 * 2 ^ h → ∀ j ≤ lev2 h u, ∀ q < 2 * 2 ^ h,
        ((mkHBridge c₂ v x₂ :: (extra ++ rest)).filter fun e =>
          isVBridgeOn u e && inOpenSeg (2 * 2 ^ j) q (vBridgeCoord e)).length ≤ r0 := by
      intro u hu1 hu2 j hj q hq
      set pO : GVert × GVert → Bool :=
        fun e => isVBridgeOn u e && inOpenSeg (2 * 2 ^ j) q (vBridgeCoord e)
      have hG_o := (hperm.filter pO).length_eq
      have hnotV : ∀ e, (∃ cx x, IsHBridgeAt cx v x e) → pO e = false := by
        intro e ⟨cx, x, hhb⟩
        have : isVBridgeOn u e = false := by
          classical simp only [isVBridgeOn_eq, decide_eq_false_iff_not, not_exists]
          intro cy y hvb
          rcases hvb with ⟨_, rfl | rfl⟩ <;> rcases hhb with ⟨_, h | h⟩ <;>
            simp [mkVBridge_eq, mkHBridge_eq, Prod.swap] at h
        simp [pO, this]
      have hex_o : extra.filter pO = [] := by
        rw [List.filter_eq_nil_iff]; intro e he
        simp only [pO, Bool.and_eq_true, not_and]
        intro hvb
        obtain ⟨m, hm⟩ := hex_vCorner e he u _ _ (isVBridgeAt_of_isVBridgeOn hvb)
        simp [inOpenSeg_false_of_dvd (Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 2 hj))
          (by positivity) hm]
      have heq_len : ((mkHBridge c₂ v x₂ :: (extra ++ rest)).filter pO).length =
          (G.filter pO).length := by
        rw [hG_o]; simp [List.filter_append, hex_o,
          hnotV _ ⟨c₂, x₂, hv1, Or.inl rfl⟩, hnotV _ ⟨_, _, hhb0⟩]
      rw [heq_len]; exact hoV u hu1 hu2 j hj q hq
    have hoH1 : ∀ v', 1 ≤ v' → v' < 2 * 2 ^ h → ∀ j ≤ lev2 h v', ∀ q < 2 * 2 ^ h,
        ((mkHBridge c₂ v x₂ :: (extra ++ rest)).filter fun e =>
          isHBridgeOn v' e && inOpenSeg (2 ^ j) q (hBridgeCoord e)).length ≤ r0 := by
      intro v' hv1' hv2' j hj q hq
      set pO : GVert × GVert → Bool :=
        fun e => isHBridgeOn v' e && inOpenSeg (2 ^ j) q (hBridgeCoord e)
      have hG_o := (hperm.filter pO).length_eq
      have hex_o : extra.filter pO = [] := by
        rw [List.filter_eq_nil_iff]; intro e he
        have : isHBridgeOn v' e = false := by
          have := hex_noH v'; rw [List.filter_eq_nil_iff] at this
          cases h1 : isHBridgeOn v' e
          · rfl
          · exact absurd h1 (this e he)
        simp [pO, this]
      have hle : ((mkHBridge c₂ v x₂ :: (extra ++ rest)).filter pO).length ≤
          (G.filter pO).length := by
        rw [hG_o]
        simp only [List.filter_cons, List.filter_append, hex_o, List.nil_append]
        by_cases heq : v' = v
        · subst v'
          cases hnew : pO (mkHBridge c₂ v x₂)
          · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp
          · have hopen2 : inOpenSeg (1 * 2 ^ j) q (c₂, x₂) = true := by
              simp only [pO, Bool.and_eq_true] at hnew
              simpa [mkHBridge_eq, one_mul] using hnew.2
            have hopen1 := hopen_mono j hj q hopen2
            have he0_o : pO e₀ = true := by simp [pO, he₀_on]; simpa [one_mul] using hopen1
            simp [he0_o]
        · have hnew_f : pO (mkHBridge c₂ v x₂) = false := by
            have : isHBridgeOn v' (mkHBridge c₂ v x₂) = false := by
              classical simp only [isHBridgeOn_eq, decide_eq_false_iff_not, not_exists]
              intro cx x hhb; exact heq (isHBridgeAt_unique hhb ⟨hv1, Or.inl rfl⟩).2.1
            simp [pO, this]
          simp only [hnew_f, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp
      exact hle.trans (hoH v' hv1' hv2' j hj q hq)
    have hsum_drop : ∀ (f g : ℕ → ℕ) (M : ℕ), v < M →
        f v + 1 = g v → (∀ v' ≠ v, f v' = g v') →
        ((List.range M).map f).sum + 1 = ((List.range M).map g).sum := by
      intro f g M hlt hfv hoth
      induction M with
      | zero => omega
      | succ M ihM =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        by_cases heq : M = v
        · subst heq
          have hpref : (List.range M).map f = (List.range M).map g :=
            List.map_congr_left fun x hx => hoth x (by have := List.mem_range.mp hx; omega)
          rw [hpref]; omega
        · have h1 := ihM (by omega); have h2 := hoth M heq; omega
    have htot1 : totBadH (mkHBridge c₂ v x₂ :: (extra ++ rest)) = N := by
      have hd := hsum_drop
        (fun x => if 1 ≤ x then badH (mkHBridge c₂ v x₂ :: (extra ++ rest)) x else 0)
        (fun x => if 1 ≤ x then badH G x else 0) (2 * 2 ^ h) hv2
        (by simp [hv1, hbad_v]) (fun x hx => by split_ifs <;> simp [hbad_oth x hx])
      dsimp only [totBadH] at hN ⊢; omega
    obtain ⟨H', hev', hval', hcon'a, hcon'b, hcost', hport', hoV', hoH'⟩ :=
      ih _ htot1 hev1 hval1 hcon1b hpV1 hoV1 hoH1
    have hsum_real_drop : ∀ (f g : ℕ → ℝ) (M : ℕ) (c : ℝ), v < M →
        f v + c = g v → (∀ v' ≠ v, f v' = g v') →
        ((List.range M).map f).sum + c = ((List.range M).map g).sum := by
      intro f g M c hlt hfv hoth
      induction M with
      | zero => omega
      | succ M ihM =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        by_cases heq : M = v
        · subst heq
          have hpref : (List.range M).map f = (List.range M).map g :=
            List.map_congr_left fun x hx => hoth x (by have := List.mem_range.mp hx; omega)
          rw [hpref]; linarith
        · have h1 := ihM (by omega); have h2 := hoth M heq; linarith
    have hbudget_drop := hsum_real_drop
      (fun x => if 1 ≤ x then
        (badH (mkHBridge c₂ v x₂ :: (extra ++ rest)) x : ℝ) * ((2 ^ lev2 h x : ℕ) : ℝ) /
          (2 * ((2 ^ k_m : ℕ) : ℝ)) else 0)
      (fun x => if 1 ≤ x then
        (badH G x : ℝ) * ((2 ^ lev2 h x : ℕ) : ℝ) / (2 * ((2 ^ k_m : ℕ) : ℝ)) else 0)
      (2 * 2 ^ h) (((2 ^ lev2 h v : ℕ) : ℝ) / (2 * ((2 ^ k_m : ℕ) : ℝ))) hv2
      (by simp only [hv1, ↓reduceIte]; rw [← hbad_v]; push_cast; ring)
      (fun x hx => by split_ifs <;> simp [hbad_oth x hx])
    refine ⟨H', hev', hval', fun x hx => hcon'a x (hcon1a x hx), hcon'b, ?_, hport', hoV', hoH'⟩
    have hstep_cost : 2 * |x₂ - (hBridgeCoord e₀).2| ≤
        ((2 ^ lev2 h v : ℕ) : ℝ) / (2 * ((2 ^ k_m : ℕ) : ℝ)) := by
      rw [← hΔ_eq]; linarith
    linarith

/-! ### Phase 4: Zero-Cost Single-Point Parity Reduction -/

/-- Phase 4: reduces every occupied vertical `(u, cy, y)` and horizontal `(cx, v, x)` portal with
`> 2` bridges to `1` or `2` bridges at cost `0` and with zero new orthogonal bridges. -/
theorem phase4_reduce_all (h m0 r0 : ℕ) [DecidableEq GVert]
    {H : List (GVert × GVert)} {root : GVert}
    (heven : ∀ x, Even (degree H x))
    (hvalid : ∀ e ∈ H, IsValidGridEdge (2 ^ h) e)
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 root)
    (hportal : IsPortalAligned m0 h H)
    (hopenV : ∀ u, 1 ≤ u → u < 2 * 2 ^ h → ∀ j ≤ lev2 h u, ∀ q < 2 * 2 ^ h,
      (H.filter fun e => isVBridgeOn u e && inOpenSeg (2 * 2 ^ j) q (vBridgeCoord e)).length ≤ r0)
    (hopenH : ∀ v, 1 ≤ v → v < 2 * 2 ^ h → ∀ j ≤ lev2 h v, ∀ q < 2 * 2 ^ h,
      (H.filter fun e => isHBridgeOn v e && inOpenSeg (2 ^ j) q (hBridgeCoord e)).length ≤ r0) :
    ∃ H' : List (GVert × GVert),
      (∀ x, Even (degree H' x)) ∧
      (∀ e ∈ H', IsValidGridEdge (2 ^ h) e) ∧
      (∀ x, Relation.EqvGen (fun a b => (a, b) ∈ H) x root →
        Relation.EqvGen (fun a b => (a, b) ∈ H') x root) ∧
      (∀ e ∈ H', Relation.EqvGen (fun a b => (a, b) ∈ H') e.1 root) ∧
      (H'.map gEdgeCost).sum ≤ (H.map gEdgeCost).sum ∧
      IsPortalAligned m0 h H' ∧
      IsCrossingBounded r0 h H' := by
  classical
  -- Step 4a: reduce all vertical bridges by strong induction on total vertical bridge count.
  let anyV : GVert × GVert → Bool := fun e => decide (∃ u cy y, IsVBridgeAt u cy y e)
  let anyH : GVert × GVert → Bool := fun e => decide (∃ cx v x, IsHBridgeAt cx v x e)
  have hstepV : ∀ N (G : List (GVert × GVert)), (G.filter anyV).length ≤ N →
      (∀ x, Even (degree G x)) → (∀ e ∈ G, IsValidGridEdge (2 ^ h) e) →
      (∀ e ∈ G, Relation.EqvGen (fun a b => (a, b) ∈ G) e.1 root) →
      IsPortalAligned m0 h G →
      (∀ u, 1 ≤ u → u < 2 * 2 ^ h → ∀ j ≤ lev2 h u, ∀ q < 2 * 2 ^ h,
        (G.filter fun e => isVBridgeOn u e && inOpenSeg (2 * 2 ^ j) q (vBridgeCoord e)).length ≤
          r0) →
      (∀ v, 1 ≤ v → v < 2 * 2 ^ h → ∀ j ≤ lev2 h v, ∀ q < 2 * 2 ^ h,
        (G.filter fun e => isHBridgeOn v e && inOpenSeg (2 ^ j) q (hBridgeCoord e)).length ≤ r0) →
      ∃ G' : List (GVert × GVert),
        (∀ x, Even (degree G' x)) ∧ (∀ e ∈ G', IsValidGridEdge (2 ^ h) e) ∧
        (∀ x, Relation.EqvGen (fun a b => (a, b) ∈ G) x root →
          Relation.EqvGen (fun a b => (a, b) ∈ G') x root) ∧
        (∀ e ∈ G', Relation.EqvGen (fun a b => (a, b) ∈ G') e.1 root) ∧
        (G'.map gEdgeCost).sum ≤ (G.map gEdgeCost).sum ∧
        IsPortalAligned m0 h G' ∧
        (∀ u, 1 ≤ u → u < 2 * 2 ^ h →
          (∀ j ≤ lev2 h u, ∀ q < 2 * 2 ^ h,
            (G'.filter fun e => isVBridgeOn u e &&
              inOpenSeg (2 * 2 ^ j) q (vBridgeCoord e)).length ≤ r0) ∧
          (∀ cy y, (G'.filter fun e => decide (IsVBridgeAt u cy y e)).length ≤ 2)) ∧
        (∀ v, 1 ≤ v → v < 2 * 2 ^ h → ∀ j ≤ lev2 h v, ∀ q < 2 * 2 ^ h,
          (G'.filter fun e => isHBridgeOn v e && inOpenSeg (2 ^ j) q (hBridgeCoord e)).length ≤
            r0) := by
    intro N
    induction N with
    | zero =>
      intro G hN hev hval hcn hpt hoV hoH
      refine ⟨G, hev, hval, fun _ hx => hx, hcn, le_refl _, hpt, ?_, hoH⟩
      intro u hu1 hu2
      refine ⟨hoV u hu1 hu2, fun cy y => ?_⟩
      have hsub : (G.filter fun e => decide (IsVBridgeAt u cy y e)).length ≤
          (G.filter anyV).length := by
        clear hN hev hval hcn hpt hoV hoH
        induction G with
        | nil => simp
        | cons e es ih =>
          simp only [List.filter_cons]
          by_cases h1 : IsVBridgeAt u cy y e
          · have h2 : anyV e = true := decide_eq_true ⟨u, cy, y, h1⟩
            simp [h1, h2]; omega
          · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
            cases h2 : anyV e <;> simp <;> omega
      omega
    | succ N ih =>
      intro G hN hev hval hcn hpt hoV hoH
      by_cases hdone : ∀ u, 1 ≤ u → u < 2 * 2 ^ h → ∀ cy y,
          (G.filter fun e => decide (IsVBridgeAt u cy y e)).length ≤ 2
      · exact ⟨G, hev, hval, fun _ hx => hx, hcn, le_refl _, hpt,
          fun u hu1 hu2 => ⟨hoV u hu1 hu2, hdone u hu1 hu2⟩, hoH⟩
      · push Not at hdone
        obtain ⟨u, hu1, hu2, cy, y, hgt2⟩ := hdone
        set pPt : GVert × GVert → Bool := fun e => decide (IsVBridgeAt u cy y e)
        set sel := G.filter pPt
        set rest := G.filter fun e => !pPt e
        have hperm : G.Perm (sel ++ rest) := (perm_filter_append_filter_not pPt G).symm
        set pts := List.replicate sel.length (cy, y)
        have hpts_ne : pts ≠ [] := by
          intro h0; have := congrArg List.length h0
          rw [List.length_replicate, List.length_nil] at this; omega
        have hlen : sel.length = pts.length := by simp [pts]
        have hsel_vb : ∀ i (hi : i < pts.length),
            IsVBridgeAt u (pts[i]'hi).1 (pts[i]'hi).2 (sel[i]'(hlen.symm ▸ hi)) := by
          intro i hi
          have hmem : sel[i]'(hlen.symm ▸ hi) ∈ sel := List.getElem_mem _
          have hp := (List.mem_filter.mp hmem).2
          simp only [pPt, decide_eq_true_eq] at hp
          simpa [pts] using hp
        have hpw : pts.Pairwise fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2 := by
          simp [pts, List.pairwise_replicate]
        have he0_mem : sel[0]'(by omega) ∈ G := (List.mem_filter.mp (List.getElem_mem _)).1
        have he0_vb : IsVBridgeAt u cy y (sel[0]'(by omega)) := by
          have := hsel_vb 0 (by simp [pts]; omega); simpa [pts] using this
        have hcy_b : cy < 2 * 2 ^ h ∧ (cy : ℝ) ≤ y ∧ y ≤ (cy : ℝ) + 1 := by
          have he0_on : isVBridgeOn u (sel[0]'(by omega)) = true := decide_eq_true ⟨cy, y, he0_vb⟩
          have hb := vBridgeCoord_in_bounds (hval _ he0_mem) he0_on
          have huq := isVBridgeAt_unique (isVBridgeAt_of_isVBridgeOn he0_on) he0_vb
          rwa [huq.2.1, huq.2.2] at hb
        have hpts_b : ∀ p ∈ pts, p.1 < 2 * 2 ^ h ∧ (p.1 : ℝ) ≤ p.2 ∧ p.2 ≤ (p.1 : ℝ) + 1 := by
          intro p hp; rw [(List.mem_replicate.mp hp).2]; exact hcy_b
        obtain ⟨G₁, hev1, hval1, hcon1a, hcon1b, hcost1, extra, rfl, hextra⟩ :=
          patch_vBridges hu1 hu2 hev hval hcn hperm hpts_ne hlen hsel_vb hpw hpts_b
        have hpMin_eq : pts.head hpts_ne = (cy, y) := by
          cases hlen0 : sel.length with
          | zero => omega
          | succ n => simp [pts, hlen0]
        have hpMax_eq : pts.getLast hpts_ne = (cy, y) := by
          have hmem : pts.getLast hpts_ne ∈ pts := List.getLast_mem hpts_ne
          exact (List.mem_replicate.mp hmem).2
        rw [hpMax_eq] at hev1 hval1 hcon1a hcon1b hcost1 hextra
        rw [hpMin_eq] at hcost1 hextra
        simp only [sub_self, mul_zero, add_zero] at hcost1
        set kB := if pts.length % 2 = 1 then 1 else 2
        have hkB_le : kB ≤ 2 := by dsimp only [kB]; split_ifs <;> omega
        -- `extra` has ZERO vertical AND ZERO horizontal bridges (all internal to a leaf cell)!
        have hex_cell : ∀ e ∈ extra, e.1.cell = e.2.cell := by
          intro e he
          rcases (hextra e he).2 with hc | ⟨_, v', _, h1, h2, _⟩
          · exact hc
          · omega
        have hex_noV : ∀ e ∈ extra, ∀ u' cy' y', ¬ IsVBridgeAt u' cy' y' e :=
          fun e he => (hextra e he).1
        have hex_noH : ∀ e ∈ extra, ∀ cx' v' x', ¬ IsHBridgeAt cx' v' x' e := by
          intro e he cx' v' x' hhb
          have hc := hex_cell e he
          rcases hhb with ⟨hvpos, rfl | rfl⟩ <;>
            (simp [mkHBridge_eq, Prod.swap] at hc; omega)
        have hlen_drop : ((List.replicate kB (mkVBridge u cy y) ++ extra ++ rest).filter
            anyV).length ≤ N := by
          have hG_v := (hperm.filter anyV).length_eq
          rw [List.filter_append, List.length_append] at hG_v
          have hsel_all : sel.filter anyV = sel :=
            List.filter_eq_self.mpr fun e he => by
              have hp := (List.mem_filter.mp he).2
              simp only [pPt, decide_eq_true_eq] at hp
              exact decide_eq_true ⟨u, cy, y, hp⟩
          have hex_v0 : extra.filter anyV = [] := by
            rw [List.filter_eq_nil_iff]; intro e he
            simp only [anyV, decide_eq_true_eq, not_exists]
            exact hex_noV e he
          have hrep_le : ((List.replicate kB (mkVBridge u cy y)).filter anyV).length ≤ kB :=
            (List.length_filter_le _ _).trans (by simp)
          rw [List.filter_append, List.filter_append, hex_v0, List.append_nil, List.length_append]
          rw [hsel_all] at hG_v; omega
        have hpt1 : IsPortalAligned m0 h
            (List.replicate kB (mkVBridge u cy y) ++ extra ++ rest) := by
          constructor
          · intro e he u' cy' y' hvb
            rcases List.mem_append.mp he with h12 | hrest
            · rcases List.mem_append.mp h12 with hrep | hex
              · rw [(List.mem_replicate.mp hrep).2] at hvb
                have huq := isVBridgeAt_unique hvb ⟨hu1, Or.inl rfl⟩
                rw [huq.1, huq.2.2]
                exact hpt.1 _ he0_mem u cy y he0_vb
              · exact absurd hvb (hex_noV e hex u' cy' y')
            · exact hpt.1 e (hperm.mem_iff.mpr (List.mem_append_right _ hrest)) u' cy' y' hvb
          · intro e he cx' v' x' hhb
            rcases List.mem_append.mp he with h12 | hrest
            · rcases List.mem_append.mp h12 with hrep | hex
              · rw [(List.mem_replicate.mp hrep).2] at hhb
                rcases hhb with ⟨_, h | h⟩ <;> simp [mkVBridge_eq, mkHBridge_eq, Prod.swap] at h
              · exact absurd hhb (hex_noH e hex cx' v' x')
            · exact hpt.2 e (hperm.mem_iff.mpr (List.mem_append_right _ hrest)) cx' v' x' hhb
        have hoV1 : ∀ u', 1 ≤ u' → u' < 2 * 2 ^ h → ∀ j ≤ lev2 h u', ∀ q < 2 * 2 ^ h,
            ((List.replicate kB (mkVBridge u cy y) ++ extra ++ rest).filter fun e =>
              isVBridgeOn u' e && inOpenSeg (2 * 2 ^ j) q (vBridgeCoord e)).length ≤ r0 := by
          intro u' hu1' hu2' j hj q hq
          set pO : GVert × GVert → Bool :=
            fun e => isVBridgeOn u' e && inOpenSeg (2 * 2 ^ j) q (vBridgeCoord e)
          have hG_o := (hperm.filter pO).length_eq
          rw [List.filter_append, List.length_append] at hG_o
          have hex_o : extra.filter pO = [] := by
            rw [List.filter_eq_nil_iff]; intro e he
            simp only [pO, isVBridgeOn_eq, Bool.and_eq_true, decide_eq_true_eq, not_and]
            intro ⟨cy', y', hvb⟩ _; exact hex_noV e he u' cy' y' hvb
          rw [List.filter_append, List.filter_append, hex_o, List.append_nil, List.length_append]
          have hle : ((List.replicate kB (mkVBridge u cy y)).filter pO).length ≤
              (sel.filter pO).length := by
            cases hp : pO (mkVBridge u cy y)
            · have : (List.replicate kB (mkVBridge u cy y)).filter pO = [] := by
                rw [List.filter_eq_nil_iff]; intro e he
                rw [(List.mem_replicate.mp he).2]; simp [hp]
              rw [this]; simp
            · have hsel_all : sel.filter pO = sel := List.filter_eq_self.mpr fun e he => by
                have hvb : IsVBridgeAt u cy y e := of_decide_eq_true (List.mem_filter.mp he).2
                simp only [pO, Bool.and_eq_true] at hp ⊢
                have hu_eq : u' = u := (isVBridgeAt_unique
                  (isVBridgeAt_of_isVBridgeOn hp.1) ⟨hu1, Or.inl rfl⟩).1
                subst hu_eq
                have he_on : isVBridgeOn u' e = true := decide_eq_true ⟨cy, y, hvb⟩
                have hc_eq : vBridgeCoord e = (cy, y) := by
                  have := isVBridgeAt_unique (isVBridgeAt_of_isVBridgeOn he_on) hvb
                  exact Prod.ext this.2.1 this.2.2
                refine ⟨he_on, ?_⟩
                rw [hc_eq]; simpa [vBridgeCoord_port, mkVBridge_eq] using hp.2
              have h1 : ((List.replicate kB (mkVBridge u cy y)).filter pO).length ≤ kB :=
                (List.length_filter_le _ _).trans (by simp)
              rw [hsel_all]; omega
          have hbound : (G.filter pO).length ≤ r0 := hoV u' hu1' hu2' j hj q hq
          omega
        have hoH1 : ∀ v, 1 ≤ v → v < 2 * 2 ^ h → ∀ j ≤ lev2 h v, ∀ q < 2 * 2 ^ h,
            ((List.replicate kB (mkVBridge u cy y) ++ extra ++ rest).filter fun e =>
              isHBridgeOn v e && inOpenSeg (2 ^ j) q (hBridgeCoord e)).length ≤ r0 := by
          intro v hv1 hv2 j hj q hq
          set pO : GVert × GVert → Bool :=
            fun e => isHBridgeOn v e && inOpenSeg (2 ^ j) q (hBridgeCoord e)
          have hG_o := (hperm.filter pO).length_eq
          rw [List.filter_append, List.length_append] at hG_o
          have hrep_o : (List.replicate kB (mkVBridge u cy y)).filter pO = [] := by
            rw [List.filter_eq_nil_iff]; intro e he
            rw [(List.mem_replicate.mp he).2]
            simp only [pO, isHBridgeOn_eq, Bool.and_eq_true, decide_eq_true_eq, not_and]
            intro ⟨cx, x, _, hhb⟩ _
            rcases hhb with h | h <;> simp [mkVBridge_eq, mkHBridge_eq, Prod.swap] at h
          have hex_o : extra.filter pO = [] := by
            rw [List.filter_eq_nil_iff]; intro e he
            simp only [pO, isHBridgeOn_eq, Bool.and_eq_true, decide_eq_true_eq, not_and]
            intro ⟨cx, x, hhb⟩ _; exact hex_noH e he cx v x hhb
          rw [List.filter_append, List.filter_append, hrep_o, hex_o, List.nil_append,
            List.nil_append]
          have hbound : (G.filter pO).length ≤ r0 := hoH v hv1 hv2 j hj q hq
          omega
        obtain ⟨G', hev', hval', hcon'a, hcon'b, hcost', hpt', hbV', hoH'⟩ :=
          ih _ hlen_drop hev1 hval1 hcon1b hpt1 hoV1 hoH1
        exact ⟨G', hev', hval', fun x hx => hcon'a x (hcon1a x hx), hcon'b,
          le_trans hcost' hcost1, hpt', hbV', hoH'⟩
  -- Step 4b: symmetrically reduce all horizontal bridges by strong induction on `anyH`.
  have hstepH : ∀ N (G : List (GVert × GVert)), (G.filter anyH).length ≤ N →
      (∀ x, Even (degree G x)) → (∀ e ∈ G, IsValidGridEdge (2 ^ h) e) →
      (∀ e ∈ G, Relation.EqvGen (fun a b => (a, b) ∈ G) e.1 root) →
      IsPortalAligned m0 h G →
      (∀ u, 1 ≤ u → u < 2 * 2 ^ h →
        (∀ j ≤ lev2 h u, ∀ q < 2 * 2 ^ h,
          (G.filter fun e => isVBridgeOn u e && inOpenSeg (2 * 2 ^ j) q (vBridgeCoord e)).length ≤
            r0) ∧
        (∀ cy y, (G.filter fun e => decide (IsVBridgeAt u cy y e)).length ≤ 2)) →
      (∀ v, 1 ≤ v → v < 2 * 2 ^ h → ∀ j ≤ lev2 h v, ∀ q < 2 * 2 ^ h,
        (G.filter fun e => isHBridgeOn v e && inOpenSeg (2 ^ j) q (hBridgeCoord e)).length ≤ r0) →
      ∃ G' : List (GVert × GVert),
        (∀ x, Even (degree G' x)) ∧ (∀ e ∈ G', IsValidGridEdge (2 ^ h) e) ∧
        (∀ x, Relation.EqvGen (fun a b => (a, b) ∈ G) x root →
          Relation.EqvGen (fun a b => (a, b) ∈ G') x root) ∧
        (∀ e ∈ G', Relation.EqvGen (fun a b => (a, b) ∈ G') e.1 root) ∧
        (G'.map gEdgeCost).sum ≤ (G.map gEdgeCost).sum ∧
        IsPortalAligned m0 h G' ∧ IsCrossingBounded r0 h G' := by
    intro N
    induction N with
    | zero =>
      intro G hN hev hval hcn hpt hbV hoH
      refine ⟨G, hev, hval, fun _ hx => hx, hcn, le_refl _, hpt, ⟨hbV, ?_⟩⟩
      intro v hv1 hv2
      refine ⟨hoH v hv1 hv2, fun cx x => ?_⟩
      have hsub : (G.filter fun e => decide (IsHBridgeAt cx v x e)).length ≤
          (G.filter anyH).length := by
        clear hN hev hval hcn hpt hbV hoH
        induction G with
        | nil => simp
        | cons e es ih =>
          simp only [List.filter_cons]
          by_cases h1 : IsHBridgeAt cx v x e
          · have h2 : anyH e = true := decide_eq_true ⟨cx, v, x, h1⟩
            simp [h1, h2]; omega
          · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
            cases h2 : anyH e <;> simp <;> omega
      omega
    | succ N ih =>
      intro G hN hev hval hcn hpt hbV hoH
      by_cases hdone : ∀ v, 1 ≤ v → v < 2 * 2 ^ h → ∀ cx x,
          (G.filter fun e => decide (IsHBridgeAt cx v x e)).length ≤ 2
      · exact ⟨G, hev, hval, fun _ hx => hx, hcn, le_refl _, hpt,
          ⟨hbV, fun v hv1 hv2 => ⟨hoH v hv1 hv2, hdone v hv1 hv2⟩⟩⟩
      · push Not at hdone
        obtain ⟨v, hv1, hv2, cx, x, hgt2⟩ := hdone
        set pPt : GVert × GVert → Bool := fun e => decide (IsHBridgeAt cx v x e)
        set sel := G.filter pPt
        set rest := G.filter fun e => !pPt e
        have hperm : G.Perm (sel ++ rest) := (perm_filter_append_filter_not pPt G).symm
        set pts := List.replicate sel.length (cx, x)
        have hpts_ne : pts ≠ [] := by
          intro h0; have := congrArg List.length h0
          rw [List.length_replicate, List.length_nil] at this; omega
        have hlen : sel.length = pts.length := by simp [pts]
        have hsel_hb : ∀ i (hi : i < pts.length),
            IsHBridgeAt (pts[i]'hi).1 v (pts[i]'hi).2 (sel[i]'(hlen.symm ▸ hi)) := by
          intro i hi
          have hmem : sel[i]'(hlen.symm ▸ hi) ∈ sel := List.getElem_mem _
          have hp := (List.mem_filter.mp hmem).2
          simp only [pPt, decide_eq_true_eq] at hp
          simpa [pts] using hp
        have hpw : pts.Pairwise fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2 := by
          simp [pts, List.pairwise_replicate]
        have he0_mem : sel[0]'(by omega) ∈ G := (List.mem_filter.mp (List.getElem_mem _)).1
        have he0_hb : IsHBridgeAt cx v x (sel[0]'(by omega)) := by
          have := hsel_hb 0 (by simp [pts]; omega); simpa [pts] using this
        have hcx_b : cx < 2 * 2 ^ h ∧ (cx : ℝ) ≤ x ∧ x ≤ (cx : ℝ) + 1 := by
          have he0_on : isHBridgeOn v (sel[0]'(by omega)) = true := decide_eq_true ⟨cx, x, he0_hb⟩
          have hb := hBridgeCoord_in_bounds (hval _ he0_mem) he0_on
          have huq := isHBridgeAt_unique (isHBridgeAt_of_isHBridgeOn he0_on) he0_hb
          rwa [huq.1, huq.2.2] at hb
        have hpts_b : ∀ p ∈ pts, p.1 < 2 * 2 ^ h ∧ (p.1 : ℝ) ≤ p.2 ∧ p.2 ≤ (p.1 : ℝ) + 1 := by
          intro p hp; rw [(List.mem_replicate.mp hp).2]; exact hcx_b
        obtain ⟨G₁, hev1, hval1, hcon1a, hcon1b, hcost1, extra, rfl, hextra⟩ :=
          patch_hBridges hv1 hv2 hev hval hcn hperm hpts_ne hlen hsel_hb hpw hpts_b
        have hpMin_eq : pts.head hpts_ne = (cx, x) := by
          cases hlen0 : sel.length with
          | zero => omega
          | succ n => simp [pts, hlen0]
        have hpMax_eq : pts.getLast hpts_ne = (cx, x) :=
          (List.mem_replicate.mp (List.getLast_mem hpts_ne)).2
        rw [hpMax_eq] at hev1 hval1 hcon1a hcon1b hcost1 hextra
        rw [hpMin_eq] at hcost1 hextra
        simp only [sub_self, mul_zero, add_zero] at hcost1
        set kB := if pts.length % 2 = 1 then 1 else 2
        have hkB_le : kB ≤ 2 := by dsimp only [kB]; split_ifs <;> omega
        have hex_cell : ∀ e ∈ extra, e.1.cell = e.2.cell := by
          intro e he
          rcases (hextra e he).2 with hc | ⟨u', _, _, h1, h2, _⟩
          · exact hc
          · omega
        have hex_noH : ∀ e ∈ extra, ∀ cx' v' x', ¬ IsHBridgeAt cx' v' x' e :=
          fun e he => (hextra e he).1
        have hex_noV : ∀ e ∈ extra, ∀ u' cy' y', ¬ IsVBridgeAt u' cy' y' e := by
          intro e he u' cy' y' hvb
          have hc := hex_cell e he
          rcases hvb with ⟨hupos, rfl | rfl⟩ <;>
            (simp [mkVBridge_eq, Prod.swap] at hc; omega)
        have hlen_drop : ((List.replicate kB (mkHBridge cx v x) ++ extra ++ rest).filter
            anyH).length ≤ N := by
          have hG_h := (hperm.filter anyH).length_eq
          rw [List.filter_append, List.length_append] at hG_h
          have hsel_all : sel.filter anyH = sel :=
            List.filter_eq_self.mpr fun e he => by
              have hp := (List.mem_filter.mp he).2
              simp only [pPt, decide_eq_true_eq] at hp
              exact decide_eq_true ⟨cx, v, x, hp⟩
          have hex_h0 : extra.filter anyH = [] := by
            rw [List.filter_eq_nil_iff]; intro e he
            simp only [anyH, decide_eq_true_eq, not_exists]
            exact hex_noH e he
          have hrep_le : ((List.replicate kB (mkHBridge cx v x)).filter anyH).length ≤ kB :=
            (List.length_filter_le _ _).trans (by simp)
          rw [List.filter_append, List.filter_append, hex_h0, List.append_nil, List.length_append]
          rw [hsel_all] at hG_h; omega
        have hpt1 : IsPortalAligned m0 h
            (List.replicate kB (mkHBridge cx v x) ++ extra ++ rest) := by
          constructor
          · intro e he u' cy' y' hvb
            rcases List.mem_append.mp he with h12 | hrest
            · rcases List.mem_append.mp h12 with hrep | hex
              · rw [(List.mem_replicate.mp hrep).2] at hvb
                rcases hvb with ⟨_, h | h⟩ <;> simp [mkVBridge_eq, mkHBridge_eq, Prod.swap] at h
              · exact absurd hvb (hex_noV e hex u' cy' y')
            · exact hpt.1 e (hperm.mem_iff.mpr (List.mem_append_right _ hrest)) u' cy' y' hvb
          · intro e he cx' v' x' hhb
            rcases List.mem_append.mp he with h12 | hrest
            · rcases List.mem_append.mp h12 with hrep | hex
              · rw [(List.mem_replicate.mp hrep).2] at hhb
                have huq := isHBridgeAt_unique hhb ⟨hv1, Or.inl rfl⟩
                rw [huq.2.1, huq.2.2]
                exact hpt.2 _ he0_mem cx v x he0_hb
              · exact absurd hhb (hex_noH e hex cx' v' x')
            · exact hpt.2 e (hperm.mem_iff.mpr (List.mem_append_right _ hrest)) cx' v' x' hhb
        have hbV1 : ∀ u, 1 ≤ u → u < 2 * 2 ^ h →
            (∀ j ≤ lev2 h u, ∀ q < 2 * 2 ^ h,
              ((List.replicate kB (mkHBridge cx v x) ++ extra ++ rest).filter fun e =>
                isVBridgeOn u e && inOpenSeg (2 * 2 ^ j) q (vBridgeCoord e)).length ≤ r0) ∧
            (∀ cy y, ((List.replicate kB (mkHBridge cx v x) ++ extra ++ rest).filter fun e =>
              decide (IsVBridgeAt u cy y e)).length ≤ 2) := by
          intro u hu1 hu2
          have hfilter_le : ∀ (pV : GVert × GVert → Bool),
              (∀ e, (∀ u' cy' y', ¬ IsVBridgeAt u' cy' y' e) → pV e = false) →
              ((List.replicate kB (mkHBridge cx v x) ++ extra ++ rest).filter pV).length ≤
                (G.filter pV).length := by
            intro pV hpV
            have hG_v := (hperm.filter pV).length_eq
            rw [List.filter_append, List.length_append] at hG_v
            have hrep0 : (List.replicate kB (mkHBridge cx v x)).filter pV = [] := by
              rw [List.filter_eq_nil_iff]; intro e he
              rw [(List.mem_replicate.mp he).2]
              have hno : ∀ u' cy' y', ¬ IsVBridgeAt u' cy' y' (mkHBridge cx v x) :=
                fun u' cy' y' hvb => by
                  rcases hvb with ⟨_, h | h⟩ <;> simp [mkVBridge_eq, mkHBridge_eq, Prod.swap] at h
              rw [hpV _ hno]; exact Bool.false_ne_true
            have hex0 : extra.filter pV = [] := by
              rw [List.filter_eq_nil_iff]; intro e he; simp [hpV e (hex_noV e he)]
            rw [List.filter_append, List.filter_append, hrep0, hex0, List.nil_append,
              List.nil_append]; omega
          refine ⟨fun j hj q hq => ?_, fun cy y => ?_⟩
          · exact (hfilter_le _ fun e hno => by
              have : isVBridgeOn u e = false := by
                simp only [isVBridgeOn_eq, decide_eq_false_iff_not, not_exists]
                exact hno u
              simp [this]).trans ((hbV u hu1 hu2).1 j hj q hq)
          · exact (hfilter_le _ fun e hno => by
              simp [hno u cy y]).trans ((hbV u hu1 hu2).2 cy y)
        have hoH1 : ∀ v', 1 ≤ v' → v' < 2 * 2 ^ h → ∀ j ≤ lev2 h v', ∀ q < 2 * 2 ^ h,
            ((List.replicate kB (mkHBridge cx v x) ++ extra ++ rest).filter fun e =>
              isHBridgeOn v' e && inOpenSeg (2 ^ j) q (hBridgeCoord e)).length ≤ r0 := by
          intro v' hv1' hv2' j hj q hq
          set pO : GVert × GVert → Bool :=
            fun e => isHBridgeOn v' e && inOpenSeg (2 ^ j) q (hBridgeCoord e)
          have hG_o := (hperm.filter pO).length_eq
          rw [List.filter_append, List.length_append] at hG_o
          have hex_o : extra.filter pO = [] := by
            rw [List.filter_eq_nil_iff]; intro e he
            simp only [pO, isHBridgeOn_eq, Bool.and_eq_true, decide_eq_true_eq, not_and]
            intro ⟨cx', x', hhb⟩ _; exact hex_noH e he cx' v' x' hhb
          rw [List.filter_append, List.filter_append, hex_o, List.append_nil, List.length_append]
          have hle : ((List.replicate kB (mkHBridge cx v x)).filter pO).length ≤
              (sel.filter pO).length := by
            cases hp : pO (mkHBridge cx v x)
            · have : (List.replicate kB (mkHBridge cx v x)).filter pO = [] := by
                rw [List.filter_eq_nil_iff]; intro e he
                rw [(List.mem_replicate.mp he).2]; simp [hp]
              rw [this]; simp
            · have hsel_all : sel.filter pO = sel := List.filter_eq_self.mpr fun e he => by
                have hhb : IsHBridgeAt cx v x e := of_decide_eq_true (List.mem_filter.mp he).2
                simp only [pO, Bool.and_eq_true] at hp ⊢
                have hv_eq : v' = v := (isHBridgeAt_unique
                  (isHBridgeAt_of_isHBridgeOn hp.1) ⟨hv1, Or.inl rfl⟩).2.1
                subst hv_eq
                have he_on : isHBridgeOn v' e = true := decide_eq_true ⟨cx, x, hhb⟩
                have hc_eq : hBridgeCoord e = (cx, x) := by
                  have := isHBridgeAt_unique (isHBridgeAt_of_isHBridgeOn he_on) hhb
                  exact Prod.ext this.1 this.2.2
                refine ⟨he_on, ?_⟩
                rw [hc_eq]; simpa [hBridgeCoord_port, mkHBridge_eq] using hp.2
              have h1 : ((List.replicate kB (mkHBridge cx v x)).filter pO).length ≤ kB :=
                (List.length_filter_le _ _).trans (by simp)
              rw [hsel_all]; omega
          have hbound : (G.filter pO).length ≤ r0 := hoH v' hv1' hv2' j hj q hq
          omega
        obtain ⟨G', hev', hval', hcon'a, hcon'b, hcost', hpt', hcb'⟩ :=
          ih _ hlen_drop hev1 hval1 hcon1b hpt1 hbV1 hoH1
        exact ⟨G', hev', hval', fun x hx => hcon'a x (hcon1a x hx), hcon'b,
          le_trans hcost' hcost1, hpt', hcb'⟩
  obtain ⟨G₁, hev1, hval1, hcon1a, hcon1b, hcost1, hpt1, hbV1, hoH1⟩ :=
    hstepV (H.filter anyV).length H (le_refl _) heven hvalid hconn hportal hopenV hopenH
  obtain ⟨G₂, hev2, hval2, hcon2a, hcon2b, hcost2, hpt2, hcb2⟩ :=
    hstepH (G₁.filter anyH).length G₁ (le_refl _) hev1 hval1 hcon1b hpt1 hbV1 hoH1
  exact ⟨G₂, hev2, hval2, fun x hx => hcon2a x (hcon1a x hx), hcon2b,
    le_trans hcost2 hcost1, hpt2, hcb2⟩

end Papers.arxiv_2209_05520
