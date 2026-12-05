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

public import Papers.arxiv_2209_05520.QuadtreePatch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full 4-Phase Shifted Dissection Patching Pipeline and Multi-Tour Shift Averaging

Executes the four mutually orthogonal phases of Arora's 2D shifted dissection patching lemma on top
of `QuadtreePatch` and averages over shifts `(a, b) ∈ {0, ..., L - 1}²` for `K` tours
simultaneously:

- Phase 1 (`phase1_vert_all`): bottom-up open-interval vertical patching along `x = u` up to
  `lev2 h u`.
- Phase 2 (`phase2_horiz_all`): bottom-up open-interval horizontal patching along `y = v` up to
  `lev2 h v`, immune to Phase-1 corner bridges.
- Phase 3 (`phase3_snap_all`): power-of-two level-`lev2` portal snapping (`m0 = 2^k_m`), preserving
  open-interval crossing bounds `≤ r0` and mutual orthogonality.
- Phase 4 (`phase4_reduce_all`): zero-cost single-point parity reduction reducing every occupied
  portal to at most `2` bridges, yielding `IsPortalAligned` and `IsCrossingBounded`.
- `exists_good_shift_patched_tours`: shift-averaging existence of `(a, b) ∈ {0, ..., 2^h - 1}²`
  with simultaneous total patched cost at most
  `(1 + √2 * (8 / (r0 - 1) + (h + 1) / 2^k_m)) * ∑ tourCost`.
-/

public section

namespace Papers.arxiv_2209_05520

open Cslib.Algorithms.Lean.Euler

/-! ### Divisibility, Rounding, and List-Sum Helpers -/

theorem inOpenSeg_false_of_dvd {W₀ W q m : ℕ} (hdvd : W ∣ W₀) (_hW : 0 < W)
    {p : ℕ × ℝ} (hp : p.2 = ((m * W₀ : ℕ) : ℝ)) :
    inOpenSeg W q p = false := by
  classical
  obtain ⟨k, rfl⟩ := hdvd
  simp only [inOpenSeg_eq, hp, decide_eq_false_iff_not, not_and]
  intro h1 h2
  have hlt1 : q * W < (m * k) * W := by
    have : ((q * W : ℕ) : ℝ) < (((m * k) * W : ℕ) : ℝ) := by
      have heq : m * (W * k) = (m * k) * W := by ring
      rwa [heq] at h1
    exact_mod_cast this
  have hlt2 : (m * k) * W < (q + 1) * W := by
    have : (((m * k) * W : ℕ) : ℝ) < (((q + 1) * W : ℕ) : ℝ) := by
      have heq : m * (W * k) = (m * k) * W := by ring
      rwa [heq] at h2
    exact_mod_cast this
  have hq1 : q < m * k := Nat.lt_of_mul_lt_mul_right hlt1
  have hq2 : m * k < q + 1 := Nat.lt_of_mul_lt_mul_right hlt2
  omega

/-- Unified power-of-two portal snapper for both vertical (`mult = 2`, `W_top = 2 * 2^ℓ`,
`Δ = 2^ℓ / 2^k_m`) and horizontal (`mult = 1`, `W_top = 2^ℓ`, `Δ = 2^ℓ / (2 * 2^k_m)`) lines. -/
theorem snapCoordPow2_spec {h ℓ k_m mult c₁ : ℕ} {z₁ : ℝ}
    (hℓ : ℓ ≤ h) (hmult : mult = 1 ∨ mult = 2)
    (hc₁ : c₁ < 2 * 2 ^ h) (hz1_lo : (c₁ : ℝ) ≤ z₁) (hz1_hi : z₁ ≤ (c₁ : ℝ) + 1) :
    let Wtop := mult * 2 ^ ℓ
    let Δ : ℝ := ((Wtop : ℕ) : ℝ) / (2 * ((2 ^ k_m : ℕ) : ℝ))
    let q₀ := c₁ / Wtop
    ∃ (k c₂ : ℕ),
      let z₂ : ℝ := (k : ℝ) * Δ
      |z₂ - z₁| ≤ Δ / 2 ∧
      q₀ * Wtop ≤ c₂ ∧ c₂ < (q₀ + 1) * Wtop ∧ c₂ < 2 * 2 ^ h ∧
      (c₂ : ℝ) ≤ z₂ ∧ z₂ ≤ (c₂ : ℝ) + 1 ∧
      ∀ j ≤ ℓ, ∀ q,
        inOpenSeg (mult * 2 ^ j) q (c₂, z₂) = true →
          inOpenSeg (mult * 2 ^ j) q (c₁, z₁) = true := by
  intro Wtop Δ q₀
  have hWtop_pos : 0 < Wtop := by dsimp only [Wtop]; rcases hmult with rfl | rfl <;> positivity
  have hWtop_dvd : Wtop ∣ 2 * 2 ^ h := by
    dsimp only [Wtop]
    rcases hmult with rfl | rfl
    · rw [one_mul]; exact dvd_trans (Nat.pow_dvd_pow 2 hℓ) (dvd_mul_left _ _)
    · exact Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 2 hℓ)
  have hq0_hi : (q₀ + 1) * Wtop ≤ 2 * 2 ^ h := by
    obtain ⟨M, hM⟩ := hWtop_dvd
    have hq_lt : q₀ < M := by
      dsimp only [q₀]; rw [hM, Nat.mul_comm Wtop M] at hc₁
      exact (Nat.div_lt_iff_lt_mul hWtop_pos).mpr hc₁
    rw [hM, Nat.mul_comm Wtop M]
    exact Nat.mul_le_mul_right Wtop hq_lt
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hz1_nn : 0 ≤ z₁ := le_trans (Nat.cast_nonneg _) hz1_lo
  have hq0_le_c1 : q₀ * Wtop ≤ c₁ := by
    dsimp only [q₀]; exact Nat.div_mul_le_self c₁ Wtop
  have hc1_lt_q0 : c₁ < (q₀ + 1) * Wtop := by
    dsimp only [q₀]; rw [Nat.add_mul, one_mul, Nat.mul_comm (c₁ / Wtop) Wtop]
    have := Nat.div_add_mod c₁ Wtop
    have := Nat.mod_lt c₁ hWtop_pos
    omega
  have hz1_in_lo : ((q₀ * Wtop : ℕ) : ℝ) ≤ z₁ := le_trans (by exact_mod_cast hq0_le_c1) hz1_lo
  have hz1_in_hi : z₁ ≤ (((q₀ + 1) * Wtop : ℕ) : ℝ) :=
    le_trans hz1_hi (by exact_mod_cast hc1_lt_q0)
  -- Nearest integer `k = ⌊z₁ / Δ + 1/2⌋`
  let kInt : ℤ := ⌊z₁ / Δ + 1 / 2⌋
  have hkInt_nn : 0 ≤ kInt := Int.floor_nonneg.mpr (by positivity)
  let k : ℕ := kInt.toNat
  have hk_cast : (k : ℝ) = (kInt : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hkInt_nn
  set z₂ : ℝ := (k : ℝ) * Δ
  have hfloor_le : (kInt : ℝ) ≤ z₁ / Δ + 1 / 2 := Int.floor_le _
  have hlt_floor : z₁ / Δ + 1 / 2 < (kInt : ℝ) + 1 := Int.lt_floor_add_one _
  have hdist : |z₂ - z₁| ≤ Δ / 2 := by
    rw [abs_le]
    have h1 : (k : ℝ) * Δ - z₁ ≤ Δ / 2 := by
      have : ((k : ℝ) - z₁ / Δ) * Δ ≤ (1 / 2) * Δ := by
        apply mul_le_mul_of_nonneg_right _ hΔ_pos.le; rw [hk_cast]; linarith
      have hne : Δ ≠ 0 := hΔ_pos.ne'
      have heq : ((k : ℝ) - z₁ / Δ) * Δ = (k : ℝ) * Δ - z₁ := by field_simp
      linarith
    have h2 : -(Δ / 2) ≤ (k : ℝ) * Δ - z₁ := by
      have : -(1 / 2) * Δ ≤ ((k : ℝ) - z₁ / Δ) * Δ := by
        apply mul_le_mul_of_nonneg_right _ hΔ_pos.le; rw [hk_cast]; linarith
      have hne : Δ ≠ 0 := hΔ_pos.ne'
      have heq : ((k : ℝ) - z₁ / Δ) * Δ = (k : ℝ) * Δ - z₁ := by field_simp
      linarith
    exact ⟨h2, h1⟩
  -- Rounding preserves any closed interval whose endpoints are integer multiples of `Δ`!
  have hround_monotone_lo : ∀ m : ℕ, (m : ℝ) * Δ ≤ z₁ → (m : ℝ) * Δ ≤ z₂ := by
    intro m hm
    have hle : (m : ℝ) ≤ z₁ / Δ := (le_div_iff₀ hΔ_pos).mpr hm
    have hmi : (m : ℤ) ≤ kInt := Int.le_floor.mpr (by push_cast; linarith)
    have hmr : (m : ℝ) ≤ (k : ℝ) := by rw [hk_cast]; exact_mod_cast hmi
    exact mul_le_mul_of_nonneg_right hmr hΔ_pos.le
  have hround_monotone_hi : ∀ m : ℕ, z₁ ≤ (m : ℝ) * Δ → z₂ ≤ (m : ℝ) * Δ := by
    intro m hm
    have hle : z₁ / Δ ≤ (m : ℝ) := (div_le_iff₀ hΔ_pos).mpr hm
    have hlt : kInt < (m : ℤ) + 1 := Int.floor_lt.mpr (by push_cast; linarith)
    have hmi : kInt ≤ (m : ℤ) := by omega
    have hmr : (k : ℝ) ≤ (m : ℝ) := by rw [hk_cast]; exact_mod_cast hmi
    exact mul_le_mul_of_nonneg_right hmr hΔ_pos.le
  -- `q₀ * Wtop` and `(q₀ + 1) * Wtop` are multiples of `Δ` (with factor `2 * 2^k_m`)
  have hmult_Wtop : ∀ q : ℕ, ((q * Wtop : ℕ) : ℝ) = ((q * (2 * 2 ^ k_m) : ℕ) : ℝ) * Δ := by
    intro q; dsimp only [Δ]; push_cast; field_simp
  have hz2_lo : ((q₀ * Wtop : ℕ) : ℝ) ≤ z₂ := by
    rw [hmult_Wtop q₀] at hz1_in_lo ⊢; exact hround_monotone_lo _ hz1_in_lo
  have hz2_hi : z₂ ≤ (((q₀ + 1) * Wtop : ℕ) : ℝ) := by
    rw [hmult_Wtop (q₀ + 1)] at hz1_in_hi ⊢; exact hround_monotone_hi _ hz1_in_hi
  -- Choose leaf cell `c₂ ∈ [q₀ * Wtop, (q₀ + 1) * Wtop - 1]`
  classical
  let c₂ : ℕ := if z₂ = (((q₀ + 1) * Wtop : ℕ) : ℝ) then (q₀ + 1) * Wtop - 1 else Int.toNat ⌊z₂⌋
  have hc2_props : q₀ * Wtop ≤ c₂ ∧ c₂ < (q₀ + 1) * Wtop ∧ (c₂ : ℝ) ≤ z₂ ∧ z₂ ≤ (c₂ : ℝ) + 1 := by
    dsimp only [c₂]
    split_ifs with heq
    · have hge1 : 1 ≤ (q₀ + 1) * Wtop := by nlinarith
      have hcast : (((q₀ + 1) * Wtop - 1 : ℕ) : ℝ) = (((q₀ + 1) * Wtop : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub hge1]; simp
      refine ⟨by rw [Nat.add_mul, one_mul]; omega, by omega, ?_, ?_⟩
      · rw [heq, hcast]; linarith
      · rw [heq, hcast]; linarith
    · have hlt : z₂ < (((q₀ + 1) * Wtop : ℕ) : ℝ) := lt_of_le_of_ne hz2_hi heq
      have hnn : 0 ≤ ⌊z₂⌋ := Int.floor_nonneg.mpr (le_trans (Nat.cast_nonneg _) hz2_lo)
      have hc_cast : ((Int.toNat ⌊z₂⌋ : ℕ) : ℝ) = (⌊z₂⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      have hge_i : ((q₀ * Wtop : ℕ) : ℤ) ≤ ⌊z₂⌋ := Int.le_floor.mpr (by exact_mod_cast hz2_lo)
      have hlt_i : ⌊z₂⌋ < (((q₀ + 1) * Wtop : ℕ) : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hlt)
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [hc_cast]; exact Int.floor_le z₂
      · rw [hc_cast]; exact le_of_lt (Int.lt_floor_add_one z₂)
  refine ⟨k, c₂, hdist, hc2_props.1, hc2_props.2.1, lt_of_lt_of_le hc2_props.2.1 hq0_hi,
    hc2_props.2.2.1, hc2_props.2.2.2, ?_⟩
  -- Open-segment monotonicity: `inOpenSeg (mult * 2^j) q` cannot go from false to true.
  intro j hj q hin2
  simp only [inOpenSeg_eq, decide_eq_true_eq] at hin2 ⊢
  by_cases hcase : ℓ ≤ j + 1 + k_m
  · -- `mult * 2^j` is a positive integer multiple of `Δ`!
    set f : ℕ := 2 ^ (j + 1 + k_m - ℓ)
    have hmul_seg : ∀ r : ℕ, ((r * (mult * 2 ^ j) : ℕ) : ℝ) = ((r * f : ℕ) : ℝ) * Δ := by
      intro r
      have hpow : 2 ^ ℓ * 2 ^ (j + 1 + k_m - ℓ) = 2 ^ (j + 1 + k_m) := by
        rw [← pow_add, Nat.add_sub_cancel' hcase]
      have h2 : (2 : ℝ) * (2 ^ k_m : ℕ) * ((mult * 2 ^ j : ℕ) : ℝ) =
          ((f : ℕ) : ℝ) * ((Wtop : ℕ) : ℝ) := by
        dsimp only [f, Wtop]; push_cast
        have hnat : 2 * 2 ^ k_m * (mult * 2 ^ j) = 2 ^ (j + 1 + k_m - ℓ) * (mult * 2 ^ ℓ) := by
          calc 2 * 2 ^ k_m * (mult * 2 ^ j) = mult * (2 ^ j * 2 ^ 1 * 2 ^ k_m) := by ring
            _ = mult * 2 ^ (j + 1 + k_m) := by rw [← pow_add, ← pow_add]
            _ = mult * (2 ^ ℓ * 2 ^ (j + 1 + k_m - ℓ)) := by rw [hpow]
            _ = 2 ^ (j + 1 + k_m - ℓ) * (mult * 2 ^ ℓ) := by ring
        exact_mod_cast hnat
      dsimp only [Δ]; push_cast; field_simp
      calc (r : ℝ) * (mult : ℝ) * 2 ^ j * 2 * 2 ^ k_m
          = (r : ℝ) * ((2 * (2 ^ k_m : ℕ)) * ((mult * 2 ^ j : ℕ) : ℝ)) := by push_cast; ring
        _ = (r : ℝ) * (((f : ℕ) : ℝ) * ((Wtop : ℕ) : ℝ)) := by rw [h2]
        _ = (r : ℝ) * (f : ℝ) * (Wtop : ℝ) := by ring
    constructor
    · by_contra hle; push Not at hle
      rw [hmul_seg q] at hle hin2
      linarith [hround_monotone_hi (q * f) hle]
    · by_contra hge; push Not at hge
      rw [hmul_seg (q + 1)] at hge hin2
      linarith [hround_monotone_lo ((q + 1) * f) hge]
  · -- `j + 1 + k_m < ℓ`: `Δ` is an integer multiple of `mult * 2^j`, so `z₂ = k * Δ` is NOT open!
    exfalso
    set g : ℕ := 2 ^ (ℓ - (j + 1 + k_m))
    have hpow : 2 ^ (j + 1 + k_m) * g = 2 ^ ℓ := by
      dsimp only [g]; rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hΔ_eq : Δ = ((g * (mult * 2 ^ j) : ℕ) : ℝ) := by
      dsimp only [Δ, Wtop]
      have hnat : mult * 2 ^ ℓ = (g * (mult * 2 ^ j)) * (2 * 2 ^ k_m) := by
        calc mult * 2 ^ ℓ = mult * (2 ^ (j + 1 + k_m) * g) := by rw [hpow]
          _ = mult * ((2 ^ j * 2 ^ 1 * 2 ^ k_m) * g) := by rw [pow_add, pow_add]
          _ = (g * (mult * 2 ^ j)) * (2 * 2 ^ k_m) := by ring
      rw [hnat]; push_cast; field_simp
    have hz2_eq : z₂ = (((k * g) * (mult * 2 ^ j) : ℕ) : ℝ) := by
      dsimp only [z₂]; rw [hΔ_eq]; push_cast; ring
    have hbad := inOpenSeg_false_of_dvd (W₀ := mult * 2 ^ j) (W := mult * 2 ^ j) (q := q)
      (m := k * g) (dvd_refl _) (by rcases hmult with rfl | rfl <;> positivity) (p := (c₂, z₂))
      hz2_eq
    classical
    simp only [inOpenSeg_eq, decide_eq_false_iff_not] at hbad
    exact hbad hin2

/-! ### Phase 1: Bottom-Up Vertical Patching Across All Lines -/

private abbrev PhasePatchInv [DecidableEq GVert] (h : ℕ) (H H' : List (GVert × GVert))
    (root : GVert) (Q : Prop) : Prop :=
  (∀ x, Even (degree H' x)) ∧
  (∀ e ∈ H', IsValidGridEdge (2 ^ h) e) ∧
  (∀ x, Relation.EqvGen (fun a b => (a, b) ∈ H) x root →
    Relation.EqvGen (fun a b => (a, b) ∈ H') x root) ∧
  (∀ e ∈ H', Relation.EqvGen (fun a b => (a, b) ∈ H') e.1 root) ∧
  Q

/-- Executes all `q < 2 * 2^h` vertical open segments at level `j ≤ lev2 h u` on line `x = u`. -/
private theorem exec_vLevel [DecidableEq GVert] {h r0 u j : ℕ}
    (hu1 : 1 ≤ u) (hu2 : u < 2 * 2 ^ h) (hj : j ≤ lev2 h u)
    {H : List (GVert × GVert)} {root : GVert}
    (heven : ∀ x, Even (degree H x))
    (hvalid : ∀ e ∈ H, IsValidGridEdge (2 ^ h) e)
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 root)
    {pts : List (ℕ × ℝ)}
    (hpts : pts.Perm ((H.filter (isVBridgeOn u)).map vBridgeCoord)) :
    let W := 2 * 2 ^ j
    let step := levelPatchStep r0 (2 ^ h) W pts
    ∃ H' : List (GVert × GVert),
      PhasePatchInv h H H' root (
      (H'.map gEdgeCost).sum ≤ (H.map gEdgeCost).sum + 4 * (W : ℝ) * (step.2 : ℝ) ∧
      step.1.Perm ((H'.filter (isVBridgeOn u)).map vBridgeCoord) ∧
      (∀ u' ≠ u, H'.filter (isVBridgeOn u') = H.filter (isVBridgeOn u')) ∧
      (∀ v', ∃ extraC : List (ℕ × ℝ),
        (∀ p ∈ extraC, ∃ m : ℕ, p.2 = ((m * 2 ^ lev2 h v' : ℕ) : ℝ)) ∧
        ((H'.filter (isHBridgeOn v')).map hBridgeCoord).Perm
          (((H.filter (isHBridgeOn v')).map hBridgeCoord) ++ extraC))) := by
  intro W step
  suffices hfold : ∀ m : ℕ,
      let st := (List.range m).foldl (fun s q => segPatchStep r0 W q s) (pts, 0)
      ∃ H' : List (GVert × GVert),
        PhasePatchInv h H H' root (
        (H'.map gEdgeCost).sum ≤ (H.map gEdgeCost).sum + 4 * (W : ℝ) * (st.2 : ℝ) ∧
        st.1.Perm ((H'.filter (isVBridgeOn u)).map vBridgeCoord) ∧
        (∀ u' ≠ u, H'.filter (isVBridgeOn u') = H.filter (isVBridgeOn u')) ∧
        (∀ v', ∃ extraC : List (ℕ × ℝ),
          (∀ p ∈ extraC, ∃ m : ℕ, p.2 = ((m * 2 ^ lev2 h v' : ℕ) : ℝ)) ∧
          ((H'.filter (isHBridgeOn v')).map hBridgeCoord).Perm
            (((H.filter (isHBridgeOn v')).map hBridgeCoord) ++ extraC))) by
    exact hfold (2 * 2 ^ h)
  intro m
  induction m with
  | zero =>
    exact ⟨H, heven, hvalid, fun _ hx => hx, hconn, by simp, hpts,
      fun _ _ => rfl, fun _ => ⟨[], by simp, by simp⟩⟩
  | succ m ih =>
    obtain ⟨H1, hev1, hval1, hcon1a, hcon1b, hcost1, hst1, hoth1, hcor1⟩ := ih
    set st1 := (List.range m).foldl (fun s q => segPatchStep r0 W q s) (pts, 0)
    have hfold_eq : (List.range (m + 1)).foldl (fun s q => segPatchStep r0 W q s) (pts, 0) =
        segPatchStep r0 W m st1 := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨H2, hev2, hval2, hcon2a, hcon2b, hcost2, hst2, hoth2, hcor2⟩ :=
      exec_vSegPatch (r0 := r0) (q := m) hu1 hu2 hj hev1 hval1 hcon1b hst1
    have hst_mono : st1.2 ≤ (segPatchStep r0 W m st1).2 :=
      segPatchStep_snd_le r0 W m st1
    refine ⟨H2, hev2, hval2, fun x hx => hcon2a x (hcon1a x hx), hcon2b, ?_,
      hfold_eq.symm ▸ hst2, fun u' hu' => (hoth2 u' hu').trans (hoth1 u' hu'), ?_⟩
    · rw [hfold_eq]
      have hsub : (((segPatchStep r0 W m st1).2 - st1.2 : ℕ) : ℝ) =
          ((segPatchStep r0 W m st1).2 : ℝ) - (st1.2 : ℝ) := Nat.cast_sub hst_mono
      rw [hsub] at hcost2; linarith
    · intro v'
      obtain ⟨c1, hc1_d, hc1_p⟩ := hcor1 v'
      obtain ⟨c2, hc2_d, hc2_p⟩ := hcor2 v'
      refine ⟨c1 ++ c2, ?_, ?_⟩
      · intro p hp; rcases List.mem_append.mp hp with h1 | h2
        · exact hc1_d p h1
        · exact hc2_d p h2
      · exact hc2_p.trans (by rw [← List.append_assoc]; exact hc1_p.append_right c2)

/-- Executes all bottom-up vertical levels `j = 0, ..., lev2 h u` on one vertical line `x = u`. -/
private theorem exec_vLine [DecidableEq GVert] {h r0 u : ℕ}
    (hu1 : 1 ≤ u) (hu2 : u < 2 * 2 ^ h)
    {H : List (GVert × GVert)} {root : GVert}
    (heven : ∀ x, Even (degree H x))
    (hvalid : ∀ e ∈ H, IsValidGridEdge (2 ^ h) e)
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 root) :
    let pts0 := (H.filter (isVBridgeOn u)).map vBridgeCoord
    let run := axisPatchRun r0 (2 ^ h) 2 pts0 (lev2 h u + 1)
    let fullCounts := (axisPatchRun r0 (2 ^ h) 2 pts0 (h + 1)).2
    ∃ H' : List (GVert × GVert),
      PhasePatchInv h H H' root (
      (H'.map gEdgeCost).sum ≤ (H.map gEdgeCost).sum +
        ((List.range (lev2 h u + 1)).map fun j =>
          4 * ((2 * 2 ^ j : ℕ) : ℝ) * ((fullCounts.getD j 0 : ℕ) : ℝ)).sum ∧
      run.1.Perm ((H'.filter (isVBridgeOn u)).map vBridgeCoord) ∧
      (∀ u' ≠ u, H'.filter (isVBridgeOn u') = H.filter (isVBridgeOn u')) ∧
      (∀ v', ∃ extraC : List (ℕ × ℝ),
        (∀ p ∈ extraC, ∃ m : ℕ, p.2 = ((m * 2 ^ lev2 h v' : ℕ) : ℝ)) ∧
        ((H'.filter (isHBridgeOn v')).map hBridgeCoord).Perm
          (((H.filter (isHBridgeOn v')).map hBridgeCoord) ++ extraC))) := by
  intro pts0 run fullCounts
  suffices hd : ∀ d ≤ lev2 h u + 1,
      let rd := axisPatchRun r0 (2 ^ h) 2 pts0 d
      ∃ H' : List (GVert × GVert),
        (∀ x, Even (degree H' x)) ∧
        (∀ e ∈ H', IsValidGridEdge (2 ^ h) e) ∧
        (∀ x, Relation.EqvGen (fun a b => (a, b) ∈ H) x root →
          Relation.EqvGen (fun a b => (a, b) ∈ H') x root) ∧
        (∀ e ∈ H', Relation.EqvGen (fun a b => (a, b) ∈ H') e.1 root) ∧
        (H'.map gEdgeCost).sum ≤ (H.map gEdgeCost).sum +
          ((List.range d).map fun j =>
            4 * ((2 * 2 ^ j : ℕ) : ℝ) * ((fullCounts.getD j 0 : ℕ) : ℝ)).sum ∧
        rd.1.Perm ((H'.filter (isVBridgeOn u)).map vBridgeCoord) ∧
        (∀ u' ≠ u, H'.filter (isVBridgeOn u') = H.filter (isVBridgeOn u')) ∧
        (∀ v', ∃ extraC : List (ℕ × ℝ),
          (∀ p ∈ extraC, ∃ m : ℕ, p.2 = ((m * 2 ^ lev2 h v' : ℕ) : ℝ)) ∧
          ((H'.filter (isHBridgeOn v')).map hBridgeCoord).Perm
            (((H.filter (isHBridgeOn v')).map hBridgeCoord) ++ extraC)) by
    exact hd (lev2 h u + 1) (le_refl _)
  intro d hd
  induction d with
  | zero =>
    exact ⟨H, heven, hvalid, fun _ hx => hx, hconn, by simp, List.Perm.refl _,
      fun _ _ => rfl, fun _ => ⟨[], by simp, by simp⟩⟩
  | succ d ih =>
    obtain ⟨H1, hev1, hval1, hcon1a, hcon1b, hcost1, hst1, hoth1, hcor1⟩ := ih (by omega)
    obtain ⟨H2, hev2, hval2, hcon2a, hcon2b, hcost2, hst2, hoth2, hcor2⟩ :=
      exec_vLevel (r0 := r0) (j := d) hu1 hu2 (by omega) hev1 hval1 hcon1b hst1
    have hcnt_eq : (levelPatchStep r0 (2 ^ h) (2 * 2 ^ d)
        (axisPatchRun r0 (2 ^ h) 2 pts0 d).1).2 = fullCounts.getD d 0 := by
      have htake := axisPatchRun_counts_take r0 (2 ^ h) 2 pts0 (d := d + 1) (h := h + 1)
        (by have := lev2_le h u; omega)
      have hlen_d : (axisPatchRun r0 (2 ^ h) 2 pts0 d).2.length = d :=
        axisPatchRun_counts_length ..
      have hlt_f : d < fullCounts.length := by
        dsimp only [fullCounts]; rw [axisPatchRun_counts_length]; have := lev2_le h u; omega
      have hget1 : fullCounts.getD d 0 = (fullCounts.take (d + 1)).getD d 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt (by omega)]
      rw [hget1]; dsimp only [fullCounts]; rw [htake]
      change _ = ((axisPatchRun r0 (2 ^ h) 2 pts0 d).2 ++
        [(levelPatchStep r0 (2 ^ h) (2 * 2 ^ d) (axisPatchRun r0 (2 ^ h) 2 pts0 d).1).2]).getD d 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen_d, Nat.sub_self]
      simp
    refine ⟨H2, hev2, hval2, fun x hx => hcon2a x (hcon1a x hx), hcon2b, ?_, hst2,
      fun u' hu' => (hoth2 u' hu').trans (hoth1 u' hu'), ?_⟩
    · rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      rw [hcnt_eq] at hcost2; linarith
    · intro v'
      obtain ⟨c1, hc1_d, hc1_p⟩ := hcor1 v'
      obtain ⟨c2, hc2_d, hc2_p⟩ := hcor2 v'
      refine ⟨c1 ++ c2, ?_, ?_⟩
      · intro p hp; rcases List.mem_append.mp hp with h1 | h2
        · exact hc1_d p h1
        · exact hc2_d p h2
      · exact hc2_p.trans (by rw [← List.append_assoc]; exact hc1_p.append_right c2)

/-- Phase 1: patches all vertical lines `1 ≤ u < 2 * 2^h`. -/
theorem phase1_vert_all (h r0 : ℕ) [DecidableEq GVert]
    {H : List (GVert × GVert)} {root : GVert}
    (heven : ∀ x, Even (degree H x))
    (hvalid : ∀ e ∈ H, IsValidGridEdge (2 ^ h) e)
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 root) :
    let vPts0 (u : ℕ) := (H.filter (isVBridgeOn u)).map vBridgeCoord
    let vCost (u : ℕ) : ℝ :=
      let fc := (axisPatchRun r0 (2 ^ h) 2 (vPts0 u) (h + 1)).2
      ((List.range (lev2 h u + 1)).map fun j =>
        4 * ((2 * 2 ^ j : ℕ) : ℝ) * ((fc.getD j 0 : ℕ) : ℝ)).sum
    ∃ H₁ : List (GVert × GVert),
      (∀ x, Even (degree H₁ x)) ∧
      (∀ e ∈ H₁, IsValidGridEdge (2 ^ h) e) ∧
      (∀ x, Relation.EqvGen (fun a b => (a, b) ∈ H) x root →
        Relation.EqvGen (fun a b => (a, b) ∈ H₁) x root) ∧
      (∀ e ∈ H₁, Relation.EqvGen (fun a b => (a, b) ∈ H₁) e.1 root) ∧
      (H₁.map gEdgeCost).sum ≤ (H.map gEdgeCost).sum +
        ((List.range (2 * 2 ^ h)).map fun u => if 1 ≤ u then vCost u else 0).sum ∧
      (∀ u, 1 ≤ u → u < 2 * 2 ^ h →
        (axisPatchRun r0 (2 ^ h) 2 (vPts0 u) (lev2 h u + 1)).1.Perm
          ((H₁.filter (isVBridgeOn u)).map vBridgeCoord)) ∧
      (∀ v, ∃ cornersV : List (ℕ × ℝ),
        (∀ p ∈ cornersV, ∃ m : ℕ, p.2 = ((m * 2 ^ lev2 h v : ℕ) : ℝ)) ∧
        ((H₁.filter (isHBridgeOn v)).map hBridgeCoord).Perm
          (((H.filter (isHBridgeOn v)).map hBridgeCoord) ++ cornersV)) := by
  intro vPts0 vCost
  suffices hm : ∀ m ≤ 2 * 2 ^ h,
      ∃ H₁ : List (GVert × GVert),
        (∀ x, Even (degree H₁ x)) ∧
        (∀ e ∈ H₁, IsValidGridEdge (2 ^ h) e) ∧
        (∀ x, Relation.EqvGen (fun a b => (a, b) ∈ H) x root →
          Relation.EqvGen (fun a b => (a, b) ∈ H₁) x root) ∧
        (∀ e ∈ H₁, Relation.EqvGen (fun a b => (a, b) ∈ H₁) e.1 root) ∧
        (H₁.map gEdgeCost).sum ≤ (H.map gEdgeCost).sum +
          ((List.range m).map fun u => if 1 ≤ u then vCost u else 0).sum ∧
        (∀ u, 1 ≤ u → u < m →
          (axisPatchRun r0 (2 ^ h) 2 (vPts0 u) (lev2 h u + 1)).1.Perm
            ((H₁.filter (isVBridgeOn u)).map vBridgeCoord)) ∧
        (∀ u, m ≤ u → H₁.filter (isVBridgeOn u) = H.filter (isVBridgeOn u)) ∧
        (∀ v, ∃ cornersV : List (ℕ × ℝ),
          (∀ p ∈ cornersV, ∃ m : ℕ, p.2 = ((m * 2 ^ lev2 h v : ℕ) : ℝ)) ∧
          ((H₁.filter (isHBridgeOn v)).map hBridgeCoord).Perm
            (((H.filter (isHBridgeOn v)).map hBridgeCoord) ++ cornersV)) by
    obtain ⟨H₁, a, b, c, d, e, f, _, g⟩ := hm (2 * 2 ^ h) (le_refl _)
    exact ⟨H₁, a, b, c, d, e, f, g⟩
  intro m hm
  induction m with
  | zero =>
    exact ⟨H, heven, hvalid, fun _ hx => hx, hconn, by simp, fun _ _ h => by omega,
      fun _ _ => rfl, fun _ => ⟨[], by simp, by simp⟩⟩
  | succ m ih =>
    obtain ⟨H1, hev1, hval1, hcon1a, hcon1b, hcost1, hdone1, hunt1, hcor1⟩ := ih (by omega)
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases hm1 : 1 ≤ m
    · simp only [hm1, ↓reduceIte]
      have hpts_eq : (H1.filter (isVBridgeOn m)).map vBridgeCoord = vPts0 m := by
        rw [hunt1 m (le_refl m)]
      obtain ⟨H2, hev2, hval2, hcon2a, hcon2b, hcost2, hrun2, hoth2, hcor2⟩ :=
        exec_vLine (h := h) (r0 := r0) (u := m) hm1 (by omega) hev1 hval1 hcon1b
      rw [hpts_eq] at hcost2 hrun2
      refine ⟨H2, hev2, hval2, fun x hx => hcon2a x (hcon1a x hx), hcon2b,
        by linarith, ?_, fun u hu => (hoth2 u (by omega)).trans (hunt1 u (by omega)), ?_⟩
      · intro u hu1 hum
        by_cases heq : u = m
        · subst heq; exact hrun2
        · rw [hoth2 u heq]; exact hdone1 u hu1 (by omega)
      · intro v
        obtain ⟨c1, hc1_d, hc1_p⟩ := hcor1 v
        obtain ⟨c2, hc2_d, hc2_p⟩ := hcor2 v
        refine ⟨c1 ++ c2, ?_, ?_⟩
        · intro p hp; rcases List.mem_append.mp hp with h1 | h2
          · exact hc1_d p h1
          · exact hc2_d p h2
        · exact hc2_p.trans (by rw [← List.append_assoc]; exact hc1_p.append_right c2)
    · simp only [hm1, ↓reduceIte, add_zero]
      exact ⟨H1, hev1, hval1, hcon1a, hcon1b, hcost1, fun u hu1 hum => by omega,
        fun u hu => hunt1 u (by omega), hcor1⟩

/-! ### Phase 2: Bottom-Up Horizontal Patching Across All Lines -/

/-- Executes all `q < 2 * 2^h` horizontal open segments at level `j ≤ lev2 h v` on `y = v`. -/
private theorem exec_hLevel [DecidableEq GVert] {h r0 v j : ℕ}
    (hv1 : 1 ≤ v) (hv2 : v < 2 * 2 ^ h) (hj : j ≤ lev2 h v)
    {H : List (GVert × GVert)} {root : GVert}
    (heven : ∀ x, Even (degree H x))
    (hvalid : ∀ e ∈ H, IsValidGridEdge (2 ^ h) e)
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 root)
    {pts corners : List (ℕ × ℝ)}
    (hcorn : ∀ p ∈ corners, ∃ m : ℕ, p.2 = ((m * 2 ^ lev2 h v : ℕ) : ℝ))
    (hpts : (pts ++ corners).Perm ((H.filter (isHBridgeOn v)).map hBridgeCoord)) :
    let W := 2 ^ j
    let step := levelPatchStep r0 (2 ^ h) W pts
    ∃ H' : List (GVert × GVert),
      PhasePatchInv h H H' root (
      (H'.map gEdgeCost).sum ≤ (H.map gEdgeCost).sum + 4 * (W : ℝ) * (step.2 : ℝ) ∧
      (step.1 ++ corners).Perm ((H'.filter (isHBridgeOn v)).map hBridgeCoord) ∧
      (∀ v' ≠ v, H'.filter (isHBridgeOn v') = H.filter (isHBridgeOn v')) ∧
      (∀ u', ∃ extraC : List (ℕ × ℝ),
        (∀ p ∈ extraC, ∃ m : ℕ, p.2 = ((m * (2 * 2 ^ lev2 h u') : ℕ) : ℝ)) ∧
        ((H'.filter (isVBridgeOn u')).map vBridgeCoord).Perm
          (((H.filter (isVBridgeOn u')).map vBridgeCoord) ++ extraC))) := by
  intro W step
  have hcorn_f : ∀ p ∈ corners, ∀ j' ≤ lev2 h v, ∀ q', inOpenSeg (2 ^ j') q' p = false := by
    intro p hp j' hj' q'
    obtain ⟨m, hm⟩ := hcorn p hp
    exact inOpenSeg_false_of_dvd (Nat.pow_dvd_pow 2 hj') (by positivity) hm
  suffices hfold : ∀ m : ℕ,
      let st := (List.range m).foldl (fun s q => segPatchStep r0 W q s) (pts, 0)
      ∃ H' : List (GVert × GVert),
        PhasePatchInv h H H' root (
        (H'.map gEdgeCost).sum ≤ (H.map gEdgeCost).sum + 4 * (W : ℝ) * (st.2 : ℝ) ∧
        (st.1 ++ corners).Perm ((H'.filter (isHBridgeOn v)).map hBridgeCoord) ∧
        (∀ v' ≠ v, H'.filter (isHBridgeOn v') = H.filter (isHBridgeOn v')) ∧
        (∀ u', ∃ extraC : List (ℕ × ℝ),
          (∀ p ∈ extraC, ∃ m : ℕ, p.2 = ((m * (2 * 2 ^ lev2 h u') : ℕ) : ℝ)) ∧
          ((H'.filter (isVBridgeOn u')).map vBridgeCoord).Perm
            (((H.filter (isVBridgeOn u')).map vBridgeCoord) ++ extraC))) by
    exact hfold (2 * 2 ^ h)
  intro m
  induction m with
  | zero =>
    exact ⟨H, heven, hvalid, fun _ hx => hx, hconn, by simp, hpts,
      fun _ _ => rfl, fun _ => ⟨[], by simp, by simp⟩⟩
  | succ m ih =>
    obtain ⟨H1, hev1, hval1, hcon1a, hcon1b, hcost1, hst1, hoth1, hcor1⟩ := ih
    set st1 := (List.range m).foldl (fun s q => segPatchStep r0 W q s) (pts, 0)
    have hfold_eq : (List.range (m + 1)).foldl (fun s q => segPatchStep r0 W q s) (pts, 0) =
        segPatchStep r0 W m st1 := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨H2, hev2, hval2, hcon2a, hcon2b, hcost2, hst2, hoth2, hcor2⟩ :=
      exec_hSegPatch (r0 := r0) (q := m) hv1 hv2 hj hev1 hval1 hcon1b hcorn_f hst1
    have hst_mono : st1.2 ≤ (segPatchStep r0 W m st1).2 :=
      segPatchStep_snd_le r0 W m st1
    refine ⟨H2, hev2, hval2, fun x hx => hcon2a x (hcon1a x hx), hcon2b, ?_,
      hfold_eq.symm ▸ hst2, fun v' hv' => (hoth2 v' hv').trans (hoth1 v' hv'), ?_⟩
    · rw [hfold_eq]
      have hsub : (((segPatchStep r0 W m st1).2 - st1.2 : ℕ) : ℝ) =
          ((segPatchStep r0 W m st1).2 : ℝ) - (st1.2 : ℝ) := Nat.cast_sub hst_mono
      rw [hsub] at hcost2; linarith
    · intro u'
      obtain ⟨c1, hc1_d, hc1_p⟩ := hcor1 u'
      obtain ⟨c2, hc2_d, hc2_p⟩ := hcor2 u'
      refine ⟨c1 ++ c2, ?_, ?_⟩
      · intro p hp; rcases List.mem_append.mp hp with h1 | h2
        · exact hc1_d p h1
        · exact hc2_d p h2
      · exact hc2_p.trans (by rw [← List.append_assoc]; exact hc1_p.append_right c2)

/-- Executes all bottom-up horizontal levels `j = 0, ..., lev2 h v` on a single line `y = v`. -/
private theorem exec_hLine [DecidableEq GVert] {h r0 v : ℕ}
    (hv1 : 1 ≤ v) (hv2 : v < 2 * 2 ^ h)
    {H : List (GVert × GVert)} {root : GVert}
    (heven : ∀ x, Even (degree H x))
    (hvalid : ∀ e ∈ H, IsValidGridEdge (2 ^ h) e)
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 root)
    {pts0 corners : List (ℕ × ℝ)}
    (hcorn : ∀ p ∈ corners, ∃ m : ℕ, p.2 = ((m * 2 ^ lev2 h v : ℕ) : ℝ))
    (hpts : (pts0 ++ corners).Perm ((H.filter (isHBridgeOn v)).map hBridgeCoord)) :
    let run := axisPatchRun r0 (2 ^ h) 1 pts0 (lev2 h v + 1)
    let fullCounts := (axisPatchRun r0 (2 ^ h) 1 pts0 (h + 1)).2
    ∃ H' : List (GVert × GVert),
      PhasePatchInv h H H' root (
      (H'.map gEdgeCost).sum ≤ (H.map gEdgeCost).sum +
        ((List.range (lev2 h v + 1)).map fun j =>
          4 * ((2 ^ j : ℕ) : ℝ) * ((fullCounts.getD j 0 : ℕ) : ℝ)).sum ∧
      (run.1 ++ corners).Perm ((H'.filter (isHBridgeOn v)).map hBridgeCoord) ∧
      (∀ v' ≠ v, H'.filter (isHBridgeOn v') = H.filter (isHBridgeOn v')) ∧
      (∀ u', ∃ extraC : List (ℕ × ℝ),
        (∀ p ∈ extraC, ∃ m : ℕ, p.2 = ((m * (2 * 2 ^ lev2 h u') : ℕ) : ℝ)) ∧
        ((H'.filter (isVBridgeOn u')).map vBridgeCoord).Perm
          (((H.filter (isVBridgeOn u')).map vBridgeCoord) ++ extraC))) := by
  intro run fullCounts
  suffices hd : ∀ d ≤ lev2 h v + 1,
      let rd := axisPatchRun r0 (2 ^ h) 1 pts0 d
      ∃ H' : List (GVert × GVert),
        PhasePatchInv h H H' root (
        (H'.map gEdgeCost).sum ≤ (H.map gEdgeCost).sum +
          ((List.range d).map fun j =>
            4 * ((2 ^ j : ℕ) : ℝ) * ((fullCounts.getD j 0 : ℕ) : ℝ)).sum ∧
        (rd.1 ++ corners).Perm ((H'.filter (isHBridgeOn v)).map hBridgeCoord) ∧
        (∀ v' ≠ v, H'.filter (isHBridgeOn v') = H.filter (isHBridgeOn v')) ∧
        (∀ u', ∃ extraC : List (ℕ × ℝ),
          (∀ p ∈ extraC, ∃ m : ℕ, p.2 = ((m * (2 * 2 ^ lev2 h u') : ℕ) : ℝ)) ∧
          ((H'.filter (isVBridgeOn u')).map vBridgeCoord).Perm
            (((H.filter (isVBridgeOn u')).map vBridgeCoord) ++ extraC))) by
    exact hd (lev2 h v + 1) (le_refl _)
  intro d hd
  induction d with
  | zero =>
    exact ⟨H, heven, hvalid, fun _ hx => hx, hconn, by simp, hpts,
      fun _ _ => rfl, fun _ => ⟨[], by simp, by simp⟩⟩
  | succ d ih =>
    obtain ⟨H1, hev1, hval1, hcon1a, hcon1b, hcost1, hst1, hoth1, hcor1⟩ := ih (by omega)
    obtain ⟨H2, hev2, hval2, hcon2a, hcon2b, hcost2, hst2, hoth2, hcor2⟩ :=
      exec_hLevel (r0 := r0) (j := d) hv1 hv2 (by omega) hev1 hval1 hcon1b hcorn hst1
    have hcnt_eq : (levelPatchStep r0 (2 ^ h) (2 ^ d)
        (axisPatchRun r0 (2 ^ h) 1 pts0 d).1).2 = fullCounts.getD d 0 := by
      have htake := axisPatchRun_counts_take r0 (2 ^ h) 1 pts0 (d := d + 1) (h := h + 1)
        (by have := lev2_le h v; omega)
      have hlen_d : (axisPatchRun r0 (2 ^ h) 1 pts0 d).2.length = d :=
        axisPatchRun_counts_length ..
      have hget1 : fullCounts.getD d 0 = (fullCounts.take (d + 1)).getD d 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt (by omega)]
      rw [hget1]; dsimp only [fullCounts]; rw [htake]
      change _ = ((axisPatchRun r0 (2 ^ h) 1 pts0 d).2 ++
        [(levelPatchStep r0 (2 ^ h) (1 * 2 ^ d) (axisPatchRun r0 (2 ^ h) 1 pts0 d).1).2]).getD d 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen_d, Nat.sub_self]
      simp [one_mul]
    refine ⟨H2, hev2, hval2, fun x hx => hcon2a x (hcon1a x hx), hcon2b, ?_,
      by simpa [axisPatchRun_succ, one_mul] using hst2,
      fun v' hv' => (hoth2 v' hv').trans (hoth1 v' hv'), ?_⟩
    · rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      rw [hcnt_eq] at hcost2; linarith
    · intro u'
      obtain ⟨c1, hc1_d, hc1_p⟩ := hcor1 u'
      obtain ⟨c2, hc2_d, hc2_p⟩ := hcor2 u'
      refine ⟨c1 ++ c2, ?_, ?_⟩
      · intro p hp; rcases List.mem_append.mp hp with h1 | h2
        · exact hc1_d p h1
        · exact hc2_d p h2
      · exact hc2_p.trans (by rw [← List.append_assoc]; exact hc1_p.append_right c2)

/-- Phase 2: patches all horizontal lines `1 ≤ v < 2 * 2^h` given Phase-1 output `H₁`. -/
theorem phase2_horiz_all (h r0 : ℕ) [DecidableEq GVert]
    {H₁ : List (GVert × GVert)} {root : GVert}
    (heven : ∀ x, Even (degree H₁ x))
    (hvalid : ∀ e ∈ H₁, IsValidGridEdge (2 ^ h) e)
    (hconn : ∀ e ∈ H₁, Relation.EqvGen (fun a b => (a, b) ∈ H₁) e.1 root)
    (hPts0 : ℕ → List (ℕ × ℝ))
    (hcorInit : ∀ v, ∃ cornersV : List (ℕ × ℝ),
      (∀ p ∈ cornersV, ∃ m : ℕ, p.2 = ((m * 2 ^ lev2 h v : ℕ) : ℝ)) ∧
      ((H₁.filter (isHBridgeOn v)).map hBridgeCoord).Perm (hPts0 v ++ cornersV)) :
    let hCost (v : ℕ) : ℝ :=
      let fc := (axisPatchRun r0 (2 ^ h) 1 (hPts0 v) (h + 1)).2
      ((List.range (lev2 h v + 1)).map fun j =>
        4 * ((2 ^ j : ℕ) : ℝ) * ((fc.getD j 0 : ℕ) : ℝ)).sum
    ∃ H₂ : List (GVert × GVert),
      (∀ x, Even (degree H₂ x)) ∧
      (∀ e ∈ H₂, IsValidGridEdge (2 ^ h) e) ∧
      (∀ x, Relation.EqvGen (fun a b => (a, b) ∈ H₁) x root →
        Relation.EqvGen (fun a b => (a, b) ∈ H₂) x root) ∧
      (∀ e ∈ H₂, Relation.EqvGen (fun a b => (a, b) ∈ H₂) e.1 root) ∧
      (H₂.map gEdgeCost).sum ≤ (H₁.map gEdgeCost).sum +
        ((List.range (2 * 2 ^ h)).map fun v => if 1 ≤ v then hCost v else 0).sum ∧
      (∀ v, 1 ≤ v → v < 2 * 2 ^ h → ∃ cornersV : List (ℕ × ℝ),
        (∀ p ∈ cornersV, ∃ m : ℕ, p.2 = ((m * 2 ^ lev2 h v : ℕ) : ℝ)) ∧
        ((axisPatchRun r0 (2 ^ h) 1 (hPts0 v) (lev2 h v + 1)).1 ++ cornersV).Perm
          ((H₂.filter (isHBridgeOn v)).map hBridgeCoord)) ∧
      (∀ u, ∃ cornersH : List (ℕ × ℝ),
        (∀ p ∈ cornersH, ∃ m : ℕ, p.2 = ((m * (2 * 2 ^ lev2 h u) : ℕ) : ℝ)) ∧
        ((H₂.filter (isVBridgeOn u)).map vBridgeCoord).Perm
          (((H₁.filter (isVBridgeOn u)).map vBridgeCoord) ++ cornersH)) := by
  intro hCost
  suffices hm : ∀ m ≤ 2 * 2 ^ h,
      ∃ H₂ : List (GVert × GVert),
        (∀ x, Even (degree H₂ x)) ∧
        (∀ e ∈ H₂, IsValidGridEdge (2 ^ h) e) ∧
        (∀ x, Relation.EqvGen (fun a b => (a, b) ∈ H₁) x root →
          Relation.EqvGen (fun a b => (a, b) ∈ H₂) x root) ∧
        (∀ e ∈ H₂, Relation.EqvGen (fun a b => (a, b) ∈ H₂) e.1 root) ∧
        (H₂.map gEdgeCost).sum ≤ (H₁.map gEdgeCost).sum +
          ((List.range m).map fun v => if 1 ≤ v then hCost v else 0).sum ∧
        (∀ v, 1 ≤ v → v < m → ∃ cornersV : List (ℕ × ℝ),
          (∀ p ∈ cornersV, ∃ m : ℕ, p.2 = ((m * 2 ^ lev2 h v : ℕ) : ℝ)) ∧
          ((axisPatchRun r0 (2 ^ h) 1 (hPts0 v) (lev2 h v + 1)).1 ++ cornersV).Perm
            ((H₂.filter (isHBridgeOn v)).map hBridgeCoord)) ∧
        (∀ v, m ≤ v → H₂.filter (isHBridgeOn v) = H₁.filter (isHBridgeOn v)) ∧
        (∀ u, ∃ cornersH : List (ℕ × ℝ),
          (∀ p ∈ cornersH, ∃ m : ℕ, p.2 = ((m * (2 * 2 ^ lev2 h u) : ℕ) : ℝ)) ∧
          ((H₂.filter (isVBridgeOn u)).map vBridgeCoord).Perm
            (((H₁.filter (isVBridgeOn u)).map vBridgeCoord) ++ cornersH)) by
    obtain ⟨H₂, a, b, c, d, e, f, _, g⟩ := hm (2 * 2 ^ h) (le_refl _)
    exact ⟨H₂, a, b, c, d, e, f, g⟩
  intro m hm
  induction m with
  | zero =>
    exact ⟨H₁, heven, hvalid, fun _ hx => hx, hconn, by simp, fun _ _ h => by omega,
      fun _ _ => rfl, fun _ => ⟨[], by simp, by simp⟩⟩
  | succ m ih =>
    obtain ⟨H2, hev2, hval2, hcon2a, hcon2b, hcost2, hdone2, hunt2, hcor2⟩ := ih (by omega)
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases hm1 : 1 ≤ m
    · simp only [hm1, ↓reduceIte]
      obtain ⟨cInit, hcInit_d, hcInit_p⟩ := hcorInit m
      have hpts_m : (hPts0 m ++ cInit).Perm ((H2.filter (isHBridgeOn m)).map hBridgeCoord) := by
        rw [hunt2 m (le_refl m)]; exact hcInit_p.symm
      obtain ⟨H3, hev3, hval3, hcon3a, hcon3b, hcost3, hrun3, hoth3, hcor3⟩ :=
        exec_hLine (h := h) (r0 := r0) (v := m) hm1 (by omega) hev2 hval2 hcon2b hcInit_d hpts_m
      refine ⟨H3, hev3, hval3, fun x hx => hcon3a x (hcon2a x hx), hcon3b,
        by linarith, ?_, fun v hv => (hoth3 v (by omega)).trans (hunt2 v (by omega)), ?_⟩
      · intro v hv1 hvm
        by_cases heq : v = m
        · subst heq; exact ⟨cInit, hcInit_d, hrun3⟩
        · rw [hoth3 v heq]; exact hdone2 v hv1 (by omega)
      · intro u
        obtain ⟨c1, hc1_d, hc1_p⟩ := hcor2 u
        obtain ⟨c2, hc2_d, hc2_p⟩ := hcor3 u
        refine ⟨c1 ++ c2, ?_, ?_⟩
        · intro p hp; rcases List.mem_append.mp hp with h1 | h2
          · exact hc1_d p h1
          · exact hc2_d p h2
        · exact hc2_p.trans (by rw [← List.append_assoc]; exact hc1_p.append_right c2)
    · simp only [hm1, ↓reduceIte, add_zero]
      exact ⟨H2, hev2, hval2, hcon2a, hcon2b, hcost2, fun v hv1 hvm => by omega,
        fun v hv => hunt2 v (by omega), hcor2⟩

end Papers.arxiv_2209_05520
