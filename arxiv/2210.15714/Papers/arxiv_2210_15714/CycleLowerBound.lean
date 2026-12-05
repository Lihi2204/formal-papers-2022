module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy Gotlib, Tali Kaufman, "List Agreement
   Expansion from Coboundary Expansion", arXiv:2210.15714, https://arxiv.org/abs/2210.15714.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15714.CycleGluing
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cycle Query Lower Bound for List Agreement Testing

Formalizes the unconditional cycle query lower bound (`lem:cycle-lower-bound`,
`main.tex:1732-1757`) of Gotlib and Kaufman, *List Agreement Expansion from Coboundary Expansion*
(`arXiv:2210.15714`), via minimal chordless subcycle extraction and local indistinguishability.

## Main results

* `SimpleCycle.exists_chordless_subcycle`: every `i`-non-skipping cycle (`i ≥ 1`) contains a
  `1`-non-skipping (chordless) subcycle of length `≥ γ.len / i`.
* `SimpleCycle.chordless_cycle_locallyIndistinguishable`: every chordless cycle admits a
  non-agreeing `2`-assignment locally indistinguishable from agreeing ones on `< γ.len` queries.
* `SimpleCycle.cycle_lower_bound`: unconditional Lemma `lem:cycle-lower-bound` in both the
  face-query and single-slice query models.
-/

public section

open Finset

namespace Papers.arxiv_2210_15714

variable {V : Type*} {d : ℕ}

namespace SimpleCycle

variable [DecidableEq V] {K : PureComplex V d}

/-! ### Unconditional Lemma `lem:cycle-lower-bound` via Minimal Chordless Subcycle -/

/-- Helper: given any `i`-non-skipping simple cycle `γ` (`i ≥ 1`) with `2 * i < γ.len`, there
exists a `1`-non-skipping (chordless) simple cycle `γ'` in `K` of length `γ'.len` satisfying
`γ.len ≤ γ'.len * i`. -/
theorem exists_chordless_subcycle (γ : SimpleCycle K) {i : ℕ} (hi : 1 ≤ i)
    (hns : γ.IsNonSkipping i) (hgt : 2 * i < γ.len) :
    ∃ γ' : SimpleCycle K, γ'.IsNonSkipping 1 ∧ γ.len ≤ γ'.len * i := by
  classical
  -- A valid stepping tour along `γ` is a nonempty list `a : List (Fin γ.len)` whose cyclic
  -- forward steps `step(a_r, a_{r+1})` lie in `[1, i]`, sum to `γ.len`, and form edges of `K(1)`.
  let fwd : Fin γ.len → Fin γ.len → ℕ := fun u v => (v.val + γ.len - u.val) % γ.len
  let ValidTour (m : ℕ) : Prop :=
    ∃ (hm : 3 ≤ m) (a : Fin m → Fin γ.len),
      (∀ r : Fin m, 1 ≤ fwd (a r) (a (cycNext (by omega) r)) ∧
        fwd (a r) (a (cycNext (by omega) r)) ≤ i) ∧
      (∑ r : Fin m, fwd (a r) (a (cycNext (by omega) r)) = γ.len) ∧
      (∀ r : Fin m, ({γ.vertex (a r), γ.vertex (a (cycNext (by omega) r))} : Finset V) ∈
        K.facesOfDim 1)
  have hex : ∃ m, ValidTour m := by
    refine ⟨γ.len, γ.hlen, id, fun r => ?_, ?_, fun r => γ.edge_mem r⟩
    · have hf1 : fwd r (cycNext (by omega) r) = 1 := by
        simp only [fwd, cycNext_val]
        by_cases hlt : r.val + 1 < γ.len
        · rw [Nat.mod_eq_of_lt hlt]
          have : r.val + 1 + γ.len - r.val = γ.len + 1 := by omega
          rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt (by omega)]
        · have : r.val + 1 = γ.len := by omega
          rw [this, Nat.mod_self, zero_add]
          have : γ.len - r.val = 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
      dsimp only [id]; rw [hf1]; exact ⟨le_refl 1, hi⟩
    · have hf1 : ∀ r : Fin γ.len, fwd r (cycNext (by omega) r) = 1 := fun r => by
        simp only [fwd, cycNext_val]
        by_cases hlt : r.val + 1 < γ.len
        · rw [Nat.mod_eq_of_lt hlt]
          have : r.val + 1 + γ.len - r.val = γ.len + 1 := by omega
          rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt (by omega)]
        · have : r.val + 1 = γ.len := by omega
          rw [this, Nat.mod_self, zero_add]
          have : γ.len - r.val = 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
      simp [hf1]
  let m := Nat.find hex
  have hm_valid : ValidTour m := Nat.find_spec hex
  have hm_min : ∀ m' < m, ¬ ValidTour m' := fun m' hlt => Nat.find_min hex hlt
  obtain ⟨hm3, a, hstep, hsum, hedge⟩ := hm_valid
  -- Bound `γ.len ≤ m * i`:
  have hlen_le : γ.len ≤ m * i := by
    calc γ.len = ∑ r : Fin m, fwd (a r) (a (cycNext (by omega) r)) := hsum.symm
      _ ≤ ∑ _r : Fin m, i := Finset.sum_le_sum fun r _ => (hstep r).2
      _ = m * i := by simp
  -- Key helper: partial sum of forward steps from `u` to `v` along `a` (for `s` steps, `1 ≤ s <
  -- m`).
  let arcSum (u : Fin m) (s : ℕ) : ℕ :=
    ∑ t ∈ Finset.range s,
      fwd (a ⟨(u.val + t) % m, Nat.mod_lt _ (by omega)⟩)
          (a ⟨(u.val + t + 1) % m, Nat.mod_lt _ (by omega)⟩)
  have harc_step : ∀ u : Fin m, ∀ s : ℕ,
      (a u).val + arcSum u s ≡ (a ⟨(u.val + s) % m, Nat.mod_lt _ (by omega)⟩).val [MOD γ.len] := by
    intro u s
    induction s with
    | zero =>
      simp only [arcSum, Finset.range_zero, Finset.sum_empty, add_zero, Nat.mod_eq_of_lt u.isLt]
      rfl
    | succ s ih =>
      simp only [arcSum, Finset.sum_range_succ, ← Nat.add_assoc]
      set cur : Fin m := ⟨(u.val + s) % m, Nat.mod_lt _ (by omega)⟩
      set nxt : Fin m := ⟨(u.val + s + 1) % m, Nat.mod_lt _ (by omega)⟩
      have hnxt : nxt = cycNext (by omega) cur := by
        ext; simp only [nxt, cur, cycNext_val]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hfwd_mod : (a cur).val + fwd (a cur) (a nxt) ≡ (a nxt).val [MOD γ.len] := by
        change ((a cur).val + ((a nxt).val + γ.len - (a cur).val) % γ.len) % γ.len =
          (a nxt).val % γ.len
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : (a cur).val + ((a nxt).val + γ.len - (a cur).val) = γ.len + (a nxt).val := by omega
        rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
      exact (ih.add_right _).trans hfwd_mod
  have harc_full : ∀ u : Fin m, arcSum u m = γ.len := by
    intro u
    rw [← hsum]
    refine Finset.sum_bij (fun t _ => (⟨(u.val + t) % m, Nat.mod_lt _ (by omega)⟩ : Fin m))
      (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := mem_range.mp ht₁
      have h2 := mem_range.mp ht₂
      have hu := u.isLt
      have hv := congrArg Fin.val heq
      dsimp only at hv
      by_cases hu1 : u.val + t₁ < m <;> by_cases hu2 : u.val + t₂ < m
      · rw [Nat.mod_eq_of_lt hu1, Nat.mod_eq_of_lt hu2] at hv; omega
      · rw [Nat.mod_eq_of_lt hu1] at hv
        have : (u.val + t₂) % m = u.val + t₂ - m := by
          have h' : u.val + t₂ = m + (u.val + t₂ - m) := by omega
          conv_lhs => rw [h']
          rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        rw [this] at hv; omega
      · rw [Nat.mod_eq_of_lt hu2] at hv
        have : (u.val + t₁) % m = u.val + t₁ - m := by
          have h' : u.val + t₁ = m + (u.val + t₁ - m) := by omega
          conv_lhs => rw [h']
          rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        rw [this] at hv; omega
      · have h1' : (u.val + t₁) % m = u.val + t₁ - m := by
          have h' : u.val + t₁ = m + (u.val + t₁ - m) := by omega
          conv_lhs => rw [h']
          rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        have h2' : (u.val + t₂) % m = u.val + t₂ - m := by
          have h' : u.val + t₂ = m + (u.val + t₂ - m) := by omega
          conv_lhs => rw [h']
          rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        rw [h1', h2'] at hv; omega
    · intro r _
      refine ⟨(r.val + m - u.val) % m, mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
      ext; simp only []
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : u.val + (r.val + m - u.val) = m + r.val := by omega
      rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt r.isLt]
    · intro t _
      have hnxt : (⟨(u.val + t + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          cycNext (by omega) ⟨(u.val + t) % m, Nat.mod_lt _ (by omega)⟩ := by
        ext; simp only [cycNext_val]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hnxt]
  have harc_bounds : ∀ u : Fin m, ∀ s : ℕ, 1 ≤ s → s < m →
      s ≤ arcSum u s ∧ arcSum u s ≤ γ.len - (m - s) := by
    intro u s hs1 hsm
    have hlow : s ≤ arcSum u s := by
      calc s = ∑ _t ∈ Finset.range s, 1 := by simp
        _ ≤ arcSum u s := Finset.sum_le_sum fun t _ => by
          have hnxt : (⟨(u.val + t + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
              cycNext (by omega) ⟨(u.val + t) % m, Nat.mod_lt _ (by omega)⟩ := by
            ext; simp only [cycNext_val]
            conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [hnxt]; exact (hstep _).1
    have hsplit : arcSum u s +
        arcSum ⟨(u.val + s) % m, Nat.mod_lt _ (by omega)⟩ (m - s) = γ.len := by
      rw [← harc_full u]
      have hrange : Finset.range m =
        Finset.range s ∪ (Finset.range (m - s)).image (fun t => s + t) := by
        ext x; simp only [mem_range, mem_union, mem_image]
        constructor
        · intro hx
          by_cases hxs : x < s
          · exact Or.inl hxs
          · exact Or.inr ⟨x - s, by omega, by omega⟩
        · rintro (h | ⟨t, ht, rfl⟩) <;> omega
      have hdis : Disjoint (Finset.range s) ((Finset.range (m - s)).image (fun t => s + t)) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 => by
          obtain ⟨t, _, rfl⟩ := mem_image.mp hx2
          have := mem_range.mp hx1; omega
      simp only [arcSum]
      rw [hrange, Finset.sum_union hdis, Finset.sum_image (fun _ _ _ _ h => by omega)]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      have h1 : (⟨((u.val + s) % m + t) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          ⟨(u.val + (s + t)) % m, Nat.mod_lt _ (by omega)⟩ := by
        ext; dsimp only
        conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [Nat.add_assoc]
      have h2 : (⟨((u.val + s) % m + t + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          ⟨(u.val + (s + t) + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
        ext; dsimp only
        rw [Nat.add_assoc ((u.val + s) % m) t 1]
        conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [h1, h2]
    have hlow2 : m - s ≤ arcSum ⟨(u.val + s) % m, Nat.mod_lt _ (by omega)⟩ (m - s) := by
      calc m - s = ∑ _t ∈ Finset.range (m - s), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun t _ => by
          have hnxt : (⟨(((u.val + s) % m + t) + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
              cycNext (by omega) ⟨((u.val + s) % m + t) % m, Nat.mod_lt _ (by omega)⟩ := by
            ext; simp only [cycNext_val]
            conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [hnxt]; exact (hstep _).1
    exact ⟨hlow, by omega⟩
  -- Hence `a` is injective (since `1 ≤ arcSum u s < γ.len` for `1 ≤ s < m`!).
  have ha_inj : Function.Injective a := by
    intro u v heq
    by_contra hne
    set s := (v.val + m - u.val) % m
    have hs1 : 1 ≤ s := by
      have hne' : u.val ≠ v.val := fun h => hne (Fin.ext h)
      by_cases hcmp : u.val < v.val
      · have : s = v.val - u.val := by
          simp only [s]
          have : v.val + m - u.val = m + (v.val - u.val) := by omega
          rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        omega
      · simp only [s]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hsm : s < m := Nat.mod_lt _ (by omega)
    have hv_eq : (⟨(u.val + s) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = v := by
      ext; simp only [s]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : u.val + (v.val + m - u.val) = m + v.val := by omega
      rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt v.isLt]
    have hmod := harc_step u s
    rw [hv_eq, ← heq] at hmod
    have h0 : arcSum u s % γ.len = 0 := by
      have hau := (a u).isLt
      have h' : ((a u).val + arcSum u s) % γ.len = (a u).val :=
        Eq.trans hmod (Nat.mod_eq_of_lt hau)
      have hlt := (harc_bounds u s hs1 hsm).2
      have hpos := (harc_bounds u s hs1 hsm).1
      by_cases hsum_lt : (a u).val + arcSum u s < γ.len
      · rw [Nat.mod_eq_of_lt hsum_lt] at h'; omega
      · have : ((a u).val + arcSum u s) % γ.len = (a u).val + arcSum u s - γ.len := by
          have htmp : (a u).val + arcSum u s = γ.len + ((a u).val + arcSum u s - γ.len) := by omega
          conv_lhs => rw [htmp]
          rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        rw [this] at h'; omega
    have hbd := harc_bounds u s hs1 hsm
    rw [Nat.mod_eq_of_lt (by omega)] at h0
    omega
  -- Construct `γ' : SimpleCycle K` of length `m`!
  let γ' : SimpleCycle K :=
    { len := m
      hlen := hm3
      vertex := fun r => γ.vertex (a r)
      injective := γ.injective.comp ha_inj
      edge_mem := hedge }
  refine ⟨γ', (γ'.isNonSkipping_one_iff_chordless).mpr ?_, hlen_le⟩
  -- Prove `γ'` has NO chords (`cycDist u v = 1` for every edge `{a u, a v} ∈ K(1)`):
  intro u v hch_edge
  have hu : u.val < m := u.isLt
  have hv : v.val < m := v.isLt
  have huv_ne : u ≠ v := by
    rintro rfl
    have hc := ((K.mem_facesOfDim 1).mp hch_edge).2
    simp at hc
  by_contra hnot1
  have hdist_ge2 : 2 ≤ cycDist u v := by
    have hpos : 0 < cycDist u v := by
      rw [cycDist_eq_min]
      have hne' : u.val ≠ v.val := fun h => huv_ne (Fin.ext h)
      have h1 : 0 < (v.val + m - u.val) % m := by
        by_cases hcmp : u.val < v.val
        · have : (v.val + m - u.val) % m = v.val - u.val := by
            have h' : v.val + m - u.val = m + (v.val - u.val) := by omega
            rw [h', Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have h2 : 0 < (u.val + m - v.val) % m := by
        by_cases hcmp : v.val < u.val
        · have : (u.val + m - v.val) % m = u.val - v.val := by
            have h' : u.val + m - v.val = m + (u.val - v.val) := by omega
            rw [h', Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact lt_min h1 h2
    omega
  -- Since `γ` is `i`-non-skipping, `cycDist (a u) (a v) ≤ i`.
  have hγ_dist : cycDist (a u) (a v) ≤ i := γ.cycDist_le_of_isNonSkipping hns hch_edge
  -- Compute the two arc lengths `L₁ = arcSum u s` and `L₂ = γ.len - L₁` where `s = (v - u) % m`.
  set s := (v.val + m - u.val) % m
  have hs_ge2 : 2 ≤ s ∧ 2 ≤ m - s := by
    have h1 : cycDist u v ≤ s := min_le_left _ _
    have h2 : cycDist u v ≤ (u.val + m - v.val) % m := min_le_right _ _
    have hsum_m : s + (u.val + m - v.val) % m = m := by
      have hne' : u.val ≠ v.val := fun h => huv_ne (Fin.ext h)
      by_cases hcmp : u.val < v.val
      · have hs1 : s = v.val - u.val := by
          simp only [s]; have h' : v.val + m - u.val = m + (v.val - u.val) := by omega
          rw [h', Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        have hs2 : (u.val + m - v.val) % m = u.val + m - v.val := Nat.mod_eq_of_lt (by omega)
        rw [hs1, hs2]; omega
      · have hs1 : s = v.val + m - u.val := Nat.mod_eq_of_lt (by omega)
        have hs2 : (u.val + m - v.val) % m = u.val - v.val := by
          have h' : u.val + m - v.val = m + (u.val - v.val) := by omega
          rw [h', Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hs1, hs2]; omega
    omega
  have hv_eq : (⟨(u.val + s) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = v := by
    ext; simp only [s]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : u.val + (v.val + m - u.val) = m + v.val := by omega
    rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt v.isLt]
  have hL1_eq : fwd (a u) (a v) = arcSum u s := by
    have hmod := harc_step u s
    rw [hv_eq] at hmod
    have hbd := harc_bounds u s (by omega) (by omega)
    have hlt1 : arcSum u s < γ.len := by omega
    have hau := (a u).isLt
    simp only [fwd]
    have hcong : ((a v).val + γ.len - (a u).val) % γ.len = arcSum u s % γ.len := by
      have h1 : ((a u).val + arcSum u s) % γ.len = (a v).val :=
        Eq.trans hmod (Nat.mod_eq_of_lt (a v).isLt)
      by_cases hlt : (a u).val + arcSum u s < γ.len
      · rw [Nat.mod_eq_of_lt hlt] at h1
        have htmp : (a v).val + γ.len - (a u).val = γ.len + arcSum u s := by omega
        rw [htmp, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
      · have h2 : ((a u).val + arcSum u s) % γ.len = (a u).val + arcSum u s - γ.len := by
          have htmp : (a u).val + arcSum u s = γ.len + ((a u).val + arcSum u s - γ.len) := by omega
          conv_lhs => rw [htmp]
          rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        rw [h2] at h1
        have htmp : (a v).val + γ.len - (a u).val = arcSum u s := by omega
        rw [htmp]
    rw [hcong, Nat.mod_eq_of_lt hlt1]
  have hL2_eq : fwd (a v) (a u) = γ.len - arcSum u s := by
    have hbd := harc_bounds u s (by omega) (by omega)
    have hsum_uv : fwd (a u) (a v) + fwd (a v) (a u) = γ.len := by
      have hne_a : a u ≠ a v := fun h => huv_ne (ha_inj h)
      have hne' : (a u).val ≠ (a v).val := fun h => hne_a (Fin.ext h)
      simp only [fwd]
      by_cases hcmp : (a u).val < (a v).val
      · have h1 : ((a v).val + γ.len - (a u).val) % γ.len = (a v).val - (a u).val := by
          have h' : (a v).val + γ.len - (a u).val = γ.len + ((a v).val - (a u).val) := by omega
          rw [h', Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
      · have h2 : ((a u).val + γ.len - (a v).val) % γ.len = (a u).val - (a v).val := by
          have h' : (a u).val + γ.len - (a v).val = γ.len + ((a u).val - (a v).val) := by omega
          rw [h', Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        rw [h2, Nat.mod_eq_of_lt (by omega)]; omega
    omega
  -- Shortcut the shorter arc (either `u → v` of length `L₁ ≤ i` or `v → u` of length `L₂ ≤ i`)!
  have hshortcut : ∀ (x y : Fin m) (sx : ℕ), 2 ≤ sx → sx + 2 ≤ m →
      y = ⟨(x.val + sx) % m, Nat.mod_lt _ (by omega)⟩ →
      fwd (a x) (a y) = arcSum x sx →
      fwd (a x) (a y) ≤ i →
      ({γ.vertex (a x), γ.vertex (a y)} : Finset V) ∈ K.facesOfDim 1 → False := by
    intro x y sx hsx2 hsxm hy_eq hfwd_eq hfwd_le hxy_edge
    -- New tour of length `m' = m - sx + 1 < m`: `x, y, y+1, ..., x-1`!
    let m' := m - sx + 1
    have hm'_lt : m' < m := by omega
    have hm'_ge3 : 3 ≤ m' := by
      -- Since `m' * i ≥ γ.len > 2 * i`!
      by_contra hlt3
      have hle2 : m' ≤ 2 := by omega
      have hbd_rem : arcSum y (m - sx) ≤ (m - sx) * i := by
        calc arcSum y (m - sx)
            ≤ ∑ _t ∈ Finset.range (m - sx), i := Finset.sum_le_sum fun t _ => by
              have hnxt : (⟨(y.val + t + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
                  cycNext (by omega) ⟨(y.val + t) % m, Nat.mod_lt _ (by omega)⟩ := by
                ext; simp only [cycNext_val]
                conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              rw [hnxt]; exact (hstep _).2
          _ = (m - sx) * i := by simp
      have htot : arcSum x sx + arcSum y (m - sx) = γ.len := by
        rw [← harc_full x]
        have hrange : Finset.range m =
            Finset.range sx ∪ (Finset.range (m - sx)).image (fun t => sx + t) := by
          ext z; simp only [mem_range, mem_union, mem_image]
          constructor
          · intro hz
            by_cases hzs : z < sx
            · exact Or.inl hzs
            · exact Or.inr ⟨z - sx, by omega, by omega⟩
          · rintro (h | ⟨t, ht, rfl⟩) <;> omega
        have hdis : Disjoint (Finset.range sx) ((Finset.range (m - sx)).image (fun t => sx + t)) :=
          Finset.disjoint_left.mpr fun z hz1 hz2 => by
            obtain ⟨t, _, rfl⟩ := mem_image.mp hz2; have := mem_range.mp hz1; omega
        simp only [arcSum]
        rw [hrange, Finset.sum_union hdis, Finset.sum_image (fun _ _ _ _ h => by omega)]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        have h1 : (⟨(y.val + t) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
            ⟨(x.val + (sx + t)) % m, Nat.mod_lt _ (by omega)⟩ := by
          ext; rw [hy_eq]; dsimp only
          conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [Nat.add_assoc]
        have h2 : (⟨(y.val + t + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
            ⟨(x.val + (sx + t) + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
          ext; rw [hy_eq]; dsimp only
          rw [Nat.add_assoc ((x.val + sx) % m) t 1]
          conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        rw [h1, h2]
      have : γ.len ≤ (1 + (m - sx)) * i := by
        calc γ.len = arcSum x sx + arcSum y (m - sx) := htot.symm
          _ ≤ i + (m - sx) * i := by omega
          _ = (1 + (m - sx)) * i := by ring
      have : 1 + (m - sx) = m' := by omega
      nlinarith
    apply hm_min m' hm'_lt
    let a' : Fin m' → Fin γ.len := fun r =>
      if r.val = 0 then a x
      else a ⟨(y.val + (r.val - 1)) % m, Nat.mod_lt _ (by omega)⟩
    have ha'_step : ∀ r : Fin m',
        (r.val = 0 → a' r = a x ∧ a' (cycNext (by omega) r) = a y) ∧
        (r.val ≠ 0 →
          let idx : Fin m := ⟨(y.val + (r.val - 1)) % m, Nat.mod_lt _ (by omega)⟩
          a' r = a idx ∧ a' (cycNext (by omega) r) = a (cycNext (by omega) idx)) := by
      intro r
      constructor
      · intro hr0
        have hrn : (cycNext (by omega) r).val = 1 := by
          simp only [cycNext_val, hr0, zero_add, Nat.mod_eq_of_lt (by omega : 1 < m')]
        simp only [a', hr0, ↓reduceIte, hrn, show (1 : ℕ) ≠ 0 by omega, Nat.sub_self, add_zero,
          Nat.mod_eq_of_lt y.isLt, and_self]
      · intro hr0
        dsimp only
        refine ⟨by dsimp only [a']; exact ite_eq_right hr0, ?_⟩
        by_cases hlast : r.val + 1 = m'
        · have hrn : (cycNext (by omega) r).val = 0 := by
            simp only [cycNext_val, hlast, Nat.mod_self]
          simp only [a', hrn, ↓reduceIte]
          congr 1; ext; simp only [cycNext_val]
          rw [hy_eq]; simp only []
          have htmp : (((x.val + sx) % m + (r.val - 1)) % m + 1) % m =
              ((x.val + sx) % m + r.val) % m := by
            conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; omega
          rw [htmp]; conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hsum_m : x.val + sx + r.val = m + x.val := by omega
          rw [hsum_m, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt x.isLt]
        · have hrn : (cycNext (by omega) r).val = r.val + 1 := by
            simp only [cycNext_val, Nat.mod_eq_of_lt (by omega : r.val + 1 < m')]
          simp only [a', hrn, show r.val + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
          congr 1; ext; simp only [cycNext_val]
          conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
    refine ⟨hm'_ge3, a', fun r => ?_, ?_, fun r => ?_⟩
    · by_cases hr0 : r.val = 0
      · obtain ⟨h1, h2⟩ := (ha'_step r).1 hr0
        rw [h1, h2]
        have hpos : 1 ≤ arcSum x sx := by
          have := (harc_bounds x sx (by omega) (by omega)).1; omega
        omega
      · obtain ⟨h1, h2⟩ := (ha'_step r).2 hr0
        rw [h1, h2]; exact hstep _
    · -- Sum of forward steps equals `arcSum x sx + arcSum y (m - sx) = γ.len`.
      have htot : arcSum x sx + arcSum y (m - sx) = γ.len := by
        rw [← harc_full x]
        have hrange : Finset.range m =
            Finset.range sx ∪ (Finset.range (m - sx)).image (fun t => sx + t) := by
          ext z; simp only [mem_range, mem_union, mem_image]
          constructor
          · intro hz
            by_cases hzs : z < sx
            · exact Or.inl hzs
            · exact Or.inr ⟨z - sx, by omega, by omega⟩
          · rintro (h | ⟨t, ht, rfl⟩) <;> omega
        have hdis : Disjoint (Finset.range sx) ((Finset.range (m - sx)).image (fun t => sx + t)) :=
          Finset.disjoint_left.mpr fun z hz1 hz2 => by
            obtain ⟨t, _, rfl⟩ := mem_image.mp hz2; have := mem_range.mp hz1; omega
        simp only [arcSum]
        rw [hrange, Finset.sum_union hdis, Finset.sum_image (fun _ _ _ _ h => by omega)]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        have h1 : (⟨(y.val + t) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
            ⟨(x.val + (sx + t)) % m, Nat.mod_lt _ (by omega)⟩ := by
          ext; rw [hy_eq]; dsimp only
          conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [Nat.add_assoc]
        have h2 : (⟨(y.val + t + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
            ⟨(x.val + (sx + t) + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
          ext; rw [hy_eq]; dsimp only
          rw [Nat.add_assoc ((x.val + sx) % m) t 1]
          conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        rw [h1, h2]
      rw [← htot, ← hfwd_eq]
      let r0 : Fin m' := ⟨0, by omega⟩
      rw [← Finset.add_sum_erase _ _ (mem_univ r0)]
      obtain ⟨h01, h02⟩ := (ha'_step r0).1 rfl
      rw [h01, h02]
      congr 1
      refine Finset.sum_bij (fun r _ => r.val - 1) ?_ ?_ ?_ ?_
      · intro r hr
        have hr0 : r.val ≠ 0 := fun h => (mem_erase.mp hr).1 (Fin.ext h)
        exact mem_range.mpr (by omega)
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 : r₁.val ≠ 0 := fun h => (mem_erase.mp hr₁).1 (Fin.ext h)
        have h2 : r₂.val ≠ 0 := fun h => (mem_erase.mp hr₂).1 (Fin.ext h)
        exact Fin.ext (by omega)
      · intro t ht
        have htm := mem_range.mp ht
        refine ⟨⟨t + 1, by omega⟩, mem_erase.mpr ⟨fun h => by
          have := congrArg Fin.val h; simp [r0] at this, mem_univ _⟩, by simp⟩
      · intro r hr
        have hr0 : r.val ≠ 0 := fun h => (mem_erase.mp hr).1 (Fin.ext h)
        obtain ⟨h1, h2⟩ := (ha'_step r).2 hr0
        rw [h1, h2]
        have hnxt : cycNext (by omega) (⟨(y.val +
          (r.val - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
            ⟨(y.val + (r.val - 1) + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
          ext; simp only [cycNext_val]
          conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hnxt]
    · by_cases hr0 : r.val = 0
      · obtain ⟨h1, h2⟩ := (ha'_step r).1 hr0
        rwa [h1, h2]
      · obtain ⟨h1, h2⟩ := (ha'_step r).2 hr0
        rw [h1, h2]; exact hedge _
  -- Apply `hshortcut` to whichever of `fwd (a u) (a v)` or `fwd (a v) (a u)` is `≤ i`!
  have hmin_cases : fwd (a u) (a v) ≤ i ∨ fwd (a v) (a u) ≤ i := by
    rw [cycDist_eq_min] at hγ_dist
    rcases le_total (fwd (a u) (a v)) (fwd (a v) (a u)) with hle | hle
    · left; simpa [fwd, min_eq_left hle] using hγ_dist
    · right; simpa [fwd, min_eq_right hle] using hγ_dist
  rcases hmin_cases with hle1 | hle2
  · exact hshortcut u v s hs_ge2.1 (by omega) hv_eq.symm hL1_eq hle1 hch_edge
  · have hu_eq : u = ⟨(v.val + (m - s)) % m, Nat.mod_lt _ (by omega)⟩ := by
      ext; rw [← hv_eq]; simp only []
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : u.val + s + (m - s) = m + u.val := by omega
      rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt u.isLt]
    have hL2_arc : fwd (a v) (a u) = arcSum v (m - s) := by
      rw [hL2_eq]
      have htot : arcSum u s + arcSum v (m - s) = γ.len := by
        rw [← harc_full u]
        have hrange : Finset.range m =
            Finset.range s ∪ (Finset.range (m - s)).image (fun t => s + t) := by
          ext z; simp only [mem_range, mem_union, mem_image]
          constructor
          · intro hz
            by_cases hzs : z < s
            · exact Or.inl hzs
            · exact Or.inr ⟨z - s, by omega, by omega⟩
          · rintro (h | ⟨t, ht, rfl⟩) <;> omega
        have hdis : Disjoint (Finset.range s) ((Finset.range (m - s)).image (fun t => s + t)) :=
          Finset.disjoint_left.mpr fun z hz1 hz2 => by
            obtain ⟨t, _, rfl⟩ := mem_image.mp hz2; have := mem_range.mp hz1; omega
        simp only [arcSum]
        rw [hrange, Finset.sum_union hdis, Finset.sum_image (fun _ _ _ _ h => by omega)]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        have h1 : (⟨(v.val + t) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
            ⟨(u.val + (s + t)) % m, Nat.mod_lt _ (by omega)⟩ := by
          ext; rw [← hv_eq]; dsimp only
          conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [Nat.add_assoc]
        have h2 : (⟨(v.val + t + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
            ⟨(u.val + (s + t) + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
          ext; rw [← hv_eq]; dsimp only
          rw [Nat.add_assoc ((u.val + s) % m) t 1]
          conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        rw [h1, h2]
      omega
    exact hshortcut v u (m - s) hs_ge2.2 (by omega) hu_eq hL2_arc hle2
      (by rwa [pair_comm])

/-- Helper: on a chordless (`1`-non-skipping) cycle `γ`, `γ.coloringCandidateEven` (when `Odd len`)
or `γ.coloringCandidateOdd 0` (when `Even len`) is non-agreeing yet `(γ.len - 1)`-locally
indistinguishable from agreeing `2`-assignments in the face-query model. -/
theorem chordless_cycle_locallyIndistinguishable (γ : SimpleCycle K) (hch : γ.IsNonSkipping 1) :
    ∃ F_bad : ListAssignment V 2,
      ¬ IsAgreeingListAssignment K 1 2 F_bad ∧
      ∀ S : Finset (Finset V), S.card < γ.len →
        ∃ G : ListAssignment V 2, IsAgreeingListAssignment K 1 2 G ∧
          ∀ e ∈ S, faceOracle G e = faceOracle F_bad e := by
  classical
  have hlen := γ.hlen
  have hch_d := (γ.isNonSkipping_one_iff_chordless).mp hch
  have hpair_eq_iff : ∀ a b : Fin γ.len,
      ({γ.vertex a, γ.vertex b} : Finset V) ∈ K.facesOfDim 1 →
      ∃ r : Fin γ.len, ({γ.vertex a, γ.vertex b} : Finset V) = γ.edge r := by
    intro a b hedge
    have hd1 := hch_d a b hedge
    rw [cycDist_eq_min] at hd1
    have h1 : (b.val + γ.len - a.val) % γ.len = 1 ∨ (a.val + γ.len - b.val) % γ.len = 1 := by
      rcases le_total ((b.val + γ.len - a.val) % γ.len) ((a.val + γ.len - b.val) % γ.len) with
        hle | hle
      · left; rwa [min_eq_left hle] at hd1
      · right; rwa [min_eq_right hle] at hd1
    rcases h1 with h | h
    · refine ⟨a, ?_⟩
      have hb : b = cycNext (by omega) a := by
        ext; simp only [cycNext_val]
        have : (a.val + (b.val + γ.len - a.val) % γ.len) % γ.len = b.val := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have htmp : a.val + (b.val + γ.len - a.val) = γ.len + b.val := by omega
          rw [htmp, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt b.isLt]
        rw [h] at this; exact this.symm
      rw [hb]; rfl
    · refine ⟨b, ?_⟩
      have ha : a = cycNext (by omega) b := by
        ext; simp only [cycNext_val]
        have : (b.val + (a.val + γ.len - b.val) % γ.len) % γ.len = a.val := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have htmp : b.val + (a.val + γ.len - b.val) = γ.len + a.val := by omega
          rw [htmp, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt a.isLt]
        rw [h] at this; exact this.symm
      rw [ha, pair_comm]; rfl
  have hedge_inj : Function.Injective γ.edge := by
    intro r₁ r₂ heq
    by_contra hne
    have h1 : γ.vertex r₁ ∈ γ.edge r₂ := heq ▸ mem_insert_self _ _
    have h2 : γ.vertex (cycNext (by omega) r₁) ∈ γ.edge r₂ :=
      heq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_edge_iff] at h1 h2
    rcases h1 with h1 | h1
    · exact hne (γ.injective h1)
    · have hr1 : r₁ = cycNext (by omega) r₂ := γ.injective h1
      rcases h2 with h2 | h2
      · have hr2 : cycNext (by omega) r₁ = r₂ := γ.injective h2
        rw [hr1] at hr2
        have hv := congrArg Fin.val hr2
        simp only [cycNext_val] at hv
        have hmod : (r₂.val + 2) % γ.len = r₂.val := by
          have htmp : ((r₂.val + 1) % γ.len + 1) % γ.len = (r₂.val + 2) % γ.len := by
            conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rwa [htmp] at hv
        by_cases hlt : r₂.val + 2 < γ.len
        · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
        · have h2' : (r₂.val + 2) % γ.len = r₂.val + 2 - γ.len := by
            have : r₂.val + 2 = γ.len + (r₂.val + 2 - γ.len) := by omega
            conv_lhs => rw [this]
            rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          rw [h2'] at hmod; omega
      · exact cycNext_ne_self (by omega : 2 ≤ γ.len) r₁ ((γ.injective h2).trans hr1.symm)
  -- Helper: two `pairColors` with `sameColor₁` and `sameColor₂` agreeing on every cycle edge
  -- `γ.edge r` (`r ≠ t`) agree on every face `e ∈ S` (zeroing out non-edges outside `K(1)`).
  let mask : ListAssignment V 2 → ListAssignment V 2 := fun F e i v =>
    if e ∈ K.facesOfDim 1 then F e i v else 0
  have hmask_agr : ∀ F : ListAssignment V 2,
      IsAgreeingListAssignment K 1 2 (mask F) ↔ IsAgreeingListAssignment K 1 2 F := by
    intro F
    rw [isAgreeingListAssignment_iff, isAgreeingListAssignment_iff]
    constructor <;> rintro ⟨g, π, h⟩ <;> refine ⟨g, π, fun σ hσ i v hv => ?_⟩
    · simpa [mask, hσ] using h σ hσ i v hv
    · simpa [mask, hσ] using h σ hσ i v hv
  have hpick_missing : ∀ S : Finset (Finset V), S.card < γ.len →
      ∃ t : Fin γ.len, γ.edge t ∉ S := by
    intro S hS
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin γ.len)).image γ.edge ⊆ S :=
      Finset.image_subset_iff.mpr fun t _ => hall t
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hedge_inj, card_univ, Fintype.card_fin] at hle
    omega
  have hmask_eq_of_ne : ∀ (sc₁ sc₂ : Fin γ.len → Fin γ.len → Prop) (t : Fin γ.len),
      (∀ a b, sc₁ a b ↔ sc₁ b a) → (∀ a b, sc₂ a b ↔ sc₂ b a) →
      (∀ r : Fin γ.len, r ≠ t → (sc₁ r (cycNext (by omega) r) ↔ sc₂ r (cycNext (by omega) r))) →
      ∀ e : Finset V, e ≠ γ.edge t →
        faceOracle (mask (γ.pairColors sc₁)) e = faceOracle (mask (γ.pairColors sc₂)) e := by
    intro sc₁ sc₂ t hsym1 hsym2 hagree e het
    funext i v
    simp only [faceOracle_apply, mask]
    split_ifs with hv he1
    · refine γ.pairColors_congr (fun a b heq => ?_) i v
      have hedge_ab : ({γ.vertex a, γ.vertex b} : Finset V) ∈ K.facesOfDim 1 := heq ▸ he1
      obtain ⟨r, hr⟩ := hpair_eq_iff a b hedge_ab
      have hrt : r ≠ t := fun heqr => het (heq.trans (hr.trans (congrArg γ.edge heqr)))
      have ha_m : γ.vertex a ∈ γ.edge r := hr ▸ mem_insert_self _ _
      have hb_m : γ.vertex b ∈ γ.edge r := hr ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_edge_iff] at ha_m hb_m
      have hab : a ≠ b := by
        intro h; subst h
        have h2 : e.card = 2 := ((K.mem_facesOfDim 1).mp he1).2
        rw [heq, Finset.pair_eq_singleton, card_singleton] at h2; omega
      rcases ha_m with ha1 | ha2 <;> rcases hb_m with hb1 | hb2
      · exact absurd ((γ.injective ha1).trans (γ.injective hb1).symm) hab
      · rw [γ.injective ha1, γ.injective hb2]; exact hagree r hrt
      · rw [γ.injective ha2, γ.injective hb1, hsym1, hsym2]; exact hagree r hrt
      · exact absurd ((γ.injective ha2).trans (γ.injective hb2).symm) hab
    · rfl
    · rfl
  rcases Nat.even_or_odd γ.len with heven | hodd
  · -- Even `γ.len`: `mask (coloringCandidateOdd 0)` is non-agreeing!
    let k0 : Fin γ.len := ⟨0, by omega⟩
    refine ⟨mask (γ.coloringCandidateOdd k0), ?_, fun S hS => ?_⟩
    · rw [hmask_agr, γ.coloringCandidateOdd_isAgreeing_iff k0]
      exact Nat.not_odd_iff_even.mpr heven
    · obtain ⟨t, ht⟩ := hpick_missing S hS
      by_cases htk : t = k0
      · subst htk
        refine ⟨mask γ.coloringCandidateEven, (hmask_agr _).mpr
          ((γ.coloringCandidateEven_isAgreeing_iff).mpr heven), fun e he => ?_⟩
        refine hmask_eq_of_ne _ _ k0 (fun a b => by rw [cycDist_comm]) (fun a b => by
          rw [pair_comm a b, cycDistCut_comm]) (fun r hrk => ?_) e (fun h => ht (h ▸ he))
        have hd1 := cycDist_next γ.hlen r
        have hnot1 : ¬ Even (cycDist r (cycNext (by omega) r)) := by rw [hd1]; decide
        have hdcut : cycDistCut (by omega) k0 r (cycNext (by omega) r) = 1 := by
          rw [cycDistCut_eq_natAbs, cycPos_next_of_ne (by omega) hrk]; omega
        have hpair_ne : ({r, cycNext (by omega) r} : Finset (Fin γ.len)) ≠
            {k0, cycNext (by omega) k0} := fun h => hrk (hedge_inj (by
              change ({γ.vertex r, γ.vertex (cycNext (by omega) r)} : Finset V) =
                {γ.vertex k0, γ.vertex (cycNext (by omega) k0)}
              simpa [Finset.image_insert, Finset.image_singleton] using
                congrArg (Finset.image γ.vertex) h))
        simp only [hnot1, hpair_ne, hdcut, false_or, false_iff]
        decide
      · refine ⟨mask (γ.glueEdgeOdd t k0), (hmask_agr _).mpr ?_, fun e he => ?_⟩
        · have hiff := γ.glueEdgeOdd_isAgreeing_iff_of_chordless hch htk
          have hnot_odd : ¬ IsAgreeingListAssignment K 1 2 (γ.coloringCandidateOdd k0) := by
            rw [γ.coloringCandidateOdd_isAgreeing_iff k0]; exact Nat.not_odd_iff_even.mpr heven
          by_contra hnot_glue
          exact hnot_odd (hiff.mpr hnot_glue)
        · refine hmask_eq_of_ne _ _ t ?_ (fun a b => by rw [pair_comm a b, cycDistCut_comm])
            (fun r hrt => ?_) e (fun h => ht (h ▸ he))
          · intro a b
            have hsk : γ.SkipsEdge a b t ↔ γ.SkipsEdge b a t := by
              rw [skipsEdge_iff, skipsEdge_iff]
              rw [cycDist_comm a b, cycDist_comm a t, cycDist_comm (cycNext _ t) b,
                cycDist_comm a (cycNext _ t), cycDist_comm t b]
              have hmin :
                  min (cycDist t a + 1 +
                        cycDist b (cycNext (Nat.lt_of_lt_of_le (by decide) γ.hlen) t))
                      (cycDist (cycNext (Nat.lt_of_lt_of_le (by decide) γ.hlen) t) a + 1 +
                        cycDist b t) =
                  min (cycDist b t + 1 +
                        cycDist (cycNext (Nat.lt_of_lt_of_le (by decide) γ.hlen) t) a)
                      (cycDist b (cycNext (Nat.lt_of_lt_of_le (by decide) γ.hlen) t) + 1 +
                        cycDist t a) := by
                omega
              rw [hmin]
            have hpc : ({a, b} : Finset (Fin γ.len)) = {b, a} := pair_comm a b
            have hdc : cycDistCut (by omega) k0 a b = cycDistCut (by omega) k0 b a :=
              cycDistCut_comm _ _ a b
            by_cases h1 : ({a, b} : Finset (Fin γ.len)) = {t, cycNext (by omega) t}
            · have h1' : ({b, a} : Finset (Fin γ.len)) = {t, cycNext (by omega) t} := hpc ▸ h1
              dsimp only
              rw [ite_eq_left h1, ite_eq_left h1']
            · have h1' : ({b, a} : Finset (Fin γ.len)) ≠ {t, cycNext (by omega) t} := hpc ▸ h1
              dsimp only
              rw [ite_eq_right h1, ite_eq_right h1']
              by_cases h2 : γ.SkipsEdge a b t
              · have h2' : γ.SkipsEdge b a t := hsk.mp h2
                rw [ite_eq_left h2, ite_eq_left h2', hpc, hdc]
              · have h2' : ¬ γ.SkipsEdge b a t := mt hsk.mpr h2
                rw [ite_eq_right h2, ite_eq_right h2', hpc, hdc]
          · have hpair_ne : ({r, cycNext (by omega) r} : Finset (Fin γ.len)) ≠
                {t, cycNext (by omega) t} := fun h => hrt (hedge_inj (by
                  change ({γ.vertex r, γ.vertex (cycNext (by omega) r)} : Finset V) =
                    {γ.vertex t, γ.vertex (cycNext (by omega) t)}
                  simpa [Finset.image_insert, Finset.image_singleton] using
                    congrArg (Finset.image γ.vertex) h))
            have hnot_skip : ¬ γ.SkipsEdge r (cycNext (by omega) r) t := by
              intro hsk
              rw [skipsEdge_iff] at hsk
              rw [cycDist_next γ.hlen r] at hsk
              have hzero : ∀ x y : Fin γ.len, cycDist x y = 0 → x = y := by
                intro x y h0
                by_contra hne
                have hne' : x.val ≠ y.val := fun h => hne (Fin.ext h)
                rw [cycDist_eq_min] at h0
                have h1 : 0 < (y.val + γ.len - x.val) % γ.len := by
                  by_cases hcmp : x.val < y.val
                  · have : (y.val + γ.len - x.val) % γ.len = y.val - x.val := by
                      have h' : y.val + γ.len - x.val = γ.len + (y.val - x.val) := by omega
                      rw [h', Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
                        Nat.mod_eq_of_lt (by omega)]
                    omega
                  · rw [Nat.mod_eq_of_lt (by omega)]; omega
                have h2 : 0 < (x.val + γ.len - y.val) % γ.len := by
                  by_cases hcmp : y.val < x.val
                  · have : (x.val + γ.len - y.val) % γ.len = x.val - y.val := by
                      have h' : x.val + γ.len - y.val = γ.len + (x.val - y.val) := by omega
                      rw [h', Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
                        Nat.mod_eq_of_lt (by omega)]
                    omega
                  · rw [Nat.mod_eq_of_lt (by omega)]; omega
                have := lt_min h1 h2; omega
              have hc : (cycDist r t = 0 ∧
                cycDist (cycNext (by omega) t) (cycNext (by omega) r) = 0) ∨
                  (cycDist r (cycNext (by omega) t) = 0 ∧
                    cycDist t (cycNext (by omega) r) = 0) := by
                omega
              rcases hc with ⟨h1, _⟩ | ⟨h1, h2⟩
              · exact hrt (hzero r t h1)
              · have hr_eq := hzero _ _ h1
                have ht_eq := hzero _ _ h2
                exact hpair_ne (by rw [← ht_eq, hr_eq, pair_comm])
            simp [hpair_ne, hnot_skip]
  · -- Odd `γ.len`: `mask coloringCandidateEven` is non-agreeing!
    refine ⟨mask γ.coloringCandidateEven, ?_, fun S hS => ?_⟩
    · rw [hmask_agr, γ.coloringCandidateEven_isAgreeing_iff]
      exact Nat.not_even_iff_odd.mpr hodd
    · obtain ⟨t, ht⟩ := hpick_missing S hS
      refine ⟨mask (γ.coloringCandidateOdd t), (hmask_agr _).mpr
        ((γ.coloringCandidateOdd_isAgreeing_iff t).mpr hodd), fun e he => ?_⟩
      refine hmask_eq_of_ne _ _ t (fun a b => by rw [pair_comm a b, cycDistCut_comm])
        (fun a b => by rw [cycDist_comm]) (fun r hrt => ?_) e (fun h => ht (h ▸ he))
      have hd1 := cycDist_next γ.hlen r
      have hnot1 : ¬ Even (cycDist r (cycNext (by omega) r)) := by rw [hd1]; decide
      have hdcut : cycDistCut (by omega) t r (cycNext (by omega) r) = 1 := by
        rw [cycDistCut_eq_natAbs, cycPos_next_of_ne (by omega) hrt]; omega
      have hpair_ne : ({r, cycNext (by omega) r} : Finset (Fin γ.len)) ≠
          {t, cycNext (by omega) t} := fun h => hrt (hedge_inj (by
            change ({γ.vertex r, γ.vertex (cycNext (by omega) r)} : Finset V) =
              {γ.vertex t, γ.vertex (cycNext (by omega) t)}
            simpa [Finset.image_insert, Finset.image_singleton] using
              congrArg (Finset.image γ.vertex) h))
      simp only [hnot1, hpair_ne, hdcut, false_or, iff_false]
      decide

/-- **Lemma `lem:cycle-lower-bound`** (Section 6, `main.tex:1732-1752`, unconditional for all
`i ≥ 1` and all `i`-non-skipping simple cycles `γ`):
for every `p : ℕ` with `(p : ℝ) < (γ.len : ℝ) / (i : ℝ)`, there exists a non-agreeing
`2`-assignment `F_bad` on `K(1)` that NO `p`-query adaptive randomized tester (in either the
face-query model or the single-slice query model) can reject with positive probability while
accepting all agreeing `2`-assignments with probability `1`. -/
theorem cycle_lower_bound {R : Type*} [Fintype R] [Nonempty R]
    (γ : SimpleCycle K) {i p : ℕ} (hi : 1 ≤ i) (hns : γ.IsNonSkipping i)
    (hp : (p : ℝ) < (γ.len : ℝ) / (i : ℝ)) :
    ∃ F_bad : ListAssignment V 2,
      ¬ IsAgreeingListAssignment K 1 2 F_bad ∧
      (¬ ∃ T : RandomizedQueryTester (Finset V) (Fin 2 → V → ZMod 2) R p,
        (∀ G : ListAssignment V 2, IsAgreeingListAssignment K 1 2 G →
          T.acceptProb (faceOracle G) = 1) ∧
        T.acceptProb (faceOracle F_bad) < 1) ∧
      (¬ ∃ T : RandomizedQueryTester (Finset V × Fin 2) (V → ZMod 2) R p,
        (∀ G : ListAssignment V 2, IsAgreeingListAssignment K 1 2 G →
          T.acceptProb (sliceOracle G) = 1) ∧
        T.acceptProb (sliceOracle F_bad) < 1) := by
  classical
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi_lt : p * i < γ.len := by
    have h1 : (p : ℝ) * (i : ℝ) < (γ.len : ℝ) := (lt_div_iff₀ hi_pos).mp hp
    exact_mod_cast h1
  -- Reduce both tester statements to producing `F_bad` with `p`-local indistinguishability!
  suffices hloc : ∃ F_bad : ListAssignment V 2,
      ¬ IsAgreeingListAssignment K 1 2 F_bad ∧
      ∀ S : Finset (Finset V), S.card ≤ p →
        ∃ G : ListAssignment V 2, IsAgreeingListAssignment K 1 2 G ∧
          ∀ e ∈ S, faceOracle G e = faceOracle F_bad e by
    obtain ⟨F_bad, hnot_agr, hind⟩ := hloc
    refine ⟨F_bad, hnot_agr, ?_, ?_⟩
    · have hf := (tests_fail (R := R) (p := p)
        (P := fun o => ∃ G : ListAssignment V 2, IsAgreeingListAssignment K 1 2 G ∧
          o = faceOracle G) (f := faceOracle F_bad)
        (fun S hS => by
          obtain ⟨G, hG, hEq⟩ := hind S hS
          exact ⟨faceOracle G, ⟨G, hG, rfl⟩, hEq⟩)).2
      rintro ⟨T, hcomp, hlt⟩
      exact hf ⟨T, by rintro _ ⟨G, hG, rfl⟩; exact hcomp G hG, hlt⟩
    · rintro ⟨T, hcomp, hlt⟩
      let T' : RandomizedQueryTester (Finset V) (Fin 2 → V → ZMod 2) R p :=
        { tree := fun r => (T.tree r).compileSliceToFace
          queryBound := fun r => AdaptiveQueryTree.queryBound_compileSliceToFace (T.queryBound r) }
      have hprob_eq : ∀ F : ListAssignment V 2,
          T'.acceptProb (faceOracle F) = T.acceptProb (sliceOracle F) := by
        intro F
        simp only [RandomizedQueryTester.acceptProb_eq_expect, T']
        refine Finset.expect_congr rfl fun r _ => ?_
        rw [AdaptiveQueryTree.eval_compileSliceToFace]
        rfl
      have hf := (tests_fail (R := R) (p := p)
        (P := fun o => ∃ G : ListAssignment V 2, IsAgreeingListAssignment K 1 2 G ∧
          o = faceOracle G) (f := faceOracle F_bad)
        (fun S hS => by
          obtain ⟨G, hG, hEq⟩ := hind S hS
          exact ⟨faceOracle G, ⟨G, hG, rfl⟩, hEq⟩)).2
      exact hf ⟨T', by rintro _ ⟨G, hG, rfl⟩; rw [hprob_eq G]; exact hcomp G hG,
        by rwa [hprob_eq F_bad]⟩
  -- Construct `F_bad`: if `p ≤ 1`, any single face query is trivially matched; if `p ≥ 2`,
  -- `2 * i < γ.len`, so extract a chordless subcycle `γ'` of length `> p`!
  by_cases hp1 : p ≤ 1
  · have hex_bad : ∃ F_bad : ListAssignment V 2, ¬ IsAgreeingListAssignment K 1 2 F_bad := by
      rcases Nat.even_or_odd γ.len with heven | hodd
      · refine ⟨γ.coloringCandidateOdd ⟨0, by omega⟩, ?_⟩
        rw [γ.coloringCandidateOdd_isAgreeing_iff]
        exact Nat.not_odd_iff_even.mpr heven
      · refine ⟨γ.coloringCandidateEven, ?_⟩
        rw [γ.coloringCandidateEven_isAgreeing_iff]
        exact Nat.not_even_iff_odd.mpr hodd
    obtain ⟨F_bad, hnot_agr⟩ := hex_bad
    refine ⟨F_bad, hnot_agr, fun S hS => ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
    · exact ⟨fun _ _ _ => 0, (isAgreeingListAssignment_iff K 1 2 _).mpr
        ⟨fun _ _ => 0, fun _ => 1, fun _ _ _ _ _ => rfl⟩, fun _ h => absurd h (notMem_empty _)⟩
    · have hS_eq : S = {e₀} := by
        have h1 : S.card = 1 := by
          have := Finset.card_pos.mpr ⟨e₀, he₀⟩; omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
        rw [hx] at he₀; rw [hx, mem_singleton.mp he₀]
      refine ⟨fun _ i v => F_bad e₀ i v, (isAgreeingListAssignment_iff K 1 2 _).mpr
        ⟨fun i v => F_bad e₀ i v, fun _ => 1, fun _ _ _ _ _ => rfl⟩, fun e he => ?_⟩
      rw [hS_eq, mem_singleton] at he; subst he; rfl
  · have hgt : 2 * i < γ.len := by nlinarith
    obtain ⟨γ', hch', hlen'⟩ := γ.exists_chordless_subcycle hi hns hgt
    have hp_lt : p < γ'.len := by nlinarith
    obtain ⟨F_bad, hnot_agr, hind'⟩ := γ'.chordless_cycle_locallyIndistinguishable hch'
    exact ⟨F_bad, hnot_agr, fun S hS => hind' S (by omega)⟩

end SimpleCycle

end Papers.arxiv_2210_15714
