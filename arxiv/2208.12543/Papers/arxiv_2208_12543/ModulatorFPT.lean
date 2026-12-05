module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.ElimForestFinder
import Papers.arxiv_2208_12543.WSATNNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Constant-Factor Treedepth Modulator Approximation via Pruning Bound

For every fixed constant `d : ℕ`, this module proves:
1. A self-contained pruning bound `tdObstructionBound d`: every vertex-minimal finite graph
   with `td(H) > d` has at most `tdObstructionBound d` vertices (`minimal_td_gt_card_le`).
2. A polynomial-time `tdObstructionBound d`-approximation `approxModTreedepth d G` returning a
   modulator `W` of size at most `tdObstructionBound d * graphModToTreedepth d G` together with a
   valid depth-`≤ d` elimination forest of `G - W`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM SimpleGraph

public section

/-! ### Part 3: Vertex-minimal treedepth obstruction size bound -/

/-- Recursive upper bound `M(d, h)` on subtree size at height `h` in a depth-`(d + 1)` elimination
tree of a vertex-minimal graph with `td(G) > d`. -/
@[expose] def tdSubtreeBound (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | h + 1 =>
    let s := tdSubtreeBound d h
    1 + (s + 1) * 2 ^ (s * s + s * d) * (d * d + 1) * s

/-- Explicit upper bound on the number of vertices of any vertex-minimal graph with `td(G) > d`. -/
@[expose] def tdObstructionBound (d : ℕ) : ℕ :=
  tdSubtreeBound d d

private theorem tdSubtreeBound_pos (d h : ℕ) : 0 < tdSubtreeBound d h := by
  cases h <;> simp [tdSubtreeBound]

private theorem tdSubtreeBound_mono (d : ℕ) : ∀ {h₁ h₂ : ℕ}, h₁ ≤ h₂ →
    tdSubtreeBound d h₁ ≤ tdSubtreeBound d h₂ := by
  intro h₁ h₂ hle
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    change tdSubtreeBound d m ≤
      1 + (tdSubtreeBound d m + 1) * 2 ^ (tdSubtreeBound d m * tdSubtreeBound d m +
        tdSubtreeBound d m * d) * (d * d + 1) * tdSubtreeBound d m
    have h1 : 1 ≤ (tdSubtreeBound d m + 1) *
        2 ^ (tdSubtreeBound d m * tdSubtreeBound d m + tdSubtreeBound d m * d) * (d * d + 1) := by
      have ha : 1 ≤ tdSubtreeBound d m + 1 := by omega
      have hb : 1 ≤ 2 ^ (tdSubtreeBound d m * tdSubtreeBound d m + tdSubtreeBound d m * d) :=
        Nat.one_le_two_pow
      have hc : 1 ≤ d * d + 1 := by omega
      exact Nat.mul_pos (Nat.mul_pos ha hb) hc
    have h2 : tdSubtreeBound d m ≤
        (tdSubtreeBound d m + 1) * 2 ^ (tdSubtreeBound d m * tdSubtreeBound d m +
          tdSubtreeBound d m * d) * (d * d + 1) * tdSubtreeBound d m :=
      Nat.le_mul_of_pos_left _ h1
    omega

/-- Pruning lemma: if `T₀` and `T₁` are disjoint induced subgraphs with `N_G(T₀) ⊆ X`,
`φ : T₁ ≃ T₀` is an `X`-isomorphism, `E` is a depth-`≤ d` elimination forest of `G - T₀`, and
no vertex of `T₁` is an `E`-ancestor of any vertex of `X`, then `HasTreedepthLe G d`. -/
private theorem hasTreedepthLe_of_prune {V : Type}
    {G : SimpleGraph V} {d : ℕ} {X T₀ T₁ : Set V}
    (hdisj : Disjoint T₀ T₁)
    (_hXdisj : Disjoint X T₀)
    (hN₀ : ∀ u ∈ T₀, ∀ v, G.Adj u v → v ∈ T₀ ∨ v ∈ X)
    (φ : {x // x ∈ T₁} ≃ {x // x ∈ T₀})
    (hφ_int : ∀ a b : {x // x ∈ T₁}, G.Adj a.1 b.1 ↔ G.Adj (φ a).1 (φ b).1)
    (hφ_X : ∀ a : {x // x ∈ T₁}, ∀ x ∈ X, G.Adj a.1 x ↔ G.Adj (φ a).1 x)
    (E : RootedForest {v // v ∉ T₀}) (hEd : E.depthBound ≤ d)
    (hEelim : ∀ {a b : {v // v ∉ T₀}}, (G.induce {v | v ∉ T₀}).Adj a b →
      E.IsAncestor a b ∨ E.IsAncestor b a)
    (hnoAnc : ∀ w (hw : w ∈ T₁) (x : {v // v ∉ T₀}), x.1 ∈ X →
      ¬ E.IsAncestor ⟨w, fun h => Set.disjoint_left.1 hdisj h hw⟩ x) :
    HasTreedepthLe G d := by
  classical
  -- Map `V \ T₀ → V \ T₀` via `E`, and `T₁ → T₀` via `φ`
  let liftT₁ : {x // x ∈ T₁} → {v // v ∉ T₀} :=
    fun w => ⟨w.1, fun h => Set.disjoint_left.1 hdisj h w.2⟩
  let toV : {v // v ∉ T₀} → V := fun z =>
    if hz : z.1 ∈ T₁ then (φ ⟨z.1, hz⟩).1 else z.1
  -- Closest strict E-ancestor of `w ∈ T₁` lying in `T₁ ∪ X`
  let hasAnc (w : {x // x ∈ T₁}) : Prop :=
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ E.rank (liftT₁ w) ∧
      ((E.parent^[m] (liftT₁ w)).1 ∈ T₁ ∨ (E.parent^[m] (liftT₁ w)).1 ∈ X)
  let pV : V → V := fun v =>
    if hv : v ∈ T₀ then
      let w := φ.symm ⟨v, hv⟩
      if h : hasAnc w then
        let m := Nat.find h
        toV (E.parent^[m] (liftT₁ w))
      else v
    else (E.parent ⟨v, hv⟩).1
  let rk : V → ℕ := fun v =>
    if hv : v ∈ T₀ then E.rank (liftT₁ (φ.symm ⟨v, hv⟩))
    else E.rank ⟨v, hv⟩
  have hrk_lt : ∀ v : V, rk v < d := by
    intro v
    simp only [rk]
    split
    · exact lt_of_lt_of_le (E.rank_lt_depthBound _) hEd
    · exact lt_of_lt_of_le (E.rank_lt_depthBound _) hEd
  have hrk_dec : ∀ v : V, pV v ≠ v → rk (pV v) < rk v := by
    intro v hne
    by_cases hv : v ∈ T₀
    · simp only [pV, hv, ↓reduceDIte] at hne ⊢
      set w := φ.symm ⟨v, hv⟩
      split at hne
      · rename_i hhas
        simp only [hhas, ↓reduceDIte]
        set m := Nat.find hhas
        obtain ⟨hm1, hmle, _⟩ := Nat.find_spec hhas
        set z := E.parent^[m] (liftT₁ w)
        have hz_rk : E.rank z < E.rank (liftT₁ w) := by
          rw [E.rank_iterate]
          omega
        simp only [toV, rk, hv, ↓reduceDIte]
        by_cases hz1 : z.1 ∈ T₁
        · have hmem : (φ ⟨z.1, hz1⟩).1 ∈ T₀ := (φ ⟨z.1, hz1⟩).2
          simp only [hz1, ↓reduceDIte, hmem]
          have hsymm : φ.symm ⟨(φ ⟨z.1, hz1⟩).1, hmem⟩ = ⟨z.1, hz1⟩ := by
            have := φ.symm_apply_apply ⟨z.1, hz1⟩
            exact this
          rw [hsymm]
          exact hz_rk
        · simp only [hz1, ↓reduceDIte, z.2]
          exact hz_rk
      · exact (hne rfl).elim
    · simp only [pV, hv, ↓reduceDIte] at hne ⊢
      have hne' : E.parent ⟨v, hv⟩ ≠ ⟨v, hv⟩ := fun h => hne (congrArg Subtype.val h)
      have hp_not : (E.parent ⟨v, hv⟩).1 ∉ T₀ := (E.parent ⟨v, hv⟩).2
      simp only [rk, hv, hp_not, ↓reduceDIte]
      have h1 := E.rank_parent_add_one hne'
      have hsub_eq : (⟨(E.parent ⟨v, hv⟩).1, hp_not⟩ : {v // v ∉ T₀}) = E.parent ⟨v, hv⟩ := rfl
      rw [hsub_eq]
      omega
  have hreach : ∀ (k : ℕ) (v : V), rk v ≤ k → ∃ m ≤ k, pV (pV^[m] v) = pV^[m] v := by
    intro k
    induction k with
    | zero =>
      intro v hv
      refine ⟨0, le_rfl, ?_⟩
      by_contra hne
      have := hrk_dec v hne
      omega
    | succ k ih =>
      intro v hv
      by_cases hfix : pV v = v
      · exact ⟨0, Nat.zero_le _, hfix⟩
      · have hlt := hrk_dec v hfix
        obtain ⟨m, hm, hpm⟩ := ih (pV v) (by omega)
        refine ⟨m + 1, by omega, ?_⟩
        rw [Function.iterate_succ_apply]
        exact hpm
  let RF : RootedForest V := {
    parent := pV
    depthBound := d
    reachesRoot := fun v => by
      obtain ⟨m, hm, hpm⟩ := hreach (rk v) v le_rfl
      exact ⟨m, lt_of_le_of_lt hm (hrk_lt v), hpm⟩
  }
  have hiter_outside : ∀ (m : ℕ) (z : {v // v ∉ T₀}),
      (RF.parent^[m] z.1) = (E.parent^[m] z).1 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih z]
      change pV (E.parent^[m] z).1 = (E.parent (E.parent^[m] z)).1
      simp only [pV, (E.parent^[m] z).2, ↓reduceDIte]
  have hanc_outside : ∀ (a b : {v // v ∉ T₀}), E.IsAncestor a b → RF.IsAncestor a.1 b.1 := by
    intro a b ⟨m, hm⟩
    exact ⟨m, (hiter_outside m b).trans (congrArg Subtype.val hm)⟩
  -- Key lifting lemma: if `z ∈ T₁ ∪ X` is an `E`-ancestor of `w ∈ T₁`, then `toV z` is an
  -- `RF`-ancestor of `φ w`
  have hlift : ∀ (k : ℕ) (w : {x // x ∈ T₁}), E.rank (liftT₁ w) ≤ k →
      ∀ (z : {v // v ∉ T₀}), (z.1 ∈ T₁ ∨ z.1 ∈ X) → E.IsAncestor z (liftT₁ w) →
      RF.IsAncestor (toV z) (φ w).1 := by
    intro k
    induction k with
    | zero =>
      intro w hwk z _ ⟨m, hm⟩
      have hzw : z = liftT₁ w := by
        have h0 := (E.rank_eq_zero_iff (liftT₁ w)).1 (Nat.eq_zero_of_le_zero hwk)
        rw [← hm, E.iterate_parent_of_eq h0 m]
      subst hzw
      simp only [toV, liftT₁, w.2, ↓reduceDIte]
      exact RF.isAncestor_refl _
    | succ k ih =>
      intro w hwk z hz hanc
      by_cases hzw : z = liftT₁ w
      · subst hzw
        simp only [toV, liftT₁, w.2, ↓reduceDIte]
        exact RF.isAncestor_refl _
      · obtain ⟨m, hm⟩ := hanc
        have hrk_z_lt : E.rank z < E.rank (liftT₁ w) := by
          have hanc_zw : E.IsAncestor z (liftT₁ w) := ⟨m, hm⟩
          have hle := hanc_zw.rank_le
          by_contra hge
          have heq_rk : E.rank z = E.rank (liftT₁ w) := by omega
          have hrk_it := E.rank_iterate m (liftT₁ w)
          rw [hm, heq_rk] at hrk_it
          by_cases hm0 : m = 0
          · subst hm0; exact hzw hm.symm
          · have h0 : E.rank (liftT₁ w) = 0 := by omega
            have hfix := (E.rank_eq_zero_iff _).1 h0
            rw [E.iterate_parent_of_eq hfix m] at hm
            exact hzw hm.symm
        let m' := E.rank (liftT₁ w) - E.rank z
        have hm'_pos : 1 ≤ m' := by omega
        have hm'_le : m' ≤ E.rank (liftT₁ w) := by omega
        have hm'_eq : E.parent^[m'] (liftT₁ w) = z := by
          have hrk_it := E.rank_iterate m (liftT₁ w)
          rw [hm] at hrk_it
          by_cases hml : m ≤ E.rank (liftT₁ w)
          · have : m' = m := by omega
            rw [this, hm]
          · have hz0 : E.rank z = 0 := by omega
            have hfix := (E.rank_eq_zero_iff z).1 hz0
            have hm'eq : m' = E.rank (liftT₁ w) := by omega
            rw [hm'eq]
            have hroot_w : E.parent^[E.rank (liftT₁ w)] (liftT₁ w) = E.rootOf (liftT₁ w) := by
              have h0 : E.rank (E.parent^[E.rank (liftT₁ w)] (liftT₁ w)) = 0 := by
                rw [E.rank_iterate]; omega
              rw [← E.rootOf_eq_self ((E.rank_eq_zero_iff _).1 h0), E.rootOf_iterate]
            have hanc_zw' : E.IsAncestor z (liftT₁ w) := ⟨m, hm⟩
            rw [hroot_w, ← hanc_zw'.rootOf_eq, E.rootOf_eq_self hfix]
        have hhas : hasAnc w := ⟨m', hm'_pos, hm'_le, hm'_eq.symm ▸ hz⟩
        set m₀ := Nat.find hhas
        obtain ⟨hm₀1, hm₀le, hz₀_mem⟩ := Nat.find_spec hhas
        set z₀ := E.parent^[m₀] (liftT₁ w)
        have hm₀_le_m' : m₀ ≤ m' := Nat.find_min' hhas ⟨hm'_pos, hm'_le, hm'_eq.symm ▸ hz⟩
        have hz_anc_z₀ : E.IsAncestor z z₀ := by
          refine ⟨m' - m₀, ?_⟩
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm₀_le_m', hm'_eq]
        have hp_step : RF.parent (φ w).1 = toV z₀ := by
          change pV (φ w).1 = toV z₀
          simp only [pV, (φ w).2, ↓reduceDIte, φ.symm_apply_apply, hhas]
          rfl
        have hz₀_anc_w : RF.IsAncestor (toV z₀) (φ w).1 := ⟨1, by simpa using hp_step⟩
        by_cases hz₀1 : z₀.1 ∈ T₁
        · have hz₀_rk : E.rank (liftT₁ ⟨z₀.1, hz₀1⟩) ≤ k := by
            have : liftT₁ ⟨z₀.1, hz₀1⟩ = z₀ := Subtype.ext rfl
            rw [this, E.rank_iterate]
            omega
          have h1 : RF.IsAncestor (toV z) (φ ⟨z₀.1, hz₀1⟩).1 :=
            ih ⟨z₀.1, hz₀1⟩ hz₀_rk z hz (by
              have : liftT₁ ⟨z₀.1, hz₀1⟩ = z₀ := Subtype.ext rfl
              rwa [this])
          have htoV : toV z₀ = (φ ⟨z₀.1, hz₀1⟩).1 := by simp [toV, hz₀1]
          rw [← htoV] at h1
          exact h1.trans hz₀_anc_w
        · -- `z₀ ∈ X`, so `z` cannot be in `T₁` (by `hnoAnc`), hence `z ∉ T₁` and `toV z = z.1`
          have hz₀X : z₀.1 ∈ X := hz₀_mem.resolve_left hz₀1
          have hz_notT₁ : z.1 ∉ T₁ := fun hz1 =>
            hnoAnc z.1 hz1 z₀ hz₀X (by
              have : (⟨z.1, fun h => Set.disjoint_left.1 hdisj h hz1⟩ : {v // v ∉ T₀}) = z :=
                Subtype.ext rfl
              rwa [this])
          have htoVz : toV z = z.1 := by simp [toV, hz_notT₁]
          have htoVz₀ : toV z₀ = z₀.1 := by simp [toV, hz₀1]
          rw [htoVz]
          exact (hanc_outside z z₀ hz_anc_z₀).trans (htoVz₀ ▸ hz₀_anc_w)
  refine ⟨RF, le_rfl, fun {u v} huv => ?_⟩
  by_cases hu : u ∈ T₀
  · by_cases hv : v ∈ T₀
    · -- Both `u, v ∈ T₀`
      set a := φ.symm ⟨u, hu⟩
      set b := φ.symm ⟨v, hv⟩
      have hab : G.Adj a.1 b.1 := (hφ_int a b).2 (by simpa [a, b] using huv)
      rcases hEelim (a := liftT₁ a) (b := liftT₁ b) hab with h | h
      · left
        have h1 := hlift (E.rank (liftT₁ b)) b le_rfl (liftT₁ a) (Or.inl a.2) h
        simpa [toV, liftT₁, a, b] using h1
      · right
        have h1 := hlift (E.rank (liftT₁ a)) a le_rfl (liftT₁ b) (Or.inl b.2) h
        simpa [toV, liftT₁, a, b] using h1
    · -- `u ∈ T₀`, `v ∉ T₀`, so `v ∈ X`
      have hvX : v ∈ X := (hN₀ u hu v huv).resolve_left hv
      set a := φ.symm ⟨u, hu⟩
      have hav : G.Adj a.1 v := (hφ_X a v hvX).2 (by simpa [a] using huv)
      rcases hEelim (a := liftT₁ a) (b := ⟨v, hv⟩) hav with h | h
      · exact (hnoAnc a.1 a.2 ⟨v, hv⟩ hvX h).elim
      · right
        have hv_notT₁ : v ∉ T₁ := fun hv1 =>
          hnoAnc v hv1 ⟨v, hv⟩ hvX (E.isAncestor_refl _)
        have h1 := hlift (E.rank (liftT₁ a)) a le_rfl ⟨v, hv⟩ (Or.inr hvX) h
        simpa [toV, hv_notT₁, a] using h1
  · by_cases hv : v ∈ T₀
    · -- `u ∉ T₀`, `v ∈ T₀`, so `u ∈ X`
      have huX : u ∈ X := (hN₀ v hv u huv.symm).resolve_left hu
      set b := φ.symm ⟨v, hv⟩
      have hbu : G.Adj b.1 u := (hφ_X b u huX).2 (by simpa [b] using huv.symm)
      rcases hEelim (a := liftT₁ b) (b := ⟨u, hu⟩) hbu with h | h
      · exact (hnoAnc b.1 b.2 ⟨u, hu⟩ huX h).elim
      · left
        have hu_notT₁ : u ∉ T₁ := fun hu1 =>
          hnoAnc u hu1 ⟨u, hu⟩ huX (E.isAncestor_refl _)
        have h1 := hlift (E.rank (liftT₁ b)) b le_rfl ⟨u, hu⟩ (Or.inr huX) h
        simpa [toV, hu_notT₁, b] using h1
    · -- Both `u, v ∉ T₀`
      rcases hEelim (a := ⟨u, hu⟩) (b := ⟨v, hv⟩) huv with h | h
      · exact Or.inl (hanc_outside ⟨u, hu⟩ ⟨v, hv⟩ h)
      · exact Or.inr (hanc_outside ⟨v, hv⟩ ⟨u, hu⟩ h)

/-- Every vertex-minimal finite graph `G` with `¬ HasTreedepthLe G d` has at most
`tdObstructionBound d` vertices. -/
theorem minimal_td_gt_card_le (d : ℕ) {V : Type} [Fintype V]
    (G : SimpleGraph V) (hgt : ¬ HasTreedepthLe G d)
    (hmin : ∀ v : V, HasTreedepthLe (G.induce {u | u ≠ v}) d) :
    Fintype.card V ≤ tdObstructionBound d := by
  classical
  -- `V` must be nonempty
  have hne : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hgt ((hasTreedepthLe_zero_iff.2 hemp).mono (Nat.zero_le d))
  obtain ⟨v₀⟩ := hne
  cases d with
  | zero =>
    have h0 := hasTreedepthLe_zero_iff.1 (hmin v₀)
    have hsub : Finset.univ ⊆ ({v₀} : Finset V) := by
      intro u _
      rw [Finset.mem_singleton]
      by_contra hne'
      exact h0.false ⟨u, hne'⟩
    exact (Finset.card_le_card hsub).trans (by simp [tdObstructionBound, tdSubtreeBound])
  | succ d' =>
    set d := d' + 1
    -- Build a depth-(d + 1) elimination tree `F` rooted at `v₀`
    obtain ⟨F₀, hF₀d, hF₀elim⟩ := hmin v₀
    let pF : V → V := fun x =>
      if h : x = v₀ then v₀
      else if F₀.parent ⟨x, h⟩ = ⟨x, h⟩ then v₀
      else (F₀.parent ⟨x, h⟩).1
    have hiter_F : ∀ (m : ℕ) (x : {u // u ≠ v₀}),
        (∀ j < m, F₀.parent (F₀.parent^[j] x) ≠ F₀.parent^[j] x) →
        pF^[m] x.1 = (F₀.parent^[m] x).1 := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro x hneq
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          ih x (fun j hj => hneq j (Nat.lt_succ_of_lt hj))]
        set y := F₀.parent^[m] x
        have hy_ne : F₀.parent y ≠ y := hneq m (Nat.lt_succ_self m)
        have hy_ne_v0 : y.1 ≠ v₀ := y.2
        have hy_eta : (⟨y.1, hy_ne_v0⟩ : {u // u ≠ v₀}) = y := rfl
        simp only [pF, hy_ne_v0, ↓reduceDIte]
        rw [hy_eta]
        simp only [hy_ne, ↓reduceIte]
    let F : RootedForest V := {
      parent := pF
      depthBound := d + 1
      reachesRoot := fun x => by
        by_cases hx : x = v₀
        · subst hx
          exact ⟨0, Nat.zero_lt_succ d, by simp [pF]⟩
        · obtain ⟨m, hm, hpm⟩ := F₀.reachesRoot ⟨x, hx⟩
          have hex : ∃ k, F₀.parent (F₀.parent^[k] ⟨x, hx⟩) = F₀.parent^[k] ⟨x, hx⟩ := ⟨m, hpm⟩
          let m₀ := Nat.find hex
          have hm₀_le : m₀ ≤ m := Nat.find_min' hex hpm
          have hm₀_eq := Nat.find_spec hex
          have hm₀_min : ∀ j < m₀,
              F₀.parent (F₀.parent^[j] ⟨x, hx⟩) ≠ F₀.parent^[j] ⟨x, hx⟩ :=
            fun j hj => Nat.find_min hex hj
          have hit := hiter_F m₀ ⟨x, hx⟩ hm₀_min
          have hstep : pF^[m₀ + 1] x = v₀ := by
            rw [Function.iterate_succ_apply', hit]
            set y := F₀.parent^[m₀] ⟨x, hx⟩
            have hy_ne_v0 : y.1 ≠ v₀ := y.2
            have hy_eta : (⟨y.1, hy_ne_v0⟩ : {u // u ≠ v₀}) = y := rfl
            simp only [pF, hy_ne_v0, ↓reduceDIte]
            rw [hy_eta]
            have hy_eq : F₀.parent y = y := hm₀_eq
            simp only [hy_eq, ↓reduceIte]
          refine ⟨m₀ + 1, by omega, ?_⟩
          rw [hstep]
          simp [pF]
    }
    have hF_root : ∀ x : V, F.IsAncestor v₀ x := by
      intro x
      by_cases hx : x = v₀
      · subst hx; exact ⟨0, rfl⟩
      · obtain ⟨m, _, hpm⟩ := F₀.reachesRoot ⟨x, hx⟩
        have hex : ∃ k, F₀.parent (F₀.parent^[k] ⟨x, hx⟩) = F₀.parent^[k] ⟨x, hx⟩ := ⟨m, hpm⟩
        let m₀ := Nat.find hex
        have hit := hiter_F m₀ ⟨x, hx⟩ (fun j hj => Nat.find_min hex hj)
        refine ⟨m₀ + 1, ?_⟩
        rw [Function.iterate_succ_apply', hit]
        set y := F₀.parent^[m₀] ⟨x, hx⟩
        have hy_ne_v0 : y.1 ≠ v₀ := y.2
        have hy_eta : (⟨y.1, hy_ne_v0⟩ : {u // u ≠ v₀}) = y := rfl
        change pF y.1 = v₀
        simp only [pF, hy_ne_v0, ↓reduceDIte]
        rw [hy_eta]
        have hy_eq : F₀.parent y = y := Nat.find_spec hex
        simp only [hy_eq, ↓reduceIte]
    have hFelim : ∀ {u v : V}, G.Adj u v → F.IsAncestor u v ∨ F.IsAncestor v u := by
      intro u v huv
      by_cases hu : u = v₀
      · subst hu; exact Or.inl (hF_root v)
      by_cases hv : v = v₀
      · subst hv; exact Or.inr (hF_root u)
      have hlift : ∀ (a b : {x // x ≠ v₀}), F₀.IsAncestor a b → F.IsAncestor a.1 b.1 := by
        intro a b ⟨m, hm⟩
        have hex : ∃ k, F₀.parent^[k] b = a := ⟨m, hm⟩
        let m₀ := Nat.find hex
        have hm₀_eq := Nat.find_spec hex
        have hneq : ∀ j < m₀, F₀.parent (F₀.parent^[j] b) ≠ F₀.parent^[j] b := by
          intro j hj hfix
          have hstay : ∀ t, F₀.parent^[j + t] b = F₀.parent^[j] b := by
            intro t
            induction t with
            | zero => simp
            | succ t iht =>
              rw [← Nat.add_assoc, Function.iterate_succ_apply', iht, hfix]
          have := hstay (m₀ - j)
          rw [Nat.add_sub_cancel' hj.le, hm₀_eq] at this
          exact Nat.find_min hex hj this.symm
        exact ⟨m₀, (hiter_F m₀ b hneq).trans (congrArg Subtype.val hm₀_eq)⟩
      rcases hF₀elim (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv with h | h
      · exact Or.inl (hlift ⟨u, hu⟩ ⟨v, hv⟩ h)
      · exact Or.inr (hlift ⟨v, hv⟩ ⟨u, hu⟩ h)
    -- Subtree `T(x) = {y | F.IsAncestor x y}` has cardinality ≤ `tdSubtreeBound d (d - F.rank x)`
    let subT (x : V) : Finset V := Finset.univ.filter fun y => F.IsAncestor x y
    have hsubT_bound : ∀ (h : ℕ) (x : V), d - F.rank x ≤ h →
        (subT x).card ≤ tdSubtreeBound d h := by
      intro h
      induction h with
      | zero =>
        intro x hx
        have hrx : F.rank x = d := by
          have hlt := F.rank_lt_depthBound x
          change F.rank x < d + 1 at hlt
          omega
        have hsub : subT x ⊆ {x} := by
          intro y hy
          rw [Finset.mem_singleton]
          simp only [subT, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          have hle := hy.rank_le
          have hlt := F.rank_lt_depthBound y
          change F.rank y < d + 1 at hlt
          obtain ⟨m, hm⟩ := hy
          have hrk := F.rank_iterate m y
          rw [hm] at hrk
          by_cases hm0 : m = 0
          · subst hm0; exact hm
          · omega
        exact (Finset.card_le_card hsub).trans (by simp [tdSubtreeBound])
      | succ h ih =>
        intro x hx
        -- Children of `x`: `c ≠ x` with `F.parent c = x`
        let ch : Finset V := Finset.univ.filter fun c => c ≠ x ∧ F.parent c = x
        -- If `ch` is empty, `subT x = {x}`
        by_cases hch_empty : ch = ∅
        · have hsub : subT x ⊆ {x} := by
            intro y hy
            rw [Finset.mem_singleton]
            simp only [subT, Finset.mem_filter, Finset.mem_univ, true_and] at hy
            obtain ⟨m, hm⟩ := hy
            by_contra hne'
            have hex : ∃ k, F.parent^[k] y = x := ⟨m, hm⟩
            let m₀ := Nat.find hex
            have hm₀_eq := Nat.find_spec hex
            have hm₀_pos : 0 < m₀ := by
              by_contra h0
              have hz : m₀ = 0 := by omega
              have : F.parent^[0] y = x := hz ▸ hm₀_eq
              exact hne' this
            let c := F.parent^[m₀ - 1] y
            have hc_par : F.parent c = x := by
              have hstep : F.parent (F.parent^[m₀ - 1] y) = F.parent^[m₀] y := by
                rw [← Function.iterate_succ_apply' F.parent (m₀ - 1) y,
                  Nat.succ_eq_add_one, Nat.sub_add_cancel hm₀_pos]
              exact hstep.trans hm₀_eq
            have hc_ne : c ≠ x := Nat.find_min hex (Nat.sub_lt hm₀_pos Nat.one_pos)
            have hc_mem : c ∈ ch := Finset.mem_filter.2 ⟨Finset.mem_univ _, hc_ne, hc_par⟩
            rw [hch_empty] at hc_mem
            exact Finset.notMem_empty _ hc_mem
          exact (Finset.card_le_card hsub).trans
            (by simpa using Nat.succ_le_of_lt (tdSubtreeBound_pos d (h + 1)))
        · -- `ch` is nonempty, so `F.rank x < d`
          obtain ⟨c₀, hc₀⟩ := Finset.nonempty_iff_ne_empty.2 hch_empty
          simp only [ch, Finset.mem_filter, Finset.mem_univ, true_and] at hc₀
          have hrx_lt : F.rank x < d := by
            have h1 := F.rank_parent_add_one (by rw [hc₀.2]; exact hc₀.1.symm)
            rw [hc₀.2] at h1
            have h2 := F.rank_lt_depthBound c₀
            change F.rank c₀ < d + 1 at h2
            omega
          -- Every child `c ∈ ch` has `F.rank c = F.rank x + 1`, so `(subT c).card ≤ s`
          set s := tdSubtreeBound d h
          have hchild_le : ∀ c ∈ ch, (subT c).card ≤ s := by
            intro c hc
            simp only [ch, Finset.mem_filter, Finset.mem_univ, true_and] at hc
            have hrc : F.rank c = F.rank x + 1 := by
              have h1 := F.rank_parent_add_one (by rw [hc.2]; exact hc.1.symm)
              rw [hc.2] at h1
              exact h1.symm
            exact ih c (by omega)
          -- Ancestors `X` of `x` (including `x`): `|X| = F.rank x + 1 ≤ d`
          let ancX : Finset V := Finset.univ.filter fun a => F.IsAncestor a x
          have hancX_card : ancX.card ≤ d := by
            have hsub : ancX ⊆ (Finset.range (F.rank x + 1)).image fun j => F.parent^[j] x := by
              intro a ha
              simp only [ancX, Finset.mem_filter, Finset.mem_univ, true_and] at ha
              obtain ⟨m, hm⟩ := ha
              rw [Finset.mem_image]
              by_cases hml : m ≤ F.rank x
              · exact ⟨m, Finset.mem_range.2 (by omega), hm⟩
              · have ha_rk : F.rank a = 0 := by
                  have := F.rank_iterate m x; rw [hm] at this; omega
                have hfix := (F.rank_eq_zero_iff a).1 ha_rk
                refine ⟨F.rank x, Finset.mem_range.2 (Nat.lt_succ_self _), ?_⟩
                have hroot_x : F.parent^[F.rank x] x = F.rootOf x := by
                  have h0 : F.rank (F.parent^[F.rank x] x) = 0 := by rw [F.rank_iterate]; omega
                  rw [← F.rootOf_eq_self ((F.rank_eq_zero_iff _).1 h0), F.rootOf_iterate]
                have hanc_ax : F.IsAncestor a x := ⟨m, hm⟩
                rw [hroot_x, ← hanc_ax.rootOf_eq, F.rootOf_eq_self hfix]
            exact (Finset.card_le_card hsub).trans
              (Finset.card_image_le.trans (by simp; omega))
          -- Disjointness of `subT c₁` and `subT c₂` for distinct `c₁, c₂ ∈ ch`
          have hch_disj : ∀ c₁ ∈ ch, ∀ c₂ ∈ ch, c₁ ≠ c₂ → Disjoint (subT c₁) (subT c₂) := by
            intro c₁ hc₁ c₂ hc₂ hne
            rw [Finset.disjoint_left]
            intro y hy₁ hy₂
            simp only [subT, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
            simp only [ch, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
            have hrc₁ : F.rank c₁ = F.rank x + 1 := by
              have := F.rank_parent_add_one (by rw [hc₁.2]; exact hc₁.1.symm)
              rw [hc₁.2] at this; exact this.symm
            have hrc₂ : F.rank c₂ = F.rank x + 1 := by
              have := F.rank_parent_add_one (by rw [hc₂.2]; exact hc₂.1.symm)
              rw [hc₂.2] at this; exact this.symm
            rcases hy₁.total hy₂ with h12 | h21
            · obtain ⟨m, hm⟩ := h12
              have hrm := F.rank_iterate m c₂
              rw [hm, hrc₁, hrc₂] at hrm
              have hm0 : m = 0 := by omega
              subst hm0; exact hne hm.symm
            · obtain ⟨m, hm⟩ := h21
              have hrm := F.rank_iterate m c₁
              rw [hm, hrc₁, hrc₂] at hrm
              have hm0 : m = 0 := by omega
              subst hm0; exact hne hm
          -- Neighborhood of `subT c` lies in `subT c ∪ ancX`
          have hN_subT : ∀ c ∈ ch, ∀ u ∈ subT c, ∀ v, G.Adj u v → v ∈ subT c ∨ v ∈ ancX := by
            intro c hc u hu v huv
            simp only [subT, ancX, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            simp only [ch, Finset.mem_filter, Finset.mem_univ, true_and] at hc
            rcases hFelim huv with h | h
            · exact Or.inl (hu.trans h)
            · rcases h.total hu with hvc | hcv
              · by_cases hvc_eq : v = c
                · left; subst hvc_eq; exact F.isAncestor_refl _
                · right
                  obtain ⟨m, hm⟩ := hvc
                  cases m with
                  | zero => exact (hvc_eq hm.symm).elim
                  | succ m =>
                    rw [Function.iterate_succ_apply, hc.2] at hm
                    exact ⟨m, hm⟩
              · exact Or.inl hcv
          -- Upper bound `ch.card ≤ (s + 1) * 2^(s*s + s*d) * (d*d + 1)` by pigeonhole + pruning
          have hch_card : ch.card ≤ (s + 1) * 2 ^ (s * s + s * d) * (d * d + 1) := by
            by_contra hbig
            push Not at hbig
            -- Order `ancX` into `Fin d` (padded with `x` if `< d`)
            let xEnum : Fin d → V := fun i =>
              if hi : i.1 < ancX.card then (ancX.equivFin.symm ⟨i.1, hi⟩).1 else x
            -- Signature type `Sig` of cardinality `(s + 1) * 2^(s*s + s*d)`
            let Sig := Fin (s + 1) × (Fin s × Fin s → Bool) × (Fin s × Fin d → Bool)
            have hSig_card : Fintype.card Sig = (s + 1) * 2 ^ (s * s + s * d) := by
              simp only [Sig, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
                Fintype.card_bool]
              rw [Nat.pow_add]
            -- For each `c ∈ ch`, pick bijection `subT c ≃ Fin (subT c).card`
            let enumC (c : V) : {y // y ∈ subT c} ≃ Fin (subT c).card :=
              (subT c).equivFin
            let sigOf (c : V) : Sig :=
              let k := min (subT c).card s
              let g (i : Fin s) : V :=
                if hi : i.1 < (subT c).card then ((enumC c).symm ⟨i.1, hi⟩).1 else c
              (⟨k, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
               fun p => decide (G.Adj (g p.1) (g p.2)),
               fun p => decide (G.Adj (g p.1) (xEnum p.2)))
            have hmul : Fintype.card Sig * (d * d + 1) < ch.card := by
              rw [hSig_card]; exact hbig
            have hmul' : (Finset.univ : Finset Sig).card * (d * d + 1) < ch.card := by
              rw [Finset.card_univ]; exact hmul
            obtain ⟨σ, _, hfib⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
              (f := sigOf) (t := (Finset.univ : Finset Sig))
              (fun c _ => Finset.mem_univ _) hmul'
            set Fσ := ch.filter fun c => sigOf c = σ
            have hFσ_ge : d * d + 2 ≤ Fσ.card := by
              have : d * d + 1 < Fσ.card := hfib
              omega
            obtain ⟨c₀, hc₀_mem⟩ := Finset.card_pos.1 (by omega : 0 < Fσ.card)
            have hc₀_ch : c₀ ∈ ch := (Finset.mem_filter.1 hc₀_mem).1
            have hc₀_sig : sigOf c₀ = σ := (Finset.mem_filter.1 hc₀_mem).2
            -- `G - subT c₀` has treedepth `≤ d` since `c₀ ∈ subT c₀`
            have htd_minus : HasTreedepthLe (G.induce {v | v ∉ (subT c₀ : Set V)}) d := by
              have hsub_ne : {v : V | v ∉ (subT c₀ : Set V)} ⊆ {u : V | u ≠ c₀} := by
                intro v hv hEq
                subst hEq
                exact hv (Finset.mem_filter.2 ⟨Finset.mem_univ _, F.isAncestor_refl _⟩)
              obtain ⟨E₀, hE₀d, hE₀elim⟩ :=
                HasTreedepthLe.induce {u : {w // w ≠ c₀} | u.1 ∉ (subT c₀ : Set V)} (hmin c₀)
              let e : {v // v ∉ (subT c₀ : Set V)} ≃
                  {u : {w // w ≠ c₀} // u.1 ∉ (subT c₀ : Set V)} :=
                { toFun := fun v => ⟨⟨v.1, hsub_ne v.2⟩, v.2⟩
                  invFun := fun u => ⟨u.1.1, u.2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              let pE : {v // v ∉ (subT c₀ : Set V)} → {v // v ∉ (subT c₀ : Set V)} :=
                fun v => e.symm (E₀.parent (e v))
              have hit : ∀ m v, pE^[m] v = e.symm (E₀.parent^[m] (e v)) := by
                intro m
                induction m with
                | zero => intro _; simp
                | succ m ih =>
                  intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
                  simp [pE]
              let E : RootedForest {v // v ∉ (subT c₀ : Set V)} := {
                parent := pE
                depthBound := E₀.depthBound
                reachesRoot := fun v => by
                  obtain ⟨m, hm, hpm⟩ := E₀.reachesRoot (e v)
                  exact ⟨m, hm, by rw [hit m v]; simp [pE, hpm]⟩
              }
              refine ⟨E, hE₀d, fun {u v} huv => ?_⟩
              rcases hE₀elim (u := e u) (v := e v) huv with ⟨m, hm⟩ | ⟨m, hm⟩
              · exact Or.inl ⟨m, (hit m v).trans (by rw [hm]; simp)⟩
              · exact Or.inr ⟨m, (hit m u).trans (by rw [hm]; simp)⟩
            obtain ⟨E, hEd, hEelim⟩ := htd_minus
            -- `ancX` is disjoint from `subT c₀`
            have hX_disj : Disjoint (ancX : Set V) (subT c₀ : Set V) := by
              rw [Set.disjoint_left]
              intro a ha ha0
              simp only [Finset.mem_coe, ancX, subT, Finset.mem_filter, Finset.mem_univ,
                true_and] at ha ha0
              have hc₀_p := (Finset.mem_filter.1 hc₀_ch).2
              have hrc₀ : F.rank c₀ = F.rank x + 1 := by
                have := F.rank_parent_add_one (by rw [hc₀_p.2]; exact hc₀_p.1.symm)
                rw [hc₀_p.2] at this; exact this.symm
              have h1 := ha.rank_le
              have h2 := ha0.rank_le
              omega
            -- Count E-ancestors of `ancX`: at most `d * d` vertices
            let U : Finset V :=
              ancX.biUnion fun a =>
                if ha : a ∉ (subT c₀ : Set V) then
                  (Finset.range d).image fun j => (E.parent^[j] ⟨a, ha⟩).1
                else ∅
            have hU_card : U.card ≤ d * d := by
              calc U.card ≤ ∑ a ∈ ancX, (if ha : a ∉ (subT c₀ : Set V) then
                    (Finset.range d).image fun j => (E.parent^[j] ⟨a, ha⟩).1 else ∅).card :=
                    Finset.card_biUnion_le
                _ ≤ ∑ _a ∈ ancX, d := by
                    refine Finset.sum_le_sum fun a _ => ?_
                    split
                    · exact Finset.card_image_le.trans (by simp)
                    · simp
                _ = ancX.card * d := by simp
                _ ≤ d * d := Nat.mul_le_mul_right d hancX_card
            -- Among `Fσ.erase c₀` (size ≥ d*d + 1), some `c₁` has `subT c₁` disjoint from `U`
            have hex_c₁ : ∃ c₁ ∈ Fσ.erase c₀, Disjoint (subT c₁) U := by
              by_contra hnone
              push Not at hnone
              have hpick : ∀ c₁ ∈ Fσ.erase c₀, ∃ u ∈ U, u ∈ subT c₁ := by
                intro c₁ hc₁
                have hnd := hnone c₁ hc₁
                rw [Finset.not_disjoint_iff] at hnd
                obtain ⟨u, hu1, huU⟩ := hnd
                exact ⟨u, huU, hu1⟩
              choose f hfU hfsub using hpick
              have hinj : Set.InjOn (fun c₁ => if h : c₁ ∈ Fσ.erase c₀ then f c₁ h else c₀)
                  (Fσ.erase c₀ : Set V) := by
                intro a ha b hb hab
                have ha' : a ∈ Fσ.erase c₀ := ha
                have hb' : b ∈ Fσ.erase c₀ := hb
                simp only [ha', hb', ↓reduceDIte] at hab
                by_contra hne
                have ha_ch : a ∈ ch := (Finset.mem_filter.1 (Finset.mem_of_mem_erase ha')).1
                have hb_ch : b ∈ ch := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hb')).1
                have hdisj_ab := hch_disj a ha_ch b hb_ch hne
                exact Finset.disjoint_left.1 hdisj_ab (hfsub a ha') (hab ▸ hfsub b hb')
              have hle_U : (Fσ.erase c₀).card ≤ U.card := by
                calc (Fσ.erase c₀).card
                    = ((Fσ.erase c₀).image
                        fun c₁ => if h : c₁ ∈ Fσ.erase c₀ then f c₁ h else c₀).card :=
                      (Finset.card_image_of_injOn hinj).symm
                  _ ≤ U.card := Finset.card_le_card fun u hu => by
                      rw [Finset.mem_image] at hu
                      obtain ⟨c₁, hc₁, rfl⟩ := hu
                      simp only [hc₁, ↓reduceDIte]
                      exact hfU c₁ hc₁
              have herase : (Fσ.erase c₀).card = Fσ.card - 1 := Finset.card_erase_of_mem hc₀_mem
              omega
            obtain ⟨c₁, hc₁_er, hc₁_U⟩ := hex_c₁
            have hc₁_ne : c₁ ≠ c₀ := Finset.ne_of_mem_erase hc₁_er
            have hc₁_mem : c₁ ∈ Fσ := Finset.mem_of_mem_erase hc₁_er
            have hc₁_ch : c₁ ∈ ch := (Finset.mem_filter.1 hc₁_mem).1
            have hsig_eq : sigOf c₁ = sigOf c₀ :=
              (Finset.mem_filter.1 hc₁_mem).2.trans hc₀_sig.symm
            -- Build the `ancX`-isomorphism `φ : subT c₁ ≃ subT c₀`
            have hcard_eq : (subT c₁).card = (subT c₀).card := by
              have h1 := congrArg (fun p : Sig => p.1.1) hsig_eq
              simp only [sigOf] at h1
              rw [Nat.min_eq_left (hchild_le c₁ hc₁_ch),
                Nat.min_eq_left (hchild_le c₀ hc₀_ch)] at h1
              exact h1
            let φ : {y // y ∈ (subT c₁ : Set V)} ≃ {y // y ∈ (subT c₀ : Set V)} :=
              (enumC c₁).trans ((finCongr hcard_eq).trans (enumC c₀).symm)
            have hφ_int : ∀ a b : {y // y ∈ (subT c₁ : Set V)},
                G.Adj a.1 b.1 ↔ G.Adj (φ a).1 (φ b).1 := by
              intro a b
              have ha_lt : (enumC c₁ a).1 < s :=
                lt_of_lt_of_le (enumC c₁ a).2 (hchild_le c₁ hc₁_ch)
              have hb_lt : (enumC c₁ b).1 < s :=
                lt_of_lt_of_le (enumC c₁ b).2 (hchild_le c₁ hc₁_ch)
              have ha₀ : (enumC c₁ a).1 < (subT c₀).card := by
                rw [← hcard_eq]; exact (enumC c₁ a).2
              have hb₀ : (enumC c₁ b).1 < (subT c₀).card := by
                rw [← hcard_eq]; exact (enumC c₁ b).2
              have h2 := congrArg
                (fun p : Sig => p.2.1 (⟨(enumC c₁ a).1, ha_lt⟩, ⟨(enumC c₁ b).1, hb_lt⟩)) hsig_eq
              simp only [sigOf, (enumC c₁ a).2, (enumC c₁ b).2, ha₀, hb₀, ↓reduceDIte,
                decide_eq_decide] at h2
              have hfa : ((enumC c₁).symm ⟨(enumC c₁ a).1, (enumC c₁ a).2⟩).1 = a.1 := by
                rw [Fin.eta, Equiv.symm_apply_apply]
              have hfb : ((enumC c₁).symm ⟨(enumC c₁ b).1, (enumC c₁ b).2⟩).1 = b.1 := by
                rw [Fin.eta, Equiv.symm_apply_apply]
              have hφa : ((enumC c₀).symm ⟨(enumC c₁ a).1, ha₀⟩).1 = (φ a).1 := rfl
              have hφb : ((enumC c₀).symm ⟨(enumC c₁ b).1, hb₀⟩).1 = (φ b).1 := rfl
              rw [hfa, hfb, hφa, hφb] at h2
              exact h2
            have hφ_X : ∀ a : {y // y ∈ (subT c₁ : Set V)}, ∀ z ∈ (ancX : Set V),
                G.Adj a.1 z ↔ G.Adj (φ a).1 z := by
              intro a z hz
              have ha_lt : (enumC c₁ a).1 < s :=
                lt_of_lt_of_le (enumC c₁ a).2 (hchild_le c₁ hc₁_ch)
              have hz_fin : z ∈ ancX := hz
              let j := ancX.equivFin ⟨z, hz_fin⟩
              have hj_lt : j.1 < d := lt_of_lt_of_le j.2 hancX_card
              have hxEnum_j : xEnum ⟨j.1, hj_lt⟩ = z := by
                simp only [xEnum, j.2, ↓reduceDIte]
                have : (⟨j.1, j.2⟩ : Fin ancX.card) = j := rfl
                rw [this, Equiv.symm_apply_apply]
              have ha₀ : (enumC c₁ a).1 < (subT c₀).card := by
                rw [← hcard_eq]; exact (enumC c₁ a).2
              have h3 := congrArg
                (fun p : Sig => p.2.2 (⟨(enumC c₁ a).1, ha_lt⟩, ⟨j.1, hj_lt⟩)) hsig_eq
              simp only [sigOf, (enumC c₁ a).2, ha₀, ↓reduceDIte, hxEnum_j,
                decide_eq_decide] at h3
              have hfa : ((enumC c₁).symm ⟨(enumC c₁ a).1, (enumC c₁ a).2⟩).1 = a.1 := by
                rw [Fin.eta, Equiv.symm_apply_apply]
              have hφa : ((enumC c₀).symm ⟨(enumC c₁ a).1, ha₀⟩).1 = (φ a).1 := rfl
              rw [hfa, hφa] at h3
              exact h3
            have hnoAnc : ∀ w (hw : w ∈ (subT c₁ : Set V))
                (z : {v // v ∉ (subT c₀ : Set V)}), z.1 ∈ (ancX : Set V) →
                ¬ E.IsAncestor ⟨w, fun h => Set.disjoint_left.1
                  (Finset.disjoint_coe.2 (hch_disj c₀ hc₀_ch c₁ hc₁_ch hc₁_ne.symm)) h hw⟩ z := by
              intro w hw z hz ⟨m, hm⟩
              have hw_in_U : w ∈ U := by
                simp only [U, Finset.mem_biUnion]
                refine ⟨z.1, hz, ?_⟩
                have hz2 : z.1 ∉ (subT c₀ : Set V) := z.2
                split_ifs
                rw [Finset.mem_image]
                by_cases hml : m < d
                · exact ⟨m, Finset.mem_range.2 hml, congrArg Subtype.val hm⟩
                · have hr_lt : E.rank z < d := lt_of_lt_of_le (E.rank_lt_depthBound z) hEd
                  have hw_not : w ∉ (subT c₀ : Set V) := fun h => Set.disjoint_left.1
                    (Finset.disjoint_coe.2 (hch_disj c₀ hc₀_ch c₁ hc₁_ch hc₁_ne.symm)) h hw
                  have hw_rk : E.rank ⟨w, hw_not⟩ = 0 := by
                    have := E.rank_iterate m z; rw [hm] at this; omega
                  have hfix := (E.rank_eq_zero_iff _).1 hw_rk
                  refine ⟨E.rank z, Finset.mem_range.2 hr_lt, ?_⟩
                  have hroot_z : E.parent^[E.rank z] z = E.rootOf z := by
                    have h0 : E.rank (E.parent^[E.rank z] z) = 0 := by
                      rw [E.rank_iterate]; omega
                    rw [← E.rootOf_eq_self ((E.rank_eq_zero_iff _).1 h0), E.rootOf_iterate]
                  have hanc_wz : E.IsAncestor ⟨w, hw_not⟩ z := ⟨m, hm⟩
                  have hze : (⟨z.1, hz2⟩ : {v // v ∉ (subT c₀ : Set V)}) = z := rfl
                  rw [hze, hroot_z, ← hanc_wz.rootOf_eq, E.rootOf_eq_self hfix]
              exact Finset.disjoint_left.1 hc₁_U hw hw_in_U
            exact hgt (hasTreedepthLe_of_prune
              (Finset.disjoint_coe.2 (hch_disj c₀ hc₀_ch c₁ hc₁_ch hc₁_ne.symm))
              hX_disj (fun u hu v huv => hN_subT c₀ hc₀_ch u hu v huv)
              φ hφ_int hφ_X E hEd hEelim hnoAnc)
          -- Sum subtree sizes over children of `x`
          have hsub_union : subT x ⊆ insert x (ch.biUnion subT) := by
            intro y hy
            by_cases hyx : y = x
            · subst hyx; exact Finset.mem_insert_self _ _
            · apply Finset.mem_insert_of_mem
              rw [Finset.mem_biUnion]
              simp only [subT, Finset.mem_filter, Finset.mem_univ, true_and] at hy
              obtain ⟨m, hm⟩ := hy
              have hex : ∃ k, F.parent^[k] y = x := ⟨m, hm⟩
              let m₀ := Nat.find hex
              have hm₀_eq := Nat.find_spec hex
              have hm₀_pos : 0 < m₀ := by
                by_contra h0
                have hz : m₀ = 0 := by omega
                have : F.parent^[0] y = x := hz ▸ hm₀_eq
                exact hyx this
              let c := F.parent^[m₀ - 1] y
              have hc_par : F.parent c = x := by
                have hstep : F.parent (F.parent^[m₀ - 1] y) = F.parent^[m₀] y := by
                  rw [← Function.iterate_succ_apply' F.parent (m₀ - 1) y,
                    Nat.succ_eq_add_one, Nat.sub_add_cancel hm₀_pos]
                exact hstep.trans hm₀_eq
              have hc_ne : c ≠ x := Nat.find_min hex (Nat.sub_lt hm₀_pos Nat.one_pos)
              refine ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc_ne, hc_par⟩, ?_⟩
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨m₀ - 1, rfl⟩⟩
          calc (subT x).card
              ≤ (insert x (ch.biUnion subT)).card := Finset.card_le_card hsub_union
            _ ≤ 1 + (ch.biUnion subT).card := by
                have := Finset.card_insert_le x (ch.biUnion subT); omega
            _ ≤ 1 + ∑ c ∈ ch, (subT c).card := Nat.add_le_add_left Finset.card_biUnion_le 1
            _ ≤ 1 + ∑ _c ∈ ch, s :=
                Nat.add_le_add_left (Finset.sum_le_sum fun c hc => hchild_le c hc) 1
            _ = 1 + ch.card * s := by simp
            _ ≤ 1 + (s + 1) * 2 ^ (s * s + s * d) * (d * d + 1) * s :=
                Nat.add_le_add_left (Nat.mul_le_mul_right s hch_card) 1
    -- Finally, `Finset.univ = subT v₀`
    have huniv : Finset.univ ⊆ subT v₀ := fun y _ =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hF_root y⟩
    exact (Finset.card_le_card huniv).trans (hsubT_bound d v₀ (Nat.sub_le d _))

/-! ### Part 4: Polynomial-time `tdObstructionBound d`-approximation for `mod_{td ≤ d}` -/

/-- Given `S` with `td(G[S]) > d`, greedily deletes redundant vertices to obtain a vertex-minimal
sublist `O <+ S` with `td(G[O]) > d` and hence `O.length ≤ tdObstructionBound d`. -/
private theorem length_filter_add_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases hp : p a <;> simp [hp] <;> omega

/-- Greedily shrink `S` to a minimal vertex subset whose induced subgraph has treedepth `> d`. -/
@[expose] def findTDObstruction (d : ℕ) (G : Cslib.Complexity.Graph) (S : List ℕ) : List ℕ :=
  S.foldl (fun cur v =>
    if (findElimForest d G (cur.filter (· != v))).isSome then cur
    else cur.filter (· != v)) S

/-- One step of the obstruction-hitting loop: if `td(G[rem]) > d`, removes all vertices of
`findTDObstruction d G rem` from `rem`. -/
@[expose] def approxModStep (d : ℕ) (G : Cslib.Complexity.Graph) (rem : List ℕ) : List ℕ :=
  if (findElimForest d G rem).isSome then rem
  else
    let O := findTDObstruction d G rem
    rem.filter fun v => !O.any (· == v)

/-- Remaining vertices after hitting disjoint treedepth-`d` obstructions. -/
@[expose] def approxModRem (d : ℕ) (G : Cslib.Complexity.Graph) : List ℕ :=
  (approxModStep d G)^[G.distinctVertices.length] G.distinctVertices

/-- Polynomial-time `tdObstructionBound d`-approximation for a modulator to treedepth `d`,
returning `(W, parents)` where `W` is the modulator and `parents` is a valid depth-`≤ d`
elimination forest of `G - W`. -/
@[expose] def approxModTreedepth (d : ℕ) (G : Cslib.Complexity.Graph) :
    List ℕ × List (ℕ × ℕ) :=
  let rem := approxModRem d G
  let W := G.distinctVertices.filter fun v => !rem.any (· == v)
  (W, (findElimForest d G rem).getD [])

private theorem findTDObstruction_sublist (d : ℕ) (G : Cslib.Complexity.Graph) (S : List ℕ) :
    List.Sublist (findTDObstruction d G S) S := by
  unfold findTDObstruction
  suffices h : ∀ (L cur : List ℕ), List.Sublist cur S →
      List.Sublist (L.foldl (fun cur v =>
        if (findElimForest d G (cur.filter (· != v))).isSome then cur
        else cur.filter (· != v)) cur) S from h S S (List.Sublist.refl _)
  intro L
  induction L with
  | nil => intro cur hcur; exact hcur
  | cons a t ih =>
    intro cur hcur
    simp only [List.foldl_cons]
    split
    · exact ih cur hcur
    · exact ih _ (List.filter_sublist.trans hcur)

private theorem findTDObstruction_spec {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    (hS : S.Nodup) (hgt : ¬ HasTreedepthLe (G.toSimpleGraph.induce {v | v ∈ S}) d) :
    let O := findTDObstruction d G S
    List.Sublist O S ∧
    ¬ HasTreedepthLe (G.toSimpleGraph.induce {v | v ∈ O}) d ∧
    O.length ≤ tdObstructionBound d := by
  set step : List ℕ → ℕ → List ℕ := fun cur v =>
    if (findElimForest d G (cur.filter (· != v))).isSome then cur
    else cur.filter (· != v)
  -- Track the invariant along the fold over `L₁ ++ L₂ = S`
  have hfold : ∀ (L₁ L₂ cur : List ℕ),
      List.Sublist cur S →
      ¬ HasTreedepthLe (G.toSimpleGraph.induce {v | v ∈ cur}) d →
      (∀ v ∈ L₁, v ∈ cur →
        HasTreedepthLe (G.toSimpleGraph.induce {u | u ∈ cur.filter (· != v)}) d) →
      let res := L₂.foldl step cur
      List.Sublist res cur ∧
      ¬ HasTreedepthLe (G.toSimpleGraph.induce {v | v ∈ res}) d ∧
      (∀ v ∈ L₁ ++ L₂, v ∈ res →
        HasTreedepthLe (G.toSimpleGraph.induce {u | u ∈ res.filter (· != v)}) d) := by
    intro L₁ L₂
    induction L₂ generalizing L₁ with
    | nil =>
      intro cur _ hcur hmin
      exact ⟨List.Sublist.refl _, hcur, by simpa using hmin⟩
    | cons a t ih =>
      intro cur hcurS hcur hmin
      simp only [List.foldl_cons]
      have hcur_nd : cur.Nodup := hcurS.nodup hS
      have hstep_sub : List.Sublist (step cur a) cur := by
        dsimp only [step]
        split
        · exact (List.Sublist.refl _)
        · exact List.filter_sublist
      have hstep_gt : ¬ HasTreedepthLe (G.toSimpleGraph.induce {v | v ∈ step cur a}) d := by
        by_cases hcond : (findElimForest d G (cur.filter (· != a))).isSome = true
        · have heq : step cur a = cur := by simp [step, hcond]
          rw [heq]; exact hcur
        · have heq : step cur a = cur.filter (· != a) := by simp [step, hcond]
          rw [heq]
          intro hle
          exact hcond ((findElimForest_isSome_iff (hcur_nd.filter _)).2 hle)
      have hstep_min : ∀ v ∈ L₁ ++ [a], v ∈ step cur a →
          HasTreedepthLe (G.toSimpleGraph.induce {u | u ∈ (step cur a).filter (· != v)}) d := by
        intro v hv hv_mem
        rw [List.mem_append, List.mem_singleton] at hv
        rcases hv with hv₁ | rfl
        · -- `v ∈ L₁`, so `cur.filter (· != v)` already had td ≤ d; restrict to subset
          have h1 := hmin v hv₁ (hstep_sub.subset hv_mem)
          have hsub : ∀ u, u ∈ (step cur a).filter (· != v) → u ∈ cur.filter (· != v) := by
            intro u hu
            rw [List.mem_filter] at hu ⊢
            exact ⟨hstep_sub.subset hu.1, hu.2⟩
          obtain ⟨F', hF'd, hF'elim⟩ :=
            HasTreedepthLe.induce
              {x : {u // u ∈ cur.filter (· != v)} | x.1 ∈ (step cur a).filter (· != v)} h1
          let e : {u // u ∈ (step cur a).filter (· != v)} ≃
              {x : {u // u ∈ cur.filter (· != v)} // x.1 ∈ (step cur a).filter (· != v)} :=
            { toFun := fun u => ⟨⟨u.1, hsub u.1 u.2⟩, u.2⟩
              invFun := fun x => ⟨x.1.1, x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          let p' := fun u => e.symm (F'.parent (e u))
          have hit : ∀ m u, p'^[m] u = e.symm (F'.parent^[m] (e u)) := by
            intro m
            induction m with
            | zero => intro _; simp
            | succ m ihm =>
              intro u; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm]
              simp [p']
          refine ⟨⟨p', F'.depthBound, fun u => by
            obtain ⟨m, hm, hpm⟩ := F'.reachesRoot (e u)
            exact ⟨m, hm, by rw [hit m u]; simp [p', hpm]⟩⟩, hF'd, fun {x y} hxy => ?_⟩
          rcases hF'elim (u := e x) (v := e y) hxy with ⟨m, hm⟩ | ⟨m, hm⟩
          · exact Or.inl ⟨m, (hit m y).trans (by rw [hm]; simp)⟩
          · exact Or.inr ⟨m, (hit m x).trans (by rw [hm]; simp)⟩
        · -- `v = a`: if `v ∈ step cur v`, then the `if` took the `then` branch!
          by_cases hcond : (findElimForest d G (cur.filter (· != v))).isSome = true
          · have heq : step cur v = cur := by simp [step, hcond]
            rw [heq]
            exact (findElimForest_isSome_iff (hcur_nd.filter _)).1 hcond
          · have heq : step cur v = cur.filter (· != v) := by simp [step, hcond]
            rw [heq, List.mem_filter, bne_iff_ne] at hv_mem
            exact (hv_mem.2 rfl).elim
      obtain ⟨hres_sub, hres_gt, hres_min⟩ :=
        ih (L₁ ++ [a]) (step cur a) (hstep_sub.trans hcurS) hstep_gt hstep_min
      refine ⟨hres_sub.trans hstep_sub, hres_gt, fun v hv => ?_⟩
      apply hres_min v
      simpa [List.append_assoc] using hv
  obtain ⟨hO_sub, hO_gt, hO_min⟩ := hfold [] S S (List.Sublist.refl _) hgt (by simp)
  set O := findTDObstruction d G S
  change List.Sublist O S at hO_sub
  change ¬ HasTreedepthLe (G.toSimpleGraph.induce {v | v ∈ O}) d at hO_gt
  change ∀ v ∈ [] ++ S, v ∈ O →
    HasTreedepthLe (G.toSimpleGraph.induce {u | u ∈ O.filter (· != v)}) d at hO_min
  have hO_nd : O.Nodup := hO_sub.nodup hS
  refine ⟨hO_sub, hO_gt, ?_⟩
  -- Apply `minimal_td_gt_card_le` to `G.toSimpleGraph.induce {v | v ∈ O}`
  have hcard_le : Fintype.card {v : ℕ // v ∈ O} ≤ tdObstructionBound d := by
    refine minimal_td_gt_card_le d (G.toSimpleGraph.induce {v | v ∈ O}) hO_gt fun v => ?_
    have hvO : v.1 ∈ O := v.2
    have hvS : v.1 ∈ S := hO_sub.subset hvO
    have hfilt := hO_min v.1 hvS hvO
    let e : {u : {w // w ∈ O} // u ≠ v} ≃ {u // u ∈ O.filter (· != v.1)} :=
      { toFun := fun u => ⟨u.1.1, List.mem_filter.2 ⟨u.1.2,
          bne_iff_ne.2 fun h => u.2 (Subtype.ext h)⟩⟩
        invFun := fun u => ⟨⟨u.1, (List.mem_filter.1 u.2).1⟩, fun h =>
          (bne_iff_ne.1 (List.mem_filter.1 u.2).2) (congrArg Subtype.val h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    obtain ⟨F', hF'd, hF'elim⟩ := hfilt
    let p' := fun u => e.symm (F'.parent (e u))
    have hit : ∀ m u, p'^[m] u = e.symm (F'.parent^[m] (e u)) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro u; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        simp [p']
    refine ⟨⟨p', F'.depthBound, fun u => by
      obtain ⟨m, hm, hpm⟩ := F'.reachesRoot (e u)
      exact ⟨m, hm, by rw [hit m u]; simp [p', hpm]⟩⟩, hF'd, fun {x y} hxy => ?_⟩
    rcases hF'elim (u := e x) (v := e y) hxy with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact Or.inl ⟨m, (hit m y).trans (by rw [hm]; simp)⟩
    · exact Or.inr ⟨m, (hit m x).trans (by rw [hm]; simp)⟩
  have hO_len : O.length = Fintype.card {v : ℕ // v ∈ O} := by
    rw [← List.toFinset_card_of_nodup hO_nd]
    exact (Fintype.card_of_subtype O.toFinset (fun x => List.mem_toFinset)).symm
  omega

theorem computableInPolyTime_findTDObstruction (d : ℕ) :
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ => findTDObstruction d p.1 p.2)
      (encPair encGraph (encList encNat))
      (encList encNat) := by
  unfold findTDObstruction
  let encIn := encPair encGraph (encList encNat)
  have hS : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => p.2)
      encIn (encList encNat) := ComputableInPolyTime.snd _ _
  have hstep : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        if (findElimForest d q.1.1 (q.1.2.filter (· != q.2))).isSome then q.1.2
        else q.1.2.filter (· != q.2))
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
    have hG : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.1.1)
        (encPair (encPair encGraph (encList encNat)) encNat) encGraph :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hcur : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.1.2)
        (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hfilt : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => q.1.2.filter (· != q.2))
        (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hcur ?_
      let encQ := encPair (encPair encGraph (encList encNat)) encNat
      have hne := poly_bool_not
        (poly_binary_beq (ComputableInPolyTime.snd encQ encNat)
          ((ComputableInPolyTime.snd (encPair encGraph (encList encNat)) encNat).comp
            (ComputableInPolyTime.fst encQ encNat)))
      exact hne.of_enc_eq fun _ => congrArg encBool (by simp [bne])
    have hcond := ComputableInPolyTime.optionIsSome
      ((computableInPolyTime_findElimForest d).comp (hG.prod hfilt))
    exact hcond.ite hcur hfilt
  exact (ComputableInPolyTime.foldlWith_spec
    (step := fun G cur v =>
      if (findElimForest d G (cur.filter (· != v))).isSome then cur else cur.filter (· != v))
    (ComputableInPolyTime.fst encGraph (encList encNat))
    hS hS hstep
    (fun p _ state => List.Sublist state p.2)
    (fun _ => List.Sublist.refl _)
    (fun _ _ state v _ hsub => by
      split
      · exact hsub
      · exact List.filter_sublist.trans hsub)
    hS.polyBounded_length
    (fun _ _ state _ hsub => length_encList_sublist encNat hsub)).1

theorem computableInPolyTime_approxModStep (d : ℕ) :
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ => approxModStep d p.1 p.2)
      (encPair encGraph (encList encNat))
      (encList encNat) := by
  unfold approxModStep
  let encIn := encPair encGraph (encList encNat)
  have hrem := ComputableInPolyTime.snd encGraph (encList encNat)
  have hcond := ComputableInPolyTime.optionIsSome (computableInPolyTime_findElimForest d)
  have hobs := computableInPolyTime_findTDObstruction d
  have hfilt : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ =>
        p.2.filter fun v => !(findTDObstruction d p.1 p.2).any (· == v))
      encIn (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hrem ?_
    refine poly_bool_not (ComputableInPolyTime.anyWithInput
      (hobs.comp (ComputableInPolyTime.fst _ _)) ?_)
    exact poly_binary_beq (ComputableInPolyTime.snd _ _)
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  exact hcond.ite hrem hfilt

theorem computableInPolyTime_approxModRem (d : ℕ) :
    ComputableInPolyTime (approxModRem d) encGraph (encList encNat) := by
  unfold approxModRem
  have hV := Graph.computableInPolyTime_distinctVertices
  have hlen := (ComputableInPolyTime.length_list encNat).comp hV
  exact (ComputableInPolyTime.iterateWith_spec
    (step := approxModStep d)
    ComputableInPolyTime.id' hlen hV (computableInPolyTime_approxModStep d)
(fun G _ state => List.Sublist state G.distinctVertices)
    (fun _ => (List.Sublist.refl _))
    (fun _ _ state _ hsub => by
      unfold approxModStep
      split
      · exact hsub
      · exact List.filter_sublist.trans hsub)
    hV.polyBounded_length
    (fun _ _ state _ hsub => length_encList_sublist encNat hsub)).1

theorem computableInPolyTime_approxModTreedepth (d : ℕ) :
    ComputableInPolyTime (approxModTreedepth d) encGraph
      (encPair (encList encNat) (encList (encPair encNat encNat))) := by
  unfold approxModTreedepth
  have hrem := computableInPolyTime_approxModRem d
  have hV := Graph.computableInPolyTime_distinctVertices
  have hW : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        G.distinctVertices.filter fun v => !(approxModRem d G).any (· == v))
      encGraph (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hV ?_
    refine poly_bool_not (ComputableInPolyTime.anyWithInput
      (hrem.comp (ComputableInPolyTime.fst _ _)) ?_)
    exact poly_binary_beq (ComputableInPolyTime.snd _ _)
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hP := ComputableInPolyTime.optionGetDWithInput
    ((computableInPolyTime_findElimForest d).comp (ComputableInPolyTime.id'.prod hrem))
    (ComputableInPolyTime.const [])
  exact hW.prod hP

theorem approxModTreedepth_spec (d : ℕ) (G : Cslib.Complexity.Graph) :
    let rem := approxModRem d G
    let W := (approxModTreedepth d G).1
    let P := (approxModTreedepth d G).2
    W.Nodup ∧
    (∀ w ∈ W, w ∈ G.vertices) ∧
    (∀ v, v ∈ rem ↔ v ∈ G.vertices ∧ v ∉ W) ∧
    W.length ≤ tdObstructionBound d * graphModToTreedepth d G ∧
    ValidElimTable d G rem P := by
  -- Obtain an optimal modulator `W*` of size `graphModToTreedepth d G`
  have hopt : ∃ Wstar : Set {v : ℕ // v ∈ G.vertices},
      Wstar.ncard ≤ graphModToTreedepth d G ∧
      IsModToTreedepth d G.induced Wstar :=
    (modToTreedepthNum_le_iff d).1 le_rfl
  obtain ⟨Wstar, hWstar_card, hWstar_mod⟩ := hopt
  classical
  let Wfin : Finset ℕ := (Wstar.toFinite.toFinset).image Subtype.val
  have hWfin_card : Wfin.card ≤ graphModToTreedepth d G := by
    calc Wfin.card ≤ Wstar.toFinite.toFinset.card := Finset.card_image_le
      _ = Wstar.ncard := (Set.ncard_eq_toFinset_card Wstar Wstar.toFinite).symm
      _ ≤ graphModToTreedepth d G := hWstar_card
  have hWfin_hits : ∀ O : List ℕ, List.Sublist O G.distinctVertices →
      ¬ HasTreedepthLe (G.toSimpleGraph.induce {v | v ∈ O}) d →
      ∃ w ∈ O, w ∈ Wfin := by
    intro O hOsub hOgt
    by_contra hnone
    push Not at hnone
    -- Then `O ⊆ V(G) \ Wstar`, contradicting `hWstar_mod`
    have hO_compl : ∀ v ∈ O, ∃ hv : v ∈ G.vertices, (⟨v, hv⟩ : {x // x ∈ G.vertices}) ∈ Wstarᶜ := by
      intro v hv
      have hvG : v ∈ G.vertices := Graph.mem_distinctVertices.1 (hOsub.subset hv)
      refine ⟨hvG, fun hvW => hnone v hv ?_⟩
      rw [Finset.mem_image]
      exact ⟨⟨v, hvG⟩, (Set.Finite.mem_toFinset _).2 hvW, rfl⟩
    have htd_O : HasTreedepthLe (G.toSimpleGraph.induce {v | v ∈ O}) d := by
      obtain ⟨F, hFd, hFelim⟩ :=
        HasTreedepthLe.induce
          {x : {v : {u // u ∈ G.vertices} // v ∈ Wstarᶜ} | x.1.1 ∈ O} hWstar_mod
      let e : {v // v ∈ O} ≃ {x : {v : {u // u ∈ G.vertices} // v ∈ Wstarᶜ} // x.1.1 ∈ O} :=
        { toFun := fun v => ⟨⟨⟨v.1, (hO_compl v.1 v.2).1⟩, (hO_compl v.1 v.2).2⟩, v.2⟩
          invFun := fun x => ⟨x.1.1.1, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let p' := fun v => e.symm (F.parent (e v))
      have hit : ∀ m v, p'^[m] v = e.symm (F.parent^[m] (e v)) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          simp [p']
      exact ⟨⟨p', F.depthBound, fun v => by
        obtain ⟨m, hm, hpm⟩ := F.reachesRoot (e v)
        exact ⟨m, hm, by rw [hit m v]; simp [p', hpm]⟩⟩, hFd, fun {x y} hxy => by
        rcases hFelim (u := e x) (v := e y) hxy with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact Or.inl ⟨m, (hit m y).trans (by rw [hm]; simp)⟩
        · exact Or.inr ⟨m, (hit m x).trans (by rw [hm]; simp)⟩⟩
    exact hOgt htd_O
  -- Loop invariant across `k` iterations of `approxModStep d G`
  have hloop : ∀ k : ℕ,
      let rem := (approxModStep d G)^[k] G.distinctVertices
      List.Sublist rem G.distinctVertices ∧
      (G.distinctVertices.length - rem.length ≤
        tdObstructionBound d * (Wfin.filter fun w => w ∉ rem).card) ∧
      ((findElimForest d G rem).isSome = true ∨ rem.length + k ≤ G.distinctVertices.length) := by
    intro k
    induction k with
    | zero =>
      refine ⟨(List.Sublist.refl _), by simp, Or.inr (by simp)⟩
    | succ k ih =>
      obtain ⟨hsub, happrox, hprog⟩ := ih
      set rem := (approxModStep d G)^[k] G.distinctVertices
      rw [Function.iterate_succ_apply']
      dsimp only [approxModStep]
      split
      · rename_i hsome
        exact ⟨hsub, happrox, Or.inl hsome⟩
      · rename_i hnone
        have hrem_nd : rem.Nodup := hsub.nodup (Graph.nodup_distinctVertices G)
        have hrem_gt : ¬ HasTreedepthLe (G.toSimpleGraph.induce {v | v ∈ rem}) d := fun hle =>
          hnone ((findElimForest_isSome_iff hrem_nd).2 hle)
        obtain ⟨hO_sub, hO_gt, hO_len⟩ := findTDObstruction_spec hrem_nd hrem_gt
        set O := findTDObstruction d G rem
        set rem' := rem.filter fun v => !O.any (· == v)
        have hrem'_sub : List.Sublist rem' G.distinctVertices := List.filter_sublist.trans hsub
        -- `rem.length = rem'.length + O.length`
        have hlen_split : rem'.length + O.length = rem.length := by
          have h1 : rem'.length + (rem.filter fun v => !(!O.any (· == v))).length = rem.length :=
            length_filter_add_not (l := rem) (p := fun v => !O.any (· == v))
          have h2 : (rem.filter fun v => !(!O.any (· == v))).toFinset = O.toFinset := by
            ext v
            simp only [List.mem_toFinset, List.mem_filter, Bool.not_not, List.any_eq_true,
              beq_iff_eq]
            exact ⟨fun ⟨_, _, hw, heq⟩ => heq ▸ hw,
              fun hv => ⟨hO_sub.subset hv, v, hv, rfl⟩⟩
          have h3 : (rem.filter fun v => !(!O.any (· == v))).length = O.length := by
            rw [← List.toFinset_card_of_nodup (hrem_nd.filter _), h2,
              List.toFinset_card_of_nodup (hO_sub.nodup hrem_nd)]
          omega
        -- `O` is nonempty and hits `Wfin`
        obtain ⟨w, hwO, hwW⟩ := hWfin_hits O (hO_sub.trans hsub) hO_gt
        have hO_pos : 1 ≤ O.length := List.length_pos_of_mem hwO
        have hw_in_rem : w ∈ rem := hO_sub.subset hwO
        have hw_notin_rem' : w ∉ rem' := by
          simp only [rem', List.mem_filter, Bool.not_eq_true']
          intro ⟨_, hfalse⟩
          have htrue : O.any (· == w) = true := List.any_eq_true.2 ⟨w, hwO, beq_self_eq_true w⟩
          rw [htrue] at hfalse
          cases hfalse
        have hW_inc : (Wfin.filter fun u => u ∉ rem).card + 1 ≤
            (Wfin.filter fun u => u ∉ rem').card := by
          have hsub_W : insert w (Wfin.filter fun u => u ∉ rem) ⊆
              Wfin.filter fun u => u ∉ rem' := by
            intro u hu
            rw [Finset.mem_insert] at hu
            rcases hu with rfl | hu
            · exact Finset.mem_filter.2 ⟨hwW, hw_notin_rem'⟩
            · obtain ⟨huW, hu_not⟩ := Finset.mem_filter.1 hu
              exact Finset.mem_filter.2 ⟨huW, fun h => hu_not (List.filter_sublist.subset h)⟩
          have hw_not_prev : w ∉ Wfin.filter fun u => u ∉ rem := by
            simp [hw_in_rem]
          have := Finset.card_le_card hsub_W
          rw [Finset.card_insert_of_notMem hw_not_prev] at this
          exact this
        have hrem_le : rem.length ≤ G.distinctVertices.length := hsub.length_le
        refine ⟨hrem'_sub, ?_, ?_⟩
        · calc G.distinctVertices.length - rem'.length
              = (G.distinctVertices.length - rem.length) + O.length := by omega
            _ ≤ tdObstructionBound d * (Wfin.filter fun u => u ∉ rem).card +
                  tdObstructionBound d := Nat.add_le_add happrox hO_len
            _ = tdObstructionBound d * ((Wfin.filter fun u => u ∉ rem).card + 1) := by
                rw [Nat.mul_add, Nat.mul_one]
            _ ≤ tdObstructionBound d * (Wfin.filter fun u => u ∉ rem').card :=
                Nat.mul_le_mul_left _ hW_inc
        · right
          rcases hprog with hsome | hlen
          · exact (hnone hsome).elim
          · omega
  obtain ⟨hrem_sub, happrox, hdone⟩ := hloop G.distinctVertices.length
  set rem := approxModRem d G
  set W := G.distinctVertices.filter fun v => !rem.any (· == v)
  have hrem_nd : rem.Nodup := hrem_sub.nodup (Graph.nodup_distinctVertices G)
  have hsome_rem : (findElimForest d G rem).isSome = true := by
    rcases hdone with hsome | hzero
    · exact hsome
    · have hzero' : rem.length + G.distinctVertices.length ≤ G.distinctVertices.length := hzero
      have hnil : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [findElimForest_isSome_iff hrem_nd, hnil]
      exact (hasTreedepthLe_zero_iff.2 ⟨fun x => by have hx := x.2; simp at hx⟩).mono
        (Nat.zero_le d)
  cases hf : findElimForest d G rem with
  | none => simp [hf] at hsome_rem
  | some P =>
    have hval := findElimForest_sound d G rem P hrem_nd hf
    have hW_len : W.length = G.distinctVertices.length - rem.length := by
      have h1 : W.length + (G.distinctVertices.filter fun v => !(!rem.any (· == v))).length =
          G.distinctVertices.length :=
        length_filter_add_not (l := G.distinctVertices) (p := fun v => !rem.any (· == v))
      have h2 : (G.distinctVertices.filter fun v => !(!rem.any (· == v))).toFinset =
          rem.toFinset := by
        ext v
        simp only [List.mem_toFinset, List.mem_filter, Bool.not_not, List.any_eq_true, beq_iff_eq]
        exact ⟨fun ⟨_, _, hw, heq⟩ => heq ▸ hw,
          fun hv => ⟨hrem_sub.subset hv, v, hv, rfl⟩⟩
      have h3 : (G.distinctVertices.filter fun v => !(!rem.any (· == v))).length = rem.length := by
        rw [← List.toFinset_card_of_nodup ((Graph.nodup_distinctVertices G).filter _), h2,
          List.toFinset_card_of_nodup hrem_nd]
      omega
    have hW_bound : W.length ≤ tdObstructionBound d * graphModToTreedepth d G := by
      rw [hW_len]
      calc G.distinctVertices.length - rem.length
          ≤ tdObstructionBound d * (Wfin.filter fun w => w ∉ rem).card := happrox
        _ ≤ tdObstructionBound d * Wfin.card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.filter_subset _ _))
        _ ≤ tdObstructionBound d * graphModToTreedepth d G :=
            Nat.mul_le_mul_left _ hWfin_card
    refine ⟨(Graph.nodup_distinctVertices G).filter _, ?_, ?_, ?_, ?_⟩
    · intro w hw
      exact Graph.mem_distinctVertices.1 (List.mem_filter.1 hw).1
    · intro v
      constructor
      · intro hv
        refine ⟨Graph.mem_distinctVertices.1 (hrem_sub.subset hv), fun hvW => ?_⟩
        have hfalse := (List.mem_filter.1 hvW).2
        simp only [Bool.not_eq_true'] at hfalse
        have htrue : rem.any (· == v) = true := List.any_eq_true.2 ⟨v, hv, beq_self_eq_true v⟩
        rw [htrue] at hfalse
        cases hfalse
      · rintro ⟨hvG, hnot⟩
        by_contra hv_not
        apply hnot
        refine List.mem_filter.2 ⟨Graph.mem_distinctVertices.2 hvG, ?_⟩
        simp only [Bool.not_eq_true', Bool.eq_false_iff]
        intro htrue
        obtain ⟨w, hw, heq⟩ := List.any_eq_true.1 htrue
        exact hv_not ((beq_iff_eq.1 heq) ▸ hw)
    · exact hW_bound
    · dsimp only [approxModTreedepth]
      change ValidElimTable d G rem ((findElimForest d G rem).getD [])
      rw [hf]
      exact hval

end

end Papers.arxiv_2208_12543
