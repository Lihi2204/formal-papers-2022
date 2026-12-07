module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazumasa Shinagawa, Kengo Miyamoto,
   "Automorphism Shuffles for Graphs and Hypergraphs and Its Applications", arXiv:2205.04774
   (v1), https://arxiv.org/abs/2205.04774, DOI: https://doi.org/10.1587/transfun.2022CIP0020.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04774.GearGraph

/-!
# Automorphism Groups of Gear Graphs and Unconditional Realization

Sharp characterization of `Aut₀(Q(g))` and unconditional realization of cyclic group shuffles via
the fixed-point-repaired gear graph `Q'(g)` for Section 4
(`04_CyclicGroupShuffle.tex`) of `arXiv:2205.04774v2`:

1. Sharp characterization `quiverAut₀_gearQuiver_eq_zpowers_iff` and
   `graphShufflePMF_gearQuiver_eq_iff` showing `Aut₀(Q(g)) = ⟨g⟩` if and only if `g` has at most
   one fixed point.
2. The fixed-point-repaired gear graph `Q'(g)` (`RepairedGearVertex`, `RepairedGearEdge`,
   `instQuiverRepairedGearVertex`), adding a transitive tournament on fixed points.
3. Unconditional theorems `quiverAut₀_repairedGearQuiver_eq_zpowers`,
   `graphShufflePMF_repairedGearQuiver_eq`,
   `exists_quiver_graphShufflePMF_eq_cyclicGroupShufflePMF`, and
   `exists_finiteQuiver_graphShufflePMF_eq_cyclicGroupShufflePMF` proving that every cyclic
   group shuffle is a graph shuffle without any fixed-point restriction.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2205_04774

/-! ### 1. Walk invariance, out-neighbor counting, and CRT reconstruction -/

section WalkAndCRT

private def GenWalk {V : Type*} (E : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, w => u = w
  | m + 1, u, w => ∃ z : V, E u z ∧ GenWalk E m z w

private theorem genWalk_aut {V : Type*} (E : V → V → Prop) (φ : Equiv.Perm V)
    (hedge : ∀ u w : V, E u w ↔ E (φ u) (φ w)) :
    ∀ m u w, GenWalk E m u w ↔ GenWalk E m (φ u) (φ w) := by
  intro m
  induction m with
  | zero => intro u w; exact φ.injective.eq_iff.symm
  | succ m ih =>
    intro u w
    constructor
    · rintro ⟨z, huz, hzw⟩
      exact ⟨φ z, (hedge u z).mp huz, (ih z w).mp hzw⟩
    · rintro ⟨z', huz', hzw'⟩
      have hφsymm : φ (φ.symm z') = z' := φ.apply_symm_apply z'
      refine ⟨φ.symm z', (hedge u (φ.symm z')).mpr ?_, (ih (φ.symm z') w).mpr ?_⟩
      · rwa [hφsymm]
      · rwa [hφsymm]

private theorem genWalk_cyc_le {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) {E : V → V → Prop}
    (h_le : ∀ u w : V, E u w → cyc d u ≤ cyc d w) :
    ∀ {m u w}, GenWalk E m u w → cyc d u ≤ cyc d w
  | 0, _, _, h => le_of_eq (congrArg (cyc d) h)
  | _ + 1, _, _, ⟨_, huz, hzw⟩ => le_trans (h_le _ _ huz) (genWalk_cyc_le d h_le hzw)

private theorem genWalk_same_cyc_pos {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) {E : V → V → Prop}
    (h_le : ∀ u w : V, E u w → cyc d u ≤ cyc d w)
    (h_same : ∀ u w : V, E u w → cyc d u = cyc d w → (pos d u + 1) % cycLen d u = pos d w) :
    ∀ {m u w}, GenWalk E m u w → cyc d u = cyc d w → pos d w = (pos d u + m) % cycLen d u
  | 0, u, w, h, _ => by subst h; simp [Nat.mod_eq_of_lt (pos_lt d u)]
  | m + 1, u, w, ⟨z, huz, hzw⟩, hc => by
    have hle1 : cyc d u ≤ cyc d z := h_le u z huz
    have hle2 : cyc d z ≤ cyc d w := genWalk_cyc_le d h_le hzw
    have hcz : cyc d u = cyc d z := le_antisymm hle1 (hc ▸ hle2)
    have hzw_c : cyc d z = cyc d w := hcz.symm.trans hc
    have hz_step : (pos d u + 1) % cycLen d u = pos d z := h_same u z huz hcz
    have ih := genWalk_same_cyc_pos d h_le h_same hzw hzw_c
    have hlen_z : cycLen d z = cycLen d u := congrArg d.len hcz.symm
    rw [ih, hlen_z, ← hz_step, Nat.mod_add_mod, Nat.add_assoc, add_comm 1 m]

private theorem genWalk_append_g {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) {E : V → V → Prop}
    (h_gear : ∀ u w : V, GearEdge d u w → E u w) (v : V) :
    ∀ {m : ℕ} {x : V}, GenWalk E m v x → GenWalk E (m + 1) v (g x)
  | 0, x, hx => by
    subst hx
    exact ⟨g v, h_gear v (g v) (Or.inl ⟨(cyc_g d v).symm, (pos_g d v).symm⟩), rfl⟩
  | _ + 1, _, ⟨z, hvz, hzx⟩ => ⟨z, hvz, genWalk_append_g d h_gear z hzx⟩

private theorem genWalk_pow {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) {E : V → V → Prop}
    (h_gear : ∀ u w : V, GearEdge d u w → E u w) (v : V) :
    ∀ m : ℕ, GenWalk E m v ((g ^ m) v)
  | 0 => rfl
  | m + 1 => by
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact genWalk_append_g d h_gear v (genWalk_pow d h_gear v m)

private theorem genClosedWalk_iff_dvd {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) {E : V → V → Prop}
    (h_gear : ∀ u w : V, GearEdge d u w → E u w)
    (h_le : ∀ u w : V, E u w → cyc d u ≤ cyc d w)
    (h_same : ∀ u w : V, E u w → cyc d u = cyc d w → (pos d u + 1) % cycLen d u = pos d w)
    (v : V) {m : ℕ} (hm : 0 < m) :
    GenWalk E m v v ↔ cycLen d v ∣ m := by
  constructor
  · intro hw
    have hp := genWalk_same_cyc_pos d h_le h_same hw rfl
    have hmod : pos d v + m ≡ pos d v + 0 [MOD cycLen d v] := by
      rw [Nat.ModEq, ← hp, add_zero, Nat.mod_eq_of_lt (pos_lt d v)]
    have h0 : m ≡ 0 [MOD cycLen d v] := Nat.ModEq.add_left_cancel' (pos d v) hmod
    exact Nat.dvd_of_mod_eq_zero h0
  · rintro ⟨q, rfl⟩
    have hpow : (g ^ (cycLen d v * q)) v = v := by
      apply eq_of_cyc_pos d (cyc_pow d _ v)
      rw [pos_pow]
      have hmod : (pos d v + cycLen d v * q) % cycLen d v = pos d v % cycLen d v :=
        Nat.add_mul_mod_self_left _ _ _
      rw [hmod, Nat.mod_eq_of_lt (pos_lt d v)]
    conv_rhs => rw [← hpow]
    exact genWalk_pow d h_gear v (cycLen d v * q)

/-- Every automorphism of a supergraph of `Q(g)` whose edges satisfy `cyc d u ≤ cyc d w` and
preserve intra-cycle steps preserves all cycle lengths `cycLen d v`. -/
theorem cycLen_aut_eq_of_edge {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) {E : V → V → Prop}
    (h_gear : ∀ u w : V, GearEdge d u w → E u w)
    (h_le : ∀ u w : V, E u w → cyc d u ≤ cyc d w)
    (h_same : ∀ u w : V, E u w → cyc d u = cyc d w → (pos d u + 1) % cycLen d u = pos d w)
    (φ : Equiv.Perm V) (hedge : ∀ u w : V, E u w ↔ E (φ u) (φ w)) (v : V) :
    cycLen d (φ v) = cycLen d v := by
  have h1 : cycLen d (φ v) ∣ cycLen d v := by
    rw [← genClosedWalk_iff_dvd d h_gear h_le h_same (φ v) (cycLen_pos d v),
      ← genWalk_aut E φ hedge,
      genClosedWalk_iff_dvd d h_gear h_le h_same v (cycLen_pos d v)]
  have h2 : cycLen d v ∣ cycLen d (φ v) := by
    rw [← genClosedWalk_iff_dvd d h_gear h_le h_same v (cycLen_pos d (φ v)),
      genWalk_aut E φ hedge,
      genClosedWalk_iff_dvd d h_gear h_le h_same (φ v) (cycLen_pos d (φ v))]
  exact Nat.dvd_antisymm h1 h2

private theorem card_outSameLen {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) (x : V) (hx : 2 ≤ cycLen d x)
    [DecidablePred fun w : V ↦ GearEdge d x w ∧ cycLen d w = cycLen d x] :
    (Finset.univ.filter fun w : V ↦ GearEdge d x w ∧ cycLen d w = cycLen d x).card =
      1 + (Finset.univ.filter fun k' : Fin d.numCycles ↦
        cyc d x < k' ∧ d.len k' = cycLen d x).card := by
  classical
  let L := cycLen d x
  let S := Finset.univ.filter fun w : V ↦ GearEdge d x w ∧ cycLen d w = L
  let K := Finset.univ.filter fun k' : Fin d.numCycles ↦ cyc d x < k' ∧ d.len k' = L
  have hgx : g x ∈ S := by
    dsimp only [S]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Or.inl ⟨(cyc_g d x).symm, (pos_g d x).symm⟩, ?_⟩
    dsimp only [L]
    simp only [cycLen_def, cyc_g]
  have hsplit : S = insert (g x) (S.erase (g x)) := (Finset.insert_erase hgx).symm
  change S.card = 1 + K.card
  rw [hsplit, Finset.card_insert_of_notMem (Finset.notMem_erase _ _), add_comm 1]
  congr 1
  refine Finset.card_bij (fun w _ ↦ cyc d w) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_erase, Finset.mem_filter] at hw
    obtain ⟨hne, _, hedge, hlen⟩ := hw
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hedge with ⟨hc, hp⟩ | ⟨hlt, _, _⟩
    · exfalso
      apply hne
      apply eq_of_cyc_pos d (hc.symm.trans (cyc_g d x).symm)
      rw [pos_g, ← hp]
    · exact ⟨hlt, hlen⟩
  · intro w₁ hw₁ w₂ hw₂ hceq
    rw [Finset.mem_erase, Finset.mem_filter] at hw₁ hw₂
    obtain ⟨hne₁, _, hedge₁, hlen₁⟩ := hw₁
    obtain ⟨hne₂, _, hedge₂, hlen₂⟩ := hw₂
    rcases hedge₁ with ⟨hc₁, hp₁⟩ | ⟨hlt₁, _, hmod₁⟩
    · exfalso
      exact hne₁ (eq_of_cyc_pos d (hc₁.symm.trans (cyc_g d x).symm) (by rw [pos_g, ← hp₁]))
    rcases hedge₂ with ⟨hc₂, hp₂⟩ | ⟨hlt₂, _, hmod₂⟩
    · exfalso
      exact hne₂ (eq_of_cyc_pos d (hc₂.symm.trans (cyc_g d x).symm) (by rw [pos_g, ← hp₂]))
    have hgcd₁ : Nat.gcd (cycLen d x) (cycLen d w₁) = L := by rw [hlen₁]; exact Nat.gcd_self L
    have hgcd₂ : Nat.gcd (cycLen d x) (cycLen d w₂) = L := by rw [hlen₂]; exact Nat.gcd_self L
    rw [hgcd₁, Nat.ModEq, Nat.mod_eq_of_lt (pos_lt d x),
      Nat.mod_eq_of_lt (hlen₁ ▸ pos_lt d w₁)] at hmod₁
    rw [hgcd₂, Nat.ModEq, Nat.mod_eq_of_lt (pos_lt d x),
      Nat.mod_eq_of_lt (hlen₂ ▸ pos_lt d w₂)] at hmod₂
    exact eq_of_cyc_pos d hceq (hmod₁.symm.trans hmod₂)
  · intro k' hk'
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hk'
    obtain ⟨hlt, hlen_k'⟩ := hk'
    have hpos_lt : pos d x < d.len k' := hlen_k' ▸ pos_lt d x
    let w : V := d.coord.symm ⟨k', ⟨pos d x, hpos_lt⟩⟩
    have hcw : cyc d w = k' := by rw [cyc_def]; dsimp only [w]; rw [d.coord.apply_symm_apply]
    have hpw : pos d w = pos d x := by rw [pos_def]; dsimp only [w]; rw [d.coord.apply_symm_apply]
    have hlen_w : cycLen d w = L := by rw [cycLen_def, hcw, hlen_k']
    refine ⟨w, Finset.mem_erase.mpr
      ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hlen_w⟩⟩, hcw⟩
    · intro heq
      have hc_eq : cyc d w = cyc d (g x) := congrArg (cyc d) heq
      rw [hcw, cyc_g] at hc_eq
      exact (ne_of_lt hlt) hc_eq.symm
    · right
      have hgcd : Nat.gcd (cycLen d x) (cycLen d w) = L := by rw [hlen_w]; exact Nat.gcd_self L
      refine ⟨hcw ▸ hlt, ?_, ?_⟩
      · rw [hgcd]; omega
      · rw [hgcd, hpw]

private theorem card_filter_edge_aut_eq {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) {E : V → V → Prop}
    (φ : Equiv.Perm V) (hedge : ∀ u w : V, E u w ↔ E (φ u) (φ w))
    (hlen : ∀ w : V, cycLen d (φ w) = cycLen d w) (v : V) (L : ℕ)
    [DecidablePred fun w : V ↦ E (φ v) w ∧ cycLen d w = L]
    [DecidablePred fun w : V ↦ E v w ∧ cycLen d w = L] :
    (Finset.univ.filter fun w : V ↦ E (φ v) w ∧ cycLen d w = L).card =
      (Finset.univ.filter fun w : V ↦ E v w ∧ cycLen d w = L).card := by
  refine Finset.card_bij (fun w _ ↦ φ.symm w) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw
    have hφsymm : φ (φ.symm w) = w := φ.apply_symm_apply w
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hedge v (φ.symm w)).mpr (by rw [hφsymm]; exact hw.2.1), ?_⟩
    have hlen_symm := hlen (φ.symm w)
    rw [hφsymm] at hlen_symm
    exact hlen_symm.symm.trans hw.2.2
  · intro w₁ _ w₂ _ h; exact φ.symm.injective h
  · intro w hw
    rw [Finset.mem_filter] at hw
    refine ⟨φ w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hedge v w).mp hw.2.1, ?_⟩,
      φ.symm_apply_apply w⟩
    exact (hlen w).trans hw.2.2

private theorem eq_of_card_upper_eq {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (htrans : ∀ {x y z}, x < y → R y z → R x z)
    (hwit : ∀ {x y}, x < y → ∃ c, R x c ∧ ¬ R y c ∧ (c = x ∨ c = y))
    (P : Fin n → Prop) [DecidablePred P] {a b : Fin n} (ha : P a) (hb : P b)
    (hcard : (Finset.univ.filter fun k' : Fin n ↦ R a k' ∧ P k').card =
      (Finset.univ.filter fun k' : Fin n ↦ R b k' ∧ P k').card) : a = b := by
  have hlt_card : ∀ {x y : Fin n}, x < y → P x → P y →
      (Finset.univ.filter fun k' : Fin n ↦ R y k' ∧ P k').card <
      (Finset.univ.filter fun k' : Fin n ↦ R x k' ∧ P k').card := by
    intro x y hxy hx hy
    obtain ⟨c, hxc, hyc, hc_eq⟩ := hwit hxy
    have hpc : P c := by rcases hc_eq with rfl | rfl <;> assumption
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun k' hk' ↦ by simp_all [htrans hxy], fun heq ↦ by
        have hmem : c ∈ Finset.univ.filter fun k' : Fin n ↦ R x k' ∧ P k' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc, hpc⟩
        rw [← heq, Finset.mem_filter] at hmem
        exact hyc hmem.2.1⟩)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ne_of_lt (hlt_card hlt ha hb) hcard.symm
  · exact ne_of_lt (hlt_card hgt hb ha) hcard

private theorem cyc_aut_eq_of_ge_two {V : Type*} [Fintype V]
    {g : Equiv.Perm V} (d : SortedCycleDecomp g) {E : V → V → Prop}
    (h_same_len_gear : ∀ x w : V, 2 ≤ cycLen d x → cycLen d w = cycLen d x →
      (E x w ↔ GearEdge d x w))
    (φ : Equiv.Perm V) (hedge : ∀ u w : V, E u w ↔ E (φ u) (φ w))
    (hlen : ∀ w : V, cycLen d (φ w) = cycLen d w) (v : V) (hv : 2 ≤ cycLen d v) :
    cyc d (φ v) = cyc d v := by
  classical
  have hv' : 2 ≤ cycLen d (φ v) := hlen v ▸ hv
  have hcard_E := card_filter_edge_aut_eq d φ hedge hlen v (cycLen d v)
  have hfilt₁ :
      (Finset.univ.filter fun w : V ↦ E (φ v) w ∧ cycLen d w = cycLen d v) =
      (Finset.univ.filter fun w : V ↦ GearEdge d (φ v) w ∧ cycLen d w = cycLen d (φ v)) := by
    refine Finset.filter_congr fun w _ ↦ ?_
    rw [← hlen v]
    exact and_congr_left fun hw ↦ h_same_len_gear (φ v) w hv' hw
  have hfilt₂ :
      (Finset.univ.filter fun w : V ↦ E v w ∧ cycLen d w = cycLen d v) =
      (Finset.univ.filter fun w : V ↦ GearEdge d v w ∧ cycLen d w = cycLen d v) :=
    Finset.filter_congr fun w _ ↦ and_congr_left fun hw ↦ h_same_len_gear v w hv hw
  rw [hfilt₁, hfilt₂, card_outSameLen d (φ v) hv', card_outSameLen d v hv, hlen v,
    add_right_inj] at hcard_E
  exact eq_of_card_upper_eq (· < ·) lt_trans (fun hxy ↦ ⟨_, hxy, lt_irrefl _, Or.inr rfl⟩)
    (fun k' ↦ d.len k' = cycLen d v) (hlen v) rfl hcard_E

private def cycleVert {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) (k : Fin d.numCycles) (i : ℕ) : V :=
  d.coord.symm ⟨k, ⟨i % d.len k, Nat.mod_lt i (d.len_pos k)⟩⟩

private theorem cyc_cycleVert {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) (k : Fin d.numCycles) (i : ℕ) :
    cyc d (cycleVert d k i) = k := by
  rw [cyc_def]; dsimp only [cycleVert]; rw [d.coord.apply_symm_apply]

private theorem pos_cycleVert {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) (k : Fin d.numCycles) (i : ℕ) :
    pos d (cycleVert d k i) = i % d.len k := by
  rw [pos_def]; dsimp only [cycleVert]; rw [d.coord.apply_symm_apply]

private theorem cycleVert_cyc_pos {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) (v : V) :
    cycleVert d (cyc d v) (pos d v) = v := by
  apply eq_of_cyc_pos d (cyc_cycleVert d _ _)
  rw [pos_cycleVert]
  exact Nat.mod_eq_of_lt (pos_lt d v)

private theorem pow_cycleVert {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) (k : Fin d.numCycles) (i r : ℕ) :
    (g ^ r) (cycleVert d k i) = cycleVert d k (i + r) := by
  apply eq_of_cyc_pos d
  · rw [cyc_pow, cyc_cycleVert, cyc_cycleVert]
  · rw [pos_pow, cycLen_def, cyc_cycleVert, pos_cycleVert, pos_cycleVert, Nat.mod_add_mod]

private theorem mem_zpowers_of_preserves_edge_and_cyc {V : Type*} [Fintype V]
    {g : Equiv.Perm V} (d : SortedCycleDecomp g) {E : V → V → Prop}
    (h_gear : ∀ u w : V, GearEdge d u w → E u w)
    (h_same : ∀ u w : V, E u w → cyc d u = cyc d w → (pos d u + 1) % cycLen d u = pos d w)
    (h_cross : ∀ u w : V, E u w → cyc d u < cyc d w →
      Nat.gcd (cycLen d u) (cycLen d w) ≠ 1 →
      pos d u ≡ pos d w [MOD Nat.gcd (cycLen d u) (cycLen d w)])
    (φ : Equiv.Perm V) (hedge : ∀ u w : V, E u w ↔ E (φ u) (φ w))
    (hcyc : ∀ v : V, cyc d (φ v) = cyc d v) :
    φ ∈ Subgroup.zpowers g := by
  let r (k : Fin d.numCycles) : ℕ := pos d (φ (cycleVert (V := V) d k 0))
  have hφ_vert : ∀ (k : Fin d.numCycles) (i : ℕ),
      φ (cycleVert (V := V) d k i) = cycleVert (V := V) d k (i + r k) := by
    intro k i
    induction i with
    | zero =>
      apply eq_of_cyc_pos d (by rw [hcyc, cyc_cycleVert, cyc_cycleVert])
      dsimp only [r]; rw [pos_cycleVert, zero_add]
      have hlt := pos_lt d (φ (cycleVert (V := V) d k 0))
      have hc0 : cycLen d (φ (cycleVert (V := V) d k 0)) = d.len k := by
        rw [cycLen_def, hcyc, cyc_cycleVert]
      exact (Nat.mod_eq_of_lt (hc0 ▸ hlt)).symm
    | succ i ih =>
      have hadj : GearEdge d (cycleVert (V := V) d k i) (cycleVert (V := V) d k (i + 1)) := by
        left
        refine ⟨by rw [cyc_cycleVert, cyc_cycleVert], ?_⟩
        simp only [cycLen_def, cyc_cycleVert, pos_cycleVert, Nat.mod_add_mod]
      have hadj' := (hedge _ _).mp (h_gear _ _ hadj)
      rw [ih] at hadj'
      have hc_same : cyc d (cycleVert (V := V) d k (i + r k)) =
          cyc d (φ (cycleVert (V := V) d k (i + 1))) := by
        rw [hcyc, cyc_cycleVert, cyc_cycleVert]
      have hp := h_same _ _ hadj' hc_same
      apply eq_of_cyc_pos d (hc_same.symm.trans (by rw [cyc_cycleVert, cyc_cycleVert]))
      rw [pos_cycleVert, ← hp, cycLen_def, cyc_cycleVert, pos_cycleVert, Nat.mod_add_mod,
        Nat.add_assoc, add_comm (r k) 1, ← Nat.add_assoc]
  have hcompat_r : ∀ k₁ k₂ : Fin d.numCycles,
      r k₁ ≡ r k₂ [MOD Nat.gcd (d.len k₁) (d.len k₂)] := by
    intro k₁ k₂
    by_cases hG1 : Nat.gcd (d.len k₁) (d.len k₂) = 1
    · rw [hG1]; exact Nat.modEq_one
    by_cases hk : k₁ = k₂
    · subst hk; exact Nat.ModEq.refl _
    have horient : ∀ a b : Fin d.numCycles, a < b → Nat.gcd (d.len a) (d.len b) ≠ 1 →
        r a ≡ r b [MOD Nat.gcd (d.len a) (d.len b)] := by
      intro a b hab hGab
      have he0 : GearEdge d (cycleVert (V := V) d a 0) (cycleVert (V := V) d b 0) := by
        right
        refine ⟨by rw [cyc_cycleVert, cyc_cycleVert]; exact hab,
          by simpa [cycLen_def, cyc_cycleVert] using hGab, ?_⟩
        simp only [cycLen_def, cyc_cycleVert, pos_cycleVert]; exact Nat.ModEq.refl 0
      have he1 := (hedge _ _).mp (h_gear _ _ he0)
      have hφa : φ (cycleVert (V := V) d a 0) = cycleVert (V := V) d a (r a) := by
        simpa using hφ_vert a 0
      have hφb : φ (cycleVert (V := V) d b 0) = cycleVert (V := V) d b (r b) := by
        simpa using hφ_vert b 0
      rw [hφa, hφb] at he1
      have hmod := h_cross _ _ he1 (by rw [cyc_cycleVert, cyc_cycleVert]; exact hab)
        (by simpa [cycLen_def, cyc_cycleVert] using hGab)
      rw [cycLen_def, cycLen_def, cyc_cycleVert, cyc_cycleVert,
        pos_cycleVert, pos_cycleVert] at hmod
      exact ((Nat.mod_modEq _ _).of_dvd (Nat.gcd_dvd_left _ _)).symm.trans
        (hmod.trans ((Nat.mod_modEq _ _).of_dvd (Nat.gcd_dvd_right _ _)))
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · exact horient k₁ k₂ hlt hG1
    · rw [Nat.gcd_comm]; exact (horient k₂ k₁ hgt (by simpa [Nat.gcd_comm] using hG1)).symm
  obtain ⟨R, hR⟩ := exists_forall_modEq_list (List.ofFn d.len) (List.ofFn r) (by simp)
    (fun i j hi hj ↦ by
      simp only [List.length_ofFn] at hi hj
      simpa using hcompat_r ⟨i, hi⟩ ⟨j, hj⟩)
  refine ⟨(R : ℤ), ?_⟩
  change g ^ (R : ℤ) = φ
  rw [zpow_natCast]
  ext v
  let k := cyc d v
  let i := pos d v
  have hv : v = cycleVert (V := V) d k i := (cycleVert_cyc_pos d v).symm
  have hRk : R ≡ r k [MOD d.len k] := by simpa using hR k.1 (by simp)
  calc (g ^ R) v = (g ^ R) (cycleVert (V := V) d k i) := by rw [hv]
    _ = cycleVert (V := V) d k (i + R) := pow_cycleVert d k i R
    _ = cycleVert (V := V) d k (i + r k) := by
        apply eq_of_cyc_pos d (by simp [cyc_cycleVert])
        simp only [pos_cycleVert]; exact Nat.ModEq.add_left i hRk
    _ = φ (cycleVert (V := V) d k i) := (hφ_vert k i).symm
    _ = φ v := by rw [← hv]

end WalkAndCRT

/-! ### 2. Sharp characterization of `Aut₀(Q(g))` -/

section GearQuiverCharacterization

private theorem gearEdge_same_cyc {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) (u w : V) (h : GearEdge d u w) (hc : cyc d u = cyc d w) :
    (pos d u + 1) % cycLen d u = pos d w := by
  rcases h with ⟨_, hp⟩ | ⟨hlt, _, _⟩
  · exact hp
  · exact absurd hc (ne_of_lt hlt)

private theorem gearEdge_cross_modEq {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) (u w : V) (h : GearEdge d u w) (hlt : cyc d u < cyc d w) :
    pos d u ≡ pos d w [MOD Nat.gcd (cycLen d u) (cycLen d w)] := by
  rcases h with ⟨hc, _⟩ | ⟨_, _, hmod⟩
  · exact absurd hc (ne_of_lt hlt)
  · exact hmod

/-- Sharp characterization of when `Aut₀(Q(g))` equals `⟨g⟩`: this holds if and only if `g` has
at most one fixed point. -/
theorem quiverAut₀_gearQuiver_eq_zpowers_iff {V : Type*} [Fintype V] [DecidableEq V]
    {g : Equiv.Perm V} (d : SortedCycleDecomp g) :
    QuiverAut₀ (GearVertex d) = Subgroup.zpowers g ↔
      (Finset.univ.filter fun v : V ↦ g v = v).card ≤ 1 := by
  constructor
  · intro heq
    by_contra hgt
    rw [not_le, Finset.one_lt_card] at hgt
    obtain ⟨u, hu, w, hw, huw⟩ := hgt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    have hlu : cycLen d u = 1 := (fixed_iff_cycLen_eq_one d u).mp hu
    have hlw : cycLen d w = 1 := (fixed_iff_cycLen_eq_one d w).mp hw
    let τ : Equiv.Perm (GearVertex d) := Equiv.swap u w
    have hτ_not_zpow : τ ∉ Subgroup.zpowers g := by
      rintro ⟨k, hk⟩
      have hpow : ∀ n : ℕ, (g ^ n) u = u := fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ, Equiv.Perm.mul_apply, hu, ih]
      have hginv : g⁻¹ u = u := g.injective (by simp [hu])
      have hinv : ∀ n : ℕ, (g⁻¹ ^ n) u = u := fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ, Equiv.Perm.mul_apply, hginv, ih]
      have hfix_u : (g ^ k) u = u := by
        cases k with
        | ofNat n => simpa using hpow n
        | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact hinv (n + 1)
      have hτu : τ u = u :=
        (congrArg (fun f : Equiv.Perm (GearVertex d) ↦ f u) hk.symm).trans hfix_u
      exact huw ((Equiv.swap_apply_left u w).symm.trans hτu).symm
    have hτ_aut : τ ∈ QuiverAut₀ (GearVertex d) := by
      rw [mem_quiverAut₀_gearVertex_iff]
      intro x y
      change GearEdge d x y ↔ GearEdge d (Equiv.swap u w x) (Equiv.swap u w y)
      by_cases hxu : x = u <;> by_cases hxw : x = w <;>
        by_cases hyu : y = u <;> by_cases hyw : y = w <;>
        simp [hxu, hxw, hyu, hyw, Equiv.swap_apply_of_ne_of_ne,
          gearEdge_out_of_cycLen_one d hlu, gearEdge_in_of_cycLen_one d hlu,
          gearEdge_out_of_cycLen_one d hlw, gearEdge_in_of_cycLen_one d hlw, huw.symm]
    rw [heq] at hτ_aut
    exact hτ_not_zpow hτ_aut
  · intro hfix
    apply le_antisymm _ (zpowers_le_quiverAut₀_gearQuiver d)
    rintro (φ : Equiv.Perm (GearVertex d)) hφ
    have hedge := (mem_quiverAut₀_gearVertex_iff d φ).mp hφ
    have hlen := cycLen_aut_eq_of_edge d (fun _ _ h ↦ h) (fun _ _ h ↦ gearEdge_cyc_le d h)
      (gearEdge_same_cyc d) φ hedge
    have hcyc : ∀ v : V, cyc d (φ v) = cyc d v := by
      intro v
      by_cases h1 : cycLen d v = 1
      · have hgv : g v = v := (fixed_iff_cycLen_eq_one d v).mpr h1
        have hgφv : g (φ v) = φ v := (fixed_iff_cycLen_eq_one d (φ v)).mpr ((hlen v).trans h1)
        have heq := Finset.card_le_one.mp hfix (φ v)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgφv⟩) v
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgv⟩)
        exact congrArg (cyc d) heq
      · have hge2 : 2 ≤ cycLen d v := by have := cycLen_pos d v; omega
        exact cyc_aut_eq_of_ge_two d (fun _ _ _ _ ↦ Iff.rfl) φ hedge hlen v hge2
    exact mem_zpowers_of_preserves_edge_and_cyc d (fun _ _ h ↦ h) (gearEdge_same_cyc d)
      (fun u w h hlt _ ↦ gearEdge_cross_modEq d u w h hlt) φ hedge hcyc

/-- Sharp characterization of when the graph shuffle of `Q(g)` equals the `⟨g⟩`-cyclic group
shuffle: this holds if and only if `g` has at most one fixed point. -/
theorem graphShufflePMF_gearQuiver_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    {g : Equiv.Perm V} (d : SortedCycleDecomp g) :
    graphShufflePMF (GearVertex d) = cyclicGroupShufflePMF g ↔
      (Finset.univ.filter fun v : V ↦ g v = v).card ≤ 1 := by
  constructor
  · intro h
    have hsupp : (uniformSubgroupPMF (QuiverAut₀ (GearVertex d))).support =
        (uniformSubgroupPMF (Subgroup.zpowers g)).support := congrArg PMF.support h
    rw [support_uniformSubgroupPMF, support_uniformSubgroupPMF] at hsupp
    have hsub : QuiverAut₀ (GearVertex d) = Subgroup.zpowers g := SetLike.ext' hsupp
    exact (quiverAut₀_gearQuiver_eq_zpowers_iff d).mp hsub
  · intro h
    have hsub : QuiverAut₀ (GearVertex d) = Subgroup.zpowers g :=
      (quiverAut₀_gearQuiver_eq_zpowers_iff d).mpr h
    change uniformSubgroupPMF (QuiverAut₀ (GearVertex d)) =
      uniformSubgroupPMF (Subgroup.zpowers g)
    congr 1

end GearQuiverCharacterization

/-! ### 3. Fixed-point-repaired gear graph `Q'(g)` and unconditional realization -/

section RepairedGearGraph

/-- Vertex type of the fixed-point-repaired gear graph `Q'(g)` associated with a sorted cycle
decomposition `d`. -/
def RepairedGearVertex {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (_d : SortedCycleDecomp g) : Type _ :=
  V

instance instFintypeRepairedGearVertex {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) : Fintype (RepairedGearVertex d) :=
  inferInstanceAs (Fintype V)

instance instDecidableEqRepairedGearVertex {V : Type*} [Fintype V] [DecidableEq V]
    {g : Equiv.Perm V} (d : SortedCycleDecomp g) : DecidableEq (RepairedGearVertex d) :=
  inferInstanceAs (DecidableEq V)

/-- Directed edge relation of the repaired gear graph `Q'(g)`: all edges of `Q(g)` together with
a transitive tournament on fixed points `u → w` whenever `cycLen d u = 1`, `cycLen d w = 1`, and
`cyc d u < cyc d w`. -/
def RepairedGearEdge {V : Type*} [Fintype V] {g : Equiv.Perm V} (d : SortedCycleDecomp g)
    (u w : RepairedGearVertex d) : Prop :=
  GearEdge d u w ∨ (cycLen d u = 1 ∧ cycLen d w = 1 ∧ cyc d u < cyc d w)

instance instDecidableRelRepairedGearEdge {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) : DecidableRel (RepairedGearEdge d) := fun u w ↦ by
  let u' : GearVertex d := u
  let w' : GearVertex d := w
  change Decidable (GearEdge d u' w' ∨ (cycLen d u = 1 ∧ cycLen d w = 1 ∧ cyc d u < cyc d w))
  infer_instance

/-- Quiver structure on `RepairedGearVertex d` with `PLift (RepairedGearEdge d u w)` as
morphisms `u ⟶ w`. -/
instance instQuiverRepairedGearVertex {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) : Quiver (RepairedGearVertex d) where
  Hom u w := PLift (RepairedGearEdge d u w)

instance instFintypeRepairedGearHom {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) (u w : RepairedGearVertex d) : Fintype (u ⟶ w) :=
  Fintype.ofEquiv { _x : Unit // RepairedGearEdge d u w }
    { toFun := fun h ↦ ⟨h.2⟩
      invFun := fun h ↦ ⟨(), h.down⟩
      left_inv := fun ⟨(), _⟩ ↦ rfl
      right_inv := fun ⟨_⟩ ↦ rfl }

theorem card_repairedGearHom_eq_iff {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) (u₁ w₁ u₂ w₂ : RepairedGearVertex d) :
    Fintype.card (u₁ ⟶ w₁) = Fintype.card (u₂ ⟶ w₂) ↔
      (RepairedGearEdge d u₁ w₁ ↔ RepairedGearEdge d u₂ w₂) := by
  rw [Fintype.card_eq]
  exact ⟨fun ⟨e⟩ ↦ ⟨fun p ↦ (e ⟨p⟩).down, fun p ↦ (e.symm ⟨p⟩).down⟩,
    fun h ↦ ⟨⟨fun ⟨p⟩ ↦ ⟨h.mp p⟩, fun ⟨p⟩ ↦ ⟨h.mpr p⟩, fun ⟨_⟩ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩⟩⟩

theorem mem_quiverAut₀_repairedGearVertex_iff {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) (φ : Equiv.Perm (RepairedGearVertex d)) :
    φ ∈ QuiverAut₀ (RepairedGearVertex d) ↔
      ∀ u w : V, RepairedGearEdge d u w ↔ RepairedGearEdge d (φ u) (φ w) := by
  rw [mem_quiverAut₀_iff_card]
  exact forall₂_congr fun u w ↦ card_repairedGearHom_eq_iff d u w (φ u) (φ w)

private def permToRepairedGear {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (_d : SortedCycleDecomp g) (φ : Equiv.Perm V) : Equiv.Perm (RepairedGearVertex _d) :=
  φ

/-- For every permutation `g` and every sorted cycle decomposition `d`, the cyclic group `⟨g⟩`
embeds in the vertex automorphism group `Aut₀(Q'(g))`. -/
theorem zpowers_le_quiverAut₀_repairedGearQuiver {V : Type*} [Fintype V]
    {g : Equiv.Perm V} (d : SortedCycleDecomp g) :
    Subgroup.zpowers g ≤ QuiverAut₀ (RepairedGearVertex d) := by
  have hmem_g : permToRepairedGear d g ∈ QuiverAut₀ (RepairedGearVertex d) := by
    rw [mem_quiverAut₀_repairedGearVertex_iff]
    intro u w
    change RepairedGearEdge d u w ↔ RepairedGearEdge d (g u) (g w)
    simp only [RepairedGearEdge, cycLen_def, cyc_g]
    exact (or_congr (gearEdge_g_iff d u w) Iff.rfl).symm
  rintro _ ⟨k, rfl⟩
  exact Subgroup.zpow_mem (QuiverAut₀ (RepairedGearVertex d)) hmem_g k

private theorem repairedGearEdge_cyc_le {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) (u w : V) (h : RepairedGearEdge d u w) : cyc d u ≤ cyc d w :=
  h.elim (gearEdge_cyc_le d) (fun ⟨_, _, hlt⟩ ↦ le_of_lt hlt)

private theorem repairedGearEdge_same_cyc {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) (u w : V) (h : RepairedGearEdge d u w) (hc : cyc d u = cyc d w) :
    (pos d u + 1) % cycLen d u = pos d w :=
  h.elim (fun hgear ↦ gearEdge_same_cyc d u w hgear hc)
    (fun ⟨_, _, hlt⟩ ↦ absurd hc (ne_of_lt hlt))

private theorem repairedGearEdge_cross_modEq {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) (u w : V) (h : RepairedGearEdge d u w) (hlt : cyc d u < cyc d w)
    (hgcd : Nat.gcd (cycLen d u) (cycLen d w) ≠ 1) :
    pos d u ≡ pos d w [MOD Nat.gcd (cycLen d u) (cycLen d w)] := by
  rcases h with hgear | ⟨hu1, hw1, _⟩
  · exact gearEdge_cross_modEq d u w hgear hlt
  · simp [hu1, hw1] at hgcd

private theorem cyc_aut_eq_of_cycLen_one {V : Type*} [Fintype V]
    {g : Equiv.Perm V} (d : SortedCycleDecomp g) (φ : Equiv.Perm V)
    (hedge : ∀ u w : V, RepairedGearEdge d u w ↔ RepairedGearEdge d (φ u) (φ w))
    (hlen : ∀ w : V, cycLen d (φ w) = cycLen d w) (v : V) (hv : cycLen d v = 1) :
    cyc d (φ v) = cyc d v := by
  classical
  have card_outFixed : ∀ x : V, cycLen d x = 1 →
      (Finset.univ.filter fun w : V ↦ RepairedGearEdge d x w ∧ cycLen d w = 1).card =
        (Finset.univ.filter fun k' : Fin d.numCycles ↦ cyc d x ≤ k' ∧ d.len k' = 1).card := by
    intro x hx
    refine Finset.card_bij (fun w _ ↦ cyc d w) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, repairedGearEdge_cyc_le d x w hw.2.1, hw.2.2⟩
    · intro w₁ hw₁ w₂ hw₂ hceq
      rw [Finset.mem_filter] at hw₁ hw₂
      have hp₁ : pos d w₁ = 0 := by have := pos_lt d w₁; rw [hw₁.2.2] at this; omega
      have hp₂ : pos d w₂ = 0 := by have := pos_lt d w₂; rw [hw₂.2.2] at this; omega
      exact eq_of_cyc_pos d hceq (hp₁.trans hp₂.symm)
    · intro k' hk'
      obtain ⟨_, hle, hk'_len⟩ := Finset.mem_filter.mp hk'
      let w : V := d.coord.symm ⟨k', ⟨0, hk'_len ▸ Nat.zero_lt_one⟩⟩
      have hcw : cyc d w = k' := by rw [cyc_def]; dsimp only [w]; rw [d.coord.apply_symm_apply]
      have hpw : pos d w = 0 := by rw [pos_def]; dsimp only [w]; rw [d.coord.apply_symm_apply]
      have hlw : cycLen d w = 1 := by rw [cycLen_def, hcw, hk'_len]
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hlw⟩, hcw⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inr ⟨hx, hlw, hcw ▸ hlt⟩
      · have hpx : pos d x = 0 := by have := pos_lt d x; rw [hx] at this; omega
        exact Or.inl ((gearEdge_out_of_cycLen_one d hx w).mpr
          (eq_of_cyc_pos d (hcw.trans heq.symm) (hpw.trans hpx.symm)))
  have hcard_E := card_filter_edge_aut_eq d φ hedge hlen v 1
  rw [card_outFixed (φ v) ((hlen v).trans hv), card_outFixed v hv] at hcard_E
  exact eq_of_card_upper_eq (· ≤ ·) (fun h ↦ le_trans (le_of_lt h))
    (fun hxy ↦ ⟨_, le_rfl, not_le_of_gt hxy, Or.inl rfl⟩)
    (fun k' ↦ d.len k' = 1) ((hlen v).trans hv) hv hcard_E

/-- Unconditional characterization of `Aut₀(Q'(g))`: for every finite permutation `g` and every
sorted cycle decomposition `d`, `Aut₀(Q'(g)) = ⟨g⟩` without any fixed-point restriction. -/
theorem quiverAut₀_repairedGearQuiver_eq_zpowers {V : Type*} [Fintype V]
    {g : Equiv.Perm V} (d : SortedCycleDecomp g) :
    QuiverAut₀ (RepairedGearVertex d) = Subgroup.zpowers g := by
  apply le_antisymm _ (zpowers_le_quiverAut₀_repairedGearQuiver d)
  rintro (φ : Equiv.Perm (RepairedGearVertex d)) hφ
  have hedge := (mem_quiverAut₀_repairedGearVertex_iff d φ).mp hφ
  have hlen := cycLen_aut_eq_of_edge d (fun _ _ h ↦ Or.inl h) (repairedGearEdge_cyc_le d)
    (repairedGearEdge_same_cyc d) φ hedge
  have hcyc : ∀ v : V, cyc d (φ v) = cyc d v := by
    intro v
    by_cases h1 : cycLen d v = 1
    · exact cyc_aut_eq_of_cycLen_one d φ hedge hlen v h1
    · have hge2 : 2 ≤ cycLen d v := by have := cycLen_pos d v; omega
      have hsame_len : ∀ x w : V, 2 ≤ cycLen d x → cycLen d w = cycLen d x →
          (RepairedGearEdge d x w ↔ GearEdge d x w) := fun x w hx _ ↦
        ⟨fun h ↦ h.elim id (fun h' ↦ by omega), Or.inl⟩
      exact cyc_aut_eq_of_ge_two d hsame_len φ hedge hlen v hge2
  exact mem_zpowers_of_preserves_edge_and_cyc d (fun _ _ h ↦ Or.inl h)
    (repairedGearEdge_same_cyc d) (repairedGearEdge_cross_modEq d) φ hedge hcyc

/-- Unconditional graph shuffle realization: for every finite permutation `g` and every sorted
cycle decomposition `d`, the graph shuffle of `Q'(g)` equals `cyclicGroupShufflePMF g`. -/
theorem graphShufflePMF_repairedGearQuiver_eq {V : Type*} [Fintype V]
    {g : Equiv.Perm V} (d : SortedCycleDecomp g) :
    graphShufflePMF (RepairedGearVertex d) = cyclicGroupShufflePMF g := by
  have hf : (instFintypeRepairedGearVertex d : Fintype V) = ‹Fintype V› := Subsingleton.elim _ _
  have haut : (QuiverAut₀ (RepairedGearVertex d) : Subgroup (Equiv.Perm V)) =
      Subgroup.zpowers g := quiverAut₀_repairedGearQuiver_eq_zpowers d
  change @uniformSubgroupPMF V (instFintypeRepairedGearVertex d)
    (QuiverAut₀ (RepairedGearVertex d)) = uniformSubgroupPMF (Subgroup.zpowers g)
  rw [hf, haut]

/-- Every cyclic group shuffle is a graph shuffle associated with some directed graph. -/
theorem exists_quiver_graphShufflePMF_eq_cyclicGroupShufflePMF
    {V : Type*} [Fintype V] (g : Equiv.Perm V) :
    ∃ (_ : Quiver V), graphShufflePMF V = cyclicGroupShufflePMF g := by
  obtain ⟨d⟩ := nonempty_sortedCycleDecomp g
  let q : Quiver V := { Hom := fun u w ↦ ULift (PLift (RepairedGearEdge d u w)) }
  refine ⟨q, ?_⟩
  have hmem : ∀ φ : Equiv.Perm V,
      φ ∈ @QuiverAut₀ V q ↔
        permToRepairedGear d φ ∈ QuiverAut₀ (RepairedGearVertex d) := by
    intro φ
    rw [@mem_quiverAut₀_iff_homEquiv V q φ,
      @mem_quiverAut₀_iff_homEquiv (RepairedGearVertex d) _ (permToRepairedGear d φ)]
    exact forall₂_congr fun u w ↦
      ⟨fun ⟨e⟩ ↦ ⟨Equiv.ulift.symm.trans (e.trans Equiv.ulift)⟩,
       fun ⟨e⟩ ↦ ⟨Equiv.ulift.trans (e.trans Equiv.ulift.symm)⟩⟩
  have haut : @QuiverAut₀ V q = Subgroup.zpowers g := by
    ext φ; rw [hmem φ, quiverAut₀_repairedGearQuiver_eq_zpowers d]; rfl
  change uniformSubgroupPMF (@QuiverAut₀ V q) = uniformSubgroupPMF (Subgroup.zpowers g)
  rw [haut]

/-- Every cyclic group shuffle is a graph shuffle associated with some finite-edge directed
graph in `Quiver.{1} V`. -/
theorem exists_finiteQuiver_graphShufflePMF_eq_cyclicGroupShufflePMF
    {V : Type*} [Fintype V] (g : Equiv.Perm V) :
    ∃ (q : Quiver.{1} V) (_ : ∀ u v : V, Fintype (u ⟶ v)),
      @graphShufflePMF V q _ = cyclicGroupShufflePMF g := by
  obtain ⟨d⟩ := nonempty_sortedCycleDecomp g
  let q : Quiver.{1} V := { Hom := fun u w ↦ ULift.{1, 0} (PLift (RepairedGearEdge d u w)) }
  refine ⟨q, fun u v ↦ @ULift.fintype _ (instFintypeRepairedGearHom d u v), ?_⟩
  have hmem : ∀ φ : Equiv.Perm V,
      φ ∈ @QuiverAut₀ V q ↔
        permToRepairedGear d φ ∈ QuiverAut₀ (RepairedGearVertex d) := by
    intro φ
    rw [@mem_quiverAut₀_iff_homEquiv V q φ,
      @mem_quiverAut₀_iff_homEquiv (RepairedGearVertex d) _ (permToRepairedGear d φ)]
    exact forall₂_congr fun u w ↦
      ⟨fun ⟨e⟩ ↦ ⟨Equiv.ulift.symm.trans (e.trans Equiv.ulift)⟩,
       fun ⟨e⟩ ↦ ⟨Equiv.ulift.trans (e.trans Equiv.ulift.symm)⟩⟩
  have haut : @QuiverAut₀ V q = Subgroup.zpowers g := by
    ext φ; rw [hmem φ, quiverAut₀_repairedGearQuiver_eq_zpowers d]; rfl
  change uniformSubgroupPMF (@QuiverAut₀ V q) = uniformSubgroupPMF (Subgroup.zpowers g)
  rw [haut]

end RepairedGearGraph

end Papers.arxiv_2205_04774
