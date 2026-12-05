module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Aracena, Florian Bridoux, Luis Gómez,
   Lilian Salinas, "Complexity of limit cycles with block-sequential update schedules in
   conjunctive networks", arXiv:2203.11361, https://arxiv.org/abs/2203.11361. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11361.DigraphTheory
import Mathlib.Data.Finset.Card

/-!
# Parallel Dynamics of Conjunctive Boolean Networks

Formalization of the orbit, cycle, non-trivial SCC, and local-period structure from Section 3 of
`arXiv:2203.11361`:

## Main results

* `Papers.arxiv_2203_11361.conjunctiveFun_iterate_eq_false`: exact walk-propagation semantics
  for iterates `(conjunctiveFun D)^[t]`.
* `Papers.arxiv_2203_11361.prop_cycle_in_orbit`: Proposition `prop:cycle_in_orbit` (constant
  zero count, circular right shift, and period dividing cycle length along every closed walk).
* `Papers.arxiv_2203_11361.prop_ntscc_en0` – `prop_ntscc_en9`: all ten items of Proposition
  `prop:ntscc` for non-trivial strongly connected components.
* `Papers.arxiv_2203_11361.lemma_local_period`: Lemma `lem:local_period` (`k = lcm(t_1, …, t_m)`
  over non-trivial SCCs).
-/

public section

namespace Papers.arxiv_2203_11361

/-! ### Walk-propagation semantics and basic remarks -/

/-- Remark (`main.tex:419`): the all-`true` configuration is always a fixed point of any
conjunctive Boolean network. -/
theorem conjunctiveFun_all_true {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    conjunctiveFun D (fun _ => true) = fun _ => true := by
  funext v
  simp

theorem walkLen_succ_right {V : Type*} {R : V → V → Prop} {u v : V} {k : ℕ} :
    WalkLen R u v (k + 1) ↔ ∃ w : V, WalkLen R u w k ∧ R w v := by
  constructor
  · intro hw
    induction k generalizing u with
    | zero =>
      cases hw with
      | cons h1 h2 =>
        cases h2
        exact ⟨u, .nil u, h1⟩
    | succ k ih =>
      cases hw with
      | cons h1 h2 =>
        obtain ⟨w, hw1, hw2⟩ := ih h2
        exact ⟨w, .cons h1 hw1, hw2⟩
  · rintro ⟨w, hw1, hw2⟩
    exact hw1.snoc hw2

/-- Exact walk semantics for iterates of a conjunctive function: `(f^[t] x) v = false` iff some
vertex `u` with `x u = false` reaches `v` by a directed walk of length `t`. -/
theorem conjunctiveFun_iterate_eq_false {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] (x : V → Bool) (t : ℕ) (v : V) :
    ((conjunctiveFun D)^[t] x) v = false ↔ ∃ u : V, WalkLen D.Adj u v t ∧ x u = false := by
  induction t generalizing v with
  | zero =>
    constructor
    · intro h; exact ⟨v, .nil v, h⟩
    · rintro ⟨u, hu, hxu⟩; cases hu; exact hxu
  | succ t ih =>
    rw [Function.iterate_succ_apply', conjunctiveFun_eq_false]
    constructor
    · rintro ⟨w, hwv, hfw⟩
      obtain ⟨u, huw, hxu⟩ := (ih w).mp hfw
      exact ⟨u, huw.snoc hwv, hxu⟩
    · rintro ⟨u, huv, hxu⟩
      obtain ⟨w, huw, hwv⟩ := walkLen_succ_right.mp huv
      exact ⟨w, hwv, (ih w).mpr ⟨u, huw, hxu⟩⟩

theorem conjunctiveFun_iterate_eq_true {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] (x : V → Bool) (t : ℕ) (v : V) :
    ((conjunctiveFun D)^[t] x) v = true ↔ ∀ u : V, WalkLen D.Adj u v t → x u = true := by
  constructor
  · intro ht u huv
    cases hxu : x u with
    | true => rfl
    | false =>
      have hf := (conjunctiveFun_iterate_eq_false D x t v).mpr ⟨u, huv, hxu⟩
      simp [ht] at hf
  · intro h
    cases hft : ((conjunctiveFun D)^[t] x) v with
    | true => rfl
    | false =>
      obtain ⟨u, huv, hxu⟩ := (conjunctiveFun_iterate_eq_false D x t v).mp hft
      have := h u huv
      simp [hxu] at this

/-! ### Periodic-point and minimal-period utilities -/

theorem mem_periodicSet_iff {α : Type*} {f : α → α} {x : α} :
    x ∈ periodicSet f ↔ ∃ k > 0, f^[k] x = x :=
  Iff.rfl

theorem mem_periodicSet_of_mem_limitCycleSet {α : Type*} {f : α → α} {k : ℕ} {x : α}
    (hx : x ∈ limitCycleSet f k) : x ∈ periodicSet f := by
  obtain ⟨hk, hfk, -⟩ := mem_limitCycleSet_iff.mp hx
  exact ⟨k, hk, hfk⟩

theorem periodicSet_iterate {α : Type*} {f : α → α} {x : α} (hx : x ∈ periodicSet f) (t : ℕ) :
    f^[t] x ∈ periodicSet f := by
  obtain ⟨k, hk, hfk⟩ := hx
  refine ⟨k, hk, ?_⟩
  change f^[k] (f^[t] x) = f^[t] x
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hfk]

private theorem iterate_add_of_iterate_eq {α : Type*} {f : α → α} {x : α} {k : ℕ}
    (hfk : f^[k] x = x) (t : ℕ) : f^[t + k] x = f^[t] x := by
  rw [Function.iterate_add_apply, hfk]

theorem iterate_mul_of_iterate_eq {α : Type*} {f : α → α} {x : α} {k : ℕ}
    (hfk : f^[k] x = x) (m : ℕ) : f^[m * k] x = x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, hfk, ih]

theorem iterate_mod_of_iterate_eq {α : Type*} {f : α → α} {x : α} {k : ℕ}
    (hfk : f^[k] x = x) (t : ℕ) : f^[t] x = f^[t % k] x := by
  conv_lhs => rw [← Nat.mod_add_div t k, Nat.mul_comm, Function.iterate_add_apply,
    iterate_mul_of_iterate_eq hfk]

theorem coordMinimalPeriod_spec {V : Type*} {f : (V → Bool) → (V → Bool)} {x : V → Bool}
    (hx : x ∈ periodicSet f) (u : V) :
    0 < coordMinimalPeriod f x u ∧
      (∀ t : ℕ, f^[t + coordMinimalPeriod f x u] x u = f^[t] x u) ∧
      (∀ m : ℕ, (∀ t : ℕ, f^[t + m] x u = f^[t] x u) → coordMinimalPeriod f x u ∣ m) := by
  obtain ⟨k, hk, hfk⟩ := hx
  have hex : ∃ ℓ > 0, ∀ t, f^[t + ℓ] x u = f^[t] x u :=
    ⟨k, hk, fun t => congrFun (iterate_add_of_iterate_eq hfk t) u⟩
  obtain ⟨hpos, hper⟩ := coordMinimalPeriod_pos_and_per hex
  refine ⟨hpos, hper, fun m hm => ?_⟩
  have hmod_per : ∀ t : ℕ, f^[t + m % coordMinimalPeriod f x u] x u = f^[t] x u := by
    intro t
    have hmul : ∀ q : ℕ, ∀ s : ℕ,
        f^[s + q * coordMinimalPeriod f x u] x u = f^[s] x u := by
      intro q
      induction q with
      | zero => intro s; simp
      | succ q ih =>
        intro s
        rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
    have h1 := hmul (m / coordMinimalPeriod f x u) (t + m % coordMinimalPeriod f x u)
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mod_add_div, hm] at h1
    exact h1.symm
  by_contra hdvd
  have hlt : m % coordMinimalPeriod f x u < coordMinimalPeriod f x u := Nat.mod_lt m hpos
  have hpos' : 0 < m % coordMinimalPeriod f x u :=
    Nat.pos_of_ne_zero (fun h => hdvd (Nat.dvd_of_mod_eq_zero h))
  have hle := coordMinimalPeriod_le_of_per hpos' hmod_per
  omega

theorem coordMinimalPeriod_eq_of_shift {V : Type*} {f : (V → Bool) → (V → Bool)} {x : V → Bool}
    (hx : x ∈ periodicSet f) {u v : V} (hshift : ∀ t : ℕ, f^[t + 1] x v = f^[t] x u) :
    coordMinimalPeriod f x v = coordMinimalPeriod f x u := by
  obtain ⟨k, hk, hfk⟩ := hx
  have hiff : ∀ m : ℕ, (∀ t, f^[t + m] x u = f^[t] x u) ↔ (∀ t, f^[t + m] x v = f^[t] x v) := by
    intro m
    constructor
    · intro hu t
      have h1 : f^[t + m + k] x v = f^[t + m] x v :=
        congrFun (iterate_add_of_iterate_eq hfk (t + m)) v
      have h2 : f^[t + k] x v = f^[t] x v :=
        congrFun (iterate_add_of_iterate_eq hfk t) v
      rw [← h1, ← h2]
      have heq1 : t + m + k = (t + k - 1) + m + 1 := by omega
      have heq2 : t + k = (t + k - 1) + 1 := by omega
      rw [heq1, hshift, hu, ← hshift, ← heq2]
    · intro hv t
      rw [← hshift (t + m), ← hshift t, show t + m + 1 = (t + 1) + m by omega, hv]
  obtain ⟨-, hper_u, hdvd_u⟩ := coordMinimalPeriod_spec ⟨k, hk, hfk⟩ u
  obtain ⟨-, hper_v, hdvd_v⟩ := coordMinimalPeriod_spec ⟨k, hk, hfk⟩ v
  exact Nat.dvd_antisymm (hdvd_v _ ((hiff _).mp hper_u)) (hdvd_u _ ((hiff _).mpr hper_v))

theorem periodicTrace_eq_circRightShift {V : Type*} {f : (V → Bool) → (V → Bool)} {x : V → Bool}
    (hx : x ∈ periodicSet f) {u v : V} (hshift : ∀ t : ℕ, f^[t + 1] x v = f^[t] x u) :
    periodicTrace f x v = circRightShift (periodicTrace f x u) := by
  have hlen_eq := coordMinimalPeriod_eq_of_shift hx hshift
  obtain ⟨hpos_u, -, -⟩ := coordMinimalPeriod_spec hx u
  obtain ⟨hpos_v, hper_v, -⟩ := coordMinimalPeriod_spec hx v
  apply List.ext_getElem
  · rw [periodicTrace_length, circRightShift_length, periodicTrace_length, hlen_eq]
  · intro i hi1 _
    rw [periodicTrace_length] at hi1
    rw [circRightShift_getElem (by rw [periodicTrace_length]; omega)]
    rw [periodicTrace_getElem, periodicTrace_getElem, periodicTrace_length]
    cases i with
    | zero =>
      simp only [Nat.zero_add]
      have hmod : (coordMinimalPeriod f x u - 1) % coordMinimalPeriod f x u =
          coordMinimalPeriod f x u - 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have h0 : f^[0] x v = f^[coordMinimalPeriod f x u] x v := by
        rw [← hlen_eq]; simpa using (hper_v 0).symm
      rw [h0]
      have hstep : coordMinimalPeriod f x u = (coordMinimalPeriod f x u - 1) + 1 := by omega
      conv_lhs => rw [hstep]
      rw [hshift]
    | succ j =>
      have hmod : (j + 1 + coordMinimalPeriod f x u - 1) % coordMinimalPeriod f x u = j := by
        rw [show j + 1 + coordMinimalPeriod f x u - 1 = j + coordMinimalPeriod f x u by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, hshift]

theorem subsetMinimalPeriod_spec {V : Type*} {f : (V → Bool) → (V → Bool)} {H : Set V}
    {x : V → Bool} (hx : x ∈ periodicSet f) :
    0 < subsetMinimalPeriod f H x ∧
      (∀ v ∈ H, f^[subsetMinimalPeriod f H x] x v = x v) ∧
      (∀ m > 0, (∀ v ∈ H, f^[m] x v = x v) → subsetMinimalPeriod f H x ≤ m) := by
  obtain ⟨k, hk, hfk⟩ := hx
  have hex : ∃ t > 0, ∀ v ∈ H, f^[t] x v = x v := ⟨k, hk, fun v _ => congrFun hfk v⟩
  obtain ⟨hpos, hper⟩ := subsetMinimalPeriod_pos_and_per hex
  exact ⟨hpos, hper, fun _ hm hfm => subsetMinimalPeriod_le_of_per hm hfm⟩

theorem circRightShift_iterate_periodicTrace_getElem {V : Type*}
    {f : (V → Bool) → (V → Bool)} {x : V → Bool} (hx : x ∈ periodicSet f) (u : V) (r i : ℕ)
    (hi : i < coordMinimalPeriod f x u) :
    (circRightShift^[r] (periodicTrace f x u))[i]'(by
      have hlen : ∀ s, (circRightShift^[s] (periodicTrace f x u)).length =
          coordMinimalPeriod f x u := by
        intro s; induction s with
        | zero => exact periodicTrace_length f x u
        | succ s ih => rw [Function.iterate_succ_apply', circRightShift_length, ih]
      rw [hlen]; exact hi) =
      f^[(i + coordMinimalPeriod f x u - r % coordMinimalPeriod f x u) %
        coordMinimalPeriod f x u] x u := by
  have hlen : ∀ s, (circRightShift^[s] (periodicTrace f x u)).length =
      coordMinimalPeriod f x u := by
    intro s; induction s with
    | zero => exact periodicTrace_length f x u
    | succ s ih => rw [Function.iterate_succ_apply', circRightShift_length, ih]
  obtain ⟨hpos, -, -⟩ := coordMinimalPeriod_spec hx u
  induction r generalizing i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.zero_mod, Nat.sub_zero,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    exact periodicTrace_getElem f x u _
  | succ r ih =>
    simp only [Function.iterate_succ_apply']
    rw [circRightShift_getElem (by rw [hlen]; exact hi)]
    simp only [hlen]
    rw [ih _ (Nat.mod_lt _ hpos)]
    set ℓ := coordMinimalPeriod f x u
    refine congrArg (fun n => f^[n] x u) ?_
    have hr : r % ℓ < ℓ := Nat.mod_lt _ hpos
    by_cases hr1 : r % ℓ + 1 < ℓ
    · have hmod : (r + 1) % ℓ = r % ℓ + 1 := by rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hr1]
      rw [hmod]
      by_cases hi0 : i = 0
      · subst hi0
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ)]
        have : (ℓ - 1 + ℓ - r % ℓ) % ℓ = (ℓ - (r % ℓ + 1) + ℓ) % ℓ := by congr 1; omega
        rw [this, Nat.add_mod_right]
      · have hmod_i : (i + ℓ - 1) % ℓ = i - 1 := by
          rw [show i + ℓ - 1 = (i - 1) + ℓ by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod_i]; congr 1; omega
    · have hre : r % ℓ = ℓ - 1 := by omega
      have hmod : (r + 1) % ℓ = 0 := by
        rw [← Nat.mod_add_mod, hre, Nat.sub_add_cancel hpos, Nat.mod_self]
      rw [hmod, hre, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      by_cases hi0 : i = 0
      · subst hi0
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ),
          show ℓ - 1 + ℓ - (ℓ - 1) = ℓ by omega, Nat.mod_self]
      · have hmod_i : (i + ℓ - 1) % ℓ = i - 1 := by
          rw [show i + ℓ - 1 = (i - 1) + ℓ by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod_i, show i - 1 + ℓ - (ℓ - 1) = i by omega, Nat.mod_eq_of_lt hi]

/-! ### Proposition `prop:cycle_in_orbit` -/

/-- Number of `false` coordinates along a list of vertices `c` under configuration `x`. -/
@[expose] def countFalse {V : Type*} (c : List V) (x : V → Bool) : ℕ :=
  (List.finRange c.length).countP (fun i => !x c[i])

private theorem countFalse_eq_card_filter {V : Type*} (c : List V) (x : V → Bool) :
    countFalse c x = (Finset.univ.filter (fun i : Fin c.length => x c[i] = false)).card := by
  rw [countFalse, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange c.length).filter _)]
  congr 1; ext i; simp

private theorem pd_list_getElem_eq {α : Type*} {l : List α} {i j : ℕ}
    {hi : i < l.length} {hj : j < l.length} (h : i = j) : l[i] = l[j] := by
  subst h; rfl

private theorem fin_shift_inj {m : ℕ} (hm : 0 < m) :
    Function.Injective (fun i : Fin m => (⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m)) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ h
  simp only [Fin.mk.injEq] at h
  apply Fin.ext
  dsimp only
  by_cases ha1 : a + 1 < m <;> by_cases hb1 : b + 1 < m
  · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at h; omega
  · rw [Nat.mod_eq_of_lt ha1, show b + 1 = m by omega, Nat.mod_self] at h; omega
  · rw [Nat.mod_eq_of_lt hb1, show a + 1 = m by omega, Nat.mod_self] at h; omega
  · omega

private theorem countFalse_le_conjunctiveFun {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] {c : List V} (hc : IsClosedWalk D c) (x : V → Bool) :
    countFalse c x ≤ countFalse c (conjunctiveFun D x) := by
  rw [countFalse_eq_card_filter, countFalse_eq_card_filter]
  have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1
  let shift : Fin c.length → Fin c.length := fun i => ⟨(i.val + 1) % c.length, Nat.mod_lt _ hpos⟩
  refine Finset.card_le_card_of_injOn shift ?_ (fun _ _ _ _ h => fin_shift_inj hpos h)
  intro i hi
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (conjunctiveFun_eq_false D x _).mpr ⟨c[i], hc.2 i, hi⟩

/-- **Proposition (`prop:cycle_in_orbit`)**: along any closed walk `c` (in particular, any simple
cycle) and any periodic configuration `x ∈ Φ(f)` of a conjunctive network `f = conjunctiveFun D`:
1. the number of `false` vertices in `c` is preserved along the orbit;
2. `f^[t] x` on `c` is the `t`-fold circular right shift of `x` on `c`;
3. `f^[c.length] x` agrees with `x` on `c`. -/
theorem prop_cycle_in_orbit {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    {x : V → Bool} (hx : x ∈ periodicSet (conjunctiveFun D)) {c : List V} (hc : IsClosedWalk D c) :
    let f := conjunctiveFun D
    (∀ t : ℕ, countFalse c (f^[t] x) = countFalse c x) ∧
    (∀ (t : ℕ) (i : Fin c.length),
      (f^[t] x) (c[(i.val + t) % c.length]'(Nat.mod_lt _ (Fin.pos i))) = x c[i]) ∧
    (∀ (t : ℕ),
      (List.finRange c.length).map (fun i => (f^[t] x) c[i]) =
        circRightShift^[t] ((List.finRange c.length).map (fun i => x c[i]))) ∧
    (∀ i : Fin c.length, (f^[c.length] x) c[i] = x c[i]) := by
  intro f
  have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1
  let shift : Fin c.length → Fin c.length := fun i => ⟨(i.val + 1) % c.length, Nat.mod_lt _ hpos⟩
  have hstep_eq : ∀ y : V → Bool, y ∈ periodicSet f →
      (∀ i : Fin c.length,
        f y (c[(i.val + 1) % c.length]'(Nat.mod_lt _ (Fin.pos i))) = y c[i]) := by
    intro y hy
    obtain ⟨k, hk, hfk⟩ := hy
    have hcard_eq : countFalse c (f y) = countFalse c y := by
      have h1 : countFalse c y ≤ countFalse c (f y) := countFalse_le_conjunctiveFun D hc y
      have h2 : countFalse c (f y) ≤ countFalse c (f^[k] y) := by
        have hk1 : f^[k] y = f^[k - 1] (f y) := by
          rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
        rw [hk1]
        have hmono : ∀ t : ℕ, countFalse c (f y) ≤ countFalse c (f^[t] (f y)) := by
          intro t; induction t with
          | zero => exact le_rfl
          | succ t ih =>
            rw [Function.iterate_succ_apply']; exact ih.trans (countFalse_le_conjunctiveFun D hc _)
        exact hmono (k - 1)
      rw [hfk] at h2
      exact le_antisymm h2 h1
    let S₀ := Finset.univ.filter (fun i : Fin c.length => y c[i] = false)
    let S₁ := Finset.univ.filter (fun i : Fin c.length => f y c[i] = false)
    have hsub : S₀.image shift ⊆ S₁ := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact (conjunctiveFun_eq_false D y _).mpr ⟨c[i], hc.2 i, hi⟩
    have hcard_im : (S₀.image shift).card = S₁.card := by
      rw [Finset.card_image_of_injective _ (fin_shift_inj hpos),
          ← countFalse_eq_card_filter, ← countFalse_eq_card_filter, hcard_eq]
    have heq_set : S₀.image shift = S₁ := Finset.eq_of_subset_of_card_le hsub hcard_im.ge
    intro i
    cases hyi : y c[i] with
    | false => exact (conjunctiveFun_eq_false D y _).mpr ⟨c[i], hc.2 i, hyi⟩
    | true =>
      cases hfi : f y (c[(i.val + 1) % c.length]'(Nat.mod_lt _ (Fin.pos i))) with
      | true => rfl
      | false =>
        have hmem : shift i ∈ S₁ := by
          simp only [S₁, shift, Finset.mem_filter, Finset.mem_univ, true_and]; exact hfi
        rw [← heq_set, Finset.mem_image] at hmem
        obtain ⟨j, hj, hji⟩ := hmem
        have : j = i := fin_shift_inj hpos hji
        subst this
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin] at hj
        rw [Fin.getElem_fin] at hyi
        rw [hyi] at hj
        simp at hj
  have hshift_t : ∀ (t : ℕ) (i : Fin c.length),
      (f^[t] x) (c[(i.val + t) % c.length]'(Nat.mod_lt _ (Fin.pos i))) = x c[i] := by
    intro t
    induction t with
    | zero =>
      intro i
      simp only [Function.iterate_zero, id_eq, Nat.add_zero, Nat.mod_eq_of_lt i.isLt,
        Fin.getElem_fin]
    | succ t ih =>
      intro i
      rw [Function.iterate_succ_apply']
      let j : Fin c.length := ⟨(i.val + t) % c.length, Nat.mod_lt _ (Fin.pos i)⟩
      have h1 := hstep_eq (f^[t] x) (periodicSet_iterate hx t) j
      have hmod : (j.val + 1) % c.length = (i.val + (t + 1)) % c.length := by
        simp only [j, Nat.mod_add_mod, Nat.add_assoc]
      have h2 : (f (f^[t] x)) (c[(i.val + (t + 1)) % c.length]'(Nat.mod_lt _ (Fin.pos i))) =
          (f^[t] x) c[j] := by simpa only [← hmod] using h1
      rw [h2]
      exact ih i
  have hcard_t : ∀ t : ℕ, countFalse c (f^[t] x) = countFalse c x := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      have hEq : countFalse c (f (f^[t] x)) = countFalse c (f^[t] x) := by
        symm
        rw [countFalse_eq_card_filter, countFalse_eq_card_filter]
        refine Finset.card_bij (fun i _ => shift i) ?_ (fun _ _ _ _ h => fin_shift_inj hpos h) ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, shift, Fin.getElem_fin] at hi ⊢
          have h1 := hstep_eq _ (periodicSet_iterate hx t) i
          simp only [Fin.getElem_fin] at h1
          rw [h1, hi]
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          let i : Fin c.length := ⟨(j.val + c.length - 1) % c.length, Nat.mod_lt _ hpos⟩
          have hsi : shift i = j := by
            apply Fin.ext
            simp only [shift, i, Nat.mod_add_mod]
            rw [show j.val + c.length - 1 + 1 = j.val + c.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          refine ⟨i, ?_, hsi⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 := hstep_eq _ (periodicSet_iterate hx t) i
          have hidx : (i.val + 1) % c.length = j.val := congrArg Fin.val hsi
          simp only [Fin.getElem_fin] at h1 ⊢
          rw [← h1, pd_list_getElem_eq hidx]
          exact hj
      rw [hEq, ih]
  have hcirc : ∀ t : ℕ,
      (List.finRange c.length).map (fun i => (f^[t] x) c[i]) =
        circRightShift^[t] ((List.finRange c.length).map (fun i => x c[i])) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply' circRightShift, ← ih]
      apply List.ext_getElem
      · simp [circRightShift_length]
      · intro i hi1 _
        simp only [List.length_map, List.length_finRange] at hi1
        rw [circRightShift_getElem (by
          simp only [List.length_map, List.length_finRange]; exact hi1)]
        simp only [List.getElem_map, List.getElem_finRange, List.length_map, List.length_finRange,
          Fin.getElem_fin, Fin.val_cast]
        let j : Fin c.length := ⟨(i + c.length - 1) % c.length, Nat.mod_lt _ hpos⟩
        have h1 := hstep_eq (f^[t] x) (periodicSet_iterate hx t) j
        have hmod : (j.val + 1) % c.length = i := by
          simp only [j, Nat.mod_add_mod]
          rw [show i + c.length - 1 + 1 = i + c.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi1]
        have h2 : (f (f^[t] x)) c[i] = (f^[t] x) c[j.val] := by
          simp only [Fin.getElem_fin] at h1
          rw [← h1]
          exact congrArg (f (f^[t] x)) (pd_list_getElem_eq hmod.symm)
        exact (congrFun (Function.iterate_succ_apply' f t x) _).trans h2
  have hlen_per : ∀ i : Fin c.length, (f^[c.length] x) c[i] = x c[i] := fun i => by
    simpa [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] using hshift_t c.length i
  exact ⟨hcard_t, hshift_t, hcirc, hlen_per⟩

/-! ### Proposition `prop:ntscc` (items 1–10) -/

/-- Core shift identity inside a non-trivial SCC: for any arc `(u, v)` inside a non-trivial SCC `H`
and any periodic `x`, `(f^[t + 1] x) v = (f^[t] x) u` for all `t`. -/
theorem ntscc_arc_shift {V : Type*} [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    {H : Set V} (hH : IsNonTrivialSCC D H) {x : V → Bool}
    (hx : x ∈ periodicSet (conjunctiveFun D)) {u v : V} (hu : u ∈ H) (hv : v ∈ H) (huv : D.Adj u v)
    (t : ℕ) :
    ((conjunctiveFun D)^[t + 1] x) v = ((conjunctiveFun D)^[t] x) u := by
  obtain ⟨u₀, -, -, hHeq⟩ := hH
  have hsu : SameSCC D u₀ u := by rwa [hHeq] at hu
  have hsv : SameSCC D u₀ v := by rwa [hHeq] at hv
  obtain ⟨q, hq⟩ := reflTransGen_iff_exists_walkLen.mp (hsv.2.trans hsu.1)
  have hex_c : ∃ c₁ : List V, IsClosedWalk D c₁ ∧ ∃ i : Fin c₁.length,
      c₁[i] = u ∧ c₁[(i.val + 1) % c₁.length]'(Nat.mod_lt _ (Fin.pos i)) = v := by
    cases q with
    | zero =>
      cases hq
      refine ⟨[u], ⟨List.cons_ne_nil _ _, fun ⟨i, hi⟩ => ?_⟩, ⟨0, by simp⟩, rfl, by simp⟩
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simpa using huv
    | succ q' =>
      have hwalk_list : ∀ {a b : V} {m : ℕ}, 0 < m → WalkLen D.Adj a b m →
          ∃ l : List V, l.length = m ∧ (∀ h : l ≠ [], l.head h = a) ∧
            (∀ i : ℕ, (hi : i + 1 < l.length) → D.Adj l[i] l[i + 1]) ∧
            (∀ h : l ≠ [], D.Adj (l[l.length - 1]'(by
              have := List.length_pos_of_ne_nil h; omega)) b) := by
        intro a b m hm hw
        induction hw with
        | nil _ => omega
        | @cons x₁ y₁ z₁ n hx₁y₁ hy₁z₁ ih =>
          cases n with
          | zero =>
            cases hy₁z₁
            exact ⟨[x₁], rfl, fun _ => rfl, fun _ hi => by simp at hi,
              fun _ => by simpa using hx₁y₁⟩
          | succ n' =>
            obtain ⟨l, hll, hlh, hla, hlast⟩ := ih (Nat.succ_pos n')
            have hlne : l ≠ [] := by intro h; simp [h] at hll
            refine ⟨x₁ :: l, by simp [hll], fun _ => rfl, ?_, ?_⟩
            · intro i hi
              cases i with
              | zero =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                rw [← List.head_eq_getElem hlne, hlh hlne]; exact hx₁y₁
              | succ i' =>
                simp only [List.getElem_cons_succ]
                exact hla i' (by simp only [List.length_cons] at hi; omega)
            · intro _
              simp only [List.length_cons, Nat.add_sub_cancel]
              have hget : (x₁ :: l)[l.length]'(by simp) = l[l.length - 1]'(by omega) := by
                cases l with | nil => contradiction | cons _ _ => simp
              rw [hget]; exact hlast hlne
      obtain ⟨l, hll, hlh, hla, hlast⟩ := hwalk_list (Nat.succ_pos q') hq
      have hlne : l ≠ [] := by intro h; simp [h] at hll
      let c₁ := u :: l
      have hc₁ : IsClosedWalk D c₁ := by
        refine ⟨List.cons_ne_nil _ _, fun ⟨i, hi⟩ => ?_⟩
        simp only [c₁, List.length_cons, Fin.getElem_fin] at hi ⊢
        cases i with
        | zero =>
          simp only [Nat.zero_add, Nat.mod_eq_of_lt (show 1 < l.length + 1 by omega),
            List.getElem_cons_zero, List.getElem_cons_succ]
          rw [← List.head_eq_getElem hlne, hlh hlne]; exact huv
        | succ i' =>
          by_cases hi1 : i' + 1 < l.length
          · have hmod : (i' + 1 + 1) % (l.length + 1) = i' + 2 :=
              Nat.mod_eq_of_lt (by omega)
            rw [pd_list_getElem_eq (hj := by simp; omega) hmod]
            simp only [List.getElem_cons_succ]
            exact hla i' hi1
          · have hieq : i' = l.length - 1 := by omega
            have hmod : (i' + 1 + 1) % (l.length + 1) = 0 := by
              rw [show i' + 1 + 1 = l.length + 1 by omega, Nat.mod_self]
            rw [pd_list_getElem_eq (hj := Nat.succ_pos l.length) hmod]
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            rw [pd_list_getElem_eq hieq]
            exact hlast hlne
      refine ⟨c₁, hc₁, ⟨0, by simp [c₁]⟩, rfl, ?_⟩
      simp only [c₁, List.length_cons, Nat.zero_add,
        Nat.mod_eq_of_lt (show 1 < l.length + 1 by omega), List.getElem_cons_succ]
      rw [← List.head_eq_getElem hlne, hlh hlne]
  obtain ⟨c₁, hc₁, i, hci, hci1⟩ := hex_c
  obtain ⟨-, hshift_c, -, -⟩ := prop_cycle_in_orbit D (periodicSet_iterate hx t) hc₁
  have := hshift_c 1 i
  simp only [Function.iterate_one] at this
  rw [hci, hci1] at this
  simpa [Function.iterate_succ_apply'] using this

/-- Helper: every walk between two vertices of a non-trivial SCC `H` satisfies the exact
time-shift identity `(f^[t + d] x) b = (f^[t] x) a`. -/
theorem ntscc_walk_shift {V : Type*} [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    {H : Set V} (hH : IsNonTrivialSCC D H) {x : V → Bool}
    (hx : x ∈ periodicSet (conjunctiveFun D)) {a b : V} {d : ℕ} (ha : a ∈ H) (hb : b ∈ H)
    (hw : WalkLen D.Adj a b d) (t : ℕ) :
    ((conjunctiveFun D)^[t + d] x) b = ((conjunctiveFun D)^[t] x) a := by
  obtain ⟨u₀, hu₀, htr, hHeq⟩ := hH
  have hH' : IsNonTrivialSCC D H := ⟨u₀, hu₀, htr, hHeq⟩
  induction d generalizing b with
  | zero =>
    cases hw; rfl
  | succ d ih =>
    obtain ⟨w, hw1, hw2⟩ := walkLen_succ_right.mp hw
    have hwH : w ∈ H := by
      rw [hHeq] at ha hb ⊢
      exact ⟨ha.1.trans (reflTransGen_iff_exists_walkLen.mpr ⟨d, hw1⟩),
        Relation.ReflTransGen.head hw2 hb.2⟩
    rw [show t + (d + 1) = (t + d) + 1 by omega, ntscc_arc_shift hH' hx hwH hb hw2 (t + d)]
    exact ih hwH hw1

/-- Helper: every vertex `v` in a non-trivial SCC `H` has an incoming neighbor inside `H`. -/
theorem ntscc_exists_pred {V : Type*} {D : Digraph V} {H : Set V} (hH : IsNonTrivialSCC D H)
    {v : V} (hv : v ∈ H) : ∃ u ∈ H, D.Adj u v := by
  obtain ⟨u₀, -, htr, hHeq⟩ := hH
  have hsv : SameSCC D u₀ v := by rwa [hHeq] at hv
  have hvv : Relation.TransGen D.Adj v v :=
    Relation.TransGen.trans_left (Relation.TransGen.trans_right hsv.2 htr) hsv.1
  cases hvv with
  | single h => exact ⟨v, hv, h⟩
  | @tail w _ h1 h2 =>
    refine ⟨w, ?_, h2⟩
    rw [hHeq]
    exact ⟨hsv.1.trans h1.to_reflTransGen, (Relation.ReflTransGen.single h2).trans hsv.2⟩

/-- **Proposition (`prop:ntscc`, item 1 / `prop:en0`)**: along every arc `(u, v)` inside a
non-trivial SCC `H`, `ρ_v(x) = σ(ρ_u(x))`. -/
theorem prop_ntscc_en0 {V : Type*} [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    {H : Set V} (hH : IsNonTrivialSCC D H) {x : V → Bool}
    (hx : x ∈ periodicSet (conjunctiveFun D)) {u v : V} (hu : u ∈ H) (hv : v ∈ H)
    (huv : D.Adj u v) :
    periodicTrace (conjunctiveFun D) x v = circRightShift (periodicTrace (conjunctiveFun D) x u) :=
  periodicTrace_eq_circRightShift hx (ntscc_arc_shift hH hx hu hv huv)

/-- **Proposition (`prop:ntscc`, item 2 / `prop:en1`)**: for every `v ∈ H`, either all incoming
neighbors of `v` in `D` are `true` (and `f x v = true`), or all incoming neighbors of `v` in `H`
are `false` (and `f x v = false`). -/
theorem prop_ntscc_en1 {V : Type*} [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    {H : Set V} (hH : IsNonTrivialSCC D H) {x : V → Bool}
    (hx : x ∈ periodicSet (conjunctiveFun D)) {v : V} (hv : v ∈ H) :
    ((∀ u : V, D.Adj u v → x u = true) ∧ conjunctiveFun D x v = true) ∨
      ((∀ u ∈ H, D.Adj u v → x u = false) ∧ conjunctiveFun D x v = false) := by
  have hshift : ∀ u ∈ H, D.Adj u v → conjunctiveFun D x v = x u := fun u hu huv => by
    simpa using ntscc_arc_shift hH hx hu hv huv 0
  cases hfv : conjunctiveFun D x v with
  | true =>
    left
    exact ⟨(conjunctiveFun_eq_true D x v).mp hfv, rfl⟩
  | false =>
    right
    refine ⟨fun u hu huv => ?_, rfl⟩
    rw [← hshift u hu huv, hfv]

/-- **Proposition (`prop:ntscc`, item 3 / `prop:en2`)**: `f_H(x)` depends only on `x_H` (it agrees
with the conjunctive function of the induced subdigraph `D_H`). -/
theorem prop_ntscc_en2 {V : Type*} [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    {H : Set V} (hH : IsNonTrivialSCC D H) {x : V → Bool}
    (hx : x ∈ periodicSet (conjunctiveFun D)) {v : V} (hv : v ∈ H) :
    conjunctiveFun D x v = true ↔ ∀ u ∈ H, D.Adj u v → x u = true := by
  rcases prop_ntscc_en1 hH hx hv with ⟨hall, hfv⟩ | ⟨hall, hfv⟩
  · exact ⟨fun _ u _ huv => hall u huv, fun _ => hfv⟩
  · simp only [hfv, Bool.false_eq_true, false_iff, not_forall]
    obtain ⟨u, hu, huv⟩ := ntscc_exists_pred hH hv
    exact ⟨u, hu, huv, by simp [hall u hu huv]⟩

/-- **Proposition (`prop:ntscc`, item 4 / `prop:en3`)**: the periodic trace of `H` has exact
minimal period `t_H = subsetMinimalPeriod f H x`. -/
theorem prop_ntscc_en3 {V : Type*} [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    {H : Set V} (hH : IsNonTrivialSCC D H) {x : V → Bool}
    (hx : x ∈ periodicSet (conjunctiveFun D)) :
    let tH := subsetMinimalPeriod (conjunctiveFun D) H x
    0 < tH ∧
      (∀ t : ℕ, ∀ v ∈ H, ((conjunctiveFun D)^[t + tH] x) v = ((conjunctiveFun D)^[t] x) v) ∧
      (∀ m : ℕ, (∀ v ∈ H, ((conjunctiveFun D)^[m] x) v = x v) → tH ∣ m) := by
  intro tH
  obtain ⟨hpos, hper, hmin⟩ := subsetMinimalPeriod_spec (H := H) hx
  have hall_t : ∀ t : ℕ, ∀ v ∈ H, ((conjunctiveFun D)^[t + tH] x) v =
      ((conjunctiveFun D)^[t] x) v := by
    intro t
    induction t with
    | zero => intro v hv; simpa [tH] using hper v hv
    | succ t ih =>
      intro v hv
      have h1 := prop_ntscc_en2 hH (periodicSet_iterate hx (t + tH)) hv
      have h2 := prop_ntscc_en2 hH (periodicSet_iterate hx t) hv
      simp only [Function.iterate_succ_apply', Nat.succ_add] at h1 h2 ⊢
      have hiff : ((conjunctiveFun D) ((conjunctiveFun D)^[t + tH] x) v = true) ↔
          ((conjunctiveFun D) ((conjunctiveFun D)^[t] x) v = true) := by
        rw [h1, h2]
        exact forall_congr' fun u => forall_congr' fun hu => forall_congr' fun _ => by
          rw [ih u hu]
      cases a : (conjunctiveFun D) ((conjunctiveFun D)^[t + tH] x) v <;>
        cases b : (conjunctiveFun D) ((conjunctiveFun D)^[t] x) v <;> simp_all
  refine ⟨hpos, hall_t, fun m hm => ?_⟩
  have hmod : ∀ v ∈ H, ((conjunctiveFun D)^[m % tH] x) v = x v := by
    intro v hv
    have hmul : ∀ q : ℕ, ∀ s : ℕ, ∀ w ∈ H,
        ((conjunctiveFun D)^[s + q * tH] x) w = ((conjunctiveFun D)^[s] x) w := by
      intro q
      induction q with
      | zero => intro s w _; simp
      | succ q ih =>
        intro s w hw
        rw [Nat.succ_mul, ← Nat.add_assoc, hall_t _ w hw, ih _ w hw]
    have h := hmul (m / tH) (m % tH) v hv
    rw [Nat.mul_comm, Nat.mod_add_div, hm v hv] at h
    exact h.symm
  by_contra hdvd
  have hpos' : 0 < m % tH := Nat.pos_of_ne_zero (fun h => hdvd (Nat.dvd_of_mod_eq_zero h))
  exact not_lt_of_ge (hmin (m % tH) hpos' hmod) (Nat.mod_lt m hpos)

/-- **Proposition (`prop:ntscc`, item 5 / `prop:en4`)**: every vertex `v ∈ H` has coordinate
minimal period `t_H`, and for every walk of length `d` from `u ∈ H` to `v ∈ H`,
`ρ_v(x) = σ^{d mod t_H}(ρ_u(x))`. -/
theorem prop_ntscc_en4 {V : Type*} [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    {H : Set V} (hH : IsNonTrivialSCC D H) {x : V → Bool}
    (hx : x ∈ periodicSet (conjunctiveFun D)) :
    let tH := subsetMinimalPeriod (conjunctiveFun D) H x
    (∀ v ∈ H, coordMinimalPeriod (conjunctiveFun D) x v = tH) ∧
      (∀ u ∈ H, ∀ v ∈ H, ∀ d : ℕ, WalkLen D.Adj u v d →
        periodicTrace (conjunctiveFun D) x v =
          circRightShift^[d % tH] (periodicTrace (conjunctiveFun D) x u)) := by
  intro tH
  obtain ⟨u₀, hu₀, htr, hHeq⟩ := hH
  have hH' : IsNonTrivialSCC D H := ⟨u₀, hu₀, htr, hHeq⟩
  have hwalk_shift : ∀ {u v : V} {d : ℕ}, u ∈ H → WalkLen D.Adj u v d → v ∈ H →
      coordMinimalPeriod (conjunctiveFun D) x v = coordMinimalPeriod (conjunctiveFun D) x u ∧
      periodicTrace (conjunctiveFun D) x v =
        circRightShift^[d] (periodicTrace (conjunctiveFun D) x u) := by
    intro u v d hu hw
    induction hw with
    | nil _ => intro _; exact ⟨rfl, rfl⟩
    | @cons a b c m hab hbc ih =>
      intro hc
      have hb : b ∈ H := by
        rw [hHeq] at hu hc ⊢
        exact ⟨hu.1.tail hab, (reflTransGen_iff_exists_walkLen.mpr ⟨m, hbc⟩).trans hc.2⟩
      obtain ⟨hlen_bc, htr_bc⟩ := ih hb hc
      have hlen_ab := coordMinimalPeriod_eq_of_shift hx (ntscc_arc_shift hH' hx hu hb hab)
      have htr_ab := prop_ntscc_en0 hH' hx hu hb hab
      refine ⟨hlen_bc.trans hlen_ab, ?_⟩
      rw [htr_bc, htr_ab, Function.iterate_succ_apply]
  have hsame_len : ∀ u ∈ H, ∀ v ∈ H,
      coordMinimalPeriod (conjunctiveFun D) x v = coordMinimalPeriod (conjunctiveFun D) x u := by
    intro u hu v hv
    have hsv : SameSCC D u v := by rw [hHeq] at hu hv; exact ⟨hu.2.trans hv.1, hv.2.trans hu.1⟩
    obtain ⟨d, hd⟩ := reflTransGen_iff_exists_walkLen.mp hsv.1
    exact (hwalk_shift hu hd hv).1
  have hlen_eq : ∀ v ∈ H, coordMinimalPeriod (conjunctiveFun D) x v = tH := by
    intro v hv
    obtain ⟨-, htH_per, htH_dvd⟩ := prop_ntscc_en3 hH' hx
    obtain ⟨-, -, hv_dvd⟩ := coordMinimalPeriod_spec hx v
    have hd1 : coordMinimalPeriod (conjunctiveFun D) x v ∣ tH := hv_dvd tH (fun t => htH_per t v hv)
    have hd2 : tH ∣ coordMinimalPeriod (conjunctiveFun D) x v := by
      apply htH_dvd
      intro w hw
      rw [← hsame_len v hv w hw]
      simpa using (coordMinimalPeriod_spec hx w).2.1 0
    exact Nat.dvd_antisymm hd1 hd2
  have hcirc_mod : ∀ (u : V), u ∈ H → ∀ (d : ℕ),
      circRightShift^[d] (periodicTrace (conjunctiveFun D) x u) =
        circRightShift^[d % tH] (periodicTrace (conjunctiveFun D) x u) := by
    intro u hu d
    have hlen_u : coordMinimalPeriod (conjunctiveFun D) x u = tH := hlen_eq u hu
    have hlen_iter : ∀ s,
        (circRightShift^[s] (periodicTrace (conjunctiveFun D) x u)).length = tH := by
      intro s; induction s with
      | zero => rw [Function.iterate_zero, id_eq, periodicTrace_length, hlen_u]
      | succ s ih => rw [Function.iterate_succ_apply', circRightShift_length, ih]
    apply List.ext_getElem
    · rw [hlen_iter, hlen_iter]
    · intro i hi1 _
      rw [hlen_iter] at hi1
      rw [circRightShift_iterate_periodicTrace_getElem hx u d i (hlen_u ▸ hi1),
          circRightShift_iterate_periodicTrace_getElem hx u (d % tH) i (hlen_u ▸ hi1)]
      simp [hlen_u]
  refine ⟨hlen_eq, fun u hu v hv d hd => ?_⟩
  rw [(hwalk_shift hu hd hv).2, hcirc_mod u hu d]

/-- **Proposition (`prop:ntscc`, items 6–8 / `prop:en5`, `prop:en6`, `prop:en7`)**: `H` is
cyclically `t_H`-partite with a partition `P : V → Fin t_H` such that `x` is constant on every
part `H_i`, and if `t_H ≠ 1` then both a `false`-part and a `true`-part exist. -/
theorem prop_ntscc_en5_en6_en7 {V : Type*} [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    {H : Set V} (hH : IsNonTrivialSCC D H) {x : V → Bool}
    (hx : x ∈ periodicSet (conjunctiveFun D)) :
    let tH := subsetMinimalPeriod (conjunctiveFun D) H x
    ∃ P : V → Fin tH,
      (∀ i : Fin tH, ∃ v ∈ H, P v = i) ∧
      (∀ u ∈ H, ∀ v ∈ H, D.Adj u v → (P v).val = ((P u).val + 1) % tH) ∧
      (∀ i : Fin tH,
        (∀ v ∈ H, P v = i → x v = false) ∨ (∀ v ∈ H, P v = i → x v = true)) ∧
      (tH ≠ 1 →
        (∃ i : Fin tH, ∀ v ∈ H, P v = i → x v = false) ∧
        (∃ j : Fin tH, ∀ v ∈ H, P v = j → x v = true)) := by
  intro tH
  obtain ⟨u₀, hu₀, htr, hHeq⟩ := hH
  have hH' : IsNonTrivialSCC D H := ⟨u₀, hu₀, htr, hHeq⟩
  obtain ⟨htH_pos, htH_per, -⟩ := prop_ntscc_en3 hH' hx
  obtain ⟨hlen_eq, -⟩ := prop_ntscc_en4 hH' hx
  have hmod_eq : ∀ {v : V} {d₁ d₂ : ℕ}, v ∈ H → WalkLen D.Adj u₀ v d₁ → WalkLen D.Adj u₀ v d₂ →
      d₁ % tH = d₂ % tH := by
    have hle_dvd : ∀ {v : V} {a b : ℕ}, v ∈ H → WalkLen D.Adj u₀ v a → WalkLen D.Adj u₀ v b →
        a ≤ b → tH ∣ b - a := by
      intro v a b hv ha hb hab
      have hper_sub : ∀ t : ℕ, ((conjunctiveFun D)^[t + (b - a)] x) u₀ =
          ((conjunctiveFun D)^[t] x) u₀ := fun t => by
        rw [← ntscc_walk_shift hH' hx hu₀ hv ha (t + (b - a)),
            show t + (b - a) + a = t + b by omega, ntscc_walk_shift hH' hx hu₀ hv hb t]
      dsimp only [tH]
      rw [← hlen_eq u₀ hu₀]
      exact (coordMinimalPeriod_spec hx u₀).2.2 (b - a) hper_sub
    intro v d₁ d₂ hv h1 h2
    rcases le_total d₁ d₂ with hle | hle
    · obtain ⟨q, hq⟩ := hle_dvd hv h1 h2 hle
      have : d₂ = d₁ + tH * q := by omega
      rw [this, Nat.add_mul_mod_self_left]
    · obtain ⟨q, hq⟩ := hle_dvd hv h2 h1 hle
      have : d₁ = d₂ + tH * q := by omega
      rw [this, Nat.add_mul_mod_self_left]
  let P : V → Fin tH := fun v => ⟨shortestDist D u₀ v % tH, Nat.mod_lt _ htH_pos⟩
  have hP_walk : ∀ {v : V} {d : ℕ}, v ∈ H → WalkLen D.Adj u₀ v d → (P v).val = d % tH := by
    intro v d hv hw
    exact hmod_eq hv (walkLen_shortestDist (by rw [hHeq] at hv; exact hv.1)) hw
  have hsurj : ∀ i : Fin tH, ∃ v ∈ H, P v = i := by
    intro ⟨i, hi⟩
    have hwalk_i : ∀ r : ℕ, ∃ v ∈ H, WalkLen D.Adj u₀ v r := by
      intro r
      induction r with
      | zero => exact ⟨u₀, hu₀, .nil u₀⟩
      | succ r ih =>
        obtain ⟨v, hv, hrv⟩ := ih
        have hsv : SameSCC D u₀ v := by rwa [hHeq] at hv
        have hvv : Relation.TransGen D.Adj v v :=
          Relation.TransGen.trans_left (Relation.TransGen.trans_right hsv.2 htr) hsv.1
        have hfirst : ∀ {a b : V}, Relation.TransGen D.Adj a b →
            ∃ w, D.Adj a w ∧ Relation.ReflTransGen D.Adj w b := by
          intro a b h
          induction h with
          | single h1 => exact ⟨_, h1, .refl⟩
          | tail _ h2 ih' => obtain ⟨w, h1, hw⟩ := ih'; exact ⟨w, h1, hw.tail h2⟩
        obtain ⟨w, hvw, hwv⟩ := hfirst hvv
        have hwH : w ∈ H := by rw [hHeq]; exact ⟨hsv.1.tail hvw, hwv.trans hsv.2⟩
        exact ⟨w, hwH, hrv.snoc hvw⟩
    obtain ⟨v, hv, hvi⟩ := hwalk_i i
    refine ⟨v, hv, Fin.ext ?_⟩
    rw [hP_walk hv hvi, Nat.mod_eq_of_lt hi]
  have harc : ∀ u ∈ H, ∀ v ∈ H, D.Adj u v → (P v).val = ((P u).val + 1) % tH := by
    intro u hu v hv huv
    have hru : Relation.ReflTransGen D.Adj u₀ u := by rw [hHeq] at hu; exact hu.1
    rw [hP_walk hv ((walkLen_shortestDist hru).snoc huv)]
    simp only [P, Nat.mod_add_mod]
  have hconst : ∀ i : Fin tH,
      (∀ v ∈ H, P v = i → x v = false) ∨ (∀ v ∈ H, P v = i → x v = true) := by
    intro i
    have hval_i : ∀ v ∈ H, P v = i →
        x v = ((conjunctiveFun D)^[(tH - i.val) % tH] x) u₀ := by
      intro v hv hPv
      have hru : Relation.ReflTransGen D.Adj u₀ v := by rw [hHeq] at hv; exact hv.1
      set d := shortestDist D u₀ v
      have hd_mod : d % tH = i.val := congrArg Fin.val hPv
      have hm : d ≤ d * tH := Nat.le_mul_of_pos_right d htH_pos
      have hmul_per : ∀ q : ℕ, ∀ w ∈ H, ((conjunctiveFun D)^[q * tH] x) w = x w := by
        intro q
        induction q with
        | zero => intro w _; simp
        | succ q ih => intro w hw; rw [Nat.succ_mul, htH_per _ w hw, ih w hw]
      have h1 : x v = ((conjunctiveFun D)^[d * tH] x) v := (hmul_per d v hv).symm
      rw [h1, show d * tH = (d * tH - d) + d by omega,
          ntscc_walk_shift hH' hx hu₀ hv (walkLen_shortestDist hru)]
      have hmod : ∀ s : ℕ, ∀ w : V, w ∈ H →
          ((conjunctiveFun D)^[s] x) w = ((conjunctiveFun D)^[s % tH] x) w := by
        intro s w hw
        have hq : ∀ q r : ℕ,
            ((conjunctiveFun D)^[r + q * tH] x) w = ((conjunctiveFun D)^[r] x) w := by
          intro q; induction q with
          | zero => intro r; simp
          | succ q ih => intro r; rw [Nat.succ_mul, ← Nat.add_assoc, htH_per _ w hw, ih]
        conv_lhs => rw [← Nat.mod_add_div s tH, Nat.mul_comm, hq]
      have hmod_u0 : ∀ s : ℕ,
          ((conjunctiveFun D)^[s] x) u₀ = ((conjunctiveFun D)^[s % tH] x) u₀ :=
        fun s => hmod s u₀ hu₀
      have hd_eq : tH * (d / tH) + i.val = d := by rw [← hd_mod]; exact Nat.div_add_mod d tH
      have hsub_eq : d * tH - d + (d / tH + 1) * tH = d * tH + (tH - i.val) := by
        have hlt : i.val < tH := i.isLt
        have hmul_add : (d / tH + 1) * tH = tH * (d / tH) + tH := by
          rw [Nat.add_one_mul, Nat.mul_comm (d / tH) tH]
        rw [hmul_add]; omega
      have hmod_same : (d * tH - d) % tH = (tH - i.val) % tH := by
        have hL : (d * tH - d + (d / tH + 1) * tH) % tH = (d * tH - d) % tH :=
          Nat.add_mul_mod_self_right _ _ _
        have hR : (d * tH + (tH - i.val)) % tH = (tH - i.val) % tH := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right]
        rw [← hL, hsub_eq, hR]
      rw [hmod_u0, hmod_same]
    cases hval : ((conjunctiveFun D)^[(tH - i.val) % tH] x) u₀ with
    | false => left; intro v hv hPv; rw [hval_i v hv hPv, hval]
    | true => right; intro v hv hPv; rw [hval_i v hv hPv, hval]
  refine ⟨P, hsurj, harc, hconst, fun ht1 => ?_⟩
  constructor
  · by_contra hall
    push Not at hall
    have htrue : ∀ v ∈ H, x v = true := by
      intro v hv
      rcases hconst (P v) with hf | ht
      · obtain ⟨w, hwH, hPw, hxw⟩ := hall (P v)
        exact absurd (hf w hwH hPw) (by simp [hxw])
      · exact ht v hv rfl
    have hfix : ∀ v ∈ H, conjunctiveFun D x v = x v := fun v hv => by
      rw [htrue v hv, prop_ntscc_en2 hH' hx hv]
      exact fun u hu _ => htrue u hu
    have hle1 : tH ≤ 1 := (subsetMinimalPeriod_spec (H := H) hx).2.2 1 Nat.one_pos hfix
    omega
  · by_contra hall
    push Not at hall
    have hfalse : ∀ v ∈ H, x v = false := by
      intro v hv
      rcases hconst (P v) with hf | ht
      · exact hf v hv rfl
      · obtain ⟨w, hwH, hPw, hxw⟩ := hall (P v)
        exact absurd (ht w hwH hPw) (by simp [hxw])
    have hfix : ∀ v ∈ H, conjunctiveFun D x v = x v := fun v hv => by
      rw [hfalse v hv]
      cases hfv : conjunctiveFun D x v with
      | false => rfl
      | true =>
        obtain ⟨u, hu, huv⟩ := ntscc_exists_pred hH' hv
        have := (prop_ntscc_en2 hH' hx hv).mp hfv u hu huv
        simp [hfalse u hu] at this
    have hle1 : tH ≤ 1 := (subsetMinimalPeriod_spec (H := H) hx).2.2 1 Nat.one_pos hfix
    omega

/-- **Proposition (`prop:ntscc`, item 9 / `prop:en8`)**: `t_H` divides `k` whenever `x ∈ Φ_k(f)`. -/
theorem prop_ntscc_en8 {V : Type*} [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    {H : Set V} (hH : IsNonTrivialSCC D H) {k : ℕ} {x : V → Bool}
    (hx : x ∈ limitCycleSet (conjunctiveFun D) k) :
    subsetMinimalPeriod (conjunctiveFun D) H x ∣ k := by
  obtain ⟨_, hfk, -⟩ := mem_limitCycleSet_iff.mp hx
  exact (prop_ntscc_en3 hH (mem_periodicSet_of_mem_limitCycleSet hx)).2.2 k
    (fun v _ => congrFun hfk v)

/-- **Proposition (`prop:ntscc`, item 10 / `prop:en9`)**: `t_H` divides `c(H)`, and
`1 ≤ t_H ≤ c(H) ≤ g(H) ≤ |H| ≤ |V|`. -/
theorem prop_ntscc_en9 {V : Type*} [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    {H : Set V} (hH : IsNonTrivialSCC D H) {x : V → Bool}
    (hx : x ∈ periodicSet (conjunctiveFun D)) :
    let tH := subsetMinimalPeriod (conjunctiveFun D) H x
    let cardH := (@Finset.filter V (fun v : V => v ∈ H) (Classical.decPred _) Finset.univ).card
    tH ∣ cyclicity D H ∧
      1 ≤ tH ∧ tH ≤ cyclicity D H ∧ cyclicity D H ≤ girth D H ∧
      girth D H ≤ cardH ∧ cardH ≤ Fintype.card V := by
  classical
  intro tH cardH
  obtain ⟨u₀, hu₀, htr, hHeq⟩ := hH
  have hH' : IsNonTrivialSCC D H := ⟨u₀, hu₀, htr, hHeq⟩
  have hcyc : ∃ c : List V, IsCycleIn D H c := by
    obtain ⟨c, hc, -⟩ := exists_cycle_mem_of_transGen htr
    exact ⟨c, hHeq ▸ hc⟩
  obtain ⟨htH_pos, -, -⟩ := prop_ntscc_en3 hH' hx
  obtain ⟨hlen_eq, -⟩ := prop_ntscc_en4 hH' hx
  have hdvd : tH ∣ cyclicity D H := by
    rw [dvd_cyclicity_iff hcyc]
    intro c ⟨⟨hc, _⟩, hcH⟩
    have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1
    let u := c[0]'hpos
    have hu : u ∈ H := hcH u (List.getElem_mem _)
    have hw : WalkLen D.Adj u u c.length := walkLen_of_isClosedWalk_getElem hc ⟨0, hpos⟩
    dsimp only [tH]
    rw [← hlen_eq u hu]
    exact (coordMinimalPeriod_spec hx u).2.2 c.length (ntscc_walk_shift hH' hx hu hu hw)
  have hcpos : 0 < cyclicity D H := cyclicity_pos_of_isNonTrivialSCC hH'
  have ht_le_c : tH ≤ cyclicity D H := Nat.le_of_dvd hcpos hdvd
  have hc_le_g : cyclicity D H ≤ girth D H := cyclicity_le_girth hcyc
  have hg_le_H : girth D H ≤ cardH := by
    obtain ⟨c, ⟨⟨_, hnd⟩, hcH⟩, hlen⟩ := exists_isCycleIn_length_eq_girth hcyc
    rw [← hlen]
    have hsub : c.toFinset ⊆ @Finset.filter V (fun v : V => v ∈ H) (Classical.decPred _)
        Finset.univ := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hcH v (List.mem_toFinset.mp hv)
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card hsub
  have hH_le_V : cardH ≤ Fintype.card V := Finset.card_filter_le _ _
  exact ⟨hdvd, htH_pos, ht_le_c, hc_le_g, hg_le_H, hH_le_V⟩

/-! ### Lemma `lem:local_period` -/

/-- **Lemma (`lem:local_period`)**: if `x ∈ Φ_k(f)` for a conjunctive network
`f = conjunctiveFun D`, then `k` equals the least common multiple of the periods
`t_H = subsetMinimalPeriod f H x` over all non-trivial SCCs `H` of `D`. -/
theorem lemma_local_period {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    {k : ℕ} {x : V → Bool} (hx : x ∈ limitCycleSet (conjunctiveFun D) k) :
    k = (@Finset.filter V (fun u : V => Relation.TransGen D.Adj u u) (Classical.decPred _)
      Finset.univ).lcm
      (fun u => subsetMinimalPeriod (conjunctiveFun D) {v | SameSCC D u v} x) := by
  classical
  let f := conjunctiveFun D
  let S := Finset.univ.filter (fun u : V => Relation.TransGen D.Adj u u)
  let L := S.lcm (fun u => subsetMinimalPeriod f {v | SameSCC D u v} x)
  obtain ⟨hkpos, hfk, hmin⟩ := mem_limitCycleSet_iff.mp hx
  have hxper : x ∈ periodicSet f := mem_periodicSet_of_mem_limitCycleSet hx
  have hL_dvd_k : L ∣ k := by
    refine Finset.lcm_dvd fun u hu => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hH : IsNonTrivialSCC D {v | SameSCC D u v} := ⟨u, ⟨.refl, .refl⟩, hu, rfl⟩
    exact prop_ntscc_en8 hH hx
  have hL_pos : 0 < L := Nat.pos_of_dvd_of_pos hL_dvd_k hkpos
  have hntscc_L : ∀ u : V, Relation.TransGen D.Adj u u →
      ∀ t : ℕ, f^[t + L] x u = f^[t] x u := by
    intro u hu t
    have hH : IsNonTrivialSCC D {v | SameSCC D u v} := ⟨u, ⟨.refl, .refl⟩, hu, rfl⟩
    have ht_dvd : subsetMinimalPeriod f {v | SameSCC D u v} x ∣ L :=
      Finset.dvd_lcm (by simp [S, hu])
    obtain ⟨q, hq⟩ := ht_dvd
    have hper := (prop_ntscc_en3 hH hxper).2.1
    have hmul : ∀ m s : ℕ,
        f^[s + m * subsetMinimalPeriod f {v | SameSCC D u v} x] x u = f^[s] x u := by
      intro m
      induction m with
      | zero => intro s; simp
      | succ m ih => intro s; rw [Nat.succ_mul, ← Nat.add_assoc, hper _ u ⟨.refl, .refl⟩, ih]
    rw [hq, Nat.mul_comm, hmul q t]
  let T := {w : V // ¬Relation.TransGen D.Adj w w}
  let DT_rev : Digraph T := ⟨fun a b => D.Adj b.1 a.1⟩
  have hA : IsAcyclic DT_rev := by
    have hrev : ∀ {a b : T}, Relation.TransGen DT_rev.Adj a b →
        Relation.TransGen D.Adj b.1 a.1 := by
      intro a b h
      induction h with
      | single hab => exact .single hab
      | tail _ hab ih => exact Relation.TransGen.head hab ih
    exact fun a ha => a.2 (hrev ha)
  obtain ⟨rank, -, hrank_dec⟩ := exists_topoRank_of_isAcyclic hA
  have htriv_L : ∀ (r : ℕ) (v : T), (rank v).val < r →
      ∀ t : ℕ, f^[t + L] x v.1 = f^[t] x v.1 := by
    intro r
    induction r with
    | zero => intro v hv; omega
    | succ r ih =>
      intro v hv t
      have h1 : f^[t + L + k] x v.1 = f^[t + L] x v.1 :=
        congrFun (iterate_add_of_iterate_eq hfk (t + L)) v.1
      have h2 : f^[t + k] x v.1 = f^[t] x v.1 :=
        congrFun (iterate_add_of_iterate_eq hfk t) v.1
      have hL1 : t + L + k = (t + k - 1 + L) + 1 := by omega
      have hL2 : t + k = (t + k - 1) + 1 := by omega
      rw [← h1, ← h2]
      conv_lhs => rw [hL1, Function.iterate_succ_apply']
      conv_rhs => rw [hL2, Function.iterate_succ_apply']
      refine conjunctiveFun_eq_of_adj D fun u huv => ?_
      by_cases hu : Relation.TransGen D.Adj u u
      · exact hntscc_L u hu (t + k - 1)
      · have hlt : (rank ⟨u, hu⟩).val < (rank v).val := hrank_dec v ⟨u, hu⟩ huv
        exact ih ⟨u, hu⟩ (by omega) (t + k - 1)
  have hfk_L : f^[L] x = x := by
    funext v
    by_cases hv : Relation.TransGen D.Adj v v
    · simpa using hntscc_L v hv 0
    · simpa using htriv_L (Fintype.card T) ⟨v, hv⟩ (rank ⟨v, hv⟩).isLt 0
  have hk_le_L : k ≤ L := by
    by_contra hlt
    exact hmin L hL_pos (Nat.lt_of_not_ge hlt) hfk_L
  exact le_antisymm hk_le_L (Nat.le_of_dvd hkpos hL_dvd_k)

end Papers.arxiv_2203_11361
