module

/-
Source paper attribution (adapted work):
- Title: "The H(n)-move is an unknotting operation for virtual and welded links"
- Creators: Danish Ali, Zhiqing Yang, Abid Hussain, Mohd Ibrahim Sheikh
- Source: arXiv:2211.00459 (v2), https://arxiv.org/abs/2211.00459,
  DOI: 10.1142/S021821652350061X
- Copyright © 2022–2025 Danish Ali, Zhiqing Yang, Abid Hussain, Mohd Ibrahim Sheikh.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- Disclaimer of warranties: Provided without warranties as stated in Section 5 of CC BY 4.0.
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement: Neither the authors nor any licensor endorses this adaptation.
-/

public import Papers.arxiv_2211_00459.VirtualizationRealization

/-!
# Lemma 2.1: Crossing Virtualization in `H(2)` for Virtual Knots

This module proves Lemma 2.1 of Ali–Yang–Hussain–Sheikh: for every 1-component virtual knot
diagram `D` (`D.componentCount = 1`) and every classical crossing `c`, replacing `c` by a virtual
crossing is realized by generalized Reidemeister moves and $H(2)$-moves
(`Oriented.virtualHmEquiv_two_virtualizeCrossing` and
`Unoriented.virtualHmEquiv_two_virtualizeCrossing`).

## Proof structure

1. **Orientation-cycle dichotomy (`sameCycle_of_componentCount_one_of_orientation_eq`)**: in any
   1-component oriented virtual knot diagram (`D.componentCount = 1`), `D.toPDCode.componentPerm`
   has two cycles — one for each orientation value (`true` and `false`) — so any two half-edges
   with equal orientation lie in the same `componentPerm`-cycle.
2. **Component-preserving $H(2)$-reconnection
   (`unoriented_isHmMove_two_reconnect_of_componentCount_eq`)**: any unoriented two-arc reconnection
   `D.reconnect p q` (`p ≠ q`, `p ≠ D.edgePair.val q`) that preserves `componentCount` defines an
   unoriented $H(2)$-move.
3. **Realization at `Fin.last n`
   (`virtualHmEquiv_two_virtualizeCrossing_last_of_halfEdge_one`)**:
   * If any two incident half-edges of `Fin.last n` are paired in `D.edgePair`, the isolated Hopf
     link (`0 ↔ 2 ∧ 1 ↔ 3`) is ruled out by `D.componentCount = 1`, so
     `virtualReidemeisterEquiv_virtualizeCrossing_last_of_adjSelfEdge` realizes `virtualizeCrossing`
     by generalized Reidemeister moves (`VR1`).
   * Otherwise, the four incident half-edges connect to four distinct external half-edges
     `(u₀, u₁, v₀, v₁)`. Choosing `s₁ ∈ {1, 3}` with
     `D.orientation (e (.inr s₁)) = D.orientation (e (.inl v₀))`, a finite sequence of
     component-preserving $H(2)$-reconnections reaches
     `(V.reidemeisterOne u₀ b).relabel σ (Equiv.refl _)` (`VR1` to `V`).

## Main declarations

* `Oriented.virtualHmEquiv_two_virtualizeCrossing` (Lemma 2.1).
* `Unoriented.virtualHmEquiv_two_virtualizeCrossing` (unoriented Lemma 2.1).
-/

public section

namespace Papers.arxiv_2211_00459

open TauCeti Equiv Equiv.Perm

namespace Oriented

open TauCeti.OrientedPDCode Unoriented

/-! ### Helper lemmas for 1-component $H(2)$ arc reconnections -/

private theorem inr_ne_inr_of_ne {n : ℕ} {a b : Fin 4} (h : a ≠ b) :
    (Sum.inr a : Fin (4 * n) ⊕ Fin 4) ≠ .inr b :=
  Sum.inr_injective.ne h

/-- In a 1-component oriented virtual knot diagram (`D.componentCount = 1`), any two half-edges
with equal orientation lie in the same `componentPerm`-cycle. -/
private theorem sameCycle_of_componentCount_one_of_orientation_eq {k : ℕ}
    (D : OrientedPDCode k) (h1 : D.componentCount = 1) {p q : Fin (4 * k)}
    (hori : D.orientation p = D.orientation q) :
    D.toPDCode.componentPerm.SameCycle p q := by
  cases k with
  | zero => exact p.elim0
  | succ k =>
    have hpos : 0 < D.toPDCode.crossingComponentCount :=
      PDCode.crossingComponentCount_pos D.toPDCode (Nat.succ_ne_zero k)
    have hcc1 : D.toPDCode.crossingComponentCount = 1 := by
      have h1' :
          D.toPDCode.crossingComponentCount + D.toPDCode.crossinglessComponentCount = 1 := by
        simpa [PDCode.componentCount_eq] using h1
      omega
    have horb : orbitCount D.componentPermOutgoing ≤ 1 := by
      rw [D.orbitCount_componentPermOutgoing, hcc1]
    have hpow_out (m : ℤ) (x : {h : Fin (4 * (k + 1)) // D.orientation h = true}) :
        ((D.componentPermOutgoing ^ m) x).val = (D.toPDCode.componentPerm ^ m) x.val := by
      induction m using Int.induction_on with
      | zero => rfl
      | succ m ih =>
        simp only [add_comm (↑m : ℤ) 1, zpow_one_add, Perm.mul_apply,
          D.componentPermOutgoing_apply, ih]
      | pred m ih =>
        have hstep : D.componentPermOutgoing
            ((D.componentPermOutgoing ^ (-↑m - 1 : ℤ)) x) =
            (D.componentPermOutgoing ^ (-↑m : ℤ)) x := by
          rw [← Perm.mul_apply, ← zpow_one_add, show (1 : ℤ) + (-↑m - 1) = -↑m by omega]
        have hval := congrArg Subtype.val hstep
        simp only [D.componentPermOutgoing_apply, ih] at hval
        have hstep' : D.toPDCode.componentPerm
            ((D.toPDCode.componentPerm ^ (-↑m - 1 : ℤ)) x.val) =
            (D.toPDCode.componentPerm ^ (-↑m : ℤ)) x.val := by
          rw [← Perm.mul_apply, ← zpow_one_add, show (1 : ℤ) + (-↑m - 1) = -↑m by omega]
        exact D.toPDCode.componentPerm.injective (hval.trans hstep'.symm)
    have htrue : ∀ (a b : Fin (4 * (k + 1))), D.orientation a = true → D.orientation b = true →
        D.toPDCode.componentPerm.SameCycle a b := by
      intro a b ha hb
      obtain ⟨m, hm⟩ := orbitCount_le_one_iff.mp horb ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨m, (hpow_out m ⟨a, ha⟩).symm.trans (Subtype.ext_iff.mp hm)⟩
    cases hp : D.orientation p
    · have hp' : D.orientation (D.edgePair.val p) = true := by simp [hp]
      have hq' : D.orientation (D.edgePair.val q) = true := by simp [← hori, hp]
      have he := htrue (D.edgePair.val p) (D.edgePair.val q) hp' hq'
      rw [D.toPDCode.componentPerm_def] at he ⊢
      exact (D.toPDCode.isPerfectMatching_crossingTurn.involutive.sameCycle_apply_apply_iff
        D.toPDCode.edgePair.prop.involutive).mp he
    · exact htrue p q hp (hori ▸ hp)

/-- Any unoriented two-arc reconnection `D.reconnect p q` (`p ≠ q`, `p ≠ D.edgePair.val q`) that
preserves `componentCount` defines an unoriented $H(2)$-move. -/
private theorem unoriented_isHmMove_two_reconnect_of_componentCount_eq {k : ℕ}
    (D : PDCode k) {p q : Fin (4 * k)} (hpq : p ≠ q) (hpq' : p ≠ D.edgePair.val q)
    (hcc : (D.reconnect p q).componentCount = D.componentCount) :
    Unoriented.IsHmMove 2 ⟨k, D⟩ ⟨k, D.reconnect p q⟩ := by
  let emb : Fin 2 ↪ Fin (4 * k) :=
    { toFun := ![D.edgePair.val p, q]
      inj' i j hij := by
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd (D.edgePair.apply_eq_of_apply_eq hij) hpq'.symm
        · exact absurd (D.edgePair.apply_eq_of_apply_eq hij.symm) hpq'.symm
        · rfl }
  have he0 : emb 0 = D.edgePair.val p := rfl
  have he1 : emb 1 = q := rfl
  have hh : HasDistinctArcs D emb := by
    rw [Unoriented.hasDistinctArcs_iff]
    intro i j hij
    fin_cases i <;> fin_cases j
    · change emb 0 = D.edgePair.val (emb 0) at hij
      rw [he0] at hij; exact D.edgePair.apply_ne _ hij.symm
    · change emb 0 = D.edgePair.val (emb 1) at hij
      rw [he0, he1] at hij; exact hpq (D.edgePair.val.injective hij)
    · change emb 1 = D.edgePair.val (emb 0) at hij
      rw [he0, he1, D.edgePair.apply_apply] at hij; exact hpq hij.symm
    · change emb 1 = D.edgePair.val (emb 1) at hij
      rw [he1] at hij; exact D.edgePair.apply_ne q hij.symm
  have hrew : hmRewire D emb hh = D.reconnect p q := by
    rw [Unoriented.hmRewire_two_eq_reconnect, he0, he1, D.edgePair.apply_apply]
  refine Unoriented.isHmMove_mk_iff.mpr ⟨emb, hh, ?_, hrew.symm⟩
  rw [hrew]; exact hcc

private theorem oriented_virtualHmEquiv_two_of_unoriented_isHmMove {k : ℕ}
    (D D' : OrientedPDCode k) (h : Unoriented.IsHmMove 2 ⟨k, D.toPDCode⟩ ⟨k, D'.toPDCode⟩) :
    Oriented.VirtualHmEquiv 2 D D' :=
  (virtualHmEquiv_def 2 D D').mpr
    (Relation.EqvGen.rel _ _ (Or.inr ((isHmMove_def 2 ⟨k, D⟩ ⟨k, D'⟩).mpr h)))

/-- Reconnecting `a` and `b` when `P.componentPerm.SameCycle a b` and
`¬ P.componentPerm.SameCycle a (P.edgePair.val b)` joins `a` and `P.edgePair.val a` into a single
cycle of `(P.reconnect a b).componentPerm`. -/
private theorem sameCycle_reconnect_of_sameCycle_of_not_sameCycle {k : ℕ}
    (P : PDCode k) {a b : Fin (4 * k)} (hba : b ≠ a)
    (hab : P.componentPerm.SameCycle a b)
    (hnot_ab' : ¬ P.componentPerm.SameCycle a (P.edgePair.val b)) :
    (P.reconnect a b).componentPerm.SameCycle a (P.edgePair.val a) := by
  classical
  set a' := P.edgePair.val a
  set b' := P.edgePair.val b
  set Q := P.reconnect a b
  have hQ_ep : Q.edgePair = P.edgePair.reconnect a b := PDCode.reconnect_edgePair P a b
  have hQ_turn : Q.crossingTurn = P.crossingTurn := by
    rw [PDCode.crossingTurn_def, PDCode.crossingTurn_def, PDCode.reconnect_halfEdge]
  have ha'b : a' ≠ b := fun h ↦ by
    have h' : P.edgePair.val b = a := P.edgePair.apply_eq_of_apply_eq h
    exact hnot_ab' (h' ▸ SameCycle.refl _ b')
  have hb'a : b' ≠ a := fun h ↦ hnot_ab' (h ▸ SameCycle.refl _ b')
  have hb'a' : b' ≠ a' := P.edgePair.val.injective.ne hba
  have ha'b' : P.componentPerm.SameCycle a' b' := by
    rw [P.componentPerm_def] at hab ⊢
    exact (P.isPerfectMatching_crossingTurn.involutive.sameCycle_apply_apply_iff
      P.edgePair.prop.involutive).mpr hab
  have hQa : Q.componentPerm a = P.componentPerm b' := by
    rw [PDCode.componentPerm_apply, hQ_ep,
      PerfectMatching.reconnect_val_self hba, hQ_turn, PDCode.componentPerm_apply,
      P.edgePair.apply_apply]
  have hQ_other : ∀ x : Fin (4 * k), x ≠ a → x ≠ b → x ≠ a' → x ≠ b' →
      Q.componentPerm x = P.componentPerm x := by
    intro x hxa hxb hxa' hxb'
    rw [PDCode.componentPerm_apply, hQ_ep,
      PerfectMatching.reconnect_val_of_ne hxa hxb hxa' hxb', hQ_turn, PDCode.componentPerm_apply]
  have hex₁ : ∃ m : ℕ, 0 < m ∧ (P.componentPerm ^ m) b' = a' :=
    ha'b'.symm.exists_pos_pow_eq_of_mem_periodicPts (P.componentPerm.injective.mem_periodicPts b')
  let m₁ := Nat.find hex₁
  have hm₁_pos : 0 < m₁ := (Nat.find_spec hex₁).1
  have hm₁_eq : (P.componentPerm ^ m₁) b' = a' := (Nat.find_spec hex₁).2
  have hm₁_min : ∀ i, 0 < i → i < m₁ → (P.componentPerm ^ i) b' ≠ a' :=
    fun i hi him hc ↦ Nat.find_min hex₁ him ⟨hi, hc⟩
  have hw₁_b' : ∀ i, 0 < i → i < m₁ → (P.componentPerm ^ i) b' ≠ b' := fun i hi him hc ↦ by
    refine hm₁_min (m₁ - i) (by omega) (by omega) ?_
    have hadd : (P.componentPerm ^ (m₁ - i)) ((P.componentPerm ^ i) b') = a' := by
      rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel him.le]; exact hm₁_eq
    rwa [hc] at hadd
  have hw₁_a (i : ℕ) : (P.componentPerm ^ i) b' ≠ a := fun hc ↦
    hnot_ab' (SameCycle.symm ⟨(i : ℤ), by simpa using hc⟩)
  have hw₁_b (i : ℕ) : (P.componentPerm ^ i) b' ≠ b := fun hc ↦
    hnot_ab' (hab.trans (SameCycle.symm ⟨(i : ℤ), by simpa using hc⟩))
  have hpow₁ : ∀ j : ℕ, j + 1 ≤ m₁ →
      (Q.componentPerm ^ (j + 1)) a = (P.componentPerm ^ (j + 1)) b' := by
    intro j; induction j with
    | zero => intro _; simpa using hQa
    | succ j ih =>
      intro hjm; have hij := ih (by omega)
      have hstep := hQ_other ((P.componentPerm ^ (j + 1)) b')
        (hw₁_a (j + 1)) (hw₁_b (j + 1))
        (hm₁_min _ (by omega) (by omega)) (hw₁_b' _ (by omega) (by omega))
      rw [pow_succ', Perm.mul_apply, hij, hstep, ← Perm.mul_apply, ← pow_succ']
  refine ⟨(m₁ : ℤ), ?_⟩
  rw [zpow_natCast]
  have hm1 : m₁ - 1 + 1 = m₁ := by omega
  have h := hpow₁ (m₁ - 1) (by omega); rwa [hm1, hm₁_eq] at h

/-- Reconnecting `(a₁, b₁)` and then `(a₁', b₂)` on six pairwise distinct elements
`a₁, b₁, a₁', b₁', b₂, b₂'` with `M.val a₁ = a₁'`, `M.val b₁ = b₁'`, `M.val b₂ = b₂'`
replaces those three pairs by `{a₁, b₁}`, `{a₁', b₂}`, `{b₁', b₂'}` and fixes all other values. -/
private theorem reconnect_two_six_val {α : Type*} [DecidableEq α] (M : PerfectMatching α)
    {a₁ b₁ a₁' b₁' b₂ b₂' : α}
    (ha₁b₁ : a₁ ≠ b₁) (ha₁a₁' : a₁ ≠ a₁') (ha₁b₁' : a₁ ≠ b₁') (ha₁b₂ : a₁ ≠ b₂)
    (ha₁b₂' : a₁ ≠ b₂') (hb₁a₁' : b₁ ≠ a₁') (hb₁b₁' : b₁ ≠ b₁') (hb₁b₂ : b₁ ≠ b₂)
    (hb₁b₂' : b₁ ≠ b₂') (ha₁'b₂ : a₁' ≠ b₂) (hb₁'b₂ : b₁' ≠ b₂)
    (hma₁ : M.val a₁ = a₁') (hmb₁ : M.val b₁ = b₁') (hmb₂ : M.val b₂ = b₂') :
    let M₂ := (M.reconnect a₁ b₁).reconnect a₁' b₂
    M₂.val a₁ = b₁ ∧ M₂.val b₁ = a₁ ∧
      M₂.val a₁' = b₂ ∧ M₂.val b₂ = a₁' ∧
      M₂.val b₁' = b₂' ∧ M₂.val b₂' = b₁' ∧
      ∀ z : α, z ≠ a₁ → z ≠ b₁ → z ≠ a₁' → z ≠ b₁' → z ≠ b₂ → z ≠ b₂' → M₂.val z = M.val z := by
  dsimp only
  set M₁ := M.reconnect a₁ b₁
  have hM₁_a₁ : M₁.val a₁ = b₁ := PerfectMatching.reconnect_val_self ha₁b₁.symm
  have hM₁_b₁ : M₁.val b₁ = a₁ := PerfectMatching.reconnect_val_right ha₁b₁.symm
  have hM₁_a₁' : M₁.val a₁' = b₁' := by
    rw [← hma₁, PerfectMatching.reconnect_val_val_self ha₁b₁.symm, hmb₁]
  have hM₁_b₁' : M₁.val b₁' = a₁' := by
    rw [← hmb₁, PerfectMatching.reconnect_val_val_right ha₁b₁.symm, hma₁]
  have hM₁_b₂ : M₁.val b₂ = b₂' := by
    rw [PerfectMatching.reconnect_val_of_ne ha₁b₂.symm hb₁b₂.symm
      (hma₁ ▸ ha₁'b₂.symm) (hmb₁ ▸ hb₁'b₂.symm), hmb₂]
  have hM₁_b₂' : M₁.val b₂' = b₂ := by
    rw [← hM₁_b₂, PerfectMatching.apply_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [PerfectMatching.reconnect_val_of_ne ha₁a₁' ha₁b₂ (hM₁_a₁' ▸ ha₁b₁') (hM₁_b₂ ▸ ha₁b₂'),
      hM₁_a₁]
  · rw [PerfectMatching.reconnect_val_of_ne hb₁a₁' hb₁b₂ (hM₁_a₁' ▸ hb₁b₁') (hM₁_b₂ ▸ hb₁b₂'),
      hM₁_b₁]
  · exact PerfectMatching.reconnect_val_self ha₁'b₂.symm
  · exact PerfectMatching.reconnect_val_right ha₁'b₂.symm
  · rw [← hM₁_a₁', PerfectMatching.reconnect_val_val_self ha₁'b₂.symm, hM₁_b₂]
  · rw [← hM₁_b₂, PerfectMatching.reconnect_val_val_right ha₁'b₂.symm, hM₁_a₁']
  · intro z hza₁ hzb₁ hza₁' hzb₁' hzb₂ hzb₂'
    have hzM₁ : M₁.val z = M.val z := by
      rw [PerfectMatching.reconnect_val_of_ne hza₁ hzb₁ (hma₁ ▸ hza₁') (hmb₁ ▸ hzb₁')]
    rw [PerfectMatching.reconnect_val_of_ne hza₁' hzb₂ (hM₁_a₁' ▸ hzb₁') (hM₁_b₂ ▸ hzb₂'), hzM₁]

/-- Two component-preserving `H(2)`-reconnections followed by a generalized Reidemeister equivalence
to `virtualizeCrossing D (Fin.last n)` realize `Oriented.VirtualHmEquiv 2`. -/
private theorem virtualHmEquiv_two_of_two_reconnects {n : ℕ}
    (D W : OrientedPDCode (n + 1))
    {a₁ b₁ a₂ b₂ : Fin (4 * (n + 1))}
    (hab₁ : a₁ ≠ b₁) (hab₁' : a₁ ≠ D.toPDCode.edgePair.val b₁)
    (hcyc₁ : D.toPDCode.componentPerm.SameCycle a₁ b₁)
    (hab₂ : a₂ ≠ b₂) (hab₂' : a₂ ≠ (D.toPDCode.reconnect a₁ b₁).edgePair.val b₂)
    (hcyc₂ : (D.toPDCode.reconnect a₁ b₁).componentPerm.SameCycle a₂ b₂)
    (hW_pd : (D.toPDCode.reconnect a₁ b₁).reconnect a₂ b₂ = W.toPDCode)
    (hWV : VirtualReidemeisterEquiv W (virtualizeCrossing D (Fin.last n))) :
    Oriented.VirtualHmEquiv 2 D (virtualizeCrossing D (Fin.last n)) := by
  obtain ⟨P₁, hP₁⟩ : ∃ P₁ : PDCode (n + 1), P₁ = D.toPDCode.reconnect a₁ b₁ := ⟨_, rfl⟩
  have hcc₁ : P₁.componentCount = D.toPDCode.componentCount := by
    rw [hP₁]; exact Unoriented.componentCount_reconnect_of_sameCycle D.toPDCode hcyc₁
  have hmv₁ : Unoriented.IsHmMove 2 ⟨n + 1, D.toPDCode⟩ ⟨n + 1, P₁⟩ := by
    rw [hP₁]
    exact unoriented_isHmMove_two_reconnect_of_componentCount_eq D.toPDCode hab₁ hab₁'
      (hP₁ ▸ hcc₁)
  obtain ⟨O₁, hO₁⟩ := Unoriented.exists_orientedPDCode P₁
  have heq₁ : Oriented.VirtualHmEquiv 2 D O₁ :=
    oriented_virtualHmEquiv_two_of_unoriented_isHmMove D O₁ (hO₁.symm ▸ hmv₁)
  have hcc₂ : W.toPDCode.componentCount = P₁.componentCount := by
    rw [← hW_pd, hP₁]
    exact Unoriented.componentCount_reconnect_of_sameCycle (D.toPDCode.reconnect a₁ b₁) hcyc₂
  have hmv₂ : Unoriented.IsHmMove 2 ⟨n + 1, O₁.toPDCode⟩ ⟨n + 1, W.toPDCode⟩ := by
    rw [hO₁, hP₁, ← hW_pd]
    exact unoriented_isHmMove_two_reconnect_of_componentCount_eq _ hab₂ hab₂'
      (by rw [hW_pd, ← hP₁]; exact hcc₂)
  have heq₂ : Oriented.VirtualHmEquiv 2 O₁ W :=
    oriented_virtualHmEquiv_two_of_unoriented_isHmMove O₁ W hmv₂
  exact VirtualHmEquiv.trans heq₁
    (VirtualHmEquiv.trans heq₂ (VirtualReidemeisterEquiv.toVirtualSHmEquiv 2 hWV).toVirtualHmEquiv)

/-! ### Lemma 2.1: Crossing virtualization for 1-component virtual knots -/

private theorem virtualHmEquiv_two_virtualizeCrossing_last_of_halfEdge_one {n : ℕ}
    (D : OrientedPDCode (n + 1)) (h1 : D.componentCount = 1) (hhalf : D.halfEdge = 1) :
    Oriented.VirtualHmEquiv 2 D (virtualizeCrossing D (Fin.last n)) := by
  let e := PDCode.halfEdgeSuccEquiv n
  let V := virtualizeCrossing D (Fin.last n)
  let b := D.overPair (Fin.last n)
  have hV_pd : V.toPDCode = Unoriented.virtualizeCrossing D.toPDCode (Fin.last n) :=
    toPDCode_virtualizeCrossing D (Fin.last n)
  have hslot_inl (x : Fin (4 * n)) :
      virtSlotEquiv D.toPDCode (Fin.last n) (.inl x) = e (.inl x) := by
    obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective x
    rw [virtSlotEquiv_inl, PDCode.crossing_apply, hhalf, Perm.one_apply, Fin.succAbove_last]
    exact PDCode.crossingSlotEquiv_succ_castSucc i s
  have hslot_inr (s : Fin 4) :
      virtSlotEquiv D.toPDCode (Fin.last n) (.inr s) = e (.inr s) := by
    rw [virtSlotEquiv_inr, PDCode.crossing_apply, hhalf, Perm.one_apply]
    exact PDCode.crossingSlotEquiv_succ_last s
  have hcr_last (s : Fin 4) : D.toPDCode.crossing (Fin.last n) s = e (.inr s) := by
    rw [PDCode.crossing_apply, hhalf, Perm.one_apply]
    exact PDCode.crossingSlotEquiv_succ_last s
  have hturn_last (s : Fin 4) :
      D.toPDCode.crossingTurn (e (.inr s)) = e (.inr (PDCode.oppositeCrossingSlot s)) := by
    have h1' :
        e (.inr s) = D.toPDCode.halfEdge (PDCode.crossingSlotEquiv (n + 1) (Fin.last n, s)) := by
      rw [hhalf, Perm.one_apply]; exact (PDCode.crossingSlotEquiv_succ_last s).symm
    rw [h1', PDCode.crossingTurn_crossing]
    exact hcr_last (PDCode.oppositeCrossingSlot s)
  have ho_opp (s : Fin 4) :
      D.orientation (e (.inr (PDCode.oppositeCrossingSlot s))) = !D.orientation (e (.inr s)) := by
    have h := D.orientation_oppositeCrossingSlot (Fin.last n) s
    rw [← PDCode.crossing_apply, ← PDCode.crossing_apply, hcr_last, hcr_last] at h
    cases h0 : D.orientation (e (.inr (PDCode.oppositeCrossingSlot s))) <;>
      cases h1' : D.orientation (e (.inr s)) <;> simp_all
  by_cases hself : ∃ s t : Fin 4,
      D.edgePair.val (e (.inr s)) = e (.inr t)
  · obtain ⟨s, t, hst⟩ := hself
    have hadj : t ≠ PDCode.oppositeCrossingSlot s := by
      intro ht_opp
      have hopp_opp : PDCode.oppositeCrossingSlot (PDCode.oppositeCrossingSlot s) = s := by
        simp only [PDCode.oppositeCrossingSlot_apply]
        fin_cases s <;> decide
      have hfix : D.toPDCode.componentPerm (e (.inr s)) = e (.inr s) := by
        rw [PDCode.componentPerm_apply, hst, ht_opp, hturn_last, hopp_opp]
      have hex_other : ∃ q : Fin 4,
          q ≠ s ∧ D.orientation (e (.inr s)) = D.orientation (e (.inr q)) := by
        have hopp1 : PDCode.oppositeCrossingSlot (s + 1) = s + 3 := by
          simp only [PDCode.oppositeCrossingSlot_apply]
          fin_cases s <;> decide
        have hne1 : s + 1 ≠ s := by fin_cases s <;> decide
        have hne3 : s + 3 ≠ s := by fin_cases s <;> decide
        have ho13 := ho_opp (s + 1)
        rw [hopp1] at ho13
        rcases eq_or_ne (D.orientation (e (.inr s))) (D.orientation (e (.inr (s + 1)))) with
          h1' | h1'
        · exact ⟨s + 1, hne1, h1'⟩
        · refine ⟨s + 3, hne3, ?_⟩
          rw [ho13]
          cases h_s : D.orientation (e (.inr s)) <;>
            cases h_1 : D.orientation (e (.inr (s + 1))) <;> simp_all
      obtain ⟨q, hqs, hori_sq⟩ := hex_other
      have hcyc : D.toPDCode.componentPerm.SameCycle (e (.inr s)) (e (.inr q)) :=
        sameCycle_of_componentCount_one_of_orientation_eq D h1 hori_sq
      have heq_sq : e (.inr s) = e (.inr q) := by
        obtain ⟨m, hm⟩ := hcyc
        have hpow : ∀ z : ℤ, (D.toPDCode.componentPerm ^ z) (e (.inr s)) = e (.inr s) := by
          intro z
          induction z using Int.induction_on with
          | zero => rfl
          | succ z ih => rw [add_comm (↑z : ℤ) 1, zpow_one_add, Perm.mul_apply, ih, hfix]
          | pred z ih =>
            have hstep : D.toPDCode.componentPerm
                ((D.toPDCode.componentPerm ^ (-↑z - 1 : ℤ)) (e (.inr s))) =
                (D.toPDCode.componentPerm ^ (-↑z : ℤ)) (e (.inr s)) := by
              rw [← Perm.mul_apply, ← zpow_one_add, show (1 : ℤ) + (-↑z - 1) = -↑z by omega]
            rw [ih] at hstep
            exact D.toPDCode.componentPerm.injective (hstep.trans hfix.symm)
        rw [← hm, hpow m]
      exact hqs (Sum.inr.inj (e.injective heq_sq)).symm
    exact (VirtualReidemeisterEquiv.toVirtualSHmEquiv 2
      (virtualReidemeisterEquiv_virtualizeCrossing_last_of_adjSelfEdge D hhalf
        ⟨s, t, hadj, hst⟩)).toVirtualHmEquiv
  · push Not at hself
    have hex_ext (s : Fin 4) : ∃ u : Fin (4 * n), D.edgePair.val (e (.inr s)) = e (.inl u) := by
      obtain ⟨w, hw⟩ := e.surjective (D.edgePair.val (e (.inr s)))
      rcases w with u | t
      · exact ⟨u, hw.symm⟩
      · exact absurd hw.symm (hself s t)
    obtain ⟨u₀, hp₀⟩ := hex_ext 0
    obtain ⟨v₀, hq₀⟩ := hex_ext 2
    obtain ⟨u₁, hp₁⟩ := hex_ext 1
    obtain ⟨v₁, hq₁⟩ := hex_ext 3
    have huv_ne : u₀ ≠ v₀ ∧ u₀ ≠ u₁ ∧ u₀ ≠ v₁ ∧ v₀ ≠ u₁ ∧ v₀ ≠ v₁ ∧ u₁ ≠ v₁ := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; subst h
        have := D.edgePair.val.injective (hp₀.trans hq₀.symm)
        exact e.injective.ne (Sum.inr_injective.ne (by decide)) this
      · intro h; subst h
        have := D.edgePair.val.injective (hp₀.trans hp₁.symm)
        exact e.injective.ne (Sum.inr_injective.ne (by decide)) this
      · intro h; subst h
        have := D.edgePair.val.injective (hp₀.trans hq₁.symm)
        exact e.injective.ne (Sum.inr_injective.ne (by decide)) this
      · intro h; subst h
        have := D.edgePair.val.injective (hq₀.trans hp₁.symm)
        exact e.injective.ne (Sum.inr_injective.ne (by decide)) this
      · intro h; subst h
        have := D.edgePair.val.injective (hq₀.trans hq₁.symm)
        exact e.injective.ne (Sum.inr_injective.ne (by decide)) this
      · intro h; subst h
        have := D.edgePair.val.injective (hp₁.trans hq₁.symm)
        exact e.injective.ne (Sum.inr_injective.ne (by decide)) this
    rcases huv_ne with ⟨hu₀v₀, hu₀u₁, hu₀v₁, hv₀u₁, hv₀v₁, hu₁v₁⟩
    have hm_slot : ∀ s : Fin 4,
        (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr s) =
          .inl (![u₀, u₁, v₀, v₁] s) := fun s ↦ by
      rw [virtSlotMatching_val, Equiv.permCongr_apply, Equiv.symm_symm, hslot_inr,
        Equiv.symm_apply_eq, hslot_inl]
      fin_cases s <;> simp [hp₀, hp₁, hq₀, hq₁]
    have hm_slot_0 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 0) = .inl u₀ :=
      hm_slot 0
    have hm_slot_2 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 2) = .inl v₀ :=
      hm_slot 2
    have h02 : (Sum.inr 2 : Fin (4 * n) ⊕ Fin 4) ≠ .inr 0 := Sum.inr_injective.ne (by decide)
    have h13 : (Sum.inr 3 : Fin (4 * n) ⊕ Fin 4) ≠ .inr 1 := Sum.inr_injective.ne (by decide)
    have h_not_loop : detachedVirtualCircleCount D.toPDCode (Fin.last n) = 0 := by
      simp [detachedVirtualCircleCount_def, virtPinchedOnce_def, hm_slot 0, hm_slot 1, hm_slot 2,
        PerfectMatching.reconnect_val_of_ne]
    have hV_half : V.toPDCode.halfEdge = 1 := by
      rw [hV_pd, Unoriented.virtualizeCrossing_halfEdge]
    have hV_cc : V.toPDCode.crossinglessComponentCount = D.toPDCode.crossinglessComponentCount := by
      rw [hV_pd, Unoriented.virtualizeCrossing_crossinglessComponentCount, h_not_loop, add_zero]
    have hp1_1 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 1) = .inl u₁ := by
      rw [virtPinchedOnce_def,
        PerfectMatching.reconnect_val_of_ne (inr_ne_inr_of_ne (by decide))
          (inr_ne_inr_of_ne (by decide))
          (by rw [hm_slot 0]; exact Sum.inr_ne_inl)
          (by rw [hm_slot 2]; exact Sum.inr_ne_inl),
        hm_slot 1]; rfl
    have hp1_3 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 3) = .inl v₁ := by
      rw [virtPinchedOnce_def,
        PerfectMatching.reconnect_val_of_ne (inr_ne_inr_of_ne (by decide))
          (inr_ne_inr_of_ne (by decide))
          (by rw [hm_slot 0]; exact Sum.inr_ne_inl)
          (by rw [hm_slot 2]; exact Sum.inr_ne_inl),
        hm_slot 3]; rfl
    have hV_ep_u0 : V.toPDCode.edgePair.val u₀ = v₀ := by
      apply Sum.inl_injective (β := Fin 4)
      have hv : (virtPinchedTwice D.toPDCode (Fin.last n)).val (.inl u₀) =
          .inl (V.toPDCode.edgePair.val u₀) := by
        rw [virtPinchedTwice_val, Perm.sumCongr_apply, Sum.map_inl, hV_pd]
      rw [← hv, virtPinchedTwice_def]
      have hp1_u0 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inl u₀) = .inl v₀ := by
        rw [virtPinchedOnce_def, ← hm_slot_0, PerfectMatching.reconnect_val_val_self h02,
          hm_slot_2]
      rw [PerfectMatching.reconnect_val_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
        (by rw [hp1_1]; exact Sum.inl_injective.ne hu₀u₁)
        (by rw [hp1_3]; exact Sum.inl_injective.ne hu₀v₁), hp1_u0]
    have hV_ep_v0 : V.toPDCode.edgePair.val v₀ = u₀ :=
      V.toPDCode.edgePair.apply_eq_of_apply_eq hV_ep_u0
    have hV_ep_u1 : V.toPDCode.edgePair.val u₁ = v₁ := by
      apply Sum.inl_injective (β := Fin 4)
      have hv : (virtPinchedTwice D.toPDCode (Fin.last n)).val (.inl u₁) =
          .inl (V.toPDCode.edgePair.val u₁) := by
        rw [virtPinchedTwice_val, Perm.sumCongr_apply, Sum.map_inl, hV_pd]
      rw [← hv, virtPinchedTwice_def, ← hp1_1, PerfectMatching.reconnect_val_val_self h13, hp1_3]
    have hV_ep_v1 : V.toPDCode.edgePair.val v₁ = u₁ :=
      V.toPDCode.edgePair.apply_eq_of_apply_eq hV_ep_u1
    have hV_ep_other : ∀ x : Fin (4 * n),
        x ≠ u₀ → x ≠ u₁ → x ≠ v₀ → x ≠ v₁ →
        e (.inl (V.toPDCode.edgePair.val x)) = D.toPDCode.edgePair.val (e (.inl x)) := by
      intro x hxu₀ hxu₁ hxv₀ hxv₁
      have hm_x : ∃ y : Fin (4 * n),
          (virtSlotMatching D.toPDCode (Fin.last n)).val (.inl x) = .inl y := by
        rcases hm : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inl x) with y | s
        · exact ⟨y, rfl⟩
        · exfalso
          have hxs := (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hm
          rw [hm_slot s] at hxs
          have hx_eq := Sum.inl.inj hxs
          fin_cases s <;> simp_all
      obtain ⟨y, hy⟩ := hm_x
      have hy_ed : D.toPDCode.edgePair.val (e (.inl x)) = e (.inl y) := by
        rw [virtSlotMatching_val, Equiv.permCongr_apply, Equiv.symm_symm, hslot_inl,
          Equiv.symm_apply_eq, hslot_inl] at hy
        exact hy
      have hm_ne_inl : ∀ q : Fin 4,
          (Sum.inl x : Fin (4 * n) ⊕ Fin 4) ≠
            (virtSlotMatching D.toPDCode (Fin.last n)).val (Sum.inr q) := by
        intro q hq
        rw [hm_slot q] at hq
        have hx_eq := Sum.inl.inj hq
        fin_cases q <;> simp_all
      have hp1_x : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inl x) = .inl y := by
        rw [virtPinchedOnce_def,
          PerfectMatching.reconnect_val_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
            (hm_ne_inl 0) (hm_ne_inl 2), hy]
      have hp1_ne_inl : ∀ q : Fin 4,
          (Sum.inl x : Fin (4 * n) ⊕ Fin 4) ≠
            (virtPinchedOnce D.toPDCode (Fin.last n)).val (Sum.inr q) := fun q hq ↦
        Sum.inr_ne_inl (((virtPinchedOnce D.toPDCode (Fin.last n)).apply_eq_of_apply_eq
          hq.symm).symm.trans hp1_x)
      have hp2_x : (virtPinchedTwice D.toPDCode (Fin.last n)).val (.inl x) = .inl y := by
        rw [virtPinchedTwice_def,
          PerfectMatching.reconnect_val_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
            (hp1_ne_inl 1) (hp1_ne_inl 3), hp1_x]
      have hv_x : (virtPinchedTwice D.toPDCode (Fin.last n)).val (.inl x) =
          .inl (V.toPDCode.edgePair.val x) := by
        rw [virtPinchedTwice_val, Perm.sumCongr_apply, Sum.map_inl, hV_pd]
      have hVy : V.toPDCode.edgePair.val x = y := Sum.inl.inj (hv_x.symm.trans hp2_x)
      rw [hVy, hy_ed]
    have ho_2 : D.orientation (e (.inr 2)) = !D.orientation (e (.inr 0)) := by
      have h := ho_opp 0
      have hopp0 : PDCode.oppositeCrossingSlot 0 = 2 := by simp [PDCode.oppositeCrossingSlot_apply]
      rwa [hopp0] at h
    have ho_3 : D.orientation (e (.inr 3)) = !D.orientation (e (.inr 1)) := by
      have h := ho_opp 1
      have hopp1 : PDCode.oppositeCrossingSlot 1 = 3 := by simp [PDCode.oppositeCrossingSlot_apply]
      rwa [hopp1] at h
    have ho_v1 : D.orientation (e (.inl v₁)) = D.orientation (e (.inr 1)) := by
      have h := D.orientation_edgePair (e (.inr 3))
      rw [hq₁, ho_3, Bool.not_not] at h
      exact h
    rcases eq_or_ne (D.orientation (e (.inr 1))) (D.orientation (e (.inr 0))) with
      hori01 | hori01_ne
    · -- Case 1: `D.orientation (e (.inr 1)) = D.orientation (e (.inr 0))`.
      have hori23 : D.orientation (e (.inr 2)) = D.orientation (e (.inr 3)) := by
        rw [ho_2, ho_3, hori01]
      have hcyc23 : D.toPDCode.componentPerm.SameCycle (e (.inr 2)) (e (.inr 3)) :=
        sameCycle_of_componentCount_one_of_orientation_eq D h1 hori23
      have hne23 : e (.inr 2) ≠ e (.inr 3) := e.injective.ne (inr_ne_inr_of_ne (by decide))
      have hne23' : e (.inr 2) ≠ D.toPDCode.edgePair.val (e (.inr 3)) := by
        rw [hq₁]; exact e.injective.ne Sum.inr_ne_inl
      have hnot_2v1 :
          ¬ D.toPDCode.componentPerm.SameCycle (e (.inr 2))
            (D.toPDCode.edgePair.val (e (.inr 3))) := by
        intro hc
        have heq := orientation_eq_of_sameCycle_componentPerm D hc
        rw [hq₁, ho_v1, hori01, ho_2] at heq
        cases D.orientation (e (.inr 0)) <;> simp at heq
      have hcyc_2_v0 :
          (D.toPDCode.reconnect (e (.inr 2)) (e (.inr 3))).componentPerm.SameCycle
            (e (.inr 2)) (e (.inl v₀)) := by
        rw [← hq₀]
        exact sameCycle_reconnect_of_sameCycle_of_not_sameCycle
          D.toPDCode hne23.symm hcyc23 hnot_2v1
      have hstep_2_1 :
          (D.toPDCode.reconnect (e (.inr 2)) (e (.inr 3))).componentPerm (e (.inr 2)) =
            e (.inr 1) := by
        rw [PDCode.componentPerm_apply, PDCode.reconnect_edgePair,
          PerfectMatching.reconnect_val_self hne23.symm, PDCode.crossingTurn_def,
          PDCode.reconnect_halfEdge, ← PDCode.crossingTurn_def, hturn_last 3]
        have hopp3 : PDCode.oppositeCrossingSlot 3 = 1 := by
          simp [PDCode.oppositeCrossingSlot_apply]
        rw [hopp3]
      have hcyc_v0_1 :
          (D.toPDCode.reconnect (e (.inr 2)) (e (.inr 3))).componentPerm.SameCycle
            (e (.inl v₀)) (e (.inr 1)) :=
        hcyc_2_v0.symm.trans ⟨1, by simpa using hstep_2_1⟩
      have hne_v0_1 : e (.inl v₀) ≠ e (.inr 1) := e.injective.ne Sum.inl_ne_inr
      have hP₁_1 :
          (D.toPDCode.reconnect (e (.inr 2)) (e (.inr 3))).edgePair.val (e (.inr 1)) =
            e (.inl u₁) := by
        rw [PDCode.reconnect_edgePair,
          PerfectMatching.reconnect_val_of_ne (e.injective.ne (inr_ne_inr_of_ne (by decide)))
            (e.injective.ne (inr_ne_inr_of_ne (by decide)))
            (by rw [hq₀]; exact e.injective.ne Sum.inr_ne_inl)
            (by rw [hq₁]; exact e.injective.ne Sum.inr_ne_inl), hp₁]
      have hne_v0_1' :
          e (.inl v₀) ≠
            (D.toPDCode.reconnect (e (.inr 2)) (e (.inr 3))).edgePair.val (e (.inr 1)) := by
        rw [hP₁_1]; exact e.injective.ne (Sum.inl_injective.ne hv₀u₁)
      let W : OrientedPDCode (n + 1) := V.reidemeisterOne u₀ b
      have hW_half : W.toPDCode.halfEdge = 1 := by
        ext z; dsimp only [W]
        simp [toPDCode_reidemeisterOne, PDCode.reidemeisterOne_halfEdge, hV_half,
          Equiv.permCongr_apply]
      have hsix := reconnect_two_six_val D.toPDCode.edgePair
        hne23 (e.injective.ne Sum.inr_ne_inl) (e.injective.ne Sum.inr_ne_inl)
        (e.injective.ne (inr_ne_inr_of_ne (by decide))) (e.injective.ne Sum.inr_ne_inl)
        (e.injective.ne Sum.inr_ne_inl) (e.injective.ne Sum.inr_ne_inl)
        (e.injective.ne (inr_ne_inr_of_ne (by decide))) (e.injective.ne Sum.inr_ne_inl)
        hne_v0_1 (e.injective.ne Sum.inl_ne_inr)
        hq₀ hq₁ hp₁
      rcases hsix with ⟨hs2, hs3, hsv0, hs1, hsv1, hsu1, hs_other⟩
      refine virtualHmEquiv_two_of_two_reconnects D W hne23 hne23' hcyc23
        hne_v0_1 hne_v0_1' hcyc_v0_1 ?_
        ((virtualReidemeisterEquiv_def _ _).mpr
          (Relation.EqvGen.symm _ _
            (Relation.EqvGen.rel _ _ (IsVirtualReidemeisterMove.reidemeisterOne V u₀ b))))
      refine PDCode.ext ?_ ?_ ?_ (funext fun j ↦ ?_)
      · rw [PDCode.reconnect_halfEdge, PDCode.reconnect_halfEdge, hhalf, hW_half]
      · apply Subtype.ext; refine Equiv.ext fun z ↦ ?_
        obtain ⟨w, rfl⟩ := e.surjective z
        rw [PDCode.reconnect_edgePair, PDCode.reconnect_edgePair]
        rcases w with x | s
        · by_cases hxu0 : x = u₀
          · subst x
            have hw : W.toPDCode.edgePair.val (e (.inl u₀)) = e (.inr 0) := by simp [W, e]
            rw [hw, hs_other _ (e.injective.ne Sum.inl_ne_inr) (e.injective.ne Sum.inl_ne_inr)
              (e.injective.ne (Sum.inl_injective.ne hu₀v₀))
              (e.injective.ne (Sum.inl_injective.ne hu₀v₁))
              (e.injective.ne Sum.inl_ne_inr)
              (e.injective.ne (Sum.inl_injective.ne hu₀u₁)),
              D.edgePair.apply_eq_of_apply_eq hp₀]
          · by_cases hxv0 : x = v₀
            · subst x
              have hw : W.toPDCode.edgePair.val (e (.inl v₀)) = e (.inr 1) := by
                rw [← hV_ep_u0]; simp [W, e]
              rw [hw, hsv0]
            · by_cases hxu1 : x = u₁
              · subst x
                have hw : W.toPDCode.edgePair.val (e (.inl u₁)) = e (.inl v₁) := by
                  dsimp only [W, e]; rw [toPDCode_reidemeisterOne,
                    PDCode.reidemeisterOne_edgePair_inl_of_ne V.toPDCode u₀ b hxu0
                      (hV_ep_u0 ▸ hxv0), hV_ep_u1]
                rw [hw, hsu1]
              · by_cases hxv1 : x = v₁
                · subst x
                  have hw : W.toPDCode.edgePair.val (e (.inl v₁)) = e (.inl u₁) := by
                    dsimp only [W, e]; rw [toPDCode_reidemeisterOne,
                      PDCode.reidemeisterOne_edgePair_inl_of_ne V.toPDCode u₀ b hxu0
                        (hV_ep_u0 ▸ hxv0), hV_ep_v1]
                  rw [hw, hsv1]
                · have hw : W.toPDCode.edgePair.val (e (.inl x)) =
                      e (.inl (V.toPDCode.edgePair.val x)) := by
                    dsimp only [W, e]; rw [toPDCode_reidemeisterOne]
                    exact PDCode.reidemeisterOne_edgePair_inl_of_ne V.toPDCode u₀ b hxu0
                      (hV_ep_u0 ▸ hxv0)
                  rw [hw, hV_ep_other x hxu0 hxu1 hxv0 hxv1,
                    hs_other _ (e.injective.ne Sum.inl_ne_inr) (e.injective.ne Sum.inl_ne_inr)
                      (e.injective.ne (Sum.inl_injective.ne hxv0))
                      (e.injective.ne (Sum.inl_injective.ne hxv1))
                      (e.injective.ne Sum.inl_ne_inr)
                      (e.injective.ne (Sum.inl_injective.ne hxu1))]
        · fin_cases s <;> dsimp only
          · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl]
            have hw : W.toPDCode.edgePair.val (e (.inr 0)) = e (.inl u₀) := by simp [W, e]
            rw [hw, hs_other _ (e.injective.ne (inr_ne_inr_of_ne (by decide)))
              (e.injective.ne (inr_ne_inr_of_ne (by decide)))
              (e.injective.ne Sum.inr_ne_inl) (e.injective.ne Sum.inr_ne_inl)
              (e.injective.ne (inr_ne_inr_of_ne (by decide))) (e.injective.ne Sum.inr_ne_inl), hp₀]
          · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl]
            have hw : W.toPDCode.edgePair.val (e (.inr 1)) = e (.inl v₀) := by
              rw [← hV_ep_u0]; simp [W, e]
            rw [hw, hs1]
          · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl]
            have hw : W.toPDCode.edgePair.val (e (.inr 2)) = e (.inr 3) := by simp [W, e]
            rw [hw, hs2]
          · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl]
            have hw : W.toPDCode.edgePair.val (e (.inr 3)) = e (.inr 2) := by simp [W, e]
            rw [hw, hs3]
      · rw [PDCode.reconnect_crossinglessComponentCount,
          PDCode.reconnect_crossinglessComponentCount, hV_cc.symm]
        dsimp only [W]
        rw [toPDCode_reidemeisterOne, PDCode.reidemeisterOne_crossinglessComponentCount]
      · rw [PDCode.reconnect_overPair, PDCode.reconnect_overPair]
        induction j using Fin.lastCases with
        | last => simp [W, b]
        | cast i =>
          dsimp only [W, V, b]
          rw [toPDCode_reidemeisterOne, PDCode.reidemeisterOne_overPair_castSucc,
            toPDCode_virtualizeCrossing, Unoriented.virtualizeCrossing_overPair, Fin.succAbove_last]
    · -- Case 2: `D.orientation (e (.inr 1)) ≠ D.orientation (e (.inr 0))`, so `s₁ = 3`.
      have hori03 : D.orientation (e (.inr 0)) = D.orientation (e (.inr 3)) := by
        rw [ho_3]
        cases h0 : D.orientation (e (.inr 0)) <;>
          cases h1' : D.orientation (e (.inr 1)) <;> simp_all
      have hcyc03 : D.toPDCode.componentPerm.SameCycle (e (.inr 0)) (e (.inr 3)) :=
        sameCycle_of_componentCount_one_of_orientation_eq D h1 hori03
      have hne03 : e (.inr 0) ≠ e (.inr 3) := e.injective.ne (inr_ne_inr_of_ne (by decide))
      have hne03' : e (.inr 0) ≠ D.toPDCode.edgePair.val (e (.inr 3)) := by
        rw [hq₁]; exact e.injective.ne Sum.inr_ne_inl
      have hnot_0v1 :
          ¬ D.toPDCode.componentPerm.SameCycle (e (.inr 0))
            (D.toPDCode.edgePair.val (e (.inr 3))) := by
        intro hc
        have heq := orientation_eq_of_sameCycle_componentPerm D hc
        rw [hq₁, ho_v1] at heq
        exact hori01_ne heq.symm
      have hcyc_0_u0 :
          (D.toPDCode.reconnect (e (.inr 0)) (e (.inr 3))).componentPerm.SameCycle
            (e (.inr 0)) (e (.inl u₀)) := by
        rw [← hp₀]
        exact sameCycle_reconnect_of_sameCycle_of_not_sameCycle
          D.toPDCode hne03.symm hcyc03 hnot_0v1
      have hstep_0_1 :
          (D.toPDCode.reconnect (e (.inr 0)) (e (.inr 3))).componentPerm (e (.inr 0)) =
            e (.inr 1) := by
        rw [PDCode.componentPerm_apply, PDCode.reconnect_edgePair,
          PerfectMatching.reconnect_val_self hne03.symm, PDCode.crossingTurn_def,
          PDCode.reconnect_halfEdge, ← PDCode.crossingTurn_def, hturn_last 3]
        have hopp3 : PDCode.oppositeCrossingSlot 3 = 1 := by
          simp [PDCode.oppositeCrossingSlot_apply]
        rw [hopp3]
      have hcyc_u0_1 :
          (D.toPDCode.reconnect (e (.inr 0)) (e (.inr 3))).componentPerm.SameCycle
            (e (.inl u₀)) (e (.inr 1)) :=
        hcyc_0_u0.symm.trans ⟨1, by simpa using hstep_0_1⟩
      have hne_u0_1 : e (.inl u₀) ≠ e (.inr 1) := e.injective.ne Sum.inl_ne_inr
      have hP₁_1 :
          (D.toPDCode.reconnect (e (.inr 0)) (e (.inr 3))).edgePair.val (e (.inr 1)) =
            e (.inl u₁) := by
        rw [PDCode.reconnect_edgePair,
          PerfectMatching.reconnect_val_of_ne (e.injective.ne (inr_ne_inr_of_ne (by decide)))
            (e.injective.ne (inr_ne_inr_of_ne (by decide)))
            (by rw [hp₀]; exact e.injective.ne Sum.inr_ne_inl)
            (by rw [hq₁]; exact e.injective.ne Sum.inr_ne_inl), hp₁]
      have hne_u0_1' :
          e (.inl u₀) ≠
            (D.toPDCode.reconnect (e (.inr 0)) (e (.inr 3))).edgePair.val (e (.inr 1)) := by
        rw [hP₁_1]; exact e.injective.ne (Sum.inl_injective.ne hu₀u₁)
      let rotLast (A : OrientedPDCode (n + 1)) : OrientedPDCode (n + 1) :=
        (A.rotateCrossing (Fin.last n)).relabel
          (A.rotateCrossing (Fin.last n)).halfEdge.symm (Equiv.refl (Fin (n + 1)))
      have hrot_equiv (A : OrientedPDCode (n + 1)) : VirtualReidemeisterEquiv A (rotLast A) :=
        ((virtualReidemeisterEquiv_def _ _).mpr
          (Relation.EqvGen.rel _ _ (IsVirtualReidemeisterMove.rotateCrossing A (Fin.last n)))).trans
          ((virtualReidemeisterEquiv_def _ _).mpr
            (Relation.EqvGen.rel _ _
              (IsVirtualReidemeisterMove.relabel _ _ (Equiv.refl (Fin (n + 1))))))
      have hrot_half (A : OrientedPDCode (n + 1)) : (rotLast A).toPDCode.halfEdge = 1 := by
        ext z; simp [rotLast, relabel_toPDCode, PDCode.relabel_halfEdge]
      let rotPerm : Fin (4 * (n + 1)) ≃ Fin (4 * (n + 1)) :=
        e.permCongr (Equiv.sumCongr (Equiv.refl (Fin (4 * n))) (Equiv.addRight (1 : Fin 4)))
      have hrot_raw_half {A : OrientedPDCode (n + 1)} (hA : A.toPDCode.halfEdge = 1) :
          (A.rotateCrossing (Fin.last n)).toPDCode.halfEdge = rotPerm := by
        ext z
        obtain ⟨w, rfl⟩ := e.surjective z
        rcases w with x | s
        · obtain ⟨⟨i, slot⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective x
          rw [toPDCode_rotateCrossing, ← PDCode.crossingSlotEquiv_succ_castSucc,
            PDCode.rotateCrossing_crossing_of_ne A.toPDCode (Fin.last n) (Fin.castSucc_ne_last i)]
          simp [e, hA, rotPerm, Equiv.permCongr_apply]
        · rw [toPDCode_rotateCrossing, ← PDCode.crossingSlotEquiv_succ_last,
            PDCode.rotateCrossing_crossing_self]
          simp [e, hA, rotPerm, Equiv.permCongr_apply, PDCode.crossingSlotEquiv_succ_last]
      have hrot_edgePair {A : OrientedPDCode (n + 1)} (hA : A.toPDCode.halfEdge = 1) (z) :
          (rotLast A).toPDCode.edgePair.val z =
            rotPerm.symm (A.toPDCode.edgePair.val (rotPerm z)) := by
        have hraw := hrot_raw_half hA
        dsimp only [rotLast]
        rw [relabel_toPDCode, PDCode.relabel_edgePair, hraw, PerfectMatching.congr_val]
        simp
      have hrot_overPair_last (A : OrientedPDCode (n + 1)) :
          (rotLast A).toPDCode.overPair (Fin.last n) = !A.toPDCode.overPair (Fin.last n) := by
        simp [rotLast, relabel_toPDCode, PDCode.relabel_overPair,
          PDCode.rotateCrossing_overPair_self]
      have hrot_overPair_cast (A : OrientedPDCode (n + 1)) (j : Fin n) :
          (rotLast A).toPDCode.overPair j.castSucc = A.toPDCode.overPair j.castSucc := by
        simp [rotLast, relabel_toPDCode, PDCode.relabel_overPair,
          PDCode.rotateCrossing_overPair_of_ne (Fin.last n) j.castSucc (Fin.castSucc_ne_last j)]
      let W₀ : OrientedPDCode (n + 1) := V.reidemeisterOne u₀ (!b)
      let W : OrientedPDCode (n + 1) := rotLast (rotLast (rotLast W₀))
      have hW₀_half : W₀.toPDCode.halfEdge = 1 := by
        ext z; dsimp only [W₀]
        simp [toPDCode_reidemeisterOne, PDCode.reidemeisterOne_halfEdge, hV_half,
          Equiv.permCongr_apply]
      have hW_half : W.toPDCode.halfEdge = 1 := hrot_half _
      have hW_equiv : VirtualReidemeisterEquiv V W := by
        have hV_W₀ : VirtualReidemeisterEquiv V W₀ :=
          (virtualReidemeisterEquiv_def _ _).mpr
            (Relation.EqvGen.rel _ _ (IsVirtualReidemeisterMove.reidemeisterOne V u₀ (!b)))
        exact ((hV_W₀.trans (hrot_equiv W₀)).trans (hrot_equiv _)).trans (hrot_equiv _)
      have hrot_inl (x : Fin (4 * n)) : rotPerm (e (.inl x)) = e (.inl x) := by
        simp [rotPerm, Equiv.permCongr_apply]
      have hrot_symm_inl (x : Fin (4 * n)) : rotPerm.symm (e (.inl x)) = e (.inl x) := by
        rw [Equiv.symm_apply_eq, hrot_inl]
      have hrot_inr (s : Fin 4) : rotPerm (e (.inr s)) = e (.inr (s + 1)) := by
        simp [rotPerm, Equiv.permCongr_apply]
      have hrot_symm_inr (s : Fin 4) : rotPerm.symm (e (.inr (s + 1))) = e (.inr s) := by
        rw [Equiv.symm_apply_eq, hrot_inr]
      have hrot_symm_0 : rotPerm.symm (e (.inr 0)) = e (.inr 3) := hrot_symm_inr 3
      have hrot_symm_1 : rotPerm.symm (e (.inr 1)) = e (.inr 0) := hrot_symm_inr 0
      have hrot_symm_2 : rotPerm.symm (e (.inr 2)) = e (.inr 1) := hrot_symm_inr 1
      have hrot_symm_3 : rotPerm.symm (e (.inr 3)) = e (.inr 2) := hrot_symm_inr 2
      have hW_ep_inl (x : Fin (4 * n)) :
          W.toPDCode.edgePair.val (e (.inl x)) =
            rotPerm.symm (rotPerm.symm (rotPerm.symm (W₀.toPDCode.edgePair.val (e (.inl x))))) := by
        dsimp only [W]
        rw [hrot_edgePair (hrot_half _), hrot_edgePair (hrot_half W₀), hrot_edgePair hW₀_half,
          hrot_inl, hrot_inl, hrot_inl]
      have hW_ep_inr (s : Fin 4) :
          W.toPDCode.edgePair.val (e (.inr s)) =
            rotPerm.symm (rotPerm.symm (rotPerm.symm
              (W₀.toPDCode.edgePair.val (e (.inr (s + 3)))))) := by
        dsimp only [W]
        rw [hrot_edgePair (hrot_half _), hrot_edgePair (hrot_half W₀), hrot_edgePair hW₀_half,
          hrot_inr, hrot_inr, hrot_inr]
        have hs3 : s + 1 + 1 + 1 = s + 3 := by abel
        rw [hs3]
      have hsix := reconnect_two_six_val D.toPDCode.edgePair
        hne03 (e.injective.ne Sum.inr_ne_inl) (e.injective.ne Sum.inr_ne_inl)
        (e.injective.ne (inr_ne_inr_of_ne (by decide))) (e.injective.ne Sum.inr_ne_inl)
        (e.injective.ne Sum.inr_ne_inl) (e.injective.ne Sum.inr_ne_inl)
        (e.injective.ne (inr_ne_inr_of_ne (by decide))) (e.injective.ne Sum.inr_ne_inl)
        hne_u0_1 (e.injective.ne Sum.inl_ne_inr)
        hp₀ hq₁ hp₁
      rcases hsix with ⟨hs0, hs3, hsu0, hs1, hsv1, hsu1, hs_other⟩
      refine virtualHmEquiv_two_of_two_reconnects D W hne03 hne03' hcyc03
        hne_u0_1 hne_u0_1' hcyc_u0_1 ?_ hW_equiv.symm
      refine PDCode.ext ?_ ?_ ?_ (funext fun j ↦ ?_)
      · rw [PDCode.reconnect_halfEdge, PDCode.reconnect_halfEdge, hhalf, hW_half]
      · apply Subtype.ext; refine Equiv.ext fun z ↦ ?_
        obtain ⟨w, rfl⟩ := e.surjective z
        rw [PDCode.reconnect_edgePair, PDCode.reconnect_edgePair]
        rcases w with x | s
        · rw [hW_ep_inl]
          by_cases hxu0 : x = u₀
          · subst x
            have hw : W₀.toPDCode.edgePair.val (e (.inl u₀)) = e (.inr 0) := by simp [W₀, e]
            rw [hw, hrot_symm_0, hrot_symm_3, hrot_symm_2, hsu0]
          · by_cases hxv0 : x = v₀
            · subst x
              have hw : W₀.toPDCode.edgePair.val (e (.inl v₀)) = e (.inr 1) := by
                rw [← hV_ep_u0]; simp [W₀, e]
              rw [hw, hrot_symm_1, hrot_symm_0, hrot_symm_3,
                hs_other _ (e.injective.ne Sum.inl_ne_inr) (e.injective.ne Sum.inl_ne_inr)
                  (e.injective.ne (Sum.inl_injective.ne hu₀v₀.symm))
                  (e.injective.ne (Sum.inl_injective.ne hv₀v₁))
                  (e.injective.ne Sum.inl_ne_inr)
                  (e.injective.ne (Sum.inl_injective.ne hv₀u₁)),
                D.edgePair.apply_eq_of_apply_eq hq₀]
            · by_cases hxu1 : x = u₁
              · subst x
                have hw : W₀.toPDCode.edgePair.val (e (.inl u₁)) = e (.inl v₁) := by
                  dsimp only [W₀, e]; rw [toPDCode_reidemeisterOne,
                    PDCode.reidemeisterOne_edgePair_inl_of_ne V.toPDCode u₀ (!b) hxu0
                      (hV_ep_u0 ▸ hxv0), hV_ep_u1]
                rw [hw, hrot_symm_inl, hrot_symm_inl, hrot_symm_inl, hsu1]
              · by_cases hxv1 : x = v₁
                · subst x
                  have hw : W₀.toPDCode.edgePair.val (e (.inl v₁)) = e (.inl u₁) := by
                    dsimp only [W₀, e]; rw [toPDCode_reidemeisterOne,
                      PDCode.reidemeisterOne_edgePair_inl_of_ne V.toPDCode u₀ (!b) hxu0
                        (hV_ep_u0 ▸ hxv0), hV_ep_v1]
                  rw [hw, hrot_symm_inl, hrot_symm_inl, hrot_symm_inl, hsv1]
                · have hw : W₀.toPDCode.edgePair.val (e (.inl x)) =
                      e (.inl (V.toPDCode.edgePair.val x)) := by
                    dsimp only [W₀, e]; rw [toPDCode_reidemeisterOne]
                    exact PDCode.reidemeisterOne_edgePair_inl_of_ne V.toPDCode u₀ (!b) hxu0
                      (hV_ep_u0 ▸ hxv0)
                  rw [hw, hrot_symm_inl, hrot_symm_inl, hrot_symm_inl,
                    hV_ep_other x hxu0 hxu1 hxv0 hxv1,
                    hs_other _ (e.injective.ne Sum.inl_ne_inr) (e.injective.ne Sum.inl_ne_inr)
                      (e.injective.ne (Sum.inl_injective.ne hxu0))
                      (e.injective.ne (Sum.inl_injective.ne hxv1))
                      (e.injective.ne Sum.inl_ne_inr)
                      (e.injective.ne (Sum.inl_injective.ne hxu1))]
        · rw [hW_ep_inr]
          have ha0 : (0 + 3 : Fin 4) = 3 := rfl
          have ha1 : (1 + 3 : Fin 4) = 0 := rfl
          have ha2 : (2 + 3 : Fin 4) = 1 := rfl
          have ha3 : (3 + 3 : Fin 4) = 2 := rfl
          fin_cases s <;> dsimp only
          · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, ha0]
            have hw : W₀.toPDCode.edgePair.val (e (.inr 3)) = e (.inr 2) := by simp [W₀, e]
            rw [hw, hrot_symm_2, hrot_symm_1, hrot_symm_0, hs0]
          · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, ha1]
            have hw : W₀.toPDCode.edgePair.val (e (.inr 0)) = e (.inl u₀) := by simp [W₀, e]
            rw [hw, hrot_symm_inl, hrot_symm_inl, hrot_symm_inl, hs1]
          · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, ha2]
            have hw : W₀.toPDCode.edgePair.val (e (.inr 1)) = e (.inl v₀) := by
              rw [← hV_ep_u0]; simp [W₀, e]
            rw [hw, hrot_symm_inl, hrot_symm_inl, hrot_symm_inl,
              hs_other _ (e.injective.ne (inr_ne_inr_of_ne (by decide)))
                (e.injective.ne (inr_ne_inr_of_ne (by decide)))
                (e.injective.ne Sum.inr_ne_inl) (e.injective.ne Sum.inr_ne_inl)
                (e.injective.ne (inr_ne_inr_of_ne (by decide)))
                (e.injective.ne Sum.inr_ne_inl), hq₀]
          · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, ha3]
            have hw : W₀.toPDCode.edgePair.val (e (.inr 2)) = e (.inr 3) := by simp [W₀, e]
            rw [hw, hrot_symm_3, hrot_symm_2, hrot_symm_1, hs3]
      · rw [PDCode.reconnect_crossinglessComponentCount,
          PDCode.reconnect_crossinglessComponentCount, hV_cc.symm]
        dsimp only [W, rotLast, W₀]
        simp [relabel_toPDCode, PDCode.relabel_crossinglessComponentCount,
          toPDCode_rotateCrossing, PDCode.rotateCrossing_crossinglessComponentCount,
          toPDCode_reidemeisterOne, PDCode.reidemeisterOne_crossinglessComponentCount]
      · rw [PDCode.reconnect_overPair, PDCode.reconnect_overPair]
        induction j using Fin.lastCases with
        | last =>
          dsimp only [W]
          rw [hrot_overPair_last, hrot_overPair_last, hrot_overPair_last]
          simp [W₀, b]
        | cast i =>
          dsimp only [W]
          rw [hrot_overPair_cast, hrot_overPair_cast, hrot_overPair_cast]
          dsimp only [W₀, V, b]
          rw [toPDCode_reidemeisterOne, PDCode.reidemeisterOne_overPair_castSucc,
            toPDCode_virtualizeCrossing, Unoriented.virtualizeCrossing_overPair, Fin.succAbove_last]

/-- **Lemma 2.1 (`\label{lem1}`, virtual knot case)**: for every 1-component oriented virtual
knot diagram `D : OrientedPDCode (n + 1)` (`D.componentCount = 1`) and every crossing `c`,
replacing `c` by a virtual crossing is realized by generalized Reidemeister moves and
$H(2)$-moves. -/
theorem virtualHmEquiv_two_virtualizeCrossing {n : ℕ} (D : OrientedPDCode (n + 1))
    (h1 : D.componentCount = 1) (c : Fin (n + 1)) :
    Oriented.VirtualHmEquiv 2 D (virtualizeCrossing D c) := by
  let sw : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap c (Fin.last n)
  let D₁ : OrientedPDCode (n + 1) := D.relabel (Equiv.refl _) sw
  have heq_D_D₁ : Oriented.VirtualHmEquiv 2 D D₁ :=
    (VirtualReidemeisterEquiv.toVirtualSHmEquiv 2
      ((virtualReidemeisterEquiv_def _ _).mpr
        (Relation.EqvGen.rel _ _
          (IsVirtualReidemeisterMove.relabel D (Equiv.refl _) sw)))).toVirtualHmEquiv
  have h1₁ : D₁.componentCount = 1 := by
    dsimp only [D₁]; rw [relabel_toPDCode, PDCode.componentCount_relabel]; exact h1
  let D₂ : OrientedPDCode (n + 1) :=
    D₁.relabel D₁.halfEdge.symm (Equiv.refl (Fin (n + 1)))
  have heq_D₁_D₂ : Oriented.VirtualHmEquiv 2 D₁ D₂ :=
    (VirtualReidemeisterEquiv.toVirtualSHmEquiv 2
      ((virtualReidemeisterEquiv_def _ _).mpr
        (Relation.EqvGen.rel _ _
          (IsVirtualReidemeisterMove.relabel D₁ D₁.halfEdge.symm
            (Equiv.refl (Fin (n + 1))))))).toVirtualHmEquiv
  have h1₂ : D₂.componentCount = 1 := by
    dsimp only [D₂]; rw [relabel_toPDCode, PDCode.componentCount_relabel]; exact h1₁
  have hhalf₂ : D₂.halfEdge = 1 := by
    dsimp only [D₂]; rw [relabel_toPDCode, PDCode.relabel_halfEdge]; ext z; simp
  have heq_main : Oriented.VirtualHmEquiv 2 D₂ (virtualizeCrossing D₂ (Fin.last n)) :=
    virtualHmEquiv_two_virtualizeCrossing_last_of_halfEdge_one D₂ h1₂ hhalf₂
  have hV₂ : virtualizeCrossing D₂ (Fin.last n) = virtualizeCrossing D₁ (Fin.last n) :=
    virtualizeCrossing_relabel_halfEdge D₁ (Fin.last n)
  have heq_V₁_V :
      Oriented.VirtualHmEquiv 2 (virtualizeCrossing D₁ (Fin.last n)) (virtualizeCrossing D c) :=
    (VirtualReidemeisterEquiv.toVirtualSHmEquiv 2
      (virtualizeCrossing_relabel_swap_last D c)).toVirtualHmEquiv
  exact VirtualHmEquiv.trans heq_D_D₁
    (VirtualHmEquiv.trans heq_D₁_D₂
      (VirtualHmEquiv.trans (hV₂ ▸ heq_main) heq_V₁_V))

end Oriented

namespace Unoriented

open TauCeti.PDCode

/-- **Unoriented Lemma 2.1 (`\label{lem1}`, virtual knot case)**: for every 1-component
unoriented virtual knot diagram `D` (`D.componentCount = 1`) and every crossing `c`, replacing
`c` by a virtual crossing is realized in `Unoriented.VirtualHmEquiv 2`. -/
theorem virtualHmEquiv_two_virtualizeCrossing {n : ℕ} (D : PDCode (n + 1))
    (h1 : D.componentCount = 1) (c : Fin (n + 1)) :
    VirtualHmEquiv 2 D (virtualizeCrossing D c) := by
  obtain ⟨O, rfl⟩ := Unoriented.exists_orientedPDCode D
  simpa [Oriented.toPDCode_virtualizeCrossing] using
    (Oriented.virtualHmEquiv_two_virtualizeCrossing O h1 c).toPDCode

end Unoriented

end Papers.arxiv_2211_00459
