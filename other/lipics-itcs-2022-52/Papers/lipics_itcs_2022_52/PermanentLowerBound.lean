module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Dawar and Gregory Wilsenach, "Lower
   Bounds for Symmetric Circuits for the Determinant", lipics-itcs-2022-52, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.52. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_52.PermanentPathShift
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Section 6 (Part 3): Duplicator Strategy and Exponential Lower Bound for the Permanent (Theorem 29)

This module completes Section 6 of the paper by proving:

* **Duplicator Strategy** (`duplicatorStrategy_perm`): if `Γ : CubicBipartiteGraph m` is connected
  and `(k + 1)`-well-connected (`1 ≤ m`, `1 ≤ k`, `k + 3 ≤ 8 * m`), then Duplicator has a winning
  strategy in the `(Alt_{8m} × Alt_{8m}, k)`-bijection game on
  `(permMatrixFin K Γ, permMatrixTwistFin K Γ e*)`.
* **Theorem 29** (`no_subexp_altProd_circuits_perm`, `no_subexp_symProd_circuits_perm`,
  `no_subexp_detSubgroup_circuits_perm`): over any commutative ring `K` without zero divisors in
  which `(2 : K) ≠ 0` (in particular any field of characteristic `≠ 2`, `ℤ`, `ℚ`, `ℝ`, `ℂ`), there
  is no subexponential-size (`2^{o(n)}`) family of `Alt_n × Alt_n`-symmetric (or
  `Sym_n × Sym_n`-symmetric or `D_n`-symmetric) circuits computing the `n × n` permanent.
-/

namespace Papers.lipics_itcs_2022_52

open Equiv

public section

/-! ### Part 1: Duplicator Winning Strategy on `(permMatrixFin K Γ, permMatrixTwistFin K Γ e*)` -/

private def baseVertP {m : ℕ} : PermL m ⊕ PermR m → Fin m ⊕ Fin m
  | Sum.inl (w, _) => w
  | Sum.inr (Sum.inl ((u, _), _)) => Sum.inl u
  | Sum.inr (Sum.inr w) => w

private def conjPermL {m : ℕ} (σ : Perm (PermL m)) : Perm (Fin (8 * m)) :=
  Equiv.permCongr (permLEquiv m) σ

private def conjPermR {m : ℕ} (τ : Perm (PermR m)) : Perm (Fin (8 * m)) :=
  Equiv.permCongr (permREquiv m) τ

private lemma sign_conjPermL {m : ℕ} (σ : Perm (PermL m)) :
    Perm.sign (conjPermL σ) = Perm.sign σ :=
  Perm.sign_permCongr (permLEquiv m) σ

private lemma sign_conjPermR {m : ℕ} (τ : Perm (PermR m)) :
    Perm.sign (conjPermR τ) = Perm.sign τ :=
  Perm.sign_permCongr (permREquiv m) τ

/-- **Duplicator Strategy for the Permanent**: If `Γ : CubicBipartiteGraph m` is connected and
`(k + 1)`-well-connected (`1 ≤ m`, `1 ≤ k`, `k + 3 ≤ 8 * m`), then for any edge `eStar`,
Duplicator has a winning strategy in the `(Alt_{8m} × Alt_{8m}, k)`-bijection game on
`(permMatrixFin K Γ, permMatrixTwistFin K Γ eStar)`. -/
theorem duplicatorStrategy_perm {K : Type*} [Semiring K] {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : k + 3 ≤ 8 * m)
    (Γ : CubicBipartiteGraph m)
    (hconn : ∀ x y : Fin m ⊕ Fin m, Γ.ReachableIn Finset.univ x y)
    (hwc : IsWellConnected Γ (k + 1)) (eStar : Fin m × Fin 3) :
    Nonempty (DuplicatorStrategy
      (cosetBijections (matrixAltIndexedSet (8 * m)).G (Equiv.refl _)) k
      (canonicalWin (matrixAltIndexedSet (8 * m))
        (fun ij => permMatrixFin K Γ ij.1 ij.2)
        (fun ij => permMatrixTwistFin K Γ eStar ij.1 ij.2))) := by
  classical
  let eL := permLEquiv m
  let eR := permREquiv m
  let M : Fin (8 * m) × Fin (8 * m) → K := fun ij => permMatrixFin K Γ ij.1 ij.2
  let N : Fin (8 * m) × Fin (8 * m) → K := fun ij => permMatrixTwistFin K Γ eStar ij.1 ij.2
  let toP : Fin (8 * m) ⊕ Fin (8 * m) ≃ PermL m ⊕ PermR m := eL.symm.sumCongr eR.symm
  let mkBij (πL : Perm (PermL m)) (πR : Perm (PermR m)) : Perm (Fin (8 * m) ⊕ Fin (8 * m)) :=
    sumPermHom (8 * m) (conjPermL πL, conjPermR πR)
  have hmkBij_mem : ∀ πL πR, Perm.sign πL = 1 → Perm.sign πR = 1 →
      mkBij πL πR ∈ (matrixAltIndexedSet (8 * m)).G := fun πL πR hL hR => by
    refine ⟨(conjPermL πL, conjPermR πR),
      ⟨Perm.mem_alternatingGroup.mpr (by rw [sign_conjPermL, hL]),
       Perm.mem_alternatingGroup.mpr (by rw [sign_conjPermR, hR])⟩, rfl⟩
  let Inv (pos : Fin k → Option ((Fin (8 * m) ⊕ Fin (8 * m)) × (Fin (8 * m) ⊕ Fin (8 * m)))) :
      Prop :=
    ∃ (πL : Perm (PermL m)) (πR : Perm (PermR m)) (Q : Finset (Fin m ⊕ Fin m))
      (u v₁ v₂ : Fin m) (huv₁ : Γ.adj u v₁ = true) (huv₂ : Γ.adj u v₂ = true)
      (a₀ : Option (Fin (8 * m) ⊕ Fin (8 * m))),
      Perm.sign πL = 1 ∧ Perm.sign πR = 1 ∧
      (∀ x y, permAdjTwist Γ eStar (πL x) (πR y) = permAdjTwist Γ (u, Γ.leftSlot u v₁ huv₁) x y) ∧
      Q.card < k ∧ v₁ ≠ v₂ ∧
      inCore Γ Q (Sum.inl u) ∧ inCore Γ Q (Sum.inr v₁) ∧ inCore Γ Q (Sum.inr v₂) ∧
      (∀ j : Fin k, ∀ p, pos j = some p → mkBij πL πR p.1 = p.2) ∧
      (∀ j : Fin k, ∀ p, pos j = some p → baseVertP (toP p.1) ∈ Q ∨ some p.1 = a₀)
  refine ⟨⟨Inv, ?_, ?_, ?_⟩⟩
  · -- `init`: `Q = ∅`, pick `(u, v₁, v₂)` in `Core(∅)`, and shift `eStar` to `(u, ju)` via a path.
    obtain ⟨u, v₁, v₂, hne12, huv1, huv2, huC, hv1C, hv2C⟩ :=
      exists_left_two_core_nbrs hm Γ hwc (Q := ∅) (by simp)
    obtain ⟨p, hnd, hne, hhead, hlast, hadj⟩ :=
      exists_nodup_path (hconn (Sum.inl eStar.1) (Sum.inl u))
    obtain ⟨πL, πR, hL, hR, haut, _, _, _, _, _⟩ :=
      exists_pathShift Γ eStar.1 u eStar.2 (Γ.leftSlot u v₁ huv1) p hnd hne hhead hlast
        (fun i hi => (hadj i hi).2.2)
    refine ⟨πL, πR, ∅, u, v₁, v₂, huv1, huv2, none, hL, hR, haut, by simp; omega, hne12,
      huC, hv1C, hv2C, ?_, ?_⟩
    · intro j p hp; simp at hp
    · intro j p hp; simp at hp
  · -- `sound`: every lifted entry `(r, c)` has both `Sum.inl r` and `Sum.inr c` pebbled, so cannot
    -- hit the twisted edge `(u, ju)` (since `Sum.inl u ∈ Core(Q) ⊆ Qᶜ` and at most one pebble can
    -- sit outside `Q`).
    intro pos hInv
    obtain ⟨πL, πR, Q, u, v₁, v₂, huv1, huv2, a₀, hL, hR, haut, hQk, hne12, huC, _, _, hagree,
      hcov⟩ := hInv
    refine ⟨⟨mkBij πL πR, hmkBij_mem πL πR hL hR⟩, hagree, ?_⟩
    intro ⟨r, c⟩ hrc
    have hboth := mem_lift_alt_imp hkm pos hrc
    obtain ⟨jr, br, hjr⟩ := hboth.1
    obtain ⟨jc, bc, hjc⟩ := hboth.2
    have hcov_r := hcov jr (Sum.inl r, br) hjr
    have hcov_c := hcov jc (Sum.inr c, bc) hjc
    have hor : baseVertP (toP (Sum.inl r)) ∈ Q ∨ baseVertP (toP (Sum.inr c)) ∈ Q := by
      rcases hcov_r with h | h
      · exact Or.inl h
      · rcases hcov_c with h' | h'
        · exact Or.inr h'
        · exfalso; exact Sum.inl_ne_inr (Option.some.inj (h.trans h'.symm))
    have hu_notQ : Sum.inl u ∉ Q := Finset.mem_compl.mp huC.1.1
    -- Compute `N ((mkBij πL πR) ∘ ...)` via `haut`.
    let pairG : altProdSubgroup (8 * m) :=
      ⟨(conjPermL πL, conjPermR πR),
        ⟨Perm.mem_alternatingGroup.mpr (by rw [sign_conjPermL, hL]),
         Perm.mem_alternatingGroup.mpr (by rw [sign_conjPermR, hR])⟩⟩
    have hpi_eq : (⟨mkBij πL πR, hmkBij_mem πL πR hL hR⟩ : (matrixAltIndexedSet (8 * m)).G) =
        altProdEquiv (8 * m) pairG := rfl
    have hsmul : (matrixAltIndexedSet (8 * m)).smul
        ⟨mkBij πL πR, hmkBij_mem πL πR hL hR⟩ (r, c) =
        (conjPermL πL r, conjPermR πR c) := by
      rw [hpi_eq, matrixAltIndexedSet_smul]
    change permMatrixFin K Γ r c =
      permMatrixTwistFin K Γ eStar
        ((matrixAltIndexedSet (8 * m)).smul ⟨mkBij πL πR, hmkBij_mem πL πR hL hR⟩ (r, c)).1
        ((matrixAltIndexedSet (8 * m)).smul ⟨mkBij πL πR, hmkBij_mem πL πR hL hR⟩ (r, c)).2
    rw [hsmul]
    simp only [permMatrixFin_apply, permMatrixTwistFin_apply, conjPermL, conjPermR,
      Equiv.permCongr_apply, Equiv.symm_apply_apply]
    change (if permAdj Γ (eL.symm r) (eR.symm c) = true then (1 : K) else 0) =
      if permAdjTwist Γ eStar (πL (eL.symm r)) (πR (eR.symm c)) = true then 1 else 0
    rw [haut (eL.symm r) (eR.symm c)]
    -- Show `permAdjTwist Γ (u, ju) (eL.symm r) (eR.symm c) = permAdj Γ (eL.symm r) (eR.symm c)`.
    have hnot_tw : permAdjTwist Γ (u, Γ.leftSlot u v₁ huv1) (eL.symm r) (eR.symm c) =
        permAdj Γ (eL.symm r) (eR.symm c) := by
      rcases hx : eL.symm r with ⟨w, s⟩
      rcases hy : eR.symm c with ⟨e', b⟩ | w'
      · rcases w with u1 | v1
        · simp only [permAdjTwist_inl_edge]
          split_ifs with hhit
          · exfalso
            obtain ⟨rfl, rfl⟩ := hhit
            rcases hor with hQ | hQ
            · simp only [toP, Equiv.sumCongr_apply, Sum.map_inl, hx, baseVertP] at hQ
              exact hu_notQ hQ
            · simp only [toP, Equiv.sumCongr_apply, Sum.map_inr, hy, baseVertP] at hQ
              exact hu_notQ hQ
          · rfl
        · rfl
      · rcases w with u1 | v1 <;> rfl
    rw [hnot_tw]
  · -- `step`: Spoiler lifts pebble `iPeb`.
    intro pos hInv iPeb
    obtain ⟨πL, πR, Q, u, v₁, v₂, huv1, huv2, a₀, hL, hR, haut, hQk, hne12, huC, hv1C, hv2C,
      hagree, hcov⟩ := hInv
    set ju := Γ.leftSlot u v₁ huv1
    let P_rem : Finset (Fin m ⊕ Fin m) :=
      (Finset.univ.erase iPeb).biUnion fun j =>
        match pos j with
        | none => ∅
        | some p => {baseVertP (toP p.1)}
    have hPrem_lt : P_rem.card < k := by
      have h1 : P_rem.card ≤ ∑ j ∈ Finset.univ.erase iPeb,
          (match pos j with
            | none => (∅ : Finset (Fin m ⊕ Fin m))
            | some p => {baseVertP (toP p.1)}).card := Finset.card_biUnion_le
      have h2 : (∑ j ∈ Finset.univ.erase iPeb,
          (match pos j with
            | none => (∅ : Finset (Fin m ⊕ Fin m))
            | some p => {baseVertP (toP p.1)}).card) ≤
          ∑ _j ∈ Finset.univ.erase iPeb, 1 := by
        apply Finset.sum_le_sum; intro j _; cases pos j <;> simp
      have h3 : (∑ _j ∈ Finset.univ.erase iPeb, (1 : ℕ)) = k - 1 := by
        simp [Finset.card_erase_of_mem]
      omega
    have hPrem_mem : ∀ j : Fin k, j ≠ iPeb → ∀ p, pos j = some p →
        baseVertP (toP p.1) ∈ P_rem := by
      intro j hj p hp
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, by simp [hp]⟩
    -- Pick a new twist edge `(u', v₁')` with `Sum.inl u', Sum.inr v₁', Sum.inr v₂' ∈ Core(P_rem)`.
    obtain ⟨u', v₁', v₂', hne12', huv1', huv2', hu'C, hv1'C, hv2'C⟩ :=
      exists_left_two_core_nbrs hm Γ hwc (Q := P_rem) (by omega)
    set ju' := Γ.leftSlot u' v₁' huv1'
    -- Helper: construct a `Nodup` path `p` from `Sum.inl u` to `Sum.inl u'` avoiding all remaining
    -- pebbles appropriately, yielding `(βL, βR)` that fixes every remaining pebble!
    have hex_shift : ∃ (βL : Perm (PermL m)) (βR : Perm (PermR m)),
        Perm.sign βL = 1 ∧ Perm.sign βR = 1 ∧
        (∀ x y, permAdjTwist Γ (u, ju) (βL x) (βR y) = permAdjTwist Γ (u', ju') x y) ∧
        (∀ j : Fin k, j ≠ iPeb → ∀ p, pos j = some p →
          mkBij (πL * βL) (πR * βR) p.1 = p.2) := by
      -- `P_rem ⊆ insert (baseVertP (toP a)) Q` if `a₀ = some a`, or `P_rem ⊆ Q`.
      by_cases hu_in : Sum.inl u ∈ P_rem
      · -- Case 2: `Sum.inl u ∈ P_rem`. Then some remaining pebble `j* ≠ iPeb` sits at `p*` with
        -- `baseVertP (toP p*.1) = Sum.inl u`. Since `Sum.inl u ∉ Q`, `some p*.1 = a₀`!
        obtain ⟨jstar, hjstar_mem, hbase_star⟩ := Finset.mem_biUnion.mp hu_in
        have hjstar_ne : jstar ≠ iPeb := (Finset.mem_erase.mp hjstar_mem).1
        rcases hpstar : pos jstar with _ | pstar
        · simp [hpstar] at hbase_star
        · simp only [hpstar, Finset.mem_singleton] at hbase_star
          have hu_notQ : Sum.inl u ∉ Q := Finset.mem_compl.mp huC.1.1
          have hpstar_a0 : some pstar.1 = a₀ :=
            (hcov jstar pstar hpstar).resolve_left (fun h => hu_notQ (hbase_star ▸ h))
          have hPrem_sub : P_rem ⊆ insert (Sum.inl u) Q := by
            intro w hw
            obtain ⟨j, hj_mem, hbj⟩ := Finset.mem_biUnion.mp hw
            rcases hpj : pos j with _ | pj
            · simp [hpj] at hbj
            · simp only [hpj, Finset.mem_singleton] at hbj
              rcases hcov j pj hpj with hQ | ha
              · exact Finset.mem_insert_of_mem (hbj ▸ hQ)
              · have heq : pj.1 = pstar.1 := Option.some.inj (ha.trans hpstar_a0.symm)
                rw [hbj, heq, ← hbase_star]
                exact Finset.mem_insert_self _ _
          have hu_ne_u' : u ≠ u' := fun h =>
            Finset.mem_compl.mp hu'C.1.1 (h ▸ hu_in)
          -- Choose `v_good ∈ {v₁, v₂}` whose slot avoids `pstar.1` (if `pstar.1` is an edge vertex)
          -- or equals `ju` (if `pstar.1` is on `I_u` or `cap_u`).
          have hex_vgood : ∃ (v_g : Fin m) (huv_g : Γ.adj u v_g = true),
              inCore Γ Q (Sum.inr v_g) ∧
              (match toP pstar.1 with
               | Sum.inl _ => v_g = v₁
               | Sum.inr (Sum.inl ((_, j_peb), _)) => Γ.leftSlot u v_g huv_g ≠ j_peb
               | Sum.inr (Sum.inr _) => v_g = v₁) := by
            rcases htp : toP pstar.1 with ⟨w, s⟩ | (⟨⟨u_p, j_peb⟩, b_p⟩ | w)
            · exact ⟨v₁, huv1, hv1C, rfl⟩
            · by_cases hj1 : Γ.leftSlot u v₁ huv1 ≠ j_peb
              · exact ⟨v₁, huv1, hv1C, hj1⟩
              · push Not at hj1
                have hj2 : Γ.leftSlot u v₂ huv2 ≠ j_peb := fun h => hne12 (by
                  rw [← Γ.leftNbr_leftSlot huv1, ← Γ.leftNbr_leftSlot huv2, hj1, h])
                exact ⟨v₂, huv2, hv2C, hj2⟩
            · exact ⟨v₁, huv1, hv1C, rfl⟩
          obtain ⟨v_g, huv_g, hv_gC, hv_gSpec⟩ := hex_vgood
          have hvg_giant : inGiant Γ P_rem (Sum.inr v_g) :=
            inGiant_mono Γ hPrem_sub (hv_gC.2 (Sum.inl u) Sum.inl_ne_inr)
          have hreach : Γ.ReachableIn P_remᶜ (Sum.inr v_g) (Sum.inl u') :=
            inGiant_reachable Γ P_rem hvg_giant hu'C.1
          obtain ⟨p_tail, hnd_t, hne_t, hhead_t, hlast_t, hadj_t⟩ := exists_nodup_path hreach
          -- Every vertex of `p_tail` lies in `P_remᶜ`!
          have htail_compl : ∀ w ∈ p_tail, w ∈ P_remᶜ := by
            intro w hw
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hw
            by_cases h0 : idx = 0
            · subst h0
              have heq : p_tail[0]'hidx = Sum.inr v_g := by
                simpa [List.head_eq_getElem_zero] using hhead_t
              rw [heq]; exact hvg_giant.1
            · simpa [Nat.sub_add_cancel (by omega : 1 ≤ idx)] using
                (hadj_t (idx - 1) (by omega)).2.1
          have hu_not_tail : Sum.inl u ∉ p_tail := fun h =>
            Finset.mem_compl.mp (htail_compl _ h) hu_in
          let p_full : List (Fin m ⊕ Fin m) := Sum.inl u :: p_tail
          have hnd_f : p_full.Nodup := List.nodup_cons.mpr ⟨hu_not_tail, hnd_t⟩
          have hne_f : p_full ≠ [] := List.cons_ne_nil _ _
          have hhead_f : p_full.head hne_f = Sum.inl u := rfl
          have hlast_f : p_full.getLast hne_f = Sum.inl u' := by
            rw [List.getLast_cons hne_t]; exact hlast_t
          have hadj_f : ∀ (i : ℕ) (hi : i + 1 < p_full.length),
              Γ.bipAdj (p_full[i]) (p_full[i + 1]) = true := by
            intro i hi
            cases i with
            | zero =>
              have h1 : p_full[1]'hi = Sum.inr v_g := by
                simpa [p_full, List.head_eq_getElem_zero] using hhead_t
              rw [show p_full[0]'(by omega) = Sum.inl u from rfl, h1]
              exact huv_g
            | succ i =>
              exact (hadj_t i (by simp only [p_full, List.length_cons] at hi; omega)).2.2
          have hlen2 : 2 ≤ p_full.length := by
            have := List.length_pos_of_ne_nil hne_t
            simp only [p_full, List.length_cons]; omega
          have hp1_eq : p_full[1]'(by omega) = Sum.inr v_g := by
            simpa [p_full, List.head_eq_getElem_zero] using hhead_t
          obtain ⟨βL, βR, hβL, hβR, hβaut, hβcap, hβfixL, hβfixR, hβfixU, hβfixEdgeU⟩ :=
            exists_pathShift Γ u u' ju ju' p_full hnd_f hne_f hhead_f hlast_f hadj_f
          refine ⟨βL, βR, hβL, hβR, hβaut, fun j hj p hp => ?_⟩
          rw [← hagree j p hp]
          have hbase_rem : baseVertP (toP p.1) ∈ P_rem := hPrem_mem j hj p hp
          by_cases hbase_u : baseVertP (toP p.1) = Sum.inl u
          · -- This pebble is at `p.1 = pstar.1` (since `Sum.inl u ∉ Q` forces `some p.1 = a₀`).
            have hp_eq : p.1 = pstar.1 := Option.some.inj
              (((hcov j p hp).resolve_left (fun h => hu_notQ (hbase_u ▸ h))).trans hpstar_a0.symm)
            rw [hp_eq]
            rcases h1 : pstar.1 with r | c
            · -- Row pebble on `I_u`: `v_g = v₁`, so `p_full[1] = Sum.inr (Γ.leftNbr u ju)`!
              have htp_inl : toP pstar.1 = Sum.inl (eL.symm r) := by simp [toP, h1]
              have hvg_eq : v_g = v₁ := by rw [htp_inl] at hv_gSpec; exact hv_gSpec
              have hr_w : (eL.symm r).1 = Sum.inl u := by
                have := hbase_star; rw [htp_inl] at this; exact this.symm
              change Sum.inl (eL (πL (βL (eL.symm r)))) = Sum.inl (eL (πL (eL.symm r)))
              have hfix : βL (eL.symm r) = eL.symm r := by
                rcases hx : eL.symm r with ⟨w, s⟩
                rw [hx] at hr_w; dsimp only at hr_w; subst hr_w
                exact hβfixU hlen2 (by rw [hp1_eq, hvg_eq, Γ.leftNbr_leftSlot]) hu_ne_u' s
              rw [hfix]
            · -- Column pebble on `cap_u` or edge `((u, j_peb), b_p)`.
              change Sum.inr (eR (πR (βR (eR.symm c)))) = Sum.inr (eR (πR (eR.symm c)))
              have hfix : βR (eR.symm c) = eR.symm c := by
                rcases hy : eR.symm c with ⟨⟨u_p, j_peb⟩, b_p⟩ | w
                · have htp_inr : toP pstar.1 = Sum.inr (Sum.inl ((u_p, j_peb), b_p)) := by
                    simp [toP, h1, hy]
                  have hu_p_eq : u_p = u := by
                    have := hbase_star; rw [htp_inr] at this
                    exact (Sum.inl.inj this).symm
                  subst u_p
                  have hne_slot : Γ.leftSlot u v_g huv_g ≠ j_peb := by
                    rw [htp_inr] at hv_gSpec; exact hv_gSpec
                  have hne_nbr : p_full[1]'(by omega) ≠ Sum.inr (Γ.leftNbr u j_peb) := by
                    rw [hp1_eq]
                    intro heq
                    exact hne_slot ((Γ.leftNbr u).injective
                      (by rw [Γ.leftNbr_leftSlot, Sum.inr.inj heq]))
                  exact hβfixEdgeU hlen2 j_peb b_p hne_nbr hu_ne_u'
                · exact hβcap w
              rw [hfix]
          · -- `baseVertP (toP p.1) ≠ Sum.inl u` and `∈ P_rem`, so `∉ p_full`!
            have hnot_full : baseVertP (toP p.1) ∉ p_full := by
              simp only [p_full, List.mem_cons, not_or]
              exact ⟨hbase_u, fun hm => Finset.mem_compl.mp (htail_compl _ hm) hbase_rem⟩
            rcases h1 : p.1 with r | c
            · change Sum.inl (eL (πL (βL (eL.symm r)))) = Sum.inl (eL (πL (eL.symm r)))
              rcases hx : eL.symm r with ⟨w, s⟩
              have hw_not : w ∉ p_full := by
                simpa [toP, h1, hx, baseVertP] using hnot_full
              rw [hβfixL w s hw_not]
            · change Sum.inr (eR (πR (βR (eR.symm c)))) = Sum.inr (eR (πR (eR.symm c)))
              rcases hy : eR.symm c with ⟨⟨u0, j0⟩, b0⟩ | w
              · have hu0_not : Sum.inl u0 ∉ p_full := by
                  simpa [toP, h1, hy, baseVertP] using hnot_full
                rw [hβfixR u0 j0 b0 (Or.inl hu0_not)]
              · rw [hβcap w]
      · -- Case 1: `Sum.inl u ∉ P_rem`. Then `Sum.inl u, Sum.inl u' ∈ Giant(P_rem)`!
        have hu_giant_Prem : inGiant Γ P_rem (Sum.inl u) := by
          cases ha0 : a₀ with
          | none =>
            have hsub : P_rem ⊆ Q := by
              intro w hw
              obtain ⟨j, _, hbj⟩ := Finset.mem_biUnion.mp hw
              rcases hpj : pos j with _ | pj
              · simp [hpj] at hbj
              · simp only [hpj, Finset.mem_singleton] at hbj
                have h := (hcov j pj hpj).resolve_right (by rw [ha0]; simp)
                exact hbj ▸ h
            exact inGiant_mono Γ hsub huC.1
          | some a =>
            let wa := baseVertP (toP a)
            by_cases hwa_u : wa = Sum.inl u
            · -- No remaining pebble can have `p.1 = a`, because `Sum.inl u ∉ P_rem`!
              have hsub : P_rem ⊆ Q := by
                intro w hw
                obtain ⟨j, hj_mem, hbj⟩ := Finset.mem_biUnion.mp hw
                rcases hpj : pos j with _ | pj
                · simp [hpj] at hbj
                · simp only [hpj, Finset.mem_singleton] at hbj
                  rcases hcov j pj hpj with hQ | hpa
                  · exact hbj ▸ hQ
                  · exfalso
                    have heq : pj.1 = a := Option.some.inj (hpa.trans ha0)
                    have hmem_u : Sum.inl u ∈ P_rem := by
                      rw [← hwa_u]; dsimp only [wa]; rw [← heq, ← hbj]; exact hw
                    exact hu_in hmem_u
              exact inGiant_mono Γ hsub huC.1
            · have hsub : P_rem ⊆ insert wa Q := by
                intro w hw
                obtain ⟨j, _, hbj⟩ := Finset.mem_biUnion.mp hw
                rcases hpj : pos j with _ | pj
                · simp [hpj] at hbj
                · simp only [hpj, Finset.mem_singleton] at hbj
                  rcases hcov j pj hpj with hQ | hpa
                  · exact Finset.mem_insert_of_mem (hbj ▸ hQ)
                  · have heq : pj.1 = a := Option.some.inj (hpa.trans ha0)
                    rw [hbj, heq]; exact Finset.mem_insert_self wa Q
              exact inGiant_mono Γ hsub (huC.2 wa hwa_u)
        have hreach : Γ.ReachableIn P_remᶜ (Sum.inl u) (Sum.inl u') :=
          inGiant_reachable Γ P_rem hu_giant_Prem hu'C.1
        obtain ⟨p, hnd, hne, hhead, hlast, hadj⟩ := exists_nodup_path hreach
        have hp_compl : ∀ w ∈ p, w ∈ P_remᶜ := by
          intro w hw
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hw
          by_cases h0 : idx = 0
          · subst h0
            have heq : p[0]'hidx = Sum.inl u := by simpa [List.head_eq_getElem_zero] using hhead
            rw [heq]; exact hu_giant_Prem.1
          · simpa [Nat.sub_add_cancel (by omega : 1 ≤ idx)] using (hadj (idx - 1) (by omega)).2.1
        obtain ⟨βL, βR, hβL, hβR, hβaut, hβcap, hβfixL, hβfixR, _, _⟩ :=
          exists_pathShift Γ u u' ju ju' p hnd hne hhead hlast (fun i hi => (hadj i hi).2.2)
        refine ⟨βL, βR, hβL, hβR, hβaut, fun j hj q hq => ?_⟩
        rw [← hagree j q hq]
        have hnot_p : baseVertP (toP q.1) ∉ p := fun hm =>
          Finset.mem_compl.mp (hp_compl _ hm) (hPrem_mem j hj q hq)
        rcases h1 : q.1 with r | c
        · change Sum.inl (eL (πL (βL (eL.symm r)))) = Sum.inl (eL (πL (eL.symm r)))
          rcases hx : eL.symm r with ⟨w, s⟩
          have hw_not : w ∉ p := by simpa [toP, h1, hx, baseVertP] using hnot_p
          rw [hβfixL w s hw_not]
        · change Sum.inr (eR (πR (βR (eR.symm c)))) = Sum.inr (eR (πR (eR.symm c)))
          rcases hy : eR.symm c with ⟨⟨u0, j0⟩, b0⟩ | w
          · have hu0_not : Sum.inl u0 ∉ p := by simpa [toP, h1, hy, baseVertP] using hnot_p
            rw [hβfixR u0 j0 b0 (Or.inl hu0_not)]
          · rw [hβcap w]
    obtain ⟨βL, βR, hβL, hβR, hβaut, hsame_rem⟩ := hex_shift
    let πL' := πL * βL
    let πR' := πR * βR
    have hL' : Perm.sign πL' = 1 := by rw [map_mul, hL, hβL, mul_one]
    have hR' : Perm.sign πR' = 1 := by rw [map_mul, hR, hβR, mul_one]
    have haut' : ∀ x y, permAdjTwist Γ eStar (πL' x) (πR' y) =
        permAdjTwist Γ (u', ju') x y := fun x y => by
      simp only [πL', πR', Perm.mul_apply, haut, hβaut]
    refine ⟨mkBij πL' πR', mem_cosetBijections_refl.mpr (hmkBij_mem πL' πR' hL' hR'),
      hsame_rem, fun a => ?_⟩
    refine ⟨πL', πR', P_rem, u', v₁', v₂', huv1', huv2', some a, hL', hR', haut', hPrem_lt,
      hne12', hu'C, hv1'C, hv2'C, ?_, ?_⟩
    · intro j p hp
      by_cases hj : j = iPeb
      · subst hj; simp only [Function.update_self, Option.some.injEq] at hp; rw [← hp]
      · rw [Function.update_of_ne hj] at hp; exact hsame_rem j hj p hp
    · intro j p hp
      by_cases hj : j = iPeb
      · subst hj; simp only [Function.update_self, Option.some.injEq] at hp
        exact Or.inr (congrArg some (congrArg Prod.fst hp.symm))
      · rw [Function.update_of_ne hj] at hp
        exact Or.inl (hPrem_mem j hj p hp)

/-! ### Part 2: Theorem 29 — Exponential Lower Bound for Symmetric Circuits for the Permanent -/

/-- **Theorem 29 (`Alt_n × Alt_n` form)**: Over any commutative ring `K` without zero divisors in
which `(2 : K) ≠ 0` (in particular any field of characteristic `≠ 2`, `ℤ`, `ℚ`, `ℝ`, `ℂ`) and any
gate basis `B` with symmetric interpretation `interp`, there is no family of
`Alt_n × Alt_n`-symmetric circuits of size `2^{o(n)}` computing the `n × n` permanent. -/
theorem no_subexp_altProd_circuits_perm {B K : Type*} [CommRing K] [NoZeroDivisors K]
    (h2 : (2 : K) ≠ 0) (interp : B → Multiset K → K) :
    ¬ ∃ (C : ∀ n, Circuit B (Fin n × Fin n) K),
        (∀ n, @Circuit.IsSymmetric (altProdSubgroup n) B (Fin n × Fin n) K _
          (subgroupMatrixAct (altProdSubgroup n)) (C n)) ∧
        (∀ n, (C n).Computes interp
          (fun M : Fin n × Fin n → K => Matrix.permanent (funToMatrix M))) ∧
        IsSubexp (fun n => (C n).size) := by
  classical
  let mFun : ℕ → ℕ := fun n => if n = 0 then 0 else max 651 (2000 * (n + 1))
  let t : ℕ → ℕ := fun n => 8 * mFun n
  have ht_le : ∀ n : ℕ, t n ≤ (8 * 4651) * n := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [t, mFun]
    · have hn1 : 1 ≤ n := by omega
      simp only [t, mFun, hn, ↓reduceIte]
      have hmax : max 651 (2000 * (n + 1)) ≤ 4651 * n := by
        apply max_le <;> omega
      omega
  refine no_subexp_altProd_circuits_of_bijectionGame interp
    (fun n M => Matrix.permanent (funToMatrix M)) ht_le ?_
  intro n hn
  have hn0 : n ≠ 0 := by omega
  set m : ℕ := mFun n
  have hm651 : 651 ≤ m := by simp only [m, mFun, hn0, ↓reduceIte]; exact le_max_left _ _
  have hm1 : 1 ≤ m := by omega
  have hm_ge : 2000 * (n + 1) ≤ m := by simp only [m, mFun, hn0, ↓reduceIte]; exact le_max_right _ _
  -- Extract a `(1 / 400)`-expanding 3-regular bipartite graph `Γ` on `(m, m)` vertices.
  have hpos_card :
      0 < ((disjointTripleFinset m).filter fun tr =>
        ∃ h : tr ∈ disjointTripleFinset m, IsAlphaExpander (tripleGraph tr h) (1 / 400)).card := by
    have hgt := card_expander_triples_gt_half hm651
    have hnonneg : (0 : ℝ) ≤ ((disjointTripleFinset m).card : ℝ) / 2 := by positivity
    exact Nat.cast_pos.mp (lt_of_le_of_lt hnonneg hgt)
  obtain ⟨tr, htr⟩ := Finset.card_pos.mp hpos_card
  obtain ⟨htr_mem, hexp⟩ := (Finset.mem_filter.mp htr).2
  let Γ : CubicBipartiteGraph m := tripleGraph tr htr_mem
  have hconn : ∀ x y : Fin m ⊕ Fin m, Γ.ReachableIn Finset.univ x y :=
    connected_of_isAlphaExpander (by norm_num : (0 : ℝ) < 1 / 400) Γ hexp
  have hwc : IsWellConnected Γ (n + 1) := by
    refine isWellConnected_of_isAlphaExpander (by norm_num : (0 : ℝ) < 1 / 400) Γ hexp ?_
    have hm_r : (2000 : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hnm : n + 3 ≤ 8 * m := by omega
  let eStar : Fin m × Fin 3 := (⟨0, hm1⟩, 0)
  refine ⟨fun ij => permMatrixFin K Γ ij.1 ij.2,
    fun ij => permMatrixTwistFin K Γ eStar ij.1 ij.2, ?_,
    duplicatorStrategy_perm hm1 hn hnm Γ hconn hwc eStar⟩
  have hM : funToMatrix (fun ij : Fin (t n) × Fin (t n) => permMatrixFin K Γ ij.1 ij.2) =
      permMatrixFin K Γ := by ext i j; rfl
  have hN : funToMatrix (fun ij : Fin (t n) × Fin (t n) => permMatrixTwistFin K Γ eStar ij.1 ij.2) =
      permMatrixTwistFin K Γ eStar := by ext i j; rfl
  rw [hM, hN]
  exact perm_permMatrixFin_ne_permMatrixTwistFin h2 Γ hconn eStar

/-- **Theorem 29 (`Sym_n × Sym_n` form)**: Over any commutative ring `K` without zero divisors in
which `(2 : K) ≠ 0`, there is no subexponential-size (`2^{o(n)}`) family of
`Sym_n × Sym_n`-symmetric circuits computing the `n × n` permanent. -/
theorem no_subexp_symProd_circuits_perm {B K : Type*} [CommRing K] [NoZeroDivisors K]
    (h2 : (2 : K) ≠ 0) (interp : B → Multiset K → K) :
    ¬ ∃ (C : ∀ n, Circuit B (Fin n × Fin n) K),
        (∀ n, @Circuit.IsSymmetric (Perm (Fin n) × Perm (Fin n)) B (Fin n × Fin n) K _
          (matrixAct n) (C n)) ∧
        (∀ n, (C n).Computes interp
          (fun M : Fin n × Fin n → K => Matrix.permanent (funToMatrix M))) ∧
        IsSubexp (fun n => (C n).size) := by
  rintro ⟨C, hsym, hcomp, hsize⟩
  refine no_subexp_altProd_circuits_perm h2 interp ⟨C, fun n p => ?_, hcomp, hsize⟩
  exact hsym n p.1

/-- **Theorem 29 (`D_n` form)**: Over any commutative ring `K` without zero divisors in which
`(2 : K) ≠ 0`, there is no subexponential-size (`2^{o(n)}`) family of `D_n`-symmetric circuits
computing the `n × n` permanent. -/
theorem no_subexp_detSubgroup_circuits_perm {B K : Type*} [CommRing K] [NoZeroDivisors K]
    (h2 : (2 : K) ≠ 0) (interp : B → Multiset K → K) :
    ¬ ∃ (C : ∀ n, Circuit B (Fin n × Fin n) K),
        (∀ n, @Circuit.IsSymmetric (detSubgroup n) B (Fin n × Fin n) K _
          (subgroupMatrixAct (detSubgroup n)) (C n)) ∧
        (∀ n, (C n).Computes interp
          (fun M : Fin n × Fin n → K => Matrix.permanent (funToMatrix M))) ∧
        IsSubexp (fun n => (C n).size) := by
  rintro ⟨C, hsym, hcomp, hsize⟩
  refine no_subexp_altProd_circuits_perm h2 interp ⟨C, fun n p => ?_, hcomp, hsize⟩
  exact hsym n ⟨p.1, altProdSubgroup_le_detSubgroup n p.2⟩

end

end Papers.lipics_itcs_2022_52
