module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Petteri Kaski, and Kaie Kubjas,
   "Tensor Network Complexity of Multilinear Maps", toc-v018a016, DOI:
   https://doi.org/10.4086/toc.2022.v018a016. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v018a016.MatMulSpecDefs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Execution Tree for Spectator-Lifted Matrix Multiplication

Constructs the spectator-lifted execution tree (`exists_matMulSpec_execTree`) in which every
spectator `I_c` vertex is contracted as an `IsIdentityVertex` at zero arithmetic cost.
-/

public section

namespace Papers.toc_v018a016

open scoped BigOperators HyperTensorNetwork SocketedMap
open Cslib.Circuits.Frontier.Carving

/-- Spectator-lifted execution tree: every `I_c` vertex is an `IsIdentityVertex` contracted at zero
arithmetic cost onto the corresponding input socket, yielding
`execTreeCost ≤ max (c * vol0 * c^{ta+tb}) (max (c * vol1 * c^{tb+tc}) (c^{ta+tb+tc} * cost_k))`
and `execTreeArithOpCount ≤ c^{ta+tb+tc} * opCount_k`. -/
theorem exists_matMulSpec_execTree {F : Type*} [CommSemiring F]
    {p q m c k ta tb tc : ℕ} (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) (hc : 0 < c) (hk : 0 < k)
    (Rk : Realization ((matMulMap F p q m hp hq hm).kronPow k hk))
    (hll : Rk.core.IsLoopless)
    (tk : BinTree (Rk.attach 0).V) (htk : (Rk.attach 0).IsExecTree tk) :
    let Rspec := matMulSpecRealization (ta := ta) (tb := tb) (tc := tc) hp hq hm hc hk Rk
    let Dspec := Rspec.attach 0
    Dspec.IsLoopless ∧
    ∃ tspec : BinTree Dspec.V, Dspec.IsExecTree tspec ∧
      Dspec.execTreeCost tspec ≤
        max (c * (p ^ k * q ^ k * c ^ (ta + tb)))
          (max (c * (q ^ k * m ^ k * c ^ (tb + tc)))
            (c ^ (ta + tb + tc) * (Rk.attach 0).execTreeCost tk)) ∧
      Dspec.execTreeArithOpCount tspec ≤
        c ^ (ta + tb + tc) * (Rk.attach 0).execTreeOpCount tk := by
  classical
  let Ak := (matMulMap F p q m hp hq hm).kronPow k hk
  let Dk := Rk.attach 0
  let Rspec := matMulSpecRealization (ta := ta) (tb := tb) (tc := tc) hp hq hm hc hk Rk
  let Dspec := Rspec.attach 0
  let inlCore : Rk.core.V → Dspec.V := fun u => Sum.inl (.inl u)
  let inlId : Fin ta ⊕ Fin tb ⊕ Fin tc → Dspec.V := fun w => Sum.inl (.inr w)
  let inrSock : Fin 2 → Dspec.V := fun s => Sum.inr s
  let eCore : Dk.E → Dspec.E := Sum.inl
  let eId : (Fin ta ⊕ Fin tb ⊕ Fin tc) → Bool → Dspec.E := fun w fl => Sum.inr (w, fl)
  let toED : Dk.E ⊕ ((Fin ta ⊕ Fin tb ⊕ Fin tc) × Bool) → Dspec.E := id
  let fromED : Dspec.E → Dk.E ⊕ ((Fin ta ⊕ Fin tb ⊕ Fin tc) × Bool) := id
  let s0k : Fin Ak.arity := (0 : Fin 2)
  let s1k : Fin Ak.arity := (1 : Fin 2)
  let s0s : Fin (matMulSpecMap F p q m c k ta tb tc hp hq hm hc hk).arity := (0 : Fin 2)
  let s1s : Fin (matMulSpecMap F p q m c k ta tb tc hp hq hm hc hk).arity := (1 : Fin 2)
  let vSockK0 : Dk.V := Sum.inr s0k
  let vSockK1 : Dk.V := Sum.inr s1k
  have hbe_inl : ∀ (e₀ : Dk.E) (hbd : Rk.core.boundary e₀),
      Rspec.boundaryEquiv ⟨.inl e₀, hbd⟩ =
        match Rk.boundaryEquiv ⟨e₀, hbd⟩ with
        | .inl ⟨⟨0, _⟩, m₀⟩ => .inl ⟨s0s, .inl m₀⟩
        | .inl ⟨⟨_ + 1, _⟩, m₀⟩ => .inl ⟨s1s, .inl m₀⟩
        | .inr m₀ => .inr (.inl m₀) := fun _ _ => rfl
  have hs0_ne_s1 : ∀ {m₀ m₁},
      (Sum.inl ⟨s0s, m₀⟩ : (matMulSpecMap F p q m c k ta tb tc hp hq hm hc hk).AllModes) ≠
        Sum.inl ⟨s1s, m₁⟩ := by
    intro m₀ m₁ h
    have h' : (0 : ℕ) = 1 := congrArg Fin.val (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
    omega
  -- Helper: two distinct incident vertices rule out a loop.
  have hnot_card1 : ∀ (e : Dspec.E) (v₁ v₂ : Dspec.V), v₁ ≠ v₂ →
      Dspec.inc v₁ e → Dspec.inc v₂ e →
      (Finset.univ.filter fun v : Dspec.V => Dspec.inc v e).card ≠ 1 := by
    intro e v₁ v₂ hne hv₁ hv₂ hcard1
    have hsub : ({v₁, v₂} : Finset Dspec.V) ⊆
        Finset.univ.filter fun v : Dspec.V => Dspec.inc v e := by
      intro v hv
      rw [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₂⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hle
    omega
  -- Step 1: `Dspec` is loopless.
  have hll_spec : Dspec.IsLoopless := by
    intro e ⟨hnb, hcard1⟩
    have hcard_cl : (Finset.univ.filter fun v : Dspec.V => Dspec.inc v e).card = 1 := hcard1
    have heq : e = toED (fromED e) := rfl
    cases hfe : fromED e with
    | inl e₀ =>
      have he : e = eCore e₀ := by rw [heq, hfe]; rfl
      subst he
      by_cases hbd0 : Rk.core.boundary e₀
      · cases hbe : Rk.boundaryEquiv ⟨e₀, hbd0⟩ with
        | inl q' =>
          rcases q' with ⟨⟨sv, hlt⟩, m₀⟩
          obtain ⟨u, hu⟩ := Rk.core.nondeg e₀
          cases sv with
          | zero =>
            have hincS : Dspec.inc (inrSock 0) (eCore e₀) :=
              (Rspec.isInputMode_iff (k := s0s) (e := (.inl e₀ : Rspec.core.E))).mpr
                ⟨hbd0, .inl m₀, by rw [hbe_inl, hbe]⟩
            exact hnot_card1 (eCore e₀) (inlCore u) (inrSock 0) Sum.inl_ne_inr hu hincS hcard_cl
          | succ sv' =>
            cases sv' with
            | zero =>
              have hincS : Dspec.inc (inrSock 1) (eCore e₀) :=
                (Rspec.isInputMode_iff (k := s1s) (e := (.inl e₀ : Rspec.core.E))).mpr
                  ⟨hbd0, .inl m₀, by rw [hbe_inl, hbe]⟩
              exact hnot_card1 (eCore e₀) (inlCore u) (inrSock 1) Sum.inl_ne_inr hu hincS hcard_cl
            | succ sv'' => exact absurd (show sv'' + 2 < 2 from hlt) (by omega)
        | inr m₀ =>
          exact hnb ((Rspec.isOutputMode_iff (e := (.inl e₀ : Rspec.core.E))).mpr
            ⟨hbd0, .inl m₀, by rw [hbe_inl, hbe]⟩)
      · let _ := Rk.core.fintypeV
        let S0 := Finset.univ.filter fun u : Rk.core.V => Rk.core.inc u e₀
        have hS0_ne1 : S0.card ≠ 1 := fun h1 => hll e₀ ⟨hbd0, by convert h1⟩
        obtain ⟨u₀, hu₀⟩ := Rk.core.nondeg e₀
        have hS0_pos : 0 < S0.card :=
          Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩⟩
        have hS0_ge2 : 2 ≤ S0.card := by omega
        have hsub : S0.image inlCore ⊆
            Finset.univ.filter fun v : Dspec.V => Dspec.inc v (eCore e₀) := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective S0 (f := inlCore)
          (fun _ _ h => Sum.inl.inj (Sum.inl.inj h))] at hle
        omega
    | inr p' =>
      rcases p' with ⟨w, fl⟩
      have he : e = eId w fl := by rw [heq, hfe]; rfl
      subst he
      rcases w with a | b | e' <;> cases fl
      · exact hnot_card1 (eId (.inl a) false) (inlId (.inl a)) (inrSock 0) Sum.inl_ne_inr rfl
          ((Rspec.isInputMode_iff (k := s0s) (e := (.inr (.inl a, false) : Rspec.core.E))).mpr
            ⟨True.intro, .inr (.inl a), rfl⟩) hcard_cl
      · exact hnb ((Rspec.isOutputMode_iff (e := (.inr (.inl a, true) : Rspec.core.E))).mpr
          ⟨True.intro, .inr (.inl a), rfl⟩)
      · exact hnot_card1 (eId (.inr (.inl b)) false) (inlId (.inr (.inl b))) (inrSock 0)
          Sum.inl_ne_inr rfl
          ((Rspec.isInputMode_iff (k := s0s)
            (e := (.inr (.inr (.inl b), false) : Rspec.core.E))).mpr
            ⟨True.intro, .inr (.inr b), rfl⟩) hcard_cl
      · exact hnot_card1 (eId (.inr (.inl b)) true) (inlId (.inr (.inl b))) (inrSock 1)
          Sum.inl_ne_inr rfl
          ((Rspec.isInputMode_iff (k := s1s)
            (e := (.inr (.inr (.inl b), true) : Rspec.core.E))).mpr
            ⟨True.intro, .inr (.inl b), rfl⟩) hcard_cl
      · exact hnot_card1 (eId (.inr (.inr e')) false) (inlId (.inr (.inr e'))) (inrSock 1)
          Sum.inl_ne_inr rfl
          ((Rspec.isInputMode_iff (k := s1s)
            (e := (.inr (.inr (.inr e'), false) : Rspec.core.E))).mpr
            ⟨True.intro, .inr (.inr e'), rfl⟩) hcard_cl
      · exact hnb ((Rspec.isOutputMode_iff
          (e := (.inr (.inr (.inr e'), true) : Rspec.core.E))).mpr
          ⟨True.intro, .inr (.inr e'), rfl⟩)
  -- Step 2: every `inlId w` is an `IsIdentityVertex` in `Dspec`.
  have hid_vert : ∀ w : Fin ta ⊕ Fin tb ⊕ Fin tc, Dspec.IsIdentityVertex (inlId w) := fun w => by
    refine ⟨eId w false, eId w true, rfl, rfl, Equiv.refl (Fin c),
      (fun h => by cases (Prod.mk.inj (Sum.inr.inj h)).2), fun e => ?_, fun x => ?_⟩
    · have heq : e = toED (fromED e) := rfl
      cases hfe : fromED e with
      | inl e₀ =>
        have he : e = eCore e₀ := by rw [heq, hfe]; rfl
        subst he
        exact ⟨False.elim, (fun h => by rcases h with h | h <;> cases h)⟩
      | inr p' =>
        rcases p' with ⟨w', fl⟩
        have he : e = eId w' fl := by rw [heq, hfe]; rfl
        subst he
        cases fl
        · constructor
          · intro hw'; have h1 : w = w' := hw'; subst h1; exact Or.inl rfl
          · rintro (h | h)
            · exact (Prod.mk.inj (Sum.inr.inj h)).1.symm
            · cases (Prod.mk.inj (Sum.inr.inj h)).2
        · constructor
          · intro hw'; have h1 : w = w' := hw'; subst h1; exact Or.inr rfl
          · rintro (h | h)
            · cases (Prod.mk.inj (Sum.inr.inj h)).2
            · exact (Prod.mk.inj (Sum.inr.inj h)).1.symm
    · have hite : ∀ {P : Prop} {d₁ d₂ : Decidable P} (a b : F),
          @ite F P d₁ a b = @ite F P d₂ a b := fun {P} {d₁} {d₂} a b => by
        cases d₁ <;> cases d₂ <;> first | rfl | exact absurd ‹P› ‹¬P›
      exact hite 1 0
  -- Step 3: Build `tspec` by replacing `inr 0` with `foldLeaves vs0 (leaf (inrSock 0))` and
  -- `inr 1` with `foldLeaves vs1 (leaf (inrSock 1))`.
  let vs0 : List Dspec.V := (List.finRange ta).map fun a => inlId (.inl a)
  let vs1 : List Dspec.V :=
    ((List.finRange tb).map fun b => inlId (.inr (.inl b))) ++
    ((List.finRange tc).map fun e' => inlId (.inr (.inr e')))
  let t0 : BinTree Dspec.V := foldLeaves vs0 (.leaf (inrSock 0))
  let t1 : BinTree Dspec.V := foldLeaves vs1 (.leaf (inrSock 1))
  let subVert : Dk.V → BinTree Dspec.V := fun v =>
    match v with
    | .inl u => .leaf (inlCore u)
    | .inr ⟨0, _⟩ => t0
    | .inr ⟨_ + 1, _⟩ => t1
  let tspec : BinTree Dspec.V := binTreeSubst subVert tk
  -- Helper: `vs0` and `vs1` nodup and disjointness.
  have hvs0_nd : vs0.Nodup :=
    (List.nodup_finRange ta).map fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h))
  have hvs1_nd : vs1.Nodup := by
    rw [List.nodup_append]
    refine ⟨(List.nodup_finRange tb).map fun _ _ h =>
        Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h))),
      (List.nodup_finRange tc).map fun _ _ h =>
        Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h))),
      fun x hx y hy hxy => ?_⟩
    subst hxy
    rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨e', _, h⟩
    cases h
  have ht0_nd : (treeLeaves t0).Nodup :=
    nodup_treeLeaves_foldLeaves hvs0_nd (List.nodup_singleton _) fun v hv hm => by
      simp only [treeLeaves_leaf, List.mem_singleton] at hm
      rcases List.mem_map.mp hv with ⟨a, _, rfl⟩
      cases hm
  have ht1_nd : (treeLeaves t1).Nodup :=
    nodup_treeLeaves_foldLeaves hvs1_nd (List.nodup_singleton _) fun v hv hm => by
      simp only [treeLeaves_leaf, List.mem_singleton] at hm
      rcases List.mem_append.mp hv with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨b, _, rfl⟩; cases hm
      · rcases List.mem_map.mp h2 with ⟨e', _, rfl⟩; cases hm
  -- Classify leaves of `subVert v`.
  have hmem_subVert : ∀ (v : Dk.V) (x : Dspec.V),
      x ∈ treeLeaves (subVert v) ↔
        match (v : Rk.core.V ⊕ Fin 2), (x : (Rk.core.V ⊕ (Fin ta ⊕ Fin tb ⊕ Fin tc)) ⊕ Fin 2) with
        | .inl u, .inl (.inl u') => u = u'
        | .inr ⟨0, _⟩, .inr ⟨0, _⟩ => True
        | .inr ⟨0, _⟩, .inl (.inr (.inl _)) => True
        | .inr ⟨_ + 1, _⟩, .inr ⟨_ + 1, _⟩ => True
        | .inr ⟨_ + 1, _⟩, .inl (.inr (.inr _)) => True
        | _, _ => False := by
    intro v x
    cases v with
    | inl u =>
      simp only [subVert, treeLeaves_leaf, List.mem_singleton]
      rcases x with (u' | w) | s
      · exact ⟨fun h => (Sum.inl.inj (Sum.inl.inj h)).symm, fun h => h ▸ rfl⟩
      · exact ⟨(fun h => by cases h), False.elim⟩
      · exact ⟨(fun h => by cases h), False.elim⟩
    | inr s =>
      rcases s with ⟨sv, hlt⟩
      cases sv with
      | zero =>
        change x ∈ treeLeaves t0 ↔ _
        dsimp only [t0]
        rw [treeLeaves_foldLeaves]
        simp only [treeLeaves_leaf, List.mem_singleton, vs0, List.mem_map, List.mem_finRange,
          true_and]
        rcases x with (u' | (a | b | e')) | ⟨sv', hlt'⟩
        · exact ⟨(fun h => by rcases h with ⟨_, h⟩ | h <;> cases h), False.elim⟩
        · exact ⟨fun _ => True.intro, fun _ => Or.inl ⟨a, rfl⟩⟩
        · exact ⟨(fun h => by rcases h with ⟨_, h⟩ | h <;> cases h), False.elim⟩
        · exact ⟨(fun h => by rcases h with ⟨_, h⟩ | h <;> cases h), False.elim⟩
        · cases sv' with
          | zero => exact ⟨fun _ => True.intro, fun _ => Or.inr rfl⟩
          | succ sv'' =>
            cases sv'' with
            | zero =>
              exact ⟨(fun h => by
                rcases h with ⟨_, h⟩ | h
                · cases h
                · have h' : (1 : ℕ) = 0 := congrArg Fin.val (Sum.inr.inj h); omega), False.elim⟩
            | succ sv''' => exact absurd (show sv''' + 2 < 2 from hlt') (by omega)
      | succ sv' =>
        cases sv' with
        | zero =>
          change x ∈ treeLeaves t1 ↔ _
          dsimp only [t1]
          rw [treeLeaves_foldLeaves]
          simp only [treeLeaves_leaf, List.mem_singleton, vs1, List.mem_append,
            List.mem_map, List.mem_finRange, true_and]
          rcases x with (u' | (a | b | e')) | ⟨sv2, hlt2⟩
          · exact ⟨(fun h => by rcases h with (⟨_, h⟩ | ⟨_, h⟩) | h <;> cases h), False.elim⟩
          · exact ⟨(fun h => by
              rcases h with (⟨_, h⟩ | ⟨_, h⟩) | h <;> cases h), False.elim⟩
          · exact ⟨fun _ => True.intro, fun _ => Or.inl (Or.inl ⟨b, rfl⟩)⟩
          · exact ⟨fun _ => True.intro, fun _ => Or.inl (Or.inr ⟨e', rfl⟩)⟩
          · cases sv2 with
            | zero =>
              exact ⟨(fun h => by
                rcases h with (⟨_, h⟩ | ⟨_, h⟩) | h
                · cases h
                · cases h
                · have h' : (0 : ℕ) = 1 := congrArg Fin.val (Sum.inr.inj h); omega), False.elim⟩
            | succ sv2' =>
              cases sv2' with
              | zero => exact ⟨fun _ => True.intro, fun _ => Or.inr rfl⟩
              | succ sv2'' => exact absurd (show sv2'' + 2 < 2 from hlt2) (by omega)
        | succ sv'' => exact absurd (show sv'' + 2 < 2 from hlt) (by omega)
  have hsubVert_disj : ∀ {v₁ v₂ : Dk.V}, v₁ ≠ v₂ → ∀ x,
      x ∈ treeLeaves (subVert v₁) → x ∉ treeLeaves (subVert v₂) := by
    intro v₁ v₂ hne x h1 h2
    rw [hmem_subVert] at h1 h2
    cases v₁ with
    | inl u₁ =>
      cases v₂ with
      | inl u₂ =>
        rcases x with (u' | _) | _
        · exact hne (congrArg Sum.inl (h1.trans h2.symm))
        · exact h1
        · exact h1
      | inr s₂ =>
        rcases x with (u' | _) | _
        · fin_cases s₂ <;> exact h2
        · exact h1
        · exact h1
    | inr s₁ =>
      cases v₂ with
      | inl u₂ =>
        rcases x with (u' | _) | _
        · fin_cases s₁ <;> exact h1
        · exact h2
        · exact h2
      | inr s₂ =>
        fin_cases s₁ <;> fin_cases s₂
        · exact hne rfl
        · rcases x with (u' | (a | b | e')) | s'
          · exact h1
          · exact h2
          · exact h1
          · exact h1
          · fin_cases s'
            · exact h2
            · exact h1
        · rcases x with (u' | (a | b | e')) | s'
          · exact h1
          · exact h1
          · exact h2
          · exact h2
          · fin_cases s'
            · exact h1
            · exact h2
        · exact hne rfl
  have htspec_leaves : ∀ (q : BinTree Dk.V), (treeLeaves q).Nodup →
      (treeLeaves (binTreeSubst subVert q)).Nodup ∧
      ∀ x, x ∈ treeLeaves (binTreeSubst subVert q) ↔
        ∃ v ∈ treeLeaves q, x ∈ treeLeaves (subVert v) := by
    intro q
    induction q with
    | leaf v =>
      intro _
      rw [binTreeSubst_leaf]
      refine ⟨?_, fun x => by simp ⟩
      cases v with
      | inl u => exact List.nodup_singleton _
      | inr s => fin_cases s <;> [exact ht0_nd; exact ht1_nd]
    | node l r ihl ihr =>
      intro hnd
      rw [treeLeaves_node, List.nodup_append] at hnd
      obtain ⟨hndL, hmemL⟩ := ihl hnd.1
      obtain ⟨hndR, hmemR⟩ := ihr hnd.2.1
      rw [binTreeSubst_node]
      refine ⟨?_, fun x => ?_⟩
      · rw [treeLeaves_node, List.nodup_append]
        refine ⟨hndL, hndR, fun x hx y hy hxy => ?_⟩
        subst hxy
        rcases (hmemL x).mp hx with ⟨v₁, hv₁, hx₁⟩
        rcases (hmemR x).mp hy with ⟨v₂, hv₂, hx₂⟩
        exact hsubVert_disj (hnd.2.2 v₁ hv₁ v₂ hv₂) x hx₁ hx₂
      · simp only [treeLeaves_node, List.mem_append, hmemL, hmemR]
        constructor
        · rintro (⟨v, hv, hx⟩ | ⟨v, hv, hx⟩)
          · exact ⟨v, Or.inl hv, hx⟩
          · exact ⟨v, Or.inr hv, hx⟩
        · rintro ⟨v, hvL | hvR, hx⟩
          · exact Or.inl ⟨v, hvL, hx⟩
          · exact Or.inr ⟨v, hvR, hx⟩
  have htspec_exec : Dspec.IsExecTree tspec := by
    obtain ⟨hnd, hmem⟩ := htspec_leaves tk htk.1
    refine ⟨hnd, ?_⟩
    ext x
    rw [← mem_treeLeaves_iff_mem_leafSet, hmem]
    simp only [Set.mem_univ, iff_true]
    have hall : ∀ v : Dk.V, v ∈ treeLeaves tk := fun v =>
      (mem_treeLeaves_iff_mem_leafSet tk v).mpr (by rw [htk.2]; trivial)
    rcases x with (u | (a | b | e')) | s
    · exact ⟨.inl u, hall _, (hmem_subVert (.inl u) _).mpr rfl⟩
    · exact ⟨vSockK0, hall _, (hmem_subVert vSockK0 _).mpr True.intro⟩
    · exact ⟨vSockK1, hall _, (hmem_subVert vSockK1 _).mpr True.intro⟩
    · exact ⟨vSockK1, hall _, (hmem_subVert vSockK1 _).mpr True.intro⟩
    · fin_cases s
      · exact ⟨vSockK0, hall _, (hmem_subVert vSockK0 _).mpr True.intro⟩
      · exact ⟨vSockK1, hall _, (hmem_subVert vSockK1 _).mpr True.intro⟩
  -- Step 4: Bound `subBoundary` of `binTreeSubst subVert q` for any subtree `q` of `tk`!
  -- Every `eCore e₀ ∈ Dspec.subBoundary (treeFinset (binTreeSubst subVert q))` satisfies
  -- `e₀ ∈ Dk.subBoundary (treeFinset q)`, and among spectator edges, ONLY the `ta + tb + tc`
  -- "active" edges `{eId (.inl a) true, eId (.inr (.inl b)) false, eId (.inr (.inr e')) true}`
  -- can appear in `Dspec.subBoundary (treeFinset (binTreeSubst subVert q))`!
  let activeSpec : Finset Dspec.E :=
    Finset.univ.image fun w : Fin ta ⊕ Fin tb ⊕ Fin tc =>
      match w with
      | .inl a => eId (.inl a) true
      | .inr (.inl b) => eId (.inr (.inl b)) false
      | .inr (.inr e') => eId (.inr (.inr e')) true
  have hcard_active : ∏ e ∈ activeSpec, Fintype.card (Dspec.idx e) = c ^ (ta + tb + tc) := by
    have hinj : Function.Injective (fun w : Fin ta ⊕ Fin tb ⊕ Fin tc =>
        match w with
        | .inl a => eId (.inl a) true
        | .inr (.inl b) => eId (.inr (.inl b)) false
        | .inr (.inr e') => eId (.inr (.inr e')) true) := by
      intro w₁ w₂ h
      rcases w₁ with a₁ | b₁ | e₁ <;> rcases w₂ with a₂ | b₂ | e₂ <;>
        exact (Prod.mk.inj (Sum.inr.inj h)).1
    rw [Finset.prod_image (fun x _ y _ h => hinj h)]
    have hconst : ∀ w : Fin ta ⊕ Fin tb ⊕ Fin tc,
        Fintype.card (Dspec.idx (match w with
          | .inl a => eId (.inl a) true
          | .inr (.inl b) => eId (.inr (.inl b)) false
          | .inr (.inr e') => eId (.inr (.inr e')) true)) = c := fun w => by
      rcases w with a | b | e' <;> exact Fintype.card_fin c
    rw [Finset.prod_congr rfl fun w _ => hconst w, Finset.prod_const, Finset.card_univ]
    simp [pow_add, mul_assoc]
  have hinc_spec_core : ∀ (v : Dk.V) (e₀ : Dk.E),
      Dk.inc v e₀ ↔ ∃ x ∈ treeLeaves (subVert v), Dspec.inc x (eCore e₀) := fun v e₀ => by
    cases v with
    | inl u =>
      simp only [subVert, treeLeaves_leaf, List.mem_singleton, exists_eq_left]
      rfl
    | inr s =>
      rcases s with ⟨sv, hlt⟩
      cases sv with
      | zero =>
        constructor
        · intro hinc
          refine ⟨inrSock 0, (hmem_subVert vSockK0 (inrSock 0)).mpr True.intro, ?_⟩
          have hinc' := (Rk.isInputMode_iff (k := ⟨0, hlt⟩) (e := e₀)).mp hinc
          rcases hinc' with ⟨hbd, m₀, hm₀⟩
          exact (Rspec.isInputMode_iff (k := s0s) (e := (.inl e₀ : Rspec.core.E))).mpr
            ⟨hbd, .inl m₀, by rw [hbe_inl, hm₀]⟩
        · rintro ⟨x, hx, hinc⟩
          have hx' := (hmem_subVert vSockK0 x).mp hx
          rcases x with (u' | (a | b | e')) | ⟨sv', hlt'⟩
          · exact False.elim hx'
          · cases hinc
          · exact False.elim hx'
          · exact False.elim hx'
          · cases sv' with
            | zero =>
              have hinc' := (Rspec.isInputMode_iff (k := s0s)
                (e := (.inl e₀ : Rspec.core.E))).mp hinc
              rcases hinc' with ⟨hbd, m', hm'⟩
              refine (Rk.isInputMode_iff (k := s0k) (e := e₀)).mpr ?_
              cases hbe : Rk.boundaryEquiv ⟨e₀, hbd⟩ with
              | inl q' =>
                rcases q' with ⟨⟨sv2, hlt2⟩, m₀⟩
                cases sv2 with
                | zero => exact ⟨hbd, m₀, hbe⟩
                | succ sv2' =>
                  cases sv2' with
                  | zero =>
                    have hm'' := (hbe_inl e₀ hbd).symm.trans hm'
                    rw [hbe] at hm''
                    exact absurd hm''.symm hs0_ne_s1
                  | succ sv2'' => exact absurd (show sv2'' + 2 < 2 from hlt2) (by omega)
              | inr m₀ =>
                have hm'' := (hbe_inl e₀ hbd).symm.trans hm'
                rw [hbe] at hm''; cases hm''
            | succ sv'' =>
              cases sv'' with
              | zero => exact False.elim hx'
              | succ sv''' => exact absurd (show sv''' + 2 < 2 from hlt') (by omega)
      | succ sv' =>
        cases sv' with
        | zero =>
          constructor
          · intro hinc
            refine ⟨inrSock 1, (hmem_subVert vSockK1 (inrSock 1)).mpr True.intro, ?_⟩
            have hinc' := (Rk.isInputMode_iff (k := ⟨0 + 1, hlt⟩) (e := e₀)).mp hinc
            rcases hinc' with ⟨hbd, m₀, hm₀⟩
            exact (Rspec.isInputMode_iff (k := s1s) (e := (.inl e₀ : Rspec.core.E))).mpr
              ⟨hbd, .inl m₀, by rw [hbe_inl, hm₀]⟩
          · rintro ⟨x, hx, hinc⟩
            have hx' := (hmem_subVert vSockK1 x).mp hx
            rcases x with (u' | (a | b | e')) | ⟨sv2, hlt2⟩
            · exact False.elim hx'
            · exact False.elim hx'
            · cases hinc
            · cases hinc
            · cases sv2 with
              | zero => exact False.elim hx'
              | succ sv2' =>
                cases sv2' with
                | zero =>
                  have hinc' := (Rspec.isInputMode_iff (k := s1s)
                    (e := (.inl e₀ : Rspec.core.E))).mp hinc
                  rcases hinc' with ⟨hbd, m', hm'⟩
                  refine (Rk.isInputMode_iff (k := s1k) (e := e₀)).mpr ?_
                  cases hbe : Rk.boundaryEquiv ⟨e₀, hbd⟩ with
                  | inl q' =>
                    rcases q' with ⟨⟨sv3, hlt3⟩, m₀⟩
                    cases sv3 with
                    | zero =>
                      have hm'' := (hbe_inl e₀ hbd).symm.trans hm'
                      rw [hbe] at hm''
                      exact absurd hm'' hs0_ne_s1
                    | succ sv3' =>
                      cases sv3' with
                      | zero => exact ⟨hbd, m₀, hbe⟩
                      | succ sv3'' => exact absurd (show sv3'' + 2 < 2 from hlt3) (by omega)
                  | inr m₀ =>
                    have hm'' := (hbe_inl e₀ hbd).symm.trans hm'
                    rw [hbe] at hm''; cases hm''
                | succ sv2'' => exact absurd (show sv2'' + 2 < 2 from hlt2) (by omega)
        | succ sv'' => exact absurd (show sv'' + 2 < 2 from hlt) (by omega)
  have hbd_spec_core : ∀ e₀ : Dk.E, Dspec.boundary (eCore e₀) ↔ Dk.boundary e₀ := fun e₀ => by
    refine (Rspec.isOutputMode_iff (e := (.inl e₀ : Rspec.core.E))).trans
      (Iff.trans ?_ (Rk.isOutputMode_iff (e := e₀)).symm)
    constructor
    · rintro ⟨hbd, m', hm'⟩
      cases hbe : Rk.boundaryEquiv ⟨e₀, hbd⟩ with
      | inl q' =>
        rcases q' with ⟨⟨sv, hlt⟩, m₀⟩
        cases sv with
        | zero =>
          have hm'' := (hbe_inl e₀ hbd).symm.trans hm'
          rw [hbe] at hm''; cases hm''
        | succ sv' =>
          cases sv' with
          | zero =>
            have hm'' := (hbe_inl e₀ hbd).symm.trans hm'
            rw [hbe] at hm''; cases hm''
          | succ sv'' => exact absurd (show sv'' + 2 < 2 from hlt) (by omega)
      | inr m₀ => exact ⟨hbd, m₀, hbe⟩
    · rintro ⟨hbd, m₀, hm₀⟩
      exact ⟨hbd, .inl m₀, by rw [hbe_inl, hm₀]⟩
  have hsubBd_subst : ∀ (q : BinTree Dk.V), (treeLeaves q).Nodup →
      Dspec.subBoundary (treeFinset (binTreeSubst subVert q)) ⊆
        (Dk.subBoundary (treeFinset q)).image eCore ∪ activeSpec := by
    intro q hnd e he
    have hmem_q := (htspec_leaves q hnd).2
    rw [Dspec.mem_subBoundary_iff] at he
    rcases he with ⟨⟨x, hx, hinc⟩, hbd | ⟨y, hy, hyinc⟩⟩
    · have heq : e = toED (fromED e) := rfl
      cases hfe : fromED e with
      | inl e₀ =>
        have he' : e = eCore e₀ := by rw [heq, hfe]; rfl
        subst he'
        rw [Finset.mem_union]; left
        rw [Finset.mem_image]
        refine ⟨e₀, ?_, rfl⟩
        rw [Dk.mem_subBoundary_iff]
        rw [mem_treeFinset_iff_mem_treeLeaves, hmem_q] at hx
        rcases hx with ⟨v, hv, hxv⟩
        exact ⟨⟨v, (mem_treeFinset_iff_mem_treeLeaves q v).mpr hv,
          (hinc_spec_core v e₀).mpr ⟨x, hxv, hinc⟩⟩, Or.inl ((hbd_spec_core e₀).mp hbd)⟩
      | inr p' =>
        rcases p' with ⟨w, fl⟩
        have he' : e = eId w fl := by rw [heq, hfe]; rfl
        subst he'
        rw [Finset.mem_union]; right
        rw [Finset.mem_image]
        rcases w with a | b | e' <;> cases fl
        · exfalso
          rcases (Rspec.isOutputMode_iff (e := (.inr (.inl a, false) : Rspec.core.E))).mp hbd with
            ⟨_, _, h⟩; cases h
        · exact ⟨.inl a, Finset.mem_univ _, rfl⟩
        · exfalso
          rcases (Rspec.isOutputMode_iff
            (e := (.inr (.inr (.inl b), false) : Rspec.core.E))).mp hbd with ⟨_, _, h⟩; cases h
        · exfalso
          rcases (Rspec.isOutputMode_iff
            (e := (.inr (.inr (.inl b), true) : Rspec.core.E))).mp hbd with ⟨_, _, h⟩; cases h
        · exfalso
          rcases (Rspec.isOutputMode_iff
            (e := (.inr (.inr (.inr e'), false) : Rspec.core.E))).mp hbd with ⟨_, _, h⟩; cases h
        · exact ⟨.inr (.inr e'), Finset.mem_univ _, rfl⟩
    · have heq : e = toED (fromED e) := rfl
      cases hfe : fromED e with
      | inl e₀ =>
        have he' : e = eCore e₀ := by rw [heq, hfe]; rfl
        subst he'
        rw [Finset.mem_union]; left
        rw [Finset.mem_image]
        refine ⟨e₀, ?_, rfl⟩
        rw [Dk.mem_subBoundary_iff]
        rw [mem_treeFinset_iff_mem_treeLeaves, hmem_q] at hx
        rcases hx with ⟨v, hv, hxv⟩
        -- Find `w : Dk.V` owning `y`.
        have hy_owner : ∃ w : Dk.V, y ∈ treeLeaves (subVert w) := by
          rcases y with (u' | (a | b | e')) | s'
          · exact ⟨.inl u', (hmem_subVert (.inl u') (inlCore u')).mpr rfl⟩
          · exact ⟨vSockK0, (hmem_subVert vSockK0 _).mpr True.intro⟩
          · exact ⟨vSockK1, (hmem_subVert vSockK1 _).mpr True.intro⟩
          · exact ⟨vSockK1, (hmem_subVert vSockK1 _).mpr True.intro⟩
          · fin_cases s'
            · exact ⟨vSockK0, (hmem_subVert vSockK0 _).mpr True.intro⟩
            · exact ⟨vSockK1, (hmem_subVert vSockK1 _).mpr True.intro⟩
        rcases hy_owner with ⟨w, hyw⟩
        have hw_not : w ∉ treeFinset q := fun hwm =>
          hy ((mem_treeFinset_iff_mem_treeLeaves _ y).mpr
            ((hmem_q y).mpr ⟨w, (mem_treeFinset_iff_mem_treeLeaves q w).mp hwm, hyw⟩))
        exact ⟨⟨v, (mem_treeFinset_iff_mem_treeLeaves q v).mpr hv,
          (hinc_spec_core v e₀).mpr ⟨x, hxv, hinc⟩⟩,
          Or.inr ⟨w, hw_not, (hinc_spec_core w e₀).mpr ⟨y, hyw, hyinc⟩⟩⟩
      | inr p' =>
        rcases p' with ⟨w, fl⟩
        have he' : e = eId w fl := by rw [heq, hfe]; rfl
        subst he'
        rw [Finset.mem_union]; right
        rw [Finset.mem_image]
        rw [mem_treeFinset_iff_mem_treeLeaves, hmem_q] at hx
        rcases hx with ⟨v, hv, hxv⟩
        -- Show `eId (.inl a) false`, `eId (.inr (.inl b)) true`, `eId (.inr (.inr e')) false`
        -- are internal to `t0` / `t1`, so `x` and `y` cannot split across `q`!
        have hboth_in : ∀ (vs : Dk.V) (x' y' : Dspec.V),
            x' ∈ treeLeaves (subVert vs) → y' ∈ treeLeaves (subVert vs) →
            x' ∈ treeLeaves (binTreeSubst subVert q) →
            y' ∉ treeFinset (binTreeSubst subVert q) → False := fun vs x' y' hx' hy' hxq hyq => by
          rcases (hmem_q x').mp hxq with ⟨v', hv', hxv'⟩
          have hvs : v' = vs := by
            by_contra hne
            exact hsubVert_disj hne x' hxv' hx'
          subst hvs
          exact hyq ((mem_treeFinset_iff_mem_treeLeaves _ y').mpr ((hmem_q y').mpr ⟨_, hv', hy'⟩))
        rcases w with a | b | e' <;> cases fl
        · -- `eId (.inl a) false` is only incident to `inlId (.inl a)` and `inrSock 0` (in `t0`).
          have hx0 : x ∈ treeLeaves (subVert vSockK0) := by
            rcases x with (u | w') | s
            · cases hinc
            · have : w' = .inl a := hinc; subst this; exact (hmem_subVert vSockK0 _).mpr True.intro
            · fin_cases s
              · exact (hmem_subVert vSockK0 _).mpr True.intro
              · rcases (Rspec.isInputMode_iff (k := s1s)
                  (e := (.inr (.inl a, false) : Rspec.core.E))).mp hinc with ⟨_, _, h⟩
                exact absurd h hs0_ne_s1
          have hy0 : y ∈ treeLeaves (subVert vSockK0) := by
            rcases y with (u | w') | s
            · cases hyinc
            · have : w' = .inl a := hyinc; subst this; exact (hmem_subVert vSockK0 _).mpr True.intro
            · fin_cases s
              · exact (hmem_subVert vSockK0 _).mpr True.intro
              · rcases (Rspec.isInputMode_iff (k := s1s)
                  (e := (.inr (.inl a, false) : Rspec.core.E))).mp hyinc with ⟨_, _, h⟩
                exact absurd h hs0_ne_s1
          exact False.elim (hboth_in vSockK0 x y hx0 hy0 ((hmem_q x).mpr ⟨v, hv, hxv⟩) hy)
        · exact ⟨.inl a, Finset.mem_univ _, rfl⟩
        · exact ⟨.inr (.inl b), Finset.mem_univ _, rfl⟩
        · -- `eId (.inr (.inl b)) true` is only incident to `inlId (.inr (.inl b))` and `inrSock 1`!
          have hx1 : x ∈ treeLeaves (subVert vSockK1) := by
            rcases x with (u | w') | s
            · cases hinc
            · have : w' = .inr (.inl b) := hinc; subst this
              exact (hmem_subVert vSockK1 _).mpr True.intro
            · fin_cases s
              · rcases (Rspec.isInputMode_iff (k := s0s)
                  (e := (.inr (.inr (.inl b), true) : Rspec.core.E))).mp hinc with ⟨_, _, h⟩
                exact absurd h.symm hs0_ne_s1
              · exact (hmem_subVert vSockK1 _).mpr True.intro
          have hy1 : y ∈ treeLeaves (subVert vSockK1) := by
            rcases y with (u | w') | s
            · cases hyinc
            · have : w' = .inr (.inl b) := hyinc; subst this
              exact (hmem_subVert vSockK1 _).mpr True.intro
            · fin_cases s
              · rcases (Rspec.isInputMode_iff (k := s0s)
                  (e := (.inr (.inr (.inl b), true) : Rspec.core.E))).mp hyinc with ⟨_, _, h⟩
                exact absurd h.symm hs0_ne_s1
              · exact (hmem_subVert vSockK1 _).mpr True.intro
          exact False.elim (hboth_in vSockK1 x y hx1 hy1 ((hmem_q x).mpr ⟨v, hv, hxv⟩) hy)
        · -- `eId (.inr (.inr e')) false` is only incident to `inlId` & `inrSock 1` (in `t1`).
          have hx1 : x ∈ treeLeaves (subVert vSockK1) := by
            rcases x with (u | w') | s
            · cases hinc
            · have : w' = .inr (.inr e') := hinc; subst this
              exact (hmem_subVert vSockK1 _).mpr True.intro
            · fin_cases s
              · rcases (Rspec.isInputMode_iff (k := s0s)
                  (e := (.inr (.inr (.inr e'), false) : Rspec.core.E))).mp hinc with ⟨_, _, h⟩
                exact absurd h.symm hs0_ne_s1
              · exact (hmem_subVert vSockK1 _).mpr True.intro
          have hy1 : y ∈ treeLeaves (subVert vSockK1) := by
            rcases y with (u | w') | s
            · cases hyinc
            · have : w' = .inr (.inr e') := hyinc; subst this
              exact (hmem_subVert vSockK1 _).mpr True.intro
            · fin_cases s
              · rcases (Rspec.isInputMode_iff (k := s0s)
                  (e := (.inr (.inr (.inr e'), false) : Rspec.core.E))).mp hyinc with ⟨_, _, h⟩
                exact absurd h.symm hs0_ne_s1
              · exact (hmem_subVert vSockK1 _).mpr True.intro
          exact False.elim (hboth_in vSockK1 x y hx1 hy1 ((hmem_q x).mpr ⟨v, hv, hxv⟩) hy)
        · exact ⟨.inr (.inr e'), Finset.mem_univ _, rfl⟩
  -- Step 5: Compute `nodeCost` bound for folding `vs0` onto `inrSock 0` and `vs1` onto `inrSock 1`.
  have hprod_in0_core : ∏ e ∈ Finset.univ.filter (fun e₀ : Dk.E => Rk.isInputMode s0k e₀),
      Fintype.card (Dspec.idx (eCore e)) = p ^ k * q ^ k := by
    let S0 := Finset.univ.filter (fun e₀ : Dk.E => Rk.isInputMode s0k e₀)
    have hbij : ∏ e ∈ S0, Fintype.card (Dspec.idx (eCore e)) =
        ∏ m₀ : Ak.inModes s0k, Fintype.card (Ak.inIdx s0k m₀) := by
      refine Finset.prod_bij (fun e he => Rk.inModeEquiv s0k ⟨e, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun e₁ _ e₂ _ h => congrArg Subtype.val ((Rk.inModeEquiv s0k).injective h))
        (fun m₀ _ => ?_) (fun e he => ?_)
      · let b := Rk.boundaryEquiv.symm (.inl ⟨s0k, m₀⟩)
        have hin : Rk.isInputMode s0k b.1 :=
          (Rk.isInputMode_iff s0k b.1).mpr ⟨b.2, m₀, Equiv.apply_symm_apply _ _⟩
        refine ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩, ?_⟩
        have hbe := Rk.boundaryEquiv_inModeEquiv s0k ⟨b.1, hin⟩
        have hbe' : Rk.boundaryEquiv ⟨b.1, b.2⟩ = .inl ⟨s0k, m₀⟩ := Equiv.apply_symm_apply _ _
        have hsig : (⟨s0k, Rk.inModeEquiv s0k ⟨b.1, hin⟩⟩ : Σ s : Fin Ak.arity, Ak.inModes s) =
            ⟨s0k, m₀⟩ := Sum.inl.inj (hbe.symm.trans hbe')
        exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
      · have hin : Rk.isInputMode s0k e := (Finset.mem_filter.mp he).2
        have hbe := Rk.boundaryEquiv_inModeEquiv s0k ⟨e, hin⟩
        have hidx : Ak.allIdx (Rk.boundaryEquiv ⟨e, hin.1⟩) =
            Ak.inIdx s0k (Rk.inModeEquiv s0k ⟨e, hin⟩) := by
          rw [hbe, SocketedMap.allIdx_inl]
        exact Fintype.card_congr ((Rk.idxEquiv ⟨e, hin.1⟩).trans (Equiv.cast hidx))
    rw [hbij]
    change (∏ m₀ : Fin 2 × ULift (Fin k), Fintype.card (matMulInIdx p q m 0 m₀.1)) = p ^ k * q ^ k
    rw [Fintype.prod_prod_type, Fin.prod_univ_two]
    change (∏ _ : ULift (Fin k), Fintype.card (Fin p)) *
      (∏ _ : ULift (Fin k), Fintype.card (Fin q)) = p ^ k * q ^ k
    simp
  have hprod_in1_core : ∏ e ∈ Finset.univ.filter (fun e₀ : Dk.E => Rk.isInputMode s1k e₀),
      Fintype.card (Dspec.idx (eCore e)) = q ^ k * m ^ k := by
    let S1 := Finset.univ.filter (fun e₀ : Dk.E => Rk.isInputMode s1k e₀)
    have hbij : ∏ e ∈ S1, Fintype.card (Dspec.idx (eCore e)) =
        ∏ m₀ : Ak.inModes s1k, Fintype.card (Ak.inIdx s1k m₀) := by
      refine Finset.prod_bij (fun e he => Rk.inModeEquiv s1k ⟨e, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun e₁ _ e₂ _ h => congrArg Subtype.val ((Rk.inModeEquiv s1k).injective h))
        (fun m₀ _ => ?_) (fun e he => ?_)
      · let b := Rk.boundaryEquiv.symm (.inl ⟨s1k, m₀⟩)
        have hin : Rk.isInputMode s1k b.1 :=
          (Rk.isInputMode_iff s1k b.1).mpr ⟨b.2, m₀, Equiv.apply_symm_apply _ _⟩
        refine ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩, ?_⟩
        have hbe := Rk.boundaryEquiv_inModeEquiv s1k ⟨b.1, hin⟩
        have hbe' : Rk.boundaryEquiv ⟨b.1, b.2⟩ = .inl ⟨s1k, m₀⟩ := Equiv.apply_symm_apply _ _
        have hsig : (⟨s1k, Rk.inModeEquiv s1k ⟨b.1, hin⟩⟩ : Σ s : Fin Ak.arity, Ak.inModes s) =
            ⟨s1k, m₀⟩ := Sum.inl.inj (hbe.symm.trans hbe')
        exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
      · have hin : Rk.isInputMode s1k e := (Finset.mem_filter.mp he).2
        have hbe := Rk.boundaryEquiv_inModeEquiv s1k ⟨e, hin⟩
        have hidx : Ak.allIdx (Rk.boundaryEquiv ⟨e, hin.1⟩) =
            Ak.inIdx s1k (Rk.inModeEquiv s1k ⟨e, hin⟩) := by
          rw [hbe, SocketedMap.allIdx_inl]
        exact Fintype.card_congr ((Rk.idxEquiv ⟨e, hin.1⟩).trans (Equiv.cast hidx))
    rw [hbij]
    change (∏ m₀ : Fin 2 × ULift (Fin k), Fintype.card (matMulInIdx p q m 1 m₀.1)) = q ^ k * m ^ k
    rw [Fintype.prod_prod_type, Fin.prod_univ_two]
    change (∏ _ : ULift (Fin k), Fintype.card (Fin q)) *
      (∏ _ : ULift (Fin k), Fintype.card (Fin m)) = q ^ k * m ^ k
    simp
  have hprod_mono : ∀ {S₁ S₂ : Finset Dspec.E}, S₁ ⊆ S₂ →
      ∏ e ∈ S₁, Fintype.card (Dspec.idx e) ≤ ∏ e ∈ S₂, Fintype.card (Dspec.idx e) := fun hsub =>
    Finset.prod_le_prod_of_subset_of_one_le hsub fun e _ _ =>
      Fintype.card_pos_iff.mpr (Dspec.nonemptyIdx e)
  -- Bound `Dspec.execTreeCost t0` and `Dspec.execTreeCost t1`.
  have ht0_cost : Dspec.execTreeCost t0 ≤ c * (p ^ k * q ^ k * c ^ (ta + tb)) := by
    have hstep : ∀ (u : Dspec.V) (acc : BinTree Dspec.V), u ∈ vs0 →
        treeFinset (.leaf (inrSock 0)) ⊆ treeFinset acc →
        treeFinset acc ⊆ vs0.toFinset ∪ treeFinset (.leaf (inrSock 0)) →
        u ∉ treeFinset acc →
        Dspec.nodeCost (.leaf u) acc ≤ c * (p ^ k * q ^ k * c ^ (ta + tb)) := by
      intro u acc hu hsub1 hsub2 hu_not
      rcases List.mem_map.mp hu with ⟨a₀, _, rfl⟩
      rw [Dspec.nodeCost_eq_prod, treeFinset_leaf]
      let coreIn0 : Finset Dspec.E :=
        (Finset.univ.filter fun e₀ : Dk.E => Rk.isInputMode s0k e₀).image eCore
      let specA : Finset Dspec.E :=
        Finset.univ.image fun a : Fin ta =>
          if inlId (.inl a) ∈ treeFinset acc then eId (.inl a) true else eId (.inl a) false
      let specB : Finset Dspec.E :=
        Finset.univ.image fun b : Fin tb => eId (.inr (.inl b)) false
      let target : Finset Dspec.E := insert (eId (.inl a₀) true) (coreIn0 ∪ (specA ∪ specB))
      have hsub_t : Dspec.subBoundary {inlId (.inl a₀)} ∪ Dspec.subBoundary (treeFinset acc) ⊆
          target := by
        intro e he
        have heq : e = toED (fromED e) := rfl
        rw [Finset.mem_union] at he
        rcases he with heu | heacc
        · rw [Dspec.mem_subBoundary_iff] at heu
          rcases heu.1 with ⟨v, hv, hinc⟩
          rw [Finset.mem_singleton] at hv; subst hv
          cases hfe : fromED e with
          | inl e₀ =>
            have he' : e = eCore e₀ := by rw [heq, hfe]; rfl
            subst he'; cases hinc
          | inr p' =>
            rcases p' with ⟨w, fl⟩
            have he' : e = eId w fl := by rw [heq, hfe]; rfl
            subst he'
            have hw : w = .inl a₀ := hinc.symm
            subst hw
            cases fl
            · refine Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a₀, Finset.mem_univ _, ?_⟩)))
              simp [hu_not]
            · exact Finset.mem_insert_self _ _
        · rw [Dspec.mem_subBoundary_iff] at heacc
          rcases heacc with ⟨⟨v, hv, hinc⟩, hbd | ⟨y, hy, hyinc⟩⟩
          · cases hfe : fromED e with
            | inl e₀ =>
              have he' : e = eCore e₀ := by rw [heq, hfe]; rfl
              subst he'
              have hv_in := hsub2 hv
              rw [Finset.mem_union, List.mem_toFinset, treeFinset_leaf,
                Finset.mem_singleton] at hv_in
              rcases hv_in with hv_vs | rfl
              · rcases List.mem_map.mp hv_vs with ⟨a, _, rfl⟩; cases hinc
              · refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr
                  ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩))
                exact (hinc_spec_core vSockK0 e₀).mpr
                  ⟨inrSock 0, (hmem_subVert vSockK0 _).mpr True.intro, hinc⟩
            | inr p' =>
              rcases p' with ⟨w, fl⟩
              have he' : e = eId w fl := by rw [heq, hfe]; rfl
              subst he'
              have hv_in := hsub2 hv
              rw [Finset.mem_union, List.mem_toFinset, treeFinset_leaf,
                Finset.mem_singleton] at hv_in
              rcases hv_in with hv_vs | rfl
              · rcases List.mem_map.mp hv_vs with ⟨a, _, rfl⟩
                have hw : w = .inl a := hinc.symm; subst hw
                cases fl
                · exfalso
                  rcases (Rspec.isOutputMode_iff
                    (e := (.inr (.inl a, false) : Rspec.core.E))).mp hbd with ⟨_, _, h⟩; cases h
                · refine Finset.mem_insert_of_mem (Finset.mem_union_right _
                    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩)))
                  simp [hv]
              · exfalso
                rcases (Rspec.isOutputMode_iff (e := (.inr (w, fl) : Rspec.core.E))).mp hbd with
                  ⟨_, _, h1⟩
                rcases (Rspec.isInputMode_iff (k := s0s)
                  (e := (.inr (w, fl) : Rspec.core.E))).mp hinc with ⟨_, _, h2⟩
                have h12 := h1.symm.trans h2; cases h12
          · cases hfe : fromED e with
            | inl e₀ =>
              have he' : e = eCore e₀ := by rw [heq, hfe]; rfl
              subst he'
              have hv_in := hsub2 hv
              rw [Finset.mem_union, List.mem_toFinset, treeFinset_leaf,
                Finset.mem_singleton] at hv_in
              rcases hv_in with hv_vs | rfl
              · rcases List.mem_map.mp hv_vs with ⟨a, _, rfl⟩; cases hinc
              · refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr
                  ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩))
                exact (hinc_spec_core vSockK0 e₀).mpr
                  ⟨inrSock 0, (hmem_subVert vSockK0 _).mpr True.intro, hinc⟩
            | inr p' =>
              rcases p' with ⟨w, fl⟩
              have he' : e = eId w fl := by rw [heq, hfe]; rfl
              subst he'
              have hv_in := hsub2 hv
              rw [Finset.mem_union, List.mem_toFinset, treeFinset_leaf,
                Finset.mem_singleton] at hv_in
              rcases hv_in with hv_vs | rfl
              · rcases List.mem_map.mp hv_vs with ⟨a, _, rfl⟩
                have hw : w = .inl a := hinc.symm; subst hw
                cases fl
                · -- `eId (.inl a) false` is only incident to `inlId (.inl a)` and `inrSock 0`,
                  -- both already in `acc`!
                  exfalso
                  have hinr0 : inrSock 0 ∈ treeFinset acc :=
                    hsub1 (by rw [treeFinset_leaf]; exact Finset.mem_singleton_self _)
                  rcases y with (u' | w') | s'
                  · cases hyinc
                  · have : w' = .inl a := hyinc; subst this; exact hy hv
                  · fin_cases s'
                    · exact hy hinr0
                    · rcases (Rspec.isInputMode_iff (k := s1s)
                        (e := (.inr (.inl a, false) : Rspec.core.E))).mp hyinc with ⟨_, _, h⟩
                      exact absurd h hs0_ne_s1
                · refine Finset.mem_insert_of_mem (Finset.mem_union_right _
                    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩)))
                  simp [hv]
              · -- `v = inrSock 0`: `e = eId (.inl a) false` (with `inlId (.inl a) ∉ acc`) or
                -- `e = eId (.inr (.inl b)) false`.
                rcases w with a | b | e' <;> cases fl
                · have ha_not : inlId (.inl a) ∉ treeFinset acc := fun hmem => by
                    rcases y with (u' | w') | s'
                    · cases hyinc
                    · have : w' = .inl a := hyinc; subst this; exact hy hmem
                    · fin_cases s'
                      · exact hy hv
                      · rcases (Rspec.isInputMode_iff (k := s1s)
                          (e := (.inr (.inl a, false) : Rspec.core.E))).mp hyinc with ⟨_, _, h⟩
                        exact absurd h hs0_ne_s1
                  refine Finset.mem_insert_of_mem (Finset.mem_union_right _
                    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩)))
                  simp [ha_not]
                · exfalso
                  rcases (Rspec.isInputMode_iff (k := s0s)
                    (e := (.inr (.inl a, true) : Rspec.core.E))).mp hinc with ⟨_, _, h⟩; cases h
                · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)))
                · exfalso
                  rcases (Rspec.isInputMode_iff (k := s0s)
                    (e := (.inr (.inr (.inl b), true) : Rspec.core.E))).mp hinc with ⟨_, _, h⟩
                  exact absurd h.symm hs0_ne_s1
                · exfalso
                  rcases (Rspec.isInputMode_iff (k := s0s)
                    (e := (.inr (.inr (.inr e'), false) : Rspec.core.E))).mp hinc with ⟨_, _, h⟩
                  exact absurd h.symm hs0_ne_s1
                · exfalso
                  rcases (Rspec.isInputMode_iff (k := s0s)
                    (e := (.inr (.inr (.inr e'), true) : Rspec.core.E))).mp hinc with ⟨_, _, h⟩
                  cases h
      have hprod_core0 : ∏ e ∈ coreIn0, Fintype.card (Dspec.idx e) = p ^ k * q ^ k := by
        dsimp only [coreIn0]
        rw [Finset.prod_image (g := eCore) (fun _ _ _ _ h => Sum.inl.inj h)]
        exact hprod_in0_core
      have hprod_A : ∏ e ∈ specA, Fintype.card (Dspec.idx e) ≤ c ^ ta := by
        calc ∏ e ∈ specA, Fintype.card (Dspec.idx e)
            = ∏ e ∈ specA, c := Finset.prod_congr rfl fun e he => by
                rcases Finset.mem_image.mp he with ⟨a, _, rfl⟩
                split_ifs <;> exact Fintype.card_fin c
          _ = c ^ specA.card := Finset.prod_const c
          _ ≤ c ^ ta := Nat.pow_le_pow_right hc
                ((Finset.card_image_le).trans (by simp))
      have hprod_B : ∏ e ∈ specB, Fintype.card (Dspec.idx e) ≤ c ^ tb := by
        calc ∏ e ∈ specB, Fintype.card (Dspec.idx e)
            = ∏ e ∈ specB, c := Finset.prod_congr rfl fun e he => by
                rcases Finset.mem_image.mp he with ⟨b, _, rfl⟩; exact Fintype.card_fin c
          _ = c ^ specB.card := Finset.prod_const c
          _ ≤ c ^ tb := Nat.pow_le_pow_right hc
                ((Finset.card_image_le).trans (by simp))
      have hprod_target : ∏ e ∈ target, Fintype.card (Dspec.idx e) ≤
          c * (p ^ k * q ^ k * c ^ (ta + tb)) := by
        have h1 : ∏ e ∈ target, Fintype.card (Dspec.idx e) ≤
            Fintype.card (Dspec.idx (eId (.inl a₀) true)) *
              ∏ e ∈ coreIn0 ∪ (specA ∪ specB), Fintype.card (Dspec.idx e) := by
          by_cases hmem : eId (.inl a₀) true ∈ coreIn0 ∪ (specA ∪ specB)
          · dsimp only [target]
            rw [Finset.insert_eq_of_mem hmem]
            exact Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.mpr (Dspec.nonemptyIdx _))
          · dsimp only [target]
            rw [Finset.prod_insert hmem]
        have hdisj1 : Disjoint coreIn0 (specA ∪ specB) := by
          rw [Finset.disjoint_left]; intro e he1 he2
          rcases Finset.mem_image.mp he1 with ⟨e₀, _, rfl⟩
          rw [Finset.mem_union] at he2
          rcases he2 with hA | hB
          · rcases Finset.mem_image.mp hA with ⟨a, _, h⟩; split_ifs at h
          · rcases Finset.mem_image.mp hB with ⟨b, _, h⟩; cases h
        have hdisj2 : Disjoint specA specB := by
          rw [Finset.disjoint_left]; intro e he1 he2
          rcases Finset.mem_image.mp he1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp he2 with ⟨b, _, h⟩
          split_ifs at h <;> cases h
        rw [Finset.prod_union hdisj1, Finset.prod_union hdisj2, hprod_core0] at h1
        have hc_eq : Fintype.card (Dspec.idx (eId (.inl a₀) true)) = c := Fintype.card_fin c
        rw [hc_eq] at h1
        calc ∏ e ∈ target, Fintype.card (Dspec.idx e)
            ≤ c * (p ^ k * q ^ k * ((∏ e ∈ specA, Fintype.card (Dspec.idx e)) *
                (∏ e ∈ specB, Fintype.card (Dspec.idx e)))) := h1
          _ ≤ c * (p ^ k * q ^ k * (c ^ ta * c ^ tb)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hprod_A hprod_B))
          _ = c * (p ^ k * q ^ k * c ^ (ta + tb)) := by rw [pow_add]
      exact (hprod_mono hsub_t).trans hprod_target
    have hfold := execTreeCost_foldLeaves_le Dspec vs0 (.leaf (inrSock 0))
      (c * (p ^ k * q ^ k * c ^ (ta + tb))) hstep hvs0_nd (fun v hv hm => by
        rw [treeFinset_leaf, Finset.mem_singleton] at hm
        rcases List.mem_map.mp hv with ⟨a, _, rfl⟩; cases hm)
    simpa [t0] using hfold
  have ht1_cost : Dspec.execTreeCost t1 ≤ c * (q ^ k * m ^ k * c ^ (tb + tc)) := by
    have hstep : ∀ (u : Dspec.V) (acc : BinTree Dspec.V), u ∈ vs1 →
        treeFinset (.leaf (inrSock 1)) ⊆ treeFinset acc →
        treeFinset acc ⊆ vs1.toFinset ∪ treeFinset (.leaf (inrSock 1)) →
        u ∉ treeFinset acc →
        Dspec.nodeCost (.leaf u) acc ≤ c * (q ^ k * m ^ k * c ^ (tb + tc)) := by
      intro u acc hu hsub1 hsub2 hu_not
      let coreIn1 : Finset Dspec.E :=
        (Finset.univ.filter fun e₀ : Dk.E => Rk.isInputMode s1k e₀).image eCore
      let specB : Finset Dspec.E :=
        Finset.univ.image fun b : Fin tb =>
          if inlId (.inr (.inl b)) ∈ treeFinset acc then eId (.inr (.inl b)) false
          else eId (.inr (.inl b)) true
      let specC : Finset Dspec.E :=
        Finset.univ.image fun e' : Fin tc =>
          if inlId (.inr (.inr e')) ∈ treeFinset acc then eId (.inr (.inr e')) true
          else eId (.inr (.inr e')) false
      have hu_case : (∃ b₀ : Fin tb, u = inlId (.inr (.inl b₀))) ∨
          (∃ e₀ : Fin tc, u = inlId (.inr (.inr e₀))) := by
        rcases List.mem_append.mp hu with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨b₀, _, rfl⟩; exact Or.inl ⟨b₀, rfl⟩
        · rcases List.mem_map.mp h2 with ⟨e₀, _, rfl⟩; exact Or.inr ⟨e₀, rfl⟩
      have hcard_new_step : ∃ eN : Dspec.E, Fintype.card (Dspec.idx eN) = c ∧
          Dspec.subBoundary {u} ∪ Dspec.subBoundary (treeFinset acc) ⊆
            insert eN (coreIn1 ∪ (specB ∪ specC)) := by
        have hacc_sub : Dspec.subBoundary (treeFinset acc) ⊆ coreIn1 ∪ (specB ∪ specC) := by
          intro e he
          have heq : e = toED (fromED e) := rfl
          rw [Dspec.mem_subBoundary_iff] at he
          rcases he with ⟨⟨v, hv, hinc⟩, hbd | ⟨y, hy, hyinc⟩⟩
          · cases hfe : fromED e with
            | inl e₀ =>
              have he' : e = eCore e₀ := by rw [heq, hfe]; rfl
              subst he'
              have hv_in := hsub2 hv
              rw [Finset.mem_union, List.mem_toFinset, treeFinset_leaf,
                Finset.mem_singleton] at hv_in
              rcases hv_in with hv_vs | rfl
              · rcases List.mem_append.mp hv_vs with h1 | h2
                · rcases List.mem_map.mp h1 with ⟨b, _, rfl⟩; cases hinc
                · rcases List.mem_map.mp h2 with ⟨e', _, rfl⟩; cases hinc
              · refine Finset.mem_union_left _ (Finset.mem_image.mpr
                  ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
                exact (hinc_spec_core vSockK1 e₀).mpr
                  ⟨inrSock 1, (hmem_subVert vSockK1 _).mpr True.intro, hinc⟩
            | inr p' =>
              rcases p' with ⟨w, fl⟩
              have he' : e = eId w fl := by rw [heq, hfe]; rfl
              subst he'
              have hv_in := hsub2 hv
              rw [Finset.mem_union, List.mem_toFinset, treeFinset_leaf,
                Finset.mem_singleton] at hv_in
              rcases hv_in with hv_vs | rfl
              · rcases List.mem_append.mp hv_vs with h1 | h2
                · rcases List.mem_map.mp h1 with ⟨b, _, rfl⟩
                  have hw : w = .inr (.inl b) := hinc.symm; subst hw
                  cases fl <;>
                    (rcases (Rspec.isOutputMode_iff
                      (e := (.inr (.inr (.inl b), _) : Rspec.core.E))).mp hbd with ⟨_, _, h⟩;
                     cases h)
                · rcases List.mem_map.mp h2 with ⟨e', _, rfl⟩
                  have hw : w = .inr (.inr e') := hinc.symm; subst hw
                  cases fl
                  · exfalso
                    rcases (Rspec.isOutputMode_iff
                      (e := (.inr (.inr (.inr e'), false) : Rspec.core.E))).mp hbd with ⟨_, _, h⟩
                    cases h
                  · refine Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨e', Finset.mem_univ _, ?_⟩))
                    simp [hv]
              · exfalso
                rcases (Rspec.isOutputMode_iff (e := (.inr (w, fl) : Rspec.core.E))).mp hbd with
                  ⟨_, _, h1⟩
                rcases (Rspec.isInputMode_iff (k := s1s)
                  (e := (.inr (w, fl) : Rspec.core.E))).mp hinc with ⟨_, _, h2⟩
                have h12 := h1.symm.trans h2; cases h12
          · cases hfe : fromED e with
            | inl e₀ =>
              have he' : e = eCore e₀ := by rw [heq, hfe]; rfl
              subst he'
              have hv_in := hsub2 hv
              rw [Finset.mem_union, List.mem_toFinset, treeFinset_leaf,
                Finset.mem_singleton] at hv_in
              rcases hv_in with hv_vs | rfl
              · rcases List.mem_append.mp hv_vs with h1 | h2
                · rcases List.mem_map.mp h1 with ⟨b, _, rfl⟩; cases hinc
                · rcases List.mem_map.mp h2 with ⟨e', _, rfl⟩; cases hinc
              · refine Finset.mem_union_left _ (Finset.mem_image.mpr
                  ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
                exact (hinc_spec_core vSockK1 e₀).mpr
                  ⟨inrSock 1, (hmem_subVert vSockK1 _).mpr True.intro, hinc⟩
            | inr p' =>
              rcases p' with ⟨w, fl⟩
              have he' : e = eId w fl := by rw [heq, hfe]; rfl
              subst he'
              have hv_in := hsub2 hv
              rw [Finset.mem_union, List.mem_toFinset, treeFinset_leaf,
                Finset.mem_singleton] at hv_in
              have hinr1 : inrSock 1 ∈ treeFinset acc :=
                hsub1 (by rw [treeFinset_leaf]; exact Finset.mem_singleton_self _)
              rcases hv_in with hv_vs | rfl
              · rcases List.mem_append.mp hv_vs with h1 | h2
                · rcases List.mem_map.mp h1 with ⟨b, _, rfl⟩
                  have hw : w = .inr (.inl b) := hinc.symm; subst hw
                  cases fl
                  · refine Finset.mem_union_right _ (Finset.mem_union_left _
                      (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, ?_⟩))
                    simp [hv]
                  · exfalso
                    rcases y with (u' | w') | s'
                    · cases hyinc
                    · have : w' = .inr (.inl b) := hyinc; subst this; exact hy hv
                    · fin_cases s'
                      · rcases (Rspec.isInputMode_iff (k := s0s)
                          (e := (.inr (.inr (.inl b), true) : Rspec.core.E))).mp hyinc with
                          ⟨_, _, h⟩; exact absurd h.symm hs0_ne_s1
                      · exact hy hinr1
                · rcases List.mem_map.mp h2 with ⟨e', _, rfl⟩
                  have hw : w = .inr (.inr e') := hinc.symm; subst hw
                  cases fl
                  · exfalso
                    rcases y with (u' | w') | s'
                    · cases hyinc
                    · have : w' = .inr (.inr e') := hyinc; subst this; exact hy hv
                    · fin_cases s'
                      · rcases (Rspec.isInputMode_iff (k := s0s)
                          (e := (.inr (.inr (.inr e'), false) : Rspec.core.E))).mp hyinc with
                          ⟨_, _, h⟩; exact absurd h.symm hs0_ne_s1
                      · exact hy hinr1
                  · refine Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨e', Finset.mem_univ _, ?_⟩))
                    simp [hv]
              · rcases w with a | b | e' <;> cases fl
                · exfalso
                  rcases (Rspec.isInputMode_iff (k := s1s)
                    (e := (.inr (.inl a, false) : Rspec.core.E))).mp hinc with ⟨_, _, h⟩
                  exact absurd h hs0_ne_s1
                · exfalso
                  rcases (Rspec.isInputMode_iff (k := s1s)
                    (e := (.inr (.inl a, true) : Rspec.core.E))).mp hinc with ⟨_, _, h⟩; cases h
                · exfalso
                  rcases (Rspec.isInputMode_iff (k := s1s)
                    (e := (.inr (.inr (.inl b), false) : Rspec.core.E))).mp hinc with ⟨_, _, h⟩
                  exact absurd h hs0_ne_s1
                · have hb_not : inlId (.inr (.inl b)) ∉ treeFinset acc := fun hmem => by
                    rcases y with (u' | w') | s'
                    · cases hyinc
                    · have : w' = .inr (.inl b) := hyinc; subst this; exact hy hmem
                    · fin_cases s'
                      · rcases (Rspec.isInputMode_iff (k := s0s)
                          (e := (.inr (.inr (.inl b), true) : Rspec.core.E))).mp hyinc with
                          ⟨_, _, h⟩; exact absurd h.symm hs0_ne_s1
                      · exact hy hv
                  refine Finset.mem_union_right _ (Finset.mem_union_left _
                    (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, ?_⟩))
                  simp [hb_not]
                · have he_not : inlId (.inr (.inr e')) ∉ treeFinset acc := fun hmem => by
                    rcases y with (u' | w') | s'
                    · cases hyinc
                    · have : w' = .inr (.inr e') := hyinc; subst this; exact hy hmem
                    · fin_cases s'
                      · rcases (Rspec.isInputMode_iff (k := s0s)
                          (e := (.inr (.inr (.inr e'), false) : Rspec.core.E))).mp hyinc with
                          ⟨_, _, h⟩; exact absurd h.symm hs0_ne_s1
                      · exact hy hv
                  refine Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨e', Finset.mem_univ _, ?_⟩))
                  simp [he_not]
                · exfalso
                  rcases (Rspec.isInputMode_iff (k := s1s)
                    (e := (.inr (.inr (.inr e'), true) : Rspec.core.E))).mp hinc with ⟨_, _, h⟩
                  cases h
        rcases hu_case with ⟨b₀, rfl⟩ | ⟨e₀, rfl⟩
        · refine ⟨eId (.inr (.inl b₀)) false, Fintype.card_fin c, fun e he => ?_⟩
          have heq : e = toED (fromED e) := rfl
          rw [Finset.mem_union] at he
          rcases he with heu | heacc
          · rw [Dspec.mem_subBoundary_iff] at heu
            rcases heu.1 with ⟨v, hv, hinc⟩
            rw [Finset.mem_singleton] at hv; subst hv
            cases hfe : fromED e with
            | inl e₀ =>
              have he' : e = eCore e₀ := by rw [heq, hfe]; rfl
              subst he'; cases hinc
            | inr p' =>
              rcases p' with ⟨w, fl⟩
              have he' : e = eId w fl := by rw [heq, hfe]; rfl
              subst he'
              have hw : w = .inr (.inl b₀) := hinc.symm; subst hw
              cases fl
              · exact Finset.mem_insert_self _ _
              · refine Finset.mem_insert_of_mem (Finset.mem_union_right _
                  (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b₀, Finset.mem_univ _, ?_⟩)))
                simp [hu_not]
          · exact Finset.mem_insert_of_mem (hacc_sub heacc)
        · refine ⟨eId (.inr (.inr e₀)) true, Fintype.card_fin c, fun e he => ?_⟩
          have heq : e = toED (fromED e) := rfl
          rw [Finset.mem_union] at he
          rcases he with heu | heacc
          · rw [Dspec.mem_subBoundary_iff] at heu
            rcases heu.1 with ⟨v, hv, hinc⟩
            rw [Finset.mem_singleton] at hv; subst hv
            cases hfe : fromED e with
            | inl e₁ =>
              have he' : e = eCore e₁ := by rw [heq, hfe]; rfl
              subst he'; cases hinc
            | inr p' =>
              rcases p' with ⟨w, fl⟩
              have he' : e = eId w fl := by rw [heq, hfe]; rfl
              subst he'
              have hw : w = .inr (.inr e₀) := hinc.symm; subst hw
              cases fl
              · refine Finset.mem_insert_of_mem (Finset.mem_union_right _
                  (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e₀, Finset.mem_univ _, ?_⟩)))
                simp [hu_not]
              · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hacc_sub heacc)
      rcases hcard_new_step with ⟨eN, heN_card, hsub_t⟩
      rw [Dspec.nodeCost_eq_prod, treeFinset_leaf]
      have hprod_core1 : ∏ e ∈ coreIn1, Fintype.card (Dspec.idx e) = q ^ k * m ^ k := by
        dsimp only [coreIn1]
        rw [Finset.prod_image (g := eCore) (fun _ _ _ _ h => Sum.inl.inj h)]
        exact hprod_in1_core
      have hprod_B : ∏ e ∈ specB, Fintype.card (Dspec.idx e) ≤ c ^ tb := by
        calc ∏ e ∈ specB, Fintype.card (Dspec.idx e)
            = ∏ e ∈ specB, c := Finset.prod_congr rfl fun e he => by
                rcases Finset.mem_image.mp he with ⟨b, _, rfl⟩
                split_ifs <;> exact Fintype.card_fin c
          _ = c ^ specB.card := Finset.prod_const c
          _ ≤ c ^ tb := Nat.pow_le_pow_right hc ((Finset.card_image_le).trans (by simp))
      have hprod_C : ∏ e ∈ specC, Fintype.card (Dspec.idx e) ≤ c ^ tc := by
        calc ∏ e ∈ specC, Fintype.card (Dspec.idx e)
            = ∏ e ∈ specC, c := Finset.prod_congr rfl fun e he => by
                rcases Finset.mem_image.mp he with ⟨e', _, rfl⟩
                split_ifs <;> exact Fintype.card_fin c
          _ = c ^ specC.card := Finset.prod_const c
          _ ≤ c ^ tc := Nat.pow_le_pow_right hc ((Finset.card_image_le).trans (by simp))
      have hdisj1 : Disjoint coreIn1 (specB ∪ specC) := by
        rw [Finset.disjoint_left]; intro e he1 he2
        rcases Finset.mem_image.mp he1 with ⟨e₀, _, rfl⟩
        rw [Finset.mem_union] at he2
        rcases he2 with hB | hC
        · rcases Finset.mem_image.mp hB with ⟨b, _, h⟩; split_ifs at h
        · rcases Finset.mem_image.mp hC with ⟨e', _, h⟩; split_ifs at h
      have hdisj2 : Disjoint specB specC := by
        rw [Finset.disjoint_left]; intro e he1 he2
        rcases Finset.mem_image.mp he1 with ⟨b, _, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨e', _, h⟩
        split_ifs at h <;> cases h
      have hprod_ins : ∏ e ∈ insert eN (coreIn1 ∪ (specB ∪ specC)), Fintype.card (Dspec.idx e) ≤
          c * (q ^ k * m ^ k * c ^ (tb + tc)) := by
        have h1 : ∏ e ∈ insert eN (coreIn1 ∪ (specB ∪ specC)), Fintype.card (Dspec.idx e) ≤
            Fintype.card (Dspec.idx eN) *
              ∏ e ∈ coreIn1 ∪ (specB ∪ specC), Fintype.card (Dspec.idx e) := by
          by_cases hm' : eN ∈ coreIn1 ∪ (specB ∪ specC)
          · rw [Finset.insert_eq_of_mem hm']
            exact Nat.le_mul_of_pos_left _ (by rw [heN_card]; exact hc)
          · rw [Finset.prod_insert hm']
        rw [heN_card, Finset.prod_union hdisj1, Finset.prod_union hdisj2, hprod_core1] at h1
        calc ∏ e ∈ insert eN (coreIn1 ∪ (specB ∪ specC)), Fintype.card (Dspec.idx e)
            ≤ c * (q ^ k * m ^ k * ((∏ e ∈ specB, Fintype.card (Dspec.idx e)) *
                (∏ e ∈ specC, Fintype.card (Dspec.idx e)))) := h1
          _ ≤ c * (q ^ k * m ^ k * (c ^ tb * c ^ tc)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hprod_B hprod_C))
          _ = c * (q ^ k * m ^ k * c ^ (tb + tc)) := by rw [pow_add]
      exact (hprod_mono hsub_t).trans hprod_ins
    have hfold := execTreeCost_foldLeaves_le Dspec vs1 (.leaf (inrSock 1))
      (c * (q ^ k * m ^ k * c ^ (tb + tc))) hstep hvs1_nd (fun v hv hm => by
        rw [treeFinset_leaf, Finset.mem_singleton] at hm
        rcases List.mem_append.mp hv with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨b, _, rfl⟩; cases hm
        · rcases List.mem_map.mp h2 with ⟨e', _, rfl⟩; cases hm)
    simpa [t1] using hfold
  -- Step 6: `execTreeArithOpCount t0 = 0` and `execTreeArithOpCount t1 = 0`.
  have ht0_arith : Dspec.execTreeArithOpCount t0 = 0 := by
    rw [execTreeArithOpCount_foldLeaves_id Dspec vs0 (.leaf (inrSock 0)) (fun v hv => by
      rcases List.mem_map.mp hv with ⟨a, _, rfl⟩; exact hid_vert (.inl a)),
      HyperTensorNetwork.execTreeArithOpCount_leaf]
  have ht1_arith : Dspec.execTreeArithOpCount t1 = 0 := by
    rw [execTreeArithOpCount_foldLeaves_id Dspec vs1 (.leaf (inrSock 1)) (fun v hv => by
      rcases List.mem_append.mp hv with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨b, _, rfl⟩; exact hid_vert (.inr (.inl b))
      · rcases List.mem_map.mp h2 with ⟨e', _, rfl⟩; exact hid_vert (.inr (.inr e'))),
      HyperTensorNetwork.execTreeArithOpCount_leaf]
  -- Step 7: Induction over `q : BinTree Dk.V` for both `execTreeCost` and `execTreeArithOpCount`!
  have hnode_bound : ∀ {l r : BinTree Dk.V}, (treeLeaves l).Nodup → (treeLeaves r).Nodup →
      Dspec.nodeCost (binTreeSubst subVert l) (binTreeSubst subVert r) ≤
        c ^ (ta + tb + tc) * Dk.nodeCost l r := by
    intro l r hndl hndr
    rw [Dspec.nodeCost_eq_prod, Dk.nodeCost_eq_prod]
    have hsub : Dspec.subBoundary (treeFinset (binTreeSubst subVert l)) ∪
        Dspec.subBoundary (treeFinset (binTreeSubst subVert r)) ⊆
        ((Dk.subBoundary (treeFinset l) ∪ Dk.subBoundary (treeFinset r)).image eCore) ∪
          activeSpec := by
      intro e he
      rw [Finset.mem_union] at he
      rcases he with heL | heR
      · have h1 := hsubBd_subst l hndl heL
        rw [Finset.mem_union] at h1 ⊢
        rcases h1 with hC | hA
        · left; rcases Finset.mem_image.mp hC with ⟨e₀, he₀, rfl⟩
          exact Finset.mem_image.mpr ⟨e₀, Finset.mem_union_left _ he₀, rfl⟩
        · exact Or.inr hA
      · have h1 := hsubBd_subst r hndr heR
        rw [Finset.mem_union] at h1 ⊢
        rcases h1 with hC | hA
        · left; rcases Finset.mem_image.mp hC with ⟨e₀, he₀, rfl⟩
          exact Finset.mem_image.mpr ⟨e₀, Finset.mem_union_right _ he₀, rfl⟩
        · exact Or.inr hA
    have hdisj : Disjoint
        ((Dk.subBoundary (treeFinset l) ∪ Dk.subBoundary (treeFinset r)).image eCore)
        activeSpec := by
      rw [Finset.disjoint_left]; intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨e₀, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨w, _, h⟩
      rcases w with a | b | e' <;> cases h
    calc ∏ e ∈ Dspec.subBoundary (treeFinset (binTreeSubst subVert l)) ∪
          Dspec.subBoundary (treeFinset (binTreeSubst subVert r)), Fintype.card (Dspec.idx e)
        ≤ ∏ e ∈ ((Dk.subBoundary (treeFinset l) ∪ Dk.subBoundary (treeFinset r)).image eCore) ∪
            activeSpec, Fintype.card (Dspec.idx e) := hprod_mono hsub
      _ = (∏ e ∈ (Dk.subBoundary (treeFinset l) ∪ Dk.subBoundary (treeFinset r)).image eCore,
            Fintype.card (Dspec.idx e)) * (∏ e ∈ activeSpec, Fintype.card (Dspec.idx e)) :=
            Finset.prod_union hdisj
      _ = (∏ e₀ ∈ Dk.subBoundary (treeFinset l) ∪ Dk.subBoundary (treeFinset r),
            Fintype.card (Dk.idx e₀)) * c ^ (ta + tb + tc) := by
            rw [Finset.prod_image (g := eCore) (fun _ _ _ _ h => Sum.inl.inj h), hcard_active]; rfl
      _ = c ^ (ta + tb + tc) * ∏ e₀ ∈ Dk.subBoundary (treeFinset l) ∪ Dk.subBoundary (treeFinset r),
            Fintype.card (Dk.idx e₀) := mul_comm _ _
  have hind : ∀ u : BinTree Dk.V, (treeLeaves u).Nodup →
      Dspec.execTreeCost (binTreeSubst subVert u) ≤
        max (c * (p ^ k * q ^ k * c ^ (ta + tb)))
          (max (c * (q ^ k * m ^ k * c ^ (tb + tc)))
            (c ^ (ta + tb + tc) * Dk.execTreeCost u)) ∧
      Dspec.execTreeArithOpCount (binTreeSubst subVert u) ≤
        c ^ (ta + tb + tc) * Dk.execTreeOpCount u := by
    intro u
    induction u with
    | leaf v =>
      intro _
      rw [binTreeSubst_leaf, Dk.execTreeCost_leaf, Dk.execTreeOpCount_leaf, Nat.mul_zero]
      cases v with
      | inl u₀ =>
        simp [subVert]
      | inr s =>
        rcases s with ⟨sv, hlt⟩
        cases sv with
        | zero =>
          exact ⟨ht0_cost.trans (le_max_left _ _),
            by rw [show subVert (Sum.inr ⟨0, hlt⟩) = t0 from rfl, ht0_arith]⟩
        | succ sv' =>
          cases sv' with
          | zero => exact ⟨ht1_cost.trans ((le_max_left _ _).trans (le_max_right _ _)),
              by rw [show subVert (Sum.inr ⟨1, hlt⟩) = t1 from rfl, ht1_arith]⟩
          | succ sv'' => exact absurd (show sv'' + 2 < 2 from hlt) (by omega)
    | node l r ihl ihr =>
      intro hnd
      rw [treeLeaves_node, List.nodup_append] at hnd
      obtain ⟨hL_cost, hL_arith⟩ := ihl hnd.1
      obtain ⟨hR_cost, hR_arith⟩ := ihr hnd.2.1
      have hn_le := hnode_bound hnd.1 hnd.2.1
      rw [binTreeSubst_node]
      constructor
      · rw [Dspec.execTreeCost_node, Dk.execTreeCost_node]
        set B0 := c * (p ^ k * q ^ k * c ^ (ta + tb))
        set B1 := c * (q ^ k * m ^ k * c ^ (tb + tc))
        have hnode_all : Dspec.nodeCost (binTreeSubst subVert l) (binTreeSubst subVert r) ≤
            max B0 (max B1 (c ^ (ta + tb + tc) *
              max (Dk.nodeCost l r) (max (Dk.execTreeCost l) (Dk.execTreeCost r)))) :=
          (hn_le.trans (Nat.mul_le_mul_left _ (le_max_left _ _))).trans
            ((le_max_right _ _).trans (le_max_right _ _))
        have hL_all : Dspec.execTreeCost (binTreeSubst subVert l) ≤
            max B0 (max B1 (c ^ (ta + tb + tc) *
              max (Dk.nodeCost l r) (max (Dk.execTreeCost l) (Dk.execTreeCost r)))) :=
          hL_cost.trans (max_le (le_max_left _ _)
            (max_le ((le_max_left _ _).trans (le_max_right _ _))
              ((Nat.mul_le_mul_left _ ((le_max_left _ _).trans (le_max_right _ _))).trans
                ((le_max_right _ _).trans (le_max_right _ _)))))
        have hR_all : Dspec.execTreeCost (binTreeSubst subVert r) ≤
            max B0 (max B1 (c ^ (ta + tb + tc) *
              max (Dk.nodeCost l r) (max (Dk.execTreeCost l) (Dk.execTreeCost r)))) :=
          hR_cost.trans (max_le (le_max_left _ _)
            (max_le ((le_max_left _ _).trans (le_max_right _ _))
              ((Nat.mul_le_mul_left _ ((le_max_right _ _).trans (le_max_right _ _))).trans
                ((le_max_right _ _).trans (le_max_right _ _)))))
        exact max_le hnode_all (max_le hL_all hR_all)
      · rw [Dk.execTreeOpCount_node, Nat.mul_add, Nat.mul_add]
        exact (HyperTensorNetwork.execTreeArithOpCount_node_le Dspec _ _).trans
          (Nat.add_le_add (Nat.add_le_add hn_le hL_arith) hR_arith)
  obtain ⟨hcost_f, harith_f⟩ := hind tk htk.1
  exact ⟨hll_spec, tspec, htspec_exec, hcost_f, harith_f⟩


end Papers.toc_v018a016
