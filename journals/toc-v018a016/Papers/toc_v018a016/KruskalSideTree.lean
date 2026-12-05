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

public import Papers.toc_v018a016.KruskalCore

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Side Execution Subtrees and Looplessness for the Kruskal Lifting (§5.7)

This module proves looplessness and identity-vertex properties of `kruskalLiftRealization`, and
constructs the left and right side subtrees `kruskalLeftTree` and `kruskalRightTree` that fold
each input socket's `k + tb` inner identity vertices at zero arithmetic cost and then merge the
`h = ⌈ℓ/2⌉` slots on each side.
-/

public section

namespace Papers.toc_v018a016

open scoped BigOperators HyperTensorNetwork SocketedMap
open Cslib.Circuits.Frontier.Carving

/-! ### Binary-tree substitution for matrix-multiplication sockets -/

/-- Substitute subtrees `tL` and `tR` for the two input sockets `Sum.inr 0` and `Sum.inr 1` of a
`matMulSpecMap` execution tree `t`, lifting core vertices via `fCore`. -/
@[expose] def substMatMulSockets {V₀ V : Type*} (fCore : V₀ → V) (tL tR : BinTree V) :
    BinTree (V₀ ⊕ Fin 2) → BinTree V
  | .leaf (.inl u) => .leaf (fCore u)
  | .leaf (.inr ⟨0, _⟩) => tL
  | .leaf (.inr ⟨_ + 1, _⟩) => tR
  | .node l r => .node (substMatMulSockets fCore tL tR l) (substMatMulSockets fCore tL tR r)

/-- Leaf membership characterization for `substMatMulSockets`. -/
theorem mem_treeLeaves_substMatMulSockets {V₀ V : Type*} (fCore : V₀ → V)
    (tL tR : BinTree V) (t : BinTree (V₀ ⊕ Fin 2)) (v : V) :
    v ∈ treeLeaves (substMatMulSockets fCore tL tR t) ↔
      (∃ u : V₀, Sum.inl u ∈ treeLeaves t ∧ v = fCore u) ∨
      (Sum.inr (0 : Fin 2) ∈ treeLeaves t ∧ v ∈ treeLeaves tL) ∨
      (Sum.inr (1 : Fin 2) ∈ treeLeaves t ∧ v ∈ treeLeaves tR) := by
  induction t with
  | leaf w =>
    cases w with
    | inl u => simp [substMatMulSockets]
    | inr s =>
      fin_cases s
      · simp [substMatMulSockets]
      · simp [substMatMulSockets]
  | node l r ihl ihr =>
    simp only [substMatMulSockets, treeLeaves_node, List.mem_append, ihl, ihr]
    constructor
    · rintro ((⟨u, hu, rfl⟩ | ⟨h0, hv⟩ | ⟨h1, hv⟩) | (⟨u, hu, rfl⟩ | ⟨h0, hv⟩ | ⟨h1, hv⟩))
      · exact Or.inl ⟨u, Or.inl hu, rfl⟩
      · exact Or.inr (Or.inl ⟨Or.inl h0, hv⟩)
      · exact Or.inr (Or.inr ⟨Or.inl h1, hv⟩)
      · exact Or.inl ⟨u, Or.inr hu, rfl⟩
      · exact Or.inr (Or.inl ⟨Or.inr h0, hv⟩)
      · exact Or.inr (Or.inr ⟨Or.inr h1, hv⟩)
    · rintro (⟨u, hu | hu, rfl⟩ | ⟨h0 | h0, hv⟩ | ⟨h1 | h1, hv⟩)
      · exact Or.inl (Or.inl ⟨u, hu, rfl⟩)
      · exact Or.inr (Or.inl ⟨u, hu, rfl⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨h0, hv⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h0, hv⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨h1, hv⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, hv⟩))

/-- Nodup preservation for `substMatMulSockets`. -/
theorem nodup_substMatMulSockets {V₀ V : Type*} {fCore : V₀ → V}
    (hf : Function.Injective fCore) {tL tR : BinTree V}
    (hL : (treeLeaves tL).Nodup) (hR : (treeLeaves tR).Nodup)
    (hCL : ∀ u, fCore u ∉ treeLeaves tL) (hCR : ∀ u, fCore u ∉ treeLeaves tR)
    (hLR : ∀ v, v ∈ treeLeaves tL → v ∉ treeLeaves tR)
    {t : BinTree (V₀ ⊕ Fin 2)} (ht : (treeLeaves t).Nodup) :
    (treeLeaves (substMatMulSockets fCore tL tR t)).Nodup := by
  induction t with
  | leaf w =>
    cases w with
    | inl _ => simp [substMatMulSockets]
    | inr s => fin_cases s <;> simpa [substMatMulSockets]
  | node l r ihl ihr =>
    rw [treeLeaves_node, List.nodup_append] at ht
    rcases ht with ⟨htl, htr, hdisj⟩
    rw [substMatMulSockets, treeLeaves_node, List.nodup_append]
    refine ⟨ihl htl, ihr htr, fun a ha b hb heq => ?_⟩
    subst heq
    rw [mem_treeLeaves_substMatMulSockets] at ha hb
    rcases ha with ⟨u₁, hu₁, rfl⟩ | ⟨h0l, haL⟩ | ⟨h1l, haR⟩
    · rcases hb with ⟨u₂, hu₂, hEq⟩ | ⟨_, hmemL⟩ | ⟨_, hmemR⟩
      · exact hdisj (Sum.inl u₁) hu₁ (Sum.inl u₂) hu₂ (congrArg Sum.inl (hf hEq))
      · exact hCL u₁ hmemL
      · exact hCR u₁ hmemR
    · rcases hb with ⟨u₂, _, hEq⟩ | ⟨h0r, _⟩ | ⟨_, hmemR⟩
      · exact hCL u₂ (hEq ▸ haL)
      · exact hdisj (Sum.inr 0) h0l (Sum.inr 0) h0r rfl
      · exact hLR a haL hmemR
    · rcases hb with ⟨u₂, _, hEq⟩ | ⟨_, hmemL⟩ | ⟨h1r, _⟩
      · exact hCR u₂ (hEq ▸ haR)
      · exact hLR a hmemL haR
      · exact hdisj (Sum.inr 1) h1l (Sum.inr 1) h1r rfl

/-! ### Incidence, boundary, looplessness, and identity vertices in `kruskalLiftRealization` -/

/-- Incidence of input socket `s : Fin ℓ` in `(kruskalLiftRealization ...).attach 0`. -/
theorem kruskalLift_inc_sock {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hℓ : 0 < ℓ) (hc : 0 < c) (hb : 0 < b) (hq : 0 < q) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (s : Fin ℓ) (e : (kruskalLiftRealization hℓ hc hb hq hk hRow Rmm).attach 0 |>.E) :
    let h := (ℓ + 1) / 2
    let eK := matMulSpecKruskalEquiv (F := F) (tb := tb) hc hb hk hRow
    let Rk := kruskalLiftRealization hℓ hc hb hq hk hRow Rmm
    let Dk := Rk.attach 0
    Dk.inc (Sum.inr s) e ↔
      (∃ m : KruskalInnerMode k tb, e = Sum.inr (s, m)) ∨
      (∃ i : Fin q,
        e = Sum.inl (Rmm.boundaryEquiv.symm
          (eK.symm (if hs : s.1 < h then .inl (.inl (⟨s.1, hs⟩, i))
            else .inr (.inl (.inl (⟨s.1 - h, by omega⟩, i)))))).1) := by
  classical
  let h : ℕ := (ℓ + 1) / 2
  let eK := matMulSpecKruskalEquiv (F := F) (tb := tb) hc hb hk hRow
  let Rk := kruskalLiftRealization hℓ hc hb hq hk hRow Rmm
  let Dk := Rk.attach 0
  let s' : Fin (kruskalLiftMap F ℓ c b q k tb hℓ hc hb hq).arity := s
  refine (Rk.isInputMode_iff (k := s') (e := (e : Rk.core.E))).trans ?_
  cases e with
  | inr p =>
    rcases p with ⟨s₁, m⟩
    constructor
    · rintro ⟨_, m', hm'⟩
      have hEq := Sigma.mk.inj_iff.mp (Sum.inl.inj hm')
      have hsEq : s₁ = s := hEq.1
      subst hsEq; exact Or.inl ⟨m, rfl⟩
    · rintro (⟨m', hEq⟩ | ⟨_, hEq⟩)
      · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩
        exact ⟨True.intro, .inr m, rfl⟩
      · cases hEq
  | inl e₀ =>
    constructor
    · rintro ⟨hbdC, m', hm'⟩
      have hinv := congrArg Subtype.val ((Rk.boundaryEquiv.eq_symm_apply).mpr hm')
      cases m' with
      | inr m => cases hinv
      | inl i =>
        right; refine ⟨i, ?_⟩
        by_cases hs : s.1 < h
        · rw [dite_eq_left hs]
          have hsymm : (Rk.boundaryEquiv.symm (.inl ⟨s', .inl i⟩)).1 =
              Sum.inl (Rmm.boundaryEquiv.symm (eK.symm (.inl (.inl (⟨s.1, hs⟩, i))))).1 :=
            congrArg Subtype.val (dite_eq_left hs)
          exact hinv.trans hsymm
        · rw [dite_eq_right hs]
          have hsymm : (Rk.boundaryEquiv.symm (.inl ⟨s', .inl i⟩)).1 =
              Sum.inl (Rmm.boundaryEquiv.symm
                (eK.symm (.inr (.inl (.inl (⟨s.1 - h, by omega⟩, i)))))).1 :=
            congrArg Subtype.val (dite_eq_right hs)
          exact hinv.trans hsymm
    · rintro (⟨_, hEq⟩ | ⟨i, hEq⟩)
      · cases hEq
      · rcases Sum.inl.inj hEq with rfl
        by_cases hs : s.1 < h
        · rw [dite_eq_left hs]
          let b₀ := Rmm.boundaryEquiv.symm (eK.symm (.inl (.inl (⟨s.1, hs⟩, i))))
          have hbdC : Rk.core.boundary (.inl b₀.1) := ⟨b₀.2, by simp [b₀, eK]⟩
          refine ⟨hbdC, .inl i, (Rk.boundaryEquiv.eq_symm_apply).mp ?_⟩
          apply Subtype.ext
          have hsymm : (Rk.boundaryEquiv.symm (.inl ⟨s', .inl i⟩)).1 = Sum.inl b₀.1 :=
            congrArg Subtype.val (dite_eq_left hs)
          exact hsymm.symm
        · rw [dite_eq_right hs]
          let b₀ := Rmm.boundaryEquiv.symm
            (eK.symm (.inr (.inl (.inl (⟨s.1 - h, by omega⟩, i)))))
          have hbdC : Rk.core.boundary (.inl b₀.1) :=
            ⟨b₀.2, by simp [b₀, eK]; dsimp only [h]; omega⟩
          refine ⟨hbdC, .inl i, (Rk.boundaryEquiv.eq_symm_apply).mp ?_⟩
          apply Subtype.ext
          have hsymm : (Rk.boundaryEquiv.symm (.inl ⟨s', .inl i⟩)).1 = Sum.inl b₀.1 :=
            congrArg Subtype.val (dite_eq_right hs)
          exact hsymm.symm

/-- Boundary characterization for `(kruskalLiftRealization ...).attach 0`. -/
theorem kruskalLift_bd {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hℓ : 0 < ℓ) (hc : 0 < c) (hb : 0 < b) (hq : 0 < q) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (e : (kruskalLiftRealization hℓ hc hb hq hk hRow Rmm).attach 0 |>.E) :
    let Rk := kruskalLiftRealization hℓ hc hb hq hk hRow Rmm
    (Rk.attach 0).boundary e ↔
      ∃ e₀ : Rmm.core.E, e = Sum.inl e₀ ∧ (Rmm.attach 0).boundary e₀ := by
  classical
  let eK := matMulSpecKruskalEquiv (F := F) (tb := tb) hc hb hk hRow
  let Rk := kruskalLiftRealization hℓ hc hb hq hk hRow Rmm
  refine (Rk.isOutputMode_iff (e := (e : Rk.core.E))).trans ?_
  cases e with
  | inr _ =>
    exact ⟨(fun ⟨_, _, h⟩ => by cases h), (fun ⟨_, h, _⟩ => by cases h)⟩
  | inl e₀ =>
    constructor
    · rintro ⟨⟨hbd, _⟩, p, hp⟩
      refine ⟨e₀, rfl, ?_⟩
      refine (Rmm.isOutputMode_iff (e := e₀)).mpr ?_
      have hinv := congrArg Subtype.val ((Rk.boundaryEquiv.eq_symm_apply).mpr hp)
      have he0 : e₀ = (Rmm.boundaryEquiv.symm (eK.symm (.inr (.inr p)))).1 := Sum.inl.inj hinv
      have h1 : Rmm.boundaryEquiv ⟨e₀, hbd⟩ = eK.symm (.inr (.inr p)) := by
        have hsub : (⟨e₀, hbd⟩ : Rmm.core.BoundaryMode) =
            Rmm.boundaryEquiv.symm (eK.symm (.inr (.inr p))) := Subtype.ext he0
        rw [hsub, Equiv.apply_symm_apply]
      exact isOutputMode_of_matMulSpecKruskal hc hb hk hRow Rmm ⟨e₀, hbd⟩ p h1
    · rintro ⟨e₁, hEq, hbdD⟩
      rcases Sum.inl.inj hEq with rfl
      rcases (Rmm.isOutputMode_iff (e := e₀)).mp hbdD with ⟨hbd, mo, hmo⟩
      have hOut : ∃ p, eK (Rmm.boundaryEquiv ⟨e₀, hbd⟩) = .inr (.inr p) := by
        rw [hmo]
        cases mo with
        | inl q' => rcases q' with ⟨idx, t⟩; fin_cases idx <;> exact ⟨_, rfl⟩
        | inr q' => cases q' <;> exact ⟨_, rfl⟩
      rcases hOut with ⟨p, hp⟩
      have hbdC : Rk.core.boundary (.inl e₀) := ⟨hbd, by
        change match eK (Rmm.boundaryEquiv ⟨e₀, hbd⟩) with | _ => _; rw [hp]; trivial⟩
      refine ⟨hbdC, p, (Rk.boundaryEquiv.eq_symm_apply).mp ?_⟩
      apply Subtype.ext
      change Sum.inl e₀ = Sum.inl (Rmm.boundaryEquiv.symm (eK.symm (.inr (.inr p)))).1
      rw [← hp, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- `(kruskalLiftRealization ...).attach 0` is loopless whenever `(Rmm.attach 0).IsLoopless`. -/
theorem kruskalLift_isLoopless {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hℓ : 0 < ℓ) (hc : 0 < c) (hb : 0 < b) (hq : 0 < q) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (hll_mm : (Rmm.attach 0).IsLoopless) :
    ((kruskalLiftRealization hℓ hc hb hq hk hRow Rmm).attach 0).IsLoopless := by
  classical
  let h : ℕ := (ℓ + 1) / 2
  let eK := matMulSpecKruskalEquiv (F := F) (tb := tb) hc hb hk hRow
  let Dspec := Rmm.attach 0
  let Rk := kruskalLiftRealization hℓ hc hb hq hk hRow Rmm
  let Dk := Rk.attach 0
  let vCore : Rmm.core.V → Dk.V := fun u => Sum.inl (.inl (.inl u))
  let vId : Fin ℓ → KruskalInnerMode k tb → Dk.V := fun s m => Sum.inl (.inl (.inr (s, m)))
  let vSock : Fin ℓ → Dk.V := fun s => Sum.inr s
  let toED : Rmm.core.E ⊕ (Fin ℓ × KruskalInnerMode k tb) → Dk.E := id
  let fromED : Dk.E → Rmm.core.E ⊕ (Fin ℓ × KruskalInnerMode k tb) := id
  intro e ⟨hnb, hcard1⟩
  have htwo : ∃ v₁ v₂ : Dk.V, v₁ ≠ v₂ ∧ Dk.inc v₁ e ∧ Dk.inc v₂ e := by
    have heq : e = toED (fromED e) := rfl
    cases hfe : fromED e with
    | inr p =>
      rcases p with ⟨s, m⟩
      have he' : e = Sum.inr (s, m) := by rw [heq, hfe]; rfl
      subst he'
      exact ⟨vId s m, vSock s, Sum.inl_ne_inr, rfl,
        (kruskalLift_inc_sock hℓ hc hb hq hk hRow Rmm s _).mpr (Or.inl ⟨m, rfl⟩)⟩
    | inl e₀ =>
      have he' : e = Sum.inl e₀ := by rw [heq, hfe]; rfl
      subst he'
      by_cases hbd0 : Rmm.core.boundary e₀
      · generalize hval : eK (Rmm.boundaryEquiv ⟨e₀, hbd0⟩) = r
        obtain ⟨u, hu⟩ := Rmm.core.nondeg e₀
        rcases r with (⟨s, i⟩ | m) | ((⟨s, i⟩ | m) | p)
        · refine ⟨vCore u, vSock ⟨s.1, by omega⟩, Sum.inl_ne_inr, hu, ?_⟩
          refine (kruskalLift_inc_sock hℓ hc hb hq hk hRow Rmm
            ⟨s.1, by omega⟩ (Sum.inl e₀)).mpr (Or.inr ⟨i, ?_⟩)
          rw [dite_eq_left s.2]
          congr 1
          have : eK.symm (.inl (.inl (s, i))) = Rmm.boundaryEquiv ⟨e₀, hbd0⟩ := by
            rw [← hval, Equiv.symm_apply_apply]
          rw [this, Equiv.symm_apply_apply]
        · refine ⟨vCore u, vId ⟨0, hℓ⟩ m, (fun h => by cases Sum.inl.inj (Sum.inl.inj h)), hu, ?_⟩
          change e₀ = (kruskalSharedInnerMode hc hb hk hRow Rmm ⟨0, hℓ⟩ m).1
          rw [kruskalSharedInnerMode_of_lt hc hb hk hRow Rmm (by omega : (0 : ℕ) < (ℓ + 1) / 2)]
          exact congrArg Subtype.val (Rmm.boundaryEquiv.injective
            (show Rmm.boundaryEquiv ⟨e₀, hbd0⟩ = _ by
              rw [boundaryEquiv_kruskalInnerMode0 hc hb hk hRow, ← hval,
                Equiv.symm_apply_apply]))
        · by_cases hs : h + s.1 < ℓ
          · refine ⟨vCore u, vSock ⟨h + s.1, hs⟩, Sum.inl_ne_inr, hu, ?_⟩
            refine (kruskalLift_inc_sock hℓ hc hb hq hk hRow Rmm
              ⟨h + s.1, hs⟩ (Sum.inl e₀)).mpr (Or.inr ⟨i, ?_⟩)
            rw [dite_eq_right (by omega : ¬ h + s.1 < h)]
            have hsSub : (⟨h + s.1 - h, by omega⟩ : Fin h) = s := Fin.ext (by dsimp; omega)
            rw [hsSub]
            congr 1
            have : eK.symm (.inr (.inl (.inl (s, i)))) = Rmm.boundaryEquiv ⟨e₀, hbd0⟩ := by
              rw [← hval, Equiv.symm_apply_apply]
            rw [this, Equiv.symm_apply_apply]
          · have hodd : ℓ < 2 * h := by omega
            have hhpos : h - 1 < h := by clear s hs hval; omega
            have hslast : s = ⟨h - 1, hhpos⟩ := Fin.ext (by dsimp only; omega)
            subst hslast
            refine ⟨vCore u, Sum.inl (.inr ⟨hodd⟩),
              (fun h => by cases Sum.inl.inj h), hu, Or.inl ⟨i, ?_⟩⟩
            exact congrArg Subtype.val (Rmm.boundaryEquiv.injective
              (show Rmm.boundaryEquiv ⟨e₀, hbd0⟩ = _ by
                rw [boundaryEquiv_kruskalColLastMode hℓ hc hb hk hRow, ← hval,
                  Equiv.symm_apply_apply]))
        · by_cases hge2 : h < ℓ
          · refine ⟨vCore u, vId ⟨h, hge2⟩ m,
              (fun h => by cases Sum.inl.inj (Sum.inl.inj h)), hu, ?_⟩
            change e₀ = (kruskalSharedInnerMode hc hb hk hRow Rmm ⟨h, hge2⟩ m).1
            rw [kruskalSharedInnerMode_of_ge hc hb hk hRow Rmm (by dsimp only [h]; omega)]
            exact congrArg Subtype.val (Rmm.boundaryEquiv.injective
              (show Rmm.boundaryEquiv ⟨e₀, hbd0⟩ = _ by
                rw [boundaryEquiv_kruskalInnerMode1 hc hb hk hRow, ← hval,
                  Equiv.symm_apply_apply]))
          · have hodd : ℓ < 2 * h := by omega
            refine ⟨vCore u, Sum.inl (.inr ⟨hodd⟩),
              (fun h => by cases Sum.inl.inj h), hu, Or.inr ⟨m, ?_⟩⟩
            exact congrArg Subtype.val (Rmm.boundaryEquiv.injective
              (show Rmm.boundaryEquiv ⟨e₀, hbd0⟩ = _ by
                rw [boundaryEquiv_kruskalInnerMode1 hc hb hk hRow, ← hval,
                  Equiv.symm_apply_apply]))
        · exfalso; apply hnb
          refine (kruskalLift_bd hℓ hc hb hq hk hRow Rmm (Sum.inl e₀)).mpr ⟨e₀, rfl, ?_⟩
          have h1 : Rmm.boundaryEquiv ⟨e₀, hbd0⟩ = eK.symm (.inr (.inr p)) := by
            rw [← hval, Equiv.symm_apply_apply]
          exact isOutputMode_of_matMulSpecKruskal hc hb hk hRow Rmm ⟨e₀, hbd0⟩ p h1
      · have hnbD : ¬ Dspec.boundary e₀ := fun hbdD =>
          hbd0 ((Rmm.isOutputMode_iff (e := e₀)).mp hbdD).1
        have hnot1 : (Finset.univ.filter fun v : Dspec.V => Dspec.inc v e₀).card ≠ 1 :=
          fun hc1 => hll_mm e₀ ⟨hnbD, hc1⟩
        obtain ⟨u, hu⟩ := Rmm.core.nondeg e₀
        have hpos : 0 < (Finset.univ.filter fun v : Dspec.V => Dspec.inc v e₀).card :=
          Finset.card_pos.mpr ⟨Sum.inl u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
        have hge2 : 2 ≤ (Finset.univ.filter fun v : Dspec.V => Dspec.inc v e₀).card := by omega
        obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp
          (by omega : 1 < (Finset.univ.filter fun v : Dspec.V => Dspec.inc v e₀).card)
        have hwCore : ∀ w : Dspec.V, Dspec.inc w e₀ → ∃ u' : Rmm.core.V, w = Sum.inl u' := by
          intro w hw
          cases w with
          | inl u' => exact ⟨u', rfl⟩
          | inr s => exact False.elim (hbd0 ((Rmm.isInputMode_iff (k := s) (e := e₀)).mp hw).1)
        obtain ⟨u₁, rfl⟩ := hwCore w₁ (Finset.mem_filter.mp hw₁).2
        obtain ⟨u₂, rfl⟩ := hwCore w₂ (Finset.mem_filter.mp hw₂).2
        exact ⟨vCore u₁, vCore u₂,
          (fun heq' => hne (congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj heq'))))),
          (Finset.mem_filter.mp hw₁).2, (Finset.mem_filter.mp hw₂).2⟩
  rcases htwo with ⟨v₁, v₂, hne, hv₁, hv₂⟩
  have hsub : ({v₁, v₂} : Finset Dk.V) ⊆ Finset.univ.filter fun v : Dk.V => Dk.inc v e := by
    intro v hv
    rw [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₂⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hle
  have h1 : (Finset.univ.filter fun v : Dk.V => Dk.inc v e).card = 1 := hcard1
  omega

/-- Every inner-mode relay vertex `Sum.inl (.inl (.inr (s, m)))` is an `IsIdentityVertex` in
`(kruskalLiftRealization ...).attach 0`. -/
theorem kruskalLift_vId_isIdentityVertex {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hℓ : 0 < ℓ) (hc : 0 < c) (hb : 0 < b) (hq : 0 < q) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (s : Fin ℓ) (m : KruskalInnerMode k tb) :
    ((kruskalLiftRealization hℓ hc hb hq hk hRow Rmm).attach 0).IsIdentityVertex
      (Sum.inl (.inl (.inr (s, m)))) := by
  classical
  let Rk := kruskalLiftRealization hℓ hc hb hq hk hRow Rmm
  let Dk := Rk.attach 0
  let eSh : Rmm.core.E := (kruskalSharedInnerMode hc hb hk hRow Rmm s m).1
  refine ⟨Sum.inl eSh, Sum.inr (s, m), rfl, rfl,
    kruskalSharedInnerIdxEquiv hc hb hk hRow Rmm s m,
    Sum.inl_ne_inr, fun e => ?_, fun x => ?_⟩
  · cases e with
    | inl e₀ =>
      exact ⟨fun h => Or.inl (congrArg Sum.inl h),
        fun h => Or.elim h (fun h => Sum.inl.inj h) (fun h => by cases h)⟩
    | inr p =>
      exact ⟨fun h => Or.inr (congrArg Sum.inr h.symm),
        fun h => Or.elim h (fun h => by cases h) (fun h => (Sum.inr.inj h).symm)⟩
  · change kruskalIdWeight hc hb hk hRow Rmm s m
      (x ⟨Sum.inl eSh, rfl⟩) (x ⟨Sum.inr (s, m), rfl⟩) = _
    by_cases h1 : kruskalSharedInnerIdxEquiv hc hb hk hRow Rmm s m (x ⟨Sum.inl eSh, rfl⟩) =
        x ⟨Sum.inr (s, m), rfl⟩
    · exact (kruskalIdWeight_of_eq hc hb hk hRow Rmm s m h1).trans (ite_eq_left h1).symm
    · exact (kruskalIdWeight_of_ne hc hb hk hRow Rmm s m h1).trans (ite_eq_right h1).symm

/-! ### Left and right side execution subtrees (`kruskalLeftTree`, `kruskalRightTree`) -/

/-- Enumeration of `KruskalInnerMode k tb`. -/
@[expose] noncomputable def kruskalInnerList (k tb : ℕ) : List (KruskalInnerMode k tb) :=
  (Finset.univ : Finset (KruskalInnerMode k tb)).toList

/-- Per-socket subtree folding all `k + tb` inner identity vertices onto `vSock s`. -/
@[expose] noncomputable def kruskalSockTree {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hℓ : 0 < ℓ) (hc : 0 < c) (hb : 0 < b) (hq : 0 < q) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (s : Fin ℓ) :
    BinTree ((kruskalLiftRealization hℓ hc hb hq hk hRow Rmm).attach 0).V :=
  foldLeaves
    ((kruskalInnerList k tb).map fun m =>
      (Sum.inl (.inl (.inr (s, m))) :
        ((kruskalLiftRealization hℓ hc hb hq hk hRow Rmm).attach 0).V))
    (.leaf (Sum.inr s : ((kruskalLiftRealization hℓ hc hb hq hk hRow Rmm).attach 0).V))

/-- Slot subtree for side `0` (left) or `1` (right) and slot `j : Fin ⌈ℓ/2⌉`, returning the
dummy constant-`1` leaf on the last right slot when `ℓ` is odd. -/
@[expose] noncomputable def kruskalSlotTree {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hℓ : 0 < ℓ) (hc : 0 < c) (hb : 0 < b) (hq : 0 < q) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (side : Fin 2) (j : Fin ((ℓ + 1) / 2)) :
    BinTree ((kruskalLiftRealization hℓ hc hb hq hk hRow Rmm).attach 0).V :=
  let h := (ℓ + 1) / 2
  match side with
  | ⟨0, _⟩ => kruskalSockTree hℓ hc hb hq hk hRow Rmm ⟨j.1, by omega⟩
  | ⟨_ + 1, _⟩ =>
      if hj : h + j.1 < ℓ then kruskalSockTree hℓ hc hb hq hk hRow Rmm ⟨h + j.1, hj⟩
      else .leaf (Sum.inl (.inr ⟨by omega⟩) :
        ((kruskalLiftRealization hℓ hc hb hq hk hRow Rmm).attach 0).V)

/-- Left-nested combination of slots `0, ..., m` on side `side : Fin 2`. -/
@[expose] noncomputable def kruskalSidePrefix {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hℓ : 0 < ℓ) (hc : 0 < c) (hb : 0 < b) (hq : 0 < q) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (side : Fin 2) : (m : ℕ) → m < (ℓ + 1) / 2 →
    BinTree ((kruskalLiftRealization hℓ hc hb hq hk hRow Rmm).attach 0).V
  | 0, hm => kruskalSlotTree hℓ hc hb hq hk hRow Rmm side ⟨0, hm⟩
  | m + 1, hm =>
      .node (kruskalSidePrefix hℓ hc hb hq hk hRow Rmm side m (by omega))
        (kruskalSlotTree hℓ hc hb hq hk hRow Rmm side ⟨m + 1, hm⟩)

/-- Full left side subtree `tL` covering sockets `0, ..., ⌈ℓ/2⌉ - 1`. -/
@[expose] noncomputable def kruskalLeftTree {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hℓ : 0 < ℓ) (hc : 0 < c) (hb : 0 < b) (hq : 0 < q) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk)) :
    BinTree ((kruskalLiftRealization hℓ hc hb hq hk hRow Rmm).attach 0).V :=
  kruskalSidePrefix hℓ hc hb hq hk hRow Rmm (0 : Fin 2) ((ℓ + 1) / 2 - 1) (by omega)

/-- Full right side subtree `tR` covering sockets `⌈ℓ/2⌉, ..., ℓ - 1` (plus dummy leaf if odd). -/
@[expose] noncomputable def kruskalRightTree {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hℓ : 0 < ℓ) (hc : 0 < c) (hb : 0 < b) (hq : 0 < q) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk)) :
    BinTree ((kruskalLiftRealization hℓ hc hb hq hk hRow Rmm).attach 0).V :=
  kruskalSidePrefix hℓ hc hb hq hk hRow Rmm (1 : Fin 2) ((ℓ + 1) / 2 - 1) (by omega)

/-- Cost and arithmetic-operation bounds for `kruskalLeftTree` and `kruskalRightTree`. -/
theorem kruskalSideTrees_bounds {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hℓ : 0 < ℓ) (hc : 0 < c) (hb : 0 < b) (hq : 0 < q) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk)) :
    let h := (ℓ + 1) / 2
    let Dk := (kruskalLiftRealization hℓ hc hb hq hk hRow Rmm).attach 0
    let tL := kruskalLeftTree hℓ hc hb hq hk hRow Rmm
    let tR := kruskalRightTree hℓ hc hb hq hk hRow Rmm
    Dk.execTreeCost tL ≤ max b c * (c ^ (h * q) * (b ^ k * c ^ tb)) ∧
    Dk.execTreeArithOpCount tL ≤ (h - 1) * (c ^ (h * q) * (b ^ k * c ^ tb)) ∧
    Dk.execTreeCost tR ≤ max b c * (c ^ (h * q) * (b ^ k * c ^ tb)) ∧
    Dk.execTreeArithOpCount tR ≤ (h - 1) * (c ^ (h * q) * (b ^ k * c ^ tb)) := by
  classical
  let h : ℕ := (ℓ + 1) / 2
  let eK := matMulSpecKruskalEquiv (F := F) (tb := tb) hc hb hk hRow
  let Rk := kruskalLiftRealization hℓ hc hb hq hk hRow Rmm
  let Dk := Rk.attach 0
  let eLift : Rmm.core.E → Dk.E := Sum.inl
  let ePriv : Fin ℓ → KruskalInnerMode k tb → Dk.E := fun s m => Sum.inr (s, m)
  let vId : Fin ℓ → KruskalInnerMode k tb → Dk.V := fun s m => Sum.inl (.inl (.inr (s, m)))
  let vSock : Fin ℓ → Dk.V := fun s => Sum.inr s
  let toED : Rmm.core.E ⊕ (Fin ℓ × KruskalInnerMode k tb) → Dk.E := id
  let fromED : Dk.E → Rmm.core.E ⊕ (Fin ℓ × KruskalInnerMode k tb) := id
  have hinner_nodup : (kruskalInnerList k tb).Nodup := Finset.nodup_toList _
  have hinner_mem : ∀ m : KruskalInnerMode k tb, m ∈ kruskalInnerList k tb :=
    fun m => Finset.mem_toList.mpr (Finset.mem_univ m)
  have hprod_mono : ∀ {S₁ S₂ : Finset Dk.E}, S₁ ⊆ S₂ →
      ∏ e ∈ S₁, Fintype.card (Dk.idx e) ≤ ∏ e ∈ S₂, Fintype.card (Dk.idx e) := fun hsub =>
    Finset.prod_le_prod_of_subset_of_one_le hsub fun e _ _ =>
      Fintype.card_pos_iff.mpr (Dk.nonemptyIdx e)
  have hprod_union : ∀ A B : Finset Dk.E,
      (∏ e ∈ A ∪ B, Fintype.card (Dk.idx e)) ≤
        (∏ e ∈ A, Fintype.card (Dk.idx e)) * (∏ e ∈ B, Fintype.card (Dk.idx e)) := fun A B => by
    rw [← Finset.prod_union_inter]
    exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun e _ =>
      Fintype.card_pos_iff.mpr (Dk.nonemptyIdx e))
  have hprod_biUnion : ∀ (S : Finset (Fin h)) (f : Fin h → Finset Dk.E),
      (∏ e ∈ S.biUnion f, Fintype.card (Dk.idx e)) ≤
        ∏ j ∈ S, ∏ e ∈ f j, Fintype.card (Dk.idx e) := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.prod_insert ha]
      exact (hprod_union _ _).trans (Nat.mul_le_mul_left _ ih)
  have hcard_eLift_idx : ∀ (e₀ : Rmm.core.E) (hbd : Rmm.core.boundary e₀),
      Fintype.card (Dk.idx (eLift e₀)) =
        Fintype.card ((matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk).allIdx
          (Rmm.boundaryEquiv ⟨e₀, hbd⟩)) := fun e₀ hbd =>
    Fintype.card_congr (Rmm.idxEquiv ⟨e₀, hbd⟩)
  have hcard_inner_prod :
      (∏ m : KruskalInnerMode k tb, Fintype.card (kruskalInnerIdx b c k tb m)) =
        b ^ k * c ^ tb := by
    rw [Fintype.prod_sum_type]
    have h1 : (∏ t : ULift.{0} (Fin k), Fintype.card (kruskalInnerIdx b c k tb (.inl t))) =
        b ^ k := by
      change (∏ _ : ULift.{0} (Fin k), Fintype.card (Fin b)) = b ^ k
      simp [Fintype.card_ulift]
    have h2 : (∏ a : Fin tb, Fintype.card (kruskalInnerIdx b c k tb (.inr a))) = c ^ tb := by
      change (∏ _ : Fin tb, Fintype.card (Fin c)) = c ^ tb
      simp
    rw [h1, h2]
  have hcard_inner_le : ∀ m : KruskalInnerMode k tb,
      Fintype.card (kruskalInnerIdx b c k tb m) ≤ max b c := fun m => by
    cases m with
    | inl _ => change Fintype.card (Fin b) ≤ max b c; rw [Fintype.card_fin]; exact le_max_left b c
    | inr _ => change Fintype.card (Fin c) ≤ max b c; rw [Fintype.card_fin]; exact le_max_right b c
  let slotKey (slot : Fin h ⊕ Fin h) (i : Fin q) :
      (Fin h × Fin q ⊕ KruskalInnerMode k tb) ⊕
      ((Fin h × Fin q ⊕ KruskalInnerMode k tb) ⊕ (Fin h ⊕ Fin h) × Fin q) :=
    match slot with
    | .inl s => Sum.inl (Sum.inl (s, i))
    | .inr s => Sum.inr (Sum.inl (Sum.inl (s, i)))
  let rowModes (slot : Fin h ⊕ Fin h) : Finset Dk.E :=
    Finset.univ.image fun i : Fin q =>
      eLift (Rmm.boundaryEquiv.symm (eK.symm (slotKey slot i))).1
  let innerModes (side : Fin 2) : Finset Dk.E :=
    Finset.univ.image fun m : KruskalInnerMode k tb =>
      eLift (match side with
        | ⟨0, _⟩ => (kruskalInnerMode0 hc hb hk hRow Rmm m).1
        | ⟨_ + 1, _⟩ => (kruskalInnerMode1 hc hb hk hRow Rmm m).1)
  have hcard_rowModes : ∀ slot : Fin h ⊕ Fin h,
      (∏ e ∈ rowModes slot, Fintype.card (Dk.idx e)) ≤ c ^ q := fun slot => by
    dsimp only [rowModes]
    have hval : ∀ i : Fin q,
        Fintype.card (Dk.idx (eLift (Rmm.boundaryEquiv.symm (eK.symm (slotKey slot i))).1)) = c :=
      fun i => by
        let b₀ := Rmm.boundaryEquiv.symm (eK.symm (slotKey slot i))
        rw [hcard_eLift_idx b₀.1 b₀.2]
        have hEq := kruskalLift_allIdx_eq hc hb hk hRow (Rmm.boundaryEquiv b₀)
        cases slot with
        | inl s =>
          simp only [b₀, slotKey, eK, Subtype.coe_eta, Equiv.apply_symm_apply,
            kruskalRoleIdx_inl_inl] at hEq ⊢
          exact (Fintype.card_congr (Equiv.cast hEq)).trans (Fintype.card_fin c)
        | inr s =>
          simp only [b₀, slotKey, eK, Subtype.coe_eta, Equiv.apply_symm_apply,
            kruskalRoleIdx_inr_inl_inl] at hEq ⊢
          exact (Fintype.card_congr (Equiv.cast hEq)).trans (Fintype.card_fin c)
    have hinj : Function.Injective (fun i : Fin q =>
        eLift (Rmm.boundaryEquiv.symm (eK.symm (slotKey slot i))).1) := by
      intro i₁ i₂ hEq
      have h1 :=
        eK.symm.injective (Rmm.boundaryEquiv.symm.injective (Subtype.ext (Sum.inl.inj hEq)))
      cases slot with
      | inl _ => exact (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj h1))).2
      | inr _ => exact (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h1)))).2
    rw [Finset.prod_image (fun _ _ _ _ h => hinj h), Finset.prod_congr rfl fun i _ => hval i,
      Finset.prod_const, Finset.card_fin]
  have hcard_innerModes : ∀ side : Fin 2,
      (∏ e ∈ innerModes side, Fintype.card (Dk.idx e)) = b ^ k * c ^ tb := fun side => by
    dsimp only [innerModes]
    have hinj : Function.Injective (fun m : KruskalInnerMode k tb =>
        eLift (match side with
          | ⟨0, _⟩ => (kruskalInnerMode0 hc hb hk hRow Rmm m).1
          | ⟨_ + 1, _⟩ => (kruskalInnerMode1 hc hb hk hRow Rmm m).1)) := by
      intro m₁ m₂ hEq
      have h1 := Sum.inl.inj hEq
      fin_cases side
      · have h2 := eK.symm.injective (Rmm.boundaryEquiv.symm.injective (Subtype.ext h1))
        exact Sum.inr.inj (Sum.inl.inj h2)
      · have h2 := eK.symm.injective (Rmm.boundaryEquiv.symm.injective (Subtype.ext h1))
        exact Sum.inr.inj (Sum.inl.inj (Sum.inr.inj h2))
    rw [Finset.prod_image (fun _ _ _ _ h => hinj h), ← hcard_inner_prod]
    refine Finset.prod_congr rfl fun m _ => ?_
    fin_cases side
    · let b₀ := kruskalInnerMode0 hc hb hk hRow Rmm m
      rw [hcard_eLift_idx b₀.1 b₀.2]
      have hEq := (kruskalLift_allIdx_eq hc hb hk hRow (Rmm.boundaryEquiv b₀)).trans (by
        rw [boundaryEquiv_kruskalInnerMode0 hc hb hk hRow, Equiv.apply_symm_apply,
          kruskalRoleIdx_inl_inr])
      exact Fintype.card_congr (Equiv.cast hEq)
    · let b₀ := kruskalInnerMode1 hc hb hk hRow Rmm m
      rw [hcard_eLift_idx b₀.1 b₀.2]
      have hEq := (kruskalLift_allIdx_eq hc hb hk hRow (Rmm.boundaryEquiv b₀)).trans (by
        rw [boundaryEquiv_kruskalInnerMode1 hc hb hk hRow, Equiv.apply_symm_apply,
          kruskalRoleIdx_inr_inl_inr])
      exact Fintype.card_congr (Equiv.cast hEq)
  have hcard_shared : ∀ (s : Fin ℓ) (m : KruskalInnerMode k tb),
      Fintype.card (Dk.idx (eLift (kruskalSharedInnerMode hc hb hk hRow Rmm s m).1)) =
        Fintype.card (kruskalInnerIdx b c k tb m) := fun s m =>
    Fintype.card_congr (kruskalSharedInnerIdxEquiv hc hb hk hRow Rmm s m)
  -- Per-socket subtree bounds using `execTreeCost_foldLeaves_le` and
  -- `execTreeArithOpCount_foldLeaves_id`.
  have hsock_all : ∀ s : Fin ℓ,
      Dk.subBoundary (treeFinset (kruskalSockTree hℓ hc hb hq hk hRow Rmm s)) ⊆
        rowModes (kruskalSlot ℓ s) ∪ innerModes (if s.1 < h then 0 else 1) ∧
      Dk.execTreeCost (kruskalSockTree hℓ hc hb hq hk hRow Rmm s) ≤
        max b c * (c ^ q * (b ^ k * c ^ tb)) ∧
      Dk.execTreeArithOpCount (kruskalSockTree hℓ hc hb hq hk hRow Rmm s) = 0 := by
    intro s
    let vs : List Dk.V := (kruskalInnerList k tb).map (vId s)
    have hvs_nd : vs.Nodup :=
      hinner_nodup.map fun _ _ h => (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h)))).2
    have hvs_disj : ∀ v ∈ vs, v ∉ treeFinset (.leaf (vSock s)) := fun v hv hm => by
      rw [treeFinset_leaf, Finset.mem_singleton] at hm
      rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; cases hm
    have hacc_sub : ∀ (acc : BinTree Dk.V),
        treeFinset (.leaf (vSock s)) ⊆ treeFinset acc →
        treeFinset acc ⊆ vs.toFinset ∪ treeFinset (.leaf (vSock s)) →
        Dk.subBoundary (treeFinset acc) ⊆
          rowModes (kruskalSlot ℓ s) ∪
          (Finset.univ.image fun m : KruskalInnerMode k tb =>
            if vId s m ∈ treeFinset acc
            then eLift (kruskalSharedInnerMode hc hb hk hRow Rmm s m).1
            else ePriv s m) := by
      intro acc hsub1 hsub2 e he
      have hsIn : vSock s ∈ treeFinset acc :=
        hsub1 (by rw [treeFinset_leaf]; exact Finset.mem_singleton_self _)
      rw [Dk.mem_subBoundary_iff] at he
      rcases he with ⟨⟨v, hv, hinc⟩, hbd | ⟨w, hw, hwinc⟩⟩
      · have hv_in := hsub2 hv
        rw [Finset.mem_union, List.mem_toFinset, treeFinset_leaf, Finset.mem_singleton] at hv_in
        rcases hv_in with hv_vs | rfl
        · rcases List.mem_map.mp hv_vs with ⟨m, _, rfl⟩
          have heq : e = toED (fromED e) := rfl
          cases hfe : fromED e with
          | inr p =>
            have he' : e = ePriv p.1 p.2 := by rw [heq, hfe]; rfl
            rcases (kruskalLift_bd hℓ hc hb hq hk hRow Rmm e).mp hbd with ⟨_, hEq, _⟩
            rw [he'] at hEq; cases hEq
          | inl e₀ =>
            have he' : e = eLift e₀ := by rw [heq, hfe]; rfl
            subst he'
            have hEq : e₀ = (kruskalSharedInnerMode hc hb hk hRow Rmm s m).1 := hinc
            subst hEq
            exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, by simp [hv]⟩)
        · rcases (kruskalLift_inc_sock hℓ hc hb hq hk hRow Rmm s e).mp hinc with
              ⟨m, rfl⟩ | ⟨i, rfl⟩
          · rcases (kruskalLift_bd hℓ hc hb hq hk hRow Rmm _).mp hbd with ⟨_, hEq, _⟩; cases hEq
          · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩)
            by_cases hs : s.1 < (ℓ + 1) / 2
            · rw [kruskalSlot_of_lt hs, dite_eq_left hs]
            · rw [kruskalSlot_of_ge hs, dite_eq_right hs]
      · have hv_in := hsub2 hv
        rw [Finset.mem_union, List.mem_toFinset, treeFinset_leaf, Finset.mem_singleton] at hv_in
        rcases hv_in with hv_vs | rfl
        · rcases List.mem_map.mp hv_vs with ⟨m, _, rfl⟩
          have heq : e = toED (fromED e) := rfl
          cases hfe : fromED e with
          | inl e₀ =>
            have he' : e = eLift e₀ := by rw [heq, hfe]; rfl
            subst he'
            have hEq : e₀ = (kruskalSharedInnerMode hc hb hk hRow Rmm s m).1 := hinc
            subst hEq
            exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, by simp [hv]⟩)
          | inr p =>
            have he' : e = ePriv p.1 p.2 := by rw [heq, hfe]; rfl
            subst he'
            have hp : (s, m) = p := hinc
            subst hp
            exfalso
            rcases w with ((u' | p') | _) | s'
            · cases hwinc
            · have hp' : p' = (s, m) := hwinc; subst hp'; exact hw hv
            · cases hwinc
            · rcases (kruskalLift_inc_sock hℓ hc hb hq hk hRow Rmm s' _).mp hwinc with
                  ⟨_, hEq⟩ | ⟨_, hEq⟩
              · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact hw hsIn
              · cases hEq
        · rcases (kruskalLift_inc_sock hℓ hc hb hq hk hRow Rmm s e).mp hinc with
              ⟨m, rfl⟩ | ⟨i, rfl⟩
          · have hm_not : vId s m ∉ treeFinset acc := fun hmem => by
              rcases w with ((u' | p') | _) | s'
              · cases hwinc
              · have hp' : p' = (s, m) := hwinc; subst hp'; exact hw hmem
              · cases hwinc
              · rcases (kruskalLift_inc_sock hℓ hc hb hq hk hRow Rmm s' _).mp hwinc with
                    ⟨_, hEq⟩ | ⟨_, hEq⟩
                · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact hw hsIn
                · cases hEq
            exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨m, Finset.mem_univ _,
                ite_eq_right_iff.mpr fun h => absurd h hm_not⟩)
          · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩)
            by_cases hs : s.1 < (ℓ + 1) / 2
            · rw [kruskalSlot_of_lt hs, dite_eq_left hs]
            · rw [kruskalSlot_of_ge hs, dite_eq_right hs]
    refine ⟨?_, ?_, ?_⟩
    · have hsub1 : treeFinset (.leaf (vSock s)) ⊆
          treeFinset (kruskalSockTree hℓ hc hb hq hk hRow Rmm s) := by
        intro v hv
        rw [treeFinset_leaf, Finset.mem_singleton] at hv; subst hv
        rw [mem_treeFinset_iff_mem_treeLeaves]
        exact (treeLeaves_foldLeaves _ _ _).mpr (Or.inr (List.mem_singleton.mpr rfl))
      have hsub2 : treeFinset (kruskalSockTree hℓ hc hb hq hk hRow Rmm s) ⊆
          vs.toFinset ∪ treeFinset (.leaf (vSock s)) := by
        rw [kruskalSockTree, treeFinset_foldLeaves]
      refine (hacc_sub _ hsub1 hsub2).trans ?_
      refine Finset.union_subset_union_right ?_
      intro e he
      rcases Finset.mem_image.mp he with ⟨m, _, rfl⟩
      have hmIn : vId s m ∈ treeFinset (kruskalSockTree hℓ hc hb hq hk hRow Rmm s) := by
        rw [mem_treeFinset_iff_mem_treeLeaves]
        exact (treeLeaves_foldLeaves _ _ _).mpr (Or.inl (List.mem_map.mpr ⟨m, hinner_mem m, rfl⟩))
      simp only [hmIn, ↓reduceIte]
      refine Finset.mem_image.mpr ⟨m, Finset.mem_univ _, ?_⟩
      by_cases hs : s.1 < (ℓ + 1) / 2
      · rw [kruskalSharedInnerMode_of_lt hc hb hk hRow Rmm hs]; simp [h, hs]
      · rw [kruskalSharedInnerMode_of_ge hc hb hk hRow Rmm hs]; simp [h, hs]
    · have hstep : ∀ (u : Dk.V) (acc : BinTree Dk.V), u ∈ vs →
          treeFinset (.leaf (vSock s)) ⊆ treeFinset acc →
          treeFinset acc ⊆ vs.toFinset ∪ treeFinset (.leaf (vSock s)) →
          u ∉ treeFinset acc →
          Dk.nodeCost (.leaf u) acc ≤ max b c * (c ^ q * (b ^ k * c ^ tb)) := by
        intro u acc hu hsub1 hsub2 hu_not
        rcases List.mem_map.mp hu with ⟨m₀, _, rfl⟩
        rw [Dk.nodeCost_eq_prod, treeFinset_leaf]
        let S₁ := rowModes (kruskalSlot ℓ s)
        let fM : KruskalInnerMode k tb → Dk.E := fun m =>
          if vId s m ∈ treeFinset acc
          then eLift (kruskalSharedInnerMode hc hb hk hRow Rmm s m).1
          else ePriv s m
        let S₂ := Finset.univ.image fM
        let eExtra := eLift (kruskalSharedInnerMode hc hb hk hRow Rmm s m₀).1
        have hsub_all : Dk.subBoundary {vId s m₀} ∪ Dk.subBoundary (treeFinset acc) ⊆
            (S₁ ∪ S₂) ∪ {eExtra} := by
          refine Finset.union_subset ?_ ((hacc_sub acc hsub1 hsub2).trans Finset.subset_union_left)
          intro e he
          rw [Dk.mem_subBoundary_iff] at he
          rcases he.1 with ⟨v, hv, hinc⟩
          rw [Finset.mem_singleton] at hv; subst hv
          have heq : e = toED (fromED e) := rfl
          cases hfe : fromED e with
          | inl e₀ =>
            have he' : e = eLift e₀ := by rw [heq, hfe]; rfl
            subst he'
            have hEq : e₀ = (kruskalSharedInnerMode hc hb hk hRow Rmm s m₀).1 := hinc
            subst hEq
            exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          | inr p =>
            have he' : e = ePriv p.1 p.2 := by rw [heq, hfe]; rfl
            subst he'
            have hp : (s, m₀) = p := hinc
            subst hp
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨m₀, Finset.mem_univ _,
                ite_eq_right_iff.mpr fun h => absurd h hu_not⟩))
        have hcard_S2 : (∏ e ∈ S₂, Fintype.card (Dk.idx e)) = b ^ k * c ^ tb := by
          have hinj : Function.Injective fM := by
            intro m₁ m₂ hEq
            dsimp only [fM] at hEq
            by_cases h1 : vId s m₁ ∈ treeFinset acc <;> by_cases h2 : vId s m₂ ∈ treeFinset acc
            · simp only [h1, h2, ↓reduceIte] at hEq
              have hEq' := Sum.inl.inj hEq
              by_cases hs : s.1 < (ℓ + 1) / 2
              · rw [kruskalSharedInnerMode_of_lt hc hb hk hRow Rmm hs,
                  kruskalSharedInnerMode_of_lt hc hb hk hRow Rmm hs] at hEq'
                have h2 := congrArg (fun b => eK (Rmm.boundaryEquiv b)) (Subtype.ext hEq')
                rw [boundaryEquiv_kruskalInnerMode0, boundaryEquiv_kruskalInnerMode0,
                  Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
                exact Sum.inr.inj (Sum.inl.inj h2)
              · rw [kruskalSharedInnerMode_of_ge hc hb hk hRow Rmm hs,
                  kruskalSharedInnerMode_of_ge hc hb hk hRow Rmm hs] at hEq'
                have h2 := congrArg (fun b => eK (Rmm.boundaryEquiv b)) (Subtype.ext hEq')
                rw [boundaryEquiv_kruskalInnerMode1, boundaryEquiv_kruskalInnerMode1,
                  Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
                exact Sum.inr.inj (Sum.inl.inj (Sum.inr.inj h2))
            · simp only [h1, h2, ↓reduceIte] at hEq; cases hEq
            · simp only [h1, h2, ↓reduceIte] at hEq; cases hEq
            · simp only [h1, h2, ↓reduceIte] at hEq
              exact (Prod.mk.inj (Sum.inr.inj hEq)).2
          dsimp only [S₂]
          rw [Finset.prod_image (g := fM) (fun _ _ _ _ h => hinj h), ← hcard_inner_prod]
          refine Finset.prod_congr rfl fun m _ => ?_
          dsimp only [fM]
          by_cases hm : vId s m ∈ treeFinset acc
          · simp only [hm, ↓reduceIte]; exact hcard_shared s m
          · simp only [hm, ↓reduceIte]; rfl
        have hcard_ex : Fintype.card (Dk.idx eExtra) ≤ max b c := by
          rw [hcard_shared s m₀]; exact hcard_inner_le m₀
        calc ∏ e ∈ Dk.subBoundary {vId s m₀} ∪ Dk.subBoundary (treeFinset acc),
              Fintype.card (Dk.idx e)
            ≤ ∏ e ∈ (S₁ ∪ S₂) ∪ {eExtra}, Fintype.card (Dk.idx e) := hprod_mono hsub_all
          _ ≤ (∏ e ∈ S₁ ∪ S₂, Fintype.card (Dk.idx e)) * Fintype.card (Dk.idx eExtra) := by
                simpa [Finset.prod_singleton] using hprod_union (S₁ ∪ S₂) {eExtra}
          _ ≤ ((∏ e ∈ S₁, Fintype.card (Dk.idx e)) * (∏ e ∈ S₂, Fintype.card (Dk.idx e))) *
                Fintype.card (Dk.idx eExtra) :=
                Nat.mul_le_mul_right _ (hprod_union S₁ S₂)
          _ ≤ (c ^ q * (b ^ k * c ^ tb)) * max b c := by
                rw [hcard_S2]
                exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (hcard_rowModes _)) hcard_ex
          _ = max b c * (c ^ q * (b ^ k * c ^ tb)) := mul_comm _ _
      have hfold := execTreeCost_foldLeaves_le Dk vs (.leaf (vSock s))
        (max b c * (c ^ q * (b ^ k * c ^ tb))) hstep hvs_nd hvs_disj
      simpa [kruskalSockTree, vs] using hfold
    · rw [kruskalSockTree, execTreeArithOpCount_foldLeaves_id Dk _ _ (fun v hv => by
        rcases List.mem_map.mp hv with ⟨m, _, rfl⟩
        exact kruskalLift_vId_isIdentityVertex hℓ hc hb hq hk hRow Rmm s m)]
      exact Dk.execTreeArithOpCount_leaf (vSock s)
  have hslot_sub : ∀ (side : Fin 2) (j : Fin h),
      Dk.subBoundary (treeFinset (kruskalSlotTree hℓ hc hb hq hk hRow Rmm side j)) ⊆
        rowModes (match side with | ⟨0, _⟩ => .inl j | ⟨_ + 1, _⟩ => .inr j) ∪
          innerModes side := by
    intro side j
    fin_cases side
    · dsimp only [kruskalSlotTree]
      have hsub := (hsock_all ⟨j.1, by omega⟩).1
      have hslot : kruskalSlot ℓ ⟨j.1, by omega⟩ = .inl j := kruskalSlot_of_lt j.2
      have hlt : j.1 < h := j.2
      simpa only [hslot, hlt, ↓reduceIte] using hsub
    · dsimp only [kruskalSlotTree]
      by_cases hj : h + j.1 < ℓ
      · rw [dite_eq_left hj]
        have hsub := (hsock_all ⟨h + j.1, hj⟩).1
        have hslot : kruskalSlot ℓ ⟨h + j.1, hj⟩ = .inr j :=
          (kruskalSlot_of_ge (by omega : ¬ h + j.1 < (ℓ + 1) / 2)).trans
            (congrArg Sum.inr (Fin.ext (by dsimp; omega)))
        have hnlt : ¬ h + j.1 < h := by omega
        simpa only [hslot, hnlt, ↓reduceIte] using hsub
      · rw [dite_eq_right hj]
        intro e he
        rw [Dk.mem_subBoundary_iff] at he
        rcases he.1 with ⟨v, hv, hinc⟩
        have hv' : v = Sum.inl (.inr ⟨by omega⟩) :=
          List.mem_singleton.mp ((mem_treeFinset_iff_mem_treeLeaves _ v).mp hv)
        subst hv'
        have hhpos : h - 1 < h := by clear j hj e he hv hinc; omega
        have hjlast : j = ⟨h - 1, hhpos⟩ := Fin.ext (by dsimp only; omega)
        subst hjlast
        have heq : e = toED (fromED e) := rfl
        cases hfe : fromED e with
        | inr p =>
          have he' : e = ePriv p.1 p.2 := by rw [heq, hfe]; rfl
          rw [he'] at hinc; cases hinc
        | inl e₀ =>
          have he' : e = eLift e₀ := by rw [heq, hfe]; rfl
          subst he'
          rcases hinc with ⟨i, rfl⟩ | ⟨m, rfl⟩
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩)
  have hslot_bounds : ∀ (side : Fin 2) (j : Fin h),
      Dk.execTreeCost (kruskalSlotTree hℓ hc hb hq hk hRow Rmm side j) ≤
        max b c * (c ^ q * (b ^ k * c ^ tb)) ∧
      Dk.execTreeArithOpCount (kruskalSlotTree hℓ hc hb hq hk hRow Rmm side j) = 0 := by
    intro side j
    fin_cases side
    · exact (hsock_all ⟨j.1, by omega⟩).2
    · dsimp only [kruskalSlotTree]
      by_cases hj : h + j.1 < ℓ
      · rw [dite_eq_left hj]; exact (hsock_all ⟨h + j.1, hj⟩).2
      · rw [dite_eq_right hj]
        let vDummy : Dk.V := Sum.inl (.inr ⟨by omega⟩)
        exact ⟨by rw [Dk.execTreeCost_leaf vDummy]; exact Nat.zero_le _,
          Dk.execTreeArithOpCount_leaf vDummy⟩
  have hsidePrefix_sub : ∀ (side : Fin 2) (m : ℕ) (hm : m < h),
      Dk.subBoundary (treeFinset (kruskalSidePrefix hℓ hc hb hq hk hRow Rmm side m hm)) ⊆
        (Finset.univ.filter fun j : Fin h => j.1 ≤ m).biUnion
          (fun j => rowModes (match side with | ⟨0, _⟩ => .inl j | ⟨_ + 1, _⟩ => .inr j)) ∪
          innerModes side := by
    intro side m hm
    induction m with
    | zero =>
      refine (hslot_sub side ⟨0, hm⟩).trans ?_
      refine Finset.union_subset_union_left ?_
      intro e he
      exact Finset.mem_biUnion.mpr ⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, he⟩
    | succ m ih =>
      intro e he
      dsimp only [kruskalSidePrefix] at he
      have hmem : e ∈
          Dk.subBoundary
            (treeFinset (kruskalSidePrefix hℓ hc hb hq hk hRow Rmm side m (by omega))) ∪
          Dk.subBoundary
            (treeFinset (kruskalSlotTree hℓ hc hb hq hk hRow Rmm side ⟨m + 1, hm⟩)) := by
        rw [treeFinset_node] at he
        exact Dk.subBoundary_union_subset _ _ he
      rcases Finset.mem_union.mp hmem with hL | hR
      · rcases Finset.mem_union.mp (ih (by omega) hL) with hrow | hin
        · rcases Finset.mem_biUnion.mp hrow with ⟨j, hj, hej⟩
          have hjm : j.1 ≤ m := (Finset.mem_filter.mp hj).2
          exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hej⟩)
        · exact Finset.mem_union_right _ hin
      · rcases Finset.mem_union.mp (hslot_sub side ⟨m + 1, hm⟩ hR) with hrow | hin
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨⟨m + 1, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, hrow⟩)
        · exact Finset.mem_union_right _ hin
  have hsidePrefix_bounds : ∀ (side : Fin 2) (m : ℕ) (hm : m < h),
      Dk.execTreeCost (kruskalSidePrefix hℓ hc hb hq hk hRow Rmm side m hm) ≤
        max b c * (c ^ (h * q) * (b ^ k * c ^ tb)) ∧
      Dk.execTreeArithOpCount (kruskalSidePrefix hℓ hc hb hq hk hRow Rmm side m hm) ≤
        m * (c ^ (h * q) * (b ^ k * c ^ tb)) := by
    intro side m hm
    have hq_le_hq : c ^ q ≤ c ^ (h * q) :=
      Nat.pow_le_pow_right hc (Nat.le_mul_of_pos_left q (by omega : 0 < h))
    have h1_le_max : 1 ≤ max b c := le_trans hb (le_max_left b c)
    induction m with
    | zero =>
      dsimp only [kruskalSidePrefix]
      obtain ⟨hc0, ha0⟩ := hslot_bounds side ⟨0, hm⟩
      refine ⟨hc0.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq_le_hq)), ?_⟩
      rw [ha0]; exact Nat.zero_le _
    | succ m ih =>
      obtain ⟨ih_cost, ih_op⟩ := ih (by omega)
      obtain ⟨hs_cost, hs_op⟩ := hslot_bounds side ⟨m + 1, hm⟩
      have hnode_le : Dk.nodeCost
          (kruskalSidePrefix hℓ hc hb hq hk hRow Rmm side m (by omega))
          (kruskalSlotTree hℓ hc hb hq hk hRow Rmm side ⟨m + 1, hm⟩) ≤
          c ^ (h * q) * (b ^ k * c ^ tb) := by
        rw [Dk.nodeCost_eq_prod]
        let S : Finset Dk.E :=
          (Finset.univ : Finset (Fin h)).biUnion
            (fun j => rowModes (match side with | ⟨0, _⟩ => .inl j | ⟨_ + 1, _⟩ => .inr j)) ∪
          innerModes side
        have hunion :
            Dk.subBoundary
              (treeFinset (kruskalSidePrefix hℓ hc hb hq hk hRow Rmm side m (by omega))) ∪
            Dk.subBoundary (treeFinset (kruskalSlotTree hℓ hc hb hq hk hRow Rmm side ⟨m + 1, hm⟩)) ⊆
            S := by
          refine Finset.union_subset ?_ ?_
          · exact (hsidePrefix_sub side m (by omega)).trans
              (Finset.union_subset_union_left (Finset.biUnion_subset_biUnion_of_subset_left _
                (Finset.filter_subset _ _)))
          · exact (hslot_sub side ⟨m + 1, hm⟩).trans
              (Finset.union_subset_union_left fun e he =>
                Finset.mem_biUnion.mpr ⟨⟨m + 1, hm⟩, Finset.mem_univ _, he⟩)
        have hS_le : (∏ e ∈ S, Fintype.card (Dk.idx e)) ≤ c ^ (h * q) * (b ^ k * c ^ tb) := by
          dsimp only [S]
          refine (hprod_union _ _).trans ?_
          rw [hcard_innerModes side]
          refine Nat.mul_le_mul_right _ ?_
          refine (hprod_biUnion Finset.univ _).trans ?_
          have h1 : (∏ j : Fin h, ∏ e ∈ rowModes (match side with
              | ⟨0, _⟩ => .inl j | ⟨_ + 1, _⟩ => .inr j), Fintype.card (Dk.idx e)) ≤
              ∏ _ : Fin h, c ^ q :=
            Finset.prod_le_prod fun j _ => hcard_rowModes _
          simpa [Finset.prod_const, pow_mul, mul_comm h q] using h1
        exact (hprod_mono hunion).trans hS_le
      dsimp only [kruskalSidePrefix]
      refine ⟨?_, ?_⟩
      · rw [Dk.execTreeCost_node]
        have hnode_le' : Dk.nodeCost
            (kruskalSidePrefix hℓ hc hb hq hk hRow Rmm side m (by omega))
            (kruskalSlotTree hℓ hc hb hq hk hRow Rmm side ⟨m + 1, hm⟩) ≤
            max b c * (c ^ (h * q) * (b ^ k * c ^ tb)) :=
          hnode_le.trans (Nat.le_mul_of_pos_left _ h1_le_max)
        have hs_cost' : Dk.execTreeCost
            (kruskalSlotTree hℓ hc hb hq hk hRow Rmm side ⟨m + 1, hm⟩) ≤
            max b c * (c ^ (h * q) * (b ^ k * c ^ tb)) :=
          hs_cost.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq_le_hq))
        exact max_le hnode_le' (max_le ih_cost hs_cost')
      · have hle := Dk.execTreeArithOpCount_node_le
          (kruskalSidePrefix hℓ hc hb hq hk hRow Rmm side m (by omega))
          (kruskalSlotTree hℓ hc hb hq hk hRow Rmm side ⟨m + 1, hm⟩)
        have hmul : (m + 1) * (c ^ (h * q) * (b ^ k * c ^ tb)) =
            c ^ (h * q) * (b ^ k * c ^ tb) + m * (c ^ (h * q) * (b ^ k * c ^ tb)) := by ring
        omega
  obtain ⟨hLc, hLa⟩ := hsidePrefix_bounds (0 : Fin 2) (h - 1) (by omega)
  obtain ⟨hRc, hRa⟩ := hsidePrefix_bounds (1 : Fin 2) (h - 1) (by omega)
  exact ⟨hLc, hLa, hRc, hRa⟩

private theorem mem_treeLeaves_kruskalSockTree {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hℓ : 0 < ℓ) (hc : 0 < c) (hb : 0 < b) (hq : 0 < q) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (s : Fin ℓ) (v : ((kruskalLiftRealization hℓ hc hb hq hk hRow Rmm).attach 0).V) :
    v ∈ treeLeaves (kruskalSockTree hℓ hc hb hq hk hRow Rmm s) ↔
      (∃ e : KruskalInnerMode k tb, v = Sum.inl (.inl (.inr (s, e)))) ∨ v = Sum.inr s := by
  have hinner_mem : ∀ m : KruskalInnerMode k tb, m ∈ kruskalInnerList k tb :=
    fun m => Finset.mem_toList.mpr (Finset.mem_univ m)
  constructor
  · intro hv
    rcases (treeLeaves_foldLeaves _ _ v).mp hv with hv1 | hv2
    · rcases List.mem_map.mp hv1 with ⟨e, _, rfl⟩
      exact Or.inl ⟨e, rfl⟩
    · exact Or.inr (List.mem_singleton.mp hv2)
  · rintro (⟨e, rfl⟩ | rfl)
    · exact (treeLeaves_foldLeaves _ _ _).mpr (Or.inl (List.mem_map.mpr ⟨e, hinner_mem e, rfl⟩))
    · exact (treeLeaves_foldLeaves _ _ _).mpr (Or.inr (List.mem_singleton.mpr rfl))

/-- Leaf membership characterization for `kruskalLeftTree`. -/
theorem mem_treeLeaves_kruskalLeftTree {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hℓ : 0 < ℓ) (hc : 0 < c) (hb : 0 < b) (hq : 0 < q) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (v : ((kruskalLiftRealization hℓ hc hb hq hk hRow Rmm).attach 0).V) :
    v ∈ treeLeaves (kruskalLeftTree hℓ hc hb hq hk hRow Rmm) ↔
      ∃ s : Fin ℓ, s.1 < (ℓ + 1) / 2 ∧
        (v = Sum.inr s ∨ ∃ m : KruskalInnerMode k tb, v = Sum.inl (.inl (.inr (s, m)))) := by
  let h : ℕ := (ℓ + 1) / 2
  have hgen : ∀ (m : ℕ) (hm : m < h),
      v ∈ treeLeaves (kruskalSidePrefix hℓ hc hb hq hk hRow Rmm (0 : Fin 2) m hm) ↔
        ∃ s : Fin ℓ, s.1 ≤ m ∧
          (v = Sum.inr s ∨ ∃ e : KruskalInnerMode k tb, v = Sum.inl (.inl (.inr (s, e)))) := by
    intro m hm
    induction m with
    | zero =>
      dsimp only [kruskalSidePrefix, kruskalSlotTree]
      rw [mem_treeLeaves_kruskalSockTree]
      constructor
      · rintro (⟨e, rfl⟩ | rfl)
        · exact ⟨⟨0, hℓ⟩, le_rfl, Or.inr ⟨e, rfl⟩⟩
        · exact ⟨⟨0, hℓ⟩, le_rfl, Or.inl rfl⟩
      · rintro ⟨s, hs, hv⟩
        have hs0 : s = ⟨0, hℓ⟩ := Fin.ext (by dsimp only; omega)
        subst hs0
        rcases hv with rfl | ⟨e, rfl⟩
        · exact Or.inr rfl
        · exact Or.inl ⟨e, rfl⟩
    | succ m ih =>
      dsimp only [kruskalSidePrefix]
      rw [treeLeaves_node, List.mem_append, ih (by omega)]
      dsimp only [kruskalSlotTree]
      rw [mem_treeLeaves_kruskalSockTree]
      constructor
      · rintro (⟨s, hs, hv⟩ | (⟨e, rfl⟩ | rfl))
        · exact ⟨s, by omega, hv⟩
        · exact ⟨⟨m + 1, by omega⟩, le_rfl, Or.inr ⟨e, rfl⟩⟩
        · exact ⟨⟨m + 1, by omega⟩, le_rfl, Or.inl rfl⟩
      · rintro ⟨s, hs, hv⟩
        by_cases hsm : s.1 = m + 1
        · right
          have hm' : m + 1 < ℓ := by clear s hs hsm hv; omega
          have hseq : s = ⟨m + 1, hm'⟩ := Fin.ext hsm
          subst hseq
          rcases hv with rfl | ⟨e, rfl⟩
          · exact Or.inr rfl
          · exact Or.inl ⟨e, rfl⟩
        · left; exact ⟨s, by omega, hv⟩
  rw [kruskalLeftTree, hgen (h - 1) (by omega)]
  exact ⟨fun ⟨s, hs, hv⟩ => ⟨s, by omega, hv⟩, fun ⟨s, hs, hv⟩ => ⟨s, by omega, hv⟩⟩

/-- Leaf membership characterization for `kruskalRightTree`. -/
theorem mem_treeLeaves_kruskalRightTree {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hℓ : 0 < ℓ) (hc : 0 < c) (hb : 0 < b) (hq : 0 < q) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (v : ((kruskalLiftRealization hℓ hc hb hq hk hRow Rmm).attach 0).V) :
    v ∈ treeLeaves (kruskalRightTree hℓ hc hb hq hk hRow Rmm) ↔
      (∃ s : Fin ℓ, (ℓ + 1) / 2 ≤ s.1 ∧
        (v = Sum.inr s ∨ ∃ m : KruskalInnerMode k tb, v = Sum.inl (.inl (.inr (s, m))))) ∨
      (∃ hodd : ℓ < 2 * ((ℓ + 1) / 2), v = Sum.inl (.inr ⟨hodd⟩)) := by
  let h : ℕ := (ℓ + 1) / 2
  have hgen : ∀ (m : ℕ) (hm : m < h),
      v ∈ treeLeaves (kruskalSidePrefix hℓ hc hb hq hk hRow Rmm (1 : Fin 2) m hm) ↔
        (∃ s : Fin ℓ, h ≤ s.1 ∧ s.1 ≤ h + m ∧
          (v = Sum.inr s ∨ ∃ e : KruskalInnerMode k tb, v = Sum.inl (.inl (.inr (s, e))))) ∨
        (∃ hodd : ℓ < 2 * h, m = h - 1 ∧ v = Sum.inl (.inr ⟨hodd⟩)) := by
    intro m hm
    induction m with
    | zero =>
      dsimp only [kruskalSidePrefix, kruskalSlotTree]
      by_cases h0 : h + 0 < ℓ
      · rw [dite_eq_left h0, mem_treeLeaves_kruskalSockTree]
        constructor
        · rintro (⟨e, rfl⟩ | rfl)
          · exact Or.inl ⟨⟨h, h0⟩, le_rfl, le_rfl, Or.inr ⟨e, rfl⟩⟩
          · exact Or.inl ⟨⟨h, h0⟩, le_rfl, le_rfl, Or.inl rfl⟩
        · rintro (⟨s, hs1, hs2, hv⟩ | ⟨hodd, hm0, _⟩)
          · have hsh : s = ⟨h, h0⟩ := Fin.ext (by dsimp only; omega)
            subst hsh
            rcases hv with rfl | ⟨e, rfl⟩
            · exact Or.inr rfl
            · exact Or.inl ⟨e, rfl⟩
          · omega
      · rw [dite_eq_right h0]
        have hodd : ℓ < 2 * h := by omega
        constructor
        · intro hv; exact Or.inr ⟨hodd, by omega, List.mem_singleton.mp hv⟩
        · rintro (⟨s, hs1, _, _⟩ | ⟨_, _, rfl⟩)
          · omega
          · exact List.mem_singleton.mpr rfl
    | succ m ih =>
      dsimp only [kruskalSidePrefix]
      rw [treeLeaves_node, List.mem_append, ih (by omega)]
      dsimp only [kruskalSlotTree]
      by_cases h1 : h + (m + 1) < ℓ
      · rw [dite_eq_left h1, mem_treeLeaves_kruskalSockTree]
        constructor
        · rintro ((⟨s, hs1, hs2, hv⟩ | ⟨_, hmh, _⟩) | (⟨e, rfl⟩ | rfl))
          · exact Or.inl ⟨s, hs1, by omega, hv⟩
          · omega
          · exact Or.inl ⟨⟨h + (m + 1), h1⟩, by dsimp only; omega, le_rfl, Or.inr ⟨e, rfl⟩⟩
          · exact Or.inl ⟨⟨h + (m + 1), h1⟩, by dsimp only; omega, le_rfl, Or.inl rfl⟩
        · rintro (⟨s, hs1, hs2, hv⟩ | ⟨hodd, hmh, _⟩)
          · by_cases hsm : s.1 = h + (m + 1)
            · right
              have hseq : s = ⟨h + (m + 1), h1⟩ := Fin.ext hsm
              subst hseq
              rcases hv with rfl | ⟨e, rfl⟩
              · exact Or.inr rfl
              · exact Or.inl ⟨e, rfl⟩
            · left; exact Or.inl ⟨s, hs1, by omega, hv⟩
          · omega
      · rw [dite_eq_right h1]
        have hodd : ℓ < 2 * h := by omega
        have hmh : m + 1 = h - 1 := by omega
        constructor
        · rintro ((⟨s, hs1, hs2, hv⟩ | ⟨_, hmh', _⟩) | hv)
          · exact Or.inl ⟨s, hs1, by omega, hv⟩
          · omega
          · exact Or.inr ⟨hodd, hmh, List.mem_singleton.mp hv⟩
        · rintro (⟨s, hs1, hs2, hv⟩ | ⟨_, _, rfl⟩)
          · left; exact Or.inl ⟨s, hs1, by omega, hv⟩
          · exact Or.inr (List.mem_singleton.mpr rfl)
  rw [kruskalRightTree, hgen (h - 1) (by omega)]
  constructor
  · rintro (⟨s, hs1, _, hv⟩ | ⟨hodd, _, rfl⟩)
    · exact Or.inl ⟨s, hs1, hv⟩
    · exact Or.inr ⟨hodd, rfl⟩
  · rintro (⟨s, hs1, hv⟩ | ⟨hodd, rfl⟩)
    · exact Or.inl ⟨s, hs1, by omega, hv⟩
    · exact Or.inr ⟨hodd, rfl, rfl⟩

/-- `kruskalLeftTree` has no duplicate leaves. -/
theorem nodup_treeLeaves_kruskalLeftTree {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hℓ : 0 < ℓ) (hc : 0 < c) (hb : 0 < b) (hq : 0 < q) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk)) :
    (treeLeaves (kruskalLeftTree hℓ hc hb hq hk hRow Rmm)).Nodup := by
  let h : ℕ := (ℓ + 1) / 2
  have hinner_nodup : (kruskalInnerList k tb).Nodup := Finset.nodup_toList _
  have hsock_nd : ∀ s : Fin ℓ, (treeLeaves (kruskalSockTree hℓ hc hb hq hk hRow Rmm s)).Nodup :=
    fun s => nodup_treeLeaves_foldLeaves
      (hinner_nodup.map fun _ _ h => (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h)))).2)
      (List.nodup_singleton _) fun v hv hmem => by
        have hEq : v = Sum.inr s := List.mem_singleton.mp hmem
        subst hEq
        rcases List.mem_map.mp hv with ⟨_, _, h⟩; cases h
  have hle : ∀ (j : ℕ) (hj : j < h) (a : _),
      a ∈ treeLeaves (kruskalSidePrefix hℓ hc hb hq hk hRow Rmm (0 : Fin 2) j hj) →
      ∃ s' : Fin ℓ, s'.1 ≤ j ∧
        (a = Sum.inr s' ∨ ∃ e : KruskalInnerMode k tb, a = Sum.inl (.inl (.inr (s', e)))) := by
    intro j hj a
    induction j with
    | zero =>
      intro h0; dsimp only [kruskalSidePrefix, kruskalSlotTree] at h0
      rcases (mem_treeLeaves_kruskalSockTree hℓ hc hb hq hk hRow Rmm ⟨0, hℓ⟩ a).mp h0 with
          ⟨e, rfl⟩ | rfl
      · exact ⟨⟨0, hℓ⟩, le_rfl, Or.inr ⟨e, rfl⟩⟩
      · exact ⟨⟨0, hℓ⟩, le_rfl, Or.inl rfl⟩
    | succ j ihj =>
      intro hj1; dsimp only [kruskalSidePrefix] at hj1
      rw [treeLeaves_node, List.mem_append] at hj1
      rcases hj1 with hL | hR
      · rcases ihj (by omega) hL with ⟨s', hs', h⟩; exact ⟨s', by omega, h⟩
      · dsimp only [kruskalSlotTree] at hR
        rcases (mem_treeLeaves_kruskalSockTree hℓ hc hb hq hk hRow Rmm ⟨j + 1, by omega⟩ a).mp hR
          with ⟨e, rfl⟩ | rfl
        · exact ⟨⟨j + 1, by omega⟩, le_rfl, Or.inr ⟨e, rfl⟩⟩
        · exact ⟨⟨j + 1, by omega⟩, le_rfl, Or.inl rfl⟩
  have hgen : ∀ (m : ℕ) (hm : m < h),
      (treeLeaves (kruskalSidePrefix hℓ hc hb hq hk hRow Rmm (0 : Fin 2) m hm)).Nodup := by
    intro m hm
    induction m with
    | zero => exact hsock_nd ⟨0, hℓ⟩
    | succ m ih =>
      dsimp only [kruskalSidePrefix]
      rw [treeLeaves_node, List.nodup_append]
      refine ⟨ih (by omega), hsock_nd ⟨m + 1, by omega⟩, fun a ha b hb_mem heq => ?_⟩
      subst heq
      have ha' := hle m (by omega) a ha
      dsimp only [kruskalSlotTree] at hb_mem
      have hb' :=
        (mem_treeLeaves_kruskalSockTree hℓ hc hb hq hk hRow Rmm ⟨m + 1, by omega⟩ a).mp hb_mem
      rcases ha' with ⟨s, hs, rfl | ⟨e₁, rfl⟩⟩ <;> rcases hb' with ⟨e₂, hEq⟩ | hEq
      · cases hEq
      · have := congrArg Fin.val (Sum.inr.inj hEq); dsimp only at this; omega
      · have := congrArg Fin.val
          (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj hEq)))).1
        dsimp only at this; omega
      · cases hEq
  exact hgen (h - 1) (by omega)

/-- `kruskalRightTree` has no duplicate leaves. -/
theorem nodup_treeLeaves_kruskalRightTree {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hℓ : 0 < ℓ) (hc : 0 < c) (hb : 0 < b) (hq : 0 < q) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk)) :
    (treeLeaves (kruskalRightTree hℓ hc hb hq hk hRow Rmm)).Nodup := by
  let h : ℕ := (ℓ + 1) / 2
  have hinner_nodup : (kruskalInnerList k tb).Nodup := Finset.nodup_toList _
  have hsock_nd : ∀ s : Fin ℓ, (treeLeaves (kruskalSockTree hℓ hc hb hq hk hRow Rmm s)).Nodup :=
    fun s => nodup_treeLeaves_foldLeaves
      (hinner_nodup.map fun _ _ h => (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h)))).2)
      (List.nodup_singleton _) fun v hv hmem => by
        have hEq : v = Sum.inr s := List.mem_singleton.mp hmem
        subst hEq
        rcases List.mem_map.mp hv with ⟨_, _, h⟩; cases h
  have hle : ∀ (j : ℕ) (hj : j < h) (hjl : h + j < ℓ) (a : _),
      a ∈ treeLeaves (kruskalSidePrefix hℓ hc hb hq hk hRow Rmm (1 : Fin 2) j hj) →
      ∃ s' : Fin ℓ, h ≤ s'.1 ∧ s'.1 ≤ h + j ∧
        (a = Sum.inr s' ∨ ∃ e : KruskalInnerMode k tb, a = Sum.inl (.inl (.inr (s', e)))) := by
    intro j hj hjl a
    induction j with
    | zero =>
      intro h0; dsimp only [kruskalSidePrefix, kruskalSlotTree] at h0
      rw [dite_eq_left hjl] at h0
      rcases (mem_treeLeaves_kruskalSockTree hℓ hc hb hq hk hRow Rmm ⟨h, hjl⟩ a).mp h0 with
          ⟨e, rfl⟩ | rfl
      · exact ⟨⟨h, hjl⟩, le_rfl, le_rfl, Or.inr ⟨e, rfl⟩⟩
      · exact ⟨⟨h, hjl⟩, le_rfl, le_rfl, Or.inl rfl⟩
    | succ j ihj =>
      intro hj1; dsimp only [kruskalSidePrefix] at hj1
      rw [treeLeaves_node, List.mem_append] at hj1
      rcases hj1 with hL | hR
      · rcases ihj (by omega) (by omega) hL with ⟨s', hs1, hs2, h⟩
        exact ⟨s', hs1, by omega, h⟩
      · dsimp only [kruskalSlotTree] at hR; rw [dite_eq_left hjl] at hR
        rcases (mem_treeLeaves_kruskalSockTree hℓ hc hb hq hk hRow Rmm ⟨h + (j + 1), hjl⟩ a).mp hR
          with ⟨e, rfl⟩ | rfl
        · exact ⟨⟨h + (j + 1), hjl⟩, by dsimp only; omega, le_rfl, Or.inr ⟨e, rfl⟩⟩
        · exact ⟨⟨h + (j + 1), hjl⟩, by dsimp only; omega, le_rfl, Or.inl rfl⟩
  have hgen : ∀ (m : ℕ) (hm : m < h),
      (treeLeaves (kruskalSidePrefix hℓ hc hb hq hk hRow Rmm (1 : Fin 2) m hm)).Nodup := by
    intro m hm
    induction m with
    | zero =>
      dsimp only [kruskalSidePrefix, kruskalSlotTree]
      by_cases h0 : h + 0 < ℓ
      · rw [dite_eq_left h0]; exact hsock_nd ⟨h + 0, h0⟩
      · rw [dite_eq_right h0]; exact List.nodup_singleton _
    | succ m ih =>
      dsimp only [kruskalSidePrefix]
      rw [treeLeaves_node, List.nodup_append]
      have hnd_slot :
          (treeLeaves (kruskalSlotTree hℓ hc hb hq hk hRow Rmm (1 : Fin 2) ⟨m + 1, hm⟩)).Nodup := by
        dsimp only [kruskalSlotTree]
        by_cases h1 : h + (m + 1) < ℓ
        · rw [dite_eq_left h1]; exact hsock_nd ⟨h + (m + 1), h1⟩
        · rw [dite_eq_right h1]; exact List.nodup_singleton _
      refine ⟨ih (by omega), hnd_slot, fun a ha b hb_mem heq => ?_⟩
      subst heq
      have ha' := hle m (by omega) (by omega) a ha
      dsimp only [kruskalSlotTree] at hb_mem
      by_cases h1 : h + (m + 1) < ℓ
      · rw [dite_eq_left h1] at hb_mem
        have hb' := (mem_treeLeaves_kruskalSockTree hℓ hc hb hq hk hRow Rmm
          ⟨h + (m + 1), h1⟩ a).mp hb_mem
        rcases ha' with ⟨s, _, hs2, rfl | ⟨e₁, rfl⟩⟩ <;> rcases hb' with ⟨e₂, hEq⟩ | hEq
        · cases hEq
        · have := congrArg Fin.val (Sum.inr.inj hEq); dsimp only at this; omega
        · have := congrArg Fin.val
            (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj hEq)))).1
          dsimp only at this; omega
        · cases hEq
      · rw [dite_eq_right h1] at hb_mem
        have hEq : a = Sum.inl (.inr ⟨by omega⟩) := List.mem_singleton.mp hb_mem
        rcases ha' with ⟨s, _, _, rfl | ⟨e₁, rfl⟩⟩
        · cases hEq
        · cases Sum.inl.inj hEq
  exact hgen (h - 1) (by omega)

end Papers.toc_v018a016
