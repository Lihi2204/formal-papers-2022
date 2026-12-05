/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ganian, Thekla Hamm, Viktoriia
   Korchemna, Karolina Okrasa, Kirill Simonov, "The Fine-Grained Complexity of Graph
   Homomorphism Parameterized by Clique-Width", arXiv:2210.06845,
   https://arxiv.org/abs/2210.06845, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.66. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06845.ReductionLayout

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.2 Forward and Backward Equivalence (`claim:equiv-forward`, `claim:equiv-backward`)

This module proves the correctness of the Section 5.2 reduction `RedSetup.qcspToHomExt`
(`main-homocliquewidth.tex:767-819`) of Ganian, Hamm, Korchemna, Okrasa, and Simonov
(`arXiv:2210.06845`):

* **`RedSetup.claim_equiv_forward`** (`\label{claim:equiv-forward}`): every satisfiable $q$-CSP-$B$
  instance $\varphi$ maps to a yes-instance of $\textsc{HomExt}(H)$.
* **`RedSetup.claim_equiv_backward`** (`\label{claim:equiv-backward}`): every yes-instance
  $(G_\varphi, h')$ of $\textsc{HomExt}(H)$ yields a satisfying assignment for $\varphi$ via $(O1)$,
  $(S1)$, `obs_sh_reverse`, and a clean length-$m$ window among the $n|V(H_i)| + 1$ blocks.
-/

public section

open Cslib.Complexity Cslib.Logic.PL Function PaperLib PaperLib.Computability
open PaperLib.SimpleGraph Set

namespace Papers.arxiv_2210_06845

namespace RedSetup

section Equivalence

variable {V : Type} {H : _root_.SimpleGraph V}
  {F : SymmFactorization (ofSimpleGraph H)} {i : Fin F.m} {q : ℕ}
  (S : RedSetup F i q)

/-- Nonemptiness of $S_{H_i}(A)$ for every $A \in \mathcal{S}(H_i)$. -/
private lemma nonempty_sigSet_of_mem_signatureSets {A : Set (F.Carrier i)}
    (hA : A ∈ SignatureSets S.Hi) : (sigSet S.Hi A).Nonempty := by
  obtain ⟨_, T, ⟨t₀, ht₀⟩, rfl⟩ := hA
  exact ⟨t₀, (obs_st_mst S.Hi T T).2 ht₀⟩

private lemma tupleEntry_idxOf_map_clauseVars (γ : ℕ → Fin S.B)
    (c : Constraint (List (List ℕ)) ℕ) {k s : ℕ}
    (hmem : ((clauseVars c).map fun x ↦ (γ x).1) ∈ satTuples S.B c)
    (hk : k = (satTuples S.B c).idxOf ((clauseVars c).map fun x ↦ (γ x).1))
    (hs : s < (clauseVars c).length) :
    S.tupleEntry c k s = γ ((clauseVars c).getD s 0) := by
  have hlt_idx := List.idxOf_lt_length_iff.mpr hmem
  have hget_tup : (satTuples S.B c).getD k [] = (clauseVars c).map fun x ↦ (γ x).1 := by
    rw [hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_idx,
      Option.getD_some, List.getElem_idxOf hlt_idx]
  have hget_s : ((clauseVars c).map fun x ↦ (γ x).1).getD s 0 =
      (γ ((clauseVars c).getD s 0)).1 := by
    simp [List.getD_eq_getElem?_getD, hs]
  apply Fin.ext
  rw [S.tupleEntry_val, hget_tup, hget_s, Nat.mod_eq_of_lt (γ _).isLt]

/-! ### 1. Forward Equivalence (`claim:equiv-forward`) -/

private noncomputable def branchBodyAux {m : ℕ}
    (pOf : Fin m → Fin (S.B ^ q + 1))
    (valV valU : ∀ r : Fin m, Fin q → Fin (pOf r).1 → Fin S.rI → F.Carrier i)
    (hImpV : ∀ r : Fin m, Fin q → Fin (pOf r).1 → ∀ d : Fin S.rI, (S.impV d).graph →g H)
    (hImpU : ∀ r : Fin m, Fin q → Fin (pOf r).1 → ∀ d : Fin S.rI, (S.impU d).graph →g H)
    (r : Fin m) (s : Fin q) (kFin : Fin (pOf r).1) (d : Fin S.rI) (rem : ℕ) : V :=
  if rem = 0 then
    unsplitFactor F i (valV r s kFin d) S.w
  else if rem = 1 then
    unsplitFactor F i (valU r s kFin d) S.w'
  else if hiv : rem - 2 < S.nIntV d then
    hImpV r s kFin d (S.eIntV d ⟨rem - 2, hiv⟩).1
  else if hiu : rem ≥ 2 + S.maxIntV ∧ rem - 2 - S.maxIntV < S.nIntU d then
    hImpU r s kFin d (S.eIntU d ⟨rem - 2 - S.maxIntV, hiu.2⟩).1
  else S.v₀

private noncomputable def gAtAux {m : ℕ} (hm_pos : 0 < m)
    (pOf : Fin m → Fin (S.B ^ q + 1))
    (hOr : ∀ r : Fin m, (S.orGad (pOf r)).graph →g H)
    (valV valU : ∀ r : Fin m, Fin q → Fin (pOf r).1 → Fin S.rI → F.Carrier i)
    (hImpV : ∀ r : Fin m, Fin q → Fin (pOf r).1 → ∀ d : Fin S.rI, (S.impV d).graph →g H)
    (hImpU : ∀ r : Fin m, Fin q → Fin (pOf r).1 → ∀ d : Fin S.rI, (S.impU d).graph →g H)
    (j off : ℕ) : V :=
  let r : Fin m := ⟨j % m, Nat.mod_lt j hm_pos⟩
  if hor : off < S.nOr (pOf r) then
    hOr r (S.eOr (pOf r) ⟨off, hor⟩)
  else if _ : S.maxOr ≤ off then
    let rel := off - S.maxOr
    let tNat := rel / S.blockCap
    let rem := rel % S.blockCap
    if ht : tNat < S.numTriples then
      let skd := S.decodeTriple ⟨tNat, ht⟩
      if hkp : skd.2.1.1 < (pOf r).1 then
        S.branchBodyAux pOf valV valU hImpV hImpU r skd.1 ⟨skd.2.1.1, hkp⟩ skd.2.2 rem
      else S.v₀
    else S.v₀
  else S.v₀

private noncomputable def gFunAux {m : ℕ} (hm_pos : 0 < m)
    (pOf : Fin m → Fin (S.B ^ q + 1))
    (hOr : ∀ r : Fin m, (S.orGad (pOf r)).graph →g H)
    (valV valU : ∀ r : Fin m, Fin q → Fin (pOf r).1 → Fin S.rI → F.Carrier i)
    (hImpV : ∀ r : Fin m, Fin q → Fin (pOf r).1 → ∀ d : Fin S.rI, (S.impV d).graph →g H)
    (hImpU : ∀ r : Fin m, Fin q → Fin (pOf r).1 → ∀ d : Fin S.rI, (S.impU d).graph →g H)
    (v : ℕ) : V :=
  S.gAtAux hm_pos pOf hOr valV valU hImpV hImpU (v / S.stride) (v % S.stride)

private lemma gFunAux_triple {m : ℕ} (hm_pos : 0 < m)
    (pOf : Fin m → Fin (S.B ^ q + 1))
    (hOr : ∀ r : Fin m, (S.orGad (pOf r)).graph →g H)
    (valV valU : ∀ r : Fin m, Fin q → Fin (pOf r).1 → Fin S.rI → F.Carrier i)
    (hImpV : ∀ r : Fin m, Fin q → Fin (pOf r).1 → ∀ d : Fin S.rI, (S.impV d).graph →g H)
    (hImpU : ∀ r : Fin m, Fin q → Fin (pOf r).1 → ∀ d : Fin S.rI, (S.impU d).graph →g H)
    (j off rem : ℕ) (s : Fin q) (k : Fin (S.B ^ q)) (d : Fin S.rI)
    (hkp : k.1 < (pOf ⟨j % m, Nat.mod_lt j hm_pos⟩).1)
    (hoff_lt : off < S.stride) (hge_or : S.maxOr ≤ off)
    (hdiv_t : (off - S.maxOr) / S.blockCap = (S.tripleIdx s k d).1)
    (hmod_t : (off - S.maxOr) % S.blockCap = rem) :
    S.gFunAux hm_pos pOf hOr valV valU hImpV hImpU (j * S.stride + off) =
      S.branchBodyAux pOf valV valU hImpV hImpU
        ⟨j % m, Nat.mod_lt j hm_pos⟩ s ⟨k.1, hkp⟩ d rem := by
  have hstr_pos := S.stride_pos
  have hj_div : (j * S.stride + off) / S.stride = j := by
    rw [mul_comm j _, Nat.mul_add_div hstr_pos, Nat.div_eq_of_lt hoff_lt, add_zero]
  have hj_mod : (j * S.stride + off) % S.stride = off := by
    rw [mul_comm j _, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff_lt]
  unfold gFunAux
  rw [hj_div, hj_mod]
  have hnot_or : ¬ off < S.nOr (pOf ⟨j % m, Nat.mod_lt j hm_pos⟩) :=
    not_lt.mpr ((S.nOr_lt_maxOr _).le.trans hge_or)
  unfold gAtAux
  dsimp only
  rw [dite_eq_right hnot_or, dite_eq_left hge_or, hdiv_t, hmod_t,
    dite_eq_left (S.tripleIdx s k d).isLt, S.decodeTriple_tripleIdx s k d]
  dsimp only
  rw [dite_eq_left hkp]

private lemma gFunAux_or {m : ℕ} (hm_pos : 0 < m)
    (pOf : Fin m → Fin (S.B ^ q + 1))
    (hOr : ∀ r : Fin m, (S.orGad (pOf r)).graph →g H)
    (valV valU : ∀ r : Fin m, Fin q → Fin (pOf r).1 → Fin S.rI → F.Carrier i)
    (hImpV : ∀ r : Fin m, Fin q → Fin (pOf r).1 → ∀ d : Fin S.rI, (S.impV d).graph →g H)
    (hImpU : ∀ r : Fin m, Fin q → Fin (pOf r).1 → ∀ d : Fin S.rI, (S.impU d).graph →g H)
    (j : ℕ) (u : Fin (S.nOr (pOf ⟨j % m, Nat.mod_lt j hm_pos⟩))) :
    S.gFunAux hm_pos pOf hOr valV valU hImpV hImpU (j * S.stride + u.1) =
      hOr ⟨j % m, Nat.mod_lt j hm_pos⟩ (S.eOr (pOf ⟨j % m, Nat.mod_lt j hm_pos⟩) u) := by
  have hstr_pos := S.stride_pos
  have hu_str : u.1 < S.stride :=
    lt_trans u.isLt ((S.nOr_lt_maxOr _).trans_le (Nat.le_add_right _ _))
  have hj_div : (j * S.stride + u.1) / S.stride = j := by
    rw [mul_comm j _, Nat.mul_add_div hstr_pos, Nat.div_eq_of_lt hu_str, add_zero]
  have hj_mod : (j * S.stride + u.1) % S.stride = u.1 := by
    rw [mul_comm j _, Nat.mul_add_mod, Nat.mod_eq_of_lt hu_str]
  unfold gFunAux
  rw [hj_div, hj_mod]
  unfold gAtAux
  dsimp only
  rw [dite_eq_left u.isLt]

private lemma gFunAux_impV {m : ℕ} (hm_pos : 0 < m)
    (pOf : Fin m → Fin (S.B ^ q + 1))
    (hOr : ∀ r : Fin m, (S.orGad (pOf r)).graph →g H)
    (valV valU : ∀ r : Fin m, Fin q → Fin (pOf r).1 → Fin S.rI → F.Carrier i)
    (hImpV : ∀ r : Fin m, Fin q → Fin (pOf r).1 → ∀ d : Fin S.rI, (S.impV d).graph →g H)
    (hImpU : ∀ r : Fin m, Fin q → Fin (pOf r).1 → ∀ d : Fin S.rI, (S.impU d).graph →g H)
    (hpV : ∀ (r : Fin m) (s : Fin q) (k : Fin (pOf r).1) (d : Fin S.rI),
      hImpV r s k d (S.impV d).p = hOr r ((S.orGad (pOf r)).rEmb k))
    (hqV : ∀ (r : Fin m) (s : Fin q) (k : Fin (pOf r).1) (d : Fin S.rI),
      hImpV r s k d (S.impV d).q = unsplitFactor F i (valV r s k d) S.w)
    (j : ℕ) (s : Fin q) (k : Fin (S.B ^ q)) (d : Fin S.rI)
    (hkp : k.1 < (pOf ⟨j % m, Nat.mod_lt j hm_pos⟩).1) (v : (S.impV d).Vertex) :
    S.gFunAux hm_pos pOf hOr valV valU hImpV hImpU
      (S.embedImpV j (pOf ⟨j % m, Nat.mod_lt j hm_pos⟩) ⟨k.1, hkp⟩ (S.tripleIdx s k d) d v) =
      hImpV ⟨j % m, Nat.mod_lt j hm_pos⟩ s ⟨k.1, hkp⟩ d v := by
  let r : Fin m := ⟨j % m, Nat.mod_lt j hm_pos⟩
  let t := S.tripleIdx s k d
  by_cases hp : v = (S.impV d).p
  · subst hp
    rw [S.embedImpV_p, S.rVert_apply, S.gFunAux_or hm_pos pOf hOr valV valU hImpV hImpU j,
      Equiv.apply_symm_apply, ← hpV r s ⟨k.1, hkp⟩ d]
  · by_cases hq : v = (S.impV d).q
    · subst hq
      obtain ⟨hge_or, hdiv_t, hmod_t⟩ := S.vOff_decode t
      rw [S.embedImpV_q, S.gFunAux_triple hm_pos pOf hOr valV valU hImpV hImpU j (S.vOff t) 0
        s k d hkp (S.vOff_lt_stride t) hge_or hdiv_t hmod_t]
      unfold branchBodyAux
      rw [ite_eq_left rfl, ← hqV r s ⟨k.1, hkp⟩ d]
    · rw [S.embedImpV_of_ne j _ _ t d hp hq]
      set u := (S.eIntV d).symm ⟨v, hp, hq⟩
      have hu_max : u.1 < S.maxIntV := lt_trans u.isLt (S.nIntV_lt_maxIntV d)
      obtain ⟨hge_or, hdiv_t, hmod_t⟩ := S.intVOff_decode t hu_max
      have h2sub : 2 + u.1 - 2 = u.1 := by omega
      have hiv_ok : 2 + u.1 - 2 < S.nIntV d := h2sub.symm ▸ u.isLt
      rw [S.gFunAux_triple hm_pos pOf hOr valV valU hImpV hImpU j (S.intVOff t u.1) (2 + u.1)
        s k d hkp (S.intVOff_lt_stride t hu_max) hge_or hdiv_t hmod_t]
      unfold branchBodyAux
      rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left hiv_ok]
      have heq_u : (⟨2 + u.1 - 2, hiv_ok⟩ : Fin (S.nIntV d)) = u := Fin.ext h2sub
      rw [heq_u, Equiv.apply_symm_apply]

private lemma gFunAux_impU {m : ℕ} (hm_pos : 0 < m)
    (pOf : Fin m → Fin (S.B ^ q + 1))
    (hOr : ∀ r : Fin m, (S.orGad (pOf r)).graph →g H)
    (valV valU : ∀ r : Fin m, Fin q → Fin (pOf r).1 → Fin S.rI → F.Carrier i)
    (hImpV : ∀ r : Fin m, Fin q → Fin (pOf r).1 → ∀ d : Fin S.rI, (S.impV d).graph →g H)
    (hImpU : ∀ r : Fin m, Fin q → Fin (pOf r).1 → ∀ d : Fin S.rI, (S.impU d).graph →g H)
    (hpU : ∀ (r : Fin m) (s : Fin q) (k : Fin (pOf r).1) (d : Fin S.rI),
      hImpU r s k d (S.impU d).p = hOr r ((S.orGad (pOf r)).rEmb k))
    (hqU : ∀ (r : Fin m) (s : Fin q) (k : Fin (pOf r).1) (d : Fin S.rI),
      hImpU r s k d (S.impU d).q = unsplitFactor F i (valU r s k d) S.w')
    (j : ℕ) (s : Fin q) (k : Fin (S.B ^ q)) (d : Fin S.rI)
    (hkp : k.1 < (pOf ⟨j % m, Nat.mod_lt j hm_pos⟩).1) (v : (S.impU d).Vertex) :
    S.gFunAux hm_pos pOf hOr valV valU hImpV hImpU
      (S.embedImpU j (pOf ⟨j % m, Nat.mod_lt j hm_pos⟩) ⟨k.1, hkp⟩ (S.tripleIdx s k d) d v) =
      hImpU ⟨j % m, Nat.mod_lt j hm_pos⟩ s ⟨k.1, hkp⟩ d v := by
  let r : Fin m := ⟨j % m, Nat.mod_lt j hm_pos⟩
  let t := S.tripleIdx s k d
  by_cases hp : v = (S.impU d).p
  · subst hp
    rw [S.embedImpU_p, S.rVert_apply, S.gFunAux_or hm_pos pOf hOr valV valU hImpV hImpU j,
      Equiv.apply_symm_apply, ← hpU r s ⟨k.1, hkp⟩ d]
  · by_cases hq : v = (S.impU d).q
    · subst hq
      obtain ⟨hge_or, hdiv_t, hmod_t⟩ := S.uOff_decode t
      rw [S.embedImpU_q, S.gFunAux_triple hm_pos pOf hOr valV valU hImpV hImpU j (S.uOff t) 1
        s k d hkp (S.uOff_lt_stride t) hge_or hdiv_t hmod_t]
      unfold branchBodyAux
      rw [ite_eq_right (by omega), ite_eq_left rfl, ← hqU r s ⟨k.1, hkp⟩ d]
    · rw [S.embedImpU_of_ne j _ _ t d hp hq]
      set u := (S.eIntU d).symm ⟨v, hp, hq⟩
      have hu_max : u.1 < S.maxIntU := lt_trans u.isLt (S.nIntU_lt_maxIntU d)
      obtain ⟨hge_or, hdiv_t, hmod_t⟩ := S.intUOff_decode t hu_max
      have hnot_iv : ¬ 2 + S.maxIntV + u.1 - 2 < S.nIntV d := by
        have := S.nIntV_lt_maxIntV d; omega
      have h2sub : 2 + S.maxIntV + u.1 - 2 - S.maxIntV = u.1 := by omega
      have hiu_ok : 2 + S.maxIntV + u.1 ≥ 2 + S.maxIntV ∧
          2 + S.maxIntV + u.1 - 2 - S.maxIntV < S.nIntU d :=
        ⟨by omega, h2sub.symm ▸ u.isLt⟩
      rw [S.gFunAux_triple hm_pos pOf hOr valV valU hImpV hImpU j (S.intUOff t u.1)
        (2 + S.maxIntV + u.1) s k d hkp (S.intUOff_lt_stride t hu_max) hge_or hdiv_t hmod_t]
      unfold branchBodyAux
      rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right hnot_iv,
        dite_eq_left hiu_ok]
      have heq_u : (⟨2 + S.maxIntV + u.1 - 2 - S.maxIntV, hiu_ok.2⟩ : Fin (S.nIntU d)) = u :=
        Fin.ext h2sub
      rw [heq_u, Equiv.apply_symm_apply]

private lemma iterEdges_mem_adj (c : Constraint (List (List ℕ)) ℕ) (j : ℕ) (gFun : ℕ → V)
    (hOr_c : (S.orGad (S.pFinOf c)).graph →g H)
    (hImpV_c : ∀ (_ : Fin q) (_ : Fin (S.pFinOf c).1) (d : Fin S.rI), (S.impV d).graph →g H)
    (hImpU_c : ∀ (_ : Fin q) (_ : Fin (S.pFinOf c).1) (d : Fin S.rI), (S.impU d).graph →g H)
    (hg_or : ∀ u : Fin (S.nOr (S.pFinOf c)),
      gFun (j * S.stride + u.1) = hOr_c (S.eOr (S.pFinOf c) u))
    (hg_impV : ∀ (s : Fin q) (k : Fin (S.B ^ q)) (d : Fin S.rI)
      (hkp : k.1 < (S.pFinOf c).1) (v : (S.impV d).Vertex),
      gFun (S.embedImpV j (S.pFinOf c) ⟨k.1, hkp⟩ (S.tripleIdx s k d) d v) =
        hImpV_c s ⟨k.1, hkp⟩ d v)
    (hg_impU : ∀ (s : Fin q) (k : Fin (S.B ^ q)) (d : Fin S.rI)
      (hkp : k.1 < (S.pFinOf c).1) (v : (S.impU d).Vertex),
      gFun (S.embedImpU j (S.pFinOf c) ⟨k.1, hkp⟩ (S.tripleIdx s k d) d v) =
        hImpU_c s ⟨k.1, hkp⟩ d v)
    {u v : ℕ} (hj_mem : (u, v) ∈ S.iterEdges c j) : H.Adj (gFun u) (gFun v) := by
  rw [S.mem_iterEdges_iff] at hj_mem
  rcases hj_mem with ⟨u₁, u₂, hadj, rfl, rfl⟩ |
      ⟨s, k, d, hkp, ⟨_, x, y, hadj, rfl, rfl⟩ | ⟨_, x, y, hadj, rfl, rfl⟩⟩
  · rw [hg_or u₁, hg_or u₂]
    exact hOr_c.map_adj hadj
  · rw [hg_impV s k d hkp x, hg_impV s k d hkp y]
    exact (hImpV_c s ⟨k.1, hkp⟩ d).map_adj hadj
  · rw [hg_impU s k d hkp x, hg_impU s k d hkp y]
    exact (hImpU_c s ⟨k.1, hkp⟩ d).map_adj hadj

private lemma iterPre_mem_eq (c : Constraint (List (List ℕ)) ℕ) (j : ℕ) (gFun : ℕ → V)
    (hOr_c : (S.orGad (S.pFinOf c)).graph →g H)
    (hImpV_c : ∀ (_ : Fin q) (_ : Fin (S.pFinOf c).1) (d : Fin S.rI), (S.impV d).graph →g H)
    (hImpU_c : ∀ (_ : Fin q) (_ : Fin (S.pFinOf c).1) (d : Fin S.rI), (S.impU d).graph →g H)
    (hextOr_c : ∀ u col, (S.orGad (S.pFinOf c)).precolor u = some col → hOr_c u = col)
    (hextImpV_c : ∀ (s : Fin q) (k : Fin (S.pFinOf c).1) (d : Fin S.rI) u col,
      (S.impV d).precolor u = some col → hImpV_c s k d u = col)
    (hextImpU_c : ∀ (s : Fin q) (k : Fin (S.pFinOf c).1) (d : Fin S.rI) u col,
      (S.impU d).precolor u = some col → hImpU_c s k d u = col)
    (hg_or : ∀ u : Fin (S.nOr (S.pFinOf c)),
      gFun (j * S.stride + u.1) = hOr_c (S.eOr (S.pFinOf c) u))
    (hg_impV : ∀ (s : Fin q) (k : Fin (S.B ^ q)) (d : Fin S.rI)
      (hkp : k.1 < (S.pFinOf c).1) (v : (S.impV d).Vertex),
      gFun (S.embedImpV j (S.pFinOf c) ⟨k.1, hkp⟩ (S.tripleIdx s k d) d v) =
        hImpV_c s ⟨k.1, hkp⟩ d v)
    (hg_impU : ∀ (s : Fin q) (k : Fin (S.B ^ q)) (d : Fin S.rI)
      (hkp : k.1 < (S.pFinOf c).1) (v : (S.impU d).Vertex),
      gFun (S.embedImpU j (S.pFinOf c) ⟨k.1, hkp⟩ (S.tripleIdx s k d) d v) =
        hImpU_c s ⟨k.1, hkp⟩ d v)
    {v : ℕ} {col : V} (hj_pre : (v, col) ∈ S.iterPre c j) : gFun v = col := by
  rw [S.mem_iterPre_iff] at hj_pre
  rcases hj_pre with ⟨u, hpre_u, rfl⟩ |
      ⟨s, k, d, hkp, ⟨_, u, hpre_u, rfl⟩ | ⟨_, u, hpre_u, rfl⟩⟩
  · rw [hg_or u]
    exact hextOr_c _ _ hpre_u
  · have hne := (S.eIntV d u).2
    have hemb : S.embedImpV j (S.pFinOf c) ⟨k.1, hkp⟩
        (S.tripleIdx s k d) d (S.eIntV d u).1 =
        j * S.stride + S.intVOff (S.tripleIdx s k d) u.1 := by
      rw [S.embedImpV_of_ne _ _ _ _ _ hne.1 hne.2, Equiv.symm_apply_apply]
    rw [← hemb, hg_impV s k d hkp]
    exact hextImpV_c s ⟨k.1, hkp⟩ d _ _ hpre_u
  · have hne := (S.eIntU d u).2
    have hemb : S.embedImpU j (S.pFinOf c) ⟨k.1, hkp⟩
        (S.tripleIdx s k d) d (S.eIntU d u).1 =
        j * S.stride + S.intUOff (S.tripleIdx s k d) u.1 := by
      rw [S.embedImpU_of_ne _ _ _ _ _ hne.1 hne.2, Equiv.symm_apply_apply]
    rw [← hemb, hg_impU s k d hkp]
    exact hextImpU_c s ⟨k.1, hkp⟩ d _ _ hpre_u

private lemma buildMainHomExt_mem_of_sat {φ' : CSP (List (List ℕ)) ℕ}
    (hm_pos : 0 < φ'.length)
    (hall_len' : ∀ c ∈ φ', c.scope.length ≤ q)
    (γ : ℕ → Fin S.B)
    (hds_mem : ∀ c ∈ φ', ((clauseVars c).map fun x ↦ (γ x).1) ∈ satTuples S.B c) :
    S.buildMainHomExt φ' ∈ HomExtProblem H := by
  classical
  let dsOf (c : Constraint (List (List ℕ)) ℕ) : List ℕ :=
    (clauseVars c).map fun x ↦ (γ x).1
  let m := φ'.length
  have hm_lt : ∀ j : ℕ, j % m < φ'.length := fun j ↦ Nat.mod_lt j hm_pos
  have hc_at : ∀ j : ℕ, φ'.getD (j % m) ⟨[], []⟩ = φ'[j % m]'(hm_lt j) := fun j ↦ by
    simp [List.getD_eq_getElem?_getD, hm_lt j]
  choose sWit hsWit using fun x : ℕ ↦ (S.sigEquiv (γ x)).2.1
  choose tWit htWit using fun x : ℕ ↦
    S.nonempty_sigSet_of_mem_signatureSets (S.sigEquiv (γ x)).2
  have hp_bounds : ∀ r : Fin m,
      1 ≤ (satTuples S.B φ'[r.1]).length ∧ (satTuples S.B φ'[r.1]).length ≤ S.B ^ q := by
    intro r
    have hc_mem : φ'[r.1] ∈ φ' := List.getElem_mem r.isLt
    exact ⟨List.length_pos_of_mem (hds_mem _ hc_mem),
      length_satTuples_le (by have := S.hB; omega) (hall_len' _ hc_mem)⟩
  have hpFin_eq : ∀ r : Fin m, (S.pFinOf φ'[r.1]).1 = (satTuples S.B φ'[r.1]).length :=
    fun r ↦ Nat.min_eq_left (hp_bounds r).2
  let kSel (r : Fin m) : Fin (S.pFinOf φ'[r.1]).1 :=
    ⟨(satTuples S.B φ'[r.1]).idxOf (dsOf φ'[r.1]), by
      rw [hpFin_eq r]
      exact List.idxOf_lt_length_iff.mpr (hds_mem _ (List.getElem_mem r.isLt))⟩
  have hrEmb_mem : ∀ r : Fin m,
      (S.orGad (S.pFinOf φ'[r.1])).rEmb (kSel r) ∈ (S.orGad (S.pFinOf φ'[r.1])).R :=
    fun r ↦ (S.orGad (S.pFinOf φ'[r.1])).range_rEmb ▸ mem_range_self (kSel r)
  choose hOr hextOr haOr hbcOr using fun r : Fin m ↦
    (S.orGad (S.pFinOf φ'[r.1])).cond_o2 _ (hrEmb_mem r)
  let rCoord (r : Fin m) (k : Fin (S.pFinOf φ'[r.1]).1) : F.Carrier i :=
    factorCoord F i (hOr r ((S.orGad (S.pFinOf φ'[r.1])).rEmb k))
  have hrCoord_unsplit : ∀ (r : Fin m) (k : Fin (S.pFinOf φ'[r.1]).1),
      hOr r ((S.orGad (S.pFinOf φ'[r.1])).rEmb k) = unsplitFactor F i (rCoord r k) S.w := by
    intro r k
    by_cases hk : k = kSel r
    · subst hk
      dsimp only [rCoord]
      rw [haOr r, factorCoord_unsplitFactor]
    · have hne : (S.orGad (S.pFinOf φ'[r.1])).rEmb k ≠
          (S.orGad (S.pFinOf φ'[r.1])).rEmb (kSel r) :=
        (S.orGad (S.pFinOf φ'[r.1])).rEmb.injective.ne hk
      have hmem : (S.orGad (S.pFinOf φ'[r.1])).rEmb k ∈ (S.orGad (S.pFinOf φ'[r.1])).R :=
        (S.orGad (S.pFinOf φ'[r.1])).range_rEmb ▸ mem_range_self k
      rcases hbcOr r _ hmem hne with hb | hc
      · dsimp only [rCoord]; rw [hb, factorCoord_unsplitFactor]
      · dsimp only [rCoord]; rw [hc, factorCoord_unsplitFactor]
  have hrCoord_eq_a_iff : ∀ (r : Fin m) (k : Fin (S.pFinOf φ'[r.1]).1),
      rCoord r k = S.a ↔ k = kSel r := by
    intro r k
    constructor
    · intro ha_eq
      by_contra hk
      have hne := (S.orGad (S.pFinOf φ'[r.1])).rEmb.injective.ne hk
      have hmem : (S.orGad (S.pFinOf φ'[r.1])).rEmb k ∈ (S.orGad (S.pFinOf φ'[r.1])).R :=
        (S.orGad (S.pFinOf φ'[r.1])).range_rEmb ▸ mem_range_self k
      rcases hbcOr r _ hmem hne with hb | hc
      · dsimp only [rCoord] at ha_eq
        rw [hb, factorCoord_unsplitFactor] at ha_eq
        exact S.hab ha_eq.symm
      · dsimp only [rCoord] at ha_eq
        rw [hc, factorCoord_unsplitFactor] at ha_eq
        exact S.hac ha_eq.symm
    · rintro rfl
      dsimp only [rCoord]
      rw [haOr r, factorCoord_unsplitFactor]
  let valV (r : Fin m) (s : Fin q) (k : Fin (S.pFinOf φ'[r.1]).1) (d : Fin S.rI) :
      F.Carrier i :=
    if k = kSel r then S.eI d else sWit ((clauseVars φ'[r.1]).getD s.1 0)
  let valU (r : Fin m) (s : Fin q) (k : Fin (S.pFinOf φ'[r.1]).1) (d : Fin S.rI) :
      F.Carrier i :=
    if k = kSel r then S.eI d else tWit ((clauseVars φ'[r.1]).getD s.1 0)
  have hpairV : ∀ (r : Fin m) (s : Fin q) (k : Fin (S.pFinOf φ'[r.1]).1) (d : Fin S.rI),
      (rCoord r k, valV r s k d) ∈ implicationSet S.a (S.eI d) := by
    intro r s k d
    rw [mem_implicationSet_iff]
    intro ha
    have hk := (hrCoord_eq_a_iff r k).mp ha
    subst hk; dsimp only [valV]; exact ite_eq_left rfl
  have hpairU : ∀ (r : Fin m) (s : Fin q) (k : Fin (S.pFinOf φ'[r.1]).1) (d : Fin S.rI),
      (rCoord r k, valU r s k d) ∈ implicationSet S.a (S.eI d) := by
    intro r s k d
    rw [mem_implicationSet_iff]
    intro ha
    have hk := (hrCoord_eq_a_iff r k).mp ha
    subst hk; dsimp only [valU]; exact ite_eq_left rfl
  choose hImpV hextImpV hpImpV hqImpV using fun (r : Fin m) (s : Fin q)
      (k : Fin (S.pFinOf φ'[r.1]).1) (d : Fin S.rI) ↦
    (S.impV d).cond_s2 (rCoord r k) (valV r s k d) (hpairV r s k d)
  choose hImpU hextImpU hpImpU hqImpU using fun (r : Fin m) (s : Fin q)
      (k : Fin (S.pFinOf φ'[r.1]).1) (d : Fin S.rI) ↦
    (S.impU d).cond_s2 (rCoord r k) (valU r s k d) (hpairU r s k d)
  let pOf (r : Fin m) : Fin (S.B ^ q + 1) := S.pFinOf φ'[r.1]
  let gFun : ℕ → V := S.gFunAux hm_pos pOf hOr valV valU hImpV hImpU
  have hg_or : ∀ (j : ℕ) (u : Fin (S.nOr (S.pFinOf (φ'[j % m]'(hm_lt j))))),
      gFun (j * S.stride + u.1) = hOr ⟨j % m, Nat.mod_lt j hm_pos⟩
        (S.eOr (S.pFinOf (φ'[j % m]'(hm_lt j))) u) :=
    S.gFunAux_or hm_pos pOf hOr valV valU hImpV hImpU
  have hg_impV : ∀ (j : ℕ) (s : Fin q) (k : Fin (S.B ^ q)) (d : Fin S.rI)
      (hkp : k.1 < (S.pFinOf (φ'[j % m]'(hm_lt j))).1) (v : (S.impV d).Vertex),
      gFun (S.embedImpV j (S.pFinOf (φ'[j % m]'(hm_lt j))) ⟨k.1, hkp⟩
        (S.tripleIdx s k d) d v) =
        hImpV ⟨j % m, Nat.mod_lt j hm_pos⟩ s ⟨k.1, hkp⟩ d v :=
    S.gFunAux_impV hm_pos pOf hOr valV valU hImpV hImpU
      (fun r s k d ↦ (hpImpV r s k d).trans (hrCoord_unsplit r k).symm)
      hqImpV
  have hg_impU : ∀ (j : ℕ) (s : Fin q) (k : Fin (S.B ^ q)) (d : Fin S.rI)
      (hkp : k.1 < (S.pFinOf (φ'[j % m]'(hm_lt j))).1) (v : (S.impU d).Vertex),
      gFun (S.embedImpU j (S.pFinOf (φ'[j % m]'(hm_lt j))) ⟨k.1, hkp⟩
        (S.tripleIdx s k d) d v) =
        hImpU ⟨j % m, Nat.mod_lt j hm_pos⟩ s ⟨k.1, hkp⟩ d v :=
    S.gFunAux_impU hm_pos pOf hOr valV valU hImpV hImpU
      (fun r s k d ↦ (hpImpU r s k d).trans (hrCoord_unsplit r k).symm)
      hqImpU
  have hmap_edge : ∀ {u v : ℕ}, (u, v) ∈ (S.buildMainHomExt φ').graph.edges →
      H.Adj (gFun u) (gFun v) := by
    intro u v huv
    rw [S.buildMainHomExt_edges, List.mem_append] at huv
    rcases huv with hintra | hcross
    · rw [List.mem_flatMap] at hintra
      obtain ⟨j, _, hj_mem⟩ := hintra
      rw [hc_at j] at hj_mem
      exact S.iterEdges_mem_adj (φ'[j % m]'(hm_lt j)) j gFun
        (hOr ⟨j % m, hm_lt j⟩) (hImpV ⟨j % m, hm_lt j⟩) (hImpU ⟨j % m, hm_lt j⟩)
        (hg_or j) (hg_impV j) (hg_impU j) hj_mem
    · rw [S.mem_crossEdges_iff] at hcross
      obtain ⟨j₁, _, j₂, _, _, s₁, k₁, d₁, s₂, k₂, d₂, hact1, hact2, hvar_eq, rfl, rfl⟩ :=
        hcross
      have hr1_lt : j₁ % m < m := Nat.mod_lt j₁ hm_pos
      have hr2_lt : j₂ % m < m := Nat.mod_lt j₂ hm_pos
      rw [hc_at j₁] at hact1 hvar_eq
      rw [hc_at j₂] at hact2 hvar_eq
      obtain ⟨hs1_lt, hk1_lt, _, hd1_mem⟩ := (S.activeV_eq_true_iff _ _ _ _).mp hact1
      obtain ⟨hs2_lt, hk2_lt, _, hd2_mem⟩ := (S.activeU_eq_true_iff _ _ _ _).mp hact2
      have hk1_p : k₁.1 < (S.pFinOf (φ'[j₁ % m]'(hm_lt j₁))).1 := by
        rw [hpFin_eq ⟨j₁ % m, hr1_lt⟩]; exact hk1_lt
      have hk2_p : k₂.1 < (S.pFinOf (φ'[j₂ % m]'(hm_lt j₂))).1 := by
        rw [hpFin_eq ⟨j₂ % m, hr2_lt⟩]; exact hk2_lt
      have hg1 : gFun (j₁ * S.stride + S.vOff (S.tripleIdx s₁ k₁ d₁)) =
          unsplitFactor F i (valV ⟨j₁ % m, hr1_lt⟩ s₁ ⟨k₁.1, hk1_p⟩ d₁) S.w := by
        rw [← S.embedImpV_q j₁ (S.pFinOf (φ'[j₁ % m]'(hm_lt j₁))) ⟨k₁.1, hk1_p⟩
            (S.tripleIdx s₁ k₁ d₁) d₁, hg_impV j₁ s₁ k₁ d₁ hk1_p, hqImpV]
      have hg2 : gFun (j₂ * S.stride + S.uOff (S.tripleIdx s₂ k₂ d₂)) =
          unsplitFactor F i (valU ⟨j₂ % m, hr2_lt⟩ s₂ ⟨k₂.1, hk2_p⟩ d₂) S.w' := by
        rw [← S.embedImpU_q j₂ (S.pFinOf (φ'[j₂ % m]'(hm_lt j₂))) ⟨k₂.1, hk2_p⟩
            (S.tripleIdx s₂ k₂ d₂) d₂, hg_impU j₂ s₂ k₂ d₂ hk2_p, hqImpU]
      rw [hg1, hg2]
      let x := (clauseVars (φ'[j₁ % m]'hr1_lt)).getD s₁.1 0
      have hvalV_mem : valV ⟨j₁ % m, hr1_lt⟩ s₁ ⟨k₁.1, hk1_p⟩ d₁ ∈
          (S.sigEquiv (γ x)).1 := by
        dsimp only [valV]
        by_cases hksel1 :
            (⟨k₁.1, hk1_p⟩ : Fin (S.pFinOf (φ'[j₁ % m]'hr1_lt)).1) = kSel ⟨j₁ % m, hr1_lt⟩
        · rw [ite_eq_left hksel1]
          have hk1_eq := congrArg Fin.val hksel1
          dsimp only [kSel, dsOf] at hk1_eq
          have htup_eq := S.tupleEntry_idxOf_map_clauseVars γ (φ'[j₁ % m]'hr1_lt)
            (hds_mem _ (List.getElem_mem hr1_lt)) hk1_eq hs1_lt
          rw [← htup_eq]
          exact hd1_mem
        · rw [ite_eq_right hksel1]
          exact hsWit x
      have hvalU_mem : valU ⟨j₂ % m, hr2_lt⟩ s₂ ⟨k₂.1, hk2_p⟩ d₂ ∈
          sigSet S.Hi (S.sigEquiv (γ x)).1 := by
        dsimp only [valU]
        by_cases hksel2 :
            (⟨k₂.1, hk2_p⟩ : Fin (S.pFinOf (φ'[j₂ % m]'hr2_lt)).1) = kSel ⟨j₂ % m, hr2_lt⟩
        · rw [ite_eq_left hksel2]
          have hk2_eq := congrArg Fin.val hksel2
          dsimp only [kSel, dsOf] at hk2_eq
          have htup_eq := S.tupleEntry_idxOf_map_clauseVars γ (φ'[j₂ % m]'hr2_lt)
            (hds_mem _ (List.getElem_mem hr2_lt)) hk2_eq hs2_lt
          change S.eI d₂ ∈
            sigSet S.Hi (S.sigEquiv (γ ((clauseVars (φ'[j₁ % m]'hr1_lt)).getD s₁.1 0))).1
          rw [hvar_eq, ← htup_eq]
          exact hd2_mem
        · rw [ite_eq_right hksel2]
          change tWit ((clauseVars (φ'[j₂ % m]'hr2_lt)).getD s₂.1 0) ∈
            sigSet S.Hi (S.sigEquiv (γ ((clauseVars (φ'[j₁ % m]'hr1_lt)).getD s₁.1 0))).1
          rw [← hvar_eq]
          exact htWit _
      have hadj_Hi : S.Hi.Adj (valV ⟨j₁ % m, hr1_lt⟩ s₁ ⟨k₁.1, hk1_p⟩ d₁)
          (valU ⟨j₂ % m, hr2_lt⟩ s₂ ⟨k₂.1, hk2_p⟩ d₂) :=
        (mem_sigSet.mp hvalU_mem) _ hvalV_mem
      have hadj_fac : (F.factor i).Adj (valV ⟨j₁ % m, hr1_lt⟩ s₁ ⟨k₁.1, hk1_p⟩ d₁)
          (valU ⟨j₂ % m, hr2_lt⟩ s₂ ⟨k₂.1, hk2_p⟩ d₂) :=
        (toSimpleGraphOfLoopless_adj S.hloop _ _).mp hadj_Hi
      exact (ofSimpleGraph_adj H _ _).mp
        ((splitFactorIso F i).symm.map_rel_iff.mpr
          ((SymmGraph.tensorProd_adj _ _ _ _).mpr ⟨hadj_fac, S.hw_adj⟩))
  let hHom : (S.buildMainHomExt φ').graph.induced →g H :=
    { toFun := fun v ↦ gFun v.1
      map_rel' := fun {u v} huv ↦ by
        rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at huv
        rcases huv.2 with he | he
        · exact hmap_edge he
        · exact (hmap_edge he).symm }
  refine ⟨hHom, fun v col hpart ↦ ?_⟩
  rw [partialMap_eq_some_iff_of_nodup (S.nodup_buildMainHomExt_precolor_fst φ'),
    S.buildMainHomExt_precolor, List.mem_flatMap] at hpart
  obtain ⟨j, _, hj_pre⟩ := hpart
  rw [hc_at j] at hj_pre
  exact S.iterPre_mem_eq (φ'[j % m]'(hm_lt j)) j gFun
    (hOr ⟨j % m, hm_lt j⟩) (hImpV ⟨j % m, hm_lt j⟩) (hImpU ⟨j % m, hm_lt j⟩)
    (hextOr ⟨j % m, hm_lt j⟩) (hextImpV ⟨j % m, hm_lt j⟩) (hextImpU ⟨j % m, hm_lt j⟩)
    (hg_or j) (hg_impV j) (hg_impU j) hj_pre

/-- **Claim (`claim:equiv-forward`, `main-homocliquewidth.tex:767-789`)**: if $\varphi$ is a
yes-instance of `QCSPB q S.B`, then `S.qcspToHomExt φ` is a yes-instance of `HomExtProblem H`. -/
theorem claim_equiv_forward {φ : CSP (List (List ℕ)) ℕ}
    (hφ : φ ∈ QCSPB q S.B) : S.qcspToHomExt φ ∈ HomExtProblem H := by
  classical
  have : NeZero S.B := ⟨by have := S.hB; omega⟩
  obtain ⟨hall_len, hsat_φ⟩ := hφ
  have hall_bool : (φ.all fun c ↦ decide (c.scope.length ≤ q)) = true := by
    rw [List.all_eq_true]; exact fun c hc ↦ decide_eq_true (hall_len c hc)
  by_cases hempty : φ.isEmpty = true
  · rw [S.qcspToHomExt_of_isEmpty hall_bool hempty]
    exact emptyHomExtInst_mem H
  · rw [Bool.not_eq_true] at hempty
    by_cases hnv0 : (φ.numVars == 0) = true
    · obtain ⟨σ, hσ⟩ := hsat_φ
      rw [CSP.eval, List.all_eq_true] at hσ
      have hnv_eq : φ.numVars = 0 := beq_iff_eq.mp hnv0
      have hall_nil : (φ.all fun c ↦ decide ([] ∈ c.rel)) = true := by
        rw [List.all_eq_true]
        intro c hc
        have hsc_nil : c.scope = [] := by
          rcases hs : c.scope with _ | ⟨x, _⟩
          · rfl
          · exfalso
            have hx_vars : x ∈ φ.vars.toFinset :=
              List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c, hc, hs ▸ List.mem_cons_self⟩)
            have hpos : 0 < φ.numVars := Finset.card_pos.mpr ⟨x, hx_vars⟩
            omega
        have hev := hσ c hc
        simp only [Constraint.eval, hsc_nil, List.map_nil, finTableSem_eq_true_iff] at hev
        exact decide_eq_true hev
      rw [S.qcspToHomExt_of_numVars_zero_sat hall_bool hempty hnv0 hall_nil]
      exact emptyHomExtInst_mem H
    · rw [Bool.not_eq_true] at hnv0
      let φ' := φ.denseRelabel
      have hsat_φ' : φ'.Satisfiable (finTableSem S.B) := by
        rw [← CSP.modelCount_pos_iff (D := Fin S.B), CSP.modelCount_denseRelabel,
          CSP.modelCount_pos_iff]
        exact hsat_φ
      obtain ⟨γ, hγ⟩ := hsat_φ'
      rw [CSP.eval, List.all_eq_true] at hγ
      have hall_len' : ∀ c ∈ φ', c.scope.length ≤ q :=
        (CSP.all_length_le_denseRelabel φ).mpr hall_len
      have hds_mem : ∀ c ∈ φ', ((clauseVars c).map fun x ↦ (γ x).1) ∈ satTuples S.B c := by
        intro c hc
        rw [mem_satTuples_iff]
        refine ⟨⟨by simp, fun d hd ↦ ?_⟩, ?_⟩
        · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd
          exact (γ x).isLt
        · have hev := hγ c hc
          simp only [Constraint.eval, finTableSem_eq_true_iff] at hev
          have hmap_eq :
              (c.scope.map fun x ↦
                ((clauseVars c).map fun y ↦ (γ y).1).getD ((clauseVars c).idxOf x) 0) =
              (c.scope.map γ).map Fin.val := by
            rw [List.map_map]
            refine List.map_congr_left fun x hx ↦ ?_
            have hx_cv : x ∈ clauseVars c := mem_clauseVars.mpr hx
            have hlt : (clauseVars c).idxOf x < (clauseVars c).length :=
              List.idxOf_lt_length_iff.mpr hx_cv
            simp [List.getD_eq_getElem?_getD, hlt]
          rwa [hmap_eq]
      have hall_ne : (φ'.all fun c ↦ !(satTuples S.B c).isEmpty) = true := by
        rw [List.all_eq_true]
        intro c hc
        rw [Bool.not_eq_true', List.isEmpty_eq_false_iff]
        exact List.ne_nil_of_mem (hds_mem c hc)
      rw [S.qcspToHomExt_of_main hall_bool hempty hnv0 hall_ne]
      have hm_pos : 0 < φ'.length := by
        have hm_eq : φ'.length = φ.length := by simp [φ', CSP.denseRelabel, CSP.relabel]
        rw [hm_eq, List.length_pos_iff]
        exact fun hnil ↦ by simp [hnil] at hempty
      exact S.buildMainHomExt_mem_of_sat hm_pos hall_len' γ hds_mem

/-! ### 2. Backward Equivalence (`claim:equiv-backward`) -/

private lemma card_strict_steps_le {α : Type*} [Fintype α] [DecidableEq α]
    (L : ℕ) (f : ℕ → Finset α) (hmono : ∀ j < L, f j ⊆ f (j + 1)) :
    ((Finset.range L).filter fun j ↦ f j ≠ f (j + 1)).card ≤ Fintype.card α := by
  have hsum : ∀ M : ℕ, M ≤ L →
      ((Finset.range M).filter fun j ↦ f j ≠ f (j + 1)).card ≤ (f M).card := by
    intro M
    induction M with
    | zero => intro _; simp
    | succ M ih =>
        intro hML
        have ih' := ih (Nat.le_of_succ_le hML)
        rw [Finset.range_add_one, Finset.filter_insert]
        have hsub : f M ⊆ f (M + 1) := hmono M hML
        split_ifs with hne
        · rw [Finset.card_insert_of_notMem (by simp)]
          have hssub : f M ⊂ f (M + 1) := ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
          have hlt := Finset.card_lt_card hssub
          omega
        · exact ih'.trans (Finset.card_le_card hsub)
  exact (hsum L le_rfl).trans (Finset.card_le_univ (f L))

private lemma card_strict_steps_le_equiv {α : Type*} [DecidableEq α] {r : ℕ} (e : Fin r ≃ α)
    (L : ℕ) (f : ℕ → Finset α) (hmono : ∀ j < L, f j ⊆ f (j + 1)) :
    ((Finset.range L).filter fun j ↦ f j ≠ f (j + 1)).card ≤ r := by
  let f' : ℕ → Finset (Fin r) := fun j ↦ (f j).map e.symm.toEmbedding
  have hmono' : ∀ j < L, f' j ⊆ f' (j + 1) :=
    fun j hj ↦ Finset.map_subset_map.mpr (hmono j hj)
  have hne_iff : ∀ j, f' j ≠ f' (j + 1) ↔ f j ≠ f (j + 1) :=
    fun j ↦ not_congr Finset.map_inj
  simpa only [hne_iff, Fintype.card_fin] using card_strict_steps_le L f' hmono'

/-- **Claim (`claim:equiv-backward`, `main-homocliquewidth.tex:790-819`)**: if `S.qcspToHomExt φ`
is a yes-instance of `HomExtProblem H`, then $\varphi$ is a yes-instance of `QCSPB q S.B`. -/
theorem claim_equiv_backward {φ : CSP (List (List ℕ)) ℕ}
    (hExt : S.qcspToHomExt φ ∈ HomExtProblem H) : φ ∈ QCSPB q S.B := by
  classical
  have : NeZero S.B := ⟨by have := S.hB; omega⟩
  by_cases hall_b : (φ.all fun c ↦ decide (c.scope.length ≤ q)) = true
  · have hall_len : ∀ c ∈ φ, c.scope.length ≤ q := by
      rw [List.all_eq_true] at hall_b
      exact fun c hc ↦ of_decide_eq_true (hall_b c hc)
    refine ⟨hall_len, ?_⟩
    let defB : Fin S.B := ⟨0, by have := S.hB; omega⟩
    by_cases hempty : φ.isEmpty = true
    · rw [List.isEmpty_iff] at hempty
      exact ⟨fun _ ↦ defB, by simp [hempty, CSP.eval]⟩
    · rw [Bool.not_eq_true] at hempty
      by_cases hnv0 : (φ.numVars == 0) = true
      · by_cases hall_nil : (φ.all fun c ↦ decide ([] ∈ c.rel)) = true
        · refine ⟨fun _ ↦ defB, ?_⟩
          rw [CSP.eval, List.all_eq_true]
          rw [List.all_eq_true] at hall_nil
          have hnv_eq : φ.numVars = 0 := beq_iff_eq.mp hnv0
          intro c hc
          have hsc_nil : c.scope = [] := by
            rcases hs : c.scope with _ | ⟨x, _⟩
            · rfl
            · exfalso
              have hx_vars : x ∈ φ.vars.toFinset :=
                List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c, hc, hs ▸ List.mem_cons_self⟩)
              have hpos : 0 < φ.numVars := Finset.card_pos.mpr ⟨x, hx_vars⟩
              omega
          simp [Constraint.eval, hsc_nil, of_decide_eq_true (hall_nil c hc)]
        · rw [Bool.not_eq_true] at hall_nil
          rw [S.qcspToHomExt_of_numVars_zero_unsat hall_b hempty hnv0 hall_nil] at hExt
          exact (S.noInst_not_mem hExt).elim
      · rw [Bool.not_eq_true] at hnv0
        let φ' := φ.denseRelabel
        by_cases hall_ne : (φ'.all fun c ↦ !(satTuples S.B c).isEmpty) = true
        · rw [S.qcspToHomExt_of_main hall_b hempty hnv0 hall_ne] at hExt
          obtain ⟨hHom, hextHom⟩ := hExt
          let m := φ'.length
          let n := φ'.numVars
          let L := m * (n * S.rI + 1)
          have hm_pos : 0 < m := by
            have hm_eq : m = φ.length := by simp [m, φ', CSP.denseRelabel, CSP.relabel]
            rw [hm_eq, List.length_pos_iff]
            exact fun hnil ↦ by simp [hnil] at hempty
          have hm_lt : ∀ j : ℕ, j % m < φ'.length := fun j ↦ Nat.mod_lt j hm_pos
          have hc_at : ∀ j : ℕ, φ'.getD (j % m) ⟨[], []⟩ = φ'[j % m]'(hm_lt j) := fun j ↦ by
            simp [List.getD_eq_getElem?_getD, hm_lt j]
          have hall_len' : ∀ c ∈ φ', c.scope.length ≤ q :=
            (CSP.all_length_le_denseRelabel φ).mpr hall_len
          have hp_bounds : ∀ r : Fin m,
              1 ≤ (satTuples S.B φ'[r.1]).length ∧
                (satTuples S.B φ'[r.1]).length ≤ S.B ^ q := by
            intro r
            have hc_mem : φ'[r.1] ∈ φ' := List.getElem_mem r.isLt
            rw [List.all_eq_true] at hall_ne
            have hne_c := hall_ne φ'[r.1] hc_mem
            rw [Bool.not_eq_true'] at hne_c
            obtain ⟨hd, _, hcons⟩ := List.exists_cons_of_ne_nil
              (List.isEmpty_eq_false_iff.mp hne_c)
            exact ⟨by rw [hcons]; simp, length_satTuples_le (by have := S.hB; omega)
              (hall_len' _ hc_mem)⟩
          have hpFin_eq : ∀ r : Fin m,
              (S.pFinOf φ'[r.1]).1 = (satTuples S.B φ'[r.1]).length :=
            fun r ↦ Nat.min_eq_left (hp_bounds r).2
          have hnd_pre := S.nodup_buildMainHomExt_precolor_fst φ'
          have hv_mem : ∀ {j off : ℕ}, j < L → off < S.stride →
              j * S.stride + off ∈ (S.buildMainHomExt φ').graph.vertices := by
            intro j off hj hoff
            rw [S.buildMainHomExt_vertices, List.mem_range]
            calc j * S.stride + off < j * S.stride + S.stride := Nat.add_lt_add_left hoff _
              _ = (j + 1) * S.stride := by ring
              _ ≤ L * S.stride := Nat.mul_le_mul_right _ (by omega)
          have hor_k : ∀ (j : ℕ) (hj : j < L),
              ∃ k : Fin (S.pFinOf (φ'[j % m]'(hm_lt j))).1,
                factorCoord F i (hHom ⟨S.rVert j (S.pFinOf (φ'[j % m]'(hm_lt j))) k,
                  hv_mem hj (lt_trans ((S.eOr _).symm _).isLt
                    ((S.nOr_lt_maxOr _).trans_le (Nat.le_add_right _ _)))⟩) = S.a := by
            intro j hj
            have hr_lt : j % m < m := Nat.mod_lt j hm_pos
            have hc_eq : φ'.getD (j % m) ⟨[], []⟩ = φ'[j % m] := hc_at j
            let p := S.pFinOf φ'[j % m]
            let embOr : (S.orGad p).Vertex → {u // u ∈ (S.buildMainHomExt φ').graph.vertices} :=
              fun v ↦ ⟨j * S.stride + ((S.eOr p).symm v).1,
                hv_mem hj (lt_trans ((S.eOr p).symm v).isLt
                  ((S.nOr_lt_maxOr p).trans_le (Nat.le_add_right _ _)))⟩
            let hOrJ : (S.orGad p).graph →g H :=
              { toFun := fun v ↦ hHom (embOr v)
                map_rel' := fun {v₁ v₂} hadj ↦ hHom.map_adj (by
                  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
                  have hne_v : v₁ ≠ v₂ := (S.orGad p).graph.ne_of_adj hadj
                  have hne_u : ((S.eOr p).symm v₁).1 ≠ ((S.eOr p).symm v₂).1 :=
                    fun h ↦ hne_v ((S.eOr p).symm.injective (Fin.ext h))
                  refine ⟨by dsimp [embOr]; omega, Or.inl ?_⟩
                  rw [S.buildMainHomExt_edges, List.mem_append]
                  refine Or.inl (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩)
                  rw [hc_eq, S.mem_iterEdges_iff]
                  exact Or.inl ⟨(S.eOr p).symm v₁, (S.eOr p).symm v₂,
                    by dsimp [p] at *; simpa using hadj, rfl, rfl⟩) }
            have hextOrJ : ∀ x y, (S.orGad p).precolor x = some y → hOrJ x = y := by
              intro x y hpre
              apply hextHom (embOr x) y
              rw [partialMap_eq_some_iff_of_nodup hnd_pre, S.buildMainHomExt_precolor]
              refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
              rw [hc_eq, S.mem_iterPre_iff]
              exact Or.inl ⟨(S.eOr p).symm x, by dsimp [p] at *; simpa using hpre, rfl⟩
            obtain ⟨_, vR, hvR, ha_v⟩ := (S.orGad p).cond_o1 hOrJ hextOrJ
            rw [← (S.orGad p).range_rEmb] at hvR
            obtain ⟨k, rfl⟩ := hvR
            exact ⟨k, ha_v⟩
          choose kAt hkAt using hor_k
          have himpV_eq : ∀ (j : ℕ) (hj : j < L) (s : Fin q) (d : Fin S.rI),
              let k : Fin (S.B ^ q) :=
                ⟨(kAt j hj).1, lt_of_lt_of_le (kAt j hj).isLt (Nat.min_le_right _ _)⟩
              S.activeV (φ'[j % m]'(hm_lt j)) s k d = true →
              factorCoord F i (hHom ⟨j * S.stride + S.vOff (S.tripleIdx s k d),
                hv_mem hj (S.vOff_lt_stride _)⟩) = S.eI d := by
            intro j hj s d k hact
            have hr_lt : j % m < m := Nat.mod_lt j hm_pos
            have hc_eq : φ'.getD (j % m) ⟨[], []⟩ = φ'[j % m] := hc_at j
            let p := S.pFinOf φ'[j % m]
            let t := S.tripleIdx s k d
            have hkp : k.1 < (S.pFinOf (φ'[j % m]'(hm_lt j))).1 := (kAt j hj).isLt
            let embV : (S.impV d).Vertex → {u // u ∈ (S.buildMainHomExt φ').graph.vertices} :=
              fun v ↦ ⟨S.embedImpV j p ⟨k.1, hkp⟩ t d v, by
                obtain ⟨off, hoff, hEq⟩ := S.embedImpV_lt_stride j p ⟨k.1, hkp⟩ t d v
                rw [hEq]; exact hv_mem hj hoff⟩
            let hVJ : (S.impV d).graph →g H :=
              { toFun := fun v ↦ hHom (embV v)
                map_rel' := fun {v₁ v₂} hadj ↦ hHom.map_adj (by
                  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
                  have hne_v : v₁ ≠ v₂ := (S.impV d).graph.ne_of_adj hadj
                  refine ⟨(S.embedImpV_injective j p ⟨k.1, hkp⟩ t d).ne hne_v, Or.inl ?_⟩
                  rw [S.buildMainHomExt_edges, List.mem_append]
                  refine Or.inl (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩)
                  rw [hc_eq, S.mem_iterEdges_iff]
                  exact Or.inr ⟨s, k, d, hkp, Or.inl ⟨hact, v₁, v₂, hadj, rfl, rfl⟩⟩) }
            have hextVJ : ∀ x y, (S.impV d).precolor x = some y → hVJ x = y := by
              intro x y hpre
              have hxp : x ≠ (S.impV d).p := fun h ↦ by
                rw [h, (S.hpqV d).2.1] at hpre; cases hpre
              have hxq : x ≠ (S.impV d).q := fun h ↦ by
                rw [h, (S.hpqV d).2.2] at hpre; cases hpre
              apply hextHom (embV x) y
              rw [partialMap_eq_some_iff_of_nodup hnd_pre, S.buildMainHomExt_precolor]
              refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
              rw [hc_eq, S.mem_iterPre_iff]
              refine Or.inr ⟨s, k, d, hkp, Or.inl ⟨hact, (S.eIntV d).symm ⟨x, hxp, hxq⟩,
                by simpa using hpre, ?_⟩⟩
              exact S.embedImpV_of_ne j p ⟨k.1, hkp⟩ t d hxp hxq
            have hs1 := (S.impV d).cond_s1 hVJ hextVJ
            rw [mem_implicationSet_iff] at hs1
            have hp_eq : hVJ (S.impV d).p =
                hHom ⟨S.rVert j (S.pFinOf (φ'[j % m]'(hm_lt j))) (kAt j hj),
                  hv_mem hj (lt_trans ((S.eOr _).symm _).isLt
                    ((S.nOr_lt_maxOr _).trans_le (Nat.le_add_right _ _)))⟩ :=
              congrArg hHom (Subtype.ext (S.embedImpV_p j p ⟨k.1, hkp⟩ t d))
            have hq_eq : hVJ (S.impV d).q =
                hHom ⟨j * S.stride + S.vOff t, hv_mem hj (S.vOff_lt_stride t)⟩ :=
              congrArg hHom (Subtype.ext (S.embedImpV_q j p ⟨k.1, hkp⟩ t d))
            rw [hp_eq, hq_eq] at hs1
            exact hs1 (hkAt j hj)
          have himpU_eq : ∀ (j : ℕ) (hj : j < L) (s : Fin q) (d : Fin S.rI),
              let k : Fin (S.B ^ q) :=
                ⟨(kAt j hj).1, lt_of_lt_of_le (kAt j hj).isLt (Nat.min_le_right _ _)⟩
              S.activeU (φ'[j % m]'(hm_lt j)) s k d = true →
              factorCoord F i (hHom ⟨j * S.stride + S.uOff (S.tripleIdx s k d),
                hv_mem hj (S.uOff_lt_stride _)⟩) = S.eI d := by
            intro j hj s d k hact
            have hr_lt : j % m < m := Nat.mod_lt j hm_pos
            have hc_eq : φ'.getD (j % m) ⟨[], []⟩ = φ'[j % m] := hc_at j
            let p := S.pFinOf φ'[j % m]
            let t := S.tripleIdx s k d
            have hkp : k.1 < (S.pFinOf (φ'[j % m]'(hm_lt j))).1 := (kAt j hj).isLt
            let embU : (S.impU d).Vertex → {u // u ∈ (S.buildMainHomExt φ').graph.vertices} :=
              fun v ↦ ⟨S.embedImpU j p ⟨k.1, hkp⟩ t d v, by
                obtain ⟨off, hoff, hEq⟩ := S.embedImpU_lt_stride j p ⟨k.1, hkp⟩ t d v
                rw [hEq]; exact hv_mem hj hoff⟩
            let hUJ : (S.impU d).graph →g H :=
              { toFun := fun v ↦ hHom (embU v)
                map_rel' := fun {v₁ v₂} hadj ↦ hHom.map_adj (by
                  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
                  have hne_v : v₁ ≠ v₂ := (S.impU d).graph.ne_of_adj hadj
                  refine ⟨(S.embedImpU_injective j p ⟨k.1, hkp⟩ t d).ne hne_v, Or.inl ?_⟩
                  rw [S.buildMainHomExt_edges, List.mem_append]
                  refine Or.inl (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩)
                  rw [hc_eq, S.mem_iterEdges_iff]
                  exact Or.inr ⟨s, k, d, hkp, Or.inr ⟨hact, v₁, v₂, hadj, rfl, rfl⟩⟩) }
            have hextUJ : ∀ x y, (S.impU d).precolor x = some y → hUJ x = y := by
              intro x y hpre
              have hxp : x ≠ (S.impU d).p := fun h ↦ by
                rw [h, (S.hpqU d).2.1] at hpre; cases hpre
              have hxq : x ≠ (S.impU d).q := fun h ↦ by
                rw [h, (S.hpqU d).2.2] at hpre; cases hpre
              apply hextHom (embU x) y
              rw [partialMap_eq_some_iff_of_nodup hnd_pre, S.buildMainHomExt_precolor]
              refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
              rw [hc_eq, S.mem_iterPre_iff]
              refine Or.inr ⟨s, k, d, hkp, Or.inr ⟨hact, (S.eIntU d).symm ⟨x, hxp, hxq⟩,
                by simpa using hpre, ?_⟩⟩
              exact S.embedImpU_of_ne j p ⟨k.1, hkp⟩ t d hxp hxq
            have hs1 := (S.impU d).cond_s1 hUJ hextUJ
            rw [mem_implicationSet_iff] at hs1
            have hp_eq : hUJ (S.impU d).p =
                hHom ⟨S.rVert j (S.pFinOf (φ'[j % m]'(hm_lt j))) (kAt j hj),
                  hv_mem hj (lt_trans ((S.eOr _).symm _).isLt
                    ((S.nOr_lt_maxOr _).trans_le (Nat.le_add_right _ _)))⟩ :=
              congrArg hHom (Subtype.ext (S.embedImpU_p j p ⟨k.1, hkp⟩ t d))
            have hq_eq : hUJ (S.impU d).q =
                hHom ⟨j * S.stride + S.uOff t, hv_mem hj (S.uOff_lt_stride t)⟩ :=
              congrArg hHom (Subtype.ext (S.embedImpU_q j p ⟨k.1, hkp⟩ t d))
            rw [hp_eq, hq_eq] at hs1
            exact hs1 (hkAt j hj)
          let vSet (j : ℕ) (x : Fin n) : Finset (F.Carrier i) :=
            if hj : j < L then
              ((Finset.univ : Finset (Fin q × Fin (S.B ^ q) × Fin S.rI)).filter fun skd ↦
                S.activeV (φ'[j % m]'(hm_lt j)) skd.1 skd.2.1 skd.2.2 &&
                  decide ((clauseVars (φ'[j % m]'(hm_lt j))).getD skd.1.1 0 = x.1)).image fun skd ↦
                factorCoord F i (hHom ⟨j * S.stride + S.vOff (S.tripleIdx skd.1 skd.2.1 skd.2.2),
                  hv_mem hj (S.vOff_lt_stride _)⟩)
            else ∅
          let cumV (j : ℕ) (x : Fin n) : Finset (F.Carrier i) :=
            (Finset.range j).biUnion fun j' ↦ vSet j' x
          have hcum_mono : ∀ (x : Fin n) (j : ℕ), j < L → cumV j x ⊆ cumV (j + 1) x :=
            fun x j _ u hu ↦ by
              rw [Finset.mem_biUnion] at hu ⊢
              obtain ⟨j', hj', hu'⟩ := hu
              exact ⟨j', Finset.range_mono (Nat.le_succ j) hj', hu'⟩
          let badSet : Finset ℕ :=
            (Finset.range L).filter fun j ↦ ∃ x : Fin n, cumV j x ≠ cumV (j + 1) x
          have hbad_le : badSet.card ≤ n * S.rI := by
            have hsub : badSet ⊆ (Finset.univ : Finset (Fin n)).biUnion fun x ↦
                (Finset.range L).filter fun j ↦ cumV j x ≠ cumV (j + 1) x := by
              intro j hj
              simp only [badSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
                true_and] at hj ⊢
              obtain ⟨hjL, x, hx⟩ := hj
              exact ⟨x, hjL, hx⟩
            calc badSet.card
                ≤ ((Finset.univ : Finset (Fin n)).biUnion fun x ↦
                    (Finset.range L).filter fun j ↦ cumV j x ≠ cumV (j + 1) x).card :=
                  Finset.card_le_card hsub
              _ ≤ ∑ x : Fin n,
                    ((Finset.range L).filter fun j ↦ cumV j x ≠ cumV (j + 1) x).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _ : Fin n, S.rI :=
                  Finset.sum_le_sum fun x _ ↦
                    card_strict_steps_le_equiv S.eI L (cumV · x) (hcum_mono x)
              _ = n * S.rI := by simp
          let winBad (b : Fin (n * S.rI + 1)) : Finset ℕ :=
            badSet.filter fun j ↦ j / m = b.1
          have hex_clean : ∃ b : Fin (n * S.rI + 1), winBad b = ∅ := by
            by_contra hno
            push Not at hno
            have hpos_b : ∀ b : Fin (n * S.rI + 1), 1 ≤ (winBad b).card := fun b ↦
              Finset.card_pos.mpr (hno b)
            have hdisj : Pairwise fun b₁ b₂ : Fin (n * S.rI + 1) ↦
                Disjoint (winBad b₁) (winBad b₂) := by
              intro b₁ b₂ hne
              rw [Finset.disjoint_left]
              intro j h1 h2
              simp only [winBad, Finset.mem_filter] at h1 h2
              exact hne (Fin.ext (h1.2.symm.trans h2.2))
            have hbiU_sub : Finset.univ.biUnion winBad ⊆ badSet := by
              intro j hj
              rw [Finset.mem_biUnion] at hj
              obtain ⟨b, _, hb⟩ := hj
              exact (Finset.mem_filter.mp hb).1
            have hsum_card : n * S.rI + 1 ≤ badSet.card := by
              calc n * S.rI + 1
                  = ∑ _ : Fin (n * S.rI + 1), 1 := by simp
                _ ≤ ∑ b : Fin (n * S.rI + 1), (winBad b).card :=
                    Finset.sum_le_sum fun b _ ↦ hpos_b b
                _ = (Finset.univ.biUnion winBad).card :=
                    (Finset.card_biUnion fun b₁ _ b₂ _ hne ↦ hdisj hne).symm
                _ ≤ badSet.card := Finset.card_le_card hbiU_sub
            omega
          obtain ⟨b₀, hb₀⟩ := hex_clean
          have hclean_step : ∀ (r : ℕ), r < m → ∀ (x : Fin n),
              cumV (b₀.1 * m + r) x = cumV (b₀.1 * m + r + 1) x := by
            intro r hr x
            by_contra hne
            have hj_lt : b₀.1 * m + r < L := by
              dsimp [L]
              calc b₀.1 * m + r < b₀.1 * m + m := Nat.add_lt_add_left hr _
                _ = (b₀.1 + 1) * m := by ring
                _ ≤ (n * S.rI + 1) * m := Nat.mul_le_mul_right _ (by omega)
                _ = m * (n * S.rI + 1) := by ring
            have hdiv : (b₀.1 * m + r) / m = b₀.1 := by
              rw [mul_comm b₀.1 m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hr, add_zero]
            have hmem : b₀.1 * m + r ∈ winBad b₀ := by
              simp only [winBad, badSet, Finset.mem_filter, Finset.mem_range]
              exact ⟨⟨hj_lt, x, hne⟩, hdiv⟩
            rw [hb₀] at hmem
            exact Finset.notMem_empty _ hmem
          have hclean_eq : ∀ (r : ℕ), r ≤ m → ∀ (x : Fin n),
              cumV (b₀.1 * m + r) x = cumV (b₀.1 * m) x := by
            intro r
            induction r with
            | zero => intro _ _; simp
            | succ r ih =>
                intro hr x
                rw [show b₀.1 * m + (r + 1) = b₀.1 * m + r + 1 by omega,
                  ← hclean_step r (by omega) x, ih (by omega) x]
          have hj_win : ∀ r : Fin m, b₀.1 * m + r.1 < L := fun r ↦ by
            dsimp [L]
            calc b₀.1 * m + r.1 < b₀.1 * m + m := Nat.add_lt_add_left r.isLt _
              _ = (b₀.1 + 1) * m := by ring
              _ ≤ (n * S.rI + 1) * m := Nat.mul_le_mul_right _ (by omega)
              _ = m * (n * S.rI + 1) := by ring
          have hwin_eq : ∀ (r : Fin m) (s : Fin q) (x : Fin n),
              s.1 < (clauseVars (φ'[r.1]'r.isLt)).length →
              (clauseVars (φ'[r.1]'r.isLt)).getD s.1 0 = x.1 →
              (cumV (b₀.1 * m) x : Set (F.Carrier i)) =
                (S.sigEquiv (S.tupleEntry (φ'[r.1]'r.isLt)
                  (kAt (b₀.1 * m + r.1) (hj_win r)).1 s.1)).1 := by
            intro r s x hs_lt hx_get
            let j := b₀.1 * m + r.1
            let hj : j < L := hj_win r
            have hj_mod : j % m = r.1 := by
              dsimp [j]
              rw [mul_comm b₀.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
            have hφ_j : φ'[j % m]'(hm_lt j) = φ'[r.1]'r.isLt := by congr 1
            let kj_raw := kAt j hj
            have hkj_lt_p : kj_raw.1 < (satTuples S.B (φ'[r.1]'r.isLt)).length :=
              calc kj_raw.1 < (S.pFinOf (φ'[j % m]'(hm_lt j))).1 := kj_raw.isLt
                _ = (S.pFinOf (φ'[r.1]'r.isLt)).1 := by rw [hφ_j]
                _ = (satTuples S.B (φ'[r.1]'r.isLt)).length := hpFin_eq r
            let kFin : Fin (S.B ^ q) := ⟨kj_raw.1, lt_of_lt_of_le hkj_lt_p (hp_bounds r).2⟩
            have hA_sig : (S.sigEquiv (S.tupleEntry (φ'[r.1]'r.isLt) kj_raw.1 s.1)).1 ∈
                SignatureSets S.Hi := (S.sigEquiv _).2
            apply Subset.antisymm
            · rw [← hclean_eq r.1 r.isLt.le x, ← obs_sh_reverse S.Hi hA_sig]
              intro u hu
              rw [Finset.mem_coe, Finset.mem_biUnion] at hu
              obtain ⟨j₁, hj₁_rng, hu_v1⟩ := hu
              have hj₁_lt_j : j₁ < j := Finset.mem_range.mp hj₁_rng
              have hj₁_lt_L : j₁ < L := lt_trans hj₁_lt_j hj
              dsimp only [vSet] at hu_v1
              simp only [hj₁_lt_L, ↓reduceDIte, Finset.mem_image] at hu_v1
              obtain ⟨⟨s₁, k₁, d₁⟩, hskd₁, rfl⟩ := hu_v1
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
                decide_eq_true_eq] at hskd₁
              obtain ⟨hact1, hx1_eq⟩ := hskd₁
              rw [mem_sigSet]
              intro d' hd'
              let d₂ := S.eI.symm d'
              have hd₂_eq : S.eI d₂ = d' := S.eI.apply_symm_apply d'
              have hact2_r : S.activeU (φ'[r.1]'r.isLt) s kFin d₂ = true :=
                (S.activeU_eq_true_iff _ _ _ _).mpr
                  ⟨hs_lt, hkj_lt_p, (hp_bounds r).2, hd₂_eq ▸ hd'⟩
              have hact2 : S.activeU (φ'[j % m]'(hm_lt j)) s kFin d₂ = true := by
                rw [hφ_j]; exact hact2_r
              have hu2_coord := himpU_eq j hj s d₂ hact2
              rw [hd₂_eq] at hu2_coord
              have hcross_adj : (S.buildMainHomExt φ').graph.induced.Adj
                  ⟨j₁ * S.stride + S.vOff (S.tripleIdx s₁ k₁ d₁),
                    hv_mem hj₁_lt_L (S.vOff_lt_stride _)⟩
                  ⟨j * S.stride + S.uOff (S.tripleIdx s kFin d₂),
                    hv_mem hj (S.uOff_lt_stride _)⟩ := by
                rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
                have hv_lt := S.vOff_lt_stride (S.tripleIdx s₁ k₁ d₁)
                have hne_id : j₁ * S.stride + S.vOff (S.tripleIdx s₁ k₁ d₁) ≠
                    j * S.stride + S.uOff (S.tripleIdx s kFin d₂) := by
                  have h1 : j₁ * S.stride + S.vOff (S.tripleIdx s₁ k₁ d₁) <
                      (j₁ + 1) * S.stride := by
                    calc j₁ * S.stride + S.vOff _ < j₁ * S.stride + S.stride :=
                          Nat.add_lt_add_left hv_lt _
                      _ = (j₁ + 1) * S.stride := by ring
                  have h2 : (j₁ + 1) * S.stride ≤ j * S.stride :=
                    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj₁_lt_j)
                  exact ne_of_lt (lt_of_lt_of_le h1 (h2.trans (Nat.le_add_right _ _)))
                refine ⟨hne_id, Or.inl ?_⟩
                rw [S.buildMainHomExt_edges, List.mem_append]
                refine Or.inr ?_
                rw [S.mem_crossEdges_iff]
                refine ⟨j₁, hj₁_lt_L, j, hj, hj₁_lt_j, s₁, k₁, d₁, s, kFin, d₂, ?_, ?_, ?_,
                  rfl, rfl⟩
                · rw [hc_at j₁]; exact hact1
                · rw [hc_at j]; exact hact2
                · rw [hc_at j₁, hc_at j, hφ_j]; exact hx1_eq.trans hx_get.symm
              have hadjH := hHom.map_adj hcross_adj
              have hadj_fac : (F.factor i).Adj
                  (factorCoord F i (hHom ⟨j₁ * S.stride + S.vOff (S.tripleIdx s₁ k₁ d₁), _⟩))
                  (factorCoord F i (hHom ⟨j * S.stride + S.uOff (S.tripleIdx s kFin d₂), _⟩)) :=
                ((SymmGraph.tensorProd_adj _ _ _ _).mp
                  ((splitFactorIso F i).map_rel_iff.mpr ((ofSimpleGraph_adj H _ _).mpr hadjH))).1
              rw [hu2_coord] at hadj_fac
              exact ((toSimpleGraphOfLoopless_adj S.hloop _ _).mpr hadj_fac).symm
            · rw [← hclean_eq (r.1 + 1) (Nat.succ_le_of_lt r.isLt) x]
              intro u hu
              let d₁ := S.eI.symm u
              have hd₁_eq : S.eI d₁ = u := S.eI.apply_symm_apply u
              have hactV : S.activeV (φ'[j % m]'(hm_lt j)) s kFin d₁ = true := by
                rw [hφ_j]
                exact (S.activeV_eq_true_iff _ _ _ _).mpr
                  ⟨hs_lt, hkj_lt_p, (hp_bounds r).2, hd₁_eq ▸ hu⟩
              have hv_coord := himpV_eq j hj s d₁ hactV
              rw [hd₁_eq] at hv_coord
              have hj1_eq : b₀.1 * m + (r.1 + 1) = j + 1 := (Nat.add_assoc _ _ _).symm
              rw [hj1_eq, Finset.mem_coe]
              refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), ?_⟩
              dsimp only [vSet]
              simp only [hj, ↓reduceDIte, Finset.mem_image]
              refine ⟨(s, kFin, d₁), ?_, hv_coord⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
                decide_eq_true_eq]
              exact ⟨hactV, by rw [hφ_j]; exact hx_get⟩
          let γ (x : ℕ) : Fin S.B :=
            if hx : x < n then
              if hmem : ((cumV (b₀.1 * m) ⟨x, hx⟩ : Set (F.Carrier i)) ∈ SignatureSets S.Hi) then
                S.sigEquiv.symm ⟨(cumV (b₀.1 * m) ⟨x, hx⟩ : Set (F.Carrier i)), hmem⟩
              else defB
            else defB
          have hsat_φ' : φ'.Satisfiable (finTableSem S.B) := by
            refine ⟨γ, ?_⟩
            rw [CSP.eval, List.all_eq_true]
            intro c hc
            obtain ⟨r_nat, hr_lt, rfl⟩ := List.getElem_of_mem hc
            let r : Fin m := ⟨r_nat, hr_lt⟩
            let j := b₀.1 * m + r.1
            let hj : j < L := hj_win r
            have hj_mod : j % m = r.1 := by
              dsimp [j]
              rw [mul_comm b₀.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
            let kj_raw := kAt j hj
            have hφ_j : φ'[j % m]'(hm_lt j) = φ'[r.1]'r.isLt := by congr 1
            have hkj_lt_p : kj_raw.1 < (satTuples S.B (φ'[r.1]'r.isLt)).length :=
              calc kj_raw.1 < (S.pFinOf (φ'[j % m]'(hm_lt j))).1 := kj_raw.isLt
                _ = (S.pFinOf (φ'[r.1]'r.isLt)).1 := by rw [hφ_j]
                _ = (satTuples S.B (φ'[r.1]'r.isLt)).length := hpFin_eq r
            let ds := (satTuples S.B (φ'[r.1]'r.isLt))[kj_raw.1]'hkj_lt_p
            obtain ⟨⟨hds_len, hds_lt⟩, hds_rel⟩ :=
              mem_satTuples_iff.mp (List.getElem_mem hkj_lt_p)
            simp only [Constraint.eval, finTableSem_eq_true_iff]
            have hmap_eq : ((φ'[r.1]'r.isLt).scope.map γ).map Fin.val =
                (φ'[r.1]'r.isLt).scope.map fun x ↦
                  ds.getD ((clauseVars (φ'[r.1]'r.isLt)).idxOf x) 0 := by
              rw [List.map_map]
              refine List.map_congr_left fun x hx_sc ↦ ?_
              have hx_vars : x ∈ φ'.vars.toFinset :=
                List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨φ'[r.1]'r.isLt, hc, hx_sc⟩)
              have hx_lt_n : x < n := by
                have hfin := CSP.vars_denseRelabel_toFinset φ
                have hn_eq : n = φ.numVars := CSP.numVars_denseRelabel φ
                rw [hn_eq, ← Finset.mem_range, ← hfin]
                exact hx_vars
              have hx_cv : x ∈ clauseVars (φ'[r.1]'r.isLt) := mem_clauseVars.mpr hx_sc
              let sIdx := (clauseVars (φ'[r.1]'r.isLt)).idxOf x
              have hs_lt_cv : sIdx < (clauseVars (φ'[r.1]'r.isLt)).length :=
                List.idxOf_lt_length_iff.mpr hx_cv
              have hs_lt_q : sIdx < q :=
                lt_of_lt_of_le hs_lt_cv ((length_clauseVars_le _).trans (hall_len' _ hc))
              let sFin : Fin q := ⟨sIdx, hs_lt_q⟩
              have hx_get : (clauseVars (φ'[r.1]'r.isLt)).getD sFin.1 0 = x := by
                simp [sFin, sIdx, List.getD_eq_getElem?_getD, hs_lt_cv]
              have hwin := hwin_eq r sFin ⟨x, hx_lt_n⟩ hs_lt_cv hx_get
              have hmem_sig : (cumV (b₀.1 * m) ⟨x, hx_lt_n⟩ : Set (F.Carrier i)) ∈
                  SignatureSets S.Hi := by
                rw [hwin]; exact (S.sigEquiv _).2
              have hγ_eq : γ x = S.tupleEntry (φ'[r.1]'r.isLt) kj_raw.1 sFin.1 := by
                dsimp only [γ]
                rw [dite_eq_left hx_lt_n, dite_eq_left hmem_sig]
                apply S.sigEquiv.injective
                rw [S.sigEquiv.apply_symm_apply]
                exact Subtype.ext hwin
              change (γ x).1 = ds.getD sIdx 0
              rw [hγ_eq, S.tupleEntry_val]
              dsimp only [sFin]
              have hget_ds : (satTuples S.B (φ'[r.1]'r.isLt)).getD kj_raw.1 [] = ds := by
                simp [ds, List.getD_eq_getElem?_getD, hkj_lt_p]
              rw [hget_ds]
              have hs_lt_ds : sIdx < ds.length := hds_len ▸ hs_lt_cv
              have hd_lt_B : ds.getD sIdx 0 < S.B := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs_lt_ds, Option.getD_some]
                exact hds_lt _ (List.getElem_mem hs_lt_ds)
              exact Nat.mod_eq_of_lt hd_lt_B
            rwa [hmap_eq]
          rw [← CSP.modelCount_pos_iff (D := Fin S.B), ← CSP.modelCount_denseRelabel,
            CSP.modelCount_pos_iff]
          exact hsat_φ'
        · rw [Bool.not_eq_true] at hall_ne
          rw [S.qcspToHomExt_of_unsat_clause hall_b hempty hnv0 hall_ne] at hExt
          exact (S.noInst_not_mem hExt).elim
  · rw [Bool.not_eq_true] at hall_b
    rw [S.qcspToHomExt_of_not_all_le hall_b] at hExt
    exact (S.noInst_not_mem hExt).elim

end Equivalence

end RedSetup

end Papers.arxiv_2210_06845
