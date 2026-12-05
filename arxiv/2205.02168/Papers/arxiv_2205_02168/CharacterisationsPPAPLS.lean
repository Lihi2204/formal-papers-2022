module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2205_02168.AlgebraicCharBase
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.NullstellensatzDesign
public import Papers.arxiv_2205_02168.ProofSystems
public import Papers.arxiv_2205_02168.SoLReduction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# `PPA^{dt} → 𝔽₂-NS` and `Res → SoD` (`PLS^{dt}`) Bridges

Proves the `Lonely_{2L} → 𝔽₂-NS` degree-preserving simulation (`lonely_ptrFormulation_to_f2_ns`,
used for Corollary 2 `SOPL^{dt} ⊈ PPA^{dt}`) and the `Res → SoD_L` pointer formulation
(`res_to_sod_ptrFormulation`, used for Theorem 6 / `thm:intersection-formal`).
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL

public section

public theorem lonely_ptrFormulation_to_f2_ns {V : Type*} [Fintype V]
    {φ : CNF V} (hφ : ¬ φ.Satisfiable) (hnd : ∀ c ∈ φ, c.Nodup) {L d : ℕ} [NeZero L]
    (F : LonelyPtrFormulation (searchProblemOfCNF φ hφ) L) (hd : F.HasDepth d) :
    NS.RefutableInDegree (φ.toBoolPolys (ZMod 2) ++ Algebraic.boolAxioms V (ZMod 2)) (3 * d) := by
  classical
  have : NeZero (2 * L) := ⟨by have := NeZero.ne L; omega⟩
  let nodeT (v : Fin (2 * L)) : DecisionTree V (Option (Fin φ.length)) :=
    (F.ptr v).bind fun u =>
      (F.ptr u).bind fun pu =>
        let paired : Bool := decide (u ≠ v ∧ pu = v)
        let isSol : Bool := if v.val = 0 then paired else !paired
        if isSol then (F.sol v).map some else DecisionTree.leaf none
  have hT_depth : ∀ v, (nodeT v).depth ≤ 3 * d := fun v => by
    dsimp only [nodeT]
    refine le_trans (DecisionTree.depth_bind_le _ _ (d := 2 * d) fun u => ?_)
      (by have := hd.1 v; omega)
    refine le_trans (DecisionTree.depth_bind_le _ _ (d := d) fun pu => ?_)
      (by have := hd.1 u; omega)
    by_cases h : (if v.val = 0 then decide (u ≠ v ∧ pu = v) else !decide (u ≠ v ∧ pu = v)) = true
    · rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim), DecisionTree.depth_map]; exact hd.2 v
    · rw [ite_eq_right_iff.mpr (fun hp => (h hp).elim)]; simp [DecisionTree.depth_leaf]
  have hT_sum : ∀ x : V → Bool,
      (∑ v : Fin (2 * L), if ((nodeT v).eval x).isSome then (1 : ZMod 2) else 0) = 1 := by
    intro x
    let y : LonelyVar L → Bool := fun (u, t) =>
      bitOfNat (finBits (2 * L)) ((F.ptr u).eval x).val t
    have hptr : ∀ u, lonelyPtr y u = (F.ptr u).eval x := fun u => by
      simp only [lonelyPtr_eq_decodeFin, decodeFin_eq_dite]
      have hlt : ((F.ptr u).eval x).val < 2 ^ finBits (2 * L) :=
        lt_of_lt_of_le ((F.ptr u).eval x).isLt (le_two_pow_finBits (2 * L))
      simp [y, decodeNat_bitOfNat hlt, ((F.ptr u).eval x).isLt]
    have hiff : ∀ v : Fin (2 * L), ((nodeT v).eval x).isSome = true ↔ lonelyRel y v := by
      intro v
      simp only [nodeT, lonelyRel_iff, lonelyPaired_iff]
      simp only [DecisionTree.eval_bind, hptr]
      by_cases hv0 : v.val = 0
      · by_cases hp : (F.ptr v).eval x ≠ v ∧ (F.ptr ((F.ptr v).eval x)).eval x = v
        · simp [hv0, hp, DecisionTree.eval_map]
        · simp [hv0, hp, DecisionTree.eval_leaf]
      · by_cases hp : (F.ptr v).eval x ≠ v ∧ (F.ptr ((F.ptr v).eval x)).eval x = v
        · simp [hv0, hp, DecisionTree.eval_leaf]
        · simp [hv0, hp, DecisionTree.eval_map]
    have hcard_eq : (∑ v : Fin (2 * L), if ((nodeT v).eval x).isSome then (1 : ZMod 2) else 0) =
        ((Finset.univ.filter fun v : Fin (2 * L) => lonelyRel y v).card : ZMod 2) := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun v _ => by
        by_cases h : lonelyRel y v
        · simp [h, (hiff v).mpr h]
        · simp [h, mt (hiff v).mp h]
    rw [hcard_eq]
    -- Count of `lonelyRel` solutions is odd!
    let z : Fin (2 * L) := ⟨0, Nat.pos_of_ne_zero (NeZero.ne (2 * L))⟩
    let P := Finset.univ.filter fun v : Fin (2 * L) => lonelyPaired y v
    have hevP : Even P.card := even_card_lonelyPaired y
    have hodd : Odd (Finset.univ.filter fun v : Fin (2 * L) => lonelyRel y v).card := by
      by_cases hz : lonelyPaired y z
      · have hfilt : (Finset.univ.filter fun v : Fin (2 * L) => lonelyRel y v) =
            insert z ((Finset.univ \ P).erase z) := by
          ext v
          dsimp only [P]
          rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff,
            Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, lonelyRel_iff]
          by_cases hv : v = z
          · subst hv; exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl ⟨rfl, hz⟩⟩
          · have hv0 : v.val ≠ 0 := fun h => hv (Fin.ext h)
            exact ⟨fun h => Or.inr ⟨hv, h.elim (fun h1 => (hv0 h1.1).elim) (fun h2 => h2.2)⟩,
              fun h => Or.inr ⟨hv0, h.elim (fun h1 => (hv h1).elim) (fun h2 => h2.2)⟩⟩
        rw [hfilt, Finset.card_insert_of_notMem (Finset.notMem_erase z _)]
        have hz_not : z ∉ Finset.univ \ P := by
          simp [P, hz]
        rw [Finset.erase_eq_of_notMem hz_not, Finset.card_sdiff_of_subset (Finset.subset_univ P),
          Finset.card_univ, Fintype.card_fin]
        rcases hevP with ⟨k, hk⟩
        have hP_le : P.card ≤ 2 * L := le_trans (Finset.card_le_univ P) (by simp)
        exact ⟨L - k, by omega⟩
      · have hfilt : (Finset.univ.filter fun v : Fin (2 * L) => lonelyRel y v) =
            (Finset.univ \ P).erase z := by
          ext v
          dsimp only [P]
          rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, lonelyRel_iff]
          by_cases hv : v = z
          · subst hv
            exact ⟨fun h => h.elim (fun h1 => (hz h1.2).elim) (fun h2 => (h2.1 rfl).elim),
              fun h => (h.1 rfl).elim⟩
          · have hv0 : v.val ≠ 0 := fun h => hv (Fin.ext h)
            exact ⟨fun h => ⟨hv, h.elim (fun h1 => (hv0 h1.1).elim) (fun h2 => h2.2)⟩,
              fun h => Or.inr ⟨hv0, h.2⟩⟩
        have hz_in : z ∈ Finset.univ \ P :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [P, hz]⟩
        rw [hfilt, Finset.card_erase_of_mem hz_in,
          Finset.card_sdiff_of_subset (Finset.subset_univ P),
          Finset.card_univ, Fintype.card_fin]
        rcases hevP with ⟨k, hk⟩
        have hP_lt : P.card < 2 * L := by
          have : P ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ P,
            fun h => hz (by have := h ▸ Finset.mem_univ z; exact (Finset.mem_filter.mp this).2)⟩
          have := Finset.card_lt_card this
          simpa using this
        exact ⟨L - k - 1, by omega⟩
    rcases hodd with ⟨m, hm⟩
    rw [hm, Nat.cast_add, Nat.cast_mul]
    simp [show (2 : ZMod 2) = 0 from rfl]
  -- Factor every `some idx` leaf of `nodeT v` over `ZMod 2`.
  have hT_corr : ∀ (v : Fin (2 * L)) (x : V → Bool) (idx : Fin φ.length),
      (nodeT v).eval x = some idx → (φ.get idx).eval x = false := by
    intro v x idx hev
    let y : LonelyVar L → Bool := fun (u, t) =>
      bitOfNat (finBits (2 * L)) ((F.ptr u).eval x).val t
    have hptr : ∀ u, lonelyPtr y u = (F.ptr u).eval x := fun u => by
      simp only [lonelyPtr_eq_decodeFin, decodeFin_eq_dite]
      have hlt : ((F.ptr u).eval x).val < 2 ^ finBits (2 * L) :=
        lt_of_lt_of_le ((F.ptr u).eval x).isLt (le_two_pow_finBits (2 * L))
      simp [y, decodeNat_bitOfNat hlt, ((F.ptr u).eval x).isLt]
    unfold nodeT at hev
    simp only [DecisionTree.eval_bind] at hev
    by_cases hv0 : v.val = 0
    · by_cases hp : (F.ptr v).eval x ≠ v ∧ (F.ptr ((F.ptr v).eval x)).eval x = v
      · have hcond : (if v.val = 0 then decide ((F.ptr v).eval x ≠ v ∧
            (F.ptr ((F.ptr v).eval x)).eval x = v) else !decide ((F.ptr v).eval x ≠ v ∧
            (F.ptr ((F.ptr v).eval x)).eval x = v)) = true := by simp [hv0, hp]
        rw [ite_eq_left_iff.mpr (fun hn => (hn hcond).elim), DecisionTree.eval_map] at hev
        have hidx : (F.sol v).eval x = idx := Option.some.inj hev
        have hrel : lonelyRel y v := Or.inl ⟨hv0, by simp only [lonelyPaired_iff]; simp [hptr, hp]⟩
        have hsol := F.correct x v (by simpa [y] using hrel)
        rw [hidx] at hsol; exact hsol
      · simp [hv0, hp, DecisionTree.eval_leaf] at hev
    · by_cases hp : (F.ptr v).eval x ≠ v ∧ (F.ptr ((F.ptr v).eval x)).eval x = v
      · simp [hv0, hp, DecisionTree.eval_leaf] at hev
      · have hcond : (if v.val = 0 then decide ((F.ptr v).eval x ≠ v ∧
            (F.ptr ((F.ptr v).eval x)).eval x = v) else !decide ((F.ptr v).eval x ≠ v ∧
            (F.ptr ((F.ptr v).eval x)).eval x = v)) = true := by simp [hv0, hp]
        rw [ite_eq_left_iff.mpr (fun hn => (hn hcond).elim), DecisionTree.eval_map] at hev
        have hidx : (F.sol v).eval x = idx := Option.some.inj hev
        have hrel : lonelyRel y v := Or.inr ⟨hv0, by simp only [lonelyPaired_iff]; simp [hptr, hp]⟩
        have hsol := F.correct x v (by simpa [y] using hrel)
        rw [hidx] at hsol; exact hsol
  let leafPoly (v : Fin (2 * L)) (p : List (Literal V) × Option (Fin φ.length))
      (idx : Fin φ.length) : MLPoly V (ZMod 2) :=
    if h : p ∈ dtLeaves (nodeT v) ∧ p.2 = some idx ∧ termML (R := ZMod 2) p.1 ≠ 0 then
      have himp : ∀ x : V → Bool, (∀ l ∈ p.1, Literal.eval x l = true) →
          (φ.get idx).eval x = false := fun x hsat =>
        hT_corr v x idx (by rw [dtLeaves_eval_eq_of_sat (nodeT v) h.1 hsat, h.2.1])
      have hex : ∃ rem : List (Literal V),
          mulML (termML (R := ZMod 2) rem) (clauseNegML (R := ZMod 2) (φ.get idx)) =
            termML (R := ZMod 2) p.1 ∧
          rem.length + (φ.get idx).length ≤ p.1.length :=
        (factor_termML_by_clause (R := ZMod 2) p.1 (φ.get idx) (hnd _ (List.get_mem _ _))
          himp).resolve_left h.2.2
      termML (Classical.choose hex)
    else 0
  let polyML : Fin φ.length → MLPoly V (ZMod 2) := fun idx =>
    ∑ v : Fin (2 * L), ((dtLeaves (nodeT v)).map fun p => leafPoly v p idx).sum
  -- Convert multilinear refutation to `NS.RefutableInDegree` via `NSDesign` duality (no explicit
  -- `boolAxioms` reduction needed — if not refutable in degree `3 * d`, an `NSDesign` of degree
  -- `3 * d + 1` vanishes on all `toMvPoly (polyML idx) * C_idx.toBoolPoly`, contradicting `1`!).
  by_contra hnot
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ψ⟩ := exists_nsDesign_of_not_refutableInDegree hnot
  -- Show `toMvPoly (termML rem) * (φ.get idx).toBoolPoly - toMvPoly (termML p.1)` lies in the
  -- degree-`≤ 3 * d` Boolean ideal (so `ψ.lin` kills it), using that
  -- `toMvPoly (mulML a b) - toMvPoly a * toMvPoly b` lies in the degree-`(deg a + deg b)` ideal.
  have hbool_zero : ∀ (v : V) (m : MvPolynomial V (ZMod 2)),
      m.totalDegree + 2 ≤ 3 * d →
      ψ.lin (m * (MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v)) = 0 := by
    intro v m hm
    have hmem : Algebraic.boolAxiom (R := ZMod 2) v ∈
        φ.toBoolPolys (ZMod 2) ++ Algebraic.boolAxioms V (ZMod 2) :=
      List.mem_append_right _ (Algebraic.boolAxiom_mem_boolAxioms v)
    have hax : MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v =
        Algebraic.boolAxiom (R := ZMod 2) v := by simp [Algebraic.boolAxiom, sq]
    rw [hax]
    have hdeg_ax : (Algebraic.boolAxiom (R := ZMod 2) v).totalDegree ≤ 2 := by
      unfold Algebraic.boolAxiom
      have hX : (MvPolynomial.X v : MvPolynomial V (ZMod 2)).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
      refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ (le_trans hX (by omega)))
      rw [sq]; have := MvPolynomial.totalDegree_mul (MvPolynomial.X v : MvPolynomial V (ZMod 2))
        (MvPolynomial.X v); omega
    exact ψ.map_mul_axiom _ hmem m (by omega)
  -- Helper: `ψ.lin` kills `p - toMvPoly (multilinearReduce p)` whenever `p.totalDegree ≤ 3 * d`.
  have hml_reduce : ∀ (p : MvPolynomial V (ZMod 2)), p.totalDegree ≤ 3 * d →
      ψ.lin p = ψ.lin (toMvPoly (multilinearReduce p)) := by
    -- By induction on monomials `m`, reduce `X v ^ (e + 2)` to `X v ^ (e + 1)` using `hbool_zero`!
    intro p hp
    conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
    have hmon_red : ∀ (m : V →₀ ℕ), m.sum (fun _ e => e) ≤ 3 * d →
        ψ.lin (MvPolynomial.monomial m 1) =
          ψ.lin (∏ v ∈ m.support, (MvPolynomial.X v : MvPolynomial V (ZMod 2))) := by
      intro m
      -- Induction on `∑ v ∈ m.support, (m v - 1)` (the excess exponent above multilinear).
      suffices ∀ (ex : ℕ) (m : V →₀ ℕ), m.sum (fun _ e => e) ≤ 3 * d →
          (∑ v ∈ m.support, (m v - 1)) = ex →
          ψ.lin (MvPolynomial.monomial m 1) =
            ψ.lin (∏ v ∈ m.support, (MvPolynomial.X v : MvPolynomial V (ZMod 2))) by
        exact fun hm => this _ m hm rfl
      intro ex
      induction ex with
      | zero =>
        intro m _ hex
        have hall1 : ∀ v ∈ m.support, m v = 1 := by
          intro v hv
          have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
          have hle : m v - 1 ≤ ∑ w ∈ m.support, (m w - 1) :=
            Finset.single_le_sum (f := fun w => m w - 1) (fun _ _ => Nat.zero_le _) hv
          omega
        congr 1
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
        refine Finset.prod_congr rfl fun v hv => by rw [hall1 v hv, pow_one]
      | succ ex ih =>
        intro m hm hex
        have hexists : ∃ v ∈ m.support, 2 ≤ m v := by
          by_contra hall; push Not at hall
          have h0 : (∑ v ∈ m.support, (m v - 1)) = 0 :=
            Finset.sum_eq_zero fun v hv => by have := hall v hv; omega
          omega
        rcases hexists with ⟨v₀, hv₀, hv₀2⟩
        let m' : V →₀ ℕ := m - Finsupp.single v₀ 1
        let m'' : V →₀ ℕ := m - Finsupp.single v₀ 2
        have hsupp_eq : m'.support = m.support := by
          ext v; simp only [Finsupp.mem_support_iff, m', Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hv : v = v₀
          · subst hv; simp; omega
          · simp [Ne.symm hv]
        have hm_eq1 : m = m'' + Finsupp.single v₀ 2 := by
          ext v; simp only [m'', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hv : v = v₀
          · subst hv; simp; omega
          · simp [Ne.symm hv]
        have hm'_eq1 : m' = m'' + Finsupp.single v₀ 1 := by
          ext v; simp only [m', m'', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hv : v = v₀
          · subst hv; simp; omega
          · simp [Ne.symm hv]
        have hdiff : MvPolynomial.monomial m (1 : ZMod 2) - MvPolynomial.monomial m' 1 =
            MvPolynomial.monomial m'' 1 *
              (MvPolynomial.X v₀ * MvPolynomial.X v₀ - MvPolynomial.X v₀) := by
          rw [mul_sub, ← mul_assoc, hm_eq1, hm'_eq1]
          have h1 : MvPolynomial.monomial m'' (1 : ZMod 2) * MvPolynomial.X v₀ =
              MvPolynomial.monomial (m'' + Finsupp.single v₀ 1) 1 := by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
          have h2 : MvPolynomial.monomial (m'' + Finsupp.single v₀ 1) (1 : ZMod 2) *
              MvPolynomial.X v₀ = MvPolynomial.monomial (m'' + Finsupp.single v₀ 2) 1 := by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, add_assoc,
              ← Finsupp.single_add]
          rw [h1, h2]
        have hm''_deg : (MvPolynomial.monomial m'' (1 : ZMod 2)).totalDegree + 2 ≤ 3 * d := by
          have h1 : (MvPolynomial.monomial m'' (1 : ZMod 2)).totalDegree ≤
              m''.sum (fun _ e => e) := MvPolynomial.totalDegree_monomial_le m'' (1 : ZMod 2)
          have hsum_m : m.sum (fun _ e => e) = m''.sum (fun _ e => e) + 2 := by
            conv_lhs => rw [hm_eq1]
            rw [Finsupp.sum_add_index' (by intro _; rfl) (by intro _ _ _; rfl)]
            simp
          omega
        have hstep : ψ.lin (MvPolynomial.monomial m 1) = ψ.lin (MvPolynomial.monomial m' 1) := by
          have h0 := hbool_zero v₀ (MvPolynomial.monomial m'' 1) hm''_deg
          rw [← hdiff, map_sub] at h0
          exact sub_eq_zero.mp h0
        have hm'_sum : m'.sum (fun _ e => e) ≤ 3 * d := by
          have hsum_m : m.sum (fun _ e => e) = m'.sum (fun _ e => e) + 1 := by
            have hm_m' : m = m' + Finsupp.single v₀ 1 := by
              ext v; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              by_cases hv : v = v₀
              · subst hv; simp; omega
              · simp [Ne.symm hv]
            conv_lhs => rw [hm_m']
            rw [Finsupp.sum_add_index' (by intro _; rfl) (by intro _ _ _; rfl)]
            simp
          omega
        have hex' : (∑ v ∈ m'.support, (m' v - 1)) = ex := by
          rw [hsupp_eq]
          have h1 := Finset.add_sum_erase m.support (fun v => m v - 1) hv₀
          have h2 := Finset.add_sum_erase m.support (fun v => m' v - 1) hv₀
          have heq_rest : ∑ v ∈ m.support.erase v₀, (m' v - 1) =
              ∑ v ∈ m.support.erase v₀, (m v - 1) := by
            refine Finset.sum_congr rfl fun v hv => ?_
            have hne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
            simp [m', Ne.symm hne]
          have hv0_val : m' v₀ = m v₀ - 1 := by simp [m']
          omega
        rw [hstep, ih m' hm'_sum hex', hsupp_eq]
    have hrhs_eq :
        toMvPoly (multilinearReduce p) =
        ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) * ∏ v ∈ m.support, MvPolynomial.X v := by
      change toMvPoly (∑ m ∈ p.support, Finsupp.single m.support (p.coeff m)) = _
      have hlin : ∀ s : Finset (V →₀ ℕ),
          toMvPoly (∑ m ∈ s, Finsupp.single m.support (p.coeff m)) =
          ∑ m ∈ s, MvPolynomial.C (p.coeff m) * ∏ v ∈ m.support, MvPolynomial.X v := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [toMvPoly_eq_sum]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          have hadd : ∀ (f g : MLPoly V (ZMod 2)), toMvPoly (f + g) = toMvPoly f + toMvPoly g := by
            intro f g; simp only [toMvPoly_eq_sum]
            rw [Finsupp.sum_add_index' (by intro _; simp) (by intro _ _ _; rw [map_add, add_mul])]
          rw [hadd]
          congr 1
          simp only [toMvPoly_eq_sum]
          rw [Finsupp.sum_single_index (by simp)]
      exact hlin p.support
    rw [hrhs_eq, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hsc1 : MvPolynomial.monomial m (p.coeff m) =
        p.coeff m • MvPolynomial.monomial m (1 : ZMod 2) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hsc2 :
        MvPolynomial.C (p.coeff m) *
          ∏ v ∈ m.support, (MvPolynomial.X v : MvPolynomial V (ZMod 2)) =
        p.coeff m • ∏ v ∈ m.support, MvPolynomial.X v := by
      rw [MvPolynomial.C_mul']
    rw [hsc1, hsc2, map_smul, map_smul, hmon_red m (le_trans (MvPolynomial.le_totalDegree hm) hp)]
  -- Apply `ψ.lin` to `∑ idx, toMvPoly (polyML idx) * (φ.get idx).toBoolPoly (ZMod 2)`:
  -- LHS is `0` by `ψ.map_mul_axiom`, while `hml_reduce` gives `ψ.lin (toMvPoly (single ∅ 1)) = 1`.
  have hsum_ml : (∑ idx : Fin φ.length, mulML (polyML idx) (clauseNegML (φ.get idx))) =
      Finsupp.single ∅ 1 := by
    apply eq_of_evalML_eq; intro x
    rw [evalML_single]
    simp only [Finset.notMem_empty, false_implies, implies_true, ↓reduceIte, one_mul]
    have hsum_eq :
        (∑ idx : Fin φ.length, mulML (polyML idx) (clauseNegML (φ.get idx))) =
        ∑ v : Fin (2 * L), ((dtLeaves (nodeT v)).map fun p =>
          (if p.2.isSome then (1 : ZMod 2) else 0) • termML (R := ZMod 2) p.1).sum := by
      simp only [polyML, mulML_finset_sum_left]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp_rw [mulML_list_sum_left]
      have hcomm : ∀ L' : List (List (Literal V) × Option (Fin φ.length)),
          (∀ p ∈ L', p ∈ dtLeaves (nodeT v)) →
          (∑ idx : Fin φ.length,
            (L'.map fun p => mulML (leafPoly v p idx) (clauseNegML (φ.get idx))).sum) =
          (L'.map fun p =>
            (if p.2.isSome then (1 : ZMod 2) else 0) • termML (R := ZMod 2) p.1).sum := by
        intro L' hL'
        induction L' with
        | nil => simp
        | cons p tl ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
          rw [ih fun q hq => hL' q (List.mem_cons_of_mem p hq)]
          congr 1
          cases hopt : p.2 with
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, zero_smul]
            refine Finset.sum_eq_zero fun idx _ => by simp [leafPoly, hopt, mulML_zero_left]
          | some idx₀ =>
            simp only [Option.isSome_some, ↓reduceIte, one_smul]
            rw [Finset.sum_eq_single idx₀]
            · by_cases h0 : termML (R := ZMod 2) p.1 = 0
              · simp [leafPoly, h0, mulML_zero_left]
              · have hc : p ∈ dtLeaves (nodeT v) ∧ p.2 = some idx₀ ∧ termML (R := ZMod 2) p.1 ≠ 0 :=
                  ⟨hL' p List.mem_cons_self, hopt, h0⟩
                have hlp_eq : leafPoly v p idx₀ =
                    termML (Classical.choose ((factor_termML_by_clause (R := ZMod 2) p.1
                      (φ.get idx₀) (hnd _ (List.get_mem _ _))
                      (fun x hsat => hT_corr v x idx₀
                        (by rw [dtLeaves_eval_eq_of_sat (nodeT v) hc.1 hsat, hc.2.1]))).resolve_left
                      hc.2.2)) := by
                  unfold leafPoly; exact dite_eq_left hc
                rw [hlp_eq]
                exact (Classical.choose_spec ((factor_termML_by_clause (R := ZMod 2) p.1
                  (φ.get idx₀) (hnd _ (List.get_mem _ _))
                  (fun x hsat => hT_corr v x idx₀
                    (by rw [dtLeaves_eval_eq_of_sat (nodeT v) hc.1 hsat, hc.2.1]))).resolve_left
                  hc.2.2)).1
            · intro idx _ hne
              have hnot :
                  ¬ (p ∈ dtLeaves (nodeT v) ∧ p.2 = some idx ∧
                    termML (R := ZMod 2) p.1 ≠ 0) :=
                fun h => by rw [hopt] at h; exact hne (Option.some.inj h.2.1.symm)
              simp [leafPoly, hnot, mulML_zero_left]
            · intro hnot; exact absurd (Finset.mem_univ idx₀) hnot
      simpa only [List.map_map, Function.comp_def] using hcomm (dtLeaves (nodeT v)) (fun _ h => h)
    rw [hsum_eq, evalML_sum]
    have hev : ∀ v : Fin (2 * L),
        evalML ((dtLeaves (nodeT v)).map fun p =>
          (if p.2.isSome then (1 : ZMod 2) else 0) • termML (R := ZMod 2) p.1).sum x =
        if ((nodeT v).eval x).isSome then (1 : ZMod 2) else 0 :=
      fun v => evalML_dtLeaves_sum (nodeT v) (fun o => if o.isSome then (1 : ZMod 2) else 0) x
    simp_rw [hev]
    exact hT_sum x
  have hdeg_toMv : ∀ p : MLPoly V (ZMod 2), (toMvPoly p).totalDegree ≤ degML p := by
    intro p
    simp only [toMvPoly_eq_sum]
    rw [Finsupp.sum]
    refine le_trans (totalDegree_sum_le _ _) ?_
    rw [Finset.sup_le_iff]
    intro S hS
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp only [MvPolynomial.totalDegree_C, zero_add]
    refine le_trans (totalDegree_prod_le S fun v => (MvPolynomial.X v : MvPolynomial V (ZMod 2))) ?_
    calc ∑ v ∈ S, (MvPolynomial.X v : MvPolynomial V (ZMod 2)).totalDegree
        ≤ ∑ _v ∈ S, 1 := Finset.sum_le_sum fun v _ =>
          (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
      _ = S.card := by simp
      _ ≤ degML p := degML_le_iff.mp le_rfl S hS
  have hleaf_len : ∀ (idx : Fin φ.length) (v : Fin (2 * L))
      (p : List (Literal V) × Option (Fin φ.length)),
      leafPoly v p idx ≠ 0 →
      (φ.get idx).length ≤ 3 * d ∧ degML (leafPoly v p idx) ≤ 3 * d - (φ.get idx).length := by
    intro idx v p hne
    unfold leafPoly at hne ⊢
    split_ifs at hne ⊢ with hc
    · set hfac := (factor_termML_by_clause (R := ZMod 2) p.1 (φ.get idx)
        (hnd _ (List.get_mem _ _))
        (fun x hsat => hT_corr v x idx
          (by rw [dtLeaves_eval_eq_of_sat (nodeT v) hc.1 hsat, hc.2.1]))).resolve_left hc.2.2
      have hspec := (Classical.choose_spec hfac).2
      have hpl := dtLeaves_path_length_le (nodeT v) hc.1
      have hTd := hT_depth v
      refine ⟨by omega, le_trans (degML_termML_le _) (by omega)⟩
    · exact absurd rfl hne
  have hterm_deg : ∀ idx : Fin φ.length,
      (toMvPoly (polyML idx) * (φ.get idx).toBoolPoly (ZMod 2)).totalDegree ≤ 3 * d := by
    intro idx
    by_cases h0 : polyML idx = 0
    · simp [h0, toMvPoly_eq_sum]
    · have hex_ne : ∃ v : Fin (2 * L), ∃ p ∈ dtLeaves (nodeT v), leafPoly v p idx ≠ 0 := by
        by_contra hall; push Not at hall
        apply h0
        refine Finset.sum_eq_zero fun v _ => List.sum_eq_zero fun r hr => ?_
        rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
        exact hall v p hp
      rcases hex_ne with ⟨v₀, p₀, _, hp₀⟩
      have hcl_le : (φ.get idx).length ≤ 3 * d := (hleaf_len idx v₀ p₀ hp₀).1
      have hdp : degML (polyML idx) ≤ 3 * d - (φ.get idx).length := by
        refine degML_finset_sum_le Finset.univ _ _ fun v _ => ?_
        refine degML_list_sum_le _ _ fun r hr => ?_
        rcases List.mem_map.mp hr with ⟨p, _, rfl⟩
        by_cases hp0 : leafPoly v p idx = 0
        · simp [hp0, degML_eq_sup]
        · exact (hleaf_len idx v p hp0).2
      have h1 := MvPolynomial.totalDegree_mul (toMvPoly (polyML idx))
        ((φ.get idx).toBoolPoly (ZMod 2))
      have h2 := hdeg_toMv (polyML idx)
      have h3 := Clause.totalDegree_toBoolPoly_le (R := ZMod 2) (φ.get idx)
      omega
  have hlhs_zero :
      ψ.lin (∑ idx : Fin φ.length,
        toMvPoly (polyML idx) * (φ.get idx).toBoolPoly (ZMod 2)) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun idx _ => ?_
    by_cases h0 : polyML idx = 0
    · simp [h0, toMvPoly_eq_sum]
    · have hmem : (φ.get idx).toBoolPoly (ZMod 2) ∈
          φ.toBoolPolys (ZMod 2) ++ Algebraic.boolAxioms V (ZMod 2) :=
        List.mem_append_left _ (List.mem_map.mpr ⟨φ.get idx, List.get_mem _ _, rfl⟩)
      have hex_ne : ∃ v : Fin (2 * L), ∃ p ∈ dtLeaves (nodeT v), leafPoly v p idx ≠ 0 := by
        by_contra hall; push Not at hall
        apply h0
        refine Finset.sum_eq_zero fun v _ => List.sum_eq_zero fun r hr => ?_
        rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
        exact hall v p hp
      rcases hex_ne with ⟨v₀, p₀, _, hp₀⟩
      have hcl_le : (φ.get idx).length ≤ 3 * d := (hleaf_len idx v₀ p₀ hp₀).1
      have hdp : degML (polyML idx) ≤ 3 * d - (φ.get idx).length := by
        refine degML_finset_sum_le Finset.univ _ _ fun v _ => degML_list_sum_le _ _ fun r hr => ?_
        rcases List.mem_map.mp hr with ⟨p, _, rfl⟩
        by_cases hp0 : leafPoly v p idx = 0
        · simp [hp0, degML_eq_sup]
        · exact (hleaf_len idx v p hp0).2
      have h1 := hdeg_toMv (polyML idx)
      have h2 := Clause.totalDegree_toBoolPoly_le (R := ZMod 2) (φ.get idx)
      exact ψ.map_mul_axiom _ hmem (toMvPoly (polyML idx)) (by omega)
  have hsum_deg :
      (∑ idx : Fin φ.length, toMvPoly (polyML idx) * (φ.get idx).toBoolPoly (ZMod 2)).totalDegree ≤
        3 * d := by
    refine le_trans (totalDegree_sum_le _ _) ?_
    rw [Finset.sup_le_iff]; intro idx _; exact hterm_deg idx
  have hred_eq :
      multilinearReduce (∑ idx : Fin φ.length,
        toMvPoly (polyML idx) * (φ.get idx).toBoolPoly (ZMod 2)) =
      Finsupp.single ∅ 1 := by
    apply eq_of_evalML_eq; intro x
    rw [evalML_multilinearReduce, ← hsum_ml, evalML_sum, map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [map_mul, eval_toMvPoly_bitPoint, Clause.eval_toBoolPoly, evalML_mulML, evalML_clauseNegML]
  have h1eq0 : (1 : ZMod 2) = 0 := by
    have h1 := hml_reduce _ hsum_deg
    rw [hlhs_zero, hred_eq] at h1
    have hto : toMvPoly (Finsupp.single (∅ : Finset V) (1 : ZMod 2)) = 1 := by
      simp [toMvPoly_eq_sum]
    rw [hto, ψ.map_one] at h1
    exact h1.symm
  exact one_ne_zero h1eq0

/-- `Res → SoD` (`PLS^{dt}`, Buss–Kolodziejczyk–Thapen 2014, `main.tex:429, 1814`): every
Resolution refutation of `φ` of length `L` and max width `w` yields a depth-`(w + 1)` `SoD_L`
pointer formulation of `S(φ)`. -/
public theorem res_to_sod_ptrFormulation {V : Type*} [DecidableEq V] {φ : CNF V}
    (hφ : ¬ φ.Satisfiable) {ls : List (Clause V)} (hls : φ.IsProof ls) (hnil : [] ∈ ls) :
    have : NeZero ls.length := ⟨by intro h; simp [List.eq_nil_of_length_eq_zero h] at hnil⟩
    ∃ F : SoDPtrFormulation (searchProblemOfCNF φ hφ) ls.length,
      F.HasDepth (maxClauseWidth ls + 1) := by
  classical
  have hlen_pos : 0 < ls.length := List.length_pos_of_mem hnil
  have : NeZero ls.length := ⟨by omega⟩
  -- Build a trimmed prefix ending at `[]` so the top clause `ls'[0] = []`!
  -- Actually we can work directly with a subproof `P` of length `L ≤ ls.length` where `P.head =
  -- []`,
  -- or pad to `ls.length` by keeping `(0, 0)` at `[]`!
  -- Even simpler: index clauses by `c_j := if j.val = 0 then [] else ls.get (ls.length - 1 - j)`?
  -- Wait: if `[]` is at position `p0 : Fin ls.length` in `ls`, take `P := ls.drop p0.val`!
  -- Wait: `CNF.IsProof` prepends new clauses at the HEAD (`c :: ls` is a proof when `ls` is a proof
  -- and `c` is in `φ` or a resolvent of two elements of `ls`)!
  -- Check: `IsProof (ls.drop k)` holds for EVERY `k`, AND if `ls[p0] = []`, then `(ls.drop p0)[0] =
  -- []`!
  have hdrop_proof : ∀ (k : ℕ) (L' : List (Clause V)), φ.IsProof L' → φ.IsProof (L'.drop k) := by
    intro k
    induction k with
    | zero => intro L' h; simpa using h
    | succ k ih =>
      intro L' h
      cases L' with
      | nil => simp only [List.drop_nil]; exact CNF.IsProof.nil
      | cons c tl =>
        simp only [List.drop_succ_cons]
        have htl : φ.IsProof tl := by cases h <;> assumption
        exact ih tl htl
  obtain ⟨p0, hp0⟩ := List.mem_iff_get.mp hnil
  let P := ls.drop p0.val
  have hP_proof : φ.IsProof P := hdrop_proof p0.val ls hls
  have hP_len_pos : 0 < P.length := by simp only [P, List.length_drop]; omega
  have hP_len_le : P.length ≤ ls.length := by simp only [P, List.length_drop]; omega
  have hP_head : P.get ⟨0, hP_len_pos⟩ = [] := by
    have hget : P[0] = ls[p0.val] := by simp [P]
    simpa [List.get_eq_getElem] using hget.trans hp0
  have hP_step : ∀ (j : Fin P.length),
      (∃ idx : Fin φ.length, φ.get idx = P.get j) ∨
      ∃ (j₁ j₂ : Fin P.length) (v : V), j.val < j₁.val ∧ j.val < j₂.val ∧
        (v, true) ∈ P.get j₁ ∧ (v, false) ∈ P.get j₂ ∧
        P.get j = Clause.resolvent (P.get j₁) (P.get j₂) v := by
    intro j
    have hdrop_j : φ.IsProof (P.drop j.val) := hdrop_proof j.val P hP_proof
    have hcons : P.drop j.val = P.get j :: P.drop (j.val + 1) := by
      rw [List.drop_eq_getElem_cons j.isLt]; rfl
    generalize hcur : P.get j = cur at hcons
    rw [hcons] at hdrop_j
    cases hdrop_j with
    | mem _ hmem =>
      rcases List.mem_iff_get.mp hmem with ⟨idx, hidx⟩
      exact Or.inl ⟨idx, hidx⟩
    | @resolvent _ c₁ c₂ v _ hc1 hc2 ht hf =>
      rcases List.mem_iff_get.mp hc1 with ⟨k₁, hk₁⟩
      rcases List.mem_iff_get.mp hc2 with ⟨k₂, hk₂⟩
      have hj1 : j.val + 1 + k₁.val < P.length := by
        have := k₁.isLt; simp only [List.length_drop] at this; omega
      have hj2 : j.val + 1 + k₂.val < P.length := by
        have := k₂.isLt; simp only [List.length_drop] at this; omega
      have hget1 : P.get ⟨j.val + 1 + k₁.val, hj1⟩ = c₁ := by
        simpa [List.get_eq_getElem] using hk₁
      have hget2 : P.get ⟨j.val + 1 + k₂.val, hj2⟩ = c₂ := by
        simpa [List.get_eq_getElem] using hk₂
      exact Or.inr ⟨⟨j.val + 1 + k₁.val, hj1⟩, ⟨j.val + 1 + k₂.val, hj2⟩, v,
        by dsimp; omega, by dsimp; omega, hget1 ▸ ht, hget2 ▸ hf, by rw [hget1, hget2]⟩
  have hP_width : ∀ (j : Fin P.length), (P.get j).width ≤ maxClauseWidth ls := by
    intro j
    have hmem : P.get j ∈ ls := List.mem_of_mem_drop (List.get_mem P j)
    have hmax : ∀ (L' : List (Clause V)) (c : Clause V), c ∈ L' → c.width ≤ maxClauseWidth L' := by
      intro L' c hc; induction L' with
      | nil => simp at hc
      | cons a tl ih =>
        simp only [maxClauseWidth_eq_foldr, List.foldr_cons]
        rcases List.mem_cons.mp hc with rfl | hc
        · exact le_max_left _ _
        · exact le_trans (ih hc) (le_max_right _ _)
    exact hmax ls (P.get j) hmem
  -- Define `SoD_{ls.length}` pointer formulation:
  -- Columns `j < P.length` correspond to clauses `P.get j`; `j ≥ P.length` are inactive.
  let fallbackIdx : Fin φ.length :=
    Classical.choose ((searchProblemOfCNF φ hφ).total fun _ => false)
  let clauseDT (c : Clause V) : DecisionTree V Bool :=
    DecisionTree.queryAll (fun x => !c.eval x) (c.map Prod.fst).dedup (fun _ => false)
  have hclauseDT_eval : ∀ (c : Clause V) (x : V → Bool),
      (clauseDT c).eval x = !c.eval x := fun c x => by
    simp only [clauseDT, DecisionTree.eval_queryAll]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Clause.eval_eq_true_iff]
    constructor <;> rintro ⟨l, hl, hxl⟩ <;>
      have hmem : l.1 ∈ (c.map Prod.fst).dedup :=
        List.mem_dedup.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
    · exact ⟨l, hl, by simpa [hmem] using hxl⟩
    · exact ⟨l, hl, by simpa [hmem] using hxl⟩
  have hclauseDT_depth : ∀ (c : Clause V), (clauseDT c).depth ≤ c.width := fun c => by
    refine le_trans (DecisionTree.depth_queryAll_le _ _ _) ?_
    have hsub : ((c.map Prod.fst).dedup).toFinset ⊆ c.toFinset.image Prod.fst := by
      intro v hv; simp only [List.mem_toFinset, List.mem_dedup, List.mem_map] at hv
      rcases hv with ⟨l, hl, rfl⟩
      exact Finset.mem_image.mpr ⟨l, List.mem_toFinset.mpr hl, rfl⟩
    calc ((c.map Prod.fst).dedup).length = ((c.map Prod.fst).dedup).toFinset.card :=
          (List.toFinset_card_of_nodup (List.nodup_dedup _)).symm
      _ ≤ (c.toFinset.image Prod.fst).card := Finset.card_le_card hsub
      _ ≤ c.toFinset.card := Finset.card_image_le
  let succDT (u : Fin ls.length × Fin ls.length) : DecisionTree V (Option (Fin ls.length)) :=
    let r := u.1
    let j := u.2
    if hj : j.val < P.length then
      let jP : Fin P.length := ⟨j.val, hj⟩
      if hax : ∃ idx : Fin φ.length, φ.get idx = P.get jP then
        (clauseDT (P.get jP)).map fun fals => if fals then some j else none
      else if hrj : r.val ≤ j.val then
        let step := (hP_step jP).resolve_left hax
        let j₁ := Classical.choose step
        let j₂ := Classical.choose (Classical.choose_spec step)
        let v := Classical.choose (Classical.choose_spec (Classical.choose_spec step))
        (clauseDT (P.get jP)).bind fun fals =>
          if fals then
            DecisionTree.node v
              (DecisionTree.leaf (some ⟨j₁.val, lt_of_lt_of_le j₁.isLt hP_len_le⟩))
              (DecisionTree.leaf (some ⟨j₂.val, lt_of_lt_of_le j₂.isLt hP_len_le⟩))
          else DecisionTree.leaf none
      else DecisionTree.leaf none
    else DecisionTree.leaf none
  let solDT (u : Fin ls.length × Fin ls.length) : DecisionTree V (Fin φ.length) :=
    if hj : u.2.val < P.length then
      let jP : Fin P.length := ⟨u.2.val, hj⟩
      if hax : ∃ idx : Fin φ.length, φ.get idx = P.get jP then
        DecisionTree.leaf (Classical.choose hax)
      else DecisionTree.leaf fallbackIdx
    else DecisionTree.leaf fallbackIdx
  refine ⟨{
    succ := succDT
    sol := solDT
    correct := fun x u hu => by
      let y : SoDVar ls.length → Bool := fun (w, t) =>
        encodeOpt ls.length (ptrBits ls.length) ((succDT w).eval x) t
      have hsod : ∀ w, sodSucc y w = (succDT w).eval x := fun w => by
        simp only [sodSucc_eq_decodeOpt]
        exact decodeOpt_encodeOpt (lt_two_pow_ptrBits ls.length) _
      -- Check active condition:
      have hact_iff : ∀ (r j : Fin ls.length),
          sodActive y (r, j) ↔
          ∃ hj : j.val < P.length, (P.get ⟨j.val, hj⟩).eval x = false ∧
            ((∃ idx : Fin φ.length, φ.get idx = P.get ⟨j.val, hj⟩) ∨ r.val ≤ j.val) := by
        intro r j
        rw [sodActive_iff, hsod]
        unfold succDT
        by_cases hj : j.val < P.length
        · conv_lhs => simp only [hj, ↓reduceDIte]
          by_cases hax : ∃ idx : Fin φ.length, φ.get idx = P.get ⟨j.val, hj⟩
          · conv_lhs => simp only [hax, ↓reduceDIte, DecisionTree.eval_map, hclauseDT_eval]
            cases hce : (P.get ⟨j.val, hj⟩).eval x
            · simp only [Bool.not_false, ↓reduceIte, Option.isSome_some]
              exact ⟨fun _ => ⟨hj, hce, Or.inl hax⟩, fun _ => trivial⟩
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.isSome_none,
                false_iff, not_exists]
              intro _ h; rw [hce] at h; exact Bool.false_ne_true h.1.symm
          · conv_lhs => simp only [hax, ↓reduceDIte]
            by_cases hrj : r.val ≤ j.val
            · conv_lhs => simp only [hrj, ↓reduceDIte, DecisionTree.eval_bind, hclauseDT_eval]
              cases hce : (P.get ⟨j.val, hj⟩).eval x
              · simp only [Bool.not_false, ↓reduceIte, DecisionTree.eval_node,
                  DecisionTree.eval_leaf]
                cases x _ <;>
                  exact ⟨fun _ => ⟨hj, hce, Or.inr hrj⟩, fun _ => by simp⟩
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, DecisionTree.eval_leaf,
                  Option.isSome_none, false_iff, not_exists]
                intro _ h; rw [hce] at h; exact Bool.false_ne_true h.1.symm
            · simp only [hrj, ↓reduceDIte, DecisionTree.eval_leaf, Option.isSome_none,
                Bool.false_eq_true, false_iff, not_exists]
              rintro _ ⟨_, hax' | hrj'⟩
              · exact hax hax'
              · exact hrj'.elim
        · simp [hj, DecisionTree.eval_leaf]
      rcases hu with ⟨hr0, hj0, hna⟩ | ⟨hrlast, hact⟩ | ⟨hrlt, k, hsk, hna⟩
      · -- `(0, 0)` inactive: impossible since `P.get 0 = []` is always falsified and `0 ≤ 0`!
        exfalso; apply hna
        rw [hact_iff]
        have hjlt : u.2.val < P.length := by omega
        refine ⟨hjlt, ?_, Or.inr (by omega)⟩
        have h0eq : (⟨u.2.val, hjlt⟩ : Fin P.length) = ⟨0, hP_len_pos⟩ := Fin.ext hj0
        rw [h0eq, hP_head]; simp
      · -- Last row `r = ls.length - 1` active: must be a falsified axiom of `φ`.
        rw [hact_iff] at hact
        rcases hact with ⟨hj, hfals, hax | hrj⟩
        · change (φ.get ((solDT u).eval x)).eval x = false
          simp only [solDT, hj, ↓reduceDIte, hax, DecisionTree.eval_leaf]
          rw [Classical.choose_spec hax]; exact hfals
        · by_cases hax : ∃ idx : Fin φ.length, φ.get idx = P.get ⟨u.2.val, hj⟩
          · change (φ.get ((solDT u).eval x)).eval x = false
            simp only [solDT, hj, ↓reduceDIte, hax, DecisionTree.eval_leaf]
            rw [Classical.choose_spec hax]; exact hfals
          · exfalso
            rcases (hP_step ⟨u.2.val, hj⟩).resolve_left hax with ⟨j₁, _, _, hlt1, _⟩
            dsimp at hlt1
            have := j₁.isLt; omega
      · -- Proper sink: impossible!
        exfalso
        rw [hsod] at hsk
        unfold succDT at hsk
        by_cases hj : u.2.val < P.length
        · simp only [hj, ↓reduceDIte] at hsk
          by_cases hax : ∃ idx : Fin φ.length, φ.get idx = P.get ⟨u.2.val, hj⟩
          · simp only [hax, ↓reduceDIte, DecisionTree.eval_map, hclauseDT_eval] at hsk
            cases hf : (P.get ⟨u.2.val, hj⟩).eval x
            · simp only [hf, Bool.not_false, ↓reduceIte, Option.some.injEq] at hsk
              subst hsk
              exact hna ((hact_iff _ _).mpr ⟨hj, hf, Or.inl hax⟩)
            · simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsk
              cases hsk
          · simp only [hax, ↓reduceDIte] at hsk
            by_cases hrj : u.1.val ≤ u.2.val
            · simp only [hrj, ↓reduceDIte, DecisionTree.eval_bind, hclauseDT_eval] at hsk
              cases hf : (P.get ⟨u.2.val, hj⟩).eval x
              · simp only [hf, Bool.not_false, ↓reduceIte, DecisionTree.eval_node,
                  DecisionTree.eval_leaf] at hsk
                set step := (hP_step ⟨u.2.val, hj⟩).resolve_left hax
                set j₁ := Classical.choose step
                set j₂ := Classical.choose (Classical.choose_spec step)
                set v := Classical.choose (Classical.choose_spec (Classical.choose_spec step))
                have hspec :=
                  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec step))
                rcases hspec with ⟨hlt1, hlt2, _, _, hres⟩
                dsimp only at hlt1 hlt2
                cases hxv : x v
                · rw [hxv] at hsk
                  have hk_eq : k.val = j₁.val := congrArg Fin.val (Option.some.inj hsk.symm)
                  have h1_fals : (P.get j₁).eval x = false := by
                    rw [← Bool.not_eq_true, Clause.eval_eq_true_iff]
                    rintro ⟨l, hl, hxl⟩
                    by_cases hlv : l = (v, true)
                    · subst hlv; simp [hxv] at hxl
                    · have hmem_res : l ∈ P.get ⟨u.2.val, hj⟩ := by
                        rw [hres]; exact List.mem_append_left _
                          (List.mem_filter.mpr ⟨hl, decide_eq_true hlv⟩)
                      have hct : (P.get ⟨u.2.val, hj⟩).eval x = true :=
                        (Clause.eval_eq_true_iff x _).mpr ⟨l, hmem_res, hxl⟩
                      rw [hf] at hct; exact Bool.false_ne_true hct
                  apply hna; rw [hact_iff]
                  refine ⟨by omega, ?_, Or.inr (by dsimp; omega)⟩
                  have hfeq : (⟨k.val, by omega⟩ : Fin P.length) = j₁ := Fin.ext hk_eq
                  rwa [hfeq]
                · rw [hxv] at hsk
                  have hk_eq : k.val = j₂.val := congrArg Fin.val (Option.some.inj hsk.symm)
                  have h2_fals : (P.get j₂).eval x = false := by
                    rw [← Bool.not_eq_true, Clause.eval_eq_true_iff]
                    rintro ⟨l, hl, hxl⟩
                    by_cases hlv : l = (v, false)
                    · subst hlv; simp [hxv] at hxl
                    · have hmem_res : l ∈ P.get ⟨u.2.val, hj⟩ := by
                        rw [hres]; exact List.mem_append_right _
                          (List.mem_filter.mpr ⟨hl, decide_eq_true hlv⟩)
                      have hct : (P.get ⟨u.2.val, hj⟩).eval x = true :=
                        (Clause.eval_eq_true_iff x _).mpr ⟨l, hmem_res, hxl⟩
                      rw [hf] at hct; exact Bool.false_ne_true hct
                  apply hna; rw [hact_iff]
                  refine ⟨by omega, ?_, Or.inr (by dsimp; omega)⟩
                  have hfeq : (⟨k.val, by omega⟩ : Fin P.length) = j₂ := Fin.ext hk_eq
                  rwa [hfeq]
              · simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  DecisionTree.eval_leaf] at hsk
                cases hsk
            · simp [hrj, DecisionTree.eval_leaf] at hsk
        · simp [hj, DecisionTree.eval_leaf] at hsk
  }, ?_, ?_⟩
  · intro u
    dsimp only [succDT]
    split_ifs with hj hax hrj
    · rw [DecisionTree.depth_map]
      exact le_trans (hclauseDT_depth _) (le_trans (hP_width ⟨u.2.val, hj⟩) (Nat.le_succ _))
    · refine le_trans (DecisionTree.depth_bind_le _ _ (d := 1) fun fals => ?_) ?_
      · split_ifs
        · simp [DecisionTree.depth_node, DecisionTree.depth_leaf]
        · simp [DecisionTree.depth_leaf]
      · exact Nat.add_le_add_right (le_trans (hclauseDT_depth _) (hP_width ⟨u.2.val, hj⟩)) 1
    · simp [DecisionTree.depth_leaf]
    · simp [DecisionTree.depth_leaf]
  · intro u
    dsimp only [solDT]
    split_ifs <;> simp

end

end Papers.arxiv_2205_02168
