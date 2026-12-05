module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Amarilli, "Uniform Reliability for
   Unbounded Homomorphism-Closed Graph Queries", arXiv:2209.11177,
   https://arxiv.org/abs/2209.11177. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction.CountingTuring
public import Papers.arxiv_2209_11177.SaturatedBad
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `#P`-Hardness for Non-Iterable Critical Models (Section 5, Part III: Proposition 5.3)

Completes Section 5 and Appendix `apx:noniter` (`noniter.tex:942–1078`) of Antoine Amarilli,
*"Uniform Reliability for Unbounded Homomorphism-Closed Graph Queries"* (`arXiv:2209.11177`),
establishing **Proposition 5.3** (`uniformReliability_sharpPHard_of_nonIterable`): if a
homomorphism-closed query `Q` over a finite binary signature admits
a non-iterable critical model, then `uniformReliability Q` (`UR(Q)`) is `#P`-hard under
polynomial-time counting Turing reductions (`Cslib.Complexity.CountingTuringHard`), proved solely
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2209_11177

open PaperLib PaperLib.Computability
open Cslib.Complexity Polynomial Turing.MultiTapeTM

section NonIterable

variable {σ : Type} [DecidableEq σ]

/-- Exact correspondence between good subsets of `M.satActiveFacts G` and `λ,μ,ν-#PP2DNF` with
`λ = 2^{-Ψ_L}`, `μ = 2^{-Θ}`, `ν = 2^{-Ψ_R}` (`noniter.tex:1025–1043`). -/
theorem CriticalModel.card_good_satActiveFacts {Q : Query σ} (M : CriticalModel Q)
    (G : BipartiteGraph) :
    let ΨL := M.rawNonSatLeft.card
    let ΨR := M.rawNonSatRight.card
    let Θ := Q.criticalWeight
    let R := M.satActiveFacts G
    (((R.powerset.filter (M.IsGoodSat G)).card : ℚ) / (2 : ℚ) ^ R.card) =
      pp2dnfProb ((1 / 2 : ℚ) ^ ΨL) ((1 / 2 : ℚ) ^ Θ) ((1 / 2 : ℚ) ^ ΨR) G := by
  intro ΨL ΨR Θ R
  obtain ⟨hcL, hcR, hcE, hcAct⟩ := M.satActive_cards G
  let compU (K : DBInstance σ) : Finset ℕ := G.U.filter (M.IsLeftComplete K)
  let compV (K : DBInstance σ) : Finset ℕ := G.V.filter (M.IsRightComplete K)
  let compE (K : DBInstance σ) : Finset (ℕ × ℕ) := G.E.filter (M.IsEdgeCompleteSat K)
  have hgood_iff : ∀ K : DBInstance σ,
      M.IsGoodSat G K ↔ ((compU K ×ˢ compV K) ∩ compE K).Nonempty := fun K ↦ by
    rw [pp2dnf_event_iff G (Finset.filter_subset _ _)]
    simp only [isGoodSat_iff, compU, compV, Finset.mem_filter]
    exact exists_congr fun e ↦ ⟨fun ⟨he, l, r, c⟩ ↦ ⟨he, ⟨(G.valid he).1, l⟩,
      ⟨he, c⟩, (G.valid he).2, r⟩,
      fun ⟨he, ⟨_, l⟩, ⟨_, c⟩, _, r⟩ ↦ ⟨he, l, r, c⟩⟩
  -- Fiber count over `(U', V', E') ∈ G.U.powerset × G.V.powerset × G.E.powerset`
  have hblock_cnt {ι : Type} [DecidableEq ι] (A : Finset ι) (fam : ι → DBInstance σ) (c : ℕ)
      (hcard : ∀ x ∈ A, (fam x).card = c)
      (hpd : (A : Set ι).PairwiseDisjoint fam) (A' : Finset ι) (hA' : A' ⊆ A) :
      (((A.biUnion fam).powerset.filter fun K ↦ A.filter (fun x ↦ fam x ⊆ K) = A').card : ℚ) =
      (2 ^ c - 1 : ℚ) ^ (A.card - A'.card) := by
    induction A using Finset.induction_on generalizing A' with
    | empty =>
      rw [Finset.subset_empty.mp hA']; simp
    | @insert a A ha ih =>
      have hfam_a : (fam a).card = c := hcard a (Finset.mem_insert_self a A)
      have hd : Disjoint (fam a) (A.biUnion fam) := Finset.disjoint_left.mpr fun F hFa hFb ↦ by
        obtain ⟨b, hb, hFb'⟩ := Finset.mem_biUnion.mp hFb
        exact Finset.disjoint_left.mp
          (hpd (Finset.mem_insert_self a A) (Finset.mem_insert_of_mem hb)
            fun h ↦ ha (h ▸ hb)) hFa hFb'
      have hpdA := hpd.subset (Finset.subset_insert a A)
      have hcA : ∀ x ∈ A, (fam x).card = c := fun x hx ↦ hcard x (Finset.mem_insert_of_mem hx)
      set A₀ := A'.erase a
      have hA₀ : A₀ ⊆ A := fun x hx ↦
        (Finset.mem_insert.mp (hA' (Finset.mem_erase.mp hx).2)).resolve_left
          (Finset.mem_erase.mp hx).1
      let Pfirst : Finset (DBInstance σ) :=
        if a ∈ A' then {fam a} else (fam a).powerset.erase (fam a)
      let Psec := (A.biUnion fam).powerset.filter fun K₂ ↦ A.filter (fun x ↦ fam x ⊆ K₂) = A₀
      have hbij : ((insert a A).biUnion fam |>.powerset.filter
          fun K ↦ (insert a A).filter (fun x ↦ fam x ⊆ K) = A').card =
          (Pfirst ×ˢ Psec).card := by
        refine Finset.card_bij (fun K _ ↦ (K ∩ fam a, K ∩ A.biUnion fam))
          (fun K hK ↦ by
            obtain ⟨_, hfeq⟩ := Finset.mem_filter.mp hK
            rw [Finset.filter_insert] at hfeq
            have ha_iff : fam a ⊆ K ↔ a ∈ A' := by
              rw [← hfeq]; split_ifs with h <;> simp [h, ha]
            have hA_eq : A.filter (fun x ↦ fam x ⊆ K ∩ A.biUnion fam) = A₀ := by
              have hsub_iff : ∀ x ∈ A, fam x ⊆ K ∩ A.biUnion fam ↔ fam x ⊆ K := fun x hx ↦
                ⟨fun h ↦ h.trans Finset.inter_subset_left,
                 fun h ↦ Finset.subset_inter h (fun F hF ↦ Finset.mem_biUnion.mpr ⟨x, hx, hF⟩)⟩
              rw [Finset.filter_congr hsub_iff]
              dsimp only [A₀]; rw [← hfeq]
              by_cases hfa : fam a ⊆ K
              · rw [ite_eq_left hfa, Finset.erase_insert fun hm ↦ ha (Finset.mem_filter.mp hm).1]
              · rw [ite_eq_right hfa,
                  Finset.erase_eq_of_notMem fun hm ↦ ha (Finset.mem_filter.mp hm).1]
            refine Finset.mem_product.mpr ⟨?_, Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hA_eq⟩⟩
            dsimp [Pfirst]
            by_cases ha' : a ∈ A'
            · rw [ite_eq_left ha', Finset.mem_singleton]
              exact Finset.inter_eq_right.mpr (ha_iff.mpr ha')
            · rw [ite_eq_right ha', Finset.mem_erase]
              exact ⟨fun heq ↦ ha' (ha_iff.mp (heq ▸ Finset.inter_subset_left)),
                Finset.mem_powerset.mpr Finset.inter_subset_right⟩)
          (fun K₁ h₁ K₂ h₂ heq ↦ by
            have s1 := Finset.mem_powerset.mp (Finset.mem_filter.mp h₁).1
            have s2 := Finset.mem_powerset.mp (Finset.mem_filter.mp h₂).1
            rw [Finset.biUnion_insert] at s1 s2
            rw [← Finset.inter_eq_left.mpr s1, ← Finset.inter_eq_left.mpr s2,
              Finset.inter_union_distrib_left, Finset.inter_union_distrib_left,
              (Prod.mk.inj heq).1, (Prod.mk.inj heq).2])
          (fun ⟨K₁, K₂⟩ h ↦ by
            obtain ⟨hK₁, hK₂⟩ := Finset.mem_product.mp h
            obtain ⟨hK₂p, hA_eq⟩ := Finset.mem_filter.mp hK₂
            have s2 := Finset.mem_powerset.mp hK₂p
            have s1 : K₁ ⊆ fam a := by
              dsimp [Pfirst] at hK₁; split_ifs at hK₁
              · rw [Finset.mem_singleton.mp hK₁]
              · exact Finset.mem_powerset.mp (Finset.mem_erase.mp hK₁).2
            have hi1 : (K₁ ∪ K₂) ∩ fam a = K₁ := by
              have e1 : K₁ ∩ fam a = K₁ := Finset.inter_eq_left.mpr s1
              have e2 : K₂ ∩ fam a = ∅ :=
                Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left s2 hd.symm)
              simp only [Finset.union_inter_distrib_right, e1, e2, Finset.union_empty]
            have hi2 : (K₁ ∪ K₂) ∩ A.biUnion fam = K₂ := by
              have e1 : K₂ ∩ A.biUnion fam = K₂ := Finset.inter_eq_left.mpr s2
              have e2 : K₁ ∩ A.biUnion fam = ∅ :=
                Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left s1 hd)
              simp only [Finset.union_inter_distrib_right, e1, e2, Finset.empty_union]
            refine ⟨K₁ ∪ K₂, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
              (by rw [Finset.biUnion_insert]; exact Finset.union_subset_union s1 s2), ?_⟩,
              Prod.ext hi1 hi2⟩
            rw [Finset.filter_insert]
            have hA_eq' : A.filter (fun x ↦ fam x ⊆ K₁ ∪ K₂) = A₀ := by
              rw [← hA_eq]
              exact Finset.filter_congr fun x hx ↦
                ⟨fun hu ↦ hi2 ▸ Finset.subset_inter hu (fun F hF ↦ Finset.mem_biUnion.mpr ⟨x, hx,
                  hF⟩),
                 fun hk ↦ hk.trans Finset.subset_union_right⟩
            rw [hA_eq']
            dsimp [Pfirst] at hK₁
            by_cases ha' : a ∈ A'
            · rw [ite_eq_left ha', Finset.mem_singleton] at hK₁
              rw [ite_eq_left (hK₁ ▸ Finset.subset_union_left)]; exact Finset.insert_erase ha'
            · rw [ite_eq_right ha', Finset.mem_erase] at hK₁
              rw [ite_eq_right fun hu ↦
                hK₁.1 (Finset.Subset.antisymm s1 (hi1 ▸ Finset.subset_inter hu le_rfl))]
              exact Finset.erase_eq_of_notMem ha')
      rw [hbij, Finset.card_product, Nat.cast_mul, ih hcA hpdA A₀ hA₀]
      by_cases ha' : a ∈ A'
      · have hsub_eq : (insert a A).card - A'.card = A.card - A₀.card := by
          rw [Finset.card_insert_of_notMem ha, Finset.card_erase_of_mem ha']
          have := Finset.card_pos.mpr ⟨a, ha'⟩; omega
        simp [Pfirst, ha', hsub_eq]
      · have hA₀_eq : A₀ = A' := Finset.erase_eq_of_notMem ha'
        have hsub_eq : (insert a A).card - A'.card = (A.card - A'.card) + 1 := by
          rw [Finset.card_insert_of_notMem ha]
          have := Finset.card_le_card (hA₀_eq ▸ hA₀); omega
        have hc1 : ((Pfirst.card : ℕ) : ℚ) = (2 : ℚ) ^ c - 1 := by
          simp only [Pfirst, ite_eq_right ha',
            Finset.card_erase_of_mem (Finset.mem_powerset_self _),
            Finset.card_powerset, hfam_a]
          rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        rw [hc1, hA₀_eq, hsub_eq, pow_succ, mul_comm]
  set BL := G.U.biUnion M.satLeftVertexFacts
  set BR := G.V.biUnion M.satRightVertexFacts
  set BE := G.E.biUnion M.satEdgeFacts
  have hu1 (i : ℕ) : satU i % 5 = 1 := satU_mod_five i
  have hv2 (j : ℕ) : satV j % 5 = 2 := satV_mod_five j
  have hL1 {i : ℕ} {F : Fact σ} (h : F ∈ M.satLeftVertexFacts i) :
      (F.fst = satU i ∨ F.snd = satU i) ∧ F.fst % 5 ≠ 2 ∧ F.snd % 5 ≠ 2 := by
    rcases mod5_satLeft h with ⟨a, b | b⟩ | ⟨b, a⟩ <;>
      refine ⟨by tauto, ?_, ?_⟩ <;> simp [a, b]
  have hR2 {j : ℕ} {F : Fact σ} (h : F ∈ M.satRightVertexFacts j) :
      (F.fst = satV j ∨ F.snd = satV j) ∧ F.fst % 5 ≠ 1 ∧ F.snd % 5 ≠ 1 := by
    rcases mod5_satRight h with ⟨a, b | b⟩ | ⟨b, a⟩ <;>
      refine ⟨by tauto, ?_, ?_⟩ <;> simp [a, b]
  have hdL : (G.U : Set ℕ).PairwiseDisjoint M.satLeftVertexFacts := fun i₁ _ i₂ _ hne ↦
    Finset.disjoint_left.mpr fun F h1 h2 ↦ by
      rcases (hL1 h1).1 with a | a <;> rcases (hL1 h2).1 with c | c
      · exact hne (satU_inj.mp (a.symm.trans c))
      · rcases mod5_satLeft h2 with ⟨d, _⟩ | ⟨_, d⟩
        · exact hne (satU_inj.mp (a.symm.trans d))
        · simp [a] at d
      · rcases mod5_satLeft h1 with ⟨b, _⟩ | ⟨_, b⟩
        · exact hne (satU_inj.mp (b.symm.trans c))
        · simp [c] at b
      · exact hne (satU_inj.mp (a.symm.trans c))
  have hdR : (G.V : Set ℕ).PairwiseDisjoint M.satRightVertexFacts := fun j₁ _ j₂ _ hne ↦
    Finset.disjoint_left.mpr fun F h1 h2 ↦ by
      rcases (hR2 h1).1 with a | a <;> rcases (hR2 h2).1 with c | c
      · exact hne (satV_inj.mp (a.symm.trans c))
      · rcases mod5_satRight h2 with ⟨d, _⟩ | ⟨_, d⟩
        · exact hne (satV_inj.mp (a.symm.trans d))
        · simp [a] at d
      · rcases mod5_satRight h1 with ⟨b, _⟩ | ⟨_, b⟩
        · exact hne (satV_inj.mp (b.symm.trans c))
        · simp [c] at b
      · exact hne (satV_inj.mp (a.symm.trans c))
  have hdE : (G.E : Set (ℕ × ℕ)).PairwiseDisjoint M.satEdgeFacts := fun e₁ _ e₂ _ hne ↦
    Finset.disjoint_left.mpr fun F h1 h2 ↦ by
      rcases mod5_satEdge h1 with ⟨a, b⟩ | ⟨a, b⟩ <;>
        rcases mod5_satEdge h2 with ⟨c, d⟩ | ⟨c, d⟩
      · exact hne (Prod.ext (satU_inj.mp (a.symm.trans c)) (satV_inj.mp (b.symm.trans d)))
      · exact satU_ne_satV _ _ (a.symm.trans c)
      · exact satV_ne_satU _ _ (a.symm.trans c)
      · exact hne (Prod.ext (satU_inj.mp (b.symm.trans d)) (satV_inj.mp (a.symm.trans c)))
  have hdLR : Disjoint BL BR := Finset.disjoint_left.mpr fun F h1 h2 ↦ by
    obtain ⟨_, _, hi⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h2
    rcases (hR2 hj).1 with c | c
    · exact (hL1 hi).2.1 (c ▸ hv2 j)
    · exact (hL1 hi).2.2 (c ▸ hv2 j)
  have hdLRE : Disjoint (BL ∪ BR) BE := Finset.disjoint_left.mpr fun F h12 hE ↦ by
    obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hE
    rcases Finset.mem_union.mp h12 with h1 | h2
    · obtain ⟨_, _, hi⟩ := Finset.mem_biUnion.mp h1
      rcases mod5_satEdge he with ⟨_, d⟩ | ⟨c, _⟩
      · exact (hL1 hi).2.2 (d ▸ hv2 e.2)
      · exact (hL1 hi).2.1 (c ▸ hv2 e.2)
    · obtain ⟨_, _, hj⟩ := Finset.mem_biUnion.mp h2
      rcases mod5_satEdge he with ⟨c, _⟩ | ⟨_, d⟩
      · exact (hR2 hj).2.1 (c ▸ hu1 e.1)
      · exact (hR2 hj).2.2 (d ▸ hu1 e.1)
  have hcount : ((R.powerset.filter (M.IsGoodSat G)).card : ℚ) =
      ∑ U' ∈ G.U.powerset, ∑ V' ∈ G.V.powerset, ∑ E' ∈ G.E.powerset,
        if ((U' ×ˢ V') ∩ E').Nonempty then
          ((2 : ℚ) ^ ΨL - 1) ^ (G.U.card - U'.card) *
          ((2 : ℚ) ^ ΨR - 1) ^ (G.V.card - V'.card) *
          ((2 : ℚ) ^ Θ - 1) ^ (G.E.card - E'.card)
        else 0 := by
    have hpart : ((R.powerset.filter (M.IsGoodSat G)).card : ℚ) =
        ∑ U' ∈ G.U.powerset, ∑ V' ∈ G.V.powerset, ∑ E' ∈ G.E.powerset,
          if ((U' ×ˢ V') ∩ E').Nonempty then
            (((R.powerset.filter fun K ↦ compU K = U' ∧ compV K = V' ∧ compE K = E').card : ℕ) : ℚ)
          else 0 := by
      have h1 : ((R.powerset.filter (M.IsGoodSat G)).card : ℚ) =
          ∑ K ∈ R.powerset, if ((compU K ×ˢ compV K) ∩ compE K).Nonempty then 1 else 0 := by
        rw [← Finset.sum_filter, Finset.filter_congr fun K _ ↦ hgood_iff K]; simp
      rw [h1]
      have h2 : ∀ K ∈ R.powerset,
          (if ((compU K ×ˢ compV K) ∩ compE K).Nonempty then (1 : ℚ) else 0) =
          ∑ U' ∈ G.U.powerset, ∑ V' ∈ G.V.powerset, ∑ E' ∈ G.E.powerset,
            if ((U' ×ˢ V') ∩ E').Nonempty then
              if compU K = U' ∧ compV K = V' ∧ compE K = E' then 1 else 0
            else 0 := fun K _ ↦ by
        rw [Finset.sum_eq_single (compU K)
            (fun U' _ h ↦ Finset.sum_eq_zero fun _ _ ↦
              Finset.sum_eq_zero fun _ _ ↦ by simp [h.symm])
            (fun h ↦ absurd (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) h),
          Finset.sum_eq_single (compV K)
            (fun V' _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h.symm])
            (fun h ↦ absurd (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) h),
          Finset.sum_eq_single (compE K)
            (fun E' _ h ↦ by simp [h.symm])
            (fun h ↦ absurd (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) h)]
        simp
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun U' _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun V' _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun E' _ ↦ ?_
      by_cases hne' : ((U' ×ˢ V') ∩ E').Nonempty
      · simp only [ite_eq_left hne', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      · simp only [ite_eq_right hne', Finset.sum_const_zero]
    rw [hpart]
    refine Finset.sum_congr rfl fun U' hU' ↦ Finset.sum_congr rfl fun V' hV' ↦
      Finset.sum_congr rfl fun E' hE' ↦ ?_
    split_ifs
    · set PL := BL.powerset.filter fun K ↦ G.U.filter (M.IsLeftComplete K) = U'
      set PR := BR.powerset.filter fun K ↦ G.V.filter (M.IsRightComplete K) = V'
      set PE := BE.powerset.filter fun K ↦ G.E.filter (M.IsEdgeCompleteSat K) = E'
      have hprod : (R.powerset.filter fun K ↦ compU K = U' ∧ compV K = V' ∧ compE K = E').card =
          ((PL ×ˢ PR) ×ˢ PE).card := by
        refine Finset.card_bij (fun K _ ↦ ((K ∩ BL, K ∩ BR), K ∩ BE))
          (fun K hK ↦ by
            obtain ⟨_, eU, eV, eE⟩ := Finset.mem_filter.mp hK
            have cU : G.U.filter (M.IsLeftComplete (K ∩ BL)) = U' := by
              rw [← eU]; exact Finset.filter_congr fun i hi ↦
                ⟨fun h ↦ h.trans Finset.inter_subset_left,
                 fun h ↦ Finset.subset_inter h (fun F hF ↦ Finset.mem_biUnion.mpr ⟨i, hi, hF⟩)⟩
            have cV : G.V.filter (M.IsRightComplete (K ∩ BR)) = V' := by
              rw [← eV]; exact Finset.filter_congr fun j hj ↦
                ⟨fun h ↦ h.trans Finset.inter_subset_left,
                 fun h ↦ Finset.subset_inter h (fun F hF ↦ Finset.mem_biUnion.mpr ⟨j, hj, hF⟩)⟩
            have cE : G.E.filter (M.IsEdgeCompleteSat (K ∩ BE)) = E' := by
              rw [← eE]; exact Finset.filter_congr fun e he ↦
                ⟨fun h ↦ h.trans Finset.inter_subset_left,
                 fun h ↦ Finset.subset_inter h (fun F hF ↦ Finset.mem_biUnion.mpr ⟨e, he, hF⟩)⟩
            exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, cU⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, cV⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, cE⟩⟩)
          (fun K₁ h₁ K₂ h₂ heq ↦ by
            have s1 := Finset.mem_powerset.mp (Finset.mem_filter.mp h₁).1
            have s2 := Finset.mem_powerset.mp (Finset.mem_filter.mp h₂).1
            have e12 := Prod.mk.inj (Prod.mk.inj heq).1
            have e3 := (Prod.mk.inj heq).2
            rw [← Finset.inter_eq_left.mpr s1, ← Finset.inter_eq_left.mpr s2]
            change K₁ ∩ (BL ∪ BR ∪ BE) = K₂ ∩ (BL ∪ BR ∪ BE)
            simp only [Finset.inter_union_distrib_left, e12.1, e12.2, e3])
          (fun ⟨⟨KL, KR⟩, KE⟩ h ↦ by
            obtain ⟨hLR, hKE⟩ := Finset.mem_product.mp h
            obtain ⟨hKL, hKR⟩ := Finset.mem_product.mp hLR
            obtain ⟨sLp, eU⟩ := Finset.mem_filter.mp hKL
            obtain ⟨sRp, eV⟩ := Finset.mem_filter.mp hKR
            obtain ⟨sEp, eE⟩ := Finset.mem_filter.mp hKE
            have sL := Finset.mem_powerset.mp sLp; have sR := Finset.mem_powerset.mp sRp
            have sE := Finset.mem_powerset.mp sEp
            have iL : (KL ∪ KR ∪ KE) ∩ BL = KL := by
              have e1 : KL ∩ BL = KL := Finset.inter_eq_left.mpr sL
              have e2 : KR ∩ BL = ∅ :=
                Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left sR hdLR.symm)
              have e3 : KE ∩ BL = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
                (Finset.disjoint_of_subset_left sE (hdLRE.mono_left Finset.subset_union_left).symm)
              simp only [Finset.union_inter_distrib_right, e1, e2, e3, Finset.union_empty]
            have iR : (KL ∪ KR ∪ KE) ∩ BR = KR := by
              have e1 : KR ∩ BR = KR := Finset.inter_eq_left.mpr sR
              have e2 : KL ∩ BR = ∅ :=
                Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left sL hdLR)
              have e3 : KE ∩ BR = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
                (Finset.disjoint_of_subset_left sE (hdLRE.mono_left Finset.subset_union_right).symm)
              simp only [Finset.union_inter_distrib_right, e1, e2, e3, Finset.empty_union,
                Finset.union_empty]
            have iE : (KL ∪ KR ∪ KE) ∩ BE = KE := by
              have e1 : KE ∩ BE = KE := Finset.inter_eq_left.mpr sE
              have e2 : (KL ∪ KR) ∩ BE = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
                (Finset.disjoint_of_subset_left (Finset.union_subset_union sL sR) hdLRE)
              simp only [Finset.union_inter_distrib_right, e1, e2, Finset.empty_union]
            refine ⟨KL ∪ KR ∪ KE, Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr (Finset.union_subset_union
                (Finset.union_subset_union sL sR) sE), ?_, ?_, ?_⟩,
              Prod.ext (Prod.ext iL iR) iE⟩
            · rw [← eU]; exact Finset.filter_congr fun i hi ↦
                ⟨fun hu ↦ iL ▸ Finset.subset_inter hu (fun F hF ↦ Finset.mem_biUnion.mpr ⟨i, hi,
                  hF⟩),
                 fun hk ↦ hk.trans (Finset.subset_union_left.trans Finset.subset_union_left)⟩
            · rw [← eV]; exact Finset.filter_congr fun j hj ↦
                ⟨fun hu ↦ iR ▸ Finset.subset_inter hu (fun F hF ↦ Finset.mem_biUnion.mpr ⟨j, hj,
                  hF⟩),
                 fun hk ↦ hk.trans (Finset.subset_union_right.trans Finset.subset_union_left)⟩
            · rw [← eE]; exact Finset.filter_congr fun e he ↦
                ⟨fun hu ↦ iE ▸ Finset.subset_inter hu (fun F hF ↦ Finset.mem_biUnion.mpr ⟨e, he,
                  hF⟩),
                 fun hk ↦ hk.trans Finset.subset_union_right⟩)
      rw [hprod, Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul]
      have hPL : (PL.card : ℚ) = (2 ^ ΨL - 1 : ℚ) ^ (G.U.card - U'.card) := by
        rw [show PL = BL.powerset.filter (fun K ↦
            G.U.filter (fun i ↦ M.satLeftVertexFacts i ⊆ K) = U') from
          Finset.filter_congr fun K _ ↦ by
            rw [show G.U.filter (M.IsLeftComplete K) =
              G.U.filter (fun i ↦ M.satLeftVertexFacts i ⊆ K) from
              Finset.filter_congr fun _ _ ↦ Iff.rfl]]
        exact hblock_cnt G.U M.satLeftVertexFacts ΨL (fun i _ ↦ hcL i) hdL U'
          (Finset.mem_powerset.mp hU')
      have hPR : (PR.card : ℚ) = (2 ^ ΨR - 1 : ℚ) ^ (G.V.card - V'.card) := by
        rw [show PR = BR.powerset.filter (fun K ↦
            G.V.filter (fun j ↦ M.satRightVertexFacts j ⊆ K) = V') from
          Finset.filter_congr fun K _ ↦ by
            rw [show G.V.filter (M.IsRightComplete K) =
              G.V.filter (fun j ↦ M.satRightVertexFacts j ⊆ K) from
              Finset.filter_congr fun _ _ ↦ Iff.rfl]]
        exact hblock_cnt G.V M.satRightVertexFacts ΨR (fun j _ ↦ hcR j) hdR V'
          (Finset.mem_powerset.mp hV')
      have hPE : (PE.card : ℚ) = (2 ^ Θ - 1 : ℚ) ^ (G.E.card - E'.card) := by
        rw [show PE = BE.powerset.filter (fun K ↦
            G.E.filter (fun e ↦ M.satEdgeFacts e ⊆ K) = E') from
          Finset.filter_congr fun K _ ↦ by
            rw [show G.E.filter (M.IsEdgeCompleteSat K) =
              G.E.filter (fun e ↦ M.satEdgeFacts e ⊆ K) from
              Finset.filter_congr fun _ _ ↦ Iff.rfl]]
        exact hblock_cnt G.E M.satEdgeFacts Θ (fun e _ ↦ hcE e) hdE E'
          (Finset.mem_powerset.mp hE')
      rw [hPL, hPR, hPE]
    · rfl
  rw [pp2dnfProb_dyadic, hcount, hcAct]

/-- Explicit list enumeration of `M.saturatedCoding G q` used to certify polynomial-time
computability. -/
private noncomputable def CriticalModel.saturatedCodingList {Q : Query σ} (M : CriticalModel Q)
    (G : BipartiteGraph) (q : ℕ) : List (Fact σ) :=
  let sigL := M.edgeSig.toList
  (((M.satBaseFacts.toList ++
    (((List.range q).flatMap fun p ↦ M.rawSatType1.toList.map (Fact.map (M.satEmbed q 0 0 p))) ++
     ((List.range q).flatMap fun p ↦ (G.U.sort (· ≤ ·)).flatMap fun i ↦
       (M.satT.toList.map fun a ↦ sigL.map fun l ↦
         if l.2 then (⟨l.1, satU i, satTC q a p⟩ : Fact σ)
         else ⟨l.1, satTC q a p, satU i⟩).flatten) ++
     ((List.range q).flatMap fun p ↦ (G.V.sort (· ≤ ·)).flatMap fun j ↦
       (M.satW.toList.map fun b ↦ sigL.map fun l ↦
         if l.2 then (⟨l.1, satWC q b p, satV j⟩ : Fact σ)
         else ⟨l.1, satV j, satWC q b p⟩).flatten))) ++
    (((G.U.sort (· ≤ ·)).flatMap fun i ↦
       M.rawNonSatLeft.toList.map (Fact.map fun x ↦ if x = M.u then satU i else satBase x)) ++
     ((G.V.sort (· ≤ ·)).flatMap fun j ↦
       M.rawNonSatRight.toList.map (Fact.map fun x ↦ if x = M.v then satV j else satBase x)))) ++
   ((G.E.sort prodNatLe).flatMap fun e ↦
     sigL.map fun l ↦ if l.2 then (⟨l.1, satU e.1, satV e.2⟩ : Fact σ)
       else ⟨l.1, satV e.2, satU e.1⟩))

private theorem CriticalModel.saturatedCodingList_toFinset {Q : Query σ} (M : CriticalModel Q)
    (G : BipartiteGraph) (q : ℕ) :
    (M.saturatedCodingList G q).toFinset = M.saturatedCoding G q := by
  ext F
  simp only [saturatedCodingList, List.mem_toFinset, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_range, List.mem_flatten, Finset.mem_toList, Finset.mem_sort,
    mem_saturatedCoding, mem_satAllFacts, mem_satCopy, mem_satActiveFacts,
    mem_satLeftVertexFacts, mem_satRightVertexFacts, mem_satEdgeFacts, mem_instantiateEdgeType,
    Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro (((hB | ((⟨p, hp, K, hK, rfl⟩ | ⟨p, hp, i, hi, _, ⟨a, ha, rfl⟩, hFl⟩) |
        ⟨p, hp, j, hj, _, ⟨b, hb, rfl⟩, hFl⟩)) |
        (⟨i, hi, K, hK, rfl⟩ | ⟨j, hj, K, hK, rfl⟩)) | ⟨i, j, he, l, b', hl, rfl⟩)
    · exact Or.inl hB
    · exact Or.inr (Or.inl ⟨p, hp, Or.inl ⟨K, hK, rfl⟩⟩)
    · obtain ⟨⟨l, b'⟩, hl, rfl⟩ := List.mem_map.mp hFl
      exact Or.inr (Or.inl ⟨p, hp, Or.inr (Or.inl ⟨i, a, ⟨hi, ha⟩, l, b',
        Finset.mem_toList.mp hl, by cases b' <;> rfl⟩)⟩)
    · obtain ⟨⟨l, b'⟩, hl, rfl⟩ := List.mem_map.mp hFl
      exact Or.inr (Or.inl ⟨p, hp, Or.inr (Or.inr ⟨j, b, ⟨hj, hb⟩, l, b',
        Finset.mem_toList.mp hl, by cases b' <;> rfl⟩)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, K, hK, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, K, hK, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, he, l, b', hl, by cases b' <;> rfl⟩)))
  · rintro (hB | ⟨p, hp, ⟨K, hK, rfl⟩ | ⟨i, a, ⟨hi, ha⟩, l, b', hl, rfl⟩ |
        ⟨j, b, ⟨hj, hb⟩, l, b', hl, rfl⟩⟩ |
        (⟨i, hi, K, hK, rfl⟩ | ⟨j, hj, K, hK, rfl⟩ | ⟨i, j, he, l, b', hl, rfl⟩))
    · exact Or.inl (Or.inl (Or.inl hB))
    · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl ⟨p, hp, K, hK, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr
        ⟨p, hp, i, hi, _, ⟨a, ha, rfl⟩, List.mem_map.mpr ⟨(l, b'), Finset.mem_toList.mpr hl,
          by cases b' <;> rfl⟩⟩))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr
        ⟨p, hp, j, hj, _, ⟨b, hb, rfl⟩, List.mem_map.mpr ⟨(l, b'), Finset.mem_toList.mpr hl,
          by cases b' <;> rfl⟩⟩)))
    · exact Or.inl (Or.inr (Or.inl ⟨i, hi, K, hK, rfl⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨j, hj, K, hK, rfl⟩))
    · exact Or.inr ⟨i, j, he, l, b', hl, by cases b' <;> rfl⟩

omit [DecidableEq σ] in
private theorem mapConstFacts_pt [Finite σ] {α : Type} {encA : α ↪ List Bool}
    (fs : List (Fact σ)) (mkF : Fact σ → α → Fact σ)
    (hmk : ∀ F ∈ fs, ComputableInPolyTime (mkF F) encA (encFact σ)) :
    ComputableInPolyTime (fun a ↦ fs.map fun F ↦ mkF F a) encA (encList (encFact σ)) := by
  induction fs with
  | nil => exact ComputableInPolyTime.const (encOut := encList (encFact σ)) []
  | cons F fs ih =>
    exact ((ComputableInPolyTime.cons (encFact σ)).comp
      ((hmk F List.mem_cons_self).prod
        (ih fun K hK ↦ hmk K (List.mem_cons_of_mem F hK)))).of_enc_eq
      fun _ ↦ congrArg (encList (encFact σ)) rfl

omit [DecidableEq σ] in
private theorem mkFact_pt [Finite σ] {α : Type} {encA : α ↪ List Bool} (R : σ) {f g : α → ℕ}
    (hf : ComputableInPolyTime f encA encNat) (hg : ComputableInPolyTime g encA encNat) :
    ComputableInPolyTime (fun a ↦ (⟨R, f a, g a⟩ : Fact σ)) encA (encFact σ) :=
  ((ComputableInPolyTime.const (encOut := encFinite σ) R).prod (hf.prod hg)).of_enc_eq fun _ ↦ rfl

omit [DecidableEq σ] in
private theorem edgeList_pt [Finite σ] {α : Type} {encA : α ↪ List Bool} (ls : List (σ × Bool))
    {fa fb : α → ℕ} (ha : ComputableInPolyTime fa encA encNat)
    (hb : ComputableInPolyTime fb encA encNat) :
    ComputableInPolyTime
      (fun x ↦ ls.map fun l ↦ if l.2 then (⟨l.1, fa x, fb x⟩ : Fact σ) else ⟨l.1, fb x, fa x⟩)
      encA (encList (encFact σ)) := by
  induction ls with
  | nil => exact ComputableInPolyTime.const (encOut := encList (encFact σ)) []
  | cons l ls ih =>
    have h1 : ComputableInPolyTime
        (fun x ↦ if l.2 then (⟨l.1, fa x, fb x⟩ : Fact σ) else ⟨l.1, fb x, fa x⟩)
        encA (encFact σ) := by
      cases l.2
      · exact mkFact_pt l.1 hb ha
      · exact mkFact_pt l.1 ha hb
    exact ((ComputableInPolyTime.cons (encFact σ)).comp (h1.prod ih)).of_enc_eq
      fun _ ↦ congrArg (encList (encFact σ)) rfl

private theorem satU_pt {α : Type} {encA : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encA encNat) :
    ComputableInPolyTime (fun a ↦ satU (f a)) encA encNat :=
  ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (encOut := encNat) 5) hf)
    (ComputableInPolyTime.const (encOut := encNat) 1)

private theorem satV_pt {α : Type} {encA : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encA encNat) :
    ComputableInPolyTime (fun a ↦ satV (f a)) encA encNat :=
  ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (encOut := encNat) 5) hf)
    (ComputableInPolyTime.const (encOut := encNat) 2)

private theorem satTC_pt {α : Type} {encA : α ↪ List Bool} (c : ℕ) {fq fp : α → ℕ}
    (hfq : ComputableInPolyTime fq encA encUnary) (hfp : ComputableInPolyTime fp encA encUnary) :
    ComputableInPolyTime (fun x ↦ satTC (fq x) c (fp x)) encA encNat :=
  ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (encOut := encNat) 5)
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (encOut := encNat) c)
          (ComputableInPolyTime.unary_to_binary.comp hfq))
        (ComputableInPolyTime.unary_to_binary.comp hfp)))
    (ComputableInPolyTime.const (encOut := encNat) 3)

private theorem satWC_pt {α : Type} {encA : α ↪ List Bool} (c : ℕ) {fq fp : α → ℕ}
    (hfq : ComputableInPolyTime fq encA encUnary) (hfp : ComputableInPolyTime fp encA encUnary) :
    ComputableInPolyTime (fun x ↦ satWC (fq x) c (fp x)) encA encNat :=
  ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (encOut := encNat) 5)
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (encOut := encNat) c)
          (ComputableInPolyTime.unary_to_binary.comp hfq))
        (ComputableInPolyTime.unary_to_binary.comp hfp)))
    (ComputableInPolyTime.const (encOut := encNat) 4)

private theorem bipSort_pt :
    ComputableInPolyTime (fun G : BipartiteGraph ↦ G.U.sort (· ≤ ·))
      encBipartiteGraph (encList encNat) ∧
    ComputableInPolyTime (fun G : BipartiteGraph ↦ G.V.sort (· ≤ ·))
      encBipartiteGraph (encList encNat) ∧
    ComputableInPolyTime (fun G : BipartiteGraph ↦ G.E.sort prodNatLe)
      encBipartiteGraph (encList (encPair encNat encNat)) := by
  let encEL := encList (encPair encNat encNat)
  have hraw : ComputableInPolyTime
      (fun G : BipartiteGraph ↦ (G.U.sort (· ≤ ·), (G.V.sort (· ≤ ·), G.E.sort prodNatLe)))
      encBipartiteGraph (encPair (encList encNat) (encPair (encList encNat) encEL)) :=
    (ComputableInPolyTime.id' (encIn := encBipartiteGraph)).of_enc_eq fun _ ↦ rfl
  have hrest := (ComputableInPolyTime.snd (encList encNat)
    (encPair (encList encNat) encEL)).comp hraw
  exact ⟨((ComputableInPolyTime.fst (encList encNat)
      (encPair (encList encNat) encEL)).comp hraw).of_enc_eq fun _ ↦ rfl,
    ((ComputableInPolyTime.fst (encList encNat) encEL).comp hrest).of_enc_eq fun _ ↦ rfl,
    ((ComputableInPolyTime.snd (encList encNat) encEL).comp hrest).of_enc_eq fun _ ↦ rfl⟩

private theorem CriticalModel.satPoly_pt {Q : Query σ} (M : CriticalModel Q) :
    ComputableInPolyTime
      (fun G : BipartiteGraph ↦ M.satPoly.eval (G.U.card + G.V.card + G.E.card))
      encBipartiteGraph encUnary := by
  obtain ⟨hus, hvs, hes⟩ := bipSort_pt
  have addU {f g : BipartiteGraph → ℕ}
      (hf : ComputableInPolyTime f encBipartiteGraph encUnary)
      (hg : ComputableInPolyTime g encBipartiteGraph encUnary) :
      ComputableInPolyTime (fun x ↦ f x + g x) encBipartiteGraph encUnary :=
    ComputableInPolyTime.unary_add.comp (hf.prod hg)
  have mulU {f g : BipartiteGraph → ℕ}
      (hf : ComputableInPolyTime f encBipartiteGraph encUnary)
      (hg : ComputableInPolyTime g encBipartiteGraph encUnary) :
      ComputableInPolyTime (fun x ↦ f x * g x) encBipartiteGraph encUnary :=
    ComputableInPolyTime.unary_mul.comp (hf.prod hg)
  have hχ : ComputableInPolyTime (fun G : BipartiteGraph ↦ G.U.card + G.V.card + G.E.card)
      encBipartiteGraph encUnary :=
    (addU (addU ((ComputableInPolyTime.length encNat).comp hus)
      ((ComputableInPolyTime.length encNat).comp hvs))
      ((ComputableInPolyTime.length (encPair encNat encNat)).comp hes)).of_enc_eq fun _ ↦ by simp
  let s := M.I.card
  exact (mulU (mulU hχ hχ) (mulU (ComputableInPolyTime.const (encOut := encUnary) (2 ^ s))
    (addU (mulU (ComputableInPolyTime.const (encOut := encUnary) (s + 2)) hχ)
      (ComputableInPolyTime.const (encOut := encUnary) 2)))).of_enc_eq fun G ↦ by
    rw [M.satPoly_eval]

private theorem CriticalModel.satS1_pt [Finite σ] {Q : Query σ} (M : CriticalModel Q)
    (sat1L : List (Fact σ)) {qFn : BipartiteGraph → ℕ}
    (hq : ComputableInPolyTime qFn encBipartiteGraph encUnary) :
    ComputableInPolyTime
      (fun G : BipartiteGraph ↦
        (List.range (qFn G)).flatMap fun p ↦ sat1L.map (Fact.map (M.satEmbed (qFn G) 0 0 p)))
      encBipartiteGraph (encList (encFact σ)) := by
  have hemb (c : ℕ) : ComputableInPolyTime
      (fun gp : BipartiteGraph × ℕ ↦ M.satEmbed (qFn gp.1) 0 0 gp.2 c)
      (encPair encBipartiteGraph encUnary) encNat := by
    have hfq := hq.comp (ComputableInPolyTime.fst encBipartiteGraph encUnary)
    have hfp := ComputableInPolyTime.snd encBipartiteGraph encUnary
    by_cases h1 : c = M.u
    · exact (ComputableInPolyTime.const (encOut := encNat) (satU 0)).of_enc_eq fun _ ↦ by
        rw [h1, M.satEmbed_u]
    · by_cases h2 : c = M.v
      · exact (ComputableInPolyTime.const (encOut := encNat) (satV 0)).of_enc_eq fun _ ↦ by
          rw [h2, M.satEmbed_v]
      · by_cases h3 : c ∈ M.satT
        · exact (satTC_pt c hfq hfp).of_enc_eq fun _ ↦ by
            rw [M.satEmbed_of_mem_satT _ _ _ _ h3]; rfl
        · by_cases h4 : c ∈ M.satW
          · exact (satWC_pt c hfq hfp).of_enc_eq fun _ ↦ by
              rw [M.satEmbed_of_mem_satW _ _ _ _ h4]; rfl
          · exact (ComputableInPolyTime.const (encOut := encNat) (satBase c)).of_enc_eq fun _ ↦ by
              rw [M.satEmbed_of_notMem _ _ _ _ h1 h2 h3 h4]
  exact ((ComputableInPolyTime.flatten (encFact σ)).comp
    (ComputableInPolyTime.mapWithInput
      (f := fun (G : BipartiteGraph) (p : ℕ) ↦ sat1L.map (Fact.map (M.satEmbed (qFn G) 0 0 p)))
      (ComputableInPolyTime.range.comp hq) <|
      mapConstFacts_pt sat1L
        (fun F (gp : BipartiteGraph × ℕ) ↦ F.map (M.satEmbed (qFn gp.1) 0 0 gp.2))
        fun F _ ↦ mkFact_pt F.rel (hemb F.fst) (hemb F.snd))).of_enc_eq
    fun _ ↦ congrArg (encList (encFact σ)) List.flatMap_def

omit [DecidableEq σ] in
private theorem satST_pt [Finite σ] (tL : List ℕ) (sigL : List (σ × Bool))
    {qFn : BipartiteGraph → ℕ} (hq : ComputableInPolyTime qFn encBipartiteGraph encUnary) :
    ComputableInPolyTime
      (fun G : BipartiteGraph ↦
        (List.range (qFn G)).flatMap fun p ↦ (G.U.sort (· ≤ ·)).flatMap fun i ↦
          (tL.map fun a ↦ sigL.map fun l ↦
            if l.2 then (⟨l.1, satU i, satTC (qFn G) a p⟩ : Fact σ)
            else ⟨l.1, satTC (qFn G) a p, satU i⟩).flatten)
      encBipartiteGraph (encList (encFact σ)) := by
  have hgp1 := ComputableInPolyTime.fst encBipartiteGraph encUnary
  have hp := ComputableInPolyTime.snd encBipartiteGraph encUnary
  have hgpi1 := ComputableInPolyTime.fst (encPair encBipartiteGraph encUnary) encNat
  have hi := ComputableInPolyTime.snd (encPair encBipartiteGraph encUnary) encNat
  have hloop : ∀ ts : List ℕ, ComputableInPolyTime
      (fun x : (BipartiteGraph × ℕ) × ℕ ↦
        (ts.map fun a ↦ sigL.map fun l ↦
          if l.2 then (⟨l.1, satU x.2, satTC (qFn x.1.1) a x.1.2⟩ : Fact σ)
          else ⟨l.1, satTC (qFn x.1.1) a x.1.2, satU x.2⟩).flatten)
      (encPair (encPair encBipartiteGraph encUnary) encNat) (encList (encFact σ)) := by
    intro ts; induction ts with
    | nil => exact ComputableInPolyTime.const (encOut := encList (encFact σ)) []
    | cons a ts ih =>
      exact ((ComputableInPolyTime.listAppend (encFact σ)).comp
        ((edgeList_pt sigL (satU_pt hi)
          (satTC_pt a ((hq.comp hgp1).comp hgpi1) (hp.comp hgpi1))).prod ih)).of_enc_eq
        fun _ ↦ congrArg (encList (encFact σ)) rfl
  have hmid : ComputableInPolyTime
      (fun gp : BipartiteGraph × ℕ ↦ (gp.1.U.sort (· ≤ ·)).flatMap fun i ↦
        (tL.map fun a ↦ sigL.map fun l ↦
          if l.2 then (⟨l.1, satU i, satTC (qFn gp.1) a gp.2⟩ : Fact σ)
          else ⟨l.1, satTC (qFn gp.1) a gp.2, satU i⟩).flatten)
      (encPair encBipartiteGraph encUnary) (encList (encFact σ)) :=
    ((ComputableInPolyTime.flatten (encFact σ)).comp
      (ComputableInPolyTime.mapWithInput
        (f := fun (gp : BipartiteGraph × ℕ) (i : ℕ) ↦
          (tL.map fun a ↦ sigL.map fun l ↦
            if l.2 then (⟨l.1, satU i, satTC (qFn gp.1) a gp.2⟩ : Fact σ)
            else ⟨l.1, satTC (qFn gp.1) a gp.2, satU i⟩).flatten)
        (bipSort_pt.1.comp hgp1) (hloop tL))).of_enc_eq
      fun _ ↦ congrArg (encList (encFact σ)) List.flatMap_def
  exact ((ComputableInPolyTime.flatten (encFact σ)).comp
    (ComputableInPolyTime.mapWithInput
      (f := fun (G : BipartiteGraph) (p : ℕ) ↦
        (G.U.sort (· ≤ ·)).flatMap fun i ↦
          (tL.map fun a ↦ sigL.map fun l ↦
            if l.2 then (⟨l.1, satU i, satTC (qFn G) a p⟩ : Fact σ)
            else ⟨l.1, satTC (qFn G) a p, satU i⟩).flatten)
      (ComputableInPolyTime.range.comp hq) hmid)).of_enc_eq
    fun _ ↦ congrArg (encList (encFact σ)) List.flatMap_def

omit [DecidableEq σ] in
private theorem satSW_pt [Finite σ] (wL : List ℕ) (sigL : List (σ × Bool))
    {qFn : BipartiteGraph → ℕ} (hq : ComputableInPolyTime qFn encBipartiteGraph encUnary) :
    ComputableInPolyTime
      (fun G : BipartiteGraph ↦
        (List.range (qFn G)).flatMap fun p ↦ (G.V.sort (· ≤ ·)).flatMap fun j ↦
          (wL.map fun b ↦ sigL.map fun l ↦
            if l.2 then (⟨l.1, satWC (qFn G) b p, satV j⟩ : Fact σ)
            else ⟨l.1, satV j, satWC (qFn G) b p⟩).flatten)
      encBipartiteGraph (encList (encFact σ)) := by
  have hgp1 := ComputableInPolyTime.fst encBipartiteGraph encUnary
  have hp := ComputableInPolyTime.snd encBipartiteGraph encUnary
  have hgpj1 := ComputableInPolyTime.fst (encPair encBipartiteGraph encUnary) encNat
  have hj := ComputableInPolyTime.snd (encPair encBipartiteGraph encUnary) encNat
  have hloop : ∀ ws : List ℕ, ComputableInPolyTime
      (fun x : (BipartiteGraph × ℕ) × ℕ ↦
        (ws.map fun b ↦ sigL.map fun l ↦
          if l.2 then (⟨l.1, satWC (qFn x.1.1) b x.1.2, satV x.2⟩ : Fact σ)
          else ⟨l.1, satV x.2, satWC (qFn x.1.1) b x.1.2⟩).flatten)
      (encPair (encPair encBipartiteGraph encUnary) encNat) (encList (encFact σ)) := by
    intro ws; induction ws with
    | nil => exact ComputableInPolyTime.const (encOut := encList (encFact σ)) []
    | cons b ws ih =>
      exact ((ComputableInPolyTime.listAppend (encFact σ)).comp
        ((edgeList_pt sigL (satWC_pt b ((hq.comp hgp1).comp hgpj1) (hp.comp hgpj1))
          (satV_pt hj)).prod ih)).of_enc_eq fun _ ↦ congrArg (encList (encFact σ)) rfl
  have hmid : ComputableInPolyTime
      (fun gp : BipartiteGraph × ℕ ↦ (gp.1.V.sort (· ≤ ·)).flatMap fun j ↦
        (wL.map fun b ↦ sigL.map fun l ↦
          if l.2 then (⟨l.1, satWC (qFn gp.1) b gp.2, satV j⟩ : Fact σ)
          else ⟨l.1, satV j, satWC (qFn gp.1) b gp.2⟩).flatten)
      (encPair encBipartiteGraph encUnary) (encList (encFact σ)) :=
    ((ComputableInPolyTime.flatten (encFact σ)).comp
      (ComputableInPolyTime.mapWithInput
        (f := fun (gp : BipartiteGraph × ℕ) (j : ℕ) ↦
          (wL.map fun b ↦ sigL.map fun l ↦
            if l.2 then (⟨l.1, satWC (qFn gp.1) b gp.2, satV j⟩ : Fact σ)
            else ⟨l.1, satV j, satWC (qFn gp.1) b gp.2⟩).flatten)
        (bipSort_pt.2.1.comp hgp1) (hloop wL))).of_enc_eq
      fun _ ↦ congrArg (encList (encFact σ)) List.flatMap_def
  exact ((ComputableInPolyTime.flatten (encFact σ)).comp
    (ComputableInPolyTime.mapWithInput
      (f := fun (G : BipartiteGraph) (p : ℕ) ↦
        (G.V.sort (· ≤ ·)).flatMap fun j ↦
          (wL.map fun b ↦ sigL.map fun l ↦
            if l.2 then (⟨l.1, satWC (qFn G) b p, satV j⟩ : Fact σ)
            else ⟨l.1, satV j, satWC (qFn G) b p⟩).flatten)
      (ComputableInPolyTime.range.comp hq) hmid)).of_enc_eq
    fun _ ↦ congrArg (encList (encFact σ)) List.flatMap_def

omit [DecidableEq σ] in
private theorem satAct_pt [Finite σ] (u₀ v₀ : ℕ) (nsLL nsRL : List (Fact σ))
    (sigL : List (σ × Bool)) :
    ComputableInPolyTime
      (fun G : BipartiteGraph ↦
        (((G.U.sort (· ≤ ·)).flatMap fun i ↦
            nsLL.map (Fact.map fun x ↦ if x = u₀ then satU i else satBase x)) ++
          ((G.V.sort (· ≤ ·)).flatMap fun j ↦
            nsRL.map (Fact.map fun x ↦ if x = v₀ then satV j else satBase x))) ++
        ((G.E.sort prodNatLe).flatMap fun e ↦
          sigL.map fun l ↦ if l.2 then (⟨l.1, satU e.1, satV e.2⟩ : Fact σ)
            else ⟨l.1, satV e.2, satU e.1⟩))
      encBipartiteGraph (encList (encFact σ)) := by
  obtain ⟨hus, hvs, hes⟩ := bipSort_pt
  have hsub (c : ℕ) (mk : ℕ → ℕ)
      (hmk : ∀ {f : BipartiteGraph × ℕ → ℕ},
        ComputableInPolyTime f (encPair encBipartiteGraph encNat) encNat →
        ComputableInPolyTime (fun x ↦ mk (f x)) (encPair encBipartiteGraph encNat) encNat)
      (a : ℕ) :
      ComputableInPolyTime
        (fun gi : BipartiteGraph × ℕ ↦ if a = c then mk gi.2 else satBase a)
        (encPair encBipartiteGraph encNat) encNat := by
    by_cases h : a = c
    · exact (hmk (ComputableInPolyTime.snd encBipartiteGraph encNat)).of_enc_eq fun _ ↦ by simp [h]
    · exact (ComputableInPolyTime.const (encOut := encNat) (satBase a)).of_enc_eq fun _ ↦ by
        simp [h]
  have hNL := ((ComputableInPolyTime.flatten (encFact σ)).comp
    (ComputableInPolyTime.mapWithInput
      (f := fun (_ : BipartiteGraph) (i : ℕ) ↦
        nsLL.map (Fact.map fun x ↦ if x = u₀ then satU i else satBase x)) hus <|
      mapConstFacts_pt nsLL
        (fun F (gi : BipartiteGraph × ℕ) ↦ F.map fun x ↦ if x = u₀ then satU gi.2 else satBase x)
        fun F _ ↦ mkFact_pt F.rel (hsub u₀ satU satU_pt F.fst)
          (hsub u₀ satU satU_pt F.snd))).of_enc_eq
    fun _ ↦ congrArg (encList (encFact σ)) List.flatMap_def
  have hNR := ((ComputableInPolyTime.flatten (encFact σ)).comp
    (ComputableInPolyTime.mapWithInput
      (f := fun (_ : BipartiteGraph) (j : ℕ) ↦
        nsRL.map (Fact.map fun x ↦ if x = v₀ then satV j else satBase x)) hvs <|
      mapConstFacts_pt nsRL
        (fun F (gj : BipartiteGraph × ℕ) ↦ F.map fun x ↦ if x = v₀ then satV gj.2 else satBase x)
        fun F _ ↦ mkFact_pt F.rel (hsub v₀ satV satV_pt F.fst)
          (hsub v₀ satV satV_pt F.snd))).of_enc_eq
    fun _ ↦ congrArg (encList (encFact σ)) List.flatMap_def
  have hpe := ComputableInPolyTime.snd encBipartiteGraph (encPair encNat encNat)
  have hE := ((ComputableInPolyTime.flatten (encFact σ)).comp
    (ComputableInPolyTime.mapWithInput
      (f := fun (_ : BipartiteGraph) (e : ℕ × ℕ) ↦
        sigL.map fun l ↦ if l.2 then (⟨l.1, satU e.1, satV e.2⟩ : Fact σ)
          else ⟨l.1, satV e.2, satU e.1⟩) hes <|
      edgeList_pt sigL (satU_pt ((ComputableInPolyTime.fst encNat encNat).comp hpe))
        (satV_pt ((ComputableInPolyTime.snd encNat encNat).comp hpe)))).of_enc_eq
    fun _ ↦ congrArg (encList (encFact σ)) List.flatMap_def
  exact ((ComputableInPolyTime.listAppend (encFact σ)).comp
    (((ComputableInPolyTime.listAppend (encFact σ)).comp (hNL.prod hNR)).prod hE)).of_enc_eq
    fun _ ↦ congrArg (encList (encFact σ)) rfl

private theorem CriticalModel.saturatedCodingList_pt [Finite σ] {Q : Query σ}
    (M : CriticalModel Q) {qFn : BipartiteGraph → ℕ}
    (hq : ComputableInPolyTime qFn encBipartiteGraph encUnary) :
    ComputableInPolyTime (fun G : BipartiteGraph ↦ M.saturatedCodingList G (qFn G))
      encBipartiteGraph (encList (encFact σ)) := by
  have appF {f g : BipartiteGraph → List (Fact σ)}
      (hf : ComputableInPolyTime f encBipartiteGraph (encList (encFact σ)))
      (hg : ComputableInPolyTime g encBipartiteGraph (encList (encFact σ))) :
      ComputableInPolyTime (fun G ↦ f G ++ g G) encBipartiteGraph (encList (encFact σ)) :=
    (ComputableInPolyTime.listAppend (encFact σ)).comp (hf.prod hg)
  have hB : ComputableInPolyTime (fun _ : BipartiteGraph ↦ M.satBaseFacts.toList)
      encBipartiteGraph (encList (encFact σ)) :=
    ComputableInPolyTime.const (encOut := encList (encFact σ)) M.satBaseFacts.toList
  have hS := appF (M.satS1_pt M.rawSatType1.toList hq)
    (appF (satST_pt M.satT.toList M.edgeSig.toList hq)
      (satSW_pt M.satW.toList M.edgeSig.toList hq))
  have hA := satAct_pt M.u M.v M.rawNonSatLeft.toList M.rawNonSatRight.toList M.edgeSig.toList
  exact (appF (appF hB hS) hA).of_enc_eq fun G ↦ congrArg (encList (encFact σ)) (by
    simp only [saturatedCodingList, List.append_assoc])

/-- Polynomial-time computability of `G ↦ M.saturatedCoding G (M.satPoly.eval (|U| + |V| + |E|))`
for any fixed critical model `M` over a finite binary signature `σ` (`noniter.tex:223–224`). -/
theorem CriticalModel.computableInPolyTime_saturatedCoding [Finite σ] {Q : Query σ}
    (M : CriticalModel Q) :
    ComputableInPolyTime
      (fun G : BipartiteGraph ↦
        M.saturatedCoding G (M.satPoly.eval (G.U.card + G.V.card + G.E.card)))
      encBipartiteGraph (encDBInstance σ) :=
  (computableInPolyTime_toDBInstance.comp (M.saturatedCodingList_pt M.satPoly_pt)).of_enc_eq
    fun G ↦ congrArg (encDBInstance σ) (M.saturatedCodingList_toFinset G _).symm

/-- Batch counting reduction from `SharpTwoSAT` to `uniformReliability Q` in the non-iterable case
(**Proposition 5.3**, `noniter.tex:57–61, 942–1076`). -/
theorem batchReducible_sharpTwoSAT_uniformReliability_of_nonIterable [Finite σ] {Q : Query σ}
    (hQ : Q.IsHomClosed) {M : CriticalModel Q} (hnonit : M.IsNonIterable) :
    PolyTimeBatchReducible encCNF encNat (encDBInstance σ) encNat Nat.size
      SharpTwoSAT (uniformReliability Q) := by
  set ΨL := M.rawNonSatLeft.card
  set ΨR := M.rawNonSatRight.card
  set Θ := Q.criticalWeight
  have hΨL : 0 < ΨL := Finset.card_pos.mpr ⟨M.FL, M.FL_mem_rawNonSatLeft⟩
  have hΨR : 0 < ΨR := Finset.card_pos.mpr ⟨M.FR, M.FR_mem_rawNonSatRight⟩
  have hΘ : 0 < Θ := M.weight_pos
  set lam : ℚ := (1 / 2 : ℚ) ^ ΨL
  set mu : ℚ := (1 / 2 : ℚ) ^ Θ
  set nu : ℚ := (1 / 2 : ℚ) ^ ΨR
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hΨL.ne'
  have hnu0 : 0 < nu := by positivity
  have hnu1 : nu < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hΨR.ne'
  have hmu0 : 0 < mu := by positivity
  have hmu1 : mu ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine (batchReducible_sharpTwoSAT_pp2dnfProb hlam0 hlam1 hnu0 hnu1 hmu0 hmu1).trans ?_
  let qOf (G : BipartiteGraph) : ℕ := M.satPoly.eval (G.U.card + G.V.card + G.E.card)
  let query (G : BipartiteGraph) : DBInstance σ := M.saturatedCoding G (qOf G)
  let guard (G : BipartiteGraph) : Bool := decide (0 < G.E.card)
  let bound (G : BipartiteGraph) : ℕ := (query G).card + 1
  let actExp (G : BipartiteGraph) : ℕ := ΨL * G.U.card + ΨR * G.V.card + Θ * G.E.card
  let recover (p : BipartiteGraph × ℕ) : ℚ :=
    let G := p.1
    let D : ℚ := (2 : ℚ) ^ actExp G
    let O : ℚ := (p.2 : ℚ) * (2 : ℚ) ^ M.satBaseFacts.card / (2 : ℚ) ^ (query G).card
    (ratRoundNat (D * O) : ℚ) / D
  let encEL := encList (encPair encNat encNat)
  have hraw : ComputableInPolyTime
      (fun G : BipartiteGraph ↦ (G.U.sort (· ≤ ·), (G.V.sort (· ≤ ·), G.E.sort prodNatLe)))
      encBipartiteGraph (encPair (encList encNat) (encPair (encList encNat) encEL)) :=
    (ComputableInPolyTime.id' (encIn := encBipartiteGraph)).of_enc_eq fun _ ↦ rfl
  have hrest := (ComputableInPolyTime.snd (encList encNat)
    (encPair (encList encNat) encEL)).comp hraw
  have hcU : ComputableInPolyTime (fun G : BipartiteGraph ↦ G.U.card) encBipartiteGraph encUnary :=
    ((ComputableInPolyTime.length encNat).comp
      ((ComputableInPolyTime.fst (encList encNat)
        (encPair (encList encNat) encEL)).comp hraw)).of_enc_eq fun G ↦ by simp
  have hcV : ComputableInPolyTime (fun G : BipartiteGraph ↦ G.V.card) encBipartiteGraph encUnary :=
    ((ComputableInPolyTime.length encNat).comp
      ((ComputableInPolyTime.fst (encList encNat) encEL).comp hrest)).of_enc_eq fun G ↦ by simp
  have hcE : ComputableInPolyTime (fun G : BipartiteGraph ↦ G.E.card) encBipartiteGraph encUnary :=
    ((ComputableInPolyTime.length (encPair encNat encNat)).comp
      ((ComputableInPolyTime.snd (encList encNat) encEL).comp hrest)).of_enc_eq fun G ↦ by simp
  have hguard : ComputableInPolyTime guard encBipartiteGraph encBool :=
    ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hcE
  have hquery : ComputableInPolyTime query encBipartiteGraph (encDBInstance σ) :=
    M.computableInPolyTime_saturatedCoding
  have hqcard : ComputableInPolyTime (fun G ↦ (query G).card) encBipartiteGraph encUnary :=
    computableInPolyTime_instanceCard.comp hquery
  have hbound : ComputableInPolyTime bound encBipartiteGraph encUnary :=
    ComputableInPolyTime.unary_add.comp (hqcard.prod (ComputableInPolyTime.const 1))
  have hact_pt : ComputableInPolyTime actExp encBipartiteGraph encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const ΨL).prod hcU)).prod
         (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const ΨR).prod hcV)))).prod
       (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const Θ).prod hcE)))
  have hrecover : ComputableInPolyTime recover (encPair encBipartiteGraph encNat) encRat := by
    have hG := ComputableInPolyTime.fst encBipartiteGraph encNat
    have hcnt := ComputableInPolyTime.snd encBipartiteGraph encNat
    have hD := ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const 2) (hact_pt.comp hG)
    have htot := ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const 2) (hqcard.comp hG)
    have hO := ComputableInPolyTime.rat_div'
      (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_natCast.comp hcnt)
        (ComputableInPolyTime.const ((2 : ℚ) ^ M.satBaseFacts.card))) htot
    exact ComputableInPolyTime.rat_div'
      (ComputableInPolyTime.rat_natCast.comp
        (computableInPolyTime_ratRoundNat.comp (ComputableInPolyTime.rat_mul' hD hO))) hD
  refine PolyTimeBatchReducible.of_guardedSingle 0 guard (fun _ ↦ 0) query bound recover
    hguard (ComputableInPolyTime.const 0) hquery hbound hrecover
    (fun G _ ↦ Nat.size_le.mpr ((uniformReliability_le_two_pow Q (query G)).trans_lt
      (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))))
    (fun G hg ↦ ?_) (fun G hg ↦ ?_)
  · have hE0 : G.E = ∅ := Finset.card_eq_zero.mp (by simpa [guard] using hg)
    simp [hE0]
  · classical
    have hEpos : 0 < G.E.card := by simpa [guard] using hg
    set χ := G.U.card + G.V.card + G.E.card
    have hχ : 0 < χ := by omega
    set q := qOf G
    have hq_pos : 0 < q := by dsimp [q, qOf]; rw [M.satPoly_eval]; positivity
    set B := M.satBaseFacts
    set S := M.satAllFacts G q
    set R := M.satActiveFacts G
    obtain ⟨hdBS, hdBSA, _⟩ := M.satPartition_disjoint G q
    have hdSR : Disjoint S R := hdBSA.mono_left Finset.subset_union_right
    have hqcard_eq : (query G).card = B.card + S.card + R.card := by
      change (B ∪ S ∪ R).card = _
      rw [Finset.card_union_of_disjoint hdBSA, Finset.card_union_of_disjoint hdBS]
    have hRcard : R.card = actExp G := (M.satActive_cards G).2.2.2
    set Z : ℕ := (R.powerset.filter (M.IsGoodSat G)).card
    set Vbad : ℕ := (S.powerset.filter (M.IsInvalidSat G q)).card
    set Vok : ℕ := (S.powerset.filter (M.IsValidSat G q)).card
    have hVbad_eq : (S.powerset.filter (fun x ↦ ¬ M.IsValidSat G q x)).card = Vbad :=
      congrArg Finset.card (Finset.filter_congr fun _ _ ↦ Iff.rfl)
    have hVsum : Vok + Vbad = 2 ^ S.card := by
      have h := Finset.sum_filter_add_sum_filter_not S.powerset (M.IsValidSat G q) (fun _ ↦ (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powerset] at h
      rwa [hVbad_eq] at h
    -- Count satisfying subinstances: `J = B ∪ JS ∪ JR` with `JS ⊆ S`, `JR ⊆ R`
    have hval_iff (JS JR : DBInstance σ) (hJS : JS ⊆ S) (hJR : JR ⊆ R) :
        M.IsValidSat G q (B ∪ JS ∪ JR) ↔ M.IsValidSat G q JS := by
      refine exists_congr fun ι ↦ forall₂_congr fun i hi ↦ forall₂_congr fun j hj ↦
        and_congr_right fun hlt ↦ ⟨fun hu F hF ↦ ?_,
          fun hs ↦ hs.trans (Finset.subset_union_right.trans Finset.subset_union_left)⟩
      have hFS : F ∈ S := Finset.mem_biUnion.mpr ⟨ι (i, j), Finset.mem_range.mpr hlt,
        (M.satRelevantCopy_subset_and_card hi hj).1 hF⟩
      have hu' := hu hF
      simp only [Finset.mem_union] at hu'
      rcases hu' with (hFB | hFJS) | hFJR
      · exact absurd hFS (Finset.disjoint_left.mp hdBS hFB)
      · exact hFJS
      · exact absurd (hJR hFJR) (Finset.disjoint_left.mp hdSR hFS)
    have hgood_iff (JS JR : DBInstance σ) (hJS : JS ⊆ S) (hJR : JR ⊆ R) :
        M.IsGoodSat G (B ∪ JS ∪ JR) ↔ M.IsGoodSat G JR := by
      have hsub_R {A : DBInstance σ} (hAR : A ⊆ R) : A ⊆ B ∪ JS ∪ JR ↔ A ⊆ JR :=
        ⟨fun hu F hF ↦ by
          rcases Finset.mem_union.mp (hu hF) with hBS | hFJR
          · exact absurd (hAR hF)
              (Finset.disjoint_left.mp hdBSA (Finset.union_subset_union le_rfl hJS hBS))
          · exact hFJR,
         fun hr ↦ hr.trans Finset.subset_union_right⟩
      refine exists_congr fun e ↦ and_congr_right fun he ↦ ?_
      obtain ⟨hi, hj⟩ := G.valid he
      simp only [CriticalModel.isLeftComplete_iff, CriticalModel.isRightComplete_iff,
        CriticalModel.isEdgeCompleteSat_iff]
      rw [hsub_R (fun F hF ↦ Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e.1, hi, hF⟩))),
        hsub_R (fun F hF ↦ Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e.2, hj, hF⟩))),
        hsub_R (fun F hF ↦ Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨e, he, hF⟩))]
    have hUR_split : uniformReliability Q (query G) =
        ∑ JS ∈ S.powerset, ∑ JR ∈ R.powerset, if Q (B ∪ JS ∪ JR) then 1 else 0 := by
      have hwf_only : ((query G).powerset.filter fun J ↦ Q J).card =
          ((S.powerset ×ˢ R.powerset).filter fun p ↦ Q (B ∪ p.1 ∪ p.2)).card := by
        refine Finset.card_bij (fun J _ ↦ (J ∩ S, J ∩ R))
          (fun J hJ ↦ by
            obtain ⟨hJp, hQJ⟩ := Finset.mem_filter.mp hJ
            have hJs : J ⊆ B ∪ S ∪ R := Finset.mem_powerset.mp hJp
            have hBJ : B ⊆ J := of_not_not fun hn ↦ M.not_query_of_isIllFormed hQ hq_pos hJs hn hQJ
            have hJeq : B ∪ (J ∩ S) ∪ (J ∩ R) = J := by
              rw [← Finset.inter_eq_right.mpr hBJ, ← Finset.inter_union_distrib_left,
                ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hJs]
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
               Finset.mem_powerset.mpr Finset.inter_subset_right⟩, hJeq.symm ▸ hQJ⟩)
          (fun J₁ h₁ J₂ h₂ heq ↦ by
            obtain ⟨p1, q1⟩ := Finset.mem_filter.mp h₁
            obtain ⟨p2, q2⟩ := Finset.mem_filter.mp h₂
            have b1 : B ⊆ J₁ := of_not_not fun hn ↦
              M.not_query_of_isIllFormed hQ hq_pos (Finset.mem_powerset.mp p1) hn q1
            have b2 : B ⊆ J₂ := of_not_not fun hn ↦
              M.not_query_of_isIllFormed hQ hq_pos (Finset.mem_powerset.mp p2) hn q2
            have u1 : J₁ = B ∪ (J₁ ∩ S) ∪ (J₁ ∩ R) := by
              have s1 : J₁ ⊆ B ∪ S ∪ R := Finset.mem_powerset.mp p1
              symm; rw [← Finset.inter_eq_right.mpr b1, ← Finset.inter_union_distrib_left,
                ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr s1]
            have u2 : J₂ = B ∪ (J₂ ∩ S) ∪ (J₂ ∩ R) := by
              have s2 : J₂ ⊆ B ∪ S ∪ R := Finset.mem_powerset.mp p2
              symm; rw [← Finset.inter_eq_right.mpr b2, ← Finset.inter_union_distrib_left,
                ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr s2]
            rw [u1, u2, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2])
          (fun ⟨JS, JR⟩ h ↦ by
            obtain ⟨hp, hQU⟩ := Finset.mem_filter.mp h
            obtain ⟨hJS, hJR⟩ := Finset.mem_product.mp hp
            have sS := Finset.mem_powerset.mp hJS; have sR := Finset.mem_powerset.mp hJR
            have iS : (B ∪ JS ∪ JR) ∩ S = JS := by
              have e1 : B ∩ S = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdBS
              have e2 : JS ∩ S = JS := Finset.inter_eq_left.mpr sS
              have e3 : JR ∩ S = ∅ :=
                Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left sR hdSR.symm)
              simp only [Finset.union_inter_distrib_right, e1, e2, e3, Finset.empty_union,
                Finset.union_empty]
            have iR : (B ∪ JS ∪ JR) ∩ R = JR := by
              have e1 : JR ∩ R = JR := Finset.inter_eq_left.mpr sR
              have e2 : (B ∪ JS) ∩ R = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
                (Finset.disjoint_of_subset_left (Finset.union_subset_union le_rfl sS) hdBSA)
              simp only [Finset.union_inter_distrib_right, e1, e2, Finset.empty_union]
            exact ⟨B ∪ JS ∪ JR, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
              (Finset.union_subset_union (Finset.union_subset_union le_rfl sS) sR), hQU⟩,
              Prod.ext iS iR⟩)
      rw [uniformReliability_eq_card_filter]
      convert hwf_only.trans (by rw [Finset.card_filter, Finset.sum_product]) using 2
    have hval_row : ∀ JS ∈ S.powerset, M.IsValidSat G q JS →
        (∑ JR ∈ R.powerset, if Q (B ∪ JS ∪ JR) then 1 else 0) = Z := by
      intro JS hJS hval
      have sS := Finset.mem_powerset.mp hJS
      have hiff : ∀ JR ∈ R.powerset, Q (B ∪ JS ∪ JR) ↔ M.IsGoodSat G JR := fun JR hJR ↦ by
        have sR := Finset.mem_powerset.mp hJR
        have hsub : B ∪ JS ∪ JR ⊆ query G :=
          Finset.union_subset_union (Finset.union_subset_union le_rfl sS) sR
        refine ⟨fun hQU ↦ (hgood_iff JS JR sS sR).mp
            (of_not_not fun hb ↦ M.not_query_of_isBadSat hQ hnonit hq_pos hsub hb hQU),
          fun hgR ↦ hQ M.minimal.1 (M.hasHom_of_isGoodSat
            (Finset.subset_union_left.trans Finset.subset_union_left)
            ((hval_iff JS JR sS sR).mpr hval) ((hgood_iff JS JR sS sR).mpr hgR))⟩
      rw [Finset.sum_congr rfl fun JR hJR ↦ if_congr (hiff JR hJR) rfl rfl, ← Finset.card_filter]
    have hUR_ge : Vok * Z ≤ uniformReliability Q (query G) := by
      rw [hUR_split]
      calc Vok * Z
          = ∑ JS ∈ S.powerset.filter (M.IsValidSat G q), Z := by simp [Vok]
        _ = ∑ JS ∈ S.powerset.filter (M.IsValidSat G q),
              ∑ JR ∈ R.powerset, if Q (B ∪ JS ∪ JR) then 1 else 0 :=
            Finset.sum_congr rfl fun JS hJS ↦
              (hval_row JS (Finset.mem_filter.mp hJS).1 (Finset.mem_filter.mp hJS).2).symm
        _ ≤ ∑ JS ∈ S.powerset, ∑ JR ∈ R.powerset, if Q (B ∪ JS ∪ JR) then 1 else 0 :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hUR_le : uniformReliability Q (query G) ≤ Vok * Z + Vbad * 2 ^ R.card := by
      rw [hUR_split, ← Finset.sum_filter_add_sum_filter_not S.powerset (M.IsValidSat G q)]
      refine Nat.add_le_add ?_ ?_
      · rw [Finset.sum_congr rfl fun JS hJS ↦
          hval_row JS (Finset.mem_filter.mp hJS).1 (Finset.mem_filter.mp hJS).2]
        simp [Vok]
      · have hbad_step : (∑ JS ∈ S.powerset.filter (fun x ↦ ¬ M.IsValidSat G q x),
            ∑ JR ∈ R.powerset, if Q (B ∪ JS ∪ JR) then 1 else 0) ≤
            ∑ _JS ∈ S.powerset.filter (fun x ↦ ¬ M.IsValidSat G q x), ∑ _JR ∈ R.powerset, 1 :=
          Finset.sum_le_sum fun JS _ ↦ Finset.sum_le_sum fun JR _ ↦ by
            by_cases hq' : Q (B ∪ JS ∪ JR)
            · rw [ite_eq_left hq']
            · rw [ite_eq_right hq']; exact Nat.zero_le 1
        refine hbad_step.trans_eq ?_
        simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powerset, hVbad_eq]
    have hZ_le : Z ≤ 2 ^ R.card :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_powerset R)
    set D : ℚ := (2 : ℚ) ^ R.card
    have hDO_eq : D * ((uniformReliability Q (query G) : ℚ) * (2 : ℚ) ^ B.card /
        (2 : ℚ) ^ (query G).card) =
        (uniformReliability Q (query G) : ℚ) / (2 : ℚ) ^ S.card := by
      rw [hqcard_eq, pow_add, pow_add, show D = (2 : ℚ) ^ R.card from rfl]
      have hB0 : (2 : ℚ) ^ B.card ≠ 0 := by positivity
      have hS0 : (2 : ℚ) ^ S.card ≠ 0 := by positivity
      have hR0 : (2 : ℚ) ^ R.card ≠ 0 := by positivity
      field_simp
    have herr : |(uniformReliability Q (query G) : ℚ) / (2 : ℚ) ^ S.card - (Z : ℚ)| < 1 / 2 := by
      have h2S_pos : (0 : ℚ) < (2 : ℚ) ^ S.card := by positivity
      have hVsum_q : (Vok : ℚ) = (2 : ℚ) ^ S.card - (Vbad : ℚ) := by
        have : (Vok : ℚ) + (Vbad : ℚ) = (2 : ℚ) ^ S.card := by exact_mod_cast hVsum
        linarith
      have hlow : -((Vbad : ℚ) / (2 : ℚ) ^ S.card * D) ≤
          (uniformReliability Q (query G) : ℚ) / (2 : ℚ) ^ S.card - (Z : ℚ) := by
        have h1 : (Vok : ℚ) * (Z : ℚ) ≤ (uniformReliability Q (query G) : ℚ) := by
          exact_mod_cast hUR_ge
        have h2 : (Z : ℚ) ≤ D := by dsimp only [D]; exact_mod_cast hZ_le
        have h3 : (Vok : ℚ) * (Z : ℚ) / (2 : ℚ) ^ S.card - (Z : ℚ) =
            -((Vbad : ℚ) / (2 : ℚ) ^ S.card * (Z : ℚ)) := by
          rw [hVsum_q]; field_simp; ring
        have h4 : (Vbad : ℚ) / (2 : ℚ) ^ S.card * (Z : ℚ) ≤
            (Vbad : ℚ) / (2 : ℚ) ^ S.card * D :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have h5 : (Vok : ℚ) * (Z : ℚ) / (2 : ℚ) ^ S.card ≤
            (uniformReliability Q (query G) : ℚ) / (2 : ℚ) ^ S.card :=
          div_le_div_of_nonneg_right h1 h2S_pos.le
        linarith
      have hhigh : (uniformReliability Q (query G) : ℚ) / (2 : ℚ) ^ S.card - (Z : ℚ) ≤
          (Vbad : ℚ) / (2 : ℚ) ^ S.card * D := by
        have h1 : (uniformReliability Q (query G) : ℚ) ≤
            (Vok : ℚ) * (Z : ℚ) + (Vbad : ℚ) * D := by
          dsimp only [D]; exact_mod_cast hUR_le
        have h2 : ((Vok : ℚ) * (Z : ℚ) + (Vbad : ℚ) * D) / (2 : ℚ) ^ S.card - (Z : ℚ) =
            (Vbad : ℚ) / (2 : ℚ) ^ S.card * (D - (Z : ℚ)) := by
          rw [hVsum_q]; field_simp; ring
        have h3 : (Vbad : ℚ) / (2 : ℚ) ^ S.card * (D - (Z : ℚ)) ≤
            (Vbad : ℚ) / (2 : ℚ) ^ S.card * D :=
          mul_le_mul_of_nonneg_left (sub_le_self D (Nat.cast_nonneg Z)) (by positivity)
        have h4 : (uniformReliability Q (query G) : ℚ) / (2 : ℚ) ^ S.card ≤
            ((Vok : ℚ) * (Z : ℚ) + (Vbad : ℚ) * D) / (2 : ℚ) ^ S.card :=
          div_le_div_of_nonneg_right h1 h2S_pos.le
        linarith
      have hR_le : R.card ≤ χ * M.I.card := by
        have hle := M.weight_add_nonSat_le_card
        rw [hRcard]; dsimp [actExp, χ]
        calc ΨL * G.U.card + ΨR * G.V.card + Θ * G.E.card
            ≤ (Θ + ΨL + ΨR) * G.U.card + (Θ + ΨL + ΨR) * G.V.card + (Θ + ΨL + ΨR) * G.E.card :=
              Nat.add_le_add (Nat.add_le_add
                (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega)))
                (Nat.mul_le_mul_right _ (by omega))
          _ = (G.U.card + G.V.card + G.E.card) * (Θ + ΨL + ΨR) := by ring
          _ ≤ (G.U.card + G.V.card + G.E.card) * M.I.card := Nat.mul_le_mul_left _ hle
      have hD_le : D ≤ (2 : ℚ) ^ (χ * M.I.card) :=
        pow_le_pow_right₀ (by norm_num) hR_le
      have hinv_lt : (Vbad : ℚ) / (2 : ℚ) ^ S.card < (1 / 2 : ℚ) ^ (χ * M.I.card + 1) := by
        rw [show Vbad = M.invalidSatCount G q S from (M.invalidSatCount_eq_card_filter G q S).symm]
        exact M.invalid_satAll_lt G hχ
      have hprod_lt : (Vbad : ℚ) / (2 : ℚ) ^ S.card * D < 1 / 2 := by
        calc (Vbad : ℚ) / (2 : ℚ) ^ S.card * D
            < (1 / 2 : ℚ) ^ (χ * M.I.card + 1) * (2 : ℚ) ^ (χ * M.I.card) :=
              lt_of_lt_of_le (mul_lt_mul_of_pos_right hinv_lt (by positivity))
                (mul_le_mul_of_nonneg_left hD_le (by positivity))
          _ = 1 / 2 := by
              rw [pow_succ, mul_right_comm, one_div, inv_pow,
                inv_mul_cancel₀ (by positivity), one_mul]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    dsimp only [recover]
    rw [← hRcard, show (2 : ℚ) ^ R.card = D from rfl, hDO_eq,
      ratRoundNat_eq_of_abs_sub_lt_half herr]
    exact M.card_good_satActiveFacts G

/-- **Proposition 5.3** (`\label{prp:pp2dnf}`, `noniter.tex:20–24, 336–415`): for any
homomorphism-closed Boolean query `Q` over a finite binary signature `σ` that admits a
non-iterable critical model `M`, `uniformReliability Q` is `#P`-hard under polynomial-time
counting Turing reductions (`Cslib.Complexity.CountingTuringHard`). Proved solely under standard
Lean axioms. -/
theorem uniformReliability_sharpPHard_of_nonIterable [Finite σ] {Q : Query σ}
    (hQ : Q.IsHomClosed) {M : CriticalModel Q} (hnonit : M.IsNonIterable) :
    CountingTuringHard (encDBInstance σ) (uniformReliability Q) :=
  countingTuringHard_of_batch_sharpTwoSAT
    (batchReducible_sharpTwoSAT_uniformReliability_of_nonIterable hQ hnonit)

end NonIterable

end Papers.arxiv_2209_11177
