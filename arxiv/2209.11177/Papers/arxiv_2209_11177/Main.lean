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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2209_11177.Iterable
public import Papers.arxiv_2209_11177.NonIterable
import CslibFrontier.Computability.Complexity.Classes.Ladner
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Main Theorem: Uniform Reliability for Unbounded Homomorphism-Closed Graph Queries

Assembles **Theorem 1.3** (`\label{thm:main}`, `intro.tex:97–101`) and the remaining top-level
statements of Antoine Amarilli, *"Uniform Reliability for Unbounded Homomorphism-Closed Graph
Queries"* (`arXiv:2209.11177`), proved solely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* **Theorem 1.3 (all-binary arity-two signature)** (`uniformReliability_sharpPHard`): for every
  finite relational signature `σ` of arity two and every unbounded homomorphism-closed Boolean
  query `Q : Query σ`, the uniform reliability problem `uniformReliability Q` is `#P`-hard
  (`CountingTuringHard`).
* **Theorem 1.3 (general unary/binary arity-two signature)**
  (`arityTwoUniformReliability_sharpPHard`): for every finite signature `(σ₁, σ₂)` of unary and
  binary relations and every unbounded homomorphism-closed Boolean query `Q : ArityTwoQuery σ₁ σ₂`,
  `arityTwoUniformReliability Q` is `#P`-hard (`CountingTuringHard`).
* **Tight-edge strengthening** (`uniformReliability_sharpPHard_of_hasTightEdge`): every
  homomorphism-closed Boolean query `Q : Query σ` admitting a tight edge has `#P`-hard uniform
  reliability.
* **Complexity collapse corollaries** (`decoderDBInstance`,
  `uniformReliability_polyTime_implies_P_eq_NP`,
  `arityTwoUniformReliability_polyTime_implies_P_eq_NP`): a polynomial-time algorithm for the
  uniform reliability of any unbounded homomorphism-closed arity-two query collapses `#P` into `FP`
  and implies `P = NP`.
* **Lemma 2.8** (`prob_saturation_lt`, `ustcon.tex:179–188`): exact
  real-logarithm probability saturation bound.
* **Conjecture 1.2** (`UniformReliabilityDichotomyConjecture`,
  `intro.tex:76–81`): the open uniform reliability dichotomy conjecture on arbitrary-arity
  relational signatures, stated purely as a `Prop` definition.
* **Joint non-vacuity witnesses** (`stReachQuery_sharpPHard`, `nonIterReachQuery_sharpPHard`):
  concrete unbounded homomorphism-closed graph queries unconditionally witnessing both the iterable
  branch (Proposition 6.1, directed `s`–`t` reachability) and the non-iterable branch
  (Proposition 5.3) as well as Theorem 1.3.
-/

public section

namespace Papers.arxiv_2209_11177

open PaperLib PaperLib.Computability
open Cslib.Complexity Turing.MultiTapeTM

/-! ### Lemma 2.8 (`\label{lem:proba}`, `ustcon.tex:179–188`) -/

/-- **Lemma 2.8** (`\label{lem:proba}`, `ustcon.tex:179–188`): for any `0 < ζ < 1`, any `ε > 0`
(in particular `0 < ε < 1`), any integer `χ > 0`, and any integer
`q > (ln χ - ln ε) / (-ln (1 - ζ))`, we have `1 - (1 - (1 - ζ) ^ q) ^ χ < ε`. -/
theorem prob_saturation_lt {ζ ε : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hε0 : 0 < ε)
    {χ q : ℕ} (hχ : 0 < χ) (hq : (Real.log χ - Real.log ε) / (-Real.log (1 - ζ)) < q) :
    1 - (1 - (1 - ζ) ^ q) ^ χ < ε := by
  have h1ζ0 : 0 < 1 - ζ := by linarith
  have h1ζ1 : 1 - ζ < 1 := by linarith
  have hlog_neg : Real.log (1 - ζ) < 0 := Real.log_neg h1ζ0 h1ζ1
  have hχ_pos : (0 : ℝ) < χ := Nat.cast_pos.mpr hχ
  have hmul : Real.log χ - Real.log ε < q * (-Real.log (1 - ζ)) :=
    (div_lt_iff₀ (neg_pos.mpr hlog_neg)).mp hq
  have hlog_lt : Real.log ((1 - ζ) ^ q) < Real.log (ε / χ) := by
    rw [Real.log_pow, Real.log_div hε0.ne' hχ_pos.ne']
    linarith
  have hpow_lt : (1 - ζ) ^ q < ε / χ :=
    (Real.log_lt_log_iff (pow_pos h1ζ0 q) (div_pos hε0 hχ_pos)).mp hlog_lt
  have hχ_mul : (χ : ℝ) * (1 - ζ) ^ q < ε := by
    have := (lt_div_iff₀ hχ_pos).mp hpow_lt
    linarith
  have hle1 : (1 - ζ) ^ q ≤ 1 := pow_le_one₀ h1ζ0.le h1ζ1.le
  have hbern : 1 + (χ : ℝ) * (-(1 - ζ) ^ q) ≤ (1 + -(1 - ζ) ^ q) ^ χ :=
    one_add_mul_le_pow (by linarith) χ
  simp only [← sub_eq_add_neg] at hbern
  linarith

/-! ### Theorem 1.3 (`\label{thm:main}`, `intro.tex:97–101`) -/

/-- Batch counting reduction from `SharpTwoSAT` to `uniformReliability Q` for any
homomorphism-closed query `Q` having a tight edge, combining **Proposition 4.17**,
**Proposition 5.3**, and **Proposition 6.1**. -/
theorem batchReducible_sharpTwoSAT_uniformReliability_of_hasTightEdge {σ : Type}
    [Finite σ] [DecidableEq σ] {Q : Query σ} (hQ : Q.IsHomClosed) (htight : Q.HasTightEdge) :
    PolyTimeBatchReducible encCNF encNat (encDBInstance σ) encNat Nat.size
      SharpTwoSAT (uniformReliability Q) := by
  obtain ⟨M₀⟩ := Q.exists_criticalModel hQ htight
  by_cases hex : ∃ M : CriticalModel Q, M.IsNonIterable
  · obtain ⟨_, hM⟩ := hex
    exact batchReducible_sharpTwoSAT_uniformReliability_of_nonIterable hQ hM
  · refine batchReducible_sharpTwoSAT_uniformReliability_of_forall_iterable hQ M₀ fun M ↦ ?_
    by_contra hn
    exact hex ⟨M, hn⟩

/-- Tight-edge dichotomy combining **Proposition 4.17**, **Proposition 5.3**, and
**Proposition 6.1**: every homomorphism-closed query `Q` over a finite binary signature `σ` that
has a model with a tight edge has `#P`-hard uniform reliability. -/
theorem uniformReliability_sharpPHard_of_hasTightEdge {σ : Type} [Finite σ] [DecidableEq σ]
    {Q : Query σ} (hQ : Q.IsHomClosed) (htight : Q.HasTightEdge) :
    CountingTuringHard (encDBInstance σ) (uniformReliability Q) :=
  countingTuringHard_of_batch_sharpTwoSAT
    (batchReducible_sharpTwoSAT_uniformReliability_of_hasTightEdge hQ htight)

/-- **Theorem 1.3 (Main result)** (`\label{thm:main}`, `intro.tex:97–101`, `iter.tex:1406–1408`):
for any finite relational signature `σ` of arity two and any unbounded homomorphism-closed Boolean
query `Q : Query σ`, the uniform reliability problem `uniformReliability Q` is `#P`-hard under
polynomial-time counting Turing reductions (`CountingTuringHard`). Proved solely under standard
Lean axioms. -/
theorem uniformReliability_sharpPHard {σ : Type} [Finite σ] [DecidableEq σ]
    {Q : Query σ} (hQ : Q.IsHomClosed) (hUnb : Q.IsUnbounded) :
    CountingTuringHard (encDBInstance σ) (uniformReliability Q) :=
  uniformReliability_sharpPHard_of_hasTightEdge hQ (exists_tightEdge_of_isUnbounded hQ hUnb)

/-- **Theorem 1.3 (general unary and binary arity-two signatures)** (`\label{thm:main}`,
`intro.tex:97–101`, `prelim.tex:13–18`): for any finite relational signature `(σ₁, σ₂)` consisting
of unary relations `σ₁` and binary relations `σ₂` and any unbounded homomorphism-closed Boolean
query `Q : ArityTwoQuery σ₁ σ₂`, the uniform reliability problem `arityTwoUniformReliability Q` is
`#P`-hard under polynomial-time counting Turing reductions (`CountingTuringHard`). Proved solely
under standard Lean axioms. -/
theorem arityTwoUniformReliability_sharpPHard {σ₁ σ₂ : Type}
    [Finite σ₁] [Finite σ₂] [DecidableEq σ₁] [DecidableEq σ₂]
    {Q : ArityTwoQuery σ₁ σ₂} (hQ : Q.IsHomClosed) (hUnb : Q.IsUnbounded) :
    CountingTuringHard (encArityTwoInstance σ₁ σ₂) (arityTwoUniformReliability Q) := by
  have hQbin := Q.toBinaryQuery_isHomClosed hQ
  have hbin : PolyTimeBatchReducible encCNF encNat (encDBInstance (σ₁ ⊕ σ₂)) encNat Nat.size
      SharpTwoSAT (uniformReliability Q.toBinaryQuery) :=
    batchReducible_sharpTwoSAT_uniformReliability_of_hasTightEdge hQbin
      (exists_tightEdge_of_isUnbounded hQbin (Q.toBinaryQuery_isUnbounded hQ hUnb))
  have hred : PolyTimeBatchReducible (encDBInstance (σ₁ ⊕ σ₂)) encNat
      (encArityTwoInstance σ₁ σ₂) encNat Nat.size
      (uniformReliability Q.toBinaryQuery) (arityTwoUniformReliability Q) := by
    let isDiag (F : Fact (σ₁ ⊕ σ₂)) : Bool :=
      match F.rel with
      | .inl _ => decide (F.fst = F.snd)
      | .inr _ => true
    let dropOff (J : DBInstance (σ₁ ⊕ σ₂)) : ArityTwoInstance σ₁ σ₂ := decodeArityTwoInstance J
    let offCount (J : DBInstance (σ₁ ⊕ σ₂)) : ℕ := (J.filter fun F ↦ !isDiag F).card
    have henc_Jd (J : DBInstance (σ₁ ⊕ σ₂)) :
        encodeArityTwoInstance (dropOff J) = J.filter fun F ↦ isDiag F = true := by
      ext G
      simp only [mem_encodeArityTwoInstance, dropOff, mem_decodeArityTwoInstance,
        Finset.mem_filter]
      constructor
      · rintro ⟨f, ⟨G', hG', hf⟩, rfl⟩
        cases G' with | mk r x y =>
        cases r
        · by_cases hxy : x = y
          · subst hxy
            rw [ArityTwoFact.ofBinary?_inl_self] at hf
            cases hf; exact ⟨hG', by simp [isDiag]⟩
          · rw [ArityTwoFact.ofBinary?_inl_of_ne hxy] at hf; cases hf
        · rw [ArityTwoFact.ofBinary?_inr] at hf
          cases hf; exact ⟨hG', by simp [isDiag]⟩
      · rintro ⟨hGJ, hd⟩
        cases G with | mk r x y =>
        cases r <;> simp only [isDiag, decide_eq_true_eq] at hd
        · subst hd
          exact ⟨.unary _ x, ⟨_, hGJ, ArityTwoFact.ofBinary?_inl_self _ x⟩,
            ArityTwoFact.toBinary_unary _ x⟩
        · exact ⟨.binary _ x y, ⟨_, hGJ, ArityTwoFact.ofBinary?_inr _ x y⟩,
            ArityTwoFact.toBinary_binary _ x y⟩
    have hcount (J : DBInstance (σ₁ ⊕ σ₂)) :
        uniformReliability Q.toBinaryQuery J =
          2 ^ offCount J * arityTwoUniformReliability Q (dropOff J) := by
      classical
      set Jd := J.filter fun F ↦ isDiag F = true
      set Jo := J.filter fun F ↦ (!isDiag F) = true
      have hdisj : Disjoint Jo Jd := Finset.disjoint_left.mpr fun F h1 h2 ↦ by
        have b1 := (Finset.mem_filter.mp h1).2
        have b2 := (Finset.mem_filter.mp h2).2
        simp [b2] at b1
      have hunion : Jo ∪ Jd = J := by
        ext F; simp only [Jo, Jd, Finset.mem_union, Finset.mem_filter]
        cases isDiag F <;> simp
      have hdec_union (A B : DBInstance (σ₁ ⊕ σ₂)) (hA : A ⊆ Jo) :
          decodeArityTwoInstance (A ∪ B) = decodeArityTwoInstance B := by
        ext f
        simp only [mem_decodeArityTwoInstance, Finset.mem_union]
        refine ⟨fun ⟨G, hG, hf⟩ ↦ ⟨G, hG.resolve_left fun hGA ↦ ?_, hf⟩,
          fun ⟨G, hGB, hf⟩ ↦ ⟨G, Or.inr hGB, hf⟩⟩
        have hnd := (Finset.mem_filter.mp (hA hGA)).2
        cases G with | mk r x y =>
        cases r
        · by_cases hxy : x = y
          · subst hxy; simp [isDiag] at hnd
          · rw [ArityTwoFact.ofBinary?_inl_of_ne hxy] at hf; cases hf
        · simp [isDiag] at hnd
      have hbij : J.powerset.filter (fun J' ↦ Q.toBinaryQuery J') =
          (Jo.powerset ×ˢ (Jd.powerset.filter fun B ↦ Q.toBinaryQuery B)).image
            (fun p ↦ p.1 ∪ p.2) := by
        ext J'
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, Finset.mem_product]
        constructor
        · rintro ⟨hJ', hQJ'⟩
          have heq : (J' ∩ Jo) ∪ (J' ∩ Jd) = J' := by
            rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_eq_left.mpr hJ']
          refine ⟨(J' ∩ Jo, J' ∩ Jd), ⟨Finset.inter_subset_right, Finset.inter_subset_right, ?_⟩,
            heq⟩
          rw [Q.toBinaryQuery_iff] at hQJ' ⊢
          rwa [← hdec_union (J' ∩ Jo) (J' ∩ Jd) Finset.inter_subset_right, heq]
        · rintro ⟨⟨A, B⟩, ⟨hA, hB, hQB⟩, rfl⟩
          refine ⟨hunion ▸ Finset.union_subset_union hA hB, ?_⟩
          rw [Q.toBinaryQuery_iff] at hQB ⊢
          rwa [hdec_union A B hA]
      have hinj : Set.InjOn (fun p : DBInstance (σ₁ ⊕ σ₂) × DBInstance (σ₁ ⊕ σ₂) ↦ p.1 ∪ p.2)
          (Jo.powerset ×ˢ (Jd.powerset.filter fun B ↦ Q.toBinaryQuery B) : Finset _) := by
        rintro ⟨A₁, B₁⟩ h1 ⟨A₂, B₂⟩ h2 heq
        have sA1 := Finset.mem_powerset.mp (Finset.mem_product.mp h1).1
        have sB1 := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp h1).2).1
        have sA2 := Finset.mem_powerset.mp (Finset.mem_product.mp h2).1
        have sB2 := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp h2).2).1
        have eA : A₁ = A₂ := by
          have h := congrArg (· ∩ Jo) heq; dsimp at h
          rwa [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
            Finset.inter_eq_left.mpr sA1, Finset.inter_eq_left.mpr sA2,
            Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left sB1),
            Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left sB2),
            Finset.union_empty, Finset.union_empty] at h
        have eB : B₁ = B₂ := by
          have h := congrArg (· ∩ Jd) heq; dsimp at h
          rwa [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
            Finset.inter_eq_left.mpr sB1, Finset.inter_eq_left.mpr sB2,
            Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left sA1),
            Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left sA2),
            Finset.empty_union, Finset.empty_union] at h
        exact Prod.ext eA eB
      have hUR_Jd : uniformReliability Q.toBinaryQuery Jd =
          arityTwoUniformReliability Q (dropOff J) := by
        have hJd_eq : encodeArityTwoInstance (dropOff J) = Jd := henc_Jd J
        rw [← hJd_eq, uniformReliability_toBinaryQuery_encode]
      change (J.powerset.filter fun J' ↦ Q.toBinaryQuery J').card = _
      rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_powerset]
      exact congrArg (2 ^ Jo.card * ·) hUR_Jd
    have hisDiag : ComputableInPolyTime isDiag (encFact (σ₁ ⊕ σ₂)) encBool := by
      have : Fintype σ₁ := Fintype.ofFinite σ₁
      have hFraw : ComputableInPolyTime (fun F : Fact (σ₁ ⊕ σ₂) ↦ (F.rel, (F.fst, F.snd)))
          (encFact (σ₁ ⊕ σ₂)) (encPair (encFinite (σ₁ ⊕ σ₂)) (encPair encNat encNat)) :=
        (ComputableInPolyTime.id' (encIn := encFact (σ₁ ⊕ σ₂))).of_enc_eq fun _ ↦ rfl
      have hrel : ComputableInPolyTime (fun F : Fact (σ₁ ⊕ σ₂) ↦ match F.rel with
          | .inl _ => true | .inr _ => false) (encFact (σ₁ ⊕ σ₂)) encBool := by
        have hcheck : ∀ us : List σ₁, ComputableInPolyTime
            (fun r : σ₁ ⊕ σ₂ ↦ decide (∃ u ∈ us, r = .inl u))
            (encFinite (σ₁ ⊕ σ₂)) encBool := by
          intro us; induction us with
          | nil =>
            exact (ComputableInPolyTime.const (encOut := encBool) false).of_enc_eq fun _ ↦ by simp
          | cons u rest ih =>
            have hequ : ComputableInPolyTime (fun r : σ₁ ⊕ σ₂ ↦ decide (r = .inl u))
                (encFinite (σ₁ ⊕ σ₂)) encBool :=
              ComputableInPolyTime.decide_eq'
                (ComputableInPolyTime.id' (encIn := encFinite (σ₁ ⊕ σ₂)))
                (ComputableInPolyTime.const (encOut := encFinite (σ₁ ⊕ σ₂)) (.inl u))
            exact (ComputableInPolyTime.bool_or' hequ ih).of_enc_eq fun r ↦
              congrArg encBool (by by_cases h : r = .inl u <;> simp [h])
        refine ((hcheck (Finset.univ : Finset σ₁).toList).comp
          ((ComputableInPolyTime.fst (encFinite (σ₁ ⊕ σ₂))
            (encPair encNat encNat)).comp hFraw)).of_enc_eq fun F ↦ congrArg encBool ?_
        dsimp only [Function.comp_apply]
        have hiff (r : σ₁ ⊕ σ₂) :
            (match r with | .inl _ => true | .inr _ => false) =
              decide (∃ u ∈ (Finset.univ : Finset σ₁).toList, r = .inl u) := by
          cases r <;> simp
        exact hiff F.rel
      have hxy := (ComputableInPolyTime.snd (encFinite (σ₁ ⊕ σ₂))
        (encPair encNat encNat)).comp hFraw
      have heq_xy : ComputableInPolyTime (fun F : Fact (σ₁ ⊕ σ₂) ↦ decide (F.fst = F.snd))
          (encFact (σ₁ ⊕ σ₂)) encBool :=
        (ComputableInPolyTime.decide_eq'
          ((ComputableInPolyTime.fst encNat encNat).comp hxy)
          ((ComputableInPolyTime.snd encNat encNat).comp hxy)).of_enc_eq fun _ ↦ rfl
      refine (hrel.ite' heq_xy (ComputableInPolyTime.const (encOut := encBool) true)).of_enc_eq
        fun F ↦ congrArg encBool ?_
      dsimp only [isDiag]; cases F.rel <;> simp
    have hdrop : ComputableInPolyTime dropOff (encDBInstance (σ₁ ⊕ σ₂))
        (encArityTwoInstance σ₁ σ₂) := by
      have hflt := (ComputableInPolyTime.filterWithInput
        (test := fun (_ : DBInstance (σ₁ ⊕ σ₂)) (F : Fact (σ₁ ⊕ σ₂)) ↦ isDiag F)
        (computableInPolyTime_instanceToList (σ₁ ⊕ σ₂))
        (hisDiag.comp (ComputableInPolyTime.snd (encDBInstance (σ₁ ⊕ σ₂))
          (encFact (σ₁ ⊕ σ₂))))).of_enc_eq fun _ ↦ rfl
      refine (computableInPolyTime_toDBInstance.comp hflt).of_enc_eq fun J ↦ ?_
      rw [encArityTwoInstance_apply, henc_Jd]
      congr 1; ext G
      simp [List.mem_toFinset, mem_instanceToList, Finset.mem_filter]
    have hoff : ComputableInPolyTime offCount (encDBInstance (σ₁ ⊕ σ₂)) encUnary := by
      have hflt := (ComputableInPolyTime.filterWithInput
        (test := fun (_ : DBInstance (σ₁ ⊕ σ₂)) (F : Fact (σ₁ ⊕ σ₂)) ↦ !isDiag F)
        (computableInPolyTime_instanceToList (σ₁ ⊕ σ₂))
        ((ComputableInPolyTime.bool_not.comp hisDiag).comp
          (ComputableInPolyTime.snd (encDBInstance (σ₁ ⊕ σ₂))
            (encFact (σ₁ ⊕ σ₂))))).of_enc_eq fun _ ↦ rfl
      refine ((ComputableInPolyTime.length (encFact (σ₁ ⊕ σ₂))).comp hflt).of_enc_eq fun J ↦
        congrArg encUnary ?_
      dsimp only [offCount, Function.comp_apply]
      rw [← List.toFinset_card_of_nodup ((nodup_instanceToList J).filter _)]
      congr 1; ext F; simp [mem_instanceToList]
    have hbound : ComputableInPolyTime (fun J : DBInstance (σ₁ ⊕ σ₂) ↦ J.card + 1)
        (encDBInstance (σ₁ ⊕ σ₂)) encUnary :=
      ComputableInPolyTime.unary_add.comp
        (computableInPolyTime_instanceCard.prod (ComputableInPolyTime.const (encOut := encUnary) 1))
    have hpow2 : ComputableInPolyTime (fun k : ℕ ↦ 2 ^ k) encUnary encNat :=
      (computableInPolyTime_ratRoundNat.comp
        (ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const (encOut := encRat) (2 : ℚ))
          (ComputableInPolyTime.id' (encIn := encUnary)))).of_enc_eq fun k ↦
        congrArg encNat (ratRoundNat_eq_of_abs_sub_lt_half (by push_cast; norm_num)).symm
    have hrec : ComputableInPolyTime
        (fun p : DBInstance (σ₁ ⊕ σ₂) × ℕ ↦ 2 ^ offCount p.1 * p.2)
        (encPair (encDBInstance (σ₁ ⊕ σ₂)) encNat) encNat :=
      ComputableInPolyTime.binary_mul'
        (hpow2.comp (hoff.comp (ComputableInPolyTime.fst (encDBInstance (σ₁ ⊕ σ₂)) encNat)))
        (ComputableInPolyTime.snd (encDBInstance (σ₁ ⊕ σ₂)) encNat)
    refine PolyTimeBatchReducible.of_single 0 dropOff (fun J ↦ J.card + 1)
      (fun p ↦ 2 ^ offCount p.1 * p.2) hdrop hbound hrec (fun J ↦ ?_)
      (fun J ↦ (hcount J).symm)
    have hle_card : (dropOff J).card ≤ J.card := by
      have hcard_eq : (encodeArityTwoInstance (dropOff J)).card = (dropOff J).card :=
        Finset.card_image_of_injective _ ArityTwoFact.toBinary_injective
      rw [← hcard_eq, henc_Jd]
      exact Finset.card_filter_le _ _
    have hUR_le : arityTwoUniformReliability Q (dropOff J) ≤ 2 ^ J.card :=
      (arityTwoUniformReliability_le_two_pow Q (dropOff J)).trans
        (Nat.pow_le_pow_right (by omega) hle_card)
    exact Nat.size_le.mpr (hUR_le.trans_lt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)))
  exact countingTuringHard_of_batch_sharpTwoSAT (hbin.trans hred)

/-! ### Polynomial-time instance decoders and `P = NP` collapse corollaries -/

/-- Polynomial-time decoder for `encDBInstance σ` over any nonempty finite binary signature `σ`. -/
noncomputable def decoderDBInstance (σ : Type) [Finite σ] [Nonempty σ] [DecidableEq σ] :
    Decoder (encDBInstance σ) := by
  have : Fintype σ := Fintype.ofFinite σ
  let dflt : σ := Classical.arbitrary σ
  let decFinFn (l : List σ) (w : List Bool) : σ :=
    l.foldr (fun s acc ↦ if w = encFinite σ s then s else acc) dflt
  have hdecFin_pt : ∀ l : List σ, ComputableInPolyTime (decFinFn l) encBits (encFinite σ) := by
    intro l; induction l with
    | nil => exact ComputableInPolyTime.const (encOut := encFinite σ) dflt
    | cons s ss ih =>
      exact ((ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.id' (encIn := encBits))
        (ComputableInPolyTime.const (encOut := encBits) (encFinite σ s))).ite'
        (ComputableInPolyTime.const (encOut := encFinite σ) s) ih).of_enc_eq fun w ↦
        congrArg (encFinite σ) (by dsimp [decFinFn]; by_cases h : w = encFinite σ s <;> simp [h])
  have hdecFin_mem : ∀ (l : List σ) (x : σ), x ∈ l → decFinFn l (encFinite σ x) = x := by
    intro l x; induction l with
    | nil => simp
    | cons s ss ih =>
      intro hx; dsimp [decFinFn]
      by_cases h : encFinite σ x = encFinite σ s
      · rw [ite_eq_left h]; exact ((encFinite σ).injective h).symm
      · rw [ite_eq_right h]
        exact ih ((List.mem_cons.mp hx).resolve_left fun r ↦ h (congrArg _ r))
  let decFin : Decoder (encFinite σ) :=
    { decode := decFinFn (Finset.univ : Finset σ).toList
      computable := (hdecFin_pt _).exists_degree
      decode_enc := fun x ↦ hdecFin_mem _ x (Finset.mem_toList.mpr (Finset.mem_univ x)) }
  let d0 := decFin.pair (Decoder.pair Decoder.nat Decoder.nat)
  let decFact : Decoder (encFact σ) :=
    { decode := fun w ↦ let p := d0.decode w; ⟨p.1, p.2.1, p.2.2⟩
      computable := (d0.computableInPolyTime.of_enc_eq fun _ ↦ rfl).exists_degree
      decode_enc := fun F ↦ by
        have henc : encFact σ F = encPair (encFinite σ) (encPair encNat encNat)
            (F.rel, (F.fst, F.snd)) := rfl
        dsimp only; rw [henc, d0.decode_enc] }
  let decList := Decoder.list decFact
  refine
    { decode := fun w ↦ (decList.decode w).toFinset
      computable := (computableInPolyTime_toDBInstance.comp
        decList.computableInPolyTime).exists_degree
      decode_enc := fun I ↦ ?_ }
  have henc := encDBInstance_apply I
  rw [henc, decList.decode_enc]
  ext F; simp [mem_instanceToList]

/-- Complexity collapse corollary of **Theorem 1.3**: if the uniform reliability problem for any
unbounded homomorphism-closed Boolean query `Q : Query σ` over a finite binary signature `σ` is
computable in polynomial time, then `#P ⊆ FP` and `P = NP` under every input encoding. -/
theorem uniformReliability_polyTime_implies_P_eq_NP {σ : Type} [Finite σ] [DecidableEq σ]
    {Q : Query σ} (hQ : Q.IsHomClosed) (hUnb : Q.IsUnbounded)
    (hpoly : ComputableInPolyTime (uniformReliability Q) (encDBInstance σ) encNat) :
    (∀ ⦃α : Type⦄ (encA : α ↪ List Bool) (g : α → ℕ),
      g ∈ SharpP encA → ComputableInPolyTime g encA encNat) ∧
    (∀ ⦃α : Type⦄ (encA : α ↪ List Bool), P encA = NP encA) := by
  have : Nonempty σ := by
    by_contra hempty
    have : IsEmpty σ := not_nonempty_iff.mp hempty
    obtain ⟨I, _, hgt⟩ :=
      Query.isUnbounded_iff_forall_exists_minimal_card_gt.mp hUnb 0
    obtain ⟨F, _⟩ := Finset.card_pos.mp hgt
    exact isEmptyElim F.rel
  have hhard := uniformReliability_sharpPHard hQ hUnb
  let dec := decoderDBInstance σ
  have hFP : ∀ ⦃α : Type⦄ (encA : α ↪ List Bool) (g : α → ℕ),
      g ∈ SharpP encA → ComputableInPolyTime g encA encNat :=
    fun _ encA g hg ↦ (hhard encA g hg).computableInPolyTime_of_decoder dec hpoly
  refine ⟨hFP, fun _ encA ↦ ?_⟩
  have hSS : ComputableInPolyTime SharpSAT encCNF encNat :=
    hFP encCNF SharpSAT SharpSAT.mem_SharpP
  have hSAT : SAT ∈ P encCNF :=
    ⟨fun φ ↦ decide (0 < SharpSAT φ),
      ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hSS,
      fun φ ↦ by rw [decide_eq_true_eq, SharpSAT, Cslib.Logic.PL.CNF.modelCount_pos_iff]; rfl⟩
  exact Ladner.P_eq_NP_of_SAT_mem_P hSAT encA

/-! ### Conjecture 1.2 (`\label{con:goal}`, `intro.tex:76–81`) -/

/-- Ground fact `R(a_0, …, a_{k-1})` over an arbitrary-arity relational signature `(σ, arity)`
(`intro.tex:76–81`). -/
structure RelFact {σ : Type} (arity : σ → ℕ) where
  /-- Relation symbol `R ∈ σ`. -/
  rel : σ
  /-- Tuple of `arity R` constants from `ℕ`. -/
  args : Fin (arity rel) → ℕ

noncomputable instance instDecidableEqRelFact {σ : Type} (arity : σ → ℕ) :
    DecidableEq (RelFact arity) :=
  Classical.decEq _

/-- Apply a renaming `h : ℕ → ℕ` to a `RelFact arity`. -/
def RelFact.map {σ : Type} {arity : σ → ℕ} (h : ℕ → ℕ) (F : RelFact arity) : RelFact arity :=
  ⟨F.rel, h ∘ F.args⟩

/-- Finite relational database instance over an arbitrary-arity signature `(σ, arity)`. -/
abbrev RelInstance {σ : Type} (arity : σ → ℕ) := Finset (RelFact arity)

/-- Homomorphism existence between arbitrary-arity database instances. -/
def RelHasHom {σ : Type} {arity : σ → ℕ} (I₁ I₂ : RelInstance arity) : Prop :=
  ∃ h : ℕ → ℕ, ∀ ⦃F⦄, F ∈ I₁ → F.map h ∈ I₂

/-- Boolean query over an arbitrary-arity signature `(σ, arity)`. -/
abbrev RelQuery {σ : Type} (arity : σ → ℕ) := RelInstance arity → Prop

/-- Homomorphism-closure on arbitrary-arity signatures (`intro.tex:29–33, 78`). -/
def RelQuery.IsHomClosed {σ : Type} {arity : σ → ℕ} (Q : RelQuery arity) : Prop :=
  ∀ ⦃I₁ I₂⦄, Q I₁ → RelHasHom I₁ I₂ → Q I₂

/-- UCQ equivalence on arbitrary-arity signatures (`intro.tex:10–13, 33`). -/
def RelQuery.IsEquivalentToUCQ {σ : Type} {arity : σ → ℕ} (Q : RelQuery arity) : Prop :=
  ∃ 𝒮 : Finset (RelInstance arity),
    ∀ I : RelInstance arity, Q I ↔ ∃ K ∈ 𝒮, RelHasHom K I

/-- Canonical binary encoding of `RelFact arity` over a finite signature `σ`. -/
noncomputable def encRelFact {σ : Type} [Finite σ] (arity : σ → ℕ) :
    RelFact arity ↪ List Bool where
  toFun F := encPair (encFinite σ) (encList encNat) (F.rel, List.ofFn F.args)
  inj' F₁ F₂ h := by
    obtain ⟨hr, hl⟩ := Prod.mk.inj ((encPair (encFinite σ) (encList encNat)).injective h)
    cases F₁ with | mk r₁ a₁ =>
    cases F₂ with | mk r₂ a₂ =>
    dsimp at hr hl; subst hr
    congr 1; funext i
    have := congrArg (·[i.1]?) hl
    simpa using this

private def bitsCode : List Bool → ℕ
  | [] => 1
  | b :: bs => 2 * bitsCode bs + if b then 1 else 0

private lemma bitsCode_pos : ∀ l : List Bool, 0 < bitsCode l
  | [] => by decide
  | _ :: bs => by have := bitsCode_pos bs; dsimp [bitsCode]; split_ifs <;> omega

private lemma bitsCode_inj : Function.Injective bitsCode := by
  intro l₁; induction l₁ with
  | nil =>
    intro l₂ h; cases l₂ with
    | nil => rfl
    | cons b bs => have := bitsCode_pos bs; dsimp [bitsCode] at h; split_ifs at h <;> omega
  | cons b₁ bs₁ ih =>
    intro l₂ h; cases l₂ with
    | nil => have := bitsCode_pos bs₁; dsimp [bitsCode] at h; split_ifs at h <;> omega
    | cons b₂ bs₂ =>
      dsimp [bitsCode] at h
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂ <;>
          simp only [↓reduceIte, Bool.false_eq_true] at h <;> first | rfl | omega
      subst hb
      exact congrArg (b₁ :: ·) (ih (by cases b₁ <;>
        simp only [↓reduceIte, Bool.false_eq_true] at h <;> omega))

private def relFactLe {σ : Type} [Finite σ] {arity : σ → ℕ} (F₁ F₂ : RelFact arity) : Prop :=
  bitsCode (encRelFact arity F₁) ≤ bitsCode (encRelFact arity F₂)

private noncomputable instance instDecidableRelRelFactLe {σ : Type} [Finite σ] {arity : σ → ℕ} :
    DecidableRel (relFactLe (arity := arity)) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ≤ _))

private instance instIsTransRelFactLe {σ : Type} [Finite σ] {arity : σ → ℕ} :
    IsTrans (RelFact arity) relFactLe :=
  ⟨fun _ _ _ ↦ Nat.le_trans⟩

private instance instAntisymmRelFactLe {σ : Type} [Finite σ] {arity : σ → ℕ} :
    Std.Antisymm (relFactLe (arity := arity)) :=
  ⟨fun _ _ h1 h2 ↦ (encRelFact arity).injective (bitsCode_inj (Nat.le_antisymm h1 h2))⟩

private instance instTotalRelFactLe {σ : Type} [Finite σ] {arity : σ → ℕ} :
    Std.Total (relFactLe (arity := arity)) :=
  ⟨fun _ _ ↦ le_total _ _⟩

/-- Canonical binary encoding of `RelInstance arity` over a finite signature `σ`. -/
noncomputable def encRelInstance {σ : Type} [Finite σ] (arity : σ → ℕ) :
    RelInstance arity ↪ List Bool where
  toFun I := encList (encRelFact arity) (I.sort relFactLe)
  inj' I₁ I₂ h := by
    have hl := (encList (encRelFact arity)).injective h
    ext F
    rw [← Finset.mem_sort (r := relFactLe) (s := I₁),
      ← Finset.mem_sort (r := relFactLe) (s := I₂), hl]

/-- Uniform reliability on arbitrary-arity database instances (`intro.tex:60–62, 78–80`). -/
noncomputable def relUniformReliability {σ : Type} {arity : σ → ℕ}
    (Q : RelQuery arity) (I : RelInstance arity) : ℕ := by
  classical
  exact (I.powerset.filter fun I' ↦ Q I').card

/-- Rational tuple-independent database (TID) over `(σ, arity)`: a finite list of distinct facts
annotated with rational probabilities `p ∈ [0, 1]` (`intro.tex:3–7, 15–20`). -/
structure RelTID {σ : Type} (arity : σ → ℕ) where
  /-- underlying database instance `I`. -/
  inst : RelInstance arity
  /-- independent existence probability of each fact (totalized on all facts). -/
  prob : RelFact arity → ℚ
  /-- probabilities lie in `[0, 1]` on `inst`. -/
  prob_bounds : ∀ F ∈ inst, 0 ≤ prob F ∧ prob F ≤ 1

/-- Exact rational probabilistic query evaluation `PQE(Q)` on a `RelTID arity`
(`intro.tex:5–7, 15–20`). -/
noncomputable def relPQE {σ : Type} {arity : σ → ℕ} (Q : RelQuery arity)
    (T : RelTID arity) : ℚ := by
  classical
  exact ∑ I' ∈ T.inst.powerset,
    if Q I' then (∏ F ∈ I', T.prob F) * (∏ F ∈ T.inst \ I', (1 - T.prob F)) else 0

/-- **Conjecture 1.2** (`\label{con:goal}`, `intro.tex:76–81`, `conc.tex:17–24`): open dichotomy
conjecture for uniform reliability of homomorphism-closed queries on arbitrary finite relational
signatures (every homomorphism-closed query `Q` either has polynomial-time uniform reliability when
it is a safe UCQ, or has `#P`-hard uniform reliability; in particular every unbounded
homomorphism-closed query on an arbitrary finite signature has `#P`-hard uniform reliability). -/
def UniformReliabilityDichotomyConjecture : Prop :=
  ∀ (σ : Type) [Finite σ] (arity : σ → ℕ) (Q : RelQuery arity),
    Q.IsHomClosed →
    (Q.IsEquivalentToUCQ ∧
      ComputableInPolyTime (relUniformReliability Q) (encRelInstance arity) encNat) ∨
    CountingTuringHard (encRelInstance arity) (relUniformReliability Q)

/-- Unbounded half of **Conjecture 1.2** (`intro.tex:86–90`, `conc.tex:20–21`), whose arity-two
case is proved unconditionally in **Theorem 1.3** (`uniformReliability_sharpPHard`). -/
def UnboundedUniformReliabilityConjecture : Prop :=
  ∀ (σ : Type) [Finite σ] (arity : σ → ℕ) (Q : RelQuery arity),
    Q.IsHomClosed → ¬ Q.IsEquivalentToUCQ →
    CountingTuringHard (encRelInstance arity) (relUniformReliability Q)

/-! ### Unconditional non-degenerate joint non-vacuity witnesses -/

/-- Three-relation graph signature `{src, edge, snk}` for directed `s`–`t` reachability
(`intro.tex:66–70`). -/
inductive STRel : Type
  | src : STRel
  | edge : STRel
  | snk : STRel
  deriving DecidableEq

instance instFintypeSTRel : Fintype STRel where
  elems := {.src, .edge, .snk}
  complete x := by cases x <;> simp

/-- Canonical directed `s`–`t` path instance of edge length `n`:
`{src(0, 0), edge(0, 1), …, edge(n - 1, n), snk(n, n)}`. -/
def stPathInstance (n : ℕ) : DBInstance STRel :=
  insert ⟨.src, 0, 0⟩ (insert ⟨.snk, n, n⟩
    ((Finset.range n).image fun i ↦ (⟨.edge, i, i + 1⟩ : Fact STRel)))

/-- Directed `s`–`t` reachability Boolean graph query (`intro.tex:66–70`): `I` contains a directed
`edge`-walk of length `n ≥ 1` from a `src`-marked vertex to a `snk`-marked vertex. -/
def stReachQuery : Query STRel :=
  fun I ↦ ∃ n ≥ 1, HasHom (stPathInstance n) I

theorem stReachQuery_isHomClosed : stReachQuery.IsHomClosed :=
  fun _ _ ⟨n, hn, h1⟩ h2 ↦ ⟨n, hn, h1.trans h2⟩

theorem stPathInstance_card (n : ℕ) : (stPathInstance n).card = n + 2 := by
  have h1 : (⟨.src, 0, 0⟩ : Fact STRel) ∉ insert (⟨.snk, n, n⟩ : Fact STRel)
      ((Finset.range n).image fun i ↦ ⟨.edge, i, i + 1⟩) := by simp
  have h2 : (⟨.snk, n, n⟩ : Fact STRel) ∉
      (Finset.range n).image (fun i ↦ (⟨.edge, i, i + 1⟩ : Fact STRel)) := by simp
  rw [stPathInstance, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Fact.mk.inj h).2.1), Finset.card_range]

theorem stPathInstance_minimal {n : ℕ} (hn : 1 ≤ n) :
    stReachQuery.IsSubinstanceMinimal (stPathInstance n) := by
  refine ⟨⟨n, hn, HasHom.refl _⟩, fun J hJ ⟨m, _, h, hh⟩ ↦ ?_⟩
  have hsub := hJ.subset
  have hstep : ∀ k ≤ m, h k = k ∧ (k < m → (⟨.edge, k, k + 1⟩ : Fact STRel) ∈ J) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hs0 : (⟨.src, h 0, h 0⟩ : Fact STRel) ∈ J :=
        hh (F := ⟨.src, 0, 0⟩) (by simp [stPathInstance])
      have hs0' : h 0 = 0 := by
        have hs := hsub hs0
        simp only [stPathInstance, Finset.mem_insert, Finset.mem_image] at hs
        rcases hs with heq | heq | ⟨_, _, heq⟩
        · exact (Fact.mk.inj heq).2.1
        · exact absurd (Fact.mk.inj heq).1 (by decide)
        · exact absurd (Fact.mk.inj heq).1 (by decide)
      refine ⟨hs0', fun h0m ↦ ?_⟩
      have he0 : (⟨.edge, h 0, h 1⟩ : Fact STRel) ∈ J :=
        hh (F := ⟨.edge, 0, 1⟩) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_range.mpr h0m))))
      have hh1 : h 1 = 1 := by
        have he := hsub he0; rw [hs0'] at he
        simp only [stPathInstance, Finset.mem_insert, Finset.mem_image] at he
        rcases he with heq | heq | ⟨i, _, heq⟩
        · exact absurd (Fact.mk.inj heq).1 (by decide)
        · exact absurd (Fact.mk.inj heq).1 (by decide)
        · have hi := (Fact.mk.inj heq).2; omega
      rwa [hs0', hh1] at he0
    | succ k ih =>
      intro hkm
      have hhk := (ih (by omega)).1
      have hhk1 : h (k + 1) = k + 1 := by
        have he := hsub (hh (F := ⟨.edge, k, k + 1⟩)
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (show k < m by omega))))))
        simp only [Fact.map_mk, hhk, stPathInstance, Finset.mem_insert, Finset.mem_image] at he
        rcases he with heq | heq | ⟨i, _, heq⟩
        · exact absurd (Fact.mk.inj heq).1 (by decide)
        · exact absurd (Fact.mk.inj heq).1 (by decide)
        · have hi := (Fact.mk.inj heq).2; omega
      refine ⟨hhk1, fun hk1m ↦ ?_⟩
      have he1 : (⟨.edge, h (k + 1), h (k + 2)⟩ : Fact STRel) ∈ J :=
        hh (F := ⟨.edge, k + 1, k + 2⟩) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk1m))))
      have hhk2 : h (k + 2) = k + 2 := by
        have he := hsub he1; rw [hhk1] at he
        simp only [stPathInstance, Finset.mem_insert, Finset.mem_image] at he
        rcases he with heq | heq | ⟨i, _, heq⟩
        · exact absurd (Fact.mk.inj heq).1 (by decide)
        · exact absurd (Fact.mk.inj heq).1 (by decide)
        · have hi := (Fact.mk.inj heq).2; omega
      rwa [hhk1, hhk2] at he1
  have hsnkJ : (⟨.snk, h m, h m⟩ : Fact STRel) ∈ J :=
    hh (F := ⟨.snk, m, m⟩) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hsnk := hsub hsnkJ
  rw [(hstep m le_rfl).1] at hsnk hsnkJ
  have hmn : m = n := by
    simp only [stPathInstance, Finset.mem_insert, Finset.mem_image] at hsnk
    rcases hsnk with heq | heq | ⟨_, _, heq⟩
    · exact absurd (Fact.mk.inj heq).1 (by decide)
    · exact (Fact.mk.inj heq).2.1
    · exact absurd (Fact.mk.inj heq).1 (by decide)
  subst hmn
  exact hJ.not_subset fun F hF ↦ by
    simp only [stPathInstance, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hF
    rcases hF with rfl | rfl | ⟨i, hi, rfl⟩
    · have hs0 : (⟨.src, h 0, h 0⟩ : Fact STRel) ∈ J :=
        hh (F := ⟨.src, 0, 0⟩) (by simp [stPathInstance])
      rwa [(hstep 0 (by omega)).1] at hs0
    · exact hsnkJ
    · exact (hstep i hi.le).2 hi

theorem stReachQuery_isUnbounded : stReachQuery.IsUnbounded :=
  Query.isUnbounded_iff_forall_exists_minimal_card_gt.mpr fun k ↦
    ⟨stPathInstance (k + 1), stPathInstance_minimal (by omega),
      by rw [stPathInstance_card]; omega⟩

/-- **Joint non-vacuity witness 1 (iterable branch & Theorem 1.3)**: directed `s`–`t` reachability
`stReachQuery` is unconditionally homomorphism-closed and unbounded, so its uniform reliability
problem is `#P`-hard by **Theorem 1.3**. -/
theorem stReachQuery_sharpPHard :
    stReachQuery.IsHomClosed ∧ stReachQuery.IsUnbounded ∧
    CountingTuringHard (encDBInstance STRel) (uniformReliability stReachQuery) :=
  ⟨stReachQuery_isHomClosed, stReachQuery_isUnbounded,
   uniformReliability_sharpPHard stReachQuery_isHomClosed stReachQuery_isUnbounded⟩

/-- Seven-relation signature witnessing an unbounded homomorphism-closed graph query with a
non-iterable critical model (`{tagL, link, tagR}` for the weight-1 non-iterable CQ
`tagL(x), link(x, y), tagR(y)`, plus `{dSrc, dEdge1, dEdge2, dSnk}` for double-edge directed
reachability of weight 2). -/
inductive NonIterRel : Type
  | tagL : NonIterRel
  | link : NonIterRel
  | tagR : NonIterRel
  | dSrc : NonIterRel
  | dEdge1 : NonIterRel
  | dEdge2 : NonIterRel
  | dSnk : NonIterRel
  deriving DecidableEq

instance instFintypeNonIterRel : Fintype NonIterRel where
  elems := {.tagL, .link, .tagR, .dSrc, .dEdge1, .dEdge2, .dSnk}
  complete x := by cases x <;> simp

/-- Three-fact conjunctive model `{tagL(0, 0), link(0, 1), tagR(1, 1)}` (`intro.tex:110`). -/
def rstCQInstance : DBInstance NonIterRel :=
  {⟨.tagL, 0, 0⟩, ⟨.link, 0, 1⟩, ⟨.tagR, 1, 1⟩}

/-- Double-edge directed path of length `n` on `{dSrc, dEdge1, dEdge2, dSnk}`. -/
def doublePathInstance (n : ℕ) : DBInstance NonIterRel :=
  insert ⟨.dSrc, 0, 0⟩ (insert ⟨.dSnk, n, n⟩
    ((Finset.range n).biUnion fun i ↦ {⟨.dEdge1, i, i + 1⟩, ⟨.dEdge2, i, i + 1⟩}))

/-- Disjunction of the CQ `R(x), S(x, y), T(y)` and double-edge directed reachability: an unbounded
homomorphism-closed graph query possessing a non-iterable critical model. -/
def nonIterReachQuery : Query NonIterRel :=
  fun I ↦ HasHom rstCQInstance I ∨ ∃ n ≥ 1, HasHom (doublePathInstance n) I

/-- **Joint non-vacuity witness 2 (non-iterable branch — Proposition 5.3 & Theorem 1.3)**:
`nonIterReachQuery` is unconditionally homomorphism-closed, unbounded, and possesses a concrete
non-iterable critical model `M` (exercising Proposition 5.3 directly), hence has `#P`-hard uniform
reliability. -/
theorem nonIterReachQuery_sharpPHard :
    nonIterReachQuery.IsHomClosed ∧ nonIterReachQuery.IsUnbounded ∧
    (∃ M : CriticalModel nonIterReachQuery, M.IsNonIterable) ∧
    CountingTuringHard (encDBInstance NonIterRel) (uniformReliability nonIterReachQuery) := by
  have hhom : nonIterReachQuery.IsHomClosed := fun _ _ h h12 ↦
    h.elim (fun h1 ↦ Or.inl (h1.trans h12)) fun ⟨n, hn, h1⟩ ↦ Or.inr ⟨n, hn, h1.trans h12⟩
  have hno_rst {J : DBInstance NonIterRel} {n : ℕ} (hJ : J ⊆ doublePathInstance n) :
      ¬ HasHom rstCQInstance J := fun ⟨h, hh⟩ ↦ by
    have := hJ (hh (show ⟨.tagL, 0, 0⟩ ∈ rstCQInstance by simp [rstCQInstance]))
    simp [doublePathInstance] at this
  have hdmin {n : ℕ} (hn : 1 ≤ n) :
      nonIterReachQuery.IsSubinstanceMinimal (doublePathInstance n) := by
    refine ⟨Or.inr ⟨n, hn, HasHom.refl _⟩, fun J hJ hQJ ↦ ?_⟩
    obtain ⟨m, _, h, hh⟩ := hQJ.resolve_left (hno_rst hJ.subset)
    have hsub := hJ.subset
    have hstep : ∀ k ≤ m, h k = k ∧
        (k < m → (⟨.dEdge1, k, k + 1⟩ : Fact NonIterRel) ∈ J ∧
          (⟨.dEdge2, k, k + 1⟩ : Fact NonIterRel) ∈ J) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hs0' : h 0 = 0 := by
          have hs := hsub (hh (F := ⟨.dSrc, 0, 0⟩) (by simp [doublePathInstance]))
          simp only [Fact.map_mk, doublePathInstance, Finset.mem_insert, Finset.mem_biUnion,
            Finset.mem_singleton] at hs
          rcases hs with heq | heq | ⟨_, _, heq | heq⟩
          · exact (Fact.mk.inj heq).2.1
          · exact absurd (Fact.mk.inj heq).1 (by decide)
          · exact absurd (Fact.mk.inj heq).1 (by decide)
          · exact absurd (Fact.mk.inj heq).1 (by decide)
        refine ⟨hs0', fun h0m ↦ ?_⟩
        have e1 : (⟨.dEdge1, h 0, h 1⟩ : Fact NonIterRel) ∈ J :=
          hh (F := ⟨.dEdge1, 0, 1⟩) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr h0m, by simp⟩)))
        have e2 : (⟨.dEdge2, h 0, h 1⟩ : Fact NonIterRel) ∈ J :=
          hh (F := ⟨.dEdge2, 0, 1⟩) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr h0m, by simp⟩)))
        have hh1 : h 1 = 1 := by
          have he := hsub e1; rw [hs0'] at he
          simp only [doublePathInstance, Finset.mem_insert, Finset.mem_biUnion,
            Finset.mem_singleton] at he
          rcases he with heq | heq | ⟨_, _, heq | heq⟩
          · exact absurd (Fact.mk.inj heq).1 (by decide)
          · exact absurd (Fact.mk.inj heq).1 (by decide)
          · have hi := (Fact.mk.inj heq).2; omega
          · exact absurd (Fact.mk.inj heq).1 (by decide)
        rw [hs0', hh1] at e1 e2; exact ⟨e1, e2⟩
      | succ k ih =>
        intro hkm
        have hhk := (ih (by omega)).1
        have hhk1 : h (k + 1) = k + 1 := by
          have he := hsub (hh (F := ⟨.dEdge1, k, k + 1⟩)
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), by simp⟩))))
          simp only [Fact.map_mk, hhk, doublePathInstance, Finset.mem_insert, Finset.mem_biUnion,
            Finset.mem_singleton] at he
          rcases he with heq | heq | ⟨_, _, heq | heq⟩
          · exact absurd (Fact.mk.inj heq).1 (by decide)
          · exact absurd (Fact.mk.inj heq).1 (by decide)
          · have hi := (Fact.mk.inj heq).2; omega
          · exact absurd (Fact.mk.inj heq).1 (by decide)
        refine ⟨hhk1, fun hk1m ↦ ?_⟩
        have e1 : (⟨.dEdge1, h (k + 1), h (k + 2)⟩ : Fact NonIterRel) ∈ J :=
          hh (F := ⟨.dEdge1, k + 1, k + 2⟩) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨k + 1, Finset.mem_range.mpr hk1m, by simp⟩)))
        have e2 : (⟨.dEdge2, h (k + 1), h (k + 2)⟩ : Fact NonIterRel) ∈ J :=
          hh (F := ⟨.dEdge2, k + 1, k + 2⟩) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨k + 1, Finset.mem_range.mpr hk1m, by simp⟩)))
        have hhk2 : h (k + 2) = k + 2 := by
          have he := hsub e1; rw [hhk1] at he
          simp only [doublePathInstance, Finset.mem_insert, Finset.mem_biUnion,
            Finset.mem_singleton] at he
          rcases he with heq | heq | ⟨_, _, heq | heq⟩
          · exact absurd (Fact.mk.inj heq).1 (by decide)
          · exact absurd (Fact.mk.inj heq).1 (by decide)
          · have hi := (Fact.mk.inj heq).2; omega
          · exact absurd (Fact.mk.inj heq).1 (by decide)
        rw [hhk1, hhk2] at e1 e2; exact ⟨e1, e2⟩
    have hsnkJ : (⟨.dSnk, h m, h m⟩ : Fact NonIterRel) ∈ J :=
      hh (F := ⟨.dSnk, m, m⟩) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [(hstep m le_rfl).1] at hsnkJ
    have hmn : m = n := by
      have hsnk := hsub hsnkJ
      simp only [doublePathInstance, Finset.mem_insert, Finset.mem_biUnion,
        Finset.mem_singleton] at hsnk
      rcases hsnk with heq | heq | ⟨_, _, heq | heq⟩
      · exact absurd (Fact.mk.inj heq).1 (by decide)
      · exact (Fact.mk.inj heq).2.1
      · exact absurd (Fact.mk.inj heq).1 (by decide)
      · exact absurd (Fact.mk.inj heq).1 (by decide)
    subst hmn
    exact hJ.not_subset fun F hF ↦ by
      simp only [doublePathInstance, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_singleton] at hF
      rcases hF with rfl | rfl | ⟨i, hi, rfl | rfl⟩
      · have hs : (⟨.dSrc, h 0, h 0⟩ : Fact NonIterRel) ∈ J :=
          hh (F := ⟨.dSrc, 0, 0⟩) (by simp [doublePathInstance])
        rwa [(hstep 0 (by omega)).1] at hs
      · exact hsnkJ
      · exact (hstep i hi.le).2 hi |>.1
      · exact (hstep i hi.le).2 hi |>.2
  have hunb : nonIterReachQuery.IsUnbounded :=
    Query.isUnbounded_iff_forall_exists_minimal_card_gt.mpr fun k ↦
      ⟨doublePathInstance (k + 1), hdmin (by omega), by
        have hsub : ((Finset.range (k + 1)).image
            fun i ↦ (⟨.dEdge1, i, i + 1⟩ : Fact NonIterRel)) ⊆ doublePathInstance (k + 1) :=
          fun F hF ↦ by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hF
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_biUnion.mpr ⟨i, hi, by simp⟩))
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Fact.mk.inj h).2.1),
          Finset.card_range] at hc
        omega⟩
  -- Show `nonIterReachQuery.criticalWeight = 1` and `nonIterReachQuery.criticalExtraWeight = 2`
  -- (so `exists_nonIterable_of_criticalExtraWeight_pos` yields a non-iterable critical model!).
  have hcov01 : coveringFacts rstCQInstance 0 1 = {⟨.link, 0, 1⟩} := by
    ext F
    simp only [mem_coveringFacts, rstCQInstance, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl | rfl | rfl, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> simp_all
    · rintro rfl; simp
  have htight01 : nonIterReachQuery.IsTightEdge rstCQInstance 0 1 := by
    refine ⟨⟨⟨by omega, ⟨.link, 0, 1⟩, by simp [hcov01]⟩,
      ⟨⟨.tagL, 0, 0⟩, mem_leftIncidentFacts.mpr
        ⟨by simp [rstCQInstance], by simp [Fact.uses_mk], by simp [Fact.uses_mk]⟩⟩,
      ⟨⟨.tagR, 1, 1⟩, mem_rightIncidentFacts.mpr
        ⟨by simp [rstCQInstance], by simp [Fact.uses_mk], by simp [Fact.uses_mk]⟩⟩⟩,
      Or.inl (HasHom.refl _), fun hQd ↦ ?_⟩
    set md := freshBase rstCQInstance + 0 + 1
    have hmd : 2 ≤ md := by
      have h1 : 1 < freshBase rstCQInstance :=
        lt_freshBase_of_mem_dom (fst_mem_dom (F := ⟨.tagR, 1, 1⟩) (by simp [rstCQInstance]))
      dsimp [md]; omega
    have htype : edgeType rstCQInstance 0 1 = {(.link, true)} := by
      simp [edgeType_eq_image_coveringFacts, hcov01]
    have hD : dissoc rstCQInstance 0 1 =
        {⟨.tagL, 0, 0⟩, ⟨.tagR, 1, 1⟩, ⟨.link, 0, md + 1⟩, ⟨.link, md, 1⟩} := by
      rw [dissoc_eq_dissocWith, dissocWith_eq_union, hcov01, copyEdge_eq_instantiateEdgeType,
        copyEdge_eq_instantiateEdgeType, htype,
        show freshBase rstCQInstance + 0 + 1 = md from rfl]
      ext F
      simp only [instantiateEdgeType_singleton, mkEdgeFact_true, rstCQInstance, Finset.mem_union,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((⟨rfl | rfl | rfl, hne⟩ | rfl) | rfl)
        · exact Or.inl rfl
        · exact (hne rfl).elim
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl (Or.inl ⟨Or.inl rfl, by simp⟩)
        · exact Or.inl (Or.inl ⟨Or.inr (Or.inr rfl), by simp⟩)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr rfl
    rw [hD] at hQd
    rcases hQd with ⟨h, hh⟩ | ⟨n, _, h, hh⟩
    · have hL := hh (show ⟨.tagL, 0, 0⟩ ∈ rstCQInstance by simp [rstCQInstance])
      have hR := hh (show ⟨.tagR, 1, 1⟩ ∈ rstCQInstance by simp [rstCQInstance])
      have hS := hh (show ⟨.link, 0, 1⟩ ∈ rstCQInstance by simp [rstCQInstance])
      simp only [Fact.map_mk, Finset.mem_insert, Finset.mem_singleton, Fact.mk.injEq,
        reduceCtorEq, false_and, true_and, or_false, false_or] at hL hR hS
      omega
    · have hs := hh (show ⟨.dSrc, 0, 0⟩ ∈ doublePathInstance n by simp [doublePathInstance])
      simp at hs
  have hcw : nonIterReachQuery.criticalWeight = 1 :=
    le_antisymm
      ((by simp [edgeWeight_eq_card_coveringFacts, hcov01] : edgeWeight rstCQInstance 0 1 = 1) ▸
        nonIterReachQuery.criticalWeight_le htight01)
      (nonIterReachQuery.criticalWeight_pos ⟨rstCQInstance, 0, 1, htight01⟩)
  have hcew_pos : 0 < nonIterReachQuery.criticalExtraWeight := by
    obtain ⟨I, u, v, ht, hw, hξ⟩ :=
      nonIterReachQuery.exists_tightEdge_criticalExtraWeight ⟨rstCQInstance, 0, 1, htight01⟩
    rw [← hξ]
    have hQr : HasHom rstCQInstance I := ht.2.1.resolve_right fun ⟨n, hn, h, hh⟩ ↦ ht.2.2 <|
      Or.inr ⟨n, hn, h, fun F hF ↦ Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨hh hF, fun hc ↦ by
          simp only [doublePathInstance, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range,
            Finset.mem_singleton] at hF
          rcases hF with rfl | rfl | ⟨i, hi, rfl | rfl⟩
          · exact coveringFacts_isBinary hc rfl
          · exact coveringFacts_isBinary hc rfl
          · have h2 : (⟨.dEdge2, h i, h (i + 1)⟩ : Fact NonIterRel) ∈ coveringFacts I u v :=
              mem_coveringFacts.mpr ⟨ht.1.1.1, hh (F := ⟨.dEdge2, i, i + 1⟩)
                (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
                  ⟨i, Finset.mem_range.mpr hi, by simp⟩))), (mem_coveringFacts.mp hc).2.2⟩
            have hge := Finset.card_le_card (s := {⟨.dEdge1, h i, h (i + 1)⟩,
              ⟨.dEdge2, h i, h (i + 1)⟩}) (t := coveringFacts I u v) fun x hx ↦ by
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hc
              · rw [Finset.mem_singleton.mp hx']; exact h2
            rw [Finset.card_pair (by simp)] at hge
            change 2 ≤ edgeWeight I u v at hge; omega
          · have h1 : (⟨.dEdge1, h i, h (i + 1)⟩ : Fact NonIterRel) ∈ coveringFacts I u v :=
              mem_coveringFacts.mpr ⟨ht.1.1.1, hh (F := ⟨.dEdge1, i, i + 1⟩)
                (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
                  ⟨i, Finset.mem_range.mpr hi, by simp⟩))), (mem_coveringFacts.mp hc).2.2⟩
            have hge := Finset.card_le_card (s := {⟨.dEdge1, h i, h (i + 1)⟩,
              ⟨.dEdge2, h i, h (i + 1)⟩}) (t := coveringFacts I u v) fun x hx ↦ by
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact h1
              · rw [Finset.mem_singleton.mp hx']; exact hc
            rw [Finset.card_pair (by simp)] at hge
            change 2 ≤ edgeWeight I u v at hge; omega⟩))⟩
    obtain ⟨h, hh⟩ := hQr
    have hpair : (h 0 = u ∧ h 1 = v) ∨ (h 0 = v ∧ h 1 = u) := by
      by_contra hnp
      exact ht.2.2 (Or.inl ⟨h, fun F hF ↦ Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨hh hF, fun hc ↦ by
          simp only [rstCQInstance, Finset.mem_insert, Finset.mem_singleton] at hF
          rcases hF with rfl | rfl | rfl
          · exact coveringFacts_isBinary hc rfl
          · exact hnp (mem_coveringFacts.mp hc).2.2
          · exact coveringFacts_isBinary hc rfl⟩))⟩)
    have hL : (⟨.tagL, h 0, h 0⟩ : Fact NonIterRel) ∈ I :=
      hh (F := ⟨.tagL, 0, 0⟩) (by simp [rstCQInstance])
    exact Finset.card_pos.mpr ⟨⟨.tagL, h 0, h 0⟩, by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Finset.mem_union_left _
          ((mem_leftExtraFacts_iff ht.1.1.1).mpr (Or.inl ⟨hL, rfl, rfl⟩))
      · exact Finset.mem_union_right _
          ((mem_rightExtraFacts_iff ht.1.1.1).mpr (Or.inl ⟨hL, rfl, rfl⟩))⟩
  obtain ⟨M₀⟩ := nonIterReachQuery.exists_criticalModel hhom ⟨rstCQInstance, 0, 1, htight01⟩
  obtain ⟨M, hM⟩ := exists_nonIterable_of_criticalExtraWeight_pos hhom M₀ hcew_pos
  exact ⟨hhom, hunb, ⟨M, hM⟩, uniformReliability_sharpPHard_of_nonIterable hhom hM⟩

end Papers.arxiv_2209_11177
