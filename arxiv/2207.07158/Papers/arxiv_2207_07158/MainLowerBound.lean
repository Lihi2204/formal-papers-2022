module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghuvansh R. Saxena, Noah Singer, Madhu
   Sudan, Santhoshini Velusamy, "Streaming complexity of CSPs with randomly ordered
   constraints", arXiv:2207.07158, https://arxiv.org/abs/2207.07158, DOI:
   https://doi.org/10.1137/1.9781611977554.ch156. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2207_07158.Analytics
public import Papers.arxiv_2207_07158.GurmdLowerBound
public import Papers.arxiv_2207_07158.GurmdReduction
public import Papers.arxiv_2207_07158.HypergraphCycles
public import Papers.arxiv_2207_07158.Models

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Cslib.Probability.PMF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hybrid Reduction Theorem 3.4, Headline Theorem 1.4, and Non-Vacuity Witnesses

This module completes Section 3.3 (`files/03-gurmd.tex:173–263`, Algorithm 5, Lemma 3.8, and
Theorem 3.4) and proves the headline random-order `Max-CSP(ℱ)` lower bound Theorem 1.4
(`\label{thm:main-lb}`, `main.tex:148–150`) of Saxena, Singer, Sudan, and Velusamy,
*"Streaming complexity of CSPs with randomly ordered constraints"* (`arXiv:2207.07158`), under
standard Lean axioms, together with intended-domain joint non-vacuity witnesses for `Max-CUT`
(`q = 2, k = 2, ρ_min = 1 / 2`) and `Max-3Coloring` (`q = 3, k = 2, ρ_min = 2 / 3`).
-/

public section
noncomputable section

namespace Papers.arxiv_2207_07158

open scoped Cslib.Probability.PMF

open scoped BigOperators Cslib.Probability.PMF ENNReal NNReal

section HybridProtocolReduction

/-- Alice's sampling distribution `Ψ^A(x*)` in Line 1 of **Algorithm 5** (`\label{algo:pi}`,
`files/03-gurmd.tex:215`): samples `mA` YES triples conditioned on Alice's input `x*`. -/
def aliceSamplePMF {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (mA : ℕ) (xStar : Fin n → ZMod q) :
    PMF (List (GurmdSymbol q k n ℱ)) :=
  (pmfPi fun _ : Fin mA ↦ gurmdStepPMF hkn DY xStar true).map fun v ↦ bobToStream (packBobInput v)

/-- Bob's sampling distribution `Ψ^B(B)` in Line 2 of **Algorithm 5** (`\label{algo:pi}`,
`files/03-gurmd.tex:217`): appends `Ψ^{B, 2} ~ gurmdStreamNoPMF hkn DY mB` to
`Ψ^{B, 1} = bobToStream B`. -/
def bobSamplePMF {q k n m₀ : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (mB : ℕ) (B : BobInput q k n m₀ ℱ) :
    PMF (List (GurmdSymbol q k n ℱ)) :=
  (gurmdStreamNoPMF hkn DY mB).map fun ψ2 ↦ bobToStream B ++ ψ2

/-- **Lemma 3.8** (`\label{lemma:reduction-lb}`, `files/03-gurmd.tex:231–238, 246–262`):
for any block lengths `mA, m₀, mB : ℕ` (in particular `mA = (t - 1) * ⌊α n⌋₊`, `m₀ = ⌊α n⌋₊`,
`mB = (T - t) * ⌊α n⌋₊`), concatenating Alice's sample `Ψ^A(x*)` with Bob's sample `Ψ^B(B)`
produces the exact hybrid distribution `ℋ^stream(mA + m₀ + mB, mA + m₀)` when `(x*, B) ~ 𝒴^comm`,
and `ℋ^stream(mA + m₀ + mB, mA)` when `(x*, B) ~ 𝒩^comm`. -/
theorem gurmd_protocol_concat_eq_hybrid {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)}
    (hkn : k ≤ n) (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (mA m₀ mB : ℕ) :
    ((gurmdJointHybridPMF hkn DY m₀ m₀).bind fun Φ ↦
        (aliceSamplePMF hkn DY mA Φ.1).bind fun ψA ↦
          (bobSamplePMF hkn DY mB Φ.2).map fun ψB ↦ ψA ++ ψB) =
      gurmdStreamHybridPMF hkn DY (mA + m₀ + mB) (mA + m₀) ∧
    ((gurmdJointHybridPMF hkn DY m₀ 0).bind fun Φ ↦
        (aliceSamplePMF hkn DY mA Φ.1).bind fun ψA ↦
          (bobSamplePMF hkn DY mB Φ.2).map fun ψB ↦ ψA ++ ψB) =
      gurmdStreamHybridPMF hkn DY (mA + m₀ + mB) mA := by
  let symOf (r : KHyperedge k n × (Fin k → ZMod q) × (↥ℱ × OneWiseUnifPMF q k)) :
      GurmdSymbol q k n ℱ := (r.2.2.1, r.1, r.2.1)
  have hofFn_append : ∀ {d₁ d₂ : ℕ} (u : Fin d₁ → GurmdSymbol q k n ℱ)
      (v : Fin d₂ → GurmdSymbol q k n ℱ),
      List.ofFn u ++ List.ofFn v = List.ofFn (Fin.append u v) := fun {d₁ d₂} u v ↦
    List.ext_getElem (by simp) fun idx h1 h2 ↦ by
      by_cases hlt : idx < d₁
      · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn, List.getElem_ofFn]
        change u ⟨idx, hlt⟩ = Fin.append u v (Fin.castAdd d₂ ⟨idx, hlt⟩)
        rw [Fin.append_left]
      · have hge : d₁ ≤ idx := not_lt.mp hlt
        have hlt2 : idx - d₁ < d₂ := by simp at h2; omega
        rw [List.getElem_append_right (by simpa using hge), List.getElem_ofFn, List.getElem_ofFn]
        simp only [List.length_ofFn]
        have hfin : (⟨idx, by simpa using h2⟩ : Fin (d₁ + d₂)) = Fin.natAdd d₁ ⟨idx - d₁, hlt2⟩ :=
          Fin.ext (by simp; omega)
        rw [hfin, Fin.append_right]
  have hno_x : ∀ xStar : Fin n → ZMod q,
      gurmdStreamNoPMF hkn DY mB =
        (pmfPi fun _ : Fin mB ↦ gurmdStepPMF hkn DY xStar false).map
          (fun v ↦ List.ofFn fun i ↦ symOf (v i)) := fun xStar ↦ by
    rw [gurmdStreamNoPMF_eq_iid]
    have h1 : (gurmdStepPMF hkn DY xStar false).map symOf = noSymbolPMF hkn DY :=
      gurmdStepPMF_false_map_sym hkn DY xStar
    rw [← h1, ← pmfPi_map, PMF.map_comp]; rfl
  have hboth : ∀ (midYes : Bool) (tMid tTot : ℕ),
      (∀ i : Fin m₀, decide (i.val < tMid) = midYes) →
      (∀ idx : Fin (mA + m₀ + mB),
        decide (idx.val < tTot) =
          Fin.append (Fin.append (fun _ : Fin mA ↦ true) (fun _ : Fin m₀ ↦ midYes))
            (fun _ : Fin mB ↦ false) idx) →
      ((gurmdJointHybridPMF hkn DY m₀ tMid).bind fun Φ ↦
          (aliceSamplePMF hkn DY mA Φ.1).bind fun ψA ↦
            (bobSamplePMF hkn DY mB Φ.2).map fun ψB ↦ ψA ++ ψB) =
        gurmdStreamHybridPMF hkn DY (mA + m₀ + mB) tTot :=
    fun midYes tMid tTot hmid htot ↦ by
      rw [gurmdJointHybridPMF_eq_bind, gurmdStreamHybridPMF_eq_map, gurmdJointHybridPMF_eq_bind]
      unfold aliceSamplePMF bobSamplePMF
      simp only [hmid, htot, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp]
      refine congrArg (PMF.bind (Cslib.Probability.PMF.uniformOfFintype _)) (funext fun xStar ↦ ?_)
      simp_rw [hno_x xStar, PMF.map_comp, Function.comp_def]
      rw [PMF.bind_comm (pmfPi fun _ : Fin m₀ ↦ gurmdStepPMF hkn DY xStar midYes)
        (pmfPi fun _ : Fin mA ↦ gurmdStepPMF hkn DY xStar true)]
      have hjoin1 := pmfPi_append (fun _ : Fin mA ↦ gurmdStepPMF hkn DY xStar true)
        (fun _ : Fin m₀ ↦ gurmdStepPMF hkn DY xStar midYes)
      have hjoin2 := pmfPi_append
        (Fin.append (fun _ : Fin mA ↦ gurmdStepPMF hkn DY xStar true)
          (fun _ : Fin m₀ ↦ gurmdStepPMF hkn DY xStar midYes))
        (fun _ : Fin mB ↦ gurmdStepPMF hkn DY xStar false)
      have hfun_app : (fun idx : Fin (mA + m₀ + mB) ↦
          gurmdStepPMF hkn DY xStar
            (Fin.append (Fin.append (fun _ : Fin mA ↦ true) (fun _ : Fin m₀ ↦ midYes))
              (fun _ : Fin mB ↦ false) idx)) =
          Fin.append (Fin.append (fun _ : Fin mA ↦ gurmdStepPMF hkn DY xStar true)
            (fun _ : Fin m₀ ↦ gurmdStepPMF hkn DY xStar midYes))
            (fun _ : Fin mB ↦ gurmdStepPMF hkn DY xStar false) := funext fun idx ↦ by
        refine Fin.addCases (fun i12 ↦ ?_) (fun i3 ↦ by simp [Fin.append_right]) idx
        refine Fin.addCases (fun i1 ↦ by simp [Fin.append_left])
          (fun i2 ↦ by simp [Fin.append_left, Fin.append_right]) i12
      rw [hfun_app, ← hjoin2, ← hjoin1]
      simp only [PMF.map_bind, PMF.bind_bind, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun vA ↦ congrArg (PMF.bind _) (funext fun v0 ↦ ?_))
      simp only [Function.comp_apply, PMF.map_comp]
      refine congrArg (fun f ↦ (pmfPi _).map f) (funext fun vB ↦ ?_)
      simp only [Function.comp_apply, bobToStream_packBobInput, symOf]
      rw [← List.append_assoc, hofFn_append, hofFn_append]
      congr 1; funext idx
      refine Fin.addCases (fun i12 ↦ ?_) (fun i3 ↦ by simp [Fin.append_right]) idx
      refine Fin.addCases (fun i1 ↦ by simp [Fin.append_left])
        (fun i2 ↦ by simp [Fin.append_left, Fin.append_right]) i12
  refine ⟨hboth true m₀ (mA + m₀) (fun i ↦ by simp [i.isLt]) (fun idx ↦ ?_),
    hboth false 0 mA (fun i ↦ by simp) (fun idx ↦ ?_)⟩
  · refine Fin.addCases (fun i12 ↦ ?_) (fun i3 ↦ by simp [Fin.append_right]) idx
    refine Fin.addCases (fun i1 ↦ by simp [Fin.append_left]; omega)
      (fun i2 ↦ by simp [Fin.append_left, Fin.append_right]) i12
  · refine Fin.addCases (fun i12 ↦ ?_) (fun i3 ↦ by simp [Fin.append_right]; omega) idx
    refine Fin.addCases (fun i1 ↦ by simp [Fin.append_left])
      (fun i2 ↦ by simp [Fin.append_left, Fin.append_right]) i12

/-- **Algorithm 5 (`gurmdReductionProto`)** (`\label{algo:pi}`, `files/03-gurmd.tex:203–228`):
converts a deterministic `S`-bit streaming algorithm `ALG` distinguishing adjacent streaming hybrids
`ℋ^stream(mA + m₀ + mB, mA + m₀)` and `ℋ^stream(mA + m₀ + mB, mA)` into a randomized one-way
communication protocol `Π` with exact message length `‖Π‖ = S` achieving the exact same advantage on
`(ℋ(m₀, m₀), ℋ(m₀, 0))`. -/
def gurmdReductionProto {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (hDY_fin : DY.support.Finite) (mA m₀ mB : ℕ)
    (ALG : BoolStreamAlg (GurmdSymbol q k n ℱ)) :
    RandOneWayProto (Fin n → ZMod q) (BobInput q k n m₀ ℱ) := by
  classical
  -- Independent private randomness for Alice (`∀ x*, Ψ^A(x*)` via finite product over `x* ∈ ℤ_q^n`)
  -- and Bob (`Ψ^{B, 2} ~ gurmdStreamNoPMF hkn DY mB`).
  let xList : List (Fin n → ZMod q) := (Finset.univ : Finset (Fin n → ZMod q)).toList
  let aliceTablePMF : PMF ((Fin n → ZMod q) → List (GurmdSymbol q k n ℱ)) :=
    (pmfPi fun i : Fin xList.length ↦ aliceSamplePMF hkn DY mA xList[i]).map fun tbl x ↦
      match xList.idxOf? x with
      | some idx => if h : idx < xList.length then tbl ⟨idx, h⟩ else []
      | none => []
  let bobRandPMF : PMF (List (GurmdSymbol q k n ℱ)) := gurmdStreamNoPMF hkn DY mB
  let mkDet (tbl : (Fin n → ZMod q) → List (GurmdSymbol q k n ℱ))
      (ψ2 : List (GurmdSymbol q k n ℱ)) :
      DetOneWayProto (Fin n → ZMod q) (BobInput q k n m₀ ℱ) :=
    { len := ALG.space
      msg := fun xStar ↦ ALG.runFrom (initBitState ALG.space) (tbl xStar)
      out := fun B msgState ↦ ALG.out (ALG.runFrom msgState (bobToStream B ++ ψ2)) }
  let _ := hDY_fin
  exact
    { len := ALG.space
      dist := aliceTablePMF.bind fun tbl ↦ bobRandPMF.map fun ψ2 ↦ mkDet tbl ψ2
      len_le := fun P hP ↦ by
        simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hP
        obtain ⟨_, _, _, _, rfl⟩ := hP; exact le_rfl }

/-- Coordinate projection marginal of `pmfPi`. -/
private lemma pmfPi_map_eval {α : Type*} {d : ℕ} (P : Fin d → PMF α) (j : Fin d) :
    (pmfPi P).map (fun f ↦ f j) = P j := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    simp only [pmfPi_succ_eq, PMF.map_bind, PMF.map_comp]
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · have hc : ∀ a : α, ((fun f : Fin (d + 1) → α ↦ f 0) ∘ Fin.cons a) = Function.const _ a :=
        fun _ ↦ funext fun _ ↦ rfl
      simp_rw [hc, PMF.map_const, PMF.bind_pure]
    · have hc : ∀ a : α,
          (pmfPi (Fin.tail P)).map ((fun f : Fin (d + 1) → α ↦ f j'.succ) ∘ Fin.cons a) =
            P j'.succ := fun a ↦ by
        have hcomp : ((fun f : Fin (d + 1) → α ↦ f j'.succ) ∘ Fin.cons a) = fun f ↦ f j' :=
          funext fun _ ↦ rfl
        rw [hcomp]; exact ih (Fin.tail P) j'
      simp_rw [hc, PMF.bind_const]

/-- Exact acceptance-probability identity for `gurmdReductionProto` (Algorithm 5 + Lemma 3.8,
`files/03-gurmd.tex:239–245`). -/
theorem gurmdReductionProto_advantage_eq {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)}
    (hkn : k ≤ n) (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (hDY_fin : DY.support.Finite)
    (mA m₀ mB : ℕ) (ALG : BoolStreamAlg (GurmdSymbol q k n ℱ)) :
    let proto := gurmdReductionProto hkn DY hDY_fin mA m₀ mB ALG
    proto.acceptProb (gurmdJointHybridPMF hkn DY m₀ m₀) =
      acceptProbWorst ALG (gurmdStreamHybridPMF hkn DY (mA + m₀ + mB) (mA + m₀)) ∧
    proto.acceptProb (gurmdJointHybridPMF hkn DY m₀ 0) =
      acceptProbWorst ALG (gurmdStreamHybridPMF hkn DY (mA + m₀ + mB) mA) := by
  classical
  let xList : List (Fin n → ZMod q) := (Finset.univ : Finset (Fin n → ZMod q)).toList
  have hxList_nd : xList.Nodup := Finset.nodup_toList _
  have hxList_mem : ∀ x, x ∈ xList := fun x ↦ Finset.mem_toList.mpr (Finset.mem_univ x)
  -- Marginal of `aliceTablePMF` at any fixed `x : Fin n → ZMod q` is `aliceSamplePMF hkn DY mA x`!
  let aliceTablePMF : PMF ((Fin n → ZMod q) → List (GurmdSymbol q k n ℱ)) :=
    (pmfPi fun i : Fin xList.length ↦ aliceSamplePMF hkn DY mA xList[i]).map fun tbl x ↦
      match xList.idxOf? x with
      | some idx => if h : idx < xList.length then tbl ⟨idx, h⟩ else []
      | none => []
  have halice_marg : ∀ x : Fin n → ZMod q,
      aliceTablePMF.map (fun tbl ↦ tbl x) = aliceSamplePMF hkn DY mA x := fun x ↦ by
    have hidx_lt : xList.idxOf x < xList.length := List.idxOf_lt_length_of_mem (hxList_mem x)
    have hidx_some : xList.idxOf? x = some (xList.idxOf x) :=
      List.idxOf?_eq_some_iff.mpr ⟨hidx_lt, List.getElem_idxOf hidx_lt, fun j hj hEq ↦ by
        have heq_idx := (List.Nodup.getElem_inj_iff hxList_nd).mp
          (hEq.trans (List.getElem_idxOf hidx_lt).symm)
        omega⟩
    let j : Fin xList.length := ⟨xList.idxOf x, hidx_lt⟩
    have hget : xList[j] = x := List.getElem_idxOf hidx_lt
    simp only [aliceTablePMF, PMF.map_comp, Function.comp_def, hidx_some, hidx_lt, ↓reduceDIte]
    exact (pmfPi_map_eval (fun i : Fin xList.length ↦ aliceSamplePMF hkn DY mA xList[i]) j).trans
      (by rw [hget])
  have hrun_eq : ∀ D : PMF ((Fin n → ZMod q) × BobInput q k n m₀ ℱ),
      (gurmdReductionProto hkn DY hDY_fin mA m₀ mB ALG).acceptProb D =
        (((D.bind fun Φ ↦
          (aliceSamplePMF hkn DY mA Φ.1).bind fun ψA ↦
            (bobSamplePMF hkn DY mB Φ.2).map fun ψB ↦ ψA ++ ψB).map ALG.eval) true).toReal :=
    fun D ↦ by
      rw [RandOneWayProto.acceptProb_eq_toReal]; unfold gurmdReductionProto
      congr 2
      rw [PMF.map_bind]
      refine congrArg (PMF.bind D) (funext fun Φ ↦ ?_)
      simp only [bobSamplePMF, PMF.map_bind, PMF.bind_map, PMF.map_comp]
      rw [← halice_marg Φ.1]
      simp only [aliceTablePMF, xList, PMF.bind_map, Function.comp_def, PMF.map_comp]
      refine congrArg (PMF.bind _) (funext fun rawTbl ↦
        congrArg (fun f ↦ (gurmdStreamNoPMF hkn DY mB).map f) (funext fun ψ2 ↦ ?_))
      simp [DetStreamAlg.eval_append]
  obtain ⟨hY, hN⟩ := gurmd_protocol_concat_eq_hybrid hkn DY mA m₀ mB
  exact ⟨by rw [hrun_eq, hY, acceptProbWorst_eq], by rw [hrun_eq, hN, acceptProbWorst_eq]⟩

/-- Conditioning perturbation bound for `PMF.filter`: whenever `s` intersects `D.support`,
for every randomized Boolean test `g : α → PMF Bool`, conditioning `D` on `s` changes the
acceptance probability `((D.bind g) true).toReal` by at most `(D.toOuterMeasure sᶜ).toReal`. -/
private lemma abs_filter_bind_sub_le {α : Type*} (D : PMF α) (s : Set α)
    (hs : ∃ a ∈ s, a ∈ D.support) (g : α → PMF Bool) :
    |(((D.filter s hs).bind g) true).toReal - ((D.bind g) true).toReal| ≤
      (D.toOuterMeasure sᶜ).toReal := by
  classical
  let a : ℝ := (∑' x : α, if x ∈ s then D x * g x true else 0).toReal
  let b : ℝ := (∑' x : α, if x ∉ s then D x * g x true else 0).toReal
  let ps : ℝ := (D.toOuterMeasure s).toReal
  let β : ℝ := (D.toOuterMeasure sᶜ).toReal
  have hfin_D : ∀ f : α → ℝ≥0∞, (∀ x, f x ≤ D x) → (∑' x, f x) ≠ ⊤ := fun f hle ↦
    ne_top_of_le_ne_top (by rw [D.tsum_coe]; exact ENNReal.one_ne_top) (tsum_le_tsum hle)
  have hfin_ind : ∀ t : Set α, D.toOuterMeasure t ≠ ⊤ := fun t ↦ by
    rw [PMF.toOuterMeasure_apply]
    exact hfin_D _ fun x ↦ by by_cases hx : x ∈ t <;> simp [hx]
  have hle_mul : ∀ x : α, D x * g x true ≤ D x :=
    fun x ↦ mul_le_of_le_one_right zero_le (PMF.coe_le_one (g x) true)
  have hps_add_β : ps + β = 1 := by
    have henn : D.toOuterMeasure s + D.toOuterMeasure sᶜ = 1 := by
      simp only [PMF.toOuterMeasure_apply, ← tsum_add, ← D.tsum_coe]
      refine tsum_congr fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]
    have hr := congrArg ENNReal.toReal henn
    rwa [ENNReal.toReal_add (hfin_ind s) (hfin_ind sᶜ), ENNReal.toReal_one] at hr
  have hps_pos : 0 < ps := by
    obtain ⟨x₀, hx₀s, hx₀D⟩ := hs
    refine ENNReal.toReal_pos (ne_of_gt ?_) (hfin_ind s)
    rw [PMF.toOuterMeasure_apply]
    have hle := le_tsum (s.indicator D) x₀
    rw [Set.indicator_of_mem hx₀s] at hle
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hx₀D) hle
  have ha_le : a ≤ ps := ENNReal.toReal_mono (hfin_ind s)
    (by rw [PMF.toOuterMeasure_apply]; refine tsum_le_tsum fun x ↦ ?_
        by_cases hx : x ∈ s
        · rw [ite_eq_left hx, Set.indicator_of_mem hx]; exact hle_mul x
        · simp [hx])
  have hb_le : b ≤ β := ENNReal.toReal_mono (hfin_ind sᶜ)
    (by rw [PMF.toOuterMeasure_apply]; refine tsum_le_tsum fun x ↦ ?_
        by_cases hx : x ∈ s
        · simp [hx]
        · rw [ite_eq_left hx, Set.indicator_of_mem hx]; exact hle_mul x)
  have horig : ((D.bind g) true).toReal = a + b := by
    have henn : (D.bind g) true = (∑' x, if x ∈ s then D x * g x true else 0) +
        (∑' x, if x ∉ s then D x * g x true else 0) := by
      rw [PMF.bind_apply, ← tsum_add]
      exact tsum_congr fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]
    rw [henn,
      ENNReal.toReal_add
        (hfin_D _ fun x ↦ by
          by_cases hx : x ∈ s
          · rw [ite_eq_left hx]; exact hle_mul x
          · simp [hx])
        (hfin_D _ fun x ↦ by
          by_cases hx : x ∈ s
          · simp [hx]
          · rw [ite_eq_left hx]; exact hle_mul x)]
  have hfilt : (((D.filter s hs).bind g) true).toReal = a / ps := by
    have henn : ((D.filter s hs).bind g) true =
        (∑' x, if x ∈ s then D x * g x true else 0) * (D.toOuterMeasure s)⁻¹ := by
      rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun x ↦ ?_
      rw [PMF.filter_apply, PMF.toOuterMeasure_apply]
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx, ite_eq_left hx, mul_right_comm]
      · rw [Set.indicator_of_notMem hx, ite_eq_right hx, zero_mul, zero_mul]
    rw [henn, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv]
  rw [hfilt, horig]
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hβ0 : 0 ≤ β := ENNReal.toReal_nonneg
  have hsub : a / ps - (a + b) = (β * a - ps * b) / ps := by
    field_simp [hps_pos.ne']; nlinarith
  rw [hsub, abs_div, abs_of_pos hps_pos, div_le_iff₀ hps_pos, abs_le]
  constructor <;> nlinarith

/-- **Theorem 3.4** (`\label{thm:reduction-lb}`, `files/03-gurmd.tex:57–59, 67–263`; see also
`trivial_allTrue_zero_space_counterexample` and `README.md` `## Formalization Notes`): for every
predicate family `ℱ ⊆ {ℤ_q^k → Bool}` weakly supporting one-wise independence, there exists a
finite-support distribution `D_Y ∈ Δ(ℱ × Δ_unif(ℤ_q^k))` such that if `(ℱ, D_Y)` cannot be solved
with non-trivial advantage using `o(√n)` one-way communication, then `Max-CSP(ℱ)` is approximation
resistant to `o(√n)` space in the random-order streaming model. -/
theorem approxResistant_of_not_canSolveGURMD {q k : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)}
    (hW : WeaklySupportsOneWise ℱ) :
    ∃ DY : PMF (↥ℱ × OneWiseUnifPMF q k),
      DY.support.Finite ∧
      (¬ CanSolveGURMDNontrivially ℱ DY (fun n ↦ Real.sqrt (n : ℝ)) →
        IsApproxResistant ℱ (fun n ↦ Real.sqrt (n : ℝ))) := by
  classical
  -- Construct `D_Y` from the witnessing subfamily `ℱ' ⊆ ℱ` and Lemma 1.3 (`rhoMin_eq_minimax`).
  obtain ⟨ℱ', hℱ'sub, hℱ'ne, hsupp', hrho_eq⟩ := hW
  have hW_orig : WeaklySupportsOneWise ℱ := ⟨ℱ', hℱ'sub, hℱ'ne, hsupp', hrho_eq⟩
  obtain ⟨hinner, D₀, hD₀_eq, _⟩ := rhoMin_eq_minimax hℱ'ne
  let Df (f : ↥ℱ') : OneWiseUnifPMF q k :=
    ⟨Classical.choose (hsupp' f.1 f.2), (Classical.choose_spec (hsupp' f.1 f.2)).1⟩
  have hDf_sat : ∀ (f : ↥ℱ') (b : Fin k → ZMod q), b ∈ (Df f).1.support → f.1 b = true :=
    fun f ↦ (Classical.choose_spec (hsupp' f.1 f.2)).2
  let embedPair (f : ↥ℱ') : ↥ℱ × OneWiseUnifPMF q k := (⟨f.1, hℱ'sub f.2⟩, Df f)
  let DY : PMF (↥ℱ × OneWiseUnifPMF q k) := D₀.map embedPair
  have hDY_fin : DY.support.Finite :=
    (Set.finite_range embedPair).subset fun p hp ↦ by
      obtain ⟨f, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp; exact ⟨f, rfl⟩
  have hDY_sat : ∀ p ∈ DY.support, ∀ b ∈ p.2.1.support, p.1.1 b = true := fun p hp b hb ↦ by
    obtain ⟨f, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact hDf_sat f b hb
  have hDY_prod : ∀ D' : PMF (ZMod q), cspProdExpect (DY.map Prod.fst) D' ≤ rhoMin ℱ :=
    fun D' ↦ by
      have heq : cspProdExpect (DY.map Prod.fst) D' = cspProdExpect D₀ D' := by
        let incl : ↥ℱ' → ↥ℱ := fun f ↦ ⟨f.1, hℱ'sub f.2⟩
        have hmap : DY.map Prod.fst = D₀.map incl := by simp [DY, PMF.map_comp]; rfl
        rw [hmap]
        simp only [cspProdExpect_eq_sum]
        have hval : ∀ g : ↥ℱ, ((D₀.map incl) g).toReal =
            ∑ f : ↥ℱ', if incl f = g then (D₀ f).toReal else 0 := fun g ↦ by
          rw [PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum fun _ _ ↦ by split_ifs <;> simp [D₀.apply_ne_top]]
          refine Finset.sum_congr rfl fun f _ ↦ by
            by_cases h : incl f = g
            · simp [h]
            · have h' : g ≠ incl f := Ne.symm h; simp [h, h']
        simp_rw [hval, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [Finset.sum_eq_single (incl f)]
        · simp [incl]
        · intro g _ hg; simp [hg.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [heq, ← hrho_eq, hD₀_eq]
      obtain ⟨Dmax, hmax_eq, hmax⟩ := hinner D₀
      rw [← hmax_eq]; exact hmax D'
  refine ⟨DY, hDY_fin, fun hnot_solve ↦ ?_⟩
  -- Prove in the contrapositive: assume `¬ IsApproxResistant ℱ √·` and derive
  -- `CanSolveGURMDNontrivially ℱ DY √·`!
  by_contra hnot_ar
  apply hnot_solve
  rw [not_isApproxResistant_iff] at hnot_ar
  obtain ⟨ε, hε, p, hp_gt, halg_ex⟩ := hnot_ar
  set ρ : ℝ := rhoMin ℱ
  have hρ_lt1 : ρ < 1 := by linarith [hε.1, hε.2]
  obtain ⟨hρ_lo, hqk_impl⟩ := weaklySupportsOneWise_bounds hW_orig
  obtain ⟨hq2, hk2⟩ := hqk_impl hρ_lt1
  have hqk_ge4 : (4 : ℝ) ≤ (q : ℝ) ^ k := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk2
      _ ≤ (q : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq2) k
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (inv_pos.mpr (by linarith)) hρ_lo
  -- Cap `p' := min p 1 ∈ (1 / 2, 1]` so `ComputesInRandomOrder 𝒜 _ p'` holds and `p' - 1/2 ≤ 1/2`.
  let p' : ℝ := min p 1
  have hp'_gt : 1 / 2 < p' := lt_min hp_gt (by norm_num)
  have hp'_le1 : p' ≤ 1 := min_le_right p 1
  let θ : ℝ := (ε / 100) * (((p' - 1 / 2) * ρ) / (q : ℝ) ^ k)
  have hθ_pos : 0 < θ := by
    have : 0 < p' - 1 / 2 := by linarith
    have := hε.1; dsimp [θ]; positivity
  have hθ_ub : θ ≤ (ε * ρ) / (200 * (q : ℝ) ^ k) := by
    dsimp [θ]
    have hsub : p' - 1 / 2 ≤ 1 / 2 := by linarith
    calc (ε / 100) * (((p' - 1 / 2) * ρ) / (q : ℝ) ^ k)
        ≤ (ε / 100) * (((1 / 2) * ρ) / (q : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsub hρ_pos.le) (by positivity))
            (by linarith [hε.1])
      _ = (ε * ρ) / (200 * (q : ℝ) ^ k) := by ring
  have hθ_lt : θ < 1 / 800 := by
    have : ε * ρ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right hε.1.le hρ_lt1.le) (by linarith [hε.2])
    calc θ ≤ (ε * ρ) / (200 * (q : ℝ) ^ k) := hθ_ub
      _ < 1 / (200 * 4) := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      _ = 1 / 800 := by norm_num
  have hθ_le_p : 2 * θ ≤ p' - 1 / 2 := by
    have h1 : ε * ρ ≤ 1 :=
      (mul_le_of_le_one_right hε.1.le hρ_lt1.le).trans (by linarith [hε.2])
    dsimp [θ]
    have : (ε / 100) * (ρ / (q : ℝ) ^ k) ≤ 1 / 400 := by
      rw [show (ε / 100) * (ρ / (q : ℝ) ^ k) = (ε * ρ) / (100 * (q : ℝ) ^ k) by ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hrw : (ε / 100) * (((p' - 1 / 2) * ρ) / (q : ℝ) ^ k) =
        ((ε / 100) * (ρ / (q : ℝ) ^ k)) * (p' - 1 / 2) := by ring
    rw [hrw]; nlinarith
  let δ : ℝ := θ ^ 20
  refine ⟨hDY_fin, δ, by positivity, fun α hα τ hτ N₀ ↦ ?_⟩
  let nMin : ℕ := max N₀ (max ⌈((k : ℝ) / θ) ^ 5⌉₊ ⌈2 / α⌉₊)
  obtain ⟨n, hn_ge_min, 𝒜, hcomp, hsp_lt⟩ := halg_ex τ hτ nMin
  have hN₀_le : N₀ ≤ n := le_trans (le_max_left _ _) hn_ge_min
  have hn_kθ : ((k : ℝ) / θ) ^ 5 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_ge_min)))
  have hαn_ge2 : 2 ≤ α * (n : ℝ) := by
    have h := (Nat.le_ceil (2 / α)).trans (by exact_mod_cast
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_ge_min)) : _ ≤ (n : ℝ))
    have := (div_le_iff₀ hα.1).mp h
    linarith [mul_comm (n : ℝ) α]
  have hkn : k ≤ n := by
    have hk_r : (k : ℝ) ≤ ((k : ℝ) / θ) ^ 5 := by
      have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have hk1 : (1 : ℝ) ≤ (k : ℝ) / θ := (one_le_div hθ_pos).mpr (by linarith)
      calc (k : ℝ) ≤ (k : ℝ) / θ := (le_div_iff₀ hθ_pos).mpr (by nlinarith)
        _ = ((k : ℝ) / θ) * 1 := (mul_one _).symm
        _ ≤ ((k : ℝ) / θ) * ((k : ℝ) / θ) ^ 4 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hk1) (by positivity)
        _ = ((k : ℝ) / θ) ^ 5 := by ring
    exact_mod_cast hk_r.trans hn_kθ
  set m₀ : ℕ := ⌊α * (n : ℝ)⌋₊
  have hm₀_ge : (α / 2) * (n : ℝ) ≤ (m₀ : ℝ) := by
    have hgt := Nat.sub_one_lt_floor (α * (n : ℝ))
    linarith
  let T : ℕ := ⌈2 / (α * θ ^ 10)⌉₊
  have hT_ge : 2 / (α * θ ^ 10) ≤ (T : ℝ) := Nat.le_ceil _
  have hT_pos : 1 ≤ T := by
    have hpos : (1 : ℝ) < 2 / (α * θ ^ 10) := by
      rw [one_lt_div (by have := hα.1; positivity)]
      have hθ10 : θ ^ 10 ≤ 1 := by
        calc θ ^ 10 ≤ 1 ^ 10 := pow_le_pow_left₀ hθ_pos.le (by linarith) 10
          _ = 1 := one_pow 10
      nlinarith [hα.1, hα.2, pow_pos hθ_pos 10]
    exact_mod_cast hpos.le.trans hT_ge
  have hT_le : (T : ℝ) ≤ 3 / (α * θ ^ 10) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 2 / (α * θ ^ 10) by have := hα.1; positivity)
    have h1 : (1 : ℝ) ≤ 1 / (α * θ ^ 10) := by
      rw [one_le_div (by have := hα.1; positivity)]
      have hθ10 : θ ^ 10 ≤ 1 := by
        calc θ ^ 10 ≤ 1 ^ 10 := pow_le_pow_left₀ hθ_pos.le (by linarith) 10
          _ = 1 := one_pow 10
      nlinarith [hα.1, hα.2, pow_pos hθ_pos 10]
    calc (T : ℝ) ≤ 2 / (α * θ ^ 10) + 1 / (α * θ ^ 10) := by linarith
      _ = 3 / (α * θ ^ 10) := by ring
  let M_tot : ℕ := T * m₀
  have hM_ge : (n : ℝ) / θ ^ 10 ≤ (M_tot : ℝ) := by
    push_cast [M_tot]
    calc (n : ℝ) / θ ^ 10 = (2 / (α * θ ^ 10)) * ((α / 2) * (n : ℝ)) := by
          field_simp [hα.1.ne', (pow_pos hθ_pos 10).ne']
      _ ≤ (T : ℝ) * (m₀ : ℝ) :=
          mul_le_mul hT_ge hm₀_ge (mul_nonneg (half_pos hα.1).le (Nat.cast_nonneg n))
            (Nat.cast_nonneg T)
  -- Step 1: Condition `𝒩^CSP` on `goodSet := {Ψ' | cspVal Ψ' ≤ ρ + ε}` and apply Fact 1.3!
  let Ycsp := yesCSPPMF hkn DY M_tot
  let Ncsp := noCSPPMF hkn DY M_tot
  let goodSet : Set (CSPInstance q k n ℱ) := {Ψ' | cspVal Ψ' ≤ ρ + ε}
  have hcompl_eq : goodSetᶜ = {Ψ' | ρ + ε < cspVal Ψ'} := by ext Ψ'; simp [goodSet]
  have hbad_le : (Ncsp.toOuterMeasure goodSetᶜ).toReal ≤ θ ^ 2 := by
    rw [hcompl_eq]
    exact noCSP_val_gt_prob_le hq2 hk2 hkn DY hρ_lo hρ_lt1 hε hDY_prod hθ_pos hθ_ub hn_kθ hM_ge
  have hgood_ex : ∃ Ψ' ∈ goodSet, Ψ' ∈ Ncsp.support := by
    by_contra hno; push Not at hno
    have h1 : Ncsp.toOuterMeasure goodSetᶜ = 1 := by
      rw [PMF.toOuterMeasure_apply, ← Ncsp.tsum_coe]
      refine tsum_congr fun Ψ' ↦ by
        by_cases h : Ψ' ∈ goodSet
        · have hz : Ncsp Ψ' = 0 := by
            have := hno Ψ' h; rwa [PMF.mem_support_iff, not_not] at this
          simp [h, hz]
        · simp [h]
    have : (1 : ℝ) ≤ θ ^ 2 := by simpa [h1] using hbad_le
    nlinarith
  let Ngood := Ncsp.filter goodSet hgood_ex
  have hcomp' : ComputesInRandomOrder 𝒜 (aprxPartial ℱ ε) p' :=
    fun σ b hb ↦ (min_le_left p 1).trans (hcomp σ b hb)
  obtain ⟨A', hA'_sp, hA'_dist⟩ := exists_det_distinguisher_of_computesInRandomOrder
    (by linarith : 0 < p') hcomp' Ycsp Ngood
    (fun Ψ' hΨ' ↦ aprxPartial_eq_true (cspVal_eq_one_of_mem_yesCSP hkn hDY_sat hΨ'))
    (fun Ψ' hΨ' ↦ aprxPartial_eq_false (by linarith [hε.2])
      ((PMF.mem_support_filter_iff _).mp hΨ').1)
  -- Remove conditioning on `Ngood`: random-order advantage on `(Ycsp, Ncsp)` is `≥ θ`!
  have hNgood_close : |acceptProbRandOrder A' Ngood - acceptProbRandOrder A' Ncsp| ≤ θ ^ 2 := by
    simp only [acceptProbRandOrder_eq, PMF.map_bind, Ngood]
    exact (abs_filter_bind_sub_le Ncsp goodSet hgood_ex
      (fun x ↦ (randomOrderPMF x).map A'.eval)).trans hbad_le
  have hA'_rand : DistinguishesRandOrder A' Ycsp Ncsp θ := by
    rw [distinguishesRandOrder_iff] at hA'_dist ⊢
    have htri := abs_sub_abs_le_abs_sub (acceptProbRandOrder A' Ycsp - acceptProbRandOrder A' Ngood)
      (acceptProbRandOrder A' Ncsp - acceptProbRandOrder A' Ngood)
    have hrw : (acceptProbRandOrder A' Ycsp - acceptProbRandOrder A' Ngood) -
        (acceptProbRandOrder A' Ncsp - acceptProbRandOrder A' Ngood) =
        acceptProbRandOrder A' Ycsp - acceptProbRandOrder A' Ncsp := by ring
    rw [hrw, abs_sub_comm (acceptProbRandOrder A' Ncsp)] at htri
    have : 2 * (p' - 1 / 2) - θ ^ 2 ≥ θ := by nlinarith
    linarith
  -- Apply Corollary 1.2 / Lemma 1.1 (`randomOrder_bind_eq`) to move to worst-case order!
  have hA'_worst_le : θ ≤ |acceptProbWorst A' Ycsp - acceptProbWorst A' Ncsp| := by
    have hr := hA'_rand
    rwa [distinguishesRandOrder_iff, acceptProbRandOrder_eq, acceptProbRandOrder_eq,
      randomOrder_bind_eq (isPermInvariant_yesCSPPMF hkn DY M_tot),
      randomOrder_bind_eq (isPermInvariant_noCSPPMF hkn DY M_tot),
      ← acceptProbWorst_eq, ← acceptProbWorst_eq] at hr
  -- Wrap `A'` into `ALG : BoolStreamAlg (GurmdSymbol q k n ℱ)` applying `A'` only when `z(i) = 0`!
  let ALG : BoolStreamAlg (GurmdSymbol q k n ℱ) :=
    { space := A'.space
      mdfy := fun sym st ↦ match cleanSymbol sym with
        | none => st
        | some c => A'.mdfy c st
      out := A'.out }
  have hALG_eval : ALG.eval = A'.eval ∘ cleanStream := funext fun Ψ ↦ by
    have hrun : ∀ (st : Fin A'.space → Bool) (l : List (GurmdSymbol q k n ℱ)),
        ALG.runFrom st l = A'.runFrom st (l.filterMap cleanSymbol) := fun st l ↦ by
      induction l generalizing st with
      | nil => simp
      | cons a tl ih =>
        simp only [DetStreamAlg.runFrom_cons, List.filterMap_cons]
        cases hc : cleanSymbol a
        · simpa [ALG, hc] using ih st
        · rename_i c; simpa [ALG, hc] using ih (A'.mdfy c st)
    rw [DetStreamAlg.eval_eq_out, Function.comp_apply, DetStreamAlg.eval_eq_out]
    exact congrArg A'.out (hrun (initBitState A'.space) Ψ)
  have hALG_dist : θ ≤ |acceptProbWorst ALG (gurmdStreamHybridPMF hkn DY M_tot M_tot) -
      acceptProbWorst ALG (gurmdStreamHybridPMF hkn DY M_tot 0)| := by
    have hacc : ∀ D : PMF (List (GurmdSymbol q k n ℱ)),
        acceptProbWorst ALG D = acceptProbWorst A' (D.map cleanStream) := fun D ↦ by
      simp [acceptProbWorst_eq, PMF.map_comp, hALG_eval]
    simpa [hacc, Ycsp, Ncsp, yesCSPPMF_eq_map, noCSPPMF_eq_map]
      using hA'_worst_le
  -- Step 2: Hybrid telescoping over `t = 0, ..., T` (`files/03-gurmd.tex:196–200`)!
  let hAcc (t : ℕ) : ℝ := acceptProbWorst ALG (gurmdStreamHybridPMF hkn DY M_tot (t * m₀))
  have hex_t : ∃ t ∈ Finset.range T, θ / (T : ℝ) ≤ |hAcc (t + 1) - hAcc t| := by
    by_contra! hlt_all
    have htel : hAcc T - hAcc 0 = ∑ t ∈ Finset.range T, (hAcc (t + 1) - hAcc t) :=
      (Finset.sum_range_sub hAcc T).symm
    have hlt_sum : |hAcc T - hAcc 0| < θ := by
      rw [htel]
      calc |∑ t ∈ Finset.range T, (hAcc (t + 1) - hAcc t)|
          ≤ ∑ t ∈ Finset.range T, |hAcc (t + 1) - hAcc t| := Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _t ∈ Finset.range T, θ / (T : ℝ) :=
            Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hlt_all
        _ = θ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    have : θ ≤ |hAcc T - hAcc 0| := by simpa [hAcc, M_tot] using hALG_dist
    linarith
  obtain ⟨t, ht_mem, ht_adv⟩ := hex_t
  have ht_lt : t < T := Finset.mem_range.mp ht_mem
  let mA : ℕ := t * m₀
  let mB : ℕ := (T - (t + 1)) * m₀
  have hlen_tot : mA + m₀ + mB = M_tot := by
    dsimp [mA, mB, M_tot]
    have : t + 1 + (T - (t + 1)) = T := Nat.add_sub_of_le (Nat.succ_le_of_lt ht_lt)
    calc t * m₀ + m₀ + (T - (t + 1)) * m₀ = (t + 1 + (T - (t + 1))) * m₀ := by ring
      _ = T * m₀ := by rw [this]
  let proto := gurmdReductionProto hkn DY hDY_fin mA m₀ mB ALG
  obtain ⟨hpY, hpN⟩ := gurmdReductionProto_advantage_eq hkn DY hDY_fin mA m₀ mB ALG
  have hδα_le : δ * α ≤ θ / (T : ℝ) := by
    have h1 : θ * (α * θ ^ 10) / 3 ≤ θ / (T : ℝ) := by
      calc θ * (α * θ ^ 10) / 3 = θ / (3 / (α * θ ^ 10)) := by
            field_simp [hα.1.ne', (pow_pos hθ_pos 10).ne']
        _ ≤ θ / (T : ℝ) :=
            div_le_div_of_nonneg_left hθ_pos.le (Nat.cast_pos.mpr hT_pos) hT_le
    have hθ9 : θ ^ 9 ≤ 1 / 3 := by
      calc θ ^ 9 ≤ θ * 1 := by
            conv_lhs => rw [show θ ^ 9 = θ * θ ^ 8 by ring]
            refine mul_le_mul_of_nonneg_left ?_ hθ_pos.le
            calc θ ^ 8 ≤ 1 ^ 8 := pow_le_pow_left₀ hθ_pos.le (by linarith) 8
              _ = 1 := one_pow 8
        _ ≤ 1 / 3 := by linarith
    calc δ * α = (θ ^ 9) * (θ * (α * θ ^ 10)) := by dsimp [δ]; ring
      _ ≤ (1 / 3) * (θ * (α * θ ^ 10)) :=
          mul_le_mul_of_nonneg_right hθ9 (by have := hα.1; positivity)
      _ = θ * (α * θ ^ 10) / 3 := by ring
      _ ≤ θ / (T : ℝ) := h1
  refine ⟨n, hkn, hN₀_le, proto, ?_, ?_⟩
  · have hlen_eq : proto.len = A'.space := by rfl
    rw [hlen_eq]
    exact (show (A'.space : ℝ) ≤ 𝒜.space by exact_mod_cast hA'_sp).trans hsp_lt.le
  · rw [RandOneWayProto.solves_iff, gurmdCommYesPMF_eq_hybrid, gurmdCommNoPMF_eq_hybrid]
    change δ * α ≤ |proto.acceptProb (gurmdJointHybridPMF hkn DY m₀ m₀) -
      proto.acceptProb (gurmdJointHybridPMF hkn DY m₀ 0)|
    rw [hpY, hpN, hlen_tot, show mA + m₀ = (t + 1) * m₀ by dsimp [mA]; ring]
    exact hδα_le.trans ht_adv

end HybridProtocolReduction


/-! ### Section 4.3: Headline Theorem 1.4 and Intended-Domain Non-Vacuity Witnesses -/

section MainLowerBound

/-- **Theorem 1.4 (Random-order streaming approximation resistance of `Max-CSP(ℱ)`)**
(`\label{thm:main-lb}`, `main.tex:148–150`; combining Theorem 3.3 and Theorem 3.4,
`files/03-gurmd.tex:50–60`): for every `q ≥ 1`, `k : ℕ`, and predicate family
`ℱ ⊆ {ℤ_q^k → Bool}` weakly supporting one-wise independence, `Max-CSP(ℱ)` is approximation
resistant to `o(√n)` space in the random-order streaming model (Definition 1.4). -/
theorem main_random_order_csp_lower_bound {q k : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)}
    (hW : WeaklySupportsOneWise ℱ) :
    IsApproxResistant ℱ (fun n ↦ Real.sqrt (n : ℝ)) := by
  obtain ⟨DY, _, hred⟩ := approxResistant_of_not_canSolveGURMD hW
  exact hred (not_canSolveGURMD_sqrt ℱ DY)

/-- Multiplicative `γ`-approximation predicate for `Max-CSP_n(ℱ)` value estimation:
`γ * cspVal Ψ ≤ est ∧ est ≤ cspVal Ψ` (`main.tex:148–150`). -/
def IsCSPValueApprox {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (γ : ℝ)
    (Ψ : CSPInstance q k n ℱ) (est : ℝ) : Prop :=
  γ * cspVal Ψ ≤ est ∧ est ≤ cspVal Ψ

/-- **Theorem 1.4 (Multiplicative `(ρ_min(ℱ) + ε)`-approximation streaming space lower bound)**
(`\label{thm:main-lb}`, `main.tex:148–150`; see `trivial_allTrue_zero_space_counterexample` and
`README.md` `## Formalization Notes` for necessity of `rhoMin ℱ < 1`): for every predicate family
`ℱ ⊆ {ℤ_q^k → Bool}` weakly supporting one-wise independence with `rhoMin ℱ < 1`, every `ε > 0`,
and every success probability `p > 1 / 2`, there exist `τ > 0` and `n₀ : ℕ` such that for all
`n ≥ n₀`, every randomized single-pass streaming algorithm outputting a `(rhoMin ℱ + ε)`-
approximation to `cspVal Ψ` in random order with probability at least `p` uses at least `τ * √n`
bits of space. -/
theorem main_random_order_csp_value_lower_bound {q k : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)}
    (hW : WeaklySupportsOneWise ℱ) (hρ : rhoMin ℱ < 1) {ε : ℝ} (hε : 0 < ε)
    {p : ℝ} (hp : 1 / 2 < p) :
    ∃ τ > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ 𝒜 : RandStreamAlg (CSPConstraint q k n ℱ) ℝ,
        (∀ Ψ : CSPInstance q k n ℱ,
          p ≤ ((𝒜.dist.bind fun A ↦ (randomOrderPMF Ψ).map A.eval).toOuterMeasure
            {est | IsCSPValueApprox (rhoMin ℱ + ε) Ψ est}).toReal) →
        τ * Real.sqrt (n : ℝ) ≤ (𝒜.space : ℝ) := by
  classical
  -- Use threshold gap `ε₁ := min (ε / 2) ((1 - rhoMin ℱ) / 2) ∈ (0, 1 - rhoMin ℱ)`!
  let ε₁ : ℝ := min (ε / 2) ((1 - rhoMin ℱ) / 2)
  have hε₁_Ioo : ε₁ ∈ Set.Ioo (0 : ℝ) (1 - rhoMin ℱ) :=
    ⟨lt_min (half_pos hε) (by linarith),
     lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
  have hε₁_lt_ε : ε₁ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  by_contra hnot_ex
  push Not at hnot_ex
  have hnot_ar : ¬ IsApproxResistant ℱ (fun n ↦ Real.sqrt (n : ℝ)) := by
    rw [not_isApproxResistant_iff]
    refine ⟨ε₁, hε₁_Ioo, p, hp, fun τ hτ n₀ ↦ ?_⟩
    obtain ⟨n, hn, 𝒜, happrox, hsp_lt⟩ := hnot_ex τ hτ n₀
    -- Threshold `A.eval σ` at `rhoMin ℱ + ε₁` without adding a single bit of working space!
    let thresh (A : DetStreamAlg (CSPConstraint q k n ℱ) ℝ) :
        BoolStreamAlg (CSPConstraint q k n ℱ) :=
      { space := A.space
        mdfy := A.mdfy
        out := fun st ↦ decide (rhoMin ℱ + ε₁ < A.out st) }
    let ℬ : RandStreamAlg (CSPConstraint q k n ℱ) Bool :=
      { space := 𝒜.space
        dist := 𝒜.dist.map thresh
        space_le := fun B hB ↦ by
          obtain ⟨A, hA, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hB
          exact 𝒜.space_le A hA }
    refine ⟨n, hn, ℬ, fun Ψ b hb ↦ ?_, hsp_lt⟩
    have hthresh_run : ∀ (A : DetStreamAlg (CSPConstraint q k n ℱ) ℝ)
        (st : Fin A.space → Bool) (σ : List (CSPConstraint q k n ℱ)),
        (thresh A).runFrom st σ = A.runFrom st σ := fun A st σ ↦ by
      induction σ generalizing st with
      | nil => simp
      | cons a tl ih => simp only [DetStreamAlg.runFrom_cons]; exact ih (A.mdfy a st)
    have hgood_imp : ∀ (A : DetStreamAlg (CSPConstraint q k n ℱ) ℝ) (σ : List _),
        IsCSPValueApprox (rhoMin ℱ + ε) Ψ (A.eval σ) → (thresh A).eval σ = b :=
      fun A σ ⟨hlo, hhi⟩ ↦ by
        rcases aprxPartial_eq_some_cases hb with ⟨rfl, h1⟩ | ⟨rfl, h0⟩
        · rw [DetStreamAlg.eval_eq_out, hthresh_run A (initBitState A.space) σ]
          rw [DetStreamAlg.eval_eq_out] at hlo
          simp only [thresh, decide_eq_true_eq]; rw [h1, mul_one] at hlo; linarith
        · rw [DetStreamAlg.eval_eq_out, hthresh_run A (initBitState A.space) σ]
          rw [DetStreamAlg.eval_eq_out] at hhi
          simp only [thresh, decide_eq_false_iff_not, not_lt]; linarith
    refine (happrox Ψ).trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
    have hstep_le :
        ((𝒜.dist.bind fun A ↦ (randomOrderPMF Ψ).map A.eval).toOuterMeasure
          {est | IsCSPValueApprox (rhoMin ℱ + ε) Ψ est}) ≤
        ((ℬ.dist.bind fun B ↦ (randomOrderPMF Ψ).map B.eval) b) := by
      dsimp only [ℬ]
      rw [PMF.toOuterMeasure_bind_apply, PMF.bind_map, PMF.bind_apply]
      refine tsum_le_tsum fun A ↦ mul_le_mul_right ?_ (𝒜.dist A)
      rw [Function.comp_apply, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply,
        PMF.map_apply]
      refine tsum_le_tsum fun σ ↦ ?_
      by_cases hok : IsCSPValueApprox (rhoMin ℱ + ε) Ψ (A.eval σ)
      · have hmem : σ ∈ A.eval ⁻¹' {est | IsCSPValueApprox (rhoMin ℱ + ε) Ψ est} := hok
        rw [Set.indicator_of_mem hmem, ite_eq_left (hgood_imp A σ hok).symm]
      · have hnmem : σ ∉ A.eval ⁻¹' {est | IsCSPValueApprox (rhoMin ℱ + ε) Ψ est} := hok
        rw [Set.indicator_of_notMem hnmem]; exact zero_le
    exact hstep_le
  exact hnot_ar (main_random_order_csp_lower_bound hW)

/-- Canonical binary `Max-CUT` inequality predicate `cut(a₀, a₁) = (a₀ != a₁)` on `ℤ_2^2`. -/
def maxCutPred : CSPPred 2 2 := fun a ↦ a 0 != a 1

/-- Ternary `Max-3Coloring` inequality predicate `neq₃(a₀, a₁) = (a₀ != a₁)` on `ℤ_3^2`. -/
def max3ColoringPred : CSPPred 3 2 := fun a ↦ a 0 != a 1

/-- **Joint non-vacuity witness #1 (`Max-CUT` on `ℤ_2^2`)**: `{maxCutPred}` genuinely supports
one-wise independence with exact minimax threshold `rhoMin {maxCutPred} = 1 / 2 < 1`, and is
therefore approximation resistant to `o(√n)` space in the random-order streaming model by
Theorem 1.4 (with nonempty gap range `ε ∈ (0, 1 / 2)`). -/
theorem maxCut_approxResistant_nonvacuity :
    let ℱ : Set (CSPPred 2 2) := {maxCutPred}
    WeaklySupportsOneWise ℱ ∧ rhoMin ℱ = 1 / 2 ∧
      IsApproxResistant ℱ (fun n ↦ Real.sqrt (n : ℝ)) := by
  classical
  intro ℱ
  let S : Finset (Fin 2 → ZMod 2) := Finset.univ.filter fun a ↦ maxCutPred a = true
  have hS_card : S.card = 2 := by decide
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let D : PMF (Fin 2 → ZMod 2) := Cslib.Probability.PMF.uniformOfFinset S hS_ne
  have hD_unif : IsOneWiseUniform D := fun j c ↦ by
    rw [PMF.map_apply, tsum_fintype]
    simp_rw [D, Cslib.Probability.PMF.uniformOfFinset_apply, hS_card, ← ite_and]
    rw [← Finset.sum_filter, Finset.sum_const]
    have h1 : (Finset.univ.filter fun b : Fin 2 → ZMod 2 ↦ c = b j ∧ b ∈ S).card = 1 := by
      revert j c; decide
    simp [h1]
  have hW : WeaklySupportsOneWise ℱ :=
    ⟨ℱ, Set.Subset.rfl, Set.singleton_nonempty _,
     fun f hf ↦ by
       rw [Set.mem_singleton_iff.mp hf]
       exact ⟨D, hD_unif, fun a ha ↦
         (Finset.mem_filter.mp ((Cslib.Probability.PMF.mem_support_uniformOfFinset_iff hS_ne a).mp
           ha)).2⟩,
     rfl⟩
  have hrho : rhoMin ℱ = 1 / 2 := by
    obtain ⟨hinner, D₀, hD₀_eq, _⟩ := rhoMin_eq_minimax (Set.singleton_nonempty maxCutPred)
    obtain ⟨Dmax, hmax_eq, hmax⟩ := hinner D₀
    rw [hD₀_eq, ← hmax_eq]
    have hD₀_one : (D₀ ⟨maxCutPred, Set.mem_singleton _⟩).toReal = 1 := by
      have h := congrArg ENNReal.toReal D₀.tsum_coe
      rw [tsum_fintype, Finset.sum_eq_single ⟨maxCutPred, Set.mem_singleton _⟩
        (fun f _ hf ↦ absurd (Subtype.ext (Set.mem_singleton_iff.mp f.2)) hf)
        (fun h ↦ absurd (Finset.mem_univ _) h), ENNReal.toReal_one] at h
      exact h
    have heval : ∀ D' : PMF (ZMod 2),
        cspProdExpect D₀ D' = 2 * (D' 0).toReal * (D' 1).toReal := fun D' ↦ by
      simp only [cspProdExpect_eq_sum]
      rw [Finset.sum_eq_single ⟨maxCutPred, Set.mem_singleton _⟩
        (fun f _ hf ↦ absurd (Subtype.ext (Set.mem_singleton_iff.mp f.2)) hf)
        (fun h ↦ absurd (Finset.mem_univ _) h), hD₀_one, one_mul]
      have hsum4 : (∑ a : Fin 2 → ZMod 2,
          (∏ j : Fin 2, (D' (a j)).toReal) * if maxCutPred a = true then (1 : ℝ) else 0) =
          (D' 0).toReal * (D' 1).toReal + (D' 1).toReal * (D' 0).toReal := by
        simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
        have hS_eq : S = {![0, 1], ![1, 0]} := by decide
        change (∑ a ∈ S, ∏ j : Fin 2, (D' (a j)).toReal) = _
        have hne : (![0, 1] : Fin 2 → ZMod 2) ≠ ![1, 0] := by decide
        rw [hS_eq, Finset.sum_pair hne, Fin.prod_univ_two, Fin.prod_univ_two]
        rfl
      rw [hsum4]; ring
    apply le_antisymm
    · rw [heval Dmax]
      have hsum1 : (Dmax 0).toReal + (Dmax 1).toReal = 1 := by
        have h := congrArg ENNReal.toReal Dmax.tsum_coe
        rw [tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ Dmax.apply_ne_top _, ENNReal.toReal_one] at h
        change ∑ c : Fin 2, (Dmax c).toReal = 1 at h
        rwa [Fin.sum_univ_two] at h
      nlinarith [sq_nonneg ((Dmax 0).toReal - (Dmax 1).toReal)]
    · have hge := hmax (Cslib.Probability.PMF.uniformOfFintype (ZMod 2))
      rw [heval (Cslib.Probability.PMF.uniformOfFintype (ZMod 2))] at hge
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat,
        ENNReal.toReal_inv,
        ENNReal.toReal_ofNat] at hge
      linarith
  exact ⟨hW, hrho, main_random_order_csp_lower_bound hW⟩

/-- **Joint non-vacuity witness #2 (`Max-3Coloring` on `ℤ_3^2`, non-Boolean alphabet `q = 3`)**:
`{max3ColoringPred}` supports one-wise independence with exact minimax threshold
`rhoMin {max3ColoringPred} = 2 / 3 < 1`, and is approximation resistant to `o(√n)` space in the
random-order streaming model by Theorem 1.4. -/
theorem max3Coloring_approxResistant_nonvacuity :
    let ℱ : Set (CSPPred 3 2) := {max3ColoringPred}
    WeaklySupportsOneWise ℱ ∧ rhoMin ℱ = 2 / 3 ∧
      IsApproxResistant ℱ (fun n ↦ Real.sqrt (n : ℝ)) := by
  classical
  intro ℱ
  let S : Finset (Fin 2 → ZMod 3) := Finset.univ.filter fun a ↦ max3ColoringPred a = true
  have hS_card : S.card = 6 := by decide
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let D : PMF (Fin 2 → ZMod 3) := Cslib.Probability.PMF.uniformOfFinset S hS_ne
  have hD_unif : IsOneWiseUniform D := fun j c ↦ by
    rw [PMF.map_apply, tsum_fintype]
    simp_rw [D, Cslib.Probability.PMF.uniformOfFinset_apply, hS_card, ← ite_and]
    rw [← Finset.sum_filter, Finset.sum_const]
    have h2 : (Finset.univ.filter fun b : Fin 2 → ZMod 3 ↦ c = b j ∧ b ∈ S).card = 2 := by
      revert j c; decide
    rw [h2, nsmul_eq_mul]
    simp only [Nat.cast_ofNat]
    rw [show (6 : ℝ≥0∞) = 2 * 3 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have hW : WeaklySupportsOneWise ℱ :=
    ⟨ℱ, Set.Subset.rfl, Set.singleton_nonempty _,
     fun f hf ↦ by
       rw [Set.mem_singleton_iff.mp hf]
       exact ⟨D, hD_unif, fun a ha ↦
         (Finset.mem_filter.mp ((Cslib.Probability.PMF.mem_support_uniformOfFinset_iff hS_ne a).mp
           ha)).2⟩,
     rfl⟩
  have hrho : rhoMin ℱ = 2 / 3 := by
    obtain ⟨hinner, D₀, hD₀_eq, _⟩ := rhoMin_eq_minimax (Set.singleton_nonempty max3ColoringPred)
    obtain ⟨Dmax, hmax_eq, hmax⟩ := hinner D₀
    rw [hD₀_eq, ← hmax_eq]
    have hD₀_one : (D₀ ⟨max3ColoringPred, Set.mem_singleton _⟩).toReal = 1 := by
      have h := congrArg ENNReal.toReal D₀.tsum_coe
      rw [tsum_fintype, Finset.sum_eq_single ⟨max3ColoringPred, Set.mem_singleton _⟩
        (fun f _ hf ↦ absurd (Subtype.ext (Set.mem_singleton_iff.mp f.2)) hf)
        (fun h ↦ absurd (Finset.mem_univ _) h), ENNReal.toReal_one] at h
      exact h
    have heval : ∀ D' : PMF (ZMod 3),
        cspProdExpect D₀ D' = 1 - ∑ c : ZMod 3, (D' c).toReal ^ 2 := fun D' ↦ by
      have h1 : ∑ c : ZMod 3, (D' c).toReal = 1 := by
        have h := congrArg ENNReal.toReal D'.tsum_coe
        rwa [tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ D'.apply_ne_top _, ENNReal.toReal_one] at h
      simp only [cspProdExpect_eq_sum]
      rw [Finset.sum_eq_single ⟨max3ColoringPred, Set.mem_singleton _⟩
        (fun f _ hf ↦ absurd (Subtype.ext (Set.mem_singleton_iff.mp f.2)) hf)
        (fun h ↦ absurd (Finset.mem_univ _) h), hD₀_one, one_mul]
      have htot : (∑ a : Fin 2 → ZMod 3, ∏ j : Fin 2, (D' (a j)).toReal) = 1 := by
        rw [← Fintype.prod_sum (fun (_ : Fin 2) (c : ZMod 3) ↦ (D' c).toReal)]; simp [h1]
      have hadd := Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset (Fin 2 → ZMod 3)))
        (p := fun a ↦ max3ColoringPred a = true) (f := fun a ↦ ∏ j, (D' (a j)).toReal)
      have hdiag : ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod 3 ↦ ¬ max3ColoringPred a = true),
          (∏ j : Fin 2, (D' (a j)).toReal) = ∑ c : ZMod 3, (D' c).toReal ^ 2 := by
        refine Finset.sum_bij (fun a _ ↦ a 0) (fun _ _ ↦ Finset.mem_univ _)
          (fun a₁ h1 a₂ h2 h0 ↦ funext fun j ↦ by
            have e1 : a₁ 0 = a₁ 1 := by simpa [max3ColoringPred] using (Finset.mem_filter.mp h1).2
            have e2 : a₂ 0 = a₂ 1 := by simpa [max3ColoringPred] using (Finset.mem_filter.mp h2).2
            fin_cases j <;> simp [h0, ← e1, ← e2])
          (fun c _ ↦ ⟨fun _ ↦ c, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simp [max3ColoringPred]⟩, rfl⟩)
          (fun a ha ↦ by
            have e : a 0 = a 1 := by simpa [max3ColoringPred] using (Finset.mem_filter.mp ha).2
            rw [Fin.prod_univ_two, ← e, sq])
      rw [hdiag, htot] at hadd
      simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      linarith
    apply le_antisymm
    · rw [heval Dmax]
      let u0 := (Dmax 0).toReal; let u1 := (Dmax 1).toReal; let u2 := (Dmax 2).toReal
      have hsum3 : ∑ c : ZMod 3, (Dmax c).toReal = u0 + u1 + u2 := by
        change ∑ c : Fin 3, (Dmax c).toReal = _; rw [Fin.sum_univ_three]; rfl
      have hsq3 : ∑ c : ZMod 3, (Dmax c).toReal ^ 2 = u0 ^ 2 + u1 ^ 2 + u2 ^ 2 := by
        change ∑ c : Fin 3, (Dmax c).toReal ^ 2 = _; rw [Fin.sum_univ_three]; rfl
      have h1 : u0 + u1 + u2 = 1 := by
        rw [← hsum3]; have h := congrArg ENNReal.toReal Dmax.tsum_coe
        rwa [tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ Dmax.apply_ne_top _,
          ENNReal.toReal_one] at h
      rw [hsq3]
      nlinarith [sq_nonneg (u0 - u1), sq_nonneg (u1 - u2), sq_nonneg (u2 - u0)]
    · have hge := hmax (Cslib.Probability.PMF.uniformOfFintype (ZMod 3))
      rw [heval (Cslib.Probability.PMF.uniformOfFintype (ZMod 3))] at hge
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat,
        ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hge
      norm_num at hge; exact hge
  exact ⟨hW, hrho, main_random_order_csp_lower_bound hW⟩

end MainLowerBound

end Papers.arxiv_2207_07158
