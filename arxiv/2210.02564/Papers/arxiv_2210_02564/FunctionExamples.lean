module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamaludin Dingle, "Optima and Simplicity in
   Nature", arXiv:2210.02564, https://arxiv.org/abs/2210.02564. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02564.ListEncodings
public import Papers.arxiv_2210_02564.RankOrdering
public import Papers.arxiv_2210_02564.TriplePrefixMachine
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Probability.UniformOn
public import TauCeti.MeasureTheory.MeasurableSpace.List

import Papers.arxiv_2210_02564.RankComplexityBounds
import PaperLib.Computability.KolmogorovComplexity.Kraft
import PaperLib.Computability.KolmogorovComplexity.UpperBound
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Objective Function Complexity Examples

Formalizes Section 3 objective-complexity examples of Kamaludin Dingle's *"Optima and Simplicity in
Nature"* (`arXiv:2210.02564`, lines 179-196 of `PhysicsOptimaSimplicity.tex`): random binary
shifts $f_s(x) = x + s$, the assignment problem $f_C(\sigma) = \sum_i C_{i,\sigma(i)}$, and the
simple Hamming-weight optimum $f(x) = \sum x_i$.

## Main declarations

- Binary shift: `evalWordMSB`, `natToMSB`, `binaryShiftFun`, `computable_binaryShiftFun`,
  `prefixComplexityGivenNat_le_funComplexity_binaryShiftFun`, `funComplexity_binaryShiftFun_le`,
  `uniformOn_stringsOfLength_binaryShiftFun_ge`, `exists_incompressible_binaryShiftFun`.
- Assignment problem: `assignmentObj`, `padZeroMatrix`, `assignmentObj_padZeroMatrix_le`,
  `assignmentObj_padZeroMatrix_sub`, `assignmentEndo`, `assignmentPermFun`, `boolMatrix`,
  `matrixToBits`, `prefixComplexityGivenNat_matrixToBits_le_funComplexity_assignmentPermFun`,
  `prefixComplexityGivenNat_matrixToBits_le_funComplexity_assignmentEndo`,
  `funComplexity_assignmentEndo_boolMatrix_le`, `funComplexity_assignmentPermFun_boolMatrix_le`,
  `uniformOn_assignmentPermFun_ge`, `uniformOn_assignmentEndo_ge`,
  `exists_incompressible_assignmentPermFun`, `exists_incompressible_assignmentEndo`.
- Hamming weight: `hammingWeight`, `computable_hammingWeight`, `funComplexity_hammingWeight_le`,
  `optimalElem_hammingWeight_wordsOfLength`, `worstElem_hammingWeight_wordsOfLength`,
  `prefixComplexityGivenNat_optimalElem_hammingWeight_le_of_eq4`,
  `prefixComplexityGivenNat_replicate_true_le`,
  `prefixComplexityGivenNat_optimalElem_hammingWeight_le_direct`,
  `prefixComplexityGivenNat_worstElem_hammingWeight_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02564

open Computability Encodable Denumerable MeasureTheory
open ProbabilityTheory hiding cond

section PrivateHelpers

private lemma primrec_list_sum : Primrec (List.sum : List ℕ → ℕ) :=
  (Primrec.list_foldl Primrec.id (Primrec.const 0) (Primrec.nat_add.comp
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun _ ↦ List.sum_eq_foldl.symm

private lemma partrec_codeEval {α : Type*} [Primcodable α] {fc fx : α → ℕ}
    (hfc : Primrec fc) (hfx : Primrec fx) :
    Partrec (fun a ↦ (Denumerable.ofNat Nat.Partrec.Code (fc a)).eval (fx a)) :=
  Nat.Partrec.Code.eval_part.comp
    ((Computable.ofNat Nat.Partrec.Code).comp hfc.to_comp) hfx.to_comp

private lemma partrec_codeEval_bind_sub {α : Type*} [Primcodable α] {fc fx₁ fx₂ : α → ℕ}
    (hfc : Primrec fc) (hfx₁ : Primrec fx₁) (hfx₂ : Primrec fx₂) :
    Partrec (fun a ↦
      ((Denumerable.ofNat Nat.Partrec.Code (fc a)).eval (fx₁ a)).bind fun v₁ ↦
        ((Denumerable.ofNat Nat.Partrec.Code (fc a)).eval (fx₂ a)).map fun v₂ ↦
          decide (v₁ - v₂ = 1)) :=
  Partrec.bind (partrec_codeEval hfc hfx₁)
    (Partrec.map (partrec_codeEval (hfc.comp Primrec.fst) (hfx₂.comp Primrec.fst))
      (Primrec.eq.comp (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.const (1 : ℕ))).decide.to_comp.to₂).to₂

private lemma partrec_nat_rec_map {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {n : α → ℕ} (hn : Computable n) {g : α → σ} (hg : Computable g)
    {step : α × ℕ →. β} (hstep : Partrec step) {comb : σ → β → σ} (hcomb : Primrec₂ comb) :
    Partrec (fun a ↦ Nat.rec (motive := fun _ ↦ Part σ) (Part.some (g a))
      (fun idx IH ↦ IH.bind fun acc ↦ (step (a, idx)).map fun b ↦ comb acc b) (n a)) := by
  have hstep' : Partrec₂ (fun (a : α) (k : ℕ × σ) ↦ (step (a, k.1)).map fun b ↦ comb k.2 b) :=
    (Partrec.map (α := α × (ℕ × σ))
      (hstep.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (hcomb.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to_comp.to₂).to₂
  exact (Partrec.nat_rec hn hg hstep').of_eq fun _ ↦ rfl

private lemma prefixComplexityGivenNat_le_of_univ_bind
    {F : List Bool → List Bool →. List Bool}
    (hF : Partrec (fun p : List Bool × List Bool ↦ F p.1 p.2)) :
    ∃ c : ℕ, ∀ (w : List Bool) (code : Nat.Partrec.Code) (n : ℕ),
      w ∈ F (natAsString (Encodable.encode code)) (natAsString n) →
      prefixComplexityGivenNat w n ≤ prefixComplexityNat (Encodable.encode code) + c := by
  let M : List Bool → List Bool →. List Bool := fun p y ↦
    (univPrefixMachine p []).bind fun out ↦ F out y
  have hMp : IsPlainMachine M := isPlainMachine_iff.mpr <| Partrec.bind
    (Partrec₂.comp (isPlainMachine_iff.mp isPlainMachine_univPrefixMachine)
      Computable.fst (Computable.const ([] : List Bool)))
    (hF.comp (Computable.snd.pair (Computable.snd.comp Computable.fst))).to₂
  have hM : IsPrefixFreeMachine M := isPrefixFreeMachine_iff.mpr ⟨hMp, fun _ p₁ h₁ p₂ h₂ hp ↦ by
    rcases Part.dom_iff_mem.mp h₁ with ⟨_, x₁⟩; rcases Part.dom_iff_mem.mp h₂ with ⟨_, x₂⟩
    rcases Part.mem_bind_iff.mp x₁ with ⟨_, o₁, -⟩; rcases Part.mem_bind_iff.mp x₂ with ⟨_, o₂, -⟩
    exact isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom [] p₁ o₁.fst p₂ o₂.fst hp⟩
  obtain ⟨c, hc⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine hM
  refine ⟨c, fun w code n hw ↦ ?_⟩
  obtain ⟨p, hplen, hp⟩ := exists_prog_prefixComplexity (natAsString (Encodable.encode code))
  have hle := hc p w (natAsString n) (Part.mem_bind_iff.mpr ⟨_, hp, hw⟩)
  rwa [hplen, ← prefixComplexityNat_def, ← prefixComplexityGivenNat_def] at hle

private lemma uniformOn_incompressible_ge
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {S : Finset α} {m k c : ℕ} (hcard : S.card = 2 ^ k)
    (enc : α → List Bool) (hinj : Function.Injective enc) (φ : α → ℕ)
    (hc : ∀ x ∈ S, prefixComplexityGivenNat (enc x) m ≤ φ x + c) :
    ∀ d : ℕ, (uniformOn (S : Set α)).real {x | k < φ x + c + d} ≥ 1 - (2 : ℝ) ^ (-(d : ℤ)) := by
  classical
  intro d; let T : Set α := {x | k < φ x + c + d}
  have hne : (S : Set α).Nonempty := Finset.card_pos.mp (hcard ▸ Nat.two_pow_pos k)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [measureReal_nonneg]
  · rcases lt_or_ge k d with hkd | hdk
    · rw [measureReal_def, uniformOn_eq_one_of S.finite_toSet hne (fun x _ ↦
        show x ∈ T from by dsimp [T]; omega), ENNReal.toReal_one]
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (-(d : ℤ)) := by positivity
      linarith
    · let G := S.filter (· ∈ T); let B := S.filter (· ∉ T)
      have hsum : (G.card : ℝ) + (B.card : ℝ) = (2 ^ k : ℝ) := by
        exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S) (· ∈ T)).trans hcard
      have : Finite {w : List Bool | prefixComplexityCond w (natAsString m) ≤ k - d} :=
        (finite_prefixComplexityCond_le (natAsString m) (k - d)).to_subtype
      let f : ↥B → {w : List Bool | prefixComplexityCond w (natAsString m) ≤ k - d} := fun x ↦
        ⟨enc x.1, by
          have hx := Finset.mem_filter.mp x.2; have h1 := hc x.1 hx.1
          have h2 : φ x.1 + c + d ≤ k := Nat.le_of_not_lt hx.2
          rw [prefixComplexityGivenNat_def] at h1
          change prefixComplexityCond (enc x.1) (natAsString m) ≤ k - d; omega⟩
      have hB : B.card ≤ 2 ^ (k - d) := by
        rw [← Fintype.card_coe B, ← Nat.card_eq_fintype_card]
        exact (Nat.card_le_card_of_injective f fun _ _ h ↦
          Subtype.ext (hinj (congrArg Subtype.val h))).trans
          (card_prefixComplexityCond_le (natAsString m) (k - d))
      have hreal : (uniformOn (S : Set α)).real T = (G.card : ℝ) / (2 ^ k : ℝ) := by
        have hG : (S : Set α) ∩ T = (G : Set α) := by ext x; simp [G]
        rw [measureReal_def, ← uniformOn_inter_self S.finite_toSet, hG, uniformOn_apply_finset,
          Finset.inter_eq_right.mpr (Finset.filter_subset _ _), ENNReal.toReal_div,
          ENNReal.toReal_natCast, ENNReal.toReal_natCast, hcard]; norm_cast
      have hzpow : (2 : ℝ) ^ (k - d) / (2 : ℝ) ^ k = (2 : ℝ) ^ (-(d : ℤ)) := by
        rw [show (2 : ℝ) ^ k = (2 : ℝ) ^ (k - d) * (2 : ℝ) ^ d by
          rw [← pow_add, Nat.sub_add_cancel hdk], div_mul_eq_div_div, div_self (by positivity),
          one_div, zpow_neg, zpow_natCast]
      have hle_div : (B.card : ℝ) / (2 ^ k : ℝ) ≤ (2 : ℝ) ^ (-(d : ℤ)) :=
        (div_le_div_of_nonneg_right (by exact_mod_cast hB) (by positivity)).trans_eq hzpow
      rw [hreal, show (G.card : ℝ) = (2 ^ k : ℝ) - (B.card : ℝ) by linarith, sub_div,
        div_self (by positivity)]; linarith

private lemma exists_mem_of_uniformOn_ge_half
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {S : Finset α} {P : Set α}
    (h : (uniformOn (S : Set α)).real P ≥ 1 - (2 : ℝ) ^ (-(1 : ℤ))) : ∃ x ∈ S, x ∈ P := by
  by_contra hnone; push Not at hnone
  have hdisj : (S : Set α) ∩ P = ∅ := by ext x; simpa using fun hx ↦ hnone x hx
  rw [measureReal_def, ← uniformOn_inter_self S.finite_toSet, hdisj, measure_empty,
    ENNReal.toReal_zero] at h
  norm_num at h

end PrivateHelpers

section BinaryShiftExample

/-- Big-endian binary evaluation `evalWordMSB s` of a boolean word `s : List Bool`. -/
def evalWordMSB (s : List Bool) : ℕ := s.foldl (fun acc b ↦ 2 * acc + cond b 1 0) 0
/-- Definitional characterization of `evalWordMSB`. -/
lemma evalWordMSB_def (s : List Bool) :
    evalWordMSB s = s.foldl (fun acc b ↦ 2 * acc + cond b 1 0) 0 := by rfl
/-- `evalWordMSB []` equals `0`. -/
@[simp, grind =] lemma evalWordMSB_nil : evalWordMSB [] = 0 := by rfl
/-- Appending bit `b` to `s` updates `evalWordMSB` by `2 * evalWordMSB s + cond b 1 0`. -/
@[simp, grind =] lemma evalWordMSB_append_singleton (s : List Bool) (b : Bool) :
    evalWordMSB (s ++ [b]) = 2 * evalWordMSB s + cond b 1 0 := by
  simp [evalWordMSB_def, List.foldl_append]
/-- `evalWordMSB` is primitive recursive. -/
theorem primrec_evalWordMSB : Primrec evalWordMSB :=
  (Primrec.list_foldl Primrec.id (Primrec.const 0) ((Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
    (Primrec.cond (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
      (Primrec.const 0)))).to₂).of_eq fun s ↦ (evalWordMSB_def s).symm

/-- Fixed-width big-endian decoder `natToMSB n m` producing the `n`-bit MSB word of `m % 2^n`. -/
def natToMSB : ℕ → ℕ → List Bool
  | 0, _ => [] | n + 1, m => natToMSB n (m / 2) ++ [decide (m % 2 = 1)]
/-- Definitional characterization of `natToMSB`. -/
lemma natToMSB_def (n m : ℕ) : natToMSB n m = match n with
    | 0 => [] | n + 1 => natToMSB n (m / 2) ++ [decide (m % 2 = 1)] := by cases n <;> rfl
/-- `natToMSB 0 m` equals `[]`. -/
@[simp, grind =] lemma natToMSB_zero (m : ℕ) : natToMSB 0 m = [] := by rfl
/-- Recursive step for `natToMSB (n + 1) m`. -/
@[simp, grind =] lemma natToMSB_succ (n m : ℕ) :
    natToMSB (n + 1) m = natToMSB n (m / 2) ++ [decide (m % 2 = 1)] := by rfl
/-- The length of `natToMSB n m` is `n`. -/
@[simp, grind =] lemma length_natToMSB (n m : ℕ) : (natToMSB n m).length = n := by
  induction n generalizing m with | zero => simp | succ n ih => simp [ih]

/-- `natToMSB n` is a left inverse to `evalWordMSB` on words of length `n`. -/
lemma natToMSB_evalWordMSB {n : ℕ} {s : List Bool} (hs : s.length = n) :
    natToMSB n (evalWordMSB s) = s := by
  induction s using List.reverseRecOn generalizing n with
  | nil => cases hs; simp
  | append_singleton xs b ih =>
    simp only [List.length_append, List.length_singleton] at hs; obtain rfl := hs
    rw [natToMSB_succ, evalWordMSB_append_singleton,
      show (2 * evalWordMSB xs + cond b 1 0) / 2 = evalWordMSB xs by
        cases b <;> simp only [cond] <;> omega,
      show decide ((2 * evalWordMSB xs + cond b 1 0) % 2 = 1) = b by cases b <;> simp [cond],
      ih rfl]

/-- `natToMSB` is primitive recursive in `(n, m)`. -/
theorem primrec₂_natToMSB : Primrec₂ natToMSB := by
  let step : ℕ × List Bool → ℕ × List Bool := fun st ↦ (st.1 / 2, decide (st.1 % 2 = 1) :: st.2)
  have hodd : Primrec (fun st : ℕ × List Bool ↦ decide (st.1 % 2 = 1)) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 1)).decide
  have hit := Primrec.snd.comp (Primrec.nat_iterate Primrec.fst
    (Primrec.snd.pair (Primrec.const ([] : List Bool)))
    (((Primrec.nat_div.comp Primrec.fst (Primrec.const 2)).pair
      (Primrec.list_cons.comp hodd Primrec.snd)).comp Primrec.snd).to₂)
  have hiter : ∀ n m acc, (step^[n] (m, acc)).2 = natToMSB n m ++ acc := fun n ↦ by
    induction n with
    | zero => intro m acc; simp
    | succ n ih => intro m acc; rw [Function.iterate_succ_apply, ih (m / 2), natToMSB_succ,
        List.append_assoc, List.singleton_append]
  exact hit.of_eq fun nm ↦ by simpa using hiter nm.1 nm.2 []

/-- Binary shift objective $f_s(x) = x + s$ via `evalWordMSB` (Section 3, `arXiv:2210.02564`). -/
def binaryShiftFun (s x : List Bool) : ℕ := evalWordMSB x + evalWordMSB s
/-- Definitional characterization of `binaryShiftFun`. -/
lemma binaryShiftFun_def (s x : List Bool) :
    binaryShiftFun s x = evalWordMSB x + evalWordMSB s := by rfl
/-- Evaluating `binaryShiftFun s` at `[]` returns `evalWordMSB s`. -/
@[simp, grind =] lemma binaryShiftFun_nil (s : List Bool) :
    binaryShiftFun s [] = evalWordMSB s := by simp [binaryShiftFun_def]
/-- `binaryShiftFun` is jointly primitive recursive in `(s, x)`. -/
theorem primrec₂_binaryShiftFun : Primrec₂ binaryShiftFun :=
  (Primrec.nat_add.comp (primrec_evalWordMSB.comp Primrec.snd)
    (primrec_evalWordMSB.comp Primrec.fst)).of_eq fun p ↦ (binaryShiftFun_def p.1 p.2).symm
/-- For every fixed shift string `s`, `binaryShiftFun s` is computable. -/
theorem computable_binaryShiftFun (s : List Bool) : Computable (binaryShiftFun s) :=
  (primrec₂_binaryShiftFun.comp (Primrec.const s) Primrec.id).to_comp

/-- Conditional recovery of `s` given `n = s.length` from a code for `binaryShiftFun s`. -/
theorem prefixComplexityGivenNat_le_funComplexity_binaryShiftFun :
    ∃ c : ℕ, ∀ n : ℕ, ∀ s : List Bool, s.length = n →
      prefixComplexityGivenNat s n ≤ funComplexity (binaryShiftFun s) + c := by
  let F : List Bool → List Bool →. List Bool := fun out y ↦
    ((Denumerable.ofNat Nat.Partrec.Code out.length).eval
      (Encodable.encode ([] : List Bool))).map fun m ↦ natToMSB y.length m
  obtain ⟨c, hc⟩ := prefixComplexityGivenNat_le_of_univ_bind (F := F) <| Partrec.map
    (partrec_codeEval (Primrec.list_length.comp Primrec.fst)
      (Primrec.const (Encodable.encode ([] : List Bool))))
    (primrec₂_natToMSB.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
      Primrec.snd).to_comp.to₂
  refine ⟨c, fun n s hs ↦ ?_⟩
  obtain ⟨code, hcode, hK⟩ := exists_code_funComplexity (computable_binaryShiftFun s)
  have hev : evalWordMSB s ∈ code.eval (Encodable.encode ([] : List Bool)) := by
    rw [computesFun_iff.mp hcode []]; simp
  simpa [hK] using hc s code n (by
    simp only [F, length_natAsString, Denumerable.ofNat_encode]
    rw [← natToMSB_evalWordMSB hs]; exact Part.mem_map _ hev)

/-- Algorithmic upper bound $K(f_s) \le n + 2 \lfloor \log_2 n \rfloor + O(1)$. -/
theorem funComplexity_binaryShiftFun_le :
    ∃ c : ℕ, ∀ n : ℕ, ∀ s : List Bool, s.length = n →
      funComplexity (binaryShiftFun s) ≤ n + 2 * Nat.log2 n + c := by
  obtain ⟨cF, hcF⟩ := Nat.Partrec.Code.exists_code.mp primrec₂_binaryShiftFun.to_comp
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_map_le (primrec_natAsString.comp (Primrec.encode.comp
    (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const cF) Primrec.encode))).to_comp
  obtain ⟨c₂, hc₂⟩ := prefixComplexity_le_length_add_two_log
  refine ⟨c₁ + c₂, fun n s hs ↦ ?_⟩
  have hcomp : ComputesFun (cF.curry (Encodable.encode s)) (binaryShiftFun s) :=
    computesFun_iff.mpr fun x ↦ by
      rw [Nat.Partrec.Code.eval_curry, ← Encodable.encode_prod_val, hcF]; simp
  have h1 := funComplexity_le_of_computesFun hcomp; have h2 := hc₁ s; have h3 := hc₂ s
  rw [← prefixComplexityNat_def] at h2; rw [hs] at h3; omega

/-- High-probability lower bound on `funComplexity (binaryShiftFun s)` under `uniformOn`. -/
theorem uniformOn_stringsOfLength_binaryShiftFun_ge :
    ∃ c : ℕ, ∀ n d : ℕ,
      (uniformOn (stringsOfLength n : Set (List Bool))).real
        {s | n < funComplexity (binaryShiftFun s) + c + d} ≥ 1 - (2 : ℝ) ^ (-(d : ℤ)) := by
  obtain ⟨c, hc⟩ := prefixComplexityGivenNat_le_funComplexity_binaryShiftFun
  exact ⟨c, fun n d ↦ uniformOn_incompressible_ge (card_stringsOfLength n) id
    Function.injective_id (fun s ↦ funComplexity (binaryShiftFun s))
    (fun s hs ↦ hc n s (mem_stringsOfLength.mp hs)) d⟩

/-- Existence of incompressible binary shift objectives on `{0, 1}^n`. -/
theorem exists_incompressible_binaryShiftFun :
    ∃ c : ℕ, ∀ n : ℕ, ∃ s : List Bool, s.length = n ∧
      n ≤ funComplexity (binaryShiftFun s) + c := by
  obtain ⟨c, hc⟩ := uniformOn_stringsOfLength_binaryShiftFun_ge
  refine ⟨c + 1, fun n ↦ ?_⟩
  obtain ⟨s, hs, hlt⟩ := exists_mem_of_uniformOn_ge_half (hc n 1)
  change n < funComplexity (binaryShiftFun s) + c + 1 at hlt
  exact ⟨s, mem_stringsOfLength.mp hs, by omega⟩

end BinaryShiftExample

section AssignmentProblemExample

/-- Total affinity objective $f_C(\sigma) = \sum_i C_{i,\sigma(i)}$ for the assignment problem on
`Matrix (Fin n) (Fin n) ℕ` and `Equiv.Perm (Fin n)` (Section 3, `arXiv:2210.02564`). -/
def assignmentObj {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, C i (σ i)
/-- Definitional characterization of `assignmentObj`. -/
lemma assignmentObj_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ) (σ : Equiv.Perm (Fin n)) :
    assignmentObj C σ = ∑ i : Fin n, C i (σ i) := by rfl

/-- Zero-padded `(m + 1) × (m + 1)` matrix placing `0` in row/column `0` and `B` off `0`. -/
def padZeroMatrix {m : ℕ} (B : Matrix (Fin m) (Fin m) ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℕ :=
  Matrix.of fun i j ↦ Fin.cases 0 (fun a ↦ Fin.cases 0 (fun b ↦ B a b) j) i
/-- Definitional characterization of `padZeroMatrix`. -/
lemma padZeroMatrix_def {m : ℕ} (B : Matrix (Fin m) (Fin m) ℕ) :
    padZeroMatrix B = Matrix.of fun i j ↦ Fin.cases 0 (fun a ↦ Fin.cases 0 (fun b ↦ B a b) j) i :=
  by rfl
/-- Row `0` of `padZeroMatrix B` is identically `0`. -/
@[simp, grind =] lemma padZeroMatrix_zero_left {m : ℕ} (B : Matrix (Fin m) (Fin m) ℕ)
    (j : Fin (m + 1)) : padZeroMatrix B 0 j = 0 := by rfl
/-- Column `0` of `padZeroMatrix B` is identically `0`. -/
@[simp, grind =] lemma padZeroMatrix_zero_right {m : ℕ} (B : Matrix (Fin m) (Fin m) ℕ)
    (i : Fin (m + 1)) : padZeroMatrix B i 0 = 0 := by induction i using Fin.cases <;> rfl
/-- Off row `0` and column `0`, `padZeroMatrix B` recovers `B`. -/
@[simp, grind =] lemma padZeroMatrix_succ_succ {m : ℕ} (B : Matrix (Fin m) (Fin m) ℕ)
    (a b : Fin m) : padZeroMatrix B a.succ b.succ = B a b := by rfl

private lemma assignmentObj_padZeroMatrix_eq_add {m : ℕ} (B : Matrix (Fin m) (Fin m) ℕ)
    (i j : Fin m) :
    assignmentObj (padZeroMatrix B) (Equiv.swap i.succ j.succ) =
      B i j +
        assignmentObj (padZeroMatrix B) (Equiv.swap i.succ j.succ * Equiv.swap 0 i.succ) := by
  let τ₁ := Equiv.swap i.succ j.succ; let τ₂ := Equiv.swap i.succ j.succ * Equiv.swap 0 i.succ
  have h0 : τ₁ 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm
  have hsplit : ∀ τ : Equiv.Perm (Fin (m + 1)), assignmentObj (padZeroMatrix B) τ =
      padZeroMatrix B i.succ (τ i.succ) +
        ∑ k ∈ Finset.univ.erase i.succ, padZeroMatrix B k (τ k) := fun τ ↦ by
    rw [assignmentObj_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i.succ)]
  rw [hsplit τ₁, hsplit τ₂, show τ₁ i.succ = j.succ from Equiv.swap_apply_left _ _,
    show τ₂ i.succ = 0 by simp only [τ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_right]; exact h0,
    padZeroMatrix_succ_succ, padZeroMatrix_zero_right, zero_add]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · simp [τ₁, τ₂, Equiv.swap_apply_of_ne_of_ne hk0 (Finset.mem_erase.mp hk).1]

/-- Monotonicity for the two-permutation entry-recovery pair on `padZeroMatrix B`. -/
theorem assignmentObj_padZeroMatrix_le {m : ℕ} (B : Matrix (Fin m) (Fin m) ℕ) (i j : Fin m) :
    assignmentObj (padZeroMatrix B) (Equiv.swap i.succ j.succ * Equiv.swap 0 i.succ) ≤
      assignmentObj (padZeroMatrix B) (Equiv.swap i.succ j.succ) :=
  (assignmentObj_padZeroMatrix_eq_add B i j) ▸ Nat.le_add_left _ _
/-- Exact entry recovery for `B i j` from two evaluations of `assignmentObj (padZeroMatrix B)`. -/
theorem assignmentObj_padZeroMatrix_sub {m : ℕ} (B : Matrix (Fin m) (Fin m) ℕ) (i j : Fin m) :
    assignmentObj (padZeroMatrix B) (Equiv.swap i.succ j.succ) -
      assignmentObj (padZeroMatrix B) (Equiv.swap i.succ j.succ * Equiv.swap 0 i.succ) = B i j :=
  (assignmentObj_padZeroMatrix_eq_add B i j) ▸ Nat.add_sub_cancel _ _

/-- Assignment objective extended to all endofunctions `g : Fin n → Fin n`. -/
def assignmentEndo {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ) (g : Fin n → Fin n) : ℕ :=
  ∑ i : Fin n, C i (g i)
/-- Definitional characterization of `assignmentEndo`. -/
lemma assignmentEndo_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ) (g : Fin n → Fin n) :
    assignmentEndo C g = ∑ i : Fin n, C i (g i) := by rfl
/-- On permutations, `assignmentEndo` coincides with `assignmentObj`. -/
@[simp, grind =] lemma assignmentEndo_coe_perm {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ)
    (σ : Equiv.Perm (Fin n)) : assignmentEndo C σ = assignmentObj C σ := by rfl

/-- Bijectivity of `g : Fin n → Fin n` is a primitive recursive predicate. -/
theorem primrecPred_bijective_fin (n : ℕ) :
    PrimrecPred (fun g : Fin n → Fin n ↦ g.Bijective) := by
  let pairs := (List.finRange n).flatMap fun i ↦ (List.finRange n).map (i, ·)
  let R : (Fin n × Fin n) → (Fin n → Fin n) → Prop := fun p g ↦ g p.1 = g p.2 → p.1 = p.2
  have h1 : PrimrecRel (fun (p : Fin n × Fin n) (g : Fin n → Fin n) ↦ g p.1 = g p.2) :=
    Primrec.eq.comp (Primrec.fin_app.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
      (Primrec.fin_app.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
  have h2 : PrimrecRel (fun (p : Fin n × Fin n) (_ : Fin n → Fin n) ↦ p.1 = p.2) :=
    Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
  have hR : PrimrecRel R := ((PrimrecPred.not h1).or h2).of_eq fun ⟨p, g⟩ ↦ by
    simp [R, imp_iff_not_or]
  refine ((PrimrecRel.forall_mem_list hR).comp (Primrec.const pairs) Primrec.id).of_eq fun g ↦ ?_
  rw [← Finite.injective_iff_bijective]
  simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, R]
  exact ⟨fun h i j hij ↦ h (i, j) ⟨i, j, rfl⟩ hij,
    fun h ⟨i, j⟩ ⟨a, b, hab⟩ hij ↦ by rcases Prod.mk.inj hab with ⟨rfl, rfl⟩; exact h hij⟩

/-- Scoped `Primcodable` instance on `{g : Fin n → Fin n // g.Bijective}`. -/
scoped instance instPrimcodableBijectiveFinFun (n : ℕ) :
    Primcodable {g : Fin n → Fin n // g.Bijective} :=
  Primcodable.subtype (primrecPred_bijective_fin n)
/-- Canonical equivalence between `Equiv.Perm (Fin n)` and `{g : Fin n → Fin n // g.Bijective}`. -/
noncomputable def permEquivBijectiveFin (n : ℕ) :
    Equiv.Perm (Fin n) ≃ {g : Fin n → Fin n // g.Bijective} where
  toFun σ := ⟨σ, σ.bijective⟩; invFun g := Equiv.ofBijective g.1 g.2
  left_inv _ := Equiv.ext fun _ ↦ rfl; right_inv _ := Subtype.ext rfl

/-- Assignment objective restricted to `{g : Fin n → Fin n // g.Bijective}`. -/
def assignmentPermFun {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ)
    (g : {g : Fin n → Fin n // g.Bijective}) : ℕ :=
  ∑ i : Fin n, C i (g.1 i)
/-- Definitional characterization of `assignmentPermFun`. -/
lemma assignmentPermFun_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ)
    (g : {g : Fin n → Fin n // g.Bijective}) :
    assignmentPermFun C g = ∑ i : Fin n, C i (g.1 i) := by rfl
/-- Evaluating `assignmentPermFun C` via `permEquivBijectiveFin` recovers `assignmentObj C`. -/
@[simp, grind =] lemma assignmentPermFun_permEquivBijectiveFin {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℕ) (σ : Equiv.Perm (Fin n)) :
    assignmentPermFun C (permEquivBijectiveFin n σ) = assignmentObj C σ := by rfl

/-- For fixed `n` and `C`, `assignmentEndo C` is primitive recursive. -/
theorem primrec_assignmentEndo {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ) :
    Primrec (assignmentEndo C) := by
  let rows : List (List ℕ) := List.ofFn fun i : Fin n ↦ List.ofFn (C i)
  have hrow : Primrec₂ (fun (_ : Fin n → Fin n) (i : Fin n) ↦ (rows[i.val]?).getD []) :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp (Primrec.const rows)
      (Primrec.fin_val.comp Primrec.snd)) (Primrec.const ([] : List ℕ))).to₂
  have hval : Primrec₂ (fun (g : Fin n → Fin n) (i : Fin n) ↦ (g i).val) :=
    (Primrec.fin_val.comp (Primrec.fin_app.comp Primrec.fst Primrec.snd)).to₂
  have hcoord : Primrec₂ (fun (g : Fin n → Fin n) (i : Fin n) ↦ C i (g i)) :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp hrow hval)
      (Primrec.const (0 : ℕ))).to₂.of_eq fun p ↦ by simp [rows]
  exact (primrec_list_sum.comp (Primrec.list_map (Primrec.const (List.finRange n)) hcoord)).of_eq
    fun g ↦ by rw [assignmentEndo_def, Fin.sum_univ_def]

/-- For fixed `n` and `C`, `assignmentEndo C` is computable. -/
theorem computable_assignmentEndo {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ) :
    Computable (assignmentEndo C) := (primrec_assignmentEndo C).to_comp
/-- For fixed `n` and `C`, `assignmentPermFun C` is primitive recursive. -/
theorem primrec_assignmentPermFun {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ) :
    Primrec (assignmentPermFun C) := (primrec_assignmentEndo C).comp Primrec.subtype_val
/-- For fixed `n` and `C`, `assignmentPermFun C` is computable. -/
theorem computable_assignmentPermFun {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ) :
    Computable (assignmentPermFun C) := (primrec_assignmentPermFun C).to_comp

/-- Restricting from `Fin n → Fin n` to permutations never increases `funComplexity`. -/
theorem funComplexity_assignmentPermFun_le_assignmentEndo {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℕ) :
    funComplexity (assignmentPermFun C) ≤ funComplexity (assignmentEndo C) := by
  obtain ⟨code, hc, hK⟩ := exists_code_funComplexity (computable_assignmentEndo C)
  have hc' : ComputesFun code (assignmentPermFun C) := computesFun_iff.mpr fun g ↦ by
    change code.eval (@Encodable.encode (Fin n → Fin n)
      (inferInstance : Primcodable (Fin n → Fin n)).toEncodable g.1) = _
    exact computesFun_iff.mp hc g.1
  exact (funComplexity_le_of_computesFun hc').trans_eq hK

/-- `{0, 1}`-valued cost matrix associated with `B : Fin m → Fin m → Bool`. -/
def boolMatrix {m : ℕ} (B : Fin m → Fin m → Bool) : Matrix (Fin m) (Fin m) ℕ :=
  Matrix.of fun i j ↦ cond (B i j) 1 0
/-- Definitional characterization of `boolMatrix`. -/
lemma boolMatrix_def {m : ℕ} (B : Fin m → Fin m → Bool) :
    boolMatrix B = Matrix.of fun i j ↦ cond (B i j) 1 0 := by rfl
/-- Entry evaluation of `boolMatrix B`. -/
@[simp, grind =] lemma boolMatrix_apply {m : ℕ} (B : Fin m → Fin m → Bool) (i j : Fin m) :
    boolMatrix B i j = cond (B i j) 1 0 := by rfl

/-- Row-major flattening of a boolean matrix `B` to `List Bool` of length `m * m`. -/
def matrixToBits {m : ℕ} (B : Fin m → Fin m → Bool) : List Bool :=
  List.ofFn fun k : Fin (m * m) ↦ B k.divNat k.modNat
/-- Definitional characterization of `matrixToBits`. -/
lemma matrixToBits_def {m : ℕ} (B : Fin m → Fin m → Bool) :
    matrixToBits B = List.ofFn fun k : Fin (m * m) ↦ B k.divNat k.modNat := by rfl
/-- `matrixToBits B` has length `m * m`. -/
@[simp, grind =] lemma length_matrixToBits {m : ℕ} (B : Fin m → Fin m → Bool) :
    (matrixToBits B).length = m * m := by simp [matrixToBits_def]
/-- Row-major indexing of `matrixToBits B` recovers `B i j`. -/
lemma getElem?_matrixToBits {m : ℕ} (B : Fin m → Fin m → Bool) (i j : Fin m) :
    (matrixToBits B)[i.val * m + j.val]? = some (B i j) := by
  let k := finProdFinEquiv (i, j)
  have hkval : k.val = i.val * m + j.val := by change j.val + m * i.val = _; ring
  rw [← hkval, matrixToBits_def, List.getElem?_ofFn]
  simp [k.isLt, show k.divNat = i from congrArg Prod.fst (finProdFinEquiv.left_inv (i, j)),
    show k.modNat = j from congrArg Prod.snd (finProdFinEquiv.left_inv (i, j))]
/-- `matrixToBits` is injective on `Fin m → Fin m → Bool`. -/
lemma matrixToBits_injective (m : ℕ) :
    Function.Injective (matrixToBits (m := m)) := fun _ _ h ↦ by
  funext i j
  simpa [getElem?_matrixToBits] using congr_arg (fun l : List Bool ↦ l[i.val * m + j.val]?) h

private lemma encode_finArrow_eq {n : ℕ} (g : Fin n → Fin n) :
    @Encodable.encode (Fin n → Fin n)
      (inferInstance : Primcodable (Fin n → Fin n)).toEncodable g =
      Encodable.encode (List.ofFn fun i : Fin n ↦ (g i).val) := by
  have h1 : @Encodable.encode (Fin n → Fin n)
      (inferInstance : Primcodable (Fin n → Fin n)).toEncodable g =
      Encodable.encode (List.Vector.ofFn g).toList := rfl
  rw [h1, List.Vector.toList_ofFn,
    show (List.ofFn fun i : Fin n ↦ (g i).val) = (List.ofFn g).map Fin.val by
      rw [List.map_ofFn]; rfl]
  induction (List.ofFn g) with
  | nil => rfl | cons _ _ ih => simp only [Encodable.encode_list_cons, List.map_cons, ih]; rfl

private def swapNat (a b k : ℕ) : ℕ := if k = a then b else if k = b then a else k
private def swapCode (m i j a : ℕ) : ℕ :=
  Encodable.encode ((List.range (m + 1)).map fun k ↦ swapNat (i + 1) (j + 1) (swapNat 0 a k))

private lemma primrec_swapCode :
    Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ swapCode p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hsw : Primrec (fun r : (ℕ × ℕ) × ℕ ↦ swapNat r.1.1 r.1.2 r.2) :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst) (Primrec.ite
        (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp Primrec.fst) Primrec.snd)
  let Q := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ
  exact Primrec.encode.comp (Primrec.list_map
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst)))
    (hsw.comp (((Primrec.succ.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
      (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))).pair
      (hsw.comp (((Primrec.const (0 : ℕ)).pair
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair Primrec.snd)))))

private lemma encode_perm_swap_eq {m : ℕ} (i j : Fin m) :
    @Encodable.encode {g : Fin (m + 1) → Fin (m + 1) // g.Bijective}
      (instPrimcodableBijectiveFinFun (m + 1)).toEncodable
      (permEquivBijectiveFin (m + 1) (Equiv.swap i.succ j.succ)) =
      swapCode m i.val j.val 0 ∧
    @Encodable.encode {g : Fin (m + 1) → Fin (m + 1) // g.Bijective}
      (instPrimcodableBijectiveFinFun (m + 1)).toEncodable
      (permEquivBijectiveFin (m + 1) (Equiv.swap i.succ j.succ * Equiv.swap 0 i.succ)) =
      swapCode m i.val j.val (i.val + 1) := by
  have hext : ∀ (τ : Equiv.Perm (Fin (m + 1))) (f : ℕ → ℕ),
      (∀ k : Fin (m + 1), (τ k).val = f k.val) →
      @Encodable.encode {g : Fin (m + 1) → Fin (m + 1) // g.Bijective}
        (instPrimcodableBijectiveFinFun (m + 1)).toEncodable (permEquivBijectiveFin (m + 1) τ) =
        Encodable.encode ((List.range (m + 1)).map f) := fun τ f hf ↦ by
    change @Encodable.encode (Fin (m + 1) → Fin (m + 1))
      (inferInstance : Primcodable (Fin (m + 1) → Fin (m + 1))).toEncodable τ = _
    rw [encode_finArrow_eq τ]; congr 1; apply List.ext_getElem (by simp)
    intro idx h₁ _; simp only [List.length_ofFn] at h₁
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]; exact hf ⟨idx, h₁⟩
  have hsw : ∀ (a b k : Fin (m + 1)), (Equiv.swap a b k).val = swapNat a.val b.val k.val :=
    fun a b k ↦ by simp only [Equiv.swap_apply_def, swapNat, Fin.ext_iff]; split_ifs <;> rfl
  refine ⟨hext _ _ fun k ↦ by
      have h00 : swapNat 0 0 k.val = k.val := by dsimp [swapNat]; split_ifs <;> omega
      simpa [h00] using hsw i.succ j.succ k,
    hext _ _ fun k ↦ by simp only [Equiv.Perm.mul_apply, hsw]; rfl⟩

private def evalAssignBitPart (p : (ℕ × ℕ) × ℕ) : Part Bool :=
  let c := Denumerable.ofNat Nat.Partrec.Code p.1.1
  (c.eval (swapCode p.1.2 (p.2 / p.1.2) (p.2 % p.1.2) 0)).bind fun v₁ ↦
    (c.eval (swapCode p.1.2 (p.2 / p.1.2) (p.2 % p.1.2) (p.2 / p.1.2 + 1))).map fun v₂ ↦
      decide (v₁ - v₂ = 1)

private lemma partrec_evalAssignBitPart : Partrec evalAssignBitPart := by
  let P := (ℕ × ℕ) × ℕ
  have hm : Primrec (fun p : P ↦ p.1.2) := Primrec.snd.comp Primrec.fst
  have hi : Primrec (fun p : P ↦ p.2 / p.1.2) := Primrec.nat_div.comp Primrec.snd hm
  have hj : Primrec (fun p : P ↦ p.2 % p.1.2) := Primrec.nat_mod.comp Primrec.snd hm
  exact partrec_codeEval_bind_sub (Primrec.fst.comp Primrec.fst)
    (primrec_swapCode.comp ((hm.pair hi).pair (hj.pair (Primrec.const (0 : ℕ)))))
    (primrec_swapCode.comp ((hm.pair hi).pair (hj.pair (Primrec.succ.comp hi))))

private def recoverBits (cm : ℕ × ℕ) : Part (List Bool) :=
  Nat.rec (motive := fun _ ↦ Part (List Bool)) (Part.some [])
    (fun idx IH ↦ IH.bind fun acc ↦ (evalAssignBitPart (cm, idx)).map fun b ↦ acc ++ [b])
    (cm.2 * cm.2)

/-- Conditional complexity $K(\mathrm{matrixToBits}(B) \mid m)$ is bounded by
`funComplexity (assignmentPermFun (padZeroMatrix (boolMatrix B))) + O(1)`. -/
theorem prefixComplexityGivenNat_matrixToBits_le_funComplexity_assignmentPermFun :
    ∃ c : ℕ, ∀ m : ℕ, ∀ B : Fin m → Fin m → Bool,
      prefixComplexityGivenNat (matrixToBits B) m ≤
        funComplexity (assignmentPermFun (padZeroMatrix (boolMatrix B))) + c := by
  have hrec : Partrec recoverBits := partrec_nat_rec_map
    (Primrec.nat_mul.comp Primrec.snd Primrec.snd).to_comp (Computable.const ([] : List Bool))
    partrec_evalAssignBitPart
    (Primrec.list_append.comp Primrec.fst
      (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List Bool)))).to₂
  let F : List Bool → List Bool → Part (List Bool) := fun out y ↦
    recoverBits (out.length, y.length)
  obtain ⟨c, hc0⟩ := prefixComplexityGivenNat_le_of_univ_bind (F := F)
    (hrec.comp ((Primrec.list_length.comp Primrec.fst).pair
      (Primrec.list_length.comp Primrec.snd)).to_comp)
  refine ⟨c, fun m B ↦ ?_⟩
  obtain ⟨code, hcode, hK⟩ := exists_code_funComplexity
    (computable_assignmentPermFun (padZeroMatrix (boolMatrix B)))
  let pref (t : ℕ) : List Bool := (List.range t).map fun idx ↦ (matrixToBits B)[idx]?.getD false
  have hpref : ∀ t ≤ m * m, pref t ∈ Nat.rec (motive := fun _ ↦ Part (List Bool)) (Part.some [])
      (fun idx IH ↦ IH.bind fun acc ↦
        (evalAssignBitPart ((Encodable.encode code, m), idx)).map fun b ↦ acc ++ [b]) t := by
    intro t ht; induction t with
    | zero => exact Part.mem_some []
    | succ t ih =>
      refine Part.mem_bind (ih (Nat.le_of_succ_le ht)) ?_
      have ht_lt : t < m * m := Nat.lt_of_succ_le ht
      let q : Fin (m * m) := ⟨t, ht_lt⟩; let i := q.divNat; let j := q.modNat
      obtain ⟨he₁, he₂⟩ := encode_perm_swap_eq i j
      have hev : ∀ (σ : Equiv.Perm (Fin (m + 1))) (k : ℕ),
          @Encodable.encode {g : Fin (m + 1) → Fin (m + 1) // g.Bijective}
            (instPrimcodableBijectiveFinFun (m + 1)).toEncodable
            (permEquivBijectiveFin (m + 1) σ) = k →
          assignmentObj (padZeroMatrix (boolMatrix B)) σ ∈ code.eval k := fun σ k hk ↦ by
        rw [← hk, ← assignmentPermFun_permEquivBijectiveFin,
          computesFun_iff.mp hcode (permEquivBijectiveFin (m + 1) σ)]; simp
      have hv₁ := hev (Equiv.swap i.succ j.succ) (swapCode m (t / m) (t % m) 0)
        (by rw [he₁, Fin.coe_divNat q, Fin.coe_modNat q])
      have hv₂ := hev (Equiv.swap i.succ j.succ * Equiv.swap 0 i.succ)
        (swapCode m (t / m) (t % m) (t / m + 1)) (by rw [he₂, Fin.coe_divNat q, Fin.coe_modNat q])
      have hbit : decide (assignmentObj (padZeroMatrix (boolMatrix B)) (Equiv.swap i.succ j.succ) -
          assignmentObj (padZeroMatrix (boolMatrix B))
            (Equiv.swap i.succ j.succ * Equiv.swap 0 i.succ) = 1) =
          (matrixToBits B)[t]?.getD false := by
        rw [assignmentObj_padZeroMatrix_sub, boolMatrix_apply]
        simp only [matrixToBits_def, List.getElem?_ofFn, ht_lt, ↓reduceDIte, Option.getD_some]
        cases B i j <;> rfl
      have hbit_mem : (matrixToBits B)[t]?.getD false ∈
          evalAssignBitPart ((Encodable.encode code, m), t) := by
        simp only [evalAssignBitPart, Denumerable.ofNat_encode, ← hbit]
        exact Part.mem_bind hv₁ (Part.mem_map _ hv₂)
      simpa [pref, List.range_succ] using Part.mem_map (fun b ↦ pref t ++ [b]) hbit_mem
  have heq : pref (m * m) = matrixToBits B := List.ext_getElem (by simp [pref]) fun k h₁ _ ↦ by
    simp only [pref, List.length_map, List.length_range] at h₁; simp [pref, h₁]
  simpa [hK] using hc0 (matrixToBits B) code m
    (by simpa [F, recoverBits, length_natAsString, heq] using hpref (m * m) le_rfl)

/-- Conditional complexity $K(\mathrm{matrixToBits}(B) \mid m)$ is bounded by
`funComplexity (assignmentEndo (padZeroMatrix (boolMatrix B))) + O(1)`. -/
theorem prefixComplexityGivenNat_matrixToBits_le_funComplexity_assignmentEndo :
    ∃ c : ℕ, ∀ m : ℕ, ∀ B : Fin m → Fin m → Bool,
      prefixComplexityGivenNat (matrixToBits B) m ≤
        funComplexity (assignmentEndo (padZeroMatrix (boolMatrix B))) + c := by
  obtain ⟨c, hc⟩ := prefixComplexityGivenNat_matrixToBits_le_funComplexity_assignmentPermFun
  exact ⟨c, fun m B ↦ (hc m B).trans (Nat.add_le_add_right
    (funComplexity_assignmentPermFun_le_assignmentEndo _) c)⟩

private def interpAssign (bits : List Bool) (g : List ℕ) : ℕ :=
  let n := Nat.sqrt bits.length
  ((List.range n).map fun i ↦
    cond (decide (bits[i * n + (g[i]?).getD 0]? = some true)) 1 0).sum

private lemma primrec₂_interpAssign : Primrec₂ interpAssign := by
  have hn : Primrec (fun p : List Bool × List ℕ ↦ Nat.sqrt p.1.length) :=
    Primrec.nat_sqrt.comp (Primrec.list_length.comp Primrec.fst)
  have hgi : Primrec₂ (fun (p : List Bool × List ℕ) (i : ℕ) ↦ (p.2[i]?).getD 0) :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp
      (Primrec.snd.comp Primrec.fst) Primrec.snd) (Primrec.const (0 : ℕ))).to₂
  have hget : Primrec₂ (fun (p : List Bool × List ℕ) (i : ℕ) ↦
      p.1[i * Nat.sqrt p.1.length + (p.2[i]?).getD 0]?) :=
    (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.snd (hn.comp Primrec.fst)) hgi)).to₂
  have hterm : Primrec₂ (fun (p : List Bool × List ℕ) (i : ℕ) ↦
      cond (decide (p.1[i * Nat.sqrt p.1.length + (p.2[i]?).getD 0]? = some true)) 1 0) :=
    (Primrec.cond (Primrec.eq.comp hget (Primrec.const (some true))).decide
      (Primrec.const 1) (Primrec.const 0)).to₂
  exact (primrec_list_sum.comp (Primrec.list_map (Primrec.list_range.comp hn) hterm)).to₂.of_eq
    fun _ _ ↦ rfl

/-- Uniform $O(n^2)$ upper bound for binary assignment objectives on `Fin n → Fin n`. -/
theorem funComplexity_assignmentEndo_boolMatrix_le :
    ∃ c : ℕ, ∀ n : ℕ, ∀ B : Fin n → Fin n → Bool,
      funComplexity (assignmentEndo (boolMatrix B)) ≤ n ^ 2 + 2 * Nat.log2 (n ^ 2) + c := by
  obtain ⟨cI, hcI⟩ := Nat.Partrec.Code.exists_code.mp primrec₂_interpAssign.to_comp
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_map_le (primrec_natAsString.comp (Primrec.encode.comp
    (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const cI) Primrec.encode))).to_comp
  obtain ⟨c₂, hc₂⟩ := prefixComplexity_le_length_add_two_log
  refine ⟨c₁ + c₂, fun n B ↦ ?_⟩
  let bits := matrixToBits B
  have hcomp : ComputesFun (cI.curry (Encodable.encode bits)) (assignmentEndo (boolMatrix B)) :=
    computesFun_iff.mpr fun g ↦ by
      rw [Nat.Partrec.Code.eval_curry, encode_finArrow_eq g, ← Encodable.encode_prod_val, hcI]
      change _ = Part.some (Encodable.encode (assignmentEndo (boolMatrix B) g))
      simp only [Encodable.encodek, Part.coe_some, Part.bind_some, Encodable.encode_nat]
      change Part.some (interpAssign bits (List.ofFn fun i ↦ ↑(g i))) = _; congr 1
      rw [interpAssign, show Nat.sqrt bits.length = n by simp [bits, Nat.sqrt_eq],
        assignmentEndo_def, Finset.sum_fin_eq_sum_range,
        ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < n := Finset.mem_range.mp hi
      rw [show ((List.ofFn fun j : Fin n ↦ (g j).val)[i]?).getD 0 = (g ⟨i, hi_lt⟩).val by
        simp [hi_lt], getElem?_matrixToBits (B := B) ⟨i, hi_lt⟩ (g ⟨i, hi_lt⟩)]
      simp only [hi_lt, ↓reduceDIte, boolMatrix_apply]; cases B ⟨i, hi_lt⟩ (g ⟨i, hi_lt⟩) <;> rfl
  have h1 := funComplexity_le_of_computesFun hcomp; have h2 := hc₁ bits; have h3 := hc₂ bits
  rw [← prefixComplexityNat_def] at h2; rw [show bits.length = n ^ 2 by simp [bits, sq]] at h3
  omega

/-- Uniform $O(n^2)$ upper bound for binary assignment objectives on permutations. -/
theorem funComplexity_assignmentPermFun_boolMatrix_le :
    ∃ c : ℕ, ∀ n : ℕ, ∀ B : Fin n → Fin n → Bool,
      funComplexity (assignmentPermFun (boolMatrix B)) ≤ n ^ 2 + 2 * Nat.log2 (n ^ 2) + c := by
  obtain ⟨c, hc⟩ := funComplexity_assignmentEndo_boolMatrix_le
  exact ⟨c, fun n B ↦ (funComplexity_assignmentPermFun_le_assignmentEndo _).trans (hc n B)⟩

/-- High-probability $\Omega(m^2)$ lower bound for random assignment problems over permutations. -/
theorem uniformOn_assignmentPermFun_ge :
    ∃ c : ℕ, ∀ m d : ℕ,
      (uniformOn (Set.univ : Set (Fin m → Fin m → Bool))).real
        {B | m ^ 2 < funComplexity (assignmentPermFun (padZeroMatrix (boolMatrix B))) + c + d} ≥
        1 - (2 : ℝ) ^ (-(d : ℤ)) := by
  obtain ⟨c, hc⟩ := prefixComplexityGivenNat_matrixToBits_le_funComplexity_assignmentPermFun
  refine ⟨c, fun m d ↦ ?_⟩
  rw [← Finset.coe_univ]
  exact uniformOn_incompressible_ge (by simp [sq, pow_mul]) matrixToBits
    (matrixToBits_injective m)
    (fun B ↦ funComplexity (assignmentPermFun (padZeroMatrix (boolMatrix B))))
    (fun B _ ↦ hc m B) d

/-- High-probability $\Omega(m^2)$ lower bound for random assignment problems over endofunctions. -/
theorem uniformOn_assignmentEndo_ge :
    ∃ c : ℕ, ∀ m d : ℕ,
      (uniformOn (Set.univ : Set (Fin m → Fin m → Bool))).real
        {B | m ^ 2 < funComplexity (assignmentEndo (padZeroMatrix (boolMatrix B))) + c + d} ≥
        1 - (2 : ℝ) ^ (-(d : ℤ)) := by
  obtain ⟨c, hc⟩ := uniformOn_assignmentPermFun_ge
  refine ⟨c, fun m d ↦ (hc m d).trans (measureReal_mono fun B hB ↦ ?_)⟩
  have hle := funComplexity_assignmentPermFun_le_assignmentEndo (padZeroMatrix (boolMatrix B))
  change m ^ 2 < funComplexity (assignmentPermFun (padZeroMatrix (boolMatrix B))) + c + d at hB
  change m ^ 2 < funComplexity (assignmentEndo (padZeroMatrix (boolMatrix B))) + c + d; omega

/-- Existence of binary `m × m` matrices whose permutation assignment objective is
incompressible. -/
theorem exists_incompressible_assignmentPermFun :
    ∃ c : ℕ, ∀ m : ℕ, ∃ B : Fin m → Fin m → Bool,
      m ^ 2 ≤ funComplexity (assignmentPermFun (padZeroMatrix (boolMatrix B))) + c := by
  obtain ⟨c, hc⟩ := uniformOn_assignmentPermFun_ge
  refine ⟨c + 1, fun m ↦ ?_⟩
  have hm := hc m 1; rw [← Finset.coe_univ] at hm
  obtain ⟨B, _, hlt⟩ := exists_mem_of_uniformOn_ge_half hm
  change m ^ 2 < funComplexity (assignmentPermFun (padZeroMatrix (boolMatrix B))) + c + 1 at hlt
  exact ⟨B, by omega⟩

/-- Existence of binary `m × m` matrices whose endofunction assignment objective is
incompressible. -/
theorem exists_incompressible_assignmentEndo :
    ∃ c : ℕ, ∀ m : ℕ, ∃ B : Fin m → Fin m → Bool,
      m ^ 2 ≤ funComplexity (assignmentEndo (padZeroMatrix (boolMatrix B))) + c := by
  obtain ⟨c, hc⟩ := exists_incompressible_assignmentPermFun
  refine ⟨c, fun m ↦ ?_⟩
  obtain ⟨B, hB⟩ := hc m
  exact ⟨B, hB.trans (Nat.add_le_add_right
    (funComplexity_assignmentPermFun_le_assignmentEndo _) c)⟩

end AssignmentProblemExample

section HammingWeightExample

/-- Hamming weight $f(x) = \sum_i x_i$ counting `true` bits in `x : List Bool`
("Example of a simple optimum", Section 3, line 195 of `arXiv:2210.02564`). -/
def hammingWeight (x : List Bool) : ℕ := x.count true
/-- Definitional characterization of `hammingWeight`. -/
lemma hammingWeight_def (x : List Bool) : hammingWeight x = x.count true := by rfl
/-- `hammingWeight []` equals `0`. -/
@[simp, grind =] lemma hammingWeight_nil : hammingWeight [] = 0 := by rfl
/-- `hammingWeight` on `b :: xs` equals `hammingWeight xs + cond b 1 0`. -/
@[simp, grind =] lemma hammingWeight_cons (b : Bool) (xs : List Bool) :
    hammingWeight (b :: xs) = hammingWeight xs + cond b 1 0 := by
  cases b <;> simp [hammingWeight_def]
/-- `hammingWeight x` never exceeds `x.length`. -/
lemma hammingWeight_le_length (x : List Bool) : hammingWeight x ≤ x.length := by
  rw [hammingWeight_def]; exact List.count_le_length
/-- `hammingWeight x = x.length` holds if and only if `x = List.replicate x.length true`. -/
lemma hammingWeight_eq_length_iff (x : List Bool) :
    hammingWeight x = x.length ↔ x = List.replicate x.length true := by
  simp only [hammingWeight_def, List.count_eq_length, List.eq_replicate_iff, true_and]
  exact ⟨fun h b hb ↦ (h b hb).symm, fun h b hb ↦ (h b hb).symm⟩
/-- `hammingWeight x = 0` holds if and only if `x = List.replicate x.length false`. -/
lemma hammingWeight_eq_zero_iff (x : List Bool) :
    hammingWeight x = 0 ↔ x = List.replicate x.length false := by
  simp only [hammingWeight_def, List.count_eq_zero, List.eq_replicate_iff, true_and]
  exact ⟨fun h b hb ↦ Bool.eq_false_iff.mpr fun ht ↦ h (ht ▸ hb),
    fun h ht ↦ by have := h true ht; simp at this⟩

/-- `hammingWeight` is primitive recursive. -/
theorem primrec_hammingWeight : Primrec hammingWeight := by
  have hf := (Primrec.nat_add.comp Primrec.fst
    (Primrec.cond Primrec.snd (Primrec.const 1) (Primrec.const 0))).to₂
  refine (Primrec.list_foldl Primrec.id (Primrec.const 0)
    (hf.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun x ↦ ?_
  have hfold : ∀ (init : ℕ) (l : List Bool),
      l.foldl (fun acc b ↦ acc + cond b 1 0) init = init + hammingWeight l := fun init l ↦ by
    induction l generalizing init with
    | nil => simp | cons a as iha => simp only [List.foldl_cons, iha, hammingWeight_cons]; omega
  exact (hfold 0 x).trans (Nat.zero_add _)
/-- `hammingWeight` is computable. -/
theorem computable_hammingWeight : Computable hammingWeight := primrec_hammingWeight.to_comp
/-- `hammingWeight` has $O(1)$ function complexity: `∃ c, funComplexity hammingWeight ≤ c`. -/
theorem funComplexity_hammingWeight_le : ∃ c : ℕ, funComplexity hammingWeight ≤ c :=
  funComplexity_le_const computable_hammingWeight

/-- For every `n : ℕ`, `wordsOfLength n` is nonempty. -/
lemma wordsOfLength_ne_nil (n : ℕ) : wordsOfLength n ≠ [] := fun h ↦ by
  have hmem : List.replicate n false ∈ wordsOfLength n :=
    mem_wordsOfLength.mpr List.length_replicate
  rw [h] at hmem; simp at hmem

private lemma wordsOfLength_complexityGivenNat_le :
    ∃ c : ℕ, ∀ n : ℕ, wordListComplexityGivenNat (wordsOfLength n) n ≤ c := by
  obtain ⟨c, hc⟩ := prefixComplexityGivenNat_computable_nat_le
    (primrec_encodeWordList.comp primrec_wordsOfLength).to_comp
  exact ⟨c, fun n ↦ by simpa [wordListComplexityGivenNat_def] using hc n⟩

/-- The unique optimal word maximizing `hammingWeight` over `wordsOfLength n` is `1^n`. -/
theorem optimalElem_hammingWeight_wordsOfLength (n : ℕ) :
    optimalElem hammingWeight (wordsOfLength n) (wordsOfLength_ne_nil n) =
      List.replicate n true := by
  refine optimalElem_eq_of_strict_max hammingWeight (wordsOfLength n) (wordsOfLength_ne_nil n)
    (mem_wordsOfLength.mpr List.length_replicate) fun y hy hne ↦ ?_
  have hylen : y.length = n := mem_wordsOfLength.mp hy
  have hle : hammingWeight y ≤ n := hylen ▸ hammingWeight_le_length y
  have hne' : hammingWeight y ≠ n := fun heq ↦
    hne ((hammingWeight_eq_length_iff y).mp (heq.trans hylen.symm) |>.trans (by rw [hylen]))
  have htop : hammingWeight (List.replicate n true) = n := by simp [hammingWeight_def]
  omega

/-- The unique least-optimal word minimizing `hammingWeight` over `wordsOfLength n` is `0^n`. -/
theorem worstElem_hammingWeight_wordsOfLength (n : ℕ) :
    worstElem hammingWeight (wordsOfLength n) (wordsOfLength_ne_nil n) =
      List.replicate n false := by
  refine worstElem_eq_of_strict_min hammingWeight (wordsOfLength n) (wordsOfLength_ne_nil n)
    (mem_wordsOfLength.mpr List.length_replicate) fun y hy hne ↦ ?_
  have hylen : y.length = n := mem_wordsOfLength.mp hy
  have hne' : hammingWeight y ≠ 0 := fun heq ↦
    hne ((hammingWeight_eq_zero_iff y).mp heq |>.trans (by rw [hylen]))
  have hbot : hammingWeight (List.replicate n false) = 0 := by
    simp [hammingWeight_def, List.count_eq_zero]
  omega

/-- Conditional complexity $K(x^* \mid n) = O(1)$ for the Hamming-weight optimum via Eq. (4). -/
theorem prefixComplexityGivenNat_optimalElem_hammingWeight_le_of_eq4 :
    ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n →
      prefixComplexityGivenNat
        (optimalElem hammingWeight (wordsOfLength n) (wordsOfLength_ne_nil n)) n ≤ c := by
  obtain ⟨A, hA⟩ := wordsOfLength_complexityGivenNat_le
  obtain ⟨B, hB⟩ := funComplexity_hammingWeight_le
  obtain ⟨c, hc⟩ :=
    prefixComplexityGivenNat_optimalElem_bounded_of_simple Primrec.nat_le.computablePred
  exact ⟨A + B + c, fun n _ ↦ hc A B wordsOfLength (fun _ ↦ hammingWeight) wordsOfLength_ne_nil
    (fun _ ↦ computable_hammingWeight) hA (fun _ ↦ hB) n⟩

/-- Direct $O(1)$ conditional complexity bound $K(1^n \mid n) \le c$. -/
theorem prefixComplexityGivenNat_replicate_true_le :
    ∃ c : ℕ, ∀ n : ℕ, prefixComplexityGivenNat (List.replicate n true) n ≤ c := by
  have hprim : Primrec (fun n : ℕ ↦ List.replicate n true) :=
    (Primrec.nat_rec₁ [] (Primrec.list_cons.comp (Primrec.const true) Primrec.snd).to₂).of_eq
      fun n ↦ by induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, ih]
  exact prefixComplexityGivenNat_computable_nat_le hprim.to_comp

/-- Direct $O(1)$ conditional complexity bound for the Hamming-weight optimum. -/
theorem prefixComplexityGivenNat_optimalElem_hammingWeight_le_direct :
    ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n →
      prefixComplexityGivenNat
        (optimalElem hammingWeight (wordsOfLength n) (wordsOfLength_ne_nil n)) n ≤ c := by
  obtain ⟨c, hc⟩ := prefixComplexityGivenNat_replicate_true_le
  exact ⟨c, fun n _ ↦ by rw [optimalElem_hammingWeight_wordsOfLength]; exact hc n⟩

/-- Conditional complexity $K(x^*_{2^n} \mid n) = O(1)$ for the Hamming-weight worst element. -/
theorem prefixComplexityGivenNat_worstElem_hammingWeight_le :
    ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n →
      prefixComplexityGivenNat
        (worstElem hammingWeight (wordsOfLength n) (wordsOfLength_ne_nil n)) n ≤ c := by
  obtain ⟨A, hA⟩ := wordsOfLength_complexityGivenNat_le
  obtain ⟨B, hB⟩ := funComplexity_hammingWeight_le
  obtain ⟨c, hc⟩ :=
    prefixComplexityGivenNat_worstElem_bounded_of_simple Primrec.nat_le.computablePred
  exact ⟨2 * A + B + c, fun n _ ↦ hc A B wordsOfLength (fun _ ↦ hammingWeight) wordsOfLength_ne_nil
    (fun _ ↦ computable_hammingWeight) hA (fun _ ↦ hB) n⟩

end HammingWeightExample

end Papers.arxiv_2210_02564

end
