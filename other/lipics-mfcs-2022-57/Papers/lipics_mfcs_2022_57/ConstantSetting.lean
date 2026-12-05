module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lane A. Hemaspaandra, Mandar Juvekar, Arian
   Nadjimzadah, and Patrick A. Phillips, "Gaps, Ambiguity, and Establishing Complexity-Class
   Containments via Iterative Constant-Setting", lipics-mfcs-2022-57, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.57. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_57.Counting
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Iterative Constant-Setting and General Metatheorems

This module formalizes the iterative constant-setting machinery and general metatheorems of
Section 4 of Hemaspaandra, Juvekar, Nadjimzadah, and Phillips, *"Gaps, Ambiguity, and Establishing
Complexity-Class Containments via Iterative Constant-Setting"* (MFCS 2022).

## Main results

* `Papers.lipics_mfcs_2022_57.RC_of_iterated_size_bound`: general deterministic iterative
  constant-setting engine reducing `UP_{≤ j} ⊆ RC_T` to a unary polytime bound on the sizes
  of the iteratively constructed target elements `a_1, ..., a_{j(|x|)} ∈ S ⊆ T`.
* `Papers.lipics_mfcs_2022_57.UPleConst_subset_RC`: Theorem 4.3 (`UP_{≤ k} ⊆ RC_T` for
  infinite `T ⊆ ℕ⁺`).
* `Papers.lipics_mfcs_2022_57.UPleBigOConst_subset_RC`,
  `Papers.lipics_mfcs_2022_57.UPleBigOConst_subset_RC_primes`: Corollaries 4.4 and 4.5.
* `Papers.lipics_mfcs_2022_57.theorem_4_7`: Theorem 4.7 (sub-homogeneous metatheorem).
* `Papers.lipics_mfcs_2022_57.theorem_4_12_integer_scaling_does_not_imply_superadditive`:
  explicit counterexample showing integer scaling `∀ c ∈ ℕ⁺, c * F(t) ≤ F(c * t)` alone does
  not imply superadditivity `F(a) + F(b) ≤ F(a + b)` on `t ≥ n₀`.
* `Papers.lipics_mfcs_2022_57.theorem_4_12`: Theorem 4.12 under superadditivity on
  `t ≥ n₀`.
* `Papers.lipics_mfcs_2022_57.theorem_4_12_of_real_scaling`: Theorem 4.12 under real scaling
  `∀ c ≥ 1, c * F(t) ≤ F(c * t)`.
-/

public section

namespace Papers.lipics_mfcs_2022_57

open Cslib.Complexity Turing.MultiTapeTM

private lemma list_sum_map_range (k : ℕ) (f : ℕ → ℕ) :
    ((List.range k).map f).sum = ∑ ℓ ∈ Finset.range k, f ℓ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma sum_range_shift (k : ℕ) (f : ℕ → ℕ) :
    ∑ ℓ ∈ Finset.range k, f (ℓ + 1) = ∑ ℓ ∈ Finset.Icc 1 k, f ℓ := by
  refine Finset.sum_bij (fun ℓ _ => ℓ + 1) (fun ℓ hℓ => ?_)
    (fun _ _ _ _ h => Nat.succ.inj h) (fun ℓ hℓ => ?_) (fun _ _ => rfl)
  · rw [Finset.mem_range] at hℓ
    exact Finset.mem_Icc.2 ⟨Nat.succ_pos _, hℓ⟩
  · rw [Finset.mem_Icc] at hℓ
    exact ⟨ℓ - 1, Finset.mem_range.2 (by omega), by omega⟩

private lemma sum_range_succ_eq_zero_add_Icc (k : ℕ) (f : ℕ → ℕ) :
    ∑ ℓ ∈ Finset.range (k + 1), f ℓ = f 0 + ∑ ℓ ∈ Finset.Icc 1 k, f ℓ := by
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _)]
  have heq : Finset.Ico 1 k.succ = Finset.Icc 1 k := by
    ext ℓ
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [heq]

/-- Smallest element of `S` that is at least `b`. -/
noncomputable def nextInSet (S : Set ℕ) (b : ℕ) : ℕ :=
  sInf {a ∈ S | b ≤ a}

private lemma nextInSet_spec {S : Set ℕ} (hS : S.Infinite) (b : ℕ) :
    nextInSet S b ∈ S ∧ b ≤ nextInSet S b ∧ ∀ m ∈ S, b ≤ m → nextInSet S b ≤ m := by
  have hne : {a ∈ S | b ≤ a}.Nonempty := by
    obtain ⟨m, hmS, hbm⟩ := hS.exists_gt b
    exact ⟨m, hmS, hbm.le⟩
  have hmem : nextInSet S b ∈ {a ∈ S | b ≤ a} := Nat.sInf_mem hne
  exact ⟨hmem.1, hmem.2, fun m hmS hbm => Nat.sInf_le ⟨hmS, hbm⟩⟩

/-- Canonical iterative constant sequence `(c_n, b_n, a_n)` starting with `c_1 = a_1 = s₁`:
returns `(c_n, b_n, a_n)` for `n ≥ 1`, and `(0, 0, 0)` for `n = 0`. -/
noncomputable def iterConstTriple (S : Set ℕ) (s₁ : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 0, 0)
  | n + 1 =>
    if n = 0 then (s₁, 0, s₁)
    else
      let b := ∑ ℓ ∈ (Finset.Icc 1 n).attach,
        (iterConstTriple S s₁ ℓ.1).1 * (n + 1).choose ℓ.1
      let a := nextInSet S b
      (a - b, b, a)
termination_by n => n
decreasing_by
  have hmem := ℓ.2
  rw [Finset.mem_Icc] at hmem
  omega

lemma iterConstTriple_one (S : Set ℕ) (s₁ : ℕ) :
    iterConstTriple S s₁ 1 = (s₁, 0, s₁) := by
  rw [iterConstTriple]
  simp

lemma iterConstTriple_succ_of_pos (S : Set ℕ) (s₁ : ℕ) {n : ℕ} (hn : 0 < n) :
    iterConstTriple S s₁ (n + 1) =
      (nextInSet S (∑ ℓ ∈ Finset.Icc 1 n, (iterConstTriple S s₁ ℓ).1 * (n + 1).choose ℓ) -
        (∑ ℓ ∈ Finset.Icc 1 n, (iterConstTriple S s₁ ℓ).1 * (n + 1).choose ℓ),
       ∑ ℓ ∈ Finset.Icc 1 n, (iterConstTriple S s₁ ℓ).1 * (n + 1).choose ℓ,
       nextInSet S (∑ ℓ ∈ Finset.Icc 1 n, (iterConstTriple S s₁ ℓ).1 * (n + 1).choose ℓ)) := by
  rw [iterConstTriple]
  simp only [hn.ne', ↓reduceIte]
  have hsum :
      (∑ ℓ ∈ (Finset.Icc 1 n).attach, (iterConstTriple S s₁ ℓ.1).1 * (n + 1).choose ℓ.1) =
      ∑ ℓ ∈ Finset.Icc 1 n, (iterConstTriple S s₁ ℓ).1 * (n + 1).choose ℓ :=
    Finset.sum_attach (Finset.Icc 1 n) (fun ℓ => (iterConstTriple S s₁ ℓ).1 * (n + 1).choose ℓ)
  rw [hsum]

lemma iterConstTriple_spec {S : Set ℕ} (hS : S.Infinite) {s₁ : ℕ} (hs₁ : s₁ ∈ S) :
    ∀ n : ℕ, 1 ≤ n →
      (iterConstTriple S s₁ n).2.2 ∈ S ∧
      (iterConstTriple S s₁ n).2.1 ≤ (iterConstTriple S s₁ n).2.2 ∧
      (iterConstTriple S s₁ n).1 + (iterConstTriple S s₁ n).2.1 = (iterConstTriple S s₁ n).2.2 ∧
      (2 ≤ n →
        (iterConstTriple S s₁ n).2.1 =
          ∑ ℓ ∈ Finset.Icc 1 (n - 1), (iterConstTriple S s₁ ℓ).1 * n.choose ℓ) ∧
      (∑ ℓ ∈ Finset.Icc 1 n, (iterConstTriple S s₁ ℓ).1 * n.choose ℓ) =
        (iterConstTriple S s₁ n).2.2 := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [iterConstTriple_one, hs₁]
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      set b := ∑ ℓ ∈ Finset.Icc 1 n, (iterConstTriple S s₁ ℓ).1 * (n + 1).choose ℓ
      obtain ⟨haS, hba, _⟩ := nextInSet_spec hS b
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [iterConstTriple_succ_of_pos S s₁ hpos]; exact haS
      · rw [iterConstTriple_succ_of_pos S s₁ hpos]; exact hba
      · rw [iterConstTriple_succ_of_pos S s₁ hpos]; exact Nat.sub_add_cancel hba
      · intro _; rw [iterConstTriple_succ_of_pos S s₁ hpos]; simp
      · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
        simp only [Nat.choose_self, mul_one]
        rw [iterConstTriple_succ_of_pos S s₁ hpos]
        dsimp only [b] at hba ⊢
        omega

private def findNextEnum (enum : ℕ → List ℕ) (cap b : ℕ) : ℕ :=
  (enum cap).foldl
    (fun best m => if decide (b ≤ m) && decide (m < best) then m else best)
    (2 ^ cap)

private lemma findNextEnum_eq_nextInSet {S : Set ℕ} (enum : ℕ → List ℕ)
    (henum : ∀ n m, m ∈ enum n ↔ m ∈ S ∧ m.size ≤ n) (hS : S.Infinite)
    {cap b : ℕ} (hbound : (nextInSet S b).size ≤ cap) :
    findNextEnum enum cap b = nextInSet S b := by
  obtain ⟨haS, hba, hmin⟩ := nextInSet_spec hS b
  set a := nextInSet S b
  have ha_lt_pow : a < 2 ^ cap :=
    (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide) hbound)
  have hmem_enum : a ∈ enum cap := (henum cap a).2 ⟨haS, hbound⟩
  let step : ℕ → ℕ → ℕ :=
    fun best m => if decide (b ≤ m) && decide (m < best) then m else best
  have hinv : ∀ l : List ℕ, ∀ init : ℕ, (∀ m ∈ l, m ∈ enum cap) →
      a ≤ init → (a ≤ l.foldl step init) ∧ (a ∈ l → l.foldl step init ≤ a) := by
    intro l
    induction l with
    | nil =>
      intro init _ hinit
      exact ⟨hinit, fun hm => by simp at hm⟩
    | cons m l ih =>
      intro init hl_mem hinit
      have hm_enum : m ∈ enum cap := hl_mem m (List.mem_cons_self ..)
      have hmS : m ∈ S := ((henum cap m).1 hm_enum).1
      have hstep_ge : a ≤ step init m := by
        dsimp [step]
        split_ifs with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact hmin m hmS hc.1
        · exact hinit
      have htail := ih (step init m) (fun x hx => hl_mem x (List.mem_cons_of_mem _ hx)) hstep_ge
      constructor
      · rw [List.foldl_cons]
        exact htail.1
      · intro ha_cons
        rw [List.foldl_cons]
        rcases List.mem_cons.1 ha_cons with rfl | ha_l
        · have hstep_le : step init a ≤ a := by
            dsimp [step]
            split_ifs with hc
            · exact le_rfl
            · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at hc
              exact hc hba
          have hfold_le : ∀ (l' : List ℕ) (x : ℕ), l'.foldl step x ≤ x := by
            intro l'
            induction l' with
            | nil => intro x; exact le_rfl
            | cons u l' ih' =>
              intro x
              rw [List.foldl_cons]
              refine (ih' _).trans ?_
              dsimp [step]
              split_ifs with hc
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                exact hc.2.le
              · exact le_rfl
          exact (hfold_le l (step init a)).trans hstep_le
        · exact htail.2 ha_l
  have hfin := hinv (enum cap) (2 ^ cap) (fun _ hm => hm) ha_lt_pow.le
  exact le_antisymm (hfin.2 hmem_enum) hfin.1

private def bnOfList (cs : List ℕ) : ℕ :=
  ((List.range cs.length).map fun ℓ => cs.getD ℓ 0 * (cs.length + 1).choose (ℓ + 1)).sum

private def iterStepEnum (enum : ℕ → List ℕ) (cap s₁ : ℕ) (cs : List ℕ) : List ℕ :=
  if cs.isEmpty then [s₁]
  else
    let bn := bnOfList cs
    cs ++ [findNextEnum enum cap bn - bn]

private lemma computableInPolyTime_findNextEnum {enum : ℕ → List ℕ}
    (henum : ComputableInPolyTime enum encUnary (encList encNat)) :
    ComputableInPolyTime (fun p : ℕ × ℕ => findNextEnum enum p.1 p.2)
      (encPair encUnary encNat) encNat := by
  let step : (ℕ × ℕ) → ℕ → ℕ → ℕ :=
    fun p best m => if decide (p.2 ≤ m) && decide (m < best) then m else best
  have hstep : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => step q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encNat) encNat) encNat) encNat := by
    have hq1 := ComputableInPolyTime.fst (encPair (encPair encUnary encNat) encNat) encNat
    have hp := (ComputableInPolyTime.fst (encPair encUnary encNat) encNat).comp hq1
    have hp2 := (ComputableInPolyTime.snd encUnary encNat).comp hp
    have hbest := (ComputableInPolyTime.snd (encPair encUnary encNat) encNat).comp hq1
    have hm := ComputableInPolyTime.snd (encPair (encPair encUnary encNat) encNat) encNat
    have hle : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => decide (q.1.1.2 ≤ q.2))
        _ encBool :=
      ComputableInPolyTime.binary_le.comp (hp2.prod hm)
    have hlt : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => decide (q.2 < q.1.2))
        _ encBool :=
      ComputableInPolyTime.binary_lt' hm hbest
    exact (ComputableInPolyTime.bool_and.comp (hle.prod hlt)).ite hm hbest
  have hlist : ComputableInPolyTime (fun p : ℕ × ℕ => enum p.1)
      (encPair encUnary encNat) (encList encNat) :=
    henum.comp (ComputableInPolyTime.fst encUnary encNat)
  have hinit : ComputableInPolyTime (fun p : ℕ × ℕ => (2 : ℕ) ^ p.1)
      (encPair encUnary encNat) encNat :=
    ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.fst encUnary encNat)
  have hbound : PolyBounded (fun p : ℕ × ℕ => (encPair encUnary encNat p).length)
      (fun p : ℕ × ℕ => p.1 + 1) :=
    PolyBounded.of_forall_le 1 1 fun p => by
      simp [encUnary_apply]
      omega
  refine ComputableInPolyTime.foldlWith (encA := encNat) (encB := encNat)
    (encL := encList encNat) (encP := encPair encUnary encNat)
    (par := id) (list := fun p => enum p.1) (init := fun p => 2 ^ p.1) (step := step)
    ComputableInPolyTime.id' hlist hinit hstep hbound (fun p i _ => ?_)
  have hfold_le : ∀ (l : List ℕ) (x : ℕ), l.foldl (step p) x ≤ x := by
    intro l
    induction l with
    | nil => intro x; exact le_rfl
    | cons u l ih =>
      intro x
      rw [List.foldl_cons]
      refine (ih _).trans ?_
      dsimp [step]
      split_ifs with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc.2.le
      · exact le_rfl
  have hle := hfold_le ((enum p.1).take i) (2 ^ p.1)
  have hsize : (((enum p.1).take i).foldl (step p) (2 ^ p.1)).size ≤ (2 ^ p.1).size :=
    Nat.size_le_size hle
  have hpow_size : (2 ^ p.1).size ≤ p.1 + 1 :=
    Nat.size_le.2 (by rw [Nat.pow_succ]; linarith [Nat.one_le_pow p.1 2 (by decide)])
  change (encNat (List.foldl (step p) (2 ^ p.1) ((enum p.1).take i))).length ≤ p.1 + 1
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact hsize.trans hpow_size

private lemma computableInPolyTime_bnOfList :
    ComputableInPolyTime bnOfList (encList encNat) encNat := by
  have hlen : ComputableInPolyTime (fun cs : List ℕ => cs.length) (encList encNat) encUnary :=
    ComputableInPolyTime.length_list encNat
  have hrange : ComputableInPolyTime (fun cs : List ℕ => List.range cs.length)
      (encList encNat) (encList encUnary) :=
    ComputableInPolyTime.range.comp hlen
  have hterm : ComputableInPolyTime
      (fun u : List ℕ × ℕ => u.1.getD u.2 0 * (u.1.length + 1).choose (u.2 + 1))
      (encPair (encList encNat) encUnary) encNat := by
    have hu1 := ComputableInPolyTime.fst (encList encNat) encUnary
    have hu2 := ComputableInPolyTime.snd (encList encNat) encUnary
    have hget := ComputableInPolyTime.listGetDWithInput hu1 hu2 0
    have hn := ComputableInPolyTime.unary_add.comp
      ((hlen.comp hu1).prod (ComputableInPolyTime.const 1))
    have hℓ := ComputableInPolyTime.unary_add.comp (hu2.prod (ComputableInPolyTime.const 1))
    exact ComputableInPolyTime.binary_mul' hget (ComputableInPolyTime.binary_choose' hn hℓ)
  exact ComputableInPolyTime.binary_sum.comp
    (ComputableInPolyTime.mapWith hterm ComputableInPolyTime.id' hrange)

private lemma computableInPolyTime_iterStepNext {enum : ℕ → List ℕ}
    (henum : ComputableInPolyTime enum encUnary (encList encNat)) :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List ℕ =>
        q.2 ++ [findNextEnum enum q.1.1 (bnOfList q.2) - bnOfList q.2])
      (encPair (encPair encUnary encNat) (encList encNat)) (encList encNat) := by
  have hpar := ComputableInPolyTime.fst (encPair encUnary encNat) (encList encNat)
  have hcap := (ComputableInPolyTime.fst encUnary encNat).comp hpar
  have hcs := ComputableInPolyTime.snd (encPair encUnary encNat) (encList encNat)
  have hbn : ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ => bnOfList q.2)
      (encPair (encPair encUnary encNat) (encList encNat)) encNat :=
    computableInPolyTime_bnOfList.comp hcs
  have han : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List ℕ => findNextEnum enum q.1.1 (bnOfList q.2))
      (encPair (encPair encUnary encNat) (encList encNat)) encNat :=
    (computableInPolyTime_findNextEnum henum).comp (hcap.prod hbn)
  have hcn : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List ℕ => findNextEnum enum q.1.1 (bnOfList q.2) - bnOfList q.2)
      (encPair (encPair encUnary encNat) (encList encNat)) encNat :=
    ComputableInPolyTime.binary_sub' han hbn
  have hnil : ComputableInPolyTime (fun _ : (ℕ × ℕ) × List ℕ => ([] : List ℕ))
      (encPair (encPair encUnary encNat) (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.const []
  exact (ComputableInPolyTime.listAppend encNat).comp
    (hcs.prod ((ComputableInPolyTime.cons encNat).comp (hcn.prod hnil)))

private lemma computableInPolyTime_iterStepEnum {enum : ℕ → List ℕ}
    (henum : ComputableInPolyTime enum encUnary (encList encNat)) :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List ℕ => iterStepEnum enum q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encNat) (encList encNat)) (encList encNat) := by
  have heq :
      (fun q : (ℕ × ℕ) × List ℕ => iterStepEnum enum q.1.1 q.1.2 q.2) =
      (fun q : (ℕ × ℕ) × List ℕ =>
        if q.2.isEmpty then [q.1.2]
        else q.2 ++ [findNextEnum enum q.1.1 (bnOfList q.2) - bnOfList q.2]) := by
    funext q
    rfl
  rw [heq]
  have hpar := ComputableInPolyTime.fst (encPair encUnary encNat) (encList encNat)
  have hs₁ := (ComputableInPolyTime.snd encUnary encNat).comp hpar
  have hcs := ComputableInPolyTime.snd (encPair encUnary encNat) (encList encNat)
  have hempty : ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ => q.2.isEmpty)
      (encPair (encPair encUnary encNat) (encList encNat)) encBool :=
    (ComputableInPolyTime.listIsEmpty' encNat).comp hcs
  have hnil : ComputableInPolyTime (fun _ : (ℕ × ℕ) × List ℕ => ([] : List ℕ))
      (encPair (encPair encUnary encNat) (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.const []
  have hbase : ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ => [q.1.2])
      (encPair (encPair encUnary encNat) (encList encNat)) (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp (hs₁.prod hnil)
  exact ComputableInPolyTime.ite' hempty hbase (computableInPolyTime_iterStepNext henum)

/-- General deterministic iterative constant-setting containment engine:
if `L ∈ UP_{≤ j}` (with `j` unary polytime and positive), `S ⊆ T` is P-printable and infinite,
`s₁ ∈ S`, and the canonical iterative constants `(a_ℓ)_{1 ≤ ℓ ≤ j(n)}` have binary lengths
bounded by a unary polytime function `B(n)`, then `L ∈ RC_T`. -/
theorem RC_of_iterated_size_bound {α : Type} {enc : α ↪ List Bool}
    {L : Set α} {T S : Set ℕ} {j B : ℕ → ℕ} {s₁ : ℕ}
    (hL : L ∈ UPle enc j)
    (hj_poly : ComputableInPolyTime j encUnary encUnary)
    (hST : S ⊆ T) (hS_print : PPrintable S) (hS_inf : S.Infinite) (hs₁ : s₁ ∈ S)
    (hB_poly : ComputableInPolyTime B encUnary encUnary)
    (hsize : ∀ n, ∀ ℓ ∈ Finset.Icc 1 (j n),
      (iterConstTriple S s₁ ℓ).2.2.size ≤ B n) :
    L ∈ RC enc T := by
  obtain ⟨g, hg_sharp, hg_spec⟩ := hL
  obtain ⟨_, enum, henum_poly, henum_spec⟩ := hS_print
  have htrace : ∀ cap k, (∀ ℓ ∈ Finset.Icc 1 k, (iterConstTriple S s₁ ℓ).2.2.size ≤ cap) →
      (iterStepEnum enum cap s₁)^[k] [] =
        (List.range k).map (fun r => (iterConstTriple S s₁ (r + 1)).1) := by
    intro cap k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_prev : ∀ ℓ ∈ Finset.Icc 1 k, (iterConstTriple S s₁ ℓ).2.2.size ≤ cap :=
        fun ℓ hℓ => hk ℓ (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hℓ).1,
          (Finset.mem_Icc.1 hℓ).2.trans (Nat.le_succ k)⟩)
      rw [Function.iterate_succ_apply', ih hk_prev]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [iterStepEnum, iterConstTriple_one]
      · have hpos : 0 < k := Nat.pos_of_ne_zero hk0
        have hne : ((List.range k).map (fun r => (iterConstTriple S s₁ (r + 1)).1)).isEmpty =
            false := by
          simp [hk0]
        dsimp [iterStepEnum]
        rw [hne]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hbn_eq :
            bnOfList ((List.range k).map fun r => (iterConstTriple S s₁ (r + 1)).1) =
              ∑ ℓ ∈ Finset.Icc 1 k, (iterConstTriple S s₁ ℓ).1 * (k + 1).choose ℓ := by
          dsimp [bnOfList]
          simp only [List.length_map, List.length_range]
          have hcongr : (List.range k).map (fun ℓ =>
              ((List.range k).map fun r => (iterConstTriple S s₁ (r + 1)).1).getD ℓ 0 *
                (k + 1).choose (ℓ + 1)) =
              (List.range k).map (fun ℓ =>
                (iterConstTriple S s₁ (ℓ + 1)).1 * (k + 1).choose (ℓ + 1)) := by
            refine List.map_congr_left fun ℓ hℓ => ?_
            have hℓ_lt : ℓ < k := List.mem_range.1 hℓ
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hℓ_lt]),
              Option.getD_some]
            simp
          rw [hcongr, list_sum_map_range]
          exact sum_range_shift k (fun ℓ => (iterConstTriple S s₁ ℓ).1 * (k + 1).choose ℓ)
        rw [hbn_eq]
        set bn := ∑ ℓ ∈ Finset.Icc 1 k, (iterConstTriple S s₁ ℓ).1 * (k + 1).choose ℓ
        have hk_size : (nextInSet S bn).size ≤ cap := by
          have hmem := hk (k + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
          rwa [iterConstTriple_succ_of_pos S s₁ hpos] at hmem
        rw [findNextEnum_eq_nextInSet enum henum_spec hS_inf hk_size]
        rw [List.range_succ, List.map_append, List.map_singleton,
          iterConstTriple_succ_of_pos S s₁ hpos]
  let j_in : α → ℕ := fun x => j (enc x).length
  let B_in : α → ℕ := fun x => B (enc x).length
  have hj_in : ComputableInPolyTime j_in enc encUnary :=
    hj_poly.comp (ComputableInPolyTime.encoding_length enc)
  have hB_in : ComputableInPolyTime B_in enc encUnary :=
    hB_poly.comp (ComputableInPolyTime.encoding_length enc)
  have hpar : ComputableInPolyTime (fun x : α => (B_in x, s₁)) enc (encPair encUnary encNat) :=
    hB_in.prod (ComputableInPolyTime.const s₁)
  let bound : α → ℕ := fun x => j_in x * (2 * B_in x + 1)
  have hj_pb : PolyBounded (fun x => (enc x).length) j_in := by
    simpa [encUnary_apply] using hj_in.polyBounded_length
  have hB_pb : PolyBounded (fun x => (enc x).length) B_in := by
    simpa [encUnary_apply] using hB_in.polyBounded_length
  have hbound : PolyBounded (fun x => (enc x).length) bound :=
    hj_pb.mul ((PolyBounded.const 2 |>.mul hB_pb).add (.const 1))
  have hseq_poly : ComputableInPolyTime
      (fun x : α => (iterStepEnum enum (B_in x) s₁)^[j_in x] [])
      enc (encList encNat) := by
    refine ComputableInPolyTime.iterateWith (par := fun x => (B_in x, s₁))
      (count := j_in) (init := fun _ => [])
      (step := fun p cs => iterStepEnum enum p.1 p.2 cs)
      hpar hj_in (ComputableInPolyTime.const [])
      (computableInPolyTime_iterStepEnum henum_poly) hbound (fun x i hi => ?_)
    have hi_bound : ∀ ℓ ∈ Finset.Icc 1 i, (iterConstTriple S s₁ ℓ).2.2.size ≤ B_in x :=
      fun ℓ hℓ => hsize (enc x).length ℓ (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hℓ).1,
        (Finset.mem_Icc.1 hℓ).2.trans hi⟩)
    rw [htrace (B_in x) i hi_bound, length_encList]
    have hsum_le : (((List.range i).map fun r => (iterConstTriple S s₁ (r + 1)).1).map
        fun c => 2 * (encNat c).length + 1).sum ≤ i * (2 * B_in x + 1) := by
      have hlen_map : (((List.range i).map fun r => (iterConstTriple S s₁ (r + 1)).1).map
          fun c => 2 * (encNat c).length + 1).length = i := by simp
      refine (List.sum_le_length_nsmul _ (2 * B_in x + 1) fun z hz => ?_).trans
        (by rw [hlen_map, smul_eq_mul])
      rcases List.mem_map.1 hz with ⟨c, hc, rfl⟩
      rcases List.mem_map.1 hc with ⟨r, hr, rfl⟩
      have hr_lt : r < i := List.mem_range.1 hr
      have hspec := iterConstTriple_spec hS_inf hs₁ (r + 1) (by omega)
      have hc_le_a : (iterConstTriple S s₁ (r + 1)).1 ≤ (iterConstTriple S s₁ (r + 1)).2.2 := by
        omega
      have hc_size : (iterConstTriple S s₁ (r + 1)).1.size ≤ B_in x :=
        (Nat.size_le_size hc_le_a).trans (hi_bound (r + 1) (Finset.mem_Icc.2 ⟨by omega, hr_lt⟩))
      simp only [encNat_apply, Nat.size_eq_bits_len] at hc_size ⊢
      omega
    exact hsum_le.trans (Nat.mul_le_mul_right _ hi)
  let coeff : α × ℕ → ℕ := fun p =>
    ((iterStepEnum enum (B_in p.1) s₁)^[j_in p.1] []).getD (p.2 - 1) 0
  have hcoeff_poly : ComputableInPolyTime coeff (encPair enc encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput
      (hseq_poly.comp (ComputableInPolyTime.fst enc encUnary))
      (ComputableInPolyTime.unary_sub.comp
        ((ComputableInPolyTime.snd enc encUnary).prod (ComputableInPolyTime.const 1)))
      0
  have hcoeff_sharp : coeff ∈ SharpP (encPair enc encUnary) :=
    mem_SharpP_of_polyTime hcoeff_poly
  let ch : α × ℕ → ℕ := fun p => if 1 ≤ p.2 ∧ p.2 ≤ j_in p.1 then (g p.1).choose p.2 else 0
  have hch_sharp : ch ∈ SharpP (encPair enc encUnary) :=
    sharpP_choose_mem hg_sharp hj_in
  let prod : α × ℕ → ℕ := fun p => coeff p * ch p
  have hprod_sharp : prod ∈ SharpP (encPair enc encUnary) :=
    SharpP.mul_mem hcoeff_sharp hch_sharp
  let H : α → ℕ := fun a => ∑ ℓ ∈ Finset.range (j_in a + 1), prod (a, ℓ)
  have hH_sharp : H ∈ SharpP enc :=
    sharpP_sum_range_mem hprod_sharp
      (ComputableInPolyTime.unary_add.comp (hj_in.prod (ComputableInPolyTime.const 1)))
  refine ⟨H, hH_sharp, fun x => ?_⟩
  have hcoeff_eq : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ j_in x → coeff (x, ℓ) = (iterConstTriple S s₁ ℓ).1 := by
    intro ℓ hℓ1 hℓj
    dsimp [coeff]
    rw [htrace (B_in x) (j_in x) (hsize (enc x).length)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
    simp [show ℓ - 1 + 1 = ℓ by omega]
  have hsum_Icc : H x = ∑ ℓ ∈ Finset.Icc 1 (j_in x), coeff (x, ℓ) * ch (x, ℓ) := by
    dsimp [H, prod]
    rw [sum_range_succ_eq_zero_add_Icc]
    have h0 : coeff (x, 0) * ch (x, 0) = 0 := by simp [ch]
    rw [h0, zero_add]
  constructor
  · intro hx
    have hg0 : g x = 0 := (hg_spec x).1 hx
    rw [hsum_Icc]
    refine Finset.sum_eq_zero fun ℓ hℓ => ?_
    simp only [ch]
    have hℓ_pos : 1 ≤ ℓ := (Finset.mem_Icc.1 hℓ).1
    split_ifs with hc
    · rw [hg0, Nat.choose_eq_zero_of_lt hℓ_pos, mul_zero]
    · rw [mul_zero]
  · intro hx
    obtain ⟨hg1, hgj⟩ := (hg_spec x).2 hx
    have hgj' : g x ≤ j_in x := hgj
    rw [hsum_Icc]
    have hvanish : ∑ ℓ ∈ Finset.Icc 1 (j_in x), coeff (x, ℓ) * ch (x, ℓ) =
        ∑ ℓ ∈ Finset.Icc 1 (g x), (iterConstTriple S s₁ ℓ).1 * (g x).choose ℓ := by
      have hsplit : Finset.Icc 1 (j_in x) = Finset.Icc 1 (g x) ∪ Finset.Icc (g x + 1) (j_in x) := by
        ext ℓ
        simp only [Finset.mem_union, Finset.mem_Icc]
        omega
      have hdisj : Disjoint (Finset.Icc 1 (g x)) (Finset.Icc (g x + 1) (j_in x)) := by
        rw [Finset.disjoint_left]
        intro ℓ h1 h2
        simp only [Finset.mem_Icc] at h1 h2
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have hzero : ∑ ℓ ∈ Finset.Icc (g x + 1) (j_in x), coeff (x, ℓ) * ch (x, ℓ) = 0 := by
        refine Finset.sum_eq_zero fun ℓ hℓ => ?_
        simp only [Finset.mem_Icc] at hℓ
        simp only [ch]
        split_ifs with hc
        · rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
        · rw [mul_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      simp only [Finset.mem_Icc] at hℓ
      have hℓj : ℓ ≤ j_in x := hℓ.2.trans hgj'
      rw [hcoeff_eq ℓ hℓ.1 hℓj]
      simp [ch, hℓ.1, hℓj]
    rw [hvanish, (iterConstTriple_spec hS_inf hs₁ (g x) hg1).2.2.2.2]
    exact hST (iterConstTriple_spec hS_inf hs₁ (g x) hg1).1

/-! ### Constant-Ambiguity Containment (Theorem 4.3, Corollaries 4.4–4.5) -/

/-- **Theorem 4.3**: For each infinite set `T ⊆ ℕ⁺` and each natural `k ≥ 1`, `UP_{≤ k} ⊆ RC_T`. -/
theorem UPleConst_subset_RC {α : Type} {enc : α ↪ List Bool}
    {T : Set ℕ} (_hT_pos : ∀ m ∈ T, 0 < m) (hT_inf : T.Infinite) {k : ℕ} (_hk : 1 ≤ k) :
    UPleConst enc k ⊆ RC enc T := by
  intro L hL
  rw [mem_UPleConst_iff] at hL
  obtain ⟨g, hg_sharp, hg_spec⟩ := hL
  obtain ⟨s₁, hs₁⟩ := hT_inf.nonempty
  let cList : List ℕ := (List.range k).map fun r => (iterConstTriple T s₁ (r + 1)).1
  let coeff : α × ℕ → ℕ := fun p => cList.getD (p.2 - 1) 0
  have hcoeff_poly : ComputableInPolyTime coeff (encPair enc encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.const cList)
      (ComputableInPolyTime.unary_sub.comp
        ((ComputableInPolyTime.snd enc encUnary).prod (ComputableInPolyTime.const 1)))
      0
  let ch : α × ℕ → ℕ := fun p => if 1 ≤ p.2 ∧ p.2 ≤ k then (g p.1).choose p.2 else 0
  have hch_sharp : ch ∈ SharpP (encPair enc encUnary) :=
    sharpP_choose_mem hg_sharp (ComputableInPolyTime.const k)
  let prod : α × ℕ → ℕ := fun p => coeff p * ch p
  have hprod_sharp : prod ∈ SharpP (encPair enc encUnary) :=
    SharpP.mul_mem (mem_SharpP_of_polyTime hcoeff_poly) hch_sharp
  let H : α → ℕ := fun a => ∑ ℓ ∈ Finset.range (k + 1), prod (a, ℓ)
  have hH_sharp : H ∈ SharpP enc :=
    sharpP_sum_range_mem hprod_sharp (ComputableInPolyTime.const (k + 1))
  refine ⟨H, hH_sharp, fun x => ?_⟩
  have hsum_Icc : H x = ∑ ℓ ∈ Finset.Icc 1 k, coeff (x, ℓ) * ch (x, ℓ) := by
    dsimp [H, prod]
    rw [sum_range_succ_eq_zero_add_Icc]
    have h0 : coeff (x, 0) * ch (x, 0) = 0 := by simp [ch]
    rw [h0, zero_add]
  constructor
  · intro hx
    have hg0 : g x = 0 := (hg_spec x).1 hx
    rw [hsum_Icc]
    refine Finset.sum_eq_zero fun ℓ hℓ => ?_
    simp only [ch]
    have hℓ_pos : 1 ≤ ℓ := (Finset.mem_Icc.1 hℓ).1
    split_ifs with hc
    · rw [hg0, Nat.choose_eq_zero_of_lt hℓ_pos, mul_zero]
    · rw [mul_zero]
  · intro hx
    obtain ⟨hg1, hgk⟩ := (hg_spec x).2 hx
    rw [hsum_Icc]
    have hsplit : Finset.Icc 1 k = Finset.Icc 1 (g x) ∪ Finset.Icc (g x + 1) k := by
      ext ℓ; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (g x)) (Finset.Icc (g x + 1) k) := by
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ ℓ ∈ Finset.Icc (g x + 1) k, coeff (x, ℓ) * ch (x, ℓ) = 0 := by
      refine Finset.sum_eq_zero fun ℓ hℓ => ?_
      simp only [Finset.mem_Icc] at hℓ
      simp only [ch]
      split_ifs with hc
      · rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
      · rw [mul_zero]
    rw [hzero, add_zero]
    have hcong : ∑ ℓ ∈ Finset.Icc 1 (g x), coeff (x, ℓ) * ch (x, ℓ) =
        ∑ ℓ ∈ Finset.Icc 1 (g x), (iterConstTriple T s₁ ℓ).1 * (g x).choose ℓ := by
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      simp only [Finset.mem_Icc] at hℓ
      have hℓk : ℓ ≤ k := hℓ.2.trans hgk
      have hc_eq : coeff (x, ℓ) = (iterConstTriple T s₁ ℓ).1 := by
        dsimp [coeff, cList]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
        simp [show ℓ - 1 + 1 = ℓ by omega]
      rw [hc_eq]
      simp [ch, hℓ.1, hℓk]
    rw [hcong, (iterConstTriple_spec hT_inf hs₁ (g x) hg1).2.2.2.2]
    exact (iterConstTriple_spec hT_inf hs₁ (g x) hg1).1

/-- **Corollary 4.4**: For each infinite set `T ⊆ ℕ⁺`, `UP_{≤ O(1)} ⊆ RC_T`. -/
theorem UPleBigOConst_subset_RC {α : Type} {enc : α ↪ List Bool}
    {T : Set ℕ} (hT_pos : ∀ m ∈ T, 0 < m) (hT_inf : T.Infinite) :
    UPleBigOConst enc ⊆ RC enc T := by
  rw [UPleBigOConst_eq_iUnion]
  intro L hL
  simp only [Set.mem_iUnion] at hL
  rcases hL with ⟨k, hk, hLk⟩
  exact UPleConst_subset_RC hT_pos hT_inf hk hLk

/-- **Corollary 4.5**: `UP_{≤ O(1)} ⊆ RC_{PRIMES}`. -/
theorem UPleBigOConst_subset_RC_primes {α : Type} {enc : α ↪ List Bool} :
    UPleBigOConst enc ⊆ RC enc PRIMES :=
  UPleBigOConst_subset_RC (fun _ hp => primes_pos hp) Nat.infinite_setOfPred_prime

/-! ### Combinatorial Gap Bounds for `iterConstTriple` -/

/-- Any `F`-nongappy set `S ⊆ ℕ⁺` is infinite. -/
lemma isNongappy_infinite {F : ℝ → ℝ} {S : Set ℕ} (hS : IsNongappy F S) : S.Infinite := by
  rcases hS with ⟨hne, _, hgap⟩
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨m₀, hm₀⟩ := hne
  have hex : ∀ d : ℕ, ∃ m ∈ S, m₀ + d ≤ m := by
    intro d
    induction d with
    | zero => exact ⟨m₀, hm₀, le_rfl⟩
    | succ d ih =>
      rcases ih with ⟨m, hmS, hmd⟩
      obtain ⟨m', hm'S, hmm', _⟩ := hgap m hmS
      exact ⟨m', hm'S, by omega⟩
  obtain ⟨m, hmS, hm⟩ := hex (N + 1)
  exact ⟨m, hmS, by omega⟩

/-- Existence of an element `s ∈ S` with `n₀ ≤ s.size`. -/
lemma exists_mem_size_ge {F : ℝ → ℝ} {S : Set ℕ} (hS : IsNongappy F S) (n₀ : ℕ) :
    ∃ s ∈ S, n₀ ≤ s.size := by
  obtain ⟨m, hmS, hm⟩ := (isNongappy_infinite hS).exists_gt (2 ^ n₀)
  exact ⟨m, hmS, le_of_lt (Nat.lt_size.2 hm.le)⟩

/-- Smallest element of `S` with binary length at least `n₀`. -/
@[expose] noncomputable def smallestAtLeastSize (S : Set ℕ) (n₀ : ℕ) : ℕ :=
  sInf {s ∈ S | n₀ ≤ s.size}

lemma smallestAtLeastSize_mem {F : ℝ → ℝ} {S : Set ℕ} (hS : IsNongappy F S) (n₀ : ℕ) :
    smallestAtLeastSize S n₀ ∈ S ∧ n₀ ≤ (smallestAtLeastSize S n₀).size := by
  have hne : {s ∈ S | n₀ ≤ s.size}.Nonempty := by
    obtain ⟨s, hs, hsz⟩ := exists_mem_size_ge hS n₀
    exact ⟨s, hs, hsz⟩
  exact Nat.sInf_mem hne

private lemma iterConstTriple_a_size_le_F_b_size {F : ℝ → ℝ} {S : Set ℕ} {n₀ : ℕ}
    (hS : IsNongappy F S)
    (hF_mono : ∀ t₁ t₂ : ℝ, (n₀ : ℝ) ≤ t₁ → t₁ ≤ t₂ → F t₁ ≤ F t₂)
    {s₁ : ℕ} (hs₁ : s₁ ∈ S) (hs₁_size : n₀ ≤ s₁.size) :
    ∀ n : ℕ, 2 ≤ n →
      (((iterConstTriple S s₁ n).2.2.size : ℝ) ≤ F ((iterConstTriple S s₁ n).2.1.size : ℝ)) ∧
      n₀ ≤ (iterConstTriple S s₁ n).2.1.size := by
  have hS_inf := isNongappy_infinite hS
  have hs₁_pos : 0 < s₁ := hS.2.1 s₁ hs₁
  intro n hn
  have hspec := iterConstTriple_spec hS_inf hs₁ n (by omega)
  set b := (iterConstTriple S s₁ n).2.1
  set a := (iterConstTriple S s₁ n).2.2
  have hb_eq := hspec.2.2.2.1 hn
  have hs₁_lt_b : s₁ < b := by
    have h1_mem : 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
    have hle : (iterConstTriple S s₁ 1).1 * n.choose 1 ≤ b := by
      rw [hb_eq]
      exact Finset.single_le_sum
        (fun ℓ _ => Nat.zero_le ((iterConstTriple S s₁ ℓ).1 * n.choose ℓ)) h1_mem
    rw [iterConstTriple_one, Nat.choose_one_right] at hle
    nlinarith
  have hn0_le_b : n₀ ≤ b.size := hs₁_size.trans (Nat.size_le_size hs₁_lt_b.le)
  have hb_eq_next : a = nextInSet S b := by
    cases n with
    | zero => omega
    | succ m =>
      have hm_pos : 0 < m := by omega
      dsimp only [a, b]
      rw [iterConstTriple_succ_of_pos S s₁ hm_pos]
  classical
  let below : Finset ℕ := (Finset.range b).filter (· ∈ S)
  have hbelow_ne : below.Nonempty := ⟨s₁, Finset.mem_filter.2 ⟨Finset.mem_range.2 hs₁_lt_b, hs₁⟩⟩
  set mStar := below.max' hbelow_ne
  have hmStar_mem : mStar ∈ below := Finset.max'_mem below hbelow_ne
  have hmStar_S : mStar ∈ S := (Finset.mem_filter.1 hmStar_mem).2
  have hmStar_lt_b : mStar < b := Finset.mem_range.1 (Finset.mem_filter.1 hmStar_mem).1
  have hs₁_le_mStar : s₁ ≤ mStar :=
    Finset.le_max' below s₁ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hs₁_lt_b, hs₁⟩)
  obtain ⟨m', hm'S, hmStar_lt_m', hm'_gap⟩ := hS.2.2 mStar hmStar_S
  have hb_le_m' : b ≤ m' := by
    by_contra hlt
    push Not at hlt
    have hm'_mem : m' ∈ below := Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, hm'S⟩
    have := Finset.le_max' below m' hm'_mem
    omega
  have ha_le_m' : a ≤ m' := by
    rw [hb_eq_next]
    exact (nextInSet_spec hS_inf b).2.2 m' hm'S hb_le_m'
  have ha_size_le_m' : (a.size : ℝ) ≤ m'.size := by
    exact_mod_cast Nat.size_le_size ha_le_m'
  have hmStar_size_ge : (n₀ : ℝ) ≤ mStar.size := by
    exact_mod_cast hs₁_size.trans (Nat.size_le_size hs₁_le_mStar)
  have hmStar_size_le : (mStar.size : ℝ) ≤ b.size := by
    exact_mod_cast Nat.size_le_size hmStar_lt_b.le
  exact ⟨ha_size_le_m'.trans (hm'_gap.trans (hF_mono _ _ hmStar_size_ge hmStar_size_le)), hn0_le_b⟩

private lemma iterConstTriple_b_size_le {F : ℝ → ℝ} {S : Set ℕ} (hS : IsNongappy F S)
    {s₁ : ℕ} (hs₁ : s₁ ∈ S) :
    ∀ n : ℕ, 2 ≤ n →
      (iterConstTriple S s₁ n).2.1.size ≤
        n + ((Finset.Icc 1 (n - 1)).sup fun k => (iterConstTriple S s₁ k).1.size) := by
  have hS_inf := isNongappy_infinite hS
  intro n hn
  have hspec := iterConstTriple_spec hS_inf hs₁ n (by omega)
  have hb_eq := hspec.2.2.2.1 hn
  set M := (Finset.Icc 1 (n - 1)).sup fun k => (iterConstTriple S s₁ k).1.size
  refine Nat.size_le.2 ?_
  rw [hb_eq]
  have hterm : ∀ k ∈ Finset.Icc 1 (n - 1),
      (iterConstTriple S s₁ k).1 * n.choose k ≤ 2 ^ M * n.choose k := by
    intro k hk
    have hc_lt : (iterConstTriple S s₁ k).1 < 2 ^ (iterConstTriple S s₁ k).1.size :=
      Nat.lt_size_self _
    have hsz : (iterConstTriple S s₁ k).1.size ≤ M :=
      Finset.le_sup (f := fun k => (iterConstTriple S s₁ k).1.size) hk
    have hc_le : (iterConstTriple S s₁ k).1 ≤ 2 ^ M :=
      hc_lt.le.trans (Nat.pow_le_pow_right (by decide) hsz)
    exact Nat.mul_le_mul_right _ hc_le
  have hsum_le : ∑ k ∈ Finset.Icc 1 (n - 1), (iterConstTriple S s₁ k).1 * n.choose k <
      ∑ k ∈ Finset.Icc 1 (n - 1), 2 ^ M * n.choose k := by
    refine Finset.sum_lt_sum hterm ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, ?_⟩
    have hc_lt : (iterConstTriple S s₁ 1).1 < 2 ^ (iterConstTriple S s₁ 1).1.size :=
      Nat.lt_size_self _
    have hsz : (iterConstTriple S s₁ 1).1.size ≤ M :=
      Finset.le_sup (f := fun k => (iterConstTriple S s₁ k).1.size)
        (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
    have hch_pos : 0 < n.choose 1 := by simp; omega
    exact Nat.mul_lt_mul_of_pos_right
      (hc_lt.trans_le (Nat.pow_le_pow_right (by decide) hsz)) hch_pos
  have hchoose_sum : ∑ k ∈ Finset.Icc 1 (n - 1), n.choose k ≤ 2 ^ n := by
    have hsub : Finset.Icc 1 (n - 1) ⊆ Finset.range (n + 1) := fun k hk => by
      simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
      omega
    exact (Finset.sum_le_sum_of_subset hsub).trans_eq (Nat.sum_range_choose n)
  calc ∑ k ∈ Finset.Icc 1 (n - 1), (iterConstTriple S s₁ k).1 * n.choose k
      < ∑ k ∈ Finset.Icc 1 (n - 1), 2 ^ M * n.choose k := hsum_le
    _ = 2 ^ M * ∑ k ∈ Finset.Icc 1 (n - 1), n.choose k := by rw [← Finset.mul_sum]
    _ ≤ 2 ^ M * 2 ^ n := Nat.mul_le_mul_left _ hchoose_sum
    _ = 2 ^ (n + M) := by rw [← Nat.pow_add, add_comm]

/-! ### Theorem 4.7: Sub-Homogeneous Iterative Constant-Setting Metatheorem -/

private lemma iterate_ge_add_two {F : ℝ → ℝ} {n₀ : ℕ}
    (hF_add : ∀ t : ℝ, (n₀ : ℝ) ≤ t → t + 2 ≤ F t)
    {t : ℝ} (ht : (n₀ : ℝ) ≤ t) :
    ∀ m : ℕ, t + 2 * m ≤ F^[m] t ∧ (n₀ : ℝ) ≤ F^[m] t := by
  intro m
  induction m with
  | zero => simp [ht]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hstep := hF_add (F^[m] t) ih.2
    push_cast
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

private lemma iterate_mono_steps {F : ℝ → ℝ} {n₀ : ℕ}
    (hF_add : ∀ t : ℝ, (n₀ : ℝ) ≤ t → t + 2 ≤ F t)
    {t : ℝ} (ht : (n₀ : ℝ) ≤ t) {a b : ℕ} (hab : a ≤ b) :
    F^[a] t ≤ F^[b] t := by
  induction hab with
  | refl => exact le_rfl
  | @step b hab ih =>
    rw [Function.iterate_succ_apply']
    have hge := (iterate_ge_add_two hF_add ht b).2
    exact ih.trans (by linarith [hF_add (F^[b] t) hge])

/-- **Theorem 4.7**: General sub-homogeneous metatheorem via iterative constant-setting. -/
theorem theorem_4_7 {α : Type} {enc : α ↪ List Bool}
    {F : ℝ → ℝ} {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hF_mono : ∀ t₁ t₂ : ℝ, (n₀ : ℝ) ≤ t₁ → t₁ ≤ t₂ → F t₁ ≤ F t₂)
    (hF_add : ∀ t : ℝ, (n₀ : ℝ) ≤ t → t + 2 ≤ F t)
    (hF_subhom : ∀ t : ℝ, (n₀ : ℝ) ≤ t → ∀ c : ℕ, 0 < c → F ((c : ℝ) * t) ≤ (c : ℝ) * F t)
    {j : ℕ → ℕ} (_hj_pos : ∀ n, 0 < j n)
    (hj_poly : ComputableInPolyTime j encUnary encUnary)
    {T S : Set ℕ} (hST : S ⊆ T) (hS_print : PPrintable S) (hS_gap : IsNongappy F S)
    {β : ℕ} (_hβ : 0 < β)
    (hbigO : (fun n => F^[j n] (4 + ((smallestAtLeastSize S n₀).size : ℝ))) ∈
      BigO (fun n => (n : ℝ) ^ β)) :
    UPle enc j ⊆ RC enc T := by
  have hS_inf := isNongappy_infinite hS_gap
  obtain ⟨hs₁, hs₁_size⟩ := smallestAtLeastSize_mem hS_gap n₀
  set s₁ := smallestAtLeastSize S n₀
  let lam : ℝ := 4 + (s₁.size : ℝ)
  have hlam_ge_n₀ : (n₀ : ℝ) ≤ lam := by
    have : (n₀ : ℝ) ≤ s₁.size := by exact_mod_cast hs₁_size
    linarith
  have hlam_ge_5 : 5 ≤ lam := by
    have : (1 : ℝ) ≤ s₁.size := by exact_mod_cast hn₀.trans_le hs₁_size
    linarith
  have hkey_bound : ∀ i : ℕ, 2 ≤ i →
      ((iterConstTriple S s₁ i).2.2.size : ℝ) ≤ ((i - 1 : ℕ) : ℝ) * F^[i - 1] lam := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi2
      have hstep_ab := iterConstTriple_a_size_le_F_b_size hS_gap hF_mono hs₁ hs₁_size i hi2
      have hb_le := iterConstTriple_b_size_le hS_gap hs₁ i hi2
      rcases eq_or_ne i 2 with rfl | hi3
      · have hb2 : (iterConstTriple S s₁ 2).2.1 = 2 * s₁ := by
          have := (iterConstTriple_spec hS_inf hs₁ 2 (by decide)).2.2.2.1 (by decide)
          rw [this]
          simp [iterConstTriple_one, Nat.mul_comm]
        have hb2_sz : ((iterConstTriple S s₁ 2).2.1.size : ℝ) ≤ lam := by
          have : (iterConstTriple S s₁ 2).2.1 < 2 ^ (s₁.size + 1) := by
            rw [hb2, Nat.pow_succ, Nat.mul_comm _ 2]
            exact Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self s₁) (by decide)
          have hsz : (iterConstTriple S s₁ 2).2.1.size ≤ s₁.size + 1 := Nat.size_le.2 this
          have hsz_r : ((iterConstTriple S s₁ 2).2.1.size : ℝ) ≤ (s₁.size : ℝ) + 1 := by
            exact_mod_cast hsz
          linarith
        have hF := hF_mono _ _ (by exact_mod_cast hstep_ab.2) hb2_sz
        simpa using hstep_ab.1.trans hF
      · have hi3_ge : 3 ≤ i := by omega
        have hsup_le : (((Finset.Icc 1 (i - 1)).sup fun k =>
            (iterConstTriple S s₁ k).1.size : ℕ) : ℝ) ≤
            ((i - 2 : ℕ) : ℝ) * F^[i - 2] lam := by
          have hne : (Finset.Icc 1 (i - 1)).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
          obtain ⟨k, hk, hsup_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 (i - 1)) hne
            (fun k => (iterConstTriple S s₁ k).1.size)
          rw [hsup_eq]
          simp only [Finset.mem_Icc] at hk
          have hc_le_a : (iterConstTriple S s₁ k).1 ≤ (iterConstTriple S s₁ k).2.2 := by
            have := (iterConstTriple_spec hS_inf hs₁ k hk.1).2.2.1
            omega
          have hc_sz : ((iterConstTriple S s₁ k).1.size : ℝ) ≤
              ((iterConstTriple S s₁ k).2.2.size : ℝ) := by
            exact_mod_cast Nat.size_le_size hc_le_a
          rcases eq_or_ne k 1 with rfl | hk2
          · rw [iterConstTriple_one]
            have h1 : (s₁.size : ℝ) ≤ F^[i - 2] lam := by
              have := (iterate_ge_add_two hF_add hlam_ge_n₀ (i - 2)).1
              linarith
            have hmul : (1 : ℝ) ≤ ((i - 2 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 1 ≤ i - 2)
            nlinarith [iterate_ge_add_two hF_add hlam_ge_n₀ (i - 2)]
          · have hk2_ge : 2 ≤ k := by omega
            have hih := ih k (by omega) hk2_ge
            have hk_le : ((k - 1 : ℕ) : ℝ) ≤ ((i - 2 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : k - 1 ≤ i - 2)
            have hF_le : F^[k - 1] lam ≤ F^[i - 2] lam :=
              iterate_mono_steps hF_add hlam_ge_n₀ (by omega)
            have hnonneg1 : 0 ≤ F^[k - 1] lam := by
              have := (iterate_ge_add_two hF_add hlam_ge_n₀ (k - 1)).1
              linarith
            exact (hc_sz.trans hih).trans
              (mul_le_mul hk_le hF_le hnonneg1 (Nat.cast_nonneg _))
        have h2i_le : (2 * i : ℝ) ≤ F^[i - 2] lam := by
          have := (iterate_ge_add_two hF_add hlam_ge_n₀ (i - 2)).1
          have hi_r : (2 * i : ℝ) ≤ lam + 2 * ((i - 2 : ℕ) : ℝ) := by
            have : ((i - 2 : ℕ) : ℝ) + 2 = (i : ℝ) := by exact_mod_cast (by omega : i - 2 + 2 = i)
            linarith
          linarith
        have hb_sz_r : ((iterConstTriple S s₁ i).2.1.size : ℝ) ≤
            ((i - 1 : ℕ) : ℝ) * F^[i - 2] lam := by
          have hb_r : ((iterConstTriple S s₁ i).2.1.size : ℝ) ≤
              (i : ℝ) + (((Finset.Icc 1 (i - 1)).sup fun k =>
                (iterConstTriple S s₁ k).1.size : ℕ) : ℝ) := by
            exact_mod_cast hb_le
          have hi_split : ((i - 1 : ℕ) : ℝ) = 1 + ((i - 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : i - 1 = 1 + (i - 2))
          have hi_le_2i : (i : ℝ) ≤ 2 * i := by linarith
          calc ((iterConstTriple S s₁ i).2.1.size : ℝ)
              ≤ (i : ℝ) + ((i - 2 : ℕ) : ℝ) * F^[i - 2] lam := by linarith
            _ ≤ F^[i - 2] lam + ((i - 2 : ℕ) : ℝ) * F^[i - 2] lam := by linarith
            _ = (1 + ((i - 2 : ℕ) : ℝ)) * F^[i - 2] lam := by ring
            _ = ((i - 1 : ℕ) : ℝ) * F^[i - 2] lam := by rw [← hi_split]
        have hF_step := hF_mono _ _ (by exact_mod_cast hstep_ab.2) hb_sz_r
        have hsubhom := hF_subhom (F^[i - 2] lam) (iterate_ge_add_two hF_add hlam_ge_n₀ (i - 2)).2
          (i - 1) (by omega)
        have heq_it : F^[i - 1] lam = F (F^[i - 2] lam) := by
          rw [show i - 1 = (i - 2) + 1 by omega, Function.iterate_succ_apply']
        rw [heq_it]
        exact hstep_ab.1.trans (hF_step.trans hsubhom)
  obtain ⟨c, _, n₁, _, hbig⟩ := hbigO
  let M₀ : ℕ := Finset.sup (Finset.range n₁) (fun n => ⌈F^[j n] lam⌉₊) + 1
  let B : ℕ → ℕ := fun n => j n * (c * (n + 1) ^ β + M₀) + s₁.size + 1
  have hB_poly : ComputableInPolyTime B encUnary encUnary := by
    let p : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ β + Polynomial.C M₀
    have hp : ComputableInPolyTime (fun n => p.eval n) encUnary encUnary :=
      ComputableInPolyTime.unary_eval p
    have heq : B = fun n => j n * p.eval n + s₁.size + 1 := by
      funext n
      simp [B, p, add_assoc]
    rw [heq]
    have h1 := ComputableInPolyTime.unary_mul.comp (hj_poly.prod hp)
    have h2 := ComputableInPolyTime.unary_add.comp (h1.prod (ComputableInPolyTime.const s₁.size))
    exact ComputableInPolyTime.unary_add.comp (h2.prod (ComputableInPolyTime.const 1))
  intro L hL
  refine RC_of_iterated_size_bound hL hj_poly hST hS_print hS_inf hs₁ hB_poly ?_
  intro n ℓ hℓ
  simp only [Finset.mem_Icc] at hℓ
  rcases eq_or_ne ℓ 1 with rfl | hℓ2
  · rw [iterConstTriple_one]
    dsimp [B]
    omega
  · have hℓ_ge : 2 ≤ ℓ := by omega
    have h1 := hkey_bound ℓ hℓ_ge
    have h2 : ((ℓ - 1 : ℕ) : ℝ) ≤ j n := by exact_mod_cast (by omega : ℓ - 1 ≤ j n)
    have h3 : F^[ℓ - 1] lam ≤ F^[j n] lam :=
      iterate_mono_steps hF_add hlam_ge_n₀ (by omega)
    have hnonneg : 0 ≤ F^[ℓ - 1] lam := by
      have := (iterate_ge_add_two hF_add hlam_ge_n₀ (ℓ - 1)).1
      linarith
    have h4 : F^[j n] lam ≤ ((c * (n + 1) ^ β + M₀ : ℕ) : ℝ) := by
      by_cases hn : n₁ ≤ n
      · have hb_n := hbig n hn
        have hn_pow : (n : ℝ) ^ β ≤ ((n + 1 : ℕ) : ℝ) ^ β := by
          gcongr
          exact_mod_cast Nat.le_succ n
        have h1' : F^[j n] lam ≤ (c : ℝ) * ((n + 1 : ℕ) : ℝ) ^ β :=
          hb_n.trans (mul_le_mul_of_nonneg_left hn_pow (Nat.cast_nonneg _))
        push_cast at h1' ⊢
        linarith [Nat.cast_nonneg (α := ℝ) M₀]
      · push Not at hn
        have hmem : n ∈ Finset.range n₁ := Finset.mem_range.2 hn
        have hsup : ⌈F^[j n] lam⌉₊ ≤ Finset.sup (Finset.range n₁) (fun n => ⌈F^[j n] lam⌉₊) :=
          Finset.le_sup (f := fun n => ⌈F^[j n] lam⌉₊) hmem
        have hle_ceil : F^[j n] lam ≤ (⌈F^[j n] lam⌉₊ : ℝ) := Nat.le_ceil _
        have hM₀ : (⌈F^[j n] lam⌉₊ : ℝ) ≤ M₀ := by
          exact_mod_cast hsup.trans (Nat.le_succ _)
        have hpos_r : (0 : ℝ) ≤ ((c * (n + 1) ^ β : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [Nat.cast_add]
        linarith
    have hmul : ((iterConstTriple S s₁ ℓ).2.2.size : ℝ) ≤
        ((j n * (c * (n + 1) ^ β + M₀) : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact h1.trans (mul_le_mul h2 (h3.trans h4) hnonneg (Nat.cast_nonneg _))
    have hnat : (iterConstTriple S s₁ ℓ).2.2.size ≤ j n * (c * (n + 1) ^ β + M₀) := by
      exact_mod_cast hmul
    dsimp [B]
    omega

/-! ### Theorem 4.12: Counterexample, Superadditive Version, and Real-Scaling Corollary -/

/-- Counterexample showing the integer-scaling hypothesis `∀ c ∈ ℕ⁺, c * F(t) ≤ F(c * t)`
together with monotonicity on `t ≥ n₀` and `F(t) ≥ t + 2` does not by itself imply
superadditivity `∀ a b ≥ n₀, F(a) + F(b) ≤ F(a + b)`. -/
theorem theorem_4_12_integer_scaling_does_not_imply_superadditive :
    ∃ (F : ℝ → ℝ) (n₀ : ℕ), 0 < n₀ ∧
      (∀ t₁ t₂ : ℝ, (n₀ : ℝ) ≤ t₁ → t₁ ≤ t₂ → F t₁ ≤ F t₂) ∧
      (∀ t : ℝ, (n₀ : ℝ) ≤ t → t + 2 ≤ F t) ∧
      (∀ t : ℝ, (n₀ : ℝ) ≤ t → ∀ c : ℕ, 0 < c → (c : ℝ) * F t ≤ F ((c : ℝ) * t)) ∧
      ¬ (∀ a b : ℝ, (n₀ : ℝ) ≤ a → (n₀ : ℝ) ≤ b → F a + F b ≤ F (a + b)) := by
  let F : ℝ → ℝ := fun t => max (t + 2 * (⌊t / 1000⌋₊ : ℝ)) ((⌊t / 1500⌋₊ : ℝ) * 20000)
  refine ⟨F, 1000, by decide, ?_, ?_, ?_, ?_⟩
  · intro t₁ t₂ ht₁ ht12
    have hfl1 : ⌊t₁ / 1000⌋₊ ≤ ⌊t₂ / 1000⌋₊ := Nat.floor_mono (by linarith)
    have hfl2 : ⌊t₁ / 1500⌋₊ ≤ ⌊t₂ / 1500⌋₊ := Nat.floor_mono (by linarith)
    apply max_le
    · refine le_max_of_le_left ?_
      have : (⌊t₁ / 1000⌋₊ : ℝ) ≤ ⌊t₂ / 1000⌋₊ := by exact_mod_cast hfl1
      linarith
    · refine le_max_of_le_right ?_
      have : (⌊t₁ / 1500⌋₊ : ℝ) ≤ ⌊t₂ / 1500⌋₊ := by exact_mod_cast hfl2
      linarith
  · intro t ht
    have h1 : 1 ≤ ⌊t / 1000⌋₊ := Nat.le_floor (by norm_num at ht ⊢; linarith)
    have h1_r : (1 : ℝ) ≤ ⌊t / 1000⌋₊ := by exact_mod_cast h1
    refine le_max_of_le_left ?_
    linarith
  · intro t ht c hc
    have h1 : c * ⌊t / 1000⌋₊ ≤ ⌊(c : ℝ) * t / 1000⌋₊ := by
      refine Nat.le_floor ?_
      push_cast
      have hfl := Nat.floor_le (show 0 ≤ t / 1000 by positivity)
      calc (c : ℝ) * ⌊t / 1000⌋₊ ≤ (c : ℝ) * (t / 1000) :=
            mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg c)
        _ = (c : ℝ) * t / 1000 := by ring
    have h2 : c * ⌊t / 1500⌋₊ ≤ ⌊(c : ℝ) * t / 1500⌋₊ := by
      refine Nat.le_floor ?_
      push_cast
      have hfl := Nat.floor_le (show 0 ≤ t / 1500 by positivity)
      calc (c : ℝ) * ⌊t / 1500⌋₊ ≤ (c : ℝ) * (t / 1500) :=
            mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg c)
        _ = (c : ℝ) * t / 1500 := by ring
    have h1_r : (c : ℝ) * ⌊t / 1000⌋₊ ≤ ⌊(c : ℝ) * t / 1000⌋₊ := by exact_mod_cast h1
    have h2_r : (c : ℝ) * ⌊t / 1500⌋₊ ≤ ⌊(c : ℝ) * t / 1500⌋₊ := by exact_mod_cast h2
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg c)]
    refine max_le ?_ ?_
    · refine le_max_of_le_left ?_
      linarith
    · refine le_max_of_le_right ?_
      linarith
  · intro hsup
    have h := hsup 1500 1499 (by norm_num) (by norm_num)
    have hf1 : F 1500 = 20000 := by
      dsimp [F]
      have ha : (⌊(1500 : ℝ) / 1000⌋₊ : ℝ) = 1 := by
        exact_mod_cast (Nat.floor_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
      have hb : (⌊(1500 : ℝ) / 1500⌋₊ : ℝ) = 1 := by
        exact_mod_cast (Nat.floor_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
      rw [ha, hb]
      norm_num
    have hf2 : F 1499 = 1501 := by
      dsimp [F]
      have ha : (⌊(1499 : ℝ) / 1000⌋₊ : ℝ) = 1 := by
        exact_mod_cast (Nat.floor_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
      have hb : (⌊(1499 : ℝ) / 1500⌋₊ : ℝ) = 0 := by
        exact_mod_cast (Nat.floor_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
      rw [ha, hb]
      norm_num
    have hf3 : F (1500 + 1499) = 20000 := by
      dsimp [F]
      have ha : (⌊(1500 + 1499 : ℝ) / 1000⌋₊ : ℝ) = 2 := by
        exact_mod_cast (Nat.floor_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
      have hb : (⌊(1500 + 1499 : ℝ) / 1500⌋₊ : ℝ) = 1 := by
        exact_mod_cast (Nat.floor_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
      rw [ha, hb]
      norm_num
    rw [hf1, hf2, hf3] at h
    norm_num at h

private lemma iterate_superadditive {F : ℝ → ℝ} {n₀ : ℕ}
    (hF_mono : ∀ t₁ t₂ : ℝ, (n₀ : ℝ) ≤ t₁ → t₁ ≤ t₂ → F t₁ ≤ F t₂)
    (hF_add : ∀ t : ℝ, (n₀ : ℝ) ≤ t → t + 2 ≤ F t)
    (hF_sup : ∀ a b : ℝ, (n₀ : ℝ) ≤ a → (n₀ : ℝ) ≤ b → F a + F b ≤ F (a + b)) :
    ∀ (r : ℕ) {a b : ℝ}, (n₀ : ℝ) ≤ a → (n₀ : ℝ) ≤ b →
      F^[r] a + F^[r] b ≤ F^[r] (a + b) := by
  intro r
  induction r with
  | zero => intro _ _ _ _; simp
  | succ r ih =>
    intro a b ha hb
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    have ha_r : (n₀ : ℝ) ≤ F^[r] a := (iterate_ge_add_two hF_add ha r).2
    have hb_r : (n₀ : ℝ) ≤ F^[r] b := (iterate_ge_add_two hF_add hb r).2
    have hsum_r := ih ha hb
    have hstep := hF_sup (F^[r] a) (F^[r] b) ha_r hb_r
    have hge_n0 : (n₀ : ℝ) ≤ F^[r] a + F^[r] b := by linarith
    exact hstep.trans (hF_mono _ _ hge_n0 hsum_r)

/-- **Theorem 4.12** (under superadditivity on `t ≥ n₀`):
If `F : ℝ → ℝ` is nondecreasing on `t ≥ n₀` with `F(t) ≥ t + 2` and
`∀ a b ≥ n₀, F(a) + F(b) ≤ F(a + b)` (which in particular implies integer scaling
`c * F(t) ≤ F(c * t)`), `j : ℕ → ℕ⁺` is unary polynomial-time, `S ⊆ T` is `F`-nongappy and
P-printable with `λ = 4 + |s|`, and `F^[j(n)](j(n) * λ) = O(n^β)` for some `β`, then
`UP_{≤ j(n)} ⊆ RC_T`. -/
theorem theorem_4_12 {α : Type} {enc : α ↪ List Bool}
    {F : ℝ → ℝ} {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hF_mono : ∀ t₁ t₂ : ℝ, (n₀ : ℝ) ≤ t₁ → t₁ ≤ t₂ → F t₁ ≤ F t₂)
    (hF_add : ∀ t : ℝ, (n₀ : ℝ) ≤ t → t + 2 ≤ F t)
    (hF_sup : ∀ a b : ℝ, (n₀ : ℝ) ≤ a → (n₀ : ℝ) ≤ b → F a + F b ≤ F (a + b))
    {j : ℕ → ℕ} (hj_pos : ∀ n, 0 < j n)
    (hj_poly : ComputableInPolyTime j encUnary encUnary)
    {T S : Set ℕ} (hST : S ⊆ T) (hS_print : PPrintable S) (hS_gap : IsNongappy F S)
    {β : ℕ}
    (hbigO : (fun n => F^[j n] ((j n : ℝ) * (4 + ((smallestAtLeastSize S n₀).size : ℝ)))) ∈
      BigO (fun n => (n : ℝ) ^ β)) :
    UPle enc j ⊆ RC enc T := by
  have hS_inf := isNongappy_infinite hS_gap
  obtain ⟨hs₁, hs₁_size⟩ := smallestAtLeastSize_mem hS_gap n₀
  set s₁ := smallestAtLeastSize S n₀
  let lam : ℝ := 4 + (s₁.size : ℝ)
  have hlam_ge_n₀ : (n₀ : ℝ) ≤ lam := by
    have : (n₀ : ℝ) ≤ s₁.size := by exact_mod_cast hs₁_size
    linarith
  have hlam_ge_5 : 5 ≤ lam := by
    have : (1 : ℝ) ≤ s₁.size := by exact_mod_cast hn₀.trans_le hs₁_size
    linarith
  have hkey_bound : ∀ i : ℕ, 2 ≤ i →
      ((iterConstTriple S s₁ i).2.2.size : ℝ) ≤ F^[i - 1] ((i : ℝ) * lam) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi2
      have hstep_ab := iterConstTriple_a_size_le_F_b_size hS_gap hF_mono hs₁ hs₁_size i hi2
      have hb_le := iterConstTriple_b_size_le hS_gap hs₁ i hi2
      rcases eq_or_ne i 2 with rfl | hi3
      · have hb2 : (iterConstTriple S s₁ 2).2.1 = 2 * s₁ := by
          have := (iterConstTriple_spec hS_inf hs₁ 2 (by decide)).2.2.2.1 (by decide)
          rw [this]
          simp [iterConstTriple_one, Nat.mul_comm]
        have hb2_sz : ((iterConstTriple S s₁ 2).2.1.size : ℝ) ≤ 2 * lam := by
          have : (iterConstTriple S s₁ 2).2.1 < 2 ^ (s₁.size + 1) := by
            rw [hb2, Nat.pow_succ, Nat.mul_comm _ 2]
            exact Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self s₁) (by decide)
          have hsz : (iterConstTriple S s₁ 2).2.1.size ≤ s₁.size + 1 := Nat.size_le.2 this
          have hsz_r : ((iterConstTriple S s₁ 2).2.1.size : ℝ) ≤ (s₁.size : ℝ) + 1 := by
            exact_mod_cast hsz
          linarith
        have hF := hF_mono _ _ (by exact_mod_cast hstep_ab.2) hb2_sz
        simpa using hstep_ab.1.trans hF
      · have hi3_ge : 3 ≤ i := by omega
        have hsup_le : (((Finset.Icc 1 (i - 1)).sup fun k =>
            (iterConstTriple S s₁ k).1.size : ℕ) : ℝ) ≤
            F^[i - 2] (((i - 1 : ℕ) : ℝ) * lam) := by
          have hne : (Finset.Icc 1 (i - 1)).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
          obtain ⟨k, hk, hsup_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 (i - 1)) hne
            (fun k => (iterConstTriple S s₁ k).1.size)
          rw [hsup_eq]
          simp only [Finset.mem_Icc] at hk
          have hc_le_a : (iterConstTriple S s₁ k).1 ≤ (iterConstTriple S s₁ k).2.2 := by
            have := (iterConstTriple_spec hS_inf hs₁ k hk.1).2.2.1
            omega
          have hc_sz : ((iterConstTriple S s₁ k).1.size : ℝ) ≤
              ((iterConstTriple S s₁ k).2.2.size : ℝ) := by
            exact_mod_cast Nat.size_le_size hc_le_a
          have hmul_ge : (n₀ : ℝ) ≤ ((i - 1 : ℕ) : ℝ) * lam := by
            have h1i : (1 : ℝ) ≤ ((i - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i - 1)
            nlinarith
          rcases eq_or_ne k 1 with rfl | hk2
          · rw [iterConstTriple_one]
            have h1 : (s₁.size : ℝ) ≤ ((i - 1 : ℕ) : ℝ) * lam := by
              have h1i : (1 : ℝ) ≤ ((i - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i - 1)
              nlinarith
            have h2 := (iterate_ge_add_two hF_add hmul_ge (i - 2)).1
            linarith
          · have hk2_ge : 2 ≤ k := by omega
            have hih := ih k (by omega) hk2_ge
            have hmul_ge_k : (n₀ : ℝ) ≤ (k : ℝ) * lam := by
              have h1k : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
              nlinarith
            have hk_le_i : (k : ℝ) * lam ≤ ((i - 1 : ℕ) : ℝ) * lam := by
              have hk_r : (k : ℝ) ≤ ((i - 1 : ℕ) : ℝ) := by exact_mod_cast hk.2
              exact mul_le_mul_of_nonneg_right hk_r (by linarith)
            have hmono_start : F^[k - 1] ((k : ℝ) * lam) ≤
                F^[k - 1] (((i - 1 : ℕ) : ℝ) * lam) := by
              clear hih
              induction (k - 1) with
              | zero => exact hk_le_i
              | succ m ihm =>
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
                exact hF_mono _ _ (iterate_ge_add_two hF_add hmul_ge_k m).2 ihm
            have hmono_steps : F^[k - 1] (((i - 1 : ℕ) : ℝ) * lam) ≤
                F^[i - 2] (((i - 1 : ℕ) : ℝ) * lam) :=
              iterate_mono_steps hF_add hmul_ge (by omega)
            exact hc_sz.trans (hih.trans (hmono_start.trans hmono_steps))
        have h2i_le : (2 * i : ℝ) ≤ F^[i - 2] lam := by
          have := (iterate_ge_add_two hF_add hlam_ge_n₀ (i - 2)).1
          have hi_r : (2 * i : ℝ) ≤ lam + 2 * ((i - 2 : ℕ) : ℝ) := by
            have : ((i - 2 : ℕ) : ℝ) + 2 = (i : ℝ) := by exact_mod_cast (by omega : i - 2 + 2 = i)
            linarith
          linarith
        have hsup_add : F^[i - 2] (((i - 1 : ℕ) : ℝ) * lam) + F^[i - 2] lam ≤
            F^[i - 2] ((i : ℝ) * lam) := by
          have hi1_n0 : (n₀ : ℝ) ≤ ((i - 1 : ℕ) : ℝ) * lam := by
            have h1i : (1 : ℝ) ≤ ((i - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i - 1)
            nlinarith
          have heq : ((i - 1 : ℕ) : ℝ) * lam + lam = (i : ℝ) * lam := by
            have : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by exact_mod_cast (by omega : i - 1 + 1 = i)
            calc ((i - 1 : ℕ) : ℝ) * lam + lam = (((i - 1 : ℕ) : ℝ) + 1) * lam := by ring
              _ = (i : ℝ) * lam := by rw [this]
          rw [← heq]
          exact iterate_superadditive hF_mono hF_add hF_sup (i - 2) hi1_n0 hlam_ge_n₀
        have hb_sz_r : ((iterConstTriple S s₁ i).2.1.size : ℝ) ≤ F^[i - 2] ((i : ℝ) * lam) := by
          have hb_r : ((iterConstTriple S s₁ i).2.1.size : ℝ) ≤
              (i : ℝ) + (((Finset.Icc 1 (i - 1)).sup fun k =>
                (iterConstTriple S s₁ k).1.size : ℕ) : ℝ) := by
            exact_mod_cast hb_le
          have : (i : ℝ) ≤ 2 * i := by linarith
          linarith
        have hF_step := hF_mono _ _ (by exact_mod_cast hstep_ab.2) hb_sz_r
        have heq_it : F^[i - 1] ((i : ℝ) * lam) = F (F^[i - 2] ((i : ℝ) * lam)) := by
          rw [show i - 1 = (i - 2) + 1 by omega, Function.iterate_succ_apply']
        rw [heq_it]
        exact hstep_ab.1.trans hF_step
  obtain ⟨c, _, n₁, _, hbig⟩ := hbigO
  let M₀ : ℕ := Finset.sup (Finset.range n₁) (fun n => ⌈F^[j n] ((j n : ℝ) * lam)⌉₊) + 1
  let B : ℕ → ℕ := fun n => c * (n + 1) ^ β + M₀ + s₁.size + 1
  have hB_poly : ComputableInPolyTime B encUnary encUnary := by
    let p : Polynomial ℕ :=
      Polynomial.C c * (Polynomial.X + 1) ^ β + Polynomial.C (M₀ + s₁.size + 1)
    have hp : ComputableInPolyTime (fun n => p.eval n) encUnary encUnary :=
      ComputableInPolyTime.unary_eval p
    have heq : B = fun n => p.eval n := by
      funext n
      simp [B, p, add_assoc]
    rw [heq]
    exact hp
  intro L hL
  refine RC_of_iterated_size_bound hL hj_poly hST hS_print hS_inf hs₁ hB_poly ?_
  intro n ℓ hℓ
  simp only [Finset.mem_Icc] at hℓ
  rcases eq_or_ne ℓ 1 with rfl | hℓ2
  · rw [iterConstTriple_one]
    dsimp [B]
    omega
  · have hℓ_ge : 2 ≤ ℓ := by omega
    have h1 := hkey_bound ℓ hℓ_ge
    have hmul_ge_ℓ : (n₀ : ℝ) ≤ (ℓ : ℝ) * lam := by
      have h1ℓ : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.1
      nlinarith
    have hmul_ge_j : (n₀ : ℝ) ≤ (j n : ℝ) * lam := by
      have h1j : (1 : ℝ) ≤ j n := by exact_mod_cast hj_pos n
      nlinarith
    have hℓ_le_j : (ℓ : ℝ) * lam ≤ (j n : ℝ) * lam := by
      have hℓj_r : (ℓ : ℝ) ≤ j n := by exact_mod_cast hℓ.2
      exact mul_le_mul_of_nonneg_right hℓj_r (by linarith)
    have hmono_start : F^[ℓ - 1] ((ℓ : ℝ) * lam) ≤ F^[ℓ - 1] ((j n : ℝ) * lam) := by
      clear h1
      induction (ℓ - 1) with
      | zero => exact hℓ_le_j
      | succ m ihm =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hF_mono _ _ (iterate_ge_add_two hF_add hmul_ge_ℓ m).2 ihm
    have hmono_steps : F^[ℓ - 1] ((j n : ℝ) * lam) ≤ F^[j n] ((j n : ℝ) * lam) :=
      iterate_mono_steps hF_add hmul_ge_j (by omega)
    have hbound_r : F^[j n] ((j n : ℝ) * lam) ≤ ((c * (n + 1) ^ β + M₀ : ℕ) : ℝ) := by
      by_cases hn : n₁ ≤ n
      · have hb_n := hbig n hn
        have hn_pow : (n : ℝ) ^ β ≤ ((n + 1 : ℕ) : ℝ) ^ β := by
          gcongr
          exact_mod_cast Nat.le_succ n
        have h1' : F^[j n] ((j n : ℝ) * lam) ≤ (c : ℝ) * ((n + 1 : ℕ) : ℝ) ^ β :=
          hb_n.trans (mul_le_mul_of_nonneg_left hn_pow (Nat.cast_nonneg _))
        push_cast at h1' ⊢
        linarith [Nat.cast_nonneg (α := ℝ) M₀]
      · push Not at hn
        have hmem : n ∈ Finset.range n₁ := Finset.mem_range.2 hn
        have hsup : ⌈F^[j n] ((j n : ℝ) * lam)⌉₊ ≤
            Finset.sup (Finset.range n₁) (fun n => ⌈F^[j n] ((j n : ℝ) * lam)⌉₊) :=
          Finset.le_sup (f := fun n => ⌈F^[j n] ((j n : ℝ) * lam)⌉₊) hmem
        have hM₀ : (⌈F^[j n] ((j n : ℝ) * lam)⌉₊ : ℝ) ≤ M₀ := by
          exact_mod_cast hsup.trans (Nat.le_succ _)
        have hceil : F^[j n] ((j n : ℝ) * lam) ≤ (⌈F^[j n] ((j n : ℝ) * lam)⌉₊ : ℝ) :=
          Nat.le_ceil _
        have hpos_r : (0 : ℝ) ≤ ((c * (n + 1) ^ β : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [Nat.cast_add]
        linarith
    have hnat : (iterConstTriple S s₁ ℓ).2.2.size ≤ c * (n + 1) ^ β + M₀ := by
      exact_mod_cast h1.trans (hmono_start.trans (hmono_steps.trans hbound_r))
    dsimp [B]
    omega

/-- **Theorem 4.12 (Real-Scaling Corollary)**: real scaling `∀ c ≥ 1, c * F(t) ≤ F(c * t)` on
`t ≥ n₀` implies superadditivity `F(a) + F(b) ≤ F(a + b)` on `a, b ≥ n₀`, yielding
`UP_{≤ j(n)} ⊆ RC_T`. -/
theorem theorem_4_12_of_real_scaling {α : Type} {enc : α ↪ List Bool}
    {F : ℝ → ℝ} {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hF_mono : ∀ t₁ t₂ : ℝ, (n₀ : ℝ) ≤ t₁ → t₁ ≤ t₂ → F t₁ ≤ F t₂)
    (hF_add : ∀ t : ℝ, (n₀ : ℝ) ≤ t → t + 2 ≤ F t)
    (hF_scale : ∀ t : ℝ, (n₀ : ℝ) ≤ t → ∀ c : ℝ, 1 ≤ c → c * F t ≤ F (c * t))
    {j : ℕ → ℕ} (hj_pos : ∀ n, 0 < j n)
    (hj_poly : ComputableInPolyTime j encUnary encUnary)
    {T S : Set ℕ} (hST : S ⊆ T) (hS_print : PPrintable S) (hS_gap : IsNongappy F S)
    {β : ℕ}
    (hbigO : (fun n => F^[j n] ((j n : ℝ) * (4 + ((smallestAtLeastSize S n₀).size : ℝ)))) ∈
      BigO (fun n => (n : ℝ) ^ β)) :
    UPle enc j ⊆ RC enc T := by
  refine theorem_4_12 hn₀ hF_mono hF_add ?_ hj_pos hj_poly hST hS_print hS_gap hbigO
  intro a b ha hb
  have hn0_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hswap : ∀ x y : ℝ, (n₀ : ℝ) ≤ x → (n₀ : ℝ) ≤ y → y ≤ x → F x + F y ≤ F (x + y) := by
    intro x y hx hy hyx
    have hx_pos : 0 < x := lt_of_lt_of_le hn0_pos hx
    have hy_pos : 0 < y := lt_of_lt_of_le hn0_pos hy
    have h1 : (x / y) * F y ≤ F x := by
      have hsc := hF_scale y hy (x / y) ((one_le_div hy_pos).2 hyx)
      rwa [div_mul_cancel₀ _ hy_pos.ne'] at hsc
    have h2 : ((x + y) / x) * F x ≤ F (x + y) := by
      have hsc := hF_scale x hx ((x + y) / x) ((one_le_div hx_pos).2 (by linarith))
      rwa [div_mul_cancel₀ _ hx_pos.ne'] at hsc
    have hFy_le : F y ≤ (y / x) * F x := by
      have h1' : x * F y ≤ y * F x := by
        have := mul_le_mul_of_nonneg_left h1 (le_of_lt hy_pos)
        calc x * F y = y * ((x / y) * F y) := by field_simp
          _ ≤ y * F x := this
      calc F y = (x * F y) / x := by field_simp
        _ ≤ (y * F x) / x := div_le_div_of_nonneg_right h1' hx_pos.le
        _ = (y / x) * F x := by ring
    have hadd : F x + F y ≤ ((x + y) / x) * F x := by
      have : F x + (y / x) * F x = ((x + y) / x) * F x := by field_simp
      linarith
    exact hadd.trans h2
  rcases le_total a b with hab | hba
  · rw [add_comm a b, add_comm (F a) (F b)]
    exact hswap b a hb ha hab
  · exact hswap a b ha hb hba

end Papers.lipics_mfcs_2022_57
