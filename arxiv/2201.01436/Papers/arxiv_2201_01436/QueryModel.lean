module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Lueh Chang, "Deterministic metric
   $1$-median selection with very few queries", arXiv:2201.01436,
   https://arxiv.org/abs/2201.01436, DOI: https://doi.org/10.1016/j.tcs.2024.114720. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Computability.RE
public import Mathlib.Data.Rat.Denumerable
public import Papers.arxiv_2201_01436.MetricOneMedian

import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Metric Distance-Query Model and Rational-Palette Computability

Deterministic distance-query complexity infrastructure on finite metric spaces for Ching-Lueh Chang,
*Deterministic metric $1$-median selection with very few queries* (`arXiv:2201.01436`), integrated
with `Cslib.FreeM` and `Cslib.Algorithms.Lean.TimeM`: step-counted oracle decision trees
`OracleAlg`, canonical bridges to `Cslib.FreeM (DistQuery M)`, query transcripts and stateful
adversary execution, nonadaptive and `TimeM`-charged batch algorithms, uniform computable metric
query algorithms `MetricQueryAlg`, rational arithmetic computability under `Denumerable ℚ`, finite
rational-palette worst-case query computability, and asymptotic query/time/approximation predicates.

## Main definitions

* `Papers.arxiv_2201_01436.DistQuery`, `Papers.arxiv_2201_01436.OracleAlg`: canonical
  `Cslib.FreeM` distance-query signature and step-counted oracle decision trees with exact bridges
  `OracleAlg.toFreeM` and `OracleAlg.ofFreeM`.
* `Papers.arxiv_2201_01436.OracleAlg.runWithAdversary`,
  `Papers.arxiv_2201_01436.OracleAlg.IsNonadaptive`,
  `Papers.arxiv_2201_01436.OracleAlg.ofNonadaptiveTimed`: stateful adversary execution and
  `Cslib.Algorithms.Lean.TimeM`-accounted nonadaptive query algorithms.
* `Papers.arxiv_2201_01436.MetricQueryAlg`,
  `Papers.arxiv_2201_01436.maxQueriesOnPalette`: uniform computable metric distance-query
  algorithms across `n : ℕ+` and worst-case query counts over finite rational distance palettes.
* `Papers.arxiv_2201_01436.IsBigOQuery`, `Papers.arxiv_2201_01436.IsLittleOQuery`,
  `Papers.arxiv_2201_01436.IsApproxAlgFamily`, `Papers.arxiv_2201_01436.OracleAlg.IsTame`:
  asymptotic query complexity, $h(n)$-approximation, and tameness predicates.
* `Papers.arxiv_2201_01436.simOracleAlg`, `Papers.arxiv_2201_01436.MetricQueryAlg.sim`:
  Figure 2 point-renaming simulator `Sim`.

## Main results

* `Papers.arxiv_2201_01436.OracleAlg.runWithAdversary_consistent`: consistency of interactive
  stateful adversary execution against a realizing oracle.
* `Papers.arxiv_2201_01436.computable_maxQueriesOnPalette`: computability of worst-case query
  complexity restricted to any computable finite rational palette (lines 1589–1604).
-/

public section

namespace Papers.arxiv_2201_01436

open Cslib (FreeM)
open Cslib.Algorithms.Lean (TimeM)

/-! ### 1. Primitive-recursive and computable encodings on `ℕ+` and `ℚ` -/

/-- Coercion `PNat.val : ℕ+ → ℕ` is primitive recursive under `Denumerable ℕ+`. -/
theorem primrec_pnat_val : Primrec PNat.val :=
  (Primrec.succ.comp Primrec.encode).of_eq fun n ↦ PNat.natPred_add_one n

/-- Coercion `PNat.val : ℕ+ → ℕ` is computable under `Denumerable ℕ+`. -/
theorem computable_pnat_val : _root_.Computable PNat.val :=
  primrec_pnat_val.to_comp

/-- Constructor `Nat.succPNat : ℕ → ℕ+` is primitive recursive under `Denumerable ℕ+`. -/
theorem primrec_nat_succPNat : Primrec Nat.succPNat :=
  (Primrec.ofNat ℕ+).of_eq fun _ ↦ Denumerable.ofNat_of_decode rfl

/-- Constructor `Nat.succPNat : ℕ → ℕ+` is computable under `Denumerable ℕ+`. -/
theorem computable_nat_succPNat : _root_.Computable Nat.succPNat :=
  primrec_nat_succPNat.to_comp

private lemma rawEncode_rat_eq (q : ℚ) :
    @Encodable.encode ℚ Rat.instEncodable q = Nat.pair (Encodable.encode q.num) q.den :=
  rfl

private lemma mem_range_rawEncode_rat_iff (m : ℕ) :
    m ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable) ↔
      0 < (Nat.unpair m).2 ∧
        (Denumerable.ofNat ℤ (Nat.unpair m).1).natAbs.Coprime (Nat.unpair m).2 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [rawEncode_rat_eq, Nat.unpair_pair, Denumerable.ofNat_of_decode (Encodable.encodek q.num)]
    exact ⟨q.den_pos, q.reduced⟩
  · rintro ⟨hpos, hcop⟩
    let z := Denumerable.ofNat ℤ (Nat.unpair m).1
    refine ⟨⟨z, (Nat.unpair m).2, hpos.ne', hcop⟩, ?_⟩
    have hz : Encodable.encode z = (Nat.unpair m).1 := Denumerable.encode_ofNat (Nat.unpair m).1
    rw [rawEncode_rat_eq, hz, Nat.pair_unpair]

private lemma coprime_iff_all_range {a b : ℕ} (hb : 0 < b) :
    a.Coprime b ↔
      ((List.range (b + 1)).all fun d ↦
        decide (d < 2) || !(decide (a % d = 0) && decide (b % d = 0))) = true := by
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · intro hcop d _
    by_cases hd : d < 2
    · exact Or.inl hd
    · right
      by_contra hboth
      push Not at hboth
      have hdvd : d ∣ Nat.gcd a b :=
        Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hboth.1) (Nat.dvd_of_mod_eq_zero hboth.2)
      rw [hcop.gcd_eq_one] at hdvd
      have := Nat.le_of_dvd one_pos hdvd
      omega
  · intro hall
    by_contra hnc
    have hg_ne : Nat.gcd a b ≠ 1 := hnc
    have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_right a hb
    have hgle : Nat.gcd a b < b + 1 :=
      Nat.lt_succ_of_le (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b))
    rcases hall (Nat.gcd a b) hgle with hlt | (hna | hnb)
    · omega
    · exact hna (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a b))
    · exact hnb (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a b))

private lemma primrec_int_ofNat : Primrec (fun n : ℕ ↦ (n : ℤ)) :=
  Primrec.encode_iff.mp ((Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).of_eq fun n ↦ by
    change 2 * n = Nat.bit false n
    simp [Nat.bit])

private lemma primrec_int_subNatNat : Primrec₂ Int.subNatNat := by
  have hneg : Primrec Int.negSucc :=
    Primrec.encode_iff.mp
      ((Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).of_eq fun n ↦ by
        change 2 * n + 1 = Nat.bit true n
        simp [Nat.bit])
  have h1 : Primrec fun p : ℕ × ℕ ↦ Int.subNatNat p.1 p.2 :=
    (Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
      (primrec_int_ofNat.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
      (hneg.comp (Primrec.pred.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst)))).of_eq
      fun p ↦ by
        dsimp only [Int.subNatNat]
        by_cases h : p.2 ≤ p.1
        · simp only [show p.2 - p.1 = 0 by omega, h, ↓reduceIte]
          rfl
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show p.2 - p.1 ≠ 0 by omega)
          simp only [hk, h, ↓reduceIte]
          rfl
  exact h1.to₂

private lemma primrec_int_parts : Primrec (fun z : ℤ ↦
    if 0 ≤ z then (z.natAbs, (0 : ℕ)) else (0, z.natAbs)) := by
  have hb := Primrec.nat_bodd.comp (Primrec.encode (α := ℤ))
  have hd := Primrec.nat_div2.comp (Primrec.encode (α := ℤ))
  refine (Primrec.cond hb ((Primrec.const 0).pair (Primrec.succ.comp hd))
    (hd.pair (Primrec.const 0))).of_eq fun z ↦ ?_
  cases z with
  | ofNat n =>
    have he : Encodable.encode (n : ℤ) = Nat.bit false n := rfl
    change (bif (Encodable.encode (n : ℤ)).bodd then _ else _) = _
    simp [he]
  | negSucc n =>
    have he : Encodable.encode (Int.negSucc n) = Nat.bit true n := rfl
    change (bif (Encodable.encode (Int.negSucc n)).bodd then _ else _) = _
    simp [he, show ¬(0 : ℤ) ≤ Int.negSucc n by omega]

private lemma primrecPred_mem_range_rawEncode_rat :
    PrimrecPred fun m : ℕ ↦ m ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable) := by
  open Primrec in
  have hup := unpair.comp (Primrec.id (α := ℕ))
  have hb := snd.comp hup
  have hpts := primrec_int_parts.comp ((Primrec.ofNat ℤ).comp (fst.comp hup))
  have ha : Primrec fun m : ℕ ↦ (Denumerable.ofNat ℤ (Nat.unpair m).1).natAbs :=
    (nat_add.comp (fst.comp hpts) (snd.comp hpts)).of_eq fun m ↦ by
      split_ifs <;> simp
  have hpred : Primrec₂ fun (m d : ℕ) ↦
      decide (d < 2) ||
        !(decide ((Denumerable.ofNat ℤ (Nat.unpair m).1).natAbs % d = 0) &&
          decide ((Nat.unpair m).2 % d = 0)) :=
    (Primrec.or.comp (nat_lt.decide.comp snd (const 2))
      (Primrec.not.comp (Primrec.and.comp
        (Primrec.eq.decide.comp (nat_mod.comp (ha.comp fst) snd) (const 0))
        (Primrec.eq.decide.comp (nat_mod.comp (hb.comp fst) snd) (const 0))))).to₂
  have hbool := Primrec.and.comp (nat_lt.decide.comp (const 0) hb)
    (list_all (list_range.comp (succ.comp hb)) hpred)
  refine (Primrec.eq.comp hbool (const true)).of_eq fun m ↦ ?_
  rw [mem_range_rawEncode_rat_iff]
  by_cases hpos : 0 < (Nat.unpair m).2
  · simp [hpos, coprime_iff_all_range hpos]
  · simp [hpos]

/-- Canonical primitive-recursive `(num, den)` Gödel encoding of `ℚ` extending
`Rat.instEncodable` (scoped to `Papers.arxiv_2201_01436`). -/
scoped instance instPrimcodableRat : Primcodable ℚ where
  toEncodable :=
    @Encodable.ofEquiv _ _
      (@Subtype.encodable ℕ _ inferInstance (@Encodable.decidableRangeEncode ℚ Rat.instEncodable))
      (@Encodable.equivRangeEncode ℚ Rat.instEncodable)
  prim := by
    let _ := @Encodable.decidableRangeEncode ℚ Rat.instEncodable
    let _ : Primcodable (Set.range (@Encodable.encode ℚ Rat.instEncodable)) :=
      Primcodable.subtype primrecPred_mem_range_rawEncode_rat
    exact (Primcodable.ofEquiv _ (@Encodable.equivRangeEncode ℚ Rat.instEncodable)).prim

/-- Numerator extraction `Rat.num : ℚ → ℤ` is computable under `instPrimcodableRat`. -/
theorem computable_rat_num : _root_.Computable Rat.num :=
  (((Primrec.ofNat ℤ).comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.encode))).of_eq
    fun q ↦ by
      have he : @Encodable.encode ℚ instPrimcodableRat.toEncodable q =
          @Encodable.encode ℚ Rat.instEncodable q := rfl
      rw [he, rawEncode_rat_eq, Nat.unpair_pair,
        Denumerable.ofNat_of_decode (Encodable.encodek q.num)]).to_comp

/-- Denominator extraction `Rat.den : ℚ → ℕ` is computable under `instPrimcodableRat`. -/
theorem computable_rat_den : _root_.Computable Rat.den :=
  ((Primrec.snd.comp (Primrec.unpair.comp Primrec.encode)).of_eq fun q ↦ by
    have he : @Encodable.encode ℚ instPrimcodableRat.toEncodable q =
        @Encodable.encode ℚ Rat.instEncodable q := rfl
    rw [he, rawEncode_rat_eq, Nat.unpair_pair]).to_comp

private lemma int_eq_parts_sub (z : ℤ) :
    let p := if 0 ≤ z then (z.natAbs, (0 : ℕ)) else (0, z.natAbs)
    z = (p.1 : ℤ) - (p.2 : ℤ) := by
  dsimp only
  split_ifs with h
  · simp [Int.natAbs_of_nonneg h]
  · have := Int.ofNat_natAbs_of_nonpos (le_of_not_ge h)
    omega

private lemma primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  open Primrec in
  have hp := primrec_int_parts.comp (fst (α := ℤ) (β := ℤ))
  have hq := primrec_int_parts.comp (snd (α := ℤ) (β := ℤ))
  have h1 : Primrec fun p : ℤ × ℤ ↦ p.1 + p.2 :=
    (primrec_int_subNatNat.comp
      (nat_add.comp (fst.comp hp) (fst.comp hq))
      (nat_add.comp (snd.comp hp) (snd.comp hq))).of_eq fun p ↦ by
      have hx := int_eq_parts_sub p.1
      have hy := int_eq_parts_sub p.2
      rw [Int.subNatNat_eq_coe]
      push_cast
      omega
  exact h1.to₂

private lemma primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  open Primrec in
  have hp := primrec_int_parts.comp (fst (α := ℤ) (β := ℤ))
  have hq := primrec_int_parts.comp (snd (α := ℤ) (β := ℤ))
  have hpos := nat_add.comp (nat_mul.comp (fst.comp hp) (fst.comp hq))
    (nat_mul.comp (snd.comp hp) (snd.comp hq))
  have hneg := nat_add.comp (nat_mul.comp (fst.comp hp) (snd.comp hq))
    (nat_mul.comp (snd.comp hp) (fst.comp hq))
  have h1 : Primrec fun p : ℤ × ℤ ↦ p.1 * p.2 :=
    (primrec_int_subNatNat.comp hpos hneg).of_eq fun p ↦ by
      have hx := int_eq_parts_sub p.1
      have hy := int_eq_parts_sub p.2
      rw [Int.subNatNat_eq_coe]
      push_cast
      conv_rhs => rw [hx, hy]
      ring
  exact h1.to₂

private lemma primrecPred_int_le : PrimrecPred fun p : ℤ × ℤ ↦ p.1 ≤ p.2 := by
  open Primrec in
  have hp := primrec_int_parts.comp (fst (α := ℤ) (β := ℤ))
  have hq := primrec_int_parts.comp (snd (α := ℤ) (β := ℤ))
  refine (nat_le.comp (nat_add.comp (fst.comp hp) (snd.comp hq))
    (nat_add.comp (fst.comp hq) (snd.comp hp))).of_eq fun ⟨x, y⟩ ↦ ?_
  have hx := int_eq_parts_sub x
  have hy := int_eq_parts_sub y
  zify
  omega

private lemma rat_le_iff_mul_le_mul (a b : ℚ) :
    a ≤ b ↔ a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ) := by
  have ha : (0 : ℚ) < a.den := Nat.cast_pos.mpr a.den_pos
  have hb : (0 : ℚ) < b.den := Nat.cast_pos.mpr b.den_pos
  have hiff : (a.num : ℚ) / (a.den : ℚ) ≤ (b.num : ℚ) / (b.den : ℚ) ↔
      (a.num : ℚ) * (b.den : ℚ) ≤ (b.num : ℚ) * (a.den : ℚ) := div_le_div_iff₀ ha hb
  rw [Rat.num_div_den a, Rat.num_div_den b] at hiff
  exact hiff.trans (by exact_mod_cast Iff.rfl)

/-- Rational order `(· ≤ ·)` on `ℚ × ℚ` is a computable predicate under `Denumerable ℚ`. -/
theorem computablePred_rat_le : ComputablePred fun p : ℚ × ℚ ↦ p.1 ≤ p.2 := by
  open _root_.Computable in
  have hl : _root_.Computable fun p : ℚ × ℚ ↦ p.1.num * (p.2.den : ℤ) :=
    primrec_int_mul.to_comp.comp (computable_rat_num.comp fst)
      (primrec_int_ofNat.to_comp.comp (computable_rat_den.comp snd))
  have hr : _root_.Computable fun p : ℚ × ℚ ↦ p.2.num * (p.1.den : ℤ) :=
    primrec_int_mul.to_comp.comp (computable_rat_num.comp snd)
      (primrec_int_ofNat.to_comp.comp (computable_rat_den.comp fst))
  exact ((primrecPred_int_le.decide.to_comp.comp (hl.pair hr)).of_eq fun ⟨a, b⟩ ↦
    decide_eq_decide.mpr (rat_le_iff_mul_le_mul a b).symm).computablePred

private lemma rat_eq_div_iff (q : ℚ) (a : ℤ) (b : ℕ) :
    q = (a : ℚ) / (b : ℚ) ↔ (if b = 0 then q.num = 0 else q.num * (b : ℤ) = a * (q.den : ℤ)) := by
  split_ifs with hb
  · subst hb
    simp [Rat.num_eq_zero]
  · have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
    have hq_pos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
    have hiff : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) ↔
        (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := div_eq_div_iff hq_pos.ne' hb_pos.ne'
    rw [Rat.num_div_den q] at hiff
    exact hiff.trans (by exact_mod_cast Iff.rfl)

/-- Rational quotient `(a, b) ↦ (a : ℚ) / (b : ℚ)` on `ℤ × ℕ` is computable. -/
theorem computable_rat_intDivNat :
    _root_.Computable fun p : ℤ × ℕ ↦ (p.1 : ℚ) / (p.2 : ℚ) := by
  open _root_.Computable in
  let P (p : ℤ × ℕ) (k : ℕ) : Prop :=
    ∃ q ∈ @Encodable.decode ℚ Primcodable.toEncodable k,
      if p.2 = 0 then q.num = 0 else q.num * (p.2 : ℤ) = p.1 * (q.den : ℤ)
  let check : ((ℤ × ℕ) × ℕ) × ℚ → Bool := fun ⟨⟨⟨a, b⟩, _⟩, q⟩ ↦
    bif decide (b = 0) then decide (q.num = 0)
    else decide (q.num * (b : ℤ) = a * (q.den : ℤ))
  have hbz : _root_.Computable fun x : ((ℤ × ℕ) × ℕ) × ℚ ↦ decide (x.1.1.2 = 0) :=
    Primrec.eq.decide.to_comp.comp (snd.comp (fst.comp fst)) (const 0)
  have hc0 : _root_.Computable fun x : ((ℤ × ℕ) × ℕ) × ℚ ↦ decide (x.2.num = 0) :=
    Primrec.eq.decide.to_comp.comp (computable_rat_num.comp snd) (const 0)
  have hc1 : _root_.Computable fun x : ((ℤ × ℕ) × ℕ) × ℚ ↦
      decide (x.2.num * (x.1.1.2 : ℤ) = x.1.1.1 * (x.2.den : ℤ)) :=
    Primrec.eq.decide.to_comp.comp
    (primrec_int_mul.to_comp.comp (computable_rat_num.comp snd)
      (primrec_int_ofNat.to_comp.comp (snd.comp (fst.comp fst))))
    (primrec_int_mul.to_comp.comp (fst.comp (fst.comp fst))
      (primrec_int_ofNat.to_comp.comp (computable_rat_den.comp snd)))
  have hcheck : _root_.Computable₂ (fun x q ↦ check (x, q)) :=
    (cond hbz hc0 hc1).to₂
  have hP : ComputablePred fun x : (ℤ × ℕ) × ℕ ↦ P x.1 x.2 :=
    ((option_casesOn (Primrec.decode.to_comp.comp snd) (const false) hcheck).of_eq
      fun ⟨⟨a, b⟩, k⟩ ↦ by
        dsimp only [P, check]
        cases @Encodable.decode ℚ Primcodable.toEncodable k with
        | none => simp
        | some q => by_cases h : b = 0 <;> simp [h]).computablePred
  have hex : ∀ p : ℤ × ℕ, ∃ k : ℕ, P p k := fun ⟨a, b⟩ ↦
    ⟨@Encodable.encode ℚ Primcodable.toEncodable ((a : ℚ) / (b : ℚ)), (a : ℚ) / (b : ℚ),
      @Encodable.encodek ℚ Primcodable.toEncodable _, (rat_eq_div_iff _ a b).mp rfl⟩
  refine (option_casesOn (Primrec.decode.to_comp.comp (find hP hex)) (const (0 : ℚ)) snd.to₂).of_eq
    fun ⟨a, b⟩ ↦ ?_
  obtain ⟨q, hq, hrel⟩ := Nat.find_spec (hex (a, b))
  dsimp only
  rw [Option.mem_def.mp hq]
  exact (rat_eq_div_iff q a b).mpr hrel

/-- Natural-number coercion `(· : ℕ → ℚ)` is computable under `Denumerable ℚ`. -/
theorem computable_rat_ofNat : _root_.Computable (fun n : ℕ ↦ (n : ℚ)) :=
  (computable_rat_intDivNat.comp (primrec_int_ofNat.pair (Primrec.const 1)).to_comp).of_eq
    fun n ↦ by rw [Int.cast_natCast, Nat.cast_one, div_one]

private lemma rat_add_eq_div (a b : ℚ) :
    ((a.num * (b.den : ℤ) + b.num * (a.den : ℤ) : ℤ) : ℚ) / ((a.den * b.den : ℕ) : ℚ) = a + b := by
  have ha : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_pos.ne'
  have hb : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_pos.ne'
  rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul,
    mul_comm (b.num : ℚ) (a.den : ℚ), ← div_add_div _ _ ha hb, Rat.num_div_den, Rat.num_div_den]

/-- Rational addition `(· + ·) : ℚ → ℚ → ℚ` is computable under `Denumerable ℚ`. -/
theorem computable_rat_add : _root_.Computable₂ ((· + ·) : ℚ → ℚ → ℚ) := by
  open _root_.Computable in
  have hnum : _root_.Computable fun p : ℚ × ℚ ↦ p.1.num * (p.2.den : ℤ) + p.2.num * (p.1.den : ℤ) :=
    primrec_int_add.to_comp.comp
      (primrec_int_mul.to_comp.comp (computable_rat_num.comp (fst (α := ℚ) (β := ℚ)))
        (primrec_int_ofNat.to_comp.comp (computable_rat_den.comp (snd (α := ℚ) (β := ℚ)))))
      (primrec_int_mul.to_comp.comp (computable_rat_num.comp (snd (α := ℚ) (β := ℚ)))
        (primrec_int_ofNat.to_comp.comp (computable_rat_den.comp (fst (α := ℚ) (β := ℚ)))))
  have hden : _root_.Computable fun p : ℚ × ℚ ↦ p.1.den * p.2.den :=
    Primrec.nat_mul.to_comp.comp (computable_rat_den.comp (fst (α := ℚ) (β := ℚ)))
      (computable_rat_den.comp (snd (α := ℚ) (β := ℚ)))
  exact to₂ ((computable_rat_intDivNat.comp (hnum.pair hden)).of_eq fun p ↦ rat_add_eq_div p.1 p.2)

/-- Dyadic rational `n ↦ (1 : ℚ) / 2 ^ n` is computable under `Denumerable ℚ`. -/
theorem computable_rat_inv_two_pow : _root_.Computable (fun n : ℕ ↦ (1 : ℚ) / (2 : ℚ) ^ n) := by
  have hpow : Primrec fun n : ℕ ↦ 2 ^ n :=
    (Primrec.nat_rec' Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 2)).to₂).of_eq fun n ↦ by
      change Nat.rec 1 (fun _ ih ↦ ih * 2) n = 2 ^ n
      induction n with
      | zero => rfl
      | succ n ih => dsimp only; rw [ih, Nat.pow_succ]
  exact (computable_rat_intDivNat.comp ((Primrec.const (1 : ℤ)).pair hpow).to_comp).of_eq
    fun n ↦ by rw [Int.cast_one, Nat.cast_pow, Nat.cast_ofNat]

/-- Left-folding a computable step function over a computable list is computable. -/
theorem computable_list_foldl {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} {h : α → σ × β → σ}
    (hf : _root_.Computable f) (hg : _root_.Computable g) (hh : _root_.Computable₂ h) :
    _root_.Computable fun a ↦ (f a).foldl (fun s b ↦ h a (s, b)) (g a) := by
  open _root_.Computable in
  have hget := list_getElem?.comp (hf.comp fst) (fst.comp (snd (α := α) (β := ℕ × σ)))
  have hstep1 : _root_.Computable fun p : α × (ℕ × σ) ↦
      match (f p.1)[p.2.1]? with
      | none => p.2.2
      | some b => h p.1 (p.2.2, b) :=
    (option_casesOn hget (snd.comp snd)
      (hh.comp (fst.comp fst) ((snd.comp (snd.comp fst)).pair snd)).to₂).of_eq fun p ↦ by
        cases (f p.1)[p.2.1]? <;> rfl
  refine (nat_rec (list_length.comp hf) hg hstep1.to₂).of_eq fun a ↦ ?_
  have hind : ∀ k ≤ (f a).length,
      Nat.rec (g a) (fun i s ↦ match (f a)[i]? with | none => s | some b => h a (s, b)) k =
        ((f a).take k).foldl (fun s b ↦ h a (s, b)) (g a) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hklt : k < (f a).length := by omega
      have htk : (f a).take (k + 1) = (f a).take k ++ [(f a)[k]] := by simp
      change (match (f a)[k]? with | none => _ | some b => _) = _
      rw [List.getElem?_eq_getElem hklt, ih (by omega), htk, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
  simpa using hind (f a).length le_rfl

/-- Mapping a computable two-argument function over a computable list is computable. -/
theorem computable_list_map {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → σ}
    (hf : _root_.Computable f) (hg : _root_.Computable₂ g) :
    _root_.Computable fun a ↦ (f a).map (g a) := by
  have hstep : _root_.Computable₂ fun (a : α) (sb : List σ × β) ↦ sb.1 ++ [g a sb.2] :=
    (_root_.Computable.list_concat.comp (_root_.Computable.fst.comp _root_.Computable.snd)
      (hg.comp _root_.Computable.fst (_root_.Computable.snd.comp _root_.Computable.snd))).to₂
  refine (computable_list_foldl hf (_root_.Computable.const ([] : List σ)) hstep).of_eq
    fun a ↦ ?_
  have h : ∀ (l : List β) (acc : List σ),
      l.foldl (fun s b ↦ s ++ [g a b]) acc = acc ++ l.map (g a) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons b bs ih => intro acc; rw [List.foldl_cons, ih, List.append_assoc]; rfl
  simpa using h (f a) []

/-! ### 2. Step-counted oracle algorithms and bridge to `Cslib.FreeM` -/

/-- Canonical `Cslib.FreeM` distance-query effect on a metric ground set `M`: querying `(a, b)`
returns the real distance `d(a, b) : ℝ`. -/
inductive DistQuery (M : Type*) : Type → Type _ where
  /-- Inspect the pairwise distance between `a` and `b`. -/
  | dist (a b : M) : DistQuery M ℝ

/-- Metric-space oracle answering `DistQuery.dist a b` with `@Dist.dist M m.toDist a b`. -/
def DistQuery.metricOracle (M : Type*) (m : MetricSpace M) : {ι : Type} → DistQuery M ι → ι
  | _, .dist a b => @Dist.dist M m.toDist a b

/-- Evaluating `DistQuery.metricOracle` on `.dist a b` returns `d(a, b)`. -/
@[simp]
theorem DistQuery.metricOracle_dist (M : Type*) (m : MetricSpace M) (a b : M) :
    DistQuery.metricOracle M m (.dist a b) = @Dist.dist M m.toDist a b := by
  rfl

/-- Deterministic step-counted oracle decision tree over query domain `Q`, answer type `α`, and
result type `R`: halts with `pure r`, charges `c` internal computation steps with `step c k`, or
queries `q : Q` (charging 1 query and 1 step) and branches via `k : α → OracleAlg Q α R`. -/
inductive OracleAlg (Q α R : Type*) : Type _ where
  /-- Halt immediately and return `r : R`. -/
  | pure (r : R) : OracleAlg Q α R
  /-- Record `c` internal computation steps and continue with `k`. -/
  | step (c : ℕ) (k : OracleAlg Q α R) : OracleAlg Q α R
  /-- Issue query `q : Q` and branch on its answer `a : α`. -/
  | query (q : Q) (k : α → OracleAlg Q α R) : OracleAlg Q α R

namespace OracleAlg

section General

variable {Q Q' α R R' S : Type*}

/-- Evaluate `A` against an oracle `f : Q → α`. -/
@[expose] def run : OracleAlg Q α R → (Q → α) → R
  | .pure r, _ => r
  | .step _ k, f => k.run f
  | .query q k, f => (k (f q)).run f

@[simp]
theorem run_pure (r : R) (f : Q → α) : (OracleAlg.pure r : OracleAlg Q α R).run f = r := by rfl

@[simp]
theorem run_step (c : ℕ) (k : OracleAlg Q α R) (f : Q → α) :
    (OracleAlg.step c k).run f = k.run f := by rfl

@[simp]
theorem run_query (q : Q) (k : α → OracleAlg Q α R) (f : Q → α) :
    (OracleAlg.query q k).run f = (k (f q)).run f := by rfl

/-- Number of oracle queries issued by `A` against `f : Q → α`. -/
@[expose] def queries : OracleAlg Q α R → (Q → α) → ℕ
  | .pure _, _ => 0
  | .step _ k, f => k.queries f
  | .query q k, f => 1 + (k (f q)).queries f

@[simp]
theorem queries_pure (r : R) (f : Q → α) :
    (OracleAlg.pure r : OracleAlg Q α R).queries f = 0 := by rfl

@[simp]
theorem queries_step (c : ℕ) (k : OracleAlg Q α R) (f : Q → α) :
    (OracleAlg.step c k).queries f = k.queries f := by rfl

@[simp]
theorem queries_query (q : Q) (k : α → OracleAlg Q α R) (f : Q → α) :
    (OracleAlg.query q k).queries f = 1 + (k (f q)).queries f := by rfl

/-- Total execution steps incurred by `A` against `f : Q → α` (1 per query plus internal ticks). -/
@[expose] def steps : OracleAlg Q α R → (Q → α) → ℕ
  | .pure _, _ => 0
  | .step c k, f => c + k.steps f
  | .query q k, f => 1 + (k (f q)).steps f

@[simp]
theorem steps_pure (r : R) (f : Q → α) :
    (OracleAlg.pure r : OracleAlg Q α R).steps f = 0 := by rfl

@[simp]
theorem steps_step (c : ℕ) (k : OracleAlg Q α R) (f : Q → α) :
    (OracleAlg.step c k).steps f = c + k.steps f := by rfl

@[simp]
theorem steps_query (q : Q) (k : α → OracleAlg Q α R) (f : Q → α) :
    (OracleAlg.query q k).steps f = 1 + (k (f q)).steps f := by rfl

/-- Every execution of `A` issues at most as many queries as total execution steps. -/
theorem queries_le_steps (A : OracleAlg Q α R) (f : Q → α) : A.queries f ≤ A.steps f := by
  induction A with
  | pure _ => exact le_rfl
  | step c _ ih => exact ih.trans (Nat.le_add_left _ c)
  | query q _ ih => exact Nat.add_le_add_left (ih (f q)) 1

/-- Sequential composition of oracle decision trees. -/
def bind : OracleAlg Q α R → (R → OracleAlg Q α R') → OracleAlg Q α R'
  | .pure r, k => k r
  | .step c next, k => .step c (next.bind k)
  | .query q next, k => .query q fun a ↦ (next a).bind k

@[simp]
theorem pure_bind (r : R) (k : R → OracleAlg Q α R') :
    (OracleAlg.pure r : OracleAlg Q α R).bind k = k r := by rfl

@[simp]
theorem step_bind (c : ℕ) (next : OracleAlg Q α R) (k : R → OracleAlg Q α R') :
    (OracleAlg.step c next).bind k = .step c (next.bind k) := by rfl

@[simp]
theorem query_bind (q : Q) (next : α → OracleAlg Q α R) (k : R → OracleAlg Q α R') :
    (OracleAlg.query q next).bind k = .query q (fun a ↦ (next a).bind k) := by rfl

@[simp]
theorem run_bind (A : OracleAlg Q α R) (k : R → OracleAlg Q α R') (f : Q → α) :
    (A.bind k).run f = (k (A.run f)).run f := by
  induction A with
  | pure _ => rfl
  | step _ _ ih => exact ih
  | query q _ ih => exact ih (f q)

@[simp]
theorem queries_bind (A : OracleAlg Q α R) (k : R → OracleAlg Q α R') (f : Q → α) :
    (A.bind k).queries f = A.queries f + (k (A.run f)).queries f := by
  induction A with
  | pure _ => simp
  | step _ _ ih => exact ih
  | query q _ ih => simp [ih (f q), Nat.add_assoc]

@[simp]
theorem steps_bind (A : OracleAlg Q α R) (k : R → OracleAlg Q α R') (f : Q → α) :
    (A.bind k).steps f = A.steps f + (k (A.run f)).steps f := by
  induction A with
  | pure _ => simp
  | step _ _ ih => simp [ih, Nat.add_assoc]
  | query q _ ih => simp [ih (f q), Nat.add_assoc]

/-- Ordered transcript of queries issued along the execution path of `A` against `f : Q → α`. -/
@[expose] def queryList : OracleAlg Q α R → (Q → α) → List Q
  | .pure _, _ => []
  | .step _ k, f => k.queryList f
  | .query q k, f => q :: (k (f q)).queryList f

@[simp]
theorem queryList_pure (r : R) (f : Q → α) :
    (OracleAlg.pure r : OracleAlg Q α R).queryList f = [] := by rfl

@[simp]
theorem queryList_step (c : ℕ) (k : OracleAlg Q α R) (f : Q → α) :
    (OracleAlg.step c k).queryList f = k.queryList f := by rfl

@[simp]
theorem queryList_query (q : Q) (k : α → OracleAlg Q α R) (f : Q → α) :
    (OracleAlg.query q k).queryList f = q :: (k (f q)).queryList f := by rfl

/-- The length of `A.queryList f` equals `A.queries f`. -/
@[simp]
theorem length_queryList (A : OracleAlg Q α R) (f : Q → α) :
    (A.queryList f).length = A.queries f := by
  induction A with
  | pure _ => rfl
  | step _ _ ih => exact ih
  | query q _ ih => simp [ih (f q), Nat.add_comm]

/-- Sequential composition concatenates query transcripts along the execution path. -/
@[simp]
theorem queryList_bind (A : OracleAlg Q α R) (k : R → OracleAlg Q α R') (f : Q → α) :
    (A.queryList f) ++ (k (A.run f)).queryList f = (A.bind k).queryList f := by
  induction A with
  | pure _ => rfl
  | step _ _ ih => exact ih
  | query q _ ih => simp [← ih (f q)]

/-- Map both the query domain (`g : Q → Q'`) and return value (`h : R → R'`) of a decision tree. -/
def mapDomain (g : Q → Q') (h : R → R') : OracleAlg Q α R → OracleAlg Q' α R'
  | .pure r => .pure (h r)
  | .step c k => .step c (k.mapDomain g h)
  | .query q k => .query (g q) fun a ↦ (k a).mapDomain g h

@[simp]
theorem run_mapDomain (g : Q → Q') (h : R → R') (A : OracleAlg Q α R) (f : Q' → α) :
    (A.mapDomain g h).run f = h (A.run (f ∘ g)) := by
  induction A with
  | pure _ => rfl
  | step _ _ ih => exact ih
  | query q _ ih => exact ih (f (g q))

@[simp]
theorem queries_mapDomain (g : Q → Q') (h : R → R') (A : OracleAlg Q α R) (f : Q' → α) :
    (A.mapDomain g h).queries f = A.queries (f ∘ g) := by
  induction A with
  | pure _ => rfl
  | step _ _ ih => exact ih
  | query q _ ih => exact congrArg (1 + ·) (ih (f (g q)))

@[simp]
theorem steps_mapDomain (g : Q → Q') (h : R → R') (A : OracleAlg Q α R) (f : Q' → α) :
    (A.mapDomain g h).steps f = A.steps (f ∘ g) := by
  induction A with
  | pure _ => rfl
  | step c _ ih => exact congrArg (c + ·) ih
  | query q _ ih => exact congrArg (1 + ·) (ih (f (g q)))

@[simp]
theorem queryList_mapDomain (g : Q → Q') (h : R → R') (A : OracleAlg Q α R) (f : Q' → α) :
    (A.mapDomain g h).queryList f = (A.queryList (f ∘ g)).map g := by
  induction A with
  | pure _ => rfl
  | step _ _ ih => exact ih
  | query q _ ih => exact congrArg (g q :: ·) (ih (f (g q)))

private lemma eq_on_queryList_inv {A : OracleAlg Q α R} {f₁ f₂ : Q → α}
    (h : ∀ q ∈ A.queryList f₁, f₁ q = f₂ q) :
    A.queryList f₁ = A.queryList f₂ ∧ A.run f₁ = A.run f₂ ∧ A.steps f₁ = A.steps f₂ := by
  induction A with
  | pure _ => exact ⟨rfl, rfl, rfl⟩
  | step c _ ih =>
    obtain ⟨hql, hr, hs⟩ := ih h
    exact ⟨hql, hr, congrArg (c + ·) hs⟩
  | query q _ ih =>
    rw [queryList_query] at h
    have hq := h q List.mem_cons_self
    obtain ⟨hql, hr, hs⟩ := ih (f₁ q) fun q' hq' ↦ h q' (List.mem_cons_of_mem q hq')
    simp only [queryList_query, run_query, steps_query, ← hq]
    exact ⟨congrArg (q :: ·) hql, hr, congrArg (1 + ·) hs⟩

/-- Oracles agreeing on `A.queryList f₁` induce identical query transcripts. -/
theorem queryList_congr {A : OracleAlg Q α R} {f₁ f₂ : Q → α}
    (h : ∀ q ∈ A.queryList f₁, f₁ q = f₂ q) : A.queryList f₁ = A.queryList f₂ :=
  (eq_on_queryList_inv h).1

/-- Oracles agreeing on `A.queryList f₁` yield identical outputs. -/
theorem run_congr {A : OracleAlg Q α R} {f₁ f₂ : Q → α}
    (h : ∀ q ∈ A.queryList f₁, f₁ q = f₂ q) : A.run f₁ = A.run f₂ :=
  (eq_on_queryList_inv h).2.1

/-- Oracles agreeing on `A.queryList f₁` yield identical query counts. -/
theorem queries_congr {A : OracleAlg Q α R} {f₁ f₂ : Q → α}
    (h : ∀ q ∈ A.queryList f₁, f₁ q = f₂ q) : A.queries f₁ = A.queries f₂ := by
  rw [← length_queryList, ← length_queryList, queryList_congr h]

/-- Execute `A` interactively against a stateful adversary `adv : S → Q → α × S` from state `s`,
returning `(output, transcript, finalState)`. -/
@[expose] def runWithAdversary : OracleAlg Q α R → (S → Q → α × S) → S → R × List (Q × α) × S
  | .pure r, _, s => (r, [], s)
  | .step _ k, adv, s => k.runWithAdversary adv s
  | .query q k, adv, s =>
    let res := adv s q
    let next := (k res.1).runWithAdversary adv res.2
    (next.1, (q, res.1) :: next.2.1, next.2.2)

@[simp]
theorem runWithAdversary_pure (r : R) (adv : S → Q → α × S) (s : S) :
    (OracleAlg.pure r : OracleAlg Q α R).runWithAdversary adv s = (r, [], s) := by rfl

@[simp]
theorem runWithAdversary_step (c : ℕ) (k : OracleAlg Q α R) (adv : S → Q → α × S) (s : S) :
    (OracleAlg.step c k).runWithAdversary adv s = k.runWithAdversary adv s := by rfl

@[simp]
theorem runWithAdversary_query (q : Q) (k : α → OracleAlg Q α R) (adv : S → Q → α × S) (s : S) :
    (OracleAlg.query q k).runWithAdversary adv s =
      let res := adv s q
      let next := (k res.1).runWithAdversary adv res.2
      (next.1, (q, res.1) :: next.2.1, next.2.2) := by
  rfl

/-- Executing `A.bind k` against a stateful adversary threads the intermediate output and state
through `k`. -/
theorem runWithAdversary_bind (A : OracleAlg Q α R) (k : R → OracleAlg Q α R')
    (adv : S → Q → α × S) (s₀ : S) :
    let r₁ := A.runWithAdversary adv s₀
    let r₂ := (k r₁.1).runWithAdversary adv r₁.2.2
    (A.bind k).runWithAdversary adv s₀ = (r₂.1, r₁.2.1 ++ r₂.2.1, r₂.2.2) := by
  induction A generalizing s₀ with
  | pure _ => rfl
  | step _ _ ih => exact ih s₀
  | query q _ ih =>
    simp only [query_bind, runWithAdversary_query, ih (adv s₀ q).1 (adv s₀ q).2, List.cons_append]

/-- Adversary consistency theorem: if an oracle `f : Q → α` agrees with every `(q, a)` recorded in
the adversary transcript of `A.runWithAdversary adv s₀`, then `A.run f`, `A.queryList f`, and
`A.queries f` agree with the adversary run. -/
theorem runWithAdversary_consistent {A : OracleAlg Q α R}
    {adv : S → Q → α × S} {s₀ : S} {res : R × List (Q × α) × S} {f : Q → α}
    (hres : res = A.runWithAdversary adv s₀) (hf : ∀ p ∈ res.2.1, f p.1 = p.2) :
    A.run f = res.1 ∧ A.queryList f = res.2.1.map Prod.fst ∧ A.queries f = res.2.1.length := by
  subst hres
  suffices A.run f = (A.runWithAdversary adv s₀).1 ∧
      A.queryList f = (A.runWithAdversary adv s₀).2.1.map Prod.fst from
    ⟨this.1, this.2, by rw [← length_queryList, this.2, List.length_map]⟩
  induction A generalizing s₀ with
  | pure _ => exact ⟨rfl, rfl⟩
  | step _ _ ih => exact ih hf
  | query q _ ih =>
    rw [runWithAdversary_query] at hf ⊢
    obtain ⟨hr, hql⟩ := ih (adv s₀ q).1 fun p hp ↦ hf p (List.mem_cons_of_mem _ hp)
    rw [run_query, queryList_query, hf (q, (adv s₀ q).1) List.mem_cons_self, List.map_cons]
    exact ⟨hr, congrArg (q :: ·) hql⟩

/-- An oracle algorithm `A` is nonadaptive if its `i`-th query is independent of all previous
answers (`median_lower_bound_few_queries.tex:194-201`). -/
@[expose] def IsNonadaptive (A : OracleAlg Q α R) : Prop :=
  ∀ (f₁ f₂ : Q → α) (i : ℕ), (A.queryList f₁)[i]? = (A.queryList f₂)[i]?

/-- Nonadaptivity is equivalent to the full query transcript being independent of the oracle. -/
theorem isNonadaptive_iff_queryList_eq (A : OracleAlg Q α R) :
    A.IsNonadaptive ↔ ∀ f₁ f₂ : Q → α, A.queryList f₁ = A.queryList f₂ :=
  ⟨fun h f₁ f₂ ↦ List.ext_getElem? (h f₁ f₂), fun h f₁ f₂ i ↦ by rw [h f₁ f₂]⟩

/-- Domain mapping preserves nonadaptivity. -/
theorem IsNonadaptive.mapDomain {A : OracleAlg Q α R} (hA : A.IsNonadaptive)
    (g : Q → Q') (h : R → R') : (A.mapDomain g h).IsNonadaptive := by
  rw [isNonadaptive_iff_queryList_eq] at hA ⊢
  intro f₁ f₂
  rw [queryList_mapDomain, queryList_mapDomain, hA (f₁ ∘ g) (f₂ ∘ g)]

/-- Nonadaptive batch constructor issuing `qs : List Q` and post-processing the answer list via a
step-counted `Cslib.Algorithms.Lean.TimeM ℕ R` computation `combine`. -/
@[expose] def ofNonadaptiveTimed : List Q → (List α → TimeM ℕ R) → OracleAlg Q α R
  | [], combine =>
    let res := combine []
    .step res.time (.pure res.ret)
  | q :: rest, combine =>
    .query q fun a ↦ ofNonadaptiveTimed rest fun as ↦ combine (a :: as)

@[simp]
theorem ofNonadaptiveTimed_nil (combine : List α → TimeM ℕ R) :
    ofNonadaptiveTimed ([] : List Q) combine =
      .step (combine []).time (.pure (combine []).ret) := by
  rfl

@[simp]
theorem ofNonadaptiveTimed_cons (q : Q) (rest : List Q) (combine : List α → TimeM ℕ R) :
    ofNonadaptiveTimed (q :: rest) combine =
      .query q fun a ↦ ofNonadaptiveTimed rest fun as ↦ combine (a :: as) := by
  rfl

@[simp]
theorem run_ofNonadaptiveTimed (qs : List Q) (combine : List α → TimeM ℕ R) (f : Q → α) :
    (ofNonadaptiveTimed qs combine).run f = (combine (qs.map f)).ret := by
  induction qs generalizing combine with
  | nil => rfl
  | cons q rest ih => exact ih (fun as ↦ combine (f q :: as))

@[simp]
theorem queryList_ofNonadaptiveTimed (qs : List Q) (combine : List α → TimeM ℕ R) (f : Q → α) :
    (ofNonadaptiveTimed qs combine).queryList f = qs := by
  induction qs generalizing combine with
  | nil => rfl
  | cons q rest ih => exact congrArg (q :: ·) (ih _)

@[simp]
theorem queries_ofNonadaptiveTimed (qs : List Q) (combine : List α → TimeM ℕ R) (f : Q → α) :
    (ofNonadaptiveTimed qs combine).queries f = qs.length := by
  rw [← length_queryList, queryList_ofNonadaptiveTimed]

@[simp]
theorem steps_ofNonadaptiveTimed (qs : List Q) (combine : List α → TimeM ℕ R) (f : Q → α) :
    (ofNonadaptiveTimed qs combine).steps f = qs.length + (combine (qs.map f)).time := by
  induction qs generalizing combine with
  | nil => simp
  | cons q rest ih =>
    simp only [ofNonadaptiveTimed_cons, steps_query, ih, List.map_cons, List.length_cons]
    omega

/-- Every `ofNonadaptiveTimed qs combine` decision tree is nonadaptive. -/
theorem isNonadaptive_ofNonadaptiveTimed (qs : List Q) (combine : List α → TimeM ℕ R) :
    (ofNonadaptiveTimed qs combine).IsNonadaptive := by
  rw [isNonadaptive_iff_queryList_eq]
  intro _ _
  simp

/-- Issue a fixed list of dummy/padding queries `qs : List Q` and then return `out : R`. -/
def issueQueriesThen (out : R) (qs : List Q) : OracleAlg Q α R :=
  ofNonadaptiveTimed qs fun _ ↦ ⟨out, 0⟩

@[simp]
theorem run_issueQueriesThen (out : R) (qs : List Q) (f : Q → α) :
    (issueQueriesThen (α := α) out qs).run f = out :=
  run_ofNonadaptiveTimed qs _ f

@[simp]
theorem queryList_issueQueriesThen (out : R) (qs : List Q) (f : Q → α) :
    (issueQueriesThen (α := α) out qs).queryList f = qs :=
  queryList_ofNonadaptiveTimed qs _ f

@[simp]
theorem queries_issueQueriesThen (out : R) (qs : List Q) (f : Q → α) :
    (issueQueriesThen (α := α) out qs).queries f = qs.length :=
  queries_ofNonadaptiveTimed qs _ f

end General

end OracleAlg

/-! ### 3. Metric distance-query evaluation and `Cslib.FreeM` equivalence -/

/-- Distance oracle `(x, y) ↦ d(x, y)` associated to `m : MetricSpace M`. -/
@[expose] def distOracle (M : Type*) (m : MetricSpace M) : M × M → ℝ :=
  fun p ↦ @dist M m.toDist p.1 p.2

@[simp]
theorem distOracle_apply (M : Type*) (m : MetricSpace M) (p : M × M) :
    distOracle M m p = @dist M m.toDist p.1 p.2 := by
  rfl

namespace OracleAlg

/-- Forget internal step ticks to obtain the underlying `Cslib.FreeM (DistQuery M) R` query tree. -/
def toFreeM {M : Type*} {R : Type} : OracleAlg (M × M) ℝ R → FreeM (DistQuery M) R
  | .pure r => Pure.pure r
  | .step _ k => k.toFreeM
  | .query (a, b) k => FreeM.lift (.dist a b) >>= fun d ↦ (k d).toFreeM

/-- Lift any `Cslib.FreeM (DistQuery M) R` distance-query program to `OracleAlg (M × M) ℝ R`. -/
def ofFreeM {M : Type*} {R : Type} : FreeM (DistQuery M) R → OracleAlg (M × M) ℝ R
  | .pure r => .pure r
  | .liftBind (.dist a b) cont => .query (a, b) fun d ↦ ofFreeM (cont d)

/-- Evaluate a distance-query algorithm `T` on `m : MetricSpace M`. -/
@[expose] def evalMetric {M R : Type*} (T : OracleAlg (M × M) ℝ R) (m : MetricSpace M) : R :=
  T.run (distOracle M m)

/-- Number of distance queries issued by `T` on `m : MetricSpace M`. -/
@[expose] def metricQueries {M R : Type*} (T : OracleAlg (M × M) ℝ R) (m : MetricSpace M) : ℕ :=
  T.queries (distOracle M m)

/-- Total execution steps (queries plus `TimeM` ticks) of `T` on `m : MetricSpace M`. -/
@[expose] def metricSteps {M R : Type*} (T : OracleAlg (M × M) ℝ R) (m : MetricSpace M) : ℕ :=
  T.steps (distOracle M m)

/-- Ordered list of point pairs queried by `T` on `m : MetricSpace M`. -/
@[expose] def metricQueryList {M R : Type*} (T : OracleAlg (M × M) ℝ R) (m : MetricSpace M) :
    List (M × M) :=
  T.queryList (distOracle M m)

/-- `toFreeM` preserves evaluation with `Cslib.FreeM.eval`. -/
@[simp]
theorem eval_toFreeM {M : Type*} {R : Type} (T : OracleAlg (M × M) ℝ R) (m : MetricSpace M) :
    T.toFreeM.eval (DistQuery.metricOracle M m) = T.evalMetric m := by
  induction T with
  | pure _ => rfl
  | step _ _ ih => exact ih
  | query q _ ih =>
    rcases q with ⟨a, b⟩
    simpa [toFreeM, evalMetric] using ih (@dist M m.toDist a b)

/-- `toFreeM` preserves query count with `Cslib.FreeM.countQueries`. -/
@[simp]
theorem countQueries_toFreeM {M : Type*} {R : Type} (T : OracleAlg (M × M) ℝ R)
    (m : MetricSpace M) :
    T.toFreeM.countQueries (DistQuery.metricOracle M m) = T.metricQueries m := by
  induction T with
  | pure _ => rfl
  | step _ _ ih => exact ih
  | query q k ih =>
    rcases q with ⟨a, b⟩
    change 1 + FreeM.countQueries (DistQuery.metricOracle M m) (k (distOracle M m (a, b))).toFreeM =
      1 + (k (distOracle M m (a, b))).metricQueries m
    exact congrArg (1 + ·) (ih (@dist M m.toDist a b))

/-- `ofFreeM` preserves evaluation with `Cslib.FreeM.eval`. -/
@[simp]
theorem evalMetric_ofFreeM {M : Type*} {R : Type} (P : FreeM (DistQuery M) R) (m : MetricSpace M) :
    (ofFreeM P).evalMetric m = P.eval (DistQuery.metricOracle M m) := by
  induction P with
  | pure _ => rfl
  | lift_bind op cont ih =>
    cases op with
    | dist a b =>
      change (ofFreeM (cont (@dist M m.toDist a b))).evalMetric m =
        FreeM.eval (DistQuery.metricOracle M m) (cont (@dist M m.toDist a b))
      exact ih (@dist M m.toDist a b)

/-- `ofFreeM` preserves query count with `Cslib.FreeM.countQueries`. -/
@[simp]
theorem metricQueries_ofFreeM {M : Type*} {R : Type} (P : FreeM (DistQuery M) R)
    (m : MetricSpace M) :
    (ofFreeM P).metricQueries m = P.countQueries (DistQuery.metricOracle M m) := by
  induction P with
  | pure _ => rfl
  | lift_bind op cont ih =>
    cases op with
    | dist a b =>
      change 1 + (ofFreeM (cont (@dist M m.toDist a b))).metricQueries m =
        1 + FreeM.countQueries (DistQuery.metricOracle M m) (cont (@dist M m.toDist a b))
      exact congrArg (1 + ·) (ih (@dist M m.toDist a b))

/-- Feed a rational distance transcript `hist : List ℚ` into a metric decision tree on `Fin n`,
returning `.inl z` if it halts with output `z` or `.inr (a, b)` for the next queried pair. -/
@[expose] def stepAtRatHistory {n : ℕ} : OracleAlg (Fin n × Fin n) ℝ (Fin n) → List ℚ → ℕ ⊕ (ℕ × ℕ)
  | .pure out, _ => .inl out.val
  | .step _ k, hist => k.stepAtRatHistory hist
  | .query (a, b) _, [] => .inr (a.val, b.val)
  | .query _ k, r :: rest => (k (r : ℝ)).stepAtRatHistory rest

@[simp]
theorem stepAtRatHistory_pure {n : ℕ} (out : Fin n) (hist : List ℚ) :
    (OracleAlg.pure out : OracleAlg (Fin n × Fin n) ℝ (Fin n)).stepAtRatHistory hist =
      .inl out.val := by
  rfl

@[simp]
theorem stepAtRatHistory_step {n : ℕ} (c : ℕ)
    (k : OracleAlg (Fin n × Fin n) ℝ (Fin n)) (hist : List ℚ) :
    (OracleAlg.step c k).stepAtRatHistory hist = k.stepAtRatHistory hist := by rfl

@[simp]
theorem stepAtRatHistory_query_nil {n : ℕ} (a b : Fin n)
    (k : ℝ → OracleAlg (Fin n × Fin n) ℝ (Fin n)) :
    (OracleAlg.query (a, b) k).stepAtRatHistory [] = .inr (a.val, b.val) := by rfl

@[simp]
theorem stepAtRatHistory_query_cons {n : ℕ} (q : Fin n × Fin n)
    (k : ℝ → OracleAlg (Fin n × Fin n) ℝ (Fin n)) (r : ℚ) (rest : List ℚ) :
    (OracleAlg.query q k).stepAtRatHistory (r :: rest) = (k (r : ℝ)).stepAtRatHistory rest := by
  rcases q with ⟨a, b⟩
  rfl

/-- Behavior of `stepAtRatHistory` on a nonadaptive timed batch algorithm `ofNonadaptiveTimed`. -/
theorem stepAtRatHistory_ofNonadaptiveTimed {n : ℕ} (qs : List (Fin n × Fin n))
    (combine : List ℝ → TimeM ℕ (Fin n)) (hist : List ℚ) :
    (ofNonadaptiveTimed qs combine).stepAtRatHistory hist =
      if h : hist.length < qs.length then
        .inr ((qs[hist.length]'h).1.val, (qs[hist.length]'h).2.val)
      else
        .inl (combine ((hist.take qs.length).map fun r : ℚ ↦ (r : ℝ))).ret.val := by
  induction qs generalizing combine hist with
  | nil => simp
  | cons q rest ih =>
    rcases q with ⟨a, b⟩
    cases hist with
    | nil => simp
    | cons r rs =>
      simp only [ofNonadaptiveTimed_cons, stepAtRatHistory_query_cons, ih, List.length_cons,
        Nat.add_lt_add_iff_right, List.getElem_cons_succ, List.take_succ_cons, List.map_cons]

/-- Restricting a metric decision tree along an index-preserving embedding `Fin s ↪ Fin n`
preserves `stepAtRatHistory`. -/
theorem stepAtRatHistory_embedFin {s n : ℕ} (hs : s ≤ n)
    (T : OracleAlg (Fin s × Fin s) ℝ (Fin s)) (hist : List ℚ) :
    let emb : Fin s → Fin n := fun i ↦ ⟨i.val, i.isLt.trans_le hs⟩
    (T.mapDomain (Prod.map emb emb) emb).stepAtRatHistory hist = T.stepAtRatHistory hist := by
  induction T generalizing hist with
  | pure _ => rfl
  | step _ _ ih => exact ih hist
  | query q _ ih =>
    rcases q with ⟨a, b⟩
    cases hist with
    | nil => rfl
    | cons r rs => exact ih (r : ℝ) rs

end OracleAlg

/-! ### 4. Uniform computable metric query algorithms and rational palettes -/

/-- Uniform rational-history transition function for a family of metric decision trees across
all point-set sizes `n : ℕ+`. -/
@[expose] def ratHistoryStepper (tree : ∀ n : ℕ+, OracleAlg (Fin n × Fin n) ℝ (Fin n)) :
    ℕ+ × List ℚ → ℕ ⊕ (ℕ × ℕ) :=
  fun p ↦ (tree p.1).stepAtRatHistory p.2

@[simp]
theorem ratHistoryStepper_apply (tree : ∀ n : ℕ+, OracleAlg (Fin n × Fin n) ℝ (Fin n))
    (p : ℕ+ × List ℚ) :
    ratHistoryStepper tree p = (tree p.1).stepAtRatHistory p.2 := by rfl

/-- Uniform deterministic distance-query algorithm for metric $1$-median across all finite
point-set sizes `n : ℕ+`, equipped with uniform Turing computability on rational transcripts. -/
@[ext]
structure MetricQueryAlg where
  /-- Decision tree on `Fin n` for each point-set size `n : ℕ+`. -/
  tree : ∀ n : ℕ+, OracleAlg (Fin n × Fin n) ℝ (Fin n)
  /-- Uniform computability of the rational-transcript transition function. -/
  computableStepper : _root_.Computable (ratHistoryStepper tree)

/-- Predicate asserting that `vals : List ℚ` encodes a valid `n × n` rational metric matrix. -/
@[expose] def IsRatMetricMatrix (n : ℕ) (vals : List ℚ) : Prop :=
  vals.length = n * n ∧
    (∀ i < n, ∀ j < n, (vals.getD (i * n + j) 0 = 0 ↔ i = j) ∧
      vals.getD (i * n + j) 0 = vals.getD (j * n + i) 0 ∧ 0 ≤ vals.getD (i * n + j) 0) ∧
    ∀ i < n, ∀ j < n, ∀ k < n,
      vals.getD (i * n + k) 0 ≤ vals.getD (i * n + j) 0 + vals.getD (j * n + k) 0

/-- Characterization of `IsRatMetricMatrix`. -/
theorem isRatMetricMatrix_iff (n : ℕ) (vals : List ℚ) :
    IsRatMetricMatrix n vals ↔
      vals.length = n * n ∧
        (∀ i < n, ∀ j < n, (vals.getD (i * n + j) 0 = 0 ↔ i = j) ∧
          vals.getD (i * n + j) 0 = vals.getD (j * n + i) 0 ∧ 0 ≤ vals.getD (i * n + j) 0) ∧
        ∀ i < n, ∀ j < n, ∀ k < n,
          vals.getD (i * n + k) 0 ≤ vals.getD (i * n + j) 0 + vals.getD (j * n + k) 0 :=
  Iff.rfl

/-- Decidability of `IsRatMetricMatrix`. -/
instance instDecidableIsRatMetricMatrix (n : ℕ) (vals : List ℚ) :
    Decidable (IsRatMetricMatrix n vals) := by
  rw [isRatMetricMatrix_iff]
  infer_instance

private lemma computable_nil_rat {α : Type*} [Primcodable α] :
    _root_.Computable fun _ : α ↦ ([] : List ℚ) :=
  (computable_list_map (_root_.Computable.const ([] : List ℕ))
    (computable_rat_ofNat.comp _root_.Computable.snd).to₂).of_eq fun _ ↦ rfl

private lemma computablePred_and {α : Type*} [Primcodable α] {P Q : α → Prop}
    (hP : ComputablePred P) (hQ : ComputablePred Q) : ComputablePred fun a ↦ P a ∧ Q a := by
  classical
  exact ((Primrec.and.to_comp.comp hP.decide hQ.decide).of_eq fun _ ↦ by simp).computablePred

private lemma computablePred_forall_lt {α : Type*} [Primcodable α] {b : α → ℕ} {P : α → ℕ → Prop}
    (hb : _root_.Computable b) (hP : ComputablePred fun p : α × ℕ ↦ P p.1 p.2) :
    ComputablePred fun a ↦ ∀ i < b a, P a i := by
  classical
  have hr := Primrec.list_range.to_comp.comp hb
  refine (Primrec.eq.decide.to_comp.comp (computable_list_map hr hP.decide.to₂)
    (computable_list_map hr (_root_.Computable.const true).to₂)).computablePred.of_eq
    fun _ ↦ ?_
  dsimp only
  rw [List.map_eq_map_iff]
  simp

private def ratMatEntry (p : ℕ × List ℚ) (i j : ℕ) : ℚ :=
  p.2.getD (i * p.1 + j) 0

private lemma computable_ratMatEntry :
    _root_.Computable fun q : (ℕ × List ℚ) × (ℕ × ℕ) ↦ ratMatEntry q.1 q.2.1 q.2.2 :=
  (Primrec.list_getD (0 : ℚ)).to_comp.comp (_root_.Computable.snd.comp _root_.Computable.fst)
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp
      (_root_.Computable.fst.comp _root_.Computable.snd)
      (_root_.Computable.fst.comp _root_.Computable.fst))
      (_root_.Computable.snd.comp _root_.Computable.snd))

/-- `IsRatMetricMatrix` is a computable predicate on `ℕ × List ℚ`. -/
theorem computablePred_isRatMetricMatrix :
    ComputablePred fun p : ℕ × List ℚ ↦ IsRatMetricMatrix p.1 p.2 := by
  open _root_.Computable in
  have hlen := (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
    (Primrec.nat_mul.comp Primrec.fst Primrec.fst)).computablePred (α := ℕ × List ℚ)
  have hzero : _root_.Computable fun _ : ((ℕ × List ℚ) × ℕ) × ℕ ↦ (0 : ℚ) :=
    computable_rat_ofNat.comp (const 0)
  have hp_in : ComputablePred fun q : ((ℕ × List ℚ) × ℕ) × ℕ ↦
      (ratMatEntry q.1.1 q.1.2 q.2 = 0 ↔ q.1.2 = q.2) ∧
      ratMatEntry q.1.1 q.1.2 q.2 = ratMatEntry q.1.1 q.2 q.1.2 ∧
      0 ≤ ratMatEntry q.1.1 q.1.2 q.2 := by
    have heij := computable_ratMatEntry.comp ((fst.comp fst).pair ((snd.comp fst).pair snd))
    have heji := computable_ratMatEntry.comp ((fst.comp fst).pair (snd.pair (snd.comp fst)))
    have hz : ComputablePred fun q : ((ℕ × List ℚ) × ℕ) × ℕ ↦
        ratMatEntry q.1.1 q.1.2 q.2 = 0 ↔ q.1.2 = q.2 :=
      ((Primrec.eq.decide.to_comp.comp (Primrec.eq.decide.to_comp.comp heij hzero)
        (Primrec.eq.decide.to_comp.comp (snd.comp fst) snd)).of_eq fun _ ↦ by simp).computablePred
    exact computablePred_and hz (computablePred_and
      (Primrec.eq.decide.to_comp.comp heij heji).computablePred
      (computablePred_rat_le.decide.comp (hzero.pair heij)).computablePred)
  have ht_in : ComputablePred fun q : (((ℕ × List ℚ) × ℕ) × ℕ) × ℕ ↦
      ratMatEntry q.1.1.1 q.1.1.2 q.2 ≤
        ratMatEntry q.1.1.1 q.1.1.2 q.1.2 + ratMatEntry q.1.1.1 q.1.2 q.2 := by
    have hfp : _root_.Computable (fun q : (((ℕ × List ℚ) × ℕ) × ℕ) × ℕ ↦ q.1.1.1) :=
      fst.comp (fst.comp fst)
    have hfi : _root_.Computable (fun q : (((ℕ × List ℚ) × ℕ) × ℕ) × ℕ ↦ q.1.1.2) :=
      snd.comp (fst.comp fst)
    have hfj : _root_.Computable (fun q : (((ℕ × List ℚ) × ℕ) × ℕ) × ℕ ↦ q.1.2) := snd.comp fst
    exact (computablePred_rat_le.decide.comp
      ((computable_ratMatEntry.comp (hfp.pair (hfi.pair snd))).pair
        (computable_rat_add.comp
          (computable_ratMatEntry.comp (hfp.pair (hfi.pair hfj)))
          (computable_ratMatEntry.comp (hfp.pair (hfj.pair snd)))))).computablePred
  exact computablePred_and hlen (computablePred_and
    (computablePred_forall_lt fst (computablePred_forall_lt (fst.comp fst) hp_in))
    (computablePred_forall_lt fst (computablePred_forall_lt (fst.comp fst)
      (computablePred_forall_lt (fst.comp (fst.comp fst)) ht_in))))

/-- Construct the `MetricSpace (Fin n)` induced by a valid rational metric matrix. -/
@[instance_reducible]
noncomputable def ratMatrixMetricSpace {n : ℕ} {vals : List ℚ}
    (h : IsRatMetricMatrix n vals) : MetricSpace (Fin n) where
  dist a b := (vals.getD (a.val * n + b.val) 0 : ℝ)
  dist_self a := by exact_mod_cast (h.2.1 a.val a.isLt a.val a.isLt).1.mpr rfl
  dist_comm a b := by exact_mod_cast (h.2.1 a.val a.isLt b.val b.isLt).2.1
  dist_triangle a b c := by exact_mod_cast h.2.2 a.val a.isLt b.val b.isLt c.val c.isLt
  eq_of_dist_eq_zero {a b} hab :=
    Fin.ext ((h.2.1 a.val a.isLt b.val b.isLt).1.mp (by exact_mod_cast hab))

@[simp]
theorem dist_ratMatrixMetricSpace {n : ℕ} {vals : List ℚ} (h : IsRatMetricMatrix n vals)
    (a b : Fin n) :
    @dist (Fin n) (ratMatrixMetricSpace h).toDist a b = (vals.getD (a.val * n + b.val) 0 : ℝ) := by
  rfl

/-- Exhaustive enumeration of all lists of length `m` with entries drawn from `pal : List ℚ`. -/
def allTupleLists : ℕ → List ℚ → List (List ℚ)
  | 0, _ => [[]]
  | m + 1, pal => pal.flatMap fun r ↦ (allTupleLists m pal).map (r :: ·)

@[simp]
theorem allTupleLists_zero (pal : List ℚ) : allTupleLists 0 pal = [[]] := by rfl

@[simp]
theorem allTupleLists_succ (m : ℕ) (pal : List ℚ) :
    allTupleLists (m + 1) pal = pal.flatMap fun r ↦ (allTupleLists m pal).map (r :: ·) := by rfl

/-- Membership characterization for `allTupleLists m pal`. -/
theorem mem_allTupleLists_iff {l : List ℚ} {m : ℕ} {pal : List ℚ} :
    l ∈ allTupleLists m pal ↔ l.length = m ∧ ∀ x ∈ l, x ∈ pal := by
  induction m generalizing l with
  | zero =>
    simp only [allTupleLists_zero, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, fun _ hx ↦ by simp [h] at hx⟩, fun ⟨h, _⟩ ↦ h⟩
  | succ m ih =>
    rw [allTupleLists_succ, List.mem_flatMap]
    cases l with
    | nil => simp
    | cons r t =>
      simp only [List.mem_map, List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff,
        List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨_, hr', _, ht', rfl, rfl⟩ ↦ ⟨(ih.mp ht').1, hr', (ih.mp ht').2⟩,
        fun ⟨hlen, hr, ht⟩ ↦ ⟨r, hr, t, ih.mpr ⟨hlen, ht⟩, rfl, rfl⟩⟩

/-- `allTupleLists` is computable on `ℕ × List ℚ`. -/
theorem computable_allTupleLists :
    _root_.Computable fun p : ℕ × List ℚ ↦ allTupleLists p.1 p.2 := by
  have hcons : Primrec₂ (fun (q : ((ℕ × List ℚ) × (ℕ × List (List ℚ))) × ℚ) (t : List ℚ) ↦
      q.2 :: t) := (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hinner : Primrec₂ (fun (p : (ℕ × List ℚ) × (ℕ × List (List ℚ))) (r : ℚ) ↦
      p.2.2.map (r :: ·)) :=
    (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) hcons).to₂
  have hstep : Primrec₂ fun (a : ℕ × List ℚ) (ih : ℕ × List (List ℚ)) ↦
      a.2.flatMap fun r ↦ ih.2.map (r :: ·) :=
    (Primrec.list_flatMap (Primrec.snd.comp Primrec.fst) hinner).to₂
  have hnil : Primrec fun _ : ℕ × List ℚ ↦ ([[]] : List (List ℚ)) :=
    Primrec.list_cons.comp (Primrec.const ([] : List ℚ)) (Primrec.const ([] : List (List ℚ)))
  exact ((Primrec.nat_rec' Primrec.fst hnil hstep).of_eq fun ⟨m, _⟩ ↦ by
    induction m with
    | zero => rfl
    | succ m ih => simp [allTupleLists_succ, ih]).to_comp

private def buildRatHist (step : List ℚ → ℕ ⊕ (ℕ × ℕ)) (lookup : ℕ × ℕ → ℚ) : ℕ → List ℚ
  | 0 => []
  | t + 1 =>
    let h := buildRatHist step lookup t
    match step h with
    | .inl _ => h
    | .inr ab => h ++ [lookup ab]

private lemma buildRatHist_succ (step : List ℚ → ℕ ⊕ (ℕ × ℕ)) (lookup : ℕ × ℕ → ℚ) (t : ℕ) :
    buildRatHist step lookup (t + 1) = match step (buildRatHist step lookup t) with
      | .inl _ => buildRatHist step lookup t
      | .inr ab => buildRatHist step lookup t ++ [lookup ab] := rfl

private lemma isLeft_stepAtRatHistory_buildRatHist_iff {n : ℕ}
    (T : OracleAlg (Fin n × Fin n) ℝ (Fin n)) (lookup : ℕ × ℕ → ℚ)
    (g : Fin n × Fin n → ℚ) (hlg : ∀ a b : Fin n, lookup (a.val, b.val) = g (a, b)) (t : ℕ) :
    ((T.stepAtRatHistory (buildRatHist T.stepAtRatHistory lookup t)).isLeft = true) ↔
      T.queries (fun p ↦ (g p : ℝ)) ≤ t := by
  induction T generalizing t with
  | pure out =>
    have hp : ∀ m, buildRatHist
        (OracleAlg.pure out : OracleAlg (Fin n × Fin n) ℝ (Fin n)).stepAtRatHistory lookup m =
        [] := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => simp [buildRatHist_succ, ih]
    simp [hp]
  | step c next ih =>
    rw [show (OracleAlg.step c next).stepAtRatHistory = next.stepAtRatHistory from
      funext (OracleAlg.stepAtRatHistory_step c next), OracleAlg.queries_step]
    exact ih t
  | query q k ih =>
    rcases q with ⟨a, b⟩
    cases t with
    | zero => simp [buildRatHist]
    | succ t =>
      have hqs : ∀ m, buildRatHist (OracleAlg.query (a, b) k).stepAtRatHistory lookup (m + 1) =
          lookup (a.val, b.val) ::
            buildRatHist (k (lookup (a.val, b.val) : ℝ)).stepAtRatHistory lookup m := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [buildRatHist_succ, ihm, OracleAlg.stepAtRatHistory_query_cons, buildRatHist_succ]
          cases (k (lookup (a.val, b.val) : ℝ)).stepAtRatHistory _ <;> rfl
      rw [hqs, OracleAlg.stepAtRatHistory_query_cons, OracleAlg.queries_query, hlg a b]
      exact (ih (g (a, b) : ℝ) t).trans (by omega)

/-- Worst-case query count of `A : MetricQueryAlg` on `Fin n` over all metrics with entries in
`palette n` (`median_lower_bound_few_queries.tex:1595-1604`). -/
def maxQueriesOnPalette (A : MetricQueryAlg) (palette : ℕ+ → List ℚ) (n : ℕ+) : ℕ :=
  (((allTupleLists ((n : ℕ) * n) (palette n)).filter fun v ↦ decide (IsRatMetricMatrix n v)).map
    fun vals ↦ (A.tree n).queries fun p ↦ (vals.getD (p.1.val * n + p.2.val) 0 : ℝ)).foldl max 0

private lemma computable_queries_ratMatrix (A : MetricQueryAlg) :
    _root_.Computable fun p : ℕ+ × List ℚ ↦
      (A.tree p.1).queries fun q ↦ (p.2.getD (q.1.val * p.1 + q.2.val) 0 : ℝ) := by
  open _root_.Computable in
  let lkp (p : ℕ+ × List ℚ) (ab : ℕ × ℕ) : ℚ := p.2.getD (ab.1 * (p.1 : ℕ) + ab.2) 0
  have hlkp :
      _root_.Computable fun q : ((ℕ+ × List ℚ) × (ℕ × List ℚ)) × (ℕ × ℕ) ↦ lkp q.1.1 q.2 :=
    (Primrec.list_getD (0 : ℚ)).to_comp.comp (snd.comp (fst.comp fst))
      (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (fst.comp snd)
        (computable_pnat_val.comp (fst.comp (fst.comp fst)))) (snd.comp snd))
  have hstepH : _root_.Computable₂ fun (x : (ℕ+ × List ℚ) × ℕ) (ih : ℕ × List ℚ) ↦
      Sum.casesOn (motive := fun _ ↦ List ℚ) (ratHistoryStepper A.tree (x.1.1, ih.2))
        (fun _ ↦ ih.2) (fun ab ↦ ih.2 ++ [lkp x.1 ab]) := by
    have hcall := A.computableStepper.comp
      ((fst.comp (fst.comp (fst (α := (ℕ+ × List ℚ) × ℕ) (β := ℕ × List ℚ)))).pair (snd.comp snd))
    exact (sumCasesOn hcall (snd.comp (snd.comp fst)).to₂
      (list_concat.comp (snd.comp (snd.comp fst))
        (hlkp.comp (((fst.comp (fst.comp fst)).pair (snd.comp fst)).pair snd))).to₂).to₂
  have hbuild : _root_.Computable fun x : (ℕ+ × List ℚ) × ℕ ↦
      buildRatHist (A.tree x.1.1).stepAtRatHistory (lkp x.1) x.2 := by
    refine (nat_rec snd (computable_nil_rat (α := (ℕ+ × List ℚ) × ℕ)) hstepH).of_eq fun ⟨p, t⟩ ↦ ?_
    induction t with
    | zero => rfl
    | succ t ih =>
      dsimp only [buildRatHist, ratHistoryStepper] at ih ⊢
      rw [ih]
      cases (A.tree p.1).stepAtRatHistory _ <;> rfl
  let P (p : ℕ+ × List ℚ) (t : ℕ) : Prop :=
    ((A.tree p.1).stepAtRatHistory (buildRatHist (A.tree p.1).stepAtRatHistory (lkp p) t)).isLeft =
      true
  have hP_comp : ComputablePred fun x : (ℕ+ × List ℚ) × ℕ ↦ P x.1 x.2 :=
    ((sumCasesOn (A.computableStepper.comp ((fst.comp fst).pair hbuild))
      (const true).to₂ (const false).to₂).of_eq fun _ ↦ by
        dsimp only [P, ratHistoryStepper]
        cases (A.tree _).stepAtRatHistory _ <;> simp).computablePred
  have hP_iff : ∀ p t, P p t ↔
      (A.tree p.1).queries (fun q ↦ (p.2.getD (q.1.val * p.1 + q.2.val) 0 : ℝ)) ≤ t := fun p t ↦
    isLeft_stepAtRatHistory_buildRatHist_iff (A.tree p.1) (lkp p)
      (fun ab ↦ p.2.getD (ab.1.val * (p.1 : ℕ) + ab.2.val) 0) (fun _ _ ↦ rfl) t
  have hex : ∀ p : ℕ+ × List ℚ, ∃ t : ℕ, P p t := fun p ↦ ⟨_, (hP_iff p _).mpr le_rfl⟩
  exact (find hP_comp hex).of_eq fun p ↦ le_antisymm
    (Nat.find_min' (hex p) ((hP_iff p _).mpr le_rfl)) ((hP_iff p _).mp (Nat.find_spec (hex p)))

private lemma computable_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α → β → Bool}
    (hl : _root_.Computable l) (hp : _root_.Computable₂ p) :
    _root_.Computable fun a ↦ (l a).filter (p a) := by
  have hnil : _root_.Computable fun _ : α × β ↦ ([] : List β) :=
    (computable_list_map (_root_.Computable.const ([] : List ℕ))
      (_root_.Computable.snd.comp _root_.Computable.fst).to₂).of_eq fun _ ↦ rfl
  have hsingle : _root_.Computable₂ fun a b ↦ bif p a b then [b] else ([] : List β) :=
    (_root_.Computable.cond hp (_root_.Computable.list_cons.comp _root_.Computable.snd hnil)
      hnil).to₂
  refine (Primrec.list_flatten.to_comp.comp (computable_list_map hl hsingle)).of_eq
    fun a ↦ ?_
  induction l a with
  | nil => rfl
  | cons b _ ih => cases hpb : p a b <;> simp [hpb, ← ih]

/-- If `palette : ℕ+ → List ℚ` is computable, then `maxQueriesOnPalette A palette` is computable. -/
theorem computable_maxQueriesOnPalette (A : MetricQueryAlg) {palette : ℕ+ → List ℚ}
    (hpal : _root_.Computable palette) : _root_.Computable (maxQueriesOnPalette A palette) := by
  have hn := computable_pnat_val
  have htuples := computable_allTupleLists.comp ((Primrec.nat_mul.to_comp.comp hn hn).pair hpal)
  have hpred : _root_.Computable₂ fun (n : ℕ+) (v : List ℚ) ↦ decide (IsRatMetricMatrix n v) :=
    (computablePred_isRatMetricMatrix.decide.comp
      ((hn.comp _root_.Computable.fst).pair _root_.Computable.snd)).to₂
  have hmax : Primrec fun xs : List ℕ ↦ xs.foldl max 0 :=
    Primrec.list_foldl Primrec.id (Primrec.const 0)
      (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact hmax.to_comp.comp (computable_list_map (computable_list_filter htuples hpred)
    (computable_queries_ratMatrix A).to₂)

private lemma foldl_max_spec (xs : List ℕ) (init : ℕ) :
    (init ≤ xs.foldl max init ∧ ∀ x ∈ xs, x ≤ xs.foldl max init) ∧
      ∀ B, init ≤ B → (∀ x ∈ xs, x ≤ B) → xs.foldl max init ≤ B := by
  induction xs generalizing init with
  | nil => exact ⟨⟨le_rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩, fun _ h _ ↦ h⟩
  | cons a _ ih =>
    obtain ⟨⟨hi, hm⟩, hle⟩ := ih (max init a)
    exact ⟨⟨(le_max_left init a).trans hi, fun x hx ↦
      (List.mem_cons.mp hx).elim (fun h ↦ h ▸ (le_max_right init a).trans hi) (hm x)⟩,
      fun B hB hxs ↦ hle B (max_le hB (hxs a List.mem_cons_self))
        fun x hx ↦ hxs x (List.mem_cons_of_mem a hx)⟩

/-- If every pairwise distance of `m : MetricSpace (Fin n)` lies in `palette n`, then
`(A.tree n).metricQueries m ≤ maxQueriesOnPalette A palette n`. -/
theorem metricQueries_le_maxQueriesOnPalette (A : MetricQueryAlg) (palette : ℕ+ → List ℚ)
    (n : ℕ+) (m : MetricSpace (Fin n))
    (hm : ∀ a b : Fin n, ∃ q ∈ palette n, @dist (Fin n) m.toDist a b = (q : ℝ)) :
    (A.tree n).metricQueries m ≤ maxQueriesOnPalette A palette n := by
  classical
  let vals : List ℚ := List.ofFn fun k : Fin ((n : ℕ) * n) ↦
    (hm ⟨k.val / n, (Nat.div_lt_iff_lt_mul n.pos).mpr k.isLt⟩
      ⟨k.val % n, Nat.mod_lt k.val n.pos⟩).choose
  have hcast : ∀ (i j : ℕ) (hi : i < n) (hj : j < n),
      (vals.getD (i * n + j) 0 : ℝ) = @dist (Fin n) m.toDist ⟨i, hi⟩ ⟨j, hj⟩ := by
    intro i j hi hj
    have hlt : i * n + j < (n : ℕ) * n := (Nat.add_lt_add_left hj _).trans_le
      ((Nat.succ_mul i n).symm ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi))
    have hdiv : (i * n + j) / n = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right j i n.pos, Nat.div_eq_of_lt hj, Nat.zero_add]
    have hmod : (i * n + j) % n = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    have hlen : i * n + j < vals.length := by simpa only [vals, List.length_ofFn] using hlt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    simp only [vals, List.getElem_ofFn, hdiv, hmod]
    exact ((hm ⟨i, hi⟩ ⟨j, hj⟩).choose_spec.2).symm
  have hmat : IsRatMetricMatrix n vals := by
    refine ⟨by simp [vals], fun i hi j hj ↦ ⟨?_, ?_, ?_⟩, fun i hi j hj k hk ↦ ?_⟩
    · rw [← Rat.cast_inj (α := ℝ), Rat.cast_zero, hcast i j hi hj, @dist_eq_zero (Fin n) m,
        Fin.ext_iff]
    · rw [← Rat.cast_inj (α := ℝ), hcast i j hi hj, hcast j i hj hi,
        @dist_comm (Fin n) m.toPseudoMetricSpace]
    · rw [← Rat.cast_le (K := ℝ), Rat.cast_zero, hcast i j hi hj]
      exact @dist_nonneg (Fin n) m.toPseudoMetricSpace _ _
    · rw [← Rat.cast_le (K := ℝ), Rat.cast_add, hcast i k hi hk, hcast i j hi hj, hcast j k hj hk]
      exact @dist_triangle (Fin n) m.toPseudoMetricSpace _ _ _
  have hmem_filt : vals ∈ (allTupleLists ((n : ℕ) * n) (palette n)).filter
      (fun v ↦ decide (IsRatMetricMatrix n v)) := by
    refine List.mem_filter.mpr ⟨mem_allTupleLists_iff.mpr ⟨by simp [vals], ?_⟩, decide_eq_true hmat⟩
    intro x hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
    exact (hm _ _).choose_spec.1
  have horacle : distOracle (Fin n) m = fun p ↦ (vals.getD (p.1.val * n + p.2.val) 0 : ℝ) :=
    funext fun ⟨a, b⟩ ↦ (hcast a.val b.val a.isLt b.isLt).symm
  change (A.tree n).queries (distOracle (Fin n) m) ≤ maxQueriesOnPalette A palette n
  rw [horacle]
  exact (foldl_max_spec _ 0).1.2 _ (List.mem_map_of_mem hmem_filt)

/-- Any uniform worst-case metric query bound `B` on `Fin n` bounds `maxQueriesOnPalette`. -/
theorem maxQueriesOnPalette_le_of_forall_le {A : MetricQueryAlg} (palette : ℕ+ → List ℚ)
    {n : ℕ+} {B : ℕ} (hB : ∀ m : MetricSpace (Fin n), (A.tree n).metricQueries m ≤ B) :
    maxQueriesOnPalette A palette n ≤ B :=
  (foldl_max_spec _ 0).2 B (Nat.zero_le B) fun _ hx ↦ by
    obtain ⟨vals, hvals, rfl⟩ := List.mem_map.mp hx
    exact hB (ratMatrixMetricSpace (of_decide_eq_true (List.mem_filter.mp hvals).2))

/-! ### 5. Asymptotic query, step, and approximation predicates -/

/-- Uniform worst-case query bound `q : ℕ+ → ℕ` across `n : ℕ+` and `m : MetricSpace (Fin n)`. -/
@[expose] def HasQueryBoundFamily {R : ℕ+ → Type*}
    (alg : ∀ n : ℕ+, OracleAlg (Fin n × Fin n) ℝ (R n)) (q : ℕ+ → ℕ) : Prop :=
  ∀ (n : ℕ+) (m : MetricSpace (Fin n)), (alg n).metricQueries m ≤ q n

/-- Uniform worst-case step bound `s : ℕ+ → ℕ` across `n : ℕ+` and `m : MetricSpace (Fin n)`. -/
@[expose] def HasStepBoundFamily {R : ℕ+ → Type*}
    (alg : ∀ n : ℕ+, OracleAlg (Fin n × Fin n) ℝ (R n)) (s : ℕ+ → ℕ) : Prop :=
  ∀ (n : ℕ+) (m : MetricSpace (Fin n)), (alg n).metricSteps m ≤ s n

/-- Asymptotic $O(g(n))$ worst-case query complexity across `n : ℕ+`. -/
@[expose] def IsBigOQuery {R : ℕ+ → Type*}
    (alg : ∀ n : ℕ+, OracleAlg (Fin n × Fin n) ℝ (R n)) (g : ℕ+ → ℝ) : Prop :=
  ∃ q : ℕ+ → ℕ, HasQueryBoundFamily alg q ∧
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ+ ↦ (q n : ℝ)) g

/-- Asymptotic $o(g(n))$ worst-case query complexity across `n : ℕ+`. -/
@[expose] def IsLittleOQuery {R : ℕ+ → Type*}
    (alg : ∀ n : ℕ+, OracleAlg (Fin n × Fin n) ℝ (R n)) (g : ℕ+ → ℝ) : Prop :=
  ∃ q : ℕ+ → ℕ, HasQueryBoundFamily alg q ∧
    Asymptotics.IsLittleO Filter.atTop (fun n : ℕ+ ↦ (q n : ℝ)) g

/-- A metric $1$-median algorithm family `alg` is $h(n)$-approximate if for every point-set size
`n : ℕ+` and every metric space `m` on `Fin n`, `(alg n).evalMetric m` is an `h n`-approximate
$1$-median of `(Fin n, m)` (`median_lower_bound_few_queries.tex:187-189`). -/
@[expose] def IsApproxAlgFamily
    (alg : ∀ n : ℕ+, OracleAlg (Fin n × Fin n) ℝ (Fin n)) (h : ℕ+ → ℝ) : Prop :=
  ∀ (n : ℕ+) (m : MetricSpace (Fin n)), @IsApproxOneMedian (Fin n) m _ (h n) ((alg n).evalMetric m)

/-- Asymptotic $h(n)$-approximation (holding for all sufficiently large `n : ℕ+`). -/
@[expose] def IsEventuallyApproxAlgFamily (alg : ∀ n : ℕ+, OracleAlg (Fin n × Fin n) ℝ (Fin n))
    (h : ℕ+ → ℝ) : Prop :=
  ∀ᶠ n : ℕ+ in Filter.atTop, ∀ m : MetricSpace (Fin n),
    @IsApproxOneMedian (Fin n) m _ (h n) ((alg n).evalMetric m)

/-- Every globally $h(n)$-approximate algorithm family is eventually $h(n)$-approximate. -/
theorem IsApproxAlgFamily.eventually {alg : ∀ n : ℕ+, OracleAlg (Fin n × Fin n) ℝ (Fin n)}
    {h : ℕ+ → ℝ} (ha : IsApproxAlgFamily alg h) : IsEventuallyApproxAlgFamily alg h :=
  Filter.Eventually.of_forall ha

/-- Every $o(g(n))$-query algorithm family is an $O(g(n))$-query algorithm family. -/
theorem IsLittleOQuery.isBigOQuery {R : ℕ+ → Type*}
    {alg : ∀ n : ℕ+, OracleAlg (Fin n × Fin n) ℝ (R n)} {g : ℕ+ → ℝ}
    (h : IsLittleOQuery alg g) : IsBigOQuery alg g :=
  let ⟨q, hq, ho⟩ := h
  ⟨q, hq, Asymptotics.IsBigO.of_bound 1 (by simpa using ho.bound zero_lt_one)⟩

end Papers.arxiv_2201_01436
