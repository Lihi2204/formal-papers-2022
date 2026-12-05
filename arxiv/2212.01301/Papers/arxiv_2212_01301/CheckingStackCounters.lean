module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar H. Ibarra, Ian McQuillan,
   "Semilinearity of Families of Languages", arXiv:2212.01301, https://arxiv.org/abs/2212.01301,
   DOI: https://doi.org/10.1142/S0129054120420095. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01301.CheckingStack
public import Papers.arxiv_2212_01301.NCMSeparations
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counter-Augmented Checking Stack Automata (`RNCSA_c`, `RDCSA_c`) and Section 4 Separations

This module formalizes counter-augmented restricted checking stack automata (`RNCSA_c` and
deterministic `RDCSA_c`, `main.tex:577, 630-690`) from Section 4 of Ibarra–McQuillan
(`arXiv:2212.01301`), proves `divLang = { a^i b^j | i, j ≥ 1, i ∣ j } ∈ RDCSA_c ⊆ RNCSA_c`,
proves `¬ IsSemilinear divLang`, and gives both the sharp repairs and public disproofs for
Corollary (`main.tex:630`) and **Proposition `non-semi`** (`main.tex:638`).

## Main definitions

* `Papers.arxiv_2212_01301.RNCSA_c`: `RNCSA` augmented with `k` reversal-bounded counters
  (with `RNCSA_c.IsDeterministic` for `RDCSA_c`).
* `Papers.arxiv_2212_01301.rncsaC_Family`, `Papers.arxiv_2212_01301.rdcsaC_Family`:
  language families `RNCSA_c` and `RDCSA_c`.
* `Papers.arxiv_2212_01301.divLang`: `{ a^i b^j | i, j ≥ 1, i ∣ j }`.

## Main results

* `Papers.arxiv_2212_01301.ncmFamily_le_rncsaC_Family`: `NCM ≤ RNCSA_c`.
* `Papers.arxiv_2212_01301.not_isSemilinear_divLang`: `¬ IsSemilinear divLang`.
* `Papers.arxiv_2212_01301.divLang_mem_rdcsaC_Family`: `divLang ∈ RDCSA_c`.
* `Papers.arxiv_2212_01301.not_aflClosure_ncm_eq_aflNcmClosure_rncsa` &
  `Papers.arxiv_2212_01301.cor_section4_repair`: disproof and sharp repair for
  Corollary (`main.tex:630`).
* `Papers.arxiv_2212_01301.not_aflNcmClosure_rncsa_eq_ncm` &
  `Papers.arxiv_2212_01301.prop_non_semi_repair`: disproof and sharp repair for
  Proposition `non-semi` (`main.tex:638`) and the Section 4 multi-store conclusions
  (`main.tex:593-601`).
-/

public section

namespace Papers.arxiv_2212_01301

open Cslib.Language

/-! ### Counter-Augmented Checking Stack Automata (`RNCSA_c`, `RDCSA_c`) -/

/-- A restricted checking stack automaton augmented with `k` reversal-bounded counters
(`RNCSA_c`, `main.tex:577`). Zero-test flags receive `decide (cnt i ≠ 0)` (matching `NCM`), and
counter updates share a single `revBound` across both the write phase and the read-only phase. -/
structure RNCSA_c (Q Γ A : Type) (k : ℕ) where
  /-- Initial control state. -/
  init : Q
  /-- Set of accepting control states (checked during the read-only stack phase). -/
  accept : Set Q
  /-- Maximum number of mode reversals allowed per counter across the entire run. -/
  revBound : ℕ
  /-- Finite list of write-phase transitions `(q, a?, nonZeroFlags, q', push, ops)`. -/
  writeRules : List (Q × Option A × (Fin k → Bool) × Q × List Γ × (Fin k → CounterOp))
  /-- Read-phase transitions `(q, cell, nonZeroFlags, dir, q', ops)`. -/
  readStep : Set (Q × StackCell Γ × (Fin k → Bool) × SignType × Q × (Fin k → CounterOp))

namespace RNCSA_c

variable {Q Γ A : Type} {k : ℕ}

/-- Determinism predicate for `RDCSA_c`: no overlapping write rules, no `none`-input write rule
competing with a `some`-input write rule at the same `(q, z)`, and at most one read rule per
`(q, cell, z)`. -/
def IsDeterministic (M : RNCSA_c Q Γ A k) : Prop :=
  (∀ q z r₁ r₂, r₁ ∈ M.writeRules → r₂ ∈ M.writeRules →
    r₁.1 = q → r₂.1 = q → r₁.2.2.1 = z → r₂.2.2.1 = z →
    r₁.2.1 = r₂.2.1 → r₁ = r₂) ∧
  (∀ q z r₁ r₂, r₁ ∈ M.writeRules → r₂ ∈ M.writeRules →
    r₁.1 = q → r₂.1 = q → r₁.2.2.1 = z → r₂.2.2.1 = z →
    r₁.2.1 = none → r₂.2.1.isSome → False) ∧
  (∀ q cell z d₁ q₁' ops₁ d₂ q₂' ops₂,
    (q, cell, z, d₁, q₁', ops₁) ∈ M.readStep →
    (q, cell, z, d₂, q₂', ops₂) ∈ M.readStep →
    d₁ = d₂ ∧ q₁' = q₂' ∧ ops₁ = ops₂)

/-- Write-phase configuration of an `RNCSA_c`. -/
@[ext]
structure WriteCfg (Q Γ A : Type) (k : ℕ) where
  /-- Counter/control state (same representation as `NCMConfig`). -/
  cfg : NCMConfig Q k
  /-- Remaining unconsumed input suffix. -/
  rem : List A
  /-- Current stack contents. -/
  stack : List Γ

/-- Read-phase configuration of an `RNCSA_c` on frozen stack `s`. -/
@[ext]
structure ReadCfg (Q Γ : Type) (k : ℕ) (s : List Γ) where
  /-- Counter/control state. -/
  cfg : NCMConfig Q k
  /-- Two-way head position on `RNCSA.stackTape s`. -/
  pos : Fin (s.length + 2)

/-- One write-phase step of an `RNCSA_c`. -/
inductive WriteStep (M : RNCSA_c Q Γ A k) : WriteCfg Q Γ A k → WriteCfg Q Γ A k → Prop
  | consume {c c' : NCMConfig Q k} {a : A} {w : List A} {s push : List Γ}
      {ops : Fin k → CounterOp}
      (hr : (c.state, some a, (fun i => decide (c.cnt i ≠ 0)), c'.state, push, ops) ∈ M.writeRules)
      (hc : ∀ i, (ops i).apply (c.cnt i) (c'.cnt i) ∧
        (c'.dir i, c'.rev i) = (ops i).nextDirRev (c.dir i) (c.rev i) ∧
        c'.rev i ≤ M.revBound) :
      WriteStep M ⟨c, a :: w, s⟩ ⟨c', w, s ++ push⟩
  | eps {c c' : NCMConfig Q k} {w : List A} {s push : List Γ}
      {ops : Fin k → CounterOp}
      (hr : (c.state, none, (fun i => decide (c.cnt i ≠ 0)), c'.state, push, ops) ∈ M.writeRules)
      (hc : ∀ i, (ops i).apply (c.cnt i) (c'.cnt i) ∧
        (c'.dir i, c'.rev i) = (ops i).nextDirRev (c.dir i) (c.rev i) ∧
        c'.rev i ≤ M.revBound) :
      WriteStep M ⟨c, w, s⟩ ⟨c', w, s ++ push⟩

/-- Multi-step write-phase reachability. -/
abbrev WriteSteps (M : RNCSA_c Q Γ A k) := Relation.ReflTransGen (WriteStep M)

/-- One read-phase step of an `RNCSA_c` on frozen stack `s`. -/
def ReadStep (M : RNCSA_c Q Γ A k) (s : List Γ) (r r' : ReadCfg Q Γ k s) : Prop :=
  ∃ (cell : StackCell Γ) (dir : SignType) (ops : Fin k → CounterOp),
    (RNCSA.stackTape s)[r.pos.1]? = some cell ∧
    (r.cfg.state, cell, (fun i => decide (r.cfg.cnt i ≠ 0)), dir, r'.cfg.state, ops) ∈ M.readStep ∧
    (r'.pos.1 : ℤ) = (r.pos.1 : ℤ) + (dir.cast : ℤ) ∧
    ∀ i, (ops i).apply (r.cfg.cnt i) (r'.cfg.cnt i) ∧
      (r'.cfg.dir i, r'.cfg.rev i) = (ops i).nextDirRev (r.cfg.dir i) (r.cfg.rev i) ∧
      r'.cfg.rev i ≤ M.revBound

/-- Multi-step read-phase reachability on frozen stack `s`. -/
abbrev ReadSteps (M : RNCSA_c Q Γ A k) (s : List Γ) := Relation.ReflTransGen (ReadStep M s)

/-- Initial counter/control configuration of an `RNCSA_c`. -/
@[expose] def initCfg (M : RNCSA_c Q Γ A k) : NCMConfig Q k :=
  ⟨M.init, 0, fun _ => .init, 0⟩

/-- Language accepted by an `RNCSA_c`. -/
def language (M : RNCSA_c Q Γ A k) : Language A :=
  { w | ∃ (c₁ : NCMConfig Q k) (s : List Γ) (rEnd : ReadCfg Q Γ k s),
      M.WriteSteps ⟨M.initCfg, w, []⟩ ⟨c₁, [], s⟩ ∧
      M.ReadSteps s ⟨c₁, ⟨s.length + 1, by omega⟩⟩ rEnd ∧
      rEnd.cfg.state ∈ M.accept }

end RNCSA_c

/-- Family `RNCSA_c` of languages accepted by `RNCSA` augmented with reversal-bounded counters. -/
def rncsaC_Family : LanguageFamily :=
  ⟨fun A _ => { L | ∃ (Q Γ : Type) (_ : Finite Q) (_ : Finite Γ) (k : ℕ)
      (M : RNCSA_c Q Γ A k), M.language = L }⟩

/-- Family `RDCSA_c` of languages accepted by deterministic `RNCSA_c` (`main.tex:647`). -/
def rdcsaC_Family : LanguageFamily :=
  ⟨fun A _ => { L | ∃ (Q Γ : Type) (_ : Finite Q) (_ : Finite Γ) (k : ℕ)
      (M : RNCSA_c Q Γ A k), M.IsDeterministic ∧ M.language = L }⟩

lemma rdcsaC_Family_le_rncsaC_Family : rdcsaC_Family ≤ rncsaC_Family := by
  intro A _ L ⟨Q, Γ, hQ, hΓ, k, M, _, hL⟩
  exact ⟨Q, Γ, hQ, hΓ, k, M, hL⟩

/-- Every `NCM` language is in `RNCSA_c` (using empty stack alphabet and zero read steps). -/
theorem ncmFamily_le_rncsaC_Family : ncmFamily ≤ rncsaC_Family := by
  intro A hA L hL
  rcases mem_ncmFamily_iff.mp hL with ⟨Q, hQ, k, M, rfl⟩
  have : Fintype Q := Fintype.ofFinite Q
  have : Fintype A := Fintype.ofFinite A
  classical
  let allTuples : List (Q × Option A × (Fin k → Bool) × Q × List Empty × (Fin k → CounterOp)) :=
    ((Finset.univ : Finset (Q × Option A × (Fin k → Bool) × Q × (Fin k → CounterOp))).filter
      fun t => M.Tr t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).toList.map
      fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1, [], t.2.2.2.2)
  let M' : RNCSA_c Q Empty A k := {
    init := M.start
    accept := M.accept
    revBound := M.revBound
    writeRules := allTuples
    readStep := ∅
  }
  refine ⟨Q, Empty, hQ, inferInstance, k, M', ?_⟩
  have hmem_rules : ∀ q a? z q' ops,
      (q, a?, z, q', ([] : List Empty), ops) ∈ M'.writeRules ↔ M.Tr q a? z q' ops := by
    intro q a? z q' ops
    simp only [M', allTuples, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a1, a2, a3, a4, a5⟩, hst, h⟩
      rcases h with ⟨rfl, rfl, rfl, rfl, _, rfl⟩; exact hst
    · intro hst; exact ⟨(q, a?, z, q', ops), hst, by simp⟩
  ext w
  rw [NCM.mem_language_iff]
  constructor
  · rintro ⟨c₁, s, rEnd, hw, hr, hacc⟩
    have hq_eq : rEnd.cfg.state = c₁.state := by
      cases hr using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head hst _ => rcases hst with ⟨_, _, _, _, hfalse, _, _⟩; exact False.elim hfalse
    have hback : ∀ {x y : RNCSA_c.WriteCfg Q Empty A k},
        M'.WriteSteps x y → y.rem = [] → M.Steps x.cfg x.rem y.cfg := by
      intro x y h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => intro hnil; rw [hnil]; exact .refl _
      | @head a b hst _ ih =>
        intro hnil
        cases hst with
        | @consume c₁ c₂ ch w' s' push ops hr' hc =>
          have hpush : push = [] := List.eq_nil_iff_forall_not_mem.mpr (fun e _ => e.elim)
          rw [hpush] at hr'
          have hstep : M.Step c₁ (some ch) c₂ :=
            ⟨ops, (hmem_rules _ _ _ _ _).mp hr', hc⟩
          exact .step hstep (ih hnil)
        | @eps c₁ c₂ w' s' push ops hr' hc =>
          have hpush : push = [] := List.eq_nil_iff_forall_not_mem.mpr (fun e _ => e.elim)
          rw [hpush] at hr'
          have hstep : M.Step c₁ none c₂ :=
            ⟨ops, (hmem_rules _ _ _ _ _).mp hr', hc⟩
          simpa using NCM.Steps.step hstep (ih hnil)
    exact ⟨c₁, hback hw rfl, hq_eq ▸ hacc⟩
  · rintro ⟨c₁, hw, hacc⟩
    have hfwd : ∀ {c₀ c₂ : NCMConfig Q k} {u : List A},
        M.Steps c₀ u c₂ →
        M'.WriteSteps ⟨c₀, u, []⟩ ⟨c₂, [], []⟩ := by
      intro c₀ c₂ u h
      induction h with
      | refl _ => exact .refl
      | @step c₀ cₘ c₂ inp u' hst _ ih =>
        rcases hst with ⟨ops, htr, hc⟩
        cases inp with
        | none =>
          simp only [Option.toList_none, List.nil_append]
          exact .head (RNCSA_c.WriteStep.eps ((hmem_rules _ _ _ _ _).mpr htr) hc) ih
        | some ch =>
          simp only [Option.toList_some, List.singleton_append]
          exact .head (RNCSA_c.WriteStep.consume ((hmem_rules _ _ _ _ _).mpr htr) hc) ih
    exact ⟨c₁, [], ⟨c₁, ⟨1, by omega⟩⟩, hfwd hw, .refl, hacc⟩

/-! ### The Non-Semilinear Divisibility Language `divLang` (`main.tex:646`) -/

/-- The language `L = { a^i b^j | i, j ≥ 1, i ∣ j }` over `Fin 2` (`0` = `a`, `1` = `b`),
witnessing non-semilinearity of `RDCSA_c ⊆ RNCSA_c` (`main.tex:646`). -/
def divLang : Language (Fin 2) :=
  { w | ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ i ∣ j ∧ w = List.replicate i 0 ++ List.replicate j 1 }

/-- `divLang` is NOT semilinear (`main.tex:645-646`). -/
theorem not_isSemilinear_divLang : ¬ IsSemilinear divLang := by
  intro hsemi
  rw [isSemilinear_iff] at hsemi
  obtain ⟨rs, hrs_eq⟩ := exists_semilinearRep_iff.mp hsemi
  have hmem_div : ∀ {v : Fin 2 → ℕ}, v ∈ parikhImage divLang ↔
      1 ≤ v 0 ∧ 1 ≤ v 1 ∧ v 0 ∣ v 1 := by
    intro v
    rw [mem_parikhImage]
    constructor
    · rintro ⟨w, ⟨i, j, hi, hj, hdvd, rfl⟩, rfl⟩
      have h0 : parikh (List.replicate i (0 : Fin 2) ++ List.replicate j 1) 0 = i := by
        simp only [parikh_append, parikh_replicate, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          parikh_singleton_self, parikh_singleton_ne (by decide : (0 : Fin 2) ≠ 1)]
        omega
      have h1 : parikh (List.replicate i (0 : Fin 2) ++ List.replicate j 1) 1 = j := by
        simp only [parikh_append, parikh_replicate, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          parikh_singleton_self, parikh_singleton_ne (by decide : (1 : Fin 2) ≠ 0)]
        omega
      rw [h0, h1]; exact ⟨hi, hj, hdvd⟩
    · rintro ⟨h0, h1, hdvd⟩
      refine ⟨List.replicate (v 0) 0 ++ List.replicate (v 1) 1,
        ⟨v 0, v 1, h0, h1, hdvd, rfl⟩, ?_⟩
      ext x
      fin_cases x
      · simp only [Fin.zero_eta, parikh_append, parikh_replicate, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, parikh_singleton_self, parikh_singleton_ne (by decide : (0 : Fin 2) ≠ 1)]
        omega
      · simp only [Fin.mk_one, parikh_append, parikh_replicate, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, parikh_singleton_self, parikh_singleton_ne (by decide : (1 : Fin 2) ≠ 0)]
        omega
  have hlin_dichot : ∀ (r : LinearRep 2),
      r.eval ⊆ parikhImage divLang →
      (∀ v ∈ r.eval, v 0 = r.base 0) ∨
      (∀ v ∈ r.eval, r.base 0 * v 1 = r.base 1 * v 0) := by
    intro r hsub
    have hc_mem : r.base ∈ parikhImage divLang := hsub r.base_mem_eval
    obtain ⟨hc0, _, _⟩ := hmem_div.mp hc_mem
    by_cases hex : ∃ idx : Fin r.periods.length, 0 < r.periods[idx] 0
    · right
      rcases hex with ⟨idx₀, hp0⟩
      let p := r.periods[idx₀]
      have hratio : ∀ (b : Fin 2 → ℕ),
          (∀ n : ℕ, b + n • p ∈ parikhImage divLang) →
          p 0 * b 1 = b 0 * p 1 := by
        intro b hb
        have hdvd_z : ∀ n : ℕ,
            ((b 0 + n * p 0 : ℕ) : ℤ) ∣ ((p 0 * b 1 : ℤ) - (b 0 * p 1 : ℤ)) := by
          intro n
          obtain ⟨_, _, hd⟩ := hmem_div.mp (hb n)
          have hd' : b 0 + n * p 0 ∣ b 1 + n * p 1 := by simpa using hd
          have hdz : ((b 0 + n * p 0 : ℕ) : ℤ) ∣ ((b 1 + n * p 1 : ℕ) : ℤ) :=
            Int.natCast_dvd_natCast.mpr hd'
          have hmul : ((b 0 + n * p 0 : ℕ) : ℤ) ∣
              (p 0 : ℤ) * ((b 1 + n * p 1 : ℕ) : ℤ) -
              ((b 0 + n * p 0 : ℕ) : ℤ) * (p 1 : ℤ) :=
            dvd_sub (dvd_mul_of_dvd_right hdz _) (dvd_mul_right _ _)
          have hring : (p 0 : ℤ) * ((b 1 + n * p 1 : ℕ) : ℤ) -
              ((b 0 + n * p 0 : ℕ) : ℤ) * (p 1 : ℤ) =
              (p 0 * b 1 : ℤ) - (b 0 * p 1 : ℤ) := by
            push_cast; ring
          rwa [hring] at hmul
        set D : ℤ := (p 0 * b 1 : ℤ) - (b 0 * p 1 : ℤ)
        have hD0 : D = 0 := by
          by_contra hne
          have hpos : 0 < D.natAbs := Int.natAbs_pos.mpr hne
          have hd_nat : b 0 + (D.natAbs + 1) * p 0 ∣ D.natAbs :=
            Int.natCast_dvd.mp (hdvd_z (D.natAbs + 1))
          have hle := Nat.le_of_dvd hpos hd_nat
          have : D.natAbs + 1 ≤ (D.natAbs + 1) * p 0 := Nat.le_mul_of_pos_right _ hp0
          omega
        have : (p 0 * b 1 : ℤ) = (b 0 * p 1 : ℤ) := sub_eq_zero.mp hD0
        exact_mod_cast this
      have hc_rat : p 0 * r.base 1 = r.base 0 * p 1 := hratio r.base fun n =>
        hsub (LinearRep.mem_eval.mpr ⟨fun idx => if idx = idx₀ then n else 0, by ext i; simp [p]⟩)
      have hq_rat : ∀ idx : Fin r.periods.length, p 0 * r.periods[idx] 1 =
        r.periods[idx] 0 * p 1 := by
        intro idx
        have hcq := hratio (r.base + r.periods[idx]) fun n =>
          hsub (LinearRep.mem_eval.mpr
            ⟨fun t => (if t = idx then 1 else 0) + (if t = idx₀ then n else 0), by
            ext i
            simp only [add_smul, Finset.sum_add_distrib, Pi.add_apply, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte, p]
            omega⟩)
        have h1 : p 0 * (r.base 1 + r.periods[idx] 1) = (r.base 0 + r.periods[idx] 0) * p 1 := by
          simpa using hcq
        nlinarith
      intro v hv
      rcases LinearRep.mem_eval.mp hv with ⟨coeff, rfl⟩
      have hsum_rat : p 0 * (∑ idx : Fin r.periods.length, coeff idx * r.periods[idx] 1) =
          (∑ idx : Fin r.periods.length, coeff idx * r.periods[idx] 0) * p 1 := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun idx _ => ?_
        have := hq_rat idx
        nlinarith
      have hv0 : (r.base + ∑ idx, coeff idx • r.periods[idx]) 0 =
          r.base 0 + ∑ idx, coeff idx * r.periods[idx] 0 := by
        simp [Finset.sum_apply]
      have hv1 : (r.base + ∑ idx, coeff idx • r.periods[idx]) 1 =
          r.base 1 + ∑ idx, coeff idx * r.periods[idx] 1 := by
        simp [Finset.sum_apply]
      rw [hv0, hv1]
      have hmul : p 0 * (r.base 0 * (r.base 1 + ∑ idx, coeff idx * r.periods[idx] 1)) =
          p 0 * (r.base 1 * (r.base 0 + ∑ idx, coeff idx * r.periods[idx] 0)) := by
        nlinarith
      exact Nat.eq_of_mul_eq_mul_left hp0 hmul
    · left
      push Not at hex
      intro v hv
      rcases LinearRep.mem_eval.mp hv with ⟨coeff, rfl⟩
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have h0 : ∑ idx : Fin r.periods.length, coeff idx * r.periods[idx] 0 = 0 :=
        Finset.sum_eq_zero fun idx _ => by rw [Nat.eq_zero_of_le_zero (hex idx)]; ring
      omega
  let Imax : ℕ := rs.foldl (fun m r => max m (r.base 0)) 0
  let Kmax : ℕ := rs.foldl (fun m r => max m (r.base 1)) 0
  have hmax_le : ∀ (l : List (LinearRep 2)) (f : LinearRep 2 → ℕ) (init : ℕ),
      ∀ a ∈ l, f a ≤ l.foldl (fun m x => max m (f x)) init := by
    intro l f
    induction l with
    | nil => intro _ _ h; cases h
    | cons x l ih =>
      intro init a ha
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp ha with rfl | hal
      · have hinit : ∀ (l' : List (LinearRep 2)) (k : ℕ),
            k ≤ l'.foldl (fun m y => max m (f y)) k := by
          intro l'; induction l' with
          | nil => intro k; exact le_rfl
          | cons y l' ihl => intro k; exact le_trans (le_max_left _ _) (ihl _)
        exact le_trans (le_max_right _ _) (hinit l _)
      · exact ih _ a hal
  let i₀ : ℕ := Imax + 1
  let j₀ : ℕ := i₀ * (Kmax + 1)
  let v₀ : Fin 2 → ℕ := ![i₀, j₀]
  have hv₀_mem : v₀ ∈ parikhImage divLang :=
    hmem_div.mpr ⟨by simp [v₀, i₀], by simp [v₀, i₀, j₀]; nlinarith,
      ⟨Kmax + 1, by simp [v₀, j₀]⟩⟩
  rw [← hrs_eq] at hv₀_mem
  rcases SemilinearRep.mem_eval.mp hv₀_mem with ⟨r, hr_rs, hv₀_lin⟩
  have hsub : r.eval ⊆ parikhImage divLang := by
    intro v hv; rw [← hrs_eq]; exact SemilinearRep.mem_eval.mpr ⟨r, hr_rs, hv⟩
  have hc0_pos : 1 ≤ r.base 0 := (hmem_div.mp (hsub r.base_mem_eval)).1
  have hc0_le : r.base 0 ≤ Imax := hmax_le rs (fun x => x.base 0) 0 r hr_rs
  have hc1_le : r.base 1 ≤ Kmax := hmax_le rs (fun x => x.base 1) 0 r hr_rs
  rcases hlin_dichot r hsub with hfix | hrat
  · have := hfix v₀ hv₀_lin
    simp only [v₀, Matrix.cons_val_zero, i₀] at this
    omega
  · have := hrat v₀ hv₀_lin
    simp only [v₀, Matrix.cons_val_zero, Matrix.cons_val_one, j₀] at this
    have : r.base 0 * (Kmax + 1) * i₀ = r.base 1 * i₀ := by nlinarith
    have hi0_pos : 0 < i₀ := by omega
    have : r.base 0 * (Kmax + 1) = r.base 1 := Nat.eq_of_mul_eq_mul_right hi0_pos this
    nlinarith

/-- Control states for the 1-reversal `RDCSA_c` accepting `divLang` (`main.tex:647-653`). -/
private inductive DivState : Type
  | q0 | q1 | q2 | sweepL | sweepR | qAcc
  deriving DecidableEq

private instance : Finite DivState := by
  let f : DivState → Fin 6 := fun
    | .q0 => 0 | .q1 => 1 | .q2 => 2 | .sweepL => 3 | .sweepR => 4 | .qAcc => 5
  exact Finite.of_injective f fun x y h => by cases x <;> cases y <;> simp [f] at h <;> rfl

/-- Explicit 1-counter, 1-reversal `RDCSA_c` accepting `divLang` (`main.tex:647-653`). -/
private def divMachine : RNCSA_c DivState Unit (Fin 2) 1 where
  init := .q0
  accept := { .qAcc }
  revBound := 1
  writeRules :=
    [ (.q0, some 0, fun _ => false, .q1, [()], fun _ => .stay)
    , (.q0, some 0, fun _ => true,  .q1, [()], fun _ => .stay)
    , (.q1, some 0, fun _ => false, .q1, [()], fun _ => .stay)
    , (.q1, some 0, fun _ => true,  .q1, [()], fun _ => .stay)
    , (.q1, some 1, fun _ => false, .q2, [],   fun _ => .inc)
    , (.q1, some 1, fun _ => true,  .q2, [],   fun _ => .inc)
    , (.q2, some 1, fun _ => false, .q2, [],   fun _ => .inc)
    , (.q2, some 1, fun _ => true,  .q2, [],   fun _ => .inc) ]
  readStep := { t |
    match t with
    | (.q2, .rightEnd, z, .neg, .sweepL, ops) => z 0 = true ∧ ops = fun _ => .stay
    | (.sweepL, .sym (), z, .neg, .sweepL, ops) => z 0 = true ∧ ops = fun _ => .dec
    | (.sweepL, .leftEnd, z, .zero, .qAcc, ops) => z 0 = false ∧ ops = fun _ => .stay
    | (.sweepL, .leftEnd, z, .pos, .sweepR, ops) => z 0 = true ∧ ops = fun _ => .stay
    | (.sweepR, .sym (), z, .pos, .sweepR, ops) => z 0 = true ∧ ops = fun _ => .dec
    | (.sweepR, .rightEnd, z, .zero, .qAcc, ops) => z 0 = false ∧ ops = fun _ => .stay
    | (.sweepR, .rightEnd, z, .neg, .sweepL, ops) => z 0 = true ∧ ops = fun _ => .stay
    | _ => False }

private lemma divMachine_det : divMachine.IsDeterministic := by
  refine ⟨?_, ?_, ?_⟩
  · intro q z r₁ r₂ hr1 hr2 hq1 hq2 hz1 hz2 ha
    simp only [divMachine, List.mem_cons, List.not_mem_nil, or_false] at hr1 hr2
    rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hr2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only at hq1 hq2 hz1 hz2 ha
    all_goals first
      | rfl
      | exact absurd (hq1.trans hq2.symm) (by decide)
      | exact absurd (congrFun (hz1.trans hz2.symm) 0) (by decide)
      | exact absurd (Option.some.inj ha) (by decide)
  · intro q z r₁ r₂ hr1 _ _ _ _ _ hnone _
    simp only [divMachine, List.mem_cons, List.not_mem_nil, or_false] at hr1
    rcases hr1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hnone
  · intro q cell z d₁ q₁' ops₁ d₂ q₂' ops₂ h1 h2
    simp only [divMachine, Set.mem_ofPred_eq] at h1 h2
    cases q <;> cases cell <;> cases d₁ <;> cases q₁' <;>
    cases d₂ <;> cases q₂' <;> simp only at h1 h2
    all_goals
      rcases h1 with ⟨hz1, rfl⟩; rcases h2 with ⟨hz2, rfl⟩
      first | exact ⟨rfl, rfl, rfl⟩ | (rw [hz1] at hz2; cases hz2)

/-- `divLang ∈ rdcsaC_Family` (`main.tex:646-654`), proved explicitly via `divMachine`. -/
theorem divLang_mem_rdcsaC_Family : divLang ∈ rdcsaC_Family.mem (Fin 2) := by
  refine ⟨DivState, Unit, inferInstance, inferInstance, 1, divMachine, divMachine_det, ?_⟩
  have hsweepL_fwd : ∀ {i : ℕ} (hi : 1 ≤ i) {m : ℕ} {revs : ℕ} {dir : CounterDir}
      (hrev_le : (if dir = .inc then revs + 1 else revs) ≤ 1),
      ∀ (k : ℕ) (hk : k ≤ i),
        divMachine.ReadSteps (List.replicate i ())
          ⟨⟨.sweepL, fun _ => m + k, fun _ => dir, fun _ => revs⟩, ⟨k, by simp; omega⟩⟩
          ⟨⟨.sweepL, fun _ => m,
            fun _ => if k = 0 then dir else .dec,
            fun _ => if k = 0 then revs else (if dir = .inc then revs + 1 else revs)⟩,
            ⟨0, by omega⟩⟩ := by
    intro i hi m revs dir hrev_le k hk
    induction k generalizing m dir revs with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ k ih =>
      have hcell : (RNCSA.stackTape (List.replicate i ()))[k + 1]? = some (.sym ()) := by
        simpa using RNCSA.stackTape_getElem?_succ (List.replicate i ()) (m := k) (by simp; omega)
      let revs' := if dir = .inc then revs + 1 else revs
      have hstep : divMachine.ReadStep (List.replicate i ())
          ⟨⟨.sweepL, fun _ => m + (k + 1), fun _ => dir, fun _ => revs⟩, ⟨k + 1, by simp; omega⟩⟩
          ⟨⟨.sweepL, fun _ => m + k, fun _ => .dec, fun _ => revs'⟩, ⟨k, by simp; omega⟩⟩ := by
        refine ⟨.sym (), .neg, fun _ => .dec, hcell, ?_, by simp, fun j => ?_⟩
        · simp [divMachine]
        · fin_cases j
          refine ⟨by simp; omega, ?_, hrev_le⟩
          cases dir <;> simp [revs']
      have hrest := ih (m := m) (dir := .dec) (revs := revs') (by simpa using hrev_le) (by omega)
      refine Relation.ReflTransGen.head hstep ?_
      cases k <;> simpa [revs'] using hrest
  have hsweepR_fwd : ∀ {i : ℕ} (hi : 1 ≤ i) {m : ℕ} {revs : ℕ} (hrev : revs ≤ 1),
      ∀ (k : ℕ) (hk : k ≤ i),
        divMachine.ReadSteps (List.replicate i ())
          ⟨⟨.sweepR, fun _ => m + k, fun _ => .dec, fun _ => revs⟩, ⟨i + 1 - k, by simp; omega⟩⟩
          ⟨⟨.sweepR, fun _ => m, fun _ => .dec, fun _ => revs⟩, ⟨i + 1, by simp⟩⟩ := by
    intro i hi m revs hrev k hk
    induction k generalizing m with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ k ih =>
      have hidx : i + 1 - (k + 1) = (i - k - 1) + 1 := by omega
      have hcell : (RNCSA.stackTape (List.replicate i ()))[i + 1 - (k + 1)]? = some (.sym ()) := by
        rw [hidx]
        simpa using RNCSA.stackTape_getElem?_succ (List.replicate i ()) (m := i - k - 1)
          (by simp; omega)
      have hstep : divMachine.ReadStep (List.replicate i ())
          ⟨⟨.sweepR, fun _ => m + (k + 1), fun _ => .dec, fun _ => revs⟩,
            ⟨i + 1 - (k + 1), by simp; omega⟩⟩
          ⟨⟨.sweepR, fun _ => m + k, fun _ => .dec, fun _ => revs⟩,
            ⟨i + 1 - k, by simp; omega⟩⟩ := by
        refine ⟨.sym (), .pos, fun _ => .dec, hcell, by simp [divMachine], by simp; omega,
          fun j => ?_⟩
        fin_cases j
        exact ⟨by simp; omega, by simp, hrev⟩
      exact Relation.ReflTransGen.head hstep (ih (by omega))
  have hmulti_fwd : ∀ {i : ℕ} (hi : 1 ≤ i) (q : ℕ),
      (∀ (revs : ℕ) (dir : CounterDir),
        (if dir = .inc then revs + 1 else revs) ≤ 1 →
        ∃ rEnd, divMachine.ReadSteps (List.replicate i ())
          ⟨⟨.sweepL, fun _ => (q + 1) * i, fun _ => dir, fun _ => revs⟩, ⟨i, by simp⟩⟩
          rEnd ∧ rEnd.cfg.state ∈ divMachine.accept) ∧
      (∀ (revs : ℕ), revs ≤ 1 →
        ∃ rEnd, divMachine.ReadSteps (List.replicate i ())
          ⟨⟨.sweepR, fun _ => (q + 1) * i, fun _ => .dec, fun _ => revs⟩, ⟨1, by simp⟩⟩
          rEnd ∧ rEnd.cfg.state ∈ divMachine.accept) := by
    intro i hi q
    induction q with
    | zero =>
      constructor
      · intro revs dir hrev
        have h1 := hsweepL_fwd hi (m := 0) hrev i le_rfl
        have hne : i ≠ 0 := by omega
        simp only [Nat.zero_add, one_mul, hne, ↓reduceIte] at h1 ⊢
        have hcellL : (RNCSA.stackTape (List.replicate i ()))[0]? = some .leftEnd :=
          RNCSA.stackTape_getElem?_zero _
        let r' := if dir = .inc then revs + 1 else revs
        have hacc_st : divMachine.ReadStep (List.replicate i ())
            ⟨⟨.sweepL, fun _ => 0, fun _ => .dec, fun _ => r'⟩, ⟨0, by omega⟩⟩
            ⟨⟨.qAcc, fun _ => 0, fun _ => .dec, fun _ => r'⟩, ⟨0, by omega⟩⟩ :=
          ⟨.leftEnd, .zero, fun _ => .stay, hcellL, by simp [divMachine], by simp,
            fun j => by fin_cases j; exact ⟨rfl, rfl, hrev⟩⟩
        exact ⟨_, Relation.ReflTransGen.tail h1 hacc_st, rfl⟩
      · intro revs hrev
        have h1 := hsweepR_fwd hi (m := 0) hrev i le_rfl
        have heq : i + 1 - i = 1 := by omega
        simp only [Nat.zero_add, one_mul] at h1 ⊢
        have h1' : divMachine.ReadSteps (List.replicate i ())
            ⟨⟨.sweepR, fun _ => i, fun _ => .dec, fun _ => revs⟩, ⟨1, by simp⟩⟩
            ⟨⟨.sweepR, fun _ => 0, fun _ => .dec, fun _ => revs⟩, ⟨i + 1, by simp⟩⟩ := by
          convert h1 using 2; simp [heq]
        have hcellR : (RNCSA.stackTape (List.replicate i ()))[i + 1]? = some .rightEnd := by
          simpa using RNCSA.stackTape_getElem?_last (List.replicate i ())
        have hacc_st : divMachine.ReadStep (List.replicate i ())
            ⟨⟨.sweepR, fun _ => 0, fun _ => .dec, fun _ => revs⟩, ⟨i + 1, by simp⟩⟩
            ⟨⟨.qAcc, fun _ => 0, fun _ => .dec, fun _ => revs⟩, ⟨i + 1, by simp⟩⟩ :=
          ⟨.rightEnd, .zero, fun _ => .stay, hcellR, by simp [divMachine], by simp,
            fun j => by fin_cases j; exact ⟨rfl, rfl, hrev⟩⟩
        exact ⟨_, Relation.ReflTransGen.tail h1' hacc_st, rfl⟩
    | succ q ih =>
      constructor
      · intro revs dir hrev
        have h1 := hsweepL_fwd hi (m := (q + 1) * i) hrev i le_rfl
        have hne : i ≠ 0 := by omega
        have hmul : (q + 1) * i + i = (q + 1 + 1) * i := by ring
        simp only [hmul, hne, ↓reduceIte] at h1
        have hcellL : (RNCSA.stackTape (List.replicate i ()))[0]? = some .leftEnd :=
          RNCSA.stackTape_getElem?_zero _
        let r' := if dir = .inc then revs + 1 else revs
        have hpos : (q + 1) * i ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos q) (by omega))
        have hturn : divMachine.ReadStep (List.replicate i ())
            ⟨⟨.sweepL, fun _ => (q + 1) * i, fun _ => .dec, fun _ => r'⟩, ⟨0, by omega⟩⟩
            ⟨⟨.sweepR, fun _ => (q + 1) * i, fun _ => .dec, fun _ => r'⟩, ⟨1, by simp⟩⟩ :=
          ⟨.leftEnd, .pos, fun _ => .stay, hcellL, by simp [divMachine, hpos], by simp,
            fun j => by fin_cases j; exact ⟨rfl, rfl, hrev⟩⟩
        obtain ⟨rEnd, hrest, hacc⟩ := ih.2 r' hrev
        exact ⟨rEnd, Relation.ReflTransGen.trans (Relation.ReflTransGen.tail h1 hturn) hrest, hacc⟩
      · intro revs hrev
        have h1 := hsweepR_fwd hi (m := (q + 1) * i) hrev i le_rfl
        have heq : i + 1 - i = 1 := by omega
        have hmul : (q + 1) * i + i = (q + 1 + 1) * i := by ring
        rw [hmul] at h1
        have h1' : divMachine.ReadSteps (List.replicate i ())
            ⟨⟨.sweepR, fun _ => (q + 1 + 1) * i, fun _ => .dec, fun _ => revs⟩,
              ⟨1, by simp⟩⟩
            ⟨⟨.sweepR, fun _ => (q + 1) * i, fun _ => .dec, fun _ => revs⟩,
              ⟨i + 1, by simp⟩⟩ := by
          convert h1 using 2; simp [heq]
        have hcellR : (RNCSA.stackTape (List.replicate i ()))[i + 1]? = some .rightEnd := by
          simpa using RNCSA.stackTape_getElem?_last (List.replicate i ())
        have hpos : (q + 1) * i ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos q) (by omega))
        have hturn : divMachine.ReadStep (List.replicate i ())
            ⟨⟨.sweepR, fun _ => (q + 1) * i, fun _ => .dec, fun _ => revs⟩,
              ⟨i + 1, by simp⟩⟩
            ⟨⟨.sweepL, fun _ => (q + 1) * i, fun _ => .dec, fun _ => revs⟩,
              ⟨i, by simp⟩⟩ :=
          ⟨.rightEnd, .neg, fun _ => .stay, hcellR, by simp [divMachine, hpos], by simp,
            fun j => by fin_cases j; exact ⟨rfl, rfl, hrev⟩⟩
        obtain ⟨rEnd, hrest, hacc⟩ := ih.1 revs .dec (by simpa using hrev)
        exact ⟨rEnd, Relation.ReflTransGen.trans (Relation.ReflTransGen.tail h1' hturn) hrest, hacc⟩
  have hread_back : ∀ {s : List Unit} {r₁ r₂ : RNCSA_c.ReadCfg DivState Unit 1 s},
      divMachine.ReadSteps s r₁ r₂ → r₂.cfg.state = .qAcc →
      let i := s.length
      let v := r₁.cfg.cnt 0
      (r₁.cfg.state = .q2 → r₁.pos.1 = i + 1 → 1 ≤ v ∧ i ∣ v) ∧
      (r₁.cfg.state = .sweepL → r₁.pos.1 ≤ i → r₁.pos.1 ≤ v ∧ i ∣ (v - r₁.pos.1)) ∧
      (r₁.cfg.state = .sweepR → 1 ≤ r₁.pos.1 →
        i + 1 - r₁.pos.1 ≤ v ∧ i ∣ (v - (i + 1 - r₁.pos.1))) := by
    intro s r₁ r₂ h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro hacc
      exact ⟨fun h1 _ => (by rw [h1] at hacc; cases hacc),
             fun h1 _ => (by rw [h1] at hacc; cases hacc),
             fun h1 _ => (by rw [h1] at hacc; cases hacc)⟩
    | @head a b hstep _ ih =>
      intro hacc
      obtain ⟨ih2, ihL, ihR⟩ := ih hacc
      rcases hstep with ⟨cell, dir, ops, hcell, htr, hpos, hcnt⟩
      have hcnt0 := (hcnt 0).1
      simp only [divMachine, Set.mem_ofPred_eq] at htr
      refine ⟨?_, ?_, ?_⟩
      · intro hst hpa
        rw [hst] at htr
        have hcellR : cell = .rightEnd := by
          rw [hpa, RNCSA.stackTape_getElem?_last s] at hcell; exact Option.some.inj hcell.symm
        subst hcellR
        cases dir <;> cases hbst : b.cfg.state <;> simp only [hbst] at htr
        rcases htr with ⟨hnz, rfl⟩
        have hvpos : 1 ≤ a.cfg.cnt 0 := by simp at hnz; omega
        have hveq : b.cfg.cnt 0 = a.cfg.cnt 0 := hcnt0
        have hbpos : b.pos.1 = s.length := by
          have : (b.pos.1 : ℤ) = (a.pos.1 : ℤ) + (-1 : ℤ) := by simpa using hpos
          omega
        obtain ⟨hle, hdvd⟩ := ihL hbst (by omega)
        rw [hbpos, hveq] at hle hdvd
        have hsub : a.cfg.cnt 0 = (a.cfg.cnt 0 - s.length) + s.length := by omega
        exact ⟨hvpos, hsub ▸ dvd_add hdvd (dvd_refl _)⟩
      · intro hst hpa
        rw [hst] at htr
        by_cases hp0 : a.pos.1 = 0
        · have hcellL : cell = .leftEnd := by
            rw [hp0, RNCSA.stackTape_getElem?_zero s] at hcell; exact Option.some.inj hcell.symm
          subst hcellL
          cases dir <;> cases hbst : b.cfg.state <;> simp only [hbst] at htr
          · rcases htr with ⟨hz, _⟩
            have hv0 : a.cfg.cnt 0 = 0 := by simpa using hz
            simp [hp0, hv0]
          · rcases htr with ⟨_, rfl⟩
            have hveq : b.cfg.cnt 0 = a.cfg.cnt 0 := hcnt0
            have hbpos : b.pos.1 = 1 := by
              have : (b.pos.1 : ℤ) = (a.pos.1 : ℤ) + 1 := by simpa using hpos
              omega
            obtain ⟨hle, hdvd⟩ := ihR hbst (by omega)
            rw [hbpos, hveq] at hle hdvd
            have hsub : a.cfg.cnt 0 = (a.cfg.cnt 0 - s.length) + s.length := by omega
            refine ⟨by omega, ?_⟩
            simpa [hp0] using hsub ▸ dvd_add hdvd (dvd_refl _)
        · have hcellS : cell = .sym () := by
            cases ha : a.pos.1 with
            | zero => omega
            | succ m =>
              have h1 : (RNCSA.stackTape s)[m + 1]? = some (.sym ()) := by
                simpa using RNCSA.stackTape_getElem?_succ s (m := m) (by omega)
              rw [ha, h1] at hcell; exact Option.some.inj hcell.symm
          subst hcellS
          cases dir <;> cases hbst : b.cfg.state <;> simp only [hbst] at htr
          rcases htr with ⟨_, rfl⟩
          have hvdec : a.cfg.cnt 0 = b.cfg.cnt 0 + 1 := hcnt0
          have hbpos : b.pos.1 + 1 = a.pos.1 := by
            have : (b.pos.1 : ℤ) = (a.pos.1 : ℤ) + (-1 : ℤ) := by simpa using hpos
            omega
          obtain ⟨hle, hdvd⟩ := ihL hbst (by omega)
          have heq_sub : a.cfg.cnt 0 - a.pos.1 = b.cfg.cnt 0 - b.pos.1 := by omega
          exact ⟨by omega, heq_sub ▸ hdvd⟩
      · intro hst hpa
        rw [hst] at htr
        by_cases hpR : a.pos.1 = s.length + 1
        · have hcellR : cell = .rightEnd := by
            rw [hpR, RNCSA.stackTape_getElem?_last s] at hcell; exact Option.some.inj hcell.symm
          subst hcellR
          cases dir <;> cases hbst : b.cfg.state <;> simp only [hbst] at htr
          · rcases htr with ⟨hz, _⟩
            have hv0 : a.cfg.cnt 0 = 0 := by simpa using hz
            simp [hpR, hv0]
          · rcases htr with ⟨_, rfl⟩
            have hveq : b.cfg.cnt 0 = a.cfg.cnt 0 := hcnt0
            have hbpos : b.pos.1 = s.length := by
              have : (b.pos.1 : ℤ) = (a.pos.1 : ℤ) + (-1 : ℤ) := by simpa using hpos
              omega
            obtain ⟨hle, hdvd⟩ := ihL hbst (by omega)
            rw [hbpos, hveq] at hle hdvd
            have hsub : a.cfg.cnt 0 = (a.cfg.cnt 0 - s.length) + s.length := by omega
            refine ⟨by omega, ?_⟩
            simpa [hpR] using hsub ▸ dvd_add hdvd (dvd_refl _)
        · have hpa_le : a.pos.1 ≤ s.length := by have := a.pos.2; omega
          have hcellS : cell = .sym () := by
            cases ha : a.pos.1 with
            | zero => omega
            | succ m =>
              have h1 : (RNCSA.stackTape s)[m + 1]? = some (.sym ()) := by
                simpa using RNCSA.stackTape_getElem?_succ s (m := m) (by omega)
              rw [ha, h1] at hcell; exact Option.some.inj hcell.symm
          subst hcellS
          cases dir <;> cases hbst : b.cfg.state <;> simp only [hbst] at htr
          rcases htr with ⟨_, rfl⟩
          have hvdec : a.cfg.cnt 0 = b.cfg.cnt 0 + 1 := hcnt0
          have hbpos : b.pos.1 = a.pos.1 + 1 := by
            have : (b.pos.1 : ℤ) = (a.pos.1 : ℤ) + 1 := by simpa using hpos
            omega
          obtain ⟨hle, hdvd⟩ := ihR hbst (by omega)
          have heq_sub : a.cfg.cnt 0 - (s.length + 1 - a.pos.1) =
              b.cfg.cnt 0 - (s.length + 1 - b.pos.1) := by omega
          exact ⟨by omega, heq_sub ▸ hdvd⟩
  have hwrite_back : ∀ {x y : RNCSA_c.WriteCfg DivState Unit (Fin 2) 1},
      divMachine.WriteSteps x y → y.rem = [] → y.cfg.state = .q2 →
      (x.cfg.state = .q0 → x.stack = [] → x.cfg.cnt 0 = 0 →
        ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ x.rem = List.replicate i 0 ++ List.replicate j 1 ∧
          y.stack.length = i ∧ y.cfg.cnt 0 = j) ∧
      (x.cfg.state = .q1 → x.cfg.cnt 0 = 0 →
        ∃ i' j : ℕ, 1 ≤ j ∧ x.rem = List.replicate i' 0 ++ List.replicate j 1 ∧
          y.stack.length = x.stack.length + i' ∧ y.cfg.cnt 0 = j) ∧
      (x.cfg.state = .q2 →
        ∃ j' : ℕ, x.rem = List.replicate j' 1 ∧
          y.stack.length = x.stack.length ∧ y.cfg.cnt 0 = x.cfg.cnt 0 + j') := by
    intro x y h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro hrem hq2
      exact ⟨fun h0 _ _ => (by rw [h0] at hq2; cases hq2),
             fun h1 _ => (by rw [h1] at hq2; cases hq2),
             fun _ => ⟨0, by simp [hrem], rfl, by simp⟩⟩
    | @head a b hst _ ih =>
      intro hrem hq2
      obtain ⟨ih0, ih1, ih2⟩ := ih hrem hq2
      cases hst with
      | eps hr _ =>
        simp only [divMachine, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
        rcases hr with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ |
          ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
      | @consume c₁ c₂ ch w' s' push ops hr hc =>
        have hc0 := (hc 0).1
        simp only [divMachine, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          Option.some.injEq] at hr
        refine ⟨?_, ?_, ?_⟩
        · intro hq0 hstk hv0
          rcases hr with ⟨_, rfl, _, hq2', rfl, rfl⟩ | ⟨_, rfl, _, hq2', rfl, rfl⟩ |
            ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          all_goals try (rw [hq0] at h; cases h)
          all_goals
            have hbv : c₂.cnt 0 = 0 := hc0.trans hv0
            obtain ⟨i', j, hj, hw, hlen, hval⟩ := ih1 hq2' hbv
            dsimp only at hstk hw hlen hval ⊢
            refine ⟨i' + 1, j, by omega, hj, ?_, by simp [hstk] at hlen; omega, hval⟩
            rw [hw, List.replicate_succ, List.cons_append]
        · intro hq1 hv0
          rcases hr with ⟨h, _⟩ | ⟨h, _⟩ |
            ⟨_, rfl, _, hq2', rfl, rfl⟩ | ⟨_, rfl, _, hq2', rfl, rfl⟩ |
            ⟨_, rfl, _, hq2', rfl, rfl⟩ | ⟨_, rfl, _, hq2', rfl, rfl⟩ |
            ⟨h, _⟩ | ⟨h, _⟩
          all_goals try (rw [hq1] at h; cases h)
          · have hbv : c₂.cnt 0 = 0 := hc0.trans hv0
            obtain ⟨i', j, hj, hw, hlen, hval⟩ := ih1 hq2' hbv
            dsimp only at hw hlen hval ⊢
            refine ⟨i' + 1, j, hj, ?_, by simp at hlen; omega, hval⟩
            rw [hw, List.replicate_succ, List.cons_append]
          · have hbv : c₂.cnt 0 = 0 := hc0.trans hv0
            obtain ⟨i', j, hj, hw, hlen, hval⟩ := ih1 hq2' hbv
            dsimp only at hw hlen hval ⊢
            refine ⟨i' + 1, j, hj, ?_, by simp at hlen; omega, hval⟩
            rw [hw, List.replicate_succ, List.cons_append]
          · have hbv : c₂.cnt 0 = 1 := by
              rw [CounterOp.apply_inc] at hc0; dsimp only at hv0; omega
            obtain ⟨j', hw, hlen, hval⟩ := ih2 hq2'
            dsimp only at hw hlen hval ⊢
            refine ⟨0, j' + 1, by omega, ?_, by simpa using hlen, by omega⟩
            rw [hw, List.replicate_zero, List.nil_append, List.replicate_succ]
          · have hbv : c₂.cnt 0 = 1 := by
              rw [CounterOp.apply_inc] at hc0; dsimp only at hv0; omega
            obtain ⟨j', hw, hlen, hval⟩ := ih2 hq2'
            dsimp only at hw hlen hval ⊢
            refine ⟨0, j' + 1, by omega, ?_, by simpa using hlen, by omega⟩
            rw [hw, List.replicate_zero, List.nil_append, List.replicate_succ]
        · intro hq2'
          rcases hr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
            ⟨_, rfl, _, hq2'', rfl, rfl⟩ | ⟨_, rfl, _, hq2'', rfl, rfl⟩
          all_goals try (rw [hq2'] at h; cases h)
          all_goals
            have hbv : c₂.cnt 0 = c₁.cnt 0 + 1 := hc0
            obtain ⟨j', hw, hlen, hval⟩ := ih2 hq2''
            dsimp only at hw hlen hval ⊢
            refine ⟨j' + 1, ?_, by simpa using hlen, by omega⟩
            rw [hw, List.replicate_succ]
  -- Reachable states during write phase stay in `{q0, q1, q2}`.
  have hwrite_st : ∀ {x y : RNCSA_c.WriteCfg DivState Unit (Fin 2) 1},
      divMachine.WriteSteps x y →
      (x.cfg.state = .q0 ∨ x.cfg.state = .q1 ∨ x.cfg.state = .q2) →
      (y.cfg.state = .q0 ∨ y.cfg.state = .q1 ∨ y.cfg.state = .q2) := by
    intro x y h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact id
    | @head a b hst _ ih =>
      intro _; apply ih
      cases hst with
      | eps hr _ =>
        simp only [divMachine, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
        rcases hr with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ |
          ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
      | consume hr _ =>
        simp only [divMachine, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
        rcases hr with ⟨_, _, _, hst', _, _⟩ | ⟨_, _, _, hst', _, _⟩ |
          ⟨_, _, _, hst', _, _⟩ | ⟨_, _, _, hst', _, _⟩ |
          ⟨_, _, _, hst', _, _⟩ | ⟨_, _, _, hst', _, _⟩ |
          ⟨_, _, _, hst', _, _⟩ | ⟨_, _, _, hst', _, _⟩ <;> simp [hst']
  ext w
  constructor
  · rintro ⟨c₁, s, rEnd, hw, hr, hacc⟩
    have hacc_eq : rEnd.cfg.state = .qAcc := hacc
    have hc1_st := hwrite_st hw (Or.inl rfl)
    have hq₁_eq : c₁.state = .q2 := by
      cases hr using Relation.ReflTransGen.head_induction_on with
      | refl =>
        rcases hc1_st with h | h | h <;> rw [h] at hacc_eq <;> cases hacc_eq
      | @head _ _ hstep _ =>
        rcases hstep with ⟨cell, dir, _, hcell, htr, _, _⟩
        have hcellR : cell = .rightEnd := by
          rw [RNCSA.stackTape_getElem?_last s] at hcell; exact Option.some.inj hcell.symm
        subst hcellR
        simp only [divMachine, Set.mem_ofPred_eq] at htr
        rcases hc1_st with h | h | h
        · rw [h] at htr; exact False.elim htr
        · rw [h] at htr; exact False.elim htr
        · exact h
    obtain ⟨i, j, hi, hj, hw_eq, hslen, hval⟩ :=
      (hwrite_back hw rfl hq₁_eq).1 rfl rfl rfl
    obtain ⟨_, hdvd⟩ := (hread_back hr hacc_eq).1 hq₁_eq rfl
    have hdvd' : s.length ∣ c₁.cnt 0 := hdvd
    rw [hslen, hval] at hdvd'
    exact ⟨i, j, hi, hj, hdvd', hw_eq⟩
  · rintro ⟨i, j, hi, hj, ⟨q, hjeq⟩, rfl⟩
    have hq_pos : 1 ≤ q := by
      cases q with
      | zero => simp at hjeq; omega
      | succ _ => omega
    have hpush_a : ∀ (k : ℕ) (s : List Unit) (u : List (Fin 2)),
        divMachine.WriteSteps ⟨⟨.q1, 0, fun _ => .init, 0⟩, List.replicate k 0 ++ u, s⟩
          ⟨⟨.q1, 0, fun _ => .init, 0⟩, u, s ++ List.replicate k ()⟩ := by
      intro k
      induction k with
      | zero => intro s u; simpa using Relation.ReflTransGen.refl
      | succ k ih =>
        intro s u
        rw [List.replicate_succ, List.cons_append]
        have hst : divMachine.WriteStep
            ⟨⟨.q1, 0, fun _ => .init, 0⟩, 0 :: (List.replicate k 0 ++ u), s⟩
            ⟨⟨.q1, 0, fun _ => .init, 0⟩, List.replicate k 0 ++ u, s ++ [()]⟩ := by
          refine RNCSA_c.WriteStep.consume (ops := fun _ => .stay) ?_ (fun r => by
            fin_cases r; exact ⟨rfl, rfl, by simp [divMachine]⟩)
          have hzt : (fun _ : Fin 1 => decide ((0 : ℕ) ≠ 0)) = fun _ => false := by funext r; rfl
          dsimp only; change (.q1, some 0, fun _ => decide ((0 : ℕ) ≠ 0), .q1, [()],
            fun _ => .stay) ∈ divMachine.writeRules
          rw [hzt]; simp [divMachine]
        have hrest := ih (s ++ [()]) u
        have hrep : s ++ [()] ++ List.replicate k () = s ++ List.replicate (k + 1) () := by
          rw [List.append_assoc, List.singleton_append, ← List.replicate_succ]
        rw [hrep] at hrest
        exact Relation.ReflTransGen.head hst hrest
    have hinc_b : ∀ (k : ℕ) (v : ℕ) (s : List Unit),
        divMachine.WriteSteps ⟨⟨.q2, fun _ => v, fun _ => .inc, 0⟩, List.replicate k 1, s⟩
          ⟨⟨.q2, fun _ => v + k, fun _ => .inc, 0⟩, [], s⟩ := by
      intro k
      induction k with
      | zero => intro v s; simpa using Relation.ReflTransGen.refl
      | succ k ih =>
        intro v s
        rw [List.replicate_succ]
        have hst : divMachine.WriteStep
            ⟨⟨.q2, fun _ => v, fun _ => .inc, 0⟩, 1 :: List.replicate k 1, s⟩
            ⟨⟨.q2, fun _ => v + 1, fun _ => .inc, 0⟩, List.replicate k 1, s ++ []⟩ := by
          refine RNCSA_c.WriteStep.consume (ops := fun _ => .inc) ?_ (fun r => by
            fin_cases r; exact ⟨rfl, rfl, by simp [divMachine]⟩)
          by_cases hv : v = 0
          · have hzt : (fun _ : Fin 1 => decide (v ≠ 0)) = fun _ => false := by funext r; simp [hv]
            rw [hzt]; simp [divMachine]
          · have hzt : (fun _ : Fin 1 => decide (v ≠ 0)) = fun _ => true := by funext r; simp [hv]
            rw [hzt]; simp [divMachine]
        simp only [List.append_nil] at hst
        have hrest := ih (v + 1) s
        have hadd : (fun _ : Fin 1 => v + 1 + k) = (fun _ : Fin 1 => v + (k + 1)) := by
          funext _; omega
        rw [hadd] at hrest
        exact Relation.ReflTransGen.head hst hrest
    have hwrite_full : divMachine.WriteSteps
        ⟨divMachine.initCfg, List.replicate i 0 ++ List.replicate j 1, []⟩
        ⟨⟨.q2, fun _ => j, fun _ => .inc, 0⟩, [], List.replicate i ()⟩ := by
      obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' hi
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj
      rw [List.replicate_succ, List.cons_append]
      have hst0 : divMachine.WriteStep
          ⟨divMachine.initCfg, 0 :: (List.replicate i' 0 ++ List.replicate (j' + 1) 1), []⟩
          ⟨⟨.q1, 0, fun _ => .init, 0⟩, List.replicate i' 0 ++ List.replicate (j' + 1) 1,
            [] ++ [()]⟩ := by
        refine RNCSA_c.WriteStep.consume (ops := fun _ => .stay) ?_ (fun r => by
          fin_cases r; exact ⟨rfl, rfl, by simp [divMachine]⟩)
        have hzt : (fun _ : Fin 1 => decide ((0 : ℕ) ≠ 0)) = fun _ => false := by funext r; rfl
        change (.q0, some 0, fun _ => decide ((0 : ℕ) ≠ 0), .q1, [()],
          fun _ => .stay) ∈ divMachine.writeRules
        rw [hzt]; simp [divMachine]
      have h1 := hpush_a i' [()] (List.replicate (j' + 1) 1)
      have hrep1 : [()] ++ List.replicate i' () = List.replicate (i' + 1) () := by
        rw [List.singleton_append, ← List.replicate_succ]
      rw [hrep1] at h1
      have hst1 : divMachine.WriteStep
          ⟨⟨.q1, 0, fun _ => .init, 0⟩, 1 :: List.replicate j' 1, List.replicate (i' + 1) ()⟩
          ⟨⟨.q2, fun _ => 1, fun _ => .inc, 0⟩, List.replicate j' 1,
            List.replicate (i' + 1) () ++ []⟩ := by
        refine RNCSA_c.WriteStep.consume (ops := fun _ => .inc) ?_ (fun r => by
          fin_cases r; exact ⟨rfl, rfl, by simp [divMachine]⟩)
        have hzt : (fun _ : Fin 1 => decide ((0 : ℕ) ≠ 0)) = fun _ => false := by funext r; rfl
        change (.q1, some 1, fun _ => decide ((0 : ℕ) ≠ 0), .q2, [],
          fun _ => .inc) ∈ divMachine.writeRules
        rw [hzt]; simp [divMachine]
      simp only [List.append_nil] at hst1
      have h2 := hinc_b j' 1 (List.replicate (i' + 1) ())
      have hadd : (fun _ : Fin 1 => 1 + j') = (fun _ : Fin 1 => j' + 1) := by funext _; omega
      rw [hadd] at h2
      rw [List.replicate_succ] at h1
      exact Relation.ReflTransGen.head hst0
        (Relation.ReflTransGen.trans h1 (Relation.ReflTransGen.head hst1 h2))
    have hcellR : (RNCSA.stackTape (List.replicate i ()))[(List.replicate i ()).length + 1]? =
        some .rightEnd := RNCSA.stackTape_getElem?_last _
    have hjne : j ≠ 0 := by omega
    have henter : divMachine.ReadStep (List.replicate i ())
        ⟨⟨.q2, fun _ => j, fun _ => .inc, 0⟩, ⟨(List.replicate i ()).length + 1, by omega⟩⟩
        ⟨⟨.sweepL, fun _ => j, fun _ => .inc, 0⟩, ⟨i, by simp⟩⟩ :=
      ⟨.rightEnd, .neg, fun _ => .stay, hcellR, by simp [divMachine, hjne], by simp,
        fun r => by fin_cases r; exact ⟨rfl, rfl, by simp [divMachine]⟩⟩
    obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq_pos
    obtain ⟨rEnd, hrest, hacc⟩ := (hmulti_fwd hi q').1 0 .inc (by simp)
    have hjeq' : (q' + 1) * i = j := by rw [hjeq, mul_comm]
    rw [hjeq'] at hrest
    exact ⟨⟨.q2, fun _ => j, fun _ => .inc, 0⟩, List.replicate i (), rEnd,
      hwrite_full, Relation.ReflTransGen.head henter hrest, hacc⟩

/-! ### Section 4 Corollary (`main.tex:630`) & Proposition `non-semi` (`main.tex:638`) -/

/-- **Public disproof of the middle equality in Corollary (`main.tex:630`)**:
`main.tex:630` asserts `F̂(RNCSA ∧ NCM) = F̂_NCM(RNCSA) = F̂(NCM)`, whereas
`F̂(NCM) < F̂_NCM(RNCSA)` (strictly!) because `abcBlockLang ∈ F̂_NCM(REG) = F̂_NCM(RNCSA)`
yet `abcBlockLang ∉ F̂(NCM)`. -/
theorem not_aflClosure_ncm_eq_aflNcmClosure_rncsa :
    aflClosure ncmFamily ≠ aflNcmClosure rncsaFamily := by
  intro heq
  rw [prop_reg_rncsa.1] at heq
  have hmem : abcBlockLang ∈ (aflClosure ncmFamily).mem (Fin 3) := by
    rw [heq]; exact abcBlockLang_mem_aflNcmClosure_reg
  exact abcBlockLang_not_mem_aflClosure_ncm hmem

private lemma interFamily_rncsa_ncm :
    interFamily rncsaFamily ncmFamily = ncmFamily := by
  rw [prop_reg_rncsa.1]
  apply le_antisymm
  · intro A _ L hL
    rcases mem_interFamily_iff.mp hL with ⟨L₁, h1, L₂, h2, rfl⟩
    rw [inf_comm]
    exact ncmFamily_interReg h2 (mem_regFamily_iff.mp h1)
  · intro A _ L hL
    exact mem_interFamily_iff.mpr ⟨⊤, mem_regFamily_iff.mpr IsRegular.top, L, hL,
      (top_inf_eq L).symm⟩

/-- **Sharp repair of Corollary (`main.tex:630`)**:
`F̂(RNCSA ∧ NCM) = F̂(NCM) < F̂_NCM(RNCSA)`, and all three are semilinear full AFLs. -/
theorem cor_section4_repair :
    aflClosure (interFamily rncsaFamily ncmFamily) = aflClosure ncmFamily ∧
    aflClosure ncmFamily < aflNcmClosure rncsaFamily ∧
    IsSemilinearFamily (aflClosure (interFamily rncsaFamily ncmFamily)) ∧
    IsFullAFL (aflClosure (interFamily rncsaFamily ncmFamily)) ∧
    IsSemilinearFamily (aflNcmClosure rncsaFamily) ∧
    IsFullAFL (aflNcmClosure rncsaFamily) := by
  have h1 : aflClosure (interFamily rncsaFamily ncmFamily) = aflClosure ncmFamily := by
    rw [interFamily_rncsa_ncm]
  have hle : aflClosure ncmFamily ≤ aflNcmClosure rncsaFamily := by
    refine aflClosure_le ?_ (isFullAFL_aflNcmClosure rncsaFamily)
    rw [← interFamily_rncsa_ncm]
    intro A _ L hL
    rcases mem_interFamily_iff.mp hL with ⟨L₁, h1', L₂, h2', rfl⟩
    exact aflNcmClosure_inter_ncm (le_aflNcmClosure rncsaFamily A h1') h2'
  have hlt : aflClosure ncmFamily < aflNcmClosure rncsaFamily :=
    lt_of_le_of_ne hle not_aflClosure_ncm_eq_aflNcmClosure_rncsa
  refine ⟨h1, hlt, ?_, isFullAFL_aflClosure _, ?_, isFullAFL_aflNcmClosure _⟩
  · rw [h1]
    exact lemma2_aflClosure_semilinear isSemilinearFamily_ncmFamily isFullTrio_ncmFamily
  · exact (prop_fullAFLClosed prop_reg_rncsa.2.2 prop_reg_rncsa.2.1).1

/-- **Public disproof of the first equality in Proposition `non-semi` (`main.tex:638`)**:
`main.tex:638` asserts `F̂_NCM(RNCSA) = NCM`, whereas `abBlockLang ∈ F̂(NCM) ≤ F̂_NCM(RNCSA)`
yet `abBlockLang ∉ NCM`. -/
theorem not_aflNcmClosure_rncsa_eq_ncm :
    aflNcmClosure rncsaFamily ≠ ncmFamily := by
  intro heq
  have hmem : abBlockLang ∈ (aflNcmClosure rncsaFamily).mem Bool :=
    (le_of_lt cor_section4_repair.2.1) Bool abBlockLang_mem_aflClosure_ncm
  rw [heq] at hmem
  exact abBlockLang_not_mem_ncmFamily hmem

/-- **Sharp repair of Proposition `non-semi` (`main.tex:638`) and the four Section 4
bullet claims (`main.tex:593-601`)**:
1. `T̂(RNCSA ∧ NCM) = RNCSA ∧ NCM = NCM < RNCSA_c` (strict inclusion),
2. `RDCSA_c` (hence `RNCSA_c`) contains the non-semilinear language `divLang`,
3. consequently `RNCSA_c` is not contained in `F̂_NCM(RNCSA)` (nor in `NCM`), and
   `RDCSA_c` is not a semilinear family. -/
theorem prop_non_semi_repair :
    trioClosure (interFamily rncsaFamily ncmFamily) = ncmFamily ∧
    ncmFamily < rncsaC_Family ∧
    divLang ∈ rdcsaC_Family.mem (Fin 2) ∧
    divLang ∈ rncsaC_Family.mem (Fin 2) ∧
    ¬ IsSemilinear divLang ∧
    ¬ IsSemilinearFamily rdcsaC_Family ∧
    ¬ IsSemilinearFamily rncsaC_Family ∧
    ¬ (rncsaC_Family ≤ aflNcmClosure rncsaFamily) := by
  have htrio : trioClosure (interFamily rncsaFamily ncmFamily) = ncmFamily := by
    rw [interFamily_rncsa_ncm]
    exact le_antisymm (trioClosure_le le_rfl isFullTrio_ncmFamily) (le_trioClosure ncmFamily)
  have hdiv_rncsaC : divLang ∈ rncsaC_Family.mem (Fin 2) :=
    rdcsaC_Family_le_rncsaC_Family (Fin 2) divLang_mem_rdcsaC_Family
  have hnot_semi_rd : ¬ IsSemilinearFamily rdcsaC_Family := fun h =>
    not_isSemilinear_divLang (isSemilinearFamily_iff.mp h (Fin 2) divLang divLang_mem_rdcsaC_Family)
  have hnot_semi_rn : ¬ IsSemilinearFamily rncsaC_Family := fun h =>
    not_isSemilinear_divLang (isSemilinearFamily_iff.mp h (Fin 2) divLang hdiv_rncsaC)
  have hlt : ncmFamily < rncsaC_Family :=
    lt_of_le_of_ne ncmFamily_le_rncsaC_Family fun heq =>
      hnot_semi_rn (heq ▸ isSemilinearFamily_ncmFamily)
  have hnot_le : ¬ (rncsaC_Family ≤ aflNcmClosure rncsaFamily) := fun hle =>
    not_isSemilinear_divLang
      (isSemilinearFamily_iff.mp cor_section4_repair.2.2.2.2.1 (Fin 2) divLang
        (hle (Fin 2) hdiv_rncsaC))
  exact ⟨htrio, hlt, divLang_mem_rdcsaC_Family, hdiv_rncsaC, not_isSemilinear_divLang,
    hnot_semi_rd, hnot_semi_rn, hnot_le⟩

end Papers.arxiv_2212_01301
