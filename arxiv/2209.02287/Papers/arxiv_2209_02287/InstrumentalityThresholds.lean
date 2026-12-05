module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kees van Berkel, Tim S. Lyon, Matteo
   Pascucci, "A logical analysis of instrumentality judgments: means-end relations in the
   context of experience and expectations", arXiv:2209.02287 (v1),
   https://arxiv.org/abs/2209.02287.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02287.ComparativeInstrumentality
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Limiting Success-Ratio Thresholds, Repaired Equivalences, and Counterexamples

Formalizes the existence of available instruments that are neither good nor poor when
$0 \le r_{\mathrm{poor}} < r_{\mathrm{good}} \le 1$, the valid limiting-case implications between
syntactic entire-past (excellent) instrumentality and ratio/witness thresholds, their sharp
repaired characterizations, and genuine finite $\mathcal{L}_{\mathsf{TLAE}}$-model counterexamples
refuting the unguarded converses from `arXiv:2209.02287v1` under standard Lean axioms.

## Main declarations

- `exists_neither_goodInstr_nor_poorInstr`: whenever $0 \le r_{\mathrm{poor}} < r_{\mathrm{good}}
  \le 1$, there exists a finite $\mathcal{L}_{\mathsf{TLAE}}$-model with an available instrument
  outside both `QuasiModel.goodInstr` and `QuasiModel.poorInstr`.
- `QuasiModel.IsTLAEModel.mem_goodInstr_one_iff_failSet_empty`,
  `QuasiModel.IsTLAEModel.mem_goodInstr_one_of_satisfiesExInstrAllPast`,
  `QuasiModel.IsTLAEModel.mem_bestInstr_one_of_mem_goodInstr_one`,
  `QuasiModel.IsTLAEModel.mem_goodInstr_one_iff_mem_bestInstr_one_and_exists`: unit-threshold
  characterizations and valid implications from entire-past excellent instrumentality to
  `goodInstr ... 1` and `bestInstr ... 1`.
- `QuasiModel.satisfiesInstrAllPast_of_mem_goodInstr`,
  `QuasiModel.IsTLAEModel.satisfiesInstrAllPast_iff_exists_goodInstr`,
  `QuasiModel.IsTLAEModel.satisfiesInstrAllPast_iff_mem_goodInstr_zero`: valid implication and
  sharp characterizations relating entire-past proper instrumentality to `QuasiModel.goodInstr`.
- `goodInstr_one_not_satisfiesExInstrAllPast_counterexample`,
  `bestInstr_one_not_goodInstr_one_counterexample`,
  `satisfiesInstrAllPast_not_goodInstr_counterexample`,
  `satisfiesInstrAllPast_not_goodInstr_threeQuarters_counterexample`: genuine
  $\mathcal{L}_{\mathsf{TLAE}}$-model counterexamples for the unguarded converses.

## Source correspondence

- `Resubmission2022.tex` Section 5.2.2 (, ,
  lines 1680–1689): `exists_neither_goodInstr_nor_poorInstr`.
- `Resubmission2022.tex` Section 5.2.2 (, lines 1664–1677): limiting-case
  implications, repaired equivalences, and counterexamples in
  `section LimitingCasesAndCounterexamples`.

## Formalization Notes

- `Resubmission2022.tex` Section 5.2.2, line 1673 (`arXiv:2209.02287v1`): the display states
  $\Delta \in \mathit{Good}^{w}_{\alpha}(\varphi, 1) \iff
  w \models [\Delta^{\alpha}]^{\mathrm{ex\text{-}instr}}_{\ast} \varphi \iff
  \Delta \in \mathit{Best}^{w}_{\alpha}(\varphi, 1)$. In general
  $\mathcal{L}_{\mathsf{TLAE}}$-models only the chain
  $w \models [\Delta^{\alpha}]^{\mathrm{ex\text{-}instr}}_{\ast} \varphi \implies
  \Delta \in \mathit{Good}^{w}_{\alpha}(\varphi, 1) \implies
  \Delta \in \mathit{Best}^{w}_{\alpha}(\varphi, 1)$ holds; both converses are refuted by
  `goodInstr_one_not_satisfiesExInstrAllPast_counterexample` (a past failure at `.s1` goes
  unrecorded in `failSet` because its predecessor `.s0` lacked
  $[\Delta^{\alpha}]^{\mathrm{would}}_{\mathrm{ex}} \varphi$) and
  `bestInstr_one_not_goodInstr_one_counterexample` (all available instruments have success ratio
  $1 / 2 < 1$). Adding the condition that some available instrument attains success ratio $1$
  yields the sharp equivalence
  `QuasiModel.IsTLAEModel.mem_goodInstr_one_iff_mem_bestInstr_one_and_exists`.
- `Resubmission2022.tex` Section 5.2.2, line 1676 (`arXiv:2209.02287v1`): the display states
  $\Delta \in \mathit{Good}^{w}_{\alpha}(\varphi, n) \iff
  w \models [\Delta^{\alpha}]^{\mathrm{instr}}_{\ast} \varphi$ (with $0 < n \le 1$). For any fixed
  $r > 0$, the right-to-left implication fails in `ratioChainModel` with enough past failures
  (`satisfiesInstrAllPast_not_goodInstr_counterexample`); the sharp equivalences hold either by
  existentially quantifying $r \in (0, 1]$
  (`QuasiModel.IsTLAEModel.satisfiesInstrAllPast_iff_exists_goodInstr`) or at threshold $r = 0$
  (`QuasiModel.IsTLAEModel.satisfiesInstrAllPast_iff_mem_goodInstr_zero`).
-/

public section

namespace Papers.arxiv_2209_02287

universe u v w

/-! ## Limiting Cases, Repaired Equivalences, and Counterexamples -/

section LimitingCasesAndCounterexamples

private theorem pA5_of_subsingleton {Act : Type u} {Agent : Type v} {W : Type w}
    [Subsingleton Agent] (F : QuasiFrame Act Agent W) :
    ∀ (w : W) (l : List (Agent × ActionType Act)), l ≠ [] → (l.map Prod.fst).Nodup →
      (∀ p ∈ l, ∃ u, F.relBox w u ∧ u ∈ F.actTypeSet p.1 p.2) →
      ∃ v, F.relBox w v ∧ ∀ p ∈ l, v ∈ F.actTypeSet p.1 p.2 := by
  intro w l hne hnodup hall
  cases l with
  | nil => exact False.elim (hne rfl)
  | cons p₁ rest =>
    cases rest with
    | nil =>
      obtain ⟨v, hwv, hv⟩ := hall p₁ List.mem_cons_self
      exact ⟨v, hwv, fun q hq ↦ by rcases List.mem_singleton.mp hq with rfl; exact hv⟩
    | cons p₂ tail =>
      simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnodup
      exact False.elim (hnodup.1 (Or.inl (Subsingleton.elim p₁.1 p₂.1)))

private def ratioChainModel (a n : ℕ) : QuasiModel Unit Unit (Fin (n + 1) × Bool) where
  actSet _ _ := Set.univ
  expSet _ := {v | v.2 = true}
  relBox u v := u.2 = false ∧ u.1.1 = v.1.1 + 1
  relActBox u v := u.2 = false ∧ v.2 = false ∧ u.1.1 = v.1.1 + 1
  relPastBox v u := u.2 = false ∧ u.1.1 = v.1.1 + 1
  relHist := Relation.TransGen fun v u ↦ u.2 = false ∧ u.1.1 = v.1.1 + 1
  val k := if k = 0 then {v | v.2 = true ∨ v.1.1 < a} else ∅

private theorem ratioChain_transGen {a n : ℕ} {w u : Fin (n + 1) × Bool}
    (h : (ratioChainModel a n).relHist w u) : u.2 = false ∧ w.1.1 < u.1.1 := by
  induction h with
  | single h1 => exact ⟨h1.1, by omega⟩
  | tail _ h2 ih => exact ⟨h2.1, by omega⟩

private theorem ratioChain_reach (a : ℕ) {n : ℕ} :
    ∀ (d : ℕ) (w : Fin (n + 1) × Bool) (hd : w.1.1 + (d + 1) ≤ n),
      (ratioChainModel a n).relHist w (⟨w.1.1 + (d + 1), by omega⟩, false)
  | 0, _, _ => Relation.TransGen.single ⟨rfl, rfl⟩
  | d + 1, w, hd => (ratioChain_reach a d w (by omega)).tail ⟨rfl, by simp; omega⟩

private theorem ratioChainModel_isTLAEModel (a n : ℕ) : (ratioChainModel a n).IsTLAEModel := by
  rw [QuasiModel.isTLAEModel_iff]
  refine ⟨?_, ?_, pA5_of_subsingleton _, ?_, fun _ _ ↦ Iff.rfl, ?_, fun _ _ ↦ Iff.rfl, ?_⟩
  · rintro w u v ⟨_, hu2, hu1⟩ ⟨_, hv2, hv1⟩
    exact Prod.ext (Fin.ext (by omega)) (hu2.trans hv2.symm)
  · rintro w u ⟨hw2, _, h1⟩; exact ⟨hw2, h1⟩
  · rintro w _ ⟨v, ⟨hw2, h1⟩, _⟩; exact ⟨(v.1, false), ⟨hw2, h1⟩, by simp [ratioChainModel]⟩
  · rintro w u v ⟨hu2, hu1⟩ ⟨hv2, hv1⟩
    exact Prod.ext (Fin.ext (by omega)) (hu2.trans hv2.symm)
  · intro w
    by_cases hw : w.1.1 = n
    · exact Or.inl fun v hv ↦ by have hlt := (ratioChain_transGen hv).2; omega
    · have hlt : w.1.1 < n := by have := w.1.2; omega
      refine Or.inr ⟨(⟨n, Nat.lt_succ_self n⟩, false), ?_, fun z hz ↦ by
        have hltz := (ratioChain_transGen hz).2; simp only at hltz; omega⟩
      have heq : w.1.1 + ((n - w.1.1 - 1) + 1) = n := by omega
      convert ratioChain_reach a (n - w.1.1 - 1) w (by omega) using 2
      exact Fin.ext heq.symm

private theorem ratioChain_relPastIter {a n : ℕ} :
    ∀ {i : ℕ} (hi : i ≤ n) (v : Fin (n + 1) × Bool),
      (ratioChainModel a n).relPastIter i (0, false) v ↔ v = (⟨i, Nat.lt_succ_of_le hi⟩, false)
  | 0, _, v => by rw [QuasiFrame.relPastIter_zero]; exact eq_comm
  | i + 1, hi, v => by
    rw [QuasiFrame.relPastIter_add _ i 1]
    refine ⟨fun ⟨u, hu, huv⟩ ↦ ?_, fun hv ↦ ?_⟩
    · rw [ratioChain_relPastIter (by omega)] at hu; subst hu
      rcases (QuasiFrame.relPastIter_succ _ 0 _ v).mp huv with ⟨z, hz, hzv⟩
      rw [QuasiFrame.relPastIter_zero] at hzv; subst hzv
      exact Prod.ext (Fin.ext hz.2) hz.1
    · subst hv
      refine ⟨(⟨i, by omega⟩, false), (ratioChain_relPastIter (by omega) _).mpr rfl, ?_⟩
      exact (QuasiFrame.relPastIter_succ _ 0 _ _).mpr
        ⟨(⟨i + 1, Nat.lt_succ_of_le hi⟩, false), ⟨rfl, rfl⟩, by simp⟩

private theorem ratioChain_not_relPastIter {a n i : ℕ} (hi : n < i) (v : Fin (n + 1) × Bool) :
    ¬ (ratioChainModel a n).relPastIter i (0, false) v := by
  intro h
  have hsplit : i = n + ((i - n - 1) + 1) := by omega
  rw [hsplit, QuasiFrame.relPastIter_add] at h
  rcases h with ⟨u, hu, huv⟩
  rw [ratioChain_relPastIter le_rfl] at hu; subst hu
  rcases (QuasiFrame.relPastIter_succ _ (i - n - 1) _ v).mp huv with ⟨z, hz, _⟩
  have hz2 : z.1.1 = n + 1 := hz.2; have hzlt : z.1.1 < n + 1 := z.1.2; omega

private theorem ratioChain_actTypeSet_univ_or_empty (a n : ℕ) (Θ : ActionType Unit) :
    (ratioChainModel a n).actTypeSet () Θ =
      if Θ.evalBool (fun _ ↦ true) then Set.univ else ∅ := by
  induction Θ with
  | atom δ => simp [ratioChainModel]
  | compl Θ ih =>
    rw [QuasiFrame.actTypeSet_compl, ih, ActionType.evalBool_compl]
    cases Θ.evalBool (fun _ ↦ true) <;> simp
  | union Θ₁ Θ₂ ih₁ ih₂ =>
    rw [QuasiFrame.actTypeSet_union, ih₁, ih₂, ActionType.evalBool_union]
    cases Θ₁.evalBool (fun _ ↦ true) <;> cases Θ₂.evalBool (fun _ ↦ true) <;> simp

private theorem ratioChain_achievIndices_univ {a n : ℕ} (han : a ≤ n) {Θ : ActionType Unit}
    (hΘ : (ratioChainModel a n).actTypeSet () Θ = Set.univ) :
    (ratioChainModel a n).achievIndices (0, false) () (.var 0) Θ = (Finset.range a : Set ℕ) := by
  ext i
  simp only [QuasiModel.mem_achievIndices_iff, QuasiModel.satisfies_pastDiaIter_iff,
    QuasiModel.satisfies_and, QuasiModel.satisfies_translateAct_iff, hΘ, Set.mem_univ, true_and,
    QuasiModel.satisfies_pastDia, QuasiModel.satisfies_would_iff, QuasiModel.satisfies_var,
    Finset.mem_coe, Finset.mem_range]
  refine ⟨fun ⟨v, hv, u, hvu, hu⟩ ↦ ?_, fun hia ↦ ?_⟩
  · have hin : i ≤ n := by by_contra hgt; exact ratioChain_not_relPastIter (by omega) v hv
    rw [ratioChain_relPastIter hin] at hv; subst hv
    have hsat : (⟨i, Nat.lt_succ_of_le hin⟩, false) ∈ (ratioChainModel a n).val 0 :=
      hu _ hvu trivial
    simpa [ratioChainModel] using hsat
  · have hin : i ≤ n := by omega
    refine ⟨(⟨i, Nat.lt_succ_of_le hin⟩, false), (ratioChain_relPastIter hin _).mpr rfl,
      (⟨i + 1, by omega⟩, false), ⟨rfl, rfl⟩, fun z hz _ ↦ ?_⟩
    have hz1 : i + 1 = z.1.1 + 1 := hz.2
    simp only [ratioChainModel, ↓reduceIte, Set.mem_ofPred_eq]; exact Or.inr (by omega)

private theorem ratioChain_failIndices_univ {a n : ℕ} (han : a ≤ n) {Θ : ActionType Unit}
    (hΘ : (ratioChainModel a n).actTypeSet () Θ = Set.univ) :
    (ratioChainModel a n).failIndices (0, false) () (.var 0) Θ =
      (fun k ↦ a + k) '' (Finset.range (n - a) : Set ℕ) := by
  ext i
  simp only [QuasiModel.mem_failIndices_iff, QuasiModel.satisfies_pastDiaIter_iff,
    QuasiModel.satisfies_and, QuasiModel.satisfies_translateAct_iff, hΘ, Set.mem_univ, true_and,
    QuasiModel.satisfies_neg, QuasiModel.satisfies_var, QuasiModel.satisfies_pastDia,
    QuasiModel.satisfies_expWould_iff, Set.mem_image, Finset.mem_coe, Finset.mem_range]
  refine ⟨fun ⟨v, hv, hvnot, u, hvu, _⟩ ↦ ?_, fun ⟨k, hk, hik⟩ ↦ ?_⟩
  · have hin : i ≤ n := by by_contra hgt; exact ratioChain_not_relPastIter (by omega) v hv
    rw [ratioChain_relPastIter hin] at hv; subst hv
    have hu1 : u.1.1 = i + 1 := hvu.2; have hult : u.1.1 < n + 1 := u.1.2
    simp only [ratioChainModel, ↓reduceIte, Set.mem_ofPred_eq, Bool.false_eq_true,
      false_or, not_lt] at hvnot
    exact ⟨i - a, by omega, by omega⟩
  · subst hik
    have hin : a + k ≤ n := by omega
    refine ⟨(⟨a + k, Nat.lt_succ_of_le hin⟩, false), (ratioChain_relPastIter hin _).mpr rfl,
      by simp [ratioChainModel], (⟨a + k + 1, by omega⟩, false), ⟨rfl, rfl⟩,
      fun z _ _ hzexp ↦ ?_⟩
    simpa [ratioChainModel] using Or.inl hzexp

private theorem ratioChain_avail_and_ratio {a n : ℕ} (ha : 1 ≤ a) (han : a ≤ n)
    {Θ : ActionType Unit} (hΘ : (ratioChainModel a n).actTypeSet () Θ = Set.univ) :
    Θ ∈ (ratioChainModel a n).availInstr (0, false) () (.var 0) ∧
      (ratioChainModel a n).successRatio (0, false) () (.var 0) Θ = (a : ℝ) / (n : ℝ) := by
  have hM := ratioChainModel_isTLAEModel a n
  have hach := ratioChain_achievIndices_univ han hΘ
  have hfail := ratioChain_failIndices_univ han hΘ
  refine ⟨(QuasiModel.mem_availInstr_iff _ _ _ _ _).mpr
    ((QuasiModel.satisfiesInstrAllPast_iff _ _ _ _ _).mpr
      ⟨(QuasiModel.satisfiesCandInstrAllPast_iff _ _ _ _ _).mpr ⟨0, ?_⟩, ?_⟩), ?_⟩
  · rw [← QuasiModel.mem_achievIndices_iff, hach]; simp; omega
  · rw [QuasiModel.satisfies_expWould_iff]; intro z hz; have hz1 : 0 = z.1.1 + 1 := hz.2; omega
  · rw [hM.successRatio_eq_indices, hach, hfail, Set.ncard_coe_finset, Finset.card_range,
      Set.ncard_image_of_injective _ (fun _ _ h ↦ by omega), Set.ncard_coe_finset,
      Finset.card_range, Nat.add_sub_of_le han]

private theorem ratioChain_not_avail_of_empty {a n : ℕ} {Θ : ActionType Unit}
    (hΘ : (ratioChainModel a n).actTypeSet () Θ = ∅) :
    Θ ∉ (ratioChainModel a n).availInstr (0, false) () (.var 0) := by
  rw [QuasiModel.mem_availInstr_iff, QuasiModel.satisfiesInstrAllPast_iff,
    QuasiModel.satisfiesCandInstrAllPast_iff]
  rintro ⟨⟨i, hi⟩, _⟩
  rcases (QuasiModel.satisfies_pastDiaIter_iff _ _ _ _).mp hi with ⟨v, _, hvsat⟩
  rw [QuasiModel.satisfies_and, QuasiModel.satisfies_translateAct_iff, hΘ] at hvsat
  exact hvsat.1

/-- Whenever $0 \le r_{\mathrm{poor}} < r_{\mathrm{good}} \le 1$, there exists a finite
$\mathcal{L}_{\mathsf{TLAE}}$-model with an available instrument that qualifies as neither good
nor poor. -/
theorem exists_neither_goodInstr_nor_poorInstr {r_poor r_good : ℝ}
    (hpoor : 0 ≤ r_poor) (hlt : r_poor < r_good) (hgood : r_good ≤ 1) :
    ∃ (W : Type) (M : QuasiModel Unit Unit W) (w : W) (Δ : ActionType Unit),
      M.IsTLAEModel ∧ Δ ∈ M.availInstr w () (.var 0) ∧
        Δ ∉ M.goodInstr w () (.var 0) r_good ∧ Δ ∉ M.poorInstr w () (.var 0) r_poor := by
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
  have hq_pos : (0 : ℚ) < q := by exact_mod_cast lt_of_le_of_lt hpoor hq₁
  let a : ℕ := q.num.toNat; let n : ℕ := q.den
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have ha_pos : 1 ≤ a := by have := Int.pos_iff_toNat_pos.mp hnum_pos; omega
  have hlt_nd : (q.num : ℝ) < (q.den : ℝ) := by
    have h := hq₂.trans_le hgood
    rwa [Rat.cast_def, div_lt_one (Nat.cast_pos.mpr q.pos)] at h
  have han : a ≤ n := by
    have : q.num < (q.den : ℤ) := by exact_mod_cast hlt_nd
    omega
  have hq_eq : (q : ℝ) = (a : ℝ) / (n : ℝ) := by
    rw [Rat.cast_def]; congr 1
    have hcast : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos.le
    exact_mod_cast hcast.symm
  obtain ⟨havail, hratio⟩ := ratioChain_avail_and_ratio ha_pos han
    (Θ := .atom ()) (by simp [ratioChainModel])
  refine ⟨Fin (n + 1) × Bool, ratioChainModel a n, (0, false), .atom (),
    ratioChainModel_isTLAEModel a n, havail, ?_, ?_⟩
  · rw [QuasiModel.mem_goodInstr_iff, hratio, ← hq_eq]; exact fun ⟨_, hge⟩ ↦ not_le_of_gt hq₂ hge
  · rw [QuasiModel.mem_poorInstr_iff, hratio, ← hq_eq]; exact fun ⟨_, hle⟩ ↦ not_le_of_gt hq₁ hle

section ValidAndRepairedLimitingCases

variable {Act : Type u} {Agent : Type v} {W : Type w}

/-- An instrument has unit success ratio threshold iff it is available and has no recorded past
failures. -/
theorem QuasiModel.IsTLAEModel.mem_goodInstr_one_iff_failSet_empty {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) {w : W} {α : Agent} {φ : Formula Act Agent} {Δ : ActionType Act} :
    Δ ∈ M.goodInstr w α φ 1 ↔ Δ ∈ M.availInstr w α φ ∧ M.failSet w α φ Δ = ∅ := by
  rw [M.mem_goodInstr_iff]
  refine and_congr_right fun hΔ ↦ ?_
  rw [← hM.successRatio_eq_one_iff hΔ]
  exact ⟨fun hge ↦ le_antisymm (hM.successRatio_le_one w α φ Δ) hge, fun heq ↦ heq ▸ le_rfl⟩

/-- Entire-past excellent instrumentality implies membership in
$\mathit{Good}^{w}_{\alpha}(\phi, 1)$ in every $\mathcal{L}_{\mathsf{TLAE}}$-model. -/
theorem QuasiModel.IsTLAEModel.mem_goodInstr_one_of_satisfiesExInstrAllPast
    {M : QuasiModel Act Agent W} (hM : M.IsTLAEModel) {w : W} {α : Agent}
    {Δ : ActionType Act} {φ : Formula Act Agent} (h : M.SatisfiesExInstrAllPast w α Δ φ) :
    Δ ∈ M.goodInstr w α φ 1 := by
  have hF : M.toQuasiFrame.IsTLAEFrame := M.isTLAEModel_iff.mp hM
  rcases (M.satisfiesExInstrAllPast_iff w α Δ φ).mp h with ⟨hinstr, hall⟩
  rw [hM.mem_goodInstr_one_iff_failSet_empty]
  refine ⟨(M.mem_availInstr_iff w α φ Δ).mpr hinstr, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro θ hθ
  rcases (M.mem_failSet_iff w α φ Δ θ).mp hθ with ⟨i, rfl, hsat⟩
  rcases (M.satisfies_pastDiaIter_iff w i _).mp hsat with ⟨v, hv, hvsat⟩
  simp only [QuasiModel.satisfies_and, QuasiModel.satisfies_translateAct_iff,
    QuasiModel.satisfies_neg, QuasiModel.satisfies_pastDia] at hvsat
  rcases hvsat with ⟨hvΔ, hvnotφ, u, hvu, _⟩
  have hwu : M.relPastIter (i + 1) w u :=
    (M.toQuasiFrame.relPastIter_add i 1 w u).mpr
      ⟨v, hv, (M.toQuasiFrame.relPastIter_succ 0 v u).mpr ⟨u, hvu, by simp⟩⟩
  have huwould := (M.satisfies_pastBoxIter_iff w (i + 1) _).mp (hall (i + 1) (by omega)) u hwu
  exact hvnotφ ((M.satisfies_would_iff u α Δ φ).mp huwould v ((hF.pA10_11 u v).mpr hvu) hvΔ)

/-- Every instrument in $\mathit{Good}^{w}_{\alpha}(\phi, 1)$ belongs to
$\mathit{Best}^{w}_{\alpha}(\phi, 1)$ in any $\mathcal{L}_{\mathsf{TLAE}}$-model. -/
theorem QuasiModel.IsTLAEModel.mem_bestInstr_one_of_mem_goodInstr_one
    {M : QuasiModel Act Agent W} (hM : M.IsTLAEModel) {w : W} {α : Agent}
    {φ : Formula Act Agent} {Δ : ActionType Act} (h : Δ ∈ M.goodInstr w α φ 1) :
    Δ ∈ M.bestInstr w α φ 1 := by
  rcases (M.mem_goodInstr_iff w α φ 1 Δ).mp h with ⟨hΔ, hge⟩
  rw [hM.bestInstr_one_eq_naiveBestInstr, M.mem_naiveBestInstr_iff]
  exact ⟨hΔ, fun Γ hΓ ↦ (M.betterInstr_iff w α φ Δ Γ).mpr
    ⟨hΔ, hΓ, (hM.successRatio_le_one w α φ Γ).trans hge⟩⟩

/-- Sharp characterization relating $\mathit{Good}^{w}_{\alpha}(\phi, 1)$ and
$\mathit{Best}^{w}_{\alpha}(\phi, 1)$. -/
theorem QuasiModel.IsTLAEModel.mem_goodInstr_one_iff_mem_bestInstr_one_and_exists
    {M : QuasiModel Act Agent W} (hM : M.IsTLAEModel) {w : W} {α : Agent}
    {φ : Formula Act Agent} {Δ : ActionType Act} :
    Δ ∈ M.goodInstr w α φ 1 ↔ Δ ∈ M.bestInstr w α φ 1 ∧
      ∃ Γ ∈ M.availInstr w α φ, M.successRatio w α φ Γ = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hbest, Γ, hΓ, hΓ1⟩ ↦ ?_⟩
  · rcases (M.mem_goodInstr_iff w α φ 1 Δ).mp h with ⟨hΔ, hge⟩
    exact ⟨hM.mem_bestInstr_one_of_mem_goodInstr_one h,
      Δ, hΔ, le_antisymm (hM.successRatio_le_one w α φ Δ) hge⟩
  · rw [hM.bestInstr_one_eq_naiveBestInstr, M.mem_naiveBestInstr_iff] at hbest
    have hle := ((M.betterInstr_iff w α φ Δ Γ).mp (hbest.2 Γ hΓ)).2.2
    exact (M.mem_goodInstr_iff w α φ 1 Δ).mpr ⟨hbest.1, hΓ1 ▸ hle⟩

/-- Membership in $\mathit{Good}^{w}_{\alpha}(\phi, r)$ for any ratio $r$ implies entire-past
proper instrumentality. -/
theorem QuasiModel.satisfiesInstrAllPast_of_mem_goodInstr {M : QuasiModel Act Agent W}
    {w : W} {α : Agent} {φ : Formula Act Agent} {r : ℝ} {Δ : ActionType Act}
    (h : Δ ∈ M.goodInstr w α φ r) : M.SatisfiesInstrAllPast w α Δ φ :=
  (M.mem_availInstr_iff w α φ Δ).mp ((M.mem_goodInstr_iff w α φ r Δ).mp h).1

/-- Sharp existential characterization of entire-past proper instrumentality in terms of positive
ratio thresholds $0 < r \le 1$. -/
theorem QuasiModel.IsTLAEModel.satisfiesInstrAllPast_iff_exists_goodInstr
    {M : QuasiModel Act Agent W} (hM : M.IsTLAEModel) {w : W} {α : Agent}
    {Δ : ActionType Act} {φ : Formula Act Agent} :
    M.SatisfiesInstrAllPast w α Δ φ ↔ ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ Δ ∈ M.goodInstr w α φ r :=
  ⟨fun h ↦ let hΔ := (M.mem_availInstr_iff w α φ Δ).mpr h
      ⟨M.successRatio w α φ Δ, hM.successRatio_pos hΔ, hM.successRatio_le_one w α φ Δ,
        (M.mem_goodInstr_iff w α φ _ Δ).mpr ⟨hΔ, le_rfl⟩⟩,
    fun ⟨_, _, _, hr⟩ ↦ M.satisfiesInstrAllPast_of_mem_goodInstr hr⟩

/-- Entire-past proper instrumentality is equivalent to membership in
$\mathit{Good}^{w}_{\alpha}(\phi, 0)$ in every $\mathcal{L}_{\mathsf{TLAE}}$-model. -/
theorem QuasiModel.IsTLAEModel.satisfiesInstrAllPast_iff_mem_goodInstr_zero
    {M : QuasiModel Act Agent W} (hM : M.IsTLAEModel) {w : W} {α : Agent}
    {Δ : ActionType Act} {φ : Formula Act Agent} :
    M.SatisfiesInstrAllPast w α Δ φ ↔ Δ ∈ M.goodInstr w α φ 0 :=
  ⟨fun h ↦ let hΔ := (M.mem_availInstr_iff w α φ Δ).mpr h
      (M.mem_goodInstr_iff w α φ 0 Δ).mpr ⟨hΔ, (hM.successRatio_pos hΔ).le⟩,
    M.satisfiesInstrAllPast_of_mem_goodInstr⟩

end ValidAndRepairedLimitingCases

private inductive ExCounterWorld : Type
  | s0 | s1 | s1Alt | s2
  deriving DecidableEq

private def exCounterParent : ExCounterWorld → Option ExCounterWorld
  | .s0 => none | .s1 | .s1Alt => some .s0 | .s2 => some .s1

private def exCounterNext : ExCounterWorld → Option ExCounterWorld
  | .s0 => some .s1 | .s1 => some .s2 | _ => none

private def exCounterModel : QuasiModel Unit Unit ExCounterWorld where
  actSet _ _ := {.s1, .s2}
  expSet _ := {.s1}
  relBox u v := exCounterParent v = some u
  relActBox u v := exCounterNext u = some v
  relPastBox v u := exCounterParent v = some u
  relHist := Relation.TransGen fun v u ↦ exCounterParent v = some u
  val k := if k = 0 then {.s2} else ∅

private theorem exCounter_not_relHist_s0 (z : ExCounterWorld) :
    ¬ exCounterModel.relHist .s0 z := by
  intro h; induction h with | single h1 => nomatch h1 | tail _ _ ih => exact ih

private theorem exCounterModel_isTLAEModel : exCounterModel.IsTLAEModel := by
  rw [QuasiModel.isTLAEModel_iff]
  refine ⟨fun _ _ _ hu hv ↦ Option.some.inj (hu.symm.trans hv), ?_, pA5_of_subsingleton _, ?_,
    fun _ _ ↦ Iff.rfl, fun _ _ _ hu hv ↦ Option.some.inj (hu.symm.trans hv),
    fun _ _ ↦ Iff.rfl, ?_⟩
  · intro w u h; cases w <;> cases u <;> cases h <;> rfl
  · rintro w _ ⟨v, hrel, hvexp⟩
    have hv1 : v = .s1 := hvexp; subst hv1
    cases Option.some.inj hrel.symm
    exact ⟨.s1Alt, rfl, by simp [exCounterModel]⟩
  · intro w; cases w with
    | s0 => exact Or.inl exCounter_not_relHist_s0
    | s1 | s1Alt => exact Or.inr ⟨.s0, .single rfl, exCounter_not_relHist_s0⟩
    | s2 => exact Or.inr ⟨.s0, .head (b := .s1) rfl (.single rfl), exCounter_not_relHist_s0⟩

/-- Genuine $\mathcal{L}_{\mathsf{TLAE}}$-model counterexample showing that
$\Delta \in \mathit{Good}^{w}_{\alpha}(\phi, 1)$ does not imply entire-past excellent
instrumentality $w \models [\Delta^{\alpha}]^{\mathrm{ex\text{-}instr}}_{\ast} \phi$. -/
theorem goodInstr_one_not_satisfiesExInstrAllPast_counterexample :
    ∃ (W : Type) (M : QuasiModel Unit Unit W) (w : W) (Δ : ActionType Unit)
      (φ : Formula Unit Unit),
      M.IsTLAEModel ∧ Δ ∈ M.goodInstr w () φ 1 ∧ ¬ M.SatisfiesExInstrAllPast w () Δ φ := by
  refine ⟨ExCounterWorld, exCounterModel, .s2, .atom (), .var 0,
    exCounterModel_isTLAEModel, ?_, ?_⟩
  · rw [exCounterModel_isTLAEModel.mem_goodInstr_one_iff_failSet_empty]
    refine ⟨?_, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    · rw [QuasiModel.mem_availInstr_iff, QuasiModel.satisfiesInstrAllPast_iff,
        QuasiModel.satisfiesCandInstrAllPast_iff]
      refine ⟨⟨0, ?_⟩, ?_⟩
      · simp only [Formula.pastDiaIter_zero, QuasiModel.satisfies_and, translateAct_atom,
          QuasiModel.satisfies_actWitness, QuasiModel.satisfies_pastDia,
          QuasiModel.satisfies_would_iff, QuasiModel.satisfies_var]
        exact ⟨by simp [exCounterModel], .s1, rfl,
          fun v hrel _ ↦ by cases v <;> cases hrel; simp [exCounterModel]⟩
      · rw [QuasiModel.satisfies_expWould_iff]; intro v hrel; cases v <;> cases hrel
    · intro θ hθ
      rcases (exCounterModel.mem_failSet_iff .s2 () (.var 0) (.atom ()) θ).mp hθ with
        ⟨i, rfl, hsat⟩
      rcases (exCounterModel.satisfies_pastDiaIter_iff .s2 i _).mp hsat with ⟨v, hv, hvsat⟩
      simp only [QuasiModel.satisfies_and, translateAct_atom, QuasiModel.satisfies_actWitness,
        QuasiModel.satisfies_neg, QuasiModel.satisfies_var, QuasiModel.satisfies_pastDia,
        QuasiModel.satisfies_expWould_iff] at hvsat
      rcases hvsat with ⟨_, hvnotφ, u, hvu, huexp⟩
      match i with
      | 0 =>
        rw [QuasiFrame.relPastIter_zero] at hv; subst hv
        exact hvnotφ (by simp [exCounterModel])
      | 1 =>
        rcases (exCounterModel.toQuasiFrame.relPastIter_succ 0 .s2 v).mp hv with ⟨z, hz, hzv⟩
        rw [QuasiFrame.relPastIter_zero] at hzv; subst hzv
        cases Option.some.inj hz.symm; cases Option.some.inj hvu.symm
        have hs1φ := huexp .s1 rfl (by simp [exCounterModel]) (by simp [exCounterModel])
        simp [exCounterModel] at hs1φ
      | i + 2 =>
        rcases (exCounterModel.toQuasiFrame.relPastIter_succ (i + 1) .s2 v).mp hv with
          ⟨z₁, hz₁, hzv₁⟩
        cases Option.some.inj hz₁.symm
        rcases (exCounterModel.toQuasiFrame.relPastIter_succ i .s1 v).mp hzv₁ with
          ⟨z₂, hz₂, hzv₂⟩
        cases Option.some.inj hz₂.symm
        cases i with
        | zero => rw [QuasiFrame.relPastIter_zero] at hzv₂; subst hzv₂; cases hvu
        | succ j =>
          rcases (exCounterModel.toQuasiFrame.relPastIter_succ j .s0 v).mp hzv₂ with ⟨_, hz₃, _⟩
          cases hz₃
  · rw [QuasiModel.satisfiesExInstrAllPast_iff]; rintro ⟨_, hall⟩
    have hs0 := (exCounterModel.satisfies_pastBoxIter_iff .s2 2 _).mp (hall 2 (by omega)) .s0
      ((exCounterModel.toQuasiFrame.relPastIter_succ 1 .s2 .s0).mpr
        ⟨.s1, rfl, (exCounterModel.toQuasiFrame.relPastIter_succ 0 .s1 .s0).mpr
          ⟨.s0, rfl, by simp⟩⟩)
    have hs1φ := (exCounterModel.satisfies_would_iff .s0 () (.atom ()) (.var 0)).mp hs0
      .s1 rfl (by simp [exCounterModel])
    simp [exCounterModel] at hs1φ

/-- Genuine $\mathcal{L}_{\mathsf{TLAE}}$-model counterexample showing that
$\Delta \in \mathit{Best}^{w}_{\alpha}(\phi, 1)$ does not imply
$\Delta \in \mathit{Good}^{w}_{\alpha}(\phi, 1)$. -/
theorem bestInstr_one_not_goodInstr_one_counterexample :
    ∃ (W : Type) (M : QuasiModel Unit Unit W) (w : W) (Δ : ActionType Unit)
      (φ : Formula Unit Unit),
      M.IsTLAEModel ∧ Δ ∈ M.bestInstr w () φ 1 ∧ Δ ∉ M.goodInstr w () φ 1 := by
  have hM := ratioChainModel_isTLAEModel 1 2
  obtain ⟨havail, hratio⟩ := ratioChain_avail_and_ratio (a := 1) (n := 2) le_rfl (by omega)
    (Θ := .atom ()) (by simp [ratioChainModel])
  refine ⟨Fin 3 × Bool, ratioChainModel 1 2, (0, false), .atom (), .var 0, hM, ?_, ?_⟩
  · rw [hM.bestInstr_one_eq_naiveBestInstr, QuasiModel.mem_naiveBestInstr_iff]
    refine ⟨havail, fun Θ hΘ ↦ ?_⟩
    have hΘuniv : (ratioChainModel 1 2).actTypeSet () Θ = Set.univ := by
      have hsplit := ratioChain_actTypeSet_univ_or_empty 1 2 Θ
      cases hb : Θ.evalBool (fun _ ↦ true)
      · rw [hb] at hsplit
        simp only [Bool.false_eq_true, ↓reduceIte] at hsplit
        exact False.elim (ratioChain_not_avail_of_empty hsplit hΘ)
      · simpa [hb] using hsplit
    obtain ⟨_, hΘratio⟩ := ratioChain_avail_and_ratio (a := 1) (n := 2) le_rfl (by omega) hΘuniv
    exact ((ratioChainModel 1 2).betterInstr_iff (0, false) () (.var 0) (.atom ()) Θ).mpr
      ⟨havail, hΘ, by rw [hratio, hΘratio]⟩
  · rw [QuasiModel.mem_goodInstr_iff, hratio]; rintro ⟨_, hge⟩; norm_num at hge

/-- For every positive ratio threshold $r > 0$, entire-past proper instrumentality does not
imply membership in $\mathit{Good}^{w}_{\alpha}(\phi, r)$. -/
theorem satisfiesInstrAllPast_not_goodInstr_counterexample {r : ℝ} (hr : 0 < r) :
    ∃ (W : Type) (M : QuasiModel Unit Unit W) (w : W) (Δ : ActionType Unit)
      (φ : Formula Unit Unit),
      M.IsTLAEModel ∧ M.SatisfiesInstrAllPast w () Δ φ ∧ Δ ∉ M.goodInstr w () φ r := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / r)
  let n : ℕ := m + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨havail, hratio⟩ := ratioChain_avail_and_ratio (a := 1) (n := n) le_rfl (by omega)
    (Θ := .atom ()) (by simp [ratioChainModel])
  refine ⟨Fin (n + 1) × Bool, ratioChainModel 1 n, (0, false), .atom (), .var 0,
    ratioChainModel_isTLAEModel 1 n,
    ((ratioChainModel 1 n).mem_availInstr_iff (0, false) () (.var 0) (.atom ())).mp havail, ?_⟩
  rw [QuasiModel.mem_goodInstr_iff, hratio]; rintro ⟨_, hge⟩
  have hlt : (1 : ℝ) / (n : ℝ) < r := by
    rw [div_lt_iff₀ hn_pos]
    have hmr : 1 < (m : ℝ) * r := (div_lt_iff₀ hr).mp hm
    have hmn : (m : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_succ_self m
    nlinarith
  linarith

/-- Concrete instance at threshold $r = 3 / 4$ witnessing that entire-past proper instrumentality
does not imply membership in $\mathit{Good}^{w}_{\alpha}(\phi, 3 / 4)$. -/
theorem satisfiesInstrAllPast_not_goodInstr_threeQuarters_counterexample :
    ∃ (W : Type) (M : QuasiModel Unit Unit W) (w : W) (Δ : ActionType Unit)
      (φ : Formula Unit Unit),
      M.IsTLAEModel ∧ M.SatisfiesInstrAllPast w () Δ φ ∧
        Δ ∉ M.goodInstr w () φ ((3 : ℝ) / 4) :=
  satisfiesInstrAllPast_not_goodInstr_counterexample (by norm_num)

end LimitingCasesAndCounterexamples

end Papers.arxiv_2209_02287
