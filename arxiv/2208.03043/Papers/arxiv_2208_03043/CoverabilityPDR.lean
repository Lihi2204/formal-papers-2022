module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Amat, Silvano Dal Zilio, Thomas
   Hujsa, "Property Directed Reachability for Generalized Petri Nets", arXiv:2208.03043,
   https://arxiv.org/abs/2208.03043, DOI: https://doi.org/10.1007/978-3-030-99524-9_28. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03043.CoverabilityOARS
import Mathlib.Data.Finset.Max
import Mathlib.Order.Prod.Lex.Basic

/-!
# Concrete Deterministic PDR Algorithm and Termination for Monotonic Feared Predicates

Formalization of the concrete deterministic PDR/IC3 algorithm (`prove`, `strengthen`,
`propagateClauses`, `generateClause`, `inductivelyGeneralize`, and `pushGeneralization`,
`main.tex:757-920`) instantiated with state-based generalization `(G1)` (`GEQ_m`,
`main.tex:937-960`), and its termination, soundness, completeness, and `PDRStep` trace
realization for arbitrary (possibly unbounded) generalized Petri nets when the feared predicate
`𝔽` is monotonic (`main.tex:956-960`).

## Main definitions

- `Papers.arxiv_2208_03043.CoverPDRResult`: result `.proved R` or `.refuted` of the concrete
  coverability PDR loop.
- `Papers.arxiv_2208_03043.coverabilityPDRProve`: concrete terminating `prove` loop using `(G1)`
  (`GEQ_m`) generalization (`main.tex:757-920`, `948-960`).

## Main results

- `Papers.arxiv_2208_03043.coverabilityPDRProve_sound_proved`,
  `Papers.arxiv_2208_03043.coverabilityPDRProve_sound_refuted`: soundness and `PDRStep` trace
  realization of `coverabilityPDRProve`.
- `Papers.arxiv_2208_03043.coverabilityPDRProve_complete_iff`: completeness and termination of
  `coverabilityPDRProve` for every marked Petri net with a monotonic feared predicate
  (`main.tex:956-960`).
- `Papers.arxiv_2208_03043.coverabilityPDR_unbounded_nonvacuity`: non-degenerate witness on an
  unbounded 2-place generalized Petri net.
-/

public section

namespace Papers.arxiv_2208_03043

universe u v

section CoverabilityPDR

variable {P : Type u} {T : Type v} [Fintype P] [Fintype T]

/-- Output of the coverability PDR algorithm (`main.tex:763`). -/
inductive CoverPDRResult (P : Type u) : Type u
  /-- Terminated with a Certificate of Invariance `R` (`prove` returns `⊤`). -/
  | proved (R : LIAFormula P)
  /-- Terminated with a reachable feared marking (`prove` returns `⊥`). -/
  | refuted

/-- Output of `inductivelyGeneralize` in coverability PDR (`main.tex:883-898`). -/
private structure CoverIndGenOut {N : PetriNet P T} {initPred fearedPred : LIAFormula P}
    {Ustar : Set (Marking P)} {k : ℕ} (R : CoverRun N initPred fearedPred Ustar k)
    (b : Marking P) (start : ℕ) where
  next : CoverRun N initPred fearedPred Ustar k
  lvl : ℕ
  hlvl_lo : start - 1 ≤ lvl
  hlvl_hi : lvl ≤ k + 1
  hsub : ∀ j : Fin (k + 2), (next.oars.frameFormula j).sem ⊆ (R.oars.frameFormula j).sem
  hblocked : ∀ j : Fin (k + 1), j.val ≤ lvl →
    ∀ m, (next.oars.posFormula j).models m → ¬(b ≤ m)
  hconsec : ∀ hlt : lvl < k + 1,
    ∀ m m', (next.oars.frameFormula ⟨lvl, by omega⟩).models m →
      (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬(b ≤ m')
  hobs_mem : ∀ q ∈ R.obs, q ∈ next.obs

private noncomputable def coverIndGenLoop {N : PetriNet P T}
    {initPred fearedPred : LIAFormula P} {Ustar : Set (Marking P)} {k : ℕ}
    (R : CoverRun N initPred fearedPred Ustar k) (b : Marking P) (hb_U : b ∈ Ustar)
    (start : ℕ) (hstart : 1 ≤ start) (hstart_le : start ≤ k + 2)
    (hinit : ∀ m₀, initPred.models m₀ → ¬(b ≤ m₀))
    (hpre : ∀ m m', (R.oars.frameFormula ⟨start - 1, by omega⟩).models m →
      (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬(b ≤ m'))
    (i : ℕ) (hi_lo : start ≤ i) (hi_hi : i ≤ k + 2)
    (hinv : ∀ m m', (R.oars.frameFormula ⟨i - 1, by omega⟩).models m → ¬(b ≤ m) →
      (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬(b ≤ m')) :
    CoverIndGenOut R b start := by
  classical
  if hlt : i < k + 2 then
    let fi : Fin (k + 2) := ⟨i, hlt⟩
    if hw : ∃ m m', (R.oars.frameFormula fi).models m ∧ ¬(b ≤ m) ∧
        (m = m' ∨ N.toLTS.UnlabelledTr m m') ∧ b ≤ m' then
      let iPred : Fin (k + 2) := ⟨i - 1, by omega⟩
      have hrelInd : ∀ m m', (R.oars.frameFormula iPred).models m → ¬(b ≤ m) →
          (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬(b ≤ m') :=
        fun m m' hm hnb htr ↦ hinv m m' hm hnb htr
      let R' := R.strengthen iPred b hb_U hinit hrelInd
      exact {
        next := R'.1
        lvl := i - 1
        hlvl_lo := by omega
        hlvl_hi := by omega
        hsub := fun j ↦ by
          rw [R'.2.1]
          exact R.oars.strengthenFrame_sem_subset iPred b hinit hrelInd j
        hblocked := fun j hj m hm ↦ by
          rw [R'.2.1] at hm
          exact R.oars.strengthenFrame_not_le_of_le iPred b hinit hrelInd j
            (by dsimp [iPred]; exact hj) hm
        hconsec := fun hlt' m m' hm htr hle ↦ by
          by_cases hi1 : i - 1 = 0
          · have hfi0 : (⟨i - 1, by omega⟩ : Fin (k + 2)) = ⟨start - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hm0 : (R.oars.frameFormula ⟨start - 1, by omega⟩).models m := by
              rw [← hfi0]
              have hm' := (BoundedLIAFormula.mem_sem_iff _ m).mpr hm
              rw [R'.2.1] at hm'
              exact (BoundedLIAFormula.mem_sem_iff _ m).mp
                (R.oars.strengthenFrame_sem_subset iPred b hinit hrelInd _ hm')
            exact hpre m m' hm0 htr hle
          · have hjpos : (⟨i - 1, by omega⟩ : Fin (k + 2)) =
                (⟨i - 2, by omega⟩ : Fin (k + 1)).succ := Fin.ext (by dsimp; omega)
            have hm_old : (R.oars.frameFormula ⟨i - 1, by omega⟩).models m := by
              have hm' := (BoundedLIAFormula.mem_sem_iff _ m).mpr hm
              rw [R'.2.1] at hm'
              exact (BoundedLIAFormula.mem_sem_iff _ m).mp
                (R.oars.strengthenFrame_sem_subset iPred b hinit hrelInd _ hm')
            have hm_nb : ¬(b ≤ m) := by
              rw [hjpos, CoverCNFOARS.frameFormula_succ, R'.2.1] at hm
              exact R.oars.strengthenFrame_not_le_of_le iPred b hinit hrelInd ⟨i - 2, by omega⟩
                (by dsimp [iPred]; omega) hm
            exact hrelInd m m' hm_old hm_nb htr hle
        hobs_mem := fun q hq ↦ by rw [R'.2.2]; exact hq }
    else
      have hnext : ∀ m m', (R.oars.frameFormula fi).models m → ¬(b ≤ m) →
          (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬(b ≤ m') := by
        intro m m' hm hnb htr hle
        exact hw ⟨m, m', hm, hnb, htr, hle⟩
      exact coverIndGenLoop R b hb_U start hstart hstart_le hinit hpre (i + 1)
        (by omega) (by omega) (by simpa [fi] using hnext)
  else
    let iPred : Fin (k + 2) := ⟨k + 1, by omega⟩
    have hieq : i - 1 = k + 1 := by omega
    have hrelInd : ∀ m m', (R.oars.frameFormula iPred).models m → ¬(b ≤ m) →
        (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬(b ≤ m') :=
      fun m m' hm hnb htr ↦ hinv m m' (by simpa [iPred, hieq] using hm) hnb htr
    let R' := R.strengthen iPred b hb_U hinit hrelInd
    exact {
      next := R'.1
      lvl := k + 1
      hlvl_lo := by omega
      hlvl_hi := le_rfl
      hsub := fun j ↦ by
        rw [R'.2.1]
        exact R.oars.strengthenFrame_sem_subset iPred b hinit hrelInd j
      hblocked := fun j hj m hm ↦ by
        rw [R'.2.1] at hm
        exact R.oars.strengthenFrame_not_le_of_le iPred b hinit hrelInd j
          (by dsimp [iPred]; omega) hm
      hconsec := fun hlt' ↦ by omega
      hobs_mem := fun q hq ↦ by rw [R'.2.2]; exact hq }
termination_by k + 2 - i

private noncomputable def coverInductivelyGeneralize {N : PetriNet P T}
    {initPred fearedPred : LIAFormula P} {Ustar : Set (Marking P)} {k : ℕ}
    (R : CoverRun N initPred fearedPred Ustar k) (b : Marking P) (hb_U : b ∈ Ustar)
    (hb_obs : (geqFormula b).toLIA ∈ R.obs) (min : ℤ) (hmin_le : min ≤ (k + 1 : ℤ))
    (hpre_nonneg : 0 ≤ min →
      (∀ m₀, initPred.models m₀ → ¬(b ≤ m₀)) ∧
      ∀ m m', (R.oars.frameFormula ⟨min.toNat, by omega⟩).models m →
        (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬(b ≤ m')) :
    PLift (Relation.ReflTransGen (PDRStep N initPred fearedPred) .start .refuted) ⊕
      CoverIndGenOut R b (max 1 (min + 1).toNat) := by
  classical
  if hneg : min < 0 then
    if hc : ∃ m₀ m₁, initPred.models m₀ ∧ (m₀ = m₁ ∨ N.toLTS.UnlabelledTr m₀ m₁) ∧ b ≤ m₁ then
      exact Sum.inl ⟨R.refuted_of_initStep hb_obs hc.choose_spec.choose_spec.1
        hc.choose_spec.choose_spec.2.1 hc.choose_spec.choose_spec.2.2⟩
    else
      have h0 : ∀ m₀ m₁, initPred.models m₀ → (m₀ = m₁ ∨ N.toLTS.UnlabelledTr m₀ m₁) →
          ¬(b ≤ m₁) := fun m₀ m₁ hm₀ htr hle ↦ hc ⟨m₀, m₁, hm₀, htr, hle⟩
      have hinit : ∀ m₀, initPred.models m₀ → ¬(b ≤ m₀) :=
        fun m₀ hm₀ ↦ h0 m₀ m₀ hm₀ (Or.inl rfl)
      have hmax : max 1 (min + 1).toNat = 1 := by omega
      have hinv : ∀ m m', (R.oars.frameFormula ⟨0, by omega⟩).models m → ¬(b ≤ m) →
          (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬(b ≤ m') :=
        fun m m' hm _ htr ↦ h0 m m'
          (by rwa [show (⟨0, by omega⟩ : Fin (k + 2)) = 0 from rfl,
            CoverCNFOARS.frameFormula_zero] at hm) htr
      exact Sum.inr (coverIndGenLoop R b hb_U (max 1 (min + 1).toNat) (by omega) (by omega)
        hinit (by simpa [hmax] using h0) (max 1 (min + 1).toNat) le_rfl (by omega)
        (by simpa [hmax] using hinv))
  else
    have hnn : 0 ≤ min := le_of_not_gt hneg
    have hstart : max 1 (min + 1).toNat = min.toNat + 1 := by omega
    have hstart_le : max 1 (min + 1).toNat ≤ k + 2 := by omega
    have hpre := hpre_nonneg hnn
    have hinv : ∀ m m',
        (R.oars.frameFormula ⟨max 1 (min + 1).toNat - 1, by omega⟩).models m → ¬(b ≤ m) →
        (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬(b ≤ m') := by
      intro m m' hm _ htr
      have heq : max 1 (min + 1).toNat - 1 = min.toNat := by omega
      have hm' : (R.oars.frameFormula ⟨min.toNat, by omega⟩).models m := by
        simpa [heq] using hm
      exact hpre.2 m m' hm' htr
    exact Sum.inr (coverIndGenLoop R b hb_U (max 1 (min + 1).toNat) (by omega) hstart_le
      hpre.1 (by simpa [hstart] using hpre.2) (max 1 (min + 1).toNat) le_rfl hstart_le hinv)

/-- Invariant maintained across `pushGeneralization` in coverability PDR. -/
private def CoverPushInv {N : PetriNet P T} {initPred fearedPred : LIAFormula P}
    {Ustar : Set (Marking P)} {k : ℕ} (R : CoverRun N initPred fearedPred Ustar k)
    (states : Finset (Marking P × ℕ)) : Prop :=
  ∀ p ∈ states,
    1 ≤ p.2 ∧ p.2 ≤ k + 2 ∧
    p.1 ∈ Ustar ∧
    (geqFormula p.1).toLIA ∈ R.obs ∧
    (p.2 = k + 2 → ∀ m, (R.oars.posFormula (Fin.last k)).models m → ¬(p.1 ≤ m)) ∧
    ∀ hp : p.2 ≤ k + 1,
      (∀ m₀, initPred.models m₀ → ¬(p.1 ≤ m₀)) ∧
      (∀ m, (R.oars.frameFormula ⟨p.2, by omega⟩).models m → ¬(p.1 ≤ m)) ∧
      ∀ m m', (R.oars.frameFormula ⟨p.2 - 1, by omega⟩).models m →
        (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬(p.1 ≤ m')

private theorem coverPushInv_of_sub {N : PetriNet P T} {initPred fearedPred : LIAFormula P}
    {Ustar : Set (Marking P)} {k : ℕ} {R R' : CoverRun N initPred fearedPred Ustar k}
    {states : Finset (Marking P × ℕ)} (hinv : CoverPushInv R states)
    (hsub : ∀ j : Fin (k + 2), (R'.oars.frameFormula j).sem ⊆ (R.oars.frameFormula j).sem)
    (hobs : ∀ q ∈ R.obs, q ∈ R'.obs) :
    CoverPushInv R' states := by
  intro p hp
  rcases hinv p hp with ⟨h1, h2, hU, hmem_obs, htop, hle⟩
  refine ⟨h1, h2, hU, hobs _ hmem_obs, fun heq m hm ↦ ?_, fun hn ↦ ?_⟩
  · have hm' : (R.oars.posFormula (Fin.last k)).models m := by
      rw [← CoverCNFOARS.frameFormula_succ] at hm
      have hsem := hsub (Fin.last k).succ ((BoundedLIAFormula.mem_sem_iff _ m).mpr hm)
      rwa [BoundedLIAFormula.mem_sem_iff, CoverCNFOARS.frameFormula_succ] at hsem
    exact htop heq m hm'
  · rcases hle hn with ⟨hinit, hblk, hcon⟩
    refine ⟨hinit,
      fun m hm ↦ hblk m ((BoundedLIAFormula.mem_sem_iff _ m).mp
        (hsub _ ((BoundedLIAFormula.mem_sem_iff _ m).mpr hm))),
      fun m m' hm htr ↦ hcon m m' ((BoundedLIAFormula.mem_sem_iff _ m).mp
        (hsub _ ((BoundedLIAFormula.mem_sem_iff _ m).mpr hm))) htr⟩

/-- Tuple of upward-closed frame complements `(F₁ᶜ, …, F_{k+1}ᶜ)` for Dickson termination. -/
private noncomputable def frameComplTuple {N : PetriNet P T} {initPred fearedPred : LIAFormula P}
    {k : ℕ} (C : CoverCNFOARS N initPred fearedPred k) : Fin (k + 1) → Set (Marking P) :=
  fun i ↦ (C.posFormula i).semᶜ

/-- Well-founded lexicographic measure `(frameComplTuple, E_potential, minTypeW)` for
`pushGeneralization` in coverability PDR. -/
private noncomputable def coverPushMeasure {N : PetriNet P T}
    {initPred fearedPred : LIAFormula P} {k : ℕ} (C : CoverCNFOARS N initPred fearedPred k)
    (states : Finset (Marking P × ℕ)) :
    (Fin (k + 1) → Set (Marking P)) × ℕ × ℕ := by
  classical
  let active := states.filter (fun p ↦ p.2 ≤ k + 1)
  let epot := ∑ p ∈ active,
    if h : p.2 < k + 1 then
      if ¬(∀ m, (C.posFormula ⟨p.2, h⟩).models m → ¬(p.1 ≤ m)) then 0 else k + 2 - p.2
    else k + 2 - p.2
  let typeW := active.filter (fun p ↦
    ∃ h : p.2 < k + 1, ¬(∀ m, (C.posFormula ⟨p.2, h⟩).models m → ¬(p.1 ≤ m)))
  let minW :=
    if hw : typeW.Nonempty then (typeW.image Prod.snd).min' (hw.image Prod.snd) else k + 2
  exact (frameComplTuple C, epot, minW)

omit [Fintype P] [Fintype T] in
private def coverPushRel (P : Type u) (k : ℕ) :
    ((Fin (k + 1) → Set (Marking P)) × ℕ × ℕ) →
    ((Fin (k + 1) → Set (Marking P)) × ℕ × ℕ) → Prop :=
  Prod.Lex (TupleUpperRel (P := P) (k + 1)) (Prod.Lex (· < ·) (· < ·))

omit [Fintype P] [Fintype T] in
private theorem wellFounded_coverPushRel (P : Type u) [Finite P] (k : ℕ) :
    WellFounded (coverPushRel P k) :=
  WellFounded.prod_lex (wellFounded_tupleUpperRel (k + 1))
    (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)

private structure CoverPushState
    (N : PetriNet P T) (initPred fearedPred : LIAFormula P)
    (Ustar : Set (Marking P)) (k : ℕ) where
  run : CoverRun N initPred fearedPred Ustar k
  states : Finset (Marking P × ℕ)
  hinv : CoverPushInv run states

private noncomputable def coverPushGen {N : PetriNet P T}
    {initPred fearedPred : LIAFormula P} {Ustar : Set (Marking P)} {k : ℕ}
    (hmono : IsMonotonic fearedPred) (hU_up : IsUpperSet Ustar)
    (hU_step : ∀ m t m', N.Fires m t m' → m' ∈ Ustar → m ∈ Ustar)
    (R : CoverRun N initPred fearedPred Ustar k)
    (states : Finset (Marking P × ℕ)) (hinv : CoverPushInv R states) :
    PLift (Relation.ReflTransGen (PDRStep N initPred fearedPred) .start .refuted) ⊕
      { R' : CoverRun N initPred fearedPred Ustar k //
        (∀ j : Fin (k + 2), (R'.oars.frameFormula j).sem ⊆ (R.oars.frameFormula j).sem) ∧
        ∀ p ∈ states, ∀ m, (R'.oars.posFormula (Fin.last k)).models m → ¬(p.1 ≤ m) } :=
  let wf : WellFounded (InvImage (coverPushRel P k)
      (fun st : CoverPushState N initPred fearedPred Ustar k ↦
        coverPushMeasure st.run.oars st.states)) :=
    InvImage.wf _ (wellFounded_coverPushRel P k)
  wf.fix (C := fun st ↦
    PLift (Relation.ReflTransGen (PDRStep N initPred fearedPred) .start .refuted) ⊕
      { R' : CoverRun N initPred fearedPred Ustar k //
        (∀ j : Fin (k + 2), (R'.oars.frameFormula j).sem ⊆ (st.run.oars.frameFormula j).sem) ∧
        ∀ p ∈ st.states, ∀ m, (R'.oars.posFormula (Fin.last k)).models m → ¬(p.1 ≤ m) })
    (fun st recCall ↦ by
      classical
      let R := st.run
      let states := st.states
      have hinv : CoverPushInv R states := st.hinv
      let active := states.filter (fun p ↦ p.2 ≤ k + 1)
      if ha : active.Nonempty then
        let nMin := (active.image Prod.snd).min' (ha.image Prod.snd)
        let atMin := active.filter (fun p ↦ p.2 = nMin)
        have hAtMin : atMin.Nonempty := by
          obtain ⟨q, hq, hqn⟩ := Finset.mem_image.mp
            (Finset.min'_mem (active.image Prod.snd) (ha.image Prod.snd))
          exact ⟨q, Finset.mem_filter.mpr ⟨hq, hqn⟩⟩
        let chosen := hAtMin.choose
        have hch_mem : chosen ∈ atMin := hAtMin.choose_spec
        let b := chosen.1; let n := chosen.2
        have hch_active : chosen ∈ active := (Finset.mem_filter.mp hch_mem).1
        have hch_states : chosen ∈ states := (Finset.mem_filter.mp hch_active).1
        have hn_le : n ≤ k + 1 := (Finset.mem_filter.mp hch_active).2
        have hn_min_eq : n = nMin := (Finset.mem_filter.mp hch_mem).2
        have hch_inv := hinv chosen hch_states
        have hn_pos : 1 ≤ n := hch_inv.1
        have hb_U : b ∈ Ustar := hch_inv.2.2.1
        have hb_obs : (geqFormula b).toLIA ∈ R.obs := hch_inv.2.2.2.1
        have hpre_b := hch_inv.2.2.2.2.2 hn_le
        if hp : ∃ (m m' : Marking P) (t : T),
            (R.oars.frameFormula ⟨n, by omega⟩).models m ∧ N.Fires m t m' ∧ b ≤ m' then
          let m := hp.choose
          let m' := hp.choose_spec.choose
          let t := hp.choose_spec.choose_spec.choose
          have hm_spec := hp.choose_spec.choose_spec.choose_spec
          have hm_frame : (R.oars.frameFormula ⟨n, by omega⟩).models m := hm_spec.1
          have hm_fires : N.Fires m t m' := hm_spec.2.1
          have hm'_b : b ≤ m' := hm_spec.2.2
          have hm_U : m ∈ Ustar := hU_step m t m' hm_fires (hU_up hm'_b hb_U)
          have hgt : (geqFormula b).toLIA.models m' := by
            simpa [models_geqFormula] using hm'_b
          let R0 := R.addObligation (Or.inr hb_obs) hm_fires hgt (isMonotonic_geqFormula b)
          have hpre_m : 0 ≤ (n : ℤ) - 2 →
              (∀ m₀, initPred.models m₀ → ¬(m ≤ m₀)) ∧
              ∀ x y, (R0.1.oars.frameFormula ⟨((n : ℤ) - 2).toNat, by omega⟩).models x →
                (x = y ∨ N.toLTS.UnlabelledTr x y) → ¬(m ≤ y) := by
            intro hnn
            have hn2 : 2 ≤ n := by omega
            have hm_disj_prev : ∀ x, (R.oars.frameFormula ⟨n - 1, by omega⟩).models x →
                ¬(m ≤ x) := by
              intro x hx hmx
              let d : Marking P := fun p ↦ x p - m p
              have hadd := PetriNet.fires_add d hm_fires
              have hxm : m + d = x := by
                ext p; exact Nat.add_sub_of_le (hmx p)
              rw [hxm] at hadd
              have hle_b : b ≤ m' + d := fun p ↦
                le_trans (hm'_b p) (Nat.le_add_right _ _)
              exact hpre_b.2.2 x (m' + d) hx
                (Or.inr ⟨t, (N.toLTS_tr x t (m' + d)).mpr hadd⟩) hle_b
            have hinit_m : ∀ m₀, initPred.models m₀ → ¬(m ≤ m₀) := fun m₀ hm₀ ↦
              hm_disj_prev m₀ (R.oars.frame_mono_le (Fin.zero_le ⟨n - 1, by omega⟩)
                (by rwa [CoverCNFOARS.frameFormula_zero]))
            refine ⟨hinit_m, fun x y hx hxy ↦ ?_⟩
            rw [R0.2.1] at hx
            have heq_idx : ((n : ℤ) - 2).toNat = n - 2 := by omega
            have hx' : (R.oars.frameFormula ⟨n - 2, by omega⟩).models x := by
              simpa [heq_idx] using hx
            rcases hxy with rfl | hstep
            · exact hm_disj_prev x (R.oars.frame_mono_le (Fin.le_def.mpr (by simp; omega)) hx')
            · have hy_prev : (R.oars.frameFormula ⟨n - 1, by omega⟩).models y := by
                have hcon := R.oars.frame_consec ⟨n - 2, by omega⟩ hx' (Or.inr hstep)
                have hfin : (⟨n - 2, by omega⟩ : Fin (k + 1)).succ = ⟨n - 1, by omega⟩ :=
                  Fin.ext (by simp; omega)
                rwa [hfin] at hcon
              exact hm_disj_prev y hy_prev
          match coverInductivelyGeneralize R0.1 m hm_U R0.2.2.2.1 ((n : ℤ) - 2) (by omega)
              hpre_m with
          | Sum.inl hcounter => exact Sum.inl hcounter
          | Sum.inr out =>
            let R' := out.next; let l := out.lvl
            let states' := insert (m, l + 1) states
            have hinv' : CoverPushInv R' states' := by
              intro q hq
              rcases Finset.mem_insert.mp hq with rfl | hq
              · refine ⟨by omega, by have := out.hlvl_hi; omega, hm_U,
                  out.hobs_mem _ R0.2.2.2.1, ?_, fun hl1 ↦ ?_⟩
                · intro hl_top m₁ hm₁
                  have hl_eq : l = k + 1 := by omega
                  exact out.hblocked (Fin.last k) (by dsimp [l] at hl_eq; simp [hl_eq]) m₁ hm₁
                · have hl_lt : l < k + 1 := by omega
                  have hfin : (⟨l + 1, by omega⟩ : Fin (k + 2)) =
                      (⟨l, hl_lt⟩ : Fin (k + 1)).succ := Fin.ext rfl
                  have hblk : ∀ x, (R'.oars.frameFormula ⟨l + 1, by omega⟩).models x →
                      ¬(m ≤ x) := fun x hx ↦ by
                    rw [hfin, CoverCNFOARS.frameFormula_succ] at hx
                    exact out.hblocked ⟨l, hl_lt⟩ le_rfl x hx
                  have hinit_m : ∀ m₀, initPred.models m₀ → ¬(m ≤ m₀) := fun m₀ hm₀ ↦
                    hblk m₀ (R'.oars.frame_mono_le (Fin.zero_le _)
                      (by rwa [CoverCNFOARS.frameFormula_zero]))
                  exact ⟨hinit_m, hblk, out.hconsec hl_lt⟩
              · refine coverPushInv_of_sub hinv (fun j ↦ ?_) (fun q hq ↦ ?_) q hq
                · rw [← R0.2.1]; exact out.hsub j
                · exact out.hobs_mem q (by rw [R0.2.2.2.2]; exact List.mem_cons_of_mem _ hq)
            have hm_posFrame : (R.oars.posFormula ⟨n - 1, by omega⟩).models m := by
              have hfin : (⟨n, by omega⟩ : Fin (k + 2)) = (⟨n - 1, by omega⟩ : Fin (k + 1)).succ :=
                Fin.ext (by simp; omega)
              rw [hfin, CoverCNFOARS.frameFormula_succ] at hm_frame
              exact hm_frame
            have hsub_compl : ∀ j : Fin (k + 1),
                frameComplTuple R.oars j ⊆ frameComplTuple R'.oars j := by
              intro j x hx hmem
              apply hx
              rw [← CoverCNFOARS.frameFormula_succ] at hmem
              have hmem' := out.hsub j.succ hmem
              simpa [R0.2.1, CoverCNFOARS.frameFormula_succ] using hmem'
            have hmeas : coverPushRel P k (coverPushMeasure R'.oars states')
                (coverPushMeasure R.oars states) := by
              by_cases hstrict : ∃ j : Fin (k + 1),
                  frameComplTuple R.oars j ⊂ frameComplTuple R'.oars j
              · rw [coverPushRel, Prod.lex_def]
                refine Or.inl ?_
                change TupleUpperRel (k + 1) (frameComplTuple R'.oars) (frameComplTuple R.oars)
                refine tupleUpperRel_iff.mpr ⟨fun j ↦ ⟨?_, ?_⟩, hsub_compl, hstrict⟩
                · dsimp only [frameComplTuple]; rw [CoverCNFOARS.posFormula_def]
                  exact isUpperSet_compl_coverFrameFormula hmono _
                · dsimp only [frameComplTuple]; rw [CoverCNFOARS.posFormula_def]
                  exact isUpperSet_compl_coverFrameFormula hmono _
              · have hframes_eq : ∀ j : Fin (k + 1),
                    (R'.oars.posFormula j).sem = (R.oars.posFormula j).sem := by
                  intro j
                  apply Set.Subset.antisymm
                  · intro x hx
                    rw [← CoverCNFOARS.frameFormula_succ] at hx
                    have hx' := out.hsub j.succ hx
                    simpa [R0.2.1, CoverCNFOARS.frameFormula_succ] using hx'
                  · intro x hx
                    by_contra hnot
                    exact hstrict ⟨j, ssubset_iff_subset_ne.mpr ⟨hsub_compl j, fun heq ↦
                      have h1 : x ∈ frameComplTuple R'.oars j := hnot
                      by rw [← heq] at h1; exact h1 hx⟩⟩
                have heq_tuple : frameComplTuple R'.oars = frameComplTuple R.oars := by
                  ext j x; simp [frameComplTuple, hframes_eq j]
                have hl_lt_n1 : l < n - 1 := by
                  by_contra hge
                  have hge' : n - 1 ≤ l := by omega
                  have hblk := out.hblocked ⟨n - 1, by omega⟩ (by simp; omega) m
                  have hm' : (R'.oars.posFormula ⟨n - 1, by omega⟩).models m := by
                    have hm_sem : m ∈ (R.oars.posFormula ⟨n - 1, by omega⟩).sem :=
                      (BoundedLIAFormula.mem_sem_iff _ m).mpr hm_posFrame
                    rw [← hframes_eq ⟨n - 1, by omega⟩] at hm_sem
                    exact (BoundedLIAFormula.mem_sem_iff _ m).mp hm_sem
                  exact hblk hm' (le_refl m)
                have hl_eq : l + 1 = n - 1 := by
                  have hlo := out.hlvl_lo
                  have hstart_eq : max 1 (((n : ℤ) - 2) + 1).toNat = n - 1 := by omega
                  omega
                have hnot_mem : (m, n - 1) ∉ active := by
                  intro hmem
                  have hge := Finset.min'_le (active.image Prod.snd) (n - 1)
                    (Finset.mem_image.mpr ⟨(m, n - 1), hmem, rfl⟩)
                  omega
                have htypeW_m : ∃ h : l + 1 < k + 1,
                    ¬(∀ x, (R'.oars.posFormula ⟨l + 1, h⟩).models x → ¬(m ≤ x)) := by
                  refine ⟨by omega, fun hfor ↦ ?_⟩
                  have hm' : (R'.oars.posFormula ⟨l + 1, by omega⟩).models m := by
                    have hfin : (⟨l + 1, by omega⟩ : Fin (k + 1)) = ⟨n - 1, by omega⟩ :=
                      Fin.ext (by simp [hl_eq])
                    rw [hfin]
                    have hm_sem : m ∈ (R.oars.posFormula ⟨n - 1, by omega⟩).sem :=
                      (BoundedLIAFormula.mem_sem_iff _ m).mpr hm_posFrame
                    rw [← hframes_eq ⟨n - 1, by omega⟩] at hm_sem
                    exact (BoundedLIAFormula.mem_sem_iff _ m).mp hm_sem
                  exact hfor m hm' (le_refl m)
                have hact' : states'.filter (fun q ↦ q.2 ≤ k + 1) =
                    insert (m, l + 1) active := by
                  ext q
                  simp only [states', active, Finset.mem_filter, Finset.mem_insert]
                  constructor
                  · rintro ⟨rfl | hq, hle⟩
                    · exact Or.inl rfl
                    · exact Or.inr ⟨hq, hle⟩
                  · rintro (rfl | ⟨hq, hle⟩)
                    · exact ⟨Or.inl rfl, by omega⟩
                    · exact ⟨Or.inr hq, hle⟩
                have hsem_iff : ∀ (j : Fin (k + 1)) (x : Marking P),
                    (R'.oars.posFormula j).models x ↔ (R.oars.posFormula j).models x :=
                  fun j x ↦ by
                    have := Set.ext_iff.mp (hframes_eq j) x
                    simpa [BoundedLIAFormula.mem_sem_iff] using this
                have hepot_eq : (coverPushMeasure R'.oars states').2.1 =
                    (coverPushMeasure R.oars states).2.1 := by
                  dsimp only [coverPushMeasure]
                  rw [hact', Finset.sum_insert (by simpa [hl_eq] using hnot_mem)]
                  have hzero : (if h : (m, l + 1).2 < k + 1 then
                      if ¬(∀ x, (R'.oars.posFormula ⟨(m, l + 1).2, h⟩).models x →
                        ¬((m, l + 1).1 ≤ x))
                      then 0 else k + 2 - (m, l + 1).2 else k + 2 - (m, l + 1).2) = 0 := by
                    simp [htypeW_m.1, htypeW_m.2]
                  rw [hzero, zero_add]
                  exact Finset.sum_congr rfl fun q _ ↦ by
                    by_cases hq : q.2 < k + 1
                    · simp only [hq, ↓reduceDIte, hsem_iff]
                    · simp only [hq, ↓reduceDIte]
                have hminW_lt : (coverPushMeasure R'.oars states').2.2 <
                    (coverPushMeasure R.oars states).2.2 := by
                  dsimp only [coverPushMeasure]
                  let typeW := active.filter (fun q ↦
                    ∃ h : q.2 < k + 1, ¬(∀ x, (R.oars.posFormula ⟨q.2, h⟩).models x → ¬(q.1 ≤ x)))
                  let typeW' := (states'.filter (fun q ↦ q.2 ≤ k + 1)).filter (fun q ↦
                    ∃ h : q.2 < k + 1, ¬(∀ x, (R'.oars.posFormula ⟨q.2, h⟩).models x → ¬(q.1 ≤ x)))
                  have htw' : typeW'.Nonempty := by
                    refine ⟨(m, l + 1), Finset.mem_filter.mpr ⟨?_, htypeW_m⟩⟩
                    rw [hact']; exact Finset.mem_insert_self _ _
                  have hmin'_eq : (typeW'.image Prod.snd).min' (htw'.image Prod.snd) = l + 1 := by
                    apply le_antisymm
                    · refine Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(m, l + 1), ?_, rfl⟩)
                      exact Finset.mem_filter.mpr
                        ⟨by rw [hact']; exact Finset.mem_insert_self _ _, htypeW_m⟩
                    · apply Finset.le_min'
                      intro y hy
                      rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
                      rw [Finset.mem_filter, hact', Finset.mem_insert] at hq
                      rcases hq.1 with rfl | hq_act
                      · exact le_rfl
                      · have hge := Finset.min'_le (active.image Prod.snd) q.2
                          (Finset.mem_image.mpr ⟨q, hq_act, rfl⟩)
                        omega
                  have htw'_if : (if hw : typeW'.Nonempty then
                      (typeW'.image Prod.snd).min' (hw.image Prod.snd) else k + 2) = l + 1 := by
                    split_ifs; exact hmin'_eq
                  rw [htw'_if]
                  split_ifs with htw
                  · have hmem_tw := Finset.min'_mem (typeW.image Prod.snd) (htw.image Prod.snd)
                    rcases Finset.mem_image.mp hmem_tw with ⟨q, hq, hq2⟩
                    have hq_act := (Finset.mem_filter.mp hq).1
                    have hge := Finset.min'_le (active.image Prod.snd) q.2
                      (Finset.mem_image.mpr ⟨q, hq_act, rfl⟩)
                    rw [← hq2]; omega
                  · omega
                rw [coverPushRel, Prod.lex_def]; right; refine ⟨heq_tuple, ?_⟩
                rw [Prod.lex_def]; right; exact ⟨hepot_eq, hminW_lt⟩
            match recCall ⟨R', states', hinv'⟩ hmeas with
            | Sum.inl hcounter => exact Sum.inl hcounter
            | Sum.inr ⟨R'', hsub'', hdisj''⟩ =>
              exact Sum.inr ⟨R'', fun j ↦ (hsub'' j).trans (by
                have h1 := out.hsub j; rwa [R0.2.1] at h1),
                fun q hq ↦ hdisj'' q (Finset.mem_insert_of_mem hq)⟩
        else
          have hunsat_n : ∀ x y, (R.oars.frameFormula ⟨n, by omega⟩).models x →
              (x = y ∨ N.toLTS.UnlabelledTr x y) → ¬(b ≤ y) := by
            intro x y hx hxy hby
            rcases hxy with rfl | ⟨t, hfires⟩
            · exact hpre_b.2.1 x hx hby
            · exact hp ⟨x, y, t, hx, (N.toLTS_tr x t y).mp hfires, hby⟩
          match coverInductivelyGeneralize R b hb_U hb_obs (n : ℤ) (by omega)
              (fun _ ↦ ⟨hpre_b.1, by simpa using hunsat_n⟩) with
          | Sum.inl hcounter => exact Sum.inl hcounter
          | Sum.inr out =>
            let R' := out.next; let l := out.lvl
            let states' := insert (b, l + 1) (states.erase (b, n))
            have hstart_eq : max 1 ((n : ℤ) + 1).toNat = n + 1 := by omega
            have hl_ge : n ≤ l := by have := out.hlvl_lo; omega
            have hinv' : CoverPushInv R' states' := by
              intro q hq
              rcases Finset.mem_insert.mp hq with rfl | hq
              · refine ⟨by omega, by have := out.hlvl_hi; omega, hb_U,
                  out.hobs_mem _ hb_obs, ?_, fun hl1 ↦ ?_⟩
                · intro hl_top m₁ hm₁
                  have hl_eq : l = k + 1 := by omega
                  exact out.hblocked (Fin.last k) (by dsimp [l] at hl_eq; simp [hl_eq]) m₁ hm₁
                · have hl_lt : l < k + 1 := by omega
                  have hfin : (⟨l + 1, by omega⟩ : Fin (k + 2)) =
                      (⟨l, hl_lt⟩ : Fin (k + 1)).succ := Fin.ext rfl
                  have hblk : ∀ x, (R'.oars.frameFormula ⟨l + 1, by omega⟩).models x →
                      ¬(b ≤ x) := fun x hx ↦ by
                    rw [hfin, CoverCNFOARS.frameFormula_succ] at hx
                    exact out.hblocked ⟨l, hl_lt⟩ le_rfl x hx
                  exact ⟨hpre_b.1, hblk, out.hconsec hl_lt⟩
              · exact coverPushInv_of_sub hinv out.hsub out.hobs_mem q (Finset.mem_of_mem_erase hq)
            have hsub_compl : ∀ j : Fin (k + 1),
                frameComplTuple R.oars j ⊆ frameComplTuple R'.oars j :=
              fun j x hx hmem ↦ hx (by
                rw [← CoverCNFOARS.frameFormula_succ] at hmem ⊢
                exact out.hsub j.succ hmem)
            have hmeas : coverPushRel P k (coverPushMeasure R'.oars states')
                (coverPushMeasure R.oars states) := by
              by_cases hstrict : ∃ j : Fin (k + 1),
                  frameComplTuple R.oars j ⊂ frameComplTuple R'.oars j
              · rw [coverPushRel, Prod.lex_def]
                refine Or.inl ?_
                change TupleUpperRel (k + 1) (frameComplTuple R'.oars) (frameComplTuple R.oars)
                refine tupleUpperRel_iff.mpr ⟨fun j ↦ ⟨?_, ?_⟩, hsub_compl, hstrict⟩
                · dsimp only [frameComplTuple]; rw [CoverCNFOARS.posFormula_def]
                  exact isUpperSet_compl_coverFrameFormula hmono _
                · dsimp only [frameComplTuple]; rw [CoverCNFOARS.posFormula_def]
                  exact isUpperSet_compl_coverFrameFormula hmono _
              · have hframes_eq : ∀ j : Fin (k + 1),
                    (R'.oars.posFormula j).sem = (R.oars.posFormula j).sem := by
                  intro j
                  apply Set.Subset.antisymm (by
                    intro x hx
                    rw [← CoverCNFOARS.frameFormula_succ] at hx ⊢
                    exact out.hsub j.succ hx)
                  intro x hx
                  by_contra hnot
                  exact hstrict ⟨j, ssubset_iff_subset_ne.mpr ⟨hsub_compl j, fun heq ↦
                    have h1 : x ∈ frameComplTuple R'.oars j := hnot
                    by rw [← heq] at h1; exact h1 hx⟩⟩
                have heq_tuple : frameComplTuple R'.oars = frameComplTuple R.oars := by
                  ext j x; simp [frameComplTuple, hframes_eq j]
                have hsem_iff : ∀ (j : Fin (k + 1)) (x : Marking P),
                    (R'.oars.posFormula j).models x ↔ (R.oars.posFormula j).models x :=
                  fun j x ↦ by
                    have := Set.ext_iff.mp (hframes_eq j) x
                    simpa [BoundedLIAFormula.mem_sem_iff] using this
                have hepot_lt : (coverPushMeasure R'.oars states').2.1 <
                    (coverPushMeasure R.oars states).2.1 := by
                  dsimp only [coverPushMeasure]
                  let f : Marking P × ℕ → ℕ := fun p ↦
                    if h : p.2 < k + 1 then
                      if ¬(∀ x, (R.oars.posFormula ⟨p.2, h⟩).models x → ¬(p.1 ≤ x))
                      then 0 else k + 2 - p.2
                    else k + 2 - p.2
                  let f' : Marking P × ℕ → ℕ := fun p ↦
                    if h : p.2 < k + 1 then
                      if ¬(∀ x, (R'.oars.posFormula ⟨p.2, h⟩).models x → ¬(p.1 ≤ x))
                      then 0 else k + 2 - p.2
                    else k + 2 - p.2
                  have hf_eq : ∀ p, f' p = f p := fun p ↦ by
                    dsimp only [f, f']
                    by_cases h1 : p.2 < k + 1
                    · simp only [h1, ↓reduceDIte, hsem_iff]
                    · simp only [h1, ↓reduceDIte]
                  have hchosen_typeE : f (b, n) = k + 2 - n := by
                    dsimp only [f]
                    by_cases hlt : n < k + 1
                    · have hblk : ∀ x, (R.oars.posFormula ⟨n, hlt⟩).models x → ¬(b ≤ x) := by
                        intro x hx
                        have hb' := out.hblocked ⟨n, hlt⟩ (by dsimp [l] at hl_ge; exact hl_ge) x
                        exact hb' ((hsem_iff ⟨n, hlt⟩ x).mpr hx)
                      simp only [hlt, ↓reduceDIte]
                      exact ite_eq_right (not_not.mpr hblk)
                    · simp [hlt]
                  let act' := states'.filter (fun p ↦ p.2 ≤ k + 1)
                  have hsum_erase : (∑ p ∈ active, f p) =
                      f (b, n) + ∑ p ∈ active.erase (b, n), f p :=
                    (Finset.add_sum_erase active f hch_active).symm
                  by_cases hl_top : l + 1 ≤ k + 1
                  · have hact' : act' = insert (b, l + 1) (active.erase (b, n)) := by
                      ext q
                      simp only [act', states', active, Finset.mem_filter, Finset.mem_insert,
                        Finset.mem_erase]
                      constructor
                      · rintro ⟨rfl | ⟨hne, hq⟩, hle⟩
                        · exact Or.inl rfl
                        · exact Or.inr ⟨hne, hq, hle⟩
                      · rintro (rfl | ⟨hne, hq, hle⟩)
                        · exact ⟨Or.inl rfl, hl_top⟩
                        · exact ⟨Or.inr ⟨hne, hq⟩, hle⟩
                    have hsum_act' : (∑ p ∈ act', f' p) = ∑ p ∈ act', f p :=
                      Finset.sum_congr rfl (fun p _ ↦ hf_eq p)
                    change (∑ p ∈ act', f' p) < ∑ p ∈ active, f p
                    rw [hsum_act', hact', hsum_erase]
                    have hle_ins : (∑ p ∈ insert (b, l + 1) (active.erase (b, n)), f p) ≤
                        f (b, l + 1) + ∑ p ∈ active.erase (b, n), f p := by
                      by_cases hmem : (b, l + 1) ∈ active.erase (b, n)
                      · rw [Finset.insert_eq_of_mem hmem]; exact Nat.le_add_left _ _
                      · rw [Finset.sum_insert hmem]
                    have hf_new_lt : f (b, l + 1) < f (b, n) := by
                      rw [hchosen_typeE]; dsimp only [f]; split_ifs <;> omega
                    omega
                  · have hact' : act' = active.erase (b, n) := by
                      ext q
                      simp only [act', states', active, Finset.mem_filter, Finset.mem_insert,
                        Finset.mem_erase]
                      constructor
                      · rintro ⟨rfl | ⟨hne, hq⟩, hle⟩
                        · exfalso; exact hl_top hle
                        · exact ⟨hne, hq, hle⟩
                      · rintro ⟨hne, hq, hle⟩; exact ⟨Or.inr ⟨hne, hq⟩, hle⟩
                    have hsum_act' : (∑ p ∈ act', f' p) = ∑ p ∈ act', f p :=
                      Finset.sum_congr rfl (fun p _ ↦ hf_eq p)
                    change (∑ p ∈ act', f' p) < ∑ p ∈ active, f p
                    rw [hsum_act', hact', hsum_erase]; omega
                rw [coverPushRel, Prod.lex_def]; right; refine ⟨heq_tuple, ?_⟩
                rw [Prod.lex_def]; exact Or.inl hepot_lt
            match recCall ⟨R', states', hinv'⟩ hmeas with
            | Sum.inl hcounter => exact Sum.inl hcounter
            | Sum.inr ⟨R'', hsub'', hdisj''⟩ =>
              refine Sum.inr ⟨R'', fun j ↦ (hsub'' j).trans (out.hsub j), fun q hq m hm ↦ ?_⟩
              by_cases hq_eq : q = (b, n)
              · subst hq_eq; exact hdisj'' (b, l + 1) (Finset.mem_insert_self _ _) m hm
              · exact hdisj'' q (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hq_eq, hq⟩)) m hm
      else
        exact Sum.inr ⟨R, fun _ ↦ Set.Subset.rfl, fun p hp m hm ↦ by
          have hp_eq : p.2 = k + 2 := by
            have hle := (hinv p hp).2.1
            by_contra hne
            exact ha ⟨p, Finset.mem_filter.mpr ⟨hp, by omega⟩⟩
          exact (hinv p hp).2.2.2.2.1 hp_eq m hm⟩)
    ⟨R, states, hinv⟩

private structure CoverStrState
    (N : PetriNet P T) (initPred fearedPred : LIAFormula P)
    (Ustar : Set (Marking P)) (k : ℕ) where
  run : CoverRun N initPred fearedPred Ustar k
  hprev : ∀ hpos : 0 < k, ∀ m m',
    (run.oars.posFormula ⟨k - 1, by omega⟩).models m →
    (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬fearedPred.models m'

/-- Concrete `strengthen` (`fun:strengthen`, `main.tex:803-828`) for coverability PDR,
terminating via Dickson's lemma (`wellFounded_upperRel`). -/
private noncomputable def coverStrengthen {N : PetriNet P T}
    {initPred fearedPred : LIAFormula P} {Ustar : Set (Marking P)} {k : ℕ}
    (hmono : IsMonotonic fearedPred) (hU_up : IsUpperSet Ustar)
    (hU_base : fearedPred.sem ⊆ Ustar)
    (hU_step : ∀ m t m', N.Fires m t m' → m' ∈ Ustar → m ∈ Ustar)
    (R : CoverRun N initPred fearedPred Ustar k)
    (hprev : ∀ hpos : 0 < k, ∀ m m',
      (R.oars.posFormula ⟨k - 1, by omega⟩).models m →
      (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬fearedPred.models m') :
    PLift (Relation.ReflTransGen (PDRStep N initPred fearedPred) .start .refuted) ⊕
      { R' : CoverRun N initPred fearedPred Ustar k //
        (∀ j : Fin (k + 2), (R'.oars.frameFormula j).sem ⊆ (R.oars.frameFormula j).sem) ∧
        ∀ m m', (R'.oars.posFormula (Fin.last k)).models m →
          (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬fearedPred.models m' } :=
  let wf : WellFounded (InvImage (UpperRel (P := P))
      (fun st : CoverStrState N initPred fearedPred Ustar k ↦
        (st.run.oars.posFormula (Fin.last k)).semᶜ)) :=
    InvImage.wf _ wellFounded_upperRel
  wf.fix (C := fun st ↦
    PLift (Relation.ReflTransGen (PDRStep N initPred fearedPred) .start .refuted) ⊕
      { R' : CoverRun N initPred fearedPred Ustar k //
        (∀ j : Fin (k + 2), (R'.oars.frameFormula j).sem ⊆ (st.run.oars.frameFormula j).sem) ∧
        ∀ m m', (R'.oars.posFormula (Fin.last k)).models m →
          (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬fearedPred.models m' })
    (fun st recCall ↦ by
      classical
      let R := st.run
      have hprev := st.hprev
      if hw : ∃ (m m' : Marking P) (t : T),
          (R.oars.posFormula (Fin.last k)).models m ∧ N.Fires m t m' ∧ fearedPred.models m' then
        let m := hw.choose
        let m' := hw.choose_spec.choose
        let t := hw.choose_spec.choose_spec.choose
        have hm_spec := hw.choose_spec.choose_spec.choose_spec
        have hm_frame : (R.oars.posFormula (Fin.last k)).models m := hm_spec.1
        have hm_fires : N.Fires m t m' := hm_spec.2.1
        have hm'_F : fearedPred.models m' := hm_spec.2.2
        have hm_U : m ∈ Ustar :=
          hU_step m t m' hm_fires (hU_base ((BoundedLIAFormula.mem_sem_iff _ m').mpr hm'_F))
        let R0 := R.addObligation (Or.inl rfl) hm_fires hm'_F hmono
        have hpre_m : 0 ≤ (k + 1 : ℤ) - 2 →
            (∀ m₀, initPred.models m₀ → ¬(m ≤ m₀)) ∧
            ∀ x y, (R0.1.oars.frameFormula ⟨((k + 1 : ℤ) - 2).toNat, by omega⟩).models x →
              (x = y ∨ N.toLTS.UnlabelledTr x y) → ¬(m ≤ y) := by
          intro hnn
          have hkpos : 0 < k := by omega
          have hm_disj_k : ∀ x, (R.oars.posFormula ⟨k - 1, by omega⟩).models x → ¬(m ≤ x) := by
            intro x hx hmx
            let d : Marking P := fun p ↦ x p - m p
            have hadd := PetriNet.fires_add d hm_fires
            have hxm : m + d = x := by
              ext p; exact Nat.add_sub_of_le (hmx p)
            rw [hxm] at hadd
            have hle_m' : m' ≤ m' + d := fun p ↦ Nat.le_add_right _ _
            have hF' : fearedPred.models (m' + d) :=
              (isMonotonic_iff_le fearedPred).mp hmono m' _ hle_m' hm'_F
            exact hprev hkpos x (m' + d) hx
              (Or.inr ⟨t, (N.toLTS_tr x t (m' + d)).mpr hadd⟩) hF'
          have hinit_m : ∀ m₀, initPred.models m₀ → ¬(m ≤ m₀) := fun m₀ hm₀ ↦ by
            have hm0_f := R.oars.frame_mono_le
              (Fin.zero_le (⟨k - 1, by omega⟩ : Fin (k + 1)).succ)
              (by rwa [CoverCNFOARS.frameFormula_zero])
            rw [CoverCNFOARS.frameFormula_succ] at hm0_f
            exact hm_disj_k m₀ hm0_f
          refine ⟨hinit_m, fun x y hx hxy ↦ ?_⟩
          rw [R0.2.1] at hx
          have heq_idx : ((k + 1 : ℤ) - 2).toNat = k - 1 := by omega
          have hx' : (R.oars.frameFormula ⟨k - 1, by omega⟩).models x := by
            simpa [heq_idx] using hx
          have hle_k : (⟨k - 1, by omega⟩ : Fin (k + 2)) ≤ (⟨k - 1, by omega⟩ : Fin (k + 1)).succ :=
            Fin.le_def.mpr (by simp)
          rcases hxy with rfl | hstep
          · have hm_f := R.oars.frame_mono_le hle_k hx'
            rw [CoverCNFOARS.frameFormula_succ] at hm_f
            exact hm_disj_k x hm_f
          · have hy_k := R.oars.frame_consec ⟨k - 1, by omega⟩ hx' (Or.inr hstep)
            rw [CoverCNFOARS.frameFormula_succ] at hy_k
            exact hm_disj_k y hy_k
        match coverInductivelyGeneralize R0.1 m hm_U R0.2.2.2.1 ((k + 1 : ℤ) - 2) (by omega)
            hpre_m with
        | Sum.inl hcounter => exact Sum.inl hcounter
        | Sum.inr out =>
          let R₁ := out.next; let n := out.lvl
          have hpush_inv : CoverPushInv R₁ {(m, n + 1)} := by
            intro q hq; rw [Finset.mem_singleton.mp hq]
            refine ⟨by omega, by have := out.hlvl_hi; omega, hm_U,
              out.hobs_mem _ R0.2.2.2.1, ?_, fun hn1 ↦ ?_⟩
            · intro hn_top m₁ hm₁
              have hn_eq : n = k + 1 := by omega
              exact out.hblocked (Fin.last k) (by dsimp [n] at hn_eq; simp [hn_eq]) m₁ hm₁
            · have hn_lt : n < k + 1 := by omega
              have hfin : (⟨n + 1, by omega⟩ : Fin (k + 2)) =
                  (⟨n, hn_lt⟩ : Fin (k + 1)).succ := Fin.ext rfl
              have hblk : ∀ x, (R₁.oars.frameFormula ⟨n + 1, by omega⟩).models x → ¬(m ≤ x) := by
                intro x hx
                rw [hfin, CoverCNFOARS.frameFormula_succ] at hx
                exact out.hblocked ⟨n, hn_lt⟩ le_rfl x hx
              have hinit_m : ∀ m₀, initPred.models m₀ → ¬(m ≤ m₀) := fun m₀ hm₀ ↦
                hblk m₀ (R₁.oars.frame_mono_le (Fin.zero_le _)
                  (by rwa [CoverCNFOARS.frameFormula_zero]))
              exact ⟨hinit_m, hblk, out.hconsec hn_lt⟩
          match coverPushGen hmono hU_up hU_step R₁ {(m, n + 1)} hpush_inv with
          | Sum.inl hcounter => exact Sum.inl hcounter
          | Sum.inr ⟨R₂, hsub₂, hdisj₂⟩ =>
            have hsub_all : ∀ j : Fin (k + 2),
                (R₂.oars.frameFormula j).sem ⊆ (R.oars.frameFormula j).sem :=
              fun j ↦ (hsub₂ j).trans (by have h1 := out.hsub j; rwa [R0.2.1] at h1)
            have hm_not_R₂ : ¬(R₂.oars.posFormula (Fin.last k)).models m :=
              fun hm₂ ↦ hdisj₂ (m, n + 1) (Finset.mem_singleton_self _) m hm₂ (le_refl m)
            have hupper : UpperRel ((R₂.oars.posFormula (Fin.last k)).semᶜ)
                ((R.oars.posFormula (Fin.last k)).semᶜ) := by
              refine upperRel_iff.mpr ⟨?_, ?_, ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩⟩
              · rw [CoverCNFOARS.posFormula_def]
                exact isUpperSet_compl_coverFrameFormula hmono _
              · rw [CoverCNFOARS.posFormula_def]
                exact isUpperSet_compl_coverFrameFormula hmono _
              · intro x hx hmem
                apply hx
                rw [← CoverCNFOARS.frameFormula_succ] at hmem ⊢
                exact hsub_all (Fin.last k).succ hmem
              · have h1 : m ∈ (R₂.oars.posFormula (Fin.last k)).semᶜ :=
                  fun hm2 ↦ hm_not_R₂ ((BoundedLIAFormula.mem_sem_iff _ m).mp hm2)
                rw [← heq] at h1
                exact h1 ((BoundedLIAFormula.mem_sem_iff _ m).mpr hm_frame)
            have hprev₂ : ∀ hpos : 0 < k, ∀ x y,
                (R₂.oars.posFormula ⟨k - 1, by omega⟩).models x →
                (x = y ∨ N.toLTS.UnlabelledTr x y) → ¬fearedPred.models y := by
              intro hkpos x y hx hxy
              have hx' :
                  (R₂.oars.frameFormula (⟨k - 1, by omega⟩ : Fin (k + 1)).succ).models x := by
                rw [CoverCNFOARS.frameFormula_succ]
                exact hx
              have hx'' := hsub_all (⟨k - 1, by omega⟩ : Fin (k + 1)).succ
                ((BoundedLIAFormula.mem_sem_iff _ x).mpr hx')
              rw [BoundedLIAFormula.mem_sem_iff, CoverCNFOARS.frameFormula_succ] at hx''
              exact hprev hkpos x y hx'' hxy
            match recCall ⟨R₂, hprev₂⟩ hupper with
            | Sum.inl hcounter => exact Sum.inl hcounter
            | Sum.inr ⟨R₃, hsub₃, hstrong₃⟩ =>
              exact Sum.inr ⟨R₃, fun j ↦ (hsub₃ j).trans (hsub_all j), hstrong₃⟩
      else
        refine Sum.inr ⟨R, fun _ ↦ Set.Subset.rfl, fun m m' hm htr hF ↦ ?_⟩
        rcases htr with rfl | ⟨t, htr⟩
        · have hm' : (R.oars.frameFormula (Fin.last k).succ).models m := by
            rw [CoverCNFOARS.frameFormula_succ]
            exact hm
          exact R.oars.frame_safe (Fin.last k).succ hm' hF
        · exact hw ⟨m, m', t, hm, (N.toLTS_tr m t m').mp htr, hF⟩)
    ⟨R, hprev⟩

omit [Fintype P] [Fintype T] in
private def coverBackIter (N : PetriNet P T) (U : Set (Marking P)) : ℕ → Set (Marking P)
  | 0 => U
  | n + 1 => coverBackIter N U n ∪ { m | ∃ t m', N.Fires m t m' ∧ m' ∈ coverBackIter N U n }

omit [Fintype P] [Fintype T] in
private theorem coverBackIter_mono (N : PetriNet P T) (U : Set (Marking P)) {j k : ℕ}
    (hjk : j ≤ k) : coverBackIter N U j ⊆ coverBackIter N U k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  clear hjk
  induction d with
  | zero => exact Set.Subset.rfl
  | succ d ih => exact fun _ hm ↦ Or.inl (ih hm)

omit [Fintype P] [Fintype T] in
private theorem isUpperSet_coverBackIter (N : PetriNet P T) {U : Set (Marking P)}
    (hU : IsUpperSet U) (n : ℕ) : IsUpperSet (coverBackIter N U n) := by
  induction n with
  | zero => exact hU
  | succ n ih =>
    refine ih.union fun m₁ m₂ hle ⟨t, m₁', hf, hm₁'⟩ ↦ ?_
    let d : Marking P := fun p ↦ m₂ p - m₁ p
    have hm₂ : m₂ = m₁ + d := by ext p; exact (Nat.add_sub_of_le (hle p)).symm
    exact ⟨t, m₁' + d, hm₂ ▸ PetriNet.fires_add d hf,
      ih (fun p ↦ Nat.le_add_right (m₁' p) (d p)) hm₁'⟩

omit [Fintype P] [Fintype T] in
private theorem coverBackIter_stabilizes [Finite P] (N : PetriNet P T) {U : Set (Marking P)}
    (hU : IsUpperSet U) :
    ∃ K : ℕ, coverBackIter N U (K + 1) = coverBackIter N U K := by
  classical
  by_contra hno
  push Not at hno
  have hstrict : ∀ k, ∃ m, m ∈ coverBackIter N U (k + 1) ∧ m ∉ coverBackIter N U k := by
    intro k
    by_contra hsub
    push Not at hsub
    exact hno k (Set.Subset.antisymm hsub (fun _ hm ↦ Or.inl hm))
  choose f hf_in hf_out using hstrict
  obtain ⟨i, j, hij, hle⟩ := (wellQuasiOrdered_le (α := Marking P)) f
  have hfi_j : f i ∈ coverBackIter N U j :=
    coverBackIter_mono N U (Nat.succ_le_of_lt hij) (hf_in i)
  have hfj_j : f j ∈ coverBackIter N U j := isUpperSet_coverBackIter N hU j hle hfi_j
  exact hf_out j hfj_j

/-- Single outer-loop round of `prove` for coverability PDR (`main.tex:771-778`). -/
private noncomputable def coverabilityPDRStep {N : PetriNet P T}
    {initPred fearedPred : LIAFormula P} (hmono : IsMonotonic fearedPred)
    {K : ℕ} (hstab : coverBackIter N fearedPred.sem (K + 1) = coverBackIter N fearedPred.sem K)
    (k : ℕ) (hk : k ≤ K)
    (R : CoverRun N initPred fearedPred (coverBackIter N fearedPred.sem K) k)
    (hprev : ∀ hpos : 0 < k, ∀ m m',
      (R.oars.posFormula ⟨k - 1, by omega⟩).models m →
      (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬fearedPred.models m') :
    { res : CoverPDRResult P //
      (∀ cert, res = .proved cert →
        Relation.ReflTransGen (PDRStep N initPred fearedPred) .start (.proved cert)) ∧
      (res = .refuted →
        Relation.ReflTransGen (PDRStep N initPred fearedPred) .start .refuted) } ⊕
    { R' : CoverRun N initPred fearedPred (coverBackIter N fearedPred.sem K) (k + 1) //
      k < K ∧
      ∀ hpos : 0 < k + 1, ∀ m m',
        (R'.oars.posFormula ⟨(k + 1) - 1, by omega⟩).models m →
        (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬fearedPred.models m' } := by
  classical
  let Ustar := coverBackIter N fearedPred.sem K
  have hU_up : IsUpperSet Ustar :=
    isUpperSet_coverBackIter N ((isMonotonic_iff_isUpperSet fearedPred).mp hmono) K
  have hU_base : fearedPred.sem ⊆ Ustar := coverBackIter_mono N fearedPred.sem (Nat.zero_le K)
  have hU_step : ∀ m t m', N.Fires m t m' → m' ∈ Ustar → m ∈ Ustar := fun m t m' hf hm' ↦ by
    change m ∈ coverBackIter N fearedPred.sem K
    rw [← hstab]
    exact Or.inr ⟨t, m', hf, hm'⟩
  match coverStrengthen hmono hU_up hU_base hU_step R hprev with
  | Sum.inl hcounter =>
    exact Sum.inl ⟨.refuted, ⟨fun _ h ↦ False.elim (by cases h), fun _ ↦ hcounter.down⟩⟩
  | Sum.inr ⟨R₁, _, hstrong⟩ =>
    let Rext := R₁.extend hstrong
    let R₂ := Rext.1.propagateClauses
    if heq : ∃ i : Fin (k + 1), R₂.1.oars.clauses i.castSucc = R₂.1.oars.clauses i.succ then
      let cands := (Finset.univ : Finset (Fin (k + 1))).filter
        (fun i ↦ R₂.1.oars.clauses i.castSucc = R₂.1.oars.clauses i.succ)
      have hcands : cands.Nonempty := by
        obtain ⟨i, hi⟩ := heq
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let iFin : Fin (k + 1) := cands.min' hcands
      have hiFin : R₂.1.oars.clauses iFin.castSucc = R₂.1.oars.clauses iFin.succ :=
        (Finset.mem_filter.mp (Finset.min'_mem cands hcands)).2
      have hsub_sem : (R₂.1.frames iFin.succ.succ).sem ⊆
          (R₂.1.frames iFin.succ.castSucc).sem := by
        rw [R₂.1.hsem iFin.succ.succ, R₂.1.hsem iFin.succ.castSucc]
        have hcs : (iFin.succ.castSucc : Fin (k + 3)) = iFin.castSucc.succ := rfl
        rw [hcs, CoverCNFOARS.frameFormula_succ, CoverCNFOARS.frameFormula_succ,
          CoverCNFOARS.posFormula_def, CoverCNFOARS.posFormula_def, hiFin]
      have htrace : Relation.ReflTransGen (PDRStep N initPred fearedPred) .start
          (.proved (R₂.1.frames iFin.succ.castSucc)) :=
        R₂.1.hrun.tail (PDRStep.concludeProved iFin.succ hsub_sem)
      exact Sum.inl ⟨.proved (R₂.1.frames iFin.succ.castSucc),
        ⟨fun cert hcert ↦ by cases hcert; exact htrace, fun h ↦ False.elim (by cases h)⟩⟩
    else
      have hk_lt : k < K := by
        by_contra hge
        have hk_eq : k = K := by omega
        have hback : ∀ d : ℕ, ∀ hd : d ≤ k + 1,
            coverBackIter N fearedPred.sem d ⊆
              (R₂.1.oars.posFormula ⟨k + 1 - d, by omega⟩).semᶜ := by
          intro d
          induction d with
          | zero =>
            intro hd m hm hmod
            have hfin0 : (⟨k + 1 - 0, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) :=
              Fin.ext (by simp)
            have hmod' : (R₂.1.oars.frameFormula (Fin.last (k + 1)).succ).models m := by
              rw [CoverCNFOARS.frameFormula_succ, ← hfin0]
              exact (BoundedLIAFormula.mem_sem_iff _ m).mp hmod
            exact R₂.1.oars.frame_safe (Fin.last (k + 1)).succ hmod'
              ((BoundedLIAFormula.mem_sem_iff _ m).mp hm)
          | succ d ih =>
            intro hd m hm hmod
            rw [BoundedLIAFormula.mem_sem_iff, CoverCNFOARS.posFormula_def,
              models_coverFrameFormula] at hmod
            have hcs : (⟨k - d, by omega⟩ : Fin (k + 1)).castSucc =
                ⟨k + 1 - (d + 1), by omega⟩ := Fin.ext (by simp)
            have hsc : (⟨k - d, by omega⟩ : Fin (k + 1)).succ =
                ⟨k + 1 - d, by omega⟩ := Fin.ext (by simp; omega)
            rcases hm with hm_prev | ⟨t, m', hfires, hm'_prev⟩
            · have hm_next : (R₂.1.oars.posFormula ⟨k + 1 - d, by omega⟩).models m := by
                rw [CoverCNFOARS.posFormula_def, models_coverFrameFormula]
                have hc : ∀ b ∈ R₂.1.oars.clauses ⟨k + 1 - d, by omega⟩, ¬(b ≤ m) :=
                  fun b hb ↦ hmod.2 b (by
                    rw [← hcs]
                    exact R₂.1.oars.clauses_anti ⟨k - d, by omega⟩ (by rw [hsc]; exact hb))
                exact ⟨hmod.1, hc⟩
              exact ih (Nat.le_of_succ_le hd) hm_prev
                ((BoundedLIAFormula.mem_sem_iff _ m).mpr hm_next)
            · have hm'_mod : (R₂.1.oars.posFormula ⟨k + 1 - d, by omega⟩).models m' := by
                rw [← hcs] at hmod
                have hcon := R₂.1.oars.consec ⟨k - d, by omega⟩ m m' hmod
                  (Or.inr ⟨t, (N.toLTS_tr m t m').mpr hfires⟩)
                rw [CoverCNFOARS.posFormula_def, models_coverFrameFormula]
                rwa [hsc] at hcon
              exact ih (Nat.le_of_succ_le hd) hm'_prev
                ((BoundedLIAFormula.mem_sem_iff _ m').mpr hm'_mod)
        have hcompl_sub : ∀ i : Fin (k + 2),
            (R₂.1.oars.posFormula i).semᶜ ⊆ Ustar := by
          intro i m hm
          by_contra hm_not
          apply hm
          rw [BoundedLIAFormula.mem_sem_iff, CoverCNFOARS.posFormula_def, models_coverFrameFormula]
          refine ⟨fun hF ↦ hm_not (hU_base ((BoundedLIAFormula.mem_sem_iff _ m).mpr hF)),
            fun b hb hbm ↦ ?_⟩
          exact hm_not (hU_up hbm (R₂.1.hUstar i b hb))
        have hU_eq_k : coverBackIter N fearedPred.sem k = Ustar := by
          dsimp only [Ustar]; rw [hk_eq]
        have hU_stab_k : coverBackIter N fearedPred.sem (k + 1) = Ustar := by
          dsimp only [Ustar]; rw [hk_eq, hstab]
        have hidx0 : (0 : Fin (k + 1)).castSucc = ⟨k + 1 - (k + 1), by omega⟩ :=
          Fin.ext (by simp)
        have hidx1 : (0 : Fin (k + 1)).succ = ⟨k + 1 - k, by omega⟩ :=
          Fin.ext (by simp)
        have hsem0 : (R₂.1.oars.posFormula (0 : Fin (k + 1)).castSucc).sem = Ustarᶜ := by
          apply Set.Subset.antisymm
          · intro m hm hmU
            rw [← hU_stab_k] at hmU
            rw [hidx0] at hm
            exact hback (k + 1) le_rfl hmU hm
          · intro m hm
            by_contra hnot
            exact hm (hcompl_sub (0 : Fin (k + 1)).castSucc hnot)
        have hsem1 : (R₂.1.oars.posFormula (0 : Fin (k + 1)).succ).sem = Ustarᶜ := by
          apply Set.Subset.antisymm
          · intro m hm hmU
            rw [← hU_eq_k] at hmU
            rw [hidx1] at hm
            exact hback k (Nat.le_succ k) hmU hm
          · intro m hm
            by_contra hnot
            exact hm (hcompl_sub (0 : Fin (k + 1)).succ hnot)
        have hsem_eq : (R₂.1.oars.posFormula (0 : Fin (k + 1)).castSucc).sem =
            (R₂.1.oars.posFormula (0 : Fin (k + 1)).succ).sem := hsem0.trans hsem1.symm
        rw [R₂.2.1] at hsem_eq
        have hcl_eq := Rext.1.oars.propagateClauses_clauses_eq_of_sem_eq 0 hsem_eq
        rw [← R₂.2.1] at hcl_eq
        exact heq ⟨0, hcl_eq⟩
      have hprev₂ : ∀ hpos : 0 < k + 1, ∀ m m',
          (R₂.1.oars.posFormula ⟨(k + 1) - 1, by omega⟩).models m →
          (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬fearedPred.models m' := by
        intro _ m m' hm htr
        rw [CoverCNFOARS.posFormula_def, models_coverFrameFormula] at hm
        have hcon := R₂.1.oars.consec (Fin.last k) m m' hm htr
        exact hcon.1
      exact Sum.inr ⟨R₂.1, hk_lt, hprev₂⟩

private noncomputable def coverabilityPDRLoop {N : PetriNet P T}
    {initPred fearedPred : LIAFormula P} (hmono : IsMonotonic fearedPred)
    {K : ℕ} (hstab : coverBackIter N fearedPred.sem (K + 1) = coverBackIter N fearedPred.sem K) :
    (k : ℕ) → k ≤ K →
    (R : CoverRun N initPred fearedPred (coverBackIter N fearedPred.sem K) k) →
    (∀ hpos : 0 < k, ∀ m m',
      (R.oars.posFormula ⟨k - 1, by omega⟩).models m →
      (m = m' ∨ N.toLTS.UnlabelledTr m m') → ¬fearedPred.models m') →
    { res : CoverPDRResult P //
      (∀ cert, res = .proved cert →
        Relation.ReflTransGen (PDRStep N initPred fearedPred) .start (.proved cert)) ∧
      (res = .refuted →
        Relation.ReflTransGen (PDRStep N initPred fearedPred) .start .refuted) }
  | k, hk, R, hprev =>
    match coverabilityPDRStep hmono hstab k hk R hprev with
    | Sum.inl done => done
    | Sum.inr ⟨R₂, hk_lt, hprev₂⟩ => coverabilityPDRLoop hmono hstab (k + 1) hk_lt R₂ hprev₂
termination_by k _ _ _ => K - k

/-- **Concrete Deterministic PDR Algorithm for Monotonic Feared Predicates** (`fun:prove`,
`main.tex:757-920`, `956-960`): using generalization `(G1)` (`GEQ_m`) and backward coverability
stabilization via Dickson's lemma, always terminates with `.proved R` or `.refuted` realized by a
concrete `PDRStep` trace from `.start`. -/
noncomputable def coverabilityPDRProve (N : PetriNet P T)
    (initPred fearedPred : LIAFormula P) (hmono : IsMonotonic fearedPred) :
    CoverPDRResult P := by
  classical
  if h0 : ((initPred.onLeft.and (transFormula N).toLIA).and fearedPred.onRight).Unsat then
    let hU₀ : IsUpperSet fearedPred.sem := (isMonotonic_iff_isUpperSet fearedPred).mp hmono
    let K := (coverBackIter_stabilizes N hU₀).choose
    let hstab : coverBackIter N fearedPred.sem (K + 1) = coverBackIter N fearedPred.sem K :=
      (coverBackIter_stabilizes N hU₀).choose_spec
    let R₀ := (CoverRun.init (N := N) (initPred := initPred) (fearedPred := fearedPred)
      (Ustar := coverBackIter N fearedPred.sem K) h0).some
    exact (coverabilityPDRLoop hmono hstab 0 (Nat.zero_le K) R₀ (fun h ↦ by omega)).1
  else
    exact .refuted

/-- Realization and soundness of `coverabilityPDRProve` (invariant case): returning `.proved R`
witnesses a concrete `PDRStep` run `.start →* .proved R`, a Certificate of Invariance `R`
(conjoining `¬𝔽` with QF-LIA clauses `¬GEQ_b`), and `IsInvariant ⟨N, m₀⟩ (¬𝔽)` for every
`m₀ ⊨ 𝕀`. -/
theorem coverabilityPDRProve_sound_proved (N : PetriNet P T)
    (initPred fearedPred : LIAFormula P) (hmono : IsMonotonic fearedPred)
    {R : LIAFormula P} (hproved : coverabilityPDRProve N initPred fearedPred hmono = .proved R) :
    Relation.ReflTransGen (PDRStep N initPred fearedPred) .start (.proved R) ∧
    ∀ m₀ : Marking P, initPred.models m₀ →
      IsCertificateOfInvariance ⟨N, m₀⟩ fearedPred.not R ∧ IsInvariant ⟨N, m₀⟩ fearedPred.not := by
  classical
  have htrace : Relation.ReflTransGen (PDRStep N initPred fearedPred) .start (.proved R) := by
    unfold coverabilityPDRProve at hproved
    split_ifs at hproved with h0
    · let hU₀ : IsUpperSet fearedPred.sem := (isMonotonic_iff_isUpperSet fearedPred).mp hmono
      let K := (coverBackIter_stabilizes N hU₀).choose
      let hstab : coverBackIter N fearedPred.sem (K + 1) = coverBackIter N fearedPred.sem K :=
        (coverBackIter_stabilizes N hU₀).choose_spec
      let R₀ := (CoverRun.init (N := N) (initPred := initPred) (fearedPred := fearedPred)
        (Ustar := coverBackIter N fearedPred.sem K) h0).some
      exact (coverabilityPDRLoop hmono hstab 0 (Nat.zero_le K) R₀ (fun h ↦ by omega)).2.1 R hproved
  exact ⟨htrace, fun m₀ hm₀ ↦ pdr_sound_proved htrace hm₀⟩

/-- Realization and soundness of `coverabilityPDRProve` (counterexample case): returning `.refuted`
witnesses a concrete `PDRStep` run `.start →* .refuted` and a reachable feared marking from `𝕀`. -/
theorem coverabilityPDRProve_sound_refuted (N : PetriNet P T)
    (initPred fearedPred : LIAFormula P) (hmono : IsMonotonic fearedPred)
    (hrefuted : coverabilityPDRProve N initPred fearedPred hmono = .refuted) :
    Relation.ReflTransGen (PDRStep N initPred fearedPred) .start .refuted ∧
    ∃ m₀ m' : Marking P, initPred.models m₀ ∧ N.Reachable m₀ m' ∧ fearedPred.models m' := by
  classical
  have htrace : Relation.ReflTransGen (PDRStep N initPred fearedPred) .start .refuted := by
    unfold coverabilityPDRProve at hrefuted
    split_ifs at hrefuted with h0
    · let hU₀ : IsUpperSet fearedPred.sem := (isMonotonic_iff_isUpperSet fearedPred).mp hmono
      let K := (coverBackIter_stabilizes N hU₀).choose
      let hstab : coverBackIter N fearedPred.sem (K + 1) = coverBackIter N fearedPred.sem K :=
        (coverBackIter_stabilizes N hU₀).choose_spec
      let R₀ := (CoverRun.init (N := N) (initPred := initPred) (fearedPred := fearedPred)
        (Ustar := coverBackIter N fearedPred.sem K) h0).some
      exact (coverabilityPDRLoop hmono hstab 0 (Nat.zero_le K) R₀ (fun h ↦ by omega)).2.2 hrefuted
    · have hsat : ((initPred.onLeft.and (transFormula N).toLIA).and fearedPred.onRight).Sat := by
        rwa [BoundedLIAFormula.unsat_iff_not_sat, not_not] at h0
      exact Relation.ReflTransGen.single (PDRStep.initRefute hsat)
  exact ⟨htrace, pdr_sound_refuted htrace⟩

/-- **Completeness and Termination of Concrete Deterministic PDR for Monotonic Feared Predicates**
(`main.tex:956-960`): on every generalized Petri net `N` and monotonic feared predicate `𝔽`,
`coverabilityPDRProve` always terminates and decides safety (`∀ m₀ ⊨ 𝕀, IsInvariant ⟨N, m₀⟩ (¬𝔽)`
iff `.proved R`, and reachability of `𝔽` from `𝕀` iff `.refuted`). -/
theorem coverabilityPDRProve_complete_iff (N : PetriNet P T)
    (initPred fearedPred : LIAFormula P) (hmono : IsMonotonic fearedPred) :
    ((∃ R : LIAFormula P, coverabilityPDRProve N initPred fearedPred hmono = .proved R) ↔
      ∀ m₀ : Marking P, initPred.models m₀ → IsInvariant ⟨N, m₀⟩ fearedPred.not) ∧
    (coverabilityPDRProve N initPred fearedPred hmono = .refuted ↔
      ∃ m₀ m' : Marking P, initPred.models m₀ ∧ N.Reachable m₀ m' ∧ fearedPred.models m') := by
  have hdisj_iff :
      (∃ R : LIAFormula P, coverabilityPDRProve N initPred fearedPred hmono = .proved R) ↔
        coverabilityPDRProve N initPred fearedPred hmono ≠ .refuted := by
    cases h : coverabilityPDRProve N initPred fearedPred hmono with
    | proved R => simp
    | refuted => simp
  have hnot_inv :
      ¬(∀ m₀ : Marking P, initPred.models m₀ → IsInvariant ⟨N, m₀⟩ fearedPred.not) ↔
      ∃ m₀ m' : Marking P, initPred.models m₀ ∧ N.Reachable m₀ m' ∧ fearedPred.models m' := by
    simp only [isInvariant_iff, MarkedPetriNet.mem_reachableSet_iff, BoundedLIAFormula.models_not]
    push Not
    constructor
    · rintro ⟨m₀, hm₀, m', hreach, hF⟩; exact ⟨m₀, m', hm₀, hreach, hF⟩
    · rintro ⟨m₀, m', hm₀, hreach, hF⟩; exact ⟨m₀, hm₀, m', hreach, hF⟩
  have href : coverabilityPDRProve N initPred fearedPred hmono = .refuted ↔
      ∃ m₀ m' : Marking P, initPred.models m₀ ∧ N.Reachable m₀ m' ∧ fearedPred.models m' := by
    constructor
    · intro h
      exact (coverabilityPDRProve_sound_refuted N initPred fearedPred hmono h).2
    · intro hreach
      by_contra hne
      obtain ⟨R, hR⟩ := hdisj_iff.mpr hne
      have hinv := fun m₀ hm₀ ↦
        (coverabilityPDRProve_sound_proved N initPred fearedPred hmono hR).2 m₀ hm₀ |>.2
      exact hnot_inv.mpr hreach hinv
  refine ⟨?_, href⟩
  rw [hdisj_iff, ← not_not (a := ∀ m₀, _), hnot_inv]
  exact not_congr href

end CoverabilityPDR

/-! ### Unbounded Multi-Place Non-Vacuity Witness (`main.tex:956-960`) -/

/-- Non-degenerate witness on an unbounded 2-place, 2-transition generalized Petri net:
place `0` grows unboundedly via transition `0` (`¬M.IsBounded`) while transition `1` stays
disabled and place `1` never reaches `1`, and `coverabilityPDRProve` terminates with `.proved R`,
a `PDRStep` run, and a Certificate of Invariance. -/
theorem coverabilityPDR_unbounded_nonvacuity :
    ∃ (M : MarkedPetriNet (Fin 2) (Fin 2)) (initPred fearedPred R : LIAFormula (Fin 2))
      (hmono : IsMonotonic fearedPred),
      ¬M.IsBounded ∧
      coverabilityPDRProve M.net initPred fearedPred hmono = .proved R ∧
      Relation.ReflTransGen (PDRStep M.net initPred fearedPred) .start (.proved R) ∧
      IsCertificateOfInvariance M fearedPred.not R ∧
      IsInvariant M fearedPred.not := by
  let N : PetriNet (Fin 2) (Fin 2) :=
    { pre := fun t p ↦ if t = 1 ∧ p = 1 then 2 else 0
      post := fun t p ↦ if t = 0 ∧ p = 0 then 1 else 0 }
  let M : MarkedPetriNet (Fin 2) (Fin 2) := { net := N, init := fun _ ↦ 0 }
  let initPred : LIAFormula (Fin 2) := (eqMarkingFormula M.init).toLIA
  let fearedPred : LIAFormula (Fin 2) := (geqFormula (fun p ↦ if p = 0 then 0 else 1)).toLIA
  have hmono : IsMonotonic fearedPred := isMonotonic_geqFormula _
  have hunbdd : ¬M.IsBounded := by
    rw [MarkedPetriNet.isBounded_iff]
    rintro ⟨K, hK⟩
    have hreach : ∀ n : ℕ, M.net.Reachable M.init (fun p ↦ if p = 0 then n else 0) := by
      intro n
      induction n with
      | zero =>
        have hz : (fun p : Fin 2 ↦ if p = 0 then (0 : ℕ) else 0) = M.init := by
          ext p; simp [M]
        rw [hz]
        exact Cslib.LTS.CanReach.refl _ _
      | succ n ih =>
        have hstep : M.net.Fires (fun p ↦ if p = 0 then n else 0) 0
            (fun p ↦ if p = 0 then n + 1 else 0) := by
          rw [M.net.fires_iff, M.net.isEnabled_iff]
          refine ⟨fun p ↦ by simp [M, N], fun p ↦ ?_⟩
          fin_cases p <;> simp [M, N]
        exact M.net.reachable_trans ih (M.net.reachable_of_fires hstep)
    have hle := hK _ ((M.mem_reachableSet_iff _).mpr (hreach (K + 1))) 0
    simp at hle
  have hinv : ∀ m₀ : Marking (Fin 2), initPred.models m₀ → IsInvariant ⟨N, m₀⟩ fearedPred.not := by
    intro m₀ hm₀
    have hm₀_eq : m₀ = M.init :=
      (models_eqMarkingFormula M.init m₀).mp (by simpa [initPred] using hm₀)
    subst hm₀_eq
    rw [isInvariant_iff]
    intro m hm
    rw [MarkedPetriNet.mem_reachableSet_iff] at hm
    rcases hm with ⟨σ, hσ⟩
    have hzero : ∀ (σ : List (Fin 2)) {m₁ m₂ : Marking (Fin 2)},
        m₁ 1 = 0 → N.FiresSeq m₁ σ m₂ → m₂ 1 = 0 := by
      intro σ m₁ m₂ hm₁ hseq
      induction hseq with
      | refl => exact hm₁
      | @stepL a t b τ c htr _ ih =>
        apply ih
        have hfires : N.Fires a t b := (N.toLTS_tr a t b).mp htr
        have hstep1 := ((N.fires_iff a t b).mp hfires).2 1
        fin_cases t
        · simpa [N, hm₁] using hstep1
        · have hen1 := (N.isEnabled_iff 1 a).mp ((N.fires_iff a 1 b).mp hfires).1 1
          simp [N, hm₁] at hen1
    have hm1 : m 1 = 0 := hzero σ rfl hσ
    rw [BoundedLIAFormula.models_not]
    intro hle
    have hle0 : (geqFormula fun p : Fin 2 ↦ if p = 0 then 0 else 1).models m :=
      (BoundedLIAFormula.models_toLIA _ m).mp hle
    have hle' := (models_geqFormula (fun p : Fin 2 ↦ if p = 0 then 0 else 1) m).mp hle0 1
    simp [hm1] at hle'
  obtain ⟨R, hR⟩ := (coverabilityPDRProve_complete_iff N initPred fearedPred hmono).1.mpr hinv
  have hsound := coverabilityPDRProve_sound_proved N initPred fearedPred hmono hR
  have hminit : initPred.models M.init := by simp [initPred, models_eqMarkingFormula]
  have hcert := hsound.2 M.init hminit
  exact ⟨M, initPred, fearedPred, R, hmono, hunbdd, hR, hsound.1, hcert.1, hcert.2⟩

end Papers.arxiv_2208_03043
