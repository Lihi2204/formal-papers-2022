module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agata Ciabattoni, Timo Lang, Revantha
   Ramanayake, "A theory of cut-restriction: first steps", arXiv:2203.01600,
   https://arxiv.org/abs/2203.01600. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01600.BiIntSubst

import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Replicate
import Mathlib.Tactic.Ring

/-!
# Cut-Restriction and the Analytic Cut Property for `BiInt`

This module formalizes the main theorems of Section 3.1 (`Sec:main`) and the cut-preserving
invertibility properties of Section 4 of Ciabattoni, Lang, and Ramanayake (`arXiv:2203.01600`):

* **Theorem `thm:main`** (`BiInt.cut_restriction` and `BiInt.single_nonanalytic_cut_elim`):
  every `BiInt`-proof that is locally analytic aside from a single non-analytic `cut` as its
  lowest inference can be transformed into a locally analytic proof of the same endsequent.
* **Theorem (Section 3.1, lines 1079–1081)** (`BiInt.analytic_cut_property` and
  `BiInt.hasAnalyticCutProperty`): `BiInt` has the analytic cut property.
* **Corollary (Section 3, lines 635–639)** (`BiInt.subformula_property`): every provable sequent
  in `BiInt` has a proof enjoying the subformula property.
* **Section 4 Invertibility** (`BiInt.elim_topL`, `BiInt.elim_botR`, `BiInt.invert_andL`,
  `BiInt.invert_andR_left`, `BiInt.invert_andR_right`, `BiInt.invert_orR`,
  `BiInt.invert_orL_left`, `BiInt.invert_orL_right`).
-/

public section

namespace Papers.arxiv_2203_01600

universe u

namespace BiInt

variable {α : Type u}

section Step3AndCases

/-- Step 3 inner loop: eliminate a multiset `M` of tame formulas from `Γ + M ⇒ Ψ' + Δ`
using locally analytic proofs of `Γ ⇒ D, Ψ' + Δ` for each `D ∈ M`. -/
private theorem cutMultiset {n : ℕ}
    (ih_cut : ∀ {Γ Δ : Multiset (Formula α)} {C : Formula α}
      (d₁ : Proof Γ (C ::ₘ Δ)) (d₂ : Proof (C ::ₘ Γ) Δ),
      C.size < n → d₁.IsLocallyAnalytic → d₂.IsLocallyAnalytic →
      ∃ d' : Proof Γ Δ, d'.IsLocallyAnalytic)
    {Γ Δ Ψ' : Multiset (Formula α)} (M : Multiset (Formula α))
    (hTame : ∀ D ∈ M, (Sequent.mk Γ Δ).HasSubformula D ∨ D.size < n)
    (hRight : ∃ p : Proof (Γ + M) (Ψ' + Δ), p.IsLocallyAnalytic)
    (hLeft : ∀ D ∈ M, ∃ p : Proof Γ (D ::ₘ (Ψ' + Δ)), p.IsLocallyAnalytic) :
    ∃ p : Proof Γ (Ψ' + Δ), p.IsLocallyAnalytic := by
  induction M using Multiset.induction_on with
  | empty =>
    obtain ⟨p, hp⟩ := hRight
    exact ⟨p.cast (Multiset.add_zero Γ) rfl, (Proof.isLocallyAnalytic_cast _ _ p).mpr hp⟩
  | cons D M' ih =>
    apply ih (fun E hE ↦ hTame E (Multiset.mem_cons_of_mem hE))
    · obtain ⟨pR, hpR⟩ := hRight
      obtain ⟨pL, hpL⟩ := hLeft D (Multiset.mem_cons_self D M')
      let pR' : Proof (D ::ₘ (Γ + M')) (Ψ' + Δ) :=
        pR.cast (Multiset.add_cons D Γ M') rfl
      have hpR' : pR'.IsLocallyAnalytic := (Proof.isLocallyAnalytic_cast _ _ pR).mpr hpR
      let pL' : Proof (Γ + M') (D ::ₘ (Ψ' + Δ)) :=
        (Proof.w M' 0 pL).cast rfl (Multiset.add_zero _)
      have hpL' : pL'.IsLocallyAnalytic := by
        dsimp only [pL']
        rw [Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_w]; exact hpL
      rcases hTame D (Multiset.mem_cons_self D M') with hsub | hlt
      · refine ⟨Proof.cut D pL' pR',
          (Proof.isLocallyAnalytic_cut_iff D pL' pR').mpr ⟨?_, hpL', hpR'⟩⟩
        rw [isAnalyticCut_iff]
        exact hsub.mono (Multiset.le_add_right Γ M') (Multiset.le_add_left Δ Ψ')
      · exact ih_cut pL' pR' hlt hpL' hpR'
    · exact fun E hE ↦ hLeft E (Multiset.mem_cons_of_mem hE)

/-- Step 3 outer loop (Section 3.1): combine Step 1 (`Γ + Φ ⇒ Δ` for all `Φ ∈ L`) and Step 2
(`Γ ⇒ Ψ + Δ` for all hitting multisets `Ψ`) to obtain a locally analytic proof of `Γ ⇒ Δ`. -/
private theorem combineCritical {n : ℕ}
    (ih_cut : ∀ {Γ Δ : Multiset (Formula α)} {C : Formula α}
      (d₁ : Proof Γ (C ::ₘ Δ)) (d₂ : Proof (C ::ₘ Γ) Δ),
      C.size < n → d₁.IsLocallyAnalytic → d₂.IsLocallyAnalytic →
      ∃ d' : Proof Γ Δ, d'.IsLocallyAnalytic)
    {Γ Δ : Multiset (Formula α)} (L : List (Multiset (Formula α)))
    (hTame : ∀ Φ ∈ L, ∀ D ∈ Φ, (Sequent.mk Γ Δ).HasSubformula D ∨ D.size < n)
    (hStep1 : ∀ Φ ∈ L, ∃ p : Proof (Γ + Φ) Δ, p.IsLocallyAnalytic)
    (hStep2 : ∀ Ψ : Multiset (Formula α), (∀ Φ ∈ L, ∃ D ∈ Φ, D ∈ Ψ) →
      ∃ p : Proof Γ (Ψ + Δ), p.IsLocallyAnalytic) :
    ∃ p : Proof Γ Δ, p.IsLocallyAnalytic := by
  induction L with
  | nil =>
    obtain ⟨p, hp⟩ := hStep2 0 (fun _ h ↦ (List.not_mem_nil h).elim)
    exact ⟨p.cast rfl (Multiset.zero_add Δ), (Proof.isLocallyAnalytic_cast _ _ p).mpr hp⟩
  | cons Φ L' ih =>
    apply ih
      (fun Φ' hΦ' ↦ hTame Φ' (List.mem_cons_of_mem Φ hΦ'))
      (fun Φ' hΦ' ↦ hStep1 Φ' (List.mem_cons_of_mem Φ hΦ'))
    intro Ψ' hΨ'
    obtain ⟨pΦ, hpΦ⟩ := hStep1 Φ (List.mem_cons_self ..)
    have hRight : ∃ p : Proof (Γ + Φ) (Ψ' + Δ), p.IsLocallyAnalytic :=
      ⟨pΦ.wRight Ψ', Proof.isLocallyAnalytic_wRight Ψ' hpΦ⟩
    have hLeft : ∀ D ∈ Φ, ∃ p : Proof Γ (D ::ₘ (Ψ' + Δ)), p.IsLocallyAnalytic := by
      intro D hD
      have hhit : ∀ Φ' ∈ Φ :: L', ∃ E ∈ Φ', E ∈ D ::ₘ Ψ' := by
        intro Φ' hΦ'
        rcases List.mem_cons.mp hΦ' with rfl | hΦ''
        · exact ⟨D, hD, Multiset.mem_cons_self D Ψ'⟩
        · obtain ⟨E, hEΦ', hEΨ'⟩ := hΨ' Φ' hΦ''
          exact ⟨E, hEΦ', Multiset.mem_cons_of_mem hEΨ'⟩
      obtain ⟨p, hp⟩ := hStep2 (D ::ₘ Ψ') hhit
      exact ⟨p.cast rfl (Multiset.cons_add D Ψ' Δ),
        (Proof.isLocallyAnalytic_cast _ _ p).mpr hp⟩
    exact cutMultiset ih_cut Φ (hTame Φ (List.mem_cons_self ..)) hRight hLeft

/-- Implication cut-restriction step (`C = A ⊃ B`) given the strong induction hypothesis
for formulas of size `< (A ⊃ B).size`. -/
private theorem cut_elim_imp {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (ih_cut : ∀ {Γ' Δ' : Multiset (Formula α)} {C' : Formula α}
      (d₁ : Proof Γ' (C' ::ₘ Δ')) (d₂ : Proof (C' ::ₘ Γ') Δ'),
      C'.size < (Formula.imp A B).size → d₁.IsLocallyAnalytic → d₂.IsLocallyAnalytic →
      ∃ d' : Proof Γ' Δ', d'.IsLocallyAnalytic)
    (hnonanal : ¬ IsAnalyticCut (.imp A B) Γ Δ)
    (d₁ : Proof Γ (.imp A B ::ₘ Δ)) (d₂ : Proof (.imp A B ::ₘ Γ) Δ)
    (hla₁ : d₁.IsLocallyAnalytic) (hla₂ : d₂.IsLocallyAnalytic) :
    ∃ d' : Proof Γ Δ, d'.IsLocallyAnalytic := by
  let C : Formula α := .imp A B
  have hNoSub : 0 < 1 →
      (∀ F ∈ Γ, ¬ C.IsSubformula F) ∧ (∀ F ∈ Δ, ¬ C.IsSubformula F) := by
    intro _
    exact ⟨fun F hF hCF ↦ hnonanal (isAnalyticCut_iff.mpr
        (Sequent.hasSubformula_iff.mpr (Or.inl ⟨F, hF, hCF⟩))),
      fun F hF hCF ↦ hnonanal (isAnalyticCut_iff.mpr
        (Sequent.hasSubformula_iff.mpr (Or.inr ⟨F, hF, hCF⟩)))⟩
  have hSub : (∀ F ∈ Γ, (Sequent.mk Γ Δ).HasSubformula F ∨ F.IsSubformula C) ∧
      (∀ F ∈ Δ, (Sequent.mk Γ Δ).HasSubformula F ∨ F.IsSubformula C) :=
    ⟨fun F hF ↦ Or.inl (Sequent.hasSubformula_of_mem_lhs hF),
      fun F hF ↦ Or.inl (Sequent.hasSubformula_of_mem_rhs hF)⟩
  have hΩ : C ::ₘ Δ = Δ + Multiset.replicate 1 C := by
    rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
  have hs : ¬ (Sequent.mk Γ Δ).HasSubformula C := fun h ↦ hnonanal (isAnalyticCut_iff.mpr h)
  obtain ⟨L, hL_tame, hL_crit, hL_step2⟩ := analyzeImpLeft hs d₁ hla₁ hΩ hNoSub hSub
  -- Step 1: for each critical antecedent `Φ ∈ L`, construct locally analytic `Γ + Φ ⇒ Δ`
  have hStep1 : ∀ Φ ∈ L, ∃ p : Proof (Γ + Φ) Δ, p.IsLocallyAnalytic := by
    intro Φ hΦ
    obtain ⟨p_r, hp_r⟩ := hL_crit Φ hΦ
    have hΛ : C ::ₘ Γ = Γ + Multiset.replicate 1 C := by
      rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
    obtain ⟨q, hq_lt, _⟩ := substAnt (C := C) (Ψ := Φ) (extraCut := fun _ ↦ True)
      (fun _ h ↦ nomatch h) (fun h ↦ nomatch h) (fun _ _ h ↦ nomatch h) (fun _ _ h ↦ nomatch h)
      (fun _ h _ ↦ nomatch h)
      (fun {A' B' U Δ' k} p₁ p₂ hEq hp₁ hp₂ ↦ by
        have ⟨hAeq, hBeq⟩ : A = A' ∧ B = B' := Formula.imp.inj hEq
        subst hAeq; subst hBeq
        let Γ0 := U + repeatMultiset k Φ
        have hA_lt : A.size < C.size := by simp only [C, Formula.size_imp]; omega
        have hB_lt : B.size < C.size := by simp only [C, Formula.size_imp]; omega
        let p₁w : Proof (Γ0 + Φ) (A ::ₘ B ::ₘ Δ') :=
          (Proof.w Φ {B} p₁).cast rfl (by
            rw [Multiset.cons_add, Multiset.add_comm Δ' {B}, Multiset.singleton_add])
        let p_rw : Proof (A ::ₘ (Γ0 + Φ)) (B ::ₘ Δ') :=
          (Proof.w Γ0 Δ' p_r).cast
            (by rw [Multiset.cons_add, Multiset.add_comm Φ Γ0])
            (Multiset.singleton_add B Δ')
        let p_mid : Proof (Γ0 + Φ) (B ::ₘ Δ') := Proof.cut A p₁w p_rw
        let p₂w : Proof (B ::ₘ (Γ0 + Φ)) Δ' :=
          (Proof.w Φ 0 p₂).cast
            (by
              dsimp only [Γ0]
              rw [Multiset.cons_add, Multiset.cons_add, Multiset.add_assoc,
                Multiset.add_comm (repeatMultiset k Φ) Φ, ← Multiset.add_assoc])
            (Multiset.add_zero _)
        have hcast : Γ0 + Φ = U + repeatMultiset (k + 1) Φ := by
          dsimp only [Γ0]
          rw [repeatMultiset_succ, Multiset.add_assoc, Multiset.add_comm (repeatMultiset k Φ) Φ]
        refine ⟨(Proof.cut B p_mid p₂w).cast hcast rfl, ?_, fun _ _ ↦ Or.inr (Or.inr trivial)⟩
        rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_cut_iff]
        refine ⟨Or.inr hB_lt, ?_, ?_⟩
        · dsimp only [p_mid, p₁w, p_rw]
          rw [Proof.allNonAnalyticLt_cut_iff]
          refine ⟨Or.inr hA_lt, ?_, ?_⟩
          · rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_w]; exact hp₁
          · rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_w]
            exact hp_r.allNonAnalyticLt
        · dsimp only [p₂w]
          rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_w]; exact hp₂)
      d₂ hla₂ hΛ
    let q' : Proof (Γ + Φ) Δ := q.cast (by rw [repeatMultiset_one]) rfl
    have hq'_lt : q'.AllNonAnalyticLt C.size := (Proof.allNonAnalyticLt_cast _ _ q).mpr hq_lt
    exact elim_nonanalytic_lt ih_cut q' hq'_lt
  -- Step 2: for each hitting multiset `Ψ`, construct locally analytic `Γ ⇒ Ψ + Δ`
  have hStep2 : ∀ Ψ : Multiset (Formula α), (∀ Φ ∈ L, ∃ D ∈ Φ, D ∈ Ψ) →
      ∃ p : Proof Γ (Ψ + Δ), p.IsLocallyAnalytic := by
    intro Ψ hΨ
    obtain ⟨q, hq_lt⟩ := hL_step2 Ψ hΨ
    let q' : Proof Γ (Ψ + Δ) :=
      q.cast rfl (by rw [repeatMultiset_one, Multiset.add_comm])
    have hq'_lt : q'.AllNonAnalyticLt C.size := (Proof.allNonAnalyticLt_cast _ _ q).mpr hq_lt
    exact elim_nonanalytic_lt ih_cut q' hq'_lt
  -- Step 3: combine Steps 1 and 2 via tameness
  exact combineCritical ih_cut L
    (fun Φ hΦ D hD ↦ (hL_tame Φ hΦ D hD).imp id Formula.IsProperSubformula.size_lt)
    hStep1 hStep2

/-- Helper equality for conjunction antecedent substitution. -/
private theorem and_subst_cast {A B : Formula α} {U : Multiset (Formula α)} {k : ℕ} :
    A ::ₘ B ::ₘ U + repeatMultiset k {A, B} = U + repeatMultiset (k + 1) {A, B} := by
  classical
  ext F
  have hpair : ({A, B} : Multiset (Formula α)) = A ::ₘ B ::ₘ 0 := rfl
  rw [hpair]
  simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_zero, count_repeatMultiset]
  ring

/-- Conjunction cut-restriction step (`C = A ∧ B`) given the strong induction hypothesis
for formulas of size `< (A ∧ B).size`. -/
private theorem cut_elim_and {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (ih_cut : ∀ {Γ' Δ' : Multiset (Formula α)} {C' : Formula α}
      (d₁ : Proof Γ' (C' ::ₘ Δ')) (d₂ : Proof (C' ::ₘ Γ') Δ'),
      C'.size < (Formula.and A B).size → d₁.IsLocallyAnalytic → d₂.IsLocallyAnalytic →
      ∃ d' : Proof Γ' Δ', d'.IsLocallyAnalytic)
    (d₁ : Proof Γ (.and A B ::ₘ Δ)) (d₂ : Proof (.and A B ::ₘ Γ) Δ)
    (hla₁ : d₁.IsLocallyAnalytic) (hla₂ : d₂.IsLocallyAnalytic) :
    ∃ d' : Proof Γ Δ, d'.IsLocallyAnalytic := by
  let C : Formula α := .and A B
  have hΩ : C ::ₘ Δ = Δ + Multiset.replicate 1 C := by
    rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
  have hΛ : C ::ₘ Γ = Γ + Multiset.replicate 1 C := by
    rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
  obtain ⟨qA, _, hqA_imp⟩ := invertAndRightAux A B true d₁ hΩ
  obtain ⟨qB, _, hqB_imp⟩ := invertAndRightAux A B false d₁ hΩ
  have hqA_lt := hqA_imp hla₁
  have hqB_lt := hqB_imp hla₁
  obtain ⟨qAB, hqAB_lt, _⟩ := substAnt (C := C) (Ψ := {A, B}) (extraCut := fun _ ↦ False)
    (fun _ h ↦ nomatch h) (fun h ↦ nomatch h) (fun _ _ h ↦ nomatch h) (fun _ _ h ↦ nomatch h)
    (fun {A' B' U Δ' k} p hEq hp_lt ↦ by
      have ⟨hAeq, hBeq⟩ : A = A' ∧ B = B' := Formula.and.inj hEq
      subst hAeq; subst hBeq
      exact ⟨p.cast and_subst_cast rfl, (Proof.allNonAnalyticLt_cast _ _ p).mpr hp_lt,
        fun F hF ↦ Or.inl ((Proof.cutFormulas_cast _ _ p) ▸ hF)⟩)
    (fun _ _ h _ _ ↦ nomatch h)
    d₂ hla₂ hΛ
  let pA0 : Proof Γ (A ::ₘ Δ) :=
    qA.cast rfl (by
      simp only [↓reduceIte, repeatMultiset_one, Multiset.add_comm Δ {A}, Multiset.singleton_add])
  let pB0 : Proof Γ (B ::ₘ Δ) :=
    qB.cast rfl (by
      simp only [Bool.false_eq_true, ↓reduceIte, repeatMultiset_one, Multiset.add_comm Δ {B},
        Multiset.singleton_add])
  let pAB0 : Proof (A ::ₘ B ::ₘ Γ) Δ :=
    qAB.cast (by
      rw [repeatMultiset_one, Multiset.add_comm Γ {A, B}]
      change A ::ₘ B ::ₘ 0 + Γ = A ::ₘ B ::ₘ Γ
      rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]) rfl
  obtain ⟨pA, hpA⟩ := elim_nonanalytic_lt ih_cut pA0
    ((Proof.allNonAnalyticLt_cast _ _ qA).mpr hqA_lt)
  obtain ⟨pB, hpB⟩ := elim_nonanalytic_lt ih_cut pB0
    ((Proof.allNonAnalyticLt_cast _ _ qB).mpr hqB_lt)
  obtain ⟨pAB, hpAB⟩ := elim_nonanalytic_lt ih_cut pAB0
    ((Proof.allNonAnalyticLt_cast _ _ qAB).mpr hqAB_lt)
  have hA_lt : A.size < C.size := by simp only [C, Formula.size_and]; omega
  have hB_lt : B.size < C.size := by simp only [C, Formula.size_and]; omega
  obtain ⟨pMid, hpMid⟩ := ih_cut (pB.wConsLeft A)
    (pAB.cast (Multiset.cons_swap A B Γ) rfl) hB_lt
    (Proof.isLocallyAnalytic_wConsLeft A hpB)
    ((Proof.isLocallyAnalytic_cast _ _ pAB).mpr hpAB)
  exact ih_cut pA pMid hA_lt hpA hpMid

/-- Top cut-restriction step (`C = ⊤`): eliminate `⊤` from the antecedent of `δ₂`. -/
private theorem cut_elim_top {Γ Δ : Multiset (Formula α)}
    (d₂ : Proof (.top ::ₘ Γ) Δ) (hla₂ : d₂.IsLocallyAnalytic) :
    ∃ d' : Proof Γ Δ, d'.IsLocallyAnalytic := by
  have hΛ : Formula.top ::ₘ Γ = Γ + Multiset.replicate 1 .top := by
    rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
  obtain ⟨q, hq_lt, _⟩ := substAnt (C := .top) (Ψ := 0) (extraCut := fun _ ↦ False)
    (fun _ h ↦ nomatch h) (fun h ↦ nomatch h) (fun _ _ h ↦ nomatch h) (fun _ _ h ↦ nomatch h)
    (fun _ h _ ↦ nomatch h) (fun _ _ h _ _ ↦ nomatch h)
    d₂ hla₂ hΛ
  let q' : Proof Γ Δ := q.cast (by rw [repeatMultiset_one, Multiset.add_zero]) rfl
  refine ⟨q', (allNonAnalyticLt_one_iff q').mp ?_⟩
  dsimp only [q']
  rw [Proof.allNonAnalyticLt_cast]
  exact hq_lt

/-- Main strong induction proving single non-analytic cut elimination in `BiInt`
for all cut-formulas of size `≤ n`. -/
private theorem single_nonanalytic_cut_elim_aux (n : ℕ) :
    ∀ {Γ Δ : Multiset (Formula α)} {C : Formula α}
      (d₁ : Proof Γ (C ::ₘ Δ)) (d₂ : Proof (C ::ₘ Γ) Δ),
      C.size ≤ n → d₁.IsLocallyAnalytic → d₂.IsLocallyAnalytic →
      ∃ d' : Proof Γ Δ, d'.IsLocallyAnalytic := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Γ Δ C d₁ d₂ hle hla₁ hla₂
    have ih_cut : ∀ {Γ' Δ' : Multiset (Formula α)} {C' : Formula α}
        (e₁ : Proof Γ' (C' ::ₘ Δ')) (e₂ : Proof (C' ::ₘ Γ') Δ'),
        C'.size < C.size → e₁.IsLocallyAnalytic → e₂.IsLocallyAnalytic →
        ∃ e' : Proof Γ' Δ', e'.IsLocallyAnalytic :=
      fun {_ _ C'} e₁ e₂ hlt he₁ he₂ ↦ ih C'.size (Nat.lt_of_lt_of_le hlt hle) e₁ e₂ le_rfl he₁ he₂
    by_cases hanal : IsAnalyticCut C Γ Δ
    · exact ⟨Proof.cut C d₁ d₂,
        (Proof.isLocallyAnalytic_cut_iff C d₁ d₂).mpr ⟨hanal, hla₁, hla₂⟩⟩
    · cases C with
      | atom p =>
        classical
        obtain ⟨x, _, hxsub⟩ := exists_atomOrConst_subformula_of_proof (Proof.cut (.atom p) d₁ d₂)
        have hΓeq : Γ.map (fun F : Formula α ↦ F.substAtom p x) = Γ := by
          conv_rhs => rw [← Multiset.map_id' Γ]
          apply Multiset.map_congr rfl
          intro F hF
          exact Formula.substAtom_eq_self (fun hsub ↦
            hanal (isAnalyticCut_iff.mpr (Sequent.hasSubformula_iff.mpr (Or.inl ⟨F, hF, hsub⟩))))
        have hΔeq : Δ.map (fun F : Formula α ↦ F.substAtom p x) = Δ := by
          conv_rhs => rw [← Multiset.map_id' Δ]
          apply Multiset.map_congr rfl
          intro F hF
          exact Formula.substAtom_eq_self (fun hsub ↦
            hanal (isAnalyticCut_iff.mpr (Sequent.hasSubformula_iff.mpr (Or.inr ⟨F, hF, hsub⟩))))
        let d₁' : Proof Γ (x ::ₘ Δ) :=
          (d₁.substAtom p x).cast hΓeq
            (by rw [Multiset.map_cons, Formula.substAtom_atom_self, hΔeq])
        let d₂' : Proof (x ::ₘ Γ) Δ :=
          (d₂.substAtom p x).cast
            (by rw [Multiset.map_cons, Formula.substAtom_atom_self, hΓeq]) hΔeq
        refine ⟨Proof.cut x d₁' d₂',
          (Proof.isLocallyAnalytic_cut_iff x d₁' d₂').mpr ⟨isAnalyticCut_iff.mpr hxsub, ?_, ?_⟩⟩
        · dsimp only [d₁']; rw [Proof.isLocallyAnalytic_cast]
          exact Proof.isLocallyAnalytic_substAtom p x hla₁
        · dsimp only [d₂']; rw [Proof.isLocallyAnalytic_cast]
          exact Proof.isLocallyAnalytic_substAtom p x hla₂
      | top =>
        exact cut_elim_top d₂ hla₂
      | bot =>
        let d₁d : Proof (.top ::ₘ Δ.map Formula.dual) (Γ.map Formula.dual) :=
          d₁.dual.cast (by rw [Multiset.map_cons, Formula.dual_bot]) rfl
        have hd₁d : d₁d.IsLocallyAnalytic := by
          dsimp only [d₁d]; rw [Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_dual]
          exact hla₁
        obtain ⟨q, hq⟩ := cut_elim_top d₁d hd₁d
        refine ⟨q.dual.cast (Proof.map_dual_dual Γ) (Proof.map_dual_dual Δ), ?_⟩
        rw [Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_dual]; exact hq
      | and A B =>
        exact cut_elim_and ih_cut d₁ d₂ hla₁ hla₂
      | or A B =>
        let d₁d : Proof (Δ.map Formula.dual)
            (.and A.dual B.dual ::ₘ Γ.map Formula.dual) :=
          d₂.dual.cast rfl (by rw [Multiset.map_cons, Formula.dual_or])
        let d₂d : Proof (.and A.dual B.dual ::ₘ Δ.map Formula.dual)
            (Γ.map Formula.dual) :=
          d₁.dual.cast (by rw [Multiset.map_cons, Formula.dual_or]) rfl
        have hd₁d : d₁d.IsLocallyAnalytic := by
          dsimp only [d₁d]; rw [Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_dual]
          exact hla₂
        have hd₂d : d₂d.IsLocallyAnalytic := by
          dsimp only [d₂d]; rw [Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_dual]
          exact hla₁
        have hih_dual : ∀ {Γ' Δ' : Multiset (Formula α)} {C' : Formula α}
            (e₁ : Proof Γ' (C' ::ₘ Δ')) (e₂ : Proof (C' ::ₘ Γ') Δ'),
            C'.size < (Formula.and A.dual B.dual).size →
            e₁.IsLocallyAnalytic → e₂.IsLocallyAnalytic →
            ∃ e' : Proof Γ' Δ', e'.IsLocallyAnalytic := by
          intro Γ' Δ' C' e₁ e₂ hlt he₁ he₂
          have hlt' : C'.size < (Formula.or A B).size := by
            simp only [Formula.size_and, Formula.size_or, Formula.size_dual] at hlt ⊢; exact hlt
          exact ih_cut e₁ e₂ hlt' he₁ he₂
        obtain ⟨q, hq⟩ := cut_elim_and hih_dual d₁d d₂d hd₁d hd₂d
        refine ⟨q.dual.cast (Proof.map_dual_dual Γ) (Proof.map_dual_dual Δ), ?_⟩
        rw [Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_dual]; exact hq
      | imp A B =>
        exact cut_elim_imp ih_cut hanal d₁ d₂ hla₁ hla₂
      | coimp A B =>
        let d₁d : Proof (Δ.map Formula.dual)
            (.imp B.dual A.dual ::ₘ Γ.map Formula.dual) :=
          d₂.dual.cast rfl (by rw [Multiset.map_cons, Formula.dual_coimp])
        let d₂d : Proof (.imp B.dual A.dual ::ₘ Δ.map Formula.dual)
            (Γ.map Formula.dual) :=
          d₁.dual.cast (by rw [Multiset.map_cons, Formula.dual_coimp]) rfl
        have hd₁d : d₁d.IsLocallyAnalytic := by
          dsimp only [d₁d]; rw [Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_dual]
          exact hla₂
        have hd₂d : d₂d.IsLocallyAnalytic := by
          dsimp only [d₂d]; rw [Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_dual]
          exact hla₁
        have hnonanal_d : ¬ IsAnalyticCut (.imp B.dual A.dual)
            (Δ.map Formula.dual) (Γ.map Formula.dual) := by
          intro h
          apply hanal
          rw [isAnalyticCut_iff] at h ⊢
          exact Sequent.hasSubformula_dual_iff (s := ⟨Γ, Δ⟩) (A := .coimp A B) |>.mp h
        have hih_dual : ∀ {Γ' Δ' : Multiset (Formula α)} {C' : Formula α}
            (e₁ : Proof Γ' (C' ::ₘ Δ')) (e₂ : Proof (C' ::ₘ Γ') Δ'),
            C'.size < (Formula.imp B.dual A.dual).size →
            e₁.IsLocallyAnalytic → e₂.IsLocallyAnalytic →
            ∃ e' : Proof Γ' Δ', e'.IsLocallyAnalytic := by
          intro Γ' Δ' C' e₁ e₂ hlt he₁ he₂
          have hlt' : C'.size < (Formula.coimp A B).size := by
            simp only [Formula.size_imp, Formula.size_coimp, Formula.size_dual] at hlt ⊢; omega
          exact ih_cut e₁ e₂ hlt' he₁ he₂
        obtain ⟨q, hq⟩ := cut_elim_imp hih_dual hnonanal_d d₁d d₂d hd₁d hd₂d
        refine ⟨q.dual.cast (Proof.map_dual_dual Γ) (Proof.map_dual_dual Δ), ?_⟩
        rw [Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_dual]; exact hq

end Step3AndCases

section MainTheorems

/-- **Single Cut-Restriction (Theorem `thm:main`, two-premise form)**:
given locally analytic `BiInt`-proofs of `Γ ⇒ C, Δ` and `Γ, C ⇒ Δ`, there exists a locally
analytic `BiInt`-proof of `Γ ⇒ Δ`. -/
theorem single_nonanalytic_cut_elim {Γ Δ : Multiset (Formula α)} {C : Formula α}
    (d₁ : Proof Γ (C ::ₘ Δ)) (d₂ : Proof (C ::ₘ Γ) Δ)
    (hla₁ : d₁.IsLocallyAnalytic) (hla₂ : d₂.IsLocallyAnalytic) :
    ∃ d' : Proof Γ Δ, d'.IsLocallyAnalytic :=
  single_nonanalytic_cut_elim_aux C.size d₁ d₂ le_rfl hla₁ hla₂

/-- **Theorem `thm:main` (Section 3.1, lines 653–656)**:
every proof in `BiInt` that is locally analytic aside from a single non-analytic `cut` as its
lowest inference can be transformed into a locally analytic proof of the same endsequent. -/
theorem cut_restriction {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ)
    (h : d.IsSingleNonAnalyticCut) :
    ∃ d' : Proof Γ Δ, d'.IsLocallyAnalytic := by
  obtain ⟨_, d₁, d₂, _, hla₁, hla₂⟩ := h.exists_cut
  exact single_nonanalytic_cut_elim d₁ d₂ hla₁ hla₂

/-- **Theorem (Section 3.1, lines 1079–1081)**:
every `BiInt`-proof can be transformed into a locally analytic `BiInt`-proof of the same
endsequent by eliminating non-analytic cuts from the top down. -/
theorem analytic_cut_property {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) :
    ∃ d' : Proof Γ Δ, d'.IsLocallyAnalytic := by
  induction d with
  | init p => exact ⟨Proof.init p, Proof.isLocallyAnalytic_init p⟩
  | cut A _ _ ih₁ ih₂ =>
    obtain ⟨d₁', hd₁'⟩ := ih₁
    obtain ⟨d₂', hd₂'⟩ := ih₂
    exact single_nonanalytic_cut_elim d₁' d₂' hd₁' hd₂'
  | w Φ Ψ _ ih =>
    obtain ⟨d', hd'⟩ := ih
    exact ⟨Proof.w Φ Ψ d', (Proof.isLocallyAnalytic_w Φ Ψ d').mpr hd'⟩
  | contr _ ih =>
    obtain ⟨d', hd'⟩ := ih
    exact ⟨Proof.contr d', (Proof.isLocallyAnalytic_contr d').mpr hd'⟩
  | topR => exact ⟨Proof.topR, Proof.isLocallyAnalytic_topR⟩
  | botL => exact ⟨Proof.botL, Proof.isLocallyAnalytic_botL⟩
  | andL _ ih =>
    obtain ⟨d', hd'⟩ := ih
    exact ⟨Proof.andL d', (Proof.isLocallyAnalytic_andL d').mpr hd'⟩
  | andR _ _ ih₁ ih₂ =>
    obtain ⟨d₁', hd₁'⟩ := ih₁
    obtain ⟨d₂', hd₂'⟩ := ih₂
    exact ⟨Proof.andR d₁' d₂', (Proof.isLocallyAnalytic_andR d₁' d₂').mpr ⟨hd₁', hd₂'⟩⟩
  | orL _ _ ih₁ ih₂ =>
    obtain ⟨d₁', hd₁'⟩ := ih₁
    obtain ⟨d₂', hd₂'⟩ := ih₂
    exact ⟨Proof.orL d₁' d₂', (Proof.isLocallyAnalytic_orL d₁' d₂').mpr ⟨hd₁', hd₂'⟩⟩
  | orR _ ih =>
    obtain ⟨d', hd'⟩ := ih
    exact ⟨Proof.orR d', (Proof.isLocallyAnalytic_orR d').mpr hd'⟩
  | impL _ _ ih₁ ih₂ =>
    obtain ⟨d₁', hd₁'⟩ := ih₁
    obtain ⟨d₂', hd₂'⟩ := ih₂
    exact ⟨Proof.impL d₁' d₂', (Proof.isLocallyAnalytic_impL d₁' d₂').mpr ⟨hd₁', hd₂'⟩⟩
  | impR _ ih =>
    obtain ⟨d', hd'⟩ := ih
    exact ⟨Proof.impR d', (Proof.isLocallyAnalytic_impR d').mpr hd'⟩
  | coimpL _ ih =>
    obtain ⟨d', hd'⟩ := ih
    exact ⟨Proof.coimpL d', (Proof.isLocallyAnalytic_coimpL d').mpr hd'⟩
  | coimpR _ _ ih₁ ih₂ =>
    obtain ⟨d₁', hd₁'⟩ := ih₁
    obtain ⟨d₂', hd₂'⟩ := ih₂
    exact ⟨Proof.coimpR d₁' d₂', (Proof.isLocallyAnalytic_coimpR d₁' d₂').mpr ⟨hd₁', hd₂'⟩⟩

/-- **Theorem (Section 3.1, lines 1079–1081)**: `BiInt` has the analytic cut property. -/
theorem hasAnalyticCutProperty (α : Type u) : HasAnalyticCutProperty α := by
  rw [hasAnalyticCutProperty_iff]
  intro s hs
  obtain ⟨d⟩ := provable_iff.mp hs
  exact analytic_cut_property d

/-- **Subformula Property of `BiInt` (Section 3, lines 635–639)**:
every provable sequent in `BiInt` has a proof in which every formula is a subformula of the
endsequent. -/
theorem subformula_property (s : Sequent α) (hs : Provable s) :
    ∃ d : Proof s.lhs s.rhs, d.HasSubformulaProperty :=
  subformula_property_of_analytic_cut_property (hasAnalyticCutProperty α) s hs

end MainTheorems

section Section4Invertibility

private theorem substAntInvert {C : Formula α} {Ψ : Multiset (Formula α)}
    (hC_atom : ∀ p, C ≠ .atom p) (hC_bot : C ≠ .bot)
    (hC_or : ∀ A B, C ≠ .or A B) (hC_imp : ∀ A B, C ≠ .imp A B)
    (hC_coimp : ∀ A B, C ≠ .coimp A B)
    (hAndL : ∀ {A B : Formula α} {U Δ : Multiset (Formula α)} {k : ℕ}
      (p : Proof (A ::ₘ B ::ₘ U + repeatMultiset k Ψ) Δ),
      C = .and A B →
      ∃ q : Proof (U + repeatMultiset (k + 1) Ψ) Δ,
        q.cutFormulas ≤ p.cutFormulas ∧ (p.IsLocallyAnalytic → q.IsLocallyAnalytic))
    (hRed : ∀ {E : Formula α} {U Δ : Multiset (Formula α)} {k : ℕ},
      E ≠ C → 0 < k → IsAnalyticCut E (U + Multiset.replicate k C) Δ →
      IsAnalyticCut E (U + repeatMultiset k Ψ) Δ)
    {Λ Δ : Multiset (Formula α)} (d : Proof Λ Δ)
    {U : Multiset (Formula α)} {k : ℕ} (hΛ : Λ = U + Multiset.replicate k C) :
    ∃ q : Proof (U + repeatMultiset k Ψ) Δ,
      q.cutFormulas ≤ d.cutFormulas ∧ (d.IsLocallyAnalytic → q.IsLocallyAnalytic) := by
  classical
  induction d generalizing U k with
  | init p =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      subst hΛ
      refine ⟨(Proof.init p).cast (add_repeatMultiset_zero _ Ψ).symm rfl, ?_, ?_⟩
      · rw [Proof.cutFormulas_cast]
      · intro _; rw [Proof.isLocallyAnalytic_cast]; exact Proof.isLocallyAnalytic_init _
    | succ k' =>
      have ⟨heq, _, _⟩ := multiset_singleton_eq_add_replicate_of_pos (Nat.succ_pos k') hΛ
      exact (hC_atom p heq.symm).elim
  | topR =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      have hU : U = 0 := hΛ.symm
      subst hU
      refine ⟨Proof.topR.cast (add_repeatMultiset_zero 0 Ψ).symm rfl, ?_, ?_⟩
      · rw [Proof.cutFormulas_cast]
      · intro _; rw [Proof.isLocallyAnalytic_cast]; exact Proof.isLocallyAnalytic_topR
    | succ k' =>
      have hmem : C ∈ (0 : Multiset (Formula α)) := by
        rw [hΛ]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
      exact (Multiset.notMem_zero C hmem).elim
  | botL =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      subst hΛ
      refine ⟨Proof.botL.cast (add_repeatMultiset_zero _ Ψ).symm rfl, ?_, ?_⟩
      · rw [Proof.cutFormulas_cast]
      · intro _; rw [Proof.isLocallyAnalytic_cast]; exact Proof.isLocallyAnalytic_botL
    | succ k' =>
      have ⟨heq, _, _⟩ := multiset_singleton_eq_add_replicate_of_pos (Nat.succ_pos k') hΛ
      exact (hC_bot heq.symm).elim
  | @cut Γ' Δ' E d₁ d₂ ih₁ ih₂ =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      subst hΛ
      refine ⟨(Proof.cut E d₁ d₂).cast (add_repeatMultiset_zero _ Ψ).symm rfl, ?_, ?_⟩
      · rw [Proof.cutFormulas_cast]
      · intro hla; rw [Proof.isLocallyAnalytic_cast]; exact hla
    | succ k' =>
      by_cases hEC : E = C
      · subst E
        have hprem : C ::ₘ Γ' = U + Multiset.replicate (k' + 2) C := by
          rw [hΛ, ← Multiset.add_cons, ← Multiset.replicate_succ]
        obtain ⟨q, hq_le, hq_la⟩ := ih₂ hprem
        have hL₁ : U + repeatMultiset (k' + 2) Ψ = (U + repeatMultiset k' Ψ) + Ψ + Ψ := by
          rw [repeatMultiset_succ, repeatMultiset_succ]
          ext x; simp only [Multiset.count_add]; ring
        have hL₂ : (U + repeatMultiset k' Ψ) + Ψ = U + repeatMultiset (k' + 1) Ψ := by
          rw [repeatMultiset_succ]
          ext x; simp only [Multiset.count_add]; ring
        refine ⟨(Proof.contr (Γ := U + repeatMultiset k' Ψ) (Φ := Ψ) (Δ := 0) (Ψ := Δ')
          (q.cast hL₁ (show Δ' = 0 + 0 + Δ' by simp only [Multiset.zero_add]))).cast
          hL₂ (Multiset.zero_add _), ?_, ?_⟩
        · rw [Proof.cutFormulas_cast, Proof.cutFormulas_contr, Proof.cutFormulas_cast,
            Proof.cutFormulas_cut]
          exact le_trans hq_le (le_trans (Multiset.le_add_left _ _) (Multiset.le_cons_self _ _))
        · intro hla
          rw [Proof.isLocallyAnalytic_cut_iff] at hla
          rw [Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_contr,
            Proof.isLocallyAnalytic_cast]
          exact hq_la hla.2.2
      · obtain ⟨q₁, hq₁_le, hq₁_la⟩ := ih₁ hΛ
        have hprem₂ : E ::ₘ Γ' = (E ::ₘ U) + Multiset.replicate (k' + 1) C := by
          rw [hΛ, Multiset.cons_add]
        obtain ⟨q₂, hq₂_le, hq₂_la⟩ := ih₂ hprem₂
        refine ⟨Proof.cut E q₁ (q₂.cast (Multiset.cons_add E U _) rfl), ?_, ?_⟩
        · rw [Proof.cutFormulas_cut, Proof.cutFormulas_cast, Proof.cutFormulas_cut]
          exact Multiset.cons_le_cons E (multiset_add_le_add hq₁_le hq₂_le)
        · intro hla
          rw [Proof.isLocallyAnalytic_cut_iff] at hla
          rw [Proof.isLocallyAnalytic_cut_iff, Proof.isLocallyAnalytic_cast]
          exact ⟨hRed hEC (Nat.succ_pos k') (hΛ ▸ hla.1), hq₁_la hla.2.1, hq₂_la hla.2.2⟩
  | @w Γ' Δ' Φ₁ Ψ₁ d' ih =>
    obtain ⟨U₁, U₂, k₁, k₂, hΓ', hΦ₁, hU, hk⟩ := multiset_riesz_replicate hΛ
    obtain ⟨q, hq_le, hq_la⟩ := ih hΓ'
    have hcast : (U₁ + repeatMultiset k₁ Ψ) + (U₂ + repeatMultiset k₂ Ψ) =
        U + repeatMultiset k Ψ := by
      rw [hU, hk, repeatMultiset_add]
      ext x; simp only [Multiset.count_add]; ring
    refine ⟨(Proof.w (U₂ + repeatMultiset k₂ Ψ) Ψ₁ q).cast hcast rfl, ?_, ?_⟩
    · rw [Proof.cutFormulas_cast, Proof.cutFormulas_w, Proof.cutFormulas_w]; exact hq_le
    · intro hla
      rw [Proof.isLocallyAnalytic_w] at hla
      rw [Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_w]; exact hq_la hla
  | @contr Γ₁ Φ₁ Δ₁ Ψ₁ d' ih =>
    obtain ⟨U₁, U₂, k₁, k₂, hΓ₁, hΦ₁, hU, hk⟩ := multiset_riesz_replicate hΛ
    have hprem : Γ₁ + Φ₁ + Φ₁ =
        (U₁ + U₂ + U₂) + Multiset.replicate (k₁ + k₂ + k₂) C := by
      rw [hΓ₁, hΦ₁]
      ext x
      simp only [Multiset.count_add, Multiset.count_replicate]
      split_ifs <;> ring
    obtain ⟨q, hq_le, hq_la⟩ := ih hprem
    have hcast₁ : (U₁ + U₂ + U₂) + repeatMultiset (k₁ + k₂ + k₂) Ψ =
        (U₁ + repeatMultiset k₁ Ψ) + (U₂ + repeatMultiset k₂ Ψ) + (U₂ + repeatMultiset k₂ Ψ) := by
      ext x; simp only [Multiset.count_add, count_repeatMultiset]; ring
    have hcast₂ : (U₁ + repeatMultiset k₁ Ψ) + (U₂ + repeatMultiset k₂ Ψ) =
        U + repeatMultiset k Ψ := by
      rw [hU, hk, repeatMultiset_add]
      ext x; simp only [Multiset.count_add]; ring
    refine ⟨(Proof.contr (q.cast hcast₁ rfl)).cast hcast₂ rfl, ?_, ?_⟩
    · rw [Proof.cutFormulas_cast, Proof.cutFormulas_contr, Proof.cutFormulas_cast,
        Proof.cutFormulas_contr]
      exact hq_le
    · intro hla
      rw [Proof.isLocallyAnalytic_contr] at hla
      rw [Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_contr,
        Proof.isLocallyAnalytic_cast]
      exact hq_la hla
  | @andL Γ' Δ' A B d' ih =>
    by_cases hAB : Formula.and A B = C
    · cases k with
      | zero =>
        simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
        subst hΛ
        refine ⟨(Proof.andL d').cast (add_repeatMultiset_zero _ Ψ).symm rfl, ?_, ?_⟩
        · rw [Proof.cutFormulas_cast]
        · intro hla; rw [Proof.isLocallyAnalytic_cast]; exact hla
      | succ k' =>
        have hΓ' : Γ' = U + Multiset.replicate k' C :=
          multiset_cons_eq_add_replicate_of_pos (Nat.succ_pos k') (hAB ▸ hΛ)
        have hprem : A ::ₘ B ::ₘ Γ' = (A ::ₘ B ::ₘ U) + Multiset.replicate k' C := by
          rw [hΓ', Multiset.cons_add, Multiset.cons_add]
        obtain ⟨p, hp_le, hp_la⟩ := ih hprem
        obtain ⟨q, hq_le, hq_la⟩ := hAndL p hAB.symm
        refine ⟨q, ?_, ?_⟩
        · rw [Proof.cutFormulas_andL]; exact le_trans hq_le hp_le
        · intro hla
          rw [Proof.isLocallyAnalytic_andL] at hla
          exact hq_la (hp_la hla)
    · obtain ⟨U', hU, hΓ'⟩ := multiset_cons_eq_add_replicate_of_ne hAB hΛ
      have hprem : A ::ₘ B ::ₘ Γ' = (A ::ₘ B ::ₘ U') + Multiset.replicate k C := by
        rw [hΓ', Multiset.cons_add, Multiset.cons_add]
      obtain ⟨q, hq_le, hq_la⟩ := ih hprem
      have hcast : Formula.and A B ::ₘ (U' + repeatMultiset k Ψ) = U + repeatMultiset k Ψ := by
        rw [hU, Multiset.cons_add]
      refine ⟨(Proof.andL (q.cast (by rw [Multiset.cons_add, Multiset.cons_add]) rfl)).cast
        hcast rfl, ?_, ?_⟩
      · rw [Proof.cutFormulas_cast, Proof.cutFormulas_andL, Proof.cutFormulas_cast,
          Proof.cutFormulas_andL]
        exact hq_le
      · intro hla
        rw [Proof.isLocallyAnalytic_andL] at hla
        rw [Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_andL,
          Proof.isLocallyAnalytic_cast]
        exact hq_la hla
  | @andR Γ' Δ' A B d₁ d₂ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁_le, hq₁_la⟩ := ih₁ hΛ
    obtain ⟨q₂, hq₂_le, hq₂_la⟩ := ih₂ hΛ
    refine ⟨Proof.andR q₁ q₂, ?_, ?_⟩
    · rw [Proof.cutFormulas_andR, Proof.cutFormulas_andR]; exact multiset_add_le_add hq₁_le hq₂_le
    · intro hla
      rw [Proof.isLocallyAnalytic_andR] at hla
      exact (Proof.isLocallyAnalytic_andR q₁ q₂).mpr ⟨hq₁_la hla.1, hq₂_la hla.2⟩
  | @orL Γ' Δ' A B d₁ d₂ ih₁ ih₂ =>
    have hAB : Formula.or A B ≠ C := fun h ↦ hC_or A B h.symm
    obtain ⟨U', hU, hΓ'⟩ := multiset_cons_eq_add_replicate_of_ne hAB hΛ
    obtain ⟨q₁, hq₁_le, hq₁_la⟩ := ih₁ (by rw [hΓ', Multiset.cons_add])
    obtain ⟨q₂, hq₂_le, hq₂_la⟩ := ih₂ (by rw [hΓ', Multiset.cons_add])
    have hcast : Formula.or A B ::ₘ (U' + repeatMultiset k Ψ) = U + repeatMultiset k Ψ := by
      rw [hU, Multiset.cons_add]
    refine ⟨(Proof.orL (q₁.cast (Multiset.cons_add A U' _) rfl)
      (q₂.cast (Multiset.cons_add B U' _) rfl)).cast hcast rfl, ?_, ?_⟩
    · rw [Proof.cutFormulas_cast, Proof.cutFormulas_orL, Proof.cutFormulas_cast,
        Proof.cutFormulas_cast, Proof.cutFormulas_orL]
      exact multiset_add_le_add hq₁_le hq₂_le
    · intro hla
      rw [Proof.isLocallyAnalytic_orL] at hla
      rw [Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_orL,
        Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_cast]
      exact ⟨hq₁_la hla.1, hq₂_la hla.2⟩
  | @orR Γ' Δ' A B d' ih =>
    obtain ⟨q, hq_le, hq_la⟩ := ih hΛ
    refine ⟨Proof.orR q, ?_, ?_⟩
    · rw [Proof.cutFormulas_orR, Proof.cutFormulas_orR]; exact hq_le
    · intro hla
      rw [Proof.isLocallyAnalytic_orR] at hla
      exact (Proof.isLocallyAnalytic_orR q).mpr (hq_la hla)
  | @impL Γ' Δ' A B d₁ d₂ ih₁ ih₂ =>
    have hAB : Formula.imp A B ≠ C := fun h ↦ hC_imp A B h.symm
    obtain ⟨U', hU, hΓ'⟩ := multiset_cons_eq_add_replicate_of_ne hAB hΛ
    obtain ⟨q₁, hq₁_le, hq₁_la⟩ := ih₁ hΓ'
    obtain ⟨q₂, hq₂_le, hq₂_la⟩ := ih₂ (by rw [hΓ', Multiset.cons_add])
    have hcast : Formula.imp A B ::ₘ (U' + repeatMultiset k Ψ) = U + repeatMultiset k Ψ := by
      rw [hU, Multiset.cons_add]
    refine ⟨(Proof.impL q₁ (q₂.cast (Multiset.cons_add B U' _) rfl)).cast hcast rfl, ?_, ?_⟩
    · rw [Proof.cutFormulas_cast, Proof.cutFormulas_impL, Proof.cutFormulas_cast,
        Proof.cutFormulas_impL]
      exact multiset_add_le_add hq₁_le hq₂_le
    · intro hla
      rw [Proof.isLocallyAnalytic_impL] at hla
      rw [Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_impL,
        Proof.isLocallyAnalytic_cast]
      exact ⟨hq₁_la hla.1, hq₂_la hla.2⟩
  | @impR Γ' A B d' ih =>
    obtain ⟨q, hq_le, hq_la⟩ := ih (by rw [hΛ, Multiset.cons_add])
    refine ⟨Proof.impR (q.cast (Multiset.cons_add A U _) rfl), ?_, ?_⟩
    · rw [Proof.cutFormulas_impR, Proof.cutFormulas_cast, Proof.cutFormulas_impR]
      exact hq_le
    · intro hla
      rw [Proof.isLocallyAnalytic_impR] at hla
      rw [Proof.isLocallyAnalytic_impR, Proof.isLocallyAnalytic_cast]
      exact hq_la hla
  | @coimpL Δ' A B d' _ =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      subst hΛ
      refine ⟨(Proof.coimpL d').cast (add_repeatMultiset_zero _ Ψ).symm rfl, ?_, ?_⟩
      · rw [Proof.cutFormulas_cast]
      · intro hla; rw [Proof.isLocallyAnalytic_cast]; exact hla
    | succ k' =>
      have ⟨heq, _, _⟩ := multiset_singleton_eq_add_replicate_of_pos (Nat.succ_pos k') hΛ
      exact (hC_coimp A B heq.symm).elim
  | @coimpR Γ' Δ' A B d₁ d₂ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁_le, hq₁_la⟩ := ih₁ hΛ
    obtain ⟨q₂, hq₂_le, hq₂_la⟩ := ih₂ (by rw [hΛ, Multiset.cons_add])
    refine ⟨Proof.coimpR q₁ (q₂.cast (Multiset.cons_add B U _) rfl), ?_, ?_⟩
    · rw [Proof.cutFormulas_coimpR, Proof.cutFormulas_cast, Proof.cutFormulas_coimpR]
      exact multiset_add_le_add hq₁_le hq₂_le
    · intro hla
      rw [Proof.isLocallyAnalytic_coimpR] at hla
      rw [Proof.isLocallyAnalytic_coimpR, Proof.isLocallyAnalytic_cast]
      exact ⟨hq₁_la hla.1, hq₂_la hla.2⟩

/-- Removal of `⊤` from the antecedent with no new cuts (`d'.cutFormulas ≤ d.cutFormulas`,
Section 4, lines 1098 & 1141). -/
theorem elim_topL {Γ Δ : Multiset (Formula α)} (d : Proof (.top ::ₘ Γ) Δ) :
    ∃ d' : Proof Γ Δ,
      d'.cutFormulas ≤ d.cutFormulas ∧ (d.IsLocallyAnalytic → d'.IsLocallyAnalytic) := by
  have hΛ : Formula.top ::ₘ Γ = Γ + Multiset.replicate 1 .top := by
    rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
  obtain ⟨q, hq_le, hq_la⟩ := substAntInvert (C := .top) (Ψ := 0)
    (fun _ h ↦ nomatch h) (fun h ↦ nomatch h) (fun _ _ h ↦ nomatch h)
    (fun _ _ h ↦ nomatch h) (fun _ _ h ↦ nomatch h)
    (fun _ h ↦ nomatch h)
    (fun {E U Δ' k} hne _ hanal ↦ by
      rw [isAnalyticCut_iff, Sequent.hasSubformula_iff] at hanal ⊢
      rcases hanal with ⟨B, hB, hEB⟩ | ⟨B, hB, hEB⟩
      · rcases Multiset.mem_add.mp hB with hBU | hBrep
        · exact Or.inl ⟨B, Multiset.mem_add.mpr (Or.inl hBU), hEB⟩
        · rw [(Multiset.mem_replicate.mp hBrep).2] at hEB
          cases hEB
          exact (hne rfl).elim
      · exact Or.inr ⟨B, hB, hEB⟩)
    d hΛ
  let q' : Proof Γ Δ := q.cast (by rw [repeatMultiset_one, Multiset.add_zero]) rfl
  refine ⟨q', ?_, ?_⟩
  · dsimp only [q']; rw [Proof.cutFormulas_cast]; exact hq_le
  · intro hla; dsimp only [q']; rw [Proof.isLocallyAnalytic_cast]; exact hq_la hla

private theorem dual_cutFormulas_le {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Formula α)}
    {q : Proof Γ₁ Δ₁} {d : Proof Γ₂ Δ₂}
    (h : q.cutFormulas ≤ d.dual.cutFormulas) :
    q.dual.cutFormulas ≤ d.cutFormulas := by
  rw [Proof.cutFormulas_dual] at h ⊢
  simpa only [Multiset.map_map, Function.comp_def, Formula.dual_dual, Multiset.map_id'] using
    Multiset.map_le_map (f := Formula.dual) h

/-- Removal of `⊥` from the succedent with no new cuts (`d'.cutFormulas ≤ d.cutFormulas`,
Section 4, lines 1098 & 1141). -/
theorem elim_botR {Γ Δ : Multiset (Formula α)} (d : Proof Γ (.bot ::ₘ Δ)) :
    ∃ d' : Proof Γ Δ,
      d'.cutFormulas ≤ d.cutFormulas ∧ (d.IsLocallyAnalytic → d'.IsLocallyAnalytic) := by
  let dd : Proof (.top ::ₘ Δ.map Formula.dual) (Γ.map Formula.dual) :=
    d.dual.cast (by rw [Multiset.map_cons, Formula.dual_bot]) rfl
  obtain ⟨q, hq_le, hq_la⟩ := elim_topL dd
  refine ⟨q.dual.cast (Proof.map_dual_dual Γ) (Proof.map_dual_dual Δ), ?_, ?_⟩
  · rw [Proof.cutFormulas_cast]
    exact dual_cutFormulas_le (by simpa only [dd, Proof.cutFormulas_cast] using hq_le)
  · intro hla
    have hdd : dd.IsLocallyAnalytic := by
      dsimp only [dd]; rw [Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_dual]; exact hla
    rw [Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_dual]
    exact hq_la hdd

/-- Cut-preserving invertibility of `∧_L` (Section 4, lines 1098 & 1140):
from a proof of `Γ, A ∧ B ⇒ Δ`, obtain a proof of `Γ, A, B ⇒ Δ` with no new cuts
(`d'.cutFormulas ≤ d.cutFormulas`). -/
theorem invert_andL {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof (.and A B ::ₘ Γ) Δ) :
    ∃ d' : Proof (A ::ₘ B ::ₘ Γ) Δ,
      d'.cutFormulas ≤ d.cutFormulas ∧ (d.IsLocallyAnalytic → d'.IsLocallyAnalytic) := by
  have hΛ : Formula.and A B ::ₘ Γ = Γ + Multiset.replicate 1 (.and A B) := by
    rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
  obtain ⟨q, hq_le, hq_la⟩ := substAntInvert (C := .and A B) (Ψ := {A, B})
    (fun _ h ↦ nomatch h) (fun h ↦ nomatch h) (fun _ _ h ↦ nomatch h)
    (fun _ _ h ↦ nomatch h) (fun _ _ h ↦ nomatch h)
    (fun {A' B' U Δ' k} p hEq ↦ by
      have ⟨hAeq, hBeq⟩ : A = A' ∧ B = B' := Formula.and.inj hEq
      subst hAeq; subst hBeq
      exact ⟨p.cast and_subst_cast rfl, by rw [Proof.cutFormulas_cast],
        fun hp ↦ (Proof.isLocallyAnalytic_cast _ _ p).mpr hp⟩)
    (fun {E U Δ' k} hne hk hanal ↦ by
      rw [isAnalyticCut_iff, Sequent.hasSubformula_iff] at hanal ⊢
      rcases hanal with ⟨F, hF, hEF⟩ | ⟨F, hF, hEF⟩
      · rcases Multiset.mem_add.mp hF with hFU | hFrep
        · exact Or.inl ⟨F, Multiset.mem_add.mpr (Or.inl hFU), hEF⟩
        · rw [(Multiset.mem_replicate.mp hFrep).2] at hEF
          cases hEF with
          | refl => exact (hne rfl).elim
          | andLeft hEA =>
            have hmemA : A ∈ repeatMultiset k ({A, B} : Multiset (Formula α)) := by
              obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
              rw [repeatMultiset_succ]
              exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))
            exact Or.inl ⟨A, Multiset.mem_add.mpr (Or.inr hmemA), hEA⟩
          | andRight hEB =>
            have hmemB : B ∈ repeatMultiset k ({A, B} : Multiset (Formula α)) := by
              obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
              rw [repeatMultiset_succ]
              exact Multiset.mem_add.mpr
                (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)))
            exact Or.inl ⟨B, Multiset.mem_add.mpr (Or.inr hmemB), hEB⟩
      · exact Or.inr ⟨F, hF, hEF⟩)
    d hΛ
  have hcast : Γ + repeatMultiset 1 {A, B} = A ::ₘ B ::ₘ Γ := by
    rw [repeatMultiset_one, Multiset.add_comm Γ {A, B}]
    change A ::ₘ B ::ₘ 0 + Γ = A ::ₘ B ::ₘ Γ
    rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]
  refine ⟨q.cast hcast rfl, ?_, ?_⟩
  · rw [Proof.cutFormulas_cast]; exact hq_le
  · intro hla; rw [Proof.isLocallyAnalytic_cast]; exact hq_la hla

/-- Cut-preserving invertibility of `∧_R` (left premise, Section 4, lines 1098 & 1140). -/
theorem invert_andR_left {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof Γ (.and A B ::ₘ Δ)) :
    ∃ d' : Proof Γ (A ::ₘ Δ),
      d'.cutFormulas ≤ d.cutFormulas ∧
      (d.IsLocallyAnalytic → d'.AllNonAnalyticLt (Formula.and A B).size) := by
  have hΩ : Formula.and A B ::ₘ Δ = Δ + Multiset.replicate 1 (.and A B) := by
    rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
  obtain ⟨q, hq_le, hq_lt⟩ := invertAndRightAux A B true d hΩ
  have hcast : Δ + repeatMultiset 1 {if true then A else B} = A ::ₘ Δ := by
    simp only [↓reduceIte, repeatMultiset_one, Multiset.add_comm Δ {A}, Multiset.singleton_add]
  refine ⟨q.cast rfl hcast, ?_, ?_⟩
  · rw [Proof.cutFormulas_cast]; exact hq_le
  · intro hla; rw [Proof.allNonAnalyticLt_cast]; exact hq_lt hla

/-- Cut-preserving invertibility of `∧_R` (right premise, Section 4, lines 1098 & 1140). -/
theorem invert_andR_right {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof Γ (.and A B ::ₘ Δ)) :
    ∃ d' : Proof Γ (B ::ₘ Δ),
      d'.cutFormulas ≤ d.cutFormulas ∧
      (d.IsLocallyAnalytic → d'.AllNonAnalyticLt (Formula.and A B).size) := by
  have hΩ : Formula.and A B ::ₘ Δ = Δ + Multiset.replicate 1 (.and A B) := by
    rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
  obtain ⟨q, hq_le, hq_lt⟩ := invertAndRightAux A B false d hΩ
  have hcast : Δ + repeatMultiset 1 {if false then A else B} = B ::ₘ Δ := by
    simp only [Bool.false_eq_true, ↓reduceIte, repeatMultiset_one,
      Multiset.add_comm Δ {B}, Multiset.singleton_add]
  refine ⟨q.cast rfl hcast, ?_, ?_⟩
  · rw [Proof.cutFormulas_cast]; exact hq_le
  · intro hla; rw [Proof.allNonAnalyticLt_cast]; exact hq_lt hla

/-- Cut-preserving invertibility of `∨_R` (Section 4, lines 1098 & 1140), via duality from
`invert_andL`. -/
theorem invert_orR {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof Γ (.or A B ::ₘ Δ)) :
    ∃ d' : Proof Γ (A ::ₘ B ::ₘ Δ),
      d'.cutFormulas ≤ d.cutFormulas ∧ (d.IsLocallyAnalytic → d'.IsLocallyAnalytic) := by
  let dd : Proof (.and A.dual B.dual ::ₘ Δ.map Formula.dual) (Γ.map Formula.dual) :=
    d.dual.cast (by rw [Multiset.map_cons, Formula.dual_or]) rfl
  obtain ⟨q, hq_le, hq_la⟩ := invert_andL dd
  refine ⟨q.dual.cast (Proof.map_dual_dual Γ) (by
    simp only [Multiset.map_cons, Formula.dual_dual, Proof.map_dual_dual]), ?_, ?_⟩
  · rw [Proof.cutFormulas_cast]
    exact dual_cutFormulas_le (by simpa only [dd, Proof.cutFormulas_cast] using hq_le)
  · intro hla
    have hdd : dd.IsLocallyAnalytic := by
      dsimp only [dd]; rw [Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_dual]; exact hla
    rw [Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_dual]
    exact hq_la hdd

/-- Cut-preserving invertibility of `∨_L` (left premise, Section 4, lines 1098 & 1140), via duality
from `invert_andR_left`. -/
theorem invert_orL_left {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof (.or A B ::ₘ Γ) Δ) :
    ∃ d' : Proof (A ::ₘ Γ) Δ,
      d'.cutFormulas ≤ d.cutFormulas ∧
      (d.IsLocallyAnalytic → d'.AllNonAnalyticLt (Formula.or A B).size) := by
  let dd : Proof (Δ.map Formula.dual) (.and A.dual B.dual ::ₘ Γ.map Formula.dual) :=
    d.dual.cast rfl (by rw [Multiset.map_cons, Formula.dual_or])
  obtain ⟨q, hq_le, hq_lt⟩ := invert_andR_left dd
  refine ⟨q.dual.cast (by
    simp only [Multiset.map_cons, Formula.dual_dual, Proof.map_dual_dual])
    (Proof.map_dual_dual Δ), ?_, ?_⟩
  · rw [Proof.cutFormulas_cast]
    exact dual_cutFormulas_le (by simpa only [dd, Proof.cutFormulas_cast] using hq_le)
  · intro hla
    have hdd : dd.IsLocallyAnalytic := by
      dsimp only [dd]; rw [Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_dual]; exact hla
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_dual]
    simpa only [Formula.size_and, Formula.size_or, Formula.size_dual] using hq_lt hdd

/-- Cut-preserving invertibility of `∨_L` (right premise, Section 4, lines 1098 & 1140), via
duality from `invert_andR_right`. -/
theorem invert_orL_right {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof (.or A B ::ₘ Γ) Δ) :
    ∃ d' : Proof (B ::ₘ Γ) Δ,
      d'.cutFormulas ≤ d.cutFormulas ∧
      (d.IsLocallyAnalytic → d'.AllNonAnalyticLt (Formula.or A B).size) := by
  let dd : Proof (Δ.map Formula.dual) (.and A.dual B.dual ::ₘ Γ.map Formula.dual) :=
    d.dual.cast rfl (by rw [Multiset.map_cons, Formula.dual_or])
  obtain ⟨q, hq_le, hq_lt⟩ := invert_andR_right dd
  refine ⟨q.dual.cast (by
    simp only [Multiset.map_cons, Formula.dual_dual, Proof.map_dual_dual])
    (Proof.map_dual_dual Δ), ?_, ?_⟩
  · rw [Proof.cutFormulas_cast]
    exact dual_cutFormulas_le (by simpa only [dd, Proof.cutFormulas_cast] using hq_le)
  · intro hla
    have hdd : dd.IsLocallyAnalytic := by
      dsimp only [dd]; rw [Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_dual]; exact hla
    rw [Proof.allNonAnalyticLt_cast, Proof.allNonAnalyticLt_dual]
    simpa only [Formula.size_and, Formula.size_or, Formula.size_dual] using hq_lt hdd

end Section4Invertibility

end BiInt

end Papers.arxiv_2203_01600
