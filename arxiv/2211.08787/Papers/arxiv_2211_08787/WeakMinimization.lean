module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Löding, Max Philip Stachon, "On
   Minimization and Learning of Deterministic $ω$-Automata in the Presence of Don't Care Words",
   arXiv:2211.08787, https://arxiv.org/abs/2211.08787, DOI: https://doi.org/10.46298/fi.10322.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08787.Congruence
public import Papers.arxiv_2211_08787.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Don't-Care Minimization of WDBAs and Non-Uniqueness for IRC DBAs

Formalizes Theorem `t1` (`main.tex:413-426`) and Proposition `obs_not_uniqe` (`main.tex:438-494`)
of Löding & Stachon (`arXiv:2211.08787`).

## Main results

* `exists_weak_buchi_on_dCongruenceDA`: given a finite WDBA `A` and a don't-care language `D` with
  trivial right-congruence, $\mathcal{T}_{L(\mathcal{A}), D}$ carries a weak Büchi acceptance
  condition yielding a $D$-equivalent WDBA.
* `isDMinimalWDBA_iff_informativeDCongruence` (`t1`): a finite WDBA `A` is $D$-minimal iff it has
  informative $D$-congruence.
* `dMinimalWDBA_iso_of_dEquiv`: any two $D$-minimal WDBAs for $D$-equivalent languages have
  isomorphic transition graphs.
* `prop_obs_not_unique` (`obs_not_uniqe`): explicit counterexample (Figure 2) with
  $D = \Sigma^* b^\omega$ (and `prop_obs_not_unique_infB` for $D' = (\Sigma^* b)^\omega$) showing
  that an IRC DBA $\mathcal{A}$ can have three pairwise non-isomorphic $D$-minimal DBAs
  $\mathcal{B}, \mathcal{C}, \mathcal{D}$, one of which ($\mathcal{B}$) fails to have IRC.
-/

public section

namespace Papers.arxiv_2211_08787

open Cslib Cslib.Automata Cslib.Automata.ωAcceptor Filter Set
open scoped Cslib.ωSequence

universe u v

/-! ### Theorem `t1`: $D$-Minimal WDBAs Have Informative $D$-Congruence -/

section WDBAMinimization

variable {State : Type u} {Symbol : Type v}

private theorem exists_sink_in_set [Finite State] (T : DA State Symbol)
    {S : Set State} (hS : S.Nonempty) :
    ∃ q ∈ S, ∀ r ∈ S, ReachableFrom T q r → ReachableFrom T r q := by
  classical
  let _ := Fintype.ofFinite State
  let reachSet : State → Finset State := fun q =>
    Finset.univ.filter fun r => ReachableFrom T q r
  have hSfin : (Finset.univ.filter (· ∈ S)).Nonempty := by
    obtain ⟨q, hq⟩ := hS
    exact ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩⟩
  obtain ⟨q, hqF, hqmin⟩ := Finset.exists_min_image (Finset.univ.filter (· ∈ S))
    (fun s => (reachSet s).card) hSfin
  refine ⟨q, (Finset.mem_filter.1 hqF).2, fun r hrS hqr => ?_⟩
  have hsub : reachSet r ⊆ reachSet q := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ x, reachableFrom_trans hqr hx.2⟩
  have hcard : (reachSet q).card ≤ (reachSet r).card :=
    hqmin r (Finset.mem_filter.2 ⟨Finset.mem_univ r, hrS⟩)
  have heq : reachSet r = reachSet q := Finset.eq_of_subset_of_card_le hsub hcard
  have hqmem : q ∈ reachSet r := by
    rw [heq, Finset.mem_filter]
    exact ⟨Finset.mem_univ q, reachableFrom_refl T q⟩
  exact (Finset.mem_filter.1 hqmem).2

/-- Given any finite WDBA `A` and any don't-care set `D` with trivial right-congruence,
$\mathcal{T}_{L(\mathcal{A}), D}$ can be equipped with a weak Büchi acceptance set `F` such that
the resulting WDBA recognizes a language $D$-equivalent to `language A`. -/
theorem exists_weak_buchi_on_dCongruenceDA [Finite State]
    (A : DA.Buchi State Symbol) (hW : IsWeak A)
    (D : ωLanguage Symbol) (hD : HasTrivialRightCongruence D) :
    ∃ F : Set (Quotient (dCongruence (language A) D hD).eq),
      IsWeak (DA.Buchi.mk (dCongruenceDA (language A) D hD) F) ∧
      DEquiv D (language (DA.Buchi.mk (dCongruenceDA (language A) D hD) F)) (language A) := by
  let _ := Fintype.ofFinite State
  let L := language A
  let T := A.toDA
  let TLD := dCongruenceDA L D hD
  let CStates : Quotient (dCongruence L D hD).eq → Set State := fun κ =>
    { q | ∃ u : List Symbol, T.mtr T.start u = q ∧
      (⟦u⟧ : Quotient (dCongruence L D hD).eq) ∈ mscc TLD κ }
  let IsSink : Quotient (dCongruence L D hD).eq → State → Prop := fun κ q =>
    q ∈ CStates κ ∧ ∀ r ∈ CStates κ, ReachableFrom T q r → ReachableFrom T r q
  let F : Set (Quotient (dCongruence L D hD).eq) :=
    { κ | ∃ q, IsSink κ q ∧ q ∈ A.accept }
  have hCStates_nonempty : ∀ κ, (CStates κ).Nonempty := by
    intro κ
    refine Quotient.inductionOn κ fun u => ⟨T.mtr T.start u, u, rfl, mem_mscc_self TLD ⟦u⟧⟩
  have hSink_exists : ∀ κ, ∃ q, IsSink κ q := fun κ =>
    exists_sink_in_set T (hCStates_nonempty κ)
  have hWeakB : IsWeak (DA.Buchi.mk TLD F) := by
    rw [isWeak_iff]
    intro κ₁ κ₂ hsc
    have hmscc : mscc TLD κ₁ = mscc TLD κ₂ := mscc_eq_of_stronglyConnected hsc
    have hCeq : CStates κ₁ = CStates κ₂ := by
      ext q; simp only [CStates, Set.mem_ofPred_eq, hmscc]
    have hSeq : IsSink κ₁ = IsSink κ₂ := by
      funext q; simp only [IsSink, hCeq]
    simp only [F, Set.mem_ofPred_eq, hSeq]
  have hfinQ : Finite (Quotient (dCongruence L D hD).eq) :=
    (finite_dCongruence_and_index_le_card hD (dbaToMuller A)
      (by rw [language_dbaToMuller]; exact DEquiv.refl D L)).1
  have hinvD := (hasTrivialRightCongruence_iff_prefix_invariant D).1 hD
  refine ⟨F, hWeakB, ?_⟩
  rw [dEquiv_iff]
  intro α hαD
  have hinf_ne : (TLD.run α).infOcc.Nonempty := infOcc_nonempty_of_finite (TLD.run α)
  obtain ⟨κ, hκ⟩ := hinf_ne
  have hinf_sub : (TLD.run α).infOcc ⊆ mscc TLD κ := by
    intro κ' hκ'
    rw [mem_mscc_iff]
    have hscc := infOcc_isNontrivialSCC TLD α
    rw [isNontrivialSCC_iff] at hscc
    obtain ⟨w₁, _, hmw₁, _⟩ := nonemptyPathIn_iff.1 (hscc.2 κ hκ κ' hκ')
    obtain ⟨w₂, _, hmw₂, _⟩ := nonemptyPathIn_iff.1 (hscc.2 κ' hκ' κ hκ)
    exact stronglyConnected_iff.2 ⟨reachableFrom_iff.2 ⟨w₁, hmw₁⟩, reachableFrom_iff.2 ⟨w₂, hmw₂⟩⟩
  have hsink_iff : ∀ q_max, IsSink κ q_max → (q_max ∈ A.accept ↔ α ∈ L) := by
    intro q_max ⟨⟨u₀, hu₀, hu₀C⟩, hmax⟩
    have hsc_u₀κ : StronglyConnected TLD κ ⟦u₀⟧ := mem_mscc_iff.1 hu₀C
    have hreach_u₀κ : ReachableFrom TLD ⟦u₀⟧ κ := (stronglyConnected_iff.1 hsc_u₀κ).2
    obtain ⟨x, hx⟩ := reachableFrom_iff.1 hreach_u₀κ
    have hux_class : (⟦u₀ ++ x⟧ : Quotient (dCongruence L D hD).eq) = κ := by
      have hcongr := @DA.congr_mtr_append Symbol (dCongruence L D hD) u₀ x
      exact hcongr.symm.trans hx
    let w := u₀ ++ x
    let q := T.mtr T.start w
    have hq_reach : ReachableFrom T q_max q :=
      reachableFrom_iff.2 ⟨x, by rw [← hu₀, ← FLTS.mtr_append_eq]⟩
    have hq_in_C : q ∈ CStates κ := ⟨w, rfl, hux_class ▸ mem_mscc_self TLD κ⟩
    have hq_back : ReachableFrom T q q_max := hmax q hq_in_C hq_reach
    obtain ⟨n₀, -, hn₀⟩ := Filter.frequently_atTop.1 hκ 0
    let u := α.extract 0 n₀
    let α' := α.drop n₀
    have hα_eq : u ++ω α' = α := ωSequence.append_extract_drop
    have hu_class : (⟦u⟧ : Quotient (dCongruence L D hD).eq) = κ := by
      have hm := DA.mtr_extract_eq_run (da := TLD) (xs := α) (n := n₀)
      have hc := @DA.congr_mtr_eq Symbol (dCongruence L D hD) u
      exact hc.symm.trans (hm.trans hn₀)
    have huw : dEquivRel L D u w := Quotient.exact (hu_class.trans hux_class.symm)
    have hα'D : α' ∉ D := fun hmem => hαD (hα_eq ▸ (hinvD u α').2 hmem)
    have hL_iff : α ∈ L ↔ w ++ω α' ∈ L := by
      rw [← hα_eq]
      exact huw α' hα'D
    have hTLD_eq : TLD.mtr TLD.start u = TLD.mtr TLD.start w := by
      have hc1 : TLD.mtr TLD.start u = ⟦u⟧ := @DA.congr_mtr_eq Symbol (dCongruence L D hD) u
      have hc2 : TLD.mtr TLD.start w = ⟦w⟧ := @DA.congr_mtr_eq Symbol (dCongruence L D hD) w
      rw [hc1, hc2, hu_class, hux_class]
    have hκ_w : κ ∈ (TLD.run (w ++ω α')).infOcc := by
      rw [← da_infOcc_run_append_eq_of_mtr_eq hTLD_eq α', hα_eq]
      exact hκ
    have hrun_sub : (T.run (w ++ω α')).infOcc ⊆ mscc T q_max := by
      intro s hs
      rw [mem_mscc_iff]
      obtain ⟨t, ht, hts⟩ := Filter.frequently_atTop.1 hs w.length
      obtain ⟨t', ht', ht'κ⟩ := Filter.frequently_atTop.1 hκ_w (t + 1)
      have hqs : ReachableFrom T q s := by
        refine reachableFrom_iff.2 ⟨(w ++ω α').extract w.length t, ?_⟩
        have hcat := ωSequence.append_extract_extract (xs := w ++ω α') (Nat.zero_le w.length) ht
        have h1 := DA.mtr_extract_eq_run (da := T) (xs := w ++ω α') (n := t)
        have h3 : (w ++ω α').extract 0 w.length = w := by
          rw [ωSequence.extract_eq_take,
            ωSequence.take_append_of_le_length w.length w α' le_rfl, List.take_length]
        rw [← hcat, FLTS.mtr_append_eq, h3] at h1
        exact h1.trans hts
      let r := T.run (w ++ω α') t'
      have hsr : ReachableFrom T s r := by
        refine reachableFrom_iff.2 ⟨(w ++ω α').extract t t', ?_⟩
        have ht_le : t ≤ t' := by omega
        have hcat := ωSequence.append_extract_extract (xs := w ++ω α') (Nat.zero_le t) ht_le
        have h1 := DA.mtr_extract_eq_run (da := T) (xs := w ++ω α') (n := t')
        have h2 := DA.mtr_extract_eq_run (da := T) (xs := w ++ω α') (n := t)
        rw [← hcat, FLTS.mtr_append_eq, h2, hts] at h1
        exact h1
      have hrC : r ∈ CStates κ := by
        refine ⟨(w ++ω α').extract 0 t', DA.mtr_extract_eq_run, ?_⟩
        have hc : TLD.mtr TLD.start ((w ++ω α').extract 0 t') = ⟦(w ++ω α').extract 0 t'⟧ :=
          @DA.congr_mtr_eq Symbol (dCongruence L D hD) ((w ++ω α').extract 0 t')
        have hm := DA.mtr_extract_eq_run (da := TLD) (xs := w ++ω α') (n := t')
        rw [← hc, hm, ht'κ]
        exact mem_mscc_self TLD κ
      have hqmax_s : ReachableFrom T q_max s := reachableFrom_trans hq_reach hqs
      have hqmax_r : ReachableFrom T q_max r := reachableFrom_trans hqmax_s hsr
      have hr_qmax : ReachableFrom T r q_max := hmax r hrC hqmax_r
      exact stronglyConnected_iff.2 ⟨hqmax_s, reachableFrom_trans hsr hr_qmax⟩
    rw [hL_iff, buchi_mem_language_iff_infOcc]
    have hinfA_ne : (T.run (w ++ω α')).infOcc.Nonempty := infOcc_nonempty_of_finite _
    rw [isWeak_iff] at hW
    constructor
    · intro hqacc
      obtain ⟨s, hs⟩ := hinfA_ne
      exact ⟨s, hs, (hW q_max s (mem_mscc_iff.1 (hrun_sub hs))).1 hqacc⟩
    · rintro ⟨s, hs, hsacc⟩
      exact (hW q_max s (mem_mscc_iff.1 (hrun_sub hs))).2 hsacc
  rw [buchi_mem_language_iff_infOcc]
  have hB_iff : ((TLD.run α).infOcc ∩ F).Nonempty ↔ κ ∈ F := by
    rw [isWeak_iff] at hWeakB
    constructor
    · rintro ⟨κ', hκ', hκ'F⟩
      exact (hWeakB κ κ' (mem_mscc_iff.1 (hinf_sub hκ'))).2 hκ'F
    · intro hκF
      exact ⟨κ, hκ, hκF⟩
  rw [hB_iff]
  constructor
  · rintro ⟨q_max, hsink, hqacc⟩
    exact (hsink_iff q_max hsink).1 hqacc
  · intro hαL
    obtain ⟨q_max, hsink⟩ := hSink_exists κ
    exact ⟨q_max, hsink, (hsink_iff q_max hsink).2 hαL⟩

/-- **Theorem `t1` (`main.tex:413-426`)**: Given a finite WDBA `A` and a don't-care set `D` with
trivial right-congruence, `A` is $D$-minimal iff `A` has informative $D$-congruence. -/
theorem isDMinimalWDBA_iff_informativeDCongruence [Fintype State]
    (A : DA.Buchi State Symbol) (hW : IsWeak A)
    (D : ωLanguage Symbol) (hD : HasTrivialRightCongruence D) :
    IsDMinimalWDBA D A ↔ HasInformativeDCongruence D hD A.toDA (language A) := by
  constructor
  · intro hmin
    obtain ⟨F, hWF, hDE⟩ := exists_weak_buchi_on_dCongruenceDA A hW D hD
    have hfinQ : Finite (Quotient (dCongruence (language A) D hD).eq) :=
      (finite_dCongruence_and_index_le_card hD (dbaToMuller A)
        (by rw [language_dbaToMuller]; exact DEquiv.refl D (language A))).1
    let _ := Fintype.ofFinite (Quotient (dCongruence (language A) D hD).eq)
    have hcard_le :
        Fintype.card State ≤ Fintype.card (Quotient (dCongruence (language A) D hD).eq) :=
      hmin.card_le hWF hDE.symm
    have hcard_ge :
        Fintype.card (Quotient (dCongruence (language A) D hD).eq) ≤ Fintype.card State := by
      have h := (finite_dCongruence_and_index_le_card hD (dbaToMuller A)
        (by rw [language_dbaToMuller]; exact DEquiv.refl D (language A))).2
      rwa [dCongruenceIndex_eq, Nat.card_eq_fintype_card] at h
    have hcard_eq :
        Fintype.card State = Fintype.card (Quotient (dCongruence (language A) D hD).eq) :=
      le_antisymm hcard_le hcard_ge
    have hreach : AllReachable A.toDA := by
      rw [allReachable_iff]
      intro q
      by_contra hnot
      classical
      let R := { s : State // ReachableFrom A.toDA A.start s }
      let AR : DA.Buchi R Symbol :=
        { toDA := restrictReachable A.toDA
          accept := { s | s.1 ∈ A.accept } }
      have hAR_weak : IsWeak AR := by
        rw [isWeak_iff] at hW ⊢
        intro p₁ p₂ hsc
        rw [stronglyConnected_iff, reachableFrom_iff, reachableFrom_iff] at hsc
        obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hsc
        have h1 : A.toDA.mtr p₁.1 u = p₂.1 := by
          have hm := (restrictReachableHom A.toDA).map_mtr p₁ u
          have hval : (restrictReachableHom A.toDA) ((restrictReachable A.toDA).mtr p₁ u) =
              ((restrictReachable A.toDA).mtr p₁ u).1 := rfl
          have hval0 : (restrictReachableHom A.toDA) p₁ = p₁.1 := rfl
          rw [hval, hval0] at hm
          exact hm.symm.trans (congrArg Subtype.val hu)
        have h2 : A.toDA.mtr p₂.1 v = p₁.1 := by
          have hm := (restrictReachableHom A.toDA).map_mtr p₂ v
          have hval : (restrictReachableHom A.toDA) ((restrictReachable A.toDA).mtr p₂ v) =
              ((restrictReachable A.toDA).mtr p₂ v).1 := rfl
          have hval0 : (restrictReachableHom A.toDA) p₂ = p₂.1 := rfl
          rw [hval, hval0] at hm
          exact hm.symm.trans (congrArg Subtype.val hv)
        exact hW p₁.1 p₂.1
          (stronglyConnected_iff.2 ⟨reachableFrom_iff.2 ⟨u, h1⟩, reachableFrom_iff.2 ⟨v, h2⟩⟩)
      have hAR_lang : language AR = language A := by
        apply Cslib.ωLanguage.mem_ext
        intro xs
        have hrun := (restrictReachableHom A.toDA).map_run xs
        change (∃ᶠ k in atTop, (AR.run xs k).1 ∈ A.accept) ↔
          (∃ᶠ k in atTop, A.run xs k ∈ A.accept)
        have hpt : ∀ k, (AR.run xs k).1 = A.run xs k := fun k => by
          have := congrArg (fun s : ωSequence State => s k) hrun
          exact this
        simp only [hpt]
      have hlt : Fintype.card R < Fintype.card State := by
        have hsub : (Finset.univ.filter fun s : State => ReachableFrom A.toDA A.start s) ⊂
            Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, ?_⟩
          intro heq
          have hq : q ∈ Finset.univ.filter (fun s : State => ReachableFrom A.toDA A.start s) := by
            rw [heq]; exact Finset.mem_univ q
          exact hnot (Finset.mem_filter.1 hq).2
        have hlt' := Finset.card_lt_card hsub
        simpa [R, Fintype.card_subtype] using hlt'
      have hle' := hmin.card_le hAR_weak (by rw [hAR_lang]; exact DEquiv.refl D (language A))
      omega
    let h := mullerToDCongruenceHom hD (dbaToMuller A)
      (by rw [language_dbaToMuller]; exact DEquiv.refl D (language A)) hreach
    have hsurj : Function.Surjective h :=
      mullerToDCongruenceHom_surjective hD (dbaToMuller A)
        (by rw [language_dbaToMuller]; exact DEquiv.refl D (language A)) hreach
    have hbij : Function.Bijective h :=
      (Fintype.bijective_iff_surjective_and_card h).2 ⟨hsurj, hcard_eq⟩
    exact hasInformativeDCongruence_iso_iff.2 ⟨DAIso.ofBijective h hbij⟩
  · intro hinf
    exact IsDMinimalWDBA.of_informativeDCongruence hD A hW hinf

/-- Uniqueness corollary of Theorem `t1`: any two $D$-minimal finite WDBAs for $D$-equivalent
languages have isomorphic transition graphs. -/
theorem dMinimalWDBA_iso_of_dEquiv {State' : Type*} [Fintype State] [Fintype State']
    {D : ωLanguage Symbol} (hD : HasTrivialRightCongruence D)
    {A : DA.Buchi State Symbol} {B : DA.Buchi State' Symbol}
    (hAmin : IsDMinimalWDBA D A) (hBmin : IsDMinimalWDBA D B)
    (hAB : DEquiv D (language A) (language B)) :
    Nonempty (DAIso A.toDA B.toDA) := by
  have hAW : IsWeak A := (isDMinimalWDBA_iff.1 hAmin).1
  have hBW : IsWeak B := (isDMinimalWDBA_iff.1 hBmin).1
  obtain ⟨eA⟩ := hasInformativeDCongruence_iso_iff.1
    ((isDMinimalWDBA_iff_informativeDCongruence A hAW D hD).1 hAmin)
  obtain ⟨eB⟩ := hasInformativeDCongruence_iso_iff.1
    ((isDMinimalWDBA_iff_informativeDCongruence B hBW D hD).1 hBmin)
  exact ⟨(eA.trans (dCongruenceDAIsoOfDEquiv hD hAB)).trans eB.symm⟩

end WDBAMinimization

/-! ### Proposition `obs_not_uniqe`: Non-Uniqueness and Non-IRC of $D$-Minimal DBAs -/

section NonUniqueCounterexample

/-- Three-letter alphabet `{a, b, c}` for Figure 2 (`fig:IRCA`). -/
inductive Letter3 where
  /-- Letter `a`. -/
  | a
  /-- Letter `b`. -/
  | b
  /-- Letter `c`. -/
  | c
deriving DecidableEq

/-- Equivalence between `Letter3` and `Fin 3`. -/
@[expose]
def letter3EquivFin3 : Letter3 ≃ Fin 3 where
  toFun
    | .a => 0
    | .b => 1
    | .c => 2
  invFun
    | ⟨0, _⟩ => .a
    | ⟨1, _⟩ => .b
    | ⟨2, _⟩ => .c
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

instance : Fintype Letter3 := Fintype.ofEquiv (Fin 3) letter3EquivFin3.symm

/-- The 3-state IRC DBA $\mathcal{A}$ from Figure 2 (`main.tex:444-456`). -/
@[expose]
def fig2A : DA.Buchi (Fin 3) Letter3 where
  tr
    | ⟨0, _⟩, .a => 2
    | ⟨0, _⟩, .b => 1
    | ⟨0, _⟩, .c => 1
    | ⟨1, _⟩, .a => 2
    | ⟨1, _⟩, .b => 0
    | ⟨1, _⟩, .c => 2
    | ⟨2, _⟩, .a => 2
    | ⟨2, _⟩, .b => 2
    | ⟨2, _⟩, .c => 1
  start := 0
  accept := {1}

/-- The 2-state DBA $\mathcal{B}$ from Figure 2 (`main.tex:457-465`), which lacks IRC. -/
@[expose]
def fig2B : DA.Buchi (Fin 2) Letter3 where
  tr
    | ⟨0, _⟩, .a => 0
    | ⟨0, _⟩, .b => 0
    | ⟨0, _⟩, .c => 1
    | ⟨1, _⟩, _ => 0
  start := 0
  accept := {1}

/-- The 2-state DBA $\mathcal{C}$ from Figure 2 (`main.tex:466-475`). -/
@[expose]
def fig2C : DA.Buchi (Fin 2) Letter3 where
  tr
    | ⟨0, _⟩, .a => 0
    | ⟨0, _⟩, .b => 0
    | ⟨0, _⟩, .c => 1
    | ⟨1, _⟩, .a => 0
    | ⟨1, _⟩, .b => 1
    | ⟨1, _⟩, .c => 0
  start := 0
  accept := {1}

/-- The 2-state DBA $\mathcal{D}$ from Figure 2 (`main.tex:476-485`). -/
@[expose]
def fig2D : DA.Buchi (Fin 2) Letter3 where
  tr
    | ⟨0, _⟩, .a => 0
    | ⟨0, _⟩, .b => 0
    | ⟨0, _⟩, .c => 1
    | ⟨1, _⟩, .a => 0
    | ⟨1, _⟩, .b => 1
    | ⟨1, _⟩, .c => 1
  start := 0
  accept := {1}

/-- The don't-care set $D = \Sigma^* b^\omega \in \mathbb{DC}$ from Figure 2. -/
@[expose]
def fig2DontCare : ωLanguage Letter3 :=
  { α : ωSequence Letter3 | ∀ᶠ k in atTop, α k = Letter3.b }

/-- The alternative don't-care set $D' = (\Sigma^* b)^\omega \in \mathbb{DB}$ (`main.tex:493`). -/
@[expose]
def fig2DontCareInfB : ωLanguage Letter3 :=
  { α : ωSequence Letter3 | ∃ᶠ k in atTop, α k = Letter3.b }

/-- Membership characterization for `fig2DontCare`. -/
theorem mem_fig2DontCare_iff (α : ωSequence Letter3) :
    α ∈ fig2DontCare ↔ ∀ᶠ k in atTop, α k = Letter3.b :=
  Iff.rfl

/-- Membership characterization for `fig2DontCareInfB`. -/
theorem mem_fig2DontCareInfB_iff (α : ωSequence Letter3) :
    α ∈ fig2DontCareInfB ↔ ∃ᶠ k in atTop, α k = Letter3.b :=
  Iff.rfl

/-- `fig2DontCare` has trivial right-congruence. -/
theorem fig2DontCare_trivial : HasTrivialRightCongruence fig2DontCare := by
  rw [hasTrivialRightCongruence_iff_prefix_invariant]
  intro w α
  rw [mem_fig2DontCare_iff, mem_fig2DontCare_iff]
  simp only [Filter.eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    simpa [ωSequence.get_append_right] using hN (w.length + k) (by omega)
  · rintro ⟨N, hN⟩
    refine ⟨w.length + N, fun k hk => ?_⟩
    rw [ωSequence.get_append_right' (by omega)]
    exact hN (k - w.length) (by omega)

/-- `fig2DontCareInfB` has trivial right-congruence. -/
theorem fig2DontCareInfB_trivial : HasTrivialRightCongruence fig2DontCareInfB := by
  rw [hasTrivialRightCongruence_iff_prefix_invariant]
  intro w α
  rw [mem_fig2DontCareInfB_iff, mem_fig2DontCareInfB_iff]
  simp only [Filter.frequently_atTop]
  constructor
  · intro h N
    obtain ⟨k, hk, hkb⟩ := h (w.length + N)
    rw [ωSequence.get_append_right' (by omega)] at hkb
    exact ⟨k - w.length, by omega, hkb⟩
  · intro h N
    obtain ⟨k, hk, hkb⟩ := h N
    exact ⟨w.length + k, by omega, by simpa [ωSequence.get_append_right] using hkb⟩

private theorem fig2A_infC_mem {α : ωSequence Letter3}
    (hc : ∃ᶠ k in atTop, α k = Letter3.c) : α ∈ language fig2A := by
  change ∃ᶠ k in atTop, fig2A.run α k ∈ fig2A.accept
  rw [Filter.frequently_atTop] at hc ⊢
  intro N
  obtain ⟨k, hk, hkc⟩ := hc N
  by_cases h1 : fig2A.run α k = 1
  · exact ⟨k, hk, h1⟩
  · refine ⟨k + 1, by omega, ?_⟩
    rw [DA.run_succ, hkc]
    generalize hst : fig2A.run α k = s at h1 ⊢
    fin_cases s
    · rfl
    · exact (h1 rfl).elim
    · rfl

private theorem fig2A_finC_infA_notMem {α : ωSequence Letter3}
    (hfc : ∀ᶠ k in atTop, α k ≠ Letter3.c) (ha : ∃ᶠ k in atTop, α k = Letter3.a) :
    α ∉ language fig2A := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hfc
  obtain ⟨k₀, hk₀, hk₀a⟩ := Filter.frequently_atTop.1 ha N₀
  have hstay : ∀ m, fig2A.run α (k₀ + 1 + m) = 2 := by
    intro m
    induction m with
    | zero =>
      rw [Nat.add_zero, DA.run_succ, hk₀a]
      generalize fig2A.run α k₀ = s
      fin_cases s <;> rfl
    | succ m ih =>
      rw [← Nat.add_assoc, DA.run_succ, ih]
      have hne : α (k₀ + 1 + m) ≠ Letter3.c := hN₀ _ (by omega)
      cases hlet : α (k₀ + 1 + m) with
      | a => rfl
      | b => rfl
      | c => exact (hne hlet).elim
  intro hacc
  obtain ⟨k, hk, hk1⟩ := Filter.frequently_atTop.1 hacc (k₀ + 1)
  have h2 := hstay (k - (k₀ + 1))
  have heq : k₀ + 1 + (k - (k₀ + 1)) = k := by omega
  rw [heq] at h2
  have h12 : (1 : Fin 3) = 2 := hk1.symm.trans h2
  exact absurd h12 (by decide)

private theorem fig2B_mem_iff (α : ωSequence Letter3) :
    α ∈ language fig2B ↔ ∃ᶠ k in atTop, α k = Letter3.c := by
  change (∃ᶠ k in atTop, fig2B.run α k ∈ fig2B.accept) ↔ _
  constructor
  · intro hacc
    rw [Filter.frequently_atTop] at hacc ⊢
    intro N
    obtain ⟨k, hk, hk1⟩ := hacc (N + 1)
    cases k with
    | zero => omega
    | succ k' =>
      refine ⟨k', by omega, ?_⟩
      rw [DA.run_succ] at hk1
      generalize fig2B.run α k' = s at hk1
      fin_cases s <;> cases hl : α k' <;> simp_all [fig2B]
  · intro hc
    rw [Filter.frequently_atTop] at hc ⊢
    intro N
    obtain ⟨k, hk, hkc⟩ := hc N
    by_cases h1 : fig2B.run α k = 1
    · exact ⟨k, hk, h1⟩
    · refine ⟨k + 1, by omega, ?_⟩
      rw [DA.run_succ, hkc]
      generalize fig2B.run α k = s at h1 ⊢
      fin_cases s
      · rfl
      · exact (h1 rfl).elim

private theorem fig2C_infC_mem {α : ωSequence Letter3}
    (hc : ∃ᶠ k in atTop, α k = Letter3.c) : α ∈ language fig2C := by
  change ∃ᶠ k in atTop, fig2C.run α k ∈ fig2C.accept
  rw [Filter.frequently_atTop] at hc ⊢
  intro N
  obtain ⟨k, hk, hkc⟩ := hc N
  by_cases h1 : fig2C.run α k = 1
  · exact ⟨k, hk, h1⟩
  · refine ⟨k + 1, by omega, ?_⟩
    rw [DA.run_succ, hkc]
    generalize fig2C.run α k = s at h1 ⊢
    fin_cases s
    · rfl
    · exact (h1 rfl).elim

private theorem fig2C_finC_infA_notMem {α : ωSequence Letter3}
    (hfc : ∀ᶠ k in atTop, α k ≠ Letter3.c) (ha : ∃ᶠ k in atTop, α k = Letter3.a) :
    α ∉ language fig2C := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hfc
  obtain ⟨k₀, hk₀, hk₀a⟩ := Filter.frequently_atTop.1 ha N₀
  have hstay : ∀ m, fig2C.run α (k₀ + 1 + m) = 0 := by
    intro m
    induction m with
    | zero =>
      rw [Nat.add_zero, DA.run_succ, hk₀a]
      generalize fig2C.run α k₀ = s
      fin_cases s <;> rfl
    | succ m ih =>
      rw [← Nat.add_assoc, DA.run_succ, ih]
      have hne : α (k₀ + 1 + m) ≠ Letter3.c := hN₀ _ (by omega)
      cases hl : α (k₀ + 1 + m) with
      | a => rfl
      | b => rfl
      | c => exact (hne hl).elim
  intro hacc
  obtain ⟨k, hk, hk1⟩ := Filter.frequently_atTop.1 hacc (k₀ + 1)
  have h0 := hstay (k - (k₀ + 1))
  have heq : k₀ + 1 + (k - (k₀ + 1)) = k := by omega
  rw [heq] at h0
  have h10 : (1 : Fin 2) = 0 := hk1.symm.trans h0
  exact absurd h10 (by decide)

private theorem fig2D_infC_mem {α : ωSequence Letter3}
    (hc : ∃ᶠ k in atTop, α k = Letter3.c) : α ∈ language fig2D := by
  change ∃ᶠ k in atTop, fig2D.run α k ∈ fig2D.accept
  rw [Filter.frequently_atTop] at hc ⊢
  intro N
  obtain ⟨k, hk, hkc⟩ := hc N
  refine ⟨k + 1, by omega, ?_⟩
  rw [DA.run_succ, hkc]
  generalize fig2D.run α k = s
  fin_cases s <;> rfl

private theorem fig2D_finC_infA_notMem {α : ωSequence Letter3}
    (hfc : ∀ᶠ k in atTop, α k ≠ Letter3.c) (ha : ∃ᶠ k in atTop, α k = Letter3.a) :
    α ∉ language fig2D := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hfc
  obtain ⟨k₀, hk₀, hk₀a⟩ := Filter.frequently_atTop.1 ha N₀
  have hstay : ∀ m, fig2D.run α (k₀ + 1 + m) = 0 := by
    intro m
    induction m with
    | zero =>
      rw [Nat.add_zero, DA.run_succ, hk₀a]
      generalize fig2D.run α k₀ = s
      fin_cases s <;> rfl
    | succ m ih =>
      rw [← Nat.add_assoc, DA.run_succ, ih]
      have hne : α (k₀ + 1 + m) ≠ Letter3.c := hN₀ _ (by omega)
      cases hl : α (k₀ + 1 + m) with
      | a => rfl
      | b => rfl
      | c => exact (hne hl).elim
  intro hacc
  obtain ⟨k, hk, hk1⟩ := Filter.frequently_atTop.1 hacc (k₀ + 1)
  have h0 := hstay (k - (k₀ + 1))
  have heq : k₀ + 1 + (k - (k₀ + 1)) = k := by omega
  rw [heq] at h0
  have h10 : (1 : Fin 2) = 0 := hk1.symm.trans h0
  exact absurd h10 (by decide)

private theorem infA_of_not_fig2DontCare_of_finC {α : ωSequence Letter3}
    (hD : α ∉ fig2DontCare) (hfc : ∀ᶠ k in atTop, α k ≠ Letter3.c) :
    ∃ᶠ k in atTop, α k = Letter3.a := by
  rw [mem_fig2DontCare_iff] at hD
  have hnb : ∃ᶠ k in atTop, α k ≠ Letter3.b := Filter.not_eventually.1 hD
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hfc
  rw [Filter.frequently_atTop] at hnb ⊢
  intro N
  obtain ⟨k, hk, hkb⟩ := hnb (max N N₀)
  refine ⟨k, le_trans (le_max_left _ _) hk, ?_⟩
  have hkc : α k ≠ Letter3.c := hN₀ k (le_trans (le_max_right _ _) hk)
  cases h : α k
  · rfl
  · exact (hkb h).elim
  · exact (hkc h).elim

private theorem fig2DontCare_subset_infB : fig2DontCare ≤ fig2DontCareInfB := by
  intro α hα
  change ∀ᶠ k in atTop, α k = Letter3.b at hα
  exact hα.frequently

/-- `fig2A` has informative right-congruence (`HasIRC`). -/
theorem fig2A_hasIRC : HasIRC fig2A.toDA (language fig2A) := by
  rw [hasIRC_iff, hasInformativeDCongruence_iff]
  have hreach : AllReachable fig2A.toDA := by
    rw [allReachable_iff]
    intro q
    rw [reachableFrom_iff]
    fin_cases q
    · exact ⟨[], rfl⟩
    · exact ⟨[Letter3.b], rfl⟩
    · exact ⟨[Letter3.a], rfl⟩
  refine ⟨hreach, fun u v => ?_⟩
  constructor
  · intro huv
    exact mtr_eq_imp_dEquivRel hasTrivialRightCongruence_bot (dbaToMuller fig2A)
      (by rw [language_dbaToMuller]; exact DEquiv.refl _ _) huv
  · intro hrel
    have hb_run : ∀ n, fig2A.run (ωSequence.const Letter3.b) (2 * n) = 0 ∧
        fig2A.run (ωSequence.const Letter3.b) (2 * n + 1) = 1 := by
      intro n
      induction n with
      | zero => exact ⟨rfl, rfl⟩
      | succ n ih =>
        have h0 : fig2A.run (ωSequence.const Letter3.b) (2 * (n + 1)) = 0 := by
          have : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
          rw [this, DA.run_succ, ih.2]; rfl
        have h1 : fig2A.run (ωSequence.const Letter3.b) (2 * (n + 1) + 1) = 1 := by
          rw [DA.run_succ, h0]; rfl
        exact ⟨h0, h1⟩
    have hb_in : ωSequence.const Letter3.b ∈ language fig2A := by
      change ∃ᶠ k in atTop, fig2A.run (ωSequence.const Letter3.b) k ∈ fig2A.accept
      rw [Filter.frequently_atTop]
      intro N
      exact ⟨2 * N + 1, by omega, (hb_run N).2⟩
    have hab_out : [Letter3.a] ++ω ωSequence.const Letter3.b ∉ language fig2A := by
      have hstay : ∀ m, fig2A.run ([Letter3.a] ++ω ωSequence.const Letter3.b) (m + 1) = 2 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [DA.run_succ, ih]
          have hget : ([Letter3.a] ++ω ωSequence.const Letter3.b) (m + 1) = Letter3.b := by
            simp
          rw [hget]; rfl
      intro hacc
      obtain ⟨k, hk, hk1⟩ := Filter.frequently_atTop.1 hacc 1
      cases k with
      | zero => omega
      | succ m =>
        have h12 : (1 : Fin 3) = 2 := hk1.symm.trans (hstay m)
        exact absurd h12 (by decide)
    have hbb_in : [Letter3.b] ++ω ωSequence.const Letter3.b ∈ language fig2A := by
      have heq : [Letter3.b] ++ω ωSequence.const Letter3.b = ωSequence.const Letter3.b := by
        ext i; cases i <;> rfl
      rwa [heq]
    have hcb_in : [Letter3.c] ++ω ωSequence.const Letter3.b ∈ language fig2A := by
      have hrun_eq : ∀ n, fig2A.run ([Letter3.c] ++ω ωSequence.const Letter3.b) (n + 1) =
          fig2A.run (ωSequence.const Letter3.b) (n + 1) := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          have h1 : fig2A.run ([Letter3.c] ++ω ωSequence.const Letter3.b) ((n + 1) + 1) =
              fig2A.tr (fig2A.run ([Letter3.c] ++ω ωSequence.const Letter3.b) (n + 1))
                (([Letter3.c] ++ω ωSequence.const Letter3.b) (n + 1)) := rfl
          have h2 : fig2A.run (ωSequence.const Letter3.b) ((n + 1) + 1) =
              fig2A.tr (fig2A.run (ωSequence.const Letter3.b) (n + 1)) Letter3.b := rfl
          have hget : ([Letter3.c] ++ω ωSequence.const Letter3.b) (n + 1) = Letter3.b := by
            simp
          rw [h1, h2, ih, hget]
      change ∃ᶠ k in atTop,
        fig2A.run ([Letter3.c] ++ω ωSequence.const Letter3.b) k ∈ fig2A.accept
      rw [Filter.frequently_atTop]
      intro N
      refine ⟨2 * N + 1, by omega, ?_⟩
      rw [hrun_eq (2 * N)]
      exact (hb_run N).2
    have hbcb_out :
        [Letter3.b] ++ω ([Letter3.c] ++ω ωSequence.const Letter3.b) ∉ language fig2A := by
      have hstay : ∀ m, fig2A.run ([Letter3.b, Letter3.c] ++ω ωSequence.const Letter3.b) (m + 2) =
          2 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [DA.run_succ, ih]
          have hget :
              ([Letter3.b, Letter3.c] ++ω ωSequence.const Letter3.b) (m + 2) = Letter3.b := by
            rw [Nat.add_comm]
            exact ωSequence.get_append_right m [Letter3.b, Letter3.c] (ωSequence.const Letter3.b)
          rw [hget]; rfl
      intro hacc
      obtain ⟨k, hk, hk1⟩ := Filter.frequently_atTop.1 hacc 2
      have h2 := hstay (k - 2)
      have heq : k - 2 + 2 = k := by omega
      rw [heq] at h2
      have h12 : (1 : Fin 3) = 2 := hk1.symm.trans h2
      exact absurd h12 (by decide)
    let rep : Fin 3 → List Letter3
      | ⟨0, _⟩ => []
      | ⟨1, _⟩ => [Letter3.b]
      | ⟨2, _⟩ => [Letter3.a]
    have hrep_mtr : ∀ s : Fin 3, fig2A.mtr fig2A.start (rep s) = s := by
      intro s; fin_cases s <;> rfl
    have hrep : ∀ w : List Letter3, ∀ α,
        (w ++ω α ∈ language fig2A) ↔ (rep (fig2A.mtr fig2A.start w) ++ω α ∈ language fig2A) := by
      intro w α
      rw [buchi_mem_language_iff_infOcc, buchi_mem_language_iff_infOcc]
      rw [da_infOcc_run_append_eq_of_mtr_eq (hrep_mtr (fig2A.mtr fig2A.start w)).symm α]
    have h01 : ¬ dEquivRel (language fig2A) ⊥ [] [Letter3.b] := fun h =>
      hbcb_out ((h ([Letter3.c] ++ω ωSequence.const Letter3.b)
        (Cslib.ωLanguage.notMem_bot _)).1 hcb_in)
    have h02 : ¬ dEquivRel (language fig2A) ⊥ [] [Letter3.a] := fun h =>
      hab_out ((h (ωSequence.const Letter3.b) (Cslib.ωLanguage.notMem_bot _)).1 hb_in)
    have h12 : ¬ dEquivRel (language fig2A) ⊥ [Letter3.b] [Letter3.a] := fun h =>
      hab_out ((h (ωSequence.const Letter3.b) (Cslib.ωLanguage.notMem_bot _)).1 hbb_in)
    have hrel_rep :
        dEquivRel (language fig2A) ⊥
          (rep (fig2A.mtr fig2A.start u)) (rep (fig2A.mtr fig2A.start v)) := by
      intro α hα
      rw [← hrep u α, ← hrep v α]
      exact hrel α hα
    generalize fig2A.mtr fig2A.start u = su at hrel_rep ⊢
    generalize fig2A.mtr fig2A.start v = sv at hrel_rep ⊢
    fin_cases su <;> fin_cases sv
    · rfl
    · exact (h01 hrel_rep).elim
    · exact (h02 hrel_rep).elim
    · exact (h01 fun α hα => (hrel_rep α hα).symm).elim
    · rfl
    · exact (h12 hrel_rep).elim
    · exact (h02 fun α hα => (hrel_rep α hα).symm).elim
    · exact (h12 fun α hα => (hrel_rep α hα).symm).elim
    · rfl

private theorem fig2_dEquiv_all (D : ωLanguage Letter3)
    (hDsub : fig2DontCare ≤ D) :
    DEquiv D (language fig2A) (language fig2B) ∧
    DEquiv D (language fig2A) (language fig2C) ∧
    DEquiv D (language fig2A) (language fig2D) := by
  have hA_iff : ∀ α, α ∉ D → (α ∈ language fig2A ↔ ∃ᶠ k in atTop, α k = Letter3.c) := by
    intro α hα
    by_cases hc : ∃ᶠ k in atTop, α k = Letter3.c
    · exact ⟨fun _ => hc, fun _ => fig2A_infC_mem hc⟩
    · have hfc : ∀ᶠ k in atTop, α k ≠ Letter3.c := Filter.not_frequently.1 hc
      have ha : ∃ᶠ k in atTop, α k = Letter3.a :=
        infA_of_not_fig2DontCare_of_finC (fun h => hα (hDsub h)) hfc
      exact ⟨fun h => (fig2A_finC_infA_notMem hfc ha h).elim, fun h => (hc h).elim⟩
  have hC_iff : ∀ α, α ∉ D → (α ∈ language fig2C ↔ ∃ᶠ k in atTop, α k = Letter3.c) := by
    intro α hα
    by_cases hc : ∃ᶠ k in atTop, α k = Letter3.c
    · exact ⟨fun _ => hc, fun _ => fig2C_infC_mem hc⟩
    · have hfc : ∀ᶠ k in atTop, α k ≠ Letter3.c := Filter.not_frequently.1 hc
      have ha : ∃ᶠ k in atTop, α k = Letter3.a :=
        infA_of_not_fig2DontCare_of_finC (fun h => hα (hDsub h)) hfc
      exact ⟨fun h => (fig2C_finC_infA_notMem hfc ha h).elim, fun h => (hc h).elim⟩
  have hD_iff : ∀ α, α ∉ D → (α ∈ language fig2D ↔ ∃ᶠ k in atTop, α k = Letter3.c) := by
    intro α hα
    by_cases hc : ∃ᶠ k in atTop, α k = Letter3.c
    · exact ⟨fun _ => hc, fun _ => fig2D_infC_mem hc⟩
    · have hfc : ∀ᶠ k in atTop, α k ≠ Letter3.c := Filter.not_frequently.1 hc
      have ha : ∃ᶠ k in atTop, α k = Letter3.a :=
        infA_of_not_fig2DontCare_of_finC (fun h => hα (hDsub h)) hfc
      exact ⟨fun h => (fig2D_finC_infA_notMem hfc ha h).elim, fun h => (hc h).elim⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [dEquiv_iff]; intro α hα; rw [hA_iff α hα, fig2B_mem_iff]
  · rw [dEquiv_iff]; intro α hα; rw [hA_iff α hα, hC_iff α hα]
  · rw [dEquiv_iff]; intro α hα; rw [hA_iff α hα, hD_iff α hα]

private theorem fig2_no_one_state (D : ωLanguage Letter3)
    (haD : ωSequence.const Letter3.a ∉ D) (hcD : ωSequence.const Letter3.c ∉ D)
    (X : DA.Buchi (Fin 2) Letter3)
    (hAX : DEquiv D (language fig2A) (language X)) :
    IsDMinimalDBA D X := by
  rw [isDMinimalDBA_iff]
  intro n hn B hXB
  rw [Fintype.card_fin] at hn
  have hn1 : n = 0 ∨ n = 1 := by omega
  rcases hn1 with rfl | rfl
  · exact Fin.elim0 B.start
  · have hA_a : ωSequence.const Letter3.a ∉ language fig2A :=
      fig2A_finC_infA_notMem
        (Filter.Eventually.of_forall fun _ => by intro h; cases h)
        (Filter.Frequently.of_forall fun _ => rfl)
    have hA_c : ωSequence.const Letter3.c ∈ language fig2A :=
      fig2A_infC_mem (Filter.Frequently.of_forall fun _ => rfl)
    have hAB : DEquiv D (language fig2A) (language B) := hAX.trans hXB
    have hB_a : ωSequence.const Letter3.a ∉ language B := fun h =>
      hA_a ((dEquiv_iff.1 hAB _ haD).2 h)
    have hB_c : ωSequence.const Letter3.c ∈ language B :=
      (dEquiv_iff.1 hAB _ hcD).1 hA_c
    have hconst : ∀ α k, B.run α k = 0 := fun α k => Subsingleton.elim _ _
    have h0_mem : (0 : Fin 1) ∈ B.accept := by
      obtain ⟨k, -, hk⟩ := Filter.frequently_atTop.1 hB_c 0
      rwa [hconst] at hk
    apply hB_a
    change ∃ᶠ k in atTop, B.run (ωSequence.const Letter3.a) k ∈ B.accept
    exact Filter.Frequently.of_forall fun k => by rw [hconst]; exact h0_mem

private theorem fig2B_not_hasIRC : ¬ HasIRC fig2B.toDA (language fig2B) := by
  intro hirc
  rw [hasIRC_iff, hasInformativeDCongruence_iff] at hirc
  have heq : dEquivRel (language fig2B) ⊥ [] [Letter3.c] := by
    intro α _
    rw [fig2B_mem_iff, fig2B_mem_iff]
    simp only [Filter.frequently_atTop]
    constructor
    · intro h N
      obtain ⟨k, hk, hkc⟩ := h N
      exact ⟨k + 1, by omega, by simpa [Nat.add_comm] using hkc⟩
    · intro h N
      obtain ⟨k, hk, hkc⟩ := h (N + 1)
      cases k with
      | zero => omega
      | succ k' => exact ⟨k', by omega, hkc⟩
  have hm := (hirc.2 [] [Letter3.c]).2 heq
  exact absurd hm (by decide)

private theorem fig2_pairwise_noniso :
    IsEmpty (DAIso fig2B.toDA fig2C.toDA) ∧
    IsEmpty (DAIso fig2B.toDA fig2D.toDA) ∧
    IsEmpty (DAIso fig2C.toDA fig2D.toDA) := by
  have hfix : ∀ (T₁ T₂ : DA (Fin 2) Letter3), T₁.start = 0 → T₂.start = 0 →
      ∀ e : DAIso T₁ T₂, e.toEquiv 0 = 0 ∧ e.toEquiv 1 = 1 := by
    intro T₁ T₂ h1 h2 e
    have h0 : e.toEquiv 0 = 0 := by
      calc e.toEquiv 0 = e.toEquiv T₁.start := by rw [h1]
        _ = T₂.start := e.map_start
        _ = 0 := h2
    refine ⟨h0, ?_⟩
    generalize hy : e.toEquiv 1 = y
    fin_cases y
    · exact absurd (e.toEquiv.injective (hy.trans h0.symm)) (by decide)
    · rfl
  refine ⟨⟨fun e => ?_⟩, ⟨fun e => ?_⟩, ⟨fun e => ?_⟩⟩
  · obtain ⟨h0, h1⟩ := hfix fig2B.toDA fig2C.toDA rfl rfl e
    have ht := e.map_tr 1 Letter3.b
    rw [h1] at ht
    change e.toEquiv 0 = (1 : Fin 2) at ht
    rw [h0] at ht
    exact absurd ht (by decide)
  · obtain ⟨h0, h1⟩ := hfix fig2B.toDA fig2D.toDA rfl rfl e
    have ht := e.map_tr 1 Letter3.b
    rw [h1] at ht
    change e.toEquiv 0 = (1 : Fin 2) at ht
    rw [h0] at ht
    exact absurd ht (by decide)
  · obtain ⟨h0, h1⟩ := hfix fig2C.toDA fig2D.toDA rfl rfl e
    have ht := e.map_tr 1 Letter3.c
    rw [h1] at ht
    change e.toEquiv 0 = (1 : Fin 2) at ht
    rw [h0] at ht
    exact absurd ht (by decide)

/-- **Proposition `obs_not_uniqe` (`main.tex:438-494`)**: For the don't-care set
$D = \Sigma^* b^\omega$ (which has trivial right-congruence) and the 3-state IRC DBA
`fig2A`, the three 2-state DBAs `fig2B`, `fig2C`, `fig2D` are all $D$-minimal for `fig2A`,
have pairwise non-isomorphic transition graphs, and `fig2B` does not have informative
right-congruence. -/
theorem prop_obs_not_unique :
    HasTrivialRightCongruence fig2DontCare ∧
    HasIRC fig2A.toDA (language fig2A) ∧
    DEquiv fig2DontCare (language fig2A) (language fig2B) ∧
    DEquiv fig2DontCare (language fig2A) (language fig2C) ∧
    DEquiv fig2DontCare (language fig2A) (language fig2D) ∧
    IsDMinimalDBA fig2DontCare fig2B ∧
    IsDMinimalDBA fig2DontCare fig2C ∧
    IsDMinimalDBA fig2DontCare fig2D ∧
    IsEmpty (DAIso fig2B.toDA fig2C.toDA) ∧
    IsEmpty (DAIso fig2B.toDA fig2D.toDA) ∧
    IsEmpty (DAIso fig2C.toDA fig2D.toDA) ∧
    ¬ HasIRC fig2B.toDA (language fig2B) := by
  obtain ⟨hAB, hAC, hAD⟩ := fig2_dEquiv_all fig2DontCare le_rfl
  have haD : ωSequence.const Letter3.a ∉ fig2DontCare := by
    rw [mem_fig2DontCare_iff]
    intro h; obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
    have hEq := hN N le_rfl
    cases hEq
  have hcD : ωSequence.const Letter3.c ∉ fig2DontCare := by
    rw [mem_fig2DontCare_iff]
    intro h; obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
    have hEq := hN N le_rfl
    cases hEq
  obtain ⟨hBC, hBD, hCD⟩ := fig2_pairwise_noniso
  exact ⟨fig2DontCare_trivial, fig2A_hasIRC, hAB, hAC, hAD,
    fig2_no_one_state fig2DontCare haD hcD fig2B hAB,
    fig2_no_one_state fig2DontCare haD hcD fig2C hAC,
    fig2_no_one_state fig2DontCare haD hcD fig2D hAD,
    hBC, hBD, hCD, fig2B_not_hasIRC⟩

/-- Remark (`main.tex:493`): the exact same non-uniqueness and non-IRC phenomenon holds for the
Büchi don't-care set $D' = (\Sigma^* b)^\omega \in \mathbb{DB}$. -/
theorem prop_obs_not_unique_infB :
    HasTrivialRightCongruence fig2DontCareInfB ∧
    HasIRC fig2A.toDA (language fig2A) ∧
    DEquiv fig2DontCareInfB (language fig2A) (language fig2B) ∧
    DEquiv fig2DontCareInfB (language fig2A) (language fig2C) ∧
    DEquiv fig2DontCareInfB (language fig2A) (language fig2D) ∧
    IsDMinimalDBA fig2DontCareInfB fig2B ∧
    IsDMinimalDBA fig2DontCareInfB fig2C ∧
    IsDMinimalDBA fig2DontCareInfB fig2D ∧
    ¬ HasIRC fig2B.toDA (language fig2B) := by
  obtain ⟨hAB, hAC, hAD⟩ := fig2_dEquiv_all fig2DontCareInfB fig2DontCare_subset_infB
  have haD : ωSequence.const Letter3.a ∉ fig2DontCareInfB := by
    rw [mem_fig2DontCareInfB_iff]
    intro h; obtain ⟨N, -, hN⟩ := Filter.frequently_atTop.1 h 0
    cases hN
  have hcD : ωSequence.const Letter3.c ∉ fig2DontCareInfB := by
    rw [mem_fig2DontCareInfB_iff]
    intro h; obtain ⟨N, -, hN⟩ := Filter.frequently_atTop.1 h 0
    cases hN
  exact ⟨fig2DontCareInfB_trivial, fig2A_hasIRC, hAB, hAC, hAD,
    fig2_no_one_state fig2DontCareInfB haD hcD fig2B hAB,
    fig2_no_one_state fig2DontCareInfB haD hcD fig2C hAC,
    fig2_no_one_state fig2DontCareInfB haD hcD fig2D hAD,
    fig2B_not_hasIRC⟩

end NonUniqueCounterexample

end Papers.arxiv_2211_08787
