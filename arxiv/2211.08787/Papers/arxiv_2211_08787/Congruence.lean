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

public import Cslib.Computability.Automata.DA.Congr
public import Cslib.Computability.Languages.Congruences.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2211_08787.Defs

/-!
# $D$-Equivalence, $D$-Congruence, and Informative Right-Congruence

Formalizes the don't-care equivalence, canonical right-congruence, $D$-congruence (`def:d-con`),
Proposition `peq`, informative $D$-congruence (`def:inf-d-con`), the classes
$\mathbb{IB}(D), \mathbb{IC}(D), \mathbb{IP}(D), \mathbb{IM}(D)$, and $D$-minimality from
Löding & Stachon (`arXiv:2211.08787`), Sections 2 and 4.

## Main definitions

* `DEquiv`: $D$-equivalence $L_1 \equiv_D L_2$ of $\omega$-languages.
* `dEquivRel`, `canonicalRightCongruence`, `HasTrivialRightCongruence`, `dCongruence`,
  `dCongruenceDA`, `dCongruenceIndex`: $D$-congruence $\sim_{L,D}$ (`def:d-con`) and its
  associated transition system $\mathcal{T}_{L,D}$ (`def:inf-d-con`).
* `HasInformativeDCongruence`, `HasIRC`, `InIB`, `InIC`, `InIP`, `InIM`, `InIB₀`, `InIC₀`, `InIP₀`.
* `IsDMinimalDBA`, `IsDMinimalDCA`, `IsDMinimalDPA`, `IsDMinimalWDBA`, `IsDMinimalDMA`.
* `restrictReachable`, `buchiEquivMap`, `dcaEquivMap`, `dpaEquivMap`.

## Main results

* `dCongruence` (`peq`): when `D` has trivial right-congruence, `dEquivRel L D` is a
  `Language.RightCongruence`.
* `hasInformativeDCongruence_iff`: concrete reachability + equivalence characterization of
  informative $D$-congruence.
* `finite_dCongruence_and_index_le_card`: any $D$-equivalent finite deterministic Muller automaton
  has at least $\mathrm{Ind}(\sim_{L,D})$ states.
* `IsDMinimalDPA.of_informativeDCongruence`, `IsDMinimalWDBA.of_informativeDCongruence`.
-/

public section

namespace Papers.arxiv_2211_08787

open Cslib Cslib.Automata Cslib.Automata.ωAcceptor Filter Set
open scoped Cslib.ωSequence

universe u v w

variable {Symbol : Type v}

/-! ### $D$-Equivalence -/

/-- Two $\omega$-languages are $D$-equivalent (`L₁ ≡_D L₂`) iff they agree outside `D`. -/
def DEquiv (D L₁ L₂ : ωLanguage Symbol) : Prop :=
  ∀ α : ωSequence Symbol, α ∉ D → (α ∈ L₁ ↔ α ∈ L₂)

/-- Characterization of `DEquiv`. -/
theorem dEquiv_iff {D L₁ L₂ : ωLanguage Symbol} :
    DEquiv D L₁ L₂ ↔ ∀ α : ωSequence Symbol, α ∉ D → (α ∈ L₁ ↔ α ∈ L₂) :=
  Iff.rfl

/-- Equivalent set-difference formulation of `DEquiv` (`L₁ \ D = L₂ \ D`). -/
theorem dEquiv_iff_sdiff_eq (D L₁ L₂ : ωLanguage Symbol) :
    DEquiv D L₁ L₂ ↔ (L₁ : Set (ωSequence Symbol)) \ D = (L₂ : Set (ωSequence Symbol)) \ D := by
  constructor
  · intro h
    ext α
    simp only [Set.mem_sdiff, SetLike.mem_coe]
    constructor <;> rintro ⟨h1, h2⟩
    · exact ⟨(h α h2).1 h1, h2⟩
    · exact ⟨(h α h2).2 h1, h2⟩
  · intro h α hα
    have hmem : α ∈ (L₁ : Set (ωSequence Symbol)) \ D ↔ α ∈ (L₂ : Set (ωSequence Symbol)) \ D := by
      rw [h]
    simpa only [Set.mem_sdiff, SetLike.mem_coe, hα, not_false_eq_true, and_true] using hmem

/-- `DEquiv` is reflexive. -/
theorem DEquiv.refl (D L : ωLanguage Symbol) : DEquiv D L L :=
  fun _ _ => Iff.rfl

/-- `DEquiv` is symmetric. -/
theorem DEquiv.symm {D L₁ L₂ : ωLanguage Symbol} (h : DEquiv D L₁ L₂) : DEquiv D L₂ L₁ :=
  fun α hα => (h α hα).symm

/-- `DEquiv` is transitive. -/
theorem DEquiv.trans {D L₁ L₂ L₃ : ωLanguage Symbol}
    (h₁ : DEquiv D L₁ L₂) (h₂ : DEquiv D L₂ L₃) : DEquiv D L₁ L₃ :=
  fun α hα => (h₁ α hα).trans (h₂ α hα)

/-- Complementation preserves `DEquiv`. -/
theorem dEquiv_compl_iff (D L₁ L₂ : ωLanguage Symbol) :
    DEquiv D L₁ᶜ L₂ᶜ ↔ DEquiv D L₁ L₂ := by
  constructor <;> intro h α hα
  · have := h α hα
    simp only [Cslib.ωLanguage.mem_compl] at this
    tauto
  · simp only [Cslib.ωLanguage.mem_compl, h α hα]

/-- $D$-equivalence for `D = ⊥` is ordinary equality of $\omega$-languages. -/
theorem dEquiv_bot_iff (L₁ L₂ : ωLanguage Symbol) :
    DEquiv ⊥ L₁ L₂ ↔ L₁ = L₂ := by
  constructor
  · intro h
    exact Cslib.ωLanguage.mem_ext fun α => h α (Cslib.ωLanguage.notMem_bot α)
  · rintro rfl
    exact DEquiv.refl ⊥ L₁

/-! ### Canonical Right-Congruence and $D$-Congruence -/

/-- Definition `def:d-con` (`main.tex:354-356`): the $D$-equivalence relation $\sim_{L,D}$ on finite
words. Two words `u, v` satisfy $u \sim_{L,D} v$ iff for all $\alpha \in \Sigma^\omega \setminus D$,
$u\alpha \in L \iff v\alpha \in L$. -/
@[expose]
def dEquivRel (L D : ωLanguage Symbol) (u v : List Symbol) : Prop :=
  ∀ α : ωSequence Symbol, α ∉ D → (u ++ω α ∈ L ↔ v ++ω α ∈ L)

/-- Characterization of `dEquivRel`. -/
theorem dEquivRel_iff {L D : ωLanguage Symbol} {u v : List Symbol} :
    dEquivRel L D u v ↔ ∀ α : ωSequence Symbol, α ∉ D → (u ++ω α ∈ L ↔ v ++ω α ∈ L) :=
  Iff.rfl

/-- The canonical right-congruence $\sim_L$ of an $\omega$-language `L` (the case `D = ⊥`). -/
@[expose, instance_reducible]
def canonicalRightCongruence (L : ωLanguage Symbol) : Language.RightCongruence Symbol where
  r u v := ∀ α : ωSequence Symbol, u ++ω α ∈ L ↔ v ++ω α ∈ L
  iseqv :=
    { refl := fun _ _ => Iff.rfl
      symm := fun h α => (h α).symm
      trans := fun h₁ h₂ α => (h₁ α).trans (h₂ α) }
  right_cov := ⟨fun w u v h α => by
    simp only [ωSequence.append_append_ωSequence]
    exact h (w ++ω α)⟩

/-- `dEquivRel L ⊥` coincides with the canonical right-congruence `canonicalRightCongruence L`. -/
theorem dEquivRel_bot_iff (L : ωLanguage Symbol) (u v : List Symbol) :
    dEquivRel L ⊥ u v ↔ (canonicalRightCongruence L).eq.r u v := by
  constructor
  · intro h α; exact h α (Cslib.ωLanguage.notMem_bot α)
  · intro h α _; exact h α

/-- An $\omega$-language `D` has trivial right-congruence iff $\sim_D$ has index $1$ (equivalently,
all finite words are $\sim_D$-equivalent). -/
def HasTrivialRightCongruence (D : ωLanguage Symbol) : Prop :=
  ∀ u v : List Symbol, (canonicalRightCongruence D).eq.r u v

/-- Trivial right-congruence is equivalent to invariance under prepending any finite word. -/
theorem hasTrivialRightCongruence_iff_prefix_invariant (D : ωLanguage Symbol) :
    HasTrivialRightCongruence D ↔ ∀ (w : List Symbol) (α : ωSequence Symbol),
      w ++ω α ∈ D ↔ α ∈ D := by
  constructor
  · intro h w α
    simpa only [ωSequence.nil_append_ωSequence] using h w [] α
  · intro h u v α
    exact (h u α).trans (h v α).symm

/-- Trivial right-congruence is equivalent to
`Nat.card (Quotient (canonicalRightCongruence D).eq) = 1`. -/
theorem hasTrivialRightCongruence_iff_index_one (D : ωLanguage Symbol) :
    HasTrivialRightCongruence D ↔
      Nat.card (Quotient (canonicalRightCongruence D).eq) = 1 := by
  constructor
  · intro h
    have _ : Subsingleton (Quotient (canonicalRightCongruence D).eq) :=
      ⟨fun a b => Quotient.inductionOn₂ a b fun u v => Quotient.sound (h u v)⟩
    have _ : Unique (Quotient (canonicalRightCongruence D).eq) :=
      uniqueOfSubsingleton ⟦[]⟧
    exact Nat.card_unique
  · intro hcard u v
    have hfin : Finite (Quotient (canonicalRightCongruence D).eq) :=
      Nat.finite_of_card_ne_zero (by omega)
    let _ := Fintype.ofFinite (Quotient (canonicalRightCongruence D).eq)
    rw [Nat.card_eq_fintype_card] at hcard
    have _ : Subsingleton (Quotient (canonicalRightCongruence D).eq) :=
      Fintype.card_le_one_iff_subsingleton.1 hcard.le
    exact Quotient.exact (Subsingleton.elim (⟦u⟧ : Quotient (canonicalRightCongruence D).eq) ⟦v⟧)

/-- The empty language $\emptyset$ has trivial right-congruence. -/
theorem hasTrivialRightCongruence_bot :
    HasTrivialRightCongruence (⊥ : ωLanguage Symbol) := by
  intro u v α
  simp [Cslib.ωLanguage.notMem_bot]

/-- **Proposition `peq` (`main.tex:359-364`)**: If `D` has trivial right-congruence, then
`dEquivRel L D` ($\sim_{L,D}$) is a right-congruence on finite words. -/
@[expose, instance_reducible]
def dCongruence (L D : ωLanguage Symbol) (hD : HasTrivialRightCongruence D) :
    Language.RightCongruence Symbol where
  r := dEquivRel L D
  iseqv :=
    { refl := fun _ _ _ => Iff.rfl
      symm := fun h α hα => (h α hα).symm
      trans := fun h₁ h₂ α hα => (h₁ α hα).trans (h₂ α hα) }
  right_cov := ⟨fun w u v h α hα => by
    simp only [ωSequence.append_append_ωSequence]
    have hwα : w ++ω α ∉ D := by
      rw [(hasTrivialRightCongruence_iff_prefix_invariant D).1 hD w α]
      exact hα
    exact h (w ++ω α) hwα⟩

/-- The transition system $\mathcal{T}_{L,D}$ associated with the $D$-congruence $\sim_{L,D}$
(`def:inf-d-con`). -/
@[expose]
def dCongruenceDA (L D : ωLanguage Symbol) (hD : HasTrivialRightCongruence D) :
    DA (Quotient (dCongruence L D hD).eq) Symbol :=
  @Language.RightCongruence.toDA Symbol (dCongruence L D hD)

/-- The index $\mathrm{Ind}(\sim_{L,D})$ of the $D$-congruence. -/
noncomputable def dCongruenceIndex (L D : ωLanguage Symbol)
    (hD : HasTrivialRightCongruence D) : ℕ :=
  Nat.card (Quotient (dCongruence L D hD).eq)

/-- Characterization of `dCongruenceIndex`. -/
theorem dCongruenceIndex_eq (L D : ωLanguage Symbol) (hD : HasTrivialRightCongruence D) :
    dCongruenceIndex L D hD = Nat.card (Quotient (dCongruence L D hD).eq) := by
  rfl

/-- $D$-equivalent languages have identical $D$-congruences when $D$ has trivial
right-congruence. -/
theorem dEquivRel_congr {D L₁ L₂ : ωLanguage Symbol}
    (hD : HasTrivialRightCongruence D) (hL : DEquiv D L₁ L₂) (u v : List Symbol) :
    dEquivRel L₁ D u v ↔ dEquivRel L₂ D u v := by
  have hinv := (hasTrivialRightCongruence_iff_prefix_invariant D).1 hD
  constructor <;> intro h α hα
  · have hu : u ++ω α ∉ D := by rwa [hinv]
    have hv : v ++ω α ∉ D := by rwa [hinv]
    exact (hL _ hu).symm.trans ((h α hα).trans (hL _ hv))
  · have hu : u ++ω α ∉ D := by rwa [hinv]
    have hv : v ++ω α ∉ D := by rwa [hinv]
    exact (hL _ hu).trans ((h α hα).trans (hL _ hv).symm)

/-- Transition systems $\mathcal{T}_{L_1, D}$ and $\mathcal{T}_{L_2, D}$ are isomorphic whenever
$L_1 \equiv_D L_2$ and $D$ has trivial right-congruence. -/
@[expose]
noncomputable def dCongruenceDAIsoOfDEquiv {D L₁ L₂ : ωLanguage Symbol}
    (hD : HasTrivialRightCongruence D) (hL : DEquiv D L₁ L₂) :
    DAIso (dCongruenceDA L₁ D hD) (dCongruenceDA L₂ D hD) where
  toEquiv :=
    { toFun := Quotient.lift (fun u => (⟦u⟧ : Quotient (dCongruence L₂ D hD).eq))
        (fun u v h => Quotient.sound ((dEquivRel_congr hD hL u v).1 h))
      invFun := Quotient.lift (fun u => (⟦u⟧ : Quotient (dCongruence L₁ D hD).eq))
        (fun u v h => Quotient.sound ((dEquivRel_congr hD hL u v).2 h))
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun _ => rfl }
  map_start := rfl
  map_tr q _ := Quotient.inductionOn q fun _ => rfl

/-- Complementing `L` preserves the $D$-congruence relation. -/
theorem dEquivRel_compl (L D : ωLanguage Symbol) (u v : List Symbol) :
    dEquivRel Lᶜ D u v ↔ dEquivRel L D u v := by
  constructor <;> intro h α hα
  · have := h α hα
    simp only [Cslib.ωLanguage.mem_compl] at this
    tauto
  · simp only [Cslib.ωLanguage.mem_compl, h α hα]

/-- Transition systems $\mathcal{T}_{\overline{L}, D}$ and $\mathcal{T}_{L, D}$ are isomorphic. -/
@[expose]
noncomputable def dCongruenceDAIsoCompl (L D : ωLanguage Symbol)
    (hD : HasTrivialRightCongruence D) :
    DAIso (dCongruenceDA Lᶜ D hD) (dCongruenceDA L D hD) where
  toEquiv :=
    { toFun := Quotient.lift (fun u => (⟦u⟧ : Quotient (dCongruence L D hD).eq))
        (fun u v h => Quotient.sound ((dEquivRel_compl L D u v).1 h))
      invFun := Quotient.lift (fun u => (⟦u⟧ : Quotient (dCongruence Lᶜ D hD).eq))
        (fun u v h => Quotient.sound ((dEquivRel_compl L D u v).2 h))
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun _ => rfl }
  map_start := rfl
  map_tr q _ := Quotient.inductionOn q fun _ => rfl

/-- Definition `def:inf-d-con` (`main.tex:365-369`): a deterministic transition system `T` for
language `L` has informative $D$-congruence iff `T` is isomorphic to $\mathcal{T}_{L,D}$. -/
def HasInformativeDCongruence {State : Type u} (D : ωLanguage Symbol)
    (hD : HasTrivialRightCongruence D) (T : DA State Symbol) (L : ωLanguage Symbol) : Prop :=
  Nonempty (DAIso T (dCongruenceDA L D hD))

/-- Characterization of `HasInformativeDCongruence`. -/
theorem hasInformativeDCongruence_iso_iff {State : Type u} {D : ωLanguage Symbol}
    {hD : HasTrivialRightCongruence D} {T : DA State Symbol} {L : ωLanguage Symbol} :
    HasInformativeDCongruence D hD T L ↔ Nonempty (DAIso T (dCongruenceDA L D hD)) :=
  Iff.rfl

/-- Informative right-congruence (IRC): the case `D = ⊥` of informative $D$-congruence. -/
def HasIRC {State : Type u} (T : DA State Symbol) (L : ωLanguage Symbol) : Prop :=
  HasInformativeDCongruence ⊥ hasTrivialRightCongruence_bot T L

/-- Characterization of `HasIRC` in terms of `HasInformativeDCongruence`. -/
theorem hasIRC_iff {State : Type u} {T : DA State Symbol} {L : ωLanguage Symbol} :
    HasIRC T L ↔ HasInformativeDCongruence ⊥ hasTrivialRightCongruence_bot T L :=
  Iff.rfl

/-- `HasIRC` is equivalent to isomorphism with `(canonicalRightCongruence L).toDA`. -/
theorem hasIRC_iff_iso_canonical {State : Type u} (T : DA State Symbol) (L : ωLanguage Symbol) :
    HasIRC T L ↔ Nonempty (DAIso T (@Language.RightCongruence.toDA Symbol
      (canonicalRightCongruence L))) := by
  let e : DAIso (dCongruenceDA L ⊥ hasTrivialRightCongruence_bot)
      (@Language.RightCongruence.toDA Symbol (canonicalRightCongruence L)) :=
    { toEquiv :=
        { toFun := Quotient.lift (fun u => (⟦u⟧ : Quotient (canonicalRightCongruence L).eq))
            (fun u v h => Quotient.sound ((dEquivRel_bot_iff L u v).1 h))
          invFun := Quotient.lift
            (fun u => (⟦u⟧ : Quotient (dCongruence L ⊥ hasTrivialRightCongruence_bot).eq))
            (fun u v h => Quotient.sound ((dEquivRel_bot_iff L u v).2 h))
          left_inv := fun q => Quotient.inductionOn q fun _ => rfl
          right_inv := fun q => Quotient.inductionOn q fun _ => rfl }
      map_start := rfl
      map_tr := fun q _ => Quotient.inductionOn q fun _ => rfl }
  exact ⟨fun ⟨h⟩ => ⟨h.trans e⟩, fun ⟨h⟩ => ⟨h.trans e.symm⟩⟩

/-- Every state of $\mathcal{T}_{L,D}$ is reachable from the initial state. -/
theorem allReachable_dCongruenceDA (L D : ωLanguage Symbol)
    (hD : HasTrivialRightCongruence D) :
    AllReachable (dCongruenceDA L D hD) := by
  rw [allReachable_iff]
  intro q
  rw [reachableFrom_iff]
  refine Quotient.inductionOn q fun u => ⟨u, ?_⟩
  exact @DA.congr_mtr_eq Symbol (dCongruence L D hD) u

/-- A transition system isomorphic to an all-reachable transition system is all-reachable. -/
theorem allReachable_of_iso {State : Type u} {State' : Type w}
    {T₁ : DA State Symbol} {T₂ : DA State' Symbol}
    (e : DAIso T₁ T₂) (h₂ : AllReachable T₂) : AllReachable T₁ := by
  rw [allReachable_iff]
  intro q
  rw [reachableFrom_iff]
  obtain ⟨w, hw⟩ := h₂.exists_word (e.toEquiv q)
  refine ⟨w, e.toEquiv.injective ?_⟩
  rw [e.map_mtr, e.map_start, hw]

/-- Concrete characterization of informative $D$-congruence: all states are reachable and two words
reach the same state iff they are $\sim_{L,D}$-equivalent. -/
theorem hasInformativeDCongruence_iff {State : Type u} (D : ωLanguage Symbol)
    (hD : HasTrivialRightCongruence D) (T : DA State Symbol) (L : ωLanguage Symbol) :
    HasInformativeDCongruence D hD T L ↔
      AllReachable T ∧ ∀ u v : List Symbol, T.mtr T.start u = T.mtr T.start v ↔
        dEquivRel L D u v := by
  constructor
  · rintro ⟨e⟩
    refine ⟨allReachable_of_iso e (allReachable_dCongruenceDA L D hD), fun u v => ?_⟩
    have hmap : ∀ w : List Symbol,
        e.toEquiv (T.mtr T.start w) = (⟦w⟧ : Quotient (dCongruence L D hD).eq) := fun w => by
      rw [e.map_mtr, e.map_start]
      exact @DA.congr_mtr_eq Symbol (dCongruence L D hD) w
    rw [← e.toEquiv.injective.eq_iff, hmap u, hmap v, Quotient.eq]
    rfl
  · rintro ⟨hreach, hiff⟩
    let toF : Quotient (dCongruence L D hD).eq → State :=
      Quotient.lift (fun u => T.mtr T.start u) (fun u v h => (hiff u v).2 h)
    have hbij : Function.Bijective toF := by
      constructor
      · intro a b hab
        refine Quotient.inductionOn₂ a b (fun u v huv => ?_) hab
        exact Quotient.sound ((hiff u v).1 huv)
      · intro q
        obtain ⟨u, rfl⟩ := hreach.exists_word q
        exact ⟨⟦u⟧, rfl⟩
    let isoBack : DAIso (dCongruenceDA L D hD) T :=
      DAIso.ofBijective
        { toFun := toF
          map_start := rfl
          map_tr := fun q a => Quotient.inductionOn q fun u => by
            change T.mtr T.start (u ++ [a]) = T.tr (T.mtr T.start u) a
            exact FLTS.mtr_concat_eq }
        hbij
    exact ⟨isoBack.symm⟩

/-- In any deterministic Muller automaton (hence DBA, DCA, DPA) accepting a language `D`-equivalent
to `L`, words reaching the same state are `~_{L,D}`-equivalent. -/
theorem mtr_eq_imp_dEquivRel {State : Type u} {D L : ωLanguage Symbol}
    (hD : HasTrivialRightCongruence D) (A : DA.Muller State Symbol)
    (hAL : DEquiv D (language A) L) {u v : List Symbol}
    (huv : A.mtr A.start u = A.mtr A.start v) :
    dEquivRel L D u v := by
  have hinv := (hasTrivialRightCongruence_iff_prefix_invariant D).1 hD
  intro α hα
  have hu : u ++ω α ∉ D := by rwa [hinv]
  have hv : v ++ω α ∉ D := by rwa [hinv]
  rw [← hAL _ hu, ← hAL _ hv]
  change (A.run (u ++ω α)).infOcc ∈ A.accept ↔ (A.run (v ++ω α)).infOcc ∈ A.accept
  rw [da_infOcc_run_append_eq_of_mtr_eq huv α]

/-- Any finite deterministic Muller automaton `D`-equivalent to `L` has a canonical surjective
homomorphism from its reachable states onto $\mathcal{T}_{L,D}$, so $\mathcal{T}_{L,D}$ is finite
and `dCongruenceIndex L D hD ≤ Fintype.card State`. -/
theorem finite_dCongruence_and_index_le_card {State : Type u} [Fintype State]
    {D L : ωLanguage Symbol} (hD : HasTrivialRightCongruence D)
    (A : DA.Muller State Symbol) (hAL : DEquiv D (language A) L) :
    Finite (Quotient (dCongruence L D hD).eq) ∧ dCongruenceIndex L D hD ≤ Fintype.card State := by
  classical
  let f : Quotient (dCongruence L D hD).eq → State := fun q =>
    A.mtr A.start (Quotient.out q)
  have hfinj : Function.Injective f := by
    intro q₁ q₂ hq
    have hrel : dEquivRel L D (Quotient.out q₁) (Quotient.out q₂) :=
      mtr_eq_imp_dEquivRel hD A hAL hq
    have : (⟦Quotient.out q₁⟧ : Quotient (dCongruence L D hD).eq) = ⟦Quotient.out q₂⟧ :=
      Quotient.sound hrel
    simpa only [Quotient.out_eq] using this
  have hfin : Finite (Quotient (dCongruence L D hD).eq) := Finite.of_injective f hfinj
  refine ⟨hfin, ?_⟩
  rw [dCongruenceIndex, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective f hfinj

/-- If `A` has all states reachable and `L(A) ≡_D L`, there is a canonical surjective homomorphism
from `A.toDA` onto $\mathcal{T}_{L,D}$. -/
noncomputable def mullerToDCongruenceHom {State : Type u}
    {D L : ωLanguage Symbol} (hD : HasTrivialRightCongruence D)
    (A : DA.Muller State Symbol) (hAL : DEquiv D (language A) L)
    (hreach : AllReachable A.toDA) :
    DAHom A.toDA (dCongruenceDA L D hD) where
  toFun q := ⟦(hreach.exists_word q).choose⟧
  map_start := by
    apply Quotient.sound
    exact mtr_eq_imp_dEquivRel hD A hAL (hreach.exists_word A.start).choose_spec
  map_tr q a := by
    apply Quotient.sound
    apply mtr_eq_imp_dEquivRel hD A hAL
    rw [(hreach.exists_word (A.tr q a)).choose_spec, FLTS.mtr_concat_eq,
      (hreach.exists_word q).choose_spec]

/-- The canonical homomorphism from a reachable `DA.Muller` onto $\mathcal{T}_{L,D}$ is
surjective. -/
theorem mullerToDCongruenceHom_surjective {State : Type u}
    {D L : ωLanguage Symbol} (hD : HasTrivialRightCongruence D)
    (A : DA.Muller State Symbol) (hAL : DEquiv D (language A) L)
    (hreach : AllReachable A.toDA) :
    Function.Surjective (mullerToDCongruenceHom hD A hAL hreach) := by
  intro q
  refine Quotient.inductionOn q fun u => ⟨A.mtr A.start u, ?_⟩
  change (⟦(hreach.exists_word (A.mtr A.start u)).choose⟧ :
    Quotient (dCongruence L D hD).eq) = ⟦u⟧
  apply Quotient.sound
  exact mtr_eq_imp_dEquivRel hD A hAL (hreach.exists_word (A.mtr A.start u)).choose_spec

/-- Restrict a transition system `T` to its reachable states. -/
@[expose]
def restrictReachable {State : Type u} (T : DA State Symbol) :
    DA { q : State // ReachableFrom T T.start q } Symbol where
  tr q a := ⟨T.tr q.1 a, reachableFrom_trans q.2 (reachableFrom_tr T q.1 a)⟩
  start := ⟨T.start, reachableFrom_refl T T.start⟩

/-- Inclusion homomorphism from `restrictReachable T` into `T`. -/
@[expose]
def restrictReachableHom {State : Type u} (T : DA State Symbol) :
    DAHom (restrictReachable T) T where
  toFun := Subtype.val
  map_start := rfl
  map_tr _ _ := rfl

/-- All states of `restrictReachable T` are reachable. -/
theorem allReachable_restrictReachable {State : Type u} (T : DA State Symbol) :
    AllReachable (restrictReachable T) := by
  rw [allReachable_iff]
  rintro ⟨q, hq⟩
  rw [reachableFrom_iff] at hq ⊢
  obtain ⟨w, hw⟩ := hq
  refine ⟨w, Subtype.ext ?_⟩
  have h := (restrictReachableHom T).map_mtr (restrictReachable T).start w
  change (((restrictReachable T).mtr (restrictReachable T).start w).1) = q
  have hval : (restrictReachableHom T) ((restrictReachable T).mtr (restrictReachable T).start w) =
      ((restrictReachable T).mtr (restrictReachable T).start w).1 := rfl
  rw [← hval, h, (restrictReachableHom T).apply_start, hw]

/-! ### Classes $\mathbb{IB}(D), \mathbb{IC}(D), \mathbb{IP}(D), \mathbb{IM}(D)$ and
$D$-Minimality -/

/-- The class $\mathbb{IB}(D)$ of $\omega$-languages recognizable up to `D` by a finite DBA with
informative $D$-congruence (`def:inf-d-con`). -/
def InIB (D : ωLanguage Symbol) (hD : HasTrivialRightCongruence D)
    (L : ωLanguage Symbol) : Prop :=
  ∃ (n : ℕ) (A : DA.Buchi (Fin n) Symbol),
    DEquiv D (language A) L ∧ HasInformativeDCongruence D hD A.toDA (language A)

/-- Characterization of `InIB`. -/
theorem inIB_iff {D : ωLanguage Symbol} {hD : HasTrivialRightCongruence D}
    {L : ωLanguage Symbol} :
    InIB D hD L ↔ ∃ (n : ℕ) (A : DA.Buchi (Fin n) Symbol),
      DEquiv D (language A) L ∧ HasInformativeDCongruence D hD A.toDA (language A) :=
  Iff.rfl

/-- The class $\mathbb{IC}(D)$ of $\omega$-languages recognizable up to `D` by a finite DCA with
informative $D$-congruence (`def:inf-d-con`). -/
def InIC (D : ωLanguage Symbol) (hD : HasTrivialRightCongruence D)
    (L : ωLanguage Symbol) : Prop :=
  ∃ (n : ℕ) (A : DCA (Fin n) Symbol),
    DEquiv D (language A) L ∧ HasInformativeDCongruence D hD A.toDA (language A)

/-- Characterization of `InIC`. -/
theorem inIC_iff {D : ωLanguage Symbol} {hD : HasTrivialRightCongruence D}
    {L : ωLanguage Symbol} :
    InIC D hD L ↔ ∃ (n : ℕ) (A : DCA (Fin n) Symbol),
      DEquiv D (language A) L ∧ HasInformativeDCongruence D hD A.toDA (language A) :=
  Iff.rfl

/-- The class $\mathbb{IP}(D)$ of $\omega$-languages recognizable up to `D` by a finite DPA with
informative $D$-congruence (`def:inf-d-con`). -/
def InIP (D : ωLanguage Symbol) (hD : HasTrivialRightCongruence D)
    (L : ωLanguage Symbol) : Prop :=
  ∃ (n : ℕ) (A : DPA (Fin n) Symbol),
    DEquiv D (language A) L ∧ HasInformativeDCongruence D hD A.toDA (language A)

/-- Characterization of `InIP`. -/
theorem inIP_iff {D : ωLanguage Symbol} {hD : HasTrivialRightCongruence D}
    {L : ωLanguage Symbol} :
    InIP D hD L ↔ ∃ (n : ℕ) (A : DPA (Fin n) Symbol),
      DEquiv D (language A) L ∧ HasInformativeDCongruence D hD A.toDA (language A) :=
  Iff.rfl

/-- The class $\mathbb{IM}(D)$ of $\omega$-languages recognizable up to `D` by a finite DMA with
informative $D$-congruence (`def:inf-d-con`). -/
def InIM (D : ωLanguage Symbol) (hD : HasTrivialRightCongruence D)
    (L : ωLanguage Symbol) : Prop :=
  ∃ (n : ℕ) (A : DA.Muller (Fin n) Symbol),
    DEquiv D (language A) L ∧ HasInformativeDCongruence D hD A.toDA (language A)

/-- Characterization of `InIM`. -/
theorem inIM_iff {D : ωLanguage Symbol} {hD : HasTrivialRightCongruence D}
    {L : ωLanguage Symbol} :
    InIM D hD L ↔ ∃ (n : ℕ) (A : DA.Muller (Fin n) Symbol),
      DEquiv D (language A) L ∧ HasInformativeDCongruence D hD A.toDA (language A) :=
  Iff.rfl

/-- The class $\mathbb{IB}$ of languages with an IRC DBA (`D = ⊥`). -/
def InIB₀ (L : ωLanguage Symbol) : Prop :=
  InIB ⊥ hasTrivialRightCongruence_bot L

/-- Characterization of `InIB₀`. -/
theorem inIB₀_iff {L : ωLanguage Symbol} :
    InIB₀ L ↔ InIB ⊥ hasTrivialRightCongruence_bot L :=
  Iff.rfl

/-- The class $\mathbb{IC}$ of languages with an IRC DCA (`D = ⊥`). -/
def InIC₀ (L : ωLanguage Symbol) : Prop :=
  InIC ⊥ hasTrivialRightCongruence_bot L

/-- Characterization of `InIC₀`. -/
theorem inIC₀_iff {L : ωLanguage Symbol} :
    InIC₀ L ↔ InIC ⊥ hasTrivialRightCongruence_bot L :=
  Iff.rfl

/-- The class $\mathbb{IP}$ of languages with an IRC DPA (`D = ⊥`). -/
def InIP₀ (L : ωLanguage Symbol) : Prop :=
  InIP ⊥ hasTrivialRightCongruence_bot L

/-- Characterization of `InIP₀`. -/
theorem inIP₀_iff {L : ωLanguage Symbol} :
    InIP₀ L ↔ InIP ⊥ hasTrivialRightCongruence_bot L :=
  Iff.rfl

/-- A finite DBA `A` is $D$-minimal iff no $D$-equivalent DBA has strictly fewer states. -/
def IsDMinimalDBA {State : Type u} [Fintype State]
    (D : ωLanguage Symbol) (A : DA.Buchi State Symbol) : Prop :=
  ∀ (n : ℕ), n < Fintype.card State → ∀ (B : DA.Buchi (Fin n) Symbol),
    ¬ DEquiv D (language A) (language B)

/-- Characterization of `IsDMinimalDBA`. -/
theorem isDMinimalDBA_iff {State : Type u} [Fintype State]
    {D : ωLanguage Symbol} {A : DA.Buchi State Symbol} :
    IsDMinimalDBA D A ↔ ∀ (n : ℕ), n < Fintype.card State → ∀ (B : DA.Buchi (Fin n) Symbol),
      ¬ DEquiv D (language A) (language B) :=
  Iff.rfl

/-- A finite DCA `A` is $D$-minimal iff no $D$-equivalent DCA has strictly fewer states. -/
def IsDMinimalDCA {State : Type u} [Fintype State]
    (D : ωLanguage Symbol) (A : DCA State Symbol) : Prop :=
  ∀ (n : ℕ), n < Fintype.card State → ∀ (B : DCA (Fin n) Symbol),
    ¬ DEquiv D (language A) (language B)

/-- Characterization of `IsDMinimalDCA`. -/
theorem isDMinimalDCA_iff {State : Type u} [Fintype State]
    {D : ωLanguage Symbol} {A : DCA State Symbol} :
    IsDMinimalDCA D A ↔ ∀ (n : ℕ), n < Fintype.card State → ∀ (B : DCA (Fin n) Symbol),
      ¬ DEquiv D (language A) (language B) :=
  Iff.rfl

/-- A finite DPA `A` is $D$-minimal iff no $D$-equivalent DPA has strictly fewer states. -/
def IsDMinimalDPA {State : Type u} [Fintype State]
    (D : ωLanguage Symbol) (A : DPA State Symbol) : Prop :=
  ∀ (n : ℕ), n < Fintype.card State → ∀ (B : DPA (Fin n) Symbol),
    ¬ DEquiv D (language A) (language B)

/-- Characterization of `IsDMinimalDPA`. -/
theorem isDMinimalDPA_iff {State : Type u} [Fintype State]
    {D : ωLanguage Symbol} {A : DPA State Symbol} :
    IsDMinimalDPA D A ↔ ∀ (n : ℕ), n < Fintype.card State → ∀ (B : DPA (Fin n) Symbol),
      ¬ DEquiv D (language A) (language B) :=
  Iff.rfl

/-- A finite WDBA `A` is $D$-minimal iff `IsWeak A` and no $D$-equivalent WDBA has strictly fewer
states. -/
def IsDMinimalWDBA {State : Type u} [Fintype State]
    (D : ωLanguage Symbol) (A : DA.Buchi State Symbol) : Prop :=
  IsWeak A ∧ ∀ (n : ℕ), n < Fintype.card State → ∀ (B : DA.Buchi (Fin n) Symbol),
    IsWeak B → ¬ DEquiv D (language A) (language B)

/-- Characterization of `IsDMinimalWDBA`. -/
theorem isDMinimalWDBA_iff {State : Type u} [Fintype State]
    {D : ωLanguage Symbol} {A : DA.Buchi State Symbol} :
    IsDMinimalWDBA D A ↔
      IsWeak A ∧ ∀ (n : ℕ), n < Fintype.card State → ∀ (B : DA.Buchi (Fin n) Symbol),
        IsWeak B → ¬ DEquiv D (language A) (language B) :=
  Iff.rfl

/-- A finite DMA `A` is $D$-minimal iff no $D$-equivalent DMA has strictly fewer states. -/
def IsDMinimalDMA {State : Type u} [Fintype State]
    (D : ωLanguage Symbol) (A : DA.Muller State Symbol) : Prop :=
  ∀ (n : ℕ), n < Fintype.card State → ∀ (B : DA.Muller (Fin n) Symbol),
    ¬ DEquiv D (language A) (language B)

/-- Transport a `DA.Buchi` along a state equivalence, preserving language and weakness. -/
@[expose]
def buchiEquivMap {State : Type u} {State' : Type w}
    (A : DA.Buchi State Symbol) (e : State ≃ State') : DA.Buchi State' Symbol where
  toDA := daEquivMap A.toDA e
  accept := e.symm ⁻¹' A.accept

/-- Transport a `DCA` along a state equivalence. -/
@[expose]
def dcaEquivMap {State : Type u} {State' : Type w}
    (A : DCA State Symbol) (e : State ≃ State') : DCA State' Symbol where
  toDA := daEquivMap A.toDA e
  accept := e.symm ⁻¹' A.accept

/-- Transport a `DPA` along a state equivalence. -/
@[expose]
def dpaEquivMap {State : Type u} {State' : Type w}
    (A : DPA State Symbol) (e : State ≃ State') : DPA State' Symbol where
  toDA := daEquivMap A.toDA e
  prio q := A.prio (e.symm q)

/-- Transporting a `DA.Buchi` along a state equivalence preserves its language. -/
theorem language_buchiEquivMap {State : Type u} {State' : Type w}
    (A : DA.Buchi State Symbol) (e : State ≃ State') :
    language (buchiEquivMap A e) = language A := by
  apply Cslib.ωLanguage.mem_ext
  intro xs
  have hrun : (daEquivMap A.toDA e).run xs = (A.run xs).map e :=
    ((daEquivMapIso A.toDA e).toHom.map_run xs).symm
  change (∃ᶠ k in atTop, (daEquivMap A.toDA e).run xs k ∈ e.symm ⁻¹' A.accept) ↔
    (∃ᶠ k in atTop, A.run xs k ∈ A.accept)
  simp [hrun]

/-- Transporting a `DA.Buchi` along a state equivalence preserves weakness. -/
theorem isWeak_buchiEquivMap {State : Type u} {State' : Type w}
    (A : DA.Buchi State Symbol) (e : State ≃ State') (hW : IsWeak A) :
    IsWeak (buchiEquivMap A e) := by
  rw [isWeak_iff] at hW ⊢
  intro p q hpq
  rw [stronglyConnected_iff, reachableFrom_iff, reachableFrom_iff] at hpq
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hpq
  have h1 : A.toDA.mtr (e.symm p) u = e.symm q := by
    apply e.injective
    rw [e.apply_symm_apply]
    have hm := (daEquivMapIso A.toDA e).map_mtr (e.symm p) u
    simp only [daEquivMapIso_toEquiv, Equiv.apply_symm_apply] at hm
    exact hm.trans hu
  have h2 : A.toDA.mtr (e.symm q) v = e.symm p := by
    apply e.injective
    rw [e.apply_symm_apply]
    have hm := (daEquivMapIso A.toDA e).map_mtr (e.symm q) v
    simp only [daEquivMapIso_toEquiv, Equiv.apply_symm_apply] at hm
    exact hm.trans hv
  exact hW (e.symm p) (e.symm q)
    (stronglyConnected_iff.2 ⟨reachableFrom_iff.2 ⟨u, h1⟩, reachableFrom_iff.2 ⟨v, h2⟩⟩)

/-- Transporting a `DCA` along a state equivalence preserves its language. -/
theorem language_dcaEquivMap {State : Type u} {State' : Type w} [Finite State]
    (A : DCA State Symbol) (e : State ≃ State') :
    language (dcaEquivMap A e) = language A := by
  apply Cslib.ωLanguage.mem_ext
  intro xs
  rw [DCA.mem_language_iff, DCA.mem_language_iff]
  have hinf : ((daEquivMap A.toDA e).run xs).infOcc = e '' (A.run xs).infOcc :=
    (daEquivMapIso A.toDA e).toHom.infOcc_run_eq xs
  change ((daEquivMap A.toDA e).run xs).infOcc ⊆ e.symm ⁻¹' A.accept ↔ _
  rw [hinf]
  constructor
  · intro h q hq
    have := h (Set.mem_image_of_mem e hq)
    simpa using this
  · rintro h _ ⟨q, hq, rfl⟩
    simpa using h hq

/-- Transporting a `DPA` along a state equivalence preserves its language. -/
theorem language_dpaEquivMap {State : Type u} {State' : Type w} [Finite State]
    (A : DPA State Symbol) (e : State ≃ State') :
    language (dpaEquivMap A e) = language A := by
  apply Cslib.ωLanguage.mem_ext
  intro xs
  rw [DPA.mem_language_iff, DPA.mem_language_iff]
  have hinf : ((daEquivMap A.toDA e).run xs).infOcc = e '' (A.run xs).infOcc :=
    (daEquivMapIso A.toDA e).toHom.infOcc_run_eq xs
  change (∃ m, Even m ∧
    (∃ q ∈ ((daEquivMap A.toDA e).run xs).infOcc, A.prio (e.symm q) = m) ∧
    (∀ q ∈ ((daEquivMap A.toDA e).run xs).infOcc, A.prio (e.symm q) ≤ m)) ↔ _
  rw [hinf]
  constructor
  · rintro ⟨m, hm, ⟨_, ⟨q, hq, rfl⟩, hqm⟩, hle⟩
    refine ⟨m, hm, ⟨q, hq, by simpa using hqm⟩, fun p hp => ?_⟩
    simpa using hle (e p) (Set.mem_image_of_mem e hp)
  · rintro ⟨m, hm, ⟨q, hq, hqm⟩, hle⟩
    refine ⟨m, hm, ⟨e q, Set.mem_image_of_mem e hq, by simpa using hqm⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    simpa using hle p hp

/-- Any finite `DPA` with informative $D$-congruence is $D$-minimal. -/
theorem IsDMinimalDPA.of_informativeDCongruence {State : Type u} [Fintype State]
    {D : ωLanguage Symbol} (hD : HasTrivialRightCongruence D)
    (A : DPA State Symbol) (hinf : HasInformativeDCongruence D hD A.toDA (language A)) :
    IsDMinimalDPA D A := by
  intro n hn B hAB
  obtain ⟨e⟩ := hinf
  have hcardA : Fintype.card State = dCongruenceIndex (language A) D hD := by
    rw [dCongruenceIndex, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr e.toEquiv
  have hle := (finite_dCongruence_and_index_le_card hD (dpaToMuller B)
    (by simpa [language_dpaToMuller] using hAB.symm)).2
  rw [Fintype.card_fin] at hle
  omega

/-- Any finite `WDBA` with informative $D$-congruence is $D$-minimal. -/
theorem IsDMinimalWDBA.of_informativeDCongruence {State : Type u} [Fintype State]
    {D : ωLanguage Symbol} (hD : HasTrivialRightCongruence D)
    (A : DA.Buchi State Symbol) (hW : IsWeak A)
    (hinf : HasInformativeDCongruence D hD A.toDA (language A)) :
    IsDMinimalWDBA D A := by
  refine ⟨hW, fun n hn B _ hAB => ?_⟩
  obtain ⟨e⟩ := hinf
  have hcardA : Fintype.card State = dCongruenceIndex (language A) D hD := by
    rw [dCongruenceIndex, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr e.toEquiv
  have hle := (finite_dCongruence_and_index_le_card hD (dbaToMuller B)
    (by simpa [language_dbaToMuller] using hAB.symm)).2
  rw [Fintype.card_fin] at hle
  omega

/-- A `D`-minimal `DPA` has the minimal number of states among all finite-state `D`-equivalent
`DPA`s in any universe. -/
theorem IsDMinimalDPA.card_le {State : Type u} {State' : Type w}
    [Fintype State] [Fintype State'] {D : ωLanguage Symbol}
    {A : DPA State Symbol} (hmin : IsDMinimalDPA D A)
    {B : DPA State' Symbol} (hAB : DEquiv D (language A) (language B)) :
    Fintype.card State ≤ Fintype.card State' := by
  by_contra hlt
  push Not at hlt
  let B' := dpaEquivMap B (Fintype.equivFin State')
  have hB' : language B' = language B := language_dpaEquivMap B _
  exact hmin (Fintype.card State') hlt B' (by rwa [hB'])

/-- A `D`-minimal `WDBA` has the minimal number of states among all finite-state `D`-equivalent
`WDBA`s in any universe. -/
theorem IsDMinimalWDBA.card_le {State : Type u} {State' : Type w}
    [Fintype State] [Fintype State'] {D : ωLanguage Symbol}
    {A : DA.Buchi State Symbol} (hmin : IsDMinimalWDBA D A)
    {B : DA.Buchi State' Symbol} (hBW : IsWeak B)
    (hAB : DEquiv D (language A) (language B)) :
    Fintype.card State ≤ Fintype.card State' := by
  by_contra hlt
  push Not at hlt
  let B' := buchiEquivMap B (Fintype.equivFin State')
  exact hmin.2 (Fintype.card State') hlt B' (isWeak_buchiEquivMap B _ hBW)
    (by rwa [language_buchiEquivMap])

end Papers.arxiv_2211_08787
