module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, Pietro Vigiani, "Relevant
   Reasoners in a Classical World", arXiv:2206.03109 (v1), https://arxiv.org/abs/2206.03109.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03109.RelevantCompleteness
public import Papers.arxiv_2206_03109.ClassicalEpistemicTheories

/-!
# Canonical `CL`-Models and Modular Completeness of Classical Epistemic Logics

Canonical `W`-frames and `W`-models for classical epistemic extensions `CL` of bimodal relevant
logics `L`, exact identification of the induced `L`-frame `(canonicalCLFrame C).toLFrame` with
`canonicalLFrame C`, canonicity of the C-variants of the modular frame conditions, the canonical
`CL`-model Truth Lemma, modular soundness and completeness (`Th(CL) = CL`), sharpness of boundary
clauses and double negation, closure under implicational regularity `(IR)` in `(□K)` extensions,
and concrete intended-domain instantiations over `Pr = ℕ`.

## Main declarations

- `Papers.arxiv_2206_03109.canonicalBoundedFrame`,
  `Papers.arxiv_2206_03109.canonicalCLWorlds`,
  `Papers.arxiv_2206_03109.canonicalCLFrame`,
  `Papers.arxiv_2206_03109.canonicalCLModel`: canonical bounded frame, designated world set,
  canonical `W`-frame, and canonical `W`-model for `HilbertCL C`.
- `Papers.arxiv_2206_03109.exists_world_canonicalQL_iff`,
  `Papers.arxiv_2206_03109.canonicalCLFrame_toLFrame`: characterization of `Q_L(W^CL)` as
  `{ t | theoremsL C ⊆ t.carrier }` and `(canonicalCLFrame C).toLFrame = canonicalLFrame C`.
- `Papers.arxiv_2206_03109.canonicalCLFrame_not_world_le_of_R`,
  `Papers.arxiv_2206_03109.canonicalCLFrame_not_le_star_of_R`: canonical witnesses requiring the
  explicit `⊥` and `⊤` disjuncts in `BoundedFrame.IsPossibleWorld`.
- `Papers.arxiv_2206_03109.canonicalCLFrame_satisfiesCond_of_ne_condRd`,
  `Papers.arxiv_2206_03109.canonicalCLFrame_satisfiesCond_condRd`,
  `Papers.arxiv_2206_03109.canonicalCLFrame_satisfiesConds`: canonicity of the C-variants of `C`
  on `canonicalCLFrame C`.
- `Papers.arxiv_2206_03109.canonicalCLModel_satisfies_iff`,
  `Papers.arxiv_2206_03109.hilbertCL_of_validCL`,
  `Papers.arxiv_2206_03109.hilbertCL_iff_validCL`,
  `Papers.arxiv_2206_03109.theoremsCL_eq_validCL_set`: Truth Lemma and modular completeness of
  `HilbertCL C` over `W`-models when `.condRd ∈ C → .condDN ∈ C`, specialized to `BM.C`, `DW.C`,
  `TW.C`, `T.C` (with `DN`), `E.C`, `R.C`, and `RM.C`.
- `Papers.arxiv_2206_03109.completeness_CL_counterexample_condRd_without_condDN`,
  `Papers.arxiv_2206_03109.completeness_L_counterexample_tC`,
  `Papers.arxiv_2206_03109.completeness_CL_counterexample_tC`: counterexamples for `(Rd)` and
  `Condition.tC` in the absence of double negation `(DN)`.
- `Papers.arxiv_2206_03109.Formula.impList1`,
  `Papers.arxiv_2206_03109.hilbertL_implicational_regularity_of_condBoxK`: right-nested
  implication and closure under implicational regularity `(IR)` when `.condBoxK ∈ C`.

## Source correspondence

Corresponds to Section 2 (`main.tex:245–250`), Section 3 (`main.tex:264–267`), Section 4
(`main.tex:342`), and Section 5 (`main.tex:477–572`) of `arXiv:2206.03109v1`:
- Footnote 2 (`main.tex:265–267`, `(IR)`): `Formula.impList1`,
  `hilbertL_implicational_regularity_of_condBoxK`.
- Definition 5.7 (`main.tex:477–489`): `canonicalBoundedFrame`, `canonicalCLWorlds`,
  `canonicalCLFrame`, `canonicalCLModel`.
- Section 4 remark (`main.tex:342`) & Footnote 6 (`main.tex:503`):
  `canonicalCLFrame_not_world_le_of_R`, `canonicalCLFrame_not_le_star_of_R`.
- Lemma 5.8 (`main.tex:495–558`): `isPossibleWorld_of_mem_canonicalCLWorlds`,
  `exists_world_canonicalQL_iff`, `canonicalCLFrame_toLFrame`,
  `canonicalCLFrame_satisfiesCond_of_ne_condRd`, `canonicalCLFrame_satisfiesCond_condRd`,
  `canonicalCLFrame_satisfiesConds`.
- Lemma 5.9 (`main.tex:560–565`): `canonicalCLModel_satisfies_iff`,
  `hilbertCL_iff_canonicalCLModel_valid`.
- Theorem 2.8 (`main.tex:245–250`) & Theorem 5.10 (`main.tex:567–572`):
  `validL_set_eq_theoremsL`, `hilbertCL_of_validCL`, `hilbertCL_iff_validCL`,
  `theoremsCL_eq_validCL_set`, and named-system specializations.
-/

public section

namespace Papers.arxiv_2206_03109

universe u

/-! ### Canonical `CL`-Worlds, Canonical `CL`-Frame, and Canonical `CL`-Model -/

section CanonicalCLConstruction

variable {Pr : Type u} [Infinite Pr]

/-- Canonical bounded Routley–Meyer frame over `CanonicalLState Pr C` with `⊥ = ∅` and
`⊤ = Set.univ`. -/
def canonicalBoundedFrame (C : Set Condition) : BoundedFrame (CanonicalLState Pr C) where
  toFrame := canonicalFrame C
  star_top := by rw [canonicalFrame_star]; exact canonicalStar_top C
  star_bot := by rw [canonicalFrame_star]; exact canonicalStar_bot C
  Q_bot_bot := by
    change (canonicalFrame C).Q ⊥ ⊥; rw [canonicalFrame_Q]; exact canonicalQ_bot_left ⊥
  QL_bot_bot := by
    change (canonicalFrame C).QL ⊥ ⊥; rw [canonicalFrame_QL]; exact canonicalQL_bot_left ⊥
  Q_top_eq := by
    intro s hs; change (canonicalFrame C).Q ⊤ s at hs; rw [canonicalFrame_Q] at hs
    exact canonicalQ_top_eq hs
  QL_top_eq := by
    intro s hs; change (canonicalFrame C).QL ⊤ s at hs; rw [canonicalFrame_QL] at hs
    exact canonicalQL_top_eq hs
  R_bot_top_bot := by
    change (canonicalFrame C).R ⊥ ⊤ ⊥; rw [canonicalFrame_R]; exact canonicalR_bot_left ⊤ ⊥
  R_top_eq := by
    intro s t hr; change (canonicalFrame C).R ⊤ s t at hr; rw [canonicalFrame_R] at hr
    exact canonicalR_top_eq hr

/-- Underlying `Frame` projection of `canonicalBoundedFrame`. -/
@[simp, grind =] lemma canonicalBoundedFrame_toFrame (C : Set Condition) :
    (canonicalBoundedFrame (Pr := Pr) C).toFrame = canonicalFrame C := by rfl

/-- Ternary relation projection of `canonicalBoundedFrame`. -/
lemma canonicalBoundedFrame_R (C : Set Condition) :
    (canonicalBoundedFrame (Pr := Pr) C).R = canonicalR := by
  exact canonicalFrame_R C

/-- Routley star projection of `canonicalBoundedFrame`. -/
lemma canonicalBoundedFrame_star (C : Set Condition) :
    (canonicalBoundedFrame (Pr := Pr) C).star = canonicalStar := by
  exact canonicalFrame_star C

/-- Epistemic accessibility projection of `canonicalBoundedFrame`. -/
lemma canonicalBoundedFrame_Q (C : Set Condition) :
    (canonicalBoundedFrame (Pr := Pr) C).Q = canonicalQ := by
  exact canonicalFrame_Q C

/-- Auxiliary accessibility projection of `canonicalBoundedFrame`. -/
lemma canonicalBoundedFrame_QL (C : Set Condition) :
    (canonicalBoundedFrame (Pr := Pr) C).QL = canonicalQL := by
  exact canonicalFrame_QL C

/-- Designated set `W^CL` of canonical possible worlds: prime `L`-states whose carrier is a
non-empty proper prime `CL`-theory. -/
def canonicalCLWorlds (C : Set Condition) : Set (CanonicalLState Pr C) :=
  { w | w.carrier.Nonempty ∧ IsProperTheory w.carrier ∧ IsPrimeTheoryCL C w.carrier }

/-- Definitional unfolding of `canonicalCLWorlds`. -/
lemma canonicalCLWorlds_def (C : Set Condition) :
    canonicalCLWorlds (Pr := Pr) C =
      { w | w.carrier.Nonempty ∧ IsProperTheory w.carrier ∧ IsPrimeTheoryCL C w.carrier } := by
  rfl

/-- Membership characterization for `canonicalCLWorlds`. -/
@[grind =] lemma mem_canonicalCLWorlds_iff (C : Set Condition)
    (w : CanonicalLState Pr C) :
    w ∈ canonicalCLWorlds C ↔
      w.carrier.Nonempty ∧ IsProperTheory w.carrier ∧ IsPrimeTheoryCL C w.carrier := by rfl

/-- A canonical state lies in `canonicalCLWorlds C` iff its carrier is maximal `CL`-consistent. -/
theorem mem_canonicalCLWorlds_iff_isMaxConsistentCL (C : Set Condition)
    (w : CanonicalLState Pr C) :
    w ∈ canonicalCLWorlds C ↔ IsMaxConsistentCL C w.carrier := by
  rw [mem_canonicalCLWorlds_iff, isPrimeTheoryCL_iff_isMaxConsistentCL]

/-- For every modular condition set `C`, the set `canonicalCLWorlds C` of canonical possible worlds
is non-empty. -/
theorem canonicalCLWorlds_nonempty (C : Set Condition) :
    (canonicalCLWorlds (Pr := Pr) C).Nonempty := by
  have hΓ : (theoremsCL (Pr := Pr) C).Nonempty :=
    ⟨.imp (.var pVar0) (.var pVar0),
      (mem_theoremsCL_iff C _).mpr (hilbertCL_imp_refl C (.var pVar0))⟩
  have hΔ : ({.var (pVar0 : Pr)} : Set (Formula Pr)).Nonempty := Set.singleton_nonempty _
  have hind : IndependentCL C (theoremsCL C) {.var (pVar0 : Pr)} :=
    independentCL_theoremsCL_singleton (not_hilbertCL_var C pVar0)
  obtain ⟨Θ, hne, hprop, hprime, _, _⟩ := extension_CL hind hΓ hΔ
  exact ⟨⟨Θ, hprime.isPrimeTheoryL⟩, hne, hprop, hprime⟩

private lemma hilbertCL_taut {C : Set Condition} {φ : Formula Pr}
    (h : ∀ v : Formula Pr → Bool, evalClassical v φ = true) : HilbertCL C φ :=
  hilbertCL_of_isClassicalTautology C ((isClassicalTautology_iff φ).mpr h)

/-- Every `w ∈ canonicalCLWorlds C` satisfies all four possible-world clauses of
`BoundedFrame.IsPossibleWorld` on `canonicalBoundedFrame C`. -/
theorem isPossibleWorld_of_mem_canonicalCLWorlds {C : Set Condition}
    {w : CanonicalLState Pr C} (hw : w ∈ canonicalCLWorlds C) :
    (canonicalBoundedFrame C).IsPossibleWorld w := by
  obtain ⟨hne, hprop, hprime⟩ := hw
  rw [BoundedFrame.isPossibleWorld_iff]
  simp only [canonicalBoundedFrame_star, canonicalBoundedFrame_R]
  have hstar : canonicalStar w = w := by
    ext φ
    rw [mem_canonicalStar_iff]
    exact neg_not_mem_iff_mem_of_primeTheoryCL hne hprop hprime φ
  refine ⟨hstar, ?_, ?_, ?_⟩
  · rw [canonicalR_iff]
    intro φ ψ himp hφ
    have hmp : HilbertCL C (.imp (.and (.imp φ ψ) φ) ψ) :=
      hilbertCL_taut fun v => by
        simp only [evalClassical_imp, evalClassical_and]
        cases evalClassical v φ <;> cases evalClassical v ψ <;> rfl
    exact hprime.isTheoryCL.imp_closed (hprime.isTheoryCL.and_mem himp hφ) hmp
  · intro s t hr
    rw [or_iff_not_imp_left]
    intro hs
    have hs_ne : s.carrier.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr (mt (CanonicalLState.eq_bot_iff s).mpr hs)
    obtain ⟨ψ, hψs⟩ := hs_ne
    rw [CanonicalLState.le_iff_subset]
    intro φ hφw
    have hk : HilbertCL C (.imp φ (.imp ψ φ)) :=
      hilbertCL_taut fun v => by
        simp only [evalClassical_imp]
        cases evalClassical v φ <;> cases evalClassical v ψ <;> rfl
    exact (canonicalR_iff w s t).mp hr (hprime.isTheoryCL.imp_closed hφw hk) hψs
  · intro s t hr
    rw [or_iff_not_imp_left]
    intro ht
    have ht_ne_univ : t.carrier ≠ Set.univ := mt (CanonicalLState.eq_top_iff t).mpr ht
    obtain ⟨ψ, hψt⟩ : ∃ ψ, ψ ∉ t.carrier := by
      by_contra hall
      push Not at hall
      exact ht_ne_univ (Set.eq_univ_of_forall hall)
    rw [CanonicalLState.le_iff_subset]
    intro φ hφs
    rw [mem_canonicalStar_iff]
    intro hnφw
    have hex : HilbertCL C (.imp (.neg φ) (.imp φ ψ)) :=
      hilbertCL_taut fun v => by
        simp only [evalClassical_imp, evalClassical_neg]
        cases evalClassical v φ <;> cases evalClassical v ψ <;> rfl
    exact hψt ((canonicalR_iff w s t).mp hr (hprime.isTheoryCL.imp_closed hnφw hex) hφs)

private def unboxL {α : Type*} : Formula α → Formula α
  | .boxL φ => φ
  | x => x

/-- A canonical state `t` is `Q_L`-accessible from some world `w ∈ canonicalCLWorlds C` iff `t`
contains all theorems of `HilbertL C`. -/
theorem exists_world_canonicalQL_iff (C : Set Condition) (t : CanonicalLState Pr C) :
    (∃ w ∈ canonicalCLWorlds C, canonicalQL w t) ↔ theoremsL C ⊆ t.carrier := by
  constructor
  · rintro ⟨w, ⟨hne, _, hprime⟩, hql⟩ φ hφ
    rw [mem_theoremsL_iff] at hφ
    have hboxL : .boxL φ ∈ w.carrier :=
      theoremsCL_subset_of_nonempty_isTheoryCL hne hprime.isTheoryCL
        ((mem_theoremsCL_iff C _).mpr (hilbertCL_boxL_of_hilbertL hφ))
    exact (canonicalQL_iff w t).mp hql hboxL
  · intro hsub
    by_cases htop : t = ⊤
    · subst htop
      obtain ⟨w, hw⟩ := canonicalCLWorlds_nonempty (Pr := Pr) C
      exact ⟨w, hw, (canonicalQL_iff w ⊤).mpr fun _ _ => trivial⟩
    · have ht_ne : t.carrier ≠ Set.univ := mt (CanonicalLState.eq_top_iff t).mpr htop
      obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ₀, ψ₀ ∉ t.carrier := by
        by_contra hall
        push Not at hall
        exact ht_ne (Set.eq_univ_of_forall hall)
      let Δ : Set (Formula Pr) := { χ | ∃ φ ∉ t.carrier, χ = .boxL φ }
      have hΓ_ne : (theoremsCL (Pr := Pr) C).Nonempty :=
        ⟨.imp (.var pVar0) (.var pVar0),
          (mem_theoremsCL_iff C _).mpr (hilbertCL_imp_refl C (.var pVar0))⟩
      have hΔ_ne : Δ.Nonempty := ⟨.boxL ψ₀, ψ₀, hψ₀, rfl⟩
      have hind : IndependentCL C (theoremsCL C) Δ := by
        rw [independentCL_iff]
        rintro ⟨α, l₁, β, l₂, hα, hβ, hprov⟩
        have hconj : HilbertCL C (Formula.conjList1 α l₁) :=
          hilbertCL_conjList1_of_forall fun χ hχ => (mem_theoremsCL_iff C χ).mp (hα χ hχ)
        have hdisj : HilbertCL C (Formula.disjList1 β l₂) := HilbertCL.mp hprov hconj
        have hβ_eq : .boxL (unboxL β) = β := by
          obtain ⟨φ, _, rfl⟩ := hβ β List.mem_cons_self
          rfl
        have hl₂_eq : (l₂.map unboxL).map .boxL = l₂ := by
          have hmem : ∀ y ∈ l₂, y ∈ Δ := fun y hy => hβ y (List.mem_cons_of_mem β hy)
          clear hβ hprov hdisj
          induction l₂ with
          | nil => rfl
          | cons y ys ih =>
            obtain ⟨φ, _, rfl⟩ := hmem y List.mem_cons_self
            simp only [List.map_cons, unboxL]
            exact congrArg (Formula.boxL φ :: ·)
              (ih fun z hz => hmem z (List.mem_cons_of_mem _ hz))
        have hboxL_disj : HilbertCL C
            (.boxL (Formula.disjList1 (unboxL β) (l₂.map unboxL))) := by
          have hdist := hilbertCL_imp_of_hilbertL_imp
            (hilbertL_disjList1_boxL_imp C (unboxL β) (l₂.map unboxL))
          rw [hβ_eq, hl₂_eq] at hdist
          exact HilbertCL.mp hdist hdisj
        have hL_disj : Formula.disjList1 (unboxL β) (l₂.map unboxL) ∈ t.carrier :=
          hsub ((mem_theoremsL_iff C _).mpr (hilbertL_of_hilbertCL_boxL hboxL_disj))
        obtain ⟨φ, hφ_mem, hφt⟩ := t.isPrime.disjList1_mem hL_disj
        rcases List.mem_cons.mp hφ_mem with rfl | hmap
        · obtain ⟨γ, hγt, rfl⟩ := hβ β List.mem_cons_self
          exact hγt hφt
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hmap
          obtain ⟨γ, hγt, rfl⟩ := hβ y (List.mem_cons_of_mem β hy)
          exact hγt hφt
      obtain ⟨Θ, hne, hprop, hprime, _, hdisj⟩ := extension_CL hind hΓ_ne hΔ_ne
      let w : CanonicalLState Pr C := ⟨Θ, hprime.isPrimeTheoryL⟩
      refine ⟨w, ⟨hne, hprop, hprime⟩, (canonicalQL_iff w t).mpr fun φ hbox => ?_⟩
      by_contra hφt
      exact Set.disjoint_left.mp hdisj ⟨φ, hφt, rfl⟩ hbox

/-- Canonical `W`-frame `F^CL` over `CanonicalLState Pr C` with designated world set
`canonicalCLWorlds C`, unconditionally a valid `WFrame` for every `C : Set Condition`. -/
def canonicalCLFrame (C : Set Condition) : WFrame (CanonicalLState Pr C) where
  toBoundedFrame := canonicalBoundedFrame C
  W := canonicalCLWorlds C
  W_worlds _ hw := isPossibleWorld_of_mem_canonicalCLWorlds hw
  QL_world_order {w u s t} hw hql hr := by
    change (canonicalBoundedFrame C).QL w u at hql
    change (canonicalBoundedFrame C).R u s t at hr
    rw [canonicalBoundedFrame_QL] at hql
    rw [canonicalBoundedFrame_R] at hr
    have hu : theoremsL C ⊆ u.carrier :=
      (exists_world_canonicalQL_iff C u).mp ⟨w, hw, hql⟩
    rw [CanonicalLState.le_iff_subset]
    intro φ hφs
    exact (canonicalR_iff u s t).mp hr
      (hu ((mem_theoremsL_iff C _).mpr (hilbertL_imp_refl C φ))) hφs
  QL_world_refl s := by
    obtain ⟨u, hu, hr⟩ := exists_canonicalR_refl_witness C s
    obtain ⟨w, hw, hql⟩ := (exists_world_canonicalQL_iff C u).mpr hu
    refine ⟨w, hw, u, ?_, ?_⟩
    · change (canonicalBoundedFrame C).QL w u; rw [canonicalBoundedFrame_QL]; exact hql
    · change (canonicalBoundedFrame C).R u s s; rw [canonicalBoundedFrame_R]; exact hr

/-- Underlying `BoundedFrame` projection of `canonicalCLFrame`. -/
@[simp, grind =] lemma canonicalCLFrame_toBoundedFrame (C : Set Condition) :
    (canonicalCLFrame (Pr := Pr) C).toBoundedFrame = canonicalBoundedFrame C := by rfl

/-- Underlying `Frame` projection of `canonicalCLFrame`. -/
lemma canonicalCLFrame_toFrame (C : Set Condition) :
    (canonicalCLFrame (Pr := Pr) C).toFrame = canonicalFrame C := by rfl

/-- Designated world set `W` of `canonicalCLFrame`. -/
@[simp, grind =] lemma canonicalCLFrame_W (C : Set Condition) :
    (canonicalCLFrame (Pr := Pr) C).W = canonicalCLWorlds C := by rfl

/-- Membership in `(canonicalCLFrame C).qlImage` coincides with inclusion of `theoremsL C`. -/
lemma mem_canonicalCLFrame_qlImage_iff (C : Set Condition)
    (t : CanonicalLState Pr C) :
    t ∈ (canonicalCLFrame C).qlImage ↔ theoremsL C ⊆ t.carrier := by
  rw [WFrame.mem_qlImage_iff]
  simp only [canonicalCLFrame_W]
  change (∃ w ∈ canonicalCLWorlds C, (canonicalBoundedFrame C).QL w t) ↔ theoremsL C ⊆ t.carrier
  rw [canonicalBoundedFrame_QL]
  exact exists_world_canonicalQL_iff C t

/-- The induced `L`-frame `(canonicalCLFrame C).toLFrame` coincides with `canonicalLFrame C`. -/
@[simp, grind =] theorem canonicalCLFrame_toLFrame (C : Set Condition) :
    (canonicalCLFrame (Pr := Pr) C).toLFrame = canonicalLFrame C := by
  refine LFrame.ext ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp
  · ext t
    rw [WFrame.toLFrame_L, mem_canonicalCLFrame_qlImage_iff, mem_canonicalLFrame_L_iff]

/-- In `canonicalCLFrame C`, the unguarded implication `R w s t → w ≤ t` fails for `w ∈ W^CL`
at `s = ⊥` and `t = ⊥` because `R w ⊥ ⊥` holds while `w` is non-empty. -/
theorem canonicalCLFrame_not_world_le_of_R (C : Set Condition) :
    ∃ w ∈ (canonicalCLFrame (Pr := Pr) C).W, ∃ s t : CanonicalLState Pr C,
      (canonicalCLFrame C).R w s t ∧ ¬ w ≤ t := by
  obtain ⟨w, hw⟩ := canonicalCLWorlds_nonempty (Pr := Pr) C
  refine ⟨w, hw, ⊥, ⊥, ?_, ?_⟩
  · change (canonicalBoundedFrame C).R w ⊥ ⊥
    rw [canonicalBoundedFrame_R, canonicalR_iff]
    intro _ _ _ hφ
    exact False.elim hφ
  · rw [CanonicalLState.le_iff_subset, CanonicalLState.bot_carrier, Set.subset_empty_iff]
    exact hw.1.ne_empty

/-- In `canonicalCLFrame C`, the unguarded implication `R w s t → s ≤ w*` fails for `w ∈ W^CL`
at `s = ⊤` and `t = ⊤` because `R w ⊤ ⊤` holds while `w* = w` is proper. -/
theorem canonicalCLFrame_not_le_star_of_R (C : Set Condition) :
    ∃ w ∈ (canonicalCLFrame (Pr := Pr) C).W, ∃ s t : CanonicalLState Pr C,
      (canonicalCLFrame C).R w s t ∧ ¬ s ≤ (canonicalCLFrame C).star w := by
  obtain ⟨w, hw⟩ := canonicalCLWorlds_nonempty (Pr := Pr) C
  have hw_world := (BoundedFrame.isPossibleWorld_iff _ _).mp
    (isPossibleWorld_of_mem_canonicalCLWorlds hw)
  refine ⟨w, hw, ⊤, ⊤, ?_, ?_⟩
  · change (canonicalBoundedFrame C).R w ⊤ ⊤
    rw [canonicalBoundedFrame_R, canonicalR_iff]
    intro _ _ _ _
    trivial
  · change ¬ (⊤ : CanonicalLState Pr C) ≤ (canonicalBoundedFrame C).star w
    rw [hw_world.1, CanonicalLState.le_iff_subset, CanonicalLState.top_carrier,
      Set.univ_subset_iff]
    exact (isProperTheory_iff w.carrier).mp hw.2.1

/-- Canonical `W`-model `M^CL` over `CanonicalLState Pr C` with variable valuation
`V(p) = { s | .var p ∈ s.carrier }`, unconditionally a valid `WModel` for every `C`. -/
def canonicalCLModel (C : Set Condition) : WModel (CanonicalLState Pr C) Pr where
  frame := canonicalCLFrame C
  val p := { s | .var p ∈ s.carrier }
  val_upper _ _ _ hst hs := hst hs
  val_bot _ h := h
  val_top _ := trivial

/-- Definitional unfolding of `canonicalCLModel`. -/
lemma canonicalCLModel_def (C : Set Condition) :
    canonicalCLModel (Pr := Pr) C =
      { frame := canonicalCLFrame C
        val := fun p => { s | .var p ∈ s.carrier }
        val_upper := fun _ _ _ hst hs => hst hs
        val_bot := fun _ h => h
        val_top := fun _ => trivial } := by rfl

/-- Frame projection of `canonicalCLModel`. -/
@[simp, grind =] lemma canonicalCLModel_frame (C : Set Condition) :
    (canonicalCLModel (Pr := Pr) C).frame = canonicalCLFrame C := by rfl

/-- Valuation projection of `canonicalCLModel`. -/
@[simp, grind =] lemma canonicalCLModel_val (C : Set Condition) (p : Pr) :
    (canonicalCLModel C).val p = { s | .var p ∈ s.carrier } := by rfl

/-- Underlying `Model` of `canonicalCLModel C` coincides with `(canonicalLModel C).toModel`. -/
@[simp, grind =] lemma canonicalCLModel_toModel (C : Set Condition) :
    (canonicalCLModel (Pr := Pr) C).toModel = (canonicalLModel C).toModel := by
  refine Model.ext ?_ (funext fun p => ?_) <;> simp

/-- Induced `LModel` of `canonicalCLModel C` coincides with `canonicalLModel C`. -/
@[simp, grind =] lemma canonicalCLModel_toLModel (C : Set Condition) :
    (canonicalCLModel (Pr := Pr) C).toLModel = canonicalLModel C := by
  refine LModel.ext ?_ (funext fun p => ?_) <;> simp

end CanonicalCLConstruction

/-! ### Canonicity of `canonicalCLFrame`, Truth Lemma, and Modular Completeness of `HilbertCL` -/

section CompletenessCL

variable {Pr : Type u} [Infinite Pr]

/-- Satisfaction of the C-variant of any modular condition `c` on `canonicalCLFrame C` is
equivalent to satisfaction of `c` on `canonicalLFrame C`. -/
theorem canonicalCLFrame_satisfiesCond_iff (C : Set Condition) (c : Condition) :
    (canonicalCLFrame (Pr := Pr) C).SatisfiesCond c ↔
      (canonicalLFrame (Pr := Pr) C).SatisfiesCond c := by
  rw [WFrame.satisfiesCond_iff_toLFrame, canonicalCLFrame_toLFrame]

/-- Every modular frame condition `c ∈ C` with `c ≠ Condition.condRd` has its C-variant satisfied
unconditionally on `canonicalCLFrame C`. -/
theorem canonicalCLFrame_satisfiesCond_of_ne_condRd {C : Set Condition} {c : Condition}
    (hc : c ∈ C) (hne : c ≠ .condRd) :
    (canonicalCLFrame (Pr := Pr) C).SatisfiesCond c := by
  rw [canonicalCLFrame_satisfiesCond_iff]
  exact canonicalLFrame_satisfiesCond_of_ne_condRd hc hne

/-- When both `Condition.condRd ∈ C` and `Condition.condDN ∈ C`, `canonicalCLFrame C` satisfies
`Condition.condRd`. -/
theorem canonicalCLFrame_satisfiesCond_condRd {C : Set Condition}
    (hRd : .condRd ∈ C) (hDN : .condDN ∈ C) :
    (canonicalCLFrame (Pr := Pr) C).SatisfiesCond .condRd := by
  rw [canonicalCLFrame_satisfiesCond_iff]
  exact canonicalLFrame_satisfiesCond_condRd hRd hDN

/-- Whenever `.condRd ∈ C → .condDN ∈ C`, `canonicalCLFrame C` satisfies the C-variants of all
conditions in `C`. -/
theorem canonicalCLFrame_satisfiesConds {C : Set Condition}
    (hRd : .condRd ∈ C → .condDN ∈ C) :
    (canonicalCLFrame (Pr := Pr) C).SatisfiesConds C := by
  rw [WFrame.satisfiesConds_iff_toLFrame, canonicalCLFrame_toLFrame]
  exact canonicalLFrame_satisfiesConds hRd

/-- Canonical `CL`-model Truth Lemma: for every `C : Set Condition`, canonical state `s`, and
formula `φ`, satisfaction at `s` in `canonicalCLModel C` coincides with membership in
`s.carrier`. -/
theorem canonicalCLModel_satisfies_iff (C : Set Condition)
    (s : CanonicalLState Pr C) (φ : Formula Pr) :
    (canonicalCLModel C).toModel.Satisfies s φ ↔ φ ∈ s.carrier := by
  rw [canonicalCLModel_toModel, canonicalLModel_satisfies_iff C s φ]

/-- For every `C : Set Condition` and formula `φ`, `HilbertCL C φ` holds iff `φ` is valid in the
canonical `W`-model `canonicalCLModel C`. -/
theorem hilbertCL_iff_canonicalCLModel_valid (C : Set Condition) (φ : Formula Pr) :
    HilbertCL C φ ↔ (canonicalCLModel C).Valid φ := by
  rw [WModel.valid_iff]
  constructor
  · intro h w hw
    rw [canonicalCLModel_satisfies_iff]
    rw [canonicalCLModel_frame, canonicalCLFrame_W, mem_canonicalCLWorlds_iff] at hw
    exact theoremsCL_subset_of_nonempty_isTheoryCL hw.1 hw.2.2.isTheoryCL
      ((mem_theoremsCL_iff C φ).mpr h)
  · intro hval
    by_contra hnot
    have hΓ : (theoremsCL (Pr := Pr) C).Nonempty :=
      ⟨.imp (.var pVar0) (.var pVar0),
        (mem_theoremsCL_iff C _).mpr (hilbertCL_imp_refl C (.var pVar0))⟩
    have hΔ : ({φ} : Set (Formula Pr)).Nonempty := Set.singleton_nonempty φ
    obtain ⟨Θ, hne, hprop, hprime, _, hdisj⟩ :=
      extension_CL (independentCL_theoremsCL_singleton hnot) hΓ hΔ
    let w : CanonicalLState Pr C := ⟨Θ, hprime.isPrimeTheoryL⟩
    have hw : w ∈ (canonicalCLModel C).frame.W := ⟨hne, hprop, hprime⟩
    have hsat := hval w hw
    rw [canonicalCLModel_satisfies_iff] at hsat
    exact Set.disjoint_singleton_left.mp hdisj hsat

/-- Completeness of `HilbertCL C` over `W`-models: whenever `.condRd ∈ C → .condDN ∈ C`, every
formula valid across all `W`-models satisfying the C-variants of `C` (`ValidCL C φ`) is derivable
in `HilbertCL C`. -/
theorem hilbertCL_of_validCL {C : Set Condition} (hRd : .condRd ∈ C → .condDN ∈ C)
    {φ : Formula Pr} (hval : ValidCL C φ) : HilbertCL C φ := by
  rw [hilbertCL_iff_canonicalCLModel_valid]
  exact (validCL_iff C φ).mp hval (canonicalCLFrame C)
    (canonicalCLFrame_satisfiesConds hRd) (canonicalCLModel C) (canonicalCLModel_frame C)

/-- Soundness and completeness of `HilbertCL C` over `W`-models (`Th(CL) = CL`) whenever
`.condRd ∈ C → .condDN ∈ C`. -/
theorem hilbertCL_iff_validCL {C : Set Condition} (hRd : .condRd ∈ C → .condDN ∈ C)
    (φ : Formula Pr) : HilbertCL C φ ↔ ValidCL C φ :=
  ⟨validCL_of_hilbertCL, hilbertCL_of_validCL hRd⟩

/-- Set-level equality `L = Th(L)` between `L`-valid formulas and `HilbertL`-theorems whenever
`.condRd ∈ C → .condDN ∈ C`. -/
theorem validL_set_eq_theoremsL {C : Set Condition} (hRd : .condRd ∈ C → .condDN ∈ C) :
    { φ : Formula Pr | ValidL C φ } = theoremsL C := by
  ext φ
  rw [Set.mem_ofPred_eq, mem_theoremsL_iff, hilbertL_iff_validL hRd φ]

/-- Set-level equality `Th(CL) = CL` between `HilbertCL`-theorems and `CL`-valid formulas whenever
`.condRd ∈ C → .condDN ∈ C`. -/
theorem theoremsCL_eq_validCL_set {C : Set Condition} (hRd : .condRd ∈ C → .condDN ∈ C) :
    theoremsCL (Pr := Pr) C = { φ : Formula Pr | ValidCL C φ } := by
  ext φ
  rw [mem_theoremsCL_iff, Set.mem_ofPred_eq, hilbertCL_iff_validCL hRd φ]

/-- Unconditional soundness and completeness of `HilbertCL ∅` (classical epistemic extension of
`BM.C`). -/
theorem hilbertCL_iff_validCL_bmC (φ : Formula Pr) : HilbertCL ∅ φ ↔ ValidCL ∅ φ :=
  hilbertCL_iff_validCL (fun h => False.elim h) φ

/-- Unconditional soundness and completeness of `HilbertCL Condition.dwC` (`DW.C`). -/
theorem hilbertCL_iff_validCL_dwC (φ : Formula Pr) :
    HilbertCL Condition.dwC φ ↔ ValidCL Condition.dwC φ :=
  hilbertCL_iff_validCL (fun h => by cases h) φ

/-- Unconditional soundness and completeness of `HilbertCL Condition.twC` (`TW.C`). -/
theorem hilbertCL_iff_validCL_twC (φ : Formula Pr) :
    HilbertCL Condition.twC φ ↔ ValidCL Condition.twC φ :=
  hilbertCL_iff_validCL (by rintro (h | h | h) <;> cases h) φ

/-- Unconditional soundness and completeness of `HilbertCL Condition.tCDN` (`T.C` with double
negation). -/
theorem hilbertCL_iff_validCL_tCDN (φ : Formula Pr) :
    HilbertCL Condition.tCDN φ ↔ ValidCL Condition.tCDN φ :=
  hilbertCL_iff_validCL (fun _ => Set.mem_insert _ _) φ

/-- Unconditional soundness and completeness of `HilbertCL Condition.eC` (`E.C`). -/
theorem hilbertCL_iff_validCL_eC (φ : Formula Pr) :
    HilbertCL Condition.eC φ ↔ ValidCL Condition.eC φ :=
  hilbertCL_iff_validCL (fun _ => Set.mem_insert _ _) φ

/-- Unconditional soundness and completeness of `HilbertCL Condition.rC` (`R.C`). -/
theorem hilbertCL_iff_validCL_rC (φ : Formula Pr) :
    HilbertCL Condition.rC φ ↔ ValidCL Condition.rC φ :=
  hilbertCL_iff_validCL (fun _ => Set.mem_insert _ _) φ

/-- Unconditional soundness and completeness of `HilbertCL Condition.rmC` (`RM.C`). -/
theorem hilbertCL_iff_validCL_rmC (φ : Formula Pr) :
    HilbertCL Condition.rmC φ ↔ ValidCL Condition.rmC φ :=
  hilbertCL_iff_validCL (fun _ => Set.mem_insert _ _) φ

end CompletenessCL

/-! ### Sharpness Counterexamples for `(Rd)` and `Condition.tC`, and Implicational Regularity -/

section SharpnessAndIR

variable {Pr : Type u} [Infinite Pr]

/-- Whenever `Condition.condRd ∈ C`, `□_L (p₀ ∨ ¬p₀)` is semantically valid across all `W`-models
satisfying the C-variants of `C`. -/
theorem validCL_boxL_or_neg_of_condRd {C : Set Condition} (hRd : .condRd ∈ C) :
    ValidCL C (.boxL (.or (.var (pVar0 : Pr)) (.neg (.var pVar0)))) := by
  rw [validCL_iff]
  intro S _ _ F hFC M hMF
  rw [wModel_valid_boxL_iff_toLModel_valid]
  exact (validL_iff C _).mp (validL_or_neg_of_condRd hRd) F.toLFrame
    ((F.satisfiesConds_iff_toLFrame C).mp hFC) M.toLModel (by simp [hMF])

/-- The formula `□_L (p₀ ∨ ¬p₀)` is not derivable in `HilbertCL {.condRd}`. -/
theorem not_hilbertCL_boxL_or_neg_condRd :
    ¬ HilbertCL {.condRd} (.boxL (.or (.var (pVar0 : Pr)) (.neg (.var pVar0)))) :=
  mt (hilbertL_iff_hilbertCL_boxL _ _).mpr not_hilbertL_or_neg_condRd

/-- The canonical `W`-frame `canonicalCLFrame {.condRd}` does not satisfy `Condition.condRd`. -/
theorem not_canonicalCLFrame_satisfiesCond_condRd :
    ¬ (canonicalCLFrame (Pr := Pr) {.condRd}).SatisfiesCond .condRd := by
  rw [canonicalCLFrame_satisfiesCond_iff]
  exact not_canonicalLFrame_satisfiesCond_condRd

/-- Counterexample to unrestricted modular completeness of `HilbertCL` for `{Condition.condRd}`
without `Condition.condDN`: `□_L (p₀ ∨ ¬p₀)` is valid in all `CL`-models for `{.condRd}`, yet not
derivable in `HilbertCL {.condRd}`. -/
theorem completeness_CL_counterexample_condRd_without_condDN :
    ValidCL {.condRd} (.boxL (.or (.var (pVar0 : Pr)) (.neg (.var pVar0)))) ∧
      ¬ HilbertCL {.condRd} (.boxL (.or (.var (pVar0 : Pr)) (.neg (.var pVar0)))) :=
  ⟨validCL_boxL_or_neg_of_condRd (Set.mem_singleton _), not_hilbertCL_boxL_or_neg_condRd⟩

omit [Infinite Pr] in
/-- Every `L`-frame satisfying `Condition.condRd` (`R s s* s`) validates `(φ → ψ) → (¬φ ∨ ψ)`
across all `L`-models. -/
theorem validL_imp_neg_or_of_condRd {C : Set Condition} (hRd : .condRd ∈ C)
    (φ ψ : Formula Pr) :
    ValidL C (.imp (.imp φ ψ) (.or (.neg φ) ψ)) := by
  rw [validL_iff]
  intro S _ F hFC M hMF
  rcases M with ⟨F', V, hV⟩
  cases hMF
  have hRdF : ∀ s : S, F'.R s (F'.star s) s := by
    have h := (LFrame.satisfiesConds_def F' C).mp hFC .condRd hRd
    rw [LFrame.satisfiesCond_def, Frame.satisfiesCondWith_def] at h
    exact h
  let M₀ : Model S Pr := { frame := F'.toFrame, val := V, val_upper := hV }
  rw [LModel.valid_imp_iff_satisfies]
  intro s hs
  rw [Model.satisfies_or, Model.satisfies_neg]
  by_cases hnφ : ¬ M₀.Satisfies (F'.star s) φ
  · exact Or.inl hnφ
  · exact Or.inr ((M₀.satisfies_imp s φ ψ).mp hs (F'.star s) s (hRdF s) (not_not.mp hnφ))

private def t3Imp (a b : Fin 3) : Fin 3 := if a ≤ b then 2 else 0

private def t3Neg (a : Fin 3) : Fin 3 := if a = 0 then 2 else 0

private def t3Eval (v : Pr → Fin 3) : Formula Pr → Fin 3
  | .var p => v p
  | .and φ ψ => min (t3Eval v φ) (t3Eval v ψ)
  | .or φ ψ => max (t3Eval v φ) (t3Eval v ψ)
  | .imp φ ψ => t3Imp (t3Eval v φ) (t3Eval v ψ)
  | .neg φ => t3Neg (t3Eval v φ)
  | .box φ => t3Eval v φ
  | .boxL φ => t3Eval v φ

omit [Infinite Pr] in
private lemma t3Eval_subst (v : Pr → Fin 3) (σ : Pr → Formula Pr) (φ : Formula Pr) :
    t3Eval v (φ.subst σ) = t3Eval (fun p => t3Eval v (σ p)) φ := by
  induction φ <;> simp [t3Eval, *]

private lemma t3Imp_ge_one_iff : ∀ a b : Fin 3, 1 ≤ t3Imp a b ↔ a ≤ b := by decide

private lemma t3Imp_aff :
    ∀ {a a' b b' : Fin 3}, a' ≤ a → b ≤ b' → 1 ≤ t3Imp (t3Imp a b) (t3Imp a' b') := by decide

private lemma t3Imp_con :
    ∀ {a b : Fin 3}, a ≤ b → 1 ≤ t3Imp (t3Neg b) (t3Neg a) := by decide

private lemma one_le_t3Eval_of_hilbertL_tC {φ : Formula Pr}
    (h : HilbertL Condition.tC φ) : ∀ v : Pr → Fin 3, 1 ≤ t3Eval v φ := by
  induction h with
  | base hax =>
    intro v
    rw [isBaseAxiomL_iff] at hax
    rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [t3Eval] <;>
      generalize v pVar0 = a, v pVar1 = b, v pVar2 = c <;>
      revert a b c <;> decide
  | @cond c ψ hc hax =>
    intro v
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [condAxiom_def] at hax; injection hax with hψ; subst hψ) <;>
      simp only [t3Eval] <;>
      generalize v pVar0 = a, v pVar1 = b, v pVar2 = c <;>
      revert a b c <;> decide
  | us σ _ ih => intro v; rw [t3Eval_subst]; exact ih (fun p => t3Eval v (σ p))
  | mp _ _ ih1 ih2 =>
    intro v
    exact le_trans (ih2 v) ((t3Imp_ge_one_iff _ _).mp (ih1 v))
  | adj _ _ ih1 ih2 =>
    intro v
    exact (by decide : ∀ {x y : Fin 3}, 1 ≤ x → 1 ≤ y → 1 ≤ min x y) (ih1 v) (ih2 v)
  | aff _ _ ih1 ih2 =>
    intro v
    exact t3Imp_aff ((t3Imp_ge_one_iff _ _).mp (ih1 v)) ((t3Imp_ge_one_iff _ _).mp (ih2 v))
  | con _ ih => intro v; exact t3Imp_con ((t3Imp_ge_one_iff _ _).mp (ih v))
  | boxLMon _ ih => exact ih
  | boxMon _ ih => exact ih
  | er hc _ _ => rcases hc with h | h | h | h | h | h | h <;> cases h
  | nec hc _ _ => rcases hc with h | h | h | h | h | h | h <;> cases h

/-- Even when `(X)` (`p ∨ ¬p`), `(Cp)`, `(B)`, `(CB)`, `(WB)`, `(Rd)`, and `(W)` are all present
(`Condition.tC`, without `Condition.condDN`), `(p₀ → p₀) → (¬p₀ ∨ p₀)` is valid in all `L`-models
for `Condition.tC` yet not derivable in `HilbertL Condition.tC`. -/
theorem completeness_L_counterexample_tC :
    ValidL Condition.tC
        (.imp (.imp (.var (pVar0 : Pr)) (.var pVar0))
          (.or (.neg (.var pVar0)) (.var pVar0))) ∧
      ¬ HilbertL Condition.tC
          (.imp (.imp (.var (pVar0 : Pr)) (.var pVar0))
            (.or (.neg (.var pVar0)) (.var pVar0))) := by
  have hRd : Condition.condRd ∈ Condition.tC :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  refine ⟨validL_imp_neg_or_of_condRd hRd _ _, fun hprov => ?_⟩
  have heval := one_le_t3Eval_of_hilbertL_tC hprov (fun _ => 1)
  simp only [t3Eval] at heval
  exact (by decide : ¬ (1 : Fin 3) ≤ t3Imp (t3Imp 1 1) (max (t3Neg 1) 1)) heval

/-- Counterexample showing that `Condition.tC` (without `Condition.condDN`) also fails modular
`CL`-completeness: `□_L ((p₀ → p₀) → (¬p₀ ∨ p₀))` is valid in all `CL`-models for `Condition.tC`,
yet not derivable in `HilbertCL Condition.tC`. -/
theorem completeness_CL_counterexample_tC :
    ValidCL Condition.tC
        (.boxL (.imp (.imp (.var (pVar0 : Pr)) (.var pVar0))
          (.or (.neg (.var pVar0)) (.var pVar0)))) ∧
      ¬ HilbertCL Condition.tC
          (.boxL (.imp (.imp (.var (pVar0 : Pr)) (.var pVar0))
            (.or (.neg (.var pVar0)) (.var pVar0)))) := by
  obtain ⟨hvalL, hnotL⟩ := completeness_L_counterexample_tC (Pr := Pr)
  refine ⟨?_, mt (hilbertL_iff_hilbertCL_boxL _ _).mpr hnotL⟩
  rw [validCL_iff]
  intro S _ _ F hFC M hMF
  rw [wModel_valid_boxL_iff_toLModel_valid]
  exact (validL_iff Condition.tC _).mp hvalL F.toLFrame
    ((F.satisfiesConds_iff_toLFrame Condition.tC).mp hFC) M.toLModel (by simp [hMF])

end SharpnessAndIR

namespace Formula

/-- Right-nested non-empty implication `φ₁ → (φ₂ → … → (φₙ → ψ))` anchored at head `φ`. -/
def impList1 {Pr : Type*} (φ : Formula Pr) : List (Formula Pr) → Formula Pr → Formula Pr
  | [], ψ => .imp φ ψ
  | χ :: l, ψ => .imp φ (impList1 χ l ψ)

/-- Definitional unfolding of `Formula.impList1` on the empty tail. -/
@[simp, grind =] lemma impList1_nil {Pr : Type*} (φ ψ : Formula Pr) :
    impList1 φ [] ψ = .imp φ ψ := by rfl

/-- Definitional unfolding of `Formula.impList1` on a cons tail. -/
@[simp, grind =] lemma impList1_cons {Pr : Type*} (φ χ : Formula Pr) (l : List (Formula Pr))
    (ψ : Formula Pr) :
    impList1 φ (χ :: l) ψ = .imp φ (impList1 χ l ψ) := by rfl

/-- Uniform substitution distributes over `Formula.impList1`. -/
@[simp, grind =] lemma subst_impList1 {Pr : Type*} (σ : Pr → Formula Pr) (φ : Formula Pr)
    (l : List (Formula Pr)) (ψ : Formula Pr) :
    (impList1 φ l ψ).subst σ = impList1 (φ.subst σ) (l.map (subst σ)) (ψ.subst σ) := by
  induction l generalizing φ <;> simp [*]

end Formula

section ImplicationalRegularityAndInstantiations

variable {Pr : Type u} [Infinite Pr]

private lemma hilbertL_box_impList1_imp_of_condBoxK {C : Set Condition} (hK : .condBoxK ∈ C)
    (φ : Formula Pr) (l : List (Formula Pr)) (ψ : Formula Pr) :
    HilbertL C (.imp (.box (Formula.impList1 φ l ψ))
      (Formula.impList1 (.box φ) (l.map .box) (.box ψ))) := by
  induction l generalizing φ with
  | nil =>
    simpa [Formula.impList1_nil] using
      HilbertL.us (subst3 φ ψ ψ) (HilbertL.cond hK condAxiom_condBoxK)
  | cons χ t ih =>
    rw [List.map_cons, Formula.impList1_cons, Formula.impList1_cons]
    have hk : HilbertL C (.imp (.box (.imp φ (Formula.impList1 χ t ψ)))
        (.imp (.box φ) (.box (Formula.impList1 χ t ψ)))) := by
      simpa using HilbertL.us (subst3 φ (Formula.impList1 χ t ψ) ψ)
        (HilbertL.cond hK condAxiom_condBoxK)
    exact hilbertL_imp_trans hk (HilbertL.aff (hilbertL_imp_refl C (.box φ)) (ih χ))

/-- Whenever `Condition.condBoxK ∈ C`, `HilbertL C` is closed under the implicational regularity
meta-rule `(IR)`: from `⊢_L φ₁ → (… → (φₙ → ψ))` infer `⊢_L □φ₁ → (… → (□φₙ → □ψ))`. -/
theorem hilbertL_implicational_regularity_of_condBoxK {C : Set Condition} (hK : .condBoxK ∈ C)
    {φ : Formula Pr} {l : List (Formula Pr)} {ψ : Formula Pr}
    (h : HilbertL C (Formula.impList1 φ l ψ)) :
    HilbertL C (Formula.impList1 (.box φ) (l.map .box) (.box ψ)) := by
  induction l generalizing φ with
  | nil => exact HilbertL.boxMon h
  | cons χ t _ =>
    rw [List.map_cons, Formula.impList1_cons]
    rw [Formula.impList1_cons] at h
    exact hilbertL_imp_trans (HilbertL.boxMon h) (hilbertL_box_impList1_imp_of_condBoxK hK χ t ψ)

/-- Joint intended-domain instantiation over countable propositional variables `Pr = ℕ` for the
modal extension `Condition.extT (Condition.ext4 Condition.rC)` (`R.CT4`): completeness
`Th(CL) = CL`, non-emptiness of canonical possible worlds, universal consistency, and closure under
`(RR)` hold simultaneously. -/
theorem intended_domain_instantiation_nat_rCT4 :
    let C := Condition.extT (Condition.ext4 Condition.rC)
    (canonicalCLWorlds (Pr := ℕ) C).Nonempty ∧
      (∀ φ : Formula ℕ, HilbertCL C φ ↔ ValidCL C φ) ∧
      ¬ HilbertCL C (.var (0 : ℕ)) ∧
      HilbertCL C (.imp (.and (.box (.var (0 : ℕ))) (.box (.imp (.var (0 : ℕ)) (.var (1 : ℕ)))))
        (.box (.var (1 : ℕ)))) := by
  intro C
  have hRd : .condRd ∈ C → .condDN ∈ C :=
    condRd_imp_condDN_extT (condRd_imp_condDN_ext4 (fun _ => Set.mem_insert _ _))
  refine ⟨canonicalCLWorlds_nonempty C, hilbertCL_iff_validCL hRd, not_hilbertCL_var C 0, ?_⟩
  let q0 : Formula ℕ := .var 0
  let q1 : Formula ℕ := .var 1
  have hmp_rC : HilbertL C (.imp (Formula.conjList1 q0 [.imp q0 q1]) q1) := by
    rw [Formula.conjList1_cons, Formula.conjList1_nil]
    have hC_mem : Condition.condC ∈ C :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))
    have hW_mem : Condition.condW ∈ C :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
    have hc : HilbertL C (.imp (.imp (.imp q0 q1) (.imp q0 q1))
        (.imp q0 (.imp (.imp q0 q1) q1))) := by
      simpa using HilbertL.us (subst3 (.imp q0 q1) q0 q1)
        (HilbertL.cond hC_mem condAxiom_condC)
    have h1 := HilbertL.mp hc (hilbertL_imp_refl C (.imp q0 q1))
    have hsub := HilbertL.aff (hilbertL_and_left C q0 (.imp q0 q1))
      (HilbertL.aff (hilbertL_and_right C q0 (.imp q0 q1)) (hilbertL_imp_refl C q1))
    have hw_ax : HilbertL C (.imp (.imp (.and q0 (.imp q0 q1))
        (.imp (.and q0 (.imp q0 q1)) q1)) (.imp (.and q0 (.imp q0 q1)) q1)) := by
      simpa using HilbertL.us (subst3 (.and q0 (.imp q0 q1)) q1 q1)
        (HilbertL.cond hW_mem condAxiom_condW)
    exact HilbertL.mp (hilbertL_imp_trans hsub hw_ax) h1
  simpa [q0, q1] using hilbertCL_relevant_reasoning hmp_rC

end ImplicationalRegularityAndInstantiations

end Papers.arxiv_2206_03109
