module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Ó Conghaile, "Cohomology in Constraint
   Satisfaction and Structure Isomorphism", lipics-mfcs-2022-75, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.75. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_75.CFISeparation
public import PaperLib.ModelTheory.FiniteModelTheory.CyclicCFIGame

/-!
# Inexpressibility of the CFI Property in Rank Logic (Theorem 11 & Section 5.2 Corollary)

Formalizes Theorem 11 (Lichter) and the Rank Logic separation corollary of Section 5.2 of
Adam Ó Conghaile, *Cohomology in Constraint Satisfaction and Structure Isomorphism*
(LIPIcs MFCS 2022, Article 75, `doi:10.4230/LIPIcs.MFCS.2022.75`).

## Main results

* `Papers.«lipics-mfcs-2022-75».cfiStruct_fpRk_equiv`: via
  `PaperLib.FiniteModelTheory.cfiFinStruct_fpRk_equiv`, no uniform Rank Logic (`FP + rk`)
  sentence over `cfiTypedSig` distinguishes `CFI_{2^i}(K_m, 0)` from
  `CFI_{2^i}(K_m, Pi.single e₀ (2^(i-1)))`.
* `Papers.«lipics-mfcs-2022-75».exists_cfiStruct_fpRk_equiv_not_cohomKWLEquiv` and
  `Papers.«lipics-mfcs-2022-75».cfiProperty_not_fpRk_definable`: no uniform Rank Logic
  sentence expresses `HasCFIProperty` on `ℤ_{2^i}`-CFI structures, whereas `≡_2^ℤ` separates
  them.
-/

public section

open FirstOrder Language

namespace Papers.lipics_mfcs_2022_75

private theorem completeGraph_connected (m : ℕ) (hm : 0 < m) :
    (⊤ : SimpleGraph (Fin m)).Connected := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv
    exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable huv

section RankLogicReduction

open PaperLib

private local instance instNeZeroTwoPowSep (i : ℕ) : NeZero (2 ^ i) :=
  ⟨Nat.ne_of_gt (Nat.two_pow_pos i)⟩

private def abIsVertex {ext : FiniteModelTheory.LogicExt} {Γ : List (ℕ × ℕ)} {α β : Type}
    (x : α) :
    FiniteModelTheory.Formula (FiniteModelTheory.abelianColoredSig FiniteModelTheory.cfiSig)
      ext Γ α β :=
  .rel (.base true) (fun _ ↦ x) Fin.elim0

private def abEdge {ext : FiniteModelTheory.LogicExt} {Γ : List (ℕ × ℕ)} {α β : Type}
    (x y : α) :
    FiniteModelTheory.Formula (FiniteModelTheory.abelianColoredSig FiniteModelTheory.cfiSig)
      ext Γ α β :=
  .rel (.base false) ![x, y] Fin.elim0

private def abPreord {ext : FiniteModelTheory.LogicExt} {Γ : List (ℕ × ℕ)} {α β : Type}
    (x y : α) :
    FiniteModelTheory.Formula (FiniteModelTheory.abelianColoredSig FiniteModelTheory.cfiSig)
      ext Γ α β :=
  .rel .preord ![x, y] Fin.elim0

private def abStrictPreord {ext : FiniteModelTheory.LogicExt} {Γ : List (ℕ × ℕ)} {α β : Type}
    (x y : α) :
    FiniteModelTheory.Formula (FiniteModelTheory.abelianColoredSig FiniteModelTheory.cfiSig)
      ext Γ α β :=
  .conj (abPreord x y) (.neg (abPreord y x))

private def abSameColor {ext : FiniteModelTheory.LogicExt} {Γ : List (ℕ × ℕ)} {α β : Type}
    (x y : α) :
    FiniteModelTheory.Formula (FiniteModelTheory.abelianColoredSig FiniteModelTheory.cfiSig)
      ext Γ α β :=
  .conj (abPreord x y) (abPreord y x)

private def abLoVert {ext : FiniteModelTheory.LogicExt} {Γ : List (ℕ × ℕ)} {α β : Type}
    (z v : α) :
    FiniteModelTheory.Formula (FiniteModelTheory.abelianColoredSig FiniteModelTheory.cfiSig)
      ext Γ α β :=
  .conj (abEdge v z) (.allE (.imp (abEdge none (some z)) (abPreord (some v) none)))

private def abHiVert {ext : FiniteModelTheory.LogicExt} {Γ : List (ℕ × ℕ)} {α β : Type}
    (z v : α) :
    FiniteModelTheory.Formula (FiniteModelTheory.abelianColoredSig FiniteModelTheory.cfiSig)
      ext Γ α β :=
  .conj (abEdge v z) (.allE (.imp (abEdge none (some z)) (abPreord none (some v))))

private def abEdgeLE {ext : FiniteModelTheory.LogicExt} {Γ : List (ℕ × ℕ)} {α β : Type}
    (x y : α) :
    FiniteModelTheory.Formula (FiniteModelTheory.abelianColoredSig FiniteModelTheory.cfiSig)
      ext Γ α β :=
  .exE (.exE (
    .conj (abLoVert (some (some x)) (some none))
      (.conj (abLoVert (some (some y)) none)
        (.disj (abStrictPreord (some none) none)
          (.conj (abSameColor (some none) none)
            (.exE (.exE (
              .conj (abHiVert (some (some (some (some x)))) (some none))
                (.conj (abHiVert (some (some (some (some y)))) none)
                  (abPreord (some none) none))))))))))

private def abIsOne {ext : FiniteModelTheory.LogicExt} {Γ : List (ℕ × ℕ)} {α β : Type}
    (j : β) :
    FiniteModelTheory.Formula (FiniteModelTheory.abelianColoredSig FiniteModelTheory.cfiSig)
      ext Γ α β :=
  .exN (.conj (.allN (.leN (some none) none))
    (.conj (.neg (.eqN none (some j)))
      (.allN (.imp (.neg (.eqN none (some none))) (.leN (some (some j)) none)))))

private def cfiRelToAbelianFormula {ext : FiniteModelTheory.LogicExt} {Γ : List (ℕ × ℕ)}
    (r : CFIRel) :
    FiniteModelTheory.Formula (FiniteModelTheory.abelianColoredSig FiniteModelTheory.cfiSig)
      ext Γ (Fin 2) Empty :=
  match r with
  | .inc => abEdge 0 1
  | .cyc =>
      .conj (.neg (abIsVertex 0))
        (.conj (.neg (abIsVertex 1))
          (.exN (.exN (.conj (abIsOne (β := Option (Option Empty)) none)
            (.rel .phi ![0, 1] ![some none, none])))))
  | .preord =>
      .disj (.conj (abIsVertex 0) (.neg (abIsVertex 1)))
        (.disj (.conj (abIsVertex 0) (.conj (abIsVertex 1) (abPreord 0 1)))
          (.conj (.neg (abIsVertex 0)) (.conj (.neg (abIsVertex 1)) (abEdgeLE 0 1))))

/-- Syntactic translation of a formula over `cfiTypedSig` into `abelianColoredSig cfiSig`. -/
private def cfiToAbelianFormula {ext : FiniteModelTheory.LogicExt} :
    {Γ : List (ℕ × ℕ)} → {α β : Type} →
      FiniteModelTheory.Formula cfiTypedSig ext Γ α β →
      FiniteModelTheory.Formula (FiniteModelTheory.abelianColoredSig FiniteModelTheory.cfiSig)
        ext Γ α β
  | _, _, _, .eqE x y => .eqE x y
  | _, _, _, .eqN x y => .eqN x y
  | _, _, _, .leN x y => .leN x y
  | _, _, _, .rel r aE _ => (cfiRelToAbelianFormula r).relabel aE Empty.elim
  | _, _, _, .relVar r aE aN => .relVar r aE aN
  | _, _, _, .neg φ => .neg (cfiToAbelianFormula φ)
  | _, _, _, .conj φ ψ => .conj (cfiToAbelianFormula φ) (cfiToAbelianFormula ψ)
  | _, _, _, .exE φ => .exE (cfiToAbelianFormula φ)
  | _, _, _, .exN φ => .exN (cfiToAbelianFormula φ)
  | _, _, _, .count φ μ => .count (cfiToAbelianFormula φ) μ
  | _, _, _, .ifp e n body aE aN => .ifp e n (cfiToAbelianFormula body) aE aN
  | _, _, _, .ord h pe pn se sn body aN =>
      .ord h pe pn se sn (cfiToAbelianFormula body) aN
  | _, _, _, .rk h xe xn ye yn mn body piA outA =>
      .rk h xe xn ye yn mn (cfiToAbelianFormula body) piA outA

@[reducible]
private noncomputable def translatedCFIStruct (m i : ℕ) (f : Fin m → ZMod (2 ^ i)) :
    FiniteModelTheory.TwoSortedStructure.{0} cfiTypedSig where
  A := (FiniteModelTheory.cfiStruct m i f).A
  fintypeA := (FiniteModelTheory.cfiStruct m i f).fintypeA
  decidableEqA := (FiniteModelTheory.cfiStruct m i f).decidableEqA
  relMap r :=
    { p | (cfiRelToAbelianFormula (ext := .fpRk) r).Realize
        (FiniteModelTheory.cfiStruct m i f) FiniteModelTheory.RelEnv.empty p.1 Empty.elim }

private theorem abIsVertex_realize {ext : FiniteModelTheory.LogicExt} {Γ : List (ℕ × ℕ)}
    {α β : Type} (m i : ℕ) (f : Fin m → ZMod (2 ^ i))
    (ρ : FiniteModelTheory.RelEnv Γ (FiniteModelTheory.cfiStruct m i f).A)
    (vE : α → (FiniteModelTheory.cfiStruct m i f).A)
    (vN : β → FiniteModelTheory.NumSort (FiniteModelTheory.cfiStruct m i f).A) (x : α) :
    (abIsVertex (ext := ext) x).Realize (FiniteModelTheory.cfiStruct m i f) ρ vE vN ↔
      (vE x).isLeft :=
  Iff.rfl

private theorem abEdge_realize {ext : FiniteModelTheory.LogicExt} {Γ : List (ℕ × ℕ)}
    {α β : Type} (m i : ℕ) (f : Fin m → ZMod (2 ^ i))
    (ρ : FiniteModelTheory.RelEnv Γ (FiniteModelTheory.cfiStruct m i f).A)
    (vE : α → (FiniteModelTheory.cfiStruct m i f).A)
    (vN : β → FiniteModelTheory.NumSort (FiniteModelTheory.cfiStruct m i f).A) (x y : α) :
    (abEdge (ext := ext) x y).Realize (FiniteModelTheory.cfiStruct m i f) ρ vE vN ↔
      FiniteModelTheory.cfiEdge (vE x) (vE y) :=
  Iff.rfl

private theorem abPreord_realize {ext : FiniteModelTheory.LogicExt} {Γ : List (ℕ × ℕ)}
    {α β : Type} (m i : ℕ) (f : Fin m → ZMod (2 ^ i))
    (ρ : FiniteModelTheory.RelEnv Γ (FiniteModelTheory.cfiStruct m i f).A)
    (vE : α → (FiniteModelTheory.cfiStruct m i f).A)
    (vN : β → FiniteModelTheory.NumSort (FiniteModelTheory.cfiStruct m i f).A) (x y : α) :
    (abPreord (ext := ext) x y).Realize (FiniteModelTheory.cfiStruct m i f) ρ vE vN ↔
      (FiniteModelTheory.cfiColorKey (vE x)).val ≤
        (FiniteModelTheory.cfiColorKey (vE y)).val :=
  Iff.rfl

private theorem abIsOne_realize {ext : FiniteModelTheory.LogicExt} {Γ : List (ℕ × ℕ)}
    {α β : Type} (m i : ℕ) (hm : 2 ≤ m) (f : Fin m → ZMod (2 ^ i))
    (ρ : FiniteModelTheory.RelEnv Γ (FiniteModelTheory.cfiStruct m i f).A)
    (vE : α → (FiniteModelTheory.cfiStruct m i f).A)
    (vN : β → FiniteModelTheory.NumSort (FiniteModelTheory.cfiStruct m i f).A) (j : β) :
    (abIsOne (ext := ext) j).Realize (FiniteModelTheory.cfiStruct m i f) ρ vE vN ↔
      (vN j).val = 1 := by
  have hcard : 0 < Fintype.card (FiniteModelTheory.cfiStruct m i f).A := by
    have hne : Nonempty (FiniteModelTheory.VertGadget m (2 ^ i) f ⟨0, by omega⟩) :=
      FiniteModelTheory.nonempty_vertGadget hm f ⟨0, by omega⟩
    exact Fintype.card_pos_iff.2 ⟨.inl ⟨⟨0, by omega⟩, hne.some⟩⟩
  simp only [abIsOne, FiniteModelTheory.Formula.realize_exN,
    FiniteModelTheory.Formula.realize_conj, FiniteModelTheory.Formula.realize_allN,
    FiniteModelTheory.Formula.realize_neg, FiniteModelTheory.Formula.realize_eqN,
    FiniteModelTheory.Formula.realize_imp, FiniteModelTheory.Formula.realize_leN]
  constructor
  · rintro ⟨z, hz0, hzj, hle1⟩
    have hz_le0 : z ≤ ⟨0, Nat.zero_lt_succ _⟩ := by
      simpa using hz0 ⟨0, Nat.zero_lt_succ _⟩
    have hz_eq0 : z = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (Nat.eq_zero_of_le_zero hz_le0)
    have hj_ne0 : vN j ≠ ⟨0, Nat.zero_lt_succ _⟩ := fun heq ↦ hzj (hz_eq0.trans heq.symm)
    have hj_pos : 1 ≤ (vN j).val := Nat.pos_of_ne_zero fun h0 ↦ hj_ne0 (Fin.ext h0)
    have hj_le1 : vN j ≤ ⟨1, by omega⟩ := by
      have hne : (⟨1, by omega⟩ :
          FiniteModelTheory.NumSort (FiniteModelTheory.cfiStruct m i f).A) ≠ z := by
        rw [hz_eq0]
        intro h10
        exact Nat.one_ne_zero (congrArg Fin.val h10)
      simpa using hle1 ⟨1, by omega⟩ hne
    exact Nat.le_antisymm hj_le1 hj_pos
  · intro hj1
    refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_, ?_, ?_⟩
    · intro w; exact Nat.zero_le _
    · intro h0j; exact Nat.zero_ne_one ((congrArg Fin.val h0j).trans hj1)
    · intro w hw0
      have hw_pos : 1 ≤ w.val := Nat.pos_of_ne_zero fun h0 ↦ hw0 (Fin.ext h0)
      change (vN j).val ≤ w.val
      omega

private theorem exists_vertGadget_with_edge {m i : ℕ} (hm : 3 ≤ m) (f : Fin m → ZMod (2 ^ i))
    (e : FiniteModelTheory.EdgeIdx m) (c : ZMod (2 ^ i)) :
    (∃ α : FiniteModelTheory.VertGadget m (2 ^ i) f e.src,
        FiniteModelTheory.cfiEdge (f := f) (.inl ⟨e.src, α⟩) (.inr ⟨e, c⟩)) ∧
      (∃ β : FiniteModelTheory.VertGadget m (2 ^ i) f e.dst,
        FiniteModelTheory.cfiEdge (f := f) (.inl ⟨e.dst, β⟩) (.inr ⟨e, c⟩)) := by
  classical
  have exists_third : ∀ a b : Fin m, a ≠ b → ∃ w : Fin m, w ≠ a ∧ w ≠ b := by
    intro a b hab
    have hlt : ({a, b} : Finset (Fin m)).card < Fintype.card (Fin m) := by
      calc ({a, b} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
        _ < m := by omega
        _ = Fintype.card (Fin m) := (Fintype.card_fin m).symm
    obtain ⟨w, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, not_or, true_and] at hw
    exact ⟨w, hw.1, hw.2⟩
  constructor
  · obtain ⟨w, hw_src, hw_dst⟩ := exists_third e.src e.dst (ne_of_lt e.lt)
    let u₀ : FiniteModelTheory.Nbr m e.src := ⟨e.dst, ne_of_gt e.lt⟩
    let uw : FiniteModelTheory.Nbr m e.src := ⟨w, hw_src⟩
    have hu_ne : uw ≠ u₀ := fun heq ↦ hw_dst (congrArg Subtype.val heq)
    let α0 : FiniteModelTheory.Nbr m e.src → ZMod (2 ^ i) := fun u ↦
      if u = u₀ then c
      else if u = uw then (if e.src < w then 1 else -1) * (f e.src - c)
      else 0
    have hsum : FiniteModelTheory.vertSum α0 = f e.src := by
      rw [FiniteModelTheory.vertSum_eq_sum]
      have hterm : ∀ u : FiniteModelTheory.Nbr m e.src,
          (if e.src < u.1 then α0 u else -α0 u) =
            (if u = u₀ then c else 0) + (if u = uw then f e.src - c else 0) := by
        intro u
        by_cases h1 : u = u₀
        · subst h1
          simp [α0, u₀, e.lt, hu_ne.symm]
        · by_cases h2 : u = uw
          · subst h2
            simp only [α0, h1, ↓reduceIte, zero_add]
            by_cases hlt : e.src < w <;> simp [uw, hlt]
          · simp [α0, h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    refine ⟨⟨α0, hsum⟩, (FiniteModelTheory.cfiEdge_inl_inr _ _ _ _).2 ⟨u₀, ?_, ?_⟩⟩
    · simp [FiniteModelTheory.mkEdge, u₀, e.lt]
    · simp [α0, u₀]
  · obtain ⟨w, hw_dst, hw_src⟩ := exists_third e.dst e.src (ne_of_gt e.lt)
    let u₀ : FiniteModelTheory.Nbr m e.dst := ⟨e.src, ne_of_lt e.lt⟩
    let uw : FiniteModelTheory.Nbr m e.dst := ⟨w, hw_dst⟩
    have hu_ne : uw ≠ u₀ := fun heq ↦ hw_src (congrArg Subtype.val heq)
    let α0 : FiniteModelTheory.Nbr m e.dst → ZMod (2 ^ i) := fun u ↦
      if u = u₀ then c
      else if u = uw then (if e.dst < w then 1 else -1) * (f e.dst + c)
      else 0
    have hsum : FiniteModelTheory.vertSum α0 = f e.dst := by
      rw [FiniteModelTheory.vertSum_eq_sum]
      have hterm : ∀ u : FiniteModelTheory.Nbr m e.dst,
          (if e.dst < u.1 then α0 u else -α0 u) =
            (if u = u₀ then -c else 0) + (if u = uw then f e.dst + c else 0) := by
        intro u
        by_cases h1 : u = u₀
        · subst h1
          simp [α0, u₀, not_lt_of_gt e.lt, hu_ne.symm]
        · by_cases h2 : u = uw
          · subst h2
            simp only [α0, h1, ↓reduceIte, zero_add]
            by_cases hlt : e.dst < w <;> simp [uw, hlt]
          · simp [α0, h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    refine ⟨⟨α0, hsum⟩, (FiniteModelTheory.cfiEdge_inl_inr _ _ _ _).2 ⟨u₀, ?_, ?_⟩⟩
    · simp [FiniteModelTheory.mkEdge, u₀, not_lt_of_gt e.lt]
    · simp [α0, u₀]

private theorem abLoVert_iff {ext : FiniteModelTheory.LogicExt} {Γ : List (ℕ × ℕ)}
    {α β : Type} (m i : ℕ) (hm : 3 ≤ m) (f : Fin m → ZMod (2 ^ i))
    (ρ : FiniteModelTheory.RelEnv Γ (FiniteModelTheory.cfiStruct m i f).A)
    (vE : α → (FiniteModelTheory.cfiStruct m i f).A)
    (vN : β → FiniteModelTheory.NumSort (FiniteModelTheory.cfiStruct m i f).A)
    {z v : α} {e : FiniteModelTheory.EdgeIdx m} {c : ZMod (2 ^ i)} (hz : vE z = .inr ⟨e, c⟩) :
    (abLoVert (ext := ext) z v).Realize (FiniteModelTheory.cfiStruct m i f) ρ vE vN ↔
      ∃ γ : FiniteModelTheory.VertGadget m (2 ^ i) f e.src, vE v = .inl ⟨e.src, γ⟩ ∧
        FiniteModelTheory.cfiEdge (f := f) (.inl ⟨e.src, γ⟩) (.inr ⟨e, c⟩) := by
  simp only [abLoVert, FiniteModelTheory.Formula.realize_conj,
    FiniteModelTheory.Formula.realize_allE, FiniteModelTheory.Formula.realize_imp,
    abEdge_realize, abPreord_realize, Option.elim, hz]
  constructor
  · rintro ⟨hve, hall⟩
    cases hvv : vE v with
    | inr _ =>
      rw [hvv] at hve
      exact absurd hve (FiniteModelTheory.cfiEdge_inr_inr _ _)
    | inl p =>
      rcases p with ⟨w, γ⟩
      rw [hvv] at hve
      obtain ⟨u, hmk, _⟩ := (FiniteModelTheory.cfiEdge_inl_inr _ _ _ _).1 hve
      obtain ⟨γ_src, hsrc_edge⟩ := (exists_vertGadget_with_edge hm f e c).1
      have hle_src :
          (FiniteModelTheory.cfiColorKey (f := f) (.inl ⟨w, γ⟩)).val ≤
            (FiniteModelTheory.cfiColorKey (f := f) (.inl ⟨e.src, γ_src⟩)).val := by
        simpa [hvv] using hall (.inl ⟨e.src, γ_src⟩) hsrc_edge
      rw [FiniteModelTheory.cfiColorKey_inl, FiniteModelTheory.cfiColorKey_inl] at hle_src
      have hw_or : w = e.src ∨ w = e.dst := by
        simp only [FiniteModelTheory.mkEdge] at hmk
        split_ifs at hmk
        · exact Or.inl (congrArg FiniteModelTheory.EdgeIdx.src hmk)
        · exact Or.inr (congrArg FiniteModelTheory.EdgeIdx.dst hmk)
      have hw : w = e.src := by
        rcases hw_or with rfl | rfl
        · rfl
        · exact absurd (lt_of_lt_of_le e.lt hle_src) (lt_irrefl _)
      subst hw
      exact ⟨γ, rfl, hve⟩
  · rintro ⟨γ, hv_eq, hve⟩
    refine ⟨by rw [hv_eq]; exact hve, fun z' hz' ↦ ?_⟩
    cases hz'val : z' with
    | inr _ =>
      rw [hz'val] at hz'
      exact absurd hz' (FiniteModelTheory.cfiEdge_inr_inr _ _)
    | inl p =>
      rcases p with ⟨w, γ'⟩
      subst hz'val
      obtain ⟨u, hmk, _⟩ := (FiniteModelTheory.cfiEdge_inl_inr _ _ _ _).1 hz'
      rw [hv_eq, FiniteModelTheory.cfiColorKey_inl, FiniteModelTheory.cfiColorKey_inl]
      have hw_or : w = e.src ∨ w = e.dst := by
        simp only [FiniteModelTheory.mkEdge] at hmk
        split_ifs at hmk
        · exact Or.inl (congrArg FiniteModelTheory.EdgeIdx.src hmk)
        · exact Or.inr (congrArg FiniteModelTheory.EdgeIdx.dst hmk)
      rcases hw_or with rfl | rfl
      · exact le_rfl
      · exact le_of_lt e.lt

private theorem abHiVert_iff {ext : FiniteModelTheory.LogicExt} {Γ : List (ℕ × ℕ)}
    {α β : Type} (m i : ℕ) (hm : 3 ≤ m) (f : Fin m → ZMod (2 ^ i))
    (ρ : FiniteModelTheory.RelEnv Γ (FiniteModelTheory.cfiStruct m i f).A)
    (vE : α → (FiniteModelTheory.cfiStruct m i f).A)
    (vN : β → FiniteModelTheory.NumSort (FiniteModelTheory.cfiStruct m i f).A)
    {z v : α} {e : FiniteModelTheory.EdgeIdx m} {c : ZMod (2 ^ i)} (hz : vE z = .inr ⟨e, c⟩) :
    (abHiVert (ext := ext) z v).Realize (FiniteModelTheory.cfiStruct m i f) ρ vE vN ↔
      ∃ γ : FiniteModelTheory.VertGadget m (2 ^ i) f e.dst, vE v = .inl ⟨e.dst, γ⟩ ∧
        FiniteModelTheory.cfiEdge (f := f) (.inl ⟨e.dst, γ⟩) (.inr ⟨e, c⟩) := by
  simp only [abHiVert, FiniteModelTheory.Formula.realize_conj,
    FiniteModelTheory.Formula.realize_allE, FiniteModelTheory.Formula.realize_imp,
    abEdge_realize, abPreord_realize, Option.elim, hz]
  constructor
  · rintro ⟨hve, hall⟩
    cases hvv : vE v with
    | inr _ =>
      rw [hvv] at hve
      exact absurd hve (FiniteModelTheory.cfiEdge_inr_inr _ _)
    | inl p =>
      rcases p with ⟨w, γ⟩
      rw [hvv] at hve
      obtain ⟨u, hmk, _⟩ := (FiniteModelTheory.cfiEdge_inl_inr _ _ _ _).1 hve
      obtain ⟨γ_dst, hdst_edge⟩ := (exists_vertGadget_with_edge hm f e c).2
      have hdst_le :
          (FiniteModelTheory.cfiColorKey (f := f) (.inl ⟨e.dst, γ_dst⟩)).val ≤
            (FiniteModelTheory.cfiColorKey (f := f) (.inl ⟨w, γ⟩)).val := by
        simpa [hvv] using hall (.inl ⟨e.dst, γ_dst⟩) hdst_edge
      rw [FiniteModelTheory.cfiColorKey_inl, FiniteModelTheory.cfiColorKey_inl] at hdst_le
      have hw_or : w = e.src ∨ w = e.dst := by
        simp only [FiniteModelTheory.mkEdge] at hmk
        split_ifs at hmk
        · exact Or.inl (congrArg FiniteModelTheory.EdgeIdx.src hmk)
        · exact Or.inr (congrArg FiniteModelTheory.EdgeIdx.dst hmk)
      have hw : w = e.dst := by
        rcases hw_or with rfl | rfl
        · exact absurd (lt_of_le_of_lt hdst_le e.lt) (lt_irrefl _)
        · rfl
      subst hw
      exact ⟨γ, rfl, hve⟩
  · rintro ⟨γ, hv_eq, hve⟩
    refine ⟨by rw [hv_eq]; exact hve, fun z' hz' ↦ ?_⟩
    cases hz'val : z' with
    | inr _ =>
      rw [hz'val] at hz'
      exact absurd hz' (FiniteModelTheory.cfiEdge_inr_inr _ _)
    | inl p =>
      rcases p with ⟨w, γ'⟩
      subst hz'val
      obtain ⟨u, hmk, _⟩ := (FiniteModelTheory.cfiEdge_inl_inr _ _ _ _).1 hz'
      rw [hv_eq, FiniteModelTheory.cfiColorKey_inl, FiniteModelTheory.cfiColorKey_inl]
      have hw_or : w = e.src ∨ w = e.dst := by
        simp only [FiniteModelTheory.mkEdge] at hmk
        split_ifs at hmk
        · exact Or.inl (congrArg FiniteModelTheory.EdgeIdx.src hmk)
        · exact Or.inr (congrArg FiniteModelTheory.EdgeIdx.dst hmk)
      rcases hw_or with rfl | rfl
      · exact le_of_lt e.lt
      · exact le_rfl

private theorem abEdgeLE_iff {ext : FiniteModelTheory.LogicExt} {Γ : List (ℕ × ℕ)}
    {α β : Type} (m i : ℕ) (hm : 3 ≤ m) (f : Fin m → ZMod (2 ^ i))
    (ρ : FiniteModelTheory.RelEnv Γ (FiniteModelTheory.cfiStruct m i f).A)
    (vE : α → (FiniteModelTheory.cfiStruct m i f).A)
    (vN : β → FiniteModelTheory.NumSort (FiniteModelTheory.cfiStruct m i f).A)
    {x y : α} {e₁ e₂ : FiniteModelTheory.EdgeIdx m} {c₁ c₂ : ZMod (2 ^ i)}
    (hx : vE x = .inr ⟨e₁, c₁⟩) (hy : vE y = .inr ⟨e₂, c₂⟩) :
    (abEdgeLE (ext := ext) x y).Realize (FiniteModelTheory.cfiStruct m i f) ρ vE vN ↔
      e₁.src < e₂.src ∨ (e₁.src = e₂.src ∧ e₁.dst ≤ e₂.dst) := by
  simp only [abEdgeLE, FiniteModelTheory.Formula.realize_exE,
    FiniteModelTheory.Formula.realize_conj, FiniteModelTheory.Formula.realize_disj]
  constructor
  · rintro ⟨v₁, v₂, hv1, hv2, hord⟩
    rw [abLoVert_iff m i hm f _ _ _ (e := e₁) (c := c₁) (by simpa using hx)] at hv1
    rw [abLoVert_iff m i hm f _ _ _ (e := e₂) (c := c₂) (by simpa using hy)] at hv2
    rcases hv1 with ⟨γ₁, hv₁_eq, _⟩
    rcases hv2 with ⟨γ₂, hv₂_eq, _⟩
    dsimp only [Option.elim] at hv₁_eq hv₂_eq
    simp only [abStrictPreord, abSameColor, FiniteModelTheory.Formula.realize_conj,
      FiniteModelTheory.Formula.realize_neg, abPreord_realize, Option.elim] at hord
    rcases hord with ⟨hle, hnle⟩ | ⟨⟨hle1, hle2⟩, ⟨w₁, w₂, hw1, hw2, hwle⟩⟩
    · rw [hv₁_eq, hv₂_eq, FiniteModelTheory.cfiColorKey_inl, FiniteModelTheory.cfiColorKey_inl]
        at hle hnle
      exact Or.inl (lt_of_le_not_ge hle hnle)
    · rw [hv₁_eq, hv₂_eq, FiniteModelTheory.cfiColorKey_inl, FiniteModelTheory.cfiColorKey_inl]
        at hle1 hle2
      have hsrc : e₁.src = e₂.src := Fin.ext (le_antisymm hle1 hle2)
      rw [abHiVert_iff m i hm f _ _ _ (e := e₁) (c := c₁) (by simpa using hx)] at hw1
      rw [abHiVert_iff m i hm f _ _ _ (e := e₂) (c := c₂) (by simpa using hy)] at hw2
      rcases hw1 with ⟨δ₁, hw₁_eq, _⟩
      rcases hw2 with ⟨δ₂, hw₂_eq, _⟩
      dsimp only [Option.elim] at hw₁_eq hw₂_eq
      rw [hw₁_eq, hw₂_eq, FiniteModelTheory.cfiColorKey_inl, FiniteModelTheory.cfiColorKey_inl]
        at hwle
      exact Or.inr ⟨hsrc, hwle⟩
  · intro hle
    obtain ⟨γ₁, hγ₁⟩ := (exists_vertGadget_with_edge hm f e₁ c₁).1
    obtain ⟨γ₂, hγ₂⟩ := (exists_vertGadget_with_edge hm f e₂ c₂).1
    refine ⟨.inl ⟨e₁.src, γ₁⟩, .inl ⟨e₂.src, γ₂⟩, ?_, ?_, ?_⟩
    · rw [abLoVert_iff m i hm f _ _ _ (e := e₁) (c := c₁) (by dsimp only [Option.elim]; exact hx)]
      exact ⟨γ₁, rfl, hγ₁⟩
    · rw [abLoVert_iff m i hm f _ _ _ (e := e₂) (c := c₂) (by dsimp only [Option.elim]; exact hy)]
      exact ⟨γ₂, rfl, hγ₂⟩
    · simp only [abStrictPreord, abSameColor, FiniteModelTheory.Formula.realize_conj,
        FiniteModelTheory.Formula.realize_neg, abPreord_realize, Option.elim,
        FiniteModelTheory.cfiColorKey_inl]
      rcases hle with hlt | ⟨hsrc, hdst⟩
      · exact Or.inl ⟨le_of_lt hlt, not_le_of_gt hlt⟩
      · right
        refine ⟨⟨by simp [hsrc], by simp [hsrc]⟩, ?_⟩
        obtain ⟨δ₁, hδ₁⟩ := (exists_vertGadget_with_edge hm f e₁ c₁).2
        obtain ⟨δ₂, hδ₂⟩ := (exists_vertGadget_with_edge hm f e₂ c₂).2
        refine ⟨.inl ⟨e₁.dst, δ₁⟩, .inl ⟨e₂.dst, δ₂⟩, ?_, ?_, ?_⟩
        · rw [abHiVert_iff m i hm f _ _ _ (e := e₁) (c := c₁)
            (by dsimp only [Option.elim]; exact hx)]
          exact ⟨δ₁, rfl, hδ₁⟩
        · rw [abHiVert_iff m i hm f _ _ _ (e := e₂) (c := c₂)
            (by dsimp only [Option.elim]; exact hy)]
          exact ⟨δ₂, rfl, hδ₂⟩
        · simp only [FiniteModelTheory.cfiColorKey_inl]
          exact hdst

private theorem realize_cfiRelToAbelianFormula_iff {ext : FiniteModelTheory.LogicExt}
    (m i : ℕ) (hm : 3 ≤ m) (hi : 1 ≤ i) (f : Fin m → ZMod (2 ^ i)) {Γ : List (ℕ × ℕ)}
    (r : CFIRel) (ρ : FiniteModelTheory.RelEnv Γ (FiniteModelTheory.cfiStruct m i f).A)
    (vE : Fin 2 → (FiniteModelTheory.cfiStruct m i f).A)
    (vN : Empty → FiniteModelTheory.NumSort (FiniteModelTheory.cfiStruct m i f).A) :
    (cfiRelToAbelianFormula (ext := ext) r).Realize
        (FiniteModelTheory.cfiStruct m i f) ρ vE vN ↔
      match r with
      | .inc => FiniteModelTheory.cfiEdge (vE 0) (vE 1)
      | .cyc => ∃ e c, vE 0 = .inr ⟨e, c⟩ ∧ vE 1 = .inr ⟨e, c + 1⟩
      | .preord =>
          match vE 0, vE 1 with
          | .inl ⟨v₁, _⟩, .inl ⟨v₂, _⟩ => v₁ ≤ v₂
          | .inl _, .inr _ => True
          | .inr _, .inl _ => False
          | .inr ⟨e₁, _⟩, .inr ⟨e₂, _⟩ =>
              e₁.src < e₂.src ∨ (e₁.src = e₂.src ∧ e₁.dst ≤ e₂.dst) := by
  have hm2 : 2 ≤ m := by omega
  cases r with
  | inc => exact abEdge_realize m i f ρ vE vN 0 1
  | cyc =>
    simp only [cfiRelToAbelianFormula, FiniteModelTheory.Formula.realize_conj,
      FiniteModelTheory.Formula.realize_neg, abIsVertex_realize,
      FiniteModelTheory.Formula.realize_exN]
    constructor
    · rintro ⟨h0, h1, c, j, hj1, hphi⟩
      rw [abIsOne_realize m i hm2 f _ _ _ none] at hj1
      have hj1' : j.val = 1 := hj1
      cases hx0 : vE 0 with
      | inl _ => simp [hx0] at h0
      | inr p0 =>
        rcases p0 with ⟨e, a⟩
        have hphi' := (FiniteModelTheory.cfiStruct_phi_iff _ _).1 hphi
        rcases hphi' with ⟨_, _, _, _, _, hbad, _⟩ |
          ⟨e', a', b', _, hlt, hx0', hx1', hb⟩
        · have h0_eq : vE 0 = .inl ⟨_, _⟩ := hbad
          rw [hx0] at h0_eq
          cases h0_eq
        · have hx0'' : (Sum.inr (e, a) : (FiniteModelTheory.cfiStruct m i f).A) =
              Sum.inr (e', a') := hx0.symm.trans hx0'
          have hx1'' : vE 1 = Sum.inr (e', b') := hx1'
          rcases Prod.mk.inj (Sum.inr.inj hx0'') with ⟨rfl, rfl⟩
          refine ⟨e, a, rfl, ?_⟩
          rw [hx1'', hb]
          change Sum.inr (e, a + (j.val : ZMod (2 ^ i))) = Sum.inr (e, a + 1)
          rw [hj1', Nat.cast_one]
    · rintro ⟨e, c, hx0, hx1⟩
      refine ⟨by simp [hx0], by simp [hx1], ?_⟩
      have hcard_ge : m + Fintype.card (FiniteModelTheory.EdgeIdx m) ≤
          Fintype.card (FiniteModelTheory.CFIElem m (2 ^ i) f) := by
        rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, ZMod.card]
        have hsum_v :
            m ≤ ∑ v : Fin m, Fintype.card (FiniteModelTheory.VertGadget m (2 ^ i) f v) := by
          calc m = ∑ _ : Fin m, 1 := by simp
            _ ≤ ∑ v : Fin m, Fintype.card (FiniteModelTheory.VertGadget m (2 ^ i) f v) :=
                Finset.sum_le_sum fun v _ ↦
                  Fintype.card_pos_iff.2 (FiniteModelTheory.nonempty_vertGadget hm2 f v)
        have hpos_q : 1 ≤ 2 ^ i := Nat.one_le_two_pow
        have hprod_e : Fintype.card (FiniteModelTheory.EdgeIdx m) ≤
            Fintype.card (FiniteModelTheory.EdgeIdx m) * 2 ^ i :=
          Nat.le_mul_of_pos_right _ hpos_q
        exact Nat.add_le_add hsum_v hprod_e
      have hc_lt : m + (Fintype.equivFin (FiniteModelTheory.EdgeIdx m) e).val <
          Fintype.card (FiniteModelTheory.cfiStruct m i f).A + 1 := by
        have h1 := (Fintype.equivFin (FiniteModelTheory.EdgeIdx m) e).isLt
        change m + _ < Fintype.card (FiniteModelTheory.CFIElem m (2 ^ i) f) + 1
        omega
      have hj_lt : 1 < Fintype.card (FiniteModelTheory.cfiStruct m i f).A + 1 := by
        change 1 < Fintype.card (FiniteModelTheory.CFIElem m (2 ^ i) f) + 1
        have he_pos : 0 < Fintype.card (FiniteModelTheory.EdgeIdx m) := by
          rw [Fintype.card_pos_iff]
          exact ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.mk_lt_mk.2 Nat.zero_lt_one⟩⟩
        omega
      refine ⟨⟨m + (Fintype.equivFin (FiniteModelTheory.EdgeIdx m) e).val, hc_lt⟩,
        ⟨1, hj_lt⟩, ?_, ?_⟩
      · rw [abIsOne_realize m i hm2 f _ _ _ none]
        rfl
      · apply (FiniteModelTheory.cfiStruct_phi_iff _ _).2
        right
        refine ⟨e, c, c + 1, rfl, Nat.one_lt_two_pow (by omega), ?_, ?_, ?_⟩
        · change vE 0 = _; exact hx0
        · change vE 1 = _; exact hx1
        · change c + 1 = c + ((1 : ℕ) : ZMod (2 ^ i))
          rw [Nat.cast_one]
  | preord =>
    simp only [cfiRelToAbelianFormula, FiniteModelTheory.Formula.realize_disj,
      FiniteModelTheory.Formula.realize_conj, FiniteModelTheory.Formula.realize_neg,
      abIsVertex_realize, abPreord_realize]
    cases hx0 : vE 0 with
    | inl p₁ =>
      rcases p₁ with ⟨v₁, α₁⟩
      cases hx1 : vE 1 with
      | inl p₂ =>
        rcases p₂ with ⟨v₂, α₂⟩
        simp [FiniteModelTheory.cfiColorKey_inl]
      | inr _ => simp
    | inr p₁ =>
      rcases p₁ with ⟨e₁, c₁⟩
      cases hx1 : vE 1 with
      | inl _ => simp
      | inr p₂ =>
        rcases p₂ with ⟨e₂, c₂⟩
        simp only [Sum.isLeft_inr, Bool.false_eq_true, not_false_eq_true, true_and, and_true,
          false_and, false_or]
        exact abEdgeLE_iff m i hm f ρ vE vN hx0 hx1

private theorem realize_cfiRelToAbelianFormula {ext : FiniteModelTheory.LogicExt}
    (m i : ℕ) (hm : 3 ≤ m) (hi : 1 ≤ i) (f : Fin m → ZMod (2 ^ i)) {Γ : List (ℕ × ℕ)}
    (r : CFIRel) (ρ : FiniteModelTheory.RelEnv Γ (FiniteModelTheory.cfiStruct m i f).A)
    (vE : Fin 2 → (FiniteModelTheory.cfiStruct m i f).A)
    (vN : Empty → FiniteModelTheory.NumSort (FiniteModelTheory.cfiStruct m i f).A) :
    (cfiRelToAbelianFormula (ext := ext) r).Realize
        (FiniteModelTheory.cfiStruct m i f) ρ vE vN ↔
      (vE, Fin.elim0) ∈ (translatedCFIStruct m i f).relMap r := by
  have h1 := realize_cfiRelToAbelianFormula_iff (ext := ext) m i hm hi f r ρ vE vN
  have h2 := realize_cfiRelToAbelianFormula_iff (ext := .fpRk) m i hm hi f r
    FiniteModelTheory.RelEnv.empty vE Empty.elim
  exact h1.trans h2.symm

private theorem realize_cfiToAbelianFormula {ext : FiniteModelTheory.LogicExt}
    (m i : ℕ) (hm : 3 ≤ m) (hi : 1 ≤ i) (f : Fin m → ZMod (2 ^ i)) :
    ∀ {Γ : List (ℕ × ℕ)} {α β : Type}
      (φ : FiniteModelTheory.Formula cfiTypedSig ext Γ α β)
      (ρ : FiniteModelTheory.RelEnv Γ (FiniteModelTheory.cfiStruct m i f).A)
      (vE : α → (FiniteModelTheory.cfiStruct m i f).A)
      (vN : β → FiniteModelTheory.NumSort (FiniteModelTheory.cfiStruct m i f).A),
      (cfiToAbelianFormula φ).Realize (FiniteModelTheory.cfiStruct m i f) ρ vE vN ↔
        φ.Realize (translatedCFIStruct m i f) ρ vE vN := by
  intro Γ α β φ
  induction φ with
  | eqE _ _ | eqN _ _ | leN _ _ | relVar _ _ _ => intros; rfl
  | rel r aE aN =>
    intro ρ vE vN
    simp only [cfiToAbelianFormula, FiniteModelTheory.Formula.realize_relabel]
    rw [FiniteModelTheory.Formula.realize_rel]
    have hrel := realize_cfiRelToAbelianFormula (ext := ext) m i hm hi f r ρ (vE ∘ aE)
      (vN ∘ Empty.elim)
    have heq : (vN ∘ aN : Fin (cfiTypedSig.arity r).2 →
        FiniteModelTheory.NumSort (FiniteModelTheory.cfiStruct m i f).A) = Fin.elim0 := by
      funext j; exact Fin.elim0 j
    rw [heq]
    exact hrel
  | neg _ ih => intro ρ vE vN; exact not_congr (ih ρ vE vN)
  | conj _ _ ih₁ ih₂ => intro ρ vE vN; exact and_congr (ih₁ ρ vE vN) (ih₂ ρ vE vN)
  | exE _ ih => intro ρ vE vN; exact exists_congr fun a ↦ ih ρ _ vN
  | exN _ ih => intro ρ vE vN; exact exists_congr fun n ↦ ih ρ vE _
  | count φ μ ih =>
    intro ρ vE vN
    simp only [cfiToAbelianFormula, FiniteModelTheory.Formula.realize_count]
    have hsub :
        {a : (FiniteModelTheory.cfiStruct m i f).A //
          (cfiToAbelianFormula φ).Realize (FiniteModelTheory.cfiStruct m i f) ρ
            (Option.elim · a vE) vN} =
        {a : (translatedCFIStruct m i f).A //
          φ.Realize (translatedCFIStruct m i f) ρ (Option.elim · a vE) vN} := by
      congr 1; funext a; exact propext (ih ρ _ vN)
    rw [hsub]
  | ifp e n body aE aN ih =>
    intro ρ vE vN
    simp only [cfiToAbelianFormula, FiniteModelTheory.Formula.realize_ifp]
    have heq :
        (fun R : Set (FiniteModelTheory.Tuple (FiniteModelTheory.cfiStruct m i f).A (e, n)) ↦
          {t : FiniteModelTheory.Tuple (FiniteModelTheory.cfiStruct m i f).A (e, n) |
            (cfiToAbelianFormula body).Realize (FiniteModelTheory.cfiStruct m i f)
              (FiniteModelTheory.RelEnv.cons R ρ) (Sum.elim vE t.1) (Sum.elim vN t.2)}) =
        (fun R : Set (FiniteModelTheory.Tuple (translatedCFIStruct m i f).A (e, n)) ↦
          {t : FiniteModelTheory.Tuple (translatedCFIStruct m i f).A (e, n) |
            body.Realize (translatedCFIStruct m i f)
              (FiniteModelTheory.RelEnv.cons R ρ) (Sum.elim vE t.1) (Sum.elim vN t.2)}) := by
      funext R; ext t; exact ih (FiniteModelTheory.RelEnv.cons R ρ) _ _
    rw [heq]
  | ord h pe pn se sn body aN ih =>
    intro ρ vE vN
    simp only [cfiToAbelianFormula, FiniteModelTheory.Formula.realize_ord]
    have heq :
        (fun p : FiniteModelTheory.Tuple (FiniteModelTheory.cfiStruct m i f).A (pe, pn) ↦
          {st : FiniteModelTheory.Tuple (FiniteModelTheory.cfiStruct m i f).A (se, sn) ×
              FiniteModelTheory.Tuple (FiniteModelTheory.cfiStruct m i f).A (se, sn) |
            (cfiToAbelianFormula body).Realize (FiniteModelTheory.cfiStruct m i f) ρ
              (Sum.elim (Sum.elim vE p.1) (Sum.elim st.1.1 st.2.1))
              (Sum.elim (Sum.elim vN p.2) (Sum.elim st.1.2 st.2.2))}) =
        (fun p : FiniteModelTheory.Tuple (translatedCFIStruct m i f).A (pe, pn) ↦
          {st : FiniteModelTheory.Tuple (translatedCFIStruct m i f).A (se, sn) ×
              FiniteModelTheory.Tuple (translatedCFIStruct m i f).A (se, sn) |
            body.Realize (translatedCFIStruct m i f) ρ
              (Sum.elim (Sum.elim vE p.1) (Sum.elim st.1.1 st.2.1))
              (Sum.elim (Sum.elim vN p.2) (Sum.elim st.1.2 st.2.2))}) := by
      funext p; ext st; exact ih ρ _ _
    rw [heq]
  | rk h xe xn ye yn mn body piA outA ih =>
    intro ρ vE vN
    simp only [cfiToAbelianFormula, FiniteModelTheory.Formula.realize_rk]
    have hset :
        {q : FiniteModelTheory.Tuple (FiniteModelTheory.cfiStruct m i f).A (xe, xn) ×
            FiniteModelTheory.Tuple (FiniteModelTheory.cfiStruct m i f).A (ye, yn) × ℕ |
          ∃ m₀, FiniteModelTheory.radixVal (Fintype.card (FiniteModelTheory.cfiStruct m i f).A + 1)
              m₀ = q.2.2 ∧
            (cfiToAbelianFormula body).Realize (FiniteModelTheory.cfiStruct m i f) ρ
              (Sum.elim (Sum.elim vE q.1.1) q.2.1.1)
              (Sum.elim (Sum.elim (Sum.elim vN q.1.2) q.2.1.2) m₀)} =
        {q | ∃ m₀, FiniteModelTheory.radixVal (Fintype.card (translatedCFIStruct m i f).A + 1)
              m₀ = q.2.2 ∧
            body.Realize (translatedCFIStruct m i f) ρ
              (Sum.elim (Sum.elim vE q.1.1) q.2.1.1)
              (Sum.elim (Sum.elim (Sum.elim vN q.1.2) q.2.1.2) m₀)} := by
      ext q; refine exists_congr fun m₀ ↦ and_congr Iff.rfl (ih ρ _ _)
    simp only [hset]

private def edgeToEdgeIdx {m : ℕ} (e : CFIEdge (⊤ : SimpleGraph (Fin m))) :
    FiniteModelTheory.EdgeIdx m :=
  ⟨e.1.1, e.1.2, e.2.1⟩

private def edgeIdxToEdge {m : ℕ} (e : FiniteModelTheory.EdgeIdx m) :
    CFIEdge (⊤ : SimpleGraph (Fin m)) :=
  ⟨(e.src, e.dst), e.lt, ne_of_lt e.lt⟩

private def nbrEquivIncident (m : ℕ) (v : Fin m) :
    FiniteModelTheory.Nbr m v ≃
      { e : CFIEdge (⊤ : SimpleGraph (Fin m)) //
        e ∈ incidentEdges (⊤ : SimpleGraph (Fin m)) v } where
  toFun u :=
    if h : v < u.1 then
      ⟨⟨(v, u.1), h, ne_of_lt h⟩, mem_incidentEdges_lo _⟩
    else
      ⟨⟨(u.1, v), lt_of_le_of_ne (not_lt.1 h) u.2, u.2⟩, mem_incidentEdges_hi _⟩
  invFun e :=
    if h : e.1.1.1 = v then ⟨e.1.1.2, fun heq ↦ ne_of_gt e.1.2.1 (heq.trans h.symm)⟩
    else ⟨e.1.1.1, by
      rcases mem_incidentEdges_iff.1 e.2 with h1 | h2
      · exact (h h1).elim
      · exact fun heq ↦ ne_of_lt e.1.2.1 (heq.trans h2.symm)⟩
  left_inv u := by
    dsimp only
    by_cases h1 : v < u.1
    · simp [h1]
    · simp [h1, u.2]
  right_inv e := by
    apply Subtype.ext
    dsimp only
    by_cases h1 : e.1.1.1 = v
    · have hlt : v < e.1.1.2 := lt_of_eq_of_lt h1.symm e.1.2.1
      simp only [h1, ↓reduceDIte, hlt]
      exact Subtype.ext (Prod.ext h1.symm rfl)
    · have h2 : e.1.1.2 = v := (mem_incidentEdges_iff.1 e.2).resolve_left h1
      have hnlt : ¬ v < e.1.1.1 := not_lt_of_gt (lt_of_lt_of_eq e.1.2.1 h2)
      simp only [h1, ↓reduceDIte, hnlt]
      exact Subtype.ext (Prod.ext rfl h2.symm)

private def vertexTwistOfEdge {m i : ℕ}
    (g : CFIEdge (⊤ : SimpleGraph (Fin m)) → ZMod (2 ^ i)) (v : Fin m) : ZMod (2 ^ i) :=
  ∑ u : FiniteModelTheory.Nbr m v,
    if h : v < u.1 then g ⟨(v, u.1), h, ne_of_lt h⟩ else 0

private theorem vertexTwistOfEdge_zero (m i : ℕ) :
    vertexTwistOfEdge (fun _ : CFIEdge (⊤ : SimpleGraph (Fin m)) ↦ (0 : ZMod (2 ^ i))) = 0 := by
  funext v
  simp [vertexTwistOfEdge]

private theorem vertexTwistOfEdge_single_zero_one {m i : ℕ} (hm : 2 ≤ m) :
    let e₀ : CFIEdge (⊤ : SimpleGraph (Fin m)) :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
        Fin.mk_lt_mk.2 Nat.zero_lt_one, Fin.ne_of_val_ne Nat.zero_ne_one⟩
    vertexTwistOfEdge (Pi.single e₀ ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i))) =
      FiniteModelTheory.twistAt i ⟨0, by omega⟩ := by
  intro e₀
  funext v
  dsimp only [vertexTwistOfEdge, FiniteModelTheory.twistAt]
  by_cases hv : v = ⟨0, by omega⟩
  · subst hv
    let u₁ : FiniteModelTheory.Nbr m ⟨0, by omega⟩ :=
      ⟨⟨1, by omega⟩, Fin.ne_of_val_ne Nat.one_ne_zero⟩
    rw [Finset.sum_eq_single u₁]
    · simp [u₁, e₀]
    · intro u _ hu
      split_ifs with hlt
      · have hne : (⟨(⟨0, by omega⟩, u.1), hlt, ne_of_lt hlt⟩ :
            CFIEdge (⊤ : SimpleGraph (Fin m))) ≠ e₀ := by
          intro heq
          apply hu
          apply Subtype.ext
          exact congrArg (fun x : CFIEdge (⊤ : SimpleGraph (Fin m)) ↦ x.1.2) heq
        exact Pi.single_eq_of_ne hne _
      · rfl
    · intro hnot; exact (hnot (Finset.mem_univ u₁)).elim
  · simp only [hv, ↓reduceIte]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    split_ifs with hlt
    · have hne : (⟨(v, u.1), hlt, ne_of_lt hlt⟩ :
          CFIEdge (⊤ : SimpleGraph (Fin m))) ≠ e₀ := by
        intro heq
        exact hv (congrArg (fun x : CFIEdge (⊤ : SimpleGraph (Fin m)) ↦ x.1.1) heq)
      exact Pi.single_eq_of_ne hne _
    · rfl

private noncomputable def cfiStructIsoTranslated {m i : ℕ} (hm : 3 ≤ m) (hi : 1 ≤ i)
    (g : CFIEdge (⊤ : SimpleGraph (Fin m)) → ZMod (2 ^ i)) :
    FiniteModelTheory.TwoSortedIso
      (CFIStruct.toTwoSorted (⊤ : SimpleGraph (Fin m)) g)
      (translatedCFIStruct m i (vertexTwistOfEdge g)) := by
  classical
  let G : SimpleGraph (Fin m) := ⊤
  let f := vertexTwistOfEdge g
  let toVert : ∀ v : Fin m,
      { a : { e : CFIEdge G // e ∈ incidentEdges G v } → ZMod (2 ^ i) // ∑ e, a e = 0 } →
      FiniteModelTheory.VertGadget m (2 ^ i) f v := fun v ⟨a, ha⟩ ↦
    ⟨fun u ↦
      if h : v < u.1 then
        a ⟨⟨(v, u.1), h, ne_of_lt h⟩, mem_incidentEdges_lo _⟩ + g ⟨(v, u.1), h, ne_of_lt h⟩
      else
        -a ⟨⟨(u.1, v), lt_of_le_of_ne (not_lt.1 h) u.2, u.2⟩, mem_incidentEdges_hi _⟩, by
      rw [FiniteModelTheory.vertSum_eq_sum]
      have hterm : ∀ u : FiniteModelTheory.Nbr m v,
          (if v < u.1 then
            (if h : v < u.1 then
              a ⟨⟨(v, u.1), h, ne_of_lt h⟩, mem_incidentEdges_lo _⟩ + g ⟨(v, u.1), h, ne_of_lt h⟩
            else
              -a ⟨⟨(u.1, v), lt_of_le_of_ne (not_lt.1 h) u.2, u.2⟩, mem_incidentEdges_hi _⟩)
          else
            -(if h : v < u.1 then
              a ⟨⟨(v, u.1), h, ne_of_lt h⟩, mem_incidentEdges_lo _⟩ + g ⟨(v, u.1), h, ne_of_lt h⟩
            else
              -a ⟨⟨(u.1, v), lt_of_le_of_ne (not_lt.1 h) u.2, u.2⟩, mem_incidentEdges_hi _⟩)) =
            a (nbrEquivIncident m v u) +
              (if h : v < u.1 then g ⟨(v, u.1), h, ne_of_lt h⟩ else 0) := by
        intro u
        by_cases hlt : v < u.1
        · simp [hlt, nbrEquivIncident]
        · simp [hlt, nbrEquivIncident]
      simp_rw [hterm, Finset.sum_add_distrib]
      have ha_nbr : (∑ u : FiniteModelTheory.Nbr m v, a (nbrEquivIncident m v u)) = 0 := by
        rw [Equiv.sum_comp (nbrEquivIncident m v) a]
        exact ha
      rw [ha_nbr, zero_add]
      rfl⟩
  let fromVert : ∀ v : Fin m,
      FiniteModelTheory.VertGadget m (2 ^ i) f v →
      { a : { e : CFIEdge G // e ∈ incidentEdges G v } → ZMod (2 ^ i) // ∑ e, a e = 0 } :=
    fun v ⟨α, hα⟩ ↦
      ⟨fun e ↦
        if h : e.1.1.1 = v then
          α ⟨e.1.1.2, fun heq ↦ ne_of_gt e.1.2.1 (heq.trans h.symm)⟩ - g e.1
        else -α ⟨e.1.1.1, by
          rcases mem_incidentEdges_iff.1 e.2 with h1 | h2
          · exact (h h1).elim
          · exact fun heq ↦ ne_of_lt e.1.2.1 (heq.trans h2.symm)⟩, by
        rw [← Equiv.sum_comp (nbrEquivIncident m v)]
        have hterm : ∀ u : FiniteModelTheory.Nbr m v,
            (if h : (nbrEquivIncident m v u).1.1.1 = v then
              α ⟨(nbrEquivIncident m v u).1.1.2,
                fun heq ↦ ne_of_gt (nbrEquivIncident m v u).1.2.1 (heq.trans h.symm)⟩ -
                  g (nbrEquivIncident m v u).1
            else
              -α ⟨(nbrEquivIncident m v u).1.1.1, by
                rcases mem_incidentEdges_iff.1 (nbrEquivIncident m v u).2 with h1 | h2
                · exact (h h1).elim
                · exact fun heq ↦
                    ne_of_lt (nbrEquivIncident m v u).1.2.1 (heq.trans h2.symm)⟩) =
              (if v < u.1 then α u else -α u) -
                (if h : v < u.1 then g ⟨(v, u.1), h, ne_of_lt h⟩ else 0) := by
          intro u
          by_cases hlt : v < u.1
          · simp [nbrEquivIncident, hlt]
          · have hne : u.1 ≠ v := u.2
            simp [nbrEquivIncident, hlt, hne]
        simp_rw [hterm, Finset.sum_sub_distrib]
        change FiniteModelTheory.vertSum α - vertexTwistOfEdge g v = 0
        rw [hα, sub_self]⟩
  let eqv : CFIStruct G g ≃ (FiniteModelTheory.cfiStruct m i f).A :=
    { toFun := fun ⟨x⟩ ↦
        match x with
        | .vertex v a ha => .inl ⟨v, toVert v ⟨a, ha⟩⟩
        | .edge e c => .inr ⟨edgeToEdgeIdx e, c⟩
      invFun := fun
        | .inl ⟨v, α⟩ => ⟨.vertex v (fromVert v α).1 (fromVert v α).2⟩
        | .inr ⟨e, c⟩ => ⟨.edge (edgeIdxToEdge e) c⟩
      left_inv := fun ⟨x⟩ ↦ by
        cases x with
        | vertex v a ha =>
          dsimp only
          have ha_eq : fromVert v (toVert v ⟨a, ha⟩) = ⟨a, ha⟩ := by
            apply Subtype.ext
            funext e
            dsimp only [fromVert, toVert]
            by_cases h1 : e.1.1.1 = v
            · have hlt : v < e.1.1.2 := lt_of_eq_of_lt h1.symm e.1.2.1
              simp only [h1, ↓reduceDIte, hlt]
              have he_eq : (⟨(v, e.1.1.2), hlt, ne_of_lt hlt⟩ : CFIEdge G) = e.1 :=
                Subtype.ext (Prod.ext h1.symm rfl)
              simp only [he_eq]
              ring
            · have h2 : e.1.1.2 = v := (mem_incidentEdges_iff.1 e.2).resolve_left h1
              have hlt' : e.1.1.1 < v := lt_of_lt_of_eq e.1.2.1 h2
              have hnlt : ¬ v < e.1.1.1 := not_lt_of_gt hlt'
              simp only [h1, ↓reduceDIte, hnlt]
              have he_eq : (⟨(e.1.1.1, v), hlt', ne_of_lt hlt'⟩ : CFIEdge G) = e.1 :=
                Subtype.ext (Prod.ext rfl h2.symm)
              simp [he_eq]
          exact congrArg (fun p :
              { a : { e : CFIEdge G // e ∈ incidentEdges G v } → ZMod (2 ^ i) // ∑ e, a e = 0 } ↦
              (⟨.vertex v p.1 p.2⟩ : CFIStruct G g)) ha_eq
        | edge e c => rfl
      right_inv := fun x ↦ by
        cases x with
        | inl p =>
          rcases p with ⟨v, α⟩
          dsimp only
          have hα_eq : toVert v (fromVert v α) = α := by
            apply Subtype.ext
            funext u
            dsimp only [toVert, fromVert]
            by_cases hlt : v < u.1
            · simp [hlt]
            · simp [hlt, ne_of_lt (lt_of_le_of_ne (not_lt.1 hlt) u.2)]
          exact congrArg
            (fun x : FiniteModelTheory.VertGadget m (2 ^ i) f v ↦
              (Sum.inl ⟨v, x⟩ : (FiniteModelTheory.cfiStruct m i f).A))
            hα_eq
        | inr p => rfl }
  refine { toEquiv := eqv, map_rel_iff' := fun r xs ns ↦ ?_ }
  change ((eqv ∘ xs, Fin.elim0) ∈ (translatedCFIStruct m i f).relMap r) ↔
    ((xs, ns) ∈ (CFIStruct.toTwoSorted G g).relMap r)
  have hrel := realize_cfiRelToAbelianFormula_iff (ext := .fpRk) m i hm hi f r
    FiniteModelTheory.RelEnv.empty (eqv ∘ xs) Empty.elim
  change (cfiRelToAbelianFormula (ext := .fpRk) r).Realize
      (FiniteModelTheory.cfiStruct m i f) FiniteModelTheory.RelEnv.empty
      (eqv ∘ xs) Empty.elim ↔ _
  rw [hrel]
  cases r with
  | inc =>
    change FiniteModelTheory.cfiEdge (eqv (xs 0)) (eqv (xs 1)) ↔
      cfiInc g (xs 0).val (xs 1).val
    rcases xs 0 with ⟨x0⟩
    rcases xs 1 with ⟨x1⟩
    cases x0 <;> cases x1
    · change FiniteModelTheory.cfiEdge (Sum.inl _) (Sum.inl _) ↔
        cfiInc g (.vertex _ _ _) (.vertex _ _ _)
      rw [cfiInc_iff]
      constructor
      · intro hbad; exact absurd hbad (FiniteModelTheory.cfiEdge_inl_inl _ _)
      · rintro ⟨_, _, _, _, _, _, h2, _⟩; cases h2
    · rename_i v a ha e c
      change FiniteModelTheory.cfiEdge (Sum.inl ⟨v, toVert v ⟨a, ha⟩⟩)
          (Sum.inr ⟨edgeToEdgeIdx e, c⟩) ↔
        cfiInc g (.vertex v a ha) (.edge e c)
      rw [FiniteModelTheory.cfiEdge_inl_inr, cfiInc_iff]
      constructor
      · rintro ⟨u, hmk, hval⟩
        refine ⟨v, a, ha, e, c, rfl, rfl, ?_⟩
        by_cases hlt : v < u.1
        · have hlo : e.1.1 = v := by
            have h := congrArg FiniteModelTheory.EdgeIdx.src hmk
            exact (by simpa [FiniteModelTheory.mkEdge, hlt, edgeToEdgeIdx] using h :
              v = e.1.1).symm
          have hu_eq : u.1 = e.1.2 := by
            have h := congrArg FiniteModelTheory.EdgeIdx.dst hmk
            simpa [FiniteModelTheory.mkEdge, hlt, edgeToEdgeIdx] using h
          refine Or.inl ⟨hlo, ?_⟩
          have hval' : a ⟨⟨(v, u.1), hlt, ne_of_lt hlt⟩, mem_incidentEdges_lo _⟩ +
              g ⟨(v, u.1), hlt, ne_of_lt hlt⟩ = c := by
            simpa [toVert, hlt] using hval
          have he_eq : (⟨(v, u.1), hlt, ne_of_lt hlt⟩ : CFIEdge G) = e :=
            Subtype.ext (Prod.ext hlo.symm hu_eq)
          simpa [he_eq] using hval'
        · have hhi : e.1.2 = v := by
            have h := congrArg FiniteModelTheory.EdgeIdx.dst hmk
            exact (by simpa [FiniteModelTheory.mkEdge, hlt, edgeToEdgeIdx] using h :
              v = e.1.2).symm
          have hu_eq : u.1 = e.1.1 := by
            have h := congrArg FiniteModelTheory.EdgeIdx.src hmk
            simpa [FiniteModelTheory.mkEdge, hlt, edgeToEdgeIdx] using h
          refine Or.inr ⟨hhi, ?_⟩
          have hval' : -a ⟨⟨(u.1, v), lt_of_le_of_ne (not_lt.1 hlt) u.2, u.2⟩,
              mem_incidentEdges_hi _⟩ = c := by
            simpa [toVert, hlt] using hval
          have he_eq : (⟨(u.1, v), lt_of_le_of_ne (not_lt.1 hlt) u.2, u.2⟩ : CFIEdge G) = e :=
            Subtype.ext (Prod.ext hu_eq hhi.symm)
          have hsub_eq : (⟨e, hhi ▸ mem_incidentEdges_hi e⟩ :
              { e' : CFIEdge G // e' ∈ incidentEdges G v }) =
              ⟨⟨(u.1, v), lt_of_le_of_ne (not_lt.1 hlt) u.2, u.2⟩, mem_incidentEdges_hi _⟩ :=
            Subtype.ext he_eq.symm
          have hval'' : -a ⟨e, hhi ▸ mem_incidentEdges_hi e⟩ = c :=
            (congrArg (fun x ↦ -a x) hsub_eq).trans hval'
          have hsum : a ⟨e, hhi ▸ mem_incidentEdges_hi e⟩ + c = 0 := by
            rw [← hval'']
            exact add_neg_cancel _
          exact hsum
      · rintro ⟨v', a', ha', e', c', hv, he, hcase⟩
        cases hv; cases he
        rcases hcase with ⟨hlo, hval⟩ | ⟨hhi, hval⟩
        · have hu_lt : v < e.1.2 := hlo ▸ e.2.1
          refine ⟨⟨e.1.2, ne_of_gt hu_lt⟩, ?_, ?_⟩
          · simp [FiniteModelTheory.mkEdge, hu_lt, edgeToEdgeIdx, hlo]
          · have he_eq : (⟨(v, e.1.2), hu_lt, ne_of_lt hu_lt⟩ : CFIEdge G) = e :=
              Subtype.ext (Prod.ext hlo.symm rfl)
            simpa [toVert, hu_lt, he_eq] using hval
        · have hu_lt : e.1.1 < v := hhi ▸ e.2.1
          refine ⟨⟨e.1.1, ne_of_lt hu_lt⟩, ?_, ?_⟩
          · simp [FiniteModelTheory.mkEdge, not_lt_of_gt hu_lt, edgeToEdgeIdx, hhi]
          · have he_eq : (⟨(e.1.1, v), hu_lt, ne_of_lt hu_lt⟩ : CFIEdge G) = e :=
              Subtype.ext (Prod.ext rfl hhi.symm)
            simp only [toVert, not_lt_of_gt hu_lt, ↓reduceDIte]
            have hneg : -a ⟨e, hhi ▸ mem_incidentEdges_hi e⟩ = c := neg_eq_iff_add_eq_zero.2 hval
            simpa [he_eq] using hneg
    · change FiniteModelTheory.cfiEdge (Sum.inr _) (Sum.inl _) ↔
        cfiInc g (.edge _ _) (.vertex _ _ _)
      rw [cfiInc_iff]
      constructor
      · intro hbad; exact absurd hbad (FiniteModelTheory.cfiEdge_inr_inl _ _)
      · rintro ⟨_, _, _, _, _, h1, _, _⟩; cases h1
    · change FiniteModelTheory.cfiEdge (Sum.inr _) (Sum.inr _) ↔
        cfiInc g (.edge _ _) (.edge _ _)
      rw [cfiInc_iff]
      constructor
      · intro hbad; exact absurd hbad (FiniteModelTheory.cfiEdge_inr_inr _ _)
      · rintro ⟨_, _, _, _, _, h1, _, _⟩; cases h1
  | cyc =>
    change (∃ e c, eqv (xs 0) = .inr ⟨e, c⟩ ∧ eqv (xs 1) = .inr ⟨e, c + 1⟩) ↔
      cfiCyc (xs 0).val (xs 1).val
    rw [cfiCyc_iff]
    rcases xs 0 with ⟨x0⟩
    rcases xs 1 with ⟨x1⟩
    cases x0 <;> cases x1 <;> simp only [eqv]
    · constructor <;> rintro ⟨_, _, h1, _⟩ <;> cases h1
    · constructor <;> rintro ⟨_, _, h1, _⟩ <;> cases h1
    · constructor <;> rintro ⟨_, _, _, h2⟩ <;> cases h2
    · rename_i e₁ c₁ e₂ c₂
      constructor
      · rintro ⟨e, c, h1, h2⟩
        injection h1 with h1'; injection h1' with he1 hc1
        injection h2 with h2'; injection h2' with he2 hc2
        refine ⟨e₁, c₁, rfl, ?_⟩
        have he12 : e₁ = e₂ := by
          apply Subtype.ext
          apply Prod.ext
          · exact (congrArg FiniteModelTheory.EdgeIdx.src (he1.trans he2.symm))
          · exact (congrArg FiniteModelTheory.EdgeIdx.dst (he1.trans he2.symm))
        subst he12
        rw [hc2, ← hc1]
      · rintro ⟨e, c, h1, h2⟩
        cases h1; cases h2
        exact ⟨edgeToEdgeIdx e₁, c₁, rfl, rfl⟩
  | preord =>
    change
      (match eqv (xs 0), eqv (xs 1) with
      | .inl ⟨v₁, _⟩, .inl ⟨v₂, _⟩ => v₁ ≤ v₂
      | .inl _, .inr _ => True
      | .inr _, .inl _ => False
      | .inr ⟨e₁, _⟩, .inr ⟨e₂, _⟩ =>
          e₁.src < e₂.src ∨ (e₁.src = e₂.src ∧ e₁.dst ≤ e₂.dst)) ↔
      cfiPreord (xs 0).val (xs 1).val
    rw [cfiPreord_iff]
    rcases xs 0 with ⟨x0⟩
    rcases xs 1 with ⟨x1⟩
    cases x0 <;> cases x1 <;> simp [eqv, edgeToEdgeIdx]

end RankLogicReduction

/-- **Theorem 11 (Lichter, Rank Logic indistinguishability)**: via
`PaperLib.FiniteModelTheory.cfiFinStruct_fpRk_equiv`, for every uniform Rank Logic (`FP + rk`)
sentence `φ` over `cfiTypedSig`, there exist `m ≥ 3` and `i ≥ 1` such that `φ` cannot
distinguish `CFI_{2^i}(K_m, 0)` from `CFI_{2^i}(K_m, Pi.single e₀ (2^(i-1)))`. -/
theorem cfiStruct_fpRk_equiv
    (φ : PaperLib.FiniteModelTheory.Formula cfiTypedSig .fpRk [] Empty Empty) :
    ∃ (m i : ℕ) (hm : 3 ≤ m), 1 ≤ i ∧
      let G : SimpleGraph (Fin m) := ⊤
      let e₀ : CFIEdge G :=
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
          Fin.mk_lt_mk.2 Nat.zero_lt_one, Fin.ne_of_val_ne Nat.zero_ne_one⟩
      φ.Realize (CFIStruct.toTwoSorted G (fun _ ↦ (0 : ZMod (2 ^ i))))
        PaperLib.FiniteModelTheory.RelEnv.empty Empty.elim Empty.elim ↔
      φ.Realize (CFIStruct.toTwoSorted G (Pi.single e₀ ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i))))
        PaperLib.FiniteModelTheory.RelEnv.empty Empty.elim Empty.elim := by
  let φ' := cfiToAbelianFormula φ
  let K := φ'.elemVarDepth
  let m := 2 * K + PaperLib.FiniteModelTheory.treeSize (2 * K) + 4
  let i := 2 * K + 1
  have hm : 3 ≤ m := by omega
  have hi : 1 ≤ i := by omega
  refine ⟨m, i, hm, hi, ?_⟩
  let G : SimpleGraph (Fin m) := ⊤
  let e₀ : CFIEdge G :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
      Fin.mk_lt_mk.2 Nat.zero_lt_one, Fin.ne_of_val_ne Nat.zero_ne_one⟩
  let g : CFIEdge G → ZMod (2 ^ i) := fun _ ↦ 0
  let h : CFIEdge G → ZMod (2 ^ i) := Pi.single e₀ ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i))
  have hg_iso := cfiStructIsoTranslated hm hi g
  have hh_iso := cfiStructIsoTranslated hm hi h
  have h1 :
      φ.Realize (CFIStruct.toTwoSorted G g)
        PaperLib.FiniteModelTheory.RelEnv.empty Empty.elim Empty.elim ↔
      φ'.Realize (PaperLib.FiniteModelTheory.cfiStruct m i 0)
        PaperLib.FiniteModelTheory.RelEnv.empty Empty.elim Empty.elim := by
    have hiso := (PaperLib.FiniteModelTheory.Formula.realize_iso hg_iso φ
      PaperLib.FiniteModelTheory.RelEnv.empty Empty.elim Empty.elim).symm
    have hmap : @Eq (PaperLib.FiniteModelTheory.RelEnv []
          (translatedCFIStruct m i (vertexTwistOfEdge g)).A)
        (PaperLib.FiniteModelTheory.RelEnv.map hg_iso.toEquiv
          PaperLib.FiniteModelTheory.RelEnv.empty)
        PaperLib.FiniteModelTheory.RelEnv.empty :=
      funext fun _ ↦ funext fun r ↦ nomatch r
    have hE : hg_iso.toEquiv ∘ Empty.elim = Empty.elim := by funext x; exact Empty.elim x
    have hN : ∀ hcard : Fintype.card (CFIStruct.toTwoSorted G g).A + 1 =
        Fintype.card (translatedCFIStruct m i (vertexTwistOfEdge g)).A + 1,
        Fin.cast hcard ∘ (Empty.elim : Empty →
          PaperLib.FiniteModelTheory.NumSort (CFIStruct.toTwoSorted G g).A) = Empty.elim := by
      intro hcard; funext x; exact Empty.elim x
    rw [hmap, hE, hN] at hiso
    rw [vertexTwistOfEdge_zero] at hiso
    exact hiso.trans (realize_cfiToAbelianFormula m i hm hi 0 φ _ _ _).symm
  have h2 :
      φ.Realize (CFIStruct.toTwoSorted G h)
        PaperLib.FiniteModelTheory.RelEnv.empty Empty.elim Empty.elim ↔
      φ'.Realize (PaperLib.FiniteModelTheory.cfiStruct m i
          (PaperLib.FiniteModelTheory.twistAt i ⟨0, by omega⟩))
        PaperLib.FiniteModelTheory.RelEnv.empty Empty.elim Empty.elim := by
    have hiso := (PaperLib.FiniteModelTheory.Formula.realize_iso hh_iso φ
      PaperLib.FiniteModelTheory.RelEnv.empty Empty.elim Empty.elim).symm
    have hmap : @Eq (PaperLib.FiniteModelTheory.RelEnv []
          (translatedCFIStruct m i (vertexTwistOfEdge h)).A)
        (PaperLib.FiniteModelTheory.RelEnv.map hh_iso.toEquiv
          PaperLib.FiniteModelTheory.RelEnv.empty)
        PaperLib.FiniteModelTheory.RelEnv.empty :=
      funext fun _ ↦ funext fun r ↦ nomatch r
    have hE : hh_iso.toEquiv ∘ Empty.elim = Empty.elim := by funext x; exact Empty.elim x
    have hN : ∀ hcard : Fintype.card (CFIStruct.toTwoSorted G h).A + 1 =
        Fintype.card (translatedCFIStruct m i (vertexTwistOfEdge h)).A + 1,
        Fin.cast hcard ∘ (Empty.elim : Empty →
          PaperLib.FiniteModelTheory.NumSort (CFIStruct.toTwoSorted G h).A) = Empty.elim := by
      intro hcard; funext x; exact Empty.elim x
    rw [hmap, hE, hN] at hiso
    have htw : vertexTwistOfEdge h = PaperLib.FiniteModelTheory.twistAt i ⟨0, by omega⟩ :=
      vertexTwistOfEdge_single_zero_one (by omega)
    rw [htw] at hiso
    exact hiso.trans
      (realize_cfiToAbelianFormula m i hm hi
        (PaperLib.FiniteModelTheory.twistAt i ⟨0, by omega⟩) φ _ _ _).symm
  have hf1 := PaperLib.FiniteModelTheory.Formula.realize_iso
    (PaperLib.FiniteModelTheory.cfiFinStructIso m i 0) φ'
    PaperLib.FiniteModelTheory.RelEnv.empty Empty.elim Empty.elim
  have hf2 := PaperLib.FiniteModelTheory.Formula.realize_iso
    (PaperLib.FiniteModelTheory.cfiFinStructIso m i
      (PaperLib.FiniteModelTheory.twistAt i ⟨0, by omega⟩)) φ'
    PaperLib.FiniteModelTheory.RelEnv.empty Empty.elim Empty.elim
  have hf_map : ∀ {f : Fin m → ZMod (2 ^ i)},
      @Eq (PaperLib.FiniteModelTheory.RelEnv []
            (PaperLib.FiniteModelTheory.cfiStruct m i f).A)
        (PaperLib.FiniteModelTheory.RelEnv.map
          (PaperLib.FiniteModelTheory.cfiFinStructIso m i f).toEquiv
          PaperLib.FiniteModelTheory.RelEnv.empty)
        PaperLib.FiniteModelTheory.RelEnv.empty := by
    intro f; exact funext fun _ ↦ funext fun r ↦ nomatch r
  have hf_E : ∀ {f : Fin m → ZMod (2 ^ i)},
      (PaperLib.FiniteModelTheory.cfiFinStructIso m i f).toEquiv ∘ Empty.elim = Empty.elim := by
    intro f; funext x; exact Empty.elim x
  have hf_N : ∀ {f : Fin m → ZMod (2 ^ i)}
      (hcard : Fintype.card
          (PaperLib.FiniteModelTheory.cfiFinStruct m i f).toTwoSorted.A + 1 =
        Fintype.card (PaperLib.FiniteModelTheory.cfiStruct m i f).A + 1),
      Fin.cast hcard ∘ (Empty.elim : Empty →
        PaperLib.FiniteModelTheory.NumSort
          (PaperLib.FiniteModelTheory.cfiFinStruct m i f).toTwoSorted.A) = Empty.elim := by
    intro f hcard; funext x; exact Empty.elim x
  rw [hf_map, hf_E, hf_N] at hf1 hf2
  have hmid := PaperLib.FiniteModelTheory.cfiFinStruct_fpRk_equiv φ'
  exact h1.trans (hf1.trans (hmid.trans (hf2.symm.trans h2.symm)))

/-- **Section 5.2 Corollary (Separation of `≡_2^ℤ` from Rank Logic `FP + rk`)**: for every
uniform Rank Logic sentence `φ` over `cfiTypedSig`, there exist a connected ordered graph `G`,
modulus `q = 2 ^ i` (`i ≥ 1`), and labelings `g, h : CFIEdge G → ZMod q` such that
`HasCFIProperty g`, `¬ HasCFIProperty h`, `φ` agrees on `CFI_q(G, g)` and `CFI_q(G, h)`, yet
cohomological `2`-WL separates them (`¬ (CFI_q(G, g) ≡_2^ℤ CFI_q(G, h))`). -/
theorem exists_cfiStruct_fpRk_equiv_not_cohomKWLEquiv
    (φ : PaperLib.FiniteModelTheory.Formula cfiTypedSig .fpRk [] Empty Empty) :
    ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (i : ℕ) (_ : 1 ≤ i) (g h : CFIEdge G → ZMod (2 ^ i)),
      G.Connected ∧
      HasCFIProperty g ∧ ¬ HasCFIProperty h ∧
      (φ.Realize (CFIStruct.toTwoSorted G g)
        PaperLib.FiniteModelTheory.RelEnv.empty Empty.elim Empty.elim ↔
       φ.Realize (CFIStruct.toTwoSorted G h)
        PaperLib.FiniteModelTheory.RelEnv.empty Empty.elim Empty.elim) ∧
      ¬ CohomKWLEquiv cfiLanguage 2 (CFIStruct G g) (CFIStruct G h) ∧
      ¬ Nonempty (CFIStruct G g ≃[cfiLanguage] CFIStruct G h) := by
  classical
  rcases cfiStruct_fpRk_equiv φ with ⟨m, i, hm, hi, hfp⟩
  let G : SimpleGraph (Fin m) := ⊤
  let e₀ : CFIEdge G :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
      Fin.mk_lt_mk.2 Nat.zero_lt_one, Fin.ne_of_val_ne Nat.zero_ne_one⟩
  let g : CFIEdge G → ZMod (2 ^ i) := fun _ ↦ 0
  let h : CFIEdge G → ZMod (2 ^ i) := Pi.single e₀ ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i))
  have hconn : G.Connected := completeGraph_connected m (by omega)
  have hg : HasCFIProperty g := by rw [hasCFIProperty_iff]; exact Finset.sum_const_zero
  have hsum_h : (∑ e : CFIEdge G, h e) = ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i)) := by
    dsimp only [h]
    rw [Finset.sum_eq_single e₀]
    · exact Pi.single_eq_same e₀ _
    · intro e _ hne; exact Pi.single_eq_of_ne hne _
    · intro hnot; exact (hnot (Finset.mem_univ e₀)).elim
  have hpow_ne : ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i)) ≠ 0 := by
    intro h0
    have hlt : 2 ^ (i - 1) < 2 ^ i := Nat.pow_lt_pow_right (by decide) (by omega)
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at hv
    exact Nat.ne_of_gt (Nat.two_pow_pos (i - 1)) hv
  have hh : ¬ HasCFIProperty h := by
    rw [hasCFIProperty_iff, hsum_h]
    exact hpow_ne
  have hnot_iso : ¬ Nonempty (CFIStruct G g ≃[cfiLanguage] CFIStruct G h) := by
    rw [nonempty_equiv_cfiStruct_iff_sum_eq hconn g h]
    intro heq
    exact hpow_ne ((hasCFIProperty_iff.1 hg).symm.trans (heq.trans hsum_h)).symm
  have hnot_cohom : ¬ CohomKWLEquiv cfiLanguage 2 (CFIStruct G g) (CFIStruct G h) := by
    rw [cohomKWLEquiv_cfiStruct_iff_iso le_rfl g h]
    exact hnot_iso
  exact ⟨Fin m, inferInstance, inferInstance, G, inferInstance, i, hi, g, h,
    hconn, hg, hh, hfp, hnot_cohom, hnot_iso⟩

/-- **Theorem 11 (Lichter)**: no uniform Rank Logic (`FP + rk`) sentence over `cfiTypedSig`
defines `HasCFIProperty` on `ℤ_{2^i}`-CFI structures over connected ordered graphs. -/
theorem cfiProperty_not_fpRk_definable :
    ¬ ∃ φ : PaperLib.FiniteModelTheory.Formula cfiTypedSig .fpRk [] Empty Empty,
      ∀ (V : Type) [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (i : ℕ), 1 ≤ i → ∀ g : CFIEdge G → ZMod (2 ^ i),
          G.Connected →
          (HasCFIProperty g ↔
            φ.Realize (CFIStruct.toTwoSorted G g)
              PaperLib.FiniteModelTheory.RelEnv.empty Empty.elim Empty.elim) := by
  rintro ⟨φ, hφ⟩
  rcases exists_cfiStruct_fpRk_equiv_not_cohomKWLEquiv φ with
    ⟨V, _, _, G, _, i, hi, g, h, hconn, hg, hh, hiff, _⟩
  exact hh ((hφ V G i hi h hconn).2 (hiff.1 ((hφ V G i hi g hconn).1 hg)))

end Papers.lipics_mfcs_2022_75
