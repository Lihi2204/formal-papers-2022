module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09361.HornSROIQNFA
public import Papers.arxiv_2203_09361.HornALCHOIQComplete
public import Papers.arxiv_2203_09361.HornALCHOIQCompleteAPI
import Mathlib.Tactic.Linarith

/-!
# Horn-SROIQ Role-NFA Unfolding and Universal Forest Model

This module implements the classic automaton-based unfolding of existential role restrictions
`∃ r. C ⊑ D` in a regular Horn-$\mathcal{SROIQ}$ TBox `T` into a normal-form
Horn-$\mathcal{ALCHOIQ}$ TBox `T' := unfoldSROIQ T rank dir B freshBase`:
- Every model `I` of `s ∪ T` conservatively expands to a model `I'` of `s ∪ T'`
  (`unfoldSROIQ_expand`).
- Whenever `¬ SatFact T' s O' .bot`, the RBox closure `rboxClosure T rank dir B U` of the
  Horn-$\mathcal{ALCHOIQ}$ canonical forest model `U := forestInterp T' s O' a₀ ha₀` is a model
  of `s ∪ T` (`rboxClosure_forestInterp_satisfies`) admitting a homomorphism into every model `I`
  of `s ∪ T` (`rboxClosure_universal_hom`).
- Consequently, `Consistent s T.toTBox ↔ ¬ SatFact T' s O' .bot` (`hornSROIQ_consistent_iff`) and
  `EntailsUCQ s T.toTBox θ uq ↔ SatFact T' s O' .bot ∨ uq.evalOW U* θ`
  (`hornSROIQ_entailsUCQ_iff`).
-/

public section

namespace Papers.arxiv_2203_09361

/-! ### Unfolding `∃ r. C ⊑ D` via Regular Role NFAs -/

/-- Upper bound `maxQ ≥ 2` on the number of states of all role NFAs for `T.base.roles`. -/
@[expose]
def sroiqMaxQ (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool) (B : ℕ) : ℕ :=
  T.base.roles.foldl (fun m r => max m (buildRoleNFAs T rank dir B r).numStates) 2

theorem sroiqMaxQ_ge_two (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool) (B : ℕ) :
    2 ≤ sroiqMaxQ T rank dir B := by
  unfold sroiqMaxQ
  have hgen : ∀ (l : List ℕ) (m : ℕ), m ≤
      l.foldl (fun acc r => max acc (buildRoleNFAs T rank dir B r).numStates) m := by
    intro l
    induction l with
    | nil => intro m; exact le_rfl
    | cons a tl ih =>
      intro m
      rw [List.foldl_cons]
      exact (le_max_left _ _).trans (ih _)
  exact hgen T.base.roles 2

theorem sroiqMaxQ_ge (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool) (B : ℕ)
    {r : ℕ} (hr : r ∈ T.base.roles) :
    (buildRoleNFAs T rank dir B r).numStates ≤ sroiqMaxQ T rank dir B := by
  unfold sroiqMaxQ
  have hgen : ∀ (l : List ℕ) (m : ℕ), r ∈ l →
      (buildRoleNFAs T rank dir B r).numStates ≤
        l.foldl (fun acc x => max acc (buildRoleNFAs T rank dir B x).numStates) m := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons a tl ih =>
      intro m hmem
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | htl
      · have hle : ∀ (l' : List ℕ) (m' : ℕ), m' ≤
            l'.foldl (fun acc x => max acc (buildRoleNFAs T rank dir B x).numStates) m' := by
          intro l'; induction l' with
          | nil => intro _; exact le_rfl
          | cons b tl' ih' => intro _; rw [List.foldl_cons]; exact (le_max_left _ _).trans (ih' _)
        exact (le_max_right _ _).trans (hle tl _)
      · exact ih _ htl
  exact hgen T.base.roles 2 hr

theorem sroiqMaxQ_le (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool) (B : ℕ) :
    sroiqMaxQ T rank dir B ≤
      (4 * T.base.axioms.length + 6 * T.roleChains.length + 4) ^ (B + 1) := by
  let M := (4 * T.base.axioms.length + 6 * T.roleChains.length + 4) ^ (B + 1)
  have h2M : 2 ≤ M := by
    have h4 : 4 ≤ 4 * T.base.axioms.length + 6 * T.roleChains.length + 4 := by omega
    exact (by omega : 2 ≤ 4).trans (h4.trans (Nat.le_self_pow (by omega) _))
  unfold sroiqMaxQ
  have hgen : ∀ (l : List ℕ) (m : ℕ), m ≤ M →
      l.foldl (fun acc r => max acc (buildRoleNFAs T rank dir B r).numStates) m ≤ M := by
    intro l
    induction l with
    | nil => intro m hm; exact hm
    | cons a tl ih =>
      intro m hm
      rw [List.foldl_cons]
      exact ih _ (max_le hm (buildRoleNFAs_numStates_le T rank dir B a))
  exact hgen T.base.roles 2 h2M

/-- Fresh auxiliary concept ID for axiom index `idx` and NFA state `q`. -/
@[expose]
def sroiqAuxC (freshBase maxQ idx q : ℕ) : ℕ :=
  freshBase + idx * maxQ + q

theorem sroiqAuxC_inj {freshBase maxQ idx₁ q₁ idx₂ q₂ : ℕ}
    (hq₁ : q₁ < maxQ) (hq₂ : q₂ < maxQ)
    (heq : sroiqAuxC freshBase maxQ idx₁ q₁ = sroiqAuxC freshBase maxQ idx₂ q₂) :
    idx₁ = idx₂ ∧ q₁ = q₂ := by
  unfold sroiqAuxC at heq
  have h1 : idx₁ * maxQ + q₁ = idx₂ * maxQ + q₂ := by omega
  have hpos : 0 < maxQ := by omega
  have hdiv : (maxQ * idx₁ + q₁) / maxQ = (maxQ * idx₂ + q₂) / maxQ := by
    rw [Nat.mul_comm maxQ idx₁, Nat.mul_comm maxQ idx₂, h1]
  rw [Nat.mul_add_div hpos, Nat.mul_add_div hpos, Nat.div_eq_of_lt hq₁,
    Nat.div_eq_of_lt hq₂] at hdiv
  have hi : idx₁ = idx₂ := by omega
  subst hi
  exact ⟨rfl, by omega⟩

/-- Unfold a single Horn-$\mathcal{ALCHOIQ}$ axiom at index `idx` using the role NFAs of `T`. -/
@[expose]
def unfoldSROIQAx (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool)
    (B freshBase maxQ idx : ℕ) : HornALCHOIQAxiom → List HornALCHOIQAxiom
  | .exL r c d =>
    let A := buildRoleNFAs T rank dir B r
    [ .conj [c] (some (sroiqAuxC freshBase maxQ idx 1)),
      .conj [sroiqAuxC freshBase maxQ idx 0] (some d) ] ++
    A.edges.map fun e =>
      match e.2.1 with
      | none => .conj [sroiqAuxC freshBase maxQ idx e.2.2]
          (some (sroiqAuxC freshBase maxQ idx e.1))
      | some s => .exL s (sroiqAuxC freshBase maxQ idx e.2.2)
          (sroiqAuxC freshBase maxQ idx e.1)
  | ax => [ax]

/-- Normal-form Horn-$\mathcal{ALCHOIQ}$ TBox obtained by unfolding every `∃ r. C ⊑ D` axiom of
`T.base` via `buildRoleNFAs T rank dir B`. -/
@[expose]
def unfoldSROIQ (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool)
    (B freshBase : ℕ) : HornALCHOIQTBox :=
  let maxQ := sroiqMaxQ T rank dir B
  let auxConcepts :=
    (List.range T.base.axioms.length).flatMap fun idx =>
      (List.range maxQ).map fun q => sroiqAuxC freshBase maxQ idx q
  let axioms :=
    (List.range T.base.axioms.length).flatMap fun idx =>
      match T.base.axioms[idx]? with
      | some ax => unfoldSROIQAx T rank dir B freshBase maxQ idx ax
      | none => []
  { concepts := T.base.concepts ++ auxConcepts
    roles := T.base.roles
    inds := T.base.inds
    axioms := axioms }

private theorem mem_auxConcepts_iff (len freshBase maxQ c : ℕ) :
    c ∈ ((List.range len).flatMap fun idx =>
        (List.range maxQ).map fun q => sroiqAuxC freshBase maxQ idx q) ↔
      ∃ idx < len, ∃ q < maxQ, c = sroiqAuxC freshBase maxQ idx q := by
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨idx, hi, q, hq, rfl⟩; exact ⟨idx, hi, q, hq, rfl⟩
  · rintro ⟨idx, hi, q, hq, rfl⟩; exact ⟨idx, hi, q, hq, rfl⟩

private theorem auxConcepts_nodup (len freshBase maxQ : ℕ) :
    ((List.range len).flatMap fun idx =>
        (List.range maxQ).map fun q => sroiqAuxC freshBase maxQ idx q).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun idx _ => ?_, ?_⟩
  · exact (List.nodup_range).map fun q₁ q₂ h => by
      unfold sroiqAuxC at h; omega
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij x hxi hxj
    simp only [List.getElem_range] at hxi hxj
    simp only [List.mem_map, List.mem_range] at hxi hxj
    obtain ⟨q₁, hq₁, rfl⟩ := hxi
    obtain ⟨q₂, hq₂, heq⟩ := hxj
    have := (sroiqAuxC_inj hq₂ hq₁ heq).1
    omega

theorem unfoldSROIQ_concepts_length (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool)
    (B freshBase : ℕ) :
    (unfoldSROIQ T rank dir B freshBase).concepts.length =
      T.base.concepts.length + T.base.axioms.length * sroiqMaxQ T rank dir B := by
  unfold unfoldSROIQ
  dsimp only
  rw [List.length_append]
  congr 1
  have hf : ∀ (l : List ℕ) (m : ℕ),
      (l.flatMap fun idx => (List.range m).map fun q => sroiqAuxC freshBase m idx q).length =
        l.length * m := by
    intro l m
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
        List.length_cons, ih]
      ring
  rw [hf (List.range T.base.axioms.length), List.length_range]

theorem unfoldSROIQ_wellFormed {T : HornSROIQTBox} (hwf : T.WellFormed)
    (rank : ℕ → ℕ) (dir : ℕ → Bool) (B freshBase : ℕ)
    (hfresh : ∀ c ∈ T.base.concepts, c < freshBase) :
    (unfoldSROIQ T rank dir B freshBase).WellFormed := by
  let maxQ := sroiqMaxQ T rank dir B
  have hmax2 : 2 ≤ maxQ := sroiqMaxQ_ge_two T rank dir B
  refine ⟨?_, hwf.1.2.1, hwf.1.2.2.1, ?_⟩
  · unfold unfoldSROIQ
    dsimp only
    rw [List.nodup_append]
    refine ⟨hwf.1.1, auxConcepts_nodup T.base.axioms.length freshBase maxQ, ?_⟩
    intro c hc b hb heq
    subst heq
    rw [mem_auxConcepts_iff] at hb
    obtain ⟨idx, _, q, _, heq'⟩ := hb
    have hlt := hfresh c hc
    rw [heq'] at hlt
    unfold sroiqAuxC at hlt
    omega
  · intro ax hax
    simp only [unfoldSROIQ, List.mem_flatMap, List.mem_range] at hax
    obtain ⟨idx, hidx, hmem⟩ := hax
    rw [List.getElem?_eq_getElem hidx] at hmem
    set ax0 := T.base.axioms[idx]
    have hax0 : ax0 ∈ T.base.axioms := List.getElem_mem hidx
    have hwf0 := hwf.1.2.2.2 ax0 hax0
    have hCsub : ∀ c ∈ T.base.concepts, c ∈ (unfoldSROIQ T rank dir B freshBase).concepts :=
      fun c hc => List.mem_append_left _ hc
    have hAuxMem : ∀ q < maxQ,
        sroiqAuxC freshBase maxQ idx q ∈ (unfoldSROIQ T rank dir B freshBase).concepts :=
      fun q hq => List.mem_append_right _
        ((mem_auxConcepts_iff _ _ _ _).mpr ⟨idx, hidx, q, hq, rfl⟩)
    cases hax0_eq : ax0 with
    | exL r c d =>
      rw [hax0_eq] at hwf0 hmem
      obtain ⟨hrR, hcC, hdC⟩ := hwf0
      have hA_wf := buildRoleNFAsUpTo_wellFormed hwf rank dir B r
      have hA_le : (buildRoleNFAs T rank dir B r).numStates ≤ maxQ :=
        sroiqMaxQ_ge T rank dir B hrR
      simp only [unfoldSROIQAx, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at hmem
      rcases hmem with (rfl | rfl) | ⟨e, he, rfl⟩
      · exact ⟨fun x hx => by simp only [List.mem_singleton] at hx; rw [hx]; exact hCsub c hcC,
          hAuxMem 1 (by omega)⟩
      · exact ⟨fun x hx => by
            simp only [List.mem_singleton] at hx; rw [hx]; exact hAuxMem 0 (by omega),
          hCsub d hdC⟩
      · have heBound := hA_wf.1.2 e he
        cases hl : e.2.1 with
        | none =>
          refine ⟨fun x hx => ?_, hAuxMem e.1 (lt_of_lt_of_le heBound.1 hA_le)⟩
          simp only [List.mem_singleton] at hx; subst hx
          exact hAuxMem e.2.2 (lt_of_lt_of_le heBound.2 hA_le)
        | some s =>
          exact ⟨hA_wf.2 hrR e he s hl,
            hAuxMem e.2.2 (lt_of_lt_of_le heBound.2 hA_le),
            hAuxMem e.1 (lt_of_lt_of_le heBound.1 hA_le)⟩
    | conj lhs rhs =>
      rw [hax0_eq] at hwf0 hmem
      simp only [unfoldSROIQAx, List.mem_singleton] at hmem; subst hmem
      cases rhs with
      | none => exact fun c hc => hCsub c (hwf0 c hc)
      | some d => exact ⟨fun c hc => hCsub c (hwf0.1 c hc), hCsub d hwf0.2⟩
    | exR c r d =>
      rw [hax0_eq] at hwf0 hmem
      simp only [unfoldSROIQAx, List.mem_singleton] at hmem; subst hmem
      exact ⟨hCsub c hwf0.1, hwf0.2.1, hCsub d hwf0.2.2⟩
    | func c r d =>
      rw [hax0_eq] at hwf0 hmem
      simp only [unfoldSROIQAx, List.mem_singleton] at hmem; subst hmem
      exact ⟨hCsub c hwf0.1, hwf0.2.1, hCsub d hwf0.2.2⟩
    | nomR c a =>
      rw [hax0_eq] at hwf0 hmem
      simp only [unfoldSROIQAx, List.mem_singleton] at hmem; subst hmem
      exact ⟨hCsub c hwf0.1, hwf0.2⟩
    | roleSub r s =>
      rw [hax0_eq] at hwf0 hmem
      simp only [unfoldSROIQAx, List.mem_singleton] at hmem; subst hmem
      exact hwf0
    | nomL a c =>
      rw [hax0_eq] at hwf0 hmem
      simp only [unfoldSROIQAx, List.mem_singleton] at hmem; subst hmem
      exact ⟨hwf0.1, hCsub c hwf0.2⟩

theorem unfoldSROIQ_nominals (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool)
    (B freshBase : ℕ) :
    (unfoldSROIQ T rank dir B freshBase).nominals = T.base.nominals := by
  have hmem_nom : ∀ (T' : HornALCHOIQTBox) (a : ℕ),
      a ∈ T'.nominals ↔ (∃ c, .nomR c a ∈ T'.axioms) ∨ (∃ c, .nomL a c ∈ T'.axioms) := by
    intro T' a
    dsimp only [HornALCHOIQTBox.nominals_def]
    generalize T'.axioms = axs
    induction axs with
    | nil => simp
    | cons ax tl ih =>
      simp only [List.foldr_cons, List.mem_cons]
      cases ax <;> simp only [Finset.mem_insert, ih]
      · simp
      · simp
      · simp
      · simp
      · constructor
        · rintro (rfl | ⟨c, hc⟩ | ⟨c, hc⟩)
          · exact Or.inl ⟨_, Or.inl rfl⟩
          · exact Or.inl ⟨c, Or.inr hc⟩
          · exact Or.inr ⟨c, Or.inr hc⟩
        · rintro (⟨c, h | h⟩ | ⟨c, h | h⟩)
          · cases h; exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨c, h⟩)
          · cases h
          · exact Or.inr (Or.inr ⟨c, h⟩)
      · simp
      · constructor
        · rintro (rfl | ⟨c, hc⟩ | ⟨c, hc⟩)
          · exact Or.inr ⟨_, Or.inl rfl⟩
          · exact Or.inl ⟨c, Or.inr hc⟩
          · exact Or.inr ⟨c, Or.inr hc⟩
        · rintro (⟨c, h | h⟩ | ⟨c, h | h⟩)
          · cases h
          · exact Or.inr (Or.inl ⟨c, h⟩)
          · cases h; exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨c, h⟩)
  ext a
  rw [hmem_nom, hmem_nom]
  have hnomR : ∀ c, .nomR c a ∈ (unfoldSROIQ T rank dir B freshBase).axioms ↔
      .nomR c a ∈ T.base.axioms := by
    intro c
    simp only [unfoldSROIQ, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨idx, hidx, hmem⟩
      rw [List.getElem?_eq_getElem hidx] at hmem
      have h0 : T.base.axioms[idx] ∈ T.base.axioms := List.getElem_mem hidx
      cases hax : T.base.axioms[idx] with
      | exL r c' d =>
        rw [hax] at hmem
        simp only [unfoldSROIQAx, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map] at hmem
        rcases hmem with (h | h) | ⟨e, _, he⟩
        · cases h
        · cases h
        · cases hl : e.2.1 with
          | none => rw [hl] at he; cases he
          | some _ => rw [hl] at he; cases he
      | _ =>
        rw [hax] at hmem h0
        simp only [unfoldSROIQAx, List.mem_singleton] at hmem
        rwa [← hmem] at h0
    · intro h
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem h
      refine ⟨idx, hidx, ?_⟩
      rw [List.getElem?_eq_getElem hidx, heq]
      simp [unfoldSROIQAx]
  have hnomL : ∀ c, .nomL a c ∈ (unfoldSROIQ T rank dir B freshBase).axioms ↔
      .nomL a c ∈ T.base.axioms := by
    intro c
    simp only [unfoldSROIQ, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨idx, hidx, hmem⟩
      rw [List.getElem?_eq_getElem hidx] at hmem
      have h0 : T.base.axioms[idx] ∈ T.base.axioms := List.getElem_mem hidx
      cases hax : T.base.axioms[idx] with
      | exL r c' d =>
        rw [hax] at hmem
        simp only [unfoldSROIQAx, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map] at hmem
        rcases hmem with (h | h) | ⟨e, _, he⟩
        · cases h
        · cases h
        · cases hl : e.2.1 with
          | none => rw [hl] at he; cases he
          | some _ => rw [hl] at he; cases he
      | _ =>
        rw [hax] at hmem h0
        simp only [unfoldSROIQAx, List.mem_singleton] at hmem
        rwa [← hmem] at h0
    · intro h
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem h
      refine ⟨idx, hidx, ?_⟩
      rw [List.getElem?_eq_getElem hidx, heq]
      simp [unfoldSROIQAx]
  simp only [hnomR, hnomL]

/-! ### Conservative Expansion of Models of `s ∪ T` to `s ∪ unfoldSROIQ T` -/

/-- Every model `I` of `s ∪ T` expands conservatively (agreeing on all non-auxiliary predicates) to
a model `I'` of `s ∪ unfoldSROIQ T`. -/
theorem unfoldSROIQ_expand {T : HornSROIQTBox} (hwf : T.WellFormed)
    {rank : ℕ → ℕ} (hrankInv : ∀ r, rank (invRole r) = rank r) (dir : ℕ → Bool)
    (B freshBase : ℕ) (hfreshT : ∀ c ∈ T.base.concepts, c < freshBase)
    {s : State} (hfreshS : ∀ a ∈ s, a.pred.arity = 1 → a.pred.id < freshBase)
    {Δ : Type*} [Nonempty Δ] (I : Interpretation Δ)
    (hs : I.satisfiesState s) (hT : I.satisfiesTBox T.toTBox) :
    ∃ I' : Interpretation Δ,
      I'.const = I.const ∧
      (∀ p ds, (p.arity ≠ 1 ∨ p.id < freshBase) → (I'.interp p ds ↔ I.interp p ds)) ∧
      I'.satisfiesState s ∧
      I'.satisfiesTBox (unfoldSROIQ T rank dir B freshBase).toTBox := by
  let maxQ := sroiqMaxQ T rank dir B
  have hmax2 : 2 ≤ maxQ := sroiqMaxQ_ge_two T rank dir B
  have ⟨hbaseSat, _⟩ := (HornSROIQTBox.satisfiesTBox_iff I T).mp hT
  have ⟨hinvSat, haxSat⟩ := (satisfies_hornALCHOIQ_iff I T.base).mp hbaseSat
  let isAux (p : PredSym) (ds : List Δ) : Prop :=
    ∃ idx < T.base.axioms.length, ∃ q < maxQ,
      p.id = sroiqAuxC freshBase maxQ idx q ∧
      ∃ r c d, T.base.axioms[idx]? = some (.exL r c d) ∧
      ∃ x, ds = [x] ∧ ∃ w y,
        RoleNFA.Steps (buildRoleNFAs T rank dir B r).edges q w 1 ∧
        RoleWalk I x w y ∧ I.interp (conceptPred c) [y]
  let I' : Interpretation Δ :=
    { const := I.const
      interp := fun p ds => if p.arity = 1 ∧ freshBase ≤ p.id then isAux p ds else I.interp p ds }
  have hagree : ∀ p ds, (p.arity ≠ 1 ∨ p.id < freshBase) → (I'.interp p ds ↔ I.interp p ds) := by
    intro p ds h
    have hnot : ¬ (p.arity = 1 ∧ freshBase ≤ p.id) := by
      rcases h with h1 | h2
      · exact fun ⟨ha, _⟩ => h1 ha
      · exact fun ⟨_, hb⟩ => by omega
    simp only [I', hnot, ↓reduceIte]
  have haux_iff : ∀ idx (hidx : idx < T.base.axioms.length) (r c d : ℕ),
      T.base.axioms[idx] = .exL r c d → ∀ q < maxQ, ∀ x : Δ,
      I'.interp (conceptPred (sroiqAuxC freshBase maxQ idx q)) [x] ↔
        ∃ w y, RoleNFA.Steps (buildRoleNFAs T rank dir B r).edges q w 1 ∧
          RoleWalk I x w y ∧ I.interp (conceptPred c) [y] := by
    intro idx hidx r c d hax q hq x
    have hge : freshBase ≤ sroiqAuxC freshBase maxQ idx q := by unfold sroiqAuxC; omega
    simp only [I', conceptPred_def, true_and, hge, ↓reduceIte, isAux]
    constructor
    · rintro ⟨idx', hidx', q', hq', heq, r', c', d', hget', x', hx', w, y, hst, hw, hcy⟩
      obtain ⟨rfl, rfl⟩ := sroiqAuxC_inj hq hq' heq
      rw [List.getElem?_eq_getElem hidx, hax] at hget'
      cases hget'; cases hx'
      exact ⟨w, y, hst, hw, hcy⟩
    · rintro ⟨w, y, hst, hw, hcy⟩
      exact ⟨idx, hidx, q, hq, rfl, r, c, d, by rw [List.getElem?_eq_getElem hidx, hax],
        x, rfl, w, y, hst, hw, hcy⟩
  refine ⟨I', rfl, hagree, ?_, ?_⟩
  · intro a ha
    have hcond : a.pred.arity ≠ 1 ∨ a.pred.id < freshBase := by
      by_cases h1 : a.pred.arity = 1
      · exact Or.inr (hfreshS a ha h1)
      · exact Or.inl h1
    exact (hagree a.pred _ hcond).mpr (hs a ha)
  · rw [satisfies_hornALCHOIQ_iff]
    refine ⟨?_, ?_⟩
    · intro r hr x y hxy
      rw [hagree (rolePred r) [x, y] (Or.inl (by simp [rolePred_def]))] at hxy
      rw [hagree (rolePred (invRole r)) [y, x] (Or.inl (by simp [rolePred_def]))]
      exact hinvSat r hr x y hxy
    · intro ax hax
      simp only [unfoldSROIQ, List.mem_flatMap, List.mem_range] at hax
      obtain ⟨idx, hidx, hmem⟩ := hax
      rw [List.getElem?_eq_getElem hidx] at hmem
      have h0 : T.base.axioms[idx] ∈ T.base.axioms := List.getElem_mem hidx
      have hwf0 := hwf.1.2.2.2 _ h0
      have hsat0 := haxSat _ h0
      cases hax0 : T.base.axioms[idx] with
      | exL r c d =>
        rw [hax0] at hwf0 hsat0 hmem
        obtain ⟨hrR, hcC, hdC⟩ := hwf0
        have hA_wf := buildRoleNFAsUpTo_wellFormed hwf rank dir B r
        have hA_le : (buildRoleNFAs T rank dir B r).numStates ≤ maxQ :=
          sroiqMaxQ_ge T rank dir B hrR
        simp only [unfoldSROIQAx, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map] at hmem
        rcases hmem with (rfl | rfl) | ⟨e, he, rfl⟩
        · -- `C ⊑ X_{idx, 1}`
          intro x hx
          rw [haux_iff idx hidx r c d hax0 1 (by omega) x]
          have hcx : I.interp (conceptPred c) [x] :=
            (hagree (conceptPred c) [x] (Or.inr (hfreshT c hcC))).mp (hx c List.mem_cons_self)
          exact ⟨[], x, RoleNFA.Steps.refl 1, RoleWalk.nil x, hcx⟩
        · -- `X_{idx, 0} ⊑ D`
          intro x hx
          have h0x := (haux_iff idx hidx r c d hax0 0 (by omega) x).mp (hx _ List.mem_cons_self)
          obtain ⟨w, y, hst, hw, hcy⟩ := h0x
          have hrel : I.interp (rolePred r) [x, y] :=
            buildRoleNFAs_sound hwf hT hrankInv dir B r hst hw
          exact (hagree (conceptPred d) [x] (Or.inr (hfreshT d hdC))).mpr (hsat0 x y hrel hcy)
        · -- NFA transition edge `e`
          have heB := hA_wf.1.2 e he
          have hq1 : e.1 < maxQ := lt_of_lt_of_le heB.1 hA_le
          have hq2 : e.2.2 < maxQ := lt_of_lt_of_le heB.2 hA_le
          cases hl : e.2.1 with
          | none =>
            intro x hx
            rw [haux_iff idx hidx r c d hax0 e.1 hq1 x]
            obtain ⟨w, y, hst, hw, hcy⟩ :=
              (haux_iff idx hidx r c d hax0 e.2.2 hq2 x).mp (hx _ List.mem_cons_self)
            have he' : (e.1, none, e.2.2) ∈ (buildRoleNFAs T rank dir B r).edges := by
              rw [← hl]; exact he
            exact ⟨w, y, RoleNFA.Steps.eps he' hst, hw, hcy⟩
          | some s =>
            intro x y hxy hcy
            rw [haux_iff idx hidx r c d hax0 e.1 hq1 x]
            have hxy' : I.interp (rolePred s) [x, y] :=
              (hagree (rolePred s) [x, y] (Or.inl (by simp [rolePred_def]))).mp hxy
            obtain ⟨w, z, hst, hw, hcz⟩ :=
              (haux_iff idx hidx r c d hax0 e.2.2 hq2 y).mp hcy
            have he' : (e.1, some s, e.2.2) ∈ (buildRoleNFAs T rank dir B r).edges := by
              rw [← hl]; exact he
            exact ⟨s :: w, z, RoleNFA.Steps.role he' hst, RoleWalk.cons hxy' hw, hcz⟩
      | conj lhs rhs =>
        rw [hax0] at hwf0 hsat0 hmem
        simp only [unfoldSROIQAx, List.mem_singleton] at hmem; subst hmem
        cases rhs with
        | none =>
          intro x hx
          exact hsat0 x fun c hc =>
            (hagree (conceptPred c) [x] (Or.inr (hfreshT c (hwf0 c hc)))).mp (hx c hc)
        | some d =>
          intro x hx
          exact (hagree (conceptPred d) [x] (Or.inr (hfreshT d hwf0.2))).mpr
            (hsat0 x fun c hc =>
              (hagree (conceptPred c) [x] (Or.inr (hfreshT c (hwf0.1 c hc)))).mp (hx c hc))
      | exR c r d =>
        rw [hax0] at hwf0 hsat0 hmem
        simp only [unfoldSROIQAx, List.mem_singleton] at hmem; subst hmem
        intro x hx
        obtain ⟨y, hxy, hdy⟩ := hsat0 x
          ((hagree (conceptPred c) [x] (Or.inr (hfreshT c hwf0.1))).mp hx)
        exact ⟨y, (hagree (rolePred r) [x, y] (Or.inl (by simp [rolePred_def]))).mpr hxy,
          (hagree (conceptPred d) [y] (Or.inr (hfreshT d hwf0.2.2))).mpr hdy⟩
      | func c r d =>
        rw [hax0] at hwf0 hsat0 hmem
        simp only [unfoldSROIQAx, List.mem_singleton] at hmem; subst hmem
        intro x y z hcx hxy hdy hxz hdz
        exact hsat0 x y z
          ((hagree (conceptPred c) [x] (Or.inr (hfreshT c hwf0.1))).mp hcx)
          ((hagree (rolePred r) [x, y] (Or.inl (by simp [rolePred_def]))).mp hxy)
          ((hagree (conceptPred d) [y] (Or.inr (hfreshT d hwf0.2.2))).mp hdy)
          ((hagree (rolePred r) [x, z] (Or.inl (by simp [rolePred_def]))).mp hxz)
          ((hagree (conceptPred d) [z] (Or.inr (hfreshT d hwf0.2.2))).mp hdz)
      | nomR c a =>
        rw [hax0] at hwf0 hsat0 hmem
        simp only [unfoldSROIQAx, List.mem_singleton] at hmem; subst hmem
        intro x hx
        exact hsat0 x ((hagree (conceptPred c) [x] (Or.inr (hfreshT c hwf0.1))).mp hx)
      | roleSub r s =>
        rw [hax0] at hwf0 hsat0 hmem
        simp only [unfoldSROIQAx, List.mem_singleton] at hmem; subst hmem
        intro x y hxy
        exact (hagree (rolePred s) [x, y] (Or.inl (by simp [rolePred_def]))).mpr
          (hsat0 x y ((hagree (rolePred r) [x, y] (Or.inl (by simp [rolePred_def]))).mp hxy))
      | nomL a c =>
        rw [hax0] at hwf0 hsat0 hmem
        simp only [unfoldSROIQAx, List.mem_singleton] at hmem; subst hmem
        exact (hagree (conceptPred c) [I.const a] (Or.inr (hfreshT c hwf0.2))).mpr hsat0

/-! ### RBox Closure of an Interpretation and Satisfaction of `s ∪ T` -/

/-- RBox closure `U*` of an interpretation `U`: keeps domain, constants, concepts, and non-RBox
predicates identical, and interprets each `r ∈ T.base.roles` by NFA-accepted walks in `U`. -/
@[expose]
def sroiqRBoxClosure (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool) (B : ℕ)
    {Δ : Type*} (I : Interpretation Δ) : Interpretation Δ where
  const := I.const
  interp p ds :=
    if p.arity = 2 ∧ p.id ∈ T.base.roles then
      match ds with
      | [x, y] => ∃ w, (buildRoleNFAs T rank dir B p.id).Accepts w ∧ RoleWalk I x w y
      | _ => I.interp p ds
    else I.interp p ds

theorem sroiqRBoxClosure_concept_iff (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool) (B : ℕ)
    {Δ : Type*} (I : Interpretation Δ) (c : ℕ) (ds : List Δ) :
    (sroiqRBoxClosure T rank dir B I).interp (conceptPred c) ds ↔ I.interp (conceptPred c) ds :=
  (by simp [sroiqRBoxClosure, conceptPred_def] :
    (sroiqRBoxClosure T rank dir B I).interp (conceptPred c) ds ↔ I.interp (conceptPred c) ds)

theorem sroiqRBoxClosure_role_mem_iff (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool) (B : ℕ)
    {Δ : Type*} (I : Interpretation Δ) {r : ℕ} (hr : r ∈ T.base.roles) (x y : Δ) :
    (sroiqRBoxClosure T rank dir B I).interp (rolePred r) [x, y] ↔
      ∃ w, (buildRoleNFAs T rank dir B r).Accepts w ∧ RoleWalk I x w y :=
  (by simp [sroiqRBoxClosure, rolePred_def, hr] :
    (sroiqRBoxClosure T rank dir B I).interp (rolePred r) [x, y] ↔
      ∃ w, (buildRoleNFAs T rank dir B r).Accepts w ∧ RoleWalk I x w y)

theorem sroiqRBoxClosure_role_not_mem_iff (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool)
    (B : ℕ) {Δ : Type*} (I : Interpretation Δ) {r : ℕ} (hr : r ∉ T.base.roles) (x y : Δ) :
    (sroiqRBoxClosure T rank dir B I).interp (rolePred r) [x, y] ↔
      I.interp (rolePred r) [x, y] :=
  (by simp [sroiqRBoxClosure, rolePred_def, hr] :
    (sroiqRBoxClosure T rank dir B I).interp (rolePred r) [x, y] ↔
      I.interp (rolePred r) [x, y])

/-- The RBox closure of any model `U` of `s ∪ unfoldSROIQ T` is a model of `s ∪ T`. -/
theorem sroiqRBoxClosure_satisfies {T : HornSROIQTBox} (hwf : T.WellFormed)
    {rank : ℕ → ℕ} {dir : ℕ → Bool} {B freshBase : ℕ}
    (hrankInv : ∀ r, rank (invRole r) = rank r)
    (hdirInv : ∀ r, dir (invRole r) = !dir r)
    (hregSub : ∀ r s, HornALCHOIQAxiom.roleSub r s ∈ T.base.axioms →
      rank r ≤ rank s ∧ (rank r = rank s → r = s ∨ r = invRole s))
    (hregCh : ∀ r₁ r₂ s, (r₁, r₂, s) ∈ T.roleChains →
      (rank r₁ < rank s ∧ rank r₂ < rank s) ∨
      (r₁ = s ∧ r₂ = s) ∨
      (HornALCHOIQAxiom.roleSub (invRole s) s ∉ T.base.axioms ∧
       HornALCHOIQAxiom.roleSub s (invRole s) ∉ T.base.axioms ∧
       ((dir s = true ∧ r₁ = s ∧ rank r₂ < rank s) ∨
        (dir s = false ∧ rank r₁ < rank s ∧ r₂ = s))))
    (hB : ∀ r ∈ T.base.roles, rank r < B)
    {s : State} {Δ : Type*} [Nonempty Δ] (U : Interpretation Δ)
    (hs : U.satisfiesState s)
    (hT' : U.satisfiesTBox (unfoldSROIQ T rank dir B freshBase).toTBox) :
    (sroiqRBoxClosure T rank dir B U).satisfiesState s ∧
    (sroiqRBoxClosure T rank dir B U).satisfiesTBox T.toTBox := by
  let T' := unfoldSROIQ T rank dir B freshBase
  let U' := sroiqRBoxClosure T rank dir B U
  have ⟨hinvU, haxU⟩ := (satisfies_hornALCHOIQ_iff U T').mp hT'
  have hmem_ax : ∀ idx (hidx : idx < T.base.axioms.length) ax,
      ax ∈ unfoldSROIQAx T rank dir B freshBase (sroiqMaxQ T rank dir B) idx T.base.axioms[idx] →
      ax ∈ T'.axioms := by
    intro idx hidx ax hmem
    simp only [T', unfoldSROIQ, List.mem_flatMap, List.mem_range]
    exact ⟨idx, hidx, by rw [List.getElem?_eq_getElem hidx]; exact hmem⟩
  have hsubU : ∀ r₁ r₂, HornALCHOIQAxiom.roleSub r₁ r₂ ∈ T.base.axioms →
      ∀ a b : Δ, U.interp (rolePred r₁) [a, b] → U.interp (rolePred r₂) [a, b] := by
    intro r₁ r₂ hax a b hab
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hax
    have hmem : .roleSub r₁ r₂ ∈ T'.axioms :=
      hmem_ax idx hidx (.roleSub r₁ r₂) (by rw [heq]; simp [unfoldSROIQAx])
    exact haxU (.roleSub r₁ r₂) hmem a b hab
  have hwalkInv : ∀ w (a b : Δ), (∀ r ∈ w, r ∈ T.base.roles) → RoleWalk U a w b →
      RoleWalk U b (invWord w) a := by
    intro w a b hR hw
    induction hw with
    | nil x => exact RoleWalk.nil x
    | @cons x y z r rest hr hrest ih =>
      have hrR := hR r List.mem_cons_self
      have hrestR : ∀ r' ∈ rest, r' ∈ T.base.roles :=
        fun r' hr' => hR r' (List.mem_cons_of_mem _ hr')
      simp only [invWord_def, List.map_cons, List.reverse_cons]
      exact (ih hrestR).append (RoleWalk.cons (hinvU r hrR x y hr) (RoleWalk.nil _))
  have hwalkRoles : ∀ r ∈ T.base.roles, ∀ w, (buildRoleNFAs T rank dir B r).Accepts w →
      ∀ r' ∈ w, r' ∈ T.base.roles := by
    intro r hr w ha r' hr'
    have hE := (buildRoleNFAsUpTo_wellFormed hwf rank dir B r).2 hr
    have hgen : ∀ q₁ l q₂, RoleNFA.Steps (buildRoleNFAs T rank dir B r).edges q₁ l q₂ →
        ∀ u ∈ l, u ∈ T.base.roles := by
      intro q₁ l q₂ hst
      induction hst with
      | refl => intro _ h; cases h
      | eps _ _ ih => exact ih
      | role hr _ ih =>
        intro u hu
        rcases List.mem_cons.mp hu with rfl | htl
        · exact hE _ hr u rfl
        · exact ih u htl
    exact hgen 0 w 1 ha r' hr'
  constructor
  · -- `U'.satisfiesState s`
    intro a ha
    have hua := hs a ha
    dsimp only [U', sroiqRBoxClosure]
    split_ifs with hcond
    · cases hargs : a.args with
      | nil => simpa [hargs] using hua
      | cons c₁ tl =>
        cases tl with
        | nil => simpa [hargs] using hua
        | cons c₂ tl₂ =>
          cases tl₂ with
          | cons c₃ tl₃ => simpa [hargs] using hua
          | nil =>
            simp only [List.map_cons, List.map_nil]
            have hp : a.pred = rolePred a.pred.id := by
              rcases hpr : a.pred with ⟨id, ar⟩
              rw [hpr] at hcond
              cases hcond.1
              rfl
            rw [hp, hargs] at hua
            exact ⟨[a.pred.id], buildRoleNFAsUpTo_accepts_self T rank dir B a.pred.id,
              RoleWalk.cons hua (RoleWalk.nil _)⟩
    · exact hua
  · -- `U'.satisfiesTBox T.toTBox`
    rw [HornSROIQTBox.satisfiesTBox_iff, satisfies_hornALCHOIQ_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- `invRole` axioms
      intro r hr x y hxy
      have hiR := hwf.1.2.2.1 r hr
      rw [sroiqRBoxClosure_role_mem_iff T rank dir B U hr] at hxy
      rw [sroiqRBoxClosure_role_mem_iff T rank dir B U hiR]
      obtain ⟨w, hacc, hw⟩ := hxy
      refine ⟨invWord w,
        (buildRoleNFAsUpTo_accepts_inv_iff hwf.1.2.2.1 hrankInv dir B r w).mpr hacc,
        hwalkInv w x y (hwalkRoles r hr w hacc) hw⟩
    · -- `T.base.axioms`
      intro ax hax
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hax
      cases ax with
      | conj lhs rhs =>
        have hmem : .conj lhs rhs ∈ T'.axioms :=
          hmem_ax idx hidx (.conj lhs rhs) (by rw [heq]; simp [unfoldSROIQAx])
        have hsat := haxU (.conj lhs rhs) hmem
        cases rhs with
        | none =>
          intro x hx
          exact hsat x fun c hc => (sroiqRBoxClosure_concept_iff T rank dir B U c [x]).mp (hx c hc)
        | some d =>
          intro x hx
          exact (sroiqRBoxClosure_concept_iff T rank dir B U d [x]).mpr
            (hsat x fun c hc => (sroiqRBoxClosure_concept_iff T rank dir B U c [x]).mp (hx c hc))
      | exR c r d =>
        have hmem : .exR c r d ∈ T'.axioms :=
          hmem_ax idx hidx (.exR c r d) (by rw [heq]; simp [unfoldSROIQAx])
        have hrR := (hwf.1.2.2.2 _ hax).2.1
        intro x hx
        obtain ⟨y, hxy, hdy⟩ :=
          haxU (.exR c r d) hmem x ((sroiqRBoxClosure_concept_iff T rank dir B U c [x]).mp hx)
        refine ⟨y, ?_, (sroiqRBoxClosure_concept_iff T rank dir B U d [y]).mpr hdy⟩
        rw [sroiqRBoxClosure_role_mem_iff T rank dir B U hrR]
        exact ⟨[r], buildRoleNFAsUpTo_accepts_self T rank dir B r,
          RoleWalk.cons hxy (RoleWalk.nil _)⟩
      | exL r c d =>
        have hrR := (hwf.1.2.2.2 _ hax).1
        let maxQ := sroiqMaxQ T rank dir B
        intro x y hxy hcy
        rw [sroiqRBoxClosure_role_mem_iff T rank dir B U hrR] at hxy
        rw [sroiqRBoxClosure_concept_iff] at hcy ⊢
        obtain ⟨w, hacc, hw⟩ := hxy
        have hC1 : U.interp (conceptPred (sroiqAuxC freshBase maxQ idx 1)) [y] := by
          have hm : .conj [c] (some (sroiqAuxC freshBase maxQ idx 1)) ∈ T'.axioms :=
            hmem_ax idx hidx _ (by rw [heq]; simp [unfoldSROIQAx, maxQ])
          exact haxU _ hm y fun c' hc' => by
            simp only [List.mem_singleton] at hc'; subst hc'; exact hcy
        have hstep : ∀ q w' q2,
            RoleNFA.Steps (buildRoleNFAs T rank dir B r).edges q w' q2 → q2 = 1 →
            ∀ x', RoleWalk U x' w' y →
            U.interp (conceptPred (sroiqAuxC freshBase maxQ idx q)) [x'] := by
          intro q w' q2 hst
          induction hst with
          | refl =>
            intro hq2 x' hw'; subst hq2; cases hw'; exact hC1
          | eps hed _ ih =>
            intro hq2 x' hw'
            have hm : .conj [sroiqAuxC freshBase maxQ idx _]
                (some (sroiqAuxC freshBase maxQ idx _)) ∈ T'.axioms :=
              hmem_ax idx hidx _ (by
                rw [heq]; simp only [unfoldSROIQAx, maxQ, List.mem_append, List.mem_map]
                exact Or.inr ⟨(_, none, _), hed, rfl⟩)
            exact haxU _ hm x' fun c' hc' => by
              simp only [List.mem_singleton] at hc'; subst hc'; exact ih hq2 x' hw'
          | role hed _ ih =>
            intro hq2 x' hw'
            cases hw' with
            | cons hsx hrest =>
              have hm : .exL _ (sroiqAuxC freshBase maxQ idx _)
                  (sroiqAuxC freshBase maxQ idx _) ∈ T'.axioms :=
                hmem_ax idx hidx _ (by
                  rw [heq]; simp only [unfoldSROIQAx, maxQ, List.mem_append, List.mem_map]
                  exact Or.inr ⟨(_, some _, _), hed, rfl⟩)
              exact haxU _ hm x' _ hsx (ih hq2 _ hrest)
        have h0x := hstep 0 w 1 hacc rfl x hw
        have hm0 : .conj [sroiqAuxC freshBase maxQ idx 0] (some d) ∈ T'.axioms :=
          hmem_ax idx hidx _ (by rw [heq]; simp [unfoldSROIQAx, maxQ])
        exact haxU _ hm0 x fun c' hc' => by
          simp only [List.mem_singleton] at hc'; subst hc'; exact h0x
      | func c r d =>
        have hrR := (hwf.1.2.2.2 _ hax).2.1
        have hsimp : ¬ T.IsNonSimple r := hwf.2.2.2 c r d hax
        have hmem : .func c r d ∈ T'.axioms :=
          hmem_ax idx hidx (.func c r d) (by rw [heq]; simp [unfoldSROIQAx])
        intro x y z hcx hxy hdy hxz hdz
        rw [sroiqRBoxClosure_concept_iff] at hcx hdy hdz
        rw [sroiqRBoxClosure_role_mem_iff T rank dir B U hrR] at hxy hxz
        obtain ⟨w₁, ha₁, hw₁⟩ := hxy
        obtain ⟨s₁, rfl, hs₁⟩ := buildRoleNFAs_simple hwf rank dir B r w₁ hsimp ha₁
        have hxyU : U.interp (rolePred r) [x, y] := by
          cases hw₁ with | cons hr1 hn1 => cases hn1; exact hs₁ U hinvU hsubU x y hr1
        obtain ⟨w₂, ha₂, hw₂⟩ := hxz
        obtain ⟨s₂, rfl, hs₂⟩ := buildRoleNFAs_simple hwf rank dir B r w₂ hsimp ha₂
        have hxzU : U.interp (rolePred r) [x, z] := by
          cases hw₂ with | cons hr2 hn2 => cases hn2; exact hs₂ U hinvU hsubU x z hr2
        exact haxU (.func c r d) hmem x y z hcx hxyU hdy hxzU hdz
      | nomR c a =>
        have hmem : .nomR c a ∈ T'.axioms :=
          hmem_ax idx hidx (.nomR c a) (by rw [heq]; simp [unfoldSROIQAx])
        intro x hx
        exact haxU (.nomR c a) hmem x ((sroiqRBoxClosure_concept_iff T rank dir B U c [x]).mp hx)
      | roleSub r₁ r₂ =>
        have ⟨h1R, h2R⟩ := hwf.1.2.2.2 _ hax
        intro x y hxy
        rw [sroiqRBoxClosure_role_mem_iff T rank dir B U h1R] at hxy
        rw [sroiqRBoxClosure_role_mem_iff T rank dir B U h2R]
        obtain ⟨w, hacc, hw⟩ := hxy
        exact ⟨w, buildRoleNFAs_accepts_roleSub hwf hrankInv hregSub hB hax hacc, hw⟩
      | nomL a c =>
        have hmem : .nomL a c ∈ T'.axioms :=
          hmem_ax idx hidx (.nomL a c) (by rw [heq]; simp [unfoldSROIQAx])
        exact (sroiqRBoxClosure_concept_iff T rank dir B U c [U.const a]).mpr
          (haxU (.nomL a c) hmem)
    · -- `T.roleChains`
      rintro ⟨r₁, r₂, s'⟩ hc x y z hxy hyz
      have ⟨h1R, h2R, hsR⟩ := hwf.2.1 _ hc
      rw [sroiqRBoxClosure_role_mem_iff T rank dir B U h1R] at hxy
      rw [sroiqRBoxClosure_role_mem_iff T rank dir B U h2R] at hyz
      rw [sroiqRBoxClosure_role_mem_iff T rank dir B U hsR]
      obtain ⟨w₁, ha₁, hw₁⟩ := hxy
      obtain ⟨w₂, ha₂, hw₂⟩ := hyz
      exact ⟨w₁ ++ w₂,
        buildRoleNFAs_accepts_roleChain hwf hrankInv hdirInv hregCh hB hc ha₁ ha₂,
        hw₁.append hw₂⟩

/-! ### Direct Universal Homomorphism from `forestInterp` and `sroiqRBoxClosure` -/

private theorem mem_adom_of_mem_state' {s : State} {a : GroundAtom} {c : ℕ}
    (ha : a ∈ s) (hc : c ∈ a.args) : c ∈ s.adom :=
  mem_adom_of_mem_state ha hc

private noncomputable def forestHomRaw {T' : HornALCHOIQTBox} (hwf' : T'.WellFormed)
    {s : State} {O' : Finset ℕ} {Δ : Type*} [Nonempty Δ] (I' : Interpretation Δ)
    (hs : I'.satisfiesState s) (hT' : I'.satisfiesTBox T'.toTBox)
    (q : NamedRoot T' s O') :
    ∀ (l : List (Finset (Fin T'.roles.length) × Finset (Fin T'.concepts.length))),
      ValidPath T' s O' (q, l) → { d : Δ // Realizes T' I' (rawNode (q, l)) d }
  | [], _ =>
    let hex := satFact_sound T' hwf' s O' I' hs hT' q.rep_named
    ⟨Classical.choose hex, (Classical.choose_spec hex _).mpr rfl⟩
  | (R, Y) :: rest, hv =>
    let hstep := (validPath_step_iff q rest R Y).mp hv
    let par := forestHomRaw hwf' I' hs hT' q rest hstep.1
    let hR := (satFact_sound T' hwf' s O' I' hs hT' hstep.2.1.1).2 par.1 par.2
    ⟨Classical.choose hR, (Classical.choose_spec hR).1⟩

/-- Direct universal homomorphism from `forestInterp T' s O' a₀ ha₀` into any model `I'` of
`s ∪ T'`. -/
theorem forestInterp_universal_hom {T' : HornALCHOIQTBox} (hwf' : T'.WellFormed)
    {s : State} {O' : Finset ℕ} (hsO : s.adom ⊆ O') (a₀ : ℕ) (ha₀ : a₀ ∈ O')
    {Δ : Type*} [Nonempty Δ] (I' : Interpretation Δ)
    (hs : I'.satisfiesState s) (hT' : I'.satisfiesTBox T'.toTBox) :
    ∃ h : UElem T' s O' → Δ,
      (∀ a ∈ O', h ((forestInterp T' s O' a₀ ha₀).const a) = I'.const a) ∧
      (∀ c x, (forestInterp T' s O' a₀ ha₀).interp (conceptPred c) [x] →
        I'.interp (conceptPred c) [h x]) ∧
      (∀ r x y, (forestInterp T' s O' a₀ ha₀).interp (rolePred r) [x, y] →
        I'.interp (rolePred r) [h x, h y]) := by
  classical
  have ⟨hinvI, _⟩ := (satisfies_hornALCHOIQ_iff I' T').mp hT'
  let h : UElem T' s O' → Δ := fun x => (forestHomRaw hwf' I' hs hT' x.1.1 x.1.2 x.2).1
  have hreal : ∀ x : UElem T' s O', Realizes T' I' x.node (h x) := fun x =>
    (forestHomRaw hwf' I' hs hT' x.1.1 x.1.2 x.2).2
  have hchild_role : ∀ (q : NamedRoot T' s O') l R Y
      (hx : ValidPath T' s O' (q, l)) (hy : ValidPath T' s O' (q, (R, Y) :: l))
      (j : Fin T'.roles.length), j ∈ R →
      I'.interp (rolePred (T'.roles.get j))
        [h ⟨(q, l), hx⟩, h ⟨(q, (R, Y) :: l), hy⟩] := by
    intro q l R Y hx hy j hj
    have hstep := (validPath_step_iff q l R Y).mp hy
    have hpx : (forestHomRaw hwf' I' hs hT' q l hx).1 =
        (forestHomRaw hwf' I' hs hT' q l hstep.1).1 := rfl
    dsimp only [h]
    rw [hpx]
    dsimp only [forestHomRaw]
    exact (Classical.choose_spec ((satFact_sound T' hwf' s O' I' hs hT' hstep.2.1.1).2
      (forestHomRaw hwf' I' hs hT' q l hstep.1).1
      (forestHomRaw hwf' I' hs hT' q l hstep.1).2)).2 j hj
  have hconst : ∀ a ∈ O', h ((forestInterp T' s O' a₀ ha₀).const a) = I'.const a := by
    intro a ha
    rw [forestInterp_const_of_mem ha]
    have hneq := NamedRoot.mk_rep_eq (.ind a) (SatFact.named_ind (T := T') (s := s) ha)
    have hr := hreal ⟨(Quotient.mk (namedSetoid T' s O') ⟨.ind a, SatFact.named_ind ha⟩, []),
      validPath_nil _⟩
    dsimp only [UElem.node_def, rawNode_eq1, rawNode_eq2] at hr
    rcases hneq with heq | hsat
    · rw [← heq] at hr; exact hr
    · obtain ⟨x0, h1, h2⟩ := satFact_sound T' hwf' s O' I' hs hT' hsat
      have hx0 : I'.const a = x0 := (h1 (I'.const a)).mp rfl
      exact ((h2 _).mp hr).trans hx0.symm
  have hABox : ∀ p (args : List ℕ), ⟨p, args⟩ ∈ s →
      args.map (h ∘ forestConst T' s O' a₀ ha₀) = args.map I'.const := by
    intro p args hm
    apply List.map_congr_left
    intro a ha
    exact hconst a (hsO (mem_adom_of_mem_state' hm ha))
  refine ⟨h, hconst, ?_, ?_⟩
  · -- Concepts
    intro c x hcx
    cases hc : T'.cIdx c with
    | some ic =>
      rw [forestInterp_concept_iff hc] at hcx
      have h1 := (satFact_sound T' hwf' s O' I' hs hT' hcx).2 (h x) (hreal x)
      rwa [T'.get_cIdx hc] at h1
    | none =>
      simp only [forestInterp_def, conceptPred_def, ↓reduceIte, hc] at hcx
      obtain ⟨args, hm, heq⟩ := hcx
      have hmap := hABox (conceptPred c) args hm
      have harg : [h x] = args.map I'.const := by
        rw [← hmap, ← List.map_map, ← heq]; rfl
      rw [harg]
      exact hs ⟨conceptPred c, args⟩ hm
  · -- Roles
    intro r x y hxy
    cases hr : T'.rIdx r with
    | some jr =>
      rw [forestInterp_role_iff hr] at hxy
      rw [← T'.get_rIdx hr]
      rcases hxy with ⟨q₁, q₂, hx, hy, hrel⟩ | ⟨q, l, R, Y, hx, hy, hjR⟩ |
        ⟨q, l, R, Y, hx, hy, hinvR⟩ | ⟨q, l, R, Y, q₂, hx, hy, hrel⟩ |
        ⟨q₁, q, l, R, Y, hx, hy, hrel⟩
      · -- Case 1: named-named
        have hxr : Realizes T' I' q₁.rep (h x) := by
          have := hreal x; simp only [UElem.node_def, hx, rawNode_eq1] at this; exact this
        have hyr : Realizes T' I' q₂.rep (h y) := by
          have := hreal y; simp only [UElem.node_def, hy, rawNode_eq1] at this; exact this
        obtain ⟨y', hy', hrel'⟩ := (satFact_sound T' hwf' s O' I' hs hT' hrel).2 (h x) hxr
        obtain ⟨y0, hy0⟩ := satFact_sound T' hwf' s O' I' hs hT' q₂.rep_named
        have heq : y' = h y := ((hy0 y').mp hy').trans ((hy0 (h y)).mp hyr).symm
        rwa [← heq]
      · -- Case 2: parent -> child
        have hx' : x = ⟨(q, l), hx ▸ x.2⟩ := Subtype.ext hx
        have hy' : y = ⟨(q, (R, Y) :: l), hy ▸ y.2⟩ := Subtype.ext hy
        rw [hx', hy']
        exact hchild_role q l R Y (hx ▸ x.2) (hy ▸ y.2) jr hjR
      · -- Case 3: child -> parent
        have hx' : x = ⟨(q, (R, Y) :: l), hx ▸ x.2⟩ := Subtype.ext hx
        have hy' : y = ⟨(q, l), hy ▸ y.2⟩ := Subtype.ext hy
        rw [hx', hy']
        have hch := hchild_role q l R Y (hy ▸ y.2) (hx ▸ x.2) (T'.invFin jr) hinvR
        rw [T'.get_invFin hwf'] at hch
        have h1 := hinvI (invRole (T'.roles.get jr))
          (hwf'.2.2.1 _ (List.get_mem _ _)) _ _ hch
        rwa [invRole_invRole] at h1
      · -- Case 4: anon -> named
        have hxr : Realizes T' I' (.anon Y) (h x) := by
          have := hreal x; simp only [UElem.node_def, hx, rawNode_eq2] at this; exact this
        have hyr : Realizes T' I' q₂.rep (h y) := by
          have := hreal y; simp only [UElem.node_def, hy, rawNode_eq1] at this; exact this
        obtain ⟨y', hy', hrel'⟩ := (satFact_sound T' hwf' s O' I' hs hT' hrel).2 (h x) hxr
        obtain ⟨y0, hy0⟩ := satFact_sound T' hwf' s O' I' hs hT' q₂.rep_named
        have heq : y' = h y := ((hy0 y').mp hy').trans ((hy0 (h y)).mp hyr).symm
        rwa [← heq]
      · -- Case 5: named -> anon
        have hxr : Realizes T' I' q₁.rep (h x) := by
          have := hreal x; simp only [UElem.node_def, hx, rawNode_eq1] at this; exact this
        have hyr : Realizes T' I' (.anon Y) (h y) := by
          have := hreal y; simp only [UElem.node_def, hy, rawNode_eq2] at this; exact this
        obtain ⟨x', hx', hrel'⟩ := (satFact_sound T' hwf' s O' I' hs hT' hrel).2 (h y) hyr
        obtain ⟨x0, hx0⟩ := satFact_sound T' hwf' s O' I' hs hT' q₁.rep_named
        have heq : x' = h x := ((hx0 x').mp hx').trans ((hx0 (h x)).mp hxr).symm
        rw [heq, T'.get_invFin hwf'] at hrel'
        have h1 := hinvI (invRole (T'.roles.get jr))
          (hwf'.2.2.1 _ (List.get_mem _ _)) _ _ hrel'
        rwa [invRole_invRole] at h1
    | none =>
      simp only [forestInterp_def, rolePred_def, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hr] at hxy
      obtain ⟨args, hm, heq⟩ := hxy
      have hmap := hABox (rolePred r) args hm
      have harg : [h x, h y] = args.map I'.const := by
        rw [← hmap, ← List.map_map, ← heq]; rfl
      rw [harg]
      exact hs ⟨rolePred r, args⟩ hm

/-- Universal homomorphism from the RBox-closed forest model `UStar` into any model `I` of `s ∪ T`.
-/
theorem sroiqRBoxClosure_universal_hom {T : HornSROIQTBox} (hwf : T.WellFormed)
    {rank : ℕ → ℕ} (hrankInv : ∀ r, rank (invRole r) = rank r) (dir : ℕ → Bool)
    (B freshBase : ℕ) (hfreshT : ∀ c ∈ T.base.concepts, c < freshBase)
    {s : State} (hfreshS : ∀ a ∈ s, a.pred.arity = 1 → a.pred.id < freshBase)
    {O' : Finset ℕ} (hsO : s.adom ⊆ O') (a₀ : ℕ) (ha₀ : a₀ ∈ O')
    {Δ : Type*} [Nonempty Δ] (I : Interpretation Δ)
    (hs : I.satisfiesState s) (hT : I.satisfiesTBox T.toTBox) :
    let T' := unfoldSROIQ T rank dir B freshBase
    let UStar := sroiqRBoxClosure T rank dir B (forestInterp T' s O' a₀ ha₀)
    ∃ h : UElem T' s O' → Δ,
      (∀ a ∈ O', h (UStar.const a) = I.const a) ∧
      (∀ c < freshBase, ∀ x, UStar.interp (conceptPred c) [x] →
        I.interp (conceptPred c) [h x]) ∧
      (∀ r x y, UStar.interp (rolePred r) [x, y] →
        I.interp (rolePred r) [h x, h y]) := by
  intro T' UStar
  have hwf' := unfoldSROIQ_wellFormed hwf rank dir B freshBase hfreshT
  obtain ⟨I', hconst', hagree', hs', hT'⟩ :=
    unfoldSROIQ_expand hwf hrankInv dir B freshBase hfreshT hfreshS I hs hT
  obtain ⟨h, hconst, hC, hR⟩ := forestInterp_universal_hom hwf' hsO a₀ ha₀ I' hs' hT'
  have hwalk : ∀ w x y, RoleWalk (forestInterp T' s O' a₀ ha₀) x w y →
      RoleWalk I (h x) w (h y) := by
    intro w x y hw
    induction hw with
    | nil a => exact RoleWalk.nil (h a)
    | cons hr _ ih =>
      have hr' := hR _ _ _ hr
      rw [hagree' (rolePred _) _ (Or.inl (by simp [rolePred_def]))] at hr'
      exact RoleWalk.cons hr' ih
  refine ⟨h, fun a ha => by rw [← hconst']; exact hconst a ha, ?_, ?_⟩
  · intro c hc x hcx
    rw [sroiqRBoxClosure_concept_iff] at hcx
    exact (hagree' (conceptPred c) [h x] (Or.inr hc)).mp (hC c x hcx)
  · intro r x y hxy
    by_cases hr : r ∈ T.base.roles
    · rw [sroiqRBoxClosure_role_mem_iff T rank dir B _ hr] at hxy
      obtain ⟨w, hacc, hw⟩ := hxy
      exact buildRoleNFAs_sound hwf hT hrankInv dir B r hacc (hwalk w x y hw)
    · rw [sroiqRBoxClosure_role_not_mem_iff T rank dir B _ hr] at hxy
      exact (hagree' (rolePred r) [h x, h y] (Or.inl (by simp [rolePred_def]))).mp (hR r x y hxy)

/-! ### Exact Consistency and UCQ Entailment Characterizations -/

/-- Consistency of a Horn-$\mathcal{SROIQ}$ KB `(s, T)` reduces to
`¬ SatFact (unfoldSROIQ T) s O' .bot`. -/
theorem hornSROIQ_consistent_iff {T : HornSROIQTBox} (hwf : T.WellFormed)
    {rank : ℕ → ℕ} {dir : ℕ → Bool} {B freshBase : ℕ}
    (hrankInv : ∀ r, rank (invRole r) = rank r)
    (hdirInv : ∀ r, dir (invRole r) = !dir r)
    (hregSub : ∀ r s, HornALCHOIQAxiom.roleSub r s ∈ T.base.axioms →
      rank r ≤ rank s ∧ (rank r = rank s → r = s ∨ r = invRole s))
    (hregCh : ∀ r₁ r₂ s, (r₁, r₂, s) ∈ T.roleChains →
      (rank r₁ < rank s ∧ rank r₂ < rank s) ∨
      (r₁ = s ∧ r₂ = s) ∨
      (HornALCHOIQAxiom.roleSub (invRole s) s ∉ T.base.axioms ∧
       HornALCHOIQAxiom.roleSub s (invRole s) ∉ T.base.axioms ∧
       ((dir s = true ∧ r₁ = s ∧ rank r₂ < rank s) ∨
        (dir s = false ∧ rank r₁ < rank s ∧ r₂ = s))))
    (hB : ∀ r ∈ T.base.roles, rank r < B)
    (hfreshT : ∀ c ∈ T.base.concepts, c < freshBase)
    {s : State} (hfreshS : ∀ a ∈ s, a.pred.arity = 1 → a.pred.id < freshBase)
    {O' : Finset ℕ} (hsO : s.adom ⊆ O') (hTO : T.base.nominals ⊆ O')
    {a₀ : ℕ} (ha₀ : a₀ ∈ O') :
    Consistent s T.toTBox ↔ ¬ SatFact (unfoldSROIQ T rank dir B freshBase) s O' .bot := by
  let T' := unfoldSROIQ T rank dir B freshBase
  have hwf' := unfoldSROIQ_wellFormed hwf rank dir B freshBase hfreshT
  constructor
  · rintro ⟨Δ, hne, I, hs, hT⟩ hbot
    obtain ⟨I', _, _, hs', hT'⟩ :=
      unfoldSROIQ_expand hwf hrankInv dir B freshBase hfreshT hfreshS I hs hT
    exact satFact_sound T' hwf' s O' I' hs' hT' hbot
  · intro hnbot
    let U := forestInterp T' s O' a₀ ha₀
    have hneU : Nonempty (UElem T' s O') := ⟨U.const a₀⟩
    have hTO' : T'.nominals ⊆ O' := by rw [unfoldSROIQ_nominals]; exact hTO
    have hUs := forestInterp_satisfiesState (T := T') hsO a₀ ha₀
    have hUT' := forestInterp_satisfiesTBox hwf' hsO hTO' hnbot a₀ ha₀
    obtain ⟨hsStar, hTStar⟩ :=
      sroiqRBoxClosure_satisfies hwf hrankInv hdirInv hregSub hregCh hB U hUs hUT'
    exact ⟨UElem T' s O', hneU, sroiqRBoxClosure T rank dir B U, hsStar, hTStar⟩

/-- Exact UCQ entailment characterization for Horn-$\mathcal{SROIQ}$ via `sroiqRBoxClosure` of
`forestInterp (unfoldSROIQ T)`. -/
theorem hornSROIQ_entailsUCQ_iff {T : HornSROIQTBox} (hwf : T.WellFormed)
    {rank : ℕ → ℕ} {dir : ℕ → Bool} {B freshBase : ℕ}
    (hrankInv : ∀ r, rank (invRole r) = rank r)
    (hdirInv : ∀ r, dir (invRole r) = !dir r)
    (hregSub : ∀ r s, HornALCHOIQAxiom.roleSub r s ∈ T.base.axioms →
      rank r ≤ rank s ∧ (rank r = rank s → r = s ∨ r = invRole s))
    (hregCh : ∀ r₁ r₂ s, (r₁, r₂, s) ∈ T.roleChains →
      (rank r₁ < rank s ∧ rank r₂ < rank s) ∨
      (r₁ = s ∧ r₂ = s) ∨
      (HornALCHOIQAxiom.roleSub (invRole s) s ∉ T.base.axioms ∧
       HornALCHOIQAxiom.roleSub s (invRole s) ∉ T.base.axioms ∧
       ((dir s = true ∧ r₁ = s ∧ rank r₂ < rank s) ∨
        (dir s = false ∧ rank r₁ < rank s ∧ r₂ = s))))
    (hB : ∀ r ∈ T.base.roles, rank r < B)
    (hfreshT : ∀ c ∈ T.base.concepts, c < freshBase)
    {s : State} (hfreshS : ∀ a ∈ s, a.pred.arity = 1 → a.pred.id < freshBase)
    {O' : Finset ℕ} (hsO : s.adom ⊆ O') (hTO : T.base.nominals ⊆ O')
    {a₀ : ℕ} (ha₀ : a₀ ∈ O')
    {θ : ℕ → ℕ} {uq : UCQ}
    (hfreshUQ : ∀ cq ∈ uq, ∀ a ∈ cq.atoms, match a with | .concept c _ => c < freshBase | _ => True)
    (huqC : ∀ cq ∈ uq, ∀ a ∈ cq.atoms, a.consts ⊆ O')
    (huqV : ∀ cq ∈ uq, ∀ v ∈ cq.freeVars, θ v ∈ O') :
    let T' := unfoldSROIQ T rank dir B freshBase
    let UStar := sroiqRBoxClosure T rank dir B (forestInterp T' s O' a₀ ha₀)
    EntailsUCQ s T.toTBox θ uq ↔ SatFact T' s O' .bot ∨ uq.evalOW UStar θ := by
  intro T' UStar
  have hwf' := unfoldSROIQ_wellFormed hwf rank dir B freshBase hfreshT
  have hTO' : T'.nominals ⊆ O' := by rw [unfoldSROIQ_nominals]; exact hTO
  constructor
  · intro hent
    by_cases hbot : SatFact T' s O' .bot
    · exact Or.inl hbot
    · right
      let U := forestInterp T' s O' a₀ ha₀
      have hneU : Nonempty (UElem T' s O') := ⟨U.const a₀⟩
      have hUs := forestInterp_satisfiesState (T := T') hsO a₀ ha₀
      have hUT' := forestInterp_satisfiesTBox hwf' hsO hTO' hbot a₀ ha₀
      obtain ⟨hsStar, hTStar⟩ :=
        sroiqRBoxClosure_satisfies hwf hrankInv hdirInv hregSub hregCh hB U hUs hUT'
      exact hent (UElem T' s O') hneU UStar hsStar hTStar
  · rintro (hbot | ⟨cq, hcq, σ, hσfree, hσatoms⟩)
    · intro Δ hne I hs hT
      obtain ⟨I', _, _, hs', hT'⟩ :=
        unfoldSROIQ_expand hwf hrankInv dir B freshBase hfreshT hfreshS I hs hT
      exact False.elim (satFact_sound T' hwf' s O' I' hs' hT' hbot)
    · intro Δ hne I hs hT
      classical
      obtain ⟨h, hconst, hC, hR⟩ :=
        sroiqRBoxClosure_universal_hom hwf hrankInv dir B freshBase hfreshT hfreshS hsO a₀ ha₀ I
          hs hT
      refine ⟨cq, hcq, fun v => if v ∈ cq.exVars then h (σ v) else I.const (θ v),
        fun v hv => by simp [hv], fun a ha => ?_⟩
      have hterm : ∀ t : Term, t.consts ⊆ a.consts → t.vars ⊆ a.vars →
          t.evalOW I (fun v => if v ∈ cq.exVars then h (σ v) else I.const (θ v)) =
            h (t.evalOW UStar σ) := by
        intro t htc htv
        cases t with
        | const c =>
          simp only [Term.evalOW_eq2]
          exact (hconst c (huqC cq hcq a ha (htc (Finset.mem_singleton_self c)))).symm
        | var v =>
          simp only [Term.evalOW_eq1]
          by_cases hv : v ∈ cq.exVars
          · simp [hv]
          · simp only [hv, ↓reduceIte]
            have hfv : v ∈ cq.freeVars := by
              rw [CQ.freeVars_def, Finset.mem_sdiff]
              refine ⟨?_, by simpa using hv⟩
              have hmemU : ∀ (as : List CQAtom), a ∈ as →
                  v ∈ as.foldr (fun x acc => x.vars ∪ acc) ∅ := by
                intro as has
                induction as with
                | nil => cases has
                | cons b bs ih =>
                  simp only [List.foldr_cons, Finset.mem_union]
                  rcases List.mem_cons.mp has with rfl | hmem
                  · exact Or.inl (htv (Finset.mem_singleton_self v))
                  · exact Or.inr (ih hmem)
              exact hmemU cq.atoms ha
            rw [hσfree v hv, hconst (θ v) (huqV cq hcq v hfv)]
      have haU := hσatoms a ha
      cases a with
      | top t => trivial
      | bot t => exact haU
      | concept c t =>
        simp only [CQAtom.evalOW_eq3] at haU ⊢
        rw [hterm t Finset.Subset.rfl Finset.Subset.rfl]
        exact hC c (hfreshUQ cq hcq (.concept c t) ha) _ haU
      | role r t₁ t₂ =>
        simp only [CQAtom.evalOW_eq4] at haU ⊢
        rw [hterm t₁ Finset.subset_union_left Finset.subset_union_left,
            hterm t₂ Finset.subset_union_right Finset.subset_union_right]
        exact hR r _ _ haU

theorem unfoldSROIQAx_eq2 :
    ∀ (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool) (B freshBase maxQ idx : ℕ)
      (x : HornALCHOIQAxiom),
      (∀ (r c d : ℕ), x = HornALCHOIQAxiom.exL r c d → False) →
        unfoldSROIQAx T rank dir B freshBase maxQ idx x = [x] :=
  fun T => unfoldSROIQAx.eq_2 T

theorem sroiqAuxC_def (freshBase maxQ idx q : ℕ) :
    sroiqAuxC freshBase maxQ idx q = freshBase + idx * maxQ + q := rfl

theorem sroiqMaxQ_def (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool) (B : ℕ) :
    sroiqMaxQ T rank dir B = (
  T.base.roles.foldl (fun m r => max m (buildRoleNFAs T rank dir B r).numStates) 2
  ) := rfl

theorem unfoldSROIQ_def (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool) (B freshBase : ℕ) :
    unfoldSROIQ T rank dir B freshBase = (
  let maxQ := sroiqMaxQ T rank dir B
  let auxConcepts :=
    (List.range T.base.axioms.length).flatMap fun idx =>
      (List.range maxQ).map fun q => sroiqAuxC freshBase maxQ idx q
  let axioms :=
    (List.range T.base.axioms.length).flatMap fun idx =>
      match T.base.axioms[idx]? with
      | some ax => unfoldSROIQAx T rank dir B freshBase maxQ idx ax
      | none => []
  { concepts := T.base.concepts ++ auxConcepts
    roles := T.base.roles
    inds := T.base.inds
    axioms := axioms }
) := rfl

theorem unfoldSROIQAx_eq1 (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool)
    (B freshBase maxQ idx r c d : ℕ) :
    unfoldSROIQAx T rank dir B freshBase maxQ idx (HornALCHOIQAxiom.exL r c d) =
        [HornALCHOIQAxiom.conj [c] (some (sroiqAuxC freshBase maxQ idx 1)),
            HornALCHOIQAxiom.conj [sroiqAuxC freshBase maxQ idx 0] (some d)] ++
          List.map
            (fun e =>
              match e.2.1 with
              | none =>
                HornALCHOIQAxiom.conj [sroiqAuxC freshBase maxQ idx e.2.2]
                  (some (sroiqAuxC freshBase maxQ idx e.1))
              | some s =>
                HornALCHOIQAxiom.exL s (sroiqAuxC freshBase maxQ idx e.2.2)
                  (sroiqAuxC freshBase maxQ idx e.1))
            (buildRoleNFAs T rank dir B r).edges :=
  rfl

end Papers.arxiv_2203_09361
